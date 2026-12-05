module

public import PaperLib.Geometry.Complex.KStability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Paul–Tian Chow–Mumford Degree, Fujita–Okounkov Valuative Criteria, and Common-Roof Minimality

Under standard Lean axioms, algebraic and integral foundations for the Chow–Mumford (CM) line
bundle degree, Fujita–Okounkov valuative $\beta$-invariants, Odaka–Sano and Odaka–Sun conical
$\alpha$-criteria, and common-roof CM degree minimality across Fano, Calabi–Yau, and KSBA
canonical families:

- **Paul–Tian CM degree (`PaperLib.AlgebraicGeometry.paulTianCmDegree`)**:
  exact intersection-number formula
  $n \cdot \frac{-K_X \cdot L^{n-1}}{L^n} \cdot \mathcal{L}^{n+1} +
  (n + 1)(K_{\mathcal{X}/C} \cdot \mathcal{L}^n)$, guarded sign characterizations for $L^n > 0$,
  vertical twist invariance ($\mathcal{L} \mapsto \mathcal{L} + c F$), degree-$n$ polarization
  rescaling homogeneity ($\mathcal{L} \mapsto r\mathcal{L}$), base-change scaling, exact
  specializations to Fano ($\mathcal{L} = -K_{\mathcal{X}/C}$), Calabi–Yau ($K_X \cdot L^{n-1} =
  0$), and KSBA canonical ($\mathcal{L} = K_{\mathcal{X}/C}$) families, and the Riemann–Roch
  bridge to `PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant`.
- **Fujita–Okounkov volume integrals and conical log $\beta$-criteria**:
  expected vanishing order `PaperLib.AlgebraicGeometry.expectedVanishingOrder` via
  `intervalIntegral`, exact sharp evaluations of
  $\int_0^T (1 - (x/T)^n)\,dx = \frac{n}{n+1}T$ and
  $\int_0^T (1 - x/T)^n\,dx = \frac{T}{n+1}$, `PaperLib.AlgebraicGeometry.valuativeBeta` and the
  Odaka–Sano $\alpha \ge \frac{n}{n+1}$ criterion, and `PaperLib.AlgebraicGeometry.conicalBeta`
  with its affine cone-angle interpolation, Odaka–Sun $\alpha$-window positivity for
  $D \sim_{\mathbb{Q}} -r K_X$, and explicit uniform plt small-$\beta$ threshold
  $\beta_0(\delta, n)$.
- **Common-roof CM degree minimality and uniqueness**:
  exact telescoping second-difference roof identities on $\mathbb{N} \to \mathbb{R}$, Fano CM
  minimality under the Odaka–Sano $\alpha$-bound, Calabi–Yau CM minimality with nodal slc equality
  sharpness, KSBA canonical model CM minimality under vertical Hodge-index concavity, and abstract
  uniqueness modulo equivalence for `PaperLib.AlgebraicGeometry.IsStrictMinimizerMod`.

## Main declarations

- `PaperLib.AlgebraicGeometry.paulTianCmDegree`,
  `PaperLib.AlgebraicGeometry.paulTianCmDegree_verticalTwist`,
  `PaperLib.AlgebraicGeometry.paulTianCmDegree_rescale`,
  `PaperLib.AlgebraicGeometry.paulTianCmDegree_baseChange`,
  `PaperLib.AlgebraicGeometry.paulTianCmDegree_fano`,
  `PaperLib.AlgebraicGeometry.paulTianCmDegree_calabiYau`,
  `PaperLib.AlgebraicGeometry.paulTianCmDegree_canonical`,
  `PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant_eq_paulTianCmDegree`.
- `PaperLib.AlgebraicGeometry.expectedVanishingOrder`,
  `PaperLib.AlgebraicGeometry.integral_one_sub_div_pow`,
  `PaperLib.AlgebraicGeometry.integral_pow_one_sub_div`,
  `PaperLib.AlgebraicGeometry.expectedVanishingOrder_le_fujita_bound`,
  `PaperLib.AlgebraicGeometry.fujita_lower_bound_le_expectedVanishingOrder`.
- `PaperLib.AlgebraicGeometry.valuativeBeta`,
  `PaperLib.AlgebraicGeometry.valuativeBeta_nonneg_of_alpha_ge`,
  `PaperLib.AlgebraicGeometry.valuativeBeta_pos_of_alpha_gt`,
  `PaperLib.AlgebraicGeometry.conicalBeta`,
  `PaperLib.AlgebraicGeometry.conicalBeta_pos_of_alpha_window`,
  `PaperLib.AlgebraicGeometry.conicalBeta_pos_of_plt_small_beta`.
- `PaperLib.AlgebraicGeometry.roof_telescoping_sum`,
  `PaperLib.AlgebraicGeometry.roof_top_sub_mul_succ_eq_weighted_sum`,
  `PaperLib.AlgebraicGeometry.roof_mul_succ_sub_top_eq_weighted_sum`,
  `PaperLib.AlgebraicGeometry.paulTianCmDegree_fano_lt_of_roof_alpha`,
  `PaperLib.AlgebraicGeometry.paulTianCmDegree_calabiYau_lt`,
  `PaperLib.AlgebraicGeometry.paulTianCmDegree_canonical_lt_of_roof`,
  `PaperLib.AlgebraicGeometry.IsStrictMinimizerMod`,
  `PaperLib.AlgebraicGeometry.IsStrictMinimizerMod.rel_of_strictMinimizerMod`.

## References

- S. K. Donaldson, *Scalar curvature and stability of toric varieties*,
  J. Differential Geom. 62 (2002), 289–349, doi:10.4310/jdg/1090950195.
- K. Fujita, *A valuative criterion for uniform K-stability of $\mathbb{Q}$-Fano varieties*,
  J. Reine Angew. Math. 751 (2019), 309–338, doi:10.1515/crelle-2016-0055.
- C. Li, *K-semistability is equivariant volume minimization*,
  Duke Math. J. 166 (2017), 3147–3218, doi:10.1215/00127094-2017-0026.
- Y. Odaka and Y. Sano, *Alpha invariant and K-stability of $\mathbb{Q}$-Fano varieties*,
  Adv. Math. 229 (2012), 2818–2834, doi:10.1016/j.aim.2012.01.017.
- Y. Odaka and S. Sun, *Testing Log K-stability by blowing up formalism*,
  Ann. Fac. Sci. Toulouse Math. 24 (2015), 505–522, doi:10.5802/afst.1453.
- G. Tian, *On Kähler–Einstein metrics on certain Kähler manifolds with $C_1(M) > 0$*,
  Invent. Math. 89 (1987), 225–246, doi:10.1007/bf01389077.
-/

public section

open MeasureTheory Set

namespace PaperLib.AlgebraicGeometry

/-! ### Part 1: Paul–Tian Chow–Mumford Degree Functional -/

section PaulTianCmDegree

/-- Paul–Tian / Fine–Ross–Thomas Chow–Mumford (CM) line bundle degree
$\deg \lambda_{\mathrm{CM}}(\mathcal{X}, \mathcal{L}) =
n \cdot \frac{-K_X \cdot L^{n-1}}{L^n} \cdot \mathcal{L}^{n+1} +
(n + 1)(K_{\mathcal{X}/C} \cdot \mathcal{L}^n)$
for a polarized family of fiber dimension `n` with total intersection numbers
`L_top = ℒ^{n+1}`, `K_L_top = K_{𝒳/C} · ℒ^n`, and general fiber numbers
`L_fib_top = L^n`, `K_fib_top = K_X · L^{n-1}`. -/
@[expose] noncomputable def paulTianCmDegree (n : ℕ) (L_top K_L_top L_fib_top K_fib_top : ℝ) : ℝ :=
  (n : ℝ) * ((-K_fib_top) / L_fib_top) * L_top + ((n : ℝ) + 1) * K_L_top

/-- Explicit intersection formula for `PaperLib.AlgebraicGeometry.paulTianCmDegree`. -/
theorem paulTianCmDegree_def (n : ℕ) (L_top K_L_top L_fib_top K_fib_top : ℝ) :
    paulTianCmDegree n L_top K_L_top L_fib_top K_fib_top =
      (n : ℝ) * ((-K_fib_top) / L_fib_top) * L_top + ((n : ℝ) + 1) * K_L_top := rfl

/-- The CM degree vanishes when both total-space top intersection numbers vanish. -/
@[simp, grind =] theorem paulTianCmDegree_zero_top (n : ℕ) (L_fib_top K_fib_top : ℝ) :
    paulTianCmDegree n 0 0 L_fib_top K_fib_top = 0 := by simp [paulTianCmDegree_def]

/-- In fiber dimension `n = 0`, the CM degree equals `K_L_top`. -/
@[simp, grind =] theorem paulTianCmDegree_zero_dim (L_top K_L_top L_fib_top K_fib_top : ℝ) :
    paulTianCmDegree 0 L_top K_L_top L_fib_top K_fib_top = K_L_top := by simp [paulTianCmDegree_def]

/-- Calabi–Yau specialization ($K_X \cdot L^{n-1} = 0$):
$\deg \lambda_{\mathrm{CM}} = (n + 1)(K_{\mathcal{X}/C} \cdot \mathcal{L}^n)$. -/
@[simp, grind =] theorem paulTianCmDegree_calabiYau (n : ℕ) (L_top K_L_top L_fib_top : ℝ) :
    paulTianCmDegree n L_top K_L_top L_fib_top 0 = ((n : ℝ) + 1) * K_L_top := by
  simp [paulTianCmDegree_def]

/-- Additivity of `paulTianCmDegree` in `(L_top, K_L_top)` for fixed fiber invariants. -/
theorem paulTianCmDegree_add (n : ℕ) (L_top₁ K_L_top₁ L_top₂ K_L_top₂ L_fib_top K_fib_top : ℝ) :
    paulTianCmDegree n (L_top₁ + L_top₂) (K_L_top₁ + K_L_top₂) L_fib_top K_fib_top =
      paulTianCmDegree n L_top₁ K_L_top₁ L_fib_top K_fib_top +
        paulTianCmDegree n L_top₂ K_L_top₂ L_fib_top K_fib_top := by
  simp only [paulTianCmDegree_def]; ring

/-- Subtraction law of `paulTianCmDegree` in `(L_top, K_L_top)` for fixed fiber invariants. -/
theorem paulTianCmDegree_sub (n : ℕ) (L_top₁ K_L_top₁ L_top₂ K_L_top₂ L_fib_top K_fib_top : ℝ) :
    paulTianCmDegree n (L_top₁ - L_top₂) (K_L_top₁ - K_L_top₂) L_fib_top K_fib_top =
      paulTianCmDegree n L_top₁ K_L_top₁ L_fib_top K_fib_top -
        paulTianCmDegree n L_top₂ K_L_top₂ L_fib_top K_fib_top := by
  simp only [paulTianCmDegree_def]; ring

/-- Base-change scaling: a degree-$d$ finite base change scales both total-space intersection
numbers by $d$, hence scales `paulTianCmDegree` by $d$. -/
@[simp, grind =] theorem paulTianCmDegree_baseChange (n : ℕ) (d L_top K_L_top L_fib_top
    K_fib_top : ℝ) :
    paulTianCmDegree n (d * L_top) (d * K_L_top) L_fib_top K_fib_top =
      d * paulTianCmDegree n L_top K_L_top L_fib_top K_fib_top := by
  simp only [paulTianCmDegree_def]; ring

/-- Clearing the nonzero fiber volume `L_fib_top ≠ 0` in `paulTianCmDegree`. -/
theorem mul_paulTianCmDegree {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) (n : ℕ)
    (L_top K_L_top K_fib_top : ℝ) :
    L_fib_top * paulTianCmDegree n L_top K_L_top L_fib_top K_fib_top =
      ((n : ℝ) + 1) * L_fib_top * K_L_top - (n : ℝ) * K_fib_top * L_top := by
  rw [paulTianCmDegree_def]; field_simp [hL]; ring

/-- For $L^n > 0$, `paulTianCmDegree = 0` iff $n (K_X \cdot L^{n-1}) \mathcal{L}^{n+1} =
(n + 1) L^n (K_{\mathcal{X}/C} \cdot \mathcal{L}^n)$. -/
theorem paulTianCmDegree_eq_zero_iff {L_fib_top : ℝ} (hL : 0 < L_fib_top) (n : ℕ)
    (L_top K_L_top K_fib_top : ℝ) :
    paulTianCmDegree n L_top K_L_top L_fib_top K_fib_top = 0 ↔
      (n : ℝ) * K_fib_top * L_top = ((n : ℝ) + 1) * L_fib_top * K_L_top := by
  have hmul := mul_paulTianCmDegree hL.ne' n L_top K_L_top K_fib_top
  refine ⟨fun h0 ↦ by rw [h0, mul_zero] at hmul; linarith, fun heq ↦ ?_⟩
  exact (mul_eq_zero.mp (by linarith : L_fib_top * _ = 0)).resolve_left hL.ne'

/-- For $L^n > 0$, `0 ≤ paulTianCmDegree` iff $n (K_X \cdot L^{n-1}) \mathcal{L}^{n+1} \le
(n + 1) L^n (K_{\mathcal{X}/C} \cdot \mathcal{L}^n)$. -/
theorem paulTianCmDegree_nonneg_iff {L_fib_top : ℝ} (hL : 0 < L_fib_top) (n : ℕ)
    (L_top K_L_top K_fib_top : ℝ) :
    0 ≤ paulTianCmDegree n L_top K_L_top L_fib_top K_fib_top ↔
      (n : ℝ) * K_fib_top * L_top ≤ ((n : ℝ) + 1) * L_fib_top * K_L_top := by
  rw [← mul_nonneg_iff_of_pos_left hL, mul_paulTianCmDegree hL.ne', sub_nonneg]

/-- For $L^n > 0$, `0 < paulTianCmDegree` iff $n (K_X \cdot L^{n-1}) \mathcal{L}^{n+1} <
(n + 1) L^n (K_{\mathcal{X}/C} \cdot \mathcal{L}^n)$. -/
theorem paulTianCmDegree_pos_iff {L_fib_top : ℝ} (hL : 0 < L_fib_top) (n : ℕ)
    (L_top K_L_top K_fib_top : ℝ) :
    0 < paulTianCmDegree n L_top K_L_top L_fib_top K_fib_top ↔
      (n : ℝ) * K_fib_top * L_top < ((n : ℝ) + 1) * L_fib_top * K_L_top := by
  rw [← mul_pos_iff_of_pos_left hL, mul_paulTianCmDegree hL.ne', sub_pos]

/-- Vertical twist invariance: twisting $\mathcal{L} \mapsto \mathcal{L} + c F$ by a fiber multiple
shifts $\mathcal{L}^{n+1} \mapsto \mathcal{L}^{n+1} + (n + 1) c L^n$ and
$K_{\mathcal{X}/C} \cdot \mathcal{L}^n \mapsto K_{\mathcal{X}/C} \cdot \mathcal{L}^n +
n c (K_X \cdot L^{n-1})$, leaving `paulTianCmDegree` strictly invariant for $L^n \neq 0$. -/
theorem paulTianCmDegree_verticalTwist {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) (n : ℕ)
    (L_top K_L_top K_fib_top c : ℝ) :
    paulTianCmDegree n (L_top + ((n : ℝ) + 1) * c * L_fib_top)
      (K_L_top + (n : ℝ) * c * K_fib_top) L_fib_top K_fib_top =
      paulTianCmDegree n L_top K_L_top L_fib_top K_fib_top := by
  simp only [paulTianCmDegree_def]; field_simp [hL]; ring

/-- Polarization rescaling homogeneity: replacing $\mathcal{L} \mapsto r \mathcal{L}$ ($r \neq 0$)
rescales `paulTianCmDegree` by $r^n$ whenever $L^n \neq 0$. -/
theorem paulTianCmDegree_rescale {r L_fib_top : ℝ} (hr : r ≠ 0) (hL : L_fib_top ≠ 0) (n : ℕ)
    (L_top K_L_top K_fib_top : ℝ) :
    paulTianCmDegree n (r ^ (n + 1) * L_top) (r ^ n * K_L_top)
      (r ^ n * L_fib_top) (r ^ (n - 1) * K_fib_top) =
      r ^ n * paulTianCmDegree n L_top K_L_top L_fib_top K_fib_top := by
  cases n with
  | zero => simp [paulTianCmDegree_def]
  | succ k =>
    simp only [paulTianCmDegree_def, Nat.add_sub_cancel]
    have hden : r ^ (k + 1) * L_fib_top ≠ 0 := mul_ne_zero (pow_ne_zero (k + 1) hr) hL
    field_simp [hden, hL]; ring

/-- Fano anticanonical specialization ($\mathcal{L} = -K_{\mathcal{X}/C}$):
$\deg \lambda_{\mathrm{CM}}(\mathcal{X}, -K_{\mathcal{X}/C}) = -(-K_{\mathcal{X}/C})^{n+1}$
for $L^n \neq 0$. -/
theorem paulTianCmDegree_fano {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) (n : ℕ) (L_top : ℝ) :
    paulTianCmDegree n L_top (-L_top) L_fib_top (-L_fib_top) = -L_top := by
  simp only [paulTianCmDegree_def, neg_neg, div_self hL]; ring

/-- Pluri-anticanonical Fano specialization ($\mathcal{L} = -r K_{\mathcal{X}/C}$, $r \neq 0$):
$\deg \lambda_{\mathrm{CM}} = -\mathcal{L}^{n+1} / r$ for $L^n \neq 0$. -/
theorem paulTianCmDegree_fano_scaled {L_fib_top r : ℝ} (hL : L_fib_top ≠ 0) (hr : r ≠ 0)
    (n : ℕ) (L_top : ℝ) :
    paulTianCmDegree n L_top (-L_top / r) L_fib_top (-L_fib_top / r) = -L_top / r := by
  simp only [paulTianCmDegree_def]; field_simp [hL, hr]; ring

/-- KSBA canonical specialization ($\mathcal{L} = K_{\mathcal{X}/C}$):
$\deg \lambda_{\mathrm{CM}}(\mathcal{X}, K_{\mathcal{X}/C}) = K_{\mathcal{X}/C}^{n+1}$
for $L^n \neq 0$. -/
theorem paulTianCmDegree_canonical {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) (n : ℕ) (L_top : ℝ) :
    paulTianCmDegree n L_top L_top L_fib_top L_fib_top = L_top := by
  simp only [paulTianCmDegree_def]; field_simp [hL]; ring

/-- Pluri-canonical KSBA specialization ($\mathcal{L} = r K_{\mathcal{X}/C}$, $r \neq 0$):
$\deg \lambda_{\mathrm{CM}} = \mathcal{L}^{n+1} / r$ for $L^n \neq 0$. -/
theorem paulTianCmDegree_canonical_scaled {L_fib_top r : ℝ} (hL : L_fib_top ≠ 0) (hr : r ≠ 0)
    (n : ℕ) (L_top : ℝ) :
    paulTianCmDegree n L_top (L_top / r) L_fib_top (L_fib_top / r) = L_top / r := by
  simp only [paulTianCmDegree_def]; field_simp [hL, hr]; ring

/-- Exact Riemann–Roch bridge between `PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant` and
`PaperLib.AlgebraicGeometry.paulTianCmDegree`: substituting
$a_0 = L^n / n!$, $a_1 = -n (K_X \cdot L^{n-1}) / (2\,n!)$,
$b_0 = -\mathcal{L}^{n+1} / (n + 1)!$, and $b_1 = (K_{\mathcal{X}/C} \cdot \mathcal{L}^n) / (2\,n!)$
yields $\mathrm{DF}(a_0, a_1; b_0, b_1) = \frac{1}{(n + 1) L^n} \deg \lambda_{\mathrm{CM}}$. -/
theorem donaldsonFutakiInvariant_eq_paulTianCmDegree {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) (n : ℕ)
    (L_top K_L_top K_fib_top : ℝ) :
    donaldsonFutakiInvariant
        (L_fib_top / (n.factorial : ℝ))
        (-((n : ℝ) * K_fib_top) / (2 * (n.factorial : ℝ)))
        (-L_top / ((n + 1).factorial : ℝ))
        (K_L_top / (2 * (n.factorial : ℝ))) =
      paulTianCmDegree n L_top K_L_top L_fib_top K_fib_top / (((n : ℝ) + 1) * L_fib_top) := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsucc : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfac_succ : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [donaldsonFutakiInvariant_def, paulTianCmDegree_def, hfac_succ]
  field_simp [hL, hfac, hsucc]; ring

end PaulTianCmDegree

/-! ### Part 2: Fujita–Okounkov Volume Profile Integrals and Valuative Criteria -/

section FujitaOkounkovValuative

/-- Expected vanishing order $S(v, V, T) = V^{-1} \int_0^T v(x)\,dx$ of a volume profile
`v : ℝ → ℝ` with total volume `V` and pseudoeffective threshold `T`. -/
@[expose] noncomputable def expectedVanishingOrder (v : ℝ → ℝ) (V T : ℝ) : ℝ :=
  V⁻¹ * ∫ x in (0 : ℝ)..T, v x

/-- Explicit integral formula for `PaperLib.AlgebraicGeometry.expectedVanishingOrder`. -/
theorem expectedVanishingOrder_def (v : ℝ → ℝ) (V T : ℝ) :
    expectedVanishingOrder v V T = V⁻¹ * ∫ x in (0 : ℝ)..T, v x := rfl

/-- The identically zero volume profile has expected vanishing order `0`. -/
@[simp, grind =] theorem expectedVanishingOrder_zero_fun (V T : ℝ) :
    expectedVanishingOrder (fun _ ↦ 0) V T = 0 := by simp [expectedVanishingOrder_def]

/-- At vanishing threshold `T = 0`, the expected vanishing order is `0`. -/
@[simp, grind =] theorem expectedVanishingOrder_zero_threshold (v : ℝ → ℝ) (V : ℝ) :
    expectedVanishingOrder v V 0 = 0 := by simp [expectedVanishingOrder_def]

/-- Scaling the volume profile scales `expectedVanishingOrder` linearly. -/
theorem expectedVanishingOrder_smul (c : ℝ) (v : ℝ → ℝ) (V T : ℝ) :
    expectedVanishingOrder (fun x ↦ c * v x) V T = c * expectedVanishingOrder v V T := by
  rw [expectedVanishingOrder_def, expectedVanishingOrder_def, intervalIntegral.integral_const_mul]
  ring

/-- Jointly rescaling `v` and `V` by `c ≠ 0` leaves `expectedVanishingOrder` invariant. -/
theorem expectedVanishingOrder_rescale_volume {c : ℝ} (hc : c ≠ 0) (v : ℝ → ℝ) (V T : ℝ) :
    expectedVanishingOrder (fun x ↦ c * v x) (c * V) T = expectedVanishingOrder v V T := by
  rw [expectedVanishingOrder_def, expectedVanishingOrder_def, intervalIntegral.integral_const_mul,
    mul_inv]
  field_simp [hc]

/-- Expected vanishing order of a constant profile `v ≡ c`. -/
theorem expectedVanishingOrder_const (c V T : ℝ) :
    expectedVanishingOrder (fun _ ↦ c) V T = V⁻¹ * (T * c) := by simp [expectedVanishingOrder_def]

/-- Monotonicity of `expectedVanishingOrder` for integrable profiles on `[0, T]` with `0 < V` and
`0 ≤ T`. -/
theorem expectedVanishingOrder_mono {v₁ v₂ : ℝ → ℝ} {V T : ℝ} (hV : 0 < V) (hT : 0 ≤ T)
    (hv₁ : IntervalIntegrable v₁ volume 0 T) (hv₂ : IntervalIntegrable v₂ volume 0 T)
    (hle : ∀ x ∈ Set.Icc (0 : ℝ) T, v₁ x ≤ v₂ x) :
    expectedVanishingOrder v₁ V T ≤ expectedVanishingOrder v₂ V T := by
  rw [expectedVanishingOrder_def, expectedVanishingOrder_def]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hT hv₁ hv₂ hle)
    (inv_nonneg.mpr hV.le)

/-- Nonnegativity of `expectedVanishingOrder` for a nonnegative profile on `[0, T]` with `0 < V`
and `0 ≤ T`. -/
theorem expectedVanishingOrder_nonneg {v : ℝ → ℝ} {V T : ℝ} (hV : 0 < V) (hT : 0 ≤ T)
    (hv : ∀ x ∈ Set.Icc (0 : ℝ) T, 0 ≤ v x) :
    0 ≤ expectedVanishingOrder v V T :=
  mul_nonneg (inv_nonneg.mpr hV.le) (intervalIntegral.integral_nonneg hT hv)

/-- Sharp Fujita–Okounkov upper volume profile integral:
$\int_0^T \bigl(1 - (x / T)^n\bigr)\,dx = \frac{n}{n + 1} T$ for all $n \in \mathbb{N}$ and
$T \in \mathbb{R}$. -/
theorem integral_one_sub_div_pow (n : ℕ) (T : ℝ) :
    (∫ x in (0 : ℝ)..T, (1 - (x / T) ^ n)) = (n : ℝ) / ((n : ℝ) + 1) * T := by
  by_cases hT : T = 0
  · subst hT; simp
  · have h2 : IntervalIntegrable (fun x : ℝ ↦ (x / T) ^ n) volume 0 T :=
      ((continuous_id.div_const T).pow n).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub intervalIntegrable_const h2, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    have hpow : (∫ x in (0 : ℝ)..T, (x / T) ^ n) = T / ((n : ℝ) + 1) := by
      have hrew : (fun x : ℝ ↦ (x / T) ^ n) = fun x : ℝ ↦ (T ^ n)⁻¹ * x ^ n :=
        funext fun x ↦ by rw [div_pow, div_eq_inv_mul]
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero]
      have hTn : T ^ n ≠ 0 := pow_ne_zero n hT
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hTn, hn1]; ring
    rw [hpow]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]; ring

/-- Sharp Fujita–Okounkov lower volume profile integral:
$\int_0^T (1 - x / T)^n\,dx = \frac{T}{n + 1}$ for all $n \in \mathbb{N}$ and $T \in \mathbb{R}$. -/
theorem integral_pow_one_sub_div (n : ℕ) (T : ℝ) :
    (∫ x in (0 : ℝ)..T, (1 - x / T) ^ n) = T / ((n : ℝ) + 1) := by
  by_cases hT : T = 0
  · subst hT; simp
  · rw [intervalIntegral.integral_comp_sub_div (f := fun u : ℝ ↦ u ^ n) hT 1, div_self hT,
      sub_self, zero_div, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, smul_eq_mul]
    ring

/-- Exact expected vanishing order of the Fujita upper envelope $v(x) = V(1 - (x / T)^n)$ for
$V \neq 0$. -/
theorem expectedVanishingOrder_upperProfile {V : ℝ} (hV : V ≠ 0) (n : ℕ) (T : ℝ) :
    expectedVanishingOrder (fun x ↦ V * (1 - (x / T) ^ n)) V T =
      (n : ℝ) / ((n : ℝ) + 1) * T := by
  rw [expectedVanishingOrder_smul, expectedVanishingOrder_def, integral_one_sub_div_pow]
  field_simp [hV]

/-- Exact expected vanishing order of the Fujita lower envelope $v(x) = V(1 - x / T)^n$ for
$V \neq 0$. -/
theorem expectedVanishingOrder_lowerProfile {V : ℝ} (hV : V ≠ 0) (n : ℕ) (T : ℝ) :
    expectedVanishingOrder (fun x ↦ V * (1 - x / T) ^ n) V T = T / ((n : ℝ) + 1) := by
  rw [expectedVanishingOrder_smul, expectedVanishingOrder_def, integral_pow_one_sub_div]
  field_simp [hV]

/-- Fujita–Okounkov upper bound: any integrable profile satisfying
$v(x) \le V(1 - (x / T)^n)$ on $[0, T]$ ($V > 0$, $T \ge 0$) satisfies
$S(v, V, T) \le \frac{n}{n + 1} T$. -/
theorem expectedVanishingOrder_le_fujita_bound {v : ℝ → ℝ} {V T : ℝ} {n : ℕ}
    (hV : 0 < V) (hT : 0 ≤ T) (hv : IntervalIntegrable v volume 0 T)
    (hle : ∀ x ∈ Set.Icc (0 : ℝ) T, v x ≤ V * (1 - (x / T) ^ n)) :
    expectedVanishingOrder v V T ≤ (n : ℝ) / ((n : ℝ) + 1) * T := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ V * (1 - (x / T) ^ n)) volume 0 T :=
    (continuous_const.mul
      (continuous_const.sub ((continuous_id.div_const T).pow n))).intervalIntegrable 0 T
  exact (expectedVanishingOrder_mono hV hT hv hint hle).trans_eq
    (expectedVanishingOrder_upperProfile hV.ne' n T)

/-- Fujita–Okounkov lower bound: any integrable profile satisfying
$V(1 - x / T)^n \le v(x)$ on $[0, T]$ ($V > 0$, $T \ge 0$) satisfies
$\frac{T}{n + 1} \le S(v, V, T)$. -/
theorem fujita_lower_bound_le_expectedVanishingOrder {v : ℝ → ℝ} {V T : ℝ} {n : ℕ}
    (hV : 0 < V) (hT : 0 ≤ T) (hv : IntervalIntegrable v volume 0 T)
    (hge : ∀ x ∈ Set.Icc (0 : ℝ) T, V * (1 - x / T) ^ n ≤ v x) :
    T / ((n : ℝ) + 1) ≤ expectedVanishingOrder v V T := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ V * (1 - x / T) ^ n) volume 0 T :=
    (continuous_const.mul
      ((continuous_const.sub (continuous_id.div_const T)).pow n)).intervalIntegrable 0 T
  exact (expectedVanishingOrder_lowerProfile hV.ne' n T).symm.trans_le
    (expectedVanishingOrder_mono hV hT hint hv hge)

/-- Fujita–Li valuative $\beta$-invariant $\beta(E) = A_X(E) - S_L(E)$. -/
@[expose] def valuativeBeta (A S : ℝ) : ℝ := A - S

/-- Explicit subtraction formula for `PaperLib.AlgebraicGeometry.valuativeBeta`. -/
theorem valuativeBeta_def (A S : ℝ) : valuativeBeta A S = A - S := rfl

/-- When $A = S$, `valuativeBeta` vanishes. -/
@[simp, grind =] theorem valuativeBeta_self (A : ℝ) : valuativeBeta A A = 0 := by
  simp [valuativeBeta_def]

/-- When $S = 0$, `valuativeBeta A 0 = A`. -/
@[simp, grind =] theorem valuativeBeta_zero_right (A : ℝ) : valuativeBeta A 0 = A := by
  simp [valuativeBeta_def]

/-- When $A = 0$, `valuativeBeta 0 S = -S`. -/
@[simp, grind =] theorem valuativeBeta_zero_left (S : ℝ) : valuativeBeta 0 S = -S := by
  simp [valuativeBeta_def]

/-- `0 ≤ valuativeBeta A S ↔ S ≤ A`. -/
@[grind =] theorem valuativeBeta_nonneg_iff (A S : ℝ) :
    0 ≤ valuativeBeta A S ↔ S ≤ A := sub_nonneg

/-- `0 < valuativeBeta A S ↔ S < A`. -/
@[grind =] theorem valuativeBeta_pos_iff (A S : ℝ) :
    0 < valuativeBeta A S ↔ S < A := sub_pos

/-- Scalar homogeneity of `valuativeBeta`. -/
theorem valuativeBeta_scale (c A S : ℝ) :
    valuativeBeta (c * A) (c * S) = c * valuativeBeta A S := by simp only [valuativeBeta_def]; ring

/-- Odaka–Sano $\alpha$-criterion (semistable case): if $\alpha T \le A$,
$S \le \frac{n}{n + 1} T$ ($T \ge 0$), and $\frac{n}{n + 1} \le \alpha$, then
$0 \le \beta(A, S)$. -/
theorem valuativeBeta_nonneg_of_alpha_ge {n : ℕ} {α A S T : ℝ} (hT : 0 ≤ T)
    (hA : α * T ≤ A) (hS : S ≤ (n : ℝ) / ((n : ℝ) + 1) * T)
    (hα : (n : ℝ) / ((n : ℝ) + 1) ≤ α) : 0 ≤ valuativeBeta A S := by
  rw [valuativeBeta_def]; linarith [mul_le_mul_of_nonneg_right hα hT]

/-- Quantitative Odaka–Sano $\alpha$-bound: if $\alpha T \le A$ and
$S \le \frac{n}{n + 1} T$, then $\bigl(\alpha - \frac{n}{n + 1}\bigr) T \le \beta(A, S)$. -/
theorem valuativeBeta_ge_of_alpha_bound {n : ℕ} {α A S T : ℝ}
    (hA : α * T ≤ A) (hS : S ≤ (n : ℝ) / ((n : ℝ) + 1) * T) :
    (α - (n : ℝ) / ((n : ℝ) + 1)) * T ≤ valuativeBeta A S := by
  rw [valuativeBeta_def]; linarith

/-- Strict Odaka–Sano $\alpha$-criterion: if $\alpha T \le A$, $S \le \frac{n}{n + 1} T$, $T > 0$,
and $\frac{n}{n + 1} < \alpha$, then $0 < \beta(A, S)$. -/
theorem valuativeBeta_pos_of_alpha_gt {n : ℕ} {α A S T : ℝ} (hT : 0 < T)
    (hA : α * T ≤ A) (hS : S ≤ (n : ℝ) / ((n : ℝ) + 1) * T)
    (hα : (n : ℝ) / ((n : ℝ) + 1) < α) : 0 < valuativeBeta A S := by
  linarith [valuativeBeta_ge_of_alpha_bound hA hS, mul_pos (sub_pos.mpr hα) hT]

/-- Combined Fujita–Okounkov and Odaka–Sano criterion directly from a volume profile `v` on
`[0, T]`. -/
theorem valuativeBeta_expectedVanishingOrder_pos_of_alpha_gt {v : ℝ → ℝ} {V T α A : ℝ} {n : ℕ}
    (hV : 0 < V) (hT : 0 < T) (hv : IntervalIntegrable v volume 0 T)
    (hle : ∀ x ∈ Set.Icc (0 : ℝ) T, v x ≤ V * (1 - (x / T) ^ n))
    (hA : α * T ≤ A) (hα : (n : ℝ) / ((n : ℝ) + 1) < α) :
    0 < valuativeBeta A (expectedVanishingOrder v V T) :=
  valuativeBeta_pos_of_alpha_gt hT hA (expectedVanishingOrder_le_fujita_bound hV hT.le hv hle) hα

/-- Sharpness of the Odaka–Sano threshold $\alpha = \frac{n}{n + 1}$: on the Fujita upper envelope
with $A = \frac{n}{n + 1} T$, the valuative $\beta$-invariant vanishes identically. -/
theorem valuativeBeta_expectedVanishingOrder_eq_zero_at_threshold {V : ℝ} (hV : V ≠ 0)
    (n : ℕ) (T : ℝ) :
    valuativeBeta ((n : ℝ) / ((n : ℝ) + 1) * T)
      (expectedVanishingOrder (fun x ↦ V * (1 - (x / T) ^ n)) V T) = 0 := by
  rw [expectedVanishingOrder_upperProfile hV n T, valuativeBeta_self]

/-- Conical log valuative $\beta$-invariant for a log Fano pair $(X, (1 - \beta) D)$ with
$D \sim_{\mathbb{Q}} -r K_X$:
$\beta_{\mathrm{con}}(A, \mathrm{ord}_D, S; r, \beta) =
A - (1 - \beta)\,\mathrm{ord}_D - \bigl(1 - r(1 - \beta)\bigr) S$. -/
@[expose] def conicalBeta (A ordD S r β : ℝ) : ℝ :=
  A - (1 - β) * ordD - (1 - r * (1 - β)) * S

/-- Explicit formula for `PaperLib.AlgebraicGeometry.conicalBeta`. -/
theorem conicalBeta_def (A ordD S r β : ℝ) :
    conicalBeta A ordD S r β = A - (1 - β) * ordD - (1 - r * (1 - β)) * S := rfl

/-- At cone angle $\beta = 1$, `conicalBeta` reduces to `valuativeBeta A S`. -/
@[simp, grind =] theorem conicalBeta_one (A ordD S r : ℝ) :
    conicalBeta A ordD S r 1 = valuativeBeta A S := by simp [conicalBeta_def, valuativeBeta_def]

/-- For anticanonical boundary $r = 1$ at $\beta = 0$, `conicalBeta` equals $A - \mathrm{ord}_D$. -/
@[simp, grind =] theorem conicalBeta_zero_r_one (A ordD S : ℝ) :
    conicalBeta A ordD S 1 0 = A - ordD := by simp [conicalBeta_def]

/-- For $r = 1$, `conicalBeta` is the exact affine combination
$(1 - \beta)(A - \mathrm{ord}_D) + \beta (A - S)$. -/
theorem conicalBeta_r_one_eq_convex (A ordD S β : ℝ) :
    conicalBeta A ordD S 1 β = (1 - β) * (A - ordD) + β * valuativeBeta A S := by
  simp only [conicalBeta_def, valuativeBeta_def]; ring

/-- At the log Calabi–Yau boundary $\beta = 1 - r^{-1}$ ($r \neq 0$), `conicalBeta` equals the
log discrepancy $A - r^{-1}\mathrm{ord}_D$ of $(X, r^{-1} D)$. -/
theorem conicalBeta_logCY_threshold {r : ℝ} (hr : r ≠ 0) (A ordD S : ℝ) :
    conicalBeta A ordD S r (1 - r⁻¹) = A - r⁻¹ * ordD := by
  simp only [conicalBeta_def]; field_simp [hr]; ring

/-- General convex interpolation between the log Calabi–Yau threshold ($c = 0$) and the unperturbed
Fano threshold ($c = 1$) via $c = 1 - r(1 - \beta)$ ($r \neq 0$). -/
theorem conicalBeta_eq_convex_logCY {r : ℝ} (hr : r ≠ 0) (A ordD S β : ℝ) :
    conicalBeta A ordD S r β =
      (1 - (1 - r * (1 - β))) * (A - r⁻¹ * ordD) +
        (1 - r * (1 - β)) * valuativeBeta A S := by
  simp only [conicalBeta_def, valuativeBeta_def]; field_simp [hr]; ring

/-- Affine interpolation identity for `conicalBeta` in the cone-angle parameter $\beta$. -/
theorem conicalBeta_affine_comb (A ordD S r β₀ β₁ t : ℝ) :
    conicalBeta A ordD S r ((1 - t) * β₀ + t * β₁) =
      (1 - t) * conicalBeta A ordD S r β₀ + t * conicalBeta A ordD S r β₁ := by
  simp only [conicalBeta_def]; ring

/-- Odaka–Sun conical $\alpha$-window (semistable case): for $D \sim_{\mathbb{Q}} -r K_X$
($r > 0$), $n \ge 1$, and $\frac{r - 1}{r} \le \beta \le \frac{r - 1 + \frac{n + 1}{n}\alpha}{r}$,
if $\alpha T \le A - (1 - \beta)\mathrm{ord}_D$ and $S \le \frac{n}{n + 1} T$ ($T \ge 0$), then
$0 \le \mathrm{conicalBeta}(A, \mathrm{ord}_D, S, r, \beta)$. -/
theorem conicalBeta_nonneg_of_alpha_window {n : ℕ} (hn : 1 ≤ n) {r α A ordD S T β : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T)
    (hβ_lo : (r - 1) / r ≤ β) (hβ_hi : β ≤ (r - 1 + (((n : ℝ) + 1) / (n : ℝ)) * α) / r)
    (hA : α * T ≤ A - (1 - β) * ordD) (hS : S ≤ (n : ℝ) / ((n : ℝ) + 1) * T) :
    0 ≤ conicalBeta A ordD S r β := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc_nonneg : 0 ≤ 1 - r * (1 - β) := by linarith [(div_le_iff₀ hr).mp hβ_lo]
  have hc_hi : 1 - r * (1 - β) ≤ (((n : ℝ) + 1) / (n : ℝ)) * α := by
    linarith [(le_div_iff₀ hr).mp hβ_hi]
  have hprod : (1 - r * (1 - β)) * ((n : ℝ) / ((n : ℝ) + 1)) ≤ α := by
    have h1 := mul_le_mul_of_nonneg_right hc_hi (div_nonneg hn_pos.le hn1_pos.le)
    have hc : (((n : ℝ) + 1) / (n : ℝ)) * α * ((n : ℝ) / ((n : ℝ) + 1)) = α := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    linarith
  rw [conicalBeta_def]
  have hS_mul := mul_le_mul_of_nonneg_left hS hc_nonneg
  have hT_mul := mul_le_mul_of_nonneg_right hprod hT
  linarith

/-- Odaka–Sun conical $\alpha$-window (strictly stable case): for $D \sim_{\mathbb{Q}} -r K_X$
($r > 0$), $n \ge 1$, and $\frac{r - 1}{r} < \beta < \frac{r - 1 + \frac{n + 1}{n}\alpha}{r}$,
if $\alpha T \le A - (1 - \beta)\mathrm{ord}_D$ and $S \le \frac{n}{n + 1} T$ ($T > 0$), then
$0 < \mathrm{conicalBeta}(A, \mathrm{ord}_D, S, r, \beta)$. -/
theorem conicalBeta_pos_of_alpha_window {n : ℕ} (hn : 1 ≤ n) {r α A ordD S T β : ℝ}
    (hr : 0 < r) (hT : 0 < T)
    (hβ_lo : (r - 1) / r < β) (hβ_hi : β < (r - 1 + (((n : ℝ) + 1) / (n : ℝ)) * α) / r)
    (hA : α * T ≤ A - (1 - β) * ordD) (hS : S ≤ (n : ℝ) / ((n : ℝ) + 1) * T) :
    0 < conicalBeta A ordD S r β := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc_pos : 0 < 1 - r * (1 - β) := by linarith [(div_lt_iff₀ hr).mp hβ_lo]
  have hc_hi : 1 - r * (1 - β) < (((n : ℝ) + 1) / (n : ℝ)) * α := by
    linarith [(lt_div_iff₀ hr).mp hβ_hi]
  have hprod : (1 - r * (1 - β)) * ((n : ℝ) / ((n : ℝ) + 1)) < α := by
    have h1 := mul_lt_mul_of_pos_right hc_hi (div_pos hn_pos hn1_pos)
    have hc : (((n : ℝ) + 1) / (n : ℝ)) * α * ((n : ℝ) / ((n : ℝ) + 1)) = α := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    linarith
  rw [conicalBeta_def]
  have hS_mul := mul_le_mul_of_nonneg_left hS hc_pos.le
  have hT_mul := mul_lt_mul_of_pos_right hprod hT
  linarith

/-- Plt boundary reduction: when $0 \le \mathrm{ord}_D$, $0 \le \beta$, and
$\alpha T \le A - \mathrm{ord}_D$, the log discrepancy bound
$\alpha T \le A - (1 - \beta)\mathrm{ord}_D$ holds automatically, yielding strict positivity across
the Odaka–Sun cone-angle window. -/
theorem conicalBeta_pos_of_plt_alpha_window {n : ℕ} (hn : 1 ≤ n) {r α A ordD S T β : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hord : 0 ≤ ordD) (hβ_nonneg : 0 ≤ β)
    (hβ_lo : (r - 1) / r < β) (hβ_hi : β < (r - 1 + (((n : ℝ) + 1) / (n : ℝ)) * α) / r)
    (hplt : α * T ≤ A - ordD) (hS : S ≤ (n : ℝ) / ((n : ℝ) + 1) * T) :
    0 < conicalBeta A ordD S r β :=
  conicalBeta_pos_of_alpha_window hn hr hT hβ_lo hβ_hi (by nlinarith) hS

/-- Explicit uniform plt small-$\beta$ stability threshold: for anticanonical $D \sim_{\mathbb{Q}}
-K_X$ ($r = 1$), if $0 \le A$, $\delta T \le A - \mathrm{ord}_D$ with $\delta > 0$, $T > 0$, and
$S \le \frac{n}{n + 1} T$, then `conicalBeta A ordD S 1 β > 0` for every cone angle
$0 < \beta < \frac{(n + 1)\delta}{(n + 1)\delta + n}$. -/
theorem conicalBeta_pos_of_plt_small_beta {n : ℕ} {δ A ordD S T β : ℝ}
    (hδ : 0 < δ) (hT : 0 < T) (hA_nonneg : 0 ≤ A)
    (hplt : δ * T ≤ A - ordD) (hS : S ≤ (n : ℝ) / ((n : ℝ) + 1) * T)
    (hβ_pos : 0 < β) (hβ_lt : β < (((n : ℝ) + 1) * δ) / (((n : ℝ) + 1) * δ + (n : ℝ))) :
    0 < conicalBeta A ordD S 1 β := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden_pos : 0 < ((n : ℝ) + 1) * δ + (n : ℝ) := by positivity
  have hβ_lt_one : β < 1 :=
    hβ_lt.trans_le ((div_le_one hden_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hbound : β * (δ + (n : ℝ) / ((n : ℝ) + 1)) < δ := by
    have hdiv := div_lt_div_of_pos_right ((lt_div_iff₀ hden_pos).mp hβ_lt) hn1_pos
    have hlhs : β * (((n : ℝ) + 1) * δ + (n : ℝ)) / ((n : ℝ) + 1) =
        β * (δ + (n : ℝ) / ((n : ℝ) + 1)) := by field_simp [hn1_pos.ne']
    have hrhs : ((n : ℝ) + 1) * δ / ((n : ℝ) + 1) = δ := by field_simp [hn1_pos.ne']
    linarith
  rw [conicalBeta_r_one_eq_convex, valuativeBeta_def]
  have h1 := mul_le_mul_of_nonneg_left hplt (sub_pos.mpr hβ_lt_one).le
  have h2 : β * (-((n : ℝ) / ((n : ℝ) + 1)) * T) ≤ β * (A - S) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
  have h3 := mul_pos (sub_pos.mpr hbound) hT
  linarith

end FujitaOkounkovValuative

/-! ### Part 3: Common-Roof CM Degree Difference Inequalities & Minimality Uniqueness -/

section CommonRoofCmMinimality

/-- Telescoping sum for a sequence `a : ℕ → ℝ` modeling mixed top intersection numbers
$a_j = (\pi_1^*\mathcal{L}_1)^{n+1-j} \cdot (\pi_2^*\mathcal{L}_2)^j$ on a common resolution
roof. -/
theorem roof_telescoping_sum (n : ℕ) (a : ℕ → ℝ) :
    a 0 - a (n + 1) = ∑ j ∈ Finset.range (n + 1), (a j - a (j + 1)) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring

/-- Weighted second-difference roof identity:
$(a_0 - a_{n+1}) - (n + 1)(a_n - a_{n+1}) =
\sum_{k=0}^{n-1} (k + 1)\bigl((a_k - a_{k+1}) - (a_{k+1} - a_{k+2})\bigr)$. -/
theorem roof_top_sub_mul_succ_eq_weighted_sum (n : ℕ) (a : ℕ → ℝ) :
    (a 0 - a (n + 1)) - ((n : ℝ) + 1) * (a n - a (n + 1)) =
      ∑ k ∈ Finset.range n,
        ((k : ℝ) + 1) * ((a k - a (k + 1)) - (a (k + 1) - a (k + 2))) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring

/-- Flipped-sign weighted second-difference roof identity used in KSBA canonical CM minimality:
$(n + 1)(a_n - a_{n+1}) - (a_0 - a_{n+1}) =
\sum_{k=0}^{n-1} (k + 1)\bigl((a_{k+1} - a_{k+2}) - (a_k - a_{k+1})\bigr)$. -/
theorem roof_mul_succ_sub_top_eq_weighted_sum (n : ℕ) (a : ℕ → ℝ) :
    ((n : ℝ) + 1) * (a n - a (n + 1)) - (a 0 - a (n + 1)) =
      ∑ k ∈ Finset.range n,
        ((k : ℝ) + 1) * ((a (k + 1) - a (k + 2)) - (a k - a (k + 1))) := by
  have h := roof_top_sub_mul_succ_eq_weighted_sum n a
  have hneg :
      -(∑ k ∈ Finset.range n,
          ((k : ℝ) + 1) * ((a k - a (k + 1)) - (a (k + 1) - a (k + 2)))) =
        ∑ k ∈ Finset.range n,
          ((k : ℝ) + 1) * ((a (k + 1) - a (k + 2)) - (a k - a (k + 1))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Exact Fano CM degree difference between an anticanonical Fano filling $(\mathcal{X},
-K_{\mathcal{X}/C})$ and a rival polarized filling $(\mathcal{X}', \mathcal{L}')$ with the same
general fiber $(X, -K_X)$ ($L^n \neq 0$). -/
theorem paulTianCmDegree_fano_sub {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) (n : ℕ)
    (L_top L'_top K_L'_top : ℝ) :
    paulTianCmDegree n L'_top K_L'_top L_fib_top (-L_fib_top) -
      paulTianCmDegree n L_top (-L_top) L_fib_top (-L_fib_top) =
      (L_top - L'_top) + ((n : ℝ) + 1) * (K_L'_top + L'_top) := by
  rw [paulTianCmDegree_fano hL n L_top, paulTianCmDegree_def]; field_simp [hL]; ring

/-- Anticanonical Fano CM degree difference: when the rival filling is also anticanonically
polarized, the CM difference equals $(-K_{\mathcal{X}/C})^{n+1} - (-K_{\mathcal{X}'/C})^{n+1}$. -/
theorem paulTianCmDegree_fano_anticanonical_sub {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) (n : ℕ)
    (L_top L'_top : ℝ) :
    paulTianCmDegree n L'_top (-L'_top) L_fib_top (-L_fib_top) -
      paulTianCmDegree n L_top (-L_top) L_fib_top (-L_fib_top) = L_top - L'_top := by
  rw [paulTianCmDegree_fano hL n L_top, paulTianCmDegree_fano hL n L'_top]; ring

/-- Weak Fano CM minimality from anticanonical self-intersection dominance
$(-K_{\mathcal{X}'/C})^{n+1} \le (-K_{\mathcal{X}/C})^{n+1}$. -/
theorem paulTianCmDegree_fano_le {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) {n : ℕ}
    {L_top L'_top : ℝ} (hle : L'_top ≤ L_top) :
    paulTianCmDegree n L_top (-L_top) L_fib_top (-L_fib_top) ≤
      paulTianCmDegree n L'_top (-L'_top) L_fib_top (-L_fib_top) := by
  linarith [paulTianCmDegree_fano_anticanonical_sub hL n L_top L'_top]

/-- Strict Fano CM minimality from strict anticanonical self-intersection dominance
$(-K_{\mathcal{X}'/C})^{n+1} < (-K_{\mathcal{X}/C})^{n+1}$. -/
theorem paulTianCmDegree_fano_lt {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) {n : ℕ}
    {L_top L'_top : ℝ} (hlt : L'_top < L_top) :
    paulTianCmDegree n L_top (-L_top) L_fib_top (-L_fib_top) <
      paulTianCmDegree n L'_top (-L'_top) L_fib_top (-L_fib_top) := by
  linarith [paulTianCmDegree_fano_anticanonical_sub hL n L_top L'_top]

/-- Common-roof decomposition of the Fano CM degree difference:
$\Delta_{\mathrm{CM}} = (n + 1)\Delta_{\mathrm{top}} -
\sum_{k=0}^{n-1} (k + 1)\bigl((a_{k+1} - a_{k+2}) - (a_k - a_{k+1})\bigr)$. -/
theorem paulTianCmDegree_fano_sub_roof {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) (n : ℕ)
    (a : ℕ → ℝ) (L_top L'_top K_L'_top Δ_top : ℝ)
    (h0 : a 0 = L_top) (hn1 : a (n + 1) = L'_top)
    (hdiscr : K_L'_top + L'_top = Δ_top - (a n - a (n + 1))) :
    paulTianCmDegree n L'_top K_L'_top L_fib_top (-L_fib_top) -
      paulTianCmDegree n L_top (-L_top) L_fib_top (-L_fib_top) =
      ((n : ℝ) + 1) * Δ_top -
        ∑ k ∈ Finset.range n,
          ((k : ℝ) + 1) * ((a (k + 1) - a (k + 2)) - (a k - a (k + 1))) := by
  rw [paulTianCmDegree_fano_sub hL n L_top L'_top K_L'_top, hdiscr, ← h0, ← hn1,
    ← roof_mul_succ_sub_top_eq_weighted_sum n a]
  ring

/-- Weak Fano common-roof CM minimality under the Odaka–Sano $\alpha \ge \frac{n}{n + 1}$ bound. -/
theorem paulTianCmDegree_fano_le_of_roof_alpha {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) {n : ℕ}
    {a : ℕ → ℝ} {L_top L'_top K_L'_top Δ_top α T : ℝ}
    (h0 : a 0 = L_top) (hn1 : a (n + 1) = L'_top)
    (hdiscr : K_L'_top + L'_top = Δ_top - (a n - a (n + 1)))
    (hT : 0 ≤ T) (hΔ : α * T ≤ Δ_top)
    (hroof : ∑ k ∈ Finset.range n,
        ((k : ℝ) + 1) * ((a (k + 1) - a (k + 2)) - (a k - a (k + 1))) ≤ (n : ℝ) * T)
    (hα : (n : ℝ) / ((n : ℝ) + 1) ≤ α) :
    paulTianCmDegree n L_top (-L_top) L_fib_top (-L_fib_top) ≤
      paulTianCmDegree n L'_top K_L'_top L_fib_top (-L_fib_top) := by
  have hsub := paulTianCmDegree_fano_sub_roof hL n a L_top L'_top K_L'_top Δ_top h0 hn1 hdiscr
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hαn : (n : ℝ) ≤ ((n : ℝ) + 1) * α := by linarith [(div_le_iff₀ hn1_pos).mp hα]
  have h1 := mul_le_mul_of_nonneg_right hαn hT
  have h2 := mul_le_mul_of_nonneg_left hΔ hn1_pos.le
  linarith

/-- Strict Fano common-roof CM minimality under the strict Odaka–Sano $\alpha > \frac{n}{n + 1}$
bound with nontrivial modification threshold $T > 0$. -/
theorem paulTianCmDegree_fano_lt_of_roof_alpha {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) {n : ℕ}
    {a : ℕ → ℝ} {L_top L'_top K_L'_top Δ_top α T : ℝ}
    (h0 : a 0 = L_top) (hn1 : a (n + 1) = L'_top)
    (hdiscr : K_L'_top + L'_top = Δ_top - (a n - a (n + 1)))
    (hT : 0 < T) (hΔ : α * T ≤ Δ_top)
    (hroof : ∑ k ∈ Finset.range n,
        ((k : ℝ) + 1) * ((a (k + 1) - a (k + 2)) - (a k - a (k + 1))) ≤ (n : ℝ) * T)
    (hα : (n : ℝ) / ((n : ℝ) + 1) < α) :
    paulTianCmDegree n L_top (-L_top) L_fib_top (-L_fib_top) <
      paulTianCmDegree n L'_top K_L'_top L_fib_top (-L_fib_top) := by
  have hsub := paulTianCmDegree_fano_sub_roof hL n a L_top L'_top K_L'_top Δ_top h0 hn1 hdiscr
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hαn : (n : ℝ) < ((n : ℝ) + 1) * α := by linarith [(div_lt_iff₀ hn1_pos).mp hα]
  have h1 := mul_lt_mul_of_pos_right hαn hT
  have h2 := mul_le_mul_of_nonneg_left hΔ hn1_pos.le
  linarith

/-- Exact Calabi–Yau CM degree difference ($K_X \cdot L^{n-1} = 0$, $K_{\mathcal{X}/C} \cdot
\mathcal{L}^n = 0$): $\Delta_{\mathrm{CM}} = (n + 1)(K_{\mathcal{X}'/C} \cdot \mathcal{L}'^n)$. -/
theorem paulTianCmDegree_calabiYau_sub (n : ℕ) (L_top L'_top K_L'_top L_fib_top : ℝ) :
    paulTianCmDegree n L'_top K_L'_top L_fib_top 0 -
      paulTianCmDegree n L_top 0 L_fib_top 0 = ((n : ℝ) + 1) * K_L'_top := by
  simp only [paulTianCmDegree_calabiYau, mul_zero, sub_zero]

/-- Weak Calabi–Yau CM minimality: a filling with $K_{\mathcal{X}/C} \equiv 0$ minimizes
`paulTianCmDegree` against any rival filling satisfying
$K_{\mathcal{X}'/C} \cdot \mathcal{L}'^n \ge 0$. -/
theorem paulTianCmDegree_calabiYau_le {n : ℕ} {L_top L'_top K_L'_top L_fib_top : ℝ}
    (hK : 0 ≤ K_L'_top) :
    paulTianCmDegree n L_top 0 L_fib_top 0 ≤
      paulTianCmDegree n L'_top K_L'_top L_fib_top 0 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  linarith [paulTianCmDegree_calabiYau_sub n L_top L'_top K_L'_top L_fib_top,
    mul_nonneg hn1.le hK]

/-- Strict Calabi–Yau CM minimality: when the rival filling has strictly positive discrepancy
$K_{\mathcal{X}'/C} \cdot \mathcal{L}'^n > 0$ (as holds for any non-isomorphic filling of a klt
Calabi–Yau family), `paulTianCmDegree` is strictly minimized. -/
theorem paulTianCmDegree_calabiYau_lt {n : ℕ} {L_top L'_top K_L'_top L_fib_top : ℝ}
    (hK : 0 < K_L'_top) :
    paulTianCmDegree n L_top 0 L_fib_top 0 <
      paulTianCmDegree n L'_top K_L'_top L_fib_top 0 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  linarith [paulTianCmDegree_calabiYau_sub n L_top L'_top K_L'_top L_fib_top, mul_pos hn1 hK]

/-- Nodal slc Calabi–Yau sharpness: two distinct fillings with $K_{\mathcal{X}/C} \equiv 0$ and
$K_{\mathcal{X}'/C} \equiv 0$ (even with $L_{\mathrm{top}} \neq L'_{\mathrm{top}}$) have identical
CM degree `0`, showing that klt strict discrepancy positivity cannot be dropped. -/
theorem paulTianCmDegree_calabiYau_eq_of_crepant (n : ℕ) (L_top L'_top L_fib_top : ℝ) :
    paulTianCmDegree n L_top 0 L_fib_top 0 = paulTianCmDegree n L'_top 0 L_fib_top 0 := by simp

/-- Exact KSBA canonical CM degree difference between a canonical model filling
$(\mathcal{X}, K_{\mathcal{X}/C})$ and a rival polarized filling $(\mathcal{X}', \mathcal{L}')$
with the same general fiber $(X, K_X)$ ($L^n \neq 0$). -/
theorem paulTianCmDegree_canonical_sub {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) (n : ℕ)
    (L_top L'_top K_L'_top : ℝ) :
    paulTianCmDegree n L'_top K_L'_top L_fib_top L_fib_top -
      paulTianCmDegree n L_top L_top L_fib_top L_fib_top =
      ((n : ℝ) + 1) * (K_L'_top - L'_top) + (L'_top - L_top) := by
  rw [paulTianCmDegree_canonical hL n L_top, paulTianCmDegree_def]; field_simp [hL]; ring

/-- Common-roof decomposition of the KSBA canonical CM degree difference:
$\Delta_{\mathrm{CM}} = (n + 1)\Delta_{\mathrm{top}} +
\sum_{k=0}^{n-1} (k + 1)\bigl((a_{k+1} - a_{k+2}) - (a_k - a_{k+1})\bigr)$. -/
theorem paulTianCmDegree_canonical_sub_roof {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) (n : ℕ)
    (a : ℕ → ℝ) (L_top L'_top K_L'_top Δ_top : ℝ)
    (h0 : a 0 = L_top) (hn1 : a (n + 1) = L'_top)
    (hdiscr : K_L'_top - L'_top = Δ_top + (a n - a (n + 1))) :
    paulTianCmDegree n L'_top K_L'_top L_fib_top L_fib_top -
      paulTianCmDegree n L_top L_top L_fib_top L_fib_top =
      ((n : ℝ) + 1) * Δ_top +
        ∑ k ∈ Finset.range n,
          ((k : ℝ) + 1) * ((a (k + 1) - a (k + 2)) - (a k - a (k + 1))) := by
  rw [paulTianCmDegree_canonical_sub hL n L_top L'_top K_L'_top, hdiscr, ← h0, ← hn1,
    ← roof_mul_succ_sub_top_eq_weighted_sum n a]
  ring

/-- Weak KSBA canonical CM minimality (Wang–Xu / Odaka): under effective discrepancy
$0 \le \Delta_{\mathrm{top}}$ and vertical Hodge-index concavity
$a_k - a_{k+1} \le a_{k+1} - a_{k+2}$ for all $k < n$, the canonical model minimizes
`paulTianCmDegree`. -/
theorem paulTianCmDegree_canonical_le_of_roof {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) {n : ℕ}
    {a : ℕ → ℝ} {L_top L'_top K_L'_top Δ_top : ℝ}
    (h0 : a 0 = L_top) (hn1 : a (n + 1) = L'_top)
    (hdiscr : K_L'_top - L'_top = Δ_top + (a n - a (n + 1)))
    (hΔ : 0 ≤ Δ_top)
    (hconcave : ∀ k < n, a k - a (k + 1) ≤ a (k + 1) - a (k + 2)) :
    paulTianCmDegree n L_top L_top L_fib_top L_fib_top ≤
      paulTianCmDegree n L'_top K_L'_top L_fib_top L_fib_top := by
  have hsub := paulTianCmDegree_canonical_sub_roof hL n a L_top L'_top K_L'_top Δ_top h0 hn1 hdiscr
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum : 0 ≤ ∑ k ∈ Finset.range n,
      ((k : ℝ) + 1) * ((a (k + 1) - a (k + 2)) - (a k - a (k + 1))) :=
    Finset.sum_nonneg fun k hk ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr (hconcave k (Finset.mem_range.mp hk)))
  linarith [mul_nonneg hn1_pos.le hΔ]

/-- Strict KSBA canonical CM minimality: if in addition either $0 < \Delta_{\mathrm{top}}$ or some
vertical self-intersection term is strictly negative ($a_k - a_{k+1} < a_{k+1} - a_{k+2}$ for some
$k < n$), then the canonical model strictly minimizes `paulTianCmDegree`. -/
theorem paulTianCmDegree_canonical_lt_of_roof {L_fib_top : ℝ} (hL : L_fib_top ≠ 0) {n : ℕ}
    {a : ℕ → ℝ} {L_top L'_top K_L'_top Δ_top : ℝ}
    (h0 : a 0 = L_top) (hn1 : a (n + 1) = L'_top)
    (hdiscr : K_L'_top - L'_top = Δ_top + (a n - a (n + 1)))
    (hΔ : 0 ≤ Δ_top)
    (hconcave : ∀ k < n, a k - a (k + 1) ≤ a (k + 1) - a (k + 2))
    (hstrict : 0 < Δ_top ∨ ∃ k < n, a k - a (k + 1) < a (k + 1) - a (k + 2)) :
    paulTianCmDegree n L_top L_top L_fib_top L_fib_top <
      paulTianCmDegree n L'_top K_L'_top L_fib_top L_fib_top := by
  have hsub := paulTianCmDegree_canonical_sub_roof hL n a L_top L'_top K_L'_top Δ_top h0 hn1 hdiscr
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hterm : ∀ k ∈ Finset.range n,
      0 ≤ ((k : ℝ) + 1) * ((a (k + 1) - a (k + 2)) - (a k - a (k + 1))) := fun k hk ↦
    mul_nonneg (by positivity) (sub_nonneg.mpr (hconcave k (Finset.mem_range.mp hk)))
  rcases hstrict with hΔ_pos | ⟨k₀, hk₀, hlt⟩
  · linarith [Finset.sum_nonneg hterm, mul_pos hn1_pos hΔ_pos]
  · have hsum_pos := Finset.sum_pos' hterm
      ⟨k₀, Finset.mem_range.mpr hk₀, mul_pos (by positivity) (sub_pos.mpr hlt)⟩
    linarith [mul_nonneg hn1_pos.le hΔ]

/-- An element `x ∈ S` strictly minimizes `f : α → β` on `S` modulo a relation `R` when
`f x < f y` for every `y ∈ S` not `R`-related to `x`. -/
@[expose] def IsStrictMinimizerMod {α β : Type*} [LT β] (R : α → α → Prop) (S : Set α)
    (f : α → β) (x : α) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ¬ R x y → f x < f y

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.IsStrictMinimizerMod`. -/
theorem isStrictMinimizerMod_def {α β : Type*} [LT β] (R : α → α → Prop) (S : Set α)
    (f : α → β) (x : α) :
    IsStrictMinimizerMod R S f x = (x ∈ S ∧ ∀ y ∈ S, ¬ R x y → f x < f y) := rfl

/-- Characterization of `PaperLib.AlgebraicGeometry.IsStrictMinimizerMod`. -/
@[grind =] theorem isStrictMinimizerMod_iff {α β : Type*} [LT β] {R : α → α → Prop}
    {S : Set α} {f : α → β} {x : α} :
    IsStrictMinimizerMod R S f x ↔ x ∈ S ∧ ∀ y ∈ S, ¬ R x y → f x < f y := Iff.rfl

/-- Any element `x₂ ∈ S` with `f x₂ ≤ f x₁` must be `R`-equivalent to any strict minimizer `x₁`
modulo `R`. -/
theorem IsStrictMinimizerMod.rel_of_le {α β : Type*} [Preorder β] {R : α → α → Prop}
    {S : Set α} {f : α → β} {x₁ x₂ : α}
    (hx₁ : IsStrictMinimizerMod R S f x₁) (hx₂ : x₂ ∈ S) (hle : f x₂ ≤ f x₁) : R x₁ x₂ := by
  by_contra hnot; exact not_lt_of_ge hle (hx₁.2 x₂ hx₂ hnot)

/-- Abstract CM-minimality uniqueness: if `x₁` and `x₂` both strictly minimize `f : α → β` on `S`
modulo a symmetric relation `R` (e.g. isomorphism of fillings in a fixed punctured-family class),
then `R x₁ x₂`. -/
theorem IsStrictMinimizerMod.rel_of_strictMinimizerMod {α β : Type*} [Preorder β]
    {R : α → α → Prop} [Std.Symm R] {S : Set α} {f : α → β} {x₁ x₂ : α}
    (hx₁ : IsStrictMinimizerMod R S f x₁) (hx₂ : IsStrictMinimizerMod R S f x₂) : R x₁ x₂ := by
  by_contra hnot
  exact lt_asymm (hx₁.2 x₂ hx₂.1 hnot) (hx₂.2 x₁ hx₁.1 fun h ↦ hnot (Std.Symm.symm _ _ h))

/-- If `f` is `R`-invariant, every strict minimizer modulo `R` is a global weak minimizer on `S`. -/
theorem IsStrictMinimizerMod.le_all_of_invariant {α β : Type*} [Preorder β]
    {R : α → α → Prop} {S : Set α} {f : α → β} {x : α}
    (hinv : ∀ a b, R a b → f a = f b) (hx : IsStrictMinimizerMod R S f x) :
    ∀ y ∈ S, f x ≤ f y := fun y hy ↦ by
  by_cases hxy : R x y
  · exact (hinv x y hxy).le
  · exact (hx.2 y hy hxy).le

end CommonRoofCmMinimality

/-! ### Part 4: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Explicit `n = 1` Fano CM degree witness ($\mathbb{P}^1$ family with $L^1 = 2$, $K_X = -2$,
$\mathcal{L}^2 = 4$, $K_{\mathcal{X}/C} \cdot \mathcal{L} = -4$), verifying both the Fano
specialization `-4` and invariance under vertical twist by `c = 3`. -/
theorem paulTianCmDegree_p1_fano_eval :
    paulTianCmDegree 1 4 (-4) 2 (-2) = -4 ∧
      paulTianCmDegree 1 (4 + 2 * 3 * 2) (-4 + 1 * 3 * (-2)) 2 (-2) = -4 := by
  have hf := paulTianCmDegree_fano (by norm_num : (2 : ℝ) ≠ 0) 1 4
  have htw := paulTianCmDegree_verticalTwist (by norm_num : (2 : ℝ) ≠ 0) 1 4 (-4) (-2) 3
  norm_num at hf htw ⊢
  exact ⟨hf, by linarith⟩

/-- Explicit `n = 2` Calabi–Yau CM witness (K3 surface family, $L^2 = 2$, $K_{\mathrm{fib}} = 0$):
strictly positive CM degree `15` for a rival filling with discrepancy `5`, contrasted with nodal
slc equality `0 = 0` for a distinct crepant filling with $L'_{\mathrm{top}} = 7 \neq 1$. -/
theorem paulTianCmDegree_k3_calabiYau_eval :
    paulTianCmDegree 2 1 0 2 0 < paulTianCmDegree 2 7 5 2 0 ∧
      paulTianCmDegree 2 7 5 2 0 = 15 ∧
      paulTianCmDegree 2 1 0 2 0 = paulTianCmDegree 2 7 0 2 0 :=
  ⟨paulTianCmDegree_calabiYau_lt (by norm_num),
    by rw [paulTianCmDegree_calabiYau]; norm_num,
    paulTianCmDegree_calabiYau_eq_of_crepant 2 1 7 2⟩

/-- Explicit `n = 2` KSBA canonical surface witness: canonical filling with $L^2 = 1$,
$K_{\mathcal{X}/C}^3 = 3$ vs.\ a rival common-roof sequence $a = (3, 3, 2, 0)$ yielding strictly
larger CM degree. -/
theorem paulTianCmDegree_ksba_surface_eval :
    paulTianCmDegree 2 3 3 1 1 = 3 ∧
      paulTianCmDegree 2 3 3 1 1 < paulTianCmDegree 2 0 3 1 1 := by
  refine ⟨paulTianCmDegree_canonical one_ne_zero 2 3, ?_⟩
  let a : ℕ → ℝ := fun k ↦ match k with | 0 => 3 | 1 => 3 | 2 => 2 | _ => 0
  refine paulTianCmDegree_canonical_lt_of_roof (a := a) (Δ_top := 1) one_ne_zero
    rfl rfl (by norm_num [a]) (by norm_num) (fun k hk ↦ by interval_cases k <;> norm_num [a])
    (Or.inl one_pos)

/-- Explicit $\mathbb{P}^1$ Fujita–Okounkov witness ($n = 1$, $V = 2$, $T = 2$): for a point
$p \in \mathbb{P}^1$ with volume profile $v(x) = 2(1 - x/2)$ and log discrepancy $A = 1$,
one has $S(p) = 1$ and $\beta(p) = 0$. -/
theorem expectedVanishingOrder_p1_point :
    expectedVanishingOrder (fun x ↦ 2 * (1 - x / 2)) 2 2 = 1 ∧
      valuativeBeta 1 (expectedVanishingOrder (fun x ↦ 2 * (1 - x / 2)) 2 2) = 0 := by
  have hS : expectedVanishingOrder (fun x ↦ 2 * (1 - x / 2)) 2 2 = 1 := by
    simpa [pow_one] using
      (expectedVanishingOrder_lowerProfile (by norm_num : (2 : ℝ) ≠ 0) 1 2).trans (by norm_num)
  exact ⟨hS, by rw [hS, valuativeBeta_self]⟩

/-- Explicit $\mathbb{P}^2$ Fujita–Okounkov witnesses ($n = 2$, $V = 9$, $T = 3$):
a line $L \subset \mathbb{P}^2$ realizes the sharp lower profile $v_L(x) = 9(1 - x/3)^2$ with
$S(L) = 1 = A_{\mathbb{P}^2}(L)$, while a point blow-up $E \subset \mathrm{Bl}_p \mathbb{P}^2$
realizes the sharp upper profile $v_E(x) = 9(1 - (x/3)^2)$ with $S(E) = 2 = A_{\mathbb{P}^2}(E)$,
both giving $\beta = 0$. -/
theorem expectedVanishingOrder_p2_line_and_point :
    expectedVanishingOrder (fun x ↦ 9 * (1 - x / 3) ^ 2) 9 3 = 1 ∧
      valuativeBeta 1 (expectedVanishingOrder (fun x ↦ 9 * (1 - x / 3) ^ 2) 9 3) = 0 ∧
      expectedVanishingOrder (fun x ↦ 9 * (1 - (x / 3) ^ 2)) 9 3 = 2 ∧
      valuativeBeta 2 (expectedVanishingOrder (fun x ↦ 9 * (1 - (x / 3) ^ 2)) 9 3) = 0 := by
  have hL : expectedVanishingOrder (fun x ↦ 9 * (1 - x / 3) ^ 2) 9 3 = 1 := by
    linarith [expectedVanishingOrder_lowerProfile (by norm_num : (9 : ℝ) ≠ 0) 2 3]
  have hE : expectedVanishingOrder (fun x ↦ 9 * (1 - (x / 3) ^ 2)) 9 3 = 2 := by
    linarith [expectedVanishingOrder_upperProfile (by norm_num : (9 : ℝ) ≠ 0) 2 3]
  exact ⟨hL, by rw [hL, valuativeBeta_self], hE, by rw [hE, valuativeBeta_self]⟩

/-- Conical $\beta$-interpolation witness: for $n = 2$, $r = 2$, $\alpha = 1/2 < 2/3$, the
valuation $(A, \mathrm{ord}_D, S) = (1/2, 0, 2/3)$ is destabilized at $\beta = 1$
($\beta_{\mathrm{val}} = -1/6 < 0$) yet strictly stabilized inside the Odaka–Sun cone-angle window
at $\beta = 3/4 \in (1/2, 7/8)$; likewise for $r = 1$, $\delta = 1/3$,
$(A, \mathrm{ord}_D, S) = (1/2, 1/6, 2/3)$ stabilizes at $\beta = 1/6 < 1/3$. -/
theorem conicalBeta_destabilized_stabilizes :
    valuativeBeta (1 / 2 : ℝ) (2 / 3) < 0 ∧
      0 < conicalBeta (1 / 2 : ℝ) 0 (2 / 3) 2 (3 / 4) ∧
      0 < conicalBeta (1 / 2 : ℝ) (1 / 6) (2 / 3) 1 (1 / 6) :=
  ⟨by rw [valuativeBeta_def]; norm_num,
    conicalBeta_pos_of_alpha_window (n := 2) (by omega) (r := 2) (α := 1 / 2) (T := 1)
      (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    conicalBeta_pos_of_plt_small_beta (n := 2) (δ := 1 / 3) (T := 1)
      (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity positive and negative witnesses for `IsStrictMinimizerMod` on the nontrivial
carrier `ℤ` with `f x = |x|` modulo equality: `0` is a strict minimizer while `1` is not. -/
theorem isStrictMinimizerMod_abs_int_eval :
    IsStrictMinimizerMod (Eq : ℤ → ℤ → Prop) Set.univ (fun x : ℤ ↦ |x|) 0 ∧
      ¬ IsStrictMinimizerMod (Eq : ℤ → ℤ → Prop) Set.univ (fun x : ℤ ↦ |x|) 1 := by
  refine ⟨⟨trivial, fun y _ hy ↦ by simp only [abs_zero, abs_pos]; exact Ne.symm hy⟩, fun h ↦ ?_⟩
  have hlt := h.2 0 trivial (by omega); norm_num at hlt

end Witnesses

end PaperLib.AlgebraicGeometry
