module

public import PaperLib.Analysis.FractionalPrimitiveEquations.HarmonicBounds

import PaperLib.Analysis.FractionalPrimitiveEquations.KatoPonce.PeriodicKatoPonce
import PaperLib.Analysis.Fourier.PeriodicDyadic

/-!
# Periodic Kato–Ponce Fractional Leibniz and Brezis–Mironescu Interpolation Pillars

Canonical periodic harmonic-analytic results on the one-dimensional unit torus
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) with normalized Haar probability measure,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Base cases (under standard Lean axioms)**:
   - `modeSpan`: real linear span $\mathcal{E}_n = \{c\,\phi_n : c \in \mathbb{R}\}$ of any cosine
     mode $\phi_n(x) = \cos(2\pi n x)$.
   - `periodicKatoPonceLeibniz_modeSpan`: unconditional periodic Kato–Ponce fractional Leibniz
     rule on `modeSpan n` for every nonzero mode $n \ne 0$.
   - `periodicKatoPonceLeibnizAt_univ_zero_of_two_le`: unconditional full-space $s = 0$ Kato–Ponce
     base case for admissible exponents with target $r \ge 2$ and constant $C = 1$.
   - `periodicFractionalGNAt_univ_self`: unconditional full-space $j = m \ne 0$, $p = 2$ endpoint of
     periodic fractional Gagliardo–Nirenberg interpolation with constant $C = 1$.
   - `periodicFractionalGagliardoNirenberg_modeSpan`: unconditional Brezis–Mironescu interpolation
     on `modeSpan n` for every nonzero mode $n \ne 0$.
2. **Kenig–Ponce–Vega / Grafakos–Oh / Bourgain–Li periodic Kato–Ponce theorem**:
   `kenigPonceVega_periodic_katoPonce_leibniz` and its unconditional corollaries
   `kenigPonceVegaPeriodicLeibnizStatement`, `periodicKatoPonceLeibniz_of_subset`,
   `periodicKatoPonceLeibnizAt_two_top_two`, `periodicKatoPonceLeibnizAt_two_four`,
   `periodicKatoPonceLeibnizAt_two_top_of_gt_two`, `periodicKatoPonceLeibnizAt_sub_two_symm`,
   `periodicKatoPonceLeibnizAt_symm`, and `exists_lpNorm_circleFracLaplacian_sq_le`.
3. **Brezis–Mironescu periodic fractional Gagliardo–Nirenberg theorem**:
   `brezisMironescu_periodic_fractional_gn`, proved unconditionally via smooth dyadic frequency
   localization (`PaperLib.Analysis.Fourier.PeriodicDyadic`), twice summation by parts for kernel
   decay, the Hardy–Littlewood maximal inequality
   (`PaperLib.Analysis.HarmonicAnalysis.hlMaximal_strong_lp`), and Hedberg pointwise optimization,
   together with its corollaries `brezisMironescuPeriodicGNStatement`,
   `periodicFractionalGagliardoNirenberg_of_subset`, `periodicFractionalGNAt_of_nonneg`,
   `periodicFractionalGNAt_midpoint`, and `periodicFractionalGNAt_one_two`.

## Main declarations

- `modeSpan`, `modeSpan_def`, `mem_modeSpan_iff`, `modeSpan_one_eq_cosModeSpan`,
  `cosMode_mem_modeSpan`: cosine-mode real linear spans $\mathcal{E}_n$.
- `periodicKatoPonceLeibniz_modeSpan`, `periodicKatoPonceLeibnizAt_univ_zero_of_two_le`,
  `periodicFractionalGNAt_univ_self`, `periodicFractionalGagliardoNirenberg_modeSpan`: base-case
  witness theorems complementing `HarmonicBounds`.
- `kenigPonceVega_periodic_katoPonce_leibniz`: unconditional theorem for the periodic Kato–Ponce
  fractional Leibniz inequality.
- `kenigPonceVegaPeriodicLeibnizStatement`, `periodicKatoPonceLeibniz_of_subset`,
  `periodicKatoPonceLeibnizAt_two_top_two`, `periodicKatoPonceLeibnizAt_two_four`,
  `periodicKatoPonceLeibnizAt_two_top_of_gt_two`, `periodicKatoPonceLeibnizAt_sub_two_symm`,
  `periodicKatoPonceLeibnizAt_symm`, `exists_lpNorm_circleFracLaplacian_sq_le`:
  consequences of the periodic Kato–Ponce theorem.
- `brezisMironescu_periodic_fractional_gn`: unconditional theorem for Brezis–Mironescu periodic
  fractional Gagliardo–Nirenberg interpolation.
- `brezisMironescuPeriodicGNStatement`, `periodicFractionalGagliardoNirenberg_of_subset`,
  `periodicFractionalGNAt_of_nonneg`, `periodicFractionalGNAt_midpoint`,
  `periodicFractionalGNAt_one_two`: consequences of the Brezis–Mironescu theorem.
-/

@[expose] public section

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Set
open scoped ENNReal

section StandardAxiomsBaseCases

/-! ### standard Lean axioms Additional Base Cases -/

/-- Real linear span $\mathcal{E}_n = \{c\,\phi_n : c \in \mathbb{R}\}$ of the $n$-th cosine mode
$\phi_n(x) = \cos(2\pi n x)$ on `UnitAddCircle`. -/
def modeSpan (n : ℤ) : Set (UnitAddCircle → ℝ) := {f | ∃ c : ℝ, f = c • cosMode n}

/-- Definitional equality for `modeSpan`. -/
lemma modeSpan_def (n : ℤ) : modeSpan n = {f | ∃ c : ℝ, f = c • cosMode n} := rfl

/-- Membership characterization for `modeSpan`. -/
@[simp, grind =] lemma mem_modeSpan_iff (n : ℤ) (f : UnitAddCircle → ℝ) :
    f ∈ modeSpan n ↔ ∃ c : ℝ, f = c • cosMode n := Iff.rfl

/-- At mode $n = 1$, `modeSpan 1` coincides with `cosModeSpan`. -/
lemma modeSpan_one_eq_cosModeSpan : modeSpan 1 = cosModeSpan := by
  rw [modeSpan_def, cosModeSpan_def]

/-- The $n$-th cosine mode $\phi_n(x) = \cos(2\pi n x)$ belongs to `modeSpan n`. -/
theorem cosMode_mem_modeSpan (n : ℤ) : cosMode n ∈ modeSpan n :=
  ⟨1, (one_smul ℝ (cosMode n)).symm⟩

private lemma circleFracLaplacian_cosMode_sq (s a b : ℝ) {n : ℤ} (hn : n ≠ 0) (hs : s ≠ 0) :
    circleFracLaplacian s ((a • cosMode n) * (b • cosMode n)) =
      ((a * b / 2) * fracLaplacianSymbol s (2 * n)) • cosMode (2 * n) := by
  have h2n : 2 * n ≠ 0 := by omega
  have hprod : (a • cosMode n) * (b • cosMode n) =
      (a * b / 2) • (fun _ : UnitAddCircle ↦ (1 : ℝ)) + (a * b / 2) • cosMode (2 * n) := by
    ext x
    have hnn := congr_fun (cosMode_mul_cosMode n n) x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_self,
      show n + n = 2 * n by ring] at hnn ⊢
    rw [show cosMode 0 x = 1 by simp [cosMode_apply]] at hnn
    calc a * cosMode n x * (b * cosMode n x) = a * b * (cosMode n x * cosMode n x) := by ring
      _ = a * b / 2 * 1 + a * b / 2 * cosMode (2 * n) x := by rw [hnn]; ring
  have hsum_1 := summableCircleMultiplier_const (fun k ↦ (fracLaplacianSymbol s k : ℂ)) 1
  have hsum_c2 := (summableCircleMultiplier_cosMode
    (fun k ↦ (fracLaplacianSymbol s k : ℂ)) h2n).smul (a * b / 2)
  have hint_c1 : Integrable ((a * b / 2) • (fun _ : UnitAddCircle ↦ (1 : ℝ))) volume :=
    integrable_const _
  have hint_c2 := ((memLp_cosMode (2 * n) 2).integrable one_le_two).smul (a * b / 2)
  rw [hprod, circleFracLaplacian_def, circleMultiplier_add_of_summable hint_c1
    hint_c2 (hsum_1.smul (a * b / 2)) hsum_c2, circleMultiplier_smul_of_summable (a * b / 2)
    hsum_1, ← circleFracLaplacian_def, circleFracLaplacian_const_of_ne_zero hs, smul_zero,
    zero_add, circleMultiplier_smul_of_summable (a * b / 2)
    (summableCircleMultiplier_cosMode _ h2n), ← circleFracLaplacian_def,
    circleFracLaplacian_cosMode s h2n]
  ext x
  simp [mul_assoc]

/-- Unconditional periodic Kato–Ponce fractional Leibniz property on `modeSpan n` for every
nonzero mode $n \ne 0$. -/
theorem periodicKatoPonceLeibniz_modeSpan {n : ℤ} (hn : n ≠ 0) :
    PeriodicKatoPonceLeibniz (modeSpan n) := by
  rw [periodicKatoPonceLeibniz_iff]
  intro s r p₁ q₁ p₂ q₂ hexp hs
  rcases (isKatoPonceExponents_iff r p₁ q₁ p₂ q₂).mp hexp with
    ⟨_, _, hp₁1, hq₁1, _, _, _, _, _, _⟩
  have hp1_pos := lpNorm_cosMode_pos n (zero_lt_one.trans_le hp₁1).ne'
  have hq1_pos := lpNorm_cosMode_pos n (zero_lt_one.trans hq₁1).ne'
  have hden_pos := mul_pos hp1_pos hq1_pos
  rw [periodicKatoPonceLeibnizAt_iff]
  refine ⟨2 ^ s / (lpNorm (cosMode n) p₁ volume * lpNorm (cosMode n) q₁ volume) + 1,
    by positivity, ?_⟩
  rintro f ⟨a, rfl⟩ g ⟨b, rfl⟩ _ _ _ _ _ _ _
  have hL_prod := circleFracLaplacian_cosMode_sq s a b hn hs.ne'
  refine ⟨hL_prod ▸ (memLp_cosMode (2 * n) r).const_smul _, ?_⟩
  rw [hL_prod, circleFracLaplacian_smul_cosMode s b hn, lpNorm_const_smul,
    lpNorm_const_smul, lpNorm_const_smul]
  simp only [coe_nnNorm, Real.norm_eq_abs]
  have hsym2 : fracLaplacianSymbol s (2 * n) = 2 ^ s * fracLaplacianSymbol s n := by
    simp only [fracLaplacianSymbol_apply, Int.cast_mul, Int.cast_ofNat, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [show 2 * Real.pi * (2 * |(n : ℝ)|) = 2 * (2 * Real.pi * |(n : ℝ)|) by ring,
      Real.mul_rpow two_pos.le (by positivity)]
  have hsymn_nn : 0 ≤ fracLaplacianSymbol s n := fracLaplacianSymbol_nonneg s n
  rw [show |a * b / 2 * fracLaplacianSymbol s (2 * n)| =
      |a| * |b| * (2 ^ s * fracLaplacianSymbol s n) / 2 by
      rw [hsym2, abs_mul, abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two s) hsymn_nn)]; ring,
    abs_mul b, abs_of_nonneg hsymn_nn]
  have hterm1_nn : 0 ≤ |a| * lpNorm (cosMode n) p₁ volume *
      (|b| * fracLaplacianSymbol s n * lpNorm (cosMode n) q₁ volume) :=
    mul_nonneg (mul_nonneg (abs_nonneg a) lpNorm_nonneg)
      (mul_nonneg (mul_nonneg (abs_nonneg b) hsymn_nn) lpNorm_nonneg)
  have hnonneg_t2 : 0 ≤ lpNorm (circleFracLaplacian s (a • cosMode n)) p₂ volume *
      lpNorm (b • cosMode n) q₂ volume := mul_nonneg lpNorm_nonneg lpNorm_nonneg
  have hC_nn :
      0 ≤ 2 ^ s / (lpNorm (cosMode n) p₁ volume * lpNorm (cosMode n) q₁ volume) + 1 :=
    add_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two s) hden_pos.le) zero_le_one
  calc |a| * |b| * (2 ^ s * fracLaplacianSymbol s n) / 2 * lpNorm (cosMode (2 * n)) r volume
      ≤ |a| * |b| * (2 ^ s * fracLaplacianSymbol s n) / 2 * 1 :=
          mul_le_mul_of_nonneg_left (lpNorm_cosMode_le_one (2 * n) r)
            (div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg b))
              (mul_nonneg (Real.rpow_nonneg zero_le_two s) hsymn_nn)) zero_le_two)
    _ ≤ |a| * |b| * (2 ^ s * fracLaplacianSymbol s n) := by
        linarith [mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg b))
          (mul_nonneg (Real.rpow_nonneg zero_le_two s) hsymn_nn)]
    _ = (2 ^ s / (lpNorm (cosMode n) p₁ volume * lpNorm (cosMode n) q₁ volume)) *
          (|a| * lpNorm (cosMode n) p₁ volume *
            (|b| * fracLaplacianSymbol s n * lpNorm (cosMode n) q₁ volume)) := by
        field_simp [hp1_pos.ne', hq1_pos.ne']
    _ ≤ (2 ^ s / (lpNorm (cosMode n) p₁ volume * lpNorm (cosMode n) q₁ volume) + 1) *
          (|a| * lpNorm (cosMode n) p₁ volume *
            (|b| * fracLaplacianSymbol s n * lpNorm (cosMode n) q₁ volume) +
            lpNorm (circleFracLaplacian s (a • cosMode n)) p₂ volume *
              lpNorm (b • cosMode n) q₂ volume) :=
        (mul_le_mul_of_nonneg_right (by linarith) hterm1_nn).trans
          (mul_le_mul_of_nonneg_left (by linarith) hC_nn)

/-- Full-space base case under standard Lean axioms of `PeriodicKatoPonceLeibnizAt` at order $s =
0$ and target
exponent $r \ge 2$, holding unconditionally on `Set.univ` with constant $C = 1$ via Hölder's
inequality and the $L^2(\mathbb{T})$ identity $\Lambda_h^0 = \mathrm{id}$. -/
theorem periodicKatoPonceLeibnizAt_univ_zero_of_two_le {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    [IsKatoPonceExponents r p₁ q₁ p₂ q₂] (hr : 2 ≤ r) :
    PeriodicKatoPonceLeibnizAt Set.univ 0 r p₁ q₁ p₂ q₂ := by
  have htriple : ENNReal.HolderTriple p₁ q₁ r :=
    IsKatoPonceExponents.holderTriple_first (p₂ := p₂) (q₂ := q₂)
  have hr_le_q₂ : r ≤ q₂ := by
    have hinv : q₂⁻¹ ≤ r⁻¹ := by
      rw [IsKatoPonceExponents.inv_eq_second
        (r := r) (p₁ := p₁) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂)]
      exact le_add_self
    exact ENNReal.inv_le_inv.mp hinv
  rw [periodicKatoPonceLeibnizAt_iff]
  refine ⟨1, one_pos, fun f _ g _ hfp₁ _ hgq₂ _ hLgq₁ _ _ ↦ ?_⟩
  have hg2 : MemLp g 2 volume := hgq₂.mono_exponent (hr.trans hr_le_q₂)
  have hg0_ae : circleFracLaplacian 0 g =ᵐ[volume] g := circleFracLaplacian_zero_ae_eq hg2
  have hgq₁ : MemLp g q₁ volume := hLgq₁.ae_eq hg0_ae
  have hfgr : MemLp (f * g) r volume := hfp₁.mul hgq₁
  have hfg2 : MemLp (f * g) 2 volume := hfgr.mono_exponent hr
  have hfg0_ae : circleFracLaplacian 0 (f * g) =ᵐ[volume] f * g :=
    circleFracLaplacian_zero_ae_eq hfg2
  refine ⟨hfgr.ae_eq hfg0_ae.symm, ?_⟩
  have hfg_norm : lpNorm (circleFracLaplacian 0 (f * g)) r volume = lpNorm (f * g) r volume :=
    congr_arg ENNReal.toReal (eLpNorm_congr_ae hfg0_ae)
  have hg_norm : lpNorm (circleFracLaplacian 0 g) q₁ volume = lpNorm g q₁ volume :=
    congr_arg ENNReal.toReal (eLpNorm_congr_ae hg0_ae)
  have hholder : lpNorm (f * g) r volume ≤ lpNorm f p₁ volume * lpNorm g q₁ volume := by
    have heLp : eLpNorm (f * g) r volume ≤ eLpNorm f p₁ volume * eLpNorm g q₁ volume :=
      eLpNorm_smul_le_mul_eLpNorm hfp₁.aestronglyMeasurable hgq₁.aestronglyMeasurable
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hfp₁.eLpNorm_ne_top hgq₁.eLpNorm_ne_top) heLp
  rw [hfg_norm, hg_norm, one_mul]
  exact hholder.trans (le_add_of_nonneg_right (mul_nonneg lpNorm_nonneg lpNorm_nonneg))

/-- Full-space (under standard Lean axioms) endpoint $j = m \ne 0$, $p = 2$ of
`PeriodicFractionalGNAt`, holding
unconditionally on `Set.univ` with constant $C = 1$. -/
theorem periodicFractionalGNAt_univ_self {m : ℝ} (hm : m ≠ 0) :
    PeriodicFractionalGNAt Set.univ m m 2 := by
  rw [periodicFractionalGNAt_iff]
  refine ⟨1, one_pos, fun ω _ _ _ _ ↦ ⟨?_, ?_⟩⟩
  · rw [circleFracLaplacian_def]
    exact memLp_circleMultiplier_two _ ω
  · rw [div_self hm, sub_self, Real.rpow_zero, Real.rpow_one, one_mul, one_mul]

/-- Unconditional Brezis–Mironescu periodic fractional Gagliardo–Nirenberg interpolation on
`modeSpan n` for every nonzero mode $n \ne 0$. -/
theorem periodicFractionalGagliardoNirenberg_modeSpan {n : ℤ} (hn : n ≠ 0) :
    PeriodicFractionalGagliardoNirenberg (modeSpan n) := by
  rw [periodicFractionalGagliardoNirenberg_iff]
  intro j m hj hjm
  have hm_pos : 0 < m := hj.trans_lt hjm
  let p : ℝ≥0∞ := if j = 0 then ∞ else ENNReal.ofReal (2 * m / j)
  rw [periodicFractionalGNAt_iff]
  refine ⟨(Real.sqrt 2) ^ (j / m), by positivity, ?_⟩
  rintro ω ⟨c, rfl⟩ _ _ _
  have hLj := circleFracLaplacian_smul_cosMode j c hn
  refine ⟨hLj ▸ (memLp_cosMode n p).const_smul _, ?_⟩
  rw [hLj, circleFracLaplacian_smul_cosMode m c hn, lpNorm_const_smul, lpNorm_const_smul,
    lpNorm_const_smul, lpNorm_cosMode_top, lpNorm_cosMode_two hn]
  simp only [coe_nnNorm, Real.norm_eq_abs, mul_one, abs_mul,
    abs_of_nonneg (fracLaplacianSymbol_nonneg j n),
    abs_of_nonneg (fracLaplacianSymbol_nonneg m n)]
  by_cases hc0 : c = 0
  · subst hc0
    simp [Real.zero_rpow (sub_ne_zero.mpr ((div_lt_one hm_pos).mpr hjm).ne')]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc0
    have hsym_pow : (fracLaplacianSymbol m n) ^ (j / m) = fracLaplacianSymbol j n := by
      simp only [fracLaplacianSymbol_apply]
      rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hm_pos.ne']
    have hsym_m_nn : 0 ≤ fracLaplacianSymbol m n := fracLaplacianSymbol_nonneg m n
    calc |c| * fracLaplacianSymbol j n * lpNorm (cosMode n) p volume
        ≤ |c| * fracLaplacianSymbol j n * 1 :=
            mul_le_mul_of_nonneg_left (lpNorm_cosMode_le_one n p)
              (mul_nonneg (abs_nonneg c) (fracLaplacianSymbol_nonneg j n))
      _ = (Real.sqrt 2) ^ (j / m) * |c| ^ (1 - j / m) *
            (|c| * fracLaplacianSymbol m n * (Real.sqrt 2)⁻¹) ^ (j / m) := by
          rw [mul_one, mul_assoc |c| (fracLaplacianSymbol m n) _,
            Real.mul_rpow hc_pos.le (mul_nonneg hsym_m_nn (by positivity)),
            Real.mul_rpow hsym_m_nn (by positivity), hsym_pow, Real.inv_rpow (by positivity)]
          have hc_combine : |c| ^ (1 - j / m) * |c| ^ (j / m) = |c| := by
            rw [← Real.rpow_add hc_pos, sub_add_cancel, Real.rpow_one]
          have hsqrt_cancel : (Real.sqrt 2) ^ (j / m) * ((Real.sqrt 2) ^ (j / m))⁻¹ = 1 :=
            mul_inv_cancel₀ (by positivity)
          calc |c| * fracLaplacianSymbol j n
              = 1 * (|c| ^ (1 - j / m) * |c| ^ (j / m)) * fracLaplacianSymbol j n := by
                  rw [hc_combine, one_mul]
            _ = _ := by rw [← hsqrt_cancel]; ring

end StandardAxiomsBaseCases

section KatoPonceMegatheoremAndCorollaries

/-! ### Kenig–Ponce–Vega / Grafakos–Oh / Bourgain–Li Periodic Kato–Ponce Pillar -/

/-- **Kenig–Ponce–Vega / Grafakos–Oh / Bourgain–Li periodic Kato–Ponce Leibniz rule**:
for every differentiability order $s > 0$ and every admissible Kato–Ponce exponent tuple
$(r, p_1, q_1, p_2, q_2) \in [0, \infty]^5$ satisfying `IsKatoPonceExponents r p₁ q₁ p₂ q₂`,
there exists a constant $C > 0$ such that
$\|\Lambda_h^s(f g)\|_{L^r(\mathbb{T})} \le C\,(\|f\|_{L^{p_1}}\|\Lambda_h^s g\|_{L^{q_1}} +
\|\Lambda_h^s f\|_{L^{p_2}}\|g\|_{L^{q_2}})$ for all profiles $f, g : \mathbb{T} \to \mathbb{R}$
in the domain of $\Lambda_h^s$ with $f g \in \mathcal{D}(\Lambda_h^s)$ and finite right-hand
norms. -/
theorem kenigPonceVega_periodic_katoPonce_leibniz {s : ℝ} {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    [IsKatoPonceExponents r p₁ q₁ p₂ q₂] (hs : 0 < s) :
    PeriodicKatoPonceLeibnizAt Set.univ s r p₁ q₁ p₂ q₂ :=
  kenigPonceVega_periodic_katoPonce_leibniz_proof hs

/-- Unconditional validity of the global periodic Kato–Ponce fractional Leibniz statement
`KenigPonceVegaPeriodicLeibnizStatement` on `Set.univ`. -/
theorem kenigPonceVegaPeriodicLeibnizStatement : KenigPonceVegaPeriodicLeibnizStatement :=
  kenigPonceVegaPeriodicLeibnizStatement_iff.mpr <|
    (periodicKatoPonceLeibniz_iff Set.univ).mpr fun _ _ _ _ _ _ _ hs ↦
      kenigPonceVega_periodic_katoPonce_leibniz hs

/-- Unconditional periodic Kato–Ponce fractional Leibniz property on any profile class
$\mathcal{F} \subseteq (\mathbb{T} \to \mathbb{R})$. -/
theorem periodicKatoPonceLeibniz_of_subset (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicKatoPonceLeibniz ℱ :=
  kenigPonceVegaPeriodicLeibnizStatement.periodicKatoPonceLeibniz ℱ

/-- Endpoint $L^\infty$–$L^2$ specialization of the periodic Kato–Ponce fractional Leibniz rule
at $(r, p_1, q_1, p_2, q_2) = (2, \infty, 2, 2, \infty)$ for every $s > 0$. -/
theorem periodicKatoPonceLeibnizAt_two_top_two {s : ℝ} (hs : 0 < s) :
    PeriodicKatoPonceLeibnizAt Set.univ s 2 ∞ 2 2 ∞ :=
  kenigPonceVega_periodic_katoPonce_leibniz hs

/-- Symmetric $L^4$–$L^4$ specialization of the periodic Kato–Ponce fractional Leibniz rule at
$(r, p_1, q_1, p_2, q_2) = (2, 4, 4, 4, 4)$ for every $s > 0$. -/
theorem periodicKatoPonceLeibnizAt_two_four {s : ℝ} (hs : 0 < s) :
    PeriodicKatoPonceLeibnizAt Set.univ s 2 4 4 4 4 :=
  kenigPonceVega_periodic_katoPonce_leibniz hs

/-- Asymmetric $L^2$-target specialization of the periodic Kato–Ponce fractional Leibniz rule at
$(2, \infty, 2, \mathrm{ofReal}(2p/(p - 2)), \mathrm{ofReal}(p))$ for every $s > 0$ and
$p > 2$. -/
theorem periodicKatoPonceLeibnizAt_two_top_of_gt_two {s p : ℝ} (hs : 0 < s) (hp : 2 < p) :
    PeriodicKatoPonceLeibnizAt Set.univ s 2 ∞ 2
      (ENNReal.ofReal (2 * p / (p - 2))) (ENNReal.ofReal p) := by
  have hexp := isKatoPonceExponents_two_top_of_gt_two hp
  exact kenigPonceVega_periodic_katoPonce_leibniz hs

/-- Sub-$L^2$ target specialization of the periodic Kato–Ponce fractional Leibniz rule at
$(\mathrm{ofReal}(r), \mathrm{ofReal}(2r/(2 - r)), 2, 2, \mathrm{ofReal}(2r/(2 - r)))$ for every
$s > 0$ and $1 < r < 2$. -/
theorem periodicKatoPonceLeibnizAt_sub_two_symm {s r : ℝ} (hs : 0 < s) (hr1 : 1 < r)
    (hr2 : r < 2) :
    PeriodicKatoPonceLeibnizAt Set.univ s (ENNReal.ofReal r)
      (ENNReal.ofReal (2 * r / (2 - r))) 2 2 (ENNReal.ofReal (2 * r / (2 - r))) := by
  have hexp := isKatoPonceExponents_sub_two_symm hr1 hr2
  exact kenigPonceVega_periodic_katoPonce_leibniz hs

/-- Factor-swap symmetric periodic Kato–Ponce fractional Leibniz estimate for the swapped tuple
$(r, q_2, p_2, q_1, p_1)$ associated with `[IsKatoPonceExponents r p₁ q₁ p₂ q₂]` and
$s > 0$. -/
theorem periodicKatoPonceLeibnizAt_symm {s : ℝ} {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    [IsKatoPonceExponents r p₁ q₁ p₂ q₂] (hs : 0 < s) :
    PeriodicKatoPonceLeibnizAt Set.univ s r q₂ p₂ q₁ p₁ := by
  have hexp : IsKatoPonceExponents r q₂ p₂ q₁ p₁ :=
    IsKatoPonceExponents.symm (p₁ := p₁) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂)
  exact kenigPonceVega_periodic_katoPonce_leibniz hs

/-- Quadratic $L^2(\mathbb{T})$ Moser-type fractional Leibniz estimate for every $s > 0$: there
exists $C > 0$ such that $\|\Lambda_h^s(f^2)\|_{L^2(\mathbb{T})} \le
C\,\|f\|_{L^\infty(\mathbb{T})}\|\Lambda_h^s f\|_{L^2(\mathbb{T})}$ for every
$f \in L^\infty(\mathbb{T}) \cap \mathcal{D}(\Lambda_h^s)$ with $f^2 \in
\mathcal{D}(\Lambda_h^s)$. -/
theorem exists_lpNorm_circleFracLaplacian_sq_le {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : UnitAddCircle → ℝ,
      MemLp f ∞ volume →
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f →
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) (f * f) →
      lpNorm (circleFracLaplacian s (f * f)) 2 volume ≤
        C * (lpNorm f ∞ volume * lpNorm (circleFracLaplacian s f) 2 volume) := by
  obtain ⟨C, hC, hbd⟩ := (periodicKatoPonceLeibnizAt_iff Set.univ s 2 ∞ 2 2 ∞).mp
    (periodicKatoPonceLeibnizAt_two_top_two hs)
  refine ⟨2 * C, by positivity, fun f hftop hdomf hdomff ↦ ?_⟩
  have hLf2 : MemLp (circleFracLaplacian s f) 2 volume := by
    rw [circleFracLaplacian_def]
    exact memLp_circleMultiplier_two _ f
  have hkp := (hbd f (mem_univ f) f (mem_univ f) hftop hdomf hftop hdomf hLf2 hLf2 hdomff).2
  calc lpNorm (circleFracLaplacian s (f * f)) 2 volume
      ≤ C * (lpNorm f ∞ volume * lpNorm (circleFracLaplacian s f) 2 volume +
          lpNorm (circleFracLaplacian s f) 2 volume * lpNorm f ∞ volume) := hkp
    _ = 2 * C * (lpNorm f ∞ volume * lpNorm (circleFracLaplacian s f) 2 volume) := by ring

end KatoPonceMegatheoremAndCorollaries

section BrezisMironescuMegatheoremAndCorollaries

/-! ### Brezis–Mironescu Periodic Fractional Gagliardo–Nirenberg Theorem and Corollaries -/

/-- **Brezis–Mironescu periodic fractional Gagliardo–Nirenberg interpolation**: for every pair
of fractional orders $0 < j < m$, there exists a constant $C > 0$ such that
$\|\Lambda_h^j \omega\|_{L^{2m/j}(\mathbb{T})} \le
C\,\|\omega\|_{L^\infty(\mathbb{T})}^{1 - j/m}\|\Lambda_h^m \omega\|_{L^2(\mathbb{T})}^{j/m}$
for every $\omega \in L^\infty(\mathbb{T}) \cap \mathcal{D}(\Lambda_h^m) \cap
\mathcal{D}(\Lambda_h^j)$. -/
theorem brezisMironescu_periodic_fractional_gn {j m : ℝ} (hj : 0 < j) (hjm : j < m) :
    PeriodicFractionalGNAt Set.univ j m (ENNReal.ofReal (2 * m / j)) := by
  have hm : 0 < m := hj.trans hjm
  have hθ0 : 0 < j / m := div_pos hj hm
  have hθ1 : 0 < 1 - j / m := sub_pos.mpr ((div_lt_one hm).mpr hjm)
  obtain ⟨C, hC_pos, hN_bd⟩ :=
    PaperLib.Analysis.Fourier.exists_dyadicPartialSum_eLpNorm_bound hj hjm (q := 2) (by norm_num)
  have hp_eq : (2 : ℝ≥0∞) * ENNReal.ofReal (m / j) = ENNReal.ofReal (2 * m / j) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc]
  rw [periodicFractionalGNAt_iff]
  refine ⟨C, hC_pos, fun ω _ hω_top hdom_m hdom_j ↦ ?_⟩
  have hg2 : MemLp (circleFracLaplacian m ω) 2 volume := by
    rw [circleFracLaplacian_def]
    exact memLp_circleMultiplier_two _ _
  have heLp_le : eLpNorm (circleFracLaplacian j ω) (ENNReal.ofReal (2 * m / j)) volume ≤
      ENNReal.ofReal C * eLpNorm ω ∞ volume ^ (1 - j / m) *
        eLpNorm (circleFracLaplacian m ω) 2 volume ^ (j / m) :=
    eLpNorm_le_of_tendstoInMeasure
      (Filter.Eventually.of_forall fun N ↦ hp_eq ▸ hN_bd ω hω_top hdom_m N)
      (PaperLib.Analysis.Fourier.tendstoInMeasure_dyadicPartialSum hj hdom_j)
      (fun N ↦ (PaperLib.Analysis.Fourier.continuous_dyadicPartialSum j N ω).aestronglyMeasurable)
  have hRHS_ne_top : ENNReal.ofReal C * eLpNorm ω ∞ volume ^ (1 - j / m) *
      eLpNorm (circleFracLaplacian m ω) 2 volume ^ (j / m) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hθ1.le hω_top.eLpNorm_lt_top.ne))
      (ENNReal.rpow_ne_top_of_nonneg hθ0.le hg2.eLpNorm_lt_top.ne)
  refine ⟨heLp_le.trans_lt hRHS_ne_top.lt_top, ?_⟩
  have htoReal := ENNReal.toReal_mono hRHS_ne_top heLp_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal
  exact htoReal

/-- Unconditional validity of the global periodic fractional Gagliardo–Nirenberg interpolation
statement `BrezisMironescuPeriodicGNStatement` on `Set.univ`. -/
theorem brezisMironescuPeriodicGNStatement : BrezisMironescuPeriodicGNStatement := by
  rw [brezisMironescuPeriodicGNStatement_iff, periodicFractionalGagliardoNirenberg_iff]
  intro j m hj hjm
  rcases eq_or_lt_of_le hj with rfl | hj_pos
  · simpa using periodicFractionalGNAt_univ_zero m
  · simp only [hj_pos.ne', ↓reduceIte]
    exact brezisMironescu_periodic_fractional_gn hj_pos hjm

/-- Unconditional Brezis–Mironescu periodic fractional Gagliardo–Nirenberg interpolation on any
profile class $\mathcal{F} \subseteq (\mathbb{T} \to \mathbb{R})$. -/
theorem periodicFractionalGagliardoNirenberg_of_subset (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicFractionalGagliardoNirenberg ℱ :=
  brezisMironescuPeriodicGNStatement.periodicFractionalGagliardoNirenberg ℱ

/-- Unified full-space periodic fractional Gagliardo–Nirenberg interpolation for all
$0 \le j < m$, combining the (under standard Lean axioms) $j = 0$, $p = \infty$ endpoint with the
Brezis–Mironescu
theorem for $j > 0$. -/
theorem periodicFractionalGNAt_of_nonneg {j m : ℝ} (hj : 0 ≤ j) (hjm : j < m) :
    PeriodicFractionalGNAt Set.univ j m (if j = 0 then ∞ else ENNReal.ofReal (2 * m / j)) :=
  (periodicFractionalGagliardoNirenberg_iff Set.univ).mp
    (brezisMironescuPeriodicGNStatement_iff.mp brezisMironescuPeriodicGNStatement) j m hj hjm

/-- Midpoint $L^4(\mathbb{T})$ specialization of periodic fractional Gagliardo–Nirenberg
interpolation at $j = m / 2$ for every $m > 0$. -/
theorem periodicFractionalGNAt_midpoint {m : ℝ} (hm : 0 < m) :
    PeriodicFractionalGNAt Set.univ (m / 2) m 4 := by
  have hgn := brezisMironescu_periodic_fractional_gn (half_pos hm) (half_lt_self hm)
  have h4 : ENNReal.ofReal (2 * m / (m / 2)) = (4 : ℝ≥0∞) := by
    rw [show 2 * m / (m / 2) = 4 by field_simp [hm.ne']; ring]
    norm_num
  rwa [h4] at hgn

/-- Concrete $L^4(\mathbb{T})$ specialization of periodic fractional Gagliardo–Nirenberg
interpolation at $(j, m, p) = (1, 2, 4)$. -/
theorem periodicFractionalGNAt_one_two : PeriodicFractionalGNAt Set.univ 1 2 4 := by
  rw [show (1 : ℝ) = 2 / 2 by norm_num]
  exact periodicFractionalGNAt_midpoint (two_pos : (0 : ℝ) < 2)

end BrezisMironescuMegatheoremAndCorollaries

end FractionalPrimitiveEquations
