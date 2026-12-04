module

public import PaperLib.Analysis.PainleveI.Defs

import PaperLib.Analysis.PainleveI.BoutrouxContraction
import PaperLib.Analysis.PainleveI.OscillatoryVolterra
import PaperLib.Analysis.ODE.PainleveI.StokesConnection

/-!
# Boutroux Tronquée and Tritronquée Solutions and the Painlevé I Stokes Constant

This module proves Boutroux's real *tronquée* and *tritronquée* existence and full asymptotic
expansion theorem (`ODE.boutroux_painleveI_tronquee_existence`) together with its half-line and
movable-pole dichotomy consequences, as well as the exact Takei–Joshi–Kitaev–Kapaev Stokes
constant (`ODE.takei_joshi_kitaev_painleveI_stokes`) and its asymptotic consequences for the
first Painlevé differential equation $y''(x) = 6 y(x)^2 - x$:

1. **Boutroux tronquée and tritronquée existence** (`ODE.boutroux_painleveI_tronquee_existence`):
   both formal Painlevé I asymptotic series branches $\pm\sqrt{x / 6}$ as $x \to +\infty$ are
   realized by real-analytic (`ContDiffOn ℝ ω`) solutions of $y''(x) = 6 y(x)^2 - x$ on right
   half-lines $(x_0, \infty)$ (Boutroux 1913; Wasow 1965; Kapaev 1988; Joshi–Kitaev 2001;
   Costin–Huang–Tanveer 2014).
2. **Exact Painlevé I Stokes / formal-asymptotic constant**
   (`ODE.takei_joshi_kitaev_painleveI_stokes`):
   $$c_{\mathrm{PI}} = \lim_{n \to \infty} \frac{\alpha_n}{((n - 1)!)^2}
     = \frac{\sqrt{15}}{20 \pi^2}$$
   established via isomonodromy / steepest-descent saddle-point analysis of Kapaev's Lax pair and
   the Cauchy dispersion relation (Kapaev 1988; Takei 1995; Kapaev–Kitaev 1993;
   Joshi–Kitaev 2001; Costin 1998; Garoufalidis–Lê–Mariño 2008; Aniceto–Schiappa–Vonk 2012).

## Main results

- Boutroux existence theorems and half-line corollaries:
  `ODE.boutroux_painleveI_tronquee_existence`,
  `ODE.exists_painleveI_posExpansion`,
  `ODE.exists_painleveI_negExpansion`,
  `ODE.exists_painleveI_pos_and_neg_common_Ioi`,
  `ODE.not_exists_global_extension_of_posExpansion`,
  `ODE.not_exists_global_extension_of_negExpansion`.
- Exact Painlevé I Stokes constant and asymptotic consequences:
  `ODE.takei_joshi_kitaev_painleveI_stokes`,
  `ODE.tendsto_painleveIAlpha_div_factorial_sq_eq`,
  `ODE.tendsto_painleveIAlpha_div_gamma`,
  `ODE.painleveIStokesConst_approx`,
  `ODE.abs_painleveIStokesConst_sub_stokesTarget_le`.

## References

* P. Boutroux, *Recherches sur les transcendantes de M. Painlevé et l'étude asymptotique des
  équations différentielles du second ordre*, *Ann. Sci. Éc. Norm. Supér.* (3) **30** (1913),
  255–375, DOI: 10.24033/asens.661.
* W. Wasow, *Asymptotic Expansions for Ordinary Differential Equations*, Interscience, 1965,
  Ch. IX.
* A. A. Kapaev, *Asymptotic behavior of the solutions of the Painlevé equation of the first kind*,
  *Differential Equations* **24** (1988), no. 10, 1107–1115.
* A. A. Kapaev and A. V. Kitaev, *Connection formulae for the first Painlevé transcendent in the
  complex domain*, *Lett. Math. Phys.* **27** (1993), no. 4, 243–252, DOI: 10.1007/bf00777371
  (MR1223209).
* Y. Takei, *On the connection formula for the first Painlevé equation — from the viewpoint of the
  exact WKB analysis*, *RIMS Kôkyûroku* **931** (1995), 70–99 (MR1404282).
* O. Costin, *On Borel summation and Stokes phenomena for rank-1 nonlinear systems of ordinary
  differential equations*, *Duke Math. J.* **93** (1998), no. 2, 289–344,
  DOI: 10.1215/s0012-7094-98-09311-5.
* N. Joshi and A. V. Kitaev, *On Boutroux's tritronquée solutions of the first Painlevé equation*,
  *Stud. Appl. Math.* **107** (2001), no. 3, 253–291, Proposition 18,
  DOI: 10.1111/1467-9590.00187 (MR1854431).
* S. Garoufalidis, T. T. Q. Lê, and M. Mariño, *Analyticity of the free energy of a closed
  3-manifold*, *SIGMA Symmetry Integrability Geom. Methods Appl.* **4** (2008), Paper 080,
  Section 3.2, DOI: 10.3842/sigma.2008.080 (MR2470516).
* S. Garoufalidis, A. Its, A. Kapaev, and M. Mariño, *Asymptotics of the instantons of Painlevé I*,
  *Int. Math. Res. Not. IMRN* **2012**, no. 3, 561–606, DOI: 10.1093/imrn/rnr029.
* I. Aniceto, R. Schiappa, and M. Vonk, *The resurgence of instantons in string theory*,
  *Commun. Number Theory Phys.* **6** (2012), no. 2, 339–496, DOI: 10.4310/cntp.2012.v6.n2.a3.
* O. Costin, M. Huang, and S. Tanveer, *Proof of the Dubrovin conjecture and analysis of the
  tritronquée solutions of $P_I$*, *Duke Math. J.* **163** (2014), no. 4, 665–704.
-/

public section

namespace ODE

open Asymptotics Filter Set
open scoped ContDiff Topology

/-! ### 1. Boutroux Tronquée and Tritronquée Existence -/

section BoutrouxExistence

/-- **Boutroux tronquée and tritronquée existence theorem for the first Painlevé equation**
(Boutroux 1913, *Ann. Sci. Éc. Norm. Supér.* (3) 30, 255–375; Wasow 1965, *Asymptotic Expansions
for Ordinary Differential Equations*, Ch. IX; Kapaev 1988, *Differential Equations* 24(10),
1107–1115; Joshi–Kitaev 2001, *Stud. Appl. Math.* 107(3), 253–291 (MR1854431);
Costin–Huang–Tanveer 2014, *Duke Math. J.* 163(4), 665–704):
both formal Painlevé I asymptotic series branches $\pm\sqrt{x / 6}$ as $x \to +\infty$ are realized
by real-analytic (`ContDiffOn ℝ ω`) real solutions of $y''(x) = 6 y(x)^2 - x$ on right half-lines
$(x_0, \infty)$ — namely the real *tronquée* solutions on the positive branch
(`HasPainleveIPosExpansion`) and Boutroux's real *tritronquée* solution on the negative branch
(`HasPainleveINegExpansion`). -/
theorem boutroux_painleveI_tronquee_existence :
    (∃ x₀ : ℝ, ∃ y : ℝ → ℝ,
      IsPainleveIOn y (Set.Ioi x₀) ∧ ContDiffOn ℝ ω y (Set.Ioi x₀) ∧
        HasPainleveIPosExpansion y) ∧
    (∃ x₀ : ℝ, ∃ y : ℝ → ℝ,
      IsPainleveIOn y (Set.Ioi x₀) ∧ ContDiffOn ℝ ω y (Set.Ioi x₀) ∧
        HasPainleveINegExpansion y) := by
  constructor
  · obtain ⟨x₀, _, y, hy_ode, hy_O⟩ := exists_isPainleveIOn_sub_sqrt_isBigO
    have hy_lim : Tendsto (fun x : ℝ ↦ y x - Real.sqrt (x / 6)) atTop (𝓝 0) :=
      hy_O.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
    exact ⟨x₀, y, hy_ode, hy_ode.contDiffOn_top,
      hasPainleveIPosExpansion_of_tendsto_sub_sqrt hy_ode hy_lim⟩
  · obtain ⟨x₁, _, y, hy_ode, _, hy_O, hy_d⟩ :=
      exists_isPainleveIOn_negBranch_order 1 le_rfl
    refine ⟨x₁, y, hy_ode, hy_ode.contDiffOn_top, ?_⟩
    rw [hasPainleveINegExpansion_iff]
    intro N
    obtain ⟨x_M, _, y_M, hyM_ode, hyM_rem, hyM_O, hyM_d⟩ :=
      exists_isPainleveIOn_negBranch_order (N + 1) (Nat.le_add_left 1 N)
    have hdv_diff : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 8 : ℝ)) * (deriv y x - deriv y_M x))
        atTop (𝓝 0) := by
      simpa only [sub_self] using (hy_d.sub hyM_d).congr fun x ↦ by ring
    have heq : y =ᶠ[atTop] y_M :=
      eventuallyEq_of_painleveINeg_decay hy_ode hyM_ode hy_O hyM_O hdv_diff
    have hrem_w : IsBigO atTop (fun x : ℝ ↦ y_M x - painleveIFormalSum (-1) (N + 1) x)
        (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by
      refine hyM_rem.trans (isBigO_iff.mpr ⟨1, ?_⟩)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _), abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
    have hterm_O : IsBigO atTop (painleveIBranchTerm (-1) (N + 1))
        (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by
      let c := -(2 / Real.sqrt 6) * ((-1 : ℝ) ^ (N + 2) * (painleveIAlpha (N + 1) : ℝ) *
        (25 / (8 * Real.sqrt 6)) ^ (N + 1))
      refine isBigO_iff.mpr ⟨|c|, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, painleveIBranchTerm_def,
        show -(2 / Real.sqrt 6) * ((-1 : ℝ) ^ (N + 1 + 1) * (painleveIAlpha (N + 1) : ℝ) *
          (25 / (8 * Real.sqrt 6)) ^ (N + 1) * x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) =
          c * x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2)) by dsimp [c]; ring,
        abs_mul]
    have hyM_N : IsBigO atTop
        (fun x : ℝ ↦ y_M x - ∑ k ∈ Finset.range (N + 1), painleveINegTerm k x)
        (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by
      refine (hrem_w.add hterm_O).congr_left fun x ↦ ?_
      rw [painleveIFormalSum_def, Finset.sum_range_succ, ← painleveIFormalSum_def,
        painleveIFormalSum_neg_one_eq]
      ring
    exact hyM_N.congr' (heq.symm.sub EventuallyEq.rfl) EventuallyEq.rfl

/-- Existence of a real-analytic Painlevé I *tronquée* solution on $(x_0, \infty)$ realizing the
positive asymptotic branch $y(x) \sim +\sqrt{x / 6} - \frac{1}{48} x^{-2} - \cdots$. -/
theorem exists_painleveI_posExpansion :
    ∃ x₀ : ℝ, ∃ y : ℝ → ℝ,
      IsPainleveIOn y (Set.Ioi x₀) ∧ ContDiffOn ℝ ω y (Set.Ioi x₀) ∧
        HasPainleveIPosExpansion y :=
  boutroux_painleveI_tronquee_existence.1

/-- Existence of a real-analytic Painlevé I *tritronquée* solution on $(x_0, \infty)$ realizing the
negative asymptotic branch $y(x) \sim -\sqrt{x / 6} - \frac{1}{48} x^{-2} + \cdots$. -/
theorem exists_painleveI_negExpansion :
    ∃ x₀ : ℝ, ∃ y : ℝ → ℝ,
      IsPainleveIOn y (Set.Ioi x₀) ∧ ContDiffOn ℝ ω y (Set.Ioi x₀) ∧
        HasPainleveINegExpansion y :=
  boutroux_painleveI_tronquee_existence.2

/-- Simultaneous existence on a common right half-line $(x_0, \infty)$ of real-analytic Painlevé I
solutions $y_+, y_-$ realizing the positive and negative asymptotic branches, with
$y_+(x) / \sqrt{x / 6} \to 1$, $y_-(x) / \sqrt{x / 6} \to -1$, and eventually
$y_-(x) < 0 < y_+(x)$. -/
theorem exists_painleveI_pos_and_neg_common_Ioi :
    ∃ x₀ : ℝ, ∃ y₁ y₂ : ℝ → ℝ,
      IsPainleveIOn y₁ (Ioi x₀) ∧ IsPainleveIOn y₂ (Ioi x₀) ∧
      ContDiffOn ℝ ω y₁ (Ioi x₀) ∧ ContDiffOn ℝ ω y₂ (Ioi x₀) ∧
      HasPainleveIPosExpansion y₁ ∧ HasPainleveINegExpansion y₂ ∧
      (∀ᶠ x in atTop, y₂ x < 0 ∧ 0 < y₁ x) := by
  obtain ⟨x₁, y₁, hy₁_ode, hy₁_smooth, hy₁_exp⟩ := exists_painleveI_posExpansion
  obtain ⟨x₂, y₂, hy₂_ode, hy₂_smooth, hy₂_exp⟩ := exists_painleveI_negExpansion
  let x₀ : ℝ := max x₁ x₂
  have hsub₁ : Ioi x₀ ⊆ Ioi x₁ := Ioi_subset_Ioi (le_max_left x₁ x₂)
  have hsub₂ : Ioi x₀ ⊆ Ioi x₂ := Ioi_subset_Ioi (le_max_right x₁ x₂)
  refine ⟨x₀, y₁, y₂, hy₁_ode.mono hsub₁ isOpen_Ioi, hy₂_ode.mono hsub₂ isOpen_Ioi,
    hy₁_smooth.mono hsub₁, hy₂_smooth.mono hsub₂, hy₁_exp, hy₂_exp, ?_⟩
  have hpos_ev := (tendsto_order.mp hy₁_exp.tendsto_div_sqrt).1 0 zero_lt_one
  have hneg_ev := (tendsto_order.mp hy₂_exp.tendsto_div_sqrt).2 0 (by norm_num)
  filter_upwards [hpos_ev, hneg_ev, eventually_gt_atTop (0 : ℝ)] with x hpos hneg hx
  have hsq : 0 < Real.sqrt (x / 6) := Real.sqrt_pos.mpr (by positivity)
  exact ⟨(div_neg_iff.mp hneg).resolve_left (not_and_of_not_right _ hsq.not_gt) |>.1,
    (div_pos_iff.mp hpos).resolve_right (not_and_of_not_right _ hsq.not_gt) |>.1⟩

/-- Asymmetric half-line dichotomy (positive branch): there exists a pole-free smooth real
Painlevé I solution $y_+$ on a right half-line $(x_0, \infty)$ with `HasPainleveIPosExpansion y_+`,
yet $y_+$ admits no $C^2$ Painlevé I continuation to all of $\mathbb{R}$. -/
theorem not_exists_global_extension_of_posExpansion :
    ∃ x₀ : ℝ, ∃ y : ℝ → ℝ,
      IsPainleveIOn y (Ioi x₀) ∧ HasPainleveIPosExpansion y ∧
        ¬ ∃ Y : ℝ → ℝ, IsPainleveI Y ∧ EqOn Y y (Ioi x₀) := by
  obtain ⟨x₀, y, hy, _, hexp⟩ := exists_painleveI_posExpansion
  refine ⟨x₀, y, hy, hexp, ?_⟩
  rintro ⟨Y, hY, _⟩
  exact not_exists_isPainleveI ⟨Y, hY⟩

/-- Asymmetric half-line dichotomy (negative tritronquée branch): there exists a smooth pole-free
real Painlevé I solution $y_-$ on a right half-line $(x_0, \infty)$ with
`HasPainleveINegExpansion y_-`, yet $y_-$ admits no $C^2$ Painlevé I continuation to all of
$\mathbb{R}$. -/
theorem not_exists_global_extension_of_negExpansion :
    ∃ x₀ : ℝ, ∃ y : ℝ → ℝ,
      IsPainleveIOn y (Ioi x₀) ∧ HasPainleveINegExpansion y ∧
        ¬ ∃ Y : ℝ → ℝ, IsPainleveI Y ∧ EqOn Y y (Ioi x₀) := by
  obtain ⟨x₀, y, hy, _, hexp⟩ := exists_painleveI_negExpansion
  refine ⟨x₀, y, hy, hexp, ?_⟩
  rintro ⟨Y, hY, _⟩
  exact not_exists_isPainleveI ⟨Y, hY⟩

end BoutrouxExistence

/-! ### 2. Exact Painlevé I Stokes Constant and Consequences -/

section StokesConstant

/-- **Exact Painlevé I Stokes and formal-asymptotic limit constant**
(Kapaev 1988, *Differential Equations* 24(10), 1107–1115; Kapaev–Kitaev 1993,
*Lett. Math. Phys.* 27(4), 243–252 (MR1223209); Takei 1995, *RIMS Kôkyûroku* 931, 70–99
(MR1404282); Costin 1998, *Duke Math. J.* 93(2), 289–344; Joshi–Kitaev 2001, *Stud. Appl. Math.*
107(3), 253–291, Proposition 18 (MR1854431); Garoufalidis–Lê–Mariño 2008, *SIGMA* 4, Paper 080,
Section 3.2 (MR2470516); Garoufalidis–Its–Kapaev–Mariño 2012, *Int. Math. Res. Not. IMRN*
2012(3), 561–606; Aniceto–Schiappa–Vonk 2012, *Commun. Number Theory Phys.* 6(2), 339–496):
the normalized limit of the formal Painlevé I recurrence coefficients equals
$$c_{\mathrm{PI}} = \lim_{n \to \infty} \frac{\alpha_n}{((n - 1)!)^2}
  = \frac{\sqrt{15}}{20 \pi^2}.$$ -/
theorem takei_joshi_kitaev_painleveI_stokes :
    painleveIStokesConst = Real.sqrt 15 / (20 * Real.pi ^ 2) :=
  PaperLib.Analysis.PainleveI.painleveIStokesConst_eq_exact

/-- Exact factorial-squared asymptotic limit of the formal Painlevé I recurrence coefficients:
$$\lim_{n \to \infty} \frac{\alpha_n}{((n - 1)!)^2} = \frac{\sqrt{15}}{20 \pi^2}.$$ -/
theorem tendsto_painleveIAlpha_div_factorial_sq_eq :
    Tendsto (fun n : ℕ ↦ (painleveIAlpha n : ℝ) / (((n - 1).factorial : ℝ) ^ 2))
      atTop (𝓝 (Real.sqrt 15 / (20 * Real.pi ^ 2))) :=
  takei_joshi_kitaev_painleveI_stokes ▸ tendsto_painleveIAlpha_div_factorial_sq

/-- Exact Gamma-function asymptotic equivalence for the formal Painlevé I recurrence coefficients:
$$\lim_{n \to \infty}
  \frac{\alpha_n}{\frac{1}{2\pi}\sqrt{\frac{6}{5\pi}}\,(1/4)^n\,\Gamma(2n - 1/2)} = 1.$$ -/
theorem tendsto_painleveIAlpha_div_gamma :
    Tendsto
      (fun n : ℕ ↦
        (painleveIAlpha n : ℝ) /
          (1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)) * (1 / 4 : ℝ) ^ n *
            Real.Gamma (2 * (n : ℝ) - 1 / 2)))
      atTop (𝓝 1) := by
  have hC_ne : Real.sqrt 15 / (20 * Real.pi ^ 2) ≠ 0 := by positivity
  have h := tendsto_painleveIAlpha_div_gamma_eq_stokes_div
  rwa [takei_joshi_kitaev_painleveI_stokes, div_self hC_ne] at h

/-- Tight eight-digit enclosure $0.01962076 < c_{\mathrm{PI}} < 0.01962077$ of
`painleveIStokesConst`. -/
theorem painleveIStokesConst_approx :
    (0.01962076 : ℝ) < painleveIStokesConst ∧ painleveIStokesConst < 0.01962077 := by
  rw [takei_joshi_kitaev_painleveI_stokes]
  exact stokesTargetConst_approx

/-- Quantitative rational proximity bound between the normalized Painlevé I recurrence limit
`painleveIStokesConst` and $\sqrt{15} / (20 \pi^2)$, deduced directly from their common rational
enclosure $[49 / 2500, 49 / 2451]$:
$$\left|c_{\mathrm{PI}} - \frac{\sqrt{15}}{20 \pi^2}\right|
  \le \frac{49}{2451} - \frac{49}{2500}.$$ -/
theorem abs_painleveIStokesConst_sub_stokesTarget_le :
    |painleveIStokesConst - Real.sqrt 15 / (20 * Real.pi ^ 2)| ≤
      49 / 2451 - 49 / 2500 := by
  have ht : Real.sqrt 15 / (20 * Real.pi ^ 2) ∈ Set.Icc (49 / 2500 : ℝ) (49 / 2451) :=
    ⟨by linarith [stokesTargetConst_approx.1], by linarith [stokesTargetConst_approx.2]⟩
  rw [abs_le]
  exact ⟨by linarith [painleveIStokesConst_mem_Icc.1, ht.2],
    by linarith [painleveIStokesConst_mem_Icc.2, ht.1]⟩

end StokesConstant

end ODE

end
