module

public import PaperLib.Analysis.Distribution.Colombeau.Komatsu
public import PaperLib.Analysis.Distribution.Colombeau.Seminorm

/-!
# Tempered Colombeau Generalized Ultradistribution Algebras

This module develops the Gelfand--Shilov / exponential weighted seminorms
`PaperLib.Colombeau.expWeightSeminorm` ($\nu_{h, M_p}$) on `SmoothMap Ω F`, the Roumieu and
Beurling exponential smooth non-unital algebras `PaperLib.Colombeau.RoumieuExpSmooth`
($\mathcal{O}_{\mathrm{exp}}^{\{M_p\}}(\Omega)$) and `PaperLib.Colombeau.BeurlingExpSmooth`
($\mathcal{O}_{\mathrm{exp}}^{(M_p)}(\Omega)$), the tempered Colombeau generalized
ultradistribution algebras `PaperLib.Colombeau.GenFunTauR` ($\mathcal{G}_{\tau_R}(\Omega)$) and
`PaperLib.Colombeau.GenFunTauB` ($\mathcal{G}_{\tau_B}(\Omega)$) indexed by Komatsu weight pairs
`(M, N)`, canonical Beurling-to-Roumieu inclusions, and non-vacuity via multivariate Gaussians.

## Main declarations

* Exponential / Gelfand--Shilov seminorm: `PaperLib.Colombeau.expWeightSeminorm`,
  `PaperLib.Colombeau.expWeightSeminorm_def`, `PaperLib.Colombeau.expWeightSeminorm_le_iff`,
  `PaperLib.Colombeau.expWeightSeminorm_lt_top_iff`,
  `PaperLib.Colombeau.expWeightSeminorm_add_le`, `PaperLib.Colombeau.expWeightSeminorm_smul`,
  `PaperLib.Colombeau.expWeightSeminorm_mono_h`, `PaperLib.Colombeau.expWeightSeminorm_mul_le`.
* Roumieu and Beurling exponential smooth algebras:
  `PaperLib.Colombeau.roumieuExpSubalgebra`, `PaperLib.Colombeau.RoumieuExpSmooth`,
  `PaperLib.Colombeau.beurlingExpSubalgebra`, `PaperLib.Colombeau.BeurlingExpSmooth`,
  `PaperLib.Colombeau.beurlingExpSubalgebra_le_roumieu`, `PaperLib.Colombeau.beurlingToRoumieu`,
  `PaperLib.Colombeau.beurlingToRoumieu_injective`.
* Tempered generalized ultradistribution algebras:
  `PaperLib.Colombeau.moderateTauRSubalgebra`, `PaperLib.Colombeau.ModerateTauRNet`,
  `PaperLib.Colombeau.negligibleTauRRingCon`, `PaperLib.Colombeau.GenFunTauR`,
  `PaperLib.Colombeau.GenFunTauR.mk`, `PaperLib.Colombeau.GenFunTauR.mk_eq_zero_iff`,
  `PaperLib.Colombeau.moderateTauBSubalgebra`, `PaperLib.Colombeau.ModerateTauBNet`,
  `PaperLib.Colombeau.negligibleTauBRingCon`, `PaperLib.Colombeau.GenFunTauB`,
  `PaperLib.Colombeau.GenFunTauB.mk`, `PaperLib.Colombeau.GenFunTauB.mk_eq_zero_iff`,
  `PaperLib.Colombeau.moderateTauBToR`, `PaperLib.Colombeau.moderateTauBToR_injective`,
  `PaperLib.Colombeau.negligibleTauB_le_negligibleTauR`, `PaperLib.Colombeau.genFunTauBToR`.
* Gaussian non-vacuity witnesses: `PaperLib.Colombeau.contDiff_gaussian`,
  `PaperLib.Colombeau.gaussian_mem_beurlingExpSubalgebra`,
  `PaperLib.Colombeau.instNontrivialBeurlingExpSmoothTop`,
  `PaperLib.Colombeau.instNontrivialRoumieuExpSmoothTop`,
  `PaperLib.Colombeau.instNontrivialGenFunTauBTop`,
  `PaperLib.Colombeau.instNontrivialGenFunTauRTop`.

## References

* J. F. Colombeau, *Multiplication of Distributions*, Lecture Notes in Mathematics,
  Springer, 1992 (DOI: `10.1007/bfb0088952`, ISBN: `978-3-540-56288-7`).
* M. Grosser, M. Kunzinger, M. Oberguggenberger, R. Steinbauer, *Geometric Theory of
  Generalized Functions with Applications to General Relativity*, Springer, 2001
  (DOI: `10.1007/978-94-015-9845-3`, ISBN: `978-90-481-5880-5`).
-/

public noncomputable section

open Filter Finset Function Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.Colombeau

/-! ### Section 1: Exponential / Gelfand--Shilov Seminorms -/

section ExpWeightSeminorm

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Exponential / Gelfand--Shilov seminorm $\nu_{h, M_p}(f) \in [0, \infty]$ on `SmoothMap Ω F`,
defined by
$\sup_{x \in \Omega,\, \alpha, \beta \in \mathbb{N}_0^d}
  \frac{h^{|\alpha| + |\beta|} |x^\beta| \|\partial^\alpha f(x)\|}{M_{|\alpha|} M_{|\beta|}}$. -/
@[expose] def expWeightSeminorm (M : ℕ → ℝ) (h : ℝ) (f : SmoothMap Ω F) : ℝ≥0∞ :=
  ⨆ (x : Ω) (α : MultiIndex d) (β : MultiIndex d),
    ENNReal.ofReal
      (h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
        ‖euclidPartialDeriv α f.extend x.1‖) /
      ENNReal.ofReal (M α.degree * M β.degree)

/-- Definitional unfolding of `expWeightSeminorm`. -/
theorem expWeightSeminorm_def (M : ℕ → ℝ) (h : ℝ) (f : SmoothMap Ω F) :
    expWeightSeminorm M h f =
      ⨆ (x : Ω) (α : MultiIndex d) (β : MultiIndex d),
        ENNReal.ofReal
          (h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
            ‖euclidPartialDeriv α f.extend x.1‖) /
          ENNReal.ofReal (M α.degree * M β.degree) := rfl

/-- Every point `x : Ω` and multi-index pair `(α, β)` has its weighted derivative-monomial term
bounded by `expWeightSeminorm M h f`. -/
theorem expWeightSeminorm_apply_le (M : ℕ → ℝ) (h : ℝ) (f : SmoothMap Ω F)
    (x : Ω) (α β : MultiIndex d) :
    ENNReal.ofReal
        (h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
          ‖euclidPartialDeriv α f.extend x.1‖) /
        ENNReal.ofReal (M α.degree * M β.degree) ≤
      expWeightSeminorm M h f :=
  le_iSup_of_le x <| le_iSup_of_le α <| le_iSup
    (fun γ : MultiIndex d ↦
      ENNReal.ofReal
        (h ^ (α.degree + γ.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) γ| *
          ‖euclidPartialDeriv α f.extend x.1‖) /
        ENNReal.ofReal (M α.degree * M γ.degree)) β

/-- Upper-bound characterization of `expWeightSeminorm M h f` against finite nonnegative reals
for a Komatsu weight sequence `M` and `h > 0`. -/
theorem expWeightSeminorm_le_iff {M : ℕ → ℝ} (hM : IsKomatsuSeq M)
    {h : ℝ} (hh : 0 < h) (f : SmoothMap Ω F) {C : ℝ} (hC : 0 ≤ C) :
    expWeightSeminorm M h f ≤ ENNReal.ofReal C ↔
      ∀ (x : Ω) (α β : MultiIndex d),
        h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
          ‖euclidPartialDeriv α f.extend x.1‖ ≤ C * (M α.degree * M β.degree) := by
  simp only [expWeightSeminorm_def, iSup_le_iff]
  refine forall₃_congr fun x α β ↦ ?_
  have hden : 0 < M α.degree * M β.degree := mul_pos (hM.pos α.degree) (hM.pos β.degree)
  have hnum : 0 ≤ h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
      ‖euclidPartialDeriv α f.extend x.1‖ := by positivity
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hden).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hC, ENNReal.ofReal_eq_coe_nnreal hnum,
    ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hC hden.le), ENNReal.coe_le_coe]
  rfl

/-- Finiteness characterization of `expWeightSeminorm M h f` for a Komatsu weight sequence `M`
and `h > 0`. -/
theorem expWeightSeminorm_lt_top_iff {M : ℕ → ℝ} (hM : IsKomatsuSeq M)
    {h : ℝ} (hh : 0 < h) (f : SmoothMap Ω F) :
    expWeightSeminorm M h f < ⊤ ↔
      ∃ C ≥ (0 : ℝ), ∀ (x : Ω) (α β : MultiIndex d),
        h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
          ‖euclidPartialDeriv α f.extend x.1‖ ≤ C * (M α.degree * M β.degree) := by
  refine ⟨fun hlt ↦ ⟨(expWeightSeminorm M h f).toReal, ENNReal.toReal_nonneg,
    (expWeightSeminorm_le_iff hM hh f ENNReal.toReal_nonneg).mp
      (le_of_eq (ENNReal.ofReal_toReal hlt.ne).symm)⟩, ?_⟩
  rintro ⟨C, hC, hbd⟩
  exact lt_of_le_of_lt ((expWeightSeminorm_le_iff hM hh f hC).mpr hbd) ENNReal.ofReal_lt_top

/-- On an empty open set `Ω`, every `expWeightSeminorm` vanishes. -/
theorem expWeightSeminorm_empty [IsEmpty Ω] (M : ℕ → ℝ) (h : ℝ) (f : SmoothMap Ω F) :
    expWeightSeminorm M h f = 0 := by simp [expWeightSeminorm_def]

/-- The exponential weighted seminorm of the zero smooth map vanishes. -/
@[simp, grind =] theorem expWeightSeminorm_zero (M : ℕ → ℝ) (h : ℝ) :
    expWeightSeminorm M h (0 : SmoothMap Ω F) = 0 := by
  simp [expWeightSeminorm_def, SmoothMap.extend_zero]

/-- Negation preserves `expWeightSeminorm`. -/
@[simp, grind =] theorem expWeightSeminorm_neg (M : ℕ → ℝ) (h : ℝ) (f : SmoothMap Ω F) :
    expWeightSeminorm M h (-f) = expWeightSeminorm M h f := by
  simp [expWeightSeminorm_def, SmoothMap.extend_neg]

/-- Subadditivity of `expWeightSeminorm` on `SmoothMap Ω F`. -/
theorem expWeightSeminorm_add_le (M : ℕ → ℝ) (h : ℝ) (f g : SmoothMap Ω F) :
    expWeightSeminorm M h (f + g) ≤ expWeightSeminorm M h f + expWeightSeminorm M h g := by
  refine iSup₂_le fun x α ↦ iSup_le fun β ↦ ?_
  have hf : ContDiffAt ℝ α.degree f.extend x.1 := (f.contDiffAt_extend x.2).of_le (by simp)
  have hg : ContDiffAt ℝ α.degree g.extend x.1 := (g.contDiffAt_extend x.2).of_le (by simp)
  let w : ℝ := h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β|
  let d₀ : ℝ≥0∞ := ENNReal.ofReal (M α.degree * M β.degree)
  have hnum_le : ENNReal.ofReal (w * ‖euclidPartialDeriv α (f + g).extend x.1‖) ≤
      ENNReal.ofReal (w * ‖euclidPartialDeriv α f.extend x.1‖) +
        ENNReal.ofReal (w * ‖euclidPartialDeriv α g.extend x.1‖) := by
    rw [SmoothMap.extend_add, euclidPartialDeriv_add hf hg]
    by_cases hw : 0 ≤ w
    · refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
        (ENNReal.ofReal_add (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hw (norm_nonneg _)))
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    · push Not at hw
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hw.le (norm_nonneg _))]
      exact zero_le
  calc ENNReal.ofReal (w * ‖euclidPartialDeriv α (f + g).extend x.1‖) / d₀
      ≤ (ENNReal.ofReal (w * ‖euclidPartialDeriv α f.extend x.1‖) +
          ENNReal.ofReal (w * ‖euclidPartialDeriv α g.extend x.1‖)) / d₀ :=
        ENNReal.div_le_div_right hnum_le d₀
    _ = ENNReal.ofReal (w * ‖euclidPartialDeriv α f.extend x.1‖) / d₀ +
          ENNReal.ofReal (w * ‖euclidPartialDeriv α g.extend x.1‖) / d₀ := ENNReal.add_div
    _ ≤ expWeightSeminorm M h f + expWeightSeminorm M h g :=
        add_le_add (expWeightSeminorm_apply_le M h f x α β)
          (expWeightSeminorm_apply_le M h g x α β)

/-- Subadditivity of `expWeightSeminorm` for differences in `SmoothMap Ω F`. -/
theorem expWeightSeminorm_sub_le (M : ℕ → ℝ) (h : ℝ) (f g : SmoothMap Ω F) :
    expWeightSeminorm M h (f - g) ≤ expWeightSeminorm M h f + expWeightSeminorm M h g := by
  rw [sub_eq_add_neg]
  exact (expWeightSeminorm_add_le M h f (-g)).trans_eq (by rw [expWeightSeminorm_neg])

/-- Absolute homogeneity of `expWeightSeminorm` under scalar multiplication. -/
theorem expWeightSeminorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (M : ℕ → ℝ) (h : ℝ) (c : 𝕜) (f : SmoothMap Ω F) :
    expWeightSeminorm M h (c • f) = ENNReal.ofReal ‖c‖ * expWeightSeminorm M h f := by
  have heq : ∀ (x : Ω) (α β : MultiIndex d),
      ENNReal.ofReal (h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
          ‖euclidPartialDeriv α (c • f).extend x.1‖) / ENNReal.ofReal (M α.degree * M β.degree) =
        ENNReal.ofReal ‖c‖ *
          (ENNReal.ofReal (h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
            ‖euclidPartialDeriv α f.extend x.1‖) / ENNReal.ofReal (M α.degree * M β.degree)) := by
    intro x α β
    have hf : ContDiffAt ℝ α.degree f.extend x.1 := (f.contDiffAt_extend x.2).of_le (by simp)
    rw [SmoothMap.extend_smul, euclidPartialDeriv_smul c hf, norm_smul]
    let w : ℝ := h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β|
    have hmul : ENNReal.ofReal (w * (‖c‖ * ‖euclidPartialDeriv α f.extend x.1‖)) =
        ENNReal.ofReal ‖c‖ * ENNReal.ofReal (w * ‖euclidPartialDeriv α f.extend x.1‖) := by
      rw [show w * (‖c‖ * ‖euclidPartialDeriv α f.extend x.1‖) =
        ‖c‖ * (w * ‖euclidPartialDeriv α f.extend x.1‖) by ring]
      by_cases hw : 0 ≤ w
      · exact ENNReal.ofReal_mul (norm_nonneg c)
      · push Not at hw
        have h1 : ‖c‖ * (w * ‖euclidPartialDeriv α f.extend x.1‖) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (norm_nonneg c)
            (mul_nonpos_of_nonpos_of_nonneg hw.le (norm_nonneg _))
        have h2 : w * ‖euclidPartialDeriv α f.extend x.1‖ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hw.le (norm_nonneg _)
        rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2, mul_zero]
    rw [hmul, mul_div_assoc]
  simp only [expWeightSeminorm_def, heq, ENNReal.mul_iSup]

/-- Scalar-multiplication bound for `expWeightSeminorm`. -/
theorem expWeightSeminorm_smul_le {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (M : ℕ → ℝ) (h : ℝ) (c : 𝕜) (f : SmoothMap Ω F) :
    expWeightSeminorm M h (c • f) ≤ ENNReal.ofReal ‖c‖ * expWeightSeminorm M h f :=
  (expWeightSeminorm_smul M h c f).le

/-- Monotonicity of `expWeightSeminorm` in the parameter `h > 0`. -/
theorem expWeightSeminorm_mono_h (M : ℕ → ℝ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₁₂ : h₁ ≤ h₂)
    (f : SmoothMap Ω F) : expWeightSeminorm M h₁ f ≤ expWeightSeminorm M h₂ f := by
  refine iSup₂_le fun x α ↦ iSup_le fun β ↦ ?_
  have hpow : h₁ ^ (α.degree + β.degree) ≤ h₂ ^ (α.degree + β.degree) :=
    pow_le_pow_left₀ hh₁.le hh₁₂ (α.degree + β.degree)
  have hle : h₁ ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
        ‖euclidPartialDeriv α f.extend x.1‖ ≤
      h₂ ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
        ‖euclidPartialDeriv α f.extend x.1‖ := by gcongr
  exact (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hle) _).trans
    (expWeightSeminorm_apply_le M h₂ f x α β)

private lemma expWeightSeminorm_mul_term_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {M : ℕ → ℝ} (hM : IsKomatsuSeq M) {h : ℝ} (hh : 0 < h) (f g : SmoothMap Ω A)
    (x : Ω) {α : MultiIndex d} (β : MultiIndex d) {γ : MultiIndex d} (hγle : γ ≤ α) :
    ENNReal.ofReal ((2⁻¹ : ℝ) ^ (α.degree + β.degree) * (α.choose γ : ℝ) *
        (h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
          (‖euclidPartialDeriv γ f.extend x.1‖ *
            ‖euclidPartialDeriv (α - γ) g.extend x.1‖)) / (M α.degree * M β.degree)) ≤
      (2⁻¹ : ℝ≥0∞) ^ (α.degree + β.degree) * (α.choose γ : ℝ≥0∞) *
        (expWeightSeminorm M h f * expWeightSeminorm M h g) := by
  have hdeg_add : γ.degree + (α - γ).degree = α.degree := by
    have hsub := MultiIndex.degree_sub hγle
    have hle : γ.degree ≤ α.degree := Finset.sum_le_sum fun j _ ↦ hγle j
    omega
  have hden_le : (M γ.degree * M β.degree) * (M (α - γ).degree * M (0 : MultiIndex d).degree) ≤
      M α.degree * M β.degree := by
    simp only [MultiIndex.degree_zero, hM.zero_eq, mul_one]
    rw [mul_assoc, mul_comm (M β.degree), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by simpa [hdeg_add] using hM.mul_le_add γ.degree (α - γ).degree) (hM.pos β.degree).le
  let nf : ℝ := h ^ (γ.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
    ‖euclidPartialDeriv γ f.extend x.1‖
  let ng : ℝ := h ^ ((α - γ).degree + (0 : MultiIndex d).degree) *
    |MultiIndex.monomial (WithLp.ofLp x.1) 0| * ‖euclidPartialDeriv (α - γ) g.extend x.1‖
  have hnf : 0 ≤ nf := by dsimp [nf]; positivity
  have hng : 0 ≤ ng := by dsimp [ng]; positivity
  have hnum_eq : h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
      (‖euclidPartialDeriv γ f.extend x.1‖ * ‖euclidPartialDeriv (α - γ) g.extend x.1‖) =
      nf * ng := by
    dsimp [nf, ng]; simp only [MultiIndex.monomial_zero_right, abs_one, mul_one,
      MultiIndex.degree_zero, add_zero]
    rw [show h ^ (α.degree + β.degree) = h ^ (γ.degree + β.degree) * h ^ (α - γ).degree by
      rw [← pow_add, show γ.degree + β.degree + (α - γ).degree =
        γ.degree + (α - γ).degree + β.degree by ring, hdeg_add]]
    ring
  have hden_fg_pos : 0 < (M γ.degree * M β.degree) * (M (α - γ).degree * M 0) :=
    mul_pos (mul_pos (hM.pos _) (hM.pos _)) (mul_pos (hM.pos _) (hM.pos _))
  have hreal : (2⁻¹ : ℝ) ^ (α.degree + β.degree) * (α.choose γ : ℝ) * (nf * ng) /
      (M α.degree * M β.degree) ≤
      (2⁻¹ : ℝ) ^ (α.degree + β.degree) * (α.choose γ : ℝ) *
        ((nf / (M γ.degree * M β.degree)) * (ng / (M (α - γ).degree * M 0))) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg hnf hng) hden_fg_pos
      (by simpa [MultiIndex.degree_zero] using hden_le)
  rw [hnum_eq]; refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  have h2inv : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (α.degree + β.degree) := by positivity
  rw [ENNReal.ofReal_mul (mul_nonneg h2inv (Nat.cast_nonneg _)), ENNReal.ofReal_mul h2inv,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (div_nonneg hnf (mul_pos (hM.pos _) (hM.pos _)).le),
    ENNReal.ofReal_div_of_pos (mul_pos (hM.pos _) (hM.pos _)),
    ENNReal.ofReal_div_of_pos (mul_pos (hM.pos _) (hM.pos _))]
  have hle_f := expWeightSeminorm_apply_le M h f x γ β
  have hle_g := expWeightSeminorm_apply_le M h g x (α - γ) 0
  simp only [MultiIndex.degree_zero, add_zero, MultiIndex.monomial_zero_right, abs_one,
    mul_one] at hle_g
  have hle_g' : ENNReal.ofReal ng / ENNReal.ofReal (M (α - γ).degree * M 0) ≤
      expWeightSeminorm M h g := by
    simpa [ng, MultiIndex.degree_zero] using hle_g
  gcongr

/-- Submultiplicativity of `expWeightSeminorm` with half-scale radius `h / 2` on `SmoothMap Ω A`
over a normed commutative `ℝ`-algebra `A` for any Komatsu weight sequence `M` and `h > 0`. -/
theorem expWeightSeminorm_mul_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {M : ℕ → ℝ} (hM : IsKomatsuSeq M) {h : ℝ} (hh : 0 < h) (f g : SmoothMap Ω A) :
    expWeightSeminorm M (h / 2) (f * g) ≤ expWeightSeminorm M h f * expWeightSeminorm M h g := by
  refine iSup₂_le fun x α ↦ iSup_le fun β ↦ ?_
  have hf : ContDiffAt ℝ α.degree f.extend x.1 := (f.contDiffAt_extend x.2).of_le (by simp)
  have hg : ContDiffAt ℝ α.degree g.extend x.1 := (g.contDiffAt_extend x.2).of_le (by simp)
  have hev : (f * g).extend =ᶠ[𝓝 x.1] f.extend * g.extend := by
    filter_upwards [Ω.isOpen.mem_nhds x.2] with y hy
    change (f * g).extend y = f.extend y * g.extend y
    rw [(f * g).extend_apply_of_mem hy, f.extend_apply_of_mem hy, g.extend_apply_of_mem hy]; rfl
  rw [euclidPartialDeriv_congr_of_eventuallyEq hev α, euclidPartialDeriv_mul α hf hg]
  have hden_pos : 0 < M α.degree * M β.degree := mul_pos (hM.pos α.degree) (hM.pos β.degree)
  have hnorm_sum :
      ‖∑ γ ∈ MultiIndex.iicFinset α, (α.choose γ : ℝ) •
          (euclidPartialDeriv γ f.extend x.1 * euclidPartialDeriv (α - γ) g.extend x.1)‖ ≤
        ∑ γ ∈ MultiIndex.iicFinset α, (α.choose γ : ℝ) *
          (‖euclidPartialDeriv γ f.extend x.1‖ *
            ‖euclidPartialDeriv (α - γ) g.extend x.1‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
  have hreal : (h / 2) ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
        ‖∑ γ ∈ MultiIndex.iicFinset α, (α.choose γ : ℝ) •
          (euclidPartialDeriv γ f.extend x.1 * euclidPartialDeriv (α - γ) g.extend x.1)‖ /
          (M α.degree * M β.degree) ≤
      ∑ γ ∈ MultiIndex.iicFinset α, (2⁻¹ : ℝ) ^ (α.degree + β.degree) * (α.choose γ : ℝ) *
        (h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
          (‖euclidPartialDeriv γ f.extend x.1‖ * ‖euclidPartialDeriv (α - γ) g.extend x.1‖)) /
        (M α.degree * M β.degree) := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hnorm_sum (by positivity)).trans_eq ?_) hden_pos.le
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [div_eq_mul_inv, mul_pow]; ring
  rw [← ENNReal.ofReal_div_of_pos hden_pos]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun γ _ ↦ by positivity]
  have h2pow : (2 : ℝ≥0∞) ^ α.degree ≤ (2 : ℝ≥0∞) ^ (α.degree + β.degree) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  calc ∑ γ ∈ MultiIndex.iicFinset α, _
      ≤ ∑ γ ∈ MultiIndex.iicFinset α,
          ((2⁻¹ : ℝ≥0∞) ^ (α.degree + β.degree) * (α.choose γ : ℝ≥0∞)) *
            (expWeightSeminorm M h f * expWeightSeminorm M h g) :=
        Finset.sum_le_sum fun γ hγ ↦
          expWeightSeminorm_mul_term_le hM hh f g x β (MultiIndex.mem_iicFinset_iff.mp hγ)
    _ = (2⁻¹ : ℝ≥0∞) ^ (α.degree + β.degree) * (2 : ℝ≥0∞) ^ α.degree *
          (expWeightSeminorm M h f * expWeightSeminorm M h g) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, MultiIndex.sum_iicFinset_choose α,
          Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ (α.degree + β.degree) * (2 : ℝ≥0∞) ^ (α.degree + β.degree) *
          (expWeightSeminorm M h f * expWeightSeminorm M h g) := by gcongr
    _ = expWeightSeminorm M h f * expWeightSeminorm M h g := by
        rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, one_mul]

end ExpWeightSeminorm

/-! ### Section 2: Roumieu and Beurling Exponential Smooth Algebras -/

section ExpSmoothAlgebras

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
  [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (M : ℕ → ℝ) (hM : IsKomatsuSeq M)

/-- The Roumieu exponential smooth non-unital `𝕜`-subalgebra
$\mathcal{O}_{\mathrm{exp}}^{\{M_p\}}(\Omega)$ of `SmoothMap Ω 𝕜`. -/
@[expose] def roumieuExpSubalgebra : NonUnitalSubalgebra 𝕜 (SmoothMap Ω 𝕜) where
  carrier := {f | ∃ h > (0 : ℝ), expWeightSeminorm M h f < ⊤}
  zero_mem' := ⟨1, zero_lt_one, by simp⟩
  add_mem' {f g} hf hg := by
    obtain ⟨h₁, hh₁, hf₁⟩ := hf; obtain ⟨h₂, hh₂, hg₂⟩ := hg
    have hh : 0 < min h₁ h₂ := lt_min hh₁ hh₂
    exact ⟨min h₁ h₂, hh, (expWeightSeminorm_add_le M (min h₁ h₂) f g).trans_lt
      (ENNReal.add_lt_top.mpr
        ⟨(expWeightSeminorm_mono_h M hh (min_le_left _ _) f).trans_lt hf₁,
         (expWeightSeminorm_mono_h M hh (min_le_right _ _) g).trans_lt hg₂⟩)⟩
  mul_mem' {f g} hf hg := by
    obtain ⟨h₁, hh₁, hf₁⟩ := hf; obtain ⟨h₂, hh₂, hg₂⟩ := hg
    have hh : 0 < min h₁ h₂ := lt_min hh₁ hh₂
    exact ⟨min h₁ h₂ / 2, half_pos hh, (expWeightSeminorm_mul_le hM hh f g).trans_lt
      (ENNReal.mul_lt_top
        ((expWeightSeminorm_mono_h M hh (min_le_left _ _) f).trans_lt hf₁)
        ((expWeightSeminorm_mono_h M hh (min_le_right _ _) g).trans_lt hg₂))⟩
  smul_mem' c {f} hf := by
    obtain ⟨h, hh, hf_lt⟩ := hf
    exact ⟨h, hh, (expWeightSeminorm_smul_le M h c f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt)⟩

@[grind =] lemma mem_roumieuExpSubalgebra_iff {f : SmoothMap Ω 𝕜} :
    f ∈ roumieuExpSubalgebra Ω 𝕜 M hM ↔ ∃ h > (0 : ℝ), expWeightSeminorm M h f < ⊤ := Iff.rfl

/-- The Roumieu exponential smooth non-unital `𝕜`-algebra
$\mathcal{O}_{\mathrm{exp}}^{\{M_p\}}(\Omega)$. -/
@[expose] def RoumieuExpSmooth : Type _ := roumieuExpSubalgebra Ω 𝕜 M hM

/-- Non-unital commutative ring structure on `RoumieuExpSmooth Ω 𝕜 M hM`. -/
instance instNonUnitalCommRingRoumieuExpSmooth :
    NonUnitalCommRing (RoumieuExpSmooth Ω 𝕜 M hM) :=
  (roumieuExpSubalgebra Ω 𝕜 M hM).toNonUnitalCommRing
/-- `𝕜`-module structure on `RoumieuExpSmooth Ω 𝕜 M hM`. -/
instance instModuleRoumieuExpSmooth : Module 𝕜 (RoumieuExpSmooth Ω 𝕜 M hM) :=
  (roumieuExpSubalgebra Ω 𝕜 M hM).instModule
/-- Canonical `Inhabited` witness `0` on `RoumieuExpSmooth Ω 𝕜 M hM`. -/
instance instInhabitedRoumieuExpSmooth : Inhabited (RoumieuExpSmooth Ω 𝕜 M hM) := ⟨0⟩
/-- Coercion from `RoumieuExpSmooth Ω 𝕜 M hM` to `SmoothMap Ω 𝕜`. -/
instance instCoeOutRoumieuExpSmooth :
    CoeOut (RoumieuExpSmooth Ω 𝕜 M hM) (SmoothMap Ω 𝕜) := ⟨Subtype.val⟩

/-- The Beurling exponential smooth non-unital `𝕜`-subalgebra
$\mathcal{O}_{\mathrm{exp}}^{(M_p)}(\Omega)$ of `SmoothMap Ω 𝕜`. -/
@[expose] def beurlingExpSubalgebra : NonUnitalSubalgebra 𝕜 (SmoothMap Ω 𝕜) where
  carrier := {f | ∀ h > (0 : ℝ), expWeightSeminorm M h f < ⊤}
  zero_mem' h _ := by simp
  add_mem' {f g} hf hg h hh :=
    (expWeightSeminorm_add_le M h f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf h hh, hg h hh⟩)
  mul_mem' {f g} hf hg h hh := by
    have hh2 : 0 < 2 * h := by positivity
    rw [show h = (2 * h) / 2 by ring]
    exact (expWeightSeminorm_mul_le hM hh2 f g).trans_lt
      (ENNReal.mul_lt_top (hf (2 * h) hh2) (hg (2 * h) hh2))
  smul_mem' c {f} hf h hh :=
    (expWeightSeminorm_smul_le M h c f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf h hh))

@[grind =] lemma mem_beurlingExpSubalgebra_iff {f : SmoothMap Ω 𝕜} :
    f ∈ beurlingExpSubalgebra Ω 𝕜 M hM ↔ ∀ h > (0 : ℝ), expWeightSeminorm M h f < ⊤ := Iff.rfl

/-- The Beurling exponential smooth non-unital `𝕜`-algebra
$\mathcal{O}_{\mathrm{exp}}^{(M_p)}(\Omega)$. -/
@[expose] def BeurlingExpSmooth : Type _ := beurlingExpSubalgebra Ω 𝕜 M hM

/-- Non-unital commutative ring structure on `BeurlingExpSmooth Ω 𝕜 M hM`. -/
instance instNonUnitalCommRingBeurlingExpSmooth :
    NonUnitalCommRing (BeurlingExpSmooth Ω 𝕜 M hM) :=
  (beurlingExpSubalgebra Ω 𝕜 M hM).toNonUnitalCommRing
/-- `𝕜`-module structure on `BeurlingExpSmooth Ω 𝕜 M hM`. -/
instance instModuleBeurlingExpSmooth : Module 𝕜 (BeurlingExpSmooth Ω 𝕜 M hM) :=
  (beurlingExpSubalgebra Ω 𝕜 M hM).instModule
/-- Canonical `Inhabited` witness `0` on `BeurlingExpSmooth Ω 𝕜 M hM`. -/
instance instInhabitedBeurlingExpSmooth : Inhabited (BeurlingExpSmooth Ω 𝕜 M hM) := ⟨0⟩
/-- Coercion from `BeurlingExpSmooth Ω 𝕜 M hM` to `SmoothMap Ω 𝕜`. -/
instance instCoeOutBeurlingExpSmooth :
    CoeOut (BeurlingExpSmooth Ω 𝕜 M hM) (SmoothMap Ω 𝕜) := ⟨Subtype.val⟩

section ExpSmoothAPI

variable {Ω 𝕜 M hM}

/-- Construct an element of `RoumieuExpSmooth Ω 𝕜 M hM` from a smooth map in
`roumieuExpSubalgebra Ω 𝕜 M hM`. -/
@[expose] def RoumieuExpSmooth.mk (f : SmoothMap Ω 𝕜) (hf : f ∈ roumieuExpSubalgebra Ω 𝕜 M hM) :
    RoumieuExpSmooth Ω 𝕜 M hM := ⟨f, hf⟩
@[simp] lemma RoumieuExpSmooth.coe_mk (f : SmoothMap Ω 𝕜)
    (hf : f ∈ roumieuExpSubalgebra Ω 𝕜 M hM) :
    ((RoumieuExpSmooth.mk f hf : RoumieuExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = f := rfl
@[ext] lemma RoumieuExpSmooth.ext {a b : RoumieuExpSmooth Ω 𝕜 M hM}
    (h : (a : SmoothMap Ω 𝕜) = b) : a = b := Subtype.ext h
@[simp, norm_cast] lemma RoumieuExpSmooth.coe_zero :
    ((0 : RoumieuExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = 0 := rfl
@[simp, norm_cast] lemma RoumieuExpSmooth.coe_add (a b : RoumieuExpSmooth Ω 𝕜 M hM) :
    ((a + b : RoumieuExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = (a : SmoothMap Ω 𝕜) + b := rfl
@[simp, norm_cast] lemma RoumieuExpSmooth.coe_neg (a : RoumieuExpSmooth Ω 𝕜 M hM) :
    ((-a : RoumieuExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = -(a : SmoothMap Ω 𝕜) := rfl
@[simp, norm_cast] lemma RoumieuExpSmooth.coe_sub (a b : RoumieuExpSmooth Ω 𝕜 M hM) :
    ((a - b : RoumieuExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = (a : SmoothMap Ω 𝕜) - b := rfl
@[simp, norm_cast] lemma RoumieuExpSmooth.coe_mul (a b : RoumieuExpSmooth Ω 𝕜 M hM) :
    ((a * b : RoumieuExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = (a : SmoothMap Ω 𝕜) * b := rfl
@[simp, norm_cast] lemma RoumieuExpSmooth.coe_smul (r : 𝕜) (a : RoumieuExpSmooth Ω 𝕜 M hM) :
    ((r • a : RoumieuExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = r • (a : SmoothMap Ω 𝕜) := rfl

/-- Construct an element of `BeurlingExpSmooth Ω 𝕜 M hM` from a smooth map in
`beurlingExpSubalgebra Ω 𝕜 M hM`. -/
@[expose] def BeurlingExpSmooth.mk (f : SmoothMap Ω 𝕜) (hf : f ∈ beurlingExpSubalgebra Ω 𝕜 M hM) :
    BeurlingExpSmooth Ω 𝕜 M hM := ⟨f, hf⟩
@[simp] lemma BeurlingExpSmooth.coe_mk (f : SmoothMap Ω 𝕜)
    (hf : f ∈ beurlingExpSubalgebra Ω 𝕜 M hM) :
    ((BeurlingExpSmooth.mk f hf : BeurlingExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = f := rfl
@[ext] lemma BeurlingExpSmooth.ext {a b : BeurlingExpSmooth Ω 𝕜 M hM}
    (h : (a : SmoothMap Ω 𝕜) = b) : a = b := Subtype.ext h
@[simp, norm_cast] lemma BeurlingExpSmooth.coe_zero :
    ((0 : BeurlingExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = 0 := rfl
@[simp, norm_cast] lemma BeurlingExpSmooth.coe_add (a b : BeurlingExpSmooth Ω 𝕜 M hM) :
    ((a + b : BeurlingExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = (a : SmoothMap Ω 𝕜) + b := rfl
@[simp, norm_cast] lemma BeurlingExpSmooth.coe_neg (a : BeurlingExpSmooth Ω 𝕜 M hM) :
    ((-a : BeurlingExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = -(a : SmoothMap Ω 𝕜) := rfl
@[simp, norm_cast] lemma BeurlingExpSmooth.coe_sub (a b : BeurlingExpSmooth Ω 𝕜 M hM) :
    ((a - b : BeurlingExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = (a : SmoothMap Ω 𝕜) - b := rfl
@[simp, norm_cast] lemma BeurlingExpSmooth.coe_mul (a b : BeurlingExpSmooth Ω 𝕜 M hM) :
    ((a * b : BeurlingExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = (a : SmoothMap Ω 𝕜) * b := rfl
@[simp, norm_cast] lemma BeurlingExpSmooth.coe_smul (r : 𝕜) (a : BeurlingExpSmooth Ω 𝕜 M hM) :
    ((r • a : BeurlingExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) = r • (a : SmoothMap Ω 𝕜) := rfl

end ExpSmoothAPI

/-- The Beurling exponential smooth algebra is contained in the Roumieu exponential smooth
algebra: `beurlingExpSubalgebra Ω 𝕜 M hM ≤ roumieuExpSubalgebra Ω 𝕜 M hM`. -/
theorem beurlingExpSubalgebra_le_roumieu :
    beurlingExpSubalgebra Ω 𝕜 M hM ≤ roumieuExpSubalgebra Ω 𝕜 M hM :=
  fun _ hf ↦ ⟨1, zero_lt_one, hf 1 zero_lt_one⟩

/-- Canonical `𝕜`-algebra inclusion `BeurlingExpSmooth Ω 𝕜 M hM →ₙₐ[𝕜] RoumieuExpSmooth Ω 𝕜 M hM`.
-/
@[expose] def beurlingToRoumieu : BeurlingExpSmooth Ω 𝕜 M hM →ₙₐ[𝕜] RoumieuExpSmooth Ω 𝕜 M hM :=
  NonUnitalSubalgebra.inclusion (beurlingExpSubalgebra_le_roumieu Ω 𝕜 M hM)

@[simp] lemma coe_beurlingToRoumieu (f : BeurlingExpSmooth Ω 𝕜 M hM) :
    ((beurlingToRoumieu Ω 𝕜 M hM f : RoumieuExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) =
      (f : SmoothMap Ω 𝕜) := rfl

/-- The inclusion `beurlingToRoumieu` is injective. -/
theorem beurlingToRoumieu_injective : Function.Injective (beurlingToRoumieu Ω 𝕜 M hM) :=
  NonUnitalSubalgebra.inclusion_injective (beurlingExpSubalgebra_le_roumieu Ω 𝕜 M hM)

end ExpSmoothAlgebras

/-! ### Section 3: Tempered Generalized Ultradistribution Algebras -/

section TauNetsAux

private lemma min_mem_Ioc {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Ioc (0 : ℝ) 1) (h₂ : η₂ ∈ Ioc (0 : ℝ) 1) :
    min η₁ η₂ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min h₁.1 h₂.1, (min_le_left _ _).trans h₁.2⟩

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
  [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {M N : ℕ → ℝ}

private def IsTauModAt (M N : ℕ → ℝ) (h : ℝ) (f : Ioc (0 : ℝ) 1 → SmoothMap Ω 𝕜) : Prop :=
  ∃ k > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
    expWeightSeminorm M h (f ε) ≤ ENNReal.ofReal (C * Real.exp (komatsuStarAssoc N (k / ε)))

private def IsTauNegAt (M N : ℕ → ℝ) (h : ℝ) (f : Ioc (0 : ℝ) 1 → SmoothMap Ω 𝕜) : Prop :=
  ∀ k > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
    expWeightSeminorm M h (f ε) ≤ ENNReal.ofReal (C * Real.exp (-komatsuStarAssoc N (k / ε)))

private lemma isTauModAt_mono_h {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₁₂ : h₁ ≤ h₂)
    {f : Ioc (0 : ℝ) 1 → SmoothMap Ω 𝕜} (hf : IsTauModAt M N h₂ f) : IsTauModAt M N h₁ f :=
  let ⟨k, hk, C, hC, η, hη, hbd⟩ := hf
  ⟨k, hk, C, hC, η, hη, fun ε hε ↦ (expWeightSeminorm_mono_h M hh₁ hh₁₂ (f ε)).trans (hbd ε hε)⟩

private lemma isTauNegAt_mono_h {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₁₂ : h₁ ≤ h₂)
    {f : Ioc (0 : ℝ) 1 → SmoothMap Ω 𝕜} (hf : IsTauNegAt M N h₂ f) : IsTauNegAt M N h₁ f :=
  fun k hk ↦ let ⟨C, hC, η, hη, hbd⟩ := hf k hk
  ⟨C, hC, η, hη, fun ε hε ↦ (expWeightSeminorm_mono_h M hh₁ hh₁₂ (f ε)).trans (hbd ε hε)⟩

private lemma isTauModAt_add (hN : IsKomatsuSeq N) {h : ℝ}
    {f g : Ioc (0 : ℝ) 1 → SmoothMap Ω 𝕜}
    (hf : IsTauModAt M N h f) (hg : IsTauModAt M N h g) : IsTauModAt M N h (f + g) := by
  obtain ⟨k₁, hk₁, C₁, hC₁, η₁, hη₁, hbd₁⟩ := hf
  obtain ⟨k₂, hk₂, C₂, hC₂, η₂, hη₂, hbd₂⟩ := hg
  refine ⟨max k₁ k₂, lt_max_iff.mpr (Or.inl hk₁), C₁ + C₂, add_nonneg hC₁ hC₂,
    min η₁ η₂, min_mem_Ioc hη₁ hη₂, fun ε hε ↦ ?_⟩
  have hm₁ := Real.exp_le_exp.mpr <| hN.komatsuStarAssoc_mono (div_pos hk₁ ε.2.1)
    (div_le_div_of_nonneg_right (le_max_left k₁ k₂) ε.2.1.le)
  have hm₂ := Real.exp_le_exp.mpr <| hN.komatsuStarAssoc_mono (div_pos hk₂ ε.2.1)
    (div_le_div_of_nonneg_right (le_max_right k₁ k₂) ε.2.1.le)
  refine (expWeightSeminorm_add_le M h (f ε) (g ε)).trans <|
    (add_le_add (hbd₁ ε (hε.trans (min_le_left _ _)))
      (hbd₂ ε (hε.trans (min_le_right _ _)))).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hC₁ (Real.exp_pos _).le)
    (mul_nonneg hC₂ (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : C₁ * Real.exp (komatsuStarAssoc N (k₁ / ε)) +
        C₂ * Real.exp (komatsuStarAssoc N (k₂ / ε)) ≤
      (C₁ + C₂) * Real.exp (komatsuStarAssoc N (max k₁ k₂ / ε)) := by
    rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hm₁ hC₁)
      (mul_le_mul_of_nonneg_left hm₂ hC₂)
  exact hle

private lemma isTauModAt_mul (hM : IsKomatsuSeq M) (hN : IsKomatsuSeq N) {h : ℝ} (hh : 0 < h)
    {f g : Ioc (0 : ℝ) 1 → SmoothMap Ω 𝕜}
    (hf : IsTauModAt M N h f) (hg : IsTauModAt M N h g) : IsTauModAt M N (h / 2) (f * g) := by
  obtain ⟨k₁, hk₁, C₁, hC₁, η₁, hη₁, hbd₁⟩ := hf
  obtain ⟨k₂, hk₂, C₂, hC₂, η₂, hη₂, hbd₂⟩ := hg
  obtain ⟨k, hk, C₀, hC₀, hexp⟩ := hN.isModerateGrowth_exp_komatsuStarAssoc_add hk₁ hk₂
  refine ⟨k, hk, C₀ * (C₁ * C₂), mul_nonneg hC₀ (mul_nonneg hC₁ hC₂),
    min η₁ η₂, min_mem_Ioc hη₁ hη₂, fun ε hε ↦ ?_⟩
  refine (expWeightSeminorm_mul_le hM hh (f ε) (g ε)).trans <|
    (mul_le_mul' (hbd₁ ε (hε.trans (min_le_left _ _)))
      (hbd₂ ε (hε.trans (min_le_right _ _)))).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hC₁ (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (C₁ * Real.exp (komatsuStarAssoc N (k₁ / ε))) *
      (C₂ * Real.exp (komatsuStarAssoc N (k₂ / ε)))
      = (C₁ * C₂) * Real.exp (komatsuStarAssoc N (k₁ / ε) + komatsuStarAssoc N (k₂ / ε)) := by
        rw [Real.exp_add]; ring
    _ ≤ (C₁ * C₂) * (C₀ * Real.exp (komatsuStarAssoc N (k / ε))) :=
        mul_le_mul_of_nonneg_left (hexp ε.1 ε.2) (mul_nonneg hC₁ hC₂)
    _ = C₀ * (C₁ * C₂) * Real.exp (komatsuStarAssoc N (k / ε)) := by ring

private lemma isTauModAt_smul {h : ℝ} (r : 𝕜) {f : Ioc (0 : ℝ) 1 → SmoothMap Ω 𝕜}
    (hf : IsTauModAt M N h f) : IsTauModAt M N h (r • f) := by
  obtain ⟨k, hk, C, hC, η, hη, hbd⟩ := hf
  refine ⟨k, hk, ‖r‖ * C, mul_nonneg (norm_nonneg r) hC, η, hη, fun ε hε ↦ ?_⟩
  refine (expWeightSeminorm_smul_le M h r (f ε)).trans <|
    (mul_le_mul_of_nonneg_left (hbd ε hε) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (norm_nonneg r), mul_assoc]

private lemma isTauNegAt_add {h : ℝ} {f g : Ioc (0 : ℝ) 1 → SmoothMap Ω 𝕜}
    (hf : IsTauNegAt M N h f) (hg : IsTauNegAt M N h g) : IsTauNegAt M N h (f + g) := by
  intro k hk
  obtain ⟨C₁, hC₁, η₁, hη₁, hbd₁⟩ := hf k hk
  obtain ⟨C₂, hC₂, η₂, hη₂, hbd₂⟩ := hg k hk
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, min η₁ η₂, min_mem_Ioc hη₁ hη₂, fun ε hε ↦ ?_⟩
  refine (expWeightSeminorm_add_le M h (f ε) (g ε)).trans <|
    (add_le_add (hbd₁ ε (hε.trans (min_le_left _ _)))
      (hbd₂ ε (hε.trans (min_le_right _ _)))).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hC₁ (Real.exp_pos _).le)
    (mul_nonneg hC₂ (Real.exp_pos _).le), ← add_mul]

private lemma isTauNegAt_mul_mod (hM : IsKomatsuSeq M) (hN : IsKomatsuSeq N) {h : ℝ} (hh : 0 < h)
    {u v : Ioc (0 : ℝ) 1 → SmoothMap Ω 𝕜} (hu : IsTauNegAt M N h u) (hv : IsTauModAt M N h v) :
    IsTauNegAt M N (h / 2) (u * v) := by
  obtain ⟨k₁, hk₁, C₁, hC₁, η₁, hη₁, hbd₁⟩ := hv
  intro k hk
  obtain ⟨k₂, hk₂, C₀, hC₀, hexp⟩ := hN.exp_komatsuStarAssoc_sub_le hk₁ hk
  obtain ⟨C₂, hC₂, η₂, hη₂, hbd₂⟩ := hu k₂ hk₂
  refine ⟨C₀ * (C₂ * C₁), mul_nonneg hC₀ (mul_nonneg hC₂ hC₁),
    min η₂ η₁, min_mem_Ioc hη₂ hη₁, fun ε hε ↦ ?_⟩
  refine (expWeightSeminorm_mul_le hM hh (u ε) (v ε)).trans <|
    (mul_le_mul' (hbd₂ ε (hε.trans (min_le_left _ _)))
      (hbd₁ ε (hε.trans (min_le_right _ _)))).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hC₂ (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (C₂ * Real.exp (-komatsuStarAssoc N (k₂ / ε))) *
        (C₁ * Real.exp (komatsuStarAssoc N (k₁ / ε)))
      = (C₂ * C₁) * Real.exp (komatsuStarAssoc N (k₁ / ε) - komatsuStarAssoc N (k₂ / ε)) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ (C₂ * C₁) * (C₀ * Real.exp (-komatsuStarAssoc N (k / ε))) :=
        mul_le_mul_of_nonneg_left (hexp ε.1 ε.2) (mul_nonneg hC₂ hC₁)
    _ = C₀ * (C₂ * C₁) * Real.exp (-komatsuStarAssoc N (k / ε)) := by ring

end TauNetsAux

section TemperedUltradistributions

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
  [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {M N : ℕ → ℝ}
  (hM : IsKomatsuSeq M) (hN : IsKomatsuSeq N)

/-- The `𝕜`-subalgebra $\mathcal{E}_{\tau_R}(\Omega)$ of Roumieu tempered moderate nets
`Set.Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM`. -/
def moderateTauRSubalgebra :
    NonUnitalSubalgebra 𝕜 (Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) where
  carrier := {f | ∃ h > (0 : ℝ), IsTauModAt M N h (fun ε ↦ (f ε).1)}
  zero_mem' := ⟨1, zero_lt_one, 1, zero_lt_one, 0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩,
    fun _ _ ↦ by change expWeightSeminorm M 1 0 ≤ _; simp⟩
  add_mem' {f g} hf hg := by
    obtain ⟨h₁, hh₁, hf₁⟩ := hf; obtain ⟨h₂, hh₂, hg₂⟩ := hg
    have hh : 0 < min h₁ h₂ := lt_min hh₁ hh₂
    exact ⟨min h₁ h₂, hh, isTauModAt_add hN (isTauModAt_mono_h hh (min_le_left _ _) hf₁)
      (isTauModAt_mono_h hh (min_le_right _ _) hg₂)⟩
  mul_mem' {f g} hf hg := by
    obtain ⟨h₁, hh₁, hf₁⟩ := hf; obtain ⟨h₂, hh₂, hg₂⟩ := hg
    have hh : 0 < min h₁ h₂ := lt_min hh₁ hh₂
    exact ⟨min h₁ h₂ / 2, half_pos hh, isTauModAt_mul hM hN hh
      (isTauModAt_mono_h hh (min_le_left _ _) hf₁) (isTauModAt_mono_h hh (min_le_right _ _) hg₂)⟩
  smul_mem' r {f} hf := let ⟨h, hh, hf'⟩ := hf; ⟨h, hh, isTauModAt_smul r hf'⟩

@[grind =]
lemma mem_moderateTauRSubalgebra_iff {f : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM} :
    f ∈ moderateTauRSubalgebra Ω 𝕜 hM hN ↔
      ∃ h > (0 : ℝ), ∃ k > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
          expWeightSeminorm M h (f ε).1 ≤
            ENNReal.ofReal (C * Real.exp (komatsuStarAssoc N (k / ε))) := Iff.rfl

/-- The Roumieu tempered moderate net algebra $\mathcal{E}_{\tau_R}(\Omega)$. -/
@[expose] def ModerateTauRNet : Type _ := moderateTauRSubalgebra Ω 𝕜 hM hN

private lemma mul_sub_mul_eq_add {R : Type*} [NonUnitalCommRing R] (w x y z : R) :
    w * y - x * z = (w - x) * y + (y - z) * x := by
  rw [sub_mul, sub_mul, mul_comm y x, mul_comm z x]; abel

/-- Non-unital commutative ring structure on `ModerateTauRNet Ω 𝕜 hM hN`. -/
instance instNonUnitalCommRingModerateTauRNet :
    NonUnitalCommRing (ModerateTauRNet Ω 𝕜 hM hN) :=
  (moderateTauRSubalgebra Ω 𝕜 hM hN).toNonUnitalCommRing
/-- `𝕜`-module structure on `ModerateTauRNet Ω 𝕜 hM hN`. -/
instance instModuleModerateTauRNet : Module 𝕜 (ModerateTauRNet Ω 𝕜 hM hN) :=
  (moderateTauRSubalgebra Ω 𝕜 hM hN).instModule
/-- Canonical `Inhabited` witness `0` on `ModerateTauRNet Ω 𝕜 hM hN`. -/
instance instInhabitedModerateTauRNet : Inhabited (ModerateTauRNet Ω 𝕜 hM hN) := ⟨0⟩
/-- Coercion from `ModerateTauRNet Ω 𝕜 hM hN` to `Ioc 0 1 → RoumieuExpSmooth Ω 𝕜 M hM`. -/
instance instCoeOutModerateTauRNet :
    CoeOut (ModerateTauRNet Ω 𝕜 hM hN) (Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) :=
  ⟨Subtype.val⟩

section
variable {Ω 𝕜 hM hN}
private lemma moderateTauR_val_add (a b : ModerateTauRNet Ω 𝕜 hM hN) (ε : Ioc (0 : ℝ) 1) :
    ((a + b).1 ε).1 = (a.1 ε).1 + (b.1 ε).1 := rfl
private lemma moderateTauR_val_mul (a b : ModerateTauRNet Ω 𝕜 hM hN) (ε : Ioc (0 : ℝ) 1) :
    ((a * b).1 ε).1 = (a.1 ε).1 * (b.1 ε).1 := rfl
end

private lemma negligibleTauR_mul_aux {w x y z : ModerateTauRNet Ω 𝕜 hM hN}
    {h₁ h₂ h₃ h₄ hm : ℝ} (hhm : 0 < hm)
    (hl₁ : hm ≤ h₁) (hl₂ : hm ≤ h₂) (hl₃ : hm ≤ h₃) (hl₄ : hm ≤ h₄)
    (hwx : IsTauNegAt M N h₁ (fun ε ↦ ((w - x).1 ε).1))
    (hyz : IsTauNegAt M N h₂ (fun ε ↦ ((y - z).1 ε).1))
    (hy : IsTauModAt M N h₃ (fun ε ↦ (y.1 ε).1))
    (hx : IsTauModAt M N h₄ (fun ε ↦ (x.1 ε).1)) :
    ∃ h > (0 : ℝ), IsTauNegAt M N h (fun ε ↦ ((w * y - x * z).1 ε).1) := by
  have h1 := isTauNegAt_mul_mod hM hN hhm
    (isTauNegAt_mono_h hhm hl₁ hwx) (isTauModAt_mono_h hhm hl₃ hy)
  have h2 := isTauNegAt_mul_mod hM hN hhm
    (isTauNegAt_mono_h hhm hl₂ hyz) (isTauModAt_mono_h hhm hl₄ hx)
  have h12 := isTauNegAt_add h1 h2
  refine ⟨hm / 2, half_pos hhm, fun k hk ↦ ?_⟩
  obtain ⟨C, hC, η, hη, hbd⟩ := h12 k hk
  refine ⟨C, hC, η, hη, fun ε hε ↦ ?_⟩
  have heq : ((w * y - x * z).1 ε).1 =
      ((w - x).1 ε).1 * (y.1 ε).1 + ((y - z).1 ε).1 * (x.1 ε).1 := by
    rw [mul_sub_mul_eq_add w x y z, moderateTauR_val_add, moderateTauR_val_mul,
      moderateTauR_val_mul]
  exact (le_of_eq (congrArg (expWeightSeminorm M (hm / 2)) heq)).trans (hbd ε hε)

private lemma negligibleTauR_mul {w x y z : ModerateTauRNet Ω 𝕜 hM hN}
    (hwx : ∃ h > (0 : ℝ), IsTauNegAt M N h (fun ε ↦ ((w - x).1 ε).1))
    (hyz : ∃ h > (0 : ℝ), IsTauNegAt M N h (fun ε ↦ ((y - z).1 ε).1)) :
    ∃ h > (0 : ℝ), IsTauNegAt M N h (fun ε ↦ ((w * y - x * z).1 ε).1) := by
  obtain ⟨h₁, hh₁, hwx'⟩ := hwx
  obtain ⟨h₂, hh₂, hyz'⟩ := hyz
  obtain ⟨h₃, hh₃, k₃, hk₃, C₃, hC₃, η₃, hη₃, hy⟩ :=
    (mem_moderateTauRSubalgebra_iff Ω 𝕜 hM hN).mp y.2
  obtain ⟨h₄, hh₄, k₄, hk₄, C₄, hC₄, η₄, hη₄, hx⟩ :=
    (mem_moderateTauRSubalgebra_iff Ω 𝕜 hM hN).mp x.2
  exact negligibleTauR_mul_aux Ω 𝕜 hM hN (lt_min (lt_min hh₁ hh₂) (lt_min hh₃ hh₄))
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    hwx' hyz' ⟨k₃, hk₃, C₃, hC₃, η₃, hη₃, hy⟩ ⟨k₄, hk₄, C₄, hC₄, η₄, hη₄, hx⟩

/-- The ring congruence of Roumieu tempered negligible nets on `ModerateTauRNet Ω 𝕜 hM hN`. -/
def negligibleTauRRingCon : RingCon (ModerateTauRNet Ω 𝕜 hM hN) where
  r a b := ∃ h > (0 : ℝ), IsTauNegAt M N h (fun ε ↦ ((a - b).1 ε).1)
  iseqv :=
    { refl := fun a ↦ ⟨1, zero_lt_one, fun _ _ ↦ ⟨0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩,
        fun _ _ ↦ by
          have h0 : a - a = 0 := sub_self a
          rw [h0]; change expWeightSeminorm M 1 0 ≤ _; simp⟩⟩
      symm := fun {a b} ⟨h, hh, hab⟩ ↦ ⟨h, hh, fun k hk ↦
        let ⟨C, hC, η, hη, hbd⟩ := hab k hk
        ⟨C, hC, η, hη, fun ε hε ↦ by
          have hneg : b - a = -(a - b) := (neg_sub a b).symm
          rw [hneg]
          change expWeightSeminorm M h (-((a - b).1 ε).1) ≤ _
          rw [expWeightSeminorm_neg]; exact hbd ε hε⟩⟩
      trans := fun {a b c} ⟨h₁, hh₁, hab⟩ ⟨h₂, hh₂, hbc⟩ ↦ by
        have hh : 0 < min h₁ h₂ := lt_min hh₁ hh₂
        have h12 := isTauNegAt_add (isTauNegAt_mono_h hh (min_le_left _ _) hab)
          (isTauNegAt_mono_h hh (min_le_right _ _) hbc)
        refine ⟨min h₁ h₂, hh, fun k hk ↦ ?_⟩
        obtain ⟨C, hC, η, hη, hbd⟩ := h12 k hk
        refine ⟨C, hC, η, hη, fun ε hε ↦ ?_⟩
        have heq : ((a - c).1 ε).1 = ((a - b).1 ε).1 + ((b - c).1 ε).1 := by
          rw [show a - c = (a - b) + (b - c) by abel, moderateTauR_val_add]
        exact (le_of_eq (congrArg (expWeightSeminorm M (min h₁ h₂)) heq)).trans (hbd ε hε) }
  add' := fun {w x y z} ⟨h₁, hh₁, hwx⟩ ⟨h₂, hh₂, hyz⟩ ↦ by
    have hh : 0 < min h₁ h₂ := lt_min hh₁ hh₂
    have h12 := isTauNegAt_add (isTauNegAt_mono_h hh (min_le_left _ _) hwx)
      (isTauNegAt_mono_h hh (min_le_right _ _) hyz)
    refine ⟨min h₁ h₂, hh, fun k hk ↦ ?_⟩
    obtain ⟨C, hC, η, hη, hbd⟩ := h12 k hk
    refine ⟨C, hC, η, hη, fun ε hε ↦ ?_⟩
    have heq : (((w + y) - (x + z)).1 ε).1 = ((w - x).1 ε).1 + ((y - z).1 ε).1 := by
      rw [show (w + y) - (x + z) = (w - x) + (y - z) by abel, moderateTauR_val_add]
    exact (le_of_eq (congrArg (expWeightSeminorm M (min h₁ h₂)) heq)).trans (hbd ε hε)
  mul' := fun hwx hyz ↦ negligibleTauR_mul Ω 𝕜 hM hN hwx hyz

@[grind =]
lemma negligibleTauRRingCon_iff {a b : ModerateTauRNet Ω 𝕜 hM hN} :
    negligibleTauRRingCon Ω 𝕜 hM hN a b ↔
      ∃ h > (0 : ℝ), ∀ k > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
          expWeightSeminorm M h ((a - b).1 ε).1 ≤
            ENNReal.ofReal (C * Real.exp (-komatsuStarAssoc N (k / ε))) := Iff.rfl

/-- The Roumieu tempered Colombeau generalized ultradistribution algebra
$\mathcal{G}_{\tau_R}(\Omega) = \mathcal{E}_{\tau_R}(\Omega) / \mathcal{N}_{\tau_R}(\Omega)$.
-/
@[expose] def GenFunTauR : Type _ := (negligibleTauRRingCon Ω 𝕜 hM hN).Quotient

/-- Non-unital commutative ring structure on `GenFunTauR Ω 𝕜 hM hN`. -/
instance instNonUnitalCommRingGenFunTauR : NonUnitalCommRing (GenFunTauR Ω 𝕜 hM hN) :=
  inferInstanceAs (NonUnitalCommRing (negligibleTauRRingCon Ω 𝕜 hM hN).Quotient)
/-- `𝕜`-scalar multiplication on `GenFunTauR Ω 𝕜 hM hN`. -/
instance instSMulGenFunTauR : SMul 𝕜 (GenFunTauR Ω 𝕜 hM hN) :=
  ⟨(negligibleTauRRingCon Ω 𝕜 hM hN).smulAux fun r a b hab ↦ by
    rw [negligibleTauRRingCon_iff] at hab ⊢
    obtain ⟨h, hh, hab'⟩ := hab
    refine ⟨h, hh, fun k hk ↦ ?_⟩
    obtain ⟨C, hC, η, hη, hbd⟩ := hab' k hk
    refine ⟨‖r‖ * C, mul_nonneg (norm_nonneg r) hC, η, hη, fun ε hε ↦ ?_⟩
    have hsm : r • a - r • b = r • (a - b) := (smul_sub r a b).symm
    rw [hsm]; change expWeightSeminorm M h (r • ((a - b).1 ε).1) ≤ _
    refine (expWeightSeminorm_smul_le M h r _).trans <|
      (mul_le_mul_of_nonneg_left (hbd ε hε) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg r), mul_assoc]⟩
/-- `𝕜`-module structure on `GenFunTauR Ω 𝕜 hM hN`. -/
instance instModuleGenFunTauR : Module 𝕜 (GenFunTauR Ω 𝕜 hM hN) where
  one_smul x := Quotient.inductionOn' x fun a ↦ congrArg RingCon.toQuotient (one_smul 𝕜 a)
  mul_smul r s x := Quotient.inductionOn' x fun a ↦ congrArg RingCon.toQuotient (mul_smul r s a)
  smul_zero r := congrArg RingCon.toQuotient (smul_zero r)
  smul_add r x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg RingCon.toQuotient (smul_add r a b)
  add_smul r s x := Quotient.inductionOn' x fun a ↦ congrArg RingCon.toQuotient (add_smul r s a)
  zero_smul x := Quotient.inductionOn' x fun a ↦ congrArg RingCon.toQuotient (zero_smul 𝕜 a)
/-- Canonical `Inhabited` witness `0` on `GenFunTauR Ω 𝕜 hM hN`. -/
instance instInhabitedGenFunTauR : Inhabited (GenFunTauR Ω 𝕜 hM hN) := ⟨0⟩

/-- The `𝕜`-subalgebra $\mathcal{E}_{\tau_B}(\Omega)$ of Beurling tempered moderate nets
`Set.Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM`. -/
def moderateTauBSubalgebra :
    NonUnitalSubalgebra 𝕜 (Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) where
  carrier := {f | ∀ h > (0 : ℝ), IsTauModAt M N h (fun ε ↦ (f ε).1)}
  zero_mem' h _ := ⟨1, zero_lt_one, 0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩,
    fun _ _ ↦ by change expWeightSeminorm M h 0 ≤ _; simp⟩
  add_mem' {f g} hf hg h hh := isTauModAt_add hN (hf h hh) (hg h hh)
  mul_mem' {f g} hf hg h hh := by
    have hh2 : 0 < 2 * h := by positivity
    rw [show h = (2 * h) / 2 by ring]
    exact isTauModAt_mul hM hN hh2 (hf (2 * h) hh2) (hg (2 * h) hh2)
  smul_mem' r {f} hf h hh := isTauModAt_smul r (hf h hh)

@[grind =]
lemma mem_moderateTauBSubalgebra_iff {f : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM} :
    f ∈ moderateTauBSubalgebra Ω 𝕜 hM hN ↔
      ∀ h > (0 : ℝ), ∃ k > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
          expWeightSeminorm M h (f ε).1 ≤
            ENNReal.ofReal (C * Real.exp (komatsuStarAssoc N (k / ε))) := Iff.rfl

/-- The Beurling tempered moderate net algebra $\mathcal{E}_{\tau_B}(\Omega)$. -/
@[expose] def ModerateTauBNet : Type _ := moderateTauBSubalgebra Ω 𝕜 hM hN

/-- Non-unital commutative ring structure on `ModerateTauBNet Ω 𝕜 hM hN`. -/
instance instNonUnitalCommRingModerateTauBNet :
    NonUnitalCommRing (ModerateTauBNet Ω 𝕜 hM hN) :=
  (moderateTauBSubalgebra Ω 𝕜 hM hN).toNonUnitalCommRing
/-- `𝕜`-module structure on `ModerateTauBNet Ω 𝕜 hM hN`. -/
instance instModuleModerateTauBNet : Module 𝕜 (ModerateTauBNet Ω 𝕜 hM hN) :=
  (moderateTauBSubalgebra Ω 𝕜 hM hN).instModule
/-- Canonical `Inhabited` witness `0` on `ModerateTauBNet Ω 𝕜 hM hN`. -/
instance instInhabitedModerateTauBNet : Inhabited (ModerateTauBNet Ω 𝕜 hM hN) := ⟨0⟩
/-- Coercion from `ModerateTauBNet Ω 𝕜 hM hN` to `Ioc 0 1 → BeurlingExpSmooth Ω 𝕜 M hM`. -/
instance instCoeOutModerateTauBNet :
    CoeOut (ModerateTauBNet Ω 𝕜 hM hN) (Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) :=
  ⟨Subtype.val⟩

section
variable {Ω 𝕜 hM hN}
private lemma moderateTauB_val_add (a b : ModerateTauBNet Ω 𝕜 hM hN) (ε : Ioc (0 : ℝ) 1) :
    ((a + b).1 ε).1 = (a.1 ε).1 + (b.1 ε).1 := rfl
private lemma moderateTauB_val_mul (a b : ModerateTauBNet Ω 𝕜 hM hN) (ε : Ioc (0 : ℝ) 1) :
    ((a * b).1 ε).1 = (a.1 ε).1 * (b.1 ε).1 := rfl
end

/-- The ring congruence of Beurling tempered negligible nets on `ModerateTauBNet Ω 𝕜 hM hN`. -/
def negligibleTauBRingCon : RingCon (ModerateTauBNet Ω 𝕜 hM hN) where
  r a b := ∀ h > (0 : ℝ), IsTauNegAt M N h (fun ε ↦ ((a - b).1 ε).1)
  iseqv :=
    { refl := fun a h _ _ _ ↦ ⟨0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩, fun _ _ ↦ by
        have h0 : a - a = 0 := sub_self a
        rw [h0]; change expWeightSeminorm M h 0 ≤ _; simp⟩
      symm := fun {a b} hab h hh k hk ↦
        let ⟨C, hC, η, hη, hbd⟩ := hab h hh k hk
        ⟨C, hC, η, hη, fun ε hε ↦ by
          have hneg : b - a = -(a - b) := (neg_sub a b).symm
          rw [hneg]
          change expWeightSeminorm M h (-((a - b).1 ε).1) ≤ _
          rw [expWeightSeminorm_neg]; exact hbd ε hε⟩
      trans := fun {a b c} hab hbc h hh k hk ↦ by
        obtain ⟨C, hC, η, hη, hbd⟩ := isTauNegAt_add (hab h hh) (hbc h hh) k hk
        refine ⟨C, hC, η, hη, fun ε hε ↦ ?_⟩
        have heq : ((a - c).1 ε).1 = ((a - b).1 ε).1 + ((b - c).1 ε).1 := by
          rw [show a - c = (a - b) + (b - c) by abel, moderateTauB_val_add]
        exact (le_of_eq (congrArg (expWeightSeminorm M h) heq)).trans (hbd ε hε) }
  add' := fun {w x y z} hwx hyz h hh k hk ↦ by
    obtain ⟨C, hC, η, hη, hbd⟩ := isTauNegAt_add (hwx h hh) (hyz h hh) k hk
    refine ⟨C, hC, η, hη, fun ε hε ↦ ?_⟩
    have heq : (((w + y) - (x + z)).1 ε).1 = ((w - x).1 ε).1 + ((y - z).1 ε).1 := by
      rw [show (w + y) - (x + z) = (w - x) + (y - z) by abel, moderateTauB_val_add]
    exact (le_of_eq (congrArg (expWeightSeminorm M h) heq)).trans (hbd ε hε)
  mul' := fun {w x y z} hwx hyz h hh k hk ↦ by
    have hh2 : 0 < 2 * h := by positivity
    have h12 := isTauNegAt_add
      (isTauNegAt_mul_mod hM hN hh2 (hwx (2 * h) hh2) (y.2 (2 * h) hh2))
      (isTauNegAt_mul_mod hM hN hh2 (hyz (2 * h) hh2) (x.2 (2 * h) hh2))
    rw [show h = (2 * h) / 2 by ring]
    obtain ⟨C, hC, η, hη, hbd⟩ := h12 k hk
    refine ⟨C, hC, η, hη, fun ε hε ↦ ?_⟩
    have heq : ((w * y - x * z).1 ε).1 =
        ((w - x).1 ε).1 * (y.1 ε).1 + ((y - z).1 ε).1 * (x.1 ε).1 := by
      rw [mul_sub_mul_eq_add w x y z, moderateTauB_val_add, moderateTauB_val_mul,
        moderateTauB_val_mul]
    exact (le_of_eq (congrArg (expWeightSeminorm M (2 * h / 2)) heq)).trans (hbd ε hε)

@[grind =]
lemma negligibleTauBRingCon_iff {a b : ModerateTauBNet Ω 𝕜 hM hN} :
    negligibleTauBRingCon Ω 𝕜 hM hN a b ↔
      ∀ h > (0 : ℝ), ∀ k > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
          expWeightSeminorm M h ((a - b).1 ε).1 ≤
            ENNReal.ofReal (C * Real.exp (-komatsuStarAssoc N (k / ε))) := Iff.rfl

/-- The Beurling tempered Colombeau generalized ultradistribution algebra
$\mathcal{G}_{\tau_B}(\Omega) = \mathcal{E}_{\tau_B}(\Omega) / \mathcal{N}_{\tau_B}(\Omega)$.
-/
@[expose] def GenFunTauB : Type _ := (negligibleTauBRingCon Ω 𝕜 hM hN).Quotient

/-- Non-unital commutative ring structure on `GenFunTauB Ω 𝕜 hM hN`. -/
instance instNonUnitalCommRingGenFunTauB : NonUnitalCommRing (GenFunTauB Ω 𝕜 hM hN) :=
  inferInstanceAs (NonUnitalCommRing (negligibleTauBRingCon Ω 𝕜 hM hN).Quotient)
/-- `𝕜`-scalar multiplication on `GenFunTauB Ω 𝕜 hM hN`. -/
instance instSMulGenFunTauB : SMul 𝕜 (GenFunTauB Ω 𝕜 hM hN) :=
  ⟨(negligibleTauBRingCon Ω 𝕜 hM hN).smulAux fun r a b hab ↦ by
    rw [negligibleTauBRingCon_iff] at hab ⊢
    intro h hh k hk
    obtain ⟨C, hC, η, hη, hbd⟩ := hab h hh k hk
    refine ⟨‖r‖ * C, mul_nonneg (norm_nonneg r) hC, η, hη, fun ε hε ↦ ?_⟩
    have hsm : r • a - r • b = r • (a - b) := (smul_sub r a b).symm
    rw [hsm]; change expWeightSeminorm M h (r • ((a - b).1 ε).1) ≤ _
    refine (expWeightSeminorm_smul_le M h r _).trans <|
      (mul_le_mul_of_nonneg_left (hbd ε hε) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg r), mul_assoc]⟩
/-- `𝕜`-module structure on `GenFunTauB Ω 𝕜 hM hN`. -/
instance instModuleGenFunTauB : Module 𝕜 (GenFunTauB Ω 𝕜 hM hN) where
  one_smul x := Quotient.inductionOn' x fun a ↦ congrArg RingCon.toQuotient (one_smul 𝕜 a)
  mul_smul r s x := Quotient.inductionOn' x fun a ↦ congrArg RingCon.toQuotient (mul_smul r s a)
  smul_zero r := congrArg RingCon.toQuotient (smul_zero r)
  smul_add r x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg RingCon.toQuotient (smul_add r a b)
  add_smul r s x := Quotient.inductionOn' x fun a ↦ congrArg RingCon.toQuotient (add_smul r s a)
  zero_smul x := Quotient.inductionOn' x fun a ↦ congrArg RingCon.toQuotient (zero_smul 𝕜 a)
/-- Canonical `Inhabited` witness `0` on `GenFunTauB Ω 𝕜 hM hN`. -/
instance instInhabitedGenFunTauB : Inhabited (GenFunTauB Ω 𝕜 hM hN) := ⟨0⟩

section TauAlgebraAPI

variable {Ω 𝕜 hM hN}

/-- Construct an element of `ModerateTauRNet Ω 𝕜 hM hN` from a net in
`moderateTauRSubalgebra Ω 𝕜 hM hN`. -/
@[expose] def ModerateTauRNet.mk (f : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM)
    (hf : f ∈ moderateTauRSubalgebra Ω 𝕜 hM hN) : ModerateTauRNet Ω 𝕜 hM hN := ⟨f, hf⟩
@[simp] lemma ModerateTauRNet.coe_mk (f : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM)
    (hf : f ∈ moderateTauRSubalgebra Ω 𝕜 hM hN) :
    ((ModerateTauRNet.mk f hf : ModerateTauRNet Ω 𝕜 hM hN) :
      Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) = f := rfl
@[ext] lemma ModerateTauRNet.ext {a b : ModerateTauRNet Ω 𝕜 hM hN}
    (h : (a : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) = b) : a = b := Subtype.ext h
@[simp, norm_cast] lemma ModerateTauRNet.coe_zero :
    ((0 : ModerateTauRNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) = 0 := rfl
@[simp, norm_cast] lemma ModerateTauRNet.coe_add (a b : ModerateTauRNet Ω 𝕜 hM hN) :
    ((a + b : ModerateTauRNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) =
      (a : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) + b := rfl
@[simp, norm_cast] lemma ModerateTauRNet.coe_neg (a : ModerateTauRNet Ω 𝕜 hM hN) :
    ((-a : ModerateTauRNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) =
      -(a : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) := rfl
@[simp, norm_cast] lemma ModerateTauRNet.coe_sub (a b : ModerateTauRNet Ω 𝕜 hM hN) :
    ((a - b : ModerateTauRNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) =
      (a : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) - b := rfl
@[simp, norm_cast] lemma ModerateTauRNet.coe_mul (a b : ModerateTauRNet Ω 𝕜 hM hN) :
    ((a * b : ModerateTauRNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) =
      (a : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) * b := rfl
@[simp, norm_cast] lemma ModerateTauRNet.coe_smul (r : 𝕜) (a : ModerateTauRNet Ω 𝕜 hM hN) :
    ((r • a : ModerateTauRNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) =
      r • (a : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) := rfl

/-- Quotient projection $\mathcal{E}_{\tau_R}(\Omega) \to \mathcal{G}_{\tau_R}(\Omega)$. -/
@[expose] def GenFunTauR.mk (f : ModerateTauRNet Ω 𝕜 hM hN) : GenFunTauR Ω 𝕜 hM hN :=
  RingCon.toQuotient f
lemma GenFunTauR.mk_def (f : ModerateTauRNet Ω 𝕜 hM hN) :
    GenFunTauR.mk f = RingCon.toQuotient f := rfl
@[simp] lemma GenFunTauR.mk_zero : GenFunTauR.mk (0 : ModerateTauRNet Ω 𝕜 hM hN) = 0 := rfl
@[simp] lemma GenFunTauR.mk_add (a b : ModerateTauRNet Ω 𝕜 hM hN) :
    GenFunTauR.mk (a + b) = GenFunTauR.mk a + GenFunTauR.mk b := rfl
@[simp] lemma GenFunTauR.mk_mul (a b : ModerateTauRNet Ω 𝕜 hM hN) :
    GenFunTauR.mk (a * b) = GenFunTauR.mk a * GenFunTauR.mk b := rfl
@[simp] lemma GenFunTauR.mk_neg (a : ModerateTauRNet Ω 𝕜 hM hN) :
    GenFunTauR.mk (-a) = -GenFunTauR.mk a := rfl
@[simp] lemma GenFunTauR.mk_sub (a b : ModerateTauRNet Ω 𝕜 hM hN) :
    GenFunTauR.mk (a - b) = GenFunTauR.mk a - GenFunTauR.mk b := rfl
@[simp] lemma GenFunTauR.mk_smul (r : 𝕜) (a : ModerateTauRNet Ω 𝕜 hM hN) :
    GenFunTauR.mk (r • a) = r • GenFunTauR.mk a := rfl
@[simp, grind =] lemma GenFunTauR.mk_eq_zero_iff (a : ModerateTauRNet Ω 𝕜 hM hN) :
    GenFunTauR.mk a = 0 ↔ negligibleTauRRingCon Ω 𝕜 hM hN a 0 :=
  RingCon.eq (negligibleTauRRingCon Ω 𝕜 hM hN)
lemma GenFunTauR.mk_eq_iff (a b : ModerateTauRNet Ω 𝕜 hM hN) :
    GenFunTauR.mk a = GenFunTauR.mk b ↔ negligibleTauRRingCon Ω 𝕜 hM hN a b :=
  RingCon.eq (negligibleTauRRingCon Ω 𝕜 hM hN)
lemma GenFunTauR.mk_surjective :
    Function.Surjective (GenFunTauR.mk (Ω := Ω) (𝕜 := 𝕜) (hM := hM) (hN := hN)) :=
  Quotient.mk''_surjective
@[elab_as_elim]
protected lemma GenFunTauR.induction_on {motive : GenFunTauR Ω 𝕜 hM hN → Prop}
    (x : GenFunTauR Ω 𝕜 hM hN) (h : ∀ f : ModerateTauRNet Ω 𝕜 hM hN, motive (GenFunTauR.mk f)) :
    motive x := Quotient.inductionOn' x h

/-- Construct an element of `ModerateTauBNet Ω 𝕜 hM hN` from a net in
`moderateTauBSubalgebra Ω 𝕜 hM hN`. -/
@[expose] def ModerateTauBNet.mk (f : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM)
    (hf : f ∈ moderateTauBSubalgebra Ω 𝕜 hM hN) : ModerateTauBNet Ω 𝕜 hM hN := ⟨f, hf⟩
@[simp] lemma ModerateTauBNet.coe_mk (f : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM)
    (hf : f ∈ moderateTauBSubalgebra Ω 𝕜 hM hN) :
    ((ModerateTauBNet.mk f hf : ModerateTauBNet Ω 𝕜 hM hN) :
      Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) = f := rfl
@[ext] lemma ModerateTauBNet.ext {a b : ModerateTauBNet Ω 𝕜 hM hN}
    (h : (a : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) = b) : a = b := Subtype.ext h
@[simp, norm_cast] lemma ModerateTauBNet.coe_zero :
    ((0 : ModerateTauBNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) = 0 := rfl
@[simp, norm_cast] lemma ModerateTauBNet.coe_add (a b : ModerateTauBNet Ω 𝕜 hM hN) :
    ((a + b : ModerateTauBNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) =
      (a : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) + b := rfl
@[simp, norm_cast] lemma ModerateTauBNet.coe_neg (a : ModerateTauBNet Ω 𝕜 hM hN) :
    ((-a : ModerateTauBNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) =
      -(a : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) := rfl
@[simp, norm_cast] lemma ModerateTauBNet.coe_sub (a b : ModerateTauBNet Ω 𝕜 hM hN) :
    ((a - b : ModerateTauBNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) =
      (a : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) - b := rfl
@[simp, norm_cast] lemma ModerateTauBNet.coe_mul (a b : ModerateTauBNet Ω 𝕜 hM hN) :
    ((a * b : ModerateTauBNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) =
      (a : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) * b := rfl
@[simp, norm_cast] lemma ModerateTauBNet.coe_smul (r : 𝕜) (a : ModerateTauBNet Ω 𝕜 hM hN) :
    ((r • a : ModerateTauBNet Ω 𝕜 hM hN) : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) =
      r • (a : Ioc (0 : ℝ) 1 → BeurlingExpSmooth Ω 𝕜 M hM) := rfl

/-- Quotient projection $\mathcal{E}_{\tau_B}(\Omega) \to \mathcal{G}_{\tau_B}(\Omega)$. -/
@[expose] def GenFunTauB.mk (f : ModerateTauBNet Ω 𝕜 hM hN) : GenFunTauB Ω 𝕜 hM hN :=
  RingCon.toQuotient f
lemma GenFunTauB.mk_def (f : ModerateTauBNet Ω 𝕜 hM hN) :
    GenFunTauB.mk f = RingCon.toQuotient f := rfl
@[simp] lemma GenFunTauB.mk_zero : GenFunTauB.mk (0 : ModerateTauBNet Ω 𝕜 hM hN) = 0 := rfl
@[simp] lemma GenFunTauB.mk_add (a b : ModerateTauBNet Ω 𝕜 hM hN) :
    GenFunTauB.mk (a + b) = GenFunTauB.mk a + GenFunTauB.mk b := rfl
@[simp] lemma GenFunTauB.mk_mul (a b : ModerateTauBNet Ω 𝕜 hM hN) :
    GenFunTauB.mk (a * b) = GenFunTauB.mk a * GenFunTauB.mk b := rfl
@[simp] lemma GenFunTauB.mk_neg (a : ModerateTauBNet Ω 𝕜 hM hN) :
    GenFunTauB.mk (-a) = -GenFunTauB.mk a := rfl
@[simp] lemma GenFunTauB.mk_sub (a b : ModerateTauBNet Ω 𝕜 hM hN) :
    GenFunTauB.mk (a - b) = GenFunTauB.mk a - GenFunTauB.mk b := rfl
@[simp] lemma GenFunTauB.mk_smul (r : 𝕜) (a : ModerateTauBNet Ω 𝕜 hM hN) :
    GenFunTauB.mk (r • a) = r • GenFunTauB.mk a := rfl
@[simp, grind =] lemma GenFunTauB.mk_eq_zero_iff (a : ModerateTauBNet Ω 𝕜 hM hN) :
    GenFunTauB.mk a = 0 ↔ negligibleTauBRingCon Ω 𝕜 hM hN a 0 :=
  RingCon.eq (negligibleTauBRingCon Ω 𝕜 hM hN)
lemma GenFunTauB.mk_eq_iff (a b : ModerateTauBNet Ω 𝕜 hM hN) :
    GenFunTauB.mk a = GenFunTauB.mk b ↔ negligibleTauBRingCon Ω 𝕜 hM hN a b :=
  RingCon.eq (negligibleTauBRingCon Ω 𝕜 hM hN)
lemma GenFunTauB.mk_surjective :
    Function.Surjective (GenFunTauB.mk (Ω := Ω) (𝕜 := 𝕜) (hM := hM) (hN := hN)) :=
  Quotient.mk''_surjective
@[elab_as_elim]
protected lemma GenFunTauB.induction_on {motive : GenFunTauB Ω 𝕜 hM hN → Prop}
    (x : GenFunTauB Ω 𝕜 hM hN) (h : ∀ f : ModerateTauBNet Ω 𝕜 hM hN, motive (GenFunTauB.mk f)) :
    motive x := Quotient.inductionOn' x h

end TauAlgebraAPI

/-- Canonical `𝕜`-algebra inclusion
`ModerateTauBNet Ω 𝕜 hM hN →ₙₐ[𝕜] ModerateTauRNet Ω 𝕜 hM hN`. -/
@[expose] def moderateTauBToR : ModerateTauBNet Ω 𝕜 hM hN →ₙₐ[𝕜] ModerateTauRNet Ω 𝕜 hM hN where
  toFun f := ModerateTauRNet.mk (fun ε ↦ beurlingToRoumieu Ω 𝕜 M hM (f.1 ε))
    ((mem_moderateTauRSubalgebra_iff Ω 𝕜 hM hN).mpr
      ⟨1, zero_lt_one, (mem_moderateTauBSubalgebra_iff Ω 𝕜 hM hN).mp f.2 1 zero_lt_one⟩)
  map_zero' := by ext ε x; rfl
  map_add' f g := by ext ε x; rfl
  map_mul' f g := by ext ε x; rfl
  map_smul' r f := by ext ε x; rfl

@[simp] lemma moderateTauBToR_apply (f : ModerateTauBNet Ω 𝕜 hM hN) (ε : Ioc (0 : ℝ) 1) :
    ((moderateTauBToR Ω 𝕜 hM hN f : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) ε :
      SmoothMap Ω 𝕜) = ((f.1 ε : BeurlingExpSmooth Ω 𝕜 M hM) : SmoothMap Ω 𝕜) := rfl

/-- The inclusion `moderateTauBToR` is injective. -/
theorem moderateTauBToR_injective : Function.Injective (moderateTauBToR Ω 𝕜 hM hN) := by
  intro f g hfg; ext ε x
  exact congrArg
    (fun u : ModerateTauRNet Ω 𝕜 hM hN ↦
      ((u : Ioc (0 : ℝ) 1 → RoumieuExpSmooth Ω 𝕜 M hM) ε : SmoothMap Ω 𝕜) x) hfg

/-- Beurling negligibility is stronger than Roumieu negligibility under `moderateTauBToR`. -/
theorem negligibleTauB_le_negligibleTauR :
    negligibleTauBRingCon Ω 𝕜 hM hN ≤
      (negligibleTauRRingCon Ω 𝕜 hM hN).comap (moderateTauBToR Ω 𝕜 hM hN) := by
  intro a b hab
  rw [RingCon.comap_rel, negligibleTauRRingCon_iff]
  rw [negligibleTauBRingCon_iff] at hab
  refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
  obtain ⟨C, hC, η, hη, hbd⟩ := hab 1 zero_lt_one k hk
  exact ⟨C, hC, η, hη, fun ε hε ↦ by simpa using hbd ε hε⟩

/-- Canonical non-unital `𝕜`-algebra morphism
`GenFunTauB Ω 𝕜 hM hN →ₙₐ[𝕜] GenFunTauR Ω 𝕜 hM hN` induced by `moderateTauBToR`. -/
@[expose] def genFunTauBToR : GenFunTauB Ω 𝕜 hM hN →ₙₐ[𝕜] GenFunTauR Ω 𝕜 hM hN where
  toFun := Quotient.lift
    (fun f : ModerateTauBNet Ω 𝕜 hM hN ↦ GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN f))
    (fun _ _ h ↦ (GenFunTauR.mk_eq_iff _ _).mpr (negligibleTauB_le_negligibleTauR Ω 𝕜 hM hN h))
  map_zero' := by
    change GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN 0) = 0
    rw [map_zero, GenFunTauR.mk_zero]
  map_add' := Quotient.ind₂ fun a b ↦ by
    change GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN (a + b)) =
      GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN a) + GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN b)
    rw [map_add, GenFunTauR.mk_add]
  map_mul' := Quotient.ind₂ fun a b ↦ by
    change GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN (a * b)) =
      GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN a) * GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN b)
    rw [map_mul, GenFunTauR.mk_mul]
  map_smul' r := Quotient.ind fun a ↦ by
    change GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN (r • a)) =
      r • GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN a)
    rw [map_smul, GenFunTauR.mk_smul]

@[simp] lemma genFunTauBToR_mk (f : ModerateTauBNet Ω 𝕜 hM hN) :
    genFunTauBToR Ω 𝕜 hM hN (GenFunTauB.mk f) = GenFunTauR.mk (moderateTauBToR Ω 𝕜 hM hN f) := rfl

end TemperedUltradistributions

/-! ### Section 4: Concrete Gaussian Non-Vacuity Witnesses -/

section GaussianWitness

/-- The multivariate Gaussian `x ↦ Complex.exp (-c * (‖x‖ : ℂ) ^ 2)` is `C^∞` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_gaussian (d : ℕ) (c : ℂ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-c * (‖x‖ : ℂ) ^ 2)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-c * (‖x‖ : ℂ) ^ 2)) =
      fun x ↦ Complex.exp (-c * ∑ i : Fin d, (Complex.ofRealCLM (x i)) ^ 2) := by
    ext x
    have hsq : ((‖x‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin d, ((x i : ℂ) ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq]; push_cast; rfl
    rw [← Complex.ofReal_pow, hsq]; rfl
  rw [heq]
  refine (ContDiff.const_smul (𝕜 := ℝ) (-c) <| ContDiff.sum fun i _ ↦ ?_).cexp
  exact (Complex.ofRealCLM.contDiff.comp <|
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff).pow 2

private lemma multiIndex_factorial_le_degree_factorial {d : ℕ} (α : MultiIndex d) :
    α.factorial ≤ α.degree.factorial := by
  have hgen : ∀ s : Finset (Fin d), ∏ i ∈ s, (α i).factorial ≤ (∑ i ∈ s, α i).factorial := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.prod_insert his, Finset.sum_insert his]
      have h1 := Nat.mul_le_mul_left (α i).factorial ih
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (α i) (∑ j ∈ s, α j))
      rw [Nat.add_sub_cancel_left] at hch
      have h2 : (α i).factorial * (∑ j ∈ s, α j).factorial ≤
          (α i + ∑ j ∈ s, α j).factorial := by
        calc (α i).factorial * (∑ j ∈ s, α j).factorial
            ≤ (α i + ∑ j ∈ s, α j).choose (α i) *
                ((α i).factorial * (∑ j ∈ s, α j).factorial) :=
              Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_right _ _))
          _ = (α i + ∑ j ∈ s, α j).factorial := by rw [← mul_assoc, hch]
      exact h1.trans h2
  simpa [MultiIndex.factorial_def, MultiIndex.degree_def] using hgen Finset.univ

private lemma gaussian_complex_strip_bound {a b y u v : ℝ} (ha : 0 < a)
    (hu : |u - y| ≤ 2) (hv : |v| ≤ 2) :
    -a * (u ^ 2 - v ^ 2) + 2 * b * u * v ≤ -(a / 4) * y ^ 2 + (6 * a + 8 * b ^ 2 / a) := by
  have hyoung : 2 * b * u * v ≤ (a / 2) * u ^ 2 + (2 * b ^ 2 / a) * v ^ 2 := by
    have hsq : 0 ≤ (a * u - 2 * b * v) ^ 2 := sq_nonneg _
    have hmul : 2 * a * (2 * b * u * v) ≤ 2 * a * ((a / 2) * u ^ 2 + (2 * b ^ 2 / a) * v ^ 2) := by
      have hid : 2 * a * ((a / 2) * u ^ 2 + (2 * b ^ 2 / a) * v ^ 2) =
          a ^ 2 * u ^ 2 + 4 * b ^ 2 * v ^ 2 := by field_simp [ha.ne']; ring
      linarith [show (a * u - 2 * b * v) ^ 2 =
        a ^ 2 * u ^ 2 + 4 * b ^ 2 * v ^ 2 - 4 * a * b * u * v by ring]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hy_u : y ^ 2 ≤ 2 * u ^ 2 + 2 * (u - y) ^ 2 := by nlinarith [sq_nonneg (y - 2 * u)]
  have huy_sq : (u - y) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hu]
  have hv_sq : v ^ 2 ≤ 4 := by nlinarith [abs_le.mp hv]
  have h1 : -(a / 2) * u ^ 2 ≤ -(a / 4) * y ^ 2 + 2 * a := by nlinarith
  have h2 : (a + 2 * b ^ 2 / a) * v ^ 2 ≤ 4 * a + 8 * b ^ 2 / a := by
    calc (a + 2 * b ^ 2 / a) * v ^ 2 ≤ (a + 2 * b ^ 2 / a) * 4 :=
          mul_le_mul_of_nonneg_left hv_sq (by positivity)
      _ = 4 * a + 8 * b ^ 2 / a := by ring
  linarith

private lemma abs_pow_mul_exp_neg_sq_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (n : ℕ) :
    |t| ^ n * Real.exp (-δ * t ^ 2) ≤
      Real.sqrt (n.factorial : ℝ) * ((Real.sqrt (2 * δ))⁻¹) ^ n := by
  have hexp := Real.pow_div_factorial_le_exp (2 * δ * t ^ 2) (by positivity) n
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2δ_pos : (0 : ℝ) < (2 * δ) ^ n := pow_pos (by positivity) n
  have hpow2 : (2 * δ) ^ n * (t ^ 2) ^ n ≤ (n.factorial : ℝ) * Real.exp (2 * δ * t ^ 2) := by
    rw [← mul_pow]; exact (div_le_iff₀ hfac_pos).mp hexp |>.trans_eq (by ring)
  have hsq : (|t| ^ n * Real.exp (-δ * t ^ 2)) ^ 2 ≤
      (Real.sqrt (n.factorial : ℝ) * ((Real.sqrt (2 * δ))⁻¹) ^ n) ^ 2 := by
    have hexp2 : (Real.exp (-δ * t ^ 2)) ^ 2 = (Real.exp (2 * δ * t ^ 2))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    have hlhs : (|t| ^ n * Real.exp (-δ * t ^ 2)) ^ 2 =
        (t ^ 2) ^ n * (Real.exp (2 * δ * t ^ 2))⁻¹ := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, sq_abs, hexp2]
    have hrhs : (Real.sqrt (n.factorial : ℝ) * ((Real.sqrt (2 * δ))⁻¹) ^ n) ^ 2 =
        (n.factorial : ℝ) * ((2 * δ) ^ n)⁻¹ := by
      rw [mul_pow, Real.sq_sqrt hfac_pos.le, ← pow_mul, mul_comm n 2, pow_mul,
        inv_pow, Real.sq_sqrt (by positivity), inv_pow]
    rw [hlhs, hrhs, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc (t ^ 2) ^ n = ((2 * δ) ^ n * (t ^ 2) ^ n) * ((2 * δ) ^ n)⁻¹ := by
          rw [mul_comm ((2 * δ) ^ n), mul_assoc, mul_inv_cancel₀ h2δ_pos.ne', mul_one]
      _ ≤ ((n.factorial : ℝ) * Real.exp (2 * δ * t ^ 2)) * ((2 * δ) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow2 (inv_nonneg.mpr h2δ_pos.le)
      _ = (n.factorial : ℝ) * ((2 * δ) ^ n)⁻¹ * Real.exp (2 * δ * t ^ 2) := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private lemma bddAbove_of_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ A ≥ (0 : ℝ), ∀ n : ℕ, u n ≤ A := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  let S : Finset ℝ := (Finset.range (N + 1)).image u
  refine ⟨max (S.sup' ⟨u 0, Finset.mem_image_of_mem _ (by simp)⟩ id) 1,
    le_trans zero_le_one (le_max_right _ _), fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact le_max_of_le_left
      (Finset.le_sup' id (Finset.mem_image_of_mem u (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))))
  · have hd := hN n (by omega); rw [Real.dist_eq, sub_zero] at hd
    exact le_max_of_le_right ((le_abs_self (u n)).trans hd.le)

private lemma gaussian_deriv_bound (d : ℕ) {c : ℂ} (hc : 0 < c.re) (y : Fin d → ℝ)
    (α : MultiIndex d) :
    ‖euclidPartialDeriv α
        (SmoothMap.ofContDiff
          (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-c * (‖x‖ : ℂ) ^ 2))
          (contDiff_gaussian d c) :
          SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ).extend
        (WithLp.toLp 2 y)‖ ≤
      Real.exp ((d : ℝ) * (6 * c.re + 8 * c.im ^ 2 / c.re)) *
        (α.degree.factorial : ℝ) * Real.exp (-(c.re / 4) * ∑ i : Fin d, (y i) ^ 2) := by
  let g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ :=
    SmoothMap.ofContDiff (fun x ↦ Complex.exp (-c * (‖x‖ : ℂ) ^ 2)) (contDiff_gaussian d c)
  have hg_extend : g.extend = fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-c * (‖x‖ : ℂ) ^ 2) :=
    funext fun z ↦ SmoothMap.extend_apply_of_mem g (Set.mem_univ z)
  let K : ℝ := 6 * c.re + 8 * c.im ^ 2 / c.re
  let C₁ : ℝ := Real.exp ((d : ℝ) * K)
  let δ : ℝ := c.re / 4
  rw [euclidPartialDeriv_eq_partialDerivVec]
  let F : (Fin d → ℂ) → ℂ := fun z ↦ Complex.exp (-c * ∑ i : Fin d, z i ^ 2)
  have hF_diff : Differentiable ℂ F :=
    Differentiable.cexp <| Differentiable.const_mul
      (Differentiable.fun_sum fun i _ ↦ (differentiable_apply i).pow 2) (-c)
  let M_bd : ℝ := C₁ * Real.exp (-δ * ∑ i : Fin d, (y i) ^ 2)
  have hF_bd : ∀ z ∈ ball (ofRealPi y) 2, ‖F z‖ ≤ M_bd := fun z hz ↦ by
    rw [Complex.norm_exp]
    have hre : (-c * ∑ i : Fin d, z i ^ 2).re =
        ∑ i : Fin d, (-c.re * ((z i).re ^ 2 - (z i).im ^ 2) +
          2 * c.im * (z i).re * (z i).im) := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Complex.mul_re, sq]; ring
    rw [hre]
    have hsum_le : ∑ i : Fin d, (-c.re * ((z i).re ^ 2 - (z i).im ^ 2) +
          2 * c.im * (z i).re * (z i).im) ≤ ∑ i : Fin d, (-δ * (y i) ^ 2 + K) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdi : ‖z i - (y i : ℂ)‖ < 2 := by
        have hpi : ‖z i - ofRealPi y i‖ ≤ ‖z - ofRealPi y‖ := norm_le_pi_norm (z - ofRealPi y) i
        rw [ofRealPi_apply] at hpi
        exact hpi.trans_lt (by simpa [dist_eq_norm] using mem_ball.mp hz)
      exact gaussian_complex_strip_bound hc
        (by simpa using (Complex.abs_re_le_norm (z i - (y i : ℂ))).trans hdi.le)
        (by simpa using (Complex.abs_im_le_norm (z i - (y i : ℂ))).trans hdi.le)
    calc Real.exp (∑ i : Fin d, _) ≤ Real.exp (∑ i : Fin d, (-δ * (y i) ^ 2 + K)) :=
          Real.exp_le_exp.mpr hsum_le
      _ = M_bd := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Real.exp_add, ← Finset.mul_sum, mul_comm (Real.exp (-δ * _))]
  have hFf : ∀ᶠ w in 𝓝 y, F (ofRealPi w) = cplxEmbed ℂ ((g.extend ∘ WithLp.toLp 2) w) := by
    refine Filter.Eventually.of_forall fun w ↦ ?_
    change Complex.exp (-c * ∑ i : Fin d, (w i : ℂ) ^ 2) = cplxEmbed ℂ (g.extend (WithLp.toLp 2 w))
    rw [hg_extend]; dsimp only
    have hsq : (‖WithLp.toLp 2 w‖ : ℂ) ^ 2 = ∑ i : Fin d, (w i : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]; push_cast; rfl
    rw [hsq]; apply Complex.ext <;> simp [cplxEmbed_apply]
  have hcauchy := norm_partialDerivVec_real_le_of_bound (𝕜 := ℂ) isOpen_ball
    hF_diff.differentiableOn zero_lt_one (closedBall_subset_ball (by norm_num)) hF_bd hFf α
  simp only [inv_one, one_pow, mul_one] at hcauchy
  refine hcauchy.trans ?_
  have hfac : (α.factorial : ℝ) ≤ (α.degree.factorial : ℝ) := by
    exact_mod_cast multiIndex_factorial_le_degree_factorial α
  dsimp only [M_bd, C₁, K, δ]
  rw [mul_assoc, mul_comm (Real.exp (-(c.re / 4) * ∑ i : Fin d, (y i) ^ 2)), ← mul_assoc]
  gcongr

private lemma gaussian_monomial_bound {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (y : Fin d → ℝ)
    (β : MultiIndex d) :
    |MultiIndex.monomial y β| * Real.exp (-δ * ∑ i : Fin d, (y i) ^ 2) ≤
      (β.degree.factorial : ℝ) * ((Real.sqrt (2 * δ))⁻¹) ^ β.degree := by
  have hprod_eq : |MultiIndex.monomial y β| * Real.exp (-δ * ∑ i : Fin d, (y i) ^ 2) =
      ∏ i : Fin d, (|y i| ^ (β i) * Real.exp (-δ * (y i) ^ 2)) := by
    rw [MultiIndex.monomial_def, Finset.abs_prod, Finset.mul_sum, Real.exp_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_pow]
  rw [hprod_eq]
  calc ∏ i : Fin d, (|y i| ^ (β i) * Real.exp (-δ * (y i) ^ 2))
      ≤ ∏ i : Fin d, (Real.sqrt ((β i).factorial : ℝ) * ((Real.sqrt (2 * δ))⁻¹) ^ (β i)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
          abs_pow_mul_exp_neg_sq_le hδ (y i) (β i)
    _ = Real.sqrt (β.factorial : ℝ) * ((Real.sqrt (2 * δ))⁻¹) ^ β.degree := by
        rw [Finset.prod_mul_distrib, MultiIndex.factorial_def, MultiIndex.degree_def,
          Finset.prod_pow_eq_pow_sum]
        congr 1; clear * -
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | insert i s his ih =>
          rw [Finset.prod_insert his, Finset.prod_insert his, Nat.cast_mul,
            Real.sqrt_mul (Nat.cast_nonneg _), ih]
    _ ≤ (β.degree.factorial : ℝ) * ((Real.sqrt (2 * δ))⁻¹) ^ β.degree := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
        have hfac : (β.factorial : ℝ) ≤ (β.degree.factorial : ℝ) := by
          exact_mod_cast multiIndex_factorial_le_degree_factorial β
        have h1 : (1 : ℝ) ≤ (β.degree.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos β.degree
        exact (Real.sqrt_le_sqrt hfac).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)

/-- For any `d : ℕ`, `c : ℂ` with `0 < c.re`, and Komatsu sequence `M`, the multivariate Gaussian
`x ↦ Complex.exp (-c * (‖x‖ : ℂ) ^ 2)` belongs to `beurlingExpSubalgebra ⊤ ℂ M hM`. -/
theorem gaussian_mem_beurlingExpSubalgebra (d : ℕ) {c : ℂ} (hc : 0 < c.re)
    (M : ℕ → ℝ) (hM : IsKomatsuSeq M) :
    SmoothMap.ofContDiff
        (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-c * (‖x‖ : ℂ) ^ 2))
        (contDiff_gaussian d c) ∈
      beurlingExpSubalgebra (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ M hM := by
  let C₁ : ℝ := Real.exp ((d : ℝ) * (6 * c.re + 8 * c.im ^ 2 / c.re))
  have _hC₁ : 0 ≤ C₁ := (Real.exp_pos _).le
  let δ : ℝ := c.re / 4
  have hδ : 0 < δ := by positivity
  let C₂ : ℝ := (Real.sqrt (2 * δ))⁻¹
  rw [mem_beurlingExpSubalgebra_iff]
  intro h hh; rw [expWeightSeminorm_lt_top_iff hM hh]
  obtain ⟨A₁, hA₁, hbd₁⟩ := bddAbove_of_tendsto_zero (hM.tendsto_pow_div_komatsuStar_zero h)
  obtain ⟨A₂, hA₂, hbd₂⟩ := bddAbove_of_tendsto_zero (hM.tendsto_pow_div_komatsuStar_zero (h * C₂))
  refine ⟨C₁ * A₁ * A₂, by positivity, fun x α β ↦ ?_⟩
  have h1 := gaussian_deriv_bound d hc (WithLp.ofLp x.1) α
  have h2 := gaussian_monomial_bound hδ (WithLp.ofLp x.1) β
  have hMα : 0 ≤ M α.degree := (hM.pos α.degree).le
  have hMβ : 0 ≤ M β.degree := (hM.pos β.degree).le
  have hpow1 : h ^ α.degree * (α.degree.factorial : ℝ) ≤ A₁ * M α.degree := by
    have hdiv := mul_le_mul_of_nonneg_right (hbd₁ α.degree) hMα
    rwa [komatsuStar_def, div_div_eq_mul_div, div_mul_cancel₀ _ (hM.ne_zero α.degree)] at hdiv
  have hpow2 : (h * C₂) ^ β.degree * (β.degree.factorial : ℝ) ≤ A₂ * M β.degree := by
    have hdiv := mul_le_mul_of_nonneg_right (hbd₂ β.degree) hMβ
    rwa [komatsuStar_def, div_div_eq_mul_div, div_mul_cancel₀ _ (hM.ne_zero β.degree)] at hdiv
  calc h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
        ‖euclidPartialDeriv α _ x.1‖
      ≤ h ^ (α.degree + β.degree) * |MultiIndex.monomial (WithLp.ofLp x.1) β| *
          (C₁ * (α.degree.factorial : ℝ) *
            Real.exp (-δ * ∑ i : Fin d, (WithLp.ofLp x.1 i) ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C₁ * (h ^ α.degree * (α.degree.factorial : ℝ)) *
          (h ^ β.degree * (|MultiIndex.monomial (WithLp.ofLp x.1) β| *
            Real.exp (-δ * ∑ i : Fin d, (WithLp.ofLp x.1 i) ^ 2))) := by rw [pow_add]; ring
    _ ≤ C₁ * (h ^ α.degree * (α.degree.factorial : ℝ)) *
          (h ^ β.degree * ((β.degree.factorial : ℝ) * C₂ ^ β.degree)) := by gcongr
    _ = C₁ * (h ^ α.degree * (α.degree.factorial : ℝ)) *
          ((h * C₂) ^ β.degree * (β.degree.factorial : ℝ)) := by rw [mul_pow]; ring
    _ ≤ C₁ * (A₁ * M α.degree) * (A₂ * M β.degree) := by gcongr
    _ = C₁ * A₁ * A₂ * (M α.degree * M β.degree) := by ring

private def stdGaussianBeurling (d : ℕ) {M : ℕ → ℝ} (hM : IsKomatsuSeq M) :
    BeurlingExpSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ M hM :=
  BeurlingExpSmooth.mk
    (SmoothMap.ofContDiff
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2))
      (contDiff_gaussian d 1))
    (gaussian_mem_beurlingExpSubalgebra d zero_lt_one M hM)

private lemma stdGaussianBeurling_apply_zero (d : ℕ) {M : ℕ → ℝ} (hM : IsKomatsuSeq M) :
    (stdGaussianBeurling d hM : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ)
      ⟨0, Set.mem_univ 0⟩ = 1 := by simp [stdGaussianBeurling]

/-- On `Ω = ⊤`, `BeurlingExpSmooth ⊤ ℂ M hM` is nontrivial for every `d : ℕ` and Komatsu weight
sequence `M`. -/
instance instNontrivialBeurlingExpSmoothTop (d : ℕ) {M : ℕ → ℝ} (hM : IsKomatsuSeq M) :
    Nontrivial (BeurlingExpSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ M hM) := by
  refine ⟨⟨stdGaussianBeurling d hM, 0, fun h0 ↦ ?_⟩⟩
  have hval := congrArg
    (fun f : BeurlingExpSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ M hM ↦
      (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) ⟨0, Set.mem_univ 0⟩) h0
  rw [stdGaussianBeurling_apply_zero, BeurlingExpSmooth.coe_zero] at hval
  exact one_ne_zero hval

/-- On `Ω = ⊤`, `RoumieuExpSmooth ⊤ ℂ M hM` is nontrivial for every `d : ℕ` and Komatsu weight
sequence `M`. -/
instance instNontrivialRoumieuExpSmoothTop (d : ℕ) {M : ℕ → ℝ} (hM : IsKomatsuSeq M) :
    Nontrivial (RoumieuExpSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ M hM) := by
  let g : BeurlingExpSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ M hM :=
    stdGaussianBeurling d hM
  refine ⟨⟨beurlingToRoumieu ⊤ ℂ M hM g, 0, fun h0 ↦ ?_⟩⟩
  have hg0 : g = 0 := beurlingToRoumieu_injective ⊤ ℂ M hM (by simpa using h0)
  have hval := congrArg
    (fun f : BeurlingExpSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ M hM ↦
      (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) ⟨0, Set.mem_univ 0⟩) hg0
  rw [stdGaussianBeurling_apply_zero, BeurlingExpSmooth.coe_zero] at hval
  exact one_ne_zero hval

private def stdGaussianTauBNet (d : ℕ) {M N : ℕ → ℝ}
    (hM : IsKomatsuSeq M) (hN : IsKomatsuSeq N) :
    ModerateTauBNet (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ hM hN :=
  ModerateTauBNet.mk (fun _ ↦ stdGaussianBeurling d hM)
    ((mem_moderateTauBSubalgebra_iff (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ hM hN).mpr
      fun h hh ↦ by
      have hlt : expWeightSeminorm M h (stdGaussianBeurling d hM).1 < ⊤ :=
        (stdGaussianBeurling d hM).2 h hh
      refine ⟨1, zero_lt_one, (expWeightSeminorm M h (stdGaussianBeurling d hM).1).toReal,
        ENNReal.toReal_nonneg, 1, ⟨zero_lt_one, le_rfl⟩, fun ε _ ↦ ?_⟩
      have hexp_ge : 1 ≤ Real.exp (komatsuStarAssoc N (1 / ε)) :=
        Real.one_le_exp (hN.komatsuStarAssoc_nonneg (div_pos one_pos ε.2.1))
      calc expWeightSeminorm M h (stdGaussianBeurling d hM).1
          = ENNReal.ofReal (expWeightSeminorm M h (stdGaussianBeurling d hM).1).toReal :=
            (ENNReal.ofReal_toReal hlt.ne).symm
        _ ≤ ENNReal.ofReal
              ((expWeightSeminorm M h (stdGaussianBeurling d hM).1).toReal *
                Real.exp (komatsuStarAssoc N (1 / ε))) :=
            ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right ENNReal.toReal_nonneg hexp_ge))

private lemma one_le_expWeightSeminorm_stdGaussian (d : ℕ) {M : ℕ → ℝ} (hM : IsKomatsuSeq M)
    (h : ℝ) : (1 : ℝ≥0∞) ≤ expWeightSeminorm M h (stdGaussianBeurling d hM).1 := by
  have hle := expWeightSeminorm_apply_le M h (stdGaussianBeurling d hM).1
    ⟨0, Set.mem_univ 0⟩ (0 : MultiIndex d) (0 : MultiIndex d)
  have hval : (stdGaussianBeurling d hM).1.extend 0 = 1 := by
    rw [SmoothMap.extend_apply_of_mem _ (Set.mem_univ 0)]
    exact stdGaussianBeurling_apply_zero d hM
  simpa only [MultiIndex.degree_zero, add_zero, pow_zero, one_mul,
    MultiIndex.monomial_zero_right, abs_one, euclidPartialDeriv_zero, hval, norm_one, mul_one,
    hM.zero_eq, ENNReal.ofReal_one, div_one] using hle

private lemma not_exp_neg_komatsuStarAssoc_ge_one {N : ℕ → ℝ} (hN : IsKomatsuSeq N)
    {C : ℝ} (hC : 0 ≤ C) {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1)
    (hbd : ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C * Real.exp (-komatsuStarAssoc N (1 / ε)))) : False := by
  obtain ⟨C₁, hC₁, η₁, hη₁, hneg⟩ := hN.isNegligibleGrowth_exp_neg_komatsuStarAssoc one_pos 1
  have hden : 0 < 2 * (C * C₁ + 1) := by positivity
  let ε₀ : ℝ := min (min η η₁) (1 / (2 * (C * C₁ + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hη.1 hη₁.1) (div_pos one_pos hden)
  have hε₀_le_η : ε₀ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀_mem : ε₀ ∈ Ioc (0 : ℝ) 1 := ⟨hε₀_pos, hε₀_le_η.trans hη.2⟩
  have h1 := hbd ⟨ε₀, hε₀_mem⟩ hε₀_le_η
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 := hneg ⟨ε₀, hε₀_mem⟩ ((min_le_left _ _).trans (min_le_right _ _))
  simp only [pow_one, one_div] at h1 h2
  have h3 : C * Real.exp (-komatsuStarAssoc N ε₀⁻¹) ≤ C * (C₁ * ε₀) :=
    mul_le_mul_of_nonneg_left h2 hC
  have h4 : C * (C₁ * ε₀) ≤ (C * C₁) / (2 * (C * C₁ + 1)) := by
    calc C * (C₁ * ε₀) = (C * C₁) * ε₀ := (mul_assoc _ _ _).symm
      _ ≤ (C * C₁) * (1 / (2 * (C * C₁ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hC hC₁)
      _ = (C * C₁) / (2 * (C * C₁ + 1)) := by ring
  have h5 : (C * C₁) / (2 * (C * C₁ + 1)) < 1 := by rw [div_lt_one hden]; nlinarith
  linarith

/-- On `Ω = ⊤`, `GenFunTauB ⊤ ℂ hM hN` is nontrivial for every `d : ℕ` and Komatsu weight
sequences `M`, `N`. -/
instance instNontrivialGenFunTauBTop (d : ℕ) {M N : ℕ → ℝ}
    (hM : IsKomatsuSeq M) (hN : IsKomatsuSeq N) :
    Nontrivial (GenFunTauB (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ hM hN) := by
  refine ⟨⟨GenFunTauB.mk (stdGaussianTauBNet d hM hN), 0, fun h0 ↦ ?_⟩⟩
  rw [GenFunTauB.mk_eq_zero_iff, negligibleTauBRingCon_iff] at h0
  obtain ⟨C, hC, η, hη, hbd⟩ := h0 1 zero_lt_one 1 zero_lt_one
  refine not_exp_neg_komatsuStarAssoc_ge_one hN hC hη fun ε hε ↦ ?_
  have hle := hbd ε hε; simp only [sub_zero] at hle
  exact (one_le_expWeightSeminorm_stdGaussian d hM 1).trans hle

/-- On `Ω = ⊤`, `GenFunTauR ⊤ ℂ hM hN` is nontrivial for every `d : ℕ` and Komatsu weight
sequences `M`, `N`. -/
instance instNontrivialGenFunTauRTop (d : ℕ) {M N : ℕ → ℝ}
    (hM : IsKomatsuSeq M) (hN : IsKomatsuSeq N) :
    Nontrivial (GenFunTauR (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ hM hN) := by
  refine ⟨⟨GenFunTauR.mk (moderateTauBToR ⊤ ℂ hM hN (stdGaussianTauBNet d hM hN)), 0, fun h0 ↦ ?_⟩⟩
  rw [GenFunTauR.mk_eq_zero_iff, negligibleTauRRingCon_iff] at h0
  obtain ⟨h, _, hbd_k⟩ := h0
  obtain ⟨C, hC, η, hη, hbd⟩ := hbd_k 1 zero_lt_one
  refine not_exp_neg_komatsuStarAssoc_ge_one hN hC hη fun ε hε ↦ ?_
  have hle := hbd ε hε; simp only [sub_zero] at hle
  exact (one_le_expWeightSeminorm_stdGaussian d hM h).trans hle

end GaussianWitness

end PaperLib.Colombeau
