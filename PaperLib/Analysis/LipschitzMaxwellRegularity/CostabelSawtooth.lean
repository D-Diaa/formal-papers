module

public import PaperLib.Analysis.HarmonicAnalysis.NontangentialMaximal
public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelAInfty

/-!
# Smooth Sawtooth Subdomains

This module builds the geometric sawtooth construction needed for the good-$\lambda$ comparison
between the Lusin area integral and the nontangential maximal function on every
`SmoothStarDomain`:

1. **Smooth SoftMin angular distance** (`unitDir`, `softDistTerm`, `softMinDist`) on
   $\mathbb{R}^3 \setminus \{0\}$: positive-homogeneous of degree $0$, $C^\infty$ away from $0$,
   uniformly sandwiched around the spherical distance to any finite net $P : \mathrm{Fin}\,N \to
   S^2$, with sharp unit-sphere gradient bound $\|Df(\theta)\| \le 1$ independent of $N$ and
   $\varepsilon$.
2. **Smooth sawtooth subdomains** (`exists_sawtooth_domain`): for any nonempty closed
   $F \subseteq \partial D$ and truncation level $s > 0$, constructs a `SmoothStarDomain`
   $W \Subset D$ with uniform structural parameters $(W.r_{\min}, W.r_{\max}, W.M) =
   (\frac{7}{10} r_{\min}, r_{\max}, M + \frac{1}{10} r_{\max})$ such that
   $W \subseteq \bigcup_{Q \in F} \Gamma_\alpha^D(Q)$ and every truncated cone
   $\Gamma_\beta^D(Q) \cap \{\delta_D > s\}$ ($Q \in F$) embeds into $\Gamma_{\beta'}^W(Q_W)$ with
   comparable boundary distances.
-/

open Filter InnerProductSpace MeasureTheory Metric PaperLib.Analysis.HarmonicAnalysis Set Topology
open scoped ContDiff ENNReal Laplacian NNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

/-! ### Part 1: Smooth SoftMin Distance on `ℝ³ \ {0}` -/

/-- Radial projection onto the unit sphere $S^2 \subset \mathbb{R}^3$ (sending $0$ to $0$). -/
private def unitDir (x : Euclid3) : Euclid3 :=
  ‖x‖⁻¹ • x

lemma unitDir_def (x : Euclid3) : unitDir x = ‖x‖⁻¹ • x := rfl

lemma norm_unitDir {x : Euclid3} (hx : x ≠ 0) : ‖unitDir x‖ = 1 := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [unitDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']

lemma unitDir_of_norm_one {θ : Euclid3} (hθ : ‖θ‖ = 1) : unitDir θ = θ := by
  rw [unitDir_def, hθ, inv_one, one_smul]

lemma unitDir_smul {t : ℝ} (ht : 0 < t) {x : Euclid3} (hx : x ≠ 0) :
    unitDir (t • x) = unitDir x := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [unitDir_def, unitDir_def, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul,
    mul_comm t⁻¹ ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

lemma contDiffOn_unitDir : ContDiffOn ℝ ∞ unitDir ({(0 : Euclid3)}ᶜ) := by
  have hnorm : ContDiffOn ℝ ∞ (fun x : Euclid3 ↦ ‖x‖) ({(0 : Euclid3)}ᶜ) :=
    fun x hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
  exact (hnorm.inv fun x hx ↦ norm_ne_zero_iff.mpr hx).smul contDiffOn_id

/-- Tangent-plane orthogonal projection `v ↦ v - ⟪θ, v⟫ • θ` at a unit vector `θ`. -/
private def tangentProjCLM (θ : Euclid3) : Euclid3 →L[ℝ] Euclid3 :=
  ContinuousLinearMap.id ℝ Euclid3 - (innerSL ℝ θ).smulRight θ

lemma tangentProjCLM_apply (θ v : Euclid3) :
    tangentProjCLM θ v = v - ⟪θ, v⟫_ℝ • θ := rfl

lemma norm_tangentProjCLM_le {θ : Euclid3} (hθ : ‖θ‖ = 1) (v : Euclid3) :
    ‖tangentProjCLM θ v‖ ≤ ‖v‖ := by
  have hsq : ‖v - ⟪θ, v⟫_ℝ • θ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs,
      inner_smul_right, real_inner_comm v θ]
    nlinarith [sq_nonneg ⟪θ, v⟫_ℝ]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg v) hsq

lemma hasFDerivAt_unitDir_of_norm_one {θ : Euclid3} (hθ : ‖θ‖ = 1) :
    HasFDerivAt unitDir (tangentProjCLM θ) θ := by
  have hnorm : HasFDerivAt (fun y : Euclid3 ↦ ‖y‖) (innerSL ℝ θ) θ := by
    have hcomp := (Real.hasDerivAt_sqrt (by rw [hθ]; norm_num : ‖θ‖ ^ 2 ≠ 0)).comp_hasFDerivAt θ
      (hasStrictFDerivAt_norm_sq θ).hasFDerivAt
    have heq : (Real.sqrt ∘ fun y : Euclid3 ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ := by
      ext y; exact Real.sqrt_sq (norm_nonneg y)
    have hderiv : (1 / (2 * Real.sqrt (‖θ‖ ^ 2))) • (2 • innerSL ℝ θ) = innerSL ℝ θ := by
      ext v
      simp only [hθ, one_pow, Real.sqrt_one, smul_apply, innerSL_apply_apply,
        nsmul_eq_mul, smul_eq_mul]
      ring
    rw [heq, hderiv] at hcomp
    exact hcomp
  have hinv : HasFDerivAt (fun y : Euclid3 ↦ ‖y‖⁻¹) (-(innerSL ℝ θ)) θ := by
    have h1 := (hasDerivAt_inv (by rw [hθ]; exact one_ne_zero : ‖θ‖ ≠ 0)).comp_hasFDerivAt θ hnorm
    have hderiv : (-(‖θ‖ ^ 2)⁻¹) • innerSL ℝ θ = -(innerSL ℝ θ) := by
      ext v
      simp only [hθ, one_pow, inv_one, smul_apply, neg_apply, smul_eq_mul, neg_one_mul]
    rw [hderiv] at h1
    exact h1
  have hsmul := hinv.smul (hasFDerivAt_id θ)
  dsimp only [id_eq] at hsmul
  have hderiv : ‖θ‖⁻¹ • ContinuousLinearMap.id ℝ Euclid3 +
      (-(innerSL ℝ θ)).smulRight θ = tangentProjCLM θ := by
    ext v
    simp only [tangentProjCLM_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, neg_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, hθ, inv_one, one_smul, neg_smul, sub_eq_add_neg]
  rw [hderiv] at hsmul
  exact hsmul

/-- Regularized chordal distance $\sqrt{\|\mathrm{unitDir}(x) - P_i\|^2 + \varepsilon^2}$. -/
private def softDistTerm {N : ℕ} (P : Fin N → Euclid3) (ε : ℝ) (i : Fin N) (x : Euclid3) : ℝ :=
  Real.sqrt (‖unitDir x - P i‖ ^ 2 + ε ^ 2)

lemma softDistTerm_pos {N : ℕ} (P : Fin N → Euclid3) {ε : ℝ} (hε : 0 < ε) (i : Fin N)
    (x : Euclid3) : 0 < softDistTerm P ε i x :=
  Real.sqrt_pos.mpr (by positivity)

lemma softDistTerm_ge_eps {N : ℕ} (P : Fin N → Euclid3) {ε : ℝ} (hε : 0 < ε) (i : Fin N)
    (x : Euclid3) : ε ≤ softDistTerm P ε i x := by
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
    _ ≤ Real.sqrt (‖unitDir x - P i‖ ^ 2 + ε ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖unitDir x - P i‖])

lemma softDistTerm_ge_norm {N : ℕ} (P : Fin N → Euclid3) (ε : ℝ) (i : Fin N) (x : Euclid3) :
    ‖unitDir x - P i‖ ≤ softDistTerm P ε i x := by
  calc ‖unitDir x - P i‖ = Real.sqrt (‖unitDir x - P i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖unitDir x - P i‖ ^ 2 + ε ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

lemma softDistTerm_le_add {N : ℕ} (P : Fin N → Euclid3) {ε : ℝ} (hε : 0 < ε) (i : Fin N)
    (x : Euclid3) : softDistTerm P ε i x ≤ ‖unitDir x - P i‖ + ε := by
  have h1 : ‖unitDir x - P i‖ ^ 2 + ε ^ 2 ≤ (‖unitDir x - P i‖ + ε) ^ 2 := by
    nlinarith [norm_nonneg (unitDir x - P i), hε]
  calc Real.sqrt (‖unitDir x - P i‖ ^ 2 + ε ^ 2)
      ≤ Real.sqrt ((‖unitDir x - P i‖ + ε) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ‖unitDir x - P i‖ + ε := Real.sqrt_sq (by positivity)

lemma softDistTerm_smul {N : ℕ} (P : Fin N → Euclid3) (ε : ℝ) (i : Fin N) {t : ℝ} (ht : 0 < t)
    {x : Euclid3} (hx : x ≠ 0) : softDistTerm P ε i (t • x) = softDistTerm P ε i x := by
  simp only [softDistTerm, unitDir_smul ht hx]

lemma contDiffOn_softDistTerm {N : ℕ} (P : Fin N → Euclid3) {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    ContDiffOn ℝ ∞ (softDistTerm P ε i) ({(0 : Euclid3)}ᶜ) := by
  have hsq : ContDiffOn ℝ ∞ (fun x : Euclid3 ↦ ‖unitDir x - P i‖ ^ 2 + ε ^ 2)
      ({(0 : Euclid3)}ᶜ) := by
    have heq : (fun x : Euclid3 ↦ ‖unitDir x - P i‖ ^ 2 + ε ^ 2) =
        fun x ↦ ⟪unitDir x - P i, unitDir x - P i⟫_ℝ + ε ^ 2 := by
      ext x; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    have hd : ContDiffOn ℝ ∞ (fun x : Euclid3 ↦ unitDir x - P i) ({(0 : Euclid3)}ᶜ) :=
      contDiffOn_unitDir.sub contDiffOn_const
    exact (hd.inner ℝ hd).add contDiffOn_const
  intro x hx
  have hpos : 0 < ‖unitDir x - P i‖ ^ 2 + ε ^ 2 := by positivity
  exact (Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt x (hsq x hx)

lemma hasFDerivAt_softDistTerm_of_norm_one {N : ℕ} (P : Fin N → Euclid3) {ε : ℝ} (hε : 0 < ε)
    (i : Fin N) {θ : Euclid3} (hθ : ‖θ‖ = 1) :
    HasFDerivAt (softDistTerm P ε i)
      ((softDistTerm P ε i θ)⁻¹ • ((innerSL ℝ (θ - P i)).comp (tangentProjCLM θ))) θ := by
  have hu : HasFDerivAt (fun x : Euclid3 ↦ unitDir x - P i) (tangentProjCLM θ) θ :=
    (hasFDerivAt_unitDir_of_norm_one hθ).sub_const (P i)
  have hsq : HasFDerivAt (fun x : Euclid3 ↦ ‖unitDir x - P i‖ ^ 2 + ε ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (θ - P i)).comp (tangentProjCLM θ))) θ := by
    have h1 := (hasStrictFDerivAt_norm_sq (unitDir θ - P i)).hasFDerivAt.comp θ hu
    have h2 := h1.add_const (ε ^ 2)
    have hderiv : (2 • innerSL ℝ (unitDir θ - P i)).comp (tangentProjCLM θ) =
        (2 : ℝ) • ((innerSL ℝ (θ - P i)).comp (tangentProjCLM θ)) := by
      ext v
      simp only [unitDir_of_norm_one hθ, ContinuousLinearMap.comp_apply, smul_apply,
        innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
      norm_num
    rw [hderiv] at h2
    exact h2
  have hpos : 0 < ‖unitDir θ - P i‖ ^ 2 + ε ^ 2 := by positivity
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt θ hsq
  have hg_pos : 0 < softDistTerm P ε i θ := softDistTerm_pos P hε i θ
  have hderiv : (1 / (2 * Real.sqrt (‖unitDir θ - P i‖ ^ 2 + ε ^ 2))) •
      ((2 : ℝ) • ((innerSL ℝ (θ - P i)).comp (tangentProjCLM θ))) =
      (softDistTerm P ε i θ)⁻¹ • ((innerSL ℝ (θ - P i)).comp (tangentProjCLM θ)) := by
    ext v
    simp only [softDistTerm, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul]
    field_simp [hg_pos.ne']
  rw [hderiv] at hsqrt
  exact hsqrt

/-- SoftMin temperature parameter $\eta = \varepsilon / \log(N + 2)$. -/
private def softMinTemp (N : ℕ) (ε : ℝ) : ℝ :=
  ε / Real.log ((N : ℝ) + 2)

lemma softMinTemp_pos (N : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < softMinTemp N ε :=
  div_pos hε (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]))

/-- Smooth SoftMin angular distance to a finite net `P : Fin N → Euclid3` on `ℝ³ \ {0}`:
$h(x) = -\eta \log\bigl(N^{-1} \sum_{i=1}^N \exp(-g_i(x)/\eta)\bigr)$. -/
private def softMinDist {N : ℕ} (P : Fin N → Euclid3) (ε : ℝ) (x : Euclid3) : ℝ :=
  -softMinTemp N ε *
    Real.log ((N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-softDistTerm P ε i x / softMinTemp N ε))

lemma softMinDist_smul {N : ℕ} (P : Fin N → Euclid3) (ε : ℝ) {t : ℝ} (ht : 0 < t)
    {x : Euclid3} (hx : x ≠ 0) : softMinDist P ε (t • x) = softMinDist P ε x := by
  simp only [softMinDist, softDistTerm_smul P ε _ ht hx]

lemma softMinDist_sum_pos {N : ℕ} (hN : 0 < N) (P : Fin N → Euclid3) (ε : ℝ) (x : Euclid3) :
    0 < (N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-softDistTerm P ε i x / softMinTemp N ε) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine mul_pos (inv_pos.mpr hN_pos) ?_
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty

lemma contDiffOn_softMinDist {N : ℕ} (hN : 0 < N) (P : Fin N → Euclid3) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (softMinDist P ε) ({(0 : Euclid3)}ᶜ) := by
  have hterm : ∀ i : Fin N, ContDiffOn ℝ ∞
      (fun x : Euclid3 ↦ Real.exp (-softDistTerm P ε i x / softMinTemp N ε))
      ({(0 : Euclid3)}ᶜ) := fun i ↦ by
    have harg : ContDiffOn ℝ ∞ (fun x : Euclid3 ↦ -softDistTerm P ε i x / softMinTemp N ε)
        ({(0 : Euclid3)}ᶜ) :=
      (contDiffOn_softDistTerm P hε i).neg.div_const _
    exact fun x hx ↦ Real.contDiff_exp.contDiffAt.comp_contDiffWithinAt x (harg x hx)
  have hS : ContDiffOn ℝ ∞ (fun x : Euclid3 ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-softDistTerm P ε i x / softMinTemp N ε))
      ({(0 : Euclid3)}ᶜ) :=
    contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ hterm i)
  have hlog : ContDiffOn ℝ ∞ (fun x : Euclid3 ↦
      Real.log ((N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-softDistTerm P ε i x / softMinTemp N ε)))
      ({(0 : Euclid3)}ᶜ) := fun x hx ↦
    ContDiffAt.comp_contDiffWithinAt (g := Real.log) x
      (Real.contDiffAt_log.mpr (softMinDist_sum_pos hN P ε x).ne') (hS x hx)
  exact contDiffOn_const.mul hlog

lemma le_softMinDist_of_forall_le {N : ℕ} (hN : 0 < N) (P : Fin N → Euclid3) {ε : ℝ} (hε : 0 < ε)
    {c : ℝ} {x : Euclid3} (hc : ∀ i : Fin N, c ≤ softDistTerm P ε i x) :
    c ≤ softMinDist P ε x := by
  have hη : 0 < softMinTemp N ε := softMinTemp_pos N hε
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS_pos := softMinDist_sum_pos hN P ε x
  have hS_le : (N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-softDistTerm P ε i x / softMinTemp N ε) ≤
      Real.exp (-c / softMinTemp N ε) := by
    have hsum : ∑ i : Fin N, Real.exp (-softDistTerm P ε i x / softMinTemp N ε) ≤
        ∑ _i : Fin N, Real.exp (-c / softMinTemp N ε) :=
      Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (hc i)) hη.le)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-softDistTerm P ε i x / softMinTemp N ε)
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * Real.exp (-c / softMinTemp N ε)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = Real.exp (-c / softMinTemp N ε) := by field_simp [hN_pos.ne']
  have hlog := Real.log_le_log hS_pos hS_le
  rw [Real.log_exp] at hlog
  dsimp only [softMinDist]
  have hmul := mul_le_mul_of_nonneg_left hlog hη.le
  rw [mul_div_cancel₀ _ hη.ne'] at hmul
  linarith

lemma eps_le_softMinDist {N : ℕ} (hN : 0 < N) (P : Fin N → Euclid3) {ε : ℝ} (hε : 0 < ε)
    (x : Euclid3) : ε ≤ softMinDist P ε x :=
  le_softMinDist_of_forall_le hN P hε fun i ↦ softDistTerm_ge_eps P hε i x

lemma softMinDist_le_add_two_eps {N : ℕ} (hN : 0 < N) (P : Fin N → Euclid3) {ε : ℝ} (hε : 0 < ε)
    (i₀ : Fin N) (x : Euclid3) :
    softMinDist P ε x ≤ ‖unitDir x - P i₀‖ + 2 * ε := by
  have hη : 0 < softMinTemp N ε := softMinTemp_pos N hε
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS_ge : (N : ℝ)⁻¹ * Real.exp (-softDistTerm P ε i₀ x / softMinTemp N ε) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-softDistTerm P ε i x / softMinTemp N ε) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
    exact Finset.single_le_sum
      (f := fun i ↦ Real.exp (-softDistTerm P ε i x / softMinTemp N ε))
      (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hlog := Real.log_le_log (mul_pos (inv_pos.mpr hN_pos) (Real.exp_pos _)) hS_ge
  rw [Real.log_mul (inv_pos.mpr hN_pos).ne' (Real.exp_pos _).ne', Real.log_inv,
    Real.log_exp] at hlog
  have hlogN_le : softMinTemp N ε * Real.log (N : ℝ) ≤ ε := by
    dsimp only [softMinTemp]
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]))]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hN_pos (by linarith)) hε.le
  have hterm : softDistTerm P ε i₀ x ≤ ‖unitDir x - P i₀‖ + ε := softDistTerm_le_add P hε i₀ x
  dsimp only [softMinDist]
  have hmul := mul_le_mul_of_nonneg_left hlog hη.le
  have heq : softMinTemp N ε * (-Real.log (N : ℝ) + -softDistTerm P ε i₀ x / softMinTemp N ε) =
      -(softMinTemp N ε * Real.log (N : ℝ)) - softDistTerm P ε i₀ x := by
    field_simp [hη.ne']; ring
  linarith

/-- Sharp unit-sphere gradient bound `‖fderiv ℝ (softMinDist P ε) θ‖ ≤ 1`, completely
independent of the net size `N` and smoothing scale `ε`. -/
lemma norm_fderiv_softMinDist_le_one {N : ℕ} (hN : 0 < N) (P : Fin N → Euclid3) {ε : ℝ}
    (hε : 0 < ε) {θ : Euclid3} (hθ : ‖θ‖ = 1) :
    ‖fderiv ℝ (softMinDist P ε) θ‖ ≤ 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hη : 0 < softMinTemp N ε := softMinTemp_pos N hε
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let L : Fin N → Euclid3 →L[ℝ] ℝ := fun i ↦
    (softDistTerm P ε i θ)⁻¹ • ((innerSL ℝ (θ - P i)).comp (tangentProjCLM θ))
  let w : Fin N → ℝ := fun i ↦ Real.exp (-softDistTerm P ε i θ / softMinTemp N ε)
  let W : ℝ := ∑ i : Fin N, w i
  have hw_pos : ∀ i : Fin N, 0 < w i := fun i ↦ Real.exp_pos _
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
  have hexp_fd : ∀ i : Fin N, HasFDerivAt
      (fun x : Euclid3 ↦ Real.exp (-softDistTerm P ε i x / softMinTemp N ε))
      ((-(w i / softMinTemp N ε)) • L i) θ := fun i ↦ by
    have h1 : HasFDerivAt (fun x : Euclid3 ↦ -softDistTerm P ε i x / softMinTemp N ε)
        ((-(softMinTemp N ε)⁻¹) • L i) θ := by
      have h0 : HasFDerivAt (fun x : Euclid3 ↦ (softMinTemp N ε)⁻¹ * (-softDistTerm P ε i x))
          ((softMinTemp N ε)⁻¹ • (-L i)) θ :=
        ((hasFDerivAt_softDistTerm_of_norm_one P hε i hθ).neg).const_mul (softMinTemp N ε)⁻¹
      have hfun : (fun x : Euclid3 ↦ (softMinTemp N ε)⁻¹ * (-softDistTerm P ε i x)) =
          fun x ↦ -softDistTerm P ε i x / softMinTemp N ε := by
        ext x; rw [div_eq_mul_inv, mul_comm]
      have hderiv : (softMinTemp N ε)⁻¹ • (-L i) = (-(softMinTemp N ε)⁻¹) • L i := by
        ext v; simp only [smul_apply, neg_apply, smul_eq_mul]; ring
      rw [hfun, hderiv] at h0
      exact h0
    have h2 := (Real.hasDerivAt_exp (-softDistTerm P ε i θ / softMinTemp N ε)).comp_hasFDerivAt θ h1
    have hderiv : w i • ((-(softMinTemp N ε)⁻¹) • L i) =
        (-(w i / softMinTemp N ε)) • L i := by
      ext v
      simp only [smul_apply, smul_eq_mul]
      field_simp [hη.ne']
    rw [hderiv] at h2
    exact h2
  have hS_fd : HasFDerivAt
      (fun x : Euclid3 ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        Real.exp (-softDistTerm P ε i x / softMinTemp N ε))
      ((N : ℝ)⁻¹ • ∑ i : Fin N, (-(w i / softMinTemp N ε)) • L i) θ :=
    (HasFDerivAt.fun_sum fun i _ ↦ hexp_fd i).const_mul (N : ℝ)⁻¹
  have hS_pos : 0 < (N : ℝ)⁻¹ * W := mul_pos (inv_pos.mpr hN_pos) hW_pos
  have hlog_fd := (Real.hasDerivAt_log hS_pos.ne').comp_hasFDerivAt θ hS_fd
  have hh_fd : HasFDerivAt (softMinDist P ε) (∑ i : Fin N, (w i / W) • L i) θ := by
    have h1 := hlog_fd.const_mul (-softMinTemp N ε)
    have hderiv : (-softMinTemp N ε) • (((N : ℝ)⁻¹ * W)⁻¹ •
        ((N : ℝ)⁻¹ • ∑ i : Fin N, (-(w i / softMinTemp N ε)) • L i)) =
        ∑ i : Fin N, (w i / W) • L i := by
      ext v
      simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hN_pos.ne', hW_pos.ne', hη.ne']
    rw [hderiv] at h1
    exact h1
  rw [hh_fd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, sum_apply, Real.norm_eq_abs]
  have hL_le : ∀ i : Fin N, |L i v| ≤ ‖v‖ := fun i ↦ by
    have hg_pos : 0 < softDistTerm P ε i θ := softDistTerm_pos P hε i θ
    have hnorm_le : ‖θ - P i‖ ≤ softDistTerm P ε i θ := by
      simpa [unitDir_of_norm_one hθ] using softDistTerm_ge_norm P ε i θ
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hg_pos]
    calc (softDistTerm P ε i θ)⁻¹ * |⟪θ - P i, tangentProjCLM θ v⟫_ℝ|
        ≤ (softDistTerm P ε i θ)⁻¹ * (‖θ - P i‖ * ‖tangentProjCLM θ v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hg_pos.le)
      _ ≤ (softDistTerm P ε i θ)⁻¹ * (softDistTerm P ε i θ * ‖v‖) := by
          gcongr; exact norm_tangentProjCLM_le hθ v
      _ = ‖v‖ := by field_simp [hg_pos.ne']
  calc |∑ i : Fin N, ((w i / W) • L i) v|
      ≤ ∑ i : Fin N, |((w i / W) • L i) v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, (w i / W) * |L i v| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (div_pos (hw_pos i) hW_pos)]
    _ ≤ ∑ i : Fin N, (w i / W) * ‖v‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hL_le i) (div_pos (hw_pos i) hW_pos).le
    _ = (∑ i : Fin N, w i / W) * ‖v‖ := (Finset.sum_mul ..).symm
    _ = ‖v‖ := by
        rw [← Finset.sum_div, div_self hW_pos.ne', one_mul]

public section

/-! ### Part 2: Smooth Sawtooth Subdomains and Surface Measure Comparability -/

/-- Two-sided comparability between `D.surfaceMeasure (D.bdryMap '' A)` and the spherical measure
`(volume : Measure Euclid3).toSphere A` for every measurable `A ⊆ S²`. -/
lemma SmoothStarDomain.surfaceMeasure_bdryMap_image_bounds (D : SmoothStarDomain)
    {A : Set (sphere (0 : Euclid3) 1)} (hA : MeasurableSet A) :
    ENNReal.ofReal (D.rMin ^ 3 / D.rMax) * (volume : Measure Euclid3).toSphere A ≤
      D.surfaceMeasure (D.bdryMap '' A) ∧
    D.surfaceMeasure (D.bdryMap '' A) ≤
      ENNReal.ofReal (D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2) *
        (volume : Measure Euclid3).toSphere A := by
  have hemb := D.measurableEmbedding_bdryMap
  have hImg : MeasurableSet (D.bdryMap '' A) := hemb.measurableSet_image.mpr hA
  have hmeas_ind : Measurable ((D.bdryMap '' A).indicator (1 : Euclid3 → ℝ≥0∞)) :=
    measurable_const.indicator hImg
  have hEq : D.surfaceMeasure (D.bdryMap '' A) =
      ∫⁻ θ in A, ENNReal.ofReal (D.surfaceJacobian θ)
        ∂(volume : Measure Euclid3).toSphere := by
    rw [← lintegral_indicator_one hImg, D.lintegral_surfaceMeasure hmeas_ind,
      ← lintegral_indicator hA]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ A
    · have hmem : D.bdryMap θ ∈ D.bdryMap '' A := ⟨θ, hθ, rfl⟩
      simp [hθ, hmem]
    · have hnot : D.bdryMap θ ∉ D.bdryMap '' A := by
        rintro ⟨θ', hθ', heq⟩
        exact hθ (hemb.injective heq ▸ hθ')
      simp [hθ, hnot]
  rw [hEq]
  constructor
  · calc ENNReal.ofReal (D.rMin ^ 3 / D.rMax) * (volume : Measure Euclid3).toSphere A
        = ∫⁻ _ in A, ENNReal.ofReal (D.rMin ^ 3 / D.rMax)
            ∂(volume : Measure Euclid3).toSphere := (setLIntegral_const ..).symm
      _ ≤ ∫⁻ θ in A, ENNReal.ofReal (D.surfaceJacobian θ)
            ∂(volume : Measure Euclid3).toSphere :=
          lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (D.surfaceJacobian_ge θ)
  · calc ∫⁻ θ in A, ENNReal.ofReal (D.surfaceJacobian θ)
          ∂(volume : Measure Euclid3).toSphere
        ≤ ∫⁻ _ in A, ENNReal.ofReal
            (D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2)
            ∂(volume : Measure Euclid3).toSphere :=
          lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (D.surfaceJacobian_le θ)
      _ = ENNReal.ofReal (D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2) *
            (volume : Measure Euclid3).toSphere A := setLIntegral_const ..

/-- **Smooth sawtooth subdomain construction**: for any `SmoothStarDomain` $D$ with parameters
`(rMin, rMax, M)`, aperture `β ≥ 1`, nonempty closed boundary subset `F ⊆ ∂D`, and truncation
height `s > 0`, there exists a smooth star-shaped subdomain `W ⊂⊂ D` with uniform parameters
`((7 / 10) * rMin, rMax, M + rMax / 10)` such that:
- `closure W.openSet ⊆ D.openSet`,
- `W.openSet ⊆ ⋃ Q ∈ F, ntCone D.openSet α Q`,
- `‖D.bdryMap θ - W.bdryMap θ‖ ≤ s / 8` whenever `D.bdryMap θ ∈ F`,
- every `y ∈ ntCone D.openSet β (D.bdryMap θ)` with `D.bdryMap θ ∈ F` and `s < δ_D(y)` lies in
  `ntCone W.openSet β' (W.bdryMap θ)` with `c_δ * δ_D(y) ≤ δ_W(y) ≤ δ_D(y)`. -/
theorem exists_sawtooth_domain {rMin rMax M β : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) (hβ : 1 ≤ β) :
    ∃ α > 0, ∃ c_δ > 0, ∃ β' ≥ (1 : ℝ),
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {F : Set Euclid3}, IsClosed F → F.Nonempty → F ⊆ frontier D.openSet →
      ∀ {s : ℝ}, 0 < s →
        ∃ W : SmoothStarDomain,
          W.rMin = (7 / 10) * rMin ∧
          W.rMax = rMax ∧
          W.M = M + rMax / 10 ∧
          closure W.openSet ⊆ D.openSet ∧
          W.openSet ⊆ ⋃ Q ∈ F, ntCone D.openSet α Q ∧
          (∀ θ : sphere (0 : Euclid3) 1, D.bdryMap θ ∈ F →
            ‖D.bdryMap θ - W.bdryMap θ‖ ≤ s / 8) ∧
          (∀ θ : sphere (0 : Euclid3) 1, D.bdryMap θ ∈ F →
            ∀ y ∈ ntCone D.openSet β (D.bdryMap θ), s < Metric.infDist y D.openSetᶜ →
              y ∈ W.openSet ∧
              c_δ * Metric.infDist y D.openSetᶜ ≤ Metric.infDist y W.openSetᶜ ∧
              Metric.infDist y W.openSetᶜ ≤ Metric.infDist y D.openSetᶜ ∧
              y ∈ ntCone W.openSet β' (W.bdryMap θ)) := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  set c₀ : ℝ := min (1 / 10 : ℝ) (rMin / (4 * (1 + β) * rMax))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le10 : c₀ ≤ 1 / 10 := min_le_left _ _
  have hc₀_le_rat : c₀ ≤ rMin / (4 * (1 + β) * rMax) := min_le_right _ _
  set L_D : ℝ := Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hLD_pos : 0 < L_D := div_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos hrMin)
  set L_W : ℝ := Real.sqrt (((7 / 10) * rMin) ^ 2 + (M + rMax / 10) ^ 2) / ((7 / 10) * rMin) ^ 2
  have hLW_pos : 0 < L_W := div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  set α : ℝ := max (3 * rMax * L_D + 1) ((rMax + (2 * M + 2 * rMax) / c₀) * L_D + 1)
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set c_δ : ℝ := 2 / (7 * rMax * L_W)
  have hcδ_pos : 0 < c_δ := by positivity
  set β' : ℝ := max 1 ((β + 1) / c_δ)
  have hβ'_ge1 : 1 ≤ β' := le_max_left _ _
  refine ⟨α, hα_pos, c_δ, hcδ_pos, β', hβ'_ge1,
    fun D hDmin hDmax hDM {F} hF_cl hF_ne hF_sub {s} hs ↦ ?_⟩
  have hLD_eq : D.gaugeLipConst = L_D := by rw [D.gaugeLipConst_def, hDmin, hDM]
  set ε : ℝ := min (1 / 10 : ℝ) (s / (32 * rMax))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le10 : ε ≤ 1 / 10 := min_le_left _ _
  have hε_le_s : ε ≤ s / (32 * rMax) := min_le_right _ _
  -- Build a finite `ε`-net `P : Fin N → Euclid3` on `S_F = D.bdryMap ⁻¹' F ⊆ S²`
  let S_F : Set (sphere (0 : Euclid3) 1) := D.bdryMap ⁻¹' F
  have hSF_comp : IsCompact S_F :=
    isCompact_univ.of_isClosed_subset
      (hF_cl.preimage D.continuous_bdryMap) (subset_univ _)
  have hSF_ne : S_F.Nonempty := by
    obtain ⟨Q₀, hQ₀⟩ := hF_ne
    obtain ⟨θ₀, hθ₀⟩ := D.range_bdryMap ▸ hF_sub hQ₀
    exact ⟨θ₀, by simpa [S_F, hθ₀] using hQ₀⟩
  obtain ⟨T_set, hT_sub, hT_fin, hT_cov⟩ := hSF_comp.elim_finite_subcover_image
    (c := fun θ : sphere (0 : Euclid3) 1 ↦ ball θ ε) (fun _ _ ↦ isOpen_ball)
    (fun θ hθ ↦ mem_iUnion₂.mpr ⟨θ, hθ, mem_ball_self hε_pos⟩)
  let T : Finset (sphere (0 : Euclid3) 1) := hT_fin.toFinset
  have hT_ne : T.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := hSF_ne
    obtain ⟨θ₁, hθ₁, _⟩ := mem_iUnion₂.mp (hT_cov hθ₀)
    exact ⟨θ₁, hT_fin.mem_toFinset.mpr hθ₁⟩
  set N : ℕ := T.card
  have hN_pos : 0 < N := Finset.card_pos.mpr hT_ne
  let eT : T ≃ Fin N := T.equivFin
  let P_sph : Fin N → sphere (0 : Euclid3) 1 := fun i ↦ (eT.symm i).1
  let P : Fin N → Euclid3 := fun i ↦ (P_sph i : Euclid3)
  have hP_norm : ∀ i : Fin N, ‖P i‖ = 1 := fun i ↦ mem_sphere_zero_iff_norm.mp (P_sph i).2
  have hP_memF : ∀ i : Fin N, D.bdryMap (P_sph i) ∈ F := fun i ↦
    hT_sub (hT_fin.mem_toFinset.mp (eT.symm i).2)
  have hP_net : ∀ θ : sphere (0 : Euclid3) 1, D.bdryMap θ ∈ F →
      ∃ i : Fin N, ‖(θ : Euclid3) - P i‖ < ε := fun θ hθ ↦ by
    obtain ⟨θ₁, hθ₁, hdist⟩ := mem_iUnion₂.mp (hT_cov hθ)
    refine ⟨eT ⟨θ₁, hT_fin.mem_toFinset.mpr hθ₁⟩, ?_⟩
    have hPeq : P (eT ⟨θ₁, hT_fin.mem_toFinset.mpr hθ₁⟩) = (θ₁ : Euclid3) := by
      simp [P, P_sph]
    rw [hPeq]
    simpa [mem_ball, Subtype.dist_eq, dist_eq_norm] using hdist
  let h : Euclid3 → ℝ := softMinDist P ε
  have hh_lo : ∀ x : Euclid3, ε ≤ h x := fun x ↦ eps_le_softMinDist hN_pos P hε_pos x
  have hh_hi : ∀ x : Euclid3, x ≠ 0 → h x ≤ 22 / 10 := fun x hx ↦ by
    let i₀ : Fin N := ⟨0, hN_pos⟩
    have hle := softMinDist_le_add_two_eps hN_pos P hε_pos i₀ x
    have htri : ‖unitDir x - P i₀‖ ≤ 2 := by
      calc ‖unitDir x - P i₀‖ ≤ ‖unitDir x‖ + ‖P i₀‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_unitDir hx, hP_norm i₀]; norm_num
    linarith
  have hfac_bounds : ∀ x : Euclid3, x ≠ 0 → 7 / 10 ≤ 1 - c₀ * h x ∧ 1 - c₀ * h x ≤ 1 - c₀ * ε :=
    fun x hx ↦ by
      have h1 := hh_lo x
      have h2 := hh_hi x hx
      constructor
      · nlinarith [hc₀_pos, hc₀_le10]
      · nlinarith [hc₀_pos]
  -- Construct the smooth star-shaped sawtooth domain `W`
  let W : SmoothStarDomain :=
    { ρ := fun x ↦ D.ρ x * (1 - c₀ * h x)
      rMin := (7 / 10) * rMin
      rMax := rMax
      M := M + rMax / 10
      hrMin_pos := by positivity
      hrMin_le_rMax := by linarith
      hM_nonneg := by positivity
      hρ_contDiffOn := D.hρ_contDiffOn.mul
        (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_softMinDist hN_pos P hε_pos)))
      hρ_hom := fun t ht x hx ↦ by
        simp only [D.hρ_hom t ht x hx, h, softMinDist_smul P ε ht hx]
      hρ_lo := fun x hx ↦ by
        have h1 : rMin ≤ D.ρ x := hDmin ▸ D.hρ_lo x hx
        have h2 : 7 / 10 ≤ 1 - c₀ * h x := (hfac_bounds x hx).1
        nlinarith [hrMin]
      hρ_hi := fun x hx ↦ by
        have h1 : D.ρ x ≤ rMax := hDmax ▸ D.hρ_hi x hx
        have h2 : 1 - c₀ * h x ≤ 1 := by linarith [(hfac_bounds x hx).2, mul_pos hc₀_pos hε_pos]
        have h3 : 0 ≤ D.ρ x := (D.ρ_pos hx).le
        nlinarith
      hρ_fderiv := fun θ hθ ↦ by
        have hθ0 : θ ≠ 0 := by intro h0; rw [h0, norm_zero] at hθ; norm_num at hθ
        have hdρ : DifferentiableAt ℝ D.ρ θ := D.differentiableAt_ρ hθ0
        have hdh : DifferentiableAt ℝ h θ :=
          ((contDiffOn_softMinDist hN_pos P hε_pos).differentiableOn (by simp) θ hθ0
            ).differentiableAt (isOpen_compl_singleton.mem_nhds hθ0)
        have hdf : DifferentiableAt ℝ (fun x ↦ 1 - c₀ * h x) θ :=
          (differentiableAt_const 1).fun_sub (hdh.const_mul c₀)
        have hf_fd : fderiv ℝ (fun x ↦ 1 - c₀ * h x) θ = (-c₀) • fderiv ℝ h θ := by
          have h1 := (hasFDerivAt_const (1 : ℝ) θ).fun_sub (hdh.hasFDerivAt.const_mul c₀)
          rw [h1.fderiv]
          ext v; simp
        have hprod := (hdρ.hasFDerivAt.fun_mul hdf.hasFDerivAt).fderiv
        rw [hprod, hf_fd]
        have hfb := hfac_bounds θ hθ0
        have h1mc_le : |1 - c₀ * h θ| ≤ 1 := abs_le.mpr ⟨by linarith [hfb.1],
          by linarith [hfb.2, mul_pos hc₀_pos hε_pos]⟩
        have hρ_le : |D.ρ θ| ≤ rMax := by
          rw [abs_of_pos (D.ρ_pos hθ0)]; exact hDmax ▸ D.hρ_hi θ hθ0
        have hDρ_le : ‖fderiv ℝ D.ρ θ‖ ≤ M := hDM ▸ D.hρ_fderiv θ hθ
        have hDh_le : ‖fderiv ℝ h θ‖ ≤ 1 := norm_fderiv_softMinDist_le_one hN_pos P hε_pos hθ
        calc ‖D.ρ θ • ((-c₀) • fderiv ℝ h θ) + (1 - c₀ * h θ) • fderiv ℝ D.ρ θ‖
            ≤ ‖D.ρ θ • ((-c₀) • fderiv ℝ h θ)‖ + ‖(1 - c₀ * h θ) • fderiv ℝ D.ρ θ‖ :=
              norm_add_le _ _
          _ = |D.ρ θ| * (c₀ * ‖fderiv ℝ h θ‖) + |1 - c₀ * h θ| * ‖fderiv ℝ D.ρ θ‖ := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_neg, abs_of_pos hc₀_pos]
          _ ≤ rMax * ((1 / 10) * 1) + 1 * M := by gcongr
          _ = M + rMax / 10 := by ring }
  have hLW_eq : W.gaugeLipConst = L_W := by
    rw [W.gaugeLipConst_def]
  have hW_gauge_rel : ∀ x : Euclid3, x ≠ 0 → D.gauge x = (1 - c₀ * h x) * W.gauge x :=
    fun x hx ↦ by
      have hfac_pos : 0 < 1 - c₀ * h x := by linarith only [(hfac_bounds x hx).1]
      rw [D.gauge_apply, W.gauge_apply]
      change ‖x‖ / D.ρ x = (1 - c₀ * h x) * (‖x‖ / (D.ρ x * (1 - c₀ * h x)))
      field_simp [(D.ρ_pos hx).ne', hfac_pos.ne']
  -- Property 1: `closure W.openSet ⊆ D.openSet`
  have hcl_sub : closure W.openSet ⊆ D.openSet := by
    intro y hy
    rw [W.closure_openSet_eq] at hy
    by_cases hy0 : y = 0
    · subst hy0; exact D.zero_mem_openSet
    · rw [D.mem_openSet_iff, hW_gauge_rel y hy0]
      have h1 : 1 - c₀ * h y ≤ 1 - c₀ * ε := (hfac_bounds y hy0).2
      have h2 : 0 ≤ 1 - c₀ * h y := by linarith only [(hfac_bounds y hy0).1]
      have h3 : W.gauge y ≤ 1 := hy
      have h4 : 0 < c₀ * ε := mul_pos hc₀_pos hε_pos
      nlinarith only [h1, h2, h3, h4]
  -- Property 2: `W.openSet ⊆ ⋃ Q ∈ F, ntCone D.openSet α Q`
  have hW_cones : W.openSet ⊆ ⋃ Q ∈ F, ntCone D.openSet α Q := by
    intro y hy
    have hyD : y ∈ D.openSet := hcl_sub (subset_closure hy)
    by_cases hgy : D.gauge y ≤ 1 / 2
    · obtain ⟨Q₀, hQ₀⟩ := hF_ne
      refine mem_iUnion₂.mpr ⟨Q₀, hQ₀, (mem_ntCone_iff_norm D.openSet α Q₀ y).mpr ⟨hyD, ?_⟩⟩
      have hy_norm : ‖y‖ ≤ rMax / 2 := by
        by_cases hy0 : y = 0
        · subst hy0; rw [norm_zero]; positivity
        · have h1 : ‖y‖ = D.gauge y * D.ρ y := by
            rw [D.gauge_apply, div_mul_cancel₀ _ (D.ρ_ne_zero hy0)]
          have h2 : D.ρ y ≤ rMax := hDmax ▸ D.hρ_hi y hy0
          nlinarith only [h1, h2, hgy, D.ρ_pos hy0]
      have hQ₀_norm : ‖Q₀‖ ≤ rMax := hDmax ▸ D.norm_le_rMax_of_mem_frontier (hF_sub hQ₀)
      have hδ_ge : 1 / (2 * L_D) ≤ Metric.infDist y D.openSetᶜ := by
        have h1 := D.infDist_compl_ge y
        rw [hLD_eq] at h1
        have h2 : (1 / 2 : ℝ) / L_D ≤ (1 - D.gauge y) / L_D :=
          div_le_div_of_nonneg_right (by linarith only [hgy]) hLD_pos.le
        have heq : (1 / 2 : ℝ) / L_D = 1 / (2 * L_D) := by ring
        linarith only [h1, h2, heq]
      have hdist : ‖y - Q₀‖ ≤ (3 / 2) * rMax :=
        (norm_sub_le y Q₀).trans (by linarith only [hy_norm, hQ₀_norm])
      have hα_ge : 3 * rMax * L_D + 1 ≤ α := le_max_left _ _
      have hpos_δ : 0 < Metric.infDist y D.openSetᶜ :=
        lt_of_lt_of_le (by positivity) hδ_ge
      have h3r : (3 / 2) * rMax ≤ (3 * rMax * L_D) * Metric.infDist y D.openSetᶜ := by
        calc (3 / 2) * rMax = (3 * rMax * L_D) * (1 / (2 * L_D)) := by
              field_simp [hLD_pos.ne']
          _ ≤ (3 * rMax * L_D) * Metric.infDist y D.openSetᶜ :=
              mul_le_mul_of_nonneg_left hδ_ge (by positivity)
      nlinarith only [hdist, h3r, hα_ge, hpos_δ]
    · push Not at hgy
      have hy0 : y ≠ 0 := by intro h0; subst h0; simp [D.gauge_apply] at hgy; linarith only [hgy]
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
      let θ_y : sphere (0 : Euclid3) 1 :=
        ⟨unitDir y, mem_sphere_zero_iff_norm.mpr (norm_unitDir hy0)⟩
      obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ
        (fun i : Fin N ↦ ‖unitDir y - P i‖) Finset.univ_nonempty
      have hmin_le_h : ‖unitDir y - P i_min‖ ≤ h y :=
        le_softMinDist_of_forall_le hN_pos P hε_pos fun i ↦
          (hi_min i (Finset.mem_univ i)).trans (softDistTerm_ge_norm P ε i y)
      have hch_lt : c₀ * h y < 1 - D.gauge y := by
        have hWg : W.gauge y < 1 := W.mem_openSet_iff.mp hy
        have hrel := hW_gauge_rel y hy0
        have hfac_pos : 0 < 1 - c₀ * h y := by linarith only [(hfac_bounds y hy0).1]
        nlinarith only [hWg, hrel, hfac_pos]
      have hθ_dist : ‖(θ_y : Euclid3) - (P_sph i_min : Euclid3)‖ < (1 - D.gauge y) / c₀ := by
        rw [lt_div_iff₀ hc₀_pos]
        change ‖unitDir y - P i_min‖ * c₀ < 1 - D.gauge y
        nlinarith only [hmin_le_h, hch_lt, hc₀_pos]
      let Q_min : Euclid3 := D.bdryMap (P_sph i_min)
      refine mem_iUnion₂.mpr
        ⟨Q_min, hP_memF i_min, (mem_ntCone_iff_norm D.openSet α Q_min y).mpr ⟨hyD, ?_⟩⟩
      let Q_y : Euclid3 := D.bdryMap θ_y
      have hQy_dist : ‖y - Q_y‖ ≤ (1 - D.gauge y) * rMax := by
        have hQy_eq : Q_y = D.ρ y • unitDir y := by
          simp only [Q_y, D.bdryMap_apply, θ_y, unitDir_def]
          rw [D.hρ_hom ‖y‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hy0)) y hy0]
        have hy_eq : y = (D.gauge y * D.ρ y) • unitDir y := by
          rw [D.gauge_apply, div_mul_cancel₀ _ (D.ρ_ne_zero hy0), unitDir_def, smul_smul,
            mul_inv_cancel₀ (norm_pos_iff.mpr hy0).ne', one_smul]
        have hsub : y - Q_y = (-(1 - D.gauge y) * D.ρ y) • unitDir y := by
          conv_lhs => rw [hy_eq, hQy_eq]
          rw [← sub_smul]; congr 1; ring
        have h1mg_nn : 0 ≤ 1 - D.gauge y := by linarith only [D.mem_openSet_iff.mp hyD]
        rw [hsub, norm_smul, norm_unitDir hy0, mul_one, Real.norm_eq_abs,
          show -(1 - D.gauge y) * D.ρ y = -((1 - D.gauge y) * D.ρ y) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg h1mg_nn (D.ρ_pos hy0).le)]
        exact mul_le_mul_of_nonneg_left (hDmax ▸ D.hρ_hi y hy0) h1mg_nn
      have hQQ_dist : ‖Q_y - Q_min‖ ≤ ((2 * M + 2 * rMax) / c₀) * (1 - D.gauge y) := by
        have hup := D.bdryMap_dist_upper θ_y (P_sph i_min)
        rw [hDM, hDmax] at hup
        calc ‖Q_y - Q_min‖ ≤ (2 * M + 2 * rMax) * ‖(θ_y : Euclid3) - (P_sph i_min : Euclid3)‖ := hup
          _ ≤ (2 * M + 2 * rMax) * ((1 - D.gauge y) / c₀) :=
              mul_le_mul_of_nonneg_left hθ_dist.le (by positivity)
          _ = ((2 * M + 2 * rMax) / c₀) * (1 - D.gauge y) := by ring
      have htri : ‖y - Q_min‖ ≤ ‖y - Q_y‖ + ‖Q_y - Q_min‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - Q_y) (Q_y - Q_min)
      have h1mg_le : 1 - D.gauge y ≤ L_D * Metric.infDist y D.openSetᶜ := by
        have h1 := D.infDist_compl_ge y
        rw [hLD_eq, div_le_iff₀ hLD_pos] at h1
        linarith only [h1]
      have hδ_pos : 0 < Metric.infDist y D.openSetᶜ := by
        have h1 := D.infDist_compl_ge y
        have h2 : 0 < 1 - D.gauge y := by linarith only [D.mem_openSet_iff.mp hyD]
        exact lt_of_lt_of_le (div_pos h2 D.gaugeLipConst_pos) h1
      have hα_ge : (rMax + (2 * M + 2 * rMax) / c₀) * L_D + 1 ≤ α := le_max_right _ _
      calc ‖y - Q_min‖ ≤ (rMax + (2 * M + 2 * rMax) / c₀) * (1 - D.gauge y) := by
            linarith only [htri, hQy_dist, hQQ_dist]
        _ ≤ (rMax + (2 * M + 2 * rMax) / c₀) * (L_D * Metric.infDist y D.openSetᶜ) :=
            mul_le_mul_of_nonneg_left h1mg_le (by positivity)
        _ = ((rMax + (2 * M + 2 * rMax) / c₀) * L_D) * Metric.infDist y D.openSetᶜ := by ring
        _ < α * Metric.infDist y D.openSetᶜ := by nlinarith only [hα_ge, hδ_pos]
  -- Property 3: boundary shift bound `‖D.bdryMap θ - W.bdryMap θ‖ ≤ s / 8` for `D.bdryMap θ ∈ F`
  have hshift : ∀ θ : sphere (0 : Euclid3) 1, D.bdryMap θ ∈ F →
      ‖D.bdryMap θ - W.bdryMap θ‖ ≤ s / 8 := fun θ hθ ↦ by
    have hθ_norm : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hθ0 : (θ : Euclid3) ≠ 0 := by intro h0; rw [h0, norm_zero] at hθ_norm; norm_num at hθ_norm
    obtain ⟨i₀, hi₀⟩ := hP_net θ hθ
    have hh_le : h (θ : Euclid3) ≤ 3 * ε := by
      have h1 := softMinDist_le_add_two_eps hN_pos P hε_pos i₀ (θ : Euclid3)
      rw [unitDir_of_norm_one hθ_norm] at h1
      linarith only [h1, hi₀]
    have hsub : D.bdryMap θ - W.bdryMap θ = (c₀ * D.ρ θ * h θ) • (θ : Euclid3) := by
      rw [D.bdryMap_apply, W.bdryMap_apply]
      change D.ρ θ • (θ : Euclid3) - (D.ρ θ * (1 - c₀ * h θ)) • (θ : Euclid3) =
        (c₀ * D.ρ θ * h θ) • (θ : Euclid3)
      rw [← sub_smul]; congr 1; ring
    have hh_nn : 0 ≤ h θ := hε_pos.le.trans (hh_lo θ)
    have hρ_nn : 0 ≤ D.ρ θ := (D.ρ_pos hθ0).le
    rw [hsub, norm_smul, hθ_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg hc₀_pos.le hρ_nn) hh_nn)]
    have hρ_le : D.ρ θ ≤ rMax := hDmax ▸ D.hρ_hi θ hθ0
    have hεr : 32 * rMax * ε ≤ s := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * rMax)).mp hε_le_s
      linarith only [h1]
    calc c₀ * D.ρ θ * h θ ≤ (1 / 10) * rMax * (3 * ε) := by
          gcongr
      _ = (3 / 10) * (rMax * ε) := by ring
      _ ≤ s / 8 := by nlinarith only [hεr, hrMax, hε_pos]
  -- Property 4: truncated cone inclusion & distance comparability
  have htrunc : ∀ θ : sphere (0 : Euclid3) 1, D.bdryMap θ ∈ F →
      ∀ y ∈ ntCone D.openSet β (D.bdryMap θ), s < Metric.infDist y D.openSetᶜ →
        y ∈ W.openSet ∧
        c_δ * Metric.infDist y D.openSetᶜ ≤ Metric.infDist y W.openSetᶜ ∧
        Metric.infDist y W.openSetᶜ ≤ Metric.infDist y D.openSetᶜ ∧
        y ∈ ntCone W.openSet β' (W.bdryMap θ) := fun θ hθ y hy hy_s ↦ by
    have hy_mem := (mem_ntCone_iff_norm D.openSet β (D.bdryMap θ) y).mp hy
    have hyD : y ∈ D.openSet := hy_mem.1
    have hy_cone : ‖y - D.bdryMap θ‖ < β * Metric.infDist y D.openSetᶜ := hy_mem.2
    have h1mg_W : (2 / 7 : ℝ) * (1 - D.gauge y) ≤ 1 - W.gauge y := by
      by_cases hgy : D.gauge y ≤ 1 / 2
      · by_cases hy0 : y = 0
        · subst hy0; simp [D.gauge_apply, W.gauge_apply]; norm_num
        · have hfac : 7 / 10 ≤ 1 - c₀ * h y := (hfac_bounds y hy0).1
          have hWg : W.gauge y ≤ 5 / 7 := by
            have hrel := hW_gauge_rel y hy0
            nlinarith only [hfac, hrel, hgy, W.gauge_nonneg y]
          linarith only [hWg, D.gauge_nonneg y]
      · push Not at hgy
        have hy0 : y ≠ 0 := by intro h0; subst h0; simp [D.gauge_apply] at hgy; linarith only [hgy]
        let θ_y : sphere (0 : Euclid3) 1 :=
          ⟨unitDir y, mem_sphere_zero_iff_norm.mpr (norm_unitDir hy0)⟩
        let Q_y : Euclid3 := D.bdryMap θ_y
        have h1mg_pos : 0 < 1 - D.gauge y := by linarith only [D.mem_openSet_iff.mp hyD]
        have hδ_le : Metric.infDist y D.openSetᶜ ≤ (1 - D.gauge y) * rMax :=
          hDmax ▸ D.infDist_compl_le hyD
        have hQy_dist : ‖y - Q_y‖ ≤ (1 - D.gauge y) * rMax := by
          have hQy_eq : Q_y = D.ρ y • unitDir y := by
            simp only [Q_y, D.bdryMap_apply, θ_y, unitDir_def]
            rw [D.hρ_hom ‖y‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hy0)) y hy0]
          have hy_eq : y = (D.gauge y * D.ρ y) • unitDir y := by
            rw [D.gauge_apply, div_mul_cancel₀ _ (D.ρ_ne_zero hy0), unitDir_def, smul_smul,
              mul_inv_cancel₀ (norm_pos_iff.mpr hy0).ne', one_smul]
          have hsub : y - Q_y = (-(1 - D.gauge y) * D.ρ y) • unitDir y := by
            conv_lhs => rw [hy_eq, hQy_eq]
            rw [← sub_smul]; congr 1; ring
          rw [hsub, norm_smul, norm_unitDir hy0, mul_one, Real.norm_eq_abs,
            show -(1 - D.gauge y) * D.ρ y = -((1 - D.gauge y) * D.ρ y) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg h1mg_pos.le (D.ρ_pos hy0).le)]
          exact mul_le_mul_of_nonneg_left (hDmax ▸ D.hρ_hi y hy0) h1mg_pos.le
        have hQQ_le : ‖Q_y - D.bdryMap θ‖ ≤ (1 + β) * (1 - D.gauge y) * rMax := by
          have htri : ‖Q_y - D.bdryMap θ‖ ≤ ‖Q_y - y‖ + ‖y - D.bdryMap θ‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (Q_y - y) (y - D.bdryMap θ)
          rw [norm_sub_rev Q_y y] at htri
          have h2 : ‖y - D.bdryMap θ‖ ≤ β * ((1 - D.gauge y) * rMax) :=
            hy_cone.le.trans (mul_le_mul_of_nonneg_left hδ_le (by linarith only [hβ]))
          linarith only [htri, hQy_dist, h2]
        have hθ_diff : ‖unitDir y - (θ : Euclid3)‖ ≤ ((1 + β) * rMax / rMin) * (1 - D.gauge y) := by
          have hlo := D.bdryMap_dist_lower θ_y θ
          rw [hDmin] at hlo
          have h1 : rMin * ‖unitDir y - (θ : Euclid3)‖ ≤ (1 + β) * (1 - D.gauge y) * rMax :=
            hlo.trans hQQ_le
          rw [show ((1 + β) * rMax / rMin) * (1 - D.gauge y) =
            ((1 + β) * (1 - D.gauge y) * rMax) / rMin by ring, le_div_iff₀ hrMin]
          linarith only [h1]
        obtain ⟨i₀, hi₀⟩ := hP_net θ hθ
        have hh_le : h y ≤ ((1 + β) * rMax / rMin) * (1 - D.gauge y) + 3 * ε := by
          have h1 := softMinDist_le_add_two_eps hN_pos P hε_pos i₀ y
          have htri : ‖unitDir y - P i₀‖ ≤
              ‖unitDir y - (θ : Euclid3)‖ + ‖(θ : Euclid3) - P i₀‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (unitDir y - (θ : Euclid3))
              ((θ : Euclid3) - P i₀)
          linarith only [h1, htri, hθ_diff, hi₀]
        have hc₀_mul1 : c₀ * ((1 + β) * rMax / rMin) ≤ 1 / 4 := by
          have h1 := mul_le_mul_of_nonneg_right hc₀_le_rat
            (by positivity : 0 ≤ (1 + β) * rMax / rMin)
          have heq : rMin / (4 * (1 + β) * rMax) * ((1 + β) * rMax / rMin) = 1 / 4 := by
            field_simp [hrMin.ne', hrMax.ne', show (1 + β) ≠ 0 by linarith only [hβ]]
          linarith only [h1, heq]
        have hc₀_mul2 : 3 * c₀ * ε ≤ (1 / 4) * (1 - D.gauge y) := by
          have h1 : 32 * rMax * ε ≤ s := by
            have h0 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * rMax)).mp hε_le_s
            linarith only [h0]
          have h2 : 32 * rMax * ε ≤ (1 - D.gauge y) * rMax := by linarith only [h1, hy_s, hδ_le]
          have h3 : 32 * ε ≤ 1 - D.gauge y := le_of_mul_le_mul_right (by linarith only [h2]) hrMax
          nlinarith only [h3, hc₀_pos, hc₀_le10, hε_pos]
        have hch_le : c₀ * h y ≤ (1 / 2) * (1 - D.gauge y) := by
          have h1 := mul_le_mul_of_nonneg_left hh_le hc₀_pos.le
          have h2 : c₀ * ((1 + β) * rMax / rMin) * (1 - D.gauge y) ≤ (1 / 4) * (1 - D.gauge y) :=
            mul_le_mul_of_nonneg_right hc₀_mul1 h1mg_pos.le
          linarith only [h1, h2, hc₀_mul2]
        have hfac_le1 : 1 - c₀ * h y ≤ 1 := by
          have h0 := (hfac_bounds y hy0).2
          have h1 := mul_pos hc₀_pos hε_pos
          linarith only [h0, h1]
        have hfac_pos : 0 < 1 - c₀ * h y := by linarith only [(hfac_bounds y hy0).1]
        have hrel := hW_gauge_rel y hy0
        have h1 : (1 - c₀ * h y) * (1 - W.gauge y) = (1 - D.gauge y) - c₀ * h y := by
          linarith only [hrel]
        have h2 : (1 / 2) * (1 - D.gauge y) ≤ (1 - c₀ * h y) * (1 - W.gauge y) := by
          linarith only [h1, hch_le]
        have hWnn : 0 ≤ 1 - W.gauge y := by nlinarith only [h2, h1mg_pos, hfac_pos]
        have h3 : (1 / 2) * (1 - D.gauge y) ≤ 1 - W.gauge y := by
          nlinarith only [h2, hfac_le1, hWnn]
        linarith only [h3, h1mg_pos]
    have hyW : y ∈ W.openSet := by
      rw [W.mem_openSet_iff]
      have h1mg_pos : 0 < 1 - D.gauge y := by linarith only [D.mem_openSet_iff.mp hyD]
      linarith only [h1mg_W, h1mg_pos]
    have hδW_ge : c_δ * Metric.infDist y D.openSetᶜ ≤ Metric.infDist y W.openSetᶜ := by
      have h1 := W.infDist_compl_ge y
      rw [hLW_eq] at h1
      have h2 : Metric.infDist y D.openSetᶜ ≤ (1 - D.gauge y) * rMax :=
        hDmax ▸ D.infDist_compl_le hyD
      calc c_δ * Metric.infDist y D.openSetᶜ
          ≤ c_δ * ((1 - D.gauge y) * rMax) := mul_le_mul_of_nonneg_left h2 hcδ_pos.le
        _ = (2 / 7 : ℝ) * (1 - D.gauge y) / L_W := by
            dsimp only [c_δ]; field_simp [hrMax.ne', hLW_pos.ne']
        _ ≤ (1 - W.gauge y) / L_W := div_le_div_of_nonneg_right h1mg_W hLW_pos.le
        _ ≤ Metric.infDist y W.openSetᶜ := h1
    have hδW_le : Metric.infDist y W.openSetᶜ ≤ Metric.infDist y D.openSetᶜ := by
      refine Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr
        (subset_closure.trans hcl_sub)) ?_
      exact ⟨D.bdryMap θ, (D.isOpen_openSet.frontier_eq ▸ D.bdryMap_mem_frontier θ).2⟩
    have hyW_cone : y ∈ ntCone W.openSet β' (W.bdryMap θ) := by
      rw [mem_ntCone_iff_norm]
      refine ⟨hyW, ?_⟩
      have htri : ‖y - W.bdryMap θ‖ ≤ ‖y - D.bdryMap θ‖ + ‖D.bdryMap θ - W.bdryMap θ‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - D.bdryMap θ) (D.bdryMap θ - W.bdryMap θ)
      have hsh := hshift θ hθ
      have hβ'_ge : (β + 1) / c_δ ≤ β' := le_max_right _ _
      have hδD_pos : 0 < Metric.infDist y D.openSetᶜ := hs.trans hy_s
      calc ‖y - W.bdryMap θ‖ ≤ ‖y - D.bdryMap θ‖ + s / 8 := by linarith only [htri, hsh]
        _ < (β + 1) * Metric.infDist y D.openSetᶜ := by linarith only [hy_cone, hy_s, hs]
        _ = ((β + 1) / c_δ) * (c_δ * Metric.infDist y D.openSetᶜ) := by
            field_simp [hcδ_pos.ne']
        _ ≤ β' * Metric.infDist y W.openSetᶜ :=
            mul_le_mul hβ'_ge hδW_ge (mul_pos hcδ_pos hδD_pos).le (by linarith only [hβ'_ge1])
    exact ⟨hyW, hδW_ge, hδW_le, hyW_cone⟩
  exact ⟨W, rfl, rfl, rfl, hcl_sub, hW_cones, hshift, htrunc⟩


end

end MeasureTheory
