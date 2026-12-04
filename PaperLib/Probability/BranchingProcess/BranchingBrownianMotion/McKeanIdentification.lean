module

public import PaperLib.Probability.BranchingProcess.BranchingBrownianMotion.Asymptotics
public import PaperLib.Probability.BranchingProcess.BranchingBrownianMotion.KilledResolvent
public import PaperLib.Probability.BranchingProcess.BranchingBrownianMotion.StationaryUniqueness

/-!
# McKean Identification of Branching Brownian Motion Non-Hitting Probabilities

Connects the probabilistic branching Brownian motion non-hitting probability
`PaperLib.ProbabilityTheory.bbmNeverReachProb` (`Process.lean`, `Asymptotics.lean`) with the killed
half-line Brownian resolvent (`KilledResolvent.lean`) and the half-line stationary McKean–KPP
uniqueness and minimality theory (`StationaryODE.lean`, `StationaryUniqueness.lean`):

1. **Resolvent integral identity and classical McKean–KPP ODE**:
   `bbmNeverReachProb_eq_killedHalfLineGreen_integral` and
   `isHalfLineStationarySol_bbmNeverReachProb` show that for every offspring probability measure
   `μ` on `ℕ` and branching rate `lam > 0`,
   $p_{\mu, \lambda}(x) = \mathbb{P}^{\{x\}}(\text{no particle reaches } 0)$ satisfies the killed
   resolvent equation
   $$p_{\mu,\lambda}(x) = \int_0^\infty G_\lambda(x, y)\,G_\mu(p_{\mu,\lambda}(y))\,\mathrm{d}y$$
   and hence is a classical `C²` half-line stationary solution of
   $$0 = \frac{1}{2} u''(x) + \lambda\bigl(G_\mu(u(x)) - u(x)\bigr) \qquad (x \ge 0)$$
   with $u(0) = 0$ and $0 \le u(x) \le 1$.
2. **Probabilistic polynomial generating functions**:
   `polyOffspringMeasure` associates to every `IsProbabilisticGenPoly G` its canonical offspring
   probability measure on `ℕ` whose generating function equals `G.eval`, identifying
   `bbmNeverReachProb (polyOffspringMeasure G) lam` as the unique `[0, 1]`-valued solution
   vanishing at `0` and the least non-negative solution on `[0, ∞)`.
3. **Critical binary closed form**:
   `bbmNeverReachProb_binary_eq_binaryExplicitSol` identifies
   $p_{\pi_{1/2, 0, 1/2}, \lambda}(x) = 1 - (\sqrt{\lambda/6}\,x + 1)^{-2}$ for all $x \ge 0$.

## Main declarations

* `PaperLib.ProbabilityTheory.bbmNeverReachProb_eq_killedHalfLineGreen_integral`,
  `PaperLib.ProbabilityTheory.isHalfLineStationarySol_bbmNeverReachProb`,
  `PaperLib.ProbabilityTheory.isBundledHalfLineStationarySol_bbmNeverReachProb`.
* `PaperLib.ProbabilityTheory.polyOffspringMeasure`,
  `PaperLib.ProbabilityTheory.polyOffspringMeasure_def`,
  `PaperLib.ProbabilityTheory.polyOffspringMeasure_eq_sum_range`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_polyOffspringMeasure`,
  `PaperLib.ProbabilityTheory.integral_polyOffspringMeasure`,
  `PaperLib.ProbabilityTheory.pgf_id_polyOffspringMeasure_eq_eval`,
  `PaperLib.ProbabilityTheory.isHalfLineStationarySol_bbmNeverReachProb_polyOffspringMeasure`,
  `PaperLib.ProbabilityTheory.eqOn_bbmNeverReachProb_polyOffspringMeasure_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.bbmNeverReachProb_polyOffspringMeasure_le_of_nonneg`.
* `PaperLib.ProbabilityTheory.bbmNeverReachProb_binary_eq_binaryExplicitSol`,
  `PaperLib.ProbabilityTheory.bbmNeverReachProb_binary_le_of_nonneg`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Resolvent Integral Identity and Stationary McKean–KPP Equation -/

section GeneralOffspringIdentification

private lemma continuousOn_pgf_id_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ContinuousOn (TauCeti.Probability.pgf id μ) (Icc 0 1) := by
  have hfun : TauCeti.Probability.pgf id μ = fun s : ℝ ↦ ∫ k : ℕ, s ^ (id k) ∂μ := by
    ext s
    exact TauCeti.Probability.pgf_def id μ s
  rw [hfun]
  refine continuousOn_of_dominated (bound := fun _ : ℕ ↦ (1 : ℝ))
    (fun s _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    (fun s hs ↦ Eventually.of_forall fun k ↦ ?_)
    (integrable_const (1 : ℝ))
    (Eventually.of_forall fun k ↦ (continuous_pow (id k)).continuousOn)
  simpa only [Real.norm_eq_abs, abs_pow, id_eq] using
    pow_le_one₀ (abs_nonneg s) (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)

/-- Killed half-line resolvent integral equation for `PaperLib.ProbabilityTheory.bbmNeverReachProb`:
for every offspring probability measure `μ` on `ℕ`, `lam > 0`, and `x > 0`,
`bbmNeverReachProb μ lam x = ∫ y in Ioi 0, killedHalfLineGreen lam x y *
pgf id μ (bbmNeverReachProb μ lam y)`. -/
theorem bbmNeverReachProb_eq_killedHalfLineGreen_integral (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    bbmNeverReachProb μ lam x =
      ∫ y in Ioi 0, killedHalfLineGreen lam x y *
        TauCeti.Probability.pgf id μ (bbmNeverReachProb μ lam y) := by
  rw [bbmNeverReachProb_eq_root_integral μ hlam hx]
  let g_ext : ℝ → ℝ := fun u ↦ TauCeti.Probability.pgf id μ (Set.projIcc 0 1 zero_le_one u)
  have hg_ext_cont : Continuous g_ext :=
    (continuousOn_pgf_id_Icc μ).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc)
      fun u ↦ (Set.projIcc 0 1 zero_le_one u).2
  have hcomp_eq : (fun y ↦ TauCeti.Probability.pgf id μ (bbmNeverReachProb μ lam y)) =
      g_ext ∘ bbmNeverReachProb μ lam := by
    ext y
    dsimp [g_ext]
    rw [Set.projIcc_of_mem zero_le_one (bbmNeverReachProb_mem_Icc μ hlam y)]
  have hm : Measurable fun y ↦ TauCeti.Probability.pgf id μ (bbmNeverReachProb μ lam y) := by
    rw [hcomp_eq]
    exact hg_ext_cont.measurable.comp (measurable_bbmNeverReachProb μ hlam)
  have hbdd : ∃ C : ℝ, ∀ y > 0,
      |TauCeti.Probability.pgf id μ (bbmNeverReachProb μ lam y)| ≤ C := by
    refine ⟨1, fun y _ ↦ ?_⟩
    have hmem := bbmNeverReachProb_mem_Icc μ hlam y
    exact abs_pgf_le_one μ (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩)
  exact integral_exp_prod_wiener_avoid_runningMax hlam hx hm hbdd

/-- For every offspring probability measure `μ` on `ℕ` and branching rate `lam > 0`,
`bbmNeverReachProb μ lam` is a classical `C²` half-line stationary solution of
`0 = (1/2) u''(x) + lam * (G_μ(u(x)) - u(x))` on `[0, ∞)`. -/
theorem isHalfLineStationarySol_bbmNeverReachProb (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    IsHalfLineStationarySol lam (TauCeti.Probability.pgf id μ) (bbmNeverReachProb μ lam) :=
  (isHalfLineStationarySol_iff lam (TauCeti.Probability.pgf id μ) (bbmNeverReachProb μ lam)).mpr <|
    contDiffOn_and_stationary_ode_of_green_integral hlam
      (bbmNeverReachProb_zero μ lam)
      (measurable_bbmNeverReachProb μ hlam)
      (fun y _ ↦ bbmNeverReachProb_mem_Icc μ hlam y)
      (continuousOn_pgf_id_Icc μ)
      (fun _ hx ↦ bbmNeverReachProb_eq_killedHalfLineGreen_integral μ hlam hx)

/-- Bundled `C(Ici (0 : ℝ), ℝ)` version of `isHalfLineStationarySol_bbmNeverReachProb`. -/
theorem isBundledHalfLineStationarySol_bbmNeverReachProb (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    let hu_cont : ContinuousOn (bbmNeverReachProb μ lam) (Ici 0) :=
      ((isHalfLineStationarySol_iff ..).mp
        (isHalfLineStationarySol_bbmNeverReachProb μ hlam)).1.continuousOn
    IsBundledHalfLineStationarySol lam (TauCeti.Probability.pgf id μ)
      ⟨(Ici (0 : ℝ)).domRestrict (bbmNeverReachProb μ lam), hu_cont.domRestrict⟩ := by
  intro hu_cont
  exact (isBundledHalfLineStationarySol_mk_iff hu_cont).mpr
    (isHalfLineStationarySol_bbmNeverReachProb μ hlam)

end GeneralOffspringIdentification

/-! ### 2. Polynomial Generating Functions and Global Uniqueness / Minimality -/

section PolynomialIdentification

private lemma finset_sum_measure_apply (S : Finset ℕ) (f : ℕ → Measure ℕ) (s : Set ℕ) :
    (∑ n ∈ S, f n) s = ∑ n ∈ S, f n s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert n S hn ih => simp [Finset.sum_insert hn, ih]

/-- Canonical offspring measure on `ℕ` associated with a polynomial `G : Polynomial ℝ`:
`∑' n, ENNReal.ofReal (G.coeff n) • Measure.dirac n`. -/
def polyOffspringMeasure (G : Polynomial ℝ) : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (G.coeff n) • Measure.dirac n

/-- Definitional expansion of `PaperLib.ProbabilityTheory.polyOffspringMeasure`. -/
theorem polyOffspringMeasure_def (G : Polynomial ℝ) :
    polyOffspringMeasure G =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal (G.coeff n) • Measure.dirac n := by
  rfl

/-- Finite-sum representation of `PaperLib.ProbabilityTheory.polyOffspringMeasure`. -/
theorem polyOffspringMeasure_eq_sum_range (G : Polynomial ℝ) :
    polyOffspringMeasure G =
      ∑ n ∈ Finset.range (G.natDegree + 1), ENNReal.ofReal (G.coeff n) • Measure.dirac n := by
  ext s hs
  rw [polyOffspringMeasure_def, Measure.sum_apply _ hs, finset_sum_measure_apply]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn)]
  simp

/-- When `G` is a probabilistic generating polynomial, `polyOffspringMeasure G` is a probability
measure on `ℕ`. -/
theorem isProbabilityMeasure_polyOffspringMeasure {G : Polynomial ℝ}
    (hG : IsProbabilisticGenPoly G) :
    IsProbabilityMeasure (polyOffspringMeasure G) where
  measure_univ := by
    have hG' := (isProbabilisticGenPoly_iff G).mp hG
    rw [polyOffspringMeasure_eq_sum_range, finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hG'.1 n)]
    have hsum : ∑ n ∈ Finset.range (G.natDegree + 1), G.coeff n = 1 := by
      have h1 := hG'.2
      rw [Polynomial.eval_eq_sum_range] at h1
      simpa using h1
    rw [hsum, ENNReal.ofReal_one]

/-- Bochner integration against `polyOffspringMeasure G` reduces to a finite weighted sum over
`Finset.range (G.natDegree + 1)`. -/
theorem integral_polyOffspringMeasure {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    (f : ℕ → ℝ) :
    (∫ k : ℕ, f k ∂polyOffspringMeasure G) =
      ∑ n ∈ Finset.range (G.natDegree + 1), G.coeff n * f n := by
  have hG' := (isProbabilisticGenPoly_iff G).mp hG
  rw [polyOffspringMeasure_eq_sum_range]
  have hint : ∀ S : Finset ℕ,
      (∫ k : ℕ, f k ∂∑ n ∈ S, ENNReal.ofReal (G.coeff n) • Measure.dirac n) =
        ∑ n ∈ S, G.coeff n * f n ∧
      Integrable f (∑ n ∈ S, ENNReal.ofReal (G.coeff n) • Measure.dirac n) := by
    intro S
    classical
    refine Finset.induction_on S ?_ ?_
    · simp
    · intro n S hn ⟨ih_int, ih_integrable⟩
      have hn_integrable : Integrable f (ENNReal.ofReal (G.coeff n) • Measure.dirac n) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [Finset.sum_insert hn, Finset.sum_insert hn]
      refine ⟨?_, hn_integrable.add_measure ih_integrable⟩
      rw [integral_add_measure hn_integrable ih_integrable, integral_smul_measure,
        integral_dirac, ih_int]
      simp [ENNReal.toReal_ofReal (hG'.1 n)]
  exact (hint _).1

/-- The univariate probability generating function of `polyOffspringMeasure G` coincides with
`G.eval` on all of `ℝ` whenever `G` is a probabilistic generating polynomial. -/
theorem pgf_id_polyOffspringMeasure_eq_eval {G : Polynomial ℝ}
    (hG : IsProbabilisticGenPoly G) (s : ℝ) :
    TauCeti.Probability.pgf id (polyOffspringMeasure G) s = G.eval s := by
  rw [TauCeti.Probability.pgf_def, integral_polyOffspringMeasure hG, Polynomial.eval_eq_sum_range]
  simp

/-- For every probabilistic generating polynomial `G` and `lam > 0`, the branching Brownian motion
non-hitting probability `bbmNeverReachProb (polyOffspringMeasure G) lam` solves the half-line
stationary McKean–KPP equation `0 = (1/2) u'' + lam * (G(u) - u)` on `[0, ∞)`. -/
theorem isHalfLineStationarySol_bbmNeverReachProb_polyOffspringMeasure {G : Polynomial ℝ}
    (hG : IsProbabilisticGenPoly G) {lam : ℝ} (hlam : 0 < lam) :
    IsHalfLineStationarySol lam (fun s ↦ G.eval s)
      (bbmNeverReachProb (polyOffspringMeasure G) lam) := by
  have : IsProbabilityMeasure (polyOffspringMeasure G) :=
    isProbabilityMeasure_polyOffspringMeasure hG
  have hsol := isHalfLineStationarySol_bbmNeverReachProb (polyOffspringMeasure G) hlam
  have hpgf : TauCeti.Probability.pgf id (polyOffspringMeasure G) = fun s ↦ G.eval s := by
    ext s
    exact pgf_id_polyOffspringMeasure_eq_eval hG s
  rwa [hpgf] at hsol

/-- Global uniqueness in `[0, 1]`: every `[0, 1]`-valued classical half-line stationary solution
of `0 = (1/2) u'' + lam * (G(u) - u)` vanishing at `0` coincides on `[0, ∞)` with
`bbmNeverReachProb (polyOffspringMeasure G) lam`. -/
theorem eqOn_bbmNeverReachProb_polyOffspringMeasure_of_mem_Icc {G : Polynomial ℝ}
    (hG : IsProbabilisticGenPoly G) {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : IsHalfLineStationarySol lam (fun s ↦ G.eval s) u)
    (hu0 : u 0 = 0) (hu_mem : ∀ x ∈ Ici (0 : ℝ), u x ∈ Icc 0 1) :
    EqOn u (bbmNeverReachProb (polyOffspringMeasure G) lam) (Ici 0) := by
  have : IsProbabilityMeasure (polyOffspringMeasure G) :=
    isProbabilityMeasure_polyOffspringMeasure hG
  exact eqOn_of_mem_Icc_isHalfLineStationarySol hlam hG
    hu (isHalfLineStationarySol_bbmNeverReachProb_polyOffspringMeasure hG hlam)
    hu0 (bbmNeverReachProb_zero (polyOffspringMeasure G) lam)
    hu_mem (fun _ _ ↦ bbmNeverReachProb_mem_Icc (polyOffspringMeasure G) hlam _)

/-- Global minimality among non-negative solutions: for every probabilistic generating polynomial
`G` and `lam > 0`, `bbmNeverReachProb (polyOffspringMeasure G) lam` is pointwise dominated on
`[0, ∞)` by every non-negative classical half-line stationary solution. -/
theorem bbmNeverReachProb_polyOffspringMeasure_le_of_nonneg {G : Polynomial ℝ}
    (hG : IsProbabilisticGenPoly G) {lam : ℝ} (hlam : 0 < lam) {v : ℝ → ℝ}
    (hv : IsHalfLineStationarySol lam (fun s ↦ G.eval s) v)
    (hv_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ v x) :
    ∀ x ∈ Ici (0 : ℝ), bbmNeverReachProb (polyOffspringMeasure G) lam x ≤ v x := by
  have : IsProbabilityMeasure (polyOffspringMeasure G) :=
    isProbabilityMeasure_polyOffspringMeasure hG
  exact le_of_nonneg_isHalfLineStationarySol hlam hG
    (isHalfLineStationarySol_bbmNeverReachProb_polyOffspringMeasure hG hlam)
    (bbmNeverReachProb_zero (polyOffspringMeasure G) lam)
    (fun _ _ ↦ bbmNeverReachProb_mem_Icc (polyOffspringMeasure G) hlam _)
    hv hv_nonneg

end PolynomialIdentification

/-! ### 3. Critical Binary Closed-Form Identification -/

section BinaryIdentification

/-- For critical binary branching (`p₀ = 1/2, p₁ = 0, p₂ = 1/2`) at rate `lam > 0`, the
non-hitting probability `bbmNeverReachProb (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) lam` equals
`binaryExplicitSol lam` on `[0, ∞)`. -/
theorem bbmNeverReachProb_binary_eq_binaryExplicitSol {lam : ℝ} (hlam : 0 < lam) :
    EqOn (bbmNeverReachProb (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) lam)
      (binaryExplicitSol lam) (Ici 0) := by
  have : IsProbabilityMeasure (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hsol := isHalfLineStationarySol_bbmNeverReachProb
    (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) hlam
  have hpgf : TauCeti.Probability.pgf id (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) =
      fun s ↦ (1 + s ^ 2) / 2 := by
    ext s
    rw [pgf_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)]
    ring
  rw [hpgf] at hsol
  exact binaryExplicitSol_eqOn_of_mem_Icc hlam hsol
    (bbmNeverReachProb_zero (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) lam)
    (fun _ _ ↦ bbmNeverReachProb_mem_Icc (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) hlam _)

/-- Global minimality of `bbmNeverReachProb (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) lam` among
all non-negative classical half-line stationary solutions of
`0 = (1/2) u'' + lam * ((1 + u^2)/2 - u)`. -/
theorem bbmNeverReachProb_binary_le_of_nonneg {lam : ℝ} (hlam : 0 < lam) {v : ℝ → ℝ}
    (hv : IsHalfLineStationarySol lam (fun s ↦ (1 + s ^ 2) / 2) v)
    (hv_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ v x) :
    ∀ x ∈ Ici (0 : ℝ),
      bbmNeverReachProb (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) lam x ≤ v x := by
  intro x hx
  rw [bbmNeverReachProb_binary_eq_binaryExplicitSol hlam hx]
  exact binaryExplicitSol_le_of_nonneg hlam hv hv_nonneg x hx

end BinaryIdentification

end PaperLib.ProbabilityTheory
