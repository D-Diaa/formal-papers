module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.CurvePairing
public import PaperLib.MeasureTheory.Geometric.MetricCurrent.Mass
import Mathlib.Tactic.Positivity

/-!
# Curve One-Currents, Full-Mass Locus $\Theta_{\mathrm{M}}(E)$, and the Unit-Square Loop

This module embeds arc-length parametrized curves $\gamma \in \Theta(E)$ into
`PaperLib.MeasureTheory.MetricCurrent1 E` via
`PaperLib.MeasureTheory.ArcLengthCurve.toMetricCurrent1`, proves the boundary formula
$\partial \llbracket \gamma \rrbracket(f) = f(e(\gamma)) - f(b(\gamma))$ and the characterization
$\partial \llbracket \gamma \rrbracket = 0 \iff \gamma$ is closed in metric spaces, establishes
mass bounds $\mu_{\llbracket \gamma \rrbracket} \le \nu_\gamma$ and
$\mathbb{M}(\llbracket \gamma \rrbracket) \le \ell(\gamma)$, studies the full-mass locus
`PaperLib.MeasureTheory.ArcLengthCurve.ThetaMass`, and constructs the non-zero boundaryless
unit-square loop current `PaperLib.MeasureTheory.ArcLengthCurve.unitSquareCurrent` on
$\mathbb{R} \times \mathbb{R}$ with exact total mass $1$.

## Main definitions

- `PaperLib.MeasureTheory.ArcLengthCurve.toMetricCurrent1`: the $1$-dimensional metric current
  $\llbracket \gamma \rrbracket$ associated to an arc-length curve $\gamma$.
- `PaperLib.MeasureTheory.ArcLengthCurve.ThetaMass`: the full-mass locus
  $\Theta_{\mathrm{M}}(E) = \{\gamma \in \Theta(E) : \mathbb{M}(\llbracket \gamma \rrbracket) =
  \ell(\gamma)\}$.
- `PaperLib.MeasureTheory.ArcLengthCurve.unitSquareLoop`: the unit-speed counterclockwise loop
  around $[0, 1/4] \times [0, 1/4]$.
- `PaperLib.MeasureTheory.ArcLengthCurve.unitSquareCurrent`: the $1$-current induced by
  `unitSquareLoop`.

## Main results

- `PaperLib.MeasureTheory.ArcLengthCurve.toMetricCurrent1_append`,
  `PaperLib.MeasureTheory.ArcLengthCurve.toMetricCurrent1_reverse`,
  `PaperLib.MeasureTheory.ArcLengthCurve.cyclicShift_toMetricCurrent1`: additivity, orientation
  reversal, and cyclic-shift invariance of curve currents.
- `PaperLib.MeasureTheory.ArcLengthCurve.toMetricCurrent1_boundary`,
  `PaperLib.MeasureTheory.ArcLengthCurve.toMetricCurrent1_isBoundaryless_iff`,
  `PaperLib.MeasureTheory.ArcLengthCurve.isClosed_iff_toMetricCurrent1_isBoundaryless`: boundary
  formula and characterization of boundaryless curve currents as closed loops in metric spaces.
- `PaperLib.MeasureTheory.ArcLengthCurve.massMeasure_toMetricCurrent1_le`,
  `PaperLib.MeasureTheory.ArcLengthCurve.eTotalMass_toMetricCurrent1_le_length`,
  `PaperLib.MeasureTheory.ArcLengthCurve.totalMass_toMetricCurrent1_le_length`,
  `PaperLib.MeasureTheory.ArcLengthCurve.exists_not_mem_thetaMass_real`: mass bounds and strict
  cancellation witness.
- `PaperLib.MeasureTheory.ArcLengthCurve.unitSquareLoop_isClosed`,
  `PaperLib.MeasureTheory.ArcLengthCurve.unitSquareCurrent_isBoundaryless`,
  `PaperLib.MeasureTheory.ArcLengthCurve.unitSquareCurrent_totalMass`,
  `PaperLib.MeasureTheory.ArcLengthCurve.unitSquareCurrent_ne_zero`: closedness, zero boundary,
  exact unit total mass, and non-vanishing of `unitSquareCurrent`.

## References

- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. 185 (2000), 1–80,
  DOI `10.1007/bf02392711`.
- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. 263 (2012), 3358–3390, DOI `10.1016/j.jfa.2012.08.009`.
- E. Paolini and E. Stepanov, *Structure of metric cycles and normal one-dimensional currents*,
  J. Funct. Anal. 264 (2013), 1269–1295, DOI `10.1016/j.jfa.2012.12.007`.
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

namespace ArcLengthCurve

open Filter Set
open scoped ENNReal NNReal Topology

section CurveCurrents
variable {E : Type*} [PseudoMetricSpace E]

private lemma abs_uniformRS_le_of_const_on_support (γ : ArcLengthCurve E) {f π : E → ℝ} {c : ℝ}
    (hf : IsLip f) (hπ : IsLip π)
    (hloc : ∀ x ∈ γ '' Icc 0 γ.length, f x ≠ 0 → π x = c) {N : ℕ} (hN : 0 < N) :
    |γ.uniformRS f π N| ≤ lipConst f * lipConst π * γ.length ^ 2 / (N : ℝ) := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep_nn : 0 ≤ γ.length / (N : ℝ) := div_nonneg γ.length_nonneg hNr.le
  rw [γ.uniformRS_def f π N]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range N,
        |f (γ (uniformGridPt 0 γ.length N i)) *
          (π (γ (uniformGridPt 0 γ.length N (i + 1))) -
            π (γ (uniformGridPt 0 γ.length N i)))|
      ≤ ∑ _i ∈ Finset.range N, lipConst f * lipConst π * (γ.length / (N : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiN : i < N := Finset.mem_range.mp hi
        set t₀ := uniformGridPt 0 γ.length N i; set t₁ := uniformGridPt 0 γ.length N (i + 1)
        have hmem0 := uniformGridPt_mem_Icc γ.length_nonneg hN hiN.le
        have hmem1 := uniformGridPt_mem_Icc γ.length_nonneg hN (Nat.succ_le_of_lt hiN)
        have hdt : t₁ - t₀ = γ.length / (N : ℝ) := by
          simpa [t₀, t₁] using uniformGridPt_succ_sub 0 γ.length N i
        have hdist : dist (γ t₀) (γ t₁) ≤ γ.length / (N : ℝ) :=
          (γ.dist_apply_le t₀ t₁).trans (by rw [abs_sub_comm, hdt, abs_of_nonneg hstep_nn])
        have hnn : 0 ≤ lipConst f * lipConst π * (γ.length / (N : ℝ)) ^ 2 :=
          mul_nonneg (mul_nonneg (lipConst_nonneg f) (lipConst_nonneg π)) (sq_nonneg _)
        by_cases hf0 : f (γ t₀) = 0
        · simpa [hf0] using hnn
        · by_cases hf1 : f (γ t₁) = 0
          · have hf_bd : |f (γ t₀)| ≤ lipConst f * (γ.length / (N : ℝ)) := by
              rw [show f (γ t₀) = f (γ t₀) - f (γ t₁) by rw [hf1, sub_zero]]
              exact (abs_sub_le_lipConst_mul_dist hf _ _).trans
                (mul_le_mul_of_nonneg_left hdist (lipConst_nonneg f))
            have hπ_bd : |π (γ t₁) - π (γ t₀)| ≤ lipConst π * (γ.length / (N : ℝ)) := by
              rw [dist_comm] at hdist
              exact (abs_sub_le_lipConst_mul_dist hπ _ _).trans
                (mul_le_mul_of_nonneg_left hdist (lipConst_nonneg π))
            rw [abs_mul]
            exact (mul_le_mul hf_bd hπ_bd (abs_nonneg _)
              (mul_nonneg (lipConst_nonneg f) hstep_nn)).trans_eq (by ring)
          · simpa [hloc (γ t₀) ⟨t₀, hmem0, rfl⟩ hf0, hloc (γ t₁) ⟨t₁, hmem1, rfl⟩ hf1] using hnn
    _ = lipConst f * lipConst π * γ.length ^ 2 / (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hNr.ne']

/-- Locality of curve pairing: if $\pi$ is constant on $\{x \in \gamma([0, \ell(\gamma)]) :
f(x) \ne 0\}$, then $\llbracket \gamma \rrbracket(f, \pi) = 0$. -/
theorem currentEval_eq_zero_of_const_right_on_support (γ : ArcLengthCurve E) {f π : E → ℝ} {c : ℝ}
    (hf : IsLip f) (hπ : IsLip π)
    (hloc : ∀ x ∈ γ '' Icc 0 γ.length, f x ≠ 0 → π x = c) : γ.currentEval f π = 0 := by
  refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set C := 2 * (lipConst f * lipConst π * γ.length ^ 2)
  have hC0 : 0 ≤ C := by have := lipConst_nonneg f; have := lipConst_nonneg π; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have hNpos : 0 < N := Nat.cast_pos.mp ((div_nonneg hC0 hε.le).trans_lt hN)
  have h1 := γ.abs_currentEval_sub_uniformRS_le hf hπ hNpos
  have h2 := abs_uniformRS_le_of_const_on_support γ hf hπ hloc hNpos
  have htri : |γ.currentEval f π| ≤ C / (N : ℝ) := by
    rw [show γ.currentEval f π = (γ.currentEval f π - γ.uniformRS f π N) + γ.uniformRS f π N
      by ring]
    exact (abs_add_le _ _).trans (by
      linarith [show C / (N : ℝ) =
        lipConst f * lipConst π * γ.length ^ 2 / (N : ℝ) +
          lipConst f * lipConst π * γ.length ^ 2 / (N : ℝ) by dsimp [C]; ring])
  have hlt : C / (N : ℝ) < ε :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mpr (by linarith [(div_lt_iff₀ hε).mp hN])
  linarith

section Borel
variable [MeasurableSpace E] [BorelSpace E]

/-- The length measure $\mu_\gamma$ is a finite Borel mass-dominating measure for the curve
pairing $\omega \mapsto \llbracket \gamma \rrbracket(\omega.f, \omega.\pi)$. -/
theorem isMassDominatingMeasure1_lengthMeasure (γ : ArcLengthCurve E) :
    IsMassDominatingMeasure1 (fun ω : MetricForm1 E ↦ γ.currentEval ω.f ω.π) γ.lengthMeasure :=
  ⟨inferInstance, fun ω ↦ γ.abs_currentEval_le_integral_lengthMeasure ω.hf.isLip ω.hπ⟩

/-- The $1$-dimensional metric current $\llbracket \gamma \rrbracket \in \mathcal{M}_1(E)$
associated to an arc-length curve $\gamma \in \Theta(E)$. -/
@[expose] noncomputable def toMetricCurrent1 (γ : ArcLengthCurve E) : MetricCurrent1 E where
  toFun ω := γ.currentEval ω.f ω.π
  map_add_left _ _ hf₁ hf₂ _ hπ := γ.currentEval_add_left hf₁.isLip hf₂.isLip hπ
  map_smul_left c ω := γ.currentEval_smul_left c ω.hf.isLip ω.hπ
  map_add_right _ hf _ _ hπ₁ hπ₂ := γ.currentEval_add_right hf.isLip hπ₁ hπ₂
  map_smul_right c ω := γ.currentEval_smul_right c ω.hf.isLip ω.hπ
  continuous_of_tendsto _ hf _ hπs _ _ _ hC htend :=
    γ.tendsto_currentEval_of_tendsto_pointwise_atTop hf.isLip hπs hC htend
  locality ω _ hloc :=
    γ.currentEval_eq_zero_of_const_right_on_support ω.hf.isLip ω.hπ fun x _ hx ↦ hloc x hx
  exists_massDominatingMeasure := ⟨γ.lengthMeasure, γ.isMassDominatingMeasure1_lengthMeasure⟩

@[simp] lemma toMetricCurrent1_apply (γ : ArcLengthCurve E) (ω : MetricForm1 E) :
    γ.toMetricCurrent1 ω = γ.currentEval ω.f ω.π := rfl

@[simp] lemma toMetricCurrent1_const (x₀ : E) : (const x₀).toMetricCurrent1 = 0 := by ext ω; simp

/-- If an arc-length curve has length $0$, its associated $1$-current is zero. -/
lemma toMetricCurrent1_eq_zero_of_length_eq_zero {γ : ArcLengthCurve E} (hlen : γ.length = 0) :
    γ.toMetricCurrent1 = 0 := by
  ext ω
  rw [toMetricCurrent1_apply, currentEval_def, hlen, riemannStieltjesIntegral_self,
    MetricCurrent1.zero_apply]

/-- If $f$ vanishes on $\gamma([0, \ell(\gamma)])$, then $\llbracket \gamma \rrbracket(f, \pi) = 0$.
-/
lemma toMetricCurrent1_eq_zero_of_eq_zero_on (γ : ArcLengthCurve E) (ω : MetricForm1 E)
    (hf : ∀ x ∈ γ '' Icc 0 γ.length, ω.f x = 0) : γ.toMetricCurrent1 ω = 0 :=
  γ.currentEval_eq_zero_of_eq_zero_on hf

/-- Additivity of curve currents under concatenation of compatible arc-length curves. -/
theorem toMetricCurrent1_append (γ₁ γ₂ : ArcLengthCurve E) (h : γ₁.endPt = γ₂.startPt) :
    (γ₁.append γ₂ h).toMetricCurrent1 = γ₁.toMetricCurrent1 + γ₂.toMetricCurrent1 := by
  ext ω; exact currentEval_append γ₁ γ₂ h ω.hf.isLip ω.hπ

/-- Additivity of curve currents over a finite compatible list of arc-length curves. -/
theorem toMetricCurrent1_concatCurveList (x₀ : E) (L : List (ArcLengthCurve E))
    (h : CompatibleCurveList L) :
    (concatCurveList x₀ L h).toMetricCurrent1 = (L.map ArcLengthCurve.toMetricCurrent1).sum := by
  match L with
  | [] | [_] => simp
  | γ₁ :: γ₂ :: rest =>
    rw [concatCurveList_cons_cons, toMetricCurrent1_append,
      toMetricCurrent1_concatCurveList x₀ (γ₂ :: rest) (List.IsChain.tail h)]; simp

/-- Reversing orientation negates the associated $1$-current:
$\llbracket \tilde{\gamma} \rrbracket = -\llbracket \gamma \rrbracket$. -/
theorem toMetricCurrent1_reverse (γ : ArcLengthCurve E) :
    γ.reverse.toMetricCurrent1 = -γ.toMetricCurrent1 := by
  ext ω; rw [MetricCurrent1.neg_apply, toMetricCurrent1_apply, toMetricCurrent1_apply]
  exact γ.currentEval_reverse ω.hf.isLip ω.hπ

/-- Cancellation of a curve current and its reversal:
$\llbracket \gamma \rrbracket + \llbracket \tilde{\gamma} \rrbracket = 0$. -/
theorem toMetricCurrent1_add_reverse (γ : ArcLengthCurve E) :
    γ.toMetricCurrent1 + γ.reverse.toMetricCurrent1 = 0 := by
  rw [toMetricCurrent1_reverse, add_neg_cancel]

/-- Boundary formula for a curve $1$-current:
$\partial \llbracket \gamma \rrbracket(f) = f(\gamma(\ell(\gamma))) - f(\gamma(0))$. -/
theorem toMetricCurrent1_boundary (γ : ArcLengthCurve E) (f : E → ℝ) (hf : IsBoundedLip f) :
    γ.toMetricCurrent1.boundary f hf = f γ.endPt - f γ.startPt := by
  rw [MetricCurrent1.boundary_apply, toMetricCurrent1_apply, extDeriv1_f, extDeriv1_π,
    currentEval_const_left, one_mul]

/-- Every closed arc-length curve defines a boundaryless $1$-current. -/
theorem toMetricCurrent1_isBoundaryless_of_closed {γ : ArcLengthCurve E}
    (hclosed : γ.endPt = γ.startPt) : γ.toMetricCurrent1.IsBoundaryless := fun f hf ↦ by
  rw [γ.toMetricCurrent1_boundary f hf, hclosed, sub_self]

end Borel

section MetricBoundary
variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- In a metric space, a curve $1$-current $\llbracket \gamma \rrbracket$ is boundaryless if and
only if $\gamma$ is closed ($\gamma(\ell(\gamma)) = \gamma(0)$). -/
theorem toMetricCurrent1_isBoundaryless_iff (γ : ArcLengthCurve F) :
    γ.toMetricCurrent1.IsBoundaryless ↔ γ.endPt = γ.startPt := by
  refine ⟨fun h ↦ ?_, toMetricCurrent1_isBoundaryless_of_closed⟩
  let f : F → ℝ := fun x ↦ min (dist x γ.startPt) 1
  have hdist_lip : IsLip (fun x : F ↦ dist x γ.startPt) :=
    ⟨1, zero_le_one, fun x y ↦ by simpa [one_mul] using abs_dist_sub_le x y γ.startPt⟩
  have hf : IsBoundedLip f := ⟨hdist_lip.min (isLip_const 1), 1, zero_le_one, fun x ↦ by
    rw [abs_of_nonneg (le_min dist_nonneg zero_le_one)]; exact min_le_right _ _⟩
  have hb := h f hf
  rw [γ.toMetricCurrent1_boundary f hf, show f γ.startPt = 0 by simp [f], sub_zero] at hb
  refine dist_eq_zero.mp ?_
  rcases min_cases (dist γ.endPt γ.startPt) 1 with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact heq.symm.trans hb
  · exfalso; linarith [heq.symm.trans hb]

end MetricBoundary
end CurveCurrents

section MassBoundsAndThetaMass
variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The mass measure of $\llbracket \gamma \rrbracket$ is bounded above by the length measure
$\mu_\gamma$. -/
theorem massMeasure_toMetricCurrent1_le (γ : ArcLengthCurve E) :
    γ.toMetricCurrent1.massMeasure ≤ γ.lengthMeasure :=
  γ.toMetricCurrent1.massMeasure_le_of_isMassDominatingMeasure1
    γ.isMassDominatingMeasure1_lengthMeasure

/-- The extended total mass of $\llbracket \gamma \rrbracket$ is at most $\ell(\gamma)$. -/
theorem eTotalMass_toMetricCurrent1_le_length (γ : ArcLengthCurve E) :
    γ.toMetricCurrent1.eTotalMass ≤ ENNReal.ofReal γ.length :=
  (γ.toMetricCurrent1.eTotalMass_le_measure γ.isMassDominatingMeasure1_lengthMeasure).trans_eq
    γ.lengthMeasure_univ

/-- The total mass of $\llbracket \gamma \rrbracket$ is at most its arc length $\ell(\gamma)$. -/
theorem totalMass_toMetricCurrent1_le_length (γ : ArcLengthCurve E) :
    γ.toMetricCurrent1.totalMass ≤ γ.length := by
  have h := γ.toMetricCurrent1.totalMass_le_of_isMassDominatingMeasure1
    γ.isMassDominatingMeasure1_lengthMeasure
  rwa [Measure.real_def, γ.lengthMeasure_univ, ENNReal.toReal_ofReal γ.length_nonneg] at h

/-- Supremum-norm bound on curve current evaluation:
$|\llbracket \gamma \rrbracket(f, \pi)| \le \mathrm{Lip}(\pi) \|f\|_\infty \ell(\gamma)$. -/
theorem abs_toMetricCurrent1_apply_le (γ : ArcLengthCurve E) (ω : MetricForm1 E) :
    |γ.toMetricCurrent1 ω| ≤ lipConst ω.π * supNorm ω.f * γ.length :=
  γ.abs_currentEval_le ω.hf ω.hπ

variable (E) in
/-- The set $\Theta_{\mathrm{M}}(E) := \{\gamma \in \Theta(E) :
\mathbb{M}(\llbracket \gamma \rrbracket) = \ell(\gamma)\}$ of arc-length curves whose associated
$1$-current realizes full mass. -/
@[expose] def ThetaMass : Set (ArcLengthCurve E) := {γ | γ.toMetricCurrent1.totalMass = γ.length}

@[simp] lemma mem_thetaMass_iff {γ : ArcLengthCurve E} :
    γ ∈ ThetaMass E ↔ γ.toMetricCurrent1.totalMass = γ.length := Iff.rfl

/-- Every constant curve belongs to $\Theta_{\mathrm{M}}(E)$. -/
theorem const_mem_thetaMass (x₀ : E) : const x₀ ∈ ThetaMass E := by simp [ThetaMass]

/-- If the endpoint distance of an arc-length curve equals its length, then
$\mathbb{M}(\llbracket \gamma \rrbracket) = \ell(\gamma)$. -/
theorem totalMass_toMetricCurrent1_eq_length_of_dist_endpoints {γ : ArcLengthCurve E}
    (hdist : dist γ.startPt γ.endPt = γ.length) : γ.toMetricCurrent1.totalMass = γ.length := by
  refine le_antisymm γ.totalMass_toMetricCurrent1_le_length ?_
  have hπ_bd : ∀ x y : E, |dist γ.startPt x - dist γ.startPt y| ≤ 1 * dist x y := fun x y ↦ by
    rw [one_mul, dist_comm γ.startPt x, dist_comm γ.startPt y]; exact abs_dist_sub_le x y γ.startPt
  let ω : MetricForm1 E :=
    ⟨fun _ ↦ 1, isBoundedLip_const 1, fun x ↦ dist γ.startPt x, ⟨1, zero_le_one, hπ_bd⟩⟩
  have hbd := γ.toMetricCurrent1.abs_eval_le_totalMass_of_le_one ω
    (fun _ ↦ by simp [ω]) (lipConst_le zero_le_one hπ_bd)
  have heval : γ.toMetricCurrent1 ω = γ.length := by
    rw [toMetricCurrent1_apply]; dsimp [ω]
    rw [currentEval_const_left, one_mul, dist_self, sub_zero, hdist]
  rwa [heval, abs_of_nonneg γ.length_nonneg] at hbd

/-- Every geodesic (isometric) arc-length curve has total mass equal to its length. -/
theorem totalMass_toMetricCurrent1_eq_length_of_isometric {γ : ArcLengthCurve E}
    (hiso : ∀ s ∈ Icc 0 γ.length, ∀ t ∈ Icc 0 γ.length, dist (γ s) (γ t) = |t - s|) :
    γ.toMetricCurrent1.totalMass = γ.length := by
  apply totalMass_toMetricCurrent1_eq_length_of_dist_endpoints
  have h := hiso 0 ⟨le_rfl, γ.length_nonneg⟩ γ.length ⟨γ.length_nonneg, le_rfl⟩
  rwa [sub_zero, abs_of_nonneg γ.length_nonneg] at h

/-- Every geodesic (isometric) arc-length curve belongs to $\Theta_{\mathrm{M}}(E)$. -/
theorem mem_thetaMass_of_isometric {γ : ArcLengthCurve E}
    (hiso : ∀ s ∈ Icc 0 γ.length, ∀ t ∈ Icc 0 γ.length, dist (γ s) (γ t) = |t - s|) :
    γ ∈ ThetaMass E := totalMass_toMetricCurrent1_eq_length_of_isometric hiso

end MassBoundsAndThetaMass

section ClosedCurrentAPI
variable {E : Type*} [PseudoMetricSpace E]

/-- Every closed arc-length curve induces a boundaryless $1$-current. -/
theorem IsClosed.toMetricCurrent1_isBoundaryless [MeasurableSpace E] [BorelSpace E]
    {γ : ArcLengthCurve E} (h : γ.IsClosed) : γ.toMetricCurrent1.IsBoundaryless :=
  toMetricCurrent1_isBoundaryless_of_closed h

/-- In a metric space, an arc-length curve is closed iff its associated $1$-current is
boundaryless. -/
theorem isClosed_iff_toMetricCurrent1_isBoundaryless {F : Type*} [MetricSpace F]
    [MeasurableSpace F] [BorelSpace F] (γ : ArcLengthCurve F) :
    γ.IsClosed ↔ γ.toMetricCurrent1.IsBoundaryless :=
  (toMetricCurrent1_isBoundaryless_iff γ).symm

/-- Shifting the basepoint of a closed curve preserves its associated $1$-current. -/
theorem cyclicShift_toMetricCurrent1 [MeasurableSpace E] [BorelSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) {t : ℝ} (ht : t ∈ Icc 0 γ.length) :
    (γ.cyclicShift hclosed t ht).toMetricCurrent1 = γ.toMetricCurrent1 := by
  ext ω; exact cyclicShift_currentEval γ hclosed ht ω.hf.isLip ω.hπ

end ClosedCurrentAPI

section UnitSquareWitness

private def clampLen (L t : ℝ) : ℝ := max 0 (min t L)

private lemma clampLen_le_zero {L t : ℝ} (hL : 0 ≤ L) (ht : t ≤ 0) : clampLen L t = 0 := by
  simp [clampLen, min_eq_left (ht.trans hL), max_eq_left ht]

private lemma clampLen_ge {L t : ℝ} (hL : 0 ≤ L) (ht : L ≤ t) : clampLen L t = L := by
  simp [clampLen, min_eq_right ht, max_eq_right hL]

private lemma clampLen_eq_self {L t : ℝ} (ht : t ∈ Icc 0 L) : clampLen L t = t := by
  simp [clampLen, min_eq_left ht.2, max_eq_right ht.1]

private lemma lipschitzWith_clampLen (L : ℝ) : LipschitzWith 1 (clampLen L) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, clampLen]
    refine (abs_max_sub_max_le_max 0 (min s L) 0 (min t L)).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    exact (abs_min_sub_min_le_max s L t L).trans
      (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])

private noncomputable def mkLinearSeg {E : Type*} [PseudoMetricSpace E]
    (L : ℝ) (hL : 0 ≤ L) (g : ℝ → E) (hlip : LipschitzWith 1 g)
    (hdist : ∀ t ∈ Icc 0 L, dist (g 0) (g t) = t) : ArcLengthCurve E where
  length := L
  length_nonneg := hL
  toFun := g ∘ clampLen L
  toFun_of_le_zero := fun _ ht ↦ by simp [clampLen_le_zero hL ht, clampLen_le_zero hL le_rfl]
  toFun_of_length_le := fun _ ht ↦ by simp [clampLen_ge hL ht, clampLen_ge hL le_rfl]
  bvo := by
    have hlip' : LipschitzOnWith 1 (g ∘ clampLen L) (Icc 0 L) := by
      simpa using (hlip.comp (lipschitzWith_clampLen L)).lipschitzOnWith (s := Icc 0 L)
    simpa [inter_self] using hlip'.locallyBoundedVariationOn 0 L ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩
  arcLength_Icc := fun t ht ↦ by
    have hlip' : LipschitzWith 1 (g ∘ clampLen L) := by
      simpa using hlip.comp (lipschitzWith_clampLen L)
    have hle : eVariationOn (g ∘ clampLen L) (Icc 0 t) ≤ ENNReal.ofReal t :=
      iSup_le fun ⟨n, ⟨u, hm, hmem⟩⟩ ↦ by
        have hstep : ∀ i ∈ Finset.range n,
            edist ((g ∘ clampLen L) (u (i + 1))) ((g ∘ clampLen L) (u i)) ≤
              ENNReal.ofReal (u (i + 1) - u i) := fun i _ ↦ by
          have h := hlip'.dist_le_mul (u (i + 1)) (u i)
          rw [NNReal.coe_one, one_mul, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i)))] at h
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h
        calc ∑ i ∈ Finset.range n, edist ((g ∘ clampLen L) (u (i + 1))) ((g ∘ clampLen L) (u i))
            ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) := Finset.sum_le_sum hstep
          _ = ENNReal.ofReal (u n - u 0) := by
              rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hm (Nat.le_succ i)),
                Finset.sum_range_sub (fun k ↦ u k) n]
          _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal (by linarith [(hmem n).2, (hmem 0).1])
    have hge : ENNReal.ofReal t ≤ eVariationOn (g ∘ clampLen L) (Icc 0 t) := by
      have h : edist ((g ∘ clampLen L) 0) ((g ∘ clampLen L) t) ≤
          eVariationOn (g ∘ clampLen L) (Icc 0 t) :=
        eVariationOn.edist_le (g ∘ clampLen L) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
      rwa [Function.comp_apply, Function.comp_apply, edist_dist, clampLen_le_zero hL le_rfl,
        clampLen_eq_self ht, hdist t ht] at h
    rw [le_antisymm hle hge, ENNReal.toReal_ofReal ht.1]

/-- Non-tautology witness for `ThetaMass`: traversing $[0, 1]$ forward and backward yields a curve
of length $2$ with zero $1$-current, hence outside $\Theta_{\mathrm{M}}(\mathbb{R})$. -/
theorem exists_not_mem_thetaMass_real : ∃ γ : ArcLengthCurve ℝ, γ ∉ ThetaMass ℝ := by
  let seg : ArcLengthCurve ℝ := mkLinearSeg 1 zero_le_one id LipschitzWith.id fun t ht ↦ by
    simp [Real.dist_eq, abs_of_nonneg ht.1]
  refine ⟨seg.append seg.reverse (by simp), ?_⟩
  rw [mem_thetaMass_iff, toMetricCurrent1_append, toMetricCurrent1_add_reverse,
    MetricCurrent1.totalMass_zero, length_append, length_reverse]
  change (0 : ℝ) ≠ 1 + 1; norm_num

private noncomputable def mkAxisSeg (p₀ v : ℝ × ℝ) (hv : max |v.1| |v.2| = 1) :
    ArcLengthCurve (ℝ × ℝ) :=
  mkLinearSeg (1 / 4) (by norm_num) (fun t ↦ (p₀.1 + t * v.1, p₀.2 + t * v.2))
    (LipschitzWith.of_dist_le_mul fun s t ↦ by
      change max |(p₀.1 + s * v.1) - (p₀.1 + t * v.1)| |(p₀.2 + s * v.2) - (p₀.2 + t * v.2)| ≤
        1 * |s - t|
      rw [show (p₀.1 + s * v.1) - (p₀.1 + t * v.1) = (s - t) * v.1 by ring,
        show (p₀.2 + s * v.2) - (p₀.2 + t * v.2) = (s - t) * v.2 by ring,
        abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg _), hv, mul_one, one_mul])
    (fun t ht ↦ by
      change max |(p₀.1 + 0 * v.1) - (p₀.1 + t * v.1)| |(p₀.2 + 0 * v.2) - (p₀.2 + t * v.2)| = t
      rw [show (p₀.1 + 0 * v.1) - (p₀.1 + t * v.1) = -(t * v.1) by ring,
        show (p₀.2 + 0 * v.2) - (p₀.2 + t * v.2) = -(t * v.2) by ring, abs_neg, abs_neg,
        abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg _), hv, mul_one, abs_of_nonneg ht.1])

private lemma mkAxisSeg_apply (p₀ v : ℝ × ℝ) (hv : max |v.1| |v.2| = 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 4)) : mkAxisSeg p₀ v hv t = (p₀.1 + t * v.1, p₀.2 + t * v.2) := by
  change (p₀.1 + clampLen (1 / 4) t * v.1, p₀.2 + clampLen (1 / 4) t * v.2) = _
  rw [clampLen_eq_self ht]

private noncomputable def sqSideBottom := mkAxisSeg (0, 0) (1, 0) (by norm_num)

private noncomputable def sqSideRight := mkAxisSeg (1 / 4, 0) (0, 1) (by norm_num)

private noncomputable def sqSideTop := mkAxisSeg (1 / 4, 1 / 4) (-1, 0) (by norm_num)

private noncomputable def sqSideLeft := mkAxisSeg (0, 1 / 4) (0, -1) (by norm_num)

private lemma sqSideBottom_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    sqSideBottom t = (t, 0) := by
  rw [sqSideBottom, mkAxisSeg_apply _ _ _ ht]; exact Prod.ext (by ring) (by ring)

private lemma sqSideRight_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    sqSideRight t = (1 / 4, t) := by
  rw [sqSideRight, mkAxisSeg_apply _ _ _ ht]; exact Prod.ext (by ring) (by ring)

private lemma sqSideTop_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    sqSideTop t = (1 / 4 - t, 1 / 4) := by
  rw [sqSideTop, mkAxisSeg_apply _ _ _ ht]; exact Prod.ext (by ring) (by ring)

private lemma sqSideLeft_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    sqSideLeft t = (0, 1 / 4 - t) := by
  rw [sqSideLeft, mkAxisSeg_apply _ _ _ ht]; exact Prod.ext (by ring) (by ring)

private lemma sqSideBottom_end_eq : sqSideBottom.endPt = sqSideRight.startPt := by
  rw [endPt_def, startPt_def]; change sqSideBottom (1 / 4) = sqSideRight 0
  rw [sqSideBottom_apply ⟨by norm_num, le_rfl⟩, sqSideRight_apply ⟨le_rfl, by norm_num⟩]

private lemma sqSideRight_end_eq :
    (sqSideBottom.append sqSideRight sqSideBottom_end_eq).endPt = sqSideTop.startPt := by
  rw [endPt_append, endPt_def, startPt_def]; change sqSideRight (1 / 4) = sqSideTop 0
  rw [sqSideRight_apply ⟨by norm_num, le_rfl⟩, sqSideTop_apply ⟨le_rfl, by norm_num⟩, sub_zero]

private lemma sqSideTop_end_eq :
    ((sqSideBottom.append sqSideRight sqSideBottom_end_eq).append
      sqSideTop sqSideRight_end_eq).endPt = sqSideLeft.startPt := by
  rw [endPt_append, endPt_def, startPt_def]; change sqSideTop (1 / 4) = sqSideLeft 0
  rw [sqSideTop_apply ⟨by norm_num, le_rfl⟩, sqSideLeft_apply ⟨le_rfl, by norm_num⟩,
    sub_self, sub_zero]

/-- The unit-speed closed loop traversing the perimeter of $[0, 1/4] \times [0, 1/4]$
counterclockwise in $\mathbb{R} \times \mathbb{R}$ (with the product $\ell^\infty$ metric). -/
noncomputable def unitSquareLoop : ArcLengthCurve (ℝ × ℝ) :=
  ((sqSideBottom.append sqSideRight sqSideBottom_end_eq).append
    sqSideTop sqSideRight_end_eq).append sqSideLeft sqSideTop_end_eq

/-- The arc length of `unitSquareLoop` equals $1$. -/
@[simp] theorem unitSquareLoop_length : unitSquareLoop.length = 1 := by
  dsimp [unitSquareLoop]; rw [length_append, length_append, length_append]
  change (((1 / 4 : ℝ) + 1 / 4) + 1 / 4) + 1 / 4 = 1; norm_num

@[simp] lemma unitSquareLoop_startPt : unitSquareLoop.startPt = (0, 0) := by
  dsimp [unitSquareLoop]
  rw [startPt_append, startPt_append, startPt_append, startPt_def,
    sqSideBottom_apply ⟨le_rfl, by norm_num⟩]

@[simp] lemma unitSquareLoop_endPt : unitSquareLoop.endPt = (0, 0) := by
  dsimp [unitSquareLoop]; rw [endPt_append, endPt_def]
  change sqSideLeft (1 / 4) = (0, 0); rw [sqSideLeft_apply ⟨by norm_num, le_rfl⟩, sub_self]

/-- `unitSquareLoop` is a closed curve: $\gamma(1) = \gamma(0)$. -/
theorem unitSquareLoop_closed : unitSquareLoop.endPt = unitSquareLoop.startPt := by
  rw [unitSquareLoop_endPt, unitSquareLoop_startPt]


/-- Positive witness for `IsClosed`: `unitSquareLoop` is a closed curve on
$\mathbb{R} \times \mathbb{R}$. -/
theorem unitSquareLoop_isClosed : unitSquareLoop.IsClosed := unitSquareLoop_closed

private lemma sqHalf_length :
    (sqSideBottom.append sqSideRight sqSideBottom_end_eq).length = 1 / 2 := by
  rw [length_append]; change (1 / 4 : ℝ) + 1 / 4 = 1 / 2; norm_num

private lemma sqThreeQ_length :
    ((sqSideBottom.append sqSideRight sqSideBottom_end_eq).append
      sqSideTop sqSideRight_end_eq).length = 3 / 4 := by
  rw [length_append, sqHalf_length]; change (1 / 2 : ℝ) + 1 / 4 = 3 / 4; norm_num

lemma unitSquareLoop_apply_side1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    unitSquareLoop t = (t, 0) := by
  dsimp [unitSquareLoop]
  rw [append_apply_left _ _ _ (by rw [sqThreeQ_length]; linarith [ht.2]),
    append_apply_left _ _ _ (by rw [sqHalf_length]; linarith [ht.2]),
    append_apply_left _ _ _ ht.2, sqSideBottom_apply ht]

lemma unitSquareLoop_apply_side2 {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    unitSquareLoop t = (1 / 4, t - 1 / 4) := by
  dsimp [unitSquareLoop]
  rw [append_apply_left _ _ _ (by rw [sqThreeQ_length]; linarith [ht.2]),
    append_apply_left _ _ _ (by rw [sqHalf_length]; linarith [ht.2]),
    append_apply_right _ _ _ ht.1]
  exact sqSideRight_apply ⟨by change 0 ≤ t - 1 / 4; linarith [ht.1],
    by change t - 1 / 4 ≤ 1 / 4; linarith [ht.2]⟩

lemma unitSquareLoop_apply_side3 {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    unitSquareLoop t = (3 / 4 - t, 1 / 4) := by
  dsimp [unitSquareLoop]
  rw [append_apply_left _ _ _ (by rw [sqThreeQ_length]; linarith [ht.2]),
    append_apply_right _ _ _ (sqHalf_length.symm ▸ ht.1), sqHalf_length,
    sqSideTop_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  exact Prod.ext (by ring) rfl

lemma unitSquareLoop_apply_side4 {t : ℝ} (ht : t ∈ Icc (3 / 4 : ℝ) 1) :
    unitSquareLoop t = (0, 1 - t) := by
  dsimp [unitSquareLoop]
  rw [append_apply_right _ _ _ (sqThreeQ_length.symm ▸ ht.1), sqThreeQ_length,
    sqSideLeft_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  exact Prod.ext rfl (by ring)

/-- The $1$-current $\llbracket \mathrm{unitSquareLoop} \rrbracket \in
\mathcal{M}_1(\mathbb{R} \times \mathbb{R})$. -/
@[expose] noncomputable def unitSquareCurrent : MetricCurrent1 (ℝ × ℝ) :=
  unitSquareLoop.toMetricCurrent1

lemma unitSquareCurrent_def : unitSquareCurrent = unitSquareLoop.toMetricCurrent1 := rfl

/-- `unitSquareCurrent` is boundaryless. -/
theorem unitSquareCurrent_isBoundaryless : unitSquareCurrent.IsBoundaryless :=
  toMetricCurrent1_isBoundaryless_of_closed unitSquareLoop_closed

private lemma unitSquareCurrent_eq_sum_sides :
    unitSquareCurrent =
      sqSideBottom.toMetricCurrent1 + sqSideRight.toMetricCurrent1 +
        sqSideTop.toMetricCurrent1 + sqSideLeft.toMetricCurrent1 := by
  dsimp [unitSquareCurrent, unitSquareLoop]
  rw [toMetricCurrent1_append, toMetricCurrent1_append, toMetricCurrent1_append]

private lemma isLip_fst_prod : IsLip (fun p : ℝ × ℝ ↦ p.1) :=
  ⟨1, zero_le_one, fun _ _ ↦ by rw [one_mul]; exact le_max_left _ _⟩

private lemma isLip_snd_prod : IsLip (fun p : ℝ × ℝ ↦ p.2) :=
  ⟨1, zero_le_one, fun _ _ ↦ by rw [one_mul]; exact le_max_right _ _⟩

private lemma lipConst_fst_le : lipConst (fun p : ℝ × ℝ ↦ p.1) ≤ 1 :=
  lipConst_le zero_le_one fun _ _ ↦ by rw [one_mul]; exact le_max_left _ _

private lemma lipConst_snd_le : lipConst (fun p : ℝ × ℝ ↦ p.2) ≤ 1 :=
  lipConst_le zero_le_one fun _ _ ↦ by rw [one_mul]; exact le_max_right _ _

private noncomputable def coneFun (k : Fin 4) (p : ℝ × ℝ) : ℝ :=
  match k with
  | 0 => -(p.2 - 1 / 8) - |p.1 - 1 / 8|
  | 1 => (p.1 - 1 / 8) - |p.2 - 1 / 8|
  | 2 => (p.2 - 1 / 8) - |p.1 - 1 / 8|
  | 3 => -(p.1 - 1 / 8) - |p.2 - 1 / 8|

private lemma isLip_coneFun (k : Fin 4) : IsLip (coneFun k) := by
  have h1 := isLip_fst_prod.sub (isLip_const (1 / 8))
  have h2 := isLip_snd_prod.sub (isLip_const (1 / 8))
  fin_cases k
  · exact h2.neg.sub h1.abs
  · exact h1.sub h2.abs
  · exact h2.sub h1.abs
  · exact h1.neg.sub h2.abs

private lemma coneFun_disjoint {j k : Fin 4} (hjk : j ≠ k) (p : ℝ × ℝ)
    (hj : 0 < coneFun j p) : coneFun k p ≤ 0 := by
  fin_cases j <;> fin_cases k <;> simp_all only [ne_eq, not_true_eq_false, coneFun]
  all_goals linarith [le_abs_self (p.1 - 1 / 8), neg_le_abs (p.1 - 1 / 8),
    le_abs_self (p.2 - 1 / 8), neg_le_abs (p.2 - 1 / 8)]

private noncomputable def coneBump (δ : ℝ) (k : Fin 4) (p : ℝ × ℝ) : ℝ :=
  min 1 (max 0 (δ⁻¹ * coneFun k p))

private lemma isBoundedLip_coneBump (δ : ℝ) (k : Fin 4) : IsBoundedLip (coneBump δ k) := by
  refine ⟨(isLip_const 1).min ((isLip_const 0).max ((isLip_coneFun k).smul δ⁻¹)),
    1, zero_le_one, fun p ↦ ?_⟩
  rw [abs_of_nonneg (le_min zero_le_one (le_max_left 0 _))]; exact min_le_left 1 _

private lemma coneBump_eq_zero_of_le {δ : ℝ} (hδ : 0 < δ) {k : Fin 4} {p : ℝ × ℝ}
    (hp : coneFun k p ≤ 0) : coneBump δ k p = 0 := by
  simp [coneBump, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ.le) hp)]

private lemma coneBump_eq_one_of_ge {δ : ℝ} (hδ : 0 < δ) {k : Fin 4} {p : ℝ × ℝ}
    (hp : δ ≤ coneFun k p) : coneBump δ k p = 1 := by
  have hmul : 1 ≤ δ⁻¹ * coneFun k p :=
    (inv_mul_cancel₀ hδ.ne').symm.trans_le (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hδ.le))
  simp [coneBump, max_eq_right (zero_le_one.trans hmul), min_eq_left hmul]

private def coneCoord (k : Fin 4) (p : ℝ × ℝ) : ℝ :=
  match k with | 0 => p.1 | 1 => p.2 | 2 => -p.1 | 3 => -p.2

private lemma isLip_coneCoord (k : Fin 4) : IsLip (coneCoord k) := by
  fin_cases k
  · exact isLip_fst_prod
  · exact isLip_snd_prod
  · exact isLip_fst_prod.neg
  · exact isLip_snd_prod.neg

private lemma lipConst_coneCoord_le (k : Fin 4) : lipConst (coneCoord k) ≤ 1 := by
  fin_cases k
  · exact lipConst_fst_le
  · exact lipConst_snd_le
  · change lipConst (fun p : ℝ × ℝ ↦ -p.1) ≤ 1; rw [lipConst_neg]; exact lipConst_fst_le
  · change lipConst (fun p : ℝ × ℝ ↦ -p.2) ≤ 1; rw [lipConst_neg]; exact lipConst_snd_le

private noncomputable def coneForm (δ : ℝ) (n : ℕ) : MetricForm1 (ℝ × ℝ) :=
  if h : n < 4 then
    ⟨coneBump δ ⟨n, h⟩, isBoundedLip_coneBump δ ⟨n, h⟩, coneCoord ⟨n, h⟩, isLip_coneCoord ⟨n, h⟩⟩
  else ⟨0, isBoundedLip_zero, 0, isLip_zero⟩

private lemma isAdmissibleMassSeq_coneForm {δ : ℝ} (hδ : 0 < δ) :
    IsAdmissibleMassSeq (coneForm δ) := by
  refine ⟨fun n ↦ ?_, fun p ↦ ?_⟩
  · dsimp [coneForm]; split_ifs with hn
    · exact lipConst_coneCoord_le ⟨n, hn⟩
    · simp
  · have hsum_eq : (∑' n : ℕ, ENNReal.ofReal |(coneForm δ n).f p|) =
        ∑ k : Fin 4, ENNReal.ofReal |coneBump δ k p| := by
      rw [tsum_eq_sum (s := Finset.range 4) fun n hn ↦ by
        have hge : ¬ n < 4 := by simpa [Finset.mem_range] using hn
        simp [coneForm, hge]]
      rw [← Fin.sum_univ_eq_sum_range (fun n ↦ ENNReal.ofReal |(coneForm δ n).f p|) 4]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [coneForm, k.isLt]
    rw [hsum_eq]
    by_cases hex : ∃ j : Fin 4, 0 < coneFun j p
    · rcases hex with ⟨j, hj⟩
      rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by
          rw [coneBump_eq_zero_of_le hδ (coneFun_disjoint hkj.symm p hj), abs_zero,
            ENNReal.ofReal_zero])
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
      refine ENNReal.ofReal_le_one.mpr ?_
      rw [abs_of_nonneg (le_min zero_le_one (le_max_left 0 _))]; exact min_le_left 1 _
    · push Not at hex
      have h0 : ∀ k : Fin 4, ENNReal.ofReal |coneBump δ k p| = 0 := fun k ↦ by
        rw [coneBump_eq_zero_of_le hδ (hex k), abs_zero, ENNReal.ofReal_zero]
      simp [h0]

private lemma side_currentEval_ge (γ : ArcLengthCurve (ℝ × ℝ)) {f π : ℝ × ℝ → ℝ}
    (hf : IsLip f) (hπ : IsLip π) (hlen : γ.length = 1 / 4) (hf_le : ∀ x, |f x| ≤ 1)
    (hπ_lip : lipConst π ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 8)
    (hf_one : ∀ t ∈ Icc δ (1 / 4 - δ), f (γ t) = 1)
    (hπ_diff : π (γ (1 / 4 - δ)) - π (γ δ) = 1 / 4 - 2 * δ) :
    1 / 4 - 4 * δ ≤ γ.currentEval f π := by
  have hcf : ∀ s t : ℝ, |(f ∘ γ) s - (f ∘ γ) t| ≤ lipConst f * |s - t| := fun s t ↦
    (abs_sub_le_lipConst_mul_dist hf (γ s) (γ t)).trans
      (mul_le_mul_of_nonneg_left (γ.dist_apply_le s t) (lipConst_nonneg f))
  have hcπ : ∀ s t : ℝ, |(π ∘ γ) s - (π ∘ γ) t| ≤ 1 * |s - t| := fun s t ↦
    ((abs_sub_le_lipConst_mul_dist hπ (γ s) (γ t)).trans
      (mul_le_mul_of_nonneg_left (γ.dist_apply_le s t) (lipConst_nonneg π))).trans
        (mul_le_mul_of_nonneg_right hπ_lip (abs_nonneg _))
  rw [currentEval_def, hlen,
    ← riemannStieltjesIntegral_add_interval hδ0.le (by linarith : δ ≤ 1 / 4)
      (fun s _ t _ ↦ hcf s t) (fun s _ t _ ↦ hcπ s t),
    ← riemannStieltjesIntegral_add_interval (by linarith : δ ≤ 1 / 4 - δ)
      (by linarith : 1 / 4 - δ ≤ 1 / 4) (fun s _ t _ ↦ hcf s t) (fun s _ t _ ↦ hcπ s t)]
  have hmid : riemannStieltjesIntegral (f ∘ γ) (π ∘ γ) δ (1 / 4 - δ) = 1 / 4 - 2 * δ := by
    rw [riemannStieltjesIntegral_congr (f₁ := f ∘ γ) (f₂ := fun _ ↦ 1) (g₁ := π ∘ γ) (g₂ := π ∘ γ)
      hf_one (fun _ _ ↦ rfl), riemannStieltjesIntegral_const_left (by linarith) 1 (π ∘ γ), one_mul]
    exact hπ_diff
  have hb1 : |riemannStieltjesIntegral (f ∘ γ) (π ∘ γ) 0 δ| ≤ δ := by
    have h := abs_riemannStieltjesIntegral_le_of_lipschitzOn (F := f ∘ γ) (G := π ∘ γ) (M := 1)
      hδ0.le (fun t _ ↦ hf_le (γ t)) (fun s _ t _ ↦ hcf s t) (fun s _ t _ ↦ hcπ s t)
    linarith
  have hb3 : |riemannStieltjesIntegral (f ∘ γ) (π ∘ γ) (1 / 4 - δ) (1 / 4)| ≤ δ := by
    have h := abs_riemannStieltjesIntegral_le_of_lipschitzOn (F := f ∘ γ) (G := π ∘ γ) (M := 1)
      (by linarith : 1 / 4 - δ ≤ 1 / 4) (fun t _ ↦ hf_le (γ t))
      (fun s _ t _ ↦ hcf s t) (fun s _ t _ ↦ hcπ s t)
    linarith
  linarith [neg_le_of_abs_le hb1, neg_le_of_abs_le hb3]

private lemma sqSide_eval_zero (γ : ArcLengthCurve (ℝ × ℝ)) {δ : ℝ} {k : Fin 4} (hδ0 : 0 < δ)
    (hlen : γ.length = 1 / 4) (hle : ∀ t ∈ Icc (0 : ℝ) (1 / 4), coneFun k (γ t) ≤ 0) :
    γ.currentEval (coneBump δ k) (coneCoord k) = 0 :=
  γ.currentEval_eq_zero_of_eq_zero_on fun _ ⟨t, ht, htp⟩ ↦ by
    rw [← htp]; exact coneBump_eq_zero_of_le hδ0 (hle t (hlen ▸ ht))

private lemma delta_le_sub_abs_eighth {t δ : ℝ} (ht : t ∈ Icc δ (1 / 4 - δ)) :
    δ ≤ 1 / 8 - |t - 1 / 8| ∧ δ ≤ 1 / 8 - |1 / 4 - t - 1 / 8| := by
  constructor
  · rcases abs_cases (t - 1 / 8) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [ht.1, ht.2]
  · rcases abs_cases (1 / 4 - t - 1 / 8) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [ht.1, ht.2]

private lemma unitSquareCurrent_coneForm_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 8) (k : Fin 4) :
    1 / 4 - 4 * δ ≤ unitSquareCurrent (coneForm δ k.val) := by
  have hform : coneForm δ k.val =
      ⟨coneBump δ k, isBoundedLip_coneBump δ k, coneCoord k, isLip_coneCoord k⟩ := by
    simp [coneForm, k.isLt]
  rw [hform, unitSquareCurrent_eq_sum_sides, MetricCurrent1.add_apply, MetricCurrent1.add_apply,
    MetricCurrent1.add_apply, toMetricCurrent1_apply, toMetricCurrent1_apply,
    toMetricCurrent1_apply, toMetricCurrent1_apply]
  have hf_le : ∀ p : ℝ × ℝ, |coneBump δ k p| ≤ 1 := fun p ↦ by
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left 0 _))]; exact min_le_left 1 _
  have hp : |(1 / 4 : ℝ) - 1 / 8| = 1 / 8 := by norm_num
  have hn : |(0 : ℝ) - 1 / 8| = 1 / 8 := by norm_num
  fin_cases k <;> dsimp only
  · rw [sqSide_eval_zero sqSideRight hδ0 rfl (fun t ht ↦ by
        rw [sqSideRight_apply ht]; dsimp [coneFun]; rw [hp]; linarith [ht.1]),
      sqSide_eval_zero sqSideTop hδ0 rfl (fun t ht ↦ by
        rw [sqSideTop_apply ht]; dsimp [coneFun]; linarith [abs_nonneg (1 / 4 - t - 1 / 8)]),
      sqSide_eval_zero sqSideLeft hδ0 rfl (fun t ht ↦ by
        rw [sqSideLeft_apply ht]; dsimp [coneFun]; rw [hn]; linarith [ht.2]),
      add_zero, add_zero, add_zero]
    exact side_currentEval_ge sqSideBottom (isBoundedLip_coneBump δ 0).isLip (isLip_coneCoord 0)
      rfl hf_le (lipConst_coneCoord_le 0) hδ0 hδ
      (fun t ht ↦ by rw [sqSideBottom_apply ⟨hδ0.le.trans ht.1, ht.2.trans (by linarith)⟩]
                     exact coneBump_eq_one_of_ge hδ0 (by
                       dsimp [coneFun]; linarith [(delta_le_sub_abs_eighth ht).1]))
      (by rw [sqSideBottom_apply ⟨by linarith, by linarith⟩,
          sqSideBottom_apply ⟨hδ0.le, by linarith⟩]; dsimp [coneCoord]; ring)
  · rw [sqSide_eval_zero sqSideBottom hδ0 rfl (fun t ht ↦ by
        rw [sqSideBottom_apply ht]; dsimp [coneFun]; rw [hn]; linarith [ht.2]),
      sqSide_eval_zero sqSideTop hδ0 rfl (fun t ht ↦ by
        rw [sqSideTop_apply ht]; dsimp [coneFun]; rw [hp]; linarith [ht.1]),
      sqSide_eval_zero sqSideLeft hδ0 rfl (fun t ht ↦ by
        rw [sqSideLeft_apply ht]; dsimp [coneFun]; linarith [abs_nonneg (1 / 4 - t - 1 / 8)]),
      zero_add, add_zero, add_zero]
    exact side_currentEval_ge sqSideRight (isBoundedLip_coneBump δ 1).isLip (isLip_coneCoord 1)
      rfl hf_le (lipConst_coneCoord_le 1) hδ0 hδ
      (fun t ht ↦ by rw [sqSideRight_apply ⟨hδ0.le.trans ht.1, ht.2.trans (by linarith)⟩]
                     exact coneBump_eq_one_of_ge hδ0 (by
                       dsimp [coneFun]; linarith [(delta_le_sub_abs_eighth ht).1]))
      (by rw [sqSideRight_apply ⟨by linarith, by linarith⟩,
          sqSideRight_apply ⟨hδ0.le, by linarith⟩]; dsimp [coneCoord]; ring)
  · rw [sqSide_eval_zero sqSideBottom hδ0 rfl (fun t ht ↦ by
        rw [sqSideBottom_apply ht]; dsimp [coneFun]; linarith [abs_nonneg (t - 1 / 8)]),
      sqSide_eval_zero sqSideRight hδ0 rfl (fun t ht ↦ by
        rw [sqSideRight_apply ht]; dsimp [coneFun]; rw [hp]; linarith [ht.2]),
      sqSide_eval_zero sqSideLeft hδ0 rfl (fun t ht ↦ by
        rw [sqSideLeft_apply ht]; dsimp [coneFun]; rw [hn]; linarith [ht.1]),
      zero_add, zero_add, add_zero]
    exact side_currentEval_ge sqSideTop (isBoundedLip_coneBump δ 2).isLip (isLip_coneCoord 2)
      rfl hf_le (lipConst_coneCoord_le 2) hδ0 hδ
      (fun t ht ↦ by rw [sqSideTop_apply ⟨hδ0.le.trans ht.1, ht.2.trans (by linarith)⟩]
                     exact coneBump_eq_one_of_ge hδ0 (by
                       dsimp [coneFun]; linarith [(delta_le_sub_abs_eighth ht).2]))
      (by rw [sqSideTop_apply ⟨by linarith, by linarith⟩,
          sqSideTop_apply ⟨hδ0.le, by linarith⟩]; dsimp [coneCoord]; ring)
  · rw [sqSide_eval_zero sqSideBottom hδ0 rfl (fun t ht ↦ by
        rw [sqSideBottom_apply ht]; dsimp [coneFun]; rw [hn]; linarith [ht.1]),
      sqSide_eval_zero sqSideRight hδ0 rfl (fun t ht ↦ by
        rw [sqSideRight_apply ht]; dsimp [coneFun]; linarith [abs_nonneg (t - 1 / 8)]),
      sqSide_eval_zero sqSideTop hδ0 rfl (fun t ht ↦ by
        rw [sqSideTop_apply ht]; dsimp [coneFun]; rw [hp]; linarith [ht.2]),
      zero_add, zero_add, zero_add]
    exact side_currentEval_ge sqSideLeft (isBoundedLip_coneBump δ 3).isLip (isLip_coneCoord 3)
      rfl hf_le (lipConst_coneCoord_le 3) hδ0 hδ
      (fun t ht ↦ by rw [sqSideLeft_apply ⟨hδ0.le.trans ht.1, ht.2.trans (by linarith)⟩]
                     exact coneBump_eq_one_of_ge hδ0 (by
                       dsimp [coneFun]; linarith [(delta_le_sub_abs_eighth ht).2]))
      (by rw [sqSideLeft_apply ⟨by linarith, by linarith⟩,
          sqSideLeft_apply ⟨hδ0.le, by linarith⟩]; dsimp [coneCoord]; ring)

/-- The total mass of `unitSquareCurrent` equals $1$. -/
theorem unitSquareCurrent_totalMass : unitSquareCurrent.totalMass = 1 := by
  refine le_antisymm ?_ ?_
  · rw [unitSquareCurrent_def]
    exact unitSquareLoop.totalMass_toMetricCurrent1_le_length.trans_eq unitSquareLoop_length
  · by_contra! hlt
    let δ : ℝ := min (1 / 16) ((1 - unitSquareCurrent.totalMass) / 32)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ8 : δ < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
    have htsum := unitSquareCurrent.tsum_abs_eval_le_totalMass (isAdmissibleMassSeq_coneForm hδ0)
    have hsum_eq : (∑' n : ℕ, |unitSquareCurrent (coneForm δ n)|) =
        ∑ k : Fin 4, |unitSquareCurrent (coneForm δ k.val)| := by
      rw [tsum_eq_sum (s := Finset.range 4) fun n hn ↦ by
        have hge : ¬ n < 4 := by simpa [Finset.mem_range] using hn
        simp [coneForm, hge, unitSquareCurrent.map_zero_left isLip_zero]]
      rw [← Fin.sum_univ_eq_sum_range (fun n ↦ |unitSquareCurrent (coneForm δ n)|) 4]
    rw [hsum_eq] at htsum
    have hge : 1 - 16 * δ ≤ ∑ k : Fin 4, |unitSquareCurrent (coneForm δ k.val)| := by
      calc 1 - 16 * δ = ∑ _k : Fin 4, (1 / 4 - 4 * δ) := by simp; ring
        _ ≤ ∑ k : Fin 4, |unitSquareCurrent (coneForm δ k.val)| :=
            Finset.sum_le_sum fun k _ ↦
              (unitSquareCurrent_coneForm_ge hδ0 hδ8 k).trans (le_abs_self _)
    have hδle : δ ≤ (1 - unitSquareCurrent.totalMass) / 32 := min_le_right _ _
    linarith

/-- Non-zero boundaryless witness: `unitSquareCurrent ≠ 0`. -/
theorem unitSquareCurrent_ne_zero : unitSquareCurrent ≠ 0 := by
  intro h; have h1 := unitSquareCurrent_totalMass
  rw [h, MetricCurrent1.totalMass_zero] at h1; norm_num at h1

/-- `unitSquareLoop` realizes full mass: `unitSquareLoop ∈ ThetaMass (ℝ × ℝ)`. -/
theorem unitSquareLoop_mem_thetaMass : unitSquareLoop ∈ ThetaMass (ℝ × ℝ) := by
  rw [mem_thetaMass_iff, unitSquareLoop_length]; exact unitSquareCurrent_totalMass

end UnitSquareWitness


end ArcLengthCurve

end PaperLib.MeasureTheory

end
