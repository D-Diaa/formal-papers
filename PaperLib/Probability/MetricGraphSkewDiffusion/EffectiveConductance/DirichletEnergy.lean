module

public import PaperLib.Probability.MetricGraphSkewDiffusion.KirchhoffOperator

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conductance-Weighted Metric Graphs, Dirichlet Energies, and Variational Harmonicity

Conductance-weighted metric multigraphs, canonical conductance skew transmission weights, piecewise
affine extensions, discrete and continuum Dirichlet energies, variational energy minimization, and
the three-way equivalence between continuum Kirchhoff harmonicity, discrete harmonicity of the
affine extension, and Dirichlet energy minimization.

## Main declarations

- `MetricGraph.discreteEdgeConductance`, `MetricGraph.conductanceSkewWeight`,
  `MetricGraph.compactHalfEdgeWeight_eq_sum_mul_conductanceSkewWeight`,
  `MetricGraph.isPosSkewTransmissionWeight_conductanceSkewWeight`
- `MetricGraph.affineExtension`, `MetricGraph.affineExtension_edgeMap`,
  `MetricGraph.discreteDirichletEnergy`, `MetricGraph.continuumDirichletEnergy`,
  `MetricGraph.continuumDirichletEnergy_eq_edgeDirichletBilinear`,
  `MetricGraph.continuumDirichletEnergy_eq_of_eqOn`
- `MetricGraph.HasC1EdgeProfiles`, `MetricGraph.continuumDirichletEnergy_affineExtension`,
  `MetricGraph.discreteDirichletEnergy_le_continuumDirichletEnergy`,
  `MetricGraph.continuumDirichletEnergy_eq_discreteDirichletEnergy_iff`
- `MetricGraph.outwardDeriv_affineExtension_outEdge`,
  `MetricGraph.outwardDeriv_affineExtension_inEdge`, `MetricGraph.kirchhoffFlux_affineExtension`,
  `MetricGraph.discreteConductanceLaplacian`,
  `MetricGraph.kirchhoffFlux_affineExtension_eq_discreteConductanceLaplacian`
- `MetricGraph.IsDiscreteConductanceHarmonicOn`, `MetricGraph.IsContinuumConductanceHarmonicOn`,
  `MetricGraph.continuumConductanceHarmonicOn_tfae`,
  `MetricGraph.isContinuumConductanceHarmonicOn_iff_affine_and_discrete`,
  `MetricGraph.isContinuumConductanceHarmonicOn_iff_min_energy`,
  `MetricGraph.exists_hasC1EdgeProfiles_witnesses_nontrivial`
-/

@[expose] public section

open Set Filter Topology MeasureTheory Real
open scoped ContDiff

namespace MetricGraph

variable {V BEdge Ray : Type*}

section ConductanceAndEnergies

variable (G : MetricGraph V BEdge Ray)

/-- Effective discrete edge conductance $C_{\mathcal{G},\gamma}(e) = \gamma(e) / \ell_e$. -/
noncomputable def discreteEdgeConductance (γ : BEdge → ℝ) (e : BEdge) : ℝ := γ e / G.edgeLen e

/-- Unfolding equation for `MetricGraph.discreteEdgeConductance`. -/
lemma discreteEdgeConductance_def (γ : BEdge → ℝ) : G.discreteEdgeConductance γ = fun e ↦ γ e /
    G.edgeLen e := rfl

/-- Pointwise evaluation of `G.discreteEdgeConductance γ` on edge `e`. -/
@[simp, grind =] lemma discreteEdgeConductance_apply (γ : BEdge → ℝ) (e : BEdge) :
    G.discreteEdgeConductance γ e = γ e / G.edgeLen e := rfl

/-- Strict positivity $C_{\mathcal{G},\gamma}(e) > 0$ when $\gamma(e) > 0$. -/
theorem discreteEdgeConductance_pos {γ : BEdge → ℝ} {e : BEdge} (hγ : 0 < γ e) : 0 <
    G.discreteEdgeConductance γ e := div_pos hγ (G.edgeLen_pos e)

/-- Nonnegativity $C_{\mathcal{G},\gamma}(e) \ge 0$ when $\gamma(e) \ge 0$. -/
lemma discreteEdgeConductance_nonneg {γ : BEdge → ℝ} {e : BEdge} (hγ : 0 ≤ γ e) : 0 ≤
    G.discreteEdgeConductance γ e := div_nonneg hγ (G.edgeLen_nonneg e)

/-- Canonical conductance skew transmission weight $\alpha_{\mathcal{G},\gamma}(v, h) =
\tilde\gamma_v(h) / \sum_{h'} \tilde\gamma_v(h')$. -/
noncomputable def conductanceSkewWeight (γ : BEdge → ℝ) {v : V} (h : G.IncidHalfEdge v) : ℝ :=
    G.compactHalfEdgeWeight γ h / ∑ᶠ h' : G.IncidHalfEdge v, G.compactHalfEdgeWeight γ h'

/-- Unfolding equation for `MetricGraph.conductanceSkewWeight`. -/
lemma conductanceSkewWeight_def (γ : BEdge → ℝ) {v : V} : G.conductanceSkewWeight (v := v) γ = fun h
    ↦ G.compactHalfEdgeWeight γ h / ∑ᶠ h' : G.IncidHalfEdge v, G.compactHalfEdgeWeight γ h' := rfl

/-- Pointwise evaluation of `G.conductanceSkewWeight γ` at half-edge `h`. -/
@[simp, grind =] lemma conductanceSkewWeight_apply (γ : BEdge → ℝ) {v : V} (h : G.IncidHalfEdge v) :
    G.conductanceSkewWeight γ h = G.compactHalfEdgeWeight γ h / ∑ᶠ h' : G.IncidHalfEdge v,
    G.compactHalfEdgeWeight γ h' := rfl

private lemma compactHalfEdgeWeight_pos [IsEmpty Ray] {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ e) {v : V} (h
    : G.IncidHalfEdge v) : 0 < G.compactHalfEdgeWeight γ h := by
  rcases h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨r, _⟩ <;>
    first | exact hγ e | exact False.elim (IsEmpty.false r)

private lemma sum_compactHalfEdgeWeight_pos [IsEmpty Ray] {v : V} [Finite (G.IncidHalfEdge v)]
    [Nonempty (G.IncidHalfEdge v)] {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ e) : 0 < ∑ᶠ h' : G.IncidHalfEdge
    v, G.compactHalfEdgeWeight γ h' := by
  cases nonempty_fintype (G.IncidHalfEdge v)
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_pos (fun h' _ ↦ G.compactHalfEdgeWeight_pos hγ h') Finset.univ_nonempty

/-- Proportionality $\tilde\gamma_v(h) = \bigl(\sum_{h'} \tilde\gamma_v(h')\bigr)\,
\alpha_{\mathcal{G},\gamma}(v, h)$ bridging `conductanceSkewWeight` to
`MetricGraph.symmetric_of_proportional_weights`. -/
theorem compactHalfEdgeWeight_eq_sum_mul_conductanceSkewWeight [IsEmpty Ray] {v : V} [Finite
    (G.IncidHalfEdge v)] [Nonempty (G.IncidHalfEdge v)] {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ e) (h :
    G.IncidHalfEdge v) : G.compactHalfEdgeWeight γ h = (∑ᶠ h' : G.IncidHalfEdge v,
    G.compactHalfEdgeWeight γ h') * G.conductanceSkewWeight γ h := by
  rw [conductanceSkewWeight_apply, mul_div_cancel₀ _ (G.sum_compactHalfEdgeWeight_pos hγ).ne']

/-- `conductanceSkewWeight` is a strictly positive skew transmission weight when $\gamma > 0$. -/
theorem isPosSkewTransmissionWeight_conductanceSkewWeight [IsEmpty Ray] {v : V} [Finite
    (G.IncidHalfEdge v)] [Nonempty (G.IncidHalfEdge v)] {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ e) :
    G.IsPosSkewTransmissionWeight (G.conductanceSkewWeight (v := v) γ) := by
  cases nonempty_fintype (G.IncidHalfEdge v)
  have hpos := G.sum_compactHalfEdgeWeight_pos (v := v) hγ
  refine ⟨fun h ↦ div_pos (G.compactHalfEdgeWeight_pos hγ h) hpos, ?_⟩
  rw [finsum_eq_sum_of_fintype]
  simp_rw [conductanceSkewWeight_apply, ← Finset.sum_div, ← finsum_eq_sum_of_fintype]
  exact div_self hpos.ne'

/-- Piecewise affine harmonic extension $\mathrm{Ext}_{\mathcal{G}}(\phi) : G.\mathrm{Point} \to
\mathbb{R}$ of a vertex potential $\phi : V \to \mathbb{R}$. -/
noncomputable def affineExtension (φ : V → ℝ) : G.Point → ℝ := G.mkFun φ (fun e t ↦ φ (G.src e) + (t
    / G.edgeLen e) * (φ (G.tgt e) - φ (G.src e))) (fun r _ ↦ φ (G.rayOrigin r))

/-- Pointwise case-split unfolding equation for `MetricGraph.affineExtension`. -/
lemma affineExtension_def (φ : V → ℝ) (x : G.Point) : G.affineExtension φ x = match x with
    | .vertex v => φ v
    | .edge e t => φ (G.src e) + (t.1 / G.edgeLen e) * (φ (G.tgt e) - φ (G.src e))
    | .ray r _ => φ (G.rayOrigin r) := by cases x <;> rfl

/-- At a vertex `v`, `G.affineExtension φ` evaluates to `φ v`. -/
@[simp, grind =] lemma affineExtension_vertex (φ : V → ℝ) (v : V) : G.affineExtension φ (.vertex v)
    = φ v := rfl

/-- On an open bounded edge `e`, `G.affineExtension φ` linearly interpolates between `φ (G.src e)`
and `φ (G.tgt e)`. -/
@[simp, grind =] lemma affineExtension_edge (φ : V → ℝ) (e : BEdge) (t : Ioo (0 : ℝ) (G.edgeLen e))
    : G.affineExtension φ (.edge e t) = φ (G.src e) + (t.1 / G.edgeLen e) * (φ (G.tgt e) - φ (G.src
    e)) := rfl

/-- On an open ray `r`, `G.affineExtension φ` is constant and equal to `φ (G.rayOrigin r)`. -/
@[simp, grind =] lemma affineExtension_ray (φ : V → ℝ) (r : Ray) (t : Ioi (0 : ℝ)) :
    G.affineExtension φ (.ray r t) = φ (G.rayOrigin r) := rfl

/-- Closed-edge coordinate formula for `affineExtension` on $[0, \ell_e]$. -/
theorem affineExtension_edgeMap (φ : V → ℝ) (e : BEdge) {t : ℝ} (ht : t ∈ Icc 0 (G.edgeLen e)) :
    G.affineExtension φ (G.edgeMap e t) = φ (G.src e) + (t / G.edgeLen e) * (φ (G.tgt e) - φ (G.src
    e)) := G.mkFun_edgeMap _ _ _ e (by simp) (by rw [div_self (G.edgeLen_ne_zero e)]; ring) ht

/-- The affine extension of a constant vertex potential `c` is the constant observable `c`. -/
@[simp] lemma affineExtension_const (c : ℝ) : G.affineExtension (fun _ ↦ c) = fun _ ↦ c := by
  ext x; cases x <;> simp [affineExtension]

/-- Discrete network Dirichlet energy $\mathcal{E}_{\mathrm{disc}}(\phi)$. -/
noncomputable def discreteDirichletEnergy [Fintype BEdge] (γ : BEdge → ℝ) (φ : V → ℝ) : ℝ := ∑ e :
    BEdge, G.discreteEdgeConductance γ e * (φ (G.tgt e) - φ (G.src e)) ^ 2

/-- Unfolding equation for `MetricGraph.discreteDirichletEnergy`. -/
lemma discreteDirichletEnergy_def [Fintype BEdge] (γ : BEdge → ℝ) (φ : V → ℝ) :
    G.discreteDirichletEnergy γ φ = ∑ e : BEdge, G.discreteEdgeConductance γ e * (φ (G.tgt e) - φ
    (G.src e)) ^ 2 := rfl

/-- Every constant vertex potential has zero discrete Dirichlet energy. -/
@[simp] lemma discreteDirichletEnergy_const [Fintype BEdge] (γ : BEdge → ℝ) (c : ℝ) :
    G.discreteDirichletEnergy γ (fun _ ↦ c) = 0 := by simp [discreteDirichletEnergy_def]

/-- Nonnegativity $\mathcal{E}_{\mathrm{disc}}(\phi) \ge 0$ when $\gamma \ge 0$. -/
lemma discreteDirichletEnergy_nonneg [Fintype BEdge] {γ : BEdge → ℝ} (hγ : ∀ e, 0 ≤ γ e) (φ : V →
    ℝ) : 0 ≤ G.discreteDirichletEnergy γ φ := Finset.sum_nonneg fun e _ ↦ mul_nonneg
    (G.discreteEdgeConductance_nonneg (hγ e)) (sq_nonneg _)

/-- Invariance of `G.discreteDirichletEnergy` under the involution $\phi \mapsto 1 - \phi$. -/
@[simp] lemma discreteDirichletEnergy_one_sub [Fintype BEdge] (γ : BEdge → ℝ) (φ : V → ℝ) :
    G.discreteDirichletEnergy γ (fun v ↦ 1 - φ v) = G.discreteDirichletEnergy γ φ :=
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Translation invariance of `G.discreteDirichletEnergy` under adding a constant `c`. -/
lemma discreteDirichletEnergy_add_const [Fintype BEdge] (γ : BEdge → ℝ) (φ : V → ℝ) (c : ℝ) :
    G.discreteDirichletEnergy γ (fun v ↦ φ v + c) = G.discreteDirichletEnergy γ φ :=
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic homogeneity $\mathcal{E}_{\mathrm{disc}}(c \phi) = c^2
\mathcal{E}_{\mathrm{disc}}(\phi)$ of `G.discreteDirichletEnergy`. -/
lemma discreteDirichletEnergy_const_mul [Fintype BEdge] (γ : BEdge → ℝ) (c : ℝ) (φ : V → ℝ) :
    G.discreteDirichletEnergy γ (fun v ↦ c * φ v) = c ^ 2 * G.discreteDirichletEnergy γ φ := by
  rw [discreteDirichletEnergy_def, discreteDirichletEnergy_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuum Dirichlet energy $\mathcal{E}_{\mathrm{cont}}(u) = \sum_{e} \gamma(e) \int_0^{\ell_e}
((u \circ \iota_e)'(t))^2\,\mathrm{d}t$. -/
noncomputable def continuumDirichletEnergy [Fintype BEdge] (γ : BEdge → ℝ) (u : G.Point → ℝ) : ℝ :=
    ∑ e : BEdge, γ e * ∫ t in (0 : ℝ)..G.edgeLen e, deriv (fun s ↦ u (G.edgeMap e s)) t ^ 2

/-- Unfolding equation for `MetricGraph.continuumDirichletEnergy`. -/
lemma continuumDirichletEnergy_def [Fintype BEdge] (γ : BEdge → ℝ) (u : G.Point → ℝ) :
    G.continuumDirichletEnergy γ u = ∑ e : BEdge, γ e * ∫ t in (0 : ℝ)..G.edgeLen e, deriv (fun s ↦
    u (G.edgeMap e s)) t ^ 2 := rfl

/-- `continuumDirichletEnergy` is the diagonal of `edgeDirichletBilinear`. -/
theorem continuumDirichletEnergy_eq_edgeDirichletBilinear [Fintype BEdge] (γ : BEdge → ℝ) (u :
    G.Point → ℝ) : G.continuumDirichletEnergy γ u = G.edgeDirichletBilinear γ u u := by
  simp_rw [continuumDirichletEnergy_def, edgeDirichletBilinear_def, sq]

/-- Nonnegativity $\mathcal{E}_{\mathrm{cont}}(u) \ge 0$ when $\gamma \ge 0$. -/
lemma continuumDirichletEnergy_nonneg [Fintype BEdge] {γ : BEdge → ℝ} (hγ : ∀ e, 0 ≤ γ e) (u :
    G.Point → ℝ) : 0 ≤ G.continuumDirichletEnergy γ u := by
  rw [G.continuumDirichletEnergy_eq_edgeDirichletBilinear]
  exact G.edgeDirichletBilinear_self_nonneg hγ u

/-- Every constant observable has zero continuum Dirichlet energy. -/
@[simp] lemma continuumDirichletEnergy_const [Fintype BEdge] (γ : BEdge → ℝ) (c : ℝ) :
    G.continuumDirichletEnergy γ (fun _ ↦ c) = 0 := by simp [continuumDirichletEnergy_def]

/-- Profile evaluation of `continuumDirichletEnergy` when $u \circ \iota_e = U_e$. -/
theorem continuumDirichletEnergy_eq_of_eqOn [Fintype BEdge] (γ : BEdge → ℝ) {u : G.Point → ℝ} {U :
    BEdge → ℝ → ℝ} (hU : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t) :
    G.continuumDirichletEnergy γ u = ∑ e : BEdge, γ e * ∫ t in (0 : ℝ)..G.edgeLen e, deriv (U e) t ^
    2 := by
  rw [G.continuumDirichletEnergy_eq_edgeDirichletBilinear, G.edgeDirichletBilinear_eq_of_eqOn γ hU
    hU]; simp_rw [sq]

end ConductanceAndEnergies

private lemma affineProfile_contDiff (a b L : ℝ) : ContDiff ℝ 2 (fun t : ℝ ↦ a + (t / L) * (b - a))
    := contDiff_const.add ((contDiff_id.div_const L).mul contDiff_const)

private lemma deriv_affineProfile (a b L : ℝ) : deriv (fun t : ℝ ↦ a + (t / L) * (b - a)) = fun _ ↦
    (b - a) / L := funext fun t ↦ (((hasDerivAt_const t a).add (((hasDerivAt_id t).div_const
    L).mul_const (b - a))).congr_deriv (by ring)).deriv

private lemma edge_energy_decomp {U : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hU : ContDiff ℝ 1 U) : (∫ t in (0
    : ℝ)..L, deriv U t ^ 2) = (U L - U 0) ^ 2 / L + ∫ t in (0 : ℝ)..L, (deriv U t - (U L - U 0) / L)
    ^ 2 := by
  set m : ℝ := (U L - U 0) / L
  have hdU_cont : Continuous (deriv U) := hU.continuous_deriv le_rfl
  have hint_sq : IntervalIntegrable (fun t ↦ deriv U t ^ 2) volume 0 L := (hdU_cont.pow
    2).intervalIntegrable 0 L
  have hint_dU : IntervalIntegrable (deriv U) volume 0 L := hdU_cont.intervalIntegrable 0 L
  have hftc : ∫ t in (0 : ℝ)..L, deriv U t = U L - U 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hU.differentiable one_ne_zero
    x).hasDerivAt) hint_dU
  have hexp : (fun t ↦ (deriv U t - m) ^ 2) =
      fun t ↦ deriv U t ^ 2 - 2 * m * deriv U t + m ^ 2 := by ext t; ring
  have hrem : ∫ t in (0 : ℝ)..L, (deriv U t - m) ^ 2 =
      (∫ t in (0 : ℝ)..L, deriv U t ^ 2) - 2 * m * (U L - U 0) + L * m ^ 2 := by
    rw [hexp, intervalIntegral.integral_add (hint_sq.sub (hint_dU.const_mul (2 * m)))
      intervalIntegrable_const, intervalIntegral.integral_sub hint_sq (hint_dU.const_mul (2 * m)),
      intervalIntegral.integral_const_mul, hftc, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  rw [hrem]; dsimp only [m]; have hLne := hL.ne'; field_simp [hLne]; ring

section VariationalAndHarmonicTheorems

variable (G : MetricGraph V BEdge Ray)

/-- Edgewise $C^1$ observable predicate along all closed bounded edges $[0, \ell_e]$. -/
def HasC1EdgeProfiles (u : G.Point → ℝ) : Prop := ∃ U : BEdge → ℝ → ℝ, ∀ e, ContDiff ℝ 1 (U e) ∧ ∀ t
    ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t

/-- Unfolding equation for `MetricGraph.HasC1EdgeProfiles`. -/
lemma hasC1EdgeProfiles_def (u : G.Point → ℝ) : G.HasC1EdgeProfiles u = (∃ U : BEdge → ℝ → ℝ, ∀ e,
    ContDiff ℝ 1 (U e) ∧ ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t) := rfl

/-- Characterization of `G.HasC1EdgeProfiles u` via global $C^1$ edge extensions agreeing with `u`
on every closed bounded edge $[0, \ell_e]$. -/
@[simp, grind =] lemma hasC1EdgeProfiles_iff {u : G.Point → ℝ} : G.HasC1EdgeProfiles u ↔ ∃ U : BEdge
    → ℝ → ℝ, ∀ e, ContDiff ℝ 1 (U e) ∧ ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t :=
    Iff.rfl

/-- Every piecewise affine extension `G.affineExtension φ` admits $C^1$ edge profiles. -/
lemma hasC1EdgeProfiles_affineExtension (φ : V → ℝ) : G.HasC1EdgeProfiles (G.affineExtension φ) :=
    ⟨fun e t ↦ φ (G.src e) + (t / G.edgeLen e) * (φ (G.tgt e) - φ (G.src e)), fun e ↦
    ⟨(affineProfile_contDiff _ _ _).of_le one_le_two, fun _ ht ↦ G.affineExtension_edgeMap φ e ht⟩⟩

/-- Continuum Dirichlet energy of `G.affineExtension φ` equals `G.discreteDirichletEnergy γ φ`. -/
@[simp, grind =] theorem continuumDirichletEnergy_affineExtension [Fintype BEdge] (γ : BEdge → ℝ) (φ
    : V → ℝ) : G.continuumDirichletEnergy γ (G.affineExtension φ) = G.discreteDirichletEnergy γ φ :=
    by
  rw [G.continuumDirichletEnergy_eq_of_eqOn γ (U := fun e t ↦ φ (G.src e) + (t / G.edgeLen e) * (φ
    (G.tgt e) - φ (G.src e))) (fun e _ ht ↦ G.affineExtension_edgeMap φ e ht),
    discreteDirichletEnergy_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [deriv_affineProfile, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    discreteEdgeConductance_apply]
  have hLne := G.edgeLen_ne_zero e; field_simp [hLne]

/-- Variational lower bound $\mathcal{E}_{\mathrm{disc}}(\phi_u) \le \mathcal{E}_{\mathrm{cont}}(u)$
for $C^1$ edge profiles under $\gamma \ge 0$. -/
theorem discreteDirichletEnergy_le_continuumDirichletEnergy [Fintype BEdge] {γ : BEdge → ℝ} (hγ : ∀
    e, 0 ≤ γ e) {u : G.Point → ℝ} {U : BEdge → ℝ → ℝ} (hU1 : ∀ e, ContDiff ℝ 1 (U e)) (hU : ∀ e, ∀ t
    ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t) : G.discreteDirichletEnergy γ (fun v ↦ u
    (.vertex v)) ≤ G.continuumDirichletEnergy γ u := by
  rw [G.continuumDirichletEnergy_eq_of_eqOn γ hU, discreteDirichletEnergy_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h0 : u (.vertex (G.src e)) = U e 0 := by simpa using hU e 0 ⟨le_rfl, G.edgeLen_nonneg e⟩
  have hL : u (.vertex (G.tgt e)) = U e (G.edgeLen e) := by
    simpa using hU e (G.edgeLen e) ⟨G.edgeLen_nonneg e, le_rfl⟩
  rw [edge_energy_decomp (G.edgeLen_pos e) (hU1 e), mul_add, h0, hL, discreteEdgeConductance_apply,
    div_mul_eq_mul_div, mul_div_assoc]
  exact le_add_of_nonneg_right <| mul_nonneg (hγ e) <| intervalIntegral.integral_nonneg
    (G.edgeLen_nonneg e) fun _ _ ↦ sq_nonneg _

/-- Equality $\mathcal{E}_{\mathrm{cont}}(u) = \mathcal{E}_{\mathrm{disc}}(\phi_u)$ holds under
$\gamma > 0$ iff $u$ agrees with `affineExtension` along every closed edge. -/
theorem continuumDirichletEnergy_eq_discreteDirichletEnergy_iff [Fintype BEdge] {γ : BEdge → ℝ} (hγ
    : ∀ e, 0 < γ e) {u : G.Point → ℝ} {U : BEdge → ℝ → ℝ} (hU1 : ∀ e, ContDiff ℝ 1 (U e)) (hU : ∀ e,
    ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t) : G.continuumDirichletEnergy γ u =
    G.discreteDirichletEnergy γ (fun v ↦ u (.vertex v)) ↔ ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u
    (G.edgeMap e t) = G.affineExtension (fun v ↦ u (.vertex v)) (G.edgeMap e t) := by
  refine ⟨fun heq e t ht ↦ ?_, fun haff ↦ ?_⟩
  · have h0 (e' : BEdge) : u (.vertex (G.src e')) = U e' 0 := by
      simpa using hU e' 0 ⟨le_rfl, G.edgeLen_nonneg e'⟩
    have hL (e' : BEdge) : u (.vertex (G.tgt e')) = U e' (G.edgeLen e') := by
      simpa using hU e' (G.edgeLen e') ⟨G.edgeLen_nonneg e', le_rfl⟩
    have hrem_nn (e' : BEdge) : 0 ≤ γ e' * ∫ s in (0 : ℝ)..G.edgeLen e', (deriv (U e') s - (U e'
      (G.edgeLen e') - U e' 0) / G.edgeLen e') ^ 2 := mul_nonneg (hγ e').le <|
      intervalIntegral.integral_nonneg (G.edgeLen_nonneg e') fun _ _ ↦ sq_nonneg _
    have hsum_rem : (∑ e' : BEdge, γ e' * ∫ s in (0 : ℝ)..G.edgeLen e',
        (deriv (U e') s - (U e' (G.edgeLen e') - U e' 0) / G.edgeLen e') ^ 2) = 0 := by
      have h1 := G.continuumDirichletEnergy_eq_of_eqOn γ hU
      simp_rw [edge_energy_decomp (G.edgeLen_pos _) (hU1 _), mul_add, Finset.sum_add_distrib] at h1
      have hdisc : (∑ x : BEdge, γ x * ((U x (G.edgeLen x) - U x 0) ^ 2 / G.edgeLen x)) =
          G.discreteDirichletEnergy γ (fun v ↦ u (.vertex v)) := by
        rw [discreteDirichletEnergy_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [h0 x, hL x, discreteEdgeConductance_apply, div_mul_eq_mul_div, mul_div_assoc]
      linarith
    have hint0 : (∫ s in (0 : ℝ)..G.edgeLen e, (deriv (U e) s - (U e (G.edgeLen e) - U e 0) /
      G.edgeLen e) ^ 2) = 0 := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hrem_nn
      e').mp hsum_rem e (Finset.mem_univ e))).resolve_left (hγ e).ne'
    let g : ℝ → ℝ := fun s ↦ (deriv (U e) s - (U e (G.edgeLen e) - U e 0) / G.edgeLen e) ^ 2
    have hg_cont : Continuous g := (((hU1 e).continuous_deriv le_rfl).sub continuous_const).pow 2
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (G.edgeLen_nonneg e)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (hg_cont.intervalIntegrable 0 (G.edgeLen e))).mp
      hint0
    have heq_Ioc := MeasureTheory.Measure.eqOn_Ioc_of_ae_eq volume hae hg_cont.continuousOn
      continuousOn_const
    let R : ℝ → ℝ := fun s ↦ U e s - (U e 0 + (s / G.edgeLen e) * (U e (G.edgeLen e) - U e 0))
    have hR_cd : ContDiff ℝ 1 R := (hU1 e).sub ((affineProfile_contDiff _ _ _).of_le one_le_two)
    have hR_deriv : ∀ s ∈ Ioo 0 (G.edgeLen e), deriv R s = 0 := fun s hs ↦ by
      have hdR : HasDerivAt R (deriv (U e) s - (U e (G.edgeLen e) - U e 0) / G.edgeLen e) s := ((hU1
        e).differentiable one_ne_zero s).hasDerivAt.sub (((hasDerivAt_const s (U e 0)).add
        (((hasDerivAt_id s).div_const (G.edgeLen e)).mul_const (U e (G.edgeLen e) - U e
        0))).congr_deriv (by ring))
      rw [hdR.deriv]; exact sq_eq_zero_iff.mp (heq_Ioc ⟨hs.1, hs.2.le⟩)
    have hRt := eq_const_on_Icc_of_deriv_eq_zero hR_cd.continuous.continuousOn
      (hR_cd.differentiable one_ne_zero).differentiableOn hR_deriv t ht
    dsimp only [R] at hRt; rw [zero_div, zero_mul, add_zero, sub_self] at hRt
    rw [hU e t ht, G.affineExtension_edgeMap _ e ht, h0 e, hL e]; linarith
  · rw [← G.continuumDirichletEnergy_affineExtension γ (fun v ↦ u (.vertex v)),
    G.continuumDirichletEnergy_eq_of_eqOn γ hU, G.continuumDirichletEnergy_eq_of_eqOn γ fun e t ht ↦
    (haff e t ht).symm.trans (hU e t ht)]

/-- Outward derivative of `affineExtension φ` along an outgoing half-edge. -/
@[simp, grind =] theorem outwardDeriv_affineExtension_outEdge (φ : V → ℝ) {v : V} (e : BEdge) (he :
    G.src e = v) : G.outwardDeriv (G.affineExtension φ) (.outEdge e he) = (φ (G.tgt e) - φ v) /
    G.edgeLen e := by
  have hd := (affineProfile_contDiff (φ (G.src e)) (φ (G.tgt e)) (G.edgeLen e)).differentiable
    two_ne_zero 0
  rw [G.outwardDeriv_outEdge_eq he hd (fun t ht ↦ G.affineExtension_edgeMap φ e ht),
    deriv_affineProfile, he]

/-- Outward derivative of `affineExtension φ` along an incoming half-edge. -/
@[simp, grind =] theorem outwardDeriv_affineExtension_inEdge (φ : V → ℝ) {v : V} (e : BEdge) (he :
    G.tgt e = v) : G.outwardDeriv (G.affineExtension φ) (.inEdge e he) = (φ (G.src e) - φ v) /
    G.edgeLen e := by
  have hd := (affineProfile_contDiff (φ (G.src e)) (φ (G.tgt e)) (G.edgeLen e)).differentiable
    two_ne_zero (G.edgeLen e)
  rw [G.outwardDeriv_inEdge_eq he hd (fun t ht ↦ G.affineExtension_edgeMap φ e ht),
    deriv_affineProfile, he]; ring

/-- The $\tilde\gamma_v$-weighted Kirchhoff flux of `G.affineExtension φ` equals the discrete
conductance Laplacian at vertex $v$. -/
theorem kirchhoffFlux_affineExtension [Fintype BEdge] [IsEmpty Ray] [DecidableEq V] (γ : BEdge → ℝ)
    (φ : V → ℝ) (v : V) : G.kirchhoffFlux (G.compactHalfEdgeWeight (v := v) γ) (G.affineExtension φ)
    = (∑ e ∈ Finset.univ.filter (fun e : BEdge ↦ G.src e = v), G.discreteEdgeConductance γ e * (φ
    (G.tgt e) - φ v)) + (∑ e ∈ Finset.univ.filter (fun e : BEdge ↦ G.tgt e = v),
    G.discreteEdgeConductance γ e * (φ (G.src e) - φ v)) := by
  have : Fintype Ray := Fintype.ofIsEmpty
  have : Fintype (G.IncidHalfEdge v) := Fintype.ofEquiv _ (G.incidHalfEdgeEquivSum v).symm
  rw [G.kirchhoffFlux_eq_sum, ← Equiv.sum_comp (G.incidHalfEdgeEquivSum v).symm,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hray0 : (∑ x : { r : Ray // G.rayOrigin r = v }, G.compactHalfEdgeWeight γ
    ((G.incidHalfEdgeEquivSum v).symm (.inr (.inr x))) * G.outwardDeriv (G.affineExtension φ)
    ((G.incidHalfEdgeEquivSum v).symm (.inr (.inr x)))) = 0 := Finset.sum_eq_zero fun x _ ↦
    False.elim (IsEmpty.false x.1)
  rw [hray0, add_zero]; congr 1
  · refine (Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_).trans (Finset.sum_subtype (Finset.univ.filter
    fun e : BEdge ↦ G.src e = v) (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ
    _))) (fun e ↦ G.discreteEdgeConductance γ e * (φ (G.tgt e) - φ v))).symm
    simp only [incidHalfEdgeEquivSum_symm_inl, compactHalfEdgeWeight_outEdge,
      outwardDeriv_affineExtension_outEdge, discreteEdgeConductance_apply]; ring
  · refine (Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_).trans (Finset.sum_subtype (Finset.univ.filter
    fun e : BEdge ↦ G.tgt e = v) (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ
    _))) (fun e ↦ G.discreteEdgeConductance γ e * (φ (G.src e) - φ v))).symm
    simp only [incidHalfEdgeEquivSum_symm_inr_inl, compactHalfEdgeWeight_inEdge,
      outwardDeriv_affineExtension_inEdge, discreteEdgeConductance_apply]; ring

/-- Discrete conductance Laplacian of a vertex potential $\phi : V \to \mathbb{R}$ at $v \in V$. -/
noncomputable def discreteConductanceLaplacian [Fintype BEdge] (γ : BEdge → ℝ) (φ : V → ℝ) (v : V) :
    ℝ := by
  classical
  exact (∑ e ∈ Finset.univ.filter (fun e : BEdge ↦ G.src e = v), G.discreteEdgeConductance γ e * (φ
    (G.tgt e) - φ v)) + (∑ e ∈ Finset.univ.filter (fun e : BEdge ↦ G.tgt e = v),
    G.discreteEdgeConductance γ e * (φ (G.src e) - φ v))

/-- Unfolding equation for `MetricGraph.discreteConductanceLaplacian` using a `DecidableEq V`
instance. -/
lemma discreteConductanceLaplacian_def [Fintype BEdge] [DecidableEq V] (γ : BEdge → ℝ) (φ : V → ℝ)
    (v : V) : G.discreteConductanceLaplacian γ φ v = (∑ e ∈ Finset.univ.filter (fun e : BEdge ↦
    G.src e = v), G.discreteEdgeConductance γ e * (φ (G.tgt e) - φ v)) + (∑ e ∈ Finset.univ.filter
    (fun e : BEdge ↦ G.tgt e = v), G.discreteEdgeConductance γ e * (φ (G.src e) - φ v)) := by
  dsimp only [discreteConductanceLaplacian]; congr 1 <;> congr 1 <;> ext <;> simp

/-- Equality between the $\tilde\gamma_v$-weighted Kirchhoff flux of `G.affineExtension φ` and
`G.discreteConductanceLaplacian γ φ v` on any ray-free finite-edge metric multigraph. -/
lemma kirchhoffFlux_affineExtension_eq_discreteConductanceLaplacian [Fintype BEdge] [IsEmpty Ray]
    (γ : BEdge → ℝ) (φ : V → ℝ) (v : V) : G.kirchhoffFlux (G.compactHalfEdgeWeight (v := v) γ)
    (G.affineExtension φ) = G.discreteConductanceLaplacian γ φ v := by
  classical rw [G.kirchhoffFlux_affineExtension γ φ v, G.discreteConductanceLaplacian_def]

/-- Discrete-network harmonicity on an interior vertex subset $V_0 \subseteq V$. -/
def IsDiscreteConductanceHarmonicOn [Fintype BEdge] (γ : BEdge → ℝ) (V₀ : Set V) (φ : V → ℝ) : Prop
    := ∀ v ∈ V₀, G.discreteConductanceLaplacian γ φ v = 0

/-- Unfolding equation for `MetricGraph.IsDiscreteConductanceHarmonicOn`. -/
lemma isDiscreteConductanceHarmonicOn_def [Fintype BEdge] (γ : BEdge → ℝ) (V₀ : Set V) (φ : V → ℝ) :
    G.IsDiscreteConductanceHarmonicOn γ V₀ φ = (∀ v ∈ V₀, G.discreteConductanceLaplacian γ φ v = 0)
    := rfl

/-- Characterization of `G.IsDiscreteConductanceHarmonicOn γ V₀ φ` as vanishing of
`G.discreteConductanceLaplacian γ φ` on `V₀`. -/
@[simp, grind =] lemma isDiscreteConductanceHarmonicOn_iff [Fintype BEdge] {γ : BEdge → ℝ} {V₀ : Set
    V} {φ : V → ℝ} : G.IsDiscreteConductanceHarmonicOn γ V₀ φ ↔ ∀ v ∈ V₀,
    G.discreteConductanceLaplacian γ φ v = 0 := Iff.rfl

/-- Continuum $\gamma$-Kirchhoff harmonicity on an interior vertex subset $V_0 \subseteq V$. -/
def IsContinuumConductanceHarmonicOn (γ : BEdge → ℝ) (V₀ : Set V) (u : G.Point → ℝ) : Prop := (∃ U :
    BEdge → ℝ → ℝ, ∀ e, ContDiff ℝ 2 (U e) ∧ (∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t)
    ∧ ∀ t ∈ Ioo 0 (G.edgeLen e), deriv (deriv (U e)) t = 0) ∧ ∀ v ∈ V₀, G.kirchhoffFlux
    (G.compactHalfEdgeWeight (v := v) γ) u = 0

/-- Unfolding equation for `MetricGraph.IsContinuumConductanceHarmonicOn`. -/
lemma isContinuumConductanceHarmonicOn_def (γ : BEdge → ℝ) (V₀ : Set V) (u : G.Point → ℝ) :
    G.IsContinuumConductanceHarmonicOn γ V₀ u = ((∃ U : BEdge → ℝ → ℝ, ∀ e, ContDiff ℝ 2 (U e) ∧ (∀
    t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t) ∧ ∀ t ∈ Ioo 0 (G.edgeLen e), deriv (deriv (U
    e)) t = 0) ∧ ∀ v ∈ V₀, G.kirchhoffFlux (G.compactHalfEdgeWeight (v := v) γ) u = 0) := rfl

/-- Characterization of `G.IsContinuumConductanceHarmonicOn γ V₀ u` via harmonic $C^2$ edge
profiles and zero $\tilde\gamma_v$-weighted Kirchhoff flux on `V₀`. -/
@[simp, grind =] lemma isContinuumConductanceHarmonicOn_iff {γ : BEdge → ℝ} {V₀ : Set V} {u :
    G.Point → ℝ} : G.IsContinuumConductanceHarmonicOn γ V₀ u ↔ (∃ U : BEdge → ℝ → ℝ, ∀ e, ContDiff ℝ
    2 (U e) ∧ (∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t) ∧ ∀ t ∈ Ioo 0 (G.edgeLen e),
    deriv (deriv (U e)) t = 0) ∧ ∀ v ∈ V₀, G.kirchhoffFlux (G.compactHalfEdgeWeight (v := v) γ) u =
    0 := Iff.rfl

private lemma discreteDirichletEnergy_add_perturbation [Fintype V] [Fintype BEdge] [IsEmpty Ray] (γ
    : BEdge → ℝ) (φ ψ : V → ℝ) : G.discreteDirichletEnergy γ (φ + ψ) - G.discreteDirichletEnergy γ φ
    = -2 * (∑ v : V, ψ v * G.discreteConductanceLaplacian γ φ v) + G.discreteDirichletEnergy γ ψ :=
    by
  have hsum := G.sum_finsum_incidHalfEdge_eq_sum_edges (fun v h ↦ ψ v * (G.compactHalfEdgeWeight γ h
    * G.outwardDeriv (G.affineExtension φ) h))
  have hlhs : (∑ v : V, ∑ᶠ h : G.IncidHalfEdge v, ψ v * (G.compactHalfEdgeWeight γ h *
    G.outwardDeriv (G.affineExtension φ) h)) = ∑ v : V, ψ v * G.discreteConductanceLaplacian γ φ v
    :=
    Finset.sum_congr rfl fun v _ ↦ by
      rw [← mul_finsum, ← kirchhoffFlux_def,
        G.kirchhoffFlux_affineExtension_eq_discreteConductanceLaplacian]
  rw [hlhs] at hsum
  rw [hsum, discreteDirichletEnergy_def, discreteDirichletEnergy_def, discreteDirichletEnergy_def, ←
    Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Pi.add_apply, compactHalfEdgeWeight_outEdge, compactHalfEdgeWeight_inEdge,
    outwardDeriv_affineExtension_outEdge, outwardDeriv_affineExtension_inEdge,
    discreteEdgeConductance_apply]
  have hLne := G.edgeLen_ne_zero e; field_simp [hLne]; ring

private lemma kirchhoffFlux_eq_of_eqOn_affine [IsEmpty Ray] (γ : BEdge → ℝ) {u : G.Point → ℝ} {φ : V
    → ℝ} (haff : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = G.affineExtension φ (G.edgeMap
    e t)) (v : V) : G.kirchhoffFlux (G.compactHalfEdgeWeight (v := v) γ) u = G.kirchhoffFlux
    (G.compactHalfEdgeWeight (v := v) γ) (G.affineExtension φ) := by
  refine finsum_congr fun h ↦ congrArg (G.compactHalfEdgeWeight γ h * ·) ?_
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨r, _⟩
  · have hd := (affineProfile_contDiff (φ (G.src e)) (φ (G.tgt e)) (G.edgeLen e)).differentiable
      two_ne_zero 0
    rw [G.outwardDeriv_outEdge_eq rfl hd (fun t ht ↦ (haff e t ht).trans (G.affineExtension_edgeMap
      φ e ht)), G.outwardDeriv_outEdge_eq rfl hd (fun t ht ↦ G.affineExtension_edgeMap φ e ht)]
  · have hd := (affineProfile_contDiff (φ (G.src e)) (φ (G.tgt e)) (G.edgeLen e)).differentiable
      two_ne_zero (G.edgeLen e)
    rw [G.outwardDeriv_inEdge_eq rfl hd (fun t ht ↦ (haff e t ht).trans (G.affineExtension_edgeMap φ
      e ht)), G.outwardDeriv_inEdge_eq rfl hd (fun t ht ↦ G.affineExtension_edgeMap φ e ht)]
  · exact False.elim (IsEmpty.false r)

/-- Three-way `List.TFAE` equivalence between continuum $\gamma$-Kirchhoff harmonicity on $V_0$,
edgewise affine agreement with a discrete-network harmonic potential on $V_0$, and continuum
Dirichlet energy minimization among edgewise $C^1$ observables matching $u$ on $V \setminus V_0$. -/
theorem continuumConductanceHarmonicOn_tfae [Finite V] [Fintype BEdge] [IsEmpty Ray] {γ : BEdge →
    ℝ} (hγ : ∀ e, 0 < γ e) (V₀ : Set V) {u : G.Point → ℝ} (huC1 : G.HasC1EdgeProfiles u) : List.TFAE
    [G.IsContinuumConductanceHarmonicOn γ V₀ u, (∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) =
    G.affineExtension (fun v ↦ u (.vertex v)) (G.edgeMap e t)) ∧ G.IsDiscreteConductanceHarmonicOn γ
    V₀ (fun v ↦ u (.vertex v)), ∀ w : G.Point → ℝ, G.HasC1EdgeProfiles w → (∀ v, v ∉ V₀ → w (.vertex
    v) = u (.vertex v)) → G.continuumDirichletEnergy γ u ≤ G.continuumDirichletEnergy γ w] := by
  classical
  cases nonempty_fintype V
  set φ_u : V → ℝ := fun v ↦ u (.vertex v)
  have h12 : G.IsContinuumConductanceHarmonicOn γ V₀ u → (∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u
    (G.edgeMap e t) = G.affineExtension φ_u (G.edgeMap e t)) ∧
      G.IsDiscreteConductanceHarmonicOn γ V₀ φ_u := by
    rintro ⟨⟨U, hU⟩, hflux⟩
    have haff : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e),
        u (G.edgeMap e t) = G.affineExtension φ_u (G.edgeMap e t) := fun e t ht ↦ by
      have h0 : U e 0 = φ_u (G.src e) := by
        simpa [φ_u] using ((hU e).2.1 0 ⟨le_rfl, G.edgeLen_nonneg e⟩).symm
      have hL : U e (G.edgeLen e) = φ_u (G.tgt e) := by
        simpa [φ_u] using ((hU e).2.1 (G.edgeLen e) ⟨G.edgeLen_nonneg e, le_rfl⟩).symm
      rw [(hU e).2.1 t ht, eq_affine_on_Icc_of_second_deriv_eq_zero (G.edgeLen_pos e)
        (hU e).1.continuous.continuousOn ((hU e).1.differentiable two_ne_zero).differentiableOn
        (hU e).1.differentiable_deriv_two.differentiableOn (hU e).2.2 t ht, h0, hL,
        G.affineExtension_edgeMap φ_u e ht, mul_comm (_ - _) _]
    refine ⟨haff, fun v hv ↦ ?_⟩
    rw [← G.kirchhoffFlux_affineExtension_eq_discreteConductanceLaplacian, ←
      G.kirchhoffFlux_eq_of_eqOn_affine γ haff v, hflux v hv]
  have h23 : ((∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = G.affineExtension φ_u (G.edgeMap
    e t)) ∧ G.IsDiscreteConductanceHarmonicOn γ V₀ φ_u) → ∀ w : G.Point → ℝ, G.HasC1EdgeProfiles w →
    (∀ v, v ∉ V₀ → w (.vertex v) = u (.vertex v)) →
        G.continuumDirichletEnergy γ u ≤ G.continuumDirichletEnergy γ w := by
    rintro ⟨haff, hdisc⟩ w ⟨W, hW⟩ hbdry; obtain ⟨U, hU⟩ := huC1
    rw [(G.continuumDirichletEnergy_eq_discreteDirichletEnergy_iff hγ (fun e ↦ (hU e).1) (fun e ↦
      (hU e).2)).mpr haff]
    refine le_trans ?_ (G.discreteDirichletEnergy_le_continuumDirichletEnergy (fun e ↦ (hγ e).le)
      (fun e ↦ (hW e).1) (fun e ↦ (hW e).2))
    let ψ : V → ℝ := fun v ↦ w (.vertex v) - φ_u v
    have hφw : (fun v ↦ w (.vertex v)) = φ_u + ψ := by ext v; dsimp [ψ, φ_u]; ring
    have hdiff := G.discreteDirichletEnergy_add_perturbation γ φ_u ψ
    have hvan : ∑ v : V, ψ v * G.discreteConductanceLaplacian γ φ_u v = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        by_cases hv : v ∈ V₀
        · rw [hdisc v hv, mul_zero]
        · dsimp only [ψ, φ_u]; rw [hbdry v hv, sub_self, zero_mul]
    rw [hφw]; rw [hvan, mul_zero, zero_add] at hdiff
    linarith [G.discreteDirichletEnergy_nonneg (fun e ↦ (hγ e).le) ψ]
  have h32 : (∀ w : G.Point → ℝ, G.HasC1EdgeProfiles w → (∀ v, v ∉ V₀ → w (.vertex v) = u (.vertex
    v)) → G.continuumDirichletEnergy γ u ≤ G.continuumDirichletEnergy γ w) → (∀ e, ∀ t ∈ Icc 0
    (G.edgeLen e), u (G.edgeMap e t) = G.affineExtension φ_u (G.edgeMap e t)) ∧
      G.IsDiscreteConductanceHarmonicOn γ V₀ φ_u := by
    intro hmin; obtain ⟨U, hU⟩ := huC1
    have hle := hmin (G.affineExtension φ_u) (G.hasC1EdgeProfiles_affineExtension φ_u) (fun _ _ ↦
      rfl)
    rw [G.continuumDirichletEnergy_affineExtension] at hle
    have heq_ext := le_antisymm hle (G.discreteDirichletEnergy_le_continuumDirichletEnergy (fun e ↦
      (hγ e).le) (fun e ↦ (hU e).1) (fun e ↦ (hU e).2))
    refine ⟨(G.continuumDirichletEnergy_eq_discreteDirichletEnergy_iff hγ (fun e ↦ (hU e).1) (fun e
      ↦ (hU e).2)).mp heq_ext, fun v₀ hv₀ ↦ ?_⟩
    set L₀ := G.discreteConductanceLaplacian γ φ_u v₀
    by_contra hL₀_ne
    let δ (v : V) : ℝ := if v = v₀ then 1 else 0
    have hEδ : 0 ≤ G.discreteDirichletEnergy γ δ := G.discreteDirichletEnergy_nonneg (fun e ↦ (hγ
      e).le) δ
    let ε : ℝ := L₀ / (G.discreteDirichletEnergy γ δ + 1)
    let ψ : V → ℝ := fun v ↦ ε * δ v
    have hmin_w := hmin (G.affineExtension (φ_u + ψ)) (G.hasC1EdgeProfiles_affineExtension (φ_u +
      ψ))
      (fun v hv ↦ by simp [ψ, δ, show v ≠ v₀ from fun h ↦ hv (h ▸ hv₀), φ_u])
    rw [G.continuumDirichletEnergy_affineExtension, heq_ext] at hmin_w
    have hdiff := G.discreteDirichletEnergy_add_perturbation γ φ_u ψ
    have hsum_ψ : ∑ v : V, ψ v * G.discreteConductanceLaplacian γ φ_u v = ε * L₀ := by
      rw [Finset.sum_eq_single v₀ (fun v _ hv ↦ by simp [ψ, δ, hv])
        (fun h ↦ False.elim (h (Finset.mem_univ v₀)))]; simp [ψ, δ, L₀]
    rw [hsum_ψ, G.discreteDirichletEnergy_const_mul γ ε δ] at hdiff
    have hden : 0 < G.discreteDirichletEnergy γ δ + 1 := by linarith
    have hcalc : -2 * (ε * L₀) + ε ^ 2 * G.discreteDirichletEnergy γ δ = -(L₀ ^ 2 *
      (G.discreteDirichletEnergy γ δ + 2)) /
          (G.discreteDirichletEnergy γ δ + 1) ^ 2 := by
      dsimp only [ε]; field_simp [hden.ne']; ring
    have hneg : -2 * (ε * L₀) + ε ^ 2 * G.discreteDirichletEnergy γ δ < 0 := by
      rw [hcalc]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hL₀_ne) (by
        linarith))) (sq_pos_of_pos hden)
    linarith
  have h21 : ((∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = G.affineExtension φ_u (G.edgeMap
    e t)) ∧ G.IsDiscreteConductanceHarmonicOn γ V₀ φ_u) →
      G.IsContinuumConductanceHarmonicOn γ V₀ u := by
    rintro ⟨haff, hdisc⟩
    refine ⟨⟨fun e t ↦ φ_u (G.src e) + (t / G.edgeLen e) * (φ_u (G.tgt e) - φ_u (G.src e)), fun e ↦
      ⟨affineProfile_contDiff _ _ _, fun t ht ↦ (haff e t ht).trans (G.affineExtension_edgeMap φ_u e
      ht),
        fun t _ ↦ by rw [deriv_affineProfile, deriv_const]⟩⟩, fun v hv ↦ ?_⟩
    rw [G.kirchhoffFlux_eq_of_eqOn_affine γ haff v,
      G.kirchhoffFlux_affineExtension_eq_discreteConductanceLaplacian, hdisc v hv]
  tfae_have 1 → 2 := h12; tfae_have 2 → 3 := h23; tfae_have 3 → 2 := h32; tfae_have 2 → 1 := h21
  tfae_finish

/-- Pairwise `iff` between continuum Kirchhoff harmonicity on $V_0$ and discrete harmonicity of
the affine vertex-trace extension. -/
theorem isContinuumConductanceHarmonicOn_iff_affine_and_discrete [Finite V] [Fintype BEdge]
    [IsEmpty Ray] {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ e) (V₀ : Set V) {u : G.Point → ℝ} (huC1 :
    G.HasC1EdgeProfiles u) : G.IsContinuumConductanceHarmonicOn γ V₀ u ↔ (∀ e, ∀ t ∈ Icc 0
    (G.edgeLen e), u (G.edgeMap e t) = G.affineExtension (fun v ↦ u (.vertex v)) (G.edgeMap e t)) ∧
    G.IsDiscreteConductanceHarmonicOn γ V₀ (fun v ↦ u (.vertex v)) :=
    (G.continuumConductanceHarmonicOn_tfae hγ V₀ huC1).out 1 2 rfl rfl

/-- Pairwise `iff` between continuum Kirchhoff harmonicity on $V_0$ and continuum Dirichlet
minimization under fixed boundary values on $V \setminus V_0$. -/
theorem isContinuumConductanceHarmonicOn_iff_min_energy [Finite V] [Fintype BEdge] [IsEmpty Ray] {γ
    : BEdge → ℝ} (hγ : ∀ e, 0 < γ e) (V₀ : Set V) {u : G.Point → ℝ} (huC1 : G.HasC1EdgeProfiles u) :
    G.IsContinuumConductanceHarmonicOn γ V₀ u ↔ ∀ w : G.Point → ℝ, G.HasC1EdgeProfiles w → (∀ v, v ∉
    V₀ → w (.vertex v) = u (.vertex v)) → G.continuumDirichletEnergy γ u ≤
    G.continuumDirichletEnergy γ w := (G.continuumConductanceHarmonicOn_tfae hγ V₀ huC1).out 1 3 rfl
    rfl

end VariationalAndHarmonicTheorems

/-- Nontrivial positive and negative witnesses on `unitTwoBridgeGraph` for
`MetricGraph.HasC1EdgeProfiles`: the affine extension of a nonconstant vertex potential admits $C^1$
edge profiles, whereas the vertex-indicator observable fails `HasC1EdgeProfiles`. -/
theorem exists_hasC1EdgeProfiles_witnesses_nontrivial :
    ∃ (G : MetricGraph Bool Bool Empty) (_ : Nontrivial G.Point) (uPos uNeg : G.Point → ℝ),
      G.HasC1EdgeProfiles uPos ∧ ¬ G.HasC1EdgeProfiles uNeg := by
  let G := unitTwoBridgeGraph
  let uPos : G.Point → ℝ := G.affineExtension (fun b ↦ if b then 1 else 0)
  let uNeg : G.Point → ℝ := fun
    | .vertex _ => 1
    | .edge _ _ => 0
    | .ray r _ => Empty.elim r
  refine ⟨G, inferInstance, uPos, uNeg, G.hasC1EdgeProfiles_affineExtension _, fun ⟨U, hU⟩ ↦ ?_⟩
  have hcont : Continuous (U false) := (hU false).1.continuous
  have h0 : U false 0 = 1 := by
    have := ((hU false).2 0 ⟨le_rfl, zero_le_one⟩).symm
    simpa [G, uNeg] using this
  have hzero : ∀ t ∈ Ioo (0 : ℝ) 1, U false t = 0 := fun t ht ↦ by
    have := ((hU false).2 t ⟨ht.1.le, ht.2.le⟩).symm
    rw [G.edgeMap_of_mem_Ioo false ht] at this
    exact this
  have htend0 : Tendsto (U false) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using (hzero t ht).symm
  have htend1 : Tendsto (U false) (𝓝[>] 0) (𝓝 1) :=
    h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact zero_ne_one (tendsto_nhds_unique htend0 htend1)

end MetricGraph
