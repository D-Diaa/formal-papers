module

public import PaperLib.Dynamics.Flow.SlowManifold
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Evolutionary Slow-Manifold Systems, Sectorial Resolvent Bridges, and Reduction Predicates

Canonical unbundled Banach-space foundations for evolutionary slow-manifold systems
$\partial_t j(v) = \mathcal{F}(v, p)$, $\mathcal{B}(v, p) = 0$ over open $U_{\mathrm{adm}}
\subseteq U$: parameter-slice neighborhoods, equilibrium regularity and semilinear splitting,
dissipative and sectorial slow systems (with $W$-factoring amplitude gauges and elliptic
boundary-lifting resolvent smoothing), a (under standard Lean axioms) bridge from bounded
`Dynamics.HasFastSpectralGap`
to `Dynamics.IsSectorialSlowSystem`, and evolutionary residuals, invariant charts, trajectories,
and reduction predicates.

## Main declarations

* `Dynamics.parameterSliceSet`, `Dynamics.admissibleEquilSet`, `Dynamics.IsSmoothNearEquilSet`,
  `Dynamics.IsSemilinearNearEquilSet`, `Dynamics.IsSemilinearNearEquilSet.isSmoothNearEquilSet`,
  `Dynamics.isSemilinearNearEquilSet_of_id_zero`, `Dynamics.IsDissipativeSlowSystem`,
  `Dynamics.IsSectorialSlowSystem`, `Dynamics.IsDissipativeSlowSystem.exists_resolvent_norm_bound`,
  `Dynamics.IsDissipativeSlowSystem.not_complex_eigenpair`,
  `Dynamics.IsSectorialSlowSystem.existsUnique_bordered_resolvent`,
  `Dynamics.IsSectorialSlowSystem.exists_ampGauge_factor`,
  `Dynamics.IsSectorialSlowSystem.exists_boundaryLifting_bound`,
  `Dynamics.isDissipativeSlowSystem_of_hasFastSpectralGap`,
  `Dynamics.isSectorialSlowSystem_of_hasFastSpectralGap`.
* `Dynamics.evolutionaryTangencyResidual`, `Dynamics.evolutionaryBoundaryResidual`,
  `Dynamics.IsInvariantEvolutionaryChartOn`, `Dynamics.IsAdmissibleEvolutionaryTrajectory`,
  `Dynamics.IsAsymptoticSlowChartApprox`, `Dynamics.HasUniformResidualErrorTransfer`,
  `Dynamics.HasSlowManifoldEmergence`, `Dynamics.HasSlowManifoldResidualApprox`,
  `Dynamics.IsSlowManifoldReductionChart`.
-/

@[expose] public section

namespace Dynamics

open Set Filter MeasureTheory
open scoped Topology

/-! ### Parameter-slice neighborhoods and equilibrium locus -/

section ParameterSliceAndEquilibrium
/-- Parameter-radius neighborhood $\{(u, p) : u \in U_{\mathrm{adm}} \wedge \|p\| < r(u)\}$. -/
def parameterSliceSet {U P : Type*} [Norm P] (Uadm : Set U) (r : U → ℝ) : Set (U × P) :=
  {up : U × P | up.1 ∈ Uadm ∧ ‖up.2‖ < r up.1}

/-- Definitional expansion of `Dynamics.parameterSliceSet`. -/
lemma parameterSliceSet_def {U P : Type*} [Norm P] (Uadm : Set U) (r : U → ℝ) :
    parameterSliceSet (P := P) Uadm r = {up : U × P | up.1 ∈ Uadm ∧ ‖up.2‖ < r up.1} := rfl

/-- Membership criterion for `Dynamics.parameterSliceSet`. -/
@[simp, grind =]
lemma mem_parameterSliceSet_iff {U P : Type*} [Norm P] (Uadm : Set U) (r : U → ℝ) (up : U × P) :
    up ∈ parameterSliceSet (P := P) Uadm r ↔ up.1 ∈ Uadm ∧ ‖up.2‖ < r up.1 := Iff.rfl

/-- If $u \in U_{\mathrm{adm}}$ and $0 < r(u)$, then $(u, 0) \in \Omega(U_{\mathrm{adm}}, r)$. -/
lemma zero_mem_parameterSliceSet {U P : Type*} [SeminormedAddCommGroup P] {Uadm : Set U}
    {r : U → ℝ} {u : U} (hu : u ∈ Uadm) (hr : 0 < r u) :
    (u, (0 : P)) ∈ parameterSliceSet (P := P) Uadm r := by simp [hu, hr]

/-- If $u \in U_{\mathrm{adm}}$ and $0 < r(u)$, then $(u, p) \in \Omega(U_{\mathrm{adm}}, r)$
eventually as $p \to 0$. -/
lemma eventually_mem_parameterSliceSet_nhds_zero {U P : Type*} [SeminormedAddCommGroup P]
    {Uadm : Set U} {r : U → ℝ} {u : U} (hu : u ∈ Uadm) (hr : 0 < r u) :
    ∀ᶠ p : P in 𝓝 0, (u, p) ∈ parameterSliceSet (P := P) Uadm r := by
  filter_upwards [Metric.ball_mem_nhds (0 : P) hr] with p hp
  rw [Metric.mem_ball, dist_zero_right] at hp; exact ⟨hu, hp⟩

/-- On open $U_{\mathrm{adm}}$ with continuous $r$, membership persists for $u'$ near $u$. -/
lemma eventually_mem_parameterSliceSet_nhds_amp {U P : Type*} [TopologicalSpace U] [Norm P]
    {Uadm : Set U} {r : U → ℝ} (hopen : IsOpen Uadm) (hcont : ContinuousOn r Uadm)
    {u : U} {p : P} (hmem : (u, p) ∈ parameterSliceSet (P := P) Uadm r) :
    ∀ᶠ u' : U in 𝓝 u, (u', p) ∈ parameterSliceSet (P := P) Uadm r := by
  have hu := hopen.mem_nhds hmem.1
  filter_upwards [hu, ((hcont u hmem.1).continuousAt hu).eventually (lt_mem_nhds hmem.2)]
    with u' hu' hlt'; exact ⟨hu', hlt'⟩

/-- Openness of $\Omega(U_{\mathrm{adm}}, r)$ for open $U_{\mathrm{adm}}$ and continuous $r$. -/
lemma isOpen_parameterSliceSet {U P : Type*} [TopologicalSpace U] [SeminormedAddCommGroup P]
    {Uadm : Set U} {r : U → ℝ} (hopen : IsOpen Uadm) (hcont : ContinuousOn r Uadm) :
    IsOpen (parameterSliceSet (P := P) Uadm r) := by
  rw [isOpen_iff_mem_nhds]; rintro ⟨u, p⟩ ⟨hu, hp⟩
  have hu_nhds := hopen.mem_nhds hu
  have hprod : ∀ᶠ up : U × P in 𝓝 (u, p),
      (up.1 ∈ Uadm ∧ ‖p‖ + (r u - ‖p‖) / 2 < r up.1) ∧ ‖up.2‖ < ‖p‖ + (r u - ‖p‖) / 2 := by
    rw [nhds_prod_eq]
    exact ((eventually_mem_set.mpr hu_nhds).and (((hcont u hu).continuousAt hu_nhds).eventually
      (lt_mem_nhds (by linarith)))).prod_mk
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith)))
  filter_upwards [hprod] with ⟨u', p'⟩ ⟨⟨hu', hru'⟩, hp'⟩; exact ⟨hu', hp'.trans hru'⟩

/-- Admissible equilibrium locus $\{(\iota_V(u), 0) : u \in U_{\mathrm{adm}}\}$. -/
def admissibleEquilSet {U P V : Type*} [Zero P] (Uadm : Set U) (ιV : U → V) : Set (V × P) :=
  (fun u ↦ (ιV u, (0 : P))) '' Uadm

/-- Definitional expansion of `Dynamics.admissibleEquilSet`. -/
lemma admissibleEquilSet_def {U P V : Type*} [Zero P] (Uadm : Set U) (ιV : U → V) :
    admissibleEquilSet (P := P) Uadm ιV = (fun u ↦ (ιV u, (0 : P))) '' Uadm := rfl

/-- Membership criterion for `Dynamics.admissibleEquilSet`. -/
@[simp, grind =]
lemma mem_admissibleEquilSet_iff {U P V : Type*} [Zero P] (Uadm : Set U) (ιV : U → V)
    (vp : V × P) :
    vp ∈ admissibleEquilSet (P := P) Uadm ιV ↔ ∃ u ∈ Uadm, ιV u = vp.1 ∧ vp.2 = 0 := by
  rw [admissibleEquilSet_def, mem_image]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, congr_arg Prod.fst heq, (congr_arg Prod.snd heq).symm⟩,
    fun ⟨u, hu, h1, h2⟩ ↦ ⟨u, hu, Prod.ext h1 h2.symm⟩⟩

section SmoothNearEquil
variable {U P V W B : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]
/-- $C^m$-smoothness of $(\mathcal{F}, \mathcal{B})$ on an open neighborhood of
$\mathbb{E}_0(U_{\mathrm{adm}})$. -/
def IsSmoothNearEquilSet (Uadm : Set U) (ιV : U → V) (F : V × P → W) (Bop : V × P → B)
    (m : ℕ) : Prop :=
  ∃ Ω₀ : Set (V × P), IsOpen Ω₀ ∧ admissibleEquilSet Uadm ιV ⊆ Ω₀ ∧
    ContDiffOn ℝ m F Ω₀ ∧ ContDiffOn ℝ m Bop Ω₀

/-- Definitional expansion of `Dynamics.IsSmoothNearEquilSet`. -/
lemma isSmoothNearEquilSet_def (Uadm : Set U) (ιV : U → V) (F : V × P → W) (Bop : V × P → B)
    (m : ℕ) : IsSmoothNearEquilSet Uadm ιV F Bop m = (∃ Ω₀ : Set (V × P), IsOpen Ω₀ ∧
      admissibleEquilSet Uadm ιV ⊆ Ω₀ ∧ ContDiffOn ℝ m F Ω₀ ∧ ContDiffOn ℝ m Bop Ω₀) := rfl

/-- Equivalence characterization of `Dynamics.IsSmoothNearEquilSet`. -/
@[simp, grind =]
lemma isSmoothNearEquilSet_iff (Uadm : Set U) (ιV : U → V) (F : V × P → W) (Bop : V × P → B)
    (m : ℕ) : IsSmoothNearEquilSet Uadm ιV F Bop m ↔ ∃ Ω₀ : Set (V × P), IsOpen Ω₀ ∧
      admissibleEquilSet Uadm ιV ⊆ Ω₀ ∧ ContDiffOn ℝ m F Ω₀ ∧ ContDiffOn ℝ m Bop Ω₀ := Iff.rfl

/-- Monotonicity of `Dynamics.IsSmoothNearEquilSet` in the regularity order $m$. -/
lemma IsSmoothNearEquilSet.of_le {Uadm : Set U} {ιV : U → V} {F : V × P → W} {Bop : V × P → B}
    {m₁ m₂ : ℕ} (h : IsSmoothNearEquilSet Uadm ιV F Bop m₂) (hle : m₁ ≤ m₂) :
    IsSmoothNearEquilSet Uadm ιV F Bop m₁ :=
  let ⟨Ω₀, hopen, hsub, hF, hB⟩ := h
  ⟨Ω₀, hopen, hsub, hF.of_le (by exact_mod_cast hle), hB.of_le (by exact_mod_cast hle)⟩
end SmoothNearEquil

section SemilinearNearEquil
variable {U P V W B : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]
/-- $C^m$ semilinear splitting of $(\mathcal{F}, \mathcal{B})$ near
$\mathbb{E}_0(U_{\mathrm{adm}})$: on an open neighborhood of $\mathbb{E}_0(U_{\mathrm{adm}})$,
$\mathcal{F}(v, p) = A(\Pi_V v) v + N_{\mathcal{F}}(j v, p)$ and
$\mathcal{B}(v, p) = B_{\mathrm{lin}} v + N_{\mathcal{B}}(j v, p)$ with $C^m$-smooth principal
part $A$, fixed linear boundary operator $B_{\mathrm{lin}}$, and $C^m$-smooth lower-order
nonlinearities $(N_{\mathcal{F}}, N_{\mathcal{B}})$ factoring through $j \colon V \to W$. -/
def IsSemilinearNearEquilSet (Uadm : Set U) (j : V →L[ℝ] W) (πV : V →L[ℝ] U)
    (ιV : U → V) (F : V × P → W) (Bop : V × P → B) (m : ℕ) : Prop :=
  ∃ (ΩW : Set (W × P)) (A : U → V →L[ℝ] W) (Blin : V →L[ℝ] B)
    (NF : W × P → W) (NB : W × P → B),
    IsOpen ΩW ∧ (∀ u ∈ Uadm, (j (ιV u), (0 : P)) ∈ ΩW) ∧
    ContDiffOn ℝ m A Uadm ∧ ContDiffOn ℝ m NF ΩW ∧ ContDiffOn ℝ m NB ΩW ∧
    ∃ Ω₀ : Set (V × P), IsOpen Ω₀ ∧ admissibleEquilSet Uadm ιV ⊆ Ω₀ ∧
      ∀ vp ∈ Ω₀, πV vp.1 ∈ Uadm ∧ (j vp.1, vp.2) ∈ ΩW ∧
        F vp = A (πV vp.1) vp.1 + NF (j vp.1, vp.2) ∧
        Bop vp = Blin vp.1 + NB (j vp.1, vp.2)

/-- Definitional expansion of `Dynamics.IsSemilinearNearEquilSet`. -/
lemma isSemilinearNearEquilSet_def (Uadm : Set U) (j : V →L[ℝ] W) (πV : V →L[ℝ] U)
    (ιV : U → V) (F : V × P → W) (Bop : V × P → B) (m : ℕ) :
    IsSemilinearNearEquilSet Uadm j πV ιV F Bop m =
  (∃ (ΩW : Set (W × P)) (A : U → V →L[ℝ] W) (Blin : V →L[ℝ] B)
    (NF : W × P → W) (NB : W × P → B),
    IsOpen ΩW ∧ (∀ u ∈ Uadm, (j (ιV u), (0 : P)) ∈ ΩW) ∧
    ContDiffOn ℝ m A Uadm ∧ ContDiffOn ℝ m NF ΩW ∧ ContDiffOn ℝ m NB ΩW ∧
    ∃ Ω₀ : Set (V × P), IsOpen Ω₀ ∧ admissibleEquilSet Uadm ιV ⊆ Ω₀ ∧
      ∀ vp ∈ Ω₀, πV vp.1 ∈ Uadm ∧ (j vp.1, vp.2) ∈ ΩW ∧
        F vp = A (πV vp.1) vp.1 + NF (j vp.1, vp.2) ∧
        Bop vp = Blin vp.1 + NB (j vp.1, vp.2)) := rfl

/-- Equivalence characterization of `Dynamics.IsSemilinearNearEquilSet`. -/
@[grind =]
lemma isSemilinearNearEquilSet_iff (Uadm : Set U) (j : V →L[ℝ] W) (πV : V →L[ℝ] U)
    (ιV : U → V) (F : V × P → W) (Bop : V × P → B) (m : ℕ) :
    IsSemilinearNearEquilSet Uadm j πV ιV F Bop m ↔
  ∃ (ΩW : Set (W × P)) (A : U → V →L[ℝ] W) (Blin : V →L[ℝ] B)
    (NF : W × P → W) (NB : W × P → B),
    IsOpen ΩW ∧ (∀ u ∈ Uadm, (j (ιV u), (0 : P)) ∈ ΩW) ∧
    ContDiffOn ℝ m A Uadm ∧ ContDiffOn ℝ m NF ΩW ∧ ContDiffOn ℝ m NB ΩW ∧
    ∃ Ω₀ : Set (V × P), IsOpen Ω₀ ∧ admissibleEquilSet Uadm ιV ⊆ Ω₀ ∧
      ∀ vp ∈ Ω₀, πV vp.1 ∈ Uadm ∧ (j vp.1, vp.2) ∈ ΩW ∧
        F vp = A (πV vp.1) vp.1 + NF (j vp.1, vp.2) ∧
        Bop vp = Blin vp.1 + NB (j vp.1, vp.2) := Iff.rfl

/-- Monotonicity of `Dynamics.IsSemilinearNearEquilSet` in the regularity order $m$. -/
lemma IsSemilinearNearEquilSet.of_le {Uadm : Set U} {j : V →L[ℝ] W} {πV : V →L[ℝ] U}
    {ιV : U → V} {F : V × P → W} {Bop : V × P → B} {m₁ m₂ : ℕ}
    (h : IsSemilinearNearEquilSet Uadm j πV ιV F Bop m₂) (hle : m₁ ≤ m₂) :
    IsSemilinearNearEquilSet Uadm j πV ιV F Bop m₁ := by
  obtain ⟨ΩW, A, Blin, NF, NB, hΩW, hmem, hA, hNF, hNB, Ω₀, hΩ₀, hsub, heq⟩ := h
  exact ⟨ΩW, A, Blin, NF, NB, hΩW, hmem, hA.of_le (by exact_mod_cast hle),
    hNF.of_le (by exact_mod_cast hle), hNB.of_le (by exact_mod_cast hle), Ω₀, hΩ₀, hsub, heq⟩

/-- Every $C^m$ semilinear evolutionary system near $\mathbb{E}_0(U_{\mathrm{adm}})$ satisfies
`Dynamics.IsSmoothNearEquilSet` of the same order $m$. -/
theorem IsSemilinearNearEquilSet.isSmoothNearEquilSet {Uadm : Set U} {j : V →L[ℝ] W}
    {πV : V →L[ℝ] U} {ιV : U → V} {F : V × P → W} {Bop : V × P → B} {m : ℕ}
    (h : IsSemilinearNearEquilSet Uadm j πV ιV F Bop m) :
    IsSmoothNearEquilSet Uadm ιV F Bop m := by
  obtain ⟨ΩW, A, Blin, NF, NB, _, _, hA, hNF, hNB, Ω₀, hΩ₀, hsub, heq⟩ := h
  have hπ_cd : ContDiffOn ℝ m (fun vp : V × P ↦ πV vp.1) Ω₀ :=
    (πV.contDiff.comp contDiff_fst).contDiffOn
  have hj_cd : ContDiffOn ℝ m (fun vp : V × P ↦ (j vp.1, vp.2)) Ω₀ :=
    ((j.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
  have hF_rhs : ContDiffOn ℝ m (fun vp : V × P ↦ A (πV vp.1) vp.1 + NF (j vp.1, vp.2)) Ω₀ :=
    ((hA.comp hπ_cd fun vp hvp ↦ (heq vp hvp).1).clm_apply contDiff_fst.contDiffOn).add
      (hNF.comp hj_cd fun vp hvp ↦ (heq vp hvp).2.1)
  have hB_rhs : ContDiffOn ℝ m (fun vp : V × P ↦ Blin vp.1 + NB (j vp.1, vp.2)) Ω₀ :=
    (Blin.contDiff.comp contDiff_fst).contDiffOn.add
      (hNB.comp hj_cd fun vp hvp ↦ (heq vp hvp).2.1)
  exact ⟨Ω₀, hΩ₀, hsub, hF_rhs.congr fun vp hvp ↦ (heq vp hvp).2.2.1,
    hB_rhs.congr fun vp hvp ↦ (heq vp hvp).2.2.2⟩

/-- Any $C^m$-smooth bounded Banach-space ODE ($j = \mathrm{id}_V$, $\mathcal{B} = 0$) over an open
base $U_{\mathrm{adm}}$ with amplitude splitting $(\Pi, \iota)$ satisfies
`Dynamics.IsSemilinearNearEquilSet`. -/
theorem isSemilinearNearEquilSet_of_id_zero {Uadm : Set U} {F : V × P → V} {π : V →L[ℝ] U}
    {ι : U →L[ℝ] V} {Ω₀ : Set (V × P)} {m : ℕ} (hopen : IsOpen Uadm)
    (hsplit : IsAmplitudeSplitting π ι) (hΩ₀_open : IsOpen Ω₀)
    (hsub : admissibleEquilSet Uadm ι ⊆ Ω₀) (hF : ContDiffOn ℝ (m : WithTop ℕ∞) F Ω₀) :
    IsSemilinearNearEquilSet Uadm (ContinuousLinearMap.id ℝ V) π ι F
      (fun _ : V × P ↦ (0 : Fin 0 → ℝ)) m := by
  refine ⟨Ω₀, fun _ ↦ 0, 0, F, fun _ ↦ 0, hΩ₀_open,
    fun u hu ↦ hsub ((mem_admissibleEquilSet_iff ..).mpr ⟨u, hu, rfl, rfl⟩),
    contDiffOn_const, hF, contDiffOn_const, Ω₀ ∩ {vp : V × P | π vp.1 ∈ Uadm},
    hΩ₀_open.inter (hopen.preimage (π.continuous.comp continuous_fst)), ?_, ?_⟩
  · intro vp hvp
    obtain ⟨u, hu, h1, _⟩ := (mem_admissibleEquilSet_iff ..).mp hvp
    refine ⟨hsub hvp, ?_⟩
    change π vp.1 ∈ Uadm
    rw [← h1, hsplit u]
    exact hu
  · intro vp hvp
    exact ⟨hvp.2, hvp.1, by simp, by simp⟩
end SemilinearNearEquil
end ParameterSliceAndEquilibrium

/-! ### Dissipative and sectorial evolutionary slow systems -/

section DissipativeAndSectorialSystems
variable {U P V W B : Type*} [Zero P]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]
section SystemDefs
variable (Uadm : Set U) (j : V →L[ℝ] W) (F : V × P → W) (Bop : V × P → B)
  (πV : V →L[ℝ] U) (πW : W →L[ℝ] U) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W) (ν : U → ℝ)
/-- Dissipative evolutionary slow-manifold system on $(U, V, W, B)$ with pointed $(P, 0)$. -/
def IsDissipativeSlowSystem : Prop :=
  IsOpen Uadm ∧ (∀ u ∈ Uadm, ∀ w : V, j w = 0 → fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 →
    w = 0) ∧ IsAmplitudeSplitting πV ιV ∧ IsAmplitudeSplitting (πW.comp j) ιV ∧
  (∀ u ∈ Uadm, F (ιV u, 0) = 0) ∧ (∀ u ∈ Uadm, Bop (ιV u, 0) = 0) ∧
  (∀ u ∈ Uadm, HasFDerivAt (fun v ↦ F (v, 0)) (L u) (ιV u)) ∧
  (∀ u ∈ Uadm, DifferentiableAt ℝ (fun v ↦ Bop (v, 0)) (ιV u)) ∧
  ∀ u ∈ Uadm, (∀ du : U, L u (ιV du) = 0) ∧
    (∀ w : V, fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 → πW (L u w) = 0) ∧ 0 < ν u ∧
    ∃ (N : Seminorm ℝ W) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ (∀ z : W, N z ≤ c₂ * ‖z‖) ∧
      (∀ z : W, πW z = 0 → c₁ * ‖z‖ ≤ N z) ∧ ∀ (w : V) (lam : ℝ), 0 ≤ lam → πW (j w) = 0 →
        fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 → (lam + ν u) * N (j w) ≤ N (lam • j w - L u w)

/-- Definitional expansion of `Dynamics.IsDissipativeSlowSystem`. -/
lemma isDissipativeSlowSystem_def : IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν =
  (IsOpen Uadm ∧ (∀ u ∈ Uadm, ∀ w : V, j w = 0 → fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 →
    w = 0) ∧ IsAmplitudeSplitting πV ιV ∧ IsAmplitudeSplitting (πW.comp j) ιV ∧
  (∀ u ∈ Uadm, F (ιV u, 0) = 0) ∧ (∀ u ∈ Uadm, Bop (ιV u, 0) = 0) ∧
  (∀ u ∈ Uadm, HasFDerivAt (fun v ↦ F (v, 0)) (L u) (ιV u)) ∧
  (∀ u ∈ Uadm, DifferentiableAt ℝ (fun v ↦ Bop (v, 0)) (ιV u)) ∧
  ∀ u ∈ Uadm, (∀ du : U, L u (ιV du) = 0) ∧
    (∀ w : V, fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 → πW (L u w) = 0) ∧ 0 < ν u ∧
    ∃ (N : Seminorm ℝ W) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ (∀ z : W, N z ≤ c₂ * ‖z‖) ∧
      (∀ z : W, πW z = 0 → c₁ * ‖z‖ ≤ N z) ∧ ∀ (w : V) (lam : ℝ), 0 ≤ lam → πW (j w) = 0 →
        fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 →
        (lam + ν u) * N (j w) ≤ N (lam • j w - L u w)) := rfl

/-- Sectorial evolutionary slow-manifold system strengthening `Dynamics.IsDissipativeSlowSystem`
with bordered resolvent surjectivity, complex sectorial resolvent bounds, $W$-factoring amplitude
gauge $\Pi_V = \tilde\Pi_V \circ j$, and elliptic boundary-lifting resolvent smoothing. -/
def IsSectorialSlowSystem : Prop :=
  IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν ∧
  (∀ u ∈ Uadm, ∀ lam : ℝ, 0 ≤ lam → ∀ z : W, πW z = 0 → ∀ b : B, ∃ w : V, πW (j w) = 0 ∧
    lam • j w - L u w = z ∧ fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = b) ∧
  (∀ u ∈ Uadm, ∃ Cs : ℝ, 0 < Cs ∧ ∀ (lam ω : ℝ) (w₁ w₂ : V), 0 ≤ lam → πW (j w₁) = 0 →
    πW (j w₂) = 0 → fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w₁ = 0 →
    fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w₂ = 0 → (|ω| + lam + ν u) * max ‖j w₁‖ ‖j w₂‖ ≤
      Cs * max ‖lam • j w₁ - ω • j w₂ - L u w₁‖ ‖ω • j w₁ + lam • j w₂ - L u w₂‖) ∧
  (∃ πVW : W →L[ℝ] U, πV = πVW.comp j) ∧
  ∀ u ∈ Uadm, ∃ θ Cb : ℝ, 0 < θ ∧ 0 < Cb ∧ ∀ (lam : ℝ) (w : V), 0 ≤ lam → πW (j w) = 0 →
    lam • j w - L u w = 0 →
      (lam + ν u) ^ θ * ‖j w‖ ≤ Cb * ‖fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w‖

/-- Definitional expansion of `Dynamics.IsSectorialSlowSystem`. -/
lemma isSectorialSlowSystem_def : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν =
  (IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν ∧
  (∀ u ∈ Uadm, ∀ lam : ℝ, 0 ≤ lam → ∀ z : W, πW z = 0 → ∀ b : B, ∃ w : V, πW (j w) = 0 ∧
    lam • j w - L u w = z ∧ fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = b) ∧
  (∀ u ∈ Uadm, ∃ Cs : ℝ, 0 < Cs ∧ ∀ (lam ω : ℝ) (w₁ w₂ : V), 0 ≤ lam → πW (j w₁) = 0 →
    πW (j w₂) = 0 → fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w₁ = 0 →
    fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w₂ = 0 → (|ω| + lam + ν u) * max ‖j w₁‖ ‖j w₂‖ ≤
      Cs * max ‖lam • j w₁ - ω • j w₂ - L u w₁‖ ‖ω • j w₁ + lam • j w₂ - L u w₂‖) ∧
  (∃ πVW : W →L[ℝ] U, πV = πVW.comp j) ∧
  ∀ u ∈ Uadm, ∃ θ Cb : ℝ, 0 < θ ∧ 0 < Cb ∧ ∀ (lam : ℝ) (w : V), 0 ≤ lam → πW (j w) = 0 →
    lam • j w - L u w = 0 →
      (lam + ν u) ^ θ * ‖j w‖ ≤ Cb * ‖fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w‖) := rfl
end SystemDefs

private lemma exists_unitCircle_max_seminorm {N : Seminorm ℝ W} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hb : ∀ z : W, N z ≤ c₂ * ‖z‖) (z₁ z₂ : W) :
    ∃ c₀ s₀ : ℝ, c₀ ^ 2 + s₀ ^ 2 = 1 ∧
      N z₁ ≤ N (c₀ • z₁ + s₀ • z₂) ∧ N z₂ ≤ N (c₀ • z₁ + s₀ • z₂) ∧
      ∀ a b : ℝ, N (a • z₁ + b • z₂) ≤ Real.sqrt (a ^ 2 + b ^ 2) * N (c₀ • z₁ + s₀ • z₂) := by
  have hN_cont : Continuous N :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c₂) fun x y ↦ by
      rw [Real.dist_eq, abs_sub_le_iff, dist_eq_norm, Real.coe_toNNReal c₂ hc₂.le]
      have h1 := map_add_le_add N (x - y) y; rw [sub_add_cancel] at h1
      have h2 := map_add_le_add N (y - x) x; rw [sub_add_cancel] at h2
      have h3 := hb (y - x); rw [norm_sub_rev] at h3
      exact ⟨by linarith [hb (x - y)], by linarith⟩).continuous
  let S : Set (ℝ × ℝ) := {cs : ℝ × ℝ | cs.1 ^ 2 + cs.2 ^ 2 = 1}
  have hS_comp : IsCompact S := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      (isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
      fun cs hcs ↦ by
        dsimp [S] at hcs
        exact ⟨⟨by nlinarith [sq_nonneg cs.2], by nlinarith [sq_nonneg cs.2]⟩,
          ⟨by nlinarith [sq_nonneg cs.1], by nlinarith [sq_nonneg cs.1]⟩⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ S := by dsimp [S]; ring
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ S := by dsimp [S]; ring
  have hf_cont : Continuous fun cs : ℝ × ℝ ↦ N (cs.1 • z₁ + cs.2 • z₂) := hN_cont.comp (by fun_prop)
  obtain ⟨⟨c₀, s₀⟩, hcs₀, hmax⟩ := hS_comp.exists_isMaxOn ⟨(1, 0), h10⟩ hf_cont.continuousOn
  refine ⟨c₀, s₀, hcs₀, by simpa using hmax h10, by simpa using hmax h01, fun a b ↦ ?_⟩
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr : r = 0
  · simp [show a = 0 by nlinarith, show b = 0 by nlinarith]
  · rw [show a • z₁ + b • z₂ = r • ((a / r) • z₁ + (b / r) • z₂) by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ a hr, mul_div_cancel₀ b hr],
      map_smul_eq_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (hmax (show (a / r, b / r) ∈ S by dsimp [S]; field_simp; linarith)) (Real.sqrt_nonneg _)

section SystemAPI
variable {Uadm : Set U} {j : V →L[ℝ] W} {F : V × P → W} {Bop : V × P → B}
  {πV : V →L[ℝ] U} {πW : W →L[ℝ] U} {ιV : U →L[ℝ] V} {L : U → V →L[ℝ] W} {ν : U → ℝ}
/-- Equivalence characterization of `Dynamics.IsDissipativeSlowSystem`. -/
@[grind =]
lemma isDissipativeSlowSystem_iff : IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν ↔
  IsOpen Uadm ∧ (∀ u ∈ Uadm, ∀ w : V, j w = 0 → fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 →
    w = 0) ∧ IsAmplitudeSplitting πV ιV ∧ IsAmplitudeSplitting (πW.comp j) ιV ∧
  (∀ u ∈ Uadm, F (ιV u, 0) = 0) ∧ (∀ u ∈ Uadm, Bop (ιV u, 0) = 0) ∧
  (∀ u ∈ Uadm, HasFDerivAt (fun v ↦ F (v, 0)) (L u) (ιV u)) ∧
  (∀ u ∈ Uadm, DifferentiableAt ℝ (fun v ↦ Bop (v, 0)) (ιV u)) ∧
  ∀ u ∈ Uadm, (∀ du : U, L u (ιV du) = 0) ∧
    (∀ w : V, fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 → πW (L u w) = 0) ∧ 0 < ν u ∧
    ∃ (N : Seminorm ℝ W) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ (∀ z : W, N z ≤ c₂ * ‖z‖) ∧
      (∀ z : W, πW z = 0 → c₁ * ‖z‖ ≤ N z) ∧ ∀ (w : V) (lam : ℝ), 0 ≤ lam → πW (j w) = 0 →
        fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 →
        (lam + ν u) * N (j w) ≤ N (lam • j w - L u w) := Iff.rfl

namespace IsDissipativeSlowSystem
variable (hE : IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν)
include hE
/-- The admissible amplitude set $U_{\mathrm{adm}}$ is open. -/
lemma isOpen_admissibleBase : IsOpen Uadm := hE.1

/-- Injectivity of $j$ on the linearized boundary kernel at $\iota_V(u)$. -/
lemma eq_zero_of_domainEmbed_eq_zero {u : U} (hu : u ∈ Uadm) {w : V} (hj : j w = 0)
    (hw_bc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0) : w = 0 := hE.2.1 u hu w hj hw_bc

/-- The amplitude gauge $\Pi_V$ and equilibrium embedding $\iota_V$ form an amplitude splitting. -/
lemma isAmplitudeSplitting_ampGauge : IsAmplitudeSplitting πV ιV := hE.2.2.1

/-- The composite spectral projection $\Pi_W \circ j$ and $\iota_V$ form an amplitude splitting. -/
lemma isAmplitudeSplitting_spectralProj : IsAmplitudeSplitting (πW.comp j) ιV := hE.2.2.2.1

/-- Every admissible equilibrium $(\iota_V(u), 0)$ is a zero of $\mathcal{F}$. -/
lemma evolutionOp_equilEmbed_zero {u : U} (hu : u ∈ Uadm) : F (ιV u, 0) = 0 := hE.2.2.2.2.1 u hu

/-- Every admissible equilibrium $(\iota_V(u), 0)$ satisfies $\mathcal{B}(\iota_V(u), 0) = 0$. -/
lemma boundaryOp_equilEmbed_zero {u : U} (hu : u ∈ Uadm) : Bop (ιV u, 0) = 0 := hE.2.2.2.2.2.1 u hu

/-- The slice $v \mapsto \mathcal{F}(v, 0)$ has Fréchet derivative $L_u$ at $\iota_V(u)$. -/
lemma hasFDerivAt_evolutionOp_zero {u : U} (hu : u ∈ Uadm) :
    HasFDerivAt (fun v ↦ F (v, 0)) (L u) (ιV u) := hE.2.2.2.2.2.2.1 u hu

/-- The slice $v \mapsto \mathcal{B}(v, 0)$ is Fréchet differentiable at $\iota_V(u)$. -/
lemma differentiableAt_boundaryOp_zero {u : U} (hu : u ∈ Uadm) :
    DifferentiableAt ℝ (fun v ↦ Bop (v, 0)) (ιV u) := hE.2.2.2.2.2.2.2.1 u hu

/-- The linearized operator $L_u$ annihilates the equilibrium tangent range $\iota_V(U)$. -/
lemma linearizedOp_equilEmbed_eq_zero {u : U} (hu : u ∈ Uadm) (du : U) :
    L u (ιV du) = 0 := (hE.2.2.2.2.2.2.2.2 u hu).1 du

/-- The linearized operator $L_u$ maps the linearized boundary kernel into $\ker \Pi_W$. -/
lemma spectralProj_linearizedOp_eq_zero {u : U} (hu : u ∈ Uadm) {w : V}
    (hw_bc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0) :
    πW (L u w) = 0 := (hE.2.2.2.2.2.2.2.2 u hu).2.1 w hw_bc

/-- The fast decay rate $\nu(u)$ is strictly positive on $U_{\mathrm{adm}}$. -/
lemma decayRate_pos {u : U} (hu : u ∈ Uadm) : 0 < ν u := (hE.2.2.2.2.2.2.2.2 u hu).2.2.1

/-- Existence of an equivalent dissipative seminorm on $\ker \Pi_W$ at $u \in U_{\mathrm{adm}}$. -/
lemma exists_dissipative_seminorm {u : U} (hu : u ∈ Uadm) :
    ∃ (N : Seminorm ℝ W) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ (∀ z : W, N z ≤ c₂ * ‖z‖) ∧
      (∀ z : W, πW z = 0 → c₁ * ‖z‖ ≤ N z) ∧ ∀ (w : V) (lam : ℝ), 0 ≤ lam → πW (j w) = 0 →
        fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 →
        (lam + ν u) * N (j w) ≤ N (lam • j w - L u w) := (hE.2.2.2.2.2.2.2.2 u hu).2.2.2

/-- Derived Hille--Yosida Banach-norm resolvent bound with constant $M \ge 1$. -/
theorem exists_resolvent_norm_bound {u : U} (hu : u ∈ Uadm) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (w : V) (lam : ℝ), 0 ≤ lam → πW (j w) = 0 →
      fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 →
      (lam + ν u) * ‖j w‖ ≤ M * ‖lam • j w - L u w‖ := by
  obtain ⟨N, c₁, c₂, hc₁, _, hN_le, hN_ge, hdiss⟩ := hE.exists_dissipative_seminorm hu
  refine ⟨max 1 (c₂ / c₁), le_max_left _ _, fun w lam hlam hw_spec hw_bc ↦ ?_⟩
  have hchain : (lam + ν u) * (c₁ * ‖j w‖) ≤ c₂ * ‖lam • j w - L u w‖ :=
    (mul_le_mul_of_nonneg_left (hN_ge _ hw_spec) (by linarith [hE.decayRate_pos hu])).trans
      ((hdiss w lam hlam hw_spec hw_bc).trans (hN_le _))
  have hdiv : (lam + ν u) * ‖j w‖ ≤ (c₂ / c₁) * ‖lam • j w - L u w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
  exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Tangency of $\iota_V$ to the linearized boundary kernel at $\iota_V(u)$. -/
theorem fderiv_boundaryOp_equilEmbed_eq_zero {u : U} (hu : u ∈ Uadm) (du : U) :
    fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) (ιV du) = 0 :=
  DFunLike.congr_fun (((hE.differentiableAt_boundaryOp_zero hu).hasFDerivAt.comp u
    ιV.hasFDerivAt).unique ((hasFDerivAt_const (0 : B) u).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (hE.isOpen_admissibleBase.mem_nhds hu) fun _ hu' ↦
        hE.boundaryOp_equilEmbed_zero hu')) du

/-- Any boundary-compatible $w \in \ker(\Pi_W \circ j)$ with $L_u(w) = 0$ vanishes. -/
theorem eq_zero_of_spectralProj_eq_zero {u : U} (hu : u ∈ Uadm) {w : V} (hw_spec : πW (j w) = 0)
    (hw_bc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0) (hLw : L u w = 0) : w = 0 := by
  obtain ⟨N, c₁, _, hc₁, _, _, hN_ge, hdiss⟩ := hE.exists_dissipative_seminorm hu
  have h0 := hdiss w 0 le_rfl hw_spec hw_bc
  rw [zero_add, zero_smul, zero_sub, hLw, neg_zero, map_zero] at h0
  exact hE.eq_zero_of_domainEmbed_eq_zero hu (norm_le_zero_iff.mp <| nonpos_of_mul_nonpos_right
    ((hN_ge _ hw_spec).trans (nonpos_of_mul_nonpos_right h0 (hE.decayRate_pos hu))) hc₁) hw_bc

/-- Any boundary-compatible $w \in \ker \Pi_V$ with $L_u(w) = 0$ vanishes. -/
theorem eq_zero_of_ampGauge_eq_zero {u : U} (hu : u ∈ Uadm) {w : V} (hw_gauge : πV w = 0)
    (hw_bc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0) (hLw : L u w = 0) : w = 0 := by
  let du : U := πW (j w)
  have hspec : ∀ u' : U, πW (j (ιV u')) = u' :=
    isAmplitudeSplitting_iff.mp hE.isAmplitudeSplitting_spectralProj
  have hw_eq : w = ιV du := sub_eq_zero.mp <| hE.eq_zero_of_spectralProj_eq_zero hu
    (by simp only [du, map_sub, hspec, sub_self])
    (by rw [map_sub, hw_bc, hE.fderiv_boundaryOp_equilEmbed_eq_zero hu du, sub_self])
    (by rw [map_sub, hLw, hE.linearizedOp_equilEmbed_eq_zero hu du, sub_self])
  rw [hw_eq, show du = 0 by
    rw [← isAmplitudeSplitting_iff.mp hE.isAmplitudeSplitting_ampGauge du, ← hw_eq, hw_gauge],
    map_zero]

/-- Complex-eigenpair exclusion on dissipative slow systems for $\alpha > -\nu(u)$. -/
theorem not_complex_eigenpair {u : U} (hu : u ∈ Uadm) {w₁ w₂ : V} {α β : ℝ}
    (hw₁_spec : πW (j w₁) = 0) (hw₂_spec : πW (j w₂) = 0)
    (hw₁_bc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w₁ = 0)
    (hw₂_bc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w₂ = 0)
    (hLw₁ : L u w₁ = α • j w₁ - β • j w₂) (hLw₂ : L u w₂ = β • j w₁ + α • j w₂)
    (hα : -ν u < α) (hdom_ne : (j w₁, j w₂) ≠ (0, 0)) : False := by
  obtain ⟨N, c₁, c₂, hc₁, hc₂, hN_le, hN_ge, hdiss⟩ := hE.exists_dissipative_seminorm hu
  obtain ⟨c₀, s₀, hcs₀, hz₁_le, hz₂_le, hscale⟩ :=
    exists_unitCircle_max_seminorm hc₂ hN_le (j w₁) (j w₂)
  have hMstar_pos : 0 < N (c₀ • j w₁ + s₀ • j w₂) := by
    by_cases hj1 : j w₁ = 0
    · exact ((mul_pos hc₁ (norm_pos_iff.mpr fun hj2 ↦ hdom_ne (Prod.ext hj1 hj2))).trans_le
        (hN_ge _ hw₂_spec)).trans_le hz₂_le
    · exact ((mul_pos hc₁ (norm_pos_iff.mpr hj1)).trans_le (hN_ge _ hw₁_spec)).trans_le hz₁_le
  let w₀ : V := c₀ • w₁ + s₀ • w₂
  have hgap_pos : 0 < 2 * (α + ν u) := by linarith
  let lam : ℝ := max 0 ((α ^ 2 + β ^ 2 + 1) / (2 * (α + ν u)))
  have hd_step := hdiss w₀ lam (le_max_left _ _)
    (by simp [w₀, map_add, map_smul, hw₁_spec, hw₂_spec])
    (by simp [w₀, map_add, map_smul, hw₁_bc, hw₂_bc])
  rw [show lam • j w₀ - L u w₀ =
      ((lam - α) * c₀ - β * s₀) • j w₁ + (β * c₀ + (lam - α) * s₀) • j w₂ by
      simp only [w₀, map_add, map_smul, hLw₁, hLw₂]; module,
    show j w₀ = c₀ • j w₁ + s₀ • j w₂ by simp [w₀, map_add, map_smul]] at hd_step
  have hrad_eq : ((lam - α) * c₀ - β * s₀) ^ 2 + (β * c₀ + (lam - α) * s₀) ^ 2 =
      (lam - α) ^ 2 + β ^ 2 := by
    calc _ = ((lam - α) ^ 2 + β ^ 2) * (c₀ ^ 2 + s₀ ^ 2) := by ring
      _ = (lam - α) ^ 2 + β ^ 2 := by rw [hcs₀, mul_one]
  have hsq_le : (lam + ν u) ^ 2 ≤ (lam - α) ^ 2 + β ^ 2 := by
    have hmul := mul_self_le_mul_self
      (by linarith [le_max_left 0 ((α ^ 2 + β ^ 2 + 1) / (2 * (α + ν u))), hE.decayRate_pos hu])
      (le_of_mul_le_mul_right (hd_step.trans <| by
        simpa only [hrad_eq] using hscale ((lam - α) * c₀ - β * s₀) (β * c₀ + (lam - α) * s₀))
        hMstar_pos)
    rwa [← sq, Real.mul_self_sqrt (by positivity)] at hmul
  have hmul_lam : α ^ 2 + β ^ 2 + 1 ≤ 2 * (α + ν u) * lam :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 _) hgap_pos.le).trans_eq'
      (mul_div_cancel₀ _ hgap_pos.ne')
  nlinarith [sq_nonneg (ν u)]
end IsDissipativeSlowSystem

/-- Equivalence characterization of `Dynamics.IsSectorialSlowSystem`. -/
@[grind =]
lemma isSectorialSlowSystem_iff : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν ↔
  IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν ∧
  (∀ u ∈ Uadm, ∀ lam : ℝ, 0 ≤ lam → ∀ z : W, πW z = 0 → ∀ b : B, ∃ w : V, πW (j w) = 0 ∧
    lam • j w - L u w = z ∧ fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = b) ∧
  (∀ u ∈ Uadm, ∃ Cs : ℝ, 0 < Cs ∧ ∀ (lam ω : ℝ) (w₁ w₂ : V), 0 ≤ lam → πW (j w₁) = 0 →
    πW (j w₂) = 0 → fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w₁ = 0 →
    fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w₂ = 0 → (|ω| + lam + ν u) * max ‖j w₁‖ ‖j w₂‖ ≤
      Cs * max ‖lam • j w₁ - ω • j w₂ - L u w₁‖ ‖ω • j w₁ + lam • j w₂ - L u w₂‖) ∧
  (∃ πVW : W →L[ℝ] U, πV = πVW.comp j) ∧
  ∀ u ∈ Uadm, ∃ θ Cb : ℝ, 0 < θ ∧ 0 < Cb ∧ ∀ (lam : ℝ) (w : V), 0 ≤ lam → πW (j w) = 0 →
    lam • j w - L u w = 0 →
      (lam + ν u) ^ θ * ‖j w‖ ≤ Cb * ‖fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w‖ := Iff.rfl

namespace IsSectorialSlowSystem
variable (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
include hS
/-- Every sectorial evolutionary slow system is dissipative. -/
lemma isDissipative : IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν := hS.1

/-- Surjectivity of the bordered fast-fiber resolvent map on a sectorial slow system. -/
lemma bordered_surjective {u : U} (hu : u ∈ Uadm) {lam : ℝ} (hlam : 0 ≤ lam) {z : W}
    (hz : πW z = 0) (b : B) : ∃ w : V, πW (j w) = 0 ∧ lam • j w - L u w = z ∧
      fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = b := hS.2.1 u hu lam hlam z hz b

/-- Existence of a real-form sectorial complex resolvent bound at $u \in U_{\mathrm{adm}}$. -/
lemma exists_sectorial_bound {u : U} (hu : u ∈ Uadm) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (lam ω : ℝ) (w₁ w₂ : V), 0 ≤ lam → πW (j w₁) = 0 → πW (j w₂) = 0 →
      fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w₁ = 0 →
      fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w₂ = 0 → (|ω| + lam + ν u) * max ‖j w₁‖ ‖j w₂‖ ≤
        Cs * max ‖lam • j w₁ - ω • j w₂ - L u w₁‖ ‖ω • j w₁ + lam • j w₂ - L u w₂‖ := hS.2.2.1 u hu

/-- The amplitude gauge $\Pi_V$ factors continuously through the domain embedding $j$. -/
lemma exists_ampGauge_factor : ∃ πVW : W →L[ℝ] U, πV = πVW.comp j := hS.2.2.2.1

/-- Elliptic boundary-lifting resolvent smoothing bound at $u \in U_{\mathrm{adm}}$. -/
lemma exists_boundaryLifting_bound {u : U} (hu : u ∈ Uadm) :
    ∃ θ Cb : ℝ, 0 < θ ∧ 0 < Cb ∧ ∀ (lam : ℝ) (w : V), 0 ≤ lam → πW (j w) = 0 →
      lam • j w - L u w = 0 →
        (lam + ν u) ^ θ * ‖j w‖ ≤ Cb * ‖fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w‖ := hS.2.2.2.2 u hu

/-- On a sectorial slow system, $D_v\mathcal{B}(\iota_V(u), 0) \colon V \to B$ is surjective. -/
theorem surjective_fderiv_boundaryOp {u : U} (hu : u ∈ Uadm) :
    Function.Surjective (fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u)) := fun b ↦
  let ⟨w, _, _, hwb⟩ := hS.bordered_surjective hu le_rfl (map_zero πW) b; ⟨w, hwb⟩

/-- Unique solvability of the bordered fast-fiber resolvent problem on a sectorial slow system. -/
theorem existsUnique_bordered_resolvent {u : U} (hu : u ∈ Uadm) {lam : ℝ} (hlam : 0 ≤ lam)
    {z : W} (hz : πW z = 0) (b : B) : ∃! w : V, πW (j w) = 0 ∧ lam • j w - L u w = z ∧
      fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = b := by
  obtain ⟨w, hw⟩ := hS.bordered_surjective hu hlam hz b
  refine ⟨w, hw, fun w' hw' ↦ ?_⟩
  obtain ⟨M, _, hM⟩ := hS.isDissipative.exists_resolvent_norm_bound hu
  have hbc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) (w' - w) = 0 := by
    rw [map_sub, hw'.2.2, hw.2.2, sub_self]
  have hbd := hM (w' - w) lam hlam (by rw [map_sub, map_sub, hw'.1, hw.1, sub_self]) hbc
  rw [show lam • j (w' - w) - L u (w' - w) = 0 by
    rw [map_sub, map_sub, smul_sub, sub_sub_sub_comm, hw'.2.1, hw.2.1, sub_self],
    norm_zero, mul_zero] at hbd
  exact sub_eq_zero.mp <| hS.isDissipative.eq_zero_of_domainEmbed_eq_zero hu (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right hbd (by linarith [hS.isDissipative.decayRate_pos hu]))) hbc
end IsSectorialSlowSystem
end SystemAPI
end DissipativeAndSectorialSystems

/-! ### Under standard Lean axioms, bridge from bounded fast spectral gaps to sectorial
evolutionary systems -/

section BoundedFastSpectralGapBridge
variable {U P V : Type*} [Zero P]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Every bounded normed-space system satisfying `Dynamics.HasFastSpectralGap` on open
$U_{\mathrm{adm}}$ is a dissipative evolutionary slow system with $j = \mathrm{id}_V$. -/
theorem isDissipativeSlowSystem_of_hasFastSpectralGap
    {Uadm : Set U} {F : V × P → V} {π : V →L[ℝ] U} {ι : U →L[ℝ] V} {L : U → V →L[ℝ] V} {ν : U → ℝ}
    (hopen : IsOpen Uadm) (hsplit : IsAmplitudeSplitting π ι) (hequil : ∀ u ∈ Uadm, F (ι u, 0) = 0)
    (hderiv : ∀ u ∈ Uadm, HasFDerivAt (fun v ↦ F (v, 0)) (L u) (ι u))
    (hgap : ∀ u ∈ Uadm, HasFastSpectralGap π ι (L u) (ν u)) :
    IsDissipativeSlowSystem Uadm (ContinuousLinearMap.id ℝ V) F
      (fun _ : V × P ↦ (0 : Fin 0 → ℝ)) π π ι L ν := by
  refine ⟨hopen, fun _ _ _ hj _ ↦ hj, hsplit,
    isAmplitudeSplitting_iff.mpr fun u ↦ isAmplitudeSplitting_iff.mp hsplit u,
    hequil, fun _ _ ↦ rfl, hderiv, fun _ _ ↦ differentiableAt_const (0 : Fin 0 → ℝ), fun u hu ↦ ?_⟩
  have hgu := hasFastSpectralGap_iff.mp (hgap u hu)
  refine ⟨hgu.1, fun w _ ↦ ?_, hgu.2.2.1, normSeminorm ℝ V, 1, 1, zero_lt_one, zero_lt_one,
    fun z ↦ by simp, fun z _ ↦ by simp, fun w lam hlam hw _ ↦ ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
      DFunLike.congr_fun ((hgap u hu).comp_eq_zero hsplit) w
  · simpa only [ContinuousLinearMap.id_apply, coe_normSeminorm] using hgu.2.2.2 lam w hlam hw

section CompleteHelpers
variable [CompleteSpace V] {π : V →L[ℝ] U} {ι : U →L[ℝ] V} {A : V →L[ℝ] V} {ν₀ : ℝ}
private lemma hasDerivAt_exp_smul_apply (A : V →L[ℝ] V) (z : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) z) (A (NormedSpace.exp (t • A) z)) t := by
  simpa only [mul_apply_eq_comp, map_zero, add_zero] using
    (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t z)

private lemma hasDerivAt_real_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  ((Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

private lemma tendsto_mul_exp_neg_atTop {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-(c * t))) atTop (𝓝 0) := by
  simpa using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C

private lemma proj_exp_smul_apply_eq_zero (hsplit : IsAmplitudeSplitting π ι)
    (hgap : HasFastSpectralGap π ι A ν₀) {z : V} (hz : π z = 0) (t : ℝ) :
    π (NormedSpace.exp (t • A) z) = 0 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ π (NormedSpace.exp (τ • A) z)) 0 s := fun s ↦ by
    have h0 : π (A (NormedSpace.exp (s • A) z)) = 0 := by
      simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
        DFunLike.congr_fun (hgap.comp_eq_zero hsplit) (NormedSpace.exp (s • A) z)
    simpa only [Function.comp_def, h0] using
      π.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_apply A z s)
  simpa only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hz] using
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0

private lemma norm_exp_neg_smul_exp_le {lam : ℝ} (hsplit : IsAmplitudeSplitting π ι)
    (hgap : HasFastSpectralGap π ι A ν₀) {z : V} (hz : π z = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (-lam * t) • NormedSpace.exp (t • A) z‖ ≤ ‖z‖ * Real.exp (-(lam + ν₀) * t) := by
  have hgr : ‖NormedSpace.exp (t • A) z‖ ≤ ‖z‖ * Real.exp (-ν₀ * t) := by
    simpa only [sub_zero, zero_div, zero_mul, add_zero, zero_smul, NormedSpace.exp_zero,
      one_apply_eq_self] using hgap.norm_le_exp_add_div_of_hasDerivWithinAt (κ := 0) (ε := 0)
        (hasFastSpectralGap_iff.mp hgap).2.2.1
        ((differentiable_exp_smul_const ℝ A).continuous.clm_apply continuous_const).continuousOn
        (fun s _ ↦ proj_exp_smul_apply_eq_zero hsplit hgap hz s)
        (fun s _ ↦ (hasDerivAt_exp_smul_apply A z s).hasDerivWithinAt)
        (fun s _ ↦ by simp) (⟨ht, le_rfl⟩ : t ∈ Icc 0 t)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left hgr (Real.exp_pos _).le).trans_eq <| by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma exists_bordered_resolvent_of_hasFastSpectralGap (hsplit : IsAmplitudeSplitting π ι)
    (hgap : HasFastSpectralGap π ι A ν₀) {lam : ℝ} (hlam : 0 ≤ lam) {z : V} (hz : π z = 0) :
    ∃ w : V, π w = 0 ∧ lam • w - A w = z := by
  have hν : 0 < ν₀ := (hasFastSpectralGap_iff.mp hgap).2.2.1
  let φ : ℝ → V := fun t ↦ Real.exp (-lam * t) • NormedSpace.exp (t • A) z
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((differentiable_exp_smul_const ℝ A).continuous.clm_apply continuous_const)
  have hφ_int : IntegrableOn φ (Ioi (0 : ℝ)) :=
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul ‖z‖).mono'
      (hφ_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        norm_exp_neg_smul_exp_le hsplit hgap hz (le_of_lt ht))
  refine ⟨∫ t in Ioi (0 : ℝ), φ t, hsplit.injective_incl <| by
      simpa only [ContinuousLinearMap.comp_apply,
        show ∀ t : ℝ, (ι.comp π) (φ t) = 0 from fun t ↦ by
          simp [φ, proj_exp_smul_apply_eq_zero hsplit hgap hz t], integral_zero, map_zero] using
        ((ι.comp π).integral_comp_comm hφ_int).symm, ?_⟩
  let Mop : V →L[ℝ] V := lam • ContinuousLinearMap.id ℝ V - A
  have hderiv_neg : ∀ t : ℝ, HasDerivAt (fun s ↦ -φ s) (Mop (φ t)) t := fun t ↦ by
    refine ((hasDerivAt_real_exp_mul (-lam) t).smul
      (hasDerivAt_exp_smul_apply A z t)).neg.congr_deriv ?_
    simp only [Mop, φ, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]; module
  have hφ_tend : Tendsto φ atTop (𝓝 0) := squeeze_zero_norm'
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
      (norm_exp_neg_smul_exp_le (lam := lam) hsplit hgap hz hT).trans_eq (by rw [neg_mul]))
    (tendsto_mul_exp_neg_atTop (by linarith : 0 < lam + ν₀) ‖z‖)
  have htend_rhs : Tendsto (fun T : ℝ ↦ z - φ T) atTop (𝓝 z) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hφ_tend
  have heq : ∫ t in Ioi (0 : ℝ), Mop (φ t) = z := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 (Mop.integrable_comp hφ_int) tendsto_id)
    (htend_rhs.congr fun T ↦ by
      rw [id_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_neg t)
        ((Mop.continuous.comp hφ_cont).intervalIntegrable 0 T), show φ 0 = z by simp [φ]]; abel)
  rw [Mop.integral_comp_comm hφ_int] at heq
  simpa only [Mop, sub_apply, smul_apply, ContinuousLinearMap.id_apply] using heq

private lemma mul_norm_fst_le_of_hasFastSpectralGap (hsplit : IsAmplitudeSplitting π ι)
    (hgap : HasFastSpectralGap π ι A ν₀) {lam : ℝ} (ω : ℝ) (hlam : 0 ≤ lam) {w₁ w₂ : V}
    (hw₁ : π w₁ = 0) (hw₂ : π w₂ = 0) :
    (lam + ν₀) * ‖w₁‖ ≤ 2 * max ‖lam • w₁ - ω • w₂ - A w₁‖ ‖ω • w₁ + lam • w₂ - A w₂‖ := by
  have hν : 0 < ν₀ := (hasFastSpectralGap_iff.mp hgap).2.2.1
  have hπA : ∀ v : V, π (A v) = 0 := fun v ↦ by
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
      DFunLike.congr_fun (hgap.comp_eq_zero hsplit) v
  let z₁ : V := lam • w₁ - ω • w₂ - A w₁; let z₂ : V := ω • w₁ + lam • w₂ - A w₂
  let M : ℝ := max ‖z₁‖ ‖z₂‖
  have hz₁ : π z₁ = 0 := by simp [z₁, map_sub, map_smul, hw₁, hw₂, hπA]
  have hz₂ : π z₂ = 0 := by simp [z₂, map_sub, map_add, map_smul, hw₁, hw₂, hπA]
  let v₁ : ℝ → V := fun t ↦ Real.cos (ω * t) • w₁ + Real.sin (ω * t) • w₂
  let g₁ : ℝ → V := fun t ↦ Real.exp (-lam * t) • NormedSpace.exp (t • A) (v₁ t)
  let h₁ : ℝ → V := fun t ↦
    Real.exp (-lam * t) • NormedSpace.exp (t • A) (Real.cos (ω * t) • z₁ + Real.sin (ω * t) • z₂)
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ -g₁ s) (h₁ t) t := fun t ↦ by
    have hc : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t :=
      ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv (by ring)
    have hs : HasDerivAt (fun s ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t :=
      ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv (by ring)
    have hv₁ : HasDerivAt v₁ ((-ω * Real.sin (ω * t)) • w₁ + (ω * Real.cos (ω * t)) • w₂) t :=
      (hc.smul_const w₁).add (hs.smul_const w₂)
    have he2 : HasDerivAt (fun s ↦ NormedSpace.exp (s • A) (v₁ s))
        (NormedSpace.exp (t • A) (A (v₁ t)) + NormedSpace.exp (t • A)
          ((-ω * Real.sin (ω * t)) • w₁ + (ω * Real.cos (ω * t)) • w₂)) t := by
      simpa only [mul_apply_eq_comp] using (hasDerivAt_exp_smul_const A t).clm_apply hv₁
    refine ((hasDerivAt_real_exp_mul (-lam) t).smul he2).neg.congr_deriv ?_
    simp only [h₁, v₁, z₁, z₂, map_add, map_sub, map_smul]; module
  have hh₁_cont : Continuous h₁ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((differentiable_exp_smul_const ℝ A).continuous.clm_apply
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const).add
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const)))
  have hcos_sin : ∀ (a b : V) (t : ℝ), ‖Real.cos (ω * t) • a + Real.sin (ω * t) • b‖ ≤ ‖a‖ + ‖b‖ :=
    fun a b t ↦ (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [Real.abs_cos_le_one (ω * t), Real.abs_sin_le_one (ω * t),
        norm_nonneg a, norm_nonneg b]
  have hT_bound : ∀ T : ℝ, 0 ≤ T → ‖w₁ - g₁ T‖ ≤ 2 * M / (lam + ν₀) := fun T hT ↦ by
    have hdom_cont : Continuous fun t : ℝ ↦ 2 * M * Real.exp (-(lam + ν₀) * t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _
    have hnorm_le : ‖∫ t in (0 : ℝ)..T, h₁ t‖ ≤
        ∫ t in (0 : ℝ)..T, 2 * M * Real.exp (-(lam + ν₀) * t) :=
      intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun t ht ↦
        (norm_exp_neg_smul_exp_le (lam := lam) hsplit hgap (by simp [map_add, map_smul, hz₁, hz₂])
          (le_of_lt ht.1)).trans (mul_le_mul_of_nonneg_right ((hcos_sin z₁ z₂ t).trans
            (by linarith [le_max_left ‖z₁‖ ‖z₂‖, le_max_right ‖z₁‖ ‖z₂‖])) (Real.exp_pos _).le))
        (hdom_cont.intervalIntegrable 0 T)
    have hpos : lam + ν₀ ≠ 0 := by linarith
    rw [show w₁ - g₁ T = ∫ t in (0 : ℝ)..T, h₁ t by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg₁_deriv t)
        (hh₁_cont.intervalIntegrable 0 T), show g₁ 0 = w₁ by simp [g₁, v₁]]; abel]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      ((hasDerivAt_real_exp_mul (-(lam + ν₀)) t).const_mul (-(2 * M / (lam + ν₀)))).congr_deriv
        (by field_simp)) (hdom_cont.intervalIntegrable 0 T)] at hnorm_le
    simp only [mul_zero, Real.exp_zero, mul_one] at hnorm_le
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg z₁) (le_max_left _ _)
    have hq_nn : 0 ≤ 2 * M / (lam + ν₀) := div_nonneg (by linarith) (by linarith)
    exact hnorm_le.trans (by nlinarith [Real.exp_pos (-(lam + ν₀) * T)])
  have hg₁_tend : Tendsto g₁ atTop (𝓝 0) := squeeze_zero_norm'
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
      ((norm_exp_neg_smul_exp_le (lam := lam) hsplit hgap
        (by simp [map_add, map_smul, hw₁, hw₂]) hT).trans
        (mul_le_mul_of_nonneg_right (hcos_sin w₁ w₂ T) (Real.exp_pos _).le)).trans_eq
        (by rw [neg_mul]))
    (tendsto_mul_exp_neg_atTop (by linarith : 0 < lam + ν₀) (‖w₁‖ + ‖w₂‖))
  exact (le_div_iff₀' (by linarith)).mp <| le_of_tendsto
    (by simpa only [sub_zero] using (tendsto_const_nhds.sub hg₁_tend).norm)
    ((eventually_ge_atTop (0 : ℝ)).mono hT_bound)
end CompleteHelpers

/-- Every bounded real Banach-space system satisfying `Dynamics.HasFastSpectralGap` on open
$U_{\mathrm{adm}}$ is a sectorial evolutionary slow system with $j = \mathrm{id}_V$. -/
theorem isSectorialSlowSystem_of_hasFastSpectralGap [CompleteSpace V]
    {Uadm : Set U} {F : V × P → V} {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    {L : U → V →L[ℝ] V} {ν : U → ℝ} (hopen : IsOpen Uadm) (hsplit : IsAmplitudeSplitting π ι)
    (hequil : ∀ u ∈ Uadm, F (ι u, 0) = 0)
    (hderiv : ∀ u ∈ Uadm, HasFDerivAt (fun v ↦ F (v, 0)) (L u) (ι u))
    (hgap : ∀ u ∈ Uadm, HasFastSpectralGap π ι (L u) (ν u)) :
    IsSectorialSlowSystem Uadm (ContinuousLinearMap.id ℝ V) F
      (fun _ : V × P ↦ (0 : Fin 0 → ℝ)) π π ι L ν := by
  refine ⟨isDissipativeSlowSystem_of_hasFastSpectralGap hopen hsplit hequil hderiv hgap,
    fun u hu lam hlam z hz _ ↦ let ⟨w, hwπ, hwres⟩ :=
      exists_bordered_resolvent_of_hasFastSpectralGap hsplit (hgap u hu) hlam hz
      ⟨w, hwπ, hwres, Subsingleton.elim _ _⟩, fun u hu ↦ ?_, ⟨π, by ext; rfl⟩, fun u hu ↦ ?_⟩
  · have hν : 0 < ν u := (hasFastSpectralGap_iff.mp (hgap u hu)).2.2.1
    refine ⟨5 + 2 * ‖L u‖ / ν u, by positivity, fun lam ω w₁ w₂ hlam hw₁ hw₂ _ _ ↦ ?_⟩
    simp only [ContinuousLinearMap.id_apply] at hw₁ hw₂ ⊢
    let z₁ : V := lam • w₁ - ω • w₂ - L u w₁; let z₂ : V := ω • w₁ + lam • w₂ - L u w₂
    let M : ℝ := max ‖z₁‖ ‖z₂‖
    have h1 : (lam + ν u) * ‖w₁‖ ≤ 2 * M :=
      mul_norm_fst_le_of_hasFastSpectralGap hsplit (hgap u hu) ω hlam hw₁ hw₂
    have h2 : (lam + ν u) * ‖w₂‖ ≤ 2 * M := by
      have hswap := mul_norm_fst_le_of_hasFastSpectralGap hsplit (hgap u hu) ω hlam hw₂
        (by rw [map_neg, hw₁, neg_zero] : π (-w₁) = 0)
      rw [show lam • w₂ - ω • (-w₁) - L u w₂ = z₂ by simp only [z₂, smul_neg, sub_neg_eq_add]; abel,
        show ω • w₂ + lam • (-w₁) - L u (-w₁) = -z₁ by
          simp only [z₁, map_neg, smul_neg, sub_neg_eq_add]; abel, norm_neg, max_comm] at hswap
      exact hswap
    have hfreq : ∀ w w' z : V, (lam + ν u) * ‖w'‖ ≤ 2 * M → ‖z‖ ≤ M →
        ‖ω • w‖ ≤ ‖lam • w'‖ + ‖L u w'‖ + ‖z‖ → |ω| * ‖w‖ ≤ (3 + 2 * ‖L u‖ / ν u) * M := by
      intro w w' z hw' hz htri
      rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hlam] at htri
      have hw'_div : ‖w'‖ ≤ 2 * M / ν u := (le_div_iff₀ hν).mpr (by nlinarith [norm_nonneg w'])
      have hLmul : ‖L u w'‖ ≤ (2 * ‖L u‖ / ν u) * M := ((L u).le_opNorm w').trans
        ((mul_le_mul_of_nonneg_left hw'_div (norm_nonneg _)).trans_eq (by ring))
      linarith [show lam * ‖w'‖ ≤ 2 * M by nlinarith [norm_nonneg w']]
    have hω₂ := hfreq w₂ w₁ z₁ h1 (le_max_left _ _) <| by
      rw [show ω • w₂ = lam • w₁ - L u w₁ - z₁ by simp only [z₁]; abel]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hω₁ := hfreq w₁ w₂ z₂ h2 (le_max_right _ _) <| by
      rw [show ω • w₁ = z₂ - lam • w₂ + L u w₂ by simp only [z₂]; abel]
      linarith [(norm_add_le (z₂ - lam • w₂) (L u w₂)).trans
        (add_le_add (norm_sub_le z₂ (lam • w₂)) le_rfl)]
    rw [mul_max_of_nonneg _ _ (by linarith [abs_nonneg ω])]
    exact max_le (by linarith) (by linarith)
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun lam w hlam hwπ hres ↦ ?_⟩
    have hgu := hasFastSpectralGap_iff.mp (hgap u hu)
    have hle := hgu.2.2.2 lam w hlam hwπ
    simp only [ContinuousLinearMap.id_apply] at hres ⊢
    rw [hres, norm_zero] at hle
    have hw0 : ‖w‖ = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right hle (by linarith [hgu.2.2.1])) (norm_nonneg w)
    rw [hw0, mul_zero]; positivity
end BoundedFastSpectralGapBridge

/-! ### Evolutionary residuals, invariant charts, trajectories, and reduction predicates -/

section EvolutionaryChartsAndReduction
/-- Evolutionary boundary residual $\mathcal{B}(\Phi(u, p), p)$ valued in $B$. -/
def evolutionaryBoundaryResidual {U P V B : Type*} (Bop : V × P → B) (Φ : U × P → V)
    (up : U × P) : B := Bop (Φ up, up.2)

/-- Definitional expansion of `Dynamics.evolutionaryBoundaryResidual`. -/
lemma evolutionaryBoundaryResidual_def {U P V B : Type*} (Bop : V × P → B) (Φ : U × P → V) :
    evolutionaryBoundaryResidual Bop Φ = fun up ↦ Bop (Φ up, up.2) := rfl

/-- Pointwise evaluation of `Dynamics.evolutionaryBoundaryResidual` on pairs `(u, p)`. -/
@[simp, grind =]
lemma evolutionaryBoundaryResidual_apply {U P V B : Type*} (Bop : V × P → B) (Φ : U × P → V)
    (u : U) (p : P) : evolutionaryBoundaryResidual Bop Φ (u, p) = Bop (Φ (u, p), p) := rfl

section ChartResidualsAndInvariance
variable {U P V W B : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- Evolutionary tangency residual $\mathcal{F}(\Phi(u, p), p) - j(D_u\Phi(u, p)[g(u, p)])$. -/
noncomputable def evolutionaryTangencyResidual (j : V →L[ℝ] W) (F : V × P → W)
    (Φ : U × P → V) (g : U × P → U) (up : U × P) : W :=
  F (Φ up, up.2) - j (fderiv ℝ (fun u' ↦ Φ (u', up.2)) up.1 (g up))

/-- Definitional expansion of `Dynamics.evolutionaryTangencyResidual`. -/
lemma evolutionaryTangencyResidual_def (j : V →L[ℝ] W) (F : V × P → W) (Φ : U × P → V)
    (g : U × P → U) : evolutionaryTangencyResidual j F Φ g = fun up ↦
      F (Φ up, up.2) - j (fderiv ℝ (fun u' ↦ Φ (u', up.2)) up.1 (g up)) := rfl

/-- Pointwise evaluation of `Dynamics.evolutionaryTangencyResidual` on pairs `(u, p)`. -/
@[simp, grind =]
lemma evolutionaryTangencyResidual_apply (j : V →L[ℝ] W) (F : V × P → W) (Φ : U × P → V)
    (g : U × P → U) (u : U) (p : P) : evolutionaryTangencyResidual j F Φ g (u, p) =
      F (Φ (u, p), p) - j (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p))) := rfl

/-- For $j = \mathrm{id}_V$, `Dynamics.evolutionaryTangencyResidual` reduces to
`Dynamics.tangencyResidual`. -/
lemma evolutionaryTangencyResidual_id_eq_tangencyResidual (F : V × P → V) (Φ : U × P → V)
    (g : U × P → U) (u : U) (p : P) :
    evolutionaryTangencyResidual (ContinuousLinearMap.id ℝ V) F Φ g (u, p) =
      tangencyResidual F Φ g u p := by
  rw [evolutionaryTangencyResidual_apply, tangencyResidual_apply, ContinuousLinearMap.id_apply]

/-- Invariant evolutionary slow-manifold chart predicate on $\Omega \subseteq U \times P$. -/
def IsInvariantEvolutionaryChartOn [Zero P] [Zero B] (j : V →L[ℝ] W) (F : V × P → W)
    (Bop : V × P → B) (πV : V →L[ℝ] U) (ιV : U →L[ℝ] V) (Ω : Set (U × P))
    (Φ : U × P → V) (g : U × P → U) : Prop :=
  (∀ u p, (u, p) ∈ Ω → πV (Φ (u, p)) = u) ∧
  (∀ u, (u, (0 : P)) ∈ Ω → Φ (u, 0) = ιV u ∧ g (u, 0) = 0) ∧
  (∀ u p, (u, p) ∈ Ω → DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u) ∧
  (∀ u p, (u, p) ∈ Ω → j (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p))) = F (Φ (u, p), p)) ∧
  ∀ u p, (u, p) ∈ Ω → Bop (Φ (u, p), p) = 0

/-- Definitional expansion of `Dynamics.IsInvariantEvolutionaryChartOn`. -/
lemma isInvariantEvolutionaryChartOn_def [Zero P] [Zero B] (j : V →L[ℝ] W) (F : V × P → W)
    (Bop : V × P → B) (πV : V →L[ℝ] U) (ιV : U →L[ℝ] V) (Ω : Set (U × P)) (Φ : U × P → V)
    (g : U × P → U) : IsInvariantEvolutionaryChartOn j F Bop πV ιV Ω Φ g =
  ((∀ u p, (u, p) ∈ Ω → πV (Φ (u, p)) = u) ∧
  (∀ u, (u, (0 : P)) ∈ Ω → Φ (u, 0) = ιV u ∧ g (u, 0) = 0) ∧
  (∀ u p, (u, p) ∈ Ω → DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u) ∧
  (∀ u p, (u, p) ∈ Ω → j (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p))) = F (Φ (u, p), p)) ∧
  ∀ u p, (u, p) ∈ Ω → Bop (Φ (u, p), p) = 0) := rfl

/-- Admissible evolutionary trajectory $v \colon \mathbb{R} \to V$ at $p$ on $[t_0, T]$. -/
def IsAdmissibleEvolutionaryTrajectory [Zero B] (j : V →L[ℝ] W) (F : V × P → W) (Bop : V × P → B)
    (v : ℝ → V) (p : P) (t₀ T : ℝ) : Prop :=
  ContinuousOn v (Icc t₀ T) ∧ (∀ t ∈ Icc t₀ T, Bop (v t, p) = 0) ∧
  ∀ t ∈ Ico t₀ T, HasDerivWithinAt (fun s ↦ j (v s)) (F (v t, p)) (Ici t) t

/-- Definitional expansion of `Dynamics.IsAdmissibleEvolutionaryTrajectory`. -/
lemma isAdmissibleEvolutionaryTrajectory_def [Zero B] (j : V →L[ℝ] W) (F : V × P → W)
    (Bop : V × P → B) (v : ℝ → V) (p : P) (t₀ T : ℝ) :
    IsAdmissibleEvolutionaryTrajectory j F Bop v p t₀ T =
  (ContinuousOn v (Icc t₀ T) ∧ (∀ t ∈ Icc t₀ T, Bop (v t, p) = 0) ∧
  ∀ t ∈ Ico t₀ T, HasDerivWithinAt (fun s ↦ j (v s)) (F (v t, p)) (Ici t) t) := rfl

/-- Equivalence characterization of `Dynamics.IsAdmissibleEvolutionaryTrajectory`. -/
@[simp, grind =]
lemma isAdmissibleEvolutionaryTrajectory_iff [Zero B] {j : V →L[ℝ] W} {F : V × P → W}
    {Bop : V × P → B} {v : ℝ → V} {p : P} {t₀ T : ℝ} :
    IsAdmissibleEvolutionaryTrajectory j F Bop v p t₀ T ↔
  ContinuousOn v (Icc t₀ T) ∧ (∀ t ∈ Icc t₀ T, Bop (v t, p) = 0) ∧
  ∀ t ∈ Ico t₀ T, HasDerivWithinAt (fun s ↦ j (v s)) (F (v t, p)) (Ici t) t := Iff.rfl

section ChartAPI
variable [Zero P] [Zero B] {j : V →L[ℝ] W} {F : V × P → W} {Bop : V × P → B}
  {πV : V →L[ℝ] U} {ιV : U →L[ℝ] V} {Ω : Set (U × P)} {Φ : U × P → V} {g : U × P → U}
/-- Equivalence characterization of `Dynamics.IsInvariantEvolutionaryChartOn`. -/
@[simp, grind =]
lemma isInvariantEvolutionaryChartOn_iff : IsInvariantEvolutionaryChartOn j F Bop πV ιV Ω Φ g ↔
  (∀ u p, (u, p) ∈ Ω → πV (Φ (u, p)) = u) ∧
  (∀ u, (u, (0 : P)) ∈ Ω → Φ (u, 0) = ιV u ∧ g (u, 0) = 0) ∧
  (∀ u p, (u, p) ∈ Ω → DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u) ∧
  (∀ u p, (u, p) ∈ Ω → j (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p))) = F (Φ (u, p), p)) ∧
  ∀ u p, (u, p) ∈ Ω → Bop (Φ (u, p), p) = 0 := Iff.rfl

/-- A gauge-respecting, anchored differentiable chart is invariant iff both residuals vanish. -/
theorem isInvariantEvolutionaryChartOn_iff_residuals_eq_zero
    (hgauge : ∀ u p, (u, p) ∈ Ω → πV (Φ (u, p)) = u)
    (hanchor : ∀ u, (u, (0 : P)) ∈ Ω → Φ (u, 0) = ιV u ∧ g (u, 0) = 0)
    (hdiff : ∀ u p, (u, p) ∈ Ω → DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u) :
    IsInvariantEvolutionaryChartOn j F Bop πV ιV Ω Φ g ↔
      (∀ u p, (u, p) ∈ Ω → evolutionaryTangencyResidual j F Φ g (u, p) = 0) ∧
        ∀ u p, (u, p) ∈ Ω → evolutionaryBoundaryResidual Bop Φ (u, p) = 0 := by
  rw [isInvariantEvolutionaryChartOn_iff]
  refine ⟨fun h ↦ ⟨fun u p hup ↦ by rw [evolutionaryTangencyResidual_apply, h.2.2.2.1 u p hup,
    sub_self], h.2.2.2.2⟩,
    fun h ↦ ⟨hgauge, hanchor, hdiff, fun u p hup ↦ (sub_eq_zero.mp (h.1 u p hup)).symm, h.2⟩⟩

namespace IsInvariantEvolutionaryChartOn
variable (hC : IsInvariantEvolutionaryChartOn j F Bop πV ιV Ω Φ g)
include hC
/-- An invariant evolutionary chart satisfies the amplitude gauge $\Pi_V(\Phi(u, p)) = u$. -/
lemma ampGauge_chartMap {u : U} {p : P} (hup : (u, p) ∈ Ω) : πV (Φ (u, p)) = u := hC.1 u p hup

/-- An invariant evolutionary chart agrees with $\iota_V$ at parameter $p = 0$. -/
lemma chartMap_zero {u : U} (hu : (u, (0 : P)) ∈ Ω) : Φ (u, 0) = ιV u := (hC.2.1 u hu).1

/-- The reduced vector field of an invariant evolutionary chart vanishes at $p = 0$. -/
lemma reducedField_zero {u : U} (hu : (u, (0 : P)) ∈ Ω) : g (u, 0) = 0 := (hC.2.1 u hu).2

/-- An invariant evolutionary chart is Fréchet differentiable in $u$ at every
$(u, p) \in \Omega$. -/
lemma differentiableAt_chartMap {u : U} {p : P} (hup : (u, p) ∈ Ω) :
    DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u := hC.2.2.1 u p hup

/-- An invariant evolutionary chart satisfies the evolutionary tangency PDE on $\Omega$. -/
lemma tangency_eq {u : U} {p : P} (hup : (u, p) ∈ Ω) :
    j (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p))) = F (Φ (u, p), p) := hC.2.2.2.1 u p hup

/-- An invariant evolutionary chart satisfies the boundary condition
$\mathcal{B}(\Phi(u, p), p) = 0$ on $\Omega$. -/
lemma boundaryOp_chartMap_eq_zero {u : U} {p : P} (hup : (u, p) ∈ Ω) :
    Bop (Φ (u, p), p) = 0 := hC.2.2.2.2 u p hup

/-- Restriction of an invariant evolutionary chart to any subset $\Omega_1 \subseteq \Omega$. -/
lemma mono {Ω₁ : Set (U × P)} (hsub : Ω₁ ⊆ Ω) :
    IsInvariantEvolutionaryChartOn j F Bop πV ιV Ω₁ Φ g :=
  ⟨fun _ _ h ↦ hC.ampGauge_chartMap (hsub h),
    fun _ h ↦ ⟨hC.chartMap_zero (hsub h), hC.reducedField_zero (hsub h)⟩,
    fun _ _ h ↦ hC.differentiableAt_chartMap (hsub h),
    fun _ _ h ↦ hC.tangency_eq (hsub h), fun _ _ h ↦ hC.boundaryOp_chartMap_eq_zero (hsub h)⟩

/-- Differentiating $\Pi_V(\Phi(u', p)) = u'$ yields $\Pi_V(D_u\Phi(u, p)[g(u, p)]) = g(u, p)$. -/
theorem ampGauge_fderiv_chartMap_reducedField {u : U} {p : P} (hmem : (u, p) ∈ Ω)
    (hevent : ∀ᶠ u' : U in 𝓝 u, (u', p) ∈ Ω) :
    πV (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p))) = g (u, p) :=
  DFunLike.congr_fun ((πV.hasFDerivAt.comp u (hC.differentiableAt_chartMap hmem).hasFDerivAt).unique
    ((hasFDerivAt_id u).congr_of_eventuallyEq (hevent.mono fun _ hu' ↦ hC.ampGauge_chartMap hu')))
    (g (u, p))

/-- When $\Pi_V = \Pi_W \circ j$, $g(u, p) = \Pi_W(\mathcal{F}(\Phi(u, p), p))$. -/
theorem reducedField_eq_spectralProj_evolutionOp (πW : W →L[ℝ] U)
    (hspec : ∀ v : V, πV v = πW (j v)) {u : U} {p : P} (hmem : (u, p) ∈ Ω)
    (hevent : ∀ᶠ u' : U in 𝓝 u, (u', p) ∈ Ω) : g (u, p) = πW (F (Φ (u, p), p)) := by
  rw [← hC.ampGauge_fderiv_chartMap_reducedField hmem hevent, hspec, hC.tangency_eq hmem]

/-- Evolutionary flow invariance (`HasDerivAt` form). -/
theorem hasDerivAt_chartMap_comp {u : ℝ → U} {p : P} {t : ℝ} (hmem : (u t, p) ∈ Ω)
    (hu : HasDerivAt u (g (u t, p)) t) :
    HasDerivAt (fun s ↦ j (Φ (u s, p))) (F (Φ (u t, p), p)) t :=
  (j.hasFDerivAt.comp_hasDerivAt t (HasFDerivAt.comp_hasDerivAt t
    (hC.differentiableAt_chartMap hmem).hasFDerivAt hu)).congr_deriv (hC.tangency_eq hmem)

/-- Evolutionary flow invariance (`HasDerivWithinAt` form). -/
theorem hasDerivWithinAt_chartMap_comp {u : ℝ → U} {p : P} {I : Set ℝ} {t : ℝ}
    (hmem : (u t, p) ∈ Ω) (hu : HasDerivWithinAt u (g (u t, p)) I t) :
    HasDerivWithinAt (fun s ↦ j (Φ (u s, p))) (F (Φ (u t, p), p)) I t :=
  (j.hasFDerivAt.comp_hasDerivWithinAt t (HasFDerivAt.comp_hasDerivWithinAt t
    (hC.differentiableAt_chartMap hmem).hasFDerivAt hu)).congr_deriv (hC.tangency_eq hmem)

/-- Lifting a reduced trajectory solving $\dot u = g(u, p)$ yields an admissible trajectory. -/
theorem isAdmissibleTrajectory_chartMap_comp {u : ℝ → U} {p : P} {t₀ T : ℝ}
    (hcomp_cont : ContinuousOn (fun t ↦ Φ (u t, p)) (Icc t₀ T))
    (hmem : ∀ t ∈ Icc t₀ T, (u t, p) ∈ Ω)
    (hu_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt u (g (u t, p)) (Ici t) t) :
    IsAdmissibleEvolutionaryTrajectory j F Bop (fun t ↦ Φ (u t, p)) p t₀ T :=
  ⟨hcomp_cont,
    fun t ht ↦ hC.boundaryOp_chartMap_eq_zero (hmem t ht),
    fun t ht ↦ hC.hasDerivWithinAt_chartMap_comp (hmem t ⟨ht.1, ht.2.le⟩) (hu_deriv t ht)⟩
end IsInvariantEvolutionaryChartOn
end ChartAPI

/-- With $j = \mathrm{id}_V$ and zero boundary operator, `Dynamics.IsInvariantEvolutionaryChartOn`
is equivalent to `Dynamics.IsInvariantSlowManifoldOn`. -/
theorem isInvariantEvolutionaryChartOn_id_iff [Zero P] [Zero B] (F : V × P → V) (π : V →L[ℝ] U)
    (ι : U →L[ℝ] V) (Ω : Set (U × P)) (Φ : U × P → V) (g : U × P → U) :
    IsInvariantEvolutionaryChartOn (ContinuousLinearMap.id ℝ V) F
        (fun _ : V × P ↦ (0 : B)) π ι Ω Φ g ↔ IsInvariantSlowManifoldOn π ι F Ω Φ g := by
  rw [isInvariantEvolutionaryChartOn_iff, isInvariantSlowManifoldOn_iff]; simp [forall_and]
end ChartResidualsAndInvariance

section AsymptoticsPredicates
variable {U P V W B : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B]

/-- Uniform order-$k$ residual-to-error transfer on compact $K \subseteq U_K \subseteq
U_{\mathrm{adm}}$. -/
def HasUniformResidualErrorTransfer (Uadm : Set U) (j : V →L[ℝ] W) (F : V × P → W) (Bop : V × P → B)
    (Φ : U × P → V) (g : U × P → U) (Φapp : U × P → V) (gapp : U × P → U) (r rapp : U → ℝ)
    (k : ℕ) : Prop :=
  ∀ (K U_K : Set U) (ρ Cres : ℝ), IsCompact K → IsOpen U_K → K ⊆ U_K → U_K ⊆ Uadm → 0 < ρ →
  0 ≤ Cres → (∀ u ∈ U_K, ρ ≤ r u ∧ ρ ≤ rapp u) → (∀ u ∈ U_K, ∀ p : P, ‖p‖ < ρ →
    ‖evolutionaryTangencyResidual j F Φapp gapp (u, p)‖ ≤ Cres * ‖p‖ ^ k ∧
    ‖evolutionaryBoundaryResidual Bop Φapp (u, p)‖ ≤ Cres * ‖p‖ ^ k) →
  ∃ ρ' Cerr : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ 0 ≤ Cerr ∧ ∀ u ∈ K, ∀ p : P, ‖p‖ < ρ' →
    ‖Φapp (u, p) - Φ (u, p)‖ ≤ Cerr * ‖p‖ ^ k ∧ ‖gapp (u, p) - g (u, p)‖ ≤ Cerr * ‖p‖ ^ k

/-- Definitional expansion of `Dynamics.HasUniformResidualErrorTransfer`. -/
lemma hasUniformResidualErrorTransfer_def (Uadm : Set U) (j : V →L[ℝ] W) (F : V × P → W)
    (Bop : V × P → B) (Φ : U × P → V) (g : U × P → U) (Φapp : U × P → V) (gapp : U × P → U)
    (r rapp : U → ℝ) (k : ℕ) : HasUniformResidualErrorTransfer Uadm j F Bop Φ g Φapp gapp r rapp k =
  (∀ (K U_K : Set U) (ρ Cres : ℝ), IsCompact K → IsOpen U_K → K ⊆ U_K → U_K ⊆ Uadm → 0 < ρ →
  0 ≤ Cres → (∀ u ∈ U_K, ρ ≤ r u ∧ ρ ≤ rapp u) → (∀ u ∈ U_K, ∀ p : P, ‖p‖ < ρ →
    ‖evolutionaryTangencyResidual j F Φapp gapp (u, p)‖ ≤ Cres * ‖p‖ ^ k ∧
    ‖evolutionaryBoundaryResidual Bop Φapp (u, p)‖ ≤ Cres * ‖p‖ ^ k) →
  ∃ ρ' Cerr : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ 0 ≤ Cerr ∧ ∀ u ∈ K, ∀ p : P, ‖p‖ < ρ' →
    ‖Φapp (u, p) - Φ (u, p)‖ ≤ Cerr * ‖p‖ ^ k ∧ ‖gapp (u, p) - g (u, p)‖ ≤ Cerr * ‖p‖ ^ k) := rfl

/-- Equivalence characterization of `Dynamics.HasUniformResidualErrorTransfer`. -/
@[grind =]
lemma hasUniformResidualErrorTransfer_iff {Uadm : Set U} {j : V →L[ℝ] W} {F : V × P → W}
    {Bop : V × P → B} {Φ : U × P → V} {g : U × P → U} {Φapp : U × P → V} {gapp : U × P → U}
    {r rapp : U → ℝ} {k : ℕ} :
    HasUniformResidualErrorTransfer Uadm j F Bop Φ g Φapp gapp r rapp k ↔
  ∀ (K U_K : Set U) (ρ Cres : ℝ), IsCompact K → IsOpen U_K → K ⊆ U_K → U_K ⊆ Uadm → 0 < ρ →
  0 ≤ Cres → (∀ u ∈ U_K, ρ ≤ r u ∧ ρ ≤ rapp u) → (∀ u ∈ U_K, ∀ p : P, ‖p‖ < ρ →
    ‖evolutionaryTangencyResidual j F Φapp gapp (u, p)‖ ≤ Cres * ‖p‖ ^ k ∧
    ‖evolutionaryBoundaryResidual Bop Φapp (u, p)‖ ≤ Cres * ‖p‖ ^ k) →
  ∃ ρ' Cerr : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ 0 ≤ Cerr ∧ ∀ u ∈ K, ∀ p : P, ‖p‖ < ρ' →
    ‖Φapp (u, p) - Φ (u, p)‖ ≤ Cerr * ‖p‖ ^ k ∧ ‖gapp (u, p) - g (u, p)‖ ≤ Cerr * ‖p‖ ^ k := Iff.rfl

section WithNormedSpaceP
variable [NormedSpace ℝ P]
/-- Locally uniform order-$k$ residual accuracy for $(\tilde\Phi, \tilde g)$ on $\Omega$,
including local $u$-Lipschitz $O(\|p\|^{k-1})$ control of both residuals. -/
def IsAsymptoticSlowChartApprox (Uadm : Set U) (j : V →L[ℝ] W) (F : V × P → W) (Bop : V × P → B)
    (πV : V →L[ℝ] U) (ιV : U →L[ℝ] V) (Φapp : U × P → V) (gapp : U × P → U) (Ω : Set (U × P))
    (k : ℕ) : Prop :=
  ContDiffOn ℝ (1 : ℕ) Φapp Ω ∧ ContDiffOn ℝ (1 : ℕ) gapp Ω ∧
  (∀ u p, (u, p) ∈ Ω → πV (Φapp (u, p)) = u) ∧ (∀ u ∈ Uadm, Φapp (u, 0) = ιV u ∧ gapp (u, 0) = 0) ∧
  (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (u, (0 : P)))
    (fun up ↦ evolutionaryTangencyResidual j F Φapp gapp up) (fun up ↦ ‖up.2‖ ^ k)) ∧
  (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (u, (0 : P)))
    (fun up ↦ evolutionaryBoundaryResidual Bop Φapp up) (fun up ↦ ‖up.2‖ ^ k)) ∧
  (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 ((u, u), (0 : P)))
    (fun up : (U × U) × P ↦
      evolutionaryTangencyResidual j F Φapp gapp (up.1.1, up.2) -
        evolutionaryTangencyResidual j F Φapp gapp (up.1.2, up.2))
    (fun up : (U × U) × P ↦ ‖up.2‖ ^ (k - 1) * ‖up.1.1 - up.1.2‖)) ∧
  ∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 ((u, u), (0 : P)))
    (fun up : (U × U) × P ↦
      evolutionaryBoundaryResidual Bop Φapp (up.1.1, up.2) -
        evolutionaryBoundaryResidual Bop Φapp (up.1.2, up.2))
    (fun up : (U × U) × P ↦ ‖up.2‖ ^ (k - 1) * ‖up.1.1 - up.1.2‖)

/-- Definitional expansion of `Dynamics.IsAsymptoticSlowChartApprox`. -/
lemma isAsymptoticSlowChartApprox_def (Uadm : Set U) (j : V →L[ℝ] W) (F : V × P → W)
    (Bop : V × P → B) (πV : V →L[ℝ] U) (ιV : U →L[ℝ] V) (Φapp : U × P → V) (gapp : U × P → U)
    (Ω : Set (U × P)) (k : ℕ) : IsAsymptoticSlowChartApprox Uadm j F Bop πV ιV Φapp gapp Ω k =
  (ContDiffOn ℝ (1 : ℕ) Φapp Ω ∧ ContDiffOn ℝ (1 : ℕ) gapp Ω ∧
  (∀ u p, (u, p) ∈ Ω → πV (Φapp (u, p)) = u) ∧ (∀ u ∈ Uadm, Φapp (u, 0) = ιV u ∧ gapp (u, 0) = 0) ∧
  (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (u, (0 : P)))
    (fun up ↦ evolutionaryTangencyResidual j F Φapp gapp up) (fun up ↦ ‖up.2‖ ^ k)) ∧
  (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (u, (0 : P)))
    (fun up ↦ evolutionaryBoundaryResidual Bop Φapp up) (fun up ↦ ‖up.2‖ ^ k)) ∧
  (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 ((u, u), (0 : P)))
    (fun up : (U × U) × P ↦
      evolutionaryTangencyResidual j F Φapp gapp (up.1.1, up.2) -
        evolutionaryTangencyResidual j F Φapp gapp (up.1.2, up.2))
    (fun up : (U × U) × P ↦ ‖up.2‖ ^ (k - 1) * ‖up.1.1 - up.1.2‖)) ∧
  ∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 ((u, u), (0 : P)))
    (fun up : (U × U) × P ↦
      evolutionaryBoundaryResidual Bop Φapp (up.1.1, up.2) -
        evolutionaryBoundaryResidual Bop Φapp (up.1.2, up.2))
    (fun up : (U × U) × P ↦ ‖up.2‖ ^ (k - 1) * ‖up.1.1 - up.1.2‖)) := rfl

/-- Equivalence characterization of `Dynamics.IsAsymptoticSlowChartApprox`. -/
@[simp, grind =]
lemma isAsymptoticSlowChartApprox_iff {Uadm : Set U} {j : V →L[ℝ] W} {F : V × P → W}
    {Bop : V × P → B} {πV : V →L[ℝ] U} {ιV : U →L[ℝ] V} {Φapp : U × P → V} {gapp : U × P → U}
    {Ω : Set (U × P)} {k : ℕ} : IsAsymptoticSlowChartApprox Uadm j F Bop πV ιV Φapp gapp Ω k ↔
  ContDiffOn ℝ (1 : ℕ) Φapp Ω ∧ ContDiffOn ℝ (1 : ℕ) gapp Ω ∧
  (∀ u p, (u, p) ∈ Ω → πV (Φapp (u, p)) = u) ∧ (∀ u ∈ Uadm, Φapp (u, 0) = ιV u ∧ gapp (u, 0) = 0) ∧
  (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (u, (0 : P)))
    (fun up ↦ evolutionaryTangencyResidual j F Φapp gapp up) (fun up ↦ ‖up.2‖ ^ k)) ∧
  (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (u, (0 : P)))
    (fun up ↦ evolutionaryBoundaryResidual Bop Φapp up) (fun up ↦ ‖up.2‖ ^ k)) ∧
  (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 ((u, u), (0 : P)))
    (fun up : (U × U) × P ↦
      evolutionaryTangencyResidual j F Φapp gapp (up.1.1, up.2) -
        evolutionaryTangencyResidual j F Φapp gapp (up.1.2, up.2))
    (fun up : (U × U) × P ↦ ‖up.2‖ ^ (k - 1) * ‖up.1.1 - up.1.2‖)) ∧
  ∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 ((u, u), (0 : P)))
    (fun up : (U × U) × P ↦
      evolutionaryBoundaryResidual Bop Φapp (up.1.1, up.2) -
        evolutionaryBoundaryResidual Bop Φapp (up.1.2, up.2))
    (fun up : (U × U) × P ↦ ‖up.2‖ ^ (k - 1) * ‖up.1.1 - up.1.2‖) := Iff.rfl

namespace IsAsymptoticSlowChartApprox
variable {Uadm : Set U} {j : V →L[ℝ] W} {F : V × P → W} {Bop : V × P → B} {πV : V →L[ℝ] U}
  {ιV : U →L[ℝ] V} {Φapp : U × P → V} {gapp : U × P → U} {Ω : Set (U × P)} {k : ℕ}
  (h : IsAsymptoticSlowChartApprox Uadm j F Bop πV ιV Φapp gapp Ω k)
include h
/-- Fixed-amplitude slice specialization for the evolutionary tangency residual. -/
theorem isBigO_tangencyResidual_nhds_zero {u : U} (hu : u ∈ Uadm) :
    Asymptotics.IsBigO (𝓝 (0 : P))
      (fun p ↦ evolutionaryTangencyResidual j F Φapp gapp (u, p)) (fun p ↦ ‖p‖ ^ k) :=
  (h.2.2.2.2.1 u hu).comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt)

/-- Fixed-amplitude slice specialization for the boundary residual. -/
theorem isBigO_boundaryResidual_nhds_zero {u : U} (hu : u ∈ Uadm) :
    Asymptotics.IsBigO (𝓝 (0 : P))
      (fun p ↦ evolutionaryBoundaryResidual Bop Φapp (u, p)) (fun p ↦ ‖p‖ ^ k) :=
  (h.2.2.2.2.2.1 u hu).comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt)
end IsAsymptoticSlowChartApprox
end WithNormedSpaceP

section WithNormedSpaceB
variable [NormedSpace ℝ B]
/-- Exponential emergence predicate for an invariant chart $(\Phi, g)$ on
$\Omega(U_{\mathrm{adm}}, r)$ with uniform $\rho, \delta, \mu, C_{\mathrm{em}} > 0$. -/
def HasSlowManifoldEmergence (Uadm : Set U) (j : V →L[ℝ] W) (F : V × P → W) (Bop : V × P → B)
    (πV : V →L[ℝ] U) (πW : W →L[ℝ] U) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W) (ν : U → ℝ)
    (Φ : U × P → V) (g : U × P → U) (r : U → ℝ) : Prop :=
  IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν ∧ (∀ u ∈ Uadm, 0 < r u) ∧
  IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Uadm r) Φ g ∧
  ∀ K : Set U, IsCompact K → K ⊆ Uadm → ∃ ρ δ μ Cem : ℝ, 0 < ρ ∧ (∀ u ∈ K, ρ ≤ r u) ∧ 0 < δ ∧
  0 < μ ∧ 0 < Cem ∧ ∀ (v : ℝ → V) (p : P) (t₀ T : ℝ), t₀ ≤ T → ‖p‖ < ρ →
    IsAdmissibleEvolutionaryTrajectory j F Bop v p t₀ T → (∀ t ∈ Icc t₀ T, πV (v t) ∈ K) →
    (∀ t ∈ Icc t₀ T, ‖v t - Φ (πV (v t), p)‖ ≤ δ) → ∃ uRed : ℝ → U, ContinuousOn uRed (Icc t₀ T) ∧
    (∀ t ∈ Icc t₀ T, (uRed t, p) ∈ parameterSliceSet Uadm r) ∧
    (∀ t ∈ Ico t₀ T, HasDerivWithinAt uRed (g (uRed t, p)) (Ici t) t) ∧ ∀ t ∈ Icc t₀ T,
      ‖v t - Φ (uRed t, p)‖ ≤ Cem * ‖v t₀ - Φ (πV (v t₀), p)‖ * Real.exp (-μ * (t - t₀))

/-- Definitional expansion of `Dynamics.HasSlowManifoldEmergence`. -/
lemma hasSlowManifoldEmergence_def (Uadm : Set U) (j : V →L[ℝ] W) (F : V × P → W) (Bop : V × P → B)
    (πV : V →L[ℝ] U) (πW : W →L[ℝ] U) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W) (ν : U → ℝ)
    (Φ : U × P → V) (g : U × P → U) (r : U → ℝ) :
    HasSlowManifoldEmergence Uadm j F Bop πV πW ιV L ν Φ g r =
  (IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν ∧ (∀ u ∈ Uadm, 0 < r u) ∧
  IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Uadm r) Φ g ∧
  ∀ K : Set U, IsCompact K → K ⊆ Uadm → ∃ ρ δ μ Cem : ℝ, 0 < ρ ∧ (∀ u ∈ K, ρ ≤ r u) ∧ 0 < δ ∧
  0 < μ ∧ 0 < Cem ∧ ∀ (v : ℝ → V) (p : P) (t₀ T : ℝ), t₀ ≤ T → ‖p‖ < ρ →
    IsAdmissibleEvolutionaryTrajectory j F Bop v p t₀ T → (∀ t ∈ Icc t₀ T, πV (v t) ∈ K) →
    (∀ t ∈ Icc t₀ T, ‖v t - Φ (πV (v t), p)‖ ≤ δ) → ∃ uRed : ℝ → U, ContinuousOn uRed (Icc t₀ T) ∧
    (∀ t ∈ Icc t₀ T, (uRed t, p) ∈ parameterSliceSet Uadm r) ∧
    (∀ t ∈ Ico t₀ T, HasDerivWithinAt uRed (g (uRed t, p)) (Ici t) t) ∧ ∀ t ∈ Icc t₀ T,
      ‖v t - Φ (uRed t, p)‖ ≤ Cem * ‖v t₀ - Φ (πV (v t₀), p)‖ * Real.exp (-μ * (t - t₀))) := rfl

/-- Equivalence characterization of `Dynamics.HasSlowManifoldEmergence`. -/
@[grind =]
lemma hasSlowManifoldEmergence_iff {Uadm : Set U} {j : V →L[ℝ] W} {F : V × P → W} {Bop : V × P → B}
    {πV : V →L[ℝ] U} {πW : W →L[ℝ] U} {ιV : U →L[ℝ] V} {L : U → V →L[ℝ] W} {ν : U → ℝ}
    {Φ : U × P → V} {g : U × P → U} {r : U → ℝ} :
    HasSlowManifoldEmergence Uadm j F Bop πV πW ιV L ν Φ g r ↔
  IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν ∧ (∀ u ∈ Uadm, 0 < r u) ∧
  IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Uadm r) Φ g ∧
  ∀ K : Set U, IsCompact K → K ⊆ Uadm → ∃ ρ δ μ Cem : ℝ, 0 < ρ ∧ (∀ u ∈ K, ρ ≤ r u) ∧ 0 < δ ∧
  0 < μ ∧ 0 < Cem ∧ ∀ (v : ℝ → V) (p : P) (t₀ T : ℝ), t₀ ≤ T → ‖p‖ < ρ →
    IsAdmissibleEvolutionaryTrajectory j F Bop v p t₀ T → (∀ t ∈ Icc t₀ T, πV (v t) ∈ K) →
    (∀ t ∈ Icc t₀ T, ‖v t - Φ (πV (v t), p)‖ ≤ δ) → ∃ uRed : ℝ → U, ContinuousOn uRed (Icc t₀ T) ∧
    (∀ t ∈ Icc t₀ T, (uRed t, p) ∈ parameterSliceSet Uadm r) ∧
    (∀ t ∈ Ico t₀ T, HasDerivWithinAt uRed (g (uRed t, p)) (Ici t) t) ∧ ∀ t ∈ Icc t₀ T,
      ‖v t - Φ (uRed t, p)‖ ≤ Cem * ‖v t₀ - Φ (πV (v t₀), p)‖ * Real.exp (-μ * (t - t₀)) := Iff.rfl

section WithNormedSpacePB
variable [NormedSpace ℝ P]
section ReductionDefs
variable (Uadm : Set U) (j : V →L[ℝ] W) (F : V × P → W) (Bop : V × P → B) (πV : V →L[ℝ] U)
  (πW : W →L[ℝ] U) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W) (ν : U → ℝ)

/-- Residual-order asymptotic approximation predicate for $(\Phi, g)$ on
$\Omega(U_{\mathrm{adm}}, r)$. -/
def HasSlowManifoldResidualApprox (Φ : U × P → V) (g : U × P → U) (r : U → ℝ) : Prop :=
  IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν ∧ (∀ u ∈ Uadm, 0 < r u) ∧
  IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Uadm r) Φ g ∧
  ∀ (k : ℕ), 1 ≤ k → ∀ (Φapp : U × P → V) (gapp : U × P → U) (rapp : U → ℝ),
    (∀ u ∈ Uadm, 0 < rapp u) → ContinuousOn rapp Uadm →
    IsAsymptoticSlowChartApprox Uadm j F Bop πV ιV Φapp gapp (parameterSliceSet Uadm rapp) k →
    (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (0 : P)) (fun p ↦ Φapp (u, p) - Φ (u, p))
      (fun p ↦ ‖p‖ ^ k)) ∧ (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (0 : P))
      (fun p ↦ gapp (u, p) - g (u, p)) (fun p ↦ ‖p‖ ^ k)) ∧
    HasUniformResidualErrorTransfer Uadm j F Bop Φ g Φapp gapp r rapp k

/-- Definitional expansion of `Dynamics.HasSlowManifoldResidualApprox`. -/
lemma hasSlowManifoldResidualApprox_def (Φ : U × P → V) (g : U × P → U) (r : U → ℝ) :
    HasSlowManifoldResidualApprox Uadm j F Bop πV πW ιV L ν Φ g r =
  (IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν ∧ (∀ u ∈ Uadm, 0 < r u) ∧
  IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Uadm r) Φ g ∧
  ∀ (k : ℕ), 1 ≤ k → ∀ (Φapp : U × P → V) (gapp : U × P → U) (rapp : U → ℝ),
    (∀ u ∈ Uadm, 0 < rapp u) → ContinuousOn rapp Uadm →
    IsAsymptoticSlowChartApprox Uadm j F Bop πV ιV Φapp gapp (parameterSliceSet Uadm rapp) k →
    (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (0 : P)) (fun p ↦ Φapp (u, p) - Φ (u, p))
      (fun p ↦ ‖p‖ ^ k)) ∧ (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (0 : P))
      (fun p ↦ gapp (u, p) - g (u, p)) (fun p ↦ ‖p‖ ^ k)) ∧
    HasUniformResidualErrorTransfer Uadm j F Bop Φ g Φapp gapp r rapp k) := rfl

/-- Full slow-manifold reduction chart predicate: positive continuous $r$ on $U_{\mathrm{adm}}$
and $C^m$ invariant chart $(\Phi, g)$ enjoying emergence and residual approximation. -/
def IsSlowManifoldReductionChart (m : ℕ) (r : U → ℝ) (Φ : U × P → V) (g : U × P → U) : Prop :=
  (∀ u ∈ Uadm, 0 < r u) ∧ ContinuousOn r Uadm ∧ ContDiffOn ℝ m Φ (parameterSliceSet Uadm r) ∧
  ContDiffOn ℝ m g (parameterSliceSet Uadm r) ∧
  IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Uadm r) Φ g ∧
  HasSlowManifoldEmergence Uadm j F Bop πV πW ιV L ν Φ g r ∧
  HasSlowManifoldResidualApprox Uadm j F Bop πV πW ιV L ν Φ g r

/-- Definitional expansion of `Dynamics.IsSlowManifoldReductionChart`. -/
lemma isSlowManifoldReductionChart_def (m : ℕ) (r : U → ℝ) (Φ : U × P → V) (g : U × P → U) :
    IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g =
  ((∀ u ∈ Uadm, 0 < r u) ∧ ContinuousOn r Uadm ∧ ContDiffOn ℝ m Φ (parameterSliceSet Uadm r) ∧
  ContDiffOn ℝ m g (parameterSliceSet Uadm r) ∧
  IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Uadm r) Φ g ∧
  HasSlowManifoldEmergence Uadm j F Bop πV πW ιV L ν Φ g r ∧
  HasSlowManifoldResidualApprox Uadm j F Bop πV πW ιV L ν Φ g r) := rfl
end ReductionDefs

section ReductionAPI
variable {Uadm : Set U} {j : V →L[ℝ] W} {F : V × P → W} {Bop : V × P → B}
  {πV : V →L[ℝ] U} {πW : W →L[ℝ] U} {ιV : U →L[ℝ] V} {L : U → V →L[ℝ] W} {ν : U → ℝ}
/-- Equivalence characterization of `Dynamics.HasSlowManifoldResidualApprox`. -/
@[grind =]
lemma hasSlowManifoldResidualApprox_iff {Φ : U × P → V} {g : U × P → U} {r : U → ℝ} :
    HasSlowManifoldResidualApprox Uadm j F Bop πV πW ιV L ν Φ g r ↔
  IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν ∧ (∀ u ∈ Uadm, 0 < r u) ∧
  IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Uadm r) Φ g ∧
  ∀ (k : ℕ), 1 ≤ k → ∀ (Φapp : U × P → V) (gapp : U × P → U) (rapp : U → ℝ),
    (∀ u ∈ Uadm, 0 < rapp u) → ContinuousOn rapp Uadm →
    IsAsymptoticSlowChartApprox Uadm j F Bop πV ιV Φapp gapp (parameterSliceSet Uadm rapp) k →
    (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (0 : P)) (fun p ↦ Φapp (u, p) - Φ (u, p))
      (fun p ↦ ‖p‖ ^ k)) ∧ (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (0 : P))
      (fun p ↦ gapp (u, p) - g (u, p)) (fun p ↦ ‖p‖ ^ k)) ∧
    HasUniformResidualErrorTransfer Uadm j F Bop Φ g Φapp gapp r rapp k := Iff.rfl

/-- Equivalence characterization of `Dynamics.IsSlowManifoldReductionChart`. -/
@[grind =]
lemma isSlowManifoldReductionChart_iff {m : ℕ} {r : U → ℝ} {Φ : U × P → V} {g : U × P → U} :
    IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g ↔
  (∀ u ∈ Uadm, 0 < r u) ∧ ContinuousOn r Uadm ∧ ContDiffOn ℝ m Φ (parameterSliceSet Uadm r) ∧
  ContDiffOn ℝ m g (parameterSliceSet Uadm r) ∧
  IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Uadm r) Φ g ∧
  HasSlowManifoldEmergence Uadm j F Bop πV πW ιV L ν Φ g r ∧
  HasSlowManifoldResidualApprox Uadm j F Bop πV πW ιV L ν Φ g r := Iff.rfl

/-- Monotonicity of `Dynamics.IsSlowManifoldReductionChart` in the smoothness order $m$. -/
theorem IsSlowManifoldReductionChart.of_le {m₁ m₂ : ℕ} {r : U → ℝ} {Φ : U × P → V}
    {g : U × P → U} (h : IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m₂ r Φ g)
    (hle : m₁ ≤ m₂) : IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m₁ r Φ g :=
  let ⟨hr_pos, hr_cont, hΦ, hg, hinv, hem, happrox⟩ := h
  ⟨hr_pos, hr_cont, hΦ.of_le (by exact_mod_cast hle), hg.of_le (by exact_mod_cast hle),
    hinv, hem, happrox⟩
end ReductionAPI
end WithNormedSpacePB
end WithNormedSpaceB
end AsymptoticsPredicates
end EvolutionaryChartsAndReduction

end Dynamics
