module

public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.NilfactorGowers.HostKraCube
public import PaperLib.Dynamics.NilfactorGowers.Pronilsystem
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Cubic Dual Operators and Host–Kra Factor Sub-$\sigma$-Algebras

Construction (under standard Lean axioms) of the multilinear and diagonal cubic dual operators
$\mathcal{D}_k(\mathbf{f}), \mathcal{D}_k(f) \in L^\infty(X, \mu)$ via pushforward Radon–Nikodym
densities and $1$-Lipschitz complex radial clamping on $(X^{\{0, 1\}^k}, \mu^{[k]})$, together
with the $\mu$-completed Host–Kra canonical factor sub-$\sigma$-algebras $\mathcal{Z}_s(X)$,
filtration monotonicity, $T$-factor invariance, conditional-expectation seminorm orthogonality,
$L^2(\mu)$ lower bounds, invariant-set inclusion, weak-mixing collapse, and the Koopman
eigenfunction orthogonality bridge for $\mathcal{Z}_1(X)$.

## Main declarations
- `MeasureTheory.PuncturedCubeVertex`, `MeasureTheory.puncturedCubicProd`,
  `MeasureTheory.cubicDualFunctional`, `MeasureTheory.norm_cubicDualFunctional_le`.
- `MeasureTheory.cubicDualMultiOp`, `MeasureTheory.cubicDualOp`,
  `MeasureTheory.measurable_cubicDualMultiOp`, `MeasureTheory.norm_cubicDualMultiOp_le`,
  `MeasureTheory.memLp_top_cubicDualMultiOp`, `MeasureTheory.eLpNorm_cubicDualMultiOp_le`,
  `MeasureTheory.integral_mul_conj_cubicDualMultiOp`,
  `MeasureTheory.ae_eq_cubicDualMultiOp_of_integral_mul_conj`,
  `MeasureTheory.integral_mul_conj_cubicDualOp`,
  `MeasureTheory.cubicDualMultiOp_comp_ae_eq`, `MeasureTheory.cubicDualOp_comp_ae_eq`.
- `MeasureTheory.hostKraFactorSubSigmaAlgebra`, `MeasureTheory.hostKraFactorSubSigmaAlgebra_le`,
  `MeasureTheory.measurable_cubicDualMultiOp_hostKraFactor`,
  `MeasureTheory.measurable_cubicDualOp_hostKraFactor`,
  `MeasureTheory.measurable_hostKraFactorSubSigmaAlgebra_of_ae_eq`,
  `MeasureTheory.hostKraFactorSubSigmaAlgebra_mono`,
  `MeasureTheory.isFactorSubSigmaAlgebra_hostKraFactorSubSigmaAlgebra`,
  `MeasureTheory.hostKraCubicSeminorm_eq_zero_of_condExp_eq_zero`,
  `MeasureTheory.pow_le_eLpNorm_two_condExp_hostKraFactorSubSigmaAlgebra`.
- `MeasureTheory.measurableSet_hostKraFactorSubSigmaAlgebra_of_preimage_eq`,
  `MeasureTheory.ergodic_of_trivial_hostKraFactorSubSigmaAlgebra`,
  `MeasureTheory.condExp_sub_integral_eq_zero_of_trivial_subalgebra`,
  `MeasureTheory.cubicDualMultiOp_ae_eq_const_of_isWeaklyMixing`,
  `MeasureTheory.measure_eq_zero_or_one_hostKraFactor_of_isWeaklyMixing`,
  `MeasureTheory.exists_measurable_hostKraFactor_one_ae_eq_of_isKoopmanEigenfunction`,
  `MeasureTheory.integral_mul_conj_eq_zero_of_condExp_hostKraFactor_one_eq_zero`.
-/

@[expose] public section

open Filter Function ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace MeasureTheory

private lemma ae_norm_le_toReal_eLpNorm_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, ← ofReal_norm] at hx
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx

private lemma integral_mul_condExp_of_aestronglyMeasurable {X : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] (hm : m ≤ mX) {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℂ} (hf : Integrable f μ) (hg_m : AEStronglyMeasurable[m] g μ)
    (hg_top : MemLp g ⊤ μ) : ∫ x, f x * g x ∂μ = ∫ x, μ[f | m] x * g x ∂μ := by
  have : SigmaFinite (μ.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  calc ∫ x, f x * g x ∂μ
    _ = ∫ x, μ[fun u ↦ f u * g u | m] x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, μ[f | m] x * g x ∂μ := integral_congr_ae
        (condExp_bilin_of_aestronglyMeasurable_right (.mul ℝ ℂ) hg_m
          (hf.mul_of_top_left hg_top) hf)

/-! ### 1. Punctured Cubes and the Cubic Dual Functional -/
section PuncturedCubes

/-- Punctured discrete $k$-cube $\{0, 1\}^k \setminus \{\mathbf{0}\}$, where $\mathbf{0}$ is the
all-`false` vertex. -/
abbrev PuncturedCubeVertex (k : ℕ) : Type := {ω : Fin k → Bool // ω ≠ fun _ ↦ false}

@[simp] theorem PuncturedCubeVertex.coe_ne_const_false {k : ℕ} (ω : PuncturedCubeVertex k) :
    ω.1 ≠ fun _ ↦ false := ω.2

/-- Pointwise punctured cubic product $\prod_{\omega \in V_k^*} \mathcal{C}^{|\omega|_1}
f_\omega(x_\omega)$ on $X^{\{0, 1\}^k}$ for a tuple $\mathbf{f} = (f_\omega)_{\omega \in V_k^*}$. -/
noncomputable def puncturedCubicProd {X : Type*} (k : ℕ) (f : PuncturedCubeVertex k → X → ℂ)
    (x : (Fin k → Bool) → X) : ℂ :=
  ∏ ω : PuncturedCubeVertex k, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω.1) (f ω (x ω.1))

lemma puncturedCubicProd_def {X : Type*} (k : ℕ) (f : PuncturedCubeVertex k → X → ℂ)
    (x : (Fin k → Bool) → X) : puncturedCubicProd k f x = ∏ ω : PuncturedCubeVertex k,
      AddCommGroup.parityConj (AddCommGroup.cubeWeight ω.1) (f ω (x ω.1)) := rfl

@[simp, grind =] theorem puncturedCubicProd_zero {X : Type*} (f : PuncturedCubeVertex 0 → X → ℂ)
    (x : (Fin 0 → Bool) → X) : puncturedCubicProd 0 f x = 1 := by
  have : IsEmpty (PuncturedCubeVertex 0) := ⟨fun ω ↦ ω.2 (Subsingleton.elim ω.1 (fun _ ↦ false))⟩
  simp [puncturedCubicProd]

@[simp, grind =] theorem puncturedCubicProd_one {X : Type*} (k : ℕ) (x : (Fin k → Bool) → X) :
    puncturedCubicProd k 1 x = 1 := by simp [puncturedCubicProd]

/-- Multiplying $f(x_{\mathbf{0}})$ by the diagonal punctured cubic product recovers
`hostKraCubicProd`. -/
theorem puncturedCubicProd_const_mul {X : Type*} (k : ℕ) (f : X → ℂ) (x : (Fin k → Bool) → X) :
    f (x (fun _ ↦ false)) * puncturedCubicProd k (fun _ ↦ f) x = hostKraCubicProd k f x := by
  classical
  rw [puncturedCubicProd_def, hostKraCubicProd_def]
  have herase : (∏ ω : PuncturedCubeVertex k,
      AddCommGroup.parityConj (AddCommGroup.cubeWeight ω.1) (f (x ω.1))) =
      ∏ ω ∈ Finset.univ.erase (fun _ : Fin k ↦ false),
        AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (f (x ω)) :=
    Finset.prod_bij (fun ω _ ↦ ω.1) (fun ω _ ↦ Finset.mem_erase.mpr ⟨ω.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun ω hω ↦ ⟨⟨ω, (Finset.mem_erase.mp hω).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [herase]
  have h0 : f (x (fun _ ↦ false)) = AddCommGroup.parityConj
      (AddCommGroup.cubeWeight (fun _ : Fin k ↦ false)) (f (x (fun _ ↦ false))) := by simp
  conv_lhs => rw [h0]
  exact Finset.mul_prod_erase Finset.univ
    (fun ω ↦ AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (f (x ω))) (Finset.mem_univ _)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Membership of `puncturedCubicProd k f` in $L^\infty(\mu^{[k]})$ when each factor lies in
$L^\infty(\mu)$. -/
theorem memLp_top_puncturedCubicProd (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (k : ℕ)
    {f : PuncturedCubeVertex k → X → ℂ} (hf : ∀ ω, MemLp (f ω) ⊤ μ) :
    MemLp (puncturedCubicProd k f) ⊤ (hostKraCubeMeasure μ T k) := by
  have := isProbabilityMeasure_hostKraCubeMeasure μ T k; classical
  suffices ∀ s : Finset (PuncturedCubeVertex k), MemLp (fun x : (Fin k → Bool) → X ↦
      ∏ ω ∈ s, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω.1) (f ω (x ω.1))) ⊤
      (hostKraCubeMeasure μ T k) from this Finset.univ
  intro s
  refine Finset.induction_on s (by simpa using memLp_top_const (1 : ℂ)) fun a s has ih ↦ ?_
  have hfa := (hf a).comp_measurePreserving
    ⟨measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) a.1, map_eval_hostKraCubeMeasure μ T k a.1⟩
  have ha := hfa.of_le ((continuous_parityConj
    (AddCommGroup.cubeWeight a.1)).comp_aestronglyMeasurable hfa.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp)
  simpa only [Finset.prod_insert has, Function.comp_apply] using ha.fun_mul (p := ⊤) (q := ⊤) ih

/-- Almost-everywhere $L^\infty$ product bound on `puncturedCubicProd k f` under $\mu^{[k]}$. -/
theorem ae_norm_puncturedCubicProd_le (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (k : ℕ)
    {f : PuncturedCubeVertex k → X → ℂ} (hf : ∀ ω, MemLp (f ω) ⊤ μ) :
    ∀ᵐ x ∂hostKraCubeMeasure μ T k,
      ‖puncturedCubicProd k f x‖ ≤ ∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal := by
  have := isProbabilityMeasure_hostKraCubeMeasure μ T k
  have hae_all : ∀ᵐ x ∂hostKraCubeMeasure μ T k, ∀ ω : PuncturedCubeVertex k,
      ‖f ω (x ω.1)‖ ≤ (eLpNorm (f ω) ⊤ μ).toReal :=
    ae_all_iff.mpr fun ω ↦ (MeasurePreserving.quasiMeasurePreserving
      ⟨measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) ω.1,
        map_eval_hostKraCubeMeasure μ T k ω.1⟩).ae (ae_norm_le_toReal_eLpNorm_top (hf ω))
  filter_upwards [hae_all] with x hx
  rw [puncturedCubicProd_def, norm_prod]
  gcongr with ω; rw [AddCommGroup.norm_parityConj]; exact hx ω

/-- Cubic linear functional $\Lambda_{\mathbf{f}}(h) = \int_{X^{\{0, 1\}^k}} h(x_{\mathbf{0}})
\prod_{\omega \in V_k^*} \mathcal{C}^{|\omega|_1} f_\omega(x_\omega) \, d\mu^{[k]}(x)$ on
$L^1(X, \mu)$. -/
noncomputable def cubicDualFunctional (μ : Measure X) (T : X → X) (k : ℕ)
    (f : PuncturedCubeVertex k → X → ℂ) (h : X → ℂ) : ℂ :=
  ∫ x, h (x (fun _ ↦ false)) * puncturedCubicProd k f x ∂hostKraCubeMeasure μ T k

lemma cubicDualFunctional_def (μ : Measure X) (T : X → X) (k : ℕ)
    (f : PuncturedCubeVertex k → X → ℂ) (h : X → ℂ) : cubicDualFunctional μ T k f h =
      ∫ x, h (x (fun _ ↦ false)) * puncturedCubicProd k f x ∂hostKraCubeMeasure μ T k := rfl

@[simp, grind =] theorem cubicDualFunctional_zero_right (μ : Measure X) (T : X → X) (k : ℕ)
    (f : PuncturedCubeVertex k → X → ℂ) : cubicDualFunctional μ T k f 0 = 0 := by
  simp [cubicDualFunctional]

/-- Operator-norm bound $|\Lambda_{\mathbf{f}}(h)| \le \|h\|_{L^1(\mu)} \prod_{\omega \in V_k^*}
\|f_\omega\|_{L^\infty(\mu)}$ on a standard Borel probability space $(X, \mu)$. -/
theorem norm_cubicDualFunctional_le (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (k : ℕ)
    {f : PuncturedCubeVertex k → X → ℂ} (hf : ∀ ω, MemLp (f ω) ⊤ μ) {h : X → ℂ}
    (hh : Integrable h μ) :
    ‖cubicDualFunctional μ T k f h‖ ≤
      (∫ u, ‖h u‖ ∂μ) * ∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal := by
  let ν := hostKraCubeMeasure μ T k; have := isProbabilityMeasure_hostKraCubeMeasure μ T k
  let M : ℝ := ∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal
  have hmp0 : MeasurePreserving (fun x : (Fin k → Bool) → X ↦ x (fun _ ↦ false)) ν μ :=
    ⟨measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) (fun _ ↦ false),
      map_eval_hostKraCubeMeasure μ T k (fun _ ↦ false)⟩
  have hh0 : Integrable (fun x : (Fin k → Bool) → X ↦ h (x (fun _ ↦ false))) ν :=
    hmp0.integrable_comp_of_integrable hh
  have hint : Integrable (fun x ↦ ‖h (x (fun _ ↦ false)) * puncturedCubicProd k f x‖) ν :=
    (hh0.mul_of_top_left (memLp_top_puncturedCubicProd μ T k hf)).norm
  have hae : ∀ᵐ x ∂ν, ‖h (x (fun _ ↦ false)) * puncturedCubicProd k f x‖ ≤
      ‖h (x (fun _ ↦ false))‖ * M := by
    filter_upwards [ae_norm_puncturedCubicProd_le μ T k hf] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hint0 : ∫ x : (Fin k → Bool) → X, ‖h (x (fun _ ↦ false))‖ ∂ν = ∫ u, ‖h u‖ ∂μ :=
    (integral_map hmp0.measurable.aemeasurable
      (hmp0.map_eq.symm ▸ hh.norm.aestronglyMeasurable)).symm.trans (by rw [hmp0.map_eq])
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hint (hh0.norm.mul_const M) hae).trans_eq
      ((integral_mul_const M _).trans (by rw [hint0])))
end PuncturedCubes

/-! ### 2. Constructive Radon–Nikodym Cubic Dual Operators -/
section PushforwardRadonNikodym
variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]

/-- Nonnegative pushforward Radon–Nikodym density for a bounded nonnegative measurable function
$\varphi : Y \to \mathbb{R}$ along a measure-preserving map $\pi : Y \to X$. -/
noncomputable def pushforwardRnReal (ν : Measure Y) (μ : Measure X) (π : Y → X)
    (φ : Y → ℝ) (u : X) : ℝ :=
  (((ν.withDensity (fun y ↦ ENNReal.ofReal (φ y))).map π).rnDeriv μ u).toReal

lemma pushforwardRnReal_def (ν : Measure Y) (μ : Measure X) (π : Y → X) (φ : Y → ℝ) (u : X) :
    pushforwardRnReal ν μ π φ u =
      (((ν.withDensity (fun y ↦ ENNReal.ofReal (φ y))).map π).rnDeriv μ u).toReal := rfl

private lemma measurable_pushforwardRnReal (ν : Measure Y) (μ : Measure X) (π : Y → X)
    (φ : Y → ℝ) : Measurable (pushforwardRnReal ν μ π φ) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

private lemma pushforward_withDensity_le {ν : Measure Y} {μ : Measure X} {π : Y → X}
    (hπ : MeasurePreserving π ν μ) {φ : Y → ℝ} {B : ℝ} (hφ_le : ∀ y, φ y ≤ B) :
    (ν.withDensity (fun y ↦ ENNReal.ofReal (φ y))).map π ≤ ENNReal.ofReal B • μ := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply hπ.measurable hs, withDensity_apply _ (hπ.measurable hs),
    smul_apply, smul_eq_mul]
  calc ∫⁻ y in π ⁻¹' s, ENNReal.ofReal (φ y) ∂ν
    _ ≤ ∫⁻ _ in π ⁻¹' s, ENNReal.ofReal B ∂ν :=
        lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hφ_le y)
    _ = ENNReal.ofReal B * ν (π ⁻¹' s) := by simp
    _ = ENNReal.ofReal B * μ s := by rw [← hπ.measure_preimage hs.nullMeasurableSet]

private lemma ae_le_of_forall_gt_measure_toReal_mul_le {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → ℝ} {M : ℝ}
    (h : ∀ c : ℝ, M < c → (μ {u | c ≤ F u}).toReal * c ≤ (μ {u | c ≤ F u}).toReal * M) :
    ∀ᵐ u ∂μ, F u ≤ M := by
  have hnull (n : ℕ) : ∀ᵐ u ∂μ, F u < M + 1 / ((n : ℝ) + 1) := by
    let c : ℝ := M + 1 / ((n : ℝ) + 1)
    have hMc : M < c := lt_add_of_pos_right M (by positivity)
    have hle := h c hMc
    have htr0 : (μ {u | c ≤ F u}).toReal = 0 :=
      le_antisymm (by nlinarith [ENNReal.toReal_nonneg (a := μ {u | c ≤ F u})])
        ENNReal.toReal_nonneg
    have hs0 : μ {u | c ≤ F u} = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp htr0).resolve_right (measure_ne_top μ _)
    rw [eventually_iff, mem_ae_iff]; convert hs0 using 2; ext u; simp [c]
  filter_upwards [ae_all_iff.mpr hnull] with u hu
  by_contra hgt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hgt))
  linarith [hu n]

private lemma memLp_top_pushforwardRnReal {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure μ]
    {π : Y → X} (hπ : MeasurePreserving π ν μ) {φ : Y → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ_le : ∀ y, φ y ≤ B) : MemLp (fun u ↦ (pushforwardRnReal ν μ π φ u : ℂ)) ⊤ μ := by
  let ρ : Measure X := (ν.withDensity (fun y ↦ ENNReal.ofReal (φ y))).map π
  have hρ_le : ρ ≤ ENNReal.ofReal B • μ := pushforward_withDensity_le hπ hφ_le
  have hae : ∀ᵐ u ∂μ, pushforwardRnReal ν μ π φ u ≤ B := by
    refine ae_le_of_forall_gt_measure_toReal_mul_le fun c hgt ↦ ?_
    let s : Set X := {u : X | c ≤ (ρ.rnDeriv μ u).toReal}
    have hineq : ENNReal.ofReal c * μ s ≤ ENNReal.ofReal B * μ s := calc
      ENNReal.ofReal c * μ s = ∫⁻ _ in s, ENNReal.ofReal c ∂μ := by simp
      _ ≤ ∫⁻ u in s, ρ.rnDeriv μ u ∂μ := setLIntegral_mono (Measure.measurable_rnDeriv ρ μ)
          fun u hu ↦ ENNReal.ofReal_le_of_le_toReal hu
      _ ≤ ρ s := Measure.setLIntegral_rnDeriv_le s
      _ ≤ ENNReal.ofReal B * μ s := hρ_le s
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ s)) hineq
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hB.trans hgt.le),
      ENNReal.toReal_ofReal hB] at htr
    change (μ s).toReal * c ≤ (μ s).toReal * B; linarith
  refine memLp_top_of_bound (Complex.measurable_ofReal.comp
      (measurable_pushforwardRnReal ν μ π φ)).aestronglyMeasurable B ?_
  filter_upwards [hae] with u hu
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ pushforwardRnReal ν μ π φ u from ENNReal.toReal_nonneg)]; exact hu

private lemma integral_mul_pushforwardRnReal {ν : Measure Y} [IsProbabilityMeasure ν]
    {μ : Measure X} [IsProbabilityMeasure μ] {π : Y → X} (hπ : MeasurePreserving π ν μ)
    {φ : Y → ℝ} (hφm : Measurable φ) (hφ0 : ∀ y, 0 ≤ φ y) {B : ℝ} (hφ_le : ∀ y, φ y ≤ B)
    {h : X → ℂ} (hh : Integrable h μ) :
    ∫ u, h u * (pushforwardRnReal ν μ π φ u : ℂ) ∂μ = ∫ y, h (π y) * (φ y : ℂ) ∂ν := by
  let ρ : Measure X := (ν.withDensity (fun y ↦ ENNReal.ofReal (φ y))).map π
  have hρ_le : ρ ≤ ENNReal.ofReal B • μ := pushforward_withDensity_le hπ hφ_le
  have : IsFiniteMeasure ρ := ⟨(hρ_le univ).trans_lt (by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  have hac : ρ ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ h0 ↦
    nonpos_iff_eq_zero.mp ((hρ_le s).trans_eq (by simp [h0]))
  have hhρ : Integrable h ρ := (hh.smul_measure ENNReal.ofReal_ne_top).mono_measure hρ_le
  have hlhs : ∫ u, h u * (pushforwardRnReal ν μ π φ u : ℂ) ∂μ = ∫ u, h u ∂ρ := by
    rw [show (fun u ↦ h u * (pushforwardRnReal ν μ π φ u : ℂ)) =
        fun u ↦ (ρ.rnDeriv μ u).toReal • h u by
      ext u; simp [pushforwardRnReal, ρ, Complex.real_smul, mul_comm],
      ← integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ρ μ)
        (Measure.rnDeriv_lt_top ρ μ) h, Measure.withDensity_rnDeriv_eq ρ μ hac]
  have hrhs : ∫ u, h u ∂ρ = ∫ y, h (π y) * (φ y : ℂ) ∂ν := by
    rw [integral_map hπ.measurable.aemeasurable (by simpa [ρ] using hhρ.aestronglyMeasurable),
      integral_withDensity_eq_integral_toReal_smul hφm.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun y ↦ h (π y))]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hφ0 y), Complex.real_smul, mul_comm]
  exact hlhs.trans hrhs

/-- Unclamped complex pushforward Radon–Nikodym density of a bounded observable
$\Psi : Y \to \mathbb{C}$ along $\pi : Y \to X$. -/
noncomputable def pushforwardRnComplex (ν : Measure Y) (μ : Measure X) (π : Y → X)
    (Ψ : Y → ℂ) (u : X) : ℂ :=
  ((pushforwardRnReal ν μ π (fun y ↦ max (Ψ y).re 0) u -
      pushforwardRnReal ν μ π (fun y ↦ max (-(Ψ y).re) 0) u : ℝ) : ℂ) -
    Complex.I * ((pushforwardRnReal ν μ π (fun y ↦ max (Ψ y).im 0) u -
      pushforwardRnReal ν μ π (fun y ↦ max (-(Ψ y).im) 0) u : ℝ) : ℂ)

lemma pushforwardRnComplex_def (ν : Measure Y) (μ : Measure X) (π : Y → X) (Ψ : Y → ℂ) (u : X) :
    pushforwardRnComplex ν μ π Ψ u =
      ((pushforwardRnReal ν μ π (fun y ↦ max (Ψ y).re 0) u -
          pushforwardRnReal ν μ π (fun y ↦ max (-(Ψ y).re) 0) u : ℝ) : ℂ) -
        Complex.I * ((pushforwardRnReal ν μ π (fun y ↦ max (Ψ y).im 0) u -
          pushforwardRnReal ν μ π (fun y ↦ max (-(Ψ y).im) 0) u : ℝ) : ℂ) := rfl

private lemma measurable_pushforwardRnComplex (ν : Measure Y) (μ : Measure X) (π : Y → X)
    (Ψ : Y → ℂ) : Measurable (pushforwardRnComplex ν μ π Ψ) := by
  unfold pushforwardRnComplex
  exact (Complex.measurable_ofReal.comp ((measurable_pushforwardRnReal _ _ _ _).sub
    (measurable_pushforwardRnReal _ _ _ _))).sub (measurable_const.mul
      (Complex.measurable_ofReal.comp ((measurable_pushforwardRnReal _ _ _ _).sub
        (measurable_pushforwardRnReal _ _ _ _))))

private lemma max_pos_neg_le_of_abs_le {a B : ℝ} (hB : 0 ≤ B) (ha : |a| ≤ B) :
    max a 0 ≤ B ∧ max (-a) 0 ≤ B :=
  ⟨max_le ((le_abs_self a).trans ha) hB, max_le ((neg_le_abs a).trans ha) hB⟩

private lemma memLp_top_pushforwardRnComplex {ν : Measure Y} {μ : Measure X}
    [IsProbabilityMeasure μ] {π : Y → X} (hπ : MeasurePreserving π ν μ) {Ψ : Y → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hΨ_le : ∀ y, ‖Ψ y‖ ≤ B) : MemLp (pushforwardRnComplex ν μ π Ψ) ⊤ μ := by
  have hre (y : Y) := max_pos_neg_le_of_abs_le hB ((Complex.abs_re_le_norm (Ψ y)).trans (hΨ_le y))
  have him (y : Y) := max_pos_neg_le_of_abs_le hB ((Complex.abs_im_le_norm (Ψ y)).trans (hΨ_le y))
  rw [show pushforwardRnComplex ν μ π Ψ = fun u ↦
      ((pushforwardRnReal ν μ π (fun y ↦ max (Ψ y).re 0) u : ℂ) -
        (pushforwardRnReal ν μ π (fun y ↦ max (-(Ψ y).re) 0) u : ℂ)) -
      Complex.I * ((pushforwardRnReal ν μ π (fun y ↦ max (Ψ y).im 0) u : ℂ) -
        (pushforwardRnReal ν μ π (fun y ↦ max (-(Ψ y).im) 0) u : ℂ)) by
    ext u; simp [pushforwardRnComplex]]
  exact ((memLp_top_pushforwardRnReal hπ hB fun y ↦ (hre y).1).sub
    (memLp_top_pushforwardRnReal hπ hB fun y ↦ (hre y).2)).sub
      (((memLp_top_pushforwardRnReal hπ hB fun y ↦ (him y).1).sub
        (memLp_top_pushforwardRnReal hπ hB fun y ↦ (him y).2)).const_mul Complex.I)

private lemma integral_mul_conj_pushforwardRnComplex {ν : Measure Y} {μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {π : Y → X} (hπ : MeasurePreserving π ν μ)
    {Ψ : Y → ℂ} (hΨm : Measurable Ψ) {M : ℝ} (hM : 0 ≤ M) (hΨ_le : ∀ y, ‖Ψ y‖ ≤ M) {g : X → ℂ}
    (hg : Integrable g μ) :
    ∫ u, g u * starRingEnd ℂ (pushforwardRnComplex ν μ π Ψ u) ∂μ = ∫ y, g (π y) * Ψ y ∂ν := by
  let φ₁ : Y → ℝ := fun y ↦ max (Ψ y).re 0; let φ₂ : Y → ℝ := fun y ↦ max (-(Ψ y).re) 0
  let φ₃ : Y → ℝ := fun y ↦ max (Ψ y).im 0; let φ₄ : Y → ℝ := fun y ↦ max (-(Ψ y).im) 0
  have h1m : Measurable φ₁ := (Complex.measurable_re.comp hΨm).max measurable_const
  have h2m : Measurable φ₂ := (Complex.measurable_re.comp hΨm).neg.max measurable_const
  have h3m : Measurable φ₃ := (Complex.measurable_im.comp hΨm).max measurable_const
  have h4m : Measurable φ₄ := (Complex.measurable_im.comp hΨm).neg.max measurable_const
  have hreB (y : Y) := max_pos_neg_le_of_abs_le hM ((Complex.abs_re_le_norm (Ψ y)).trans (hΨ_le y))
  have himB (y : Y) := max_pos_neg_le_of_abs_le hM ((Complex.abs_im_le_norm (Ψ y)).trans (hΨ_le y))
  have h1b : ∀ y, φ₁ y ≤ M := fun y ↦ (hreB y).1; have h2b : ∀ y, φ₂ y ≤ M := fun y ↦ (hreB y).2
  have h3b : ∀ y, φ₃ y ≤ M := fun y ↦ (himB y).1; have h4b : ∀ y, φ₄ y ≤ M := fun y ↦ (himB y).2
  have hiX {φ : Y → ℝ} (hle : ∀ y, φ y ≤ M) :
      Integrable (fun u ↦ g u * (pushforwardRnReal ν μ π φ u : ℂ)) μ :=
    hg.mul_of_top_left (memLp_top_pushforwardRnReal hπ hM hle)
  have hiY {φ : Y → ℝ} (hm : Measurable φ) (h0 : ∀ y, 0 ≤ φ y) (hle : ∀ y, φ y ≤ M) :
      Integrable (fun y ↦ g (π y) * (φ y : ℂ)) ν :=
    (hπ.integrable_comp_of_integrable hg).mul_of_top_left (memLp_top_of_bound
      (Complex.measurable_ofReal.comp hm).aestronglyMeasurable M (Eventually.of_forall fun y ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 y)]; exact hle y))
  have hlhs : (fun u ↦ g u * starRingEnd ℂ (pushforwardRnComplex ν μ π Ψ u)) =
      fun u ↦ (g u * (pushforwardRnReal ν μ π φ₁ u : ℂ) -
          g u * (pushforwardRnReal ν μ π φ₂ u : ℂ)) +
        Complex.I * (g u * (pushforwardRnReal ν μ π φ₃ u : ℂ) -
          g u * (pushforwardRnReal ν μ π φ₄ u : ℂ)) := by
    ext u; simp only [pushforwardRnComplex, φ₁, φ₂, φ₃, φ₄, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]; ring
  have hiX12 : Integrable (fun u ↦ g u * (pushforwardRnReal ν μ π φ₁ u : ℂ) -
      g u * (pushforwardRnReal ν μ π φ₂ u : ℂ)) μ := (hiX h1b).sub (hiX h2b)
  have hiX34 : Integrable (fun u ↦ g u * (pushforwardRnReal ν μ π φ₃ u : ℂ) -
      g u * (pushforwardRnReal ν μ π φ₄ u : ℂ)) μ := (hiX h3b).sub (hiX h4b)
  have hiY1 := hiY h1m (fun _ ↦ le_max_right _ _) h1b
  have hiY2 := hiY h2m (fun _ ↦ le_max_right _ _) h2b
  have hiY3 := hiY h3m (fun _ ↦ le_max_right _ _) h3b
  have hiY4 := hiY h4m (fun _ ↦ le_max_right _ _) h4b
  have hiY12 : Integrable (fun y ↦ g (π y) * (φ₁ y : ℂ) - g (π y) * (φ₂ y : ℂ)) ν := hiY1.sub hiY2
  have hiY34 : Integrable (fun y ↦ g (π y) * (φ₃ y : ℂ) - g (π y) * (φ₄ y : ℂ)) ν := hiY3.sub hiY4
  rw [hlhs, integral_add hiX12 (hiX34.const_mul _),
    integral_sub (hiX h1b) (hiX h2b), integral_const_mul, integral_sub (hiX h3b) (hiX h4b),
    integral_mul_pushforwardRnReal hπ h1m (fun _ ↦ le_max_right _ _) h1b hg,
    integral_mul_pushforwardRnReal hπ h2m (fun _ ↦ le_max_right _ _) h2b hg,
    integral_mul_pushforwardRnReal hπ h3m (fun _ ↦ le_max_right _ _) h3b hg,
    integral_mul_pushforwardRnReal hπ h4m (fun _ ↦ le_max_right _ _) h4b hg,
    ← integral_sub hiY1 hiY2, ← integral_sub hiY3 hiY4, ← integral_const_mul,
    ← integral_add hiY12 (hiY34.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hmax (r : ℝ) : max r 0 - max (-r) 0 = r := by
    rcases le_total 0 r with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
  calc (g (π y) * (φ₁ y : ℂ) - g (π y) * (φ₂ y : ℂ)) +
      Complex.I * (g (π y) * (φ₃ y : ℂ) - g (π y) * (φ₄ y : ℂ))
    _ = g (π y) * (((φ₁ y - φ₂ y : ℝ) : ℂ) + Complex.I * ((φ₃ y - φ₄ y : ℝ) : ℂ)) := by
        push_cast; ring
    _ = g (π y) * Ψ y := by rw [hmax (Ψ y).re, hmax (Ψ y).im, mul_comm Complex.I, Complex.re_add_im]

/-- Measurable representative of $g \in L^\infty(\mu)$ radially clamped onto the disk of radius
$\|g\|_{L^\infty(\mu)}$ via `Complex.radialClamp`, returning $0$ if $g \notin L^\infty(\mu)$. -/
noncomputable def clampedMeasurableRep (μ : Measure X) (g : X → ℂ) (x : X) : ℂ := by
  classical
  exact if hg : MemLp g ⊤ μ then
    Complex.radialClamp (eLpNorm g ⊤ μ).toReal (hg.aestronglyMeasurable.aemeasurable.mk g x)
  else 0

lemma clampedMeasurableRep_def (μ : Measure X) (g : X → ℂ) (x : X) :
    clampedMeasurableRep μ g x = by
      classical
      exact if hg : MemLp g ⊤ μ then
        Complex.radialClamp (eLpNorm g ⊤ μ).toReal (hg.aestronglyMeasurable.aemeasurable.mk g x)
      else 0 := rfl

private lemma measurable_clampedMeasurableRep (μ : Measure X) (g : X → ℂ) :
    Measurable (clampedMeasurableRep μ g) := by
  classical
  by_cases hg : MemLp g ⊤ μ
  · rw [show clampedMeasurableRep μ g = fun x ↦
        Complex.radialClamp (eLpNorm g ⊤ μ).toReal (hg.aestronglyMeasurable.aemeasurable.mk g x) by
      ext x; simp [clampedMeasurableRep, hg]]
    exact (Complex.continuous_radialClamp ENNReal.toReal_nonneg).measurable.comp
      hg.aestronglyMeasurable.aemeasurable.measurable_mk
  · rw [show clampedMeasurableRep μ g = 0 by ext x; simp [clampedMeasurableRep, hg]]
    exact measurable_const

private lemma norm_clampedMeasurableRep_le (μ : Measure X) {g : X → ℂ} (hg : MemLp g ⊤ μ)
    (x : X) : ‖clampedMeasurableRep μ g x‖ ≤ (eLpNorm g ⊤ μ).toReal := by
  simp only [clampedMeasurableRep, hg, ↓reduceDIte]
  exact Complex.norm_radialClamp_le ENNReal.toReal_nonneg _

private lemma clampedMeasurableRep_ae_eq (μ : Measure X) {g : X → ℂ} (hg : MemLp g ⊤ μ) :
    clampedMeasurableRep μ g =ᵐ[μ] g := by
  filter_upwards [hg.aestronglyMeasurable.aemeasurable.ae_eq_mk,
    ae_norm_le_toReal_eLpNorm_top hg] with x hmk hle
  simp only [clampedMeasurableRep, hg, ↓reduceDIte, ← hmk]
  exact Complex.radialClamp_of_norm_le hle
end PushforwardRadonNikodym

section CubicDualOperators
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Multilinear cubic dual operator $\mathcal{D}_k(\mathbf{f}) \in L^\infty(X, \mu)$ for a tuple
$\mathbf{f} = (f_\omega)_{\omega \in V_k^*}$, constructed via pushforward Radon–Nikodym density of
$\mu^{[k]}$ along $x \mapsto x_{\mathbf{0}}$ and radial clamping onto the disk of radius
$\prod_{\omega \in V_k^*} \|f_\omega\|_{L^\infty(\mu)}$. -/
noncomputable def cubicDualMultiOp (μ : Measure X) (T : X → X) (k : ℕ)
    (f : PuncturedCubeVertex k → X → ℂ) (u : X) : ℂ := by
  classical
  exact if ∀ ω, MemLp (f ω) ⊤ μ then
    Complex.radialClamp (∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal)
      (pushforwardRnComplex (hostKraCubeMeasure μ T k) μ
        (fun x : (Fin k → Bool) → X ↦ x (fun _ ↦ false))
        (puncturedCubicProd k (fun ω ↦ clampedMeasurableRep μ (f ω))) u)
  else 0

lemma cubicDualMultiOp_def (μ : Measure X) (T : X → X) (k : ℕ)
    (f : PuncturedCubeVertex k → X → ℂ) (u : X) :
    cubicDualMultiOp μ T k f u = by
      classical
      exact if ∀ ω, MemLp (f ω) ⊤ μ then
        Complex.radialClamp (∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal)
          (pushforwardRnComplex (hostKraCubeMeasure μ T k) μ
            (fun x : (Fin k → Bool) → X ↦ x (fun _ ↦ false))
            (puncturedCubicProd k (fun ω ↦ clampedMeasurableRep μ (f ω))) u)
      else 0 := rfl

/-- Diagonal cubic dual operator $\mathcal{D}_k(f) = \mathcal{D}_k(f, \dots, f)$ on $(X, \mu, T)$.
-/
noncomputable def cubicDualOp (μ : Measure X) (T : X → X) (k : ℕ) (f : X → ℂ) : X → ℂ :=
  cubicDualMultiOp μ T k (fun _ ↦ f)

lemma cubicDualOp_def (μ : Measure X) (T : X → X) (k : ℕ) (f : X → ℂ) :
    cubicDualOp μ T k f = cubicDualMultiOp μ T k (fun _ ↦ f) := rfl

@[simp, grind =] lemma cubicDualOp_apply (μ : Measure X) (T : X → X) (k : ℕ) (f : X → ℂ) (u : X) :
    cubicDualOp μ T k f u = cubicDualMultiOp μ T k (fun _ ↦ f) u := rfl

@[simp, grind =] theorem cubicDualMultiOp_succ_zero (μ : Measure X) (T : X → X) (k : ℕ) (u : X) :
    cubicDualMultiOp μ T (k + 1) 0 u = 0 := by
  unfold cubicDualMultiOp; split_ifs with hf
  · have hω₁ : PuncturedCubeVertex (k + 1) := ⟨fun _ ↦ true, fun h ↦ by simpa using congrFun h 0⟩
    have hprod : (∏ ω : PuncturedCubeVertex (k + 1),
        (eLpNorm ((0 : PuncturedCubeVertex (k + 1) → X → ℂ) ω) ⊤ μ).toReal) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ hω₁) (by simp)
    rw [hprod, Complex.radialClamp_zero_left]
  · rfl

/-- The diagonal cubic dual operator vanishes on the zero function at positive degree. -/
theorem cubicDualOp_succ_zero (μ : Measure X) (T : X → X) (k : ℕ) (u : X) :
    cubicDualOp μ T (k + 1) 0 u = 0 := cubicDualMultiOp_succ_zero μ T k u

/-- Ambient measurability of `cubicDualMultiOp`. -/
theorem measurable_cubicDualMultiOp (μ : Measure X) (T : X → X) (k : ℕ)
    (f : PuncturedCubeVertex k → X → ℂ) : Measurable (cubicDualMultiOp μ T k f) := by
  classical
  by_cases hf : ∀ ω, MemLp (f ω) ⊤ μ
  · rw [show cubicDualMultiOp μ T k f = fun u ↦
        Complex.radialClamp (∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal)
          (pushforwardRnComplex (hostKraCubeMeasure μ T k) μ
            (fun x : (Fin k → Bool) → X ↦ x (fun _ ↦ false))
            (puncturedCubicProd k (fun ω ↦ clampedMeasurableRep μ (f ω))) u) by
      ext u; unfold cubicDualMultiOp; split_ifs; rfl]
    exact (Complex.continuous_radialClamp
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).measurable.comp
        (measurable_pushforwardRnComplex _ _ _ _)
  · rw [show cubicDualMultiOp μ T k f = 0 by ext u; unfold cubicDualMultiOp; split_ifs; rfl]
    exact measurable_const

/-- Ambient measurability of `cubicDualOp`. -/
theorem measurable_cubicDualOp (μ : Measure X) (T : X → X) (k : ℕ) (f : X → ℂ) :
    Measurable (cubicDualOp μ T k f) := measurable_cubicDualMultiOp μ T k (fun _ ↦ f)

/-- Pointwise norm bound $\|\mathcal{D}_k(\mathbf{f})(x)\| \le \prod_{\omega \in V_k^*}
\|f_\omega\|_{L^\infty(\mu)}$. -/
theorem norm_cubicDualMultiOp_le (μ : Measure X) (T : X → X) (k : ℕ)
    (f : PuncturedCubeVertex k → X → ℂ) (x : X) :
    ‖cubicDualMultiOp μ T k f x‖ ≤ ∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal := by
  have hM : 0 ≤ ∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal :=
    Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  unfold cubicDualMultiOp; split_ifs
  · exact Complex.norm_radialClamp_le hM _
  · simpa only [norm_zero] using hM

/-- Pointwise norm bound on the diagonal cubic dual operator `cubicDualOp`. -/
theorem norm_cubicDualOp_le (μ : Measure X) (T : X → X) (k : ℕ) (f : X → ℂ) (x : X) :
    ‖cubicDualOp μ T k f x‖ ≤ ∏ _ω : PuncturedCubeVertex k, (eLpNorm f ⊤ μ).toReal :=
  norm_cubicDualMultiOp_le μ T k (fun _ ↦ f) x

/-- Membership of `cubicDualMultiOp μ T k f` in $L^\infty(X, \mu)$. -/
theorem memLp_top_cubicDualMultiOp (μ : Measure X) (T : X → X) (k : ℕ)
    (f : PuncturedCubeVertex k → X → ℂ) : MemLp (cubicDualMultiOp μ T k f) ⊤ μ :=
  memLp_top_of_bound (measurable_cubicDualMultiOp μ T k f).aestronglyMeasurable
    (∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal)
    (Eventually.of_forall (norm_cubicDualMultiOp_le μ T k f))

/-- Essential supremum bound $\|\mathcal{D}_k(\mathbf{f})\|_{L^\infty(\mu)} \le
\prod_{\omega \in V_k^*} \|f_\omega\|_{L^\infty(\mu)}$. -/
theorem eLpNorm_cubicDualMultiOp_le (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (k : ℕ)
    {f : PuncturedCubeVertex k → X → ℂ} (hf : ∀ ω, MemLp (f ω) ⊤ μ) :
    eLpNorm (cubicDualMultiOp μ T k f) ⊤ μ ≤ ∏ ω : PuncturedCubeVertex k, eLpNorm (f ω) ⊤ μ := by
  calc eLpNorm (cubicDualMultiOp μ T k f) ⊤ μ
    _ ≤ μ univ ^ (⊤ : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal (∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal) :=
        eLpNorm_le_of_ae_bound (measurable_cubicDualMultiOp μ T k f).aestronglyMeasurable
          (Eventually.of_forall (norm_cubicDualMultiOp_le μ T k f))
    _ = ENNReal.ofReal (∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal) := by simp
    _ = ∏ ω : PuncturedCubeVertex k, eLpNorm (f ω) ⊤ μ := by
        rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
        exact Finset.prod_congr rfl fun ω _ ↦ ENNReal.ofReal_toReal (hf ω).eLpNorm_lt_top.ne

/-- Membership of `cubicDualOp μ T k f` in $L^\infty(X, \mu)$. -/
theorem memLp_top_cubicDualOp (μ : Measure X) (T : X → X) (k : ℕ) (f : X → ℂ) :
    MemLp (cubicDualOp μ T k f) ⊤ μ := memLp_top_cubicDualMultiOp μ T k (fun _ ↦ f)

/-- Essential supremum bound on `cubicDualOp`. -/
theorem eLpNorm_cubicDualOp_le (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (k : ℕ)
    {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    eLpNorm (cubicDualOp μ T k f) ⊤ μ ≤ ∏ _ω : PuncturedCubeVertex k, eLpNorm f ⊤ μ :=
  eLpNorm_cubicDualMultiOp_le μ T k (fun _ ↦ hf)

/-- Defining $L^1$–$L^\infty$ duality identity
$\int_X h(u) \overline{\mathcal{D}_k(\mathbf{f})(u)} \, d\mu(u) = \Lambda_{\mathbf{f}}(h)$
for every $h \in L^1(X, \mu)$ and bounded tuple $\mathbf{f} \in L^\infty(\mu)^{V_k^*}$. -/
theorem integral_mul_conj_cubicDualMultiOp (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (k : ℕ) {f : PuncturedCubeVertex k → X → ℂ} (hf : ∀ ω, MemLp (f ω) ⊤ μ) {h : X → ℂ}
    (hh : Integrable h μ) :
    ∫ u, h u * starRingEnd ℂ (cubicDualMultiOp μ T k f u) ∂μ = cubicDualFunctional μ T k f h := by
  let ν := hostKraCubeMeasure μ T k; have := isProbabilityMeasure_hostKraCubeMeasure μ T k
  let M : ℝ := ∏ ω : PuncturedCubeVertex k, (eLpNorm (f ω) ⊤ μ).toReal
  have hM : 0 ≤ M := Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  let π : ((Fin k → Bool) → X) → X := fun x ↦ x (fun _ ↦ false)
  have hπ : MeasurePreserving π ν μ :=
    ⟨measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) (fun _ ↦ false),
      map_eval_hostKraCubeMeasure μ T k (fun _ ↦ false)⟩
  let Ψ : ((Fin k → Bool) → X) → ℂ :=
    puncturedCubicProd k (fun ω ↦ clampedMeasurableRep μ (f ω))
  have hΨm : Measurable Ψ := by
    classical
    exact Finset.measurable_prod Finset.univ fun ω _ ↦ (continuous_parityConj _).measurable.comp
      ((measurable_clampedMeasurableRep μ (f ω)).comp (measurable_pi_apply ω.1))
  have hΨ_le (y : (Fin k → Bool) → X) : ‖Ψ y‖ ≤ M := by
    rw [show Ψ y = ∏ ω : PuncturedCubeVertex k, AddCommGroup.parityConj
      (AddCommGroup.cubeWeight ω.1) (clampedMeasurableRep μ (f ω) (y ω.1)) from rfl, norm_prod]
    dsimp only [M]; gcongr with ω; rw [AddCommGroup.norm_parityConj]
    exact norm_clampedMeasurableRep_le μ (hf ω) (y ω.1)
  have hΨ_ae : Ψ =ᵐ[ν] puncturedCubicProd k f := by
    have hae_all : ∀ᵐ y ∂ν, ∀ ω : PuncturedCubeVertex k,
        clampedMeasurableRep μ (f ω) (y ω.1) = f ω (y ω.1) :=
      ae_all_iff.mpr fun ω ↦ (MeasurePreserving.quasiMeasurePreserving
        ⟨measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) ω.1,
          map_eval_hostKraCubeMeasure μ T k ω.1⟩).ae (clampedMeasurableRep_ae_eq μ (hf ω))
    filter_upwards [hae_all] with y hy; simp only [Ψ, puncturedCubicProd, hy]
  let raw : X → ℂ := pushforwardRnComplex ν μ π Ψ
  have hΨ_int (g : X → ℂ) : ∫ y, g (π y) * Ψ y ∂ν = cubicDualFunctional μ T k f g :=
    integral_congr_ae (hΨ_ae.mono fun y hy ↦ congrArg (g (π y) * ·) hy)
  have hraw_lp : MemLp raw ⊤ μ := memLp_top_pushforwardRnComplex hπ hM hΨ_le
  have hraw_ae : ∀ᵐ u ∂μ, ‖raw u‖ ≤ M := by
    refine ae_le_of_forall_gt_measure_toReal_mul_le fun c hMc ↦ ?_
    let s : Set X := {u : X | c ≤ ‖raw u‖}
    have hs : MeasurableSet s :=
      measurableSet_le measurable_const (measurable_pushforwardRnComplex ν μ π Ψ).norm
    let g : X → ℂ := s.indicator raw
    have hgi : Integrable g μ := (hraw_lp.indicator hs.nullMeasurableSet).integrable le_top
    have hmul_int : Integrable (fun u ↦ g u * starRingEnd ℂ (raw u)) μ :=
      hgi.mul_of_top_left hraw_lp.star
    have hpt : (fun u ↦ RCLike.re (g u * starRingEnd ℂ (raw u))) =
        s.indicator fun u ↦ ‖raw u‖ ^ 2 := by
      ext u; by_cases hu : u ∈ s
      · simp only [g, hu, indicator_of_mem, RCLike.re_eq_complex_re, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]; norm_cast
      · simp [g, hu]
    have hle1 : c * ∫ u, ‖g u‖ ∂μ ≤ ∫ u, RCLike.re (g u * starRingEnd ℂ (raw u)) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (hgi.norm.const_mul c) (RCLike.reCLM.integrable_comp hmul_int) fun u ↦ ?_
      rw [congrFun hpt u]; by_cases hu : u ∈ s
      · simp only [g, hu, indicator_of_mem]
        nlinarith [show c ≤ ‖raw u‖ from hu, norm_nonneg (raw u)]
      · simp [g, hu]
    have hle2 : ∫ u, RCLike.re (g u * starRingEnd ℂ (raw u)) ∂μ ≤ (∫ u, ‖g u‖ ∂μ) * M := by
      rw [integral_re hmul_int, integral_mul_conj_pushforwardRnComplex hπ hΨm hM hΨ_le hgi, hΨ_int]
      exact (Complex.re_le_norm _).trans (norm_cubicDualFunctional_le μ T k hf hgi)
    have hint_zero : ∫ u, ‖g u‖ ∂μ = 0 :=
      le_antisymm (by nlinarith) (integral_nonneg fun _ ↦ norm_nonneg _)
    have hcs : (μ s).toReal * c ≤ ∫ u, ‖g u‖ ∂μ := by
      rw [show (μ s).toReal * c = ∫ u, s.indicator (fun _ ↦ c) u ∂μ by
        rw [integral_indicator_const c hs, Measure.real_def, smul_eq_mul]]
      exact integral_mono ((integrable_const c).indicator hs) hgi.norm fun u ↦ by
        by_cases hu : u ∈ s
        · simp only [g, hu, indicator_of_mem]; exact hu
        · simp [g, hu]
    nlinarith [ENNReal.toReal_nonneg (a := μ s)]
  rw [← hΨ_int h, ← integral_mul_conj_pushforwardRnComplex hπ hΨm hM hΨ_le hh]
  refine integral_congr_ae ?_
  filter_upwards [hraw_ae] with u hu
  have heq : cubicDualMultiOp μ T k f u = Complex.radialClamp M (raw u) := by
    unfold cubicDualMultiOp; split_ifs; rfl
  rw [heq, Complex.radialClamp_of_norm_le hu]

/-- Almost-everywhere uniqueness of `cubicDualMultiOp`: any $d \in L^\infty(X, \mu)$ satisfying the
defining pairing identity against all $h \in L^\infty(X, \mu)$ agrees $\mu$-a.e.\ with
$\mathcal{D}_k(\mathbf{f})$. -/
theorem ae_eq_cubicDualMultiOp_of_integral_mul_conj (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (k : ℕ) {f : PuncturedCubeVertex k → X → ℂ} (hf : ∀ ω, MemLp (f ω) ⊤ μ)
    {d : X → ℂ} (hd : MemLp d ⊤ μ)
    (hdu : ∀ {h : X → ℂ}, MemLp h ⊤ μ →
      ∫ u, h u * starRingEnd ℂ (d u) ∂μ = cubicDualFunctional μ T k f h) :
    d =ᵐ[μ] cubicDualMultiOp μ T k f := by
  let D := cubicDualMultiOp μ T k f; have hD : MemLp D ⊤ μ := memLp_top_cubicDualMultiOp μ T k f
  let δ : X → ℂ := fun u ↦ d u - D u; have hδ : MemLp δ ⊤ μ := hd.sub hD
  have hi1 : Integrable (fun u ↦ δ u * starRingEnd ℂ (d u)) μ :=
    (hδ.integrable le_top).mul_of_top_left hd.star
  have hi2 : Integrable (fun u ↦ δ u * starRingEnd ℂ (D u)) μ :=
    (hδ.integrable le_top).mul_of_top_left hD.star
  have hpt : (fun u ↦ δ u * starRingEnd ℂ (δ u)) =
      fun u ↦ δ u * starRingEnd ℂ (d u) - δ u * starRingEnd ℂ (D u) := by
    ext u; simp only [δ, map_sub, mul_sub]
  have hsub_int : Integrable (fun u ↦ δ u * starRingEnd ℂ (δ u)) μ := hpt ▸ hi1.sub hi2
  have hzero_c : ∫ u, δ u * starRingEnd ℂ (δ u) ∂μ = 0 := by
    rw [hpt, integral_sub hi1 hi2, hdu hδ,
      integral_mul_conj_cubicDualMultiOp μ T k hf (hδ.integrable le_top), sub_self]
  have hpt_re : (fun u ↦ ‖δ u‖ ^ 2) = fun u ↦ RCLike.re (δ u * starRingEnd ℂ (δ u)) := by
    ext u; simp only [RCLike.re_eq_complex_re, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hzero_re : ∫ u, ‖δ u‖ ^ 2 ∂μ = 0 := by
    rw [hpt_re, integral_re hsub_int, hzero_c, map_zero]
  have hae_sq : (fun u ↦ ‖δ u‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hpt_re ▸ RCLike.reCLM.integrable_comp hsub_int)).mp hzero_re
  filter_upwards [hae_sq] with u hu
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu))

/-- Diagonal seminorm identity
$\int_X f(u) \overline{\mathcal{D}_k(f)(u)} \, d\mu(u) = \|f\|_{U^k(X, \mu, T)}^{2^k}$
for $k \ge 1$ and $f \in L^\infty(X, \mu)$. -/
theorem integral_mul_conj_cubicDualOp (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    {k : ℕ} (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    ∫ u, f u * starRingEnd ℂ (cubicDualOp μ T k f u) ∂μ =
      ((hostKraCubicSeminorm μ T k f ^ (2 ^ k) : ℝ) : ℂ) := by
  rw [cubicDualOp_def, integral_mul_conj_cubicDualMultiOp μ T k (fun _ ↦ hf) (hf.integrable le_top),
    show cubicDualFunctional μ T k (fun _ ↦ f) f = hostKraCubicIntegral μ T k f from
      integral_congr_ae (Eventually.of_forall fun x ↦ puncturedCubicProd_const_mul k f x)]
  apply Complex.ext
  · simp [hostKraCubicSeminorm_pow_two_pow μ T hk hf]
  · rw [hostKraCubicIntegral_im_eq_zero μ T hk hf]; norm_cast

/-- Koopman equivariance $\mathcal{D}_k((f_\omega \circ T)) =_{\mu\text{-a.e.}}
\mathcal{D}_k((f_\omega)) \circ T$ for a measure-preserving bimeasurable bijection
$T : X \simeq^m X$. -/
theorem cubicDualMultiOp_comp_ae_eq {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (k : ℕ) {f : PuncturedCubeVertex k → X → ℂ}
    (hf : ∀ ω, MemLp (f ω) ⊤ μ) :
    cubicDualMultiOp μ T k (fun ω x ↦ f ω (T x)) =ᵐ[μ] fun x ↦ cubicDualMultiOp μ T k f (T x) := by
  have hmp_symm := hT.symm T
  have hfT (ω : PuncturedCubeVertex k) : MemLp (fun x ↦ f ω (T x)) ⊤ μ :=
    (hf ω).comp_measurePreserving hT
  symm
  refine ae_eq_cubicDualMultiOp_of_integral_mul_conj μ T k hfT
    ((memLp_top_cubicDualMultiOp μ T k f).comp_measurePreserving hT) fun {h} hh ↦ ?_
  let h' : X → ℂ := fun u ↦ h (T.symm u)
  have hh' : MemLp h' ⊤ μ := hh.comp_measurePreserving hmp_symm
  have hlhs : ∫ x, h x * starRingEnd ℂ (cubicDualMultiOp μ T k f (T x)) ∂μ =
      ∫ u, h' u * starRingEnd ℂ (cubicDualMultiOp μ T k f u) ∂μ :=
    (integral_congr_ae (Eventually.of_forall fun x ↦ by simp [h'])).trans
      (hT.integral_comp' fun u ↦ h' u * starRingEnd ℂ (cubicDualMultiOp μ T k f u))
  rw [hlhs, integral_mul_conj_cubicDualMultiOp μ T k hf (hh'.integrable le_top)]
  have hmp_diag : MeasurePreserving (cubeDiagEquiv T k)
      (hostKraCubeMeasure μ T k) (hostKraCubeMeasure μ T k) :=
    measurePreserving_cubeDiagMap_hostKraCubeMeasure hT k
  calc cubicDualFunctional μ T k f h'
    _ = ∫ y, h' (cubeDiagEquiv T k y (fun _ ↦ false)) *
          puncturedCubicProd k f (cubeDiagEquiv T k y) ∂hostKraCubeMeasure μ T k :=
        (hmp_diag.integral_comp' fun y ↦
          h' (y (fun _ ↦ false)) * puncturedCubicProd k f y).symm
    _ = cubicDualFunctional μ T k (fun ω x ↦ f ω (T x)) h :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          simp only [cubeDiagEquiv_apply, cubeDiagMap_apply, puncturedCubicProd_def, h',
            T.symm_apply_apply])

/-- Koopman equivariance $\mathcal{D}_k(f \circ T) =_{\mu\text{-a.e.}} \mathcal{D}_k(f) \circ T$
for the diagonal cubic dual operator. -/
theorem cubicDualOp_comp_ae_eq {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (k : ℕ) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    cubicDualOp μ T k (f ∘ T) =ᵐ[μ] (cubicDualOp μ T k f) ∘ T :=
  cubicDualMultiOp_comp_ae_eq hT k (fun _ ↦ hf)
end CubicDualOperators

/-! ### 3. Host–Kra Factor Sub-$\sigma$-Algebras $\mathcal{Z}_s(X)$ -/
section HostKraFactorSubSigmaAlgebra
variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]

/-- Generating family of measurable sets for the $s$-th Host–Kra factor sub-$\sigma$-algebra
$\mathcal{Z}_s(X)$: Borel preimages under $\mathcal{D}_{s+1}(\mathbf{f})$ for
$\mathbf{f} \in L^\infty(\mu)^{V_{s+1}^*}$, together with all $\mu$-null ambient measurable sets. -/
noncomputable def hostKraFactorGeneratorSet (μ : Measure X) (T : X → X) (s : ℕ) : Set (Set X) :=
  {A : Set X | ∃ (f : PuncturedCubeVertex (s + 1) → X → ℂ) (B : Set ℂ),
      (∀ ω, MemLp (f ω) ⊤ μ) ∧ MeasurableSet B ∧ A = cubicDualMultiOp μ T (s + 1) f ⁻¹' B} ∪
    {N : Set X | MeasurableSet[mX] N ∧ μ N = 0}

lemma hostKraFactorGeneratorSet_def (μ : Measure X) (T : X → X) (s : ℕ) :
    hostKraFactorGeneratorSet μ T s =
      {A : Set X | ∃ (f : PuncturedCubeVertex (s + 1) → X → ℂ) (B : Set ℂ),
          (∀ ω, MemLp (f ω) ⊤ μ) ∧ MeasurableSet B ∧ A = cubicDualMultiOp μ T (s + 1) f ⁻¹' B} ∪
        {N : Set X | MeasurableSet[mX] N ∧ μ N = 0} := rfl

@[simp, grind =] theorem mem_hostKraFactorGeneratorSet_iff (μ : Measure X) (T : X → X) (s : ℕ)
    (A : Set X) : A ∈ hostKraFactorGeneratorSet μ T s ↔
      (∃ (f : PuncturedCubeVertex (s + 1) → X → ℂ) (B : Set ℂ),
        (∀ ω, MemLp (f ω) ⊤ μ) ∧ MeasurableSet B ∧ A = cubicDualMultiOp μ T (s + 1) f ⁻¹' B) ∨
        MeasurableSet[mX] A ∧ μ A = 0 := Iff.rfl

/-- The $s$-th $\mu$-completed Host–Kra canonical factor sub-$\sigma$-algebra
$\mathcal{Z}_s(X) \le \mathcal{B}$, generated by Borel preimages of
$\mathcal{D}_{s+1}(\mathbf{f})$ ($\mathbf{f} \in L^\infty(\mu)^{V_{s+1}^*}$) and all $\mu$-null
ambient measurable sets. -/
@[instance_reducible]
noncomputable def hostKraFactorSubSigmaAlgebra (μ : Measure X) (T : X → X) (s : ℕ) :
    MeasurableSpace X := MeasurableSpace.generateFrom (hostKraFactorGeneratorSet μ T s)

lemma hostKraFactorSubSigmaAlgebra_def (μ : Measure X) (T : X → X) (s : ℕ) :
    hostKraFactorSubSigmaAlgebra μ T s =
      MeasurableSpace.generateFrom (hostKraFactorGeneratorSet μ T s) := rfl

/-- Containment $\mathcal{Z}_s(X) \le \mathcal{B}$ in the ambient $\sigma$-algebra. -/
@[simp] theorem hostKraFactorSubSigmaAlgebra_le (μ : Measure X) (T : X → X) (s : ℕ) :
    hostKraFactorSubSigmaAlgebra μ T s ≤ mX := by
  refine MeasurableSpace.generateFrom_le fun A hA ↦ ?_
  rcases hA with ⟨f, B, _, hB, rfl⟩ | ⟨hNm, _⟩
  · exact hB.preimage (measurable_cubicDualMultiOp μ T (s + 1) f)
  · exact hNm

/-- Every $\mu$-null ambient measurable set lies in $\mathcal{Z}_s(X)$. -/
theorem measurableSet_hostKraFactorSubSigmaAlgebra_of_null (μ : Measure X) (T : X → X) (s : ℕ)
    {N : Set X} (hNm : MeasurableSet[mX] N) (hN0 : μ N = 0) :
    MeasurableSet[hostKraFactorSubSigmaAlgebra μ T s] N :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨hNm, hN0⟩)

/-- Every multilinear cubic dual $\mathcal{D}_{s+1}(\mathbf{f})$ ($\mathbf{f} \in L^\infty(\mu)$)
is measurable with respect to $\mathcal{Z}_s(X)$. -/
theorem measurable_cubicDualMultiOp_hostKraFactor (μ : Measure X) (T : X → X) (s : ℕ)
    {f : PuncturedCubeVertex (s + 1) → X → ℂ} (hf : ∀ ω, MemLp (f ω) ⊤ μ) :
    Measurable[hostKraFactorSubSigmaAlgebra μ T s] (cubicDualMultiOp μ T (s + 1) f) :=
  fun B hB ↦ MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨f, B, hf, hB, rfl⟩)

/-- Every diagonal cubic dual $\mathcal{D}_{s+1}(g)$ ($g \in L^\infty(\mu)$) is measurable with
respect to $\mathcal{Z}_s(X)$. -/
theorem measurable_cubicDualOp_hostKraFactor (μ : Measure X) (T : X → X) (s : ℕ)
    {g : X → ℂ} (hg : MemLp g ⊤ μ) :
    Measurable[hostKraFactorSubSigmaAlgebra μ T s] (cubicDualOp μ T (s + 1) g) :=
  measurable_cubicDualMultiOp_hostKraFactor μ T s (fun _ ↦ hg)

/-- Null-set stability of $\mathcal{Z}_s(X)$-measurability: any ambient-measurable function
agreeing $\mu$-a.e.\ with a $\mathcal{Z}_s(X)$-measurable function is
$\mathcal{Z}_s(X)$-measurable. -/
theorem measurable_hostKraFactorSubSigmaAlgebra_of_ae_eq (μ : Measure X) (T : X → X) (s : ℕ)
    {h₁ h₂ : X → ℂ} (hh₁ : Measurable[hostKraFactorSubSigmaAlgebra μ T s] h₁)
    (hh₂ : Measurable[mX] h₂) (hae : h₁ =ᵐ[μ] h₂) :
    Measurable[hostKraFactorSubSigmaAlgebra μ T s] h₂ := by
  let D : Set X := {x : X | h₁ x ≠ h₂ x}
  have hDm : MeasurableSet[mX] D :=
    (measurableSet_eq_fun (hh₁.mono (hostKraFactorSubSigmaAlgebra_le μ T s) le_rfl) hh₂).compl
  have hD0 : μ D = 0 := ae_iff.mp hae
  have hD_hk := measurableSet_hostKraFactorSubSigmaAlgebra_of_null μ T s hDm hD0
  intro B hB
  rw [show h₂ ⁻¹' B = (h₁ ⁻¹' B \ D) ∪ (h₂ ⁻¹' B ∩ D) by
    ext x; by_cases hx : x ∈ D
    · simp [hx]
    · have hxeq : h₁ x = h₂ x := not_not.mp hx; simp [hx, hxeq]]
  exact ((hh₁ hB).diff hD_hk).union (measurableSet_hostKraFactorSubSigmaAlgebra_of_null μ T s
    ((hB.preimage hh₂).inter hDm) (measure_mono_null inter_subset_right hD0))

private lemma integral_comp_cubeSliceFalse_hostKraCubeMeasure (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X → X) (k : ℕ) {F : ((Fin k → Bool) → X) → ℂ}
    (hF : MemLp F ⊤ (hostKraCubeMeasure μ T k)) :
    ∫ x, F (cubeSliceFalse x) ∂hostKraCubeMeasure μ T (k + 1) =
      ∫ y, F y ∂hostKraCubeMeasure μ T k := by
  have := isProbabilityMeasure_hostKraCubeMeasure μ T k
  have h := integral_mul_hostKraCubeMeasure_succ μ T k hF (memLp_top_const (1 : ℂ))
  simp only [mul_one, condExp_const (MeasurableSpace.invariants_le (cubeDiagMap T k)) (1 : ℂ)] at h
  exact h.trans (integral_condExp (MeasurableSpace.invariants_le (cubeDiagMap T k)))

/-- Filtration monotonicity $\mathcal{Z}_{s_1}(X) \le \mathcal{Z}_{s_2}(X)$ for $s_1 \le s_2$. -/
theorem hostKraFactorSubSigmaAlgebra_mono (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) :
    Monotone (hostKraFactorSubSigmaAlgebra μ T) := by
  refine monotone_nat_of_le_succ fun s ↦ MeasurableSpace.generateFrom_le fun A hA ↦ ?_
  rcases hA with ⟨f, B, hf, hB, rfl⟩ | ⟨hNm, hN0⟩
  · let k := s + 1
    have hsnoc0 : Fin.snoc (fun _ : Fin k ↦ false) false = fun _ : Fin (k + 1) ↦ false := by
      ext j; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
    have hinit_ne {ω : PuncturedCubeVertex (k + 1)} (h0 : ω.1 (Fin.last k) = false) :
        Fin.init ω.1 ≠ fun _ ↦ false := fun hi ↦
      ω.2 (by rw [← Fin.snoc_init_self ω.1, hi, h0, hsnoc0])
    let f' : PuncturedCubeVertex (k + 1) → X → ℂ := fun ω ↦
      if h0 : ω.1 (Fin.last k) = false then f ⟨Fin.init ω.1, hinit_ne h0⟩ else fun _ ↦ 1
    have hf' (ω : PuncturedCubeVertex (k + 1)) : MemLp (f' ω) ⊤ μ := by
      dsimp only [f']; split_ifs; exacts [hf _, memLp_top_const (1 : ℂ)]
    have hprod (x : (Fin (k + 1) → Bool) → X) :
        puncturedCubicProd (k + 1) f' x = puncturedCubicProd k f (cubeSliceFalse x) := by
      classical
      rw [puncturedCubicProd_def, puncturedCubicProd_def]
      let emb : PuncturedCubeVertex k ↪ PuncturedCubeVertex (k + 1) :=
        ⟨fun η ↦ ⟨Fin.snoc η.1 false, fun h ↦ η.2 (funext fun j ↦ by
            simpa using congrFun h j.castSucc)⟩,
          fun η₁ η₂ h ↦ Subtype.ext (funext fun j ↦ by
            simpa using congrFun (congrArg Subtype.val h) j.castSucc)⟩
      have hemb (η : PuncturedCubeVertex k) : (emb η).1 = Fin.snoc η.1 false := rfl
      refine (Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb))
        fun ω _ hnot ↦ ?_).symm.trans ?_
      · have h1 : ω.1 (Fin.last k) ≠ false := fun h0 ↦
          hnot (Finset.mem_map.mpr ⟨⟨Fin.init ω.1, hinit_ne h0⟩, Finset.mem_univ _,
            Subtype.ext (by simp [hemb, ← h0])⟩)
        simp [f', h1]
      · rw [Finset.prod_map]; refine Finset.prod_congr rfl fun η _ ↦ ?_
        have h0 : (emb η).1 (Fin.last k) = false := by simp [hemb]
        have hf_eq : f' (emb η) = f η := by
          dsimp only [f']; rw [dite_eq_left_of_eq_true (eq_true h0)]; congr 1; ext j; simp [hemb]
        rw [show AddCommGroup.cubeWeight (emb η).1 = AddCommGroup.cubeWeight η.1 by simp [hemb],
          hf_eq]; rfl
    have hae : cubicDualMultiOp μ T k f =ᵐ[μ] cubicDualMultiOp μ T (k + 1) f' := by
      refine ae_eq_cubicDualMultiOp_of_integral_mul_conj μ T (k + 1) hf'
        (memLp_top_cubicDualMultiOp μ T k f) fun {h} hh ↦ ?_
      rw [integral_mul_conj_cubicDualMultiOp μ T k hf (hh.integrable le_top),
        cubicDualFunctional_def, cubicDualFunctional_def]
      have := isProbabilityMeasure_hostKraCubeMeasure μ T k
      have hmp0 : MeasurePreserving (fun y : (Fin k → Bool) → X ↦ y (fun _ ↦ false))
          (hostKraCubeMeasure μ T k) μ :=
        ⟨measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) (fun _ ↦ false),
          map_eval_hostKraCubeMeasure μ T k (fun _ ↦ false)⟩
      have hF : MemLp (fun y : (Fin k → Bool) → X ↦
          h (y (fun _ ↦ false)) * puncturedCubicProd k f y) ⊤ (hostKraCubeMeasure μ T k) :=
        (hh.comp_measurePreserving hmp0).fun_mul (p := ⊤) (q := ⊤)
          (memLp_top_puncturedCubicProd μ T k hf)
      rw [← integral_comp_cubeSliceFalse_hostKraCubeMeasure μ T k hF]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hprod x, show cubeSliceFalse x (fun _ ↦ false) = x (fun _ ↦ false) from
          congrArg x hsnoc0])
    exact measurable_hostKraFactorSubSigmaAlgebra_of_ae_eq μ T (s + 1)
      (measurable_cubicDualMultiOp_hostKraFactor μ T (s + 1) hf')
      (measurable_cubicDualMultiOp μ T k f) hae.symm hB
  · exact measurableSet_hostKraFactorSubSigmaAlgebra_of_null μ T (s + 1) hNm hN0

private lemma measurableSet_preimage_hostKraFactorSubSigmaAlgebra {μ : Measure X} {T S : X → X}
    (hS : MeasurePreserving S μ μ) (s : ℕ)
    (heq : ∀ {f : PuncturedCubeVertex (s + 1) → X → ℂ}, (∀ ω, MemLp (f ω) ⊤ μ) →
      cubicDualMultiOp μ T (s + 1) (fun ω x ↦ f ω (S x)) =ᵐ[μ]
        cubicDualMultiOp μ T (s + 1) f ∘ S)
    {A : Set X} (hA : MeasurableSet[hostKraFactorSubSigmaAlgebra μ T s] A) :
    MeasurableSet[hostKraFactorSubSigmaAlgebra μ T s] (S ⁻¹' A) := by
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC G hG =>
    rcases hG with ⟨f, B, hf, hB, rfl⟩ | ⟨hNm, hN0⟩
    · exact measurable_hostKraFactorSubSigmaAlgebra_of_ae_eq μ T s
        (measurable_cubicDualMultiOp_hostKraFactor μ T s
          fun ω ↦ (hf ω).comp_measurePreserving hS)
        ((measurable_cubicDualMultiOp μ T (s + 1) f).comp hS.measurable) (heq hf) hB
    · exact measurableSet_hostKraFactorSubSigmaAlgebra_of_null μ T s (hNm.preimage hS.measurable)
        (by rw [hS.measure_preimage hNm.nullMeasurableSet, hN0])
  | empty => exact @MeasurableSet.empty X (hostKraFactorSubSigmaAlgebra μ T s)
  | compl _ _ hti => exact hti.compl
  | iUnion g _ hgi =>
    rw [Set.preimage_iUnion]
    exact @MeasurableSet.iUnion X _ (hostKraFactorSubSigmaAlgebra μ T s) _ _ hgi

/-- On a standard Borel probability space with a measure-preserving bimeasurable bijection
$T : X \simeq^m X$, every Host–Kra sub-$\sigma$-algebra $\mathcal{Z}_s(X)$ is a $T$-factor
sub-$\sigma$-algebra. -/
theorem isFactorSubSigmaAlgebra_hostKraFactorSubSigmaAlgebra {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (s : ℕ) :
    IsFactorSubSigmaAlgebra (hostKraFactorSubSigmaAlgebra μ T s) μ T := by
  have hmp_symm := hT.symm T
  have heq_symm {f : PuncturedCubeVertex (s + 1) → X → ℂ} (hf : ∀ ω, MemLp (f ω) ⊤ μ) :
      cubicDualMultiOp μ T (s + 1) (fun ω x ↦ f ω (T.symm x)) =ᵐ[μ]
        cubicDualMultiOp μ T (s + 1) f ∘ T.symm := by
    let fSymm : PuncturedCubeVertex (s + 1) → X → ℂ := fun ω x ↦ f ω (T.symm x)
    have hfSymm (ω : PuncturedCubeVertex (s + 1)) : MemLp (fSymm ω) ⊤ μ :=
      (hf ω).comp_measurePreserving hmp_symm
    have hf_eq : f = fun ω x ↦ fSymm ω (T x) := by ext ω x; simp [fSymm]
    have hae_fwd : cubicDualMultiOp μ T (s + 1) f =ᵐ[μ]
        fun x ↦ cubicDualMultiOp μ T (s + 1) fSymm (T x) :=
      (EventuallyEq.of_eq (congrArg (cubicDualMultiOp μ T (s + 1)) hf_eq)).trans
        (cubicDualMultiOp_comp_ae_eq hT (s + 1) hfSymm)
    filter_upwards [hmp_symm.quasiMeasurePreserving.ae_eq_comp hae_fwd.symm] with x hx
    exact (congrArg (cubicDualMultiOp μ T (s + 1) fSymm) (T.apply_symm_apply x)).symm.trans hx
  refine ⟨hostKraFactorSubSigmaAlgebra_le μ T s,
    fun A hA ↦ ⟨T ⁻¹' A, measurableSet_preimage_hostKraFactorSubSigmaAlgebra hT s
      (fun hf ↦ cubicDualMultiOp_comp_ae_eq hT (s + 1) hf) hA, EventuallyEqSet.rfl⟩,
    fun A hA ↦ ⟨T.symm ⁻¹' A,
      measurableSet_preimage_hostKraFactorSubSigmaAlgebra hmp_symm s heq_symm hA,
      Eventually.of_forall fun x ↦ by simp⟩⟩

/-- Vanishing of the $U^k$ cubic seminorm under conditional-expectation orthogonality to
$\mathcal{Z}_{k-1}(X)$: if $k \ge 1$, $f \in L^\infty(\mu)$, and
$\mathbb{E}_\mu[f \mid \mathcal{Z}_{k-1}(X)] = 0$ $\mu$-a.e., then $\|f\|_{U^k} = 0$. -/
theorem hostKraCubicSeminorm_eq_zero_of_condExp_eq_zero {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {k : ℕ} (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ)
    (hce : μ[f | hostKraFactorSubSigmaAlgebra μ T (k - 1)] =ᵐ[μ] 0) :
    hostKraCubicSeminorm μ T k f = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.add_sub_cancel] at hce
  let g : X → ℂ := fun x ↦ starRingEnd ℂ (cubicDualOp μ T (s + 1) f x)
  have hg_m : Measurable[hostKraFactorSubSigmaAlgebra μ T s] g :=
    continuous_star.measurable.comp (measurable_cubicDualOp_hostKraFactor μ T s hf)
  have hzero_c : ((hostKraCubicSeminorm μ T (s + 1) f ^ (2 ^ (s + 1)) : ℝ) : ℂ) = 0 := by
    rw [← integral_mul_conj_cubicDualOp μ T hk hf,
      integral_mul_condExp_of_aestronglyMeasurable (hostKraFactorSubSigmaAlgebra_le μ T s)
        (hf.integrable le_top) hg_m.stronglyMeasurable.aestronglyMeasurable
        (memLp_top_cubicDualOp μ T (s + 1) f).star]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hce] with x hx; rw [hx, Pi.zero_apply, zero_mul]
  exact eq_zero_of_pow_eq_zero (Complex.ofReal_eq_zero.mp hzero_c)

/-- Conditional-expectation $L^2(\mu)$ lower bound from positive $U^{s+1}$-seminorm: if
$\|f\|_{L^\infty(\mu)} \le 1$ and $0 \le \delta \le \|f\|_{U^{s+1}}$, then
$\delta^{2^{s+1}} \le \|\mathbb{E}_\mu[f \mid \mathcal{Z}_s(X)]\|_{L^2(\mu)}$. -/
theorem pow_le_eLpNorm_two_condExp_hostKraFactorSubSigmaAlgebra {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} {s : ℕ} {f : X → ℂ} (hf : MemLp f ⊤ μ)
    (hf_le : eLpNorm f ⊤ μ ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ hostKraCubicSeminorm μ T (s + 1) f) :
    ENNReal.ofReal (δ ^ (2 ^ (s + 1))) ≤
      eLpNorm (μ[f | hostKraFactorSubSigmaAlgebra μ T s]) 2 μ := by
  let g : X → ℂ := fun x ↦ starRingEnd ℂ (cubicDualOp μ T (s + 1) f x)
  have hg_m : Measurable[hostKraFactorSubSigmaAlgebra μ T s] g :=
    continuous_star.measurable.comp (measurable_cubicDualOp_hostKraFactor μ T s hf)
  have hg_le1 (x : X) : ‖g x‖ ≤ 1 := by
    have htr : (eLpNorm f ⊤ μ).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hf_le)
    calc ‖g x‖ = ‖cubicDualOp μ T (s + 1) f x‖ := RCLike.norm_conj _
      _ ≤ ∏ _ω : PuncturedCubeVertex (s + 1), (eLpNorm f ⊤ μ).toReal :=
          norm_cubicDualOp_le μ T (s + 1) f x
      _ ≤ ∏ _ω : PuncturedCubeVertex (s + 1), (1 : ℝ) := by gcongr
      _ = 1 := Finset.prod_const_one
  have hg_top : MemLp g ⊤ μ := (memLp_top_cubicDualOp μ T (s + 1) f).star
  have hpow : δ ^ (2 ^ (s + 1)) ≤ ∫ x, ‖μ[f | hostKraFactorSubSigmaAlgebra μ T s] x‖ ∂μ := by
    calc δ ^ (2 ^ (s + 1))
      _ ≤ hostKraCubicSeminorm μ T (s + 1) f ^ (2 ^ (s + 1)) := pow_le_pow_left₀ hδ0 hδ _
      _ = ‖((hostKraCubicSeminorm μ T (s + 1) f ^ (2 ^ (s + 1)) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hδ0.trans hδ) _)]
      _ = ‖∫ x, f x * g x ∂μ‖ := by
          rw [← integral_mul_conj_cubicDualOp μ T (Nat.le_add_left 1 s) hf]
      _ = ‖∫ x, μ[f | hostKraFactorSubSigmaAlgebra μ T s] x * g x ∂μ‖ := by
          rw [integral_mul_condExp_of_aestronglyMeasurable (hostKraFactorSubSigmaAlgebra_le μ T s)
            (hf.integrable le_top) hg_m.stronglyMeasurable.aestronglyMeasurable hg_top]
      _ ≤ ∫ x, ‖μ[f | hostKraFactorSubSigmaAlgebra μ T s] x * g x‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖μ[f | hostKraFactorSubSigmaAlgebra μ T s] x‖ ∂μ :=
          integral_mono (integrable_condExp.mul_of_top_left hg_top).norm
            integrable_condExp.norm fun x ↦ by
              rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg_le1 x)
  calc ENNReal.ofReal (δ ^ (2 ^ (s + 1)))
    _ ≤ ENNReal.ofReal (∫ x, ‖μ[f | hostKraFactorSubSigmaAlgebra μ T s] x‖ ∂μ) :=
        ENNReal.ofReal_le_ofReal hpow
    _ = eLpNorm (μ[f | hostKraFactorSubSigmaAlgebra μ T s]) 1 μ := by
        rw [ofReal_integral_norm_eq_lintegral_eNorm integrable_condExp,
          eLpNorm_one_eq_lintegral_eNorm integrable_condExp.aestronglyMeasurable]
    _ ≤ eLpNorm (μ[f | hostKraFactorSubSigmaAlgebra μ T s]) 2 μ :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
end HostKraFactorSubSigmaAlgebra

/-! ### 4. Invariant Sets, Weak-Mixing Collapse, and the Koopman Eigenfunction Bridge -/
section InvariantWeakMixingAndKoopman

/-- If every $m$-measurable set has probability $0$ or $1$, then the centered conditional
expectation $\mathbb{E}_\mu[f - \int f \, d\mu \mid m]$ vanishes $\mu$-almost everywhere. -/
theorem condExp_sub_integral_eq_zero_of_trivial_subalgebra {X : Type*} {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X] (hm : m ≤ m₀) {μ : Measure X} [IsProbabilityMeasure μ]
    (hZ : ∀ A, MeasurableSet[m] A → μ A = 0 ∨ μ A = 1) {f : X → ℂ} (hf : Integrable f μ) :
    μ[fun x ↦ f x - ∫ y, f y ∂μ | m] =ᵐ[μ] 0 := by
  have : SigmaFinite (μ.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  have hsub_int : Integrable (fun x ↦ f x - ∫ y, f y ∂μ) μ := hf.sub (integrable_const _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hsub_int
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero).symm
  simp only [integral_zero]
  rcases hZ s hs with hs0 | hs1
  · simp [Measure.restrict_eq_zero.mpr hs0]
  · have hsc : μ sᶜ = 0 := (prob_compl_eq_zero_iff (hm s hs)).mpr hs1
    have hadd := integral_add_compl (hm s hs) hsub_int
    rw [Measure.restrict_eq_zero.mpr hsc, integral_zero_measure, add_zero,
      integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self] at hadd
    exact hadd.symm

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]

/-- Every strictly $T$-invariant measurable set ($T^{-1}(A) = A$) belongs to the Host–Kra factor
sub-$\sigma$-algebra $\mathcal{Z}_s(X)$ for every $s \in \mathbb{N}$. -/
theorem measurableSet_hostKraFactorSubSigmaAlgebra_of_preimage_eq {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (s : ℕ) {A : Set X} (hA : MeasurableSet[mX] A)
    (hinv : T ⁻¹' A = A) : MeasurableSet[hostKraFactorSubSigmaAlgebra μ T s] A := by
  suffices h0 : MeasurableSet[hostKraFactorSubSigmaAlgebra μ T 0] A from
    hostKraFactorSubSigmaAlgebra_mono μ T (Nat.zero_le s) A h0
  let f₀ : X → ℂ := A.indicator 1
  have hf₀ : MemLp f₀ ⊤ μ := memLp_top_of_bound
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [f₀, hx])
  have hf₀_ae : f₀ =ᵐ[μ] cubicDualMultiOp μ T 1 (fun _ ↦ f₀) := by
    refine ae_eq_cubicDualMultiOp_of_integral_mul_conj μ T 1 (fun _ ↦ hf₀) hf₀ fun {h} hh ↦ ?_
    rw [cubicDualFunctional_def]
    let F₀ : ((Fin 0 → Bool) → X) → ℂ := fun y ↦ h (y (fun _ ↦ false))
    let F₁ : ((Fin 0 → Bool) → X) → ℂ := fun y ↦ f₀ (y (fun _ ↦ false))
    have hmp0 : MeasurePreserving (fun y : (Fin 0 → Bool) → X ↦ y (fun _ ↦ false))
        (hostKraCubeMeasure μ T 0) μ :=
      ⟨measurable_pi_apply (X := fun _ : Fin 0 → Bool ↦ X) (fun _ ↦ false),
        map_eval_hostKraCubeMeasure μ T 0 (fun _ ↦ false)⟩
    have hF₀ : MemLp F₀ ⊤ (hostKraCubeMeasure μ T 0) := hh.comp_measurePreserving hmp0
    have hF₁ : MemLp F₁ ⊤ (hostKraCubeMeasure μ T 0) := hf₀.comp_measurePreserving hmp0
    have hprod_eq (x : (Fin 1 → Bool) → X) :
        h (x (fun _ ↦ false)) * puncturedCubicProd 1 (fun _ ↦ f₀) x =
          F₀ (cubeSliceFalse x) * F₁ (cubeSliceTrue x) := by
      have hpv : (Finset.univ : Finset (PuncturedCubeVertex 1)) = {⟨fun _ ↦ true, by decide⟩} := by
        decide
      rw [puncturedCubicProd_def, hpv, Finset.prod_singleton, AddCommGroup.cubeWeight_const_true,
        AddCommGroup.parityConj_one]
      have hc : starRingEnd ℂ (f₀ (x (fun _ ↦ true))) = f₀ (x (fun _ ↦ true)) := by
        by_cases hx : x (fun _ ↦ true) ∈ A <;> simp [f₀, hx]
      rw [hc]
      have hx0 : cubeSliceFalse x (fun _ ↦ false) = x (fun _ ↦ false) :=
        congrArg x (by ext i; fin_cases i; rfl)
      have hx1 : cubeSliceTrue x (fun _ ↦ false) = x (fun _ ↦ true) :=
        congrArg x (by ext i; fin_cases i; rfl)
      simp only [F₀, F₁, hx0, hx1]
    simp_rw [hprod_eq]; rw [integral_mul_hostKraCubeMeasure_succ μ T 0 hF₀ hF₁]
    have hF₁_m : Measurable[MeasurableSpace.invariants (cubeDiagMap T 0)] F₁ := fun B hB ↦ by
      refine ⟨hB.preimage ((measurable_const.indicator hA).comp (measurable_pi_apply _)), ?_⟩
      ext y; simp only [Set.mem_preimage, F₁, cubeDiagMap_apply, f₀]
      have hmem : T (y (fun _ ↦ false)) ∈ A ↔ y (fun _ ↦ false) ∈ A := by
        rw [← Set.mem_preimage, hinv]
      by_cases hy : y (fun _ ↦ false) ∈ A <;> simp [hy, hmem.mpr, mt hmem.mp]
    have := isProbabilityMeasure_hostKraCubeMeasure μ T 0
    have hce₁ : (hostKraCubeMeasure μ T 0)[F₁ | MeasurableSpace.invariants (cubeDiagMap T 0)] =
        F₁ := condExp_of_stronglyMeasurable (MeasurableSpace.invariants_le _)
          hF₁_m.stronglyMeasurable (hF₁.integrable le_top)
    rw [hce₁, ← integral_mul_condExp_of_aestronglyMeasurable (MeasurableSpace.invariants_le _)
      (hF₀.integrable le_top) hF₁_m.stronglyMeasurable.aestronglyMeasurable hF₁]
    have hconj (u : X) : starRingEnd ℂ (f₀ u) = f₀ u := by by_cases hu : u ∈ A <;> simp [f₀, hu]
    simp_rw [hconj]
    have hint_map : Integrable (fun u : X ↦ h u * f₀ u)
        (Measure.map (fun y : (Fin 0 → Bool) → X ↦ y (fun _ ↦ false))
          (hostKraCubeMeasure μ T 0)) :=
      hmp0.map_eq.symm ▸ (hh.integrable le_top).mul_of_top_left hf₀
    rw [← integral_map (f := fun u ↦ h u * f₀ u) hmp0.measurable.aemeasurable
      hint_map.aestronglyMeasurable, hmp0.map_eq]
  have hf₀_m : Measurable[hostKraFactorSubSigmaAlgebra μ T 0] f₀ :=
    measurable_hostKraFactorSubSigmaAlgebra_of_ae_eq μ T 0
      (measurable_cubicDualMultiOp_hostKraFactor μ T 0 (fun _ ↦ hf₀))
      (measurable_const.indicator hA) hf₀_ae.symm
  rw [show A = f₀ ⁻¹' ({1} : Set ℂ) by ext x; by_cases hx : x ∈ A <;> simp [f₀, hx]]
  exact hf₀_m (MeasurableSet.singleton (1 : ℂ))

/-- If any Host–Kra factor $\mathcal{Z}_s(X)$ is $\{0, 1\}$-valued under $\mu$, then $(X, \mu, T)$
is ergodic. -/
theorem ergodic_of_trivial_hostKraFactorSubSigmaAlgebra {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) (s : ℕ)
    (hZ : ∀ A, MeasurableSet[hostKraFactorSubSigmaAlgebra μ T s] A → μ A = 0 ∨ μ A = 1) :
    Ergodic T μ :=
  Ergodic.of_preimage_eq hT fun A hA hinv ↦ by
    rw [eventuallyEmptyOrUniv_iff]
    rcases hZ A (measurableSet_hostKraFactorSubSigmaAlgebra_of_preimage_eq s hA hinv) with h0 | h1
    · exact Or.inr (by simpa [ae_iff] using h0)
    · exact Or.inl (ae_iff.mpr ((prob_compl_eq_zero_iff hA).mpr h1))

/-- **Weak-mixing collapse of cubic dual operators:** on a weakly mixing standard Borel probability
system $(X, \mu, T)$, every multilinear cubic dual operator $\mathcal{D}_k(\mathbf{f})$ is
$\mu$-almost everywhere equal to a constant. -/
theorem cubicDualMultiOp_ae_eq_const_of_isWeaklyMixing {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hWM : IsWeaklyMixing T μ) (k : ℕ) {f : PuncturedCubeVertex k → X → ℂ}
    (hf : ∀ ω, MemLp (f ω) ⊤ μ) :
    cubicDualMultiOp μ T k f =ᵐ[μ] fun _ ↦ starRingEnd ℂ (∏ ω : PuncturedCubeVertex k,
      ∫ u, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω.1) (f ω u) ∂μ) := by
  let c₀ : ℂ := ∏ ω : PuncturedCubeVertex k,
    ∫ u, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω.1) (f ω u) ∂μ
  let c : ℂ := starRingEnd ℂ c₀
  symm
  refine ae_eq_cubicDualMultiOp_of_integral_mul_conj μ T k hf (memLp_top_const c) fun {h} _ ↦ ?_
  rw [cubicDualFunctional_def, hostKraCubeMeasure_eq_pi_of_isWeaklyMixing hWM k]
  let g : (Fin k → Bool) → X → ℂ := fun v ↦
    if hv : v = fun _ ↦ false then h
    else fun u ↦ AddCommGroup.parityConj (AddCommGroup.cubeWeight v) (f ⟨v, hv⟩ u)
  let emb : PuncturedCubeVertex k ↪ (Fin k → Bool) := ⟨Subtype.val, Subtype.val_injective⟩
  have herase : Finset.univ.erase (fun _ : Fin k ↦ false) = Finset.univ.map emb := by
    classical
    ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hv ↦ ⟨⟨v, hv⟩, trivial, rfl⟩, fun ⟨ω, _, hω⟩ ↦ hω ▸ ω.2⟩
  have hpt (x : (Fin k → Bool) → X) :
      h (x (fun _ ↦ false)) * puncturedCubicProd k f x = ∏ v : Fin k → Bool, g v (x v) := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin k ↦ false))]
    have hg0 : g (fun _ ↦ false) (x (fun _ ↦ false)) = h (x (fun _ ↦ false)) := by simp [g]
    have hrest : (∏ v ∈ Finset.univ.erase (fun _ : Fin k ↦ false), g v (x v)) =
        puncturedCubicProd k f x := by
      rw [puncturedCubicProd_def, herase, Finset.prod_map]
      exact Finset.prod_congr rfl fun ω _ ↦ by simp [g, emb, ω.2]
    rw [hg0, hrest]
  simp_rw [hpt]; rw [MeasureTheory.integral_fintype_prod_eq_prod]; classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin k ↦ false))]
  have hg0 : (∫ u, g (fun _ ↦ false) u ∂μ) = ∫ u, h u ∂μ := by simp [g]
  have hrest : (∏ v ∈ Finset.univ.erase (fun _ : Fin k ↦ false), ∫ u, g v u ∂μ) = c₀ := by
    rw [herase, Finset.prod_map]; exact Finset.prod_congr rfl fun ω _ ↦ by simp [g, emb, ω.2]
  have hsc : starRingEnd ℂ c = c₀ := star_star c₀
  rw [hg0, hrest, ← hsc, ← integral_mul_const]

/-- **Weak-mixing collapse of all Host–Kra factors:** on a weakly mixing standard Borel probability
system $(X, \mu, T)$, for every $s \in \mathbb{N}$ every $A \in \mathcal{Z}_s(X)$ has measure $0$
or $1$. -/
theorem measure_eq_zero_or_one_hostKraFactor_of_isWeaklyMixing {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hWM : IsWeaklyMixing T μ) (s : ℕ) {A : Set X}
    (hA : MeasurableSet[hostKraFactorSubSigmaAlgebra μ T s] A) : μ A = 0 ∨ μ A = 1 := by
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC G hG =>
    rcases hG with ⟨f, B, hf, hB, rfl⟩ | ⟨_, hN0⟩
    · let c : ℂ := starRingEnd ℂ (∏ ω : PuncturedCubeVertex (s + 1),
        ∫ u, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω.1) (f ω u) ∂μ)
      have hD0 : μ {x : X | cubicDualMultiOp μ T (s + 1) f x ≠ c} = 0 :=
        ae_iff.mp (cubicDualMultiOp_ae_eq_const_of_isWeaklyMixing hWM (s + 1) hf)
      by_cases hc : c ∈ B
      · right
        have hsub : (cubicDualMultiOp μ T (s + 1) f ⁻¹' B)ᶜ ⊆
            {x : X | cubicDualMultiOp μ T (s + 1) f x ≠ c} := fun x hx hxc ↦
          hx (Set.mem_preimage.mpr (by rw [hxc]; exact hc))
        exact (prob_compl_eq_zero_iff
          (hB.preimage (measurable_cubicDualMultiOp μ T (s + 1) f))).mp (measure_mono_null hsub hD0)
      · left
        have hsub : cubicDualMultiOp μ T (s + 1) f ⁻¹' B ⊆
            {x : X | cubicDualMultiOp μ T (s + 1) f x ≠ c} := fun x hx hxc ↦
          hc (by rw [← hxc]; exact Set.mem_preimage.mp hx)
        exact measure_mono_null hsub hD0
    · exact Or.inl hN0
  | empty => exact Or.inl measure_empty
  | compl S hSm ih =>
    have hS₀ : MeasurableSet S := hostKraFactorSubSigmaAlgebra_le μ T s S hSm
    rcases ih with h0 | h1
    · right; rw [measure_compl hS₀ (measure_ne_top μ S), h0, tsub_zero, measure_univ]
    · exact Or.inl ((prob_compl_eq_zero_iff hS₀).mpr h1)
  | iUnion g _ ih =>
    by_cases hex : ∃ n, μ (g n) = 1
    · obtain ⟨n, hn⟩ := hex
      exact Or.inr (le_antisymm prob_le_one (hn ▸ measure_mono (Set.subset_iUnion g n)))
    · push Not at hex
      exact Or.inl (measure_iUnion_null fun n ↦ (ih n).resolve_right (hex n))

private lemma exists_invariants_measurable_ae_eq_of_comp_ae_eq {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y → Y} (hS : MeasurePreserving S ν ν)
    {F : Y → ℂ} (hFm : AEStronglyMeasurable F ν) (hinv : F ∘ S =ᵐ[ν] F) :
    ∃ G : Y → ℂ, Measurable[MeasurableSpace.invariants S] G ∧ G =ᵐ[ν] F := by
  let F₀ : Y → ℂ := hFm.aemeasurable.mk F
  have hF₀m : Measurable F₀ := hFm.aemeasurable.measurable_mk
  have hF₀ae : F =ᵐ[ν] F₀ := hFm.aemeasurable.ae_eq_mk
  have hF₀inv : F₀ ∘ S =ᵐ[ν] F₀ :=
    (hS.quasiMeasurePreserving.ae_eq_comp hF₀ae.symm).trans (hinv.trans hF₀ae)
  have hiter (n : ℕ) : F₀ ∘ S^[n] =ᵐ[ν] F₀ := by
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      rw [show F₀ ∘ S^[n + 1] = (F₀ ∘ S^[n]) ∘ S by
        ext y; exact congrArg F₀ (iterate_succ_apply S n y)]
      exact (hS.quasiMeasurePreserving.ae_eq_comp ih).trans hF₀inv
  let E : Set Y := {y : Y | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → F₀ (S^[n] y) = F₀ (S^[N] y)}
  have hEm : MeasurableSet E := by
    rw [show E = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {y : Y | F₀ (S^[n] y) = F₀ (S^[N] y)} by
      ext y; simp [E]]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_eq_fun (hF₀m.comp (hS.measurable.iterate n))
        (hF₀m.comp (hS.measurable.iterate N))
  have hEinv : S ⁻¹' E = E := by
    ext y; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]
    refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, fun n hn ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ ?_⟩⟩
    · rw [show n = (n - 1) + 1 by omega, iterate_succ_apply S (n - 1) y, iterate_succ_apply S N y]
      exact hN (n - 1) (by omega)
    · rw [← iterate_succ_apply S n y, ← iterate_succ_apply S N y]
      exact (hN (n + 1) (by omega)).trans (hN (N + 1) (by omega)).symm
  classical
  let G : Y → ℂ := fun y ↦ if hy : y ∈ E then F₀ (S^[Nat.find hy] y) else 0
  have hGinv (y : Y) : G (S y) = G y := by
    by_cases hy : y ∈ E
    · have hSy : S y ∈ E := by rwa [← Set.mem_preimage, hEinv]
      simp only [G, hy, hSy, ↓reduceDIte]
      set N₁ := Nat.find hy; set N₂ := Nat.find hSy; set M := max N₁ (N₂ + 1)
      have h1 : F₀ (S^[M] y) = F₀ (S^[N₁] y) := Nat.find_spec hy M (le_max_left _ _)
      have h2 : F₀ (S^[M - 1] (S y)) = F₀ (S^[N₂] (S y)) := Nat.find_spec hSy (M - 1) (by omega)
      have hstep : S^[M - 1] (S y) = S^[M] y := by
        rw [← iterate_succ_apply S (M - 1) y, show (M - 1).succ = M by omega]
      rw [← h2, hstep, h1]
    · have hSy : S y ∉ E := by rwa [← Set.mem_preimage, hEinv]
      simp [G, hy, hSy]
  have hGm : Measurable G := by
    refine measurable_of_tendsto_metrizable (f := fun n y ↦ E.indicator (fun z ↦ F₀ (S^[n] z)) y)
      (fun n ↦ (hF₀m.comp (hS.measurable.iterate n)).indicator hEm) (tendsto_pi_nhds.mpr fun y ↦ ?_)
    by_cases hy : y ∈ E
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Nat.find hy, fun n hn ↦ ?_⟩)
      simp only [E.indicator_of_mem hy, G, hy, ↓reduceDIte]; exact (Nat.find_spec hy n hn).symm
    · simp only [E.indicator_of_notMem hy, G, hy, ↓reduceDIte, tendsto_const_nhds]
  refine ⟨G, fun B hB ↦ ⟨hB.preimage hGm, by ext y; simp only [Set.mem_preimage, hGinv]⟩, ?_⟩
  filter_upwards [ae_all_iff.mpr hiter, hF₀ae] with y hy hFy
  have hyE : y ∈ E := ⟨0, fun n _ ↦ hy n⟩
  simp only [G, hyE, ↓reduceDIte]; exact (hy (Nat.find hyE)).trans hFy.symm

/-- Every Koopman eigenfunction of an ergodic standard Borel probability system agrees
$\mu$-almost everywhere with a bounded $\mathcal{Z}_1(X)$-measurable function. -/
theorem exists_measurable_hostKraFactor_one_ae_eq_of_isKoopmanEigenfunction {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ) {c : ℂ} {φ : X → ℂ}
    (hφ : IsKoopmanEigenfunction T μ c φ) :
    ∃ g : X → ℂ, Measurable[hostKraFactorSubSigmaAlgebra μ T 1] g ∧ MemLp g ⊤ μ ∧ φ =ᵐ[μ] g := by
  have hc1 : ‖c‖ = 1 := hT.toMeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction hφ
  obtain ⟨r, hr_pos, hr_ae⟩ := Ergodic.ae_norm_eq_const_of_isFiniteMeasure hT hφ
  have hφ_top := Ergodic.memLp_top_of_isKoopmanEigenfunction hT hφ
  have hr2_ne : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr_pos.ne')
  have hdual : (fun x ↦ ((r ^ 2 : ℝ) : ℂ) * φ x) =ᵐ[μ] cubicDualOp μ T 2 φ := by
    refine ae_eq_cubicDualMultiOp_of_integral_mul_conj μ T 2 (fun _ ↦ hφ_top)
      (hφ_top.const_mul _) fun {h} hh ↦ ?_
    rw [cubicDualFunctional_def]
    let η₀ : Fin 1 → Bool := fun _ ↦ false; let η₁ : Fin 1 → Bool := fun _ ↦ true
    let ν₁ := hostKraCubeMeasure μ T 1; have := isProbabilityMeasure_hostKraCubeMeasure μ T 1
    let F₀ : ((Fin 1 → Bool) → X) → ℂ := fun y ↦ h (y η₀) * starRingEnd ℂ (φ (y η₁))
    let F₁ : ((Fin 1 → Bool) → X) → ℂ := fun y ↦ starRingEnd ℂ (φ (y η₀)) * φ (y η₁)
    have hmp (η : Fin 1 → Bool) : MeasurePreserving (fun y : (Fin 1 → Bool) → X ↦ y η) ν₁ μ :=
      ⟨measurable_pi_apply (X := fun _ : Fin 1 → Bool ↦ X) η, map_eval_hostKraCubeMeasure μ T 1 η⟩
    have hF₀ : MemLp F₀ ⊤ ν₁ :=
      (hh.comp_measurePreserving (hmp η₀)).fun_mul (p := ⊤) (q := ⊤)
        (hφ_top.comp_measurePreserving (hmp η₁)).star
    have hF₁ : MemLp F₁ ⊤ ν₁ :=
      (hφ_top.comp_measurePreserving (hmp η₀)).star.fun_mul (p := ⊤) (q := ⊤)
        (hφ_top.comp_measurePreserving (hmp η₁))
    have hprod_eq (x : (Fin 2 → Bool) → X) :
        h (x (fun _ ↦ false)) * puncturedCubicProd 2 (fun _ ↦ φ) x =
          F₀ (cubeSliceFalse x) * F₁ (cubeSliceTrue x) := by
      let v10 : PuncturedCubeVertex 2 := ⟨Fin.snoc η₁ false, by decide⟩
      let v01 : PuncturedCubeVertex 2 := ⟨Fin.snoc η₀ true, by decide⟩
      let v11 : PuncturedCubeVertex 2 := ⟨Fin.snoc η₁ true, by decide⟩
      have hpv : (Finset.univ : Finset (PuncturedCubeVertex 2)) = {v10, v01, v11} := by decide
      rw [puncturedCubicProd_def, hpv, Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      have hw10 : AddCommGroup.cubeWeight v10.1 = 1 := by decide
      have hw01 : AddCommGroup.cubeWeight v01.1 = 1 := by decide
      have hw11 : AddCommGroup.cubeWeight v11.1 = 2 := by decide
      have hx00 : cubeSliceFalse x η₀ = x (fun _ ↦ false) :=
        congrArg x (by ext i; fin_cases i <;> rfl)
      simp only [hw10, hw01, hw11, AddCommGroup.parityConj_one,
        AddCommGroup.parityConj_of_even even_two, F₀, F₁, hx00, cubeSliceFalse_apply,
        cubeSliceTrue_apply, v10, v01, v11]
      ring
    simp_rw [hprod_eq]; rw [integral_mul_hostKraCubeMeasure_succ μ T 1 hF₀ hF₁]
    have hF₁_inv : F₁ ∘ cubeDiagMap T 1 =ᵐ[ν₁] F₁ := by
      filter_upwards [(hmp η₀).quasiMeasurePreserving.ae_eq_comp hφ.comp_ae_eq,
        (hmp η₁).quasiMeasurePreserving.ae_eq_comp hφ.comp_ae_eq] with y hy₀ hy₁
      dsimp only [Function.comp_apply, F₁, cubeDiagMap_apply] at hy₀ hy₁ ⊢
      rw [hy₀, hy₁, map_mul]
      have hcc : starRingEnd ℂ c * c = 1 := by
        rw [Complex.conj_mul', hc1, Complex.ofReal_one, one_pow]
      calc starRingEnd ℂ c * starRingEnd ℂ (φ (y η₀)) * (c * φ (y η₁))
        _ = (starRingEnd ℂ c * c) * (starRingEnd ℂ (φ (y η₀)) * φ (y η₁)) := by ring
        _ = starRingEnd ℂ (φ (y η₀)) * φ (y η₁) := by rw [hcc, one_mul]
    obtain ⟨G₁, hG₁m, hG₁ae⟩ := exists_invariants_measurable_ae_eq_of_comp_ae_eq
      (measurePreserving_cubeDiagMap_hostKraCubeMeasure hT.toMeasurePreserving 1)
      hF₁.aestronglyMeasurable hF₁_inv
    have hG₁_top : MemLp G₁ ⊤ ν₁ := hF₁.ae_eq hG₁ae.symm
    have hce₁ : ν₁[F₁ | MeasurableSpace.invariants (cubeDiagMap T 1)] =ᵐ[ν₁] G₁ :=
      (condExp_congr_ae hG₁ae.symm).trans (EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (MeasurableSpace.invariants_le _) hG₁m.stronglyMeasurable
          (hG₁_top.integrable le_top)))
    rw [integral_congr_ae (hce₁.mono fun y hy ↦ congrArg (_ * ·) hy),
      ← integral_mul_condExp_of_aestronglyMeasurable (MeasurableSpace.invariants_le _)
        (hF₀.integrable le_top) hG₁m.stronglyMeasurable.aestronglyMeasurable hG₁_top,
      integral_congr_ae (hG₁ae.mono fun y hy ↦ congrArg (F₀ y * ·) hy)]
    have hprod_ae : (fun y ↦ F₀ y * F₁ y) =ᵐ[ν₁]
        fun y ↦ h (y η₀) * starRingEnd ℂ (((r ^ 2 : ℝ) : ℂ) * φ (y η₀)) := by
      filter_upwards [(hmp η₁).quasiMeasurePreserving.ae hr_ae] with y hy₁
      dsimp only [F₀, F₁, Function.const_apply] at hy₁ ⊢
      have hsq : starRingEnd ℂ (φ (y η₁)) * φ (y η₁) = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', hy₁, Complex.ofReal_pow]
      rw [map_mul, Complex.conj_ofReal]
      calc h (y η₀) * starRingEnd ℂ (φ (y η₁)) * (starRingEnd ℂ (φ (y η₀)) * φ (y η₁))
        _ = h (y η₀) * (((r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (φ (y η₀))) := by rw [← hsq]; ring
    rw [integral_congr_ae hprod_ae]
    have hint_map : Integrable (fun u : X ↦ h u * starRingEnd ℂ (((r ^ 2 : ℝ) : ℂ) * φ u))
        (Measure.map (fun y : (Fin 1 → Bool) → X ↦ y η₀) ν₁) :=
      (hmp η₀).map_eq.symm ▸ (hh.integrable le_top).mul_of_top_left (hφ_top.const_mul _).star
    rw [← integral_map (hmp η₀).measurable.aemeasurable hint_map.aestronglyMeasurable,
      (hmp η₀).map_eq]
  refine ⟨fun x ↦ (((r ^ 2 : ℝ) : ℂ)⁻¹) * cubicDualOp μ T 2 φ x,
    measurable_const.mul (measurable_cubicDualOp_hostKraFactor μ T 1 hφ_top),
    (memLp_top_cubicDualOp μ T 2 φ).const_mul _, ?_⟩
  filter_upwards [hdual] with x hx; rw [← hx, inv_mul_cancel_left₀ hr2_ne]

/-- **Koopman eigenfunction orthogonality bridge:** on an ergodic standard Borel probability system
$(X, \mu, T)$, any integrable $f : X \to \mathbb{C}$ satisfying
$\mathbb{E}_\mu[f \mid \mathcal{Z}_1(X)] = 0$ $\mu$-a.e.\ is orthogonal to every Koopman
eigenfunction $\varphi$ of $(X, \mu, T)$. -/
theorem integral_mul_conj_eq_zero_of_condExp_hostKraFactor_one_eq_zero {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ) {c : ℂ} {φ : X → ℂ}
    (hφ : IsKoopmanEigenfunction T μ c φ) {f : X → ℂ} (hf : Integrable f μ)
    (hce : μ[f | hostKraFactorSubSigmaAlgebra μ T 1] =ᵐ[μ] 0) :
    ∫ x, f x * starRingEnd ℂ (φ x) ∂μ = 0 := by
  obtain ⟨g, hgm, hg_top, hφg⟩ :=
    exists_measurable_hostKraFactor_one_ae_eq_of_isKoopmanEigenfunction hT hφ
  have hcongr : (fun x ↦ f x * starRingEnd ℂ (φ x)) =ᵐ[μ] fun x ↦ f x * starRingEnd ℂ (g x) :=
    hφg.mono fun x hx ↦ by dsimp only; rw [hx]
  have hgm' : Measurable[hostKraFactorSubSigmaAlgebra μ T 1] (fun x ↦ starRingEnd ℂ (g x)) :=
    continuous_star.measurable.comp hgm
  rw [integral_congr_ae hcongr,
    integral_mul_condExp_of_aestronglyMeasurable (hostKraFactorSubSigmaAlgebra_le μ T 1) hf
      hgm'.stronglyMeasurable.aestronglyMeasurable hg_top.star]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hce] with x hx; rw [hx, Pi.zero_apply, zero_mul]
end InvariantWeakMixingAndKoopman

end MeasureTheory
