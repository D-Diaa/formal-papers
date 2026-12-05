module
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceNeumann
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.SobolevBridge
import all PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceNeumann
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
/-! # Bent Half-Space 3D Neumann Resolvent in $L^q(\mathbb{R}^3_+)$
Perturbation theory for the half-space Neumann resolvent with small-slope $C^{1,1}$ bent
coefficients $I + B(\nabla'\psi)$:
- `IsBentHalfSpaceNeumann`: weak variational formulation on $\mathbb{R}^3_+$;
- `integral_halfSpace_tangential_ibp` and `hasComplexWeakDeriv_lipschitz_mul_on`;
- `exists_bentHalfSpace_neumann_apriori`, `exists_bentHalfSpace_neumann_resolvent`, and
  `exists_bentHalfSpace_neumann_compat`. -/
public section
noncomputable section
namespace TauCeti.PDE
open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace
/-! ### Section 1: Bent Coefficients, Weak Formulation, and Tangential IBP -/
section BentSetup
private abbrev μHs : Measure Euclid3 := volume.restrict halfSpace3

private abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private abbrev e3 (k : Fin 3) : Euclid3 := EuclideanSpace.single k 1

private abbrev e2 (α : Fin 2) : Euc2 := EuclideanSpace.single α 1

private abbrev halfSpaceOpens : Opens Euclid3 := ⟨halfSpace3, isOpen_halfSpace3⟩

/-- Tangential slope component $\partial_\alpha \psi(u')$ pulled back to $\mathbb{R}^3$. -/
@[expose] def bentSlope (ψ : Euc2 → ℝ) (α : Fin 2) (u : Euclid3) : ℝ :=
  fderiv ℝ ψ (tangentialCoord u) (EuclideanSpace.single α 1)

/-- Symmetric perturbation matrix $B(\nabla'\psi)$ arising from flattening a graph $y_3 = \psi(y')$
in the weak Neumann Dirichlet form $\int (I + B)\nabla v \cdot \nabla \varphi$. -/
@[expose] def bentCoeff (ψ : Euc2 → ℝ) (j k : Fin 3) (u : Euclid3) : ℝ :=
  match j, k with
  | 0, 2 => -bentSlope ψ 0 u
  | 2, 0 => -bentSlope ψ 0 u
  | 1, 2 => -bentSlope ψ 1 u
  | 2, 1 => -bentSlope ψ 1 u
  | 2, 2 => (bentSlope ψ 0 u) ^ 2 + (bentSlope ψ 1 u) ^ 2
  | _, _ => 0

/-- Weak variational formulation of the bent half-space Neumann resolvent problem on
$\mathbb{R}^3_+$ with metric perturbation $I + B(\nabla'\psi)$ and Neumann data $(G, DG)$.
Because test functions $\varphi \in C_c^\infty(\mathbb{R}^3)$ need not vanish at $\{x_3 = 0\}$,
integrability on $\mathbb{R}^3_+$ is supplied alongside this predicate via `MemLp` hypotheses. -/
@[expose] def IsBentHalfSpaceNeumann (ψ : Euc2 → ℝ) (lam : ℝ) (F G : Euclid3 → ℂ)
    (DG : Euclid3 → Vec3C) (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) : Prop :=
  HasWeakGradScalarOn halfSpace3 v Dv ∧ HasWeakGradScalarOn halfSpace3 G DG ∧
  ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
    ∫ x in halfSpace3,
      ((lam : ℂ) * v x * (φ x : ℂ) + ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ) +
        ∑ j : Fin 3, ∑ k : Fin 3,
          (bentCoeff ψ j k x : ℂ) * Dv x k * (partialDerivReal j φ x : ℂ)) =
    ∫ x in halfSpace3,
      (F x * (φ x : ℂ) + DG x 2 * (φ x : ℂ) + G x * (partialDerivReal 2 φ x : ℂ))

@[simp] lemma bentSlope_zero (α : Fin 2) (u : Euclid3) : bentSlope 0 α u = 0 := by
  simp [bentSlope]

@[simp] lemma bentCoeff_zero (j k : Fin 3) (u : Euclid3) : bentCoeff 0 j k u = 0 := by
  fin_cases j <;> fin_cases k <;> simp [bentCoeff]

@[simp] lemma isBentHalfSpaceNeumann_zero (ψ : Euc2 → ℝ) (lam : ℝ) :
    IsBentHalfSpaceNeumann ψ lam 0 0 0 0 0 :=
  ⟨fun _ ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩,
    fun _ ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩,
    fun _ _ ↦ by simp⟩

private lemma ofReal_q_gt_one {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQ q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private lemma fact_pQ_ge_one {q : ℝ} (hq : 1 < q) : Fact (1 ≤ pQ q) :=
  ⟨(ofReal_q_gt_one hq).le⟩

private lemma memLp_coord {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) : MemLp (fun x ↦ f x i) p μ :=
  hf.norm.mono' ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using PiLp.norm_apply_le (f x) i)

private lemma lpNorm_coord_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ := by
  rw [lpNorm, lpNorm]; exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    (eLpNorm_mono (memLp_coord hf i).aestronglyMeasurable fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma euclid_norm_le_sum {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i : ι ↦ ‖v i‖) (fun _ _ ↦ norm_nonneg _)

private lemma memLp_toLp_c {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {g : ι → Euclid3 → ℂ} (hg : ∀ i, MemLp (g i) p μ) :
    MemLp (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) p μ := by
  classical
  let b (i : ι) : EuclideanSpace ℂ ι := PiLp.single (p := 2) (β := fun _ : ι ↦ ℂ) i (1 : ℂ)
  refine (memLp_finsetSum Finset.univ fun i _ ↦ (hg i).norm).mono'
    ((Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (hg i).aestronglyMeasurable.smul_const (b i)).congr (Eventually.of_forall fun x ↦ by
        ext j; simp [b, Pi.single_apply]))
    (Eventually.of_forall fun x ↦ euclid_norm_le_sum (WithLp.toLp 2 fun i ↦ g i x))

private lemma lpNorm_add_le' {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ : Measure Euclid3} {f g : Euclid3 → E} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (fun x ↦ f x + g x) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) hp)

private lemma lpNorm_sub_le' {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ : Measure Euclid3} {f g : Euclid3 → E} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (fun x ↦ f x - g x) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, lpNorm, eLpNorm_neg] using lpNorm_add_le' hp hf hg.neg

private lemma lpNorm_mono_ae' {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p : ℝ≥0∞} {μ : Measure Euclid3} {f : Euclid3 → E} {g : Euclid3 → F}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ) (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f p μ ≤ lpNorm g p μ :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf hle)

private lemma lpNorm_mul_le_const {p : ℝ≥0∞} {μ : Measure Euclid3} {C : ℝ} (hC : 0 ≤ C)
    {a : Euclid3 → ℝ} {u : Euclid3 → ℂ} (ha_m : AEStronglyMeasurable a μ)
    (ha_bd : ∀ᵐ x ∂μ, |a x| ≤ C) (hu : MemLp u p μ) :
    MemLp (fun x ↦ (a x : ℂ) * u x) p μ ∧
      lpNorm (fun x ↦ (a x : ℂ) * u x) p μ ≤ C * lpNorm u p μ := by
  have hm : AEStronglyMeasurable (fun x ↦ (a x : ℂ) * u x) μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable ha_m).mul hu.aestronglyMeasurable
  have hle : ∀ᵐ x ∂μ, ‖(a x : ℂ) * u x‖ ≤ ‖(C • u) x‖ := ha_bd.mono fun x hx ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hmem : MemLp (fun x ↦ (a x : ℂ) * u x) p μ := (hu.const_smul C).mono hm hle
  refine ⟨hmem, (lpNorm_mono_ae' hm (hu.const_smul C) hle).trans_eq ?_⟩
  rw [lpNorm, lpNorm, eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
    Real.norm_of_nonneg hC, ENNReal.toReal_ofReal hC]

private lemma memLp_cc_ofReal_hs (q : ℝ) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    MemLp (fun x : Euclid3 ↦ (φ x : ℂ)) (pQ q) μHs :=
  ((Complex.continuous_ofReal.comp hφ.2.1.continuous).memLp_of_hasCompactSupport
    (hφ.1.comp_left Complex.ofReal_zero)).restrict halfSpace3

private lemma integrable_mul_cc_hs {q : ℝ} (hq : 1 < q) {u : Euclid3 → ℂ}
    (hu : MemLp u (pQ q) μHs) {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    Integrable (fun x : Euclid3 ↦ u x * (φ x : ℂ)) μHs ∧
      ‖∫ x in halfSpace3, u x * (φ x : ℂ)‖ ≤
        lpNorm u (pQ q) μHs * lpNorm (fun x : Euclid3 ↦ (φ x : ℂ)) (pQ (q / (q - 1))) μHs := by
  have hi := norm_integral_mul_le_lpNorm_mul hq
    ((memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hu)
    ((memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr
      (memLp_cc_ofReal_hs (q / (q - 1)) hφ))
  have heq : (fun x ↦ halfSpace3.indicator u x *
      halfSpace3.indicator (fun y : Euclid3 ↦ (φ y : ℂ)) x) =
      halfSpace3.indicator fun x ↦ u x * (φ x : ℂ) := by
    ext x; by_cases hx : x ∈ halfSpace3 <;> simp [Set.indicator, hx]
  rw [heq, integrable_indicator_iff measurableSet_halfSpace3] at hi
  refine ⟨hi.1, ?_⟩
  rw [integral_indicator measurableSet_halfSpace3, lpNorm, lpNorm,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3.nullMeasurableSet] at hi
  exact hi.2

/-- **Tangential integration by parts on $\mathbb{R}^3_+$**: for $k \in \{0, 1\}$ (tangential to
$\{x_3 = 0\}$) and any smooth compactly supported $\varphi \in C_c^\infty(\mathbb{R}^3)$ (not
required to vanish at $x_3 = 0$), $\int_{\mathbb{R}^3_+} h\,\partial_k \varphi =
-\int_{\mathbb{R}^3_+} (\partial_k h)\,\varphi$. -/
theorem integral_halfSpace_tangential_ibp {q : ℝ} (hq : 1 < q) {k : Fin 3} (hk : k ≠ 2)
    {h dh : Euclid3 → ℂ} (hh : MemLp h (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hdh : MemLp dh (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hwd : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k) h dh)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    ∫ x in halfSpace3, h x * (partialDerivReal k φ x : ℂ) =
      -∫ x in halfSpace3, dh x * (φ x : ℂ) := by
  let χ (n : ℕ) (x : Euclid3) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * x 2 - 1)
  have hχ_cd (n : ℕ) : ContDiff ℝ ∞ (χ n) := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff)).sub
      contDiff_const)
  have hχ_bd (n : ℕ) (x : Euclid3) : 0 ≤ χ n x ∧ χ n x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_d (n : ℕ) (x : Euclid3) : partialDerivReal k (χ n) x = 0 := by
    have hconst : (fun t : ℝ ↦ χ n (x + t • e3 k)) = fun _ ↦ χ n x := by
      ext t
      have h2 : (x + t • e3 k) 2 = x 2 := by
        have hne : (2 : Fin 3) ≠ k := hk.symm
        simp [e3, hne]
      simp only [χ, h2]
    have hfd := ((hχ_cd n).differentiable (by simp)).differentiableAt (x := x)
    rw [partialDerivReal_apply, ← hfd.lineDeriv_eq_fderiv]
    change deriv (fun t : ℝ ↦ χ n (x + t • e3 k)) 0 = 0
    rw [hconst, deriv_const]
  have hψ_supp (n : ℕ) : IsSmoothCompactSupportedOn halfSpace3 (fun x ↦ χ n x * φ x) := by
    refine ⟨hφ.1.mul_left, (hχ_cd n).mul hφ.2.1, ?_⟩
    have hsub : Function.support (fun x ↦ χ n x * φ x) ⊆
        {x : Euclid3 | 1 / ((n : ℝ) + 1) ≤ x 2} := by
      intro x hx
      have hχ0 : χ n x ≠ 0 := fun h0 ↦ hx (by simp [h0])
      have hpos : 0 < ((n : ℝ) + 1) * x 2 - 1 := by
        by_contra hle; exact hχ0 (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
      rw [Set.mem_ofPred_eq, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith
    have hcl : IsClosed {x : Euclid3 | 1 / ((n : ℝ) + 1) ≤ x 2} :=
      isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
    exact (closure_minimal hsub hcl).trans fun x hx ↦
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hx
  have hprod_d (n : ℕ) (x : Euclid3) :
      partialDerivReal k (fun y ↦ χ n y * φ y) x = χ n x * partialDerivReal k φ x := by
    have h1 := ((hχ_cd n).differentiable (by simp)).differentiableAt (x := x)
    have h2 := (hφ.2.1.differentiable (by simp)).differentiableAt (x := x)
    have hf := fderiv_fun_mul h1 h2
    have he := congrArg (fun L : Euclid3 →L[ℝ] ℝ ↦ L (e3 k)) hf
    simp only [partialDerivReal_apply, add_apply, smul_apply, smul_eq_mul] at he ⊢
    have h0 : fderiv ℝ (χ n) x (e3 k) = 0 := hχ_d n x
    rw [h0, mul_zero, add_zero] at he; exact he
  have hstep (n : ℕ) :
      ∫ x in halfSpace3, h x * ((χ n x * partialDerivReal k φ x : ℝ) : ℂ) =
      -∫ x in halfSpace3, dh x * ((χ n x * φ x : ℝ) : ℂ) := by
    have hI := hwd.setIntegral_mul_eq (hψ_supp n)
    simp only [multiIndexAbs_unitMultiIndex, pow_one, multiIndexPartialDeriv_unitMultiIndex,
      hprod_d n] at hI
    linear_combination hI
  have hlim (g : Euclid3 → ℂ) (hg : MemLp g (pQ q) μHs)
      (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      Tendsto (fun n : ℕ ↦ ∫ x in halfSpace3, g x * ((χ n x * ψ x : ℝ) : ℂ)) atTop
        (𝓝 (∫ x in halfSpace3, g x * (ψ x : ℂ))) := by
    have hint := (integrable_mul_cc_hs hq hg hψ).1
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x * (ψ x : ℂ)‖)
      (fun n ↦ (integrable_mul_cc_hs hq hg ⟨hψ.1.mul_left, (hχ_cd n).mul hψ.2.1,
        subset_univ _⟩).1.aestronglyMeasurable) hint.norm
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Complex.ofReal_mul, ← mul_assoc, mul_comm (g x), mul_assoc, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hχ_bd n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd n x).2
    · filter_upwards [ae_restrict_mem measurableSet_halfSpace3] with x hx
      have hχ1 : ∀ᶠ n : ℕ in atTop, χ n x = 1 := by
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / x 2)
        filter_upwards [eventually_ge_atTop N] with n hn
        apply Real.smoothTransition.one_of_one_le
        have hnx : 2 < ((n : ℝ) + 1) * x 2 := by
          have h1 : 2 / x 2 < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          rwa [div_lt_iff₀ hx] at h1
        linarith
      exact tendsto_const_nhds.congr' (hχ1.mono fun n hn ↦ by simp [hn])
  exact tendsto_nhds_unique (hlim h hh (partialDerivReal k φ) (hφ.partialDerivReal k))
    (((hlim dh hdh φ hφ).neg).congr fun n ↦ (hstep n).symm)

/-- Weak derivative Leibniz rule for a globally Lipschitz real factor multiplying a complex
weakly differentiable function on any open set $U \subseteq \mathbb{R}^3$. -/
theorem hasComplexWeakDeriv_lipschitz_mul_on {U : Set Euclid3} (hU : IsOpen U)
    {a : Euclid3 → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a) {u du : Euclid3 → ℂ} {k : Fin 3}
    (h : HasComplexMultiIndexWeakDeriv U (unitMultiIndex k) u du) :
    HasComplexMultiIndexWeakDeriv U (unitMultiIndex k)
      (fun x ↦ (a x : ℂ) * u x)
      (fun x ↦ (a x : ℂ) * du x +
        ((lineDeriv ℝ a x (EuclideanSpace.single k 1) : ℝ) : ℂ) * u x) := by
  let Ω : Opens Euclid3 := ⟨U, hU⟩
  have hreal {f df : Euclid3 → ℝ} (hf : HasMultiIndexWeakDeriv U (unitMultiIndex k) f df) :
      HasMultiIndexWeakDeriv U (unitMultiIndex k)
        (fun x ↦ a x * f x) (fun x ↦ a x * df x + lineDeriv ℝ a x (e3 k) * f x) := by
    have hset {g : Euclid3 → ℝ} {χ : Euclid3 → ℝ} (hs : tsupport χ ⊆ U) :
        (∫ x, χ x * g x) = ∫ x in U, g x * χ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (f := χ) fun hm ↦ hx (hs hm)]]
      congr 1; ext x; ring
    have hwl : TauCeti.HasWeakLineDerivOn volume Ω f df (e3 k) := by
      rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
      refine ⟨inferInstance, hf.1, hf.2.1, fun φ ↦ ?_⟩
      have hφ : IsSmoothCompactSupportedOn U (φ : Euclid3 → ℝ) :=
        ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
      have hI := hf.2.2 φ hφ
      simp only [multiIndexAbs_unitMultiIndex, pow_one, multiIndexPartialDeriv_unitMultiIndex] at hI
      have hld (x : Euclid3) :
          lineDeriv ℝ (φ : Euclid3 → ℝ) x (e3 k) = partialDerivReal k (φ : Euclid3 → ℝ) x := by
        have hd := (φ.contDiff.differentiable (by simp)).differentiableAt (x := x)
        rw [hd.lineDeriv_eq_fderiv, partialDerivReal_apply]
      have hsupp_ld : tsupport (fun x ↦ lineDeriv ℝ (φ : Euclid3 → ℝ) x (e3 k)) ⊆ U := by
        simp_rw [hld]; exact (hφ.partialDerivReal k).2.2
      simp only [smul_eq_mul]
      rw [hset φ.tsupport_subset, hset hsupp_ld]
      simp_rw [hld]; linarith
    have hmul := hwl.lipschitzWith_smul ha
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction] at hmul
    refine ⟨hmul.2.1, hmul.2.2.1, fun ψ hψ ↦ ?_⟩
    simp only [multiIndexAbs_unitMultiIndex, pow_one, multiIndexPartialDeriv_unitMultiIndex]
    let φ : 𝓓(Ω, ℝ) := ⟨ψ, hψ.2.1, hψ.1, hψ.2.2⟩
    have hI := hmul.2.2.2 φ
    have hld (x : Euclid3) : lineDeriv ℝ (φ : Euclid3 → ℝ) x (e3 k) = partialDerivReal k ψ x :=
      ((hψ.2.1.differentiable (by simp)).differentiableAt (x := x)).lineDeriv_eq_fderiv
    simp only [smul_eq_mul] at hI
    have hI1 : ∫ x, (φ : Euclid3 → ℝ) x * (a x * df x + lineDeriv ℝ a x (e3 k) * f x) =
        ∫ x in U, (a x * df x + lineDeriv ℝ a x (e3 k) * f x) * ψ x := hset hψ.2.2
    have hI2 : ∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (e3 k) * (a x * f x) =
        ∫ x in U, (a x * f x) * partialDerivReal k ψ x := by
      simp_rw [hld]; exact hset (hψ.partialDerivReal k).2.2
    rw [hI1, hI2] at hI; linarith
  refine ⟨?_, ?_⟩
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re] using hreal h.1
  · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im] using hreal h.2

private lemma abs_lineDeriv_le_of_lipschitzWith {a : Euclid3 → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (x : Euclid3) (k : Fin 3) : |lineDeriv ℝ a x (e3 k)| ≤ (K : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ a (x + t • e3 k)
  change |deriv g 0| ≤ (K : ℝ)
  by_cases hd : DifferentiableAt ℝ g 0
  · have hg : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun t s ↦ by
      calc dist (g t) (g s) ≤ K * dist (x + t • e3 k) (x + s • e3 k) := ha.dist_le_mul _ _
        _ = K * dist t s := by
            rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
              PiLp.norm_single, norm_one, mul_one, ← Real.dist_eq]
    have hlim := (hd.hasDerivAt.tendsto_slope_zero_right).norm
    have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t⁻¹ • (g (0 + t) - g 0)‖ ≤ (K : ℝ) :=
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, zero_add,
          Real.norm_eq_abs, ← Real.dist_eq, inv_mul_le_iff₀ ht, mul_comm]
        simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using hg.dist_le_mul t 0
    simpa only [Real.norm_eq_abs] using le_of_tendsto hlim hbd
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact K.coe_nonneg
end BentSetup
/-! ### Section 2: Bent Perturbation Operators $(F_{\mathrm{pert}}, G_{\mathrm{pert}})$ -/
section BentPerturbation
private lemma bentSlope_bounds {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖) (α : Fin 2) :
    (∀ u : Euclid3, |bentSlope ψ α u| ≤ ε) ∧
      LipschitzWith M.toNNReal (bentSlope ψ α) := by
  refine ⟨fun u ↦ ?_, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  · calc |bentSlope ψ α u| = ‖fderiv ℝ ψ (tangentialCoord u) (e2 α)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ ψ (tangentialCoord u)‖ * ‖e2 α‖ := le_opNorm _ _
      _ ≤ ε * 1 := mul_le_mul (hDψ_bd _) (by simp [e2]) (norm_nonneg _) hε.le
      _ = ε := mul_one _
  · rw [Real.coe_toNNReal M hM.le, Real.dist_eq, bentSlope, bentSlope,
      ← sub_apply, ← Real.norm_eq_abs]
    calc ‖(fderiv ℝ ψ (tangentialCoord a) - fderiv ℝ ψ (tangentialCoord b)) (e2 α)‖
        ≤ ‖fderiv ℝ ψ (tangentialCoord a) - fderiv ℝ ψ (tangentialCoord b)‖ * ‖e2 α‖ :=
          le_opNorm _ _
      _ ≤ (M * ‖tangentialCoord a - tangentialCoord b‖) * 1 :=
          mul_le_mul (hDψ_lip _ _) (by simp [e2]) (norm_nonneg _)
            (mul_nonneg hM.le (norm_nonneg _))
      _ ≤ M * dist a b := by
          rw [mul_one, dist_eq_norm,
            show tangentialCoord a - tangentialCoord b = tangentialCoord (a - b) by
              ext j; fin_cases j <;> simp [tangentialCoord_apply]]
          exact mul_le_mul_of_nonneg_left (norm_tangentialCoord_le (a - b)) hM.le

private def bentSq (ψ : Euc2 → ℝ) (u : Euclid3) : ℝ :=
  (bentSlope ψ 0 u) ^ 2 + (bentSlope ψ 1 u) ^ 2

private lemma bentSq_bounds {ε M : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖) :
    (∀ u : Euclid3, |bentSq ψ u| ≤ 2 * ε) ∧ LipschitzWith (4 * M).toNNReal (bentSq ψ) := by
  obtain ⟨h0b, h0l⟩ := bentSlope_bounds hε hM hDψ_bd hDψ_lip 0
  obtain ⟨h1b, h1l⟩ := bentSlope_bounds hε hM hDψ_bd hDψ_lip 1
  refine ⟨fun u ↦ ?_, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  · rw [abs_of_nonneg (by unfold bentSq; positivity)]
    have h0 := sq_le_sq' (by linarith [(abs_le.mp (h0b u)).1]) (abs_le.mp (h0b u)).2
    have h1 := sq_le_sq' (by linarith [(abs_le.mp (h1b u)).1]) (abs_le.mp (h1b u)).2
    unfold bentSq; nlinarith [h0, h1, hε, hε1]
  · rw [Real.coe_toNNReal (4 * M) (by positivity), Real.dist_eq]
    have hd (α : Fin 2) (hb : ∀ u, |bentSlope ψ α u| ≤ ε)
        (hl : LipschitzWith M.toNNReal (bentSlope ψ α)) :
        |(bentSlope ψ α a) ^ 2 - (bentSlope ψ α b) ^ 2| ≤ 2 * M * dist a b := by
      rw [sq_sub_sq, abs_mul]
      have hsum : |bentSlope ψ α a + bentSlope ψ α b| ≤ 2 := by
        calc |bentSlope ψ α a + bentSlope ψ α b| ≤ |bentSlope ψ α a| + |bentSlope ψ α b| :=
              abs_add_le _ _
          _ ≤ ε + ε := add_le_add (hb a) (hb b)
          _ ≤ 2 := by linarith
      have hdiff : |bentSlope ψ α a - bentSlope ψ α b| ≤ M * dist a b := by
        simpa only [Real.dist_eq, Real.coe_toNNReal M hM.le] using hl.dist_le_mul a b
      calc |bentSlope ψ α a + bentSlope ψ α b| * |bentSlope ψ α a - bentSlope ψ α b|
          ≤ 2 * (M * dist a b) := mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
        _ = 2 * M * dist a b := by ring
    have heq : bentSq ψ a - bentSq ψ b =
        ((bentSlope ψ 0 a) ^ 2 - (bentSlope ψ 0 b) ^ 2) +
          ((bentSlope ψ 1 a) ^ 2 - (bentSlope ψ 1 b) ^ 2) := by unfold bentSq; ring
    rw [heq]; linarith [abs_add_le ((bentSlope ψ 0 a) ^ 2 - (bentSlope ψ 0 b) ^ 2)
      ((bentSlope ψ 1 a) ^ 2 - (bentSlope ψ 1 b) ^ 2), hd 0 h0b h0l, hd 1 h1b h1l]

private lemma bentCoeff_bound {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖) (j k : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ Continuous (bentCoeff ψ j k) ∧ ∀ x, |bentCoeff ψ j k x| ≤ B := by
  obtain ⟨h0b, h0l⟩ := bentSlope_bounds hε hM hDψ_bd hDψ_lip 0
  obtain ⟨h1b, h1l⟩ := bentSlope_bounds hε hM hDψ_bd hDψ_lip 1
  have h0c := h0l.continuous; have h1c := h1l.continuous
  fin_cases j <;> fin_cases k
  · exact ⟨0, le_rfl, continuous_const, fun _ ↦ by simp [bentCoeff]⟩
  · exact ⟨0, le_rfl, continuous_const, fun _ ↦ by simp [bentCoeff]⟩
  · exact ⟨ε, hε.le, h0c.neg, fun x ↦ by simpa [bentCoeff] using h0b x⟩
  · exact ⟨0, le_rfl, continuous_const, fun _ ↦ by simp [bentCoeff]⟩
  · exact ⟨0, le_rfl, continuous_const, fun _ ↦ by simp [bentCoeff]⟩
  · exact ⟨ε, hε.le, h1c.neg, fun x ↦ by simpa [bentCoeff] using h1b x⟩
  · exact ⟨ε, hε.le, h0c.neg, fun x ↦ by simpa [bentCoeff] using h0b x⟩
  · exact ⟨ε, hε.le, h1c.neg, fun x ↦ by simpa [bentCoeff] using h1b x⟩
  · exact ⟨2 * ε ^ 2, by positivity, (h0c.pow 2).add (h1c.pow 2), fun x ↦ by
      change |(bentSlope ψ 0 x) ^ 2 + (bentSlope ψ 1 x) ^ 2| ≤ 2 * ε ^ 2
      rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      have s0 := sq_le_sq' (by linarith [(abs_le.mp (h0b x)).1]) (abs_le.mp (h0b x)).2
      have s1 := sq_le_sq' (by linarith [(abs_le.mp (h1b x)).1]) (abs_le.mp (h1b x)).2
      linarith⟩

private def bentG (ψ : Euc2 → ℝ) (Dv : Euclid3 → Vec3C) (x : Euclid3) : ℂ :=
  (bentSlope ψ 0 x : ℂ) * Dv x 0 + (bentSlope ψ 1 x : ℂ) * Dv x 1 - (bentSq ψ x : ℂ) * Dv x 2

private def bentDG (ψ : Euc2 → ℝ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C)
    (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun l : Fin 3 ↦
    ((bentSlope ψ 0 x : ℂ) * D2v x (0, l) +
        ((lineDeriv ℝ (bentSlope ψ 0) x (e3 l) : ℝ) : ℂ) * Dv x 0) +
      ((bentSlope ψ 1 x : ℂ) * D2v x (1, l) +
        ((lineDeriv ℝ (bentSlope ψ 1) x (e3 l) : ℝ) : ℂ) * Dv x 1) -
      ((bentSq ψ x : ℂ) * D2v x (2, l) +
        ((lineDeriv ℝ (bentSq ψ) x (e3 l) : ℝ) : ℂ) * Dv x 2)

private def bentF (ψ : Euc2 → ℝ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C)
    (x : Euclid3) : ℂ :=
  -((bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
      ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2) -
    ((bentSlope ψ 1 x : ℂ) * D2v x (2, 1) +
      ((lineDeriv ℝ (bentSlope ψ 1) x (e3 1) : ℝ) : ℂ) * Dv x 2) -
    bentDG ψ Dv D2v x 2

private lemma bentPerturb_props {q ε M : ℝ} (hq : 1 < q) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M)
    {ψ : Euc2 → ℝ} (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hDv : MemLp Dv (pQ q) μHs) (hD2v : MemLp D2v (pQ q) μHs)
    (hwd : HasWeakSpatialGradVec halfSpace3 Dv D2v) :
    HasWeakGradScalarOn halfSpace3 (bentG ψ Dv) (bentDG ψ Dv D2v) ∧
    MemLp (bentG ψ Dv) (pQ q) μHs ∧ MemLp (bentDG ψ Dv D2v) (pQ q) μHs ∧
    MemLp (bentF ψ Dv D2v) (pQ q) μHs ∧
    lpNorm (bentG ψ Dv) (pQ q) μHs ≤ 4 * ε * lpNorm Dv (pQ q) μHs ∧
    lpNorm (bentDG ψ Dv D2v) (pQ q) μHs ≤
      12 * ε * lpNorm D2v (pQ q) μHs + 18 * M * lpNorm Dv (pQ q) μHs ∧
    lpNorm (bentF ψ Dv D2v) (pQ q) μHs ≤
      6 * ε * lpNorm D2v (pQ q) μHs + 8 * M * lpNorm Dv (pQ q) μHs := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (ofReal_q_gt_one hq).le
  obtain ⟨h0b, h0l⟩ := bentSlope_bounds hε hM hDψ_bd hDψ_lip 0
  obtain ⟨h1b, h1l⟩ := bentSlope_bounds hε hM hDψ_bd hDψ_lip 1
  obtain ⟨h2b, h2l⟩ := bentSq_bounds hε hε1 hM hDψ_bd hDψ_lip
  have hwdG : HasWeakGradScalarOn halfSpace3 (bentG ψ Dv) (bentDG ψ Dv D2v) := fun l ↦
    ((hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3 h0l (hwd 0 l)).add
      (hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3 h1l (hwd 1 l))).sub
      (hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3 h2l (hwd 2 l))
  have hterm {a : Euclid3 → ℝ} {A : ℝ} {K : ℝ≥0} (hA : 0 ≤ A) (ha_b : ∀ x, |a x| ≤ A)
      (ha_l : LipschitzWith K a) (j l : Fin 3) :
      MemLp (fun x ↦ (a x : ℂ) * Dv x j) (pQ q) μHs ∧
      lpNorm (fun x ↦ (a x : ℂ) * Dv x j) (pQ q) μHs ≤ A * lpNorm Dv (pQ q) μHs ∧
      MemLp (fun x ↦ (a x : ℂ) * D2v x (j, l) +
        ((lineDeriv ℝ a x (e3 l) : ℝ) : ℂ) * Dv x j) (pQ q) μHs ∧
      lpNorm (fun x ↦ (a x : ℂ) * D2v x (j, l) +
        ((lineDeriv ℝ a x (e3 l) : ℝ) : ℂ) * Dv x j) (pQ q) μHs ≤
        A * lpNorm D2v (pQ q) μHs + (K : ℝ) * lpNorm Dv (pQ q) μHs := by
    have h1 := lpNorm_mul_le_const hA ha_l.continuous.aestronglyMeasurable
      (Eventually.of_forall ha_b) (memLp_coord hDv j)
    have h2 := lpNorm_mul_le_const hA ha_l.continuous.aestronglyMeasurable
      (Eventually.of_forall ha_b) (memLp_coord hD2v (j, l))
    have h3 := lpNorm_mul_le_const K.coe_nonneg
      ((ha_l.lipschitzOnWith (s := halfSpace3)).memLp_lineDeriv isOpen_halfSpace3
        (e3 l)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ abs_lineDeriv_le_of_lipschitzWith ha_l x l) (memLp_coord hDv j)
    refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left (lpNorm_coord_le hDv j) hA),
      h2.1.add h3.1, (lpNorm_add_le' hp1 h2.1 h3.1).trans (add_le_add
        (h2.2.trans (mul_le_mul_of_nonneg_left (lpNorm_coord_le hD2v (j, l)) hA))
        (h3.2.trans (mul_le_mul_of_nonneg_left (lpNorm_coord_le hDv j) K.coe_nonneg)))⟩
  have ht0 (j l : Fin 3) := hterm hε.le h0b h0l j l
  have ht1 (j l : Fin 3) := hterm hε.le h1b h1l j l
  have ht2 (j l : Fin 3) := hterm (by positivity : 0 ≤ 2 * ε) h2b h2l j l
  have hG_m : MemLp (bentG ψ Dv) (pQ q) μHs := ((ht0 0 0).1.add (ht1 1 0).1).sub (ht2 2 0).1
  have hG_b : lpNorm (bentG ψ Dv) (pQ q) μHs ≤ 4 * ε * lpNorm Dv (pQ q) μHs := by
    have h1 := lpNorm_sub_le' hp1 (f := fun x ↦ (bentSlope ψ 0 x : ℂ) * Dv x 0 +
      (bentSlope ψ 1 x : ℂ) * Dv x 1) ((ht0 0 0).1.add (ht1 1 0).1) (ht2 2 0).1
    have h2 := lpNorm_add_le' hp1 (ht0 0 0).1 (ht1 1 0).1
    change lpNorm (bentG ψ Dv) (pQ q) μHs ≤ _ at h1
    linarith [h1, h2, (ht0 0 0).2.1, (ht1 1 0).2.1, (ht2 2 0).2.1]
  have hDG_c (l : Fin 3) : MemLp (fun x ↦ bentDG ψ Dv D2v x l) (pQ q) μHs ∧
      lpNorm (fun x ↦ bentDG ψ Dv D2v x l) (pQ q) μHs ≤
        4 * ε * lpNorm D2v (pQ q) μHs + 6 * M * lpNorm Dv (pQ q) μHs := by
    refine ⟨((ht0 0 l).2.2.1.add (ht1 1 l).2.2.1).sub (ht2 2 l).2.2.1, ?_⟩
    have h1 := lpNorm_sub_le' hp1 (f := fun x ↦
      ((bentSlope ψ 0 x : ℂ) * D2v x (0, l) +
        ((lineDeriv ℝ (bentSlope ψ 0) x (e3 l) : ℝ) : ℂ) * Dv x 0) +
      ((bentSlope ψ 1 x : ℂ) * D2v x (1, l) +
        ((lineDeriv ℝ (bentSlope ψ 1) x (e3 l) : ℝ) : ℂ) * Dv x 1))
      ((ht0 0 l).2.2.1.add (ht1 1 l).2.2.1) (ht2 2 l).2.2.1
    have h2 := lpNorm_add_le' hp1 (ht0 0 l).2.2.1 (ht1 1 l).2.2.1
    change lpNorm (fun x ↦ bentDG ψ Dv D2v x l) (pQ q) μHs ≤ _ at h1
    have b0 := (ht0 0 l).2.2.2; have b1 := (ht1 1 l).2.2.2; have b2 := (ht2 2 l).2.2.2
    rw [Real.coe_toNNReal M hM.le] at b0 b1; rw [Real.coe_toNNReal (4 * M) (by positivity)] at b2
    linarith [h1, h2, b0, b1, b2]
  have hDG_m : MemLp (bentDG ψ Dv D2v) (pQ q) μHs := memLp_toLp_c fun l ↦ (hDG_c l).1
  have hDG_b : lpNorm (bentDG ψ Dv D2v) (pQ q) μHs ≤
      12 * ε * lpNorm D2v (pQ q) μHs + 18 * M * lpNorm Dv (pQ q) μHs := by
    have hle : eLpNorm (bentDG ψ Dv D2v) (pQ q) μHs ≤
        ∑ l : Fin 3, eLpNorm (fun x ↦ bentDG ψ Dv D2v x l) (pQ q) μHs :=
      (eLpNorm_mono (g := ∑ l : Fin 3, fun x ↦ ‖bentDG ψ Dv D2v x l‖)
        hDG_m.aestronglyMeasurable fun x ↦ by
          simp only [Finset.sum_apply,
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          exact euclid_norm_le_sum (bentDG ψ Dv D2v x)).trans
        ((eLpNorm_sum_le (μ := μHs) (s := Finset.univ)
          (f := fun l x ↦ ‖bentDG ψ Dv D2v x l‖) hp1).trans_eq
          (Finset.sum_congr rfl fun l _ ↦ eLpNorm_norm _ (hDG_c l).1.aestronglyMeasurable))
    have hsum : lpNorm (bentDG ψ Dv D2v) (pQ q) μHs ≤
        ∑ l : Fin 3, lpNorm (fun x ↦ bentDG ψ Dv D2v x l) (pQ q) μHs := by
      rw [lpNorm]; simp_rw [lpNorm]
      rw [← ENNReal.toReal_sum fun l _ ↦ (hDG_c l).1.eLpNorm_ne_top]
      exact ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun l _ ↦ (hDG_c l).1.eLpNorm_ne_top) hle
    rw [Fin.sum_univ_three] at hsum; linarith [(hDG_c 0).2, (hDG_c 1).2, (hDG_c 2).2]
  have hF_m : MemLp (bentF ψ Dv D2v) (pQ q) μHs :=
    (((ht0 2 0).2.2.1.neg).sub (ht1 2 1).2.2.1).sub (hDG_c 2).1
  have hF_b : lpNorm (bentF ψ Dv D2v) (pQ q) μHs ≤
      6 * ε * lpNorm D2v (pQ q) μHs + 8 * M * lpNorm Dv (pQ q) μHs := by
    have h1 := lpNorm_sub_le' hp1 (f := fun x ↦
      -((bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
        ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2) -
      ((bentSlope ψ 1 x : ℂ) * D2v x (2, 1) +
        ((lineDeriv ℝ (bentSlope ψ 1) x (e3 1) : ℝ) : ℂ) * Dv x 2))
      (((ht0 2 0).2.2.1.neg).sub (ht1 2 1).2.2.1) (hDG_c 2).1
    have h2 := lpNorm_sub_le' hp1 (f := fun x ↦
      -((bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
        ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2))
      (ht0 2 0).2.2.1.neg (ht1 2 1).2.2.1
    change lpNorm (bentF ψ Dv D2v) (pQ q) μHs ≤ _ at h1
    have hneg : lpNorm (fun x ↦ -((bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
        ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2)) (pQ q) μHs =
        lpNorm (fun x ↦ (bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
        ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2) (pQ q) μHs := by
      rw [lpNorm, lpNorm]; exact congrArg ENNReal.toReal
        (eLpNorm_neg (f := fun x ↦ (bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
          ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2) (pQ q) μHs)
    have b0 := (ht0 2 0).2.2.2; have b1 := (ht1 2 1).2.2.2
    rw [Real.coe_toNNReal M hM.le] at b0 b1; linarith [h1, h2, hneg, b0, b1, (hDG_c 2).2]
  exact ⟨hwdG, hG_m, hDG_m, hF_m, hG_b, hDG_b, hF_b⟩

private lemma isBentHalfSpaceNeumann_iff_flat {q ε M : ℝ} (hq : 1 < q) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 0 < M) {ψ : Euc2 → ℝ} (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {lam : ℝ} {F G v : Euclid3 → ℂ} {DG Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hF : MemLp F (pQ q) μHs) (hG : MemLp G (pQ q) μHs) (hDG : MemLp DG (pQ q) μHs)
    (hv : MemLp v (pQ q) μHs) (hDv : MemLp Dv (pQ q) μHs) (hD2v : MemLp D2v (pQ q) μHs)
    (hwdG : HasWeakGradScalarOn halfSpace3 G DG) (hwdv : HasWeakGradScalarOn halfSpace3 v Dv)
    (hwd2 : HasWeakSpatialGradVec halfSpace3 Dv D2v) :
    IsBentHalfSpaceNeumann ψ lam F G DG v Dv ↔
      IsHalfSpaceNeumannResolvent lam (fun x ↦ F x + bentF ψ Dv D2v x)
        (fun x ↦ G x + bentG ψ Dv x) (fun x ↦ DG x + bentDG ψ Dv D2v x) v Dv := by
  obtain ⟨h0b, h0l⟩ := bentSlope_bounds hε hM hDψ_bd hDψ_lip 0
  obtain ⟨h1b, h1l⟩ := bentSlope_bounds hε hM hDψ_bd hDψ_lip 1
  obtain ⟨hwd_bG, hG_bm, hDG_bm, hF_bm, _, _, _⟩ :=
    bentPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip hDv hD2v hwd2
  have hwd_sum : HasWeakGradScalarOn halfSpace3 (fun x ↦ G x + bentG ψ Dv x)
      (fun x ↦ DG x + bentDG ψ Dv D2v x) := fun k ↦ (hwdG k).add (hwd_bG k)
  have hkey (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
      ∫ x in halfSpace3, (∑ j : Fin 3, ∑ k : Fin 3,
        (bentCoeff ψ j k x : ℂ) * Dv x k * (partialDerivReal j φ x : ℂ)) =
      -∫ x in halfSpace3, (bentF ψ Dv D2v x * (φ x : ℂ) +
        bentDG ψ Dv D2v x 2 * (φ x : ℂ) + bentG ψ Dv x * (partialDerivReal 2 φ x : ℂ)) := by
    have hm0 := (lpNorm_mul_le_const hε.le h0l.continuous.aestronglyMeasurable
      (Eventually.of_forall h0b) (memLp_coord hDv 2)).1
    have hm1 := (lpNorm_mul_le_const hε.le h1l.continuous.aestronglyMeasurable
      (Eventually.of_forall h1b) (memLp_coord hDv 2)).1
    have hdm (α : Fin 2) (l : Fin 3) (hb : ∀ x, |bentSlope ψ α x| ≤ ε)
        (hl : LipschitzWith M.toNNReal (bentSlope ψ α)) :
        MemLp (fun x ↦ (bentSlope ψ α x : ℂ) * D2v x (2, l) +
          ((lineDeriv ℝ (bentSlope ψ α) x (e3 l) : ℝ) : ℂ) * Dv x 2) (pQ q) μHs :=
      (lpNorm_mul_le_const hε.le hl.continuous.aestronglyMeasurable (Eventually.of_forall hb)
        (memLp_coord hD2v (2, l))).1.add (lpNorm_mul_le_const M.toNNReal.coe_nonneg
        ((hl.lipschitzOnWith (s := halfSpace3)).memLp_lineDeriv isOpen_halfSpace3
          (e3 l)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ abs_lineDeriv_le_of_lipschitzWith hl x l)
        (memLp_coord hDv 2)).1
    have hdm0 := hdm 0 0 h0b h0l; have hdm1 := hdm 1 1 h1b h1l
    have hibp0 := integral_halfSpace_tangential_ibp hq (by decide : (0 : Fin 3) ≠ 2) hm0 hdm0
      (hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3 h0l (hwd2 2 0)) hφ
    have hibp1 := integral_halfSpace_tangential_ibp hq (by decide : (1 : Fin 3) ≠ 2) hm1 hdm1
      (hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3 h1l (hwd2 2 1)) hφ
    have hi0 := (integrable_mul_cc_hs hq hm0 (hφ.partialDerivReal 0)).1
    have hi1 := (integrable_mul_cc_hs hq hm1 (hφ.partialDerivReal 1)).1
    have hi2 := (integrable_mul_cc_hs hq hG_bm (hφ.partialDerivReal 2)).1
    have hid0 := (integrable_mul_cc_hs hq hdm0 hφ).1
    have hid1 := (integrable_mul_cc_hs hq hdm1 hφ).1
    have hL : (fun x : Euclid3 ↦ ∑ j : Fin 3, ∑ k : Fin 3,
        (bentCoeff ψ j k x : ℂ) * Dv x k * (partialDerivReal j φ x : ℂ)) =
        fun x ↦ -((bentSlope ψ 0 x : ℂ) * Dv x 2 * (partialDerivReal 0 φ x : ℂ)) -
          ((bentSlope ψ 1 x : ℂ) * Dv x 2 * (partialDerivReal 1 φ x : ℂ)) -
          bentG ψ Dv x * (partialDerivReal 2 φ x : ℂ) := by
      ext x; simp only [Fin.sum_univ_three, bentCoeff, bentG, bentSq, Complex.ofReal_neg,
        Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_pow]; ring
    have hR : (fun x : Euclid3 ↦ bentF ψ Dv D2v x * (φ x : ℂ) +
        bentDG ψ Dv D2v x 2 * (φ x : ℂ) + bentG ψ Dv x * (partialDerivReal 2 φ x : ℂ)) =
        fun x ↦ -(((bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
            ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2) * (φ x : ℂ)) -
          (((bentSlope ψ 1 x : ℂ) * D2v x (2, 1) +
            ((lineDeriv ℝ (bentSlope ψ 1) x (e3 1) : ℝ) : ℂ) * Dv x 2) * (φ x : ℂ)) +
          bentG ψ Dv x * (partialDerivReal 2 φ x : ℂ) := by
      ext x; simp only [bentF]; ring
    rw [hL, hR]
    have hI1 : ∫ x in halfSpace3, (-((bentSlope ψ 0 x : ℂ) * Dv x 2 *
          (partialDerivReal 0 φ x : ℂ)) -
        (bentSlope ψ 1 x : ℂ) * Dv x 2 * (partialDerivReal 1 φ x : ℂ) -
        bentG ψ Dv x * (partialDerivReal 2 φ x : ℂ)) =
        -(∫ x in halfSpace3, (bentSlope ψ 0 x : ℂ) * Dv x 2 * (partialDerivReal 0 φ x : ℂ)) -
        (∫ x in halfSpace3, (bentSlope ψ 1 x : ℂ) * Dv x 2 * (partialDerivReal 1 φ x : ℂ)) -
        (∫ x in halfSpace3, bentG ψ Dv x * (partialDerivReal 2 φ x : ℂ)) := by
      rw [integral_sub (f := fun x ↦ -((bentSlope ψ 0 x : ℂ) * Dv x 2 *
          (partialDerivReal 0 φ x : ℂ)) -
        (bentSlope ψ 1 x : ℂ) * Dv x 2 * (partialDerivReal 1 φ x : ℂ)) (hi0.neg.sub hi1) hi2,
        integral_sub (f := fun x ↦ -((bentSlope ψ 0 x : ℂ) * Dv x 2 *
          (partialDerivReal 0 φ x : ℂ))) hi0.neg hi1, integral_neg]
    have hI2 : ∫ x in halfSpace3, (-(((bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
            ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2) * (φ x : ℂ)) -
          ((bentSlope ψ 1 x : ℂ) * D2v x (2, 1) +
            ((lineDeriv ℝ (bentSlope ψ 1) x (e3 1) : ℝ) : ℂ) * Dv x 2) * (φ x : ℂ) +
          bentG ψ Dv x * (partialDerivReal 2 φ x : ℂ)) =
        -(∫ x in halfSpace3, ((bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
            ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2) * (φ x : ℂ)) -
        (∫ x in halfSpace3, ((bentSlope ψ 1 x : ℂ) * D2v x (2, 1) +
            ((lineDeriv ℝ (bentSlope ψ 1) x (e3 1) : ℝ) : ℂ) * Dv x 2) * (φ x : ℂ)) +
        (∫ x in halfSpace3, bentG ψ Dv x * (partialDerivReal 2 φ x : ℂ)) := by
      rw [integral_add (f := fun x ↦ -(((bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
            ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2) * (φ x : ℂ)) -
          ((bentSlope ψ 1 x : ℂ) * D2v x (2, 1) +
            ((lineDeriv ℝ (bentSlope ψ 1) x (e3 1) : ℝ) : ℂ) * Dv x 2) * (φ x : ℂ))
          (hid0.neg.sub hid1) hi2,
        integral_sub (f := fun x ↦ -(((bentSlope ψ 0 x : ℂ) * D2v x (2, 0) +
            ((lineDeriv ℝ (bentSlope ψ 0) x (e3 0) : ℝ) : ℂ) * Dv x 2) * (φ x : ℂ)))
          hid0.neg hid1, integral_neg]
    rw [hI1, hI2, hibp0, hibp1]; ring
  have hint_all (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
      Integrable (fun x ↦ (lam : ℂ) * v x * (φ x : ℂ) +
        ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)) μHs ∧
      Integrable (fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
        (bentCoeff ψ j k x : ℂ) * Dv x k * (partialDerivReal j φ x : ℂ)) μHs ∧
      Integrable (fun x ↦ F x * (φ x : ℂ) + DG x 2 * (φ x : ℂ) +
        G x * (partialDerivReal 2 φ x : ℂ)) μHs ∧
      Integrable (fun x ↦ bentF ψ Dv D2v x * (φ x : ℂ) + bentDG ψ Dv D2v x 2 * (φ x : ℂ) +
        bentG ψ Dv x * (partialDerivReal 2 φ x : ℂ)) μHs := by
    have h1 := ((integrable_mul_cc_hs hq (hv.const_mul (lam : ℂ)) hφ).1).add
      (integrable_finsetSum Finset.univ fun k _ ↦
        (integrable_mul_cc_hs hq (memLp_coord hDv k) (hφ.partialDerivReal k)).1)
    have h2 : Integrable (fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
        (bentCoeff ψ j k x : ℂ) * Dv x k * (partialDerivReal j φ x : ℂ)) μHs :=
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ by
        obtain ⟨B, hB, hc, hbd⟩ := bentCoeff_bound hε hM hDψ_bd hDψ_lip j k
        exact (integrable_mul_cc_hs hq (lpNorm_mul_le_const hB hc.aestronglyMeasurable
          (Eventually.of_forall hbd) (memLp_coord hDv k)).1 (hφ.partialDerivReal j)).1
    have h3 := ((integrable_mul_cc_hs hq hF hφ).1.add
      (integrable_mul_cc_hs hq (memLp_coord hDG 2) hφ).1).add
      (integrable_mul_cc_hs hq hG (hφ.partialDerivReal 2)).1
    have h4 := ((integrable_mul_cc_hs hq hF_bm hφ).1.add
      (integrable_mul_cc_hs hq (memLp_coord hDG_bm 2) hφ).1).add
      (integrable_mul_cc_hs hq hG_bm (hφ.partialDerivReal 2)).1
    exact ⟨h1, h2, h3, h4⟩
  have hReq (φ : Euclid3 → ℝ) : (fun x ↦ (F x + bentF ψ Dv D2v x) * (φ x : ℂ) +
      (DG x + bentDG ψ Dv D2v x) 2 * (φ x : ℂ) +
      (G x + bentG ψ Dv x) * (partialDerivReal 2 φ x : ℂ)) =
      fun x ↦ (F x * (φ x : ℂ) + DG x 2 * (φ x : ℂ) + G x * (partialDerivReal 2 φ x : ℂ)) +
        (bentF ψ Dv D2v x * (φ x : ℂ) + bentDG ψ Dv D2v x 2 * (φ x : ℂ) +
          bentG ψ Dv x * (partialDerivReal 2 φ x : ℂ)) := by
    ext x; simp only [PiLp.add_apply]; ring
  refine ⟨fun h ↦ ⟨hwdv, hwd_sum, fun φ hφ ↦ ?_⟩, fun h ↦ ⟨hwdv, hwdG, fun φ hφ ↦ ?_⟩⟩
  · obtain ⟨i1, i2, i3, i4⟩ := hint_all φ hφ
    have hB := h.2.2 φ hφ
    rw [integral_add i1 i2, hkey φ hφ] at hB
    rw [hReq φ, integral_add i3 i4]; linear_combination hB
  · obtain ⟨i1, i2, i3, i4⟩ := hint_all φ hφ
    have hF' := h.2.2 φ hφ
    rw [hReq φ, integral_add i3 i4] at hF'
    rw [integral_add i1 i2, hkey φ hφ]; linear_combination hF'
end BentPerturbation
/-! ### Section 3: A Priori Estimate, Picard Existence, Compatibility, and $L^2$ Regularity -/
section BentSolver
private lemma bent_contraction_est {q C_hs ε M lam : ℝ} (hq : 1 < q) (hC : 0 < C_hs)
    (hε : 0 < ε) (hε_le : ε ≤ min 1 (1 / (72 * C_hs))) (hM : 0 < M)
    (hlam_ge : (104 * C_hs * M) ^ 2 + 1 ≤ lam) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hDv : MemLp Dv (pQ q) μHs) (hD2v : MemLp D2v (pQ q) μHs)
    (hwd2 : HasWeakSpatialGradVec halfSpace3 Dv D2v) :
    C_hs * (lpNorm (bentF ψ Dv D2v) (pQ q) μHs +
        Real.sqrt lam * lpNorm (bentG ψ Dv) (pQ q) μHs +
        lpNorm (bentDG ψ Dv D2v) (pQ q) μHs) ≤
      (1 / 2) * (lam * lpNorm v (pQ q) μHs +
        Real.sqrt lam * lpNorm Dv (pQ q) μHs + lpNorm D2v (pQ q) μHs) := by
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hεC : ε ≤ 1 / (72 * C_hs) := hε_le.trans (min_le_right _ _)
  have hlam : 0 < lam := by nlinarith [sq_nonneg (104 * C_hs * M)]
  have hsq : 104 * C_hs * M ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by positivity) hlam.le]; linarith
  obtain ⟨_, _, _, _, hG_b, hDG_b, hF_b⟩ :=
    bentPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip hDv hD2v hwd2
  have h18 : 18 * C_hs * ε ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hεC (by positivity : 0 ≤ 72 * C_hs)
    rw [mul_one_div_cancel (by positivity)] at this; linarith
  have h4 : 4 * C_hs * ε ≤ 1 / 4 := by nlinarith [mul_nonneg hC.le hε.le]
  have h26 : 26 * C_hs * M ≤ (1 / 4) * Real.sqrt lam := by linarith
  have hnv : 0 ≤ lpNorm v (pQ q) μHs := ENNReal.toReal_nonneg
  have hnDv : 0 ≤ lpNorm Dv (pQ q) μHs := ENNReal.toReal_nonneg
  have hnD2v : 0 ≤ lpNorm D2v (pQ q) μHs := ENNReal.toReal_nonneg
  have hcomb : lpNorm (bentF ψ Dv D2v) (pQ q) μHs +
      Real.sqrt lam * lpNorm (bentG ψ Dv) (pQ q) μHs +
      lpNorm (bentDG ψ Dv D2v) (pQ q) μHs ≤
      18 * ε * lpNorm D2v (pQ q) μHs +
        (4 * ε * Real.sqrt lam + 26 * M) * lpNorm Dv (pQ q) μHs := by
    linarith [mul_le_mul_of_nonneg_left hG_b (Real.sqrt_nonneg lam)]
  have hC1 : C_hs * (18 * ε * lpNorm D2v (pQ q) μHs) ≤ (1 / 2) * lpNorm D2v (pQ q) μHs := by
    nlinarith [h18, hnD2v]
  have hC2 : C_hs * ((4 * ε * Real.sqrt lam + 26 * M) * lpNorm Dv (pQ q) μHs) ≤
      (1 / 2) * (Real.sqrt lam * lpNorm Dv (pQ q) μHs) := by
    have hcoeff : C_hs * (4 * ε * Real.sqrt lam + 26 * M) ≤ (1 / 2) * Real.sqrt lam := by
      nlinarith [h4, h26, Real.sqrt_nonneg lam]
    calc C_hs * ((4 * ε * Real.sqrt lam + 26 * M) * lpNorm Dv (pQ q) μHs)
        = (C_hs * (4 * ε * Real.sqrt lam + 26 * M)) * lpNorm Dv (pQ q) μHs := by ring
      _ ≤ ((1 / 2) * Real.sqrt lam) * lpNorm Dv (pQ q) μHs :=
          mul_le_mul_of_nonneg_right hcoeff hnDv
      _ = (1 / 2) * (Real.sqrt lam * lpNorm Dv (pQ q) μHs) := by ring
  nlinarith [mul_le_mul_of_nonneg_left hcomb hC.le, hC1, hC2, mul_nonneg hlam.le hnv]

private lemma bent_apriori_core {q C_hs ε M lam : ℝ} (hq : 1 < q) (hC : 0 < C_hs)
    (hap : ∀ (lam' : ℝ), 0 < lam' →
      ∀ (f G_N : Euclid3 → ℂ) (DG_N : Euclid3 → Vec3C)
        (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
        MemLp f (pQ q) μHs → MemLp G_N (pQ q) μHs → MemLp DG_N (pQ q) μHs →
        MemLp v (pQ q) μHs → MemLp Dv (pQ q) μHs →
        (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
          (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l))) →
        IsHalfSpaceNeumannResolvent lam' f G_N DG_N v Dv →
        MemLp D2v (pQ q) μHs ∧
        lam' * lpNorm v (pQ q) μHs + Real.sqrt lam' * lpNorm Dv (pQ q) μHs +
          lpNorm D2v (pQ q) μHs ≤
          C_hs * (lpNorm f (pQ q) μHs + Real.sqrt lam' * lpNorm G_N (pQ q) μHs +
            lpNorm DG_N (pQ q) μHs))
    (hε : 0 < ε) (hε_le : ε ≤ min 1 (1 / (72 * C_hs))) (hM : 0 < M)
    (hlam_ge : (104 * C_hs * M) ^ 2 + 1 ≤ lam) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {F G v : Euclid3 → ℂ} {DG Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hF : MemLp F (pQ q) μHs) (hG : MemLp G (pQ q) μHs) (hDG : MemLp DG (pQ q) μHs)
    (hv : MemLp v (pQ q) μHs) (hDv : MemLp Dv (pQ q) μHs) (hD2v : MemLp D2v (pQ q) μHs)
    (hwd2 : HasWeakSpatialGradVec halfSpace3 Dv D2v)
    (hwd_v2 : ∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
      (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l)))
    (hsol : IsBentHalfSpaceNeumann ψ lam F G DG v Dv) :
    lam * lpNorm v (pQ q) μHs + Real.sqrt lam * lpNorm Dv (pQ q) μHs + lpNorm D2v (pQ q) μHs ≤
      2 * C_hs * (lpNorm F (pQ q) μHs + Real.sqrt lam * lpNorm G (pQ q) μHs +
        lpNorm DG (pQ q) μHs) := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (ofReal_q_gt_one hq).le
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  obtain ⟨_, hGm, hDGm, hFm, _, _, _⟩ :=
    bentPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip hDv hD2v hwd2
  have hflat := (isBentHalfSpaceNeumann_iff_flat hq hε hε1 hM hDψ_bd hDψ_lip hF hG hDG hv hDv
    hD2v hsol.2.1 hsol.1 hwd2).mp hsol
  have hflat_bd := (hap lam hlam_pos (fun x ↦ F x + bentF ψ Dv D2v x)
    (fun x ↦ G x + bentG ψ Dv x) (fun x ↦ DG x + bentDG ψ Dv D2v x) v Dv D2v
    (hF.add hFm) (hG.add hGm) (hDG.add hDGm) hv hDv hwd_v2 hflat).2
  have htri : lpNorm (fun x ↦ F x + bentF ψ Dv D2v x) (pQ q) μHs +
      Real.sqrt lam * lpNorm (fun x ↦ G x + bentG ψ Dv x) (pQ q) μHs +
      lpNorm (fun x ↦ DG x + bentDG ψ Dv D2v x) (pQ q) μHs ≤
      (lpNorm F (pQ q) μHs + Real.sqrt lam * lpNorm G (pQ q) μHs + lpNorm DG (pQ q) μHs) +
        (lpNorm (bentF ψ Dv D2v) (pQ q) μHs +
          Real.sqrt lam * lpNorm (bentG ψ Dv) (pQ q) μHs +
          lpNorm (bentDG ψ Dv D2v) (pQ q) μHs) := by
    have h1 := lpNorm_add_le' hp1 hF hFm
    have h2 := mul_le_mul_of_nonneg_left (lpNorm_add_le' hp1 hG hGm) (Real.sqrt_nonneg lam)
    have h3 := lpNorm_add_le' hp1 hDG hDGm
    linarith
  have hpert := bent_contraction_est hq hC hε hε_le hM hlam_ge hDψ_bd hDψ_lip (v := v)
    hDv hD2v hwd2
  have hCtri := mul_le_mul_of_nonneg_left htri hC.le
  linarith

/-- **Bent half-space Neumann resolvent $W^{2,q}$ a priori estimate** for small slope $\varepsilon$
and sufficiently large spectral parameter $\lambda \ge \lambda_0(q, M)$. -/
theorem exists_bentHalfSpace_neumann_apriori {q : ℝ} (hq : 1 < q) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (M : ℝ), 0 < M → ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (ψ : Euc2 → ℝ), ContDiff ℝ 1 ψ →
        (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε₀) →
        (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖) →
        ∀ (lam : ℝ), lam₀ ≤ lam →
          ∀ (F G : Euclid3 → ℂ) (DG : Euclid3 → Vec3C)
            (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
            MemLp F (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp DG (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp v (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp Dv (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp D2v (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            HasWeakSpatialGradVec halfSpace3 Dv D2v →
            (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
              (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l))) →
            IsBentHalfSpaceNeumann ψ lam F G DG v Dv →
            lam * lpNorm v (ENNReal.ofReal q) (volume.restrict halfSpace3) +
              Real.sqrt lam * lpNorm Dv (ENNReal.ofReal q) (volume.restrict halfSpace3) +
              lpNorm D2v (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
              C * (lpNorm F (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                Real.sqrt lam * lpNorm G (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                lpNorm DG (ENNReal.ofReal q) (volume.restrict halfSpace3)) := by
  obtain ⟨C_hs, hC_pos, hap⟩ := exists_halfSpace_neumann_apriori hq
  let ε₀ : ℝ := min 1 (1 / (72 * C_hs))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  refine ⟨ε₀, 2 * C_hs, hε₀, by positivity, fun M hM ↦ ⟨(104 * C_hs * M) ^ 2 + 1, by positivity,
    fun ψ _ hDψ_bd hDψ_lip lam hlam F G DG v Dv D2v hF hG hDG hv hDv hD2v hwd2 hwd_v2 hsol ↦
      bent_apriori_core hq hC_pos hap hε₀ le_rfl hM hlam hDψ_bd hDψ_lip hF hG hDG hv hDv hD2v
        hwd2 hwd_v2 hsol⟩⟩

private lemma tendsto_integral_mul_cc_hs {q : ℝ} (hq : 1 < q) {gn : ℕ → Euclid3 → ℂ}
    {g : Euclid3 → ℂ} (hgm : ∀ n, MemLp (gn n) (pQ q) μHs) (hg : MemLp g (pQ q) μHs)
    (hgl : Tendsto (fun n ↦ lpNorm (fun x ↦ gn n x - g x) (pQ q) μHs) atTop (𝓝 0))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    Tendsto (fun n ↦ ∫ x in halfSpace3, gn n x * (φ x : ℂ)) atTop
      (𝓝 (∫ x in halfSpace3, g x * (φ x : ℂ))) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  let B := lpNorm (fun x : Euclid3 ↦ (φ x : ℂ)) (pQ (q / (q - 1))) μHs + 1
  have hB : 0 < B := by
    have : 0 ≤ lpNorm (fun x : Euclid3 ↦ (φ x : ℂ)) (pQ (q / (q - 1))) μHs := ENNReal.toReal_nonneg
    linarith
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hgl) (δ / B) (div_pos hδ hB)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← integral_sub (integrable_mul_cc_hs hq (hgm n) hφ).1
    (integrable_mul_cc_hs hq hg hφ).1,
    show (fun x ↦ gn n x * (φ x : ℂ) - g x * (φ x : ℂ)) =
      fun x ↦ (gn n x - g x) * (φ x : ℂ) from funext fun x ↦ by ring]
  have hdn : lpNorm (fun x ↦ gn n x - g x) (pQ q) μHs < δ / B := by
    have h1 := hN₀ n hn; rw [Real.dist_eq, sub_zero] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  calc ‖∫ x in halfSpace3, (gn n x - g x) * (φ x : ℂ)‖
      ≤ lpNorm (fun x ↦ gn n x - g x) (pQ q) μHs *
          lpNorm (fun x : Euclid3 ↦ (φ x : ℂ)) (pQ (q / (q - 1))) μHs :=
        (integrable_mul_cc_hs hq ((hgm n).sub hg) hφ).2
    _ ≤ lpNorm (fun x ↦ gn n x - g x) (pQ q) μHs * B :=
        mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
    _ < (δ / B) * B := mul_lt_mul_of_pos_right hdn hB
    _ = δ := div_mul_cancel₀ δ hB.ne'

private lemma hasComplexWeakDeriv_of_lpNorm_tendsto_hs {q : ℝ} (hq : 1 < q) {α : Fin 3 → ℕ}
    {un dun : ℕ → Euclid3 → ℂ} {u du : Euclid3 → ℂ}
    (hu : ∀ n, MemLp (un n) (pQ q) μHs) (hdu : ∀ n, MemLp (dun n) (pQ q) μHs)
    (hum : MemLp u (pQ q) μHs) (hdum : MemLp du (pQ q) μHs)
    (hw : ∀ n, HasComplexMultiIndexWeakDeriv halfSpace3 α (un n) (dun n))
    (htu : Tendsto (fun n ↦ lpNorm (fun x ↦ un n x - u x) (pQ q) μHs) atTop (𝓝 0))
    (htdu : Tendsto (fun n ↦ lpNorm (fun x ↦ dun n x - du x) (pQ q) μHs) atTop (𝓝 0)) :
    HasComplexMultiIndexWeakDeriv halfSpace3 α u du := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (ofReal_q_gt_one hq).le
  have hloc {f : Euclid3 → ℂ} (hf : MemLp f (pQ q) μHs) :
      LocallyIntegrableOn f halfSpace3 volume :=
    (locallyIntegrableOn_iff isOpen_halfSpace3.isLocallyClosed).2 fun K hK hKc ↦ by
      have hi := (hf.locallyIntegrable hp1).integrableOn_isCompact hKc
      rwa [IntegrableOn, Measure.restrict_restrict_of_subset hK] at hi
  have hpair (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn halfSpace3 φ) :
      ∫ x in halfSpace3, u x * (multiIndexPartialDeriv α φ x : ℂ) =
        (-1 : ℂ) ^ multiIndexAbs α * ∫ x in halfSpace3, du x * (φ x : ℂ) := by
    have hφU : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
    exact tendsto_nhds_unique
      (tendsto_integral_mul_cc_hs hq hu hum htu (hφU.multiIndexPartialDeriv α))
      (((tendsto_integral_mul_cc_hs hq hdu hdum htdu hφU).const_mul
        ((-1 : ℂ) ^ multiIndexAbs α)).congr fun n ↦ ((hw n).setIntegral_mul_eq hφ).symm)
  have hpart (part : ℂ →L[ℝ] ℝ) (hsm : ∀ (c : ℝ) (z : ℂ), part (z * (c : ℂ)) = part z * c)
      (hsmL : ∀ (c : ℝ) (z : ℂ), part ((c : ℂ) * z) = c * part z) :
      HasMultiIndexWeakDeriv halfSpace3 α (fun x ↦ part (u x)) (fun x ↦ part (du x)) := by
    refine ⟨part.locallyIntegrableOn_comp (hloc hum),
      part.locallyIntegrableOn_comp (hloc hdum), fun φ hφ ↦ ?_⟩
    have hφU : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
    have h1 := (part.integral_comp_comm
      (integrable_mul_cc_hs hq hum (hφU.multiIndexPartialDeriv α)).1).symm
    have h2 := (part.integral_comp_comm (integrable_mul_cc_hs hq hdum hφU).1).symm
    have hp := congrArg part (hpair φ hφ)
    have hpow : ((-1 : ℂ) ^ multiIndexAbs α) = (((-1 : ℝ) ^ multiIndexAbs α : ℝ) : ℂ) := by simp
    rw [hpow, hsmL] at hp
    calc ∫ x in halfSpace3, part (u x) * multiIndexPartialDeriv α φ x
        = ∫ x in halfSpace3, part (u x * (multiIndexPartialDeriv α φ x : ℂ)) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ (hsm _ _).symm)
      _ = part (∫ x in halfSpace3, u x * (multiIndexPartialDeriv α φ x : ℂ)) := h1.symm
      _ = (-1 : ℝ) ^ multiIndexAbs α * part (∫ x in halfSpace3, du x * (φ x : ℂ)) := hp
      _ = (-1 : ℝ) ^ multiIndexAbs α * ∫ x in halfSpace3, part (du x) * φ x := by
          rw [h2]; congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ hsm _ _)
  exact ⟨hpart Complex.reCLM
      (fun c z ↦ by simp [Complex.mul_re]) (fun c z ↦ by simp [Complex.mul_re]),
    hpart Complex.imCLM
      (fun c z ↦ by simp [Complex.mul_im]) (fun c z ↦ by simp [Complex.mul_im])⟩

private lemma exists_limit_of_geom_lpNorm_hs {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {q : ℝ} (hq : 1 < q) {fn : ℕ → Euclid3 → E} (hfm : ∀ n, MemLp (fn n) (pQ q) μHs) {C : ℝ}
    (hgeom : ∀ n, lpNorm (fun x ↦ fn (n + 1) x - fn n x) (pQ q) μHs ≤ C * (1 / 2 : ℝ) ^ n) :
    ∃ f : Euclid3 → E, MemLp f (pQ q) μHs ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ fn n x - f x) (pQ q) μHs) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fn n) (pQ q) μHs) atTop (𝓝 (lpNorm f (pQ q) μHs)) := by
  have : Fact (1 ≤ pQ q) := fact_pQ_ge_one hq
  let L (n : ℕ) : Lp E (pQ q) μHs := (hfm n).toLp (fn n)
  have hC : CauchySeq L := cauchySeq_of_le_geometric (1 / 2) C (by norm_num) fun n ↦ by
    rw [dist_eq_norm, norm_sub_rev, Lp.norm_def,
      eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hfm (n + 1)).coeFn_toLp.sub (hfm n).coeFn_toLp))]
    exact hgeom n
  obtain ⟨fL, hfL⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨fL, Lp.memLp fL, ?_, ?_⟩
  · refine (tendsto_iff_norm_sub_tendsto_zero.mp hfL).congr fun n ↦ ?_
    rw [Lp.norm_def, lpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      ((hfm n).coeFn_toLp.sub EventuallyEq.rfl)))
  · refine (hfL.norm).congr' (Eventually.of_forall fun n ↦ ?_) |>.trans
      (by rw [Lp.norm_def, lpNorm])
    rw [Lp.norm_def, lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hfm n).coeFn_toLp)

private lemma bentHalfSpace_picard_core {q C_hs ε M lam : ℝ} (hq : 1 < q) (hC : 0 < C_hs)
    (hsolve : ∀ (lam' : ℝ), 0 < lam' →
      ∀ (f G_N : Euclid3 → ℂ) (DG_N : Euclid3 → Vec3C),
        MemLp f (pQ q) μHs → MemLp G_N (pQ q) μHs → MemLp DG_N (pQ q) μHs →
        HasWeakGradScalarOn halfSpace3 G_N DG_N →
        ∃ (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
          HasWeakGradScalarOn halfSpace3 v Dv ∧
          (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
            (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l))) ∧
          (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
            (fun x ↦ Dv x k) (fun x ↦ D2v x (k, l))) ∧
          MemLp v (pQ q) μHs ∧ MemLp Dv (pQ q) μHs ∧ MemLp D2v (pQ q) μHs ∧
          IsHalfSpaceNeumannResolvent lam' f G_N DG_N v Dv ∧
          (fun x ↦ (lam' : ℂ) * v x - ∑ k : Fin 3, D2v x (k, k)) =ᵐ[μHs] f ∧
          lam' * lpNorm v (pQ q) μHs + Real.sqrt lam' * lpNorm Dv (pQ q) μHs +
            lpNorm D2v (pQ q) μHs ≤
            C_hs * (lpNorm f (pQ q) μHs + Real.sqrt lam' * lpNorm G_N (pQ q) μHs +
              lpNorm DG_N (pQ q) μHs))
    (hε : 0 < ε) (hε_le : ε ≤ min 1 (1 / (72 * C_hs))) (hM : 0 < M)
    (hlam_ge : (104 * C_hs * M) ^ 2 + 1 ≤ lam) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {F G : Euclid3 → ℂ} {DG : Euclid3 → Vec3C}
    (hF : MemLp F (pQ q) μHs) (hG : MemLp G (pQ q) μHs) (hDG : MemLp DG (pQ q) μHs)
    (hwdG : HasWeakGradScalarOn halfSpace3 G DG) :
    ∃ (vn : ℕ → Euclid3 → ℂ) (Dvn : ℕ → Euclid3 → Vec3C) (D2vn : ℕ → Euclid3 → Mat3C)
      (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
      vn 0 = 0 ∧ Dvn 0 = 0 ∧ D2vn 0 = 0 ∧
      (∀ n, IsHalfSpaceNeumannResolvent lam
        (fun x ↦ F x + bentF ψ (Dvn n) (D2vn n) x)
        (fun x ↦ G x + bentG ψ (Dvn n) x)
        (fun x ↦ DG x + bentDG ψ (Dvn n) (D2vn n) x) (vn (n + 1)) (Dvn (n + 1))) ∧
      (∀ n, MemLp (vn n) (pQ q) μHs ∧ MemLp (Dvn n) (pQ q) μHs ∧ MemLp (D2vn n) (pQ q) μHs) ∧
      (∀ n, HasWeakGradScalarOn halfSpace3 (vn n) (Dvn n) ∧
        HasWeakSpatialGradVec halfSpace3 (Dvn n) (D2vn n)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ vn n x - v x) (pQ q) μHs) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ Dvn n x - Dv x) (pQ q) μHs) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ D2vn n x - D2v x) (pQ q) μHs) atTop (𝓝 0) ∧
      HasWeakGradScalarOn halfSpace3 v Dv ∧ HasWeakSpatialGradVec halfSpace3 Dv D2v ∧
      (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
        (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l))) ∧
      MemLp v (pQ q) μHs ∧ MemLp Dv (pQ q) μHs ∧ MemLp D2v (pQ q) μHs ∧
      IsBentHalfSpaceNeumann ψ lam F G DG v Dv ∧
      lam * lpNorm v (pQ q) μHs + Real.sqrt lam * lpNorm Dv (pQ q) μHs +
        lpNorm D2v (pQ q) μHs ≤
        2 * C_hs * (lpNorm F (pQ q) μHs + Real.sqrt lam * lpNorm G (pQ q) μHs +
          lpNorm DG (pQ q) μHs) := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (ofReal_q_gt_one hq).le
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  let State := {t : (Euclid3 → ℂ) × (Euclid3 → Vec3C) × (Euclid3 → Mat3C) //
    HasWeakGradScalarOn halfSpace3 t.1 t.2.1 ∧
    (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
      (unitMultiIndex k + unitMultiIndex l) t.1 (fun x ↦ t.2.2 x (k, l))) ∧
    HasWeakSpatialGradVec halfSpace3 t.2.1 t.2.2 ∧
    MemLp t.1 (pQ q) μHs ∧ MemLp t.2.1 (pQ q) μHs ∧ MemLp t.2.2 (pQ q) μHs}
  let s0 : State := ⟨(0, 0, 0),
    fun k ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩,
    fun k l ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩,
    hasWeakSpatialGradVec_zero _, MemLp.zero, MemLp.zero, MemLp.zero⟩
  have hnext (s : State) : ∃ s' : State,
      IsHalfSpaceNeumannResolvent lam (fun x ↦ F x + bentF ψ s.1.2.1 s.1.2.2 x)
        (fun x ↦ G x + bentG ψ s.1.2.1 x) (fun x ↦ DG x + bentDG ψ s.1.2.1 s.1.2.2 x)
        s'.1.1 s'.1.2.1 ∧
      lam * lpNorm s'.1.1 (pQ q) μHs + Real.sqrt lam * lpNorm s'.1.2.1 (pQ q) μHs +
        lpNorm s'.1.2.2 (pQ q) μHs ≤
        C_hs * (lpNorm (fun x ↦ F x + bentF ψ s.1.2.1 s.1.2.2 x) (pQ q) μHs +
          Real.sqrt lam * lpNorm (fun x ↦ G x + bentG ψ s.1.2.1 x) (pQ q) μHs +
          lpNorm (fun x ↦ DG x + bentDG ψ s.1.2.1 s.1.2.2 x) (pQ q) μHs) := by
    obtain ⟨hwd_bG, hGm, hDGm, hFm, _, _, _⟩ :=
      bentPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip s.2.2.2.2.2.1 s.2.2.2.2.2.2 s.2.2.2.1
    obtain ⟨v', Dv', D2v', h1, h2, h3, m1, m2, m3, hsol', _, hbd'⟩ :=
      hsolve lam hlam _ _ _ (hF.add hFm) (hG.add hGm) (hDG.add hDGm)
        (fun k ↦ (hwdG k).add (hwd_bG k))
    exact ⟨⟨(v', Dv', D2v'), h1, h2, h3, m1, m2, m3⟩, hsol', hbd'⟩
  choose step hstep_sol hstep_bd using hnext
  let seq (n : ℕ) : State := step^[n] s0
  let vn (n : ℕ) := (seq n).1.1; let Dvn (n : ℕ) := (seq n).1.2.1
  let D2vn (n : ℕ) := (seq n).1.2.2
  have hsol_n (n : ℕ) : IsHalfSpaceNeumannResolvent lam
      (fun x ↦ F x + bentF ψ (Dvn n) (D2vn n) x) (fun x ↦ G x + bentG ψ (Dvn n) x)
      (fun x ↦ DG x + bentDG ψ (Dvn n) (D2vn n) x) (vn (n + 1)) (Dvn (n + 1)) := by
    simpa only [vn, Dvn, D2vn, seq, Function.iterate_succ_apply'] using hstep_sol (seq n)
  let N (u : Euclid3 → ℂ) (Du : Euclid3 → Vec3C) (D2u : Euclid3 → Mat3C) : ℝ :=
    lam * lpNorm u (pQ q) μHs + Real.sqrt lam * lpNorm Du (pQ q) μHs + lpNorm D2u (pQ q) μHs
  let R₀ : ℝ := C_hs * (lpNorm F (pQ q) μHs + Real.sqrt lam * lpNorm G (pQ q) μHs +
    lpNorm DG (pQ q) μHs)
  have hR₀_nn : 0 ≤ R₀ := by
    have : 0 ≤ lpNorm F (pQ q) μHs := ENNReal.toReal_nonneg
    have : 0 ≤ lpNorm G (pQ q) μHs := ENNReal.toReal_nonneg
    have : 0 ≤ lpNorm DG (pQ q) μHs := ENNReal.toReal_nonneg
    positivity
  have hstep0 : N (fun x ↦ vn 1 x - vn 0 x) (fun x ↦ Dvn 1 x - Dvn 0 x)
      (fun x ↦ D2vn 1 x - D2vn 0 x) ≤ R₀ := by
    have h0G : bentG ψ 0 = 0 := by ext x; simp [bentG]
    have h0DG : bentDG ψ 0 0 = 0 := by ext x l; simp [bentDG]
    have h0F : bentF ψ 0 0 = 0 := by ext x; simp [bentF, h0DG]
    simpa only [N, R₀, vn, Dvn, D2vn, seq, Function.iterate_one, Function.iterate_zero, id_eq,
      s0, Pi.zero_apply, sub_zero, h0F, h0G, h0DG, add_zero] using hstep_bd s0
  have hdiff_step (n : ℕ) :
      N (fun x ↦ vn (n + 2) x - vn (n + 1) x) (fun x ↦ Dvn (n + 2) x - Dvn (n + 1) x)
        (fun x ↦ D2vn (n + 2) x - D2vn (n + 1) x) ≤
      (1 / 2) * N (fun x ↦ vn (n + 1) x - vn n x) (fun x ↦ Dvn (n + 1) x - Dvn n x)
        (fun x ↦ D2vn (n + 1) x - D2vn n x) := by
    let dv := fun x ↦ vn (n + 1) x - vn n x; let dDv := fun x ↦ Dvn (n + 1) x - Dvn n x
    let dD2v := fun x ↦ D2vn (n + 1) x - D2vn n x
    let w := fun x ↦ vn (n + 2) x - vn (n + 1) x; let Dw := fun x ↦ Dvn (n + 2) x - Dvn (n + 1) x
    let D2w := fun x ↦ D2vn (n + 2) x - D2vn (n + 1) x
    have hdv_m := (seq (n + 1)).2.2.2.2.2.1.sub (seq n).2.2.2.2.2.1
    have hd2_m := (seq (n + 1)).2.2.2.2.2.2.sub (seq n).2.2.2.2.2.2
    have hwd_d := (seq (n + 1)).2.2.2.1.sub (seq n).2.2.2.1
    obtain ⟨hwd_bG, hGm, hDGm, hFm, _, _, _⟩ :=
      bentPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip hdv_m hd2_m hwd_d
    obtain ⟨v', Dv', D2v', _, h2', _, m1', m2', _, hsol', _, hbd'⟩ :=
      hsolve lam hlam (bentF ψ dDv dD2v) (bentG ψ dDv) (bentDG ψ dDv dD2v) hFm hGm hDGm hwd_bG
    have hsol_w : IsHalfSpaceNeumannResolvent lam (bentF ψ dDv dD2v) (bentG ψ dDv)
        (bentDG ψ dDv dD2v) w Dw := by
      refine ⟨fun k ↦ ((seq (n + 2)).2.1 k).sub ((seq (n + 1)).2.1 k), hwd_bG, fun φ hφ ↦ ?_⟩
      have hintL (m : ℕ) : Integrable (fun x ↦ (lam : ℂ) * vn (m + 1) x * (φ x : ℂ) +
          ∑ k : Fin 3, Dvn (m + 1) x k * (partialDerivReal k φ x : ℂ)) μHs :=
        ((integrable_mul_cc_hs hq ((seq (m + 1)).2.2.2.2.1.const_mul (lam : ℂ)) hφ).1).add
          (integrable_finsetSum Finset.univ fun k _ ↦
            (integrable_mul_cc_hs hq (memLp_coord (seq (m + 1)).2.2.2.2.2.1 k)
              (hφ.partialDerivReal k)).1)
      have hintR (m : ℕ) : Integrable (fun x ↦ (F x + bentF ψ (Dvn m) (D2vn m) x) * (φ x : ℂ) +
          (DG x + bentDG ψ (Dvn m) (D2vn m) x) 2 * (φ x : ℂ) +
          (G x + bentG ψ (Dvn m) x) * (partialDerivReal 2 φ x : ℂ)) μHs := by
        obtain ⟨_, gm, dgm, fm, _, _, _⟩ := bentPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip
          (seq m).2.2.2.2.2.1 (seq m).2.2.2.2.2.2 (seq m).2.2.2.1
        exact ((integrable_mul_cc_hs hq (hF.add fm) hφ).1.add
          (integrable_mul_cc_hs hq (memLp_coord (hDG.add dgm) 2) hφ).1).add
          (integrable_mul_cc_hs hq (hG.add gm) (hφ.partialDerivReal 2)).1
      have hsub := integral_sub (hintL (n + 1)) (hintL n)
      rw [(hsol_n (n + 1)).2.2 φ hφ, (hsol_n n).2.2 φ hφ, ← integral_sub (hintR (n + 1)) (hintR n)]
        at hsub
      refine (integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [w, Dw, Fin.sum_univ_three, PiLp.sub_apply]; ring)).trans (hsub.trans
        (integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp only [dDv, dD2v, bentF, bentG, bentDG, PiLp.add_apply, PiLp.sub_apply]; ring)))
    obtain ⟨hw_ae, hDw_ae⟩ := halfSpaceNeumann_compat hq hq hlam
      ((seq (n + 2)).2.2.2.2.1.sub (seq (n + 1)).2.2.2.2.1)
      ((seq (n + 2)).2.2.2.2.2.1.sub (seq (n + 1)).2.2.2.2.2.1) m1' m2' hsol_w hsol'
    have hD2w_ae : D2w =ᵐ[μHs] D2v' := by
      have hc (k l : Fin 3) := ((((seq (n + 2)).2.2.1 k l).sub ((seq (n + 1)).2.2.1 k l)).congr_ae
        hw_ae EventuallyEq.rfl).ae_eq isOpen_halfSpace3 (h2' k l)
      exact (ae_all_iff.mpr fun p : Fin 3 × Fin 3 ↦ hc p.1 p.2).mono fun x hx ↦ by ext p; exact hx p
    have hNeq : N w Dw D2w = N v' Dv' D2v' := by
      change w =ᵐ[μHs] v' at hw_ae; change Dw =ᵐ[μHs] Dv' at hDw_ae
      simp only [N, lpNorm]
      rw [eLpNorm_congr_ae hw_ae, eLpNorm_congr_ae hDw_ae, eLpNorm_congr_ae hD2w_ae]
    rw [hNeq]
    exact hbd'.trans (bent_contraction_est hq hC hε hε_le hM hlam_ge hDψ_bd hDψ_lip
      (v := dv) hdv_m hd2_m hwd_d)
  have hgeom (n : ℕ) : N (fun x ↦ vn (n + 1) x - vn n x) (fun x ↦ Dvn (n + 1) x - Dvn n x)
      (fun x ↦ D2vn (n + 1) x - D2vn n x) ≤ R₀ * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simpa using hstep0
    | succ n ih =>
      calc _ ≤ (1 / 2) * N (fun x ↦ vn (n + 1) x - vn n x) (fun x ↦ Dvn (n + 1) x - Dvn n x)
              (fun x ↦ D2vn (n + 1) x - D2vn n x) := hdiff_step n
        _ ≤ (1 / 2) * (R₀ * (1 / 2) ^ n) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = R₀ * (1 / 2) ^ (n + 1) := by ring
  obtain ⟨v, mv, htv, htnv⟩ := exists_limit_of_geom_lpNorm_hs hq (fun n ↦ (seq n).2.2.2.2.1)
    (C := R₀ / lam) fun n ↦ by
      have h1 := hgeom n; simp only [N] at h1
      have hnn1 : 0 ≤ Real.sqrt lam * lpNorm (fun x ↦ Dvn (n + 1) x - Dvn n x) (pQ q) μHs :=
        mul_nonneg (Real.sqrt_nonneg lam) ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ lpNorm (fun x ↦ D2vn (n + 1) x - D2vn n x) (pQ q) μHs := ENNReal.toReal_nonneg
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; nlinarith
  obtain ⟨Dv, mDv, htDv, htnDv⟩ := exists_limit_of_geom_lpNorm_hs hq (fun n ↦ (seq n).2.2.2.2.2.1)
    (C := R₀ / Real.sqrt lam) fun n ↦ by
      have h1 := hgeom n; simp only [N] at h1
      have hnn1 : 0 ≤ lam * lpNorm (fun x ↦ vn (n + 1) x - vn n x) (pQ q) μHs :=
        mul_nonneg hlam.le ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ lpNorm (fun x ↦ D2vn (n + 1) x - D2vn n x) (pQ q) μHs := ENNReal.toReal_nonneg
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hlam)]; nlinarith
  obtain ⟨D2v, mD2v, htD2v, htnD2v⟩ := exists_limit_of_geom_lpNorm_hs hq
    (fun n ↦ (seq n).2.2.2.2.2.2) (C := R₀) fun n ↦ by
      have h1 := hgeom n; simp only [N] at h1
      have hnn1 : 0 ≤ lam * lpNorm (fun x ↦ vn (n + 1) x - vn n x) (pQ q) μHs :=
        mul_nonneg hlam.le ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ Real.sqrt lam * lpNorm (fun x ↦ Dvn (n + 1) x - Dvn n x) (pQ q) μHs :=
        mul_nonneg (Real.sqrt_nonneg lam) ENNReal.toReal_nonneg
      linarith
  have htDv_c (k : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ Dvn n x k - Dv x k) (pQ q) μHs) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ lpNorm_coord_le ((seq n).2.2.2.2.2.1.sub mDv) k) htDv
  have htD2v_c (k l : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ D2vn n x (k, l) - D2v x (k, l)) (pQ q) μHs) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ lpNorm_coord_le ((seq n).2.2.2.2.2.2.sub mD2v) (k, l)) htD2v
  have hwd_v : HasWeakGradScalarOn halfSpace3 v Dv := fun k ↦
    hasComplexWeakDeriv_of_lpNorm_tendsto_hs hq (fun n ↦ (seq n).2.2.2.2.1)
      (fun n ↦ memLp_coord (seq n).2.2.2.2.2.1 k) mv (memLp_coord mDv k)
      (fun n ↦ (seq n).2.1 k) htv (htDv_c k)
  have hwd_2 : HasWeakSpatialGradVec halfSpace3 Dv D2v := fun k l ↦
    hasComplexWeakDeriv_of_lpNorm_tendsto_hs hq (fun n ↦ memLp_coord (seq n).2.2.2.2.2.1 k)
      (fun n ↦ memLp_coord (seq n).2.2.2.2.2.2 (k, l)) (memLp_coord mDv k)
      (memLp_coord mD2v (k, l)) (fun n ↦ (seq n).2.2.2.1 k l) (htDv_c k) (htD2v_c k l)
  have hwd_v2 (k l : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3
      (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l)) :=
    hasComplexWeakDeriv_of_lpNorm_tendsto_hs hq (fun n ↦ (seq n).2.2.2.2.1)
      (fun n ↦ memLp_coord (seq n).2.2.2.2.2.2 (k, l)) mv (memLp_coord mD2v (k, l))
      (fun n ↦ (seq n).2.2.1 k l) htv (htD2v_c k l)
  obtain ⟨hwd_bG, hGm, hDGm, hFm, _, _, _⟩ :=
    bentPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip mDv mD2v hwd_2
  have hsol_flat : IsHalfSpaceNeumannResolvent lam (fun x ↦ F x + bentF ψ Dv D2v x)
      (fun x ↦ G x + bentG ψ Dv x) (fun x ↦ DG x + bentDG ψ Dv D2v x) v Dv := by
    refine ⟨hwd_v, fun k ↦ (hwdG k).add (hwd_bG k), fun φ hφ ↦ ?_⟩
    have hL1 := ((tendsto_integral_mul_cc_hs hq (fun n ↦ (seq (n + 1)).2.2.2.2.1) mv
      (htv.comp (tendsto_add_atTop_nat 1)) hφ).const_mul (lam : ℂ))
    have hL2 (k : Fin 3) := tendsto_integral_mul_cc_hs hq
      (fun n ↦ memLp_coord (seq (n + 1)).2.2.2.2.2.1 k) (memLp_coord mDv k)
      ((htDv_c k).comp (tendsto_add_atTop_nat 1)) (hφ.partialDerivReal k)
    have hlimL : Tendsto (fun n ↦ ∫ x in halfSpace3, ((lam : ℂ) * vn (n + 1) x * (φ x : ℂ) +
        ∑ k : Fin 3, Dvn (n + 1) x k * (partialDerivReal k φ x : ℂ))) atTop
        (𝓝 (∫ x in halfSpace3, ((lam : ℂ) * v x * (φ x : ℂ) +
          ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)))) := by
      have hLsum : Tendsto (fun n ↦ ∑ k : Fin 3,
          ∫ x in halfSpace3, Dvn (n + 1) x k * (partialDerivReal k φ x : ℂ)) atTop
          (𝓝 (∑ k : Fin 3, ∫ x in halfSpace3, Dv x k * (partialDerivReal k φ x : ℂ))) := by
        simpa only [Fin.sum_univ_three] using ((hL2 0).add (hL2 1)).add (hL2 2)
      refine (hL1.add hLsum).congr' (Eventually.of_forall fun n ↦ ?_) |>.trans
        (congrArg 𝓝 ?_).le
      · rw [integral_add (integrable_mul_cc_hs hq ((seq (n + 1)).2.2.2.2.1.const_mul _) hφ).1
          (integrable_finsetSum Finset.univ fun k _ ↦
            (integrable_mul_cc_hs hq (memLp_coord (seq (n + 1)).2.2.2.2.2.1 k)
              (hφ.partialDerivReal k)).1),
          integral_finsetSum Finset.univ fun k _ ↦
            (integrable_mul_cc_hs hq (memLp_coord (seq (n + 1)).2.2.2.2.2.1 k)
              (hφ.partialDerivReal k)).1, ← integral_const_mul]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      · rw [integral_add (integrable_mul_cc_hs hq (mv.const_mul (lam : ℂ)) hφ).1
          (integrable_finsetSum Finset.univ fun k _ ↦
            (integrable_mul_cc_hs hq (memLp_coord mDv k) (hφ.partialDerivReal k)).1),
          integral_finsetSum Finset.univ fun k _ ↦
            (integrable_mul_cc_hs hq (memLp_coord mDv k) (hφ.partialDerivReal k)).1,
          ← integral_const_mul]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hdiff_p (n : ℕ) := bentPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip
      ((seq n).2.2.2.2.2.1.sub mDv) ((seq n).2.2.2.2.2.2.sub mD2v) ((seq n).2.2.2.1.sub hwd_2)
    have ht_bG : Tendsto (fun n ↦ lpNorm (fun x ↦ bentG ψ (Dvn n) x - bentG ψ Dv x) (pQ q) μHs)
        atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ 4 * ε * lpNorm (fun x ↦ Dvn n x - Dv x) (pQ q) μHs)
        (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ by
          rw [show (fun x ↦ bentG ψ (Dvn n) x - bentG ψ Dv x) = bentG ψ (fun x ↦ Dvn n x - Dv x) by
            ext x; simp [bentG]; ring]
          exact (hdiff_p n).2.2.2.2.1) (by simpa only [mul_zero] using htDv.const_mul (4 * ε))
    have ht_bDG : Tendsto (fun n ↦ lpNorm (fun x ↦ bentDG ψ (Dvn n) (D2vn n) x 2 -
        bentDG ψ Dv D2v x 2) (pQ q) μHs) atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ 12 * ε * lpNorm (fun x ↦ D2vn n x - D2v x) (pQ q) μHs +
          18 * M * lpNorm (fun x ↦ Dvn n x - Dv x) (pQ q) μHs)
        (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ by
          rw [show (fun x ↦ bentDG ψ (Dvn n) (D2vn n) x 2 - bentDG ψ Dv D2v x 2) =
              fun x ↦ bentDG ψ (fun y ↦ Dvn n y - Dv y) (fun y ↦ D2vn n y - D2v y) x 2 by
            ext x; simp [bentDG]; ring]
          exact (lpNorm_coord_le (hdiff_p n).2.2.1 2).trans (hdiff_p n).2.2.2.2.2.1)
        (by simpa only [mul_zero, add_zero] using
          (htD2v.const_mul (12 * ε)).add (htDv.const_mul (18 * M)))
    have ht_bF : Tendsto (fun n ↦ lpNorm (fun x ↦ bentF ψ (Dvn n) (D2vn n) x -
        bentF ψ Dv D2v x) (pQ q) μHs) atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ 6 * ε * lpNorm (fun x ↦ D2vn n x - D2v x) (pQ q) μHs +
          8 * M * lpNorm (fun x ↦ Dvn n x - Dv x) (pQ q) μHs)
        (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ by
          rw [show (fun x ↦ bentF ψ (Dvn n) (D2vn n) x - bentF ψ Dv D2v x) =
              bentF ψ (fun y ↦ Dvn n y - Dv y) (fun y ↦ D2vn n y - D2v y) by
            ext x; simp [bentF, bentDG]; ring]
          exact (hdiff_p n).2.2.2.2.2.2)
        (by simpa only [mul_zero, add_zero] using
          (htD2v.const_mul (6 * ε)).add (htDv.const_mul (8 * M)))
    have hp_n (n : ℕ) := bentPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip
      (seq n).2.2.2.2.2.1 (seq n).2.2.2.2.2.2 (seq n).2.2.2.1
    have hR1 := tendsto_integral_mul_cc_hs hq
      (gn := fun n x ↦ F x + bentF ψ (Dvn n) (D2vn n) x) (g := fun x ↦ F x + bentF ψ Dv D2v x)
      (fun n ↦ hF.add (hp_n n).2.2.2.1) (hF.add hFm)
      (ht_bF.congr fun n ↦ by congr 1; ext x; ring) hφ
    have hR2 := tendsto_integral_mul_cc_hs hq
      (gn := fun n x ↦ (DG x + bentDG ψ (Dvn n) (D2vn n) x) 2)
      (g := fun x ↦ (DG x + bentDG ψ Dv D2v x) 2)
      (fun n ↦ memLp_coord (hDG.add (hp_n n).2.2.1) 2) (memLp_coord (hDG.add hDGm) 2)
      (ht_bDG.congr fun n ↦ by congr 1; ext x; simp only [PiLp.add_apply]; ring) hφ
    have hR3 := tendsto_integral_mul_cc_hs hq
      (gn := fun n x ↦ G x + bentG ψ (Dvn n) x) (g := fun x ↦ G x + bentG ψ Dv x)
      (fun n ↦ hG.add (hp_n n).2.1) (hG.add hGm)
      (ht_bG.congr fun n ↦ by congr 1; ext x; ring) (hφ.partialDerivReal 2)
    have hlimR : Tendsto (fun n ↦ ∫ x in halfSpace3,
        ((F x + bentF ψ (Dvn n) (D2vn n) x) * (φ x : ℂ) +
          (DG x + bentDG ψ (Dvn n) (D2vn n) x) 2 * (φ x : ℂ) +
          (G x + bentG ψ (Dvn n) x) * (partialDerivReal 2 φ x : ℂ))) atTop
        (𝓝 (∫ x in halfSpace3, ((F x + bentF ψ Dv D2v x) * (φ x : ℂ) +
          (DG x + bentDG ψ Dv D2v x) 2 * (φ x : ℂ) +
          (G x + bentG ψ Dv x) * (partialDerivReal 2 φ x : ℂ)))) := by
      refine ((hR1.add hR2).add hR3).congr' (Eventually.of_forall fun n ↦ ?_) |>.trans
        (congrArg 𝓝 ?_).le
      · have i1 := (integrable_mul_cc_hs hq (u := fun x ↦ F x + bentF ψ (Dvn n) (D2vn n) x)
          (hF.add (hp_n n).2.2.2.1) hφ).1
        have i2 := (integrable_mul_cc_hs hq
          (u := fun x ↦ (DG x + bentDG ψ (Dvn n) (D2vn n) x) 2)
          (memLp_coord (hDG.add (hp_n n).2.2.1) 2) hφ).1
        have i3 := (integrable_mul_cc_hs hq (u := fun x ↦ G x + bentG ψ (Dvn n) x)
          (hG.add (hp_n n).2.1) (hφ.partialDerivReal 2)).1
        rw [← integral_add i1 i2, ← integral_add (f := fun x ↦
          (F x + bentF ψ (Dvn n) (D2vn n) x) * (φ x : ℂ) +
            (DG x + bentDG ψ (Dvn n) (D2vn n) x) 2 * (φ x : ℂ)) (i1.add i2) i3]
      · have i1 := (integrable_mul_cc_hs hq (u := fun x ↦ F x + bentF ψ Dv D2v x)
          (hF.add hFm) hφ).1
        have i2 := (integrable_mul_cc_hs hq (u := fun x ↦ (DG x + bentDG ψ Dv D2v x) 2)
          (memLp_coord (hDG.add hDGm) 2) hφ).1
        have i3 := (integrable_mul_cc_hs hq (u := fun x ↦ G x + bentG ψ Dv x)
          (hG.add hGm) (hφ.partialDerivReal 2)).1
        rw [← integral_add i1 i2, ← integral_add (f := fun x ↦
          (F x + bentF ψ Dv D2v x) * (φ x : ℂ) +
            (DG x + bentDG ψ Dv D2v x) 2 * (φ x : ℂ)) (i1.add i2) i3]
    exact tendsto_nhds_unique hlimL (hlimR.congr fun n ↦ (hsol_n n).2.2 φ hφ |>.symm)
  have hsol_bent := (isBentHalfSpaceNeumann_iff_flat hq hε hε1 hM hDψ_bd hDψ_lip hF hG hDG mv
    mDv mD2v hwdG hwd_v hwd_2).mpr hsol_flat
  have hbd_lim : N v Dv D2v ≤ 2 * R₀ := by
    have htele (n : ℕ) : N (vn n) (Dvn n) (D2vn n) ≤ 2 * R₀ := by
      have hsum : N (vn n) (Dvn n) (D2vn n) ≤ ∑ j ∈ Finset.range n, R₀ * (1 / 2 : ℝ) ^ j := by
        induction n with
        | zero => simp [N, vn, Dvn, D2vn, seq, s0, lpNorm]
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have htri {E : Type} [NormedAddCommGroup E] {f g : Euclid3 → E}
              (hf : MemLp f (pQ q) μHs) (hg : MemLp g (pQ q) μHs) :
              lpNorm g (pQ q) μHs ≤ lpNorm f (pQ q) μHs +
                lpNorm (fun x ↦ g x - f x) (pQ q) μHs := by
            have h1 := lpNorm_add_le' hp1 (f := f) (g := fun x ↦ g x - f x) hf (hg.sub hf)
            rwa [show (fun x ↦ f x + (g x - f x)) = g from funext fun x ↦ add_sub_cancel _ _]
              at h1
          have s1 := mul_le_mul_of_nonneg_left
            (htri (seq m).2.2.2.2.1 (seq (m + 1)).2.2.2.2.1) hlam.le
          have s2 := mul_le_mul_of_nonneg_left
            (htri (seq m).2.2.2.2.2.1 (seq (m + 1)).2.2.2.2.2.1) (Real.sqrt_nonneg lam)
          have s3 := htri (seq m).2.2.2.2.2.2 (seq (m + 1)).2.2.2.2.2.2
          have hg := hgeom m; simp only [N] at ih hg ⊢; linarith
      refine hsum.trans ?_
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have h1 : ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) ≤ 2 := by
        rw [show ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ n by ring]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith
      linarith [mul_le_mul_of_nonneg_left h1 hR₀_nn]
    exact le_of_tendsto (((htnv.const_mul lam).add (htnDv.const_mul (Real.sqrt lam))).add htnD2v)
      (Eventually.of_forall htele)
  exact ⟨vn, Dvn, D2vn, v, Dv, D2v, rfl, rfl, rfl, hsol_n,
    fun n ↦ ⟨(seq n).2.2.2.2.1, (seq n).2.2.2.2.2.1, (seq n).2.2.2.2.2.2⟩,
    fun n ↦ ⟨(seq n).2.1, (seq n).2.2.2.1⟩,
    htv, htDv, htD2v, hwd_v, hwd_2, hwd_v2, mv, mDv, mD2v,
    hsol_bent, by simpa only [N, R₀, mul_assoc] using hbd_lim⟩

/-- **Bent half-space Neumann resolvent $W^{2,q}$ existence** for small slope $\varepsilon$ and
sufficiently large $\lambda \ge \lambda_0(q, M)$. -/
theorem exists_bentHalfSpace_neumann_resolvent {q : ℝ} (hq : 1 < q) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (M : ℝ), 0 < M → ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (ψ : Euc2 → ℝ), ContDiff ℝ 1 ψ →
        (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε₀) →
        (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖) →
        ∀ (lam : ℝ), lam₀ ≤ lam →
          ∀ (F G : Euclid3 → ℂ) (DG : Euclid3 → Vec3C),
            MemLp F (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp DG (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            HasWeakGradScalarOn halfSpace3 G DG →
            ∃ (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
              HasWeakGradScalarOn halfSpace3 v Dv ∧
              HasWeakSpatialGradVec halfSpace3 Dv D2v ∧
              (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
                (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l))) ∧
              MemLp v (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
              MemLp Dv (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
              MemLp D2v (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
              IsBentHalfSpaceNeumann ψ lam F G DG v Dv ∧
              lam * lpNorm v (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                Real.sqrt lam * lpNorm Dv (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                lpNorm D2v (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
                C * (lpNorm F (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                  Real.sqrt lam * lpNorm G (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                  lpNorm DG (ENNReal.ofReal q) (volume.restrict halfSpace3)) := by
  obtain ⟨C_hs, hC_pos, hsolve⟩ := exists_halfSpace_neumann_resolvent hq
  let ε₀ : ℝ := min 1 (1 / (72 * C_hs))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  refine ⟨ε₀, 2 * C_hs, hε₀, by positivity, fun M hM ↦ ⟨(104 * C_hs * M) ^ 2 + 1, by positivity,
    fun ψ _ hDψ_bd hDψ_lip lam hlam F G DG hF hG hDG hwdG ↦ ?_⟩⟩
  obtain ⟨_, _, _, v, Dv, D2v, _, _, _, _, _, _, _, _, _, h1, h2, h3, m1, m2, m3, hsol, hbd⟩ :=
    bentHalfSpace_picard_core hq hC_pos hsolve hε₀ le_rfl hM hlam hDψ_bd hDψ_lip hF hG hDG hwdG
  exact ⟨v, Dv, D2v, h1, h2, h3, m1, m2, m3, hsol, hbd⟩

private lemma integrable_bent_lhs {q ε M : ℝ} (hq : 1 < q) (hε : 0 < ε) (hM : 0 < M)
    {ψ : Euc2 → ℝ} (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    (lam : ℝ) {u : Euclid3 → ℂ} {Du : Euclid3 → Vec3C}
    (hu : MemLp u (pQ q) μHs) (hDu : MemLp Du (pQ q) μHs)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    Integrable (fun x ↦ (lam : ℂ) * u x * (φ x : ℂ) +
      ∑ k : Fin 3, Du x k * (partialDerivReal k φ x : ℂ) +
      ∑ j : Fin 3, ∑ k : Fin 3,
        (bentCoeff ψ j k x : ℂ) * Du x k * (partialDerivReal j φ x : ℂ)) μHs := by
  refine (((integrable_mul_cc_hs hq (hu.const_mul (lam : ℂ)) hφ).1).add
    (integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_mul_cc_hs hq (memLp_coord hDu k) (hφ.partialDerivReal k)).1)).add
    (integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ ?_)
  obtain ⟨B, hB, hc, hbd⟩ := bentCoeff_bound hε hM hDψ_bd hDψ_lip j k
  exact (integrable_mul_cc_hs hq (lpNorm_mul_le_const hB hc.aestronglyMeasurable
    (Eventually.of_forall hbd) (memLp_coord hDu k)).1 (hφ.partialDerivReal j)).1

private lemma isBentHalfSpaceNeumann_sub_zero {q ε M : ℝ} (hq : 1 < q) (hε : 0 < ε) (hM : 0 < M)
    {ψ : Euc2 → ℝ} (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {lam : ℝ} {F G v₁ v₂ : Euclid3 → ℂ} {DG Dv₁ Dv₂ : Euclid3 → Vec3C}
    (hv₁ : MemLp v₁ (pQ q) μHs) (hDv₁ : MemLp Dv₁ (pQ q) μHs)
    (hv₂ : MemLp v₂ (pQ q) μHs) (hDv₂ : MemLp Dv₂ (pQ q) μHs)
    (h1 : IsBentHalfSpaceNeumann ψ lam F G DG v₁ Dv₁)
    (h2 : IsBentHalfSpaceNeumann ψ lam F G DG v₂ Dv₂) :
    IsBentHalfSpaceNeumann ψ lam 0 0 0 (fun x ↦ v₁ x - v₂ x) (fun x ↦ Dv₁ x - Dv₂ x) := by
  refine ⟨fun k ↦ (h1.1 k).sub (h2.1 k),
    fun k ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩,
    fun φ hφ ↦ ?_⟩
  have hsub := integral_sub (integrable_bent_lhs hq hε hM hDψ_bd hDψ_lip lam hv₁ hDv₁ hφ)
    (integrable_bent_lhs hq hε hM hDψ_bd hDψ_lip lam hv₂ hDv₂ hφ)
  rw [h1.2.2 φ hφ, h2.2.2 φ hφ, sub_self] at hsub
  simpa only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, add_zero, integral_zero] using
    (integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Fin.sum_univ_three, PiLp.sub_apply]; ring)).trans hsub

private lemma ae_eq_of_lpNorm_tendsto_hs {E : Type*} [NormedAddCommGroup E] {p r : ℝ}
    (hp : 1 < p) (hr : 1 < r) {un wn : ℕ → Euclid3 → E} {u w : Euclid3 → E}
    (hum : ∀ n, MemLp (un n) (pQ p) μHs) (hwm : ∀ n, MemLp (wn n) (pQ r) μHs)
    (hu : MemLp u (pQ p) μHs) (hw : MemLp w (pQ r) μHs) (heq : ∀ n, un n =ᵐ[μHs] wn n)
    (htu : Tendsto (fun n ↦ lpNorm (fun x ↦ un n x - u x) (pQ p) μHs) atTop (𝓝 0))
    (htw : Tendsto (fun n ↦ lpNorm (fun x ↦ wn n x - w x) (pQ r) μHs) atTop (𝓝 0)) :
    u =ᵐ[μHs] w := by
  have ht_m {s : ℝ} (hs : 1 < s) {gn : ℕ → Euclid3 → E} {g : Euclid3 → E}
      (hg : ∀ n, MemLp (gn n) (pQ s) μHs) (hgm : MemLp g (pQ s) μHs)
      (hl : Tendsto (fun n ↦ lpNorm (fun x ↦ gn n x - g x) (pQ s) μHs) atTop (𝓝 0)) :
      TendstoInMeasure μHs gn atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := pQ s)
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (((ENNReal.continuous_ofReal.tendsto 0).comp hl).congr (fun n ↦ by
        change ENNReal.ofReal (eLpNorm (gn n - g) (pQ s) μHs).toReal = eLpNorm (gn n - g) (pQ s) μHs
        exact ENNReal.ofReal_toReal ((hg n).sub hgm).eLpNorm_ne_top) |>.trans
        (by rw [ENNReal.ofReal_zero]))
  obtain ⟨φ, hφ, hφ_ae⟩ := (ht_m hp hum hu htu).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hψ_ae⟩ := ((ht_m hr hwm hw htw).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr heq, hφ_ae, hψ_ae] with x hEq h1 h2
  exact tendsto_nhds_unique (h1.comp hψ.tendsto_atTop)
    (h2.congr fun k ↦ (hEq (φ (ψ k))).symm)

/-- **Bent half-space Neumann $W^{2,p} \to W^{2,r}$ compatibility / regularity transfer**: if data
lie in both $L^p \times W^{1,p}$ and $L^r \times W^{1,r}$, any $W^{2,p}$ solution automatically
lies in $W^{2,r}(\mathbb{R}^3_+)$ for small slope and large $\lambda$. -/
theorem exists_bentHalfSpace_neumann_compat {p r : ℝ} (hp : 1 < p) (hr : 1 < r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (M : ℝ), 0 < M → ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (ψ : Euc2 → ℝ), ContDiff ℝ 1 ψ →
        (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε₀) →
        (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖) →
        ∀ (lam : ℝ), lam₀ ≤ lam →
          ∀ (F G : Euclid3 → ℂ) (DG : Euclid3 → Vec3C)
            (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
            MemLp F (ENNReal.ofReal p) (volume.restrict halfSpace3) →
            MemLp G (ENNReal.ofReal p) (volume.restrict halfSpace3) →
            MemLp DG (ENNReal.ofReal p) (volume.restrict halfSpace3) →
            MemLp F (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            MemLp G (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            MemLp DG (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            MemLp v (ENNReal.ofReal p) (volume.restrict halfSpace3) →
            MemLp Dv (ENNReal.ofReal p) (volume.restrict halfSpace3) →
            MemLp D2v (ENNReal.ofReal p) (volume.restrict halfSpace3) →
            HasWeakSpatialGradVec halfSpace3 Dv D2v →
            (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
              (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l))) →
            IsBentHalfSpaceNeumann ψ lam F G DG v Dv →
            MemLp v (ENNReal.ofReal r) (volume.restrict halfSpace3) ∧
              MemLp Dv (ENNReal.ofReal r) (volume.restrict halfSpace3) ∧
              MemLp D2v (ENNReal.ofReal r) (volume.restrict halfSpace3) := by
  obtain ⟨Cp, hCp, hsolve_p⟩ := exists_halfSpace_neumann_resolvent hp
  obtain ⟨Cp', hCp', hap_p⟩ := exists_halfSpace_neumann_apriori hp
  obtain ⟨Cr, hCr, hsolve_r⟩ := exists_halfSpace_neumann_resolvent hr
  let Cmax : ℝ := max (max Cp Cp') Cr
  have hCmax : 0 < Cmax := lt_of_lt_of_le hCp ((le_max_left _ _).trans (le_max_left _ _))
  let ε₀ : ℝ := min 1 (1 / (72 * Cmax))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  have hεle {C : ℝ} (hC : 0 < C) (hCm : C ≤ Cmax) : ε₀ ≤ min 1 (1 / (72 * C)) :=
    min_le_min le_rfl (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hCm (by norm_num)))
  have hlamle {C M lam : ℝ} (hC : 0 < C) (hM : 0 < M) (hCm : C ≤ Cmax)
      (hlam : (104 * Cmax * M) ^ 2 + 1 ≤ lam) : (104 * C * M) ^ 2 + 1 ≤ lam :=
    (add_le_add_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm (by norm_num : (0 : ℝ) ≤ 104))
        hM.le) 2) 1).trans hlam
  refine ⟨ε₀, hε₀, fun M hM ↦ ⟨(104 * Cmax * M) ^ 2 + 1, by positivity,
    fun ψ _ hDψ_bd hDψ_lip lam hlam F G DG v Dv D2v hFp hGp hDGp hFr hGr hDGr hv hDv hD2v
      hwd2 hwd_v2 hsol ↦ ?_⟩⟩
  have hCp_le : Cp ≤ Cmax := (le_max_left _ _).trans (le_max_left _ _)
  have hCp'_le : Cp' ≤ Cmax := (le_max_right _ _).trans (le_max_left _ _)
  have hCr_le : Cr ≤ Cmax := le_max_right _ _
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  obtain ⟨vnp, Dvnp, D2vnp, vp, Dvp, D2vp, hp0, hDp0, hD2p0, hsol_np, hmp_n, hwdp_n,
      htvp, htDvp, htD2vp, _, hwd2_vp, hwd_v2p, mvp, mDvp, mD2vp, hsol_p, _⟩ :=
    bentHalfSpace_picard_core hp hCp hsolve_p hε₀ (hεle hCp hCp_le) hM
      (hlamle hCp hM hCp_le hlam) hDψ_bd hDψ_lip hFp hGp hDGp hsol.2.1
  obtain ⟨vnr, Dvnr, D2vnr, vr, Dvr, D2vr, hr0, hDr0, hD2r0, hsol_nr, hmr_n, hwdr_n,
      htvr, htDvr, htD2vr, _, _, _, mvr, mDvr, mD2vr, _, _⟩ :=
    bentHalfSpace_picard_core hr hCr hsolve_r hε₀ (hεle hCr hCr_le) hM
      (hlamle hCr hM hCr_le hlam) hDψ_bd hDψ_lip hFr hGr hDGr hsol.2.1
  have hae_n (n : ℕ) : vnp n =ᵐ[μHs] vnr n ∧ Dvnp n =ᵐ[μHs] Dvnr n ∧
      D2vnp n =ᵐ[μHs] D2vnr n := by
    induction n with
    | zero => simp [hp0, hDp0, hD2p0, hr0, hDr0, hD2r0]
    | succ n ih =>
      obtain ⟨_, hDv_eq, hD2v_eq⟩ := ih
      have hsol_p' : IsHalfSpaceNeumannResolvent lam
          (fun x ↦ F x + bentF ψ (Dvnr n) (D2vnr n) x)
          (fun x ↦ G x + bentG ψ (Dvnr n) x)
          (fun x ↦ DG x + bentDG ψ (Dvnr n) (D2vnr n) x) (vnp (n + 1)) (Dvnp (n + 1)) := by
        refine ⟨(hsol_np n).1, (hsol_nr n).2.1, fun φ hφ ↦ (hsol_np n).2.2 φ hφ |>.trans ?_⟩
        refine integral_congr_ae ?_
        filter_upwards [hDv_eq, hD2v_eq] with x h1 h2
        simp only [bentF, bentG, bentDG, PiLp.add_apply, h1, h2]
      obtain ⟨hv1, hDv1⟩ := halfSpaceNeumann_compat hp hr hlam_pos (hmp_n (n + 1)).1
        (hmp_n (n + 1)).2.1 (hmr_n (n + 1)).1 (hmr_n (n + 1)).2.1 hsol_p' (hsol_nr n)
      refine ⟨hv1, hDv1, ?_⟩
      have hc (k l : Fin 3) := (((hwdp_n (n + 1)).2 k l).congr_ae
        (hDv1.mono fun x hx ↦ congrArg (fun w : Vec3C ↦ w k) hx) EventuallyEq.rfl).ae_eq
        isOpen_halfSpace3 ((hwdr_n (n + 1)).2 k l)
      exact (ae_all_iff.mpr fun p : Fin 3 × Fin 3 ↦ hc p.1 p.2).mono fun x hx ↦ by
        ext p; exact hx p
  have hvpr := ae_eq_of_lpNorm_tendsto_hs hp hr (fun n ↦ (hmp_n n).1) (fun n ↦ (hmr_n n).1)
    mvp mvr (fun n ↦ (hae_n n).1) htvp htvr
  have hDvpr := ae_eq_of_lpNorm_tendsto_hs hp hr (fun n ↦ (hmp_n n).2.1) (fun n ↦ (hmr_n n).2.1)
    mDvp mDvr (fun n ↦ (hae_n n).2.1) htDvp htDvr
  have hD2vpr := ae_eq_of_lpNorm_tendsto_hs hp hr (fun n ↦ (hmp_n n).2.2) (fun n ↦ (hmr_n n).2.2)
    mD2vp mD2vr (fun n ↦ (hae_n n).2.2) htD2vp htD2vr
  have hbd0 := bent_apriori_core hp hCp' hap_p hε₀ (hεle hCp' hCp'_le) hM
    (hlamle hCp' hM hCp'_le hlam) hDψ_bd hDψ_lip MemLp.zero MemLp.zero MemLp.zero
    (hv.sub mvp) (hDv.sub mDvp) (hD2v.sub mD2vp) (hwd2.sub hwd2_vp)
    (fun k l ↦ (hwd_v2 k l).sub (hwd_v2p k l))
    (isBentHalfSpaceNeumann_sub_zero hp hε₀ hM hDψ_bd hDψ_lip hv hDv mvp mDvp hsol hsol_p)
  simp only [lpNorm, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] at hbd0
  have hzero {E : Type} [NormedAddCommGroup E] {f : Euclid3 → E} (hf : MemLp f (pQ p) μHs)
      (h0 : lpNorm f (pQ p) μHs = 0) : f =ᵐ[μHs] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (by linarith)).ne').mp
      ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hf.eLpNorm_ne_top)
  have hnn1 : 0 ≤ (eLpNorm (v - vp) (pQ p) μHs).toReal := ENNReal.toReal_nonneg
  have hnn2 : 0 ≤ (eLpNorm (Dv - Dvp) (pQ p) μHs).toReal := ENNReal.toReal_nonneg
  have hnn3 : 0 ≤ (eLpNorm (D2v - D2vp) (pQ p) μHs).toReal := ENNReal.toReal_nonneg
  have hv_eq : v =ᵐ[μHs] vp := (hzero (E := ℂ) (hv.sub mvp) (by
    change (eLpNorm (v - vp) (pQ p) μHs).toReal = 0
    nlinarith [hlam_pos, Real.sqrt_pos.mpr hlam_pos])).mono fun _ hx ↦ sub_eq_zero.mp hx
  have hDv_eq : Dv =ᵐ[μHs] Dvp := (hzero (E := Vec3C) (hDv.sub mDvp) (by
    change (eLpNorm (Dv - Dvp) (pQ p) μHs).toReal = 0
    nlinarith [hlam_pos, Real.sqrt_pos.mpr hlam_pos])).mono fun _ hx ↦ sub_eq_zero.mp hx
  have hD2v_eq : D2v =ᵐ[μHs] D2vp := (hzero (E := Mat3C) (hD2v.sub mD2vp) (by
    change (eLpNorm (D2v - D2vp) (pQ p) μHs).toReal = 0
    nlinarith [hlam_pos, Real.sqrt_pos.mpr hlam_pos])).mono fun _ hx ↦ sub_eq_zero.mp hx
  exact ⟨mvr.ae_eq (hv_eq.trans hvpr).symm, mDvr.ae_eq (hDv_eq.trans hDvpr).symm,
    mD2vr.ae_eq (hD2v_eq.trans hD2vpr).symm⟩
end BentSolver
end TauCeti.PDE
end
end
