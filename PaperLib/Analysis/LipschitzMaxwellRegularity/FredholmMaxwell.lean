module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.MaxwellGraph
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Complex Sesquilinear Lax--Milgram, Divergence-Free Maxwell Space, and Fredholm Well-Posedness

This module develops self-contained complex sesquilinear Lax--Milgram invertibility and
Riesz--Schauder Fredholm solvability on complete complex Hilbert spaces, constructs the closed
$\varepsilon$-divergence-free Maxwell Hilbert subspace $\mathbf{X}_{N,0}(\Omega, \varepsilon)$,
and proves coercive-plus-compact Fredholm well-posedness and a priori stability of the indefinite
time-harmonic Maxwell sesquilinear form away from cavity resonances.

## Main declarations

* `MeasureTheory.IsCoerciveSesquilinearForm`,
  `MeasureTheory.IsCoerciveSesquilinearForm.continuousLinearEquivOfBilin`,
  `MeasureTheory.isCoerciveSesquilinearForm_innerSL`,
  `MeasureTheory.not_isCoerciveSesquilinearForm_zero`:
  complex sesquilinear coercivity predicate, complex Hilbert-space Lax--Milgram isomorphism, and
  positive and negative witnesses.
* `MeasureTheory.h0CurlEpsDivZeroSubmodule`, `MeasureTheory.isClosed_h0CurlEpsDivZeroSubmodule`,
  `MeasureTheory.instCompleteSpaceH0CurlEpsDivZeroSubmodule`,
  `MeasureTheory.h0CurlEpsDivZeroToFullCLM`, `MeasureTheory.h0CurlEpsDivZeroFieldCLM`,
  `MeasureTheory.h0CurlEpsDivZeroCurlCLM`:
  closed complete $\varepsilon$-divergence-free Maxwell Hilbert submodule and its continuous
  inclusion, field, and curl projections.
* `MeasureTheory.weightedProjPairingForm`, `MeasureTheory.maxwellCoercivePlusForm`,
  `MeasureTheory.maxwellSesquilinearForm`, `MeasureTheory.IsWellPosedMaxwellSesquilinearForm`,
  `MeasureTheory.maxwellCompactMassOp`:
  weighted $L^2(\Omega)$ sesquilinear pairings, shifted coercive and indefinite time-harmonic
  Maxwell forms, variational well-posedness predicate, and Riesz compact mass operator.
* `MeasureTheory.isCoerciveSesquilinearForm_maxwellCoercivePlusForm`,
  `MeasureTheory.isCompactOperator_maxwellCompactMassOp`,
  `MeasureTheory.isWellPosedMaxwellSesquilinearForm_of_compact`,
  `MeasureTheory.existsUnique_maxwell_divFree_and_stability`,
  `MeasureTheory.existsUnique_maxwell_divFree_of_L2_source`,
  `MeasureTheory.isWellPosedMaxwellSesquilinearForm_innerSL`,
  `MeasureTheory.not_isWellPosedMaxwellSesquilinearForm_of_resonant`,
  `MeasureTheory.not_isWellPosedMaxwellSesquilinearForm_zero`:
  uniform coercivity of the shifted form, compactness of the mass operator, Riesz--Schauder
  well-posedness and stability away from Maxwell eigenvalues (including $L^2$ current sources),
  positive inner-product witness, and resonance and zero-form sharpness counterexamples.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.Analysis.LipschitzMaxwellRegularity

section ComplexLaxMilgramAndFredholm

open InnerProductSpace
open scoped InnerProductSpace NNReal

/-- Coercivity of a continuous sesquilinear form $B : H \to_{L^\star} H \to_L \mathbb{C}$ on a
complex normed space $H$ with constant $\alpha > 0$: $\alpha \|u\|^2 \le \mathrm{Re}\,B(u, u)$
for every $u \in H$. -/
def IsCoerciveSesquilinearForm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L⋆[ℂ] H →L[ℂ] ℂ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ RCLike.re (B u u)

@[simp, grind =] lemma isCoerciveSesquilinearForm_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ} :
    IsCoerciveSesquilinearForm B α ↔
      0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ RCLike.re (B u u) := Iff.rfl

section ComplexLaxMilgramHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ}

private lemma antilipschitz_of_isCoerciveSesquilinearForm
    (hB : IsCoerciveSesquilinearForm B α) :
    AntilipschitzWith α⁻¹.toNNReal (continuousLinearMapOfBilin B) := by
  refine ContinuousLinearMap.antilipschitz_of_bound (continuousLinearMapOfBilin B) fun u ↦ ?_
  have hinv : 0 < α⁻¹ := inv_pos.mpr hB.1
  rw [Real.coe_toNNReal _ hinv.le, ← inv_mul_le_iff₀ hinv, inv_inv]
  by_cases hu : 0 < ‖u‖
  · have h1 : α * ‖u‖ ^ 2 ≤ RCLike.re ⟪continuousLinearMapOfBilin B u, u⟫_ℂ := by
      rw [continuousLinearMapOfBilin_apply]; exact hB.2 u
    have h2 : RCLike.re ⟪continuousLinearMapOfBilin B u, u⟫_ℂ ≤
        ‖continuousLinearMapOfBilin B u‖ * ‖u‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ u)
    nlinarith
  · have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hu) (norm_nonneg u))
    simp [hu0]

/-- Kernel triviality of the Riesz operator `continuousLinearMapOfBilin B` associated to a coercive
sesquilinear form `B` on a complete complex Hilbert space. -/
theorem IsCoerciveSesquilinearForm.ker_eq_bot (hB : IsCoerciveSesquilinearForm B α) :
    LinearMap.ker (continuousLinearMapOfBilin B : H →ₗ[ℂ] H) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (antilipschitz_of_isCoerciveSesquilinearForm hB).injective

/-- Surjectivity of the Riesz operator `continuousLinearMapOfBilin B` associated to a coercive
sesquilinear form `B` on a complete complex Hilbert space. -/
theorem IsCoerciveSesquilinearForm.range_eq_top (hB : IsCoerciveSesquilinearForm B α) :
    LinearMap.range (continuousLinearMapOfBilin B : H →ₗ[ℂ] H) = ⊤ := by
  have hclosed :
      IsClosed (LinearMap.range (continuousLinearMapOfBilin B : H →ₗ[ℂ] H) : Set H) :=
    (antilipschitz_of_isCoerciveSesquilinearForm hB).isClosed_range
      (continuousLinearMapOfBilin B).uniformContinuous
  have := hclosed.completeSpace_coe
  rw [← (LinearMap.range (continuousLinearMapOfBilin B : H →ₗ[ℂ] H)).orthogonal_orthogonal,
    Submodule.eq_top_iff']
  intro v w hw
  have hw0 : w = 0 := by
    have hle : α * ‖w‖ ^ 2 ≤ 0 := by
      calc α * ‖w‖ ^ 2 ≤ RCLike.re (B w w) := hB.2 w
        _ = RCLike.re ⟪continuousLinearMapOfBilin B w, w⟫_ℂ := by
            rw [continuousLinearMapOfBilin_apply]
        _ = 0 := by rw [hw (continuousLinearMapOfBilin B w) ⟨w, rfl⟩, map_zero]
    have hsq : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hB.1
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  rw [hw0, inner_zero_left]

/-- Complex Lax--Milgram theorem: every coercive continuous sesquilinear form on a complete complex
Hilbert space $H$ is represented via Riesz duality by a continuous linear equivalence
$H \simeq_L H$. -/
noncomputable def IsCoerciveSesquilinearForm.continuousLinearEquivOfBilin
    (hB : IsCoerciveSesquilinearForm B α) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofBijective (continuousLinearMapOfBilin B) hB.ker_eq_bot hB.range_eq_top

lemma IsCoerciveSesquilinearForm.continuousLinearEquivOfBilin_def
    (hB : IsCoerciveSesquilinearForm B α) :
    (hB.continuousLinearEquivOfBilin : H →L[ℂ] H) = continuousLinearMapOfBilin B :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

@[simp, grind =] lemma IsCoerciveSesquilinearForm.continuousLinearEquivOfBilin_apply
    (hB : IsCoerciveSesquilinearForm B α) (u : H) :
    hB.continuousLinearEquivOfBilin u = continuousLinearMapOfBilin B u := rfl

lemma IsCoerciveSesquilinearForm.inner_continuousLinearEquivOfBilin
    (hB : IsCoerciveSesquilinearForm B α) (u v : H) :
    ⟪hB.continuousLinearEquivOfBilin u, v⟫_ℂ = B u v :=
  continuousLinearMapOfBilin_apply B u v

end ComplexLaxMilgramHilbert

/-- Positive witness: the Hermitian inner product form on any complex inner product space is
coercive with constant $1$. -/
theorem isCoerciveSesquilinearForm_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    IsCoerciveSesquilinearForm (innerSL ℂ (E := H)) 1 := by
  refine ⟨zero_lt_one, fun u ↦ ?_⟩
  rw [one_mul, innerSL_apply_apply, inner_self_eq_norm_sq]

/-- Negative witness: the zero sesquilinear form on any nontrivial complex normed space is not
coercive for any constant $\alpha \in \mathbb{R}$. -/
theorem not_isCoerciveSesquilinearForm_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [Nontrivial H] (α : ℝ) :
    ¬ IsCoerciveSesquilinearForm (0 : H →L⋆[ℂ] H →L[ℂ] ℂ) α := by
  rintro ⟨hα, hle⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have h1 := hle u
  simp only [zero_apply, map_zero] at h1
  have hpos : 0 < α * ‖u‖ ^ 2 := mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hu))
  linarith

/-- Complex Riesz--Schauder Fredholm helper: an injective perturbation of a continuous linear
equivalence by a compact operator on a complex Banach space is a continuous linear equivalence. -/
private noncomputable def continuousLinearEquivOfEquivAddCompact {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {A₁ : H ≃L[ℂ] H} {K : H →L[ℂ] H} (hK : IsCompactOperator K)
    (hinj : Function.Injective ((A₁ : H →L[ℂ] H) + K)) : H ≃L[ℂ] H := by
  let K' : H →L[ℂ] H := -((A₁.symm : H →L[ℂ] H).comp K)
  have hK' : IsCompactOperator K' := (hK.clm_comp (A₁.symm : H →L[ℂ] H)).neg
  have hnot_eig : ¬ Module.End.HasEigenvalue (K' : Module.End ℂ H) (1 : ℂ) := by
    intro heig
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hv_eq : K' v = v := by
      simpa using hv.apply_eq_smul
    have hsum : ((A₁ : H →L[ℂ] H) + K) v = 0 := by
      have hneg : -A₁.symm (K v) = v := hv_eq
      have hkv : K v = -(A₁ v) := by
        have h1 := congrArg A₁ hneg
        rw [map_neg, ContinuousLinearEquiv.apply_symm_apply] at h1
        exact neg_eq_iff_eq_neg.mp h1
      change A₁ v + K v = 0
      rw [hkv, add_neg_cancel]
    have hv0 : v = 0 := hinj (hsum.trans (map_zero _).symm)
    exact hv.2 hv0
  have hres : (1 : ℂ) ∈ resolventSet ℂ K' :=
    (hK'.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hnot_eig
  have hunit : IsUnit ((1 : H →L[ℂ] H) - K') := by
    simpa [spectrum.mem_resolventSet_iff] using hres
  have hbij_sub : Function.Bijective ((1 : H →L[ℂ] H) - K') :=
    ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  have hcomp : ⇑((A₁ : H →L[ℂ] H) + K) = ⇑A₁ ∘ ⇑((1 : H →L[ℂ] H) - K') := by
    ext x
    simp [K', map_add]
  have hbij : Function.Bijective ((A₁ : H →L[ℂ] H) + K) := by
    rw [hcomp]
    exact A₁.bijective.comp hbij_sub
  exact ContinuousLinearEquiv.ofBijective ((A₁ : H →L[ℂ] H) + K)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

private lemma continuousLinearEquivOfEquivAddCompact_apply {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {A₁ : H ≃L[ℂ] H} {K : H →L[ℂ] H} (hK : IsCompactOperator K)
    (hinj : Function.Injective ((A₁ : H →L[ℂ] H) + K)) (u : H) :
    continuousLinearEquivOfEquivAddCompact hK hinj u = ((A₁ : H →L[ℂ] H) + K) u :=
  rfl

end ComplexLaxMilgramAndFredholm

section DivFreeMaxwellSubmoduleAndForms

open Filter Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

/-- The closed $\varepsilon$-divergence-free Hilbert submodule
$\mathbf{X}_{N,0}(\Omega, \varepsilon) = \{(u, w, 0) \in \mathbf{X}_N(\Omega, \varepsilon)\}
\subseteq \mathrm{CurlEpsDivAmbient}\,\Omega$. -/
noncomputable def h0CurlEpsDivZeroSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    Submodule ℂ (CurlEpsDivAmbient Ω) where
  carrier := {T | T ∈ curlEpsDivH0Submodule hbdd hε ∧ T.ofLp.2 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, rfl⟩
  add_mem' {P Q} hP hQ := ⟨Submodule.add_mem _ hP.1 hQ.1, by
    change P.ofLp.2 + Q.ofLp.2 = 0
    rw [hP.2, hQ.2, add_zero]⟩
  smul_mem' c {P} hP := ⟨Submodule.smul_mem _ c hP.1, by
    change c • P.ofLp.2 = 0
    rw [hP.2, smul_zero]⟩

lemma h0CurlEpsDivZeroSubmodule_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    (h0CurlEpsDivZeroSubmodule hbdd hε : Set (CurlEpsDivAmbient Ω)) =
      {T | T ∈ curlEpsDivH0Submodule hbdd hε ∧ T.ofLp.2 = 0} := rfl

@[simp, grind =] lemma mem_h0CurlEpsDivZeroSubmodule_iff {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {ε : Euclid3 → ℝ}
    {hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)} {T : CurlEpsDivAmbient Ω} :
    T ∈ h0CurlEpsDivZeroSubmodule hbdd hε ↔
      T ∈ curlEpsDivH0Submodule hbdd hε ∧ T.ofLp.2 = 0 := Iff.rfl

/-- Norm-closedness of `h0CurlEpsDivZeroSubmodule` in `CurlEpsDivAmbient Ω`. -/
theorem isClosed_h0CurlEpsDivZeroSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    IsClosed (h0CurlEpsDivZeroSubmodule hbdd hε : Set (CurlEpsDivAmbient Ω)) := by
  have heq : (h0CurlEpsDivZeroSubmodule hbdd hε : Set (CurlEpsDivAmbient Ω)) =
      (curlEpsDivH0Submodule hbdd hε : Set (CurlEpsDivAmbient Ω)) ∩
        {T : CurlEpsDivAmbient Ω | T.ofLp.2 = 0} := rfl
  rw [heq]
  refine (isClosed_curlEpsDivH0Submodule hbdd hε).inter (isClosed_eq ?_ continuous_const)
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω)
    (Lp ℂ 2 (volume.restrict Ω))).continuous.snd

/-- Completeness of the $\varepsilon$-divergence-free Maxwell Hilbert space
`h0CurlEpsDivZeroSubmodule`. -/
instance instCompleteSpaceH0CurlEpsDivZeroSubmodule {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    CompleteSpace (h0CurlEpsDivZeroSubmodule hbdd hε) :=
  (isClosed_h0CurlEpsDivZeroSubmodule hbdd hε).completeSpace_coe

/-- Continuous $\mathbb{C}$-linear inclusion of `h0CurlEpsDivZeroSubmodule` into
`curlEpsDivH0Submodule`. -/
noncomputable def h0CurlEpsDivZeroToFullCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    h0CurlEpsDivZeroSubmodule hbdd hε →L[ℂ] curlEpsDivH0Submodule hbdd hε :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ ⟨U.1, U.2.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun U ↦ by simp)

lemma h0CurlEpsDivZeroToFullCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    (h0CurlEpsDivZeroToFullCLM hbdd hε :
        h0CurlEpsDivZeroSubmodule hbdd hε → curlEpsDivH0Submodule hbdd hε) =
      fun U ↦ ⟨U.1, U.2.1⟩ := rfl

@[simp, grind =] lemma h0CurlEpsDivZeroToFullCLM_apply {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (U : h0CurlEpsDivZeroSubmodule hbdd hε) :
    h0CurlEpsDivZeroToFullCLM hbdd hε U = ⟨U.1, U.2.1⟩ := rfl

/-- Continuous $\mathbb{C}$-linear field evaluation $(u, w, 0) \mapsto u \in L^2(\Omega;
\mathbb{C}^3)$ on `h0CurlEpsDivZeroSubmodule`. -/
noncomputable def h0CurlEpsDivZeroFieldCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    h0CurlEpsDivZeroSubmodule hbdd hε →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  (curlEpsDivToL2CLM hbdd hε).comp (h0CurlEpsDivZeroToFullCLM hbdd hε)

lemma h0CurlEpsDivZeroFieldCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    (h0CurlEpsDivZeroFieldCLM hbdd hε :
        h0CurlEpsDivZeroSubmodule hbdd hε → Lp Vec3C 2 (volume.restrict Ω)) =
      fun U ↦ U.1.ofLp.1 0 := by
  ext1 U
  rw [h0CurlEpsDivZeroFieldCLM, ContinuousLinearMap.comp_apply,
    h0CurlEpsDivZeroToFullCLM_apply, curlEpsDivToL2CLM_apply]

@[simp, grind =] lemma h0CurlEpsDivZeroFieldCLM_apply {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (U : h0CurlEpsDivZeroSubmodule hbdd hε) :
    h0CurlEpsDivZeroFieldCLM hbdd hε U = U.1.ofLp.1 0 := by
  rw [h0CurlEpsDivZeroFieldCLM, ContinuousLinearMap.comp_apply,
    h0CurlEpsDivZeroToFullCLM_apply, curlEpsDivToL2CLM_apply]

/-- Continuous $\mathbb{C}$-linear curl evaluation $(u, w, 0) \mapsto w \in L^2(\Omega;
\mathbb{C}^3)$ on `h0CurlEpsDivZeroSubmodule`. -/
noncomputable def h0CurlEpsDivZeroCurlCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    h0CurlEpsDivZeroSubmodule hbdd hε →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  ((PiLp.proj (p := 2) (𝕜 := ℂ)
      (β := fun _ : Fin 2 ↦ Lp Vec3C 2 (volume.restrict Ω)) 1).comp
    ((ContinuousLinearMap.fst ℂ (HCurlGraphAmbient Ω) (Lp ℂ 2 (volume.restrict Ω))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω)
        (Lp ℂ 2 (volume.restrict Ω))).toContinuousLinearMap)).comp
    (h0CurlEpsDivZeroSubmodule hbdd hε).subtypeL

lemma h0CurlEpsDivZeroCurlCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    (h0CurlEpsDivZeroCurlCLM hbdd hε :
        h0CurlEpsDivZeroSubmodule hbdd hε → Lp Vec3C 2 (volume.restrict Ω)) =
      fun U ↦ U.1.ofLp.1 1 := rfl

@[simp, grind =] lemma h0CurlEpsDivZeroCurlCLM_apply {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (U : h0CurlEpsDivZeroSubmodule hbdd hε) :
    h0CurlEpsDivZeroCurlCLM hbdd hε U = U.1.ofLp.1 1 := rfl

/-- Continuous sesquilinear form $(u, v) \mapsto \langle M_a (P u), P v \rangle_{L^2(\Omega)}$
induced by a real $L^\infty(\Omega)$ weight $a$ and a continuous $\mathbb{C}$-linear projection $P$
into $L^2(\Omega; \mathbb{C}^3)$. -/
noncomputable def weightedProjPairingForm {Ω : Set Euclid3} {a : Euclid3 → ℝ}
    (ha : MemLp (fun x ↦ (a x : ℂ)) ∞ (volume.restrict Ω))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω)) :
    H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪epsMulL2CLM ha (P u), P v⟫_ℂ
          map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun c v ↦ by rw [map_smul, inner_smul_right]; rfl }
      map_add' := fun u₁ u₂ ↦ by
        ext v; change ⟪epsMulL2CLM ha (P (u₁ + u₂)), P v⟫_ℂ = _
        rw [map_add, map_add, inner_add_left]; rfl
      map_smul' := fun c u ↦ by
        ext v; change ⟪epsMulL2CLM ha (P (c • u)), P v⟫_ℂ = _
        rw [map_smul, map_smul, inner_smul_left]; rfl }
    (‖epsMulL2CLM ha‖ * ‖P‖ * ‖P‖)
    (fun u v ↦ by
      calc ‖⟪epsMulL2CLM ha (P u), P v⟫_ℂ‖
        _ ≤ ‖epsMulL2CLM ha (P u)‖ * ‖P v‖ := norm_inner_le_norm _ _
        _ ≤ (‖epsMulL2CLM ha‖ * (‖P‖ * ‖u‖)) * (‖P‖ * ‖v‖) := by
            gcongr
            · exact ((epsMulL2CLM ha).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (P.le_opNorm u) (norm_nonneg _))
            · exact P.le_opNorm v
        _ = ‖epsMulL2CLM ha‖ * ‖P‖ * ‖P‖ * ‖u‖ * ‖v‖ := by ring)

lemma weightedProjPairingForm_def {Ω : Set Euclid3} {a : Euclid3 → ℝ}
    (ha : MemLp (fun x ↦ (a x : ℂ)) ∞ (volume.restrict Ω))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω)) :
    (fun u v : H ↦ weightedProjPairingForm ha P u v) =
      fun u v ↦ ⟪epsMulL2CLM ha (P u), P v⟫_ℂ := rfl

@[simp, grind =] lemma weightedProjPairingForm_apply {Ω : Set Euclid3} {a : Euclid3 → ℝ}
    (ha : MemLp (fun x ↦ (a x : ℂ)) ∞ (volume.restrict Ω))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω)) (u v : H) :
    weightedProjPairingForm ha P u v = ⟪epsMulL2CLM ha (P u), P v⟫_ℂ := rfl

/-- Shifted coercive Maxwell sesquilinear form
$a_+(U, V) = \langle M_{\mu_{\mathrm{inv}}} \Pi_{\mathrm{c}} U, \Pi_{\mathrm{c}} V
\rangle_{L^2(\Omega)} + \langle M_\varepsilon \Pi_{\mathrm{f}} U, \Pi_{\mathrm{f}} V
\rangle_{L^2(\Omega)}$ on `h0CurlEpsDivZeroSubmodule`. -/
noncomputable def maxwellCoercivePlusForm {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {μ_inv ε : Euclid3 → ℝ}
    (hμ : MemLp (fun x ↦ (μ_inv x : ℂ)) ∞ (volume.restrict Ω))
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    h0CurlEpsDivZeroSubmodule hbdd hε →L⋆[ℂ]
      h0CurlEpsDivZeroSubmodule hbdd hε →L[ℂ] ℂ :=
  weightedProjPairingForm hμ (h0CurlEpsDivZeroCurlCLM hbdd hε) +
    weightedProjPairingForm hε (h0CurlEpsDivZeroFieldCLM hbdd hε)

lemma maxwellCoercivePlusForm_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {μ_inv ε : Euclid3 → ℝ}
    (hμ : MemLp (fun x ↦ (μ_inv x : ℂ)) ∞ (volume.restrict Ω))
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    maxwellCoercivePlusForm hbdd hμ hε =
      weightedProjPairingForm hμ (h0CurlEpsDivZeroCurlCLM hbdd hε) +
        weightedProjPairingForm hε (h0CurlEpsDivZeroFieldCLM hbdd hε) := rfl

@[simp, grind =] lemma maxwellCoercivePlusForm_apply {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {μ_inv ε : Euclid3 → ℝ}
    (hμ : MemLp (fun x ↦ (μ_inv x : ℂ)) ∞ (volume.restrict Ω))
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (U V : h0CurlEpsDivZeroSubmodule hbdd hε) :
    maxwellCoercivePlusForm hbdd hμ hε U V =
      ⟪epsMulL2CLM hμ (h0CurlEpsDivZeroCurlCLM hbdd hε U),
        h0CurlEpsDivZeroCurlCLM hbdd hε V⟫_ℂ +
      ⟪epsMulL2CLM hε (h0CurlEpsDivZeroFieldCLM hbdd hε U),
        h0CurlEpsDivZeroFieldCLM hbdd hε V⟫_ℂ := by
  rw [maxwellCoercivePlusForm_def]; simp

/-- Indefinite time-harmonic Maxwell sesquilinear form
$a_k(U, V) = \langle M_{\mu_{\mathrm{inv}}} \Pi_{\mathrm{c}} U, \Pi_{\mathrm{c}} V
\rangle_{L^2(\Omega)} - k^2 \langle M_\varepsilon \Pi_{\mathrm{f}} U, \Pi_{\mathrm{f}} V
\rangle_{L^2(\Omega)}$ on `h0CurlEpsDivZeroSubmodule`. -/
noncomputable def maxwellSesquilinearForm {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {μ_inv ε : Euclid3 → ℝ}
    (hμ : MemLp (fun x ↦ (μ_inv x : ℂ)) ∞ (volume.restrict Ω))
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) (k : ℝ) :
    h0CurlEpsDivZeroSubmodule hbdd hε →L⋆[ℂ]
      h0CurlEpsDivZeroSubmodule hbdd hε →L[ℂ] ℂ :=
  weightedProjPairingForm hμ (h0CurlEpsDivZeroCurlCLM hbdd hε) -
    ((k : ℂ) ^ 2) • weightedProjPairingForm hε (h0CurlEpsDivZeroFieldCLM hbdd hε)

lemma maxwellSesquilinearForm_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {μ_inv ε : Euclid3 → ℝ}
    (hμ : MemLp (fun x ↦ (μ_inv x : ℂ)) ∞ (volume.restrict Ω))
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) (k : ℝ) :
    maxwellSesquilinearForm hbdd hμ hε k =
      weightedProjPairingForm hμ (h0CurlEpsDivZeroCurlCLM hbdd hε) -
        ((k : ℂ) ^ 2) • weightedProjPairingForm hε (h0CurlEpsDivZeroFieldCLM hbdd hε) := rfl

@[simp, grind =] lemma maxwellSesquilinearForm_apply {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {μ_inv ε : Euclid3 → ℝ}
    (hμ : MemLp (fun x ↦ (μ_inv x : ℂ)) ∞ (volume.restrict Ω))
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) (k : ℝ)
    (U V : h0CurlEpsDivZeroSubmodule hbdd hε) :
    maxwellSesquilinearForm hbdd hμ hε k U V =
      ⟪epsMulL2CLM hμ (h0CurlEpsDivZeroCurlCLM hbdd hε U),
        h0CurlEpsDivZeroCurlCLM hbdd hε V⟫_ℂ -
      ((k : ℂ) ^ 2) *
        ⟪epsMulL2CLM hε (h0CurlEpsDivZeroFieldCLM hbdd hε U),
          h0CurlEpsDivZeroFieldCLM hbdd hε V⟫_ℂ := by
  rw [maxwellSesquilinearForm_def]; simp

/-- Unique solvability and uniform continuous dual stability of a continuous sesquilinear form
$B : H \to_{L^\star} H \to_L \mathbb{C}$ on a complex normed space $H$. -/
def IsWellPosedMaxwellSesquilinearForm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L⋆[ℂ] H →L[ℂ] ℂ) : Prop :=
  ∃ C_stab : ℝ, 0 < C_stab ∧
    ∀ ℓ : H →L[ℂ] ℂ,
      (∃! U : H, ∀ V : H, B U V = ℓ V) ∧
      ∀ U : H, (∀ V : H, B U V = ℓ V) → ‖U‖ ≤ C_stab * ‖ℓ‖

@[simp, grind =] lemma isWellPosedMaxwellSesquilinearForm_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} :
    IsWellPosedMaxwellSesquilinearForm B ↔
      ∃ C_stab : ℝ, 0 < C_stab ∧
        ∀ ℓ : H →L[ℂ] ℂ,
          (∃! U : H, ∀ V : H, B U V = ℓ V) ∧
          ∀ U : H, (∀ V : H, B U V = ℓ V) → ‖U‖ ≤ C_stab * ‖ℓ‖ := Iff.rfl

/-- Riesz mass operator $K_\varepsilon$ on `h0CurlEpsDivZeroSubmodule` representing the weighted
field pairing $\langle K_\varepsilon U, V \rangle = \langle M_\varepsilon \Pi_{\mathrm{f}} U,
\Pi_{\mathrm{f}} V \rangle_{L^2(\Omega)}$ via `continuousLinearMapOfBilin`. -/
noncomputable def maxwellCompactMassOp {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    h0CurlEpsDivZeroSubmodule hbdd hε →L[ℂ] h0CurlEpsDivZeroSubmodule hbdd hε :=
  continuousLinearMapOfBilin (𝕜 := ℂ) (E := ↥(h0CurlEpsDivZeroSubmodule hbdd hε))
    (weightedProjPairingForm hε (h0CurlEpsDivZeroFieldCLM hbdd hε))

lemma maxwellCompactMassOp_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    maxwellCompactMassOp hbdd hε =
      continuousLinearMapOfBilin (𝕜 := ℂ) (E := ↥(h0CurlEpsDivZeroSubmodule hbdd hε))
        (weightedProjPairingForm hε (h0CurlEpsDivZeroFieldCLM hbdd hε)) := rfl

@[grind =] lemma inner_maxwellCompactMassOp {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (U V : h0CurlEpsDivZeroSubmodule hbdd hε) :
    ⟪maxwellCompactMassOp hbdd hε U, V⟫_ℂ =
      ⟪epsMulL2CLM hε (h0CurlEpsDivZeroFieldCLM hbdd hε U),
        h0CurlEpsDivZeroFieldCLM hbdd hε V⟫_ℂ := by
  rw [maxwellCompactMassOp_def, continuousLinearMapOfBilin_apply, weightedProjPairingForm_apply]

end DivFreeMaxwellSubmoduleAndForms

section FredholmMaxwellWellPosedness

open Filter Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

private lemma re_inner_ofReal_smul_self (r : ℝ) (v : Vec3C) :
    (⟪(r : ℂ) • v, v⟫_ℂ).re = r * ‖v‖ ^ 2 := by
  rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq]

private lemma re_inner_epsMulL2CLM_self_ge {Ω : Set Euclid3}
    {a : Euclid3 → ℝ} (ha : MemLp (fun x ↦ (a x : ℂ)) ∞ (volume.restrict Ω))
    {a_min : ℝ} (ha_min : ∀ᵐ x ∂volume.restrict Ω, a_min ≤ a x)
    (u : Lp Vec3C 2 (volume.restrict Ω)) :
    a_min * ‖u‖ ^ 2 ≤ RCLike.re ⟪epsMulL2CLM ha u, u⟫_ℂ := by
  let g := (memLp_eps_smul ha (Lp.memLp u)).toLp _
  have hae_pt : (fun x ↦ Complex.reCLM ⟪g x, u x⟫_ℂ)
      =ᵐ[volume.restrict Ω] fun x ↦ a x * ‖u x‖ ^ 2 :=
    (memLp_eps_smul ha (Lp.memLp u)).coeFn_toLp.mono fun x hx ↦ by
      dsimp only [Complex.reCLM_apply]; rw [hx]; exact re_inner_ofReal_smul_self (a x) (u x)
  have h1 : RCLike.re ⟪epsMulL2CLM ha u, u⟫_ℂ = ∫ x in Ω, a x * ‖u x‖ ^ 2 := by
    rw [RCLike.re_eq_complex_re, epsMulL2CLM_apply, L2.inner_def]
    change Complex.reCLM (∫ x in Ω, ⟪g x, u x⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g u)]
    exact integral_congr_ae hae_pt
  have h2 : a_min * ‖u‖ ^ 2 = ∫ x in Ω, a_min * ‖u x‖ ^ 2 := by
    have hn : ‖u‖ ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 := by
      have hi := congrArg Complex.reCLM
        (L2.inner_def (𝕜 := ℂ) (E := Vec3C) (μ := volume.restrict Ω) u u)
      have hself : Complex.reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := by
        simpa [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) u
      rw [hself, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)] at hi
      exact hi.trans (integral_congr_ae (.of_forall fun x ↦ by
        simpa [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) (u x)))
    rw [hn, ← integral_const_mul]
  rw [h1, h2]
  have hint_u : Integrable (fun x ↦ ‖u x‖ ^ 2) (volume.restrict Ω) :=
    (Lp.memLp u).integrable_norm_pow two_ne_zero
  have hint_au : Integrable (fun x ↦ a x * ‖u x‖ ^ 2) (volume.restrict Ω) :=
    (Complex.reCLM.integrable_comp (L2.integrable_inner g u)).congr hae_pt
  refine integral_mono_ae (hint_u.const_mul a_min) hint_au ?_
  filter_upwards [ha_min] with x hx
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

private lemma norm_sq_h0CurlEpsDivZeroSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (U : h0CurlEpsDivZeroSubmodule hbdd hε) :
    ‖U‖ ^ 2 = ‖h0CurlEpsDivZeroFieldCLM hbdd hε U‖ ^ 2 +
      ‖h0CurlEpsDivZeroCurlCLM hbdd hε U‖ ^ 2 := by
  have hz : WithLp.snd U.1 = 0 := U.2.2
  rw [h0CurlEpsDivZeroFieldCLM_apply, h0CurlEpsDivZeroCurlCLM_apply]
  change ‖U.1‖ ^ 2 = ‖(WithLp.fst U.1) 0‖ ^ 2 + ‖(WithLp.fst U.1) 1‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hz, norm_zero]
  ring

/-- Uniform coercivity of `maxwellCoercivePlusForm` on `h0CurlEpsDivZeroSubmodule` with constant
$\min(\mu_{\min}, \varepsilon_{\min}) > 0$ under almost-everywhere positive lower bounds on
$\mu_{\mathrm{inv}}$ and $\varepsilon$. -/
theorem isCoerciveSesquilinearForm_maxwellCoercivePlusForm {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {μ_inv ε : Euclid3 → ℝ}
    (hμ : MemLp (fun x ↦ (μ_inv x : ℂ)) ∞ (volume.restrict Ω))
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    {μ_min ε_min : ℝ} (hμ_pos : 0 < μ_min) (hε_pos : 0 < ε_min)
    (hμ_bd : ∀ᵐ x ∂volume.restrict Ω, μ_min ≤ μ_inv x)
    (hε_bd : ∀ᵐ x ∂volume.restrict Ω, ε_min ≤ ε x) :
    IsCoerciveSesquilinearForm (maxwellCoercivePlusForm hbdd hμ hε) (min μ_min ε_min) := by
  refine ⟨lt_min hμ_pos hε_pos, fun U ↦ ?_⟩
  rw [maxwellCoercivePlusForm_apply, map_add, norm_sq_h0CurlEpsDivZeroSubmodule hbdd hε U, mul_add]
  have h_w := re_inner_epsMulL2CLM_self_ge hμ hμ_bd (h0CurlEpsDivZeroCurlCLM hbdd hε U)
  have h_u := re_inner_epsMulL2CLM_self_ge hε hε_bd (h0CurlEpsDivZeroFieldCLM hbdd hε U)
  linarith [mul_le_mul_of_nonneg_right (min_le_right μ_min ε_min)
      (sq_nonneg ‖h0CurlEpsDivZeroFieldCLM hbdd hε U‖),
    mul_le_mul_of_nonneg_right (min_le_left μ_min ε_min)
      (sq_nonneg ‖h0CurlEpsDivZeroCurlCLM hbdd hε U‖)]

private noncomputable def rieszPullbackSesqui {Ω : Set Euclid3}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω)) :
    Lp Vec3C 2 (volume.restrict Ω) →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun w ↦
        { toFun := fun V ↦ ⟪w, P V⟫_ℂ
          map_add' := fun V₁ V₂ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun c V ↦ by rw [map_smul, inner_smul_right]; rfl }
      map_add' := fun w₁ w₂ ↦ by ext V; simp [inner_add_left]
      map_smul' := fun c w ↦ by ext V; simp [inner_smul_left] }
    ‖P‖
    (fun w V ↦ by
      calc ‖⟪w, P V⟫_ℂ‖
        _ ≤ ‖w‖ * ‖P V‖ := norm_inner_le_norm w (P V)
        _ ≤ ‖w‖ * (‖P‖ * ‖V‖) := by gcongr; exact P.le_opNorm V
        _ = ‖P‖ * ‖w‖ * ‖V‖ := by ring)

private noncomputable def rieszPullbackCLM {Ω : Set Euclid3}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω)) :
    Lp Vec3C 2 (volume.restrict Ω) →L[ℂ] H :=
  ((toDual ℂ H).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp (rieszPullbackSesqui P)

private lemma inner_rieszPullbackCLM {Ω : Set Euclid3}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω))
    (w : Lp Vec3C 2 (volume.restrict Ω)) (V : H) :
    ⟪rieszPullbackCLM P w, V⟫_ℂ = ⟪w, P V⟫_ℂ := by
  dsimp [rieszPullbackCLM]; exact toDual_symm_apply (x := V) (y := rieszPullbackSesqui P w)

/-- Under compactness of the field projection `curlEpsDivToL2CLM`, the Riesz mass operator
`maxwellCompactMassOp` is compact on `h0CurlEpsDivZeroSubmodule`. -/
theorem isCompactOperator_maxwellCompactMassOp {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (hcomp : IsCompactOperator (curlEpsDivToL2CLM hbdd hε)) :
    IsCompactOperator (maxwellCompactMassOp hbdd hε) := by
  have hι : IsCompactOperator (h0CurlEpsDivZeroFieldCLM hbdd hε) :=
    hcomp.comp_clm (h0CurlEpsDivZeroToFullCLM hbdd hε)
  let G := (rieszPullbackCLM (H := ↥(h0CurlEpsDivZeroSubmodule hbdd hε))
    (h0CurlEpsDivZeroFieldCLM hbdd hε)).comp (epsMulL2CLM hε)
  have hfact : ⇑(maxwellCompactMassOp hbdd hε) =
      ⇑G ∘ ⇑(h0CurlEpsDivZeroFieldCLM hbdd hε) := by
    ext U : 1
    refine ext_inner_right ℂ fun V ↦ ?_
    rw [inner_maxwellCompactMassOp, Function.comp_apply, ContinuousLinearMap.comp_apply,
      inner_rieszPullbackCLM]
  rw [hfact]
  exact hι.clm_comp G

private lemma isWellPosed_of_coercive_add_compact
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ} (hQ : IsCoerciveSesquilinearForm Q α)
    {K : H →L[ℂ] H} (hK : IsCompactOperator K)
    (hform : ∀ U V : H, Q U V + ⟪K U, V⟫_ℂ = B U V)
    (h_nonres : ∀ U : H, (∀ V : H, B U V = 0) → U = 0) :
    IsWellPosedMaxwellSesquilinearForm B := by
  let A₁ : H ≃L[ℂ] H := hQ.continuousLinearEquivOfBilin
  have h_op : ∀ U V : H, ⟪((A₁ : H →L[ℂ] H) + K) U, V⟫_ℂ = B U V := fun U V ↦ by
    rw [add_apply, inner_add_left, ContinuousLinearEquiv.coe_coe,
      hQ.inner_continuousLinearEquivOfBilin, hform U V]
  have hinj : Function.Injective ((A₁ : H →L[ℂ] H) + K) := by
    intro U₁ U₂ h12
    have hdiff : ((A₁ : H →L[ℂ] H) + K) (U₁ - U₂) = 0 := by rw [map_sub, h12, sub_self]
    have hz : U₁ - U₂ = 0 := h_nonres (U₁ - U₂) fun V ↦ by
      rw [← h_op (U₁ - U₂) V, hdiff, inner_zero_left]
    exact sub_eq_zero.mp hz
  let E_k : H ≃L[ℂ] H := continuousLinearEquivOfEquivAddCompact hK hinj
  let E_inv : H →L[ℂ] H := E_k.symm
  refine ⟨‖E_inv‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, fun ℓ ↦ ?_⟩
  let f_ℓ : H := (toDual ℂ H).symm ℓ
  have hf : ∀ V : H, ⟪f_ℓ, V⟫_ℂ = ℓ V := fun V ↦ toDual_symm_apply (x := V) (y := ℓ)
  have hequiv_iff : ∀ U : H, (∀ V : H, B U V = ℓ V) ↔ E_k U = f_ℓ := fun U ↦
    ⟨fun h ↦ ext_inner_right ℂ fun V ↦ by
        rw [continuousLinearEquivOfEquivAddCompact_apply, h_op, h V, hf V],
     fun h V ↦ by
        rw [← h_op, ← continuousLinearEquivOfEquivAddCompact_apply hK hinj U, h, hf V]⟩
  refine ⟨⟨E_k.symm f_ℓ, (hequiv_iff _).mpr (E_k.apply_symm_apply f_ℓ),
    fun U hU ↦ E_k.eq_symm_apply.mpr ((hequiv_iff U).mp hU)⟩, fun U hU ↦ ?_⟩
  rw [E_k.eq_symm_apply.mpr ((hequiv_iff U).mp hU)]
  calc ‖E_k.symm f_ℓ‖
    _ ≤ ‖E_inv‖ * ‖f_ℓ‖ := E_inv.le_opNorm f_ℓ
    _ = ‖E_inv‖ * ‖ℓ‖ := by rw [(toDual ℂ H).symm.norm_map ℓ]
    _ ≤ (‖E_inv‖ + 1) * ‖ℓ‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg ℓ)

private lemma inner_smul_add_form_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : ℂ) (k : ℝ) {K : H →L[ℂ] H} (U V : H)
    (hQ hAk : ℂ) (hQ_eq : hQ = a + b) (hAk_eq : hAk = a - ((k : ℂ) ^ 2) * b)
    (hK_eq : ⟪K U, V⟫_ℂ = b) :
    hQ + ⟪((-(((k : ℂ) ^ 2) + 1)) • K) U, V⟫_ℂ = hAk := by
  rw [hQ_eq, hAk_eq, smul_apply, inner_smul_left, hK_eq]
  simp only [map_neg, map_add, map_pow, Complex.conj_ofReal, map_one]
  ring

/-- Coercive-plus-compact Riesz--Schauder well-posedness of `maxwellSesquilinearForm` on
`h0CurlEpsDivZeroSubmodule` given compactness of `curlEpsDivToL2CLM`, almost-everywhere positive
lower bounds on $\mu_{\mathrm{inv}}$ and $\varepsilon$, and non-resonance at $k \in \mathbb{R}$. -/
theorem isWellPosedMaxwellSesquilinearForm_of_compact {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {μ_inv ε : Euclid3 → ℝ}
    (hμ : MemLp (fun x ↦ (μ_inv x : ℂ)) ∞ (volume.restrict Ω))
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    {μ_min ε_min : ℝ} (hμ_pos : 0 < μ_min) (hε_pos : 0 < ε_min)
    (hμ_bd : ∀ᵐ x ∂volume.restrict Ω, μ_min ≤ μ_inv x)
    (hε_bd : ∀ᵐ x ∂volume.restrict Ω, ε_min ≤ ε x)
    (hcomp : IsCompactOperator (curlEpsDivToL2CLM hbdd hε)) (k : ℝ)
    (h_nonres : ∀ U : h0CurlEpsDivZeroSubmodule hbdd hε,
      (∀ V, maxwellSesquilinearForm hbdd hμ hε k U V = 0) → U = 0) :
    IsWellPosedMaxwellSesquilinearForm (maxwellSesquilinearForm hbdd hμ hε k) :=
  isWellPosed_of_coercive_add_compact (H := ↥(h0CurlEpsDivZeroSubmodule hbdd hε))
    (isCoerciveSesquilinearForm_maxwellCoercivePlusForm hbdd hμ hε hμ_pos hε_pos hμ_bd hε_bd)
    ((isCompactOperator_maxwellCompactMassOp hbdd hε hcomp).smul (-(((k : ℂ) ^ 2) + 1)))
    (fun U V ↦ inner_smul_add_form_eq _ _ k U V _ _
      (maxwellCoercivePlusForm_apply hbdd hμ hε U V)
      (maxwellSesquilinearForm_apply hbdd hμ hε k U V)
      (inner_maxwellCompactMassOp hbdd hε U V))
    h_nonres

/-- Fredholm / Riesz--Schauder time-harmonic Maxwell well-posedness and a priori stability away
from Maxwell cavity resonances: given `IsCompactOperator (curlEpsDivToL2CLM hbdd hε)` and
almost-everywhere positive lower bounds on $\mu_{\mathrm{inv}}$ and $\varepsilon$ in
$L^\infty(\Omega)$, whenever $k \in \mathbb{R}$ is non-resonant on `h0CurlEpsDivZeroSubmodule`,
`maxwellSesquilinearForm` satisfies `IsWellPosedMaxwellSesquilinearForm`. -/
theorem existsUnique_maxwell_divFree_and_stability {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {μ_inv ε : Euclid3 → ℝ}
    (hμ : MemLp (fun x ↦ (μ_inv x : ℂ)) ∞ (volume.restrict Ω))
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    {μ_min ε_min : ℝ} (hμ_pos : 0 < μ_min) (hε_pos : 0 < ε_min)
    (hμ_bd : ∀ᵐ x ∂volume.restrict Ω, μ_min ≤ μ_inv x)
    (hε_bd : ∀ᵐ x ∂volume.restrict Ω, ε_min ≤ ε x)
    (hcomp : IsCompactOperator (curlEpsDivToL2CLM hbdd hε)) (k : ℝ)
    (h_nonres : ∀ U : h0CurlEpsDivZeroSubmodule hbdd hε,
      (∀ V, maxwellSesquilinearForm hbdd hμ hε k U V = 0) → U = 0) :
    IsWellPosedMaxwellSesquilinearForm (maxwellSesquilinearForm hbdd hμ hε k) :=
  isWellPosedMaxwellSesquilinearForm_of_compact hbdd hμ hε hμ_pos hε_pos
    hμ_bd hε_bd hcomp k h_nonres

/-- Consequence of `IsWellPosedMaxwellSesquilinearForm` for $L^2(\Omega; \mathbb{C}^3)$ current
sources: there exists $C_{\mathrm{stab}} > 0$ such that every $J \in L^2(\Omega; \mathbb{C}^3)$
admits a unique $E \in \mathbf{X}_{N,0}(\Omega, \varepsilon)$ satisfying
$a_k(E, V) = \langle J, \Pi_{\mathrm{f}} V \rangle_{L^2(\Omega)}$ for all $V$ with
$\|E\| \le C_{\mathrm{stab}} \|J\|_{L^2(\Omega)}$. -/
theorem existsUnique_maxwell_divFree_of_L2_source {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {μ_inv ε : Euclid3 → ℝ}
    (hμ : MemLp (fun x ↦ (μ_inv x : ℂ)) ∞ (volume.restrict Ω))
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) {k : ℝ}
    (hwp : IsWellPosedMaxwellSesquilinearForm (maxwellSesquilinearForm hbdd hμ hε k)) :
    ∃ C_stab : ℝ, 0 < C_stab ∧
      ∀ J : Lp Vec3C 2 (volume.restrict Ω),
        (∃! E : h0CurlEpsDivZeroSubmodule hbdd hε,
          ∀ V : h0CurlEpsDivZeroSubmodule hbdd hε,
            maxwellSesquilinearForm hbdd hμ hε k E V =
              ⟪J, h0CurlEpsDivZeroFieldCLM hbdd hε V⟫_ℂ) ∧
        ∀ E : h0CurlEpsDivZeroSubmodule hbdd hε,
          (∀ V : h0CurlEpsDivZeroSubmodule hbdd hε,
            maxwellSesquilinearForm hbdd hμ hε k E V =
              ⟪J, h0CurlEpsDivZeroFieldCLM hbdd hε V⟫_ℂ) →
          ‖E‖ ≤ C_stab * ‖J‖ := by
  rcases hwp with ⟨C_stab, hC_pos, hsol⟩
  refine ⟨C_stab, hC_pos, fun J ↦ ?_⟩
  let ℓ : h0CurlEpsDivZeroSubmodule hbdd hε →L[ℂ] ℂ :=
    (innerSL ℂ J).comp (h0CurlEpsDivZeroFieldCLM hbdd hε)
  have hℓ_norm : ‖ℓ‖ ≤ ‖J‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg J) fun V ↦ ?_
    have hV : ‖h0CurlEpsDivZeroFieldCLM hbdd hε V‖ ≤ ‖V‖ := by
      have hsq : ‖h0CurlEpsDivZeroFieldCLM hbdd hε V‖ ^ 2 ≤ ‖V‖ ^ 2 := by
        rw [norm_sq_h0CurlEpsDivZeroSubmodule hbdd hε V]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    calc ‖ℓ V‖ = ‖⟪J, h0CurlEpsDivZeroFieldCLM hbdd hε V⟫_ℂ‖ := rfl
      _ ≤ ‖J‖ * ‖h0CurlEpsDivZeroFieldCLM hbdd hε V‖ := norm_inner_le_norm _ _
      _ ≤ ‖J‖ * ‖V‖ := mul_le_mul_of_nonneg_left hV (norm_nonneg J)
  rcases hsol ℓ with ⟨huniq, hbd⟩
  refine ⟨huniq, fun E hE ↦ (hbd E hE).trans (mul_le_mul_of_nonneg_left hℓ_norm hC_pos.le)⟩

/-- Positive witness: on any complete complex Hilbert space $H$, `innerSL ℂ` satisfies
`IsWellPosedMaxwellSesquilinearForm`. -/
theorem isWellPosedMaxwellSesquilinearForm_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsWellPosedMaxwellSesquilinearForm (innerSL ℂ (E := H)) := by
  refine ⟨1, zero_lt_one, fun ℓ ↦ ?_⟩
  let u₀ : H := (toDual ℂ H).symm ℓ
  have hu₀ : ∀ v, innerSL ℂ u₀ v = ℓ v := fun v ↦ toDual_symm_apply (x := v) (y := ℓ)
  have huniq : ∀ u, (∀ v, innerSL ℂ u v = ℓ v) → u = u₀ :=
    fun u hu ↦ ext_inner_right ℂ fun v ↦ (hu v).trans (hu₀ v).symm
  refine ⟨⟨u₀, hu₀, huniq⟩, fun u hu ↦ ?_⟩
  rw [huniq u hu, one_mul, (toDual ℂ H).symm.norm_map ℓ]

/-- Sharpness of the non-resonance hypothesis: if a continuous sesquilinear form $B$ on a complex
normed space $H$ admits a nonzero resonant mode $U_0 \ne 0$ satisfying $B(U_0, V) = 0$ for all
$V \in H$, then $B$ fails `IsWellPosedMaxwellSesquilinearForm`. -/
theorem not_isWellPosedMaxwellSesquilinearForm_of_resonant {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {U₀ : H} (hU₀ : U₀ ≠ 0)
    (hres : ∀ V : H, B U₀ V = 0) :
    ¬ IsWellPosedMaxwellSesquilinearForm B := by
  rintro ⟨_, _, hsol⟩
  rcases (hsol 0).1 with ⟨U_sol, _, huniq⟩
  have h0 : (0 : H) = U_sol := huniq 0 fun V ↦ by simp
  have h1 : U₀ = U_sol := huniq U₀ fun V ↦ by simp [hres V]
  exact hU₀ (h1.trans h0.symm)

/-- Negative witness: on any nontrivial complex normed space $H$, the zero sesquilinear form
violates `IsWellPosedMaxwellSesquilinearForm`. -/
theorem not_isWellPosedMaxwellSesquilinearForm_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [Nontrivial H] :
    ¬ IsWellPosedMaxwellSesquilinearForm (0 : H →L⋆[ℂ] H →L[ℂ] ℂ) := by
  obtain ⟨U₀, hU₀⟩ := exists_ne (0 : H)
  exact not_isWellPosedMaxwellSesquilinearForm_of_resonant hU₀ fun _ ↦ rfl

end FredholmMaxwellWellPosedness

end MeasureTheory
