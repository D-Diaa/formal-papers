module

public import PaperLib.Analysis.Fourier.WeylTransform.PhaseSpace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.L2Multiplier

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Symplectic Fourier Transform and Kohn–Nirenberg Unitary Chirp

Develops the symplectic Fourier transform on phase space
$\mathbb{R}^d \times \mathbb{R}^d \cong \mathbb{R}^{d+d}$ and the Kohn–Nirenberg unitary chirp
operator on $L^2(\mathbb{R}^{d+d}, \mathbb{C})$:

1. Pointwise symplectic Fourier transform `sympFourierFun`, its integral representation against
   `sympForm`, continuity on $L^1$, Schwartz involution, translation intertwining, and Gaussian
   formula.
2. Unitary $L^2$ symplectic Fourier transform `sympFourierLp : L2Phase d ≃ₗᵢ[ℂ] L2Phase d`,
   agreement with `sympFourierFun` on $L^1 \cap L^2$, involution (`sympFourierLp_sympFourierLp`,
   `sympFourierLp_symm`), unitarity (`inner_sympFourierLp`, `norm_sympFourierLp`), and
   phase-space translation intertwining (`sympFourierLp_phaseTranslate`).
3. Kohn–Nirenberg unitary chirp operator `kohnNirenbergChirpEquiv` with $L^\infty$ symbol
   `kohnNirenbergSymbol`, acting on the Fourier side by multiplication by
   $u \mapsto \exp(\pi i \langle \mathrm{phaseFst}\, u, \mathrm{phaseSnd}\, u\rangle)$.

## Main declarations

- Pointwise symplectic Fourier transform (`PaperLib.WeylTransform`): `sympFourierFun`,
  `sympFourierFun_def`, `sympFourierFun_eq_integral`, `continuous_sympFourierFun`,
  `sympFourierFun_schwartz_sympFourierFun`, `sympFourierFun_phaseTranslate`,
  `sympFourierFun_gaussian`.
- Unitary `L²` symplectic Fourier transform (`PaperLib.WeylTransform`): `sympFourierLp`,
  `coeFn_sympFourierLp_of_integrable`, `coeFn_sympFourierLp_schwartz`,
  `sympFourierLp_sympFourierLp`, `sympFourierLp_symm`, `inner_sympFourierLp`,
  `norm_sympFourierLp`, `sympFourierLp_phaseTranslate`.
- Kohn–Nirenberg unitary chirp operator (`PaperLib.WeylTransform`): `kohnNirenbergSymbol`,
  `coeFn_kohnNirenbergSymbol`, `kohnNirenbergSymbol_conj`, `kohnNirenbergChirpEquiv`,
  `kohnNirenbergChirpEquiv_apply`, `kohnNirenbergChirpEquiv_symm_apply`,
  `norm_kohnNirenbergChirpEquiv`, `inner_kohnNirenbergChirpEquiv`,
  `fourier_kohnNirenbergChirpEquiv`.

## References

- G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton Univ. Press, 1989.
  DOI: 10.1515/9781400882427.
- J. J. Kohn and L. Nirenberg, *An algebra of pseudo-differential operators*, Comm. Pure Appl. Math.
  18 (1965), 269–305. DOI: 10.1002/cpa.3160180121.
- L. Hörmander, *The Weyl calculus of pseudo-differential operators*, Comm. Pure Appl. Math. 32
  (1979), 359–443. DOI: 10.1002/cpa.3160320304.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace

namespace PaperLib.WeylTransform

/-! ### 1. Pointwise symplectic Fourier transform -/

section PointwiseSymplecticFourier

/-- Pointwise symplectic Fourier transform `(𝓕_σ f)(z) = (𝓕 f)(sympRot d z)` on phase space. -/
def sympFourierFun {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + d)) → ℂ)
    (z : EuclideanSpace ℝ (Fin (d + d))) : ℂ :=
  𝓕 f (sympRot d z)

/-- Definitional unfolding of `sympFourierFun`. -/
theorem sympFourierFun_def {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + d)) → ℂ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    sympFourierFun f z = 𝓕 f (sympRot d z) := by rfl

/-- Integral formula for the pointwise symplectic Fourier transform:
`sympFourierFun f z = ∫ z', exp(-2πi σ(z, z')) * f z'`. -/
theorem sympFourierFun_eq_integral {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + d)) → ℂ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    sympFourierFun f z =
      ∫ z' : EuclideanSpace ℝ (Fin (d + d)),
        Complex.exp (-2 * Real.pi * Complex.I * (sympForm z z' : ℂ)) * f z' := by
  rw [sympFourierFun_def, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun z' ↦ ?_)
  dsimp only
  rw [smul_eq_mul, sympForm_def, real_inner_comm z' (sympRot d z)]
  congr 2; push_cast; ring

/-- The pointwise symplectic Fourier transform of an integrable function is continuous. -/
@[fun_prop] theorem continuous_sympFourierFun {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + d)) → ℂ} (hf : Integrable f volume) :
    Continuous (sympFourierFun f) :=
  hf.continuous_fourier.comp (sympRot d).continuous

/-- Pointwise symplectic Fourier involution on Schwartz functions: `𝓕_σ (𝓕_σ f) = f`. -/
@[simp] theorem sympFourierFun_schwartz_sympFourierFun {d : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin (d + d))) ℂ) :
    sympFourierFun (sympFourierFun (f : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) = f := by
  ext z
  calc sympFourierFun (sympFourierFun (f : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) z
      = 𝓕 ((𝓕 (f : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) ∘ sympRot d) (sympRot d z) := rfl
    _ = 𝓕 (𝓕 (f : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) (sympRot d (sympRot d z)) :=
        Real.fourier_comp_linearIsometry (sympRot d) _ (sympRot d z)
    _ = 𝓕 (𝓕 (f : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) (-z) := by rw [sympRot_sympRot]
    _ = 𝓕⁻ (𝓕 (f : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) z :=
        (Real.fourierInv_eq_fourier_neg _ z).symm
    _ = f z := by
        have hinv := f.continuous.fourierInv_fourier_eq f.integrable
          (by simpa only [← SchwartzMap.fourier_coe] using (𝓕 f).integrable)
        exact congrFun hinv z

/-- Pointwise symplectic Fourier transform of a phase-space translate:
`sympFourierFun (fun u ↦ f (u - w)) z = exp(-2πi σ(z, w)) * sympFourierFun f z`. -/
theorem sympFourierFun_phaseTranslate {d : ℕ}
    (w : EuclideanSpace ℝ (Fin (d + d))) (f : EuclideanSpace ℝ (Fin (d + d)) → ℂ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    sympFourierFun (fun u ↦ f (u - w)) z =
      Complex.exp (-2 * Real.pi * Complex.I * (sympForm z w : ℂ)) * sympFourierFun f z := by
  rw [sympFourierFun_eq_integral, sympFourierFun_eq_integral, ← integral_const_mul,
    ← integral_add_right_eq_self
      (fun u ↦ Complex.exp (-2 * Real.pi * Complex.I * (sympForm z u : ℂ)) * f (u - w)) w]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [add_sub_cancel_right, sympForm_add_right, Complex.ofReal_add]
  rw [mul_add, Complex.exp_add]
  ring

/-- Pointwise symplectic Fourier transform of a complex Schwartz Gaussian
`z ↦ exp(-b ‖z‖²)` (`0 < b.re`) on phase space `ℝ^{d + d}`. -/
theorem sympFourierFun_gaussian {d : ℕ} {b : ℂ} (hb : 0 < b.re)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    sympFourierFun (SchwartzMap.gaussian hb : EuclideanSpace ℝ (Fin (d + d)) → ℂ) z =
      (Real.pi / b) ^ (d : ℂ) * Complex.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 / b) := by
  rw [sympFourierFun_def, SchwartzMap.coe_gaussian]
  rw [fourier_gaussian_innerProductSpace hb (sympRot d z), (sympRot d).norm_map z]
  have hrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + d))) / 2 : ℂ) = (d : ℂ) := by
    rw [finrank_euclideanSpace_fin]; push_cast; ring
  rw [hrank]

end PointwiseSymplecticFourier

/-! ### 2. Unitary `L²` symplectic Fourier transform -/

section UnitarySymplecticFourier

/-- Unitary **symplectic Fourier transform** `L2Phase d ≃ₗᵢ[ℂ] L2Phase d`, defined by
composing the `L²` Fourier transform with the symplectic rotation `sympRot d`. -/
def sympFourierLp {d : ℕ} : L2Phase d ≃ₗᵢ[ℂ] L2Phase d :=
  (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin (d + d))) ℂ).trans
    (Lp.compMeasurePreservingₗᵢEquiv ℂ (sympRot d).measurePreserving
      (sympRot d).symm.measurePreserving
      (.of_eq (funext fun z ↦ (sympRot d).apply_symm_apply z)))

/-- On `L¹ ∩ L²`, `sympFourierLp` agrees almost everywhere with `sympFourierFun`. -/
theorem coeFn_sympFourierLp_of_integrable {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + d)) → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    (⇑(sympFourierLp (hf2.toLp f)) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      sympFourierFun f := by
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (sympRot d).measurePreserving
    (sympRot d).symm.measurePreserving
    (.of_eq (funext fun z ↦ (sympRot d).apply_symm_apply z))
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin (d + d))) ℂ (hf2.toLp f))
  have h2 := (sympRot d).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (hf1.coeFn_fourier_toLp hf2)
  filter_upwards [h1, h2] with z hz1 hz2
  exact hz1.trans hz2

/-- On Schwartz functions embedded in `L²`, `sympFourierLp` agrees almost everywhere with
`sympFourierFun`. -/
theorem coeFn_sympFourierLp_schwartz {d : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin (d + d))) ℂ) :
    (⇑(sympFourierLp (f.toLp 2)) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      sympFourierFun f :=
  coeFn_sympFourierLp_of_integrable f.integrable (f.memLp 2 volume)

/-- Involution law for the `L²` symplectic Fourier transform:
`sympFourierLp (sympFourierLp f) = f`. -/
@[simp] theorem sympFourierLp_sympFourierLp {d : ℕ} (f : L2Phase d) :
    sympFourierLp (sympFourierLp f) = f := by
  refine DenseRange.induction_on
    (p := fun g : L2Phase d ↦ sympFourierLp (sympFourierLp g) = g)
    (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin (d + d))) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top)
    f (isClosed_eq (sympFourierLp.continuous.comp sympFourierLp.continuous) continuous_id)
    fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have h1 : Integrable (sympFourierFun (φ : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) volume := by
    have hF : Integrable (𝓕 (φ : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) volume := by
      simpa only [← SchwartzMap.fourier_coe] using (𝓕 φ).integrable
    exact (sympRot d).measurePreserving.integrable_comp_of_integrable hF
  have h2 : MemLp (sympFourierFun (φ : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) 2 volume := by
    have hF : MemLp (𝓕 (φ : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) 2 volume := by
      simpa only [← SchwartzMap.fourier_coe] using (𝓕 φ).memLp 2 volume
    exact hF.comp_measurePreserving (sympRot d).measurePreserving
  have hstep : sympFourierLp (φ.toLp 2 volume) =
      h2.toLp (sympFourierFun (φ : EuclideanSpace ℝ (Fin (d + d)) → ℂ)) :=
    Lp.ext ((coeFn_sympFourierLp_schwartz φ).trans h2.coeFn_toLp.symm)
  rw [hstep]
  apply Lp.ext
  filter_upwards [coeFn_sympFourierLp_of_integrable h1 h2, φ.coeFn_toLp 2 volume] with z hz1 hz2
  rw [hz1, sympFourierFun_schwartz_sympFourierFun, hz2]

/-- The inverse of `sympFourierLp` is `sympFourierLp` itself. -/
@[simp] theorem sympFourierLp_symm {d : ℕ} :
    (sympFourierLp (d := d)).symm = sympFourierLp :=
  LinearIsometryEquiv.ext fun f ↦ sympFourierLp.injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, sympFourierLp_sympFourierLp])

/-- Inner-product preservation (Plancherel / Parseval identity) for `sympFourierLp`. -/
theorem inner_sympFourierLp {d : ℕ} (f g : L2Phase d) :
    ⟪sympFourierLp f, sympFourierLp g⟫_ℂ = ⟪f, g⟫_ℂ :=
  sympFourierLp.inner_map_map f g

/-- Norm preservation (Plancherel identity) for `sympFourierLp`. -/
theorem norm_sympFourierLp {d : ℕ} (f : L2Phase d) :
    ‖sympFourierLp f‖ = ‖f‖ :=
  sympFourierLp.norm_map f

private lemma norm_exp_sympForm {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (sympForm z w : ℂ))‖ = 1 := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (sympForm z w : ℂ) =
      ((-(2 * Real.pi * sympForm z w) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma memLp_top_exp_sympForm {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + d))) :
    MemLp (fun z : EuclideanSpace ℝ (Fin (d + d)) ↦
      Complex.exp (-2 * Real.pi * Complex.I * (sympForm z w : ℂ))) ⊤ volume :=
  memLp_top_of_bound (by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin (d + d)) ↦ sympForm z w := by
      simp_rw [sympForm_def]
      exact Continuous.inner (sympRot d).continuous continuous_const
    fun_prop) 1 (.of_forall fun z ↦ (norm_exp_sympForm z w).le)

private def sympModSymbol {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + d))) :
    Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin (d + d)))) :=
  (memLp_top_exp_sympForm w).toLp
    (fun z ↦ Complex.exp (-2 * Real.pi * Complex.I * (sympForm z w : ℂ)))

private lemma coeFn_sympModSymbol {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + d))) :
    (⇑(sympModSymbol w) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      fun z ↦ Complex.exp (-2 * Real.pi * Complex.I * (sympForm z w : ℂ)) :=
  (memLp_top_exp_sympForm w).coeFn_toLp

/-- Intertwining of `sympFourierLp` and `phaseTranslate`:
`sympFourierLp (phaseTranslate w f)` equals `z ↦ exp(-2πi σ(z, w)) * sympFourierLp f z` a.e. -/
theorem sympFourierLp_phaseTranslate {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + d)))
    (f : L2Phase d) :
    (⇑(sympFourierLp (phaseTranslate w f)) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      fun z ↦ Complex.exp (-2 * Real.pi * Complex.I * (sympForm z w : ℂ)) *
        (⇑(sympFourierLp f) z) := by
  have heq : sympFourierLp (phaseTranslate w f) =
      Lp.multiplicationOperator (E := ℂ) (sympModSymbol w) (sympFourierLp f) := by
    refine DenseRange.induction_on
      (p := fun g : L2Phase d ↦
        sympFourierLp (phaseTranslate w g) =
          Lp.multiplicationOperator (E := ℂ) (sympModSymbol w) (sympFourierLp g))
      (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin (d + d))) (F := ℂ) (p := 2)
        ENNReal.ofNat_ne_top)
      f (isClosed_eq (sympFourierLp.continuous.comp (phaseTranslate w).continuous)
        ((Lp.multiplicationOperator (E := ℂ) (sympModSymbol w)).continuous.comp
          sympFourierLp.continuous))
      fun φ ↦ ?_
    dsimp only [SchwartzMap.toLpCLM_apply]
    let φw : EuclideanSpace ℝ (Fin (d + d)) → ℂ := fun u ↦ φ (u - w)
    have hφw1 : Integrable φw volume := φ.integrable.comp_sub_right w
    have hφw2 : MemLp φw 2 volume :=
      (φ.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume w)
    have htr : phaseTranslate w (φ.toLp 2 volume) = hφw2.toLp φw := by
      apply Lp.ext
      filter_upwards [coeFn_phaseTranslate w (φ.toLp 2 volume),
        (measurePreserving_sub_right volume w).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp 2 volume),
        hφw2.coeFn_toLp] with u hu1 hu2 hu3
      exact hu1.trans (hu2.trans hu3.symm)
    rw [htr]
    apply Lp.ext
    filter_upwards [coeFn_sympFourierLp_of_integrable hφw1 hφw2,
      Lp.multiplicationOperator_ae (sympModSymbol w) (sympFourierLp (φ.toLp 2 volume)),
      coeFn_sympModSymbol w, coeFn_sympFourierLp_schwartz φ] with z hz1 hm hs hf
    rw [hz1, hm, smul_eq_mul, hs, hf]
    exact sympFourierFun_phaseTranslate w (φ : EuclideanSpace ℝ (Fin (d + d)) → ℂ) z
  rw [heq]
  filter_upwards [Lp.multiplicationOperator_ae (sympModSymbol w) (sympFourierLp f),
    coeFn_sympModSymbol w] with z hm hs
  rw [hm, smul_eq_mul, hs]

end UnitarySymplecticFourier

/-! ### 3. Kohn–Nirenberg unitary chirp operator -/

section KohnNirenbergChirp

private lemma norm_exp_kohnNirenberg {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + d))) :
    ‖Complex.exp (Real.pi * Complex.I * (⟪phaseFst u, phaseSnd u⟫_ℝ : ℂ))‖ = 1 := by
  rw [show (Real.pi : ℂ) * Complex.I * (⟪phaseFst u, phaseSnd u⟫_ℝ : ℂ) =
      ((Real.pi * ⟪phaseFst u, phaseSnd u⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma memLp_top_kohnNirenberg (d : ℕ) :
    MemLp (fun u : EuclideanSpace ℝ (Fin (d + d)) ↦
      Complex.exp (Real.pi * Complex.I * (⟪phaseFst u, phaseSnd u⟫_ℝ : ℂ))) ⊤ volume :=
  memLp_top_of_bound (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin (d + d)) ↦
    Complex.exp (Real.pi * Complex.I * (⟪phaseFst u, phaseSnd u⟫_ℝ : ℂ))).aestronglyMeasurable
    1 (.of_forall fun u ↦ (norm_exp_kohnNirenberg u).le)

/-- The Kohn–Nirenberg chirp Fourier multiplier symbol
`u ↦ exp(πi ⟪phaseFst u, phaseSnd u⟫)` in `L^∞(ℝ^{d + d}, ℂ)`. -/
def kohnNirenbergSymbol (d : ℕ) :
    Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin (d + d)))) :=
  (memLp_top_kohnNirenberg d).toLp
    (fun u ↦ Complex.exp (Real.pi * Complex.I * (⟪phaseFst u, phaseSnd u⟫_ℝ : ℂ)))

/-- Almost-everywhere evaluation formula for `kohnNirenbergSymbol`. -/
theorem coeFn_kohnNirenbergSymbol (d : ℕ) :
    (⇑(kohnNirenbergSymbol d) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      fun u ↦ Complex.exp (Real.pi * Complex.I * (⟪phaseFst u, phaseSnd u⟫_ℝ : ℂ)) :=
  (memLp_top_kohnNirenberg d).coeFn_toLp

/-- Almost-everywhere evaluation formula for the conjugate symbol `star (kohnNirenbergSymbol d)`. -/
theorem kohnNirenbergSymbol_conj (d : ℕ) :
    (⇑(star (kohnNirenbergSymbol d)) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      fun u ↦ Complex.exp (-(Real.pi * Complex.I * (⟪phaseFst u, phaseSnd u⟫_ℝ : ℂ))) := by
  filter_upwards [Lp.coeFn_star (kohnNirenbergSymbol d), coeFn_kohnNirenbergSymbol d] with u h1 h2
  rw [h1, Pi.star_apply, h2, Complex.star_def, ← Complex.exp_conj]
  simp [map_mul, Complex.conj_I]

private lemma kohnNirenbergSymbol_smul_star (d : ℕ) :
    (kohnNirenbergSymbol d • star (kohnNirenbergSymbol d) :
      Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin (d + d))))) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
  filter_upwards [Lp.coeFn_lpSMul (r := ⊤) (kohnNirenbergSymbol d) (star (kohnNirenbergSymbol d)),
    coeFn_kohnNirenbergSymbol d, kohnNirenbergSymbol_conj d] with u h1 h2 h3
  rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma star_smul_kohnNirenbergSymbol (d : ℕ) :
    (star (kohnNirenbergSymbol d) • kohnNirenbergSymbol d :
      Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin (d + d))))) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
  filter_upwards [Lp.coeFn_lpSMul (r := ⊤) (star (kohnNirenbergSymbol d)) (kohnNirenbergSymbol d),
    kohnNirenbergSymbol_conj d, coeFn_kohnNirenbergSymbol d] with u h1 h2 h3
  rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- The **Kohn–Nirenberg unitary chirp operator** `L2Phase d ≃ₗᵢ[ℂ] L2Phase d`, acting on the
Fourier side as multiplication by `u ↦ exp(πi ⟪phaseFst u, phaseSnd u⟫)`
(Gröchenig, *Foundations of Time-Frequency Analysis*, Ch. 4). -/
def kohnNirenbergChirpEquiv (d : ℕ) : L2Phase d ≃ₗᵢ[ℂ] L2Phase d :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.fourierMultiplierCLM ℂ (kohnNirenbergSymbol d)).toLinearMap
      norm_map' f := by
        change ‖Lp.fourierMultiplierCLM ℂ (kohnNirenbergSymbol d) f‖ = ‖f‖
        rw [← Lp.norm_fourier_eq, Lp.fourier_fourierMultiplierCLM, ← Lp.norm_fourier_eq f,
          ← Lp.multiplicationOperator_apply]
        exact Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
          ((coeFn_kohnNirenbergSymbol d).mono fun u hu ↦ by rw [hu, norm_exp_kohnNirenberg]) _ }
    (Lp.fourierMultiplierCLM ℂ (star (kohnNirenbergSymbol d))).toLinearMap
    (LinearMap.ext fun f ↦ by
      have hcomp :=
        (Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM (F := ℂ)
          (kohnNirenbergSymbol d) (star (kohnNirenbergSymbol d))).trans
          (Lp.fourierMultiplierCLM_of_ae_eq_const (F := ℂ) (kohnNirenbergSymbol_smul_star d))
      simpa using DFunLike.congr_fun hcomp f)
    (LinearMap.ext fun f ↦ by
      have hcomp :=
        (Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM (F := ℂ)
          (star (kohnNirenbergSymbol d)) (kohnNirenbergSymbol d)).trans
          (Lp.fourierMultiplierCLM_of_ae_eq_const (F := ℂ) (star_smul_kohnNirenbergSymbol d))
      simpa using DFunLike.congr_fun hcomp f)

/-- Evaluation of `kohnNirenbergChirpEquiv d` via `Lp.fourierMultiplierCLM`. -/
theorem kohnNirenbergChirpEquiv_apply (d : ℕ) (f : L2Phase d) :
    kohnNirenbergChirpEquiv d f = Lp.fourierMultiplierCLM ℂ (kohnNirenbergSymbol d) f := by
  rfl

/-- Evaluation of `(kohnNirenbergChirpEquiv d).symm` via `Lp.fourierMultiplierCLM`. -/
theorem kohnNirenbergChirpEquiv_symm_apply (d : ℕ) (f : L2Phase d) :
    (kohnNirenbergChirpEquiv d).symm f =
      Lp.fourierMultiplierCLM ℂ (star (kohnNirenbergSymbol d)) f := by
  rfl

/-- Norm preservation of `kohnNirenbergChirpEquiv`. -/
theorem norm_kohnNirenbergChirpEquiv (d : ℕ) (f : L2Phase d) :
    ‖kohnNirenbergChirpEquiv d f‖ = ‖f‖ :=
  (kohnNirenbergChirpEquiv d).norm_map f

/-- Inner-product preservation of `kohnNirenbergChirpEquiv`. -/
theorem inner_kohnNirenbergChirpEquiv (d : ℕ) (f g : L2Phase d) :
    ⟪kohnNirenbergChirpEquiv d f, kohnNirenbergChirpEquiv d g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (kohnNirenbergChirpEquiv d).inner_map_map f g

/-- Fourier-side action of the Kohn–Nirenberg unitary chirp operator:
`𝓕 (kohnNirenbergChirpEquiv d f)` equals
`u ↦ exp(πi ⟪phaseFst u, phaseSnd u⟫) * (𝓕 f)(u)` almost everywhere. -/
theorem fourier_kohnNirenbergChirpEquiv (d : ℕ) (f : L2Phase d) :
    (⇑(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin (d + d))) ℂ
        (kohnNirenbergChirpEquiv d f)) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      fun u ↦ Complex.exp (Real.pi * Complex.I * (⟪phaseFst u, phaseSnd u⟫_ℝ : ℂ)) *
        (⇑(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin (d + d))) ℂ f) u) := by
  have hF : Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin (d + d))) ℂ
      (kohnNirenbergChirpEquiv d f) =
      kohnNirenbergSymbol d •
        Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin (d + d))) ℂ f :=
    Lp.fourier_fourierMultiplierCLM (F := ℂ) (kohnNirenbergSymbol d) f
  rw [hF]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (kohnNirenbergSymbol d)
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin (d + d))) ℂ f),
    coeFn_kohnNirenbergSymbol d] with u h1 h2
  rw [h1, Pi.smul_apply', smul_eq_mul, h2]

end KohnNirenbergChirp

/-! ### 4. Concrete non-vacuity witness on `d = 1` -/

section Witness

/- Concrete non-vacuity witness on `d = 1`: the normalized Schwartz Gaussian
`g₁(z) = exp(-(π / 2) ‖z‖²)` has unit `L²` norm, its `sympFourierLp` transform has unit norm,
is nonzero, agrees almost everywhere with the dual Gaussian `z ↦ 2 * exp(-2π ‖z‖²)`, satisfies
symplectic Fourier involution, and `kohnNirenbergChirpEquiv 1` preserves its unit norm. -/
private theorem sympFourierLp_gaussian_witness :
    let b : ℂ := ((Real.pi / 2 : ℝ) : ℂ)
    let hb : 0 < b.re := by simpa [b] using half_pos Real.pi_pos
    let g₁ : SchwartzMap (EuclideanSpace ℝ (Fin (1 + 1))) ℂ := SchwartzMap.gaussian hb
    let f₁ : L2Phase 1 := g₁.toLp 2
    ‖f₁‖ = 1 ∧ f₁ ≠ 0 ∧
      ‖sympFourierLp f₁‖ = 1 ∧ sympFourierLp f₁ ≠ 0 ∧
      (⇑(sympFourierLp f₁) : EuclideanSpace ℝ (Fin (1 + 1)) → ℂ) =ᵐ[volume]
        (fun z ↦ (2 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * (‖z‖ : ℂ) ^ 2)) ∧
      sympFourierLp (sympFourierLp f₁) = f₁ ∧
      ‖kohnNirenbergChirpEquiv 1 f₁‖ = 1 := by
  intro b hb g₁ f₁
  have hnorm_sq : ‖f₁‖ ^ 2 = 1 := by
    rw [norm_sq_L2_eq_integral]
    have hcoe : (fun z : EuclideanSpace ℝ (Fin (1 + 1)) ↦
        ‖(⇑f₁ : EuclideanSpace ℝ (Fin (1 + 1)) → ℂ) z‖ ^ 2) =ᵐ[volume]
        fun z ↦ Real.exp (-Real.pi * ‖z‖ ^ 2) := by
      filter_upwards [g₁.coeFn_toLp 2 volume] with z hz
      rw [hz, show g₁ z = ((Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) : ℝ) : ℂ) by
        dsimp only [g₁, b]; rw [SchwartzMap.gaussian_apply, Complex.ofReal_exp]; push_cast; ring]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [integral_congr_ae hcoe, GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos]
    rw [finrank_euclideanSpace_fin, div_self Real.pi_ne_zero, Real.one_rpow]
  have hnorm : ‖f₁‖ = 1 := by
    nlinarith [norm_nonneg f₁]
  have hf_ne : f₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hsf_norm : ‖sympFourierLp f₁‖ = 1 := by
    rw [norm_sympFourierLp, hnorm]
  have hsf_ne : sympFourierLp f₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hsf_norm; exact zero_ne_one hsf_norm
  have hdual : (⇑(sympFourierLp f₁) : EuclideanSpace ℝ (Fin (1 + 1)) → ℂ) =ᵐ[volume]
      (fun z ↦ (2 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * (‖z‖ : ℂ) ^ 2)) := by
    filter_upwards [coeFn_sympFourierLp_schwartz g₁] with z hz
    rw [hz]
    change sympFourierFun (SchwartzMap.gaussian hb :
      EuclideanSpace ℝ (Fin (1 + 1)) → ℂ) z = _
    rw [sympFourierFun_gaussian hb z]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdiv : (Real.pi : ℂ) / b = 2 := by
      dsimp only [b]; push_cast; field_simp [hpi]
    rw [hdiv, Nat.cast_one, Complex.cpow_one]
    congr 2
    dsimp only [b]; push_cast; field_simp [hpi]
  exact ⟨hnorm, hf_ne, hsf_norm, hsf_ne, hdual, sympFourierLp_sympFourierLp f₁,
    (norm_kohnNirenbergChirpEquiv 1 f₁).trans hnorm⟩

end Witness

end PaperLib.WeylTransform
