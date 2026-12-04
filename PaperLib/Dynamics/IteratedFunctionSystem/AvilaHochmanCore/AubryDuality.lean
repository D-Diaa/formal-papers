module

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Aubry–André Fourier Duality for the Almost Mathieu Operator

Foundations (under standard Lean axioms) for Aubry–André Fourier duality of the Almost Mathieu
family on $\ell^2(\mathbb{Z}; \mathbb{C})$ and its direct-integral representation over the phase
circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$.

## Main definitions

- Circle and lattice Hilbert spaces: `PaperLib.Dynamics.AvilaHochmanCore.unitCircleHaar`,
  `PaperLib.Dynamics.AvilaHochmanCore.UnitCircleL2`, `PaperLib.Dynamics.AvilaHochmanCore.SeqL2`,
  `PaperLib.Dynamics.AvilaHochmanCore.FiberSpace`, `PaperLib.Dynamics.AvilaHochmanCore.GridL2`.
- Circle and direct-integral operators: `PaperLib.Dynamics.AvilaHochmanCore.fourierCircleEquivL2Z`,
  `PaperLib.Dynamics.AvilaHochmanCore.circleMulOp`,
  `PaperLib.Dynamics.AvilaHochmanCore.circleCosSymbol`,
  `PaperLib.Dynamics.AvilaHochmanCore.circleTranslate`,
  `PaperLib.Dynamics.AvilaHochmanCore.phaseTwist`,
  `PaperLib.Dynamics.AvilaHochmanCore.circleAlmostMathieuOp`,
  `PaperLib.Dynamics.AvilaHochmanCore.aubryDualPotential`,
  `PaperLib.Dynamics.AvilaHochmanCore.aubryDualOperator`,
  `PaperLib.Dynamics.AvilaHochmanCore.fiberFourierBasis`,
  `PaperLib.Dynamics.AvilaHochmanCore.fiberwiseOp`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieuCircleFamily`,
  `PaperLib.Dynamics.AvilaHochmanCore.directIntegralAMO`,
  `PaperLib.Dynamics.AvilaHochmanCore.aubryUnitaryIntertwiner`.

## Main results

- `PaperLib.Dynamics.AvilaHochmanCore.fourierCircleEquivL2Z_conj_circleAlmostMathieuOp`:
  single-fiber Fourier intertwining between the circle and lattice Almost Mathieu operators.
- `PaperLib.Dynamics.AvilaHochmanCore.aubryDuality_operator_intertwine`:
  exact unitary Aubry–André intertwining on $L^2(\mathbb{T}; \ell^2(\mathbb{Z}))$.

## References

- S. Aubry and G. André, *Analyticity breaking and Anderson localization in incommensurate
  lattices*, Ann. Israel Phys. Soc. **3** (1980), 133–164.
- J. Puig, *Cantor spectrum for the almost Mathieu operator*, Comm. Math. Phys. **244**
  (2004), no. 2, 297–309.
- A. Avila and S. Jitomirskaya, *The Ten Martini Problem*, Ann. of Math. (2) **170** (2009),
  no. 1, 303–342.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace PaperLib.Dynamics.AvilaHochmanCore

private local instance instFactZeroLtOneAubry : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Canonical normalized Haar probability measure on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
noncomputable abbrev unitCircleHaar : Measure (AddCircle (1 : ℝ)) :=
  @AddCircle.haarAddCircle (1 : ℝ) ⟨zero_lt_one⟩

/-- Hilbert space $L^2(\mathbb{T}; \mathbb{C})$ with respect to `unitCircleHaar`. -/
abbrev UnitCircleL2 : Type := Lp ℂ 2 unitCircleHaar

/-- Hilbert space $\ell^2(\mathbb{Z}; \mathbb{C})$ of square-summable complex sequences. -/
abbrev SeqL2 : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- Hilbert space $L^2(\mathbb{T}; \ell^2(\mathbb{Z}; \mathbb{C}))$ of square-integrable
lattice-valued fields on the phase circle. -/
abbrev FiberSpace : Type := Lp SeqL2 2 unitCircleHaar

/-- Hilbert space $\ell^2(\mathbb{Z} \times \mathbb{Z}; \mathbb{C})$ of square-summable
two-dimensional lattice sequences. -/
abbrev GridL2 : Type := lp (fun _ : ℤ × ℤ ↦ ℂ) 2

private lemma conjStarAlgEquiv_apply_eq {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) (x : H₂) :
    e.conjStarAlgEquiv A x = e (A (e.symm x)) := rfl

private lemma norm_exp_two_pi_I_mul (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * (r : ℂ) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma exp_two_pi_I_mul_add (a b : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * a) * Complex.exp (2 * Real.pi * Complex.I * b) =
      Complex.exp (2 * Real.pi * Complex.I * (a + b)) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma two_mul_cos_two_pi_eq (lam r : ℝ) :
    ((2 * lam * Real.cos (2 * Real.pi * r) : ℝ) : ℂ) =
      (lam : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * r) +
        Complex.exp (2 * Real.pi * Complex.I * (-r : ℝ))) := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * (r : ℂ) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (2 : ℂ) * Real.pi * Complex.I * ((-r : ℝ) : ℂ) =
      -((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast; ring

/-! ### 1. Unitary Discrete-to-Circle Fourier Isomorphism and Circle Operators -/

/-- Canonical unitary linear isometry equivalence
$L^2(\mathbb{T}; \mathbb{C}) \simeq \ell^2(\mathbb{Z}; \mathbb{C})$ sending $e_n(\theta) =
e^{2\pi i n \theta}$ to $\delta_n$. -/
noncomputable def fourierCircleEquivL2Z : UnitCircleL2 ≃ₗᵢ[ℂ] SeqL2 :=
  (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩).repr

lemma fourierCircleEquivL2Z_def :
    fourierCircleEquivL2Z = (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩).repr := by rfl

@[simp, grind =]
lemma fourierCircleEquivL2Z_apply (f : UnitCircleL2) (n : ℤ) :
    fourierCircleEquivL2Z f n = fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n := by
  rw [fourierCircleEquivL2Z_def, fourierBasis_repr]

@[grind =]
lemma fourierCircleEquivL2Z_fourierBasis (n : ℤ) :
    fourierCircleEquivL2Z (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n) =
      lp.single 2 n (1 : ℂ) := by
  rw [fourierCircleEquivL2Z_def, HilbertBasis.repr_self]

@[simp, grind =]
lemma fourierCircleEquivL2Z_symm_single (n : ℤ) :
    fourierCircleEquivL2Z.symm (lp.single 2 n (1 : ℂ)) =
      @fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n := by
  rw [fourierCircleEquivL2Z_def, HilbertBasis.repr_symm_single]

private lemma memLp_circleMul (φ : C(AddCircle (1 : ℝ), ℂ)) (f : UnitCircleL2) :
    MemLp (fun z ↦ φ z * f z) 2 unitCircleHaar :=
  (Lp.memLp f).of_le_mul (c := ‖φ‖)
    (φ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun z ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm z) (norm_nonneg _))

/-- Pointwise multiplication operator $M_\varphi$ by $\varphi \in C(\mathbb{T}, \mathbb{C})$ on
$L^2(\mathbb{T}; \mathbb{C})$. -/
noncomputable def circleMulOp (φ : C(AddCircle (1 : ℝ), ℂ)) : UnitCircleL2 →L[ℂ] UnitCircleL2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_circleMul φ f).toLp _
      map_add' := fun f₁ f₂ ↦
        (MemLp.toLp_congr _ _ ((Lp.coeFn_add f₁ f₂).mono fun z hz ↦ by
          dsimp only [Pi.add_apply] at hz ⊢; rw [hz, mul_add])).trans
          (MemLp.toLp_add (memLp_circleMul φ f₁) (memLp_circleMul φ f₂))
      map_smul' := fun c f ↦
        (MemLp.toLp_congr _ _ ((Lp.coeFn_smul c f).mono fun z hz ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul] at hz ⊢; rw [hz]; ring)).trans
          (MemLp.toLp_const_smul c (memLp_circleMul φ f)) }
    ‖φ‖ fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp, Lp.norm_def]
      simpa [ENNReal.toReal_mul, ENNReal.smul_def] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp f).eLpNorm_ne_top)
        (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ‖φ‖₊)
          (g := (f : AddCircle (1 : ℝ) → ℂ))
          (memLp_circleMul φ f).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
            rw [← NNReal.coe_le_coe]; push_cast; rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm z) (norm_nonneg _)) 2)

lemma circleMulOp_coeFn (φ : C(AddCircle (1 : ℝ), ℂ)) (f : UnitCircleL2) :
    circleMulOp φ f =ᵐ[unitCircleHaar] fun z ↦ φ z * f z :=
  MemLp.coeFn_toLp (memLp_circleMul φ f)

private lemma circleMulOp_eq_of_ae {φ : C(AddCircle (1 : ℝ), ℂ)} {f g : UnitCircleL2}
    (heq : (fun z ↦ φ z * f z) =ᵐ[unitCircleHaar] g) : circleMulOp φ f = g :=
  Lp.ext_iff.mpr ((circleMulOp_coeFn φ f).trans heq)

@[simp, grind =]
lemma circleMulOp_one :
    circleMulOp (1 : C(AddCircle (1 : ℝ), ℂ)) = ContinuousLinearMap.id ℂ UnitCircleL2 := by
  ext1 f; exact circleMulOp_eq_of_ae (Eventually.of_forall fun _ ↦ one_mul _)

@[simp, grind =]
lemma circleMulOp_zero : circleMulOp (0 : C(AddCircle (1 : ℝ), ℂ)) = 0 := by
  ext1 f
  exact circleMulOp_eq_of_ae (g := (0 : UnitCircleL2))
    ((Lp.coeFn_zero ℂ 2 unitCircleHaar).mono fun _ hz ↦ by rw [hz]; simp)

@[simp, grind =]
lemma circleMulOp_add (φ ψ : C(AddCircle (1 : ℝ), ℂ)) :
    circleMulOp (φ + ψ) = circleMulOp φ + circleMulOp ψ := by
  ext1 f; rw [add_apply]
  refine circleMulOp_eq_of_ae ?_
  filter_upwards [Lp.coeFn_add (circleMulOp φ f) (circleMulOp ψ f),
    circleMulOp_coeFn φ f, circleMulOp_coeFn ψ f] with z ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]; simp [add_mul]

@[simp, grind =]
lemma circleMulOp_smul (c : ℂ) (φ : C(AddCircle (1 : ℝ), ℂ)) :
    circleMulOp (c • φ) = c • circleMulOp φ := by
  ext1 f; rw [smul_apply]
  refine circleMulOp_eq_of_ae ?_
  filter_upwards [Lp.coeFn_smul c (circleMulOp φ f), circleMulOp_coeFn φ f] with z hs h1
  rw [hs, Pi.smul_apply, smul_eq_mul, h1]; simp [mul_assoc]

/-- Multiplicativity of circle multiplication operators:
$M_{\varphi \psi} = M_\varphi \circ M_\psi$. -/
lemma circleMulOp_mul (φ ψ : C(AddCircle (1 : ℝ), ℂ)) :
    circleMulOp (φ * ψ) = circleMulOp φ ∘L circleMulOp ψ := by
  ext1 f; rw [ContinuousLinearMap.comp_apply]
  refine circleMulOp_eq_of_ae ?_
  filter_upwards [circleMulOp_coeFn φ (circleMulOp ψ f), circleMulOp_coeFn ψ f] with z h1 h2
  rw [h1, h2]; simp [mul_assoc]

/-- Adjoint of a circle multiplication operator: $(M_\varphi)^* = M_{\bar{\varphi}}$. -/
lemma adjoint_circleMulOp (φ : C(AddCircle (1 : ℝ), ℂ)) :
    ContinuousLinearMap.adjoint (circleMulOp φ) = circleMulOp (star φ) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (circleMulOp (star φ)) (circleMulOp φ)).mpr
    fun u v ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [circleMulOp_coeFn (star φ) u, circleMulOp_coeFn φ v] with z h1 h2
  rw [h1, h2]; simp only [RCLike.inner_apply, ContinuousMap.star_apply, RCLike.star_def,
    map_mul, Complex.conj_conj]; ring

/-- Multiplication by the Fourier character $e_k(\theta) = e^{2\pi i k \theta}$ shifts the Fourier
basis index by $+k$. -/
theorem circleMulOp_fourier (k n : ℤ) :
    circleMulOp (fourier (T := (1 : ℝ)) k) (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n) =
      @fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ (k + n) := by
  refine circleMulOp_eq_of_ae ?_
  simp only [coe_fourierBasis]
  filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 n,
    coeFn_fourierLp (T := (1 : ℝ)) 2 (k + n)] with z hn hkn
  rw [hn, hkn, fourier_add]

/-- Pointwise Fourier-space shift identity:
$(M_{e^{2\pi i k (\cdot)}} f)^{\wedge}(n) = \hat{f}(n - k)$. -/
theorem fourierCircleEquivL2Z_circleMulOp_fourier (k : ℤ) (f : UnitCircleL2) (n : ℤ) :
    fourierCircleEquivL2Z (circleMulOp (fourier (T := (1 : ℝ)) k) f) n =
      fourierCircleEquivL2Z f (n - k) := by
  rw [fourierCircleEquivL2Z_def, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_circleMulOp]
  have hstar : star (fourier (T := (1 : ℝ)) k) = fourier (T := (1 : ℝ)) (-k) := by
    ext z; simp
  rw [hstar, circleMulOp_fourier (-k) n, show -k + n = n - k by omega]

/-- Multiplication by $e^{2\pi i \theta}$ shifts Fourier coefficients right:
$(M_{e^{2\pi i \cdot}} f)^{\wedge}(n) = \hat{f}(n - 1)$. -/
theorem fourierCircleEquivL2Z_circleMulOp_fourier_one (f : UnitCircleL2) (n : ℤ) :
    fourierCircleEquivL2Z (circleMulOp (fourier (T := (1 : ℝ)) 1) f) n =
      fourierCircleEquivL2Z f (n - 1) :=
  fourierCircleEquivL2Z_circleMulOp_fourier 1 f n

/-- Multiplication by $e^{-2\pi i \theta}$ shifts Fourier coefficients left:
$(M_{e^{-2\pi i \cdot}} f)^{\wedge}(n) = \hat{f}(n + 1)$. -/
theorem fourierCircleEquivL2Z_circleMulOp_fourier_neg_one (f : UnitCircleL2) (n : ℤ) :
    fourierCircleEquivL2Z (circleMulOp (fourier (T := (1 : ℝ)) (-1)) f) n =
      fourierCircleEquivL2Z f (n + 1) := by
  simpa [sub_neg_eq_add] using fourierCircleEquivL2Z_circleMulOp_fourier (-1) f n

/-- Operator intertwining between multiplication by $e^{2\pi i \theta}$ on $L^2(\mathbb{T})$ and
the right bilateral shift on $\ell^2(\mathbb{Z})$. -/
theorem fourierCircleEquivL2Z_conj_circleMulOp_fourier_one :
    fourierCircleEquivL2Z.conjStarAlgEquiv (circleMulOp (fourier (T := (1 : ℝ)) 1)) =
      JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap := by
  ext1 u; refine lp.ext (funext fun n ↦ ?_)
  rw [conjStarAlgEquiv_apply_eq, fourierCircleEquivL2Z_circleMulOp_fourier_one,
    fourierCircleEquivL2Z.apply_symm_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, JacobiOperator.bilateralShift_symm_apply]

/-- Operator intertwining between multiplication by $e^{-2\pi i \theta}$ on $L^2(\mathbb{T})$ and
the left bilateral shift on $\ell^2(\mathbb{Z})$. -/
theorem fourierCircleEquivL2Z_conj_circleMulOp_fourier_neg_one :
    fourierCircleEquivL2Z.conjStarAlgEquiv (circleMulOp (fourier (T := (1 : ℝ)) (-1))) =
      JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap := by
  ext1 u; refine lp.ext (funext fun n ↦ ?_)
  rw [conjStarAlgEquiv_apply_eq, fourierCircleEquivL2Z_circleMulOp_fourier_neg_one,
    fourierCircleEquivL2Z.apply_symm_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, JacobiOperator.bilateralShift_apply]

/-- Continuous symbol $2\cos(2\pi\theta) = e^{2\pi i \theta} + e^{-2\pi i \theta}$ on
$\mathbb{T}$. -/
noncomputable def circleCosSymbol : C(AddCircle (1 : ℝ), ℂ) :=
  fourier (T := (1 : ℝ)) 1 + fourier (T := (1 : ℝ)) (-1)

lemma circleCosSymbol_def :
    circleCosSymbol = fourier (T := (1 : ℝ)) 1 + fourier (T := (1 : ℝ)) (-1) := by rfl

@[simp, grind =]
lemma circleCosSymbol_coe (t : ℝ) :
    circleCosSymbol (t : AddCircle (1 : ℝ)) = ((2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) := by
  rw [circleCosSymbol_def, ContinuousMap.add_apply]
  simp only [fourier_coe_apply, Int.cast_one, Int.cast_neg, mul_one]
  simpa using (two_mul_cos_two_pi_eq 1 t).symm

/-- Pointwise Fourier-space multiplication identity for $2\cos(2\pi\theta)$:
$(M_{2\cos(2\pi\cdot)} f)^{\wedge}(n) = \hat{f}(n - 1) + \hat{f}(n + 1)$. -/
theorem fourierCircleEquivL2Z_circleMulOp_cos (f : UnitCircleL2) (n : ℤ) :
    fourierCircleEquivL2Z (circleMulOp circleCosSymbol f) n =
      fourierCircleEquivL2Z f (n - 1) + fourierCircleEquivL2Z f (n + 1) := by
  rw [circleCosSymbol_def, circleMulOp_add, add_apply, map_add,
    lp.coeFn_add, Pi.add_apply, fourierCircleEquivL2Z_circleMulOp_fourier_one,
    fourierCircleEquivL2Z_circleMulOp_fourier_neg_one]

/-- Unitary conjugation of multiplication by $2\cos(2\pi\theta)$ on $L^2(\mathbb{T})$ equals
the free discrete Laplacian `JacobiOperator.discreteSchrodinger 0` on $\ell^2(\mathbb{Z})$. -/
theorem fourierCircleEquivL2Z_conj_circleMulOp_cos :
    fourierCircleEquivL2Z.conjStarAlgEquiv (circleMulOp circleCosSymbol) =
      JacobiOperator.discreteSchrodinger 0 := by
  ext1 u; refine lp.ext (funext fun n ↦ ?_)
  rw [conjStarAlgEquiv_apply_eq, fourierCircleEquivL2Z_circleMulOp_cos,
    fourierCircleEquivL2Z.apply_symm_apply, JacobiOperator.discreteSchrodinger_apply]
  simp only [lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero]
  ring

private noncomputable def circleTranslateIso (α : ℝ) : UnitCircleL2 →ₗᵢ[ℂ] UnitCircleL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z : AddCircle (1 : ℝ) ↦ z + (α : AddCircle (1 : ℝ)))
    (measurePreserving_add_right unitCircleHaar (α : AddCircle (1 : ℝ)))

private lemma circleTranslateIso_coeFn (α : ℝ) (f : UnitCircleL2) :
    circleTranslateIso α f =ᵐ[unitCircleHaar] fun z : AddCircle (1 : ℝ) ↦
      f (z + (α : AddCircle (1 : ℝ))) := by
  dsimp [circleTranslateIso]
  exact Lp.coeFn_compMeasurePreserving f
    (measurePreserving_add_right unitCircleHaar (α : AddCircle (1 : ℝ)))

private lemma circleTranslateIso_comp_neg (α : ℝ) (f : UnitCircleL2) :
    circleTranslateIso α (circleTranslateIso (-α) f) = f := by
  refine Lp.ext_iff.mpr ?_
  have h2 := (circleTranslateIso_coeFn (-α) f).comp_tendsto
    (measurePreserving_add_right unitCircleHaar
      (α : AddCircle (1 : ℝ))).quasiMeasurePreserving.tendsto_ae
  filter_upwards [circleTranslateIso_coeFn α (circleTranslateIso (-α) f), h2] with z hz1 hz2
  dsimp only [Function.comp_apply] at hz2
  rw [hz1, hz2, add_assoc, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero, add_zero]

/-- Unitary circle translation operator $(T_\alpha f)(\theta) = f(\theta + \alpha)$ on
$L^2(\mathbb{T}; \mathbb{C})$. -/
noncomputable def circleTranslate (α : ℝ) : UnitCircleL2 ≃ₗᵢ[ℂ] UnitCircleL2 where
  toFun := circleTranslateIso α
  invFun := circleTranslateIso (-α)
  left_inv f := by simpa using circleTranslateIso_comp_neg (-α) f
  right_inv := circleTranslateIso_comp_neg α
  map_add' := map_add (circleTranslateIso α)
  map_smul' := map_smul (circleTranslateIso α)
  norm_map' := (circleTranslateIso α).norm_map

lemma circleTranslate_coeFn (α : ℝ) (f : UnitCircleL2) :
    circleTranslate α f =ᵐ[unitCircleHaar] fun z : AddCircle (1 : ℝ) ↦
      f (z + (α : AddCircle (1 : ℝ))) :=
  circleTranslateIso_coeFn α f

@[simp, grind =]
lemma circleTranslate_symm_apply (α : ℝ) (f : UnitCircleL2) :
    (circleTranslate α).symm f = circleTranslate (-α) f := by
  apply (circleTranslate α).injective
  rw [(circleTranslate α).apply_symm_apply]
  exact (circleTranslateIso_comp_neg α f).symm

private lemma fourier_add_apply (n : ℤ) (z w : AddCircle (1 : ℝ)) :
    fourier (T := (1 : ℝ)) n (z + w) =
      fourier (T := (1 : ℝ)) n w * fourier (T := (1 : ℝ)) n z := by
  induction z using QuotientAddGroup.induction_on with
  | H t =>
    induction w using QuotientAddGroup.induction_on with
    | H s =>
      rw [← AddCircle.coe_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]
      congr 1; push_cast; ring

/-- Action of circle translation $T_\alpha$ on the Fourier basis $e_n$. -/
theorem circleTranslate_fourierBasis (α : ℝ) (n : ℤ) :
    circleTranslate α (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n) =
      fourier (T := (1 : ℝ)) n (α : AddCircle (1 : ℝ)) •
        @fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n := by
  refine Lp.ext_iff.mpr ?_
  have hcomp :
      (fun z : AddCircle (1 : ℝ) ↦
        (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n : AddCircle (1 : ℝ) → ℂ)
          (z + (α : AddCircle (1 : ℝ)))) =ᵐ[unitCircleHaar]
      (fun z : AddCircle (1 : ℝ) ↦
        fourier (T := (1 : ℝ)) n (z + (α : AddCircle (1 : ℝ)))) := by
    rw [coe_fourierBasis]
    exact (coeFn_fourierLp (T := (1 : ℝ)) 2 n).comp_tendsto
      (measurePreserving_add_right unitCircleHaar
        (α : AddCircle (1 : ℝ))).quasiMeasurePreserving.tendsto_ae
  filter_upwards [circleTranslate_coeFn α (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n),
    Lp.coeFn_smul (fourier (T := (1 : ℝ)) n (α : AddCircle (1 : ℝ)))
      (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n),
    coeFn_fourierLp (T := (1 : ℝ)) 2 n, hcomp] with z htr hsm hn hcmp
  rw [coe_fourierBasis] at htr hsm hcmp ⊢
  rw [htr, hsm, Pi.smul_apply, smul_eq_mul, hn, hcmp, fourier_add_apply]

private lemma memLp_phaseTwist (x : ℝ) (u : SeqL2) :
    Memℓp (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * n * x) * u n) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have h : (fun n : ℤ ↦ ‖Complex.exp (2 * Real.pi * Complex.I * n * x) * u n‖ ^
      (2 : ℝ≥0∞).toReal) = fun n : ℤ ↦ ‖u n‖ ^ (2 : ℝ≥0∞).toReal := funext fun n ↦ by
    rw [norm_mul, mul_assoc (2 * Real.pi * Complex.I),
      show ((n : ℂ) * (x : ℂ)) = ((n * x : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul, one_mul]
  rw [h]; exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp u.2

/-- Unitary diagonal phase twist $(D_x u)_n = e^{2\pi i n x} u_n$ on $\ell^2(\mathbb{Z})$. -/
noncomputable def phaseTwist (x : ℝ) : SeqL2 ≃ₗᵢ[ℂ] SeqL2 where
  toFun u := ⟨_, memLp_phaseTwist x u⟩
  invFun u := ⟨_, memLp_phaseTwist (-x) u⟩
  left_inv u := by
    refine lp.ext (funext fun n ↦ ?_)
    change Complex.exp _ * (Complex.exp _ * u n) = u n
    rw [← mul_assoc, mul_assoc (2 * Real.pi * Complex.I), mul_assoc (2 * Real.pi * Complex.I),
      exp_two_pi_I_mul_add]
    simp
  right_inv u := by
    refine lp.ext (funext fun n ↦ ?_)
    change Complex.exp _ * (Complex.exp _ * u n) = u n
    rw [← mul_assoc, mul_assoc (2 * Real.pi * Complex.I), mul_assoc (2 * Real.pi * Complex.I),
      exp_two_pi_I_mul_add]
    simp
  map_add' u v := by
    refine lp.ext (funext fun n ↦ ?_)
    change Complex.exp _ * (u n + v n) = Complex.exp _ * u n + Complex.exp _ * v n
    rw [mul_add]
  map_smul' c u := by refine lp.ext (funext fun n ↦ ?_); simp [smul_eq_mul]; ring
  norm_map' u := by
    simp only [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    congr 1; refine tsum_congr fun n ↦ ?_
    change ‖Complex.exp _ * u n‖ ^ _ = _
    rw [norm_mul, mul_assoc (2 * Real.pi * Complex.I),
      show ((n : ℂ) * (x : ℂ)) = ((n * x : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul, one_mul]

@[grind =]
lemma phaseTwist_apply (x : ℝ) (u : SeqL2) (n : ℤ) :
    phaseTwist x u n = Complex.exp (2 * Real.pi * Complex.I * n * x) * u n := by rfl

@[simp, grind =]
lemma phaseTwist_symm_apply (x : ℝ) (u : SeqL2) (n : ℤ) :
    (phaseTwist x).symm u n = Complex.exp (2 * Real.pi * Complex.I * n * (-x)) * u n := by
  change Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((-x : ℝ) : ℂ)) * u n = _
  rw [Complex.ofReal_neg]

/-- Fourier intertwining between circle translation $T_\alpha$ and diagonal phase twist
$D_\alpha$: $\mathcal{F} \circ T_\alpha = D_\alpha \circ \mathcal{F}$. -/
theorem fourierCircleEquivL2Z_circleTranslate (α : ℝ) (f : UnitCircleL2) :
    fourierCircleEquivL2Z (circleTranslate α f) = phaseTwist α (fourierCircleEquivL2Z f) := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [phaseTwist_apply, fourierCircleEquivL2Z_def, HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply]
  calc ⟪@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n, circleTranslate α f⟫_ℂ
      = ⟪circleTranslate α
          ((circleTranslate α).symm (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n)),
          circleTranslate α f⟫_ℂ := by rw [(circleTranslate α).apply_symm_apply]
    _ = ⟪(circleTranslate α).symm (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n), f⟫_ℂ :=
        (circleTranslate α).inner_map_map _ f
    _ = ⟪circleTranslate (-α) (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n), f⟫_ℂ := by
        rw [circleTranslate_symm_apply]
    _ = ⟪fourier (T := (1 : ℝ)) n ((-α : ℝ) : AddCircle (1 : ℝ)) •
          @fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n, f⟫_ℂ := by
        rw [circleTranslate_fourierBasis (-α) n]
    _ = star (fourier (T := (1 : ℝ)) n ((-α : ℝ) : AddCircle (1 : ℝ))) *
          ⟪@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n, f⟫_ℂ := inner_smul_left _ _ _
    _ = Complex.exp (2 * Real.pi * Complex.I * n * α) *
          ⟪@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n, f⟫_ℂ := by
        congr 1; rw [fourier_coe_apply, RCLike.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_I, Complex.ofReal_neg, map_neg,
          Complex.conj_ofReal, map_intCast, Complex.ofReal_one, div_one]
        ring

/-- Dual circle difference-multiplication operator on $L^2(\mathbb{T}; \mathbb{C})$:
$(K_{\lambda, \alpha, x} f)(\theta) = 2\cos(2\pi\theta) f(\theta) + \lambda \bigl(e^{2\pi i x}
f(\theta + \alpha) + e^{-2\pi i x} f(\theta - \alpha)\bigr)$. -/
noncomputable def circleAlmostMathieuOp (lam α x : ℝ) : UnitCircleL2 →L[ℂ] UnitCircleL2 :=
  circleMulOp circleCosSymbol +
    (lam : ℂ) •
      (Complex.exp (2 * Real.pi * Complex.I * x) •
          (circleTranslate α).toLinearIsometry.toContinuousLinearMap +
        Complex.exp (-2 * Real.pi * Complex.I * x) •
          (circleTranslate (-α)).toLinearIsometry.toContinuousLinearMap)

lemma circleAlmostMathieuOp_def (lam α x : ℝ) :
    circleAlmostMathieuOp lam α x =
      circleMulOp circleCosSymbol +
        (lam : ℂ) •
          (Complex.exp (2 * Real.pi * Complex.I * x) •
              (circleTranslate α).toLinearIsometry.toContinuousLinearMap +
            Complex.exp (-2 * Real.pi * Complex.I * x) •
              (circleTranslate (-α)).toLinearIsometry.toContinuousLinearMap) := by rfl

/-- Single-fiber Aubry–André Fourier identity: conjugating `circleAlmostMathieuOp lam α x` on
$L^2(\mathbb{T})$ by `fourierCircleEquivL2Z` equals `almostMathieuOperator lam α x` on
$\ell^2(\mathbb{Z})$. -/
theorem fourierCircleEquivL2Z_conj_circleAlmostMathieuOp (lam α x : ℝ) :
    fourierCircleEquivL2Z.conjStarAlgEquiv (circleAlmostMathieuOp lam α x) =
      PaperLib.Dynamics.almostMathieuOperator lam α x := by
  ext1 u; refine lp.ext (funext fun n ↦ ?_)
  rw [conjStarAlgEquiv_apply_eq, circleAlmostMathieuOp_def, add_apply, smul_apply, add_apply,
    smul_apply, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, map_add, map_smul, map_add, map_smul, map_smul,
    fourierCircleEquivL2Z_circleTranslate, fourierCircleEquivL2Z_circleTranslate,
    lp.coeFn_add, Pi.add_apply, fourierCircleEquivL2Z_circleMulOp_cos,
    fourierCircleEquivL2Z.apply_symm_apply]
  simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    phaseTwist_apply, PaperLib.Dynamics.almostMathieuOperator_def,
    PaperLib.Dynamics.qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_apply,
    PaperLib.Dynamics.qpPotential_apply
      (PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam),
    PaperLib.Dynamics.almostMathieuPotentialFun_apply]
  have hcos_re : ((2 * (lam : ℂ) *
      Complex.cos (2 * Real.pi * ((x + (n : ℝ) * α : ℝ) : ℂ))).re : ℂ) =
      (lam : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((x + (n : ℝ) * α : ℝ) : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * ((-(x + (n : ℝ) * α) : ℝ) : ℂ))) := by
    rw [show (2 * (lam : ℂ) *
        Complex.cos (2 * Real.pi * ((x + (n : ℝ) * α : ℝ) : ℂ))) =
        ((2 * lam * Real.cos (2 * Real.pi * (x + (n : ℝ) * α)) : ℝ) : ℂ) by
        rw [show (2 : ℂ) * Real.pi * ((x + (n : ℝ) * α : ℝ) : ℂ) =
            ((2 * Real.pi * (x + (n : ℝ) * α) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos]
        push_cast; ring,
      Complex.ofReal_re, two_mul_cos_two_pi_eq]
  rw [hcos_re,
    mul_assoc (2 * Real.pi * Complex.I) (n : ℂ) α,
    mul_assoc (2 * Real.pi * Complex.I) (n : ℂ) (-α : ℝ),
    ← mul_assoc (Complex.exp _), ← mul_assoc (Complex.exp _),
    exp_two_pi_I_mul_add,
    show -(2 : ℂ) * Real.pi * Complex.I * x = 2 * Real.pi * Complex.I * (-x : ℝ) by
      push_cast; ring,
    exp_two_pi_I_mul_add]
  have h1 : (x : ℂ) + (n : ℂ) * (α : ℂ) = ((x + (n : ℝ) * α : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((-x : ℝ) : ℂ) + (n : ℂ) * ((-α : ℝ) : ℂ) = ((-(x + (n : ℝ) * α) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2]; ring

/-! ### 2. Aubry–André Dual Potential, Direct-Integral Operator, and Unitary Intertwiner -/

/-- Aubry–André dual potential $v_\lambda^*(z) = v_{\lambda^{-1}}(z) =
2\lambda^{-1}\cos(2\pi z) = \lambda^{-2} v_\lambda(z)$. -/
noncomputable def aubryDualPotential (lam : ℝ) (z : ℂ) : ℂ :=
  PaperLib.Dynamics.almostMathieuPotentialFun lam⁻¹ z

lemma aubryDualPotential_def (lam : ℝ) (z : ℂ) :
    aubryDualPotential lam z = PaperLib.Dynamics.almostMathieuPotentialFun lam⁻¹ z := by rfl

@[grind =]
lemma aubryDualPotential_apply (lam : ℝ) (z : ℂ) :
    aubryDualPotential lam z = PaperLib.Dynamics.almostMathieuPotentialFun lam⁻¹ z := by rfl

/-- Relationship between `aubryDualPotential lam` and $\lambda^{-2} v_\lambda$. -/
theorem aubryDualPotential_eq_inv_sq_mul (lam : ℝ) (z : ℂ) :
    aubryDualPotential lam z =
      (lam⁻¹ : ℂ) ^ 2 * PaperLib.Dynamics.almostMathieuPotentialFun lam z := by
  simp only [aubryDualPotential_apply, PaperLib.Dynamics.almostMathieuPotentialFun_apply,
    Complex.ofReal_inv]
  by_cases hlam : lam = 0
  · subst hlam; simp
  · have hlamC : (lam : ℂ)⁻¹ * (lam : ℂ) = 1 :=
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hlam)
    calc (2 * (lam : ℂ)⁻¹ * Complex.cos (2 * Real.pi * z))
        = (lam : ℂ)⁻¹ * ((lam : ℂ)⁻¹ * (lam : ℂ)) * (2 * Complex.cos (2 * Real.pi * z)) := by
            rw [hlamC]; ring
      _ = (lam : ℂ)⁻¹ ^ 2 * (2 * (lam : ℂ) * Complex.cos (2 * Real.pi * z)) := by ring

/-- `aubryDualPotential lam` is an analytic $1$-periodic real potential on every strip
$S_{\delta_0}$ ($\delta_0 > 0$). -/
theorem isAnalyticPotential_aubryDualPotential {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (lam : ℝ) :
    PaperLib.Dynamics.IsAnalyticPotential δ₀ (aubryDualPotential lam) :=
  PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun hδ₀ lam⁻¹

/-- Aubry–André dual Almost Mathieu operator $H_{\lambda^{-1}, \alpha, \theta}$ on
$\ell^2(\mathbb{Z}; \mathbb{C})$. -/
noncomputable def aubryDualOperator (lam α θ : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  PaperLib.Dynamics.almostMathieuOperator lam⁻¹ α θ

lemma aubryDualOperator_def (lam α θ : ℝ) :
    aubryDualOperator lam α θ = PaperLib.Dynamics.almostMathieuOperator lam⁻¹ α θ := by rfl

@[grind =]
lemma aubryDualOperator_apply (lam α θ : ℝ) (ψ : SeqL2) :
    aubryDualOperator lam α θ ψ = PaperLib.Dynamics.almostMathieuOperator lam⁻¹ α θ ψ := by rfl

private lemma memLp_fiberBasisVec (p : ℤ × ℤ) :
    MemLp (fun z : AddCircle (1 : ℝ) ↦
      fourier (T := (1 : ℝ)) p.1 z • (lp.single 2 p.2 (1 : ℂ) : SeqL2)) 2 unitCircleHaar := by
  refine MemLp.of_bound
    (((fourier (T := (1 : ℝ)) p.1).continuous.smul continuous_const).aestronglyMeasurable)
    1 (Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one]
  induction z using QuotientAddGroup.induction_on with
  | H t =>
    rw [fourier_coe_apply, Complex.ofReal_one, div_one,
      show (2 : ℂ) * Real.pi * Complex.I * (p.1 : ℂ) * (t : ℂ) =
        ((2 * Real.pi * (p.1 : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

private noncomputable def fiberBasisVec (p : ℤ × ℤ) : FiberSpace :=
  (memLp_fiberBasisVec p).toLp
    (fun z : AddCircle (1 : ℝ) ↦
      fourier (T := (1 : ℝ)) p.1 z • (lp.single 2 p.2 (1 : ℂ) : SeqL2))

private lemma fiberBasisVec_coeFn (p : ℤ × ℤ) :
    fiberBasisVec p =ᵐ[unitCircleHaar]
      fun z : AddCircle (1 : ℝ) ↦
        fourier (T := (1 : ℝ)) p.1 z • (lp.single 2 p.2 (1 : ℂ) : SeqL2) :=
  MemLp.coeFn_toLp (memLp_fiberBasisVec p)

private lemma orthonormal_fiberBasisVec : Orthonormal ℂ fiberBasisVec := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [L2.inner_def]
  have hint :
      (∫ z : AddCircle (1 : ℝ),
        ⟪(fiberBasisVec p : AddCircle (1 : ℝ) → SeqL2) z,
          (fiberBasisVec q : AddCircle (1 : ℝ) → SeqL2) z⟫_ℂ ∂unitCircleHaar) =
      (∫ z : AddCircle (1 : ℝ),
        star (fourier (T := (1 : ℝ)) p.1 z) * fourier (T := (1 : ℝ)) q.1 z ∂unitCircleHaar) *
        ⟪(lp.single 2 p.2 (1 : ℂ) : SeqL2), (lp.single 2 q.2 (1 : ℂ) : SeqL2)⟫_ℂ := by
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [fiberBasisVec_coeFn p, fiberBasisVec_coeFn q] with z hp hq
    rw [hp, hq, inner_smul_left, inner_smul_right, RCLike.star_def]; ring
  rw [hint]
  have hcircle :
      (∫ z : AddCircle (1 : ℝ),
        star (fourier (T := (1 : ℝ)) p.1 z) * fourier (T := (1 : ℝ)) q.1 z ∂unitCircleHaar) =
      if p.1 = q.1 then 1 else 0 := by
    have hL2 :
        (∫ z : AddCircle (1 : ℝ),
          star (fourier (T := (1 : ℝ)) p.1 z) * fourier (T := (1 : ℝ)) q.1 z ∂unitCircleHaar) =
        ⟪fourierLp (T := (1 : ℝ)) 2 p.1, fourierLp (T := (1 : ℝ)) 2 q.1⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 p.1,
        coeFn_fourierLp (T := (1 : ℝ)) 2 q.1] with z h1 h2
      rw [h1, h2, RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [hL2, (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))) p.1 q.1]
  have hlat :
      ⟪(lp.single 2 p.2 (1 : ℂ) : SeqL2), (lp.single 2 q.2 (1 : ℂ) : SeqL2)⟫_ℂ =
        if p.2 = q.2 then 1 else 0 := by
    rw [lp.inner_single_left, lp.single_apply]
    by_cases h : p.2 = q.2
    · simp [h]
    · simp [h]
  rw [hcircle, hlat]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · simp [Prod.ext h1 h2]
  · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
    simp [h1, h2, hpq]
  · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
    simp [h1, h2, hpq]
  · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
    simp [h1, h2, hpq]

private noncomputable def seqCoordCLM (n : ℤ) : SeqL2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u n).trans (one_mul _).symm.le

private lemma orthogonal_span_fiberBasisVec_eq_bot :
    (Submodule.span ℂ (Set.range fiberBasisVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro Ψ hΨ
  rw [Submodule.mem_orthogonal] at hΨ
  have hae_coord : ∀ n : ℤ, ∀ᵐ z ∂unitCircleHaar, (Ψ z : SeqL2) n = 0 := by
    intro n
    let g : UnitCircleL2 := (seqCoordCLM n).compLp Ψ
    have hg_zero : g = 0 := by
      have hrepr : (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩).repr g = 0 := by
        refine lp.ext (funext fun m ↦ ?_)
        rw [HilbertBasis.repr_apply_apply, L2.inner_def, lp.coeFn_zero, Pi.zero_apply]
        have hinter :
            (∫ z : AddCircle (1 : ℝ),
              ⟪(@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ m : AddCircle (1 : ℝ) → ℂ) z,
                (g : AddCircle (1 : ℝ) → ℂ) z⟫_ℂ ∂unitCircleHaar) =
            ⟪fiberBasisVec (m, n), Ψ⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 m,
            ContinuousLinearMap.coeFn_compLp (seqCoordCLM n) Ψ,
            fiberBasisVec_coeFn (m, n)] with z hm hg hf
          have hseq : seqCoordCLM n (Ψ z) = (Ψ z : SeqL2) n := rfl
          rw [coe_fourierBasis, hm, hg, hf, hseq, inner_smul_left, lp.inner_single_left,
            RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one]
          ring
        rw [hinter]
        exact hΨ (fiberBasisVec (m, n)) (Submodule.subset_span ⟨(m, n), rfl⟩)
      exact (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩).repr.injective (by simpa using hrepr)
    have hzero_ae : (g : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleHaar] 0 := by
      rw [hg_zero]; exact Lp.coeFn_zero ℂ 2 unitCircleHaar
    filter_upwards [ContinuousLinearMap.coeFn_compLp (seqCoordCLM n) Ψ, hzero_ae] with z h1 h2
    exact h1.symm.trans h2
  refine Lp.ext_iff.mpr ?_
  filter_upwards [ae_all_iff.mpr hae_coord, Lp.coeFn_zero SeqL2 2 unitCircleHaar] with z hz hz0
  rw [hz0]; refine lp.ext (funext fun n ↦ ?_); exact hz n

/-- Canonical product Fourier–lattice Hilbert basis
$E_{m, n}(\theta) = e^{2\pi i m \theta} \delta_n$ of $L^2(\mathbb{T}; \ell^2(\mathbb{Z}))$. -/
noncomputable def fiberFourierBasis : HilbertBasis (ℤ × ℤ) ℂ FiberSpace :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_fiberBasisVec orthogonal_span_fiberBasisVec_eq_bot

lemma fiberFourierBasis_coeFn (p : ℤ × ℤ) :
    fiberFourierBasis p =ᵐ[unitCircleHaar]
      fun z : AddCircle (1 : ℝ) ↦
        fourier (T := (1 : ℝ)) p.1 z • (lp.single 2 p.2 (1 : ℂ) : SeqL2) := by
  rw [fiberFourierBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact fiberBasisVec_coeFn p

private lemma memLp_aubryGrid (α x₀ θ₀ : ℝ) (c : GridL2) :
    Memℓp (fun pq : ℤ × ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (pq.2 * x₀ + pq.1 * θ₀ + pq.1 * pq.2 * α)) *
        c (-pq.2, pq.1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  let σ : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun pq ↦ (-pq.2, pq.1)
      invFun := fun mn ↦ (mn.2, -mn.1)
      left_inv := fun ⟨p, q⟩ ↦ by simp
      right_inv := fun ⟨m, n⟩ ↦ by simp }
  have hnorm : ∀ pq : ℤ × ℤ,
      ‖Complex.exp (2 * Real.pi * Complex.I * (pq.2 * x₀ + pq.1 * θ₀ + pq.1 * pq.2 * α)) *
          c (-pq.2, pq.1)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖c (σ pq)‖ ^ (2 : ℝ≥0∞).toReal := fun pq ↦ by
    rw [norm_mul, show (pq.2 * x₀ + pq.1 * θ₀ + pq.1 * pq.2 * α : ℂ) =
        ((pq.2 * x₀ + pq.1 * θ₀ + pq.1 * pq.2 * α : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul, one_mul]
    rfl
  simp_rw [hnorm]
  exact (σ.summable_iff (f := fun mn : ℤ × ℤ ↦ ‖c mn‖ ^ (2 : ℝ≥0∞).toReal)).mpr
    ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp c.2)

private lemma memLp_aubryGrid_symm (α x₀ θ₀ : ℝ) (d : GridL2) :
    Memℓp (fun mn : ℤ × ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (mn.1 * x₀ - mn.2 * θ₀ + mn.1 * mn.2 * α)) *
        d (mn.2, -mn.1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  let τ : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun mn ↦ (mn.2, -mn.1)
      invFun := fun pq ↦ (-pq.2, pq.1)
      left_inv := fun ⟨m, n⟩ ↦ by simp
      right_inv := fun ⟨p, q⟩ ↦ by simp }
  have hnorm : ∀ mn : ℤ × ℤ,
      ‖Complex.exp (2 * Real.pi * Complex.I * (mn.1 * x₀ - mn.2 * θ₀ + mn.1 * mn.2 * α)) *
          d (mn.2, -mn.1)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖d (τ mn)‖ ^ (2 : ℝ≥0∞).toReal := fun mn ↦ by
    rw [norm_mul, show (mn.1 * x₀ - mn.2 * θ₀ + mn.1 * mn.2 * α : ℂ) =
        ((mn.1 * x₀ - mn.2 * θ₀ + mn.1 * mn.2 * α : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul, one_mul]
    rfl
  simp_rw [hnorm]
  exact (τ.summable_iff (f := fun pq : ℤ × ℤ ↦ ‖d pq‖ ^ (2 : ℝ≥0∞).toReal)).mpr
    ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp d.2)

private noncomputable def aubryGridEquiv (α x₀ θ₀ : ℝ) : GridL2 ≃ₗᵢ[ℂ] GridL2 where
  toFun c := ⟨_, memLp_aubryGrid α x₀ θ₀ c⟩
  invFun d := ⟨_, memLp_aubryGrid_symm α x₀ θ₀ d⟩
  left_inv c := by
    refine lp.ext (funext fun ⟨m, n⟩ ↦ ?_)
    dsimp only
    rw [← mul_assoc, exp_two_pi_I_mul_add]
    have h0 : (m * x₀ - n * θ₀ + m * n * α : ℂ) +
        ((-m : ℤ) * x₀ + n * θ₀ + n * (-m : ℤ) * α) = 0 := by push_cast; ring
    rw [h0, mul_zero, Complex.exp_zero, one_mul, neg_neg]
  right_inv d := by
    refine lp.ext (funext fun ⟨p, q⟩ ↦ ?_)
    dsimp only
    rw [← mul_assoc, exp_two_pi_I_mul_add]
    have h0 : (q * x₀ + p * θ₀ + p * q * α : ℂ) +
        ((-q : ℤ) * x₀ - p * θ₀ + (-q : ℤ) * p * α) = 0 := by push_cast; ring
    rw [h0, mul_zero, Complex.exp_zero, one_mul, neg_neg]
  map_add' c₁ c₂ := by
    refine lp.ext (funext fun ⟨p, q⟩ ↦ ?_)
    dsimp only [lp.coeFn_add, Pi.add_apply]
    change Complex.exp _ * (c₁ (-q, p) + c₂ (-q, p)) =
      Complex.exp _ * c₁ (-q, p) + Complex.exp _ * c₂ (-q, p)
    rw [mul_add]
  map_smul' k c := by
    refine lp.ext (funext fun ⟨p, q⟩ ↦ ?_)
    dsimp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change Complex.exp _ * (k * c (-q, p)) = k * (Complex.exp _ * c (-q, p))
    ring
  norm_map' c := by
    simp only [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    let σ : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
      { toFun := fun pq ↦ (-pq.2, pq.1)
        invFun := fun mn ↦ (mn.2, -mn.1)
        left_inv := fun ⟨p, q⟩ ↦ by simp
        right_inv := fun ⟨m, n⟩ ↦ by simp }
    congr 1
    rw [← σ.tsum_eq (fun mn : ℤ × ℤ ↦ ‖c mn‖ ^ (2 : ℝ≥0∞).toReal)]
    congr 1; refine funext fun ⟨p, q⟩ ↦ ?_
    change ‖Complex.exp _ * c (-q, p)‖ ^ _ = ‖c (-q, p)‖ ^ _
    rw [norm_mul, show (q * x₀ + p * θ₀ + p * q * α : ℂ) =
        ((q * x₀ + p * θ₀ + p * q * α : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul, one_mul]

/-- Unitary Aubry–André intertwiner $\mathcal{U}_{\alpha, x_0, \theta_0}$ on
$L^2(\mathbb{T}; \ell^2(\mathbb{Z}))$, mapping the product Fourier–lattice basis vector
$E_{m, n}$ to $e^{2\pi i (-m x_0 + n \theta_0 - m n \alpha)} E_{n, -m}$. -/
noncomputable def aubryUnitaryIntertwiner (α x₀ θ₀ : ℝ) : FiberSpace ≃ₗᵢ[ℂ] FiberSpace :=
  fiberFourierBasis.repr.trans ((aubryGridEquiv α x₀ θ₀).trans fiberFourierBasis.repr.symm)

private lemma aubryUnitaryIntertwiner_def (α x₀ θ₀ : ℝ) :
    aubryUnitaryIntertwiner α x₀ θ₀ =
      fiberFourierBasis.repr.trans
        ((aubryGridEquiv α x₀ θ₀).trans fiberFourierBasis.repr.symm) := by rfl

/-- Action of `aubryUnitaryIntertwiner α x₀ θ₀` on `fiberFourierBasis (m, n)`. -/
theorem aubryUnitaryIntertwiner_basis (α x₀ θ₀ : ℝ) (m n : ℤ) :
    aubryUnitaryIntertwiner α x₀ θ₀ (fiberFourierBasis (m, n)) =
      Complex.exp (2 * Real.pi * Complex.I * (-m * x₀ + n * θ₀ - m * n * α)) •
        fiberFourierBasis (n, -m) := by
  rw [aubryUnitaryIntertwiner_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self]
  have hgrid :
      aubryGridEquiv α x₀ θ₀ (lp.single 2 (m, n) (1 : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (-m * x₀ + n * θ₀ - m * n * α)) •
          (lp.single 2 (n, -m) (1 : ℂ) : GridL2) := by
    refine lp.ext (funext fun ⟨p, q⟩ ↦ ?_)
    change Complex.exp (2 * Real.pi * Complex.I * (q * x₀ + p * θ₀ + p * q * α)) *
        (lp.single 2 (m, n) (1 : ℂ) : GridL2) (-q, p) =
      Complex.exp (2 * Real.pi * Complex.I * (-m * x₀ + n * θ₀ - m * n * α)) *
        (lp.single 2 (n, -m) (1 : ℂ) : GridL2) (p, q)
    simp only [lp.single_apply, Pi.single_apply]
    by_cases h : p = n ∧ q = -m
    · rcases h with ⟨rfl, rfl⟩
      simp only [neg_neg, ↓reduceIte, mul_one]
      congr 1; push_cast; ring
    · have h1 : ¬ ((-q, p) = (m, n)) := fun heq ↦ h ⟨(Prod.ext_iff.mp heq).2,
        by have := (Prod.ext_iff.mp heq).1; omega⟩
      have h2 : ¬ ((p, q) = (n, -m)) := fun heq ↦ h (Prod.ext_iff.mp heq)
      simp [h1, h2]
  rw [hgrid, map_smul, HilbertBasis.repr_symm_single]

/-- `aubryUnitaryIntertwiner α x₀ θ₀` fixes the vacuum basis vector
$E_{0, 0}(\theta) = \delta_0$. -/
@[simp, grind =]
theorem aubryUnitaryIntertwiner_origin (α x₀ θ₀ : ℝ) :
    aubryUnitaryIntertwiner α x₀ θ₀ (fiberFourierBasis (0, 0)) =
      fiberFourierBasis (0, 0) := by
  simpa using aubryUnitaryIntertwiner_basis α x₀ θ₀ 0 0

private lemma memLp_fiberwiseOp (A : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2))
    (Ψ : FiberSpace) : MemLp (fun z ↦ A z (Ψ z)) 2 unitCircleHaar := by
  refine (Lp.memLp Ψ).of_le_mul (c := ‖A‖) ?_ (Eventually.of_forall fun z ↦ ?_)
  · exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := SeqL2)
      (F := SeqL2)).continuous.comp_aestronglyMeasurable
      (A.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable Ψ))
  · exact (A z).le_opNorm (Ψ z) |>.trans
      (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm z) (norm_nonneg _))

/-- Fiberwise bounded operator on $L^2(\mathbb{T}; \ell^2(\mathbb{Z}))$ induced by a continuous
operator-valued loop $A \in C(\mathbb{T}, \mathcal{B}(\ell^2(\mathbb{Z})))$. -/
noncomputable def fiberwiseOp (A : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)) :
    FiberSpace →L[ℂ] FiberSpace :=
  LinearMap.mkContinuous
    { toFun := fun Ψ ↦ (memLp_fiberwiseOp A Ψ).toLp _
      map_add' := fun Ψ₁ Ψ₂ ↦
        (MemLp.toLp_congr _ _ ((Lp.coeFn_add Ψ₁ Ψ₂).mono fun z hz ↦ by
          dsimp only [Pi.add_apply] at hz ⊢; rw [hz, map_add])).trans
          (MemLp.toLp_add (memLp_fiberwiseOp A Ψ₁) (memLp_fiberwiseOp A Ψ₂))
      map_smul' := fun c Ψ ↦
        (MemLp.toLp_congr _ _ ((Lp.coeFn_smul c Ψ).mono fun z hz ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul] at hz ⊢; rw [hz, map_smul])).trans
          (MemLp.toLp_const_smul c (memLp_fiberwiseOp A Ψ)) }
    ‖A‖ fun Ψ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp, Lp.norm_def]
      simpa [ENNReal.toReal_mul, ENNReal.smul_def] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp Ψ).eLpNorm_ne_top)
        (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ‖A‖₊)
          (g := (Ψ : AddCircle (1 : ℝ) → SeqL2))
          (memLp_fiberwiseOp A Ψ).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
            rw [← NNReal.coe_le_coe]; push_cast
            exact (A z).le_opNorm (Ψ z) |>.trans
              (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm z) (norm_nonneg _))) 2)

lemma fiberwiseOp_coeFn (A : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)) (Ψ : FiberSpace) :
    fiberwiseOp A Ψ =ᵐ[unitCircleHaar] fun z ↦ A z (Ψ z) :=
  MemLp.coeFn_toLp (memLp_fiberwiseOp A Ψ)

lemma fiberwiseOp_eq_of_ae {A : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)}
    {Ψ Φ : FiberSpace} (heq : (fun z ↦ A z (Ψ z)) =ᵐ[unitCircleHaar] Φ) :
    fiberwiseOp A Ψ = Φ :=
  Lp.ext_iff.mpr ((fiberwiseOp_coeFn A Ψ).trans heq)

@[simp, grind =]
lemma fiberwiseOp_one :
    fiberwiseOp (1 : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)) = 1 := by
  ext1 Ψ; exact fiberwiseOp_eq_of_ae (Eventually.of_forall fun _ ↦ rfl)

@[simp, grind =]
lemma fiberwiseOp_zero :
    fiberwiseOp (0 : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)) = 0 := by
  ext1 Ψ
  exact fiberwiseOp_eq_of_ae (Φ := (0 : FiberSpace))
    ((Lp.coeFn_zero SeqL2 2 unitCircleHaar).mono fun _ hz ↦ by rw [hz]; rfl)

@[simp, grind =]
lemma fiberwiseOp_add (A B : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)) :
    fiberwiseOp (A + B) = fiberwiseOp A + fiberwiseOp B := by
  ext1 Ψ; rw [add_apply]
  refine fiberwiseOp_eq_of_ae ?_
  filter_upwards [Lp.coeFn_add (fiberwiseOp A Ψ) (fiberwiseOp B Ψ),
    fiberwiseOp_coeFn A Ψ, fiberwiseOp_coeFn B Ψ] with z ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]; rfl

@[simp, grind =]
lemma fiberwiseOp_smul (c : ℂ) (A : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)) :
    fiberwiseOp (c • A) = c • fiberwiseOp A := by
  ext1 Ψ; rw [smul_apply]
  refine fiberwiseOp_eq_of_ae ?_
  filter_upwards [Lp.coeFn_smul c (fiberwiseOp A Ψ), fiberwiseOp_coeFn A Ψ] with z hs h1
  rw [hs, Pi.smul_apply, h1]; rfl

@[simp, grind =]
lemma fiberwiseOp_mul (A B : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)) :
    fiberwiseOp (A * B) = fiberwiseOp A * fiberwiseOp B := by
  ext1 Ψ; rw [mul_apply_eq_comp]
  refine fiberwiseOp_eq_of_ae ?_
  filter_upwards [fiberwiseOp_coeFn A (fiberwiseOp B Ψ), fiberwiseOp_coeFn B Ψ] with z h1 h2
  rw [h1, h2]; rfl

/-- Fiberwise self-adjoint operator loops induce self-adjoint operators on `FiberSpace`. -/
lemma isSelfAdjoint_fiberwiseOp {A : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)}
    (hsa : ∀ z, IsSelfAdjoint (A z)) : IsSelfAdjoint (fiberwiseOp A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro Φ Ψ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fiberwiseOp_coeFn A Φ, fiberwiseOp_coeFn A Ψ] with z h1 h2
  simp only [ContinuousLinearMap.coe_coe]
  rw [h1, h2]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hsa z)) (Φ z) (Ψ z)

private lemma almostMathieuOperator_quotient_eq (lam α x₀ a b : ℝ)
    (hab : (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) a b) :
    PaperLib.Dynamics.almostMathieuOperator lam α (x₀ + a) =
      PaperLib.Dynamics.almostMathieuOperator lam α (x₀ + b) := by
  rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
  rcases hab with ⟨k, hk⟩
  have hb : b = a + (k : ℝ) := by
    have h1 : (k : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hk
    linarith
  rw [hb, PaperLib.Dynamics.almostMathieuOperator_def,
    PaperLib.Dynamics.almostMathieuOperator_def, ← add_assoc]
  exact (PaperLib.Dynamics.qpSchrodingerOp_add_int
    (PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam)
    α (x₀ + a) k).symm

/-- Continuous operator-valued circle loop $\theta \mapsto H_{\lambda, \alpha, x_0 + \theta}$. -/
noncomputable def almostMathieuCircleFamily (lam α x₀ : ℝ) :
    C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2) where
  toFun := Quotient.lift (fun t : ℝ ↦ PaperLib.Dynamics.almostMathieuOperator lam α (x₀ + t))
    (almostMathieuOperator_quotient_eq lam α x₀)
  continuous_toFun := by
    have hcont : Continuous (fun t : ℝ ↦ PaperLib.Dynamics.almostMathieuOperator lam α (x₀ + t)) :=
      by
        simp_rw [PaperLib.Dynamics.almostMathieuOperator_def]
        exact (PaperLib.Dynamics.continuous_qpSchrodingerOp
          (PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) α).comp
          (continuous_const.add continuous_id)
    exact Continuous.quotient_lift hcont (almostMathieuOperator_quotient_eq lam α x₀)

@[simp, grind =]
lemma almostMathieuCircleFamily_coe (lam α x₀ t : ℝ) :
    almostMathieuCircleFamily lam α x₀ (t : AddCircle (1 : ℝ)) =
      PaperLib.Dynamics.almostMathieuOperator lam α (x₀ + t) := by
  dsimp [almostMathieuCircleFamily]

/-- Direct-integral Almost Mathieu operator
$H_{\lambda, \alpha, x_0}^\oplus = \int_{\mathbb{T}}^\oplus H_{\lambda, \alpha, x_0 + \theta}\,
d\theta$ on $L^2(\mathbb{T}; \ell^2(\mathbb{Z}))$. -/
noncomputable def directIntegralAMO (lam α x₀ : ℝ) : FiberSpace →L[ℂ] FiberSpace :=
  fiberwiseOp (almostMathieuCircleFamily lam α x₀)

lemma directIntegralAMO_def (lam α x₀ : ℝ) :
    directIntegralAMO lam α x₀ = fiberwiseOp (almostMathieuCircleFamily lam α x₀) := by rfl

/-- Self-adjointness of the direct-integral Almost Mathieu operator `directIntegralAMO`. -/
lemma isSelfAdjoint_directIntegralAMO (lam α x₀ : ℝ) :
    IsSelfAdjoint (directIntegralAMO lam α x₀) := by
  refine isSelfAdjoint_fiberwiseOp fun z ↦ ?_
  induction z using QuotientAddGroup.induction_on with
  | H t =>
    rw [almostMathieuCircleFamily_coe, PaperLib.Dynamics.almostMathieuOperator_def]
    exact PaperLib.Dynamics.isSelfAdjoint_qpSchrodingerOp α _ _

private lemma directIntegralAMO_basis (lam α x₀ : ℝ) (m n : ℤ) :
    directIntegralAMO lam α x₀ (fiberFourierBasis (m, n)) =
      fiberFourierBasis (m, n + 1) + fiberFourierBasis (m, n - 1) +
        ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x₀ + n * α))) •
          fiberFourierBasis (m + 1, n) +
        ((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (x₀ + n * α))) •
          fiberFourierBasis (m - 1, n) := by
  rw [directIntegralAMO_def]
  refine fiberwiseOp_eq_of_ae ?_
  filter_upwards [fiberFourierBasis_coeFn (m, n), fiberFourierBasis_coeFn (m, n + 1),
    fiberFourierBasis_coeFn (m, n - 1), fiberFourierBasis_coeFn (m + 1, n),
    fiberFourierBasis_coeFn (m - 1, n),
    Lp.coeFn_add (fiberFourierBasis (m, n + 1) + fiberFourierBasis (m, n - 1) +
      ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x₀ + n * α))) •
        fiberFourierBasis (m + 1, n))
      (((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (x₀ + n * α))) •
        fiberFourierBasis (m - 1, n)),
    Lp.coeFn_add (fiberFourierBasis (m, n + 1) + fiberFourierBasis (m, n - 1))
      (((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x₀ + n * α))) •
        fiberFourierBasis (m + 1, n)),
    Lp.coeFn_add (fiberFourierBasis (m, n + 1)) (fiberFourierBasis (m, n - 1)),
    Lp.coeFn_smul ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x₀ + n * α)))
      (fiberFourierBasis (m + 1, n)),
    Lp.coeFn_smul ((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (x₀ + n * α)))
      (fiberFourierBasis (m - 1, n))]
    with z hmn hnp hnm hmp hmm ha3 ha2 ha1 hs1 hs2
  rw [ha3, Pi.add_apply, ha2, Pi.add_apply, ha1, Pi.add_apply, hs1, Pi.smul_apply, hs2,
    Pi.smul_apply, hmn, hnp, hnm, hmp, hmm, map_smul]
  induction z using QuotientAddGroup.induction_on with
  | H t =>
    rw [almostMathieuCircleFamily_coe]
    refine lp.ext (funext fun k ↦ ?_)
    have hV : (PaperLib.Dynamics.qpPotential α
        (PaperLib.Dynamics.almostMathieuPotentialFun lam) (x₀ + t) k : ℝ) =
        2 * lam * Real.cos (2 * Real.pi * (x₀ + t + (k : ℝ) * α)) := by
      rw [PaperLib.Dynamics.qpPotential_apply
        (PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam),
        PaperLib.Dynamics.almostMathieuPotentialFun_apply]
      rw [show (2 * (lam : ℂ) * Complex.cos (2 * Real.pi * ((x₀ + t + (k : ℝ) * α : ℝ) : ℂ))) =
          ((2 * lam * Real.cos (2 * Real.pi * (x₀ + t + (k : ℝ) * α)) : ℝ) : ℂ) by
          rw [show (2 : ℂ) * Real.pi * ((x₀ + t + (k : ℝ) * α : ℝ) : ℂ) =
              ((2 * Real.pi * (x₀ + t + (k : ℝ) * α) : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_cos]
          push_cast; ring,
        Complex.ofReal_re]
    have hL : (PaperLib.Dynamics.almostMathieuOperator lam α (x₀ + t)
        (lp.single 2 n (1 : ℂ))) k =
        (if k + 1 = n then 1 else 0) + (if k - 1 = n then 1 else 0) +
          ((2 * lam * Real.cos (2 * Real.pi * (x₀ + t + (k : ℝ) * α)) : ℝ) : ℂ) *
            (if k = n then 1 else 0) := by
      rw [PaperLib.Dynamics.almostMathieuOperator_def, PaperLib.Dynamics.qpSchrodingerOp_def,
        JacobiOperator.discreteSchrodinger_apply, hV]
      simp only [lp.single_apply, Pi.single_apply]
      ring
    have hcos : ((2 * lam * Real.cos (2 * Real.pi * (x₀ + t + (k : ℝ) * α)) : ℝ) : ℂ) =
        (lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x₀ + k * α)) *
          Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * t) +
        (lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (x₀ + k * α)) *
          Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * t) := by
      rw [two_mul_cos_two_pi_eq lam (x₀ + t + (k : ℝ) * α), mul_add]
      congr 1
      · rw [mul_assoc (lam : ℂ), ← Complex.exp_add]; congr 2; push_cast; ring
      · rw [mul_assoc (lam : ℂ), ← Complex.exp_add]; congr 2; push_cast; ring
    have hexp_p : Complex.exp (2 * Real.pi * Complex.I * (m + 1 : ℤ) * t) =
        Complex.exp (2 * Real.pi * Complex.I * m * t) *
          Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * t) := by
      rw [mul_assoc (2 * Real.pi * Complex.I), mul_assoc (2 * Real.pi * Complex.I),
        mul_assoc (2 * Real.pi * Complex.I), exp_two_pi_I_mul_add]
      congr 2; push_cast; ring
    have hexp_m : Complex.exp (2 * Real.pi * Complex.I * (m - 1 : ℤ) * t) =
        Complex.exp (2 * Real.pi * Complex.I * m * t) *
          Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * t) := by
      rw [mul_assoc (2 * Real.pi * Complex.I), mul_assoc (2 * Real.pi * Complex.I),
        mul_assoc (2 * Real.pi * Complex.I), exp_two_pi_I_mul_add]
      congr 2; push_cast; ring
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL,
      lp.single_apply, Pi.single_apply, fourier_coe_apply, Complex.ofReal_one, div_one]
    by_cases hk0 : k = n
    · subst hk0
      simp only [show ¬(k + 1 = k) by omega, show ¬(k - 1 = k) by omega,
        show ¬(k = k + 1) by omega, show ¬(k = k - 1) by omega, ↓reduceIte]
      rw [hcos, hexp_p, hexp_m]; ring
    · by_cases hk1 : k = n - 1
      · subst hk1
        simp only [show n - 1 + 1 = n by omega, show ¬(n - 1 - 1 = n) by omega,
          show ¬(n - 1 = n) by omega, show ¬(n - 1 = n + 1) by omega, ↓reduceIte]
        ring
      · by_cases hk2 : k = n + 1
        · subst hk2
          simp only [show ¬(n + 1 + 1 = n) by omega, show n + 1 - 1 = n by omega,
            show ¬(n + 1 = n) by omega, show ¬(n + 1 = n - 1) by omega, ↓reduceIte]
          ring
        · simp only [show ¬(k + 1 = n) by omega, show ¬(k - 1 = n) by omega, hk0,
            show ¬(k = n + 1) by omega, show ¬(k = n - 1) by omega, ↓reduceIte]
          ring

private lemma continuousLinearMap_eq_of_basis {ι : Type*} (b : HilbertBasis ι ℂ FiberSpace)
    {T₁ T₂ : FiberSpace →L[ℂ] FiberSpace} (h : ∀ i : ι, T₁ (b i) = T₂ (b i)) : T₁ = T₂ := by
  ext1 Ψ
  have hcl : Set.EqOn T₁ T₂ (closure (Submodule.span ℂ (Set.range b) : Set FiberSpace)) :=
    ContinuousLinearMap.eqOn_closure_span (by rintro _ ⟨i, rfl⟩; exact h i)
  have hd : (closure (Submodule.span ℂ (Set.range b) : Set FiberSpace)) = Set.univ := by
    have htop := congrArg ((↑) : Submodule ℂ FiberSpace → Set FiberSpace) b.dense_span
    rw [Submodule.topologicalClosure_coe, Submodule.top_coe] at htop
    exact htop
  rw [hd] at hcl
  exact hcl (Set.mem_univ Ψ)

/-- Exact Aubry–André operator intertwining theorem on $L^2(\mathbb{T}; \ell^2(\mathbb{Z}))$:
for every $\lambda \ne 0$ and $\alpha, x_0, \theta_0 \in \mathbb{R}$,
$\mathcal{U}_{\alpha, x_0, \theta_0} H_{\lambda, \alpha, x_0}^\oplus
\mathcal{U}_{\alpha, x_0, \theta_0}^{-1} = \lambda H_{\lambda^{-1}, \alpha, \theta_0}^\oplus$. -/
theorem aubryDuality_operator_intertwine {lam : ℝ} (hlam : lam ≠ 0) (α x₀ θ₀ : ℝ) :
    (aubryUnitaryIntertwiner α x₀ θ₀).conjStarAlgEquiv (directIntegralAMO lam α x₀) =
      (lam : ℂ) • directIntegralAMO lam⁻¹ α θ₀ := by
  refine continuousLinearMap_eq_of_basis fiberFourierBasis fun ⟨m, n⟩ ↦ ?_
  let U := aubryUnitaryIntertwiner α x₀ θ₀
  have hsymm : U.symm (fiberFourierBasis (m, n)) =
      Complex.exp (2 * Real.pi * Complex.I * (-n * x₀ - m * θ₀ - m * n * α)) •
        fiberFourierBasis (-n, m) := by
    apply U.injective
    rw [U.apply_symm_apply, map_smul, aubryUnitaryIntertwiner_basis, smul_smul,
      exp_two_pi_I_mul_add]
    have h0 : (-n * x₀ - m * θ₀ - m * n * α : ℂ) +
        (-(-n : ℤ) * x₀ + m * θ₀ - (-n : ℤ) * m * α) = 0 := by push_cast; ring
    rw [h0, mul_zero, Complex.exp_zero, one_smul, neg_neg]
  rw [conjStarAlgEquiv_apply_eq, hsymm, map_smul, directIntegralAMO_basis lam α x₀ (-n) m,
    map_smul, map_add, map_add, map_add, map_smul, map_smul,
    aubryUnitaryIntertwiner_basis, aubryUnitaryIntertwiner_basis,
    aubryUnitaryIntertwiner_basis, aubryUnitaryIntertwiner_basis,
    smul_apply, directIntegralAMO_basis lam⁻¹ α θ₀ m n]
  simp only [smul_add, smul_smul]
  have hlamC : (lam : ℂ) * ((lam⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hlam, Complex.ofReal_one]
  have hc1 : Complex.exp (2 * Real.pi * Complex.I * (-n * x₀ - m * θ₀ - m * n * α)) *
      Complex.exp (2 * Real.pi * Complex.I * (-(-n : ℤ) * x₀ + (m + 1 : ℤ) * θ₀ -
        (-n : ℤ) * (m + 1 : ℤ) * α)) =
      (lam : ℂ) * (((lam⁻¹ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ₀ + n * α))) := by
    rw [← mul_assoc, hlamC, one_mul, exp_two_pi_I_mul_add]
    congr 1; congr 1; push_cast; ring
  have hc2 : Complex.exp (2 * Real.pi * Complex.I * (-n * x₀ - m * θ₀ - m * n * α)) *
      Complex.exp (2 * Real.pi * Complex.I * (-(-n : ℤ) * x₀ + (m - 1 : ℤ) * θ₀ -
        (-n : ℤ) * (m - 1 : ℤ) * α)) =
      (lam : ℂ) * (((lam⁻¹ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (θ₀ + n * α))) := by
    rw [← mul_assoc, hlamC, one_mul, exp_two_pi_I_mul_add,
      show -(2 : ℂ) * Real.pi * Complex.I * (θ₀ + n * α) =
        2 * Real.pi * Complex.I * (-(θ₀ + n * α)) by ring]
    congr 1; congr 1; push_cast; ring
  have hc3 : Complex.exp (2 * Real.pi * Complex.I * (-n * x₀ - m * θ₀ - m * n * α)) *
      ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x₀ + m * α)) *
        Complex.exp (2 * Real.pi * Complex.I * (-(-n + 1 : ℤ) * x₀ + m * θ₀ -
          (-n + 1 : ℤ) * m * α))) = (lam : ℂ) := by
    rw [mul_comm (Complex.exp _), mul_assoc (lam : ℂ), mul_assoc,
      exp_two_pi_I_mul_add, exp_two_pi_I_mul_add]
    have h0 : ((x₀ : ℂ) + (m : ℂ) * (α : ℂ)) +
        ((-(-n + 1 : ℤ) * x₀ + m * θ₀ - (-n + 1 : ℤ) * m * α) +
        (-n * x₀ - m * θ₀ - m * n * α)) = 0 := by push_cast; ring
    rw [show (x₀ + m * α : ℂ) = (x₀ : ℂ) + (m : ℂ) * (α : ℂ) by ring,
      add_assoc ((x₀ : ℂ) + (m : ℂ) * (α : ℂ)), h0, mul_zero, Complex.exp_zero, mul_one]
  have hc4 : Complex.exp (2 * Real.pi * Complex.I * (-n * x₀ - m * θ₀ - m * n * α)) *
      ((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (x₀ + m * α)) *
        Complex.exp (2 * Real.pi * Complex.I * (-(-n - 1 : ℤ) * x₀ + m * θ₀ -
          (-n - 1 : ℤ) * m * α))) = (lam : ℂ) := by
    rw [mul_comm (Complex.exp _), mul_assoc (lam : ℂ), mul_assoc,
      show -(2 : ℂ) * Real.pi * Complex.I * (x₀ + m * α : ℂ) =
        2 * Real.pi * Complex.I * (-((x₀ : ℂ) + (m : ℂ) * (α : ℂ))) by ring,
      exp_two_pi_I_mul_add, exp_two_pi_I_mul_add]
    have h0 : (-((x₀ : ℂ) + (m : ℂ) * (α : ℂ))) +
        ((-(-n - 1 : ℤ) * x₀ + m * θ₀ - (-n - 1 : ℤ) * m * α) +
        (-n * x₀ - m * θ₀ - m * n * α)) = 0 := by push_cast; ring
    rw [add_assoc (-((x₀ : ℂ) + (m : ℂ) * (α : ℂ))), h0, mul_zero, Complex.exp_zero, mul_one]
  rw [hc1, hc2, hc3, hc4, show -(-n + 1 : ℤ) = n - 1 by omega,
    show -(-n - 1 : ℤ) = n + 1 by omega, neg_neg]
  abel

end PaperLib.Dynamics.AvilaHochmanCore
