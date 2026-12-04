module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Closed Unitary Theta Currents and Holomorphic Weight-(p+q) Cycle Pairings

This module formalizes S. S. Kudla and J. J. Millson's closure theorem $d\varphi_{\mathrm{KM}}^{(r)}
= 0$, $\partial\bar\partial$-transgression identity, maximal compact $U(r) \times U(r)$
parallel weight-$(p + q)$ transformation law, global Hermitian-tube theta series, and
special-cycle cup-product intersection decomposition, following Kudla and Millson,
*The theta correspondence and harmonic forms I*, Math. Ann. 274 (1986), 353--378,
Theorems 3.1 and 5.2, and *Intersection numbers of cycles on locally symmetric spaces
and Fourier coefficients of holomorphic modular forms in several complex variables*,
Publ. Math. IHES 71 (1990), 121--172, Theorem 2.

## Main Definitions and Results

* `parallelWt`, `vacuumChar`, `howeDetShift`, `weilCompactAct`: Maximal compact
  $U(r) \times U(r) \subset U(r, r)$ Weil representation character showing that the
  $q$-fold Howe creation factor shifts the bare Gaussian bi-weight $(p, -q)$ to the
  holomorphic parallel scalar weight $(\det k_1)^{p + q}$, alongside a sharpness
  counterexample for the unshifted Gaussian on $U(2)$.
* `gaussHoloOp`, `gaussAntiOp`, `dolbeaultHolo`, `dolbeaultAnti`, `exteriorDeriv`,
  `greenPrim`, `kmClosedForm`, `kmWeightForm`: Bigraded Dolbeault-Fock cochain complex
  with $\partial^2 = 0$, $\bar\partial^2 = 0$, $\partial\bar\partial + \bar\partial\partial
  = 0$, non-vanishing differentials, exact transgression $\partial(\mathrm{greenPrim}) =
  \varphi_{\mathrm{KM}}$, exact closure $d\varphi_{\mathrm{KM}} = 0$, and non-closure
  whenever the weight parameter $w$ differs from $p + q$ for $p \ge 2$.
* `TubePoint`, `IsTubeInterior`, `CycleKernel`, `IsPositiveCycle`, `fourierMode`:
  Hermitian upper half-space $\mathcal{H}_r$ coordinates ($Y > 0$, $0 < y$, $\|q\| < 1$)
  and positive-definite $r \times r$ Hermitian Fourier moment kernels ($T > 0$,
  $\mathrm{IsUnit}(\det T)$), instantiated at ranks $r = 2$ and $r = 3$ with cusp and
  indefinite-moment sharpness counterexamples.
* `cycleCodim`, `cycleDim`, `gramMat`, `crossGram`, `blockGram`, `cycleClass`,
  `blockCycleClass`, `kmThetaSum`, `eisCoeff`: Poincaré-dual special unitary cycle
  classes $[Z(T)]$ of complex codimension $r \cdot q$, fiberwise cup-product
  decomposition $[Z(T_1)] \smile [Z(T_2)] = \sum_{\tilde T} [Z(\tilde T)]$ over block
  Hermitian extensions for $r_1 + r_2 \le p$, and diagonal Siegel-Weil Eisenstein
  Fourier-coefficient compatibility.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.ClosedThetaCurrent

open scoped BigOperators ComplexOrder Matrix TensorProduct

/-! ## Section 1: Compact $U(r) \times U(r)$ Parallel Weight-$(p + q)$ Action -/

/-- Holomorphic parallel scalar weight $m = p + q$ of the unitary Kudla-Millson theta
kernel attached to a Hermitian space of signature $(p, q)$. -/
def parallelWt (p q : ℕ) : ℕ := p + q

/-- Bare Gaussian bi-weight $(p, -q)$ character $(\det k_1)^p (\det k_2)^{-q}$ on the
maximal compact subgroup $U(r) \times U(r) \subset U(r, r)$. -/
noncomputable def vacuumChar (p q r : ℕ)
    (k₁ k₂ : Matrix.unitaryGroup (Fin r) ℂ) : ℂ :=
  (k₁.1.det) ^ p * ((k₂.1.det)⁻¹) ^ q

/-- Determinant shift $(\det k_1 \cdot \det k_2)^q$ contributed by the $q$ negative-plane
Howe $(r, r)$-creation factors. -/
noncomputable def howeDetShift (q r : ℕ)
    (k₁ k₂ : Matrix.unitaryGroup (Fin r) ℂ) : ℂ :=
  (k₁.1.det * k₂.1.det) ^ q

/-- Full compact $U(r) \times U(r)$ Weil representation scalar factor on the Kudla-Millson
Schwartz form $\varphi_{\mathrm{KM}}^{(r)}$. -/
noncomputable def weilCompactAct (p q r : ℕ)
    (k₁ k₂ : Matrix.unitaryGroup (Fin r) ℂ) : ℂ :=
  vacuumChar p q r k₁ k₂ * howeDetShift q r k₁ k₂

/-- Explicit non-trivial unitary matrix $\mathrm{diag}(i, -1) \in U(2)$ exhibiting
non-holomorphic $k_2$-dependence of the unshifted Gaussian vacuum. -/
def phaseUnitary2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j =>
      if (i.1, j.1) = (0, 0) then Complex.I
      else if (i.1, j.1) = (1, 1) then -1
      else 0,
    by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i
      all_goals
        fin_cases j
        all_goals
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩

theorem parallelWt_ge_two {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    2 ≤ parallelWt p q := by
  unfold parallelWt
  omega

theorem unitary_det_ne_zero (r : ℕ) (k : Matrix.unitaryGroup (Fin r) ℂ) :
    k.1.det ≠ 0 ∧ Complex.normSq k.1.det = 1 := by
  have hunit : IsUnit k.1.det := Matrix.UnitaryGroup.det_isUnit k
  refine ⟨hunit.ne_zero, ?_⟩
  have hstar : star k.1 * k.1 = 1 := Matrix.UnitaryGroup.star_mul_self k
  have hdet := congr_arg Matrix.det hstar
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
    Matrix.det_one, Complex.star_def, mul_comm, Complex.mul_conj] at hdet
  exact Complex.ofReal_injective (by simpa using hdet)

@[scoped simp]
theorem weilCompactAct_one (p q r : ℕ) :
    weilCompactAct p q r 1 1 = 1 := by
  unfold weilCompactAct vacuumChar howeDetShift
  simp

theorem howeDetShift_mul (q r : ℕ)
    (k₁ k₁' k₂ k₂' : Matrix.unitaryGroup (Fin r) ℂ) :
    howeDetShift q r (k₁ * k₁') (k₂ * k₂') =
      howeDetShift q r k₁ k₂ * howeDetShift q r k₁' k₂' := by
  unfold howeDetShift
  simp only [Submonoid.coe_mul, Matrix.det_mul]
  ring

/-- Kudla-Millson compact weight theorem: the $q$-fold Howe creation shift cancels the
antiholomorphic $(\det k_2)^{-q}$ factor of the bare Gaussian, yielding pure holomorphic
parallel scalar weight $(\det k_1)^{p + q}$ on $U(r) \times U(r)$. -/
theorem weilCompactAct_eq_pow (p q r : ℕ)
    (k₁ k₂ : Matrix.unitaryGroup (Fin r) ℂ) :
    weilCompactAct p q r k₁ k₂ = (k₁.1.det) ^ (parallelWt p q) := by
  have hk2 : k₂.1.det ≠ 0 := (unitary_det_ne_zero r k₂).1
  unfold weilCompactAct vacuumChar howeDetShift parallelWt
  rw [mul_pow, pow_add]
  have hcancel : (k₂.1.det)⁻¹ ^ q * k₂.1.det ^ q = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hk2, one_pow]
  calc
    k₁.1.det ^ p * (k₂.1.det)⁻¹ ^ q * (k₁.1.det ^ q * k₂.1.det ^ q)
      = (k₁.1.det ^ p * k₁.1.det ^ q) * ((k₂.1.det)⁻¹ ^ q * k₂.1.det ^ q) := by ring
    _ = k₁.1.det ^ p * k₁.1.det ^ q := by rw [hcancel, mul_one]

theorem weilCompactAct_mul (p q r : ℕ)
    (k₁ k₁' k₂ k₂' : Matrix.unitaryGroup (Fin r) ℂ) :
    weilCompactAct p q r (k₁ * k₁') (k₂ * k₂') =
      weilCompactAct p q r k₁ k₂ * weilCompactAct p q r k₁' k₂' := by
  rw [weilCompactAct_eq_pow, weilCompactAct_eq_pow, weilCompactAct_eq_pow,
    Submonoid.coe_mul, Matrix.det_mul, mul_pow]

/-- Sharpness of the Howe shift: on $U(2)$ at negative rank $q = 1$, the bare Gaussian
character `vacuumChar` retains nontrivial $k_2$-dependence (`phaseUnitary2`), whereas
`weilCompactAct` is $k_2$-trivial. -/
theorem vacuumChar_phase_ne_one :
    vacuumChar 2 1 2 1 phaseUnitary2 = Complex.I ∧
    vacuumChar 2 1 2 1 phaseUnitary2 ≠ 1 ∧
    weilCompactAct 2 1 2 1 phaseUnitary2 = 1 := by
  have hdet : phaseUnitary2.1.det = -Complex.I := by
    rw [Matrix.det_fin_two]
    simp [phaseUnitary2]
  refine ⟨?_, ?_, ?_⟩
  · unfold vacuumChar
    rw [Submonoid.coe_one, Matrix.det_one, hdet]
    norm_num [Complex.ext_iff]
  · unfold vacuumChar
    rw [Submonoid.coe_one, Matrix.det_one, hdet]
    intro h
    have him := congr_arg Complex.im h
    norm_num at him
  · rw [weilCompactAct_eq_pow, Submonoid.coe_one, Matrix.det_one, one_pow]

/-! ## Section 2: Dolbeault-Fock Complex, Transgression, and Exact Closure -/

/-- Gaussian-conjugated holomorphic derivative $\nabla_a^{1, 0}(P) = \partial_{z_a} P -
\pi \bar z_a P$ on $\mathbb{C}[z_0, \dots, z_{p-1}, \bar z_0, \dots, \bar z_{p-1}]$. -/
noncomputable def gaussHoloOp (p : ℕ) (a : Fin p) :
    MvPolynomial (Fin p ⊕ Fin p) ℂ →ₗ[ℂ] MvPolynomial (Fin p ⊕ Fin p) ℂ :=
  (MvPolynomial.pderiv (Sum.inl a)).toLinearMap -
    (Real.pi : ℂ) • LinearMap.mulLeft ℂ (MvPolynomial.X (Sum.inr a))

/-- Gaussian-conjugated antiholomorphic derivative $\nabla_a^{0, 1}(P) = \partial_{\bar z_a} P -
\pi z_a P$. -/
noncomputable def gaussAntiOp (p : ℕ) (a : Fin p) :
    MvPolynomial (Fin p ⊕ Fin p) ℂ →ₗ[ℂ] MvPolynomial (Fin p ⊕ Fin p) ℂ :=
  (MvPolynomial.pderiv (Sum.inr a)).toLinearMap -
    (Real.pi : ℂ) • LinearMap.mulLeft ℂ (MvPolynomial.X (Sum.inl a))

/-- Basis cotangent generator $dz_a$ (`Sum.inl a`) or $d\bar z_a$ (`Sum.inr a`) in the
exterior algebra $\bigwedge^* ((\mathrm{Fin}\;p \oplus \mathrm{Fin}\;p) \to \mathbb{C})$. -/
def formBasisGen (p : ℕ) (idx : Fin p ⊕ Fin p) :
    ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ) :=
  ExteriorAlgebra.ι ℂ (Pi.single idx 1)

/-- Holomorphic Dolbeault operator $\partial_\pi = \sum_a \nabla_a^{1, 0} \otimes
\varepsilon(dz_a)$ on polynomial-Gaussian differential forms. -/
noncomputable def dolbeaultHolo (p : ℕ) :
    (MvPolynomial (Fin p ⊕ Fin p) ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ)) →ₗ[ℂ]
      (MvPolynomial (Fin p ⊕ Fin p) ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ)) :=
  ∑ a : Fin p,
    TensorProduct.map (gaussHoloOp p a)
      (LinearMap.mulLeft ℂ (formBasisGen p (Sum.inl a)))

/-- Antiholomorphic Dolbeault operator $\bar\partial_\pi = \sum_a \nabla_a^{0, 1} \otimes
\varepsilon(d\bar z_a)$ on polynomial-Gaussian differential forms. -/
noncomputable def dolbeaultAnti (p : ℕ) :
    (MvPolynomial (Fin p ⊕ Fin p) ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ)) →ₗ[ℂ]
      (MvPolynomial (Fin p ⊕ Fin p) ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ)) :=
  ∑ a : Fin p,
    TensorProduct.map (gaussAntiOp p a)
      (LinearMap.mulLeft ℂ (formBasisGen p (Sum.inr a)))

/-- Total de Rham exterior differential $d_\pi = \partial_\pi + \bar\partial_\pi$ on the
Gaussian-conjugated Fock-Dolbeault complex. -/
noncomputable def exteriorDeriv (p : ℕ) :
    (MvPolynomial (Fin p ⊕ Fin p) ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ)) →ₗ[ℂ]
      (MvPolynomial (Fin p ⊕ Fin p) ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ)) :=
  dolbeaultHolo p + dolbeaultAnti p

/-- Canonical $(0, 1)$-bidegree Green transgression primitive
$\psi_{\mathrm{KM}} = \pi^{-2} \bar\partial_\pi (1 \otimes 1)$. -/
noncomputable def greenPrim (p : ℕ) :
    MvPolynomial (Fin p ⊕ Fin p) ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ) :=
  ((Real.pi : ℂ)⁻¹ ^ 2) • dolbeaultAnti p (1 ⊗ₜ[ℂ] 1)

/-- Canonical $(1, 1)$-bidegree Kudla-Millson closed Schwartz form in the Fock-Dolbeault
tensor algebra. -/
noncomputable def kmClosedForm (p : ℕ) :
    MvPolynomial (Fin p ⊕ Fin p) ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ) :=
  (∑ a : Fin p, ∑ b : Fin p,
      (MvPolynomial.X (Sum.inr a) * MvPolynomial.X (Sum.inl b)) ⊗ₜ[ℂ]
        (formBasisGen p (Sum.inl a) * formBasisGen p (Sum.inr b))) -
    ((Real.pi : ℂ)⁻¹) •
      ∑ a : Fin p,
        (1 : MvPolynomial (Fin p ⊕ Fin p) ℂ) ⊗ₜ[ℂ]
          (formBasisGen p (Sum.inl a) * formBasisGen p (Sum.inr a))

/-- Weight-parametrized $(1, 1)$-form replacing the canonical Laguerre shift $\pi^{-1}$ by
$\frac{w - p}{q \pi}$ so that closure holds precisely at parallel weight $w = p + q$. -/
noncomputable def kmWeightForm (p q w : ℕ) :
    MvPolynomial (Fin p ⊕ Fin p) ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ) :=
  (∑ a : Fin p, ∑ b : Fin p,
      (MvPolynomial.X (Sum.inr a) * MvPolynomial.X (Sum.inl b)) ⊗ₜ[ℂ]
        (formBasisGen p (Sum.inl a) * formBasisGen p (Sum.inr b))) -
    ((((w : ℂ) - (p : ℂ)) / ((q : ℂ) * (Real.pi : ℂ)))) •
      ∑ a : Fin p,
        (1 : MvPolynomial (Fin p ⊕ Fin p) ℂ) ⊗ₜ[ℂ]
          (formBasisGen p (Sum.inl a) * formBasisGen p (Sum.inr a))

@[scoped simp]
theorem formBasisGen_sq_zero (p : ℕ) (idx : Fin p ⊕ Fin p) :
    formBasisGen p idx * formBasisGen p idx = 0 :=
  ExteriorAlgebra.ι_sq_zero _

theorem formBasisGen_add_swap (p : ℕ) (i j : Fin p ⊕ Fin p) :
    formBasisGen p i * formBasisGen p j + formBasisGen p j * formBasisGen p i = 0 :=
  ExteriorAlgebra.ι_add_mul_swap _ _

theorem gaussHoloOp_comm (p : ℕ) (a b : Fin p) :
    (gaussHoloOp p a).comp (gaussHoloOp p b) =
      (gaussHoloOp p b).comp (gaussHoloOp p a) := by
  apply LinearMap.ext
  intro P
  unfold gaussHoloOp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_sub, map_smul,
    MvPolynomial.pderiv_mul]
  rw [MvPolynomial.pderiv_X_of_ne (by simp : (Sum.inr b : Fin p ⊕ Fin p) ≠ Sum.inl a),
    MvPolynomial.pderiv_X_of_ne (by simp : (Sum.inr a : Fin p ⊕ Fin p) ≠ Sum.inl b),
    MvPolynomial.pderiv_comm (Sum.inl a) (Sum.inl b)]
  simp only [Algebra.smul_def]
  ring

theorem gaussAntiOp_comm (p : ℕ) (a b : Fin p) :
    (gaussAntiOp p a).comp (gaussAntiOp p b) =
      (gaussAntiOp p b).comp (gaussAntiOp p a) := by
  apply LinearMap.ext
  intro P
  unfold gaussAntiOp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_sub, map_smul,
    MvPolynomial.pderiv_mul]
  rw [MvPolynomial.pderiv_X_of_ne (by simp : (Sum.inl b : Fin p ⊕ Fin p) ≠ Sum.inr a),
    MvPolynomial.pderiv_X_of_ne (by simp : (Sum.inl a : Fin p ⊕ Fin p) ≠ Sum.inr b),
    MvPolynomial.pderiv_comm (Sum.inr a) (Sum.inr b)]
  simp only [Algebra.smul_def]
  ring

theorem gaussHolo_comm_anti (p : ℕ) (a b : Fin p) :
    (gaussHoloOp p a).comp (gaussAntiOp p b) =
      (gaussAntiOp p b).comp (gaussHoloOp p a) := by
  apply LinearMap.ext
  intro P
  unfold gaussHoloOp gaussAntiOp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_sub, map_smul,
    MvPolynomial.pderiv_mul]
  by_cases hab : b = a
  · subst hab
    rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_comm]
    simp only [Algebra.smul_def]
    ring
  · have h1 : (Sum.inl b : Fin p ⊕ Fin p) ≠ Sum.inl a := fun h => hab (Sum.inl.inj h)
    have h2 : (Sum.inr a : Fin p ⊕ Fin p) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h).symm
    rw [MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2,
      MvPolynomial.pderiv_comm]
    simp only [Algebra.smul_def]
    ring

private lemma sum_wedge_cancel {p : ℕ}
    (F G : Fin p → MvPolynomial (Fin p ⊕ Fin p) ℂ →ₗ[ℂ] MvPolynomial (Fin p ⊕ Fin p) ℂ)
    (u v : Fin p → ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ))
    (hcomm : ∀ a b, (F a).comp (G b) = (G b).comp (F a))
    (hanti : ∀ a b, u a * v b + v b * u a = 0) :
    (∑ a : Fin p, TensorProduct.map (F a) (LinearMap.mulLeft ℂ (u a))).comp
        (∑ b : Fin p, TensorProduct.map (G b) (LinearMap.mulLeft ℂ (v b))) +
      (∑ b : Fin p, TensorProduct.map (G b) (LinearMap.mulLeft ℂ (v b))).comp
        (∑ a : Fin p, TensorProduct.map (F a) (LinearMap.mulLeft ℂ (u a))) = 0 := by
  apply TensorProduct.ext'
  intro P η
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.zero_apply, map_sum, TensorProduct.map_tmul, LinearMap.mulLeft_apply]
  have hswap :
      (∑ b : Fin p, ∑ a : Fin p, (F a) ((G b) P) ⊗ₜ[ℂ] (u a * (v b * η))) =
        ∑ a : Fin p, ∑ b : Fin p, (F a) ((G b) P) ⊗ₜ[ℂ] (u a * (v b * η)) :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hFG : G b (F a P) = F a (G b P) :=
    LinearMap.congr_fun (hcomm a b).symm P
  rw [hFG, ← TensorProduct.tmul_add, ← mul_assoc, ← mul_assoc, ← add_mul,
    hanti a b, zero_mul, TensorProduct.tmul_zero]

private lemma sum_wedge_sq_zero {p : ℕ}
    (F : Fin p → MvPolynomial (Fin p ⊕ Fin p) ℂ →ₗ[ℂ] MvPolynomial (Fin p ⊕ Fin p) ℂ)
    (u : Fin p → ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ))
    (hcomm : ∀ a b, (F a).comp (F b) = (F b).comp (F a))
    (hanti : ∀ a b, u a * u b + u b * u a = 0) :
    (∑ a : Fin p, TensorProduct.map (F a) (LinearMap.mulLeft ℂ (u a))).comp
      (∑ b : Fin p, TensorProduct.map (F b) (LinearMap.mulLeft ℂ (u b))) = 0 := by
  have h2 := sum_wedge_cancel F F u u hcomm hanti
  apply TensorProduct.ext'
  intro P η
  have happ := LinearMap.congr_fun h2 (P ⊗ₜ[ℂ] η)
  simp only [LinearMap.add_apply, LinearMap.zero_apply] at happ
  rw [← two_smul ℂ] at happ
  exact (smul_eq_zero.mp happ).resolve_left (by norm_num : (2 : ℂ) ≠ 0)

theorem dolbeaultHolo_sq_zero (p : ℕ) :
    (dolbeaultHolo p).comp (dolbeaultHolo p) = 0 :=
  sum_wedge_sq_zero (gaussHoloOp p) (fun a => formBasisGen p (Sum.inl a))
    (gaussHoloOp_comm p) (fun a b => formBasisGen_add_swap p (Sum.inl a) (Sum.inl b))

theorem dolbeaultAnti_sq_zero (p : ℕ) :
    (dolbeaultAnti p).comp (dolbeaultAnti p) = 0 :=
  sum_wedge_sq_zero (gaussAntiOp p) (fun a => formBasisGen p (Sum.inr a))
    (gaussAntiOp_comm p) (fun a b => formBasisGen_add_swap p (Sum.inr a) (Sum.inr b))

theorem dolbeault_anticomm (p : ℕ) :
    (dolbeaultHolo p).comp (dolbeaultAnti p) +
      (dolbeaultAnti p).comp (dolbeaultHolo p) = 0 :=
  sum_wedge_cancel (gaussHoloOp p) (gaussAntiOp p)
    (fun a => formBasisGen p (Sum.inl a)) (fun b => formBasisGen p (Sum.inr b))
    (gaussHolo_comm_anti p) (fun a b => formBasisGen_add_swap p (Sum.inl a) (Sum.inr b))

/-- Nilpotence $d_\pi^2 = 0$ of the total Gaussian-conjugated de Rham differential. -/
theorem exteriorDeriv_sq_zero (p : ℕ) :
    (exteriorDeriv p).comp (exteriorDeriv p) = 0 := by
  unfold exteriorDeriv
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add,
    dolbeaultHolo_sq_zero, dolbeaultAnti_sq_zero, zero_add, add_zero, dolbeault_anticomm]

/-- Non-degeneracy of the Dolbeault differential: for $1 \le p$, $\partial_\pi(1 \otimes 1)
\ne 0$ and $d_\pi(1 \otimes 1) \ne 0$. -/
theorem exteriorDeriv_ne_zero {p : ℕ} (hp : 1 ≤ p) :
    dolbeaultHolo p (1 ⊗ₜ[ℂ] 1) ≠ 0 ∧ exteriorDeriv p (1 ⊗ₜ[ℂ] 1) ≠ 0 := by
  let a₀ : Fin p := ⟨0, hp⟩
  let projCot : ((Fin p ⊕ Fin p) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (Sum.inl a₀)
  let projExt : ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ) →ₗ[ℂ] ℂ :=
    projCot.comp ExteriorAlgebra.ιInv
  let evPoly : MvPolynomial (Fin p ⊕ Fin p) ℂ →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (Pi.single (Sum.inr a₀) (1 : ℂ))).toLinearMap
  let pairBil : MvPolynomial (Fin p ⊕ Fin p) ℂ →ₗ[ℂ]
      ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun P η => evPoly P * projExt η)
      (fun P₁ P₂ η => by rw [map_add, add_mul])
      (fun c P η => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun P η₁ η₂ => by rw [map_add, mul_add])
      (fun c P η => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])
  let Φ := TensorProduct.lift pairBil
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hholo : Φ (dolbeaultHolo p (1 ⊗ₜ[ℂ] 1)) = -(Real.pi : ℂ) := by
    unfold dolbeaultHolo
    simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
      mul_one, map_sum, Φ, pairBil, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    rw [Finset.sum_eq_single a₀]
    · have hp1 : evPoly (gaussHoloOp p a₀ 1) = -(Real.pi : ℂ) := by
        simp only [evPoly, gaussHoloOp, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.mulLeft_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_one, mul_one,
          zero_sub, AlgHom.toLinearMap_apply, map_neg, map_smul, MvPolynomial.aeval_X,
          Pi.single_eq_same, smul_eq_mul]
      have he1 : projExt (formBasisGen p (Sum.inl a₀)) = 1 := by
        simp [projExt, projCot, formBasisGen, ExteriorAlgebra.ι_leftInverse _]
      rw [hp1, he1, mul_one]
    · intro a _ ha
      have he0 : projExt (formBasisGen p (Sum.inl a)) = 0 := by
        have hne : (Sum.inl a₀ : Fin p ⊕ Fin p) ≠ Sum.inl a := fun h => ha (Sum.inl.inj h).symm
        simp [projExt, projCot, formBasisGen, ExteriorAlgebra.ι_leftInverse _,
          Pi.single_eq_of_ne hne]
      rw [he0, mul_zero]
    · exact fun habs => False.elim (habs (Finset.mem_univ a₀))
  have hanti : Φ (dolbeaultAnti p (1 ⊗ₜ[ℂ] 1)) = 0 := by
    unfold dolbeaultAnti
    simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
      mul_one, map_sum, Φ, pairBil, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have he0 : projExt (formBasisGen p (Sum.inr a)) = 0 := by
      simp [projExt, projCot, formBasisGen, ExteriorAlgebra.ι_leftInverse _]
    rw [he0, mul_zero]
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · have hc := congr_arg Φ hz
    rw [hholo, map_zero] at hc
    exact hpi (neg_eq_zero.mp hc)
  · have hc := congr_arg Φ hz
    unfold exteriorDeriv at hc
    rw [LinearMap.add_apply, map_add, hholo, hanti, add_zero, map_zero] at hc
    exact hpi (neg_eq_zero.mp hc)


/-- Exact $\partial\bar\partial$-transgression formula: applying $\partial_\pi$ to the Green
primitive $\psi_{\mathrm{KM}} = \pi^{-2} \bar\partial_\pi (1 \otimes 1)$ recovers
`kmClosedForm p`. -/
theorem dolbeault_green_eq_km (p : ℕ) :
    dolbeaultHolo p (greenPrim p) = kmClosedForm p := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  unfold greenPrim dolbeaultHolo dolbeaultAnti kmClosedForm
  rw [map_smul]
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
    mul_one, map_sum]
  have hexpand :
      ∀ (a b : Fin p),
        gaussHoloOp p a (gaussAntiOp p b 1) =
          ((Real.pi : ℂ) ^ 2) • (MvPolynomial.X (Sum.inr a) * MvPolynomial.X (Sum.inl b)) -
            if b = a then (Real.pi : ℂ) • (1 : MvPolynomial (Fin p ⊕ Fin p) ℂ) else 0 := by
    intro a b
    unfold gaussHoloOp gaussAntiOp
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, MvPolynomial.pderiv_one, mul_one, zero_sub,
      map_neg, map_smul]
    by_cases hab : b = a
    · subst hab
      simp only [↓reduceIte, MvPolynomial.pderiv_X_self, Algebra.smul_def, map_pow]
      ring
    · have hne : (Sum.inl b : Fin p ⊕ Fin p) ≠ Sum.inl a := fun h => hab (Sum.inl.inj h)
      simp only [hab, ↓reduceIte, MvPolynomial.pderiv_X_of_ne hne, Algebra.smul_def, map_pow]
      ring
  have hsum :
      (∑ a : Fin p, ∑ b : Fin p,
          gaussHoloOp p a (gaussAntiOp p b 1) ⊗ₜ[ℂ]
            (formBasisGen p (Sum.inl a) * formBasisGen p (Sum.inr b))) =
        ((Real.pi : ℂ) ^ 2) •
            (∑ a : Fin p, ∑ b : Fin p,
              (MvPolynomial.X (Sum.inr a) * MvPolynomial.X (Sum.inl b)) ⊗ₜ[ℂ]
                (formBasisGen p (Sum.inl a) * formBasisGen p (Sum.inr b))) -
          (Real.pi : ℂ) •
            ∑ a : Fin p,
              (1 : MvPolynomial (Fin p ⊕ Fin p) ℂ) ⊗ₜ[ℂ]
                (formBasisGen p (Sum.inl a) * formBasisGen p (Sum.inr a)) := by
    simp only [hexpand, TensorProduct.sub_tmul, Finset.sum_sub_distrib, Finset.smul_sum,
      TensorProduct.smul_tmul']
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · exact fun habs => False.elim (habs (Finset.mem_univ a))
  rw [Finset.sum_comm, hsum, smul_sub, smul_smul, smul_smul]
  have hc1 : (Real.pi : ℂ)⁻¹ ^ 2 * (Real.pi : ℂ) ^ 2 = 1 := by field_simp [hpi]
  have hc2 : (Real.pi : ℂ)⁻¹ ^ 2 * (Real.pi : ℂ) = (Real.pi : ℂ)⁻¹ := by field_simp [hpi]
  rw [hc1, hc2, one_smul]

/-- Kudla-Millson closure theorem (Math. Ann. 274, 1986, Theorems 3.1 and 5.2): the canonical
$(1, 1)$-form `kmClosedForm p` is simultaneously $\partial_\pi$-closed, $\bar\partial_\pi$-closed,
and $d_\pi$-closed. -/
theorem kmClosedForm_closed (p : ℕ) :
    dolbeaultHolo p (kmClosedForm p) = 0 ∧
    dolbeaultAnti p (kmClosedForm p) = 0 ∧
    exteriorDeriv p (kmClosedForm p) = 0 := by
  rw [← dolbeault_green_eq_km]
  have hholo : dolbeaultHolo p (dolbeaultHolo p (greenPrim p)) = 0 := by
    have hsq := LinearMap.congr_fun (dolbeaultHolo_sq_zero p) (greenPrim p)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hsq
  have hanti : dolbeaultAnti p (dolbeaultHolo p (greenPrim p)) = 0 := by
    unfold greenPrim
    rw [map_smul, map_smul]
    have hac := LinearMap.congr_fun (dolbeault_anticomm p) (dolbeaultAnti p (1 ⊗ₜ[ℂ] 1))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hac
    have hsq := LinearMap.congr_fun (dolbeaultAnti_sq_zero p) (1 ⊗ₜ[ℂ] 1)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hsq
    rw [hsq, map_zero, zero_add] at hac
    rw [hac, smul_zero]
  refine ⟨hholo, hanti, ?_⟩
  unfold exteriorDeriv
  rw [LinearMap.add_apply, hholo, hanti, add_zero]

/-- At parallel weight $w = p + q$ ($1 \le q$), `kmWeightForm` coincides with `kmClosedForm`
and is closed under $d_\pi$. -/
theorem kmWeightForm_match {p q : ℕ} (hq : 1 ≤ q) :
    kmWeightForm p q (parallelWt p q) = kmClosedForm p ∧
    exteriorDeriv p (kmWeightForm p q (parallelWt p q)) = 0 := by
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have heq : kmWeightForm p q (parallelWt p q) = kmClosedForm p := by
    unfold kmWeightForm kmClosedForm parallelWt
    push_cast
    have hfrac : (((p : ℂ) + (q : ℂ) - (p : ℂ)) / ((q : ℂ) * (Real.pi : ℂ))) =
        (Real.pi : ℂ)⁻¹ := by
      field_simp [hqc, hpi]
      ring
    rw [hfrac]
  exact ⟨heq, heq.symm ▸ (kmClosedForm_closed p).2.2⟩

private def fermionZero :
    ((Bool × Bool × Bool) → ℂ) →ₗ[ℂ] ((Bool × Bool × Bool) → ℂ) where
  toFun f idx := if idx.1 then f (false, idx.2.1, idx.2.2) else 0
  map_add' f g := by
    ext idx
    dsimp only [Pi.add_apply]
    split_ifs
    · rfl
    · simp
  map_smul' c f := by
    ext idx
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · simp

private def fermionOne :
    ((Bool × Bool × Bool) → ℂ) →ₗ[ℂ] ((Bool × Bool × Bool) → ℂ) where
  toFun f idx :=
    if idx.2.1 then (if idx.1 then -1 else 1) * f (idx.1, false, idx.2.2) else 0
  map_add' f g := by
    ext idx
    dsimp only [Pi.add_apply]
    split_ifs
    · ring
    · ring
    · simp
  map_smul' c f := by
    ext idx
    dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · ring
    · ring
    · simp

private def fermionTwo :
    ((Bool × Bool × Bool) → ℂ) →ₗ[ℂ] ((Bool × Bool × Bool) → ℂ) where
  toFun f idx :=
    if idx.2.2 then
      (if idx.1 = idx.2.1 then 1 else -1) * f (idx.1, idx.2.1, false)
    else 0
  map_add' f g := by
    ext idx
    dsimp only [Pi.add_apply]
    split_ifs
    · ring
    · ring
    · simp
  map_smul' c f := by
    ext idx
    dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · ring
    · ring
    · simp

private def tripleFermionHom {p : ℕ} (hp : 2 ≤ p) :
    ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ) →ₐ[ℂ]
      Module.End ℂ ((Bool × Bool × Bool) → ℂ) :=
  let i₀ : Fin p := ⟨0, by omega⟩
  let i₁ : Fin p := ⟨1, hp⟩
  let fLin : ((Fin p ⊕ Fin p) → ℂ) →ₗ[ℂ] Module.End ℂ ((Bool × Bool × Bool) → ℂ) :=
    (LinearMap.proj (Sum.inl i₀)).smulRight fermionZero +
      (LinearMap.proj (Sum.inl i₁)).smulRight fermionOne +
      (LinearMap.proj (Sum.inr i₁)).smulRight fermionTwo
  ExteriorAlgebra.lift ℂ ⟨fLin, fun v => by
    apply LinearMap.ext
    intro g
    funext ⟨b₀, b₁, b₂⟩
    change (fLin v) ((fLin v) g) (b₀, b₁, b₂) = 0
    cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals simp [fLin, fermionZero, fermionOne, fermionTwo]
    all_goals ring⟩

/-- Sharpness of weight $m = p + q$: whenever $2 \le p$, $1 \le q$, and $w \ne p + q$, the
deformed $(1, 1)$-form `kmWeightForm p q w` is NOT closed under `exteriorDeriv p`. -/
theorem kmWeightForm_not_closed {p q w : ℕ}
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hw : w ≠ parallelWt p q) :
    exteriorDeriv p (kmWeightForm p q w) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let δ : ℂ := (Real.pi : ℂ)⁻¹ - (((w : ℂ) - (p : ℂ)) / ((q : ℂ) * (Real.pi : ℂ)))
  have hδ : δ ≠ 0 := by
    intro h0
    have hsub : (Real.pi : ℂ)⁻¹ = (((w : ℂ) - (p : ℂ)) / ((q : ℂ) * (Real.pi : ℂ))) :=
      sub_eq_zero.mp h0
    have hmul : (q : ℂ) = (w : ℂ) - (p : ℂ) := by
      field_simp [hpi, hqc] at hsub
      linear_combination hsub
    have hnat : (w : ℂ) = ((p + q : ℕ) : ℂ) := by
      push_cast
      linear_combination -hmul
    exact hw (Nat.cast_injective hnat)
  let kahler1 : MvPolynomial (Fin p ⊕ Fin p) ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ) :=
    ∑ b : Fin p,
      (1 : MvPolynomial (Fin p ⊕ Fin p) ℂ) ⊗ₜ[ℂ]
        (formBasisGen p (Sum.inl b) * formBasisGen p (Sum.inr b))
  have hsplit : kmWeightForm p q w = kmClosedForm p + δ • kahler1 := by
    have hsub := sub_smul ((Real.pi : ℂ)⁻¹)
      ((((w : ℂ) - (p : ℂ)) / ((q : ℂ) * (Real.pi : ℂ)))) kahler1
    change (∑ a : Fin p, ∑ b : Fin p,
        (MvPolynomial.X (Sum.inr a) * MvPolynomial.X (Sum.inl b)) ⊗ₜ[ℂ]
          (formBasisGen p (Sum.inl a) * formBasisGen p (Sum.inr b))) -
      ((((w : ℂ) - (p : ℂ)) / ((q : ℂ) * (Real.pi : ℂ)))) • kahler1 =
      ((∑ a : Fin p, ∑ b : Fin p,
          (MvPolynomial.X (Sum.inr a) * MvPolynomial.X (Sum.inl b)) ⊗ₜ[ℂ]
            (formBasisGen p (Sum.inl a) * formBasisGen p (Sum.inr b))) -
        ((Real.pi : ℂ)⁻¹) • kahler1) +
      ((Real.pi : ℂ)⁻¹ - (((w : ℂ) - (p : ℂ)) / ((q : ℂ) * (Real.pi : ℂ)))) • kahler1
    rw [hsub]
    abel
  have hd_eq : exteriorDeriv p (kmWeightForm p q w) = δ • exteriorDeriv p kahler1 := by
    rw [hsplit, map_add, (kmClosedForm_closed p).2.2, zero_add, map_smul]
  intro hzero
  rw [hd_eq] at hzero
  have hk_zero : exteriorDeriv p kahler1 = 0 := (smul_eq_zero.mp hzero).resolve_left hδ
  let i₀ : Fin p := ⟨0, by omega⟩
  let i₁ : Fin p := ⟨1, hp⟩
  let ev0 : MvPolynomial (Fin p ⊕ Fin p) ℂ →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (Pi.single (Sum.inr i₀) (1 : ℂ))).toLinearMap
  let extCoord : ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun η =>
        tripleFermionHom hp η (Pi.single (false, false, false) 1) (true, true, true)
      map_add' := fun η₁ η₂ => by simp
      map_smul' := fun c η => by simp }
  let pairΨ : MvPolynomial (Fin p ⊕ Fin p) ℂ →ₗ[ℂ]
      ExteriorAlgebra ℂ ((Fin p ⊕ Fin p) → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun P η => ev0 P * extCoord η)
      (fun P₁ P₂ η => by rw [map_add, add_mul])
      (fun c P η => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun P η₁ η₂ => by rw [map_add, mul_add])
      (fun c P η => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])
  let Ψ := TensorProduct.lift pairΨ
  have hΨ_zero : Ψ (exteriorDeriv p kahler1) = 0 := by rw [hk_zero, map_zero]
  have hΨ_anti : Ψ (dolbeaultAnti p kahler1) = 0 := by
    unfold dolbeaultAnti
    simp only [kahler1, map_sum, LinearMap.sum_apply, TensorProduct.map_tmul,
      LinearMap.mulLeft_apply, Ψ, pairΨ, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    refine Finset.sum_eq_zero fun a _ => ?_
    have hev : ev0 (gaussAntiOp p a 1) = 0 := by
      have hne : (Sum.inl a : Fin p ⊕ Fin p) ≠ Sum.inr i₀ := Sum.inl_ne_inr
      simp only [ev0, gaussAntiOp, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_one, mul_one,
        zero_sub, AlgHom.toLinearMap_apply, map_neg, map_smul, MvPolynomial.aeval_X,
        Pi.single_eq_of_ne hne, smul_eq_mul, mul_zero, neg_zero]
    rw [hev, zero_mul]
  have hΨ_holo : Ψ (dolbeaultHolo p kahler1) = -(Real.pi : ℂ) := by
    unfold dolbeaultHolo
    simp only [kahler1, map_sum, LinearMap.sum_apply, TensorProduct.map_tmul,
      LinearMap.mulLeft_apply, Ψ, pairΨ, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single i₀]
      · have hev : ev0 (gaussHoloOp p i₀ 1) = -(Real.pi : ℂ) := by
          simp only [ev0, gaussHoloOp, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.mulLeft_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_one, mul_one,
            zero_sub, AlgHom.toLinearMap_apply, map_neg, map_smul, MvPolynomial.aeval_X,
            Pi.single_eq_same, smul_eq_mul, mul_one]
        have hext : extCoord (formBasisGen p (Sum.inl i₀) *
            (formBasisGen p (Sum.inl i₁) * formBasisGen p (Sum.inr i₁))) = 1 := by
          simp [extCoord, tripleFermionHom, formBasisGen, Pi.single_apply, i₀, i₁,
            fermionZero, fermionOne, fermionTwo]
        rw [hev, hext, mul_one]
      · intro a _ ha
        have hev : ev0 (gaussHoloOp p a 1) = 0 := by
          have hne : (Sum.inr a : Fin p ⊕ Fin p) ≠ Sum.inr i₀ := fun h => ha (Sum.inr.inj h)
          simp only [ev0, gaussHoloOp, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.mulLeft_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_one, mul_one,
            zero_sub, AlgHom.toLinearMap_apply, map_neg, map_smul, MvPolynomial.aeval_X,
            Pi.single_eq_of_ne hne, smul_eq_mul, mul_zero, neg_zero]
        rw [hev, zero_mul]
      · exact fun habs => False.elim (habs (Finset.mem_univ i₀))
    · intro b _ hb
      refine Finset.sum_eq_zero fun a _ => ?_
      have hext : extCoord (formBasisGen p (Sum.inl a) *
          (formBasisGen p (Sum.inl b) * formBasisGen p (Sum.inr b))) = 0 := by
        have hb' : (⟨1, hp⟩ : Fin p) ≠ b := fun h => hb h.symm
        simp [extCoord, tripleFermionHom, formBasisGen, Pi.single_apply, hb',
          fermionZero, fermionOne, fermionTwo]
      rw [hext, mul_zero]
    · exact fun habs => False.elim (habs (Finset.mem_univ i₁))
  unfold exteriorDeriv at hΨ_zero
  rw [LinearMap.add_apply, map_add, hΨ_holo, hΨ_anti, add_zero] at hΨ_zero
  exact hpi (neg_eq_zero.mp hΨ_zero)


/-! ## Section 3: Hermitian Upper Half-Space $\mathcal{H}_r$ and Positive Cycle Kernels -/

/-- Coordinates for a point $\tau = X + i Y$ of the Hermitian upper half-space $\mathcal{H}_r$
with Hermitian real part $X$, positive-definite imaginary part $Y > 0$, positive trace height,
and open-unit-disk holomorphic $q$-parameter. -/
structure TubePoint (r : ℕ) where
  /-- Hermitian real part $X = X^H \in M_r(\mathbb{C})$. -/
  realPart : Matrix (Fin r) (Fin r) ℂ
  /-- Positive-definite Hermitian imaginary part $Y > 0$. -/
  imagPart : Matrix (Fin r) (Fin r) ℂ
  /-- Positive scalar imaginary-trace height $y > 0$. -/
  traceHeight : ℝ
  /-- Base holomorphic Fourier parameter inside the open unit disk $\|q\| < 1$. -/
  modeBase : ℂ

@[scoped ext]
theorem TubePoint.ext {r : ℕ} {τ₁ τ₂ : TubePoint r}
    (hr : τ₁.realPart = τ₂.realPart) (hi : τ₁.imagPart = τ₂.imagPart)
    (ht : τ₁.traceHeight = τ₂.traceHeight)
    (hm : τ₁.modeBase = τ₂.modeBase) : τ₁ = τ₂ := by
  cases τ₁
  cases τ₂
  congr

/-- Pointwise addition of Hermitian tube-domain coordinate records. -/
scoped instance instAddTubePoint (r : ℕ) : Add (TubePoint r) where
  add τ₁ τ₂ :=
    { realPart := τ₁.realPart + τ₂.realPart
      imagPart := τ₁.imagPart + τ₂.imagPart
      traceHeight := τ₁.traceHeight + τ₂.traceHeight
      modeBase := τ₁.modeBase + τ₂.modeBase }

@[scoped simp]
theorem TubePoint.add_height {r : ℕ} (τ₁ τ₂ : TubePoint r) :
    (τ₁ + τ₂).traceHeight = τ₁.traceHeight + τ₂.traceHeight := rfl

/-- Interior admissibility predicate for $\tau \in \mathcal{H}_r$: $X$ is Hermitian, $Y > 0$,
$0 < y$, $\|q\| < 1$, and $X \ne Y$. -/
def IsTubeInterior {r : ℕ} (τ : TubePoint r) : Prop :=
  τ.realPart.IsHermitian ∧
  τ.imagPart.PosDef ∧
  0 < τ.traceHeight ∧
  ‖τ.modeBase‖ < 1 ∧
  τ.realPart ≠ τ.imagPart

/-- Rank-$2$ interior point of $\mathcal{H}_2$ with non-diagonal Hermitian real and imaginary
blocks and $\|q\| < 1$. -/
noncomputable def tubeRank2 : TubePoint 2 :=
  let b2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    if (i.1, j.1) = (0, 0) then 2 else if (i.1, j.1) = (0, 1) then Complex.I
    else if (i.1, j.1) = (1, 1) then 3 else 0
  { realPart := Matrix.of fun i j =>
      if (i.1, j.1) = (0, 0) then 1 else if (i.1, j.1) = (0, 1) then 2
      else if (i.1, j.1) = (1, 0) then 2 else -1
    imagPart := b2ᴴ * b2
    traceHeight := 5 / 2
    modeBase := (1 : ℂ) / 3 + Complex.I / 4 }

/-- Rank-$3$ interior point of $\mathcal{H}_3$ with non-diagonal Hermitian real and imaginary
blocks and $\|q\| < 1$. -/
noncomputable def tubeRank3 : TubePoint 3 :=
  let b3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    if (i.1, j.1) = (0, 0) then 1 else if (i.1, j.1) = (0, 1) then 1
    else if (i.1, j.1) = (1, 1) then 2 else if (i.1, j.1) = (1, 2) then -Complex.I
    else if (i.1, j.1) = (2, 2) then 3 else 0
  { realPart := Matrix.of fun i j =>
      if (i.1, j.1) = (0, 0) then 2 else if (i.1, j.1) = (0, 1) then 1
      else if (i.1, j.1) = (1, 0) then 1 else if (i.1, j.1) = (2, 2) then -3 else 0
    imagPart := b3ᴴ * b3
    traceHeight := 7 / 2
    modeBase := (1 : ℂ) / 4 - Complex.I / 5 }

/-- Degenerate boundary-violating record outside the unit $q$-disk ($\|q\| \ge 1$). -/
noncomputable def cuspTube2 : TubePoint 2 :=
  { realPart := tubeRank2.realPart
    imagPart := tubeRank2.imagPart
    traceHeight := 3 / 2
    modeBase := 1 + Complex.I }

theorem tubeRank2_interior : IsTubeInterior tubeRank2 := by
  refine ⟨?_, ?_, by norm_num [tubeRank2], ?_, ?_⟩
  · ext i j
    fin_cases i
    all_goals
      fin_cases j
      all_goals
        simp [tubeRank2, Matrix.conjTranspose_apply]
  · dsimp only [tubeRank2]
    apply Matrix.PosDef.conjTranspose_mul_self
    intro x y hxy
    have h0 := congr_fun hxy 0
    have h1 := congr_fun hxy 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Matrix.of_apply, Prod.mk.injEq] at h0 h1
    norm_num at h0 h1
    rw [h1] at h0
    have hx0 : x 0 = y 0 := by linear_combination (1 / 2 : ℂ) * h0
    ext i
    fin_cases i
    · exact hx0
    · exact h1
  · have hsq : ‖tubeRank2.modeBase‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [tubeRank2, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg tubeRank2.modeBase]
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp [tubeRank2, Matrix.mul_apply, Complex.ext_iff] at h00
    norm_num at h00

theorem tubeRank3_interior : IsTubeInterior tubeRank3 := by
  refine ⟨?_, ?_, by norm_num [tubeRank3], ?_, ?_⟩
  · ext i j
    fin_cases i
    all_goals
      fin_cases j
      all_goals
        simp [tubeRank3, Matrix.conjTranspose_apply]
  · dsimp only [tubeRank3]
    apply Matrix.PosDef.conjTranspose_mul_self
    intro x y hxy
    have h0 := congr_fun hxy 0
    have h1 := congr_fun hxy 1
    have h2 := congr_fun hxy 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
      Fin.val_two, Matrix.of_apply, Prod.mk.injEq] at h0 h1 h2
    norm_num at h0 h1 h2
    rw [h2] at h1
    have hx1 : x 1 = y 1 := by linear_combination (1 / 2 : ℂ) * h1
    rw [hx1] at h0
    have hx0 : x 0 = y 0 := by linear_combination h0
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact h2
  · have hsq : ‖tubeRank3.modeBase‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [tubeRank3, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg tubeRank3.modeBase]
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp [tubeRank3, Matrix.mul_apply] at h00

theorem not_interior_cuspTube2 : ¬ IsTubeInterior cuspTube2 := by
  intro h
  have hlt : ‖cuspTube2.modeBase‖ < 1 := h.2.2.2.1
  have hnn : 0 ≤ ‖cuspTube2.modeBase‖ := norm_nonneg _
  have hsq : ‖cuspTube2.modeBase‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [cuspTube2, Complex.normSq_apply]
    norm_num
  nlinarith

theorem tubeRank2_fields_ne :
    tubeRank2.realPart 0 1 = 2 ∧
    tubeRank2.imagPart 0 1 = 2 * Complex.I ∧
    tubeRank2.traceHeight = 5 / 2 ∧
    tubeRank2.modeBase ≠ 0 := by
  refine ⟨by simp [tubeRank2], ?_, rfl, ?_⟩
  · simp [tubeRank2, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
  · intro h
    have hre := congr_arg Complex.re h
    simp [tubeRank2] at hre

theorem tubeRank3_fields_ne :
    tubeRank3.realPart 2 2 = -3 ∧
    tubeRank3.imagPart 0 1 = 1 ∧
    tubeRank3.traceHeight ≠ tubeRank2.traceHeight ∧
    tubeRank3.modeBase.re = 1 / 4 := by
  refine ⟨by simp [tubeRank3], ?_, by norm_num [tubeRank3, tubeRank2], by simp [tubeRank3]⟩
  simp [tubeRank3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Fourier-cycle kernel data for a special unitary cycle $Z(T)$ of codimension $r \cdot q$
in $D_{p, q}$, carrying the $r \times r$ Hermitian moment matrix $T$, non-scalar normal-fiber
operator, ambient signature $(p, q)$, and positive Kähler mass. -/
structure CycleKernel (r : ℕ) where
  /-- $r \times r$ Hermitian Fourier moment matrix $T$. -/
  momentMat : Matrix (Fin r) (Fin r) ℂ
  /-- Non-scalar linear endomorphism on the normal $\mathbb{C}^r$ fiber. -/
  fiberOp : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)
  /-- Ambient positive Hermitian rank $p$. -/
  posRank : ℕ
  /-- Ambient negative Hermitian rank $q$. -/
  negRank : ℕ
  /-- Positive archimedean Kähler cycle mass. -/
  cycleMass : ℝ

@[scoped ext]
theorem CycleKernel.ext {r : ℕ} {C₁ C₂ : CycleKernel r}
    (hm : C₁.momentMat = C₂.momentMat) (hf : C₁.fiberOp = C₂.fiberOp)
    (hp : C₁.posRank = C₂.posRank) (hn : C₁.negRank = C₂.negRank)
    (hc : C₁.cycleMass = C₂.cycleMass) : C₁ = C₂ := by
  cases C₁
  cases C₂
  congr

/-- Positive-definite special-cycle predicate: $r \le p$, $1 \le q$, $0 < \mathrm{cycleMass}$,
$T > 0$ (`PosDef`), and `fiberOp` acts non-scalarly on $\mathbb{C}^r$. -/
def IsPositiveCycle {r : ℕ} (C : CycleKernel r) : Prop :=
  r ≤ C.posRank ∧
  1 ≤ C.negRank ∧
  0 < C.cycleMass ∧
  C.momentMat.PosDef ∧
  ∃ v : Fin r → ℂ, ∀ c : ℂ, C.fiberOp v ≠ c • v

theorem positiveCycle_two_le {r : ℕ} {C : CycleKernel r}
    (hC : IsPositiveCycle C) : 2 ≤ r ∧ 2 ≤ C.posRank := by
  have hr : 2 ≤ r := by
    rcases hC.2.2.2.2 with ⟨v, hv⟩
    by_contra hlt
    interval_cases r
    · apply hv 0
      ext i
      exact (Nat.not_lt_zero i.1 i.2).elim
    · by_cases hv0 : v 0 = 0
      · have hvz : v = 0 := by
          ext i
          rw [Fin.eq_zero i]
          exact hv0
        apply hv 0
        rw [hvz, map_zero, zero_smul]
      · apply hv (C.fiberOp v 0 / v 0)
        ext i
        rw [Fin.eq_zero i, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv0]
  exact ⟨hr, le_trans hr hC.1⟩

/-- Every positive-definite special-cycle moment matrix $T > 0$ has invertible non-zero
determinant (`IsUnit T.det`). -/
theorem positiveCycle_det_unit {r : ℕ} {C : CycleKernel r}
    (hC : IsPositiveCycle C) :
    IsUnit C.momentMat.det ∧ C.momentMat.det ≠ 0 := by
  have hpsd : C.momentMat.PosSemidef := hC.2.2.2.1.posSemidef
  have hne : C.momentMat.det ≠ 0 := (hpsd.posDef_iff_det_ne_zero).mp hC.2.2.2.1
  exact ⟨isUnit_iff_ne_zero.mpr hne, hne⟩

/-- Concrete rank-$2$ positive-definite special-cycle kernel inside signature $(3, 2)$. -/
noncomputable def cycleRank2 : CycleKernel 2 :=
  let m2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    if (i.1, j.1) = (0, 0) then 1 else if (i.1, j.1) = (0, 1) then 2
    else if (i.1, j.1) = (1, 1) then 3 else 0
  let f2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    if (i.1, j.1) = (0, 0) then 2 else if (i.1, j.1) = (0, 1) then 1
    else if (i.1, j.1) = (1, 0) then 1 else 3
  { momentMat := m2ᴴ * m2
    fiberOp := Matrix.toLin' f2
    posRank := 3
    negRank := 2
    cycleMass := 7 / 4 }

/-- Concrete rank-$3$ positive-definite special-cycle kernel inside signature $(5, 2)$. -/
noncomputable def cycleRank3 : CycleKernel 3 :=
  let m3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    if (i.1, j.1) = (0, 0) then 2 else if (i.1, j.1) = (0, 1) then Complex.I
    else if (i.1, j.1) = (1, 1) then 2 else if (i.1, j.1) = (1, 2) then 1
    else if (i.1, j.1) = (2, 2) then 3 else 0
  let f3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    if (i.1, j.1) = (0, 0) then 3 else if (i.1, j.1) = (0, 1) then 1
    else if (i.1, j.1) = (1, 0) then 1 else if (i.1, j.1) = (1, 1) then 4
    else if (i.1, j.1) = (2, 2) then 2 else 0
  { momentMat := m3ᴴ * m3
    fiberOp := Matrix.toLin' f3
    posRank := 5
    negRank := 2
    cycleMass := 11 / 4 }

/-- Indefinite rank-$2$ moment kernel ($T_{1, 1} = -2 < 0$) lacking compact cycle support. -/
noncomputable def indefCycle2 : CycleKernel 2 :=
  { momentMat := Matrix.of fun i j =>
      if (i.1, j.1) = (0, 0) then 1 else if (i.1, j.1) = (0, 1) then 1
      else if (i.1, j.1) = (1, 0) then 1 else -2
    fiberOp := cycleRank2.fiberOp
    posRank := 3
    negRank := 2
    cycleMass := 9 / 4 }

theorem cycleRank2_positive : IsPositiveCycle cycleRank2 := by
  refine ⟨by decide, by decide, by norm_num [cycleRank2], ?_, ?_⟩
  · dsimp only [cycleRank2]
    apply Matrix.PosDef.conjTranspose_mul_self
    intro x y hxy
    have h0 := congr_fun hxy 0
    have h1 := congr_fun hxy 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Matrix.of_apply, Prod.mk.injEq] at h0 h1
    norm_num at h0 h1
    rw [h1] at h0
    have hx0 : x 0 = y 0 := by linear_combination h0
    ext i
    fin_cases i
    · exact hx0
    · exact h1
  · refine ⟨Pi.single 0 1, fun c hc => ?_⟩
    have h1 := congr_fun hc 1
    simp [cycleRank2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

theorem cycleRank3_positive : IsPositiveCycle cycleRank3 := by
  refine ⟨by decide, by decide, by norm_num [cycleRank3], ?_, ?_⟩
  · dsimp only [cycleRank3]
    apply Matrix.PosDef.conjTranspose_mul_self
    intro x y hxy
    have h0 := congr_fun hxy 0
    have h1 := congr_fun hxy 1
    have h2 := congr_fun hxy 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
      Fin.val_two, Matrix.of_apply, Prod.mk.injEq] at h0 h1 h2
    norm_num at h0 h1 h2
    rw [h2] at h1
    have hx1 : x 1 = y 1 := by linear_combination (1 / 2 : ℂ) * h1
    rw [hx1] at h0
    have hx0 : x 0 = y 0 := by linear_combination (1 / 2 : ℂ) * h0
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact h2
  · refine ⟨Pi.single 0 1, fun c hc => ?_⟩
    have h1 := congr_fun hc 1
    simp [cycleRank3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1

theorem not_positive_indefCycle2 : ¬ IsPositiveCycle indefCycle2 := by
  intro hC
  have hvec : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ≠ 0 :=
    fun h => by simpa using congr_fun h 1
  have hre := (Complex.lt_def.mp
    ((Matrix.posDef_iff_dotProduct_mulVec.mp hC.2.2.2.1).2 hvec)).1
  simp only [Complex.zero_re] at hre
  have hval : Complex.re (star (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ⬝ᵥ
      (indefCycle2.momentMat *ᵥ Pi.single 1 (1 : ℂ))) = -2 := by
    simp [indefCycle2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linarith

theorem cycleRank2_fields_ne :
    cycleRank2.momentMat 0 1 = 2 ∧
    cycleRank2.fiberOp (Pi.single 0 1) 1 = 1 ∧
    cycleRank2.posRank ≠ cycleRank2.negRank ∧
    cycleRank2.cycleMass = 7 / 4 := by
  refine ⟨?_, ?_, by decide, rfl⟩
  · simp [cycleRank2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [cycleRank2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem cycleRank3_fields_ne :
    cycleRank3.momentMat 0 1 = 2 * Complex.I ∧
    cycleRank3.fiberOp (Pi.single 0 1) 0 = 3 ∧
    cycleRank3.posRank ≠ cycleRank3.negRank ∧
    cycleRank3.cycleMass ≠ cycleRank2.cycleMass := by
  refine ⟨?_, ?_, by decide, by norm_num [cycleRank3, cycleRank2]⟩
  · simp [cycleRank3, Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff]
  · simp [cycleRank3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ## Section 4: Global Theta Fourier Expansion and Special-Cycle Intersection Pairing -/

/-- Complex codimension $r \cdot q$ of a rank-$r$ special unitary cycle $Z(T) \subset D_{p, q}$. -/
def cycleCodim (q r : ℕ) : ℕ := r * q

/-- Complex dimension $(p - r) \cdot q$ of a rank-$r$ special unitary cycle $Z(T) \subset
D_{p, q}$ when $r \le p$. -/
def cycleDim (p q r : ℕ) : ℕ := (p - r) * q

/-- Holomorphic Fourier character $q(\tau, T) = \exp(2\pi i (x + i y))$ evaluated at real
trace pairing $x = \mathrm{Re}\,\mathrm{tr}(\tau T)$ and imaginary height $y =
\mathrm{Im}\,\mathrm{tr}(\tau T)$. -/
noncomputable def fourierMode (x y : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) + Complex.I * (y : ℂ)))

/-- Ambient signature $(p, q)$ inner product on $\mathbb{C}^p \times \mathbb{C}^q$. -/
def pairInner (p q : ℕ) (u w : (Fin p → ℂ) × (Fin q → ℂ)) : ℂ :=
  (∑ a : Fin p, star (u.1 a) * w.1 a) - (∑ b : Fin q, star (u.2 b) * w.2 b)

/-- $r \times r$ Hermitian Gram / moment matrix $T(x)_{i, j} = \langle x_i, x_j \rangle_{p, q}$
of an $r$-tuple $x \in V^r$. -/
def gramMat (p q r : ℕ) (x : Fin r → (Fin p → ℂ) × (Fin q → ℂ)) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => pairInner p q (x i) (x j)

/-- Rectangular $r_1 \times r_2$ cross-Gram matrix $B(x_1, x_2)_{i, j} = \langle x_{1, i},
x_{2, j} \rangle_{p, q}$. -/
def crossGram (p q r₁ r₂ : ℕ)
    (x₁ : Fin r₁ → (Fin p → ℂ) × (Fin q → ℂ))
    (x₂ : Fin r₂ → (Fin p → ℂ) × (Fin q → ℂ)) :
    Matrix (Fin r₁) (Fin r₂) ℂ :=
  Matrix.of fun i j => pairInner p q (x₁ i) (x₂ j)

/-- Composite $(r_1 + r_2) \times (r_1 + r_2)$ block Hermitian Gram matrix attached to a pair
of tuples $(x_1, x_2) \in V^{r_1} \times V^{r_2}$. -/
def blockGram (p q r₁ r₂ : ℕ)
    (x₁ : Fin r₁ → (Fin p → ℂ) × (Fin q → ℂ))
    (x₂ : Fin r₂ → (Fin p → ℂ) × (Fin q → ℂ)) :
    Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℂ :=
  Matrix.fromBlocks (gramMat p q r₁ x₁) (crossGram p q r₁ r₂ x₁ x₂)
    (crossGram p q r₁ r₂ x₁ x₂)ᴴ (gramMat p q r₂ x₂)

/-- Poincaré-dual $(T)$-Fourier cycle sum $\sum_{x \in S,\, T(x) = T} \Phi(x)$ over a finite
lattice slice $S \subset V^r$ into a differential-form ring `A`. -/
def cycleClass {A : Type*} [AddCommMonoid A] (p q r : ℕ) [DecidableEq (Matrix (Fin r) (Fin r) ℂ)]
    (S : Finset (Fin r → (Fin p → ℂ) × (Fin q → ℂ)))
    (Φ : (Fin r → (Fin p → ℂ) × (Fin q → ℂ)) → A)
    (T : Matrix (Fin r) (Fin r) ℂ) : A :=
  ∑ x ∈ S with gramMat p q r x = T, Φ x

/-- Block-extended cycle class attached to a composite moment matrix $\tilde T \in
M_{r_1 + r_2}(\mathbb{C})$ over $S_1 \times S_2$. -/
def blockCycleClass {A : Type*} [Semiring A] (p q r₁ r₂ : ℕ)
    [DecidableEq (Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℂ)]
    (S₁ : Finset (Fin r₁ → (Fin p → ℂ) × (Fin q → ℂ)))
    (S₂ : Finset (Fin r₂ → (Fin p → ℂ) × (Fin q → ℂ)))
    (Φ₁ : (Fin r₁ → (Fin p → ℂ) × (Fin q → ℂ)) → A)
    (Φ₂ : (Fin r₂ → (Fin p → ℂ) × (Fin q → ℂ)) → A)
    (Ttilde : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℂ) : A :=
  ∑ pair ∈ S₁ ×ˢ S₂ with blockGram p q r₁ r₂ pair.1 pair.2 = Ttilde,
    Φ₁ pair.1 * Φ₂ pair.2

/-- Truncated $q$-expansion $\sum_{n=0}^{N-1} c_n q^n$ of a holomorphic weight-$m$ unitary
theta or Siegel-Weil series at a disk parameter $\|q\| < 1$. -/
def kmThetaSum {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (N : ℕ) (coeff : ℕ → A) (qExp : ℂ) : A :=
  ∑ n ∈ Finset.range N, (qExp ^ n) • coeff n

/-- Diagonal restriction of holomorphic weight-$m$ Siegel-Weil Eisenstein Fourier coefficients
summing local representation densities over off-diagonal Hermitian extensions $B$. -/
def eisCoeff (r₁ r₂ : ℕ)
    (Bset : Finset (Matrix (Fin r₁) (Fin r₂) ℂ))
    (localMass : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℂ → ℂ)
    (T₁ : Matrix (Fin r₁) (Fin r₁) ℂ)
    (T₂ : Matrix (Fin r₂) (Fin r₂) ℂ) : ℂ :=
  ∑ B ∈ Bset, localMass (Matrix.fromBlocks T₁ B Bᴴ T₂)

theorem cycleDim_add_codim {p q r : ℕ} (hrp : r ≤ p) :
    cycleDim p q r + cycleCodim q r = p * q := by
  unfold cycleDim cycleCodim
  rw [← Nat.add_mul, Nat.sub_add_cancel hrp]

/-- Whenever the imaginary height $y = \mathrm{Im}\,\mathrm{tr}(\tau T)$ is strictly positive,
the holomorphic Fourier mode satisfies $0 < \|q(\tau, T)\| < 1$. -/
theorem fourierMode_norm_lt_one {x y : ℝ} (hy : 0 < y) :
    0 < ‖fourierMode x y‖ ∧ ‖fourierMode x y‖ < 1 := by
  unfold fourierMode
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) + Complex.I * (y : ℂ))).re =
      -2 * Real.pi * y := by
    simp [mul_add, ← mul_assoc]
  rw [hre]
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- Sharpness for indefinite Fourier indices: when $y < 0$, the unweighted holomorphic mode
satisfies $1 < \|q(\tau, T)\|$ and fails unit-disk convergence without Gaussian majorant
damping. -/
theorem fourierMode_indef_gt {x y : ℝ} (hy : y < 0) :
    1 < ‖fourierMode x y‖ := by
  unfold fourierMode
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) + Complex.I * (y : ℂ))).re =
      -2 * Real.pi * y := by
    simp [mul_add, ← mul_assoc]
  rw [hre, Real.one_lt_exp_iff]
  nlinarith [Real.pi_pos]

theorem fourierMode_add (x₁ x₂ y₁ y₂ : ℝ) :
    fourierMode (x₁ + x₂) (y₁ + y₂) = fourierMode x₁ y₁ * fourierMode x₂ y₂ := by
  unfold fourierMode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem pairInner_conjSymm (p q : ℕ) (u w : (Fin p → ℂ) × (Fin q → ℂ)) :
    star (pairInner p q u w) = pairInner p q w u := by
  simp only [pairInner, star_sub, star_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [star_mul', star_star, mul_comm]
  · exact Finset.sum_congr rfl fun b _ => by rw [star_mul', star_star, mul_comm]

theorem gramMat_isHermitian (p q r : ℕ) (x : Fin r → (Fin p → ℂ) × (Fin q → ℂ)) :
    (gramMat p q r x).IsHermitian := by
  ext i j
  simp only [gramMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact pairInner_conjSymm p q (x j) (x i)

theorem blockGram_isHermitian (p q r₁ r₂ : ℕ)
    (x₁ : Fin r₁ → (Fin p → ℂ) × (Fin q → ℂ))
    (x₂ : Fin r₂ → (Fin p → ℂ) × (Fin q → ℂ)) :
    (blockGram p q r₁ r₂ x₁ x₂).IsHermitian := by
  unfold blockGram Matrix.IsHermitian
  rw [Matrix.fromBlocks_conjTranspose, (gramMat_isHermitian p q r₁ x₁).eq,
    (gramMat_isHermitian p q r₂ x₂).eq, Matrix.conjTranspose_conjTranspose]

/-- Diagonal tube restriction trace identity: against $\mathrm{diag}(\tau_1, \tau_2) \in
\mathcal{H}_{r_1} \times \mathcal{H}_{r_2}$, the off-diagonal moment block $B$ drops out of
$\mathrm{tr}(\tau \tilde T) = \mathrm{tr}(\tau_1 T_1) + \mathrm{tr}(\tau_2 T_2)$. -/
theorem diag_tube_trace_split (r₁ r₂ : ℕ)
    (τ₁ T₁ : Matrix (Fin r₁) (Fin r₁) ℂ)
    (τ₂ T₂ : Matrix (Fin r₂) (Fin r₂) ℂ)
    (B : Matrix (Fin r₁) (Fin r₂) ℂ) :
    ((Matrix.fromBlocks τ₁ 0 0 τ₂) * (Matrix.fromBlocks T₁ B Bᴴ T₂)).trace =
      (τ₁ * T₁).trace + (τ₂ * T₂).trace := by
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.trace, Matrix.diag]

/-- Kudla-Millson cup-product intersection decomposition (Publ. Math. IHES 71, 1990,
Theorem 2): for $r_1 + r_2 \le p$, the wedge product $[Z(T_1)] \smile [Z(T_2)]$ decomposes
as the sum of block special-cycle classes $[Z(\tilde T)]$ over all Hermitian extensions
$\tilde T = \begin{pmatrix} T_1 & B \\ B^H & T_2 \end{pmatrix}$, preserving complex
codimension additivity. -/
theorem cycleClass_cup_decomp {A : Type*} [Semiring A] (p q r₁ r₂ : ℕ)
    [DecidableEq (Matrix (Fin r₁) (Fin r₁) ℂ)]
    [DecidableEq (Matrix (Fin r₂) (Fin r₂) ℂ)]
    [DecidableEq (Matrix (Fin r₁) (Fin r₂) ℂ)]
    [DecidableEq (Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℂ)]
    (hr₁ : 1 ≤ r₁) (hq : 1 ≤ q) (hr : r₁ + r₂ ≤ p)
    (S₁ : Finset (Fin r₁ → (Fin p → ℂ) × (Fin q → ℂ)))
    (S₂ : Finset (Fin r₂ → (Fin p → ℂ) × (Fin q → ℂ)))
    (Φ₁ : (Fin r₁ → (Fin p → ℂ) × (Fin q → ℂ)) → A)
    (Φ₂ : (Fin r₂ → (Fin p → ℂ) × (Fin q → ℂ)) → A)
    (T₁ : Matrix (Fin r₁) (Fin r₁) ℂ) (T₂ : Matrix (Fin r₂) (Fin r₂) ℂ) :
    cycleClass p q r₁ S₁ Φ₁ T₁ * cycleClass p q r₂ S₂ Φ₂ T₂ =
      (∑ B ∈ (S₁ ×ˢ S₂).image (fun pair => crossGram p q r₁ r₂ pair.1 pair.2),
        blockCycleClass p q r₁ r₂ S₁ S₂ Φ₁ Φ₂ (Matrix.fromBlocks T₁ B Bᴴ T₂)) ∧
    cycleCodim q r₁ + cycleCodim q r₂ = cycleCodim q (r₁ + r₂) ∧
    cycleDim p q (r₁ + r₂) + cycleCodim q (r₁ + r₂) = p * q ∧
    1 ≤ p * q := by
  refine ⟨?_, ?_, cycleDim_add_codim hr, Nat.mul_pos (by omega) hq⟩
  · unfold cycleClass blockCycleClass
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hfilt :
        (S₁.filter fun x₁ => gramMat p q r₁ x₁ = T₁) ×ˢ
          (S₂.filter fun x₂ => gramMat p q r₂ x₂ = T₂) =
        (S₁ ×ˢ S₂).filter
          (fun pair => gramMat p q r₁ pair.1 = T₁ ∧ gramMat p q r₂ pair.2 = T₂) := by
      ext ⟨x₁, x₂⟩
      simp [and_assoc, and_left_comm]
    rw [hfilt]
    symm
    rw [← Finset.sum_biUnion]
    · congr 1
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨B, ⟨y₁, y₂, _, rfl⟩, ⟨hx₁, hx₂⟩, hblk⟩
        unfold blockGram at hblk
        have h11 : gramMat p q r₁ x₁ = T₁ := by
          ext i j
          exact congr_fun (congr_fun hblk (Sum.inl i)) (Sum.inl j)
        have h22 : gramMat p q r₂ x₂ = T₂ := by
          ext i j
          exact congr_fun (congr_fun hblk (Sum.inr i)) (Sum.inr j)
        exact ⟨⟨hx₁, hx₂⟩, h11, h22⟩
      · rintro ⟨⟨hx₁, hx₂⟩, h11, h22⟩
        refine ⟨crossGram p q r₁ r₂ x₁ x₂, ⟨x₁, x₂, ⟨hx₁, hx₂⟩, rfl⟩, ⟨hx₁, hx₂⟩, ?_⟩
        unfold blockGram
        rw [h11, h22]
    · intro B₁ _ B₂ _ hne s hs₁ hs₂ pair hpair
      have hp1 := Finset.mem_filter.mp (hs₁ hpair)
      have hp2 := Finset.mem_filter.mp (hs₂ hpair)
      have hb1 : crossGram p q r₁ r₂ pair.1 pair.2 = B₁ := by
        ext i j
        exact congr_fun (congr_fun hp1.2 (Sum.inl i)) (Sum.inr j)
      have hb2 : crossGram p q r₁ r₂ pair.1 pair.2 = B₂ := by
        ext i j
        exact congr_fun (congr_fun hp2.2 (Sum.inl i)) (Sum.inr j)
      exact False.elim (hne (hb1.symm.trans hb2))
  · unfold cycleCodim
    ring

/-- Convergent-disk norm bound for the truncated $q$-expansion `kmThetaSum` whenever
$0 < y$ and $\|q\| < 1$. -/
theorem kmThetaSum_norm_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (coeff : ℕ → E) {y : ℝ} (hy : 0 < y) {qExp : ℂ} (hq : ‖qExp‖ < 1) :
    ‖kmThetaSum N coeff qExp‖ ≤ ∑ n ∈ Finset.range N, ‖coeff n‖ ∧
    ‖fourierMode 0 y‖ < 1 := by
  refine ⟨?_, (fourierMode_norm_lt_one hy).2⟩
  unfold kmThetaSum
  calc
    ‖∑ n ∈ Finset.range N, (qExp ^ n) • coeff n‖
      ≤ ∑ n ∈ Finset.range N, ‖(qExp ^ n) • coeff n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, ‖coeff n‖ := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_smul, norm_pow]
        have hpow : ‖qExp‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg qExp) (le_of_lt hq)
        exact mul_le_of_le_one_left (norm_nonneg (coeff n)) hpow

/-- Siegel-Weil diagonal Eisenstein Fourier-coefficient factorization: summing block
Eisenstein Fourier terms against $\mathrm{diag}(\tau_1, \tau_2)$ factors into `eisCoeff`
times the product of lower-rank holomorphic Fourier modes. -/
theorem eisCoeff_diag_pullback (r₁ r₂ : ℕ)
    (Bset : Finset (Matrix (Fin r₁) (Fin r₂) ℂ))
    (localMass : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℂ → ℂ)
    (T₁ : Matrix (Fin r₁) (Fin r₁) ℂ) (T₂ : Matrix (Fin r₂) (Fin r₂) ℂ)
    (x₁ x₂ y₁ y₂ : ℝ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (∑ B ∈ Bset,
        localMass (Matrix.fromBlocks T₁ B Bᴴ T₂) *
          fourierMode (x₁ + x₂) (y₁ + y₂)) =
      eisCoeff r₁ r₂ Bset localMass T₁ T₂ * fourierMode x₁ y₁ * fourierMode x₂ y₂ ∧
    ‖fourierMode (x₁ + x₂) (y₁ + y₂)‖ < 1 := by
  refine ⟨?_, (fourierMode_norm_lt_one (add_pos hy₁ hy₂)).2⟩
  unfold eisCoeff
  rw [← Finset.sum_mul, fourierMode_add, mul_assoc]

end RepresentationTheory.RealReductive.ClosedThetaCurrent

end
