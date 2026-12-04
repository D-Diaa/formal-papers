module

public import PaperLib.Dynamics.MoralesRamisIntegrability.KimuraTable
public import PaperLib.Dynamics.MoralesRamisIntegrability.LiouvilleIntegrability

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Yoshida's Homogeneous Quartic Potential

Darboux-point geometry, two-ray Yoshida-coefficient arithmetic exclusion, and exceptional
complex-meromorphic Liouville integrability for Yoshida's coupled homogeneous quartic potential
$U_\varepsilon(q_0, q_1) = \frac{1}{4}(q_0^4 + q_1^4) + \frac{\varepsilon}{2} q_0^2 q_1^2$
($\varepsilon \in \mathbb{C}$):

1. **Potential, Gradient, and Hessian**: `Dynamics.yoshidaQuarticPotential`, its natural
   Hamiltonian, degree-$4$ complex homogeneity, global complex analyticity, and coordinate formulas
   for $\nabla U_\varepsilon$ and $D^2 U_\varepsilon$.
2. **Coordinate-Axis and Diagonal Darboux Rays & Arithmetic Exclusion**: the coordinate-axis
   Darboux point $e_0 = (1, 0)$ with Yoshida coefficient $\varepsilon$, the diagonal Darboux point
   $(a, a)$ ($a^2 = (1 + \varepsilon)^{-1}$ for $1 + \varepsilon \ne 0$) with Yoshida coefficient
   $\frac{3 - \varepsilon}{1 + \varepsilon}$, and complete $k = 4$ Morales–Ramis–Simó table
   exclusion for $\varepsilon \in \mathbb{C} \setminus \{0, 1, 3\}$.
3. **Unconditional Liouville Integrability at $\varepsilon \in \{0, 1, 3\}$**: explicit
   complex-meromorphic Liouville families and integrability on every open
   $\Omega \subseteq \mathbb{C}^2$ at $\varepsilon = 0$, $\varepsilon = 1$, and $\varepsilon = 3$.

## Main declarations

- `Dynamics.yoshidaQuarticPotential`, `Dynamics.naturalHamiltonian_yoshidaQuarticPotential_apply`
- `Dynamics.isComplexHomogeneousOn_yoshidaQuarticPotential`,
  `Dynamics.analyticOnNhd_yoshidaQuarticPotential`,
  `Dynamics.complexGrad_yoshidaQuarticPotential_apply_zero`,
  `Dynamics.complexGrad_yoshidaQuarticPotential_apply_one`,
  `Dynamics.complexHessian_yoshidaQuarticPotential_apply_zero`,
  `Dynamics.complexHessian_yoshidaQuarticPotential_apply_one`
- `Dynamics.isDarbouxPoint_yoshidaQuartic_axis`,
  `Dynamics.hasEigenvector_complexHessian_yoshidaQuartic_axis`,
  `Dynamics.isYoshidaCoefficient_yoshidaQuartic_axis`,
  `Dynamics.exists_sq_inv_isDarbouxPoint_yoshidaQuartic_diag`,
  `Dynamics.exists_isDarbouxPoint_yoshidaQuartic_diag`
- `Dynamics.not_inMoralesRamisTable_yoshidaQuartic_of_ne`
- `Dynamics.exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_zero`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_zero`,
  `Dynamics.exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_one`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_one`,
  `Dynamics.exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_three`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_three`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_of_eq`

## Source correspondence

- `\label{sec:yoshida_quartic_potential}`: module overview of Yoshida's homogeneous quartic
  potential.
- `\label{def:yoshida_quartic_potential}`: `Dynamics.yoshidaQuarticPotential`,
  `Dynamics.yoshidaQuarticPotential_def`, `Dynamics.yoshidaQuarticPotential_apply`,
  `Dynamics.naturalHamiltonian_yoshidaQuarticPotential_apply`.
- `\label{prop:yoshida_quartic_darboux_exclusion}`:
  `Dynamics.analyticOnNhd_yoshidaQuarticPotential`,
  `Dynamics.isComplexHomogeneousOn_yoshidaQuarticPotential`,
  `Dynamics.complexGrad_yoshidaQuarticPotential_apply_zero`,
  `Dynamics.complexGrad_yoshidaQuarticPotential_apply_one`,
  `Dynamics.complexHessian_yoshidaQuarticPotential_apply_zero`,
  `Dynamics.complexHessian_yoshidaQuarticPotential_apply_one`,
  `Dynamics.isDarbouxPoint_yoshidaQuartic_axis`,
  `Dynamics.hasEigenvector_complexHessian_yoshidaQuartic_axis`,
  `Dynamics.isYoshidaCoefficient_yoshidaQuartic_axis`,
  `Dynamics.exists_sq_inv_isDarbouxPoint_yoshidaQuartic_diag`,
  `Dynamics.exists_isDarbouxPoint_yoshidaQuartic_diag`,
  `Dynamics.not_inMoralesRamisTable_yoshidaQuartic_of_ne`.
- `\label{prop:yoshida_quartic_integrable_couplings}`:
  `Dynamics.yoshidaQuarticPotential_zero_apply`, `Dynamics.yoshidaQuarticPotential_one_apply`,
  `Dynamics.yoshidaQuarticPotential_three_apply`,
  `Dynamics.exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_zero`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_zero`,
  `Dynamics.exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_one`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_one`,
  `Dynamics.exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_three`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_three`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_of_eq`.
-/

@[expose] public section

namespace Dynamics

section YoshidaQuarticDefinition

/-- Yoshida's two-degree-of-freedom homogeneous quartic potential
$U_\varepsilon(q_0, q_1) = \frac{1}{4}(q_0^4 + q_1^4) + \frac{\varepsilon}{2} q_0^2 q_1^2$ on
$\mathbb{C}^2$ with complex coupling parameter $\varepsilon \in \mathbb{C}$. -/
noncomputable def yoshidaQuarticPotential (ε : ℂ) (q : Fin 2 → ℂ) : ℂ :=
  (4 : ℂ)⁻¹ * (q 0 ^ 4 + q 1 ^ 4) + (ε / 2) * (q 0 ^ 2 * q 1 ^ 2)

/-- Definitional equality for `yoshidaQuarticPotential`. -/
lemma yoshidaQuarticPotential_def (ε : ℂ) :
    yoshidaQuarticPotential ε =
      fun q ↦ (4 : ℂ)⁻¹ * (q 0 ^ 4 + q 1 ^ 4) + (ε / 2) * (q 0 ^ 2 * q 1 ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `yoshidaQuarticPotential`. -/
@[simp, grind =]
lemma yoshidaQuarticPotential_apply (ε : ℂ) (q : Fin 2 → ℂ) :
    yoshidaQuarticPotential ε q =
      (4 : ℂ)⁻¹ * (q 0 ^ 4 + q 1 ^ 4) + (ε / 2) * (q 0 ^ 2 * q 1 ^ 2) :=
  rfl

/-- Coordinate formula for the natural Hamiltonian
$H_{U_\varepsilon}(p, q) = \frac{1}{2}(p_0^2 + p_1^2) + \frac{1}{4}(q_0^4 + q_1^4) +
\frac{\varepsilon}{2} q_0^2 q_1^2$ associated with `yoshidaQuarticPotential ε`. -/
theorem naturalHamiltonian_yoshidaQuarticPotential_apply (ε : ℂ)
    (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    naturalHamiltonian (yoshidaQuarticPotential ε) z =
      (2 : ℂ)⁻¹ * (z.1 0 ^ 2 + z.1 1 ^ 2) +
        ((4 : ℂ)⁻¹ * (z.2 0 ^ 4 + z.2 1 ^ 4) + (ε / 2) * (z.2 0 ^ 2 * z.2 1 ^ 2)) := by
  rw [naturalHamiltonian_apply, complexKineticEnergy_apply, Fin.sum_univ_two,
    yoshidaQuarticPotential_apply]

end YoshidaQuarticDefinition

section YoshidaQuarticDarboux

/-- For every $\varepsilon \in \mathbb{C}$ and $\Omega \subseteq \mathbb{C}^2$,
`yoshidaQuarticPotential ε` is complex-homogeneous of degree $4$ on $\Omega$. -/
theorem isComplexHomogeneousOn_yoshidaQuarticPotential (ε : ℂ) (Ω : Set (Fin 2 → ℂ)) :
    IsComplexHomogeneousOn 4 (yoshidaQuarticPotential ε) Ω := by
  rw [isComplexHomogeneousOn_iff]
  refine fun ζ ↦ imp_intro fun q ↦ imp_intro ?_
  simp only [yoshidaQuarticPotential_apply, Pi.smul_apply, smul_eq_mul]
  have hz4 : ζ ^ (4 : ℤ) = ζ ^ (4 : ℕ) := zpow_natCast ζ 4
  rw [hz4]; ring

private noncomputable def coordProj (i : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) i

@[simp]
private lemma coordProj_apply (i : Fin 2) (v : Fin 2 → ℂ) : coordProj i v = v i := rfl

private lemma analyticAt_yoshidaQuarticPotential (ε : ℂ) (q : Fin 2 → ℂ) :
    AnalyticAt ℂ (yoshidaQuarticPotential ε) q :=
  (analyticAt_const.mul ((((coordProj 0).analyticAt q).pow 4).add
    (((coordProj 1).analyticAt q).pow 4))).add
    (analyticAt_const.mul ((((coordProj 0).analyticAt q).pow 2).mul
      (((coordProj 1).analyticAt q).pow 2)))

/-- For every $\varepsilon \in \mathbb{C}$ and $\Omega \subseteq \mathbb{C}^2$,
`yoshidaQuarticPotential ε` is complex-analytic on neighborhoods of $\Omega$. -/
theorem analyticOnNhd_yoshidaQuarticPotential (ε : ℂ) (Ω : Set (Fin 2 → ℂ)) :
    AnalyticOnNhd ℂ (yoshidaQuarticPotential ε) Ω :=
  fun q ↦ imp_intro (analyticAt_yoshidaQuarticPotential ε q)

private noncomputable def yoshidaQuarticFDeriv (ε : ℂ) (q : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (q 0 ^ 3 + ε * q 0 * q 1 ^ 2) • coordProj 0 + (q 1 ^ 3 + ε * q 0 ^ 2 * q 1) • coordProj 1

private lemma hasFDerivAt_coord_two {f : (Fin 2 → ℂ) → ℂ} {L : (Fin 2 → ℂ) →L[ℂ] ℂ}
    {a0 a1 : ℂ} {c : Fin 2 → ℂ} (hL : HasFDerivAt f L c)
    (hval : ∀ v, L v = a0 * v 0 + a1 * v 1) :
    HasFDerivAt f (a0 • coordProj 0 + a1 • coordProj 1) c := by
  have heq : L = a0 • coordProj 0 + a1 • coordProj 1 :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [hval v]; simp only [add_apply, smul_apply, coordProj_apply, smul_eq_mul]
  exact heq ▸ hL

private lemma hasFDerivAt_yoshidaQuarticPotential (ε : ℂ) (q : Fin 2 → ℂ) :
    HasFDerivAt (yoshidaQuarticPotential ε) (yoshidaQuarticFDeriv ε q) q := by
  have h0 : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 0) (coordProj 0) q := (coordProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 1) (coordProj 1) q := (coordProj 1).hasFDerivAt
  have ht1 := HasFDerivAt.const_mul
    (HasFDerivAt.add (HasFDerivAt.pow h0 4) (HasFDerivAt.pow h1 4)) (4 : ℂ)⁻¹
  have ht2 := HasFDerivAt.const_mul
    (HasFDerivAt.mul (HasFDerivAt.pow h0 2) (HasFDerivAt.pow h1 2)) (ε / 2)
  exact hasFDerivAt_coord_two (HasFDerivAt.add ht1 ht2) fun v ↦ by
    simp only [add_apply, smul_apply, coordProj_apply, smul_eq_mul]; ring

private lemma fderiv_yoshidaQuarticPotential_eq (ε : ℂ) :
    fderiv ℂ (yoshidaQuarticPotential ε) = yoshidaQuarticFDeriv ε := by
  ext q v; rw [(hasFDerivAt_yoshidaQuarticPotential ε q).fderiv]

/-- First coordinate $\nabla U_\varepsilon(c)_0 = c_0^3 + \varepsilon c_0 c_1^2$ of the complex
gradient of Yoshida's homogeneous quartic potential at any $c \in \mathbb{C}^2$. -/
theorem complexGrad_yoshidaQuarticPotential_apply_zero (ε : ℂ) (c : Fin 2 → ℂ) :
    complexGrad (yoshidaQuarticPotential ε) c 0 = c 0 ^ 3 + ε * c 0 * c 1 ^ 2 := by
  rw [complexGrad_apply, fderiv_yoshidaQuarticPotential_eq]; simp [yoshidaQuarticFDeriv]

/-- Second coordinate $\nabla U_\varepsilon(c)_1 = c_1^3 + \varepsilon c_0^2 c_1$ of the complex
gradient of Yoshida's homogeneous quartic potential at any $c \in \mathbb{C}^2$. -/
theorem complexGrad_yoshidaQuarticPotential_apply_one (ε : ℂ) (c : Fin 2 → ℂ) :
    complexGrad (yoshidaQuarticPotential ε) c 1 = c 1 ^ 3 + ε * c 0 ^ 2 * c 1 := by
  rw [complexGrad_apply, fderiv_yoshidaQuarticPotential_eq]; simp [yoshidaQuarticFDeriv]

private lemma hasFDerivAt_yoshidaQuarticFDeriv (ε : ℂ) (c : Fin 2 → ℂ) :
    HasFDerivAt (yoshidaQuarticFDeriv ε)
      (ContinuousLinearMap.smulRight
          ((3 * c 0 ^ 2 + ε * c 1 ^ 2) • coordProj 0 + (2 * ε * c 0 * c 1) • coordProj 1)
          (coordProj 0) +
        ContinuousLinearMap.smulRight
          ((2 * ε * c 0 * c 1) • coordProj 0 + (3 * c 1 ^ 2 + ε * c 0 ^ 2) • coordProj 1)
          (coordProj 1)) c := by
  have h0 : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 0) (coordProj 0) c := (coordProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 1) (coordProj 1) c := (coordProj 1).hasFDerivAt
  have hc0 := hasFDerivAt_coord_two (a0 := 3 * c 0 ^ 2 + ε * c 1 ^ 2) (a1 := 2 * ε * c 0 * c 1)
    (HasFDerivAt.add (HasFDerivAt.pow h0 3)
      (HasFDerivAt.mul (HasFDerivAt.const_mul h0 ε) (HasFDerivAt.pow h1 2)))
    fun v ↦ by simp only [add_apply, smul_apply, coordProj_apply, smul_eq_mul]; ring
  have hc1 := hasFDerivAt_coord_two (a0 := 2 * ε * c 0 * c 1) (a1 := 3 * c 1 ^ 2 + ε * c 0 ^ 2)
    (HasFDerivAt.add (HasFDerivAt.pow h1 3)
      (HasFDerivAt.mul (HasFDerivAt.const_mul (HasFDerivAt.pow h0 2) ε) h1))
    fun v ↦ by simp only [add_apply, smul_apply, coordProj_apply, smul_eq_mul]; ring
  exact HasFDerivAt.add (HasFDerivAt.smul_const hc0 (coordProj 0))
    (HasFDerivAt.smul_const hc1 (coordProj 1))

/-- First coordinate $\bigl(D^2 U_\varepsilon(c)(v)\bigr)_0 =
(3 c_0^2 + \varepsilon c_1^2) v_0 + 2 \varepsilon c_0 c_1 v_1$ of $D^2 U_\varepsilon(c)(v)$. -/
theorem complexHessian_yoshidaQuarticPotential_apply_zero (ε : ℂ) (c v : Fin 2 → ℂ) :
    complexHessian (yoshidaQuarticPotential ε) c v 0 =
      (3 * c 0 ^ 2 + ε * c 1 ^ 2) * v 0 + 2 * ε * c 0 * c 1 * v 1 := by
  rw [complexHessian_apply, fderiv_yoshidaQuarticPotential_eq,
    (hasFDerivAt_yoshidaQuarticFDeriv ε c).fderiv]
  simp [smul_eq_mul]

/-- Second coordinate $\bigl(D^2 U_\varepsilon(c)(v)\bigr)_1 =
2 \varepsilon c_0 c_1 v_0 + (3 c_1^2 + \varepsilon c_0^2) v_1$ of $D^2 U_\varepsilon(c)(v)$. -/
theorem complexHessian_yoshidaQuarticPotential_apply_one (ε : ℂ) (c v : Fin 2 → ℂ) :
    complexHessian (yoshidaQuarticPotential ε) c v 1 =
      2 * ε * c 0 * c 1 * v 0 + (3 * c 1 ^ 2 + ε * c 0 ^ 2) * v 1 := by
  rw [complexHessian_apply, fderiv_yoshidaQuarticPotential_eq,
    (hasFDerivAt_yoshidaQuarticFDeriv ε c).fderiv]
  simp [smul_eq_mul]

/-- For every $\varepsilon \in \mathbb{C}$, $e_0 = (1, 0)$ is a complex Darboux point of
$U_\varepsilon$ on $\mathbb{C}^2 \setminus \{0\}$. -/
theorem isDarbouxPoint_yoshidaQuartic_axis (ε : ℂ) :
    IsDarbouxPoint (yoshidaQuarticPotential ε) {q : Fin 2 → ℂ | q ≠ 0} (Pi.single 0 1) := by
  let e0 : Fin 2 → ℂ := Pi.single 0 1
  have hne : e0 ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e0] using congr_fun h 0)
  rw [isDarbouxPoint_iff]
  refine ⟨hne, hne, analyticAt_yoshidaQuarticPotential ε e0, ?_⟩
  ext i; fin_cases i
  · rw [Fin.zero_eta, complexGrad_yoshidaQuarticPotential_apply_zero]; simp
  · rw [Fin.mk_one, complexGrad_yoshidaQuarticPotential_apply_one]; simp

/-- At $e_0 = (1, 0)$, the transverse vector $e_1 = (0, 1)$ is an eigenvector of
$D^2 U_\varepsilon(1, 0)$ with eigenvalue $\varepsilon$. -/
theorem hasEigenvector_complexHessian_yoshidaQuartic_axis (ε : ℂ) :
    Module.End.HasEigenvector
      (complexHessian (yoshidaQuarticPotential ε) (Pi.single 0 1)) ε (Pi.single 1 1) := by
  let e1 : Fin 2 → ℂ := Pi.single 1 1
  have hne : e1 ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e1] using congr_fun h 1)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
  ext i; fin_cases i
  · rw [Fin.zero_eta, complexHessian_yoshidaQuarticPotential_apply_zero]; simp
  · rw [Fin.mk_one, complexHessian_yoshidaQuarticPotential_apply_one]; simp

/-- At the coordinate-axis Darboux point $e_0 = (1, 0)$ of $U_\varepsilon$, $\varepsilon$ is a
Yoshida coefficient (with transverse eigenvector $e_1 = (0, 1)$). -/
theorem isYoshidaCoefficient_yoshidaQuartic_axis (ε : ℂ) :
    IsYoshidaCoefficient (yoshidaQuarticPotential ε) (Pi.single 0 1) ε :=
  isYoshidaCoefficient_iff.mpr
    (Module.End.hasEigenvalue_of_hasEigenvector
      (hasEigenvector_complexHessian_yoshidaQuartic_axis ε))

/-- Whenever $1 + \varepsilon \ne 0$, there exists $a \in \mathbb{C}$ satisfying
$a^2 = (1 + \varepsilon)^{-1}$ such that $c_{\mathrm{diag}} = (a, a)$ is a complex Darboux point
of $U_\varepsilon$ on $\mathbb{C}^2 \setminus \{0\}$, $(1, -1)$ is an eigenvector of
$D^2 U_\varepsilon(a, a)$ with eigenvalue $\frac{3 - \varepsilon}{1 + \varepsilon}$, and
$\frac{3 - \varepsilon}{1 + \varepsilon}$ is a Yoshida coefficient at $(a, a)$. -/
theorem exists_sq_inv_isDarbouxPoint_yoshidaQuartic_diag {ε : ℂ} (hε : 1 + ε ≠ 0) :
    ∃ a : ℂ, a ^ 2 = (1 + ε)⁻¹ ∧
      IsDarbouxPoint (yoshidaQuarticPotential ε) {q : Fin 2 → ℂ | q ≠ 0}
        (Function.const (Fin 2) a) ∧
      Module.End.HasEigenvector
        (complexHessian (yoshidaQuarticPotential ε) (Function.const (Fin 2) a))
        ((3 - ε) / (1 + ε)) (fun i : Fin 2 ↦ if i = 0 then 1 else -1) ∧
      IsYoshidaCoefficient (yoshidaQuarticPotential ε) (Function.const (Fin 2) a)
        ((3 - ε) / (1 + ε)) := by
  let a : ℂ := Complex.exp (Complex.log ((1 + ε)⁻¹) / 2)
  have hinv : (1 + ε)⁻¹ ≠ 0 := inv_ne_zero hε
  have ha2 : a ^ 2 = (1 + ε)⁻¹ := by
    dsimp [a]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hinv]
  have ha_ne : a ≠ 0 := fun ha0 ↦ hinv (by rw [← ha2, ha0, zero_pow two_ne_zero])
  let c : Fin 2 → ℂ := Function.const (Fin 2) a
  have hc_ne : c ≠ 0 := fun h ↦ ha_ne (congr_fun h 0)
  have hdarb : IsDarbouxPoint (yoshidaQuarticPotential ε) {q : Fin 2 → ℂ | q ≠ 0} c := by
    rw [isDarbouxPoint_iff]
    refine ⟨hc_ne, hc_ne, analyticAt_yoshidaQuarticPotential ε c, ?_⟩
    have ha3 : a ^ 3 + ε * a * a ^ 2 = a := by
      calc a ^ 3 + ε * a * a ^ 2 = a * (a ^ 2 * (1 + ε)) := by ring
        _ = a * ((1 + ε)⁻¹ * (1 + ε)) := by rw [ha2]
        _ = a := by rw [inv_mul_cancel₀ hε, mul_one]
    ext i; fin_cases i
    · rw [Fin.zero_eta, complexGrad_yoshidaQuarticPotential_apply_zero]; exact ha3
    · rw [Fin.mk_one, complexGrad_yoshidaQuarticPotential_apply_one]
      exact (by ring : a ^ 3 + ε * a ^ 2 * a = a ^ 3 + ε * a * a ^ 2).trans ha3
  let v : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -1
  have hv_ne : v ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congr_fun h 0)
  have heig : Module.End.HasEigenvector
      (complexHessian (yoshidaQuarticPotential ε) c) ((3 - ε) / (1 + ε)) v := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul,
        complexHessian_yoshidaQuarticPotential_apply_zero, c, v, Function.const_apply,
        one_ne_zero, reduceIte]
      rw [div_eq_mul_inv, ← ha2]; ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul,
        complexHessian_yoshidaQuarticPotential_apply_one, c, v, Function.const_apply,
        one_ne_zero, reduceIte]
      rw [div_eq_mul_inv, ← ha2]; ring
  exact ⟨a, ha2, hdarb, heig,
    isYoshidaCoefficient_iff.mpr (Module.End.hasEigenvalue_of_hasEigenvector heig)⟩

/-- Whenever $1 + \varepsilon \ne 0$, Yoshida's homogeneous quartic potential $U_\varepsilon$
admits a complex Darboux point $c \in \mathbb{C}^2 \setminus \{0\}$ carrying the Yoshida
coefficient $\frac{3 - \varepsilon}{1 + \varepsilon}$. -/
theorem exists_isDarbouxPoint_yoshidaQuartic_diag {ε : ℂ} (hε : 1 + ε ≠ 0) :
    ∃ c : Fin 2 → ℂ,
      IsDarbouxPoint (yoshidaQuarticPotential ε) {q : Fin 2 → ℂ | q ≠ 0} c ∧
        IsYoshidaCoefficient (yoshidaQuarticPotential ε) c ((3 - ε) / (1 + ε)) :=
  let ⟨a, h⟩ := exists_sq_inv_isDarbouxPoint_yoshidaQuartic_diag hε
  ⟨Function.const (Fin 2) a, h.2.1, h.2.2.2⟩

end YoshidaQuarticDarboux

section YoshidaQuarticExclusion

private lemma abs_lt_of_sq_lt_sq {a b : ℤ} (hb : 0 ≤ b) (h : (a : ℝ) ^ 2 < (b : ℝ) ^ 2) :
    -b < a ∧ a < b := by
  have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  exact ⟨by exact_mod_cast (by nlinarith : -(b : ℝ) < (a : ℝ)),
    by exact_mod_cast (by nlinarith : (a : ℝ) < (b : ℝ))⟩

private lemma mem_candidates_of_inRealMoralesRamisTable_four_le {lam : ℝ}
    (h : InRealMoralesRamisTable 4 lam) (hle : lam ≤ 25 / 7) :
    lam = 0 ∨ lam = 7 / 72 ∨ lam = 3 / 8 ∨ lam = 55 / 72 ∨
      lam = 1 ∨ lam = 3 ∨ lam = 247 / 72 := by
  rcases inRealMoralesRamisTable_four_iff.mp h with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
  · have ⟨hlo, hhi⟩ := abs_lt_of_sq_lt_sq (a := 4 * p - 1) (b := 6) (by decide)
      (by push_cast; linarith)
    rcases (by omega : p = -1 ∨ p = 0 ∨ p = 1) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hp]; norm_num))))))
    · exact Or.inl (by rw [hp]; norm_num)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hp]; norm_num)))))
  · have ⟨hlo, hhi⟩ := abs_lt_of_sq_lt_sq (a := 2 * p + 1) (b := 3) (by decide)
      (by push_cast; linarith)
    rcases (by omega : p = -1 ∨ p = 0) with rfl | rfl <;>
      exact Or.inr (Or.inr (Or.inl (by rw [hp]; norm_num)))
  · have ⟨hlo, hhi⟩ := abs_lt_of_sq_lt_sq (a := 1 + 3 * p) (b := 5) (by decide)
      (by push_cast; linarith)
    rcases (by omega : p = -1 ∨ p = 0 ∨ p = 1) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hp]; norm_num))))
    · exact Or.inr (Or.inl (by rw [hp]; norm_num))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hp]; norm_num))))))

private lemma neg_one_eighth_le_of_inRealMoralesRamisTable_four {lam : ℝ}
    (h : InRealMoralesRamisTable 4 lam) : -(1 / 8 : ℝ) ≤ lam := by
  have hshib := shibayama_bound_of_inRealMoralesRamisTable (by decide) (by decide) h
  norm_num at hshib; linarith

private lemma not_inRealMoralesRamisTable_four_val {lam : ℝ}
    (hval : lam = 209 / 79 ∨ lam = 21 / 11 ∨ lam = 161 / 127 ∨ lam = -31 / 319) :
    ¬ InRealMoralesRamisTable 4 lam := by
  intro h
  have hle : lam ≤ 25 / 7 := by rcases hval with rfl | rfl | rfl | rfl <;> norm_num
  have hcand := mem_candidates_of_inRealMoralesRamisTable_four_le h hle
  rcases hval with rfl | rfl | rfl | rfl <;>
    rcases hcand with h0 | h1 | h2 | h3 | h4 | h5 | h6 <;> norm_num at *

/-- **Complete Arithmetic Exclusion for Yoshida's Quartic Potential**: for every complex coupling
parameter $\varepsilon \in \mathbb{C} \setminus \{0, 1, 3\}$, either $(4, \varepsilon)$ does not
belong to the complex Morales–Ramis–Simó table, or $1 + \varepsilon \ne 0$ and
$\bigl(4, \frac{3 - \varepsilon}{1 + \varepsilon}\bigr)$ does not belong to the complex
Morales–Ramis–Simó table. -/
theorem not_inMoralesRamisTable_yoshidaQuartic_of_ne {ε : ℂ}
    (h0 : ε ≠ 0) (h1 : ε ≠ 1) (h3 : ε ≠ 3) :
    ¬ InMoralesRamisTable 4 ε ∨
      (1 + ε ≠ 0 ∧ ¬ InMoralesRamisTable 4 ((3 - ε) / (1 + ε))) := by
  by_cases hε_ax : InMoralesRamisTable 4 ε
  · obtain ⟨q, hq⟩ := exists_rat_of_inMoralesRamisTable (by decide) (by decide) hε_ax
    let x : ℝ := (q : ℝ)
    have hxC : ε = (x : ℂ) := by rw [hq]; simp [x]
    have hxR : InRealMoralesRamisTable 4 x := inMoralesRamisTable_ofReal_iff.mp (hxC ▸ hε_ax)
    have hx_ge : -(1 / 8 : ℝ) ≤ x := neg_one_eighth_le_of_inRealMoralesRamisTable_four hxR
    have h1x_pos : 0 < 1 + x := by linarith
    have h1ε_ne : 1 + ε ≠ 0 := by
      rw [hxC, ← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr h1x_pos.ne'
    refine Or.inr ⟨h1ε_ne, fun hdiag ↦ ?_⟩
    have hdiagC : (3 - ε) / (1 + ε) = (((3 - x) / (1 + x) : ℝ) : ℂ) := by rw [hxC]; push_cast; rfl
    have hyR : InRealMoralesRamisTable 4 ((3 - x) / (1 + x)) :=
      inMoralesRamisTable_ofReal_iff.mp (hdiagC ▸ hdiag)
    have hy_ge := neg_one_eighth_le_of_inRealMoralesRamisTable_four hyR
    have hx_le : x ≤ 25 / 7 := by linarith [(le_div_iff₀ h1x_pos).mp hy_ge]
    rcases mem_candidates_of_inRealMoralesRamisTable_four_le hxR hx_le with
      hx | hx | hx | hx | hx | hx | hx
    · exact h0 (by rw [hxC, hx]; simp)
    · exact not_inRealMoralesRamisTable_four_val (Or.inl (by rw [hx]; norm_num)) hyR
    · exact not_inRealMoralesRamisTable_four_val (Or.inr (Or.inl (by rw [hx]; norm_num))) hyR
    · exact not_inRealMoralesRamisTable_four_val
        (Or.inr (Or.inr (Or.inl (by rw [hx]; norm_num)))) hyR
    · exact h1 (by rw [hxC, hx]; simp)
    · exact h3 (by rw [hxC, hx]; simp)
    · exact not_inRealMoralesRamisTable_four_val
        (Or.inr (Or.inr (Or.inr (by rw [hx]; norm_num)))) hyR
  · exact Or.inl hε_ax

end YoshidaQuarticExclusion

section YoshidaQuarticIntegrableCouplings

open scoped Topology

/-- Decoupled form $U_0(q_0, q_1) = \frac{1}{4}(q_0^4 + q_1^4)$ at $\varepsilon = 0$. -/
theorem yoshidaQuarticPotential_zero_apply (q : Fin 2 → ℂ) :
    yoshidaQuarticPotential 0 q = (4 : ℂ)⁻¹ * (q 0 ^ 4 + q 1 ^ 4) := by
  rw [yoshidaQuarticPotential_apply]; ring

/-- Radially symmetric form $U_1(q_0, q_1) = \frac{1}{4}(q_0^2 + q_1^2)^2$ at $\varepsilon = 1$. -/
theorem yoshidaQuarticPotential_one_apply (q : Fin 2 → ℂ) :
    yoshidaQuarticPotential 1 q = (4 : ℂ)⁻¹ * (q 0 ^ 2 + q 1 ^ 2) ^ 2 := by
  rw [yoshidaQuarticPotential_apply]; ring

/-- Coupled form $U_3(q_0, q_1) = \frac{1}{4}(q_0^4 + q_1^4) + \frac{3}{2} q_0^2 q_1^2$ at
$\varepsilon = 3$. -/
theorem yoshidaQuarticPotential_three_apply (q : Fin 2 → ℂ) :
    yoshidaQuarticPotential 3 q =
      (4 : ℂ)⁻¹ * (q 0 ^ 4 + q 1 ^ 4) + (3 / 2 : ℂ) * (q 0 ^ 2 * q 1 ^ 2) := by
  rw [yoshidaQuarticPotential_apply]

private noncomputable def momProj (i : Fin 2) : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (coordProj i).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))

private noncomputable def posProj (i : Fin 2) : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (coordProj i).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))

@[simp]
private lemma momProj_apply (i : Fin 2) (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : momProj i z = z.1 i := rfl

@[simp]
private lemma posProj_apply (i : Fin 2) (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : posProj i z = z.2 i := rfl

private lemma hasFDerivAt_phase_of_raw {F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {L : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ} {fp0 fp1 fq0 fq1 : ℂ}
    {z : (Fin 2 → ℂ) × (Fin 2 → ℂ)} (hL : HasFDerivAt F L z)
    (hval : ∀ v, L v = fp0 * v.1 0 + fp1 * v.1 1 + fq0 * v.2 0 + fq1 * v.2 1) :
    HasFDerivAt F
      (fp0 • momProj 0 + fp1 • momProj 1 + fq0 • posProj 0 + fq1 • posProj 1) z := by
  have heq : L = fp0 • momProj 0 + fp1 • momProj 1 + fq0 • posProj 0 + fq1 • posProj 1 :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [hval v]; simp only [add_apply, smul_apply, momProj_apply, posProj_apply, smul_eq_mul]
  exact heq ▸ hL

private lemma naturalHamiltonian_yoshidaQuartic_eq_proj (ε : ℂ) :
    naturalHamiltonian (yoshidaQuarticPotential ε) =
      fun w ↦ (2 : ℂ)⁻¹ * (momProj 0 w ^ 2 + momProj 1 w ^ 2) +
        ((4 : ℂ)⁻¹ * (posProj 0 w ^ 4 + posProj 1 w ^ 4) +
          (ε / 2) * (posProj 0 w ^ 2 * posProj 1 w ^ 2)) := by
  ext w; rw [naturalHamiltonian_yoshidaQuarticPotential_apply]; rfl

private lemma analyticAt_naturalHamiltonian_yoshidaQuartic (ε : ℂ)
    (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    AnalyticAt ℂ (naturalHamiltonian (yoshidaQuarticPotential ε)) z := by
  rw [naturalHamiltonian_yoshidaQuartic_eq_proj]
  exact (analyticAt_const.mul ((((momProj 0).analyticAt z).pow 2).add
    (((momProj 1).analyticAt z).pow 2))).add
    ((analyticAt_const.mul ((((posProj 0).analyticAt z).pow 4).add
      (((posProj 1).analyticAt z).pow 4))).add
      (analyticAt_const.mul ((((posProj 0).analyticAt z).pow 2).mul
        (((posProj 1).analyticAt z).pow 2))))

private lemma hasFDerivAt_naturalHamiltonian_yoshidaQuartic (ε : ℂ)
    (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    HasFDerivAt (naturalHamiltonian (yoshidaQuarticPotential ε))
      (z.1 0 • momProj 0 + z.1 1 • momProj 1 +
        (z.2 0 ^ 3 + ε * z.2 0 * z.2 1 ^ 2) • posProj 0 +
        (z.2 1 ^ 3 + ε * z.2 0 ^ 2 * z.2 1) • posProj 1) z := by
  rw [naturalHamiltonian_yoshidaQuartic_eq_proj]
  have ht := HasFDerivAt.const_mul
    (HasFDerivAt.add (HasFDerivAt.pow ((momProj 0).hasFDerivAt (x := z)) 2)
      (HasFDerivAt.pow ((momProj 1).hasFDerivAt (x := z)) 2)) (2 : ℂ)⁻¹
  have hu1 := HasFDerivAt.const_mul
    (HasFDerivAt.add (HasFDerivAt.pow ((posProj 0).hasFDerivAt (x := z)) 4)
      (HasFDerivAt.pow ((posProj 1).hasFDerivAt (x := z)) 4)) (4 : ℂ)⁻¹
  have hu2 := HasFDerivAt.const_mul
    (HasFDerivAt.mul (HasFDerivAt.pow ((posProj 0).hasFDerivAt (x := z)) 2)
      (HasFDerivAt.pow ((posProj 1).hasFDerivAt (x := z)) 2)) (ε / 2)
  exact hasFDerivAt_phase_of_raw (HasFDerivAt.add ht (HasFDerivAt.add hu1 hu2)) fun v ↦ by
    simp only [add_apply, smul_apply, momProj_apply, posProj_apply, smul_eq_mul]; ring

private lemma exists_liouvilleFamily_yoshidaQuartic_of_hasFDerivAt
    {ε : ℂ} {F fp0 fp1 fq0 fq1 : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {Ω : Set (Fin 2 → ℂ)} (hΩ : IsOpen Ω) (hF : AnalyticOnNhd ℂ F Set.univ)
    (hF_fd : ∀ z, HasFDerivAt F
      (fp0 z • momProj 0 + fp1 z • momProj 1 + fq0 z • posProj 0 + fq1 z • posProj 1) z)
    (hpb : ∀ z : (Fin 2 → ℂ) × (Fin 2 → ℂ),
      (fq0 z * z.1 0 - fp0 z * (z.2 0 ^ 3 + ε * z.2 0 * z.2 1 ^ 2)) +
        (fq1 z * z.1 1 - fp1 z * (z.2 1 ^ 3 + ε * z.2 0 ^ 2 * z.2 1)) = 0)
    {z₀ : (Fin 2 → ℂ) × (Fin 2 → ℂ)}
    (hdet0 : z₀.1 0 * fp1 z₀ - z₀.1 1 * fp0 z₀ ≠ 0) :
    ∃ W : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)),
      IsMeromorphicLiouvilleFamily (naturalHamiltonian (yoshidaQuarticPotential ε))
        (complexPhaseDomain Ω)
        (fun i : Fin 2 ↦ if i = 0 then naturalHamiltonian (yoshidaQuarticPotential ε) else F)
        (complexPhaseDomain Ω) W := by
  refine exists_liouvilleFamily_of_momentumJacobian_ne_zero hΩ
    (fun z ↦ imp_intro (analyticAt_naturalHamiltonian_yoshidaQuartic ε z)) hF
    (fun z ↦ ?_) (z₀ := z₀) ?_
  · rw [complexPoissonBracket_apply, Fin.sum_univ_two, (hF_fd z).fderiv,
      (hasFDerivAt_naturalHamiltonian_yoshidaQuartic ε z).fderiv]
    simpa using hpb z
  · rw [(hasFDerivAt_naturalHamiltonian_yoshidaQuartic ε z₀).fderiv, (hF_fd z₀).fderiv]
    simpa using hdet0

/-- Explicit complex-meromorphic Liouville family for $U_0$ on any open $\Omega \subseteq
\mathbb{C}^2$, formed by $H_{U_0}$ and $F_1(p, q) = \frac{1}{2} p_1^2 + \frac{1}{4} q_1^4$. -/
theorem exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_zero {Ω : Set (Fin 2 → ℂ)}
    (hΩ : IsOpen Ω) :
    ∃ W : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)),
      IsMeromorphicLiouvilleFamily (naturalHamiltonian (yoshidaQuarticPotential 0))
        (complexPhaseDomain Ω)
        (fun i : Fin 2 ↦ if i = 0 then naturalHamiltonian (yoshidaQuarticPotential 0)
          else fun z ↦ (2 : ℂ)⁻¹ * z.1 1 ^ 2 + (4 : ℂ)⁻¹ * z.2 1 ^ 4)
        (complexPhaseDomain Ω) W := by
  have hF_an : AnalyticOnNhd ℂ (fun z : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
      (2 : ℂ)⁻¹ * z.1 1 ^ 2 + (4 : ℂ)⁻¹ * z.2 1 ^ 4) Set.univ := fun z ↦ imp_intro <|
    (analyticAt_const.mul (((momProj 1).analyticAt z).pow 2)).add
      (analyticAt_const.mul (((posProj 1).analyticAt z).pow 4))
  have hF_fd : ∀ z : (Fin 2 → ℂ) × (Fin 2 → ℂ), HasFDerivAt
      (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ (2 : ℂ)⁻¹ * w.1 1 ^ 2 + (4 : ℂ)⁻¹ * w.2 1 ^ 4)
      ((0 : ℂ) • momProj 0 + z.1 1 • momProj 1 +
        (0 : ℂ) • posProj 0 + (z.2 1 ^ 3) • posProj 1) z := fun z ↦
    hasFDerivAt_phase_of_raw
      (HasFDerivAt.add
        (HasFDerivAt.const_mul (HasFDerivAt.pow ((momProj 1).hasFDerivAt (x := z)) 2) (2 : ℂ)⁻¹)
        (HasFDerivAt.const_mul (HasFDerivAt.pow ((posProj 1).hasFDerivAt (x := z)) 4) (4 : ℂ)⁻¹))
      fun v ↦ by simp only [add_apply, smul_apply, momProj_apply, posProj_apply, smul_eq_mul]; ring
  exact exists_liouvilleFamily_yoshidaQuartic_of_hasFDerivAt hΩ hF_an hF_fd
    (fun z ↦ by ring) (z₀ := (Function.const (Fin 2) 1, 0)) (by norm_num)

/-- **Unconditional Meromorphic Liouville Integrability at $\varepsilon = 0$**: for every open
$\Omega \subseteq \mathbb{C}^2$, `yoshidaQuarticPotential 0` is complex-meromorphically Liouville
integrable on $\Omega$. -/
theorem isMeromorphicallyIntegrable_yoshidaQuartic_zero {Ω : Set (Fin 2 → ℂ)} (hΩ : IsOpen Ω) :
    IsMeromorphicallyIntegrable (yoshidaQuarticPotential 0) Ω :=
  Exists.elim (exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_zero hΩ) fun W hW ↦
    IsMeromorphicallyIntegrable.of_liouvilleFamily (W := W) hW

/-- Explicit complex-meromorphic Liouville family for $U_1$ on any open $\Omega \subseteq
\mathbb{C}^2$, formed by $H_{U_1}$ and the angular momentum $F_1(p, q) = q_0 p_1 - q_1 p_0$. -/
theorem exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_one {Ω : Set (Fin 2 → ℂ)}
    (hΩ : IsOpen Ω) :
    ∃ W : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)),
      IsMeromorphicLiouvilleFamily (naturalHamiltonian (yoshidaQuarticPotential 1))
        (complexPhaseDomain Ω)
        (fun i : Fin 2 ↦ if i = 0 then naturalHamiltonian (yoshidaQuarticPotential 1)
          else fun z ↦ z.2 0 * z.1 1 - z.2 1 * z.1 0)
        (complexPhaseDomain Ω) W := by
  have hF_an : AnalyticOnNhd ℂ (fun z : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
      z.2 0 * z.1 1 - z.2 1 * z.1 0) Set.univ := fun z ↦ imp_intro <|
    (((posProj 0).analyticAt z).mul ((momProj 1).analyticAt z)).sub
      (((posProj 1).analyticAt z).mul ((momProj 0).analyticAt z))
  have hF_fd : ∀ z : (Fin 2 → ℂ) × (Fin 2 → ℂ), HasFDerivAt
      (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ w.2 0 * w.1 1 - w.2 1 * w.1 0)
      ((-z.2 1) • momProj 0 + z.2 0 • momProj 1 +
        z.1 1 • posProj 0 + (-z.1 0) • posProj 1) z := fun z ↦
    hasFDerivAt_phase_of_raw
      (HasFDerivAt.sub
        (HasFDerivAt.mul ((posProj 0).hasFDerivAt (x := z)) ((momProj 1).hasFDerivAt (x := z)))
        (HasFDerivAt.mul ((posProj 1).hasFDerivAt (x := z)) ((momProj 0).hasFDerivAt (x := z))))
      fun v ↦ by
        simp only [sub_apply, add_apply, smul_apply, momProj_apply, posProj_apply, smul_eq_mul]
        ring
  exact exists_liouvilleFamily_yoshidaQuartic_of_hasFDerivAt hΩ hF_an hF_fd
    (fun z ↦ by ring) (z₀ := (Pi.single 0 1, Pi.single 0 1)) (by simp)

/-- **Unconditional Meromorphic Liouville Integrability at $\varepsilon = 1$**: for every open
$\Omega \subseteq \mathbb{C}^2$, `yoshidaQuarticPotential 1` is complex-meromorphically Liouville
integrable on $\Omega$. -/
theorem isMeromorphicallyIntegrable_yoshidaQuartic_one {Ω : Set (Fin 2 → ℂ)} (hΩ : IsOpen Ω) :
    IsMeromorphicallyIntegrable (yoshidaQuarticPotential 1) Ω :=
  Exists.elim (exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_one hΩ) fun W hW ↦
    IsMeromorphicallyIntegrable.of_liouvilleFamily (W := W) hW

/-- Explicit complex-meromorphic Liouville family for $U_3$ on any open $\Omega \subseteq
\mathbb{C}^2$, formed by $H_{U_3}$ and $F_1(p, q) = p_0 p_1 + q_0 q_1 (q_0^2 + q_1^2)$. -/
theorem exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_three {Ω : Set (Fin 2 → ℂ)}
    (hΩ : IsOpen Ω) :
    ∃ W : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)),
      IsMeromorphicLiouvilleFamily (naturalHamiltonian (yoshidaQuarticPotential 3))
        (complexPhaseDomain Ω)
        (fun i : Fin 2 ↦ if i = 0 then naturalHamiltonian (yoshidaQuarticPotential 3)
          else fun z ↦ z.1 0 * z.1 1 + z.2 0 * z.2 1 * (z.2 0 ^ 2 + z.2 1 ^ 2))
        (complexPhaseDomain Ω) W := by
  have hF_an : AnalyticOnNhd ℂ (fun z : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
      z.1 0 * z.1 1 + z.2 0 * z.2 1 * (z.2 0 ^ 2 + z.2 1 ^ 2)) Set.univ := fun z ↦ imp_intro <|
    (((momProj 0).analyticAt z).mul ((momProj 1).analyticAt z)).add
      ((((posProj 0).analyticAt z).mul ((posProj 1).analyticAt z)).mul
        ((((posProj 0).analyticAt z).pow 2).add (((posProj 1).analyticAt z).pow 2)))
  have hF_fd : ∀ z : (Fin 2 → ℂ) × (Fin 2 → ℂ), HasFDerivAt
      (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ w.1 0 * w.1 1 + w.2 0 * w.2 1 * (w.2 0 ^ 2 + w.2 1 ^ 2))
      (z.1 1 • momProj 0 + z.1 0 • momProj 1 +
        (3 * z.2 0 ^ 2 * z.2 1 + z.2 1 ^ 3) • posProj 0 +
        (z.2 0 ^ 3 + 3 * z.2 0 * z.2 1 ^ 2) • posProj 1) z := fun z ↦
    hasFDerivAt_phase_of_raw
      (HasFDerivAt.add
        (HasFDerivAt.mul ((momProj 0).hasFDerivAt (x := z)) ((momProj 1).hasFDerivAt (x := z)))
        (HasFDerivAt.mul
          (HasFDerivAt.mul ((posProj 0).hasFDerivAt (x := z)) ((posProj 1).hasFDerivAt (x := z)))
          (HasFDerivAt.add (HasFDerivAt.pow ((posProj 0).hasFDerivAt (x := z)) 2)
            (HasFDerivAt.pow ((posProj 1).hasFDerivAt (x := z)) 2))))
      fun v ↦ by simp only [add_apply, smul_apply, momProj_apply, posProj_apply, smul_eq_mul]; ring
  exact exists_liouvilleFamily_yoshidaQuartic_of_hasFDerivAt hΩ hF_an hF_fd
    (fun z ↦ by ring) (z₀ := (Pi.single 0 1, 0)) (by simp)

/-- **Unconditional Meromorphic Liouville Integrability at $\varepsilon = 3$**: for every open
$\Omega \subseteq \mathbb{C}^2$, `yoshidaQuarticPotential 3` is complex-meromorphically Liouville
integrable on $\Omega$. -/
theorem isMeromorphicallyIntegrable_yoshidaQuartic_three {Ω : Set (Fin 2 → ℂ)} (hΩ : IsOpen Ω) :
    IsMeromorphicallyIntegrable (yoshidaQuarticPotential 3) Ω :=
  Exists.elim (exists_isMeromorphicLiouvilleFamily_yoshidaQuartic_three hΩ) fun W hW ↦
    IsMeromorphicallyIntegrable.of_liouvilleFamily (W := W) hW

/-- For every open configuration domain $\Omega \subseteq \mathbb{C}^2$ and every exceptional
coupling $\varepsilon \in \{0, 1, 3\}$, Yoshida's homogeneous quartic potential $U_\varepsilon$ is
complex-meromorphically Liouville integrable on $\Omega$. -/
theorem isMeromorphicallyIntegrable_yoshidaQuartic_of_eq {ε : ℂ} {Ω : Set (Fin 2 → ℂ)}
    (hΩ : IsOpen Ω) (hε : ε = 0 ∨ ε = 1 ∨ ε = 3) :
    IsMeromorphicallyIntegrable (yoshidaQuarticPotential ε) Ω := by
  rcases hε with rfl | rfl | rfl
  · exact isMeromorphicallyIntegrable_yoshidaQuartic_zero hΩ
  · exact isMeromorphicallyIntegrable_yoshidaQuartic_one hΩ
  · exact isMeromorphicallyIntegrable_yoshidaQuartic_three hΩ

end YoshidaQuarticIntegrableCouplings

end Dynamics
