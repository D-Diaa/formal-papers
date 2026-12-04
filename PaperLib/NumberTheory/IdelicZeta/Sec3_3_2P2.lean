module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RhoFactor
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P2.ComplexLocalZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P2.NonarchimedeanLocalZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P2.RealLocalZeta
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.NumberTheory.LocalField.Discriminant.Basic

/-!
# Poles and Residues of Local Zeta Functions (Archimedean and Non-Archimedean)

This canonical module assembles the complete local pole, functional-equation, and residue theory
of Tate's local zeta functions across real archimedean, complex archimedean, and non-archimedean
places of a number field $F$:

* **Archimedean $\rho$-factors** (`Sec3_3_2P1.RhoFactor`): global meromorphy, exact simple-pole
  loci, reflection identities, and explicit residue formulas for $\rho_\mathbb{R}$ at $c_{0,m}$
  ($s = -m$, $m \in 2\mathbb{N}$) and $c_{1,m}$ ($s = -(m+1)$, $m \in 2\mathbb{N}$), and for
  $\rho_\mathbb{C}$ at $c_{r,m}$ ($s = -(\lvert r \rvert / 2 + m)$, $r \in \mathbb{Z}$,
  $m \in \mathbb{N}$).
* **Real archimedean local zeta functions** (`RealLocalZeta`): holomorphy on $\mathrm{Re}(s) > 0$,
  local functional equations, moment–derivative identities, residue factorization
  $\mathrm{Res}_{s}\,Z_\mathbb{R}(f, s) = \mathrm{Res}_s\,\rho_\mathbb{R}(s)\,
  Z_\mathbb{R}(\hat{f}, 1 - s)$, explicit residue formulas $(2/k!)\,f^{(k)}(0)$ as continuous
  linear functionals on $\mathcal{S}(\mathbb{R}, \mathbb{C})$, plus the unified parity-indexed
  summary theorem `realLocalZeta_poles_and_residues`.
* **Complex archimedean local zeta functions** (`ComplexLocalZeta`): self-dual Haar measure
  $2\,\mathrm{vol}$, Tate Fourier transforms, Wirtinger–Fourier intertwining, holomorphy on
  $\mathrm{Re}(s) > 0$, local functional equations, residue factorization, explicit Wirtinger
  derivative residues $2\pi ((|r|+m)!\,m!)^{-1}(\partial_z^a \partial_{\bar z}^b f)(0)$ as
  continuous linear functionals on $\mathcal{S}(\mathbb{C}, \mathbb{C})$, plus the unified summary
  theorem `complexLocalZeta_poles_and_residues`.
* **Non-archimedean local zeta functions** (`NonarchimedeanRhoZeta`, `NonarchimedeanLocalZeta`):
  exact measure comparison $\nu_K = \lvert\cdot\rvert_K\,\mu_K^{\times,\mathrm{Tate}}$,
  $2\pi i / \log q$-periodicity and exact simple-pole locus of $\rho_K$, entirety for ramified
  characters and punctured Schwartz functions, global meromorphic continuation of $Z_K(f, 1, s)$,
  local functional equation, residue factorization, and explicit residue
  $q^{c/2}(1 - q^{-1})(\log q)^{-1} f(0)$ at $s = 0$ — instantiated for arbitrary nonarchimedean
  local fields $K$, local extensions $L/\mathbb{Q}_p$ with conductor $c = -d(L/\mathbb{Q}_p)$
  recovering the discriminant-norm factor $N(\mathfrak{d}_{L/\mathbb{Q}_p})^{-1/2}$, number-field
  completions $F_v$, and $\mathbb{Q}_p$.
* **Concrete non-vacuity witnesses** at real, complex, and $p$-adic places confirming nonzero
  simple-pole residues on explicit Gaussian and indicator test functions.

All declarations in this module are verified under standard Lean axioms.

## Main declarations

* `IdelicZeta.realLocalZeta_poles_and_residues`: unified summary of real archimedean
  $\rho$-factor pole loci and residues, real local functional equations on
  $0 < \mathrm{Re}(s) < 1$, residue factorizations, and continuous linear residue operators on
  $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
* `IdelicZeta.complexLocalZeta_poles_and_residues`: unified summary of complex archimedean
  $\rho$-factor pole locus and residue, complex local functional equation on
  $0 < \mathrm{Re}(s) < 1$, residue factorization, and continuous linear residue operator on
  $\mathcal{S}(\mathbb{C}, \mathbb{C})$.
* `IdelicZeta.nonarchLocalZeta_poles_and_residues`: unified summary of non-archimedean
  $\rho$-factor pole locus and residue, ramified entirety, unramified local functional equation,
  residue factorization, simple-pole criterion, and explicit residue at $s = 0$.
* `IdelicZeta.nonarchLocalZeta_residue_discriminant_form`: discriminant-norm specialization
  for a finite separable extension $L/K$ of nonarchimedean local fields at conductor
  $c = -d(L/K)$, showing $q_L^{c/2} = q_K^{-\delta(L/K)/2} = N(\mathfrak{d}_{L/K})^{-1/2}$.
* `IdelicZeta.realLocalZeta_gaussian_residue_witness`,
  `IdelicZeta.complexLocalZeta_gaussian_residue_witness`,
  `IdelicZeta.padic_localZeta_residue_witnesses`: concrete non-vacuity witnesses at
  $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{Q}_p$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set TauCeti TauCeti.IdelicZeta Topology ValuativeRel
open scoped ENNReal FourierTransform Pointwise Real SchwartzMap

namespace IdelicZeta

open PaperLib.IdelicZeta

/-! ### Unified Real Archimedean Summary Theorem -/

/-- **Real archimedean local zeta poles and residues**: combines the exact pole loci and residues
of `rhoRealEven` / `rhoRealOdd`, the real local functional equations on $0 < \mathrm{Re}(s) < 1$,
and the continuous linear residue formulas on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ at all
nonpositive even and negative odd integers. -/
theorem realLocalZeta_poles_and_residues (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : Even m) :
    ((∀ s : ℂ, meromorphicOrderAt rhoRealEven s < 0 ↔ ∃ k : ℕ, s = -(2 * (k : ℂ))) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 →
        realLocalZetaEven f s = rhoRealEven s * realLocalZetaEven (𝓕 f) (1 - s)) ∧
      meromorphicOrderAt rhoRealEven (-(m : ℂ)) = -1 ∧
      TauCeti.Contour.residue rhoRealEven (-(m : ℂ)) =
        (2 : ℂ) ^ (m + 1) * (Real.pi : ℂ) ^ m * (-1 : ℂ) ^ (m / 2) / (m.factorial : ℂ) ∧
      TauCeti.Contour.residue (realLocalZetaEvenMeromorphic f) (-(m : ℂ)) =
        TauCeti.Contour.residue rhoRealEven (-(m : ℂ)) * realLocalZetaEven (𝓕 f) (1 + m) ∧
      realLocalZetaEvenResCLM m f =
        TauCeti.Contour.residue (realLocalZetaEvenMeromorphic f) (-(m : ℂ)) ∧
      realLocalZetaEvenResCLM m f = (2 : ℂ) / (m.factorial : ℂ) * iteratedDeriv m f 0) ∧
    ((∀ s : ℂ, meromorphicOrderAt rhoRealOdd s < 0 ↔ ∃ k : ℕ, s = -((2 * k + 1 : ℕ) : ℂ)) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 →
        realLocalZetaOdd f s = rhoRealOdd s * realLocalZetaOdd (𝓕⁻ f) (1 - s)) ∧
      meromorphicOrderAt rhoRealOdd (-((m + 1 : ℕ) : ℂ)) = -1 ∧
      TauCeti.Contour.residue rhoRealOdd (-((m + 1 : ℕ) : ℂ)) =
        -Complex.I * ((2 : ℂ) ^ (m + 2) * (Real.pi : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m / 2) /
          ((m + 1).factorial : ℂ)) ∧
      TauCeti.Contour.residue (realLocalZetaOddMeromorphic f) (-((m + 1 : ℕ) : ℂ)) =
        TauCeti.Contour.residue rhoRealOddFourier (-((m + 1 : ℕ) : ℂ)) *
          realLocalZetaOdd (𝓕 f) (2 + m) ∧
      realLocalZetaOddResCLM m f =
        TauCeti.Contour.residue (realLocalZetaOddMeromorphic f) (-((m + 1 : ℕ) : ℂ)) ∧
      realLocalZetaOddResCLM m f =
        (2 : ℂ) / ((m + 1).factorial : ℂ) * iteratedDeriv (m + 1) f 0) := by
  obtain ⟨k, rfl⟩ := hm
  have hm' : Even (k + k) := ⟨k, rfl⟩
  have h2k : ((k + k : ℕ) : ℂ) = 2 * (k : ℂ) := by push_cast; ring
  have h2k1 : ((k + k + 1 : ℕ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
  refine ⟨⟨fun s ↦ (meromorphicOrderAt_rhoRealEven_lt_zero_iff s).trans
        (exists_congr fun k ↦ by push_cast; rfl),
      fun _ hs0 hs1 ↦ realLocalZetaEven_eq_rhoRealEven_mul_fourier f hs0 hs1,
      ?_, residue_rhoRealEven_neg_even hm',
      residue_realLocalZetaEvenMeromorphic_eq_mul f hm',
      realLocalZetaEvenResCLM_apply hm' f,
      realLocalZetaEvenResCLM_eq_deriv hm' f⟩,
    ⟨meromorphicOrderAt_rhoRealOdd_lt_zero_iff,
      fun _ hs0 hs1 ↦ realLocalZetaOdd_eq_rhoRealOdd_mul_fourierInv f hs0 hs1,
      ?_, residue_rhoRealOdd_neg_even_add_one hm',
      residue_realLocalZetaOddMeromorphic_eq_mul f hm',
      realLocalZetaOddResCLM_apply hm' f,
      realLocalZetaOddResCLM_eq_deriv hm' f⟩⟩
  · rw [h2k]; exact meromorphicOrderAt_rhoRealEven_neg_two_mul k
  · rw [h2k1]; exact meromorphicOrderAt_rhoRealOdd_neg_two_mul_add_one k

/-! ### Unified Complex Archimedean Summary Theorem -/

/-- **Complex archimedean local zeta poles and residues**: combines the exact pole locus and
residue of `rhoComplex r`, the complex local functional equation on $0 < \mathrm{Re}(s) < 1$, the
residue factorization at $s = -(\lvert r \rvert / 2 + m)$, and the continuous linear
Wirtinger-derivative residue operator `complexLocalZetaResidueCLM r m` on
$\mathcal{S}(\mathbb{C}, \mathbb{C})$. -/
theorem complexLocalZeta_poles_and_residues (f : 𝓢(ℂ, ℂ)) (r : ℤ) (m : ℕ) :
    (∀ s : ℂ, meromorphicOrderAt (rhoComplex r) s < 0 ↔
        ∃ n : ℕ, s = -((r.natAbs : ℂ) / 2 + n)) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 →
        complexLocalZeta f r s =
          rhoComplex r s * complexLocalZeta (complexTateFourierPlus f) (-r) (1 - s)) ∧
      meromorphicOrderAt (rhoComplex r) (-((r.natAbs : ℂ) / 2 + m)) = -1 ∧
      TauCeti.Contour.residue (rhoComplex r) (-((r.natAbs : ℂ) / 2 + m)) =
        (-Complex.I) ^ r.natAbs * (2 * Real.pi : ℂ) ^ (1 + r.natAbs + 2 * m) * (-1 : ℂ) ^ m /
          (Complex.Gamma (1 + (r.natAbs : ℂ) + m) * (m.factorial : ℂ)) ∧
      TauCeti.Contour.residue (complexLocalZetaMeromorphic f r) (-((r.natAbs : ℂ) / 2 + m)) =
        TauCeti.Contour.residue (rhoComplexFourier r) (-((r.natAbs : ℂ) / 2 + m)) *
          complexLocalZeta (complexTateFourier f) (-r) (1 + (r.natAbs : ℂ) / 2 + m) ∧
      complexLocalZetaResidueCLM r m f =
        TauCeti.Contour.residue (complexLocalZetaMeromorphic f r) (-((r.natAbs : ℂ) / 2 + m)) :=
  ⟨fun s ↦ (meromorphicOrderAt_rhoComplex_lt_zero_iff r s).trans
      (exists_congr fun n ↦ by
        rw [show -(r.natAbs : ℂ) / 2 - (n : ℂ) = -((r.natAbs : ℂ) / 2 + n) by ring]),
    fun _ hs0 hs1 ↦ complexLocalZeta_eq_rhoComplex_mul_fourierPlus f r hs0 hs1,
    meromorphicOrderAt_rhoComplex_pole r m,
    residue_rhoComplex r m,
    residue_complexLocalZetaMeromorphic_eq_mul f r m,
    complexLocalZetaResidueCLM_apply r m f⟩

/-! ### Unified Non-Archimedean Summary Theorem and Discriminant-Norm Form -/

/-- **Non-archimedean local zeta poles and residues**: for any nonarchimedean local field $K$,
smooth nontrivial additive character $\psi$ of exact conductor $c \in \mathbb{Z}$, and
$f \in C_c^\infty(K)$, combines the $2\pi i/\log q$-periodic simple-pole locus and residue of
`rhoNonarchUnramified K c`, entirety of ramified $\rho$-factors and ramified local zeta functions,
the unramified functional equation on $0 < \mathrm{Re}(s) < 1$, the residue factorization, the
explicit residue $q^{c/2}(1 - q^{-1})(\log q)^{-1} f(0)$ at $s = 0$, and the simple-pole criterion
$f(0) \neq 0$. -/
theorem nonarchLocalZeta_poles_and_residues
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    {ψ : AddChar K ℂ} {c : ℤ} (hψ : Continuous ψ)
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1)
    {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    (∀ s : ℂ, meromorphicOrderAt (rhoNonarchUnramified K c) s < 0 ↔
        ∃ k : ℤ, s = -(2 * Real.pi * k : ℝ) * Complex.I / Complex.log (Nat.card 𝓀[K])) ∧
      TauCeti.Contour.residue (rhoNonarchUnramified K c) 0 =
        (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ) *
          ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) / Complex.log (Nat.card 𝓀[K])) ∧
      (∀ (fχ : ℕ) (ρ₀ : ℂ), Differentiable ℂ (rhoNonarchRamified K c fχ ρ₀)) ∧
      (∀ (χ : Kˣ →* ℂˣ), (∃ v ∈ unitFiltration K 0, χ v ≠ 1) →
        Differentiable ℂ (nonarchLocalZetaRamified K c f χ)) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 →
        nonarchLocalZeta K c f 1 s =
          rhoNonarchUnramified K c s *
            nonarchLocalZeta K c (nonarchFourier K ψ c f) 1 (1 - s)) ∧
      TauCeti.Contour.residue (nonarchLocalZetaMeromorphic K c f) 0 =
        TauCeti.Contour.residue (rhoNonarchUnramified K c) 0 *
          nonarchLocalZeta K c (nonarchFourier K ψ c f) 1 1 ∧
      TauCeti.Contour.residue (nonarchLocalZetaMeromorphic K c f) 0 =
        (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ) *
          ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) / Complex.log (Nat.card 𝓀[K])) * f 0 ∧
      (meromorphicOrderAt (nonarchLocalZetaMeromorphic K c f) 0 = -1 ↔ f 0 ≠ 0) :=
  ⟨meromorphicOrderAt_rhoNonarchUnramified_lt_zero_iff K c,
    residue_rhoNonarchUnramified_zero K c,
    fun fχ ρ₀ ↦ differentiable_rhoNonarchRamified K c fχ ρ₀,
    fun _ hram ↦ differentiable_nonarchLocalZetaRamified c hf hram,
    fun _ hs0 hs1 ↦ nonarchLocalZeta_funcEq_unramified hψ hc_triv hc_nontriv hf hs0 hs1,
    residue_nonarchLocalZetaMeromorphic_eq_mul hψ hc_triv hc_nontriv hf,
    residue_nonarchLocalZetaMeromorphic_zero c hf,
    meromorphicOrderAt_nonarchLocalZetaMeromorphic_zero_eq_neg_one_iff c hf⟩

/-- **Discriminant-norm form of the non-archimedean residue**: for a finite separable extension
$L / K$ of nonarchimedean local fields (for instance $F_v / \mathbb{Q}_p$), taking the canonical
trace-character conductor $c = -d(L/K)$ (the negative of the different exponent
`TauCeti.differentExponent K L`), the factor $q_L^{c/2}$ equals
$q_K^{-\delta(L/K)/2} = N(\mathfrak{d}_{L/K})^{-1/2}$, where $\delta(L/K) = f(L/K)\,d(L/K)$ is the
discriminant exponent `TauCeti.discriminantExponent K L`. Hence the residue of
`nonarchLocalZetaMeromorphic L (-(differentExponent K L : ℤ)) f` at $s = 0$ takes the exact form
$q_K^{-\delta(L/K)/2}\,\frac{1 - q_L^{-1}}{\log q_L}\,f(0)$. -/
theorem nonarchLocalZeta_residue_discriminant_form
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Algebra.IsSeparable K L]
    [MeasurableSpace Lˣ] [BorelSpace Lˣ]
    {f : L → ℂ} (hf : f ∈ localSchwartz L) :
    TauCeti.Contour.residue
        (nonarchLocalZetaMeromorphic L (-(TauCeti.differentExponent K L : ℤ)) f) 0 =
      (((Nat.card 𝓀[K] : ℝ) ^ (-((TauCeti.discriminantExponent K L : ℝ) / 2)) : ℝ) : ℂ) *
        ((1 - (Nat.card 𝓀[L] : ℂ)⁻¹) / Complex.log (Nat.card 𝓀[L])) * f 0 := by
  rw [residue_nonarchLocalZetaMeromorphic_zero _ hf]
  congr 2
  have hcard : (Nat.card 𝓀[L] : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (TauCeti.inertiaDegree K L) := by
    exact_mod_cast TauCeti.natCard_residueField K L
  have hqK : (0 : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) := Nat.cast_nonneg _
  rw [hcard, ← Real.rpow_natCast, ← Real.rpow_mul hqK,
    TauCeti.discriminantExponent_eq_inertiaDegree_mul_differentExponent K L]
  congr 2
  push_cast
  ring

/-! ### Concrete Non-Vacuity Witnesses Across Real, Complex, and $p$-Adic Places -/

/-- **Real archimedean non-vacuity witness**: for the standard Gaussian $g_0(x) = e^{-\pi x^2}$
in $\mathcal{S}(\mathbb{R}, \mathbb{C})$, the even local zeta function has a simple pole at $s = 0$
with nonzero residue $2 \cdot g_0(0) = 2$. -/
theorem realLocalZeta_gaussian_residue_witness :
    let g₀ : 𝓢(ℝ, ℂ) :=
      SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
    TauCeti.Contour.residue (realLocalZetaEvenMeromorphic g₀) 0 = 2 ∧
      TauCeti.Contour.residue (realLocalZetaEvenMeromorphic g₀) 0 ≠ 0 := by
  intro g₀
  have h0 : g₀ 0 = 1 := by
    simp [g₀, SchwartzMap.gaussian_apply]
  have hres := residue_realLocalZetaEvenMeromorphic g₀ (m := 0) Even.zero
  simp only [Nat.cast_zero, neg_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    iteratedDeriv_zero, h0, mul_one] at hres
  exact ⟨hres, hres ▸ two_ne_zero⟩

/-- **Complex archimedean non-vacuity witness**: for the standard complex Gaussian
$g(z) = e^{-2\pi \lvert z \rvert^2}$ in $\mathcal{S}(\mathbb{C}, \mathbb{C})$, the complex local
zeta function at angular weight $r = 0$ has a simple pole at $s = 0$ with nonzero residue
$2\pi \cdot g(0) = 2\pi$. -/
theorem complexLocalZeta_gaussian_residue_witness :
    let g : 𝓢(ℂ, ℂ) :=
      SchwartzMap.gaussian (V := ℂ) (b := (2 * Real.pi : ℂ)) (by simp [Real.pi_pos])
    TauCeti.Contour.residue (complexLocalZetaMeromorphic g 0) 0 = (2 * Real.pi : ℂ) ∧
      TauCeti.Contour.residue (complexLocalZetaMeromorphic g 0) 0 ≠ 0 := by
  intro g
  have h0 : g 0 = 1 := by
    simp [g, SchwartzMap.gaussian_apply]
  have hres := residue_complexLocalZetaMeromorphic_nonneg g 0 0
  simp only [Nat.cast_zero, zero_div, add_zero, neg_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one, pow_zero, one_apply_eq_self, h0] at hres
  exact ⟨hres, hres ▸ mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)⟩

/-- **$p$-adic non-vacuity witnesses**: for every prime $p$, $\mathbf{1}_{\mathbb{Z}_p}$ gives a
simple pole at $s = 0$ with nonzero residue $(1 - p^{-1}) / \log p$ (at unramified conductor
$c = 0$), while $\mathbf{1}_{1 + p\mathbb{Z}_p}$ has zero residue despite nonzero integral
$p^{-1}$. -/
theorem padic_localZeta_residue_witnesses (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ] :
    (let f₀ : ℚ_[p] → ℂ := (valuationBall ℚ_[p] 0).indicator fun _ ↦ (1 : ℂ)
     f₀ ∈ localSchwartz ℚ_[p] ∧
       meromorphicOrderAt (nonarchLocalZetaMeromorphic ℚ_[p] 0 f₀) 0 = -1 ∧
       TauCeti.Contour.residue (nonarchLocalZetaMeromorphic ℚ_[p] 0 f₀) 0 =
         (1 - (p : ℂ)⁻¹) / Complex.log p ∧
       TauCeti.Contour.residue (nonarchLocalZetaMeromorphic ℚ_[p] 0 f₀) 0 ≠ 0) ∧
    (let f₁ : ℚ_[p] → ℂ := ((1 : ℚ_[p]) +ᵥ valuationBall ℚ_[p] 1).indicator fun _ ↦ (1 : ℂ)
     f₁ ∈ localSchwartz ℚ_[p] ∧ f₁ 0 = 0 ∧
       TauCeti.Contour.residue (nonarchLocalZetaMeromorphic ℚ_[p] 0 f₁) 0 = 0 ∧
       ∫ x : ℚ_[p], f₁ x ∂(localAddHaar ℚ_[p]) = (p : ℂ)⁻¹ ∧
       ∫ x : ℚ_[p], f₁ x ∂(localAddHaar ℚ_[p]) ≠ 0) := by
  refine ⟨?_, padic_shifted_ball_witness p 0⟩
  have h := padic_integer_ball_residue p 0
  simpa using h

end IdelicZeta

end
