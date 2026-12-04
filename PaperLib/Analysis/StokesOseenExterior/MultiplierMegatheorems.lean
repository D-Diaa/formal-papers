module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier
public import PaperLib.Analysis.StokesOseenExterior.LatticeAmplification
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
public import PaperLib.Analysis.StokesOseenExterior.TorusMultiplier
public import PaperLib.Analysis.StokesOseenExterior.TorusSpace
public import PaperLib.Meta.Megatheorem
import PaperLib.Analysis.StokesOseenExterior.TorusTransference
import PaperLib.Analysis.StokesOseenExterior.TemperedOseenCore
import PaperLib.Analysis.StokesOseenExterior.TemperedOseenLiouville
import PaperLib.Analysis.StokesOseenExterior.LizorkinMultiplier
import PaperLib.Analysis.StokesOseenExterior.BruhatOseenLimit
import PaperLib.Analysis.StokesOseenExterior.KyedOseenProof

/-!
# Harmonic-Analytic and Torus-Space Oseen Multiplier Megatheorems

This module registers the five canonical proved harmonic-analytic and torus-space PDE megatheorems
underlying whole-space and time-periodic exterior Oseen maximal regularity, together with their
standard `@[megatheorem_corollary]` consequences:

1. **Lizorkin--Marcinkiewicz anisotropic $(L^q, L^s)$ Fourier multiplier theorem**
   (`TauCeti.PDE.lizorkin_fourier_multiplier`) and its diagonal Marcinkiewicz ($q = s$),
   anisotropic Oseen gradient ($s_1(n, q) = \frac{(n + 1) q}{n + 1 - q}$), and anisotropic Oseen
   velocity ($s_2(n, q) = \frac{(n + 1) q}{n + 1 - 2q}$) corollaries.
2. **De Leeuw--Edwards--Gaudry transference on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$**
   (`TauCeti.PDE.deLeeuw_torus_space_transference`) and the composite four-dimensional
   Marcinkiewicz--De Leeuw transference corollaries.
3. **Schwartz--Bruhat Fourier multiplier representation for modified time-periodic Oseen systems**
   (`TauCeti.PDE.bruhat_torus_oseen_multiplier_representation`) away from the resonance lattice
   $\frac{2\pi}{\mathcal{T}}\mathbb{Z}$.
4. **Kyed's classical ($s = 0$) time-periodic Oseen maximal regularity on
   $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$**
   (`TauCeti.PDE.kyed_classical_time_periodic_oseen_r3`) and its uniform parameter-independent
   $L^q$ estimate under $\lambda^2 \le \theta \frac{2\pi}{\mathcal{T}}$.
5. **Schwartz--Bruhat tempered-distribution Oseen density and Liouville uniqueness**
   (`TauCeti.PDE.bruhat_tempered_oseen_liouville`) and its separate Euclidean Schwartz graph-norm
   density and torus-space homogeneous Oseen Liouville uniqueness corollaries.

## Main declarations

* `TauCeti.PDE.lizorkin_fourier_multiplier`: canonical Lizorkin--Marcinkiewicz $(L^q, L^s)$
  anisotropic Fourier multiplier megatheorem on $\mathbb{R}^d$.
* `TauCeti.PDE.deLeeuw_torus_space_transference`: canonical De Leeuw--Edwards--Gaudry transference
  megatheorem from $\mathbb{R}^4$ to $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$.
* `TauCeti.PDE.bruhat_torus_oseen_multiplier_representation`: canonical Schwartz--Bruhat Fourier
  multiplier representation megatheorem for non-resonant modified time-periodic Oseen systems.
* `TauCeti.PDE.kyed_classical_time_periodic_oseen_r3`: canonical Kyed classical ($s = 0$)
  time-periodic Oseen maximal regularity megatheorem on $\mathbb{T}_{\mathcal{T}} \times
  \mathbb{R}^3$.
* `TauCeti.PDE.bruhat_tempered_oseen_liouville`: canonical Schwartz--Bruhat tempered-distribution
  Oseen density and homogeneous Liouville uniqueness megatheorem.
* `TauCeti.PDE.marcinkiewicz_fourier_multiplier`, `TauCeti.PDE.oseenGrad_fourier_multiplier`,
  `TauCeti.PDE.oseenGrad_fourier_multiplier_three`, `TauCeti.PDE.oseenFct_fourier_multiplier`,
  `TauCeti.PDE.oseenFct_fourier_multiplier_three`,
  `TauCeti.PDE.torusSpace_marcinkiewicz_multiplier`,
  `TauCeti.PDE.torusSpace_marcinkiewicz_multiplier_div`,
  `TauCeti.PDE.kyed_classical_time_periodic_oseen_uniform_of_sq_le`,
  `TauCeti.PDE.bruhat_tempered_oseen_schwartz_density`,
  `TauCeti.PDE.bruhat_torus_oseen_liouville_uniqueness`,
  `TauCeti.PDE.bruhat_torus_oseen_liouville_vanishing_of_memMixed`: `@[megatheorem_corollary]`
  consequences of the five canonical pillars.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory
open scoped SchwartzMap

/-! ### Canonical Harmonic-Analytic and Torus-Space Oseen Megatheorems -/

section CanonicalMegatheorems

/-- **Lizorkin--Marcinkiewicz Anisotropic $(L^q, L^s)$ Fourier Multiplier Theorem**: for every
dimension $d \ge 1$ and exponents $1 < q \le s < \infty$ with $\frac{1}{q} - \frac{1}{s} < 1$,
there exists a constant $C > 0$ depending only on $(d, q, s)$ such that every symbol
$m : \mathbb{R}^d \to \mathbb{C}$ satisfying `SatisfiesLizorkinSymbolBound` of order
$\frac{1}{q} - \frac{1}{s}$ with constant $B$ defines a bounded
$(L^q(\mathbb{R}^d), L^s(\mathbb{R}^d))$ Fourier multiplier with norm bound $C B$.

References: J. Marcinkiewicz, *Sur les multiplicateurs des séries de Fourier*, Studia Math. 8
(1939), 78–91; P. I. Lizorkin, *Multipliers of Fourier integrals in the spaces $L_{p,\theta}$*,
Izv. Akad. Nauk SSSR Ser. Mat. 27 (1963), 1075–1092 and Trudy Mat. Inst. Steklov 89 (1967),
231–248. -/
theorem lizorkin_fourier_multiplier {d : ℕ} (hd : 1 ≤ d) {q s : ℝ} (hq : 1 < q) (hqs : q ≤ s)
    (hβ : 1 / q - 1 / s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℂ),
      SatisfiesLizorkinSymbolBound d (1 / q - 1 / s) B m →
      IsEuclideanLpMultiplier d q s (C * B) m :=
  lizorkin_fourier_multiplier_proved hd hq hqs hβ

/-- **De Leeuw--Edwards--Gaudry Locally Compact Abelian Transference Theorem on
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$** (canonical megatheorem): for every
$q \in (1, \infty)$ there exists $C_q > 0$ depending only on $q$ such that for every period
$\mathcal{T} > 0$, every $C_M \ge 0$, and every continuous $L^q(\mathbb{R}^4)$ Fourier multiplier
$M : \mathbb{R}^4 \to \mathbb{C}$ with norm bound $C_M$, both discrete-continuous restrictions
$m(k, \xi) = M(k / \mathcal{T}, \xi)$ and $m(k, \xi) = M(k, \xi)$ are
$L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ Fourier multipliers with norm bound
$C_q C_M$.

References: K. de Leeuw, *On $L_p$ multipliers*, Ann. of Math. (2) 81 (1965), 364–379;
R. E. Edwards and G. I. Gaudry, *Littlewood–Paley and Multiplier Theory*, Ergebnisse der
Mathematik 90, Springer, 1977. -/
theorem deLeeuw_torus_space_transference {q : ℝ} (hq : 1 < q) :
    ∃ C_q : ℝ, 0 < C_q ∧
      ∀ (T : ℝ) [Fact (0 < T)] (C_M : ℝ) (M : EuclideanSpace ℝ (Fin 4) → ℂ),
        Continuous M → IsEuclideanLpMultiplier 4 q q C_M M →
        IsTorusSpaceLpMultiplier T q (C_q * C_M)
          (fun k ξ ↦ M (spaceTimeToEuclid4 ((k : ℝ) / T) ξ)) ∧
        IsTorusSpaceLpMultiplier T q (C_q * C_M)
          (fun k ξ ↦ M (spaceTimeToEuclid4 (k : ℝ) ξ)) := by
  refine ⟨1, zero_lt_one, fun T _ C_M M hM_cont hM_mul ↦ ?_⟩
  simpa only [one_mul] using
    ⟨isTorusSpaceLpMultiplier_of_isEuclideanLpMultiplier_div T hq hM_cont hM_mul,
     isTorusSpaceLpMultiplier_of_isEuclideanLpMultiplier T hq hM_cont hM_mul⟩

/-- **Schwartz--Bruhat Fourier Multiplier Solution Representation on
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$** (canonical megatheorem): for every
$q \in (1, \infty)$ there exists $C_{\mathrm{CZ}} > 0$ depending only on $q$ such that whenever
$\mathcal{T} > 0$, $\lambda > 0$, $s \notin \frac{2\pi}{\mathcal{T}}\mathbb{Z}$, and the four
space-time Oseen symbols satisfy `HasAllOseenTorusMultipliers` with common constant $B$, every
forcing $f \in L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)^3$ admits a distributional
solution $(u, \mathfrak{p})$ of the modified time-periodic Oseen system
$i s u + \partial_t u - \Delta u - \lambda \partial_1 u + \nabla \mathfrak{p} = f$,
$\mathrm{div}\,u = 0$, obeying maximal $L^q$, slicewise weak spatial Hessian/gradient, local
$L^q$, and mixed Bochner--Sobolev estimates with constant $C_{\mathrm{CZ}} B$.

References: F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude
des représentations des groupes $p$-adiques*, Bull. Soc. Math. France 89 (1961), 43–75;
A. P. Calderón and A. Zygmund, *On the existence of certain singular integrals*, Acta Math. 88
(1952), 85–139; T. Eiter and M. Kyed, *Time-periodic linearized Navier–Stokes equations: an
approach based on Fourier multipliers*, Adv. Math. Fluid Mech., Birkhäuser, 2018, 77–137. -/
theorem bruhat_torus_oseen_multiplier_representation {q : ℝ} (hq : 1 < q) :
    ∃ C_CZ : ℝ, 0 < C_CZ ∧
      ∀ (T : ℝ) [Fact (0 < T)] (lam s B : ℝ),
        0 < lam → s ∉ latticeMultipleSet (2 * Real.pi / T) →
        HasAllOseenTorusMultipliers T lam s q B →
        ∀ f : AddCircle T × Euclid3 → Vec3C,
          MemLp f (ENNReal.ofReal q) (torusSpaceMeasure T) →
          ∃ (u Wt Dp : AddCircle T × Euclid3 → Vec3C) (Du : AddCircle T × Euclid3 → Mat3C)
            (D2u : AddCircle T × Euclid3 → Hess3C) (p : AddCircle T × Euclid3 → ℂ),
            IsDistributionalModifiedTimePeriodicOseen T lam s f u p ∧
            HasSpaceTimeSpatialHessVec T u Du D2u ∧ HasSpaceTimeSpatialGradScalar T p Dp ∧
            HasWeakShiftedTimeDerivVec T s u Wt ∧
            MemLp u (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp Wt (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp D2u (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            (|s| * lpNorm u (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm Wt (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm D2u (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lam * lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
                C_CZ * B * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (∀ᵐ t : AddCircle T ∂(@AddCircle.haarAddCircle T _),
              HasWeakSpatialHessVec Set.univ (fun x ↦ u (t, x)) (fun x ↦ Du (t, x))
                (fun x ↦ D2u (t, x)) ∧
              HasWeakGradScalarOn Set.univ (fun x ↦ p (t, x)) (fun x ↦ Dp (t, x)) ∧
              MemLp (fun x ↦ u (t, x)) (ENNReal.ofReal q) volume ∧
              MemLp (fun x ↦ D2u (t, x)) (ENNReal.ofReal q) volume ∧
              MemLp (fun x ↦ gradCol (Du (t, x)) 0) (ENNReal.ofReal q) volume) ∧
            (∀ R : ℝ, 0 < R →
              let μR := (torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)
              MemLp u (ENNReal.ofReal q) μR ∧ MemLp Du (ENNReal.ofReal q) μR ∧
              MemLp p (ENNReal.ofReal q) μR) ∧
            (q < 3 → MemMixedTorusSpaceLp T q (3 * q / (3 - q)) Du ∧
              MemMixedTorusSpaceLp T q (3 * q / (3 - q)) p ∧
              mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) Du +
                mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) p ≤
                C_CZ * B * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (q < 3 / 2 → MemMixedTorusSpaceLp T q (3 * q / (3 - 2 * q)) u ∧
              mixedTorusSpaceLpNorm T q (3 * q / (3 - 2 * q)) u ≤
                C_CZ * B * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) :=
  bruhat_torus_oseen_multiplier_representation_proved hq

/-- **Kyed's Classical ($s = 0$) Time-Periodic Oseen Maximal Regularity on
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$** (canonical megatheorem): for every
$q \in (1, \infty)$ there exists $C_0 > 0$ depending only on $q$ such that for every
$\mathcal{T} > 0$ ($\omega = 2\pi / \mathcal{T}$), $\lambda > 0$, and
$f \in L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)^3$, the classical time-periodic Oseen
system ($s = 0$) admits a distributional solution $(u, \mathfrak{p})$ obeying maximal $L^q$,
slicewise weak spatial regularity, local $L^q$, and all four mixed Bochner--Sobolev/Oseen
estimates with constant $C_0 P(\lambda^2 / \omega)$.

References: M. Kyed, *Maximal regularity of the time-periodic linearized Navier–Stokes system*,
J. Math. Fluid Mech. 16 (2014), 523–538; T. Eiter and M. Kyed, *Viscous flow around a rigid body
performing a time-periodic motion*, J. Math. Fluid Mech. 23 (2021), Paper No. 28. -/
theorem kyed_classical_time_periodic_oseen_r3 {q : ℝ} (hq : 1 < q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (T : ℝ) [Fact (0 < T)] (lam : ℝ), 0 < lam →
        ∀ f : AddCircle T × Euclid3 → Vec3C,
          MemLp f (ENNReal.ofReal q) (torusSpaceMeasure T) →
          let om : ℝ := 2 * Real.pi / T
          let C := C₀ * oseenThetaPoly (lam ^ 2 / om)
          ∃ (u Wt Dp : AddCircle T × Euclid3 → Vec3C) (Du : AddCircle T × Euclid3 → Mat3C)
            (D2u : AddCircle T × Euclid3 → Hess3C) (p : AddCircle T × Euclid3 → ℂ),
            IsDistributionalModifiedTimePeriodicOseen T lam 0 f u p ∧
            HasSpaceTimeSpatialHessVec T u Du D2u ∧ HasSpaceTimeSpatialGradScalar T p Dp ∧
            HasWeakShiftedTimeDerivVec T 0 u Wt ∧
            (∀ᵐ t : AddCircle T ∂(@AddCircle.haarAddCircle T _),
              HasWeakSpatialHessVec Set.univ (fun x ↦ u (t, x)) (fun x ↦ Du (t, x))
                (fun x ↦ D2u (t, x)) ∧
              HasWeakGradScalarOn Set.univ (fun x ↦ p (t, x)) (fun x ↦ Dp (t, x))) ∧
            (∀ R : ℝ, 0 < R →
              let μR := (torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)
              MemLp u (ENNReal.ofReal q) μR ∧ MemLp Du (ENNReal.ofReal q) μR ∧
              MemLp p (ENNReal.ofReal q) μR) ∧
            MemLp Wt (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp D2u (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            (lpNorm Wt (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm D2u (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lam * lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (q < 4 → MemMixedTorusSpaceLp T q (4 * q / (4 - q)) Du ∧
              lam ^ (1 / 4 : ℝ) * mixedTorusSpaceLpNorm T q (4 * q / (4 - q)) Du ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (q < 3 → MemMixedTorusSpaceLp T q (3 * q / (3 - q)) Du ∧
              MemMixedTorusSpaceLp T q (3 * q / (3 - q)) p ∧
              mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) Du +
                mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) p ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (q < 2 → MemMixedTorusSpaceLp T q (2 * q / (2 - q)) u ∧
              lam ^ (1 / 2 : ℝ) * mixedTorusSpaceLpNorm T q (2 * q / (2 - q)) u ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (q < 3 / 2 → MemMixedTorusSpaceLp T q (3 * q / (3 - 2 * q)) u ∧
              mixedTorusSpaceLpNorm T q (3 * q / (3 - 2 * q)) u ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) :=
  kyed_classical_time_periodic_oseen_r3_proof hq

/-- **Schwartz--Bruhat Tempered-Distribution Oseen Density and Liouville Uniqueness Theorem**
(canonical megatheorem):
1. On $\mathbb{R}^n$ ($n \ge 2$), every $v \in W^{2,q}_{\mathrm{loc}}(\mathbb{R}^n) \cap
   L^r(\mathbb{R}^n)$ ($1 < q < \infty$, $1 \le r < \infty$) with $D^2 v, \partial_{x_0} v \in
   L^q(\mathbb{R}^n)$ is approximated by Schwartz functions in the graph seminorm
   $\|\Delta \cdot + \lambda \partial_{x_0} \cdot\|_{L^q(\mathbb{R}^n)}$ so that uniform Schwartz
   bounds on $\|\nabla g\|_{L^{s_1}}$ or $\|g\|_{L^{s_2}}$ transfer to $v$.
2. On $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$, any homogeneous distributional solution
   $(u, \mathfrak{p})$ of the constant-coefficient shifted Oseen system ($f = 0$) satisfies
   (i) almost-everywhere vanishing of $i s u + \partial_t u$, $D^2 u$, $\partial_{x_0} u$, and
   $D\mathfrak{p}$ under homogeneous $L^q$ integrability, and (ii) $u = 0$ and spatial constancy
   $\mathfrak{p}(t, x) = d(t)$ almost everywhere under $L^1(\mathbb{T}_{\mathcal{T}};
   L^{r_0}(\mathbb{R}^3) + L^r(\mathbb{R}^3))$ decay.

References: L. Schwartz, *Théorie des distributions*, Hermann, 1950–1951; F. Bruhat,
*Distributions sur un groupe localement compact*, Bull. Soc. Math. France 89 (1961), 43–75;
G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
2nd ed., Springer, 2011; T. Eiter and M. Kyed, *Time-periodic linearized Navier–Stokes equations*,
Adv. Math. Fluid Mech., Birkhäuser, 2018. -/
theorem bruhat_tempered_oseen_liouville :
    (∀ (n : ℕ) [NeZero n] (q r lam : ℝ), 2 ≤ n → 1 < q → 1 ≤ r → 0 < lam →
      ∀ (v : EuclideanSpace ℝ (Fin n) → ℂ)
        (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n))
        (D2v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n × Fin n)),
        HasEuclideanWeakHessScalar n v Dv D2v → MemLp D2v (ENNReal.ofReal q) volume →
        MemLp (fun x ↦ Dv x 0) (ENNReal.ofReal q) volume → MemLp v (ENNReal.ofReal r) volume →
        (∀ C : ℝ, 0 ≤ C → q < (n : ℝ) + 1 →
          (∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
            lam ^ (1 / ((n : ℝ) + 1)) *
              lpNorm (fun x ↦ WithLp.toLp 2 fun j : Fin n ↦
                complexMultiIndexPartialDeriv (unitMultiIndex j) g x)
                (ENNReal.ofReal (oseenGradExponentDim n q)) volume ≤
              C * lpNorm (fun x ↦
                (∑ k : Fin n,
                  complexMultiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) g x) +
                (lam : ℂ) * complexMultiIndexPartialDeriv (unitMultiIndex 0) g x)
                (ENNReal.ofReal q) volume) →
          MemLp Dv (ENNReal.ofReal (oseenGradExponentDim n q)) volume ∧
          lam ^ (1 / ((n : ℝ) + 1)) *
            lpNorm Dv (ENNReal.ofReal (oseenGradExponentDim n q)) volume ≤
            C * lpNorm (fun x ↦ (∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0)
              (ENNReal.ofReal q) volume) ∧
        (∀ C : ℝ, 0 ≤ C → q < ((n : ℝ) + 1) / 2 →
          (∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
            lam ^ (2 / ((n : ℝ) + 1)) *
              lpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ)
                (ENNReal.ofReal (oseenFctExponentDim n q)) volume ≤
              C * lpNorm (fun x ↦
                (∑ k : Fin n,
                  complexMultiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) g x) +
                (lam : ℂ) * complexMultiIndexPartialDeriv (unitMultiIndex 0) g x)
                (ENNReal.ofReal q) volume) →
          MemLp v (ENNReal.ofReal (oseenFctExponentDim n q)) volume ∧
          lam ^ (2 / ((n : ℝ) + 1)) *
            lpNorm v (ENNReal.ofReal (oseenFctExponentDim n q)) volume ≤
            C * lpNorm (fun x ↦ (∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0)
              (ENNReal.ofReal q) volume)) ∧
    ∀ (T : ℝ) [Fact (0 < T)] (lam s : ℝ), 0 < lam → ∀ (u : AddCircle T × Euclid3 → Vec3C)
        (p : AddCircle T × Euclid3 → ℂ),
        IsDistributionalModifiedTimePeriodicOseen T lam s 0 u p →
        (∀ (q : ℝ) (Du : AddCircle T × Euclid3 → Mat3C) (D2u : AddCircle T × Euclid3 → Hess3C)
            (Wt Dp : AddCircle T × Euclid3 → Vec3C),
          1 < q → HasSpaceTimeSpatialHessVec T u Du D2u →
          HasSpaceTimeSpatialGradScalar T p Dp → HasWeakShiftedTimeDerivVec T s u Wt →
          MemLp Wt (ENNReal.ofReal q) (torusSpaceMeasure T) →
          MemLp D2u (ENNReal.ofReal q) (torusSpaceMeasure T) →
          MemLp (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) →
          Wt =ᵐ[torusSpaceMeasure T] 0 ∧ D2u =ᵐ[torusSpaceMeasure T] 0 ∧
          (fun z ↦ gradCol (Du z) 0) =ᵐ[torusSpaceMeasure T] 0 ∧ Dp =ᵐ[torusSpaceMeasure T] 0) ∧
        (∀ (r₀ r : ℝ) (u₁ u₂ : AddCircle T × Euclid3 → Vec3C),
          1 ≤ r₀ → 1 ≤ r → u = u₁ + u₂ →
          MemMixedTorusSpaceLp T 1 r₀ u₁ → MemMixedTorusSpaceLp T 1 r u₂ →
          u =ᵐ[torusSpaceMeasure T] 0 ∧
          ∃ d : AddCircle T → ℂ, p =ᵐ[torusSpaceMeasure T] fun z ↦ d z.1) :=
  ⟨bruhat_tempered_oseen_euclidean,
    fun _ _ _ _ hlam _ _ hpde ↦
      ⟨fun _ _ _ _ _ hq hhess hgradp hwt hWt hD2u hDu0 ↦
          bruhat_torus_oseen_liouville_lq hlam hpde hq hhess hgradp hwt hWt hD2u hDu0,
        fun _ _ _ _ hr₀ hr hu hu₁ hu₂ ↦
          bruhat_torus_oseen_liouville_mixed hlam hpde hr₀ hr hu hu₁ hu₂⟩⟩

end CanonicalMegatheorems

/-! ### Standard Corollaries of the Multiplier and Oseen Megatheorems -/

section MultiplierCorollaries

/-- **Marcinkiewicz $L^q(\mathbb{R}^d)$ Fourier Multiplier Theorem**, obtained as the diagonal
$s = q$ ($\beta = 0$) specialization of `lizorkin_fourier_multiplier`. -/
theorem marcinkiewicz_fourier_multiplier {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℂ),
      SatisfiesLizorkinSymbolBound d 0 B m →
      IsEuclideanLpMultiplier d q q (C * B) m := by
  obtain ⟨C, hC, hmul⟩ := lizorkin_fourier_multiplier hd hq le_rfl (by simp)
  exact ⟨C, hC, fun B m hm ↦ hmul B m (by simpa only [sub_self] using hm)⟩

/-- Anisotropic Oseen gradient $(L^q(\mathbb{R}^n), L^{s_1}(\mathbb{R}^n))$ specialization of
`lizorkin_fourier_multiplier` at $s_1(n, q) = \frac{(n + 1) q}{n + 1 - q}$ and
$\beta = \frac{1}{n + 1}$ for $n \ge 2$ and $1 < q < n + 1$. -/
theorem oseenGrad_fourier_multiplier {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq1 : 1 < q)
    (hqn : q < (n : ℝ) + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (m : EuclideanSpace ℝ (Fin n) → ℂ),
      SatisfiesLizorkinSymbolBound n (1 / ((n : ℝ) + 1)) B m →
      IsEuclideanLpMultiplier n q (oseenGradExponentDim n q) (C * B) m := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hdiff := one_div_sub_one_div_oseenGradExponentDim n hq0.ne' hqn.ne
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  obtain ⟨C, hC, hmul⟩ := lizorkin_fourier_multiplier (by omega : 1 ≤ n) hq1
    (oseenGradExponentDim_gt n hq0 hqn).le
    (hdiff ▸ (div_lt_one (by linarith)).mpr (by linarith))
  exact ⟨C, hC, fun B m hm ↦ hmul B m (hdiff.symm ▸ hm)⟩

/-- Three-dimensional Oseen gradient $(L^q(\mathbb{R}^3), L^{4q/(4 - q)}(\mathbb{R}^3))$
specialization of `oseenGrad_fourier_multiplier` for $1 < q < 4$. -/
theorem oseenGrad_fourier_multiplier_three {q : ℝ} (hq1 : 1 < q) (hq4 : q < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (m : Euclid3 → ℂ),
      SatisfiesLizorkinSymbolBound 3 (1 / 4) B m →
      IsEuclideanLpMultiplier 3 q (oseenGradExponent q) (C * B) m := by
  obtain ⟨C, hC, hmul⟩ := oseenGrad_fourier_multiplier (n := 3) (by decide) hq1
    (by norm_num; exact hq4)
  refine ⟨C, hC, fun B m hm ↦ ?_⟩
  rw [← oseenGradExponentDim_three q]
  exact hmul B m (by rwa [show (1 : ℝ) / (((3 : ℕ) : ℝ) + 1) = 1 / 4 by norm_num])

/-- Anisotropic Oseen velocity $(L^q(\mathbb{R}^n), L^{s_2}(\mathbb{R}^n))$ specialization of
`lizorkin_fourier_multiplier` at $s_2(n, q) = \frac{(n + 1) q}{n + 1 - 2q}$ and
$\beta = \frac{2}{n + 1}$ for $n \ge 2$ and $1 < q < \frac{n + 1}{2}$. -/
theorem oseenFct_fourier_multiplier {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq1 : 1 < q)
    (hqn : q < ((n : ℝ) + 1) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (m : EuclideanSpace ℝ (Fin n) → ℂ),
      SatisfiesLizorkinSymbolBound n (2 / ((n : ℝ) + 1)) B m →
      IsEuclideanLpMultiplier n q (oseenFctExponentDim n q) (C * B) m := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hdiff := one_div_sub_one_div_oseenFctExponentDim n hq0.ne' (by linarith)
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  obtain ⟨C, hC, hmul⟩ := lizorkin_fourier_multiplier (by omega : 1 ≤ n) hq1
    (oseenFctExponentDim_gt n hq0 hqn).le
    (hdiff ▸ (div_lt_one (by linarith)).mpr (by linarith))
  exact ⟨C, hC, fun B m hm ↦ hmul B m (hdiff.symm ▸ hm)⟩

/-- Three-dimensional Oseen velocity $(L^q(\mathbb{R}^3), L^{2q/(2 - q)}(\mathbb{R}^3))$
specialization of `oseenFct_fourier_multiplier` for $1 < q < 2$. -/
theorem oseenFct_fourier_multiplier_three {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (m : Euclid3 → ℂ),
      SatisfiesLizorkinSymbolBound 3 (1 / 2) B m →
      IsEuclideanLpMultiplier 3 q (oseenFctExponent q) (C * B) m := by
  obtain ⟨C, hC, hmul⟩ := oseenFct_fourier_multiplier (n := 3) (by decide) hq1
    (by norm_num; exact hq2)
  refine ⟨C, hC, fun B m hm ↦ ?_⟩
  rw [← oseenFctExponentDim_three q]
  exact hmul B m (by rwa [show (2 : ℝ) / (((3 : ℕ) : ℝ) + 1) = 1 / 2 by norm_num])

/-- Composite four-dimensional Marcinkiewicz--De Leeuw transference theorem: any continuous symbol
$M : \mathbb{R}^4 \to \mathbb{C}$ satisfying the 4D Marcinkiewicz bound
`SatisfiesLizorkinSymbolBound 4 0 B M` restricts to an
$L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ multiplier $(k, \xi) \mapsto M(k, \xi)$ with
norm bound $C_0(q) B$ for a constant $C_0(q) > 0$ depending only on $q \in (1, \infty)$. -/
@[megatheorem_corollary]
theorem torusSpace_marcinkiewicz_multiplier {q : ℝ} (hq : 1 < q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (T : ℝ) [Fact (0 < T)] (B : ℝ) (M : EuclideanSpace ℝ (Fin 4) → ℂ),
        Continuous M → SatisfiesLizorkinSymbolBound 4 0 B M →
        IsTorusSpaceLpMultiplier T q (C₀ * B)
          (fun k ξ ↦ M (spaceTimeToEuclid4 (k : ℝ) ξ)) := by
  obtain ⟨C_m, hCm, hmarc⟩ := marcinkiewicz_fourier_multiplier (by decide : 1 ≤ 4) hq
  obtain ⟨C_q, hCq, htr⟩ := deLeeuw_torus_space_transference hq
  refine ⟨C_q * C_m, mul_pos hCq hCm, fun T _ B M hcont hM ↦ ?_⟩
  simpa [mul_assoc] using (htr T (C_m * B) M hcont (hmarc B M hM)).2

/-- Period-scaled four-dimensional Marcinkiewicz--De Leeuw transference theorem: any continuous
symbol $M : \mathbb{R}^4 \to \mathbb{C}$ satisfying `SatisfiesLizorkinSymbolBound 4 0 B M`
restricts to an $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ multiplier
$(k, \xi) \mapsto M(k / \mathcal{T}, \xi)$ with norm bound $C_0(q) B$ depending only on
$q \in (1, \infty)$. -/
@[megatheorem_corollary]
theorem torusSpace_marcinkiewicz_multiplier_div {q : ℝ} (hq : 1 < q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (T : ℝ) [Fact (0 < T)] (B : ℝ) (M : EuclideanSpace ℝ (Fin 4) → ℂ),
        Continuous M → SatisfiesLizorkinSymbolBound 4 0 B M →
        IsTorusSpaceLpMultiplier T q (C₀ * B)
          (fun k ξ ↦ M (spaceTimeToEuclid4 ((k : ℝ) / T) ξ)) := by
  obtain ⟨C_m, hCm, hmarc⟩ := marcinkiewicz_fourier_multiplier (by decide : 1 ≤ 4) hq
  obtain ⟨C_q, hCq, htr⟩ := deLeeuw_torus_space_transference hq
  refine ⟨C_q * C_m, mul_pos hCq hCm, fun T _ B M hcont hM ↦ ?_⟩
  simpa [mul_assoc] using (htr T (C_m * B) M hcont (hmarc B M hM)).1

/-- Uniform parameter-independent $L^q$ maximal regularity bound for Kyed's classical ($s = 0$)
time-periodic Oseen solution whenever $\lambda^2 \le \theta \frac{2\pi}{\mathcal{T}}$, deduced
from `kyed_classical_time_periodic_oseen_r3` and `oseenResolventAmplification_le_of_sq_le`. -/
theorem kyed_classical_time_periodic_oseen_uniform_of_sq_le {q : ℝ} (hq : 1 < q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (T : ℝ) [Fact (0 < T)] (lam θ : ℝ), 0 < lam →
        lam ^ 2 ≤ θ * (2 * Real.pi / T) →
        ∀ f : AddCircle T × Euclid3 → Vec3C,
          MemLp f (ENNReal.ofReal q) (torusSpaceMeasure T) →
          ∃ (u Wt Dp : AddCircle T × Euclid3 → Vec3C) (Du : AddCircle T × Euclid3 → Mat3C)
            (D2u : AddCircle T × Euclid3 → Hess3C) (p : AddCircle T × Euclid3 → ℂ),
            IsDistributionalModifiedTimePeriodicOseen T lam 0 f u p ∧
            HasSpaceTimeSpatialHessVec T u Du D2u ∧ HasSpaceTimeSpatialGradScalar T p Dp ∧
            HasWeakShiftedTimeDerivVec T 0 u Wt ∧
            (∀ R : ℝ, 0 < R →
              let μR := (torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)
              MemLp u (ENNReal.ofReal q) μR ∧ MemLp Du (ENNReal.ofReal q) μR ∧
              MemLp p (ENNReal.ofReal q) μR) ∧
            lpNorm Wt (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm D2u (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lam * lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
              C₀ * oseenThetaPoly θ *
                lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T) := by
  obtain ⟨C₀, hC₀, hsol⟩ := kyed_classical_time_periodic_oseen_r3 hq
  refine ⟨C₀, hC₀, fun T _ lam θ hlam hsq f hf ↦ ?_⟩
  have hom_pos : 0 < 2 * Real.pi / T := div_pos Real.two_pi_pos (Fact.out (p := 0 < T))
  have hpunc : puncturedLatticeDist (2 * Real.pi / T) 0 = 2 * Real.pi / T :=
    puncturedLatticeDist_zero_right hom_pos
  have hpoly : oseenThetaPoly (lam ^ 2 / (2 * Real.pi / T)) ≤ oseenThetaPoly θ := by
    have hamp := oseenResolventAmplification_le_of_sq_le hom_pos (s := 0) (hpunc.symm ▸ hsq)
    rwa [oseenResolventAmplification_def, hpunc] at hamp
  obtain ⟨u, Wt, Dp, Du, D2u, p, hpde, hhess, hgradp, hwt, _, hloc, _, _, _, _, hest, _, _,
    _, _⟩ := hsol T lam hlam f hf
  refine ⟨u, Wt, Dp, Du, D2u, p, hpde, hhess, hgradp, hwt, hloc, hest.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC₀.le) lpNorm_nonneg

/-- Euclidean Schwartz graph-norm density transfer on $\mathbb{R}^n$ ($n \ge 2$): projection of
the first branch of `bruhat_tempered_oseen_liouville` transferring uniform Schwartz anisotropic
Oseen gradient and velocity bounds to weak solutions $v \in W^{2,q}_{\mathrm{loc}}(\mathbb{R}^n)
\cap L^r(\mathbb{R}^n)$ with $D^2 v, \partial_{x_0} v \in L^q(\mathbb{R}^n)$. -/
theorem bruhat_tempered_oseen_schwartz_density {n : ℕ} [NeZero n] {q r lam : ℝ} (hn : 2 ≤ n)
    (hq : 1 < q) (hr : 1 ≤ r) (hlam : 0 < lam) {v : EuclideanSpace ℝ (Fin n) → ℂ}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {D2v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n × Fin n)}
    (hhess : HasEuclideanWeakHessScalar n v Dv D2v) (hD2v : MemLp D2v (ENNReal.ofReal q) volume)
    (hDv0 : MemLp (fun x ↦ Dv x 0) (ENNReal.ofReal q) volume)
    (hv : MemLp v (ENNReal.ofReal r) volume) :
    (∀ C : ℝ, 0 ≤ C → q < (n : ℝ) + 1 →
      (∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        lam ^ (1 / ((n : ℝ) + 1)) *
          lpNorm (fun x ↦ WithLp.toLp 2 fun j : Fin n ↦
            complexMultiIndexPartialDeriv (unitMultiIndex j) g x)
            (ENNReal.ofReal (oseenGradExponentDim n q)) volume ≤
          C * lpNorm (fun x ↦
            (∑ k : Fin n,
              complexMultiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) g x) +
            (lam : ℂ) * complexMultiIndexPartialDeriv (unitMultiIndex 0) g x)
            (ENNReal.ofReal q) volume) →
      MemLp Dv (ENNReal.ofReal (oseenGradExponentDim n q)) volume ∧
      lam ^ (1 / ((n : ℝ) + 1)) *
        lpNorm Dv (ENNReal.ofReal (oseenGradExponentDim n q)) volume ≤
        C * lpNorm (fun x ↦ (∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0)
          (ENNReal.ofReal q) volume) ∧
    (∀ C : ℝ, 0 ≤ C → q < ((n : ℝ) + 1) / 2 →
      (∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        lam ^ (2 / ((n : ℝ) + 1)) *
          lpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ)
            (ENNReal.ofReal (oseenFctExponentDim n q)) volume ≤
          C * lpNorm (fun x ↦
            (∑ k : Fin n,
              complexMultiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) g x) +
            (lam : ℂ) * complexMultiIndexPartialDeriv (unitMultiIndex 0) g x)
            (ENNReal.ofReal q) volume) →
      MemLp v (ENNReal.ofReal (oseenFctExponentDim n q)) volume ∧
      lam ^ (2 / ((n : ℝ) + 1)) *
        lpNorm v (ENNReal.ofReal (oseenFctExponentDim n q)) volume ≤
        C * lpNorm (fun x ↦ (∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0)
          (ENNReal.ofReal q) volume) :=
  bruhat_tempered_oseen_liouville.1 n q r lam hn hq hr hlam v Dv D2v hhess hD2v hDv0 hv

/-- Homogeneous torus-space Oseen Liouville uniqueness on $\mathbb{T}_{\mathcal{T}} \times
\mathbb{R}^3$: projection of the second branch of `bruhat_tempered_oseen_liouville`, giving
almost-everywhere vanishing of derivatives under $L^q$ integrability and almost-everywhere
vanishing of $u$ with spatially constant pressure under $L^1(\mathbb{T}_{\mathcal{T}};
L^{r_0} + L^r)$ decay. -/
theorem bruhat_torus_oseen_liouville_uniqueness {T lam s : ℝ} [Fact (0 < T)] (hlam : 0 < lam)
    {u : AddCircle T × Euclid3 → Vec3C} {p : AddCircle T × Euclid3 → ℂ}
    (hpde : IsDistributionalModifiedTimePeriodicOseen T lam s 0 u p) :
    (∀ (q : ℝ) (Du : AddCircle T × Euclid3 → Mat3C) (D2u : AddCircle T × Euclid3 → Hess3C)
        (Wt Dp : AddCircle T × Euclid3 → Vec3C),
      1 < q → HasSpaceTimeSpatialHessVec T u Du D2u →
      HasSpaceTimeSpatialGradScalar T p Dp → HasWeakShiftedTimeDerivVec T s u Wt →
      MemLp Wt (ENNReal.ofReal q) (torusSpaceMeasure T) →
      MemLp D2u (ENNReal.ofReal q) (torusSpaceMeasure T) →
      MemLp (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) →
      Wt =ᵐ[torusSpaceMeasure T] 0 ∧ D2u =ᵐ[torusSpaceMeasure T] 0 ∧
      (fun z ↦ gradCol (Du z) 0) =ᵐ[torusSpaceMeasure T] 0 ∧ Dp =ᵐ[torusSpaceMeasure T] 0) ∧
    (∀ (r₀ r : ℝ) (u₁ u₂ : AddCircle T × Euclid3 → Vec3C),
      1 ≤ r₀ → 1 ≤ r → u = u₁ + u₂ →
      MemMixedTorusSpaceLp T 1 r₀ u₁ → MemMixedTorusSpaceLp T 1 r u₂ →
      u =ᵐ[torusSpaceMeasure T] 0 ∧
      ∃ d : AddCircle T → ℂ, p =ᵐ[torusSpaceMeasure T] fun z ↦ d z.1) :=
  bruhat_tempered_oseen_liouville.2 T lam s hlam u p hpde

/-- Single-space mixed-$L^1(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3))$ Liouville vanishing
corollary: every homogeneous distributional modified time-periodic Oseen solution
$(u, \mathfrak{p})$ with $u \in L^1(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3))$ ($r \ge 1$)
satisfies $u = 0$ and $\mathfrak{p}(t, x) = d(t)$ almost everywhere on
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$. -/
theorem bruhat_torus_oseen_liouville_vanishing_of_memMixed {T lam s r : ℝ} [Fact (0 < T)]
    (hlam : 0 < lam) (hr : 1 ≤ r) {u : AddCircle T × Euclid3 → Vec3C}
    {p : AddCircle T × Euclid3 → ℂ}
    (hpde : IsDistributionalModifiedTimePeriodicOseen T lam s 0 u p)
    (hu : MemMixedTorusSpaceLp T 1 r u) :
    u =ᵐ[torusSpaceMeasure T] 0 ∧
      ∃ d : AddCircle T → ℂ, p =ᵐ[torusSpaceMeasure T] fun z ↦ d z.1 :=
  (bruhat_torus_oseen_liouville_uniqueness hlam hpde).2 r r u 0 hr hr (add_zero u).symm hu
    (memMixedTorusSpaceLp_zero T 1 r)

end MultiplierCorollaries

end TauCeti.PDE
