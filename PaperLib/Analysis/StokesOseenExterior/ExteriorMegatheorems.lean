module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces
public import PaperLib.Meta.Megatheorem
import PaperLib.Analysis.PDE.StokesOseenExterior.TruncatedRellich
import PaperLib.Analysis.StokesOseenExterior.BogovskiiAnnulus
import PaperLib.Analysis.StokesOseenExterior.HeywoodCoercivity
import PaperLib.Analysis.StokesOseenExterior.ExteriorSobolev
import PaperLib.Analysis.StokesOseenExterior.HelmholtzTriviality
import PaperLib.Analysis.StokesOseenExterior.StokesUniqueness
import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedStokes

/-!
# Exterior Stokes and Oseen PDE Megatheorems and Invading-Domain Corollaries

This module introduces the five canonical proved external PDE pillars required for the
three-dimensional exterior rotating Oseen and Dirichlet Stokes resolvent theory on $C^{1,1}$ and
$C^3$ exterior domains $\Omega \subset \mathbb{R}^3$, together with their standard unconditional
corollaries:

1. **Bogovskii annular divergence lifting** (`TauCeti.PDE.bogovskii_annular_divergence_lift`):
   existence of a linear right-inverse $\mathfrak{B}$ of the divergence on any open spherical shell
   $A = \{x \in \mathbb{R}^3 : R_1 < \|x\| < R_2\}$ ($0 < R_1 < R_2$, $1 < q < \infty$) with
   $W_0^{1,q}(A)^3$ and $W^{2,q}(A)^3$ bounds, $C_c^\infty(A)$ preservation, and
   $W^{-1,q}(\Omega_R) \to L^q(A)$ cutoff-commutator smoothing.
2. **Bounded truncated-domain Dirichlet Stokes resolvent regularity**
   (`TauCeti.PDE.bounded_truncated_stokes_resolvent_regularity`): Agmon--Douglis--Nirenberg and
   Farwig--Sohr $s$-uniform $W^{2,q}(\Omega_R)^3 \times W^{1,q}(\Omega_R)$ a priori estimate and
   $L^{q_0} \to W^{2,q}$ elliptic regularity transfer on truncated $C^{1,1}$ exterior domains
   $\Omega_R = \Omega \cap B(0, R)$.
3. **Bounded truncated-domain Rellich--Kondrachov compactness**
   (`TauCeti.PDE.bounded_truncated_rellich_kondrachov`): sequential weak-to-strong compactness,
   top-order weak $L^q(\Omega_R)$ convergence, norm lower semicontinuity, and zero-Dirichlet-trace
   preservation in $W^{2,q}(\Omega_R)^3 \hookrightarrow W^{1,q}(\Omega_R)^3$,
   $W^{1,q}(\Omega_R) \hookrightarrow L^q(\Omega_R)$, and
   $L^q(\Omega_R)^3 \hookrightarrow W^{-1,q}(\Omega_R)^3$.
4. **Exterior homogeneous Sobolev embeddings, localized $L^q$ Helmholtz--Weyl triviality, and
   pure-Stokes uniqueness** (`TauCeti.PDE.exterior_sobolev_and_helmholtz_stokes_uniqueness`):
   homogeneous exterior Sobolev embeddings for pressure ($1 < q < 3$) and zero-trace velocity
   ($1 < q < 3/2$), trivial intersection of localized weak solenoidal limits with gradients, and
   $\lambda = 0$ exterior Stokes resolvent uniqueness.
5. **Heywood's uniform invading-domain Stokes coercivity and bounded-domain Galerkin solvability**
   (`TauCeti.PDE.heywood_invading_domain_stokes_coercivity`): $R$-uniform $H_0^1(\Omega_R)
   \hookrightarrow L^6(\Omega_R)$ Sobolev embedding, Heywood's $R$-uniform steady Dirichlet Stokes
   $H^2(\Omega_R)$ coercivity, bounded-domain Stokes-eigenfunction Galerkin solvability with
   $\overline{v}$ and $-\overline{P_\Delta v}$ testing identities, and Eiter--Kyed's $R$-uniform
   rotational boundary-cutoff commutator bound on invading domains $\Omega_R$ ($R \ge R_0 + 1$) of
   exterior $C^3$ domains.
6. **Standard `@[megatheorem_corollary]` corollaries**: exterior pressure constant elimination
   (`TauCeti.PDE.eq_zero_ae_of_memResolventPresSpace_of_grad_zero`), five-component pure-Stokes
   uniqueness (`TauCeti.PDE.pureStokesExteriorUniqueness_with_pressure_zero`), $C^3 \implies
   C^{1,1}$ truncated Stokes regularity (`TauCeti.PDE.c3_exterior_truncated_stokes_regularity`),
   $R$- and $s$-uniform invading-domain rotating Oseen $L^6 \cap H^2$ existence and estimates
   (`TauCeti.PDE.invadingDomain_oseen_uniform_h2_estimate`), combined $C^3$ Stokes regularity and
   Heywood--Oseen bridge (`TauCeti.PDE.c3_exterior_truncated_stokes_and_heywood`), and Bogovskii
   zero-data vanishing (`TauCeti.PDE.bogovskii_zero_data_ae_zero`).

## Main declarations

* `TauCeti.PDE.bogovskii_annular_divergence_lift`: canonical Bogovskii annular divergence-lifting
  and $W^{-1,q} \to L^q$ smoothing `megatheorem`.
* `TauCeti.PDE.bounded_truncated_stokes_resolvent_regularity`: canonical $s$-uniform truncated
  $C^{1,1}$ Dirichlet Stokes resolvent regularity `megatheorem`.
* `TauCeti.PDE.bounded_truncated_rellich_kondrachov`: proved truncated $C^{1,1}$
  Rellich--Kondrachov sequential compactness theorem.
* `TauCeti.PDE.exterior_sobolev_and_helmholtz_stokes_uniqueness`: canonical exterior Sobolev,
  localized Helmholtz--Weyl triviality, and pure-Stokes uniqueness `megatheorem`.
* `TauCeti.PDE.heywood_invading_domain_stokes_coercivity`: canonical Heywood invading-domain
  coercivity and rotating Oseen Galerkin testing `megatheorem`.
* `TauCeti.PDE.eq_zero_ae_of_memResolventPresSpace_of_grad_zero`,
  `TauCeti.PDE.pureStokesExteriorUniqueness_with_pressure_zero`,
  `TauCeti.PDE.c3_exterior_truncated_stokes_regularity`,
  `TauCeti.PDE.invadingDomain_oseen_uniform_h2_estimate`,
  `TauCeti.PDE.c3_exterior_truncated_stokes_and_heywood`,
  `TauCeti.PDE.bogovskii_zero_data_ae_zero`: standard `@[megatheorem_corollary]` corollaries.
-/

public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-! ### Part A — Canonical Proved Exterior PDE Megatheorems -/

section ExteriorPDEMegatheorems

/-- **Bogovskii Annular Divergence-Lifting and Negative-Sobolev Smoothing Theorem**
(Bogovskii 1979; Galdi 2011, *An Introduction to the Mathematical Theory of the Navier--Stokes
Equations*, Ch. III.3): on every open spherical shell
$A = \{x \in \mathbb{R}^3 : R_1 < \|x\| < R_2\}$ ($0 < R_1 < R_2$) and $q \in (1, \infty)$, there
exists a linear operator $\mathfrak{B}$ mapping zero-mean data $h \in L^q(A)$ to a zero-trace
vector field $\mathfrak{B} h \in W_0^{1,q}(A)^3$ solving $\mathrm{div}(\mathfrak{B} h) = h$ with
$W^{1,q}(A)$ and $W^{2,q}(A)$ bounds, preserving $C_c^\infty(A)$, and satisfying the smoothing
estimate $\|\mathfrak{B}(\nabla \chi \cdot v)\|_{L^q(A)} \le C_0 \|v\|_{-1,q;\Omega_R}$ for
solenoidal fields $v \in L^q(\Omega_R)^3$. -/
theorem bogovskii_annular_divergence_lift {R₁ R₂ q : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hq : 1 < q) :
    let A := sphericalShell 3 R₁ R₂
    ∃ (C₁ C₂ : ℝ) (B : (Euclid3 → ℂ) → Euclid3 → Vec3C),
      0 < C₁ ∧ 0 < C₂ ∧
      (∀ (c₁ c₂ : ℂ) (h₁ h₂ : Euclid3 → ℂ),
        IsZeroMeanOn A h₁ → IsZeroMeanOn A h₂ →
        MemLp h₁ (ENNReal.ofReal q) (volume.restrict A) →
        MemLp h₂ (ENNReal.ofReal q) (volume.restrict A) →
        B (c₁ • h₁ + c₂ • h₂) = c₁ • B h₁ + c₂ • B h₂) ∧
      (∀ h : Euclid3 → ℂ, IsZeroMeanOn A h →
        MemLp h (ENNReal.ofReal q) (volume.restrict A) →
        (∀ x ∉ A, B h x = 0) ∧
        ∃ DBh : Euclid3 → Mat3C,
          HasZeroDirichletTraceOn A q (B h) DBh ∧
          (∀ᵐ x ∂(volume.restrict A), divOfGrad (DBh x) = h x) ∧
          MemLp (B h) (ENNReal.ofReal q) (volume.restrict A) ∧
          MemLp DBh (ENNReal.ofReal q) (volume.restrict A) ∧
          lpNorm (B h) (ENNReal.ofReal q) (volume.restrict A) +
            lpNorm DBh (ENNReal.ofReal q) (volume.restrict A) ≤
            C₁ * lpNorm h (ENNReal.ofReal q) (volume.restrict A) ∧
          (∀ Dh : Euclid3 → Vec3C,
            HasWeakGradScalarOn A h Dh →
            (∀ x ∉ A, h x = 0 ∧ Dh x = 0) →
            HasWeakGradScalarOn univ h Dh →
            MemLp Dh (ENNReal.ofReal q) (volume.restrict A) →
            ∃ D2Bh : Euclid3 → Hess3C,
              HasWeakSpatialHessVec A (B h) DBh D2Bh ∧
              MemLp D2Bh (ENNReal.ofReal q) (volume.restrict A) ∧
              lpNorm D2Bh (ENNReal.ofReal q) (volume.restrict A) ≤
                C₂ * (lpNorm h (ENNReal.ofReal q) (volume.restrict A) +
                  lpNorm Dh (ENNReal.ofReal q) (volume.restrict A)))) ∧
      (∀ h : Euclid3 → ℂ,
        IsSmoothCompactSupportedOn A (fun x ↦ (h x).re) →
        IsSmoothCompactSupportedOn A (fun x ↦ (h x).im) →
        IsZeroMeanOn A h →
        IsSmoothCompactVec3TestOn A (B h)) ∧
      (∀ (Ω : Set Euclid3) (R : ℝ) (χ : Euclid3 → ℝ),
        IsOpen Ω → Ωᶜ ⊆ closedBall 0 R₁ → R₂ ≤ R →
        IsSmoothCompactSupportedOn (ball 0 R₂) χ →
        (∀ x ∈ closedBall 0 R₁, χ x = 1) →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ v : Euclid3 → Vec3C,
            MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) →
            (∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (ball 0 R) φ →
              ∫ x in truncatedDomain Ω R,
                ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) = 0) →
            let h_v : Euclid3 → ℂ := fun x ↦
              ∑ k : Fin 3, (partialDerivReal k χ x : ℂ) * v x k
            IsZeroMeanOn A h_v ∧
            lpNorm (B h_v) (ENNReal.ofReal q) (volume.restrict A) ≤
              C₀ * negSobolevNormOn q (truncatedDomain Ω R) v) :=
  bogovskii_annular_divergence_lift_proof hR₁ hR₁₂ hq

/-- **Agmon--Douglis--Nirenberg and Farwig--Sohr Bounded-Domain Dirichlet Stokes Resolvent
Regularity** (Cattabriga 1961; Agmon--Douglis--Nirenberg 1964; Farwig--Sohr 1994; Galdi 2011):
on any truncated connected exterior $C^{1,1}$ domain $\Omega_R = \Omega \cap B(0, R)$
($\Omega^c \subset B(0, R)$) and $q \in (1, \infty)$, there exists $C_{\mathrm{ADN}} > 0$
independent of $s \in \mathbb{R}$ bounding $|s| \|u\|_q + \|u\|_{W^{2,q}} + \|\pi\|_{W^{1,q}} \le
C_{\mathrm{ADN}} \|F\|_q$ for zero-mean pressures, together with $L^{q_0} \to W^{2,q}$ elliptic
regularity transfer when $F \in L^q(\Omega_R)^3$. -/
theorem bounded_truncated_stokes_resolvent_regularity
    {Ω : Set Euclid3} {R q : ℝ} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    ∃ C_ADN : ℝ, 0 < C_ADN ∧
      (∀ (s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
          (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
        IsZeroMeanOn ΩR pi →
        MemLp F (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp u (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp Du (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp D2u (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp pi (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp Dpi (ENNReal.ofReal q) (volume.restrict ΩR) →
        |s| * lpNorm u (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm u (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm Du (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm D2u (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm pi (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm Dpi (ENNReal.ofReal q) (volume.restrict ΩR) ≤
          C_ADN * lpNorm F (ENNReal.ofReal q) (volume.restrict ΩR)) ∧
      (∀ (q₀ s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
          (D2u : Euclid3 → Hess3C) (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        1 < q₀ →
        IsDirichletStokesResolventOn ΩR q₀ s F u Du D2u pi Dpi →
        IsZeroMeanOn ΩR pi →
        MemLp u (ENNReal.ofReal q₀) (volume.restrict ΩR) →
        MemLp D2u (ENNReal.ofReal q₀) (volume.restrict ΩR) →
        MemLp Dpi (ENNReal.ofReal q₀) (volume.restrict ΩR) →
        MemLp F (ENNReal.ofReal q) (volume.restrict ΩR) →
        HasZeroDirichletTraceOn ΩR q u Du ∧
        MemLp u (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp Du (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp D2u (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp pi (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp Dpi (ENNReal.ofReal q) (volume.restrict ΩR)) := by
  exact bounded_truncated_stokes_resolvent_regularity_core hΩ hR hcompl hq

/-- **Rellich--Kondrachov Sequential Compactness on Truncated $C^{1,1}$ Exterior Domains**
(Rellich 1930; Kondrachov 1945; Adams--Fournier 2003): on $\Omega_R = \Omega \cap B(0, R)$ for a
connected exterior $C^{1,1}$ domain $\Omega \subset \mathbb{R}^3$ ($\Omega^c \subset B(0, R)$,
$q \in (1, \infty)$), bounded sequences in $W^{2,q}(\Omega_R)^3$, $W^{1,q}(\Omega_R)$, and
$L^q(\Omega_R)^3$ admit strictly increasing subsequences converging strongly in
$W^{1,q}(\Omega_R)^3$, $L^q(\Omega_R)$, and $W^{-1,q}(\Omega_R)^3$ respectively, weakly in their
top-order $L^q(\Omega_R)$ spaces, preserving zero Dirichlet trace, and satisfying weak lower
semicontinuity of their top-order $L^q(\Omega_R)$ norms. -/
theorem bounded_truncated_rellich_kondrachov
    {Ω : Set Euclid3} {R q : ℝ} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    (∀ (u : ℕ → Euclid3 → Vec3C) (Du : ℕ → Euclid3 → Mat3C)
        (D2u : ℕ → Euclid3 → Hess3C) (M : ℝ),
      (∀ n, HasWeakSpatialHessVec ΩR (u n) (Du n) (D2u n) ∧
        MemLp (u n) (ENNReal.ofReal q) μ ∧
        MemLp (Du n) (ENNReal.ofReal q) μ ∧
        MemLp (D2u n) (ENNReal.ofReal q) μ ∧
        lpNorm (u n) (ENNReal.ofReal q) μ + lpNorm (Du n) (ENNReal.ofReal q) μ +
          lpNorm (D2u n) (ENNReal.ofReal q) μ ≤ M) →
      ∃ (φ : ℕ → ℕ) (u₀ : Euclid3 → Vec3C) (Du₀ : Euclid3 → Mat3C)
        (D2u₀ : Euclid3 → Hess3C),
        StrictMono φ ∧
        HasWeakSpatialHessVec ΩR u₀ Du₀ D2u₀ ∧
        MemLp u₀ (ENNReal.ofReal q) μ ∧
        MemLp Du₀ (ENNReal.ofReal q) μ ∧
        MemLp D2u₀ (ENNReal.ofReal q) μ ∧
        (∀ M₂ : ℝ, (∀ n, lpNorm (D2u n) (ENNReal.ofReal q) μ ≤ M₂) →
          lpNorm D2u₀ (ENNReal.ofReal q) μ ≤ M₂) ∧
        (∀ Ψ : Euclid3 → Hess3C, MemLp Ψ (ENNReal.ofReal (q / (q - 1))) μ →
          Tendsto
            (fun k ↦ ∫ x in ΩR, ∑ idx : Fin 3 × Fin 3 × Fin 3, D2u (φ k) x idx * Ψ x idx)
            atTop
            (𝓝 (∫ x in ΩR, ∑ idx : Fin 3 × Fin 3 × Fin 3, D2u₀ x idx * Ψ x idx))) ∧
        ((∀ n, HasZeroDirichletTraceOn ΩR q (u n) (Du n)) →
          HasZeroDirichletTraceOn ΩR q u₀ Du₀) ∧
        Tendsto (fun k ↦ lpNorm (u (φ k) - u₀) (ENNReal.ofReal q) μ +
          lpNorm (Du (φ k) - Du₀) (ENNReal.ofReal q) μ) atTop (𝓝 0)) ∧
    (∀ (p : ℕ → Euclid3 → ℂ) (Dp : ℕ → Euclid3 → Vec3C) (M : ℝ),
      (∀ n, HasWeakGradScalarOn ΩR (p n) (Dp n) ∧
        MemLp (p n) (ENNReal.ofReal q) μ ∧
        MemLp (Dp n) (ENNReal.ofReal q) μ ∧
        lpNorm (p n) (ENNReal.ofReal q) μ + lpNorm (Dp n) (ENNReal.ofReal q) μ ≤ M) →
      ∃ (φ : ℕ → ℕ) (p₀ : Euclid3 → ℂ) (Dp₀ : Euclid3 → Vec3C),
        StrictMono φ ∧
        HasWeakGradScalarOn ΩR p₀ Dp₀ ∧
        MemLp p₀ (ENNReal.ofReal q) μ ∧
        MemLp Dp₀ (ENNReal.ofReal q) μ ∧
        (∀ M₁ : ℝ, (∀ n, lpNorm (Dp n) (ENNReal.ofReal q) μ ≤ M₁) →
          lpNorm Dp₀ (ENNReal.ofReal q) μ ≤ M₁) ∧
        (∀ Ψ : Euclid3 → Vec3C, MemLp Ψ (ENNReal.ofReal (q / (q - 1))) μ →
          Tendsto (fun k ↦ ∫ x in ΩR, ∑ j : Fin 3, Dp (φ k) x j * Ψ x j) atTop
            (𝓝 (∫ x in ΩR, ∑ j : Fin 3, Dp₀ x j * Ψ x j))) ∧
        Tendsto (fun k ↦ lpNorm (p (φ k) - p₀) (ENNReal.ofReal q) μ) atTop (𝓝 0)) ∧
    (∀ (w : ℕ → Euclid3 → Vec3C) (M : ℝ),
      (∀ n, MemLp (w n) (ENNReal.ofReal q) μ ∧ lpNorm (w n) (ENNReal.ofReal q) μ ≤ M) →
      ∃ (φ : ℕ → ℕ) (w₀ : Euclid3 → Vec3C),
        StrictMono φ ∧
        MemLp w₀ (ENNReal.ofReal q) μ ∧
        lpNorm w₀ (ENNReal.ofReal q) μ ≤ max M 0 ∧
        (∀ Ψ : Euclid3 → Vec3C, MemLp Ψ (ENNReal.ofReal (q / (q - 1))) μ →
          Tendsto (fun k ↦ ∫ x in ΩR, ∑ j : Fin 3, w (φ k) x j * Ψ x j) atTop
            (𝓝 (∫ x in ΩR, ∑ j : Fin 3, w₀ x j * Ψ x j))) ∧
        Tendsto (fun k ↦ negSobolevNormOn q ΩR (w (φ k) - w₀)) atTop (𝓝 0)) :=
  by
    obtain ⟨r₀, M_lip, hLip⟩ := hΩ.hasLipschitzBoundary
    exact ⟨PaperLib.Analysis.StokesOseenExterior.rellich_kondrachov_w2q_truncatedDomain
        hLip hR hcompl hq,
      PaperLib.Analysis.StokesOseenExterior.rellich_kondrachov_w1q_truncatedDomain
        hLip hR hcompl hq,
      PaperLib.Analysis.StokesOseenExterior.rellich_kondrachov_lq_negSobolev_truncatedDomain
        hLip hR hcompl hq⟩

/-- **Exterior Homogeneous Sobolev Embedding, Localized $L^q$ Helmholtz--Weyl Intersection
Triviality, and Pure-Stokes ($\lambda = 0$) Exterior Uniqueness** (Fujiwara--Morimoto 1977;
Simader--Sohr 1992; Farwig--Sohr 1994; Galdi 2011; Eiter 2021): on any connected exterior $C^{1,1}$
domain $\Omega \subset \mathbb{R}^3$,
(i) homogeneous Sobolev embeddings hold for pressure gradients ($1 < q < 3$) and zero-trace
velocity Hessians ($1 < q < 3/2$),
(ii) any $w \in L^q(\Omega)^3$ that is a local weak limit of zero-trace solenoidal fields and
satisfies $w + \nabla p = 0$ a.e. must vanish together with $\nabla p$, and
(iii) homogeneous pure-Stokes ($\lambda = 0$) exterior resolvent solutions vanish almost
everywhere together with their gradient, Hessian, and pressure gradient. -/
theorem exterior_sobolev_and_helmholtz_stokes_uniqueness
    {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω) :
    (∀ q : ℝ, 1 < q → q < 3 →
      ∃ C_S : ℝ, 0 < C_S ∧
        (∀ (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C),
          HasWeakGradScalarOn Ω p Dp →
          MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω) →
          ∃ c : ℂ,
            MemResolventPresSpace Ω q (fun x ↦ p x - c) Dp ∧
            lpNorm (fun x ↦ p x - c) (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ≤
              C_S * lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω)) ∧
        (q < 3 / 2 →
          ∀ (r : ℝ) (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C),
            1 ≤ r →
            HasZeroDirichletTraceOn Ω q v Dv →
            HasWeakSpatialHessVec Ω v Dv D2v →
            MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω) →
            MemLp v (ENNReal.ofReal r) (volume.restrict Ω) →
            MemLp Dv (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ∧
            MemLp v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) ∧
            lpNorm v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) +
              lpNorm Dv (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ≤
              C_S * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω))) ∧
    (∀ (q : ℝ) (w : Euclid3 → Vec3C) (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C)
        (v_seq : ℕ → Euclid3 → Vec3C) (Dv_seq : ℕ → Euclid3 → Mat3C),
      1 < q →
      MemLp w (ENNReal.ofReal q) (volume.restrict Ω) →
      HasWeakGradScalarOn Ω p Dp →
      MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω) →
      (∀ n, HasZeroDirichletTraceOn Ω q (v_seq n) (Dv_seq n) ∧
        (∀ᵐ x ∂(volume.restrict Ω), divOfGrad (Dv_seq n x) = 0)) →
      (∀ R : ℝ, 0 < R → Ωᶜ ⊆ ball 0 R →
        ∀ Ψ : Euclid3 → Vec3C,
          MemLp Ψ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (truncatedDomain Ω R)) →
          Tendsto
            (fun n ↦ ∫ x in truncatedDomain Ω R, ∑ j : Fin 3, v_seq n x j * Ψ x j) atTop
            (𝓝 (∫ x in truncatedDomain Ω R, ∑ j : Fin 3, w x j * Ψ x j))) →
      (∀ᵐ x ∂(volume.restrict Ω), w x + Dp x = 0) →
      w =ᵐ[volume.restrict Ω] 0 ∧ Dp =ᵐ[volume.restrict Ω] 0) ∧
    (∀ (q r om s : ℝ) (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C)
        (D2v : Euclid3 → Hess3C) (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C),
      1 < q → 1 ≤ r → 0 ≤ om →
      IsDistributionalOseenResolventOn Ω 0 om s 0 v p →
      HasZeroDirichletTraceOn Ω q v Dv →
      HasWeakSpatialHessVec Ω v Dv D2v →
      HasWeakGradScalarOn Ω p Dp →
      MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω) →
      MemLp (fun x ↦ (Complex.I * (s : ℂ)) • v x +
        (om : ℂ) • rotationalDriftVal x (v x) (Dv x))
        (ENNReal.ofReal q) (volume.restrict Ω) →
      MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω) →
      MemLp v (ENNReal.ofReal r) (volume.restrict Ω) →
      v =ᵐ[volume.restrict Ω] 0 ∧
      Dv =ᵐ[volume.restrict Ω] 0 ∧
      D2v =ᵐ[volume.restrict Ω] 0 ∧
      Dp =ᵐ[volume.restrict Ω] 0) :=
  ⟨exterior_sobolev_conjunct1 hΩ, helmholtz_triviality_conjunct2 hΩ,
    stokes_uniqueness_conjunct3 hΩ⟩

/-- **Heywood's Uniform Invading-Domain $H^2$ Stokes Coercivity, Bounded-Domain Galerkin Testing
Identities, and Rotational Boundary-Cutoff Commutator** (Heywood 1980; Ladyzhenskaya 1969;
Eiter--Kyed 2021): for every connected exterior $C^3$ domain $\Omega \subset \mathbb{R}^3$ and
$R_0 > 0$ with $\Omega^c \subset B(0, R_0)$, there exist $R$-independent constants
$C_H, C_{\mathrm{Sob}}, C_{\mathrm{rot}} > 0$ such that on every invading truncated domain
$\Omega_R = \Omega \cap B(0, R)$ ($R \ge R_0 + 1$):
1. zero-Dirichlet-trace fields obey the $R$-uniform Sobolev embedding
   $\|w\|_{L^6(\Omega_R)} \le C_{\mathrm{Sob}} \|Dw\|_{L^2(\Omega_R)}$;
2. steady Dirichlet Stokes solutions obey Heywood's $R$-uniform second-order coercivity
   $\|D^2 w\|_{L^2(\Omega_R)} + \|D\pi\|_{L^2(\Omega_R)} \le C_H (\|F\|_{L^2(\Omega_R)} +
   \|Dw\|_{L^2(\Omega_R)})$;
3. for every $\lambda, \omega \ge 0$, $s \in \mathbb{R}$, and $g \in L^2(\Omega_R)^3 \cap
   L^{6/5}(\Omega_R)^3$, the bounded-domain Stokes-eigenfunction Galerkin method yields a
   qualitative $H^2(\Omega_R) \cap H_{0,\sigma}^1(\Omega_R)$ Dirichlet rotating Oseen resolvent
   solution $(v, p)$ together with its $L^2(\Omega_R)$-Helmholtz-projected Laplacian
   $P_\Delta v = \mathcal{P}_{\Omega_R}\Delta v$ satisfying the $\overline{v}$ and
   $-\overline{P_\Delta v}$ testing identities and Eiter--Kyed's $R$-independent rotational
   boundary-cutoff commutator bound. -/
theorem heywood_invading_domain_stokes_coercivity
    {Ω : Set Euclid3} {R₀ : ℝ} (hΩ : IsExteriorCkHolderDomain 3 0 Ω)
    (hR₀ : 0 < R₀) (hcompl : Ωᶜ ⊆ ball 0 R₀) :
    ∃ C_H C_Sob C_rot : ℝ, 0 < C_H ∧ 0 < C_Sob ∧ 0 < C_rot ∧
      (∀ (R : ℝ) (w : Euclid3 → Vec3C) (Dw : Euclid3 → Mat3C),
        R₀ + 1 ≤ R →
        let ΩR := truncatedDomain Ω R
        let μR := volume.restrict ΩR
        HasZeroDirichletTraceOn ΩR 2 w Dw → MemLp Dw 2 μR →
        MemLp w (ENNReal.ofReal 6) μR ∧
        lpNorm w (ENNReal.ofReal 6) μR ≤ C_Sob * lpNorm Dw 2 μR) ∧
      (∀ (R : ℝ) (F w : Euclid3 → Vec3C) (Dw : Euclid3 → Mat3C) (D2w : Euclid3 → Hess3C)
          (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        R₀ + 1 ≤ R →
        let ΩR := truncatedDomain Ω R
        let μR := volume.restrict ΩR
        IsDirichletStokesResolventOn ΩR 2 0 F w Dw D2w pi Dpi →
        MemLp F 2 μR → MemLp Dw 2 μR → MemLp D2w 2 μR → MemLp Dpi 2 μR →
        lpNorm D2w 2 μR + lpNorm Dpi 2 μR ≤ C_H * (lpNorm F 2 μR + lpNorm Dw 2 μR)) ∧
      (∀ (R lam om s : ℝ) (g : Euclid3 → Vec3C),
        R₀ + 1 ≤ R → 0 ≤ lam → 0 ≤ om →
        let ΩR := truncatedDomain Ω R
        let μR := volume.restrict ΩR
        MemLp g 2 μR → MemLp g (ENNReal.ofReal (6 / 5)) μR →
        ∃ (v P_Δv : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C)
          (p π_st : Euclid3 → ℂ) (Dp Dπ_st : Euclid3 → Vec3C),
          IsDistributionalOseenResolventOn ΩR lam om s g v p ∧
          HasZeroDirichletTraceOn ΩR 2 v Dv ∧
          HasWeakSpatialHessVec ΩR v Dv D2v ∧
          HasWeakGradScalarOn ΩR p Dp ∧
          IsZeroMeanOn ΩR p ∧
          IsDirichletStokesResolventOn ΩR 2 0 (-P_Δv) v Dv D2v π_st Dπ_st ∧
          MemLp v 2 μR ∧ MemLp Dv 2 μR ∧ MemLp D2v 2 μR ∧
          MemLp p 2 μR ∧ MemLp Dp 2 μR ∧ MemLp P_Δv 2 μR ∧ MemLp Dπ_st 2 μR ∧
          (lpNorm Dv 2 μR ^ 2 +
            ∫ x in ΩR, (∑ j : Fin 3,
              (((Complex.I * (s : ℂ)) * v x j) * starRingEnd ℂ (v x j) +
                (om : ℂ) * (crossE1Vec3C (v x) j * starRingEnd ℂ (v x j)))).re =
            ∫ x in ΩR, (∑ j : Fin 3, g x j * starRingEnd ℂ (v x j)).re) ∧
          (lpNorm P_Δv 2 μR ^ 2 -
            (∫ x in ΩR, ∑ k : Fin 3, (∑ j : Fin 3,
              ((Complex.I * (s : ℂ)) * gradCol (Dv x) k j) *
                starRingEnd ℂ (gradCol (Dv x) k j)).re) =
            om * (∫ x in ΩR, (∑ j : Fin 3,
              rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (P_Δv x j)).re) -
            lam * (∫ x in ΩR, (∑ j : Fin 3,
              gradCol (Dv x) 0 j * starRingEnd ℂ (P_Δv x j)).re) -
            (∫ x in ΩR, (∑ j : Fin 3, g x j * starRingEnd ℂ (P_Δv x j)).re)) ∧
          |(∫ x in ΩR, (∑ j : Fin 3,
            rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (P_Δv x j)).re)| ≤
            C_rot * lpNorm Dv 2 μR * (lpNorm D2v 2 μR + lpNorm Dv 2 μR)) :=
  PaperLib.Analysis.StokesOseenExterior.heywood_invading_domain_stokes_coercivity_proved
    hΩ hR₀ hcompl

end ExteriorPDEMegatheorems

/-! ### Part B — Standard `@[megatheorem_corollary]` Corollaries -/

section ExteriorPDECorollaries

/-- On any connected exterior $C^{1,1}$ domain $\Omega \subset \mathbb{R}^3$ with $1 < q < 3$, any
pressure $(p, Dp) \in \mathrm{Y}^q(\Omega)$ with $Dp = 0$ almost everywhere on $\Omega$ vanishes
almost everywhere on $\Omega$, eliminating additive constants via $|\Omega| = \infty$. -/
theorem eq_zero_ae_of_memResolventPresSpace_of_grad_zero
    {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    {q : ℝ} (hq1 : 1 < q) (hq3 : q < 3)
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hp : MemResolventPresSpace Ω q p Dp)
    (hDp0 : Dp =ᵐ[volume.restrict Ω] 0) :
    p =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨C_S, _, hsob, _⟩ := (exterior_sobolev_and_helmholtz_stokes_uniqueness hΩ).1 q hq1 hq3
  obtain ⟨c, hpc_mem, hpc_le⟩ := hsob p Dp hp.1 hp.2.1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hDp_lp0 : lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω) = 0 :=
    (lpNorm_eq_zero hp.2.1 (ENNReal.ofReal_pos.mpr hq0).ne').mpr hDp0
  rw [hDp_lp0, mul_zero] at hpc_le
  have hr_pos : 0 < 3 * q / (3 - q) := div_pos (by linarith) (by linarith)
  have hpc_lp0 : lpNorm (fun x ↦ p x - c)
      (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) = 0 :=
    le_antisymm hpc_le lpNorm_nonneg
  have hr_ne0 : ENNReal.ofReal (3 * q / (3 - q)) ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hsub_ae : (fun x ↦ p x - c) =ᵐ[volume.restrict Ω] 0 :=
    (lpNorm_eq_zero hpc_mem.2.2 hr_ne0).mp hpc_lp0
  have hp_const : p =ᵐ[volume.restrict Ω] fun _ ↦ c :=
    hsub_ae.mono fun _ hx ↦ sub_eq_zero.mp hx
  have hc0 : c = 0 :=
    eq_zero_of_ae_eq_const_of_memLp_exterior (by omega) hΩ.isExteriorOpenSet hr_ne0
      ENNReal.ofReal_ne_top hp.2.2 hp_const
  exact hp_const.trans (EventuallyEq.of_eq (by ext; simp [hc0]))

/-- Full five-component velocity-and-pressure uniqueness for homogeneous pure-Stokes ($\lambda = 0$)
resolvent solutions $(v, p)$ on connected exterior $C^{1,1}$ domains $\Omega \subset \mathbb{R}^3$
when $(p, Dp) \in \mathrm{Y}^q(\Omega)$ ($1 < q < 3$, $1 \le r < \infty$, $\omega \ge 0$). -/
theorem pureStokesExteriorUniqueness_with_pressure_zero
    {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    {q r om s : ℝ} (hq1 : 1 < q) (hq3 : q < 3) (hr : 1 ≤ r) (hom : 0 ≤ om)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hpde : IsDistributionalOseenResolventOn Ω 0 om s 0 v p)
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v)
    (hp : MemResolventPresSpace Ω q p Dp)
    (hD2v : MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω))
    (hdrift : MemLp (fun x ↦ (Complex.I * (s : ℂ)) • v x +
      (om : ℂ) • rotationalDriftVal x (v x) (Dv x))
      (ENNReal.ofReal q) (volume.restrict Ω))
    (hv : MemLp v (ENNReal.ofReal r) (volume.restrict Ω)) :
    v =ᵐ[volume.restrict Ω] 0 ∧
      Dv =ᵐ[volume.restrict Ω] 0 ∧
      D2v =ᵐ[volume.restrict Ω] 0 ∧
      Dp =ᵐ[volume.restrict Ω] 0 ∧
      p =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨hv0, hDv0, hD2v0, hDp0⟩ :=
    (exterior_sobolev_and_helmholtz_stokes_uniqueness hΩ).2.2 q r om s v Dv D2v p Dp hq1 hr hom
      hpde htrace hhess hp.1 hD2v hdrift hp.2.1 hv
  exact ⟨hv0, hDv0, hD2v0, hDp0,
    eq_zero_ae_of_memResolventPresSpace_of_grad_zero hΩ hq1 hq3 hp hDp0⟩

/-- Specialization of bounded truncated-domain Dirichlet Stokes resolvent regularity and
$L^{q_0} \to W^{2,q}$ elliptic bootstrap to connected exterior $C^3$ domains via
$C^3 \implies C^{1,1}$. -/
theorem c3_exterior_truncated_stokes_regularity
    {Ω : Set Euclid3} {R q : ℝ} (hΩ : IsExteriorCkHolderDomain 3 0 Ω)
    (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    ∃ C_ADN : ℝ, 0 < C_ADN ∧
      (∀ (s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
          (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
        IsZeroMeanOn ΩR pi →
        MemLp F (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp u (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp Du (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp D2u (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp pi (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp Dpi (ENNReal.ofReal q) (volume.restrict ΩR) →
        |s| * lpNorm u (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm u (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm Du (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm D2u (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm pi (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm Dpi (ENNReal.ofReal q) (volume.restrict ΩR) ≤
          C_ADN * lpNorm F (ENNReal.ofReal q) (volume.restrict ΩR)) ∧
      (∀ (q₀ s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
          (D2u : Euclid3 → Hess3C) (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        1 < q₀ →
        IsDirichletStokesResolventOn ΩR q₀ s F u Du D2u pi Dpi →
        IsZeroMeanOn ΩR pi →
        MemLp u (ENNReal.ofReal q₀) (volume.restrict ΩR) →
        MemLp D2u (ENNReal.ofReal q₀) (volume.restrict ΩR) →
        MemLp Dpi (ENNReal.ofReal q₀) (volume.restrict ΩR) →
        MemLp F (ENNReal.ofReal q) (volume.restrict ΩR) →
        HasZeroDirichletTraceOn ΩR q u Du ∧
        MemLp u (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp Du (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp D2u (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp pi (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp Dpi (ENNReal.ofReal q) (volume.restrict ΩR)) :=
  bounded_truncated_stokes_resolvent_regularity (isExteriorCkHolderDomain_to_c11_of_c3 hΩ) hR
    hcompl hq

/-- **Unconditional $R$-Uniform and $s$-Uniform Invading-Domain Rotating Oseen $L^6 \cap H^2$
Estimates**: from `heywood_invading_domain_stokes_coercivity`, pointwise skew-symmetry of $i s$
and $e_1 \times v$, Hölder's inequality at $(6/5, 6)$ and $(2, 2)$, and Young's inequality yield an
$R$-independent and $(s, \lambda, \omega)$-independent energy constant $C_E > 0$ together with, for
each $\lambda, \omega \ge 0$, an $R$-independent and $s$-independent $H^2$ constant $C_2 > 0$ such
that on every invading domain $\Omega_R$ ($R \ge R_0 + 1$):
$\|v\|_{L^6(\Omega_R)} + \|Dv\|_{L^2(\Omega_R)} \le C_E \|g\|_{L^{6/5}(\Omega_R)}$ and
$\|v\|_{L^6(\Omega_R)} + \|Dv\|_{L^2(\Omega_R)} + \|D^2 v\|_{L^2(\Omega_R)} \le C_2
(\|g\|_{L^{6/5}(\Omega_R)} + \|g\|_{L^2(\Omega_R)})$. -/
theorem invadingDomain_oseen_uniform_h2_estimate
    {Ω : Set Euclid3} {R₀ : ℝ} (hΩ3 : IsExteriorCkHolderDomain 3 0 Ω)
    (hR₀ : 0 < R₀) (hcompl : Ωᶜ ⊆ ball 0 R₀) :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ (lam om : ℝ), 0 ≤ lam → 0 ≤ om →
        ∃ C₂ : ℝ, 0 < C₂ ∧
          ∀ (R s : ℝ) (g : Euclid3 → Vec3C),
            R₀ + 1 ≤ R →
            let ΩR := truncatedDomain Ω R
            let μR := volume.restrict ΩR
            MemLp g 2 μR → MemLp g (ENNReal.ofReal (6 / 5)) μR →
            ∃ (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C)
              (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C),
              IsDistributionalOseenResolventOn ΩR lam om s g v p ∧
              HasZeroDirichletTraceOn ΩR 2 v Dv ∧
              HasWeakSpatialHessVec ΩR v Dv D2v ∧
              HasWeakGradScalarOn ΩR p Dp ∧
              IsZeroMeanOn ΩR p ∧
              MemLp v (ENNReal.ofReal 6) μR ∧ MemLp v 2 μR ∧ MemLp Dv 2 μR ∧
              MemLp D2v 2 μR ∧ MemLp p 2 μR ∧ MemLp Dp 2 μR ∧
              lpNorm v (ENNReal.ofReal 6) μR + lpNorm Dv 2 μR ≤
                C_E * lpNorm g (ENNReal.ofReal (6 / 5)) μR ∧
              lpNorm v (ENNReal.ofReal 6) μR + lpNorm Dv 2 μR + lpNorm D2v 2 μR ≤
                C₂ * (lpNorm g (ENNReal.ofReal (6 / 5)) μR + lpNorm g 2 μR) := by
  obtain ⟨C_H, C_Sob, C_rot, hCH, hCSob, hCrot, hsob, hcoer, hgal⟩ :=
    heywood_invading_domain_stokes_coercivity hΩ3 hR₀ hcompl
  set C_E : ℝ := C_Sob ^ 2 + C_Sob
  have hCE_pos : 0 < C_E := by positivity
  refine ⟨C_E, hCE_pos, fun lam om hlam hom ↦ ?_⟩
  set K₁ : ℝ := (om * C_rot * C_H + lam) ^ 2 + om * C_rot * (C_H + 1) + 1
  set C₂ : ℝ := C_E + C_H * ((K₁ + 1) * C_Sob + 2)
  have hC₂_pos : 0 < C₂ := by dsimp [C₂, K₁]; positivity
  refine ⟨C₂, hC₂_pos, fun R s g hR hg2 hg65 ↦ ?_⟩
  set ΩR := truncatedDomain Ω R
  set μR := volume.restrict ΩR
  obtain ⟨v, P_Δv, Dv, D2v, p, π_st, Dp, Dπ_st, hpde, htrace, hhess, hgradp, hpmean, hstokes,
    hv2, hDv2, hD2v2, hp2, hDp2, hP2, hDπ2, hid1, hid2, hcomm⟩ :=
    hgal R lam om s g hR hlam hom hg2 hg65
  obtain ⟨hv6, hv6_le⟩ := hsob R v Dv hR htrace hDv2
  have hid1_zero : ∫ x in ΩR, (∑ j : Fin 3,
      (((Complex.I * (s : ℂ)) * v x j) * starRingEnd ℂ (v x j) +
        (om : ℂ) * (crossE1Vec3C (v x) j * starRingEnd ℂ (v x j)))).re = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.zero_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, re_dot_imag_resolvent_self s (v x),
      re_dot_crossE1Vec3C_self (v x)]
    ring
  rw [hid1_zero, add_zero] at hid1
  have hgv_le : ∫ x in ΩR, (∑ j : Fin 3, g x j * starRingEnd ℂ (v x j)).re ≤
      lpNorm g (ENNReal.ofReal (6 / 5)) μR * lpNorm v (ENNReal.ofReal 6) μR :=
    (le_abs_self _).trans
      (abs_integral_re_dot_conj_le (by norm_num) (by norm_num) (by norm_num) hg65 hv6)
  have hDv_bound : lpNorm Dv 2 μR ≤ C_Sob * lpNorm g (ENNReal.ofReal (6 / 5)) μR := by
    have h1 : lpNorm Dv 2 μR ^ 2 ≤
        lpNorm g (ENNReal.ofReal (6 / 5)) μR * (C_Sob * lpNorm Dv 2 μR) :=
      (hid1.le.trans hgv_le).trans (mul_le_mul_of_nonneg_left hv6_le lpNorm_nonneg)
    by_cases h0 : lpNorm Dv 2 μR = 0
    · rw [h0]; exact mul_nonneg hCSob.le lpNorm_nonneg
    · have hpos : 0 < lpNorm Dv 2 μR := lt_of_le_of_ne lpNorm_nonneg (Ne.symm h0)
      nlinarith
  have henergy : lpNorm v (ENNReal.ofReal 6) μR + lpNorm Dv 2 μR ≤
      C_E * lpNorm g (ENNReal.ofReal (6 / 5)) μR := by
    have hv6_bound : lpNorm v (ENNReal.ofReal 6) μR ≤
        C_Sob ^ 2 * lpNorm g (ENNReal.ofReal (6 / 5)) μR :=
      (hv6_le.trans (mul_le_mul_of_nonneg_left hDv_bound hCSob.le)).trans_eq (by ring)
    dsimp [C_E]; linarith
  have hid2_zero : ∫ x in ΩR, ∑ k : Fin 3, (∑ j : Fin 3,
      ((Complex.I * (s : ℂ)) * gradCol (Dv x) k j) *
        starRingEnd ℂ (gradCol (Dv x) k j)).re = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun x ↦
      Finset.sum_eq_zero fun k _ ↦ re_dot_imag_resolvent_self s (gradCol (Dv x) k))
  rw [hid2_zero, sub_zero] at hid2
  have hD2v_coer : lpNorm D2v 2 μR ≤ C_H * (lpNorm P_Δv 2 μR + lpNorm Dv 2 μR) := by
    have hc1 := hcoer R (-P_Δv) v Dv D2v π_st Dπ_st hR hstokes hP2.neg hDv2 hD2v2 hDπ2
    rw [lpNorm_neg] at hc1
    have hnn : 0 ≤ lpNorm Dπ_st 2 μR := lpNorm_nonneg
    linarith
  have h2_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hcol_mem : MemLp (fun x ↦ gradCol (Dv x) 0) (ENNReal.ofReal 2) μR := by
    rw [h2_eq]
    exact hDv2.norm.mono'
      ((continuous_gradCol 0).comp_aestronglyMeasurable hDv2.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ norm_gradCol_le (Dv x) 0)
  have hcol_norm :
      lpNorm (fun x ↦ gradCol (Dv x) 0) (ENNReal.ofReal 2) μR ≤ lpNorm Dv 2 μR := by
    have hm := ENNReal.toReal_mono hDv2.eLpNorm_ne_top
      (eLpNorm_mono_ae ((continuous_gradCol 0).comp_aestronglyMeasurable hDv2.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ norm_gradCol_le (Dv x) 0))
    simpa [lpNorm, h2_eq] using hm
  have hP2' : MemLp P_Δv (ENNReal.ofReal 2) μR := by rwa [h2_eq]
  have hg2' : MemLp g (ENNReal.ofReal 2) μR := by rwa [h2_eq]
  have hconv_cs :
      |∫ x in ΩR, (∑ j : Fin 3, gradCol (Dv x) 0 j * starRingEnd ℂ (P_Δv x j)).re| ≤
      lpNorm Dv 2 μR * lpNorm P_Δv 2 μR := by
    have h1 := abs_integral_re_dot_conj_le two_pos two_pos (by norm_num) hcol_mem hP2'
    rw [h2_eq] at h1 hcol_norm
    exact h1.trans (mul_le_mul_of_nonneg_right hcol_norm lpNorm_nonneg)
  have hg_cs : |∫ x in ΩR, (∑ j : Fin 3, g x j * starRingEnd ℂ (P_Δv x j)).re| ≤
      lpNorm g 2 μR * lpNorm P_Δv 2 μR := by
    simpa [h2_eq] using abs_integral_re_dot_conj_le two_pos two_pos (by norm_num) hg2' hP2'
  have hX_sq : lpNorm P_Δv 2 μR ^ 2 ≤
      om * (C_rot * lpNorm Dv 2 μR * (C_H * (lpNorm P_Δv 2 μR + lpNorm Dv 2 μR) +
        lpNorm Dv 2 μR)) +
      lam * (lpNorm Dv 2 μR * lpNorm P_Δv 2 μR) +
      lpNorm g 2 μR * lpNorm P_Δv 2 μR := by
    have hr1 : ∫ x in ΩR, (∑ j : Fin 3,
        rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (P_Δv x j)).re ≤
        C_rot * lpNorm Dv 2 μR *
          (C_H * (lpNorm P_Δv 2 μR + lpNorm Dv 2 μR) + lpNorm Dv 2 μR) :=
      ((le_abs_self _).trans hcomm).trans
        (mul_le_mul_of_nonneg_left (add_le_add hD2v_coer le_rfl)
          (mul_nonneg hCrot.le lpNorm_nonneg))
    have hr2 := (neg_le_abs _).trans hconv_cs
    have hr3 := (neg_le_abs _).trans hg_cs
    have hm1 := mul_le_mul_of_nonneg_left hr1 hom
    have hm2 := mul_le_mul_of_nonneg_left hr2 hlam
    rw [mul_neg] at hm2
    linarith [hid2]
  have hD2v_bound : lpNorm D2v 2 μR ≤
      C_H * ((K₁ + 1) * C_Sob + 2) *
        (lpNorm g (ENNReal.ofReal (6 / 5)) μR + lpNorm g 2 μR) :=
    hD2v_coer.trans (young_oseen_proj_bound lpNorm_nonneg lpNorm_nonneg lpNorm_nonneg
      hom hCrot.le hCH.le hCSob.le hDv_bound hX_sq)
  refine ⟨v, Dv, D2v, p, Dp, hpde, htrace, hhess, hgradp, hpmean,
    hv6, hv2, hDv2, hD2v2, hp2, hDp2, henergy, ?_⟩
  have hce_g2 : 0 ≤ C_E * lpNorm g 2 μR := mul_nonneg hCE_pos.le lpNorm_nonneg
  dsimp [C₂]
  linarith

/-- Every connected exterior $C^3$ domain $\Omega \subset \mathbb{R}^3$ inherits both
$s$-uniform $L^q(\Omega_R)$ Dirichlet Stokes regularity (via $C^3 \implies C^{1,1}$) and
$R$-uniform invading-domain Stokes coercivity together with $R$- and $s$-uniform $L^6 \cap H^2$
rotating Oseen resolvent bounds. -/
@[megatheorem_corollary]
theorem c3_exterior_truncated_stokes_and_heywood
    {Ω : Set Euclid3} (hΩ3 : IsExteriorCkHolderDomain 3 0 Ω) :
    (∀ (R q : ℝ), 0 < R → Ωᶜ ⊆ ball 0 R → 1 < q →
      let ΩR := truncatedDomain Ω R
      let μ := volume.restrict ΩR
      ∃ C_ADN : ℝ, 0 < C_ADN ∧
        ∀ (s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
            (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
          IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
          IsZeroMeanOn ΩR pi →
          MemLp F (ENNReal.ofReal q) μ →
          MemLp u (ENNReal.ofReal q) μ →
          MemLp Du (ENNReal.ofReal q) μ →
          MemLp D2u (ENNReal.ofReal q) μ →
          MemLp pi (ENNReal.ofReal q) μ →
          MemLp Dpi (ENNReal.ofReal q) μ →
          |s| * lpNorm u (ENNReal.ofReal q) μ +
            lpNorm u (ENNReal.ofReal q) μ +
            lpNorm Du (ENNReal.ofReal q) μ +
            lpNorm D2u (ENNReal.ofReal q) μ +
            lpNorm pi (ENNReal.ofReal q) μ +
            lpNorm Dpi (ENNReal.ofReal q) μ ≤
            C_ADN * lpNorm F (ENNReal.ofReal q) μ) ∧
    (∀ R₀ : ℝ, 0 < R₀ → Ωᶜ ⊆ ball 0 R₀ →
      ∃ C_H C_E : ℝ, 0 < C_H ∧ 0 < C_E ∧
        (∀ (R : ℝ) (F w : Euclid3 → Vec3C) (Dw : Euclid3 → Mat3C) (D2w : Euclid3 → Hess3C)
            (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
          R₀ + 1 ≤ R →
          let ΩR := truncatedDomain Ω R
          IsDirichletStokesResolventOn ΩR 2 0 F w Dw D2w pi Dpi →
          MemLp F 2 (volume.restrict ΩR) →
          MemLp Dw 2 (volume.restrict ΩR) →
          MemLp D2w 2 (volume.restrict ΩR) →
          MemLp Dpi 2 (volume.restrict ΩR) →
          lpNorm D2w 2 (volume.restrict ΩR) + lpNorm Dpi 2 (volume.restrict ΩR) ≤
            C_H * (lpNorm F 2 (volume.restrict ΩR) + lpNorm Dw 2 (volume.restrict ΩR))) ∧
        (∀ (lam om : ℝ), 0 ≤ lam → 0 ≤ om →
          ∃ C₂ : ℝ, 0 < C₂ ∧
            ∀ (R s : ℝ) (g : Euclid3 → Vec3C),
              R₀ + 1 ≤ R →
              let ΩR := truncatedDomain Ω R
              let μR := volume.restrict ΩR
              MemLp g 2 μR → MemLp g (ENNReal.ofReal (6 / 5)) μR →
              ∃ (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C)
                (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C),
                IsDistributionalOseenResolventOn ΩR lam om s g v p ∧
                HasZeroDirichletTraceOn ΩR 2 v Dv ∧
                HasWeakSpatialHessVec ΩR v Dv D2v ∧
                HasWeakGradScalarOn ΩR p Dp ∧
                IsZeroMeanOn ΩR p ∧
                MemLp v (ENNReal.ofReal 6) μR ∧ MemLp v 2 μR ∧ MemLp Dv 2 μR ∧
                MemLp D2v 2 μR ∧ MemLp p 2 μR ∧ MemLp Dp 2 μR ∧
                lpNorm v (ENNReal.ofReal 6) μR + lpNorm Dv 2 μR ≤
                  C_E * lpNorm g (ENNReal.ofReal (6 / 5)) μR ∧
                lpNorm v (ENNReal.ofReal 6) μR + lpNorm Dv 2 μR + lpNorm D2v 2 μR ≤
                  C₂ * (lpNorm g (ENNReal.ofReal (6 / 5)) μR + lpNorm g 2 μR))) := by
  refine ⟨fun R q hR hcompl hq ↦ ?_, fun R₀ hR₀ hcompl ↦ ?_⟩
  · obtain ⟨C_ADN, hC, hreg, _⟩ := c3_exterior_truncated_stokes_regularity hΩ3 hR hcompl hq
    exact ⟨C_ADN, hC, hreg⟩
  · obtain ⟨C_H, _, _, hCH, _, _, _, hcoer, _⟩ :=
      heywood_invading_domain_stokes_coercivity hΩ3 hR₀ hcompl
    obtain ⟨C_E, hCE, hest⟩ := invadingDomain_oseen_uniform_h2_estimate hΩ3 hR₀ hcompl
    exact ⟨C_H, C_E, hCH, hCE, hcoer, hest⟩

/-- Structural corollary of Bogovskii annular divergence lifting: on any spherical shell
$A = \{x \in \mathbb{R}^3 : R_1 < \|x\| < R_2\}$ ($0 < R_1 < R_2$, $q > 1$), the linear Bogovskii
right-inverse $B$ satisfies $B(0) = 0$ identically (and hence $B(0) = 0$ almost everywhere on $A$)
by linearity $B(0 \cdot 0 + 0 \cdot 0) = 0$, while solving $\mathrm{div}(DB(h)) = h$ with
$W_0^{1,q}(A)^3$ bounds on all zero-mean $h \in L^q(A)$. -/
theorem bogovskii_zero_data_ae_zero {R₁ R₂ q : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hq : 1 < q) :
    let A := sphericalShell 3 R₁ R₂
    ∃ (C₁ : ℝ) (B : (Euclid3 → ℂ) → Euclid3 → Vec3C),
      0 < C₁ ∧
      B 0 = 0 ∧
      B 0 =ᵐ[volume.restrict A] 0 ∧
      ∀ h : Euclid3 → ℂ, IsZeroMeanOn A h →
        MemLp h (ENNReal.ofReal q) (volume.restrict A) →
        (∀ x ∉ A, B h x = 0) ∧
        ∃ DBh : Euclid3 → Mat3C,
          HasZeroDirichletTraceOn A q (B h) DBh ∧
          (∀ᵐ x ∂(volume.restrict A), divOfGrad (DBh x) = h x) ∧
          lpNorm (B h) (ENNReal.ofReal q) (volume.restrict A) +
            lpNorm DBh (ENNReal.ofReal q) (volume.restrict A) ≤
            C₁ * lpNorm h (ENNReal.ofReal q) (volume.restrict A) := by
  obtain ⟨C₁, _, B, hC₁, _, hlin, hlift, _, _⟩ :=
    bogovskii_annular_divergence_lift hR₁ hR₁₂ hq
  have hB0 : B 0 = 0 := by
    have h0 := hlin 0 0 0 0 (isZeroMeanOn_zero (sphericalShell 3 R₁ R₂))
      (isZeroMeanOn_zero (sphericalShell 3 R₁ R₂)) MemLp.zero MemLp.zero
    simpa only [zero_smul, add_zero] using h0
  refine ⟨C₁, B, hC₁, hB0, EventuallyEq.of_eq hB0, fun h hzm hmem ↦ ?_⟩
  obtain ⟨hsupp, DBh, htr, hdiv, _, _, hbd, _⟩ := hlift h hzm hmem
  exact ⟨hsupp, DBh, htr, hdiv, hbd⟩

end ExteriorPDECorollaries

end TauCeti.PDE
