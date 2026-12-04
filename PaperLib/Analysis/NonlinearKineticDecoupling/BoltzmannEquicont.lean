module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollisionBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bundled Damped Boltzmann Approximations and Weak Time Equicontinuity

Packages the regularized approximation sequence from `exists_damped_boltzmann_approx_seq` into
`DampedApproxSeq`, carrying strictly monotone truncation indices, exact conservation laws, exact
$H$-identity, uniform $L^1$/Galilean/$L \log L$/dissipation/collision-frequency/renormalized-gain
bounds, and uniform weak time equicontinuity on $[0, \infty)$.

## Main declarations

- Bundled approximation sequence: `MeasureTheory.DampedApproxSeq`,
  `MeasureTheory.DampedApproxSeq.subseq` (with `@[simp]` projections `subseq_idx`, `subseq_f`,
  `subseq_C₀`, `subseq_cLog`, `subseq_cD`).
- Time-slice integrability & moment bounds: `MeasureTheory.DampedApproxSeq.nonneg`,
  `MeasureTheory.DampedApproxSeq.integrable_slice`,
  `MeasureTheory.DampedApproxSeq.integrable_vel_moment`,
  `MeasureTheory.DampedApproxSeq.integral_slice_le`,
  `MeasureTheory.DampedApproxSeq.integral_vel_moment_le`.
- Renormalization & construction: `MeasureTheory.integral_sub_boltzmannGamma_le`,
  `MeasureTheory.exists_dampedApproxSeq`, `MeasureTheory.nonempty_dampedApproxSeq_unitBall`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ContDiff

namespace MeasureTheory

/-! ### Section 2: Bundled Damped Approximation Sequence and Weak Time Equicontinuity -/

section DampedApproxBundle

/-- Bundled sequence of strictly positive damped Boltzmann approximations with strictly increasing
truncation indices `idx`, exact conservation laws, exact $H$-identity, uniform moment/$L \log L$/
dissipation/collision-frequency/renormalized-gain bounds, and uniform weak time equicontinuity. -/
structure DampedApproxSeq {d : ℕ}
    (B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) where
  /-- Strictly increasing truncation/damping index sequence. -/
  idx : ℕ → ℕ
  /-- Strict monotonicity of the truncation index sequence. -/
  idx_mono : StrictMono idx
  /-- Regularized damped Boltzmann solutions $f_n(t, x, v)$. -/
  f : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Uniform bound on $\iint (1 + \|x - t v\|^2 + \|v\|^2) f_n(t)\,dx\,dv$. -/
  C₀ : ℝ
  /-- Uniform bound on $\iint f_n(t) |\log f_n(t)|\,dx\,dv$. -/
  cLog : ℝ
  /-- Uniform bound on $\int_0^t \int D_n(f_n(s, x))\,dx\,ds$. -/
  cD : ℝ
  /-- Nonnegativity of the uniform Galilean moment bound `C₀`. -/
  hC₀ : 0 ≤ C₀
  /-- Nonnegativity of the uniform $L \log L$ entropy bound `cLog`. -/
  hcLog : 0 ≤ cLog
  /-- Nonnegativity of the uniform cumulative dissipation bound `cD`. -/
  hcD : 0 ≤ cD
  /-- Joint measurability of $(t, x, v) \mapsto f_n(t, x, v)$ for every $n$. -/
  meas : ∀ n, Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    f n q.1 q.2.1 q.2.2)
  /-- Strict positivity $f_n(t, x, v) > 0$ for every $n$, $t \ge 0$, and $(x, v)$. -/
  pos : ∀ n, ∀ t ≥ 0, ∀ x v, 0 < f n t x v
  /-- Strong $L^1(\mathbb{R}^{2d})$ convergence of the initial approximations $f_n(0)$ to $f_0$. -/
  init_L1 : Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    |f n 0 p.1 p.2 - f₀ p.1 p.2|) atTop (𝓝 0)
  /-- Convergence of initial total mass $\iint f_n(0)\,dx\,dv$ to $\iint f_0\,dx\,dv$. -/
  init_mass : Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    f n 0 p.1 p.2) atTop
    (𝓝 (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f₀ p.1 p.2))
  /-- Convergence of initial momentum $\iint f_n(0)\,v\,dx\,dv$ to $\iint f_0\,v\,dx\,dv$. -/
  init_mom : Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    f n 0 p.1 p.2 • p.2) atTop
    (𝓝 (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f₀ p.1 p.2 • p.2))
  /-- Convergence of initial second moments $\iint (\|x\|^2 + \|v\|^2) f_n(0)\,dx\,dv$. -/
  init_gal : Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f n 0 p.1 p.2) atTop
    (𝓝 (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2))
  /-- Convergence of the initial Boltzmann $H$-functionals $H(f_n(0))$ to $H(f_0)$. -/
  init_H : Tendsto (fun n ↦ phaseBoltzmannHFunctional (f n 0)) atTop
    (𝓝 (phaseBoltzmannHFunctional f₀))
  /-- Mild damped Boltzmann integral equation along every free-streaming characteristic. -/
  mild : ∀ n x v, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
    IntervalIntegrable (fun s ↦
      dampedCollisionOp B (idx n) (f n s (x + s • v)) v) volume t₁ t₂ ∧
    f n t₂ (x + t₂ • v) v = f n t₁ (x + t₁ • v) v +
      ∫ s in t₁..t₂, dampedCollisionOp B (idx n) (f n s (x + s • v)) v
  /-- Integrability of $(1 + \|x - t v\|^2 + \|v\|^2) f_n(t, x, v)$ for $t \ge 0$. -/
  gal_int : ∀ n, ∀ t ≥ 0,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f n t p.1 p.2) volume
  /-- Weighted spacetime integrability of the damped collision operator on
  $(0, t] \times \mathbb{R}^{2d}$. -/
  Q_int : ∀ n, ∀ t ≥ 0,
    IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) *
        |dampedCollisionOp B (idx n) (f n q.1 q.2.1) q.2.2|) (Set.Ioc 0 t ×ˢ Set.univ) volume
  /-- Exact conservation of total mass $\iint f_n(t)\,dx\,dv = \iint f_n(0)\,dx\,dv$. -/
  mass_eq : ∀ n, ∀ t ≥ 0,
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f n t p.1 p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f n 0 p.1 p.2
  /-- Exact conservation of total momentum $\iint f_n(t)\,v\,dx\,dv = \iint f_n(0)\,v\,dx\,dv$. -/
  mom_eq : ∀ n, ∀ t ≥ 0,
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f n t p.1 p.2 • p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f n 0 p.1 p.2 • p.2
  /-- Exact conservation of kinetic energy $\iint \|v\|^2 f_n(t)\,dx\,dv$. -/
  kin_eq : ∀ n, ∀ t ≥ 0,
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * f n t p.1 p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * f n 0 p.1 p.2
  /-- Exact conservation of the Galilean second moment $\iint (\|x - t v\|^2 + \|v\|^2) f_n(t)$. -/
  gal_eq : ∀ n, ∀ t ≥ 0,
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f n t p.1 p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f n 0 p.1 p.2
  /-- Integrability of the Boltzmann entropy density $f_n(t) \log f_n(t)$ for $t \ge 0$. -/
  H_int : ∀ n, ∀ t ≥ 0,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f n t p.1 p.2 * Real.log (f n t p.1 p.2)) volume
  /-- Integrability of the damped entropy-dissipation integrand in $(v, v_*, \omega)$. -/
  diss_integrand_int : ∀ n, ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
    Integrable (dampedEntropyDissipationIntegrand B (idx n) (f n t x))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))
  /-- Spacetime integrability of the damped entropy dissipation on $(0, t] \times \mathbb{R}^d$. -/
  diss_intOn : ∀ n, ∀ t ≥ 0,
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      dampedEntropyDissipation B (idx n) (f n q.1 q.2)) (Set.Ioc 0 t ×ˢ Set.univ) volume
  /-- Exact damped Boltzmann $H$-identity for every $n$ and $t \ge 0$. -/
  H_eq : ∀ n, ∀ t ≥ 0,
    phaseBoltzmannHFunctional (f n t) +
      (∫ s in Set.Ioc (0 : ℝ) t, ∫ x : EuclideanSpace ℝ (Fin d),
        dampedEntropyDissipation B (idx n) (f n s x)) =
      phaseBoltzmannHFunctional (f n 0)
  /-- Strong $L^1(\mathbb{R}^{2d})$ continuity of $t \mapsto f_n(t)$ on $[0, \infty)$. -/
  cont_L1 : ∀ n, ∀ t ≥ 0, Tendsto (fun s : ℝ ↦
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      |f n s p.1 p.2 - f n t p.1 p.2|) (𝓝[Set.Ici 0] t) (𝓝 0)
  /-- Uniform bound $\iint (1 + \|x - t v\|^2 + \|v\|^2) f_n(t)\,dx\,dv \le C_0$. -/
  moment_le : ∀ n, ∀ t ≥ 0,
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f n t p.1 p.2) ≤ C₀
  /-- Integrability of $f_n(t) |\log f_n(t)|$ for every $n$ and $t \ge 0$. -/
  llogl_int : ∀ n, ∀ t ≥ 0,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f n t p.1 p.2 * |Real.log (f n t p.1 p.2)|) volume
  /-- Uniform $L \log L$ bound $\iint f_n(t) |\log f_n(t)|\,dx\,dv \le c_{\mathrm{log}}$. -/
  llogl_le : ∀ n, ∀ t ≥ 0,
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      f n t p.1 p.2 * |Real.log (f n t p.1 p.2)|) ≤ cLog
  /-- Uniform bound $\int_0^t \int D_{\mathrm{idx}(n)}(f_n(s, x))\,dx\,ds \le c_D$. -/
  dissip_le : ∀ n, ∀ t ≥ 0,
    (∫ s in Set.Ioc (0 : ℝ) t, ∫ x : EuclideanSpace ℝ (Fin d),
      dampedEntropyDissipation B (idx n) (f n s x)) ≤ cD
  /-- Uniform local-in-velocity spacetime bound on `boltzmannLossFreq` over $\overline{B}(0, R)$. -/
  lossFreq_ball : ∀ R : ℝ, 0 < R → ∃ C_L : ℝ, 0 ≤ C_L ∧
    ∀ n, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          boltzmannLossFreq B (f n q.1 q.2.1) q.2.2)
        (Set.Ioc s t ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R)) volume ∧
      (∫ q in Set.Ioc s t ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R),
          boltzmannLossFreq B (f n q.1 q.2.1) q.2.2) ≤ C_L * (t - s)
  /-- Uniform local-in-velocity spacetime bound on the renormalized damped gain operator. -/
  gainDiv_ball : ∀ R : ℝ, 0 < R → ∃ C_A : ℝ, 0 ≤ C_A ∧
    ∀ K : ℝ, 1 < K → ∀ δ : ℝ, 0 < δ → ∀ n, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          dampedCollisionGainOp B (idx n) (f n q.1 q.2.1) q.2.2 /
            (1 + δ * f n q.1 q.2.1 q.2.2))
        (Set.Ioc s t ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R)) volume ∧
      (∫ q in Set.Ioc s t ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R),
          dampedCollisionGainOp B (idx n) (f n q.1 q.2.1) q.2.2 /
            (1 + δ * f n q.1 q.2.1 q.2.2)) ≤
        (K / δ) * (C_A * C₀ * (t - s)) + 4 * (Real.log K)⁻¹ * cD
  /-- Uniform weak time equicontinuity on $[0, \infty)$ against every compactly supported $C^1$
  test function. -/
  equicont : ∀ φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ n, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → |t₁ - t₂| < η →
        |(∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f n t₂ p.1 p.2 * φ p) -
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f n t₁ p.1 p.2 * φ p)| < ε

/-- Passing to any strictly monotone subsequence preserves `DampedApproxSeq`. -/
def DampedApproxSeq.subseq {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    DampedApproxSeq B f₀ where
  idx := S.idx ∘ φ
  idx_mono := S.idx_mono.comp hφ
  f := fun n ↦ S.f (φ n)
  C₀ := S.C₀
  cLog := S.cLog
  cD := S.cD
  hC₀ := S.hC₀
  hcLog := S.hcLog
  hcD := S.hcD
  meas := fun n ↦ S.meas (φ n)
  pos := fun n ↦ S.pos (φ n)
  init_L1 := S.init_L1.comp hφ.tendsto_atTop
  init_mass := S.init_mass.comp hφ.tendsto_atTop
  init_mom := S.init_mom.comp hφ.tendsto_atTop
  init_gal := S.init_gal.comp hφ.tendsto_atTop
  init_H := S.init_H.comp hφ.tendsto_atTop
  mild := fun n ↦ S.mild (φ n)
  gal_int := fun n ↦ S.gal_int (φ n)
  Q_int := fun n ↦ S.Q_int (φ n)
  mass_eq := fun n ↦ S.mass_eq (φ n)
  mom_eq := fun n ↦ S.mom_eq (φ n)
  kin_eq := fun n ↦ S.kin_eq (φ n)
  gal_eq := fun n ↦ S.gal_eq (φ n)
  H_int := fun n ↦ S.H_int (φ n)
  diss_integrand_int := fun n ↦ S.diss_integrand_int (φ n)
  diss_intOn := fun n ↦ S.diss_intOn (φ n)
  H_eq := fun n ↦ S.H_eq (φ n)
  cont_L1 := fun n ↦ S.cont_L1 (φ n)
  moment_le := fun n ↦ S.moment_le (φ n)
  llogl_int := fun n ↦ S.llogl_int (φ n)
  llogl_le := fun n ↦ S.llogl_le (φ n)
  dissip_le := fun n ↦ S.dissip_le (φ n)
  lossFreq_ball := fun R hR ↦ by
    obtain ⟨C_L, hCL, h⟩ := S.lossFreq_ball R hR
    exact ⟨C_L, hCL, fun n ↦ h (φ n)⟩
  gainDiv_ball := fun R hR ↦ by
    obtain ⟨C_A, hCA, h⟩ := S.gainDiv_ball R hR
    exact ⟨C_A, hCA, fun K hK δ hδ n ↦ h K hK δ hδ (φ n)⟩
  equicont := fun ψ hψ1 hψ2 ε hε ↦ by
    obtain ⟨η, hη, h⟩ := S.equicont ψ hψ1 hψ2 ε hε
    exact ⟨η, hη, fun n ↦ h (φ n)⟩

/-- Index sequence projection of `DampedApproxSeq.subseq`. -/
@[simp] lemma DampedApproxSeq.subseq_idx {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) (n : ℕ) :
    (S.subseq hφ).idx n = S.idx (φ n) := rfl

/-- Density sequence projection of `DampedApproxSeq.subseq`. -/
@[simp] lemma DampedApproxSeq.subseq_f {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (n : ℕ) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    (S.subseq hφ).f n t x v = S.f (φ n) t x v := rfl

/-- Uniform moment bound projection of `DampedApproxSeq.subseq`. -/
@[simp] lemma DampedApproxSeq.subseq_C₀ {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (S.subseq hφ).C₀ = S.C₀ := rfl

/-- Uniform $L \log L$ bound projection of `DampedApproxSeq.subseq`. -/
@[simp] lemma DampedApproxSeq.subseq_cLog {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (S.subseq hφ).cLog = S.cLog := rfl

/-- Uniform dissipation bound projection of `DampedApproxSeq.subseq`. -/
@[simp] lemma DampedApproxSeq.subseq_cD {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (S.subseq hφ).cD = S.cD := rfl

/-- Pointwise nonnegativity of each damped approximation $f_n(t, x, v)$ for $t \ge 0$. -/
lemma DampedApproxSeq.nonneg {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (x v : EuclideanSpace ℝ (Fin d)) : 0 ≤ S.f n t x v :=
  (S.pos n t ht x v).le

/-- Phase-space integrability of the time slice $(x, v) \mapsto f_n(t, x, v)$ for $t \ge 0$. -/
lemma DampedApproxSeq.integrable_slice {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      S.f n t p.1 p.2) volume :=
  (S.gal_int n t ht).mono'
    ((S.meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (S.nonneg n ht p.1 p.2)]
      nlinarith [sq_nonneg ‖p.1 - t • p.2‖, sq_nonneg ‖p.2‖, S.nonneg n ht p.1 p.2])

/-- Phase-space integrability of the velocity moment $(1 + \|v\|^2) f_n(t, x, v)$ for $t \ge 0$. -/
lemma DampedApproxSeq.integrable_vel_moment {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.2‖ ^ 2) * S.f n t p.1 p.2) volume :=
  (S.gal_int n t ht).mono'
    (((measurable_const.add (continuous_norm.measurable.comp measurable_snd |>.pow_const 2)).mul
      ((S.meas n).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (S.nonneg n ht p.1 p.2))]
      nlinarith [sq_nonneg ‖p.1 - t • p.2‖, S.nonneg n ht p.1 p.2])

/-- Uniform upper bound `S.C₀` on the total mass $\iint f_n(t)\,dx\,dv$ for $t \ge 0$. -/
lemma DampedApproxSeq.integral_slice_le {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), S.f n t p.1 p.2) ≤ S.C₀ :=
  (integral_mono (S.integrable_slice n ht) (S.gal_int n t ht) fun p ↦ by
    nlinarith [sq_nonneg ‖p.1 - t • p.2‖, sq_nonneg ‖p.2‖, S.nonneg n ht p.1 p.2]).trans
    (S.moment_le n t ht)

/-- Uniform upper bound `S.C₀` on the velocity second moment $\iint (1 + \|v\|^2) f_n(t)\,dx\,dv$
for $t \ge 0$. -/
lemma DampedApproxSeq.integral_vel_moment_le {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖p.2‖ ^ 2) * S.f n t p.1 p.2) ≤ S.C₀ :=
  (integral_mono (S.integrable_vel_moment n ht) (S.gal_int n t ht) fun p ↦ by
    nlinarith [sq_nonneg ‖p.1 - t • p.2‖, S.nonneg n ht p.1 p.2]).trans
    (S.moment_le n t ht)

private lemma exists_bdd_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ n, u n ≤ M := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu) 1 zero_lt_one
  refine ⟨max (L + 1) ((Finset.range (N + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ u), fun n ↦ ?_⟩
  rcases le_or_gt N n with hle | hlt
  · have h := hN n hle
    rw [Real.dist_eq] at h
    exact (by linarith [(abs_lt.mp h).2] : u n ≤ L + 1).trans (le_max_left _ _)
  · exact (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))).trans (le_max_right _ _)

/-- Uniform $L^1$ approximation of a density $g \ge 0$ by $\Gamma_\delta(g)$ under mass and
$L \log L$ bounds. -/
lemma integral_sub_boltzmannGamma_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {C₀ C_log L δ : ℝ} (hL : 2 ≤ L) (hδ : 0 < δ)
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g μ) (hg_le : (∫ x, g x ∂μ) ≤ C₀)
    (hlog_int : Integrable (fun x ↦ g x * |Real.log (g x)|) μ)
    (hlog_le : (∫ x, g x * |Real.log (g x)| ∂μ) ≤ C_log) :
    Integrable (fun x ↦ g x - boltzmannGamma δ (g x)) μ ∧
    (∫ x, (g x - boltzmannGamma δ (g x)) ∂μ) ≤ (δ / 2) * L * C₀ + C_log / Real.log L := by
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hΓ_meas : Measurable (fun x ↦ boltzmannGamma δ (g x)) := by
    simp only [boltzmannGamma_apply]
    exact measurable_const.mul (Real.measurable_log.comp (measurable_const.add
      (measurable_const.mul hg_meas)))
  have hsub_nn : ∀ x, 0 ≤ g x - boltzmannGamma δ (g x) := fun x ↦
    sub_nonneg.mpr (boltzmannGamma_le_self hδ (hg_nn x))
  have hsub_int : Integrable (fun x ↦ g x - boltzmannGamma δ (g x)) μ :=
    hg_int.mono' (hg_meas.sub hΓ_meas).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hsub_nn x)]
      have := boltzmannGamma_nonneg hδ (hg_nn x)
      linarith)
  have hpt : ∀ x, g x - boltzmannGamma δ (g x) ≤
      (δ / 2) * L * g x + g x * |Real.log (g x)| / Real.log L := fun x ↦ by
    rcases le_or_gt (g x) L with hle | hgt
    · have h1 := sub_boltzmannGamma_le_half_mul_sq hδ (hg_nn x)
      have h2 : (δ / 2) * (g x) ^ 2 ≤ (δ / 2) * L * g x := by
        have : (g x) ^ 2 ≤ L * g x := by rw [sq]; exact mul_le_mul_of_nonneg_right hle (hg_nn x)
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ δ / 2 by positivity)
        linarith
      have h3 : 0 ≤ g x * |Real.log (g x)| / Real.log L :=
        div_nonneg (mul_nonneg (hg_nn x) (abs_nonneg _)) hlogL.le
      linarith
    · have hlog_ge : Real.log L ≤ |Real.log (g x)| := by
        have h1 : Real.log L ≤ Real.log (g x) := Real.log_le_log (by linarith) hgt.le
        rw [abs_of_nonneg (hlogL.le.trans h1)]; exact h1
      have h1 : g x ≤ g x * |Real.log (g x)| / Real.log L := by
        rw [le_div_iff₀ hlogL]; exact mul_le_mul_of_nonneg_left hlog_ge (hg_nn x)
      have h2 : 0 ≤ (δ / 2) * L * g x :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (hg_nn x)
      have h3 : 0 ≤ boltzmannGamma δ (g x) := boltzmannGamma_nonneg hδ (hg_nn x)
      linarith
  refine ⟨hsub_int, ?_⟩
  calc (∫ x, (g x - boltzmannGamma δ (g x)) ∂μ)
      ≤ ∫ x, ((δ / 2) * L * g x + g x * |Real.log (g x)| / Real.log L) ∂μ :=
        integral_mono hsub_int
          ((hg_int.const_mul ((δ / 2) * L)).add (hlog_int.div_const (Real.log L))) hpt
    _ = (δ / 2) * L * (∫ x, g x ∂μ) + (∫ x, g x * |Real.log (g x)| ∂μ) / Real.log L := by
        rw [integral_add (hg_int.const_mul _) (hlog_int.div_const _),
          integral_const_mul, integral_div]
    _ ≤ (δ / 2) * L * C₀ + C_log / Real.log L := by
        gcongr

private lemma measurePreserving_phaseShear_ball {d : ℕ} (s R : ℝ) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (p.1 + s • p.2, p.2))
      (volume.restrict (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
      (volume.restrict (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e : (E × E) ≃ᵐ (E × E) :=
    { toFun := fun p ↦ (p.1 + s • p.2, p.2)
      invFun := fun p ↦ (p.1 - s • p.2, p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have hmp : MeasurePreserving e volume volume := by
    have hsk : MeasurePreserving (fun p : E × E ↦ (p.1, p.2 + s • p.1))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (g := fun v x ↦ x + s • v) (by fun_prop)
        (Eventually.of_forall fun v ↦ (measurePreserving_add_right volume (s • v)).map_eq)
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap.comp (hsk.comp Measure.measurePreserving_swap)
  have hpre : e ⁻¹' (Set.univ ×ˢ Metric.closedBall (0 : E) R) =
      Set.univ ×ˢ Metric.closedBall (0 : E) R := by
    ext p; simp [e]
  have hres := hmp.restrict_preimage_emb e.measurableEmbedding
    (Set.univ ×ˢ Metric.closedBall (0 : E) R)
  rwa [hpre] at hres

private lemma exists_lip_bound_of_contDiff_compact {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    ∃ (R M : ℝ), 0 < R ∧ 1 ≤ M ∧
      (∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → φ p = 0) ∧
      (∀ p, |φ p| ≤ M) ∧
      (∀ p₁ p₂, |φ p₁ - φ p₂| ≤ M * ‖p₁ - p₂‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨R₀, hR₀⟩ := hφ_cs.isBounded.subset_closedBall (0 : E × E)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : ∀ p : E × E, R < ‖p.2‖ → φ p = 0 := by
    intro p hp
    by_contra hne
    have hmem := hR₀ (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
    have hR0 : R₀ ≤ R := le_max_left _ _
    linarith
  obtain ⟨M₁, hM₁⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
  have hfd_cont : Continuous (fun p : E × E ↦ ‖fderiv ℝ φ p‖) :=
    (hφ_cd.continuous_fderiv one_ne_zero).norm
  have hfd_cs : HasCompactSupport (fun p : E × E ↦ ‖fderiv ℝ φ p‖) :=
    (hφ_cs.fderiv ℝ).norm
  obtain ⟨M₂, hM₂⟩ := hfd_cont.bounded_above_of_compact_support hfd_cs
  let M : ℝ := max 1 (max M₁ M₂)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_phi : ∀ p, |φ p| ≤ M := fun p ↦ by
    have h1 := hM₁ p
    have h2 : M₁ ≤ M := (le_max_left M₁ M₂).trans (le_max_right 1 _)
    simpa [Real.norm_eq_abs] using h1.trans h2
  have hM_fd : ∀ p, ‖fderiv ℝ φ p‖ ≤ M := fun p ↦ by
    have h1 := hM₂ p
    have h2 : M₂ ≤ M := (le_max_right M₁ M₂).trans (le_max_right 1 _)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans h2
  have hlip : ∀ p₁ p₂, |φ p₁ - φ p₂| ≤ M * ‖p₁ - p₂‖ := fun p₁ p₂ ↦ by
    have hdiff : ∀ p ∈ (Set.univ : Set (E × E)), DifferentiableWithinAt ℝ φ Set.univ p :=
      fun p _ ↦ (hφ_cd.differentiable one_ne_zero p).differentiableWithinAt
    have h := Convex.norm_image_sub_le_of_norm_fderivWithin_le hdiff
      (fun p _ ↦ by rw [fderivWithin_univ]; exact hM_fd p) convex_univ (Set.mem_univ p₂)
      (Set.mem_univ p₁)
    simpa only [Real.norm_eq_abs] using h
  exact ⟨R, M, hR, hM1, hsupp, hM_phi, hlip⟩

private lemma dampedApprox_lossFreq_ball {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {C₀ : ℝ} (hC₀_nn : 0 ≤ C₀)
    {f : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ n, Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ f n q.1 q.2.1 q.2.2))
    (hf_nn : ∀ n, ∀ t ≥ 0, ∀ x v, 0 ≤ f n t x v)
    (hvel_mom : ∀ n, ∀ r ≥ 0,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.2‖ ^ 2) * f n r p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.2‖ ^ 2) * f n r p.1 p.2) ≤ C₀)
    {R : ℝ} (hR : 0 < R) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧
      ∀ n, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            boltzmannLossFreq B (f n q.1 q.2.1) q.2.2)
          (Set.Ioc s t ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R)) volume ∧
        (∫ q in Set.Ioc s t ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R),
            boltzmannLossFreq B (f n q.1 q.2.1) q.2.2) ≤ C_L * (t - s) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hf_slice_meas : ∀ n t, Measurable (Function.uncurry (f n t)) := fun n t ↦
    (hf_meas n).comp (measurable_const.prodMk measurable_id)
  obtain ⟨C_A, hCA_nn, hCA⟩ := boltzmann_angular_global_ball_bound hB hR
  refine ⟨C_A * C₀, mul_nonneg hCA_nn hC₀_nn, fun n s t hs hst ↦ ?_⟩
  let B_R : Set E := Metric.closedBall (0 : E) R
  have hLm : Measurable (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (f n q.1 q.2.1) q.2.2) := by
    have hg : Measurable (Function.uncurry fun (z : ℝ × E) (v : E) ↦ f n z.1 z.2 v) :=
      (hf_meas n).comp MeasurableEquiv.prodAssoc.measurable
    exact (measurable_boltzmannLossFreq_param hB hg).comp
      MeasurableEquiv.prodAssoc.symm.measurable
  have hlint : (∫⁻ q in Set.Ioc s t ×ˢ (Set.univ ×ˢ B_R),
      ENNReal.ofReal (boltzmannLossFreq B (f n q.1 q.2.1) q.2.2)) ≤
      ENNReal.ofReal (C_A * C₀ * (t - s)) := by
    calc (∫⁻ q in Set.Ioc s t ×ˢ (Set.univ ×ˢ B_R),
            ENNReal.ofReal (boltzmannLossFreq B (f n q.1 q.2.1) q.2.2))
        = ∫⁻ r in Set.Ioc s t, ∫⁻ p in Set.univ ×ˢ B_R,
            ENNReal.ofReal (boltzmannLossFreq B (f n r p.1) p.2) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact lintegral_prod _ (ENNReal.continuous_ofReal.measurable.comp hLm).aemeasurable
      _ ≤ ∫⁻ r in Set.Ioc s t, ENNReal.ofReal (C_A * C₀) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
          have hr0 : 0 ≤ r := hs.trans hr.1.le
          obtain ⟨hi, hle, _⟩ := integrableOn_boltzmannLossFreq_ball hB hCA
            (hf_slice_meas n r) (hf_nn n r hr0) (hvel_mom n r hr0).1
          rw [← ofReal_integral_eq_lintegral_ofReal hi
            (Eventually.of_forall fun p ↦ boltzmannLossFreq_nonneg hB (hf_nn n r hr0 p.1) p.2)]
          exact ENNReal.ofReal_le_ofReal (hle.trans
            (mul_le_mul_of_nonneg_left (hvel_mom n r hr0).2 hCA_nn))
      _ = ENNReal.ofReal (C_A * C₀ * (t - s)) := by
          rw [setLIntegral_const, Real.volume_Ioc,
            ← ENNReal.ofReal_mul (mul_nonneg hCA_nn hC₀_nn)]
  have hnn_ae : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (Set.Ioc s t ×ˢ (Set.univ ×ˢ B_R)),
      0 ≤ boltzmannLossFreq B (f n q.1 q.2.1) q.2.2 := by
    refine (ae_restrict_mem (measurableSet_Ioc.prod
      (MeasurableSet.univ.prod measurableSet_closedBall))).mono fun q hq ↦ ?_
    exact boltzmannLossFreq_nonneg hB (hf_nn n q.1 (hs.trans hq.1.1.le) q.2.1) q.2.2
  have hint : IntegrableOn (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (f n q.1 q.2.1) q.2.2)
      (Set.Ioc s t ×ˢ (Set.univ ×ˢ B_R)) volume := by
    refine ⟨hLm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae (hnn_ae.mono fun q hq ↦ Real.eNorm_eq_ofReal hq)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn_ae,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_ae),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hCA_nn hC₀_nn) (sub_nonneg.mpr hst))] at hfin
  exact hfin

private lemma dampedApprox_gainDiv_ball {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {C₀ C_D : ℝ} (hC₀_nn : 0 ≤ C₀) (hC_D_nn : 0 ≤ C_D)
    {f : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ n, Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ f n q.1 q.2.1 q.2.2))
    (hf_pos : ∀ n, ∀ t ≥ 0, ∀ x v, 0 < f n t x v)
    (hvel_mom : ∀ n, ∀ r ≥ 0,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.2‖ ^ 2) * f n r p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.2‖ ^ 2) * f n r p.1 p.2) ≤ C₀)
    (hdiss_int : ∀ n, ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (dampedEntropyDissipationIntegrand B n (f n t x))
        ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hdiss_on : ∀ n, ∀ t ≥ 0,
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        dampedEntropyDissipation B n (f n q.1 q.2)) (Set.Ioc 0 t ×ˢ Set.univ) volume)
    (hdissip_le : ∀ n, ∀ t ≥ 0,
      (∫ s in Set.Ioc (0 : ℝ) t, ∫ x : EuclideanSpace ℝ (Fin d),
        dampedEntropyDissipation B n (f n s x)) ≤ C_D)
    {R : ℝ} (hR : 0 < R) :
    ∃ C_A : ℝ, 0 ≤ C_A ∧
      ∀ K : ℝ, 1 < K → ∀ δ : ℝ, 0 < δ → ∀ n, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            dampedCollisionGainOp B n (f n q.1 q.2.1) q.2.2 / (1 + δ * f n q.1 q.2.1 q.2.2))
          (Set.Ioc s t ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R)) volume ∧
        (∫ q in Set.Ioc s t ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R),
            dampedCollisionGainOp B n (f n q.1 q.2.1) q.2.2 / (1 + δ * f n q.1 q.2.1 q.2.2)) ≤
          (K / δ) * (C_A * C₀ * (t - s)) + 4 * (Real.log K)⁻¹ * C_D := by
  let E := EuclideanSpace ℝ (Fin d)
  have hf_nn : ∀ n, ∀ t ≥ 0, ∀ x v, 0 ≤ f n t x v := fun n t ht x v ↦ (hf_pos n t ht x v).le
  have hf_slice_meas : ∀ n t, Measurable (Function.uncurry (f n t)) := fun n t ↦
    (hf_meas n).comp (measurable_const.prodMk measurable_id)
  obtain ⟨C_A, hCA_nn, hCA⟩ := boltzmann_angular_global_ball_bound hB hR
  refine ⟨C_A, hCA_nn, fun K hK δ hδ n s t hs hst ↦ ?_⟩
  let B_R : Set E := Metric.closedBall (0 : E) R
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have ht0 : 0 ≤ t := hs.trans hst
  have hGm : Measurable (fun q : ℝ × (E × E) ↦
      dampedCollisionGainOp B n (f n q.1 q.2.1) q.2.2 / (1 + δ * f n q.1 q.2.1 q.2.2)) := by
    have hg1 : Measurable (fun q : ℝ × (E × E) ↦ dampedCollisionGainOp B n (f n q.1 q.2.1) q.2.2) :=
      by simpa only [] using (measurable_dampedCollisionOp_param hB.measurable n (hf_meas n)).1
    exact hg1.div (measurable_const.add (measurable_const.mul (hf_meas n)))
  have hD_prod : Integrable (fun q : ℝ × E ↦ dampedEntropyDissipation B n (f n q.1 q.2))
      ((volume.restrict (Set.Ioc 0 t)).prod volume) := by
    have h := hdiss_on n t ht0
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at h
  have hD_slice_ae : ∀ᵐ r : ℝ ∂volume.restrict (Set.Ioc s t),
      Integrable (fun x : E ↦ dampedEntropyDissipation B n (f n r x)) volume :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_left hs) hD_prod.prod_right_ae
  have hD_int_r : IntegrableOn (fun r : ℝ ↦ ∫ x : E, dampedEntropyDissipation B n (f n r x))
      (Set.Ioc s t) volume :=
    hD_prod.integral_prod_left.mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_left hs) le_rfl)
  have hD_int_le : (∫ r in Set.Ioc s t, ∫ x : E, dampedEntropyDissipation B n (f n r x)) ≤ C_D := by
    refine (setIntegral_mono_set hD_prod.integral_prod_left ?_
      (Eventually.of_forall (Set.Ioc_subset_Ioc_left hs))).trans (hdissip_le n t ht0)
    exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
      integral_nonneg fun x ↦ dampedEntropyDissipation_nonneg hB.nonneg n (hf_pos n r hr.1.le x)
  have hlint : (∫⁻ q in Set.Ioc s t ×ˢ (Set.univ ×ˢ B_R),
      ENNReal.ofReal (dampedCollisionGainOp B n (f n q.1 q.2.1) q.2.2 /
        (1 + δ * f n q.1 q.2.1 q.2.2))) ≤
      ENNReal.ofReal ((K / δ) * (C_A * C₀ * (t - s)) + 4 * (Real.log K)⁻¹ * C_D) := by
    calc (∫⁻ q in Set.Ioc s t ×ˢ (Set.univ ×ˢ B_R),
            ENNReal.ofReal (dampedCollisionGainOp B n (f n q.1 q.2.1) q.2.2 /
              (1 + δ * f n q.1 q.2.1 q.2.2)))
        = ∫⁻ r in Set.Ioc s t, ∫⁻ p in Set.univ ×ˢ B_R,
            ENNReal.ofReal (dampedCollisionGainOp B n (f n r p.1) p.2 /
              (1 + δ * f n r p.1 p.2)) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact lintegral_prod _ (ENNReal.continuous_ofReal.measurable.comp hGm).aemeasurable
      _ ≤ ∫⁻ r in Set.Ioc s t, (ENNReal.ofReal ((K / δ) * (C_A * C₀)) +
            ENNReal.ofReal (4 * (Real.log K)⁻¹ *
              ∫ x : E, dampedEntropyDissipation B n (f n r x))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hD_slice_ae] with r hr hDr
          have hr0 : 0 ≤ r := hs.trans hr.1.le
          obtain ⟨hi, hle⟩ := dampedGain_div_ball_integral_bound hB n hK hδ hCA
            (hf_slice_meas n r) (hf_pos n r hr0)
            (hvel_mom n r hr0).1 (Eventually.of_forall (hdiss_int n r hr0)) hDr
          rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun p ↦
            div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg n (hf_nn n r hr0 p.1) p.2)
              (by linarith [mul_pos hδ (hf_pos n r hr0 p.1 p.2)]))]
          have hbound : (∫ p in Set.univ ×ˢ B_R,
              dampedCollisionGainOp B n (f n r p.1) p.2 / (1 + δ * f n r p.1 p.2)) ≤
              (K / δ) * (C_A * C₀) +
                4 * (Real.log K)⁻¹ * ∫ x : E, dampedEntropyDissipation B n (f n r x) :=
            hle.trans (add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hvel_mom n r hr0).2 hCA_nn) (by positivity)) le_rfl)
          exact (ENNReal.ofReal_le_ofReal hbound).trans_eq (ENNReal.ofReal_add (by positivity)
            (mul_nonneg (by positivity) (integral_nonneg fun x ↦
              dampedEntropyDissipation_nonneg hB.nonneg n (hf_pos n r hr0 x))))
      _ = (∫⁻ _ in Set.Ioc s t, ENNReal.ofReal ((K / δ) * (C_A * C₀))) +
            ∫⁻ r in Set.Ioc s t, ENNReal.ofReal (4 * (Real.log K)⁻¹ *
              ∫ x : E, dampedEntropyDissipation B n (f n r x)) :=
          lintegral_add_left measurable_const _
      _ ≤ ENNReal.ofReal ((K / δ) * (C_A * C₀ * (t - s))) +
            ENNReal.ofReal (4 * (Real.log K)⁻¹ * C_D) := by
          refine add_le_add ?_ ?_
          · rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
          · rw [← ofReal_integral_eq_lintegral_ofReal (hD_int_r.const_mul (4 * (Real.log K)⁻¹))
              ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ mul_nonneg (by positivity)
                (integral_nonneg fun x ↦ dampedEntropyDissipation_nonneg hB.nonneg n
                  (hf_pos n r (hs.trans hr.1.le) x))),
              integral_const_mul]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hD_int_le (by positivity))
      _ = ENNReal.ofReal ((K / δ) * (C_A * C₀ * (t - s)) + 4 * (Real.log K)⁻¹ * C_D) :=
          (ENNReal.ofReal_add (mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg hCA_nn hC₀_nn) (sub_nonneg.mpr hst))) (by positivity)).symm
  have hnn_ae : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (Set.Ioc s t ×ˢ (Set.univ ×ˢ B_R)),
      0 ≤ dampedCollisionGainOp B n (f n q.1 q.2.1) q.2.2 / (1 + δ * f n q.1 q.2.1 q.2.2) := by
    refine (ae_restrict_mem (measurableSet_Ioc.prod
      (MeasurableSet.univ.prod measurableSet_closedBall))).mono fun q hq ↦ ?_
    have hq0 : 0 ≤ q.1 := hs.trans hq.1.1.le
    exact div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg n (hf_nn n q.1 hq0 q.2.1) q.2.2)
      (by linarith [mul_pos hδ (hf_pos n q.1 hq0 q.2.1 q.2.2)])
  have hint : IntegrableOn (fun q : ℝ × (E × E) ↦
      dampedCollisionGainOp B n (f n q.1 q.2.1) q.2.2 / (1 + δ * f n q.1 q.2.1 q.2.2))
      (Set.Ioc s t ×ˢ (Set.univ ×ˢ B_R)) volume := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae (hnn_ae.mono fun q hq ↦ Real.eNorm_eq_ofReal hq)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn_ae,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_ae),
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg hCA_nn hC₀_nn) (sub_nonneg.mpr hst))) (by positivity))] at hfin
  exact hfin

private lemma dampedApprox_equicont_dom_slice {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {n : ℕ} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (hg_pos : ∀ x v, 0 < g x v)
    (hg_mom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.2‖ ^ 2) * g p.1 p.2) volume)
    (hG_s : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionGainOp B n (g p.1) p.2)) :
    (∫⁻ p in Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal |(1 + δ * g p.1 p.2)⁻¹ * dampedCollisionOp B n (g p.1) p.2|) ≤
      (∫⁻ p in Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal (dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2))) +
      ∫⁻ p in Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal (δ⁻¹ * boltzmannLossFreq B (g p.1) p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hg_nn : ∀ x v, 0 ≤ g x v := fun x v ↦ (hg_pos x v).le
  obtain ⟨C_A0, _, hCA0⟩ := boltzmann_angular_global_ball_bound hB hR
  have hL_ae := (integrableOn_boltzmannLossFreq_ball hB hCA0 hg_meas hg_nn hg_mom).2.2
  have hmG_s : Measurable (fun p : E × E ↦
      ENNReal.ofReal (dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (hG_s.div (measurable_const.add (measurable_const.mul hg_meas)))
  rw [← lintegral_add_left hmG_s]
  refine lintegral_mono_ae (hL_ae.mono fun p hp ↦ ?_)
  have hpos_p := hg_pos p.1 p.2
  have hden_pos : 0 < 1 + δ * g p.1 p.2 := by linarith [mul_pos hδ hpos_p]
  have hG_nn := dampedCollisionGainOp_nonneg hB.nonneg n (hg_nn p.1) p.2
  have hL_nn := dampedCollisionLossFreq_nonneg hB.nonneg n (hg_nn p.1) p.2
  have hL_le := dampedCollisionLossFreq_le_boltzmannLossFreq hB n
    (hg_meas.comp (measurable_const.prodMk measurable_id)) (hg_nn p.1) p.2 hp
  have hcut : g p.1 p.2 / (1 + δ * g p.1 p.2) ≤ δ⁻¹ :=
    dipernaLionsCutoff_le_inv hδ hpos_p.le
  have hineq : |(1 + δ * g p.1 p.2)⁻¹ * dampedCollisionOp B n (g p.1) p.2| ≤
      dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2) +
        δ⁻¹ * boltzmannLossFreq B (g p.1) p.2 := by
    rw [dampedCollisionOp_apply, dampedCollisionLossOp_apply,
      show (1 + δ * g p.1 p.2)⁻¹ * (dampedCollisionGainOp B n (g p.1) p.2 -
          g p.1 p.2 * dampedCollisionLossFreq B n (g p.1) p.2) =
        dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2) -
          (g p.1 p.2 / (1 + δ * g p.1 p.2)) *
            dampedCollisionLossFreq B n (g p.1) p.2 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg hG_nn hden_pos.le),
      abs_of_nonneg (mul_nonneg (div_nonneg hpos_p.le hden_pos.le) hL_nn)]
    have hmul : (g p.1 p.2 / (1 + δ * g p.1 p.2)) *
        dampedCollisionLossFreq B n (g p.1) p.2 ≤
        δ⁻¹ * boltzmannLossFreq B (g p.1) p.2 :=
      mul_le_mul hcut hL_le hL_nn (inv_nonneg.mpr hδ.le)
    linarith
  exact (ENNReal.ofReal_le_ofReal hineq).trans_eq (ENNReal.ofReal_add
    (div_nonneg hG_nn hden_pos.le)
    (mul_nonneg (inv_nonneg.mpr hδ.le) (boltzmannLossFreq_nonneg hB (hg_nn p.1) p.2)))

private lemma dampedApprox_equicont_coll {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {n : ℕ} {R M K δ C₀ C_D C_A C_L a b : ℝ}
    (hR : 0 < R) (hM_pos : 0 < M) (hK : 1 < K) (hδ : 0 < δ)
    (hC₀_nn : 0 ≤ C₀) (hC_D_nn : 0 ≤ C_D) (hCA_nn : 0 ≤ C_A) (hCL_nn : 0 ≤ C_L)
    (ha : 0 ≤ a) (hab : a ≤ b)
    {φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → φ p = 0)
    (hM_phi : ∀ p, |φ p| ≤ M)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f q.1 q.2.1 q.2.2))
    (hf_pos : ∀ t ≥ 0, ∀ x v, 0 < f t x v)
    (hmild : ∀ x v, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      IntervalIntegrable (fun s ↦ dampedCollisionOp B n (f s (x + s • v)) v) volume t₁ t₂ ∧
      f t₂ (x + t₂ • v) v = f t₁ (x + t₁ • v) v +
        ∫ s in t₁..t₂, dampedCollisionOp B n (f s (x + s • v)) v)
    (hvel_mom : ∀ r ≥ 0,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.2‖ ^ 2) * f r p.1 p.2) volume)
    (hCL : IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          boltzmannLossFreq B (f q.1 q.2.1) q.2.2)
        (Set.Ioc a b ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R)) volume ∧
      (∫ q in Set.Ioc a b ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R),
          boltzmannLossFreq B (f q.1 q.2.1) q.2.2) ≤ C_L * (b - a))
    (hCA_gain : IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          dampedCollisionGainOp B n (f q.1 q.2.1) q.2.2 / (1 + δ * f q.1 q.2.1 q.2.2))
        (Set.Ioc a b ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R)) volume ∧
      (∫ q in Set.Ioc a b ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R),
          dampedCollisionGainOp B n (f q.1 q.2.1) q.2.2 / (1 + δ * f q.1 q.2.1 q.2.2)) ≤
        (K / δ) * (C_A * C₀ * (b - a)) + 4 * (Real.log K)⁻¹ * C_D)
    (hi_b_sh : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      boltzmannGamma δ (f b (p.1 + b • p.2) p.2) * φ (p.1 + b • p.2, p.2)) volume)
    (hi_mid : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      boltzmannGamma δ (f a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2)) volume) :
    |∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (boltzmannGamma δ (f b (p.1 + b • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
          boltzmannGamma δ (f a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2))| ≤
      M * ((K / δ) * (C_A * C₀ * (b - a)) + 4 * (Real.log K)⁻¹ * C_D +
        δ⁻¹ * (C_L * (b - a))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_R : Set E := Metric.closedBall (0 : E) R
  have hf_nn : ∀ t ≥ 0, ∀ x v, 0 ≤ f t x v := fun t ht x v ↦ (hf_pos t ht x v).le
  have hf_slice_meas : ∀ t, Measurable (Function.uncurry (f t)) := fun t ↦
    hf_meas.comp (measurable_const.prodMk measurable_id)
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK
  obtain ⟨C_A0, _, hCA0⟩ := boltzmann_angular_global_ball_bound hB hR
  have hQ_meas : Measurable (fun q : ℝ × (E × E) ↦ dampedCollisionOp B n (f q.1 q.2.1) q.2.2) := by
    simpa only [] using (measurable_dampedCollisionOp_param hB.measurable n hf_meas).2.2
  have hG_meas : Measurable (fun q : ℝ × (E × E) ↦
      dampedCollisionGainOp B n (f q.1 q.2.1) q.2.2) := by
    simpa only [] using (measurable_dampedCollisionOp_param hB.measurable n hf_meas).1
  have hL_meas : Measurable (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (f q.1 q.2.1) q.2.2) := by
    have hg : Measurable (Function.uncurry fun (z : ℝ × E) (v : E) ↦ f z.1 z.2 v) :=
      hf_meas.comp MeasurableEquiv.prodAssoc.measurable
    exact (measurable_boltzmannLossFreq_param hB hg).comp
      MeasurableEquiv.prodAssoc.symm.measurable
  have hsh_map : Measurable (fun q : ℝ × (E × E) ↦ (q.1, (q.2.1 + q.1 • q.2.2, q.2.2))) :=
    (by fun_prop : Continuous _).measurable
  have hint_abs_eq : (∫ p : E × E, |boltzmannGamma δ (f b (p.1 + b • p.2) p.2) *
        φ (p.1 + b • p.2, p.2) -
      boltzmannGamma δ (f a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2)|) =
      ∫ p in Set.univ ×ˢ B_R, |boltzmannGamma δ (f b (p.1 + b • p.2) p.2) *
        φ (p.1 + b • p.2, p.2) -
      boltzmannGamma δ (f a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2)| := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
    have hv : R < ‖p.2‖ := by
      by_contra hc; push Not at hc
      exact hp ⟨Set.mem_univ _, by simpa [B_R, Metric.mem_closedBall, dist_zero_right] using hc⟩
    rw [hsupp (p.1 + b • p.2, p.2) hv, mul_zero, mul_zero, sub_self, abs_zero]
  have hpt_p : ∀ p : E × E,
      ENNReal.ofReal |boltzmannGamma δ (f b (p.1 + b • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
        boltzmannGamma δ (f a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2)| ≤
      ENNReal.ofReal M * ∫⁻ s in Set.Ioc a b,
        ENNReal.ofReal |(1 + δ * f s (p.1 + s • p.2) p.2)⁻¹ *
          dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2| := fun p ↦ by
    have hmild_g := boltzmannGamma_mild_eq hab hδ (hmild p.1 p.2 a b ha hab).1
      (fun s hs ↦ (hmild p.1 p.2 a s ha hs.1).2)
      (fun s hs ↦ hf_pos s (ha.trans hs.1) (p.1 + s • p.2) p.2)
    rw [← sub_mul, abs_mul, hmild_g, intervalIntegral.integral_of_le hab,
      ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hM_phi _)) ?_
    have hnorm : |∫ s in Set.Ioc a b, (1 + δ * f s (p.1 + s • p.2) p.2)⁻¹ *
          dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2| ≤
        ∫ s in Set.Ioc a b, |(1 + δ * f s (p.1 + s • p.2) p.2)⁻¹ *
          dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2| :=
      abs_integral_le_integral_abs
    exact (ENNReal.ofReal_le_ofReal hnorm).trans
      (ofReal_integral_le_lintegral_ofReal (Eventually.of_forall fun _ ↦ abs_nonneg _))
  have hswap_m : Measurable (Function.uncurry fun (p : E × E) (s : ℝ) ↦
      ENNReal.ofReal |(1 + δ * f s (p.1 + s • p.2) p.2)⁻¹ *
        dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|) := by
    have hm0 : Measurable (fun q : ℝ × (E × E) ↦
        ENNReal.ofReal |(1 + δ * f q.1 q.2.1 q.2.2)⁻¹ *
          dampedCollisionOp B n (f q.1 q.2.1) q.2.2|) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        ((measurable_const.add (measurable_const.mul hf_meas)).inv.mul hQ_meas))
    exact hm0.comp (hsh_map.comp measurable_swap)
  have hdom_slice : ∀ s ∈ Set.Ioc a b,
      (∫⁻ p in Set.univ ×ˢ B_R, ENNReal.ofReal |(1 + δ * f s p.1 p.2)⁻¹ *
          dampedCollisionOp B n (f s p.1) p.2|) ≤
      (∫⁻ p in Set.univ ×ˢ B_R,
        ENNReal.ofReal (dampedCollisionGainOp B n (f s p.1) p.2 / (1 + δ * f s p.1 p.2))) +
      ∫⁻ p in Set.univ ×ˢ B_R,
        ENNReal.ofReal (δ⁻¹ * boltzmannLossFreq B (f s p.1) p.2) := fun s hs ↦ by
    have hs0 : 0 ≤ s := ha.trans hs.1.le
    have hG_s : Measurable (fun p : E × E ↦ dampedCollisionGainOp B n (f s p.1) p.2) :=
      (show Measurable (Function.uncurry fun (r : ℝ) (p : E × E) ↦
        dampedCollisionGainOp B n (f r p.1) p.2) from hG_meas).of_uncurry_left
    exact dampedApprox_equicont_dom_slice hB hR hδ (hf_slice_meas s) (hf_pos s hs0)
      (hvel_mom s hs0) hG_s
  have hG_m_out : Measurable (fun s : ℝ ↦ ∫⁻ p in Set.univ ×ˢ B_R,
      ENNReal.ofReal (dampedCollisionGainOp B n (f s p.1) p.2 / (1 + δ * f s p.1 p.2))) :=
    Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
      (hG_meas.div (measurable_const.add (measurable_const.mul hf_meas))))
  have hlint_coll : (∫⁻ p in Set.univ ×ˢ B_R,
      ENNReal.ofReal |boltzmannGamma δ (f b (p.1 + b • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
        boltzmannGamma δ (f a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2)|) ≤
      ENNReal.ofReal (M * ((K / δ) * (C_A * C₀ * (b - a)) + 4 * (Real.log K)⁻¹ * C_D +
        δ⁻¹ * (C_L * (b - a)))) := by
    calc (∫⁻ p in Set.univ ×ˢ B_R,
            ENNReal.ofReal |boltzmannGamma δ (f b (p.1 + b • p.2) p.2) *
                φ (p.1 + b • p.2, p.2) -
              boltzmannGamma δ (f a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2)|)
        ≤ ∫⁻ p in Set.univ ×ˢ B_R, ENNReal.ofReal M * ∫⁻ s in Set.Ioc a b,
            ENNReal.ofReal |(1 + δ * f s (p.1 + s • p.2) p.2)⁻¹ *
              dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2| := lintegral_mono hpt_p
      _ = ENNReal.ofReal M * ∫⁻ p in Set.univ ×ˢ B_R, ∫⁻ s in Set.Ioc a b,
            ENNReal.ofReal |(1 + δ * f s (p.1 + s • p.2) p.2)⁻¹ *
              dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2| :=
          lintegral_const_mul _ (Measurable.lintegral_prod_right' hswap_m)
      _ = ENNReal.ofReal M * ∫⁻ s in Set.Ioc a b, ∫⁻ p in Set.univ ×ˢ B_R,
            ENNReal.ofReal |(1 + δ * f s (p.1 + s • p.2) p.2)⁻¹ *
              dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2| := by
          congr 1; exact lintegral_lintegral_swap hswap_m.aemeasurable
      _ = ENNReal.ofReal M * ∫⁻ s in Set.Ioc a b, ∫⁻ p in Set.univ ×ˢ B_R,
            ENNReal.ofReal |(1 + δ * f s p.1 p.2)⁻¹ *
              dampedCollisionOp B n (f s p.1) p.2| := by
          congr 1; refine lintegral_congr fun s ↦ ?_
          have hmp := measurePreserving_phaseShear_ball (d := d) s R
          have hden_s : Measurable (fun p : E × E ↦ (1 + δ * f s p.1 p.2)⁻¹) :=
            (measurable_const.add (measurable_const.mul (hf_slice_meas s))).inv
          have hQ_s : Measurable (fun p : E × E ↦ dampedCollisionOp B n (f s p.1) p.2) :=
            (show Measurable (Function.uncurry fun (r : ℝ) (p : E × E) ↦
              dampedCollisionOp B n (f r p.1) p.2) from hQ_meas).of_uncurry_left
          have hms : Measurable (fun p : E × E ↦
              ENNReal.ofReal |(1 + δ * f s p.1 p.2)⁻¹ *
                dampedCollisionOp B n (f s p.1) p.2|) :=
            ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
              (hden_s.mul hQ_s))
          exact hmp.lintegral_comp hms
      _ ≤ ENNReal.ofReal M * ((∫⁻ s in Set.Ioc a b, ∫⁻ p in Set.univ ×ˢ B_R,
              ENNReal.ofReal (dampedCollisionGainOp B n (f s p.1) p.2 /
                (1 + δ * f s p.1 p.2))) +
            ∫⁻ s in Set.Ioc a b, ∫⁻ p in Set.univ ×ˢ B_R,
              ENNReal.ofReal (δ⁻¹ * boltzmannLossFreq B (f s p.1) p.2)) := by
          gcongr
          rw [← lintegral_add_left hG_m_out]
          exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            hdom_slice s hs)
      _ = ENNReal.ofReal M * ((∫⁻ q in Set.Ioc a b ×ˢ (Set.univ ×ˢ B_R),
              ENNReal.ofReal (dampedCollisionGainOp B n (f q.1 q.2.1) q.2.2 /
                (1 + δ * f q.1 q.2.1 q.2.2))) +
            ∫⁻ q in Set.Ioc a b ×ˢ (Set.univ ×ˢ B_R),
              ENNReal.ofReal (δ⁻¹ * boltzmannLossFreq B (f q.1 q.2.1) q.2.2)) := by
          congr 1
          have hmeas_eq : (volume : Measure (ℝ × (E × E))).restrict
              (Set.Ioc a b ×ˢ (Set.univ ×ˢ B_R)) =
              (volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.univ ×ˢ B_R)) := by
            rw [Measure.volume_eq_prod (α := ℝ) (β := E × E), ← Measure.prod_restrict]
          have hmG_q : Measurable (fun q : ℝ × (E × E) ↦
              ENNReal.ofReal (dampedCollisionGainOp B n (f q.1 q.2.1) q.2.2 /
                (1 + δ * f q.1 q.2.1 q.2.2))) :=
            ENNReal.continuous_ofReal.measurable.comp
              (hG_meas.div (measurable_const.add (measurable_const.mul hf_meas)))
          have hmL_q : Measurable (fun q : ℝ × (E × E) ↦
              ENNReal.ofReal (δ⁻¹ * boltzmannLossFreq B (f q.1 q.2.1) q.2.2)) :=
            ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul hL_meas)
          rw [hmeas_eq, lintegral_prod _ hmG_q.aemeasurable, lintegral_prod _ hmL_q.aemeasurable]
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal ((K / δ) * (C_A * C₀ * (b - a)) +
              4 * (Real.log K)⁻¹ * C_D) +
            ENNReal.ofReal (δ⁻¹ * (C_L * (b - a)))) := by
          gcongr
          · rw [← ofReal_integral_eq_lintegral_ofReal hCA_gain.1 ((ae_restrict_mem
              (measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_closedBall))).mono
                fun q hq ↦ div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg n
                  (hf_nn q.1 (ha.trans hq.1.1.le) q.2.1) q.2.2)
                  (by linarith [mul_pos hδ (hf_pos q.1 (ha.trans hq.1.1.le) q.2.1 q.2.2)]))]
            exact ENNReal.ofReal_le_ofReal hCA_gain.2
          · rw [← ofReal_integral_eq_lintegral_ofReal (hCL.1.const_mul δ⁻¹) ((ae_restrict_mem
              (measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_closedBall))).mono
                fun q hq ↦ mul_nonneg (inv_nonneg.mpr hδ.le)
                  (boltzmannLossFreq_nonneg hB (hf_nn q.1 (ha.trans hq.1.1.le) q.2.1) q.2.2)),
              integral_const_mul]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left hCL.2 (inv_nonneg.mpr hδ.le))
      _ = ENNReal.ofReal (M * ((K / δ) * (C_A * C₀ * (b - a)) + 4 * (Real.log K)⁻¹ * C_D +
            δ⁻¹ * (C_L * (b - a)))) := by
          rw [← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg hCA_nn hC₀_nn) (sub_nonneg.mpr hab))) (by positivity))
            (mul_nonneg (inv_nonneg.mpr hδ.le) (mul_nonneg hCL_nn (sub_nonneg.mpr hab))),
            ← ENNReal.ofReal_mul hM_pos.le]
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_coll
  have hdiff_int : IntegrableOn (fun p : E × E ↦
      |boltzmannGamma δ (f b (p.1 + b • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
        boltzmannGamma δ (f a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2)|)
      (Set.univ ×ˢ B_R) volume :=
    (hi_b_sh.sub hi_mid).abs.integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_closedBall)
      fun _ _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg hM_pos.le (add_nonneg (add_nonneg (mul_nonneg
      (by positivity) (mul_nonneg (mul_nonneg hCA_nn hC₀_nn) (sub_nonneg.mpr hab)))
      (by positivity)) (mul_nonneg (inv_nonneg.mpr hδ.le)
      (mul_nonneg hCL_nn (sub_nonneg.mpr hab)))))] at hfin
  calc |∫ p : E × E, _|
      ≤ ∫ p : E × E, |boltzmannGamma δ (f b (p.1 + b • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
          boltzmannGamma δ (f a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2)| :=
        abs_integral_le_integral_abs
    _ = ∫ p in Set.univ ×ˢ B_R, _ := hint_abs_eq
    _ ≤ _ := hfin

/-- Construction of a complete `DampedApproxSeq` with all uniform bounds and uniform weak time
equicontinuity for any admissible Boltzmann collision kernel and DiPerna–Lions initial datum. -/
theorem exists_dampedApproxSeq {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    {f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v : EuclideanSpace ℝ (Fin d), 0 ≤ f₀ x v)
    (hf₀_fin : boltzmannInitialBound f₀ < ⊤) :
    Nonempty (DampedApproxSeq B f₀) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨f, hf_meas, hf_pos, hL1, hmass0, hmom0, hgal0, hH0, hmild, hcons, hH, hcont⟩ :=
    exists_damped_boltzmann_approx_seq hB hf₀_meas hf₀_nn hf₀_fin
  have hf_nn : ∀ n, ∀ t ≥ 0, ∀ x v, 0 ≤ f n t x v := fun n t ht x v ↦ (hf_pos n t ht x v).le
  -- Uniform mass + Galilean second-moment bound `C₀`
  have hmom_tot0 : Tendsto (fun n ↦
      ∫ p : E × E, (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f n 0 p.1 p.2) atTop
      (𝓝 ((∫ p : E × E, f₀ p.1 p.2) + ∫ p : E × E, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2)) := by
    refine (hmass0.add hgal0).congr fun n ↦ ?_
    have h1 := (hcons n 0 le_rfl).1
    have h_f0 : Integrable (fun p : E × E ↦ f n 0 p.1 p.2) volume :=
      h1.mono' ((hf_meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (hf_nn n 0 le_rfl p.1 p.2)]
          simp only [zero_smul, sub_zero]
          nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, hf_nn n 0 le_rfl p.1 p.2])
    have h_g0 : Integrable (fun p : E × E ↦ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f n 0 p.1 p.2) volume :=
      h1.mono' ((((continuous_norm.pow 2).comp continuous_fst |>.add
        ((continuous_norm.pow 2).comp continuous_snd)).measurable.mul
        ((hf_meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn n 0 le_rfl p.1 p.2))]
          simp only [zero_smul, sub_zero]
          nlinarith [hf_nn n 0 le_rfl p.1 p.2])
    rw [← integral_add h_f0 h_g0]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  obtain ⟨C₀_raw, hC₀_raw⟩ := exists_bdd_of_tendsto hmom_tot0
  let C₀ : ℝ := max C₀_raw 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hmoment_le : ∀ n, ∀ t ≥ 0,
      (∫ p : E × E, (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f n t p.1 p.2) ≤ C₀ := by
    intro n t ht
    have h1 := (hcons n t ht).1
    have h_ft : Integrable (fun p : E × E ↦ f n t p.1 p.2) volume :=
      h1.mono' ((hf_meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (hf_nn n t ht p.1 p.2)]
          nlinarith [sq_nonneg ‖p.1 - t • p.2‖, sq_nonneg ‖p.2‖, hf_nn n t ht p.1 p.2])
    have h_gt : Integrable (fun p : E × E ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f n t p.1 p.2)
        volume := by
      have h_cont : Continuous fun p : E × E ↦ ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2 := by fun_prop
      exact h1.mono' (h_cont.measurable.mul
        ((hf_meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn n t ht p.1 p.2))]
          nlinarith [hf_nn n t ht p.1 p.2])
    have h0 := (hcons n 0 le_rfl).1
    have h_f0 : Integrable (fun p : E × E ↦ f n 0 p.1 p.2) volume :=
      h0.mono' ((hf_meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (hf_nn n 0 le_rfl p.1 p.2)]
          simp only [zero_smul, sub_zero]
          nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, hf_nn n 0 le_rfl p.1 p.2])
    have h_g0 : Integrable (fun p : E × E ↦ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f n 0 p.1 p.2) volume :=
      h0.mono' ((((continuous_norm.pow 2).comp continuous_fst |>.add
        ((continuous_norm.pow 2).comp continuous_snd)).measurable.mul
        ((hf_meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn n 0 le_rfl p.1 p.2))]
          simp only [zero_smul, sub_zero]
          nlinarith [hf_nn n 0 le_rfl p.1 p.2])
    have heq : (∫ p : E × E, (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f n t p.1 p.2) =
        ∫ p : E × E, (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f n 0 p.1 p.2 := by
      have hsplit_t : (fun p : E × E ↦ (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f n t p.1 p.2) =
          fun p ↦ f n t p.1 p.2 + (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f n t p.1 p.2 := by
        ext p; ring
      have hsplit_0 : (fun p : E × E ↦ (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f n 0 p.1 p.2) =
          fun p ↦ f n 0 p.1 p.2 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f n 0 p.1 p.2 := by
        ext p; ring
      rw [hsplit_t, hsplit_0, integral_add h_ft h_gt, integral_add h_f0 h_g0,
        (hcons n t ht).2.2.1, (hcons n t ht).2.2.2.2.2]
    rw [heq]
    exact (hC₀_raw n).trans (le_max_left _ _)
  -- Uniform `H(f n 0)` upper bound, `L log L` bound `C_log`, and dissipation bound `C_D`
  obtain ⟨H_raw, hH_raw⟩ := exists_bdd_of_tendsto hH0
  let H_max : ℝ := max H_raw 0
  have hH_max : ∀ n, phaseBoltzmannHFunctional (f n 0) ≤ H_max := fun n ↦
    (hH_raw n).trans (le_max_left _ _)
  have hH_le : ∀ n, ∀ t ≥ 0, phaseBoltzmannHFunctional (f n t) ≤ H_max := by
    intro n t ht
    have hD_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) t, ∫ x : E, dampedEntropyDissipation B n (f n s x) :=
      setIntegral_nonneg measurableSet_Ioc fun s hs ↦
        integral_nonneg fun x ↦ dampedEntropyDissipation_nonneg hB.nonneg n (hf_pos n s hs.1.le x)
    linarith [(hH n t ht).2.2.2, hH_max n]
  have hf_slice_meas : ∀ n t, Measurable (Function.uncurry (f n t)) := fun n t ↦
    (hf_meas n).comp (measurable_const.prodMk measurable_id)
  let C_log : ℝ := max (H_max + 2 * C₀ + 4 * Real.exp (-1) * (4 * Real.pi) ^ d) 0
  have hC_log_nn : 0 ≤ C_log := le_max_right _ _
  have hllogl : ∀ n, ∀ t ≥ 0,
      Integrable (fun p : E × E ↦ f n t p.1 p.2 * |Real.log (f n t p.1 p.2)|) volume ∧
      (∫ p : E × E, f n t p.1 p.2 * |Real.log (f n t p.1 p.2)|) ≤ C_log := by
    intro n t ht
    have h := integrable_mul_abs_log_and_bound
      (hf_slice_meas n t) (hf_nn n t ht)
      (hcons n t ht).1 (hmoment_le n t ht) (hH n t ht).1
      (by simpa [phaseBoltzmannHFunctional_def] using hH_le n t ht)
    exact ⟨h.1, h.2.trans (le_max_left _ _)⟩
  let C_D : ℝ := max (H_max + C₀ + 2 * Real.exp (-1) * (4 * Real.pi) ^ d) 0
  have hC_D_nn : 0 ≤ C_D := le_max_right _ _
  have hdissip_le : ∀ n, ∀ t ≥ 0,
      (∫ s in Set.Ioc (0 : ℝ) t, ∫ x : E, dampedEntropyDissipation B n (f n s x)) ≤ C_D := by
    intro n t ht
    have hge := phaseBoltzmannHFunctional_ge_neg
      (hf_slice_meas n t) (hf_nn n t ht)
      (hcons n t ht).1 (hmoment_le n t ht) (hH n t ht).1
    have heq := (hH n t ht).2.2.2
    have h1 := hH_max n
    exact (by linarith : (∫ s in Set.Ioc (0 : ℝ) t,
      ∫ x : E, dampedEntropyDissipation B n (f n s x)) ≤
      H_max + C₀ + 2 * Real.exp (-1) * (4 * Real.pi) ^ d).trans (le_max_left _ _)
  -- Helper: `(1 + ‖v‖^2) * f n r x v` integrability and bound
  have hvel_mom : ∀ n, ∀ r ≥ 0,
      Integrable (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * f n r p.1 p.2) volume ∧
      (∫ p : E × E, (1 + ‖p.2‖ ^ 2) * f n r p.1 p.2) ≤ C₀ := fun n r hr ↦ by
    have hi : Integrable (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * f n r p.1 p.2) volume :=
      (hcons n r hr).1.mono'
        (((measurable_const.add
          (continuous_norm.measurable.comp measurable_snd |>.pow_const 2)).mul
          ((hf_meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn n r hr p.1 p.2))]
          nlinarith [sq_nonneg ‖p.1 - r • p.2‖, hf_nn n r hr p.1 p.2])
    exact ⟨hi, (integral_mono hi (hcons n r hr).1 fun p ↦ by
      nlinarith [sq_nonneg ‖p.1 - r • p.2‖, hf_nn n r hr p.1 p.2]).trans (hmoment_le n r hr)⟩
  -- Spacetime `lossFreq_ball` and `gainDiv_ball`
  have hloss_ball := fun (R : ℝ) (hR : 0 < R) ↦
    dampedApprox_lossFreq_ball hB hC₀_nn hf_meas hf_nn hvel_mom hR
  have hgain_ball := fun (R : ℝ) (hR : 0 < R) ↦
    dampedApprox_gainDiv_ball hB hC₀_nn hC_D_nn hf_meas hf_pos
      hvel_mom (fun n t ht ↦ (hH n t ht).2.1) (fun n t ht ↦ (hH n t ht).2.2.1) hdissip_le hR
  -- Uniform weak time equicontinuity
  have hequicont : ∀ φ : E × E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ n, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → |t₁ - t₂| < η →
        |(∫ p : E × E, f n t₂ p.1 p.2 * φ p) - (∫ p : E × E, f n t₁ p.1 p.2 * φ p)| < ε := by
    intro φ hφ_cd hφ_cs ε hε
    obtain ⟨R, M, hR, hM1, hsupp, hM_phi, hM_lip⟩ :=
      exists_lip_bound_of_contDiff_compact hφ_cd hφ_cs
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    let B_R : Set E := Metric.closedBall (0 : E) R
    obtain ⟨C_L, hCL_nn, hCL⟩ := hloss_ball R hR
    obtain ⟨C_A, hCA_nn, hCA_gain⟩ := hgain_ball R hR
    obtain ⟨C_A0, _, hCA0⟩ := boltzmann_angular_global_ball_bound hB hR
    let L : ℝ := max 2 (Real.exp (16 * M * (C_log + 1) / ε))
    have hL2 : 2 ≤ L := le_max_left _ _
    have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
    have hlogL_ge : 16 * M * (C_log + 1) / ε ≤ Real.log L := by
      rw [← Real.log_exp (16 * M * (C_log + 1) / ε)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hClog_div : M * (C_log / Real.log L) < ε / 8 := by
      have h1 : 16 * M * (C_log + 1) ≤ Real.log L * ε := (div_le_iff₀ hε).mp hlogL_ge
      have h2 : M * C_log < (ε / 8) * Real.log L := by nlinarith
      rw [mul_div_assoc', div_lt_iff₀ hlogL_pos]; linarith
    let δ : ℝ := ε / (8 * M * L * (C₀ + 1))
    have hδ : 0 < δ := by positivity
    have hδ_term : M * ((δ / 2) * L * C₀) < ε / 8 := by
      have h1 : M * ((δ / 2) * L * C₀) = (ε / 16) * (C₀ / (C₀ + 1)) := by
        dsimp only [δ]; field_simp; ring
      rw [h1]
      have h2 : C₀ / (C₀ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    let K : ℝ := max 2 (Real.exp (32 * M * (C_D + 1) / ε))
    have hK : 1 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hlogK_pos : 0 < Real.log K := Real.log_pos hK
    have hlogK_ge : 32 * M * (C_D + 1) / ε ≤ Real.log K := by
      rw [← Real.log_exp (32 * M * (C_D + 1) / ε)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hCD_term : M * (4 * (Real.log K)⁻¹ * C_D) < ε / 4 := by
      have h1 : 32 * M * (C_D + 1) ≤ Real.log K * ε := (div_le_iff₀ hε).mp hlogK_ge
      have h2 : 4 * M * C_D < (ε / 4) * Real.log K := by nlinarith
      have h3 : M * (4 * (Real.log K)⁻¹ * C_D) = (4 * M * C_D) / Real.log K := by ring
      rw [h3, div_lt_iff₀ hlogK_pos]; linarith
    let slope : ℝ := M * R * C₀ + M * (K / δ) * C_A * C₀ + M * δ⁻¹ * C_L + 1
    have hslope_pos : 0 < slope := by positivity
    let η : ℝ := ε / (4 * slope)
    refine ⟨η, by positivity, fun n t₁ t₂ ht₁ ht₂ hdist ↦ ?_⟩
    -- Reduce to `t₁ ≤ t₂` by symmetry
    suffices hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b - a < η →
        |(∫ p : E × E, f n b p.1 p.2 * φ p) - (∫ p : E × E, f n a p.1 p.2 * φ p)| < ε by
      rcases le_total t₁ t₂ with h12 | h21
      · exact hle t₁ t₂ ht₁ h12 (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)] at hdist)
      · rw [abs_sub_comm]
        exact hle t₂ t₁ ht₂ h21 (by rwa [abs_of_nonneg (sub_nonneg.mpr h21)] at hdist)
    intro a b ha hab hba_lt
    have hb : 0 ≤ b := ha.trans hab
    have hf_slice : ∀ t ≥ 0, Integrable (fun p : E × E ↦ f n t p.1 p.2) volume ∧
        (∫ p : E × E, f n t p.1 p.2) ≤ C₀ := fun t ht ↦ by
      have hi : Integrable (fun p : E × E ↦ f n t p.1 p.2) volume :=
        (hcons n t ht).1.mono'
          ((hf_meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (hf_nn n t ht p.1 p.2)]
            nlinarith [sq_nonneg ‖p.1 - t • p.2‖, sq_nonneg ‖p.2‖, hf_nn n t ht p.1 p.2])
      exact ⟨hi, (integral_mono hi (hcons n t ht).1 fun p ↦ by
        nlinarith [sq_nonneg ‖p.1 - t • p.2‖, sq_nonneg ‖p.2‖, hf_nn n t ht p.1 p.2]).trans
        (hmoment_le n t ht)⟩
    -- Renormalization error `< ε / 4` at both `a` and `b`
    have hΓ_err : ∀ t ≥ 0,
        Integrable (fun p : E × E ↦ f n t p.1 p.2 * φ p) volume ∧
        Integrable (fun p : E × E ↦ boltzmannGamma δ (f n t p.1 p.2) * φ p) volume ∧
        |(∫ p : E × E, f n t p.1 p.2 * φ p) -
          (∫ p : E × E, boltzmannGamma δ (f n t p.1 p.2) * φ p)| < ε / 4 := by
      intro t ht
      have hfm : Measurable (fun p : E × E ↦ f n t p.1 p.2) := hf_slice_meas n t
      have hΓm : Measurable (fun p : E × E ↦ boltzmannGamma δ (f n t p.1 p.2)) := by
        simp only [boltzmannGamma_apply]
        exact measurable_const.mul (Real.measurable_log.comp (measurable_const.add
          (measurable_const.mul hfm)))
      have hi1 : Integrable (fun p : E × E ↦ f n t p.1 p.2 * φ p) volume :=
        ((hf_slice t ht).1.const_mul M).mono'
          (hfm.mul hφ_cd.continuous.measurable).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn n t ht p.1 p.2), mul_comm M]
            exact mul_le_mul_of_nonneg_left (hM_phi p) (hf_nn n t ht p.1 p.2))
      have hi2 : Integrable (fun p : E × E ↦ boltzmannGamma δ (f n t p.1 p.2) * φ p) volume :=
        ((hf_slice t ht).1.const_mul M).mono'
          (hΓm.mul hφ_cd.continuous.measurable).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (boltzmannGamma_nonneg hδ (hf_nn n t ht p.1 p.2)), mul_comm M]
            exact mul_le_mul (boltzmannGamma_le_self hδ (hf_nn n t ht p.1 p.2)) (hM_phi p)
              (abs_nonneg _) (hf_nn n t ht p.1 p.2))
      obtain ⟨hsub_i, hsub_le⟩ := integral_sub_boltzmannGamma_le hL2 hδ hfm
        (fun p ↦ hf_nn n t ht p.1 p.2)
        (hf_slice t ht).1 (hf_slice t ht).2 (hllogl n t ht).1 (hllogl n t ht).2
      refine ⟨hi1, hi2, ?_⟩
      rw [← integral_sub hi1 hi2]
      calc |∫ p : E × E, (f n t p.1 p.2 * φ p - boltzmannGamma δ (f n t p.1 p.2) * φ p)|
          ≤ ∫ p : E × E, |f n t p.1 p.2 * φ p - boltzmannGamma δ (f n t p.1 p.2) * φ p| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p : E × E, M * (f n t p.1 p.2 - boltzmannGamma δ (f n t p.1 p.2)) := by
            refine integral_mono (hi1.sub hi2).abs (hsub_i.const_mul M) fun p ↦ ?_
            rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr
              (boltzmannGamma_le_self hδ (hf_nn n t ht p.1 p.2))), mul_comm M]
            exact mul_le_mul_of_nonneg_left (hM_phi p) (sub_nonneg.mpr
              (boltzmannGamma_le_self hδ (hf_nn n t ht p.1 p.2)))
        _ = M * ∫ p : E × E, (f n t p.1 p.2 - boltzmannGamma δ (f n t p.1 p.2)) :=
            integral_const_mul M _
        _ ≤ M * ((δ / 2) * L * C₀ + C_log / Real.log L) :=
            mul_le_mul_of_nonneg_left hsub_le hM_pos.le
        _ < ε / 4 := by linarith [hδ_term, hClog_div]
    -- Galilean-sheared difference of `∫ Γ_δ(f n b) φ - ∫ Γ_δ(f n a) φ`
    have hsh_b := integral_phaseShear_eq b (fun p : E × E ↦ boltzmannGamma δ (f n b p.1 p.2) * φ p)
    have hsh_a := integral_phaseShear_eq a (fun p : E × E ↦ boltzmannGamma δ (f n a p.1 p.2) * φ p)
    have hi_b_sh : Integrable (fun p : E × E ↦
        boltzmannGamma δ (f n b (p.1 + b • p.2) p.2) * φ (p.1 + b • p.2, p.2)) volume :=
      (integrable_phaseShear_iff b (fun p : E × E ↦
        boltzmannGamma δ (f n b p.1 p.2) * φ p)).mpr (hΓ_err b hb).2.1
    have hi_a_sh : Integrable (fun p : E × E ↦
        boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + a • p.2, p.2)) volume :=
      (integrable_phaseShear_iff a (fun p : E × E ↦
        boltzmannGamma δ (f n a p.1 p.2) * φ p)).mpr (hΓ_err a ha).2.1
    have hi_mid : Integrable (fun p : E × E ↦
        boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2)) volume := by
      have hf_a_sh : Integrable (fun p : E × E ↦ f n a (p.1 + a • p.2) p.2) volume :=
        (integrable_phaseShear_iff a (fun p : E × E ↦ f n a p.1 p.2)).mpr (hf_slice a ha).1
      have hΓm : Measurable (fun p : E × E ↦ boltzmannGamma δ (f n a (p.1 + a • p.2) p.2)) := by
        simp only [boltzmannGamma_apply]
        exact measurable_const.mul (Real.measurable_log.comp (measurable_const.add
          (measurable_const.mul ((hf_meas n).comp
            (measurable_const.prodMk ((by fun_prop : Continuous fun p : E × E ↦
              (p.1 + a • p.2, p.2)).measurable))))))
      refine (hf_a_sh.const_mul M).mono'
        (hΓm.mul (hφ_cd.continuous.comp (by fun_prop)).measurable).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (boltzmannGamma_nonneg hδ (hf_nn n a ha _ _)), mul_comm M]
      exact mul_le_mul (boltzmannGamma_le_self hδ (hf_nn n a ha _ _)) (hM_phi _) (abs_nonneg _)
        (hf_nn n a ha _ _)
    -- Transport term bound `≤ M * R * C₀ * (b - a)`
    have htrans_le : |∫ p : E × E, (boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) *
          φ (p.1 + b • p.2, p.2) -
        boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + a • p.2, p.2))| ≤
        M * R * C₀ * (b - a) := by
      have hf_a_sh : Integrable (fun p : E × E ↦ f n a (p.1 + a • p.2) p.2) volume :=
        (integrable_phaseShear_iff a (fun p : E × E ↦ f n a p.1 p.2)).mpr (hf_slice a ha).1
      calc |∫ p : E × E, _|
          ≤ ∫ p : E × E, |boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) *
              φ (p.1 + b • p.2, p.2) -
            boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + a • p.2, p.2)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p : E × E, (M * R * (b - a)) * f n a (p.1 + a • p.2) p.2 := by
            refine integral_mono (hi_mid.sub hi_a_sh).abs
              (hf_a_sh.const_mul (M * R * (b - a))) fun p ↦ ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (boltzmannGamma_nonneg hδ (hf_nn n a ha _ _))]
            have hφdiff : |φ (p.1 + b • p.2, p.2) - φ (p.1 + a • p.2, p.2)| ≤ M * R * (b - a) := by
              rcases le_or_gt ‖p.2‖ R with hv | hv
              · have h1 := hM_lip (p.1 + b • p.2, p.2) (p.1 + a • p.2, p.2)
                have hnorm : ‖((p.1 + b • p.2, p.2) : E × E) - (p.1 + a • p.2, p.2)‖ =
                    (b - a) * ‖p.2‖ := by
                  rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
                    max_eq_left (norm_nonneg _),
                    show p.1 + b • p.2 - (p.1 + a • p.2) = (b - a) • p.2 by
                      rw [sub_smul]; abel,
                    norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
                rw [hnorm] at h1
                calc |φ (p.1 + b • p.2, p.2) - φ (p.1 + a • p.2, p.2)|
                    ≤ M * ((b - a) * ‖p.2‖) := h1
                  _ ≤ M * ((b - a) * R) := by gcongr
                  _ = M * R * (b - a) := by ring
              · rw [hsupp (p.1 + b • p.2, p.2) hv, hsupp (p.1 + a • p.2, p.2) hv, sub_self,
                  abs_zero]
                exact mul_nonneg (by positivity) (sub_nonneg.mpr hab)
            calc boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) *
                  |φ (p.1 + b • p.2, p.2) - φ (p.1 + a • p.2, p.2)|
                ≤ f n a (p.1 + a • p.2) p.2 * (M * R * (b - a)) :=
                  mul_le_mul (boltzmannGamma_le_self hδ (hf_nn n a ha _ _)) hφdiff (abs_nonneg _)
                    (hf_nn n a ha _ _)
              _ = (M * R * (b - a)) * f n a (p.1 + a • p.2) p.2 := mul_comm _ _
        _ = (M * R * (b - a)) * ∫ p : E × E, f n a (p.1 + a • p.2) p.2 := integral_const_mul _ _
        _ = (M * R * (b - a)) * ∫ p : E × E, f n a p.1 p.2 := by
            rw [integral_phaseShear_eq a (fun p : E × E ↦ f n a p.1 p.2)]
        _ ≤ (M * R * (b - a)) * C₀ :=
            mul_le_mul_of_nonneg_left (hf_slice a ha).2
              (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
        _ = M * R * C₀ * (b - a) := by ring
    have hcoll_le := dampedApprox_equicont_coll hB hR hM_pos hK hδ hC₀_nn hC_D_nn hCA_nn hCL_nn
      ha hab hsupp hM_phi (hf_meas n) (hf_pos n) (hmild n) (fun r hr ↦ (hvel_mom n r hr).1)
      (hCL n a b ha hab) (hCA_gain K hK δ hδ n a b ha hab) hi_b_sh hi_mid
    -- Assemble the 4-way triangle inequality
    have hsplit : (∫ p : E × E, f n b p.1 p.2 * φ p) - (∫ p : E × E, f n a p.1 p.2 * φ p) =
        ((∫ p : E × E, f n b p.1 p.2 * φ p) -
          (∫ p : E × E, boltzmannGamma δ (f n b p.1 p.2) * φ p)) +
        ((∫ p : E × E, boltzmannGamma δ (f n a p.1 p.2) * φ p) -
          (∫ p : E × E, f n a p.1 p.2 * φ p)) +
        ((∫ p : E × E, (boltzmannGamma δ (f n b (p.1 + b • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
          boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2))) +
        (∫ p : E × E, (boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
          boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + a • p.2, p.2)))) := by
      dsimp only at hsh_b hsh_a
      rw [integral_sub hi_b_sh hi_mid, integral_sub hi_mid hi_a_sh, hsh_b, hsh_a]; ring
    have hslope_lt : M * R * C₀ * (b - a) +
        M * ((K / δ) * (C_A * C₀ * (b - a)) + δ⁻¹ * (C_L * (b - a))) < ε / 4 := by
      have h1 : M * R * C₀ * (b - a) +
          M * ((K / δ) * (C_A * C₀ * (b - a)) + δ⁻¹ * (C_L * (b - a))) ≤ slope * (b - a) := by
        have hdiff : slope * (b - a) - (M * R * C₀ * (b - a) +
            M * ((K / δ) * (C_A * C₀ * (b - a)) + δ⁻¹ * (C_L * (b - a)))) = b - a := by
          dsimp only [slope]; ring
        linarith only [hdiff, sub_nonneg.mpr hab]
      have h2 : slope * (b - a) < slope * η := mul_lt_mul_of_pos_left hba_lt hslope_pos
      have h3 : slope * η = ε / 4 := by dsimp only [η]; field_simp
      linarith only [h1, h2, h3]
    rw [hsplit]
    have h1 := (hΓ_err b hb).2.2
    have h2 : |(∫ p : E × E, boltzmannGamma δ (f n a p.1 p.2) * φ p) -
        (∫ p : E × E, f n a p.1 p.2 * φ p)| < ε / 4 := by
      rw [abs_sub_comm]; exact (hΓ_err a ha).2.2
    have htri1 := abs_add_le
      (((∫ p : E × E, f n b p.1 p.2 * φ p) -
        (∫ p : E × E, boltzmannGamma δ (f n b p.1 p.2) * φ p)) +
      ((∫ p : E × E, boltzmannGamma δ (f n a p.1 p.2) * φ p) -
        (∫ p : E × E, f n a p.1 p.2 * φ p)))
      ((∫ p : E × E, (boltzmannGamma δ (f n b (p.1 + b • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
        boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2))) +
      (∫ p : E × E, (boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
        boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + a • p.2, p.2))))
    have htri2 := abs_add_le
      ((∫ p : E × E, f n b p.1 p.2 * φ p) -
        (∫ p : E × E, boltzmannGamma δ (f n b p.1 p.2) * φ p))
      ((∫ p : E × E, boltzmannGamma δ (f n a p.1 p.2) * φ p) -
        (∫ p : E × E, f n a p.1 p.2 * φ p))
    have htri3 := abs_add_le
      (∫ p : E × E, (boltzmannGamma δ (f n b (p.1 + b • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
        boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2)))
      (∫ p : E × E, (boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + b • p.2, p.2) -
        boltzmannGamma δ (f n a (p.1 + a • p.2) p.2) * φ (p.1 + a • p.2, p.2)))
    linarith only [h1, h2, htri1, htri2, htri3, hslope_lt, hCD_term, hcoll_le, htrans_le]
  exact ⟨{
    idx := id
    idx_mono := strictMono_id
    f := f
    C₀ := C₀
    cLog := C_log
    cD := C_D
    hC₀ := hC₀_nn
    hcLog := hC_log_nn
    hcD := hC_D_nn
    meas := hf_meas
    pos := hf_pos
    init_L1 := hL1
    init_mass := hmass0
    init_mom := hmom0
    init_gal := hgal0
    init_H := hH0
    mild := hmild
    gal_int := fun n t ht ↦ (hcons n t ht).1
    Q_int := fun n t ht ↦ (hcons n t ht).2.1
    mass_eq := fun n t ht ↦ (hcons n t ht).2.2.1
    mom_eq := fun n t ht ↦ (hcons n t ht).2.2.2.1
    kin_eq := fun n t ht ↦ (hcons n t ht).2.2.2.2.1
    gal_eq := fun n t ht ↦ (hcons n t ht).2.2.2.2.2
    H_int := fun n t ht ↦ (hH n t ht).1
    diss_integrand_int := fun n t ht ↦ (hH n t ht).2.1
    diss_intOn := fun n t ht ↦ (hH n t ht).2.2.1
    H_eq := fun n t ht ↦ (hH n t ht).2.2.2
    cont_L1 := hcont
    moment_le := hmoment_le
    llogl_int := fun n t ht ↦ (hllogl n t ht).1
    llogl_le := fun n t ht ↦ (hllogl n t ht).2
    dissip_le := hdissip_le
    lossFreq_ball := hloss_ball
    gainDiv_ball := hgain_ball
    equicont := hequicont
  }⟩

/-- Non-vacuity witness: on $\mathbb{R}^2 \times \mathbb{R}^2$ with the constant collision kernel
`constBoltzmannKernel 2`, the compactly supported unit-ball indicator initial density admits a
bundled `DampedApproxSeq`. -/
theorem nonempty_dampedApproxSeq_unitBall :
    Nonempty (DampedApproxSeq (constBoltzmannKernel 2)
      (fun x v : EuclideanSpace ℝ (Fin 2) ↦ if ‖x‖ ≤ 1 ∧ ‖v‖ ≤ 1 then 1 else 0)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f₀ : E → E → ℝ := fun x v ↦ if ‖x‖ ≤ 1 ∧ ‖v‖ ≤ 1 then 1 else 0
  let S : Set (E × E) := Metric.closedBall (0 : E) 1 ×ˢ Metric.closedBall (0 : E) 1
  have hS : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
  have hf₀_meas : Measurable (Function.uncurry f₀) :=
    Measurable.ite ((measurableSet_le (continuous_norm.measurable.comp measurable_fst)
      measurable_const).inter
      (measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const))
      measurable_const measurable_const
  have hf₀_nn : ∀ x v : E, 0 ≤ f₀ x v := fun x v ↦ by
    dsimp only [f₀]; split_ifs <;> norm_num
  have hf₀_fin : boltzmannInitialBound f₀ < ⊤ := by
    rw [boltzmannInitialBound_def]
    have hle : ∀ p : E × E,
        ENNReal.ofReal (f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)) ≤
        S.indicator (fun _ ↦ ENNReal.ofReal (3 : ℝ)) p := fun p ↦ by
      by_cases hp : ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1
      · have hmem : p ∈ S := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2⟩
        rw [Set.indicator_of_mem hmem]
        simp only [f₀, hp, and_self, ↓reduceIte, Real.log_one, abs_zero, add_zero, one_mul]
        exact ENNReal.ofReal_le_ofReal (by
          nlinarith [norm_nonneg p.1, norm_nonneg p.2, hp.1, hp.2])
      · simp [f₀, hp]
    calc (∫⁻ p : E × E, ENNReal.ofReal (f₀ p.1 p.2 *
            (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)))
        ≤ ∫⁻ p : E × E, S.indicator (fun _ ↦ ENNReal.ofReal (3 : ℝ)) p := lintegral_mono hle
      _ = ENNReal.ofReal (3 : ℝ) * volume S := by
          rw [lintegral_indicator hS, setLIntegral_const]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  exact exists_dampedApproxSeq (isBoltzmannCollisionKernel_constBoltzmannKernel 2)
    hf₀_meas hf₀_nn hf₀_fin

end DampedApproxBundle

end MeasureTheory
