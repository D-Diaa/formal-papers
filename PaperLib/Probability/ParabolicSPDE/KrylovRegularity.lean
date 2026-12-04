module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Probability.ParabolicSPDE.KrylovHolderProof
import PaperLib.Probability.ParabolicSPDE.WeakToMild
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Krylov's Analytic $L^p$ Regularity and Parabolic Sobolev–Hölder Theory for Linear SPDEs

Formalizes Krylov's stochastic Bessel-potential spaces $\mathbb{L}^p(\tau)$,
$\mathbb{L}^p(\tau; \ell^2)$, and $\mathcal{H}_p^s(\tau)$ on $\llbracket 0, \tau \rrbracket \times
\mathbb{R}^d$, proves (under standard Lean axioms) Young contractivity
$\|v\|_{\mathbb{L}^p(\tau)}^p \le \|v\|_{\mathcal{H}_p^s(\tau)}^p$, defines zero-initial-value
polynomially tempered weak solutions of linear parabolic SPDEs with divergence drift and cylindrical
Brownian noises, gives (under standard Lean axioms) base-case witnesses and sharpness
counterexamples, and registers
Krylov's canonical analytic $L^p$ and parabolic Sobolev–Hölder megatheorems with their corollaries.

## Main declarations

* `IsBoundedStoppingTime`, `krylovLpENormPow`, `krylovLpSeqENormPow`, `MemKrylovLp`,
  `MemKrylovLpSeq`, `IsBesselPotentialLift`, `MemKrylovHp`, `krylovHpENormPow`,
  `krylovLpENormPow_le_krylovHpENormPow`, `memKrylovLp_of_memKrylovHp`, `krylovHpENormPow_zero`.
* `IsCompactSmoothTest`, `IsPolynomiallyTemperedField`, `IsKrylovWeakSPDESolution`,
  `HasIntegrableKrylovBesselPotentials`, `krylovRhsENormPow`, `HasFiniteSpaceTimeHolder`.
* `krylov_analytic_lp_baseCase_zero`, `krylov_analytic_lp_baseCase_smoothBump`,
  `hasFiniteSpaceTimeHolder_zero`, `hasFiniteSpaceTimeHolder_smoothBump`,
  `krylov_supercritical_1d_witness`, `not_isPolynomiallyTemperedField_exp_sq`,
  `krylovLpENormPow_const_one_eq_top`, `not_memKrylovLp_const_one`, `not_memKrylovHp_neg_order`,
  `not_hasFiniteSpaceTimeHolder_indicator_zero`, `not_exists_pos_alpha_subcritical`.
* `krylov_analytic_lp_regularity`, `krylov_parabolic_sobolev_holder`, `krylov_lp_apriori_bound`,
  `krylov_analytic_lp_regularity_deterministic`, `krylov_analytic_lp_zero_rhs_vanishing`,
  `krylov_analytic_holder_regularity`, `krylov_analytic_holder_regularity_1d`.
-/

@[expose] public section

open MeasureTheory TauCeti
open scoped NNReal ENNReal Laplacian Gradient InnerProductSpace

namespace ProbabilityTheory

/-! ### Bounded stopping times and Krylov stochastic Bessel-potential spaces -/

section BoundedStoppingTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Predicate asserting that `τ : Ω → ℝ≥0` is an `ℱ`-stopping time bounded above by `T`. -/
def IsBoundedStoppingTime (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (τ : Ω → ℝ≥0) : Prop :=
  IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ ∀ ω, τ ω ≤ T

/-- Definitional formula for `IsBoundedStoppingTime`. -/
theorem isBoundedStoppingTime_def (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (τ : Ω → ℝ≥0) :
    IsBoundedStoppingTime ℱ T τ =
      (IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ ∀ ω, τ ω ≤ T) := rfl

/-- Characterization equivalence for `IsBoundedStoppingTime`. -/
@[simp, grind =] theorem isBoundedStoppingTime_iff {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {τ : Ω → ℝ≥0} :
    IsBoundedStoppingTime ℱ T τ ↔
      IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ ∀ ω, τ ω ≤ T := Iff.rfl

/-- Any deterministic constant time `c ≤ T` is a bounded `ℱ`-stopping time on `[0, T]`. -/
theorem isBoundedStoppingTime_const (ℱ : Filtration ℝ≥0 mΩ) {T c : ℝ≥0} (hc : c ≤ T) :
    IsBoundedStoppingTime ℱ T (fun _ : Ω ↦ c) := ⟨isStoppingTime_const ℱ c, fun _ ↦ hc⟩

/-- The deterministic terminal horizon `fun _ ↦ T` is a bounded `ℱ`-stopping time on `[0, T]`. -/
theorem isBoundedStoppingTime_self (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    IsBoundedStoppingTime ℱ T (fun _ : Ω ↦ T) := isBoundedStoppingTime_const ℱ le_rfl

/-- The constant zero time `fun _ ↦ 0` is a bounded `ℱ`-stopping time on `[0, T]`. -/
theorem isBoundedStoppingTime_zero (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    IsBoundedStoppingTime ℱ T (fun _ : Ω ↦ (0 : ℝ≥0)) := isBoundedStoppingTime_const ℱ zero_le

end BoundedStoppingTime

section KrylovSpaces

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Extended $p$-th power norm $\|f\|_{\mathbb{L}^p(\tau)}^p$ on $(0, \tau] \times \mathbb{R}^d$. -/
noncomputable def krylovLpENormPow (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) (p : ℝ)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) (τ ω),
    (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖f t ω x‖ₑ ^ p) ∂nnvolume ∂P

/-- Definitional formula for `krylovLpENormPow`. -/
theorem krylovLpENormPow_def (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) (p : ℝ)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) :
    krylovLpENormPow P τ p f = ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) (τ ω),
      (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖f t ω x‖ₑ ^ p) ∂nnvolume ∂P := rfl

/-- `krylovLpENormPow` vanishes on the zero field for `0 < p`. -/
@[simp] theorem krylovLpENormPow_zero (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) {p : ℝ} (hp : 0 < p) :
    krylovLpENormPow P τ p (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  simp [krylovLpENormPow_def, ENNReal.zero_rpow_of_pos hp]

/-- Pointwise enorm monotonicity of `krylovLpENormPow` for `0 ≤ p`. -/
theorem krylovLpENormPow_mono_le (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    {f g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ ω, ∀ t ∈ Set.Ioc (0 : ℝ≥0) (τ ω), ∀ x, ‖f t ω x‖ₑ ≤ ‖g t ω x‖ₑ) :
    krylovLpENormPow P τ p f ≤ krylovLpENormPow P τ p g :=
  lintegral_mono fun ω ↦ setLIntegral_mono' measurableSet_Ioc fun t ht ↦
    lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hfg ω t ht x) hp

/-- Stopping-time monotonicity of `krylovLpENormPow`. -/
theorem krylovLpENormPow_mono_stoppingTime (P : @Measure Ω mΩ) {τ₁ τ₂ : Ω → ℝ≥0}
    (hτ : ∀ ω, τ₁ ω ≤ τ₂ ω) (p : ℝ) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) :
    krylovLpENormPow P τ₁ p f ≤ krylovLpENormPow P τ₂ p f :=
  lintegral_mono fun ω ↦ lintegral_mono_set (Set.Ioc_subset_Ioc_right (hτ ω))

/-- `krylovLpENormPow P τ p f = 0` implies a.e. vanishing on $(0, \tau] \times \mathbb{R}^d$. -/
theorem ae_eq_zero_of_krylovLpENormPow_eq_zero {P : @Measure Ω mΩ} {τ : Ω → ℝ≥0} {p : ℝ}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm₁ : AEMeasurable (fun ω ↦ ∫⁻ t in Set.Ioc (0 : ℝ≥0) (τ ω),
      (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖f t ω x‖ₑ ^ p) ∂nnvolume) P)
    (hm₂ : ∀ ω, AEMeasurable (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖f t ω x‖ₑ ^ p)
      (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))))
    (hf : ∀ t ω, AEStronglyMeasurable (f t ω) volume) (h0 : krylovLpENormPow P τ p f = 0) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, f t ω x = 0 := by
  filter_upwards [(lintegral_eq_zero_iff' hm₁).mp h0] with ω hω0
  filter_upwards [(lintegral_eq_zero_iff' (hm₂ ω)).mp hω0] with t ht0
  filter_upwards [(lintegral_eq_zero_iff' ((hf t ω).eNorm.pow_const p)).mp ht0] with x hx0
  exact eNorm_eq_zero.mp (by_contra fun hne ↦
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) eNorm_ne_top).ne' hx0)

/-- Extended $p$-th power $\mathbb{L}^p(\tau; \ell^2)$ norm on $(0, \tau] \times \mathbb{R}^d$. -/
noncomputable def krylovLpSeqENormPow (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) (p : ℝ)
    (g : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) (τ ω),
    (∫⁻ x : EuclideanSpace ℝ (Fin d), (∑' k : ℕ, ‖g t ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ∂nnvolume ∂P

/-- Definitional formula for `krylovLpSeqENormPow`. -/
theorem krylovLpSeqENormPow_def (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) (p : ℝ)
    (g : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    krylovLpSeqENormPow P τ p g = ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) (τ ω),
      (∫⁻ x : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖g t ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ∂nnvolume ∂P := rfl

/-- `krylovLpSeqENormPow` vanishes on the zero sequence field for `0 < p`. -/
@[simp] theorem krylovLpSeqENormPow_zero (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) {p : ℝ} (hp : 0 < p) :
    krylovLpSeqENormPow P τ p (0 : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  simp [krylovLpSeqENormPow_def, ENNReal.zero_rpow_of_pos (half_pos hp)]

/-- Membership $f \in \mathbb{L}^p(\tau)$ on $(0, \tau] \times \mathbb{R}^d$, requiring joint a.e.
strong measurability on `ℝ≥0 × Ω × ℝ^d`, section-wise spatial measurability, and finite norm. -/
def MemKrylovLp (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) (T : ℝ≥0) (τ : Ω → ℝ≥0)
    (p : ℝ) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  1 ≤ p ∧ IsBoundedStoppingTime ℱ T τ ∧
    AEStronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ f q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)) ∧
    (∀ t ω, AEStronglyMeasurable (f t ω) volume) ∧ krylovLpENormPow P τ p f < ⊤

/-- Characterization equivalence for `MemKrylovLp`. -/
@[simp, grind =] theorem memKrylovLp_iff {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {T : ℝ≥0}
    {τ : Ω → ℝ≥0} {p : ℝ} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} :
    MemKrylovLp ℱ P T τ p f ↔ 1 ≤ p ∧ IsBoundedStoppingTime ℱ T τ ∧
      AEStronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ f q.1 q.2.1 q.2.2)
        (nnvolume.prod (P.prod volume)) ∧
      (∀ t ω, AEStronglyMeasurable (f t ω) volume) ∧ krylovLpENormPow P τ p f < ⊤ := Iff.rfl

/-- The zero field belongs to $\mathbb{L}^p(\tau)$ for `1 ≤ p` and bounded `τ`. -/
theorem memKrylovLp_zero {ℱ : Filtration ℝ≥0 mΩ} (P : @Measure Ω mΩ) {T : ℝ≥0} {τ : Ω → ℝ≥0}
    {p : ℝ} (hp : 1 ≤ p) (hτ : IsBoundedStoppingTime ℱ T τ) :
    MemKrylovLp ℱ P T τ p (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨hp, hτ, aestronglyMeasurable_const, fun _ _ ↦ aestronglyMeasurable_const, by
    rw [krylovLpENormPow_zero P τ (zero_lt_one.trans_le hp)]; exact ENNReal.zero_lt_top⟩

/-- Membership $g \in \mathbb{L}^p(\tau; \ell^2)$ on $(0, \tau] \times \mathbb{R}^d$, requiring
mode-wise joint a.e. strong measurability, section-wise spatial measurability, and finite norm. -/
def MemKrylovLpSeq (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) (T : ℝ≥0) (τ : Ω → ℝ≥0)
    (p : ℝ) (g : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  1 ≤ p ∧ IsBoundedStoppingTime ℱ T τ ∧
    (∀ k : ℕ, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ g q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume))) ∧
    (∀ t ω k, AEStronglyMeasurable (g t ω k) volume) ∧ krylovLpSeqENormPow P τ p g < ⊤

/-- Characterization equivalence for `MemKrylovLpSeq`. -/
@[simp, grind =] theorem memKrylovLpSeq_iff {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {T : ℝ≥0}
    {τ : Ω → ℝ≥0} {p : ℝ} {g : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ} :
    MemKrylovLpSeq ℱ P T τ p g ↔ 1 ≤ p ∧ IsBoundedStoppingTime ℱ T τ ∧
      (∀ k : ℕ, AEStronglyMeasurable
        (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ g q.1 q.2.1 k q.2.2)
        (nnvolume.prod (P.prod volume))) ∧
      (∀ t ω k, AEStronglyMeasurable (g t ω k) volume) ∧ krylovLpSeqENormPow P τ p g < ⊤ := Iff.rfl

/-- The zero sequence field belongs to $\mathbb{L}^p(\tau; \ell^2)$ for `1 ≤ p` and bounded `τ`. -/
theorem memKrylovLpSeq_zero {ℱ : Filtration ℝ≥0 mΩ} (P : @Measure Ω mΩ) {T : ℝ≥0} {τ : Ω → ℝ≥0}
    {p : ℝ} (hp : 1 ≤ p) (hτ : IsBoundedStoppingTime ℱ T τ) :
    MemKrylovLpSeq ℱ P T τ p (0 : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨hp, hτ, fun _ ↦ aestronglyMeasurable_const, fun _ _ _ ↦ aestronglyMeasurable_const, by
    rw [krylovLpSeqENormPow_zero P τ (zero_lt_one.trans_le hp)]; exact ENNReal.zero_lt_top⟩

/-- Order-`s` Bessel-potential lift on $\llbracket 0, \tau \rrbracket$:
$v = G_s * g$ a.e. in `(ω, t, x)` on `(0, τ(ω)] × ℝ^d` for `0 < s`, and $v = g$ a.e. for
`s ≤ 0`. -/
def IsBesselPotentialLift (P : @Measure Ω mΩ) (s : ℝ)
    (v g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) (τ : Ω → ℝ≥0) : Prop :=
  if 0 < s then
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))), ∀ᵐ x ∂volume,
      v t ω x = besselPotentialOp s (g t ω) x
  else
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))), ∀ᵐ x ∂volume,
      v t ω x = g t ω x

/-- Definitional formula for `IsBesselPotentialLift`. -/
theorem isBesselPotentialLift_def (P : @Measure Ω mΩ) (s : ℝ)
    (v g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) (τ : Ω → ℝ≥0) :
    IsBesselPotentialLift P s v g τ = (if 0 < s then
      ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))), ∀ᵐ x ∂volume,
        v t ω x = besselPotentialOp s (g t ω) x
    else
      ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))), ∀ᵐ x ∂volume,
        v t ω x = g t ω x) := rfl

/-- Characterization of `IsBesselPotentialLift` for `0 < s`. -/
theorem isBesselPotentialLift_of_pos {P : @Measure Ω mΩ} {s : ℝ} (hs : 0 < s)
    {v g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {τ : Ω → ℝ≥0} :
    IsBesselPotentialLift P s v g τ ↔
      ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))), ∀ᵐ x ∂volume,
        v t ω x = besselPotentialOp s (g t ω) x := by
  rw [isBesselPotentialLift_def, ite_eq_left hs]

/-- Characterization of `IsBesselPotentialLift` for `s ≤ 0`. -/
theorem isBesselPotentialLift_of_nonpos {P : @Measure Ω mΩ} {s : ℝ} (hs : s ≤ 0)
    {v g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {τ : Ω → ℝ≥0} :
    IsBesselPotentialLift P s v g τ ↔
      ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))), ∀ᵐ x ∂volume,
        v t ω x = g t ω x := by
  rw [isBesselPotentialLift_def, ite_eq_right (not_lt.mpr hs)]

/-- The zero field lifts the zero field at every order `s : ℝ`. -/
@[simp] theorem isBesselPotentialLift_zero (P : @Measure Ω mΩ) (s : ℝ) (τ : Ω → ℝ≥0) :
    IsBesselPotentialLift P s (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) 0 τ := by
  by_cases hs : 0 < s
  · exact (isBesselPotentialLift_of_pos hs).mpr (.of_forall fun _ ↦ .of_forall fun _ ↦
      .of_forall fun x ↦ by simp)
  · exact (isBesselPotentialLift_of_nonpos (not_lt.mp hs)).mpr
      (.of_forall fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)

/-- Membership $v \in \mathcal{H}_p^s(\tau)$ ($s \ge 0$) in Krylov's Bessel-potential space. -/
def MemKrylovHp (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) (T : ℝ≥0) (τ : Ω → ℝ≥0)
    (p s : ℝ) (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ s ∧ ∃ g, MemKrylovLp ℱ P T τ p g ∧ IsBesselPotentialLift P s v g τ

/-- Characterization equivalence for `MemKrylovHp`. -/
@[simp, grind =] theorem memKrylovHp_iff {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {T : ℝ≥0}
    {τ : Ω → ℝ≥0} {p s : ℝ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} :
    MemKrylovHp ℱ P T τ p s v ↔
      0 ≤ s ∧ ∃ g, MemKrylovLp ℱ P T τ p g ∧ IsBesselPotentialLift P s v g τ := Iff.rfl

/-- The zero field belongs to $\mathcal{H}_p^s(\tau)$ for `0 ≤ s`, `1 ≤ p`, and bounded `τ`. -/
theorem memKrylovHp_zero {ℱ : Filtration ℝ≥0 mΩ} (P : @Measure Ω mΩ) {T : ℝ≥0} {τ : Ω → ℝ≥0}
    {p s : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s) (hτ : IsBoundedStoppingTime ℱ T τ) :
    MemKrylovHp ℱ P T τ p s (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨hs, 0, memKrylovLp_zero P hp hτ, isBesselPotentialLift_zero P s τ⟩

/-- Extended $p$-th power Krylov Bessel-potential norm $\|v\|_{\mathcal{H}_p^s(\tau)}^p$. -/
noncomputable def krylovHpENormPow (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) (p s : ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ g,
    AEStronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ g q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)) ∧
    (∀ t ω, AEStronglyMeasurable (g t ω) volume) ∧
    IsBesselPotentialLift P s v g τ ∧ r = krylovLpENormPow P τ p g}

/-- Definitional formula for `krylovHpENormPow`. -/
theorem krylovHpENormPow_def (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) (p s : ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) :
    krylovHpENormPow P τ p s v = sInf {r : ℝ≥0∞ | ∃ g,
      AEStronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ g q.1 q.2.1 q.2.2)
        (nnvolume.prod (P.prod volume)) ∧
      (∀ t ω, AEStronglyMeasurable (g t ω) volume) ∧
      IsBesselPotentialLift P s v g τ ∧ r = krylovLpENormPow P τ p g} := rfl

/-! ### standard Lean axioms Young contractivity embedding -/

/-- **standard Lean axioms Young contractivity embedding**: for `0 ≤ s` and `1 ≤ p`,
$\|v\|_{\mathbb{L}^p(\tau)}^p \le \|v\|_{\mathcal{H}_p^s(\tau)}^p$. -/
theorem krylovLpENormPow_le_krylovHpENormPow (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0)
    {p s : ℝ} (hs : 0 ≤ s) (hp : 1 ≤ p) (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) :
    krylovLpENormPow P τ p v ≤ krylovHpENormPow P τ p s v := by
  refine le_sInf ?_; rintro r ⟨g, _, hg, hlift, rfl⟩
  rcases hs.eq_or_lt with rfl | hs_pos
  · refine lintegral_mono_ae (((isBesselPotentialLift_of_nonpos le_rfl).mp hlift).mono
      fun ω hω ↦ lintegral_mono_ae (hω.mono fun t ht ↦ ?_))
    exact (lintegral_congr_ae (ht.mono fun x hx ↦ congrArg (fun r : ℝ ↦ ‖r‖ₑ ^ p) hx)).le
  · refine lintegral_mono_ae (((isBesselPotentialLift_of_pos hs_pos).mp hlift).mono
      fun ω hω ↦ lintegral_mono_ae (hω.mono fun t ht ↦ ?_))
    rw [lintegral_congr_ae (ht.mono fun x hx ↦ congrArg (fun r : ℝ ↦ ‖r‖ₑ ^ p) hx)]
    exact lintegral_enorm_besselPotentialOp_rpow_le hs_pos hp (hg t ω)

/-- Any jointly and spatially a.e. strongly measurable field in $\mathcal{H}_p^s(\tau)$ lies in
$\mathbb{L}^p(\tau)$. -/
theorem memKrylovLp_of_memKrylovHp {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {T : ℝ≥0}
    {τ : Ω → ℝ≥0} {p s : ℝ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : MemKrylovHp ℱ P T τ p s v)
    (hm_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ v q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hm : ∀ t ω, AEStronglyMeasurable (v t ω) volume) :
    MemKrylovLp ℱ P T τ p v := by
  rcases hv with ⟨hs, g, ⟨hp, hτ, hg_joint, hg_meas, hg_fin⟩, hlift⟩
  exact ⟨hp, hτ, hm_joint, hm, ((krylovLpENormPow_le_krylovHpENormPow P τ hs hp v).trans
    (sInf_le ⟨g, hg_joint, hg_meas, hlift, rfl⟩)).trans_lt hg_fin⟩

/-- `krylovHpENormPow` vanishes on the zero field for every `0 < p`. -/
@[simp] theorem krylovHpENormPow_zero (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) {p : ℝ} (s : ℝ)
    (hp : 0 < p) : krylovHpENormPow P τ p s (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) = 0 :=
  le_antisymm ((show krylovHpENormPow P τ p s 0 ≤ krylovLpENormPow P τ p 0 from
    sInf_le ⟨0, aestronglyMeasurable_const, fun _ _ ↦ aestronglyMeasurable_const,
      isBesselPotentialLift_zero P s τ, rfl⟩).trans_eq (krylovLpENormPow_zero P τ hp))
    (zero_le (a := _))

end KrylovSpaces

/-! ### Zero-initial-value linear parabolic weak SPDEs and space-time Hölder regularity -/

section TestAndHolder

/-- Smooth compactly supported test function predicate $C_c^\infty(\mathbb{R}^d)$. -/
def IsCompactSmoothTest {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- Definitional formula for `IsCompactSmoothTest`. -/
theorem isCompactSmoothTest_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCompactSmoothTest φ = (ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) := rfl

/-- Characterization equivalence for `IsCompactSmoothTest`. -/
@[simp, grind =] theorem isCompactSmoothTest_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCompactSmoothTest φ ↔ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ := Iff.rfl

/-- The zero function is a compactly supported smooth test function. -/
theorem isCompactSmoothTest_zero (d : ℕ) :
    IsCompactSmoothTest (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero⟩

/-- Positive witness: in every dimension `d`, there exists `φ ∈ C_c^∞(ℝ^d)` with `φ 0 = 1`. -/
theorem exists_isCompactSmoothTest_nontrivial (d : ℕ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsCompactSmoothTest φ ∧ φ 0 = 1 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  exact ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)⟩

/-- Negative witness: the constant-one function on `ℝ¹` fails `IsCompactSmoothTest`. -/
theorem not_isCompactSmoothTest_const_one :
    ¬ IsCompactSmoothTest (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall
    (c := (0 : EuclideanSpace ℝ (Fin 1))).mp h.2.isBounded
  have hb := hR (subset_tsupport (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))
    (Function.mem_support.mpr one_ne_zero : PiLp.single 2 (0 : Fin 1) (max R 0 + 1) ∈ _))
  rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hb
  linarith [le_max_left R 0]

/-- Uniform boundedness and space-time `α`-Hölder continuity on `[0, T] × ℝ^d` relative to
`dist z₁.1 z₂.1 + dist z₁.2 z₂.2`. -/
def HasFiniteSpaceTimeHolder {d : ℕ} (T : ℝ≥0) (α : ℝ≥0)
    (w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∃ M : ℝ, ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), z.1 ≤ T → |w z| ≤ M) ∧
    (∃ L : ℝ, ∀ z₁ z₂ : ℝ≥0 × EuclideanSpace ℝ (Fin d), z₁.1 ≤ T → z₂.1 ≤ T →
      |w z₁ - w z₂| ≤ L * (dist z₁.1 z₂.1 + dist z₁.2 z₂.2) ^ (α : ℝ))

/-- Characterization equivalence for `HasFiniteSpaceTimeHolder`. -/
@[simp, grind =] theorem hasFiniteSpaceTimeHolder_iff {d : ℕ} {T : ℝ≥0} {α : ℝ≥0}
    {w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} :
    HasFiniteSpaceTimeHolder T α w ↔
      (∃ M : ℝ, ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), z.1 ≤ T → |w z| ≤ M) ∧
        (∃ L : ℝ, ∀ z₁ z₂ : ℝ≥0 × EuclideanSpace ℝ (Fin d), z₁.1 ≤ T → z₂.1 ≤ T →
          |w z₁ - w z₂| ≤ L * (dist z₁.1 z₂.1 + dist z₁.2 z₂.2) ^ (α : ℝ)) := Iff.rfl

/-- Projection to uniform boundedness on `[0, T] × ℝ^d` from `HasFiniteSpaceTimeHolder`. -/
theorem HasFiniteSpaceTimeHolder.exists_bound {d : ℕ} {T α : ℝ≥0}
    {w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hw : HasFiniteSpaceTimeHolder T α w) :
    ∃ M : ℝ, ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), z.1 ≤ T → |w z| ≤ M := hw.1

end TestAndHolder

section WeakSPDE

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Polynomial temperedness of `v` up to stopping time `τ`: a.s. there exist `N : ℕ` and `C : ℝ`
with $|v_t(\omega, x)| \le C (1 + \|x\|^2)^N$ for all `t ≤ τ ω` and `x`. -/
def IsPolynomiallyTemperedField (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∃ N : ℕ, ∃ C : ℝ, ∀ t ≤ τ ω, ∀ x : EuclideanSpace ℝ (Fin d),
    |v t ω x| ≤ C * (1 + ‖x‖ ^ 2) ^ N

/-- Characterization equivalence for `IsPolynomiallyTemperedField`. -/
@[simp, grind =] theorem isPolynomiallyTemperedField_iff {P : @Measure Ω mΩ} {τ : Ω → ℝ≥0}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPolynomiallyTemperedField P τ v ↔
      ∀ᵐ ω ∂P, ∃ N : ℕ, ∃ C : ℝ, ∀ t ≤ τ ω, ∀ x : EuclideanSpace ℝ (Fin d),
        |v t ω x| ≤ C * (1 + ‖x‖ ^ 2) ^ N := Iff.rfl

/-- The zero field is polynomially tempered up to any stopping time `τ`. -/
theorem isPolynomiallyTemperedField_zero (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) :
    IsPolynomiallyTemperedField P τ (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) :=
  .of_forall fun _ ↦ ⟨0, 0, fun _ _ _ ↦ by simp⟩

/-- **Zero-initial-value linear parabolic weak SPDE solution predicate** on
$\llbracket 0, \tau \rrbracket \times \mathbb{R}^d$ for
$\partial_t v = \Delta v + \kappa + \mathrm{div}\, f + \sum_k \sigma^{(1)}_k \dot{\beta}^k +
\sum_k \sigma^{(2)}_k \dot{w}^k$. -/
def IsKrylovWeakSPDESolution (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
    (T : ℝ≥0) (τ : Ω → ℝ≥0) (β w : ℕ → ℝ≥0 → Ω → ℝ)
    (κ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  @IsProbabilityMeasure Ω mΩ P ∧ 0 < T ∧ IsBoundedStoppingTime ℱ T τ ∧
    IsCylindricalPreBrownian ℱ (Sum.elim β w) P ∧
    (∀ k ω, Continuous (fun t ↦ β k t ω) ∧ Continuous (fun t ↦ w k t ω)) ∧
    (∀ ω x, v 0 ω x = 0) ∧
    StronglyMeasurable (fun p : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ v p.1 p.2.1 p.2.2) ∧
    IsPolynomiallyTemperedField P τ v ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsCompactSmoothTest φ →
      IsCylindricalWienerIntegral ℱ P T β (fun s ω k ↦ ∫ x, σ₁ s ω k x * φ x) (I₁ φ) ∧
      IsCylindricalWienerIntegral ℱ P T w (fun s ω k ↦ ∫ x, σ₂ s ω k x * φ x) (I₂ φ) ∧
      (∀ s ≤ T, ∀ ω,
        (∀ k : ℕ, Integrable (fun x ↦ σ₁ s ω k x * φ x) volume ∧
          Integrable (fun x ↦ σ₂ s ω k x * φ x) volume) ∧
        Integrable (fun x ↦ v s ω x * φ x) volume ∧
        Integrable (fun x ↦ v s ω x * Δ φ x) volume ∧
        Integrable (fun x ↦ κ s ω x * φ x) volume ∧
        Integrable (fun x ↦ fderiv ℝ φ x (f s ω x)) volume) ∧
      ∀ t ≤ T, ∀ᵐ ω ∂P,
        IntegrableOn (fun s ↦ (∫ x, v s ω x * Δ φ x) +
          (∫ x, κ s ω x * φ x) - (∫ x, fderiv ℝ φ x (f s ω x)))
          (Set.Ioc (0 : ℝ≥0) (min t (τ ω))) nnvolume ∧
        (∫ x, v (min t (τ ω)) ω x * φ x) =
          (∫ s in Set.Ioc (0 : ℝ≥0) (min t (τ ω)), ((∫ x, v s ω x * Δ φ x) +
            (∫ x, κ s ω x * φ x) - (∫ x, fderiv ℝ φ x (f s ω x))) ∂nnvolume) +
            I₁ φ (min t (τ ω)) ω + I₂ φ (min t (τ ω)) ω

/-- Lifted Bessel-potential $\mathbb{L}^p(\tau)$ / $\mathbb{L}^p(\tau; \ell^2)$ integrability
hypothesis at fractional shift `δ` for `(κ, f, σ₁, σ₂)`, including a.e. spatial integrability of
all Bessel convolution integrands. -/
def HasIntegrableKrylovBesselPotentials (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
    (T : ℝ≥0) (τ : Ω → ℝ≥0) (p δ : ℝ) (κ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemKrylovLp ℱ P T τ p (fun s ω ↦ besselPotentialOp (1 + δ) (κ s ω)) ∧
    MemKrylovLp ℱ P T τ p (fun s ω ↦ besselGradPotentialOp (1 + δ) (f s ω)) ∧
    MemKrylovLpSeq ℱ P T τ p (fun s ω k ↦ besselPotentialOp δ (σ₁ s ω k)) ∧
    MemKrylovLpSeq ℱ P T τ p (fun s ω k ↦ besselPotentialOp δ (σ₂ s ω k)) ∧
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y ↦ besselKernel (1 + δ) (x - y) * κ s ω y) volume ∧
        Integrable (fun y ↦ fderiv ℝ (besselKernel (1 + δ)) (x - y) (f s ω y)) volume ∧
        (∀ k : ℕ, Integrable (fun y ↦ besselKernel δ (x - y) * σ₁ s ω k y) volume) ∧
        (∀ k : ℕ, Integrable (fun y ↦ besselKernel δ (x - y) * σ₂ s ω k y) volume)

/-- Total lifted right-hand-side extended $p$-th power norm of `(κ, f, σ₁, σ₂)` at shift `δ`. -/
noncomputable def krylovRhsENormPow (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) (p δ : ℝ)
    (κ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  krylovLpENormPow P τ p (fun s ω ↦ besselPotentialOp (1 + δ) (κ s ω)) +
    krylovLpENormPow P τ p (fun s ω ↦ besselGradPotentialOp (1 + δ) (f s ω)) +
    krylovLpSeqENormPow P τ p (fun s ω k ↦ besselPotentialOp δ (σ₁ s ω k)) +
    krylovLpSeqENormPow P τ p (fun s ω k ↦ besselPotentialOp δ (σ₂ s ω k))

section WeakSPDEAPI

variable {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {T : ℝ≥0} {τ : Ω → ℝ≥0} {p δ : ℝ}
  {β w : ℕ → ℝ≥0 → Ω → ℝ} {κ v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
  {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
  {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}

/-- Characterization equivalence for `IsKrylovWeakSPDESolution`. -/
@[grind =] theorem isKrylovWeakSPDESolution_iff :
    IsKrylovWeakSPDESolution ℱ P T τ β w κ f σ₁ σ₂ I₁ I₂ v ↔
      @IsProbabilityMeasure Ω mΩ P ∧ 0 < T ∧ IsBoundedStoppingTime ℱ T τ ∧
        IsCylindricalPreBrownian ℱ (Sum.elim β w) P ∧
        (∀ k ω, Continuous (fun t ↦ β k t ω) ∧ Continuous (fun t ↦ w k t ω)) ∧
        (∀ ω x, v 0 ω x = 0) ∧
        StronglyMeasurable (fun p : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ v p.1 p.2.1 p.2.2) ∧
        IsPolynomiallyTemperedField P τ v ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsCompactSmoothTest φ →
          IsCylindricalWienerIntegral ℱ P T β (fun s ω k ↦ ∫ x, σ₁ s ω k x * φ x) (I₁ φ) ∧
          IsCylindricalWienerIntegral ℱ P T w (fun s ω k ↦ ∫ x, σ₂ s ω k x * φ x) (I₂ φ) ∧
          (∀ s ≤ T, ∀ ω,
            (∀ k : ℕ, Integrable (fun x ↦ σ₁ s ω k x * φ x) volume ∧
              Integrable (fun x ↦ σ₂ s ω k x * φ x) volume) ∧
            Integrable (fun x ↦ v s ω x * φ x) volume ∧
            Integrable (fun x ↦ v s ω x * Δ φ x) volume ∧
            Integrable (fun x ↦ κ s ω x * φ x) volume ∧
            Integrable (fun x ↦ fderiv ℝ φ x (f s ω x)) volume) ∧
          ∀ t ≤ T, ∀ᵐ ω ∂P,
            IntegrableOn (fun s ↦ (∫ x, v s ω x * Δ φ x) +
              (∫ x, κ s ω x * φ x) - (∫ x, fderiv ℝ φ x (f s ω x)))
              (Set.Ioc (0 : ℝ≥0) (min t (τ ω))) nnvolume ∧
            (∫ x, v (min t (τ ω)) ω x * φ x) =
              (∫ s in Set.Ioc (0 : ℝ≥0) (min t (τ ω)), ((∫ x, v s ω x * Δ φ x) +
                (∫ x, κ s ω x * φ x) - (∫ x, fderiv ℝ φ x (f s ω x))) ∂nnvolume) +
                I₁ φ (min t (τ ω)) ω + I₂ φ (min t (τ ω)) ω := Iff.rfl

/-- A Krylov weak SPDE solution carries a bounded stopping time `τ ≤ T`. -/
theorem IsKrylovWeakSPDESolution.isBoundedStoppingTime
    (hv : IsKrylovWeakSPDESolution ℱ P T τ β w κ f σ₁ σ₂ I₁ I₂ v) :
    IsBoundedStoppingTime ℱ T τ := hv.2.2.1

/-- Every Krylov weak SPDE solution is jointly strongly measurable on `ℝ≥0 × Ω × ℝ^d`. -/
theorem IsKrylovWeakSPDESolution.stronglyMeasurable_joint
    (hv : IsKrylovWeakSPDESolution ℱ P T τ β w κ f σ₁ σ₂ I₁ I₂ v) :
    StronglyMeasurable (fun p : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ v p.1 p.2.1 p.2.2) :=
  hv.2.2.2.2.2.2.1

/-- Every Krylov weak SPDE solution is spatially a.e. strongly measurable at each `(t, ω)`. -/
theorem IsKrylovWeakSPDESolution.aestronglyMeasurable
    (hv : IsKrylovWeakSPDESolution ℱ P T τ β w κ f σ₁ σ₂ I₁ I₂ v) :
    ∀ t ω, AEStronglyMeasurable (v t ω) volume := fun _ _ ↦
  (hv.stronglyMeasurable_joint.comp_measurable
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable

/-- Characterization equivalence for `HasIntegrableKrylovBesselPotentials`. -/
@[simp, grind =] theorem hasIntegrableKrylovBesselPotentials_iff :
    HasIntegrableKrylovBesselPotentials ℱ P T τ p δ κ f σ₁ σ₂ ↔
      MemKrylovLp ℱ P T τ p (fun s ω ↦ besselPotentialOp (1 + δ) (κ s ω)) ∧
        MemKrylovLp ℱ P T τ p (fun s ω ↦ besselGradPotentialOp (1 + δ) (f s ω)) ∧
        MemKrylovLpSeq ℱ P T τ p (fun s ω k ↦ besselPotentialOp δ (σ₁ s ω k)) ∧
        MemKrylovLpSeq ℱ P T τ p (fun s ω k ↦ besselPotentialOp δ (σ₂ s ω k)) ∧
        ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
          ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
            Integrable (fun y ↦ besselKernel (1 + δ) (x - y) * κ s ω y) volume ∧
            Integrable (fun y ↦ fderiv ℝ (besselKernel (1 + δ)) (x - y) (f s ω y)) volume ∧
            (∀ k : ℕ, Integrable (fun y ↦ besselKernel δ (x - y) * σ₁ s ω k y) volume) ∧
            (∀ k : ℕ, Integrable (fun y ↦ besselKernel δ (x - y) * σ₂ s ω k y) volume) := Iff.rfl

/-- Definitional formula for `krylovRhsENormPow`. -/
theorem krylovRhsENormPow_def : krylovRhsENormPow P τ p δ κ f σ₁ σ₂ =
    krylovLpENormPow P τ p (fun s ω ↦ besselPotentialOp (1 + δ) (κ s ω)) +
      krylovLpENormPow P τ p (fun s ω ↦ besselGradPotentialOp (1 + δ) (f s ω)) +
      krylovLpSeqENormPow P τ p (fun s ω k ↦ besselPotentialOp δ (σ₁ s ω k)) +
      krylovLpSeqENormPow P τ p (fun s ω k ↦ besselPotentialOp δ (σ₂ s ω k)) := rfl

end WeakSPDEAPI

private lemma besselPotentialOp_zero_field (r : ℝ) : (fun (s : ℝ≥0) (ω : Ω) ↦
    besselPotentialOp r ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) s ω)) = 0 := by
  ext s ω x; exact besselPotentialOp_zero r x

private lemma besselGradPotentialOp_zero_field (r : ℝ) : (fun (s : ℝ≥0) (ω : Ω) ↦
    besselGradPotentialOp r
      ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) s ω)) = 0 := by
  ext s ω x; exact besselGradPotentialOp_zero r x

private lemma besselPotentialOp_zero_seq (r : ℝ) : (fun (s : ℝ≥0) (ω : Ω) (k : ℕ) ↦
    besselPotentialOp r ((0 : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ) s ω k)) = 0 := by
  ext s ω k x; exact besselPotentialOp_zero r x

/-- Zero right-hand-side coefficients satisfy `HasIntegrableKrylovBesselPotentials` for `1 ≤ p`
and bounded `τ`. -/
theorem hasIntegrableKrylovBesselPotentials_zero {ℱ : Filtration ℝ≥0 mΩ} (P : @Measure Ω mΩ)
    {T : ℝ≥0} {τ : Ω → ℝ≥0} {p : ℝ} (δ : ℝ) (hp : 1 ≤ p) (hτ : IsBoundedStoppingTime ℱ T τ) :
    HasIntegrableKrylovBesselPotentials (d := d) ℱ P T τ p δ 0 0 0 0 := by
  rw [hasIntegrableKrylovBesselPotentials_iff, besselPotentialOp_zero_field,
    besselGradPotentialOp_zero_field, besselPotentialOp_zero_seq]
  exact ⟨memKrylovLp_zero P hp hτ, memKrylovLp_zero P hp hτ,
    memKrylovLpSeq_zero P hp hτ, memKrylovLpSeq_zero P hp hτ,
    .of_forall fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦
      ⟨by simp, by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

/-- `krylovRhsENormPow` vanishes when all four coefficients are zero (`0 < p`). -/
@[simp] theorem krylovRhsENormPow_zero (P : @Measure Ω mΩ) (τ : Ω → ℝ≥0) {p : ℝ} (δ : ℝ)
    (hp : 0 < p) : krylovRhsENormPow (d := d) P τ p δ 0 0 0 0 = 0 := by
  rw [krylovRhsENormPow_def, besselPotentialOp_zero_field, besselGradPotentialOp_zero_field,
    besselPotentialOp_zero_seq, krylovLpENormPow_zero P τ hp, krylovLpSeqENormPow_zero P τ hp]
  simp

end WeakSPDE

/-! ### Base-case (under standard Lean axioms) witnesses and sharpness counterexamples (unmarked) -/

section StandardAxiomsWitnesses

private lemma isCylindricalWienerIntegral_zero_mul {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} [IsProbabilityMeasure P] {T : ℝ≥0}
    {β : ℕ → ℝ≥0 → Ω → ℝ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCylindricalWienerIntegral ℱ P T β
      (fun s ω k ↦ ∫ x, (0 : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ) s ω k x * φ x)
      ((0 : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ) φ) := by
  rw [show (fun s ω k ↦ ∫ x, (0 : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ) s ω k x * φ x) = 0
    by ext; simp]
  exact isCylindricalWienerIntegral_zero

/-- Base case 1 for Krylov analytic $L^p$ regularity: `v = 0` with zero forcing satisfies
`IsKrylovWeakSPDESolution`, `HasIntegrableKrylovBesselPotentials`, `MemKrylovHp`, and the
$\mathcal{H}_p^{1-\delta}(\tau)$ bound for all `d`, `p ≥ 2`, `δ ≤ 1`, `T > 0`, and `C : ℝ≥0`. -/
theorem krylov_analytic_lp_baseCase_zero (d : ℕ) {p δ : ℝ} {T : ℝ≥0}
    (hp : 2 ≤ p) (hδ₁ : δ ≤ 1) (hT : 0 < T) (C : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ), Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧
        @IsKrylovWeakSPDESolution d Ω mΩ ℱ P T (fun _ ↦ T) β w 0 0 0 0 0 0 0 ∧
        @HasIntegrableKrylovBesselPotentials d Ω mΩ ℱ P T (fun _ ↦ T) p δ 0 0 0 0 ∧
        @MemKrylovHp d Ω mΩ ℱ P T (fun _ ↦ T) p (1 - δ) 0 ∧
        @krylovHpENormPow d Ω mΩ P (fun _ ↦ T) p (1 - δ) 0 = 0 ∧
        @krylovHpENormPow d Ω mΩ P (fun _ ↦ T) p (1 - δ) 0 ≤
          (C : ℝ≥0∞) * @krylovRhsENormPow d Ω mΩ P (fun _ ↦ T) p δ 0 0 0 0 := by
  obtain ⟨Ω, mΩ, P, ℱ, β, w, hNontriv, hProb, hBM, _, hβ_cont, hw_cont⟩ :=
    exists_indep_pair_isCylindricalPreBrownian_nat
  have hτ := isBoundedStoppingTime_self ℱ T
  refine ⟨Ω, mΩ, ℱ, P, β, w, hNontriv, hProb,
    ⟨hProb, hT, hτ, hBM, fun k ω ↦ ⟨hβ_cont k ω, hw_cont k ω⟩, fun _ _ ↦ rfl,
      stronglyMeasurable_const, isPolynomiallyTemperedField_zero P _,
      fun φ _ ↦ ⟨isCylindricalWienerIntegral_zero_mul φ, isCylindricalWienerIntegral_zero_mul φ,
        fun _ _ _ ↦ ⟨fun _ ↦ ⟨by simp, by simp⟩, by simp, by simp, by simp, by simp⟩,
        fun _ _ ↦ .of_forall fun _ ↦ ⟨by simp, by simp⟩⟩⟩,
    hasIntegrableKrylovBesselPotentials_zero P δ (by linarith) hτ,
    memKrylovHp_zero P (by linarith) (sub_nonneg.mpr hδ₁) hτ,
    krylovHpENormPow_zero P (fun _ ↦ T) (1 - δ) (by linarith),
    by rw [krylovHpENormPow_zero P (fun _ ↦ T) (1 - δ) (by linarith)]; exact zero_le (a := _)⟩

/-- Base case 1 for parabolic Sobolev–Hölder regularity: `0` satisfies
`HasFiniteSpaceTimeHolder T α 0` for all `T` and `α`. -/
theorem hasFiniteSpaceTimeHolder_zero {d : ℕ} (T α : ℝ≥0) :
    HasFiniteSpaceTimeHolder T α (0 : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨⟨0, fun _ _ ↦ by simp⟩, ⟨0, fun _ _ _ _ ↦ by simp⟩⟩

/-- Base case 2 for parabolic Sobolev–Hölder regularity: for `η ∈ C_c^∞(ℝ^d)`, `(t, x) ↦ t * η x`
satisfies `HasFiniteSpaceTimeHolder T α` for every `T : ℝ≥0` and `α ≤ 1`. -/
theorem hasFiniteSpaceTimeHolder_smoothBump {d : ℕ} (T : ℝ≥0) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsCompactSmoothTest η) :
    HasFiniteSpaceTimeHolder T α (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (z.1 : ℝ) * η z.2) := by
  obtain ⟨M₀, hM₀⟩ := hη.2.exists_bound_of_continuous hη.1.continuous
  obtain ⟨M₁, hM₁⟩ := (hη.2.fderiv ℝ).exists_bound_of_continuous (hη.1.continuous_fderiv (by simp))
  set A := max M₀ 0; set B := max M₁ 0; set K := max ((T : ℝ) * B) A; set L := max K (2 * T * A)
  have hK0 : 0 ≤ K := (le_max_right M₀ 0).trans (le_max_right _ _)
  have hη_bd : ∀ x, |η x| ≤ A := fun x ↦
    (Real.norm_eq_abs _).symm.trans_le ((hM₀ x).trans (le_max_left _ _))
  have hη_lip : ∀ x y, |η x - η y| ≤ B * dist x y := fun x y ↦ by
    simpa [Real.norm_eq_abs, dist_eq_norm] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := η) (C := B) (x := y) (y := x)
        (fun z _ ↦ (hη.1.differentiable (by simp)).differentiableAt)
        (fun z _ ↦ (hM₁ z).trans (le_max_left _ _)) trivial trivial
  have hbd : ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), z.1 ≤ T → |(z.1 : ℝ) * η z.2| ≤ (T : ℝ) * A :=
    fun z hz ↦ by
      rw [abs_mul, abs_of_nonneg z.1.coe_nonneg]
      exact mul_le_mul (NNReal.coe_le_coe.mpr hz) (hη_bd z.2) (abs_nonneg _) T.coe_nonneg
  refine ⟨⟨(T : ℝ) * A, hbd⟩, ⟨L, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩⟩
  set r := dist z₁.1 z₂.1 + dist z₁.2 z₂.2
  have hr0 : 0 ≤ r := add_nonneg dist_nonneg dist_nonneg
  have hlip : |(z₁.1 : ℝ) * η z₁.2 - (z₂.1 : ℝ) * η z₂.2| ≤ K * r := by
    rw [show (z₁.1 : ℝ) * η z₁.2 - (z₂.1 : ℝ) * η z₂.2 =
      (z₁.1 : ℝ) * (η z₁.2 - η z₂.2) + ((z₁.1 : ℝ) - (z₂.1 : ℝ)) * η z₂.2 by ring]
    calc _ ≤ (z₁.1 : ℝ) * |η z₁.2 - η z₂.2| + dist z₁.1 z₂.1 * |η z₂.2| := by
          simpa only [abs_mul, abs_of_nonneg z₁.1.coe_nonneg, NNReal.dist_eq] using
            abs_add_le ((z₁.1 : ℝ) * (η z₁.2 - η z₂.2)) (((z₁.1 : ℝ) - (z₂.1 : ℝ)) * η z₂.2)
      _ ≤ (T : ℝ) * (B * dist z₁.2 z₂.2) + dist z₁.1 z₂.1 * A := add_le_add
          (mul_le_mul (NNReal.coe_le_coe.mpr hz₁) (hη_lip z₁.2 z₂.2) (abs_nonneg _) T.coe_nonneg)
          (mul_le_mul_of_nonneg_left (hη_bd z₂.2) dist_nonneg)
      _ ≤ K * dist z₁.2 z₂.2 + K * dist z₁.1 z₂.1 := add_le_add
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
      _ = K * r := by ring
  by_cases hr1 : r ≤ 1
  · rcases hr0.eq_or_lt with hr_eq | hr_pos
    · exact (by rw [← hr_eq, mul_zero] at hlip; exact hlip : _ ≤ (0 : ℝ)).trans
        (mul_nonneg (hK0.trans (le_max_left _ _)) (Real.rpow_nonneg hr0 _))
    · have hrpow : r ≤ r ^ (α : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hα
      exact hlip.trans ((mul_le_mul_of_nonneg_left hrpow hK0).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0 _)))
  · have h2 : |(z₁.1 : ℝ) * η z₁.2 - (z₂.1 : ℝ) * η z₂.2| ≤ 2 * (T : ℝ) * A * 1 := by
      have h := (abs_sub _ _).trans (add_le_add (hbd z₁ hz₁) (hbd z₂ hz₂)); linarith
    exact h2.trans (mul_le_mul (le_max_right _ _)
      (Real.one_le_rpow (lt_of_not_ge hr1).le α.coe_nonneg) zero_le_one
      (hK0.trans (le_max_left _ _)))

/-- Base case 2 for Krylov analytic $L^p$ regularity: in every dimension `d`, $v_t(x) = t \eta(x)$
(`v 1 ≠ 0`) with $\kappa_t(x) = \eta(x) - t \Delta \eta(x)$ and zero noise satisfies
`IsKrylovWeakSPDESolution` (via Green's second identity), belongs to $\mathcal{H}_2^0(1)$, and
satisfies `HasFiniteSpaceTimeHolder 1 α` for all `α ≤ 1`. -/
theorem krylov_analytic_lp_baseCase_smoothBump (d : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ) (κ v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧ v 1 ≠ 0 ∧
        @IsKrylovWeakSPDESolution d Ω mΩ ℱ P 1 (fun _ ↦ 1) β w κ 0 0 0 0 0 v ∧
        @MemKrylovHp d Ω mΩ ℱ P 1 (fun _ ↦ 1) 2 0 v ∧
        ∀ (ω₀ : Ω) (α : ℝ≥0), (α : ℝ) ≤ 1 →
          HasFiniteSpaceTimeHolder 1 α (fun z ↦ v z.1 ω₀ z.2) := by
  obtain ⟨Ω, mΩ, P, ℱ, β, w, hNontriv, hProb, hBM, _, hβ_cont, hw_cont⟩ :=
    exists_indep_pair_isCylindricalPreBrownian_nat
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let η : EuclideanSpace ℝ (Fin d) → ℝ := b
  have hη_test : IsCompactSmoothTest η := ⟨b.contDiff, b.hasCompactSupport⟩
  let v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ x ↦ (t : ℝ) * η x
  let κ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ x ↦ η x - (t : ℝ) * Δ η x
  obtain ⟨ω₀⟩ := hNontriv.to_nonempty; have hτ := isBoundedStoppingTime_self ℱ 1
  have hv1_ne : v 1 ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 ω₀) 0
    simp [v, η, b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at hval
  have hv_meas : ∀ t ω, AEStronglyMeasurable (v t ω) volume :=
    fun _ _ ↦ (continuous_const.mul hη_test.1.continuous).aestronglyMeasurable
  have hv_joint : StronglyMeasurable
      (fun p : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ v p.1 p.2.1 p.2.2) :=
    ((NNReal.continuous_coe.measurable.comp measurable_fst).mul
      (hη_test.1.continuous.measurable.comp
        (measurable_snd.comp measurable_snd))).stronglyMeasurable
  have hv_lp : MemKrylovLp ℱ P 1 (fun _ ↦ 1) 2 v := by
    refine ⟨by norm_num, hτ, hv_joint.aestronglyMeasurable, hv_meas, ?_⟩
    have hle : krylovLpENormPow P (fun _ ↦ 1) 2 v ≤ ∫⁻ x, ‖η x‖ₑ ^ (2 : ℝ) := by
      refine (lintegral_mono fun _ ↦ setLIntegral_mono' measurableSet_Ioc fun t ht ↦
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (by
          have ht1 : ‖(t : ℝ)‖ₑ ≤ 1 := by
            rw [Real.eNorm_eq_ofReal t.coe_nonneg]
            exact ENNReal.ofReal_le_one.mpr (NNReal.coe_le_coe.mpr ht.2)
          simpa only [v, eNorm_mul] using (mul_le_mul_left ht1 ‖η x‖ₑ).trans_eq (one_mul _))
          (by norm_num)).trans_eq ?_
      rw [lintegral_const, lintegral_const, Measure.restrict_apply_univ,
        TauCeti.nnvolume_Ioc, tsub_zero, ENNReal.coe_one, mul_one, measure_univ, mul_one]
    have he := (hη_test.1.continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := 2) hη_test.2).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hη_test.1.continuous.aestronglyMeasurable, ENNReal.toReal_ofNat] at he
    exact hle.trans_lt ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp he)
  have hv_temp : IsPolynomiallyTemperedField P (fun _ ↦ 1) v := by
    obtain ⟨M₀, hM₀⟩ := hη_test.2.exists_bound_of_continuous hη_test.1.continuous
    refine .of_forall fun _ ↦ ⟨0, max M₀ 0, fun t ht x ↦ ?_⟩
    simp only [v, pow_zero, mul_one, abs_mul, abs_of_nonneg t.coe_nonneg]
    exact (mul_le_mul (NNReal.coe_le_coe.mpr ht)
      ((Real.norm_eq_abs _).symm.trans_le ((hM₀ x).trans (le_max_left _ _)))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hspde : @IsKrylovWeakSPDESolution d Ω mΩ ℱ P 1 (fun _ ↦ 1) β w κ 0 0 0 0 0 v := by
    refine ⟨hProb, zero_lt_one, hτ, hBM, fun k ω ↦ ⟨hβ_cont k ω, hw_cont k ω⟩,
      fun _ _ ↦ by simp [v], hv_joint, hv_temp, fun φ hφ ↦ ?_⟩
    have hgreen : ∫ x, η x * Δ φ x = ∫ x, Δ η x * φ x := by
      have h1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
        (hφ.1.of_le (by simp)) (hη_test.1.of_le (by simp)) hη_test.2
      have h2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
        (hη_test.1.of_le (by simp)) (hφ.1.of_le (by simp)) hφ.2
      have hsym : ∫ x, ⟪∇ φ x, ∇ η x⟫_ℝ = ∫ x, ⟪∇ η x, ∇ φ x⟫_ℝ :=
        integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
      have hcomm : ∫ x, φ x * Δ η x = ∫ x, Δ η x * φ x :=
        integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
      linarith
    have hηφ : Integrable (fun x ↦ η x * φ x) volume :=
      (hη_test.1.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hη_test.2.mul_right
    have hηΔφ : Integrable (fun x ↦ η x * Δ φ x) volume :=
      (hη_test.1.continuous.mul
        (hφ.1.of_le (by simp)).continuous_laplacian).integrable_of_hasCompactSupport
        hη_test.2.mul_right
    have hΔηφ : Integrable (fun x ↦ Δ η x * φ x) volume :=
      ((hη_test.1.of_le (by simp)).continuous_laplacian.mul
        hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
    have hpair : ∀ s : ℝ≥0, ∀ ω : Ω, (∫ x, v s ω x * Δ φ x) + (∫ x, κ s ω x * φ x) -
        (∫ x, fderiv ℝ φ x (0 : EuclideanSpace ℝ (Fin d))) = ∫ x, η x * φ x := fun s ω ↦ by
      have h1 : ∫ x, v s ω x * Δ φ x = (s : ℝ) * ∫ x, Δ η x * φ x := by
        rw [← hgreen]; simpa [v, mul_assoc] using integral_const_mul (s : ℝ) (fun x ↦ η x * Δ φ x)
      have h2 : ∫ x, κ s ω x * φ x = (∫ x, η x * φ x) - (s : ℝ) * ∫ x, Δ η x * φ x := by
        rw [show (fun x ↦ κ s ω x * φ x) = fun x ↦ η x * φ x - (s : ℝ) * (Δ η x * φ x) by
          ext x; dsimp [κ]; ring, integral_sub hηφ (hΔηφ.const_mul (s : ℝ)), integral_const_mul]
      rw [h1, h2]; simp
    refine ⟨isCylindricalWienerIntegral_zero_mul φ, isCylindricalWienerIntegral_zero_mul φ,
      fun s _ ω ↦ ⟨fun _ ↦ ⟨by simp, by simp⟩,
        by simpa [v, mul_assoc] using hηφ.const_mul (s : ℝ),
        by simpa [v, mul_assoc] using hηΔφ.const_mul (s : ℝ),
        by rw [show (fun x ↦ κ s ω x * φ x) = fun x ↦ η x * φ x - (s : ℝ) * (Δ η x * φ x) by
            ext x; dsimp [κ]; ring]
           exact hηφ.sub (hΔηφ.const_mul (s : ℝ)),
        by simp⟩,
      fun t ht ↦ .of_forall fun ω ↦ ?_⟩
    simp only [min_eq_left ht, Pi.zero_apply, add_zero]
    refine ⟨?_, ?_⟩
    · simp_rw [hpair _ ω]
      exact integrableOn_const (hs := by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    · rw [show ∫ x, v t ω x * φ x = (t : ℝ) * ∫ x, η x * φ x by
        simpa [v, mul_assoc] using integral_const_mul (t : ℝ) (fun x ↦ η x * φ x)]
      simp_rw [hpair _ ω]; rw [setIntegral_const, Measure.real_def, TauCeti.nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, smul_eq_mul]
  exact ⟨Ω, mΩ, ℱ, P, β, w, κ, v, hNontriv, hProb, hv1_ne, hspde,
    ⟨le_rfl, v, hv_lp, (isBesselPotentialLift_of_nonpos le_rfl).mpr
      (.of_forall fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)⟩,
    fun _ α hα ↦ hasFiniteSpaceTimeHolder_smoothBump 1 hα hη_test⟩

/-- Concrete 1D supercritical Sobolev–Hölder witness at `d = 1`, `p = 33`, `δ = 3 / 5`,
`s = 2 / 5`, `α = 1 / 10`. -/
theorem krylov_supercritical_1d_witness :
    (2 : ℝ) ≤ 33 ∧ (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 ∧ (0 : ℝ) < 2 / 5 ∧ (2 / 5 : ℝ) < 1 ∧
      (0 : ℝ) < ((1 / 10 : ℝ≥0) : ℝ) ∧ ((1 / 10 : ℝ≥0) : ℝ) < 1 ∧
      3 * ((1 / 10 : ℝ≥0) : ℝ) < (1 - (3 / 5 : ℝ)) - (((1 : ℕ) : ℝ) + 2) / 33 := by norm_num

/-- Sharpness counterexample: on `ℝ¹`, $x \mapsto \exp(\|x\|^2)$ fails
`IsPolynomiallyTemperedField` on any probability space. -/
theorem not_isPolynomiallyTemperedField_exp_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) [IsProbabilityMeasure P] (τ : Ω → ℝ≥0) :
    ¬ IsPolynomiallyTemperedField P τ
      (fun (_ : ℝ≥0) (_ : Ω) (x : EuclideanSpace ℝ (Fin 1)) ↦ Real.exp (‖x‖ ^ 2)) := by
  intro h; obtain ⟨ω, N, C, hbound⟩ := h.exists
  set u : ℝ := max 1 (max C 0 * 2 ^ N * ((N + 1).factorial : ℝ) + 1)
  have hu1 : 1 ≤ u := le_max_left _ _; have hu0 : 0 ≤ u := zero_le_one.trans hu1
  have hnx : ‖(PiLp.single 2 (0 : Fin 1) (Real.sqrt u) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = u := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg u), Real.sq_sqrt hu0]
  have hx := hbound 0 (zero_le (a := τ ω)) (PiLp.single 2 (0 : Fin 1) (Real.sqrt u))
  dsimp only at hx; rw [hnx, abs_of_pos (Real.exp_pos u)] at hx
  have hfac := Real.pow_div_factorial_le_exp u hu0 (N + 1)
  have h1u : (1 + u) ^ N ≤ 2 ^ N * u ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) N
  have hC : C * (1 + u) ^ N ≤ max C 0 * 2 ^ N * u ^ N :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left h1u (le_max_right C 0)).trans_eq (by ring))
  have hlt : max C 0 * 2 ^ N * ((N + 1).factorial : ℝ) < u :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hgt : max C 0 * 2 ^ N * u ^ N < u ^ (N + 1) / ((N + 1).factorial : ℝ) := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), pow_succ]
    have huN : 0 < u ^ N := pow_pos (zero_lt_one.trans_le hu1) N; nlinarith
  linarith

/-- On `ℝ¹`, the constant-one field has infinite `krylovLpENormPow` on `[0, 1]`. -/
theorem krylovLpENormPow_const_one_eq_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) [IsProbabilityMeasure P] :
    krylovLpENormPow P (fun _ ↦ 1) 2 (fun _ _ (_ : EuclideanSpace ℝ (Fin 1)) ↦ (1 : ℝ)) = ⊤ := by
  rw [krylovLpENormPow_def]
  simp only [eNorm_one, ENNReal.one_rpow, lintegral_const, measure_univ_of_isAddLeftInvariant,
    one_mul, Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc, tsub_zero, ENNReal.coe_one,
    measure_univ, mul_one]

/-- Sharpness counterexample: on `ℝ¹`, the constant-one field fails `MemKrylovLp` at `p = 2`. -/
theorem not_memKrylovLp_const_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) [IsProbabilityMeasure P] :
    ¬ MemKrylovLp ℱ P 1 (fun _ ↦ 1) 2 (fun _ _ (_ : EuclideanSpace ℝ (Fin 1)) ↦ (1 : ℝ)) := by
  intro h
  rw [memKrylovLp_iff, krylovLpENormPow_const_one_eq_top P] at h
  exact lt_irrefl ⊤ h.2.2.2.2

/-- Sharpness counterexample: negative Sobolev order `s = -1` fails `MemKrylovHp`. -/
theorem not_memKrylovHp_neg_order {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) (T : ℝ≥0) (τ : Ω → ℝ≥0) (p : ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ MemKrylovHp ℱ P T τ p (-1) v := fun h ↦ by linarith [h.1]

/-- Sharpness counterexample: `fun z ↦ if z.1 = 0 then 1 else 0` fails
`HasFiniteSpaceTimeHolder T α` for every `0 < T` and `0 < α`. -/
theorem not_hasFiniteSpaceTimeHolder_indicator_zero (d : ℕ) {T α : ℝ≥0}
    (hT : 0 < T) (hα : (0 : ℝ) < α) :
    ¬ HasFiniteSpaceTimeHolder T α
      (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ if z.1 = 0 then (1 : ℝ) else 0) := by
  rintro ⟨_, ⟨L, hL⟩⟩
  set K : ℝ := max L 1; have hLK : L ≤ K := le_max_left L 1
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_right L 1)
  have h2K_pos : 0 < 2 * K := by positivity
  set r : ℝ := min (T : ℝ) ((2 * K) ^ (-(α : ℝ)⁻¹))
  have hr_pos : 0 < r := lt_min (NNReal.coe_pos.mpr hT) (Real.rpow_pos_of_pos h2K_pos _)
  let t : ℝ≥0 := ⟨r, hr_pos.le⟩
  have ht_ne : t ≠ 0 := fun h0 ↦ hr_pos.ne' (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h0)
  have hstep := hL (0, 0) (t, 0) (zero_le (a := T)) (NNReal.coe_le_coe.mp (min_le_left _ _))
  simp only [↓reduceIte, ht_ne, sub_zero, abs_one, dist_self, add_zero, NNReal.dist_eq,
    NNReal.coe_zero, zero_sub, abs_neg] at hstep
  rw [show |(t : ℝ)| = r from abs_of_pos hr_pos] at hstep
  have hrpow : r ^ (α : ℝ) ≤ (2 * K)⁻¹ :=
    (Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hα.le).trans_eq
      (by rw [← Real.rpow_mul h2K_pos.le, neg_mul, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one])
  have hbound : L * r ^ (α : ℝ) ≤ 1 / 2 :=
    ((mul_le_mul_of_nonneg_right hLK (Real.rpow_nonneg hr_pos.le _)).trans
      (mul_le_mul_of_nonneg_left hrpow hK_pos.le)).trans_eq (by field_simp [hK_pos.ne'])
  linarith

/-- Sharpness counterexample: when `s ≤ (d + 2) / p`, no `α > 0` satisfies
`3 * α < s - (d + 2) / p`. -/
theorem not_exists_pos_alpha_subcritical (d : ℕ) {p s : ℝ} (hsub : s ≤ ((d : ℝ) + 2) / p) :
    ¬ ∃ α : ℝ≥0, (0 : ℝ) < α ∧ 3 * (α : ℝ) < s - ((d : ℝ) + 2) / p := by
  rintro ⟨α, hα, hcrit⟩; linarith

end StandardAxiomsWitnesses

/-! ### Canonical Krylov analytic $L^p$ and parabolic Sobolev–Hölder megatheorems -/

section KrylovMegatheorems

/-- **Krylov's analytic $L^p$ regularity theorem** for zero-initial-value linear parabolic SPDEs
with divergence drift and cylindrical Brownian noise (Krylov 1999): for every `d`, `p ≥ 2`,
`δ ∈ (0, 1]`, and `T > 0`, there exists a deterministic constant `C > 0` such that every
polynomially tempered weak solution `v` up to any bounded stopping time `τ ≤ T` with integrable
lifted Bessel potentials at shift `δ` belongs to $\mathcal{H}_p^{1 - \delta}(\tau)$ and satisfies
$\|v\|_{\mathcal{H}_p^{1 - \delta}(\tau)}^p \le C \cdot \mathrm{RHS}_{p,\delta}(\tau)$. -/
theorem krylov_analytic_lp_regularity
    (d : ℕ) {p δ : ℝ} {T : ℝ≥0}
    (hp : 2 ≤ p) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hT : 0 < T) :
    ∃ C : ℝ≥0, (0 : ℝ≥0) < C ∧
      ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
        {τ : Ω → ℝ≥0} {β w : ℕ → ℝ≥0 → Ω → ℝ}
        {κ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
        {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
        {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
        {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ},
        @IsKrylovWeakSPDESolution d Ω mΩ ℱ P T τ β w κ f σ₁ σ₂ I₁ I₂ v →
        @HasIntegrableKrylovBesselPotentials d Ω mΩ ℱ P T τ p δ κ f σ₁ σ₂ →
        @MemKrylovHp d Ω mΩ ℱ P T τ p (1 - δ) v ∧
          @krylovHpENormPow d Ω mΩ P τ p (1 - δ) v ≤
            (C : ℝ≥0∞) * @krylovRhsENormPow d Ω mΩ P τ p δ κ f σ₁ σ₂ := by
  obtain ⟨C, hC_pos, hLift⟩ := exists_krylov_bessel_lift_and_lp_bound d hp hδ₀ hδ₁ hT
  refine ⟨C, hC_pos, fun {Ω mΩ ℱ P τ β w κ f σ₁ σ₂ I₁ I₂ v} hv hpot ↦ ?_⟩
  obtain ⟨hProb, _, ⟨hτ, hτT⟩, hβw, hcont, _, hv_sm, hv_temp, hweak⟩ := hv
  obtain ⟨⟨_, _, hκ_j, hκ_s, hκ_fin⟩, ⟨_, _, hf_j, hf_s, hf_fin⟩,
    ⟨_, _, hσ₁_j, hσ₁_s, hσ₁_fin⟩, ⟨_, _, hσ₂_j, hσ₂_s, hσ₂_fin⟩, hae_bessel⟩ := hpot
  obtain ⟨g, hg_sm, hg_bd, hlift⟩ := @hLift Ω mΩ ℱ P hProb τ β w κ f σ₁ σ₂ I₁ I₂ v
    hτ hτT (hβw.comp_injective Sum.inl_injective) (hβw.comp_injective Sum.inr_injective)
    hcont hv_sm hv_temp
    (fun φ h1 h2 ↦ let ⟨a, b, c, e⟩ := hweak φ ⟨h1, h2⟩
      ⟨a, b, fun s hs ω ↦ let ⟨c1, _, _, c4, c5⟩ := c s hs ω; ⟨c1, c4, c5⟩, e⟩)
    hκ_j hκ_s hκ_fin hf_j hf_s hf_fin
    hσ₁_j hσ₁_s hσ₁_fin hσ₂_j hσ₂_s hσ₂_fin hae_bessel
  have hg_sec : ∀ t ω, AEStronglyMeasurable (g t ω) volume := fun _ _ ↦
    (hg_sm.comp_measurable
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have hg_fin : @krylovLpENormPow d Ω mΩ P τ p g < ⊤ :=
    hg_bd.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨hκ_fin, hf_fin⟩, hσ₁_fin⟩, hσ₂_fin⟩))
  refine ⟨⟨sub_nonneg.mpr hδ₁, g,
      ⟨by linarith, ⟨hτ, hτT⟩, hg_sm.aestronglyMeasurable, hg_sec, hg_fin⟩, hlift⟩, ?_⟩
  rw [krylovHpENormPow_def]
  refine (sInf_le ?_).trans hg_bd
  exact ⟨g, hg_sm.aestronglyMeasurable, hg_sec, hlift, rfl⟩

/-- **Krylov's parabolic Sobolev–Hölder embedding theorem** (Krylov 1999, 2001): for every `d`,
`p ≥ 2`, `s ∈ (0, 1)`, `T > 0`, and `α ∈ (0, 1)` with `3 * α < s - (d + 2) / p`, every a.s.
space-time continuous polynomially tempered weak SPDE solution `v ∈ ℋ_p^s(T)` with integrable
lifted Bessel potentials at shift `1 - s` has a.s. finite space-time `α`-Hölder paths on
`[0, T] × ℝ^d`. -/
theorem krylov_parabolic_sobolev_holder
    (d : ℕ) {p s : ℝ} {T α : ℝ≥0}
    (hp : 2 ≤ p) (hs₀ : 0 < s) (hs₁ : s < 1) (hT : 0 < T)
    (hα₀ : (0 : ℝ) < α) (hα₁ : (α : ℝ) < 1)
    (hcrit : 3 * (α : ℝ) < s - ((d : ℝ) + 2) / p) :
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
      {β w : ℕ → ℝ≥0 → Ω → ℝ}
      {κ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
      {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
      {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
      {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ},
      @IsKrylovWeakSPDESolution d Ω mΩ ℱ P T (fun _ ↦ T) β w κ f σ₁ σ₂ I₁ I₂ v →
      @HasIntegrableKrylovBesselPotentials d Ω mΩ ℱ P T (fun _ ↦ T) p (1 - s) κ f σ₁ σ₂ →
      @MemKrylovHp d Ω mΩ ℱ P T (fun _ ↦ T) p s v →
      (∀ᵐ ω ∂P, Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ v z.1 ω z.2)) →
      ∀ᵐ ω ∂P, HasFiniteSpaceTimeHolder T α (fun z ↦ v z.1 ω z.2) := by
  intro Ω mΩ ℱ P β w κ f σ₁ σ₂ I₁ I₂ v hspde hpot hHp hcont
  let _ := hα₁
  rcases hspde with ⟨hProb, _, _, _, _, _, hv_sm, _, hweak⟩
  rcases hpot with ⟨hκ, hf, hσ₁, hσ₂, hpot_ae⟩
  rcases hHp with ⟨_, g, hg, hlift⟩
  have h12 : (1 : ℝ) + (1 - s) = 2 - s := by ring
  rw [h12] at hκ hf hpot_ae
  have hweak' : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
        IsCylindricalWienerIntegral ℱ P T β (fun r ω k ↦ ∫ x, σ₁ r ω k x * φ x) (I₁ φ) ∧
        IsCylindricalWienerIntegral ℱ P T w (fun r ω k ↦ ∫ x, σ₂ r ω k x * φ x) (I₂ φ) ∧
        (∀ r ≤ T, ∀ ω,
          (∀ k : ℕ, Integrable (fun x ↦ σ₁ r ω k x * φ x) volume ∧
            Integrable (fun x ↦ σ₂ r ω k x * φ x) volume) ∧
          Integrable (fun x ↦ v r ω x * φ x) volume ∧
          Integrable (fun x ↦ v r ω x * Δ φ x) volume ∧
          Integrable (fun x ↦ κ r ω x * φ x) volume ∧
          Integrable (fun x ↦ fderiv ℝ φ x (f r ω x)) volume) ∧
        ∀ t ≤ T, ∀ᵐ ω ∂P,
          IntegrableOn (fun r ↦ (∫ x, v r ω x * Δ φ x) +
            (∫ x, κ r ω x * φ x) - (∫ x, fderiv ℝ φ x (f r ω x)))
            (Set.Ioc (0 : ℝ≥0) t) nnvolume ∧
          (∫ x, v t ω x * φ x) =
            (∫ r in Set.Ioc (0 : ℝ≥0) t, ((∫ x, v r ω x * Δ φ x) +
              (∫ x, κ r ω x * φ x) - (∫ x, fderiv ℝ φ x (f r ω x))) ∂nnvolume) +
              I₁ φ t ω + I₂ φ t ω := fun φ hφ ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hweak φ hφ
    refine ⟨h1, h2, h3, fun t ht ↦ ?_⟩
    simpa only [min_eq_left ht] using h4 t ht
  exact @krylov_parabolic_sobolev_holder_proof d p s T α hp hs₀ hs₁ hT hα₀ hcrit
    Ω mΩ ℱ P hProb β w κ f σ₁ σ₂ I₁ I₂ v g hv_sm hweak'
    hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2 ((isBesselPotentialLift_of_pos hs₀).mp hlift)
    hκ.2.2.1 hκ.2.2.2.2 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
    hσ₁.2.2.1 hσ₁.2.2.2.2 hσ₂.2.2.1 hσ₂.2.2.2.2 hpot_ae hcont

/-! ### Megatheorem corollaries -/

/-- Direct $\mathbb{L}^p(\tau)$ a priori bound combining `krylov_analytic_lp_regularity` with
`krylovLpENormPow_le_krylovHpENormPow`. -/
theorem krylov_lp_apriori_bound (d : ℕ) {p δ : ℝ} {T : ℝ≥0}
    (hp : 2 ≤ p) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hT : 0 < T) :
    ∃ C : ℝ≥0, (0 : ℝ≥0) < C ∧
      ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
        {τ : Ω → ℝ≥0} {β w : ℕ → ℝ≥0 → Ω → ℝ} {κ v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
        {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
        {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ},
        @IsKrylovWeakSPDESolution d Ω mΩ ℱ P T τ β w κ f σ₁ σ₂ I₁ I₂ v →
        @HasIntegrableKrylovBesselPotentials d Ω mΩ ℱ P T τ p δ κ f σ₁ σ₂ →
        @MemKrylovLp d Ω mΩ ℱ P T τ p v ∧ @krylovLpENormPow d Ω mΩ P τ p v ≤
          (C : ℝ≥0∞) * @krylovRhsENormPow d Ω mΩ P τ p δ κ f σ₁ σ₂ := by
  obtain ⟨C, hC_pos, hC⟩ := krylov_analytic_lp_regularity d hp hδ₀ hδ₁ hT
  exact ⟨C, hC_pos, fun hv hpot ↦ let ⟨hHp, hbound⟩ := hC hv hpot
    ⟨memKrylovLp_of_memKrylovHp hHp hv.stronglyMeasurable_joint.aestronglyMeasurable
        hv.aestronglyMeasurable,
      (krylovLpENormPow_le_krylovHpENormPow _ _ (sub_nonneg.mpr hδ₁) (by linarith) _).trans
        hbound⟩⟩

/-- Deterministic-horizon specialization (`τ = fun _ ↦ T`) of `krylov_analytic_lp_regularity`. -/
theorem krylov_analytic_lp_regularity_deterministic (d : ℕ) {p δ : ℝ}
    {T : ℝ≥0} (hp : 2 ≤ p) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hT : 0 < T) :
    ∃ C : ℝ≥0, (0 : ℝ≥0) < C ∧
      ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
        {β w : ℕ → ℝ≥0 → Ω → ℝ} {κ v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
        {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
        {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ},
        @IsKrylovWeakSPDESolution d Ω mΩ ℱ P T (fun _ ↦ T) β w κ f σ₁ σ₂ I₁ I₂ v →
        @HasIntegrableKrylovBesselPotentials d Ω mΩ ℱ P T (fun _ ↦ T) p δ κ f σ₁ σ₂ →
        @MemKrylovHp d Ω mΩ ℱ P T (fun _ ↦ T) p (1 - δ) v ∧
          @krylovHpENormPow d Ω mΩ P (fun _ ↦ T) p (1 - δ) v ≤
            (C : ℝ≥0∞) * @krylovRhsENormPow d Ω mΩ P (fun _ ↦ T) p δ κ f σ₁ σ₂ := by
  obtain ⟨C, hC_pos, hC⟩ := krylov_analytic_lp_regularity d hp hδ₀ hδ₁ hT
  exact ⟨C, hC_pos, fun hv hpot ↦ hC hv hpot⟩

/-- Vanishing / uniqueness corollary for zero-initial-value homogeneous linear parabolic weak SPDEs:
when `κ = 0`, `f = 0`, `σ₁ = 0`, `σ₂ = 0`, every solution has `krylovLpENormPow P τ p v = 0` and
vanishes almost everywhere on $(0, \tau] \times \mathbb{R}^d$. -/
theorem krylov_analytic_lp_zero_rhs_vanishing
    {d : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {T : ℝ≥0} {τ : Ω → ℝ≥0} {p : ℝ} {β w : ℕ → ℝ≥0 → Ω → ℝ}
    {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hp : 2 ≤ p) (hT : 0 < T)
    (hv : @IsKrylovWeakSPDESolution d Ω mΩ ℱ P T τ β w 0 0 0 0 I₁ I₂ v) :
    @krylovLpENormPow d Ω mΩ P τ p v = 0 ∧
      ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
        ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, v t ω x = 0 := by
  obtain ⟨C, _, hC⟩ := krylov_lp_apriori_bound d hp zero_lt_one le_rfl hT
  have hle := (hC hv (hasIntegrableKrylovBesselPotentials_zero P 1 (by linarith)
    hv.isBoundedStoppingTime)).2
  rw [krylovRhsENormPow_zero P τ 1 (by linarith), mul_zero] at hle
  have h0 : @krylovLpENormPow d Ω mΩ P τ p v = 0 := le_antisymm hle (zero_le (a := _))
  have hτ_meas : Measurable τ := by
    refine measurable_of_Iic fun t ↦ ?_
    have hset : τ ⁻¹' Set.Iic t = {ω | (τ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, WithTop.coe_le_coe]
    rw [hset]; exact ℱ.le t _ (hv.isBoundedStoppingTime.1 t)
  have hjoint_enorm : Measurable (fun q : (ℝ≥0 × Ω) × EuclideanSpace ℝ (Fin d) ↦
      ‖v q.1.1 q.1.2 q.2‖ₑ ^ p) :=
    ((hv.stronglyMeasurable_joint.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm).pow_const p
  have hsp : Measurable (fun q : ℝ≥0 × Ω ↦ ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖v q.1 q.2 x‖ₑ ^ p) :=
    hjoint_enorm.lintegral_prod_right
  have hm₂ : ∀ ω, AEMeasurable (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖v t ω x‖ₑ ^ p)
      (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))) := fun ω ↦
    (hsp.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hset_meas : MeasurableSet {q : ℝ≥0 × Ω | 0 < q.1 ∧ q.1 ≤ τ q.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (hτ_meas.comp measurable_snd))
  have hm₁ : AEMeasurable (fun ω ↦ ∫⁻ t in Set.Ioc (0 : ℝ≥0) (τ ω),
      (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖v t ω x‖ₑ ^ p) ∂nnvolume) P := by
    let F : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦
      {q : ℝ≥0 × Ω | 0 < q.1 ∧ q.1 ≤ τ q.2}.indicator
        (fun q ↦ ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖v q.1 q.2 x‖ₑ ^ p) (t, ω)
    have hF_meas : Measurable (Function.uncurry F) := hsp.indicator hset_meas
    have heq : (fun ω ↦ ∫⁻ t in Set.Ioc (0 : ℝ≥0) (τ ω),
        (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖v t ω x‖ₑ ^ p) ∂nnvolume) =
        fun ω ↦ ∫⁻ t, F t ω ∂nnvolume := by
      ext ω
      rw [← lintegral_indicator measurableSet_Ioc]
      rfl
    rw [heq]; exact hF_meas.lintegral_prod_left.aemeasurable
  exact ⟨h0, ae_eq_zero_of_krylovLpENormPow_eq_zero hm₁ hm₂ hv.aestronglyMeasurable h0⟩

/-- End-to-end supercritical space-time Hölder regularity and a.s. uniform boundedness combining
`krylov_analytic_lp_regularity` and `krylov_parabolic_sobolev_holder` without assuming
`MemKrylovHp` a priori. -/
theorem krylov_analytic_holder_regularity
    (d : ℕ) {p δ : ℝ} {T α : ℝ≥0} (hp : 2 ≤ p) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (hα₀ : (0 : ℝ) < α) (hα₁ : (α : ℝ) < 1)
    (hcrit : 3 * (α : ℝ) < (1 - δ) - ((d : ℝ) + 2) / p) :
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
      {β w : ℕ → ℝ≥0 → Ω → ℝ} {κ v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
      {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
      {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ},
      @IsKrylovWeakSPDESolution d Ω mΩ ℱ P T (fun _ ↦ T) β w κ f σ₁ σ₂ I₁ I₂ v →
      @HasIntegrableKrylovBesselPotentials d Ω mΩ ℱ P T (fun _ ↦ T) p δ κ f σ₁ σ₂ →
      (∀ᵐ ω ∂P, Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ v z.1 ω z.2)) →
      (∀ᵐ ω ∂P, HasFiniteSpaceTimeHolder T α (fun z ↦ v z.1 ω z.2)) ∧
        (∀ᵐ ω ∂P, ∃ M : ℝ, ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), z.1 ≤ T → |v z.1 ω z.2| ≤ M) := by
  obtain ⟨_, _, hLp⟩ := krylov_analytic_lp_regularity d hp hδ₀ hδ₁.le hT
  intro Ω mΩ ℱ P β w κ v f σ₁ σ₂ I₁ I₂ hv hpot hcont
  have hpot' : @HasIntegrableKrylovBesselPotentials d Ω mΩ ℱ P T (fun _ ↦ T) p (1 - (1 - δ))
      κ f σ₁ σ₂ := by simpa [sub_sub_cancel] using hpot
  have hhol := krylov_parabolic_sobolev_holder d hp (sub_pos.mpr hδ₁) (sub_lt_self 1 hδ₀) hT
    hα₀ hα₁ hcrit hv hpot' (hLp hv hpot).1 hcont
  exact ⟨hhol, hhol.mono fun _ h ↦ h.exists_bound⟩

/-- Concrete 1D supercritical space-time Hölder specialization (`d = 1`, `p = 33`, `δ = 3 / 5`,
`α = 1 / 10`). -/
theorem krylov_analytic_holder_regularity_1d {T : ℝ≥0} (hT : 0 < T) :
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
      {β w : ℕ → ℝ≥0 → Ω → ℝ} {κ v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) → ℝ}
      {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
      {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ}
      {I₁ I₂ : (EuclideanSpace ℝ (Fin 1) → ℝ) → ℝ≥0 → Ω → ℝ},
      @IsKrylovWeakSPDESolution 1 Ω mΩ ℱ P T (fun _ ↦ T) β w κ f σ₁ σ₂ I₁ I₂ v →
      @HasIntegrableKrylovBesselPotentials 1 Ω mΩ ℱ P T (fun _ ↦ T) 33 (3 / 5) κ f σ₁ σ₂ →
      (∀ᵐ ω ∂P, Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin 1) ↦ v z.1 ω z.2)) →
      ∀ᵐ ω ∂P, HasFiniteSpaceTimeHolder T (1 / 10) (fun z ↦ v z.1 ω z.2) := by
  obtain ⟨hp, hδ₀, hδ₁, _, _, hα₀, hα₁, hcrit⟩ := krylov_supercritical_1d_witness
  exact fun hv hpot hcont ↦
    (krylov_analytic_holder_regularity 1 hp hδ₀ hδ₁ hT hα₀ hα₁ hcrit hv hpot hcont).1

end KrylovMegatheorems

end ProbabilityTheory
