module

public import PaperLib.Probability.SingularSPDE.SkorokhodLine
public import PaperLib.Probability.SingularSPDE.WholeLineSHE

/-! # Microscopic Lattice SHE Operators, Diffusive Rescaling, and Unbundled Predicates

Formalizes the unbundled microscopic lattice stochastic heat equation (SHE) operators, diffusive
rescaling $(N^2 t, N x)$, and unbundled martingale/covariation/hydrodynamic/initial-data predicates
supporting `PaperLib.Probability.SingularSPDE.MicroscopicSHE`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ContDiff BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Microscopic Operators, Diffusive Rescaling, and Unbundled Predicates (in Lean with standard
axioms) -/

section DiscreteOperatorsAndRescaling

/-- Nearest-neighbor discrete Laplacian $(\Delta_{\mathrm{disc}} u)(x) = u(x + 1) + u(x - 1) -
2 u(x)$ on $\mathbb{Z}$. -/
def intDiscreteLaplacian (u : ℤ → ℝ) (x : ℤ) : ℝ := u (x + 1) + u (x - 1) - 2 * u x

/-- Definitional formula for `intDiscreteLaplacian`. -/
lemma intDiscreteLaplacian_def (u : ℤ → ℝ) (x : ℤ) :
    intDiscreteLaplacian u x = u (x + 1) + u (x - 1) - 2 * u x := rfl

/-- `intDiscreteLaplacian` annihilates the zero function. -/
@[grind =] lemma intDiscreteLaplacian_zero (x : ℤ) : intDiscreteLaplacian 0 x = 0 := by
  simp [intDiscreteLaplacian_def]

/-- `intDiscreteLaplacian` annihilates constant functions. -/
lemma intDiscreteLaplacian_const (c : ℝ) (x : ℤ) :
    intDiscreteLaplacian (fun _ ↦ c) x = 0 := by rw [intDiscreteLaplacian_def]; ring

/-- Additivity of `intDiscreteLaplacian`. -/
@[grind =] lemma intDiscreteLaplacian_add (u v : ℤ → ℝ) (x : ℤ) :
    intDiscreteLaplacian (u + v) x = intDiscreteLaplacian u x + intDiscreteLaplacian v x := by
  simp only [intDiscreteLaplacian_def, Pi.add_apply]; ring

/-- Scalar homogeneity of `intDiscreteLaplacian`. -/
@[grind =] lemma intDiscreteLaplacian_smul (c : ℝ) (u : ℤ → ℝ) (x : ℤ) :
    intDiscreteLaplacian (c • u) x = c * intDiscreteLaplacian u x := by
  simp only [intDiscreteLaplacian_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Evaluation of `intDiscreteLaplacian` on a point spike $c \mathbf{1}_{x = 0}$ at $x = 0$. -/
lemma intDiscreteLaplacian_indicator_zero (c : ℝ) :
    intDiscreteLaplacian (fun x : ℤ ↦ if x = 0 then c else 0) 0 = -2 * c := by
  simp [intDiscreteLaplacian_def]

/-- Macroscopic diffusive space-time evaluation $(t, x) \mapsto \mathcal{I}_N(Z(N^2 t, \cdot))(x)$
of a lattice field $Z : \mathbb{R} \times \mathbb{Z} \to \mathbb{R}$ at scale $N$. -/
noncomputable def microscopicMacroEval (N : ℕ) (Z : ℝ → ℤ → ℝ) (t x : ℝ) : ℝ :=
  spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t)) x

/-- Definitional formula for `microscopicMacroEval`. -/
lemma microscopicMacroEval_def (N : ℕ) (Z : ℝ → ℤ → ℝ) (t x : ℝ) :
    microscopicMacroEval N Z t x = spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t)) x := rfl

/-- `microscopicMacroEval` vanishes at scale $N = 0$. -/
@[simp, grind =] lemma microscopicMacroEval_zero_scale (Z : ℝ → ℤ → ℝ) (t x : ℝ) :
    microscopicMacroEval 0 Z t x = 0 := by simp [microscopicMacroEval_def]

/-- `microscopicMacroEval` vanishes on the zero lattice field. -/
@[simp, grind =] lemma microscopicMacroEval_zero (N : ℕ) (t x : ℝ) :
    microscopicMacroEval N 0 t x = 0 := by simp [microscopicMacroEval_def]

/-- `microscopicMacroEval` preserves constant lattice fields for $N \ne 0$. -/
@[simp] lemma microscopicMacroEval_const {N : ℕ} (hN : N ≠ 0) (c t x : ℝ) :
    microscopicMacroEval N (fun _ _ ↦ c) t x = c := by
  rw [microscopicMacroEval_def, spatialLinearInterp_apply_of_ne_zero hN]; ring

/-- Macroscopic spatial test-function pairing $N \sum_{x \in \mathbb{Z}} \varphi(x / N)\,d(x)$ for
a microscopic-time drift error $d : \mathbb{Z} \to \mathbb{R}$ (returning $0$ at $N = 0$). -/
noncomputable def microscopicDriftPairing (N : ℕ) (φ : ℝ → ℝ) (d : ℤ → ℝ) : ℝ :=
  if N = 0 then 0 else (N : ℝ) * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * d x

/-- Definitional formula for `microscopicDriftPairing`. -/
lemma microscopicDriftPairing_def (N : ℕ) (φ : ℝ → ℝ) (d : ℤ → ℝ) :
    microscopicDriftPairing N φ d =
      if N = 0 then 0 else (N : ℝ) * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * d x := rfl

/-- `microscopicDriftPairing` vanishes at scale $N = 0$. -/
@[simp, grind =] lemma microscopicDriftPairing_zero_scale (φ : ℝ → ℝ) (d : ℤ → ℝ) :
    microscopicDriftPairing 0 φ d = 0 := rfl

/-- `microscopicDriftPairing` vanishes on the zero drift field. -/
@[simp, grind =] lemma microscopicDriftPairing_zero (N : ℕ) (φ : ℝ → ℝ) :
    microscopicDriftPairing N φ 0 = 0 := by simp [microscopicDriftPairing_def]

/-- Macroscopic spatial test-function double pairing
$\sum_{(x, y) \in \mathbb{Z}^2} \varphi(x / N)\,\varphi(y / N)\,e(x, y)$ for a microscopic-time
predictable covariation error $e : \mathbb{Z} \times \mathbb{Z} \to \mathbb{R}$ (returning $0$ at
$N = 0$). -/
noncomputable def microscopicCovErrorPairing (N : ℕ) (φ : ℝ → ℝ) (e : ℤ → ℤ → ℝ) : ℝ :=
  if N = 0 then 0 else
    ∑' p : ℤ × ℤ, φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) * e p.1 p.2

/-- Definitional formula for `microscopicCovErrorPairing`. -/
lemma microscopicCovErrorPairing_def (N : ℕ) (φ : ℝ → ℝ) (e : ℤ → ℤ → ℝ) :
    microscopicCovErrorPairing N φ e = if N = 0 then 0 else
      ∑' p : ℤ × ℤ, φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) * e p.1 p.2 := rfl

/-- `microscopicCovErrorPairing` vanishes at scale $N = 0$. -/
@[simp, grind =] lemma microscopicCovErrorPairing_zero_scale (φ : ℝ → ℝ) (e : ℤ → ℤ → ℝ) :
    microscopicCovErrorPairing 0 φ e = 0 := rfl

/-- `microscopicCovErrorPairing` vanishes on the zero covariation error field. -/
@[simp, grind =] lemma microscopicCovErrorPairing_zero (N : ℕ) (φ : ℝ → ℝ) :
    microscopicCovErrorPairing N φ 0 = 0 := by simp [microscopicCovErrorPairing_def]

/-- Restriction map $C((0, T], C(\mathbb{R})) \to C([\varepsilon, T], C(\mathbb{R}))$ for
$\varepsilon > 0$. -/
def restrictPosToIcc {T ε : ℝ} (hε : 0 < ε) (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    C(Icc ε T, C(ℝ, ℝ)) :=
  F.comp ⟨fun t : Icc ε T ↦ ⟨t.1, ⟨hε.trans_le t.2.1, t.2.2⟩⟩, by fun_prop⟩

/-- Definitional formula for `restrictPosToIcc`. -/
lemma restrictPosToIcc_def {T ε : ℝ} (hε : 0 < ε) (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    restrictPosToIcc hε F =
      F.comp ⟨fun t : Icc ε T ↦ ⟨t.1, ⟨hε.trans_le t.2.1, t.2.2⟩⟩, by fun_prop⟩ := rfl

/-- Pointwise evaluation of `restrictPosToIcc`. -/
@[simp, grind =] lemma restrictPosToIcc_apply {T ε : ℝ} (hε : 0 < ε)
    (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (t : Icc ε T) :
    restrictPosToIcc hε F t = F ⟨t.1, ⟨hε.trans_le t.2.1, t.2.2⟩⟩ := rfl

/-- Borel measurability of the restriction map `restrictPosToIcc hε`. -/
lemma measurable_restrictPosToIcc {T ε : ℝ} (hε : 0 < ε) :
    Measurable (restrictPosToIcc (T := T) hε) := (ContinuousMap.continuous_precomp _).measurable

end DiscreteOperatorsAndRescaling

section MicroscopicPredicates

/-- Microscopic heat martingale functional
$M_\tau(x) = Z_\tau(x) - Z_0(x) - \int_0^\tau (\frac{\alpha}{2}\Delta_{\mathrm{disc}} Z_u(x) +
D_u(x))\,\mathrm{d}u$ in microscopic time $\tau$. -/
noncomputable def microscopicHeatMartingale {Ω : Type*} (α : ℝ) (Z D : ℝ → ℤ → Ω → ℝ)
    (τ : ℝ) (x : ℤ) (om : Ω) : ℝ :=
  Z τ x om - Z 0 x om -
    ∫ u in (0 : ℝ)..τ, ((α / 2) * intDiscreteLaplacian (Z u · om) x + D u x om)

/-- Definitional formula for `microscopicHeatMartingale`. -/
lemma microscopicHeatMartingale_def {Ω : Type*} (α : ℝ) (Z D : ℝ → ℤ → Ω → ℝ)
    (τ : ℝ) (x : ℤ) (om : Ω) :
    microscopicHeatMartingale α Z D τ x om = Z τ x om - Z 0 x om -
      ∫ u in (0 : ℝ)..τ, ((α / 2) * intDiscreteLaplacian (Z u · om) x + D u x om) := rfl

/-- `microscopicHeatMartingale` vanishes for constant fields with zero drift. -/
@[simp] lemma microscopicHeatMartingale_const {Ω : Type*} (α c τ : ℝ) (x : ℤ) (om : Ω) :
    microscopicHeatMartingale α (fun _ _ _ ↦ c) 0 τ x om = 0 := by
  simp [microscopicHeatMartingale_def, intDiscreteLaplacian_const]

/-- `microscopicHeatMartingale` vanishes for the zero field with zero drift. -/
@[simp, grind =] lemma microscopicHeatMartingale_zero {Ω : Type*} (α τ : ℝ) (x : ℤ) (om : Ω) :
    microscopicHeatMartingale (Ω := Ω) α 0 0 τ x om = 0 := by
  simp [microscopicHeatMartingale_def, intDiscreteLaplacian_const]

/-- Predictable quadratic covariation density
$\lambda^2 N^{-1}\delta_{x, y} Z_u(x)^2 + E_u(x, y)$ in microscopic time $u$. -/
noncomputable def microscopicCovDensity {Ω : Type*} (lam : ℝ) (N : ℕ) (Z : ℝ → ℤ → Ω → ℝ)
    (E : ℝ → ℤ → ℤ → Ω → ℝ) (u : ℝ) (x y : ℤ) (om : Ω) : ℝ :=
  (if x = y then lam ^ 2 * (N : ℝ)⁻¹ * (Z u x om) ^ 2 else 0) + E u x y om

/-- Definitional formula for `microscopicCovDensity`. -/
lemma microscopicCovDensity_def {Ω : Type*} (lam : ℝ) (N : ℕ) (Z : ℝ → ℤ → Ω → ℝ)
    (E : ℝ → ℤ → ℤ → Ω → ℝ) (u : ℝ) (x y : ℤ) (om : Ω) :
    microscopicCovDensity lam N Z E u x y om =
      (if x = y then lam ^ 2 * (N : ℝ)⁻¹ * (Z u x om) ^ 2 else 0) + E u x y om := rfl

/-- `microscopicCovDensity` vanishes at zero coupling $\lambda = 0$ with zero error. -/
@[simp, grind =] lemma microscopicCovDensity_zero_coupling {Ω : Type*} (N : ℕ)
    (Z : ℝ → ℤ → Ω → ℝ) (u : ℝ) (x y : ℤ) (om : Ω) :
    microscopicCovDensity 0 N Z 0 u x y om = 0 := by simp [microscopicCovDensity_def]

/-- `microscopicCovDensity` vanishes for the zero field with zero error. -/
@[simp, grind =] lemma microscopicCovDensity_zero_field {Ω : Type*} (lam : ℝ) (N : ℕ)
    (u : ℝ) (x y : ℤ) (om : Ω) :
    microscopicCovDensity (Ω := Ω) lam N 0 0 u x y om = 0 := by simp [microscopicCovDensity_def]

/-- Compensated predictable quadratic covariation functional
$M_\tau(x) M_\tau(y) - \int_0^\tau (\lambda^2 N^{-1}\delta_{x, y} Z_u(x)^2 + E_u(x, y))\,
\mathrm{d}u$ in microscopic time $\tau$. -/
noncomputable def microscopicBracketMartingale {Ω : Type*} (α lam : ℝ) (N : ℕ)
    (Z D : ℝ → ℤ → Ω → ℝ) (E : ℝ → ℤ → ℤ → Ω → ℝ) (x y : ℤ) (τ : ℝ) (om : Ω) : ℝ :=
  microscopicHeatMartingale α Z D τ x om * microscopicHeatMartingale α Z D τ y om -
    ∫ u in (0 : ℝ)..τ, microscopicCovDensity lam N Z E u x y om

/-- Definitional formula for `microscopicBracketMartingale`. -/
lemma microscopicBracketMartingale_def {Ω : Type*} (α lam : ℝ) (N : ℕ)
    (Z D : ℝ → ℤ → Ω → ℝ) (E : ℝ → ℤ → ℤ → Ω → ℝ) (x y : ℤ) (τ : ℝ) (om : Ω) :
    microscopicBracketMartingale α lam N Z D E x y τ om =
      microscopicHeatMartingale α Z D τ x om * microscopicHeatMartingale α Z D τ y om -
        ∫ u in (0 : ℝ)..τ, microscopicCovDensity lam N Z E u x y om := rfl

variable {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]

/-- Unbundled microscopic lattice SHE semimartingale predicate for diffusivity $\alpha$, coupling
$\lambda$, and macroscopic horizon $T$: adapted càdlàg paths on $[0, N^2 T]$, controlled
microscopic drift $D^N$, square-integrable martingale $M^N_\tau(x)$ with $O(N^{-1/2}|Z^N_{\tau-}|)$
jumps, and finite-range predictable quadratic covariation
$\langle M^N(x), M^N(y) \rangle_\tau = \int_0^\tau (\lambda^2 N^{-1}\delta_{x, y} Z^N_u(x)^2 +
E^N_u(x, y))\,\mathrm{d}u$. -/
structure HasMicroscopicHeatSemimartingale (α lam T : ℝ) (P : ∀ N : ℕ, Measure (Ω N))
    (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)) (Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ)
    (E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ) : Prop where
  /-- Adaptedness, càdlàg paths, pathwise $O(N^{-2})$ drift bound, and drift integrability. -/
  field_drift : ∃ C_D ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    let T_N : ℝ := (N : ℝ) ^ 2 * T
    ∀ x : ℤ,
      (∀ᵐ om ∂P N, IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ Z N τ.1 x om)) ∧
      (∀ τ ∈ Icc (0 : ℝ) T_N,
        (∃ U, Measurable[ℱ N τ] U ∧ Z N τ x =ᵐ[P N] U) ∧
        (∃ U, Measurable[ℱ N τ] U ∧ D N τ x =ᵐ[P N] U)) ∧
      (∀ᵐ om ∂P N, ∀ τ ∈ Icc (0 : ℝ) T_N,
        |D N τ x om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * |Z N τ x om|) ∧
      ∀ᵐ om ∂P N, ∀ τ ∈ Icc (0 : ℝ) T_N, IntervalIntegrable
        (fun u ↦ (α / 2) * intDiscreteLaplacian (Z N u · om) x + D N u x om) volume 0 τ
  /-- Càdlàg $L^2$ martingale property and $O(N^{-1/2}|Z^N_{\tau-}|)$ jump bound. -/
  martingale : ∃ C_xi ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    let T_N : ℝ := (N : ℝ) ^ 2 * T
    let M_N := microscopicHeatMartingale α (Z N) (D N)
    ∀ x : ℤ,
      (∀ᵐ om ∂P N, IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ M_N τ.1 x om)) ∧
      (∀ τ ∈ Icc (0 : ℝ) T_N, MemLp (M_N τ x) 2 (P N)) ∧
      IsAeMartingaleOn (P N) (ℱ N) 0 T_N (fun τ om ↦ M_N τ x om) ∧
      ∀ᵐ om ∂P N, ∀ τ ∈ Ioc (0 : ℝ) T_N, ∀ mLeft zLeft : ℝ,
        Tendsto (fun u ↦ M_N u x om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 mLeft) →
        Tendsto (fun u ↦ Z N u x om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 zLeft) →
        |M_N τ x om - mLeft| ≤ C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ)) * |zLeft|
  /-- Finite-range pathwise $O(N^{-1})$ covariation bound and predictable bracket martingale. -/
  bracket : ∃ (R : ℕ) (C_E : ℝ), 0 ≤ C_E ∧ ∀ᶠ N : ℕ in atTop,
    let T_N : ℝ := (N : ℝ) ^ 2 * T
    ∀ x y : ℤ,
      ((R : ℤ) < |x - y| → ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ om, E N τ x y om = 0) ∧
      (∀ τ ∈ Icc (0 : ℝ) T_N, ∃ U, Measurable[ℱ N τ] U ∧ E N τ x y =ᵐ[P N] U) ∧
      (∀ᵐ om ∂P N, ∀ τ ∈ Icc (0 : ℝ) T_N,
        |E N τ x y om| ≤ C_E * (N : ℝ)⁻¹ * |Z N τ x om| * |Z N τ y om|) ∧
      (∀ᵐ om ∂P N, ∀ τ ∈ Icc (0 : ℝ) T_N, IntervalIntegrable
        (fun u ↦ microscopicCovDensity lam N (Z N) (E N) u x y om) volume 0 τ) ∧
      IsAeMartingaleOn (P N) (ℱ N) 0 T_N
        (microscopicBracketMartingale α lam N (Z N) (D N) (E N) x y)

/-- Hydrodynamic self-averaging vanishing of the microscopic drift error $D^N$ and predictable
covariation error $E^N$ on macroscopic time $[a, b]$ against all test functions
$\varphi \in C_c^\infty(\mathbb{R})$. -/
structure HasMicroscopicErrorVanishingOn (a b : ℝ) (P : ∀ N : ℕ, Measure (Ω N))
    (D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ) : Prop where
  /-- Almost-sure interval integrability of macroscopic drift and covariation error pairings. -/
  integrable : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ᶠ N : ℕ in atTop, ∀ᵐ om ∂P N,
      IntervalIntegrable (fun s ↦ microscopicDriftPairing N φ (D N ((N : ℝ) ^ 2 * s) · om))
        volume a b ∧
      IntervalIntegrable (fun s ↦ microscopicCovErrorPairing N φ (E N ((N : ℝ) ^ 2 * s) · · om))
        volume a b
  /-- Uniform-in-time vanishing in probability of integrated drift error pairings. -/
  drift_vanish : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ t ∈ Icc a b,
      δ < |∫ s in a..t, microscopicDriftPairing N φ (D N ((N : ℝ) ^ 2 * s) · om)|})
      atTop (𝓝 0)
  /-- Uniform-in-time vanishing in probability of integrated covariation error pairings. -/
  cov_vanish : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ t ∈ Icc a b,
      δ < |∫ s in a..t, microscopicCovErrorPairing N φ (E N ((N : ℝ) ^ 2 * s) · · om)|})
      atTop (𝓝 0)

/-- Uniform sub-exponential $L^{2p}$ space-time moment bounds for a microscopic lattice field on
macroscopic time $[a, b]$. -/
def HasMicroscopicMomentBoundsOn (a b : ℝ) (P : ∀ N : ℕ, Measure (Ω N))
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) : Prop :=
  ∀ (p : ℕ), 1 ≤ p → ∃ κ_p ≥ (0 : ℝ), ∃ C_p ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ t ∈ Icc a b, ∀ x : ℤ,
      Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * t) x om| ^ (2 * p)) (P N) ∧
      ∫ om, |Z N ((N : ℝ) ^ 2 * t) x om| ^ (2 * p) ∂P N ≤
        C_p * Real.exp (2 * (p : ℝ) * κ_p * |(x : ℝ)| / (N : ℝ))

/-- Definitional characterization of `HasMicroscopicMomentBoundsOn`. -/
@[simp, grind =] lemma hasMicroscopicMomentBoundsOn_iff (a b : ℝ) (P : ∀ N : ℕ, Measure (Ω N))
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) :
    HasMicroscopicMomentBoundsOn a b P Z ↔
      ∀ (p : ℕ), 1 ≤ p → ∃ κ_p ≥ (0 : ℝ), ∃ C_p ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
        ∀ t ∈ Icc a b, ∀ x : ℤ,
          Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * t) x om| ^ (2 * p)) (P N) ∧
          ∫ om, |Z N ((N : ℝ) ^ 2 * t) x om| ^ (2 * p) ∂P N ≤
            C_p * Real.exp (2 * (p : ℝ) * κ_p * |(x : ℝ)| / (N : ℝ)) := Iff.rfl

/-- Narrow-wedge uniform sub-exponential $L^{2p}$ space-time moment bounds on $[0, T]$ with the
parabolic $(t + N^{-2})^{-p}$ scaling matching `HasMicroscopicNarrowWedgeInit` at $t = 0$ and the
discrete heat kernel on $(0, T]$, ruling out initial-layer discrete Tychonoff waves. -/
def HasMicroscopicNarrowWedgeMomentBounds (T : ℝ) (P : ∀ N : ℕ, Measure (Ω N))
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) : Prop :=
  ∀ (p : ℕ), 1 ≤ p → ∃ κ_p ≥ (0 : ℝ), ∃ C_p ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * t) x om| ^ (2 * p)) (P N) ∧
      ∫ om, |Z N ((N : ℝ) ^ 2 * t) x om| ^ (2 * p) ∂P N ≤
        C_p * ((t + ((N : ℝ) ^ 2)⁻¹) ^ p)⁻¹ *
          Real.exp (2 * (p : ℝ) * κ_p * |(x : ℝ)| / (N : ℝ))

@[simp, grind =] lemma hasMicroscopicNarrowWedgeMomentBounds_iff (T : ℝ)
    (P : ∀ N : ℕ, Measure (Ω N)) (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) :
    HasMicroscopicNarrowWedgeMomentBounds T P Z ↔
      ∀ (p : ℕ), 1 ≤ p → ∃ κ_p ≥ (0 : ℝ), ∃ C_p ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
        ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
          Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * t) x om| ^ (2 * p)) (P N) ∧
          ∫ om, |Z N ((N : ℝ) ^ 2 * t) x om| ^ (2 * p) ∂P N ≤
            C_p * ((t + ((N : ℝ) ^ 2)⁻¹) ^ p)⁻¹ *
              Real.exp (2 * (p : ℝ) * κ_p * |(x : ℝ)| / (N : ℝ)) := Iff.rfl

/-- Near-stationary microscopic initial-data predicate: uniform compact-box convergence in
probability of $\mathcal{I}_N(Z^N_0)$ to $z_0 \in C(\mathbb{R})$ together with uniform $L^{2p}$
sub-exponential moment and spatial Hölder increment bounds. -/
structure HasMicroscopicNearStationaryInit (P : ∀ N : ℕ, Measure (Ω N))
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (z₀ : C(ℝ, ℝ)) : Prop where
  /-- Compact-box convergence in probability of initial spatial interpolations to $z_0$. -/
  init_tendsto : ∀ K : ℝ, 0 < K → TendstoProbSeq P
    (fun N om ↦ lineCompactBoxSup K (spatialLinearInterp N (Z N 0 · om)) z₀) 0
  /-- Uniform initial $L^{2p}$ sub-exponential growth and spatial Hölder increment bounds. -/
  init_holder : ∀ (p : ℕ), 1 ≤ p → ∀ u ∈ Ioo (0 : ℝ) (1 / 2), ∃ κ_p ≥ (0 : ℝ), ∃ C_pu ≥ (0 : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ x y : ℤ,
      Integrable (fun om ↦ |Z N 0 x om| ^ (2 * p)) (P N) ∧
      (∫ om, |Z N 0 x om| ^ (2 * p) ∂P N ≤
        C_pu * Real.exp (2 * (p : ℝ) * κ_p * |(x : ℝ)| / (N : ℝ))) ∧
      Integrable (fun om ↦ |Z N 0 x om - Z N 0 y om| ^ (2 * p)) (P N) ∧
      ∫ om, |Z N 0 x om - Z N 0 y om| ^ (2 * p) ∂P N ≤
        C_pu * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) ^ (2 * (p : ℝ) * u) *
          Real.exp ((p : ℝ) * κ_p * (|(x : ℝ)| + |(y : ℝ)|) / (N : ℝ))

/-- Narrow-wedge ($\delta_0$) microscopic initial-data predicate: weak convergence in probability
$N^{-1}\sum_{x \in \mathbb{Z}} \varphi(x/N) Z^N_0(x) \to \varphi(0)$ against bounded continuous
$\varphi \in C_b(\mathbb{R})$ together with exponentially weighted $L^{2p}$ summability and moment
bounds. -/
structure HasMicroscopicNarrowWedgeInit (P : ∀ N : ℕ, Measure (Ω N))
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) : Prop where
  /-- Weak convergence in probability of rescaled initial lattice sums to $\delta_0$. -/
  dirac_tendsto : ∀ φ : ℝ →ᵇ ℝ, TendstoProbSeq P
    (fun N om ↦ if N = 0 then 0 else (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * Z N 0 x om)
    (φ 0)
  /-- Exponentially weighted $L^{2p}$ summability and uniform moment bounds at $t = 0$. -/
  weighted_moments : ∀ κ : ℝ, 0 < κ → ∀ (p : ℕ), 1 ≤ p → ∃ C_κp ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (∀ᵐ om ∂P N, Summable (fun x : ℤ ↦ Real.exp (κ * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om|)) ∧
    Integrable (fun om ↦ ((N : ℝ)⁻¹ *
      ∑' x : ℤ, Real.exp (κ * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om|) ^ (2 * p)) (P N) ∧
    ∫ om, ((N : ℝ)⁻¹ *
      ∑' x : ℤ, Real.exp (κ * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om|) ^ (2 * p) ∂P N ≤ C_κp

/-- Macroscopic path-realization predicate on $[a, b]$: `YPath N` is almost-surely measurable in
$\mathscr{D}([a, b], C(\mathbb{R}))$ and eventually coincides almost surely with the diffusively
rescaled spatial interpolation $t \mapsto \mathcal{I}_N(Z^N(N^2 t, \cdot))$. -/
structure HasMicroscopicPathRealizationOn (a b : ℝ) (P : ∀ N : ℕ, Measure (Ω N))
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (YPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace a b) : Prop where
  /-- Almost-sure Borel measurability of the macroscopic trajectories. -/
  aemeasurable : ∀ N, AEMeasurable (YPath N) (P N)
  /-- Eventual almost-sure agreement with diffusively rescaled spatial linear interpolation. -/
  eq_interp : ∀ᶠ N in atTop, ∀ᵐ om ∂P N, ∀ t : Icc a b,
    YPath N om t = spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * t.1) · om)

/-- Positive-time macroscopic path-realization predicate on $(0, T]$: `YPath N` and all of its
$[\varepsilon, T]$-restrictions ($0 < \varepsilon < T$) are almost-surely measurable and
eventually coincide almost surely with $t \mapsto \mathcal{I}_N(Z^N(N^2 t, \cdot))$. -/
structure HasMicroscopicPosPathRealization (T : ℝ) (P : ∀ N : ℕ, Measure (Ω N))
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (YPath : ∀ N : ℕ, Ω N → LinePosSkorokhodSpace T) : Prop where
  /-- Almost-sure Borel measurability of the positive-time trajectories. -/
  aemeasurable : ∀ N, AEMeasurable (YPath N) (P N)
  /-- Almost-sure Borel measurability of $[\varepsilon, T]$-restrictions ($0 < \varepsilon < T$). -/
  aemeasurable_restrict : ∀ (ε : ℝ) (hε : 0 < ε), ε < T → ∀ N : ℕ,
    AEMeasurable (fun om ↦ (YPath N om).restrictIcc hε) (P N)
  /-- Eventual almost-sure agreement with diffusively rescaled spatial linear interpolation. -/
  eq_interp : ∀ᶠ N in atTop, ∀ᵐ om ∂P N, ∀ t : Ioc (0 : ℝ) T,
    YPath N om t = spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * t.1) · om)

end MicroscopicPredicates

end ProbabilityTheory
