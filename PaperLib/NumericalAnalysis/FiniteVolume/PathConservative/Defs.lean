module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dal Maso–LeFloch–Murat Path Families and Nonconservative Products

Reusable mathematical infrastructure for nonconservative hyperbolic systems
$\partial_t \mathbf{u} + \mathcal{A}(\mathbf{u})\,\partial_x \mathbf{u} = 0$ directly on
`Fin N → ℝ` and `Matrix (Fin N) (Fin N) ℝ`:

1. **DLM path families** (`IsDLMPathFamily`, `straightSegmentPath`,
   `isDLMPathFamily_straightSegmentPath_of_convex`): Lipschitz-continuous path families connecting
   states in $\Omega \subseteq \mathbb{R}^N$ satisfying endpoint and diagonal-stationarity axioms.
2. **Nonconservative path integrals and dashed integrals** (`ncPathIntegral`,
   `ncDashedIntegral`, `IsGeneralizedRankineHugoniot`): Dal Maso–LeFloch–Murat integral along a
   path $\Phi$, generalized Rankine–Hugoniot jump condition, and vanishing on identical states.
3. **Conservative path independence and nonconservative path dependence**:
   when $\mathcal{A}(\mathbf{w}) = DF(\mathbf{w})$ on $\Omega$ (`ncPathIntegral_eq_sub_of_fderiv`),
   the DLM path integral depends only on endpoints (`F uR - F uL`) for every $C^1$ DLM path;
   conversely, `ncPathIntegral_path_dependent_example` exhibits a concrete $2 \times 2$
   nonconservative system where two valid DLM path families yield distinct integrals.
4. **Parabolic regularization and viscous profiles**:
   `IsParabolicRegularizationSol`, `IsViscousProfileODE`, `isViscousProfileODE_iff_travelingWave`,
   and `rankineHugoniot_of_viscousProfile_conservative`.

## Main declarations

- `PaperLib.NumericalAnalysis.FiniteVolume.IsDLMPathFamily`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isDLMPathFamily_def`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isDLMPathFamily_iff`,
  `PaperLib.NumericalAnalysis.FiniteVolume.straightSegmentPath`,
  `PaperLib.NumericalAnalysis.FiniteVolume.straightSegmentPath_def`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isDLMPathFamily_straightSegmentPath_of_convex`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isDLMPathFamily_straightSegmentPath_univ`,
  `PaperLib.NumericalAnalysis.FiniteVolume.ncPathIntegral`,
  `PaperLib.NumericalAnalysis.FiniteVolume.ncPathIntegral_def`,
  `PaperLib.NumericalAnalysis.FiniteVolume.ncPathIntegral_self`,
  `PaperLib.NumericalAnalysis.FiniteVolume.ncPathIntegral_straightSegmentPath`,
  `PaperLib.NumericalAnalysis.FiniteVolume.ncDashedIntegral`,
  `PaperLib.NumericalAnalysis.FiniteVolume.ncDashedIntegral_def`,
  `PaperLib.NumericalAnalysis.FiniteVolume.IsGeneralizedRankineHugoniot`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isGeneralizedRankineHugoniot_iff`,
  `PaperLib.NumericalAnalysis.FiniteVolume.ncPathIntegral_eq_sub_of_fderiv`,
  `PaperLib.NumericalAnalysis.FiniteVolume.linear_functional_ncPathIntegral_eq_sub`,
  `PaperLib.NumericalAnalysis.FiniteVolume.ncPathIntegral_path_dependent_example`,
  `PaperLib.NumericalAnalysis.FiniteVolume.IsParabolicRegularizationSol`,
  `PaperLib.NumericalAnalysis.FiniteVolume.IsViscousProfileODE`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isViscousProfileODE_iff_travelingWave`,
  `PaperLib.NumericalAnalysis.FiniteVolume.rankineHugoniot_of_viscousProfile_conservative`.

## References

- G. Dal Maso, P. G. LeFloch, and F. Murat, *Definition and weak stability of nonconservative
  products*, J. Math. Pures Appl. (9) 74 (1995), no. 6, 483–548.
- C. Parés, *Numerical methods for nonconservative hyperbolic systems: a theoretical framework*,
  SIAM J. Numer. Anal. 44 (2006), no. 1, 300–321, doi:10.1137/050628052.
- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Texts in Applied
  Mathematics, Cambridge University Press, 2002, doi:10.1017/CBO9780511791253.
-/

public section

namespace PaperLib.NumericalAnalysis.FiniteVolume

open Filter MeasureTheory Set Topology
open scoped Matrix

/-! ### 1. Dal Maso–LeFloch–Murat Path Families -/

section DLMPathFamily

/-- A Dal Maso–LeFloch–Murat (DLM) family of paths on a state domain `Ω : Set (Fin N → ℝ)`:
every pair `uL, uR ∈ Ω` is joined on `[0, 1]` by a Lipschitz path staying in `Ω`, with endpoints
`Φ 0 uL uR = uL`, `Φ 1 uL uR = uR`, and diagonal stationarity `Φ s u u = u`. -/
def IsDLMPathFamily {N : ℕ} (Ω : Set (Fin N → ℝ))
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  (∀ uL ∈ Ω, ∀ uR ∈ Ω, Φ 0 uL uR = uL ∧ Φ 1 uL uR = uR) ∧
    (∀ u ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, Φ s u u = u) ∧
    (∀ uL ∈ Ω, ∀ uR ∈ Ω,
      (∀ s ∈ Icc (0 : ℝ) 1, Φ s uL uR ∈ Ω) ∧
      ∃ K : NNReal, LipschitzOnWith K (fun s ↦ Φ s uL uR) (Icc (0 : ℝ) 1))

theorem isDLMPathFamily_def {N : ℕ} (Ω : Set (Fin N → ℝ))
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)) :
    IsDLMPathFamily Ω Φ =
      ((∀ uL ∈ Ω, ∀ uR ∈ Ω, Φ 0 uL uR = uL ∧ Φ 1 uL uR = uR) ∧
        (∀ u ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, Φ s u u = u) ∧
        (∀ uL ∈ Ω, ∀ uR ∈ Ω,
          (∀ s ∈ Icc (0 : ℝ) 1, Φ s uL uR ∈ Ω) ∧
          ∃ K : NNReal, LipschitzOnWith K (fun s ↦ Φ s uL uR) (Icc (0 : ℝ) 1))) := by rfl

@[grind =]
theorem isDLMPathFamily_iff {N : ℕ} (Ω : Set (Fin N → ℝ))
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)) :
    IsDLMPathFamily Ω Φ ↔
      (∀ uL ∈ Ω, ∀ uR ∈ Ω, Φ 0 uL uR = uL ∧ Φ 1 uL uR = uR) ∧
        (∀ u ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, Φ s u u = u) ∧
        (∀ uL ∈ Ω, ∀ uR ∈ Ω,
          (∀ s ∈ Icc (0 : ℝ) 1, Φ s uL uR ∈ Ω) ∧
          ∃ K : NNReal, LipschitzOnWith K (fun s ↦ Φ s uL uR) (Icc (0 : ℝ) 1)) := Iff.rfl

namespace IsDLMPathFamily

/-- Left-endpoint axiom $\Phi(0; u_L, u_R) = u_L$ of a DLM path family. -/
theorem zero_eq {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : IsDLMPathFamily Ω Φ) {uL uR : Fin N → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    Φ 0 uL uR = uL :=
  (hΦ.1 uL huL uR huR).1

/-- Right-endpoint axiom $\Phi(1; u_L, u_R) = u_R$ of a DLM path family. -/
theorem one_eq {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : IsDLMPathFamily Ω Φ) {uL uR : Fin N → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    Φ 1 uL uR = uR :=
  (hΦ.1 uL huL uR huR).2

/-- Diagonal stationarity $\Phi(s; u, u) = u$ on $[0, 1]$ of a DLM path family. -/
theorem self_eq {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : IsDLMPathFamily Ω Φ) {u : Fin N → ℝ} (hu : u ∈ Ω)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Φ s u u = u :=
  hΦ.2.1 u hu s hs

/-- Domain containment $\Phi(s; u_L, u_R) \in \Omega$ on $[0, 1]$ of a DLM path family. -/
theorem mem_dom {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : IsDLMPathFamily Ω Φ) {uL uR : Fin N → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Φ s uL uR ∈ Ω :=
  (hΦ.2.2 uL huL uR huR).1 s hs

end IsDLMPathFamily

/-- The canonical straight-segment path family
$\Phi_{\mathrm{seg}}(s; u_L, u_R) = (1 - s) u_L + s u_R = u_L + s (u_R - u_L)$. -/
def straightSegmentPath {N : ℕ} (s : ℝ) (uL uR : Fin N → ℝ) : Fin N → ℝ :=
  uL + s • (uR - uL)

theorem straightSegmentPath_def {N : ℕ} (s : ℝ) (uL uR : Fin N → ℝ) :
    straightSegmentPath s uL uR = uL + s • (uR - uL) := by rfl

@[simp, grind =]
theorem straightSegmentPath_zero {N : ℕ} (uL uR : Fin N → ℝ) :
    straightSegmentPath 0 uL uR = uL := by
  simp [straightSegmentPath_def]

@[simp, grind =]
theorem straightSegmentPath_one {N : ℕ} (uL uR : Fin N → ℝ) :
    straightSegmentPath 1 uL uR = uR := by
  simp [straightSegmentPath_def]

@[simp, grind =]
theorem straightSegmentPath_self {N : ℕ} (s : ℝ) (u : Fin N → ℝ) :
    straightSegmentPath s u u = u := by
  simp [straightSegmentPath_def]

/-- The straight-segment path has constant derivative $u_R - u_L$ at every parameter
$s \in \mathbb{R}$. -/
theorem hasDerivAt_straightSegmentPath {N : ℕ} (uL uR : Fin N → ℝ) (s : ℝ) :
    HasDerivAt (fun t ↦ straightSegmentPath t uL uR) (uR - uL) s := by
  have h : (fun t : ℝ ↦ straightSegmentPath t uL uR) = fun t ↦ uL + t • (uR - uL) :=
    funext fun t ↦ straightSegmentPath_def t uL uR
  rw [h]
  simpa using ((hasDerivAt_id s).smul_const (uR - uL)).const_add uL

/-- On any convex state domain $\Omega \subseteq \mathbb{R}^N$, `straightSegmentPath` is a DLM
path family. -/
theorem isDLMPathFamily_straightSegmentPath_of_convex {N : ℕ} {Ω : Set (Fin N → ℝ)}
    (hΩ : Convex ℝ Ω) :
    IsDLMPathFamily Ω (straightSegmentPath (N := N)) := by
  refine ⟨fun uL _ uR _ ↦ ⟨straightSegmentPath_zero uL uR, straightSegmentPath_one uL uR⟩,
    fun u _ s _ ↦ straightSegmentPath_self s u, fun uL huL uR huR ↦ ⟨?_, ?_⟩⟩
  · intro s hs
    have heq : straightSegmentPath s uL uR = (1 - s) • uL + s • uR := by
      ext i; simp [straightSegmentPath_def]; ring
    rw [heq]
    exact hΩ huL huR (sub_nonneg.mpr hs.2) hs.1 (by ring)
  · refine ⟨‖uR - uL‖₊, fun s _ t _ ↦ ?_⟩
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hdiff : straightSegmentPath s uL uR - straightSegmentPath t uL uR =
        (s - t) • (uR - uL) := by
      ext i; simp [straightSegmentPath_def]; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_comm, ← Real.dist_eq,
      ENNReal.ofReal_mul (by positivity), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

/-- `straightSegmentPath` is a DLM path family on the whole space $\mathbb{R}^N$. -/
theorem isDLMPathFamily_straightSegmentPath_univ (N : ℕ) :
    IsDLMPathFamily (univ : Set (Fin N → ℝ)) (straightSegmentPath (N := N)) :=
  isDLMPathFamily_straightSegmentPath_of_convex convex_univ

end DLMPathFamily

/-! ### 2. Nonconservative Path Integrals and Generalized Rankine–Hugoniot -/

section NonconservativeIntegral

/-- Nonconservative path integral along a path family `Φ`:
$\int_0^1 \mathcal{A}(\Phi(s; u_L, u_R))\,\partial_s \Phi(s; u_L, u_R)\,\mathrm{d}s$. -/
noncomputable def ncPathIntegral {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (uL uR : Fin N → ℝ) : Fin N → ℝ :=
  ∫ s in (0 : ℝ)..1,
    A (Φ s uL uR) *ᵥ deriv (fun t ↦ Φ t uL uR) s

theorem ncPathIntegral_def {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (uL uR : Fin N → ℝ) :
    ncPathIntegral A Φ uL uR =
      ∫ s in (0 : ℝ)..1,
        A (Φ s uL uR) *ᵥ deriv (fun t ↦ Φ t uL uR) s := by rfl

/-- When `Φ s u u = u` for all `s ∈ ℝ`, the path integral vanishes on identical states.
(More generally, it vanishes whenever `Φ · u u` is constant on an open neighborhood of `[0, 1]`.)
-/
theorem ncPathIntegral_self_of_const {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (u : Fin N → ℝ) (hconst : ∀ s : ℝ, Φ s u u = u) :
    ncPathIntegral A Φ u u = 0 := by
  rw [ncPathIntegral_def]
  have hfun : (fun s : ℝ ↦ A (Φ s u u) *ᵥ deriv (fun t ↦ Φ t u u) s) = fun _ ↦ 0 := by
    funext s
    have hderiv : deriv (fun t ↦ Φ t u u) s = 0 := by
      have h0 : (fun t : ℝ ↦ Φ t u u) = fun _ ↦ u := funext hconst
      rw [h0]
      exact deriv_const s u
    rw [hderiv, Matrix.mulVec_zero]
  rw [hfun, intervalIntegral.integral_zero]

/-- On a DLM path family `Φ`, if `Φ s u u = u` holds on `(0, 1)`, the path integral on `[0, 1]`
vanishes because `deriv (fun t ↦ Φ t u u) = 0` on `(0, 1)`. -/
theorem ncPathIntegral_self {N : ℕ} {Ω : Set (Fin N → ℝ)}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : IsDLMPathFamily Ω Φ) {u : Fin N → ℝ} (hu : u ∈ Ω) :
    ncPathIntegral A Φ u u = 0 := by
  rw [ncPathIntegral_def, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hae : ∀ᵐ s ∂volume, s ∈ Ioc (0 : ℝ) 1 →
      A (Φ s u u) *ᵥ deriv (fun t ↦ Φ t u u) s = 0 := by
    have hne : ∀ᵐ (s : ℝ) ∂volume, s ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hne] with s hs_ne hs
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs_ne⟩
    have hnhds : (fun t ↦ Φ t u u) =ᶠ[𝓝 s] fun _ ↦ u := by
      filter_upwards [Ioo_mem_nhds hs_mem.1 hs_mem.2] with t ht
      exact hΦ.self_eq hu ⟨ht.1.le, ht.2.le⟩
    have hderiv : deriv (fun t ↦ Φ t u u) s = 0 := by
      rw [hnhds.deriv_eq, deriv_const]
    rw [hderiv, Matrix.mulVec_zero]
  exact setIntegral_eq_zero_of_ae_eq_zero (Eventually.mono hae fun s hs hmem ↦ hs hmem)

/-- Along `straightSegmentPath`, the path integral simplifies to
$\int_0^1 \mathcal{A}((1 - s) u_L + s u_R)\,(u_R - u_L)\,\mathrm{d}s$. -/
theorem ncPathIntegral_straightSegmentPath {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (uL uR : Fin N → ℝ) :
    ncPathIntegral A straightSegmentPath uL uR =
      ∫ s in (0 : ℝ)..1, A (straightSegmentPath s uL uR) *ᵥ (uR - uL) := by
  rw [ncPathIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [(hasDerivAt_straightSegmentPath uL uR s).deriv]

/-- Dal Maso–LeFloch–Murat dashed integral on `[a, b]` for a function `u : ℝ → Fin N → ℝ` with
finite jump index type `ι` and left/right jump traces `traceL, traceR : ι → Fin N → ℝ`. -/
noncomputable def ncDashedIntegral {N : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (u : ℝ → Fin N → ℝ) (a b : ℝ) (traceL traceR : ι → Fin N → ℝ) : Fin N → ℝ :=
  (∫ x in a..b, A (u x) *ᵥ deriv u x) +
    ∑ m : ι, ncPathIntegral A Φ (traceL m) (traceR m)

theorem ncDashedIntegral_def {N : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (u : ℝ → Fin N → ℝ) (a b : ℝ) (traceL traceR : ι → Fin N → ℝ) :
    ncDashedIntegral A Φ u a b traceL traceR =
      (∫ x in a..b, A (u x) *ᵥ deriv u x) +
        ∑ m : ι, ncPathIntegral A Φ (traceL m) (traceR m) := by rfl

/-- When `u` is piecewise constant with a single jump `(uL, uR)` at `xJump` (`u x = uL` for
`x < xJump`, `u x = uR` for `xJump < x`), the smooth volume part of `ncDashedIntegral` on `[a, b]`
(for `a ≤ b`) vanishes and the dashed integral equals `ncPathIntegral A Φ uL uR`. -/
theorem ncDashedIntegral_single_step {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    {a b xJump : ℝ} (hab : a ≤ b) (uL uR : Fin N → ℝ)
    {u : ℝ → Fin N → ℝ}
    (huL : ∀ x < xJump, u x = uL) (huR : ∀ x > xJump, u x = uR) :
    ncDashedIntegral A Φ u a b (fun _ : Unit ↦ uL) (fun _ : Unit ↦ uR) =
      ncPathIntegral A Φ uL uR := by
  rw [ncDashedIntegral_def, Fintype.sum_unique]
  have hzero : ∫ x in a..b, A (u x) *ᵥ deriv u x = 0 := by
    have hae : ∀ᵐ x ∂volume, x ∈ Ioc a b → A (u x) *ᵥ deriv u x = 0 := by
      have hne : ∀ᵐ x ∂volume, x ≠ xJump := ae_iff.mpr (by simp)
      filter_upwards [hne] with x hx _
      have hderiv : deriv u x = 0 := by
        rcases lt_or_gt_of_ne hx with hlt | hgt
        · have hnhds : u =ᶠ[𝓝 x] fun _ ↦ uL :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ huL y hy
          rw [hnhds.deriv_eq, deriv_const]
        · have hnhds : u =ᶠ[𝓝 x] fun _ ↦ uR :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ huR y hy
          rw [hnhds.deriv_eq, deriv_const]
      rw [hderiv, Matrix.mulVec_zero]
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_zero_of_ae_eq_zero]
    exact Eventually.mono hae fun x hx hmem ↦ hx hmem
  rw [hzero, zero_add]

/-- The generalized Rankine–Hugoniot condition for a discontinuity `(uMinus, uPlus)` moving with
speed `σ` relative to `(A, Φ)`:
$\int_0^1 \mathcal{A}(\Phi(s; u_-, u_+))\,\partial_s \Phi(s; u_-, u_+)\,\mathrm{d}s
  = \sigma\,(u_+ - u_-)$. -/
def IsGeneralizedRankineHugoniot {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ) (uMinus uPlus : Fin N → ℝ) : Prop :=
  ncPathIntegral A Φ uMinus uPlus = σ • (uPlus - uMinus)

theorem isGeneralizedRankineHugoniot_def {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ) (uMinus uPlus : Fin N → ℝ) :
    IsGeneralizedRankineHugoniot A Φ σ uMinus uPlus =
      (ncPathIntegral A Φ uMinus uPlus = σ • (uPlus - uMinus)) := by rfl

@[simp, grind =]
theorem isGeneralizedRankineHugoniot_iff {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ) (uMinus uPlus : Fin N → ℝ) :
    IsGeneralizedRankineHugoniot A Φ σ uMinus uPlus ↔
      ncPathIntegral A Φ uMinus uPlus = σ • (uPlus - uMinus) := Iff.rfl

end NonconservativeIntegral

/-! ### 3. Conservative Path Independence & Nonconservative Path Dependence -/

section ConservativePathIndependence

/-- If a matrix field `A` equals the Jacobian `F'` of a vector flux `F` at every point along a path
`γ : ℝ → Fin N → ℝ` which is differentiable on `[0, 1]` with `γ' s = deriv γ s` and integrable
velocity-flux product, then the path integral equals `F (γ 1) - F (γ 0)` independent of `Φ`. -/
theorem ncPathIntegral_eq_sub_of_fderiv {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {F : (Fin N → ℝ) → Fin N → ℝ}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : IsDLMPathFamily Ω Φ)
    {uL uR : Fin N → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω)
    (hF : ∀ w ∈ Ω, ∃ F' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ),
      HasFDerivAt F F' w ∧ ∀ v, F' v = A w *ᵥ v)
    (hγ_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun t ↦ Φ t uL uR) s)
    (hγ_int : IntervalIntegrable
      (fun s ↦ A (Φ s uL uR) *ᵥ deriv (fun t ↦ Φ t uL uR) s) volume 0 1) :
    ncPathIntegral A Φ uL uR = F uR - F uL := by
  rw [ncPathIntegral_def]
  have hcomp : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ F (Φ t uL uR))
        (A (Φ s uL uR) *ᵥ deriv (fun t ↦ Φ t uL uR) s) s := by
    intro s hs
    obtain ⟨F', hF', hA⟩ := hF (Φ s uL uR) (hΦ.mem_dom huL huR hs)
    have hderiv := hF'.comp_hasDerivAt s (hγ_diff s hs).hasDerivAt
    rwa [hA] at hderiv
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (fun s hs ↦ (hcomp s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hcomp s ⟨hs.1.le, hs.2.le⟩) hγ_int
  simpa only [hΦ.zero_eq huL huR, hΦ.one_eq huL huR] using hint

/-- Straight-segment specialization of conservative path independence when `F` is $C^1$ on a
convex domain `Ω` containing `uL` and `uR`. -/
theorem ncPathIntegral_straightSegmentPath_eq_sub_of_fderiv {N : ℕ} {Ω : Set (Fin N → ℝ)}
    (hΩ : Convex ℝ Ω)
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {F : (Fin N → ℝ) → Fin N → ℝ}
    {uL uR : Fin N → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω)
    (hF : ∀ w ∈ Ω, ∃ F' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ),
      HasFDerivAt F F' w ∧ ∀ v, F' v = A w *ᵥ v)
    (hA_cont : ContinuousOn A Ω) :
    ncPathIntegral A straightSegmentPath uL uR = F uR - F uL := by
  have hΦ := isDLMPathFamily_straightSegmentPath_of_convex hΩ
  refine ncPathIntegral_eq_sub_of_fderiv hΦ huL huR hF
    (fun s _ ↦ (hasDerivAt_straightSegmentPath uL uR s).differentiableAt) ?_
  have hcont : ContinuousOn (fun s ↦ A (straightSegmentPath s uL uR) *ᵥ
      deriv (fun t ↦ straightSegmentPath t uL uR) s) (Icc (0 : ℝ) 1) := by
    have hseg : Continuous (fun s : ℝ ↦ straightSegmentPath s uL uR) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_straightSegmentPath uL uR s).continuousAt
    have hA_s : ContinuousOn (fun s ↦ A (straightSegmentPath s uL uR)) (Icc (0 : ℝ) 1) :=
      hA_cont.comp hseg.continuousOn (fun s hs ↦ hΦ.mem_dom huL huR hs)
    intro s hs
    have hmul : ContinuousWithinAt
        (fun t ↦ A (straightSegmentPath t uL uR) *ᵥ (uR - uL)) (Icc (0 : ℝ) 1) s := by
      rw [continuousWithinAt_pi]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).continuousAt.comp_continuousWithinAt
          ((continuous_apply i).continuousAt.comp_continuousWithinAt (hA_s s hs))).mul
          continuousWithinAt_const
    refine hmul.congr (fun t _ ↦ ?_) ?_
    · rw [(hasDerivAt_straightSegmentPath uL uR t).deriv]
    · rw [(hasDerivAt_straightSegmentPath uL uR s).deriv]
  exact hcont.intervalIntegrable_of_Icc (by norm_num)

/-- Conserved scalar linear combination along a smooth path family: if `α ⬝ᵥ (A w *ᵥ v) = g' v`
where `g : (Fin N → ℝ) → ℝ` has derivative `g'` at every `w ∈ Ω`, then
`α ⬝ᵥ ncPathIntegral A Φ uL uR = g uR - g uL`. -/
theorem linear_functional_ncPathIntegral_eq_sub {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (α : Fin N → ℝ) (g : (Fin N → ℝ) → ℝ)
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : IsDLMPathFamily Ω Φ)
    {uL uR : Fin N → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω)
    (hg : ∀ w ∈ Ω, ∃ g' : (Fin N → ℝ) →L[ℝ] ℝ,
      HasFDerivAt g g' w ∧ ∀ v, g' v = α ⬝ᵥ (A w *ᵥ v))
    (hγ_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun t ↦ Φ t uL uR) s)
    (hγ_int : IntervalIntegrable
      (fun s ↦ A (Φ s uL uR) *ᵥ deriv (fun t ↦ Φ t uL uR) s) volume 0 1) :
    α ⬝ᵥ ncPathIntegral A Φ uL uR = g uR - g uL := by
  rw [ncPathIntegral_def]
  let L : (Fin N → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin N, α i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i
  have hL_apply : ∀ v : Fin N → ℝ, L v = α ⬝ᵥ v := fun v ↦ by
    simp [L, dotProduct]
  have hL_int : IntervalIntegrable
      (fun s ↦ α ⬝ᵥ (A (Φ s uL uR) *ᵥ deriv (fun t ↦ Φ t uL uR) s)) volume 0 1 := by
    simp_rw [← hL_apply]
    exact ⟨L.integrable_comp hγ_int.1, L.integrable_comp hγ_int.2⟩
  have hdot : α ⬝ᵥ (∫ s in (0 : ℝ)..1, A (Φ s uL uR) *ᵥ deriv (fun t ↦ Φ t uL uR) s) =
      ∫ s in (0 : ℝ)..1, α ⬝ᵥ (A (Φ s uL uR) *ᵥ deriv (fun t ↦ Φ t uL uR) s) := by
    simp_rw [← hL_apply]
    exact (L.intervalIntegral_comp_comm hγ_int).symm
  rw [hdot]
  have hcomp : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ g (Φ t uL uR))
        (α ⬝ᵥ (A (Φ s uL uR) *ᵥ deriv (fun t ↦ Φ t uL uR) s)) s := by
    intro s hs
    obtain ⟨g', hg', hα⟩ := hg (Φ s uL uR) (hΦ.mem_dom huL huR hs)
    have hderiv := hg'.comp_hasDerivAt s (hγ_diff s hs).hasDerivAt
    rwa [hα] at hderiv
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (fun s hs ↦ (hcomp s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hcomp s ⟨hs.1.le, hs.2.le⟩) hL_int
  simpa only [hΦ.zero_eq huL huR, hΦ.one_eq huL huR] using hint

/-- Explicit nonconservative path-dependence theorem: for the genuine nonconservative
$2 \times 2$ matrix field $\mathcal{A}(u_0, u_1)$ with $(0, 1)$-entry $u_0$ and all other entries
$0$, both `straightSegmentPath` and the coordinate-split path
`Φ₂ s uL uR = ![uL 0 + s^2 * (uR 0 - uL 0), uL 1 + s * (uR 1 - uL 1)]` are valid DLM path
families on `ℝ²`, yet assign `![1/2, 0]` and `![1/3, 0]` (hence strictly distinct values) between
`![0, 0]` and `![1, 1]`. -/
theorem ncPathIntegral_path_dependent_example :
    let A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun u ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then u 0 else 0
    let Φ₁ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := straightSegmentPath (N := 2)
    let Φ₂ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun s uL uR i ↦
        if i = 0 then uL 0 + s ^ 2 * (uR 0 - uL 0) else uL 1 + s * (uR 1 - uL 1)
    IsDLMPathFamily univ Φ₁ ∧ IsDLMPathFamily univ Φ₂ ∧
      ncPathIntegral A Φ₁ ![0, 0] ![1, 1] = ![1 / 2, 0] ∧
      ncPathIntegral A Φ₂ ![0, 0] ![1, 1] = ![1 / 3, 0] ∧
      ncPathIntegral A Φ₁ ![0, 0] ![1, 1] ≠ ncPathIntegral A Φ₂ ![0, 0] ![1, 1] := by
  intro A Φ₁ Φ₂
  have hDLM2 : IsDLMPathFamily univ Φ₂ := by
    refine ⟨fun uL _ uR _ ↦ ⟨?_, ?_⟩, fun u _ s _ ↦ ?_, fun uL _ uR _ ↦ ⟨fun _ _ ↦ trivial, ?_⟩⟩
    · ext i; fin_cases i <;> simp [Φ₂]
    · ext i; fin_cases i <;> simp [Φ₂]
    · ext i; fin_cases i <;> simp [Φ₂]
    · let K0 : NNReal := ⟨2 * |uR 0 - uL 0| + |uR 1 - uL 1|, by positivity⟩
      refine ⟨K0, fun s hs t ht ↦ ?_⟩
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      have hle : ‖Φ₂ s uL uR - Φ₂ t uL uR‖ ≤ (K0 : ℝ) * dist s t := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        fin_cases i
        · have hd : (Φ₂ s uL uR - Φ₂ t uL uR) 0 = (s + t) * (s - t) * (uR 0 - uL 0) := by
            simp only [Pi.sub_apply, Φ₂, ↓reduceIte]; ring
          change ‖(Φ₂ s uL uR - Φ₂ t uL uR) 0‖ ≤ (K0 : ℝ) * dist s t
          rw [Real.norm_eq_abs, hd, abs_mul, abs_mul]
          have hst : |s + t| ≤ 2 :=
            abs_le.mpr ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
          have hK0 : 2 * |uR 0 - uL 0| ≤ (K0 : ℝ) := by
            change 2 * |uR 0 - uL 0| ≤ 2 * |uR 0 - uL 0| + |uR 1 - uL 1|
            linarith [abs_nonneg (uR 1 - uL 1)]
          calc |s + t| * |s - t| * |uR 0 - uL 0|
              ≤ 2 * |s - t| * |uR 0 - uL 0| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hst (abs_nonneg _))
                  (abs_nonneg _)
            _ = (2 * |uR 0 - uL 0|) * |s - t| := by ring
            _ ≤ (K0 : ℝ) * dist s t := by
                rw [Real.dist_eq]
                exact mul_le_mul_of_nonneg_right hK0 (abs_nonneg _)
        · have hd : (Φ₂ s uL uR - Φ₂ t uL uR) 1 = (s - t) * (uR 1 - uL 1) := by
            simp only [Pi.sub_apply, Φ₂]
            change (uL 1 + s * (uR 1 - uL 1)) - (uL 1 + t * (uR 1 - uL 1)) =
              (s - t) * (uR 1 - uL 1)
            ring
          change ‖(Φ₂ s uL uR - Φ₂ t uL uR) 1‖ ≤ (K0 : ℝ) * dist s t
          have hK1 : |uR 1 - uL 1| ≤ (K0 : ℝ) := by
            change |uR 1 - uL 1| ≤ 2 * |uR 0 - uL 0| + |uR 1 - uL 1|
            linarith [abs_nonneg (uR 0 - uL 0)]
          rw [Real.norm_eq_abs, hd, abs_mul, mul_comm |s - t|, Real.dist_eq]
          exact mul_le_mul_of_nonneg_right hK1 (abs_nonneg _)
      calc ENNReal.ofReal ‖Φ₂ s uL uR - Φ₂ t uL uR‖
          ≤ ENNReal.ofReal ((K0 : ℝ) * dist s t) := ENNReal.ofReal_le_ofReal hle
        _ = (K0 : ENNReal) * ENNReal.ofReal (dist s t) := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hderiv1 : ∀ s : ℝ, deriv (fun t ↦ Φ₁ t ![0, 0] ![1, 1]) s = ![1, 1] := by
    intro s
    have hd := (hasDerivAt_straightSegmentPath ![0, 0] ![1, 1] s).deriv
    have hsub : (![1, 1] : Fin 2 → ℝ) - ![0, 0] = ![1, 1] := by ext i; fin_cases i <;> simp
    simpa [Φ₁, hsub] using hd
  have hfun1 : (fun s ↦ A (Φ₁ s ![0, 0] ![1, 1]) *ᵥ
      deriv (fun t ↦ Φ₁ t ![0, 0] ![1, 1]) s) = fun s : ℝ ↦ ![s, 0] := by
    funext s; ext i; fin_cases i <;>
      · rw [hderiv1 s]; simp [A, Φ₁, straightSegmentPath_def, Matrix.mulVec, dotProduct]
  have hderiv2 : ∀ s : ℝ, deriv (fun t ↦ Φ₂ t ![0, 0] ![1, 1]) s = ![2 * s, 1] := by
    intro s
    have hfun : (fun t ↦ Φ₂ t ![0, 0] ![1, 1]) = fun t : ℝ ↦ ![t ^ 2, t] := by
      funext t; ext i; fin_cases i <;> simp [Φ₂]
    rw [hfun]
    have hd0 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa [two_mul] using hasDerivAt_pow 2 s
    have hd1 : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
    have hpi : HasDerivAt (fun t : ℝ ↦ (![t ^ 2, t] : Fin 2 → ℝ)) ![2 * s, 1] s := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hd0
      · simpa using hd1
    exact hpi.deriv
  have hfun2 : (fun s ↦ A (Φ₂ s ![0, 0] ![1, 1]) *ᵥ
      deriv (fun t ↦ Φ₂ t ![0, 0] ![1, 1]) s) = fun s : ℝ ↦ ![s ^ 2, 0] := by
    funext s; ext i; fin_cases i <;>
      · rw [hderiv2 s]; simp [A, Φ₂, Matrix.mulVec, dotProduct]
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ (![s, 0] : Fin 2 → ℝ)) volume 0 1 :=
    Continuous.intervalIntegrable (by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> continuity) 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ (![s ^ 2, 0] : Fin 2 → ℝ)) volume 0 1 :=
    Continuous.intervalIntegrable (by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> continuity) 0 1
  have hI1 : ncPathIntegral A Φ₁ ![0, 0] ![1, 1] = ![1 / 2, 0] := by
    rw [ncPathIntegral_def, hfun1]
    ext k
    let pk : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k
    change pk (∫ s in (0 : ℝ)..1, (![s, 0] : Fin 2 → ℝ)) = (![1 / 2, 0] : Fin 2 → ℝ) k
    rw [← pk.intervalIntegral_comp_comm hint1]
    fin_cases k
    · simp_rw [pk, ContinuousLinearMap.proj_apply]
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := fun s _ ↦ by
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
          simpa [two_mul] using hasDerivAt_pow 2 s
        simpa using hpow.div_const 2
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_id.intervalIntegrable 0 1)
      norm_num at h
      simpa using h
    · simp [pk]
  have hI2 : ncPathIntegral A Φ₂ ![0, 0] ![1, 1] = ![1 / 3, 0] := by
    rw [ncPathIntegral_def, hfun2]
    ext k
    let pk : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k
    change pk (∫ s in (0 : ℝ)..1, (![s ^ 2, 0] : Fin 2 → ℝ)) = (![1 / 3, 0] : Fin 2 → ℝ) k
    rw [← pk.intervalIntegral_comp_comm hint2]
    fin_cases k
    · simp_rw [pk, ContinuousLinearMap.proj_apply]
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (s ^ 2) s :=
        fun s _ ↦ by
          have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * s ^ 2) s := by
            simpa using hasDerivAt_pow 3 s
          simpa using hp.div_const 3
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_pow 2).intervalIntegrable 0 1)
      norm_num at h
      simpa using h
    · simp [pk]
  refine ⟨isDLMPathFamily_straightSegmentPath_univ 2, hDLM2, hI1, hI2, ?_⟩
  rw [hI1, hI2]
  intro heq
  have h0 := congrFun heq 0
  norm_num at h0

end ConservativePathIndependence

/-! ### 4. Parabolic Regularization and Viscous Profiles -/

section ViscousProfile

/-- Traveling-wave solution predicate for the parabolic regularization
$\partial_t \mathbf{u}^\varepsilon + \mathcal{A}(\mathbf{u}^\varepsilon)\,\partial_x
\mathbf{u}^\varepsilon = \varepsilon\,\partial_x(\mathcal{R}(\mathbf{u}^\varepsilon)\,
\partial_x \mathbf{u}^\varepsilon)$. -/
def IsParabolicRegularizationSol {N : ℕ}
    (A R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (u : ℝ × ℝ → Fin N → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun τ ↦ u (x, τ)) t + A (u (x, t)) *ᵥ deriv (fun y ↦ u (y, t)) x =
      ε • deriv (fun y ↦ R (u (y, t)) *ᵥ deriv (fun z ↦ u (z, t)) y) x

/-- Viscous profile ordinary differential equation
$-\sigma\,\mathbf{v}'(\chi) + \mathcal{A}(\mathbf{v}(\chi))\,\mathbf{v}'(\chi)
= (\mathcal{R}(\mathbf{v}(\chi))\,\mathbf{v}'(\chi))'$. -/
def IsViscousProfileODE {N : ℕ}
    (A R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (v : ℝ → Fin N → ℝ) : Prop :=
  ∀ χ : ℝ,
    -(σ • deriv v χ) + A (v χ) *ᵥ deriv v χ =
      deriv (fun s ↦ R (v s) *ᵥ deriv v s) χ

theorem isParabolicRegularizationSol_def {N : ℕ}
    (A R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (u : ℝ × ℝ → Fin N → ℝ) :
    IsParabolicRegularizationSol A R ε u =
      (∀ x t : ℝ,
        deriv (fun τ ↦ u (x, τ)) t + A (u (x, t)) *ᵥ deriv (fun y ↦ u (y, t)) x =
          ε • deriv (fun y ↦ R (u (y, t)) *ᵥ deriv (fun z ↦ u (z, t)) y) x) := by rfl

@[grind =]
theorem isParabolicRegularizationSol_iff {N : ℕ}
    (A R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (u : ℝ × ℝ → Fin N → ℝ) :
    IsParabolicRegularizationSol A R ε u ↔
      ∀ x t : ℝ,
        deriv (fun τ ↦ u (x, τ)) t + A (u (x, t)) *ᵥ deriv (fun y ↦ u (y, t)) x =
          ε • deriv (fun y ↦ R (u (y, t)) *ᵥ deriv (fun z ↦ u (z, t)) y) x := Iff.rfl

theorem isViscousProfileODE_def {N : ℕ}
    (A R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (v : ℝ → Fin N → ℝ) :
    IsViscousProfileODE A R σ v =
      (∀ χ : ℝ,
        -(σ • deriv v χ) + A (v χ) *ᵥ deriv v χ =
          deriv (fun s ↦ R (v s) *ᵥ deriv v s) χ) := by rfl

@[grind =]
theorem isViscousProfileODE_iff {N : ℕ}
    (A R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (v : ℝ → Fin N → ℝ) :
    IsViscousProfileODE A R σ v ↔
      ∀ χ : ℝ,
        -(σ • deriv v χ) + A (v χ) *ᵥ deriv v χ =
          deriv (fun s ↦ R (v s) *ᵥ deriv v s) χ := Iff.rfl

/-- Traveling-wave equivalence: for `ε > 0`, `u^ε(x, t) = v ((x - σ * t) / ε)` solves the
parabolic regularization if and only if `v` satisfies the viscous-profile ODE. -/
theorem isViscousProfileODE_iff_travelingWave {N : ℕ}
    (A R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) {v : ℝ → Fin N → ℝ}
    (hv : Differentiable ℝ v)
    (hRv : Differentiable ℝ (fun s ↦ R (v s) *ᵥ deriv v s))
    {ε : ℝ} (hε : 0 < ε) :
    IsViscousProfileODE A R σ v ↔
      IsParabolicRegularizationSol A R ε (fun p ↦ v ((p.1 - σ * p.2) / ε)) := by
  have hε0 : ε ≠ 0 := hε.ne'
  let θ : ℝ × ℝ → ℝ := fun p ↦ (p.1 - σ * p.2) / ε
  have hθ_x : ∀ x t : ℝ, HasDerivAt (fun y ↦ θ (y, t)) ε⁻¹ x := fun x t ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - σ * t) / ε) ((1 - 0) / ε) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (σ * t))).div_const ε
    simpa [θ, one_div] using h1
  have ht_deriv : ∀ x t : ℝ,
      deriv (fun τ ↦ v (θ (x, τ))) t = (-(σ / ε)) • deriv v (θ (x, t)) := fun x t ↦ by
    have hθ : HasDerivAt (fun τ ↦ θ (x, τ)) (-(σ / ε)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (x - σ * τ) / ε) ((0 - σ * 1) / ε) t :=
        ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul σ)).div_const ε
      simpa [θ, neg_div] using h1
    exact ((hv (θ (x, t))).hasDerivAt.scomp t hθ).deriv
  have hx_deriv : ∀ x t : ℝ,
      deriv (fun y ↦ v (θ (y, t))) x = ε⁻¹ • deriv v (θ (x, t)) := fun x t ↦
    ((hv (θ (x, t))).hasDerivAt.scomp x (hθ_x x t)).deriv
  have hdiff_deriv : ∀ x t : ℝ,
      deriv (fun y ↦ R (v (θ (y, t))) *ᵥ deriv (fun z ↦ v (θ (z, t))) y) x =
        (ε⁻¹ * ε⁻¹) • deriv (fun s ↦ R (v s) *ᵥ deriv v s) (θ (x, t)) := fun x t ↦ by
    have heq : (fun y ↦ R (v (θ (y, t))) *ᵥ deriv (fun z ↦ v (θ (z, t))) y) =
        fun y ↦ ε⁻¹ • (R (v (θ (y, t))) *ᵥ deriv v (θ (y, t))) := by
      funext y
      rw [hx_deriv y t, Matrix.mulVec_smul]
    rw [heq]
    have hcomp := (((hRv (θ (x, t))).hasDerivAt.scomp x (hθ_x x t)).const_smul ε⁻¹).deriv
    change deriv (fun y ↦ ε⁻¹ • (R (v (θ (y, t))) *ᵥ deriv v (θ (y, t)))) x =
        (ε⁻¹ * ε⁻¹) • deriv (fun s ↦ R (v s) *ᵥ deriv v s) (θ (x, t))
    have hfun : (fun y ↦ ε⁻¹ • (R (v (θ (y, t))) *ᵥ deriv v (θ (y, t)))) =
        ε⁻¹ • ((fun s ↦ R (v s) *ᵥ deriv v s) ∘ fun y ↦ θ (y, t)) := rfl
    rw [hfun, hcomp, smul_smul]
  constructor
  · intro hode x t
    change deriv (fun τ ↦ v (θ (x, τ))) t +
        A (v (θ (x, t))) *ᵥ deriv (fun y ↦ v (θ (y, t))) x =
      ε • deriv (fun y ↦ R (v (θ (y, t))) *ᵥ deriv (fun z ↦ v (θ (z, t))) y) x
    rw [ht_deriv x t, hx_deriv x t, hdiff_deriv x t, Matrix.mulVec_smul]
    have hscaled := congrArg (fun w : Fin N → ℝ ↦ ε⁻¹ • w) (hode (θ (x, t)))
    simp only [smul_add, smul_neg, smul_smul] at hscaled
    calc (-(σ / ε)) • deriv v (θ (x, t)) +
            ε⁻¹ • (A (v (θ (x, t))) *ᵥ deriv v (θ (x, t)))
        = -((ε⁻¹ * σ) • deriv v (θ (x, t))) +
            ε⁻¹ • (A (v (θ (x, t))) *ᵥ deriv v (θ (x, t))) := by
            congr 1; rw [← neg_smul]; congr 1; ring
      _ = ε⁻¹ • deriv (fun s ↦ R (v s) *ᵥ deriv v s) (θ (x, t)) := hscaled
      _ = ε • ((ε⁻¹ * ε⁻¹) • deriv (fun s ↦ R (v s) *ᵥ deriv v s) (θ (x, t))) := by
            rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hε0, one_mul]
  · intro hsol χ
    have h := hsol (ε * χ) 0
    have hθ : θ (ε * χ, 0) = χ := by simp [θ, mul_div_cancel_left₀ _ hε0]
    change deriv (fun τ ↦ v (θ (ε * χ, τ))) 0 +
        A (v (θ (ε * χ, 0))) *ᵥ deriv (fun y ↦ v (θ (y, 0))) (ε * χ) =
      ε • deriv (fun y ↦ R (v (θ (y, 0))) *ᵥ deriv (fun z ↦ v (θ (z, 0))) y) (ε * χ) at h
    rw [ht_deriv, hx_deriv, hdiff_deriv, hθ, Matrix.mulVec_smul] at h
    have hscaled := congrArg (fun w : Fin N → ℝ ↦ ε • w) h
    simp only [smul_add, smul_smul] at hscaled
    have h1 : ε * -(σ / ε) = -σ := by field_simp [hε0]
    have h2 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε0
    have h3 : ε * (ε * (ε⁻¹ * ε⁻¹)) = 1 := by field_simp [hε0]
    rw [h1, h2, h3, one_smul, one_smul, neg_smul] at hscaled
    exact hscaled

private lemma tendsto_mulVec {N : ℕ} {α : Type*} {l : Filter α}
    {M : α → Matrix (Fin N) (Fin N) ℝ} {M₀ : Matrix (Fin N) (Fin N) ℝ}
    {w : α → Fin N → ℝ} {w₀ : Fin N → ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun s ↦ M s *ᵥ w s) l (𝓝 (M₀ *ᵥ w₀)) := by
  rw [tendsto_pi_nhds]
  intro i
  change Tendsto (fun s ↦ ∑ j : Fin N, M s i j * w s j) l
    (𝓝 (∑ j : Fin N, M₀ i j * w₀ j))
  exact tendsto_finsetSum Finset.univ fun j _ ↦
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) j).mul
      (tendsto_pi_nhds.mp hw j))

/-- In a conservative system ($\mathcal{A} = DF$), integrating the viscous-profile ODE with
vanishing derivative at $\pm\infty$ recovers the classical Rankine–Hugoniot jump condition
$F(\mathbf{u}_+) - F(\mathbf{u}_-) = \sigma\,(\mathbf{u}_+ - \mathbf{u}_-)$ independently of
the diffusion matrix $\mathcal{R}$. -/
theorem rankineHugoniot_of_viscousProfile_conservative {N : ℕ}
    {A R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {F : (Fin N → ℝ) → Fin N → ℝ}
    {σ : ℝ} {v : ℝ → Fin N → ℝ} {uMinus uPlus : Fin N → ℝ}
    (hv_diff : Differentiable ℝ v)
    (hRv_deriv : Differentiable ℝ (fun s ↦ R (v s) *ᵥ deriv v s))
    (hF : ∀ χ : ℝ, ∃ F' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ),
      HasFDerivAt F F' (v χ) ∧ ∀ w, F' w = A (v χ) *ᵥ w)
    (hF_cont_m : ContinuousAt F uMinus) (hF_cont_p : ContinuousAt F uPlus)
    (hR_cont_m : ContinuousAt R uMinus) (hR_cont_p : ContinuousAt R uPlus)
    (hlim_m : Tendsto v atBot (𝓝 uMinus)) (hlim_p : Tendsto v atTop (𝓝 uPlus))
    (hdlim_m : Tendsto (deriv v) atBot (𝓝 0)) (hdlim_p : Tendsto (deriv v) atTop (𝓝 0))
    (hode : IsViscousProfileODE A R σ v) :
    F uPlus - F uMinus = σ • (uPlus - uMinus) := by
  let G : ℝ → Fin N → ℝ := fun χ ↦ -(σ • v χ) + F (v χ)
  let H : ℝ → Fin N → ℝ := fun χ ↦ R (v χ) *ᵥ deriv v χ
  have hG_deriv : ∀ χ : ℝ, HasDerivAt G (-(σ • deriv v χ) + A (v χ) *ᵥ deriv v χ) χ := by
    intro χ
    obtain ⟨F', hF', hA⟩ := hF χ
    have h1 := ((hv_diff χ).hasDerivAt.const_smul σ).neg
    have h2 := hF'.comp_hasDerivAt χ (hv_diff χ).hasDerivAt
    rw [hA] at h2
    exact h1.add h2
  have hGH_deriv : ∀ χ : ℝ, deriv G χ = deriv H χ := fun χ ↦ by
    rw [(hG_deriv χ).deriv]
    exact hode χ
  have hdiff_zero : ∀ χ : ℝ, deriv (fun s ↦ G s - H s) χ = 0 := fun χ ↦ by
    change deriv (G - H) χ = 0
    rw [deriv_sub (hG_deriv χ).differentiableAt (hRv_deriv χ), hGH_deriv χ, sub_self]
  have hconst : ∀ L : ℝ, G L - H L = G (-L) - H (-L) := fun L ↦
    is_const_of_deriv_eq_zero (fun χ ↦ (hG_deriv χ).differentiableAt.sub (hRv_deriv χ))
      hdiff_zero L (-L)
  have hG_p : Tendsto G atTop (𝓝 (-(σ • uPlus) + F uPlus)) :=
    (hlim_p.const_smul σ).neg.add (hF_cont_p.tendsto.comp hlim_p)
  have hG_m : Tendsto (fun L : ℝ ↦ G (-L)) atTop (𝓝 (-(σ • uMinus) + F uMinus)) :=
    ((hlim_m.comp tendsto_neg_atTop_atBot).const_smul σ).neg.add
      (hF_cont_m.tendsto.comp (hlim_m.comp tendsto_neg_atTop_atBot))
  have hR_mul_p : Tendsto H atTop (𝓝 0) := by
    simpa [H, Matrix.mulVec_zero] using
      tendsto_mulVec (hR_cont_p.tendsto.comp hlim_p) hdlim_p
  have hR_mul_m : Tendsto (fun L : ℝ ↦ H (-L)) atTop (𝓝 0) := by
    simpa [H, Matrix.mulVec_zero] using
      tendsto_mulVec (hR_cont_m.tendsto.comp (hlim_m.comp tendsto_neg_atTop_atBot))
        (hdlim_m.comp tendsto_neg_atTop_atBot)
  have hlhs : Tendsto (fun L : ℝ ↦ G L - H L) atTop (𝓝 (-(σ • uPlus) + F uPlus - 0)) :=
    hG_p.sub hR_mul_p
  have hrhs : Tendsto (fun L : ℝ ↦ G (-L) - H (-L)) atTop (𝓝 (-(σ • uMinus) + F uMinus - 0)) :=
    hG_m.sub hR_mul_m
  have hlhs' : Tendsto (fun L : ℝ ↦ G (-L) - H (-L)) atTop (𝓝 (-(σ • uPlus) + F uPlus - 0)) :=
    hlhs.congr (fun L ↦ hconst L)
  have heq := tendsto_nhds_unique hlhs' hrhs
  simp only [sub_zero] at heq
  have hsub : F uPlus - F uMinus = σ • uPlus - σ • uMinus := by
    ext i
    have hi := congrFun heq i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  simpa [smul_sub] using hsub

end ViscousProfile

end PaperLib.NumericalAnalysis.FiniteVolume
