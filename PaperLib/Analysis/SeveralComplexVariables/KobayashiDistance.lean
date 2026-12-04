/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KobayashiMetric

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic

/-!
# Single-Disc Kobayashi–Lempert Distance on Open Convex Domains

This module develops Vigué's single-disc theory of the Kobayashi and Lempert distances on open
convex domains $D$ in complex normed and Banach spaces $V$, together with the sharp Harris–KRS
diameter lower bound and canonical `[Fact]`-driven metric, completeness, and quasi-geodesic
structures on `Complex.KobayashiDomain D`.

Specifically:
1. **Extended single-disc Lempert distance** (`PaperLib.Complex.kobayashiDomainEDist`):
   infimum in $[0, \infty]$ of the Poincaré distance `TauCeti.hyperbolicDist 0 γ` over holomorphic
   discs $\varphi : \mathbb{D} \to D$ sending $0 \mapsto z$ and $\gamma \mapsto w$, satisfying
   reflexivity on $D$, symmetry via disc Möbius involutions, holomorphic contraction, domain
   monotonicity, and local Euclidean-ball upper bounds.
2. **Vigué's two-disc glueing theorem and $\delta_D = k_D$ on open convex Banach domains**:
   given two holomorphic discs meeting at an interior basepoint $y \in D$, explicit interpolation of
   the difference slope `dslope (φ₁ - φ₂) 0` produces a single holomorphic disc whose boundary trace
   lies in a compact subset of $D$; geometric Hahn–Banach separation combined with the complex
   maximum modulus principle keeps the entire closed unit disc inside $D$. This yields the triangle
   inequality `PaperLib.Complex.kobayashiDomainEDist_triangle`, finiteness
   `PaperLib.Complex.kobayashiDomainEDist_lt_top`, Vigué's equality
   `PaperLib.Complex.kobayashiDistOn_eq_lempertDistOn` ($k_D = \delta_D$), and the single-disc
   infimum formula `PaperLib.Complex.kobayashiDistOn_eq_sInf_hyperbolicDist`.
3. **Sharp Harris–KRS diameter lower bound and norm-convergence property**:
   on any bounded open domain $D \subseteq V$ in a nontrivial complex normed space, every pair
   $x, y \in D$ satisfies $\|x - y\| < \mathrm{diam}(D)$
   (`PaperLib.Complex.norm_sub_lt_diam_of_isOpen`), and when $D$ is also convex,
   $\mathrm{artanh}(\|x - y\| / \mathrm{diam}(D)) \le k_D(x, y)$
   (`PaperLib.Complex.artanh_norm_sub_div_diam_le_kobayashiDistOn`), implying that
   $k_D(x_n, y_n) \to 0$ forces $\|x_n - y_n\| \to 0$
   (`PaperLib.Complex.tendsto_norm_sub_zero_of_tendsto_kobayashiDistOn_zero`).
4. **Canonical `[Fact]` instances and concrete witnesses**:
   `MetricSpace`, `CompleteSpace`, `IsLengthSpace`, `ProperSpace`, `IsGeodesicSpace`, homeomorphism
   with `{x : V // x ∈ D}`, and $(1, \kappa)$-quasi-geodesics on `Complex.KobayashiDomain D`, along
   with exact evaluations on unit balls and sharpness witnesses on $\mathbb{C}$ and disjoint unions
   of discs.

## Main declarations

- `PaperLib.Complex.kobayashiDomainEDist`, `PaperLib.Complex.kobayashiDomainEDist_def`,
  `PaperLib.Complex.kobayashiDomainEDist_le_of_isHolomorphicDisc`,
  `PaperLib.Complex.le_kobayashiDomainEDist_iff`, `PaperLib.Complex.kobayashiDomainEDist_self`,
  `PaperLib.Complex.kobayashiDomainEDist_comm`,
  `PaperLib.Complex.kobayashiDomainEDist_holomorphic_le`,
  `PaperLib.Complex.kobayashiDomainEDist_mono`,
  `PaperLib.Complex.kobayashiDomainEDist_le_of_ball_subset`:
  extended single-disc Lempert distance and functorial properties.
- `PaperLib.Complex.exists_isHolomorphicDisc_vigue_glue`,
  `PaperLib.Complex.kobayashiDomainEDist_triangle`,
  `PaperLib.Complex.kobayashiDomainEDist_lt_top`,
  `PaperLib.Complex.toReal_kobayashiDomainEDist_eq_lempertDistOn`,
  `PaperLib.Complex.lempertDistOn_triangle`,
  `PaperLib.Complex.kobayashiDistOn_eq_lempertDistOn`,
  `PaperLib.Complex.kobayashiDistOn_eq_sInf_hyperbolicDist`:
  Vigué's two-disc glueing theorem, finiteness, and equality $k_D = \delta_D$ on open convex
  subsets of complex Banach spaces.
- `PaperLib.Complex.norm_sub_lt_diam_of_isOpen`,
  `PaperLib.Complex.artanh_norm_sub_div_diam_le_kobayashiDistOn`,
  `PaperLib.Complex.tendsto_norm_sub_zero_of_tendsto_kobayashiDistOn_zero`:
  strict diameter bound, sharp Harris–KRS lower bound, and norm convergence.
- `PaperLib.Complex.KobayashiDomain.instMetricSpace`,
  `PaperLib.Complex.KobayashiDomain.dist_eq`,
  `PaperLib.Complex.KobayashiDomain.dist_eq_lempertDistOn`,
  `PaperLib.Complex.KobayashiDomain.instCompleteSpace`,
  `PaperLib.Complex.KobayashiDomain.factHomeomorphSubtype`,
  `PaperLib.Complex.KobayashiDomain.exists_isQuasiGeodesic_of_pos`,
  `PaperLib.Complex.KobayashiDomain.exists_holomorphicDisc_isQuasiGeodesic`,
  `PaperLib.Complex.KobayashiDomain.instIsLengthSpace`,
  `PaperLib.Complex.KobayashiDomain.instProperSpace`,
  `PaperLib.Complex.KobayashiDomain.instIsGeodesicSpace`:
  canonical `[Fact]`-based instances and quasi-geodesic structure on `Complex.KobayashiDomain D`.
- `PaperLib.Complex.kobayashiDomainEDist_unitDisc`,
  `PaperLib.Complex.lempertDistOn_unitDisc`,
  `PaperLib.Complex.kobayashiDomainEDist_ball_zero`,
  `PaperLib.Complex.lempertDistOn_ball_zero`,
  `PaperLib.Complex.kobayashiDistOn_ball_zero`,
  `PaperLib.Complex.kobayashiDistOn_euclideanBall_fin_two`,
  `PaperLib.Complex.kobayashiDomainEDist_univ_eq_zero`,
  `PaperLib.Complex.kobayashiDomainEDist_union_disjoint_eq_top`:
  exact ball evaluations and sharpness witnesses for boundedness and convexity.
-/

public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate ENNReal

namespace PaperLib

namespace Complex

open _root_.Complex

/-! ### 1. Extended Single-Disc Lempert Distance and Functoriality -/

section ExtendedLempertDistance

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The extended single-disc Lempert (Kobayashi) distance
$\widetilde{\delta}_D(z, w) \in [0, \infty]$ on a subset $D \subseteq V$ of a complex normed space,
defined as the infimum of `ENNReal.ofReal (TauCeti.hyperbolicDist 0 γ)` over all holomorphic discs
$\varphi : \mathbb{D} \to D$ and points $\gamma \in \mathbb{D}$ satisfying $\varphi(0) = z$ and
$\varphi(\gamma) = w$. When no single holomorphic disc in $D$ joins $z$ to $w$, the infimum
evaluates to `⊤`. -/
noncomputable def kobayashiDomainEDist (D : Set V) (z w : V) : ℝ≥0∞ :=
  ⨅ (φ : ℂ → V) (_ : IsHolomorphicDisc D φ) (γ : ℂ) (_ : γ ∈ Metric.ball (0 : ℂ) 1)
    (_ : φ 0 = z) (_ : φ γ = w), ENNReal.ofReal (TauCeti.hyperbolicDist 0 γ)

/-- Definitional unfolding of `PaperLib.Complex.kobayashiDomainEDist`. -/
theorem kobayashiDomainEDist_def (D : Set V) (z w : V) :
    kobayashiDomainEDist D z w =
      ⨅ (φ : ℂ → V) (_ : IsHolomorphicDisc D φ) (γ : ℂ) (_ : γ ∈ Metric.ball (0 : ℂ) 1)
        (_ : φ 0 = z) (_ : φ γ = w), ENNReal.ofReal (TauCeti.hyperbolicDist 0 γ) := by
  rfl

/-- Upper bound on `PaperLib.Complex.kobayashiDomainEDist` from any admissible holomorphic disc. -/
theorem kobayashiDomainEDist_le_of_isHolomorphicDisc {D : Set V} {z w : V} {φ : ℂ → V}
    (hφ : IsHolomorphicDisc D φ) {γ : ℂ} (hγ : γ ∈ Metric.ball (0 : ℂ) 1)
    (h0 : φ 0 = z) (hγw : φ γ = w) :
    kobayashiDomainEDist D z w ≤ ENNReal.ofReal (TauCeti.hyperbolicDist 0 γ) := by
  rw [kobayashiDomainEDist_def]
  exact iInf_le_of_le φ <| iInf_le_of_le hφ <| iInf_le_of_le γ <|
    iInf_le_of_le hγ <| iInf_le_of_le h0 <| iInf_le _ hγw

/-- Universal lower-bound characterization for `PaperLib.Complex.kobayashiDomainEDist`. -/
theorem le_kobayashiDomainEDist_iff {D : Set V} {z w : V} {c : ℝ≥0∞} :
    c ≤ kobayashiDomainEDist D z w ↔
      ∀ (φ : ℂ → V), IsHolomorphicDisc D φ → ∀ γ ∈ Metric.ball (0 : ℂ) 1,
        φ 0 = z → φ γ = w → c ≤ ENNReal.ofReal (TauCeti.hyperbolicDist 0 γ) := by
  rw [kobayashiDomainEDist_def]
  simp only [le_iInf_iff]

private lemma exists_isHolomorphicDisc_of_kobayashiDomainEDist_lt {D : Set V} {z w : V}
    {c : ℝ≥0∞} (hlt : kobayashiDomainEDist D z w < c) :
    ∃ (φ : ℂ → V) (γ : ℂ), IsHolomorphicDisc D φ ∧ γ ∈ Metric.ball (0 : ℂ) 1 ∧
      φ 0 = z ∧ φ γ = w ∧ ENNReal.ofReal (TauCeti.hyperbolicDist 0 γ) < c := by
  rw [kobayashiDomainEDist_def] at hlt
  simp only [iInf_lt_iff, exists_prop] at hlt
  rcases hlt with ⟨φ, hφ, γ, hγ, h0, hγw, hc⟩
  exact ⟨φ, γ, hφ, hγ, h0, hγw, hc⟩

/-- Reflexivity of `PaperLib.Complex.kobayashiDomainEDist` at points $z \in D$. -/
@[simp]
theorem kobayashiDomainEDist_self {D : Set V} {z : V} (hz : z ∈ D) :
    kobayashiDomainEDist D z z = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  simpa using kobayashiDomainEDist_le_of_isHolomorphicDisc (isHolomorphicDisc_const hz)
    (Metric.mem_ball_self zero_lt_one) rfl rfl

/-- Symmetry of `PaperLib.Complex.kobayashiDomainEDist` via precomposition with the Möbius
involution $\zeta \mapsto -(\zeta - \gamma) / (1 - \overline{\gamma} \zeta)$ exchanging $0$ and
$\gamma$. -/
theorem kobayashiDomainEDist_comm (D : Set V) (z w : V) :
    kobayashiDomainEDist D z w = kobayashiDomainEDist D w z := by
  suffices h : ∀ x y : V, kobayashiDomainEDist D y x ≤ kobayashiDomainEDist D x y from
    le_antisymm (h w z) (h z w)
  intro x y
  refine le_kobayashiDomainEDist_iff.mpr fun φ hφ γ hγ h0 hγy ↦ ?_
  have hγ_norm : ‖γ‖ < 1 := mem_ball_zero_iff.mp hγ
  let m : ℂ → ℂ := fun ζ ↦ -((ζ - γ) / (1 - starRingEnd ℂ γ * ζ))
  have hm_diff : DifferentiableOn ℂ m (Metric.ball (0 : ℂ) 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hγ_norm).neg
  have hm_maps : Set.MapsTo m (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    have hmem := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hγ_norm hζ
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp hmem
  exact kobayashiDomainEDist_le_of_isHolomorphicDisc (hφ.comp_unitDisc hm_diff hm_maps) hγ
    (by simp [m, hγy]) (by simp [m, h0])

/-- Domain monotonicity of `PaperLib.Complex.kobayashiDomainEDist`: enlarging $D_1 \subseteq D_2$
can only decrease the extended single-disc distance. -/
theorem kobayashiDomainEDist_mono {D₁ D₂ : Set V} (hsub : D₁ ⊆ D₂) (z w : V) :
    kobayashiDomainEDist D₂ z w ≤ kobayashiDomainEDist D₁ z w :=
  le_kobayashiDomainEDist_iff.mpr fun _ hφ _ hγ h0 hγw ↦
    kobayashiDomainEDist_le_of_isHolomorphicDisc ⟨hφ.1, hφ.2.mono_right hsub⟩ hγ h0 hγw

/-- Local Euclidean-ball upper bound for `PaperLib.Complex.kobayashiDomainEDist`: if
`Metric.ball z R ⊆ D` ($R > 0$) and $\|w - z\| < R$, then an affine holomorphic disc yields
$\widetilde{\delta}_D(z, w) \le \mathrm{artanh}(\|w - z\| / R) < \infty$. -/
theorem kobayashiDomainEDist_le_of_ball_subset {D : Set V} {z w : V} {R : ℝ} (hR : 0 < R)
    (hball : Metric.ball z R ⊆ D) (hw : ‖w - z‖ < R) :
    kobayashiDomainEDist D z w ≤ ENNReal.ofReal (Real.artanh (‖w - z‖ / R)) := by
  by_cases hzw : w = z
  · subst hzw
    rw [kobayashiDomainEDist_self (hball (Metric.mem_ball_self hR))]
    simp
  · have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    let v : V := (R / ‖w - z‖) • (w - z)
    have hv_norm : ‖v‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hR hpos).le, div_mul_cancel₀ _ hpos.ne']
    let φ : ℂ → V := fun ζ ↦ z + ζ • v
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
      ((differentiable_const z).add (differentiable_id.smul_const v)).differentiableOn
    have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) D := fun ζ hζ ↦ hball <| by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [φ, add_sub_cancel_left, norm_smul, hv_norm]
      nlinarith [mem_ball_zero_iff.mp hζ]
    let γ : ℂ := ((‖w - z‖ / R : ℝ) : ℂ)
    have hγ : γ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hpos.le hR.le)]
      exact (div_lt_one hR).mpr hw
    have hφγ : φ γ = w := by
      simp only [φ, γ, Complex.coe_smul, v, smul_smul]
      rw [show ‖w - z‖ / R * (R / ‖w - z‖) = 1 by field_simp [hR.ne', hpos.ne'], one_smul,
        add_sub_cancel]
    have hhyp : TauCeti.hyperbolicDist 0 γ = Real.artanh (‖w - z‖ / R) := by
      rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]
      simp only [γ, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hpos.le hR.le)]
    exact hhyp ▸ kobayashiDomainEDist_le_of_isHolomorphicDisc ⟨hφ_diff, hφ_maps⟩ hγ
      (by simp [φ]) hφγ

end ExtendedLempertDistance

section HolomorphicContraction

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **Holomorphic contraction** for `PaperLib.Complex.kobayashiDomainEDist`: every holomorphic map
$f : D \to D'$ decreases the extended single-disc Lempert distance. -/
theorem kobayashiDomainEDist_holomorphic_le {D : Set V} {D' : Set W} {f : V → W}
    (hf : DifferentiableOn ℂ f D) (hmaps : Set.MapsTo f D D') (z w : V) :
    kobayashiDomainEDist D' (f z) (f w) ≤ kobayashiDomainEDist D z w :=
  le_kobayashiDomainEDist_iff.mpr fun _ hφ _ hγ h0 hγw ↦
    kobayashiDomainEDist_le_of_isHolomorphicDisc (hφ.comp_map hf hmaps) hγ
      (by simp [h0]) (by simp [hγw])

end HolomorphicContraction

/-! ### 2. Vigué's Two-Disc Glueing Theorem and Equality `kobayashiDistOn = lempertDistOn` -/

section VigueGlueing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- For any compact subset $K_0 \subseteq D$ of an open convex set $D \subseteq V$, the closed
convex hull $\overline{\mathrm{conv}(K_0)}$ remains strictly inside $D$. -/
private lemma closure_convexHull_subset_of_isCompact_of_isOpen {D K₀ : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ D) :
    closure (convexHull ℝ K₀) ⊆ D := by
  obtain ⟨ε, hε_pos, hε⟩ := lebesgue_number_lemma_of_metric hK₀_comp
    (c := fun _ : Unit ↦ D) (fun _ ↦ hD_open) (by rw [Set.iUnion_const]; exact hK₀_sub)
  have hball : ∀ u ∈ K₀, Metric.ball u ε ⊆ D := fun u hu ↦
    let ⟨(), hsub⟩ := hε u hu; hsub
  have hshift : ∀ h : V, ‖h‖ < ε → convexHull ℝ K₀ ⊆ {w : V | w + h ∈ D} := fun h hh ↦ by
    refine convexHull_min (fun u hu ↦ hball u hu ?_) (fun x hx y hy a b ha hb hab ↦ ?_)
    · simpa [Metric.mem_ball, dist_eq_norm] using hh
    · change (a • x + b • y) + h ∈ D
      have heq : (a • x + b • y) + h = a • (x + h) + b • (y + h) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      rw [heq]
      exact hD_conv hx hy ha hb hab
  intro p hp
  obtain ⟨w, hw_conv, hpw⟩ := Metric.mem_closure_iff.mp hp ε hε_pos
  have hnorm : ‖p - w‖ < ε := by simpa [dist_eq_norm] using hpw
  have hmem := hshift (p - w) hnorm hw_conv
  simpa only [Set.mem_ofPred_eq, add_sub_cancel] using hmem

/-- Complexification of a continuous real-linear functional $u \in V^*$ to a continuous
$\mathbb{C}$-linear functional $v \mapsto u(v) - i u(i v)$ with $\mathrm{Re}(\ell(v)) = u(v)$. -/
private noncomputable def complexifyStrongDual (u : StrongDual ℝ V) : StrongDual ℂ V where
  toFun v := (u v : ℂ) - Complex.I * (u (Complex.I • v) : ℂ)
  map_add' x y := by simp only [smul_add, map_add, Complex.ofReal_add]; ring
  map_smul' c v := by
    have hsmul : c • v = c.re • v + c.im • (Complex.I • v) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
    have hIsmul : Complex.I • (c • v) = (-c.im) • v + c.re • (Complex.I • v) := by
      rw [← smul_assoc, smul_eq_mul]
      have hIc : Complex.I * c = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hIc, add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
    have h1 : u (c • v) = c.re * u v + c.im * u (Complex.I • v) := by
      rw [hsmul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h2 : u (Complex.I • (c • v)) = (-c.im) * u v + c.re * u (Complex.I • v) := by
      rw [hIsmul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [RingHom.id_apply, smul_eq_mul, h1, h2]
    apply Complex.ext <;> simp
  cont := (Complex.continuous_ofReal.comp u.continuous).sub
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (u.continuous.comp (continuous_const.smul continuous_id))))

private lemma complexifyStrongDual_re (u : StrongDual ℝ V) (v : V) :
    (complexifyStrongDual u v).re = u v := by
  simp [complexifyStrongDual]

/-- Boundary polynomial identity on the unit circle $|\zeta| = 1$:
$(\zeta - r_2)(1 - r_2 \zeta) = |\zeta - r_2|^2 \zeta$ for all $r_2 \in \mathbb{R}$. -/
private lemma vigue_boundary_factor_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) (r₂ : ℝ) :
    (ζ - (r₂ : ℂ)) * (1 - (r₂ : ℂ) * ζ) = ((‖ζ - (r₂ : ℂ)‖ ^ 2 : ℝ) : ℂ) * ζ := by
  have hconj_ζ : ζ * starRingEnd ℂ ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, Complex.ofReal_one]
  have h1 : 1 - (r₂ : ℂ) * ζ = ζ * starRingEnd ℂ (ζ - (r₂ : ℂ)) := by
    rw [map_sub, Complex.conj_ofReal, mul_sub, hconj_ζ, mul_comm ζ (r₂ : ℂ)]
  have hnorm_sq : (ζ - (r₂ : ℂ)) * starRingEnd ℂ (ζ - (r₂ : ℂ)) =
      ((‖ζ - (r₂ : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc (ζ - (r₂ : ℂ)) * (1 - (r₂ : ℂ) * ζ)
      = ((ζ - (r₂ : ℂ)) * starRingEnd ℂ (ζ - (r₂ : ℂ))) * ζ := by rw [h1]; ring
    _ = ((‖ζ - (r₂ : ℂ)‖ ^ 2 : ℝ) : ℂ) * ζ := by rw [hnorm_sq]

/-- Weight bound on the unit circle $|\zeta| = 1$: for $r_1, r_2 \in (0, 1)$,
$\lambda |\zeta - r_2|^2 \in [0, 1]$ where
$\lambda = r_1 / ((r_1 + r_2)(1 + r_1 r_2))$. -/
private lemma vigue_boundary_weight_mem_Icc {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 < r₂) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    let lam : ℝ := r₁ / ((r₁ + r₂) * (1 + r₁ * r₂))
    lam * ‖ζ - (r₂ : ℂ)‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  intro lam
  have hden_pos : 0 < (r₁ + r₂) * (1 + r₁ * r₂) := by positivity
  have hlam_pos : 0 < lam := div_pos hr₁0 hden_pos
  refine ⟨by positivity, ?_⟩
  have hnorm_le : ‖ζ - (r₂ : ℂ)‖ ≤ 1 + r₂ := by
    calc ‖ζ - (r₂ : ℂ)‖ ≤ ‖ζ‖ + ‖(r₂ : ℂ)‖ := norm_sub_le _ _
      _ = 1 + r₂ := by rw [hζ, Complex.norm_real, Real.norm_of_nonneg hr₂0.le]
  have hsq_le : ‖ζ - (r₂ : ℂ)‖ ^ 2 ≤ (1 + r₂) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hnum_lt : r₁ * (1 + r₂) ^ 2 ≤ (r₁ + r₂) * (1 + r₁ * r₂) := by
    have hdiff : (r₁ + r₂) * (1 + r₁ * r₂) - r₁ * (1 + r₂) ^ 2 = r₂ * (1 - r₁) ^ 2 := by ring
    have hpos : 0 ≤ r₂ * (1 - r₁) ^ 2 := by
      have : 0 < 1 - r₁ := sub_pos.mpr hr₁1
      positivity
    linarith
  calc lam * ‖ζ - (r₂ : ℂ)‖ ^ 2
      ≤ lam * (1 + r₂) ^ 2 := mul_le_mul_of_nonneg_left hsq_le hlam_pos.le
    _ = (r₁ * (1 + r₂) ^ 2) / ((r₁ + r₂) * (1 + r₁ * r₂)) := div_mul_eq_mul_div _ _ _
    _ ≤ 1 := (div_le_one hden_pos).mpr hnum_lt

/-- Core analytic step of Vigué's glueing construction: given $\varphi_1, \varphi_2$ holomorphic on
$B(0, R)$ ($R > 1$) mapping $\overline{\mathbb{D}}$ into an open convex subset $D$ of a complex
Banach space $V$ with $\varphi_1(0) = \varphi_2(0) = y$, $\varphi_1(-r_1) = x$, and
$\varphi_2(r_2) = z$, the interpolated disc
$\psi(\zeta) = \varphi_2(\zeta) + \lambda(\zeta - r_2)(1 - r_2 \zeta)\,
\mathrm{dslope}(\varphi_1 - \varphi_2, 0)(\zeta)$
is holomorphic on $B(0, R)$, maps $\overline{\mathbb{D}}$ into $D$, and satisfies
$\psi(-r_1) = x$ and $\psi(r_2) = z$. -/
private lemma vigue_interpolated_disc [CompleteSpace V] {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {R r₁ r₂ : ℝ} (hR : 1 < R)
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂)
    {x y z : V} {φ₁ φ₂ : ℂ → V}
    (hφ₁_diff : DifferentiableOn ℂ φ₁ (Metric.ball (0 : ℂ) R))
    (hφ₂_diff : DifferentiableOn ℂ φ₂ (Metric.ball (0 : ℂ) R))
    (hφ₁_maps : Set.MapsTo φ₁ (Metric.closedBall (0 : ℂ) 1) D)
    (hφ₂_maps : Set.MapsTo φ₂ (Metric.closedBall (0 : ℂ) 1) D)
    (hφ₁0 : φ₁ 0 = y) (hφ₁x : φ₁ (-(r₁ : ℂ)) = x)
    (hφ₂0 : φ₂ 0 = y) (hφ₂z : φ₂ (r₂ : ℂ) = z) :
    ∃ ψ : ℂ → V, DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) R) ∧
      Set.MapsTo ψ (Metric.closedBall (0 : ℂ) 1) D ∧
      ψ (-(r₁ : ℂ)) = x ∧ ψ (r₂ : ℂ) = z := by
  let lam : ℝ := r₁ / ((r₁ + r₂) * (1 + r₁ * r₂))
  have hden_pos : 0 < (r₁ + r₂) * (1 + r₁ * r₂) := by positivity
  let Δφ : ℂ → V := fun ζ ↦ φ₁ ζ - φ₂ ζ
  have hΔ0 : Δφ 0 = 0 := by simp [Δφ, hφ₁0, hφ₂0]
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hΔ_diff : DifferentiableOn ℂ Δφ (Metric.ball (0 : ℂ) R) := hφ₁_diff.sub hφ₂_diff
  have hdslope_diff : DifferentiableOn ℂ (dslope Δφ 0) (Metric.ball (0 : ℂ) R) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0 : ℂ) hR_pos)).mpr hΔ_diff
  let p : ℂ → ℂ := fun ζ ↦ (lam : ℂ) * (ζ - (r₂ : ℂ)) * (1 - (r₂ : ℂ) * ζ)
  have hp_diff : Differentiable ℂ p := by fun_prop
  let ψ : ℂ → V := fun ζ ↦ φ₂ ζ + p ζ • dslope Δφ 0 ζ
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) R) :=
    hφ₂_diff.add (hp_diff.differentiableOn.smul hdslope_diff)
  have hψ_r₂ : ψ (r₂ : ℂ) = z := by simp [ψ, p, hφ₂z]
  have hψ_negr₁ : ψ (-(r₁ : ℂ)) = x := by
    have hp_val : p (-(r₁ : ℂ)) = -(r₁ : ℂ) := by
      simp only [p, lam]
      have hreal : r₁ / ((r₁ + r₂) * (1 + r₁ * r₂)) * (-r₁ - r₂) * (1 - r₂ * -r₁) = -r₁ := by
        field_simp [hden_pos.ne']
        ring
      exact_mod_cast hreal
    have hsmul := sub_smul_dslope_of_zero hΔ0 (-(r₁ : ℂ))
    rw [sub_zero] at hsmul
    simp only [ψ, hp_val, hsmul, Δφ, add_sub_cancel, hφ₁x]
  let S₁ := Metric.sphere (0 : ℂ) 1
  let K₀ : Set V := φ₁ '' S₁ ∪ φ₂ '' S₁
  have hS₁_sub_cb : S₁ ⊆ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall
  have hcb_sub_R : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hR
  have hK₀_comp : IsCompact K₀ :=
    ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      (hφ₁_diff.continuousOn.mono (hS₁_sub_cb.trans hcb_sub_R))).union
      ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
        (hφ₂_diff.continuousOn.mono (hS₁_sub_cb.trans hcb_sub_R)))
  have hK₀_sub : K₀ ⊆ D := by
    rintro _ (⟨ζ, hζ, rfl⟩ | ⟨ζ, hζ, rfl⟩)
    · exact hφ₁_maps (hS₁_sub_cb hζ)
    · exact hφ₂_maps (hS₁_sub_cb hζ)
  let C : Set V := closure (convexHull ℝ K₀)
  have hC_sub_D : C ⊆ D :=
    closure_convexHull_subset_of_isCompact_of_isOpen hD_open hD_conv hK₀_comp hK₀_sub
  have hψ_sphere : ∀ ζ ∈ S₁, ψ ζ ∈ C := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ = 1 := by simpa [S₁, mem_sphere_zero_iff_norm] using hζ
    have hpfac : p ζ = ((lam * ‖ζ - (r₂ : ℂ)‖ ^ 2 : ℝ) : ℂ) * ζ := by
      calc p ζ = (lam : ℂ) * ((ζ - (r₂ : ℂ)) * (1 - (r₂ : ℂ) * ζ)) := by simp [p, mul_assoc]
        _ = (lam : ℂ) * (((‖ζ - (r₂ : ℂ)‖ ^ 2 : ℝ) : ℂ) * ζ) := by
          rw [vigue_boundary_factor_eq hζ_norm r₂]
        _ = ((lam * ‖ζ - (r₂ : ℂ)‖ ^ 2 : ℝ) : ℂ) * ζ := by push_cast; ring
    have hsmul := sub_smul_dslope_of_zero hΔ0 ζ
    rw [sub_zero] at hsmul
    set t : ℝ := lam * ‖ζ - (r₂ : ℂ)‖ ^ 2
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := vigue_boundary_weight_mem_Icc hr₁0 hr₁1 hr₂0 hζ_norm
    have hψ_combo : ψ ζ = (1 - t) • φ₂ ζ + t • φ₁ ζ := by
      calc ψ ζ = φ₂ ζ + ((t : ℂ) * ζ) • dslope Δφ 0 ζ := by simp [ψ, hpfac, t]
        _ = φ₂ ζ + (t : ℂ) • (ζ • dslope Δφ 0 ζ) := by rw [mul_smul]
        _ = φ₂ ζ + t • (φ₁ ζ - φ₂ ζ) := by rw [hsmul, Complex.coe_smul]
        _ = (1 - t) • φ₂ ζ + t • φ₁ ζ := by rw [sub_smul, one_smul, smul_sub]; abel
    rw [hψ_combo]
    exact subset_closure ((convex_convexHull ℝ K₀)
      (subset_convexHull ℝ K₀ (Or.inr ⟨ζ, hζ, rfl⟩))
      (subset_convexHull ℝ K₀ (Or.inl ⟨ζ, hζ, rfl⟩))
      (sub_nonneg.mpr ht_Icc.2) ht_Icc.1 (by ring))
  have hψ_cb : Set.MapsTo ψ (Metric.closedBall (0 : ℂ) 1) D := fun ζ₀ hζ₀ ↦ by
    apply hC_sub_D
    by_contra hnotC
    obtain ⟨u, M, hu_C, hM_lt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ K₀).closure isClosed_closure hnotC
    let L := complexifyStrongDual u
    let g : ℂ → ℂ := fun ζ ↦ Complex.exp (L (ψ ζ))
    have hg_diff_R : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) :=
      Complex.differentiable_exp.comp_differentiableOn
        (L.differentiable.comp_differentiableOn hψ_diff)
    have hg_dc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) :=
      ⟨hg_diff_R.mono (Metric.ball_subset_ball hR.le),
        hg_diff_R.continuousOn.mono
          ((closure_ball (0 : ℂ) one_ne_zero).trans_subset hcb_sub_R)⟩
    have hg_norm : ∀ ζ : ℂ, ‖g ζ‖ = Real.exp (u (ψ ζ)) := fun ζ ↦ by
      simp [g, Complex.norm_exp, L, complexifyStrongDual_re]
    have hg_front : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g ζ‖ ≤ Real.exp M := fun ζ hζ ↦ by
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
      rw [hg_norm]
      exact Real.exp_le_exp.mpr (hu_C (ψ ζ) (hψ_sphere ζ hζ)).le
    have hζ₀_cl : ζ₀ ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg_dc
      hg_front hζ₀_cl
    rw [hg_norm] at hmax
    exact not_le_of_gt hM_lt (Real.exp_le_exp.mp hmax)
  exact ⟨ψ, hψ_diff, hψ_cb, hψ_negr₁, hψ_r₂⟩

/-- **Vigué's two-disc glueing theorem**: in any open convex domain $D$ of a complex Banach space
$V$, if $\widetilde{\delta}_D(x, y) < d_1$ and $\widetilde{\delta}_D(y, z) < d_2$ ($d_1, d_2 > 0$),
then there exists a single holomorphic disc $\varphi : \mathbb{D} \to D$ with $\varphi(0) = x$,
$\varphi(\gamma) = z$, and $d_{\mathrm{hyp}}(0, \gamma) = d_1 + d_2$. -/
theorem exists_isHolomorphicDisc_vigue_glue [CompleteSpace V] {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {x y z : V}
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hxy : kobayashiDomainEDist D x y < ENNReal.ofReal d₁)
    (hyz : kobayashiDomainEDist D y z < ENNReal.ofReal d₂) :
    ∃ (φ : ℂ → V) (γ : ℝ), IsHolomorphicDisc D φ ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      φ 0 = x ∧ φ (γ : ℂ) = z ∧ TauCeti.hyperbolicDist 0 (γ : ℂ) = d₁ + d₂ := by
  rw [kobayashiDomainEDist_comm D x y] at hxy
  obtain ⟨φ₀, γ₁, hφ₀, hγ₁_ball, hφ₀0, hφ₀x, hlt₁⟩ :=
    exists_isHolomorphicDisc_of_kobayashiDomainEDist_lt hxy
  obtain ⟨θ₀, γ₂, hθ₀, hγ₂_ball, hθ₀0, hθ₀z, hlt₂⟩ :=
    exists_isHolomorphicDisc_of_kobayashiDomainEDist_lt hyz
  let r₁ : ℝ := Real.tanh d₁
  let r₂ : ℝ := Real.tanh d₂
  have hr₁0 : 0 < r₁ := by dsimp [r₁]; rw [← Real.tanh_zero]; exact Real.tanh_strictMono hd₁
  have hr₁1 : r₁ < 1 := Real.tanh_lt_one d₁
  have hr₂0 : 0 < r₂ := by dsimp [r₂]; rw [← Real.tanh_zero]; exact Real.tanh_strictMono hd₂
  have hr₂1 : r₂ < 1 := Real.tanh_lt_one d₂
  have hγ₁_lt : ‖γ₁‖ < r₁ := by
    have hart : Real.artanh ‖γ₁‖ < d₁ := by
      have h := (ENNReal.ofReal_lt_ofReal_iff hd₁).mp hlt₁
      rwa [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right] at h
    have hmem : ‖γ₁‖ ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [norm_nonneg γ₁], mem_ball_zero_iff.mp hγ₁_ball⟩
    simpa [r₁, Real.tanh_artanh hmem] using Real.tanh_strictMono hart
  have hγ₂_lt : ‖γ₂‖ < r₂ := by
    have hart : Real.artanh ‖γ₂‖ < d₂ := by
      have h := (ENNReal.ofReal_lt_ofReal_iff hd₂).mp hlt₂
      rwa [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right] at h
    have hmem : ‖γ₂‖ ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [norm_nonneg γ₂], mem_ball_zero_iff.mp hγ₂_ball⟩
    simpa [r₂, Real.tanh_artanh hmem] using Real.tanh_strictMono hart
  let c₁ : ℂ := -γ₁ / (r₁ : ℂ)
  let c₂ : ℂ := γ₂ / (r₂ : ℂ)
  have hc₁_lt : ‖c₁‖ < 1 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr₁0.le]
    exact (div_lt_one hr₁0).mpr hγ₁_lt
  have hc₂_lt : ‖c₂‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₂0.le]
    exact (div_lt_one hr₂0).mpr hγ₂_lt
  let s : ℝ := (max ‖c₁‖ ‖c₂‖ + 1) / 2
  have hs_pos : 0 < s := by
    have : 0 ≤ max ‖c₁‖ ‖c₂‖ := le_trans (norm_nonneg c₁) (le_max_left _ _)
    positivity
  have hs_lt : s < 1 := by
    have hmax : max ‖c₁‖ ‖c₂‖ < 1 := max_lt hc₁_lt hc₂_lt
    dsimp [s]; linarith
  let R : ℝ := s⁻¹
  have hR : 1 < R := one_lt_inv₀ hs_pos |>.mpr hs_lt
  have hc₁_le_s : ‖c₁‖ ≤ s := by
    have : ‖c₁‖ ≤ max ‖c₁‖ ‖c₂‖ := le_max_left _ _
    dsimp [s]; linarith [max_lt hc₁_lt hc₂_lt]
  have hc₂_le_s : ‖c₂‖ ≤ s := by
    have : ‖c₂‖ ≤ max ‖c₁‖ ‖c₂‖ := le_max_right _ _
    dsimp [s]; linarith [max_lt hc₁_lt hc₂_lt]
  have hscale₁ : Set.MapsTo (fun ζ : ℂ ↦ c₁ * ζ) (Metric.ball (0 : ℂ) R)
      (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul]
    calc ‖c₁‖ * ‖ζ‖ ≤ s * ‖ζ‖ := mul_le_mul_of_nonneg_right hc₁_le_s (norm_nonneg ζ)
      _ < s * R := mul_lt_mul_of_pos_left hζ hs_pos
      _ = 1 := mul_inv_cancel₀ hs_pos.ne'
  have hscale₂ : Set.MapsTo (fun ζ : ℂ ↦ c₂ * ζ) (Metric.ball (0 : ℂ) R)
      (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul]
    calc ‖c₂‖ * ‖ζ‖ ≤ s * ‖ζ‖ := mul_le_mul_of_nonneg_right hc₂_le_s (norm_nonneg ζ)
      _ < s * R := mul_lt_mul_of_pos_left hζ hs_pos
      _ = 1 := mul_inv_cancel₀ hs_pos.ne'
  let φ₁ : ℂ → V := fun ζ ↦ φ₀ (c₁ * ζ)
  let φ₂ : ℂ → V := fun ζ ↦ θ₀ (c₂ * ζ)
  have hcb_sub_R : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hR
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁0.ne'
  have hr₂_ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂0.ne'
  have hc₁_mul : c₁ * -(r₁ : ℂ) = γ₁ := by
    dsimp [c₁]; field_simp [hr₁_ne]
  have hc₂_mul : c₂ * (r₂ : ℂ) = γ₂ := by
    dsimp [c₂]; exact div_mul_cancel₀ γ₂ hr₂_ne
  obtain ⟨ψ, hψ_diff, hψ_cb, hψ_x, hψ_z⟩ :=
    vigue_interpolated_disc hD_open hD_conv hR hr₁0 hr₁1 hr₂0
      (x := x) (y := y) (z := z) (φ₁ := φ₁) (φ₂ := φ₂)
      (hφ₀.1.comp (differentiable_id.const_mul c₁).differentiableOn hscale₁)
      (hθ₀.1.comp (differentiable_id.const_mul c₂).differentiableOn hscale₂)
      (fun ζ hζ ↦ hφ₀.2 (hscale₁ (hcb_sub_R hζ)))
      (fun ζ hζ ↦ hθ₀.2 (hscale₂ (hcb_sub_R hζ)))
      (by dsimp [φ₁]; rw [mul_zero, hφ₀0])
      (by dsimp [φ₁]; rw [hc₁_mul, hφ₀x])
      (by dsimp [φ₂]; rw [mul_zero, hθ₀0])
      (by dsimp [φ₂]; rw [hc₂_mul, hθ₀z])
  let m : ℂ → ℂ := fun ζ ↦ (ζ - (r₁ : ℂ)) / (1 - starRingEnd ℂ (r₁ : ℂ) * ζ)
  have hr₁c_norm : ‖(r₁ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₁0.le]; exact hr₁1
  have hm_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hr₁c_norm
  have hm_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hr₁c_norm
  have hψ_disc : IsHolomorphicDisc D ψ :=
    ⟨hψ_diff.mono (Metric.ball_subset_ball hR.le),
      fun ζ hζ ↦ hψ_cb (Metric.ball_subset_closedBall hζ)⟩
  let γ : ℝ := (r₁ + r₂) / (1 + r₁ * r₂)
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < 1 :=
    (Real.add_div_one_add_mul_mem_Ioo ⟨by linarith, hr₁1⟩ ⟨by linarith, hr₂1⟩).2
  have hmγ : m (γ : ℂ) = (r₂ : ℂ) := by
    have h1r : (1 : ℝ) + r₁ * r₂ ≠ 0 := by positivity
    have hden : (1 : ℝ) - r₁ * γ ≠ 0 := by
      have heq : 1 - r₁ * γ = (1 - r₁ ^ 2) / (1 + r₁ * r₂) := by
        dsimp [γ]; field_simp [h1r]; ring
      rw [heq]
      exact div_ne_zero (by nlinarith) h1r
    have hreal : (γ - r₁) / (1 - r₁ * γ) = r₂ := by
      rw [div_eq_iff hden]
      dsimp [γ]
      field_simp [h1r]
      ring
    simp only [m, Complex.conj_ofReal]
    exact_mod_cast hreal
  have hhyp : TauCeti.hyperbolicDist 0 (γ : ℂ) = d₁ + d₂ := by
    rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hγ_pos.le]
    dsimp [γ]
    rw [← Real.artanh_add ⟨by linarith, hr₁1⟩ ⟨by linarith, hr₂1⟩]
    simp [r₁, r₂, Real.artanh_tanh]
  exact ⟨ψ ∘ m, γ, hψ_disc.comp_unitDisc hm_diff hm_maps, ⟨hγ_pos, hγ_lt⟩,
    by simp [m, hψ_x], by simp [hmγ, hψ_z], hhyp⟩

/-- **Triangle inequality for `PaperLib.Complex.kobayashiDomainEDist`** on open convex domains in
complex Banach spaces, proved via Vigué's two-disc glueing theorem. -/
theorem kobayashiDomainEDist_triangle [CompleteSpace V] {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (x y z : V) :
    kobayashiDomainEDist D x z ≤ kobayashiDomainEDist D x y + kobayashiDomainEDist D y z := by
  by_cases hxy_top : kobayashiDomainEDist D x y = ⊤
  · simp [hxy_top]
  by_cases hyz_top : kobayashiDomainEDist D y z = ⊤
  · simp [hyz_top]
  set a : ℝ := (kobayashiDomainEDist D x y).toReal
  set b : ℝ := (kobayashiDomainEDist D y z).toReal
  have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
  have hb_nn : 0 ≤ b := ENNReal.toReal_nonneg
  have hxy_eq : kobayashiDomainEDist D x y = ENNReal.ofReal a :=
    (ENNReal.ofReal_toReal hxy_top).symm
  have hyz_eq : kobayashiDomainEDist D y z = ENNReal.ofReal b :=
    (ENNReal.ofReal_toReal hyz_top).symm
  rw [hxy_eq, hyz_eq, ← ENNReal.ofReal_add ha_nn hb_nn]
  have hfor_eps : ∀ ε : ℝ, 0 < ε →
      kobayashiDomainEDist D x z ≤ ENNReal.ofReal (a + b + 2 * ε) := fun ε hε ↦ by
    have hd₁ : 0 < a + ε := by linarith
    have hd₂ : 0 < b + ε := by linarith
    have hlt₁ : kobayashiDomainEDist D x y < ENNReal.ofReal (a + ε) := by
      rw [hxy_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hd₁).mpr (by linarith)
    have hlt₂ : kobayashiDomainEDist D y z < ENNReal.ofReal (b + ε) := by
      rw [hyz_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hd₂).mpr (by linarith)
    obtain ⟨φ, γ, hφ, hγ, h0, hγz, hhyp⟩ :=
      exists_isHolomorphicDisc_vigue_glue hD_open hD_conv hd₁ hd₂ hlt₁ hlt₂
    have hγ_ball : (γ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hγ.1.le]; exact hγ.2
    have hle := kobayashiDomainEDist_le_of_isHolomorphicDisc hφ hγ_ball h0 hγz
    rwa [hhyp, show a + ε + (b + ε) = a + b + 2 * ε by ring] at hle
  have hxz_ne_top : kobayashiDomainEDist D x z ≠ ⊤ :=
    ((hfor_eps 1 one_pos).trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hxz_ne_top]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  have hle := hfor_eps (δ / 2) (half_pos hδ)
  rw [show a + b + 2 * (δ / 2) = a + b + δ by ring] at hle
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hle)

private lemma kobayashiDomainEDist_le_chainList_sum [CompleteSpace V] {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) :
    ∀ {l : List (KobayashiStep D)} {x y : V},
      x ∈ D → y ∈ D → IsKobayashiChainList l x y →
        kobayashiDomainEDist D x y ≤ ENNReal.ofReal (l.map KobayashiStep.length).sum
  | [], x, _, hx, _, h => by
    subst h
    simp [kobayashiDomainEDist_self hx]
  | s :: l, x, y, hx, hy, ⟨hs, hl⟩ => by
    have hstep : kobayashiDomainEDist D x s.stop ≤ ENNReal.ofReal s.length := by
      have hhyp : TauCeti.hyperbolicDist 0 (s.r : ℂ) = s.length := by
        rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg s.hr0, KobayashiStep.length_def]
      exact hhyp ▸ kobayashiDomainEDist_le_of_isHolomorphicDisc s.hφ s.r_mem_ball hs rfl
    have hrest := kobayashiDomainEDist_le_chainList_sum hD_open hD_conv s.stop_mem hy hl
    have hsum_nn : 0 ≤ (l.map KobayashiStep.length).sum :=
      List.sum_nonneg fun _ hm ↦ by
        rcases List.mem_map.mp hm with ⟨u, -, rfl⟩
        exact u.length_nonneg
    calc kobayashiDomainEDist D x y
        ≤ kobayashiDomainEDist D x s.stop + kobayashiDomainEDist D s.stop y :=
          kobayashiDomainEDist_triangle hD_open hD_conv x s.stop y
      _ ≤ ENNReal.ofReal s.length + ENNReal.ofReal (l.map KobayashiStep.length).sum :=
          add_le_add hstep hrest
      _ = ENNReal.ofReal ((s :: l).map KobayashiStep.length).sum := by
          simp only [List.map_cons, List.sum_cons, ENNReal.ofReal_add s.length_nonneg hsum_nn]

/-- **Finiteness of `PaperLib.Complex.kobayashiDomainEDist`** on open convex domains in complex
Banach spaces: every pair of points $x, y \in D$ can be joined by a single holomorphic disc in $D$.
-/
theorem kobayashiDomainEDist_lt_top [CompleteSpace V] {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    kobayashiDomainEDist D x y < ⊤ := by
  obtain ⟨c⟩ := nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv hx hy
  exact (kobayashiDomainEDist_le_chainList_sum hD_open hD_conv hx hy c.valid).trans_lt
    ENNReal.ofReal_lt_top

/-- On any open convex subset $D$ of a complex Banach space $V$, the finite real projection of
`PaperLib.Complex.kobayashiDomainEDist` equals `Complex.lempertDistOn`. -/
theorem toReal_kobayashiDomainEDist_eq_lempertDistOn [CompleteSpace V] {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {z w : V} (hz : z ∈ D) (hw : w ∈ D) :
    (kobayashiDomainEDist D z w).toReal = lempertDistOn D z w := by
  have hlt_top := kobayashiDomainEDist_lt_top hD_open hD_conv hz hw
  obtain ⟨φ₀, γ₀, hφ₀, hγ₀, h0₀, hγw₀, _⟩ :=
    exists_isHolomorphicDisc_of_kobayashiDomainEDist_lt hlt_top
  let S : Set ℝ := {d : ℝ | ∃ (φ : ℂ → V) (ζ : ℂ), IsHolomorphicDisc D φ ∧
    ζ ∈ Metric.ball (0 : ℂ) 1 ∧ φ 0 = z ∧ φ ζ = w ∧ d = TauCeti.hyperbolicDist 0 ζ}
  have hS_ne : S.Nonempty := ⟨TauCeti.hyperbolicDist 0 γ₀, φ₀, γ₀, hφ₀, hγ₀, h0₀, hγw₀, rfl⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨_, _, -, -, -, -, rfl⟩; exact TauCeti.hyperbolicDist_nonneg _ _⟩
  rw [lempertDistOn_eq_sInf_hyperbolicDist]
  change (kobayashiDomainEDist D z w).toReal = sInf S
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨φ, ζ, hφ, hζ, h0, hζw, rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal (TauCeti.hyperbolicDist_nonneg 0 ζ)
      (kobayashiDomainEDist_le_of_isHolomorphicDisc hφ hζ h0 hζw)
  · have hnn : 0 ≤ sInf S := by
      refine Real.sInf_nonneg ?_
      rintro _ ⟨_, _, _, _, _, _, rfl⟩
      exact TauCeti.hyperbolicDist_nonneg _ _
    have hle_edist : ENNReal.ofReal (sInf S) ≤ kobayashiDomainEDist D z w :=
      le_kobayashiDomainEDist_iff.mpr fun φ hφ γ hγ h0 hγw ↦
        ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨φ, γ, hφ, hγ, h0, hγw, rfl⟩)
    calc sInf S = (ENNReal.ofReal (sInf S)).toReal := (ENNReal.toReal_ofReal hnn).symm
      _ ≤ (kobayashiDomainEDist D z w).toReal := ENNReal.toReal_mono hlt_top.ne hle_edist

/-- **Triangle inequality for `Complex.lempertDistOn`** on open convex domains in complex Banach
spaces. -/
theorem lempertDistOn_triangle [CompleteSpace V] {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {x y z : V}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
    lempertDistOn D x z ≤ lempertDistOn D x y + lempertDistOn D y z := by
  rw [← toReal_kobayashiDomainEDist_eq_lempertDistOn hD_open hD_conv hx hz,
    ← toReal_kobayashiDomainEDist_eq_lempertDistOn hD_open hD_conv hx hy,
    ← toReal_kobayashiDomainEDist_eq_lempertDistOn hD_open hD_conv hy hz,
    ← ENNReal.toReal_add (kobayashiDomainEDist_lt_top hD_open hD_conv hx hy).ne
      (kobayashiDomainEDist_lt_top hD_open hD_conv hy hz).ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨(kobayashiDomainEDist_lt_top hD_open hD_conv hx hy).ne,
      (kobayashiDomainEDist_lt_top hD_open hD_conv hy hz).ne⟩)
    (kobayashiDomainEDist_triangle hD_open hD_conv x y z)

/-- **Vigué's theorem ($k_D = \delta_D$)** on open convex domains in complex Banach spaces: the
analytic-chain Kobayashi pseudodistance coincides with the single-disc Lempert function. -/
theorem kobayashiDistOn_eq_lempertDistOn [CompleteSpace V] {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {z w : V} (hz : z ∈ D) (hw : w ∈ D) :
    kobayashiDistOn D z w = lempertDistOn D z w := by
  have hlt_top := kobayashiDomainEDist_lt_top hD_open hD_conv hz hw
  obtain ⟨φ₀, γ₀, hφ₀, hγ₀, h0₀, hγw₀, _⟩ :=
    exists_isHolomorphicDisc_of_kobayashiDomainEDist_lt hlt_top
  refine le_antisymm ?_ ?_
  · refine kobayashiDistOn_le_lempertDistOn ?_
    by_cases hγ0 : γ₀ = 0
    · subst hγ0
      exact ⟨φ₀, 0, hφ₀, ⟨le_rfl, zero_lt_one⟩, h0₀, by simpa using hγw₀⟩
    · have hpos : 0 < ‖γ₀‖ := norm_pos_iff.mpr hγ0
      have hne : (‖γ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      let u : ℂ := γ₀ / (‖γ₀‖ : ℂ)
      have hu : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
      have hrot_diff : DifferentiableOn ℂ (fun ξ : ℂ ↦ u * ξ) (Metric.ball (0 : ℂ) 1) :=
        (differentiable_id.const_mul u).differentiableOn
      have hrot_maps : Set.MapsTo (fun ξ : ℂ ↦ u * ξ) (Metric.ball (0 : ℂ) 1)
          (Metric.ball (0 : ℂ) 1) := fun ξ hξ ↦ by
        rw [mem_ball_zero_iff] at hξ ⊢; rwa [norm_mul, hu, one_mul]
      refine ⟨φ₀ ∘ (fun ξ : ℂ ↦ u * ξ), ‖γ₀‖, hφ₀.comp_unitDisc hrot_diff hrot_maps,
        ⟨norm_nonneg γ₀, mem_ball_zero_iff.mp hγ₀⟩, by simp [h0₀], ?_⟩
      simp only [Function.comp_apply, u, div_mul_cancel₀ _ hne, hγw₀]
  · rw [← toReal_kobayashiDomainEDist_eq_lempertDistOn hD_open hD_conv hz hw]
    refine le_kobayashiDistOn (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv hz hw)
      fun c ↦ ?_
    exact ENNReal.toReal_le_of_le_ofReal c.totalLength_nonneg
      (kobayashiDomainEDist_le_chainList_sum hD_open hD_conv hz hw c.valid)

/-- **Single-disc infimum formula for the Kobayashi distance** on an open convex domain $D$ in a
complex Banach space $V$:
\[
  k_D(z, w) = \inf \{d_{\mathrm{hyp}}(0, \gamma) \mid
    \exists \varphi \in \mathrm{Hol}(\mathbb{D}, D),\;
    \gamma \in \mathbb{D},\; \varphi(0) = z,\; \varphi(\gamma) = w\}.
\] -/
theorem kobayashiDistOn_eq_sInf_hyperbolicDist [CompleteSpace V] {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {z w : V} (hz : z ∈ D) (hw : w ∈ D) :
    kobayashiDistOn D z w =
      sInf {d : ℝ | ∃ (φ : ℂ → V) (γ : ℂ),
        DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
        Set.MapsTo φ (Metric.ball (0 : ℂ) 1) D ∧
        γ ∈ Metric.ball (0 : ℂ) 1 ∧ φ 0 = z ∧ φ γ = w ∧
        d = TauCeti.hyperbolicDist 0 γ} := by
  rw [kobayashiDistOn_eq_lempertDistOn hD_open hD_conv hz hw, lempertDistOn_eq_sInf_hyperbolicDist]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, isHolomorphicDisc_iff]
  tauto

end VigueGlueing

/-! ### 3. Sharp Harris–KRS Diameter Lower Bound and Norm-Convergence Axiom -/

section DiameterLowerBound

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- On any bounded open subset $D$ of a nontrivial complex normed space $V$, the Euclidean diameter
is strictly positive and strictly exceeds $\|x - y\|$ for every pair $x, y \in D$. -/
theorem norm_sub_lt_diam_of_isOpen [Nontrivial V] {D : Set V}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    0 < Metric.diam D ∧ ‖x - y‖ < Metric.diam D := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD_open y hy
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : V := x + (ε / (2 * ‖v‖) : ℝ) • v
    have hu_norm : ‖u - x‖ = ε / 2 := by
      simp only [u, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_pos hε (mul_pos two_pos hv_pos)).le]
      field_simp [hv_pos.ne']
    have hu_mem : u ∈ D := hball (by rw [Metric.mem_ball, dist_eq_norm, hu_norm]; linarith)
    have hdiam : ε / 2 ≤ Metric.diam D := by
      have := Metric.dist_le_diam_of_mem hD_bdd hu_mem hx
      rwa [dist_eq_norm, hu_norm] at this
    exact ⟨by linarith, by rw [sub_self, norm_zero]; linarith⟩
  · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    let c : ℝ := ε / (2 * ‖y - x‖)
    have hc_pos : 0 < c := div_pos hε (mul_pos two_pos hpos)
    let u : V := y + c • (y - x)
    have hu_y : ‖u - y‖ = ε / 2 := by
      simp only [u, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc_pos.le, c]
      field_simp [hpos.ne']
    have hu_mem : u ∈ D := hball (by rw [Metric.mem_ball, dist_eq_norm, hu_y]; linarith)
    have hu_x : ‖u - x‖ = ‖x - y‖ + ε / 2 := by
      have heq : u - x = (1 + c) • (y - x) := by
        dsimp [u]; rw [add_smul, one_smul]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        norm_sub_rev x y]
      have hc_mul : c * ‖y - x‖ = ε / 2 := by dsimp [c]; field_simp [hpos.ne']
      rw [hc_mul]
    have hle_diam : ‖u - x‖ ≤ Metric.diam D := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hD_bdd hu_mem hx
    have hlt_diam : ‖x - y‖ < Metric.diam D := by linarith
    exact ⟨lt_of_le_of_lt (norm_nonneg _) hlt_diam, hlt_diam⟩

/-- **Sharp Harris–KRS diameter lower bound**: for any bounded open convex domain $D$ in a complex
normed space $V$ and any $x, y \in D$,
\[
  \mathrm{artanh}\!\left(\frac{\|x - y\|}{\mathrm{diam}(D)}\right) \le k_D(x, y).
\] -/
theorem artanh_norm_sub_div_diam_le_kobayashiDistOn {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    Real.artanh (‖x - y‖ / Metric.diam D) ≤ kobayashiDistOn D x y := by
  by_cases hnt : Nontrivial V
  · obtain ⟨hd_pos, hlt⟩ := norm_sub_lt_diam_of_isOpen hD_open hD_bdd hx hy
    have hne := nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv hx hy
    let R : ℕ → ℝ := fun n ↦ Metric.diam D + 1 / ((n : ℝ) + 1)
    have hstep : ∀ n : ℕ, Real.artanh (‖x - y‖ / R n) ≤ kobayashiDistOn D x y := fun n ↦ by
      have hRn_pos : 0 < R n := by dsimp [R]; positivity
      refine artanh_div_le_kobayashiDistOn hRn_pos (fun u hu ↦ ?_) hx hy hne
      have hle : ‖u - x‖ ≤ Metric.diam D := by
        simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hD_bdd hu hx
      have hpos_inv : 0 < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [R]; linarith
    have hR_lim : Tendsto R atTop (𝓝 (Metric.diam D)) := by
      simpa [R] using
        (tendsto_const_nhds (x := Metric.diam D)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hquot_lim : Tendsto (fun n ↦ ‖x - y‖ / R n) atTop
        (𝓝 (‖x - y‖ / Metric.diam D)) :=
      tendsto_const_nhds.div hR_lim hd_pos.ne'
    have hmem_Ioo : ‖x - y‖ / Metric.diam D ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [div_nonneg (norm_nonneg (x - y)) hd_pos.le], (div_lt_one hd_pos).mpr hlt⟩
    have hart_lim : Tendsto (fun n ↦ Real.artanh (‖x - y‖ / R n)) atTop
        (𝓝 (Real.artanh (‖x - y‖ / Metric.diam D))) :=
      (Real.continuousAt_artanh hmem_Ioo).tendsto.comp hquot_lim
    exact le_of_tendsto' hart_lim hstep
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim x y, sub_self, norm_zero, zero_div, Real.artanh_zero]
    exact kobayashiDistOn_nonneg D y y

/-- **Norm-convergence property (Axiom 5')**: on any bounded open convex domain $D \subseteq V$,
if $x_n, y_n \in D$ satisfy $k_D(x_n, y_n) \to 0$, then $\|x_n - y_n\| \to 0$. -/
theorem tendsto_norm_sub_zero_of_tendsto_kobayashiDistOn_zero {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {x y : ℕ → V} (hx : ∀ n, x n ∈ D) (hy : ∀ n, y n ∈ D)
    (hlim : Tendsto (fun n ↦ kobayashiDistOn D (x n) (y n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  by_cases hnt : Nontrivial V
  · obtain ⟨hd_pos, _⟩ := norm_sub_lt_diam_of_isOpen hD_open hD_bdd (hx 0) (hy 0)
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hlim.const_mul (Metric.diam D))
    obtain ⟨_, hlt_n⟩ := norm_sub_lt_diam_of_isOpen hD_open hD_bdd (hx n) (hy n)
    have hself := Real.self_le_artanh (div_nonneg (norm_nonneg _) hd_pos.le)
      ((div_lt_one hd_pos).mpr hlt_n)
    have hlow := artanh_norm_sub_div_diam_le_kobayashiDistOn hD_open hD_conv hD_bdd (hx n) (hy n)
    exact (div_le_iff₀' hd_pos).mp (hself.trans hlow)
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hzero : (fun n ↦ ‖x n - y n‖) = fun _ ↦ 0 :=
      funext fun n ↦ by rw [Subsingleton.elim (x n) (y n), sub_self, norm_zero]
    rw [hzero]
    exact tendsto_const_nhds

end DiameterLowerBound

/-! ### 4. Canonical `[Fact]` Instances and Quasi-Geodesics on `Complex.KobayashiDomain` -/

namespace KobayashiDomain

open _root_.Complex.KobayashiDomain

section FactInstances

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Canonical `MetricSpace` instance on `Complex.KobayashiDomain D` for a bounded open convex
domain $D \subseteq V$. -/
noncomputable instance instMetricSpace {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    MetricSpace (KobayashiDomain D) :=
  KobayashiDomain.metricSpace hD_open.out hD_conv.out hD_bdd.out

/-- Definitional formula for distance in `Complex.KobayashiDomain D`. -/
@[simp, grind =]
theorem dist_eq {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] (x y : KobayashiDomain D) :
    dist x y = kobayashiDistOn D x.val y.val :=
  rfl

/-- Single-disc Lempert distance formula for `dist` in `Complex.KobayashiDomain D` when $V$ is a
complex Banach space. -/
theorem dist_eq_lempertDistOn [CompleteSpace V] {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [Fact (Bornology.IsBounded D)] (x y : KobayashiDomain D) :
    dist x y = lempertDistOn D x.val y.val :=
  kobayashiDistOn_eq_lempertDistOn hD_open.out hD_conv.out x.property y.property

/-- Homeomorphism between `Complex.KobayashiDomain D` (with its `[Fact]`-based Kobayashi metric
topology) and `{x : V // x ∈ D}` (with the ambient norm subspace topology). -/
noncomputable def factHomeomorphSubtype {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    KobayashiDomain D ≃ₜ {x : V // x ∈ D} :=
  KobayashiDomain.homeomorphSubtype hD_open.out hD_conv.out hD_bdd.out

@[simp, grind =]
theorem factHomeomorphSubtype_apply {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] (x : KobayashiDomain D) :
    (factHomeomorphSubtype x).val = x.val := by
  rfl

@[simp, grind =]
theorem factHomeomorphSubtype_symm_apply {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] (x : {x : V // x ∈ D}) :
    (factHomeomorphSubtype.symm x).val = x.val := by
  rfl

/-- Completeness of `Complex.KobayashiDomain D` for any bounded open convex domain $D$ in a
complex Banach space $V$. -/
instance instCompleteSpace [CompleteSpace V] {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    CompleteSpace (KobayashiDomain D) :=
  KobayashiDomain.completeSpace hD_open.out hD_conv.out hD_bdd.out

/-- Every pair of points in `Complex.KobayashiDomain D` is joined by a $(1, \kappa)$-quasi-geodesic
for any $\kappa > 0$. -/
theorem exists_isQuasiGeodesic_of_pos {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)]
    {κ : ℝ} (hκ : 0 < κ) (x y : KobayashiDomain D) :
    ∃ (L : ℝ) (γ : ℝ → KobayashiDomain D),
      0 ≤ L ∧ γ 0 = x ∧ γ L = y ∧ Metric.IsQuasiGeodesic 1 κ γ 0 L :=
  KobayashiDomain.exists_isQuasiGeodesic hD_open.out hD_conv.out hD_bdd.out x y hκ

/-- **Single-disc radial $(1, \kappa)$-quasi-geodesics**: when $V$ is a complex Banach space,
every pair $x, y \in \mathrm{KobayashiDomain}\;D$ and $\kappa > 0$ admits a *single* holomorphic
disc $\varphi : \mathbb{D} \to D$ whose Poincaré radial curve $t \mapsto \varphi(\tanh t)$ on
$[0, L]$ is a $(1, \kappa)$-quasi-geodesic from $x$ to $y$ with
$L \le \mathrm{dist}(x, y) + \kappa$. -/
theorem exists_holomorphicDisc_isQuasiGeodesic [CompleteSpace V] {D : Set V}
    [hD_open : Fact (IsOpen D)] [hD_conv : Fact (Convex ℝ D)] [Fact (Bornology.IsBounded D)]
    {κ : ℝ} (hκ : 0 < κ) (x y : KobayashiDomain D) :
    ∃ (L : ℝ) (φ : ℂ → V) (γ : ℝ → KobayashiDomain D),
      0 ≤ L ∧ L ≤ dist x y + κ ∧ IsHolomorphicDisc D φ ∧
      (∀ t : ℝ, (γ t).val = φ (Real.tanh t : ℂ)) ∧
      γ 0 = x ∧ γ L = y ∧ Metric.IsQuasiGeodesic 1 κ γ 0 L := by
  have hlt_top := kobayashiDomainEDist_lt_top hD_open.out hD_conv.out x.property y.property
  have hdist_eq : (kobayashiDomainEDist D x.val y.val).toReal = dist x y := by
    rw [toReal_kobayashiDomainEDist_eq_lempertDistOn hD_open.out hD_conv.out x.property y.property,
      dist_eq_lempertDistOn]
  have hed_lt : kobayashiDomainEDist D x.val y.val < ENNReal.ofReal (dist x y + κ) := by
    rw [← ENNReal.ofReal_toReal hlt_top.ne, hdist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := x) (y := y)])).mpr
      (by linarith)
  obtain ⟨φ₀, ζ₀, hφ₀, hζ₀_ball, hφ₀0, hφ₀y, hhyp_lt⟩ :=
    exists_isHolomorphicDisc_of_kobayashiDomainEDist_lt hed_lt
  let L : ℝ := Real.artanh ‖ζ₀‖
  have hζ₀_lt : ‖ζ₀‖ < 1 := mem_ball_zero_iff.mp hζ₀_ball
  have hL_nn : 0 ≤ L := Real.artanh_nonneg (norm_nonneg ζ₀)
  have hL_le : L ≤ dist x y + κ := by
    have hlt := (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := x) (y := y)])).mp
      hhyp_lt
    rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right] at hlt
    exact hlt.le
  have htanh_L : Real.tanh L = ‖ζ₀‖ :=
    Real.tanh_artanh ⟨by linarith [norm_nonneg ζ₀], hζ₀_lt⟩
  have hφ_rot : ∃ φ : ℂ → V, IsHolomorphicDisc D φ ∧ φ 0 = x.val ∧
      φ (Real.tanh L : ℂ) = y.val := by
    rw [htanh_L]
    by_cases hζ0 : ζ₀ = 0
    · subst hζ0
      exact ⟨φ₀, hφ₀, hφ₀0, by simpa using hφ₀y⟩
    · have hpos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ0
      have hne : (‖ζ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      let u : ℂ := ζ₀ / (‖ζ₀‖ : ℂ)
      have hu : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
      have hrot_diff : DifferentiableOn ℂ (fun ξ : ℂ ↦ u * ξ) (Metric.ball (0 : ℂ) 1) :=
        (differentiable_id.const_mul u).differentiableOn
      have hrot_maps : Set.MapsTo (fun ξ : ℂ ↦ u * ξ) (Metric.ball (0 : ℂ) 1)
          (Metric.ball (0 : ℂ) 1) := fun ξ hξ ↦ by
        rw [mem_ball_zero_iff] at hξ ⊢; rwa [norm_mul, hu, one_mul]
      refine ⟨φ₀ ∘ (fun ξ : ℂ ↦ u * ξ), hφ₀.comp_unitDisc hrot_diff hrot_maps,
        by simp [hφ₀0], ?_⟩
      simp only [Function.comp_apply, u, div_mul_cancel₀ _ hne, hφ₀y]
  obtain ⟨φ, hφ, hφ0, hφL⟩ := hφ_rot
  have htanh_ball : ∀ t : ℝ, (Real.tanh t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨Real.neg_one_lt_tanh t, Real.tanh_lt_one t⟩
  let γ : ℝ → KobayashiDomain D := fun t ↦ ofSubtype ⟨φ (Real.tanh t : ℂ), hφ.2 (htanh_ball t)⟩
  have hγ0 : γ 0 = x := by
    ext; change φ (Real.tanh 0 : ℂ) = x.val; simp [hφ0]
  have hγL : γ L = y := by
    ext; change φ (Real.tanh L : ℂ) = y.val; exact hφL
  have hlip : ∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t| := fun s t ↦ by
    rw [dist_eq]
    obtain ⟨c₀, -⟩ := exists_kobayashiChain_unitDisc (htanh_ball s) (htanh_ball t)
    have hcontr := kobayashiDistOn_map_le hφ.1 hφ.2 ⟨c₀⟩
    rw [kobayashiDistOn_unitDisc (htanh_ball s) (htanh_ball t)] at hcontr
    have hhyp : TauCeti.hyperbolicDist (Real.tanh s : ℂ) (Real.tanh t : ℂ) = |s - t| := by
      simpa only [one_mul] using
        TauCeti.hyperbolicDist_mul_tanh_of_norm_eq_one (u := (1 : ℂ)) (by simp) s t
    exact hcontr.trans_eq hhyp
  refine ⟨L, φ, γ, hL_nn, hL_le, hφ, fun _ ↦ rfl, hγ0, hγL,
    ⟨hL_nn, le_rfl, hκ.le, fun s hs t ht ↦ ?_⟩⟩
  refine ⟨?_, by linarith [hlip s t]⟩
  rw [inv_one, one_mul]
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
  have h0s : dist (γ 0) (γ s) ≤ s := by
    have := hlip 0 s; rwa [zero_sub, abs_neg, abs_of_nonneg hs.1] at this
  have htL : dist (γ t) (γ L) ≤ L - t := by
    have := hlip t L; rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
  have htri : dist x y ≤ dist (γ 0) (γ s) + dist (γ s) (γ t) + dist (γ t) (γ L) := by
    rw [← hγ0, ← hγL]; exact dist_triangle4 _ _ _ _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  linarith

/-- Length-space instance on `Complex.KobayashiDomain D` for any bounded open convex domain $D$ in
a complex Banach space $V$. -/
instance instIsLengthSpace [CompleteSpace V] {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    TauCeti.IsLengthSpace (KobayashiDomain D) :=
  KobayashiDomain.isLengthSpace hD_open.out hD_conv.out hD_bdd.out

/-- Properness instance on `Complex.KobayashiDomain D` for any bounded open convex domain $D$ in a
finite-dimensional complex normed space $V$. -/
instance instProperSpace [FiniteDimensional ℂ V] {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    ProperSpace (KobayashiDomain D) :=
  KobayashiDomain.properSpace hD_open.out hD_conv.out hD_bdd.out

/-- Geodesic-space instance on `Complex.KobayashiDomain D` for any bounded open convex domain $D$
in a finite-dimensional complex normed space $V$. -/
instance instIsGeodesicSpace [FiniteDimensional ℂ V] {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    TauCeti.IsGeodesicSpace (KobayashiDomain D) :=
  KobayashiDomain.isGeodesicSpace hD_open.out hD_conv.out hD_bdd.out

end FactInstances

end KobayashiDomain

/-! ### 5. Exact Ball Evaluations and Sharpness Witnesses -/

section Witnesses

/-- Exact evaluation of `Complex.lempertDistOn` on the planar open unit disc $\mathbb{D}$:
$\delta_{\mathbb{D}}(z, w) = d_{\mathrm{hyp}}(z, w)$ for all $z, w \in \mathbb{D}$. -/
theorem lempertDistOn_unitDisc {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    lempertDistOn (Metric.ball (0 : ℂ) 1) z w = TauCeti.hyperbolicDist z w := by
  rw [← kobayashiDistOn_eq_lempertDistOn Metric.isOpen_ball (convex_ball (0 : ℂ) 1) hz hw,
    kobayashiDistOn_unitDisc hz hw]

/-- Exact evaluation of `PaperLib.Complex.kobayashiDomainEDist` on the planar open unit disc
$\mathbb{D}$: $\widetilde{\delta}_{\mathbb{D}}(z, w) = d_{\mathrm{hyp}}(z, w)$ in
$\mathbb{R}_{\ge 0}^\infty$ for all $z, w \in \mathbb{D}$. -/
theorem kobayashiDomainEDist_unitDisc {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    kobayashiDomainEDist (Metric.ball (0 : ℂ) 1) z w =
      ENNReal.ofReal (TauCeti.hyperbolicDist z w) := by
  have hlt := kobayashiDomainEDist_lt_top Metric.isOpen_ball (convex_ball (0 : ℂ) 1) hz hw
  rw [← ENNReal.ofReal_toReal hlt.ne,
    toReal_kobayashiDomainEDist_eq_lempertDistOn Metric.isOpen_ball (convex_ball (0 : ℂ) 1) hz hw,
    lempertDistOn_unitDisc hz hw]

section NormedBall

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Exact evaluation of `PaperLib.Complex.kobayashiDomainEDist` from the origin on the open unit
ball of any complex normed space $V$: $\widetilde{\delta}_{B(0, 1)}(0, w) = \mathrm{artanh}(\|w\|)$
for all $w \in B(0, 1)$. -/
theorem kobayashiDomainEDist_ball_zero {w : V} (hw : w ∈ Metric.ball (0 : V) 1) :
    kobayashiDomainEDist (Metric.ball (0 : V) 1) 0 w = ENNReal.ofReal (Real.artanh ‖w‖) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  refine le_antisymm ?_ ?_
  · have hup := kobayashiDomainEDist_le_of_ball_subset (D := Metric.ball (0 : V) 1)
      (z := (0 : V)) (w := w) zero_lt_one Subset.rfl (by simpa using hw_lt)
    simpa using hup
  · by_cases hw0 : w = 0
    · subst hw0; simp
    · obtain ⟨L, hL_norm, hL_w⟩ := exists_dual_vector ℂ w (norm_ne_zero_iff.mpr hw0)
      have hL_maps : Set.MapsTo L (Metric.ball (0 : V) 1) (Metric.ball (0 : ℂ) 1) := fun u hu ↦ by
        rw [mem_ball_zero_iff] at hu ⊢
        calc ‖L u‖ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
          _ = ‖u‖ := by rw [hL_norm, one_mul]
          _ < 1 := hu
      have hcontr := kobayashiDomainEDist_holomorphic_le L.differentiable.differentiableOn
        hL_maps (0 : V) w
      have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
      have hw_c : L w ∈ Metric.ball (0 : ℂ) 1 := hL_maps hw
      rw [map_zero, kobayashiDomainEDist_unitDisc h0_mem hw_c, hL_w,
        TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right] at hcontr
      have hnorm_alg : ‖(algebraMap ℝ ℂ) ‖w‖‖ = ‖w‖ := by
        simp [Complex.norm_real]
      rwa [hnorm_alg] at hcontr

/-- Exact evaluation of `Complex.kobayashiDistOn` from the origin on the open unit ball of any
complex normed space $V$: $k_{B(0, 1)}(0, w) = \mathrm{artanh}(\|w\|)$ for all $w \in B(0, 1)$. -/
theorem kobayashiDistOn_ball_zero {w : V} (hw : w ∈ Metric.ball (0 : V) 1) :
    kobayashiDistOn (Metric.ball (0 : V) 1) 0 w = Real.artanh ‖w‖ := by
  have h0 : (0 : V) ∈ Metric.ball (0 : V) 1 := Metric.mem_ball_self zero_lt_one
  refine le_antisymm ?_ ?_
  · simpa using kobayashiDistOn_le_artanh_div (D := Metric.ball (0 : V) 1) (z := (0 : V))
      zero_lt_one Subset.rfl hw
  · have hlow := artanh_div_le_kobayashiDistOn (D := Metric.ball (0 : V) 1) (z := (0 : V)) (w := w)
      zero_lt_one (fun u hu ↦ by simpa [mem_ball_zero_iff] using hu) h0 hw
      (nonempty_kobayashiChain_of_isOpen_convex Metric.isOpen_ball (convex_ball (0 : V) 1) h0 hw)
    simpa using hlow

/-- Exact evaluation of `Complex.lempertDistOn` from the origin on the open unit ball of any
complex normed space $V$: $\delta_{B(0, 1)}(0, w) = \mathrm{artanh}(\|w\|)$ for all
$w \in B(0, 1)$. -/
theorem lempertDistOn_ball_zero {w : V} (hw : w ∈ Metric.ball (0 : V) 1) :
    lempertDistOn (Metric.ball (0 : V) 1) 0 w = Real.artanh ‖w‖ := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h0 : (0 : V) ∈ Metric.ball (0 : V) 1 := Metric.mem_ball_self zero_lt_one
  have hadm : ∃ (φ : ℂ → V) (r : ℝ), IsHolomorphicDisc (Metric.ball (0 : V) 1) φ ∧
      r ∈ Set.Ico (0 : ℝ) 1 ∧ φ 0 = 0 ∧ φ (r : ℂ) = w ∧ Real.artanh ‖w‖ = Real.artanh r := by
    by_cases hw0 : w = 0
    · subst hw0
      exact ⟨fun _ ↦ 0, 0, isHolomorphicDisc_const h0, ⟨le_rfl, zero_lt_one⟩, rfl, rfl, by simp⟩
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let v : V := (‖w‖⁻¹ : ℝ) • w
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne']
      let φ : ℂ → V := fun ζ ↦ ζ • v
      have hφ_disc : IsHolomorphicDisc (Metric.ball (0 : V) 1) φ :=
        ⟨(differentiable_id.smul_const v).differentiableOn, fun ζ hζ ↦ by
          rw [mem_ball_zero_iff] at hζ ⊢
          simpa [φ, norm_smul, hv_norm] using hζ⟩
      refine ⟨φ, ‖w‖, hφ_disc, ⟨norm_nonneg w, hw_lt⟩, by simp [φ], ?_, rfl⟩
      simp only [φ, Complex.coe_smul, v, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  obtain ⟨φ₀, r₀, hφ₀, hr₀, hφ₀0, hφ₀r, hart⟩ := hadm
  refine le_antisymm ?_ ?_
  · rw [lempertDistOn_def, hart]
    refine csInf_le ⟨0, ?_⟩ ⟨φ₀, r₀, hφ₀, hr₀, hφ₀0, hφ₀r, rfl⟩
    rintro _ ⟨_, r, -, ⟨hr_nn, _⟩, -, -, rfl⟩
    exact Real.artanh_nonneg hr_nn
  · rw [← kobayashiDistOn_ball_zero hw]
    exact kobayashiDistOn_le_lempertDistOn ⟨φ₀, r₀, hφ₀, hr₀, hφ₀0, hφ₀r⟩

end NormedBall

/-- Concrete positive witness on the unit ball of $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`):
the ball is bounded, open, and convex, with
$k_{B(0, 1)}(0, \tfrac{1}{2} e_0) = \mathrm{artanh}(1/2)$. -/
theorem kobayashiDistOn_euclideanBall_fin_two :
    let D : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 1
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    IsOpen D ∧ Convex ℝ D ∧ Bornology.IsBounded D ∧
      kobayashiDistOn D 0 ((1 / 2 : ℂ) • e₀) = Real.artanh (1 / 2) := by
  intro D e₀
  have hnorm : ‖(1 / 2 : ℂ) • e₀‖ = 1 / 2 := by simp [e₀, norm_smul]
  have hmem : (1 / 2 : ℂ) • e₀ ∈ D := by
    rw [mem_ball_zero_iff, hnorm]; norm_num
  refine ⟨Metric.isOpen_ball, convex_ball 0 1, Metric.isBounded_ball, ?_⟩
  rw [kobayashiDistOn_ball_zero hmem, hnorm]

/-- **Unboundedness degeneracy witness**: on the unbounded convex domain $D = \mathbb{C}$,
`PaperLib.Complex.kobayashiDomainEDist` vanishes on distinct points:
$\widetilde{\delta}_{\mathbb{C}}(0, 1) = 0$. -/
theorem kobayashiDomainEDist_univ_eq_zero :
    kobayashiDomainEDist (Set.univ : Set ℂ) 0 1 = 0 := by
  have hlt := kobayashiDomainEDist_lt_top isOpen_univ convex_univ (mem_univ (0 : ℂ))
    (mem_univ (1 : ℂ))
  rw [← ENNReal.ofReal_toReal hlt.ne,
    toReal_kobayashiDomainEDist_eq_lempertDistOn isOpen_univ convex_univ (mem_univ (0 : ℂ))
      (mem_univ (1 : ℂ)),
    ← kobayashiDistOn_eq_lempertDistOn isOpen_univ convex_univ (mem_univ (0 : ℂ))
      (mem_univ (1 : ℂ)),
    kobayashiDistOn_univ_zero_one, ENNReal.ofReal_zero]

/-- **Non-convexity sharpness witness**: for the bounded open non-convex domain
$D = B(0, 1) \cup B(3, 1) \subset \mathbb{C}$, both $0$ and $3$ belong to $D$, yet
$\widetilde{\delta}_D(0, 3) = \infty$, showing that convexity cannot be omitted in
`PaperLib.Complex.kobayashiDomainEDist_lt_top`. -/
theorem kobayashiDomainEDist_union_disjoint_eq_top :
    let D : Set ℂ := Metric.ball (0 : ℂ) 1 ∪ Metric.ball (3 : ℂ) 1
    IsOpen D ∧ Bornology.IsBounded D ∧ ¬ Convex ℝ D ∧ (0 : ℂ) ∈ D ∧ (3 : ℂ) ∈ D ∧
      kobayashiDomainEDist D 0 3 = ⊤ := by
  intro D
  have hopen : IsOpen D := Metric.isOpen_ball.union Metric.isOpen_ball
  have hbdd : Bornology.IsBounded D := Metric.isBounded_ball.union Metric.isBounded_ball
  have h0 : (0 : ℂ) ∈ D := Or.inl (Metric.mem_ball_self zero_lt_one)
  have h3 : (3 : ℂ) ∈ D := Or.inr (Metric.mem_ball_self zero_lt_one)
  have hnot_conv : ¬ Convex ℝ D := fun hconv ↦ by
    have hmid : (3 / 2 : ℂ) ∈ D := by
      have hm := hconv h0 h3 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num)
      have heq : (1 / 2 : ℝ) • (0 : ℂ) + (1 / 2 : ℝ) • (3 : ℂ) = (3 / 2 : ℂ) := by
        rw [smul_zero, zero_add, ← Complex.coe_smul, smul_eq_mul]
        norm_num
      rwa [heq] at hm
    rcases hmid with hleft | hright
    · rw [mem_ball_zero_iff] at hleft; norm_num at hleft
    · rw [Metric.mem_ball, dist_eq_norm, show (3 / 2 : ℂ) - 3 = -(3 / 2 : ℂ) by ring,
        norm_neg] at hright
      norm_num at hright
  refine ⟨hopen, hbdd, hnot_conv, h0, h3, top_unique ?_⟩
  refine le_kobayashiDomainEDist_iff.mpr fun φ hφ γ hγ hφ0 hφγ ↦ ?_
  exfalso
  have hpre : IsPreconnected (φ '' Metric.ball (0 : ℂ) 1) :=
    ((convex_ball (0 : ℂ) 1).isPreconnected).image φ hφ.1.continuousOn
  have hdisj : Disjoint (Metric.ball (0 : ℂ) 1) (Metric.ball (3 : ℂ) 1) :=
    Metric.ball_disjoint_ball (by simp; norm_num)
  have hsub_union : φ '' Metric.ball (0 : ℂ) 1 ⊆
      Metric.ball (0 : ℂ) 1 ∪ Metric.ball (3 : ℂ) 1 := by
    rintro _ ⟨ζ, hζ, rfl⟩; exact hφ.2 hζ
  have hne_inter : (φ '' Metric.ball (0 : ℂ) 1 ∩ Metric.ball (0 : ℂ) 1).Nonempty :=
    ⟨0, ⟨0, Metric.mem_ball_self zero_lt_one, hφ0⟩, Metric.mem_ball_self zero_lt_one⟩
  have hsub_left := hpre.subset_left_of_subset_union Metric.isOpen_ball Metric.isOpen_ball
    hdisj hsub_union hne_inter
  have h3_in_left : (3 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hsub_left ⟨γ, hγ, hφγ⟩
  rw [mem_ball_zero_iff] at h3_in_left
  norm_num at h3_in_left

end Witnesses

end Complex

end PaperLib
