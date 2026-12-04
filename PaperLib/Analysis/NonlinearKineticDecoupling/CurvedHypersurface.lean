module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceGeometry
public import PaperLib.Analysis.NonlinearKineticDecoupling.DecouplingBound
import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.SpectralReduction
import PaperLib.Analysis.NonlinearKineticDecoupling.CurveLpInterpolation
import PaperLib.Analysis.NonlinearKineticDecoupling.DefiniteDecouplingProof
import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.SeparableDecoupling

/-!
# Bourgain–Demeter Decoupling for Curved Hypersurfaces

Re-exports the (under standard Lean axioms) decoupling inequality framework
(`HypersurfaceDecouplingBound`), discrete
Hölder $\ell^2 \to \ell^p$ upgrade, unconditional zero-family and single-tile base cases, and
sub-unit constant sharpness refutations from `DecouplingBound`, and provides the four proved
(under standard Lean axioms) Bourgain–Demeter curved-hypersurface decoupling theorems (nondegenerate
$C^3$
$\ell^p(L^p)$, definite-Hessian $C^3$ $\ell^2(L^p)$, separable $C^2 \oplus C^3$ $\ell^p(L^p)$, and
1D nonvanishing $C^2$ curve $\ell^2(L^p(\mathbb{R}^2))$) together with their standard consequences
(`ENNReal.toReal` norm formulations, definite-Hessian $\ell^p(L^p)$ decoupling, standard elliptic
paraboloid $\ell^2(L^p)$ decoupling, hyperbolic paraboloid $\ell^p(L^p)$ decoupling on
$\mathbb{R}^2$, and quadratic-curve $\ell^2(L^p(\mathbb{R}^2))$ decoupling).

Curvature-hypothesis sharpness witnesses (`not_hasNonzeroGaussianCurvatureOnUnitCube_zero` for flat
phases and `not_hasDefiniteHessianOnUnitCube_hyperbolicParaboloid` for the indefinite hyperbolic
paraboloid) live in `PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceGeometry`.

## Main declarations

* Under standard Lean axioms, decoupling framework and discrete Hölder upgrade (re-exported from
  `DecouplingBound`):
  `MeasureTheory.HypersurfaceDecouplingBound`,
  `MeasureTheory.hypersurfaceDecouplingBound_def`,
  `MeasureTheory.hypersurfaceDecouplingBound_iff`,
  `MeasureTheory.HypersurfaceDecouplingBound.mono_const`,
  `MeasureTheory.HypersurfaceDecouplingBound.toReal_le`,
  `MeasureTheory.rpow_two_sum_le_card_rpow_mul_lp_sum`,
  `MeasureTheory.ennreal_l2_sum_le_card_rpow_mul_lp_sum`,
  `MeasureTheory.eLpNorm_sum_lp_le_of_l2_bound`,
  `MeasureTheory.HypersurfaceDecouplingBound.lp_of_l2`,
  `MeasureTheory.isNonvanishingC2CurveOnUnitInterval_half_sq`.
* Base cases and sharpness (under standard Lean axioms) refutations (re-exported from
  `DecouplingBound`):
  `MeasureTheory.eLpNorm_sum_zero_family_le`,
  `MeasureTheory.eLpNorm_sum_single_tile_le`,
  `MeasureTheory.eLpNorm_sum_single_tile_l2_le`,
  `MeasureTheory.eLpNorm_sum_single_tile_lp_le`,
  `MeasureTheory.exists_hypersurfaceDecouplingBound_fin2`,
  `MeasureTheory.not_hypersurfaceDecouplingBound_single_tile_of_lt_one`,
  `MeasureTheory.exists_not_hypersurfaceDecouplingBound_of_lt_one`,
  `MeasureTheory.exists_not_hypersurfaceDecouplingBound_fin2`.
* Proved (under standard Lean axioms) Bourgain–Demeter curved-hypersurface decoupling theorems:
  `MeasureTheory.bourgainDemeter_nondegenerate_hypersurface_lp`,
  `MeasureTheory.bourgainDemeter_definite_hypersurface_l2`,
  `MeasureTheory.bourgainDemeter_separable_c2_decoupling`,
  `MeasureTheory.bourgainDemeter_curve_c2_l2_decoupling`.
* Corollaries and model-hypersurface specializations:
  `MeasureTheory.bourgainDemeter_nondegenerate_hypersurface_lp_toReal`,
  `MeasureTheory.bourgainDemeter_definite_hypersurface_l2_toReal`,
  `MeasureTheory.bourgainDemeter_separable_c2_decoupling_toReal`,
  `MeasureTheory.bourgainDemeter_curve_c2_l2_toReal`,
  `MeasureTheory.bourgainDemeter_definite_hypersurface_lp`,
  `MeasureTheory.bourgainDemeter_stdParaboloid_l2_decoupling`,
  `MeasureTheory.bourgainDemeter_hyperbolicParaboloid_lp_decoupling`,
  `MeasureTheory.bourgainDemeter_quadraticCurve_l2_decoupling`,
  `MeasureTheory.bourgainDemeter_quadraticCurve_l2_decoupling_six`.
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal SchwartzMap

/-! ### Bourgain–Demeter Curved-Hypersurface Decoupling Theorems -/

section BourgainDemeterCurvedHypersurface

/-- **Bourgain–Demeter nondegenerate $C^3$ curved-hypersurface $\ell^p(L^p)$ decoupling**
(Bourgain–Demeter, *Geom. Funct. Anal.* 27 (2017), 27–82; *Ann. of Math.* 182 (2015), 351–389):
for every $m \ge 1$ there exists a dimensional exponent $C_m > 0$ such that for all $\varepsilon
> 0$, $2 \le p \le \frac{2(m + 2)}{m}$, $M \ge 0$, and $A \ge 1$, every $C^3([-1, 1]^m)$ phase
$\varphi$ of norm at most $M$ with $\lvert \det D^2_{[-1, 1]^m} \varphi(x) \rvert \ge K^{-1}$
(arbitrary Hessian signature) satisfies $\ell^p(L^p)$ decoupling with quantitative curvature factor
$K^{C_m} \delta^{-\varepsilon} (\#\mathcal{T})^{1 / 2 - 1 / p}$. -/
theorem bourgainDemeter_nondegenerate_hypersurface_lp {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_dim : ℝ, 0 < C_dim ∧ ∀ (ε p M A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ) → 0 ≤ M → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ φ, HasBoundedC3NormOnUnitCube m φ M → HasNonzeroGaussianCurvatureOnUnitCube m φ K →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ A 𝓣 f → HypersurfaceDecouplingBound 𝓣 f p p
              (C_dec * K ^ C_dim * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) :=
  bourgainDemeter_nondegenerate_hypersurface_lp_aux hm

/-- **Bourgain–Demeter definite-Hessian $C^3$ curved-hypersurface $\ell^2(L^p)$ decoupling**
(Bourgain–Demeter, *Ann. of Math.* 182 (2015), 351–389; *Geom. Funct. Anal.* 27 (2017), 27–82):
under the same regularity and Gaussian curvature hypotheses $\lvert \det D^2_{[-1, 1]^m} \varphi(x)
\rvert \ge K^{-1}$ on $[-1, 1]^m$, if in addition $\varphi$ has definite Hessian on $[-1, 1]^m$,
then $\ell^2(L^p)$ decoupling holds with quantitative curvature factor
$K^{C_m} \delta^{-\varepsilon}$ across $2 \le p \le \frac{2(m + 2)}{m}$. -/
theorem bourgainDemeter_definite_hypersurface_l2 {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_dim : ℝ, 0 < C_dim ∧ ∀ (ε p M A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ) → 0 ≤ M → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ φ, HasBoundedC3NormOnUnitCube m φ M → HasNonzeroGaussianCurvatureOnUnitCube m φ K →
          HasDefiniteHessianOnUnitCube m φ →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ A 𝓣 f →
              HypersurfaceDecouplingBound 𝓣 f p 2 (C_dec * K ^ C_dim * δ ^ (-ε)) :=
  bourgainDemeter_definite_hypersurface_l2_proof hm

/-- **Bourgain–Demeter separable $C^2 \oplus C^3$ curved-hypersurface $\ell^p(L^p)$ decoupling**
(Bourgain–Demeter, *Ann. of Math.* 182 (2015), 351–389; *Geom. Funct. Anal.* 27 (2017), 27–82):
for every $k \ge 0$ (dimension $m = k + 1$), separable phases $\varphi(x_0, x') = \eta(x_0) +
\psi(x')$ on $[-1, 1]^{k + 1}$ with a nonvanishing $C^2([-1, 1])$ curve $\eta$ and a nondegenerate
$C^3([-1, 1]^k)$ fiber $\psi$ satisfy $\ell^p(L^p)$ decoupling with quantitative factor
$K^{C_k} \delta^{-\varepsilon} (\#\mathcal{T})^{1 / 2 - 1 / p}$ across
$2 \le p \le \frac{2(k + 3)}{k + 1}$. -/
theorem bourgainDemeter_separable_c2_decoupling (k : ℕ) :
    ∃ C_dim : ℝ, 0 < C_dim ∧ ∀ (ε p M c_eta A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((k + 1 : ℝ) + 2) / (k + 1 : ℝ) →
      0 ≤ M → 0 < c_eta → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ η, IsNonvanishingC2CurveOnUnitInterval η M c_eta →
          ∀ ψ, HasBoundedC3NormOnUnitCube k ψ M →
            (k = 0 ∨ HasNonzeroGaussianCurvatureOnUnitCube k ψ K) →
            ∀ 𝓣, IsHypersurfaceCubeTiling (k + 1) (Real.sqrt δ) 𝓣 → ∀ f,
              IsHypersurfaceDecouplingSupported (hypersurfaceSeparableGraph η ψ) δ A 𝓣 f →
                HypersurfaceDecouplingBound 𝓣 f p p
                  (C_dec * K ^ C_dim * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) :=
  bourgainDemeter_separable_c2_decoupling_proof k

/-- **Bourgain–Demeter one-dimensional $C^2$ curve $\ell^2(L^p(\mathbb{R}^2))$ decoupling**
(Bourgain–Demeter, *Ann. of Math.* 182 (2015), 351–389): every $C^2([-1, 1])$ curve $y = \eta(x_0)$
with $c_\eta \le \lvert \eta'' \rvert \le M$ satisfies $\ell^2(L^p(\mathbb{R}^2))$ decoupling with
constant $C_{\mathrm{dec}}(\varepsilon, p, M, c_\eta, A) \delta^{-\varepsilon}$ across
$2 \le p \le 6$. -/
theorem bourgainDemeter_curve_c2_l2_decoupling {ε p M c_eta A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (hM : 0 ≤ M) (hc : 0 < c_eta) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ η : ℝ → ℝ, IsNonvanishingC2CurveOnUnitInterval η M c_eta →
        ∀ 𝓣, IsHypersurfaceCubeTiling 1 (Real.sqrt δ) 𝓣 → ∀ f,
          IsHypersurfaceDecouplingSupported (fun x ↦ η (x 0)) δ A 𝓣 f →
            HypersurfaceDecouplingBound 𝓣 f p 2 (C_dec * δ ^ (-ε)) :=
  bourgainDemeter_curve_c2_l2_decoupling_aux hε hp2 hp6 hM hc hA

/-! ### Corollaries and Model-Hypersurface Specializations -/

/-- Real-valued $L^p$ norm formulation of nondegenerate $C^3$ $\ell^p(L^p)$ decoupling. -/
theorem bourgainDemeter_nondegenerate_hypersurface_lp_toReal {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_dim : ℝ, 0 < C_dim ∧ ∀ (ε p M A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ) → 0 ≤ M → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ φ, HasBoundedC3NormOnUnitCube m φ M → HasNonzeroGaussianCurvatureOnUnitCube m φ K →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ A 𝓣 f →
              (eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
                (ENNReal.ofReal p) volume).toReal ≤
                C_dec * K ^ C_dim * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) *
                (∑ c ∈ 𝓣, (eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume).toReal ^ p) ^ (1 / p) := by
  obtain ⟨C_dim, hC_dim, h1⟩ := bourgainDemeter_nondegenerate_hypersurface_lp hm
  refine ⟨C_dim, hC_dim, fun ε p M A hε hp2 hp_hi hM hA ↦ ?_⟩
  obtain ⟨C_dec, hC_dec, h2⟩ := h1 ε p M A hε hp2 hp_hi hM hA
  exact ⟨C_dec, hC_dec, fun K δ hK hδ0 hδ1 φ hφM hφK 𝓣 h𝓣 f hf ↦
    (h2 K δ hK hδ0 hδ1 φ hφM hφK 𝓣 h𝓣 f hf).toReal_le (by linarith) (by positivity)⟩

/-- Real-valued $L^p$ norm formulation of definite-Hessian $C^3$ $\ell^2(L^p)$ decoupling. -/
theorem bourgainDemeter_definite_hypersurface_l2_toReal {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_dim : ℝ, 0 < C_dim ∧ ∀ (ε p M A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ) → 0 ≤ M → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ φ, HasBoundedC3NormOnUnitCube m φ M → HasNonzeroGaussianCurvatureOnUnitCube m φ K →
          HasDefiniteHessianOnUnitCube m φ →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ A 𝓣 f →
              (eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
                (ENNReal.ofReal p) volume).toReal ≤
                C_dec * K ^ C_dim * δ ^ (-ε) *
                (∑ c ∈ 𝓣, (eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C_dim, hC_dim, h1⟩ := bourgainDemeter_definite_hypersurface_l2 hm
  refine ⟨C_dim, hC_dim, fun ε p M A hε hp2 hp_hi hM hA ↦ ?_⟩
  obtain ⟨C_dec, hC_dec, h2⟩ := h1 ε p M A hε hp2 hp_hi hM hA
  exact ⟨C_dec, hC_dec, fun K δ hK hδ0 hδ1 φ hφM hφK hdef 𝓣 h𝓣 f hf ↦
    (h2 K δ hK hδ0 hδ1 φ hφM hφK hdef 𝓣 h𝓣 f hf).toReal_le zero_lt_two (by positivity)⟩

/-- Real-valued $L^p$ norm formulation of separable $C^2 \oplus C^3$ $\ell^p(L^p)$ decoupling. -/
theorem bourgainDemeter_separable_c2_decoupling_toReal (k : ℕ) :
    ∃ C_dim : ℝ, 0 < C_dim ∧ ∀ (ε p M c_eta A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((k + 1 : ℝ) + 2) / (k + 1 : ℝ) →
      0 ≤ M → 0 < c_eta → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ η, IsNonvanishingC2CurveOnUnitInterval η M c_eta →
          ∀ ψ, HasBoundedC3NormOnUnitCube k ψ M →
            (k = 0 ∨ HasNonzeroGaussianCurvatureOnUnitCube k ψ K) →
            ∀ 𝓣, IsHypersurfaceCubeTiling (k + 1) (Real.sqrt δ) 𝓣 → ∀ f,
              IsHypersurfaceDecouplingSupported (hypersurfaceSeparableGraph η ψ) δ A 𝓣 f →
                (eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ))
                  (ENNReal.ofReal p) volume).toReal ≤
                  C_dec * K ^ C_dim * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) *
                  (∑ c ∈ 𝓣, (eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                    (ENNReal.ofReal p) volume).toReal ^ p) ^ (1 / p) := by
  obtain ⟨C_dim, hC_dim, h1⟩ := bourgainDemeter_separable_c2_decoupling k
  refine ⟨C_dim, hC_dim, fun ε p M c_eta A hε hp2 hp_hi hM hc hA ↦ ?_⟩
  obtain ⟨C_dec, hC_dec, h2⟩ := h1 ε p M c_eta A hε hp2 hp_hi hM hc hA
  exact ⟨C_dec, hC_dec, fun K δ hK hδ0 hδ1 η hη ψ hψM hψK 𝓣 h𝓣 f hf ↦
    (h2 K δ hK hδ0 hδ1 η hη ψ hψM hψK 𝓣 h𝓣 f hf).toReal_le (by linarith) (by positivity)⟩

/-- Real-valued $L^p(\mathbb{R}^2)$ norm formulation of one-dimensional $C^2$ curve $\ell^2(L^p)$
decoupling across $2 \le p \le 6$. -/
theorem bourgainDemeter_curve_c2_l2_toReal {ε p M c_eta A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (hM : 0 ≤ M) (hc : 0 < c_eta) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ η : ℝ → ℝ, IsNonvanishingC2CurveOnUnitInterval η M c_eta →
        ∀ 𝓣, IsHypersurfaceCubeTiling 1 (Real.sqrt δ) 𝓣 → ∀ f,
          IsHypersurfaceDecouplingSupported (fun x ↦ η (x 0)) δ A 𝓣 f →
            (eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin 2) → ℂ))
              (ENNReal.ofReal p) volume).toReal ≤
              C_dec * δ ^ (-ε) *
              (∑ c ∈ 𝓣, (eLpNorm (f c : EuclideanSpace ℝ (Fin 2) → ℂ)
                (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C_dec, hC_dec, h2⟩ := bourgainDemeter_curve_c2_l2_decoupling hε hp2 hp6 hM hc hA
  exact ⟨C_dec, hC_dec, fun δ hδ0 hδ1 η hη 𝓣 h𝓣 f hf ↦
    (h2 δ hδ0 hδ1 η hη 𝓣 h𝓣 f hf).toReal_le zero_lt_two (by positivity)⟩

/-- Definite-Hessian $C^3$ curved-hypersurface $\ell^p(L^p)$ decoupling deduced from
`bourgainDemeter_definite_hypersurface_l2` via discrete Hölder (`lp_of_l2`). -/
theorem bourgainDemeter_definite_hypersurface_lp {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_dim : ℝ, 0 < C_dim ∧ ∀ (ε p M A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ) → 0 ≤ M → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ φ, HasBoundedC3NormOnUnitCube m φ M → HasNonzeroGaussianCurvatureOnUnitCube m φ K →
          HasDefiniteHessianOnUnitCube m φ →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ A 𝓣 f → HypersurfaceDecouplingBound 𝓣 f p p
              (C_dec * K ^ C_dim * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) := by
  obtain ⟨C_dim, hC_dim, h1⟩ := bourgainDemeter_definite_hypersurface_l2 hm
  refine ⟨C_dim, hC_dim, fun ε p M A hε hp2 hp_hi hM hA ↦ ?_⟩
  obtain ⟨C_dec, hC_dec, h2⟩ := h1 ε p M A hε hp2 hp_hi hM hA
  exact ⟨C_dec, hC_dec, fun K δ hK hδ0 hδ1 φ hφM hφK hdef 𝓣 h𝓣 f hf ↦
    (h2 K δ hK hδ0 hδ1 φ hφM hφK hdef 𝓣 h𝓣 f hf).lp_of_l2 hp2 (by positivity)⟩

/-- Scale-free $\ell^2(L^p)$ decoupling for the standard elliptic paraboloid
$\varphi_{\mathrm{std}}(x) = \frac{1}{2} \lVert x \rVert^2$ ($K = 1$) across
$2 \le p \le \frac{2(m + 2)}{m}$. -/
theorem bourgainDemeter_stdParaboloid_l2_decoupling {m : ℕ} (hm : 1 ≤ m)
    {ε p A : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ 𝓣 : Finset (EuclideanSpace ℝ (Fin m)), IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 →
        ∀ f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          IsHypersurfaceDecouplingSupported (hypersurfaceStdParaboloid m) δ A 𝓣 f →
          HypersurfaceDecouplingBound 𝓣 f p 2 (C_dec * δ ^ (-ε)) := by
  obtain ⟨C_dim, _, h1⟩ := bourgainDemeter_definite_hypersurface_l2 hm
  obtain ⟨C_dec, hC_dec, h2⟩ := h1 ε p ((m : ℝ) + 1) A hε hp2 hp_hi (by positivity) hA
  exact ⟨C_dec, hC_dec, fun δ hδ0 hδ1 𝓣 h𝓣 f hf ↦ by
    simpa [Real.one_rpow] using h2 1 δ le_rfl hδ0 hδ1
      (hypersurfaceStdParaboloid m) (hasBoundedC3NormOnUnitCube_stdParaboloid m)
      (hasNonzeroGaussianCurvatureOnUnitCube_stdParaboloid m)
      (hasDefiniteHessianOnUnitCube_stdParaboloid m) 𝓣 h𝓣 f hf⟩

/-- Scale-free $\ell^p(L^p)$ decoupling for the two-dimensional hyperbolic paraboloid
$\varphi_{\mathrm{hyp}}(x_0, x_1) = x_0 x_1$ ($K = 1$) across $2 \le p \le 4$. Note that by
`not_hasDefiniteHessianOnUnitCube_hyperbolicParaboloid`, the definite-Hessian $\ell^2(L^p)$
theorem does not apply to $\varphi_{\mathrm{hyp}}$. -/
theorem bourgainDemeter_hyperbolicParaboloid_lp_decoupling {ε p A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ 𝓣 : Finset (EuclideanSpace ℝ (Fin 2)), IsHypersurfaceCubeTiling 2 (Real.sqrt δ) 𝓣 →
        ∀ f : EuclideanSpace ℝ (Fin 2) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
          IsHypersurfaceDecouplingSupported hypersurfaceHyperbolicParaboloid δ A 𝓣 f →
          HypersurfaceDecouplingBound 𝓣 f p p
            (C_dec * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) := by
  obtain ⟨C_dim, _, h1⟩ := bourgainDemeter_nondegenerate_hypersurface_lp (m := 2) (by decide)
  have hp_hi : p ≤ 2 * (((2 : ℕ) : ℝ) + 2) / ((2 : ℕ) : ℝ) := by norm_num; linarith
  obtain ⟨C_dec, hC_dec, h2⟩ := h1 ε p 2 A hε hp2 hp_hi zero_le_two hA
  exact ⟨C_dec, hC_dec, fun δ hδ0 hδ1 𝓣 h𝓣 f hf ↦ by
    simpa [Real.one_rpow] using h2 1 δ le_rfl hδ0 hδ1
      hypersurfaceHyperbolicParaboloid hasBoundedC3NormOnUnitCube_hyperbolicParaboloid
      hasNonzeroGaussianCurvatureOnUnitCube_hyperbolicParaboloid 𝓣 h𝓣 f hf⟩

/-- One-dimensional $\ell^2(L^p(\mathbb{R}^2))$ decoupling for the standard quadratic parabola
$t \mapsto \frac{1}{2} t^2$ across $2 \le p \le 6$. -/
theorem bourgainDemeter_quadraticCurve_l2_decoupling {ε p A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ 𝓣 : Finset (EuclideanSpace ℝ (Fin 1)), IsHypersurfaceCubeTiling 1 (Real.sqrt δ) 𝓣 →
        ∀ f : EuclideanSpace ℝ (Fin 1) → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
          IsHypersurfaceDecouplingSupported (fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2) δ A 𝓣 f →
          HypersurfaceDecouplingBound 𝓣 f p 2 (C_dec * δ ^ (-ε)) := by
  obtain ⟨C_dec, hC_dec, h2⟩ :=
    bourgainDemeter_curve_c2_l2_decoupling hε hp2 hp6 zero_le_one zero_lt_one hA
  exact ⟨C_dec, hC_dec, fun δ hδ0 hδ1 𝓣 h𝓣 f hf ↦
    h2 δ hδ0 hδ1 (fun t ↦ (1 / 2 : ℝ) * t ^ 2) isNonvanishingC2CurveOnUnitInterval_half_sq
      𝓣 h𝓣 f hf⟩

/-- Critical-exponent ($p = 6$) $\ell^2(L^6(\mathbb{R}^2))$ decoupling for the standard quadratic
parabola $t \mapsto \frac{1}{2} t^2$. -/
theorem bourgainDemeter_quadraticCurve_l2_decoupling_six {ε A : ℝ}
    (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ 𝓣 : Finset (EuclideanSpace ℝ (Fin 1)), IsHypersurfaceCubeTiling 1 (Real.sqrt δ) 𝓣 →
        ∀ f : EuclideanSpace ℝ (Fin 1) → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
          IsHypersurfaceDecouplingSupported (fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2) δ A 𝓣 f →
          HypersurfaceDecouplingBound 𝓣 f 6 2 (C_dec * δ ^ (-ε)) :=
  bourgainDemeter_quadraticCurve_l2_decoupling hε (by norm_num) le_rfl hA

end BourgainDemeterCurvedHypersurface

end MeasureTheory
