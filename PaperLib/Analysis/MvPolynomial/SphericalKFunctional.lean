module

public import PaperLib.Analysis.MvPolynomial.SphericalJackson
public import PaperLib.Analysis.MvPolynomial.SphericalPoincare
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spherical Peetre $K$-Functional and Ditzian's Equivalence Theorem

On the Euclidean unit sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`3 ≤ n`) with surface
measure `volume.toSphere` (`σₛ n`) and $L^p(\mathbb{S}^{n-1})$ (`1 ≤ p ≤ ∞`), we define the
**spherical Peetre $K$-functional** $K_{2r}(f, t^{2r})_p$ (`spherePeetreKFunctional`) over the
spherical Sobolev submodule $W_p^{2r}(\mathbb{S}^{n-1})$ (`sphereSobolevSubmodule`) and establish
Ditzian's equivalence theorem with the spherical modulus of smoothness $\omega^{2r}(f, t)_p$
(`sphericalModulusOfSmoothness`) for **all** $r \ge 1$, $n \ge 3$, and $1 \le p \le \infty$:

1. **Canonical Peetre $K$-functional API** (`spherePeetreKFunctional`):
   $$K_{2r}(f, t^{2r})_p = \inf \bigl\{ \|f - g\|_p + t^{2r} \|h\|_p \mid
     \mathrm{HasWeakSphereLaplaceBeltrami}\ n\ p\ hn\ r\ g\ h \bigr\}$$
   for $t \ge 0$ (totalized to $0$ for $t < 0$), with `spherePeetreKFunctional_def`,
   `spherePeetreKFunctional_nonneg`, `spherePeetreKFunctional_zero`,
   `spherePeetreKFunctional_of_neg`, `spherePeetreKFunctional_le_of_hasWeak`,
   `le_spherePeetreKFunctional_iff`, `spherePeetreKFunctional_le_norm`,
   `spherePeetreKFunctional_mono`, `spherePeetreKFunctional_add_le`,
   `spherePeetreKFunctional_smul`, `spherePeetreKFunctional_mul_le_max`, and vanishing on
   constants (`spherePeetreKFunctional_of_mem_sphereConstLpSubmodule`).
2. **Direct Jackson–Peetre inequality**
   (`sphericalModulusOfSmoothness_le_mul_spherePeetreKFunctional`):
   for every `3 ≤ n`, `1 ≤ p ≤ ∞`, `r : ℕ`, `t ∈ [0, π]`, and `f : Lp ℝ p (σₛ n)`,
   $$\omega^{2r}(f, t)_p \le 2^r K_{2r}(f, t^{2r})_p.$$
3. **Iterated spherical Bernstein–Voronovskaya reverse difference bound**
   (`norm_weakSphereLaplaceBeltrami_le_mul_sphericalDiffOp`): for every `3 ≤ n` and `1 ≤ r`,
   using the Voronovskaya–Taylor two-term expansion (`SphericalPoincare`) and Pawelke's
   spherical Bernstein inequality (`SphericalBernstein`), any polynomial $P \in \Pi_d^n$ satisfies
   $\|\widetilde{\Delta}^r P\|_p \le C_{n,r} d^{2r} \|\Delta_\theta^r P\|_p$ at scale
   $\theta \asymp 1 / d$.
4. **Ditzian's converse theorem** (`spherePeetreKFunctional_le_mul_sphericalModulusOfSmoothness`
   and `spherePeetreKFunctional_one_le_mul_sphericalModulusOfSmoothness`):
   combining Ditzian–Jackson approximation (`SphericalJackson`) with the iterated
   Bernstein–Voronovskaya realization bound on $g = V_N f \in \Pi_{2N}^n$ yields, for every
   `3 ≤ n` and `1 ≤ r`, a constant `C > 0` depending only on `(n, r)` such that for every
   `1 ≤ p ≤ ∞`, `t ∈ (0, π]`, and `f : Lp ℝ p (σₛ n)`,
   $$K_{2r}(f, t^{2r})_p \le C \, \omega^{2r}(f, t)_p.$$
5. **Modulus scaling inequality** (`sphericalModulusOfSmoothness_mul_le_max`):
   for every `3 ≤ n` and `1 ≤ r`, there exists `C > 0` depending only on `(n, r)` such that for
   every `1 ≤ p ≤ ∞`, `0 < t`, `0 < λ` with `λ * t ≤ π` and `t ≤ π`, and `f : Lp ℝ p (σₛ n)`,
   $$\omega^{2r}(f, \lambda t)_p \le C \max(1, \lambda^{2r}) \omega^{2r}(f, t)_p.$$
6. **Non-vacuity witnesses**: positive lower bound on `firstCoordHarmonic` and exact vanishing
   on `sphereConstLpSubmodule`.

## Main declarations

* `MvPolynomial.spherePeetreKFunctional`, `MvPolynomial.spherePeetreKFunctional_def`,
  `MvPolynomial.spherePeetreKFunctional_of_neg`, `MvPolynomial.spherePeetreKFunctional_nonneg`,
  `MvPolynomial.spherePeetreKFunctional_le_of_hasWeak`,
  `MvPolynomial.le_spherePeetreKFunctional_iff`,
  `MvPolynomial.spherePeetreKFunctional_le_norm`,
  `MvPolynomial.spherePeetreKFunctional_zero`,
  `MvPolynomial.spherePeetreKFunctional_mono`,
  `MvPolynomial.spherePeetreKFunctional_add_le`,
  `MvPolynomial.spherePeetreKFunctional_smul`,
  `MvPolynomial.spherePeetreKFunctional_mul_le_max`,
  `MvPolynomial.spherePeetreKFunctional_of_mem_sphereConstLpSubmodule`.
* `MvPolynomial.sphericalModulusOfSmoothness_le_mul_spherePeetreKFunctional`,
  `MvPolynomial.spherePeetreKFunctional_le_mul_sphericalModulusOfSmoothness`,
  `MvPolynomial.spherePeetreKFunctional_one_le_mul_sphericalModulusOfSmoothness`,
  `MvPolynomial.sphericalModulusOfSmoothness_mul_le_max`,
  `MvPolynomial.spherePeetreKFunctional_firstCoordHarmonic_pos`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability Filter
open scoped ENNReal Nat RealInnerProductSpace Topology

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Section 1: Spherical Peetre $K$-functional and basic API -/

section PeetreKFunctional

/-- Canonical spherical Peetre $K$-functional of order $2r$ on $L^p(\mathbb{S}^{n-1})$
(`3 ≤ n`, `1 ≤ p ≤ ∞`):
$$K_{2r}(f, t^{2r})_p = \inf \bigl\{ \|f - g\|_p + t^{2r} \|h\|_p \mid
  \mathrm{HasWeakSphereLaplaceBeltrami}\ n\ p\ hn\ r\ g\ h \bigr\}$$
for `0 ≤ t`, totalized to `0` for `t < 0`. -/
def spherePeetreKFunctional (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) (t : ℝ) : ℝ :=
  if 0 ≤ t then
    sInf {v : ℝ | ∃ g h : Lp ℝ p (σₛ n), HasWeakSphereLaplaceBeltrami n p hn r g h ∧
      v = ‖f - g‖ + t ^ (2 * r) * ‖h‖}
  else 0

/-- Definitional unfolding of `MvPolynomial.spherePeetreKFunctional`. -/
theorem spherePeetreKFunctional_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) (t : ℝ) :
    spherePeetreKFunctional n p hn r f t =
      if 0 ≤ t then
        sInf {v : ℝ | ∃ g h : Lp ℝ p (σₛ n), HasWeakSphereLaplaceBeltrami n p hn r g h ∧
          v = ‖f - g‖ + t ^ (2 * r) * ‖h‖}
      else 0 := rfl

/-- At `t < 0`, `spherePeetreKFunctional n p hn r f t = 0`. -/
@[simp] theorem spherePeetreKFunctional_of_neg {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (f : Lp ℝ p (σₛ n)) {t : ℝ} (ht : t < 0) :
    spherePeetreKFunctional n p hn r f t = 0 := by
  rw [spherePeetreKFunctional_def, ite_eq_right (not_le.mpr ht)]

private lemma peetreSet_nonempty {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) (t : ℝ) :
    {v : ℝ | ∃ g h : Lp ℝ p (σₛ n), HasWeakSphereLaplaceBeltrami n p hn r g h ∧
      v = ‖f - g‖ + t ^ (2 * r) * ‖h‖}.Nonempty :=
  ⟨‖f - 0‖ + t ^ (2 * r) * ‖(0 : Lp ℝ p (σₛ n))‖,
    0, 0, HasWeakSphereLaplaceBeltrami.zero hn r, rfl⟩

private lemma peetreSet_bddBelow {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow {v : ℝ | ∃ g h : Lp ℝ p (σₛ n), HasWeakSphereLaplaceBeltrami n p hn r g h ∧
      v = ‖f - g‖ + t ^ (2 * r) * ‖h‖} :=
  ⟨0, by
    rintro _ ⟨g, h, _, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg ht _) (norm_nonneg _))⟩

/-- Nonnegativity `0 ≤ spherePeetreKFunctional n p hn r f t`. -/
theorem spherePeetreKFunctional_nonneg {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) (t : ℝ) :
    0 ≤ spherePeetreKFunctional n p hn r f t := by
  by_cases ht : 0 ≤ t
  · rw [spherePeetreKFunctional_def, ite_eq_left ht]
    refine le_csInf (peetreSet_nonempty hn r f t) ?_
    rintro _ ⟨g, h, _, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg ht _) (norm_nonneg _))
  · rw [spherePeetreKFunctional_of_neg hn r f (lt_of_not_ge ht)]

/-- Upper bound from any Sobolev approximant `g` with weak $r$-th Laplacian `h`. -/
theorem spherePeetreKFunctional_le_of_hasWeak {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (f : Lp ℝ p (σₛ n)) {t : ℝ} (ht : 0 ≤ t) {g h : Lp ℝ p (σₛ n)}
    (hgh : HasWeakSphereLaplaceBeltrami n p hn r g h) :
    spherePeetreKFunctional n p hn r f t ≤ ‖f - g‖ + t ^ (2 * r) * ‖h‖ := by
  rw [spherePeetreKFunctional_def, ite_eq_left ht]
  exact csInf_le (peetreSet_bddBelow hn r f ht) ⟨g, h, hgh, rfl⟩

/-- Greatest-lower-bound characterization of `spherePeetreKFunctional` for `0 ≤ t`. -/
theorem le_spherePeetreKFunctional_iff {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) {t : ℝ} (ht : 0 ≤ t) (M : ℝ) :
    M ≤ spherePeetreKFunctional n p hn r f t ↔
      ∀ g h : Lp ℝ p (σₛ n), HasWeakSphereLaplaceBeltrami n p hn r g h →
        M ≤ ‖f - g‖ + t ^ (2 * r) * ‖h‖ := by
  rw [spherePeetreKFunctional_def, ite_eq_left ht,
    le_csInf_iff (peetreSet_bddBelow hn r f ht) (peetreSet_nonempty hn r f t)]
  constructor
  · exact fun hM g h hgh ↦ hM _ ⟨g, h, hgh, rfl⟩
  · rintro hM _ ⟨g, h, hgh, rfl⟩; exact hM g h hgh

/-- Upper bound from `sphereSobolevSubmodule` and `weakSphereLaplaceBeltramiLinearMap`. -/
theorem spherePeetreKFunctional_le_of_mem_sobolev {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (f : Lp ℝ p (σₛ n)) {t : ℝ} (ht : 0 ≤ t) (g : sphereSobolevSubmodule n p hn r) :
    spherePeetreKFunctional n p hn r f t ≤
      ‖f - g.1‖ + t ^ (2 * r) * ‖weakSphereLaplaceBeltramiLinearMap n p hn r g‖ :=
  spherePeetreKFunctional_le_of_hasWeak hn r f ht
    (hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap hn r g)

/-- Norm upper bound `K_{2r}(f, t^{2r})_p ≤ ‖f‖`. -/
theorem spherePeetreKFunctional_le_norm {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) (t : ℝ) :
    spherePeetreKFunctional n p hn r f t ≤ ‖f‖ := by
  by_cases ht : 0 ≤ t
  · simpa using spherePeetreKFunctional_le_of_hasWeak hn r f ht
      (HasWeakSphereLaplaceBeltrami.zero hn r)
  · rw [spherePeetreKFunctional_of_neg hn r f (lt_of_not_ge ht)]
    exact norm_nonneg f

/-- Vanishing on the zero function: `K_{2r}(0, t^{2r})_p = 0`. -/
@[simp] theorem spherePeetreKFunctional_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (t : ℝ) :
    spherePeetreKFunctional n p hn r 0 t = 0 :=
  le_antisymm ((spherePeetreKFunctional_le_norm hn r 0 t).trans_eq norm_zero)
    (spherePeetreKFunctional_nonneg hn r 0 t)

/-- Monotonicity in `t` on `[0, ∞)`: if `0 ≤ t₁ ≤ t₂`, then
`K_{2r}(f, t₁^{2r})_p ≤ K_{2r}(f, t₂^{2r})_p`. -/
theorem spherePeetreKFunctional_mono {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    spherePeetreKFunctional n p hn r f t₁ ≤ spherePeetreKFunctional n p hn r f t₂ := by
  rw [le_spherePeetreKFunctional_iff hn r f (ht₁.trans ht₁₂)]
  intro g h hgh
  refine (spherePeetreKFunctional_le_of_hasWeak hn r f ht₁ hgh).trans ?_
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₁ ht₁₂ (2 * r)) (norm_nonneg h)) _

/-- Subadditivity `K_{2r}(f₁ + f₂, t^{2r})_p ≤ K_{2r}(f₁, t^{2r})_p + K_{2r}(f₂, t^{2r})_p`. -/
theorem spherePeetreKFunctional_add_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f₁ f₂ : Lp ℝ p (σₛ n)) (t : ℝ) :
    spherePeetreKFunctional n p hn r (f₁ + f₂) t ≤
      spherePeetreKFunctional n p hn r f₁ t + spherePeetreKFunctional n p hn r f₂ t := by
  by_cases ht : 0 ≤ t
  · have h1 : ∀ g₁ h₁ : Lp ℝ p (σₛ n), HasWeakSphereLaplaceBeltrami n p hn r g₁ h₁ →
        spherePeetreKFunctional n p hn r (f₁ + f₂) t - (‖f₁ - g₁‖ + t ^ (2 * r) * ‖h₁‖) ≤
          spherePeetreKFunctional n p hn r f₂ t := by
      intro g₁ h₁ hgh₁
      rw [le_spherePeetreKFunctional_iff hn r f₂ ht]
      intro g₂ h₂ hgh₂
      have hstep := spherePeetreKFunctional_le_of_hasWeak hn r (f₁ + f₂) ht (hgh₁.add hgh₂)
      have hsub : ‖(f₁ + f₂) - (g₁ + g₂)‖ ≤ ‖f₁ - g₁‖ + ‖f₂ - g₂‖ := by
        rw [show (f₁ + f₂) - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) by abel]
        exact norm_add_le _ _
      have hlap : t ^ (2 * r) * ‖h₁ + h₂‖ ≤ t ^ (2 * r) * ‖h₁‖ + t ^ (2 * r) * ‖h₂‖ := by
        calc t ^ (2 * r) * ‖h₁ + h₂‖
            ≤ t ^ (2 * r) * (‖h₁‖ + ‖h₂‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg ht _)
          _ = t ^ (2 * r) * ‖h₁‖ + t ^ (2 * r) * ‖h₂‖ := mul_add _ _ _
      linarith
    have h2 : spherePeetreKFunctional n p hn r (f₁ + f₂) t -
        spherePeetreKFunctional n p hn r f₂ t ≤ spherePeetreKFunctional n p hn r f₁ t := by
      rw [le_spherePeetreKFunctional_iff hn r f₁ ht]
      intro g₁ h₁ hgh₁
      linarith [h1 g₁ h₁ hgh₁]
    linarith
  · simp [spherePeetreKFunctional_of_neg hn r _ (lt_of_not_ge ht)]

/-- Absolute homogeneity `K_{2r}(c • f, t^{2r})_p = |c| * K_{2r}(f, t^{2r})_p`. -/
theorem spherePeetreKFunctional_smul {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (c : ℝ) (f : Lp ℝ p (σₛ n)) (t : ℝ) :
    spherePeetreKFunctional n p hn r (c • f) t =
      |c| * spherePeetreKFunctional n p hn r f t := by
  by_cases ht : 0 ≤ t
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hle : ∀ (a : ℝ) (u : Lp ℝ p (σₛ n)),
          spherePeetreKFunctional n p hn r (a • u) t ≤
            |a| * spherePeetreKFunctional n p hn r u t := fun a u ↦ by
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        · have habs : 0 < |a| := abs_pos.mpr ha
          rw [← div_le_iff₀' habs, le_spherePeetreKFunctional_iff hn r u ht]
          intro g h hgh
          rw [div_le_iff₀' habs]
          have hstep := spherePeetreKFunctional_le_of_hasWeak hn r (a • u) ht (hgh.smul a)
          have hsub : ‖a • u - a • g‖ = |a| * ‖u - g‖ := by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          have hlap : ‖a • h‖ = |a| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
          refine hstep.trans_eq ?_
          rw [hsub, hlap]; ring
      refine le_antisymm (hle c f) ?_
      have hinv := hle c⁻¹ (c • f)
      rw [inv_smul_smul₀ hc, abs_inv] at hinv
      calc |c| * spherePeetreKFunctional n p hn r f t
          ≤ |c| * (|c|⁻¹ * spherePeetreKFunctional n p hn r (c • f) t) :=
            mul_le_mul_of_nonneg_left hinv (abs_nonneg c)
        _ = spherePeetreKFunctional n p hn r (c • f) t := by
            rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]
  · simp [spherePeetreKFunctional_of_neg hn r _ (lt_of_not_ge ht)]

/-- Scaling inequality for `spherePeetreKFunctional`: for `0 ≤ t` and `0 ≤ lam`,
`K_{2r}(f, (lam * t)^{2r})_p ≤ max 1 (lam ^ (2 * r)) * K_{2r}(f, t^{2r})_p`. -/
theorem spherePeetreKFunctional_mul_le_max {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    spherePeetreKFunctional n p hn r f (lam * t) ≤
      max 1 (lam ^ (2 * r)) * spherePeetreKFunctional n p hn r f t := by
  have hm_pos : 0 < max (1 : ℝ) (lam ^ (2 * r)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [← div_le_iff₀' hm_pos, le_spherePeetreKFunctional_iff hn r f ht]
  intro g h hgh
  rw [div_le_iff₀' hm_pos]
  have hstep := spherePeetreKFunctional_le_of_hasWeak hn r f (mul_nonneg hlam ht) hgh
  have h1 : ‖f - g‖ ≤ max (1 : ℝ) (lam ^ (2 * r)) * ‖f - g‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  have h2 : (lam * t) ^ (2 * r) * ‖h‖ ≤ max (1 : ℝ) (lam ^ (2 * r)) * (t ^ (2 * r) * ‖h‖) := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (pow_nonneg ht _) (norm_nonneg h))
  linarith

/-- Vanishing of `spherePeetreKFunctional` on constant functions for `1 ≤ r`. -/
theorem spherePeetreKFunctional_of_mem_sphereConstLpSubmodule {n r : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) (hr : 1 ≤ r) {f : Lp ℝ p (σₛ n)}
    (hf : f ∈ sphereConstLpSubmodule n p) (t : ℝ) :
    spherePeetreKFunctional n p hn r f t = 0 := by
  by_cases ht : 0 ≤ t
  · refine le_antisymm ?_ (spherePeetreKFunctional_nonneg hn r f t)
    have h0 := spherePeetreKFunctional_le_of_hasWeak hn r f ht
      (HasWeakSphereLaplaceBeltrami.const hn hr hf)
    simpa using h0
  · exact spherePeetreKFunctional_of_neg hn r f (lt_of_not_ge ht)

end PeetreKFunctional

/-! ### Section 2: Direct inequality $\omega^{2r}(f, t)_p \le 2^r K_{2r}(f, t^{2r})_p$ -/

section DirectInequality

/-- **Direct Jackson–Peetre inequality** (`3 ≤ n`, `1 ≤ p ≤ ∞`, `r : ℕ`, `0 ≤ t ≤ π`):
$$\omega^{2r}(f, t)_p \le 2^r K_{2r}(f, t^{2r})_p.$$ -/
theorem sphericalModulusOfSmoothness_le_mul_spherePeetreKFunctional {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) (f : Lp ℝ p (σₛ n)) {t : ℝ} (ht0 : 0 ≤ t)
    (htpi : t ≤ Real.pi) :
    sphericalModulusOfSmoothness n p hn r f t ≤
      (2 : ℝ) ^ r * spherePeetreKFunctional n p hn r f t := by
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [← div_le_iff₀' h2r_pos, le_spherePeetreKFunctional_iff hn r f ht0]
  intro g h hgh
  rw [div_le_iff₀' h2r_pos]
  rw [sphericalModulusOfSmoothness_le_iff hn r f t (by positivity)]
  intro θ hθ
  have hsplit : sphericalDiffOp n p hn r θ f =
      sphericalDiffOp n p hn r θ (f - g) + sphericalDiffOp n p hn r θ g := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  have h1 : ‖sphericalDiffOp n p hn r θ (f - g)‖ ≤ (2 : ℝ) ^ r * ‖f - g‖ :=
    norm_sphericalDiffOp_le hn r θ (f - g)
  have h2 : ‖sphericalDiffOp n p hn r θ g‖ ≤ (2 : ℝ) ^ r * (t ^ (2 * r) * ‖h‖) := by
    have hθpi : θ ≤ Real.pi := hθ.2.trans htpi
    calc ‖sphericalDiffOp n p hn r θ g‖
        ≤ (2 * θ ^ 2) ^ r * ‖h‖ :=
          norm_sphericalDiffOp_le_of_hasWeakSphereLaplaceBeltrami hθ.1.le hθpi hgh
      _ = (2 : ℝ) ^ r * ((θ ^ 2) ^ r * ‖h‖) := by rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ) ^ r * ((t ^ 2) ^ r * ‖h‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (sq_nonneg θ) (pow_le_pow_left₀ hθ.1.le hθ.2 2) r)
              (norm_nonneg h))
            (by positivity)
      _ = (2 : ℝ) ^ r * (t ^ (2 * r) * ‖h‖) := by rw [← pow_mul]
  calc ‖sphericalDiffOp n p hn r θ (f - g) + sphericalDiffOp n p hn r θ g‖
      ≤ ‖sphericalDiffOp n p hn r θ (f - g)‖ + ‖sphericalDiffOp n p hn r θ g‖ := norm_add_le _ _
    _ ≤ (2 : ℝ) ^ r * ‖f - g‖ + (2 : ℝ) ^ r * (t ^ (2 * r) * ‖h‖) := add_le_add h1 h2
    _ = (2 : ℝ) ^ r * (‖f - g‖ + t ^ (2 * r) * ‖h‖) := (mul_add _ _ _).symm

end DirectInequality

/-! ### Section 3: Iterated Bernstein–Voronovskaya reverse difference bound -/

section Realization

private lemma sphericalDiffOp_mem_spherePolyLpSubmodule {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (r : ℕ) (θ : ℝ) {P : Lp ℝ p (σₛ n)} (hP : P ∈ spherePolyLpSubmodule n p d) :
    sphericalDiffOp n p hn r θ P ∈ spherePolyLpSubmodule n p d := by
  rw [mem_spherePolyLpSubmodule_iff hn] at hP ⊢
  intro j hj
  rw [zonalProjectionLp_sphericalDiffOp, hP j hj, smul_zero]

private lemma hasWeakSphereLaplaceBeltrami_sphericalDiffOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hn : 3 ≤ n} {r s : ℕ} (θ : ℝ) {f g : Lp ℝ p (σₛ n)}
    (h : HasWeakSphereLaplaceBeltrami n p hn r f g) :
    HasWeakSphereLaplaceBeltrami n p hn r
      (sphericalDiffOp n p hn s θ f) (sphericalDiffOp n p hn s θ g) := fun j ↦ by
  rw [zonalProjectionLp_sphericalDiffOp, zonalProjectionLp_sphericalDiffOp, h j, smul_comm]

/-- **Single-step Bernstein–Voronovskaya reverse difference bound** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
for any `d ≥ 1`, `P ∈ Π_d^n`, and `0 < θ ≤ π / 2` satisfying
`θ ^ 2 * sphereBernsteinConst n * d ^ 2 ≤ 1`,
`‖Δ̃ P‖_p ≤ (4 * (n - 1) / θ ^ 2) * ‖Δ_θ P‖_p`. -/
private lemma norm_weakSphereLaplaceBeltrami_one_le_mul_sphericalDiffOp {n d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ Real.pi / 2)
    (hsmall : θ ^ 2 * sphereBernsteinConst n * (d : ℝ) ^ 2 ≤ 1)
    {P : Lp ℝ p (σₛ n)} (hP : P ∈ spherePolyLpSubmodule n p d) :
    ‖weakSphereLaplaceBeltramiLinearMap n p hn 1
        ⟨P, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hP⟩‖ ≤
      (4 * ((n : ℝ) - 1) / θ ^ 2) * ‖sphericalDiffOp n p hn 1 θ P‖ := by
  set h₁ : Lp ℝ p (σₛ n) := weakSphereLaplaceBeltramiLinearMap n p hn 1
    ⟨P, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hP⟩
  have hh₁_mem : h₁ ∈ spherePolyLpSubmodule n p d :=
    weakSphereLaplaceBeltramiLinearMap_mem_spherePolyLpSubmodule hn hP
  set h₂ : Lp ℝ p (σₛ n) := weakSphereLaplaceBeltramiLinearMap n p hn 1
    ⟨h₁, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hh₁_mem⟩
  have hPh₁ : HasWeakSphereLaplaceBeltrami n p hn 1 P h₁ :=
    hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap hn 1 _
  have hh₁h₂ : HasWeakSphereLaplaceBeltrami n p hn 1 h₁ h₂ :=
    hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap hn 1 _
  have hG_pos : 0 < steklovMass n θ :=
    steklovMass_pos hn hθ0 (hθhalf.trans_lt (half_lt_self Real.pi_pos))
  have hG_ge : θ ^ 2 / (2 * ((n : ℝ) - 1)) ≤ steklovMass n θ := steklovMass_ge hn hθ0 hθhalf
  have hG_le : steklovMass n θ ≤ θ ^ 2 / 2 := steklovMass_le hθ0 hθhalf
  have hbern : ‖h₂‖ ≤ sphereBernsteinConst n * (d : ℝ) ^ 2 * ‖h₁‖ :=
    norm_weakSphereLaplaceBeltrami_le hn hh₁_mem
  have hvt := norm_sphericalTranslationLp_sub_self_sub_steklovMass_smul_le hθ0 hθhalf hPh₁ hh₁h₂
  have htri : steklovMass n θ * ‖h₁‖ ≤
      ‖sphericalDiffOp n p hn 1 θ P‖ + (steklovMass n θ) ^ 2 * ‖h₂‖ := by
    have hEq : (steklovMass n θ) • h₁ =
        sphericalDiffOp n p hn 1 θ P -
          (sphericalTranslationLp n p hn θ P - P - (steklovMass n θ) • h₁) := by
      rw [sphericalDiffOp_one, sub_apply, ContinuousLinearMap.id_apply]; abel
    have hnorm : steklovMass n θ * ‖h₁‖ = ‖(steklovMass n θ) • h₁‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hG_pos]
    rw [hnorm, hEq]
    exact (norm_sub_le _ _).trans (add_le_add_right hvt _)
  have hrem : (steklovMass n θ) ^ 2 * ‖h₂‖ ≤ (1 / 2 : ℝ) * (steklovMass n θ * ‖h₁‖) := by
    have hG_bern : steklovMass n θ * (sphereBernsteinConst n * (d : ℝ) ^ 2) ≤ 1 / 2 := by
      have h1 : steklovMass n θ * (sphereBernsteinConst n * (d : ℝ) ^ 2) ≤
          (θ ^ 2 / 2) * (sphereBernsteinConst n * (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hG_le
          (mul_nonneg (sphereBernsteinConst_pos (by omega)).le (sq_nonneg _))
      linarith
    calc (steklovMass n θ) ^ 2 * ‖h₂‖
        ≤ (steklovMass n θ) ^ 2 * (sphereBernsteinConst n * (d : ℝ) ^ 2 * ‖h₁‖) :=
          mul_le_mul_of_nonneg_left hbern (sq_nonneg _)
      _ = (steklovMass n θ * (sphereBernsteinConst n * (d : ℝ) ^ 2)) *
            (steklovMass n θ * ‖h₁‖) := by ring
      _ ≤ (1 / 2 : ℝ) * (steklovMass n θ * ‖h₁‖) :=
          mul_le_mul_of_nonneg_right hG_bern (mul_nonneg hG_pos.le (norm_nonneg h₁))
  have hhalf : steklovMass n θ * ‖h₁‖ ≤ 2 * ‖sphericalDiffOp n p hn 1 θ P‖ := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlow : (θ ^ 2 / (2 * ((n : ℝ) - 1))) * ‖h₁‖ ≤ 2 * ‖sphericalDiffOp n p hn 1 θ P‖ :=
    (mul_le_mul_of_nonneg_right hG_ge (norm_nonneg h₁)).trans hhalf
  have hmul : θ ^ 2 * ‖h₁‖ ≤ 4 * ((n : ℝ) - 1) * ‖sphericalDiffOp n p hn 1 θ P‖ := by
    have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) - 1))
    have hlhs : 2 * ((n : ℝ) - 1) * (θ ^ 2 / (2 * ((n : ℝ) - 1)) * ‖h₁‖) = θ ^ 2 * ‖h₁‖ := by
      field_simp [hn1.ne']
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hθ0)]
  linarith

/-- **Iterated Bernstein–Voronovskaya reverse difference bound** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
for any `r : ℕ`, `d : ℕ`, `P ∈ Π_d^n`, and `0 < θ ≤ π / 2` with
`θ ^ 2 * sphereBernsteinConst n * d ^ 2 ≤ 1`,
$$\|\widetilde{\Delta}^r P\|_p \le
  \left(\frac{4(n - 1)}{\theta^2}\right)^r \|\Delta_\theta^r P\|_p.$$ -/
theorem norm_weakSphereLaplaceBeltrami_le_mul_sphericalDiffOp {n d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ Real.pi / 2)
    (hsmall : θ ^ 2 * sphereBernsteinConst n * (d : ℝ) ^ 2 ≤ 1)
    {P : Lp ℝ p (σₛ n)} (hP : P ∈ spherePolyLpSubmodule n p d) :
    ‖weakSphereLaplaceBeltramiLinearMap n p hn r
        ⟨P, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d r hP⟩‖ ≤
      (4 * ((n : ℝ) - 1) / θ ^ 2) ^ r * ‖sphericalDiffOp n p hn r θ P‖ := by
  induction r generalizing P with
  | zero =>
    rw [weakSphereLaplaceBeltramiLinearMap_zero_order, pow_zero, one_mul, sphericalDiffOp_zero,
      ContinuousLinearMap.id_apply]
  | succ k ih =>
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    set g : Lp ℝ p (σₛ n) := weakSphereLaplaceBeltramiLinearMap n p hn k
      ⟨P, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d k hP⟩
    have hg_mem : g ∈ spherePolyLpSubmodule n p d :=
      weakSphereLaplaceBeltramiLinearMap_mem_spherePolyLpSubmodule hn hP
    have hPg : HasWeakSphereLaplaceBeltrami n p hn k P g :=
      hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap hn k _
    have hstep_eq : weakSphereLaplaceBeltramiLinearMap n p hn (k + 1)
        ⟨P, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d (k + 1) hP⟩ =
        weakSphereLaplaceBeltramiLinearMap n p hn 1
          ⟨g, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hg_mem⟩ :=
      weakSphereLaplaceBeltramiLinearMap_eq_of_hasWeak
        (hPg.comp (hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap hn 1 _))
    have hdiff_mem : sphericalDiffOp n p hn 1 θ P ∈ spherePolyLpSubmodule n p d :=
      sphericalDiffOp_mem_spherePolyLpSubmodule hn 1 θ hP
    let P_diff : sphereSobolevSubmodule n p hn k :=
      ⟨sphericalDiffOp n p hn 1 θ P,
        spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d k hdiff_mem⟩
    have hcomm_eq : sphericalDiffOp n p hn 1 θ g =
        weakSphereLaplaceBeltramiLinearMap n p hn k P_diff :=
      (weakSphereLaplaceBeltramiLinearMap_eq_of_hasWeak (f := P_diff)
        (hasWeakSphereLaplaceBeltrami_sphericalDiffOp θ hPg)).symm
    have hdiff_succ : sphericalDiffOp n p hn k θ (sphericalDiffOp n p hn 1 θ P) =
        sphericalDiffOp n p hn (k + 1) θ P := by
      have hcomm : Commute (sphericalDiffOp n p hn k θ) (sphericalDiffOp n p hn 1 θ) := by
        rw [sphericalDiffOp_def, sphericalDiffOp_one]
        exact Commute.pow_left (Commute.refl _) k
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hcomm.eq,
        ContinuousLinearMap.mul_def, sphericalDiffOp_one, ← sphericalDiffOp_succ]
    rw [hstep_eq]
    calc ‖weakSphereLaplaceBeltramiLinearMap n p hn 1
            ⟨g, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hg_mem⟩‖
        ≤ (4 * ((n : ℝ) - 1) / θ ^ 2) * ‖sphericalDiffOp n p hn 1 θ g‖ :=
          norm_weakSphereLaplaceBeltrami_one_le_mul_sphericalDiffOp hn hθ0 hθhalf hsmall hg_mem
      _ = (4 * ((n : ℝ) - 1) / θ ^ 2) *
            ‖weakSphereLaplaceBeltramiLinearMap n p hn k P_diff‖ := by
          rw [hcomm_eq]
      _ ≤ (4 * ((n : ℝ) - 1) / θ ^ 2) *
            ((4 * ((n : ℝ) - 1) / θ ^ 2) ^ k *
              ‖sphericalDiffOp n p hn k θ (sphericalDiffOp n p hn 1 θ P)‖) :=
          mul_le_mul_of_nonneg_left (ih hdiff_mem) (by positivity)
      _ = (4 * ((n : ℝ) - 1) / θ ^ 2) ^ (k + 1) * ‖sphericalDiffOp n p hn (k + 1) θ P‖ := by
          rw [hdiff_succ, pow_succ']; ring

end Realization

/-! ### Section 4: Ditzian's converse theorem and modulus scaling inequality -/

section DitzianEquivalence

/-- **Ditzian's converse inequality for all orders `1 ≤ r`** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
for every `3 ≤ n` and `1 ≤ r`, there exists `C > 0` depending only on `(n, r)` such that for
every `1 ≤ p ≤ ∞`, `t ∈ (0, π]`, and `f : Lp ℝ p (σₛ n)`,
$$K_{2r}(f, t^{2r})_p \le C \, \omega^{2r}(f, t)_p.$$ -/
theorem spherePeetreKFunctional_le_mul_sphericalModulusOfSmoothness {n r : ℕ} (hn : 3 ≤ n)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ}, t ∈ Ioc (0 : ℝ) Real.pi →
      ∀ f : Lp ℝ p (σₛ n),
        spherePeetreKFunctional n p hn r f t ≤
          C * sphericalModulusOfSmoothness n p hn r f t := by
  obtain ⟨Λ, hΛ_pos, C_J, hCJ_pos, hJ⟩ := norm_sub_sphereDeLaValleePoussinLp_le hn hr
  obtain ⟨C_V, hCV_pos, hCV⟩ := exists_opNorm_sphereDeLaValleePoussinLp_le hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hB_pos : 0 < sphereBernsteinConst n := sphereBernsteinConst_pos (by omega)
  let c : ℝ := min (1 / 2) (1 / (2 * Real.sqrt (sphereBernsteinConst n)))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_sq_bern : (2 * c) ^ 2 * sphereBernsteinConst n ≤ 1 := by
    have hc_le : c ≤ 1 / (2 * Real.sqrt (sphereBernsteinConst n)) := min_le_right _ _
    have h2c : 2 * c ≤ 1 / Real.sqrt (sphereBernsteinConst n) := by
      have := mul_le_mul_of_nonneg_left hc_le zero_le_two
      refine this.trans_eq ?_
      field_simp [(Real.sqrt_pos.mpr hB_pos).ne']
    calc (2 * c) ^ 2 * sphereBernsteinConst n
        ≤ (1 / Real.sqrt (sphereBernsteinConst n)) ^ 2 * sphereBernsteinConst n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2c 2) hB_pos.le
      _ = 1 := by
          rw [div_pow, one_pow, Real.sq_sqrt hB_pos.le, one_div_mul_cancel hB_pos.ne']
  let Λ' : ℝ := max Λ (max 1 Real.pi)
  have hΛ'_pos : 0 < Λ' := lt_of_lt_of_le hΛ_pos (le_max_left _ _)
  let C_real : ℝ := (4 * ((n : ℝ) - 1) * (Λ' + Real.pi) ^ 2 / c ^ 2) ^ r * C_V
  refine ⟨C_J + C_real, by positivity, fun p _ t ht f ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  let N : ℕ := Nat.ceil (Λ' / t)
  have hN_ge_Λ' : Λ' / t ≤ (N : ℝ) := Nat.le_ceil _
  have hN_ge_Λ : Λ / t ≤ (N : ℝ) :=
    (div_le_div_of_nonneg_right (le_max_left _ _) ht_pos.le).trans hN_ge_Λ'
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by
    have hpi_le : t ≤ Λ' := ht.2.trans ((le_max_right 1 Real.pi).trans (le_max_right Λ _))
    exact ((one_le_div ht_pos).mpr hpi_le).trans hN_ge_Λ'
  have hN1 : 1 ≤ N := by exact_mod_cast hN1_real
  have hN_le : (N : ℝ) ≤ (Λ' + Real.pi) / t := by
    have hceil_lt : (N : ℝ) < Λ' / t + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ Real.pi / t := (one_le_div ht_pos).mpr ht.2
    have hadd : Λ' / t + Real.pi / t = (Λ' + Real.pi) / t := (add_div _ _ _).symm
    linarith
  set P : Lp ℝ p (σₛ n) := sphereDeLaValleePoussinLp n p hn N hN1 f
  have hP_mem : P ∈ spherePolyLpSubmodule n p (2 * N) :=
    sphereDeLaValleePoussinLp_mem_spherePolyLpSubmodule hn N hN1 f
  set h_P : Lp ℝ p (σₛ n) := weakSphereLaplaceBeltramiLinearMap n p hn r
    ⟨P, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn (2 * N) r hP_mem⟩
  have hPh : HasWeakSphereLaplaceBeltrami n p hn r P h_P :=
    hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap hn r _
  -- Step A: Ditzian–Jackson approximation bound `‖f - P‖ ≤ C_J * ω^{2r}(f, t)_p`
  have hA : ‖f - P‖ ≤ C_J * sphericalModulusOfSmoothness n p hn r f t :=
    hJ p N hN1 ht hN_ge_Λ f
  -- Step B: Realization bound `t^{2r} * ‖h_P‖ ≤ C_real * ω^{2r}(f, t)_p`
  set θ : ℝ := c / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < θ := div_pos hc_pos hN_pos
  have hθ_le_t : θ ≤ t := by
    have h1_le_Λ' : (1 : ℝ) ≤ Λ' := (le_max_left 1 Real.pi).trans (le_max_right Λ _)
    have h1_le_Nt : 1 ≤ (N : ℝ) * t := h1_le_Λ'.trans ((div_le_iff₀ ht_pos).mp hN_ge_Λ')
    rw [show θ = c / (N : ℝ) from rfl, div_le_iff₀ hN_pos]
    nlinarith
  have hθ_le_half_pi : θ ≤ Real.pi / 2 := by
    have hle : θ ≤ 1 / 2 := by
      rw [show θ = c / (N : ℝ) from rfl, div_le_iff₀ hN_pos]
      nlinarith
    have h1pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    linarith
  have hsmall : θ ^ 2 * sphereBernsteinConst n * ((2 * N : ℕ) : ℝ) ^ 2 ≤ 1 := by
    have heq : θ ^ 2 * sphereBernsteinConst n * ((2 * N : ℕ) : ℝ) ^ 2 =
        (2 * c) ^ 2 * sphereBernsteinConst n := by
      dsimp only [θ]; push_cast; field_simp [hN_pos.ne']
    rw [heq]; exact hc_sq_bern
  have hcomm_diff : sphericalDiffOp n p hn r θ P =
      sphereDeLaValleePoussinLp n p hn N hN1 (sphericalDiffOp n p hn r θ f) :=
    (DFunLike.congr_fun
      (commute_sphereDeLaValleePoussinLp_sphericalDiffOp hn N hN1 r θ).eq f).symm
  have hdiff_P : ‖sphericalDiffOp n p hn r θ P‖ ≤
      C_V * sphericalModulusOfSmoothness n p hn r f t := by
    rw [hcomm_diff]
    calc ‖sphereDeLaValleePoussinLp n p hn N hN1 (sphericalDiffOp n p hn r θ f)‖
        ≤ C_V * ‖sphericalDiffOp n p hn r θ f‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hCV p N hN1) (norm_nonneg _))
      _ ≤ C_V * sphericalModulusOfSmoothness n p hn r f t :=
          mul_le_mul_of_nonneg_left
            (le_sphericalModulusOfSmoothness hn r f ⟨hθ_pos, hθ_le_t⟩) hCV_pos.le
  have ht_div_θ : t ^ 2 / θ ^ 2 ≤ (Λ' + Real.pi) ^ 2 / c ^ 2 := by
    have hNt_le : (N : ℝ) * t ≤ Λ' + Real.pi := (le_div_iff₀ ht_pos).mp hN_le
    have heq : t ^ 2 / θ ^ 2 = ((N : ℝ) * t) ^ 2 / c ^ 2 := by
      dsimp only [θ]; field_simp [hN_pos.ne', hc_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hN_pos.le ht_pos.le) hNt_le 2) (sq_nonneg c)
  have hB : t ^ (2 * r) * ‖h_P‖ ≤ C_real * sphericalModulusOfSmoothness n p hn r f t := by
    have hrev := norm_weakSphereLaplaceBeltrami_le_mul_sphericalDiffOp hn r hθ_pos hθ_le_half_pi
      hsmall hP_mem
    calc t ^ (2 * r) * ‖h_P‖
        ≤ t ^ (2 * r) * ((4 * ((n : ℝ) - 1) / θ ^ 2) ^ r * ‖sphericalDiffOp n p hn r θ P‖) :=
          mul_le_mul_of_nonneg_left hrev (pow_nonneg ht_pos.le _)
      _ = (4 * ((n : ℝ) - 1) * (t ^ 2 / θ ^ 2)) ^ r * ‖sphericalDiffOp n p hn r θ P‖ := by
          rw [pow_mul, ← mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ (4 * ((n : ℝ) - 1) * ((Λ' + Real.pi) ^ 2 / c ^ 2)) ^ r *
            (C_V * sphericalModulusOfSmoothness n p hn r f t) :=
          mul_le_mul
            (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left ht_div_θ (by positivity)) r)
            hdiff_P (norm_nonneg _) (by positivity)
      _ = C_real * sphericalModulusOfSmoothness n p hn r f t := by
          dsimp only [C_real]; rw [← mul_assoc]; congr 1; congr 1; ring
  calc spherePeetreKFunctional n p hn r f t
      ≤ ‖f - P‖ + t ^ (2 * r) * ‖h_P‖ := spherePeetreKFunctional_le_of_hasWeak hn r f ht_pos.le hPh
    _ ≤ C_J * sphericalModulusOfSmoothness n p hn r f t +
          C_real * sphericalModulusOfSmoothness n p hn r f t := add_le_add hA hB
    _ = (C_J + C_real) * sphericalModulusOfSmoothness n p hn r f t := (add_mul _ _ _).symm

/-- First-order (`r = 1`) specialization of Ditzian's converse inequality on $L^p(\mathbb{S}^{n-1})$
(`3 ≤ n`, `1 ≤ p ≤ ∞`). -/
theorem spherePeetreKFunctional_one_le_mul_sphericalModulusOfSmoothness {n : ℕ} (hn : 3 ≤ n) :
    ∃ C > 0, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ}, t ∈ Ioc (0 : ℝ) Real.pi →
      ∀ f : Lp ℝ p (σₛ n),
        spherePeetreKFunctional n p hn 1 f t ≤
          C * sphericalModulusOfSmoothness n p hn 1 f t :=
  spherePeetreKFunctional_le_mul_sphericalModulusOfSmoothness hn le_rfl

/-- **Modulus scaling inequality** (`3 ≤ n`, `1 ≤ r`):
there exists `C > 0` depending only on `(n, r)` such that for every `1 ≤ p ≤ ∞`,
`0 < t`, `0 < lam` with `t ≤ π` and `lam * t ≤ π`, and `f : Lp ℝ p (σₛ n)`,
$$\omega^{2r}(f, \lambda t)_p \le C \max(1, \lambda^{2r}) \omega^{2r}(f, t)_p.$$ -/
theorem sphericalModulusOfSmoothness_mul_le_max {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] {t lam : ℝ},
      t ∈ Ioc (0 : ℝ) Real.pi → 0 < lam → lam * t ≤ Real.pi →
      ∀ f : Lp ℝ p (σₛ n),
        sphericalModulusOfSmoothness n p hn r f (lam * t) ≤
          C * max 1 (lam ^ (2 * r)) * sphericalModulusOfSmoothness n p hn r f t := by
  obtain ⟨C₀, hC₀_pos, hconv⟩ :=
    spherePeetreKFunctional_le_mul_sphericalModulusOfSmoothness hn hr
  refine ⟨(2 : ℝ) ^ r * C₀, by positivity, fun p _ t lam ht hlam hlam_t f ↦ ?_⟩
  have h1 := sphericalModulusOfSmoothness_le_mul_spherePeetreKFunctional hn r f
    (mul_nonneg hlam.le ht.1.le) hlam_t
  have h2 := spherePeetreKFunctional_mul_le_max hn r f ht.1.le hlam.le
  have h3 := hconv p ht f
  calc sphericalModulusOfSmoothness n p hn r f (lam * t)
      ≤ (2 : ℝ) ^ r * spherePeetreKFunctional n p hn r f (lam * t) := h1
    _ ≤ (2 : ℝ) ^ r * (max 1 (lam ^ (2 * r)) * spherePeetreKFunctional n p hn r f t) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (2 : ℝ) ^ r * (max 1 (lam ^ (2 * r)) *
          (C₀ * sphericalModulusOfSmoothness n p hn r f t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (le_trans zero_le_one (le_max_left _ _)))
          (by positivity)
    _ = ((2 : ℝ) ^ r * C₀) * max 1 (lam ^ (2 * r)) *
          sphericalModulusOfSmoothness n p hn r f t := by ring

end DitzianEquivalence

/-! ### Section 5: Non-vacuity witnesses -/

section Witnesses

/-- Positive non-vacuity witness: for every `3 ≤ n`, `1 ≤ p ≤ ∞`, `r : ℕ`, and `t ∈ (0, π]`,
`spherePeetreKFunctional` is strictly positive on `firstCoordHarmonic`. -/
theorem spherePeetreKFunctional_firstCoordHarmonic_pos {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (r : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) Real.pi) :
    0 < spherePeetreKFunctional n p hn r
      (ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega))) t := by
  have hn1 : 1 ≤ n := by omega
  have hdir := sphericalModulusOfSmoothness_le_mul_spherePeetreKFunctional hn r
    (ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n hn1)) ht.1.le ht.2
  have hmod_ge : (1 - Real.cos t) ^ r *
      ‖ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n hn1)‖ ≤
      sphericalModulusOfSmoothness n p hn r
        (ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n hn1)) t := by
    rw [← norm_sphericalDiffOp_firstCoordHarmonic hn r t]
    exact le_sphericalModulusOfSmoothness hn r _ ⟨ht.1, le_rfl⟩
  have hcos_lt : Real.cos t < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hnorm_pos : 0 < ‖ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n hn1)‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ firstCoordHarmonic_ne_zero hn1 ?_
    exact ContinuousMap.toLp_injective (p := p) (𝕜 := ℝ) (σₛ n)
      (h0.trans (ContinuousMap.toLp p (σₛ n) ℝ).map_zero.symm)
  have hpos : 0 < (1 - Real.cos t) ^ r *
      ‖ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n hn1)‖ :=
    mul_pos (pow_pos (sub_pos.mpr hcos_lt) r) hnorm_pos
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  nlinarith

/-- Active non-vacuity witness for `spherePeetreKFunctional`: `firstCoordHarmonic` has strictly
positive $K$-functional at `t = π / 2`, whereas constant functions have $K$-functional `0`. -/
theorem exists_spherePeetreKFunctional_pos_and_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) {r : ℕ} (hr : 1 ≤ r) :
    (∃ f : Lp ℝ p (σₛ n), 0 < spherePeetreKFunctional n p hn r f (Real.pi / 2)) ∧
    (∃ g : Lp ℝ p (σₛ n), g ≠ 0 ∧ spherePeetreKFunctional n p hn r g (Real.pi / 2) = 0) := by
  refine ⟨⟨ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega)),
    spherePeetreKFunctional_firstCoordHarmonic_pos hn r
      ⟨half_pos Real.pi_pos, half_le_self Real.pi_pos.le⟩⟩, ?_⟩
  let c1 : C(𝕊 n, ℝ) := ContinuousMap.const (𝕊 n) (1 : ℝ)
  have hc1_mem : ContinuousMap.toLp p (σₛ n) ℝ c1 ∈ sphereConstLpSubmodule n p := by
    rw [sphereConstLpSubmodule_def, mem_sphericalHarmonicLpSubmoduleP_iff]
    refine ⟨c1, ?_, rfl⟩
    rw [mem_sphericalHarmonicSubmodule_iff]
    refine ⟨1, mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_one (Fin n) ℝ, ?_⟩, ?_⟩
    · simpa using laplacian_C (σ := Fin n) (1 : ℝ)
    · ext x; simp [c1]
  have hc1_ne : ContinuousMap.toLp p (σₛ n) ℝ c1 ≠ 0 := by
    intro h0
    have hconst0 : c1 = 0 := ContinuousMap.toLp_injective (p := p) (𝕜 := ℝ) (σₛ n)
      (h0.trans (ContinuousMap.toLp p (σₛ n) ℝ).map_zero.symm)
    have hval := congrArg (fun f : C(𝕊 n, ℝ) ↦ f (northPoleS (by omega))) hconst0
    simp [c1] at hval
  exact ⟨ContinuousMap.toLp p (σₛ n) ℝ c1, hc1_ne,
    spherePeetreKFunctional_of_mem_sphereConstLpSubmodule hn hr hc1_mem (Real.pi / 2)⟩

end Witnesses

end MvPolynomial
