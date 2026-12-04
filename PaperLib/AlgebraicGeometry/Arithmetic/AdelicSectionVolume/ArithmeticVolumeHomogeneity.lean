/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.GradedSectionAlgebra
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Arithmetic Volume, Chi-Volume, Fekete Limit Existence, Homogeneity, and Metric Twist Law

This module constructs Moriwaki's arithmetic volume
$\widehat{\mathrm{vol}}(d, R) = \limsup_{m \to \infty} \frac{\widehat{h}^0(R, m)}{m^{d+1}/(d+1)!}$
and Gillet–Soulé arithmetic $\chi$-volume
$\widehat{\mathrm{vol}}_{\chi}(d, R) = \limsup_{m \to \infty} \frac{\widehat{\chi}(R,
m)}{m^{d+1}/(d+1)!}$
for an `AdelicGradedSectionRing` $R$, and establishes their foundational structural properties
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **John/Gromov distortion invariance**: under `HasControlledDistortion d R`, the sup-norm
  arithmetic volume equals the Hermitian-approximation arithmetic volume.
- **Minkowski comparison**: $\widehat{\mathrm{vol}}_{\chi}(d, R) \le \widehat{\mathrm{vol}}(d, R)$.
- **Fekete-type superadditivity limit existence**: for any asymptotically $(d+1)$-superadditive
  sequence (and in particular any `AdelicGradedSectionRing` with eventual small-section shift
  monotonicity and asymptotic $(d+1)$-superadditivity), the normalized log-count sequence converges
  to $\widehat{\mathrm{vol}}(d, R)$.
- **Positive $(d+1)$-homogeneity**:
  $\widehat{\mathrm{vol}}(d, R^{[a]}) = a^{d+1} \widehat{\mathrm{vol}}(d, R)$ for all positive
  integers $a$, together with rational homogeneity for pairs satisfying $R^{[p]} \equiv S^{[q]}$.
- **Effective-injection monotonicity**: any graded norm-nonincreasing $\mathbb{Z}$-linear
  embedding $R_1 \hookrightarrow R_2$ satisfies
  $\widehat{\mathrm{vol}}(d, R_1) \le \widehat{\mathrm{vol}}(d, R_2)$.
- **Constant-metric twist law**: exact shift formula
  $\widehat{\mathrm{vol}}_{\chi}(d, R(0, c)) = \widehat{\mathrm{vol}}_{\chi}(d, R) + (d+1) c \,
  \mathrm{vol}_{\mathrm{geom}}(d, R)$,
  universal Lipschitz bounds for $\widehat{\mathrm{vol}}(d, R(0, c))$, and exact shift equality
  for $\chi$-tight (arithmetically nef) bundles.

## Main declarations

- `PaperLib.AlgebraicGeometry.AdelicSectionVolume.ennrealGeomVol`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.geomVol`: geometric volume
  $\mathrm{vol}_{\mathrm{geom}}(d, R)$.
- `PaperLib.AlgebraicGeometry.AdelicSectionVolume.ennrealArakelovVol`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.arakelovVol`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.ennrealHermitianVol`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.hermitianVol`: arithmetic volume and
  Hermitian-norm volume.
- `PaperLib.AlgebraicGeometry.AdelicSectionVolume.erealArakelovChiVol`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.arakelovChiVol`: arithmetic $\chi$-volume.
- `PaperLib.AlgebraicGeometry.AdelicSectionVolume.HasControlledDistortion`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.IsArithmeticallyBig`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.IsAsymptoticallySuperadditive`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.GradedNormedEmbedding`.
- `PaperLib.AlgebraicGeometry.AdelicSectionVolume.ennrealArakelovVol_eq_ennrealHermitianVol`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.arakelovChiVol_le_arakelovVol`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.tendsto_div_pow_of_isAsymptoticallySuperadditive`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.tendsto_smallSectionLogCount_div_arakelovVol`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.ennrealArakelovVol_veronese`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.arakelovVol_veronese`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.arakelovVol_rational_homog`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.arakelovVol_mono_of_embedding`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.arakelovChiVol_twistMetric`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.abs_arakelovVol_twistMetric_sub_le`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.arakelovVol_twistMetric_eq_of_chiVol_eq`.

## References

- A. Moriwaki, *Continuity of volume on arithmetic varieties*,
  J. Algebraic Geom. 18 (2009), 407–457.
- X. Yuan, *Big line bundles over arithmetic varieties*,
  Invent. Math. 173 (2008), 603–649.
- H. Chen, *Positive degree and arithmetic bigness*,
  Ann. Sci. Éc. Norm. Supér. (4) 43 (2010), 1–28.
- A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. 244, Amer. Math. Soc., 2014.
-/

public section

open Filter Topology
open scoped ENNReal

namespace PaperLib.AlgebraicGeometry.AdelicSectionVolume

section VolumeDefinitions

variable {A : Type*} [CommRing A]

/-- Extended nonnegative geometric volume
$\mathrm{vol}_{\mathrm{geom}}(d, R) = \limsup_{m \to \infty} \frac{r_m \, d!}{m^d}$. -/
noncomputable def ennrealGeomVol (d : ℕ) (R : AdelicGradedSectionRing A) : ℝ≥0∞ :=
  Filter.limsup
    (fun m : ℕ ↦ (R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d))
    Filter.atTop

theorem ennrealGeomVol_def (d : ℕ) (R : AdelicGradedSectionRing A) :
    ennrealGeomVol d R =
      Filter.limsup
        (fun m : ℕ ↦ (R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d))
        Filter.atTop := by
  rfl

/-- Real-valued geometric volume $\mathrm{vol}_{\mathrm{geom}}(d, R) \in \mathbb{R}_{\ge 0}$. -/
noncomputable def geomVol (d : ℕ) (R : AdelicGradedSectionRing A) : ℝ :=
  (ennrealGeomVol d R).toReal

theorem geomVol_def (d : ℕ) (R : AdelicGradedSectionRing A) :
    geomVol d R = (ennrealGeomVol d R).toReal := by
  rfl

@[simp]
theorem geomVol_nonneg (d : ℕ) (R : AdelicGradedSectionRing A) : 0 ≤ geomVol d R :=
  ENNReal.toReal_nonneg

/-- Extended nonnegative arithmetic volume
$\widehat{\mathrm{vol}}(d, R) =
  \limsup_{m \to \infty} \frac{\widehat{h}^0(R, m) (d+1)!}{m^{d+1}}$. -/
noncomputable def ennrealArakelovVol (d : ℕ) (R : AdelicGradedSectionRing A) : ℝ≥0∞ :=
  Filter.limsup
    (fun m : ℕ ↦
      ENNReal.ofReal (R.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
        ((m : ℝ≥0∞) ^ (d + 1)))
    Filter.atTop

theorem ennrealArakelovVol_def (d : ℕ) (R : AdelicGradedSectionRing A) :
    ennrealArakelovVol d R =
      Filter.limsup
        (fun m : ℕ ↦
          ENNReal.ofReal (R.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1)))
        Filter.atTop := by
  rfl

/-- Moriwaki's real-valued arithmetic volume
$\widehat{\mathrm{vol}}(d, R) \in \mathbb{R}_{\ge 0}$. -/
noncomputable def arakelovVol (d : ℕ) (R : AdelicGradedSectionRing A) : ℝ :=
  (ennrealArakelovVol d R).toReal

theorem arakelovVol_def (d : ℕ) (R : AdelicGradedSectionRing A) :
    arakelovVol d R = (ennrealArakelovVol d R).toReal := by
  rfl

@[simp]
theorem arakelovVol_nonneg (d : ℕ) (R : AdelicGradedSectionRing A) : 0 ≤ arakelovVol d R :=
  ENNReal.toReal_nonneg

/-- Extended nonnegative Hermitian-norm arithmetic volume using $\widehat{h}^0_{\mathrm{herm}}$. -/
noncomputable def ennrealHermitianVol (d : ℕ) (R : AdelicGradedSectionRing A) : ℝ≥0∞ :=
  Filter.limsup
    (fun m : ℕ ↦
      ENNReal.ofReal (R.hermitianSmallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
        ((m : ℝ≥0∞) ^ (d + 1)))
    Filter.atTop

theorem ennrealHermitianVol_def (d : ℕ) (R : AdelicGradedSectionRing A) :
    ennrealHermitianVol d R =
      Filter.limsup
        (fun m : ℕ ↦
          ENNReal.ofReal (R.hermitianSmallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1)))
        Filter.atTop := by
  rfl

/-- Real-valued Hermitian-norm arithmetic volume. -/
noncomputable def hermitianVol (d : ℕ) (R : AdelicGradedSectionRing A) : ℝ :=
  (ennrealHermitianVol d R).toReal

theorem hermitianVol_def (d : ℕ) (R : AdelicGradedSectionRing A) :
    hermitianVol d R = (ennrealHermitianVol d R).toReal := by
  rfl

/-- Extended-real Gillet–Soulé arithmetic $\chi$-volume
$\widehat{\mathrm{vol}}_{\chi}(d, R) =
  \limsup_{m \to \infty} \frac{\widehat{\chi}(R, m)(d+1)!}{m^{d+1}}$. -/
noncomputable def erealArakelovChiVol (d : ℕ) (R : AdelicGradedSectionRing A) : EReal :=
  Filter.limsup
    (fun m : ℕ ↦
      ((R.arakelovEulerChar m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) : ℝ) : EReal))
    Filter.atTop

theorem erealArakelovChiVol_def (d : ℕ) (R : AdelicGradedSectionRing A) :
    erealArakelovChiVol d R =
      Filter.limsup
        (fun m : ℕ ↦
          ((R.arakelovEulerChar m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) : ℝ) : EReal))
        Filter.atTop := by
  rfl

/-- Real-valued arithmetic $\chi$-volume $\widehat{\mathrm{vol}}_{\chi}(d, R) \in \mathbb{R}$. -/
noncomputable def arakelovChiVol (d : ℕ) (R : AdelicGradedSectionRing A) : ℝ :=
  (erealArakelovChiVol d R).toReal

theorem arakelovChiVol_def (d : ℕ) (R : AdelicGradedSectionRing A) :
    arakelovChiVol d R = (erealArakelovChiVol d R).toReal := by
  rfl

/-- Rank growth $O(m^d)$ and vanishing John/Gromov distortion error
$r_m \log \lceil 2 c_m \rceil / m^{d+1} \to 0$. -/
def HasControlledDistortion (d : ℕ) (R : AdelicGradedSectionRing A) : Prop :=
  (∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → (R.rank m : ℝ) ≤ C * (m : ℝ) ^ d) ∧
    Tendsto
      (fun m : ℕ ↦
        (R.rank m : ℝ) * Real.log (Nat.ceil (2 * R.distortion m) : ℝ) / (m : ℝ) ^ (d + 1))
      atTop (𝓝 0)

theorem hasControlledDistortion_def (d : ℕ) (R : AdelicGradedSectionRing A) :
    HasControlledDistortion d R =
      ((∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → (R.rank m : ℝ) ≤ C * (m : ℝ) ^ d) ∧
        Tendsto
          (fun m : ℕ ↦
            (R.rank m : ℝ) * Real.log (Nat.ceil (2 * R.distortion m) : ℝ) / (m : ℝ) ^ (d + 1))
          atTop (𝓝 0)) := by
  rfl

/-- Arithmetic bigness predicate: finite and strictly positive arithmetic volume. -/
def IsArithmeticallyBig (d : ℕ) (R : AdelicGradedSectionRing A) : Prop :=
  ennrealArakelovVol d R ≠ ⊤ ∧ 0 < ennrealArakelovVol d R

theorem isArithmeticallyBig_iff (d : ℕ) (R : AdelicGradedSectionRing A) :
    IsArithmeticallyBig d R ↔ ennrealArakelovVol d R ≠ ⊤ ∧ 0 < ennrealArakelovVol d R := by
  rfl

theorem isArithmeticallyBig_iff_arakelovVol_pos (d : ℕ) (R : AdelicGradedSectionRing A) :
    IsArithmeticallyBig d R ↔ ennrealArakelovVol d R ≠ ⊤ ∧ 0 < arakelovVol d R := by
  rw [isArithmeticallyBig_iff, arakelovVol_def]
  constructor
  · rintro ⟨hne, hpos⟩; exact ⟨hne, ENNReal.toReal_pos (ne_of_gt hpos) hne⟩
  · rintro ⟨hne, hpos⟩
    refine ⟨hne, ?_⟩
    by_contra h0
    have heq : ennrealArakelovVol d R = 0 := le_antisymm (not_lt.mp h0) zero_le
    rw [heq, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos

/-- Asymptotic degree-$(d+1)$ Fekete superadditivity for a real sequence
$u : \mathbb{N} \to \mathbb{R}$: there exists $\eta(m) = o(m^{d+1})$ and $M_0$ such that
$k^{d+1}(u(m) - \eta(m)) \le u(k m)$ for all $m \ge M_0$ and $k \ge 1$. -/
def IsAsymptoticallySuperadditive (d : ℕ) (u : ℕ → ℝ) : Prop :=
  ∃ η : ℕ → ℝ, Tendsto (fun m : ℕ ↦ η m / (m : ℝ) ^ (d + 1)) atTop (𝓝 0) ∧
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ (d + 1) * (u m - η m) ≤ u (k * m)

theorem isAsymptoticallySuperadditive_iff (d : ℕ) (u : ℕ → ℝ) :
    IsAsymptoticallySuperadditive d u ↔
      ∃ η : ℕ → ℝ, Tendsto (fun m : ℕ ↦ η m / (m : ℝ) ^ (d + 1)) atTop (𝓝 0) ∧
        ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ k : ℕ, 1 ≤ k →
          (k : ℝ) ^ (d + 1) * (u m - η m) ≤ u (k * m) := by rfl

end VolumeDefinitions

/-- A graded norm-nonincreasing $\mathbb{Z}$-linear embedding between adelic graded section
rings. -/
structure GradedNormedEmbedding {A B : Type*} [CommRing A] [CommRing B]
    (R₁ : AdelicGradedSectionRing A) (R₂ : AdelicGradedSectionRing B) where
  /-- Degree-$m$ additive map $R_{1,m} \to R_{2,m}$. -/
  map : ∀ m : ℕ, R₁.sections m →+ R₂.sections m
  /-- Injectivity in each degree. -/
  injective : ∀ m : ℕ, Function.Injective (map m)
  /-- Norm-nonincreasing property in each degree. -/
  norm_le : ∀ (m : ℕ) (s : R₁.sections m), R₂.supNorm m (map m s : B) ≤ R₁.supNorm m (s : A)

section LimsupHelpers

private lemma ennreal_ofReal_div_natCast_pow {x : ℝ} (hx : 0 ≤ x) {c m k : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal (x * (c : ℝ) / ((m : ℝ) ^ k)) =
      ENNReal.ofReal x * (c : ℝ≥0∞) / ((m : ℝ≥0∞) ^ k) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  rw [ENNReal.ofReal_div_of_pos hm_pos, ENNReal.ofReal_mul hx, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

private lemma ennreal_limsup_add_le (f g : ℕ → ℝ≥0∞) :
    Filter.limsup (fun m ↦ f m + g m) atTop ≤ Filter.limsup f atTop + Filter.limsup g atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hf_ne_top : Filter.limsup f atTop ≠ ⊤ := fun h ↦ by simp [h] at htop
  have hg_ne_top : Filter.limsup g atTop ≠ ⊤ := fun h ↦ by simp [h] at htop
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos_iff.mpr ⟨ENNReal.coe_ne_zero.mpr (ne_of_gt hε), by simp⟩
  have h1 : ∀ᶠ m in atTop, f m < Filter.limsup f atTop + (ε : ℝ≥0∞) / 2 :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hf_ne_top (ne_of_gt hε2))
  have h2 : ∀ᶠ m in atTop, g m < Filter.limsup g atTop + (ε : ℝ≥0∞) / 2 :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hg_ne_top (ne_of_gt hε2))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h1, h2] with m hm1 hm2
  calc
    f m + g m ≤ (Filter.limsup f atTop + (ε : ℝ≥0∞) / 2) +
        (Filter.limsup g atTop + (ε : ℝ≥0∞) / 2) := add_le_add (le_of_lt hm1) (le_of_lt hm2)
    _ = Filter.limsup f atTop + Filter.limsup g atTop + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by
      ring
    _ = Filter.limsup f atTop + Filter.limsup g atTop + (ε : ℝ≥0∞) := by
      rw [ENNReal.add_halves]

private lemma ennreal_limsup_add_zero {f e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0)) :
    Filter.limsup (fun m ↦ f m + e m) atTop ≤ Filter.limsup f atTop := by
  have h := ennreal_limsup_add_le f e
  rw [he.limsup_eq, add_zero] at h
  exact h

private lemma ennreal_limsup_comp_le {f : ℕ → ℝ≥0∞} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Filter.limsup (fun m ↦ f (φ m)) atTop ≤ Filter.limsup f atTop := by
  rw [Filter.limsup_le_iff]
  intro b hb
  exact hφ.eventually (Filter.eventually_lt_of_limsup_lt hb)

private lemma ennreal_limsup_const_mul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) (f : ℕ → ℝ≥0∞) :
    Filter.limsup (fun m ↦ c * f m) atTop = c * Filter.limsup f atTop := by
  apply le_antisymm
  · rw [Filter.limsup_le_iff]
    intro b hb
    have hlt : Filter.limsup f atTop < c⁻¹ * b := by
      have h1 := (ENNReal.mul_lt_mul_iff_right (ENNReal.inv_ne_zero.mpr hc_top)
        (ENNReal.inv_ne_top.mpr hc0)).mpr hb
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul] at h1
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with m hm
    have h2 := (ENNReal.mul_lt_mul_iff_right hc0 hc_top).mpr hm
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul] at h2
  · have hle : Filter.limsup f atTop ≤ c⁻¹ * Filter.limsup (fun m ↦ c * f m) atTop := by
      rw [Filter.limsup_le_iff]
      intro b hb
      have hlt : Filter.limsup (fun m ↦ c * f m) atTop < c * b := by
        have h1 := (ENNReal.mul_lt_mul_iff_right hc0 hc_top).mpr hb
        rwa [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul] at h1
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with m hm
      exact (ENNReal.mul_lt_mul_iff_right hc0 hc_top).mp hm
    calc
      c * Filter.limsup f atTop ≤ c * (c⁻¹ * Filter.limsup (fun m ↦ c * f m) atTop) :=
        mul_le_mul_of_nonneg_left hle zero_le
      _ = Filter.limsup (fun m ↦ c * f m) atTop := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul]

private lemma ennreal_limsup_tendsto_mul_le {a g : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 c)) (hc_top : c ≠ ⊤) (hg_top : Filter.limsup g atTop ≠ ⊤) :
    Filter.limsup (fun m ↦ a m * g m) atTop ≤ c * Filter.limsup g atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
  let L : ℝ≥0∞ := Filter.limsup g atTop
  have hL1_ne0 : L + 1 ≠ 0 := by simp
  have hL1_top : L + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hg_top, ENNReal.one_ne_top⟩
  let δ : ℝ≥0∞ := ((ε : ℝ≥0∞) / 2) / (L + 1)
  have hδ_pos : 0 < δ :=
    ENNReal.div_pos_iff.mpr
      ⟨ne_of_gt (ENNReal.div_pos_iff.mpr ⟨ne_of_gt hε_pos, by simp⟩), hL1_top⟩
  have hδ_mul : δ * (L + 1) = (ε : ℝ≥0∞) / 2 := ENNReal.div_mul_cancel hL1_ne0 hL1_top
  let c1 : ℝ≥0∞ := c + 1
  have hc1_ne0 : c1 ≠ 0 := by simp [c1]
  have hc1_top : c1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hc_top, ENNReal.one_ne_top⟩
  let η : ℝ≥0∞ := min 1 (((ε : ℝ≥0∞) / 2) / c1)
  have hη_pos : 0 < η := lt_min zero_lt_one
    (ENNReal.div_pos_iff.mpr
      ⟨ne_of_gt (ENNReal.div_pos_iff.mpr ⟨ne_of_gt hε_pos, by simp⟩), hc1_top⟩)
  have ha_ev : ∀ᶠ m in atTop, a m < c + δ :=
    ha.eventually (Iio_mem_nhds (ENNReal.lt_add_right hc_top (ne_of_gt hδ_pos)))
  have hg_ev : ∀ᶠ m in atTop, g m < L + η :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hg_top (ne_of_gt hη_pos))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [ha_ev, hg_ev] with m hma hmg
  have hη1 : η ≤ 1 := min_le_left _ _
  have hcη : c * η ≤ (ε : ℝ≥0∞) / 2 := by
    calc
      c * η ≤ c1 * (((ε : ℝ≥0∞) / 2) / c1) :=
        mul_le_mul' le_self_add (min_le_right _ _)
      _ = (ε : ℝ≥0∞) / 2 := ENNReal.mul_div_cancel hc1_ne0 hc1_top
  calc
    a m * g m ≤ (c + δ) * (L + η) := mul_le_mul' (le_of_lt hma) (le_of_lt hmg)
    _ = c * L + c * η + δ * (L + η) := by ring
    _ ≤ c * L + (ε : ℝ≥0∞) / 2 + δ * (L + 1) := by
      gcongr
    _ = c * L + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by rw [hδ_mul, add_assoc]
    _ = c * L + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]

private lemma ennreal_limsup_eq_of_abs_le {u v e : ℕ → ℝ}
    (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m)
    (hdiff : ∀ᶠ m in atTop, |u m - v m| ≤ e m)
    (he : Tendsto e atTop (𝓝 0)) :
    Filter.limsup (fun m ↦ ENNReal.ofReal (u m)) atTop =
      Filter.limsup (fun m ↦ ENNReal.ofReal (v m)) atTop := by
  have he_enn : Tendsto (fun m ↦ ENNReal.ofReal (e m)) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp he
  have hofReal_max : ∀ x : ℝ, ENNReal.ofReal (max x 0) = ENNReal.ofReal x := fun x ↦ by
    rcases le_total 0 x with hx | hx <;> simp [hx]
  have hle1 : Filter.limsup (fun m ↦ ENNReal.ofReal (u m)) atTop ≤
      Filter.limsup (fun m ↦ ENNReal.ofReal (v m)) atTop := by
    have hev : (fun m ↦ ENNReal.ofReal (u m)) ≤ᶠ[atTop]
        (fun m ↦ ENNReal.ofReal (v m) + ENNReal.ofReal (e m)) := by
      filter_upwards [hdiff] with m hm
      have h1 : u m ≤ v m + e m := by linarith [(abs_le.mp hm).2]
      calc
        ENNReal.ofReal (u m) ≤ ENNReal.ofReal (v m + max (e m) 0) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_max_left (e m) 0])
        _ = ENNReal.ofReal (v m) + ENNReal.ofReal (max (e m) 0) :=
          ENNReal.ofReal_add (hv m) (le_max_right _ _)
        _ = ENNReal.ofReal (v m) + ENNReal.ofReal (e m) := by rw [hofReal_max]
    exact le_trans (Filter.limsup_le_limsup hev) (ennreal_limsup_add_zero he_enn)
  have hle2 : Filter.limsup (fun m ↦ ENNReal.ofReal (v m)) atTop ≤
      Filter.limsup (fun m ↦ ENNReal.ofReal (u m)) atTop := by
    have hev : (fun m ↦ ENNReal.ofReal (v m)) ≤ᶠ[atTop]
        (fun m ↦ ENNReal.ofReal (u m) + ENNReal.ofReal (e m)) := by
      filter_upwards [hdiff] with m hm
      have h1 : v m ≤ u m + e m := by linarith [(abs_le.mp hm).1]
      calc
        ENNReal.ofReal (v m) ≤ ENNReal.ofReal (u m + max (e m) 0) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_max_left (e m) 0])
        _ = ENNReal.ofReal (u m) + ENNReal.ofReal (max (e m) 0) :=
          ENNReal.ofReal_add (hu m) (le_max_right _ _)
        _ = ENNReal.ofReal (u m) + ENNReal.ofReal (e m) := by rw [hofReal_max]
    exact le_trans (Filter.limsup_le_limsup hev) (ennreal_limsup_add_zero he_enn)
  exact le_antisymm hle1 hle2

private lemma tendsto_nat_log_div_self :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [pow_one, one_mul, add_zero] using h
  exact h1.comp tendsto_natCast_atTop_atTop

private lemma tendsto_rank_mul_log_rank_div {A : Type*} [CommRing A]
    {d : ℕ} {R : AdelicGradedSectionRing A}
    (hrank : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → (R.rank m : ℝ) ≤ C * (m : ℝ) ^ d) :
    Tendsto (fun m : ℕ ↦ ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) / (m : ℝ) ^ (d + 1))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hrank
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC'_ge1 : 1 ≤ C' := le_max_right C 1
  have hbound : ∀ m : ℕ, 1 ≤ m →
      0 ≤ ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) / (m : ℝ) ^ (d + 1) ∧
      ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) / (m : ℝ) ^ (d + 1) ≤
        (C' / 2) * (Real.log C' / (m : ℝ) + (d : ℝ) * (Real.log (m : ℝ) / (m : ℝ))) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nonneg : 0 ≤ Real.log (R.rank m : ℝ) := by
      cases hr : R.rank m with
      | zero => simp
      | succ k => exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    refine ⟨by positivity, ?_⟩
    have hrm_le : (R.rank m : ℝ) ≤ C' * (m : ℝ) ^ d :=
      le_trans (hC m hm) (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    have hlog_le : Real.log (R.rank m : ℝ) ≤ Real.log C' + (d : ℝ) * Real.log (m : ℝ) := by
      cases hr : R.rank m with
      | zero =>
        simp only [Nat.cast_zero, Real.log_zero]
        have h1 : 0 ≤ Real.log C' := Real.log_nonneg hC'_ge1
        have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
        positivity
      | succ k =>
        have hr_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        calc
          Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (C' * (m : ℝ) ^ d) :=
            Real.log_le_log hr_pos (by simpa [hr] using hrm_le)
          _ = Real.log C' + (d : ℝ) * Real.log (m : ℝ) := by
            rw [Real.log_mul (ne_of_gt hC'_pos) (ne_of_gt (pow_pos hm_pos d)), Real.log_pow]
    have hnum : ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) ≤
        (C' * (m : ℝ) ^ d / 2) * (Real.log C' + (d : ℝ) * Real.log (m : ℝ)) :=
      mul_le_mul (by linarith) hlog_le hlog_nonneg (by positivity)
    calc
      ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) / (m : ℝ) ^ (d + 1)
          ≤ ((C' * (m : ℝ) ^ d / 2) * (Real.log C' + (d : ℝ) * Real.log (m : ℝ))) /
              (m : ℝ) ^ (d + 1) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = (C' / 2) * (Real.log C' / (m : ℝ) + (d : ℝ) * (Real.log (m : ℝ) / (m : ℝ))) := by
        rw [pow_succ]
        field_simp [ne_of_gt hm_pos]
  have hupper : Tendsto
      (fun m : ℕ ↦ (C' / 2) * (Real.log C' / (m : ℝ) + (d : ℝ) * (Real.log (m : ℝ) / (m : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ Real.log C' / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ ↦ (d : ℝ) * (Real.log (m : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_nat_log_div_self.const_mul (d : ℝ)
    simpa using (h1.add h2).const_mul (C' / 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (eventually_atTop.mpr ⟨1, fun m hm ↦ (hbound m hm).1⟩)
    (eventually_atTop.mpr ⟨1, fun m hm ↦ (hbound m hm).2⟩)

end LimsupHelpers

section EvaluationAndDistortion

variable {A : Type*} [CommRing A]

/-- Evaluating `ennrealArakelovVol` and `arakelovVol` from a convergent normalized log-count. -/
theorem ennrealArakelovVol_eq_of_tendsto {d : ℕ} {R : AdelicGradedSectionRing A} {v : ℝ}
    (ht : Tendsto
      (fun m : ℕ ↦ R.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)))
      atTop (𝓝 v)) :
    ennrealArakelovVol d R = ENNReal.ofReal v := by
  have hev :
      (fun m : ℕ ↦
        ENNReal.ofReal (R.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
          ((m : ℝ≥0∞) ^ (d + 1))) =ᶠ[atTop]
      (fun m : ℕ ↦
        ENNReal.ofReal (R.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d +
          1)))) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (ennreal_ofReal_div_natCast_pow (R.smallSectionLogCount_nonneg m) hm).symm
  rw [ennrealArakelovVol_def, Filter.limsup_congr hev]
  exact ((ENNReal.continuous_ofReal.tendsto v).comp ht).limsup_eq

theorem arakelovVol_eq_of_tendsto {d : ℕ} {R : AdelicGradedSectionRing A} {v : ℝ}
    (hv : 0 ≤ v)
    (ht : Tendsto
      (fun m : ℕ ↦ R.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)))
      atTop (𝓝 v)) :
    arakelovVol d R = v := by
  rw [arakelovVol_def, ennrealArakelovVol_eq_of_tendsto ht, ENNReal.toReal_ofReal hv]

theorem ennrealGeomVol_eq_of_tendsto {d : ℕ} {R : AdelicGradedSectionRing A} {g : ℝ}
    (ht : Tendsto (fun m : ℕ ↦ (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 g)) :
    ennrealGeomVol d R = ENNReal.ofReal g := by
  have hev :
      (fun m : ℕ ↦ (R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)) =ᶠ[atTop]
      (fun m : ℕ ↦ ENNReal.ofReal ((R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    simpa [ENNReal.ofReal_natCast] using
      (ennreal_ofReal_div_natCast_pow (Nat.cast_nonneg (R.rank m)) (c := d.factorial) (k :=
        d) hm).symm
  rw [ennrealGeomVol_def, Filter.limsup_congr hev]
  exact ((ENNReal.continuous_ofReal.tendsto g).comp ht).limsup_eq

theorem geomVol_eq_of_tendsto {d : ℕ} {R : AdelicGradedSectionRing A} {g : ℝ}
    (hg : 0 ≤ g)
    (ht : Tendsto (fun m : ℕ ↦ (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 g)) :
    geomVol d R = g := by
  rw [geomVol_def, ennrealGeomVol_eq_of_tendsto ht, ENNReal.toReal_ofReal hg]

theorem erealArakelovChiVol_eq_of_tendsto {d : ℕ} {R : AdelicGradedSectionRing A} {v : ℝ}
    (ht : Tendsto
      (fun m : ℕ ↦ R.arakelovEulerChar m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)))
      atTop (𝓝 v)) :
    erealArakelovChiVol d R = (v : EReal) := by
  rw [erealArakelovChiVol_def]
  exact ((EReal.continuous_coe_iff.mpr continuous_id).tendsto v |>.comp ht).limsup_eq

theorem arakelovChiVol_eq_of_tendsto {d : ℕ} {R : AdelicGradedSectionRing A} {v : ℝ}
    (ht : Tendsto
      (fun m : ℕ ↦ R.arakelovEulerChar m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)))
      atTop (𝓝 v)) :
    arakelovChiVol d R = v := by
  rw [arakelovChiVol_def, erealArakelovChiVol_eq_of_tendsto ht, EReal.toReal_coe]

/-- **John/Gromov Distortion Invariance Theorem**: under `HasControlledDistortion d R`, the
sup-norm arithmetic volume equals the Hermitian-approximation arithmetic volume. -/
theorem ennrealArakelovVol_eq_ennrealHermitianVol {d : ℕ} {R : AdelicGradedSectionRing A}
    (hdist : HasControlledDistortion d R) :
    ennrealArakelovVol d R = ennrealHermitianVol d R := by
  let u : ℕ → ℝ := fun m ↦ R.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))
  let v : ℕ → ℝ :=
    fun m ↦ R.hermitianSmallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))
  let e : ℕ → ℝ := fun m ↦
    ((d + 1).factorial : ℝ) *
      ((R.rank m : ℝ) * Real.log (Nat.ceil (2 * R.distortion m) : ℝ) / ((m : ℝ) ^ (d + 1)))
  have hev_u :
      (fun m : ℕ ↦ ENNReal.ofReal (R.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
        ((m : ℝ≥0∞) ^ (d + 1))) =ᶠ[atTop] (fun m ↦ ENNReal.ofReal (u m)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (ennreal_ofReal_div_natCast_pow (R.smallSectionLogCount_nonneg m) hm).symm
  have hev_v :
      (fun m : ℕ ↦ ENNReal.ofReal (R.hermitianSmallSectionLogCount m) *
        ((d + 1).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ (d + 1))) =ᶠ[atTop]
      (fun m ↦ ENNReal.ofReal (v m)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (ennreal_ofReal_div_natCast_pow (R.hermitianSmallSectionLogCount_nonneg m) hm).symm
  rw [ennrealArakelovVol_def, ennrealHermitianVol_def, Filter.limsup_congr hev_u,
    Filter.limsup_congr hev_v]
  refine ennreal_limsup_eq_of_abs_le (e := e)
    (fun m ↦ div_nonneg (mul_nonneg (R.smallSectionLogCount_nonneg m) (Nat.cast_nonneg _))
      (by positivity))
    (fun m ↦ div_nonneg (mul_nonneg (R.hermitianSmallSectionLogCount_nonneg m) (Nat.cast_nonneg _))
      (by positivity)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hsub : u m - v m =
        (R.smallSectionLogCount m - R.hermitianSmallSectionLogCount m) *
          (((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) := by
      simp only [u, v]; ring
    rw [hsub, abs_mul, abs_of_pos (div_pos hfac_pos hm_pos)]
    have h1 := R.abs_smallSectionLogCount_sub_hermitian_le m
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (div_pos hfac_pos hm_pos))
    exact le_trans h2 (le_of_eq (by simp only [e]; ring))
  · simpa [e] using hdist.2.const_mul ((d + 1).factorial : ℝ)

theorem arakelovVol_eq_hermitianVol {d : ℕ} {R : AdelicGradedSectionRing A}
    (hdist : HasControlledDistortion d R) :
    arakelovVol d R = hermitianVol d R := by
  rw [arakelovVol_def, hermitianVol_def, ennrealArakelovVol_eq_ennrealHermitianVol hdist]

/-- **Minkowski Volume Comparison Theorem**: under controlled distortion and eventual positive
rank, the Gillet–Soulé arithmetic $\chi$-volume is bounded above by the arithmetic volume:
$\widehat{\mathrm{vol}}_{\chi}(d, R) \le \widehat{\mathrm{vol}}(d, R)$. -/
theorem erealArakelovChiVol_le_arakelovVol {d : ℕ} {R : AdelicGradedSectionRing A}
    (hdist : HasControlledDistortion d R)
    (hrank : ∀ᶠ m in atTop, 1 ≤ R.rank m)
    (hfin : ennrealArakelovVol d R ≠ ⊤) :
    erealArakelovChiVol d R ≤ (arakelovVol d R : EReal) := by
  let f : ℕ → ℝ := fun m ↦ R.arakelovEulerChar m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))
  let g : ℕ → ℝ := fun m ↦ R.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))
  let err : ℕ → ℝ := fun m ↦
    ((d + 1).factorial : ℝ) *
      (((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) / (m : ℝ) ^ (d + 1) +
        (R.rank m : ℝ) * Real.log (Nat.ceil (2 * R.distortion m) : ℝ) / (m : ℝ) ^ (d + 1))
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have h1 := tendsto_rank_mul_log_rank_div hdist.1
    simpa [err] using (h1.add hdist.2).const_mul ((d + 1).factorial : ℝ)
  have hle_ev : ∀ᶠ m in atTop, f m ≤ g m + err m := by
    filter_upwards [hrank, eventually_ge_atTop 1] with m hrm hm
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmink := R.arakelovEulerChar_sub_le_smallSectionLogCount hrm
    have h1 : R.arakelovEulerChar m ≤
        R.smallSectionLogCount m + ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) +
          (R.rank m : ℝ) * Real.log (Nat.ceil (2 * R.distortion m) : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (div_pos hfac_pos hm_pos))
    have h3 : f m ≤ g m + err m := by
      simp only [f, g, err]
      have hring :
          (R.smallSectionLogCount m + ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) +
            (R.rank m : ℝ) * Real.log (Nat.ceil (2 * R.distortion m) : ℝ)) *
              (((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1)) =
            R.smallSectionLogCount m * ((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1) +
              ((d + 1).factorial : ℝ) *
                (((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) / (m : ℝ) ^ (d + 1) +
                  (R.rank m : ℝ) * Real.log (Nat.ceil (2 * R.distortion m) : ℝ) /
                    (m : ℝ) ^ (d + 1)) := by
        ring
      have hringL : R.arakelovEulerChar m * (((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1)) =
          R.arakelovEulerChar m * ((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1) := by ring
      linarith
    exact h3
  rw [erealArakelovChiVol_def]
  have hlimsup_g : Filter.limsup (fun m ↦ (g m : EReal)) atTop ≤ (arakelovVol d R : EReal) := by
    rw [Filter.limsup_le_iff]
    intro y hy
    have hvol_lt : (ennrealArakelovVol d R : ℝ≥0∞) < ENNReal.ofReal y.toReal ∨ y = ⊤ := by
      cases y with
      | bot => exact absurd hy (not_lt_of_ge bot_le)
      | top => exact Or.inr rfl
      | coe r =>
        left
        have hlt : arakelovVol d R < r := EReal.coe_lt_coe_iff.mp hy
        rw [arakelovVol_def] at hlt
        rw [← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (arakelovVol_nonneg d R) hlt)).mpr hlt
    rcases hvol_lt with hlt | rfl
    · have hev_enn := Filter.eventually_lt_of_limsup_lt hlt
      filter_upwards [hev_enn, eventually_ge_atTop 1] with m hm hm1
      have hrew := ennreal_ofReal_div_natCast_pow (R.smallSectionLogCount_nonneg m)
        (c := (d + 1).factorial) (k := d + 1) hm1
      rw [← hrew] at hm
      cases y with
      | bot => exact absurd hy (not_lt_of_ge bot_le)
      | top => exact EReal.coe_lt_top _
      | coe r =>
        have hr_pos : 0 < r := lt_of_le_of_lt (arakelovVol_nonneg d R) (EReal.coe_lt_coe_iff.mp hy)
        have hgm_lt : g m < r :=
          (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (by simpa [g] using hm)
        exact EReal.coe_lt_coe_iff.mpr hgm_lt
    · exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  have hlimsup_err : Filter.limsup (fun m ↦ (err m : EReal)) atTop = 0 := by
    simpa [Function.comp_def] using
      ((EReal.continuous_coe_iff.mpr continuous_id).tendsto 0 |>.comp herr_tendsto).limsup_eq
  calc
    Filter.limsup (fun m ↦ (f m : EReal)) atTop
        ≤ Filter.limsup (fun m ↦ (g m : EReal) + (err m : EReal)) atTop := by
      refine Filter.limsup_le_limsup ?_
      filter_upwards [hle_ev] with m hm
      exact_mod_cast hm
    _ ≤ Filter.limsup (fun m ↦ (g m : EReal)) atTop +
          Filter.limsup (fun m ↦ (err m : EReal)) atTop :=
      EReal.limsup_add_le (by rw [hlimsup_err]; simp) (by rw [hlimsup_err]; simp)
    _ = Filter.limsup (fun m ↦ (g m : EReal)) atTop := by rw [hlimsup_err, add_zero]
    _ ≤ (arakelovVol d R : EReal) := hlimsup_g

theorem arakelovChiVol_le_arakelovVol {d : ℕ} {R : AdelicGradedSectionRing A}
    (hdist : HasControlledDistortion d R)
    (hrank : ∀ᶠ m in atTop, 1 ≤ R.rank m)
    (hfin : ennrealArakelovVol d R ≠ ⊤)
    (hbot : erealArakelovChiVol d R ≠ ⊥) :
    arakelovChiVol d R ≤ arakelovVol d R := by
  have hle := erealArakelovChiVol_le_arakelovVol hdist hrank hfin
  rw [arakelovChiVol_def]
  have hne_top : erealArakelovChiVol d R ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hcast : ((erealArakelovChiVol d R).toReal : EReal) = erealArakelovChiVol d R :=
    EReal.coe_toReal hne_top hbot
  exact EReal.coe_le_coe_iff.mp (hcast.symm ▸ hle)

end EvaluationAndDistortion

section FeketeSuperadditivity

/-- **Fekete-Type Degree-$(d+1)$ Superadditivity Limit Existence Theorem**: if a nonnegative
sequence $u : \mathbb{N} \to \mathbb{R}_{\ge 0}$ with $u(m) = O(m^{d+1})$ is asymptotically
$(d+1)$-superadditive and shift-monotone beyond a threshold $r_0$, then
$\frac{u(m)(d+1)!}{m^{d+1}}$ converges to its $\limsup$. -/
theorem tendsto_div_pow_of_isAsymptoticallySuperadditive {d : ℕ} {u : ℕ → ℝ}
    (hu_nonneg : ∀ m, 0 ≤ u m)
    (hsuper : IsAsymptoticallySuperadditive d u)
    (hshift : ∃ r₀ : ℕ, ∀ m r : ℕ, r₀ ≤ r → u m ≤ u (m + r))
    (hbdd : ∃ B : ℝ, ∀ m : ℕ, 1 ≤ m → u m ≤ B * (m : ℝ) ^ (d + 1)) :
    Tendsto (fun m : ℕ ↦ u m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) atTop
      (𝓝 (Filter.limsup
        (fun m : ℕ ↦ ENNReal.ofReal (u m) * ((d + 1).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ (d + 1)))
        atTop).toReal) := by
  obtain ⟨η, hη, M₀, hM₀⟩ := hsuper
  obtain ⟨r₀, hr₀⟩ := hshift
  obtain ⟨B, hB⟩ := hbdd
  let f : ℕ → ℝ := fun m ↦ u m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))
  let L_enn : ℝ≥0∞ :=
    Filter.limsup
      (fun m : ℕ ↦ ENNReal.ofReal (u m) * ((d + 1).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ (d + 1)))
      atTop
  have hL_ne_top : L_enn ≠ ⊤ := by
    have hB' : ∀ᶠ m : ℕ in atTop,
        ENNReal.ofReal (u m) * ((d + 1).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ (d + 1)) ≤
          ENNReal.ofReal (max B 0 * ((d + 1).factorial : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [← ennreal_ofReal_div_natCast_pow (hu_nonneg m) hm]
      apply ENNReal.ofReal_le_ofReal
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
      rw [div_le_iff₀ hm_pos]
      have h1 : u m ≤ max B 0 * (m : ℝ) ^ (d + 1) :=
        le_trans (hB m hm) (mul_le_mul_of_nonneg_right (le_max_left B 0) (by positivity))
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (d + 1).factorial)
      linarith
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (Filter.limsup_le_of_le (by isBoundedDefault) hB')
  let L : ℝ := L_enn.toReal
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_ofReal : ENNReal.ofReal L = L_enn := ENNReal.ofReal_toReal hL_ne_top
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hupper : ∀ᶠ n : ℕ in atTop, f n < L + ε := by
    have hlt : L_enn < ENNReal.ofReal (L + ε) := by
      rw [← hL_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt, eventually_ge_atTop 1] with n hn hn1
    rw [← ennreal_ofReal_div_natCast_pow (hu_nonneg n) hn1] at hn
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hn
  have hlower : ∀ᶠ n : ℕ in atTop, L - ε < f n := by
    by_cases hL0 : L ≤ 3 * ε / 4
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hf_nonneg : 0 ≤ f n :=
        div_nonneg (mul_nonneg (hu_nonneg n) (Nat.cast_nonneg _)) (by positivity)
      linarith
    · push Not at hL0
      have hη_scaled : Tendsto
          (fun m : ℕ ↦ η m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto
            (fun m : ℕ ↦ η m / (m : ℝ) ^ (d + 1) * ((d + 1).factorial : ℝ)) atTop (𝓝 0) := by
          simpa using hη.mul_const ((d + 1).factorial : ℝ)
        exact h1.congr fun m ↦ by ring
      have hη_ev : ∀ᶠ m : ℕ in atTop,
          η m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) < ε / 3 := by
        filter_upwards [hη_scaled.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))] with
          m hm
        exact hm
      have hL_gt : ENNReal.ofReal (L - ε / 3) < L_enn := by
        rw [← hL_ofReal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hfreq : ∃ᶠ m : ℕ in atTop,
          ENNReal.ofReal (L - ε / 3) <
            ENNReal.ofReal (u m) * ((d + 1).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ (d + 1)) :=
        Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hL_gt
      have hboth := hfreq.and_eventually ((eventually_ge_atTop (max M₀ 1)).and hη_ev)
      obtain ⟨m, hm_gt, ⟨hm_ge, hm_η⟩⟩ := hboth.exists
      have hm_ge1 : 1 ≤ m := le_trans (le_max_right M₀ 1) hm_ge
      have hm_geM0 : M₀ ≤ m := le_trans (le_max_left M₀ 1) hm_ge
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfm_gt : L - ε / 3 < f m := by
        rw [← ennreal_ofReal_div_natCast_pow (hu_nonneg m) hm_ge1] at hm_gt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp hm_gt
      have hratio : Tendsto (fun n : ℕ ↦ ((((n - r₀) / m * m : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1))
          atTop (𝓝 1) := by
        have hbase : Tendsto (fun n : ℕ ↦ (((n - r₀) / m * m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          have hlo : ∀ᶠ n : ℕ in atTop,
              1 - ((r₀ + m : ℕ) : ℝ) / (n : ℝ) ≤ (((n - r₀) / m * m : ℕ) : ℝ) / (n : ℝ) := by
            filter_upwards [eventually_ge_atTop (r₀ + m + 1)] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hrem : (n - r₀) % m < m := Nat.mod_lt _ (by omega)
            have hdiv_mul : (n - r₀) / m * m + (n - r₀) % m = n - r₀ := by
              rw [mul_comm]; exact Nat.div_add_mod (n - r₀) m
            have hnat : n ≤ (n - r₀) / m * m + (r₀ + m) := by omega
            have hreal : (n : ℝ) ≤ (((n - r₀) / m * m : ℕ) : ℝ) + ((r₀ + m : ℕ) : ℝ) := by
              exact_mod_cast hnat
            rw [sub_le_iff_le_add, ← add_div, one_le_div hn_pos]
            linarith
          have hhi : ∀ᶠ n : ℕ in atTop, (((n - r₀) / m * m : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hle : (n - r₀) / m * m ≤ n := by
              have h1 : (n - r₀) / m * m ≤ n - r₀ := Nat.div_mul_le_self (n - r₀) m
              omega
            exact (div_le_one hn_pos).mpr (by exact_mod_cast hle)
          have htlo : Tendsto (fun n : ℕ ↦ 1 - ((r₀ + m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
            have h0 : Tendsto (fun n : ℕ ↦ ((r₀ + m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
            simpa using tendsto_const_nhds.sub h0
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htlo tendsto_const_nhds hlo hhi
        simpa using hbase.pow (d + 1)
      have hcoeff_pos : 0 < L - 2 * ε / 3 := by linarith
      have hfactor_pos : (L - ε) / (L - 2 * ε / 3) < 1 := by
        rw [div_lt_one hcoeff_pos]; linarith
      have hratio_ev := hratio.eventually (Ioi_mem_nhds hfactor_pos)
      filter_upwards [hratio_ev, eventually_ge_atTop (r₀ + m)] with n hrat hn
      set q : ℕ := (n - r₀) / m
      have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
      have hqm_le : q * m ≤ n := by
        have h1 : q * m ≤ n - r₀ := Nat.div_mul_le_self (n - r₀) m
        omega
      set r : ℕ := n - q * m
      have hr_ge : r₀ ≤ r := by
        have h1 : q * m ≤ n - r₀ := Nat.div_mul_le_self (n - r₀) m
        omega
      have hn_eq : q * m + r = n := Nat.add_sub_of_le hqm_le
      have hu_ge : (q : ℝ) ^ (d + 1) * (u m - η m) ≤ u n := by
        calc
          (q : ℝ) ^ (d + 1) * (u m - η m) ≤ u (q * m) := hM₀ m hm_geM0 q hq_pos
          _ ≤ u (q * m + r) := hr₀ (q * m) r hr_ge
          _ = u n := by rw [hn_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfn_ge : (((q * m : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1) *
          (f m - η m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) ≤ f n := by
        have h1 := mul_le_mul_of_nonneg_right hu_ge
          (div_nonneg (Nat.cast_nonneg (d + 1).factorial) (pow_nonneg (le_of_lt hn_pos) (d + 1)))
        have hLHS :
            (q : ℝ) ^ (d + 1) * (u m - η m) * (((d + 1).factorial : ℝ) / (n : ℝ) ^ (d + 1)) =
              (((q * m : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1) *
                (f m - η m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) := by
          simp only [f, Nat.cast_mul, div_pow, mul_pow]
          field_simp [ne_of_gt hm_pos, ne_of_gt hn_pos]
        have hRHS : u n * (((d + 1).factorial : ℝ) / (n : ℝ) ^ (d + 1)) = f n := by
          simp only [f]; ring
        linarith
      have hdiff_gt : L - 2 * ε / 3 <
          f m - η m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) := by linarith
      have hprod_gt :
          L - ε < (((q * m : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1) * (L - 2 * ε / 3) := by
        have := (div_lt_iff₀ hcoeff_pos).mp hrat; linarith
      have hrat_nonneg : 0 ≤ (((q * m : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1) := by positivity
      have hmono :
          (((q * m : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1) * (L - 2 * ε / 3) ≤
            (((q * m : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1) *
              (f m - η m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) :=
        mul_le_mul_of_nonneg_left (le_of_lt hdiff_gt) hrat_nonneg
      linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hupper
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hlower
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₂ n (le_trans (le_max_right N₁ N₂) hn)],
    by linarith [hN₁ n (le_trans (le_max_left N₁ N₂) hn)]⟩

/-- Fekete limit-existence theorem for an `AdelicGradedSectionRing` with eventual nonzero small
sections and asymptotic $(d+1)$-superadditivity. -/
theorem tendsto_smallSectionLogCount_div_arakelovVol {A : Type*} [CommRing A] [NoZeroDivisors A]
    {d : ℕ} {R : AdelicGradedSectionRing A}
    (hsuper : IsAsymptoticallySuperadditive d R.smallSectionLogCount)
    (hevent : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∃ s ∈ R.smallSections r, s ≠ 0)
    (hfin : ennrealArakelovVol d R ≠ ⊤) :
    Tendsto
      (fun m : ℕ ↦ R.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)))
      atTop (𝓝 (arakelovVol d R)) := by
  obtain ⟨r₀, hr₀⟩ := hevent
  have hshift : ∃ r₁ : ℕ, ∀ m r : ℕ, r₁ ≤ r →
      R.smallSectionLogCount m ≤ R.smallSectionLogCount (m + r) :=
    ⟨r₀, fun m r hr ↦ R.smallSectionLogCount_le_add_of_exists_ne_zero (hr₀ r hr) m⟩
  have hbdd : ∃ B : ℝ, ∀ m : ℕ, 1 ≤ m → R.smallSectionLogCount m ≤ B * (m : ℝ) ^ (d + 1) := by
    have hvol1_pos : 0 < arakelovVol d R + 1 := by linarith [arakelovVol_nonneg d R]
    have hlt : ennrealArakelovVol d R < ENNReal.ofReal (arakelovVol d R + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
      rw [← arakelovVol_def]
      exact (ENNReal.ofReal_lt_ofReal_iff hvol1_pos).mpr (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt)
    let M₁ : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      R.smallSectionLogCount
    let B : ℝ := max (arakelovVol d R + 1) M₁
    refine ⟨B, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hfac_ge1 : (1 : ℝ) ≤ ((d + 1).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (d + 1))
    by_cases hmN : N ≤ m
    · have h1 := hN m hmN
      rw [← ennreal_ofReal_div_natCast_pow (R.smallSectionLogCount_nonneg m) hm] at h1
      have h2 := (ENNReal.ofReal_lt_ofReal_iff hvol1_pos).mp h1
      have h3 : R.smallSectionLogCount m * ((d + 1).factorial : ℝ) ≤
          (arakelovVol d R + 1) * (m : ℝ) ^ (d + 1) :=
        le_of_lt ((div_lt_iff₀ hm_pos).mp h2)
      have h4 : R.smallSectionLogCount m ≤ R.smallSectionLogCount m * ((d + 1).factorial : ℝ) :=
        le_mul_of_one_le_right (R.smallSectionLogCount_nonneg m) hfac_ge1
      have h5 : (arakelovVol d R + 1) * (m : ℝ) ^ (d + 1) ≤ B * (m : ℝ) ^ (d + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hm_pos)
      linarith
    · have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have h1 : R.smallSectionLogCount m ≤ M₁ := Finset.le_sup' R.smallSectionLogCount hm_mem
      have h2 : M₁ ≤ B := le_max_right _ _
      have hpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (d + 1) := one_le_pow₀ (by exact_mod_cast hm)
      have hB_nonneg : 0 ≤ B := le_trans (le_of_lt hvol1_pos) (le_max_left _ _)
      nlinarith
  exact tendsto_div_pow_of_isAsymptoticallySuperadditive
    R.smallSectionLogCount_nonneg hsuper hshift hbdd

end FeketeSuperadditivity

section HomogeneityAndMonotonicity

variable {A : Type*} [CommRing A]

/-- Unconditional upper bound for Veronese scaling:
$\widehat{\mathrm{vol}}(d, R^{[a]}) \le a^{d+1} \widehat{\mathrm{vol}}(d, R)$ for all $a > 0$. -/
theorem ennrealArakelovVol_veronese_le (d : ℕ) (R : AdelicGradedSectionRing A)
    {a : ℕ} (ha : 0 < a) :
    ennrealArakelovVol d (R.veronese a) ≤ (a : ℝ≥0∞) ^ (d + 1) * ennrealArakelovVol d R := by
  let f : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (R.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
      ((m : ℝ≥0∞) ^ (d + 1))
  have ha_ne0 : (a : ℝ≥0∞) ^ (d + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha))
  have ha_ne_top : (a : ℝ≥0∞) ^ (d + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top a)
  have hev :
      (fun m : ℕ ↦
        ENNReal.ofReal ((R.veronese a).smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
          ((m : ℝ≥0∞) ^ (d + 1))) =ᶠ[atTop]
      (fun m : ℕ ↦ (a : ℝ≥0∞) ^ (d + 1) * f (a * m)) := by
    filter_upwards [eventually_ge_atTop 1] with m _
    simp only [f, AdelicGradedSectionRing.veronese_smallSectionLogCount, Nat.cast_mul, mul_pow]
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl ha_ne0) (Or.inl ha_ne_top)]
    calc
      ((m : ℝ≥0∞) ^ (d + 1))⁻¹ *
          (ENNReal.ofReal (R.smallSectionLogCount (a * m)) * ↑(d + 1).factorial)
          = ((a : ℝ≥0∞) ^ (d + 1) * ((a : ℝ≥0∞) ^ (d + 1))⁻¹) *
              (((m : ℝ≥0∞) ^ (d + 1))⁻¹ *
                (ENNReal.ofReal (R.smallSectionLogCount (a * m)) * ↑(d + 1).factorial)) := by
            rw [ENNReal.mul_inv_cancel ha_ne0 ha_ne_top, one_mul]
      _ = (a : ℝ≥0∞) ^ (d + 1) *
            (((a : ℝ≥0∞) ^ (d + 1))⁻¹ * ((m : ℝ≥0∞) ^ (d + 1))⁻¹ *
              (ENNReal.ofReal (R.smallSectionLogCount (a * m)) * ↑(d + 1).factorial)) := by ring
  rw [ennrealArakelovVol_def, Filter.limsup_congr hev, ennreal_limsup_const_mul ha_ne0 ha_ne_top]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have htend : Tendsto (fun m : ℕ ↦ a * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by nlinarith⟩
  exact ennreal_limsup_comp_le htend

/-- **Positive $(d+1)$-Homogeneity Theorem**: for any positive integer $a$, if either
$\widehat{\mathrm{vol}}(d, R) = 0$ or $R$ has nonzero small sections in all sufficiently large
degrees, then $\widehat{\mathrm{vol}}(d, R^{[a]}) = a^{d+1} \widehat{\mathrm{vol}}(d, R)$. -/
theorem ennrealArakelovVol_veronese [NoZeroDivisors A] (d : ℕ) (R : AdelicGradedSectionRing A)
    {a : ℕ} (ha : 0 < a)
    (hcond : ennrealArakelovVol d R = 0 ∨
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∃ s ∈ R.smallSections r, s ≠ 0) :
    ennrealArakelovVol d (R.veronese a) = (a : ℝ≥0∞) ^ (d + 1) * ennrealArakelovVol d R := by
  apply le_antisymm (ennrealArakelovVol_veronese_le d R ha)
  rcases hcond with h0 | ⟨r₀, hr₀⟩
  · rw [h0, mul_zero]; exact zero_le
  · have ha_ne0 : (a : ℝ≥0∞) ^ (d + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha))
    have ha_ne_top : (a : ℝ≥0∞) ^ (d + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top a)
    let mOf : ℕ → ℕ := fun n ↦ (n + r₀ + a - 1) / a
    have hmOf_tend : Tendsto mOf atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨a * b, fun n hn ↦ by
        dsimp [mOf]
        exact (Nat.le_div_iff_mul_le ha).mpr (by have : b * a = a * b := mul_comm b a; omega)⟩
    have hratio : Tendsto (fun n : ℕ ↦ (((a * mOf n : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1))
        atTop (𝓝 1) := by
      have hbase : Tendsto (fun n : ℕ ↦ ((a * mOf n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have hlo : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ((a * mOf n : ℕ) : ℝ) / (n : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hge : n + r₀ ≤ a * mOf n := by
            dsimp [mOf]
            have hmod := Nat.div_add_mod (n + r₀ + a - 1) a
            have hlt := Nat.mod_lt (n + r₀ + a - 1) ha
            omega
          exact (one_le_div hn_pos).mpr (by exact_mod_cast (by omega : n ≤ a * mOf n))
        have hhi : ∀ᶠ n : ℕ in atTop,
            ((a * mOf n : ℕ) : ℝ) / (n : ℝ) ≤ 1 + ((r₀ + a : ℕ) : ℝ) / (n : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hle : a * mOf n ≤ n + r₀ + a := by
            dsimp [mOf]
            have h1 : a * ((n + r₀ + a - 1) / a) ≤ n + r₀ + a - 1 := Nat.mul_div_le _ _
            omega
          rw [div_le_iff₀ hn_pos, add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hn_pos)]
          exact_mod_cast (by omega : a * mOf n ≤ n + (r₀ + a))
        have hthi : Tendsto (fun n : ℕ ↦ 1 + ((r₀ + a : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ ↦ ((r₀ + a : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.add h0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hthi hlo hhi
      simpa using hbase.pow (d + 1)
    let f : ℕ → ℝ≥0∞ := fun n ↦
      ENNReal.ofReal (R.smallSectionLogCount n) * ((d + 1).factorial : ℝ≥0∞) /
        ((n : ℝ≥0∞) ^ (d + 1))
    let g : ℕ → ℝ≥0∞ := fun m ↦
      ENNReal.ofReal ((R.veronese a).smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
        ((m : ℝ≥0∞) ^ (d + 1))
    have hpt : ∀ᶠ n : ℕ in atTop,
        (a : ℝ≥0∞) ^ (d + 1) * f n ≤
          ENNReal.ofReal ((((a * mOf n : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1)) * g (mOf n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hm_ge : n + r₀ ≤ a * mOf n := by
        dsimp [mOf]
        have hmod := Nat.div_add_mod (n + r₀ + a - 1) a
        have hlt := Nat.mod_lt (n + r₀ + a - 1) ha
        omega
      have hmOf_pos : 1 ≤ mOf n := by
        by_contra h0
        have : mOf n = 0 := by omega
        rw [this, mul_zero] at hm_ge; omega
      have hmono_log : R.smallSectionLogCount n ≤ R.smallSectionLogCount (a * mOf n) := by
        have hr_ge : r₀ ≤ a * mOf n - n := by omega
        have heq : n + (a * mOf n - n) = a * mOf n := Nat.add_sub_of_le (by omega)
        simpa [heq] using R.smallSectionLogCount_le_add_of_exists_ne_zero (hr₀ _ hr_ge) n
      have h1 : (a : ℝ≥0∞) ^ (d + 1) * f n =
          ENNReal.ofReal ((a : ℝ) ^ (d + 1) *
            (R.smallSectionLogCount n * ((d + 1).factorial : ℝ) / (n : ℝ) ^ (d + 1))) := by
        simp only [f]
        rw [← ennreal_ofReal_div_natCast_pow (R.smallSectionLogCount_nonneg n) hn,
          ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg a) _),
          ENNReal.ofReal_pow (Nat.cast_nonneg a), ENNReal.ofReal_natCast]
      have h2 : ENNReal.ofReal ((((a * mOf n : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1)) * g (mOf n) =
          ENNReal.ofReal ((((a * mOf n : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1) *
            (R.smallSectionLogCount (a * mOf n) * ((d + 1).factorial : ℝ) /
              ((mOf n : ℝ) ^ (d + 1)))) := by
        simp only [g, AdelicGradedSectionRing.veronese_smallSectionLogCount]
        rw [← ennreal_ofReal_div_natCast_pow (R.smallSectionLogCount_nonneg _) hmOf_pos,
          ← ENNReal.ofReal_mul (by positivity)]
      rw [h1, h2]
      apply ENNReal.ofReal_le_ofReal
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmOf_real_pos : (0 : ℝ) < (mOf n : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_real_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      have hcancel :
          (((a * mOf n : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1) *
            (R.smallSectionLogCount (a * mOf n) * ((d + 1).factorial : ℝ) /
              ((mOf n : ℝ) ^ (d + 1))) =
          (a : ℝ) ^ (d + 1) *
            (R.smallSectionLogCount (a * mOf n) * ((d + 1).factorial : ℝ) / (n : ℝ) ^ (d + 1)) := by
        rw [Nat.cast_mul, div_pow, mul_pow]
        field_simp [ne_of_gt hn_pos, ne_of_gt hmOf_real_pos, ne_of_gt ha_real_pos]
      rw [hcancel]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmono_log (Nat.cast_nonneg _)) (by positivity))
        (by positivity)
    have hratio_enn :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((((a * mOf n : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1)))
          atTop (𝓝 1) := by
      simpa [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp hratio
    have hstep :
        Filter.limsup (fun n ↦ (a : ℝ≥0∞) ^ (d + 1) * f n) atTop ≤
          Filter.limsup (fun n ↦ g (mOf n)) atTop := by
      by_cases hg_top : Filter.limsup (fun n ↦ g (mOf n)) atTop = ⊤
      · rw [hg_top]; exact le_top
      · calc
          Filter.limsup (fun n ↦ (a : ℝ≥0∞) ^ (d + 1) * f n) atTop
              ≤ Filter.limsup
                  (fun n ↦ ENNReal.ofReal ((((a * mOf n : ℕ) : ℝ) / (n : ℝ)) ^ (d + 1)) * g (mOf n))
                  atTop := Filter.limsup_le_limsup hpt
          _ ≤ 1 * Filter.limsup (fun n ↦ g (mOf n)) atTop :=
              ennreal_limsup_tendsto_mul_le hratio_enn ENNReal.one_ne_top hg_top
          _ = Filter.limsup (fun n ↦ g (mOf n)) atTop := one_mul _
    rw [ennrealArakelovVol_def, ennrealArakelovVol_def]
    calc
      (a : ℝ≥0∞) ^ (d + 1) * Filter.limsup f atTop
          = Filter.limsup (fun n ↦ (a : ℝ≥0∞) ^ (d + 1) * f n) atTop :=
            (ennreal_limsup_const_mul ha_ne0 ha_ne_top f).symm
      _ ≤ Filter.limsup (fun n ↦ g (mOf n)) atTop := hstep
      _ ≤ Filter.limsup g atTop := ennreal_limsup_comp_le hmOf_tend

theorem arakelovVol_veronese [NoZeroDivisors A] (d : ℕ) (R : AdelicGradedSectionRing A)
    {a : ℕ} (ha : 0 < a)
    (hcond : ennrealArakelovVol d R = 0 ∨
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∃ s ∈ R.smallSections r, s ≠ 0) :
    arakelovVol d (R.veronese a) = (a : ℝ) ^ (d + 1) * arakelovVol d R := by
  rw [arakelovVol_def, arakelovVol_def, ennrealArakelovVol_veronese d R ha hcond,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem arakelovVol_veronese_of_coprime [NoZeroDivisors A] (d : ℕ) (R : AdelicGradedSectionRing A)
    {a p q : ℕ} (ha : 0 < a) (hp : 0 < p) (hcop : Nat.Coprime p q)
    (hsp : ∃ s ∈ R.smallSections p, s ≠ 0) (hsq : ∃ t ∈ R.smallSections q, t ≠ 0) :
    arakelovVol d (R.veronese a) = (a : ℝ) ^ (d + 1) * arakelovVol d R :=
  arakelovVol_veronese d R ha
    (Or.inr ⟨p * q, R.exists_ne_zero_smallSection_of_coprime hp hcop hsp hsq⟩)

/-- **Rational $(d+1)$-Homogeneity Theorem**: if $R^{[p]}$ and $S^{[q]}$ have identical
small-section log-counts (representing $q \overline{M} \equiv p \overline{L}$), then
$\widehat{\mathrm{vol}}(d, S) = (p / q)^{d+1} \widehat{\mathrm{vol}}(d, R)$. -/
theorem arakelovVol_rational_homog {B : Type*} [CommRing B] [NoZeroDivisors A] [NoZeroDivisors B]
    (d : ℕ) (R : AdelicGradedSectionRing A) (S : AdelicGradedSectionRing B)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hR : ennrealArakelovVol d R = 0 ∨
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∃ s ∈ R.smallSections r, s ≠ 0)
    (hS : ennrealArakelovVol d S = 0 ∨
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∃ s ∈ S.smallSections r, s ≠ 0)
    (heq : ∀ m : ℕ, (R.veronese p).smallSectionLogCount m = (S.veronese q).smallSectionLogCount m) :
    arakelovVol d S = ((p : ℝ) / (q : ℝ)) ^ (d + 1) * arakelovVol d R := by
  have hvol_eq : arakelovVol d (R.veronese p) = arakelovVol d (S.veronese q) := by
    simp only [arakelovVol_def, ennrealArakelovVol_def, heq]
  rw [arakelovVol_veronese d R hp hR, arakelovVol_veronese d S hq hS] at hvol_eq
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ (d + 1) := pow_pos (Nat.cast_pos.mpr hq) _
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (ne_of_gt hq_pos)]
  linarith

/-- **Effective-Injection Monotonicity Theorem**: any graded norm-nonincreasing $\mathbb{Z}$-linear
embedding $R_1 \hookrightarrow R_2$ satisfies
$\widehat{\mathrm{vol}}(d, R_1) \le \widehat{\mathrm{vol}}(d, R_2)$. -/
theorem ennrealArakelovVol_mono_of_embedding {B : Type*} [CommRing B] (d : ℕ)
    {R₁ : AdelicGradedSectionRing A} {R₂ : AdelicGradedSectionRing B}
    (e : GradedNormedEmbedding R₁ R₂) :
    ennrealArakelovVol d R₁ ≤ ennrealArakelovVol d R₂ := by
  classical
  have hlog : ∀ m : ℕ, R₁.smallSectionLogCount m ≤ R₂.smallSectionLogCount m := by
    intro m
    let φ : A → B := fun s ↦ if hs : s ∈ R₁.sections m then (e.map m ⟨s, hs⟩ : B) else 0
    have hsub : φ '' R₁.smallSections m ⊆ R₂.smallSections m := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨hsM, hsn⟩ := (R₁.mem_smallSections_iff m s).mp hs
      simp only [φ, hsM, ↓reduceDIte]
      exact (R₂.mem_smallSections_iff m _).mpr ⟨(e.map m ⟨s, hsM⟩).2, le_trans (e.norm_le m _) hsn⟩
    have hinj : Set.InjOn φ (R₁.smallSections m) := by
      intro s₁ hs₁ s₂ hs₂ heq
      obtain ⟨hs₁M, _⟩ := (R₁.mem_smallSections_iff m s₁).mp hs₁
      obtain ⟨hs₂M, _⟩ := (R₁.mem_smallSections_iff m s₂).mp hs₂
      simp only [φ, hs₁M, hs₂M, ↓reduceDIte] at heq
      exact congrArg Subtype.val (e.injective m (Subtype.ext heq))
    have hcard : (R₁.smallSections m).ncard ≤ (R₂.smallSections m).ncard := by
      have hfin₁ := R₁.finite_smallSections m
      have hfin₂ := R₂.finite_smallSections m
      rw [Set.ncard_eq_toFinset_card _ hfin₁, Set.ncard_eq_toFinset_card _ hfin₂]
      rw [← Finset.card_image_of_injOn (s := hfin₁.toFinset) (f := φ)
        (fun s₁ hs₁ s₂ hs₂ h ↦ hinj (hfin₁.mem_toFinset.mp hs₁) (hfin₁.mem_toFinset.mp hs₂) h)]
      refine Finset.card_le_card fun b hb ↦ ?_
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      exact hfin₂.mem_toFinset.mpr (hsub ⟨a, hfin₁.mem_toFinset.mp ha, rfl⟩)
    rw [AdelicGradedSectionRing.smallSectionLogCount_def,
      AdelicGradedSectionRing.smallSectionLogCount_def]
    exact Real.log_le_log (by exact_mod_cast R₁.one_le_ncard_smallSections m)
      (by exact_mod_cast hcard)
  rw [ennrealArakelovVol_def, ennrealArakelovVol_def]
  refine Filter.limsup_le_limsup (Eventually.of_forall fun m ↦ ?_)
  exact ENNReal.div_le_div_right
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hlog m)) zero_le) _

theorem arakelovVol_mono_of_embedding {B : Type*} [CommRing B] (d : ℕ)
    {R₁ : AdelicGradedSectionRing A} {R₂ : AdelicGradedSectionRing B}
    (e : GradedNormedEmbedding R₁ R₂) (hfin : ennrealArakelovVol d R₂ ≠ ⊤) :
    arakelovVol d R₁ ≤ arakelovVol d R₂ := by
  rw [arakelovVol_def, arakelovVol_def]
  exact ENNReal.toReal_mono hfin (ennrealArakelovVol_mono_of_embedding d e)

end HomogeneityAndMonotonicity

section ConstantMetricTwist

variable {A : Type*} [CommRing A]

/-- **Exact $\chi$-Volume Constant-Metric Shift Formula**: whenever the geometric volume limit
$\frac{r_m d!}{m^d} \to g$ exists,
$\widehat{\mathrm{vol}}_{\chi}(d, R(0, c)) =
  \widehat{\mathrm{vol}}_{\chi}(d, R) + (d + 1) c \, g$. -/
theorem erealArakelovChiVol_twistMetric {d : ℕ} {R : AdelicGradedSectionRing A} {g : ℝ}
    (hg : Tendsto (fun m : ℕ ↦ (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 g))
    (c : ℝ) :
    erealArakelovChiVol d (R.twistMetric c) =
      erealArakelovChiVol d R + (((d + 1 : ℝ) * c * g : ℝ) : EReal) := by
  let f : ℕ → ℝ := fun m ↦ R.arakelovEulerChar m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))
  let s : ℕ → ℝ := fun m ↦ (d + 1 : ℝ) * c * ((R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
  have hs_tend : Tendsto (fun m ↦ (s m : EReal)) atTop (𝓝 (((d + 1 : ℝ) * c * g : ℝ) : EReal)) := by
    have hs_real : Tendsto s atTop (𝓝 ((d + 1 : ℝ) * c * g)) := hg.const_mul ((d + 1 : ℝ) * c)
    exact (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hs_real
  have hev :
      (fun m : ℕ ↦
        (((R.twistMetric c).arakelovEulerChar m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) :
          ℝ) : EReal)) =ᶠ[atTop]
      (fun m : ℕ ↦ (f m : EReal) + (s m : EReal)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← EReal.coe_add]
    congr 1
    rw [R.twistMetric_arakelovEulerChar c m]
    simp only [f, s, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [pow_succ]
    field_simp [ne_of_gt hm_pos]
  rw [erealArakelovChiVol_def, Filter.limsup_congr hev]
  have h1 :
      Filter.limsup (fun m ↦ (f m : EReal) + (s m : EReal)) atTop ≤
        erealArakelovChiVol d R + (((d + 1 : ℝ) * c * g : ℝ) : EReal) := by
    rw [erealArakelovChiVol_def]
    calc
      Filter.limsup (fun m ↦ (f m : EReal) + (s m : EReal)) atTop
          ≤ Filter.limsup (fun m ↦ (f m : EReal)) atTop +
              Filter.limsup (fun m ↦ (s m : EReal)) atTop :=
            EReal.limsup_add_le (by rw [hs_tend.limsup_eq]; exact Or.inr (EReal.coe_ne_top _))
              (by rw [hs_tend.limsup_eq]; exact Or.inr (EReal.coe_ne_bot _))
      _ = Filter.limsup (fun m ↦ (f m : EReal)) atTop + (((d + 1 : ℝ) * c * g : ℝ) : EReal) := by
            rw [hs_tend.limsup_eq]
  have h2 :
      erealArakelovChiVol d R ≤
        Filter.limsup (fun m ↦ (f m : EReal) + (s m : EReal)) atTop +
          ((-((d + 1 : ℝ) * c * g) : ℝ) : EReal) := by
    have hns_tend :
        Tendsto (fun m ↦ ((-s m : ℝ) : EReal)) atTop (𝓝 ((-((d +
          1 : ℝ) * c * g) : ℝ) : EReal)) := by
      have hneg : Tendsto (fun m ↦ -s m) atTop (𝓝 (-((d + 1 : ℝ) * c * g))) :=
        (hg.const_mul ((d + 1 : ℝ) * c)).neg
      exact (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hneg
    have hcongr :
        (fun m : ℕ ↦ (f m : EReal)) =
          (fun m : ℕ ↦ ((f m : EReal) + (s m : EReal)) + ((-s m : ℝ) : EReal)) := by
      ext m; rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    rw [erealArakelovChiVol_def, hcongr]
    calc
      Filter.limsup (fun m ↦ ((f m : EReal) + (s m : EReal)) + ((-s m : ℝ) : EReal)) atTop
          ≤ Filter.limsup (fun m ↦ (f m : EReal) + (s m : EReal)) atTop +
              Filter.limsup (fun m ↦ ((-s m : ℝ) : EReal)) atTop :=
            EReal.limsup_add_le (by rw [hns_tend.limsup_eq]; exact Or.inr (EReal.coe_ne_top _))
              (by rw [hns_tend.limsup_eq]; exact Or.inr (EReal.coe_ne_bot _))
      _ = Filter.limsup (fun m ↦ (f m : EReal) + (s m : EReal)) atTop +
            ((-((d + 1 : ℝ) * c * g) : ℝ) : EReal) := by
          rw [hns_tend.limsup_eq]
  apply le_antisymm h1
  have hadd :
      erealArakelovChiVol d R + (((d + 1 : ℝ) * c * g : ℝ) : EReal) ≤
        Filter.limsup (fun m ↦ (f m : EReal) + (s m : EReal)) atTop +
          ((-((d + 1 : ℝ) * c * g) : ℝ) : EReal) + (((d + 1 : ℝ) * c * g : ℝ) : EReal) :=
    add_le_add_left h2 _
  have hcancel :
      Filter.limsup (fun m ↦ (f m : EReal) + (s m : EReal)) atTop +
        ((-((d + 1 : ℝ) * c * g) : ℝ) : EReal) + (((d + 1 : ℝ) * c * g : ℝ) : EReal) =
      Filter.limsup (fun m ↦ (f m : EReal) + (s m : EReal)) atTop := by
    rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
  rwa [hcancel] at hadd

theorem arakelovChiVol_twistMetric {d : ℕ} {R : AdelicGradedSectionRing A} {g : ℝ}
    (hg : Tendsto (fun m : ℕ ↦ (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 g))
    (hbot : erealArakelovChiVol d R ≠ ⊥) (htop : erealArakelovChiVol d R ≠ ⊤) (c : ℝ) :
    arakelovChiVol d (R.twistMetric c) = arakelovChiVol d R + (d + 1 : ℝ) * c * g := by
  rw [arakelovChiVol_def, arakelovChiVol_def, erealArakelovChiVol_twistMetric hg c,
    EReal.toReal_add htop hbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]

/-- Monotonicity of `ennrealArakelovVol` under constant-metric twists. -/
theorem ennrealArakelovVol_twistMetric_mono (d : ℕ) (R : AdelicGradedSectionRing A)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    ennrealArakelovVol d (R.twistMetric c₁) ≤ ennrealArakelovVol d (R.twistMetric c₂) := by
  rw [ennrealArakelovVol_def, ennrealArakelovVol_def]
  refine Filter.limsup_le_limsup (Eventually.of_forall fun m ↦ ?_)
  exact ENNReal.div_le_div_right
    (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (R.twistMetric_smallSectionLogCount_mono hc m)) zero_le) _

/-- Universal metric-scaling upper bound for $c \ge 0$:
$\widehat{\mathrm{vol}}(d, R(0, c)) \le \widehat{\mathrm{vol}}(d, R) +
  (d + 1) c \, \mathrm{vol}_{\mathrm{geom}}(d, R)$. -/
theorem ennrealArakelovVol_twistMetric_le (d : ℕ) (R : AdelicGradedSectionRing A)
    {c : ℝ} (hc : 0 ≤ c) :
    ennrealArakelovVol d (R.twistMetric c) ≤
      ennrealArakelovVol d R + ENNReal.ofReal ((d + 1 : ℝ) * c) * ennrealGeomVol d R := by
  by_cases hc0 : c = 0
  · subst hc0
    have heq : ennrealArakelovVol d (R.twistMetric 0) = ennrealArakelovVol d R := by
      simp only [ennrealArakelovVol_def, AdelicGradedSectionRing.smallSectionLogCount_def]
      congr 1; ext m
      have hs : (R.twistMetric 0).smallSections m = R.smallSections m := by
        ext s; simp [AdelicGradedSectionRing.mem_smallSections_iff]
      rw [hs]
    rw [heq]; exact le_self_add
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hev_log : ∀ m : ℕ, 1 ≤ m →
      Real.log (Nat.ceil (2 * Real.exp ((m : ℝ) * c)) : ℝ) ≤ (m : ℝ) * c + Real.log 3 := by
    intro m _
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((m : ℝ) * c) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg m) hc)
    have hceil_le : (Nat.ceil (2 * Real.exp ((m : ℝ) * c)) : ℝ) ≤ 3 * Real.exp ((m : ℝ) * c) := by
      have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * Real.exp ((m : ℝ) * c))
      linarith
    have hceil_pos : (0 : ℝ) < (Nat.ceil (2 * Real.exp ((m : ℝ) * c)) : ℝ) :=
      lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    calc
      Real.log (Nat.ceil (2 * Real.exp ((m : ℝ) * c)) : ℝ)
          ≤ Real.log (3 * Real.exp ((m : ℝ) * c)) := Real.log_le_log hceil_pos hceil_le
      _ = Real.log 3 + (m : ℝ) * c := by
          rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      _ = (m : ℝ) * c + Real.log 3 := add_comm _ _
  have hpt : ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal ((R.twistMetric c).smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
          ((m : ℝ≥0∞) ^ (d + 1)) ≤
        ENNReal.ofReal (R.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1)) +
          (ENNReal.ofReal ((d + 1 : ℝ) * c) +
            ENNReal.ofReal (((d + 1 : ℝ) * Real.log 3) / (m : ℝ))) *
            ((R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle1 := R.twistMetric_smallSectionLogCount_le hc m
    have hle2 := hev_log m hm
    have hcomb : (R.twistMetric c).smallSectionLogCount m ≤
        R.smallSectionLogCount m + (R.rank m : ℝ) * ((m : ℝ) * c + Real.log 3) := by
      have hmul := mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg (R.rank m))
      linarith
    have hrewL := ennreal_ofReal_div_natCast_pow ((R.twistMetric c).smallSectionLogCount_nonneg m)
      (c := (d + 1).factorial) (k := d + 1) hm
    have hrewR1 := ennreal_ofReal_div_natCast_pow (R.smallSectionLogCount_nonneg m)
      (c := (d + 1).factorial) (k := d + 1) hm
    have hrewR2 :
        (ENNReal.ofReal ((d + 1 : ℝ) * c) +
          ENNReal.ofReal (((d + 1 : ℝ) * Real.log 3) / (m : ℝ))) *
          ((R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)) =
        ENNReal.ofReal
          (((R.rank m : ℝ) * ((m : ℝ) * c + Real.log 3)) *
            ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) := by
      have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hadd := ENNReal.ofReal_add (by positivity : 0 ≤ (d + 1 : ℝ) * c)
        (by positivity : 0 ≤ ((d + 1 : ℝ) * Real.log 3) / (m : ℝ))
      rw [← hadd]
      have hgeom := ennreal_ofReal_div_natCast_pow (Nat.cast_nonneg (R.rank m))
        (c := d.factorial) (k := d) hm
      rw [ENNReal.ofReal_natCast] at hgeom
      rw [← hgeom, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      field_simp [ne_of_gt hm_pos]
    have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hterm2_nonneg :
        0 ≤ ((R.rank m : ℝ) * ((m : ℝ) * c + Real.log 3)) * ((d + 1).factorial : ℝ) /
          ((m : ℝ) ^ (d + 1)) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hc) hlog3_nonneg))
        (Nat.cast_nonneg _)) (by positivity)
    rw [← hrewL, ← hrewR1, hrewR2, ← ENNReal.ofReal_add
      (div_nonneg (mul_nonneg (R.smallSectionLogCount_nonneg m) (Nat.cast_nonneg _))
        (by positivity)) hterm2_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcomb (Nat.cast_nonneg (d + 1).factorial))
      (pow_nonneg (le_of_lt hm_pos) (d + 1))
    have hsplit :
        (R.smallSectionLogCount m + (R.rank m : ℝ) * ((m : ℝ) * c + Real.log 3)) *
            ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) =
          R.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) +
            (R.rank m : ℝ) * ((m : ℝ) * c + Real.log 3) * ((d + 1).factorial : ℝ) /
              ((m : ℝ) ^ (d + 1)) := by ring
    linarith
  have hcoeff_tend :
      Tendsto
        (fun m : ℕ ↦
          ENNReal.ofReal ((d + 1 : ℝ) * c) +
            ENNReal.ofReal (((d + 1 : ℝ) * Real.log 3) / (m : ℝ)))
        atTop (𝓝 (ENNReal.ofReal ((d + 1 : ℝ) * c))) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((d + 1 : ℝ) * Real.log 3) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h0_enn :
        Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((d + 1 : ℝ) * Real.log 3) / (m : ℝ)))
          atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h0
    simpa using tendsto_const_nhds.add h0_enn
  rw [ennrealArakelovVol_def, ennrealArakelovVol_def, ennrealGeomVol_def]
  calc
    Filter.limsup
        (fun m : ℕ ↦ ENNReal.ofReal ((R.twistMetric c).smallSectionLogCount m) *
          ((d + 1).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ (d + 1))) atTop
        ≤ Filter.limsup
            (fun m : ℕ ↦
              ENNReal.ofReal (R.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
                  ((m : ℝ≥0∞) ^ (d + 1)) +
                (ENNReal.ofReal ((d + 1 : ℝ) * c) +
                  ENNReal.ofReal (((d + 1 : ℝ) * Real.log 3) / (m : ℝ))) *
                  ((R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d))) atTop :=
      Filter.limsup_le_limsup hpt
    _ ≤ Filter.limsup
          (fun m : ℕ ↦ ENNReal.ofReal (R.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1))) atTop +
        Filter.limsup
          (fun m : ℕ ↦
            (ENNReal.ofReal ((d + 1 : ℝ) * c) +
              ENNReal.ofReal (((d + 1 : ℝ) * Real.log 3) / (m : ℝ))) *
              ((R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d))) atTop :=
      ennreal_limsup_add_le _ _
    _ ≤ Filter.limsup
          (fun m : ℕ ↦ ENNReal.ofReal (R.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1))) atTop +
        ENNReal.ofReal ((d + 1 : ℝ) * c) *
          Filter.limsup
            (fun m : ℕ ↦ (R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)) atTop := by
      gcongr
      by_cases hgeom_top :
          Filter.limsup (fun m : ℕ ↦ (R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d))
            atTop = ⊤
      · rw [hgeom_top, ENNReal.mul_top]
        · exact le_top
        · exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) hc_pos))
      · exact ennreal_limsup_tendsto_mul_le hcoeff_tend ENNReal.ofReal_ne_top hgeom_top

/-- Global Lipschitz bound for arithmetic volume under constant-metric twists:
$|\widehat{\mathrm{vol}}(d, R(0, c_1)) - \widehat{\mathrm{vol}}(d, R(0, c_2))| \le
  (d + 1) |c_1 - c_2| \mathrm{vol}_{\mathrm{geom}}(d, R)$. -/
theorem abs_arakelovVol_twistMetric_sub_le (d : ℕ) (R : AdelicGradedSectionRing A)
    (hgeom : ennrealGeomVol d R ≠ ⊤)
    (hfin : ∀ c : ℝ, ennrealArakelovVol d (R.twistMetric c) ≠ ⊤) (c₁ c₂ : ℝ) :
    |arakelovVol d (R.twistMetric c₁) - arakelovVol d (R.twistMetric c₂)| ≤
      (d + 1 : ℝ) * |c₁ - c₂| * geomVol d R := by
  have hstep : ∀ a b : ℝ, a ≤ b →
      arakelovVol d (R.twistMetric b) - arakelovVol d (R.twistMetric a) ≤
        (d + 1 : ℝ) * (b - a) * geomVol d R := by
    intro a b hab
    have hcongr : ennrealArakelovVol d (R.twistMetric b) =
        ennrealArakelovVol d ((R.twistMetric a).twistMetric (b - a)) := by
      simp only [ennrealArakelovVol_def, AdelicGradedSectionRing.smallSectionLogCount_def]
      congr 1; ext m
      rw [R.twistMetric_twistMetric_smallSections a (b - a) m, add_sub_cancel]
    have hgeom_eq : ennrealGeomVol d (R.twistMetric a) = ennrealGeomVol d R := by
      simp only [ennrealGeomVol_def, AdelicGradedSectionRing.twistMetric_rank]
    have hle := ennrealArakelovVol_twistMetric_le d (R.twistMetric a) (sub_nonneg.mpr hab)
    rw [← hcongr, hgeom_eq] at hle
    have hfin_rhs :
        ennrealArakelovVol d (R.twistMetric a) +
          ENNReal.ofReal ((d + 1 : ℝ) * (b - a)) * ennrealGeomVol d R ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hfin a, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgeom⟩
    have hreal := ENNReal.toReal_mono hfin_rhs hle
    rw [ENNReal.toReal_add (hfin a) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgeom),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    simp only [arakelovVol_def, geomVol_def]
    linarith
  rcases le_total c₁ c₂ with hle | hle
  · have hmono : arakelovVol d (R.twistMetric c₁) ≤ arakelovVol d (R.twistMetric c₂) :=
      ENNReal.toReal_mono (hfin c₂) (ennrealArakelovVol_twistMetric_mono d R hle)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hstep c₁ c₂ hle
  · have hmono : arakelovVol d (R.twistMetric c₂) ≤ arakelovVol d (R.twistMetric c₁) :=
      ENNReal.toReal_mono (hfin c₁) (ennrealArakelovVol_twistMetric_mono d R hle)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hstep c₂ c₁ hle

/-- **Exact Constant-Metric Twist Identity** for $\chi$-tight (arithmetically nef) graded section
rings: if $\widehat{\mathrm{vol}}_{\chi}(d, R) = \widehat{\mathrm{vol}}(d, R)$, then for every
$c \ge 0$,
$\widehat{\mathrm{vol}}(d, R(0, c)) =
  \widehat{\mathrm{vol}}(d, R) + (d + 1) c \, \mathrm{vol}_{\mathrm{geom}}(d, R)$. -/
theorem arakelovVol_twistMetric_eq_of_chiVol_eq {d : ℕ} {R : AdelicGradedSectionRing A} {g : ℝ}
    (hg_nonneg : 0 ≤ g)
    (hg : Tendsto (fun m : ℕ ↦ (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 g))
    (hdist : HasControlledDistortion d R)
    (hrank : ∀ᶠ m in atTop, 1 ≤ R.rank m)
    (hfin : ennrealArakelovVol d R ≠ ⊤)
    (hchi_bot : erealArakelovChiVol d R ≠ ⊥)
    (hchi_eq : arakelovChiVol d R = arakelovVol d R)
    {c : ℝ} (hc : 0 ≤ c) :
    arakelovVol d (R.twistMetric c) = arakelovVol d R + (d + 1 : ℝ) * c * g := by
  have hgeom_eq : ennrealGeomVol d R = ENNReal.ofReal g := ennrealGeomVol_eq_of_tendsto hg
  have hgeom_ne_top : ennrealGeomVol d R ≠ ⊤ := by rw [hgeom_eq]; exact ENNReal.ofReal_ne_top
  have hle_enn := ennrealArakelovVol_twistMetric_le d R hc
  have hfin_c : ennrealArakelovVol d (R.twistMetric c) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgeom_ne_top⟩) hle_enn
  have hupper : arakelovVol d (R.twistMetric c) ≤ arakelovVol d R + (d + 1 : ℝ) * c * g := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgeom_ne_top⟩) hle_enn
    rw [ENNReal.toReal_add hfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgeom_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hgeom_eq,
      ENNReal.toReal_ofReal hg_nonneg] at h1
    simpa [arakelovVol_def] using h1
  have hdist_c : HasControlledDistortion d (R.twistMetric c) := by
    simpa [HasControlledDistortion] using hdist
  have hrank_c : ∀ᶠ m in atTop, 1 ≤ (R.twistMetric c).rank m := by simpa using hrank
  have hchi_top : erealArakelovChiVol d R ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (erealArakelovChiVol_le_arakelovVol hdist hrank hfin)
  have hchi_c_bot : erealArakelovChiVol d (R.twistMetric c) ≠ ⊥ := by
    rw [erealArakelovChiVol_twistMetric hg c]
    exact EReal.add_ne_bot_iff.mpr ⟨hchi_bot, EReal.coe_ne_bot _⟩
  have hlower : arakelovVol d R + (d + 1 : ℝ) * c * g ≤ arakelovVol d (R.twistMetric c) := by
    calc
      arakelovVol d R + (d + 1 : ℝ) * c * g
          = arakelovChiVol d R + (d + 1 : ℝ) * c * g := by rw [hchi_eq]
      _ = arakelovChiVol d (R.twistMetric c) :=
            (arakelovChiVol_twistMetric hg hchi_bot hchi_top c).symm
      _ ≤ arakelovVol d (R.twistMetric c) :=
            arakelovChiVol_le_arakelovVol hdist_c hrank_c hfin_c hchi_c_bot
  exact le_antisymm hupper hlower

end ConstantMetricTwist

end PaperLib.AlgebraicGeometry.AdelicSectionVolume
