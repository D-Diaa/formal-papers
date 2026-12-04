module

public import PaperLib.AlgebraicGeometry.Positivity.Volume

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.Order.Filter.ENNReal

/-!
# Asymptotic Cohomology Functions, Asymptotic Riemann–Roch, and Projective Space

Extending the degree-$d$ volume normalization from $H^0$ to arbitrary sheaf cohomology degrees
$H^q$ yields Küronya's asymptotic cohomology invariants $\widehat{h}^q(X, a)$ on Picard groups
`LineBundleClass X` of schemes $X$ over a field $k$:

1. **Asymptotic cohomology invariants and truncated Euler characteristics**:
   the $[0, \infty]$-valued upper limit `LineBundleClass.ennrealAsymptoticCohomology`, the
   finiteness guard `LineBundleClass.HasBoundedCohomologyGrowth`, the real projection
   `LineBundleClass.asymptoticCohomology`, and the truncated Euler characteristic
   `LineBundleClass.eulerCharThrough` descending `Scheme.Modules.eulerCharBelow`.
2. **Rescaling bounds, vanishing criteria, Cartier subadditivity, and asymptotic Riemann–Roch**:
   agreement with volume at $q = 0$, the subsequence bound
   $\widehat{h}^{q,\infty}_{k,d}(X, a^p) \le p^d\, \widehat{h}^{q,\infty}_{k,d}(X, a)$, vanishing
   under eventual vanishing or sub-degree-$d$ growth, effective Cartier restriction finiteness and
   subadditivity in every degree $q$, asymptotic Riemann–Roch identifying $\mathrm{vol}_{k,d}(X, a)
   = I_d$, and the Morse-type upper bound $I_d \le \sum_{q \text{ even}} \widehat{h}^q_{k,d}(X, a)$.
3. **Complete asymptotic cohomology table on projective space and witnesses**:
   exact computation of $\widehat{h}^{q,\infty}_{k,d}(\mathbb{P}^d_k, [\mathcal{O}(n)])$ and
   $\widehat{h}^q_{k,d}(\mathbb{P}^d_k, [\mathcal{O}(n)])$ for all $n \in \mathbb{Z}$ and
   $q \in \mathbb{N}$ on $\mathbb{P}^d_k = \mathrm{Proj}(\mathrm{Sym}_k(M))$ ($d \ge 1$), plus
   `[Nontrivial]` witnesses on $\mathbb{P}^1_{\mathbb{Q}}$.

## Main declarations

* `LineBundleClass.ennrealAsymptoticCohomology`, `LineBundleClass.HasBoundedCohomologyGrowth`
* `LineBundleClass.asymptoticCohomology`, `LineBundleClass.eulerCharThrough`
* `LineBundleClass.ennrealAsymptoticCohomology_pow_le`,
  `LineBundleClass.asymptoticCohomology_pow_le`,
  `LineBundleClass.ennrealAsymptoticCohomology_eq_zero_of_eventually_eq_zero`,
  `LineBundleClass.ennrealAsymptoticCohomology_eq_zero_of_tendsto_zero`
* `LineBundleClass.cohomologyFinrank_le_add_pullback_of_isEffectiveCartier`,
  `LineBundleClass.cohomologyFinrank_mul_mk_toInvertibleSheaf_le_add_pullback_of_isEffectiveCartier`
* `LineBundleClass.asymptoticRiemannRoch_of_higher_tendsto_zero`,
  `LineBundleClass.le_sum_even_asymptoticCohomology_of_tendsto_eulerCharThrough`
* `LineBundleClass.finiteCohomology_projTwistingClass`,
  `LineBundleClass.ennrealAsymptoticCohomology_projTwistingClass`,
  `LineBundleClass.hasBoundedCohomologyGrowth_projTwistingClass`,
  `LineBundleClass.asymptoticCohomology_projTwistingClass`
-/

public section

open AlgebraicGeometry CategoryTheory Filter MonoidalCategory Opposite TopologicalSpace
open PaperLib.AlgebraicGeometry.LineBundleClass
open scoped ENNReal NNReal Topology

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-! ### Part 1: Asymptotic Cohomology Functions and Truncated Euler Characteristics -/

noncomputable section Definitions

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The extended degree-$d$ asymptotic $q$-th cohomology invariant
$\widehat{h}^{q,\infty}_{k,d}(X, a) = \limsup_{m \to \infty} d!\, h^q_k(X, a^m) / m^d \in
[0, \infty]$ of a Picard line-bundle class $a \in \mathrm{Pic}(X)$ over a field $k$. -/
def ennrealAsymptoticCohomology (d q : ℕ) (a : LineBundleClass X) : ℝ≥0∞ :=
  Filter.limsup
    (fun m : ℕ ↦ (cohomologyFinrank k q (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d))
    Filter.atTop

/-- Definitional unfolding of `LineBundleClass.ennrealAsymptoticCohomology`. -/
theorem ennrealAsymptoticCohomology_def (d q : ℕ) (a : LineBundleClass X) :
    a.ennrealAsymptoticCohomology k d q = Filter.limsup (fun m : ℕ ↦
      (cohomologyFinrank k q (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d))
      Filter.atTop := by rfl

/-- Predicate that $a \in \mathrm{Pic}(X)$ has bounded degree-$d$ $q$-th cohomology growth over $k$:
every positive tensor power $a^m$ ($m \ge 1$) has finite-dimensional $q$-th cohomology over $k$ and
$\widehat{h}^{q,\infty}_{k,d}(X, a) < \infty$. -/
def HasBoundedCohomologyGrowth (d q : ℕ) (a : LineBundleClass X) : Prop :=
  (∀ m : ℕ, 0 < m → FiniteCohomology k q (a ^ m)) ∧ a.ennrealAsymptoticCohomology k d q ≠ ⊤

/-- Definitional unfolding of `LineBundleClass.HasBoundedCohomologyGrowth`. -/
theorem hasBoundedCohomologyGrowth_def (d q : ℕ) (a : LineBundleClass X) :
    a.HasBoundedCohomologyGrowth k d q = ((∀ m : ℕ, 0 < m → FiniteCohomology k q (a ^ m)) ∧
      a.ennrealAsymptoticCohomology k d q ≠ ⊤) := by rfl

/-- Characterization of `LineBundleClass.HasBoundedCohomologyGrowth` as finite $q$-th cohomology
on every positive tensor power together with finiteness of the extended asymptotic invariant. -/
@[grind =]
theorem hasBoundedCohomologyGrowth_iff {d q : ℕ} {a : LineBundleClass X} :
    a.HasBoundedCohomologyGrowth k d q ↔ (∀ m : ℕ, 0 < m → FiniteCohomology k q (a ^ m)) ∧
      a.ennrealAsymptoticCohomology k d q ≠ ⊤ := by rfl

variable {k} in
/-- Every positive tensor power of a class with bounded degree-$d$ $q$-th cohomology growth has
finite-dimensional $q$-th cohomology over $k$. -/
theorem HasBoundedCohomologyGrowth.finiteCohomology {d q : ℕ} {a : LineBundleClass X}
    (ha : a.HasBoundedCohomologyGrowth k d q) {m : ℕ} (hm : 0 < m) :
    FiniteCohomology k q (a ^ m) := ha.1 m hm

variable {k} in
/-- Bounded degree-$d$ $q$-th cohomology growth implies finiteness of
`a.ennrealAsymptoticCohomology k d q`. -/
theorem HasBoundedCohomologyGrowth.ennrealAsymptoticCohomology_ne_top
    {d q : ℕ} {a : LineBundleClass X} (ha : a.HasBoundedCohomologyGrowth k d q) :
    a.ennrealAsymptoticCohomology k d q ≠ ⊤ := ha.2

/-- Characterization of finiteness of $\widehat{h}^{q,\infty}_{k,d}(X, a)$ by an eventual polynomial
bound $h^q_k(X, a^m) \le C m^d$ on $q$-th cohomology dimensions. -/
theorem ennrealAsymptoticCohomology_ne_top_iff (d q : ℕ) (a : LineBundleClass X) :
    a.ennrealAsymptoticCohomology k d q ≠ ⊤ ↔
      ∃ C : ℝ≥0, ∀ᶠ m : ℕ in Filter.atTop,
        (cohomologyFinrank k q (a ^ m) : ℝ) ≤ C * (m : ℝ) ^ d := by
  constructor
  · intro h
    let B : ℝ≥0 := (a.ennrealAsymptoticCohomology k d q).toNNReal + 1
    have hlt : a.ennrealAsymptoticCohomology k d q < (B : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal h]; exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
    refine ⟨B, ((Filter.eventually_lt_of_limsup_lt hlt).and (eventually_ge_atTop 1)).mono
      fun m ⟨hm, _hm1⟩ ↦ ?_⟩
    have hm0 : (m : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    have hcoe : ((((cohomologyFinrank k q (a ^ m) : ℝ≥0) * (d.factorial : ℝ≥0) /
        ((m : ℝ≥0) ^ d) : ℝ≥0) : ℝ≥0∞)) < (B : ℝ≥0∞) := by simpa [ENNReal.coe_div hm0] using hm
    have hnn := (div_le_iff₀ (pos_iff_ne_zero.mpr hm0)).mp (ENNReal.coe_lt_coe.mp hcoe).le
    have hfac : (1 : ℝ≥0) ≤ (d.factorial : ℝ≥0) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos d)
    exact_mod_cast (le_mul_of_one_le_right (by positivity) hfac).trans hnn
  · rintro ⟨C, hC⟩
    let B : ℝ≥0 := C * (d.factorial : ℝ≥0)
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        (cohomologyFinrank k q (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) ≤
          (B : ℝ≥0∞) := by
      refine (hC.and (eventually_ge_atTop 1)).mono fun m ⟨hm, _hm1⟩ ↦ ?_
      have hm0 : (m : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      have hnn : (cohomologyFinrank k q (a ^ m) : ℝ≥0) ≤ C * (m : ℝ≥0) ^ d := by exact_mod_cast hm
      have hdiv : (cohomologyFinrank k q (a ^ m) : ℝ≥0) * (d.factorial : ℝ≥0) /
          ((m : ℝ≥0) ^ d) ≤ B := by
        rw [div_le_iff₀ (pos_iff_ne_zero.mpr hm0)]
        exact (mul_le_mul_of_nonneg_right hnn (by positivity)).trans_eq (by dsimp [B]; ring)
      simpa [ENNReal.coe_div hm0] using ENNReal.coe_le_coe.mpr hdiv
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (Filter.limsup_le_of_le (by isBoundedDefault) hev)

variable {k} in
/-- Bounded degree-$d$ $q$-th cohomology growth yields an eventual polynomial bound
$h^q_k(X, a^m) \le C m^d$. -/
theorem HasBoundedCohomologyGrowth.exists_eventually_cohomologyFinrank_le
    {d q : ℕ} {a : LineBundleClass X} (ha : a.HasBoundedCohomologyGrowth k d q) :
    ∃ C : ℝ≥0, ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k q (a ^ m) : ℝ) ≤ C * (m : ℝ) ^ d :=
  (ennrealAsymptoticCohomology_ne_top_iff k d q a).mp ha.ennrealAsymptoticCohomology_ne_top

/-- The real degree-$d$ asymptotic $q$-th cohomology invariant
$\widehat{h}^q_{k,d}(X, a) \in \mathbb{R}_{\ge 0}$ of $a \in \mathrm{Pic}(X)$, defined as the
finite real projection of `a.ennrealAsymptoticCohomology k d q`. -/
def asymptoticCohomology (d q : ℕ) (a : LineBundleClass X) : ℝ :=
  (a.ennrealAsymptoticCohomology k d q).toReal

/-- Definitional unfolding of `LineBundleClass.asymptoticCohomology`. -/
theorem asymptoticCohomology_def (d q : ℕ) (a : LineBundleClass X) :
    a.asymptoticCohomology k d q = (a.ennrealAsymptoticCohomology k d q).toReal := by rfl

/-- The real asymptotic cohomology invariant $\widehat{h}^q_{k,d}(X, a)$ is always nonnegative. -/
theorem asymptoticCohomology_nonneg (d q : ℕ) (a : LineBundleClass X) :
    0 ≤ a.asymptoticCohomology k d q := ENNReal.toReal_nonneg

variable {k} in
/-- When $\widehat{h}^{q,\infty}_{k,d}(X, a) \ne \infty$, casting `a.asymptoticCohomology k d q`
back into $\mathbb{R}_{\ge 0}^{\infty}$ recovers `a.ennrealAsymptoticCohomology k d q`. -/
theorem ofReal_asymptoticCohomology_eq {d q : ℕ} {a : LineBundleClass X}
    (h : a.ennrealAsymptoticCohomology k d q ≠ ⊤) :
    ENNReal.ofReal (a.asymptoticCohomology k d q) = a.ennrealAsymptoticCohomology k d q :=
  ENNReal.ofReal_toReal h

variable {k} in
/-- Under bounded degree-$d$ $q$-th cohomology growth, `ENNReal.ofReal` of the real invariant
recovers the extended invariant. -/
theorem HasBoundedCohomologyGrowth.ofReal_asymptoticCohomology_eq
    {d q : ℕ} {a : LineBundleClass X} (ha : a.HasBoundedCohomologyGrowth k d q) :
    ENNReal.ofReal (a.asymptoticCohomology k d q) = a.ennrealAsymptoticCohomology k d q :=
  LineBundleClass.ofReal_asymptoticCohomology_eq ha.ennrealAsymptoticCohomology_ne_top

/-- The truncated Euler characteristic
$\chi_{\le d}(X, a) = \sum_{q=0}^d (-1)^q h^q_k(X, a) \in \mathbb{Z}$ through cohomological degree
$d$ for a Picard line-bundle class $a \in \mathrm{Pic}(X)$ over $k$. -/
def eulerCharThrough (d : ℕ) (a : LineBundleClass X) : ℤ :=
  ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q * (cohomologyFinrank k q a : ℤ)

/-- Definitional unfolding of `LineBundleClass.eulerCharThrough`. -/
theorem eulerCharThrough_def (d : ℕ) (a : LineBundleClass X) :
    a.eulerCharThrough k d =
      ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q * (cohomologyFinrank k q a : ℤ) := by rfl

/-- On an invertible sheaf representative $\mathcal{L}$, `eulerCharThrough k d` agrees with
`Scheme.Modules.eulerCharBelow k X L.obj (d + 1)`. -/
@[simp, grind =]
theorem eulerCharThrough_mk (d : ℕ) (L : InvertibleSheaf X) :
    (mk L).eulerCharThrough k d = Scheme.Modules.eulerCharBelow k X L.obj (d + 1) := by
  induction d with
  | zero => simp [eulerCharThrough_def]
  | succ d ih =>
    rw [eulerCharThrough_def, Finset.sum_range_succ, ← eulerCharThrough_def, ih,
      Scheme.Modules.eulerCharBelow_succ k L.obj (d + 1), cohomologyFinrank_mk]

end Definitions

/-! ### Part 2: Degree-Zero Agreement, Rescaling, Cartier Restriction, and Asymptotic RR -/

noncomputable section ScalingAndVanishing

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- At cohomological degree $q = 0$, the extended asymptotic cohomology invariant agrees with the
extended volume $\mathrm{vol}^{\infty}_{k,d}(X, a)$. -/
@[simp, grind =]
theorem ennrealAsymptoticCohomology_zero (d : ℕ) (a : LineBundleClass X) :
    a.ennrealAsymptoticCohomology k d 0 = ennrealVolume k d a := by
  rw [ennrealAsymptoticCohomology_def, ennrealVolume_def]

/-- At cohomological degree $q = 0$, bounded cohomology growth is equivalent to bounded section
growth. -/
@[simp, grind =]
theorem hasBoundedCohomologyGrowth_zero_iff {d : ℕ} {a : LineBundleClass X} :
    a.HasBoundedCohomologyGrowth k d 0 ↔ HasBoundedSectionGrowth k d a := by
  rw [hasBoundedCohomologyGrowth_iff, hasBoundedSectionGrowth_iff,
    ennrealAsymptoticCohomology_zero]

/-- At cohomological degree $q = 0$, the real asymptotic cohomology invariant agrees with the real
volume $\mathrm{vol}_{k,d}(X, a)$. -/
@[simp, grind =]
theorem asymptoticCohomology_zero (d : ℕ) (a : LineBundleClass X) :
    a.asymptoticCohomology k d 0 = volume k d a := by
  rw [asymptoticCohomology_def, volume_def, ennrealAsymptoticCohomology_zero]

/-- **Rescaling upper bound for extended asymptotic cohomology.** For every $q \in \mathbb{N}$ and
$p \ge 1$, $\widehat{h}^{q,\infty}_{k,d}(X, a^p) \le p^d\, \widehat{h}^{q,\infty}_{k,d}(X, a)$. -/
theorem ennrealAsymptoticCohomology_pow_le (d q : ℕ) (a : LineBundleClass X) {p : ℕ} (hp : 0 < p) :
    (a ^ p).ennrealAsymptoticCohomology k d q ≤
      (p : ℝ≥0∞) ^ d * a.ennrealAsymptoticCohomology k d q := by
  let u : ℕ → ℝ≥0∞ := fun n ↦
    (cohomologyFinrank k q (a ^ n) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((n : ℝ≥0∞) ^ d)
  have hterm : ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k q ((a ^ p) ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) =
        (p : ℝ≥0∞) ^ d * u (p * m) := by
    refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
    have hm0 : (m : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    have hpm0 : ((p * m : ℕ) : ℝ≥0) ^ d ≠ 0 :=
      pow_ne_zero d (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hp.ne' (by omega)))
    have hp0 : (p : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hp.ne')
    have hnn : ((cohomologyFinrank k q (a ^ (p * m)) : ℝ≥0) * (d.factorial : ℝ≥0) /
        ((m : ℝ≥0) ^ d)) =
        (p : ℝ≥0) ^ d * ((cohomologyFinrank k q (a ^ (p * m)) : ℝ≥0) * (d.factorial : ℝ≥0) /
          (((p * m : ℕ) : ℝ≥0) ^ d)) := by
      push_cast; rw [mul_pow, ← mul_div_assoc]; exact (mul_div_mul_left _ _ hp0).symm
    dsimp only [u]; rw [← pow_mul]
    have hcoe := congrArg ENNReal.ofNNReal hnn
    rw [ENNReal.coe_div hm0, ENNReal.coe_mul ((p : ℝ≥0) ^ d), ENNReal.coe_div hpm0] at hcoe
    simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast] using hcoe
  have hptop : ((p : ℝ≥0∞) ^ d) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  have htend : Filter.Tendsto (fun m : ℕ ↦ p * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left p h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hp⟩
  rw [ennrealAsymptoticCohomology_def, ennrealAsymptoticCohomology_def,
    Filter.limsup_congr hterm, ENNReal.limsup_const_mul_of_ne_top hptop]
  exact mul_le_mul_right (Filter.limsup_le_limsup_of_le htend) _

variable {k} in
/-- Positive tensor powers preserve bounded degree-$d$ $q$-th cohomology growth over $k$. -/
theorem HasBoundedCohomologyGrowth.pow {d q : ℕ} {a : LineBundleClass X}
    (ha : a.HasBoundedCohomologyGrowth k d q) {p : ℕ} (hp : 0 < p) :
    (a ^ p).HasBoundedCohomologyGrowth k d q := by
  refine ⟨fun m hm ↦ pow_mul a p m ▸ ha.finiteCohomology (Nat.mul_pos hp hm), ?_⟩
  have hptop : ((p : ℝ≥0∞) ^ d) * a.ennrealAsymptoticCohomology k d q ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))
      ha.ennrealAsymptoticCohomology_ne_top
  exact ne_top_of_le_ne_top hptop (ennrealAsymptoticCohomology_pow_le k d q a hp)

variable {k} in
/-- When $\widehat{h}^{q,\infty}_{k,d}(X, a) < \infty$, the real asymptotic cohomology invariant
satisfies $\widehat{h}^q_{k,d}(X, a^p) \le p^d\, \widehat{h}^q_{k,d}(X, a)$ for every $p \ge 1$. -/
theorem asymptoticCohomology_pow_le {d q : ℕ} {a : LineBundleClass X}
    (ha : a.ennrealAsymptoticCohomology k d q ≠ ⊤) {p : ℕ} (hp : 0 < p) :
    (a ^ p).asymptoticCohomology k d q ≤ (p : ℝ) ^ d * a.asymptoticCohomology k d q := by
  have hrhs : ((p : ℝ≥0∞) ^ d) * a.ennrealAsymptoticCohomology k d q ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)) ha
  simpa [asymptoticCohomology_def, ENNReal.toReal_mul, ENNReal.toReal_pow] using
    ENNReal.toReal_mono hrhs (ennrealAsymptoticCohomology_pow_le k d q a hp)

variable {k} in
/-- **Asymptotic Serre vanishing from eventual cohomology vanishing.** If $h^q_k(X, a^m) = 0$ for
eventually all $m \in \mathbb{N}$, then $\widehat{h}^{q,\infty}_{k,d}(X, a) = 0$. -/
theorem ennrealAsymptoticCohomology_eq_zero_of_eventually_eq_zero {d q : ℕ} {a : LineBundleClass X}
    (h : ∀ᶠ m : ℕ in Filter.atTop, cohomologyFinrank k q (a ^ m) = 0) :
    a.ennrealAsymptoticCohomology k d q = 0 := by
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k q (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) = 0 :=
    h.mono fun m hm ↦ by simp [hm]
  rw [ennrealAsymptoticCohomology_def, Filter.limsup_congr hev, Filter.limsup_const]

variable {k} in
/-- If $h^q_k(X, a^m) = 0$ eventually, then the real invariant $\widehat{h}^q_{k,d}(X, a)$ vanishes.
-/
theorem asymptoticCohomology_eq_zero_of_eventually_eq_zero {d q : ℕ} {a : LineBundleClass X}
    (h : ∀ᶠ m : ℕ in Filter.atTop, cohomologyFinrank k q (a ^ m) = 0) :
    a.asymptoticCohomology k d q = 0 := by
  rw [asymptoticCohomology_def, ennrealAsymptoticCohomology_eq_zero_of_eventually_eq_zero h,
    ENNReal.toReal_zero]

variable {k} in
/-- **Asymptotic vanishing from sub-maximal cohomology growth.** Whenever
$h^q_k(X, a^m) / m^d \to 0$ in $\mathbb{R}$ as $m \to \infty$, one has
$\widehat{h}^{q,\infty}_{k,d}(X, a) = 0$. -/
theorem ennrealAsymptoticCohomology_eq_zero_of_tendsto_zero {d q : ℕ} {a : LineBundleClass X}
    (h : Filter.Tendsto (fun m : ℕ ↦ (cohomologyFinrank k q (a ^ m) : ℝ) / ((m : ℝ) ^ d))
      Filter.atTop (𝓝 0)) :
    a.ennrealAsymptoticCohomology k d q = 0 := by
  have htend_scaled : Filter.Tendsto
      (fun m : ℕ ↦ (d.factorial : ℝ) * ((cohomologyFinrank k q (a ^ m) : ℝ) / ((m : ℝ) ^ d)))
      Filter.atTop (𝓝 0) := by simpa using h.const_mul (d.factorial : ℝ)
  have hofReal : Filter.Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal
        ((d.factorial : ℝ) * ((cohomologyFinrank k q (a ^ m) : ℝ) / ((m : ℝ) ^ d))))
      Filter.atTop (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp htend_scaled
  rw [ENNReal.ofReal_zero] at hofReal
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k q (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) =
        ENNReal.ofReal
          ((d.factorial : ℝ) * ((cohomologyFinrank k q (a ^ m) : ℝ) / ((m : ℝ) ^ d))) := by
    refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ d := by positivity
    rw [← mul_div_assoc, ENNReal.ofReal_div_of_pos hm_pos, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, mul_comm]
  rw [ennrealAsymptoticCohomology_def, Filter.limsup_congr hev, hofReal.limsup_eq]

variable {k} in
/-- Whenever $h^q_k(X, a^m) / m^d \to 0$ as $m \to \infty$, the real invariant
$\widehat{h}^q_{k,d}(X, a)$ vanishes. -/
theorem asymptoticCohomology_eq_zero_of_tendsto_zero {d q : ℕ} {a : LineBundleClass X}
    (h : Filter.Tendsto (fun m : ℕ ↦ (cohomologyFinrank k q (a ^ m) : ℝ) / ((m : ℝ) ^ d))
      Filter.atTop (𝓝 0)) :
    a.asymptoticCohomology k d q = 0 := by
  rw [asymptoticCohomology_def, ennrealAsymptoticCohomology_eq_zero_of_tendsto_zero h,
    ENNReal.toReal_zero]

end ScalingAndVanishing

noncomputable section CartierSubadditivity

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

private lemma finrank_le_add_of_exact {U V W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k U] [FiniteDimensional k W]
    {f : U →ₗ[k] V} {g : V →ₗ[k] W} (h : Function.Exact f g) :
    Module.finrank k V ≤ Module.finrank k U + Module.finrank k W := by
  have : FiniteDimensional k V := TauCeti.finiteDimensional_of_exact h
  have hmid := f.finrank_eq_finrank_range_add_finrank_range_of_exact g h
  have hU := f.finrank_range_add_finrank_ker
  have hW := Submodule.finrank_le g.range
  omega

private lemma exists_shortExact_isEffectiveCartier_isos
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (L : InvertibleSheaf X) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty ((InvertibleSheaf.tensorProduct L hI.toInvertibleSheaf).obj ≅ S.X₁) ∧
      Nonempty (S.X₂ ≅ L.obj) ∧
      Nonempty (S.X₃ ≅ (Scheme.Modules.pushforward I.subschemeι).obj
        ((InvertibleSheaf.pullback I.subschemeι).obj L).obj) := by
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hE : E.obj = L.obj := ObjectProperty.ιOfLE_obj_obj _ L
  let S : ShortComplex X.Modules :=
    (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  refine ⟨S, I.shortExact_tensor_toPushforwardSubscheme E.obj,
    ⟨InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf ≪≫
      eqToIso ((congrArg (L.obj ⊗ ·) hI.toInvertibleSheaf_obj).trans
        (congrArg (· ⊗ I.sheaf) hE.symm))⟩,
    ⟨eqToIso ((congrArg (· ⊗ _) hE).trans
      (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm)) ≪≫ ρ_ L.obj⟩,
    ⟨eqToIso (congrArg (E.obj ⊗ (Scheme.Modules.pushforward I.subschemeι).obj ·)
      (TauCeti.SheafOfModules.tensorUnit_eq I.subscheme.sheaf).symm) ≪≫
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso I.subschemeι E ≪≫
      (Scheme.Modules.pushforward I.subschemeι).mapIso
        (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj I.subschemeι E).trans
          (by rw [hE, InvertibleSheaf.pullback_obj_obj])))⟩⟩

/-- **Effective Cartier restriction subadditivity in arbitrary degree $q$.** Let
$\mathcal{I} \subseteq \mathcal{O}_X$ be an effective Cartier ideal sheaf cutting out
$D = V(\mathcal{I}) \hookrightarrow X$, and let $b \in \mathrm{Pic}(X)$ and $q \in \mathbb{N}$. If
$b \cdot [\mathcal{I}]$ and $b|_D$ both have finite $q$-th cohomology over $k$, then $b$ has finite
$q$-th cohomology over $k$ and $h^q_k(X, b) \le h^q_k(X, b \cdot [\mathcal{I}]) + h^q_k(D, b|_D)$.
-/
theorem cohomologyFinrank_le_add_pullback_of_isEffectiveCartier
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {b : LineBundleClass X} {q : ℕ}
    (hbI : FiniteCohomology k q (b * mk hI.toInvertibleSheaf))
    (hbD : FiniteCohomology k q (pullback I.subschemeι b)) :
    FiniteCohomology k q b ∧
      cohomologyFinrank k q b ≤
        cohomologyFinrank k q (b * mk hI.toInvertibleSheaf) +
          cohomologyFinrank k q (pullback I.subschemeι b) := by
  obtain ⟨L, rfl⟩ := mk_surjective b
  rw [← mk_tensorProduct, finiteCohomology_mk] at hbI
  rw [pullback_mk, finiteCohomology_mk] at hbD
  rw [finiteCohomology_mk, cohomologyFinrank_mk, ← mk_tensorProduct, cohomologyFinrank_mk,
    pullback_mk, cohomologyFinrank_mk]
  obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_isEffectiveCartier_isos hI L
  have hfd₁ := (Scheme.Modules.finiteDimensional_cohomology_congr k e₁ q).mp hbI
  have hfd₃ := (Scheme.Modules.finiteDimensional_cohomology_congr k e₃ q).mpr
    ((Scheme.Hom.moduleFinite_cohomology_pushforward_iff I.subschemeι k _ q).mpr hbD)
  have hfd₂ := Scheme.Modules.finiteDimensional_cohomology_X₂ k X hS q
  have hex : Function.Exact (Scheme.Modules.cohomologyMapBaseLinear k X S.f q)
      (Scheme.Modules.cohomologyMapBaseLinear k X S.g q) := by
    simpa only [Scheme.Modules.coe_cohomologyMapBaseLinear] using
      Scheme.Modules.exact_cohomologyMap_cohomologyMap hS q
  have hle := finrank_le_add_of_exact hex
  rw [← Scheme.Modules.finrank_cohomology_congr k e₁ q,
    Scheme.Modules.finrank_cohomology_congr k e₂ q,
    (Scheme.Modules.finrank_cohomology_congr k e₃ q).trans
      (Scheme.Hom.finrank_cohomology_pushforward I.subschemeι k _ q)] at hle
  exact ⟨(Scheme.Modules.finiteDimensional_cohomology_congr k e₂ q).mp hfd₂, hle⟩

/-- **Connecting-homomorphism Cartier subadditivity in positive degree $q \ge 1$.** Let
$\mathcal{I} \subseteq \mathcal{O}_X$ be an effective Cartier ideal sheaf cutting out
$D = V(\mathcal{I}) \hookrightarrow X$, and let $b \in \mathrm{Pic}(X)$ and $q \ge 1$. If $b$ has
finite $q$-th cohomology over $k$ and $b|_D$ has finite $(q - 1)$-st cohomology over $k$, then
$b \cdot [\mathcal{I}]$ has finite $q$-th cohomology over $k$ and
$h^q_k(X, b \cdot [\mathcal{I}]) \le h^q_k(X, b) + h^{q-1}_k(D, b|_D)$. -/
theorem cohomologyFinrank_mul_mk_toInvertibleSheaf_le_add_pullback_of_isEffectiveCartier
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {b : LineBundleClass X} {q : ℕ}
    (hq : 1 ≤ q) (hb : FiniteCohomology k q b)
    (hbD : FiniteCohomology k (q - 1) (pullback I.subschemeι b)) :
    FiniteCohomology k q (b * mk hI.toInvertibleSheaf) ∧
      cohomologyFinrank k q (b * mk hI.toInvertibleSheaf) ≤
        cohomologyFinrank k q b + cohomologyFinrank k (q - 1) (pullback I.subschemeι b) := by
  obtain ⟨L, rfl⟩ := mk_surjective b
  rw [finiteCohomology_mk] at hb
  rw [pullback_mk, finiteCohomology_mk] at hbD
  rw [← mk_tensorProduct, finiteCohomology_mk, cohomologyFinrank_mk, cohomologyFinrank_mk,
    pullback_mk, cohomologyFinrank_mk]
  obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_isEffectiveCartier_isos hI L
  have hq_eq : (q - 1) + 1 = q := Nat.sub_add_cancel hq
  have hfd₂ := (Scheme.Modules.finiteDimensional_cohomology_congr k e₂ q).mpr hb
  have hfd₃ := (Scheme.Modules.finiteDimensional_cohomology_congr k e₃ (q - 1)).mpr
    ((Scheme.Hom.moduleFinite_cohomology_pushforward_iff I.subschemeι k _ (q - 1)).mpr hbD)
  have hfd₁ := Scheme.Modules.finiteDimensional_cohomology_X₁ k X hS (q - 1) q hq_eq
  have hex : Function.Exact (Scheme.Modules.cohomologyδBaseLinear k X hS (q - 1) q hq_eq)
      (Scheme.Modules.cohomologyMapBaseLinear k X S.f q) := by
    simpa only [Scheme.Modules.coe_cohomologyδBaseLinear,
      Scheme.Modules.coe_cohomologyMapBaseLinear] using
      Scheme.Modules.exact_cohomologyδ_cohomologyMap hS (q - 1) q hq_eq
  have hle := finrank_le_add_of_exact hex
  rw [← Scheme.Modules.finrank_cohomology_congr k e₁ q,
    Scheme.Modules.finrank_cohomology_congr k e₂ q,
    (Scheme.Modules.finrank_cohomology_congr k e₃ (q - 1)).trans
      (Scheme.Hom.finrank_cohomology_pushforward I.subschemeι k _ (q - 1)), add_comm] at hle
  exact ⟨(Scheme.Modules.finiteDimensional_cohomology_congr k e₁ q).mpr hfd₁, hle⟩

end CartierSubadditivity

noncomputable section AsymptoticRiemannRoch

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

private lemma limsup_sum_le_ennreal {s : Finset ℕ} (u : ℕ → ℕ → ℝ≥0∞) :
    Filter.limsup (fun m : ℕ ↦ ∑ q ∈ s, u q m) Filter.atTop ≤
      ∑ q ∈ s, Filter.limsup (u q) Filter.atTop := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    simp_rw [Finset.sum_insert hq]
    exact (ENNReal.limsup_add_le' (u q) (fun m ↦ ∑ j ∈ s, u j m)).trans
      (add_le_add_right ih _)

/-- **Asymptotic Riemann–Roch under sub-maximal higher cohomology growth.** Let $d \ge 1$, assume
$a^m$ has finite $q$-th cohomology over $k$ for all $0 \le q \le d$ and all $m \ge 1$, and assume
$d!\, \chi_{\le d}(X, a^m) / m^d \to I_d \in \mathbb{R}$ as $m \to \infty$. If
$h^q_k(X, a^m) / m^d \to 0$ as $m \to \infty$ for every $1 \le q \le d$, then
$d!\, h^0_k(X, a^m) / m^d \to I_d$, $I_d \ge 0$, $a$ has bounded degree-$d$ section growth over
$k$, $\mathrm{vol}_{k,d}(X, a) = I_d$, and $a$ is big of dimension $d$ over $k$ if and only if
$I_d > 0$. -/
theorem asymptoticRiemannRoch_of_higher_tendsto_zero {d : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X}
    (hfin : ∀ m : ℕ, 0 < m → ∀ q ≤ d, FiniteCohomology k q (a ^ m)) {I_d : ℝ}
    (hchi : Filter.Tendsto
      (fun m : ℕ ↦ (d.factorial : ℝ) * ((a ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d))
      Filter.atTop (𝓝 I_d))
    (hvan : ∀ q, 1 ≤ q → q ≤ d →
      Filter.Tendsto (fun m : ℕ ↦ (cohomologyFinrank k q (a ^ m) : ℝ) / ((m : ℝ) ^ d))
        Filter.atTop (𝓝 0)) :
    Filter.Tendsto
        (fun m : ℕ ↦ (d.factorial : ℝ) * (cohomologyFinrank k 0 (a ^ m) : ℝ) / ((m : ℝ) ^ d))
        Filter.atTop (𝓝 I_d) ∧
      0 ≤ I_d ∧ HasBoundedSectionGrowth k d a ∧ volume k d a = I_d ∧ (IsBig k d a ↔ 0 < I_d) := by
  let S : Finset ℕ := (Finset.range (d + 1)).erase 0
  have hsum_zero : Filter.Tendsto
      (fun m : ℕ ↦ ∑ q ∈ S,
        (-1 : ℝ) ^ q * ((d.factorial : ℝ) * ((cohomologyFinrank k q (a ^ m) : ℝ) / ((m : ℝ) ^ d))))
      Filter.atTop (𝓝 0) := by
    have h := tendsto_finsetSum S (a := fun _ ↦ (0 : ℝ)) fun q hq ↦ by
      have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
      have hqd : q ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hq).2)
      simpa using ((hvan q (Nat.pos_of_ne_zero hq0) hqd).const_mul (d.factorial : ℝ)).const_mul
        ((-1 : ℝ) ^ q)
    rwa [Finset.sum_const_zero] at h
  have heq (m : ℕ) :
      (d.factorial : ℝ) * (cohomologyFinrank k 0 (a ^ m) : ℝ) / ((m : ℝ) ^ d) =
        (d.factorial : ℝ) * ((a ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d) -
          ∑ q ∈ S, (-1 : ℝ) ^ q *
            ((d.factorial : ℝ) * ((cohomologyFinrank k q (a ^ m) : ℝ) / ((m : ℝ) ^ d))) := by
    have h0mem : (0 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ d)
    rw [eulerCharThrough_def, Int.cast_sum, ← Finset.add_sum_erase _ _ h0mem]
    simp only [S, pow_zero, one_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, mul_add, add_div, Finset.mul_sum]
    have hpull :
        (∑ x ∈ (Finset.range (d + 1)).erase 0,
          (d.factorial : ℝ) * ((-1 : ℝ) ^ x * (cohomologyFinrank k x (a ^ m) : ℝ))) /
            ((m : ℝ) ^ d) =
        ∑ x ∈ (Finset.range (d + 1)).erase 0,
          (-1 : ℝ) ^ x *
            ((d.factorial : ℝ) * ((cohomologyFinrank k x (a ^ m) : ℝ) / ((m : ℝ) ^ d))) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [div_eq_mul_inv]; ring
    rw [hpull, add_sub_cancel_right]
  have htend0 : Filter.Tendsto
      (fun m : ℕ ↦ (d.factorial : ℝ) * (cohomologyFinrank k 0 (a ^ m) : ℝ) / ((m : ℝ) ^ d))
      Filter.atTop (𝓝 I_d) := by simpa only [sub_zero, ← heq] using hchi.sub hsum_zero
  have hnonneg : 0 ≤ I_d := ge_of_tendsto' htend0 fun m ↦ by positivity
  have hofReal_tend : Filter.Tendsto
      (fun m : ℕ ↦
        ENNReal.ofReal ((d.factorial : ℝ) * (cohomologyFinrank k 0 (a ^ m) : ℝ) / ((m : ℝ) ^ d)))
      Filter.atTop (𝓝 (ENNReal.ofReal I_d)) :=
    (ENNReal.continuous_ofReal.tendsto I_d).comp htend0
  have hterm_eq : ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) =
        ENNReal.ofReal
          ((d.factorial : ℝ) * (cohomologyFinrank k 0 (a ^ m) : ℝ) / ((m : ℝ) ^ d)) := by
    refine (eventually_ge_atTop d).mono fun m hm ↦ ?_
    have hm1 : 1 ≤ m := le_trans hd hm
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, mul_comm]
  have henn_eq : ennrealVolume k d a = ENNReal.ofReal I_d := by
    rw [ennrealVolume_def, Filter.limsup_congr hterm_eq, hofReal_tend.limsup_eq]
  have hbg : HasBoundedSectionGrowth k d a := by
    rw [hasBoundedSectionGrowth_iff, henn_eq]
    exact ⟨fun m hm ↦ hfin m hm 0 (Nat.zero_le d), ENNReal.ofReal_ne_top⟩
  have hvol : volume k d a = I_d := by rw [volume_def, henn_eq, ENNReal.toReal_ofReal hnonneg]
  refine ⟨htend0, hnonneg, hbg, hvol, ?_⟩
  rw [isBig_iff_volume_pos, hvol]
  exact ⟨fun h ↦ h.2, fun hpos ↦ ⟨hbg, hpos⟩⟩

/-- **Morse-type asymptotic upper bound.** Let $d \ge 1$, assume
$d!\, \chi_{\le d}(X, a^m) / m^d \to I_d \in \mathbb{R}$ as $m \to \infty$, and assume $a$ has
bounded degree-$d$ $q$-th cohomology growth over $k$ for every $0 \le q \le d$ (which already
implies `FiniteCohomology k q` on $a^m$ for all $m \ge 1$ and $0 \le q \le d$). Then
$I_d \le \sum_{0 \le q \le d,\, q \text{ even}} \widehat{h}^q_{k,d}(X, a)$. -/
theorem le_sum_even_asymptoticCohomology_of_tendsto_eulerCharThrough
    {d : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X} {I_d : ℝ}
    (hchi : Filter.Tendsto
      (fun m : ℕ ↦ (d.factorial : ℝ) * ((a ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d))
      Filter.atTop (𝓝 I_d))
    (hgrowth : ∀ q ≤ d, a.HasBoundedCohomologyGrowth k d q) :
    I_d ≤ ∑ q ∈ (Finset.range (d + 1)).filter Even, a.asymptoticCohomology k d q := by
  let E : Finset ℕ := (Finset.range (d + 1)).filter Even
  have hchi_le (m : ℕ) :
      ((a ^ m).eulerCharThrough k d : ℝ) ≤ ∑ q ∈ E, (cohomologyFinrank k q (a ^ m) : ℝ) := by
    rw [eulerCharThrough_def, Int.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    by_cases hq : Even q
    · simp [hq, hq.neg_one_pow]
    · simp [hq, (Nat.not_even_iff_odd.mp hq).neg_one_pow]
  let u : ℕ → ℕ → ℝ≥0∞ := fun q m ↦
    (cohomologyFinrank k q (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      ENNReal.ofReal ((d.factorial : ℝ) * ((a ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d)) ≤
        ∑ q ∈ E, u q m := by
    refine (eventually_ge_atTop d).mono fun m hm ↦ ?_
    have hm1 : 1 ≤ m := le_trans hd hm
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ d := by positivity
    have hreal_le :
        (d.factorial : ℝ) * ((a ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d) ≤
          ∑ q ∈ E, (d.factorial : ℝ) * (cohomologyFinrank k q (a ^ m) : ℝ) / ((m : ℝ) ^ d) := by
      calc
        (d.factorial : ℝ) * ((a ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d)
          ≤ (d.factorial : ℝ) * (∑ q ∈ E, (cohomologyFinrank k q (a ^ m) : ℝ)) / ((m : ℝ) ^ d) := by
              gcongr; exact hchi_le m
        _ = ∑ q ∈ E, (d.factorial : ℝ) * (cohomologyFinrank k q (a ^ m) : ℝ) / ((m : ℝ) ^ d) := by
              simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine (ENNReal.ofReal_le_ofReal hreal_le).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine le_of_eq (Finset.sum_congr rfl fun q _ ↦ ?_)
    dsimp only [u]
    rw [ENNReal.ofReal_div_of_pos hm_pos, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, mul_comm]
  have hofReal_tend : Filter.Tendsto
      (fun m : ℕ ↦
        ENNReal.ofReal ((d.factorial : ℝ) * ((a ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d)))
      Filter.atTop (𝓝 (ENNReal.ofReal I_d)) :=
    (ENNReal.continuous_ofReal.tendsto I_d).comp hchi
  have hlim_le : ENNReal.ofReal I_d ≤ ∑ q ∈ E, a.ennrealAsymptoticCohomology k d q :=
    hofReal_tend.limsup_eq.symm.le.trans <| (Filter.limsup_le_limsup hev).trans <|
      (limsup_sum_le_ennreal u).trans_eq <|
        Finset.sum_congr rfl fun q _ ↦ (ennrealAsymptoticCohomology_def k d q a).symm
  have hsum_eq : ∑ q ∈ E, a.ennrealAsymptoticCohomology k d q =
      ENNReal.ofReal (∑ q ∈ E, a.asymptoticCohomology k d q) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ asymptoticCohomology_nonneg k d q a)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqd : q ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    exact (hgrowth q hqd).ofReal_asymptoticCohomology_eq.symm
  rw [hsum_eq] at hlim_le
  by_cases hI : 0 ≤ I_d
  · exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun q _ ↦ asymptoticCohomology_nonneg k d q a)).mp hlim_le
  · linarith [Finset.sum_nonneg fun q (_ : q ∈ E) ↦ asymptoticCohomology_nonneg k d q a]

end AsymptoticRiemannRoch

/-! ### Part 3: Complete Asymptotic Cohomology Table on Projective Space $\mathbb{P}^d_k$ -/

noncomputable section ProjectiveSpace

open TauCeti.SymmetricAlgebra

private lemma natCard_negativeExponents {κ : Type*} [Fintype κ] {r : ℕ} (hc : Fintype.card κ ≤ r) :
    Nat.card (negativeExponents κ (-(r : ℤ))) =
      (Fintype.card κ).multichoose (r - Fintype.card κ) := by
  classical
  let s : Finset (κ →₀ ℕ) := (Finset.univ : Finset κ).finsuppAntidiag (r - Fintype.card κ)
  let e : negativeExponents κ (-(r : ℤ)) ≃ s :=
    { toFun := fun x ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (-x.1 i - 1).toNat), by
          rw [Finset.mem_finsuppAntidiag]
          refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
          obtain ⟨hsum, hneg⟩ := mem_negativeExponents.mp x.2
          have hcast : ((∑ i : κ, (Finsupp.equivFunOnFinite.symm
                (fun i ↦ (-x.1 i - 1).toNat)) i : ℕ) : ℤ) =
              ((r - Fintype.card κ : ℕ) : ℤ) := by
            rw [Nat.cast_sum, Nat.cast_sub hc]
            have h1 : ∀ i : κ, (((-x.1 i - 1).toNat : ℕ) : ℤ) = -x.1 i - 1 := fun i ↦ by
              have := hneg i; omega
            simp_rw [Finsupp.equivFunOnFinite_symm_apply_apply, h1, sub_eq_add_neg,
              Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            ring
          exact Nat.cast_injective hcast⟩
      invFun := fun y ↦
        ⟨fun i ↦ -(y.1 i : ℤ) - 1, by
          have hy := (Finset.mem_finsuppAntidiag.mp y.2).1
          rw [mem_negativeExponents]
          refine ⟨?_, fun i ↦ by omega⟩
          simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Nat.cast_sum, hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          omega⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
        have := (mem_negativeExponents.mp x.2).2 i
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; omega
      right_inv := fun y ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]

section ProjAsymptoticTable

variable (k : Type u) [Field k] {M : Type u} [AddCommMonoid M] [Module k M] {κ : Type*} [Fintype κ]

/-- On $\mathbb{P}^d_k = \mathrm{Proj}(\mathrm{Sym}_k(M))$ ($d \ge 1$), every twisting class
$[\mathcal{O}(n)]$ has finite $q$-th cohomology over $k$ in every degree $q \in \mathbb{N}$. -/
theorem finiteCohomology_projTwistingClass (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) (n : ℤ) (q : ℕ) :
    FiniteCohomology k q (projTwistingClass k M n) := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [projTwistingClass_def, finiteCohomology_mk]
  exact b.finite_cohomology_twistingSheaf n q

private lemma ennrealAsymptoticCohomology_top_projTwistingClass_neg (b : Module.Basis κ k M)
    (d' : ℕ) (hκ : Fintype.card κ = d' + 2) {c : ℕ} (hc_pos : 1 ≤ c) :
    (projTwistingClass k M (-(c : ℤ))).ennrealAsymptoticCohomology k (d' + 1) (d' + 1) =
      (c : ℝ≥0∞) ^ (d' + 1) := by
  let u : ℕ → ℝ := fun m ↦
    ∏ j ∈ Finset.range (d' + 1), ((c : ℝ) - ((d' + 1 - j : ℕ) : ℝ) / (m : ℝ))
  have htend_real : Filter.Tendsto u Filter.atTop (𝓝 ((c : ℝ) ^ (d' + 1))) := by
    have hfn (l : ℕ) : Filter.Tendsto
        (fun m : ℕ ↦ ∏ j ∈ Finset.range l, ((c : ℝ) - ((d' + 1 - j : ℕ) : ℝ) / (m : ℝ)))
        Filter.atTop (𝓝 ((c : ℝ) ^ l)) := by
      induction l with
      | zero => simp
      | succ l ih =>
        have hfac : Filter.Tendsto (fun m : ℕ ↦ (c : ℝ) - ((d' + 1 - l : ℕ) : ℝ) / (m : ℝ))
            Filter.atTop (𝓝 ((c : ℝ) - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa only [Finset.prod_range_succ, pow_succ, sub_zero] using ih.mul hfac
    exact hfn (d' + 1)
  have hofReal_tend : Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal (u m)) Filter.atTop
      (𝓝 ((c : ℝ≥0∞) ^ (d' + 1))) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto ((c : ℝ) ^ (d' + 1))).comp htend_real
    rwa [ENNReal.ofReal_pow (Nat.cast_nonneg c), ENNReal.ofReal_natCast] at h1
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k (d' + 1) ((projTwistingClass k M (-(c : ℤ))) ^ m) : ℝ≥0∞) *
        ((d' + 1).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ (d' + 1)) = ENNReal.ofReal (u m) := by
    refine (eventually_ge_atTop (d' + 2)).mono fun m hm ↦ ?_
    have hmc : d' + 2 ≤ m * c := le_trans hm (Nat.le_mul_of_pos_right m hc_pos)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmd_pos : (0 : ℝ) < (m : ℝ) ^ (d' + 1) := pow_pos hm_pos _
    rw [projTwistingClass_pow, show (m : ℤ) * -(c : ℤ) = -((m * c : ℕ) : ℤ) by push_cast; ring,
      projTwistingClass_def, cohomologyFinrank_mk]
    have hrk := b.finrank_cohomology_top_twistingSheaf (-((m * c : ℕ) : ℤ)) hκ
    rw [natCard_negativeExponents (by omega : Fintype.card κ ≤ m * c), hκ] at hrk
    have hprod_nat : ((d' + 2).multichoose (m * c - (d' + 2)) * (d' + 1).factorial : ℕ) =
        ∏ j ∈ Finset.range (d' + 1), (m * c - (d' + 1 - j)) := by
      rw [Nat.multichoose_eq, mul_comm,
        show d' + 2 + (m * c - (d' + 2)) - 1 = m * c - (d' + 2) + 1 + (d' + 1) - 1 by omega,
        ← Nat.choose_symm_of_eq_add
          (by omega : m * c - (d' + 2) + 1 + (d' + 1) - 1 = d' + 1 + (m * c - (d' + 2))),
        ← Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_prod_range]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj; omega
    have hu_eq : u m = (((d' + 2).multichoose (m * c - (d' + 2)) : ℝ) * ((d' + 1).factorial : ℝ)) /
        ((m : ℝ) ^ (d' + 1)) := by
      have hnum_real : (((d' + 2).multichoose (m * c - (d' + 2)) : ℝ) *
          ((d' + 1).factorial : ℝ)) =
          ∏ j ∈ Finset.range (d' + 1), ((m : ℝ) * (c : ℝ) - ((d' + 1 - j : ℕ) : ℝ)) := by
        have hcast := congrArg (Nat.cast : ℕ → ℝ) hprod_nat
        rw [Nat.cast_mul, Nat.cast_prod] at hcast
        refine hcast.trans (Finset.prod_congr rfl fun j hj ↦ ?_)
        have := Finset.mem_range.mp hj
        rw [Nat.cast_sub (by omega : d' + 1 - j ≤ m * c), Nat.cast_mul]
      have hden_real : ((m : ℝ) ^ (d' + 1)) = ∏ _j ∈ Finset.range (d' + 1), (m : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hnum_real, hden_real, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by field_simp
    change (Module.finrank k (Scheme.Modules.Cohomology
        (Proj.twistingSheaf (homogeneousSubmodule k M) (-((m * c : ℕ) : ℤ))) (d' + 1)) :
      ℝ≥0∞) * ((d' + 1).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ (d' + 1)) = ENNReal.ofReal (u m)
    rw [hrk, hu_eq, ENNReal.ofReal_div_of_pos hmd_pos, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg m),
      ENNReal.ofReal_natCast]
  rw [ennrealAsymptoticCohomology_def, Filter.limsup_congr hev, hofReal_tend.limsup_eq]

/-- **Complete extended asymptotic cohomology table on projective space $\mathbb{P}^d_k$.** For
$d \ge 1$, a basis of $M$ of cardinality $d + 1$, $n \in \mathbb{Z}$, and $q \in \mathbb{N}$,
$\widehat{h}^{q,\infty}_{k,d}(\mathbb{P}^d_k, [\mathcal{O}(n)])$ equals $(\max(n, 0))^d$ at $q = 0$,
$(\max(-n, 0))^d$ at $q = d$, and $0$ in all other degrees. -/
theorem ennrealAsymptoticCohomology_projTwistingClass (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) (n : ℤ) (q : ℕ) :
    (projTwistingClass k M n).ennrealAsymptoticCohomology k d q =
      if q = 0 then ((max n 0).toNat : ℝ≥0∞) ^ d
      else if q = d then ((max (-n) 0).toNat : ℝ≥0∞) ^ d
      else 0 := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [↓reduceIte, ennrealAsymptoticCohomology_zero]
    exact ennrealVolume_projTwistingClass k b hd hκ n
  simp only [hq0, ↓reduceIte]
  by_cases hqd : q = d
  · subst hqd; simp only [↓reduceIte]
    rcases le_or_gt 0 n with hn | hn
    · have hmax : (max (-n) 0).toNat = 0 := by rw [max_eq_right (neg_nonpos.mpr hn)]; rfl
      rw [hmax, Nat.cast_zero, zero_pow (by omega)]
      refine ennrealAsymptoticCohomology_eq_zero_of_eventually_eq_zero
        ((eventually_ge_atTop 1).mono fun m hm1 ↦ ?_)
      have hmn : -(Fintype.card κ : ℤ) < (m : ℤ) * n := by
        have hnonneg : (0 : ℤ) ≤ (m : ℤ) * n := mul_nonneg (by omega) hn; omega
      have : Subsingleton (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (homogeneousSubmodule k M) ((m : ℤ) * n)) q) :=
        b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hmn (Nat.pos_of_ne_zero hq0)
      rw [projTwistingClass_pow, projTwistingClass_def, cohomologyFinrank_mk]
      exact Module.finrank_zero_of_subsingleton
    · obtain ⟨c, hc_pos, rfl⟩ : ∃ c : ℕ, 1 ≤ c ∧ n = -(c : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
      have hmax : (max (- -(c : ℤ)) 0).toNat = c := by
        rw [neg_neg, max_eq_left (Nat.cast_nonneg c), Int.toNat_natCast]
      obtain ⟨d', rfl⟩ : ∃ d' : ℕ, q = d' + 1 := ⟨q - 1, by omega⟩
      rw [hmax]
      exact ennrealAsymptoticCohomology_top_projTwistingClass_neg k b d' (by omega) hc_pos
  simp only [hqd, ↓reduceIte]
  refine ennrealAsymptoticCohomology_eq_zero_of_eventually_eq_zero (Eventually.of_forall fun m ↦ ?_)
  rw [projTwistingClass_pow, projTwistingClass_def, cohomologyFinrank_mk]
  rcases lt_or_gt_of_ne hqd with hlt | hgt
  · have := b.subsingleton_cohomology_twistingSheaf_of_lt_card ((m : ℤ) * n)
      (Nat.pos_of_ne_zero hq0) (by omega)
    exact Module.finrank_zero_of_subsingleton
  · have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    have := b.subsingleton_cohomology_proj_of_card_le
      (Proj.twistingSheaf (homogeneousSubmodule k M) ((m : ℤ) * n)) q (by omega)
    exact Module.finrank_zero_of_subsingleton

/-- Every twisting class $[\mathcal{O}(n)]$ on $\mathbb{P}^d_k$ ($d \ge 1$) has bounded degree-$d$
$q$-th cohomology growth over $k$ in every cohomological degree $q \in \mathbb{N}$. -/
theorem hasBoundedCohomologyGrowth_projTwistingClass (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) (n : ℤ) (q : ℕ) :
    (projTwistingClass k M n).HasBoundedCohomologyGrowth k d q := by
  refine ⟨fun m _ ↦ projTwistingClass_pow k M n m ▸
    finiteCohomology_projTwistingClass k b hd hκ ((m : ℤ) * n) q, ?_⟩
  rw [ennrealAsymptoticCohomology_projTwistingClass k b hd hκ n q]
  split_ifs
  · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  · exact ENNReal.zero_ne_top

private lemma toReal_max_toNat_pow (z : ℤ) (d : ℕ) :
    (((max z 0).toNat : ℝ≥0∞) ^ d).toReal = (max (z : ℝ) 0) ^ d := by
  rw [ENNReal.toReal_pow, ENNReal.toReal_natCast]
  congr 1
  rcases le_or_gt 0 z with hz | hz
  · rw [max_eq_left hz, max_eq_left (by exact_mod_cast hz : (0 : ℝ) ≤ (z : ℝ))]
    exact_mod_cast Int.toNat_of_nonneg hz
  · rw [max_eq_right hz.le, max_eq_right (by exact_mod_cast hz.le : (z : ℝ) ≤ 0)]; simp

/-- **Complete real asymptotic cohomology table on projective space $\mathbb{P}^d_k$.** For
$d \ge 1$, a basis of $M$ of cardinality $d + 1$, $n \in \mathbb{Z}$, and $q \in \mathbb{N}$,
$\widehat{h}^q_{k,d}(\mathbb{P}^d_k, [\mathcal{O}(n)])$ equals $(\max(n, 0))^d$ at $q = 0$,
$(\max(-n, 0))^d$ at $q = d$, and $0$ when $q \notin \{0, d\}$. -/
theorem asymptoticCohomology_projTwistingClass (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) (n : ℤ) (q : ℕ) :
    (projTwistingClass k M n).asymptoticCohomology k d q =
      if q = 0 then (max (n : ℝ) 0) ^ d
      else if q = d then (max (-n : ℝ) 0) ^ d
      else 0 := by
  rw [asymptoticCohomology_def, ennrealAsymptoticCohomology_projTwistingClass k b hd hκ n q]
  split_ifs with hq0 hqd
  · exact toReal_max_toNat_pow n d
  · simpa only [Int.cast_neg] using toReal_max_toNat_pow (-n) d
  · exact ENNReal.toReal_zero

end ProjAsymptoticTable

section ProjectiveLineWitnesses

/-- Positive top-degree witness on $\mathbb{P}^1_{\mathbb{Q}}$: the anti-hyperplane class
$[\mathcal{O}(-1)]$ satisfies
$\widehat{h}^1_{\mathbb{Q},1}(\mathbb{P}^1_{\mathbb{Q}}, [\mathcal{O}(-1)]) = 1$. -/
theorem asymptoticCohomology_one_projTwistingClass_neg_one_projectiveLine_rat :
    (projTwistingClass ℚ (Fin 2 → ℚ) (-1)).asymptoticCohomology ℚ 1 1 = 1 := by
  have h := asymptoticCohomology_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) (-1) 1
  norm_num at h; exact h

/-- Strict positivity witness on $\mathbb{P}^1_{\mathbb{Q}}$:
$\widehat{h}^1_{\mathbb{Q},1}(\mathbb{P}^1_{\mathbb{Q}}, [\mathcal{O}(-1)]) > 0$. -/
theorem asymptoticCohomology_one_projTwistingClass_neg_one_pos_projectiveLine_rat :
    0 < (projTwistingClass ℚ (Fin 2 → ℚ) (-1)).asymptoticCohomology ℚ 1 1 := by
  rw [asymptoticCohomology_one_projTwistingClass_neg_one_projectiveLine_rat]
  exact zero_lt_one

/-- Vanishing top-degree witness on $\mathbb{P}^1_{\mathbb{Q}}$: the hyperplane class
$[\mathcal{O}(1)]$ satisfies
$\widehat{h}^1_{\mathbb{Q},1}(\mathbb{P}^1_{\mathbb{Q}}, [\mathcal{O}(1)]) = 0$. -/
theorem asymptoticCohomology_one_projTwistingClass_one_projectiveLine_rat :
    (projTwistingClass ℚ (Fin 2 → ℚ) 1).asymptoticCohomology ℚ 1 1 = 0 := by
  have h := asymptoticCohomology_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) 1 1
  norm_num at h; exact h

/-- Non-vacuity witness on $\mathbb{P}^1_{\mathbb{Q}}$: there exists a Picard class with bounded
degree-$1$ first-cohomology growth over $\mathbb{Q}$ and strictly positive $\widehat{h}^1 = 1$. -/
theorem exists_asymptoticCohomology_one_pos_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ),
      a.HasBoundedCohomologyGrowth ℚ 1 1 ∧ a.asymptoticCohomology ℚ 1 1 = 1 ∧
        0 < a.asymptoticCohomology ℚ 1 1 :=
  ⟨projTwistingClass ℚ (Fin 2 → ℚ) (-1),
    hasBoundedCohomologyGrowth_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
      (by simp : Fintype.card (Fin 2) = 1 + 1) (-1) 1,
    asymptoticCohomology_one_projTwistingClass_neg_one_projectiveLine_rat,
    asymptoticCohomology_one_projTwistingClass_neg_one_pos_projectiveLine_rat⟩

/-- Non-tautology witness on $\mathbb{P}^1_{\mathbb{Q}}$: there exists a big Picard class with
bounded degree-$1$ first-cohomology growth over $\mathbb{Q}$ whose $\widehat{h}^1$ vanishes. -/
theorem exists_asymptoticCohomology_one_eq_zero_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ),
      IsBig ℚ 1 a ∧ a.HasBoundedCohomologyGrowth ℚ 1 1 ∧ a.asymptoticCohomology ℚ 1 1 = 0 :=
  ⟨projTwistingClass ℚ (Fin 2 → ℚ) 1,
    isBig_projTwistingClass_one_projectiveLine_rat,
    hasBoundedCohomologyGrowth_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
      (by simp : Fintype.card (Fin 2) = 1 + 1) 1 1,
    asymptoticCohomology_one_projTwistingClass_one_projectiveLine_rat⟩

end ProjectiveLineWitnesses

end ProjectiveSpace

end TauCeti.AlgebraicGeometry.LineBundleClass
