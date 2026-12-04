module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

import PaperLib.AlgebraicGeometry.Picard.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.ENNReal
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.LineBundle.Germ
import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Volumes of Line Bundles, Bigness, Kodaira's Lemma, and Projective Space

For a scheme $X$ over a field $k$ and $d \in \mathbb{N}$, this module develops the asymptotic
volume invariants of Picard line-bundle classes $a \in \mathrm{Pic}(X)$ (`LineBundleClass X`)
inside `namespace PaperLib.AlgebraicGeometry.LineBundleClass`:

1. **Cohomology ranks, section-growth guards, volume, and bigness**:
   isomorphism-invariant cohomology dimensions
   `PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank` and finiteness predicates
   `PaperLib.AlgebraicGeometry.LineBundleClass.FiniteCohomology`, the $[0, \infty]$-valued
   asymptotic upper limit `PaperLib.AlgebraicGeometry.LineBundleClass.ennrealVolume`, the
   finiteness guard `PaperLib.AlgebraicGeometry.LineBundleClass.HasBoundedSectionGrowth`, the real
   volume `PaperLib.AlgebraicGeometry.LineBundleClass.volume`, and bigness
   `PaperLib.AlgebraicGeometry.LineBundleClass.IsBig`.
2. **Rescaling homogeneity, effective monotonicity, Cartier restriction, and Kodaira's Lemma**:
   the subsequence upper bound $\mathrm{vol}^{\infty}_{k,d}(X, a^p) \le p^d\,
   \mathrm{vol}^{\infty}_{k,d}(X, a)$, exact homogeneity on integral schemes under eventual nonzero
   sections, monotonicity under twisting by classes with nonzero global sections, the effective
   Cartier restriction inequality `cohomologyFinrank_zero_le_add_pullback_of_isEffectiveCartier`,
   and Kodaira's Lemma
`PaperLib.AlgebraicGeometry.LineBundleClass.exists_ge_exists_section_ne_zero_of_ennrealVolume_pos`.
3. **Projective space computation and witnesses**:
   exact volume $\mathrm{vol}_{k,d}(\mathbb{P}^d_k, [\mathcal{O}(n)]) = (\max(n, 0))^d$ and bigness
   characterization $n > 0$ on $\mathbb{P}^d_k = \mathrm{Proj}(\mathrm{Sym}_k(M))$ for a basis of
   cardinality $d + 1$ ($d \ge 1$), plus witnesses on $\mathbb{P}^1_{\mathbb{Q}}$.

## Main definitions

* `PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.FiniteCohomology`
* `PaperLib.AlgebraicGeometry.LineBundleClass.ennrealVolume`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.HasBoundedSectionGrowth`
* `PaperLib.AlgebraicGeometry.LineBundleClass.volume`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsBig`
* `PaperLib.AlgebraicGeometry.LineBundleClass.projTwistingClass`

## Main results

Inside `namespace PaperLib.AlgebraicGeometry.LineBundleClass`:

* `PaperLib.AlgebraicGeometry.LineBundleClass.ennrealVolume_pow`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.volume_pow`
* `PaperLib.AlgebraicGeometry.LineBundleClass.ennrealVolume_le_of_mul_exists_ne_zero`
* `cohomologyFinrank_zero_le_add_pullback_of_isEffectiveCartier`
* `PaperLib.AlgebraicGeometry.LineBundleClass.exists_ge_exists_section_ne_zero_of_ennrealVolume_pos`
* `PaperLib.AlgebraicGeometry.LineBundleClass.ennrealVolume_projTwistingClass`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.volume_projTwistingClass`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.isBig_projTwistingClass_iff`

## Implementation notes

In `exists_ge_exists_section_ne_zero_of_ennrealVolume_pos` and
`cohomologyFinrank_zero_le_add_pullback_of_isEffectiveCartier` (inside
`PaperLib.AlgebraicGeometry.LineBundleClass`), bounding $h^0_k(D, (a|_D)^m)$ via `Module.finrank`
requires explicit `PaperLib.AlgebraicGeometry.LineBundleClass.FiniteCohomology k 0` on the
pulled-back classes, because `Module.finrank` defaults to `0` on infinite-dimensional vector spaces.
## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **48**, Springer-Verlag, Berlin, 2004, DOI `10.1007/978-3-642-18808-4`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York, 1977, DOI `10.1007/978-1-4757-3849-0`.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Filter MonoidalCategory Opposite
  TopologicalSpace
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped ENNReal NNReal Topology

universe u

namespace PaperLib.AlgebraicGeometry.LineBundleClass

/-! ### Part 1: Cohomology Dimension, Finiteness Guard, Volume, and Bigness -/

noncomputable section Definitions

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The $q$-th sheaf cohomology dimension $h^q_k(X, a) = \dim_k H^q(X, \mathcal{L}) \in \mathbb{N}$
of a Picard line-bundle class $a \in \mathrm{Pic}(X)$ over a field $k$, descended along
isomorphisms of invertible sheaves. -/
def cohomologyFinrank (q : ℕ) (a : LineBundleClass X) : ℕ :=
  lift (fun L ↦ Module.finrank k (Scheme.Modules.Cohomology L.obj q))
    (fun _ _ ⟨e⟩ ↦ Scheme.Modules.finrank_cohomology_congr k e q) a

/-- Unfolding lemma for `cohomologyFinrank` as the quotient lift of the $k$-dimension of
sheaf cohomology. -/
theorem cohomologyFinrank_def (q : ℕ) (a : LineBundleClass X) :
    cohomologyFinrank k q a =
      lift (fun L ↦ Module.finrank k (Scheme.Modules.Cohomology L.obj q))
        (fun _ _ ⟨e⟩ ↦ Scheme.Modules.finrank_cohomology_congr k e q) a := by rfl

/-- Evaluation of `cohomologyFinrank` on the Picard class $[\mathcal{L}]$ of an invertible
sheaf $\mathcal{L}$. -/
@[simp, grind =]
theorem cohomologyFinrank_mk (q : ℕ) (L : InvertibleSheaf X) :
    cohomologyFinrank k q (mk L) = Module.finrank k (Scheme.Modules.Cohomology L.obj q) :=
  lift_mk L

/-- At degree $q = 0$, the cohomology dimension of $[\mathcal{L}]$ equals the dimension of the
$k$-vector space of global sections $\Gamma(X, \mathcal{L})$. -/
theorem cohomologyFinrank_zero_mk_eq_finrank_globalSections (L : InvertibleSheaf X) :
    cohomologyFinrank k 0 (mk L) = Module.finrank k Γ(L.obj, ⊤) :=
  (cohomologyFinrank_mk k 0 L).trans
    (Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections k L.obj)

/-- Predicate that a Picard line-bundle class $a \in \mathrm{Pic}(X)$ has finite-dimensional $q$-th
sheaf cohomology over $k$. -/
def FiniteCohomology (q : ℕ) (a : LineBundleClass X) : Prop :=
  lift (fun L ↦ FiniteDimensional k (Scheme.Modules.Cohomology L.obj q))
    (fun _ _ ⟨e⟩ ↦ propext (Scheme.Modules.finiteDimensional_cohomology_congr k e q)) a

/-- Unfolding lemma for `FiniteCohomology` as the quotient lift of finite-dimensionality of
sheaf cohomology over $k$. -/
theorem finiteCohomology_def (q : ℕ) (a : LineBundleClass X) :
    FiniteCohomology k q a =
      lift (fun L ↦ FiniteDimensional k (Scheme.Modules.Cohomology L.obj q))
        (fun _ _ ⟨e⟩ ↦ propext (Scheme.Modules.finiteDimensional_cohomology_congr k e q)) a := by
  rfl

/-- The Picard class $[\mathcal{L}]$ has finite $q$-th cohomology over $k$ if and only if
$H^q(X, \mathcal{L})$ is finite-dimensional over $k$. -/
@[simp, grind =]
theorem finiteCohomology_mk (q : ℕ) (L : InvertibleSheaf X) :
    FiniteCohomology k q (mk L) ↔ FiniteDimensional k (Scheme.Modules.Cohomology L.obj q) :=
  of_eq (lift_mk L)

/-- At degree $q = 0$, $[\mathcal{L}]$ has finite $0$-th cohomology over $k$ if and only if the
global section space $\Gamma(X, \mathcal{L})$ is finite-dimensional over $k$. -/
theorem finiteCohomology_zero_mk_iff (L : InvertibleSheaf X) :
    FiniteCohomology k 0 (mk L) ↔ FiniteDimensional k Γ(L.obj, ⊤) :=
  (finiteCohomology_mk k 0 L).trans
    (Module.Finite.equiv_iff (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X L.obj))

/-- The extended degree-$d$ volume $\mathrm{vol}^{\infty}_{k,d}(X, a) =
\limsup_{m \to \infty} d!\, h^0_k(X, a^m) / m^d \in [0, \infty]$ of $a \in \mathrm{Pic}(X)$. -/
def ennrealVolume (d : ℕ) (a : LineBundleClass X) : ℝ≥0∞ :=
  Filter.limsup
    (fun m : ℕ ↦ (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d))
    Filter.atTop

/-- Unfolding lemma for `ennrealVolume` as the asymptotic upper limit
$\limsup_{m \to \infty} d!\, h^0_k(X, a^m) / m^d$ in $\mathbb{R}_{\ge 0}^{\infty}$. -/
theorem ennrealVolume_def (d : ℕ) (a : LineBundleClass X) :
    ennrealVolume k d a =
      Filter.limsup
        (fun m : ℕ ↦
          (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d))
        Filter.atTop := by rfl

/-- Predicate that $a \in \mathrm{Pic}(X)$ has bounded degree-$d$ section growth over $k$: every
positive tensor power $a^m$ ($m \ge 1$) has finite-dimensional $0$-th cohomology over $k$ and
$\mathrm{vol}^{\infty}_{k,d}(X, a) < \infty$. -/
def HasBoundedSectionGrowth (d : ℕ) (a : LineBundleClass X) : Prop :=
  (∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m)) ∧ ennrealVolume k d a ≠ ⊤

/-- Definitional equality for `HasBoundedSectionGrowth` in terms of finite $0$-th cohomology of
all positive powers and finiteness of `ennrealVolume`. -/
theorem hasBoundedSectionGrowth_def (d : ℕ) (a : LineBundleClass X) :
    HasBoundedSectionGrowth k d a =
      ((∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m)) ∧ ennrealVolume k d a ≠ ⊤) := by rfl

/-- Equivalence characterizing `HasBoundedSectionGrowth` by finite $0$-th cohomology of all
positive powers $a^m$ ($m \ge 1$) and finiteness of `ennrealVolume`. -/
@[grind =]
theorem hasBoundedSectionGrowth_iff {d : ℕ} {a : LineBundleClass X} :
    HasBoundedSectionGrowth k d a ↔
      (∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m)) ∧ ennrealVolume k d a ≠ ⊤ := by rfl

variable {k} in
/-- Every positive power $a^m$ ($m \ge 1$) of a class with bounded degree-$d$ section growth
over $k$ has finite $0$-th cohomology over $k$. -/
theorem HasBoundedSectionGrowth.finiteCohomology {d : ℕ} {a : LineBundleClass X}
    (ha : HasBoundedSectionGrowth k d a) {m : ℕ} (hm : 0 < m) :
    FiniteCohomology k 0 (a ^ m) := ha.1 m hm

variable {k} in
/-- A class with bounded degree-$d$ section growth over $k$ has finite extended degree-$d$
volume. -/
theorem HasBoundedSectionGrowth.ennrealVolume_ne_top {d : ℕ} {a : LineBundleClass X}
    (ha : HasBoundedSectionGrowth k d a) :
    ennrealVolume k d a ≠ ⊤ := ha.2

/-- The real degree-$d$ volume $\mathrm{vol}_{k,d}(X, a) \in \mathbb{R}_{\ge 0}$ of a Picard
line-bundle class $a \in \mathrm{Pic}(X)$, obtained as the real projection of
`ennrealVolume k d a`. -/
def volume (d : ℕ) (a : LineBundleClass X) : ℝ :=
  (ennrealVolume k d a).toReal

/-- Unfolding lemma for `volume` as `(ennrealVolume k d a).toReal`. -/
theorem volume_def (d : ℕ) (a : LineBundleClass X) :
    volume k d a = (ennrealVolume k d a).toReal := by rfl

/-- The real volume $\mathrm{vol}_{k,d}(X, a)$ is always nonnegative. -/
theorem volume_nonneg (d : ℕ) (a : LineBundleClass X) :
    0 ≤ volume k d a := ENNReal.toReal_nonneg

variable {k} in
/-- When $\mathrm{vol}^{\infty}_{k,d}(X, a) \ne \infty$, casting `volume k d a` back into
$\mathbb{R}_{\ge 0}^{\infty}$ recovers `ennrealVolume k d a`. -/
theorem ofReal_volume_eq {d : ℕ} {a : LineBundleClass X} (h : ennrealVolume k d a ≠ ⊤) :
    ENNReal.ofReal (volume k d a) = ennrealVolume k d a := ENNReal.ofReal_toReal h

variable {k} in
/-- Under bounded degree-$d$ section growth over $k$, casting `volume k d a` back into
$\mathbb{R}_{\ge 0}^{\infty}$ recovers `ennrealVolume k d a`. -/
theorem HasBoundedSectionGrowth.ofReal_volume_eq {d : ℕ} {a : LineBundleClass X}
    (ha : HasBoundedSectionGrowth k d a) :
    ENNReal.ofReal (volume k d a) = ennrealVolume k d a :=
  PaperLib.AlgebraicGeometry.LineBundleClass.ofReal_volume_eq ha.ennrealVolume_ne_top

/-- Characterization of finiteness of the extended degree-$d$ volume by an eventual polynomial
bound $h^0_k(X, a^m) \le C m^d$ on section dimensions. -/
theorem ennrealVolume_ne_top_iff (d : ℕ) (a : LineBundleClass X) :
    ennrealVolume k d a ≠ ⊤ ↔
      ∃ C : ℝ≥0, ∀ᶠ m : ℕ in Filter.atTop,
        (cohomologyFinrank k 0 (a ^ m) : ℝ) ≤ C * (m : ℝ) ^ d := by
  constructor
  · intro h
    let B : ℝ≥0 := (ennrealVolume k d a).toNNReal + 1
    have hlt : ennrealVolume k d a < (B : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal h]; exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
    refine ⟨B, ((Filter.eventually_lt_of_limsup_lt hlt).and (eventually_ge_atTop 1)).mono
      fun m ⟨hm, _⟩ ↦ ?_⟩
    have hm0 : (m : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    have hcoe : ((((cohomologyFinrank k 0 (a ^ m) : ℝ≥0) * (d.factorial : ℝ≥0) /
        ((m : ℝ≥0) ^ d) : ℝ≥0) : ℝ≥0∞)) < (B : ℝ≥0∞) := by
      simpa [ENNReal.coe_div hm0] using hm
    have hnn : (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) * (d.factorial : ℝ≥0) ≤
        B * (m : ℝ≥0) ^ d :=
      (div_le_iff₀ (pos_iff_ne_zero.mpr hm0)).mp (ENNReal.coe_lt_coe.mp hcoe).le
    have hfac : (1 : ℝ≥0) ≤ (d.factorial : ℝ≥0) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos d)
    have hle : (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) ≤ B * (m : ℝ≥0) ^ d :=
      (le_mul_of_one_le_right (by positivity) hfac).trans hnn
    exact_mod_cast hle
  · rintro ⟨C, hC⟩
    let B : ℝ≥0 := C * (d.factorial : ℝ≥0)
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) ≤
          (B : ℝ≥0∞) := by
      refine (hC.and (eventually_ge_atTop 1)).mono fun m ⟨hm, _⟩ ↦ ?_
      have hm0 : (m : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      have hnn : (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) ≤ C * (m : ℝ≥0) ^ d := by exact_mod_cast hm
      have hdiv : (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) * (d.factorial : ℝ≥0) /
          ((m : ℝ≥0) ^ d) ≤ B := by
        rw [div_le_iff₀ (pos_iff_ne_zero.mpr hm0)]
        calc
          (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) * (d.factorial : ℝ≥0)
            ≤ (C * (m : ℝ≥0) ^ d) * (d.factorial : ℝ≥0) := by gcongr
          _ = B * (m : ℝ≥0) ^ d := by dsimp [B]; ring
      simpa [ENNReal.coe_div hm0] using ENNReal.coe_le_coe.mpr hdiv
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (Filter.limsup_le_of_le (by isBoundedDefault) hev)

variable {k} in
/-- A class with bounded degree-$d$ section growth over $k$ admits a constant
$C \in \mathbb{R}_{\ge 0}$ such that $h^0_k(X, a^m) \le C m^d$ for all sufficiently large $m$. -/
theorem HasBoundedSectionGrowth.exists_eventually_cohomologyFinrank_le
    {d : ℕ} {a : LineBundleClass X} (ha : HasBoundedSectionGrowth k d a) :
    ∃ C : ℝ≥0, ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k 0 (a ^ m) : ℝ) ≤ C * (m : ℝ) ^ d :=
  (ennrealVolume_ne_top_iff k d a).mp ha.ennrealVolume_ne_top

/-- Predicate that a Picard line-bundle class $a \in \mathrm{Pic}(X)$ is *big of dimension $d$ over
$k$*: it has bounded degree-$d$ section growth over $k$ and strictly positive extended volume. -/
def IsBig (d : ℕ) (a : LineBundleClass X) : Prop :=
  HasBoundedSectionGrowth k d a ∧ 0 < ennrealVolume k d a

/-- Definitional equality for `IsBig` as bounded degree-$d$ section growth together with strict
positivity of `ennrealVolume`. -/
theorem isBig_def (d : ℕ) (a : LineBundleClass X) :
    IsBig k d a = (HasBoundedSectionGrowth k d a ∧ 0 < ennrealVolume k d a) := by rfl

/-- Equivalence characterizing `IsBig` by bounded degree-$d$ section growth and strict
positivity of `ennrealVolume`. -/
@[grind =]
theorem isBig_iff {d : ℕ} {a : LineBundleClass X} :
    IsBig k d a ↔ HasBoundedSectionGrowth k d a ∧ 0 < ennrealVolume k d a := by rfl

/-- Bigness of $a$ over $k$ is equivalent to bounded degree-$d$ section growth together with
strict positivity of the real volume `volume k d a`. -/
theorem isBig_iff_volume_pos {d : ℕ} {a : LineBundleClass X} :
    IsBig k d a ↔ HasBoundedSectionGrowth k d a ∧ 0 < volume k d a := by
  refine ⟨fun ⟨ha, hpos⟩ ↦ ⟨ha, ENNReal.toReal_pos hpos.ne' ha.ennrealVolume_ne_top⟩,
    fun ⟨ha, hpos⟩ ↦ ⟨ha, ?_⟩⟩
  rw [← ha.ofReal_volume_eq]; exact ENNReal.ofReal_pos.mpr hpos

variable {k} in
/-- Every big class of dimension $d$ over $k$ has bounded degree-$d$ section growth over $k$. -/
theorem IsBig.hasBoundedSectionGrowth {d : ℕ} {a : LineBundleClass X} (h : IsBig k d a) :
    HasBoundedSectionGrowth k d a := h.1

variable {k} in
/-- Every big class of dimension $d$ over $k$ has strictly positive extended degree-$d$ volume
over $k$. -/
theorem IsBig.ennrealVolume_pos {d : ℕ} {a : LineBundleClass X} (h : IsBig k d a) :
    0 < ennrealVolume k d a := h.2

variable {k} in
/-- Every big class of dimension $d$ over $k$ has strictly positive real degree-$d$ volume
over $k$. -/
theorem IsBig.volume_pos {d : ℕ} {a : LineBundleClass X} (h : IsBig k d a) :
    0 < volume k d a := (isBig_iff_volume_pos k).mp h |>.2

end Definitions

/-! ### Part 2: Homogeneity, Effective Monotonicity, Cartier Restriction, and Kodaira's Lemma -/

noncomputable section SubsequenceBound

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- For every integer $p \ge 1$, the extended volume of $a^p$ satisfies the subsequence upper bound
$\mathrm{vol}^{\infty}_{k,d}(X, a^p) \le p^d\, \mathrm{vol}^{\infty}_{k,d}(X, a)$. -/
theorem ennrealVolume_pow_le (d : ℕ) (a : LineBundleClass X) {p : ℕ} (hp : 0 < p) :
    ennrealVolume k d (a ^ p) ≤ (p : ℝ≥0∞) ^ d * ennrealVolume k d a := by
  let u : ℕ → ℝ≥0∞ := fun n ↦
    (cohomologyFinrank k 0 (a ^ n) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((n : ℝ≥0∞) ^ d)
  have hterm : ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k 0 ((a ^ p) ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) =
        (p : ℝ≥0∞) ^ d * u (p * m) := by
    refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
    have hm0 : (m : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    have hpm0 : ((p * m : ℕ) : ℝ≥0) ^ d ≠ 0 :=
      pow_ne_zero d (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hp.ne' (by omega)))
    have hp0 : (p : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hp.ne')
    have hnn : ((cohomologyFinrank k 0 (a ^ (p * m)) : ℝ≥0) * (d.factorial : ℝ≥0) /
        ((m : ℝ≥0) ^ d)) =
        (p : ℝ≥0) ^ d * ((cohomologyFinrank k 0 (a ^ (p * m)) : ℝ≥0) * (d.factorial : ℝ≥0) /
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
  have hle : Filter.limsup (fun m ↦ u (p * m)) Filter.atTop ≤ Filter.limsup u Filter.atTop :=
    Filter.limsup_le_limsup_of_le htend
  rw [ennrealVolume_def, ennrealVolume_def, Filter.limsup_congr hterm,
    ENNReal.limsup_const_mul_of_ne_top hptop]
  exact mul_le_mul_right hle _

variable {k} in
/-- Positive tensor powers preserve bounded degree-$d$ section growth over $k$. -/
theorem HasBoundedSectionGrowth.pow {d : ℕ} {a : LineBundleClass X}
    (ha : HasBoundedSectionGrowth k d a) {p : ℕ} (hp : 0 < p) :
    HasBoundedSectionGrowth k d (a ^ p) := by
  refine ⟨fun m hm ↦ pow_mul a p m ▸ ha.finiteCohomology (Nat.mul_pos hp hm), ?_⟩
  have hptop : ((p : ℝ≥0∞) ^ d) * ennrealVolume k d a ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)) ha.ennrealVolume_ne_top
  exact ne_top_of_le_ne_top hptop (ennrealVolume_pow_le k d a hp)

variable {k} in
/-- When $\mathrm{vol}^{\infty}_{k,d}(X, a) < \infty$, the real volume satisfies
$\mathrm{vol}_{k,d}(X, a^p) \le p^d\, \mathrm{vol}_{k,d}(X, a)$ for every $p \ge 1$. -/
theorem volume_pow_le {d : ℕ} {a : LineBundleClass X} (ha : ennrealVolume k d a ≠ ⊤)
    {p : ℕ} (hp : 0 < p) :
    volume k d (a ^ p) ≤ (p : ℝ) ^ d * volume k d a := by
  have hrhs : ((p : ℝ≥0∞) ^ d) * ennrealVolume k d a ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)) ha
  simpa [volume_def, ENNReal.toReal_mul, ENNReal.toReal_pow] using
    ENNReal.toReal_mono hrhs (ennrealVolume_pow_le k d a hp)

end SubsequenceBound

noncomputable section IntegralMonotonicity

private lemma genericPoint_mem_nonvanishingLocus_of_ne_zero_aux {X : Scheme.{u}} [IsIntegral X]
    {L : InvertibleSheaf X} {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    genericPoint X ∈ L.obj.nonvanishingLocus s := by
  obtain ⟨U, hηU, _, ⟨e⟩⟩ := TauCeti.SheafOfModules.exists_dense_open_trivialization L.obj
  let : Nonempty U := ⟨⟨genericPoint X, hηU⟩⟩
  let sU : Γ(L.obj, U) := L.obj.presheaf.map U.leTop.op s
  let r : Γ(X, U) := L.obj.trivializationCoordinate e (𝟙 U) sU
  have hsU : sU ≠ 0 := fun h0 ↦
    hs (L.map_injective_of_isIntegral U.leTop (h0.trans (map_zero _).symm))
  have hr : r ≠ 0 := fun h0 ↦
    hsU ((L.obj.trivializationCoordinate e (𝟙 U)).injective (h0.trans (map_zero _).symm))
  have hgerm : X.presheaf.germ U (genericPoint X) hηU r ≠ 0 := fun h0 ↦ hr <| by
    apply X.germToFunctionField_injective U
    rw [map_zero, ← X.algebraMap_germ_eq_germToFunctionField hηU, h0, map_zero]
  have hf := isField_stalk_of_closure_mem_irreducibleComponents X (genericPoint X)
    (by simp [irreducibleComponents_eq_singleton])
  obtain ⟨inv_g, hinv⟩ := hf.mul_inv_cancel hgerm
  have hmem : genericPoint X ∈ X.basicOpen r :=
    (X.mem_basicOpen r (genericPoint X) hηU).mpr ⟨⟨_, inv_g, hinv, mul_comm _ inv_g ▸ hinv⟩, rfl⟩
  rw [← L.obj.nonvanishingLocus_eq_basicOpen e (𝟙 U) sU,
    Scheme.Modules.nonvanishingLocus_map] at hmem
  exact hmem.2

private lemma tmulSection_top_ne_zero_aux {X : Scheme.{u}} [IsIntegral X]
    {B E : InvertibleSheaf X} {s : Γ(B.obj, ⊤)} {t : Γ(E.obj, ⊤)} (hs : s ≠ 0) (ht : t ≠ 0) :
    InvertibleSheaf.tmulSection B E ⊤ s t ≠ 0 := fun h0 ↦ by
  have hmem : genericPoint X ∈
      (InvertibleSheaf.tensorProduct B E).obj.nonvanishingLocus
        (InvertibleSheaf.tmulSection B E ⊤ s t) := by
    rw [InvertibleSheaf.nonvanishingLocus_tmulSection]
    exact ⟨genericPoint_mem_nonvanishingLocus_of_ne_zero_aux hs,
      genericPoint_mem_nonvanishingLocus_of_ne_zero_aux ht⟩
  rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hmem; exact hmem

private def tmulRightLinearMap_aux (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (B E : InvertibleSheaf X) (t : Γ(E.obj, ⊤)) :
    Γ(B.obj, ⊤) →ₗ[k] Γ((InvertibleSheaf.tensorProduct B E).obj, ⊤) where
  toFun s := InvertibleSheaf.tmulSection B E ⊤ s t
  map_add' s₁ s₂ := InvertibleSheaf.tmulSection_add_left B E ⊤ s₁ s₂ t
  map_smul' r s := by
    rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
      InvertibleSheaf.tmulSection_smul_left, ← Scheme.Modules.base_smul_globalSections]

private lemma tmulRightLinearMap_injective_aux (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] (B E : InvertibleSheaf X) {t : Γ(E.obj, ⊤)}
    (ht : t ≠ 0) : Function.Injective (tmulRightLinearMap_aux k B E t) :=
  (injective_iff_map_eq_zero _).mpr fun s hs ↦ by
    by_contra hs0; exact tmulSection_top_ne_zero_aux hs0 ht hs

private lemma exists_section_pow_ne_zero_aux {X : Scheme.{u}} [IsIntegral X]
    {e : LineBundleClass X}
    (he : ∃ E : InvertibleSheaf X, mk E = e ∧ ∃ t : Γ(E.obj, ⊤), t ≠ 0) (m : ℕ) :
    ∃ Eₘ : InvertibleSheaf X, mk Eₘ = e ^ m ∧ ∃ tₘ : Γ(Eₘ.obj, ⊤), tₘ ≠ 0 := by
  obtain ⟨E, rfl, t, ht⟩ := he
  induction m with
  | zero =>
    let s₀ : Γ((InvertibleSheaf.trivial X).obj, ⊤) :=
      (InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤))
    have hs₀ : s₀ ≠ 0 := fun h0 ↦ by
      have hloc : (InvertibleSheaf.trivial X).obj.nonvanishingLocus s₀ = ⊤ :=
        (Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit X).symm
          (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤)))).trans
          ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(X, ⊤))).trans X.basicOpen_one)
      have hmem : genericPoint X ∈ (InvertibleSheaf.trivial X).obj.nonvanishingLocus s₀ := by
        rw [hloc]; exact Opens.mem_top _
      rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hmem; exact hmem
    exact ⟨InvertibleSheaf.trivial X, by rw [pow_zero, mk_trivial], s₀, hs₀⟩
  | succ m ih =>
    obtain ⟨Eₘ, hEₘ, tₘ, htₘ⟩ := ih
    exact ⟨InvertibleSheaf.tensorProduct Eₘ E, by rw [mk_tensorProduct, hEₘ, pow_succ],
      InvertibleSheaf.tmulSection Eₘ E ⊤ tₘ t, tmulSection_top_ne_zero_aux htₘ ht⟩

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

/-- On an integral $k$-scheme $X$, if $e \in \mathrm{Pic}(X)$ admits a nonzero global section and
$b \cdot e$ has finite $0$-th cohomology over $k$, then $b$ also has finite $0$-th cohomology over
$k$. -/
theorem finiteCohomology_zero_of_mul_exists_ne_zero {b e : LineBundleClass X}
    (he : ∃ E : InvertibleSheaf X, mk E = e ∧ ∃ t : Γ(E.obj, ⊤), t ≠ 0)
    (hbe : FiniteCohomology k 0 (b * e)) :
    FiniteCohomology k 0 b := by
  obtain ⟨B, rfl⟩ := mk_surjective b; obtain ⟨E, rfl, t, ht⟩ := he
  rw [← mk_tensorProduct, finiteCohomology_zero_mk_iff] at hbe
  rw [finiteCohomology_zero_mk_iff]
  exact Module.Finite.of_injective _ (tmulRightLinearMap_injective_aux k B E ht)

/-- On an integral $k$-scheme $X$, if $e \in \mathrm{Pic}(X)$ admits a nonzero global section and
$b \cdot e$ has finite $0$-th cohomology over $k$, then $h^0_k(X, b) \le h^0_k(X, b \cdot e)$. -/
theorem cohomologyFinrank_zero_le_of_mul_exists_ne_zero {b e : LineBundleClass X}
    (he : ∃ E : InvertibleSheaf X, mk E = e ∧ ∃ t : Γ(E.obj, ⊤), t ≠ 0)
    (hbe : FiniteCohomology k 0 (b * e)) :
    cohomologyFinrank k 0 b ≤ cohomologyFinrank k 0 (b * e) := by
  obtain ⟨B, rfl⟩ := mk_surjective b; obtain ⟨E, rfl, t, ht⟩ := he
  rw [← mk_tensorProduct, finiteCohomology_zero_mk_iff] at hbe
  rw [← mk_tensorProduct, cohomologyFinrank_zero_mk_eq_finrank_globalSections,
    cohomologyFinrank_zero_mk_eq_finrank_globalSections]
  exact LinearMap.finrank_le_finrank_of_injective (tmulRightLinearMap_injective_aux k B E ht)

/-- **Effective monotonicity of extended volume.** On an integral $k$-scheme $X$, if
$e \in \mathrm{Pic}(X)$ admits a nonzero global section and $(a \cdot e)^m$ has finite $0$-th
cohomology over $k$ for every $m \ge 1$, then
$\mathrm{vol}^{\infty}_{k,d}(X, a) \le \mathrm{vol}^{\infty}_{k,d}(X, a \cdot e)$. -/
theorem ennrealVolume_le_of_mul_exists_ne_zero (d : ℕ) {a e : LineBundleClass X}
    (he : ∃ E : InvertibleSheaf X, mk E = e ∧ ∃ t : Γ(E.obj, ⊤), t ≠ 0)
    (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 ((a * e) ^ m)) :
    ennrealVolume k d a ≤ ennrealVolume k d (a * e) := by
  refine Filter.limsup_le_limsup ((eventually_ge_atTop 1).mono fun m hm1 ↦ ?_)
  have hle : cohomologyFinrank k 0 (a ^ m) ≤ cohomologyFinrank k 0 ((a * e) ^ m) := by
    rw [mul_pow]
    exact cohomologyFinrank_zero_le_of_mul_exists_ne_zero k (exists_section_pow_ne_zero_aux he m)
      (mul_pow a e m ▸ hfin m hm1)
  gcongr

variable {k} in
/-- Effective monotonicity for bounded section growth and real volume on an integral $k$-scheme. -/
theorem volume_le_of_mul_exists_ne_zero {d : ℕ} {a e : LineBundleClass X}
    (he : ∃ E : InvertibleSheaf X, mk E = e ∧ ∃ t : Γ(E.obj, ⊤), t ≠ 0)
    (hae : HasBoundedSectionGrowth k d (a * e)) :
    HasBoundedSectionGrowth k d a ∧ volume k d a ≤ volume k d (a * e) := by
  have hle := ennrealVolume_le_of_mul_exists_ne_zero k d he (fun _ hm ↦ hae.finiteCohomology hm)
  exact ⟨⟨fun m hm ↦ finiteCohomology_zero_of_mul_exists_ne_zero k
      (exists_section_pow_ne_zero_aux he m) (mul_pow a e m ▸ hae.finiteCohomology hm),
    ne_top_of_le_ne_top hae.ennrealVolume_ne_top hle⟩,
    ENNReal.toReal_mono hae.ennrealVolume_ne_top hle⟩

/-- **Exact rescaling homogeneity of extended volume.** On an integral $k$-scheme $X$, for every
$p \ge 1$, if either $\mathrm{vol}^{\infty}_{k,d}(X, a) = 0$ or $a^n$ eventually has finite $0$-th
cohomology and nonzero global sections, then
$\mathrm{vol}^{\infty}_{k,d}(X, a^p) = p^d\, \mathrm{vol}^{\infty}_{k,d}(X, a)$. -/
theorem ennrealVolume_pow (d : ℕ) (a : LineBundleClass X) {p : ℕ} (hp : 0 < p)
    (h : ennrealVolume k d a = 0 ∨
      ((∀ᶠ n : ℕ in Filter.atTop, FiniteCohomology k 0 (a ^ n)) ∧
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ L : InvertibleSheaf X, mk L = a ^ n ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0)) :
    ennrealVolume k d (a ^ p) = (p : ℝ≥0∞) ^ d * ennrealVolume k d a := by
  refine le_antisymm (ennrealVolume_pow_le k d a hp) ?_
  rcases h with h0 | ⟨hfin, N₀, hsec⟩
  · simp [h0]
  by_cases htop : ennrealVolume k d (a ^ p) = ⊤
  · rw [htop]; exact le_top
  let V : ℝ≥0 := (ennrealVolume k d (a ^ p)).toNNReal
  have hV : ennrealVolume k d (a ^ p) = (V : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
  obtain ⟨M_fin, hM_fin⟩ := eventually_atTop.mp hfin
  let q : ℕ → ℕ := fun n ↦ n / p + N₀ + 1
  have hqn_gt (n : ℕ) : n + N₀ < p * q n := by
    have hdiv : n < p * (n / p + 1) := by
      have := Nat.div_add_mod n p; have := Nat.mod_lt n hp; linarith
    have hpN : N₀ ≤ p * N₀ := Nat.le_mul_of_pos_left N₀ hp
    calc
      n + N₀ < p * (n / p + 1) + p * N₀ := by omega
      _ = p * q n := by dsimp [q]; ring
  have hq_atTop : Filter.Tendsto q Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨p * b, fun n hn ↦ by
      have h1 := Nat.div_le_div_right (c := p) hn
      rw [Nat.mul_div_cancel_left b hp] at h1; dsimp [q]; omega⟩
  have hbound (ε : ℝ≥0) (hε : 0 < ε) :
      ennrealVolume k d a ≤ (((1 / (p : ℝ≥0) + ε) ^ d * (V + ε) : ℝ≥0) : ℝ≥0∞) := by
    have hv_lt : ennrealVolume k d (a ^ p) < ((V + ε : ℝ≥0) : ℝ≥0∞) := by
      rw [hV]; exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right V hε)
    have hev_v := hq_atTop.eventually (Filter.eventually_lt_of_limsup_lt hv_lt)
    obtain ⟨M_ε, hM_ε⟩ := exists_nat_gt ((N₀ + 1 : ℝ) / (ε : ℝ))
    have hev_u : ∀ᶠ n : ℕ in Filter.atTop,
        (cohomologyFinrank k 0 (a ^ n) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((n : ℝ≥0∞) ^ d) ≤
          (((1 / (p : ℝ≥0) + ε) ^ d * (V + ε) : ℝ≥0) : ℝ≥0∞) := by
      refine (hev_v.and (eventually_ge_atTop (max (max M_fin M_ε) 1))).mono fun n ⟨hvn, hn⟩ ↦ ?_
      have hn_fin : M_fin ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn_ε : M_ε ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hgt := hqn_gt n
      let r : ℕ := p * q n - n
      have hpq_ge : M_fin ≤ p * q n :=
        le_trans hn_fin (Nat.le_of_lt (lt_of_le_of_lt (Nat.le_add_right n N₀) hgt))
      have hfin_pq : FiniteCohomology k 0 ((a ^ p) ^ q n) :=
        pow_mul a p (q n) ▸ hM_fin (p * q n) hpq_ge
      have hrk : cohomologyFinrank k 0 (a ^ n) ≤ cohomologyFinrank k 0 ((a ^ p) ^ q n) := by
        have hmul_eq : a ^ n * a ^ r = (a ^ p) ^ q n := by
          rw [← pow_add, show n + r = p * q n by omega, pow_mul]
        rw [← hmul_eq] at hfin_pq ⊢
        exact cohomologyFinrank_zero_le_of_mul_exists_ne_zero k (hsec r (by omega)) hfin_pq
      have hq0 : (q n : ℝ≥0) ^ d ≠ 0 :=
        pow_ne_zero d (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n / p + N₀)))
      have hn0 : (n : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      have hvn_coe : (((cohomologyFinrank k 0 ((a ^ p) ^ q n) : ℝ≥0) * (d.factorial : ℝ≥0) /
          ((q n : ℝ≥0) ^ d) : ℝ≥0) : ℝ≥0∞) < ((V + ε : ℝ≥0) : ℝ≥0∞) := by
        simpa [ENNReal.coe_div hq0] using hvn
      have hvn_nn : (cohomologyFinrank k 0 ((a ^ p) ^ q n) : ℝ≥0) * (d.factorial : ℝ≥0) /
          ((q n : ℝ≥0) ^ d) ≤ V + ε := (ENNReal.coe_lt_coe.mp hvn_coe).le
      have hratio : (q n : ℝ≥0) / (n : ℝ≥0) ≤ 1 / (p : ℝ≥0) + ε := by
        have hn_pos : (0 : ℝ) < n := by positivity
        have hp_pos : (0 : ℝ) < p := by positivity
        have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) :=
          (le_div_iff₀ hp_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n p)
        have hN_div : (N₀ + 1 : ℝ) / (n : ℝ) ≤ (ε : ℝ) := by
          have hltn : (N₀ + 1 : ℝ) < (n : ℝ) * (ε : ℝ) :=
            (div_lt_iff₀ (NNReal.coe_pos.mpr hε)).mp (lt_of_lt_of_le hM_ε (Nat.cast_le.mpr hn_ε))
          exact ((div_lt_iff₀ hn_pos).mpr (by linarith)).le
        have hq_real : (q n : ℝ) / (n : ℝ) ≤ 1 / (p : ℝ) + (ε : ℝ) := by
          rw [show (q n : ℝ) = ((n / p : ℕ) : ℝ) + (N₀ + 1 : ℝ) by dsimp [q]; push_cast; ring,
            add_div]
          have h1 : ((n / p : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (p : ℝ) :=
            (div_le_div_of_nonneg_right hdiv_le hn_pos.le).trans_eq (by field_simp)
          linarith
        exact_mod_cast hq_real
      have hun_nn : (cohomologyFinrank k 0 (a ^ n) : ℝ≥0) * (d.factorial : ℝ≥0) /
          ((n : ℝ≥0) ^ d) ≤ (1 / (p : ℝ≥0) + ε) ^ d * (V + ε) := by
        have hrk_nn : (cohomologyFinrank k 0 (a ^ n) : ℝ≥0) ≤
            (cohomologyFinrank k 0 ((a ^ p) ^ q n) : ℝ≥0) := by exact_mod_cast hrk
        calc
          (cohomologyFinrank k 0 (a ^ n) : ℝ≥0) * (d.factorial : ℝ≥0) / ((n : ℝ≥0) ^ d)
            ≤ (cohomologyFinrank k 0 ((a ^ p) ^ q n) : ℝ≥0) * (d.factorial : ℝ≥0) /
                ((n : ℝ≥0) ^ d) := by gcongr
          _ = ((q n : ℝ≥0) / (n : ℝ≥0)) ^ d *
                ((cohomologyFinrank k 0 ((a ^ p) ^ q n) : ℝ≥0) * (d.factorial : ℝ≥0) /
                  ((q n : ℝ≥0) ^ d)) := by rw [div_pow]; field_simp
          _ ≤ (1 / (p : ℝ≥0) + ε) ^ d * (V + ε) := by gcongr
      simpa [ENNReal.coe_div hn0] using ENNReal.coe_le_coe.mpr hun_nn
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev_u
  have hatop : ennrealVolume k d a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hbound 1 zero_lt_one)
  let W : ℝ≥0 := (ennrealVolume k d a).toNNReal
  have hW : ennrealVolume k d a = (W : ℝ≥0∞) := (ENNReal.coe_toNNReal hatop).symm
  have hcont : Continuous (fun ε : ℝ ↦ (1 / (p : ℝ) + ε) ^ d * ((V : ℝ) + ε)) :=
    ((continuous_const.add continuous_id).pow d).mul (continuous_const.add continuous_id)
  have htend : Filter.Tendsto (fun ε : ℝ ↦ (1 / (p : ℝ) + ε) ^ d * ((V : ℝ) + ε))
      (𝓝[>] 0) (𝓝 ((1 / (p : ℝ)) ^ d * (V : ℝ))) := by
    simpa only [add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hWV_div : (W : ℝ) ≤ (1 / (p : ℝ)) ^ d * (V : ℝ) := by
    refine ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun (ε : ℝ) (hε : 0 < ε) ↦ ?_))
    have hb := hbound ⟨ε, hε.le⟩ hε; rw [hW] at hb; exact_mod_cast ENNReal.coe_le_coe.mp hb
  have _ : (0 : ℝ) < p := by positivity
  have hWV : (p : ℝ) ^ d * (W : ℝ) ≤ (V : ℝ) := by
    calc
      (p : ℝ) ^ d * (W : ℝ) ≤ (p : ℝ) ^ d * ((1 / (p : ℝ)) ^ d * (V : ℝ)) := by gcongr
      _ = (V : ℝ) := by rw [one_div_pow]; field_simp
  rw [hW, hV]
  exact_mod_cast ENNReal.coe_le_coe.mpr (by exact_mod_cast hWV : (p : ℝ≥0) ^ d * W ≤ V)

/-- **Exact rescaling homogeneity of real volume.** On an integral $k$-scheme $X$, for every
$p \ge 1$, under the hypotheses of `ennrealVolume_pow`,
$\mathrm{vol}_{k,d}(X, a^p) = p^d\, \mathrm{vol}_{k,d}(X, a)$. -/
theorem volume_pow (d : ℕ) (a : LineBundleClass X) {p : ℕ} (hp : 0 < p)
    (h : ennrealVolume k d a = 0 ∨
      ((∀ᶠ n : ℕ in Filter.atTop, FiniteCohomology k 0 (a ^ n)) ∧
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ L : InvertibleSheaf X, mk L = a ^ n ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0)) :
    volume k d (a ^ p) = (p : ℝ) ^ d * volume k d a := by
  rw [volume_def, volume_def, ennrealVolume_pow k d a hp h, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

variable {k} in
/-- **Bigness transfer from big lower bounds.** On an integral $k$-scheme $X$, if $H$ is big of
dimension $d$ over $k$, $a$ has bounded degree-$d$ section growth over $k$, and $a^p \cdot H^{-1}$
admits a nonzero global section for some $p \ge 1$, then $a$ is big of dimension $d$ over $k$ and
$\mathrm{vol}_{k,d}(X, H) \le p^d\, \mathrm{vol}_{k,d}(X, a)$. -/
theorem isBig_and_volume_le_of_mul_inv_exists_ne_zero {d : ℕ} {a H : LineBundleClass X}
    (hH : IsBig k d H) (ha : HasBoundedSectionGrowth k d a) {p : ℕ} (hp : 0 < p)
    (he : ∃ E : InvertibleSheaf X, mk E = a ^ p * H⁻¹ ∧ ∃ t : Γ(E.obj, ⊤), t ≠ 0) :
    IsBig k d a ∧ volume k d H ≤ (p : ℝ) ^ d * volume k d a := by
  have hmul : H * (a ^ p * H⁻¹) = a ^ p := by rw [mul_comm (a ^ p) H⁻¹, mul_inv_cancel_left]
  have hap : HasBoundedSectionGrowth k d (H * (a ^ p * H⁻¹)) := by rw [hmul]; exact ha.pow hp
  have hvol_le : volume k d H ≤ volume k d (H * (a ^ p * H⁻¹)) :=
    (volume_le_of_mul_exists_ne_zero he hap).2
  rw [hmul] at hvol_le
  have hbound : volume k d H ≤ (p : ℝ) ^ d * volume k d a :=
    hvol_le.trans (volume_pow_le ha.ennrealVolume_ne_top hp)
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ d := by positivity
  have ha_pos : 0 < volume k d a :=
    pos_of_mul_pos_right (lt_of_lt_of_le hH.volume_pos hbound) hp_pos.le
  exact ⟨(isBig_iff_volume_pos k).mpr ⟨ha, ha_pos⟩, hbound⟩

end IntegralMonotonicity

noncomputable section KodairaLemma

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Twisting a Picard class $b$ having finite $0$-th cohomology over $k$ by the invertible ideal
sheaf $[\mathcal{I}]$ of an effective Cartier divisor preserves finiteness of $0$-th cohomology,
without any integrality or properness hypothesis on $X$. -/
theorem finiteCohomology_zero_mul_mk_toInvertibleSheaf_of_isEffectiveCartier
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {b : LineBundleClass X}
    (hb : FiniteCohomology k 0 b) :
    FiniteCohomology k 0 (b * mk hI.toInvertibleSheaf) := by
  obtain ⟨L, rfl⟩ := mk_surjective b
  rw [finiteCohomology_mk] at hb; rw [← mk_tensorProduct, finiteCohomology_mk]
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hE : E.obj = L.obj := ObjectProperty.ιOfLE_obj_obj _ L
  let S : ShortComplex X.Modules :=
    (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  have hS : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  let e₂ : S.X₂ ≅ L.obj :=
    eqToIso ((congrArg (· ⊗ _) hE).trans
      (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm)) ≪≫ ρ_ L.obj
  have : FiniteDimensional k (Scheme.Modules.Cohomology S.X₂ 0) :=
    (Scheme.Modules.finiteDimensional_cohomology_congr k e₂ 0).mpr hb
  have := hS.mono_f
  let e₁ : (InvertibleSheaf.tensorProduct L hI.toInvertibleSheaf).obj ≅ S.X₁ :=
    InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf ≪≫
      eqToIso ((congrArg (L.obj ⊗ ·) hI.toInvertibleSheaf_obj).trans
        (congrArg (· ⊗ I.sheaf) hE.symm))
  exact (Scheme.Modules.finiteDimensional_cohomology_congr k e₁ 0).mpr
    (Scheme.Modules.finiteDimensional_cohomology_zero_of_mono k X S.f)

/-- **Scheme-theoretic effective Cartier restriction rank inequality.** For an effective Cartier
ideal sheaf $\mathcal{I} \subseteq \mathcal{O}_X$ cutting out $D = V(\mathcal{I}) \hookrightarrow X$
and any $b \in \mathrm{Pic}(X)$ such that both $b$ and $b|_D$ have finite $0$-th cohomology over
$k$, the twisted class $b \cdot [\mathcal{I}]$ has finite $0$-th cohomology over $k$ and satisfies
$h^0_k(X, b) \le h^0_k(X, b \cdot [\mathcal{I}]) + h^0_k(D, b|_D)$. -/
theorem cohomologyFinrank_zero_le_add_pullback_of_isEffectiveCartier
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {b : LineBundleClass X}
    (hb : FiniteCohomology k 0 b)
    (hbD : FiniteCohomology k 0 (pullback I.subschemeι b)) :
    FiniteCohomology k 0 (b * mk hI.toInvertibleSheaf) ∧
      cohomologyFinrank k 0 b ≤
        cohomologyFinrank k 0 (b * mk hI.toInvertibleSheaf) +
          cohomologyFinrank k 0 (pullback I.subschemeι b) := by
  refine ⟨finiteCohomology_zero_mul_mk_toInvertibleSheaf_of_isEffectiveCartier hI hb, ?_⟩
  obtain ⟨L, rfl⟩ := mk_surjective b
  rw [finiteCohomology_mk] at hb; rw [pullback_mk, finiteCohomology_mk] at hbD
  rw [cohomologyFinrank_mk, ← mk_tensorProduct, cohomologyFinrank_mk, pullback_mk,
    cohomologyFinrank_mk]
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hE : E.obj = L.obj := ObjectProperty.ιOfLE_obj_obj _ L
  let S : ShortComplex X.Modules :=
    (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  have hS : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  let e₁ : (InvertibleSheaf.tensorProduct L hI.toInvertibleSheaf).obj ≅ S.X₁ :=
    InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf ≪≫
      eqToIso ((congrArg (L.obj ⊗ ·) hI.toInvertibleSheaf_obj).trans
        (congrArg (· ⊗ I.sheaf) hE.symm))
  let e₂ : S.X₂ ≅ L.obj :=
    eqToIso ((congrArg (· ⊗ _) hE).trans
      (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm)) ≪≫ ρ_ L.obj
  let e₃ : S.X₃ ≅ (Scheme.Modules.pushforward I.subschemeι).obj
      ((InvertibleSheaf.pullback I.subschemeι).obj L).obj :=
    eqToIso (congrArg (E.obj ⊗ (Scheme.Modules.pushforward I.subschemeι).obj ·)
      (TauCeti.SheafOfModules.tensorUnit_eq I.subscheme.sheaf).symm) ≪≫
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso I.subschemeι E ≪≫
      (Scheme.Modules.pushforward I.subschemeι).mapIso
        (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj I.subschemeι E).trans
          (by rw [hE, InvertibleSheaf.pullback_obj_obj])))
  have hfd₂ : FiniteDimensional k (Scheme.Modules.Cohomology S.X₂ 0) :=
    (Scheme.Modules.finiteDimensional_cohomology_congr k e₂ 0).mpr hb
  have hfd₃ : FiniteDimensional k (Scheme.Modules.Cohomology S.X₃ 0) :=
    (Scheme.Modules.finiteDimensional_cohomology_congr k e₃ 0).mpr
      ((Scheme.Hom.moduleFinite_cohomology_pushforward_iff I.subschemeι k _ 0).mpr hbD)
  have hsub := Scheme.Modules.eulerCharBelow_sub_sub k hS 0
    (fun i hi hpos ↦ by omega)
    (fun i hi ↦ (Nat.lt_one_iff.mp hi).symm ▸ hfd₂) hfd₃
  simp only [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero,
    pow_zero, one_mul, zero_add] at hsub
  rw [← Scheme.Modules.finrank_cohomology_congr k e₁ 0,
    Scheme.Modules.finrank_cohomology_congr k e₂ 0,
    (Scheme.Modules.finrank_cohomology_congr k e₃ 0).trans
      (Scheme.Hom.finrank_cohomology_pushforward I.subschemeι k _ 0)] at hsub
  omega

/-- **Kodaira's Lemma via effective Cartier restriction.** Let $d \ge 1$, assume $a^m$ has finite
$0$-th cohomology over $k$ for all $m \ge 1$ and $\mathrm{vol}^{\infty}_{k,d}(X, a) > 0$, and let
$\mathcal{I} \subseteq \mathcal{O}_X$ be an effective Cartier ideal sheaf cutting out
$D = V(\mathcal{I}) \hookrightarrow X$ such that $(a|_D)^m$ has finite $0$-th cohomology of
dimension at most $C m^{d-1}$ for all $m \ge M_0$. Then for every $M_1 \in \mathbb{N}$ there exists
$m \ge M_1$ such that $a^m \cdot [\mathcal{I}]$ admits a nonzero global section on $X$. -/
theorem exists_ge_exists_section_ne_zero_of_ennrealVolume_pos
    {d : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X}
    (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m))
    (hvol : 0 < ennrealVolume k d a)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hD : ∃ C : ℝ≥0, ∃ M₀ : ℕ, ∀ m ≥ M₀,
      FiniteCohomology k 0 (pullback I.subschemeι (a ^ m)) ∧
        (cohomologyFinrank k 0 (pullback I.subschemeι (a ^ m)) : ℝ) ≤ C * (m : ℝ) ^ (d - 1))
    (M₁ : ℕ) :
    ∃ m ≥ M₁, ∃ L : InvertibleSheaf X,
      mk L = a ^ m * mk hI.toInvertibleSheaf ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  obtain ⟨C, M₀, hCM₀⟩ := hD
  by_contra! hno
  have hvan (m : ℕ) (hm : M₁ ≤ m) :
      cohomologyFinrank k 0 (a ^ m * mk hI.toInvertibleSheaf) = 0 := by
    obtain ⟨L, hL⟩ := mk_surjective (a ^ m * mk hI.toInvertibleSheaf)
    have : Subsingleton Γ(L.obj, ⊤) :=
      ⟨fun s₁ s₂ ↦ (hno m hm L hL s₁).trans (hno m hm L hL s₂).symm⟩
    rw [← hL, cohomologyFinrank_zero_mk_eq_finrank_globalSections]
    exact Module.finrank_zero_of_subsingleton
  let g : ℕ → ℝ≥0 := fun m ↦ (C * (d.factorial : ℝ≥0)) / (m : ℝ≥0)
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) ≤
        (g m : ℝ≥0∞) := by
    refine (eventually_ge_atTop (max (max M₀ M₁) 1)).mono fun m hm ↦ ?_
    have hm0 : M₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have hm1 : M₁ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have hpos : 1 ≤ m := le_trans (le_max_right _ _) hm
    obtain ⟨hDfin, hDle⟩ := hCM₀ m hm0
    have hles := (cohomologyFinrank_zero_le_add_pullback_of_isEffectiveCartier hI
      (hfin m hpos) hDfin).2
    rw [hvan m hm1, zero_add] at hles
    have hrk_le : (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) ≤ C * (m : ℝ≥0) ^ (d - 1) := by
      exact_mod_cast le_trans (Nat.cast_le.mpr hles) hDle
    have hm_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmd_ne : (m : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d hm_ne
    have hpow_split : (m : ℝ≥0) ^ d = (m : ℝ≥0) ^ (d - 1) * (m : ℝ≥0) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    have hnn : (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) * (d.factorial : ℝ≥0) / ((m : ℝ≥0) ^ d) ≤
        g m := by
      dsimp only [g]
      calc
        (cohomologyFinrank k 0 (a ^ m) : ℝ≥0) * (d.factorial : ℝ≥0) / ((m : ℝ≥0) ^ d)
          ≤ (C * (m : ℝ≥0) ^ (d - 1)) * (d.factorial : ℝ≥0) / ((m : ℝ≥0) ^ d) := by gcongr
        _ = (C * (d.factorial : ℝ≥0)) / (m : ℝ≥0) := by
            rw [hpow_split]; have := pow_ne_zero (d - 1) hm_ne; field_simp
    simpa [ENNReal.coe_div hmd_ne] using ENNReal.coe_le_coe.mpr hnn
  have htend_nn : Filter.Tendsto g Filter.atTop (𝓝 (0 : ℝ≥0)) :=
    NNReal.tendsto_coe.mp (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlim0 : Filter.limsup (fun m ↦ (g m : ℝ≥0∞)) Filter.atTop = 0 := by
    simpa using (ENNReal.tendsto_coe.mpr htend_nn).limsup_eq
  exact not_lt_of_ge ((Filter.limsup_le_limsup hev).trans_eq hlim0) hvol

/-- Specialization of Kodaira's Lemma to big line-bundle classes $a \in \mathrm{Pic}(X)$. -/
theorem IsBig.exists_ge_exists_section_ne_zero
    {d : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X} (ha : IsBig k d a)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hD : ∃ C : ℝ≥0, ∃ M₀ : ℕ, ∀ m ≥ M₀,
      FiniteCohomology k 0 (pullback I.subschemeι (a ^ m)) ∧
        (cohomologyFinrank k 0 (pullback I.subschemeι (a ^ m)) : ℝ) ≤ C * (m : ℝ) ^ (d - 1))
    (M₁ : ℕ) :
    ∃ m ≥ M₁, ∃ L : InvertibleSheaf X,
      mk L = a ^ m * mk hI.toInvertibleSheaf ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0 :=
  exists_ge_exists_section_ne_zero_of_ennrealVolume_pos hd
    (fun _ hm ↦ ha.hasBoundedSectionGrowth.finiteCohomology hm) ha.ennrealVolume_pos hI hD M₁

end KodairaLemma

/-! ### Part 3: Exact Volume and Bigness on Projective Space $\mathbb{P}^d_k$ -/

noncomputable section ProjectiveSpace

section TwistingClass

variable (R M : Type u) [CommRing R] [AddCommMonoid M] [Module R M]

/-- The Picard class $[\mathcal{O}(n)] \in \mathrm{Pic}(\mathrm{Proj}(\mathrm{Sym}_R(M)))$ of the
$n$-th twisting sheaf on the projective spectrum of a symmetric algebra. -/
def projTwistingClass (n : ℤ) :
    LineBundleClass (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) :=
  mk ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) n,
    TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R M n⟩

/-- Unfolding lemma for `projTwistingClass` as the Picard class of the $n$-th twisting sheaf on
$\mathrm{Proj}(\mathrm{Sym}_R(M))$. -/
theorem projTwistingClass_def (n : ℤ) :
    projTwistingClass R M n =
      mk ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) n,
        TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R M n⟩ := by rfl

/-- In $\mathrm{Pic}(\mathrm{Proj}(\mathrm{Sym}_R(M)))$, $[\mathcal{O}(n)] = [\mathcal{O}(1)]^n$
for every integer $n \in \mathbb{Z}$. -/
theorem projTwistingClass_eq_zpow (n : ℤ) :
    projTwistingClass R M n = projTwistingClass R M 1 ^ n := by
  rw [projTwistingClass_def R M n, projTwistingClass_def R M 1]
  exact Proj.lineBundleClass_twistingSheaf_eq_zpow (_root_.SymmetricAlgebra.ι R M)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M)
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M id (by simp)) n

/-- The $0$-th twisting class $[\mathcal{O}(0)]$ on $\mathrm{Proj}(\mathrm{Sym}_R(M))$ is the
trivial Picard class $1$. -/
@[simp, grind =]
theorem projTwistingClass_zero : projTwistingClass R M 0 = 1 := by
  rw [projTwistingClass_eq_zpow R M 0, zpow_zero]

/-- Additivity of twisting classes on $\mathrm{Proj}(\mathrm{Sym}_R(M))$:
$[\mathcal{O}(m + n)] = [\mathcal{O}(m)] \cdot [\mathcal{O}(n)]$. -/
@[simp, grind =]
theorem projTwistingClass_add (m n : ℤ) :
    projTwistingClass R M (m + n) = projTwistingClass R M m * projTwistingClass R M n := by
  rw [projTwistingClass_eq_zpow R M (m + n), projTwistingClass_eq_zpow R M m,
    projTwistingClass_eq_zpow R M n, zpow_add]

/-- Natural-number tensor powers of twisting classes on $\mathrm{Proj}(\mathrm{Sym}_R(M))$:
$[\mathcal{O}(n)]^m = [\mathcal{O}(m n)]$. -/
@[simp, grind =]
theorem projTwistingClass_pow (n : ℤ) (m : ℕ) :
    projTwistingClass R M n ^ m = projTwistingClass R M ((m : ℤ) * n) := by
  rw [projTwistingClass_eq_zpow R M ((m : ℤ) * n), projTwistingClass_eq_zpow R M n,
    ← zpow_natCast, ← zpow_mul, mul_comm]

end TwistingClass

section ProjVolume

variable (k : Type u) [Field k] {M : Type u} [AddCommMonoid M] [Module k M] {κ : Type*} [Fintype κ]

/-- On $\mathbb{P}^d_k = \mathrm{Proj}(\mathrm{Sym}_k(M))$ ($d \ge 1$), every twisting class
$[\mathcal{O}(n)]$ has finite $0$-th cohomology over $k$. -/
theorem finiteCohomology_zero_projTwistingClass (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) (n : ℤ) :
    FiniteCohomology k 0 (projTwistingClass k M n) := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [projTwistingClass_def, finiteCohomology_mk]
  exact TauCeti.SymmetricAlgebra.finite_cohomology_zero_twistingSheaf n b

/-- **Exact extended volume on projective space $\mathbb{P}^d_k$.** For $d \ge 1$, a basis of
$M$ of cardinality $d + 1$, and any $n \in \mathbb{Z}$,
$\mathrm{vol}^{\infty}_{k,d}(\mathbb{P}^d_k, [\mathcal{O}(n)]) = (\max(n, 0))^d$. -/
theorem ennrealVolume_projTwistingClass (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) (n : ℤ) :
    ennrealVolume k d (projTwistingClass k M n) = ((max n 0).toNat : ℝ≥0∞) ^ d := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hmax : (max n 0).toNat = 0 := by rw [max_eq_right hn.le]; rfl
    rw [hmax, Nat.cast_zero, zero_pow (by omega), ennrealVolume_def]
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        (cohomologyFinrank k 0 ((projTwistingClass k M n) ^ m) : ℝ≥0∞) *
          (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) = 0 := by
      refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
      have hmn : (m : ℤ) * n < 0 := mul_neg_of_pos_of_neg (by omega) hn
      have : Subsingleton (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)
            ((m : ℤ) * n)) 0) :=
        TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hmn b
      rw [projTwistingClass_pow, projTwistingClass_def, cohomologyFinrank_mk,
        Module.finrank_zero_of_subsingleton]; simp
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  · simp only [max_self, Int.toNat_zero, Nat.cast_zero, zero_pow (by omega : d ≠ 0)]
    rw [ennrealVolume_def]
    let g : ℕ → ℝ≥0 := fun m ↦ (d.factorial : ℝ≥0) / ((m : ℝ≥0) ^ d)
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        (cohomologyFinrank k 0 ((projTwistingClass k M 0) ^ m) : ℝ≥0∞) *
          (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) = (g m : ℝ≥0∞) := by
      refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
      have hm0 : (m : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      rw [projTwistingClass_pow, mul_zero, projTwistingClass_def, cohomologyFinrank_mk]
      have hrk : Module.finrank k (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) (0 : ℕ)) 0) =
          1 := by
        rw [TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf 0 b, hκ,
          Nat.multichoose_eq, add_zero, Nat.add_sub_cancel, Nat.choose_zero_right]
      change (Module.finrank k (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) (0 : ℕ)) 0) :
        ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) = (g m : ℝ≥0∞)
      rw [hrk, Nat.cast_one, one_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
        ← ENNReal.coe_pow, ← ENNReal.coe_div hm0]
    have htend_nn : Filter.Tendsto g Filter.atTop (𝓝 (0 : ℝ≥0)) :=
      NNReal.tendsto_coe.mp (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_natCast_atTop_atTop))
    rw [Filter.limsup_congr hev]
    simpa using (ENNReal.tendsto_coe.mpr htend_nn).limsup_eq
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn.le⟩
    rw [show (max (a : ℤ) 0).toNat = a by rw [max_eq_left hn.le, Int.toNat_natCast],
      ennrealVolume_def]
    let g : ℕ → ℕ → ℝ≥0 := fun e m ↦
      ∏ j ∈ Finset.range e, ((a : ℝ≥0) + ((j + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0))
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        (cohomologyFinrank k 0 ((projTwistingClass k M (a : ℤ)) ^ m) : ℝ≥0∞) *
          (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) = (g d m : ℝ≥0∞) := by
      refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
      have hm_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm0 : (m : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d hm_ne
      rw [projTwistingClass_pow, show (m : ℤ) * (a : ℤ) = ((m * a : ℕ) : ℤ) by push_cast; rfl,
        projTwistingClass_def, cohomologyFinrank_mk]
      have hrk := TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf (m * a) b
      rw [hκ] at hrk
      have hnn : (((d + 1).multichoose (m * a) : ℝ≥0) * (d.factorial : ℝ≥0)) /
          ((m : ℝ≥0) ^ d) = g d m := by
        have hnum_nat : (d + 1).multichoose (m * a) * d.factorial =
            ∏ j ∈ Finset.range d, (m * a + 1 + j) := by
          rw [Nat.multichoose_eq, mul_comm,
            show d + 1 + m * a - 1 = m * a + 1 + d - 1 by omega,
            ← Nat.choose_symm_of_eq_add (by omega : m * a + 1 + d - 1 = d + m * a),
            ← Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_prod_range]
        have hnum : (((d + 1).multichoose (m * a) : ℝ≥0) * (d.factorial : ℝ≥0)) =
            ∏ j ∈ Finset.range d, ((m * a + 1 + j : ℕ) : ℝ≥0) := by
          exact_mod_cast hnum_nat
        have hden : ((m : ℝ≥0) ^ d) = ∏ _j ∈ Finset.range d, (m : ℝ≥0) := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hnum, hden, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        push_cast; field_simp; ring
      change (Module.finrank k (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)
            ((m * a : ℕ) : ℤ)) 0) :
        ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) = (g d m : ℝ≥0∞)
      rw [hrk, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
        ← ENNReal.coe_natCast, ← ENNReal.coe_pow, ← ENNReal.coe_div hm0, hnn]
    have htend_nn : ∀ e : ℕ, Filter.Tendsto (g e) Filter.atTop (𝓝 ((a : ℝ≥0) ^ e)) := fun e ↦ by
      induction e with
      | zero => simp [g]
      | succ e ih =>
        have hfactor : Filter.Tendsto (fun m : ℕ ↦ (a : ℝ≥0) + ((e + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0))
            Filter.atTop (𝓝 ((a : ℝ≥0) + 0)) :=
          tendsto_const_nhds.add
            (NNReal.tendsto_coe.mp (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
        simpa only [g, Finset.prod_range_succ, pow_succ, add_zero] using ih.mul hfactor
    rw [Filter.limsup_congr hev]
    simpa using (ENNReal.tendsto_coe.mpr (htend_nn d)).limsup_eq

/-- Every twisting class $[\mathcal{O}(n)]$ on $\mathbb{P}^d_k$ ($d \ge 1$) has bounded degree-$d$
section growth over $k$. -/
theorem hasBoundedSectionGrowth_projTwistingClass (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) (n : ℤ) :
    HasBoundedSectionGrowth k d (projTwistingClass k M n) :=
  ⟨fun m _ ↦ projTwistingClass_pow k M n m ▸
      finiteCohomology_zero_projTwistingClass k b hd hκ ((m : ℤ) * n),
    ennrealVolume_projTwistingClass k b hd hκ n ▸ ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)⟩

/-- **Exact real volume on projective space $\mathbb{P}^d_k$.** For $d \ge 1$, a basis of $M$ of
cardinality $d + 1$, and any $n \in \mathbb{Z}$,
$\mathrm{vol}_{k,d}(\mathbb{P}^d_k, [\mathcal{O}(n)]) = (\max(n, 0))^d$. -/
theorem volume_projTwistingClass (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) (n : ℤ) :
    volume k d (projTwistingClass k M n) = (max (n : ℝ) 0) ^ d := by
  rw [volume_def, ennrealVolume_projTwistingClass k b hd hκ n, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]
  congr 1
  rcases le_or_gt 0 n with hn | hn
  · rw [max_eq_left hn, max_eq_left (by exact_mod_cast hn : (0 : ℝ) ≤ (n : ℝ))]
    exact_mod_cast Int.toNat_of_nonneg hn
  · rw [max_eq_right hn.le, max_eq_right (by exact_mod_cast hn.le : (n : ℝ) ≤ 0)]; simp

/-- **Characterization of bigness on projective space $\mathbb{P}^d_k$.** For $d \ge 1$ and a basis
of $M$ of cardinality $d + 1$, $[\mathcal{O}(n)]$ is big of dimension $d$ over $k$ if and only if
$n > 0$. -/
theorem isBig_projTwistingClass_iff (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d)
    (hκ : Fintype.card κ = d + 1) (n : ℤ) :
    IsBig k d (projTwistingClass k M n) ↔ 0 < n := by
  rw [isBig_iff_volume_pos, volume_projTwistingClass k b hd hκ n]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hn ↦ ⟨hasBoundedSectionGrowth_projTwistingClass k b hd hκ n, ?_⟩⟩
  · by_contra! hle
    rw [max_eq_right (by exact_mod_cast hle : (n : ℝ) ≤ 0), zero_pow (by omega)] at hpos
    exact lt_irrefl 0 hpos
  · rw [max_eq_left (by exact_mod_cast hn.le : (0 : ℝ) ≤ (n : ℝ))]
    exact pow_pos (by exact_mod_cast hn) d

end ProjVolume

section ProjectiveLineWitnesses

/-- Positive witness on $\mathbb{P}^1_{\mathbb{Q}}$: the hyperplane class $[\mathcal{O}(1)]$ has
volume $1$. -/
theorem volume_projTwistingClass_one_projectiveLine_rat :
    volume ℚ 1 (projTwistingClass ℚ (Fin 2 → ℚ) 1) = 1 := by
  have h := volume_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) 1
  norm_num at h; exact h

/-- Positive witness on $\mathbb{P}^1_{\mathbb{Q}}$: the hyperplane class $[\mathcal{O}(1)]$ is big
of dimension $1$ over $\mathbb{Q}$. -/
theorem isBig_projTwistingClass_one_projectiveLine_rat :
    IsBig ℚ 1 (projTwistingClass ℚ (Fin 2 → ℚ) 1) :=
  (isBig_projTwistingClass_iff ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) 1).mpr zero_lt_one

/-- Boundary non-bigness witness on $\mathbb{P}^1_{\mathbb{Q}}$: the trivial class
$[\mathcal{O}(0)]$ has volume $0$. -/
theorem volume_projTwistingClass_zero_projectiveLine_rat :
    volume ℚ 1 (projTwistingClass ℚ (Fin 2 → ℚ) 0) = 0 := by
  rw [volume_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) 0]
  norm_num

/-- Boundary non-bigness witness on $\mathbb{P}^1_{\mathbb{Q}}$: the trivial class
$[\mathcal{O}(0)]$ is not big of dimension $1$ over $\mathbb{Q}$. -/
theorem not_isBig_projTwistingClass_zero_projectiveLine_rat :
    ¬ IsBig ℚ 1 (projTwistingClass ℚ (Fin 2 → ℚ) 0) := by
  rw [isBig_projTwistingClass_iff ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) 0]; omega

/-- Negative witness on $\mathbb{P}^1_{\mathbb{Q}}$: the anti-hyperplane class $[\mathcal{O}(-1)]$
has volume $0$. -/
theorem volume_projTwistingClass_neg_one_projectiveLine_rat :
    volume ℚ 1 (projTwistingClass ℚ (Fin 2 → ℚ) (-1)) = 0 := by
  have h := volume_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) (-1)
  norm_num at h; exact h

/-- Negative witness on $\mathbb{P}^1_{\mathbb{Q}}$: the anti-hyperplane class $[\mathcal{O}(-1)]$
is not big of dimension $1$ over $\mathbb{Q}$. -/
theorem not_isBig_projTwistingClass_neg_one_projectiveLine_rat :
    ¬ IsBig ℚ 1 (projTwistingClass ℚ (Fin 2 → ℚ) (-1)) := by
  rw [isBig_projTwistingClass_iff ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) (-1)]; omega

/-- Non-vacuity witness on $\mathbb{P}^1_{\mathbb{Q}}$: there exists a Picard class that is big of
dimension $1$ over $\mathbb{Q}$ with volume $1$. -/
theorem exists_isBig_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), IsBig ℚ 1 a ∧ volume ℚ 1 a = 1 :=
  ⟨projTwistingClass ℚ (Fin 2 → ℚ) 1, isBig_projTwistingClass_one_projectiveLine_rat,
    volume_projTwistingClass_one_projectiveLine_rat⟩

/-- Non-tautology witness on $\mathbb{P}^1_{\mathbb{Q}}$: there exists a Picard class with bounded
degree-$1$ section growth over $\mathbb{Q}$ that is not big. -/
theorem exists_not_isBig_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), HasBoundedSectionGrowth ℚ 1 a ∧ ¬ IsBig ℚ 1 a :=
  ⟨projTwistingClass ℚ (Fin 2 → ℚ) (-1),
    hasBoundedSectionGrowth_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
      (by simp : Fintype.card (Fin 2) = 1 + 1) (-1),
    not_isBig_projTwistingClass_neg_one_projectiveLine_rat⟩

end ProjectiveLineWitnesses

end ProjectiveSpace

end PaperLib.AlgebraicGeometry.LineBundleClass
