module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Waring Rank of Homogeneous Multivariate Polynomials

This module defines the Waring rank of multivariate polynomials over a commutative semiring `R`
and establishes its basic algebraic API, characteristic-zero finiteness via polarization, and
sharp low-rank witnesses over `ℚ`.

A polynomial `F : MvPolynomial σ R` has degree-`d` Waring rank at most `r`
(`PaperLib.MvPolynomial.HasWaringRankAtMost d r F`) if it can be expressed as a weighted sum of
`r` `d`-th powers of homogeneous linear forms,
`F = ∑ i : Fin r, C (c i) * l i ^ d`, where each `l i` is homogeneous of degree `1`.
The Waring rank `PaperLib.MvPolynomial.waringRank d F` is the infimum in `ℕ` of all such lengths
`r`. Because `sInf ∅ = 0` in `ℕ`, general characterizations of `waringRank d F ≤ r` and
`waringRank d F = 0` are guarded by the existence of a finite decomposition
`∃ r, HasWaringRankAtMost d r F`; over a field of characteristic zero (with any variable set),
restricting to `F.vars` and applying polarization
(`TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule`) supplies this existence
hypothesis for every homogeneous polynomial of degree `d`.

## Main declarations

* `PaperLib.MvPolynomial.HasWaringRankAtMost`, `PaperLib.MvPolynomial.waringRank`: Waring rank
  bound predicate and Waring rank function, with
  `PaperLib.MvPolynomial.hasWaringRankAtMost_def`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_iff`, and `PaperLib.MvPolynomial.waringRank_def`.
* `PaperLib.MvPolynomial.hasWaringRankAtMost_zero_iff`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_zero_poly`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_one_of_isHomogeneous`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_pow_of_isHomogeneous`: base rank characterizations.
* `PaperLib.MvPolynomial.HasWaringRankAtMost.mono`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.add`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.C_mul`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.smul`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.sum`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.isHomogeneous`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.rename`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.aeval_linear`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.map`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_rename_equiv_iff`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_smul_iff_of_isUnit`: closure and functoriality rules.
* `PaperLib.MvPolynomial.waringRank_le_of_hasWaringRankAtMost`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_waringRank_of_exists`,
  `PaperLib.MvPolynomial.waringRank_le_iff_of_exists`, `PaperLib.MvPolynomial.waringRank_zero`,
  `PaperLib.MvPolynomial.waringRank_eq_zero_iff_of_exists`,
  `PaperLib.MvPolynomial.waringRank_add_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_sum_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_C_mul_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_smul_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_rename_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_aeval_linear_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_rename_equiv`,
  `PaperLib.MvPolynomial.waringRank_smul_of_isUnit`: general Waring rank inequalities and
  invariances.
* `PaperLib.MvPolynomial.exists_hasWaringRankAtMost_of_isHomogeneous`,
  `PaperLib.MvPolynomial.waringRank_le_iff`, `PaperLib.MvPolynomial.waringRank_eq_zero_iff`,
  `PaperLib.MvPolynomial.waringRank_add_le`, `PaperLib.MvPolynomial.waringRank_sum_le`,
  `PaperLib.MvPolynomial.waringRank_smul_le`, `PaperLib.MvPolynomial.waringRank_rename_le`,
  `PaperLib.MvPolynomial.waringRank_aeval_linear_le`,
  `PaperLib.MvPolynomial.waringRank_smul_of_ne_zero`: characteristic-zero finiteness and
  consequences.
* `PaperLib.MvPolynomial.waringRank_X_sq_eq_one`,
  `PaperLib.MvPolynomial.not_hasWaringRankAtMost_one_X_mul_X`,
  `PaperLib.MvPolynomial.waringRank_X_mul_X_eq_two`: non-vacuity and sharpness witnesses on
  `MvPolynomial (Fin 2) ℚ`.

## References

* A. Iarrobino and V. Kanev, *Power Sums, Gorenstein Algebras, and Determinantal Loci*,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/bfb0093426`.
* J. M. Landsberg, *Tensors: Geometry and Applications*, American Mathematical Society,
  Providence, RI, 2012, `doi:10.1090/gsm/128`.
* J. Jelisiejew, *An upper bound for the Waring rank of a form*, Arch. Math. (2014),
  `doi:10.1007/s00013-014-0632-6`.
* E. Carlini, E. Ventura, and C. Guo, *Real and complex Waring rank of reducible cubic forms*,
  J. Pure Appl. Algebra (2016), `doi:10.1016/j.jpaa.2016.05.007`.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-! ### 1. Definitions and Basic API -/

/-- A polynomial `F : MvPolynomial σ R` has degree-`d` Waring rank at most `r` if it is a
weighted sum of `r` `d`-th powers of homogeneous linear forms over `R`. -/
@[expose]
def HasWaringRankAtMost (d r : ℕ) (F : MvPolynomial σ R) : Prop :=
  ∃ (c : Fin r → R) (l : Fin r → MvPolynomial σ R),
    (∀ i, (l i).IsHomogeneous 1) ∧ ∑ i : Fin r, C (c i) * l i ^ d = F

/-- The degree-`d` Waring rank of a multivariate polynomial `F : MvPolynomial σ R`, defined as
the least `r : ℕ` such that `HasWaringRankAtMost d r F` (defaulting to `0` via `sInf ∅` when no
finite decomposition exists). -/
@[expose]
noncomputable def waringRank (d : ℕ) (F : MvPolynomial σ R) : ℕ :=
  sInf {r : ℕ | HasWaringRankAtMost d r F}

/-- Definitional equality for `HasWaringRankAtMost`. -/
theorem hasWaringRankAtMost_def (d r : ℕ) (F : MvPolynomial σ R) :
    HasWaringRankAtMost d r F =
      (∃ (c : Fin r → R) (l : Fin r → MvPolynomial σ R),
        (∀ i, (l i).IsHomogeneous 1) ∧ ∑ i : Fin r, C (c i) * l i ^ d = F) :=
  rfl

/-- Characterization of `HasWaringRankAtMost` as an existential power-sum representation. -/
@[grind =]
theorem hasWaringRankAtMost_iff (d r : ℕ) (F : MvPolynomial σ R) :
    HasWaringRankAtMost d r F ↔
      ∃ (c : Fin r → R) (l : Fin r → MvPolynomial σ R),
        (∀ i, (l i).IsHomogeneous 1) ∧ ∑ i : Fin r, C (c i) * l i ^ d = F :=
  Iff.rfl

/-- Definitional equality for `waringRank`. -/
theorem waringRank_def (d : ℕ) (F : MvPolynomial σ R) :
    waringRank d F = sInf {r : ℕ | HasWaringRankAtMost d r F} :=
  rfl

/-- A polynomial has degree-`d` Waring rank at most `0` if and only if it is `0`. -/
@[simp high]
theorem hasWaringRankAtMost_zero_iff {d : ℕ} {F : MvPolynomial σ R} :
    HasWaringRankAtMost d 0 F ↔ F = 0 := by
  constructor
  · rintro ⟨c, l, -, hsum⟩
    simpa using hsum.symm
  · rintro rfl
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- The zero polynomial has degree-`d` Waring rank at most `r` for every `r`. -/
@[simp]
theorem hasWaringRankAtMost_zero_poly (d r : ℕ) :
    HasWaringRankAtMost d r (0 : MvPolynomial σ R) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ isHomogeneous_zero σ R 1, by simp⟩

/-- A scalar multiple of the `d`-th power of a linear form has degree-`d` Waring rank at most `1`.
-/
theorem hasWaringRankAtMost_one_of_isHomogeneous {d : ℕ} {l : MvPolynomial σ R}
    (hl : l.IsHomogeneous 1) (c : R) : HasWaringRankAtMost d 1 (C c * l ^ d) :=
  ⟨fun _ ↦ c, fun _ ↦ l, fun _ ↦ hl, by simp⟩

/-- The `d`-th power of a linear form has degree-`d` Waring rank at most `1`. -/
theorem hasWaringRankAtMost_pow_of_isHomogeneous {d : ℕ} {l : MvPolynomial σ R}
    (hl : l.IsHomogeneous 1) : HasWaringRankAtMost d 1 (l ^ d) := by
  simpa using hasWaringRankAtMost_one_of_isHomogeneous (d := d) hl 1

/-! ### 2. Closure, Homogeneity, and Functoriality -/

/-- The sum of polynomials of degree-`d` Waring rank at most `r₁` and `r₂` has degree-`d` Waring
rank at most `r₁ + r₂`. -/
theorem HasWaringRankAtMost.add {d r₁ r₂ : ℕ} {F₁ F₂ : MvPolynomial σ R}
    (hF₁ : HasWaringRankAtMost d r₁ F₁) (hF₂ : HasWaringRankAtMost d r₂ F₂) :
    HasWaringRankAtMost d (r₁ + r₂) (F₁ + F₂) := by
  rcases hF₁ with ⟨c₁, l₁, hl₁, h₁⟩
  rcases hF₂ with ⟨c₂, l₂, hl₂, h₂⟩
  refine ⟨Fin.addCases c₁ c₂, Fin.addCases l₁ l₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [hl₁, hl₂]
  · rw [Fin.sum_univ_add]
    simp [Fin.addCases_left, Fin.addCases_right, h₁, h₂]

/-- `HasWaringRankAtMost` is monotone in the rank bound `r`. -/
theorem HasWaringRankAtMost.mono {d r₁ r₂ : ℕ} {F : MvPolynomial σ R}
    (hr : r₁ ≤ r₂) (hF : HasWaringRankAtMost d r₁ F) : HasWaringRankAtMost d r₂ F := by
  have h := hF.add (hasWaringRankAtMost_zero_poly d (r₂ - r₁))
  rwa [Nat.add_sub_of_le hr, add_zero] at h

/-- Multiplication by a constant polynomial preserves `HasWaringRankAtMost`. -/
theorem HasWaringRankAtMost.C_mul {d r : ℕ} {F : MvPolynomial σ R}
    (a : R) (hF : HasWaringRankAtMost d r F) : HasWaringRankAtMost d r (C a * F) := by
  rcases hF with ⟨c, l, hl, hsum⟩
  exact ⟨fun i ↦ a * c i, l, hl, by simp_rw [map_mul, mul_assoc, ← Finset.mul_sum, hsum]⟩

/-- Scalar multiplication preserves `HasWaringRankAtMost`. -/
theorem HasWaringRankAtMost.smul {d r : ℕ} {F : MvPolynomial σ R}
    (a : R) (hF : HasWaringRankAtMost d r F) : HasWaringRankAtMost d r (a • F) := by
  rw [smul_eq_C_mul]
  exact hF.C_mul a

/-- Finite sums preserve `HasWaringRankAtMost` with additive rank bounds. -/
theorem HasWaringRankAtMost.sum {ι : Type*} {d : ℕ} (s : Finset ι)
    {f : ι → MvPolynomial σ R} {r : ι → ℕ}
    (hf : ∀ i ∈ s, HasWaringRankAtMost d (r i) (f i)) :
    HasWaringRankAtMost d (∑ i ∈ s, r i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any polynomial admitting a degree-`d` Waring decomposition is homogeneous of degree `d`. -/
theorem HasWaringRankAtMost.isHomogeneous {d r : ℕ} {F : MvPolynomial σ R}
    (hF : HasWaringRankAtMost d r F) : F.IsHomogeneous d := by
  rcases hF with ⟨c, l, hl, rfl⟩
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  have hpow : (l i ^ d).IsHomogeneous d := by simpa using (hl i).pow d
  exact hpow.C_mul (c i)

/-- Renaming variables does not increase Waring rank bounds. -/
theorem HasWaringRankAtMost.rename {τ : Type*} {d r : ℕ} {F : MvPolynomial σ R}
    (e : σ → τ) (hF : HasWaringRankAtMost d r F) :
    HasWaringRankAtMost d r (_root_.MvPolynomial.rename e F) := by
  rcases hF with ⟨c, l, hl, rfl⟩
  refine ⟨c, fun i ↦ _root_.MvPolynomial.rename e (l i),
    fun i ↦ (hl i).rename_isHomogeneous, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [map_mul, map_pow]

/-- Substituting homogeneous linear forms for variables does not increase Waring rank bounds. -/
theorem HasWaringRankAtMost.aeval_linear {τ : Type*} {d r : ℕ} {F : MvPolynomial σ R}
    {g : σ → MvPolynomial τ R} (hg : ∀ j, (g j).IsHomogeneous 1)
    (hF : HasWaringRankAtMost d r F) : HasWaringRankAtMost d r (aeval g F) := by
  rcases hF with ⟨c, l, hl, rfl⟩
  refine ⟨c, fun i ↦ aeval g (l i), fun i ↦ by simpa using (hl i).aeval g hg, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [map_mul, map_pow, algebraMap_eq]

/-- Mapping coefficients along a ring homomorphism does not increase Waring rank bounds. -/
theorem HasWaringRankAtMost.map {S : Type*} [CommSemiring S] {d r : ℕ} {F : MvPolynomial σ R}
    (f : R →+* S) (hF : HasWaringRankAtMost d r F) :
    HasWaringRankAtMost d r (_root_.MvPolynomial.map f F) := by
  rcases hF with ⟨c, l, hl, rfl⟩
  refine ⟨fun i ↦ f (c i), fun i ↦ _root_.MvPolynomial.map f (l i),
    fun i ↦ (hl i).map f, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [map_mul, map_pow, map_C]

/-- Renaming variables along a bijection preserves `HasWaringRankAtMost`. -/
theorem hasWaringRankAtMost_rename_equiv_iff {τ : Type*} (e : σ ≃ τ) {d r : ℕ}
    {F : MvPolynomial σ R} :
    HasWaringRankAtMost d r (rename e F) ↔ HasWaringRankAtMost d r F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rename e⟩
  simpa [rename_rename] using h.rename e.symm

/-- Scaling by a unit of `R` preserves `HasWaringRankAtMost`. -/
theorem hasWaringRankAtMost_smul_iff_of_isUnit {d r : ℕ} {F : MvPolynomial σ R} {a : R}
    (ha : IsUnit a) : HasWaringRankAtMost d r (a • F) ↔ HasWaringRankAtMost d r F := by
  rcases ha with ⟨u, rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (u : R)⟩
  simpa [smul_smul] using h.smul (↑u⁻¹ : R)

/-! ### 3. General Properties of `waringRank` -/

/-- A length-`r` Waring decomposition bounds `waringRank d F` above by `r`. -/
theorem waringRank_le_of_hasWaringRankAtMost {d r : ℕ} {F : MvPolynomial σ R}
    (hF : HasWaringRankAtMost d r F) : waringRank d F ≤ r :=
  Nat.sInf_le hF

/-- Whenever `F` admits a finite degree-`d` Waring decomposition, it admits one of length equal to
`waringRank d F`. -/
theorem hasWaringRankAtMost_waringRank_of_exists {d : ℕ} {F : MvPolynomial σ R}
    (hex : ∃ r, HasWaringRankAtMost d r F) : HasWaringRankAtMost d (waringRank d F) F :=
  Nat.sInf_mem (s := {r : ℕ | HasWaringRankAtMost d r F}) hex

/-- When `F` admits some finite Waring decomposition, `waringRank d F ≤ r` is equivalent to
`HasWaringRankAtMost d r F`. -/
theorem waringRank_le_iff_of_exists {d r : ℕ} {F : MvPolynomial σ R}
    (hex : ∃ r₀, HasWaringRankAtMost d r₀ F) :
    waringRank d F ≤ r ↔ HasWaringRankAtMost d r F :=
  ⟨fun h ↦ (hasWaringRankAtMost_waringRank_of_exists hex).mono h,
    waringRank_le_of_hasWaringRankAtMost⟩

/-- The zero polynomial has Waring rank `0` in every degree. -/
@[simp]
theorem waringRank_zero (d : ℕ) : waringRank d (0 : MvPolynomial σ R) = 0 :=
  Nat.eq_zero_of_le_zero (waringRank_le_of_hasWaringRankAtMost (hasWaringRankAtMost_zero_poly d 0))

/-- When `F` admits a finite Waring decomposition, its Waring rank is `0` if and only if `F = 0`.
-/
theorem waringRank_eq_zero_iff_of_exists {d : ℕ} {F : MvPolynomial σ R}
    (hex : ∃ r, HasWaringRankAtMost d r F) : waringRank d F = 0 ↔ F = 0 := by
  rw [← Nat.le_zero, waringRank_le_iff_of_exists hex, hasWaringRankAtMost_zero_iff]

/-- Waring rank is subadditive on polynomials admitting finite decompositions. -/
theorem waringRank_add_le_of_exists {d : ℕ} {F₁ F₂ : MvPolynomial σ R}
    (h₁ : ∃ r, HasWaringRankAtMost d r F₁) (h₂ : ∃ r, HasWaringRankAtMost d r F₂) :
    waringRank d (F₁ + F₂) ≤ waringRank d F₁ + waringRank d F₂ :=
  waringRank_le_of_hasWaringRankAtMost
    ((hasWaringRankAtMost_waringRank_of_exists h₁).add
      (hasWaringRankAtMost_waringRank_of_exists h₂))

/-- Waring rank is subadditive on finite sums of polynomials admitting finite decompositions. -/
theorem waringRank_sum_le_of_exists {ι : Type*} {d : ℕ} (s : Finset ι)
    {f : ι → MvPolynomial σ R} (hf : ∀ i ∈ s, ∃ r, HasWaringRankAtMost d r (f i)) :
    waringRank d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, waringRank d (f i) :=
  waringRank_le_of_hasWaringRankAtMost
    (HasWaringRankAtMost.sum s fun i hi ↦ hasWaringRankAtMost_waringRank_of_exists (hf i hi))

/-- Multiplying by a constant does not increase Waring rank when a decomposition exists. -/
theorem waringRank_C_mul_le_of_exists {d : ℕ} {F : MvPolynomial σ R} (a : R)
    (hF : ∃ r, HasWaringRankAtMost d r F) : waringRank d (C a * F) ≤ waringRank d F :=
  waringRank_le_of_hasWaringRankAtMost ((hasWaringRankAtMost_waringRank_of_exists hF).C_mul a)

/-- Scalar multiplication does not increase Waring rank when a decomposition exists. -/
theorem waringRank_smul_le_of_exists {d : ℕ} {F : MvPolynomial σ R} (a : R)
    (hF : ∃ r, HasWaringRankAtMost d r F) : waringRank d (a • F) ≤ waringRank d F :=
  waringRank_le_of_hasWaringRankAtMost ((hasWaringRankAtMost_waringRank_of_exists hF).smul a)

/-- Variable renaming does not increase Waring rank when a decomposition exists. -/
theorem waringRank_rename_le_of_exists {τ : Type*} {d : ℕ} {F : MvPolynomial σ R}
    (e : σ → τ) (hF : ∃ r, HasWaringRankAtMost d r F) :
    waringRank d (rename e F) ≤ waringRank d F :=
  waringRank_le_of_hasWaringRankAtMost ((hasWaringRankAtMost_waringRank_of_exists hF).rename e)

/-- Linear substitution does not increase Waring rank when a decomposition exists. -/
theorem waringRank_aeval_linear_le_of_exists {τ : Type*} {d : ℕ} {F : MvPolynomial σ R}
    {g : σ → MvPolynomial τ R} (hg : ∀ j, (g j).IsHomogeneous 1)
    (hF : ∃ r, HasWaringRankAtMost d r F) : waringRank d (aeval g F) ≤ waringRank d F :=
  waringRank_le_of_hasWaringRankAtMost
    ((hasWaringRankAtMost_waringRank_of_exists hF).aeval_linear hg)

/-- Renaming variables along a bijection preserves Waring rank unconditionally. -/
theorem waringRank_rename_equiv {τ : Type*} (e : σ ≃ τ) (d : ℕ) (F : MvPolynomial σ R) :
    waringRank d (rename e F) = waringRank d F := by
  simp only [waringRank_def]
  congr 1
  ext r
  exact hasWaringRankAtMost_rename_equiv_iff e

/-- Scaling by a unit of `R` preserves Waring rank unconditionally. -/
theorem waringRank_smul_of_isUnit {d : ℕ} {F : MvPolynomial σ R} {a : R} (ha : IsUnit a) :
    waringRank d (a • F) = waringRank d F := by
  simp only [waringRank_def]
  congr 1
  ext r
  exact hasWaringRankAtMost_smul_iff_of_isUnit ha

end CommSemiring

/-! ### 4. Characteristic-Zero Finiteness via Polarization -/

section Field

variable {σ K : Type*} [Field K]

/-- Scaling by a nonzero field element preserves Waring rank unconditionally. -/
theorem waringRank_smul_of_ne_zero {d : ℕ} {F : MvPolynomial σ K} {a : K} (ha : a ≠ 0) :
    waringRank d (a • F) = waringRank d F :=
  waringRank_smul_of_isUnit ha.isUnit

variable [CharZero K]

/-- **Characteristic-zero Waring finiteness.** Over a field of characteristic zero, every
homogeneous polynomial of degree `d` admits a finite Waring decomposition. -/
theorem exists_hasWaringRankAtMost_of_isHomogeneous {d : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsHomogeneous d) : ∃ r, HasWaringRankAtMost d r F := by
  classical
  obtain ⟨F', hF'⟩ := exists_rename_coe_vars_eq F
  have hF'_hom : F'.IsHomogeneous d :=
    (IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective).mp (hF'.symm ▸ hF)
  have hmem : F' ∈ Submodule.span K
      ((fun x : F.vars → K ↦
        (∑ i, x i • X i : MvPolynomial F.vars K) ^ d) '' Set.univ) := by
    rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ
      (fun q hq ↦ _root_.MvPolynomial.funext fun x ↦ by simpa using hq x (Set.mem_univ x)) d]
    exact (mem_homogeneousSubmodule d F').mpr hF'_hom
  have hex' : ∃ r, HasWaringRankAtMost d r F' := by
    refine Submodule.span_induction ?_ ⟨0, hasWaringRankAtMost_zero_poly d 0⟩
      (fun _ _ _ _ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ ⟨r₁ + r₂, h₁.add h₂⟩)
      (fun a _ _ ⟨r, h⟩ ↦ ⟨r, h.smul a⟩) hmem
    rintro _ ⟨x, -, rfl⟩
    refine ⟨1, hasWaringRankAtMost_pow_of_isHomogeneous ?_⟩
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    rw [smul_eq_C_mul]
    exact isHomogeneous_C_mul_X (x i) i
  obtain ⟨r, hr⟩ := hex'
  exact ⟨r, hF' ▸ hr.rename Subtype.val⟩

/-- Over a field of characteristic zero, `waringRank d F ≤ r` is equivalent to
`HasWaringRankAtMost d r F` for every degree-`d` homogeneous polynomial `F`. -/
theorem waringRank_le_iff {d r : ℕ} {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) :
    waringRank d F ≤ r ↔ HasWaringRankAtMost d r F :=
  waringRank_le_iff_of_exists (exists_hasWaringRankAtMost_of_isHomogeneous hF)

/-- Over a field of characteristic zero, a degree-`d` homogeneous polynomial has Waring rank `0`
if and only if it is `0`. -/
theorem waringRank_eq_zero_iff {d : ℕ} {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) :
    waringRank d F = 0 ↔ F = 0 :=
  waringRank_eq_zero_iff_of_exists (exists_hasWaringRankAtMost_of_isHomogeneous hF)

/-- Over a field of characteristic zero, Waring rank is subadditive on degree-`d` homogeneous
polynomials. -/
theorem waringRank_add_le {d : ℕ} {F₁ F₂ : MvPolynomial σ K}
    (h₁ : F₁.IsHomogeneous d) (h₂ : F₂.IsHomogeneous d) :
    waringRank d (F₁ + F₂) ≤ waringRank d F₁ + waringRank d F₂ :=
  waringRank_add_le_of_exists (exists_hasWaringRankAtMost_of_isHomogeneous h₁)
    (exists_hasWaringRankAtMost_of_isHomogeneous h₂)

/-- Over a field of characteristic zero, Waring rank is subadditive on finite sums of degree-`d`
homogeneous polynomials. -/
theorem waringRank_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → MvPolynomial σ K}
    (hf : ∀ i ∈ s, (f i).IsHomogeneous d) :
    waringRank d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, waringRank d (f i) :=
  waringRank_sum_le_of_exists s fun i hi ↦
    exists_hasWaringRankAtMost_of_isHomogeneous (hf i hi)

/-- Over a field of characteristic zero, scalar multiplication does not increase Waring rank on
degree-`d` homogeneous polynomials. -/
theorem waringRank_smul_le {d : ℕ} {F : MvPolynomial σ K} (a : K) (hF : F.IsHomogeneous d) :
    waringRank d (a • F) ≤ waringRank d F :=
  waringRank_smul_le_of_exists a (exists_hasWaringRankAtMost_of_isHomogeneous hF)

/-- Over a field of characteristic zero, renaming variables does not increase Waring rank on
degree-`d` homogeneous polynomials. -/
theorem waringRank_rename_le {τ : Type*} {d : ℕ} {F : MvPolynomial σ K} (e : σ → τ)
    (hF : F.IsHomogeneous d) : waringRank d (rename e F) ≤ waringRank d F :=
  waringRank_rename_le_of_exists e (exists_hasWaringRankAtMost_of_isHomogeneous hF)

/-- Over a field of characteristic zero, substituting homogeneous linear forms does not increase
Waring rank on degree-`d` homogeneous polynomials. -/
theorem waringRank_aeval_linear_le {τ : Type*} {d : ℕ} {F : MvPolynomial σ K}
    {g : σ → MvPolynomial τ K} (hg : ∀ j, (g j).IsHomogeneous 1) (hF : F.IsHomogeneous d) :
    waringRank d (aeval g F) ≤ waringRank d F :=
  waringRank_aeval_linear_le_of_exists hg (exists_hasWaringRankAtMost_of_isHomogeneous hF)

end Field

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `MvPolynomial (Fin 2) ℚ` -/

section Witnesses

/-- In `ℚ[X₀, X₁]`, the square `X₀ ^ 2` has degree-`2` Waring rank equal to `1`. -/
theorem waringRank_X_sq_eq_one :
    waringRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2) = 1 := by
  have hle : waringRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2) ≤ 1 :=
    waringRank_le_of_hasWaringRankAtMost
      (hasWaringRankAtMost_pow_of_isHomogeneous (isHomogeneous_X ℚ 0))
  have hne : waringRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2) ≠ 0 := by
    intro h0
    rw [waringRank_eq_zero_iff (isHomogeneous_X_pow (0 : Fin 2) 2)] at h0
    have hev := congrArg (eval (fun _ : Fin 2 ↦ (1 : ℚ))) h0
    simp at hev
  omega

/-- In `ℚ[X₀, X₁]`, the binary quadratic form `X₀ * X₁` does not have degree-`2`
Waring rank at most `1`. -/
theorem not_hasWaringRankAtMost_one_X_mul_X :
    ¬ HasWaringRankAtMost 2 1 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) := by
  rintro ⟨c, l, hl, hsum⟩
  have hlin : l 0 = (l 0).coeff (Finsupp.single 0 1) • X 0 +
      (l 0).coeff (Finsupp.single 1 1) • X 1 := by
    have hcomp := homogeneousComponent_one_eq_sum (l 0)
    rw [homogeneousComponent_eq_self (hl 0), Fin.sum_univ_two] at hcomp
    exact hcomp
  set a : ℚ := (l 0).coeff (Finsupp.single 0 1)
  set b : ℚ := (l 0).coeff (Finsupp.single 1 1)
  have heq : C (c 0) * (a • X (0 : Fin 2) + b • X 1) ^ 2 =
      (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 := by
    simpa [hlin] using hsum
  have h10 : c 0 * a ^ 2 = 0 := by
    have := congrArg (eval ![1, 0]) heq
    simpa [smul_eq_mul] using this
  have h01 : c 0 * b ^ 2 = 0 := by
    have := congrArg (eval ![0, 1]) heq
    simpa [smul_eq_mul] using this
  have h11 : c 0 * (a + b) ^ 2 = 1 := by
    have := congrArg (eval ![1, 1]) heq
    simpa [smul_eq_mul] using this
  rcases mul_eq_zero.mp h10 with hc | ha
  · rw [hc, zero_mul] at h11
    exact zero_ne_one h11
  · have ha0 : a = 0 := sq_eq_zero_iff.mp ha
    rcases mul_eq_zero.mp h01 with hc | hb
    · rw [hc, zero_mul] at h11
      exact zero_ne_one h11
    · have hb0 : b = 0 := sq_eq_zero_iff.mp hb
      rw [ha0, hb0] at h11
      simp at h11

/-- In `ℚ[X₀, X₁]`, the binary quadratic form `X₀ * X₁` has degree-`2` Waring rank
equal to `2`. -/
theorem waringRank_X_mul_X_eq_two :
    waringRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) = 2 := by
  have h2 : HasWaringRankAtMost 2 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) := by
    have hp : HasWaringRankAtMost 2 1
        (C (1 / 4 : ℚ) * ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) + X 1) ^ 2) :=
      hasWaringRankAtMost_one_of_isHomogeneous
        ((isHomogeneous_X ℚ 0).add (isHomogeneous_X ℚ 1)) _
    have hm : HasWaringRankAtMost 2 1
        (C (-1 / 4 : ℚ) * ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) - X 1) ^ 2) :=
      hasWaringRankAtMost_one_of_isHomogeneous
        ((isHomogeneous_X ℚ 0).sub (isHomogeneous_X ℚ 1)) _
    have hadd := hp.add hm
    have hid : C (1 / 4 : ℚ) * ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) + X 1) ^ 2 +
        C (-1 / 4 : ℚ) * ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) - X 1) ^ 2 =
        (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 := by
      have h4 : (C (4 : ℚ) : MvPolynomial (Fin 2) ℚ) * C (1 / 4 : ℚ) = 1 := by
        rw [← map_mul]
        norm_num
      have hm4 : (C (-1 / 4 : ℚ) : MvPolynomial (Fin 2) ℚ) = -C (1 / 4 : ℚ) := by
        rw [← map_neg]
        norm_num
      have hC4 : (C (4 : ℚ) : MvPolynomial (Fin 2) ℚ) = 4 := map_ofNat C 4
      rw [hm4]
      calc C (1 / 4 : ℚ) * ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) + X 1) ^ 2 +
              -C (1 / 4 : ℚ) * (X 0 - X 1) ^ 2
          = (C (4 : ℚ) * C (1 / 4 : ℚ)) * (X 0 * X 1) := by rw [hC4]; ring
        _ = X 0 * X 1 := by rw [h4, one_mul]
    rwa [hid] at hadd
  have hle : waringRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) ≤ 2 :=
    waringRank_le_of_hasWaringRankAtMost h2
  have hnot1 : ¬ waringRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) ≤ 1 := by
    rw [waringRank_le_iff_of_exists ⟨2, h2⟩]
    exact not_hasWaringRankAtMost_one_X_mul_X
  omega

end Witnesses

end PaperLib.MvPolynomial
