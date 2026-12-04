module

public import PaperLib.AlgebraicGeometry.Berkovich.Seminorm
public import PaperLib.AlgebraicGeometry.Berkovich.TateSlice.Slice
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Weierstrass Polynomials, Distinguished Series, and Contracting Tail-Shift Iteration

Over an ultrametric normed field `F`, this module develops the foundational objects and analytic
iteration underlying Weierstrass preparation in `MvPowerSeries.TateAlgebra (n + 1) F` under
standard Lean axioms:

1. **Gauss Berkovich seminorm, distinguished series, and Weierstrass polynomials**:
   `gaussBerkovichSeminorm`, `IsDistinguished`, `IsDistinguishedPos`, `IsWeierstrassPolynomial`,
   `IsStrictWeierstrassPolynomial`, order uniqueness `IsDistinguished.eq_of_isDistinguished`,
   tuple `BerkovichSeminorm.IsWeierstrassDistinguished` bridges, and `isWeierstrassPolynomial_tfae`.
2. **Tail-shift operator and contracting Weierstrass iteration**: `F`-linear `1`-Lipschitz
   `tailShift`, `weierstrassStep`, `weierstrassUnitSeries`, iterated contraction estimate
   `norm_tailShift_iterate_weierstrassStep_le`, iterate decay
   `tendsto_norm_iterate_weierstrassStep_one`, and Banach convergence and unit bounds.

## Main declarations

- `MvPowerSeries.TateAlgebra.gaussBerkovichSeminorm`: Gauss `BerkovichSeminorm` on
  `TateAlgebra n F`.
- `MvPowerSeries.TateAlgebra.IsDistinguished`, `MvPowerSeries.TateAlgebra.IsDistinguishedPos`,
  `MvPowerSeries.TateAlgebra.IsWeierstrassPolynomial`,
  `MvPowerSeries.TateAlgebra.IsStrictWeierstrassPolynomial`: distinguished and Weierstrass
  predicates in `X (Fin.last n)`.
- `MvPowerSeries.TateAlgebra.IsDistinguished.eq_of_isDistinguished`,
  `MvPowerSeries.TateAlgebra.isWeierstrassPolynomial_tfae`: order uniqueness and monic polynomial
  `List.TFAE` characterization via `polyToTate`.
- `MvPowerSeries.TateAlgebra.tailShift`, `MvPowerSeries.TateAlgebra.weierstrassStep`,
  `MvPowerSeries.TateAlgebra.weierstrassUnitSeries`: tail-shift, contracting step, and unit series.
- `MvPowerSeries.TateAlgebra.tailShift_mul_weierstrassUnitSeries`,
  `MvPowerSeries.TateAlgebra.norm_weierstrassUnitSeries_sub_one_le`,
  `MvPowerSeries.TateAlgebra.isUnit_weierstrassUnitSeries`,
  `MvPowerSeries.TateAlgebra.norm_weierstrassUnitSeries`: Banach convergence, tail-shift
  cancellation, quantitative distance bound, and unit-norm property for `weierstrassUnitSeries`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MvPowerSeries.TateAlgebra

/-! ### 1. Gauss Berkovich seminorm, distinguished series, and Weierstrass polynomials -/

section DefinitionsAndCharacterizations

variable {n : ℕ} {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- Canonical Gauss Berkovich multiplicative seminorm on `TateAlgebra n F` induced by `‖·‖`. -/
noncomputable def gaussBerkovichSeminorm : BerkovichSeminorm (TateAlgebra n F) :=
  BerkovichSeminorm.ofIsBerkovichSeminorm norm
    ⟨norm_zero, norm_one, norm_nonneg, norm_neg, norm_add_le_max, norm_mul⟩

/-- Explicit `BerkovichSeminorm.ofIsBerkovichSeminorm` formula for `gaussBerkovichSeminorm`. -/
theorem gaussBerkovichSeminorm_def :
    (gaussBerkovichSeminorm : BerkovichSeminorm (TateAlgebra n F)) =
      BerkovichSeminorm.ofIsBerkovichSeminorm norm
        ⟨norm_zero, norm_one, norm_nonneg, norm_neg, norm_add_le_max, norm_mul⟩ := rfl

/-- Evaluating `gaussBerkovichSeminorm` at `f` returns its Gauss norm `‖f‖`. -/
@[simp, grind =]
theorem gaussBerkovichSeminorm_apply (f : TateAlgebra n F) : gaussBerkovichSeminorm f = ‖f‖ := rfl

/-- A series `f ∈ TateAlgebra (n + 1) F` is distinguished in `X (Fin.last n)` of order `s₀` if
`sliceCoeff f s₀` is a unit, `‖sliceCoeff f s₀‖ = ‖f‖`, and `‖sliceCoeff f s‖ < ‖sliceCoeff f s₀‖`
for all `s > s₀`. -/
def IsDistinguished (s₀ : ℕ) (f : TateAlgebra (n + 1) F) : Prop :=
  IsUnit (sliceCoeff f s₀) ∧ ‖sliceCoeff f s₀‖ = ‖f‖ ∧
    ∀ s > s₀, ‖sliceCoeff f s‖ < ‖sliceCoeff f s₀‖

/-- Unfolding equivalence for `IsDistinguished`. -/
@[grind =]
theorem isDistinguished_iff {s₀ : ℕ} {f : TateAlgebra (n + 1) F} :
    IsDistinguished s₀ f ↔ IsUnit (sliceCoeff f s₀) ∧ ‖sliceCoeff f s₀‖ = ‖f‖ ∧
      ∀ s > s₀, ‖sliceCoeff f s‖ < ‖sliceCoeff f s₀‖ := Iff.rfl

/-- A series `f` is distinguished of positive order `s₀` if `1 ≤ s₀` and `IsDistinguished s₀ f`. -/
def IsDistinguishedPos (s₀ : ℕ) (f : TateAlgebra (n + 1) F) : Prop :=
  1 ≤ s₀ ∧ IsDistinguished s₀ f

/-- Unfolding equivalence for `IsDistinguishedPos`. -/
@[grind =]
theorem isDistinguishedPos_iff {s₀ : ℕ} {f : TateAlgebra (n + 1) F} :
    IsDistinguishedPos s₀ f ↔ 1 ≤ s₀ ∧ IsDistinguished s₀ f := Iff.rfl

/-- Extracting `1 ≤ s₀` from `IsDistinguishedPos s₀ f`. -/
theorem IsDistinguishedPos.one_le {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguishedPos s₀ f) : 1 ≤ s₀ := hf.1

/-- Every positive-order distinguished series is distinguished of the same order. -/
theorem IsDistinguishedPos.isDistinguished {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguishedPos s₀ f) : IsDistinguished s₀ f := hf.2

/-- An element `W ∈ TateAlgebra (n + 1) F` is a Weierstrass polynomial of degree `s₀` if
`sliceCoeff W s₀ = 1`, `‖sliceCoeff W i‖ ≤ 1` (`i < s₀`), and `sliceCoeff W s = 0` (`s > s₀`). -/
def IsWeierstrassPolynomial (s₀ : ℕ) (W : TateAlgebra (n + 1) F) : Prop :=
  sliceCoeff W s₀ = 1 ∧ (∀ i < s₀, ‖sliceCoeff W i‖ ≤ 1) ∧ ∀ s > s₀, sliceCoeff W s = 0

/-- Unfolding equivalence for `IsWeierstrassPolynomial`. -/
@[grind =]
theorem isWeierstrassPolynomial_iff {s₀ : ℕ} {W : TateAlgebra (n + 1) F} :
    IsWeierstrassPolynomial s₀ W ↔
      sliceCoeff W s₀ = 1 ∧ (∀ i < s₀, ‖sliceCoeff W i‖ ≤ 1) ∧ ∀ s > s₀, sliceCoeff W s = 0 :=
  Iff.rfl

/-- An element `W ∈ TateAlgebra (n + 1) F` is a strict Weierstrass polynomial of degree `s₀` if
`sliceCoeff W s₀ = 1`, `‖sliceCoeff W i‖ < 1` (`i < s₀`), and `sliceCoeff W s = 0` (`s > s₀`). -/
def IsStrictWeierstrassPolynomial (s₀ : ℕ) (W : TateAlgebra (n + 1) F) : Prop :=
  sliceCoeff W s₀ = 1 ∧ (∀ i < s₀, ‖sliceCoeff W i‖ < 1) ∧ ∀ s > s₀, sliceCoeff W s = 0

/-- Unfolding equivalence for `IsStrictWeierstrassPolynomial`. -/
@[grind =]
theorem isStrictWeierstrassPolynomial_iff {s₀ : ℕ} {W : TateAlgebra (n + 1) F} :
    IsStrictWeierstrassPolynomial s₀ W ↔
      sliceCoeff W s₀ = 1 ∧ (∀ i < s₀, ‖sliceCoeff W i‖ < 1) ∧ ∀ s > s₀, sliceCoeff W s = 0 :=
  Iff.rfl

/-- If `f` is distinguished of order `s₀`, its `s₀`-th slice series is nonzero. -/
theorem IsDistinguished.sliceCoeff_ne_zero {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) : sliceCoeff f s₀ ≠ 0 := hf.1.ne_zero

/-- Every series `f ∈ TateAlgebra (n + 1) F` distinguished of order `s₀` is nonzero. -/
theorem IsDistinguished.ne_zero {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) : f ≠ 0 := by
  rintro rfl; exact hf.sliceCoeff_ne_zero (sliceCoeff_zero s₀)

/-- Every series `f ∈ TateAlgebra (n + 1) F` distinguished of order `s₀` has positive Gauss norm. -/
theorem IsDistinguished.norm_pos {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) : 0 < ‖f‖ := norm_pos_iff.mpr hf.ne_zero

/-- If `f` is distinguished of order `s₀`, then `0 < ‖sliceCoeff f s₀‖`. -/
theorem IsDistinguished.norm_sliceCoeff_pos {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) : 0 < ‖sliceCoeff f s₀‖ := hf.2.1.symm ▸ hf.norm_pos

/-- Uniqueness of the distinguished order: if `f` is distinguished of order `s₀` and of order `s₁`,
then `s₀ = s₁`. -/
theorem IsDistinguished.eq_of_isDistinguished {s₀ s₁ : ℕ} {f : TateAlgebra (n + 1) F}
    (h₀ : IsDistinguished s₀ f) (h₁ : IsDistinguished s₁ f) : s₀ = s₁ := by
  rcases lt_trichotomy s₀ s₁ with hlt | heq | hgt
  · exact False.elim ((h₀.2.2 s₁ hlt).ne (h₁.2.1.trans h₀.2.1.symm))
  · exact heq
  · exact False.elim ((h₁.2.2 s₀ hgt).ne (h₀.2.1.trans h₁.2.1.symm))

/-- Every Weierstrass polynomial `W ∈ TateAlgebra (n + 1) F` of degree `s₀` has Gauss norm `1`. -/
theorem IsWeierstrassPolynomial.norm_eq_one {s₀ : ℕ} {W : TateAlgebra (n + 1) F}
    (hW : IsWeierstrassPolynomial s₀ W) : ‖W‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [norm_eq_iSup_sliceCoeff]
    refine Real.iSup_le (fun s ↦ ?_) zero_le_one
    rcases lt_trichotomy s s₀ with hlt | rfl | hgt
    · exact hW.2.1 s hlt
    · rw [hW.1, norm_one]
    · rw [hW.2.2 s hgt, norm_zero]; exact zero_le_one
  · calc (1 : ℝ) = ‖(1 : TateAlgebra n F)‖ := norm_one.symm
      _ = ‖sliceCoeff W s₀‖ := by rw [hW.1]
      _ ≤ ‖W‖ := norm_sliceCoeff_le W s₀

/-- Every Weierstrass polynomial `W ∈ TateAlgebra (n + 1) F` of degree `s₀` is nonzero. -/
theorem IsWeierstrassPolynomial.ne_zero {s₀ : ℕ} {W : TateAlgebra (n + 1) F}
    (hW : IsWeierstrassPolynomial s₀ W) : W ≠ 0 := by
  rintro rfl; exact one_ne_zero (hW.norm_eq_one.symm.trans norm_zero)

/-- Every Weierstrass polynomial `W` of degree `s₀` is distinguished of order `s₀`. -/
theorem IsWeierstrassPolynomial.isDistinguished {s₀ : ℕ} {W : TateAlgebra (n + 1) F}
    (hW : IsWeierstrassPolynomial s₀ W) : IsDistinguished s₀ W := by
  refine ⟨hW.1 ▸ isUnit_one, by rw [hW.1, norm_one, hW.norm_eq_one], fun s hs ↦ ?_⟩
  rw [hW.2.2 s hs, hW.1, norm_zero, norm_one]; exact zero_lt_one

/-- For any Weierstrass polynomial `W` of degree `s₀` and `N ≥ s₀`, the truncated slice tuple
`fun i : Fin (N + 1) ↦ sliceCoeff W i` is Weierstrass distinguished of degree `s₀`. -/
theorem IsWeierstrassPolynomial.isWeierstrassDistinguished {s₀ : ℕ} {W : TateAlgebra (n + 1) F}
    (hW : IsWeierstrassPolynomial s₀ W) {N : ℕ} (hs₀ : s₀ ≤ N) :
    gaussBerkovichSeminorm.IsWeierstrassDistinguished ⟨s₀, Nat.lt_succ_of_le hs₀⟩
      (fun i : Fin (N + 1) ↦ sliceCoeff W i) := by
  rw [BerkovichSeminorm.isWeierstrassDistinguished_iff]
  refine ⟨?_, fun i hi ↦ hW.2.1 i.1 (Fin.lt_def.mp hi), fun i hi ↦ ?_⟩
  · rw [gaussBerkovichSeminorm_apply, hW.1, norm_one]
  · rw [gaussBerkovichSeminorm_apply, hW.2.2 i.1 (Fin.lt_def.mp hi), norm_zero]; exact zero_lt_one

/-- Every strict Weierstrass polynomial of degree `s₀` is a Weierstrass polynomial. -/
theorem IsStrictWeierstrassPolynomial.isWeierstrassPolynomial {s₀ : ℕ} {W : TateAlgebra (n + 1) F}
    (hW : IsStrictWeierstrassPolynomial s₀ W) : IsWeierstrassPolynomial s₀ W :=
  ⟨hW.1, fun i hi ↦ (hW.2.1 i hi).le, hW.2.2⟩

/-- Strictness of a Weierstrass polynomial is equivalent to `‖sliceCoeff W i‖ < 1` for `i < s₀`. -/
theorem isStrictWeierstrassPolynomial_iff_isWeierstrassPolynomial_and {s₀ : ℕ}
    {W : TateAlgebra (n + 1) F} :
    IsStrictWeierstrassPolynomial s₀ W ↔
      IsWeierstrassPolynomial s₀ W ∧ ∀ i < s₀, ‖sliceCoeff W i‖ < 1 :=
  ⟨fun hW ↦ ⟨hW.isWeierstrassPolynomial, hW.2.1⟩, fun ⟨hW, hlt⟩ ↦ ⟨hW.1, hlt, hW.2.2⟩⟩

open Polynomial in
private lemma isMonicOfDegree_iff_coeff {R : Type*} [Semiring R] [Nontrivial R] {P : Polynomial R}
    {s₀ : ℕ} : P.IsMonicOfDegree s₀ ↔ P.coeff s₀ = 1 ∧ ∀ s > s₀, P.coeff s = 0 := by
  rw [isMonicOfDegree_iff, natDegree_le_iff_coeff_eq_zero, and_comm]

/-- `polyToTate P` is Weierstrass of degree `s₀` iff `P` is monic of degree `s₀` and
`‖P.coeff i‖ ≤ 1` for all `i < s₀`. -/
theorem isWeierstrassPolynomial_polyToTate_iff {s₀ : ℕ} {P : Polynomial (TateAlgebra n F)} :
    IsWeierstrassPolynomial s₀ (polyToTate P) ↔
      P.IsMonicOfDegree s₀ ∧ ∀ i < s₀, ‖P.coeff i‖ ≤ 1 := by
  rw [isWeierstrassPolynomial_iff, isMonicOfDegree_iff_coeff]
  simp only [sliceCoeff_polyToTate]; tauto

/-- Characterization `(a) ↔ (b)`: `W` is Weierstrass of degree `s₀` iff `W = polyToTate P` for a
monic polynomial `P` of degree `s₀` with `‖P.coeff i‖ ≤ 1` (`i < s₀`). -/
theorem isWeierstrassPolynomial_iff_exists_polyToTate {s₀ : ℕ} {W : TateAlgebra (n + 1) F} :
    IsWeierstrassPolynomial s₀ W ↔ ∃ P : Polynomial (TateAlgebra n F),
      P.IsMonicOfDegree s₀ ∧ (∀ i < s₀, ‖P.coeff i‖ ≤ 1) ∧ polyToTate P = W := by
  refine ⟨fun hW ↦ ?_, fun ⟨P, hmon, hle, hPT⟩ ↦
    hPT ▸ isWeierstrassPolynomial_polyToTate_iff.mpr ⟨hmon, hle⟩⟩
  let P := ∑ i ∈ Finset.range (s₀ + 1), Polynomial.monomial i (sliceCoeff W i)
  have hPT : polyToTate P = W := by
    rw [ext_sliceCoeff]; intro s; rw [sliceCoeff_polyToTate]
    have hc : P.coeff s = if s < s₀ + 1 then sliceCoeff W s else 0 := by
      simp [P, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [hc]; split_ifs with hs
    · rfl
    · exact (hW.2.2 s (by omega)).symm
  obtain ⟨hmon, hle⟩ := isWeierstrassPolynomial_polyToTate_iff.mp (hPT.symm ▸ hW)
  exact ⟨P, hmon, hle, hPT⟩

/-- Characterization `(a) ↔ (c)`: `W` is Weierstrass of degree `s₀` iff `W = polyToTate P` for a
monic polynomial `P` of degree `s₀` and `‖W‖ = 1`. -/
theorem isWeierstrassPolynomial_iff_exists_norm_eq_one_polyToTate {s₀ : ℕ}
    {W : TateAlgebra (n + 1) F} : IsWeierstrassPolynomial s₀ W ↔
      ∃ P : Polynomial (TateAlgebra n F), P.IsMonicOfDegree s₀ ∧ ‖W‖ = 1 ∧ polyToTate P = W := by
  refine ⟨fun hW ↦ ?_, fun ⟨P, hmon, hnorm, hPT⟩ ↦ ?_⟩
  · obtain ⟨P, hmon, _, hPT⟩ := isWeierstrassPolynomial_iff_exists_polyToTate.mp hW
    exact ⟨P, hmon, hW.norm_eq_one, hPT⟩
  · subst hPT
    refine isWeierstrassPolynomial_polyToTate_iff.mpr ⟨hmon, fun i _ ↦ ?_⟩
    calc ‖P.coeff i‖ = ‖sliceCoeff (polyToTate P) i‖ := by rw [sliceCoeff_polyToTate]
      _ ≤ ‖polyToTate P‖ := norm_sliceCoeff_le (polyToTate P) i
      _ = 1 := hnorm

/-- Equivalence `(b) ↔ (c)` between coefficient bounds and unit Gauss norm for `polyToTate P`. -/
theorem exists_norm_coeff_le_polyToTate_iff_exists_norm_eq_one {s₀ : ℕ}
    {W : TateAlgebra (n + 1) F} :
    (∃ P : Polynomial (TateAlgebra n F),
        P.IsMonicOfDegree s₀ ∧ (∀ i < s₀, ‖P.coeff i‖ ≤ 1) ∧ polyToTate P = W) ↔
      ∃ P : Polynomial (TateAlgebra n F), P.IsMonicOfDegree s₀ ∧ ‖W‖ = 1 ∧ polyToTate P = W :=
  isWeierstrassPolynomial_iff_exists_polyToTate.symm.trans
    isWeierstrassPolynomial_iff_exists_norm_eq_one_polyToTate

/-- Three-way `List.TFAE` characterizing Weierstrass polynomials of degree `s₀` via `polyToTate`. -/
theorem isWeierstrassPolynomial_tfae (s₀ : ℕ) (W : TateAlgebra (n + 1) F) : List.TFAE
      [IsWeierstrassPolynomial s₀ W,
        ∃ P : Polynomial (TateAlgebra n F),
          P.IsMonicOfDegree s₀ ∧ (∀ i < s₀, ‖P.coeff i‖ ≤ 1) ∧ polyToTate P = W,
        ∃ P : Polynomial (TateAlgebra n F),
          P.IsMonicOfDegree s₀ ∧ ‖W‖ = 1 ∧ polyToTate P = W] := by
  tfae_have 1 ↔ 2 := isWeierstrassPolynomial_iff_exists_polyToTate
  tfae_have 1 ↔ 3 := isWeierstrassPolynomial_iff_exists_norm_eq_one_polyToTate
  tfae_finish

end DefinitionsAndCharacterizations

/-! ### 2. Tail-shift operator and contracting Weierstrass iteration -/

section TailShiftAndContraction

variable {n : ℕ} {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- The `F`-linear tail-shift operator `τ_k : TateAlgebra (n + 1) F →ₗ[F] TateAlgebra (n + 1) F`
acting on multi-index coefficients by `coeff (J, s) (tailShift k f) = coeff (J, s + k) f`. -/
noncomputable def tailShift (k : ℕ) : TateAlgebra (n + 1) F →ₗ[F] TateAlgebra (n + 1) F where
  toFun f := ⟨fun I ↦ coeff (I + Finsupp.single (Fin.last n) k) f,
    (mem_unitSubring_iff _).mpr <| by
      change Tendsto (fun I ↦ ‖coeff (I + Finsupp.single (Fin.last n) k) f‖) cofinite (𝓝 0)
      exact (tendsto_norm_coeff_cofinite f).comp
        (add_left_injective (Finsupp.single (Fin.last n) k)).tendsto_cofinite⟩
  map_add' f g := Subtype.ext <| MvPowerSeries.ext fun I ↦ by
    rw [Subring.coe_add, map_add, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply,
      MvPowerSeries.coeff_apply]
    exact map_add (coeff (I + Finsupp.single (Fin.last n) k)) f g
  map_smul' c f := Subtype.ext <| MvPowerSeries.ext fun I ↦ by
    rw [RingHom.id_apply, TauCeti.MvPowerSeries.coe_smul_isRestrictedSubring,
      MvPowerSeries.coeff_smul, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
    exact map_smul (coeff (I + Finsupp.single (Fin.last n) k)) c f

/-- Coefficient extraction formula for `tailShift k f`. -/
@[simp, grind =]
theorem coeff_tailShift (k : ℕ) (f : TateAlgebra (n + 1) F) (I : Fin (n + 1) →₀ ℕ) :
    coeff I (tailShift k f) = coeff (I + Finsupp.single (Fin.last n) k) f := by
  rw [coeff_apply]; exact MvPowerSeries.coeff_apply _ I

/-- On split multi-indices `snocFinsupp J s`, `tailShift k` shifts the last exponent by `k`. -/
theorem coeff_tailShift_snocFinsupp (k : ℕ) (f : TateAlgebra (n + 1) F) (J : Fin n →₀ ℕ) (s : ℕ) :
    coeff (snocFinsupp J s) (tailShift k f) = coeff (snocFinsupp J (s + k)) f := by
  rw [coeff_tailShift, snocFinsupp_add_single_last]

/-- The `s`-th slice coefficient of `tailShift k f` equals `sliceCoeff f (s + k)`. -/
@[simp, grind =]
theorem sliceCoeff_tailShift (k : ℕ) (f : TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff (tailShift k f) s = sliceCoeff f (s + k) :=
  ext fun J ↦ by rw [coeff_sliceCoeff, coeff_tailShift_snocFinsupp, coeff_sliceCoeff]

/-- Unconditional slice series expansion of `tailShift k f` in powers of `X (Fin.last n)`. -/
theorem hasSum_tailShift (k : ℕ) (f : TateAlgebra (n + 1) F) :
    HasSum (fun s : ℕ ↦ castSuccAlgHom (sliceCoeff f (s + k)) * X (Fin.last n) ^ s)
      (tailShift k f) := by
  simpa only [sliceCoeff_tailShift] using hasSum_sliceCoeff (tailShift k f)

/-- Explicit `tsum` slice expansion formula for `TateAlgebra.tailShift`. -/
theorem tailShift_def (k : ℕ) (f : TateAlgebra (n + 1) F) :
    tailShift k f = ∑' s : ℕ, castSuccAlgHom (sliceCoeff f (s + k)) * X (Fin.last n) ^ s :=
  (hasSum_tailShift k f).tsum_eq.symm

/-- Shifting the tail by `0` leaves any series `f ∈ TateAlgebra (n + 1) F` unchanged. -/
@[simp, grind =]
theorem tailShift_zero (f : TateAlgebra (n + 1) F) : tailShift 0 f = f := by
  rw [ext_sliceCoeff]; intro s; rw [sliceCoeff_tailShift, Nat.add_zero]

/-- Composing `tailShift k₁` with `tailShift k₂` equals `tailShift (k₁ + k₂)`. -/
@[simp, grind =]
theorem tailShift_tailShift (k₁ k₂ : ℕ) (f : TateAlgebra (n + 1) F) :
    tailShift k₁ (tailShift k₂ f) = tailShift (k₁ + k₂) f := by
  rw [ext_sliceCoeff]; intro s
  rw [sliceCoeff_tailShift, sliceCoeff_tailShift, sliceCoeff_tailShift, Nat.add_assoc]

/-- For every `k ≥ 1`, `tailShift k 1 = 0`. -/
theorem tailShift_one_of_pos {k : ℕ} (hk : 1 ≤ k) :
    tailShift k (1 : TateAlgebra (n + 1) F) = 0 := by
  rw [ext_sliceCoeff]; intro s; simp [Nat.ne_of_gt hk]

/-- The tail-shift operator `tailShift k` is norm-nonincreasing (`‖tailShift k f‖ ≤ ‖f‖`). -/
theorem norm_tailShift_le (k : ℕ) (f : TateAlgebra (n + 1) F) : ‖tailShift k f‖ ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg f)).mpr fun I ↦ by rw [coeff_tailShift]; exact norm_coeff_le_norm f _

/-- The tail-shift operator `tailShift k` is `1`-Lipschitz and hence continuous. -/
@[continuity, fun_prop]
theorem continuous_tailShift (k : ℕ) :
    Continuous (tailShift k : TateAlgebra (n + 1) F →ₗ[F] TateAlgebra (n + 1) F) :=
  AddMonoidHomClass.continuous_of_bound (tailShift k) 1 fun f ↦ by simpa using norm_tailShift_le k f

/-- `‖tailShift k f‖ ≤ C` holds iff `0 ≤ C` and `‖sliceCoeff f s‖ ≤ C` for every `s ≥ k`. -/
theorem norm_tailShift_le_iff (k : ℕ) (f : TateAlgebra (n + 1) F) (C : ℝ) :
    ‖tailShift k f‖ ≤ C ↔ 0 ≤ C ∧ ∀ s ≥ k, ‖sliceCoeff f s‖ ≤ C := by
  refine ⟨fun h ↦ ⟨(norm_nonneg _).trans h, fun s hs ↦ ?_⟩, fun ⟨hC, hs⟩ ↦ ?_⟩
  · rw [← Nat.sub_add_cancel hs, ← sliceCoeff_tailShift]
    exact (norm_sliceCoeff_le (tailShift k f) (s - k)).trans h
  · rw [norm_eq_iSup_sliceCoeff]; refine Real.iSup_le (fun s ↦ ?_) hC
    rw [sliceCoeff_tailShift]; exact hs (s + k) (Nat.le_add_left k s)

/-- For every `f` and `ε > 0`, there exists `K : ℕ` with `‖tailShift k f‖ ≤ ε` for all `k ≥ K`. -/
theorem exists_norm_tailShift_le (f : TateAlgebra (n + 1) F) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ‖tailShift k f‖ ≤ ε := by
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (tendsto_norm_sliceCoeff_atTop f)) ε hε
  refine ⟨K, fun k hk ↦ (norm_tailShift_le_iff k f ε).mpr ⟨hε.le, fun s hs ↦ ?_⟩⟩
  have hKs := hK s (hk.trans hs)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hKs; exact hKs.le

/-- `tailShift s₀ f = 1` iff `sliceCoeff f s₀ = 1` and `sliceCoeff f s = 0` for all `s > s₀`. -/
theorem tailShift_eq_one_iff (s₀ : ℕ) (f : TateAlgebra (n + 1) F) :
    tailShift s₀ f = 1 ↔ sliceCoeff f s₀ = 1 ∧ ∀ s > s₀, sliceCoeff f s = 0 := by
  rw [ext_sliceCoeff]
  refine ⟨fun h ↦ ⟨by simpa using h 0, fun s hs ↦ ?_⟩, fun ⟨h₀, hgt⟩ m ↦ ?_⟩
  · have hm := h (s - s₀); have hne : s - s₀ ≠ 0 := by omega
    simpa [Nat.sub_add_cancel hs.le, hne] using hm
  · rw [sliceCoeff_tailShift, sliceCoeff_one]; split_ifs with hm
    · subst hm; simpa using h₀
    · exact hgt (m + s₀) (by omega)

/-- The `F`-linear Weierstrass iteration step `R_{s₀, f₁}(g) = g - tailShift s₀ (f₁ * g)`. -/
noncomputable def weierstrassStep (s₀ : ℕ) (f₁ : TateAlgebra (n + 1) F) :
    TateAlgebra (n + 1) F →ₗ[F] TateAlgebra (n + 1) F where
  toFun g := g - tailShift s₀ (f₁ * g)
  map_add' g₁ g₂ := by rw [mul_add, map_add, sub_add_sub_comm]
  map_smul' c g := by rw [mul_smul_comm, map_smul, smul_sub, RingHom.id_apply]

/-- Explicit function formula for `TateAlgebra.weierstrassStep`. -/
theorem weierstrassStep_def (s₀ : ℕ) (f₁ : TateAlgebra (n + 1) F) :
    ⇑(weierstrassStep s₀ f₁) = fun g ↦ g - tailShift s₀ (f₁ * g) := rfl

/-- Applying `weierstrassStep s₀ f₁` evaluates `g - tailShift s₀ (f₁ * g)`. -/
@[simp, grind =]
theorem weierstrassStep_apply (s₀ : ℕ) (f₁ g : TateAlgebra (n + 1) F) :
    weierstrassStep s₀ f₁ g = g - tailShift s₀ (f₁ * g) := rfl

/-- The normalized Weierstrass unit series `∑' m : ℕ, (weierstrassStep s₀ f₁)^[m] 1`. -/
noncomputable def weierstrassUnitSeries (s₀ : ℕ) (f₁ : TateAlgebra (n + 1) F) :
    TateAlgebra (n + 1) F := ∑' m : ℕ, (weierstrassStep s₀ f₁)^[m] 1

/-- Explicit `tsum` formula for `TateAlgebra.weierstrassUnitSeries`. -/
theorem weierstrassUnitSeries_def (s₀ : ℕ) (f₁ : TateAlgebra (n + 1) F) :
    weierstrassUnitSeries s₀ f₁ = ∑' m : ℕ, (weierstrassStep s₀ f₁)^[m] 1 := rfl

/-- Algebraic splitting `tailShift s₀ (f₁ * g) + weierstrassStep s₀ f₁ g = g`. -/
theorem tailShift_add_weierstrassStep (s₀ : ℕ) (f₁ g : TateAlgebra (n + 1) F) :
    tailShift s₀ (f₁ * g) + weierstrassStep s₀ f₁ g = g := add_sub_cancel _ _

/-- Whenever `‖f₁‖ ≤ 1`, `weierstrassStep s₀ f₁` is norm-nonincreasing (`‖R(g)‖ ≤ ‖g‖`). -/
theorem norm_weierstrassStep_le {s₀ : ℕ} {f₁ : TateAlgebra (n + 1) F} (hf₁ : ‖f₁‖ ≤ 1)
    (g : TateAlgebra (n + 1) F) : ‖weierstrassStep s₀ f₁ g‖ ≤ ‖g‖ := by
  rw [weierstrassStep_apply]
  refine (norm_sub_le_max g _).trans (max_le le_rfl ?_)
  calc ‖tailShift s₀ (f₁ * g)‖ ≤ ‖f₁ * g‖ := norm_tailShift_le s₀ (f₁ * g)
    _ = ‖f₁‖ * ‖g‖ := norm_mul f₁ g
    _ ≤ ‖g‖ := by simpa using mul_le_mul_of_nonneg_right hf₁ (norm_nonneg g)

private theorem norm_iterate_weierstrassStep_le {s₀ : ℕ} {f₁ : TateAlgebra (n + 1) F}
    (hf₁ : ‖f₁‖ ≤ 1) (k : ℕ) (g : TateAlgebra (n + 1) F) :
    ‖(weierstrassStep s₀ f₁)^[k] g‖ ≤ ‖g‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (norm_weierstrassStep_le hf₁ _).trans ih

/-- One-step tail-shift contraction estimate under `sliceCoeff f₁ s₀ = 1`, `‖f₁‖ ≤ 1`, and
`‖sliceCoeff f₁ s‖ ≤ c` for `s > s₀`. -/
theorem norm_tailShift_weierstrassStep_le {s₀ : ℕ} {f₁ : TateAlgebra (n + 1) F}
    (hs₀ : sliceCoeff f₁ s₀ = 1) (hf₁ : ‖f₁‖ ≤ 1) {c : ℝ}
    (hc : ∀ s > s₀, ‖sliceCoeff f₁ s‖ ≤ c) (g : TateAlgebra (n + 1) F) (m : ℕ) :
    ‖tailShift m (weierstrassStep s₀ f₁ g)‖ ≤ max ‖tailShift (m + 1) g‖ (c * ‖g‖) := by
  let M : ℝ := max ‖tailShift (m + 1) g‖ (c * ‖g‖)
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  refine (norm_tailShift_le_iff m (weierstrassStep s₀ f₁ g) M).mpr ⟨hM, fun r hr ↦ ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + m := ⟨r - m, (Nat.sub_add_cancel hr).symm⟩
  have hmem : s₀ ∈ Finset.range (s + m + s₀ + 1) := Finset.mem_range.mpr (by omega)
  rw [weierstrassStep_apply, sliceCoeff_sub, sliceCoeff_tailShift, sliceCoeff_mul,
    ← Finset.add_sum_erase _ _ hmem, hs₀, Nat.add_sub_cancel, one_mul, sub_add_cancel_left,
    norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun i hi ↦ ?_
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with hlt | hgt
  · have hgj : ‖sliceCoeff g (s + m + s₀ - i)‖ ≤ ‖tailShift (m + 1) g‖ :=
      ((norm_tailShift_le_iff (m + 1) g ‖tailShift (m + 1) g‖).mp le_rfl).2 _ (by omega)
    rw [norm_mul]
    exact (mul_le_mul ((norm_sliceCoeff_le f₁ i).trans hf₁) hgj (norm_nonneg _) zero_le_one).trans
      (by simp [M])
  · have hc₀ : 0 ≤ c := (norm_nonneg _).trans (hc i hgt)
    rw [norm_mul]
    exact (mul_le_mul (hc i hgt) (norm_sliceCoeff_le g _) (norm_nonneg _) hc₀).trans
      (le_max_right _ _)

/-- Iterated tail-shift contraction bound: `‖tailShift m ((weierstrassStep s₀ f₁)^[k] g)‖ ≤
max ‖tailShift (m + k) g‖ (c * ‖g‖)`. -/
theorem norm_tailShift_iterate_weierstrassStep_le {s₀ : ℕ} {f₁ : TateAlgebra (n + 1) F}
    (hs₀ : sliceCoeff f₁ s₀ = 1) (hf₁ : ‖f₁‖ ≤ 1) {c : ℝ}
    (hc : ∀ s > s₀, ‖sliceCoeff f₁ s‖ ≤ c) (g : TateAlgebra (n + 1) F) (k m : ℕ) :
    ‖tailShift m ((weierstrassStep s₀ f₁)^[k] g)‖ ≤ max ‖tailShift (m + k) g‖ (c * ‖g‖) := by
  have hc₀ : 0 ≤ c := (norm_nonneg _).trans (hc (s₀ + 1) (Nat.lt_succ_self s₀))
  induction k generalizing g m with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (weierstrassStep s₀ f₁ g) m).trans (max_le ?_ ?_)
    · rw [← Nat.add_assoc]; exact norm_tailShift_weierstrassStep_le hs₀ hf₁ hc g (m + k)
    · exact (mul_le_mul_of_nonneg_left (norm_weierstrassStep_le hf₁ g) hc₀).trans (le_max_right _ _)

/-- Under `sliceCoeff f₁ s₀ = 1`, `‖f₁‖ ≤ 1`, `c < 1`, and `‖sliceCoeff f₁ s‖ ≤ c` for `s > s₀`,
the iterate norms `‖(weierstrassStep s₀ f₁)^[k] 1‖` converge to `0` as `k → ∞`. -/
theorem tendsto_norm_iterate_weierstrassStep_one {s₀ : ℕ} {f₁ : TateAlgebra (n + 1) F}
    (hs₀ : sliceCoeff f₁ s₀ = 1) (hf₁ : ‖f₁‖ ≤ 1) {c : ℝ} (hc₁ : c < 1)
    (hc : ∀ s > s₀, ‖sliceCoeff f₁ s‖ ≤ c) :
    Tendsto (fun k : ℕ ↦ ‖(weierstrassStep s₀ f₁)^[k] 1‖) atTop (𝓝 0) := by
  let δ : ℝ := max c (1 / 2)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_right c (1 / 2))
  have hδ_lt : δ < 1 := max_lt hc₁ (by norm_num)
  have hδ_slice (s : ℕ) (hs : s > s₀) : ‖sliceCoeff f₁ s‖ ≤ δ :=
    (hc s hs).trans (le_max_left c (1 / 2))
  have hstep (q : TateAlgebra (n + 1) F) :
      ∃ r : ℕ, ‖(weierstrassStep s₀ f₁)^[r] q‖ ≤ δ * ‖q‖ := by
    rcases eq_or_ne q 0 with rfl | hq
    · exact ⟨0, by simp⟩
    · obtain ⟨r, hr⟩ := exists_norm_tailShift_le q (mul_pos hδ_pos (norm_pos_iff.mpr hq))
      have h0 := norm_tailShift_iterate_weierstrassStep_le hs₀ hf₁ hδ_slice q r 0
      rw [tailShift_zero, Nat.zero_add] at h0
      exact ⟨r, h0.trans (max_le (hr r le_rfl) le_rfl)⟩
  have hpow (j : ℕ) : ∃ K : ℕ, ‖(weierstrassStep s₀ f₁)^[K] 1‖ ≤ δ ^ j := by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨K, hK⟩ := ih; obtain ⟨r, hr⟩ := hstep ((weierstrassStep s₀ f₁)^[K] 1)
      refine ⟨r + K, ?_⟩; rw [Function.iterate_add_apply, pow_succ']
      exact hr.trans (mul_le_mul_of_nonneg_left hK hδ_pos.le)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hδ_pos.le hδ_lt)) ε hε
  obtain ⟨K, hK⟩ := hpow J
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hJJ := hJ J le_rfl
  rw [Real.dist_0_eq_abs, abs_of_nonneg (pow_nonneg hδ_pos.le J)] at hJJ
  have hmon : ‖(weierstrassStep s₀ f₁)^[k] 1‖ ≤ ‖(weierstrassStep s₀ f₁)^[K] 1‖ := by
    rw [(Nat.sub_add_cancel hk).symm, Function.iterate_add_apply]
    exact norm_iterate_weierstrassStep_le hf₁ (k - K) _
  exact (hmon.trans hK).trans_lt hJJ

/-- Over complete `F`, under the contraction hypotheses, `fun k ↦ (weierstrassStep s₀ f₁)^[k] 1` is
summable in `TateAlgebra (n + 1) F`. -/
theorem summable_iterate_weierstrassStep_one [CompleteSpace F] {s₀ : ℕ}
    {f₁ : TateAlgebra (n + 1) F} (hs₀ : sliceCoeff f₁ s₀ = 1) (hf₁ : ‖f₁‖ ≤ 1) {c : ℝ}
    (hc₁ : c < 1) (hc : ∀ s > s₀, ‖sliceCoeff f₁ s‖ ≤ c) :
    Summable (fun k : ℕ ↦ (weierstrassStep s₀ f₁)^[k] 1) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_norm_iterate_weierstrassStep_one hs₀ hf₁ hc₁ hc

/-- Over complete `F`, the iterate series sums unconditionally to `weierstrassUnitSeries s₀ f₁`. -/
theorem hasSum_weierstrassUnitSeries [CompleteSpace F] {s₀ : ℕ} {f₁ : TateAlgebra (n + 1) F}
    (hs₀ : sliceCoeff f₁ s₀ = 1) (hf₁ : ‖f₁‖ ≤ 1) {c : ℝ} (hc₁ : c < 1)
    (hc : ∀ s > s₀, ‖sliceCoeff f₁ s‖ ≤ c) :
    HasSum (fun k : ℕ ↦ (weierstrassStep s₀ f₁)^[k] 1) (weierstrassUnitSeries s₀ f₁) :=
  (summable_iterate_weierstrassStep_one hs₀ hf₁ hc₁ hc).hasSum

/-- Over complete `F`, `tailShift s₀ (f₁ * weierstrassUnitSeries s₀ f₁) = 1`. -/
theorem tailShift_mul_weierstrassUnitSeries [CompleteSpace F] {s₀ : ℕ}
    {f₁ : TateAlgebra (n + 1) F} (hs₀ : sliceCoeff f₁ s₀ = 1) (hf₁ : ‖f₁‖ ≤ 1) {c : ℝ}
    (hc₁ : c < 1) (hc : ∀ s > s₀, ‖sliceCoeff f₁ s‖ ≤ c) :
    tailShift s₀ (f₁ * weierstrassUnitSeries s₀ f₁) = 1 := by
  let u : ℕ → TateAlgebra (n + 1) F := fun k ↦ (weierstrassStep s₀ f₁)^[k] 1
  let L : TateAlgebra (n + 1) F →+ TateAlgebra (n + 1) F :=
    (tailShift s₀).toAddMonoidHom.comp (AddMonoidHom.mulLeft f₁)
  have hL : Continuous L := (continuous_tailShift s₀).comp (continuous_const_mul f₁)
  have htend₁ := ((hasSum_weierstrassUnitSeries hs₀ hf₁ hc₁ hc).map L hL).tendsto_sum_nat
  have htele : (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (⇑L ∘ fun k : ℕ ↦ (weierstrassStep s₀ f₁)^[k] 1) k) = fun N : ℕ ↦ 1 - u N := by
    funext N
    have hterm (k : ℕ) : (⇑L ∘ fun m : ℕ ↦ (weierstrassStep s₀ f₁)^[m] 1) k = u k - u (k + 1) := by
      dsimp only [Function.comp_apply, u, L]; rw [Function.iterate_succ_apply']
      change tailShift s₀ (f₁ * (weierstrassStep s₀ f₁)^[k] 1) =
        (weierstrassStep s₀ f₁)^[k] 1 - weierstrassStep s₀ f₁ ((weierstrassStep s₀ f₁)^[k] 1)
      rw [weierstrassStep_apply, sub_sub_cancel]
    simp_rw [hterm]; exact Finset.sum_range_sub' u N
  rw [htele] at htend₁
  have hu0 : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_iterate_weierstrassStep_one hs₀ hf₁ hc₁ hc)
  have htend₂ : Tendsto (fun N : ℕ ↦ (1 : TateAlgebra (n + 1) F) - u N) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : TateAlgebra (n + 1) F))).sub hu0
  exact tendsto_nhds_unique htend₁ htend₂

/-- Quantitative distance bound `‖weierstrassUnitSeries s₀ f₁ - 1‖ ≤ c`. -/
theorem norm_weierstrassUnitSeries_sub_one_le [CompleteSpace F] {s₀ : ℕ}
    {f₁ : TateAlgebra (n + 1) F} (hs₀ : sliceCoeff f₁ s₀ = 1) (hf₁ : ‖f₁‖ ≤ 1) {c : ℝ}
    (hc₁ : c < 1) (hc : ∀ s > s₀, ‖sliceCoeff f₁ s‖ ≤ c) :
    ‖weierstrassUnitSeries s₀ f₁ - 1‖ ≤ c := by
  have hc₀ : 0 ≤ c := (norm_nonneg _).trans (hc (s₀ + 1) (Nat.lt_succ_self s₀))
  have hsum := hasSum_ite_sub_hasSum (hasSum_weierstrassUnitSeries hs₀ hf₁ hc₁ hc) 0
  rw [Function.iterate_zero_apply] at hsum
  refine le_of_tendsto' hsum.norm fun S ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc₀ fun k _ ↦ ?_
  split_ifs with hk0
  · rw [norm_zero]; exact hc₀
  · have h0 := norm_tailShift_iterate_weierstrassStep_le hs₀ hf₁ hc 1 k 0
    rw [tailShift_zero, Nat.zero_add, tailShift_one_of_pos (Nat.pos_of_ne_zero hk0), norm_zero,
      norm_one, mul_one] at h0
    exact h0.trans (max_le hc₀ le_rfl)

/-- Over complete `F`, `weierstrassUnitSeries s₀ f₁` is a unit in `TateAlgebra (n + 1) F`. -/
theorem isUnit_weierstrassUnitSeries [CompleteSpace F] {s₀ : ℕ} {f₁ : TateAlgebra (n + 1) F}
    (hs₀ : sliceCoeff f₁ s₀ = 1) (hf₁ : ‖f₁‖ ≤ 1) {c : ℝ} (hc₁ : c < 1)
    (hc : ∀ s > s₀, ‖sliceCoeff f₁ s‖ ≤ c) : IsUnit (weierstrassUnitSeries s₀ f₁) := by
  rw [(add_sub_cancel 1 (weierstrassUnitSeries s₀ f₁)).symm]
  exact isUnit_one_add_of_norm_lt_one
    ((norm_weierstrassUnitSeries_sub_one_le hs₀ hf₁ hc₁ hc).trans_lt hc₁)

/-- Over complete `F`, `‖weierstrassUnitSeries s₀ f₁‖ = 1`. -/
theorem norm_weierstrassUnitSeries [CompleteSpace F] {s₀ : ℕ} {f₁ : TateAlgebra (n + 1) F}
    (hs₀ : sliceCoeff f₁ s₀ = 1) (hf₁ : ‖f₁‖ ≤ 1) {c : ℝ} (hc₁ : c < 1)
    (hc : ∀ s > s₀, ‖sliceCoeff f₁ s‖ ≤ c) : ‖weierstrassUnitSeries s₀ f₁‖ = 1 := by
  have hlt : ‖weierstrassUnitSeries s₀ f₁ - C (1 : F)‖ < ‖(1 : F)‖ := by
    rw [map_one, norm_one]
    exact (norm_weierstrassUnitSeries_sub_one_le hs₀ hf₁ hc₁ hc).trans_lt hc₁
  exact (norm_eq_of_norm_sub_C_lt hlt).trans norm_one

end TailShiftAndContraction

end MvPowerSeries.TateAlgebra
