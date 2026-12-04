module

public import PaperLib.Algebra.Band.Defs
public import PaperLib.Algebra.Band.Examples
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Matroids over Bands, Realizability, Duality, and Orthogonality

This module develops Baker–Lorscheid matroids over bands (`PaperLib.BandMatroid.BMatroid`) via
Grassmann–Plücker functions (`PaperLib.BandMatroid.IsGrassmannPlucker`), realizability over
commutative rings, duality, and circuit–cocircuit orthogonality:

1. **Grassmann–Plücker functions and `B`-matroids**: `IsGrassmannPlucker` encodes support on
   `r`-element subsets together with the Plücker relations over `Band.IsNullFamily`. `BMatroid`
   bundles a Grassmann–Plücker function admitting at least one unit basis, with scalar action
   by `Bˣ` and projective equivalence `BMatroid.ProjEquiv`.
2. **Realizability and non-Plücker witness**: `matrixMinorFun` assigns ordered `r × r` minor
   determinants of a matrix over a commutative ring `R`, satisfies `IsGrassmannPlucker`, and
   yields `ofMatrix` whenever a unit `r × r` minor exists. Concrete witnesses
   `nonPluckerWitness` (over `SignType`) and `nonPluckerWitnessRat` (over `ℚ`) demonstrate that
   unit-valuedness on all `2`-subsets does not imply the Grassmann–Plücker relations.
3. **Duality**: `dualFun` complements subsets inside `Finset.univ`, preserves
   `IsGrassmannPlucker`, and defines `BMatroid.dual` of rank `Fintype.card E - r`, descending to
   an involution on projective equivalence classes.
4. **Cocircuits, circuits, and covectors**: `cocircuitVec`, `cocircuits`, `circuitVec`,
   `circuits`, and `covectors`, together with duality relating `circuitVec` and
   `cocircuitVec μ.dual`, projective invariance (`cocircuits_smul`, `covectors_smul`), and
   circuit–cocircuit orthogonality (`cocircuitVec_mem_covectors`, `cocircuits_subset_covectors`,
   `orthogonality_cocircuit_circuit`).

## Main declarations

- `PaperLib.BandMatroid.IsGrassmannPlucker`, `PaperLib.BandMatroid.isGrassmannPlucker_def`,
  `PaperLib.BandMatroid.IsGrassmannPlucker.support`,
  `PaperLib.BandMatroid.IsGrassmannPlucker.plucker`,
  `PaperLib.BandMatroid.IsGrassmannPlucker.zero`, `PaperLib.BandMatroid.IsGrassmannPlucker.smul`:
  Grassmann–Plücker functions over a band.
- `PaperLib.BandMatroid.BMatroid`, `PaperLib.BandMatroid.BMatroid.coe_mk`,
  `PaperLib.BandMatroid.BMatroid.isGrassmannPlucker`, `PaperLib.BandMatroid.BMatroid.support`,
  `PaperLib.BandMatroid.BMatroid.card_le`, `PaperLib.BandMatroid.BMatroid.smul_apply`,
  `PaperLib.BandMatroid.BMatroid.mul_smul`, `PaperLib.BandMatroid.BMatroid.one_smul`,
  `PaperLib.BandMatroid.BMatroid.ProjEquiv`, `PaperLib.BandMatroid.BMatroid.projEquiv_def`,
  `PaperLib.BandMatroid.BMatroid.projEquiv_refl`, `PaperLib.BandMatroid.BMatroid.projEquiv_symm`,
  `PaperLib.BandMatroid.BMatroid.projEquiv_trans`,
  `PaperLib.BandMatroid.BMatroid.projEquiv_equivalence`,
  `PaperLib.BandMatroid.IsGrassmannPlucker.toBMatroid`: `B`-matroids and projective equivalence.
- `PaperLib.BandMatroid.matrixMinorFun`, `PaperLib.BandMatroid.matrixMinorFun_apply_of_card`,
  `PaperLib.BandMatroid.matrixMinorFun_apply_of_ne`,
  `PaperLib.BandMatroid.isGrassmannPlucker_matrixMinorFun`,
  `PaperLib.BandMatroid.ofMatrix`, `PaperLib.BandMatroid.nonPluckerWitness`,
  `PaperLib.BandMatroid.nonPluckerWitness_isUnit`,
  `PaperLib.BandMatroid.not_isGrassmannPlucker_nonPluckerWitness`,
  `PaperLib.BandMatroid.nonPluckerWitnessRat`, `PaperLib.BandMatroid.nonPluckerWitnessRat_isUnit`,
  `PaperLib.BandMatroid.not_isGrassmannPlucker_nonPluckerWitnessRat`,
  `PaperLib.BandMatroid.exists_not_isGrassmannPlucker`: ring realizability and non-Plücker
  witnesses.
- `PaperLib.BandMatroid.dualFun`, `PaperLib.BandMatroid.dualFun_apply`,
  `PaperLib.BandMatroid.dualFun_dualFun`, `PaperLib.BandMatroid.IsGrassmannPlucker.dualFun`,
  `PaperLib.BandMatroid.BMatroid.dual`, `PaperLib.BandMatroid.BMatroid.dual_apply`,
  `PaperLib.BandMatroid.BMatroid.dual_smul`, `PaperLib.BandMatroid.BMatroid.projEquiv_dual_iff`,
  `PaperLib.BandMatroid.BMatroid.dual_dual_apply`: duality.
- `PaperLib.BandMatroid.cocircuitVec`, `PaperLib.BandMatroid.cocircuits`,
  `PaperLib.BandMatroid.circuitVec`, `PaperLib.BandMatroid.circuits`,
  `PaperLib.BandMatroid.covectors`, `PaperLib.BandMatroid.circuitVec_eq_eps_cocircuitVec_dual`,
  `PaperLib.BandMatroid.cocircuits_smul`, `PaperLib.BandMatroid.covectors_smul`,
  `PaperLib.BandMatroid.cocircuitVec_mem_covectors`,
  `PaperLib.BandMatroid.cocircuits_subset_covectors`,
  `PaperLib.BandMatroid.orthogonality_cocircuit_circuit`:
  cocircuits, circuits, covectors, and orthogonality.
-/

public section

namespace PaperLib.BandMatroid

section Helpers

private theorem eps_pow_eq_of_add_eq_two_mul {B : Type*} [Band B] {a b c : ℕ}
    (h : a + b = 2 * c) : Band.eps B ^ a = Band.eps B ^ b := by
  rw [Band.eps_pow_mod_two a, Band.eps_pow_mod_two b]
  have hmod : a % 2 = b % 2 := by omega
  rw [hmod]

private theorem isNullFamily_unit_mul_iff {B : Type*} [Band B] {ι : Type*} (s : Finset ι)
    (a : Bˣ) (f : ι → B) :
    Band.IsNullFamily s (fun i ↦ (a : B) * f i) ↔ Band.IsNullFamily s f := by
  refine ⟨fun h ↦ ?_, Band.isNullFamily_mul_left s (a : B)⟩
  have h' := Band.isNullFamily_mul_left s ((a⁻¹ : Bˣ) : B) h
  refine (Band.isNullFamily_congr rfl fun i _ ↦ ?_).mp h'
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

end Helpers

/-! ### 1. Grassmann–Plücker Functions and `B`-Matroids -/

section GrassmannPlucker

/-- A function `μ : Finset E → B` satisfies the rank-`r` Grassmann–Plücker relations over a band
`B` if it vanishes off `r`-element subsets and satisfies the Plücker null-family condition for
every `(r + 1)`-subset `I` and `(r - 1)`-subset `J` when `0 < r`. -/
def IsGrassmannPlucker {E B : Type*} [LinearOrder E] [Band B] (r : ℕ)
    (μ : Finset E → B) : Prop :=
  (∀ X : Finset E, X.card ≠ r → μ X = 0) ∧
    (0 < r → ∀ I J : Finset E, I.card = r + 1 → J.card + 1 = r →
      Band.IsNullFamily (I \ J) fun i ↦
        Band.eps B ^ ((I.filter (· < i)).card + (J.filter (· < i)).card) *
          μ (I.erase i) * μ (insert i J))

/-- Definitional characterization of `IsGrassmannPlucker`. -/
theorem isGrassmannPlucker_def {E B : Type*} [LinearOrder E] [Band B] (r : ℕ)
    (μ : Finset E → B) :
    IsGrassmannPlucker r μ ↔
      (∀ X : Finset E, X.card ≠ r → μ X = 0) ∧
        (0 < r → ∀ I J : Finset E, I.card = r + 1 → J.card + 1 = r →
          Band.IsNullFamily (I \ J) fun i ↦
            Band.eps B ^ ((I.filter (· < i)).card + (J.filter (· < i)).card) *
              μ (I.erase i) * μ (insert i J)) :=
  Iff.rfl

/-- A Grassmann–Plücker function of rank `r` vanishes on subsets of cardinality `≠ r`. -/
theorem IsGrassmannPlucker.support {E B : Type*} [LinearOrder E] [Band B] {r : ℕ}
    {μ : Finset E → B} (h : IsGrassmannPlucker r μ) {X : Finset E} (hX : X.card ≠ r) :
    μ X = 0 :=
  h.1 X hX

/-- The Grassmann–Plücker null-family relation for `I` of cardinality `r + 1` and `J` of
cardinality `r - 1` (`0 < r`). -/
theorem IsGrassmannPlucker.plucker {E B : Type*} [LinearOrder E] [Band B] {r : ℕ}
    {μ : Finset E → B} (h : IsGrassmannPlucker r μ) (hr : 0 < r) {I J : Finset E}
    (hI : I.card = r + 1) (hJ : J.card + 1 = r) :
    Band.IsNullFamily (I \ J) fun i ↦
      Band.eps B ^ ((I.filter (· < i)).card + (J.filter (· < i)).card) *
        μ (I.erase i) * μ (insert i J) :=
  h.2 hr I J hI hJ

/-- The identically zero function satisfies the Grassmann–Plücker relations of any rank `r`. -/
theorem IsGrassmannPlucker.zero (E B : Type*) [LinearOrder E] [Band B] (r : ℕ) :
    IsGrassmannPlucker r (fun _ : Finset E ↦ (0 : B)) := by
  refine ⟨fun _ _ ↦ rfl, fun _ I J _ _ ↦ ?_⟩
  refine (Band.isNullFamily_congr rfl fun i _ ↦ ?_).mpr
    (Band.isNullFamily_subset_of_zero_off (Finset.empty_subset (I \ J))
      (fun _ _ _ ↦ rfl) |>.mp (Band.isNullFamily_empty _))
  simp

/-- Scaling a Grassmann–Plücker function by any `a : B` preserves `IsGrassmannPlucker`. -/
theorem IsGrassmannPlucker.smul {E B : Type*} [LinearOrder E] [Band B] {r : ℕ}
    {μ : Finset E → B} (h : IsGrassmannPlucker r μ) (a : B) :
    IsGrassmannPlucker r (fun X ↦ a * μ X) := by
  refine ⟨fun X hX ↦ by simp [h.support hX], fun hr I J hI hJ ↦ ?_⟩
  have hscaled := Band.isNullFamily_mul_left (I \ J) (a * a) (h.plucker hr hI hJ)
  refine (Band.isNullFamily_congr rfl fun i _ ↦ ?_).mp hscaled
  calc
    a * a * (Band.eps B ^ ((I.filter (· < i)).card + (J.filter (· < i)).card) *
        μ (I.erase i) * μ (insert i J))
      = Band.eps B ^ ((I.filter (· < i)).card + (J.filter (· < i)).card) *
          (a * μ (I.erase i)) * (a * μ (insert i J)) := by
        simp only [mul_assoc, mul_left_comm]

end GrassmannPlucker

section BMatroidDef

/-- A `B`-matroid of rank `r` on a linearly ordered ground set `E` over a band `B` is a
rank-`r` Grassmann–Plücker function `toFun : Finset E → B` admitting at least one `r`-element
subset on which `toFun` takes a unit value. -/
@[ext]
structure BMatroid (E B : Type*) [LinearOrder E] [Band B] (r : ℕ) where
  /-- Underlying Grassmann–Plücker function on subsets of `E`. -/
  toFun : Finset E → B
  /-- The Grassmann–Plücker support and exchange relations. -/
  isGrassmannPlucker' : IsGrassmannPlucker r toFun
  /-- Existence of at least one basis whose value is a multiplicative unit in `B`. -/
  exists_isUnit : ∃ S : Finset E, S.card = r ∧ IsUnit (toFun S)

namespace BMatroid

variable {E B : Type*} [LinearOrder E] [Band B] {r : ℕ}

instance instCoeFun : CoeFun (BMatroid E B r) (fun _ ↦ Finset E → B) where
  coe := BMatroid.toFun

@[simp]
theorem coe_mk (f : Finset E → B) (hgp : IsGrassmannPlucker r f)
    (hu : ∃ S : Finset E, S.card = r ∧ IsUnit (f S)) :
    ((⟨f, hgp, hu⟩ : BMatroid E B r) : Finset E → B) = f := rfl

/-- The underlying function of a `B`-matroid satisfies `IsGrassmannPlucker`. -/
theorem isGrassmannPlucker (μ : BMatroid E B r) : IsGrassmannPlucker r μ :=
  μ.isGrassmannPlucker'

/-- A `B`-matroid of rank `r` vanishes on subsets of cardinality `≠ r`. -/
theorem support (μ : BMatroid E B r) {X : Finset E} (hX : X.card ≠ r) : μ X = 0 :=
  μ.isGrassmannPlucker.support hX

/-- The rank of a `B`-matroid on a finite ground set cannot exceed `Fintype.card E`. -/
theorem card_le [Fintype E] (μ : BMatroid E B r) : r ≤ Fintype.card E := by
  obtain ⟨S, hS, _⟩ := μ.exists_isUnit
  exact hS ▸ S.card_le_univ

instance instHSMul : HSMul Bˣ (BMatroid E B r) (BMatroid E B r) where
  hSMul a μ :=
    { toFun := fun X ↦ (a : B) * μ X
      isGrassmannPlucker' := μ.isGrassmannPlucker.smul (a : B)
      exists_isUnit :=
        let ⟨S, hS, hU⟩ := μ.exists_isUnit
        ⟨S, hS, a.isUnit.mul hU⟩ }

@[simp, grind =]
theorem smul_apply (a : Bˣ) (μ : BMatroid E B r) (X : Finset E) :
    (a • μ) X = (a : B) * μ X := rfl

/-- Multiplicative associativity of the `Bˣ`-action on `B`-matroids. -/
theorem mul_smul (a b : Bˣ) (μ : BMatroid E B r) : (a * b) • μ = a • (b • μ) := by
  ext X
  simp [mul_assoc]

/-- Identity law for the `Bˣ`-action on `B`-matroids. -/
theorem one_smul (μ : BMatroid E B r) : (1 : Bˣ) • μ = μ := by
  ext X
  simp

/-- Projective equivalence on rank-`r` `B`-matroids: `μ` and `ν` are projectively equivalent if
`ν = a • μ` for some unit `a : Bˣ`. -/
def ProjEquiv (μ ν : BMatroid E B r) : Prop :=
  ∃ a : Bˣ, ν = a • μ

/-- Definitional characterization of `BMatroid.ProjEquiv`. -/
theorem projEquiv_def (μ ν : BMatroid E B r) :
    μ.ProjEquiv ν ↔ ∃ a : Bˣ, ν = a • μ :=
  Iff.rfl

/-- Reflexivity of projective equivalence. -/
theorem projEquiv_refl (μ : BMatroid E B r) : μ.ProjEquiv μ :=
  ⟨1, (one_smul μ).symm⟩

/-- Symmetry of projective equivalence. -/
theorem projEquiv_symm {μ ν : BMatroid E B r} (h : μ.ProjEquiv ν) : ν.ProjEquiv μ := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨a⁻¹, ?_⟩
  rw [← mul_smul, inv_mul_cancel, one_smul]

/-- Transitivity of projective equivalence. -/
theorem projEquiv_trans {μ ν ρ : BMatroid E B r} (h₁ : μ.ProjEquiv ν) (h₂ : ν.ProjEquiv ρ) :
    μ.ProjEquiv ρ := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨b * a, (mul_smul b a μ).symm⟩

/-- Projective equivalence is an equivalence relation on `BMatroid E B r`. -/
theorem projEquiv_equivalence : Equivalence (ProjEquiv (E := E) (B := B) (r := r)) :=
  ⟨projEquiv_refl, projEquiv_symm, projEquiv_trans⟩

end BMatroid

/-- Promotes a Grassmann–Plücker function admitting a unit basis to a `BMatroid`. -/
@[expose]
def IsGrassmannPlucker.toBMatroid {E B : Type*} [LinearOrder E] [Band B] {r : ℕ}
    {μ : Finset E → B} (hgp : IsGrassmannPlucker r μ)
    (hunit : ∃ S : Finset E, S.card = r ∧ IsUnit (μ S)) : BMatroid E B r :=
  ⟨μ, hgp, hunit⟩

@[simp, grind =]
theorem IsGrassmannPlucker.toBMatroid_apply {E B : Type*} [LinearOrder E] [Band B]
    {r : ℕ} {μ : Finset E → B} (hgp : IsGrassmannPlucker r μ)
    (hunit : ∃ S : Finset E, S.card = r ∧ IsUnit (μ S)) (X : Finset E) :
    hgp.toBMatroid hunit X = μ X := rfl

end BMatroidDef

/-! ### 2. Realizability over Commutative Rings and Non-Plücker Witnesses -/

section Realizability

/-- The `r × r` minor determinant function of a matrix `A : Matrix (Fin r) E R`, returning the
determinant of the ordered column submatrix on `X` when `X.card = r` and `0` otherwise. -/
def matrixMinorFun {R : Type*} [CommRing R] {r : ℕ} {E : Type*} [LinearOrder E]
    (A : Matrix (Fin r) E R) (X : Finset E) : R :=
  if h : X.card = r then (A.submatrix id (X.orderEmbOfFin h)).det else 0

theorem matrixMinorFun_apply_of_card {R : Type*} [CommRing R] {r : ℕ} {E : Type*}
    [LinearOrder E] (A : Matrix (Fin r) E R) {X : Finset E} (h : X.card = r) :
    matrixMinorFun A X = (A.submatrix id (X.orderEmbOfFin h)).det := by
  simp [matrixMinorFun, h]

theorem matrixMinorFun_apply_of_ne {R : Type*} [CommRing R] {r : ℕ} {E : Type*}
    [LinearOrder E] (A : Matrix (Fin r) E R) {X : Finset E} (h : X.card ≠ r) :
    matrixMinorFun A X = 0 := by
  simp [matrixMinorFun, h]

private theorem matrixMinorFun_eq_det {R : Type*} [CommRing R] {r : ℕ} {E : Type*}
    [LinearOrder E] (A : Matrix (Fin r) E R) {S T : Finset E} (hST : S = T) (hS : S.card = r) :
    (A.submatrix id (S.orderEmbOfFin hS)).det = matrixMinorFun A T := by
  subst hST
  exact (matrixMinorFun_apply_of_card A hS).symm

private theorem det_mul_det_eq_sum_cramer_updateCol {R : Type*} [CommRing R] {r : ℕ}
    (M N : Matrix (Fin r) (Fin r) R) (i₀ : Fin r) :
    M.det * N.det =
      ∑ k : Fin r, (M.updateCol i₀ (N.col k)).det * (N.updateCol k (M.col i₀)).det := by
  have hrow : ∀ j : Fin r, (N.adjugate * M) j i₀ = (N.updateCol j (M.col i₀)).det := fun j ↦ by
    have hmul := congr_fun (Matrix.cramer_eq_adjugate_mulVec N (M.col i₀)) j
    rw [Matrix.cramer_apply] at hmul
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using hmul.symm
  have hsum : N.det • M.col i₀ = ∑ k : Fin r, (N.adjugate * M) k i₀ • N.col k := by
    ext l
    simp only [Pi.smul_apply, Finset.sum_apply, Matrix.col_apply, smul_eq_mul]
    calc
      N.det * M l i₀ = (N.det • (1 : Matrix (Fin r) (Fin r) R) * M) l i₀ := by
        rw [Matrix.smul_mul, Matrix.one_mul]; rfl
      _ = (N * (N.adjugate * M)) l i₀ := by rw [← Matrix.mul_assoc, Matrix.mul_adjugate]
      _ = ∑ k : Fin r, (N.adjugate * M) k i₀ * N l k := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcramer := congr_fun (LinearMap.congr_arg (f := M.cramer) hsum) i₀
  rw [LinearMap.map_smul, map_sum] at hcramer
  simp only [Pi.smul_apply, Finset.sum_apply, LinearMap.map_smul, smul_eq_mul,
    Matrix.cramer_apply] at hcramer
  have hself : M.updateCol i₀ (M.col i₀) = M := by
    ext i j; by_cases hj : j = i₀
    · subst hj; simp [Matrix.col_apply]
    · simp [Matrix.updateCol_ne hj]
  rw [hself] at hcramer
  refine (mul_comm M.det N.det).trans (hcramer.trans (Finset.sum_congr rfl fun k _ ↦ ?_))
  rw [hrow k, mul_comm]

private theorem fin_card_filter_lt {r : ℕ} (p : Fin r) :
    (Finset.univ.filter (· < p)).card = p.val := by
  have himg : (Finset.univ.filter (· < p)).map Fin.valEmbedding = Finset.range p.val := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range, Fin.lt_def]
    exact ⟨fun ⟨q, hq, hqk⟩ ↦ hqk ▸ hq, fun hk ↦ ⟨⟨k, lt_trans hk p.isLt⟩, hk, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, himg, Finset.card_range]

private theorem orderEmbOfFin_val_eq_card_filter_lt {E : Type*} [LinearOrder E] {r : ℕ}
    {S : Finset E} (hS : S.card = r) (p : Fin r) :
    (p : ℕ) = (S.filter (· < S.orderEmbOfFin hS p)).card := by
  let e := S.orderEmbOfFin hS
  have himg : (Finset.univ.filter (· < p)).map e.toEmbedding = S.filter (· < e p) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S hS q, e.strictMono hq⟩
    · rintro ⟨hxS, hxp⟩
      have hx_range : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hxS
      obtain ⟨q, rfl⟩ := hx_range
      exact ⟨q, e.strictMono.lt_iff_lt.mp hxp, rfl⟩
  rw [← himg, Finset.card_map, fin_card_filter_lt]

private theorem det_submatrix_update_orderEmbOfFin {R : Type*} [CommRing R] {r : ℕ} {E : Type*}
    [LinearOrder E] (A : Matrix (Fin r) E R) {S : Finset E} (hS : S.card = r) (m : Fin r)
    {z : E} (hz : z ∉ S.erase (S.orderEmbOfFin hS m))
    (hS' : (insert z (S.erase (S.orderEmbOfFin hS m))).card = r) :
    (A.submatrix id (Function.update (S.orderEmbOfFin hS) m z)).det =
      (-1 : R) ^ ((m : ℕ) +
          ((insert z (S.erase (S.orderEmbOfFin hS m))).filter (· < z)).card) *
        (A.submatrix id ((insert z (S.erase (S.orderEmbOfFin hS m))).orderEmbOfFin hS')).det := by
  let eS := S.orderEmbOfFin hS
  let S' := insert z (S.erase (eS m))
  let eS' := S'.orderEmbOfFin hS'
  let f : Fin r → E := Function.update eS m z
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases him : i = m <;> by_cases hjm : j = m
    · exact him.trans hjm.symm
    · exfalso
      simp only [f, him, Function.update_self, Function.update_of_ne hjm] at hij
      exact hz (hij ▸ Finset.mem_erase.mpr
        ⟨fun h ↦ hjm (eS.injective h), Finset.orderEmbOfFin_mem S hS j⟩)
    · exfalso
      simp only [f, hjm, Function.update_self, Function.update_of_ne him] at hij
      exact hz (hij.symm ▸ Finset.mem_erase.mpr
        ⟨fun h ↦ him (eS.injective h), Finset.orderEmbOfFin_mem S hS i⟩)
    · simp only [f, Function.update_of_ne him, Function.update_of_ne hjm] at hij
      exact eS.injective hij
  have hf_mem : ∀ i : Fin r, f i ∈ S' := by
    intro i
    by_cases him : i = m
    · subst him; simp [f, S']
    · simp only [f, Function.update_of_ne him, S']
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun h ↦ him (eS.injective h), Finset.orderEmbOfFin_mem S hS i⟩)
  have heS'_surj : ∀ y ∈ S', ∃ q : Fin r, eS' q = y := by
    intro y hy
    have hy_range : y ∈ Set.range eS' := by
      rw [Finset.range_orderEmbOfFin]
      exact hy
    exact hy_range
  choose σ_fun hσ_fun using fun i ↦ heS'_surj (f i) (hf_mem i)
  have hσ_inj : Function.Injective σ_fun := by
    intro i j hij
    apply hf_inj
    rw [← hσ_fun i, ← hσ_fun j, hij]
  let σ : Equiv.Perm (Fin r) :=
    Equiv.ofBijective σ_fun ((Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, rfl⟩)
  have hcomp : f = eS' ∘ σ := funext fun i ↦ (hσ_fun i).symm
  have hdet : (A.submatrix id f).det =
      (Equiv.Perm.sign σ : R) * (A.submatrix id eS').det := by
    have hsub : A.submatrix id f = (A.submatrix id eS').submatrix id σ := by
      ext i j; simp [hcomp]
    rw [hsub, Matrix.det_permute']
  obtain ⟨p, hp⟩ := heS'_surj z (Finset.mem_insert_self z _)
  have hp_card : (p : ℕ) = (S'.filter (· < z)).card := by
    rw [orderEmbOfFin_val_eq_card_filter_lt hS' p, hp]
  have hσ_lt_iff : ∀ i j : Fin r, σ j < σ i ↔ f j < f i := fun i j ↦ by
    have h1 : eS' (σ j) = f j := hσ_fun j
    have h2 : eS' (σ i) = f i := hσ_fun i
    rw [← eS'.strictMono.lt_iff_lt, h1, h2]
  let A_lt : Finset (Fin r) := Finset.univ.filter fun k ↦ k < m ∧ eS k < z
  let B_gt : Finset (Fin r) := Finset.univ.filter fun k ↦ m < k ∧ eS k < z
  let C_lt : Finset (Fin r) := Finset.univ.filter fun k ↦ k < m ∧ z < eS k
  have h_ne_z : ∀ k : Fin r, k ≠ m → eS k ≠ z := fun k hk hkz ↦
    hz (hkz ▸ Finset.mem_erase.mpr
      ⟨fun h ↦ hk (eS.injective h), Finset.orderEmbOfFin_mem S hS k⟩)
  have hm_eq : (m : ℕ) = A_lt.card + C_lt.card := by
    rw [← fin_card_filter_lt m, ← Finset.card_union_of_disjoint]
    · congr 1; ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A_lt, C_lt]
      constructor
      · intro hkm
        rcases lt_trichotomy (eS k) z with h | h | h
        · exact Or.inl ⟨hkm, h⟩
        · exact False.elim (h_ne_z k (ne_of_lt hkm) h)
        · exact Or.inr ⟨hkm, h⟩
      · rintro (⟨hkm, _⟩ | ⟨hkm, _⟩) <;> exact hkm
    · rw [Finset.disjoint_filter]
      intro k _ ⟨_, h1⟩ ⟨_, h2⟩
      exact lt_asymm h1 h2
  have hp_eq : (p : ℕ) = A_lt.card + B_gt.card := by
    rw [hp_card, ← Finset.card_union_of_disjoint]
    · have himg : (A_lt ∪ B_gt).map eS.toEmbedding = S'.filter (· < z) := by
        ext y
        simp only [Finset.mem_map, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding, A_lt, B_gt, S']
        constructor
        · rintro ⟨k, (⟨hkm, hkz⟩ | ⟨hmk, hkz⟩), rfl⟩
          · exact ⟨Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h ↦ ne_of_lt hkm (eS.injective h),
                Finset.orderEmbOfFin_mem S hS k⟩), hkz⟩
          · exact ⟨Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h ↦ ne_of_gt hmk (eS.injective h),
                Finset.orderEmbOfFin_mem S hS k⟩), hkz⟩
        · rintro ⟨hyS', hyz⟩
          rcases Finset.mem_insert.mp hyS' with rfl | hyE
          · exact False.elim (lt_irrefl _ hyz)
          · rw [Finset.mem_erase] at hyE
            have hy_range : y ∈ Set.range eS := by
              rw [Finset.range_orderEmbOfFin]
              exact hyE.2
            obtain ⟨k, rfl⟩ := hy_range
            have hkm : k ≠ m := fun h ↦ hyE.1 (congrArg eS h)
            rcases lt_or_gt_of_ne hkm with h | h
            · exact ⟨k, Or.inl ⟨h, hyz⟩, rfl⟩
            · exact ⟨k, Or.inr ⟨h, hyz⟩, rfl⟩
      rw [← himg, Finset.card_map]
    · rw [Finset.disjoint_filter]
      intro k _ ⟨h1, _⟩ ⟨h2, _⟩
      exact lt_asymm h1 h2
  have hinv_eq : (Finset.univ.inversions σ).card = B_gt.card + C_lt.card := by
    let embL : Fin r ↪ Fin r × Fin r := ⟨fun j ↦ (m, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    let embR : Fin r ↪ Fin r × Fin r := ⟨fun i ↦ (i, m), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hdisj_img : Disjoint (B_gt.map embL) (C_lt.map embR) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ ha hb
      simp only [Finset.mem_map, embL, embR, B_gt, C_lt, Finset.mem_filter,
        Finset.mem_univ, true_and] at ha hb
      obtain ⟨j, ⟨hmj, _⟩, hj_eq⟩ := ha
      obtain ⟨i, ⟨him, _⟩, hi_eq⟩ := hb
      have ha1 : m = i := (Prod.mk.inj hj_eq).1.trans (Prod.mk.inj hi_eq).1.symm
      have hb1 : j = m := (Prod.mk.inj hj_eq).2.trans (Prod.mk.inj hi_eq).2.symm
      omega
    have heq_set : (Finset.univ.filter fun q : Fin r × Fin r ↦ q.1 < q.2 ∧ σ q.2 < σ q.1) =
        B_gt.map embL ∪ C_lt.map embR := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσ_lt_iff, Finset.mem_union,
        Finset.mem_map, embL, embR, B_gt, C_lt]
      constructor
      · rintro ⟨hij, hfji⟩
        by_cases him : i = m
        · subst him
          have hf' : eS j < z := by
            simpa [f, Function.update_self, Function.update_of_ne (ne_of_gt hij)] using hfji
          exact Or.inl ⟨j, ⟨hij, hf'⟩, rfl⟩
        · by_cases hjm : j = m
          · subst hjm
            have hf' : z < eS i := by
              simpa [f, Function.update_self, Function.update_of_ne him] using hfji
            exact Or.inr ⟨i, ⟨hij, hf'⟩, rfl⟩
          · exfalso
            simp only [f, Function.update_of_ne him, Function.update_of_ne hjm] at hfji
            exact lt_asymm (eS.strictMono hij) hfji
      · rintro (⟨k, ⟨hmk, hkz⟩, hk_eq⟩ | ⟨k, ⟨hkm, hzk⟩, hk_eq⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk_eq
          exact ⟨hmk, by
            simpa [f, Function.update_self, Function.update_of_ne (ne_of_gt hmk)] using hkz⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk_eq
          exact ⟨hkm, by
            simpa [f, Function.update_self, Function.update_of_ne (ne_of_lt hkm)] using hzk⟩
    rw [Finset.inversions_univ, heq_set, Finset.card_union_of_disjoint hdisj_img,
      Finset.card_map, Finset.card_map]
  have hsign : (Equiv.Perm.sign σ : R) = (-1 : R) ^ ((m : ℕ) + (S'.filter (· < z)).card) := by
    rw [TauCeti.sign_eq_neg_one_pow_card_inversion σ, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, ← hp_card, hinv_eq, hm_eq, hp_eq]
    have hexp : (A_lt.card + C_lt.card) + (A_lt.card + B_gt.card) =
        (B_gt.card + C_lt.card) + 2 * A_lt.card := by omega
    rw [hexp, pow_add _ (B_gt.card + C_lt.card), pow_mul]
    simp
  rw [hdet, hsign]

private theorem card_filter_lt_erase {E : Type*} [LinearOrder E] (S : Finset E)
    {x y : E} (hx : x ∈ S) :
    ((S.erase x).filter (· < y)).card + (if x < y then 1 else 0) = (S.filter (· < y)).card := by
  split_ifs with hlt
  · have hmem : x ∈ S.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hlt⟩
    rw [← Finset.card_erase_add_one hmem, Finset.filter_erase]
  · have hnmem : x ∉ S.filter (· < y) := fun h ↦ hlt (Finset.mem_filter.mp h).2
    rw [add_zero, Finset.filter_erase, Finset.erase_eq_of_notMem hnmem]

private theorem matrixMinorFun_plucker_aux {R : Type*} [CommRing R] {r : ℕ} {E : Type*}
    [LinearOrder E] (A : Matrix (Fin r) E R) (hr : 0 < r) {I J : Finset E}
    (hI : I.card = r + 1) (hJ : J.card + 1 = r) :
    ∑ i ∈ I \ J,
      (-1 : R) ^ ((I.filter (· < i)).card + (J.filter (· < i)).card) *
        matrixMinorFun A (I.erase i) * matrixMinorFun A (insert i J) = 0 := by
  have hIJ_ne : (I \ J).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_sdiff_add_card_inter I J
    have h2 : (I ∩ J).card ≤ J.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨x₀, hx₀⟩ := hIJ_ne
  obtain ⟨hx₀I, hx₀J⟩ := Finset.mem_sdiff.mp hx₀
  let I₀ := I.erase x₀
  let J₀ := insert x₀ J
  have hI₀ : I₀.card = r := by rw [Finset.card_erase_of_mem hx₀I, hI]; omega
  have hJ₀ : J₀.card = r := by rw [Finset.card_insert_of_notMem hx₀J, hJ]
  let eI := I₀.orderEmbOfFin hI₀
  let eJ := J₀.orderEmbOfFin hJ₀
  let M := A.submatrix id eI
  let N := A.submatrix id eJ
  have hx₀_range : x₀ ∈ Set.range eJ := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_self x₀ J
  obtain ⟨j₀, hj₀⟩ := hx₀_range
  have hj₀_val : (j₀ : ℕ) = (J.filter (· < x₀)).card := by
    rw [orderEmbOfFin_val_eq_card_filter_lt hJ₀ j₀, hj₀]
    congr 1
    ext z
    simp only [J₀, Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hzx⟩ ↦ ⟨h.resolve_left (ne_of_lt hzx), hzx⟩, fun ⟨hz, hzx⟩ ↦ ⟨Or.inr hz, hzx⟩⟩
  have hcramer := det_mul_det_eq_sum_cramer_updateCol N M j₀
  have hterm : ∀ k : Fin r,
      (N.updateCol j₀ (M.col k)).det * (M.updateCol k (N.col j₀)).det =
        if eI k ∈ J then 0
        else -((-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
          ((-1 : R) ^ ((I.filter (· < eI k)).card + (J.filter (· < eI k)).card) *
            matrixMinorFun A (I.erase (eI k)) * matrixMinorFun A (insert (eI k) J))) := by
    intro k
    set y := eI k
    have hyI₀ : y ∈ I₀ := Finset.orderEmbOfFin_mem I₀ hI₀ k
    have hyI : y ∈ I := (Finset.mem_erase.mp hyI₀).2
    have hyx₀ : y ≠ x₀ := (Finset.mem_erase.mp hyI₀).1
    have hNupd : N.updateCol j₀ (M.col k) = A.submatrix id (Function.update eJ j₀ y) := by
      ext p q
      by_cases hq : q = j₀
      · subst hq; simp [M, N, Matrix.col_apply, y]
      · simp [N, Matrix.updateCol_ne hq, Function.update_of_ne hq]
    have hMupd : M.updateCol k (N.col j₀) = A.submatrix id (Function.update eI k x₀) := by
      ext p q
      by_cases hq : q = k
      · subst hq; simp [M, N, Matrix.col_apply, hj₀]
      · simp [M, Matrix.updateCol_ne hq, Function.update_of_ne hq]
    rw [hNupd, hMupd]
    by_cases hyJ : y ∈ J
    · simp only [hyJ, ↓reduceIte]
      have hyJ₀ : y ∈ J₀ := Finset.mem_insert_of_mem hyJ
      have hy_range : y ∈ Set.range eJ := by
        rw [Finset.range_orderEmbOfFin]
        exact hyJ₀
      obtain ⟨m, hm⟩ := hy_range
      have hmj₀ : m ≠ j₀ := fun h ↦ hyx₀ (hm.symm.trans (h ▸ hj₀))
      have hcol : ∀ p : Fin r,
          (A.submatrix id (Function.update eJ j₀ y)) p j₀ =
            (A.submatrix id (Function.update eJ j₀ y)) p m := fun p ↦ by
        simp [Function.update_self, Function.update_of_ne hmj₀, hm]
      rw [Matrix.det_zero_of_column_eq hmj₀.symm hcol, zero_mul]
    · simp only [hyJ, ↓reduceIte]
      have hJ'_eq : insert y (J₀.erase (eJ j₀)) = insert y J := by
        rw [hj₀, Finset.erase_insert hx₀J]
      have hy_notMem_erase : y ∉ J₀.erase (eJ j₀) := by
        rw [hj₀, Finset.erase_insert hx₀J]; exact hyJ
      have hJ'_card : (insert y (J₀.erase (eJ j₀))).card = r := by
        rw [hJ'_eq, Finset.card_insert_of_notMem hyJ, hJ]
      have hI'_eq : insert x₀ (I₀.erase y) = I.erase y := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase, I₀]
        constructor
        · rintro (rfl | ⟨hzy, hzx, hzI⟩)
          · exact ⟨hyx₀.symm, hx₀I⟩
          · exact ⟨hzy, hzI⟩
        · rintro ⟨hzy, hzI⟩
          by_cases hzx : z = x₀
          · exact Or.inl hzx
          · exact Or.inr ⟨hzy, hzx, hzI⟩
      have hx₀_notMem_erase : x₀ ∉ I₀.erase y := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hI'_card : (insert x₀ (I₀.erase y)).card = r := by
        rw [hI'_eq, Finset.card_erase_of_mem hyI, hI]; omega
      have hdet1 := det_submatrix_update_orderEmbOfFin A hJ₀ j₀ hy_notMem_erase hJ'_card
      have hdet2 := det_submatrix_update_orderEmbOfFin A hI₀ k hx₀_notMem_erase hI'_card
      have hmin1 := matrixMinorFun_eq_det A hJ'_eq hJ'_card
      have hmin2 := matrixMinorFun_eq_det A hI'_eq hI'_card
      have hfilterJ : (insert y (J₀.erase (eJ j₀))).filter (· < y) = J.filter (· < y) := by
        rw [hJ'_eq]
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h, hzy⟩ ↦ ⟨h.resolve_left (ne_of_lt hzy), hzy⟩,
          fun ⟨hz, hzy⟩ ↦ ⟨Or.inr hz, hzy⟩⟩
      have hfilterI : (insert x₀ (I₀.erase y)).filter (· < x₀) = (I.erase y).filter (· < x₀) := by
        rw [hI'_eq]
      have hk_val : (k : ℕ) = ((I.erase x₀).filter (· < y)).card := by
        simpa [I₀, y, eI] using orderEmbOfFin_val_eq_card_filter_lt hI₀ k
      have hexp_parity :
          ((j₀ : ℕ) + (J.filter (· < y)).card) + ((k : ℕ) + ((I.erase y).filter (· < x₀)).card) +
              1 =
            ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) +
              ((I.filter (· < y)).card + (J.filter (· < y)).card) := by
        have h1 := card_filter_lt_erase I hx₀I (y := y)
        have h2 := card_filter_lt_erase I hyI (y := x₀)
        rw [hj₀_val, hk_val]
        rcases lt_or_gt_of_ne hyx₀ with hyx | hx₀y
        · have hnot : ¬ x₀ < y := lt_asymm hyx
          simp only [hyx, hnot, ↓reduceIte] at h1 h2
          rw [← h1, ← h2]
          ring
        · have hnot : ¬ y < x₀ := lt_asymm hx₀y
          simp only [hx₀y, hnot, ↓reduceIte] at h1 h2
          rw [← h1, ← h2]
          ring
      rw [hdet1, hdet2, hmin1, hmin2, hfilterJ, hfilterI]
      calc
        (-1 : R) ^ ((j₀ : ℕ) + (J.filter (· < y)).card) * matrixMinorFun A (insert y J) *
            ((-1 : R) ^ ((k : ℕ) + ((I.erase y).filter (· < x₀)).card) *
              matrixMinorFun A (I.erase y))
          = (-1 : R) ^ (((j₀ : ℕ) + (J.filter (· < y)).card) +
              ((k : ℕ) + ((I.erase y).filter (· < x₀)).card)) *
              (matrixMinorFun A (I.erase y) * matrixMinorFun A (insert y J)) := by
            rw [pow_add]; ring
        _ = -((-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
              ((-1 : R) ^ ((I.filter (· < y)).card + (J.filter (· < y)).card) *
                matrixMinorFun A (I.erase y) * matrixMinorFun A (insert y J))) := by
            have hpow : (-1 : R) ^ (((j₀ : ℕ) + (J.filter (· < y)).card) +
                ((k : ℕ) + ((I.erase y).filter (· < x₀)).card)) =
                -((-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
                  (-1 : R) ^ ((I.filter (· < y)).card + (J.filter (· < y)).card)) := by
              have hmul : (-1 : R) ^ (((j₀ : ℕ) + (J.filter (· < y)).card) +
                  ((k : ℕ) + ((I.erase y).filter (· < x₀)).card)) * (-1 : R) =
                  (-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
                    (-1 : R) ^ ((I.filter (· < y)).card + (J.filter (· < y)).card) := by
                rw [← pow_succ, hexp_parity, pow_add]
              calc
                (-1 : R) ^ (((j₀ : ℕ) + (J.filter (· < y)).card) +
                    ((k : ℕ) + ((I.erase y).filter (· < x₀)).card))
                  = ((-1 : R) ^ (((j₀ : ℕ) + (J.filter (· < y)).card) +
                      ((k : ℕ) + ((I.erase y).filter (· < x₀)).card)) * (-1 : R)) *
                      (-1 : R) := by ring
                _ = -((-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
                      (-1 : R) ^ ((I.filter (· < y)).card + (J.filter (· < y)).card)) := by
                  rw [hmul]; ring
            rw [hpow]; ring
  let g : E → R := fun i ↦
    (-1 : R) ^ ((I.filter (· < i)).card + (J.filter (· < i)).card) *
      matrixMinorFun A (I.erase i) * matrixMinorFun A (insert i J)
  have hsum_k : (∑ k : Fin r, (N.updateCol j₀ (M.col k)).det * (M.updateCol k (N.col j₀)).det) =
      -((-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
        ∑ i ∈ (I \ J).erase x₀, g i) := by
    have hreidx : ∑ k : Fin r, (if eI k ∈ J then 0 else g (eI k)) =
        ∑ i ∈ (I \ J).erase x₀, g i := by
      have himg : (Finset.univ.filter fun k : Fin r ↦ eI k ∉ J).map eI.toEmbedding =
          (I \ J).erase x₀ := by
        ext z
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hmem := Finset.mem_erase.mp (Finset.orderEmbOfFin_mem I₀ hI₀ k)
          exact ⟨hmem.1, hmem.2, hk⟩
        · rintro ⟨hzx₀, hzI, hzJ⟩
          have hzI₀ : z ∈ I₀ := Finset.mem_erase.mpr ⟨hzx₀, hzI⟩
          have hz_range : z ∈ Set.range eI := by
            rw [Finset.range_orderEmbOfFin]
            exact hzI₀
          obtain ⟨k, rfl⟩ := hz_range
          exact ⟨k, hzJ, rfl⟩
      rw [← himg, Finset.sum_map]
      simp only [RelEmbedding.coe_toEmbedding, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : eI k ∈ J <;> simp [hk]
    calc
      ∑ k : Fin r, (N.updateCol j₀ (M.col k)).det * (M.updateCol k (N.col j₀)).det
        = ∑ k : Fin r, if eI k ∈ J then 0
            else -((-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
              g (eI k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = -((-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
            ∑ k : Fin r, if eI k ∈ J then 0 else g (eI k)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> ring
      _ = -((-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
            ∑ i ∈ (I \ J).erase x₀, g i) := by rw [hreidx]
  have hLHS : N.det * M.det = matrixMinorFun A (I.erase x₀) * matrixMinorFun A (insert x₀ J) := by
    rw [mul_comm, matrixMinorFun_apply_of_card A hI₀, matrixMinorFun_apply_of_card A hJ₀]
  have hsign_sq : (-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
      (-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) = 1 := by
    rw [← mul_pow]; norm_num
  have hmain : g x₀ = -(∑ i ∈ (I \ J).erase x₀, g i) := by
    calc
      g x₀ =
          (-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) * (N.det * M.det) := by
        rw [hLHS]; simp [g, mul_assoc]
      _ = (-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
            (-((-1 : R) ^ ((I.filter (· < x₀)).card + (J.filter (· < x₀)).card) *
              ∑ i ∈ (I \ J).erase x₀, g i)) := by rw [hcramer, hsum_k]
      _ = -(1 * ∑ i ∈ (I \ J).erase x₀, g i) := by
        rw [mul_neg, ← mul_assoc, hsign_sq]
      _ = -∑ i ∈ (I \ J).erase x₀, g i := by rw [one_mul]
  rw [← Finset.add_sum_erase (I \ J) g hx₀, hmain, neg_add_cancel]

/-- The `r × r` minor determinant function of any matrix `A : Matrix (Fin r) E R` over a
commutative ring `R` satisfies `IsGrassmannPlucker r`. -/
theorem isGrassmannPlucker_matrixMinorFun {R : Type*} [CommRing R] {r : ℕ} {E : Type*}
    [LinearOrder E] (A : Matrix (Fin r) E R) :
    IsGrassmannPlucker r (matrixMinorFun A) := by
  refine ⟨fun X hX ↦ matrixMinorFun_apply_of_ne A hX, fun hr I J hI hJ ↦ ?_⟩
  rw [isNullFamily_ofCommRing_iff]
  simpa [eps_ofCommRing] using matrixMinorFun_plucker_aux A hr hI hJ

/-- The `R`-matroid of rank `r` represented by a matrix `A : Matrix (Fin r) E R` admitting at
least one unit `r × r` minor. -/
@[expose]
def ofMatrix {R : Type*} [CommRing R] {r : ℕ} {E : Type*} [LinearOrder E]
    (A : Matrix (Fin r) E R) (hunit : ∃ S : Finset E, S.card = r ∧ IsUnit (matrixMinorFun A S)) :
    BMatroid E R r :=
  (isGrassmannPlucker_matrixMinorFun A).toBMatroid hunit

@[simp, grind =]
theorem ofMatrix_apply {R : Type*} [CommRing R] {r : ℕ} {E : Type*} [LinearOrder E]
    (A : Matrix (Fin r) E R) (hunit : ∃ S : Finset E, S.card = r ∧ IsUnit (matrixMinorFun A S))
    (X : Finset E) :
    ofMatrix A hunit X = matrixMinorFun A X := rfl

/-- Concrete `SignType`-valued function on `Finset (Fin 4)` taking `-1` on `{0, 2}`, `1` on all
other `2`-element subsets, and `0` elsewhere. -/
def nonPluckerWitness (X : Finset (Fin 4)) : SignType :=
  if X.card = 2 then (if X = {0, 2} then -1 else 1) else 0

/-- Every `2`-element subset maps to a unit under `nonPluckerWitness`. -/
theorem nonPluckerWitness_isUnit (X : Finset (Fin 4)) (hX : X.card = 2) :
    IsUnit (nonPluckerWitness X) := by
  simp only [nonPluckerWitness, hX, ↓reduceIte]
  split_ifs
  · exact IsUnit.neg isUnit_one
  · exact isUnit_one

/-- `nonPluckerWitness` violates the rank-`2` Grassmann–Plücker relation for `I = {0, 1, 2}` and
`J = {3}`. -/
theorem not_isGrassmannPlucker_nonPluckerWitness :
    ¬ IsGrassmannPlucker 2 nonPluckerWitness := by
  intro h
  have hgp := h.plucker (by decide : 0 < 2) (I := {0, 1, 2}) (J := {3}) (by decide) (by decide)
  have hmem : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      Band.eps SignType ^ ((({0, 1, 2} : Finset (Fin 4)).filter (· < i)).card +
        (({3} : Finset (Fin 4)).filter (· < i)).card) *
        nonPluckerWitness (({0, 1, 2} : Finset (Fin 4)).erase i) *
        nonPluckerWitness (insert i ({3} : Finset (Fin 4))) = 1 := by
    rw [eps_signType]
    decide
  have hsdiff : ({0, 1, 2} : Finset (Fin 4)) \ {3} = {0, 1, 2} := by decide
  have hnull : Band.IsNullFamily ({0, 1, 2} : Finset (Fin 4)) (fun _ ↦ (1 : SignType)) := by
    rw [hsdiff] at hgp
    exact (Band.isNullFamily_congr rfl hmem).mp hgp
  change (1 : SignType) ∈ (({0, 1, 2} : Finset (Fin 4)).val.map fun _ ↦ (1 : SignType)) ↔
      (-1 : SignType) ∈ (({0, 1, 2} : Finset (Fin 4)).val.map fun _ ↦ (1 : SignType)) at hnull
  revert hnull
  decide

/-- Concrete `ℚ`-valued version of `nonPluckerWitness`: `-1` on `{0, 2}`, `1` on all other
`2`-element subsets, and `0` elsewhere. -/
def nonPluckerWitnessRat (X : Finset (Fin 4)) : ℚ :=
  if X.card = 2 then (if X = {0, 2} then -1 else 1) else 0

/-- Every `2`-element subset maps to a unit in `ℚ` under `nonPluckerWitnessRat`. -/
theorem nonPluckerWitnessRat_isUnit (X : Finset (Fin 4)) (hX : X.card = 2) :
    IsUnit (nonPluckerWitnessRat X) := by
  simp only [nonPluckerWitnessRat, hX, ↓reduceIte]
  split_ifs <;> norm_num

/-- `nonPluckerWitnessRat` violates the rank-`2` Grassmann–Plücker relation over `ℚ`. -/
theorem not_isGrassmannPlucker_nonPluckerWitnessRat :
    ¬ IsGrassmannPlucker 2 nonPluckerWitnessRat := by
  intro h
  have hgp := h.plucker (by decide : 0 < 2) (I := {0, 1, 2}) (J := {3}) (by decide) (by decide)
  rw [isNullFamily_ofCommRing_iff] at hgp
  simp only [eps_ofCommRing] at hgp
  have hsdiff : ({0, 1, 2} : Finset (Fin 4)) \ {3} = {0, 1, 2} := by decide
  have hc0 : (({0, 1, 2} : Finset (Fin 4)).filter (· < (0 : Fin 4))).card +
      (({3} : Finset (Fin 4)).filter (· < 0)).card = 0 := by decide
  have hc1 : (({0, 1, 2} : Finset (Fin 4)).filter (· < (1 : Fin 4))).card +
      (({3} : Finset (Fin 4)).filter (· < 1)).card = 1 := by decide
  have hc2 : (({0, 1, 2} : Finset (Fin 4)).filter (· < (2 : Fin 4))).card +
      (({3} : Finset (Fin 4)).filter (· < 2)).card = 2 := by decide
  have he0 : ({0, 1, 2} : Finset (Fin 4)).erase 0 = {1, 2} := by decide
  have he1 : ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} := by decide
  have he2 : ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} := by decide
  rw [hsdiff, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hc0, hc1, hc2, he0, he1, he2] at hgp
  have hv0 : nonPluckerWitnessRat {1, 2} = 1 := by
    simp only [nonPluckerWitnessRat]; decide
  have hv1 : nonPluckerWitnessRat {0, 3} = 1 := by
    simp only [nonPluckerWitnessRat]; decide
  have hv2 : nonPluckerWitnessRat {0, 2} = -1 := by
    simp only [nonPluckerWitnessRat]; decide
  have hv3 : nonPluckerWitnessRat {1, 3} = 1 := by
    simp only [nonPluckerWitnessRat]; decide
  have hv4 : nonPluckerWitnessRat {0, 1} = 1 := by
    simp only [nonPluckerWitnessRat]; decide
  have hv5 : nonPluckerWitnessRat {2, 3} = 1 := by
    simp only [nonPluckerWitnessRat]; decide
  rw [hv0, hv1, hv2, hv3, hv4, hv5] at hgp
  norm_num at hgp

/-- Non-tautology witness: there exists a function `Finset (Fin 4) → SignType` supported on
`2`-element subsets and unit-valued on every `2`-element subset that is not a rank-`2`
Grassmann–Plücker function. -/
theorem exists_not_isGrassmannPlucker :
    ∃ μ : Finset (Fin 4) → SignType,
      (∀ X : Finset (Fin 4), X.card ≠ 2 → μ X = 0) ∧
      (∀ X : Finset (Fin 4), X.card = 2 → IsUnit (μ X)) ∧
      ¬ IsGrassmannPlucker 2 μ :=
  ⟨nonPluckerWitness, fun _ hX ↦ by simp [nonPluckerWitness, hX], nonPluckerWitness_isUnit,
    not_isGrassmannPlucker_nonPluckerWitness⟩

end Realizability

/-! ### 3. Duality for `B`-Matroids -/

section Duality

/-- The dual function `μ⊥ Z := μ (Finset.univ \ Z)` on subsets of a finite type `E`. -/
@[expose]
def dualFun (E : Type*) [Fintype E] [DecidableEq E] {B : Type*} (μ : Finset E → B)
    (Z : Finset E) : B :=
  μ (Finset.univ \ Z)

@[simp, grind =]
theorem dualFun_apply (E : Type*) [Fintype E] [DecidableEq E] {B : Type*} (μ : Finset E → B)
    (Z : Finset E) :
    dualFun E μ Z = μ (Finset.univ \ Z) := rfl

@[simp]
theorem dualFun_dualFun (E : Type*) [Fintype E] [DecidableEq E] {B : Type*} (μ : Finset E → B) :
    dualFun E (dualFun E μ) = μ := by
  ext Z
  simp [Finset.sdiff_sdiff_eq_self (Finset.subset_univ Z)]

/-- Duality preserves Grassmann–Plücker functions: if `μ` satisfies `IsGrassmannPlucker r` and
`r ≤ Fintype.card E`, then `dualFun E μ` satisfies `IsGrassmannPlucker (Fintype.card E - r)`. -/
theorem IsGrassmannPlucker.dualFun {E B : Type*} [Fintype E] [LinearOrder E] [Band B] {r : ℕ}
    {μ : Finset E → B} (h : IsGrassmannPlucker r μ) (hr : r ≤ Fintype.card E) :
    IsGrassmannPlucker (Fintype.card E - r) (BandMatroid.dualFun E μ) := by
  classical
  refine ⟨fun Z hZ ↦ ?_, fun hr' I' J' hI' hJ' ↦ ?_⟩
  · apply h.support
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]
    have hZle : Z.card ≤ Fintype.card E := Z.card_le_univ
    omega
  · have hr_pos : 0 < r := by
      have hI'le : I'.card ≤ Fintype.card E := I'.card_le_univ
      omega
    let I := Finset.univ \ J'
    let J := Finset.univ \ I'
    have hI : I.card = r + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J'), Finset.card_univ]
      have hJ'le : J'.card ≤ Fintype.card E := J'.card_le_univ
      omega
    have hJ : J.card + 1 = r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I'), Finset.card_univ]
      have hI'le : I'.card ≤ Fintype.card E := I'.card_le_univ
      omega
    have hsdiff : I' \ J' = I \ J := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I, J, not_not]
      exact and_comm
    rw [hsdiff]
    refine (Band.isNullFamily_congr rfl fun i hi ↦ ?_).mpr (h.plucker hr_pos hI hJ)
    obtain ⟨hiI, hiJ⟩ := Finset.mem_sdiff.mp hi
    have hsdiff1 : Finset.univ \ I'.erase i = insert i J := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert,
        J]
      tauto
    have hsdiff2 : Finset.univ \ insert i J' = I.erase i := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
        I]
      tauto
    have hpart1 : (I'.filter (· < i)).card + (J.filter (· < i)).card =
        (Finset.univ.filter (· < i)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, J]
        tauto
      · rw [Finset.disjoint_left]
        intro x hxI' hxJ
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxJ).1).2 (Finset.mem_filter.mp hxI').1
    have hpart2 : (J'.filter (· < i)).card + (I.filter (· < i)).card =
        (Finset.univ.filter (· < i)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, I]
        tauto
      · rw [Finset.disjoint_left]
        intro x hxJ' hxI
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxI).1).2 (Finset.mem_filter.mp hxJ').1
    have heps : Band.eps B ^ ((I'.filter (· < i)).card + (J'.filter (· < i)).card) =
        Band.eps B ^ ((I.filter (· < i)).card + (J.filter (· < i)).card) :=
      eps_pow_eq_of_add_eq_two_mul (c := (Finset.univ.filter (· < i)).card) (by omega)
    simp only [BandMatroid.dualFun_apply, hsdiff1, hsdiff2, heps]
    rw [mul_assoc, mul_comm (μ (insert i J)) (μ (I.erase i)), ← mul_assoc]

namespace BMatroid

variable {E B : Type*} [Fintype E] [LinearOrder E] [Band B] {r : ℕ}

/-- The dual `B`-matroid `μ⊥` of rank `Fintype.card E - r`. -/
@[expose]
def dual (μ : BMatroid E B r) : BMatroid E B (Fintype.card E - r) where
  toFun := dualFun E μ
  isGrassmannPlucker' := μ.isGrassmannPlucker.dualFun μ.card_le
  exists_isUnit := by
    obtain ⟨S, hS, hU⟩ := μ.exists_isUnit
    refine ⟨Finset.univ \ S, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS]
    · simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] using hU

@[simp, grind =]
theorem dual_apply (μ : BMatroid E B r) (Z : Finset E) :
    μ.dual Z = μ (Finset.univ \ Z) := rfl

/-- Duality commutes with unit scaling. -/
theorem dual_smul (a : Bˣ) (μ : BMatroid E B r) : (a • μ).dual = a • μ.dual := by
  ext Z
  simp

/-- Duality preserves and reflects projective equivalence. -/
theorem projEquiv_dual_iff {μ ν : BMatroid E B r} :
    μ.dual.ProjEquiv ν.dual ↔ μ.ProjEquiv ν := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext X
    have hX := congr_arg (fun f : BMatroid E B (Fintype.card E - r) ↦ f (Finset.univ \ X)) ha
    simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)] using hX
  · rintro ⟨a, rfl⟩
    exact ⟨a, dual_smul a μ⟩

/-- Double duality recovers the original `B`-matroid function pointwise. -/
theorem dual_dual_apply (μ : BMatroid E B r) (X : Finset E) :
    μ.dual.dual X = μ X := by
  simp [Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)]

end BMatroid

end Duality

/-! ### 4. Cocircuits, Circuits, Covectors, and Orthogonality -/

section Orthogonality

variable {E B : Type*} [LinearOrder E] [Band B] {r : ℕ}

/-- The fundamental cocircuit vector `C_S^* : E → B` associated to a subset `S` (used when
`S.card + 1 = r`). -/
@[expose]
noncomputable def cocircuitVec (μ : BMatroid E B r) (S : Finset E) (i : E) : B :=
  if i ∈ S then 0 else Band.eps B ^ (S.filter (i < ·)).card * μ (insert i S)

theorem cocircuitVec_def (μ : BMatroid E B r) (S : Finset E) (i : E) :
    cocircuitVec μ S i =
      if i ∈ S then 0 else Band.eps B ^ (S.filter (i < ·)).card * μ (insert i S) :=
  rfl

@[simp, grind =]
theorem cocircuitVec_of_mem {μ : BMatroid E B r} {S : Finset E} {i : E} (hi : i ∈ S) :
    cocircuitVec μ S i = 0 := by
  simp [cocircuitVec, hi]

@[simp, grind =]
theorem cocircuitVec_of_notMem {μ : BMatroid E B r} {S : Finset E} {i : E} (hi : i ∉ S) :
    cocircuitVec μ S i = Band.eps B ^ (S.filter (i < ·)).card * μ (insert i S) := by
  simp [cocircuitVec, hi]

theorem cocircuitVec_smul (a : Bˣ) (μ : BMatroid E B r) (S : Finset E) (i : E) :
    cocircuitVec (a • μ) S i = (a : B) * cocircuitVec μ S i := by
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [cocircuitVec_of_notMem hi, BMatroid.smul_apply]
    rw [mul_left_comm]

/-- The set of cocircuits `𝒞^{*μ}` of a rank-`r` `B`-matroid `μ`, consisting of nonzero unit
multiples of fundamental cocircuits `cocircuitVec μ S` for `S.card + 1 = r`. -/
def cocircuits (μ : BMatroid E B r) : Set (E → B) :=
  {v | v ≠ 0 ∧ ∃ S : Finset E, S.card + 1 = r ∧ ∃ α : Bˣ,
    v = fun i ↦ (α : B) * cocircuitVec μ S i}

/-- Membership characterization for `cocircuits μ`. -/
theorem mem_cocircuits_iff {μ : BMatroid E B r} {v : E → B} :
    v ∈ cocircuits μ ↔
      v ≠ 0 ∧ ∃ S : Finset E, S.card + 1 = r ∧ ∃ α : Bˣ,
        v = fun i ↦ (α : B) * cocircuitVec μ S i :=
  Iff.rfl

/-- The cocircuit set of `μ` is invariant under projective scaling by `a : Bˣ`. -/
theorem cocircuits_smul (a : Bˣ) (μ : BMatroid E B r) :
    cocircuits (a • μ) = cocircuits μ := by
  ext v
  simp only [mem_cocircuits_iff]
  constructor
  · rintro ⟨hv, S, hS, α, rfl⟩
    refine ⟨hv, S, hS, α * a, ?_⟩
    ext i
    simp [cocircuitVec_smul, mul_assoc]
  · rintro ⟨hv, S, hS, α, rfl⟩
    refine ⟨hv, S, hS, α * a⁻¹, ?_⟩
    ext i
    simp [cocircuitVec_smul, ← mul_assoc]

section FiniteGround

variable [Fintype E]

/-- The fundamental circuit vector `C_T : E → B` associated to a subset `T` (used when
`T.card + r + 1 = Fintype.card E`). -/
@[expose]
noncomputable def circuitVec (μ : BMatroid E B r) (T : Finset E) (i : E) : B :=
  if i ∈ T then 0
  else Band.eps B ^ ((Finset.univ.filter (· < i)).card + (T.filter (i < ·)).card) *
    μ (Finset.univ \ insert i T)

theorem circuitVec_def (μ : BMatroid E B r) (T : Finset E) (i : E) :
    circuitVec μ T i =
      if i ∈ T then 0
      else Band.eps B ^ ((Finset.univ.filter (· < i)).card + (T.filter (i < ·)).card) *
        μ (Finset.univ \ insert i T) :=
  rfl

@[simp, grind =]
theorem circuitVec_of_mem {μ : BMatroid E B r} {T : Finset E} {i : E} (hi : i ∈ T) :
    circuitVec μ T i = 0 := by
  simp [circuitVec, hi]

@[simp, grind =]
theorem circuitVec_of_notMem {μ : BMatroid E B r} {T : Finset E} {i : E} (hi : i ∉ T) :
    circuitVec μ T i =
      Band.eps B ^ ((Finset.univ.filter (· < i)).card + (T.filter (i < ·)).card) *
        μ (Finset.univ \ insert i T) := by
  simp [circuitVec, hi]

theorem circuitVec_smul (a : Bˣ) (μ : BMatroid E B r) (T : Finset E) (i : E) :
    circuitVec (a • μ) T i = (a : B) * circuitVec μ T i := by
  by_cases hi : i ∈ T
  · simp [hi]
  · simp only [circuitVec_of_notMem hi, BMatroid.smul_apply]
    rw [mul_left_comm]

/-- The set of circuits `𝒞^μ` of a rank-`r` `B`-matroid `μ`, consisting of nonzero unit multiples
of fundamental circuits `circuitVec μ T` for `T.card + r + 1 = Fintype.card E`. -/
def circuits (μ : BMatroid E B r) : Set (E → B) :=
  {w | w ≠ 0 ∧ ∃ T : Finset E, T.card + r + 1 = Fintype.card E ∧ ∃ β : Bˣ,
    w = fun i ↦ (β : B) * circuitVec μ T i}

/-- Membership characterization for `circuits μ`. -/
theorem mem_circuits_iff {μ : BMatroid E B r} {w : E → B} :
    w ∈ circuits μ ↔
      w ≠ 0 ∧ ∃ T : Finset E, T.card + r + 1 = Fintype.card E ∧ ∃ β : Bˣ,
        w = fun i ↦ (β : B) * circuitVec μ T i :=
  Iff.rfl

/-- The set of covectors `𝒱^*(μ)` of `μ`, consisting of all `v : E → B` orthogonal to every
fundamental circuit `circuitVec μ T` (`T.card + r + 1 = Fintype.card E`). -/
def covectors (μ : BMatroid E B r) : Set (E → B) :=
  {v | ∀ T : Finset E, T.card + r + 1 = Fintype.card E →
    Band.IsNullFamily Finset.univ fun i ↦ v i * circuitVec μ T i}

/-- Membership characterization for `covectors μ`. -/
theorem mem_covectors_iff {μ : BMatroid E B r} {v : E → B} :
    v ∈ covectors μ ↔
      ∀ T : Finset E, T.card + r + 1 = Fintype.card E →
        Band.IsNullFamily Finset.univ fun i ↦ v i * circuitVec μ T i :=
  Iff.rfl

/-- Fundamental circuits of `μ` agree with fundamental cocircuits of `μ.dual` up to the
ground-set position sign `Band.eps B ^ (Finset.univ.filter (· < i)).card`. -/
theorem circuitVec_eq_eps_cocircuitVec_dual (μ : BMatroid E B r) (T : Finset E) (i : E) :
    circuitVec μ T i =
      Band.eps B ^ (Finset.univ.filter (· < i)).card * cocircuitVec μ.dual T i := by
  by_cases hi : i ∈ T
  · simp [hi]
  · simp only [circuitVec_of_notMem hi, cocircuitVec_of_notMem hi, BMatroid.dual_apply,
      pow_add, mul_assoc]

/-- The covector set of `μ` is invariant under projective scaling by `a : Bˣ`. -/
theorem covectors_smul (a : Bˣ) (μ : BMatroid E B r) :
    covectors (a • μ) = covectors μ := by
  ext v
  simp only [mem_covectors_iff]
  refine forall₂_congr fun T _ ↦ ?_
  have hcongr : Band.IsNullFamily Finset.univ (fun i ↦ v i * circuitVec (a • μ) T i) ↔
      Band.IsNullFamily Finset.univ (fun i ↦ (a : B) * (v i * circuitVec μ T i)) :=
    Band.isNullFamily_congr rfl fun i _ ↦ by rw [circuitVec_smul, mul_left_comm]
  rw [hcongr, isNullFamily_unit_mul_iff]

/-- Every fundamental cocircuit `cocircuitVec μ S` (`S.card + 1 = r`) is a covector of `μ`. -/
theorem cocircuitVec_mem_covectors (μ : BMatroid E B r) {S : Finset E} (hS : S.card + 1 = r) :
    cocircuitVec μ S ∈ covectors μ := by
  classical
  intro T hT
  have hr : 0 < r := by omega
  let I := Finset.univ \ T
  let J := S
  have hI : I.card = r + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
    have hTle : T.card ≤ Fintype.card E := T.card_le_univ
    omega
  have hJ : J.card + 1 = r := hS
  rw [← Band.isNullFamily_subset_of_zero_off (Finset.subset_univ (I \ J)) (fun i _ hi ↦ ?_)]
  · have hpl := Band.isNullFamily_mul_left (I \ J)
      (Band.eps B ^ (J.card + T.card)) (μ.isGrassmannPlucker.plucker hr hI hJ)
    refine (Band.isNullFamily_congr rfl fun i hi ↦ ?_).mp hpl
    obtain ⟨hiI, hiJ⟩ := Finset.mem_sdiff.mp hi
    have hiT : i ∉ T := (Finset.mem_sdiff.mp hiI).2
    have hiS : i ∉ S := hiJ
    have hsdiff_eq : Finset.univ \ insert i T = I.erase i := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, I]
      tauto
    have hpartJ : (J.filter (· < i)).card + (J.filter (i < ·)).card = J.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases lt_or_gt_of_ne (a := x) (b := i) (by rintro rfl; exact hiJ hx) with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2
        exact lt_asymm h1 h2
    have hpartI : (I.filter (· < i)).card + (T.filter (· < i)).card =
        (Finset.univ.filter (· < i)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, I]
        tauto
      · rw [Finset.disjoint_left]
        intro x hxI hxT
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxI).1).2 (Finset.mem_filter.mp hxT).1
    have hpartT : (T.filter (· < i)).card + (T.filter (i < ·)).card = T.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases lt_or_gt_of_ne (a := x) (b := i) (by rintro rfl; exact hiT hx) with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2
        exact lt_asymm h1 h2
    have heps : Band.eps B ^ ((J.card + T.card) +
          ((I.filter (· < i)).card + (J.filter (· < i)).card)) =
        Band.eps B ^ ((S.filter (i < ·)).card +
          ((Finset.univ.filter (· < i)).card + (T.filter (i < ·)).card)) :=
      eps_pow_eq_of_add_eq_two_mul (c := J.card + T.card + (I.filter (· < i)).card)
        (by dsimp only [J] at hpartJ ⊢; omega)
    simp only [cocircuitVec_of_notMem hiS, circuitVec_of_notMem hiT, hsdiff_eq, J]
    calc
      Band.eps B ^ (S.card + T.card) *
          (Band.eps B ^ ((I.filter (· < i)).card + (S.filter (· < i)).card) *
            μ (I.erase i) * μ (insert i S))
        = Band.eps B ^ ((S.card + T.card) +
            ((I.filter (· < i)).card + (S.filter (· < i)).card)) *
            μ (I.erase i) * μ (insert i S) := by
          simp only [← mul_assoc]
          rw [← pow_add]
      _ = Band.eps B ^ ((S.filter (i < ·)).card +
            ((Finset.univ.filter (· < i)).card + (T.filter (i < ·)).card)) *
            μ (I.erase i) * μ (insert i S) := by rw [heps]
      _ = (Band.eps B ^ (S.filter (i < ·)).card * μ (insert i S)) *
            (Band.eps B ^ ((Finset.univ.filter (· < i)).card + (T.filter (i < ·)).card) *
              μ (I.erase i)) := by
          rw [pow_add]
          ac_rfl
  · by_cases hiS : i ∈ S
    · simp [hiS]
    · have hiT : i ∈ T := by
        by_contra hni
        exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩, hiS⟩)
      simp [hiT]

/-- Every cocircuit of `μ` belongs to the covector set of `μ`: `cocircuits μ ⊆ covectors μ`. -/
theorem cocircuits_subset_covectors (μ : BMatroid E B r) : cocircuits μ ⊆ covectors μ := by
  rintro v ⟨_, S, hS, α, rfl⟩ T hT
  have hmem := cocircuitVec_mem_covectors μ hS T hT
  have hscaled := Band.isNullFamily_mul_left Finset.univ (α : B) hmem
  refine (Band.isNullFamily_congr rfl fun i _ ↦ ?_).mp hscaled
  rw [mul_assoc]

/-- Orthogonality of cocircuits and circuits: every `v ∈ cocircuits μ` is formally orthogonal to
every `w ∈ circuits μ`. -/
theorem orthogonality_cocircuit_circuit (μ : BMatroid E B r) {v w : E → B}
    (hv : v ∈ cocircuits μ) (hw : w ∈ circuits μ) :
    Band.IsNullFamily Finset.univ fun i ↦ v i * w i := by
  obtain ⟨_, T, hT, β, rfl⟩ := hw
  have hcov := cocircuits_subset_covectors μ hv T hT
  have hscaled := Band.isNullFamily_mul_left Finset.univ (β : B) hcov
  refine (Band.isNullFamily_congr rfl fun i _ ↦ ?_).mp hscaled
  rw [mul_left_comm]

end FiniteGround

end Orthogonality

/-- Positive benchmark: a `2 × 3` matrix of rank `2` over `ℚ` defines a rank-`2` `ℚ`-matroid via
`ofMatrix` with nontrivial cocircuits and circuits. -/
theorem exists_realizable_bMatroid_rank_two :
    ∃ μ : BMatroid (Fin 3) ℚ 2,
      (μ {0, 1} = 1 ∧ μ {0, 2} = -1 ∧ μ {1, 2} = 1) ∧
      cocircuitVec μ {0} ∈ cocircuits μ ∧
      circuitVec μ ∅ ∈ circuits μ := by
  let A : Matrix (Fin 2) (Fin 3) ℚ := !![1, 0, -1; 0, 1, -1]
  have h01_card : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have h02_card : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have h12_card : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hpair : ∀ {a b : Fin 3}, a < b →
      ∀ (hcard : ({a, b} : Finset (Fin 3)).card = 2),
        ({a, b} : Finset (Fin 3)).orderEmbOfFin hcard 0 = a ∧
          ({a, b} : Finset (Fin 3)).orderEmbOfFin hcard 1 = b := by
    intro a b hab hcard
    have hm0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 3)) hcard 0
    have hm1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 3)) hcard 1
    have hlt := (({a, b} : Finset (Fin 3)).orderEmbOfFin hcard).strictMono
      (by decide : (0 : Fin 2) < 1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
    · rw [h0, h1] at hlt; exact False.elim (lt_irrefl _ hlt)
    · exact ⟨h0, h1⟩
    · rw [h0, h1] at hlt; exact False.elim (lt_asymm hab hlt)
    · rw [h0, h1] at hlt; exact False.elim (lt_irrefl _ hlt)
  have h01 : matrixMinorFun A {0, 1} = 1 := by
    rw [matrixMinorFun_apply_of_card A h01_card]
    obtain ⟨h0, h1⟩ := hpair (by decide : (0 : Fin 3) < 1) h01_card
    rw [Matrix.det_succ_row_zero]
    simp [A, h0, h1, Matrix.det_unique]
  have h02 : matrixMinorFun A {0, 2} = -1 := by
    rw [matrixMinorFun_apply_of_card A h02_card]
    obtain ⟨h0, h1⟩ := hpair (by decide : (0 : Fin 3) < 2) h02_card
    rw [Matrix.det_succ_row_zero]
    simp [A, h0, h1, Matrix.det_unique]
  have h12 : matrixMinorFun A {1, 2} = 1 := by
    rw [matrixMinorFun_apply_of_card A h12_card]
    obtain ⟨h0, h1⟩ := hpair (by decide : (1 : Fin 3) < 2) h12_card
    rw [Matrix.det_succ_row_zero]
    simp [A, h0, h1, Matrix.det_unique]
  let μ : BMatroid (Fin 3) ℚ 2 := ofMatrix A ⟨{0, 1}, h01_card, by rw [h01]; exact isUnit_one⟩
  refine ⟨μ, ⟨h01, h02, h12⟩, ?_, ?_⟩
  · refine ⟨fun hzero ↦ ?_, {0}, rfl, 1, by ext i; simp⟩
    have hval := congr_fun hzero 1
    have hnot : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
    have hc0 : (({0} : Finset (Fin 3)).filter ((1 : Fin 3) < ·)).card = 0 := by decide
    have hins : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
    simp only [cocircuitVec_of_notMem hnot, hc0, pow_zero, one_mul, hins, μ, ofMatrix_apply,
      h01, Pi.zero_apply] at hval
    norm_num at hval
  · refine ⟨fun hzero ↦ ?_, ∅, by decide, 1, by ext i; simp⟩
    have hval := congr_fun hzero 0
    have hnot : (0 : Fin 3) ∉ (∅ : Finset (Fin 3)) := by decide
    have hc1 : ((Finset.univ : Finset (Fin 3)).filter (· < (0 : Fin 3))).card = 0 := by decide
    have hc2 : ((∅ : Finset (Fin 3)).filter ((0 : Fin 3) < ·)).card = 0 := by decide
    have hcomp : (Finset.univ : Finset (Fin 3)) \ insert 0 ∅ = {1, 2} := by decide
    simp only [circuitVec_of_notMem hnot, hc1, hc2, add_zero, pow_zero, one_mul, hcomp, μ,
      ofMatrix_apply, h12, Pi.zero_apply] at hval
    norm_num at hval

end PaperLib.BandMatroid
