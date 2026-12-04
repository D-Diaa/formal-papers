module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Sphere.Trigonometric

/-!
# Discrete Spherical Energies, Regular Simplices, and Nonpositive Inner-Product Decompositions

In a real inner product space `E`, unit-sphere configurations `x : ι → E` interact via pairwise
inner products `⟪x i, x j⟫_ℝ` and chords `‖x i - x j‖ = √(2 * (1 - ⟪x i, x j⟫_ℝ))`. We establish:

1. **Discrete `h`-energy and logarithmic energy** (`sphericalEnergy`, `sphericalLogEnergy`),
   linear-isometry and reindexing invariance, and the unit-sphere inner-product bridge.
2. **Regular spherical simplices** (`IsRegularSphericalSimplex`): injectivity, vanishing centroid,
   span dimension `|ι| - 1`, closed-form energies, existence, orthogonal pairs, and `E ≃ₗᵢ[ℝ] E`
   rigidity.
3. **Logarithmic-energy stationarity** (`IsLogEnergyStationary`): great-circle derivative, vector
   force balance and `logEnergyForceMatrix`, stationarity of local minima, zero centroid, chord sum
   `∑_j (1 - ⟪x i, x j⟫_ℝ) = |ι|`, and equidistant inner-product determination.
4. **Rankin–Kuperberg nonpositive inner-product theory** (`nonOrthoGraph`): component orthogonality,
   strict constant sign of connected-support dependences, Rankin's `2 * finrank` bound, and
   Kuperberg's orthogonal subspace decomposition.

## Main declarations

* `InnerProductGeometry.norm_sub_sq_eq_two_mul_one_sub_inner`,
  `InnerProductGeometry.inner_lt_one_of_ne_of_norm_eq_one`,
  `InnerProductGeometry.one_sub_inner_pos_of_ne_of_norm_eq_one`
* `InnerProductGeometry.sphericalEnergy`, `InnerProductGeometry.sphericalLogEnergy`,
  `InnerProductGeometry.sphericalLogEnergy_eq_neg_half_sum_log_one_sub_inner`,
  `InnerProductGeometry.sphericalLogEnergy_eq_sphericalEnergy`
* `InnerProductGeometry.IsRegularSphericalSimplex`,
  `InnerProductGeometry.IsRegularSphericalSimplex.sum_eq_zero`,
  `InnerProductGeometry.IsRegularSphericalSimplex.finrank_span`,
  `InnerProductGeometry.exists_isRegularSphericalSimplex`,
  `InnerProductGeometry.exists_orthogonal_pair_isRegularSphericalSimplex`,
  `InnerProductGeometry.IsRegularSphericalSimplex.exists_linearIsometryEquiv`
* `InnerProductGeometry.IsLogEnergyStationary`, `InnerProductGeometry.logEnergyForceMatrix`,
  `InnerProductGeometry.hasDerivAt_sphericalLogEnergy_update_greatCircle`,
  `InnerProductGeometry.isLogEnergyStationary_iff_force_eq`,
  `InnerProductGeometry.IsLogEnergyStationary.of_isLocalMin`,
  `InnerProductGeometry.IsLogEnergyStationary.sum_eq_zero`,
  `InnerProductGeometry.IsLogEnergyStationary.sum_one_sub_inner_eq_card`
* `InnerProductGeometry.nonOrthoGraph`,
  `InnerProductGeometry.injective_of_norm_eq_one_of_inner_nonpos`,
  `InnerProductGeometry.strict_sign_of_sum_smul_eq_zero_of_preconnected_nonOrthoGraph`,
  `InnerProductGeometry.card_le_two_mul_finrank_of_inner_nonpos`,
  `InnerProductGeometry.exists_orthogonal_subspace_decomp_of_inner_nonpos`
-/

@[expose] public section

open Filter Function Set
open scoped InnerProductSpace Topology

namespace InnerProductGeometry

private lemma sum_offDiag_univ_eq_sum_erase {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (f : ι × ι → M) :
    ∑ p ∈ (Finset.univ : Finset ι).offDiag, f p =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, f (i, j) := by
  rw [show (Finset.univ : Finset ι).offDiag =
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2 by ext p; simp [Finset.mem_offDiag],
    Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl

/-! ### 1. Unit-Vector Chords, Discrete `h`-Energy, and Logarithmic Energy -/

section NormedLogEnergy

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Discrete logarithmic energy `∑_{i ≠ j} log (1 / ‖x i - x j‖)` of `x : ι → E` (intended for
injective configurations, where `‖x i - x j‖ > 0` for `i ≠ j`). -/
noncomputable def sphericalLogEnergy {ι : Type*} [Fintype ι] (x : ι → E) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset ι).offDiag, Real.log (1 / ‖x p.1 - x p.2‖)

/-- Definitional formula for `InnerProductGeometry.sphericalLogEnergy`. -/
theorem sphericalLogEnergy_def {ι : Type*} [Fintype ι] (x : ι → E) :
    sphericalLogEnergy x =
      ∑ p ∈ (Finset.univ : Finset ι).offDiag, Real.log (1 / ‖x p.1 - x p.2‖) := rfl

/-- Iterated-sum representation of `sphericalLogEnergy` over `i` and `j ≠ i`. -/
theorem sphericalLogEnergy_eq_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) :
    sphericalLogEnergy x = ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Real.log (1 / ‖x i - x j‖) :=
  sum_offDiag_univ_eq_sum_erase _

@[simp]
theorem sphericalLogEnergy_map_linearIsometry [NormedSpace ℝ E] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] (f : E →ₗᵢ[ℝ] F) (x : ι → E) :
    sphericalLogEnergy (fun i ↦ f (x i)) = sphericalLogEnergy x := by
  simp only [sphericalLogEnergy_def, ← f.map_sub, f.norm_map]

/-- Invariance of `sphericalLogEnergy` under postcomposition with a real linear isometry. -/
theorem sphericalLogEnergy_comp_linearIsometry [NormedSpace ℝ E] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] (f : E →ₗᵢ[ℝ] F) (x : ι → E) :
    sphericalLogEnergy (f ∘ x) = sphericalLogEnergy x :=
  sphericalLogEnergy_map_linearIsometry f x

/-- Invariance of `sphericalLogEnergy` under reindexing along `e : κ ≃ ι`. -/
theorem sphericalLogEnergy_comp_equiv {ι κ : Type*} [Fintype ι]
    [Fintype κ] (e : κ ≃ ι) (x : ι → E) :
    sphericalLogEnergy (x ∘ e) = sphericalLogEnergy x :=
  Finset.sum_equiv (Equiv.prodCongr e e) (by simp [Finset.mem_offDiag, e.injective.eq_iff])
    fun _ _ ↦ rfl

end NormedLogEnergy

section InnerProductEnergies

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For unit vectors `x` and `y`, `‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫_ℝ)`. -/
theorem norm_sub_sq_eq_two_mul_one_sub_inner {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫_ℝ) := by rw [norm_sub_sq_real, hx, hy]; ring

/-- Distinct unit vectors have inner product strictly below `1`. -/
theorem inner_lt_one_of_ne_of_norm_eq_one {x y : E} (hxy : x ≠ y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫_ℝ < 1 := by
  linarith [sq_pos_of_pos (norm_sub_pos_iff.2 hxy), norm_sub_sq_eq_two_mul_one_sub_inner hx hy]

/-- For distinct unit vectors `x ≠ y`, `0 < 1 - ⟪x, y⟫_ℝ`. -/
theorem one_sub_inner_pos_of_ne_of_norm_eq_one {x y : E} (hxy : x ≠ y)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : 0 < 1 - ⟪x, y⟫_ℝ :=
  sub_pos.2 (inner_lt_one_of_ne_of_norm_eq_one hxy hx hy)

/-- Discrete off-diagonal `h`-energy `∑_{i ≠ j} h ⟪x i, x j⟫_ℝ` of `x : ι → E`. -/
noncomputable def sphericalEnergy (h : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (x : ι → E) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset ι).offDiag, h ⟪x p.1, x p.2⟫_ℝ

/-- Definitional formula for `InnerProductGeometry.sphericalEnergy`. -/
theorem sphericalEnergy_def (h : ℝ → ℝ) {ι : Type*} [Fintype ι] (x : ι → E) :
    sphericalEnergy h x = ∑ p ∈ (Finset.univ : Finset ι).offDiag, h ⟪x p.1, x p.2⟫_ℝ := rfl

/-- Iterated-sum representation of `sphericalEnergy` over `i` and `j ≠ i`. -/
theorem sphericalEnergy_eq_sum_erase (h : ℝ → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → E) : sphericalEnergy h x = ∑ i : ι, ∑ j ∈ Finset.univ.erase i, h ⟪x i, x j⟫_ℝ :=
  sum_offDiag_univ_eq_sum_erase _

@[simp]
theorem sphericalEnergy_map_linearIsometry (h : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (f : E →ₗᵢ[ℝ] F) (x : ι → E) :
    sphericalEnergy h (fun i ↦ f (x i)) = sphericalEnergy h x := by simp [sphericalEnergy_def]

/-- Invariance of `sphericalEnergy` under postcomposition with a real linear isometry. -/
theorem sphericalEnergy_comp_linearIsometry (h : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (f : E →ₗᵢ[ℝ] F) (x : ι → E) : sphericalEnergy h (f ∘ x) = sphericalEnergy h x :=
  sphericalEnergy_map_linearIsometry h f x

/-- Invariance of `sphericalEnergy` under reindexing along `e : κ ≃ ι`. -/
theorem sphericalEnergy_comp_equiv (h : ℝ → ℝ) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (e : κ ≃ ι) (x : ι → E) :
    sphericalEnergy h (x ∘ e) = sphericalEnergy h x :=
  Finset.sum_equiv (Equiv.prodCongr e e) (by simp [Finset.mem_offDiag, e.injective.eq_iff])
    fun _ _ ↦ rfl

/-- For an injective family of unit vectors `x : ι → E`, `sphericalLogEnergy x` equals
`-(1 / 2) * ∑_{i ≠ j} log (1 - ⟪x i, x j⟫_ℝ) - (|ι| * (|ι| - 1) / 2) * log 2`. -/
theorem sphericalLogEnergy_eq_neg_half_sum_log_one_sub_inner {ι : Type*} [Fintype ι]
    {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) :
    sphericalLogEnergy x =
      -(1 / 2 : ℝ) * (∑ p ∈ (Finset.univ : Finset ι).offDiag, Real.log (1 - ⟪x p.1, x p.2⟫_ℝ)) -
        ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) / 2 : ℝ) * Real.log 2 := by
  rw [sphericalLogEnergy_def]
  have hterm : ∀ p ∈ (Finset.univ : Finset ι).offDiag, Real.log (1 / ‖x p.1 - x p.2‖) =
      -(1 / 2 : ℝ) * Real.log (1 - ⟪x p.1, x p.2⟫_ℝ) - (1 / 2 : ℝ) * Real.log 2 := fun p hp ↦ by
    have hpos := one_sub_inner_pos_of_ne_of_norm_eq_one
      (hinj.ne (Finset.mem_offDiag.1 hp).2.2) (hx p.1) (hx p.2)
    have hsq : Real.log (‖x p.1 - x p.2‖ ^ 2) = 2 * Real.log ‖x p.1 - x p.2‖ := by simp
    have hmul : Real.log (‖x p.1 - x p.2‖ ^ 2) =
        Real.log 2 + Real.log (1 - ⟪x p.1, x p.2⟫_ℝ) := by
      rw [norm_sub_sq_eq_two_mul_one_sub_inner (hx p.1) (hx p.2), Real.log_mul two_ne_zero hpos.ne']
    rw [one_div, Real.log_inv]; linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.offDiag_card, Finset.card_univ, ← Nat.mul_sub_one, nsmul_eq_mul]; ring

/-- Representation of `sphericalLogEnergy x` via `sphericalEnergy (fun t ↦ -Real.log (1 - t)) x`. -/
theorem sphericalLogEnergy_eq_sphericalEnergy {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) :
    sphericalLogEnergy x =
      (1 / 2 : ℝ) * sphericalEnergy (fun t ↦ -Real.log (1 - t)) x -
        ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) / 2 : ℝ) * Real.log 2 := by
  rw [sphericalLogEnergy_eq_neg_half_sum_log_one_sub_inner hx hinj, sphericalEnergy_def,
    Finset.sum_neg_distrib]; ring

end InnerProductEnergies

/-! ### 2. Regular Spherical Simplices and Orthogonal Simplex Unions -/

section RegularSimplex

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A finite family `x : ι → E` of unit vectors forms a *regular spherical simplex* if all distinct
pairs have inner product `-1 / (|ι| - 1)`. -/
def IsRegularSphericalSimplex {ι : Type*} [Fintype ι] (x : ι → E) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ = -1 / ((Fintype.card ι : ℝ) - 1)

/-- Definitional formula for `InnerProductGeometry.IsRegularSphericalSimplex`. -/
theorem isRegularSphericalSimplex_def {ι : Type*} [Fintype ι] (x : ι → E) :
    IsRegularSphericalSimplex x =
      ((∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ = -1 / ((Fintype.card ι : ℝ) - 1)) := rfl

@[simp, grind =]
theorem isRegularSphericalSimplex_iff {ι : Type*} [Fintype ι] {x : ι → E} :
    IsRegularSphericalSimplex x ↔
      (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ = -1 / ((Fintype.card ι : ℝ) - 1) := Iff.rfl

/-- Real linear isometries preserve regular spherical simplices. -/
theorem IsRegularSphericalSimplex.map_linearIsometry {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : IsRegularSphericalSimplex x) (f : E →ₗᵢ[ℝ] F) :
    IsRegularSphericalSimplex (fun i ↦ f (x i)) :=
  ⟨fun i ↦ by rw [f.norm_map, hx.1 i], fun i j hij ↦ by rw [f.inner_map_map, hx.2 i j hij]⟩

/-- Reindexing along an equivalence preserves regular spherical simplices. -/
theorem IsRegularSphericalSimplex.comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → E} (hx : IsRegularSphericalSimplex x) (e : κ ≃ ι) :
    IsRegularSphericalSimplex (x ∘ e) :=
  ⟨fun k ↦ hx.1 (e k), fun i j hk ↦ by
    rw [comp_apply, comp_apply, hx.2 (e i) (e j) (e.injective.ne hk), Fintype.card_congr e]⟩

/-- Every regular spherical simplex is injective. -/
theorem IsRegularSphericalSimplex.injective {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : IsRegularSphericalSimplex x) : Function.Injective x := by
  intro i j hij; by_contra hne
  have hcard : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card_iff.2 ⟨i, j, hne⟩
  have h1 : ⟪x i, x j⟫_ℝ = 1 := by rw [hij, real_inner_self_eq_norm_sq, hx.1 j, one_pow]
  have hneg : ⟪x i, x j⟫_ℝ < 0 := by
    rw [hx.2 i j hne]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
  linarith

/-- For `2 ≤ Fintype.card ι`, the vertices of any regular spherical simplex sum to `0`. -/
theorem IsRegularSphericalSimplex.sum_eq_zero {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : IsRegularSphericalSimplex x) (hcard : 2 ≤ Fintype.card ι) : ∑ i, x i = 0 := by
  classical
  have hm1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]
  have hrow : ∀ i : ι, ∑ j : ι, ⟪x i, x j⟫_ℝ = 0 := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq, hx.1 i, one_pow,
      Finset.sum_congr rfl fun j hj ↦ hx.2 i j (Finset.ne_of_mem_erase hj).symm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
    field_simp; ring
  refine norm_eq_zero.1 (sq_eq_zero_iff.1 ?_)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_sum, hrow i]

/-- Linear dependences among the vertices of a regular spherical simplex (`2 ≤ |ι|`) are precisely
the constant coefficient vectors. -/
theorem IsRegularSphericalSimplex.sum_smul_eq_zero_iff {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : IsRegularSphericalSimplex x) (hcard : 2 ≤ Fintype.card ι) {c : ι → ℝ} :
    ∑ i, c i • x i = 0 ↔ ∀ i j, c i = c j := by
  classical
  refine ⟨fun hsum i j ↦ ?_, fun hconst ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    have hji : j ≠ i := Ne.symm hij
    have h0 : ⟪x i - x j, ∑ k : ι, c k • x k⟫_ℝ = 0 := by rw [hsum, inner_zero_right]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)] at h0
    have hrest : ∑ k ∈ ((Finset.univ : Finset ι).erase i).erase j, ⟪x i - x j, c k • x k⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [real_inner_smul_right, inner_sub_left,
          hx.2 i k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm,
          hx.2 j k (Finset.ne_of_mem_erase hk).symm, sub_self, mul_zero]
    rw [hrest, add_zero, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
      inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx.1 i, hx.1 j,
      one_pow, hx.2 j i hji, hx.2 i j hij] at h0
    have hpos : 0 < 1 - (-1 / ((Fintype.card ι : ℝ) - 1)) := by
      rw [← hx.2 i j hij]
      exact one_sub_inner_pos_of_ne_of_norm_eq_one (hx.injective.ne hij) (hx.1 i) (hx.1 j)
    nlinarith
  · obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    rw [show ∑ i : ι, c i • x i = c i₀ • ∑ i : ι, x i by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hconst i i₀],
      hx.sum_eq_zero hcard, smul_zero]

/-- For `2 ≤ Fintype.card ι`, a regular spherical simplex spans a subspace of dimension
`Fintype.card ι - 1`. -/
theorem IsRegularSphericalSimplex.finrank_span {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : IsRegularSphericalSimplex x) (hcard : 2 ≤ Fintype.card ι) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range x)) = Fintype.card ι - 1 := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  let v : {i : ι // i ≠ i₀} → E := fun i ↦ x i
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.2 fun g hg ⟨i, hi⟩ ↦ by
    let c : ι → ℝ := fun j ↦ if hj : j ≠ i₀ then g ⟨j, hj⟩ else 0
    have hc_sum : ∑ j : ι, c j • x j = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), show c i₀ = 0 by simp [c], zero_smul,
        zero_add, show ∑ j ∈ (Finset.univ : Finset ι).erase i₀, c j • x j =
          ∑ j : {k : ι // k ≠ i₀}, g j • v j from
        Finset.sum_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.mk.inj h)
          (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, rfl⟩)
          fun j hj ↦ by simp [c, Finset.ne_of_mem_erase hj, v], hg]
    simpa [c, hi] using (hx.sum_smul_eq_zero_iff hcard).1 hc_sum i i₀
  have hspan : Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range x) := by
    refine le_antisymm (Submodule.span_mono fun _ ⟨⟨i, _⟩, h⟩ ↦ ⟨i, h⟩) (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩; by_cases hi : i = i₀
    · subst hi
      rw [eq_neg_of_add_eq_zero_left
        ((Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans (hx.sum_eq_zero hcard))]
      exact neg_mem (sum_mem fun j hj ↦
        Submodule.subset_span ⟨⟨j, Finset.ne_of_mem_erase hj⟩, rfl⟩)
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Closed-form `sphericalEnergy` of a regular spherical simplex. -/
theorem IsRegularSphericalSimplex.sphericalEnergy_eq (h : ℝ → ℝ)
    {ι : Type*} [Fintype ι] {x : ι → E} (hx : IsRegularSphericalSimplex x) :
    sphericalEnergy h x =
      (Fintype.card ι * (Fintype.card ι - 1) : ℕ) * h (-1 / ((Fintype.card ι : ℝ) - 1)) := by
  rw [sphericalEnergy_def, Finset.sum_congr rfl fun p hp ↦
    congrArg h (hx.2 p.1 p.2 (Finset.mem_offDiag.1 hp).2.2), Finset.sum_const,
    Finset.offDiag_card, Finset.card_univ, ← Nat.mul_sub_one, nsmul_eq_mul]

/-- Closed-form `sphericalLogEnergy` of a regular spherical simplex with `2 ≤ Fintype.card ι`. -/
theorem IsRegularSphericalSimplex.sphericalLogEnergy_eq {ι : Type*} [Fintype ι]
    {x : ι → E} (hx : IsRegularSphericalSimplex x) (hcard : 2 ≤ Fintype.card ι) :
    sphericalLogEnergy x =
      -((Fintype.card ι * (Fintype.card ι - 1) : ℕ) / 2 : ℝ) *
        Real.log (2 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
  have hm0 : (0 : ℝ) < Fintype.card ι := by positivity [show 0 < Fintype.card ι by omega]
  have hm1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]
  rw [sphericalLogEnergy_eq_sphericalEnergy hx.1 hx.injective, hx.sphericalEnergy_eq,
    show (1 : ℝ) - (-1 / ((Fintype.card ι : ℝ) - 1)) =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) by field_simp; ring,
    mul_div_assoc, Real.log_mul two_ne_zero (div_pos hm0 hm1).ne']
  ring

private noncomputable def stdSimplexInAmbient (m : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin m) :=
  √((m : ℝ) / ((m : ℝ) - 1)) •
    WithLp.toLp 2 fun j : Fin m ↦ (if i = j then (1 : ℝ) else 0) - 1 / (m : ℝ)

private lemma isRegularSphericalSimplex_stdSimplexInAmbient {m : ℕ} (hm : 2 ≤ m) :
    IsRegularSphericalSimplex (stdSimplexInAmbient m) := by
  have hm0 : (0 : ℝ) < m := by positivity [show 0 < m by omega]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  let raw : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦
    WithLp.toLp 2 fun j : Fin m ↦ (if i = j then (1 : ℝ) else 0) - 1 / (m : ℝ)
  have hraw : ∀ i j : Fin m, ⟪raw i, raw j⟫_ℝ = (if i = j then (1 : ℝ) else 0) - 1 / (m : ℝ) := by
    intro i j; rw [PiLp.inner_apply]
    have hmul : ∀ k : Fin m, inner ℝ ((raw i).ofLp k) ((raw j).ofLp k) =
        (if i = k then if j = k then (1 : ℝ) else 0 else 0) -
          (1 / (m : ℝ)) * (if i = k then 1 else 0) -
          (1 / (m : ℝ)) * (if j = k then 1 else 0) + 1 / (m : ℝ) ^ 2 := fun k ↦ by
      simp only [raw, RCLike.inner_apply, conj_trivial]
      by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk] <;> ring
    simp only [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; field_simp; ring
    · simp only [hij, Ne.symm hij, ↓reduceIte]; field_simp; ring
  have hinner : ∀ i j : Fin m, ⟪stdSimplexInAmbient m i, stdSimplexInAmbient m j⟫_ℝ =
      ((m : ℝ) / ((m : ℝ) - 1)) * ((if i = j then (1 : ℝ) else 0) - 1 / (m : ℝ)) := fun i j ↦ by
    change ⟪√((m : ℝ) / ((m : ℝ) - 1)) • raw i, √((m : ℝ) / ((m : ℝ) - 1)) • raw j⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, hraw, ← mul_assoc,
      Real.mul_self_sqrt (div_nonneg hm0.le hm1.le)]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsq : ‖stdSimplexInAmbient m i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner i i]; simp only [↓reduceIte]; field_simp
    nlinarith [norm_nonneg (stdSimplexInAmbient m i)]
  · rw [hinner i j, Fintype.card_fin]; simp only [hij, ↓reduceIte]; field_simp; ring

/-- In any finite-dimensional real inner product space `E` of dimension at least `m - 1` (`2 ≤ m`),
there exists a regular spherical `m`-simplex `x : Fin m → E`. -/
theorem exists_isRegularSphericalSimplex [FiniteDimensional ℝ E] {m : ℕ} (hm : 2 ≤ m)
    (hdim : m - 1 ≤ Module.finrank ℝ E) : ∃ x : Fin m → E, IsRegularSphericalSimplex x := by
  have hx₀ := isRegularSphericalSimplex_stdSimplexInAmbient hm
  let K := Submodule.span ℝ (Set.range (stdSimplexInAmbient m))
  have hfinK : Module.finrank ℝ K = m - 1 := by simpa [K] using hx₀.finrank_span (by simpa using hm)
  let xK : Fin m → K := fun i ↦ ⟨stdSimplexInAmbient m i, Submodule.subset_span ⟨i, rfl⟩⟩
  obtain ⟨g⟩ : Nonempty (K →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.2 (by rw [Fintype.card_fin, hfinK]; omega)
  let f : K →ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm.toLinearIsometry.comp g
  exact ⟨fun i ↦ f (xK i),
    (show IsRegularSphericalSimplex xK from ⟨hx₀.1, hx₀.2⟩).map_linearIsometry f⟩

/-- For `2 ≤ m`, `2 ≤ n`, and `m + n = d + 2`, `EuclideanSpace ℝ (Fin d)` contains a regular
spherical `m`-simplex and a regular spherical `n`-simplex that are mutually orthogonal. -/
theorem exists_orthogonal_pair_isRegularSphericalSimplex {m n d : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m + n = d + 2) :
    ∃ (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)),
      IsRegularSphericalSimplex x ∧ IsRegularSphericalSimplex y ∧ ∀ i j, ⟪x i, y j⟫_ℝ = 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_isRegularSphericalSimplex
    (E := EuclideanSpace ℝ (Fin (m - 1))) hm (by simp)
  obtain ⟨y₀, hy₀⟩ := exists_isRegularSphericalSimplex
    (E := EuclideanSpace ℝ (Fin (n - 1))) hn (by simp)
  let eqv : Fin (m - 1) ⊕ Fin (n - 1) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (by omega : (m - 1) + (n - 1) = d))
  let embL : EuclideanSpace ℝ (Fin (m - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eqv).toLinearIsometry.comp
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ Function.Embedding.inl)
  let embR : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eqv).toLinearIsometry.comp
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ Function.Embedding.inr)
  refine ⟨fun i ↦ embL (x₀ i), fun j ↦ embR (y₀ j), hx₀.map_linearIsometry embL,
    hy₀.map_linearIsometry embR, fun i j ↦ ?_⟩
  simp only [embL, embR, LinearIsometry.coe_comp, comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.inner_map_map]
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  have h1 : ∀ a : Fin (m - 1),
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ Function.Embedding.inr (y₀ j) (.inl a) = 0 :=
    fun _ ↦ LinearIsometry.piLpExtendByZero_apply_eq_zero (by simp) _
  have h2 : ∀ b : Fin (n - 1),
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ Function.Embedding.inl (x₀ i) (.inr b) = 0 :=
    fun _ ↦ LinearIsometry.piLpExtendByZero_apply_eq_zero (by simp) _
  simp [h1, h2]

/-- Any two regular spherical simplices `x, y : ι → E` in a finite-dimensional real inner product
space are related by an ambient linear isometric equivalence `U : E ≃ₗᵢ[ℝ] E`. -/
theorem IsRegularSphericalSimplex.exists_linearIsometryEquiv [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {x y : ι → E}
    (hx : IsRegularSphericalSimplex x) (hy : IsRegularSphericalSimplex y) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (x i) = y i :=
  TauCeti.exists_linearIsometryEquiv_of_inner_eq fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx.1 i, hy.1 i]
    · rw [hx.2 i j hij, hy.2 i j hij]

end RegularSimplex

/-! ### 3. First-Order Stationarity of Logarithmic Energy and Force Equations -/

section Stationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An injective unit-vector configuration `x : ι → E` is *stationary for the logarithmic energy*
if along every unit tangent vector `v` orthogonal to `x i`, the derivative of `sphericalLogEnergy`
along `t ↦ cos t • x i + sin t • v` vanishes at `t = 0`. -/
def IsLogEnergyStationary {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧ ∀ i : ι, ∀ v : E, ‖v‖ = 1 → ⟪x i, v⟫_ℝ = 0 →
    deriv (fun t : ℝ ↦
      sphericalLogEnergy (Function.update x i (Real.cos t • x i + Real.sin t • v))) 0 = 0

/-- Definitional formula for `InnerProductGeometry.IsLogEnergyStationary`. -/
theorem isLogEnergyStationary_def {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) :
    IsLogEnergyStationary x =
      ((∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧ ∀ i : ι, ∀ v : E, ‖v‖ = 1 → ⟪x i, v⟫_ℝ = 0 →
        deriv (fun t : ℝ ↦
          sphericalLogEnergy (Function.update x i (Real.cos t • x i + Real.sin t • v))) 0 = 0) :=
  rfl

@[simp, grind =]
theorem isLogEnergyStationary_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → E} :
    IsLogEnergyStationary x ↔
      (∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧ ∀ i : ι, ∀ v : E, ‖v‖ = 1 → ⟪x i, v⟫_ℝ = 0 →
        deriv (fun t : ℝ ↦
          sphericalLogEnergy (Function.update x i (Real.cos t • x i + Real.sin t • v))) 0 = 0 :=
  Iff.rfl

private lemma hasDerivAt_log_inv_chord_greatCircle {x_i x_j v : E}
    (hxi : ‖x_i‖ = 1) (hxj : ‖x_j‖ = 1) (hv : ‖v‖ = 1) (hxv : ⟪x_i, v⟫_ℝ = 0) (hne : x_i ≠ x_j) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 / ‖(Real.cos t • x_i + Real.sin t • v) - x_j‖))
      ((1 / 2 : ℝ) * (⟪v, x_j⟫_ℝ / (1 - ⟪x_i, x_j⟫_ℝ))) 0 := by
  let γ : ℝ → E := fun t ↦ Real.cos t • x_i + Real.sin t • v
  have hγ_norm : ∀ t, ‖γ t‖ = 1 := fun t ↦ TauCeti.norm_cos_smul_add_sin_smul
    ⟨x_i, mem_sphere_zero_iff_norm.2 hxi⟩ ⟨v, mem_sphere_zero_iff_norm.2 hv⟩ hxv t
  let g : ℝ → ℝ := fun t ↦ 2 * (1 - Real.cos t * ⟪x_i, x_j⟫_ℝ - Real.sin t * ⟪v, x_j⟫_ℝ)
  have hg_eq : ∀ t, ‖γ t - x_j‖ ^ 2 = g t := fun t ↦ by
    rw [norm_sub_sq_eq_two_mul_one_sub_inner (hγ_norm t) hxj]
    simp only [γ, inner_add_left, real_inner_smul_left, g]; ring
  have hr_pos : 0 < 1 - ⟪x_i, x_j⟫_ℝ := one_sub_inner_pos_of_ne_of_norm_eq_one hne hxi hxj
  have hg0_pos : 0 < g 0 := by
    simp only [g, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, sub_zero]; positivity
  have hg_deriv : HasDerivAt g (-2 * ⟪v, x_j⟫_ℝ) 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos t * ⟪x_i, x_j⟫_ℝ) (0 * ⟪x_i, x_j⟫_ℝ) 0 := by
      simpa using (Real.hasDerivAt_cos 0).mul_const ⟪x_i, x_j⟫_ℝ
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin t * ⟪v, x_j⟫_ℝ) (1 * ⟪v, x_j⟫_ℝ) 0 := by
      simpa using (Real.hasDerivAt_sin 0).mul_const ⟪v, x_j⟫_ℝ
    convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hc).sub hs).const_mul (2 : ℝ) using 1; ring
  have hmain : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log (g t))
      ((1 / 2 : ℝ) * (⟪v, x_j⟫_ℝ / (1 - ⟪x_i, x_j⟫_ℝ))) 0 := by
    convert (hg_deriv.log hg0_pos.ne').const_mul (-(1 / 2 : ℝ)) using 1
    simp only [g, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, sub_zero]
    have hr_ne := hr_pos.ne'; field_simp
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [hg_deriv.continuousAt.eventually (lt_mem_nhds hg0_pos)] with t _
  have hpow : Real.log (‖γ t - x_j‖ ^ 2) = 2 * Real.log ‖γ t - x_j‖ := by simp
  rw [← hg_eq t, one_div, Real.log_inv]; linarith

/-- Exact directional derivative of `sphericalLogEnergy` at `t = 0` when vertex `i` moves along the
great circle `t ↦ cos t • x i + sin t • v` (`‖v‖ = 1`, `⟪x i, v⟫_ℝ = 0`). -/
theorem hasDerivAt_sphericalLogEnergy_update_greatCircle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → E} (hx : ∀ j, ‖x j‖ = 1) (hinj : Function.Injective x) (i : ι) {v : E}
    (hv : ‖v‖ = 1) (hxv : ⟪x i, v⟫_ℝ = 0) :
    HasDerivAt
      (fun t : ℝ ↦
        sphericalLogEnergy (Function.update x i (Real.cos t • x i + Real.sin t • v)))
      (∑ j ∈ Finset.univ.erase i, ⟪v, x j⟫_ℝ / (1 - ⟪x i, x j⟫_ℝ)) 0 := by
  have hsplit : (fun t : ℝ ↦
      sphericalLogEnergy (Function.update x i (Real.cos t • x i + Real.sin t • v))) =
      fun t : ℝ ↦
        (∑ j ∈ Finset.univ.erase i,
          (Real.log (1 / ‖(Real.cos t • x i + Real.sin t • v) - x j‖) +
            Real.log (1 / ‖x j - (Real.cos t • x i + Real.sin t • v)‖))) +
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          Real.log (1 / ‖x k - x l‖) := funext fun t ↦ by
    set γ : E := Real.cos t • x i + Real.sin t • v
    rw [sphericalLogEnergy_eq_sum_erase, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrow_i : ∑ j ∈ Finset.univ.erase i,
        Real.log (1 / ‖Function.update x i γ i - Function.update x i γ j‖) =
        ∑ j ∈ Finset.univ.erase i, Real.log (1 / ‖γ - x j‖) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hrows_k : ∀ k ∈ Finset.univ.erase i,
        ∑ l ∈ Finset.univ.erase k,
          Real.log (1 / ‖Function.update x i γ k - Function.update x i γ l‖) =
        Real.log (1 / ‖x k - γ‖) +
          ∑ l ∈ (Finset.univ.erase i).erase k, Real.log (1 / ‖x k - x l‖) := fun k hk ↦ by
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hki.symm, Finset.mem_univ i⟩),
        Function.update_of_ne hki, Function.update_self, Finset.erase_right_comm]
      exact congrArg _ (Finset.sum_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))])
    rw [hrow_i, Finset.sum_congr rfl hrows_k, Finset.sum_add_distrib, ← add_assoc,
      ← Finset.sum_add_distrib]
  rw [hsplit]
  have hsum_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.univ.erase i,
        (Real.log (1 / ‖(Real.cos t • x i + Real.sin t • v) - x j‖) +
          Real.log (1 / ‖x j - (Real.cos t • x i + Real.sin t • v)‖)))
      (∑ j ∈ Finset.univ.erase i, ⟪v, x j⟫_ℝ / (1 - ⟪x i, x j⟫_ℝ)) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.univ.erase i) fun j hj ↦ ?_
    have hd1 := hasDerivAt_log_inv_chord_greatCircle (hx i) (hx j) hv hxv
      (hinj.ne (Finset.ne_of_mem_erase hj).symm)
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ Real.log (1 / ‖x j - (Real.cos t • x i + Real.sin t • v)‖))
        (1 / 2 * (⟪v, x j⟫_ℝ / (1 - ⟪x i, x j⟫_ℝ))) 0 := by
      simpa only [norm_sub_rev] using hd1
    convert hd1.add hd2 using 1; ring
  exact hsum_deriv.add_const _

/-- Value of `deriv` at `t = 0` for great-circle variation of `sphericalLogEnergy` at `i`. -/
theorem deriv_sphericalLogEnergy_update_greatCircle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → E} (hx : ∀ j, ‖x j‖ = 1) (hinj : Function.Injective x) (i : ι) {v : E}
    (hv : ‖v‖ = 1) (hxv : ⟪x i, v⟫_ℝ = 0) :
    deriv (fun t : ℝ ↦
        sphericalLogEnergy (Function.update x i (Real.cos t • x i + Real.sin t • v))) 0 =
      ∑ j ∈ Finset.univ.erase i, ⟪v, x j⟫_ℝ / (1 - ⟪x i, x j⟫_ℝ) :=
  (hasDerivAt_sphericalLogEnergy_update_greatCircle hx hinj i hv hxv).deriv

/-- Great-circle stationarity of `sphericalLogEnergy` is equivalent to the vector force equations
`∑_{j ≠ i} (1 / (1 - ⟪x i, x j⟫_ℝ)) • (x i - x j) = (|ι| - 1) • x i` for all `i : ι`. -/
theorem isLogEnergyStationary_iff_force_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → E}
    (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) :
    IsLogEnergyStationary x ↔
      ∀ i : ι, ∑ j ∈ Finset.univ.erase i, (1 / (1 - ⟪x i, x j⟫_ℝ)) • (x i - x j) =
        ((Fintype.card ι : ℝ) - 1) • x i := by
  have hinner_diff : ∀ (i : ι) {v : E}, ⟪x i, v⟫_ℝ = 0 →
      ⟪(∑ j ∈ Finset.univ.erase i, (1 / (1 - ⟪x i, x j⟫_ℝ)) • (x i - x j)) -
          ((Fintype.card ι : ℝ) - 1) • x i, v⟫_ℝ =
        -(∑ j ∈ Finset.univ.erase i, ⟪v, x j⟫_ℝ / (1 - ⟪x i, x j⟫_ℝ)) := fun i {v} hxv ↦ by
    rw [inner_sub_left, real_inner_smul_left, hxv, mul_zero, sub_zero, sum_inner,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_left, hxv, zero_sub, real_inner_comm (x j) v]; ring
  refine ⟨fun hstat i ↦ ?_, fun hforce ↦ ⟨hx, hinj, fun i v hv hxv ↦ ?_⟩⟩
  · set w : E := (∑ j ∈ Finset.univ.erase i, (1 / (1 - ⟪x i, x j⟫_ℝ)) • (x i - x j)) -
        ((Fintype.card ι : ℝ) - 1) • x i
    suffices hw : w = 0 from sub_eq_zero.1 hw
    by_contra hw_ne
    have hxi_w : ⟪x i, w⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hx i, one_pow, mul_one]
      have h1 : ∀ j ∈ Finset.univ.erase i,
          ⟪x i, (1 / (1 - ⟪x i, x j⟫_ℝ)) • (x i - x j)⟫_ℝ = 1 := fun j hj ↦ by
        have hpos := one_sub_inner_pos_of_ne_of_norm_eq_one
          (hinj.ne (Finset.ne_of_mem_erase hj).symm) (hx i) (hx j)
        rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hx i, one_pow,
          one_div, inv_mul_cancel₀ hpos.ne']
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩),
        Nat.cast_one, sub_self]
    have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    let v : E := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, hwnorm_pos.ne']
    have hxv : ⟪x i, v⟫_ℝ = 0 := by simp [v, real_inner_smul_right, hxi_w]
    have hd0 := hstat.2.2 i v hv_norm hxv
    rw [deriv_sphericalLogEnergy_update_greatCircle hx hinj i hv_norm hxv] at hd0
    have hpair := hinner_diff i hxv; rw [hd0, neg_zero] at hpair
    have hpos_inner : ⟪w, v⟫_ℝ = ‖w‖ := by
      simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hwnorm_pos.ne']
    linarith
  · rw [deriv_sphericalLogEnergy_update_greatCircle hx hinj i hv hxv]
    have hpair := hinner_diff i hxv; rw [hforce i, sub_self, inner_zero_left] at hpair; linarith

/-- Any local minimum of `sphericalLogEnergy` on `{y : ι → E | ∀ i, ‖y i‖ = 1}` at an injective
unit-vector configuration `x` is stationary (`IsLogEnergyStationary x`). -/
theorem IsLogEnergyStationary.of_isLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → E}
    (hmin : IsLocalMinOn sphericalLogEnergy {y : ι → E | ∀ i, ‖y i‖ = 1} x)
    (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) : IsLogEnergyStationary x := by
  refine ⟨hx, hinj, fun i v hv hxv ↦ ?_⟩
  let Φ : ℝ → (ι → E) := fun t ↦ Function.update x i (Real.cos t • x i + Real.sin t • v)
  have hΦ0 : Φ 0 = x := by simp [Φ]
  have hΦ_mem : ∀ t : ℝ, Φ t ∈ {y : ι → E | ∀ j, ‖y j‖ = 1} := fun t j ↦ by
    by_cases hj : j = i
    · subst hj
      simpa [Φ] using TauCeti.norm_cos_smul_add_sin_smul
        ⟨x j, mem_sphere_zero_iff_norm.2 (hx j)⟩ ⟨v, mem_sphere_zero_iff_norm.2 hv⟩ hxv t
    · simp [Φ, hj, hx j]
  have hΦ_cont : Continuous Φ := continuous_pi fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rw [show (fun t ↦ Φ t j) = fun t ↦ Real.cos t • x j + Real.sin t • v by ext t; simp [Φ]]
      fun_prop
    · rw [show (fun t ↦ Φ t j) = fun _ ↦ x j by ext t; simp [Φ, hj]]; exact continuous_const
  have htend : Tendsto Φ (𝓝 0) (𝓝[{y : ι → E | ∀ j, ‖y j‖ = 1}] x) := by
    rw [← hΦ0]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Φ hΦ_cont.continuousAt
      (Eventually.of_forall hΦ_mem)
  have hloc : IsLocalMin (fun t ↦ sphericalLogEnergy (Φ t)) 0 := by
    change ∀ᶠ t in 𝓝 0, sphericalLogEnergy (Φ 0) ≤ sphericalLogEnergy (Φ t)
    rw [hΦ0]; exact htend.eventually hmin
  exact hloc.deriv_eq_zero

/-- Every regular spherical simplex of cardinality `2 ≤ Fintype.card ι` is stationary for the
logarithmic energy. -/
theorem IsRegularSphericalSimplex.isLogEnergyStationary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → E} (hx : IsRegularSphericalSimplex x) (hcard : 2 ≤ Fintype.card ι) :
    IsLogEnergyStationary x := by
  rw [isLogEnergyStationary_iff_force_eq hx.1 hx.injective]; intro i
  have hm0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity [show 0 < Fintype.card ι by omega]
  have hm1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]
  have hsub : (1 : ℝ) - (-1 / ((Fintype.card ι : ℝ) - 1)) =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) := by field_simp; ring
  have hwt : ∀ j ∈ Finset.univ.erase i,
      (1 / (1 - ⟪x i, x j⟫_ℝ)) • (x i - x j) =
        (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) • (x i - x j) := fun j hj ↦ by
    rw [hx.2 i j (Finset.ne_of_mem_erase hj).symm, hsub, one_div_div]
  have herase : ∑ j ∈ Finset.univ.erase i, x j = -x i :=
    eq_neg_of_add_eq_zero_right
      ((Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans (hx.sum_eq_zero hcard))
  rw [Finset.sum_congr rfl hwt, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one, herase, sub_neg_eq_add,
    show ((Fintype.card ι : ℝ) - 1) • x i + x i = (Fintype.card ι : ℝ) • x i by
      rw [sub_smul, one_smul, sub_add_cancel], smul_smul, div_mul_cancel₀ _ hm0]

/-- For `2 ≤ Fintype.card ι`, every logarithmic-energy stationary configuration has centroid `0`. -/
theorem IsLogEnergyStationary.sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → E}
    (hx : IsLogEnergyStationary x) (hcard : 2 ≤ Fintype.card ι) : ∑ i, x i = 0 := by
  have hforce := (isLogEnergyStationary_iff_force_eq hx.1 hx.2.1).1 hx
  let f : ι × ι → E := fun p ↦ (1 / (1 - ⟪x p.1, x p.2⟫_ℝ)) • (x p.1 - x p.2)
  have hsum_force : ∑ p ∈ (Finset.univ : Finset ι).offDiag, f p =
      ((Fintype.card ι : ℝ) - 1) • ∑ i : ι, x i := by
    rw [sum_offDiag_univ_eq_sum_erase, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hforce i
  have hswap : ∑ p ∈ (Finset.univ : Finset ι).offDiag, f p =
      -(∑ p ∈ (Finset.univ : Finset ι).offDiag, f p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_equiv (Equiv.prodComm ι ι) (by simp [Finset.mem_offDiag, ne_comm])
      fun p _ ↦ ?_
    simp only [f, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      real_inner_comm (x p.2) (x p.1), ← smul_neg, neg_sub]
  have h2 : (2 : ℝ) • ∑ p ∈ (Finset.univ : Finset ι).offDiag, f p = 0 := by
    rw [two_smul]; nth_rw 1 [hswap]; exact neg_add_cancel _
  rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero] at hsum_force
  have hm1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]
  exact (smul_eq_zero.1 hsum_force.symm).resolve_left hm1

/-- For any stationary configuration of `2 ≤ Fintype.card ι` points,
`∑ j, (1 - ⟪x i, x j⟫_ℝ) = Fintype.card ι`. -/
theorem IsLogEnergyStationary.sum_one_sub_inner_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → E} (hx : IsLogEnergyStationary x) (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    ∑ j : ι, (1 - ⟪x i, x j⟫_ℝ) = Fintype.card ι := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← inner_sum, hx.sum_eq_zero hcard, inner_zero_right, sub_zero]

/-- If vertex `i` of a stationary configuration (`2 ≤ |ι|`) is equidistant to all other vertices
(`∀ j ≠ i, ⟪x i, x j⟫_ℝ = c`), then `c = -1 / ((Fintype.card ι : ℝ) - 1)`. -/
theorem IsLogEnergyStationary.sum_eq_of_equidistant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → E} (hx : IsLogEnergyStationary x) (hcard : 2 ≤ Fintype.card ι)
    {i : ι} {c : ℝ} (hc : ∀ j, j ≠ i → ⟪x i, x j⟫_ℝ = c) :
    c = -1 / ((Fintype.card ι : ℝ) - 1) := by
  have h0 : ∑ j : ι, ⟪x i, x j⟫_ℝ = 0 := by
    rw [← inner_sum, hx.sum_eq_zero hcard, inner_zero_right]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq, hx.1 i, one_pow,
    Finset.sum_congr rfl fun j hj ↦ hc j (Finset.ne_of_mem_erase hj), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one] at h0
  have hm1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]
  field_simp; linarith

/-- Symmetric force-weight matrix `b_{ij}` associated to `x : ι → E`: `1 / (1 - ⟪x i, x j⟫_ℝ)` off
the diagonal and `(|ι| - 1) - ∑_{k ≠ i} 1 / (1 - ⟪x i, x k⟫_ℝ)` on the diagonal. -/
noncomputable def logEnergyForceMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → E) (i j : ι) : ℝ :=
  if i = j then (Fintype.card ι : ℝ) - 1 - ∑ k ∈ Finset.univ.erase i, 1 / (1 - ⟪x i, x k⟫_ℝ)
  else 1 / (1 - ⟪x i, x j⟫_ℝ)

/-- Definitional formula for `InnerProductGeometry.logEnergyForceMatrix`. -/
theorem logEnergyForceMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → E) (i j : ι) :
    logEnergyForceMatrix x i j =
      if i = j then (Fintype.card ι : ℝ) - 1 - ∑ k ∈ Finset.univ.erase i, 1 / (1 - ⟪x i, x k⟫_ℝ)
      else 1 / (1 - ⟪x i, x j⟫_ℝ) := rfl

@[simp, grind =]
theorem logEnergyForceMatrix_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) (i : ι) :
    logEnergyForceMatrix x i i =
      (Fintype.card ι : ℝ) - 1 - ∑ k ∈ Finset.univ.erase i, 1 / (1 - ⟪x i, x k⟫_ℝ) := by
  simp [logEnergyForceMatrix_def]

theorem logEnergyForceMatrix_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → E) {i j : ι} (hij : i ≠ j) :
    logEnergyForceMatrix x i j = 1 / (1 - ⟪x i, x j⟫_ℝ) := by simp [logEnergyForceMatrix_def, hij]

/-- Symmetry `b_{ij} = b_{ji}` of `logEnergyForceMatrix`. -/
theorem logEnergyForceMatrix_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → E) (i j : ι) : logEnergyForceMatrix x i j = logEnergyForceMatrix x j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [logEnergyForceMatrix_of_ne x hij, logEnergyForceMatrix_of_ne x (Ne.symm hij),
      real_inner_comm (x i) (x j)]

/-- Each row of `logEnergyForceMatrix x` sums to `(Fintype.card ι : ℝ) - 1`. -/
@[simp, grind =]
theorem sum_logEnergyForceMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) (i : ι) :
    ∑ j : ι, logEnergyForceMatrix x i j = (Fintype.card ι : ℝ) - 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), logEnergyForceMatrix_diag,
    Finset.sum_congr rfl fun j hj ↦ logEnergyForceMatrix_of_ne x (Finset.ne_of_mem_erase hj).symm]
  ring

/-- Stationarity of an injective unit-vector configuration `x` is equivalent to
`∀ i, ∑ j, logEnergyForceMatrix x i j • x j = 0`. -/
theorem isLogEnergyStationary_iff_sum_logEnergyForceMatrix_smul_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → E}
    (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) :
    IsLogEnergyStationary x ↔ ∀ i : ι, ∑ j : ι, logEnergyForceMatrix x i j • x j = 0 := by
  rw [isLogEnergyStationary_iff_force_eq hx hinj]
  refine forall_congr' fun i ↦ ?_
  have hcongr : ∀ j ∈ Finset.univ.erase i,
      logEnergyForceMatrix x i j • x j = (1 / (1 - ⟪x i, x j⟫_ℝ)) • x j :=
    fun j hj ↦ by rw [logEnergyForceMatrix_of_ne x (Finset.ne_of_mem_erase hj).symm]
  have hrew :
      ((Fintype.card ι : ℝ) - 1 - ∑ k ∈ Finset.univ.erase i, 1 / (1 - ⟪x i, x k⟫_ℝ)) • x i +
        ∑ j ∈ Finset.univ.erase i, (1 / (1 - ⟪x i, x j⟫_ℝ)) • x j =
      ((Fintype.card ι : ℝ) - 1) • x i -
        ∑ j ∈ Finset.univ.erase i, (1 / (1 - ⟪x i, x j⟫_ℝ)) • (x i - x j) := by
    rw [sub_smul, Finset.sum_smul]; simp only [smul_sub, Finset.sum_sub_distrib]; abel
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), logEnergyForceMatrix_diag,
    Finset.sum_congr rfl hcongr, hrew, sub_eq_zero, eq_comm]

/-- For a stationary configuration `x`, every row of `logEnergyForceMatrix x` annihilates `x`. -/
theorem IsLogEnergyStationary.sum_logEnergyForceMatrix_smul_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → E} (hx : IsLogEnergyStationary x) (i : ι) :
    ∑ j : ι, logEnergyForceMatrix x i j • x j = 0 :=
  (isLogEnergyStationary_iff_sum_logEnergyForceMatrix_smul_eq_zero hx.1 hx.2.1).1 hx i

end Stationarity

/-! ### 4. Rankin's Bound and Kuperberg's Orthogonal Subspace Decomposition -/

section RankinKuperberg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The *strict-obtuse graph* on `ι` associated to `x : ι → E`, joining `i ≠ j` whenever
`⟪x i, x j⟫_ℝ < 0`. -/
def nonOrthoGraph {ι : Type*} (x : ι → E) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ⟪x i, x j⟫_ℝ < 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `InnerProductGeometry.nonOrthoGraph`. -/
theorem nonOrthoGraph_def {ι : Type*} (x : ι → E) (i j : ι) :
    (nonOrthoGraph x).Adj i j = (i ≠ j ∧ ⟪x i, x j⟫_ℝ < 0) := rfl

@[simp, grind =]
theorem nonOrthoGraph_adj {ι : Type*} {x : ι → E} {i j : ι} :
    (nonOrthoGraph x).Adj i j ↔ i ≠ j ∧ ⟪x i, x j⟫_ℝ < 0 := Iff.rfl

/-- Any family of unit vectors with nonpositive pairwise inner products is injective. -/
theorem injective_of_norm_eq_one_of_inner_nonpos {ι : Type*} {x : ι → E}
    (hx : ∀ i, ‖x i‖ = 1) (hnonpos : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0) : Function.Injective x := by
  intro i j hij; by_contra hne
  have h1 : ⟪x i, x j⟫_ℝ = 1 := by rw [hij, real_inner_self_eq_norm_sq, hx j, one_pow]
  linarith [hnonpos i j hne]

/-- Under nonpositive pairwise inner products, distinct connected components of `nonOrthoGraph x`
span mutually orthogonal subspaces. -/
theorem inner_eq_zero_of_mem_span_connectedComponent_ne {ι : Type*} {x : ι → E}
    (hnonpos : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0)
    {C₁ C₂ : (nonOrthoGraph x).ConnectedComponent} (hC : C₁ ≠ C₂)
    {u : E} (hu : u ∈ Submodule.span ℝ (x '' C₁.supp))
    {v : E} (hv : v ∈ Submodule.span ℝ (x '' C₂.supp)) : ⟪u, v⟫_ℝ = 0 := by
  have horth : ∀ a ∈ x '' C₁.supp, ∀ b ∈ x '' C₂.supp, ⟪a, b⟫_ℝ = 0 := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h ↦ hC (SimpleGraph.ConnectedComponent.eq_of_common_vertex hi (h ▸ hj))
    have hnot_adj : ¬ (nonOrthoGraph x).Adj i j := fun hadj ↦
      hC (SimpleGraph.ConnectedComponent.eq_of_common_vertex
        (C₁.mem_supp_of_adj_mem_supp hi hadj) hj)
    rw [nonOrthoGraph_adj, not_and, not_lt] at hnot_adj
    exact le_antisymm (hnonpos i j hij) (hnot_adj hij)
  have hB : ∀ a ∈ x '' C₁.supp, ⟪a, v⟫_ℝ = 0 := fun a ha ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.1
      ((Submodule.span_le.2 fun b hb ↦
        Submodule.mem_orthogonal_singleton_iff_inner_right.2 (horth a ha b hb)) hv)
  have hA : Submodule.span ℝ (x '' C₁.supp) ≤ (ℝ ∙ v)ᗮ := Submodule.span_le.2 fun a ha ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rw [real_inner_comm]; exact hB a ha)
  rw [← real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hA hu)

private lemma eq_zero_of_nonneg_of_sum_smul_eq_zero_of_walk {ι : Type*} [Fintype ι] {x : ι → E}
    (hnonpos : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hsum : ∑ i, d i • x i = 0) {S : Set ι} {u v : S} (p : ((nonOrthoGraph x).induce S).Walk u v)
    (hu : d u = 0) : d v = 0 := by
  classical
  induction p with
  | nil => exact hu
  | @cons a b _ hadj p ih =>
    apply ih
    have hab : (nonOrthoGraph x).Adj a b := hadj
    have h0 : ∑ j : ι, ⟪x a, d j • x j⟫_ℝ = 0 := by rw [← inner_sum, hsum, inner_zero_right]
    have hterm : ∀ j ∈ (Finset.univ : Finset ι), ⟪x a, d j • x j⟫_ℝ ≤ 0 := fun j _ ↦ by
      rw [real_inner_smul_right]
      by_cases hj : (a : ι) = j
      · subst hj; rw [hu, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hd j) (hnonpos a j hj)
    have hall := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 h0 b (Finset.mem_univ _)
    rw [real_inner_smul_right, mul_eq_zero] at hall
    exact hall.resolve_right hab.2.ne

/-- Any nonzero linear dependence `∑ i, c i • x i = 0` supported on a preconnected vertex subset `S`
of `nonOrthoGraph x` (under nonpositive off-diagonal inner products) has strict constant sign on
`S`. -/
theorem strict_sign_of_sum_smul_eq_zero_of_preconnected_nonOrthoGraph {ι : Type*} [Fintype ι]
    {x : ι → E} (hnonpos : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0)
    {S : Set ι} (hS : ((nonOrthoGraph x).induce S).Preconnected) {c : ι → ℝ}
    (hsupp : ∀ i, i ∉ S → c i = 0) (hsum : ∑ i, c i • x i = 0) (hne : ∃ i ∈ S, c i ≠ 0) :
    (∀ i ∈ S, 0 < c i) ∨ (∀ i ∈ S, c i < 0) := by
  classical
  let cp : ι → ℝ := fun i ↦ if i ∈ S then max (c i) 0 else 0
  let cm : ι → ℝ := fun i ↦ if i ∈ S then max (-c i) 0 else 0
  have hcp_nn : ∀ i, 0 ≤ cp i := fun i ↦ by simp only [cp]; split_ifs <;> positivity
  have hcm_nn : ∀ i, 0 ≤ cm i := fun i ↦ by simp only [cm]; split_ifs <;> positivity
  have hdecomp : ∀ i, c i = cp i - cm i := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [cp, cm, hi, ↓reduceIte]
      rcases le_total 0 (c i) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    · simp [cp, cm, hi, hsupp i hi]
  have hp_eq_m : ∑ i, cp i • x i = ∑ i, cm i • x i := by
    have hsub : ∑ i, (cp i - cm i) • x i = 0 := by simpa only [← hdecomp] using hsum
    simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hsub
  have hnorm_le : ‖∑ i, cp i • x i‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]; nth_rw 2 [hp_eq_m]; rw [sum_inner]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    by_cases hij : i = j
    · subst hij
      have h0 : cp i * cm i = 0 := by
        by_cases hi : i ∈ S
        · simp only [cp, cm, hi, ↓reduceIte]
          rcases le_total 0 (c i) with h | h
          · rw [max_eq_right (neg_nonpos.2 h), mul_zero]
          · rw [max_eq_right h, zero_mul]
        · simp [cp, cm, hi]
      rw [h0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hcp_nn i) (hcm_nn j)) (hnonpos i j hij)
  have hcp_sum : ∑ i, cp i • x i = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnorm_le (sq_nonneg _)))
  have hpos_all : ∀ {d : ι → ℝ}, (∀ i, 0 ≤ d i) → ∑ i, d i • x i = 0 →
      ∀ {i₀}, i₀ ∈ S → 0 < d i₀ → ∀ j ∈ S, 0 < d j := fun {d} hd hd_sum {i₀} hi₀ hdi₀ j hj ↦
    lt_of_le_of_ne (hd j) fun h0 ↦ by
      obtain ⟨p⟩ := hS ⟨j, hj⟩ ⟨i₀, hi₀⟩
      linarith [eq_zero_of_nonneg_of_sum_smul_eq_zero_of_walk hnonpos hd hd_sum p h0.symm]
  obtain ⟨i₀, hi₀S, hci₀⟩ := hne
  rcases lt_or_gt_of_ne hci₀ with hneg | hpos
  · refine Or.inr fun j hjS ↦ ?_
    have hcm_pos := hpos_all hcm_nn (hp_eq_m ▸ hcp_sum) hi₀S (by simp [cm, hi₀S, neg_pos.2 hneg])
      j hjS
    by_contra hle; push Not at hle; simp [cm, hjS, max_eq_right (neg_nonpos.2 hle)] at hcm_pos
  · refine Or.inl fun j hjS ↦ ?_
    have hcp_pos := hpos_all hcp_nn hcp_sum hi₀S (by simp [cp, hi₀S, hpos]) j hjS
    by_contra hle; push Not at hle; simp [cp, hjS, max_eq_right hle] at hcp_pos

/-- Every preconnected finite subset `S` of `nonOrthoGraph x` has cardinality at most
`Module.finrank ℝ (Submodule.span ℝ (x '' S)) + 1`. -/
theorem card_le_finrank_span_add_one_of_preconnected_nonOrthoGraph {ι : Type*} [Finite ι]
    {x : ι → E} (hnonpos : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0) {S : Finset ι}
    (hS : ((nonOrthoGraph x).induce (S : Set ι)).Preconnected) :
    S.card ≤ Module.finrank ℝ (Submodule.span ℝ (x '' (S : Set ι))) + 1 := by
  classical
  cases nonempty_fintype ι
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  let T := S.erase i₀
  let v : T → E := fun j ↦ x j.val
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.2 fun g hg ⟨j, hj⟩ ↦ by
    by_contra hgj
    let c : ι → ℝ := fun k ↦ if hk : k ∈ T then g ⟨k, hk⟩ else 0
    have hsupp : ∀ k, k ∉ (S : Set ι) → c k = 0 := fun k hk ↦ by
      simp [c, show k ∉ T from fun h ↦ hk (Finset.erase_subset i₀ S h)]
    have hout : ∑ k ∈ Finset.univ.filter (· ∉ T), c k • x k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [c, (Finset.mem_filter.1 hk).2]
    have hin : ∑ k ∈ Finset.univ.filter (· ∈ T), c k • x k = ∑ u : T, g u • v u :=
      Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.1 hk).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun ⟨k, hk⟩ _ ↦ ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩)
        fun k hk ↦ by simp [c, (Finset.mem_filter.1 hk).2, v]
    have hsum : ∑ k : ι, c k • x k = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T), hout, add_zero, hin, hg]
    have hne : ∃ k ∈ (S : Set ι), c k ≠ 0 :=
      ⟨j, Finset.erase_subset i₀ S hj, by simpa [c, hj] using hgj⟩
    have hci₀ : c i₀ = 0 := by simp [c, T]
    rcases strict_sign_of_sum_smul_eq_zero_of_preconnected_nonOrthoGraph hnonpos hS hsupp hsum hne
        with hpos | hneg <;> [linarith [hpos i₀ hi₀]; linarith [hneg i₀ hi₀]]
  have : FiniteDimensional ℝ (Submodule.span ℝ (x '' (S : Set ι))) :=
    FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image x)
  have hle : T.card ≤ Module.finrank ℝ (Submodule.span ℝ (x '' (S : Set ι))) := by
    rw [← Fintype.card_coe T, ← finrank_span_eq_card hli]
    exact Submodule.finrank_mono
      (Submodule.span_mono fun _ ⟨⟨j, hj⟩, h⟩ ↦ ⟨j, Finset.erase_subset i₀ S hj, h⟩)
  have hcardT : T.card = S.card - 1 := Finset.card_erase_of_mem hi₀
  omega

/-- Every connected component `C` of `nonOrthoGraph x` satisfies
`C.supp.ncard ≤ Module.finrank ℝ (Submodule.span ℝ (x '' C.supp)) + 1`. -/
theorem ncard_supp_le_finrank_span_add_one_of_inner_nonpos {ι : Type*} [Finite ι] {x : ι → E}
    (hnonpos : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0) (C : (nonOrthoGraph x).ConnectedComponent) :
    C.supp.ncard ≤ Module.finrank ℝ (Submodule.span ℝ (x '' C.supp)) + 1 := by
  classical
  cases nonempty_fintype ι
  let S := C.supp.toFinset
  have hcoe : (S : Set ι) = C.supp := Set.coe_toFinset C.supp
  rw [← hcoe, Set.ncard_coe_finset]
  exact card_le_finrank_span_add_one_of_preconnected_nonOrthoGraph hnonpos
    (by rw [hcoe]; exact C.connected_toSimpleGraph.preconnected)

private lemma finrank_sup_of_pairwise_orthogonal {α : Type*} (s : Finset α)
    (L : α → Submodule ℝ E) (hfd : ∀ a ∈ s, FiniteDimensional ℝ (L a))
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ u ∈ L a, ∀ v ∈ L b, ⟪u, v⟫_ℝ = 0) :
    FiniteDimensional ℝ ↥(s.sup L) ∧
      Module.finrank ℝ ↥(s.sup L) = ∑ a ∈ s, Module.finrank ℝ (L a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sum_empty]; exact ⟨inferInstance, finrank_bot ℝ E⟩
  | @insert a₀ s ha₀ ih =>
    obtain ⟨hfdM, hfinM⟩ := ih (fun b hb ↦ hfd b (Finset.mem_insert_of_mem hb)) fun a ha b hb hab ↦
      horth a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
    have : FiniteDimensional ℝ (L a₀) := hfd a₀ (Finset.mem_insert_self a₀ s)
    have hinf : L a₀ ⊓ s.sup L = ⊥ := eq_bot_iff.2 fun w ⟨hw₀, hwM⟩ ↦ by
      have hM_le : s.sup L ≤ (L a₀)ᗮ := Finset.sup_le fun b hb v hv ↦
        ((L a₀).mem_orthogonal v).2 fun u hu ↦
          horth a₀ (Finset.mem_insert_self a₀ s) b (Finset.mem_insert_of_mem hb)
            (fun h ↦ ha₀ (h ▸ hb)) u hu v hv
      exact (Submodule.mem_bot ℝ).2
        (inner_self_eq_zero.1 (((L a₀).mem_orthogonal w).1 (hM_le hwM) w hw₀))
    rw [Finset.sup_insert, Finset.sum_insert ha₀]; refine ⟨inferInstance, ?_⟩
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (L a₀) (s.sup L)
    rwa [hinf, finrank_bot, add_zero, hfinM] at hadd

private lemma connectedComponent_span_props {ι : Type*} [Finite ι] {x : ι → E}
    [Fintype (nonOrthoGraph x).ConnectedComponent]
    (hx : ∀ i, ‖x i‖ = 1) (hnonpos : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0) :
    (∀ C : (nonOrthoGraph x).ConnectedComponent,
      1 ≤ Module.finrank ℝ (Submodule.span ℝ (x '' C.supp))) ∧
    (Finset.univ : Finset (nonOrthoGraph x).ConnectedComponent).sup
      (fun C ↦ Submodule.span ℝ (x '' C.supp)) = Submodule.span ℝ (Set.range x) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range x)) =
      ∑ C : (nonOrthoGraph x).ConnectedComponent,
        Module.finrank ℝ (Submodule.span ℝ (x '' C.supp)) := by
  let L : (nonOrthoGraph x).ConnectedComponent → Submodule ℝ E :=
    fun C ↦ Submodule.span ℝ (x '' C.supp)
  have hpos : ∀ C, 1 ≤ Module.finrank ℝ (L C) := fun C ↦ by
    obtain ⟨i₀, hi₀⟩ := C.nonempty_supp
    have : FiniteDimensional ℝ (L C) :=
      FiniteDimensional.span_of_finite ℝ ((Set.toFinite C.supp).image x)
    rw [← finrank_span_singleton (K := ℝ) (norm_ne_zero_iff.1 (by rw [hx i₀]; exact one_ne_zero))]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨i₀, hi₀, rfl⟩))
  have hsup : (Finset.univ : Finset (nonOrthoGraph x).ConnectedComponent).sup L =
      Submodule.span ℝ (Set.range x) := by
    refine le_antisymm (Finset.sup_le fun C _ ↦ Submodule.span_mono (Set.image_subset_range x _))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact Finset.le_sup (f := L) (Finset.mem_univ ((nonOrthoGraph x).connectedComponentMk i))
      (Submodule.subset_span ⟨i, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 rfl, rfl⟩)
  refine ⟨hpos, hsup, ?_⟩
  rw [← hsup]
  exact (finrank_sup_of_pairwise_orthogonal Finset.univ L
    (fun C _ ↦ FiniteDimensional.span_of_finite ℝ ((Set.toFinite C.supp).image x))
    fun _ _ _ _ hC u hu v hv ↦ inner_eq_zero_of_mem_span_connectedComponent_ne hnonpos hC hu hv).2

/-- **Rankin's spherical packing bound**: any finite family `x : ι → E` of unit vectors in a real
inner product space with nonpositive pairwise inner products (`⟪x i, x j⟫_ℝ ≤ 0` for `i ≠ j`)
satisfies `Fintype.card ι ≤ 2 * Module.finrank ℝ (Submodule.span ℝ (Set.range x))`. -/
theorem card_le_two_mul_finrank_of_inner_nonpos {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : ∀ i, ‖x i‖ = 1) (hnonpos : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0) :
    Fintype.card ι ≤ 2 * Module.finrank ℝ (Submodule.span ℝ (Set.range x)) := by
  classical
  obtain ⟨hpos, _, hfin⟩ := connectedComponent_span_props hx hnonpos
  have hcard : Fintype.card ι = ∑ C : (nonOrthoGraph x).ConnectedComponent, C.supp.ncard := by
    simpa [Nat.card_eq_fintype_card] using
      ((nonOrthoGraph x).sum_connectedComponent_ncard_supp).symm
  rw [hcard, hfin, Finset.mul_sum]
  exact Finset.sum_le_sum fun C _ ↦ by
    have := hpos C; have := ncard_supp_le_finrank_span_add_one_of_inner_nonpos hnonpos C; omega

/-- **Kuperberg's orthogonal subspace decomposition**: if `x : ι → E` is a spanning family of
`d + k` (`1 ≤ k`) unit vectors in a `d`-dimensional real inner product space `E` with nonpositive
pairwise inner products, then `ι` partitions into `k` pairwise disjoint subsets
`P : Fin k → Finset ι` whose linear spans `L a = span ℝ (x '' P a)` are pairwise orthogonal, sum to
`⊤`, and satisfy `(P a).card = finrank ℝ (L a) + 1` and `1 ≤ finrank ℝ (L a)` for every `a`. -/
theorem exists_orthogonal_subspace_decomp_of_inner_nonpos [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {x : ι → E} (hx : ∀ i, ‖x i‖ = 1)
    (hnonpos : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0) (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card ι = Module.finrank ℝ E + k) :
    ∃ P : Fin k → Finset ι,
      (∀ i : ι, ∃ a : Fin k, i ∈ P a) ∧ Pairwise (Disjoint on P) ∧
      (∀ a b : Fin k, a ≠ b → ∀ u ∈ Submodule.span ℝ (x '' (P a : Set ι)),
        ∀ v ∈ Submodule.span ℝ (x '' (P b : Set ι)), ⟪u, v⟫_ℝ = 0) ∧
      (⨆ a : Fin k, Submodule.span ℝ (x '' (P a : Set ι))) = ⊤ ∧
      ∀ a : Fin k, (P a).card = Module.finrank ℝ (Submodule.span ℝ (x '' (P a : Set ι))) + 1 ∧
        1 ≤ Module.finrank ℝ (Submodule.span ℝ (x '' (P a : Set ι))) := by
  classical
  obtain ⟨hC_pos, hsup_all, hsum_finrank⟩ := connectedComponent_span_props hx hnonpos
  rw [hspan] at hsup_all; rw [hspan, finrank_top] at hsum_finrank
  let G := nonOrthoGraph x
  let S : G.ConnectedComponent → Finset ι := fun C ↦ C.supp.toFinset
  let L : G.ConnectedComponent → Submodule ℝ E := fun C ↦ Submodule.span ℝ (x '' C.supp)
  have hS_disj : ∀ {C₁ C₂ : G.ConnectedComponent}, C₁ ≠ C₂ → Disjoint (S C₁) (S C₂) :=
    fun hC ↦ Set.disjoint_toFinset.2 (G.pairwise_disjoint_supp_connectedComponent hC)
  have hC_low : ∀ C : G.ConnectedComponent, Module.finrank ℝ (L C) ≤ (S C).card := fun C ↦ by
    change Module.finrank ℝ (Submodule.span ℝ (x '' C.supp)) ≤ _
    rw [show x '' C.supp = (S C).image x by rw [Finset.coe_image, Set.coe_toFinset]]
    exact (finrank_span_finset_le_card ((S C).image x)).trans Finset.card_image_le
  have hC_high : ∀ C : G.ConnectedComponent, (S C).card ≤ Module.finrank ℝ (L C) + 1 := fun C ↦ by
    simpa [S, L, Set.ncard_eq_toFinset_card'] using
      ncard_supp_le_finrank_span_add_one_of_inner_nonpos hnonpos C
  have hsum_card : ∑ C : G.ConnectedComponent, (S C).card = Fintype.card ι := by
    simpa [S, Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] using
      G.sum_connectedComponent_ncard_supp
  let p : G.ConnectedComponent → Prop := fun C ↦ (S C).card = Module.finrank ℝ (L C) + 1
  let C₁set := Finset.univ.filter p
  let C₀set := Finset.univ.filter (fun C ↦ ¬ p C)
  have hexcess0 : ∀ C ∈ C₀set, (S C).card = Module.finrank ℝ (L C) := fun C hC ↦ by
    have := (Finset.mem_filter.1 hC).2; have := hC_low C; have := hC_high C; omega
  have hC₁_card : C₁set.card = k := by
    have hsplit_S := Finset.sum_filter_add_sum_filter_not Finset.univ p (fun C ↦ (S C).card)
    have hsplit_L := Finset.sum_filter_add_sum_filter_not Finset.univ p
      (fun C ↦ Module.finrank ℝ (L C))
    change ∑ C ∈ C₁set, (S C).card + ∑ C ∈ C₀set, (S C).card = _ at hsplit_S
    change ∑ C ∈ C₁set, Module.finrank ℝ (L C) + ∑ C ∈ C₀set, Module.finrank ℝ (L C) = _ at hsplit_L
    have hsum1 : ∑ C ∈ C₁set, (S C).card = (∑ C ∈ C₁set, Module.finrank ℝ (L C)) + C₁set.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun C hC ↦ (Finset.mem_filter.1 hC).2
    have hsum0 : ∑ C ∈ C₀set, (S C).card = ∑ C ∈ C₀set, Module.finrank ℝ (L C) :=
      Finset.sum_congr rfl hexcess0
    rw [hsum_card, hcard] at hsplit_S; rw [← hsum_finrank] at hsplit_L; omega
  let e : Fin k ≃ C₁set := (Fintype.equivFinOfCardEq (by simp [hC₁_card])).symm
  let a₀ : Fin k := ⟨0, hk⟩
  let bucket : Fin k → Finset G.ConnectedComponent :=
    fun a ↦ if a = a₀ then insert (e a).val C₀set else {(e a).val}
  have hbucket_mem : ∀ C : G.ConnectedComponent, ∃ a : Fin k, C ∈ bucket a := fun C ↦ by
    by_cases hC : C ∈ C₁set
    · exact ⟨e.symm ⟨C, hC⟩, by simp only [bucket, Equiv.apply_symm_apply]; split_ifs <;> simp⟩
    · exact ⟨a₀, by
        simp only [bucket, ↓reduceIte, Finset.mem_insert, C₀set, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr fun hp ↦ hC (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)⟩
  have hbucket_disj : ∀ {a b : Fin k}, a ≠ b → Disjoint (bucket a) (bucket b) := fun {a b} hab ↦ by
    rw [Finset.disjoint_left]; intro C hCa hCb
    have he_not : ∀ c : Fin k, (e c).val ∉ C₀set := fun c hc ↦
      (Finset.mem_filter.1 hc).2 (Finset.mem_filter.1 (e c).prop).2
    by_cases ha : a = a₀ <;> by_cases hb : b = a₀
    · exact hab (ha.trans hb.symm)
    · subst ha
      simp only [bucket, ↓reduceIte, hb, Finset.mem_insert, Finset.mem_singleton] at hCa hCb
      subst hCb; exact hCa.elim (fun h ↦ hab (e.injective (Subtype.ext h.symm))) (he_not b)
    · subst hb
      simp only [bucket, ha, ↓reduceIte, Finset.mem_singleton, Finset.mem_insert] at hCa hCb
      subst hCa; exact hCb.elim (fun h ↦ hab (e.injective (Subtype.ext h))) (he_not a)
    · simp only [bucket, ha, hb, ↓reduceIte, Finset.mem_singleton] at hCa hCb
      exact hab (e.injective (Subtype.ext (hCa.symm.trans hCb)))
  let P : Fin k → Finset ι := fun a ↦ (bucket a).biUnion S
  have hspan_P : ∀ a : Fin k, Submodule.span ℝ (x '' (P a : Set ι)) = (bucket a).sup L := fun a ↦ by
    rw [Finset.sup_eq_iSup, show x '' (P a : Set ι) = ⋃ C ∈ bucket a, x '' C.supp by
      ext y; simp [P, S], Submodule.span_iUnion₂]
  refine ⟨P, fun i ↦ ?_, fun a b hab ↦ ?_, fun a b hab u hu v hv ↦ ?_, ?_, fun a ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hbucket_mem (G.connectedComponentMk i)
    exact ⟨a, Finset.mem_biUnion.2
      ⟨_, ha, Set.mem_toFinset.2 ((SimpleGraph.ConnectedComponent.mem_supp_iff _ i).2 rfl)⟩⟩
  · change Disjoint (P a) (P b); rw [Finset.disjoint_left]; intro i hia hib
    obtain ⟨Ca, hCa, hiCa⟩ := Finset.mem_biUnion.1 hia
    obtain ⟨Cb, hCb, hiCb⟩ := Finset.mem_biUnion.1 hib
    exact Finset.disjoint_left.1 (hS_disj fun (h : Ca = Cb) ↦
      Finset.disjoint_left.1 (hbucket_disj hab) hCa (h ▸ hCb)) hiCa hiCb
  · rw [hspan_P a] at hu; rw [hspan_P b] at hv
    have hleA : (bucket a).sup L ≤ (ℝ ∙ v)ᗮ := Finset.sup_le fun Ca hCa w hw ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 <| by
        have hleB : (bucket b).sup L ≤ (ℝ ∙ w)ᗮ := Finset.sup_le fun Cb hCb z hz ↦
          Submodule.mem_orthogonal_singleton_iff_inner_right.2
            (inner_eq_zero_of_mem_span_connectedComponent_ne hnonpos
              (fun (h : Ca = Cb) ↦ Finset.disjoint_left.1 (hbucket_disj hab) hCa (h ▸ hCb)) hw hz)
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hleB hv)
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hleA hu)
  · simp_rw [hspan_P]; rw [← hsup_all]
    exact le_antisymm
      (iSup_le fun a ↦ Finset.sup_le fun C _ ↦ Finset.le_sup (f := L) (Finset.mem_univ C))
      (Finset.sup_le fun C _ ↦
        let ⟨a, ha⟩ := hbucket_mem C; le_iSup_of_le a (Finset.le_sup (f := L) ha))
  · have hcard_Pa : (P a).card = ∑ C ∈ bucket a, (S C).card :=
      Finset.card_biUnion fun _ _ _ _ hC ↦ hS_disj hC
    have hfin_Pa : Module.finrank ℝ (Submodule.span ℝ (x '' (P a : Set ι))) =
        ∑ C ∈ bucket a, Module.finrank ℝ (L C) := by
      rw [hspan_P a]
      exact (finrank_sup_of_pairwise_orthogonal (bucket a) L (fun _ _ ↦ inferInstance)
        fun _ _ _ _ hC u hu v hv ↦
          inner_eq_zero_of_mem_span_connectedComponent_ne hnonpos hC hu hv).2
    have he_mem : (e a).val ∈ bucket a := by simp only [bucket]; split_ifs <;> simp
    refine ⟨?_, hfin_Pa ▸ (hC_pos (e a).val).trans
      (Finset.single_le_sum (f := fun C ↦ Module.finrank ℝ (L C)) (fun _ _ ↦ Nat.zero_le _)
        he_mem)⟩
    rw [hcard_Pa, hfin_Pa]
    have he_eq := (Finset.mem_filter.1 (e a).prop).2
    by_cases ha : a = a₀
    · subst ha
      have hnot : (e a₀).val ∉ C₀set := fun hc ↦ (Finset.mem_filter.1 hc).2 he_eq
      simp only [bucket, ↓reduceIte, Finset.sum_insert hnot, Finset.sum_congr rfl hexcess0]; omega
    · simpa [bucket, ha] using he_eq

end RankinKuperberg

/-! ### 5. Concrete Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Equilateral triangle `(1, 0)`, `(-1/2, √3/2)`, `(-1/2, -√3/2)` on `S¹ ⊂ ℝ²`. -/
noncomputable def equilateralTriangleFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![-1 / 2, √3 / 2]
  | 2 => WithLp.toLp 2 ![-1 / 2, -√3 / 2]

/-- `equilateralTriangleFinTwo` is a regular spherical simplex. -/
theorem isRegularSphericalSimplex_equilateralTriangleFinTwo :
    IsRegularSphericalSimplex equilateralTriangleFinTwo := by
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsq : ‖equilateralTriangleFinTwo i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> simp only [equilateralTriangleFinTwo, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> nlinarith [hsq3]
    nlinarith [norm_nonneg (equilateralTriangleFinTwo i)]
  · rw [PiLp.inner_apply, Fin.sum_univ_two, Fintype.card_fin]
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      simp only [equilateralTriangleFinTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial] <;> nlinarith [hmul3]

/-- `equilateralTriangleFinTwo` is stationary for `sphericalLogEnergy` with energy `-3 * log 3`. -/
theorem isLogEnergyStationary_equilateralTriangleFinTwo :
    IsLogEnergyStationary equilateralTriangleFinTwo ∧
      sphericalLogEnergy equilateralTriangleFinTwo = -3 * Real.log 3 :=
  ⟨isRegularSphericalSimplex_equilateralTriangleFinTwo.isLogEnergyStationary (by decide), by
    rw [isRegularSphericalSimplex_equilateralTriangleFinTwo.sphericalLogEnergy_eq (by decide),
      Fintype.card_fin]; norm_num⟩

/-- Non-stationary `3`-point unit-circle configuration `(1, 0)`, `(0, 1)`, `(-1, 0)` in `ℝ²`. -/
noncomputable def nonStationaryTripleFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![0, 1] | 2 => WithLp.toLp 2 ![-1, 0]

/-- `nonStationaryTripleFinTwo` consists of distinct unit vectors yet is not stationary. -/
theorem not_isLogEnergyStationary_nonStationaryTripleFinTwo :
    (∀ i, ‖nonStationaryTripleFinTwo i‖ = 1) ∧ Function.Injective nonStationaryTripleFinTwo ∧
      ¬ IsLogEnergyStationary nonStationaryTripleFinTwo := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun hstat ↦ ?_⟩
  · have hsq : ‖nonStationaryTripleFinTwo i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> simp [nonStationaryTripleFinTwo]
    nlinarith [norm_nonneg (nonStationaryTripleFinTwo i)]
  · have h0 := congrFun (congrArg WithLp.ofLp hij) 0
    have h1 := congrFun (congrArg WithLp.ofLp hij) 1
    fin_cases i <;> fin_cases j <;> simp [nonStationaryTripleFinTwo] at h0 h1 ⊢ <;> linarith
  · have h1 := congrFun (congrArg WithLp.ofLp (hstat.sum_eq_zero (by decide))) 1
    rw [WithLp.ofLp_sum, Fin.sum_univ_three] at h1; simp [nonStationaryTripleFinTwo] at h1

/-- Planar cross-polytope `{(1, 0), (-1, 0), (0, 1), (0, -1)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def crossPolytopeFinTwo : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![-1, 0]
  | 2 => WithLp.toLp 2 ![0, 1] | 3 => WithLp.toLp 2 ![0, -1]

/-- `crossPolytopeFinTwo` consists of unit vectors with nonpositive inner products attaining
Rankin's `2 * finrank` bound `4 = 2 * 2`. -/
theorem card_crossPolytopeFinTwo_eq_two_mul_finrank :
    (∀ i, ‖crossPolytopeFinTwo i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪crossPolytopeFinTwo i, crossPolytopeFinTwo j⟫_ℝ ≤ 0) ∧
      Fintype.card (Fin 4) =
        2 * Module.finrank ℝ (Submodule.span ℝ (Set.range crossPolytopeFinTwo)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have hsq : ‖crossPolytopeFinTwo i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> simp [crossPolytopeFinTwo]
    nlinarith [norm_nonneg (crossPolytopeFinTwo i)]
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> simp [crossPolytopeFinTwo]
  · have htop : Submodule.span ℝ (Set.range crossPolytopeFinTwo) = ⊤ := eq_top_iff.2 fun v _ ↦ by
      rw [show v = v.ofLp 0 • crossPolytopeFinTwo 0 + v.ofLp 1 • crossPolytopeFinTwo 2 by
        ext k; fin_cases k <;> simp [crossPolytopeFinTwo]]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    rw [htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin]

end Witnesses

end InnerProductGeometry
