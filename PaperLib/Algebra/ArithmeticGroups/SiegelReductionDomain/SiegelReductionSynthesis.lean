module

public import PaperLib.Algebra.ArithmeticGroups.SiegelReductionDomain.SpecialIwasawa
public import PaperLib.Algebra.ArithmeticGroups.SiegelReductionDomain.ClassicalSiegelSet
public import PaperLib.Algebra.ArithmeticGroups.SiegelReductionDomain.SiegelFiniteness

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Basic

/-!
# Siegel Reduction Domains, Mahler Compactness, and Proper Discontinuity for `SL(n, ℤ)`

Headline synthesis for the reduction theory of `SL(n, ℤ)` inside `SL(n, ℝ)`, unifying the special
Iwasawa (`KAN`) decomposition (`SpecialIwasawa`), Hermite–Borel reduction into classical Siegel
sets (`ClassicalSiegelSet`), and the Borel–Harish-Chandra Siegel finiteness and truncated
compactness theorems (`SiegelFiniteness`) under standard Lean axioms.

## Main declarations

* Unification of Siegel sets and special Iwasawa coordinates:
  `mem_siegelDomain_iff_classicalSiegelSet`, `classicalSiegelSet_eq_siegelDomain`,
  `mem_siegelDomain_iff_slIwasawa`, `mul_mem_siegelDomain_iff_of_mem_specialOrthogonalSubgroup`,
  `slIwasawaA_mul_slIwasawaN_mem_siegelDomain_iff`,
  `latticeSystoleSL_mul_left_of_mem_specialOrthogonalSubgroup`.
* Abstract Siegel reduction domains and canonical Borel package:
  `IsSiegelReductionDomain`, `canonicalSiegelDomain`, `isSiegelReductionDomain_siegelDomain`,
  `isSiegelReductionDomain_classicalSiegelSet`, `isSiegelReductionDomain_canonicalSiegelDomain`,
  `isSiegelReductionDomain_siegelDomain_two_one`, `isSiegelReductionDomain_univ_zero`,
  `isSiegelReductionDomain_univ_one`, `finite_orthogonal_stabilizer_slInt`.
* Inverse-entry `ℓ¹` systole bound, bidirectional Mahler compactness criterion, and proper
  discontinuity on compact sets:
  `unimodularSystoleLocus`, `invEntryL1Bound`, `inv_invEntryL1Bound_le_latticeSystoleSL`,
  `exists_pos_systole_lower_bound_of_isCompact`, `mahler_compactness_iff`,
  `finite_slInt_translates_of_isCompact`.
* Concrete modular witnesses and sharpness counterexamples:
  `modularS_mem_orthogonal_stabilizer_one`, `shearSwapExample_reduces_into_compact_core`,
  `not_isSiegelReductionDomain_siegelDomain_two_of_lt`,
  `isSiegelReductionDomain_siegelDomain_two_iff`,
  `not_exists_isCompact_mul_slInt_univ_two`.

## Canonical references

* A. Borel (1969), *Introduction aux groupes arithmétiques*, Hermann, Paris, §§1–4.
-/

@[expose] public section

open scoped BigOperators MatrixGroups

namespace Algebra.ArithmeticGroups.SiegelReductionDomain

open Algebra.ArithmeticGroups.SpecialIwasawa
open Algebra.ArithmeticGroups.ClassicalSiegelSet
open Algebra.ArithmeticGroups.SiegelFiniteness

/-! ### 1. Equivalence of classical Siegel sets, Siegel domains, and special Iwasawa coordinates -/

section Unification

/-- Membership in `siegelDomain n t u` is equivalent to membership in `classicalSiegelSet n t u`. -/
theorem mem_siegelDomain_iff_classicalSiegelSet {n : ℕ} {t u : ℝ} {g : SL(n, ℝ)} :
    g ∈ siegelDomain n t u ↔ g ∈ classicalSiegelSet n t u := by
  constructor
  · rintro ⟨R, d, Z, hIwa, hstep, hZ⟩
    refine ⟨R, d, Z, hIwa, ?_, ⟨hIwa.unipotent, hZ⟩⟩
    exact ⟨hIwa.diag_pos, hIwa.prod_diag_eq_one_of_det_eq_one g.2, hstep⟩
  · rintro ⟨R, d, Z, hIwa, hd, hZ⟩
    exact ⟨R, d, Z, hIwa, hd.2.2, hZ.2⟩

/-- The classical cone-and-box Siegel set and the Iwasawa Siegel domain coincide identically. -/
theorem classicalSiegelSet_eq_siegelDomain (n : ℕ) (t u : ℝ) :
    classicalSiegelSet n t u = siegelDomain n t u :=
  Set.ext fun _ ↦ mem_siegelDomain_iff_classicalSiegelSet.symm

/-- Canonical special Iwasawa coordinate characterization of `siegelDomain n t u`. -/
theorem mem_siegelDomain_iff_slIwasawa {n : ℕ} {t u : ℝ} {g : SL(n, ℝ)} :
    g ∈ siegelDomain n t u ↔
      slIwasawaDiag g ∈ siegelDiagCone n t ∧ (slIwasawaN g).1 ∈ boundedUnipotentMat n u := by
  rw [← classicalSiegelSet_eq_siegelDomain, mem_classicalSiegelSet_iff_iwasawa]
  rfl

/-- Left multiplication by `k ∈ specialOrthogonalSubgroup n` preserves `siegelDomain n t u`. -/
theorem mul_mem_siegelDomain_iff_of_mem_specialOrthogonalSubgroup {n : ℕ} {t u : ℝ}
    {k : SL(n, ℝ)} (hk : k ∈ specialOrthogonalSubgroup n) (g : SL(n, ℝ)) :
    k * g ∈ siegelDomain n t u ↔ g ∈ siegelDomain n t u := by
  rw [mem_siegelDomain_iff_slIwasawa, mem_siegelDomain_iff_slIwasawa,
    slIwasawaDiag_mul_left hk g, slIwasawaN_mul_left hk g]

/-- Left `SO(n)`-invariance of `siegelDomain n t u`. -/
theorem mul_mem_siegelDomain_of_mem_specialOrthogonalSubgroup {n : ℕ} {t u : ℝ}
    {k g : SL(n, ℝ)} (hk : k ∈ specialOrthogonalSubgroup n) (hg : g ∈ siegelDomain n t u) :
    k * g ∈ siegelDomain n t u :=
  (mul_mem_siegelDomain_iff_of_mem_specialOrthogonalSubgroup hk g).mpr hg

/-- An element `g : SL(n, ℝ)` lies in `siegelDomain n t u` iff its `AN`-slice
`slIwasawaA g * slIwasawaN g` lies in `siegelDomain n t u`. -/
theorem slIwasawaA_mul_slIwasawaN_mem_siegelDomain_iff {n : ℕ} {t u : ℝ} (g : SL(n, ℝ)) :
    slIwasawaA g * slIwasawaN g ∈ siegelDomain n t u ↔ g ∈ siegelDomain n t u := by
  have hmul : slIwasawaK g * (slIwasawaA g * slIwasawaN g) = g := by
    rw [← mul_assoc, ← slIwasawa_eq_mul g]
  rw [← mul_mem_siegelDomain_iff_of_mem_specialOrthogonalSubgroup (slIwasawaK_mem g)
    (slIwasawaA g * slIwasawaN g), hmul]

/-- Left multiplication by `k ∈ specialOrthogonalSubgroup n` preserves the Euclidean unimodular
lattice systole `latticeSystoleSL`. -/
theorem latticeSystoleSL_mul_left_of_mem_specialOrthogonalSubgroup {n : ℕ}
    {k : SL(n, ℝ)} (hk : k ∈ specialOrthogonalSubgroup n) (g : SL(n, ℝ)) :
    latticeSystoleSL (k * g) = latticeSystoleSL g := by
  rw [latticeSystoleSL_def, latticeSystoleSL_def]
  congr 1
  ext r
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hmv : (k * g).1.mulVec (Int.cast ∘ v) = k.1.mulVec (g.1.mulVec (Int.cast ∘ v)) := by
    change (k.1 * g.1).mulVec (Int.cast ∘ v) = _
    rw [Matrix.mulVec_mulVec]
  rw [hmv]
  have hnorm := norm_mulVec_of_mem_specialOrthogonalSubgroup hk
    (WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v)))
  rw [hnorm]

end Unification

/-! ### 2. Abstract Siegel reduction domains and the canonical Borel–Harish-Chandra package -/

section ReductionPackage

/-- A subset `S ⊆ SL(n, ℝ)` is a **Siegel reduction domain** for `SL(n, ℤ)` if it is nonempty,
left-`SO(n)`-invariant, meets every right `SL(n, ℤ)`-coset, has finite `SL(n, ℤ)` self-intersection
transporter, and has compact intersection with every positive systole superlevel set. -/
structure IsSiegelReductionDomain (n : ℕ) (S : Set SL(n, ℝ)) : Prop where
  nonempty : S.Nonempty
  left_orthogonal_invariant :
    ∀ ⦃k : SL(n, ℝ)⦄, k ∈ specialOrthogonalSubgroup n → ∀ ⦃g : SL(n, ℝ)⦄, g ∈ S → k * g ∈ S
  right_slInt_surjective : ∀ g : SL(n, ℝ), ∃ γ : SL(n, ℤ), g * slIntToReal n γ ∈ S
  siegel_finite : {γ : SL(n, ℤ) | ∃ g ∈ S, g * slIntToReal n γ ∈ S}.Finite
  systole_truncated_compact :
    ∀ [NeZero n] ⦃ε : ℝ⦄, 0 < ε → IsCompact (S ∩ {g : SL(n, ℝ) | ε ≤ latticeSystoleSL g})

/-- The **canonical Hermite–Borel Siegel domain** `𝔖_{2 / √3, 1 / 2} ⊆ SL(n, ℝ)`. -/
noncomputable def canonicalSiegelDomain (n : ℕ) : Set SL(n, ℝ) :=
  siegelDomain n (2 / Real.sqrt 3) (1 / 2)

/-- Definitional unfolding of `canonicalSiegelDomain`. -/
theorem mem_canonicalSiegelDomain_iff {n : ℕ} {g : SL(n, ℝ)} :
    g ∈ canonicalSiegelDomain n ↔ g ∈ siegelDomain n (2 / Real.sqrt 3) (1 / 2) :=
  Iff.rfl

private lemma one_le_two_div_sqrt_three : (1 : ℝ) ≤ 2 / Real.sqrt 3 := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_le : Real.sqrt 3 ≤ 2 := by
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h4]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact (one_le_div hsqrt_pos).mpr hsqrt_le

/-- The identity matrix belongs to `canonicalSiegelDomain n`. -/
theorem one_mem_canonicalSiegelDomain (n : ℕ) : (1 : SL(n, ℝ)) ∈ canonicalSiegelDomain n :=
  one_mem_siegelDomain n one_le_two_div_sqrt_three (by norm_num)

/-- **Canonical Siegel Reduction Theorem**: for every `n : ℕ`, `t ≥ 2 / √3`, and `u ≥ 1 / 2`,
`siegelDomain n t u` is a Siegel reduction domain for `SL(n, ℤ)`. -/
theorem isSiegelReductionDomain_siegelDomain (n : ℕ) {t u : ℝ}
    (ht : 2 / Real.sqrt 3 ≤ t) (hu : (1 / 2 : ℝ) ≤ u) :
    IsSiegelReductionDomain n (siegelDomain n t u) := by
  have ht1 : 1 ≤ t := le_trans one_le_two_div_sqrt_three ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hu0 : 0 ≤ u := by linarith
  refine
    { nonempty := siegelDomain_nonempty n ht1 hu0
      left_orthogonal_invariant := fun _ hk _ hg ↦
        mul_mem_siegelDomain_of_mem_specialOrthogonalSubgroup hk hg
      right_slInt_surjective := fun g ↦ by
        rw [← classicalSiegelSet_eq_siegelDomain]
        exact exists_mul_slInt_mem_classicalSiegelSet n ht hu g
      siegel_finite := finite_siegelDomain_self_translates n ht0 hu0
      systole_truncated_compact := fun {_} _ hε ↦
        isCompact_siegelDomain_inter_systole_ge ht0 hu0 hε }

/-- Every `classicalSiegelSet n t u` with `t ≥ 2 / √3` and `u ≥ 1 / 2` is a Siegel reduction
domain. -/
theorem isSiegelReductionDomain_classicalSiegelSet (n : ℕ) {t u : ℝ}
    (ht : 2 / Real.sqrt 3 ≤ t) (hu : (1 / 2 : ℝ) ≤ u) :
    IsSiegelReductionDomain n (classicalSiegelSet n t u) := by
  rw [classicalSiegelSet_eq_siegelDomain]
  exact isSiegelReductionDomain_siegelDomain n ht hu

/-- `canonicalSiegelDomain n` is a Siegel reduction domain for every `n : ℕ`. -/
theorem isSiegelReductionDomain_canonicalSiegelDomain (n : ℕ) :
    IsSiegelReductionDomain n (canonicalSiegelDomain n) :=
  isSiegelReductionDomain_siegelDomain n le_rfl le_rfl

/-- The rational-parameter Siegel domain `siegelDomain n 2 1` is a Siegel reduction domain for
every `n : ℕ`. -/
theorem isSiegelReductionDomain_siegelDomain_two_one (n : ℕ) :
    IsSiegelReductionDomain n (siegelDomain n 2 1) := by
  have ht : 2 / Real.sqrt 3 ≤ 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      have h1_eq : (1 : ℝ) = Real.sqrt 1 := by norm_num
      rw [h1_eq]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_self (by norm_num) h1
  exact isSiegelReductionDomain_siegelDomain n ht (by norm_num)

/-- In rank `0`, `Set.univ : Set SL(0, ℝ)` is a Siegel reduction domain. -/
theorem isSiegelReductionDomain_univ_zero :
    IsSiegelReductionDomain 0 (Set.univ : Set SL(0, ℝ)) :=
  { nonempty := ⟨1, trivial⟩
    left_orthogonal_invariant := fun _ _ _ _ ↦ trivial
    right_slInt_surjective := fun _ ↦ ⟨1, trivial⟩
    siegel_finite := Set.toFinite _
    systole_truncated_compact := fun {inst} ↦ False.elim (inst.out rfl) }

/-- In rank `1`, `Set.univ : Set SL(1, ℝ)` is a Siegel reduction domain. -/
theorem isSiegelReductionDomain_univ_one :
    IsSiegelReductionDomain 1 (Set.univ : Set SL(1, ℝ)) := by
  have heq : (Set.univ : Set SL(1, ℝ)) = siegelDomain 1 2 1 := by
    ext g
    simp only [Set.mem_univ, true_iff, ← classicalSiegelSet_eq_siegelDomain]
    exact mem_classicalSiegelSet_one 2 1 g
  rw [heq]
  exact isSiegelReductionDomain_siegelDomain_two_one 1

/-- For any Siegel reduction domain `S` and `g ∈ S`, only finitely many `γ ∈ SL(n, ℤ)` carry `g`
back into `S`. -/
theorem IsSiegelReductionDomain.finite_point_transporter {n : ℕ} {S : Set SL(n, ℝ)}
    (hS : IsSiegelReductionDomain n S) {g : SL(n, ℝ)} (hg : g ∈ S) :
    {γ : SL(n, ℤ) | g * slIntToReal n γ ∈ S}.Finite :=
  hS.siegel_finite.subset fun _ hγ ↦ ⟨g, hg, hγ⟩

/-- For any Siegel reduction domain `S` and `g ∈ S`, the symmetric-space orthogonal stabilizer
`{γ : SL(n, ℤ) | ∃ k ∈ specialOrthogonalSubgroup n, k * g = g * slIntToReal n γ}` is finite. -/
theorem IsSiegelReductionDomain.finite_orthogonal_stabilizer_of_mem {n : ℕ} {S : Set SL(n, ℝ)}
    (hS : IsSiegelReductionDomain n S) {g : SL(n, ℝ)} (hg : g ∈ S) :
    {γ : SL(n, ℤ) | ∃ k ∈ specialOrthogonalSubgroup n, k * g = g * slIntToReal n γ}.Finite := by
  refine (hS.finite_point_transporter hg).subset ?_
  rintro γ ⟨k, hk, heq⟩
  change g * slIntToReal n γ ∈ S
  rw [← heq]
  exact hS.left_orthogonal_invariant hk hg

/-- **Finiteness of Symmetric-Space Arithmetic Stabilizers**: for every `n : ℕ` and every
`g : SL(n, ℝ)`, the orthogonal stabilizer
`{γ : SL(n, ℤ) | ∃ k ∈ specialOrthogonalSubgroup n, k * g = g * slIntToReal n γ}` is finite. -/
theorem finite_orthogonal_stabilizer_slInt (n : ℕ) (g : SL(n, ℝ)) :
    {γ : SL(n, ℤ) | ∃ k ∈ specialOrthogonalSubgroup n, k * g = g * slIntToReal n γ}.Finite := by
  have hcan := isSiegelReductionDomain_canonicalSiegelDomain n
  obtain ⟨γ₀, hg₀⟩ := hcan.right_slInt_surjective g
  have hfin₀ := hcan.finite_orthogonal_stabilizer_of_mem hg₀
  let conjMap : SL(n, ℤ) → SL(n, ℤ) := fun γ ↦ γ₀⁻¹ * γ * γ₀
  have hinj : Function.Injective conjMap := by
    intro γ₁ γ₂ h
    have h' : γ₀ * (γ₀⁻¹ * γ₁ * γ₀) * γ₀⁻¹ = γ₀ * (γ₀⁻¹ * γ₂ * γ₀) * γ₀⁻¹ :=
      congrArg (fun x ↦ γ₀ * x * γ₀⁻¹) h
    simpa [mul_assoc] using h'
  refine Set.Finite.of_finite_image (f := conjMap) ?_ hinj.injOn
  refine hfin₀.subset ?_
  rintro _ ⟨γ, ⟨k, hk, heq⟩, rfl⟩
  refine ⟨k, hk, ?_⟩
  calc
    k * (g * slIntToReal n γ₀) = (k * g) * slIntToReal n γ₀ := by rw [mul_assoc]
    _ = (g * slIntToReal n γ) * slIntToReal n γ₀ := by rw [heq]
    _ = (g * slIntToReal n γ₀) * slIntToReal n (γ₀⁻¹ * γ * γ₀) := by
      simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]

end ReductionPackage

/-! ### 3. Mahler's compactness criterion and compact proper discontinuity -/

section MahlerAndProperDiscontinuity

/-- The **unimodular systole superlevel locus** `{g : SL(n, ℝ) | ε ≤ latticeSystoleSL g}`. -/
def unimodularSystoleLocus (n : ℕ) (ε : ℝ) : Set SL(n, ℝ) :=
  {g : SL(n, ℝ) | ε ≤ latticeSystoleSL g}

/-- Definitional characterization of `unimodularSystoleLocus`. -/
@[scoped simp]
theorem mem_unimodularSystoleLocus_iff {n : ℕ} {ε : ℝ} {g : SL(n, ℝ)} :
    g ∈ unimodularSystoleLocus n ε ↔ ε ≤ latticeSystoleSL g :=
  Iff.rfl

/-- `1 : SL(n, ℝ)` belongs to `unimodularSystoleLocus n ε` whenever `ε ≤ 1`. -/
theorem one_mem_unimodularSystoleLocus {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε ≤ 1) :
    (1 : SL(n, ℝ)) ∈ unimodularSystoleLocus n ε := by
  rw [mem_unimodularSystoleLocus_iff, latticeSystoleSL_one]
  exact hε

/-- Decreasing the systole threshold enlarges `unimodularSystoleLocus`. -/
theorem unimodularSystoleLocus_anti {n : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    unimodularSystoleLocus n ε₂ ⊆ unimodularSystoleLocus n ε₁ :=
  fun _ hg ↦ le_trans hε hg

/-- Every `unimodularSystoleLocus n ε` is closed in `SL(n, ℝ)`. -/
theorem isClosed_unimodularSystoleLocus (n : ℕ) [NeZero n] (ε : ℝ) :
    IsClosed (unimodularSystoleLocus n ε) :=
  isClosed_systole_ge ε

/-- Right `SL(n, ℤ)`-invariance of `unimodularSystoleLocus n ε`. -/
theorem mul_slInt_mem_unimodularSystoleLocus_iff {n : ℕ} {ε : ℝ}
    (g : SL(n, ℝ)) (γ : SL(n, ℤ)) :
    g * slIntToReal n γ ∈ unimodularSystoleLocus n ε ↔ g ∈ unimodularSystoleLocus n ε := by
  change ε ≤ latticeSystoleSL (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) ↔
    ε ≤ latticeSystoleSL g
  rw [latticeSystoleSL_mul_map_int]

/-- Left `SO(n)`-invariance of `unimodularSystoleLocus n ε`. -/
theorem mul_left_mem_unimodularSystoleLocus_iff {n : ℕ} {ε : ℝ}
    {k : SL(n, ℝ)} (hk : k ∈ specialOrthogonalSubgroup n) (g : SL(n, ℝ)) :
    k * g ∈ unimodularSystoleLocus n ε ↔ g ∈ unimodularSystoleLocus n ε := by
  rw [mem_unimodularSystoleLocus_iff, mem_unimodularSystoleLocus_iff,
    latticeSystoleSL_mul_left_of_mem_specialOrthogonalSubgroup hk g]

/-- Continuous positive upper bound `1 + ∑ i, ∑ j, |(g⁻¹).1 i j|` controlling
`(latticeSystoleSL g)⁻¹`. -/
noncomputable def invEntryL1Bound {n : ℕ} (g : SL(n, ℝ)) : ℝ :=
  1 + ∑ i : Fin n, ∑ j : Fin n, |(g⁻¹).1 i j|

/-- `invEntryL1Bound g` is bounded below by `1`. -/
theorem one_le_invEntryL1Bound {n : ℕ} (g : SL(n, ℝ)) : 1 ≤ invEntryL1Bound g := by
  unfold invEntryL1Bound
  have hsum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |(g⁻¹).1 i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

/-- `invEntryL1Bound g` is strictly positive for every `g : SL(n, ℝ)`. -/
theorem invEntryL1Bound_pos {n : ℕ} (g : SL(n, ℝ)) : 0 < invEntryL1Bound g :=
  lt_of_lt_of_le zero_lt_one (one_le_invEntryL1Bound g)

private lemma coe_inv_eq_adjugate {n : ℕ} (g : SL(n, ℝ)) : (g⁻¹).1 = Matrix.adjugate g.1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv]

/-- Continuity of `invEntryL1Bound : SL(n, ℝ) → ℝ`. -/
theorem continuous_invEntryL1Bound (n : ℕ) : Continuous (invEntryL1Bound (n := n)) := by
  have hval : Continuous (fun g : SL(n, ℝ) ↦ g.1) := continuous_subtype_val
  have hadj : Continuous (fun g : SL(n, ℝ) ↦ (g⁻¹).1) := by
    have hfun : (fun g : SL(n, ℝ) ↦ (g⁻¹).1) = fun g ↦ Matrix.adjugate g.1 :=
      funext coe_inv_eq_adjugate
    rw [hfun]
    exact Continuous.matrix_adjugate hval
  unfold invEntryL1Bound
  fun_prop

/-- **Pointwise Systole Lower Bound**: `(invEntryL1Bound g)⁻¹ ≤ latticeSystoleSL g` for every
`g : SL(n, ℝ)` (`n ≥ 1`). -/
theorem inv_invEntryL1Bound_le_latticeSystoleSL {n : ℕ} [NeZero n] (g : SL(n, ℝ)) :
    (invEntryL1Bound g)⁻¹ ≤ latticeSystoleSL g := by
  rw [latticeSystoleSL_def]
  have i0 : Fin n := ⟨0, NeZero.pos n⟩
  have hne : ({r : ℝ | ∃ v : Fin n → ℤ, v ≠ 0 ∧
      r = ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v))‖}).Nonempty := by
    refine ⟨‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ Pi.single i0 (1 : ℤ)))‖,
      Pi.single i0 1, ?_, rfl⟩
    intro h0
    have h1 : (Pi.single i0 (1 : ℤ) : Fin n → ℤ) i0 = (0 : Fin n → ℤ) i0 := congrFun h0 i0
    simp at h1
  refine le_csInf hne ?_
  rintro r ⟨v, hv, rfl⟩
  have hex : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨i, hi⟩ := hex
  have hvi_ge : (1 : ℝ) ≤ |(v i : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |v i| := Int.one_le_abs hi
    exact_mod_cast h1
  let w : Fin n → ℝ := g.1.mulVec (Int.cast ∘ v)
  have hinv_w : (g⁻¹).1.mulVec w = Int.cast ∘ v := by
    have hmul : (g⁻¹ * g).1 = (1 : Matrix (Fin n) (Fin n) ℝ) := by simp
    change ((g⁻¹).1.mulVec (g.1.mulVec (Int.cast ∘ v))) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, hmul, Matrix.one_mulVec]
  have hvi_eq : (v i : ℝ) = ∑ j : Fin n, (g⁻¹).1 i j * w j := by
    have hcongr := congrFun hinv_w i
    simpa [Matrix.mulVec, dotProduct] using hcongr.symm
  have hrow_le : |(v i : ℝ)| ≤ (∑ j : Fin n, |(g⁻¹).1 i j|) * ‖WithLp.toLp 2 w‖ := by
    rw [hvi_eq]
    calc
      |∑ j : Fin n, (g⁻¹).1 i j * w j| ≤ ∑ j : Fin n, |(g⁻¹).1 i j * w j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |(g⁻¹).1 i j| * |w j| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin n, |(g⁻¹).1 i j| * ‖WithLp.toLp 2 w‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact PiLp.norm_apply_le (WithLp.toLp 2 w) j
      _ = (∑ j : Fin n, |(g⁻¹).1 i j|) * ‖WithLp.toLp 2 w‖ :=
        (Finset.sum_mul _ _ _).symm
  have hsum_le : ∑ j : Fin n, |(g⁻¹).1 i j| ≤ invEntryL1Bound g := by
    have hle_all : ∑ j : Fin n, |(g⁻¹).1 i j| ≤
        ∑ a : Fin n, ∑ j : Fin n, |(g⁻¹).1 a j| :=
      Finset.single_le_sum (f := fun a : Fin n ↦ ∑ j : Fin n, |(g⁻¹).1 a j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    unfold invEntryL1Bound
    linarith
  have hprod : (1 : ℝ) ≤ invEntryL1Bound g * ‖WithLp.toLp 2 w‖ :=
    le_trans hvi_ge (le_trans hrow_le (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)))
  exact (inv_le_iff_one_le_mul₀' (invEntryL1Bound_pos g)).mpr hprod

/-- Every compact subset `K ⊆ SL(n, ℝ)` (`n ≥ 1`) has a strictly positive uniform systole lower
bound. -/
theorem exists_pos_systole_lower_bound_of_isCompact {n : ℕ} [NeZero n] {K : Set SL(n, ℝ)}
    (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ K ⊆ unimodularSystoleLocus n ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, Set.empty_subset _⟩
  · obtain ⟨g₀, hg₀, hmax⟩ :=
      hK.exists_isMaxOn hKne (continuous_invEntryL1Bound n).continuousOn
    refine ⟨(invEntryL1Bound g₀)⁻¹, inv_pos.mpr (invEntryL1Bound_pos g₀), ?_⟩
    intro g hg
    rw [mem_unimodularSystoleLocus_iff]
    have hle : (invEntryL1Bound g₀)⁻¹ ≤ (invEntryL1Bound g)⁻¹ :=
      inv_anti₀ (invEntryL1Bound_pos g) (hmax hg)
    exact le_trans hle (inv_invEntryL1Bound_le_latticeSystoleSL g)

/-- **Mahler's Compactness Criterion for `SL(n, ℝ) / SL(n, ℤ)`**: a subset `Ω ⊆ SL(n, ℝ)` (`n ≥ 1`)
can be right-translated by `SL(n, ℤ)` into some compact set `K ⊆ SL(n, ℝ)` if and only if the
Euclidean lattice systole is uniformly bounded away from `0` on `Ω`. -/
theorem mahler_compactness_iff {n : ℕ} [NeZero n] (Ω : Set SL(n, ℝ)) :
    (∃ K : Set SL(n, ℝ), IsCompact K ∧ ∀ g ∈ Ω, ∃ γ : SL(n, ℤ), g * slIntToReal n γ ∈ K) ↔
      ∃ ε : ℝ, 0 < ε ∧ Ω ⊆ unimodularSystoleLocus n ε := by
  constructor
  · rintro ⟨K, hK, hred⟩
    obtain ⟨ε, hε, hKsub⟩ := exists_pos_systole_lower_bound_of_isCompact hK
    refine ⟨ε, hε, fun g hg ↦ ?_⟩
    obtain ⟨γ, hmem⟩ := hred g hg
    exact (mul_slInt_mem_unimodularSystoleLocus_iff g γ).mp (hKsub hmem)
  · rintro ⟨ε, hε, hΩ⟩
    have hcan := isSiegelReductionDomain_canonicalSiegelDomain n
    refine ⟨canonicalSiegelDomain n ∩ unimodularSystoleLocus n ε,
      hcan.systole_truncated_compact hε, fun g hg ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := hcan.right_slInt_surjective g
    exact ⟨γ, hγ, (mul_slInt_mem_unimodularSystoleLocus_iff g γ).mpr (hΩ hg)⟩

/-- **Proper Discontinuity on Compact Subsets**: for all compact `K₁, K₂ ⊆ SL(n, ℝ)`, only finitely
many `γ ∈ SL(n, ℤ)` satisfy `(K₁ · γ ∩ K₂).Nonempty`. -/
theorem finite_slInt_translates_of_isCompact (n : ℕ) {K₁ K₂ : Set SL(n, ℝ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    {γ : SL(n, ℤ) | ∃ g ∈ K₁, g * slIntToReal n γ ∈ K₂}.Finite := by
  rcases K₁.eq_empty_or_nonempty with rfl | hne₁
  · simp
  rcases K₂.eq_empty_or_nonempty with rfl | hne₂
  · simp
  let F : SL(n, ℝ) × SL(n, ℝ) → ℝ := fun p ↦
    ∑ i : Fin n, ∑ j : Fin n, |((p.1⁻¹ * p.2).1 i j)|
  have hcontF : Continuous F := by
    have hval1 : Continuous (fun p : SL(n, ℝ) × SL(n, ℝ) ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hval2 : Continuous (fun p : SL(n, ℝ) × SL(n, ℝ) ↦ p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hprod : Continuous (fun p : SL(n, ℝ) × SL(n, ℝ) ↦ (p.1⁻¹ * p.2).1) := by
      have hfun : (fun p : SL(n, ℝ) × SL(n, ℝ) ↦ (p.1⁻¹ * p.2).1) =
          fun p ↦ Matrix.adjugate p.1.1 * p.2.1 :=
        funext fun p ↦ by rw [Matrix.SpecialLinearGroup.coe_mul, coe_inv_eq_adjugate]
      rw [hfun]
      exact (Continuous.matrix_adjugate hval1).matrix_mul hval2
    dsimp only [F]
    fun_prop
  obtain ⟨p₀, _, hmax⟩ :=
    (hK₁.prod hK₂).exists_isMaxOn (hne₁.prod hne₂) hcontF.continuousOn
  obtain ⟨M, hM⟩ := exists_nat_ge (F p₀)
  let box : Set (Fin n → Fin n → ℤ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-(M : ℤ)) (M : ℤ)
  have hbox_fin : box.Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun γ : SL(n, ℤ) ↦ γ.1) ?_ Subtype.val_injective.injOn
  refine hbox_fin.subset ?_
  rintro _ ⟨γ, ⟨g, hg, hmem₂⟩, rfl⟩
  intro i _ j _
  have hp_le : F (g, g * slIntToReal n γ) ≤ (M : ℝ) :=
    le_trans (hmax ⟨hg, hmem₂⟩) hM
  have hentry_le : |(γ.1 i j : ℝ)| ≤ F (g, g * slIntToReal n γ) := by
    have hsimp : (g⁻¹ * (g * slIntToReal n γ)).1 i j = (γ.1 i j : ℝ) := by
      rw [inv_mul_cancel_left]
      rfl
    have hle_row : |((g⁻¹ * (g * slIntToReal n γ)).1 i j)| ≤
        ∑ b : Fin n, |((g⁻¹ * (g * slIntToReal n γ)).1 i b)| :=
      Finset.single_le_sum (f := fun b : Fin n ↦ |((g⁻¹ * (g * slIntToReal n γ)).1 i b)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hle_all : ∑ b : Fin n, |((g⁻¹ * (g * slIntToReal n γ)).1 i b)| ≤
        F (g, g * slIntToReal n γ) :=
      Finset.single_le_sum
        (f := fun a : Fin n ↦ ∑ b : Fin n, |((g⁻¹ * (g * slIntToReal n γ)).1 a b)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    rw [← hsimp]
    exact le_trans hle_row hle_all
  have habs_int : |γ.1 i j| ≤ (M : ℤ) := by
    exact_mod_cast le_trans hentry_le hp_le
  exact abs_le.mp habs_int

end MahlerAndProperDiscontinuity

/-! ### 4. Explicit classical witnesses and sharpness counterexamples -/

section WitnessesAndSharpness

/-- The modular inversion matrix `ModularGroup.S` is distinct from `1 : SL(2, ℤ)`. -/
theorem modularS_ne_one : ModularGroup.S ≠ (1 : SL(2, ℤ)) := by
  intro h
  have h00 : ModularGroup.S.1 0 0 = (1 : SL(2, ℤ)).1 0 0 :=
    congrArg (fun M : SL(2, ℤ) ↦ M.1 0 0) h
  norm_num [ModularGroup.S] at h00

/-- `ModularGroup.S` is a non-identity element of the finite orthogonal stabilizer at
`1 : SL(2, ℝ)`. -/
theorem modularS_mem_orthogonal_stabilizer_one :
    ModularGroup.S ∈
      {γ : SL(2, ℤ) | ∃ k ∈ specialOrthogonalSubgroup 2, k * 1 = 1 * slIntToReal 2 γ} := by
  refine ⟨slIntToReal 2 ModularGroup.S, ?_, by rw [mul_one, one_mul]⟩
  rw [mem_specialOrthogonalSubgroup_iff, Matrix.mem_orthogonalGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, coe_slIntToReal_apply]
  fin_cases i
  · fin_cases j
    · norm_num [ModularGroup.S]
    · norm_num [ModularGroup.S]
  · fin_cases j
    · norm_num [ModularGroup.S]
    · norm_num [ModularGroup.S]

/-- Explicit rational systole lower bound `4 / 53 ≤ latticeSystoleSL shearSwapExample`. -/
theorem shearSwapExample_mem_unimodularSystoleLocus :
    shearSwapExample ∈ unimodularSystoleLocus 2 (4 / 53) := by
  rw [mem_unimodularSystoleLocus_iff]
  refine le_trans ?_ (inv_invEntryL1Bound_le_latticeSystoleSL shearSwapExample)
  have hbound : invEntryL1Bound shearSwapExample = 53 / 4 := by
    have h00 : shearSwapExample.1 0 0 = -2 := rfl
    have h01 : shearSwapExample.1 0 1 = -10 := rfl
    have h10 : shearSwapExample.1 1 0 = 1 / 8 := rfl
    have h11 : shearSwapExample.1 1 1 = 1 / 8 := rfl
    unfold invEntryL1Bound
    rw [coe_inv_eq_adjugate, Matrix.adjugate_fin_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      h00, h01, h10, h11]
    norm_num
  rw [hbound]
  norm_num

/-- `shearSwapReducer` carries `shearSwapExample ∉ canonicalSiegelDomain 2` into the compact Mahler
core `canonicalSiegelDomain 2 ∩ unimodularSystoleLocus 2 (4 / 53)`. -/
theorem shearSwapExample_reduces_into_compact_core :
    shearSwapExample * slIntToReal 2 shearSwapReducer ∈
      canonicalSiegelDomain 2 ∩ unimodularSystoleLocus 2 (4 / 53) := by
  refine ⟨?_, ?_⟩
  · rw [mem_canonicalSiegelDomain_iff, ← classicalSiegelSet_eq_siegelDomain]
    exact shearSwapExample_mul_reducer_mem_classicalSiegelSet
  · exact (mul_slInt_mem_unimodularSystoleLocus_iff shearSwapExample shearSwapReducer).mpr
      shearSwapExample_mem_unimodularSystoleLocus

/-- **Sharpness of `t ≥ 2 / √3`**: for `t < 2 / √3`, `siegelDomain 2 t u` is NOT a Siegel reduction
domain for `SL(2, ℤ)`. -/
theorem not_isSiegelReductionDomain_siegelDomain_two_of_lt {t u : ℝ}
    (ht : t < 2 / Real.sqrt 3) :
    ¬ IsSiegelReductionDomain 2 (siegelDomain 2 t u) := by
  intro hS
  have hsurj : ∀ g : SL(2, ℝ), ∃ γ : SL(2, ℤ), g * slIntToReal 2 γ ∈ classicalSiegelSet 2 t u := by
    intro g
    rw [classicalSiegelSet_eq_siegelDomain]
    exact hS.right_slInt_surjective g
  exact not_forall_exists_mul_slInt_mem_classicalSiegelSet_of_lt t ht u hsurj

/-- Exact threshold characterization of Siegel reduction domains in rank `2` when `1 / 2 ≤ u`. -/
theorem isSiegelReductionDomain_siegelDomain_two_iff {t u : ℝ} (hu : (1 / 2 : ℝ) ≤ u) :
    IsSiegelReductionDomain 2 (siegelDomain 2 t u) ↔ 2 / Real.sqrt 3 ≤ t := by
  constructor
  · intro hS
    by_contra hlt
    exact not_isSiegelReductionDomain_siegelDomain_two_of_lt (lt_of_not_ge hlt) hS
  · intro ht
    exact isSiegelReductionDomain_siegelDomain 2 ht hu

/-- **Non-Cocompactness of `SL(2, ℤ)` in `SL(2, ℝ)` (Sharpness of `ε > 0` in Mahler's Criterion)**:
no compact subset `K ⊆ SL(2, ℝ)` meets every right `SL(2, ℤ)`-coset of `SL(2, ℝ)`. -/
theorem not_exists_isCompact_mul_slInt_univ_two :
    ¬ ∃ K : Set SL(2, ℝ), IsCompact K ∧
      ∀ g : SL(2, ℝ), ∃ γ : SL(2, ℤ), g * slIntToReal 2 γ ∈ K := by
  rintro ⟨K, hK, hcov⟩
  have hmahler : ∃ K' : Set SL(2, ℝ), IsCompact K' ∧
      ∀ g ∈ (Set.univ : Set SL(2, ℝ)), ∃ γ : SL(2, ℤ), g * slIntToReal 2 γ ∈ K' :=
    ⟨K, hK, fun g _ ↦ hcov g⟩
  obtain ⟨ε, hε, huniv⟩ := (mahler_compactness_iff (Set.univ : Set SL(2, ℝ))).mp hmahler
  let x : ℝ := max 1 (ε⁻¹ + 1)
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : x ≠ 0 := by linarith
  have hmem : hyperbolicCuspSL2 x hx0 ∈ unimodularSystoleLocus 2 ε := huniv trivial
  rw [mem_unimodularSystoleLocus_iff, latticeSystoleSL_hyperbolicCuspSL2 hx1] at hmem
  have hx_gt : ε⁻¹ < x := lt_of_lt_of_le (by linarith) (le_max_right 1 (ε⁻¹ + 1))
  have hlt : x⁻¹ < ε := (inv_lt_comm₀ hε (by linarith)).mp hx_gt
  linarith

end WitnessesAndSharpness

end Algebra.ArithmeticGroups.SiegelReductionDomain
