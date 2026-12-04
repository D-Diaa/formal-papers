/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DualPolarGraph
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Projectivization.ClassicalPolarSpace

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card

/-!
# Regular Systems, Hemisystems, Spreads, Ovoids, and $k$-Systems of Classical Polar Spaces

This module develops regular systems, hemisystems, spreads, partial spreads, ovoids, partial
ovoids, and Shult–Thas $k$-systems of finite classical polar spaces across all six families and all
characteristics on `ClassicalPolarAmbient`, `IsSingularSubspace`, and `SimpleGraph.PolarGenerator`:

1. `PolarSingularSubspace`, `polarGeneratorEquiv`: totally singular $k$-dimensional vector subspaces
   (projective $(k - 1)$-spaces) of `(F, t, d)`.
2. `IsPolarRegularSystem`, `IsPolarHemisystem`, `IsPolarPartialSpread`, `IsPolarSpread`,
   `IsPolarPartialOvoid`, `IsPolarOvoid`, `IsPolarKSystem`: incidence predicates and `simp`/`def`
   unfolding APIs.
3. `IsPolarRegularSystem.card_eq`, `IsPolarRegularSystem.mono_dim`, `IsPolarRegularSystem.sdiff`,
   `IsPolarRegularSystem.union`, `isPolarRegularSystem_empty`, `isPolarRegularSystem_univ`,
   `isPolarHemisystem_iff_card`, `isPolarSpread_iff_isPolarRegularSystem`: double-counting
   cardinality formulas and algebraic closure properties.
4. `IsPolarKSystem.isPolarRegularSystem`: construction of point-regular systems from $k$-systems.
5. Unconditional $\mathbb{F}_2$-polar system witnesses under standard Lean axioms.
-/

public section

open scoped Matrix
open SimpleGraph

namespace Projectivization

/-! ### 1. Totally Singular Subspaces, Regular Systems, Spreads, Ovoids, and $k$-Systems -/

section Definitions

variable {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
  (ht : t.AdmissibleField F) (d : ℕ)

/-- Totally singular $k$-dimensional vector subspaces (projective $(k - 1)$-spaces) of
`(F, t, d)`. -/
abbrev PolarSingularSubspace (k : ℕ) : Type _ :=
  {S : Submodule F (ClassicalPolarAmbient F t d) //
    IsSingularSubspace ht d S ∧ Module.finrank F S = k}

/-- Canonical `Fintype` instance on `PolarSingularSubspace ht d k`. -/
noncomputable instance PolarSingularSubspace.instFintype (k : ℕ) :
    Fintype (PolarSingularSubspace ht d k) :=
  let _ : Finite (ClassicalPolarAmbient F t d) := Module.finite_of_finite F
  let _ : Finite (Submodule F (ClassicalPolarAmbient F t d)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  Fintype.ofFinite _

/-- Canonical equivalence between `PolarSingularSubspace ht d d` and
`SimpleGraph.PolarGenerator ht d`. -/
@[expose] def polarGeneratorEquiv : PolarSingularSubspace ht d d ≃ PolarGenerator ht d where
  toFun S := ⟨S.1, (isGenerator_iff ht d).mpr S.2⟩
  invFun W := ⟨W.1, (isGenerator_iff ht d).mp W.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolding lemma for `polarGeneratorEquiv`. -/
@[simp]
theorem polarGeneratorEquiv_apply_coe (S : PolarSingularSubspace ht d d) :
    (polarGeneratorEquiv ht d S).1 = S.1 :=
  rfl

/-- Unfolding lemma for `polarGeneratorEquiv.symm`. -/
@[simp]
theorem polarGeneratorEquiv_symm_apply_coe (W : PolarGenerator ht d) :
    ((polarGeneratorEquiv ht d).symm W).1 = W.1 :=
  rfl

/-- A `Finset` `R` of generators is an `m`-regular system with respect to $(k - 1)$-spaces
(`1 ≤ k < d`) if every totally singular `k`-dimensional vector subspace lies in `m` members
of `R`. -/
@[expose] def IsPolarRegularSystem (k m : ℕ) (R : Finset (PolarGenerator ht d)) : Prop :=
  1 ≤ k ∧ k < d ∧
    ∀ S : PolarSingularSubspace ht d k,
      (by classical exact (R.filter fun W : PolarGenerator ht d ↦ S.1 ≤ W.1).card) = m

/-- Definitional unfolding of `IsPolarRegularSystem`. -/
theorem isPolarRegularSystem_def (k m : ℕ) (R : Finset (PolarGenerator ht d)) :
    IsPolarRegularSystem ht d k m R = (1 ≤ k ∧ k < d ∧
      ∀ S : PolarSingularSubspace ht d k,
        (by classical exact (R.filter fun W : PolarGenerator ht d ↦ S.1 ≤ W.1).card) = m) :=
  rfl

/-- Logical unfolding of `IsPolarRegularSystem` with arbitrary `DecidableRel` on subspaces. -/
@[simp]
theorem isPolarRegularSystem_iff {k m : ℕ} {R : Finset (PolarGenerator ht d)} :
    IsPolarRegularSystem ht d k m R ↔ 1 ≤ k ∧ k < d ∧
      ∀ S : PolarSingularSubspace ht d k,
        (by classical exact (R.filter fun W : PolarGenerator ht d ↦ S.1 ≤ W.1).card) = m :=
  Iff.rfl

/-- `IsPolarHemisystem ht d k R` asserts that `R` is an `m`-regular system w.r.t.
$(k - 1)$-spaces whose replication number `m` is half the generator pencil size
`dualPolarResidueCount q (t.qPowE q) (d - k)`. -/
@[expose] def IsPolarHemisystem (k : ℕ) (R : Finset (PolarGenerator ht d)) : Prop :=
  let q := Fintype.card F
  let pencil := dualPolarResidueCount q (t.qPowE q) (d - k)
  2 ∣ pencil ∧ IsPolarRegularSystem ht d k (pencil / 2) R

/-- Definitional unfolding of `IsPolarHemisystem`. -/
theorem isPolarHemisystem_def (k : ℕ) (R : Finset (PolarGenerator ht d)) :
    IsPolarHemisystem ht d k R =
      (2 ∣ dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k) ∧
        IsPolarRegularSystem ht d k
          (dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k) / 2) R) :=
  rfl

/-- Logical unfolding of `IsPolarHemisystem`. -/
@[simp]
theorem isPolarHemisystem_iff {k : ℕ} {R : Finset (PolarGenerator ht d)} :
    IsPolarHemisystem ht d k R ↔
      2 ∣ dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k) ∧
        IsPolarRegularSystem ht d k
          (dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k) / 2) R :=
  Iff.rfl

/-- A set `S` of generators is a partial spread if distinct members intersect trivially
(`X.1 ⊓ Y.1 = ⊥`). -/
@[expose] def IsPolarPartialSpread (S : Finset (PolarGenerator ht d)) : Prop :=
  (S : Set (PolarGenerator ht d)).Pairwise fun X Y ↦ X.1 ⊓ Y.1 = ⊥

/-- Definitional unfolding of `IsPolarPartialSpread`. -/
theorem isPolarPartialSpread_def (S : Finset (PolarGenerator ht d)) :
    IsPolarPartialSpread ht d S =
      ((S : Set (PolarGenerator ht d)).Pairwise fun X Y ↦ X.1 ⊓ Y.1 = ⊥) :=
  rfl

/-- Logical unfolding of `IsPolarPartialSpread`. -/
@[simp]
theorem isPolarPartialSpread_iff {S : Finset (PolarGenerator ht d)} :
    IsPolarPartialSpread ht d S ↔
      (S : Set (PolarGenerator ht d)).Pairwise fun X Y ↦ X.1 ⊓ Y.1 = ⊥ :=
  Iff.rfl

/-- A set `S` of generators of `(F, t, d)` (`1 ≤ d`) is a spread if every singular projective
point (`PolarSingularSubspace ht d 1`) lies in a unique member of `S`. -/
@[expose] def IsPolarSpread (S : Finset (PolarGenerator ht d)) : Prop :=
  1 ≤ d ∧ ∀ P : PolarSingularSubspace ht d 1, ∃! W ∈ S, P.1 ≤ W.1

/-- Definitional unfolding of `IsPolarSpread`. -/
theorem isPolarSpread_def (S : Finset (PolarGenerator ht d)) :
    IsPolarSpread ht d S =
      (1 ≤ d ∧ ∀ P : PolarSingularSubspace ht d 1, ∃! W ∈ S, P.1 ≤ W.1) :=
  rfl

/-- Logical unfolding of `IsPolarSpread`. -/
@[simp]
theorem isPolarSpread_iff {S : Finset (PolarGenerator ht d)} :
    IsPolarSpread ht d S ↔ 1 ≤ d ∧ ∀ P : PolarSingularSubspace ht d 1, ∃! W ∈ S, P.1 ≤ W.1 :=
  Iff.rfl

/-- A set `O` of singular projective points (`PolarSingularSubspace ht d 1`) is a partial ovoid if
every generator contains at most one element of `O`. -/
@[expose] def IsPolarPartialOvoid (O : Finset (PolarSingularSubspace ht d 1)) : Prop :=
  ∀ W : PolarGenerator ht d, ∀ P₁ ∈ O, P₁.1 ≤ W.1 → ∀ P₂ ∈ O, P₂.1 ≤ W.1 → P₁ = P₂

/-- Definitional unfolding of `IsPolarPartialOvoid`. -/
theorem isPolarPartialOvoid_def (O : Finset (PolarSingularSubspace ht d 1)) :
    IsPolarPartialOvoid ht d O =
      (∀ W : PolarGenerator ht d, ∀ P₁ ∈ O, P₁.1 ≤ W.1 → ∀ P₂ ∈ O, P₂.1 ≤ W.1 → P₁ = P₂) :=
  rfl

/-- Logical unfolding of `IsPolarPartialOvoid`. -/
@[simp]
theorem isPolarPartialOvoid_iff {O : Finset (PolarSingularSubspace ht d 1)} :
    IsPolarPartialOvoid ht d O ↔
      ∀ W : PolarGenerator ht d, ∀ P₁ ∈ O, P₁.1 ≤ W.1 → ∀ P₂ ∈ O, P₂.1 ≤ W.1 → P₁ = P₂ :=
  Iff.rfl

/-- A set `O` of singular projective points of `(F, t, d)` (`1 ≤ d`) is an ovoid if every
generator contains a unique element of `O`. -/
@[expose] def IsPolarOvoid (O : Finset (PolarSingularSubspace ht d 1)) : Prop :=
  1 ≤ d ∧ ∀ W : PolarGenerator ht d, ∃! P ∈ O, P.1 ≤ W.1

/-- Definitional unfolding of `IsPolarOvoid`. -/
theorem isPolarOvoid_def (O : Finset (PolarSingularSubspace ht d 1)) :
    IsPolarOvoid ht d O = (1 ≤ d ∧ ∀ W : PolarGenerator ht d, ∃! P ∈ O, P.1 ≤ W.1) :=
  rfl

/-- Logical unfolding of `IsPolarOvoid`. -/
@[simp]
theorem isPolarOvoid_iff {O : Finset (PolarSingularSubspace ht d 1)} :
    IsPolarOvoid ht d O ↔ 1 ≤ d ∧ ∀ W : PolarGenerator ht d, ∃! P ∈ O, P.1 ≤ W.1 :=
  Iff.rfl

/-- A Shult–Thas `k`-system (`1 ≤ k ≤ d - 2`, i.e., `k + 1`-dimensional totally singular
subspaces) of `(F, t, d)` is a set `S` of `t.qPowE q * q ^ (d - 1) + 1` subspaces such that
any generator containing `U ∈ S` meets every `U' ∈ S` with `U' ≠ U` trivially
(`U'.1 ⊓ W.1 = ⊥`). -/
@[expose] def IsPolarKSystem (k : ℕ) (S : Finset (PolarSingularSubspace ht d (k + 1))) : Prop :=
  1 ≤ k ∧ k + 2 ≤ d ∧
    S.card = t.qPowE (Fintype.card F) * (Fintype.card F) ^ (d - 1) + 1 ∧
    ∀ U ∈ S, ∀ W : PolarGenerator ht d, U.1 ≤ W.1 → ∀ U' ∈ S, U' ≠ U → U'.1 ⊓ W.1 = ⊥

/-- Definitional unfolding of `IsPolarKSystem`. -/
theorem isPolarKSystem_def (k : ℕ) (S : Finset (PolarSingularSubspace ht d (k + 1))) :
    IsPolarKSystem ht d k S =
      (1 ≤ k ∧ k + 2 ≤ d ∧
        S.card = t.qPowE (Fintype.card F) * (Fintype.card F) ^ (d - 1) + 1 ∧
        ∀ U ∈ S, ∀ W : PolarGenerator ht d, U.1 ≤ W.1 →
          ∀ U' ∈ S, U' ≠ U → U'.1 ⊓ W.1 = ⊥) :=
  rfl

/-- Logical unfolding of `IsPolarKSystem`. -/
@[simp]
theorem isPolarKSystem_iff {k : ℕ} {S : Finset (PolarSingularSubspace ht d (k + 1))} :
    IsPolarKSystem ht d k S ↔
      1 ≤ k ∧ k + 2 ≤ d ∧
        S.card = t.qPowE (Fintype.card F) * (Fintype.card F) ^ (d - 1) + 1 ∧
        ∀ U ∈ S, ∀ W : PolarGenerator ht d, U.1 ≤ W.1 →
          ∀ U' ∈ S, U' ≠ U → U'.1 ⊓ W.1 = ⊥ :=
  Iff.rfl

end Definitions

/-! ### 2. Cardinality and Algebraic Properties of Regular Systems (Lemma `properties`) -/

section Properties

variable {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
  {ht : t.AdmissibleField F} {d : ℕ}

/-- Every generator of `(F, t, d)` contains `qBinom (Fintype.card F) d k` subspaces of vector
dimension `k`. -/
private lemma card_singularSubspaces_le_generator (k : ℕ) (W : PolarGenerator ht d)
    [DecidablePred fun S : PolarSingularSubspace ht d k ↦ S.1 ≤ W.1] :
    (Finset.univ.filter fun S : PolarSingularSubspace ht d k ↦ S.1 ≤ W.1).card =
      qBinom (Fintype.card F) d k := by
  classical
  let e : {S : PolarSingularSubspace ht d k // S.1 ≤ W.1} ≃
      {S : Submodule F (ClassicalPolarAmbient F t d) // S ≤ W.1 ∧ Module.finrank F S = k} :=
    ⟨fun ⟨S, hSW⟩ ↦ ⟨S.1, hSW, S.2.2⟩,
      fun ⟨S, hSW, hk⟩ ↦ ⟨⟨S, (W.isSingular ht).mono hSW, hk⟩, hSW⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Submodule.natCard_le_and_finrank_eq W.1 k, W.finrank_eq ht, Nat.card_eq_fintype_card]

/-- Total number of `k`-dimensional totally singular subspaces of `(F, t, d)` (`k ≤ d`). -/
theorem card_polarSingularSubspace_mul_residueCount {k : ℕ} (_hk : k ≤ d) :
    Fintype.card (PolarSingularSubspace ht d k) *
        dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k) =
      Fintype.card (PolarGenerator ht d) * qBinom (Fintype.card F) d k := by
  classical
  let Flags := {p : PolarSingularSubspace ht d k × PolarGenerator ht d // p.1.1 ≤ p.2.1}
  have hL : Fintype.card Flags =
      Fintype.card (PolarSingularSubspace ht d k) *
        dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k) := by
    let eL : Flags ≃ Σ S : PolarSingularSubspace ht d k,
        {W : PolarGenerator ht d // S.1 ≤ W.1} :=
      ⟨fun ⟨⟨S, W⟩, h⟩ ↦ ⟨S, ⟨W, h⟩⟩, fun ⟨S, ⟨W, h⟩⟩ ↦ ⟨⟨S, W⟩, h⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eL, Fintype.card_sigma]
    have hconst : ∀ S : PolarSingularSubspace ht d k,
        Fintype.card {W : PolarGenerator ht d // S.1 ≤ W.1} =
          dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k) := by
      intro S
      rw [Fintype.card_subtype, card_generators_containing_singular ht S.2.1, S.2.2]
    simp [hconst]
  have hR : Fintype.card Flags =
      Fintype.card (PolarGenerator ht d) * qBinom (Fintype.card F) d k := by
    let eR : Flags ≃ Σ W : PolarGenerator ht d,
        {S : PolarSingularSubspace ht d k // S.1 ≤ W.1} :=
      ⟨fun ⟨⟨S, W⟩, h⟩ ↦ ⟨W, ⟨S, h⟩⟩, fun ⟨W, ⟨S, h⟩⟩ ↦ ⟨⟨S, W⟩, h⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eR, Fintype.card_sigma]
    have hconst : ∀ W : PolarGenerator ht d,
        Fintype.card {S : PolarSingularSubspace ht d k // S.1 ≤ W.1} =
          qBinom (Fintype.card F) d k := by
      intro W
      rw [Fintype.card_subtype, card_singularSubspaces_le_generator]
    simp [hconst]
  exact hL.symm.trans hR

/-- Product relation between `dualPolarResidueCount` at `d` and `d - k` (`k ≤ d`). -/
theorem dualPolarResidueCount_eq_mul_Ico (q qPowE : ℕ) {d k : ℕ} (_hk : k ≤ d) :
    dualPolarResidueCount q qPowE d =
      dualPolarResidueCount q qPowE (d - k) *
        ∏ j ∈ Finset.Ico (d - k) d, (qPowE * q ^ j + 1) := by
  rw [dualPolarResidueCount_def, dualPolarResidueCount_def, ← Nat.Ico_zero_eq_range,
    ← Nat.Ico_zero_eq_range]
  exact (Finset.prod_Ico_consecutive (fun j ↦ qPowE * q ^ j + 1)
    (Nat.zero_le (d - k)) (Nat.sub_le d k)).symm

/-- Reindexed product form $\prod_{j = d-k}^{d-1} (q^e q^j + 1) = \prod_{i=1}^k (q^{d+e-i} + 1)$. -/
theorem prod_Ico_residue_eq_prod_Icc (q qPowE : ℕ) {d k : ℕ} (hk : k ≤ d) :
    (∏ j ∈ Finset.Ico (d - k) d, (qPowE * q ^ j + 1)) =
      ∏ i ∈ Finset.Icc 1 k, (qPowE * q ^ (d - i) + 1) := by
  refine Finset.prod_bij (fun j _ ↦ d - j) (fun j hj ↦ ?_) (fun a ha b hb hab ↦ ?_)
    (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc]
    omega
  · rw [Finset.mem_Ico] at ha hb
    omega
  · rw [Finset.mem_Icc] at hi
    refine ⟨d - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · rw [Finset.mem_Ico] at hj
    rw [Nat.sub_sub_self hj.2.le]

/-- **Lemma `properties` (1) (Cardinality of an $m$-regular system)**:
If `R` is an `m`-regular system w.r.t. $(k - 1)$-spaces of $\mathcal{P}_{d,e}$, then
$|R| = m \prod_{j = d - k}^{d - 1} (q^{e + j} + 1)$. -/
theorem IsPolarRegularSystem.card_eq {k m : ℕ} {R : Finset (PolarGenerator ht d)}
    (hR : IsPolarRegularSystem ht d k m R) :
    R.card = m * ∏ j ∈ Finset.Ico (d - k) d,
      (t.qPowE (Fintype.card F) * (Fintype.card F) ^ j + 1) := by
  classical
  obtain ⟨_, hkd, hcount⟩ := hR
  let q := Fintype.card F
  let qPowE := t.qPowE q
  let prodK := ∏ j ∈ Finset.Ico (d - k) d, (qPowE * q ^ j + 1)
  let Flags := {p : PolarSingularSubspace ht d k × PolarGenerator ht d //
    p.1.1 ≤ p.2.1 ∧ p.2 ∈ R}
  have hL : Fintype.card Flags = Fintype.card (PolarSingularSubspace ht d k) * m := by
    let eL : Flags ≃ Σ S : PolarSingularSubspace ht d k,
        {W : PolarGenerator ht d // W ∈ R ∧ S.1 ≤ W.1} :=
      ⟨fun ⟨⟨S, W⟩, h1, h2⟩ ↦ ⟨S, ⟨W, h2, h1⟩⟩,
        fun ⟨S, ⟨W, h2, h1⟩⟩ ↦ ⟨⟨S, W⟩, h1, h2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eL, Fintype.card_sigma]
    have hS : ∀ S : PolarSingularSubspace ht d k,
        Fintype.card {W : PolarGenerator ht d // W ∈ R ∧ S.1 ≤ W.1} = m := by
      intro S
      rw [Fintype.card_subtype, ← Finset.filter_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      convert hcount S
    simp [hS]
  have hR' : Fintype.card Flags = R.card * qBinom q d k := by
    let eR : Flags ≃ Σ W : R, {S : PolarSingularSubspace ht d k // S.1 ≤ W.1.1} :=
      ⟨fun ⟨⟨S, W⟩, h1, h2⟩ ↦ ⟨⟨W, h2⟩, ⟨S, h1⟩⟩,
        fun ⟨⟨W, h2⟩, ⟨S, h1⟩⟩ ↦ ⟨⟨S, W⟩, h1, h2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eR, Fintype.card_sigma]
    have hW : ∀ W : R, Fintype.card {S : PolarSingularSubspace ht d k // S.1 ≤ W.1.1} =
        qBinom q d k := by
      intro W
      rw [Fintype.card_subtype, card_singularSubspaces_le_generator]
    simp [hW]
  have htot := card_polarSingularSubspace_mul_residueCount (ht := ht) hkd.le
  rw [natCard_polarGenerator, dualPolarResidueCount_eq_mul_Ico q qPowE hkd.le] at htot
  have hres_pos : 0 < dualPolarResidueCount q qPowE (d - k) := by
    rw [dualPolarResidueCount_def]
    exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
  have hS_card : Fintype.card (PolarSingularSubspace ht d k) = prodK * qBinom q d k :=
    Nat.eq_of_mul_eq_mul_right hres_pos (by
      calc Fintype.card (PolarSingularSubspace ht d k) * dualPolarResidueCount q qPowE (d - k)
          = (dualPolarResidueCount q qPowE (d - k) * prodK) * qBinom q d k := htot
        _ = (prodK * qBinom q d k) * dualPolarResidueCount q qPowE (d - k) := by ring)
  rw [hS_card] at hL
  have hqB_pos : 0 < qBinom q d k := Nat.qBinom_pos q hkd.le
  exact Nat.eq_of_mul_eq_mul_right hqB_pos (by
    calc R.card * qBinom q d k
        = (prodK * qBinom q d k) * m := hR'.symm.trans hL
      _ = (m * prodK) * qBinom q d k := by ring)

/-- Every `m`-regular system has `m` bounded above by the generator pencil size
`dualPolarResidueCount q (t.qPowE q) (d - k)`. -/
theorem IsPolarRegularSystem.le_residueCount {k m : ℕ} {R : Finset (PolarGenerator ht d)}
    (hR : IsPolarRegularSystem ht d k m R) :
    m ≤ dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k) := by
  classical
  have hcard : R.card ≤ Fintype.card (PolarGenerator ht d) := Finset.card_le_univ R
  rw [hR.card_eq, natCard_polarGenerator,
    dualPolarResidueCount_eq_mul_Ico (Fintype.card F) (t.qPowE (Fintype.card F)) hR.2.1.le] at hcard
  have hcard' : m * ∏ j ∈ Finset.Ico (d - k) d,
        (t.qPowE (Fintype.card F) * (Fintype.card F) ^ j + 1) ≤
      dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k) *
        ∏ j ∈ Finset.Ico (d - k) d,
          (t.qPowE (Fintype.card F) * (Fintype.card F) ^ j + 1) := hcard
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico (d - k) d,
      (t.qPowE (Fintype.card F) * (Fintype.card F) ^ j + 1) :=
    Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
  exact Nat.le_of_mul_le_mul_right hcard' hprod_pos

/-- **Lemma `properties` (2) (Restriction to lower-dimensional subspaces)**:
An `m`-regular system w.r.t. $(k - 1)$-spaces is also regular w.r.t. $(k' - 1)$-spaces for any
`1 ≤ k' ≤ k`. -/
theorem IsPolarRegularSystem.mono_dim {k k' m : ℕ} {R : Finset (PolarGenerator ht d)}
    (hR : IsPolarRegularSystem ht d k m R) (hk'1 : 1 ≤ k') (hk'k : k' ≤ k) :
    IsPolarRegularSystem ht d k'
      (m * ∏ j ∈ Finset.Ico (d - k) (d - k'),
        (t.qPowE (Fintype.card F) * (Fintype.card F) ^ j + 1)) R := by
  classical
  obtain ⟨_, hkd, hcount⟩ := hR
  refine ⟨hk'1, lt_of_le_of_lt hk'k hkd, fun T ↦ ?_⟩
  let q := Fintype.card F
  let qPowE := t.qPowE q
  let stepProd := ∏ j ∈ Finset.Ico (d - k) (d - k'), (qPowE * q ^ j + 1)
  let Flags := {p : PolarSingularSubspace ht d k × PolarGenerator ht d //
    T.1 ≤ p.1.1 ∧ p.1.1 ≤ p.2.1 ∧ p.2 ∈ R}
  have hL : Fintype.card Flags =
      Fintype.card {S : PolarSingularSubspace ht d k // T.1 ≤ S.1} * m := by
    let eL : Flags ≃ Σ S : {S : PolarSingularSubspace ht d k // T.1 ≤ S.1},
        {W : PolarGenerator ht d // W ∈ R ∧ S.1.1 ≤ W.1} :=
      ⟨fun ⟨⟨S, W⟩, hTS, hSW, hWR⟩ ↦ ⟨⟨S, hTS⟩, ⟨W, hWR, hSW⟩⟩,
        fun ⟨⟨S, hTS⟩, ⟨W, hWR, hSW⟩⟩ ↦ ⟨⟨S, W⟩, hTS, hSW, hWR⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eL, Fintype.card_sigma]
    have hS : ∀ S : {S : PolarSingularSubspace ht d k // T.1 ≤ S.1},
        Fintype.card {W : PolarGenerator ht d // W ∈ R ∧ S.1.1 ≤ W.1} = m := by
      intro S
      rw [Fintype.card_subtype, ← Finset.filter_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      convert hcount S.1
    simp [hS]
  have hR' : Fintype.card Flags =
      (R.filter fun W : PolarGenerator ht d ↦ T.1 ≤ W.1).card * qBinom q (d - k') (k - k') := by
    let RT := R.filter fun W : PolarGenerator ht d ↦ T.1 ≤ W.1
    let eR : Flags ≃ Σ W : RT,
        {S : PolarSingularSubspace ht d k // T.1 ≤ S.1 ∧ S.1 ≤ W.1.1} :=
      { toFun := fun ⟨⟨S, W⟩, hTS, hSW, hWR⟩ ↦
          ⟨⟨W, Finset.mem_filter.mpr ⟨hWR, hTS.trans hSW⟩⟩, ⟨S, hTS, hSW⟩⟩
        invFun := fun ⟨⟨W, hW⟩, ⟨S, hTS, hSW⟩⟩ ↦
          ⟨⟨S, W⟩, hTS, hSW, (Finset.mem_filter.mp hW).1⟩
        left_inv := fun ⟨⟨_, _⟩, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr eR, Fintype.card_sigma]
    have hW : ∀ W : RT,
        Fintype.card {S : PolarSingularSubspace ht d k // T.1 ≤ S.1 ∧ S.1 ≤ W.1.1} =
          qBinom q (d - k') (k - k') := by
      intro W
      have hTW : T.1 ≤ W.1.1 := (Finset.mem_filter.mp W.2).2
      let eSub : {S : PolarSingularSubspace ht d k // T.1 ≤ S.1 ∧ S.1 ≤ W.1.1} ≃
          {S : Submodule F (ClassicalPolarAmbient F t d) //
            T.1 ≤ S ∧ S ≤ W.1.1 ∧ Module.finrank F S = k} :=
        ⟨fun ⟨S, h1, h2⟩ ↦ ⟨S.1, h1, h2, S.2.2⟩,
          fun ⟨S, h1, h2, hk⟩ ↦ ⟨⟨S, (W.1.isSingular ht).mono h2, hk⟩, h1, h2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hsub := Submodule.natCard_le_and_le_and_finrank_eq hTW (k - k')
      have hadd : Module.finrank F T.1 + (k - k') = k := by rw [T.2.2]; omega
      rw [hadd, T.2.2, W.1.finrank_eq ht] at hsub
      change Nat.card {S : Submodule F (ClassicalPolarAmbient F t d) //
        T.1 ≤ S ∧ S ≤ W.1.1 ∧
          Module.finrank F S = k} = qBinom (Nat.card F) (d - k') (k - k') at hsub
      rw [Nat.card_eq_fintype_card (α := F)] at hsub
      exact (Fintype.card_congr eSub).trans (Nat.card_eq_fintype_card.symm.trans hsub)
    simp [RT, hW]
  have hS_above : Fintype.card {S : PolarSingularSubspace ht d k // T.1 ≤ S.1} =
      stepProd * qBinom q (d - k') (k - k') := by
    let FlagsAll := {p : PolarSingularSubspace ht d k × PolarGenerator ht d //
      T.1 ≤ p.1.1 ∧ p.1.1 ≤ p.2.1}
    have hA1 : Fintype.card FlagsAll =
        Fintype.card {S : PolarSingularSubspace ht d k // T.1 ≤ S.1} *
          dualPolarResidueCount q qPowE (d - k) := by
      let e1 : FlagsAll ≃ Σ S : {S : PolarSingularSubspace ht d k // T.1 ≤ S.1},
          {W : PolarGenerator ht d // S.1.1 ≤ W.1} :=
        ⟨fun ⟨p, h1, h2⟩ ↦ ⟨⟨p.1, h1⟩, ⟨p.2, h2⟩⟩,
          fun ⟨⟨S, h1⟩, ⟨W, h2⟩⟩ ↦ ⟨⟨S, W⟩, h1, h2⟩,
          fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
      rw [Fintype.card_congr e1, Fintype.card_sigma]
      have hS1 : ∀ S : {S : PolarSingularSubspace ht d k // T.1 ≤ S.1},
          Fintype.card {W : PolarGenerator ht d // S.1.1 ≤ W.1} =
            dualPolarResidueCount q qPowE (d - k) := by
        intro S
        rw [Fintype.card_subtype, card_generators_containing_singular ht S.1.2.1, S.1.2.2]
      simp [hS1]
    have hA2 : Fintype.card FlagsAll =
        dualPolarResidueCount q qPowE (d - k') * qBinom q (d - k') (k - k') := by
      let GenT := {W : PolarGenerator ht d // T.1 ≤ W.1}
      let e2 : FlagsAll ≃ Σ W : GenT,
          {S : PolarSingularSubspace ht d k // T.1 ≤ S.1 ∧ S.1 ≤ W.1.1} :=
        { toFun := fun ⟨⟨S, W⟩, h1, h2⟩ ↦ ⟨⟨W, h1.trans h2⟩, ⟨S, h1, h2⟩⟩
          invFun := fun ⟨⟨W, _⟩, ⟨S, h1, h2⟩⟩ ↦ ⟨⟨S, W⟩, h1, h2⟩
          left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
      rw [Fintype.card_congr e2, Fintype.card_sigma]
      have hW2 : ∀ W : GenT,
          Fintype.card {S : PolarSingularSubspace ht d k // T.1 ≤ S.1 ∧ S.1 ≤ W.1.1} =
            qBinom q (d - k') (k - k') := by
        intro W
        let eSub : {S : PolarSingularSubspace ht d k // T.1 ≤ S.1 ∧ S.1 ≤ W.1.1} ≃
            {S : Submodule F (ClassicalPolarAmbient F t d) //
              T.1 ≤ S ∧ S ≤ W.1.1 ∧ Module.finrank F S = k} :=
          ⟨fun ⟨S, h1, h2⟩ ↦ ⟨S.1, h1, h2, S.2.2⟩,
            fun ⟨S, h1, h2, hk⟩ ↦ ⟨⟨S, (W.1.isSingular ht).mono h2, hk⟩, h1, h2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        have hsub := Submodule.natCard_le_and_le_and_finrank_eq W.2 (k - k')
        have hadd : Module.finrank F T.1 + (k - k') = k := by rw [T.2.2]; omega
        rw [hadd, T.2.2, W.1.finrank_eq ht] at hsub
        change Nat.card {S : Submodule F (ClassicalPolarAmbient F t d) //
          T.1 ≤ S ∧ S ≤ W.1.1 ∧
            Module.finrank F S = k} = qBinom (Nat.card F) (d - k') (k - k') at hsub
        rw [Nat.card_eq_fintype_card (α := F)] at hsub
        exact (Fintype.card_congr eSub).trans (Nat.card_eq_fintype_card.symm.trans hsub)
      simp only [hW2, Finset.sum_const, Finset.card_univ, smul_eq_mul, GenT]
      rw [Fintype.card_subtype, card_generators_containing_singular ht T.2.1, T.2.2]
    have hsplit : dualPolarResidueCount q qPowE (d - k') =
        dualPolarResidueCount q qPowE (d - k) * stepProd := by
      rw [dualPolarResidueCount_def, dualPolarResidueCount_def, ← Nat.Ico_zero_eq_range,
        ← Nat.Ico_zero_eq_range]
      exact (Finset.prod_Ico_consecutive (fun j ↦ qPowE * q ^ j + 1)
        (Nat.zero_le (d - k)) (Nat.sub_le_sub_left hk'k d)).symm
    have hres_pos : 0 < dualPolarResidueCount q qPowE (d - k) := by
      rw [dualPolarResidueCount_def]
      exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
    exact Nat.eq_of_mul_eq_mul_right hres_pos (by
      calc Fintype.card {S : PolarSingularSubspace ht d k // T.1 ≤ S.1} *
              dualPolarResidueCount q qPowE (d - k)
          = Fintype.card FlagsAll := hA1.symm
        _ = (dualPolarResidueCount q qPowE (d - k) * stepProd) *
              qBinom q (d - k') (k - k') := by rw [hA2, hsplit]
        _ = (stepProd * qBinom q (d - k') (k - k')) *
              dualPolarResidueCount q qPowE (d - k) := by ring)
  rw [hS_above] at hL
  have hqB_pos : 0 < qBinom q (d - k') (k - k') :=
    Nat.qBinom_pos q (Nat.sub_le_sub_right hkd.le k')
  convert Nat.eq_of_mul_eq_mul_right hqB_pos (by
    calc (R.filter fun W : PolarGenerator ht d ↦ T.1 ≤ W.1).card *
            qBinom q (d - k') (k - k')
        = (stepProd * qBinom q (d - k') (k - k')) * m := hR'.symm.trans hL
      _ = (m * stepProd) * qBinom q (d - k') (k - k') := by ring)

/-- **Lemma `properties` (3) (Set difference of regular systems)**:
If `A ⊆ B`, `A` is `m`-regular and `B` is `m'`-regular w.r.t. `(k - 1)`-spaces, then `B \ A` is
`(m' - m)`-regular w.r.t. `(k - 1)`-spaces. -/
theorem IsPolarRegularSystem.sdiff {k m m' : ℕ} {A B : Finset (PolarGenerator ht d)}
    (hA : IsPolarRegularSystem ht d k m A) (hB : IsPolarRegularSystem ht d k m' B)
    (hAB : A ⊆ B) :
    IsPolarRegularSystem ht d k (m' - m) (B \ A) := by
  classical
  refine ⟨hA.1, hA.2.1, fun S ↦ ?_⟩
  have hfilt : (B \ A).filter (fun W : PolarGenerator ht d ↦ S.1 ≤ W.1) =
      B.filter (fun W : PolarGenerator ht d ↦ S.1 ≤ W.1) \
        A.filter (fun W : PolarGenerator ht d ↦ S.1 ≤ W.1) := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hfilt, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hAB)]
  convert congrArg₂ (· - ·) (hB.2.2 S) (hA.2.2 S)

/-- **Lemma `properties` (4) (Disjoint union of regular systems)**:
If `Disjoint A B`, `A` is `m`-regular and `B` is `m'`-regular w.r.t. `(k - 1)`-spaces, then
`A ∪ B` is `(m + m')`-regular w.r.t. `(k - 1)`-spaces. -/
theorem IsPolarRegularSystem.union {k m m' : ℕ} {A B : Finset (PolarGenerator ht d)}
    (hA : IsPolarRegularSystem ht d k m A) (hB : IsPolarRegularSystem ht d k m' B)
    (hdisj : Disjoint A B) :
    IsPolarRegularSystem ht d k (m + m') (A ∪ B) := by
  classical
  refine ⟨hA.1, hA.2.1, fun S ↦ ?_⟩
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  convert congrArg₂ (· + ·) (hA.2.2 S) (hB.2.2 S)

/-- **Lemma `properties` (5a) (Empty regular system)**:
The empty set `∅` is a `0`-regular system w.r.t. `(k - 1)`-spaces for every `1 ≤ k < d`. -/
theorem isPolarRegularSystem_empty (ht : t.AdmissibleField F) (d : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k < d) :
    IsPolarRegularSystem ht d k 0 ∅ :=
  ⟨hk1, hkd, fun _ ↦ by simp⟩

/-- **Lemma `properties` (5b) (Universal regular system)**:
The set `Finset.univ` of all generators is a `dualPolarResidueCount q (t.qPowE q) (d - k)`-regular
system w.r.t. $(k - 1)$-spaces for every `1 ≤ k < d`. -/
theorem isPolarRegularSystem_univ (ht : t.AdmissibleField F) (d : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k < d) :
    IsPolarRegularSystem ht d k
      (dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k)) Finset.univ := by
  classical
  refine ⟨hk1, hkd, fun S ↦ ?_⟩
  convert card_generators_containing_singular ht S.2.1
  exact S.2.2.symm

/-- Cardinality characterization of `IsPolarHemisystem`: an `m`-regular system w.r.t.
$(k - 1)$-spaces is a hemisystem iff `2 * R.card = Fintype.card (PolarGenerator ht d)`. -/
theorem isPolarHemisystem_iff_card {k m : ℕ} {R : Finset (PolarGenerator ht d)}
    (hR : IsPolarRegularSystem ht d k m R) :
    IsPolarHemisystem ht d k R ↔ 2 * R.card = Fintype.card (PolarGenerator ht d) := by
  classical
  let q := Fintype.card F
  let qPowE := t.qPowE q
  let pencil := dualPolarResidueCount q qPowE (d - k)
  let prodK := ∏ j ∈ Finset.Ico (d - k) d, (qPowE * q ^ j + 1)
  have hprod_pos : 0 < prodK := Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
  have hcardR : R.card = m * prodK := hR.card_eq
  have hcardG : Fintype.card (PolarGenerator ht d) = pencil * prodK := by
    rw [natCard_polarGenerator, dualPolarResidueCount_eq_mul_Ico q qPowE hR.2.1.le]
  rw [isPolarHemisystem_iff]
  constructor
  · rintro ⟨hdvd, hreg⟩
    have hmeq : m = pencil / 2 := by
      have h1 := hR.card_eq
      rw [hreg.card_eq] at h1
      exact Nat.eq_of_mul_eq_mul_right hprod_pos (by simpa [q, qPowE, pencil, prodK] using h1.symm)
    rw [hcardR, hcardG, hmeq]
    calc 2 * ((pencil / 2) * prodK) = (2 * (pencil / 2)) * prodK := by ring
      _ = pencil * prodK := by rw [Nat.mul_div_cancel' hdvd]
  · intro h2R
    have h2m : 2 * m = pencil := by
      refine Nat.eq_of_mul_eq_mul_right hprod_pos ?_
      calc (2 * m) * prodK = 2 * (m * prodK) := by ring
        _ = 2 * R.card := by rw [hcardR]
        _ = pencil * prodK := h2R.trans hcardG
    have hdvd : 2 ∣ pencil := ⟨m, h2m.symm⟩
    have hdiv : pencil / 2 = m := by rw [← h2m, Nat.mul_div_cancel_left m two_pos]
    exact ⟨hdvd, hdiv.symm ▸ hR⟩

/-- **Spread = $1$-regular system w.r.t. points** (`2 ≤ d`):
When `2 ≤ d`, a `Finset` `S` of generators is a spread (`IsPolarSpread ht d S`) if and only if
`S` is a `1`-regular system w.r.t. points (`IsPolarRegularSystem ht d 1 1 S`). -/
theorem isPolarSpread_iff_isPolarRegularSystem (hd : 2 ≤ d)
    (S : Finset (PolarGenerator ht d)) :
    IsPolarSpread ht d S ↔ IsPolarRegularSystem ht d 1 1 S := by
  classical
  rw [isPolarSpread_iff, isPolarRegularSystem_iff]
  constructor
  · rintro ⟨_, huniq⟩
    refine ⟨le_rfl, hd, fun P ↦ ?_⟩
    obtain ⟨W, hW, hPW⟩ := huniq P
    have hfilt : S.filter (fun W' : PolarGenerator ht d ↦ P.1 ≤ W'.1) = {W} := by
      ext W'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ hPW W' h, fun h ↦ h ▸ hW⟩
    rw [Finset.card_eq_one]
    exact ⟨W, hfilt⟩
  · rintro ⟨_, _, hcount⟩
    refine ⟨by omega, fun P ↦ ?_⟩
    have hc : (S.filter fun W : PolarGenerator ht d ↦ P.1 ≤ W.1).card = 1 := by
      convert hcount P
    obtain ⟨W, hW⟩ := Finset.card_eq_one.mp hc
    have hmem : W ∈ S.filter (fun W' : PolarGenerator ht d ↦ P.1 ≤ W'.1) :=
      hW ▸ Finset.mem_singleton_self W
    rw [Finset.mem_filter] at hmem
    refine ⟨W, hmem, fun W' hW' ↦ ?_⟩
    have hmem' : W' ∈ S.filter (fun W'' : PolarGenerator ht d ↦ P.1 ≤ W''.1) :=
      Finset.mem_filter.mpr hW'
    rw [hW, Finset.mem_singleton] at hmem'
    exact hmem'

end Properties

/-! ### 3. Regular Systems from Shult–Thas $k$-Systems (`Lemma k-system`) -/

section KSystems

variable {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
  {ht : t.AdmissibleField F} {d : ℕ}

/-- Any singular vector orthogonal to a generator `W` lies in `W`. -/
private lemma mem_generator_of_mem_perp_of_isSingularVec (W : PolarGenerator ht d)
    {v : ClassicalPolarAmbient F t d}
    (hv_perp : v ∈ perpSubmodule ht d W.1) (hv_sing : isSingularVec ht d v) :
    v ∈ W.1 := by
  obtain ⟨Φ, hΦ, hmap⟩ := exists_isPolarIsometry_map_eq_stdSingularPrefix ht (W.isSingular ht)
  rw [isPolarIsometry_iff] at hΦ
  rw [W.finrank_eq ht, stdSingularPrefix_self] at hmap
  have hPhi_perp : Φ v ∈ perpSubmodule ht d (stdGenerator F t d) := by
    rw [mem_perpSubmodule_iff, ← hmap]
    rintro s ⟨w, hwW, rfl⟩
    change polarEval ht d (Φ w) (Φ v) = 0
    rw [hΦ.2 w v]
    exact (mem_perpSubmodule_iff ht).mp hv_perp w hwW
  have hPhi_sing : isSingularVec ht d (Φ v) := (hΦ.1 v).mpr hv_sing
  have hmem := mem_stdGenerator_of_mem_perp_of_isSingularVec ht hPhi_perp hPhi_sing
  rw [← hmap] at hmem
  obtain ⟨w, hwW, hw_eq⟩ := hmem
  exact Φ.injective hw_eq ▸ hwW

/-- For a generator `W` and a singular `(k + 1)`-subspace `U` meeting `W` trivially,
`W ⊓ U⊥` has dimension `d - (k + 1)`. -/
private lemma finrank_generator_inf_perp_eq {k : ℕ} (_hkd : k + 1 ≤ d)
    (W : PolarGenerator ht d) (U : PolarSingularSubspace ht d (k + 1))
    (hdisj : U.1 ⊓ W.1 = ⊥) :
    Module.finrank F ↥(W.1 ⊓ perpSubmodule ht d U.1) = d - (k + 1) := by
  let n := Module.finrank F U.1
  let b := Module.finBasis F U.1
  let L : Fin n → (W.1 →ₗ[F] F) := fun i ↦
    { toFun := fun w ↦ polarEval ht d (b i).1 w.1
      map_add' := fun w₁ w₂ ↦ polarEval_add_right ht d (b i).1 w₁.1 w₂.1
      map_smul' := fun c w ↦ by
        simp only [SetLike.val_smul, polarEval_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hpolar_sum_left : ∀ (f : Fin n → F) (w : ClassicalPolarAmbient F t d),
      polarEval ht d (∑ i : Fin n, f i • (b i).1) w =
        ∑ i : Fin n, polarInvolution ht (f i) * polarEval ht d (b i).1 w := by
    intro f w
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp [polarEval_zero_left]
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, polarEval_add_left, polarEval_smul_left, ih]
  have hL_indep : LinearIndependent F L := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let u : U.1 := ∑ j : Fin n, polarInvolution ht (c j) • b j
    have hu_coe : u.1 = ∑ j : Fin n, polarInvolution ht (c j) • (b j).1 := by
      change U.1.subtype u = ∑ j : Fin n, polarInvolution ht (c j) • U.1.subtype (b j)
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ U.1.subtype.map_smul _ _
    have hu_perp : u.1 ∈ perpSubmodule ht d W.1 := by
      rw [mem_perpSubmodule_iff]
      intro w hwW
      rw [polarEval_eq_zero_comm ht d, hu_coe, hpolar_sum_left]
      have hsum0 : (∑ j : Fin n, c j * L j ⟨w, hwW⟩) = 0 := by
        have hfun := congrArg (fun φ : W.1 →ₗ[F] F ↦ φ ⟨w, hwW⟩) hc
        simpa [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hfun
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [polarInvolution_involutive ht]]
      exact hsum0
    have hu_sing : isSingularVec ht d u.1 :=
      ((isSingularSubspace_iff ht d (W := U.1)).mp U.2.1 u.1 u.2).1
    have huW : u.1 ∈ W.1 := mem_generator_of_mem_perp_of_isSingularVec W hu_perp hu_sing
    have hu_bot : u.1 ∈ U.1 ⊓ W.1 := ⟨u.2, huW⟩
    rw [hdisj, Submodule.mem_bot] at hu_bot
    have hu0 : u = 0 := Subtype.ext hu_bot
    have hcoeff : polarInvolution ht (c i) = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent)
        (fun j ↦ polarInvolution ht (c j)) hu0 i
    have hinv := congrArg (polarInvolution ht) hcoeff
    rwa [polarInvolution_involutive ht, map_zero] at hinv
  let Φ : W.1 →ₗ[F] (Fin n → F) :=
    { toFun := fun w i ↦ L i w
      map_add' := fun w₁ w₂ ↦ by ext i; exact (L i).map_add w₁ w₂
      map_smul' := fun c w ↦ by ext i; exact (L i).map_smul c w }
  have hker_eq : LinearMap.ker Φ =
      Submodule.comap W.1.subtype (W.1 ⊓ perpSubmodule ht d U.1) := by
    ext w
    simp only [LinearMap.mem_ker, funext_iff, Φ, L, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.zero_apply, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
      w.2, true_and, mem_perpSubmodule_iff]
    constructor
    · intro h u hu
      have hu_coe : u = ∑ i : Fin n, b.repr ⟨u, hu⟩ i • (b i).1 := by
        have hcoe := congrArg U.1.subtype (b.sum_repr ⟨u, hu⟩).symm
        change u = U.1.subtype (∑ i : Fin n, b.repr ⟨u, hu⟩ i • b i) at hcoe
        rw [map_sum] at hcoe
        exact hcoe.trans (Finset.sum_congr rfl fun i _ ↦ U.1.subtype.map_smul _ _)
      rw [hu_coe, hpolar_sum_left]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [h i, mul_zero]
    · intro h i
      exact h (b i).1 (b i).2
  have hker_dim : Module.finrank F (LinearMap.ker Φ) =
      Module.finrank F ↥(W.1 ⊓ perpSubmodule ht d U.1) := by
    rw [hker_eq]
    have hmap : (Submodule.comap W.1.subtype (W.1 ⊓ perpSubmodule ht d U.1)).map W.1.subtype =
        W.1 ⊓ perpSubmodule ht d U.1 :=
      Submodule.map_comap_eq_of_le (by simp)
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective W.1.subtype Subtype.val_injective _)).trans
      (congrArg (fun S : Submodule F (ClassicalPolarAmbient F t d) ↦ Module.finrank F S) hmap)
  have hrange_dim : Module.finrank F (LinearMap.range Φ) = k + 1 := by
    set r := Module.finrank F (LinearMap.range Φ)
    have hr_le : r ≤ n := by
      calc r ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le (LinearMap.range Φ)
        _ = n := Module.finrank_fin_fun F
    let bR := Module.finBasis F (LinearMap.range Φ)
    let Θ : (Fin n → F) →ₗ[F] (Fin r → F) :=
      { toFun := fun c j ↦ ∑ i : Fin n, c i * (bR j).1 i
        map_add' := fun c₁ c₂ ↦ by
          ext j
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c ↦ by
          ext j
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    have hkerΘ : LinearMap.ker Θ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      have hzero : ∀ j : Fin r, ∑ i : Fin n, c i * (bR j).1 i = 0 := fun j ↦
        congrFun (LinearMap.mem_ker.mp hc) j
      have hsumL : (∑ i : Fin n, c i • L i) = 0 := by
        ext w
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
        let y : LinearMap.range Φ := ⟨Φ w, LinearMap.mem_range_self Φ w⟩
        have hy : ∀ i : Fin n, L i w = ∑ j : Fin r, bR.repr y j * (bR j).1 i := by
          intro i
          have hy_rep : y.1 =
              ∑ j : Fin r, bR.repr y j • (bR j).1 := by
            have hcoe := congrArg (LinearMap.range Φ).subtype (bR.sum_repr y).symm
            change y.1 =
              (LinearMap.range Φ).subtype (∑ j : Fin r, bR.repr y j • bR j) at hcoe
            rw [map_sum] at hcoe
            exact hcoe.trans
              (Finset.sum_congr rfl fun j _ ↦ (LinearMap.range Φ).subtype.map_smul _ _)
          change (Φ w) i = _
          change y.1 i = _
          rw [hy_rep, Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ i : Fin n, c i * L i w
            = ∑ i : Fin n, c i * ∑ j : Fin r, bR.repr y j * (bR j).1 i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hy i]
          _ = ∑ i : Fin n, ∑ j : Fin r, bR.repr y j * (c i * (bR j).1 i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                ring
          _ = ∑ j : Fin r, ∑ i : Fin n, bR.repr y j * (c i * (bR j).1 i) := Finset.sum_comm
          _ = ∑ j : Fin r, bR.repr y j * ∑ i : Fin n, c i * (bR j).1 i := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Finset.mul_sum]
          _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, mul_zero]
      exact funext (Fintype.linearIndependent_iff.mp hL_indep c hsumL)
    have hn_le : n ≤ r := by
      have hrnΘ := LinearMap.finrank_range_add_finrank_ker Θ
      rw [hkerΘ, finrank_bot, add_zero, Module.finrank_fin_fun] at hrnΘ
      calc n = Module.finrank F (LinearMap.range Θ) := hrnΘ.symm
        _ ≤ Module.finrank F (Fin r → F) := Submodule.finrank_le (LinearMap.range Θ)
        _ = r := Module.finrank_fin_fun F
    have hr_eq : r = n := le_antisymm hr_le hn_le
    exact hr_eq.trans U.2.2
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange_dim, hker_dim, W.finrank_eq ht] at hrn
  omega

/-- Number of singular `1`-dimensional subspaces contained in a totally singular subspace `M`. -/
private lemma card_points_le_singularSubspace {M : Submodule F (ClassicalPolarAmbient F t d)}
    (hM : IsSingularSubspace ht d M)
    [DecidablePred fun P : PolarSingularSubspace ht d 1 ↦ P.1 ≤ M] :
    (Finset.univ.filter fun P : PolarSingularSubspace ht d 1 ↦ P.1 ≤ M).card =
      qBinom (Fintype.card F) (Module.finrank F M) 1 := by
  classical
  let e : {P : PolarSingularSubspace ht d 1 // P.1 ≤ M} ≃
      {P : Submodule F (ClassicalPolarAmbient F t d) // P ≤ M ∧ Module.finrank F P = 1} :=
    ⟨fun ⟨P, hPM⟩ ↦ ⟨P.1, hPM, P.2.2⟩,
      fun ⟨P, hPM, h1⟩ ↦ ⟨⟨P, hM.mono hPM, h1⟩, hPM⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Submodule.natCard_le_and_finrank_eq M 1, Nat.card_eq_fintype_card]

/-- Difference identity `qBinom q b 1 - qBinom q a 1 = q ^ a * qBinom q (b - a) 1` (`a ≤ b`). -/
private lemma qBinom_one_right_sub (q : ℕ) {a b : ℕ} (hab : a ≤ b) :
    qBinom q b 1 - qBinom q a 1 = q ^ a * qBinom q (b - a) 1 := by
  have h1 : b = a + (b - a) := by omega
  rw [qBinom_one_right, qBinom_one_right, qBinom_one_right]
  conv_lhs => rw [h1, Finset.sum_range_add, Nat.add_sub_cancel_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ pow_add q a j

/-- Cardinality of the set of generators containing at least one member of a $k$-system `S`. -/
private lemma kSystem_generatorSet_card {k : ℕ} (_hkd : k + 2 ≤ d)
    {S : Finset (PolarSingularSubspace ht d (k + 1))}
    (hScard : S.card = t.qPowE (Fintype.card F) * (Fintype.card F) ^ (d - 1) + 1)
    (hdisj : ∀ U ∈ S, ∀ W : PolarGenerator ht d, U.1 ≤ W.1 →
      ∀ U' ∈ S, U' ≠ U → U'.1 ⊓ W.1 = ⊥) :
    (by classical exact (Finset.univ.filter fun W : PolarGenerator ht d ↦
        ∃ U ∈ S, U.1 ≤ W.1).card) =
      (t.qPowE (Fintype.card F) * (Fintype.card F) ^ (d - 1) + 1) *
        dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k - 1) := by
  classical
  set q := Fintype.card F
  set qPowE := t.qPowE q
  set m := dualPolarResidueCount q qPowE (d - k - 1)
  let G : Finset (PolarGenerator ht d) :=
    Finset.univ.filter fun W : PolarGenerator ht d ↦ ∃ U ∈ S, U.1 ≤ W.1
  have hG_eq_biUnion : G = S.biUnion
      (fun U : PolarSingularSubspace ht d (k + 1) ↦
        Finset.univ.filter fun W : PolarGenerator ht d ↦ U.1 ≤ W.1) := by
    ext W
    simp [G]
  have hpencil_disj : (S : Set (PolarSingularSubspace ht d (k + 1))).PairwiseDisjoint
      (fun U : PolarSingularSubspace ht d (k + 1) ↦
        Finset.univ.filter fun W : PolarGenerator ht d ↦ U.1 ≤ W.1) := by
    intro U₁ hU₁ U₂ hU₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro W hW₁ hW₂
    rw [Finset.mem_filter] at hW₁ hW₂
    have hbot : U₂.1 ⊓ W.1 = ⊥ := hdisj U₁ hU₁ W hW₁.2 U₂ hU₂ hne.symm
    have hle : U₂.1 ≤ U₂.1 ⊓ W.1 := le_inf le_rfl hW₂.2
    have hfin : Module.finrank F U₂.1 = 0 := by
      rw [le_bot_iff.mp (hle.trans hbot.le), finrank_bot]
    omega
  have hpencil_card : ∀ U ∈ S,
      (Finset.univ.filter fun W : PolarGenerator ht d ↦ U.1 ≤ W.1).card = m := by
    intro U _
    rw [card_generators_containing_singular ht U.2.1, U.2.2, show d - (k + 1) = d - k - 1 by omega]
  change G.card = (qPowE * q ^ (d - 1) + 1) * m
  rw [hG_eq_biUnion, Finset.card_biUnion hpencil_disj, Finset.sum_congr rfl hpencil_card,
    Finset.sum_const, smul_eq_mul, hScard]

/-- Degree in `G` of a singular point `P` contained in some member of `S`. -/
private lemma kSystem_point_deg_of_mem {k : ℕ} (_hkd : k + 2 ≤ d)
    {S : Finset (PolarSingularSubspace ht d (k + 1))}
    (hdisj : ∀ U ∈ S, ∀ W : PolarGenerator ht d, U.1 ≤ W.1 →
      ∀ U' ∈ S, U' ≠ U → U'.1 ⊓ W.1 = ⊥)
    (P : PolarSingularSubspace ht d 1) (hP : ∃ U ∈ S, P.1 ≤ U.1) :
    (by classical exact ((Finset.univ.filter fun W : PolarGenerator ht d ↦
        ∃ U ∈ S, U.1 ≤ W.1).filter fun W : PolarGenerator ht d ↦ P.1 ≤ W.1).card) =
      dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k - 1) := by
  classical
  obtain ⟨U₀, hU₀, hPU₀⟩ := hP
  have hfilt : (Finset.univ.filter fun W : PolarGenerator ht d ↦ ∃ U ∈ S, U.1 ≤ W.1).filter
      (fun W : PolarGenerator ht d ↦ P.1 ≤ W.1) =
      Finset.univ.filter (fun W : PolarGenerator ht d ↦ U₀.1 ≤ W.1) := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨U₁, hU₁, hU₁W⟩, hPW⟩
      rcases eq_or_ne U₁ U₀ with rfl | hne
      · exact hU₁W
      · exfalso
        have hbot : U₀.1 ⊓ W.1 = ⊥ := hdisj U₁ hU₁ W hU₁W U₀ hU₀ hne.symm
        have hleP : P.1 ≤ U₀.1 ⊓ W.1 := le_inf hPU₀ hPW
        have hfinP : Module.finrank F P.1 = 0 := by
          rw [le_bot_iff.mp (hleP.trans hbot.le), finrank_bot]
        have h1 := P.2.2
        omega
    · intro hU₀W
      exact ⟨⟨U₀, hU₀, hU₀W⟩, le_trans hPU₀ hU₀W⟩
  rw [hfilt, card_generators_containing_singular ht U₀.2.1, U₀.2.2,
    show d - (k + 1) = d - k - 1 by omega]

/-- Degree in `G` of a singular point `P` not contained in any member of `S`. -/
private lemma kSystem_point_deg_of_notMem {k : ℕ} (_hkd : k + 2 ≤ d)
    {S : Finset (PolarSingularSubspace ht d (k + 1))}
    (hdisj : ∀ U ∈ S, ∀ W : PolarGenerator ht d, U.1 ≤ W.1 →
      ∀ U' ∈ S, U' ≠ U → U'.1 ⊓ W.1 = ⊥)
    (P : PolarSingularSubspace ht d 1) (hP : ¬ ∃ U ∈ S, P.1 ≤ U.1) :
    (by classical exact ((Finset.univ.filter fun W : PolarGenerator ht d ↦
        ∃ U ∈ S, U.1 ≤ W.1).filter fun W : PolarGenerator ht d ↦ P.1 ≤ W.1).card) =
      (by classical exact (S.filter fun U : PolarSingularSubspace ht d (k + 1) ↦
        ∀ u ∈ U.1, ∀ p ∈ P.1, polarEval ht d u p = 0).card) *
        dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k - 2) := by
  classical
  set q := Fintype.card F
  set qPowE := t.qPowE q
  set m' := dualPolarResidueCount q qPowE (d - k - 2)
  let G : Finset (PolarGenerator ht d) :=
    Finset.univ.filter fun W : PolarGenerator ht d ↦ ∃ U ∈ S, U.1 ≤ W.1
  have hSU_disj : ∀ U ∈ S, U.1 ⊓ P.1 = ⊥ := by
    intro U hU
    by_contra hbot
    have hne0 : ∃ v ∈ U.1 ⊓ P.1, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      rw [eq_bot_iff]
      exact hall
    obtain ⟨v, hv, hv0⟩ := hne0
    have hle_span : F ∙ v ≤ U.1 ⊓ P.1 := by
      rw [Submodule.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      exact hx ▸ hv
    have h1_le : 1 ≤ Module.finrank F ↥(U.1 ⊓ P.1) := by
      have hsp1 : Module.finrank F ↥(F ∙ v) = 1 := finrank_span_singleton hv0
      calc 1 = Module.finrank F ↥(F ∙ v) := hsp1.symm
        _ ≤ Module.finrank F ↥(U.1 ⊓ P.1) := Submodule.finrank_mono hle_span
    have hle1 : Module.finrank F ↥(U.1 ⊓ P.1) ≤ Module.finrank F P.1 :=
      Submodule.finrank_mono inf_le_right
    have hfin1 : Module.finrank F ↥(U.1 ⊓ P.1) = 1 := by
      have hP1 := P.2.2; omega
    have heqP : U.1 ⊓ P.1 = P.1 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (hfin1.trans P.2.2.symm)
    exact hP ⟨U, hU, heqP ▸ inf_le_left⟩
  let SPerp := S.filter fun U : PolarSingularSubspace ht d (k + 1) ↦
    ∀ u ∈ U.1, ∀ p ∈ P.1, polarEval ht d u p = 0
  have hU_perp_char : ∀ U ∈ S,
      (∃ W : PolarGenerator ht d, P.1 ≤ W.1 ∧ U.1 ≤ W.1) ↔ U ∈ SPerp := by
    intro U hU
    simp only [SPerp, Finset.mem_filter, hU, true_and]
    refine ⟨fun ⟨W, hPW, hUW⟩ u hu p hp ↦
      ((isSingularSubspace_iff ht d (W := W.1)).mp (W.isSingular ht) u (hUW hu)).2 p (hPW hp),
      fun hperp ↦ ?_⟩
    have hsingPU : IsSingularSubspace ht d (U.1 ⊔ P.1) := by
      rw [isSingularSubspace_iff]
      rintro x hx
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, p, hp, rfl⟩
      have huSing := (isSingularSubspace_iff ht d (W := U.1)).mp U.2.1 u hu
      have hpSing := (isSingularSubspace_iff ht d (W := P.1)).mp P.2.1 p hp
      refine ⟨isSingularVec_add_of_polarEval_eq_zero ht huSing.1 hpSing.1 (hperp u hu p hp),
        fun y hy ↦ ?_⟩
      rcases Submodule.mem_sup.mp hy with ⟨u', hu', p', hp', rfl⟩
      rw [polarEval_add_left, polarEval_add_right, polarEval_add_right,
        huSing.2 u' hu', hperp u hu p' hp',
        (polarEval_eq_zero_comm ht d u' p).mp (hperp u' hu' p hp),
        hpSing.2 p' hp', add_zero, add_zero]
    obtain ⟨W₀, hPUW₀, hW₀⟩ := exists_generator_le ht hsingPU
    exact ⟨⟨W₀, hW₀⟩, le_sup_right.trans hPUW₀, le_sup_left.trans hPUW₀⟩
  have hGP_SPerp : ∀ U ∈ SPerp,
      (Finset.univ.filter fun W : PolarGenerator ht d ↦ P.1 ≤ W.1 ∧ U.1 ≤ W.1).card = m' := by
    intro U hU
    have hU' : U ∈ S := (Finset.mem_filter.mp hU).1
    obtain ⟨W₀, hPW₀, hUW₀⟩ := (hU_perp_char U hU').mpr hU
    have hsingPU : IsSingularSubspace ht d (P.1 ⊔ U.1) :=
      (W₀.isSingular ht).mono (sup_le hPW₀ hUW₀)
    have hdisjPU : P.1 ⊓ U.1 = ⊥ := by rw [inf_comm]; exact hSU_disj U hU'
    have hfin_sup : Module.finrank F ↥(P.1 ⊔ U.1) = k + 2 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq P.1 U.1
      rw [hdisjPU, finrank_bot, add_zero, P.2.2, U.2.2] at hmod
      omega
    have hfilt_eq : (Finset.univ.filter
        fun W : PolarGenerator ht d ↦ P.1 ≤ W.1 ∧ U.1 ≤ W.1) =
        Finset.univ.filter fun W : PolarGenerator ht d ↦ P.1 ⊔ U.1 ≤ W.1 := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sup_le_iff]
    rw [hfilt_eq, card_generators_containing_singular ht hsingPU, hfin_sup,
      show d - (k + 2) = d - k - 2 by omega]
  have hGP_eq_biUnion : G.filter (fun W : PolarGenerator ht d ↦ P.1 ≤ W.1) =
      SPerp.biUnion (fun U : PolarSingularSubspace ht d (k + 1) ↦
        Finset.univ.filter fun W : PolarGenerator ht d ↦ P.1 ≤ W.1 ∧ U.1 ≤ W.1) := by
    ext W
    simp only [G, SPerp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨U, hU, hUW⟩, hPW⟩
      exact ⟨U, ⟨hU, fun u hu p hp ↦
        ((isSingularSubspace_iff ht d (W := W.1)).mp (W.isSingular ht) u (hUW hu)).2 p
          (hPW hp)⟩,
        hPW, hUW⟩
    · rintro ⟨U, ⟨hU, _⟩, hPW, hUW⟩
      exact ⟨⟨U, hU, hUW⟩, hPW⟩
  have hGP_disj : (SPerp : Set (PolarSingularSubspace ht d (k + 1))).PairwiseDisjoint
      (fun U : PolarSingularSubspace ht d (k + 1) ↦
        Finset.univ.filter fun W : PolarGenerator ht d ↦ P.1 ≤ W.1 ∧ U.1 ≤ W.1) := by
    intro U₁ hU₁ U₂ hU₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro W hW₁ hW₂
    rw [Finset.mem_filter] at hW₁ hW₂
    have hbot : U₂.1 ⊓ W.1 = ⊥ :=
      hdisj U₁ (Finset.mem_filter.mp hU₁).1 W hW₁.2.2 U₂ (Finset.mem_filter.mp hU₂).1 hne.symm
    have hle : U₂.1 ≤ U₂.1 ⊓ W.1 := le_inf le_rfl hW₂.2.2
    have hfin : Module.finrank F U₂.1 = 0 := by
      rw [le_bot_iff.mp (hle.trans hbot.le), finrank_bot]
    omega
  rw [hGP_eq_biUnion, Finset.card_biUnion hGP_disj, Finset.sum_congr rfl hGP_SPerp,
    Finset.sum_const, smul_eq_mul]

/-- Sum of `G`-degrees over all singular points contained in a generator `W ∈ G`. -/
private lemma kSystem_generator_point_deg_sum {k : ℕ} (hk1 : 1 ≤ k) (hkd : k + 2 ≤ d)
    {S : Finset (PolarSingularSubspace ht d (k + 1))}
    (hScard : S.card = t.qPowE (Fintype.card F) * (Fintype.card F) ^ (d - 1) + 1)
    (hdisj : ∀ U ∈ S, ∀ W : PolarGenerator ht d, U.1 ≤ W.1 →
      ∀ U' ∈ S, U' ≠ U → U'.1 ⊓ W.1 = ⊥)
    (W : PolarGenerator ht d) (hWG : ∃ U ∈ S, U.1 ≤ W.1) :
    (by classical exact ∑ P ∈ Finset.univ.filter fun P : PolarSingularSubspace ht d 1 ↦
        P.1 ≤ W.1,
      ((Finset.univ.filter fun W' : PolarGenerator ht d ↦
        ∃ U ∈ S, U.1 ≤ W'.1).filter fun W' : PolarGenerator ht d ↦ P.1 ≤ W'.1).card) =
      qBinom (Fintype.card F) d 1 *
        dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k - 1) := by
  classical
  set q := Fintype.card F
  set qPowE := t.qPowE q
  set m := dualPolarResidueCount q qPowE (d - k - 1)
  set m' := dualPolarResidueCount q qPowE (d - k - 2)
  have hm_eq : m = m' * (qPowE * q ^ (d - k - 2) + 1) := by
    dsimp [m, m']
    rw [show d - k - 1 = (d - k - 2) + 1 by omega, dualPolarResidueCount_succ]
  let g : PolarSingularSubspace ht d 1 → ℕ :=
    fun P ↦ ((Finset.univ.filter fun W' : PolarGenerator ht d ↦
      ∃ U ∈ S, U.1 ≤ W'.1).filter fun W' : PolarGenerator ht d ↦ P.1 ≤ W'.1).card
  obtain ⟨U₀, hU₀, hU₀W⟩ := hWG
  let PW := Finset.univ.filter fun P : PolarSingularSubspace ht d 1 ↦ P.1 ≤ W.1
  let PU₀ := Finset.univ.filter fun P : PolarSingularSubspace ht d 1 ↦ P.1 ≤ U₀.1
  have hPU₀_sub : PU₀ ⊆ PW := by
    intro P hP
    rw [Finset.mem_filter] at hP ⊢
    exact ⟨Finset.mem_univ P, le_trans hP.2 hU₀W⟩
  have hPU₀_card : PU₀.card = qBinom q (k + 1) 1 := by
    rw [card_points_le_singularSubspace U₀.2.1, U₀.2.2]
  have hPW_card : PW.card = qBinom q d 1 := by
    rw [card_points_le_singularSubspace (W.isSingular ht), W.finrank_eq ht]
  have hsum_split : (∑ P ∈ PW, g P) = (∑ P ∈ PU₀, g P) + (∑ P ∈ PW \ PU₀, g P) :=
    (Finset.sum_sdiff hPU₀_sub).symm.trans (add_comm _ _)
  have hsum_PU₀ : (∑ P ∈ PU₀, g P) = qBinom q (k + 1) 1 * m := by
    have hconst : ∀ P ∈ PU₀, g P = m := fun P hP ↦
      kSystem_point_deg_of_mem hkd hdisj P ⟨U₀, hU₀, (Finset.mem_filter.mp hP).2⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hPU₀_card]
  have hnotMem_sdiff : ∀ P ∈ PW \ PU₀, ¬ ∃ U ∈ S, P.1 ≤ U.1 := by
    intro P hP ⟨U, hU, hPU⟩
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hP
    rcases eq_or_ne U U₀ with rfl | hne
    · exact hP.2 ⟨Finset.mem_univ P, hPU⟩
    · have hbot : U.1 ⊓ W.1 = ⊥ := hdisj U₀ hU₀ W hU₀W U hU hne
      have hleP : P.1 ≤ U.1 ⊓ W.1 := le_inf hPU hP.1.2
      have hfinP : Module.finrank F P.1 = 0 := by
        rw [le_bot_iff.mp (hleP.trans hbot.le), finrank_bot]
      have h1 := P.2.2
      omega
  have hsum_sdiff : (∑ P ∈ PW \ PU₀, g P) =
      ((qBinom q d 1 - qBinom q (k + 1) 1) +
        (qPowE * q ^ (d - 1)) * qBinom q (d - (k + 1)) 1) * m' := by
    have hterm : ∀ P ∈ PW \ PU₀, g P =
        (S.filter fun U : PolarSingularSubspace ht d (k + 1) ↦
          ∀ u ∈ U.1, ∀ p ∈ P.1, polarEval ht d u p = 0).card * m' :=
      fun P hP ↦ kSystem_point_deg_of_notMem hkd hdisj P (hnotMem_sdiff P hP)
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hU₀_term : (∑ P ∈ PW \ PU₀,
        if ∀ u ∈ U₀.1, ∀ p ∈ P.1, polarEval ht d u p = 0 then 1 else 0) =
        qBinom q d 1 - qBinom q (k + 1) 1 := by
      have hall : ∀ P ∈ PW \ PU₀, ∀ u ∈ U₀.1, ∀ p ∈ P.1, polarEval ht d u p = 0 := by
        intro P hP u hu p hp
        rw [Finset.mem_sdiff, Finset.mem_filter] at hP
        exact ((isSingularSubspace_iff ht d (W := W.1)).mp (W.isSingular ht) u
          (hU₀W hu)).2 p (hP.1.2 hp)
      have hcongr : (∑ P ∈ PW \ PU₀,
          if ∀ u ∈ U₀.1, ∀ p ∈ P.1, polarEval ht d u p = 0 then 1 else 0) =
          ∑ _P ∈ PW \ PU₀, 1 :=
        Finset.sum_congr rfl fun P hP ↦ ite_eq_left (hall P hP)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_sdiff_of_subset hPU₀_sub, hPW_card, hPU₀_card]
    have hU_other : ∀ U ∈ S \ {U₀}, (∑ P ∈ PW \ PU₀,
        if ∀ u ∈ U.1, ∀ p ∈ P.1, polarEval ht d u p = 0 then 1 else 0) =
        qBinom q (d - (k + 1)) 1 := by
      intro U hU
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hU
      rcases hU with ⟨hUS, hUne⟩
      have hU₀_perp_disj : U₀.1 ⊓ perpSubmodule ht d U.1 = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hvU₀, hvPerp⟩
        have hsing : IsSingularSubspace ht d (U.1 ⊔ F ∙ v) := by
          rw [isSingularSubspace_iff]
          rintro x hx
          rcases Submodule.mem_sup.mp hx with ⟨u, hu, y, hy, rfl⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
          have huSing := (isSingularSubspace_iff ht d (W := U.1)).mp U.2.1 u hu
          have hv_sing : isSingularVec ht d v :=
            ((isSingularSubspace_iff ht d (W := U₀.1)).mp U₀.2.1 v hvU₀).1
          have hcv_sing : isSingularVec ht d (c • v) := isSingularVec_smul ht c hv_sing
          have hucv : polarEval ht d u (c • v) = 0 := by
            rw [polarEval_smul_right, (mem_perpSubmodule_iff ht).mp hvPerp u hu, mul_zero]
          refine ⟨isSingularVec_add_of_polarEval_eq_zero ht huSing.1 hcv_sing hucv, fun z hz ↦ ?_⟩
          rcases Submodule.mem_sup.mp hz with ⟨u', hu', y', hy', rfl⟩
          obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hy'
          have huc'v : polarEval ht d u (c' • v) = 0 := by
            rw [polarEval_smul_right, (mem_perpSubmodule_iff ht).mp hvPerp u hu, mul_zero]
          have hcvu' : polarEval ht d (c • v) u' = 0 := by
            rw [polarEval_smul_left, (polarEval_eq_zero_comm ht d u' v).mp
              ((mem_perpSubmodule_iff ht).mp hvPerp u' hu'), mul_zero]
          have hcvc'v : polarEval ht d (c • v) (c' • v) = 0 := by
            rw [polarEval_smul_left, polarEval_smul_right,
              isSingularVec_imp_polarEval_self ht hv_sing, mul_zero, mul_zero]
          rw [polarEval_add_left, polarEval_add_right, polarEval_add_right,
            huSing.2 u' hu', huc'v, hcvu', hcvc'v, add_zero, add_zero]
        obtain ⟨W', hUW', hW'⟩ := exists_generator_le ht hsing
        have hbot : U₀.1 ⊓ W' = ⊥ :=
          hdisj U hUS ⟨W', hW'⟩ (le_sup_left.trans hUW') U₀ hU₀ (Ne.symm hUne)
        have hvW' : v ∈ W' := hUW' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
        have hv_bot : v ∈ U₀.1 ⊓ W' := ⟨hvU₀, hvW'⟩
        rwa [hbot] at hv_bot
      have hfilt_eq : (PW \ PU₀).filter
          (fun P : PolarSingularSubspace ht d 1 ↦
            ∀ u ∈ U.1, ∀ p ∈ P.1, polarEval ht d u p = 0) =
          Finset.univ.filter (fun P : PolarSingularSubspace ht d 1 ↦
            P.1 ≤ W.1 ⊓ perpSubmodule ht d U.1) := by
        ext P
        simp only [PW, PU₀, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hPW, _⟩, hperp⟩
          exact le_inf hPW fun p hp ↦ (mem_perpSubmodule_iff ht).mpr fun u hu ↦ hperp u hu p hp
        · intro hle
          have hPW : P.1 ≤ W.1 := le_trans hle inf_le_left
          have hPerp : P.1 ≤ perpSubmodule ht d U.1 := le_trans hle inf_le_right
          refine ⟨⟨hPW, fun hPU₀ ↦ ?_⟩, fun u hu p hp ↦
            (mem_perpSubmodule_iff ht).mp (hPerp hp) u hu⟩
          have hle_bot : P.1 ≤ U₀.1 ⊓ perpSubmodule ht d U.1 := le_inf hPU₀ hPerp
          have hfinP : Module.finrank F P.1 = 0 := by
            rw [le_bot_iff.mp (hle_bot.trans hU₀_perp_disj.le), finrank_bot]
          have h1 := P.2.2
          omega
      rw [← Finset.card_filter, hfilt_eq,
        card_points_le_singularSubspace ((W.isSingular ht).mono inf_le_left),
        finrank_generator_inf_perp_eq (by omega) W U (hdisj U₀ hU₀ W hU₀W U hUS hUne)]
    rw [← Finset.add_sum_erase S _ hU₀, ← Finset.sdiff_singleton_eq_erase, hU₀_term,
      Finset.sum_congr rfl hU_other, Finset.sum_const, smul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hU₀),
      Finset.card_singleton, hScard, Nat.add_sub_cancel]
  rw [hsum_split, hsum_PU₀, hsum_sdiff]
  have hqsub : qBinom q d 1 - qBinom q (k + 1) 1 = q ^ (k + 1) * qBinom q (d - (k + 1)) 1 :=
    qBinom_one_right_sub q (by omega)
  have hpow_mul : q ^ (k + 1) * (qPowE * q ^ (d - k - 2)) = qPowE * q ^ (d - 1) := by
    calc q ^ (k + 1) * (qPowE * q ^ (d - k - 2))
        = qPowE * (q ^ (k + 1) * q ^ (d - k - 2)) := by ring
      _ = qPowE * q ^ ((k + 1) + (d - k - 2)) := by rw [← pow_add]
      _ = qPowE * q ^ (d - 1) := by rw [show (k + 1) + (d - k - 2) = d - 1 by omega]
  calc qBinom q (k + 1) 1 * m +
        ((qBinom q d 1 - qBinom q (k + 1) 1) +
          (qPowE * q ^ (d - 1)) * qBinom q (d - (k + 1)) 1) * m'
      = qBinom q (k + 1) 1 * m +
          (q ^ (k + 1) * qBinom q (d - (k + 1)) 1 * (1 + qPowE * q ^ (d - k - 2))) * m' := by
        rw [hqsub]
        calc qBinom q (k + 1) 1 * m +
              (q ^ (k + 1) * qBinom q (d - (k + 1)) 1 +
                qPowE * q ^ (d - 1) * qBinom q (d - (k + 1)) 1) * m'
            = qBinom q (k + 1) 1 * m +
                (q ^ (k + 1) * qBinom q (d - (k + 1)) 1 +
                  q ^ (k + 1) * (qPowE * q ^ (d - k - 2)) * qBinom q (d - (k + 1)) 1) * m' := by
              rw [hpow_mul]
          _ = qBinom q (k + 1) 1 * m +
                (q ^ (k + 1) * qBinom q (d - (k + 1)) 1 * (1 +
                  qPowE * q ^ (d - k - 2))) * m' := by
              ring
    _ = qBinom q (k + 1) 1 * m +
          (qBinom q d 1 - qBinom q (k + 1) 1) * (m' * (qPowE * q ^ (d - k - 2) + 1)) := by
        rw [← hqsub]
        ring
    _ = qBinom q (k + 1) 1 * m + (qBinom q d 1 - qBinom q (k + 1) 1) * m := by
        rw [← hm_eq]
    _ = (qBinom q (k + 1) 1 + (qBinom q d 1 - qBinom q (k + 1) 1)) * m := by ring
    _ = qBinom q d 1 * m := by
        have hle : qBinom q (k + 1) 1 ≤ qBinom q d 1 := by
          rw [← hPU₀_card, ← hPW_card]
          exact Finset.card_le_card hPU₀_sub
        rw [Nat.add_sub_cancel' hle]

/-- **Lemma `k-system` (Shult–Thas regular system from a $k$-system)**:
If `S` is a $k$-system (`1 ≤ k ≤ d - 2`) of `(F, t, d)`, then the set of all generators
containing at least one member of `S` is an $m$-regular system w.r.t. points (`1`-dimensional
singular subspaces) with `m = dualPolarResidueCount q (t.qPowE q) (d - k - 1)`. -/
theorem IsPolarKSystem.isPolarRegularSystem {k : ℕ}
    {S : Finset (PolarSingularSubspace ht d (k + 1))} (hS : IsPolarKSystem ht d k S) :
    IsPolarRegularSystem ht d 1
      (dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) (d - k - 1))
      (by classical exact Finset.univ.filter fun W : PolarGenerator ht d ↦ ∃ U ∈ S, U.1 ≤ W.1) := by
  classical
  obtain ⟨hk1, hkd, hScard, hdisj⟩ := hS
  set q := Fintype.card F
  set qPowE := t.qPowE q
  set m := dualPolarResidueCount q qPowE (d - k - 1)
  let G : Finset (PolarGenerator ht d) :=
    Finset.univ.filter fun W : PolarGenerator ht d ↦ ∃ U ∈ S, U.1 ≤ W.1
  have hG_card : G.card = (qPowE * q ^ (d - 1) + 1) * m :=
    kSystem_generatorSet_card hkd hScard hdisj
  let g : PolarSingularSubspace ht d 1 → ℕ :=
    fun P ↦ (G.filter fun W : PolarGenerator ht d ↦ P.1 ≤ W.1).card
  have hsum_eq : (∑ P : PolarSingularSubspace ht d 1, g P) = G.card * qBinom q d 1 := by
    have hg_expand : ∀ P : PolarSingularSubspace ht d 1,
        g P = ∑ W ∈ G, if P.1 ≤ W.1 then 1 else 0 := fun P ↦ by
      dsimp [g]
      rw [Finset.card_filter]
    simp_rw [hg_expand]
    rw [Finset.sum_comm]
    have hW_term : ∀ W ∈ G,
        (∑ P : PolarSingularSubspace ht d 1, if P.1 ≤ W.1 then 1 else 0) = qBinom q d 1 := by
      intro W _
      rw [← Finset.card_filter, card_points_le_singularSubspace (W.isSingular ht), W.finrank_eq ht]
    rw [Finset.sum_congr rfl hW_term, Finset.sum_const, smul_eq_mul]
  have hsum_sq_eq : (∑ P : PolarSingularSubspace ht d 1, g P ^ 2) =
      G.card * (qBinom q d 1 * m) := by
    have hsq_expand : ∀ P : PolarSingularSubspace ht d 1,
        g P ^ 2 = ∑ W ∈ G, if P.1 ≤ W.1 then g P else 0 := fun P ↦ by
      dsimp [g]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
    simp_rw [hsq_expand]
    rw [Finset.sum_comm]
    have hW_term : ∀ W ∈ G,
        (∑ P : PolarSingularSubspace ht d 1, if P.1 ≤ W.1 then g P else 0) =
          qBinom q d 1 * m := by
      intro W hWG
      rw [← Finset.sum_filter]
      exact kSystem_generator_point_deg_sum hk1 hkd hScard hdisj W (Finset.mem_filter.mp hWG).2
    rw [Finset.sum_congr rfl hW_term, Finset.sum_const, smul_eq_mul]
  have hpts : Fintype.card (PolarSingularSubspace ht d 1) =
      (qPowE * q ^ (d - 1) + 1) * qBinom q d 1 := by
    have h1le : 1 ≤ d := by omega
    have htot := card_polarSingularSubspace_mul_residueCount (ht := ht) h1le
    rw [natCard_polarGenerator,
      dualPolarResidueCount_eq_mul_Ico q qPowE h1le,
      show Finset.Ico (d - 1) d = {d - 1} from by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
      Finset.prod_singleton] at htot
    have hres_pos : 0 < dualPolarResidueCount q qPowE (d - 1) := by
      rw [dualPolarResidueCount_def]
      exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
    exact Nat.eq_of_mul_eq_mul_right hres_pos (by
      calc Fintype.card (PolarSingularSubspace ht d 1) * dualPolarResidueCount q qPowE (d - 1)
          = (dualPolarResidueCount q qPowE (d - 1) * (qPowE * q ^ (d - 1) + 1)) *
              qBinom q d 1 := htot
        _ = ((qPowE * q ^ (d - 1) + 1) * qBinom q d 1) *
              dualPolarResidueCount q qPowE (d - 1) := by ring)
  have hvar : (∑ P : PolarSingularSubspace ht d 1, ((g P : ℤ) - (m : ℤ)) ^ 2) = 0 := by
    have hexp : ∀ P : PolarSingularSubspace ht d 1,
        ((g P : ℤ) - (m : ℤ)) ^ 2 = (g P : ℤ) ^ 2 - 2 * (m : ℤ) * (g P : ℤ) + (m : ℤ) ^ 2 :=
      fun P ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1z : (∑ P : PolarSingularSubspace ht d 1, (g P : ℤ)) =
        ((G.card * qBinom q d 1 : ℕ) : ℤ) := by
      exact_mod_cast hsum_eq
    have h2z : (∑ P : PolarSingularSubspace ht d 1, (g P : ℤ) ^ 2) =
        ((G.card * (qBinom q d 1 * m) : ℕ) : ℤ) := by
      exact_mod_cast hsum_sq_eq
    have h3z : (Fintype.card (PolarSingularSubspace ht d 1) : ℤ) =
        (((qPowE * q ^ (d - 1) + 1) * qBinom q d 1 : ℕ) : ℤ) := by
      exact_mod_cast hpts
    have hGz : (G.card : ℤ) = (((qPowE * q ^ (d - 1) + 1) * m : ℕ) : ℤ) := by
      exact_mod_cast hG_card
    rw [h1z, h2z, h3z]
    push_cast
    rw [hGz]
    push_cast
    ring
  have hall_sq_zero : ∀ P ∈ (Finset.univ : Finset (PolarSingularSubspace ht d 1)),
      ((g P : ℤ) - (m : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun P _ ↦ sq_nonneg ((g P : ℤ) - (m : ℤ)))).mp hvar
  refine ⟨le_rfl, by omega, fun P ↦ ?_⟩
  have hsq : ((g P : ℤ) - (m : ℤ)) ^ 2 = 0 := hall_sq_zero P (Finset.mem_univ P)
  have hsub : (g P : ℤ) - (m : ℤ) = 0 := sq_eq_zero_iff.mp hsq
  have heq : (g P : ℤ) = (m : ℤ) := sub_eq_zero.mp hsub
  exact Int.ofNat.inj heq

end KSystems

/-! ### 4. Unconditional $\mathbb{F}_2$-Witnesses -/

section Witnesses

variable {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
  {ht : t.AdmissibleField F} {d : ℕ}

/-- Non-degenerate witness for polar regular systems on `W(3, 2)` and `Q^+(3, 2)` under standard
Lean axioms: `Finset.univ` on `W(3, 2)` is a `3`-regular system w.r.t. points of cardinality `15`
with `∅` as `0`-regular system, and `Q^+(3, 2)` admits a `1`-regular system w.r.t. points
(a spread of `3` lines). -/
theorem exists_isPolarRegularSystem_witness_zmod_two :
    let hSymp := admissibleField_symplectic_zmod_two
    let hHyp := admissibleField_hyperbolic_zmod_two
    IsPolarRegularSystem hSymp 2 1 3 Finset.univ ∧
      IsPolarRegularSystem hSymp 2 1 0 ∅ ∧
      Fintype.card (PolarGenerator hSymp 2) = 15 ∧
      IsPolarRegularSystem hHyp 2 1 2 Finset.univ ∧
      ¬ IsPolarHemisystem hHyp 2 1 Finset.univ := by
  let hSymp := admissibleField_symplectic_zmod_two
  let hHyp := admissibleField_hyperbolic_zmod_two
  have h1 : IsPolarRegularSystem hSymp 2 1 3 Finset.univ := by
    have hu := isPolarRegularSystem_univ hSymp 2 (k := 1) le_rfl (by decide)
    have hval : dualPolarResidueCount (Fintype.card (ZMod 2))
        (ClassicalPolarType.symplectic.qPowE (Fintype.card (ZMod 2))) (2 - 1) = 3 := by
      simp [dualPolarResidueCount_def, ClassicalPolarType.qPowE_def]
    rwa [hval] at hu
  have h2 : IsPolarRegularSystem hSymp 2 1 0 ∅ :=
    isPolarRegularSystem_empty hSymp 2 le_rfl (by decide)
  have h3 : Fintype.card (PolarGenerator hSymp 2) = 15 :=
    card_polarGenerator_symplectic_zmod_two
  have h4 : IsPolarRegularSystem hHyp 2 1 2 Finset.univ := by
    have hu := isPolarRegularSystem_univ hHyp 2 (k := 1) le_rfl (by decide)
    have hval : dualPolarResidueCount (Fintype.card (ZMod 2))
        (ClassicalPolarType.hyperbolic.qPowE (Fintype.card (ZMod 2))) (2 - 1) = 2 := by
      simp [dualPolarResidueCount_def, ClassicalPolarType.qPowE_def]
    rwa [hval] at hu
  have h5 : ¬ IsPolarHemisystem hHyp 2 1 Finset.univ := by
    rw [isPolarHemisystem_iff_card h4]
    change ¬ 2 * Fintype.card (PolarGenerator hHyp 2) = Fintype.card (PolarGenerator hHyp 2)
    rw [card_polarGenerator_hyperbolic_zmod_two]
    decide
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Non-degenerate positive and negative witness for `IsPolarPartialSpread`, `IsPolarSpread`,
and `IsPolarPartialOvoid` on `W(3, 2)`. -/
theorem exists_isPolarSpread_and_ovoid_witness_zmod_two :
    let hSymp := admissibleField_symplectic_zmod_two
    IsPolarPartialSpread hSymp 2 ∅ ∧
      ¬ IsPolarSpread hSymp 2 ∅ ∧
      IsPolarPartialOvoid hSymp 2 ∅ ∧
      ¬ IsPolarOvoid hSymp 2 ∅ := by
  let hSymp := admissibleField_symplectic_zmod_two
  refine ⟨by simp, ?_, by simp, ?_⟩
  · rw [isPolarSpread_iff_isPolarRegularSystem (by decide)]
    intro hreg
    have hc := hreg.card_eq
    simp at hc
  · rw [isPolarOvoid_iff]
    rintro ⟨_, huniq⟩
    obtain ⟨W⟩ := Fintype.card_pos_iff.mp
      (by rw [card_polarGenerator_symplectic_zmod_two]; decide)
    obtain ⟨P, hP, _⟩ := huniq W
    exact Finset.notMem_empty P hP.1

end Witnesses

end Projectivization

end
