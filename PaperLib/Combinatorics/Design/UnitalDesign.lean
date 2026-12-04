/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.Configuration.HermitianUnital
public import PaperLib.FieldTheory.Finite.QuadraticInvolution

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Abstract Unitals, Embedded Unitals in Projective Planes, and Tangent/Secant Counting

This module develops abstract unitals (Steiner $2$-$(q^3 + 1, q + 1, 1)$ designs), `Finset`-based
unital designs, and embedded unitals in finite projective planes of order $q^2$:

1. `Configuration.IsUnital`, `Finset.IsUnital`: Steiner $2$-designs of order $q \ge 1$ on $q^3 + 1$
   points with block size $q + 1$, together with exact block-count and replication-number formulas
   (`IsUnital.lineCount_eq`, `IsUnital.card_blocks`, `isUnital_hermitianUnital`).
2. `Configuration.IsEmbeddedUnital`, `Configuration.IsUnitalTangent`,
   `Configuration.IsUnitalSecant`, `Configuration.EmbeddedUnitalSecant`: embedded $(q^3 + 1)$-sets
   in a projective plane `(P, L)` of order $q^2$ meeting every line in $1$ or $q + 1$ points.
3. Point-pencil tangent/secant counting (`IsEmbeddedUnital.card_tangents_through_mem`,
   `IsEmbeddedUnital.card_secants_through_mem`, `IsEmbeddedUnital.card_tangents_through_notMem`,
   `IsEmbeddedUnital.card_secants_through_notMem`), induced Steiner $2$-design structure
   (`IsEmbeddedUnital.isUnital`), and duality (`IsEmbeddedUnital.dual`).
4. Unconditional `q = 2` witness via the classical Hermitian unital $\mathcal{H}_2$ in
   $\mathrm{PG}(2, 4)$ under standard Lean axioms.
-/

public section

open scoped Finset LinearAlgebra.Projectivization

namespace Configuration

/-! ### 1. Abstract Unitals ($2$-$(q^3 + 1, q + 1, 1)$ Designs) -/

section AbstractUnital

/-- An abstract unital of order `q` (`1 ≤ q`) is an incidence structure `(P, L)` forming a
Steiner `2`-design with `q^3 + 1` points and block size `q + 1` (`2-(q^3 + 1, q + 1, 1)`). -/
@[expose] def IsUnital (P L : Type*) [Membership P L] (q : ℕ) : Prop :=
  1 ≤ q ∧ Nat.card P = q ^ 3 + 1 ∧ IsSteinerTwoDesign P L (q + 1)

/-- Definitional unfolding of `Configuration.IsUnital`. -/
theorem isUnital_def (P L : Type*) [Membership P L] (q : ℕ) :
    IsUnital P L q = (1 ≤ q ∧ Nat.card P = q ^ 3 + 1 ∧ IsSteinerTwoDesign P L (q + 1)) :=
  rfl

/-- Logical unfolding of `Configuration.IsUnital`. -/
@[simp]
theorem isUnital_iff {P L : Type*} [Membership P L] {q : ℕ} :
    IsUnital P L q ↔ 1 ≤ q ∧ Nat.card P = q ^ 3 + 1 ∧ IsSteinerTwoDesign P L (q + 1) :=
  Iff.rfl

/-- Every unital of order `q` satisfies `1 ≤ q`. -/
theorem IsUnital.one_le {P L : Type*} [Membership P L] {q : ℕ} (h : IsUnital P L q) : 1 ≤ q :=
  h.1

/-- Every unital of order `q` has `q^3 + 1` points. -/
theorem IsUnital.card_points {P L : Type*} [Membership P L] {q : ℕ} (h : IsUnital P L q) :
    Nat.card P = q ^ 3 + 1 :=
  h.2.1

/-- Every unital of order `q` is a Steiner `2`-design with block size `q + 1`. -/
theorem IsUnital.steinerTwoDesign {P L : Type*} [Membership P L] {q : ℕ} (h : IsUnital P L q) :
    IsSteinerTwoDesign P L (q + 1) :=
  h.2.2

/-- Every point of a unital of order `q` lies on `q^2` blocks. -/
theorem IsUnital.lineCount_eq {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {q : ℕ} (h : IsUnital P L q) (p : P) :
    lineCount L p = q ^ 2 := by
  let _ : IsSteinerTwoDesign P L (q + 1) := h.2.2
  have hmul := IsBlockDesign.lineCount_mul_pred_eq (P := P) (L := L) (k := q + 1) (m := 1) p
  rw [h.card_points, Nat.add_sub_cancel, Nat.add_sub_cancel, mul_one] at hmul
  have hq : 0 < q := h.1
  exact Nat.eq_of_mul_eq_mul_right hq (by rw [hmul]; ring)

/-- A finite unital of order `q` has `q^2 * (q^2 - q + 1)` blocks. -/
theorem IsUnital.card_blocks {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {q : ℕ} (h : IsUnital P L q) :
    Nat.card L = q ^ 2 * (q ^ 2 - q + 1) := by
  let _ : IsSteinerTwoDesign P L (q + 1) := h.2.2
  have hk2 : 2 ≤ q + 1 := Nat.succ_le_succ h.1
  have hmul := IsBlockDesign.card_points_mul_replicationNumber_eq
    (P := P) (L := L) (k := q + 1) (m := 1) hk2
  have hrep : replicationNumber P (q + 1) 1 = q ^ 2 := by
    have hpt : Nonempty P :=
      (Nat.card_pos_iff.mp (by rw [h.card_points]; exact Nat.succ_pos _)).1
    obtain ⟨p⟩ := hpt
    rw [← IsBlockDesign.lineCount_eq_replicationNumber (P := P) (L := L) hk2 p, h.lineCount_eq p]
  rw [h.card_points, hrep] at hmul
  have hq3 : (q ^ 3 + 1) * q ^ 2 = (q ^ 2 * (q ^ 2 - q + 1)) * (q + 1) := by
    have hqq : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
    zify [hqq]
    ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos q) (hmul.symm.trans hq3)

/-- Classical Hermitian unital `(HermitianUnitalPoint σ, HermitianUnitalSecant σ)` is an
abstract unital of order `q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem isUnital_hermitianUnital {E : Type*} [Field E] [Finite E] (σ : E →+* E)
    [hσ : FiniteField.IsQuadraticInvolution σ] :
    IsUnital (HermitianUnitalPoint σ) (HermitianUnitalSecant σ)
      (Nat.card (σ.eqLocusField (RingHom.id E))) := by
  have hq1 : 1 < Nat.card (σ.eqLocusField (RingHom.id E)) :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  exact ⟨hq1.le, natCard_hermitianUnitalPoint σ,
    instIsSteinerTwoDesignHermitianUnital σ⟩

end AbstractUnital

end Configuration

namespace Finset

/-- A `Finset (Finset V)` is a unital of order `q` (`1 ≤ q`) if it is a `2-(q^3 + 1, q + 1, 1)`
BIBD on `V`. -/
@[expose] def IsUnital {V : Type*} [Fintype V] (q : ℕ) (B : Finset (Finset V)) : Prop :=
  1 ≤ q ∧ B.IsBIBD (q ^ 3 + 1) (q + 1) 1

/-- Definitional unfolding of `Finset.IsUnital`. -/
theorem isUnital_def {V : Type*} [Fintype V] (q : ℕ) (B : Finset (Finset V)) :
    B.IsUnital q = (1 ≤ q ∧ B.IsBIBD (q ^ 3 + 1) (q + 1) 1) :=
  rfl

/-- Logical unfolding of `Finset.IsUnital`. -/
@[simp]
theorem isUnital_iff {V : Type*} [Fintype V] {q : ℕ} {B : Finset (Finset V)} :
    B.IsUnital q ↔ 1 ≤ q ∧ B.IsBIBD (q ^ 3 + 1) (q + 1) 1 :=
  Iff.rfl

/-- Correspondence between `Finset.IsUnital` and `Configuration.IsUnital`. -/
theorem isUnital_iff_configurationIsUnital {V : Type*} [Fintype V]
    {q : ℕ} {B : Finset (Finset V)} :
    B.IsUnital q ↔ Configuration.IsUnital V B q := by
  rw [isUnital_iff, Configuration.isUnital_iff]
  constructor
  · rintro ⟨hq, hB⟩
    have hk2 : 2 ≤ q + 1 := Nat.succ_le_succ hq
    obtain ⟨hV, hst⟩ := (isBIBD_one_iff_configurationIsSteinerTwoDesign hk2).mp hB
    exact ⟨hq, (Nat.card_eq_fintype_card (α := V)).trans hV, hst⟩
  · rintro ⟨hq, hV, hst⟩
    have hk2 : 2 ≤ q + 1 := Nat.succ_le_succ hq
    refine ⟨hq, (isBIBD_one_iff_configurationIsSteinerTwoDesign hk2).mpr ⟨?_, hst⟩⟩
    exact (Nat.card_eq_fintype_card (α := V)).symm.trans hV

end Finset

namespace Configuration

/-! ### 2. Embedded Unitals in Finite Projective Planes -/

section EmbeddedUnital

/-- An *embedded unital* `U : Set P` of order `q` (`2 ≤ q`) in a finite projective plane `(P, L)`
of order `q^2` is a subset of `q^3 + 1` points such that every line of `L` meets `U` in either `1`
or `q + 1` points. -/
@[expose] def IsEmbeddedUnital (P L : Type*) [Membership P L]
    [ProjectivePlane P L] (q : ℕ) (U : Set P) : Prop :=
  2 ≤ q ∧ ProjectivePlane.order P L = q ^ 2 ∧ Nat.card U = q ^ 3 + 1 ∧
    ∀ l : L, Nat.card {p : U // p.1 ∈ l} = 1 ∨ Nat.card {p : U // p.1 ∈ l} = q + 1

/-- Definitional unfolding of `Configuration.IsEmbeddedUnital`. -/
theorem isEmbeddedUnital_def (P L : Type*) [Membership P L]
    [ProjectivePlane P L] (q : ℕ) (U : Set P) :
    IsEmbeddedUnital P L q U = (2 ≤ q ∧ ProjectivePlane.order P L = q ^ 2 ∧
      Nat.card U = q ^ 3 + 1 ∧
      ∀ l : L, Nat.card {p : U // p.1 ∈ l} = 1 ∨ Nat.card {p : U // p.1 ∈ l} = q + 1) :=
  rfl

/-- Logical unfolding of `Configuration.IsEmbeddedUnital`. -/
@[simp]
theorem isEmbeddedUnital_iff {P L : Type*} [Membership P L]
    [ProjectivePlane P L] {q : ℕ} {U : Set P} :
    IsEmbeddedUnital P L q U ↔ 2 ≤ q ∧ ProjectivePlane.order P L = q ^ 2 ∧
      Nat.card U = q ^ 3 + 1 ∧
      ∀ l : L, Nat.card {p : U // p.1 ∈ l} = 1 ∨ Nat.card {p : U // p.1 ∈ l} = q + 1 :=
  Iff.rfl

/-- A line `l : L` is *tangent* to `U : Set P` if it meets `U` in a unique point. -/
@[expose] def IsUnitalTangent {P L : Type*} [Membership P L] (U : Set P) (l : L) : Prop :=
  Nat.card {p : U // p.1 ∈ l} = 1

/-- Definitional unfolding of `Configuration.IsUnitalTangent`. -/
theorem isUnitalTangent_def {P L : Type*} [Membership P L] (U : Set P) (l : L) :
    IsUnitalTangent U l = (Nat.card {p : U // p.1 ∈ l} = 1) :=
  rfl

/-- Logical unfolding of `Configuration.IsUnitalTangent`. -/
@[simp]
theorem isUnitalTangent_iff {P L : Type*} [Membership P L] {U : Set P} {l : L} :
    IsUnitalTangent U l ↔ Nat.card {p : U // p.1 ∈ l} = 1 :=
  Iff.rfl

/-- A line `l : L` is *secant* to `U : Set P` of order `q` if it meets `U` in `q + 1` points. -/
@[expose] def IsUnitalSecant {P L : Type*} [Membership P L] (q : ℕ) (U : Set P) (l : L) : Prop :=
  Nat.card {p : U // p.1 ∈ l} = q + 1

/-- Definitional unfolding of `Configuration.IsUnitalSecant`. -/
theorem isUnitalSecant_def {P L : Type*} [Membership P L] (q : ℕ) (U : Set P) (l : L) :
    IsUnitalSecant q U l = (Nat.card {p : U // p.1 ∈ l} = q + 1) :=
  rfl

/-- Logical unfolding of `Configuration.IsUnitalSecant`. -/
@[simp]
theorem isUnitalSecant_iff {P L : Type*} [Membership P L] {q : ℕ} {U : Set P} {l : L} :
    IsUnitalSecant q U l ↔ Nat.card {p : U // p.1 ∈ l} = q + 1 :=
  Iff.rfl

/-- Secant lines of an embedded unital `U` of order `q`. -/
abbrev EmbeddedUnitalSecant {P : Type*} (L : Type*) [Membership P L] (q : ℕ) (U : Set P) : Type _ :=
  {l : L // IsUnitalSecant q U l}

/-- Canonical membership of `U` in `EmbeddedUnitalSecant L q U`. -/
instance instMembershipEmbeddedUnital {P L : Type*} [Membership P L] {q : ℕ} {U : Set P} :
    Membership U (EmbeddedUnitalSecant L q U) where
  mem l p := p.1 ∈ l.1

/-- Unfolding lemma for membership in `EmbeddedUnitalSecant L q U`. -/
@[simp]
theorem mem_embeddedUnitalSecant_iff {P L : Type*} [Membership P L] {q : ℕ} {U : Set P}
    {p : U} {l : EmbeddedUnitalSecant L q U} :
    p ∈ l ↔ p.1 ∈ l.1 :=
  Iff.rfl

/-- Every line of `L` is either a tangent or a secant of an embedded unital `U` (and not both). -/
theorem IsEmbeddedUnital.tangent_or_secant {P L : Type*} [Membership P L]
    [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U) (l : L) :
    Xor (IsUnitalTangent U l) (IsUnitalSecant q U l) := by
  have hq : 2 ≤ q := hU.1
  rcases hU.2.2.2 l with ht | hs
  · exact Or.inl ⟨ht, fun hsec ↦ by rw [isUnitalSecant_iff, ht] at hsec; omega⟩
  · exact Or.inr ⟨hs, fun htan ↦ by rw [isUnitalTangent_iff, hs] at htan; omega⟩

/-- Partition equivalence decomposing the line pencil through `p` into tangents and secants of
`U`. -/
private def pointPencilTangentSecantEquiv {P : Type*} (L : Type*) [Membership P L]
    [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U)
    [DecidablePred (IsUnitalTangent U (L := L))] (p : P) :
    {l : L // p ∈ l} ≃
      {l : L // p ∈ l ∧ IsUnitalTangent U l} ⊕ {l : L // p ∈ l ∧ IsUnitalSecant q U l} where
  toFun := fun ⟨l, hpl⟩ ↦
    if h : IsUnitalTangent U l then Sum.inl ⟨l, hpl, h⟩
    else Sum.inr ⟨l, hpl, (hU.tangent_or_secant l).resolve_left (fun ht ↦ h ht.1) |>.1⟩
  invFun := fun
    | Sum.inl ⟨l, hpl, _⟩ => ⟨l, hpl⟩
    | Sum.inr ⟨l, hpl, _⟩ => ⟨l, hpl⟩
  left_inv := fun ⟨l, hpl⟩ ↦ by
    dsimp only
    split_ifs <;> rfl
  right_inv := by
    rintro (⟨l, hpl, ht⟩ | ⟨l, hpl, hs⟩)
    · dsimp only
      split_ifs
      rfl
    · rcases hU.tangent_or_secant l with ⟨_, hnsec⟩ | ⟨_, hnt⟩
      · exact False.elim (hnsec hs)
      · dsimp only
        split_ifs
        rfl

/-- Sum identity decomposing the number of lines through `p` into tangents plus secants. -/
private lemma card_tangents_add_card_secants {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U) (p : P) :
    Nat.card {l : L // p ∈ l ∧ IsUnitalTangent U l} +
      Nat.card {l : L // p ∈ l ∧ IsUnitalSecant q U l} = q ^ 2 + 1 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  have hlc : Fintype.card {l : L // p ∈ l} = q ^ 2 + 1 := by
    have h := ProjectivePlane.lineCount_eq (P := P) (L := L) p
    rw [lineCount, Nat.card_eq_fintype_card, hU.2.1] at h
    exact h
  have hsum := Fintype.card_congr (pointPencilTangentSecantEquiv L hU p)
  rw [Fintype.card_sum] at hsum
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hsum, hlc]

/-- Every line through two distinct points of an embedded unital `U` is a secant of `U`. -/
theorem IsEmbeddedUnital.isUnitalSecant_of_two_mem {P L : Type*} [Membership P L] [Finite P]
    [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U)
    {p₁ p₂ : U} (hne : p₁ ≠ p₂) {l : L} (hp₁ : p₁.1 ∈ l) (hp₂ : p₂.1 ∈ l) :
    IsUnitalSecant q U l := by
  rcases hU.2.2.2 l with htan | hsec
  · exfalso
    have hsub : Subsingleton {p : U // p.1 ∈ l} :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [htan])
    have heq : (⟨p₁, hp₁⟩ : {p : U // p.1 ∈ l}) = ⟨p₂, hp₂⟩ := Subsingleton.elim _ _
    exact hne (congrArg Subtype.val heq)
  · exact hsec

/-- **Induced Steiner `2`-design of an embedded unital**:
The points of an embedded unital `U` together with its secants form an abstract unital of order
`q` (`2-(q^3 + 1, q + 1, 1)` design). -/
theorem IsEmbeddedUnital.isUnital {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U) :
    IsUnital U (EmbeddedUnitalSecant L q U) q := by
  refine ⟨le_trans (by decide) hU.1, hU.2.2.1, ?_⟩
  have hreg : IsLineRegular U (EmbeddedUnitalSecant L q U) (q + 1) :=
    { finite_pointsOn := fun _ ↦ Subtype.finite
      pointCount_eq := fun l ↦ by
        have he : {p : U // p ∈ l} ≃ {p : U // p.1 ∈ l.1} :=
          ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        exact (Nat.card_congr he).trans l.2 }
  have hpwb : IsPairwiseBalanced U (EmbeddedUnitalSecant L q U) 1 :=
    { finite_pairLines := fun _ ↦ Subtype.finite
      pairLineCount_eq := fun {p₁ p₂} hne ↦ by
        have hne' : p₁.1 ≠ p₂.1 := fun h ↦ hne (Subtype.ext h)
        obtain ⟨l₀, ⟨hl₀₁, hl₀₂⟩, hl₀uniq⟩ :=
          HasLines.existsUnique_line (P := P) (L := L) p₁.1 p₂.1 hne'
        have hsec : IsUnitalSecant q U l₀ := hU.isUnitalSecant_of_two_mem hne hl₀₁ hl₀₂
        let L₀ : EmbeddedUnitalSecant L q U := ⟨l₀, hsec⟩
        let _ : Unique {l : EmbeddedUnitalSecant L q U // p₁ ∈ l ∧ p₂ ∈ l} :=
          ⟨⟨L₀, hl₀₁, hl₀₂⟩, fun ⟨l, h1, h2⟩ ↦
            Subtype.ext (Subtype.ext (hl₀uniq l.1 ⟨h1, h2⟩))⟩
        rw [pairLineCount_def]
        exact Nat.card_unique }
  have hbd : IsBlockDesign U (EmbeddedUnitalSecant L q U) (q + 1) 1 :=
    { toIsLineRegular := hreg, toIsPairwiseBalanced := hpwb }
  exact { toIsBlockDesign := hbd, two_le := Nat.succ_le_succ (le_trans (by decide) hU.1) }

/-- Point-pencil secant count at a point `p ∈ U`: every point of an embedded unital lies on `q^2`
secant lines. -/
theorem IsEmbeddedUnital.card_secants_through_mem {P L : Type*} [Membership P L] [Finite P]
    [Finite L] [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U)
    {p : P} (hp : p ∈ U) :
    Nat.card {l : L // p ∈ l ∧ IsUnitalSecant q U l} = q ^ 2 := by
  let pU : U := ⟨p, hp⟩
  have hu := hU.isUnital
  have he : {l : L // p ∈ l ∧ IsUnitalSecant q U l} ≃
      {l : EmbeddedUnitalSecant L q U // pU ∈ l} :=
    ⟨fun ⟨l, hpl, hsec⟩ ↦ ⟨⟨l, hsec⟩, hpl⟩,
      fun ⟨⟨l, hsec⟩, hpl⟩ ↦ ⟨l, hpl, hsec⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr he]
  exact hu.lineCount_eq pU

/-- Point-pencil tangent count at a point `p ∈ U`: every point of an embedded unital lies on a
unique tangent line (`Nat.card {l : L // p ∈ l ∧ IsUnitalTangent U l} = 1`). -/
theorem IsEmbeddedUnital.card_tangents_through_mem {P L : Type*} [Membership P L] [Finite P]
    [Finite L] [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U)
    {p : P} (hp : p ∈ U) :
    Nat.card {l : L // p ∈ l ∧ IsUnitalTangent U l} = 1 := by
  have hsum := card_tangents_add_card_secants hU p
  rw [hU.card_secants_through_mem hp] at hsum
  omega

/-- Point-pencil tangent count at an exterior point `p ∉ U`: every point of `P \ U` lies on
`q + 1` tangent lines of `U`. -/
theorem IsEmbeddedUnital.card_tangents_through_notMem {P L : Type*} [Membership P L] [Finite P]
    [Finite L] [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U)
    {p : P} (hp : p ∉ U) :
    Nat.card {l : L // p ∈ l ∧ IsUnitalTangent U l} = q + 1 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  let Flags := {x : U × L // p ∈ x.2 ∧ x.1.1 ∈ x.2}
  have hF1 : Fintype.card Flags = q ^ 3 + 1 := by
    have e1 : Flags ≃ U :=
      { toFun := fun ⟨⟨u, _⟩, _⟩ ↦ u
        invFun := fun u ↦
          have hne : p ≠ u.1 := fun h ↦ hp (h ▸ u.2)
          let l := (HasLines.existsUnique_line (P := P) (L := L) p u.1 hne).choose
          have hl : p ∈ l ∧ u.1 ∈ l :=
            (HasLines.existsUnique_line (P := P) (L := L) p u.1 hne).choose_spec.1
          ⟨⟨u, l⟩, hl⟩
        left_inv := fun ⟨⟨u, l⟩, hpl, hul⟩ ↦ by
          have hne : p ≠ u.1 := fun h ↦ hp (h ▸ u.2)
          have huniq :=
            (HasLines.existsUnique_line (P := P) (L := L) p u.1 hne).choose_spec.2 l ⟨hpl, hul⟩
          ext
          · rfl
          · exact huniq.symm
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e1, ← Nat.card_eq_fintype_card, hU.2.2.1]
  have hF2 : Fintype.card Flags =
      Fintype.card {l : L // p ∈ l ∧ IsUnitalTangent U l} +
        (q + 1) * Fintype.card {l : L // p ∈ l ∧ IsUnitalSecant q U l} := by
    let Lp := {l : L // p ∈ l}
    have e2 : Flags ≃ Σ l : Lp, {u : U // u.1 ∈ l.1} :=
      ⟨fun ⟨⟨u, l⟩, hpl, hul⟩ ↦ ⟨⟨l, hpl⟩, ⟨u, hul⟩⟩,
        fun ⟨⟨l, hpl⟩, ⟨u, hul⟩⟩ ↦ ⟨⟨u, l⟩, hpl, hul⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let eSplit := pointPencilTangentSecantEquiv L hU p
    rw [Fintype.card_congr e2, Fintype.card_sigma, Fintype.sum_equiv eSplit _
      (Sum.elim
        (fun x : {l : L // p ∈ l ∧ IsUnitalTangent U l} ↦ Fintype.card {u : U // u.1 ∈ x.1})
        (fun x : {l : L // p ∈ l ∧ IsUnitalSecant q U l} ↦ Fintype.card {u : U // u.1 ∈ x.1}))
      (fun ⟨l, hpl⟩ ↦ by
        dsimp only [eSplit, pointPencilTangentSecantEquiv, Equiv.coe_fn_mk]
        split_ifs <;> rfl)]
    rw [Fintype.sum_sum_type]
    have hT : (∑ x : {l : L // p ∈ l ∧ IsUnitalTangent U l},
        (Sum.elim
          (fun x : {l : L // p ∈ l ∧ IsUnitalTangent U l} ↦ Fintype.card {u : U // u.1 ∈ x.1})
          (fun x : {l : L // p ∈ l ∧ IsUnitalSecant q U l} ↦ Fintype.card {u : U // u.1 ∈ x.1}))
          (Sum.inl x)) =
        Fintype.card {l : L // p ∈ l ∧ IsUnitalTangent U l} := by
      have h1 : ∀ x : {l : L // p ∈ l ∧ IsUnitalTangent U l},
          Fintype.card {u : U // u.1 ∈ x.1} = 1 := fun x ↦
        (Nat.card_eq_fintype_card (α := {u : U // u.1 ∈ x.1})).symm.trans x.2.2
      simp [h1]
    have hS : (∑ x : {l : L // p ∈ l ∧ IsUnitalSecant q U l},
        (Sum.elim
          (fun x : {l : L // p ∈ l ∧ IsUnitalTangent U l} ↦ Fintype.card {u : U // u.1 ∈ x.1})
          (fun x : {l : L // p ∈ l ∧ IsUnitalSecant q U l} ↦ Fintype.card {u : U // u.1 ∈ x.1}))
          (Sum.inr x)) =
        (q + 1) * Fintype.card {l : L // p ∈ l ∧ IsUnitalSecant q U l} := by
      have hq1 : ∀ x : {l : L // p ∈ l ∧ IsUnitalSecant q U l},
          Fintype.card {u : U // u.1 ∈ x.1} = q + 1 := fun x ↦
        (Nat.card_eq_fintype_card (α := {u : U // u.1 ∈ x.1})).symm.trans x.2.2
      simp [hq1, mul_comm]
    rw [hT, hS]
  have htot := card_tangents_add_card_secants hU p
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at htot
  rw [Nat.card_eq_fintype_card]
  set t := Fintype.card {l : L // p ∈ l ∧ IsUnitalTangent U l}
  set s := Fintype.card {l : L // p ∈ l ∧ IsUnitalSecant q U l}
  have heq_mul : q * t = q * (q + 1) := by
    have hts : t + s = q ^ 2 + 1 := htot
    have h1 : q ^ 3 + 1 = t + (q + 1) * s := hF1.symm.trans hF2
    zify
    calc (q : ℤ) * t = (q + 1) * (t + s : ℤ) - (t + (q + 1) * s : ℤ) := by ring
      _ = (q + 1) * (q ^ 2 + 1 : ℤ) - (q ^ 3 + 1 : ℤ) := by
          exact_mod_cast (by rw [hts, h1])
      _ = q * (q + 1) := by ring
  have hq_pos : 0 < q := lt_of_lt_of_le (by decide) hU.1
  exact Nat.eq_of_mul_eq_mul_left hq_pos heq_mul

/-- Point-pencil secant count at an exterior point `p ∉ U`: every point of `P \ U` lies on
`q^2 - q` secant lines of `U`. -/
theorem IsEmbeddedUnital.card_secants_through_notMem {P L : Type*} [Membership P L] [Finite P]
    [Finite L] [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U)
    {p : P} (hp : p ∉ U) :
    Nat.card {l : L // p ∈ l ∧ IsUnitalSecant q U l} = q ^ 2 - q := by
  have hsum := card_tangents_add_card_secants hU p
  rw [hU.card_tangents_through_notMem hp] at hsum
  omega

/-- Total number of tangent lines to an embedded unital `U` of order `q` equals `q^3 + 1`. -/
theorem IsEmbeddedUnital.card_tangents {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U) :
    Nat.card {l : L // IsUnitalTangent U l} = q ^ 3 + 1 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  let Flags := {x : U × {l : L // IsUnitalTangent U l} // x.1.1 ∈ x.2.1}
  have e1 : Flags ≃ U :=
    { toFun := fun ⟨⟨u, _⟩, _⟩ ↦ u
      invFun := fun u ↦ by
        have h1 : Nat.card {l : L // u.1 ∈ l ∧ IsUnitalTangent U l} = 1 :=
          hU.card_tangents_through_mem u.2
        have hne : Nonempty {l : L // u.1 ∈ l ∧ IsUnitalTangent U l} :=
          (Nat.card_pos_iff.mp (h1 ▸ one_pos)).1
        let l := Classical.arbitrary {l : L // u.1 ∈ l ∧ IsUnitalTangent U l}
        exact ⟨⟨u, ⟨l.1, l.2.2⟩⟩, l.2.1⟩
      left_inv := by
        rintro ⟨⟨u, ⟨l, htan⟩⟩, hul⟩
        have h1 : Nat.card {l' : L // u.1 ∈ l' ∧ IsUnitalTangent U l'} = 1 :=
          hU.card_tangents_through_mem u.2
        have hsub : Subsingleton {l' : L // u.1 ∈ l' ∧ IsUnitalTangent U l'} :=
          Finite.card_le_one_iff_subsingleton.mp (by rw [h1])
        have hne : Nonempty {l' : L // u.1 ∈ l' ∧ IsUnitalTangent U l'} :=
          (Nat.card_pos_iff.mp (h1 ▸ one_pos)).1
        let l₀ := Classical.arbitrary {l' : L // u.1 ∈ l' ∧ IsUnitalTangent U l'}
        have heq : (⟨l, hul, htan⟩ : {l' : L // u.1 ∈ l' ∧ IsUnitalTangent U l'}) = l₀ :=
          Subsingleton.elim _ _
        have hval : l = l₀.1 := congrArg Subtype.val heq
        subst hval
        rfl
      right_inv := fun u ↦ rfl }
  have e2 : Flags ≃ {l : L // IsUnitalTangent U l} :=
    { toFun := fun ⟨⟨_, l⟩, _⟩ ↦ l
      invFun := fun ⟨l, htan⟩ ↦ by
        have hne : Nonempty {u : U // u.1 ∈ l} := (Nat.card_pos_iff.mp (htan ▸ one_pos)).1
        let u := Classical.arbitrary {u : U // u.1 ∈ l}
        exact ⟨⟨u.1, ⟨l, htan⟩⟩, u.2⟩
      left_inv := by
        rintro ⟨⟨u, ⟨l, htan⟩⟩, hul⟩
        have hsub : Subsingleton {u' : U // u'.1 ∈ l} :=
          Finite.card_le_one_iff_subsingleton.mp (by rw [htan])
        have hne : Nonempty {u' : U // u'.1 ∈ l} := (Nat.card_pos_iff.mp (htan ▸ one_pos)).1
        let u₀ := Classical.arbitrary {u' : U // u'.1 ∈ l}
        have heq : (⟨u, hul⟩ : {u' : U // u'.1 ∈ l}) = u₀ := Subsingleton.elim _ _
        have hval : u = u₀.1 := congrArg Subtype.val heq
        subst hval
        rfl
      right_inv := fun ⟨l, htan⟩ ↦ rfl }
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e2, Fintype.card_congr e1,
    ← Nat.card_eq_fintype_card, hU.2.2.1]

/-- **Duality of embedded unitals**: the set of tangent lines of an embedded unital `U` of order
`q` in `(P, L)` forms an embedded unital of order `q` in the dual projective plane
`(Dual L, Dual P)`. -/
theorem IsEmbeddedUnital.dual {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [ProjectivePlane P L] {q : ℕ} {U : Set P} (hU : IsEmbeddedUnital P L q U) :
    IsEmbeddedUnital (Dual L) (Dual P) q
      {l : Dual L | IsUnitalTangent U (Dual.ofDual l)} := by
  let Udual : Set (Dual L) := {l : Dual L | IsUnitalTangent U (Dual.ofDual l)}
  have hord : ProjectivePlane.order (Dual L) (Dual P) = q ^ 2 := by
    rw [ProjectivePlane.Dual.order P L]
    exact hU.2.1
  have hcard : Nat.card Udual = q ^ 3 + 1 := by
    have he : Udual ≃ {l : L // IsUnitalTangent U l} :=
      ⟨fun ⟨l, hl⟩ ↦ ⟨Dual.ofDual l, hl⟩, fun ⟨l, hl⟩ ↦ ⟨Dual.toDual l, hl⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr he]
    exact hU.card_tangents
  refine ⟨hU.1, hord, hcard, fun p ↦ ?_⟩
  let p₀ : P := Dual.ofDual p
  have he : {l : Udual // l.1 ∈ p} ≃ {l : L // p₀ ∈ l ∧ IsUnitalTangent U l} :=
    ⟨fun ⟨⟨l, hl⟩, hlp⟩ ↦ ⟨Dual.ofDual l, hlp, hl⟩,
      fun ⟨l, hpl, hl⟩ ↦ ⟨⟨Dual.toDual l, hl⟩, hpl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr he]
  by_cases hp : p₀ ∈ U
  · exact Or.inl (hU.card_tangents_through_mem hp)
  · exact Or.inr (hU.card_tangents_through_notMem hp)

end EmbeddedUnital

/-! ### 3. Non-Degenerate `q = 2` Unital Witness -/

section Witnesses

/-- Unconditional `q = 2` witness on `GaloisField 2 2`: the classical Hermitian unital
$\mathcal{H}_2$ satisfies `IsUnital` with `9` points, `12` secant blocks, and `4` blocks per point
under standard Lean axioms. -/
theorem exists_isUnital_galoisField_two_two_witness :
    let σ := iterateFrobenius (GaloisField 2 2) 2 1
    IsUnital (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) 2 ∧
      Nat.card (HermitianUnitalPoint σ) = 9 ∧
      Nat.card (HermitianUnitalSecant σ) = 12 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let σ := iterateFrobenius (GaloisField 2 2) 2 1
  have hu := isUnital_hermitianUnital σ
  have hq : Nat.card (σ.eqLocusField (RingHom.id (GaloisField 2 2))) = 2 := by
    have hinv := FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two
    have hsq := hinv.natCard_eq_natCard_eqLocusField_sq
    have hcard4 : Nat.card (GaloisField 2 2) = 4 :=
      GaloisField.card 2 2 (by decide)
    rw [hcard4] at hsq
    nlinarith
  have h1 : IsUnital (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) 2 := by
    rwa [hq] at hu
  let _ : Finite (HermitianUnitalPoint σ) := Subtype.finite
  let _ : Finite (HermitianUnitalSecant σ) := Subtype.finite
  have hpts : Nat.card (HermitianUnitalPoint σ) = 9 := h1.card_points
  have hblks : Nat.card (HermitianUnitalSecant σ) = 12 := h1.card_blocks
  exact ⟨h1, hpts, hblks⟩

end Witnesses

end Configuration

end
