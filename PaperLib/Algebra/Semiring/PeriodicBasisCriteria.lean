module

public import PaperLib.Algebra.Semiring.ConstFreeSemiring

import PaperLib.ModelTheory.UniversalAlgebra.FiniteTransfer

/-!
# Band, Null, and Wang–Shao Periodic Varieties of Semirings

Equational varieties, state-recurrence periodicity reductions, and separation witnesses for
constant-free semirings (`ConstFreeSemiring`) and additively idempotent semirings
(`AddIdempSemiring`) in the signature `FirstOrder.Language.addIdempSemiring`, proved under
standard Lean axioms:

1. **Band, null, and join ai-semiring varieties**: defining identities `aiBandEq` (`x^2 ≈ x`) and
   `aiNullEq` (`xy ≈ zt`), finitely based equational varieties `aiBandVariety` and `aiNullVariety`,
   their variety join `bandNullJoinVariety = HSP(aiBandVariety ∪ aiNullVariety)`, and the
   separating-family membership criterion `bundled_mem_bandNullJoinVariety_of_separating`.
2. **Wang–Shao periodic semiring varieties and state-recurrence reduction**:
   - defining identities `wangShaoPowEq n` (`x^n ≈ x`) and `wangShaoAbsorbEq n`
     (`x + (2^n - 2)(xyx) ≈ x`), and the finitely based equational variety `wangShaoVariety n`;
   - the Wang–Shao state recurrence `wangShaoStateStep` / `wangShaoState` tracking
     `(a^(k + 2), (2^(k + 2) - 2) • a)` and the periodicity reduction theorem
     `exists_wangShao_le_of_state_repeat`.
3. **Non-vacuity and separation witnesses**: nontrivial universe-polymorphic
   witnesses separating `aiBandVariety`, `aiNullVariety`, `wangShaoVariety n`, and
   `aiSemiringClass`.

## Main declarations

- `AddIdempSemiring.aiBandEq`, `AddIdempSemiring.aiNullEq`, `AddIdempSemiring.aiBandVariety`,
  `AddIdempSemiring.aiNullVariety`, `AddIdempSemiring.bandNullJoinVariety`,
  `AddIdempSemiring.bundled_mem_bandNullJoinVariety_of_separating`.
- `ConstFreeSemiring.wangShaoPowEq`, `ConstFreeSemiring.wangShaoAbsorbEq`,
  `ConstFreeSemiring.wangShaoVariety`.
- `ConstFreeSemiring.posMul_add`, `ConstFreeSemiring.wangShaoStateStep`,
  `ConstFreeSemiring.wangShaoState`, `ConstFreeSemiring.wangShaoState_fst`,
  `ConstFreeSemiring.wangShaoState_snd`, `ConstFreeSemiring.wangShaoState_periodic`,
  `ConstFreeSemiring.exists_wangShaoState_lt_of_repeat`,
  `ConstFreeSemiring.exists_wangShao_le_of_state_repeat`.
- `AddIdempSemiring.exists_nontrivial_mem_aiBandVariety_not_aiNullVariety`,
  `AddIdempSemiring.exists_nontrivial_mem_aiNullVariety_not_aiBandVariety`,
  `ConstFreeSemiring.exists_nontrivial_mem_wangShaoVariety`,
  `ConstFreeSemiring.exists_nontrivial_not_mem_wangShaoVariety`.
-/

public section

universe u

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Band, Null, and Join Varieties of AI-Semirings -/

namespace AddIdempSemiring

section BandNullVarieties

/-- Finitary equation `x * x ≈ x` defining multiplicatively idempotent (band) ai-semirings. -/
def aiBandEq : addIdempSemiring.FinEquation :=
  ⟨1, mulTerm (.var 0) (.var 0), .var 0⟩

/-- Definitional equality for `aiBandEq`. -/
theorem aiBandEq_def : aiBandEq = ⟨1, mulTerm (.var 0) (.var 0), .var 0⟩ := (rfl)

/-- A compatible structure satisfies `aiBandEq` iff multiplication is idempotent (`x * x = x`). -/
theorem satisfies_aiBandEq_iff {S : Type*} [Add S] [Mul S] [addIdempSemiring.Structure S]
    [CompatibleAddIdempSemiring S] :
    SatisfiesEquation S aiBandEq.2.1 aiBandEq.2.2 ↔ ∀ x : S, x * x = x := by
  rw [aiBandEq_def]
  constructor
  · intro h x
    simpa using h (fun _ ↦ x)
  · intro h v
    simpa using h (v 0)

/-- Finitary equation `x * y ≈ z * t` defining null (constant-multiplication) ai-semirings. -/
def aiNullEq : addIdempSemiring.FinEquation :=
  ⟨4, mulTerm (.var 0) (.var 1), mulTerm (.var 2) (.var 3)⟩

/-- Definitional equality for `aiNullEq`. -/
theorem aiNullEq_def : aiNullEq = ⟨4, mulTerm (.var 0) (.var 1), mulTerm (.var 2) (.var 3)⟩ := (rfl)

/-- A compatible structure satisfies `aiNullEq` iff all binary products coincide
(`x * y = z * t`). -/
theorem satisfies_aiNullEq_iff {S : Type*} [Add S] [Mul S] [addIdempSemiring.Structure S]
    [CompatibleAddIdempSemiring S] :
    SatisfiesEquation S aiNullEq.2.1 aiNullEq.2.2 ↔ ∀ x y z t : S, x * y = z * t := by
  rw [aiNullEq_def]
  constructor
  · intro h x y z t
    simpa using h ![x, y, z, t]
  · intro h v
    simpa using h (v 0) (v 1) (v 2) (v 3)

/-- The equational variety of multiplicatively idempotent (band) ai-semirings, defined by
`aiAxioms ∪ {x * x ≈ x}`. -/
def aiBandVariety : Set (Bundled.{u} addIdempSemiring.Structure) :=
  modelsFinEquations ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ {aiBandEq})

/-- Definitional equality for `aiBandVariety`. -/
theorem aiBandVariety_def :
    aiBandVariety.{u} =
      modelsFinEquations ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ {aiBandEq}) := (rfl)

/-- `aiBandVariety` is an equational variety. -/
theorem isEquationalVariety_aiBandVariety : IsEquationalVariety aiBandVariety.{u} :=
  isEquationalVariety_modelsFinEquations _

/-- `aiBandVariety` is finitely based. -/
theorem isFinitelyBasedClass_aiBandVariety : IsFinitelyBasedClass aiBandVariety.{u} :=
  ⟨_, aiAxioms.finite_toSet.union (Set.finite_singleton _), aiBandVariety_def⟩

/-- Every member of `aiBandVariety` belongs to `aiSemiringClass`. -/
theorem aiBandVariety_subset_aiSemiringClass : aiBandVariety.{u} ⊆ aiSemiringClass.{u} := by
  rw [aiBandVariety_def, aiSemiringClass_def]
  exact modelsFinEquations_anti Set.subset_union_left

/-- Membership characterization for `aiBandVariety`. -/
theorem mem_aiBandVariety_iff {A : Bundled.{u} addIdempSemiring.Structure} :
    A ∈ aiBandVariety.{u} ↔
      A ∈ aiSemiringClass.{u} ∧ SatisfiesEquation A aiBandEq.2.1 aiBandEq.2.2 := by
  rw [aiBandVariety_def, aiSemiringClass_def, mem_modelsFinEquations_iff,
    mem_modelsFinEquations_iff]
  constructor
  · intro h
    exact ⟨fun e he ↦ h e (Or.inl he), h aiBandEq (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ e (he | rfl)
    · exact h1 e he
    · exact h2

/-- A bundled `AddIdempSemiring S` lies in `aiBandVariety` iff `∀ x : S, x * x = x`. -/
theorem bundled_mem_aiBandVariety_iff {S : Type u} [AddIdempSemiring S] :
    bundled S ∈ aiBandVariety.{u} ↔ ∀ x : S, x * x = x := by
  rw [mem_aiBandVariety_iff, and_iff_right (bundled_mem_aiSemiringClass S),
    ← satisfies_aiBandEq_iff]
  rfl

/-- The equational variety of null (constant-multiplication) ai-semirings, defined by
`aiAxioms ∪ {x * y ≈ z * t}`. -/
def aiNullVariety : Set (Bundled.{u} addIdempSemiring.Structure) :=
  modelsFinEquations ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ {aiNullEq})

/-- Definitional equality for `aiNullVariety`. -/
theorem aiNullVariety_def :
    aiNullVariety.{u} =
      modelsFinEquations ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ {aiNullEq}) := (rfl)

/-- `aiNullVariety` is an equational variety. -/
theorem isEquationalVariety_aiNullVariety : IsEquationalVariety aiNullVariety.{u} :=
  isEquationalVariety_modelsFinEquations _

/-- `aiNullVariety` is finitely based. -/
theorem isFinitelyBasedClass_aiNullVariety : IsFinitelyBasedClass aiNullVariety.{u} :=
  ⟨_, aiAxioms.finite_toSet.union (Set.finite_singleton _), aiNullVariety_def⟩

/-- Every member of `aiNullVariety` belongs to `aiSemiringClass`. -/
theorem aiNullVariety_subset_aiSemiringClass : aiNullVariety.{u} ⊆ aiSemiringClass.{u} := by
  rw [aiNullVariety_def, aiSemiringClass_def]
  exact modelsFinEquations_anti Set.subset_union_left

/-- Membership characterization for `aiNullVariety`. -/
theorem mem_aiNullVariety_iff {A : Bundled.{u} addIdempSemiring.Structure} :
    A ∈ aiNullVariety.{u} ↔
      A ∈ aiSemiringClass.{u} ∧ SatisfiesEquation A aiNullEq.2.1 aiNullEq.2.2 := by
  rw [aiNullVariety_def, aiSemiringClass_def, mem_modelsFinEquations_iff,
    mem_modelsFinEquations_iff]
  constructor
  · intro h
    exact ⟨fun e he ↦ h e (Or.inl he), h aiNullEq (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ e (he | rfl)
    · exact h1 e he
    · exact h2

/-- A bundled `AddIdempSemiring S` lies in `aiNullVariety` iff `∀ x y z t : S, x * y = z * t`. -/
theorem bundled_mem_aiNullVariety_iff {S : Type u} [AddIdempSemiring S] :
    bundled S ∈ aiNullVariety.{u} ↔ ∀ x y z t : S, x * y = z * t := by
  rw [mem_aiNullVariety_iff, and_iff_right (bundled_mem_aiSemiringClass S),
    ← satisfies_aiNullEq_iff]
  rfl

/-- The variety join `HSP(aiBandVariety ∪ aiNullVariety)` of band and null ai-semirings. -/
def bandNullJoinVariety : Set (Bundled.{u} addIdempSemiring.Structure) :=
  classHSP.{0, 0, u} (aiBandVariety.{u} ∪ aiNullVariety.{u})

/-- Definitional equality for `bandNullJoinVariety`. -/
theorem bandNullJoinVariety_def :
    bandNullJoinVariety.{u} = classHSP.{0, 0, u} (aiBandVariety.{u} ∪ aiNullVariety.{u}) := (rfl)

/-- `bandNullJoinVariety` is an equational variety. -/
theorem isEquationalVariety_bandNullJoinVariety : IsEquationalVariety bandNullJoinVariety.{u} :=
  isEquationalVariety_classHSP _

/-- `aiBandVariety` is contained in `bandNullJoinVariety`. -/
theorem aiBandVariety_subset_bandNullJoinVariety :
    aiBandVariety.{u} ⊆ bandNullJoinVariety.{u} :=
  Set.subset_union_left.trans (subset_classHSP _)

/-- `aiNullVariety` is contained in `bandNullJoinVariety`. -/
theorem aiNullVariety_subset_bandNullJoinVariety :
    aiNullVariety.{u} ⊆ bandNullJoinVariety.{u} :=
  Set.subset_union_right.trans (subset_classHSP _)

/-- Every member of `bandNullJoinVariety` belongs to `aiSemiringClass`. -/
theorem bandNullJoinVariety_subset_aiSemiringClass :
    bandNullJoinVariety.{u} ⊆ aiSemiringClass.{u} :=
  classHSP_subset_modelsFinEquations
    (Set.union_subset aiBandVariety_subset_aiSemiringClass aiNullVariety_subset_aiSemiringClass)

/-- If `bundled S ∈ bandNullJoinVariety`, then `variety S ⊆ bandNullJoinVariety`. -/
theorem variety_subset_bandNullJoinVariety_of_mem {S : Type u} [AddIdempSemiring S]
    (hmem : bundled S ∈ bandNullJoinVariety.{u}) :
    variety S ⊆ bandNullJoinVariety.{u} := by
  rw [variety_def, bandNullJoinVariety_def]
  exact (classHSP_mono (Set.singleton_subset_iff.mpr hmem)).trans (classHSP_idem _).subset

/-- Separating-family criterion for membership in `bandNullJoinVariety`: if a family of
homomorphisms `q i : S →[addIdempSemiring] Q i` separates points of `S` and every target `Q i` is
either multiplicatively idempotent (band) or null, then `bundled S ∈ bandNullJoinVariety`. -/
theorem bundled_mem_bandNullJoinVariety_of_separating {ι : Type*} {S : Type u}
    [AddIdempSemiring S] {Q : ι → Type*} [∀ i, AddIdempSemiring (Q i)]
    (q : ∀ i : ι, S →[addIdempSemiring] Q i)
    (hsep : ∀ a₁ a₂ : S, a₁ ≠ a₂ → ∃ i, q i a₁ ≠ q i a₂)
    (hQ : ∀ i, (∀ x : Q i, x * x = x) ∨ (∀ x y z t : Q i, x * y = z * t)) :
    bundled S ∈ bandNullJoinVariety.{u} := by
  rw [bandNullJoinVariety_def, ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    mem_modelsFinEquations_iff]
  intro e he
  have hband : Derives ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ {aiBandEq}) e.2.1 e.2.2 :=
    (derives_fin_iff_forall_modelsFinEquations_zero.{u}).mpr fun A hA ↦
      mem_finEquationalTheory_iff.mp he A (Or.inl hA)
  have hnull : Derives ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ {aiNullEq}) e.2.1 e.2.2 :=
    (derives_fin_iff_forall_modelsFinEquations_zero.{u}).mpr fun A hA ↦
      mem_finEquationalTheory_iff.mp he A (Or.inr hA)
  have hQi : ∀ i, SatisfiesEquation (Q i) e.2.1 e.2.2 := fun i ↦ by
    rcases hQ i with hb | hn
    · refine hband.sound ?_
      rintro d (ha | rfl)
      · exact satisfies_aiAxioms d (Finset.mem_coe.mp ha)
      · exact satisfies_aiBandEq_iff.mpr hb
    · refine hnull.sound ?_
      rintro d (ha | rfl)
      · exact satisfies_aiAxioms d (Finset.mem_coe.mp ha)
      · exact satisfies_aiNullEq_iff.mpr hn
  have hinj : Function.Injective (Hom.pi q) := fun a₁ a₂ h ↦ by
    by_contra hne
    obtain ⟨i, hi⟩ := hsep a₁ a₂ hne
    exact hi (congrFun h i)
  have hpi : e ∈ finEqTheory addIdempSemiring (∀ i, Q i) :=
    mem_finEqTheory_iff.mpr (SatisfiesEquation.pi hQi)
  exact mem_finEqTheory_iff.mp (finEqTheory_subset_of_injective (Hom.pi q) hinj hpi)

end BandNullVarieties

end AddIdempSemiring

/-! ### Wang–Shao Periodic Semiring Varieties and Periodicity Reduction -/

namespace ConstFreeSemiring

section WangShaoVariety

/-- Finitary power periodicity equation `x^n ≈ x` (for `n ≥ 1`), encoded via
`powSuccTerm (.var 0) (n - 1)`. -/
def wangShaoPowEq (n : ℕ) : addIdempSemiring.FinEquation :=
  ⟨1, AddIdempSemiring.powSuccTerm (.var 0) (n - 1), .var 0⟩

/-- Definitional equality for `wangShaoPowEq`. -/
theorem wangShaoPowEq_def (n : ℕ) :
    wangShaoPowEq n = ⟨1, AddIdempSemiring.powSuccTerm (.var 0) (n - 1), .var 0⟩ := (rfl)

/-- A compatible structure satisfies `wangShaoPowEq n` iff `powSucc x (n - 1) = x` identically. -/
theorem satisfies_wangShaoPowEq_iff {S : Type*} [Add S] [Mul S] [addIdempSemiring.Structure S]
    [AddIdempSemiring.CompatibleAddIdempSemiring S] (n : ℕ) :
    SatisfiesEquation S (wangShaoPowEq n).2.1 (wangShaoPowEq n).2.2 ↔
      ∀ x : S, AddIdempSemiring.powSucc x (n - 1) = x := by
  rw [wangShaoPowEq_def]
  constructor
  · intro h x
    simpa using h (fun _ ↦ x)
  · intro h v
    simpa using h (v 0)

/-- Finitary Wang–Shao absorption equation `x + (2^n - 2)(xyx) ≈ x`, encoded using
`posMulTerm (x * y * x) (2 ^ n - 3)` (which has `(2 ^ n - 3) + 1 = 2 ^ n - 2` summands for
`n ≥ 2`). -/
def wangShaoAbsorbEq (n : ℕ) : addIdempSemiring.FinEquation :=
  ⟨2, AddIdempSemiring.addTerm (.var 0)
    (posMulTerm (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0))
      (2 ^ n - 3)), .var 0⟩

/-- Definitional equality for `wangShaoAbsorbEq`. -/
theorem wangShaoAbsorbEq_def (n : ℕ) :
    wangShaoAbsorbEq n =
      ⟨2, AddIdempSemiring.addTerm (.var 0)
        (posMulTerm
          (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0))
          (2 ^ n - 3)), .var 0⟩ := (rfl)

/-- A compatible structure satisfies `wangShaoAbsorbEq n` iff
`x + posMul (x * y * x) (2 ^ n - 3) = x` for all `x, y`. -/
theorem satisfies_wangShaoAbsorbEq_iff {S : Type*} [Add S] [Mul S] [addIdempSemiring.Structure S]
    [AddIdempSemiring.CompatibleAddIdempSemiring S] (n : ℕ) :
    SatisfiesEquation S (wangShaoAbsorbEq n).2.1 (wangShaoAbsorbEq n).2.2 ↔
      ∀ x y : S, x + posMul (x * y * x) (2 ^ n - 3) = x := by
  rw [wangShaoAbsorbEq_def]
  constructor
  · intro h x y
    simpa using h ![x, y]
  · intro h v
    simpa using h (v 0) (v 1)

/-- The Wang–Shao equational variety of constant-free semirings defined by `srAxioms`,
`wangShaoPowEq n`, and `wangShaoAbsorbEq n` (corresponding to `x^n ≈ x` and
`x + (2^n - 2)(xyx) ≈ x` for `n ≥ 2`; for `n < 2`, `ℕ` subtraction degenerates). -/
def wangShaoVariety (n : ℕ) : Set (Bundled.{u} addIdempSemiring.Structure) :=
  modelsFinEquations ((srAxioms : Set addIdempSemiring.FinEquation) ∪
    {wangShaoPowEq n, wangShaoAbsorbEq n})

/-- Definitional equality for `wangShaoVariety`. -/
theorem wangShaoVariety_def (n : ℕ) :
    wangShaoVariety.{u} n =
      modelsFinEquations ((srAxioms : Set addIdempSemiring.FinEquation) ∪
        {wangShaoPowEq n, wangShaoAbsorbEq n}) := (rfl)

/-- `wangShaoVariety n` is an equational variety. -/
theorem isEquationalVariety_wangShaoVariety (n : ℕ) :
    IsEquationalVariety (wangShaoVariety.{u} n) :=
  isEquationalVariety_modelsFinEquations _

/-- `wangShaoVariety n` is finitely based. -/
theorem isFinitelyBasedClass_wangShaoVariety (n : ℕ) :
    IsFinitelyBasedClass (wangShaoVariety.{u} n) :=
  ⟨_, srAxioms.finite_toSet.union ((Set.finite_singleton _).insert _), wangShaoVariety_def n⟩

/-- Every member of `wangShaoVariety n` belongs to `srSemiringClass`. -/
theorem wangShaoVariety_subset_srSemiringClass (n : ℕ) :
    wangShaoVariety.{u} n ⊆ srSemiringClass.{u} := by
  rw [wangShaoVariety_def, srSemiringClass_def]
  exact modelsFinEquations_anti Set.subset_union_left

/-- Membership characterization for `wangShaoVariety n`. -/
theorem mem_wangShaoVariety_iff {n : ℕ} {A : Bundled.{u} addIdempSemiring.Structure} :
    A ∈ wangShaoVariety.{u} n ↔
      A ∈ srSemiringClass.{u} ∧
        SatisfiesEquation A (wangShaoPowEq n).2.1 (wangShaoPowEq n).2.2 ∧
        SatisfiesEquation A (wangShaoAbsorbEq n).2.1 (wangShaoAbsorbEq n).2.2 := by
  rw [wangShaoVariety_def, srSemiringClass_def, mem_modelsFinEquations_iff,
    mem_modelsFinEquations_iff]
  constructor
  · intro h
    exact ⟨fun e he ↦ h e (Or.inl he),
      h (wangShaoPowEq n) (Or.inr (Or.inl rfl)),
      h (wangShaoAbsorbEq n) (Or.inr (Or.inr rfl))⟩
  · rintro ⟨h1, h2, h3⟩ e (he | rfl | rfl)
    · exact h1 e he
    · exact h2
    · exact h3

/-- A bundled `ConstFreeSemiring S` lies in `wangShaoVariety n` iff it satisfies
`powSucc x (n - 1) = x` and `x + posMul (x * y * x) (2 ^ n - 3) = x` (expressing `x^n = x` and
`x + (2^n - 2)(xyx) = x` for `n ≥ 2`; for `n < 2`, `ℕ` subtraction degenerates). -/
theorem bundled_mem_wangShaoVariety_iff {S : Type u} [ConstFreeSemiring S] {n : ℕ} :
    srBundled S ∈ wangShaoVariety.{u} n ↔
      (∀ x : S, AddIdempSemiring.powSucc x (n - 1) = x) ∧
        (∀ x y : S, x + posMul (x * y * x) (2 ^ n - 3) = x) := by
  rw [mem_wangShaoVariety_iff, and_iff_right (srBundled_mem_srSemiringClass S), srBundled_def,
    ← satisfies_wangShaoPowEq_iff (S := S), ← satisfies_wangShaoAbsorbEq_iff (S := S)]

/-- If `srBundled S ∈ wangShaoVariety n`, then `srVariety S ⊆ wangShaoVariety n`. -/
theorem variety_subset_wangShaoVariety_of_mem {S : Type u} [ConstFreeSemiring S] {n : ℕ}
    (hmem : srBundled S ∈ wangShaoVariety.{u} n) :
    srVariety S ⊆ wangShaoVariety.{u} n := by
  rw [srVariety_def, wangShaoVariety_def]
  exact classHSP_subset_modelsFinEquations (Set.singleton_subset_iff.mpr hmem)

end WangShaoVariety

/-! ### Wang–Shao State Recurrence and Periodicity Reduction -/

section WangShaoPeriodicity

/-- Addition of positive multiples in any additive semigroup:
`posMul x p + posMul x q = posMul x (p + q + 1)`. -/
theorem posMul_add {S : Type*} [AddSemigroup S] (x : S) (p q : ℕ) :
    posMul x p + posMul x q = posMul x (p + q + 1) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [posMul_succ, ← add_assoc, ih]
    rfl

/-- One step of the Wang–Shao state recurrence `(P, C) ↦ (P * a, (C + C) + (a + a))`. -/
def wangShaoStateStep {S : Type*} [Add S] [Mul S] (a : S) (st : S × S) : S × S :=
  (st.1 * a, (st.2 + st.2) + (a + a))

/-- Definitional equality for `wangShaoStateStep`. -/
theorem wangShaoStateStep_def {S : Type*} [Add S] [Mul S] (a : S) :
    wangShaoStateStep a = fun st ↦ (st.1 * a, (st.2 + st.2) + (a + a)) := (rfl)

/-- Evaluation of `wangShaoStateStep`. -/
@[simp, grind =]
theorem wangShaoStateStep_apply {S : Type*} [Add S] [Mul S] (a : S) (st : S × S) :
    wangShaoStateStep a st = (st.1 * a, (st.2 + st.2) + (a + a)) := (rfl)

/-- Wang–Shao state sequence `k ↦ (a^(k + 2), (2^(k + 2) - 2) • a)` starting at `(a * a, a + a)`
for index `k = 0` (`n = k + 2`). -/
def wangShaoState {S : Type*} [Add S] [Mul S] (a : S) : ℕ → S × S
  | 0 => (a * a, a + a)
  | k + 1 => wangShaoStateStep a (wangShaoState a k)

/-- Definitional equality for `wangShaoState`. -/
theorem wangShaoState_def {S : Type*} [Add S] [Mul S] (a : S) :
    wangShaoState a = fun k ↦ match k with
      | 0 => (a * a, a + a)
      | k + 1 => wangShaoStateStep a (wangShaoState a k) := by
  ext (_ | _) <;> rfl

/-- Base case `k = 0` (`n = 2`) of `wangShaoState`. -/
@[simp, grind =]
theorem wangShaoState_zero {S : Type*} [Add S] [Mul S] (a : S) :
    wangShaoState a 0 = (a * a, a + a) := (rfl)

/-- Step case `k + 1` of `wangShaoState`. -/
@[simp, grind =]
theorem wangShaoState_succ {S : Type*} [Add S] [Mul S] (a : S) (k : ℕ) :
    wangShaoState a (k + 1) = wangShaoStateStep a (wangShaoState a k) := (rfl)

/-- The first coordinate of `wangShaoState a k` is `powSucc a (k + 1)` (representing `a^(k + 2)`).
-/
theorem wangShaoState_fst {S : Type*} [Add S] [Mul S] (a : S) (k : ℕ) :
    (wangShaoState a k).1 = AddIdempSemiring.powSucc a (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wangShaoState_succ, wangShaoStateStep_apply, ih]
    rfl

/-- The second coordinate of `wangShaoState a k` is `posMul a (2 ^ (k + 2) - 3)` (representing
`(2^(k + 2) - 2) • a`). -/
theorem wangShaoState_snd {S : Type*} [AddSemigroup S] [Mul S] (a : S) (k : ℕ) :
    (wangShaoState a k).2 = posMul a (2 ^ (k + 2) - 3) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wangShaoState_succ, wangShaoStateStep_apply]
    dsimp only
    rw [ih, posMul_add]
    have h2 : a + a = posMul a 1 := rfl
    rw [h2, posMul_add]
    congr 1
    have h4 : 4 ≤ 2 ^ (k + 2) :=
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) * 2 := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.pow_succ]
    rw [hpow]
    omega

/-- Eventual periodicity of `wangShaoState`: if `wangShaoState a (m + d) = wangShaoState a m`,
then `wangShaoState a (m + d + r) = wangShaoState a (m + r)` for all `r : ℕ`. -/
theorem wangShaoState_periodic {S : Type*} [Add S] [Mul S] {a : S} {m d : ℕ}
    (hrep : wangShaoState a (m + d) = wangShaoState a m) (r : ℕ) :
    wangShaoState a (m + d + r) = wangShaoState a (m + r) := by
  induction r with
  | zero => exact hrep
  | succ r ih =>
    rw [← Nat.add_assoc, wangShaoState_succ, ih, ← wangShaoState_succ, Nat.add_assoc]

/-- If `d > 0` and the Wang–Shao state repeats uniformly across `S` at `(m, m + d)`, then every
index `k : ℕ` reduces to an index `k' < m + d` with identical Wang–Shao states for all `a : S`. -/
theorem exists_wangShaoState_lt_of_repeat {S : Type*} [Add S] [Mul S] {m d : ℕ} (hd : 0 < d)
    (hrep : ∀ a : S, wangShaoState a (m + d) = wangShaoState a m) (k : ℕ) :
    ∃ k' < m + d, ∀ a : S, wangShaoState a k = wangShaoState a k' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < m + d
    · exact ⟨k, hk, fun _ ↦ rfl⟩
    · have hlt : m + (k - (m + d)) < k := by omega
      obtain ⟨k', hk', hEq⟩ := ih (m + (k - (m + d))) hlt
      refine ⟨k', hk', fun a ↦ ?_⟩
      have hdecomp : k = m + d + (k - (m + d)) := by omega
      rw [hdecomp, wangShaoState_periodic (hrep a), hEq a]

/-- **Wang–Shao Periodicity Reduction**: if `d > 0` and the Wang–Shao state sequence repeats
uniformly across a `ConstFreeSemiring S` at `(m, m + d)`, then whenever `srBundled S` lies in
`wangShaoVariety n` for some `n ≥ 2`, it already lies in `wangShaoVariety n'` for some `n'` with
`2 ≤ n' ∧ n' < m + d + 2`. -/
theorem exists_wangShao_le_of_state_repeat {S : Type u} [ConstFreeSemiring S] {m d : ℕ}
    (hd : 0 < d) (hrep : ∀ a : S, wangShaoState a (m + d) = wangShaoState a m)
    {n : ℕ} (hn : 2 ≤ n) (hmem : srBundled S ∈ wangShaoVariety.{u} n) :
    ∃ n', 2 ≤ n' ∧ n' < m + d + 2 ∧ srBundled S ∈ wangShaoVariety.{u} n' := by
  obtain ⟨hpow, habsorb⟩ := bundled_mem_wangShaoVariety_iff.mp hmem
  obtain ⟨k', hk', hEq⟩ := exists_wangShaoState_lt_of_repeat hd hrep (n - 2)
  refine ⟨k' + 2, by omega, by omega, bundled_mem_wangShaoVariety_iff.mpr ⟨?_, ?_⟩⟩
  · intro x
    have h1 := congrArg Prod.fst (hEq x)
    rw [wangShaoState_fst, wangShaoState_fst] at h1
    have hsub1 : n - 2 + 1 = n - 1 := by omega
    rw [hsub1] at h1
    exact h1.symm.trans (hpow x)
  · intro x y
    have h2 := congrArg Prod.snd (hEq (x * y * x))
    rw [wangShaoState_snd, wangShaoState_snd] at h2
    have hsub2 : n - 2 + 2 = n := by omega
    rw [hsub2] at h2
    rw [← h2]
    exact habsorb x y

end WangShaoPeriodicity

end ConstFreeSemiring

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

@[instance_reducible]
private def boolBandAiInst : AddIdempSemiring Bool where
  add := (· || ·)
  mul := (· && ·)
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_self a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

@[instance_reducible]
private def boolNullAiInst : AddIdempSemiring Bool where
  add := (· || ·)
  mul _ _ := true
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_self a := by cases a <;> rfl
  mul_assoc _ _ _ := rfl
  left_distrib _ _ _ := rfl
  right_distrib _ _ _ := rfl

@[instance_reducible]
private def boolTopBandAiInst : AddIdempSemiring Bool where
  add := (· || ·)
  mul := (· || ·)
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_self a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

@[instance_reducible]
private def boolXorSemiringInst : ConstFreeSemiring Bool where
  add := xor
  mul := (· && ·)
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

private lemma powSucc_bool_and (x : Bool) (k : ℕ) :
    @AddIdempSemiring.powSucc Bool boolXorSemiringInst.toMul x k = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (@AddIdempSemiring.powSucc Bool boolXorSemiringInst.toMul x k && x) = x
    rw [ih]
    cases x <;> rfl

private lemma posMul_bool_xor_odd (x : Bool) (m : ℕ) :
    @ConstFreeSemiring.posMul Bool boolXorSemiringInst.toAdd x (2 * m + 1) = false := by
  induction m with
  | zero =>
    change xor x x = false
    cases x <;> rfl
  | succ m ih =>
    have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hstep]
    change xor (xor (@ConstFreeSemiring.posMul Bool boolXorSemiringInst.toAdd x (2 * m + 1)) x) x
      = false
    rw [ih]
    cases x <;> rfl

namespace AddIdempSemiring

/-- Positive/separation witness: there exists a nontrivial `AddIdempSemiring` in universe `u`
belonging to `aiBandVariety` (hence to `bandNullJoinVariety`) but not to `aiNullVariety`. -/
theorem exists_nontrivial_mem_aiBandVariety_not_aiNullVariety :
    ∃ (S : Type u) (_ : AddIdempSemiring S),
      Nontrivial S ∧
        bundled S ∈ aiBandVariety.{u} ∧
        bundled S ∈ bandNullJoinVariety.{u} ∧
        bundled S ∉ aiNullVariety.{u} := by
  let inst : AddIdempSemiring (ULift.{u} Bool) := @AddIdempSemiring.instULift Bool boolBandAiInst
  refine ⟨ULift.{u} Bool, inst, ⟨⟨ULift.up false, ULift.up true, by simp⟩⟩, ?_, ?_, ?_⟩
  · refine (@bundled_mem_aiBandVariety_iff (ULift.{u} Bool) inst).mpr fun x ↦ ?_
    rcases x with ⟨_ | _⟩ <;> rfl
  · exact aiBandVariety_subset_bandNullJoinVariety
      ((@bundled_mem_aiBandVariety_iff (ULift.{u} Bool) inst).mpr fun x ↦ by
        rcases x with ⟨_ | _⟩ <;> rfl)
  · intro hnull
    have h := (@bundled_mem_aiNullVariety_iff (ULift.{u} Bool) inst).mp hnull
      (ULift.up false) (ULift.up false) (ULift.up true) (ULift.up true)
    have h' : false = true := congrArg ULift.down h
    cases h'

/-- Positive/separation witness: there exists a nontrivial `AddIdempSemiring` in universe `u`
belonging to `aiNullVariety` (hence to `bandNullJoinVariety`) but not to `aiBandVariety`. -/
theorem exists_nontrivial_mem_aiNullVariety_not_aiBandVariety :
    ∃ (S : Type u) (_ : AddIdempSemiring S),
      Nontrivial S ∧
        bundled S ∈ aiNullVariety.{u} ∧
        bundled S ∈ bandNullJoinVariety.{u} ∧
        bundled S ∉ aiBandVariety.{u} := by
  let inst : AddIdempSemiring (ULift.{u} Bool) := @AddIdempSemiring.instULift Bool boolNullAiInst
  refine ⟨ULift.{u} Bool, inst, ⟨⟨ULift.up false, ULift.up true, by simp⟩⟩, ?_, ?_, ?_⟩
  · exact (@bundled_mem_aiNullVariety_iff (ULift.{u} Bool) inst).mpr fun _ _ _ _ ↦ rfl
  · exact aiNullVariety_subset_bandNullJoinVariety
      ((@bundled_mem_aiNullVariety_iff (ULift.{u} Bool) inst).mpr fun _ _ _ _ ↦ rfl)
  · intro hband
    have h := (@bundled_mem_aiBandVariety_iff (ULift.{u} Bool) inst).mp hband (ULift.up false)
    have h' : true = false := congrArg ULift.down h
    cases h'

end AddIdempSemiring

namespace ConstFreeSemiring

/-- Positive/separation witness: for every `n ≥ 2`, there exists a nontrivial `ConstFreeSemiring`
in universe `u` belonging to `wangShaoVariety n` and lying outside `aiSemiringClass`. -/
theorem exists_nontrivial_mem_wangShaoVariety {n : ℕ} (hn : 2 ≤ n) :
    ∃ (S : Type u) (_ : ConstFreeSemiring S),
      Nontrivial S ∧
        srBundled S ∈ wangShaoVariety.{u} n ∧
        srBundled S ∉ aiSemiringClass.{u} := by
  let inst : ConstFreeSemiring (ULift.{u} Bool) :=
    @ConstFreeSemiring.instULift Bool boolXorSemiringInst
  refine ⟨ULift.{u} Bool, inst, ⟨⟨ULift.up false, ULift.up true, by simp⟩⟩, ?_, ?_⟩
  · refine (@bundled_mem_wangShaoVariety_iff (ULift.{u} Bool) inst n).mpr ⟨?_, ?_⟩
    · intro x
      rcases x with ⟨b⟩
      have hpow := powSucc_bool_and b (n - 1)
      have hup : ∀ k, @AddIdempSemiring.powSucc (ULift.{u} Bool) inst.toMul (ULift.up b) k =
          ULift.up (@AddIdempSemiring.powSucc Bool boolXorSemiringInst.toMul b k) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change @AddIdempSemiring.powSucc (ULift.{u} Bool) inst.toMul (ULift.up b) k *
            ULift.up b = _
          rw [ih]; rfl
      rw [hup, hpow]
    · intro x y
      rcases x with ⟨a⟩
      rcases y with ⟨b⟩
      have heven : 2 ^ n - 3 = 2 * (2 ^ (n - 1) - 2) + 1 := by
        have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
          rw [← Nat.pow_succ, show (n - 1).succ = n by omega]
        have h2 : 2 ≤ 2 ^ (n - 1) :=
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hup : ∀ (z : Bool) (k : ℕ),
          @posMul (ULift.{u} Bool) inst.toAdd (ULift.up z) k =
            ULift.up (@posMul Bool boolXorSemiringInst.toAdd z k) := by
        intro z k
        induction k with
        | zero => rfl
        | succ k ih =>
          change @posMul (ULift.{u} Bool) inst.toAdd (ULift.up z) k + ULift.up z = _
          rw [ih]; rfl
      have hmul : @HMul.hMul (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool)
          (@instHMul _ inst.toMul)
          (@HMul.hMul (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool)
            (@instHMul _ inst.toMul) (ULift.up a) (ULift.up b))
          (ULift.up a) = ULift.up ((a && b) && a) := rfl
      rw [hmul, hup, heven, posMul_bool_xor_odd]
      change ULift.up (xor a false) = ULift.up a
      cases a <;> rfl
  · intro hai
    have hsat := mem_modelsFinEquations_iff.mp (aiSemiringClass_def ▸ hai) _
      (Finset.mem_coe.mpr (AddIdempSemiring.mem_aiAxioms_of_axiom .addIdemp))
    rw [srBundled_def] at hsat
    have h1 := hsat (fun _ ↦ ULift.up true)
    have h' : false = true := congrArg ULift.down h1
    cases h'

/-- Negative witness: for every `n : ℕ`, there exists a nontrivial `ConstFreeSemiring` in
universe `u` lying outside `wangShaoVariety n`. -/
theorem exists_nontrivial_not_mem_wangShaoVariety (n : ℕ) :
    ∃ (S : Type u) (_ : ConstFreeSemiring S),
      Nontrivial S ∧ srBundled S ∉ wangShaoVariety.{u} n := by
  let aiInst : AddIdempSemiring (ULift.{u} Bool) :=
    @AddIdempSemiring.instULift Bool boolTopBandAiInst
  let inst : ConstFreeSemiring (ULift.{u} Bool) :=
    @AddIdempSemiring.toConstFreeSemiring (ULift.{u} Bool) aiInst
  refine ⟨ULift.{u} Bool, inst, ⟨⟨ULift.up false, ULift.up true, by simp⟩⟩, ?_⟩
  intro hmem
  have habs := ((@bundled_mem_wangShaoVariety_iff (ULift.{u} Bool) inst n).mp hmem).2
    (ULift.up false) (ULift.up true)
  have hpos : ∀ k, @posMul (ULift.{u} Bool) inst.toAdd (ULift.up true) k = ULift.up true := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change @posMul (ULift.{u} Bool) inst.toAdd (ULift.up true) k + ULift.up true = ULift.up true
      rw [ih]; rfl
  have hmul : @HMul.hMul (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool)
      (@instHMul _ inst.toMul)
      (@HMul.hMul (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool)
        (@instHMul _ inst.toMul) (ULift.up false) (ULift.up true))
      (ULift.up false) = ULift.up true := rfl
  rw [hmul, hpos] at habs
  have h' : true = false := congrArg ULift.down habs
  cases h'

end ConstFreeSemiring

end Witnesses
