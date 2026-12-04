module

public import PaperLib.Order.WellQuasiOrder.Higman
public import PaperLib.SetTheory.Descriptive.BetterQuasiOrder
public import PaperLib.SetTheory.Descriptive.SubwordQuasiOrder
public import PaperLib.SetTheory.Descriptive.UniversalProjective
public import Mathlib.Logic.Equiv.Finset
public import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Shift Reductions, Continuous Coding on $[\omega]^\infty$, and BBR Complexity

This module develops under standard Lean axioms descriptive set theory infrastructure for
shift-graph
homomorphisms,
continuous maps on `Descriptive.InfSubNat`, scattered sublist embeddings, and the
$\boldsymbol{\Pi}^1_2$ complexity and witnesses of better-binary-relations:
1. Element deletion `Descriptive.InfSubNat.eraseEnum` removing the `m`-th element from
   `X : InfSubNat`, its enumeration formulas, initial segments, and shift commutation
   `Descriptive.InfSubNat.shiftMap_iterate_eraseEnum`.
2. Functional graph liftings from `Descriptive.funDigraph` to `Descriptive.funGraph`, shift-iterate
   acyclicity, and Borel chromatic obstructions from `Descriptive.shiftGraphInf`.
3. Scattered sublist index-embedding characterization
   `Descriptive.list_sublist_iff_exists_strictMono_fin` bridging `List.Sublist` to
   `Order.DominatedSubword`.
4. Continuous map coding `Descriptive.IsContinuousNatMapCode`, `Descriptive.evalNatMapCode`, and
   `Descriptive.codeOfContinuousNatMap` on `InfSubNat → ℕ`, together with an unconditional proof
   that the better-binary-relations `Descriptive.bbrSet` form a $\boldsymbol{\Pi}^1_2$ subset of
   the compact Polish space `{P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}`.
5. under standard Lean axioms Pouzet containment on `Descriptive.bbrSet`
   (`Descriptive.exists_isBetterQuasiOrder_of_mem_bbrSet`) and concrete non-vacuity and sharpness
   witnesses (`Descriptive.reflLeNatRel`, `Descriptive.reflGeNatRel`,
   `Descriptive.not_isBetterQuasiOrder_dominatedSubword_le_int`, `Descriptive.reflNonTransBBR`).

## Main declarations

- `Descriptive.InfSubNat.eraseEnum`, `Descriptive.InfSubNat.eraseEnum_mem_infSubCube`,
  `Descriptive.InfSubNat.enum_eraseEnum_lt`, `Descriptive.InfSubNat.enum_eraseEnum_ge`,
  `Descriptive.InfSubNat.initialFinset_eraseEnum`,
  `Descriptive.InfSubNat.eraseEnum_mem_infSubCylinder_initialFinset`,
  `Descriptive.InfSubNat.shiftMap_iterate_eraseEnum`: element deletion on `InfSubNat`.
- `Descriptive.RelDigraph.IsHom.funGraph_of_funDigraph`,
  `Descriptive.RelDigraph.HasContinuousHom.funGraph_of_funDigraph`,
  `Descriptive.RelDigraph.HasBorelHom.funGraph_of_funDigraph`,
  `Descriptive.iterate_shiftMap_ne_self`,
  `Descriptive.not_isColoring_shiftGraphInf_of_subsingleton`,
  `Descriptive.not_borelChromaticNumber_lt_aleph0_of_hasBorelHom_shiftGraphInf`:
  functional graph homomorphism liftings and shift chromatic obstructions.
- `Descriptive.list_sublist_iff_exists_strictMono_fin`: scattered sublist embedding
  characterization.
- `Descriptive.IsContinuousNatMapCode`,
  `Descriptive.isContinuousNatMapCode_const_one`,
  `Descriptive.not_isContinuousNatMapCode_const_zero`,
  `Descriptive.isProjectivePi_one_setOf_isContinuousNatMapCode`,
  `Descriptive.evalNatMapCode`, `Descriptive.codeOfContinuousNatMap`, `Descriptive.bbrSet`,
  `Descriptive.isClosed_setOf_refl_bool`, `Descriptive.instCompactSpaceReflNatRel`,
  `Descriptive.instPolishSpaceReflNatRel`, `Descriptive.isProjectivePi_two_bbrSet`:
  continuous coding on `InfSubNat → ℕ` and $\boldsymbol{\Pi}^1_2$ complexity of BBRs.
- `Descriptive.exists_isBetterQuasiOrder_of_mem_bbrSet`,
  `Descriptive.reflLeNatRel`, `Descriptive.reflGeNatRel`,
  `Descriptive.not_isBetterQuasiOrder_dominatedSubword_le_int`,
  `Descriptive.reflNonTransBBR`:
  under standard Lean axioms Pouzet containment on `bbrSet` and concrete non-vacuity and sharpness
  witnesses.
-/

@[expose] public section

namespace Descriptive

-- ### 1. Element Deletion `InfSubNat.eraseEnum`

section EraseEnum

namespace InfSubNat

/-- Delete the `m`-th element `X.enum m` from an infinite subset `X : InfSubNat`. -/
noncomputable def eraseEnum (X : InfSubNat) (m : ℕ) : InfSubNat :=
  ⟨(X : Set ℕ) \ {X.enum m}, X.infinite.sdiff (Set.finite_singleton (X.enum m))⟩

lemma eraseEnum_def (X : InfSubNat) (m : ℕ) :
    X.eraseEnum m =
      ⟨(X : Set ℕ) \ {X.enum m}, X.infinite.sdiff (Set.finite_singleton (X.enum m))⟩ :=
  rfl

@[simp, grind =]
lemma coe_eraseEnum (X : InfSubNat) (m : ℕ) :
    (X.eraseEnum m : Set ℕ) = (↑X : Set ℕ) \ {X.enum m} :=
  rfl

@[simp, grind =]
lemma mem_eraseEnum_iff {X : InfSubNat} {m n : ℕ} :
    n ∈ X.eraseEnum m ↔ n ∈ X ∧ n ≠ X.enum m :=
  Iff.rfl

/-- Deleting an element from `X` produces an element of the Ramsey cube `infSubCube X`. -/
theorem eraseEnum_mem_infSubCube (X : InfSubNat) (m : ℕ) : X.eraseEnum m ∈ infSubCube X :=
  mem_infSubCube_iff.mpr Set.sdiff_subset

private lemma enum_eraseEnum_eq (X : InfSubNat) (m i : ℕ) :
    (X.eraseEnum m).enum i = if i < m then X.enum i else X.enum (i + 1) := by
  let f : ℕ → ℕ := fun j ↦ if j < m then X.enum j else X.enum (j + 1)
  have hf : StrictMono f := by
    intro a b hab
    dsimp only [f]
    split_ifs with ha hb hb
    · exact X.enum_lt_enum.mpr hab
    · exact X.enum_lt_enum.mpr (hab.trans (Nat.lt_succ_self b))
    · omega
    · exact X.enum_lt_enum.mpr (Nat.add_lt_add_right hab 1)
  have hrange : (X.eraseEnum m : Set ℕ) = Set.range f := by
    ext n
    simp only [SetLike.mem_coe, mem_eraseEnum_iff, Set.mem_range]
    constructor
    · rintro ⟨hnX, hne⟩
      obtain ⟨k, rfl⟩ := X.mem_iff_exists_enum_eq.mp hnX
      have hkm : k ≠ m := fun hEq ↦ hne (congrArg X.enum hEq)
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · exact ⟨k, ite_eq_left hlt⟩
      · refine ⟨k - 1, ?_⟩
        dsimp only [f]
        rw [ite_eq_right (by omega), show k - 1 + 1 = k by omega]
    · rintro ⟨j, rfl⟩
      dsimp only [f]
      split_ifs with hj
      · exact ⟨X.enum_mem j, fun hEq ↦ hj.ne (X.enum_injective hEq)⟩
      · exact ⟨X.enum_mem (j + 1), fun hEq ↦ by
          have := X.enum_injective hEq
          omega⟩
  have heq : X.eraseEnum m = ofStrictMono f hf := SetLike.ext' (by simpa using hrange)
  exact congrFun (heq ▸ enum_ofStrictMono f hf) i

/-- Below `m`, `(X.eraseEnum m).enum` agrees with `X.enum`. -/
theorem enum_eraseEnum_lt (X : InfSubNat) {m i : ℕ} (hi : i < m) :
    (X.eraseEnum m).enum i = X.enum i := by
  rw [enum_eraseEnum_eq, ite_eq_left hi]

/-- At or above `m`, `(X.eraseEnum m).enum` shifts `X.enum` by one index. -/
theorem enum_eraseEnum_ge (X : InfSubNat) {m i : ℕ} (hm : m ≤ i) :
    (X.eraseEnum m).enum i = X.enum (i + 1) := by
  rw [enum_eraseEnum_eq, ite_eq_right (not_lt.mpr hm)]

/-- Deleting the `m`-th element preserves the first `m` elements `initialFinset m`. -/
theorem initialFinset_eraseEnum (X : InfSubNat) (m : ℕ) :
    (X.eraseEnum m).initialFinset m = X.initialFinset m := by
  apply Finset.coe_injective
  rw [coe_initialFinset, coe_initialFinset]
  ext n
  simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨i, hi, (X.enum_eraseEnum_lt hi).symm.trans hEq⟩,
    fun ⟨i, hi, hEq⟩ ↦ ⟨i, hi, (X.enum_eraseEnum_lt hi).trans hEq⟩⟩

/-- `X.eraseEnum m` lies in the basic cylinder `infSubCylinder (X.initialFinset m)`. -/
theorem eraseEnum_mem_infSubCylinder_initialFinset (X : InfSubNat) (m : ℕ) :
    X.eraseEnum m ∈ infSubCylinder (X.initialFinset m) := by
  rw [mem_infSubCylinder_iff, ← initialFinset_eraseEnum X m]
  exact (X.eraseEnum m).isNatInitialSegment_initialFinset m

/-- Iterating `shiftMap` `m` times after deleting the `m`-th element equals iterating `shiftMap`
`m + 1` times on `X`. -/
theorem shiftMap_iterate_eraseEnum (X : InfSubNat) (m : ℕ) :
    (shiftMap^[m]) (X.eraseEnum m) = (shiftMap^[m + 1]) X := by
  apply ext_enum
  intro i
  rw [enum_iterate_shiftMap, enum_iterate_shiftMap, enum_eraseEnum_ge X (Nat.le_add_right m i),
    Nat.add_right_comm]

end InfSubNat

end EraseEnum

-- ### 2. Functional Graph Liftings & Shift Acyclicity

section FunctionalGraphLiftings

open Cardinal

/-- Any directed homomorphism between functional digraphs `funDigraph f → funDigraph f'` is also a
homomorphism between the symmetric functional graphs `funGraph f → funGraph f'`. -/
theorem RelDigraph.IsHom.funGraph_of_funDigraph {X X' : Type*} {f : X → X} {f' : X' → X'}
    {h : X → X'} (hh : (funDigraph f).IsHom (funDigraph f') h) :
    (funGraph f).IsHom (funGraph f') h := by
  rw [RelDigraph.isHom_iff] at hh ⊢
  intro x y hadj
  rw [adj_funGraph_iff] at hadj ⊢
  rcases hadj with ⟨hne, hfx | hfy⟩
  · obtain ⟨hhne, hhfx⟩ := hh ⟨hne, hfx⟩
    exact ⟨hhne, Or.inl hhfx⟩
  · obtain ⟨hhne, hhfy⟩ := hh ⟨hne.symm, hfy⟩
    exact ⟨hhne.symm, Or.inr hhfy⟩

/-- Any continuous homomorphism between functional digraphs lifts to a continuous homomorphism
between the corresponding symmetric functional graphs. -/
theorem RelDigraph.HasContinuousHom.funGraph_of_funDigraph {X X' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] {f : X → X} {f' : X' → X'}
    (h : (funDigraph f).HasContinuousHom (funDigraph f')) :
    (funGraph f).HasContinuousHom (funGraph f') := by
  obtain ⟨φ, hcont, hhom⟩ := h
  exact ⟨φ, hcont, hhom.funGraph_of_funDigraph⟩

/-- Any Borel homomorphism between functional digraphs lifts to a Borel homomorphism between the
corresponding symmetric functional graphs. -/
theorem RelDigraph.HasBorelHom.funGraph_of_funDigraph {X X' : Type*}
    [MeasurableSpace X] [MeasurableSpace X'] {f : X → X} {f' : X' → X'}
    (h : (funDigraph f).HasBorelHom (funDigraph f')) :
    (funGraph f).HasBorelHom (funGraph f') := by
  obtain ⟨φ, hmeas, hhom⟩ := h
  exact ⟨φ, hmeas, hhom.funGraph_of_funDigraph⟩

/-- Every positive iterate of `shiftMap` moves every `X : InfSubNat`. -/
theorem iterate_shiftMap_ne_self (X : InfSubNat) {k : ℕ} (hk : 0 < k) :
    (shiftMap^[k]) X ≠ X :=
  fun h ↦ hk.ne' ((iterate_shiftMap_eq_iff X (m := k) (n := 0)).mp h)

/-- No map into a subsingleton type is a proper coloring of `shiftGraphInf`. -/
theorem not_isColoring_shiftGraphInf_of_subsingleton {Y : Type*} [Subsingleton Y]
    (c : InfSubNat → Y) : ¬ shiftGraphInf.IsColoring c :=
  fun hc ↦ hc (adj_shiftGraphInf_iff (X := InfSubNat.univ)
    (Y := shiftMap InfSubNat.univ) |>.mpr (Or.inl rfl)) (Subsingleton.elim _ _)

/-- Any digraph `G` receiving a Borel homomorphism from `shiftGraphInf` has infinite Borel
chromatic number (`¬ G.borelChromaticNumber < ℵ₀`). -/
theorem not_borelChromaticNumber_lt_aleph0_of_hasBorelHom_shiftGraphInf {X : Type*}
    [MeasurableSpace X] {G : RelDigraph X} (h : shiftGraphInf.HasBorelHom G) :
    ¬ G.borelChromaticNumber < ℵ₀ := by
  rw [← borelChromaticNumber_shiftGraphInf]
  exact not_lt_of_ge (RelDigraph.borelChromaticNumber_le_of_hasBorelHom h)

end FunctionalGraphLiftings

-- ### 3. Sublist Combinatorics

section ListSublist

open scoped List

/-- A list `u` is a scattered sublist of `v` if and only if there exists a strictly monotone index
map `f : Fin u.length → Fin v.length` with `u.get i = v.get (f i)` for all `i`. -/
theorem list_sublist_iff_exists_strictMono_fin {α : Type*} {u v : List α} :
    u <+ v ↔
      ∃ f : Fin u.length → Fin v.length,
        StrictMono f ∧ ∀ i : Fin u.length, u.get i = v.get (f i) :=
  (Order.dominatedSubword_eq_iff_sublist (α := α) (u := u) (v := v)).symm.trans
    Order.dominatedSubword_iff_exists_strictMono

end ListSublist

-- ### 4. Continuous Map Coding & $\boldsymbol{\Pi}^1_2$ Complexity of Better-Binary-Relations

section ContinuousCodingAndBBRPi12

open Set TopologicalSpace

/-- A sequence `c : ℕ → ℕ` codes a continuous map `InfSubNat → ℕ` if every `X : InfSubNat` lies in
some cylinder `infSubCylinder s` assigned a nonzero value `c (Encodable.encode s) ≠ 0`, and
overlapping cylinders assigned nonzero values receive equal values. -/
def IsContinuousNatMapCode (c : ℕ → ℕ) : Prop :=
  (∀ X : InfSubNat, ∃ s : Finset ℕ, X ∈ infSubCylinder s ∧ c (Encodable.encode s) ≠ 0) ∧
    ∀ s₁ s₂ : Finset ℕ, (infSubCylinder s₁ ∩ infSubCylinder s₂).Nonempty →
      c (Encodable.encode s₁) ≠ 0 → c (Encodable.encode s₂) ≠ 0 →
        c (Encodable.encode s₁) = c (Encodable.encode s₂)

lemma isContinuousNatMapCode_def (c : ℕ → ℕ) :
    IsContinuousNatMapCode c =
      ((∀ X : InfSubNat, ∃ s : Finset ℕ, X ∈ infSubCylinder s ∧ c (Encodable.encode s) ≠ 0) ∧
        ∀ s₁ s₂ : Finset ℕ, (infSubCylinder s₁ ∩ infSubCylinder s₂).Nonempty →
          c (Encodable.encode s₁) ≠ 0 → c (Encodable.encode s₂) ≠ 0 →
            c (Encodable.encode s₁) = c (Encodable.encode s₂)) :=
  rfl

@[simp, grind =]
lemma isContinuousNatMapCode_iff {c : ℕ → ℕ} :
    IsContinuousNatMapCode c ↔
      (∀ X : InfSubNat, ∃ s : Finset ℕ, X ∈ infSubCylinder s ∧ c (Encodable.encode s) ≠ 0) ∧
        ∀ s₁ s₂ : Finset ℕ, (infSubCylinder s₁ ∩ infSubCylinder s₂).Nonempty →
          c (Encodable.encode s₁) ≠ 0 → c (Encodable.encode s₂) ≠ 0 →
            c (Encodable.encode s₁) = c (Encodable.encode s₂) :=
  Iff.rfl

/-- Positive non-vacuity witness: the constant code `fun _ ↦ 1` satisfies
`IsContinuousNatMapCode`. -/
lemma isContinuousNatMapCode_const_one : IsContinuousNatMapCode (fun _ : ℕ ↦ 1) :=
  ⟨fun X ↦ ⟨∅, by simp, one_ne_zero⟩, fun _ _ _ _ _ ↦ rfl⟩

/-- Negative non-tautology witness: the constant code `fun _ ↦ 0` fails
`IsContinuousNatMapCode`. -/
lemma not_isContinuousNatMapCode_const_zero : ¬ IsContinuousNatMapCode (fun _ : ℕ ↦ 0) :=
  fun h ↦ by
    obtain ⟨_, -, hne⟩ := h.1 InfSubNat.univ
    exact hne rfl

/-- The set of codes for continuous maps `InfSubNat → ℕ` belongs to
$\boldsymbol{\Pi}^1_1(\mathbb{N} \to \mathbb{N})$. -/
theorem isProjectivePi_one_setOf_isContinuousNatMapCode :
    IsProjectivePi 1 {c : ℕ → ℕ | IsContinuousNatMapCode c} := by
  let U : Set ((ℕ → ℕ) × InfSubNat) :=
    ⋃ s : Finset ℕ, {c : ℕ → ℕ | c (Encodable.encode s) ≠ 0} ×ˢ infSubCylinder s
  have hU_open : IsOpen U := by
    refine isOpen_iUnion fun s ↦ IsOpen.prod ?_ (isOpen_infSubCylinder s)
    exact (isOpen_discrete ({0} : Set ℕ)ᶜ).preimage
      (continuous_apply (A := fun _ : ℕ ↦ ℕ) (Encodable.encode s))
  have hPi_cov : IsProjectivePi 1
      {c : ℕ → ℕ | ∀ X : InfSubNat, ∃ s : Finset ℕ,
        X ∈ infSubCylinder s ∧ c (Encodable.encode s) ≠ 0} := by
    have hEq : {c : ℕ → ℕ | ∀ X : InfSubNat, ∃ s : Finset ℕ,
          X ∈ infSubCylinder s ∧ c (Encodable.encode s) ≠ 0} =
        {c : ℕ → ℕ | ∀ X : InfSubNat, (c, X) ∈ U} := by
      ext c
      simp [U, and_comm]
    rw [hEq]
    exact hU_open.isProjectivePi_one.setOf_forall_of_polish
  have hPi_compat : IsProjectivePi 1
      {c : ℕ → ℕ | ∀ s₁ s₂ : Finset ℕ, (infSubCylinder s₁ ∩ infSubCylinder s₂).Nonempty →
        c (Encodable.encode s₁) ≠ 0 → c (Encodable.encode s₂) ≠ 0 →
          c (Encodable.encode s₁) = c (Encodable.encode s₂)} := by
    have hEq : {c : ℕ → ℕ | ∀ s₁ s₂ : Finset ℕ,
          (infSubCylinder s₁ ∩ infSubCylinder s₂).Nonempty →
          c (Encodable.encode s₁) ≠ 0 → c (Encodable.encode s₂) ≠ 0 →
            c (Encodable.encode s₁) = c (Encodable.encode s₂)} =
        ⋂ (s₁ : Finset ℕ) (s₂ : Finset ℕ),
          {c : ℕ → ℕ | (infSubCylinder s₁ ∩ infSubCylinder s₂).Nonempty →
            c (Encodable.encode s₁) ≠ 0 → c (Encodable.encode s₂) ≠ 0 →
              c (Encodable.encode s₁) = c (Encodable.encode s₂)} := by
      ext c
      simp
    rw [hEq]
    refine IsProjectivePi.iInter fun s₁ ↦ IsProjectivePi.iInter fun s₂ ↦ ?_
    have hOpen : IsOpen {c : ℕ → ℕ |
        (infSubCylinder s₁ ∩ infSubCylinder s₂).Nonempty →
        c (Encodable.encode s₁) ≠ 0 → c (Encodable.encode s₂) ≠ 0 →
          c (Encodable.encode s₁) = c (Encodable.encode s₂)} :=
      (isOpen_discrete {p : ℕ × ℕ |
        (infSubCylinder s₁ ∩ infSubCylinder s₂).Nonempty →
        p.1 ≠ 0 → p.2 ≠ 0 → p.1 = p.2}).preimage
          ((continuous_apply (A := fun _ : ℕ ↦ ℕ) (Encodable.encode s₁)).prodMk
            (continuous_apply (A := fun _ : ℕ ↦ ℕ) (Encodable.encode s₂)))
    exact hOpen.isProjectivePi_one
  have hSet : {c : ℕ → ℕ | IsContinuousNatMapCode c} =
      {c : ℕ → ℕ | ∀ X : InfSubNat, ∃ s : Finset ℕ,
        X ∈ infSubCylinder s ∧ c (Encodable.encode s) ≠ 0} ∩
      {c : ℕ → ℕ | ∀ s₁ s₂ : Finset ℕ, (infSubCylinder s₁ ∩ infSubCylinder s₂).Nonempty →
        c (Encodable.encode s₁) ≠ 0 → c (Encodable.encode s₂) ≠ 0 →
          c (Encodable.encode s₁) = c (Encodable.encode s₂)} := by
    ext c
    exact isContinuousNatMapCode_iff
  rw [hSet]
  exact hPi_cov.inter hPi_compat

/-- Decode and evaluate a code `c : ℕ → ℕ` at `X : InfSubNat`, taking `c n - 1` at the least
canonical code `n` of a cylinder `s` containing `X` with `c n ≠ 0`, and `0` if none exists. -/
noncomputable def evalNatMapCode (c : ℕ → ℕ) (X : InfSubNat) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∃ s : Finset ℕ,
      Encodable.decode₂ (Finset ℕ) n = some s ∧ X ∈ infSubCylinder s ∧ c n ≠ 0
    then c (Nat.find h) - 1
    else 0

lemma evalNatMapCode_def (c : ℕ → ℕ) (X : InfSubNat) :
    evalNatMapCode c X =
      (by
        classical
        exact if h : ∃ n : ℕ, ∃ s : Finset ℕ,
            Encodable.decode₂ (Finset ℕ) n = some s ∧ X ∈ infSubCylinder s ∧ c n ≠ 0
          then c (Nat.find h) - 1
          else 0) :=
  rfl

/-- Evaluation of a valid continuous-map code `c` on a cylinder `infSubCylinder s` assigned a
nonzero code value `c (Encodable.encode s) ≠ 0` equals `c (Encodable.encode s) - 1`. -/
theorem IsContinuousNatMapCode.evalNatMapCode_eq_of_mem_infSubCylinder
    {c : ℕ → ℕ} (hc : IsContinuousNatMapCode c) {s : Finset ℕ} {X : InfSubNat}
    (hsX : X ∈ infSubCylinder s) (hcs : c (Encodable.encode s) ≠ 0) :
    evalNatMapCode c X = c (Encodable.encode s) - 1 := by
  classical
  have hex : ∃ n : ℕ, ∃ t : Finset ℕ,
      Encodable.decode₂ (Finset ℕ) n = some t ∧ X ∈ infSubCylinder t ∧ c n ≠ 0 :=
    ⟨Encodable.encode s, s, Encodable.decode₂_encode s, hsX, hcs⟩
  rw [evalNatMapCode_def, dite_eq_left hex]
  obtain ⟨s₀, hdec₀, hs₀X, hc₀⟩ := Nat.find_spec hex
  have henc₀ : Encodable.encode s₀ = Nat.find hex := Encodable.decode₂_eq_some.mp hdec₀
  have hEq : c (Encodable.encode s₀) = c (Encodable.encode s) :=
    (isContinuousNatMapCode_iff.mp hc).2 s₀ s ⟨X, hs₀X, hsX⟩ (henc₀ ▸ hc₀) hcs
  rw [← henc₀, hEq]

/-- Every valid code `c` induces a continuous map `evalNatMapCode c : InfSubNat → ℕ`. -/
theorem IsContinuousNatMapCode.continuous_evalNatMapCode {c : ℕ → ℕ}
    (hc : IsContinuousNatMapCode c) : Continuous (evalNatMapCode c) := by
  rw [continuous_discrete_rng]
  intro k
  have hpre : evalNatMapCode c ⁻¹' {k} =
      ⋃ s : Finset ℕ, if c (Encodable.encode s) = k + 1 then infSubCylinder s else ∅ := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · intro hX
      obtain ⟨s, hsX, hcs⟩ := (isContinuousNatMapCode_iff.mp hc).1 X
      refine ⟨s, ?_⟩
      have heval := hc.evalNatMapCode_eq_of_mem_infSubCylinder hsX hcs
      have hck : c (Encodable.encode s) = k + 1 := by omega
      rwa [ite_eq_left hck]
    · rintro ⟨s, hs⟩
      by_cases hck : c (Encodable.encode s) = k + 1
      · rw [ite_eq_left hck] at hs
        rw [hc.evalNatMapCode_eq_of_mem_infSubCylinder hs (by omega), hck]
        omega
      · rw [ite_eq_right hck] at hs
        exact False.elim hs
  rw [hpre]
  refine isOpen_iUnion fun s ↦ ?_
  split_ifs
  · exact isOpen_infSubCylinder s
  · exact isOpen_empty

/-- Encode a continuous map `φ : InfSubNat → ℕ` by assigning `a + 1` to canonical codes of
cylinders `infSubCylinder s` on which `φ` is constant with value `a`, and `0` elsewhere. -/
noncomputable def codeOfContinuousNatMap (φ : InfSubNat → ℕ) : ℕ → ℕ := by
  classical
  exact fun n ↦
    match Encodable.decode₂ (Finset ℕ) n with
    | some s =>
      if h : ∃ a : ℕ, ∀ X ∈ infSubCylinder s, φ X = a
      then Classical.choose h + 1
      else 0
    | none => 0

lemma codeOfContinuousNatMap_def (φ : InfSubNat → ℕ) (n : ℕ) :
    codeOfContinuousNatMap φ n =
      (by
        classical
        exact match Encodable.decode₂ (Finset ℕ) n with
          | some s =>
            if h : ∃ a : ℕ, ∀ X ∈ infSubCylinder s, φ X = a
            then Classical.choose h + 1
            else 0
          | none => 0) :=
  rfl

private lemma codeOfContinuousNatMap_encode_eq {φ : InfSubNat → ℕ} {s : Finset ℕ} {a : ℕ}
    (ha : ∀ X ∈ infSubCylinder s, φ X = a) :
    codeOfContinuousNatMap φ (Encodable.encode s) = a + 1 := by
  classical
  have hex : ∃ b : ℕ, ∀ X ∈ infSubCylinder s, φ X = b := ⟨a, ha⟩
  rw [codeOfContinuousNatMap_def, Encodable.decode₂_encode s]
  dsimp only
  rw [dite_eq_left hex]
  obtain ⟨X, hX⟩ := ellentuckSet_nonempty s InfSubNat.univ
  rw [ellentuckSet_univ] at hX
  have h1 : φ X = Classical.choose hex := Classical.choose_spec hex X hX
  have h2 : φ X = a := ha X hX
  omega

/-- Every continuous map `φ : InfSubNat → ℕ` produces a valid code `codeOfContinuousNatMap φ`. -/
theorem isContinuousNatMapCode_codeOfContinuousNatMap {φ : InfSubNat → ℕ}
    (hφ : Continuous φ) : IsContinuousNatMapCode (codeOfContinuousNatMap φ) := by
  classical
  rw [isContinuousNatMapCode_iff]
  refine ⟨fun X ↦ ?_, fun s₁ s₂ ⟨X, hX₁, hX₂⟩ h₁ h₂ ↦ ?_⟩
  · have hOpen : IsOpen (φ ⁻¹' {φ X}) := (isOpen_discrete {φ X}).preimage hφ
    obtain ⟨m, -, hm⟩ := hOpen.exists_initialFinset_infSubCylinder_subset rfl 0
    refine ⟨X.initialFinset m, X.isNatInitialSegment_initialFinset m, ?_⟩
    rw [codeOfContinuousNatMap_encode_eq fun Y hY ↦ hm hY]
    exact Nat.succ_ne_zero _
  · rw [codeOfContinuousNatMap_def, Encodable.decode₂_encode s₁] at h₁
    rw [codeOfContinuousNatMap_def, Encodable.decode₂_encode s₂] at h₂
    dsimp only at h₁ h₂
    split_ifs at h₁ with hEx₁
    · split_ifs at h₂ with hEx₂
      · have h1 : codeOfContinuousNatMap φ (Encodable.encode s₁) = φ X + 1 :=
          codeOfContinuousNatMap_encode_eq fun Y hY ↦ by
            rw [Classical.choose_spec hEx₁ Y hY, Classical.choose_spec hEx₁ X hX₁]
        have h2 : codeOfContinuousNatMap φ (Encodable.encode s₂) = φ X + 1 :=
          codeOfContinuousNatMap_encode_eq fun Y hY ↦ by
            rw [Classical.choose_spec hEx₂ Y hY, Classical.choose_spec hEx₂ X hX₂]
        exact h1.trans h2.symm
      · exact False.elim (h₂ rfl)
    · exact False.elim (h₁ rfl)

/-- Evaluating `codeOfContinuousNatMap φ` recovers any continuous map `φ : InfSubNat → ℕ`. -/
theorem evalNatMapCode_codeOfContinuousNatMap {φ : InfSubNat → ℕ} (hφ : Continuous φ)
    (X : InfSubNat) : evalNatMapCode (codeOfContinuousNatMap φ) X = φ X := by
  have hOpen : IsOpen (φ ⁻¹' {φ X}) := (isOpen_discrete {φ X}).preimage hφ
  obtain ⟨m, -, hm⟩ := hOpen.exists_initialFinset_infSubCylinder_subset rfl 0
  have hcode : codeOfContinuousNatMap φ (Encodable.encode (X.initialFinset m)) = φ X + 1 :=
    codeOfContinuousNatMap_encode_eq fun Y hY ↦ hm hY
  rw [(isContinuousNatMapCode_codeOfContinuousNatMap hφ).evalNatMapCode_eq_of_mem_infSubCylinder
    (X.isNatInitialSegment_initialFinset m) (by rw [hcode]; exact Nat.succ_ne_zero _), hcode]
  omega

/-- The set of reflexive Boolean relations on `ℕ` is closed in `ℕ × ℕ → Bool`. -/
theorem isClosed_setOf_refl_bool : IsClosed {P : ℕ × ℕ → Bool | ∀ n : ℕ, P (n, n) = true} := by
  have hEq : {P : ℕ × ℕ → Bool | ∀ n : ℕ, P (n, n) = true} =
      ⋂ n : ℕ, {P : ℕ × ℕ → Bool | P (n, n) = true} := by
    ext P
    simp
  rw [hEq]
  refine isClosed_iInter fun n ↦ ?_
  exact (isClosed_discrete ({true} : Set Bool)).preimage
    (continuous_apply (A := fun _ : ℕ × ℕ ↦ Bool) (n, n))

/-- The space `{P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}` of reflexive binary relations on
`ℕ` is compact. -/
instance instCompactSpaceReflNatRel :
    CompactSpace {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} :=
  isCompact_iff_compactSpace.mp isClosed_setOf_refl_bool.isCompact

/-- The space `{P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}` of reflexive binary relations on
`ℕ` is Polish. -/
instance instPolishSpaceReflNatRel :
    PolishSpace {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} :=
  isClosed_setOf_refl_bool.polishSpace

/-- The set `bbrSet` of better-binary-relations inside `{P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) =
true}`. -/
def bbrSet : Set {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} :=
  {P | IsBetterBinaryRelation (fun m n : ℕ ↦ P.1 (m, n) = true)}

lemma bbrSet_def :
    bbrSet = {P : {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} |
      IsBetterBinaryRelation (fun m n : ℕ ↦ P.1 (m, n) = true)} :=
  rfl

@[simp, grind =]
lemma mem_bbrSet_iff {P : {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}} :
    P ∈ bbrSet ↔ IsBetterBinaryRelation (fun m n : ℕ ↦ P.1 (m, n) = true) :=
  Iff.rfl

/-- The set `bbrSet` of better-binary-relations on `ℕ` is unconditionally $\boldsymbol{\Pi}^1_2$
in `{P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}`. -/
theorem isProjectivePi_two_bbrSet : IsProjectivePi 2 bbrSet := by
  let R := {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}
  let E : Set ((R × (ℕ → ℕ)) × InfSubNat) :=
    ⋃ (s₁ : Finset ℕ) (s₂ : Finset ℕ) (k₁ : ℕ) (k₂ : ℕ),
      (({P : R | P.1 (k₁, k₂) = true} ×ˢ
        {c : ℕ → ℕ | c (Encodable.encode s₁) = k₁ + 1 ∧ c (Encodable.encode s₂) = k₂ + 1}) ×ˢ
        (infSubCylinder s₁ ∩ shiftMap ⁻¹' infSubCylinder s₂))
  have hE_open : IsOpen E := by
    refine isOpen_iUnion fun s₁ ↦ isOpen_iUnion fun s₂ ↦
      isOpen_iUnion fun k₁ ↦ isOpen_iUnion fun k₂ ↦ IsOpen.prod (IsOpen.prod ?_ ?_) ?_
    · exact (isOpen_discrete ({true} : Set Bool)).preimage
        ((continuous_apply (A := fun _ : ℕ × ℕ ↦ Bool) (k₁, k₂)).comp continuous_subtype_val)
    · exact ((isOpen_discrete ({k₁ + 1} : Set ℕ)).preimage
        (continuous_apply (A := fun _ : ℕ ↦ ℕ) (Encodable.encode s₁))).inter
          ((isOpen_discrete ({k₂ + 1} : Set ℕ)).preimage
            (continuous_apply (A := fun _ : ℕ ↦ ℕ) (Encodable.encode s₂)))
    · exact (isOpen_infSubCylinder s₁).inter
        ((isOpen_infSubCylinder s₂).preimage continuous_shiftMap)
  have hB_sig : IsProjectiveSigma 1 {p : R × (ℕ → ℕ) | ∃ X : InfSubNat, (p, X) ∈ E} :=
    hE_open.isProjectiveSigma_one.setOf_exists_of_polish
  have hCode_sig : IsProjectiveSigma 1
      (Prod.snd ⁻¹' {c : ℕ → ℕ | IsContinuousNatMapCode c}ᶜ : Set (R × (ℕ → ℕ))) :=
    isProjectivePi_one_setOf_isContinuousNatMapCode.isProjectiveSigma_compl.preimage
      continuous_snd
  let M : Set (R × (ℕ → ℕ)) :=
    (Prod.snd ⁻¹' {c : ℕ → ℕ | IsContinuousNatMapCode c}ᶜ) ∪
      {p : R × (ℕ → ℕ) | ∃ X : InfSubNat, (p, X) ∈ E}
  have hM_sig : IsProjectiveSigma 1 M := hCode_sig.union hB_sig
  have hbbr_eq : bbrSet = {P : R | ∀ c : ℕ → ℕ, (P, c) ∈ M} := by
    ext P
    rw [mem_bbrSet_iff, isBetterBinaryRelation_iff_continuous]
    constructor
    · intro hP c
      by_cases hc : IsContinuousNatMapCode c
      · right
        obtain ⟨X, hX⟩ := hP (evalNatMapCode c) hc.continuous_evalNatMapCode
        obtain ⟨s₁, hs₁, hc₁⟩ := (isContinuousNatMapCode_iff.mp hc).1 X
        obtain ⟨s₂, hs₂, hc₂⟩ := (isContinuousNatMapCode_iff.mp hc).1 (shiftMap X)
        rw [hc.evalNatMapCode_eq_of_mem_infSubCylinder hs₁ hc₁,
          hc.evalNatMapCode_eq_of_mem_infSubCylinder hs₂ hc₂] at hX
        refine ⟨X, ?_⟩
        simp only [E, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_preimage]
        refine ⟨s₁, s₂, c (Encodable.encode s₁) - 1, c (Encodable.encode s₂) - 1, ?_⟩
        exact ⟨⟨hX, ⟨by omega, by omega⟩⟩, ⟨hs₁, hs₂⟩⟩
      · left
        exact hc
    · intro hM φ hφ
      have hc : IsContinuousNatMapCode (codeOfContinuousNatMap φ) :=
        isContinuousNatMapCode_codeOfContinuousNatMap hφ
      rcases hM (codeOfContinuousNatMap φ) with hnot | ⟨X, hX⟩
      · exact False.elim (hnot hc)
      · simp only [E, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_preimage] at hX
        obtain ⟨s₁, s₂, k₁, k₂, ⟨hP, hc₁, hc₂⟩, ⟨hs₁, hs₂⟩⟩ := hX
        refine ⟨X, ?_⟩
        have hφ₁ : φ X = k₁ := by
          rw [← evalNatMapCode_codeOfContinuousNatMap hφ X,
            hc.evalNatMapCode_eq_of_mem_infSubCylinder hs₁ (by omega), hc₁]
          omega
        have hφ₂ : φ (shiftMap X) = k₂ := by
          rw [← evalNatMapCode_codeOfContinuousNatMap hφ (shiftMap X),
            hc.evalNatMapCode_eq_of_mem_infSubCylinder hs₂ (by omega), hc₂]
          omega
        rwa [hφ₁, hφ₂]
  exact (isProjectivePi_succ_iff (n := 1) le_rfl).mpr ⟨M, hM_sig, hbbr_eq⟩

end ContinuousCodingAndBBRPi12

-- ### 5. under standard Lean axioms Pouzet Containment on `bbrSet` and Witnesses

section BBRContainmentAndWitnesses

/-- Every better-binary-relation `R ∈ bbrSet` on `ℕ` contains a better-quasi-order `Q` on `ℕ`
(instance (under standard Lean axioms) of Pouzet's theorem
`IsBetterBinaryRelation.exists_isBetterQuasiOrder`). -/
theorem exists_isBetterQuasiOrder_of_mem_bbrSet
    {R : {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}} (hR : R ∈ bbrSet) :
    ∃ Q : ℕ → ℕ → Prop, (∀ m n : ℕ, Q m n → R.1 (m, n) = true) ∧ IsBetterQuasiOrder Q :=
  (mem_bbrSet_iff.mp hR).exists_isBetterQuasiOrder

/-- Reflexive relation on `ℕ` given by `m ≤ n`. -/
def reflLeNatRel : {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} :=
  ⟨fun p ↦ decide (p.1 ≤ p.2), fun n ↦ decide_eq_true (le_refl n)⟩

lemma reflLeNatRel_def :
    reflLeNatRel = ⟨fun p ↦ decide (p.1 ≤ p.2), fun n ↦ decide_eq_true (le_refl n)⟩ :=
  rfl

@[simp, grind =]
lemma reflLeNatRel_val (m n : ℕ) : reflLeNatRel.1 (m, n) = decide (m ≤ n) := rfl

/-- Positive non-vacuity witness: `reflLeNatRel ∈ bbrSet`. -/
theorem reflLeNatRel_mem_bbrSet : reflLeNatRel ∈ bbrSet := by
  rw [mem_bbrSet_iff]
  simpa using isBetterBinaryRelation_le_nat

/-- Reflexive relation on `ℕ` given by `n ≤ m`. -/
def reflGeNatRel : {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} :=
  ⟨fun p ↦ decide (p.2 ≤ p.1), fun n ↦ decide_eq_true (le_refl n)⟩

lemma reflGeNatRel_def :
    reflGeNatRel = ⟨fun p ↦ decide (p.2 ≤ p.1), fun n ↦ decide_eq_true (le_refl n)⟩ :=
  rfl

@[simp, grind =]
lemma reflGeNatRel_val (m n : ℕ) : reflGeNatRel.1 (m, n) = decide (n ≤ m) := rfl

/-- Negative non-tautology witness: `reflGeNatRel ∉ bbrSet`. -/
theorem reflGeNatRel_notMem_bbrSet : reflGeNatRel ∉ bbrSet := by
  intro h
  rw [mem_bbrSet_iff] at h
  obtain ⟨i, j, hij, hji⟩ := h.exists_lt id
  simp only [reflGeNatRel_val, id_eq, decide_eq_true_eq] at hji
  exact hij.not_ge hji

/-- Sharpness witness for Nash-Williams's subword theorem
(`IsBetterQuasiOrder.dominatedSubword`): although `(ℤ, ≤)` is a linear quasi-order,
`Order.DominatedSubword ((· ≤ ·) : ℤ → ℤ → Prop)` is not a better-quasi-order. -/
theorem not_isBetterQuasiOrder_dominatedSubword_le_int :
    ¬ IsBetterQuasiOrder (Order.DominatedSubword ((· ≤ ·) : ℤ → ℤ → Prop)) := by
  intro h
  obtain ⟨i, j, hij, hsub⟩ := h.exists_lt (fun n : ℕ ↦ [-(n : ℤ)])
  rw [Order.dominatedSubword_singleton_left_iff] at hsub
  obtain ⟨b, hb, hle⟩ := hsub
  simp only [List.mem_singleton] at hb
  subst hb
  have hji : j ≤ i := by simpa only [neg_le_neg_iff, Nat.cast_le] using hle
  exact hij.not_ge hji

/-- Non-transitive reflexive relation on `ℕ` given by `m ≤ n ∨ (m = 2 ∧ n = 0)`. -/
def reflNonTransBBR : {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} :=
  ⟨fun p ↦ decide (p.1 ≤ p.2 ∨ (p.1 = 2 ∧ p.2 = 0)),
    fun n ↦ decide_eq_true (Or.inl (le_refl n))⟩

lemma reflNonTransBBR_def :
    reflNonTransBBR =
      ⟨fun p ↦ decide (p.1 ≤ p.2 ∨ (p.1 = 2 ∧ p.2 = 0)),
        fun n ↦ decide_eq_true (Or.inl (le_refl n))⟩ :=
  rfl

@[simp, grind =]
lemma reflNonTransBBR_val (m n : ℕ) :
    reflNonTransBBR.1 (m, n) = decide (m ≤ n ∨ (m = 2 ∧ n = 0)) :=
  rfl

/-- `reflNonTransBBR` is a better-binary-relation (`reflNonTransBBR ∈ bbrSet`). -/
theorem reflNonTransBBR_mem_bbrSet : reflNonTransBBR ∈ bbrSet := by
  rw [mem_bbrSet_iff]
  exact isBetterBinaryRelation_le_nat.mono fun m n hmn ↦ by simp [hmn]

/-- `reflNonTransBBR` is not transitive (`(2, 0)` and `(0, 1)` hold, but `(2, 1)` fails). -/
theorem not_isTrans_reflNonTransBBR :
    ¬ IsTrans ℕ (fun m n : ℕ ↦ reflNonTransBBR.1 (m, n) = true) := by
  intro h
  have h21 := h.trans 2 0 1 (by decide) (by decide)
  revert h21
  decide

/-- `reflNonTransBBR` is a better-binary-relation that is not a better-quasi-order. -/
theorem not_isBetterQuasiOrder_reflNonTransBBR :
    ¬ IsBetterQuasiOrder (fun m n : ℕ ↦ reflNonTransBBR.1 (m, n) = true) :=
  fun h ↦ not_isTrans_reflNonTransBBR h.isTrans

end BBRContainmentAndWitnesses

end Descriptive
