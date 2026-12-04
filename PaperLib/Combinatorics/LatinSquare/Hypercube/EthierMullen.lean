module

public import PaperLib.Combinatorics.LatinSquare.Hypercube.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# The Ethier–Mullen MDS Equivalence for Mutually Orthogonal Latin Hypercubes

This module defines joint graph codes (`LatinSquare.jointGraph`, `LatinSquare.finJointGraph`) and
mutually orthogonal families of $s$-dimensional Latin hypercubes
(`LatinSquare.AreMutuallyOrthogonalHypercubes`), proves the Ethier–Mullen theorem identifying
mutually orthogonal families of $t$ $s$-dimensional Latin hypercubes with nonlinear
$\mathrm{MDS}(t, s + t)$ codes (`LatinSquare.isMDSCode_jointGraph_iff`,
`LatinSquare.isMDSCode_finJointGraph_iff`, `LatinSquare.equivMDSCodeJointGraph`), specializes to
`t = 1` (single Latin hypercubes and $\mathrm{MDS}(1)$ codes) and `s = 2` (mutually orthogonal
Latin squares), and provides concrete positive and negative witnesses over `ZMod 5`.

## Main declarations

* `LatinSquare.jointGraph`, `LatinSquare.finJointGraph`,
  `LatinSquare.AreMutuallyOrthogonalHypercubes`,
  `LatinSquare.areMutuallyOrthogonalHypercubes_iff`.
* `LatinSquare.isMDSCode_jointGraph_iff`, `LatinSquare.isMDSCode_finJointGraph_iff`,
  `LatinSquare.equivMDSCodeJointGraph`, `LatinSquare.equivMDSCodeJointGraph_apply`.
* `LatinSquare.AreMutuallyOrthogonalHypercubes.isLatinHypercube`,
  `LatinSquare.areMutuallyOrthogonalHypercubes_finOne_iff`,
  `LatinSquare.isMDSCode_one_hypercubeGraph_iff`, `LatinSquare.LatinHypercube.equivMDSCodeOne`,
  `LatinSquare.LatinHypercube.equivMDSCodeOne_apply`.
* `LatinSquare.areMutuallyOrthogonalHypercubes_finTwo_iff`,
  `LatinSquare.AreMutuallyOrthogonalHypercubes.isLatinSquare_of_finTwo`.
* `LatinSquare.exists_areMutuallyOrthogonalHypercubes_and_not_zmodFive`.
-/

public section

namespace LatinSquare

open TauCeti

/-! ### Joint graph codes and mutually orthogonal $s$-dimensional hypercubes -/

section EthierMullen

/-- Joint graph code `jointGraph L ⊆ (Fin s ⊕ ι → α)` of a family `L : ι → (Fin s → α) → α` of
$s$-ary arrays, placing `L j (x ∘ Sum.inl)` at coordinate `Sum.inr j`. -/
def jointGraph {ι : Type*} {s : ℕ} {α : Type*} (L : ι → (Fin s → α) → α) :
    Set (Fin s ⊕ ι → α) :=
  {z | ∀ j : ι, z (Sum.inr j) = L j (fun i ↦ z (Sum.inl i))}

/-- Definitional expansion of `LatinSquare.jointGraph`. -/
theorem jointGraph_def {ι : Type*} {s : ℕ} {α : Type*} (L : ι → (Fin s → α) → α) :
    jointGraph L = {z | ∀ j : ι, z (Sum.inr j) = L j (fun i ↦ z (Sum.inl i))} :=
  (rfl)

@[simp, grind =]
theorem mem_jointGraph {ι : Type*} {s : ℕ} {α : Type*} {L : ι → (Fin s → α) → α}
    {z : Fin s ⊕ ι → α} :
    z ∈ jointGraph L ↔ ∀ j : ι, z (Sum.inr j) = L j (fun i ↦ z (Sum.inl i)) :=
  Iff.rfl

/-- Joint graph code in `Fin (s + t) → α` of `L : Fin t → (Fin s → α) → α`, placing `L j` at
coordinate `Fin.natAdd s j`. -/
def finJointGraph {t s : ℕ} {α : Type*} (L : Fin t → (Fin s → α) → α) :
    Set (Fin (s + t) → α) :=
  {z | ∀ j : Fin t, z (Fin.natAdd s j) = L j (fun i ↦ z (Fin.castAdd t i))}

/-- Definitional expansion of `LatinSquare.finJointGraph`. -/
theorem finJointGraph_def {t s : ℕ} {α : Type*} (L : Fin t → (Fin s → α) → α) :
    finJointGraph L =
      {z | ∀ j : Fin t, z (Fin.natAdd s j) = L j (fun i ↦ z (Fin.castAdd t i))} :=
  (rfl)

@[simp, grind =]
theorem mem_finJointGraph {t s : ℕ} {α : Type*} {L : Fin t → (Fin s → α) → α}
    {z : Fin (s + t) → α} :
    z ∈ finJointGraph L ↔
      ∀ j : Fin t, z (Fin.natAdd s j) = L j (fun i ↦ z (Fin.castAdd t i)) :=
  Iff.rfl

private noncomputable def patchIn {s : ℕ} {α : Type*} {U : Set (Fin s)} (xU : U → α)
    (xC : ↥Uᶜ → α) : Fin s → α :=
  fun i ↦ @dite α (i ∈ U) (Classical.propDecidable _)
    (fun hi ↦ xU ⟨i, hi⟩) (fun hi ↦ xC ⟨i, hi⟩)

private lemma patchIn_mem {s : ℕ} {α : Type*} {U : Set (Fin s)} (xU : U → α) (xC : ↥Uᶜ → α)
    {i : Fin s} (hi : i ∈ U) : patchIn xU xC i = xU ⟨i, hi⟩ := by
  simp [patchIn, hi]

private lemma patchIn_notMem {s : ℕ} {α : Type*} {U : Set (Fin s)} (xU : U → α) (xC : ↥Uᶜ → α)
    {i : Fin s} (hi : i ∉ U) : patchIn xU xC i = xC ⟨i, hi⟩ := by
  simp [patchIn, hi]

private def sumSetMap {α β γ : Type*} {U : Set α} {V : Set β} (f : U → γ) (g : V → γ) :
    (Sum.inl '' U ∪ Sum.inr '' V : Set (α ⊕ β)) → γ
  | ⟨Sum.inl a, hp⟩ => f ⟨a, by
      rcases hp with ⟨a', ha', ha⟩ | ⟨_, _, hb⟩
      · exact Sum.inl.inj ha ▸ ha'
      · cases hb⟩
  | ⟨Sum.inr b, hp⟩ => g ⟨b, by
      rcases hp with ⟨_, _, ha⟩ | ⟨b', hb', hb⟩
      · cases ha
      · exact Sum.inr.inj hb ▸ hb'⟩

private lemma sumSetMap_inl {α β γ : Type*} {U : Set α} {V : Set β} (f : U → γ) (g : V → γ)
    (a : α) (ha : a ∈ U) (hp : Sum.inl a ∈ (Sum.inl '' U ∪ Sum.inr '' V : Set (α ⊕ β))) :
    sumSetMap f g ⟨Sum.inl a, hp⟩ = f ⟨a, ha⟩ :=
  rfl

private lemma sumSetMap_inr {α β γ : Type*} {U : Set α} {V : Set β} (f : U → γ) (g : V → γ)
    (b : β) (hb : b ∈ V) (hp : Sum.inr b ∈ (Sum.inl '' U ∪ Sum.inr '' V : Set (α ⊕ β))) :
    sumSetMap f g ⟨Sum.inr b, hp⟩ = g ⟨b, hb⟩ :=
  rfl

/-- A family `L : ι → (Fin s → α) → α` consists of **mutually orthogonal $s$-dimensional Latin
hypercubes** (strong orthogonality in the sense of Ethier–Mullen) if for every pair of subsets
`U ⊆ Fin s` and finite `V ⊆ ι` with `Uᶜ.ncard = V.ncard` and every choice of fixed coordinates
`xU : U → α`, the induced evaluation map `(↥Uᶜ → α) → (V → α)` is bijective. -/
def AreMutuallyOrthogonalHypercubes {ι : Type*} {s : ℕ} {α : Type*}
    (L : ι → (Fin s → α) → α) : Prop :=
  ∀ (U : Set (Fin s)) (V : Set ι), V.Finite → Uᶜ.ncard = V.ncard → ∀ xU : U → α,
    Function.Bijective
      (fun (xC : ↥Uᶜ → α) (j : V) ↦
        L j.1 (fun i ↦ @dite α (i ∈ U) (Classical.propDecidable _)
          (fun hi ↦ xU ⟨i, hi⟩) (fun hi ↦ xC ⟨i, hi⟩)))

/-- Definitional expansion of `LatinSquare.AreMutuallyOrthogonalHypercubes`. -/
theorem areMutuallyOrthogonalHypercubes_def {ι : Type*} {s : ℕ} {α : Type*}
    (L : ι → (Fin s → α) → α) :
    AreMutuallyOrthogonalHypercubes L =
      ∀ (U : Set (Fin s)) (V : Set ι), V.Finite → Uᶜ.ncard = V.ncard → ∀ xU : U → α,
        Function.Bijective
          (fun (xC : ↥Uᶜ → α) (j : V) ↦
            L j.1 (fun i ↦ @dite α (i ∈ U) (Classical.propDecidable _)
              (fun hi ↦ xU ⟨i, hi⟩) (fun hi ↦ xC ⟨i, hi⟩))) :=
  (rfl)

/-- Characterization of `LatinSquare.AreMutuallyOrthogonalHypercubes`. -/
@[simp, grind =]
theorem areMutuallyOrthogonalHypercubes_iff {ι : Type*} {s : ℕ} {α : Type*}
    {L : ι → (Fin s → α) → α} :
    AreMutuallyOrthogonalHypercubes L ↔
      ∀ (U : Set (Fin s)) (V : Set ι), V.Finite → Uᶜ.ncard = V.ncard → ∀ xU : U → α,
        Function.Bijective
          (fun (xC : ↥Uᶜ → α) (j : V) ↦
            L j.1 (fun i ↦ @dite α (i ∈ U) (Classical.propDecidable _)
              (fun hi ↦ xU ⟨i, hi⟩) (fun hi ↦ xC ⟨i, hi⟩))) :=
  Iff.rfl

private lemma reindex_isMDSCode_iff {t : ℕ} {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (M : Set (ι → α)) (e : κ ≃ ι) :
    Coding.IsMDSCode t ((fun x k ↦ x (e k)) '' M) ↔ Coding.IsMDSCode t M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindex e⟩
  have h1 := h.reindex e.symm
  have himg : (fun y i ↦ y (e.symm i)) '' ((fun x k ↦ x (e k)) '' M) = M := by
    ext x; simp
  rwa [himg] at h1

/-- **Ethier–Mullen theorem**: `jointGraph L` is an `MDS(Fintype.card ι, s + Fintype.card ι)`
code if and only if `L` is a family of mutually orthogonal $s$-dimensional Latin hypercubes. -/
theorem isMDSCode_jointGraph_iff {ι : Type*} [Fintype ι] {s : ℕ} {α : Type*}
    (L : ι → (Fin s → α) → α) :
    Coding.IsMDSCode (Fintype.card ι) (jointGraph L) ↔ AreMutuallyOrthogonalHypercubes L := by
  rw [Coding.isMDSCode_iff]
  have hlen : Fintype.card ι ≤ Fintype.card (Fin s ⊕ ι) := by
    rw [Fintype.card_sum]; omega
  constructor
  · rintro ⟨-, hmds⟩ U V - hUV xU
    let S : Set (Fin s ⊕ ι) := Sum.inl '' U ∪ Sum.inr '' V
    have hSc_eq : Sᶜ = Sum.inl '' Uᶜ ∪ Sum.inr '' Vᶜ := by
      ext p; cases p <;> simp [S]
    have hdisj : Disjoint (Sum.inl '' Uᶜ : Set (Fin s ⊕ ι)) (Sum.inr '' Vᶜ) :=
      Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rcases hp₁ with ⟨i, _, rfl⟩; rcases hp₂ with ⟨j, _, hj⟩; cases hj
    have hSc : Sᶜ.ncard = Fintype.card ι := by
      rw [hSc_eq, Set.ncard_union_eq hdisj,
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective, hUV]
      have hV := Set.ncard_add_ncard_compl V
      rwa [Nat.card_eq_fintype_card] at hV
    rw [Function.bijective_iff_existsUnique]
    intro yV
    let y : S → α := sumSetMap xU yV
    obtain ⟨z, ⟨hzG, hzS⟩, hz_u⟩ := hmds S hSc y
    refine ⟨fun iC ↦ z (Sum.inl iC.1), ?_, ?_⟩
    · ext j
      have hzj : z (Sum.inr j.1) = L j.1 (fun i ↦ z (Sum.inl i)) := mem_jointGraph.mp hzG j.1
      have hpin : (fun i ↦ z (Sum.inl i)) = patchIn xU (fun iC ↦ z (Sum.inl iC.1)) := by
        ext i
        by_cases hi : i ∈ U
        · rw [patchIn_mem _ _ hi]
          exact hzS ⟨Sum.inl i, Or.inl (Set.mem_image_of_mem _ hi)⟩
        · rw [patchIn_notMem _ _ hi]
      have h2 := hzS ⟨Sum.inr j.1, Or.inr (Set.mem_image_of_mem _ j.2)⟩
      change L j.1 (patchIn xU (fun iC ↦ z (Sum.inl iC.1))) = yV j
      rw [← hpin, ← hzj]
      exact h2
    · intro xC hxC
      let z' : Fin s ⊕ ι → α := Sum.elim (patchIn xU xC) (fun j ↦ L j (patchIn xU xC))
      have hz'S : ∀ p : S, z' p.1 = y p := by
        rintro ⟨p, hp⟩
        cases p with
        | inl i =>
          have hi : i ∈ U := by simpa [S] using hp
          exact (patchIn_mem xU xC hi).trans (sumSetMap_inl xU yV i hi hp).symm
        | inr j =>
          have hj : j ∈ V := by simpa [S] using hp
          exact (congrFun hxC ⟨j, hj⟩).trans (sumSetMap_inr xU yV j hj hp).symm
      have hzz' : z' = z := hz_u z' ⟨fun _ ↦ rfl, hz'S⟩
      ext iC
      exact (patchIn_notMem xU xC iC.2).symm.trans (congrFun hzz' (Sum.inl iC.1))
  · intro hL
    refine ⟨hlen, fun S hSc y ↦ ?_⟩
    let U : Set (Fin s) := {i | Sum.inl i ∈ S}
    let V : Set ι := {j | Sum.inr j ∈ S}
    have hSc_eq : Sᶜ = Sum.inl '' Uᶜ ∪ Sum.inr '' Vᶜ := by
      ext p; cases p <;> simp [U, V]
    have hdisj : Disjoint (Sum.inl '' Uᶜ : Set (Fin s ⊕ ι)) (Sum.inr '' Vᶜ) :=
      Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rcases hp₁ with ⟨i, _, rfl⟩; rcases hp₂ with ⟨j, _, hj⟩; cases hj
    have hUV : Uᶜ.ncard = V.ncard := by
      have h1 : Sᶜ.ncard = Uᶜ.ncard + Vᶜ.ncard := by
        rw [hSc_eq, Set.ncard_union_eq hdisj,
          Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_image_of_injective _ Sum.inr_injective]
      have hV := Set.ncard_add_ncard_compl V
      rw [Nat.card_eq_fintype_card] at hV
      omega
    let xU : U → α := fun i ↦ y ⟨Sum.inl i.1, i.2⟩
    let yV : V → α := fun j ↦ y ⟨Sum.inr j.1, j.2⟩
    obtain ⟨xC, hxC, hxC_u⟩ := (hL U V (Set.toFinite V) hUV xU).existsUnique yV
    let x : Fin s → α := patchIn xU xC
    let z : Fin s ⊕ ι → α := Sum.elim x (fun j ↦ L j x)
    refine ⟨z, ⟨fun _ ↦ rfl, fun ⟨p, hp⟩ ↦ ?_⟩, fun z' ⟨hz'G, hz'S⟩ ↦ ?_⟩
    · cases p with
      | inl i => exact patchIn_mem xU xC hp
      | inr j => exact congrFun hxC ⟨j, hp⟩
    · let x'C : ↥Uᶜ → α := fun iC ↦ z' (Sum.inl iC.1)
      have hx'eq : (fun i ↦ z' (Sum.inl i)) = patchIn xU x'C := by
        ext i
        by_cases hi : i ∈ U
        · rw [patchIn_mem _ _ hi]; exact hz'S ⟨Sum.inl i, hi⟩
        · rw [patchIn_notMem _ _ hi]
      have hx'C_eq : x'C = xC := hxC_u x'C (by
        ext j
        have hzj : z' (Sum.inr j.1) = L j.1 (fun i ↦ z' (Sum.inl i)) :=
          mem_jointGraph.mp hz'G j.1
        rw [hx'eq] at hzj
        exact hzj.symm.trans (hz'S ⟨Sum.inr j.1, j.2⟩))
      ext p
      cases p with
      | inl i =>
        change z' (Sum.inl i) = patchIn xU xC i
        rw [← hx'C_eq]
        exact congrFun hx'eq i
      | inr j =>
        change z' (Sum.inr j) = L j (patchIn xU xC)
        rw [mem_jointGraph.mp hz'G j, hx'eq, hx'C_eq]

/-- `Fin t`-indexed Ethier–Mullen theorem in `Fin (s + t) → α`. -/
theorem isMDSCode_finJointGraph_iff {t s : ℕ} {α : Type*} (L : Fin t → (Fin s → α) → α) :
    Coding.IsMDSCode t (finJointGraph L) ↔ AreMutuallyOrthogonalHypercubes L := by
  have heq : finJointGraph L =
      (fun z k ↦ z (finSumFinEquiv.symm k)) '' jointGraph L := by
    ext z
    simp only [mem_finJointGraph, Set.mem_image, mem_jointGraph]
    constructor
    · intro hz
      refine ⟨fun p ↦ z (finSumFinEquiv p), fun j ↦ ?_, by ext k; simp⟩
      simpa [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left] using hz j
    · rintro ⟨w, hw, rfl⟩ j
      simpa [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left] using hw j
  rw [heq, reindex_isMDSCode_iff]
  simpa only [Fintype.card_fin] using isMDSCode_jointGraph_iff L

private lemma ncard_compl_range_inl {ι : Type*} [Fintype ι] (s : ℕ) :
    (Set.range (Sum.inl : Fin s → Fin s ⊕ ι))ᶜ.ncard = Fintype.card ι := by
  have hceq : (Set.range (Sum.inl : Fin s → Fin s ⊕ ι))ᶜ = Set.range Sum.inr := by
    ext p; cases p <;> simp
  rw [hceq, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]

private noncomputable def mdsCodeToFamily {ι : Type*} [Fintype ι] {s : ℕ} {α : Type*}
    (M : {M : Set (Fin s ⊕ ι → α) // Coding.IsMDSCode (Fintype.card ι) M}) :
    ι → (Fin s → α) → α :=
  let eS : Fin s ≃ Set.range (Sum.inl : Fin s → Fin s ⊕ ι) :=
    Equiv.ofInjective Sum.inl Sum.inl_injective
  fun j x ↦
    Classical.choose
      (((Coding.isMDSCode_iff _ _).mp M.2).2 _ (ncard_compl_range_inl s)
        (fun p ↦ x (eS.symm p)))
      (Sum.inr j)

private lemma jointGraph_mdsCodeToFamily {ι : Type*} [Fintype ι] {s : ℕ} {α : Type*}
    (M : {M : Set (Fin s ⊕ ι → α) // Coding.IsMDSCode (Fintype.card ι) M}) :
    jointGraph (mdsCodeToFamily M) = M.1 := by
  let eS : Fin s ≃ Set.range (Sum.inl : Fin s → Fin s ⊕ ι) :=
    Equiv.ofInjective Sum.inl Sum.inl_injective
  ext z
  rw [mem_jointGraph]
  let x : Fin s → α := fun i ↦ z (Sum.inl i)
  let hex := ((Coding.isMDSCode_iff _ _).mp M.2).2 _ (ncard_compl_range_inl s)
    (fun p ↦ x (eS.symm p))
  have hspec := Classical.choose_spec hex
  let w := Classical.choose hex
  constructor
  · intro hz
    have hzw : z = w := by
      ext p
      cases p with
      | inl i =>
        have hi : w (Sum.inl i) = x (eS.symm (eS i)) := hspec.1.2 (eS i)
        rw [Equiv.symm_apply_apply] at hi
        exact hi.symm
      | inr j => exact hz j
    exact hzw ▸ hspec.1.1
  · intro hz j
    have hzw := hspec.2 z ⟨hz, fun p ↦ by
      have hp : (eS (eS.symm p)).1 = p.1 := congrArg Subtype.val (eS.apply_symm_apply p)
      have heS : (eS (eS.symm p)).1 = Sum.inl (eS.symm p) := rfl
      dsimp only [x]
      rw [← heS, hp]⟩
    exact congrFun hzw (Sum.inr j)

/-- Every `MDS(Fintype.card ι, s + Fintype.card ι)` code `M ⊆ (Fin s ⊕ ι → α)` is the joint
graph of a unique family of mutually orthogonal $s$-dimensional Latin hypercubes. -/
noncomputable def equivMDSCodeJointGraph {ι : Type*} [Fintype ι] {s : ℕ} {α : Type*} :
    {L : ι → (Fin s → α) → α // AreMutuallyOrthogonalHypercubes L} ≃
      {M : Set (Fin s ⊕ ι → α) // Coding.IsMDSCode (Fintype.card ι) M} where
  toFun L := ⟨jointGraph L.1, (isMDSCode_jointGraph_iff L.1).mpr L.2⟩
  invFun M := ⟨mdsCodeToFamily M,
    (isMDSCode_jointGraph_iff _).mp ((jointGraph_mdsCodeToFamily M).symm ▸ M.2)⟩
  left_inv L := by
    apply Subtype.ext
    ext j x
    let M : {M : Set (Fin s ⊕ ι → α) // Coding.IsMDSCode (Fintype.card ι) M} :=
      ⟨jointGraph L.1, (isMDSCode_jointGraph_iff L.1).mpr L.2⟩
    let z : Fin s ⊕ ι → α := Sum.elim x (fun j' ↦ L.1 j' x)
    have hzM : z ∈ M.1 := fun _ ↦ rfl
    rw [← jointGraph_mdsCodeToFamily M, mem_jointGraph] at hzM
    exact (hzM j).symm
  right_inv M := Subtype.ext (jointGraph_mdsCodeToFamily M)

@[simp]
theorem equivMDSCodeJointGraph_apply {ι : Type*} [Fintype ι] {s : ℕ} {α : Type*}
    (L : {L : ι → (Fin s → α) → α // AreMutuallyOrthogonalHypercubes L}) :
    (equivMDSCodeJointGraph L : Set (Fin s ⊕ ι → α)) = jointGraph L.1 :=
  (rfl)

/-- Every hypercube in a mutually orthogonal family is an $s$-dimensional Latin hypercube. -/
theorem AreMutuallyOrthogonalHypercubes.isLatinHypercube {ι : Type*} {s : ℕ}
    {α : Type*} {L : ι → (Fin s → α) → α} (h : AreMutuallyOrthogonalHypercubes L) (j : ι) :
    IsLatinHypercube (L j) := by
  rw [isLatinHypercube_iff]
  intro k x
  let U : Set (Fin s) := {k}ᶜ
  let V : Set ι := {j}
  have hUV : Uᶜ.ncard = V.ncard := by simp [U, V]
  let xU : U → α := fun i ↦ x i.1
  have hbij := h U V (Set.finite_singleton j) hUV xU
  let eC : α ≃ (↥Uᶜ → α) :=
    { toFun a _ := a
      invFun xC := xC ⟨k, by simp [U]⟩
      left_inv _ := rfl
      right_inv xC := by
        ext ⟨i, hi⟩
        have hik : i = k := by simpa [U] using hi
        subst hik; rfl }
  let eV : (V → α) ≃ α :=
    { toFun yV := yV ⟨j, Set.mem_singleton j⟩
      invFun z _ := z
      left_inv yV := by ext ⟨j', hj'⟩; have hj : j' = j := hj'; subst hj; rfl
      right_inv _ := rfl }
  have hcomp : (fun a ↦ L j (Function.update x k a)) =
      eV ∘ (fun (xC : ↥Uᶜ → α) (j' : V) ↦
        L j'.1 (fun i ↦ @dite α (i ∈ U) (Classical.propDecidable _)
          (fun hi ↦ xU ⟨i, hi⟩) (fun hi ↦ xC ⟨i, hi⟩))) ∘ eC := by
    ext a
    dsimp [eV, eC]
    congr 1
    ext i
    by_cases hi : i = k
    · subst hi; simp [U]
    · have hiu : i ∈ U := hi
      simp [U, hiu, hi, xU]
  rw [hcomp]
  exact eV.bijective.comp (hbij.comp eC.bijective)

private lemma bijective_of_empty {α β γ : Type*} {U : Set α} {V : Set β}
    (hU : U = ∅) (hV : V = ∅) (f : (U → γ) → (V → γ)) : Function.Bijective f :=
  ⟨fun _ _ _ ↦ funext fun ⟨_, hi⟩ ↦ False.elim (by rw [hU] at hi; exact hi),
    fun _ ↦ ⟨fun ⟨_, hi⟩ ↦ False.elim (by rw [hU] at hi; exact hi),
      funext fun ⟨_, hj⟩ ↦ False.elim (by rw [hV] at hj; exact hj)⟩⟩

/-- For `t = 1` (`ι = Fin 1`), mutual orthogonality of `{L}` reduces to `IsLatinHypercube L`. -/
theorem areMutuallyOrthogonalHypercubes_finOne_iff {s : ℕ} {α : Type*} (L : (Fin s → α) → α) :
    AreMutuallyOrthogonalHypercubes (fun _ : Fin 1 ↦ L) ↔ IsLatinHypercube L := by
  refine ⟨fun h ↦ h.isLatinHypercube 0, fun h U V hVfin hUV xU ↦ ?_⟩
  rw [isLatinHypercube_iff] at h
  by_cases hV : V = ∅
  · have hUc : Uᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite Uᶜ)).mp
      (hUV.trans ((Set.ncard_eq_zero hVfin).mpr hV))
    exact bijective_of_empty hUc hV _
  · obtain ⟨j₀, hj₀⟩ := Set.nonempty_iff_ne_empty.mpr hV
    have hVu : V = Set.univ := by
      ext j
      simp only [Set.mem_univ, iff_true]
      rw [Fin.fin_one_eq_zero j, ← Fin.fin_one_eq_zero j₀]
      exact hj₀
    obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp (by simpa [hVu] using hUV : Uᶜ.ncard = 1)
    have hUeq : U = {k}ᶜ := by rw [← compl_compl U, hk]
    rw [Function.bijective_iff_existsUnique]
    intro yV
    let z₀ : α := yV ⟨0, hVu ▸ Set.mem_univ 0⟩
    let x₀ : Fin s → α := fun i ↦
      @dite α (i ∈ U) (Classical.propDecidable _) (fun hi ↦ xU ⟨i, hi⟩) (fun _ ↦ z₀)
    obtain ⟨a, ha, ha_u⟩ := (h k x₀).existsUnique z₀
    have hkU : k ∉ U := by rw [hUeq]; simp
    have hupd : ∀ b : α, (fun i ↦ @dite α (i ∈ U) (Classical.propDecidable _)
        (fun hi ↦ xU ⟨i, hi⟩) (fun _ ↦ b)) = Function.update x₀ k b := fun b ↦ by
      ext i
      by_cases hi : i ∈ U
      · have hik : i ≠ k := fun hEq ↦ hkU (hEq ▸ hi)
        simp [hi, hik, x₀]
      · have hi' : i ∈ Uᶜ := hi
        have hik : i = k := by rwa [hk, Set.mem_singleton_iff] at hi'
        subst hik; simp [hi]
    refine ⟨fun _ ↦ a, ?_, ?_⟩
    · ext ⟨j, hj⟩
      have hj0 : j = 0 := Fin.fin_one_eq_zero j
      subst hj0
      change L _ = yV ⟨0, hj⟩
      rw [hupd a, ha]
    · intro xC hxC
      let a' : α := xC ⟨k, hkU⟩
      have heq' : (fun i ↦ @dite α (i ∈ U) (Classical.propDecidable _)
          (fun hi ↦ xU ⟨i, hi⟩) (fun hi ↦ xC ⟨i, hi⟩)) = Function.update x₀ k a' := by
        rw [← hupd a']
        ext i
        by_cases hi : i ∈ U
        · simp [hi]
        · have hi' : i ∈ Uᶜ := hi
          have hik : i = k := by rwa [hk, Set.mem_singleton_iff] at hi'
          subst hik; simp [hi, a']
      have h1 := congrFun hxC ⟨0, hVu ▸ Set.mem_univ 0⟩
      change L _ = z₀ at h1
      rw [heq'] at h1
      have ha' : a' = a := ha_u a' h1
      ext ⟨i, hi⟩
      have hi' : i ∈ Uᶜ := hi
      have hik : i = k := by rwa [hk, Set.mem_singleton_iff] at hi'
      subst hik
      exact ha'

/-- A single code `M ⊆ Fin (s + 1) → α` is `MDS(1, s + 1)` if and only if it is `hypercubeGraph L`
for an $s$-dimensional Latin hypercube `L`. -/
theorem isMDSCode_one_hypercubeGraph_iff {s : ℕ} {α : Type*} (L : (Fin s → α) → α) :
    Coding.IsMDSCode 1 (hypercubeGraph L) ↔ IsLatinHypercube L := by
  let e : Fin (s + 1) ≃ Fin s ⊕ Fin 1 :=
    { toFun := Fin.lastCases (Sum.inr 0) Sum.inl
      invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last s)
      left_inv k := Fin.lastCases (by simp) (fun i ↦ by simp) k
      right_inv p := by
        cases p with
        | inl i => simp
        | inr j => fin_cases j; simp }
  have heq : hypercubeGraph L =
      (fun z k ↦ z (e k)) '' jointGraph (fun _ : Fin 1 ↦ L) := by
    ext y
    simp only [mem_hypercubeGraph, Set.mem_image, mem_jointGraph]
    constructor
    · intro hy
      refine ⟨fun p ↦ y (e.symm p), fun j ↦ ?_, by ext k; simp⟩
      fin_cases j
      simpa [e, Fin.lastCases_last] using hy.symm
    · rintro ⟨w, hw, rfl⟩
      simpa [e, Fin.lastCases_last] using (hw 0).symm
  rw [heq, reindex_isMDSCode_iff]
  exact (isMDSCode_jointGraph_iff (fun _ : Fin 1 ↦ L)).trans
    (areMutuallyOrthogonalHypercubes_finOne_iff L)

private lemma ncard_compl_range_castSucc (s : ℕ) :
    (Set.range (Fin.castSucc : Fin s → Fin (s + 1)))ᶜ.ncard = 1 := by
  have hceq : (Set.range (Fin.castSucc : Fin s → Fin (s + 1)))ᶜ = {Fin.last s} := by
    ext k; refine Fin.lastCases (by simp) (fun i ↦ by simp) k
  rw [hceq, Set.ncard_singleton]

private noncomputable def mdsCodeOneToFun {s : ℕ} {α : Type*}
    (M : {M : Set (Fin (s + 1) → α) // Coding.IsMDSCode 1 M}) : (Fin s → α) → α :=
  fun x ↦
    Classical.choose
      (((Coding.isMDSCode_iff 1 M.1).mp M.2).2 _ (ncard_compl_range_castSucc s)
        (fun k ↦ x ⟨k.1.val, by
          rcases k.2 with ⟨i, hi⟩; rw [← hi, Fin.val_castSucc]; exact i.isLt⟩))
      (Fin.last s)

private lemma hypercubeGraph_mdsCodeOneToFun {s : ℕ} {α : Type*}
    (M : {M : Set (Fin (s + 1) → α) // Coding.IsMDSCode 1 M}) :
    hypercubeGraph (mdsCodeOneToFun M) = M.1 := by
  ext y
  rw [mem_hypercubeGraph]
  let x : Fin s → α := fun i ↦ y i.castSucc
  let hex := ((Coding.isMDSCode_iff 1 M.1).mp M.2).2 _ (ncard_compl_range_castSucc s)
    (fun k ↦ x ⟨k.1.val, by
      rcases k.2 with ⟨i, hi⟩; rw [← hi, Fin.val_castSucc]; exact i.isLt⟩)
  have hspec := Classical.choose_spec hex
  let w := Classical.choose hex
  constructor
  · intro hy
    have hyw : y = w := by
      ext k
      refine Fin.lastCases hy.symm (fun i ↦ ?_) k
      exact (hspec.1.2 ⟨i.castSucc, ⟨i, rfl⟩⟩).symm
    exact hyw ▸ hspec.1.1
  · intro hy
    have hyw : y = w := hspec.2 y ⟨hy, fun ⟨_, hk⟩ ↦ by rcases hk with ⟨_, rfl⟩; rfl⟩
    exact (congrFun hyw (Fin.last s)).symm

/-- Canonical equivalence between bundled $s$-dimensional Latin hypercubes `LatinHypercube s α`
and `IsMDSCode 1` codes inside `Fin (s + 1) → α`. -/
noncomputable def LatinHypercube.equivMDSCodeOne {s : ℕ} {α : Type*} :
    LatinHypercube s α ≃ {M : Set (Fin (s + 1) → α) // Coding.IsMDSCode 1 M} where
  toFun L := ⟨hypercubeGraph L, (isMDSCode_one_hypercubeGraph_iff L).mpr L.isLatinHypercube⟩
  invFun M := ⟨mdsCodeOneToFun M,
    isLatinHypercube_iff.mp
      ((isMDSCode_one_hypercubeGraph_iff _).mp ((hypercubeGraph_mdsCodeOneToFun M).symm ▸ M.2))⟩
  left_inv L := by
    ext x
    let M : {M : Set (Fin (s + 1) → α) // Coding.IsMDSCode 1 M} :=
      ⟨hypercubeGraph L, (isMDSCode_one_hypercubeGraph_iff L).mpr L.isLatinHypercube⟩
    let y : Fin (s + 1) → α := Fin.snoc x (L x)
    have hyM : y ∈ M.1 := by
      simp [M, y]
    rw [← hypercubeGraph_mdsCodeOneToFun M, mem_hypercubeGraph] at hyM
    simpa [y] using hyM
  right_inv M := Subtype.ext (hypercubeGraph_mdsCodeOneToFun M)

@[simp]
theorem LatinHypercube.equivMDSCodeOne_apply {s : ℕ} {α : Type*} (L : LatinHypercube s α) :
    (L.equivMDSCodeOne : Set (Fin (s + 1) → α)) = hypercubeGraph L :=
  (rfl)

/-- For `s = 2`, a family of `LatinSquare` tables satisfies `AreMutuallyOrthogonalHypercubes` if
and only if it is a system of mutually orthogonal Latin squares
(`LatinSquare.AreMutuallyOrthogonal`). -/
theorem areMutuallyOrthogonalHypercubes_finTwo_iff {ι : Type*} {α : Type*}
    (L : ι → LatinSquare α) :
    AreMutuallyOrthogonalHypercubes (fun j x ↦ L j (x (0 : Fin 2)) (x (1 : Fin 2))) ↔
      AreMutuallyOrthogonal L := by
  classical
  rw [areMutuallyOrthogonal_iff]
  constructor
  · intro h j₁ j₂ hj
    rw [orthogonal_iff]
    let U : Set (Fin 2) := ∅
    let V : Set ι := {j₁, j₂}
    have hUV : Uᶜ.ncard = V.ncard := by
      have hUc : Uᶜ.ncard = 2 := by simp [U]
      exact hUc.trans (Set.ncard_pair hj).symm
    have hbij := h U V (by simp [V]) hUV (fun i ↦ False.elim i.2)
    let eC : (α × α) ≃ (↥Uᶜ → α) :=
      { toFun p i := if i.1 = 0 then p.1 else p.2
        invFun xC := (xC ⟨0, by simp [U]⟩, xC ⟨1, by simp [U]⟩)
        left_inv p := by ext <;> simp
        right_inv xC := by ext ⟨i, _⟩; fin_cases i <;> simp }
    let eV : (V → α) ≃ (α × α) :=
      { toFun yV := (yV ⟨j₁, by simp [V]⟩, yV ⟨j₂, by simp [V]⟩)
        invFun p j := if j.1 = j₁ then p.1 else p.2
        left_inv yV := by
          ext ⟨j, hjV⟩
          rcases (by simpa [V] using hjV : j = j₁ ∨ j = j₂) with rfl | rfl
          · simp
          · simp [hj.symm]
        right_inv p := by ext <;> simp [hj.symm] }
    have hcomp : (fun p : α × α ↦ (L j₁ p.1 p.2, L j₂ p.1 p.2)) =
        eV ∘ (fun (xC : ↥Uᶜ → α) (j : V) ↦
          L j.1 (@dite α ((0 : Fin 2) ∈ U) (Classical.propDecidable _)
            (fun hi ↦ False.elim hi) (fun hi ↦ xC ⟨0, hi⟩))
            (@dite α ((1 : Fin 2) ∈ U) (Classical.propDecidable _)
              (fun hi ↦ False.elim hi) (fun hi ↦ xC ⟨1, hi⟩))) ∘ eC := by
      ext p <;> simp [eV, eC, U]
    rw [hcomp]
    exact eV.bijective.comp (hbij.comp eC.bijective)
  · intro h U V hVfin hUV xU
    have hUsum := Set.ncard_add_ncard_compl U
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hUsum
    rcases (show Uᶜ.ncard = 0 ∨ Uᶜ.ncard = 1 ∨ Uᶜ.ncard = 2 by omega) with h0 | h1 | h2
    · exact bijective_of_empty ((Set.ncard_eq_zero (Set.toFinite Uᶜ)).mp h0)
        ((Set.ncard_eq_zero hVfin).mp (hUV.symm.trans h0)) _
    · obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp h1
      obtain ⟨j₀, hj₀⟩ := Set.ncard_eq_one.mp (hUV.symm.trans h1)
      have hUeq : U = {k}ᶜ := by rw [← compl_compl U, hk]
      have hkU : k ∉ U := by rw [hUeq]; simp
      let eC : (↥Uᶜ → α) ≃ α :=
        { toFun xC := xC ⟨k, hkU⟩
          invFun a _ := a
          left_inv xC := by
            ext ⟨i, hi⟩
            have hik : i = k := by rwa [hk, Set.mem_singleton_iff] at hi
            subst hik; rfl
          right_inv _ := rfl }
      let eV : α ≃ (V → α) :=
        { toFun z _ := z
          invFun yV := yV ⟨j₀, by rw [hj₀]; exact Set.mem_singleton j₀⟩
          left_inv _ := rfl
          right_inv yV := by
            ext ⟨j, hj⟩
            have hj' : j = j₀ := by rwa [hj₀, Set.mem_singleton_iff] at hj
            subst hj'; rfl }
      rw [Function.bijective_iff_existsUnique]
      intro yV
      fin_cases k
      · have h0notU : (0 : Fin 2) ∉ U := hkU
        have h1U : (1 : Fin 2) ∈ U := by rw [hUeq]; decide
        obtain ⟨a, ha, ha_u⟩ := ((L j₀).col_bijective (xU ⟨1, h1U⟩)).existsUnique (eV.symm yV)
        refine ⟨eC.symm a, ?_, ?_⟩
        · ext ⟨j, hj⟩
          have hj' : j = j₀ := by rwa [hj₀, Set.mem_singleton_iff] at hj
          subst hj'; dsimp [eC]; simpa [h0notU, h1U, eV] using ha
        · intro xC hxC
          have hx1 := congrFun hxC ⟨j₀, by rw [hj₀]; exact Set.mem_singleton j₀⟩
          have ha' : xC ⟨0, h0notU⟩ = a :=
            ha_u (xC ⟨0, h0notU⟩) (by simpa [h0notU, h1U, eV] using hx1)
          exact eC.injective (by simpa [eC] using ha')
      · have h1notU : (1 : Fin 2) ∉ U := hkU
        have h0U : (0 : Fin 2) ∈ U := by rw [hUeq]; decide
        obtain ⟨a, ha, ha_u⟩ := ((L j₀).row_bijective (xU ⟨0, h0U⟩)).existsUnique (eV.symm yV)
        refine ⟨eC.symm a, ?_, ?_⟩
        · ext ⟨j, hj⟩
          have hj' : j = j₀ := by rwa [hj₀, Set.mem_singleton_iff] at hj
          subst hj'; dsimp [eC]; simpa [h1notU, h0U, eV] using ha
        · intro xC hxC
          have hx1 := congrFun hxC ⟨j₀, by rw [hj₀]; exact Set.mem_singleton j₀⟩
          have ha' : xC ⟨1, h1notU⟩ = a :=
            ha_u (xC ⟨1, h1notU⟩) (by simpa [h1notU, h0U, eV] using hx1)
          exact eC.injective (by simpa [eC] using ha')
    · have hUcard : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp (by omega)
      obtain ⟨j₁, j₂, hj₁₂, hVeq⟩ := Set.ncard_eq_two.mp (hUV.symm.trans h2)
      have horth := orthogonal_iff.mp (h hj₁₂)
      let eC : (↥Uᶜ → α) ≃ (α × α) :=
        { toFun xC := (xC ⟨0, by simp [hUcard]⟩, xC ⟨1, by simp [hUcard]⟩)
          invFun p i := if i.1 = 0 then p.1 else p.2
          left_inv xC := by ext ⟨i, _⟩; fin_cases i <;> simp
          right_inv p := by ext <;> simp }
      let eV : (α × α) ≃ (V → α) :=
        { toFun p j := if j.1 = j₁ then p.1 else p.2
          invFun yV := (yV ⟨j₁, by rw [hVeq]; simp⟩, yV ⟨j₂, by rw [hVeq]; simp⟩)
          left_inv p := by ext <;> simp [hj₁₂.symm]
          right_inv yV := by
            ext ⟨j, hjV⟩
            rcases (by rwa [hVeq, Set.mem_insert_iff, Set.mem_singleton_iff] at hjV :
                j = j₁ ∨ j = j₂) with rfl | rfl
            · simp
            · simp [hj₁₂.symm] }
      have hcomp : (fun (xC : ↥Uᶜ → α) (j : V) ↦
          L j.1 (@dite α ((0 : Fin 2) ∈ U) (Classical.propDecidable _)
            (fun hi ↦ xU ⟨0, hi⟩) (fun hi ↦ xC ⟨0, hi⟩))
            (@dite α ((1 : Fin 2) ∈ U) (Classical.propDecidable _)
              (fun hi ↦ xU ⟨1, hi⟩) (fun hi ↦ xC ⟨1, hi⟩))) =
          eV ∘ (fun p : α × α ↦ (L j₁ p.1 p.2, L j₂ p.1 p.2)) ∘ eC := by
        ext xC ⟨j, hjV⟩
        rcases (by rwa [hVeq, Set.mem_insert_iff, Set.mem_singleton_iff] at hjV :
            j = j₁ ∨ j = j₂) with rfl | rfl
        · simp [eV, eC, hUcard]
        · simp [eV, eC, hj₁₂.symm, hUcard]
      rw [hcomp]
      exact eV.bijective.comp (horth.comp eC.bijective)

/-- In dimension `s = 2`, every component of an `AreMutuallyOrthogonalHypercubes` family is a
Latin square. -/
theorem AreMutuallyOrthogonalHypercubes.isLatinSquare_of_finTwo {ι : Type*}
    {α : Type*} {L : ι → (Fin 2 → α) → α} (h : AreMutuallyOrthogonalHypercubes L) (j : ι) :
    IsLatinSquare (fun x y ↦ L j ![x, y]) :=
  isLatinHypercube_finTwo_iff.mp (h.isLatinHypercube j)

end EthierMullen

/-! ### Concrete witnesses over `ZMod 5` -/

section Witnesses

private lemma zmodFive_linear_weight :
    ∀ a b c : ZMod 5, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
      3 ≤ ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) + (if c ≠ 0 then 1 else 0)) +
        ((if a + b + c ≠ 0 then 1 else 0) + (if a + 2 * b + 3 * c ≠ 0 then 1 else 0)) := by
  decide

/-- Positive witness (`ZMod 5` linear pair `x₀ + x₁ + x₂` and `x₀ + 2 * x₁ + 3 * x₂`) and negative
witness (`(L₀, L₀)`) for `AreMutuallyOrthogonalHypercubes` in dimension `3`. -/
theorem exists_areMutuallyOrthogonalHypercubes_and_not_zmodFive :
    (∃ L : Fin 2 → (Fin 3 → ZMod 5) → ZMod 5, AreMutuallyOrthogonalHypercubes L) ∧
      ∃ L : Fin 2 → (Fin 3 → ZMod 5) → ZMod 5, ¬ AreMutuallyOrthogonalHypercubes L := by
  let L₀ : (Fin 3 → ZMod 5) → ZMod 5 := fun x ↦ x 0 + x 1 + x 2
  let L₁ : (Fin 3 → ZMod 5) → ZMod 5 := fun x ↦ x 0 + 2 * x 1 + 3 * x 2
  let L : Fin 2 → (Fin 3 → ZMod 5) → ZMod 5 := ![L₀, L₁]
  let Ldup : Fin 2 → (Fin 3 → ZMod 5) → ZMod 5 := ![L₀, L₀]
  have hpos : AreMutuallyOrthogonalHypercubes L := by
    rw [← isMDSCode_jointGraph_iff]
    have hdist : ∀ z₁ ∈ jointGraph L, ∀ z₂ ∈ jointGraph L, z₁ ≠ z₂ →
        Fintype.card (Fin 2) + 1 ≤ hammingDist z₁ z₂ := by
      intro z₁ hz₁ z₂ hz₂ hne
      let a : ZMod 5 := z₁ (Sum.inl 0) - z₂ (Sum.inl 0)
      let b : ZMod 5 := z₁ (Sum.inl 1) - z₂ (Sum.inl 1)
      let c : ZMod 5 := z₁ (Sum.inl 2) - z₂ (Sum.inl 2)
      have habc : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
        rintro ⟨ha, hb, hc⟩
        have hinl : (fun i ↦ z₁ (Sum.inl i)) = (fun i ↦ z₂ (Sum.inl i)) := by
          ext i; fin_cases i
          · exact sub_eq_zero.mp ha
          · exact sub_eq_zero.mp hb
          · exact sub_eq_zero.mp hc
        apply hne
        ext p
        cases p with
        | inl i => exact congrFun hinl i
        | inr j => rw [mem_jointGraph.mp hz₁ j, mem_jointGraph.mp hz₂ j, hinl]
      have hr0 : z₁ (Sum.inr 0) - z₂ (Sum.inr 0) = a + b + c := by
        rw [mem_jointGraph.mp hz₁ 0, mem_jointGraph.mp hz₂ 0]
        change L₀ (fun i ↦ z₁ (Sum.inl i)) - L₀ (fun i ↦ z₂ (Sum.inl i)) = a + b + c
        dsimp only [L₀, a, b, c]; ring
      have hr1 : z₁ (Sum.inr 1) - z₂ (Sum.inr 1) = a + 2 * b + 3 * c := by
        rw [mem_jointGraph.mp hz₁ 1, mem_jointGraph.mp hz₂ 1]
        change L₁ (fun i ↦ z₁ (Sum.inl i)) - L₁ (fun i ↦ z₂ (Sum.inl i)) = a + 2 * b + 3 * c
        dsimp only [L₁, a, b, c]; ring
      have hsub (x y : ZMod 5) : (if x ≠ y then 1 else 0) = if x - y ≠ 0 then 1 else 0 :=
        if_congr sub_ne_zero.symm rfl rfl
      rw [hammingDist, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_three,
        Fin.sum_univ_two, hsub (z₁ (Sum.inl 0)), hsub (z₁ (Sum.inl 1)), hsub (z₁ (Sum.inl 2)),
        hsub (z₁ (Sum.inr 0)), hsub (z₁ (Sum.inr 1)), hr0, hr1]
      exact zmodFive_linear_weight a b c habc
    rw [Coding.isMDSCode_iff_ncard_eq (by simp) hdist]
    have himg : jointGraph L =
        (fun x : Fin 3 → ZMod 5 ↦ Sum.elim x (fun j ↦ L j x)) '' Set.univ := by
      ext z
      simp only [mem_jointGraph, Set.mem_image, Set.mem_univ, true_and]
      refine ⟨fun hz ↦ ⟨fun i ↦ z (Sum.inl i), funext fun p ↦ ?_⟩, ?_⟩
      · cases p with
        | inl _ => rfl
        | inr j => exact (hz j).symm
      · rintro ⟨x, rfl⟩ _
        rfl
    rw [himg, Set.ncard_image_of_injective _ (fun x₁ x₂ h12 ↦
      funext fun i ↦ congrFun h12 (Sum.inl i)), Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  refine ⟨⟨L, hpos⟩, ⟨Ldup, fun hneg ↦ ?_⟩⟩
  let U : Set (Fin 3) := {0}
  let V : Set (Fin 2) := Set.univ
  have hUV : Uᶜ.ncard = V.ncard := by
    have hUc : Uᶜ = {1, 2} := by ext i; fin_cases i <;> simp [U]
    rw [hUc, Set.ncard_pair (by decide), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hbij := hneg U V (Set.toFinite V) hUV (fun _ ↦ 0)
  obtain ⟨_, hx⟩ := hbij.surjective (fun j ↦ if j.1 = 0 then 0 else 1)
  have h0 := congrFun hx ⟨0, Set.mem_univ 0⟩
  have h1 := congrFun hx ⟨1, Set.mem_univ 1⟩
  have heq : (0 : ZMod 5) = 1 := h0.symm.trans h1
  revert heq
  decide

end Witnesses

end LatinSquare
