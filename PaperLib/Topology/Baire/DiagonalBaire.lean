module

public import PaperLib.Topology.Baire.DiagonalBaireFamily
public import PaperLib.Topology.Baire.NormalSquareFunctor
public import PaperLib.Topology.Baire.SemiNbhdDiag
public import PaperLib.Topology.Baire.SemiregularCDPBaire
public import PaperLib.Topology.Separation.Semiregular

import PaperLib.Topology.Baire.BanachCategory

/-!
# $\Delta(\mathfrak{Q})$-Baire and $\Delta(\mathfrak{Q})$-Nonmeager Spaces

This module defines $\Delta(\mathsf{O}(\mathfrak{S}(X)); \mathfrak{Q})$-nonmeager and
$\Delta(\mathsf{O}(\mathfrak{S}(X)); \mathfrak{Q})$-Baire spaces together with their standard
specializations ($\Delta$, $\Delta_h$, $\Delta_s$, ${}^v\Delta$, ${}^c\Delta$, ${}^c\Delta_+$,
${}^+\Delta_\alpha$, and ${}^c\Delta_\alpha$), characterizes them via open Baire subspaces and
homogeneity, characterizes meager quasi-regular spaces via refining open covers and nowhere-dense
diagonal semi-neighborhood sequences, deduces nonmeagerness and Baireness on quasi-regular
spaces, and establishes dense-subspace permanence theorems.

## Main declarations

- `IsDiagOpNonmeager`, `IsDiagOpBaire`, `IsDiagNonmeager`, `IsDiagBaire`, `IsDiagHNonmeager`,
  `IsDiagHBaire`, `IsDiagSNonmeager`, `IsDiagSBaire`, `IsDiagVertNonmeager`, `IsDiagVertBaire`,
  `IsDiagClosNonmeager`, `IsDiagClosBaire`, `IsDiagPlusClosNonmeager`, `IsDiagPlusClosBaire`,
  `IsDiagOrdinalNonmeager`, `IsDiagOrdinalBaire`, `IsDiagClosOrdinalNonmeager`,
  `IsDiagClosOrdinalBaire`.
- `isDiagOpNonmeager_diagPlus_iff_two`, `isDiagOpBaire_diagPlus_iff_two`,
  `isDiagOpNonmeager_id_iff_exists_isOpen_isDiagOpBaire`,
  `isDiagOpBaire_id_iff_isDiagOpNonmeager_of_isTopologicallyHomogeneous`,
  `isDiagOpNonmeager_diagIter_nat_iff_exists_isOpen_isDiagOpBaire`,
  `isDiagOpBaire_diagIter_nat_iff_isDiagOpNonmeager_of_isTopologicallyHomogeneous`,
  `isDiagOpNonmeager_iff_exists_isOpen_isDiagOpBaire_of_isQuasiregularSpace`,
  `isDiagOpBaire_iff_isDiagOpNonmeager_of_isQuasiregularSpace_of_isTopologicallyHomogeneous`.
- `isMeagre_iff_exists_disjoint_closure_disjoint_pointwiseFinite_seq`,
  `exists_isNowhereDense_semiNbhdDiag_seq_of_isMeagre`,
  `isDiagFamilyNonmeager_imp_not_isMeagre_of_isQuasiregularSpace`,
  `isDiagFamilyBaire_imp_baireSpace_of_isQuasiregularSpace`.
- `IsDiagNonmeager.of_dense`, `IsDiagVertNonmeager.of_dense`, `IsDiagClosNonmeager.of_dense`,
  `IsDiagPlusClosNonmeager.of_dense`, `IsDiagOrdinalNonmeager.of_dense`,
  `IsDiagClosOrdinalNonmeager.of_dense`, `IsRegularOpen.subset_of_dense_slice`,
  `IsDiagSNonmeager.of_dense_of_forall_isSemiregularAt`,
  `IsDiagSNonmeager.of_dense_of_isSemiregularSpace`.

## Axioms

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Set Filter Topology

namespace TopologicalSpace

universe u

/-! ### $\Delta(\mathfrak{Q})$-Baire and $\Delta(\mathfrak{Q})$-Nonmeager Spaces -/

section DiagonalBaireSpaces

/-- A space $X$ is *$\Delta(\mathsf{O}(\mathfrak{S}(X)); \mathfrak{Q})$-nonmeager* if it is
$\Delta(\mathsf{O}(\mathfrak{S}(X)); \mathfrak{Q})$-nonmeager as a relation family. -/
def IsDiagOpNonmeager (X : Type u) [TopologicalSpace X]
    (op : Set (Set (X × X)) → Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) : Prop :=
  IsDiagFamilyNonmeager X (op (semiNbhdDiagSet X)) 𝔔

/-- A space $X$ is *$\Delta(\mathsf{O}(\mathfrak{S}(X)); \mathfrak{Q})$-Baire* if it is
$\Delta(\mathsf{O}(\mathfrak{S}(X)); \mathfrak{Q})$-Baire as a relation family. -/
def IsDiagOpBaire (X : Type u) [TopologicalSpace X]
    (op : Set (Set (X × X)) → Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) : Prop :=
  IsDiagFamilyBaire X (op (semiNbhdDiagSet X)) 𝔔

/-- A space $X$ is *$\Delta$-nonmeager* if it is
$\Delta(\mathfrak{S}(X); \mathfrak{Q}_d)$-nonmeager. -/
def IsDiagNonmeager (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyNonmeager X (semiNbhdDiagSet X) nsfDense.{u}

/-- A space $X$ is *$\Delta$-Baire* if it is $\Delta(\mathfrak{S}(X); \mathfrak{Q}_d)$-Baire. -/
def IsDiagBaire (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyBaire X (semiNbhdDiagSet X) nsfDense.{u}

/-- A space $X$ is *$\Delta_h$-nonmeager* if it is
$\Delta(\mathfrak{S}(X); \mathfrak{Q}_h)$-nonmeager. -/
def IsDiagHNonmeager (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyNonmeager X (semiNbhdDiagSet X) nsfHoriz.{u}

/-- A space $X$ is *$\Delta_h$-Baire* if it is $\Delta(\mathfrak{S}(X); \mathfrak{Q}_h)$-Baire. -/
def IsDiagHBaire (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyBaire X (semiNbhdDiagSet X) nsfHoriz.{u}

/-- A space $X$ is *$\Delta_s$-nonmeager* if it is
$\Delta(\mathfrak{S}(X); \mathfrak{Q}_s)$-nonmeager. -/
def IsDiagSNonmeager (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyNonmeager X (semiNbhdDiagSet X) nsfSection.{u}

/-- A space $X$ is *$\Delta_s$-Baire* if it is $\Delta(\mathfrak{S}(X); \mathfrak{Q}_s)$-Baire. -/
def IsDiagSBaire (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyBaire X (semiNbhdDiagSet X) nsfSection.{u}

/-- A space $X$ is *${}^v\Delta$-nonmeager* if it is
$\Delta(\mathsf{P}^v(\mathfrak{S}(X)); \mathfrak{Q}_d)$-nonmeager. -/
def IsDiagVertNonmeager (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyNonmeager X (diagVert (semiNbhdDiagSet X)) nsfDense.{u}

/-- A space $X$ is *${}^v\Delta$-Baire* if it is
$\Delta(\mathsf{P}^v(\mathfrak{S}(X)); \mathfrak{Q}_d)$-Baire. -/
def IsDiagVertBaire (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyBaire X (diagVert (semiNbhdDiagSet X)) nsfDense.{u}

/-- A space $X$ is *${}^c\Delta$-nonmeager* if it is
$\Delta(\mathsf{P}^c(\mathfrak{S}(X)); \mathfrak{Q}_d)$-nonmeager. -/
def IsDiagClosNonmeager (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyNonmeager X (diagClos (semiNbhdDiagSet X)) nsfDense.{u}

/-- A space $X$ is *${}^c\Delta$-Baire* if it is
$\Delta(\mathsf{P}^c(\mathfrak{S}(X)); \mathfrak{Q}_d)$-Baire. -/
def IsDiagClosBaire (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyBaire X (diagClos (semiNbhdDiagSet X)) nsfDense.{u}

/-- A space $X$ is *${}^c\Delta_+$-nonmeager* if it is
$\Delta(\mathsf{P}_+^c(\mathfrak{S}(X)); \mathfrak{Q}_d)$-nonmeager. -/
def IsDiagPlusClosNonmeager (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyNonmeager X (diagPlusClos (semiNbhdDiagSet X)) nsfDense.{u}

/-- A space $X$ is *${}^c\Delta_+$-Baire* if it is
$\Delta(\mathsf{P}_+^c(\mathfrak{S}(X)); \mathfrak{Q}_d)$-Baire. -/
def IsDiagPlusClosBaire (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyBaire X (diagPlusClos (semiNbhdDiagSet X)) nsfDense.{u}

/-- A space $X$ is *${}^+\Delta_\alpha$-nonmeager* if it is
$\Delta(\mathsf{P}_\alpha(\mathfrak{S}(X)); \mathfrak{Q}_d)$-nonmeager. -/
def IsDiagOrdinalNonmeager (α : Ordinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyNonmeager X (diagIter α (semiNbhdDiagSet X)) nsfDense.{u}

/-- A space $X$ is *${}^+\Delta_\alpha$-Baire* if it is
$\Delta(\mathsf{P}_\alpha(\mathfrak{S}(X)); \mathfrak{Q}_d)$-Baire. -/
def IsDiagOrdinalBaire (α : Ordinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyBaire X (diagIter α (semiNbhdDiagSet X)) nsfDense.{u}

/-- A space $X$ is *${}^c\Delta_\alpha$-nonmeager* if it is
$\Delta(\mathsf{P}_\alpha^c(\mathfrak{S}(X)); \mathfrak{Q}_d)$-nonmeager. -/
def IsDiagClosOrdinalNonmeager (α : Ordinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyNonmeager X (diagClosIter α (semiNbhdDiagSet X)) nsfDense.{u}

/-- A space $X$ is *${}^c\Delta_\alpha$-Baire* if it is
$\Delta(\mathsf{P}_\alpha^c(\mathfrak{S}(X)); \mathfrak{Q}_d)$-Baire. -/
def IsDiagClosOrdinalBaire (α : Ordinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  IsDiagFamilyBaire X (diagClosIter α (semiNbhdDiagSet X)) nsfDense.{u}

variable {X : Type u} [TopologicalSpace X]

@[simp, grind =]
theorem isDiagOpNonmeager_iff {op : Set (Set (X × X)) → Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} :
    IsDiagOpNonmeager X op 𝔔 ↔ IsDiagFamilyNonmeager X (op (semiNbhdDiagSet X)) 𝔔 := by rfl

@[simp, grind =]
theorem isDiagOpBaire_iff {op : Set (Set (X × X)) → Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} :
    IsDiagOpBaire X op 𝔔 ↔ IsDiagFamilyBaire X (op (semiNbhdDiagSet X)) 𝔔 := by rfl

@[simp, grind =]
theorem isDiagNonmeager_iff :
    IsDiagNonmeager X ↔ IsDiagFamilyNonmeager X (semiNbhdDiagSet X) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagBaire_iff :
    IsDiagBaire X ↔ IsDiagFamilyBaire X (semiNbhdDiagSet X) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagHNonmeager_iff :
    IsDiagHNonmeager X ↔ IsDiagFamilyNonmeager X (semiNbhdDiagSet X) nsfHoriz.{u} := by rfl

@[simp, grind =]
theorem isDiagHBaire_iff :
    IsDiagHBaire X ↔ IsDiagFamilyBaire X (semiNbhdDiagSet X) nsfHoriz.{u} := by rfl

@[simp, grind =]
theorem isDiagSNonmeager_iff :
    IsDiagSNonmeager X ↔ IsDiagFamilyNonmeager X (semiNbhdDiagSet X) nsfSection.{u} := by rfl

@[simp, grind =]
theorem isDiagSBaire_iff :
    IsDiagSBaire X ↔ IsDiagFamilyBaire X (semiNbhdDiagSet X) nsfSection.{u} := by rfl

@[simp, grind =]
theorem isDiagVertNonmeager_iff :
    IsDiagVertNonmeager X ↔
      IsDiagFamilyNonmeager X (diagVert (semiNbhdDiagSet X)) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagVertBaire_iff :
    IsDiagVertBaire X ↔
      IsDiagFamilyBaire X (diagVert (semiNbhdDiagSet X)) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagClosNonmeager_iff :
    IsDiagClosNonmeager X ↔
      IsDiagFamilyNonmeager X (diagClos (semiNbhdDiagSet X)) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagClosBaire_iff :
    IsDiagClosBaire X ↔
      IsDiagFamilyBaire X (diagClos (semiNbhdDiagSet X)) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagPlusClosNonmeager_iff :
    IsDiagPlusClosNonmeager X ↔
      IsDiagFamilyNonmeager X (diagPlusClos (semiNbhdDiagSet X)) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagPlusClosBaire_iff :
    IsDiagPlusClosBaire X ↔
      IsDiagFamilyBaire X (diagPlusClos (semiNbhdDiagSet X)) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagOrdinalNonmeager_iff {α : Ordinal.{u}} :
    IsDiagOrdinalNonmeager α X ↔
      IsDiagFamilyNonmeager X (diagIter α (semiNbhdDiagSet X)) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagOrdinalBaire_iff {α : Ordinal.{u}} :
    IsDiagOrdinalBaire α X ↔
      IsDiagFamilyBaire X (diagIter α (semiNbhdDiagSet X)) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagClosOrdinalNonmeager_iff {α : Ordinal.{u}} :
    IsDiagClosOrdinalNonmeager α X ↔
      IsDiagFamilyNonmeager X (diagClosIter α (semiNbhdDiagSet X)) nsfDense.{u} := by rfl

@[simp, grind =]
theorem isDiagClosOrdinalBaire_iff {α : Ordinal.{u}} :
    IsDiagClosOrdinalBaire α X ↔
      IsDiagFamilyBaire X (diagClosIter α (semiNbhdDiagSet X)) nsfDense.{u} := by rfl

/-- Coincidence of $\mathsf{P}_+(\mathfrak{S}(X))$ and $\mathsf{P}_2(\mathfrak{S}(X))$
for $\Delta$-nonmeagerness and $\Delta$-Baireness. -/
theorem isDiagOpNonmeager_diagPlus_iff_two (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagOpNonmeager X diagPlus 𝔔 ↔ IsDiagOpNonmeager X (diagIter 2) 𝔔 := by
  simp [IsDiagOpNonmeager, diagPlus_semiNbhdDiagSet_eq_diagIter_two]

theorem isDiagOpBaire_diagPlus_iff_two (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagOpBaire X diagPlus 𝔔 ↔ IsDiagOpBaire X (diagIter 2) 𝔔 := by
  simp [IsDiagOpBaire, diagPlus_semiNbhdDiagSet_eq_diagIter_two]

private lemma exists_isOpen_nonempty_subset_diagClosSeqEval_of_isQuasiregularSpace
    (hqr : IsQuasiregularSpace X) {U O : Set X} (hUo : IsOpen U) (hOo : IsOpen O)
    (hOne : O.Nonempty) (hOU : O ⊆ U) (k : ℕ) (T : Ordinal.{u} → Set (U × U))
    (hT : ∀ α < ((k + 1 : ℕ) : Ordinal.{u}), T α ∈ semiNbhdDiagSet U) :
    ∃ (W : Set X) (S : Ordinal.{u} → Set (X × X)),
      IsOpen W ∧ W.Nonempty ∧ W ⊆ O ∧
      (∀ α : Ordinal.{u}, S α ∈ semiNbhdDiagSet X) ∧
      ∀ x ∈ W, ∀ y ∈ W, (x, y) ∈ diagClosSeqEval ((k + 1 : ℕ) : Ordinal.{u}) S →
        ∃ hx : x ∈ U, ∃ hy : y ∈ U,
          (⟨x, hx⟩, ⟨y, hy⟩) ∈ diagClosSeqEval ((k + 1 : ℕ) : Ordinal.{u}) T := by
  classical
  let OpenSub := {W : Set X // IsOpen W ∧ W.Nonempty}
  have hW0ex : ∃ W : OpenSub, closure W.1 ⊆ O := by
    obtain ⟨W, hWo, hWne, hWcl⟩ := isQuasiregularSpace_iff.mp hqr O hOo hOne
    exact ⟨⟨W, hWo, hWne⟩, hWcl⟩
  have hWstep : ∀ W : OpenSub, ∃ W' : OpenSub, closure W'.1 ⊆ W.1 := fun W ↦ by
    obtain ⟨W', hW'o, hW'ne, hW'cl⟩ := isQuasiregularSpace_iff.mp hqr W.1 W.2.1 W.2.2
    exact ⟨⟨W', hW'o, hW'ne⟩, hW'cl⟩
  let Wseq : ℕ → OpenSub := Nat.rec hW0ex.choose (fun _ W ↦ (hWstep W).choose)
  have hW0sub : closure (Wseq 0).1 ⊆ O := hW0ex.choose_spec
  have hWsucc : ∀ m : ℕ, closure (Wseq (m + 1)).1 ⊆ (Wseq m).1 :=
    fun m ↦ (hWstep (Wseq m)).choose_spec
  have hWsubO : ∀ m : ℕ, (Wseq m).1 ⊆ O := fun m ↦ by
    induction m with
    | zero => exact subset_closure.trans hW0sub
    | succ m ih => exact (subset_closure.trans (hWsucc m)).trans ih
  have hWsubU : ∀ m : ℕ, (Wseq m).1 ⊆ U := fun m ↦ (hWsubO m).trans hOU
  let T' : ℕ → Set (U × U) :=
    fun m ↦ if _ : (m : Ordinal.{u}) < ((k + 1 : ℕ) : Ordinal.{u}) then T m else univ
  have hT' : ∀ m : ℕ, T' m ∈ semiNbhdDiagSet U := fun m ↦ by
    dsimp only [T']; split_ifs with hm
    · exact hT m hm
    · exact mem_semiNbhdDiagSet_iff.mpr isSemiNbhdDiag_univ
  have hT'eq : ∀ {m : ℕ}, m ≤ k → T' m = T m := fun {m} hm ↦ by
    dsimp only [T']; split_ifs with h
    · rfl
    · exact absurd (Nat.cast_lt.mpr (Nat.lt_succ_of_le hm)) h
  let S_nat : ℕ → Set (X × X) := fun m ↦
    {p : X × X | (∃ hx : p.1 ∈ U, ∃ hy : p.2 ∈ U,
        p.1 ∈ (Wseq m).1 ∧ p.2 ∈ (Wseq m).1 ∧ (⟨p.1, hx⟩, ⟨p.2, hy⟩) ∈ T' m) ∨
      (p.1 ∉ closure (Wseq (m + 1)).1 ∧ p.2 ∉ closure (Wseq (m + 1)).1)}
  have hS_nat : ∀ m : ℕ, S_nat m ∈ semiNbhdDiagSet X := fun m ↦
    mem_semiNbhdDiagSet_iff.mpr (isSemiNbhdDiag_iff_mem_nhds.mpr fun x ↦ by
      by_cases hxW : x ∈ (Wseq m).1
      · have hxU : x ∈ U := hWsubU m hxW
        obtain ⟨O₀, hO₀T, hO₀o, hxO₀⟩ := mem_nhds_iff.mp
          (isSemiNbhdDiag_iff_mem_nhds.mp (mem_semiNbhdDiagSet_iff.mp (hT' m)) ⟨x, hxU⟩)
        refine Filter.mem_of_superset
          (inter_mem ((Wseq m).2.1.mem_nhds hxW)
            ((hUo.isOpenEmbedding_subtypeVal.isOpenMap O₀ hO₀o).mem_nhds
              ⟨⟨x, hxU⟩, hxO₀, rfl⟩)) ?_
        rintro y ⟨hyW, ⟨u, huO₀, rfl⟩⟩
        rw [mem_diagSlice_iff]
        exact Or.inl ⟨hxU, u.2, hxW, hyW, mem_diagSlice_iff.mp (hO₀T huO₀)⟩
      · have hxnc : x ∉ closure (Wseq (m + 1)).1 := fun hxcl ↦ hxW (hWsucc m hxcl)
        refine Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hxnc) ?_
        intro y hync; rw [mem_diagSlice_iff]; exact Or.inr ⟨hxnc, hync⟩)
  let ordToNat : Ordinal.{u} → ℕ := Function.invFun (Nat.cast : ℕ → Ordinal.{u})
  let S : Ordinal.{u} → Set (X × X) := fun α ↦ S_nat (ordToNat α)
  have hSord : ∀ α : Ordinal.{u}, S α ∈ semiNbhdDiagSet X := fun α ↦ hS_nat _
  have hSnat_eq : ∀ m : ℕ, S (m : Ordinal.{u}) = S_nat m := fun m ↦ by
    simp [S, ordToNat, Function.leftInverse_invFun Nat.cast_injective m]
  have hind : ∀ j : ℕ, j ≤ k → ∀ x y : X,
      x ∈ (Wseq (j + 1)).1 → y ∈ (Wseq (j + 1)).1 →
      (x, y) ∈ diagClosSeqEval ((j + 1 : ℕ) : Ordinal.{u}) S →
      ∃ hx : x ∈ U, ∃ hy : y ∈ U,
        (⟨x, hx⟩, ⟨y, hy⟩) ∈ diagClosSeqEval ((j + 1 : ℕ) : Ordinal.{u}) T := by
    intro j; induction j with
    | zero =>
      intro h0 x y hxW hyW hxy
      rw [Nat.zero_add, Nat.cast_one, diagClosSeqEval_one, ← Nat.cast_zero, hSnat_eq 0] at hxy
      rw [Nat.zero_add, Nat.cast_one, diagClosSeqEval_one]
      have hxU : x ∈ U := hWsubU 1 hxW
      have hyU : y ∈ U := hWsubU 1 hyW
      refine ⟨hxU, hyU, mem_closure_iff.mpr fun O₁ hO₁o hxyO₁ ↦ ?_⟩
      let O' := Prod.map (Subtype.val : U → X) (Subtype.val : U → X) '' O₁
      have hO'o : IsOpen O' :=
        (hUo.isOpenEmbedding_subtypeVal.prodMap hUo.isOpenEmbedding_subtypeVal).isOpenMap
          O₁ hO₁o
      obtain ⟨⟨a, b⟩, ⟨⟨⟨u, v⟩, huvO₁, huv_eq⟩, haW, hbW⟩, habS⟩ :=
        mem_closure_iff.mp hxy (O' ∩ ((Wseq 1).1 ×ˢ (Wseq 1).1))
          (hO'o.inter ((Wseq 1).2.1.prod (Wseq 1).2.1))
          ⟨⟨(⟨x, hxU⟩, ⟨y, hyU⟩), hxyO₁, rfl⟩, hxW, hyW⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv_eq
      rcases habS with ⟨_, _, _, _, huvT⟩ | ⟨hanc, _⟩
      · exact ⟨(u, v), huvO₁, hT'eq h0 ▸ huvT⟩
      · exact absurd (subset_closure haW) hanc
    | succ j ih =>
      intro hjk x y hxW hyW hxy
      have hcast : ((j + 1 + 1 : ℕ) : Ordinal.{u}) = ((j + 1 : ℕ) : Ordinal.{u}) + 1 :=
        Nat.cast_add_one (j + 1)
      rw [hcast,
        diagClosSeqEval_add_one_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)),
        hSnat_eq (j + 1)] at hxy
      rw [hcast, diagClosSeqEval_add_one_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))]
      have hxU : x ∈ U := hWsubU (j + 2) hxW
      have hyU : y ∈ U := hWsubU (j + 2) hyW
      refine ⟨hxU, hyU, mem_closure_iff.mpr fun O₁ hO₁o hxyO₁ ↦ ?_⟩
      let O' := Prod.map (Subtype.val : U → X) (Subtype.val : U → X) '' O₁
      have hO'o : IsOpen O' :=
        (hUo.isOpenEmbedding_subtypeVal.prodMap hUo.isOpenEmbedding_subtypeVal).isOpenMap
          O₁ hO₁o
      obtain ⟨⟨a, b⟩, ⟨⟨⟨u, v⟩, huvO₁, huv_eq⟩, haW, hbW⟩, habS⟩ :=
        mem_closure_iff.mp hxy (O' ∩ ((Wseq (j + 2)).1 ×ˢ (Wseq (j + 2)).1))
          (hO'o.inter ((Wseq (j + 2)).2.1.prod (Wseq (j + 2)).2.1))
          ⟨⟨(⟨x, hxU⟩, ⟨y, hyU⟩), hxyO₁, rfl⟩, hxW, hyW⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv_eq
      obtain ⟨z, haz, hzb⟩ := mem_diagComp_iff.mp habS
      rcases hzb with ⟨hzU, _, hzW, _, hzvT⟩ | ⟨_, hbnc⟩
      · have haW' : u.1 ∈ (Wseq (j + 1)).1 := subset_closure.trans (hWsucc (j + 1)) haW
        obtain ⟨_, _, huzT⟩ := ih (Nat.le_of_succ_le hjk) u.1 z haW' hzW haz
        exact ⟨(u, v), huvO₁,
          mem_diagComp_iff.mpr ⟨⟨z, hzU⟩, huzT, (hT'eq hjk ▸ hzvT : _ ∈ T _)⟩⟩
      · exact absurd (subset_closure hbW) hbnc
  exact ⟨(Wseq (k + 1)).1, S, (Wseq (k + 1)).2.1, (Wseq (k + 1)).2.2, hWsubO (k + 1), hSord,
    fun x hxW y hyW hxy ↦ hind k le_rfl x y hxW hyW hxy⟩

/-- Equivalence between $\Delta$-nonmeagerness and local $\Delta$-Baireness, and coincidence with
global $\Delta$-Baireness on homogeneous spaces, for $\mathsf{P}$ and $\mathsf{P}_n$. -/
theorem isDiagOpNonmeager_id_iff_exists_isOpen_isDiagOpBaire (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagOpNonmeager X (@id (Set (Set (X × X)))) 𝔔 ↔
      ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ IsDiagOpBaire U (@id (Set (Set (U × U)))) 𝔔 := by
  rw [isDiagOpNonmeager_iff, id_eq,
    isDiagFamilyNonmeager_iff_diagBaireUnion_nonempty_of_isPartibleDiagFamily
      (isPartibleDiagFamily_semiNbhdDiagSet X) 𝔔, diagBaireUnion_def]
  refine ⟨fun ⟨_, V, hV, _⟩ ↦ ?_, fun ⟨U, hUo, hUne, hBU⟩ ↦ ?_⟩
  · obtain ⟨hVo, hVne, hBV⟩ := mem_diagBaireOpenSet_iff.mp hV
    refine ⟨V, hVo, hVne, ?_⟩
    rw [isDiagOpBaire_iff, id_eq]
    exact (diagFamilyRestrict_semiNbhdDiagSet_eq hVo) ▸ hBV
  · obtain ⟨u⟩ := hUne.to_subtype
    rw [isDiagOpBaire_iff, id_eq, ← diagFamilyRestrict_semiNbhdDiagSet_eq hUo] at hBU
    exact ⟨u.1, subset_sUnion_of_mem (mem_diagBaireOpenSet_iff.mpr ⟨hUo, hUne, hBU⟩) u.2⟩

theorem isDiagOpBaire_id_iff_isDiagOpNonmeager_of_isTopologicallyHomogeneous [Nonempty X]
    [IsTopologicallyHomogeneous X] (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagOpBaire X (@id (Set (Set (X × X)))) 𝔔 ↔
      IsDiagOpNonmeager X (@id (Set (Set (X × X)))) 𝔔 := by
  rw [isDiagOpBaire_iff, isDiagOpNonmeager_iff, id_eq]
  exact isDiagFamilyBaire_iff_isDiagFamilyNonmeager_of_isPartibleDiagFamily
    (isPartibleDiagFamily_semiNbhdDiagSet X)
    (isDiagHomogeneous_semiNbhdDiagSet_of_isTopologicallyHomogeneous X) 𝔔

theorem isDiagOpNonmeager_diagIter_nat_iff_exists_isOpen_isDiagOpBaire (n : ℕ)
    (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagOpNonmeager X (diagIter (n : Ordinal.{u})) 𝔔 ↔
      ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
        IsDiagOpBaire U (diagIter (n : Ordinal.{u})) 𝔔 := by
  rw [isDiagOpNonmeager_iff,
    isDiagFamilyNonmeager_iff_diagBaireUnion_nonempty_of_isPartibleDiagFamily
      (isPartibleDiagFamily_diagIter_nat (isPartibleDiagFamily_semiNbhdDiagSet X) n) 𝔔,
    diagBaireUnion_def]
  refine ⟨fun ⟨_, V, hV, _⟩ ↦ ?_, fun ⟨U, hUo, hUne, hBU⟩ ↦ ?_⟩
  · obtain ⟨hVo, hVne, hBV⟩ := mem_diagBaireOpenSet_iff.mp hV
    refine ⟨V, hVo, hVne, ?_⟩
    rw [isDiagOpBaire_iff]
    exact hBV.mono (le_refl _) (relFamilyEquiv_iff.mp
      (relFamilyEquiv_diagFamilyRestrict_diagIter_semiNbhdDiagSet (n : Ordinal.{u}) hVo)).1
  · obtain ⟨u⟩ := hUne.to_subtype
    rw [isDiagOpBaire_iff] at hBU
    exact ⟨u.1, subset_sUnion_of_mem (mem_diagBaireOpenSet_iff.mpr
      ⟨hUo, hUne, hBU.mono (le_refl _)
        (relFamilyEquiv_iff.mp (relFamilyEquiv_diagFamilyRestrict_diagIter_semiNbhdDiagSet
          (n : Ordinal.{u}) hUo)).2⟩) u.2⟩

theorem isDiagOpBaire_diagIter_nat_iff_isDiagOpNonmeager_of_isTopologicallyHomogeneous
    [Nonempty X] [IsTopologicallyHomogeneous X] (n : ℕ) (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagOpBaire X (diagIter (n : Ordinal.{u})) 𝔔 ↔
      IsDiagOpNonmeager X (diagIter (n : Ordinal.{u})) 𝔔 := by
  rw [isDiagOpBaire_iff, isDiagOpNonmeager_iff]
  exact isDiagFamilyBaire_iff_isDiagFamilyNonmeager_of_isPartibleDiagFamily
    (isPartibleDiagFamily_diagIter_nat (isPartibleDiagFamily_semiNbhdDiagSet X) n)
    ((isDiagHomogeneous_semiNbhdDiagSet_of_isTopologicallyHomogeneous X).mono
      (diagAutGroup_le_diagIter _ _)) 𝔔

/-- Equivalence between $\Delta(\mathsf{O}(\mathfrak{S}(X)); \mathfrak{Q})$-nonmeagerness and
existence of a nonempty open $\Delta(\mathsf{O}(\mathfrak{S}(U)); \mathfrak{Q})$-Baire subspace
in a quasi-regular space. -/
theorem isDiagOpNonmeager_iff_exists_isOpen_isDiagOpBaire_of_isQuasiregularSpace
    (hqr : IsQuasiregularSpace X)
    {op : ∀ {Z : Type u} [TopologicalSpace Z], Set (Set (Z × Z)) → Set (Set (Z × Z))}
    (hop : (∀ {Z : Type u} [TopologicalSpace Z] (ℱ : Set (Set (Z × Z))), op ℱ = ℱ) ∨
      (∀ {Z : Type u} [TopologicalSpace Z] (ℱ : Set (Set (Z × Z))), op ℱ = diagVert ℱ) ∨
      (∀ {Z : Type u} [TopologicalSpace Z] (ℱ : Set (Set (Z × Z))), op ℱ = diagClos ℱ) ∨
      (∀ {Z : Type u} [TopologicalSpace Z] (ℱ : Set (Set (Z × Z))), op ℱ = diagPlusClos ℱ) ∨
      (∃ n : ℕ, ∀ {Z : Type u} [TopologicalSpace Z] (ℱ : Set (Set (Z × Z))),
        op ℱ = diagIter (n : Ordinal.{u}) ℱ) ∨
      (∃ n : ℕ, ∀ {Z : Type u} [TopologicalSpace Z] (ℱ : Set (Set (Z × Z))),
        op ℱ = diagClosIter (n : Ordinal.{u}) ℱ))
    (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagOpNonmeager X (@op X _) 𝔔 ↔
      ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ IsDiagOpBaire U (@op U _) 𝔔 := by
  have hpart : IsPartibleDiagFamily (@op X _ (semiNbhdDiagSet X)) := by
    have hp0 := isPartibleDiagFamily_semiNbhdDiagSet X
    rcases hop with h | h | h | h | ⟨n, h⟩ | ⟨n, h⟩ <;> simp only [h]
    · exact hp0
    · exact isPartibleDiagFamily_diagVert hqr hp0
    · exact isPartibleDiagFamily_diagClos hqr hp0
    · exact isPartibleDiagFamily_diagPlusClos hqr hp0
    · exact isPartibleDiagFamily_diagIter_nat hp0 n
    · exact isPartibleDiagFamily_diagClosIter_nat hqr hp0 n
  constructor
  · intro hnm
    rw [isDiagOpNonmeager_iff,
      isDiagFamilyNonmeager_iff_diagBaireUnion_nonempty_of_isPartibleDiagFamily hpart 𝔔,
      diagBaireUnion_def] at hnm
    obtain ⟨_, U, hU, _⟩ := hnm
    obtain ⟨hUo, hUne, hBU⟩ := mem_diagBaireOpenSet_iff.mp hU
    refine ⟨U, hUo, hUne, ?_⟩
    rw [isDiagOpBaire_iff]
    rcases hop with h | h | h | h | ⟨n, h⟩ | ⟨n, h⟩ <;> simp only [h] at hBU ⊢
    · exact (diagFamilyRestrict_semiNbhdDiagSet_eq hUo) ▸ hBU
    · exact hBU.mono (le_refl _) (relFamilyEquiv_iff.mp
        (relFamilyEquiv_diagFamilyRestrict_diagVert_semiNbhdDiagSet hUo)).1
    · have heq := relFamilyEquiv_iff.mp
        (relFamilyEquiv_diagFamilyRestrict_diagClosIter_semiNbhdDiagSet_of_le_one le_rfl hUo)
      simp only [diagClosIter_one] at heq
      exact hBU.mono (le_refl _) heq.1
    · exact hBU.mono (le_refl _) (relFamilyEquiv_iff.mp
        (relFamilyEquiv_diagFamilyRestrict_diagPlusClos_semiNbhdDiagSet hUo)).1
    · exact hBU.mono (le_refl _) (relFamilyEquiv_iff.mp
        (relFamilyEquiv_diagFamilyRestrict_diagIter_semiNbhdDiagSet (n : Ordinal.{u}) hUo)).1
    · cases n with
      | zero =>
        exact hBU.mono (le_refl _) (relFamilyEquiv_iff.mp
          (relFamilyEquiv_diagFamilyRestrict_diagClosIter_semiNbhdDiagSet_of_le_one
            zero_le_one hUo)).1
      | succ k =>
        rw [isDiagFamilyBaire_iff]; intro R hR O₀ hO₀o hO₀ne
        obtain ⟨T, hT, rfl⟩ := mem_diagClosIter_iff.mp hR
        let O : Set X := (Subtype.val : U → X) '' O₀
        have hOo : IsOpen O := hUo.isOpenEmbedding_subtypeVal.isOpenMap O₀ hO₀o
        obtain ⟨W, S, hWo, hWne, hWO, hS, hWsub⟩ :=
          exists_isOpen_nonempty_subset_diagClosSeqEval_of_isQuasiregularSpace
            hqr hUo hOo (hO₀ne.image _) (Subtype.coe_image_subset U O₀) k T hT
        let Q := diagClosSeqEval ((k + 1 : ℕ) : Ordinal.{u}) S
        have hQ : Q ∈ diagClosIter ((k + 1 : ℕ) : Ordinal.{u}) (semiNbhdDiagSet X) :=
          mem_diagClosIter_iff.mpr ⟨S, fun α _ ↦ hS α, rfl⟩
        let W₀ : Set U := (Subtype.val : U → X) ⁻¹' W
        have hW₀o : IsOpen W₀ := hWo.preimage continuous_subtype_val
        have hW₀ne : W₀.Nonempty := let ⟨x, hxW⟩ := hWne
          ⟨⟨x, Subtype.coe_image_subset U O₀ (hWO hxW)⟩, hxW⟩
        obtain ⟨V₀, hV₀o, hV₀ne, hV₀W₀, hQV₀⟩ := isDiagFamilyBaire_iff.mp hBU (diagRestrict Q U)
          (mem_diagFamilyRestrict_iff.mpr ⟨Q, hQ, rfl⟩) W₀ hW₀o hW₀ne
        refine ⟨V₀, hV₀o, hV₀ne, fun v hvV₀ ↦ ?_, 𝔔.upward_closed hQV₀ ?_⟩
        · obtain ⟨o, hoO₀, hoeq⟩ := hWO (hV₀W₀ hvV₀)
          exact Subtype.ext hoeq.symm ▸ hoO₀
        · rintro ⟨v₁, v₂⟩ hv₁₂
          have hvQ : (v₁.1.1, v₂.1.1) ∈ Q :=
            mem_diagRestrict_iff.mp (mem_diagRestrict_iff.mp hv₁₂)
          obtain ⟨_, _, hvT⟩ := hWsub v₁.1.1 (hV₀W₀ v₁.2) v₂.1.1 (hV₀W₀ v₂.2) hvQ
          exact mem_diagRestrict_iff.mpr hvT
  · rintro ⟨U, hUo, hUne, hBU⟩
    rw [isDiagOpBaire_iff] at hBU
    have : Nonempty U := hUne.to_subtype
    have hle : RelFamilyLE (@op U _ (semiNbhdDiagSet U))
        (diagFamilyRestrict (@op X _ (semiNbhdDiagSet X)) U) := by
      rcases hop with h | h | h | h | ⟨n, h⟩ | ⟨n, h⟩ <;> simp only [h]
      · rw [diagFamilyRestrict_semiNbhdDiagSet_eq hUo]; exact RelFamilyLE.refl _
      · exact (diagFamilyRestrict_semiNbhdDiagSet_eq hUo) ▸
          relFamilyLE_diagVert_diagFamilyRestrict (semiNbhdDiagSet X) U
      · exact (diagFamilyRestrict_semiNbhdDiagSet_eq hUo) ▸
          relFamilyLE_diagClos_diagFamilyRestrict (semiNbhdDiagSet X) U
      · exact (diagFamilyRestrict_semiNbhdDiagSet_eq hUo) ▸
          relFamilyLE_diagPlusClos_diagFamilyRestrict (semiNbhdDiagSet X) U
      · exact (relFamilyEquiv_iff.mp (relFamilyEquiv_diagFamilyRestrict_diagIter_semiNbhdDiagSet
          (n : Ordinal.{u}) hUo)).2
      · exact (diagFamilyRestrict_semiNbhdDiagSet_eq hUo) ▸
          relFamilyLE_diagClosIter_diagFamilyRestrict (n : Ordinal.{u}) (semiNbhdDiagSet X) U
    exact (hBU.mono (le_refl _) hle).to_isDiagFamilyNonmeager.of_isOpen_nonempty hUo

/-- Coincidence of $\Delta(\mathsf{O}(\mathfrak{S}(X)); \mathfrak{Q})$-Baireness and
nonmeagerness on topologically homogeneous quasi-regular spaces. -/
theorem isDiagOpBaire_iff_isDiagOpNonmeager_of_isQuasiregularSpace_of_isTopologicallyHomogeneous
    [Nonempty X] (hqr : IsQuasiregularSpace X) [IsTopologicallyHomogeneous X]
    {op : Set (Set (X × X)) → Set (Set (X × X))}
    (hop : op = id ∨ op = diagVert ∨ op = diagClos ∨ op = diagPlusClos ∨
      (∃ n : ℕ, op = diagIter (n : Ordinal.{u})) ∨
      (∃ n : ℕ, op = diagClosIter (n : Ordinal.{u}))) (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagOpBaire X op 𝔔 ↔ IsDiagOpNonmeager X op 𝔔 := by
  rw [isDiagOpBaire_iff, isDiagOpNonmeager_iff]
  have hhom := isDiagHomogeneous_semiNbhdDiagSet_of_isTopologicallyHomogeneous X
  have hpart := isPartibleDiagFamily_semiNbhdDiagSet X
  rcases hop with rfl | rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact isDiagFamilyBaire_iff_isDiagFamilyNonmeager_of_isPartibleDiagFamily hpart hhom 𝔔
  · exact isDiagFamilyBaire_iff_isDiagFamilyNonmeager_of_isPartibleDiagFamily
      (isPartibleDiagFamily_diagVert hqr hpart) (hhom.mono (diagAutGroup_le_diagVert _)) 𝔔
  · exact isDiagFamilyBaire_iff_isDiagFamilyNonmeager_of_isPartibleDiagFamily
      (isPartibleDiagFamily_diagClos hqr hpart) (hhom.mono (diagAutGroup_le_diagClos _)) 𝔔
  · exact isDiagFamilyBaire_iff_isDiagFamilyNonmeager_of_isPartibleDiagFamily
      (isPartibleDiagFamily_diagPlusClos hqr hpart)
      (hhom.mono (diagAutGroup_le_diagPlusClos _)) 𝔔
  · exact isDiagFamilyBaire_iff_isDiagFamilyNonmeager_of_isPartibleDiagFamily
      (isPartibleDiagFamily_diagIter_nat hpart n) (hhom.mono (diagAutGroup_le_diagIter _ _)) 𝔔
  · exact isDiagFamilyBaire_iff_isDiagFamilyNonmeager_of_isPartibleDiagFamily
      (isPartibleDiagFamily_diagClosIter_nat hqr hpart n)
      (hhom.mono (diagAutGroup_le_diagClosIter _ _)) 𝔔

/-- Characterization of meager quasi-regular spaces via refining sequences of pairwise
closure-disjoint open families. -/
theorem isMeagre_iff_exists_disjoint_closure_disjoint_pointwiseFinite_seq
    [Nonempty X] (hqr : IsQuasiregularSpace X) :
    IsMeagre (univ : Set X) ↔
      ∃ γ : ℕ → Set (Set X),
        γ 0 = {univ} ∧
        (∀ n, ∀ U ∈ γ n, IsOpen U ∧ U.Nonempty) ∧
        (∀ n, (γ n).PairwiseDisjoint id) ∧
        (∀ n, (γ n).PairwiseDisjoint closure) ∧
        (∀ n, closure (⋃₀ γ n) = univ) ∧
        (∀ n, ∀ V ∈ γ (n + 1), ∃ U ∈ γ n, V ⊆ U) ∧
        (∀ n, ∀ V ∈ γ (n + 1), ∀ U ∈ γ n, (V ∩ U).Nonempty → closure V ⊆ U) ∧
        (∀ x : X, {p : ℕ × Set X | p.2 ∈ γ p.1 ∧ x ∈ p.2}.Finite) := by
  constructor
  · intro hm
    obtain ⟨𝒮, h𝒮nd, h𝒮cnt, hunivS⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hm
    have h𝒮ne : 𝒮.Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sUnion_empty] at hunivS
      exact univ_nonempty.ne_empty (eq_empty_of_subset hunivS rfl)
    obtain ⟨E, rfl⟩ := h𝒮cnt.exists_eq_range h𝒮ne
    have hEnd : ∀ k : ℕ, IsNowhereDense (E k) := fun k ↦ h𝒮nd (E k) ⟨k, rfl⟩
    have huniv : (univ : Set X) ⊆ ⋃ k, E k := by rw [← sUnion_range]; exact hunivS
    let F : ℕ → Set X := fun n ↦ ⋃ k ∈ Finset.range n, closure (E k)
    have hFcl : ∀ n, IsClosed (F n) := fun n ↦ by
      dsimp only [F]; induction n with
      | zero => simp
      | succ k ih =>
        simp only [Finset.range_add_one, Finset.mem_insert, iUnion_iUnion_eq_or_left]
        exact isClosed_closure.union ih
    have hFnd : ∀ n, IsNowhereDense (F n) := fun n ↦ by
      dsimp only [F]; induction n with
      | zero => simp [isNowhereDense_empty]
      | succ k ih =>
        simp only [Finset.range_add_one, Finset.mem_insert, iUnion_iUnion_eq_or_left]
        exact (hEnd k).closure.union ih
    have hFmono : Monotone F := fun m n hmn ↦
      biUnion_mono (Finset.coe_subset.mpr (Finset.range_mono hmn)) fun _ _ ↦ Subset.rfl
    have hFuniv : (⋃ n, F n) = univ := eq_univ_of_univ_subset (huniv.trans fun x hx ↦ by
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨k + 1, mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self k))
        (subset_closure hxk)⟩)
    have hstep : ∀ (G : Set (Set X)),
        (∀ U ∈ G, IsOpen U ∧ U.Nonempty) → G.PairwiseDisjoint id → closure (⋃₀ G) = univ →
        ∀ n : ℕ, ∃ G' : Set (Set X),
          (∀ V ∈ G', IsOpen V ∧ V.Nonempty) ∧
          G'.PairwiseDisjoint id ∧
          G'.PairwiseDisjoint closure ∧
          closure (⋃₀ G') = univ ∧
          (∀ V ∈ G', ∃ U ∈ G, V ⊆ U) ∧
          (∀ V ∈ G', ∀ U ∈ G, (V ∩ U).Nonempty → closure V ⊆ U) ∧
          (∀ V ∈ G', Disjoint V (F (n + 1))) := by
      intro G hGo hGdisj hGdense n
      let D : Set X := (⋃₀ G) \ F (n + 1)
      have hDo : IsOpen D := (isOpen_sUnion fun U hU ↦ (hGo U hU).1).sdiff (hFcl (n + 1))
      have hDdense : Dense D := by
        refine dense_iff_closure_eq.mpr (eq_univ_iff_forall.mpr fun x ↦
          mem_closure_iff.mpr fun W hWo hxW ↦ ?_)
        obtain ⟨y, hyW, hyG⟩ := mem_closure_iff.mp (hGdense ▸ mem_univ x) W hWo hxW
        have hWGo : IsOpen (W ∩ ⋃₀ G) := hWo.inter (isOpen_sUnion fun U hU ↦ (hGo U hU).1)
        have hWGne : (W ∩ ⋃₀ G).Nonempty := ⟨y, hyW, hyG⟩
        have hnotF : ¬ (W ∩ ⋃₀ G ⊆ F (n + 1)) := fun hsub ↦ by
          have hint := interior_maximal hsub hWGo
          rw [(hFcl (n + 1)).isNowhereDense_iff.mp (hFnd (n + 1))] at hint
          exact hWGne.ne_empty (eq_empty_of_subset hint rfl)
        obtain ⟨z, ⟨hzW, hzG⟩, hzF⟩ := not_subset.mp hnotF
        exact ⟨z, hzW, hzG, hzF⟩
      obtain ⟨η, hηprop, hηdisj, hηcldisj, hηsub, hηdense⟩ :=
        hqr.exists_disjoint_open_closure_subset_dense hDo hDdense.nonempty
      let G' : Set (Set X) :=
        {V : Set X | ∃ (W : Set X) (U : Set X), W ∈ η ∧ U ∈ G ∧ V = W ∩ U ∧ V.Nonempty}
      have hG'cl : ∀ {W U : Set X}, W ∈ η → U ∈ G → (W ∩ U).Nonempty → closure (W ∩ U) ⊆ U := by
        intro W U hWη hUG _ z hzcl
        have hzD : z ∈ D := (hηprop W hWη).2.2 (closure_mono inter_subset_left hzcl)
        obtain ⟨U', hU'G, hzU'⟩ := mem_sUnion.mp hzD.1
        obtain ⟨w, hwU', _, hwU⟩ := mem_closure_iff.mp hzcl U' (hGo U' hU'G).1 hzU'
        have hUU' : U = U' := by_contra fun h ↦ (hGdisj hUG hU'G h).le_bot ⟨hwU, hwU'⟩
        exact hUU' ▸ hzU'
      refine ⟨G', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨W, U, hWη, hUG, rfl, hne⟩; exact ⟨(hηprop W hWη).1.inter (hGo U hUG).1, hne⟩
      · rintro _ ⟨W, U, hWη, hUG, rfl, _⟩ _ ⟨W', U', hW'η, hU'G, rfl, _⟩ hne
        by_cases hWW' : W = W'
        · subst hWW'
          have hUU' : U ≠ U' := fun h ↦ hne (congrArg (W ∩ ·) h)
          exact (hGdisj hUG hU'G hUU').mono inter_subset_right inter_subset_right
        · exact (hηdisj hWη hW'η hWW').mono inter_subset_left inter_subset_left
      · rintro _ ⟨W, U, hWη, hUG, rfl, hne₁⟩ _ ⟨W', U', hW'η, hU'G, rfl, hne₂⟩ hne
        by_cases hWW' : W = W'
        · subst hWW'
          have hUU' : U ≠ U' := fun h ↦ hne (congrArg (W ∩ ·) h)
          exact (hGdisj hUG hU'G hUU').mono (hG'cl hWη hUG hne₁) (hG'cl hW'η hU'G hne₂)
        · exact (hηcldisj hWη hW'η hWW').mono
            (closure_mono inter_subset_left) (closure_mono inter_subset_left)
      · have hsU : ⋃₀ η ⊆ ⋃₀ G' := by
          rintro z ⟨W, hWη, hzW⟩
          obtain ⟨U, hUG, hzU⟩ := mem_sUnion.mp ((hηsub (mem_sUnion.mpr ⟨W, hWη, hzW⟩)).1)
          exact mem_sUnion.mpr ⟨W ∩ U, ⟨W, U, hWη, hUG, rfl, ⟨z, hzW, hzU⟩⟩, hzW, hzU⟩
        exact eq_univ_of_univ_subset (hDdense.closure_eq ▸
          isClosed_closure.closure_subset_iff.mpr (hηdense.trans (closure_mono hsU)))
      · rintro _ ⟨_, U, _, hUG, rfl, _⟩; exact ⟨U, hUG, inter_subset_right⟩
      · rintro _ ⟨W, U, hWη, hUG, rfl, hne⟩ U'' hU''G ⟨x, ⟨_, hxU⟩, hxU''⟩
        have hUU'' : U = U'' := by_contra fun h ↦ (hGdisj hUG hU''G h).le_bot ⟨hxU, hxU''⟩
        exact hUU'' ▸ hG'cl hWη hUG hne
      · rintro _ ⟨W, _, hWη, _, rfl, _⟩
        exact disjoint_left.mpr fun z ⟨hzW, _⟩ hzF ↦ (hηsub (mem_sUnion.mpr ⟨W, hWη, hzW⟩)).2 hzF
    let Step := {G : Set (Set X) //
      (∀ U ∈ G, IsOpen U ∧ U.Nonempty) ∧ G.PairwiseDisjoint id ∧ closure (⋃₀ G) = univ}
    have hstep' : ∀ (n : ℕ) (S : Step),
        {S' : Step // S'.1.PairwiseDisjoint closure ∧
          (∀ V ∈ S'.1, ∃ U ∈ S.1, V ⊆ U) ∧
          (∀ V ∈ S'.1, ∀ U ∈ S.1, (V ∩ U).Nonempty → closure V ⊆ U) ∧
          (∀ V ∈ S'.1, Disjoint V (F (n + 1)))} := fun n S ↦
      let h := hstep S.1 S.2.1 S.2.2.1 S.2.2.2 n
      ⟨⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.2.1⟩,
        h.choose_spec.2.2.1, h.choose_spec.2.2.2.2.1,
        h.choose_spec.2.2.2.2.2.1, h.choose_spec.2.2.2.2.2.2⟩
    let seq : ℕ → Step := Nat.rec
      ⟨{univ}, by rintro _ rfl; exact ⟨isOpen_univ, univ_nonempty⟩,
        pairwiseDisjoint_singleton _ _, by simp⟩
      (fun n S ↦ (hstep' n S).1)
    refine ⟨fun n ↦ (seq n).1, rfl, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2.1, ?_,
      fun n ↦ (seq n).2.2.2, fun n ↦ (hstep' n (seq n)).2.2.1,
      fun n ↦ (hstep' n (seq n)).2.2.2.1, ?_⟩
    · intro n; cases n with
      | zero => exact pairwiseDisjoint_singleton _ _
      | succ k => exact (hstep' k (seq k)).2.1
    · intro x
      obtain ⟨N, hxN⟩ := mem_iUnion.mp (hFuniv ▸ mem_univ x)
      let S_fin : Set ((_ : ℕ) × Set X) :=
        (Finset.range (N + 1) : Set ℕ).sigma fun n ↦ {U ∈ (seq n).1 | x ∈ U}
      have hsub : {p : ℕ × Set X | p.2 ∈ (seq p.1).1 ∧ x ∈ p.2} ⊆
          (fun q : (_ : ℕ) × Set X ↦ (q.1, q.2)) '' S_fin := by
        rintro ⟨n, U⟩ ⟨hUγ, hxU⟩
        refine ⟨⟨n, U⟩, ⟨?_, hUγ, hxU⟩, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_range]
        by_contra hlt; push Not at hlt
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt
        dsimp only at hUγ hxU
        have h1 : N + 1 + k = N + k + 1 := by omega
        rw [h1] at hUγ
        have hdisj := (hstep' (N + k) (seq (N + k))).2.2.2.2 U hUγ
        exact disjoint_left.mp hdisj hxU (hFmono (by omega) hxN)
      refine (((Finset.finite_toSet _).sigma fun n ↦ ?_).image _).subset hsub
      exact fun _ ↦ Set.Subsingleton.finite (s := {U ∈ (seq n).1 | x ∈ U}) fun U hU V hV ↦
        by_contra fun hne ↦ ((seq n).2.2.1 hU.1 hV.1 hne).le_bot ⟨hU.2, hV.2⟩
  · rintro ⟨γ, _, hγo, _, _, hγdense, _, _, hγfin⟩
    have hnd : ∀ n, IsNowhereDense (⋃₀ γ n)ᶜ := fun n ↦ by
      rw [(isOpen_sUnion fun U hU ↦ (hγo n U hU).1).isClosed_compl.isNowhereDense_iff]
      ext x; simp only [mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨y, hyc, hyU⟩ := mem_closure_iff.mp (hγdense n ▸ mem_univ x)
        (interior (⋃₀ γ n)ᶜ) isOpen_interior hx
      exact interior_subset hyc hyU
    have huniv : (univ : Set X) ⊆ ⋃ n, (⋃₀ γ n)ᶜ := by
      intro x _
      obtain ⟨N, hN⟩ := ((hγfin x).image Prod.fst).bddAbove
      refine mem_iUnion.mpr ⟨N + 1, fun hxU ↦ ?_⟩
      obtain ⟨U, hUγ, hxU'⟩ := mem_sUnion.mp hxU
      have hle : N + 1 ≤ N := hN ⟨(N + 1, U), ⟨hUγ, hxU'⟩, rfl⟩
      omega
    exact (isMeagre_iUnion fun n ↦ (hnd n).isMeagre).mono huniv

/-- Existence of a sequence of nowhere-dense semi-neighborhoods of the diagonal in any meager
quasi-regular space. -/
theorem exists_isNowhereDense_semiNbhdDiag_seq_of_isMeagre
    [Nonempty X] (hqr : IsQuasiregularSpace X) (hm : IsMeagre (univ : Set X)) :
    ∃ P : ℕ → Set (X × X),
      (∀ n, IsSemiNbhdDiag (P n)) ∧
      (∀ n, IsNowhereDense (P n)) ∧
      (∀ n, diagComp (P 0) (P n) = P n) ∧
      (∀ n, diagComp (P n) (P 0) = P n) ∧
      (∀ n, diagComp (P n) (P n) ⊆ P (2 * n)) ∧
      (∀ n, closure (P n) ⊆ P (n + 1)) ∧
      (⋃ n, P n) = univ := by
  obtain ⟨γ, hγ0, hγo, hγdisj, _, hγdense, hγref, hγclref, hγfin⟩ :=
    (isMeagre_iff_exists_disjoint_closure_disjoint_pointwiseFinite_seq hqr).mp hm
  have href_le : ∀ {m k : ℕ}, k ≤ m → ∀ U ∈ γ m, ∃ V ∈ γ k, U ⊆ V := by
    intro m k hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => intro U hU; exact ⟨U, hU, Subset.rfl⟩
    | succ d ih =>
      intro U hU
      rw [← Nat.add_assoc] at hU
      obtain ⟨W, hW, hUW⟩ := hγref (k + d) U hU
      obtain ⟨V, hV, hWV⟩ := ih W hW
      exact ⟨V, hV, hUW.trans hWV⟩
  let M : X → Set ℕ := fun x ↦ {m : ℕ | x ∈ ⋃₀ γ m}
  have hM0 : ∀ x, 0 ∈ M x := fun x ↦ mem_sUnion.mpr ⟨univ, hγ0 ▸ mem_singleton univ, mem_univ x⟩
  have hMfin : ∀ x, (M x).Finite := fun x ↦ by
    have hsub : M x ⊆ Prod.fst '' {p : ℕ × Set X | p.2 ∈ γ p.1 ∧ x ∈ p.2} := by
      intro m hm; obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hm
      exact ⟨(m, U), ⟨hU, hxU⟩, rfl⟩
    exact ((hγfin x).image Prod.fst).subset hsub
  let f : X → ℕ := fun x ↦ ((hMfin x).toFinset).max' ⟨0, (hMfin x).mem_toFinset.mpr (hM0 x)⟩
  have hfmem : ∀ x, f x ∈ M x := fun x ↦
    (hMfin x).mem_toFinset.mp (Finset.max'_mem _ ⟨0, (hMfin x).mem_toFinset.mpr (hM0 x)⟩)
  have hfle : ∀ {x : X} {m : ℕ}, m ∈ M x → m ≤ f x := fun hm ↦
    Finset.le_max' _ _ ((hMfin _).mem_toFinset.mpr hm)
  let P : ℕ → Set (X × X) := fun n ↦
    {p : X × X | ∃ U ∈ γ (f p.1 - n), p.1 ∈ U ∧ p.2 ∈ U}
  have hPuniq : ∀ {n : ℕ} (x : X) {U V : Set X},
      U ∈ γ (f x - n) → x ∈ U → V ∈ γ (f x - n) → x ∈ V → U = V :=
    fun {n} x {U V} hU hxU hV hxV ↦ by_contra fun hne ↦ (hγdisj _ hU hV hne).le_bot ⟨hxU, hxV⟩
  have hPdiag : ∀ n x, ∃ U ∈ γ (f x - n), x ∈ U ∧ diagSlice (P n) x = U := by
    intro n x
    obtain ⟨Vx, hVx, hxVx⟩ := mem_sUnion.mp (hfmem x)
    obtain ⟨U, hU, hVxU⟩ := href_le (Nat.sub_le (f x) n) Vx hVx
    refine ⟨U, hU, hVxU hxVx, ext fun y ↦ ?_⟩
    simp only [mem_diagSlice_iff, P, mem_ofPred_eq]
    exact ⟨fun ⟨U', hU', hxU', hyU'⟩ ↦ hPuniq x hU (hVxU hxVx) hU' hxU' ▸ hyU',
      fun hyU ↦ ⟨U, hU, hVxU hxVx, hyU⟩⟩
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; refine isSemiNbhdDiag_iff_mem_nhds.mpr fun x ↦ ?_
    obtain ⟨U, hU, hxU, hslice⟩ := hPdiag n x
    rw [hslice]; exact (hγo _ U hU).1.mem_nhds hxU
  · intro n
    rw [IsNowhereDense, eq_empty_iff_forall_notMem]
    rintro ⟨x₀, y₀⟩ hxy₀
    obtain ⟨U, V, hUo, hVo, hx₀U, hy₀V, hUVsub⟩ :=
      isOpen_prod_iff.mp isOpen_interior x₀ y₀ hxy₀
    let m : ℕ := f y₀ + n + 2
    obtain ⟨w₀, hw₀U, hw₀γ⟩ := mem_closure_iff.mp (hγdense m ▸ mem_univ x₀) U hUo hx₀U
    obtain ⟨W, hWγ, hw₀W⟩ := mem_sUnion.mp hw₀γ
    obtain ⟨U'', hU''γ, hWU''⟩ := href_le (by omega : m - n ≤ m) W hWγ
    obtain ⟨U''', hU'''γ, hU''U'''⟩ := hγref (f y₀ + 1) U'' (by
      have : m - n = (f y₀ + 1) + 1 := by omega
      rwa [this] at hU''γ)
    have hclU'' : closure U'' ⊆ U''' := by
      have hsub1 : U'' ∈ γ ((f y₀ + 1) + 1) := by
        have : m - n = (f y₀ + 1) + 1 := by omega
        rwa [this] at hU''γ
      exact hγclref (f y₀ + 1) U'' hsub1 U''' hU'''γ ⟨w₀, hWU'' hw₀W, hU''U''' (hWU'' hw₀W)⟩
    have hy₀not : y₀ ∉ closure U'' := fun hycl ↦ by
      have hle : f y₀ + 1 ≤ f y₀ := hfle (mem_sUnion.mpr ⟨U''', hU'''γ, hclU'' hycl⟩)
      omega
    have hopen' : IsOpen ((W ∩ U) ×ˢ (V \ closure U'')) :=
      ((hγo m W hWγ).1.inter hUo).prod (hVo.sdiff isClosed_closure)
    have hne' : ((W ∩ U) ×ˢ (V \ closure U'')).Nonempty :=
      ⟨(w₀, y₀), ⟨hw₀W, hw₀U⟩, hy₀V, hy₀not⟩
    have hsub' : (W ∩ U) ×ˢ (V \ closure U'') ⊆ closure (P n) :=
      (Set.prod_mono inter_subset_right sdiff_subset).trans (hUVsub.trans interior_subset)
    obtain ⟨p, ⟨hpWU, _, hpVnot⟩, hpcl⟩ := mem_closure_iff.mp (hsub' hne'.some_mem)
      ((W ∩ U) ×ˢ (V \ closure U'')) hopen' hne'.some_mem
    obtain ⟨U₁, hU₁γ, hp1U₁, hp2U₁⟩ := hpcl
    have hfm : m ≤ f p.1 := hfle (mem_sUnion.mpr ⟨W, hWγ, hpWU.1⟩)
    obtain ⟨U₂, hU₂γ, hU₁U₂⟩ := href_le (by omega : m - n ≤ f p.1 - n) U₁ hU₁γ
    have hU₂eq : U₂ = U'' := by_contra fun hne ↦
      (hγdisj (m - n) hU₂γ hU''γ hne).le_bot ⟨hU₁U₂ hp1U₁, hWU'' hpWU.1⟩
    exact hpVnot (subset_closure (hU₂eq ▸ hU₁U₂ hp2U₁))
  · intro n; ext ⟨x, z⟩; simp only [mem_diagComp_iff, P, mem_ofPred_eq, Nat.sub_zero]
    refine ⟨fun ⟨y, ⟨V, hV, hxV, hyV⟩, ⟨U, hU, hyU, hzU⟩⟩ ↦ ?_,
      fun ⟨U, hU, hxU, hzU⟩ ↦ ?_⟩
    · have hfxle : f x ≤ f y := hfle (mem_sUnion.mpr ⟨V, hV, hyV⟩)
      obtain ⟨U', hU', hUU'⟩ := href_le (Nat.sub_le_sub_right hfxle n) U hU
      obtain ⟨W, hW, hVW⟩ := href_le (Nat.sub_le (f x) n) V hV
      have hU'W : U' = W := by_contra fun hne ↦ (hγdisj _ hU' hW hne).le_bot ⟨hUU' hyU, hVW hyV⟩
      exact ⟨W, hW, hVW hxV, hU'W ▸ hUU' hzU⟩
    · obtain ⟨Vx, hVx, hxVx⟩ := mem_sUnion.mp (hfmem x)
      exact ⟨x, ⟨Vx, hVx, hxVx, hxVx⟩, ⟨U, hU, hxU, hzU⟩⟩
  · intro n; ext ⟨x, z⟩; simp only [mem_diagComp_iff, P, mem_ofPred_eq, Nat.sub_zero]
    refine ⟨fun ⟨y, ⟨U, hU, hxU, hyU⟩, ⟨V, hV, hyV, hzV⟩⟩ ↦ ?_,
      fun ⟨U, hU, hxU, hzU⟩ ↦ ?_⟩
    · have hfle' : f x - n ≤ f y := hfle (mem_sUnion.mpr ⟨U, hU, hyU⟩)
      obtain ⟨W, hW, hVW⟩ := href_le hfle' V hV
      have hWU : W = U := by_contra fun hne ↦ (hγdisj _ hW hU hne).le_bot ⟨hVW hyV, hyU⟩
      exact ⟨U, hU, hxU, hWU ▸ hVW hzV⟩
    · obtain ⟨Vz, hVz, hzVz⟩ := mem_sUnion.mp (hfmem z)
      exact ⟨z, ⟨U, hU, hxU, hzU⟩, ⟨Vz, hVz, hzVz, hzVz⟩⟩
  · intro n; rintro ⟨x, z⟩ hxz
    obtain ⟨y, ⟨V, hV, hxV, hyV⟩, ⟨U, hU, hyU, hzU⟩⟩ := mem_diagComp_iff.mp hxz
    have hfle' : f x - n ≤ f y := hfle (mem_sUnion.mpr ⟨V, hV, hyV⟩)
    obtain ⟨U', hU', hUU'⟩ := href_le (by omega : f x - 2 * n ≤ f y - n) U hU
    obtain ⟨W, hW, hVW⟩ := href_le (by omega : f x - 2 * n ≤ f x - n) V hV
    have hU'W : U' = W := by_contra fun hne ↦ (hγdisj _ hU' hW hne).le_bot ⟨hUU' hyU, hVW hyV⟩
    exact ⟨W, hW, hVW hxV, hU'W ▸ hUU' hzU⟩
  · intro n
    have hsubv : closure (P n) ⊆ vertClosure (P n) := by
      have hP0 : P 0 ∈ semiNbhdDiagSet X :=
        mem_semiNbhdDiagSet_iff.mpr (isSemiNbhdDiag_iff_mem_nhds.mpr fun x ↦ by
          obtain ⟨U, hU, hxU, hslice⟩ := hPdiag 0 x
          rw [hslice]; exact (hγo _ U hU).1.mem_nhds hxU)
      have hcomp0 : diagComp (P 0) (P n) = P n := by
        ext ⟨x, z⟩; simp only [mem_diagComp_iff, P, mem_ofPred_eq, Nat.sub_zero]
        refine ⟨fun ⟨y, ⟨V, hV, hxV, hyV⟩, ⟨U, hU, hyU, hzU⟩⟩ ↦ ?_,
          fun ⟨U, hU, hxU, hzU⟩ ↦ ?_⟩
        · have hfxle : f x ≤ f y := hfle (mem_sUnion.mpr ⟨V, hV, hyV⟩)
          obtain ⟨U', hU', hUU'⟩ := href_le (Nat.sub_le_sub_right hfxle n) U hU
          obtain ⟨W, hW, hVW⟩ := href_le (Nat.sub_le (f x) n) V hV
          have hU'W : U' = W :=
            by_contra fun hne ↦ (hγdisj _ hU' hW hne).le_bot ⟨hUU' hyU, hVW hyV⟩
          exact ⟨W, hW, hVW hxV, hU'W ▸ hUU' hzU⟩
        · obtain ⟨Vx, hVx, hxVx⟩ := mem_sUnion.mp (hfmem x)
          exact ⟨x, ⟨Vx, hVx, hxVx, hxVx⟩, ⟨U, hU, hxU, hzU⟩⟩
      intro p hp
      have hbi := Set.ext_iff.mp (closure_eq_biInter_vertClosure_diagComp (P n)) p |>.mp hp
      have hmem := mem_iInter₂.mp hbi (P 0) hP0
      rwa [hcomp0] at hmem
    rintro ⟨x, y⟩ hp
    have hycl : y ∈ closure (diagSlice (P n) x) := mem_vertClosure_iff.mp (hsubv hp)
    obtain ⟨U₁, hU₁, hxU₁, hslice₁⟩ := hPdiag n x
    obtain ⟨U₂, hU₂, hxU₂, hslice₂⟩ := hPdiag (n + 1) x
    rw [hslice₁] at hycl
    refine ⟨U₂, hU₂, hxU₂, ?_⟩
    by_cases hle : f x ≤ n
    · have h0 : f x - (n + 1) = 0 := by omega
      have hU₂univ : U₂ = univ := by
        rw [h0] at hU₂; rw [hγ0] at hU₂; exact mem_singleton_iff.mp hU₂
      exact hU₂univ.symm ▸ mem_univ y
    · have hsucc : f x - n = (f x - (n + 1)) + 1 := by omega
      have hU₁' : U₁ ∈ γ ((f x - (n + 1)) + 1) := hsucc ▸ hU₁
      exact hγclref (f x - (n + 1)) U₁ hU₁' U₂ hU₂ ⟨x, hxU₁, hxU₂⟩ hycl
  · ext ⟨x, y⟩; simp only [mem_iUnion, P, mem_ofPred_eq, mem_univ, iff_true]
    refine ⟨f x, univ, ?_, mem_univ x, mem_univ y⟩
    rw [Nat.sub_self, hγ0]; exact mem_singleton univ

private lemma isQuasiregularSpace_of_isOpen (hqr : IsQuasiregularSpace X) {U : Set X}
    (hU : IsOpen U) : IsQuasiregularSpace U :=
  isQuasiregularSpace_iff.mpr fun W hWo ⟨u, huW⟩ ↦ by
    obtain ⟨V, hVo, hVne, hVcl⟩ :=
      isQuasiregularSpace_iff.mp hqr (Subtype.val '' W)
        (hU.isOpenEmbedding_subtypeVal.isOpenMap W hWo) ⟨u.1, u, huW, rfl⟩
    refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, ?_, ?_⟩
    · obtain ⟨v, hvV⟩ := hVne
      obtain ⟨w, _, rfl⟩ := hVcl (subset_closure hvV)
      exact ⟨w, hvV⟩
    · rintro w hwcl
      have hwV : w.1 ∈ closure V := by
        rw [hU.isOpenEmbedding_subtypeVal.isInducing.closure_eq_preimage_closure_image] at hwcl
        exact closure_mono (image_preimage_subset _ _) hwcl
      obtain ⟨w', hw'W, hw'eq⟩ := hVcl hwV
      exact Subtype.ext hw'eq ▸ hw'W

private lemma isMeagre_univ_subtype_of_isOpen {U : Set X} (hU : IsOpen U) (hm : IsMeagre U) :
    IsMeagre (univ : Set U) := by
  obtain ⟨𝒮, h𝒮nd, h𝒮cnt, hUsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hm
  rw [isMeagre_iff_countable_union_isNowhereDense]
  refine ⟨(fun S : Set X ↦ (Subtype.val : U → X) ⁻¹' S) '' 𝒮, ?_, h𝒮cnt.image _, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    rw [IsNowhereDense, eq_empty_iff_forall_notMem]
    rintro u hu
    have hopen : IsOpen (Subtype.val '' interior (closure ((Subtype.val : U → X) ⁻¹' S))) :=
      hU.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    have hsub : Subtype.val '' interior (closure ((Subtype.val : U → X) ⁻¹' S)) ⊆ closure S := by
      rintro _ ⟨v, hv, rfl⟩
      exact closure_mono (image_preimage_subset (Subtype.val : U → X) S)
        (image_closure_subset_closure_image continuous_subtype_val ⟨v, interior_subset hv, rfl⟩)
    have hint := interior_maximal hsub hopen ⟨u, hu, rfl⟩
    rw [h𝒮nd S hS] at hint
    exact hint
  · intro u _
    obtain ⟨S, hS, huS⟩ := mem_sUnion.mp (hUsub u.2)
    exact mem_sUnion.mpr ⟨(Subtype.val : U → X) ⁻¹' S, ⟨S, hS, rfl⟩, huS⟩

/-- In a quasi-regular space, $\Delta(\mathcal{P}; \mathfrak{Q})$-nonmeagerness implies
nonmeagerness and $\Delta(\mathcal{P}; \mathfrak{Q})$-Baireness implies Baireness. -/
theorem isDiagFamilyNonmeager_imp_not_isMeagre_of_isQuasiregularSpace
    (hqr : IsQuasiregularSpace X) {op : Set (Set (X × X)) → Set (Set (X × X))}
    (hop : op = id ∨ op = diagVert ∨ op = diagClos ∨ op = diagPlusClos ∨
      (∃ n : ℕ, op = diagIter (n : Ordinal.{u})) ∨
      (∃ n : ℕ, op = diagClosIter (n : Ordinal.{u})))
    (𝔔 : NormalSquareFunctor.{u}) (hX : IsDiagFamilyNonmeager X (op (semiNbhdDiagSet X)) 𝔔) :
    ¬ IsMeagre (univ : Set X) := by
  intro hm
  have huniv_mem : (univ : Set (X × X)) ∈ semiNbhdDiagSet X :=
    mem_semiNbhdDiagSet_iff.mpr isSemiNbhdDiag_univ
  have hvert_univ : vertClosure (univ : Set (X × X)) = univ := by
    ext ⟨x, y⟩; simp [mem_vertClosure_iff, diagSlice_def]
  have hcompu : diagComp (univ : Set (X × X)) univ = univ := by
    ext ⟨x, y⟩
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_diagComp_iff.mpr ⟨x, mem_univ _, mem_univ _⟩⟩
  have hne : Nonempty X := by
    rw [isDiagFamilyNonmeager_iff] at hX
    rcases hop with rfl | rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · obtain ⟨V, _, ⟨v, _⟩, _⟩ := hX univ huniv_mem; exact ⟨v⟩
    · obtain ⟨V, _, ⟨v, _⟩, _⟩ := hX univ (mem_diagVert_iff.mpr ⟨univ, huniv_mem, hvert_univ⟩)
      exact ⟨v⟩
    · obtain ⟨V, _, ⟨v, _⟩, _⟩ := hX univ (mem_diagClos_iff.mpr ⟨univ, huniv_mem, closure_univ⟩)
      exact ⟨v⟩
    · obtain ⟨V, _, ⟨v, _⟩, _⟩ := hX univ
        (mem_diagPlusClos_iff.mpr ⟨univ, huniv_mem, univ, huniv_mem, by rw [hcompu, hvert_univ]⟩)
      exact ⟨v⟩
    · cases n with
      | zero =>
        obtain ⟨V, _, _, hV⟩ := hX ∅ (by simp [diagIter_zero])
        obtain ⟨⟨v, _⟩, _⟩ := 𝔔.nonempty_of_mem hV; exact ⟨v.1⟩
      | succ k =>
        let S : Ordinal.{u} → Set (X × X) := fun _ ↦ univ
        have huniv_k : ∀ m : ℕ, diagSeqEval ((m + 1 : ℕ) : Ordinal.{u}) S = univ := fun m ↦ by
          induction m with
          | zero => simp [S]
          | succ m ih =>
            rw [Nat.cast_add_one, diagSeqEval_add_one_of_ne_zero
              (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), ih]
            exact hcompu
        obtain ⟨V, _, ⟨v, _⟩, _⟩ := hX univ
          (mem_diagIter_iff.mpr ⟨S, fun _ _ ↦ huniv_mem, huniv_k k⟩)
        exact ⟨v⟩
    · cases n with
      | zero =>
        obtain ⟨V, _, _, hV⟩ := hX ∅ (by simp [diagClosIter_zero])
        obtain ⟨⟨v, _⟩, _⟩ := 𝔔.nonempty_of_mem hV; exact ⟨v.1⟩
      | succ k =>
        let S : Ordinal.{u} → Set (X × X) := fun _ ↦ univ
        have huniv_k : ∀ m : ℕ, diagClosSeqEval ((m + 1 : ℕ) : Ordinal.{u}) S = univ := fun m ↦ by
          induction m with
          | zero => simp [S]
          | succ m ih =>
            rw [Nat.cast_add_one, diagClosSeqEval_add_one_of_ne_zero
              (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), ih, hcompu, closure_univ]
        obtain ⟨V, _, ⟨v, _⟩, _⟩ := hX univ
          (mem_diagClosIter_iff.mpr ⟨S, fun _ _ ↦ huniv_mem, huniv_k k⟩)
        exact ⟨v⟩
  obtain ⟨P, hPs, hPnd, hP0, hPr0, _, hPcl, _⟩ :=
    exists_isNowhereDense_semiNbhdDiag_seq_of_isMeagre hqr hm
  have hex : ∃ m : ℕ, ∃ Q ∈ op (semiNbhdDiagSet X), Q ⊆ P m := by
    rcases hop with rfl | rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨0, P 0, mem_semiNbhdDiagSet_iff.mpr (hPs 0), Subset.rfl⟩
    · exact ⟨1, vertClosure (P 0),
        mem_diagVert_iff.mpr ⟨P 0, mem_semiNbhdDiagSet_iff.mpr (hPs 0), rfl⟩,
        (vertClosure_subset_closure (P 0)).trans (hPcl 0)⟩
    · exact ⟨1, closure (P 0),
        mem_diagClos_iff.mpr ⟨P 0, mem_semiNbhdDiagSet_iff.mpr (hPs 0), rfl⟩, hPcl 0⟩
    · refine ⟨2, vertClosure (diagComp (P 0) (P 1)),
        mem_diagPlusClos_iff.mpr ⟨P 0, mem_semiNbhdDiagSet_iff.mpr (hPs 0),
          P 1, mem_semiNbhdDiagSet_iff.mpr (hPs 1), rfl⟩, ?_⟩
      exact (vertClosure_subset_closure _).trans (by rw [hP0 1]; exact hPcl 1)
    · cases n with
      | zero => exact ⟨0, ∅, by simp [diagIter_zero], empty_subset _⟩
      | succ k =>
        let S : Ordinal.{u} → Set (X × X) := fun _ ↦ P 0
        have hS_k : ∀ m : ℕ, diagSeqEval ((m + 1 : ℕ) : Ordinal.{u}) S = P 0 := fun m ↦ by
          induction m with
          | zero => simp [S]
          | succ m ih =>
            rw [Nat.cast_add_one, diagSeqEval_add_one_of_ne_zero
              (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), ih]
            exact hP0 0
        exact ⟨0, P 0, mem_diagIter_iff.mpr
          ⟨S, fun _ _ ↦ mem_semiNbhdDiagSet_iff.mpr (hPs 0), hS_k k⟩, Subset.rfl⟩
    · cases n with
      | zero => exact ⟨0, ∅, by simp [diagClosIter_zero], empty_subset _⟩
      | succ k =>
        let S : Ordinal.{u} → Set (X × X) := fun _ ↦ P 0
        have hS_k : ∀ m : ℕ, diagClosSeqEval ((m + 1 : ℕ) : Ordinal.{u}) S ⊆ P (m + 1) := by
          intro m; induction m with
          | zero => simp [S, hPcl 0]
          | succ m ih =>
            rw [Nat.cast_add_one, diagClosSeqEval_add_one_of_ne_zero
              (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
            exact (closure_mono ((diagComp_mono ih Subset.rfl).trans
              (by rw [hPr0 (m + 1)]))).trans (hPcl (m + 1))
        exact ⟨k + 1, diagClosSeqEval ((k + 1 : ℕ) : Ordinal.{u}) S,
          mem_diagClosIter_iff.mpr ⟨S, fun _ _ ↦ mem_semiNbhdDiagSet_iff.mpr (hPs 0), rfl⟩,
          hS_k k⟩
  obtain ⟨m, Q, hQ, hQP⟩ := hex
  obtain ⟨V, hVo, hVne, hQV⟩ := isDiagFamilyNonmeager_iff.mp hX Q hQ
  have hPV : diagRestrict (P m) V ∈ 𝔔.functor V :=
    𝔔.upward_closed hQV (diagRestrict_mono hQP V)
  have hclV : closure (diagRestrict (P m) V) = univ := 𝔔.dense_of_mem hPV
  have hsubVV : V ×ˢ V ⊆ closure (P m) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have hab : ((⟨a, ha⟩ : V), (⟨b, hb⟩ : V)) ∈ closure (diagRestrict (P m) V) :=
      hclV ▸ mem_univ _
    have hopen := hVo.isOpenEmbedding_subtypeVal.prodMap hVo.isOpenEmbedding_subtypeVal
    rw [hopen.isInducing.closure_eq_preimage_closure_image] at hab
    have himg : Prod.map (Subtype.val : V → X) (Subtype.val : V → X) '' diagRestrict (P m) V ⊆
        P m := by
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩; exact mem_diagRestrict_iff.mp huv
    exact closure_mono himg hab
  have hint := interior_maximal hsubVV (hVo.prod hVo)
  rw [hPnd m] at hint
  exact (hVne.prod hVne).ne_empty (eq_empty_of_subset hint rfl)

theorem isDiagFamilyBaire_imp_baireSpace_of_isQuasiregularSpace
    (hqr : IsQuasiregularSpace X) {op : Set (Set (X × X)) → Set (Set (X × X))}
    (hop : op = id ∨ op = diagVert ∨ op = diagClos ∨ op = diagPlusClos ∨
      (∃ n : ℕ, op = diagIter (n : Ordinal.{u})) ∨
      (∃ n : ℕ, op = diagClosIter (n : Ordinal.{u})))
    (𝔔 : NormalSquareFunctor.{u}) (hX : IsDiagFamilyBaire X (op (semiNbhdDiagSet X)) 𝔔) :
    BaireSpace X := by
  rw [baireSpace_iff_forall_isOpen_nonempty_not_isMeagre]
  intro U hUo hUne hmU
  have hqrU : IsQuasiregularSpace U := isQuasiregularSpace_of_isOpen hqr hUo
  have hmU' : IsMeagre (univ : Set U) := isMeagre_univ_subtype_of_isOpen hUo hmU
  have hnmU : IsDiagFamilyNonmeager U (diagFamilyRestrict (op (semiNbhdDiagSet X)) U) 𝔔 :=
    (isDiagFamilyBaire_iff_forall_isOpen_nonempty_isDiagFamilyNonmeager.mp hX) U hUo hUne
  rcases hop with rfl | rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · dsimp only [id] at hnmU
    refine isDiagFamilyNonmeager_imp_not_isMeagre_of_isQuasiregularSpace hqrU (Or.inl rfl) 𝔔 ?_
      hmU'
    rwa [diagFamilyRestrict_semiNbhdDiagSet_eq hUo] at hnmU
  · exact isDiagFamilyNonmeager_imp_not_isMeagre_of_isQuasiregularSpace hqrU (Or.inr (Or.inl rfl))
      𝔔 (hnmU.mono (le_refl _) (relFamilyEquiv_iff.mp
        (relFamilyEquiv_diagFamilyRestrict_diagVert_semiNbhdDiagSet hUo)).1) hmU'
  · have heq := relFamilyEquiv_iff.mp
      (relFamilyEquiv_diagFamilyRestrict_diagClosIter_semiNbhdDiagSet_of_le_one le_rfl hUo)
    simp only [diagClosIter_one] at heq
    exact isDiagFamilyNonmeager_imp_not_isMeagre_of_isQuasiregularSpace hqrU
      (Or.inr (Or.inr (Or.inl rfl))) 𝔔 (hnmU.mono (le_refl _) heq.1) hmU'
  · exact isDiagFamilyNonmeager_imp_not_isMeagre_of_isQuasiregularSpace hqrU
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 𝔔
      (hnmU.mono (le_refl _) (relFamilyEquiv_iff.mp
        (relFamilyEquiv_diagFamilyRestrict_diagPlusClos_semiNbhdDiagSet hUo)).1) hmU'
  · exact isDiagFamilyNonmeager_imp_not_isMeagre_of_isQuasiregularSpace hqrU
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))))) 𝔔
      (hnmU.mono (le_refl _) (relFamilyEquiv_iff.mp
        (relFamilyEquiv_diagFamilyRestrict_diagIter_semiNbhdDiagSet
          (n : Ordinal.{u}) hUo)).1) hmU'
  · cases n with
    | zero =>
      obtain ⟨V, _, _, hV⟩ := isDiagFamilyNonmeager_iff.mp hnmU ∅ (mem_diagFamilyRestrict_iff.mpr
        ⟨∅, by simp [diagClosIter_zero], by ext; simp⟩)
      obtain ⟨_, hp⟩ := 𝔔.nonempty_of_mem hV
      exact mem_diagRestrict_iff.mp hp
    | succ k =>
      have : Nonempty U := hUne.to_subtype
      obtain ⟨PU, hPUs, hPUnd, _, hPUr0, _, hPUcl, _⟩ :=
        exists_isNowhereDense_semiNbhdDiag_seq_of_isMeagre hqrU hmU'
      have hPU_k : ∀ j : ℕ, diagClosSeqEval ((j + 1 : ℕ) : Ordinal.{u}) (fun _ ↦ PU 0) ⊆
          PU (j + 1) := by
        intro j; induction j with
        | zero => simp [hPUcl 0]
        | succ j ih =>
          rw [Nat.cast_add_one, diagClosSeqEval_add_one_of_ne_zero
            (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))]
          exact (closure_mono ((diagComp_mono ih Subset.rfl).trans
            (by rw [hPUr0 (j + 1)]))).trans (hPUcl (j + 1))
      obtain ⟨W, S, hWo, hWne, hWU, hS, hWsub⟩ :=
        exists_isOpen_nonempty_subset_diagClosSeqEval_of_isQuasiregularSpace hqr hUo hUo hUne
          Subset.rfl k (fun _ ↦ PU 0) (fun _ _ ↦ mem_semiNbhdDiagSet_iff.mpr (hPUs 0))
      let Q := diagClosSeqEval ((k + 1 : ℕ) : Ordinal.{u}) S
      have hQ : Q ∈ diagClosIter ((k + 1 : ℕ) : Ordinal.{u}) (semiNbhdDiagSet X) :=
        mem_diagClosIter_iff.mpr ⟨S, fun α _ ↦ hS α, rfl⟩
      obtain ⟨V, hVo, hVne, hVW, hQV⟩ := isDiagFamilyBaire_iff.mp hX Q hQ W hWo hWne
      let iVU : V → U := fun v ↦ ⟨v.1, hWU (hVW v.2)⟩
      have hiVU_emb : Topology.IsOpenEmbedding iVU :=
        Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
          (continuous_subtype_val.subtype_mk _)
          (fun (a b : V) (h : iVU a = iVU b) ↦ Subtype.ext (congrArg (Subtype.val : U → X) h))
          fun O hOo ↦ isOpen_induced_iff.mpr
            ⟨(Subtype.val : V → X) '' O, hVo.isOpenEmbedding_subtypeVal.isOpenMap O hOo,
              ext fun u ↦ ⟨fun ⟨v, hvO, hveq⟩ ↦ by
                  have hvu : u = iVU v := Subtype.ext hveq.symm
                  rw [hvu]; exact ⟨v, hvO, rfl⟩,
                fun ⟨v, hvO, hvu⟩ ↦ ⟨v, hvO, congrArg (Subtype.val : U → X) hvu⟩⟩⟩
      let V_U : Set U := range iVU
      have hV_Uo : IsOpen V_U := hiVU_emb.isOpen_range
      have hV_Une : V_U.Nonempty := let ⟨v⟩ := hVne.to_subtype; ⟨iVU v, v, rfl⟩
      have hsubPU : V_U ×ˢ V_U ⊆ closure (PU (k + 1)) := by
        rintro ⟨_, _⟩ ⟨⟨v₁, rfl⟩, ⟨v₂, rfl⟩⟩
        have hv12 : (v₁, v₂) ∈ closure (diagRestrict Q V) := (𝔔.dense_of_mem hQV) ▸ mem_univ _
        have himg : Prod.map iVU iVU '' diagRestrict Q V ⊆ PU (k + 1) := by
          rintro _ ⟨⟨w₁, w₂⟩, hwQ, rfl⟩
          obtain ⟨_, _, hwT⟩ :=
            hWsub w₁.1 (hVW w₁.2) w₂.1 (hVW w₂.2) (mem_diagRestrict_iff.mp hwQ)
          exact hPU_k k hwT
        exact closure_mono himg (image_closure_subset_closure_image
          (hiVU_emb.continuous.prodMap hiVU_emb.continuous) ⟨(v₁, v₂), hv12, rfl⟩)
      have hint := interior_maximal hsubPU (hV_Uo.prod hV_Uo)
      rw [hPUnd (k + 1)] at hint
      exact (hV_Une.prod hV_Une).ne_empty (eq_empty_of_subset hint rfl)

private lemma relFamilyLE_diagFamilyRestrict_semiNbhdDiagSet (Y : Set X) :
    RelFamilyLE (semiNbhdDiagSet Y) (diagFamilyRestrict (semiNbhdDiagSet X) Y) := by
  rw [relFamilyLE_iff]; rintro _ hP; obtain ⟨P, hP', rfl⟩ := mem_diagFamilyRestrict_iff.mp hP
  exact ⟨diagRestrict P Y,
    mem_semiNbhdDiagSet_iff.mpr ((mem_semiNbhdDiagSet_iff.mp hP').diagRestrict Y), Subset.rfl⟩

/-- Dense subspace permanence for $\Delta$-, ${}^v\Delta$-, ${}^c\Delta$-, ${}^c\Delta_+$-,
${}^+\Delta_\alpha$-, ${}^c\Delta_\alpha$-, and (at points of semiregularity)
$\Delta_s$-nonmeager spaces. -/
theorem IsDiagNonmeager.of_dense {Y : Set X} (hY : Dense Y) (h : IsDiagNonmeager Y) :
    IsDiagNonmeager X :=
  IsDiagFamilyNonmeager.of_dense_nsfDense hY
    (h.mono (le_refl _) (relFamilyLE_diagFamilyRestrict_semiNbhdDiagSet Y))

theorem IsDiagVertNonmeager.of_dense {Y : Set X} (hY : Dense Y) (h : IsDiagVertNonmeager Y) :
    IsDiagVertNonmeager X :=
  IsDiagFamilyNonmeager.of_dense_nsfDense hY
    (h.mono (le_refl _) ((relFamilyLE_diagVert_mono
      (relFamilyLE_diagFamilyRestrict_semiNbhdDiagSet Y)).trans
      (relFamilyLE_diagVert_diagFamilyRestrict (semiNbhdDiagSet X) Y)))

theorem IsDiagClosNonmeager.of_dense {Y : Set X} (hY : Dense Y) (h : IsDiagClosNonmeager Y) :
    IsDiagClosNonmeager X :=
  IsDiagFamilyNonmeager.of_dense_nsfDense hY
    (h.mono (le_refl _) ((relFamilyLE_diagClos_mono
      (relFamilyLE_diagFamilyRestrict_semiNbhdDiagSet Y)).trans
      (relFamilyLE_diagClos_diagFamilyRestrict (semiNbhdDiagSet X) Y)))

theorem IsDiagPlusClosNonmeager.of_dense {Y : Set X} (hY : Dense Y)
    (h : IsDiagPlusClosNonmeager Y) : IsDiagPlusClosNonmeager X :=
  IsDiagFamilyNonmeager.of_dense_nsfDense hY
    (h.mono (le_refl _) ((relFamilyLE_diagPlusClos_mono
      (relFamilyLE_diagFamilyRestrict_semiNbhdDiagSet Y)).trans
      (relFamilyLE_diagPlusClos_diagFamilyRestrict (semiNbhdDiagSet X) Y)))

theorem IsDiagOrdinalNonmeager.of_dense (α : Ordinal.{u}) {Y : Set X} (hY : Dense Y)
    (h : IsDiagOrdinalNonmeager α Y) : IsDiagOrdinalNonmeager α X :=
  IsDiagFamilyNonmeager.of_dense_nsfDense hY
    (h.mono (le_refl _) ((relFamilyLE_diagIter_mono α
      (relFamilyLE_diagFamilyRestrict_semiNbhdDiagSet Y)).trans
      (relFamilyLE_diagIter_diagFamilyRestrict α (semiNbhdDiagSet X) Y)))

theorem IsDiagClosOrdinalNonmeager.of_dense (α : Ordinal.{u}) {Y : Set X} (hY : Dense Y)
    (h : IsDiagClosOrdinalNonmeager α Y) : IsDiagClosOrdinalNonmeager α X :=
  IsDiagFamilyNonmeager.of_dense_nsfDense hY
    (h.mono (le_refl _) ((relFamilyLE_diagClosIter_mono α
      (relFamilyLE_diagFamilyRestrict_semiNbhdDiagSet Y)).trans
      (relFamilyLE_diagClosIter_diagFamilyRestrict α (semiNbhdDiagSet X) Y)))

/-- Regular-open slice lemma: if $V$ is regular open, $U$ is open, $S$ is dense in $U$, and
$S \subseteq V$, then $U \subseteq V$. -/
theorem IsRegularOpen.subset_of_dense_slice {V U S : Set X} (hV : IsRegularOpen V)
    (hU : IsOpen U) (hS : Dense ((Subtype.val : U → X) ⁻¹' S)) (hSV : S ⊆ V) :
    U ⊆ V := by
  have hclUS : closure U ⊆ closure S := by
    refine isClosed_closure.closure_subset_iff.mpr fun u huU ↦ ?_
    refine mem_closure_iff.mpr fun O hOo huO ↦ ?_
    obtain ⟨w, hwO, hwS⟩ := mem_closure_iff.mp (hS ⟨u, huU⟩) (Subtype.val ⁻¹' O)
      (hOo.preimage continuous_subtype_val) huO
    exact ⟨w.1, hwO, hwS⟩
  calc U ⊆ interior (closure U) := interior_maximal subset_closure hU
    _ ⊆ interior (closure S) := interior_mono hclUS
    _ ⊆ interior (closure V) := interior_mono (closure_mono hSV)
    _ = V := hV.interior_closure

/-- Dense subspace permanence for $\Delta_s$-nonmeager spaces at points of semiregularity. -/
theorem IsDiagSNonmeager.of_dense_of_forall_isSemiregularAt {Y : Set X} (hY : Dense Y)
    (hreg : ∀ y ∈ Y, IsSemiregularAt X y) (h : IsDiagSNonmeager Y) :
    IsDiagSNonmeager X := by
  rw [isDiagSNonmeager_iff, isDiagFamilyNonmeager_iff] at h ⊢
  intro P hP
  have hPnhds := isSemiNbhdDiag_iff_mem_nhds.mp (mem_semiNbhdDiagSet_iff.mp hP)
  have hQex : ∀ y : Y, ∃ V : Set X, IsRegularOpen V ∧ y.1 ∈ V ∧ V ⊆ diagSlice P y.1 :=
    fun y ↦ isSemiregularAt_iff_exists_isRegularOpen.mp (hreg y.1 y.2) (diagSlice P y.1)
      (hPnhds y.1)
  choose Q₀ hQ₀reg hyQ₀ hQ₀P using hQex
  let Q : Set (X × X) :=
    {p : X × X | (∃ hy : p.1 ∈ Y, p.2 ∈ Q₀ ⟨p.1, hy⟩) ∨ (p.1 ∉ Y ∧ p.2 ∈ diagSlice P p.1)}
  have hQmem : Q ∈ semiNbhdDiagSet X :=
    mem_semiNbhdDiagSet_iff.mpr (isSemiNbhdDiag_iff_mem_nhds.mpr fun x ↦ by
      by_cases hxY : x ∈ Y
      · have hslice : diagSlice Q x = Q₀ ⟨x, hxY⟩ := ext fun z ↦ by
          simp only [mem_diagSlice_iff, Q, mem_ofPred_eq]
          exact ⟨fun h ↦ h.elim (fun ⟨_, hz⟩ ↦ hz) (fun ⟨hnot, _⟩ ↦ (hnot hxY).elim),
            fun hz ↦ Or.inl ⟨hxY, hz⟩⟩
        rw [hslice]; exact (hQ₀reg ⟨x, hxY⟩).isOpen.mem_nhds (hyQ₀ ⟨x, hxY⟩)
      · have hslice : diagSlice Q x = diagSlice P x := ext fun z ↦ by
          simp only [mem_diagSlice_iff, Q, mem_ofPred_eq]
          exact ⟨fun h ↦ h.elim (fun ⟨hy, _⟩ ↦ (hxY hy).elim) (fun ⟨_, hz⟩ ↦ hz),
            fun hz ↦ Or.inr ⟨hxY, hz⟩⟩
        rw [hslice]; exact hPnhds x)
  have hQslice_eq : ∀ y : Y, diagSlice Q y.1 = Q₀ y := fun y ↦ ext fun z ↦ by
    simp only [mem_diagSlice_iff, Q, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hz⟩ ↦ hz) (fun ⟨hnot, _⟩ ↦ (hnot y.2).elim),
      fun hz ↦ Or.inl ⟨y.2, hz⟩⟩
  have hQslice_reg : ∀ y : Y, IsRegularOpen (diagSlice Q y.1) := fun y ↦
    hQslice_eq y ▸ hQ₀reg y
  have hQslice_sub : ∀ y : Y, diagSlice Q y.1 ⊆ diagSlice P y.1 := fun y ↦
    (hQslice_eq y).symm ▸ hQ₀P y
  obtain ⟨U, hUo, hUne, hres⟩ := exists_isOpen_nonempty_diagRestrict_mem_of_dense
    (h (diagRestrict Q Y) (mem_semiNbhdDiagSet_iff.mpr
      ((mem_semiNbhdDiagSet_iff.mp hQmem).diagRestrict Y)))
  have hYU : Dense ((Subtype.val : U → X) ⁻¹' Y) := dense_inter_isOpen_subtype hY hUo
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩ := (mem_nsfSection_iff.mp hres).1
  obtain ⟨M₀, hM₀, hM₀prod⟩ := (mem_nsfSection_iff.mp hres).2
  refine ⟨U, hUo, hUne, mem_nsfSection_iff.mpr ⟨⟨(a, b), mem_diagRestrict_iff.mpr
    (mem_diagSlice_iff.mp (hQslice_sub ⟨a.1, ha⟩ (mem_diagSlice_iff.mpr
      (mem_diagRestrict_iff.mp (mem_diagRestrict_iff.mp hab)))))⟩,
    Subtype.val '' M₀,
    (hYU.denseRange_val.dense_image continuous_subtype_val
      (dense_iff_closure_eq.mpr hM₀)).closure_eq, ?_⟩⟩
  rintro ⟨_, v⟩ ⟨⟨m₀, hm₀, rfl⟩, _⟩
  have hsubU : U ⊆ diagSlice Q m₀.1.1 :=
    (hQslice_reg ⟨m₀.1.1, m₀.2⟩).subset_of_dense_slice (S := diagSlice Q m₀.1.1) hUo
      (Dense.mono (s₁ := (Subtype.val : U → X) ⁻¹' Y)
        (s₂ := (Subtype.val : U → X) ⁻¹' diagSlice Q m₀.1.1)
        (fun u (hu : u.1 ∈ Y) ↦
          mem_diagSlice_iff.mpr (mem_diagRestrict_iff.mp (mem_diagRestrict_iff.mp
            (hM₀prod (mk_mem_prod hm₀ (mem_univ (Subtype.mk u hu))))))) hYU)
      (fun _ h ↦ h)
  exact mem_diagRestrict_iff.mpr (mem_diagSlice_iff.mp (hQslice_sub ⟨m₀.1.1, m₀.2⟩ (hsubU v.2)))

/-- Dense subspace permanence for $\Delta_s$-nonmeager spaces in a semiregular space. -/
theorem IsDiagSNonmeager.of_dense_of_isSemiregularSpace (hqr : IsSemiregularSpace X) {Y : Set X}
    (hY : Dense Y) (h : IsDiagSNonmeager Y) : IsDiagSNonmeager X :=
  h.of_dense_of_forall_isSemiregularAt hY fun y _ ↦
    (isSemiregularSpace_iff_forall_isSemiregularAt.mp hqr) y

end DiagonalBaireSpaces
end TopologicalSpace
