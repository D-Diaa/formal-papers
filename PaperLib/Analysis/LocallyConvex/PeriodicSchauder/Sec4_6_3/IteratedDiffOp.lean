/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.BruhatBornological
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.BruhatOperators

/-!
# Iterated Shift-Difference Operators, Split Homotopies, and Quotient Structure

For a modulated abelian topological group `G`, a subset `I ⊆ ℝ`, and a finite list `S : List G`
(representing a finite multiset of shift elements counted with multiplicity), this module develops:

1. **Iterated shift-difference operators** `P_S = P_{γ₁} ∘ ⋯ ∘ P_{γ_N}` on
   `ModulatedExpSchwartz G I`, `ModulatedSchwartz G`, and the strict-LF carrier
   `ModulatedExpBornological G I`, invariant under permutations of `S` and intertwining canonical
   inclusions and `G₁`-isotypic projections.
2. **Inductive left inverses `R_S` and entire-valued complementary projectors `Q_S`** whenever
   `1 < modReal γ` for every `γ ∈ S` (with `0 ∈ I` on `ModulatedExpSchwartz G I`), satisfying the
   exact split-homotopy identities `R_S ∘ P_S = id`, `P_S ∘ R_S + i ∘ Q_S = id`, and
   `Q_S ∘ P_S = 0`, together with commutation of `Q_S` with `G₁`-isotypic projections.
3. **Closed embeddings, closed ranges, cancellation, and quotient permanence**: `P_S` is a closed
   embedding with `range P_S = ker Q_S`, satisfies inductive cancellation
   `P_γ φ ∈ range P_{γ :: S₀} ↔ φ ∈ range P_{S₀}`, `ModulatedSchwartz G ⧸ range P_S` is
   Hausdorff, locally convex, bornological, and webbed (with a countable LF presentation), and
   `ModulatedExpBornological G I ⧸ range P_S^born` is webbed and maps continuously and bijectively
   onto `ModulatedExpSchwartz G I ⧸ range P_S`.

## Main declarations

- `ModulatedBruhat.modulatedExpIterDiffOp`, `ModulatedBruhat.modulatedSchwartzIterDiffOp`,
  `ModulatedBruhat.modulatedExpIterDiffOp_perm`,
  `ModulatedBruhat.modulatedSchwartzIterDiffOp_perm`
- `ModulatedBruhat.modulatedExpIterLeftInv`, `ModulatedBruhat.modulatedSchwartzIterLeftInv`,
  `ModulatedBruhat.modulatedSchwartzIterProjToEntire`,
  `ModulatedBruhat.modulatedExpIterProjToEntire`
- `ModulatedBruhat.isClosedEmbedding_modulatedExpIterDiffOp`,
  `ModulatedBruhat.isClosedEmbedding_modulatedSchwartzIterDiffOp`,
  `ModulatedBruhat.isClosed_range_modulatedExpIterDiffOp`,
  `ModulatedBruhat.isClosed_range_modulatedSchwartzIterDiffOp`,
  `ModulatedBruhat.range_modulatedExpIterDiffOp_eq_ker`,
  `ModulatedBruhat.range_modulatedSchwartzIterDiffOp_eq_ker`,
  `ModulatedBruhat.mem_range_modulatedExpIterDiffOp_cons_iff`,
  `ModulatedBruhat.mem_range_modulatedSchwartzIterDiffOp_cons_iff`
- `ModulatedBruhat.t2Space_modulatedExpQuotient`,
  `ModulatedBruhat.t2Space_modulatedSchwartzQuotient`,
  `ModulatedBruhat.bornologicalSpace_modulatedSchwartzQuotient`,
  `ModulatedBruhat.modulatedSchwartzQuotient_topology_eq_nat`
- `ModulatedBruhat.modulatedExpBornologicalIterDiffOp`,
  `ModulatedBruhat.modulatedExpBornologicalQuotientId`,
  `ModulatedBruhat.modulatedExpBornologicalQuotientId_bijective`,
  `ModulatedBruhat.webbedSpace_modulatedExpBornologicalQuotient`
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ComplexOrder NNReal SchwartzMap

namespace ModulatedBruhat

open PaperLib.ModulatedBruhat

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [ModulatedGroup G]

/-! ### Iterated shift-difference operators, left inverses, and complementary projectors -/

section IteratedOperators

/-- Identification of `modulatedEntireToExp I` with `modulatedExpIncl (Set.subset_univ I)`. -/
theorem modulatedEntireToExp_eq_expIncl (I : Set ℝ) :
    modulatedEntireToExp (G := G) I = modulatedExpIncl (Set.subset_univ I) := by
  ext φ χ u
  simp

/-- Identification of `modulatedEntireToSchwartz` with
`modulatedExpToSchwartz Set.univ (Set.mem_univ 0)`. -/
theorem modulatedEntireToSchwartz_eq_expToSchwartz :
    (modulatedEntireToSchwartz (G := G)) =
      modulatedExpToSchwartz Set.univ (Set.mem_univ 0) := by
  ext φ χ u
  simp

/-- Iterated shift-difference operator `P_S = P_{γ₁} ∘ ⋯ ∘ P_{γ_N}` on `ModulatedExpSchwartz G I`
for a finite list `S : List G` (counted with multiplicity). -/
def modulatedExpIterDiffOp (I : Set ℝ) :
    List G → (ModulatedExpSchwartz G I →L[ℂ] ModulatedExpSchwartz G I)
  | [] => ContinuousLinearMap.id ℂ (ModulatedExpSchwartz G I)
  | γ :: S => (modulatedExpDiffOp I γ).comp (modulatedExpIterDiffOp I S)

/-- Iterated shift-difference operator `P_S = P_{γ₁} ∘ ⋯ ∘ P_{γ_N}` on `ModulatedSchwartz G`
for a finite list `S : List G` (counted with multiplicity). -/
def modulatedSchwartzIterDiffOp :
    List G → (ModulatedSchwartz G →L[ℂ] ModulatedSchwartz G)
  | [] => ContinuousLinearMap.id ℂ (ModulatedSchwartz G)
  | γ :: S => (modulatedSchwartzDiffOp γ).comp (modulatedSchwartzIterDiffOp S)

@[simp]
theorem modulatedExpIterDiffOp_nil (I : Set ℝ) :
    modulatedExpIterDiffOp (G := G) I [] =
      ContinuousLinearMap.id ℂ (ModulatedExpSchwartz G I) := by rfl

@[simp]
theorem modulatedExpIterDiffOp_cons (I : Set ℝ) (γ : G) (S : List G) :
    modulatedExpIterDiffOp (G := G) I (γ :: S) =
      (modulatedExpDiffOp I γ).comp (modulatedExpIterDiffOp I S) := by rfl

theorem modulatedExpIterDiffOp_singleton (I : Set ℝ) (γ : G) :
    modulatedExpIterDiffOp (G := G) I [γ] = modulatedExpDiffOp I γ := by
  simp [modulatedExpIterDiffOp_cons, modulatedExpIterDiffOp_nil]

@[simp]
theorem modulatedExpIterDiffOp_append (I : Set ℝ) (S₁ S₂ : List G) :
    modulatedExpIterDiffOp (G := G) I (S₁ ++ S₂) =
      (modulatedExpIterDiffOp I S₁).comp (modulatedExpIterDiffOp I S₂) := by
  induction S₁ with
  | nil => simp
  | cons γ S₁ ih => simp [ih, ContinuousLinearMap.comp_assoc]

@[simp]
theorem modulatedSchwartzIterDiffOp_nil :
    modulatedSchwartzIterDiffOp (G := G) [] =
      ContinuousLinearMap.id ℂ (ModulatedSchwartz G) := by rfl

@[simp]
theorem modulatedSchwartzIterDiffOp_cons (γ : G) (S : List G) :
    modulatedSchwartzIterDiffOp (G := G) (γ :: S) =
      (modulatedSchwartzDiffOp γ).comp (modulatedSchwartzIterDiffOp S) := by rfl

theorem modulatedSchwartzIterDiffOp_singleton (γ : G) :
    modulatedSchwartzIterDiffOp (G := G) [γ] = modulatedSchwartzDiffOp γ := by
  simp [modulatedSchwartzIterDiffOp_cons, modulatedSchwartzIterDiffOp_nil]

@[simp]
theorem modulatedSchwartzIterDiffOp_append (S₁ S₂ : List G) :
    modulatedSchwartzIterDiffOp (G := G) (S₁ ++ S₂) =
      (modulatedSchwartzIterDiffOp S₁).comp (modulatedSchwartzIterDiffOp S₂) := by
  induction S₁ with
  | nil => simp
  | cons γ S₁ ih => simp [ih, ContinuousLinearMap.comp_assoc]

/-- `modulatedExpIterDiffOp` depends only on the underlying multiset of `S` (invariance under list
permutations). -/
theorem modulatedExpIterDiffOp_perm (I : Set ℝ) {S₁ S₂ : List G} (h : S₁.Perm S₂) :
    modulatedExpIterDiffOp (G := G) I S₁ = modulatedExpIterDiffOp I S₂ := by
  induction h with
  | nil => rfl
  | cons γ _ ih => simp [ih]
  | swap γ₁ γ₂ S =>
    simp only [modulatedExpIterDiffOp_cons, ← ContinuousLinearMap.comp_assoc,
      modulatedExpDiffOp_comm I γ₂ γ₁]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `modulatedSchwartzIterDiffOp` depends only on the underlying multiset of `S` (invariance under
list permutations). -/
theorem modulatedSchwartzIterDiffOp_perm {S₁ S₂ : List G} (h : S₁.Perm S₂) :
    modulatedSchwartzIterDiffOp (G := G) S₁ = modulatedSchwartzIterDiffOp S₂ := by
  induction h with
  | nil => rfl
  | cons γ _ ih => simp [ih]
  | swap γ₁ γ₂ S =>
    simp only [modulatedSchwartzIterDiffOp_cons, ← ContinuousLinearMap.comp_assoc,
      modulatedSchwartzDiffOp_comm γ₂ γ₁]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `modulatedExpIncl` intertwines `modulatedExpIterDiffOp`. -/
theorem modulatedExpIncl_comp_iterDiffOp {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) (S : List G) :
    (modulatedExpIncl (G := G) h).comp (modulatedExpIterDiffOp I₂ S) =
      (modulatedExpIterDiffOp I₁ S).comp (modulatedExpIncl h) := by
  induction S with
  | nil => simp
  | cons γ S ih =>
    rw [modulatedExpIterDiffOp_cons, modulatedExpIterDiffOp_cons,
      ← ContinuousLinearMap.comp_assoc, modulatedExpIncl_comp_diffOp,
      ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc]

/-- `modulatedEntireToExp` intertwines `modulatedExpIterDiffOp`. -/
theorem modulatedEntireToExp_comp_iterDiffOp (I : Set ℝ) (S : List G) :
    (modulatedEntireToExp (G := G) I).comp (modulatedExpIterDiffOp Set.univ S) =
      (modulatedExpIterDiffOp I S).comp (modulatedEntireToExp I) := by
  rw [modulatedEntireToExp_eq_expIncl]
  exact modulatedExpIncl_comp_iterDiffOp (Set.subset_univ I) S

/-- `modulatedExpToSchwartz` intertwines `modulatedExpIterDiffOp` with
`modulatedSchwartzIterDiffOp`. -/
theorem modulatedExpToSchwartz_comp_iterDiffOp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G) :
    (modulatedExpToSchwartz (G := G) I h0).comp (modulatedExpIterDiffOp I S) =
      (modulatedSchwartzIterDiffOp S).comp (modulatedExpToSchwartz I h0) := by
  induction S with
  | nil => simp
  | cons γ S ih =>
    rw [modulatedExpIterDiffOp_cons, modulatedSchwartzIterDiffOp_cons,
      ← ContinuousLinearMap.comp_assoc, modulatedExpToSchwartz_comp_diffOp,
      ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc]

/-- `modulatedEntireToSchwartz` intertwines `modulatedExpIterDiffOp Set.univ` with
`modulatedSchwartzIterDiffOp`. -/
theorem modulatedEntireToSchwartz_comp_iterDiffOp (S : List G) :
    (modulatedEntireToSchwartz (G := G)).comp (modulatedExpIterDiffOp Set.univ S) =
      (modulatedSchwartzIterDiffOp S).comp modulatedEntireToSchwartz := by
  rw [modulatedEntireToSchwartz_eq_expToSchwartz]
  exact modulatedExpToSchwartz_comp_iterDiffOp Set.univ (Set.mem_univ 0) S

/-- `modulatedExpIsotypicProj` commutes with `modulatedExpIterDiffOp`. -/
theorem modulatedExpIsotypicProj_comp_iterDiffOp (I : Set ℝ)
    (χ : PontryaginDual (normOneSubgroup G)) (S : List G) :
    (modulatedExpIsotypicProj (G := G) I χ).comp (modulatedExpIterDiffOp I S) =
      (modulatedExpIterDiffOp I S).comp (modulatedExpIsotypicProj I χ) := by
  induction S with
  | nil => simp
  | cons γ S ih =>
    rw [modulatedExpIterDiffOp_cons, ← ContinuousLinearMap.comp_assoc,
      modulatedExpIsotypicProj_comp_diffOp, ContinuousLinearMap.comp_assoc, ih,
      ← ContinuousLinearMap.comp_assoc]

/-- `modulatedSchwartzIsotypicProj` commutes with `modulatedSchwartzIterDiffOp`. -/
theorem modulatedSchwartzIsotypicProj_comp_iterDiffOp
    (χ : PontryaginDual (normOneSubgroup G)) (S : List G) :
    (modulatedSchwartzIsotypicProj (G := G) χ).comp (modulatedSchwartzIterDiffOp S) =
      (modulatedSchwartzIterDiffOp S).comp (modulatedSchwartzIsotypicProj χ) := by
  induction S with
  | nil => simp
  | cons γ S ih =>
    rw [modulatedSchwartzIterDiffOp_cons, ← ContinuousLinearMap.comp_assoc,
      modulatedSchwartzIsotypicProj_comp_diffOp, ContinuousLinearMap.comp_assoc, ih,
      ← ContinuousLinearMap.comp_assoc]

/-- Inductive continuous linear left inverse `R_S` of `modulatedExpIterDiffOp I S` when `0 ∈ I`
and `1 < modReal γ` for every `γ ∈ S`. -/
def modulatedExpIterLeftInv (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) :
    (S : List G) → (∀ γ ∈ S, 1 < modReal γ) →
      (ModulatedExpSchwartz G I →L[ℂ] ModulatedExpSchwartz G I)
  | [], _ => ContinuousLinearMap.id ℂ (ModulatedExpSchwartz G I)
  | γ :: S, hS =>
    (modulatedExpIterLeftInv I h0 S fun δ hδ ↦ hS δ (List.mem_cons_of_mem γ hδ)).comp
      (modulatedExpLeftInv I h0 (hS γ List.mem_cons_self))

/-- Inductive continuous linear left inverse `R_S` of `modulatedSchwartzIterDiffOp S` for a list
`S` of elements of modulus strictly greater than `1`. -/
def modulatedSchwartzIterLeftInv :
    (S : List G) → (∀ γ ∈ S, 1 < modReal γ) →
      (ModulatedSchwartz G →L[ℂ] ModulatedSchwartz G)
  | [], _ => ContinuousLinearMap.id ℂ (ModulatedSchwartz G)
  | γ :: S, hS =>
    (modulatedSchwartzIterLeftInv S fun δ hδ ↦ hS δ (List.mem_cons_of_mem γ hδ)).comp
      (modulatedSchwartzLeftInv (hS γ List.mem_cons_self))

/-- Inductive entire-valued complementary projector `Q_S : S(G) →L[ℂ] S_E(G)` satisfying
`P_S ∘ R_S + i ∘ Q_S = id` and `Q_S ∘ P_S = 0`. -/
def modulatedSchwartzIterProjToEntire :
    (S : List G) → (∀ γ ∈ S, 1 < modReal γ) →
      (ModulatedSchwartz G →L[ℂ] ModulatedEntireSchwartz G)
  | [], _ => 0
  | γ :: S, hS =>
    modulatedSchwartzProjToEntire (hS γ List.mem_cons_self) +
      (modulatedExpDiffOp Set.univ γ).comp
        ((modulatedSchwartzIterProjToEntire S fun δ hδ ↦ hS δ (List.mem_cons_of_mem γ hδ)).comp
          (modulatedSchwartzLeftInv (hS γ List.mem_cons_self)))

/-- Inductive entire-valued complementary projector `Q_S : S_I(G) →L[ℂ] S_E(G)` when `0 ∈ I`. -/
def modulatedExpIterProjToEntire (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    ModulatedExpSchwartz G I →L[ℂ] ModulatedEntireSchwartz G :=
  (modulatedSchwartzIterProjToEntire S hS).comp (modulatedExpToSchwartz I h0)

@[simp]
theorem modulatedExpIterProjToEntire_apply (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) (φ : ModulatedExpSchwartz G I) :
    modulatedExpIterProjToEntire I h0 S hS φ =
      modulatedSchwartzIterProjToEntire S hS (modulatedExpToSchwartz I h0 φ) := by rfl

/-- `modulatedExpToSchwartz` intertwines `modulatedExpIterLeftInv` with
`modulatedSchwartzIterLeftInv`. -/
theorem modulatedExpToSchwartz_comp_iterLeftInv (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedExpToSchwartz (G := G) I h0).comp (modulatedExpIterLeftInv I h0 S hS) =
      (modulatedSchwartzIterLeftInv S hS).comp (modulatedExpToSchwartz I h0) := by
  induction S with
  | nil => simp [modulatedExpIterLeftInv, modulatedSchwartzIterLeftInv]
  | cons γ S ih =>
    simp only [modulatedExpIterLeftInv, modulatedSchwartzIterLeftInv]
    rw [← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc,
      modulatedExpToSchwartz_comp_leftInv, ← ContinuousLinearMap.comp_assoc]

/-- `R_S ∘ P_S = id` on `ModulatedExpSchwartz G I` when `0 ∈ I`. -/
theorem modulatedExpIterLeftInv_comp_iterDiffOp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedExpIterLeftInv (G := G) I h0 S hS).comp (modulatedExpIterDiffOp I S) =
      ContinuousLinearMap.id ℂ (ModulatedExpSchwartz G I) := by
  induction S with
  | nil => simp [modulatedExpIterLeftInv]
  | cons γ S ih =>
    simp only [modulatedExpIterLeftInv, modulatedExpIterDiffOp_cons]
    rw [ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (modulatedExpLeftInv I h0 _),
      modulatedExpLeftInv_comp_diffOp, ContinuousLinearMap.id_comp, ih]

/-- `R_S ∘ P_S = id` on `ModulatedSchwartz G`. -/
theorem modulatedSchwartzIterLeftInv_comp_iterDiffOp (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedSchwartzIterLeftInv (G := G) S hS).comp (modulatedSchwartzIterDiffOp S) =
      ContinuousLinearMap.id ℂ (ModulatedSchwartz G) := by
  induction S with
  | nil => simp [modulatedSchwartzIterLeftInv]
  | cons γ S ih =>
    simp only [modulatedSchwartzIterLeftInv, modulatedSchwartzIterDiffOp_cons]
    rw [ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (modulatedSchwartzLeftInv _),
      modulatedSchwartzLeftInv_comp_diffOp, ContinuousLinearMap.id_comp, ih]

/-- Exact split homotopy `P_S ∘ R_S + i ∘ Q_S = id` on `ModulatedSchwartz G`. -/
theorem modulatedSchwartzIterDiffOp_comp_leftInv_add_proj (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedSchwartzIterDiffOp (G := G) S).comp (modulatedSchwartzIterLeftInv S hS) +
        modulatedEntireToSchwartz.comp (modulatedSchwartzIterProjToEntire S hS) =
      ContinuousLinearMap.id ℂ (ModulatedSchwartz G) := by
  induction S with
  | nil =>
    simp [modulatedSchwartzIterLeftInv, modulatedSchwartzIterProjToEntire]
  | cons γ S ih =>
    have hγ : 1 < modReal γ := hS γ List.mem_cons_self
    have hS₀ : ∀ δ ∈ S, 1 < modReal δ := fun δ hδ ↦ hS δ (List.mem_cons_of_mem γ hδ)
    refine ContinuousLinearMap.ext fun φ ↦ ?_
    have hInter :
        modulatedEntireToSchwartz
            (modulatedExpDiffOp Set.univ γ
              (modulatedSchwartzIterProjToEntire S hS₀ (modulatedSchwartzLeftInv hγ φ))) =
          modulatedSchwartzDiffOp γ
            (modulatedEntireToSchwartz
              (modulatedSchwartzIterProjToEntire S hS₀ (modulatedSchwartzLeftInv hγ φ))) := by
      rw [modulatedEntireToSchwartz_eq_expToSchwartz]
      exact DFunLike.congr_fun
        (modulatedExpToSchwartz_comp_diffOp Set.univ (Set.mem_univ 0) γ) _
    have hIH := DFunLike.congr_fun (ih hS₀) (modulatedSchwartzLeftInv hγ φ)
    have hBase := DFunLike.congr_fun (modulatedSchwartzDiffOp_comp_leftInv_add_proj (G := G) hγ) φ
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      at hIH hBase ⊢
    simp only [modulatedSchwartzIterDiffOp_cons, modulatedSchwartzIterLeftInv,
      modulatedSchwartzIterProjToEntire, ContinuousLinearMap.comp_apply, add_apply, map_add]
    rw [hInter]
    calc
      modulatedSchwartzDiffOp γ
          (modulatedSchwartzIterDiffOp S
            (modulatedSchwartzIterLeftInv S hS₀ (modulatedSchwartzLeftInv hγ φ))) +
        (modulatedEntireToSchwartz (modulatedSchwartzProjToEntire hγ φ) +
          modulatedSchwartzDiffOp γ
            (modulatedEntireToSchwartz
              (modulatedSchwartzIterProjToEntire S hS₀ (modulatedSchwartzLeftInv hγ φ))))
          = modulatedSchwartzDiffOp γ
              (modulatedSchwartzIterDiffOp S
                (modulatedSchwartzIterLeftInv S hS₀ (modulatedSchwartzLeftInv hγ φ)) +
                modulatedEntireToSchwartz
                  (modulatedSchwartzIterProjToEntire S hS₀ (modulatedSchwartzLeftInv hγ φ))) +
              modulatedEntireToSchwartz (modulatedSchwartzProjToEntire hγ φ) := by
                rw [map_add]; abel
      _ = modulatedSchwartzDiffOp γ (modulatedSchwartzLeftInv hγ φ) +
            modulatedEntireToSchwartz (modulatedSchwartzProjToEntire hγ φ) := by rw [hIH]
      _ = φ := hBase

/-- Exact split homotopy `P_S ∘ R_S + i ∘ Q_S = id` on `ModulatedExpSchwartz G I` when `0 ∈ I`. -/
theorem modulatedExpIterDiffOp_comp_leftInv_add_proj (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedExpIterDiffOp (G := G) I S).comp (modulatedExpIterLeftInv I h0 S hS) +
        (modulatedEntireToExp I).comp (modulatedExpIterProjToEntire I h0 S hS) =
      ContinuousLinearMap.id ℂ (ModulatedExpSchwartz G I) := by
  refine ContinuousLinearMap.ext fun φ ↦ modulatedExpToSchwartz_injective I h0 ?_
  have hP := DFunLike.congr_fun (modulatedExpToSchwartz_comp_iterDiffOp (G := G) I h0 S)
    (modulatedExpIterLeftInv I h0 S hS φ)
  have hR := DFunLike.congr_fun
    (modulatedExpToSchwartz_comp_iterLeftInv (G := G) I h0 S hS) φ
  have hE := DFunLike.congr_fun (modulatedExpToSchwartz_comp_entireToExp (G := G) I h0)
    (modulatedSchwartzIterProjToEntire S hS (modulatedExpToSchwartz I h0 φ))
  have hid := DFunLike.congr_fun
    (modulatedSchwartzIterDiffOp_comp_leftInv_add_proj (G := G) S hS)
    (modulatedExpToSchwartz I h0 φ)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    at hP hR hE hid ⊢
  simp only [map_add, modulatedExpIterProjToEntire, ContinuousLinearMap.comp_apply]
  rw [hP, hR, hE, hid]

/-- `Q_S ∘ P_S = 0` from `ModulatedSchwartz G` to `ModulatedEntireSchwartz G`. -/
theorem modulatedSchwartzIterProjToEntire_comp_iterDiffOp (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedSchwartzIterProjToEntire (G := G) S hS).comp (modulatedSchwartzIterDiffOp S) = 0 := by
  induction S with
  | nil => simp [modulatedSchwartzIterProjToEntire]
  | cons γ S ih =>
    have hγ : 1 < modReal γ := hS γ List.mem_cons_self
    have hS₀ : ∀ δ ∈ S, 1 < modReal δ := fun δ hδ ↦ hS δ (List.mem_cons_of_mem γ hδ)
    refine ContinuousLinearMap.ext fun φ ↦ ?_
    have hQγ := DFunLike.congr_fun (modulatedSchwartzProjToEntire_comp_diffOp (G := G) hγ)
      (modulatedSchwartzIterDiffOp S φ)
    have hRγ := DFunLike.congr_fun (modulatedSchwartzLeftInv_comp_diffOp (G := G) hγ)
      (modulatedSchwartzIterDiffOp S φ)
    have hIH := DFunLike.congr_fun (ih hS₀) φ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zero_apply]
      at hQγ hRγ hIH ⊢
    simp only [modulatedSchwartzIterProjToEntire, modulatedSchwartzIterDiffOp_cons,
      ContinuousLinearMap.comp_apply, add_apply]
    rw [hQγ, hRγ, hIH, map_zero, add_zero]

/-- `Q_S ∘ P_S = 0` from `ModulatedExpSchwartz G I` to `ModulatedEntireSchwartz G` when
`0 ∈ I`. -/
theorem modulatedExpIterProjToEntire_comp_iterDiffOp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedExpIterProjToEntire (G := G) I h0 S hS).comp (modulatedExpIterDiffOp I S) = 0 := by
  rw [modulatedExpIterProjToEntire, ContinuousLinearMap.comp_assoc,
    modulatedExpToSchwartz_comp_iterDiffOp, ← ContinuousLinearMap.comp_assoc,
    modulatedSchwartzIterProjToEntire_comp_iterDiffOp, ContinuousLinearMap.zero_comp]

/-- `Q_S` commutes with `G₁`-isotypic projections `Π_χ` on `ModulatedSchwartz G`. -/
theorem modulatedExpIsotypicProj_comp_iterProjToEntire (χ : PontryaginDual (normOneSubgroup G))
    (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedExpIsotypicProj (G := G) Set.univ χ).comp (modulatedSchwartzIterProjToEntire S hS) =
      (modulatedSchwartzIterProjToEntire S hS).comp (modulatedSchwartzIsotypicProj χ) := by
  induction S with
  | nil => simp [modulatedSchwartzIterProjToEntire]
  | cons γ S ih =>
    have hγ : 1 < modReal γ := hS γ List.mem_cons_self
    have hS₀ : ∀ δ ∈ S, 1 < modReal δ := fun δ hδ ↦ hS δ (List.mem_cons_of_mem γ hδ)
    refine ContinuousLinearMap.ext fun φ ↦ ?_
    have hQγ := DFunLike.congr_fun (modulatedExpIsotypicProj_comp_projToEntire (G := G) χ hγ) φ
    have hPγ := DFunLike.congr_fun (modulatedExpIsotypicProj_comp_diffOp (G := G) Set.univ χ γ)
      (modulatedSchwartzIterProjToEntire S hS₀ (modulatedSchwartzLeftInv hγ φ))
    have hIH := DFunLike.congr_fun (ih hS₀) (modulatedSchwartzLeftInv hγ φ)
    have hRγ := DFunLike.congr_fun (modulatedSchwartzIsotypicProj_comp_leftInv (G := G) χ hγ) φ
    simp only [ContinuousLinearMap.comp_apply] at hQγ hPγ hIH hRγ ⊢
    simp only [modulatedSchwartzIterProjToEntire, add_apply, map_add,
      ContinuousLinearMap.comp_apply]
    rw [hQγ, hPγ, hIH, hRγ]

/-- On `ModulatedEntireSchwartz G`, `Q_S (i φ) - φ` lies in `range P_S`. -/
theorem modulatedSchwartzIterProjToEntire_comp_entireToSchwartz_sub_mem_range (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) (φ : ModulatedEntireSchwartz G) :
    modulatedSchwartzIterProjToEntire S hS (modulatedEntireToSchwartz φ) - φ ∈
      LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap := by
  refine ⟨-(modulatedExpIterLeftInv Set.univ (Set.mem_univ 0) S hS φ), ?_⟩
  have hid := DFunLike.congr_fun
    (modulatedExpIterDiffOp_comp_leftInv_add_proj (G := G) Set.univ (Set.mem_univ 0) S hS) φ
  have hQ : modulatedEntireToExp Set.univ
        (modulatedExpIterProjToEntire Set.univ (Set.mem_univ 0) S hS φ) =
      modulatedSchwartzIterProjToEntire S hS (modulatedEntireToSchwartz φ) := by
    apply modulatedExpToSchwartz_injective Set.univ (Set.mem_univ 0)
    have hE := DFunLike.congr_fun
      (modulatedExpToSchwartz_comp_entireToExp (G := G) Set.univ (Set.mem_univ 0))
      (modulatedExpIterProjToEntire Set.univ (Set.mem_univ 0) S hS φ)
    simp only [ContinuousLinearMap.comp_apply, modulatedExpIterProjToEntire] at hE ⊢
    rw [hE, modulatedEntireToSchwartz_eq_expToSchwartz]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
  rw [hQ] at hid
  change modulatedExpIterDiffOp Set.univ S
    (-(modulatedExpIterLeftInv Set.univ (Set.mem_univ 0) S hS φ)) = _
  rw [map_neg]
  exact eq_sub_of_add_eq (by rw [neg_add_eq_sub, sub_eq_iff_eq_add, add_comm]; exact hid.symm)

/-- On `ModulatedEntireSchwartz G`, `Q_S^I (i φ) - φ` lies in `range P_S` when `0 ∈ I`. -/
theorem modulatedExpIterProjToEntire_comp_entireToExp_sub_mem_range (I : Set ℝ) (h0 : (0 : ℝ) ∈ I)
    (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) (φ : ModulatedEntireSchwartz G) :
    modulatedExpIterProjToEntire I h0 S hS (modulatedEntireToExp I φ) - φ ∈
      LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap := by
  have hEq : modulatedExpIterProjToEntire I h0 S hS (modulatedEntireToExp I φ) =
      modulatedSchwartzIterProjToEntire S hS (modulatedEntireToSchwartz φ) := by
    rw [modulatedExpIterProjToEntire, ContinuousLinearMap.comp_apply]
    have hE := DFunLike.congr_fun (modulatedExpToSchwartz_comp_entireToExp (G := G) I h0) φ
    simpa using congrArg (modulatedSchwartzIterProjToEntire S hS) hE
  rw [hEq]
  exact modulatedSchwartzIterProjToEntire_comp_entireToSchwartz_sub_mem_range S hS φ

end IteratedOperators

/-! ### Closed embeddings, closed ranges, cancellation, and quotient permanence -/

section ClosedRangeAndQuotientStructure

/-- `modulatedExpIterDiffOp I S` is a closed topological embedding whenever `0 ∈ I` and
`1 < modReal γ` for all `γ ∈ S`. -/
theorem isClosedEmbedding_modulatedExpIterDiffOp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Topology.IsClosedEmbedding (modulatedExpIterDiffOp (G := G) I S) := by
  have _ : T2Space (ModulatedExpSchwartz G I) := modulatedExp_t2Space ⟨0, h0⟩
  exact isClosedEmbedding_of_leftInverse (modulatedExpIterLeftInv_comp_iterDiffOp I h0 S hS)

/-- `modulatedSchwartzIterDiffOp S` is a closed topological embedding whenever `1 < modReal γ` for
all `γ ∈ S`. -/
theorem isClosedEmbedding_modulatedSchwartzIterDiffOp (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Topology.IsClosedEmbedding (modulatedSchwartzIterDiffOp (G := G) S) :=
  isClosedEmbedding_of_leftInverse (modulatedSchwartzIterLeftInv_comp_iterDiffOp S hS)

/-- The range `P_S(S_I(G))` is closed in `ModulatedExpSchwartz G I` whenever `0 ∈ I` and
`1 < modReal γ` for all `γ ∈ S`. -/
theorem isClosed_range_modulatedExpIterDiffOp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    IsClosed (LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap :
      Set (ModulatedExpSchwartz G I)) := by
  have _ : T2Space (ModulatedExpSchwartz G I) := modulatedExp_t2Space ⟨0, h0⟩
  exact isClosed_range_of_leftInverse (modulatedExpIterLeftInv_comp_iterDiffOp I h0 S hS)

/-- The range `P_S(S(G))` is closed in `ModulatedSchwartz G`. -/
theorem isClosed_range_modulatedSchwartzIterDiffOp (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    IsClosed (LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap :
      Set (ModulatedSchwartz G)) :=
  isClosed_range_of_leftInverse (modulatedSchwartzIterLeftInv_comp_iterDiffOp S hS)

/-- Exact characterization `range P_S = ker Q_S` on `ModulatedExpSchwartz G I` when `0 ∈ I`. -/
theorem range_modulatedExpIterDiffOp_eq_ker (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap =
      LinearMap.ker (modulatedExpIterProjToEntire (G := G) I h0 S hS).toLinearMap :=
  range_eq_ker_of_splitHomotopy
    (modulatedExpIterDiffOp_comp_leftInv_add_proj I h0 S hS)
    (modulatedExpIterProjToEntire_comp_iterDiffOp I h0 S hS)

/-- Exact characterization `range P_S = ker Q_S` on `ModulatedSchwartz G`. -/
theorem range_modulatedSchwartzIterDiffOp_eq_ker (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap =
      LinearMap.ker (modulatedSchwartzIterProjToEntire (G := G) S hS).toLinearMap :=
  range_eq_ker_of_splitHomotopy
    (modulatedSchwartzIterDiffOp_comp_leftInv_add_proj S hS)
    (modulatedSchwartzIterProjToEntire_comp_iterDiffOp S hS)

/-- Cancellation lemma on `S_I(G)`: for `0 ∈ I` and `1 < modReal γ`,
`P_γ φ ∈ range P_{γ :: S₀}` if and only if `φ ∈ range P_{S₀}`. -/
theorem mem_range_modulatedExpIterDiffOp_cons_iff (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G}
    (hγ : 1 < modReal γ) (S₀ : List G) (φ : ModulatedExpSchwartz G I) :
    modulatedExpDiffOp I γ φ ∈
        LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap ↔
      φ ∈ LinearMap.range (modulatedExpIterDiffOp (G := G) I S₀).toLinearMap := by
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, ?_⟩
    have hLeft := congrArg (modulatedExpLeftInv I h0 hγ) hψ
    have h1 := DFunLike.congr_fun (modulatedExpLeftInv_comp_diffOp (G := G) I h0 hγ)
      (modulatedExpIterDiffOp I S₀ ψ)
    have h2 := DFunLike.congr_fun (modulatedExpLeftInv_comp_diffOp (G := G) I h0 hγ) φ
    simpa using h1.symm.trans (hLeft.trans h2)
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ, rfl⟩

/-- Cancellation lemma on `S(G)`: for `1 < modReal γ`, `P_γ φ ∈ range P_{γ :: S₀}` if and only if
`φ ∈ range P_{S₀}`. -/
theorem mem_range_modulatedSchwartzIterDiffOp_cons_iff {γ : G} (hγ : 1 < modReal γ) (S₀ : List G)
    (φ : ModulatedSchwartz G) :
    modulatedSchwartzDiffOp γ φ ∈
        LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap ↔
      φ ∈ LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S₀).toLinearMap := by
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, ?_⟩
    have hLeft := congrArg (modulatedSchwartzLeftInv hγ) hψ
    have h1 := DFunLike.congr_fun (modulatedSchwartzLeftInv_comp_diffOp (G := G) hγ)
      (modulatedSchwartzIterDiffOp S₀ ψ)
    have h2 := DFunLike.congr_fun (modulatedSchwartzLeftInv_comp_diffOp (G := G) hγ) φ
    simpa using h1.symm.trans (hLeft.trans h2)
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ, rfl⟩

/-- The quotient `S_I(G) / P_S S_I(G)` is Hausdorff when `0 ∈ I` and `1 < modReal γ` for all
`γ ∈ S`. -/
theorem t2Space_modulatedExpQuotient (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    T2Space (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) :=
  t2Space_quotient_of_isClosed (isClosed_range_modulatedExpIterDiffOp I h0 S hS)

/-- The quotient `S(G) / P_S S(G)` is Hausdorff. -/
theorem t2Space_modulatedSchwartzQuotient (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    T2Space (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) :=
  t2Space_quotient_of_isClosed (isClosed_range_modulatedSchwartzIterDiffOp S hS)

/-- The quotient `S_I(G) / P_S S_I(G)` is locally convex over `ℂ`. -/
theorem locallyConvexSpace_modulatedExpQuotient (I : Set ℝ) (S : List G) :
    LocallyConvexSpace ℂ (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) :=
  locallyConvexSpace_quotient _

/-- The quotient `S(G) / P_S S(G)` is locally convex over `ℂ`. -/
theorem locallyConvexSpace_modulatedSchwartzQuotient (S : List G) :
    LocallyConvexSpace ℂ (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) :=
  locallyConvexSpace_quotient _

/-- The quotient `S(G) / P_S S(G)` is bornological over `ℂ`. -/
theorem bornologicalSpace_modulatedSchwartzQuotient (S : List G) :
    BornologicalSpace ℂ (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) :=
  bornologicalSpace_quotient _

/-- When `G` is Hausdorff and second countable, `S(G) / P_S S(G)` is webbed over `ℂ`. -/
theorem webbedSpace_modulatedSchwartzQuotient [T2Space G] [SecondCountableTopology G] (S : List G) :
    WebbedSpace ℂ (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) := by
  have _ : WebbedSpace ℂ (ModulatedSchwartz G) := modulatedSchwartz_webbedSpace
  exact WebbedSpace.of_continuous_surjective _ (Submodule.continuous_mkQ _)
    (Submodule.mkQ_surjective _)

/-- The quotient topology on `ModulatedSchwartz G ⧸ range P_S` agrees with the countable final
locally convex topology generated by the step inclusions composed with the quotient map. -/
theorem modulatedSchwartzQuotient_topology_eq_nat (S : List G)
    (e : ℕ → Finset (PontryaginDual (normOneSubgroup G))) (he : Function.Surjective e) :
    (inferInstance : TopologicalSpace (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap)) =
      TauCeti.finalLocallyConvexTopology
        (fun n : ℕ ↦ ((LinearMap.range
          (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap).mkQ.restrictScalars ℝ).comp
            ((schwartzStepInclLM (G := G) (e n)).restrictScalars ℝ)) :=
  quotient_finalLocallyConvexTopology_eq _ (modulatedSchwartz_topology_eq_nat e he) _

end ClosedRangeAndQuotientStructure

/-! ### Strict-LF iterated shift-difference operators and bornological quotients -/

section BornologicalIterated

/-- Shift-difference operator `P_γ` on the strict-LF bornological space
`ModulatedExpBornological G I`. -/
def modulatedExpBornologicalDiffOp (I : Set ℝ) (γ : G) :
    ModulatedExpBornological G I →L[ℂ] ModulatedExpBornological G I :=
  liftModulatedExpBornological
    { toFun := fun φ ↦ ⟨modulatedExpDiffOp I γ φ.toExp⟩
      map_add' := fun φ ψ ↦ ModulatedExpBornological.ext <| by simp [map_add]
      map_smul' := fun c φ ↦ ModulatedExpBornological.ext <| by simp [map_smul] }
    fun F ↦ by
      classical
      have hEq :
          (fun φ : ModulatedExpStep G I F ↦
            (⟨modulatedExpDiffOp I γ (expStepInclBornologicalLM I F φ).toExp⟩ :
              ModulatedExpBornological G I)) =
            (expStepInclBornological I F).comp (expStepDiffOp I F γ) := by
        funext φ
        apply ModulatedExpBornological.ext
        rw [ContinuousLinearMap.comp_apply, expStepInclBornological_apply,
          expStepInclBornologicalLM_toExp, expStepInclBornologicalLM_toExp]
        refine ModulatedExpSchwartz.ext <| funext fun χ ↦ ?_
        rw [modulatedExpDiffOp_coeff, expStepInclLM_coeff, expStepInclLM_coeff]
        by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ]
      change Continuous fun φ : ModulatedExpStep G I F ↦
        (⟨modulatedExpDiffOp I γ (expStepInclBornologicalLM I F φ).toExp⟩ :
          ModulatedExpBornological G I)
      rw [hEq]
      exact ((expStepInclBornological I F).comp (expStepDiffOp I F γ)).continuous

@[simp]
theorem modulatedExpBornologicalDiffOp_toExp (I : Set ℝ) (γ : G)
    (φ : ModulatedExpBornological G I) :
    (modulatedExpBornologicalDiffOp I γ φ).toExp = modulatedExpDiffOp I γ φ.toExp := by
  rw [modulatedExpBornologicalDiffOp, liftModulatedExpBornological_apply]
  rfl

/-- Iterated shift-difference operator `P_S` on the strict-LF bornological space
`ModulatedExpBornological G I`. -/
def modulatedExpBornologicalIterDiffOp (I : Set ℝ) :
    List G → (ModulatedExpBornological G I →L[ℂ] ModulatedExpBornological G I)
  | [] => ContinuousLinearMap.id ℂ (ModulatedExpBornological G I)
  | γ :: S =>
    (modulatedExpBornologicalDiffOp I γ).comp (modulatedExpBornologicalIterDiffOp I S)

@[simp]
theorem modulatedExpBornologicalIterDiffOp_nil (I : Set ℝ) :
    modulatedExpBornologicalIterDiffOp (G := G) I [] =
      ContinuousLinearMap.id ℂ (ModulatedExpBornological G I) := by rfl

@[simp]
theorem modulatedExpBornologicalIterDiffOp_cons (I : Set ℝ) (γ : G) (S : List G) :
    modulatedExpBornologicalIterDiffOp (G := G) I (γ :: S) =
      (modulatedExpBornologicalDiffOp I γ).comp (modulatedExpBornologicalIterDiffOp I S) := by
  rfl

@[simp]
theorem modulatedExpBornologicalIterDiffOp_toExp (I : Set ℝ) (S : List G)
    (φ : ModulatedExpBornological G I) :
    (modulatedExpBornologicalIterDiffOp I S φ).toExp = modulatedExpIterDiffOp I S φ.toExp := by
  induction S with
  | nil => simp
  | cons γ S ih =>
    simp only [modulatedExpBornologicalIterDiffOp_cons, modulatedExpIterDiffOp_cons,
      ContinuousLinearMap.comp_apply, modulatedExpBornologicalDiffOp_toExp, ih]

/-- `modulatedExpBornologicalId I` intertwines `modulatedExpBornologicalIterDiffOp` with
`modulatedExpIterDiffOp`. -/
theorem modulatedExpBornologicalId_comp_iterDiffOp (I : Set ℝ) (S : List G) :
    (modulatedExpBornologicalId (G := G) I).comp (modulatedExpBornologicalIterDiffOp I S) =
      (modulatedExpIterDiffOp I S).comp (modulatedExpBornologicalId I) := by
  ext φ χ u
  simp

/-- Membership of `φ : ModulatedExpBornological G I` in `range P_S^born` is equivalent to
membership of `φ.toExp` in `range P_S`. -/
theorem mem_range_modulatedExpBornologicalIterDiffOp_iff (I : Set ℝ) (S : List G)
    (φ : ModulatedExpBornological G I) :
    φ ∈ LinearMap.range (modulatedExpBornologicalIterDiffOp (G := G) I S).toLinearMap ↔
      φ.toExp ∈ LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap := by
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.toExp, ?_⟩
    change modulatedExpIterDiffOp I S ψ.toExp = φ.toExp
    rw [← modulatedExpBornologicalIterDiffOp_toExp]
    exact congrArg ModulatedExpBornological.toExp hψ
  · rintro ⟨ψ, hψ⟩
    refine ⟨⟨ψ⟩, ModulatedExpBornological.ext ?_⟩
    change (modulatedExpBornologicalIterDiffOp I S ⟨ψ⟩).toExp = φ.toExp
    rw [modulatedExpBornologicalIterDiffOp_toExp]
    exact hψ

/-- With respect to the strict-LF bornological topology on `S_I(G)`, `range P_S` remains closed
whenever `0 ∈ I` and `1 < modReal γ` for all `γ ∈ S` (as the preimage of `range P_S = ker Q_S`
under the continuous identity `modulatedExpBornologicalId I`). -/
theorem isClosed_range_modulatedExpBornologicalIterDiffOp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I)
    (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    IsClosed (LinearMap.range (modulatedExpBornologicalIterDiffOp (G := G) I S).toLinearMap :
      Set (ModulatedExpBornological G I)) := by
  have hPre :
      (LinearMap.range (modulatedExpBornologicalIterDiffOp (G := G) I S).toLinearMap :
          Set (ModulatedExpBornological G I)) =
        (modulatedExpBornologicalId I) ⁻¹'
          (LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap :
            Set (ModulatedExpSchwartz G I)) := by
    ext φ
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, modulatedExpBornologicalId_apply,
      mem_range_modulatedExpBornologicalIterDiffOp_iff]
  rw [hPre]
  exact (isClosed_range_modulatedExpIterDiffOp I h0 S hS).preimage
    (modulatedExpBornologicalId I).continuous

/-- Canonical continuous linear bijection between the strict-LF quotient
`ModulatedExpBornological G I ⧸ range P_S` and the projective-limit quotient
`ModulatedExpSchwartz G I ⧸ range P_S`. -/
def modulatedExpBornologicalQuotientId (I : Set ℝ) (S : List G) :
    (ModulatedExpBornological G I ⧸
      LinearMap.range (modulatedExpBornologicalIterDiffOp (G := G) I S).toLinearMap) →L[ℂ]
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) :=
  (LinearMap.range (modulatedExpBornologicalIterDiffOp (G := G) I S).toLinearMap).liftQL
    ((LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap).mkQL.comp
      (modulatedExpBornologicalId I)) <| by
    intro φ hφ
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (modulatedExpBornologicalId I φ) =
      (0 : ModulatedExpSchwartz G I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap)
    rw [Submodule.Quotient.mk_eq_zero, modulatedExpBornologicalId_apply]
    exact (mem_range_modulatedExpBornologicalIterDiffOp_iff I S φ).mp hφ

@[simp]
theorem modulatedExpBornologicalQuotientId_mk (I : Set ℝ) (S : List G)
    (φ : ModulatedExpBornological G I) :
    modulatedExpBornologicalQuotientId I S (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk φ.toExp := by
  change Submodule.Quotient.mk (modulatedExpBornologicalId I φ) = _
  rw [modulatedExpBornologicalId_apply]

/-- `modulatedExpBornologicalQuotientId I S` is bijective for every `I : Set ℝ` and `S : List G`. -/
theorem modulatedExpBornologicalQuotientId_bijective (I : Set ℝ) (S : List G) :
    Function.Bijective (modulatedExpBornologicalQuotientId (G := G) I S) := by
  refine ⟨fun q₁ q₂ hEq ↦ ?_, fun q ↦ ?_⟩
  · induction q₁ using Submodule.Quotient.induction_on with
    | _ φ₁ =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ φ₂ =>
        rw [modulatedExpBornologicalQuotientId_mk, modulatedExpBornologicalQuotientId_mk,
          Submodule.Quotient.eq] at hEq
        rw [Submodule.Quotient.eq, mem_range_modulatedExpBornologicalIterDiffOp_iff]
        simpa only [ModulatedExpBornological.toExp_sub] using hEq
  · induction q using Submodule.Quotient.induction_on with
    | _ φ =>
      exact ⟨Submodule.Quotient.mk ⟨φ⟩, by simp⟩

/-- The strict-LF quotient `ModulatedExpBornological G I ⧸ range P_S` is locally convex over
`ℝ`. -/
theorem locallyConvexSpace_real_modulatedExpBornologicalQuotient (I : Set ℝ) (S : List G) :
    LocallyConvexSpace ℝ (ModulatedExpBornological G I ⧸
      LinearMap.range (modulatedExpBornologicalIterDiffOp (G := G) I S).toLinearMap) :=
  locallyConvexSpace_real_quotient _

/-- When `G` is Hausdorff and second countable and `I ⊆ ℝ` is nonempty and open, the strict-LF
quotient `ModulatedExpBornological G I ⧸ range P_S` is webbed over `ℂ`. -/
theorem webbedSpace_modulatedExpBornologicalQuotient [T2Space G] [SecondCountableTopology G]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) (S : List G) :
    WebbedSpace ℂ (ModulatedExpBornological G I ⧸
      LinearMap.range (modulatedExpBornologicalIterDiffOp (G := G) I S).toLinearMap) := by
  have _ : WebbedSpace ℂ (ModulatedExpBornological G I) :=
    modulatedExpBornological_webbedSpace hI_open hI_ne
  exact WebbedSpace.of_continuous_surjective _ (Submodule.continuous_mkQ _)
    (Submodule.mkQ_surjective _)

end BornologicalIterated

end ModulatedBruhat
