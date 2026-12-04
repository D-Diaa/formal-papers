module

public import PaperLib.CategoryTheory.HigherToposAlgebra.SixFunctor
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Data.Rat.Defs

import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Trivial-Fibration Cofiber Lifting, Simplicial Cubes, and Additive Difference Prisms

Under standard Lean axioms, infrastructure for homotopy-coherent diagram lifting and difference
factorization in higher
algebra and triangulated categories:

1. **Simplex boundary and prism lifting along trivial Kan fibrations
   (`SSet.IsTrivialKanFibration`)**: general boundary lifting against `∂Δ[n] ↪ Δ[n]`, explicit
   `1`-simplex edge lifting from prescribed endpoint vertices, `2`-simplex triangular prism
   coherence from compatible boundary edges, and induced triangle commutativity in
   `HomotopyCategory E` and under arbitrary simplicial projections `π : E ⟶ C`.
2. **Simplicial square subdivision and cube face calculus (`SSet.Square`, `SSet.Cube`)**: typed
   boundary and diagonal edges of simplicial squares `Δ[1] ⊗ Δ[1] ⟶ C`, upper/lower `2`-simplex
   subdivisions proving `Square.homotopyCategory_comm`, the six square faces of a simplicial
   `3`-cube `(Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C`, their postcomposition naturality, all twelve shared-edge
   incidence identities, and simultaneous face commutativity in `HomotopyCategory C`.
3. **Additive difference prisms and triangulated difference lifting
   (`CategoryTheory.Triangulated`)**: the antidiagonal `antiDiag P : P ⟶ P ⊞ P` and codiagonal
   `fold Q : Q ⊞ Q ⟶ Q`, the canonical factorization `f - h = antiDiag P ≫ biprod.map f h ≫ fold Q`,
   difference null-homotopy squares and triangular prisms, and distinguished-triangle difference
   lifting `f = h + L ≫ T.mor₁` with relative uniqueness along injective fiber comparisons.
4. **`[Nontrivial]` positive and sharpness witnesses**: nontrivial edge and `2`-simplex lifting on
   `nerve (Discrete (ULift Bool))` and `Δ[2]`, cube face commutativity on
   `nerve (Discrete (ULift Bool))` and `Δ[1]`, failure of `IsTrivialKanFibration` for
   `nerve (Discrete (ULift Bool)) ⟶ Δ[0]`, and a non-degenerate `ℚ`-linear difference prism in
   `ModuleCat.{0} ℚ`.

## Main declarations

* **Trivial Kan fibration boundary lifting**: `SSet.IsTrivialKanFibration`,
  `SSet.isTrivialKanFibration_iff`, `SSet.isTrivialKanFibration_id`,
  `SSet.isTrivialKanFibration_of_isIso`, `SSet.IsTrivialKanFibration.comp`,
  `SSet.IsTrivialKanFibration.exists_lift_boundary`,
  `SSet.IsTrivialKanFibration.exists_edge_lift`,
  `SSet.IsTrivialKanFibration.exists_edge_lift_of_edge`,
  `SSet.IsTrivialKanFibration.exists_simplex2_lift`,
  `SSet.IsTrivialKanFibration.exists_compStruct_lift`,
  `SSet.IsTrivialKanFibration.homotopyCategory_comp_eq_of_lift`,
  `SSet.IsTrivialKanFibration.exists_projected_simplex2_lift`,
  `SSet.IsTrivialKanFibration.projected_homotopyCategory_comp_eq_of_lift`.
* **Simplicial squares and `3`-cubes**: `SSet.Square.vertex`, `SSet.Square.diagEdge`,
  `SSet.Square.topEdgeTyped`, `SSet.Square.bottomEdgeTyped`, `SSet.Square.leftEdgeTyped`,
  `SSet.Square.rightEdgeTyped`, `SSet.Square.diagEdgeTyped`, `SSet.Square.upperCompStruct`,
  `SSet.Square.lowerCompStruct`, `SSet.Square.homotopyCategory_comm`, `SSet.Cube.frontFace`,
  `SSet.Cube.backFace`, `SSet.Cube.topFace`, `SSet.Cube.bottomFace`, `SSet.Cube.leftFace`,
  `SSet.Cube.rightFace`, `SSet.Cube.homotopyCategory_faces_comm`.
* **Additive difference prisms & triangulated difference lifting**:
  `CategoryTheory.Triangulated.fold`, `CategoryTheory.Triangulated.antiDiag`,
  `CategoryTheory.Triangulated.antiDiag_comp_fold`,
  `CategoryTheory.Triangulated.sub_eq_antiDiag_comp_biprodMap_comp_fold`,
  `CategoryTheory.Triangulated.diff_comp_eq_zero_of_comm`,
  `CategoryTheory.Triangulated.antiDiag_biprodMap_fold_comp_eq_zero_of_comm`,
  `CategoryTheory.Triangulated.diff_prism_comm`,
  `CategoryTheory.Triangulated.exists_lift_sub_of_distTriang`,
  `CategoryTheory.Triangulated.eq_add_of_lift_sub_comm`.
* **Base-case and sharpness witnesses**:
  `SSet.instNontrivialNerveDiscreteULiftBoolObjZero`,
  `SSet.exists_edge_lift_id_nerve_discrete_bool`,
  `SSet.exists_edge_and_simplex2_lift_id_stdSimplex_two`,
  `SSet.cube_witness_nerve_discrete_bool_and_stdSimplex_one`,
  `SSet.not_isTrivialKanFibration_nerve_discrete_bool_to_stdSimplex_zero`,
  `CategoryTheory.Triangulated.exists_nontrivial_diff_prism_moduleCat_rat`.
-/

public section

open CategoryTheory Limits Opposite Simplicial MorphismProperty MonoidalCategory
  CartesianMonoidalCategory

universe u v

namespace SSet

/-! ### 1. Trivial Kan fibration boundary lifting and cofiber prism coherence -/

section TrivialKanFibration

/-- A morphism `θ : E ⟶ B` of simplicial sets is a *trivial Kan fibration* when it has the right
lifting property with respect to all monomorphisms of simplicial sets. -/
def IsTrivialKanFibration {E B : SSet.{u}} (θ : E ⟶ B) : Prop :=
  (monomorphisms SSet.{u}).rlp θ

@[simp, grind =]
lemma isTrivialKanFibration_iff {E B : SSet.{u}} (θ : E ⟶ B) :
    IsTrivialKanFibration θ ↔ (monomorphisms SSet.{u}).rlp θ := Iff.rfl

/-- Every identity morphism of simplicial sets is a trivial Kan fibration. -/
theorem isTrivialKanFibration_id (X : SSet.{u}) : IsTrivialKanFibration (𝟙 X) := by
  rw [isTrivialKanFibration_iff]
  intro _ _ _ _
  infer_instance

/-- Every isomorphism of simplicial sets is a trivial Kan fibration. -/
theorem isTrivialKanFibration_of_isIso {E B : SSet.{u}} (θ : E ⟶ B) [IsIso θ] :
    IsTrivialKanFibration θ := by
  rw [isTrivialKanFibration_iff]
  intro _ _ _ _
  infer_instance

/-- Trivial Kan fibrations are closed under composition. -/
theorem IsTrivialKanFibration.comp {E F B : SSet.{u}} {θ₁ : E ⟶ F} {θ₂ : F ⟶ B}
    (h₁ : IsTrivialKanFibration θ₁) (h₂ : IsTrivialKanFibration θ₂) :
    IsTrivialKanFibration (θ₁ ≫ θ₂) := by
  rw [isTrivialKanFibration_iff] at h₁ h₂ ⊢
  intro A K i hi
  have : HasLiftingProperty i θ₁ := h₁ i hi
  have : HasLiftingProperty i θ₂ := h₂ i hi
  infer_instance

/-- **General simplex-boundary lifting**: any commutative square from the boundary inclusion
`∂Δ[n].ι : ∂Δ[n] ⟶ Δ[n]` into a trivial Kan fibration `θ : E ⟶ B` admits a filler `f : Δ[n] ⟶ E`. -/
theorem IsTrivialKanFibration.exists_lift_boundary {E B : SSet.{u}} {θ : E ⟶ B}
    (hθ : IsTrivialKanFibration θ) {n : ℕ} (u : (∂Δ[n] : SSet.{u}) ⟶ E)
    (g : (Δ[n] : SSet.{u}) ⟶ B) (hcomm : u ≫ θ = ∂Δ[n].ι ≫ g) :
    ∃ f : (Δ[n] : SSet.{u}) ⟶ E, ∂Δ[n].ι ≫ f = u ∧ f ≫ θ = g := by
  rw [isTrivialKanFibration_iff] at hθ
  have : HasLiftingProperty ∂Δ[n].ι θ := hθ ∂Δ[n].ι (monomorphisms.infer_property ∂Δ[n].ι)
  let sq : CommSq u ∂Δ[n].ι θ g := ⟨hcomm⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- **`1`-simplex edge lifting**: along a trivial Kan fibration `θ : E ⟶ B`, any `1`-simplex
`b : B _⦋1⦌` with prescribed lifted source `e₀` (`B.δ 1 b = θ(e₀)`) and target `e₁`
(`B.δ 0 b = θ(e₁)`) lifts to a `1`-simplex `e : E _⦋1⦌` from `e₀` to `e₁` over `b`. -/
theorem IsTrivialKanFibration.exists_edge_lift {E B : SSet.{u}} {θ : E ⟶ B}
    (hθ : IsTrivialKanFibration θ) (e₀ e₁ : E _⦋0⦌) (b : B _⦋1⦌)
    (hb₁ : B.δ 1 b = θ.app (op ⦋0⦌) e₀) (hb₀ : B.δ 0 b = θ.app (op ⦋0⦌) e₁) :
    ∃ e : E _⦋1⦌, E.δ 1 e = e₀ ∧ E.δ 0 e = e₁ ∧ θ.app (op ⦋1⦌) e = b := by
  let faces : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ E) := fun j ↦
    match j with
    | 0 => yonedaEquiv.symm e₁
    | 1 => yonedaEquiv.symm e₀
  have hf : boundary.IsCompatible faces := (boundary.isCompatible_zero_iff_true faces).2 trivial
  let u : (∂Δ[1] : SSet.{u}) ⟶ E := hf.desc
  let g : (Δ[1] : SSet.{u}) ⟶ B := yonedaEquiv.symm b
  have hcomm : u ≫ θ = ∂Δ[1].ι ≫ g := by
    refine (boundary.eq_ι_comp_iff (u ≫ θ) g).2 fun j ↦ ?_
    rw [← Category.assoc, hf.ι_desc, yonedaEquiv_comp, Equiv.apply_symm_apply]
    fin_cases j <;> dsimp only [faces] <;> rw [Equiv.apply_symm_apply]
    · exact hb₀.symm
    · exact hb₁.symm
  obtain ⟨f, hfb, hfθ⟩ := hθ.exists_lift_boundary u g hcomm
  have hfaces := (boundary.eq_ι_comp_iff u f).1 hfb.symm
  refine ⟨yonedaEquiv f, ?_, ?_, ?_⟩
  · have h1 := hfaces 1; rw [hf.ι_desc] at h1
    dsimp only [faces] at h1; rw [Equiv.apply_symm_apply] at h1; exact h1.symm
  · have h0 := hfaces 0; rw [hf.ι_desc] at h0
    dsimp only [faces] at h0; rw [Equiv.apply_symm_apply] at h0; exact h0.symm
  · have hθf := congrArg yonedaEquiv hfθ
    rwa [yonedaEquiv_comp, Equiv.apply_symm_apply] at hθf

/-- Typed `SSet.Edge` formulation of `IsTrivialKanFibration.exists_edge_lift`. -/
theorem IsTrivialKanFibration.exists_edge_lift_of_edge {E B : SSet.{u}} {θ : E ⟶ B}
    (hθ : IsTrivialKanFibration θ) (e₀ e₁ : E _⦋0⦌)
    (b : B.Edge (θ.app (op ⦋0⦌) e₀) (θ.app (op ⦋0⦌) e₁)) :
    ∃ e : E.Edge e₀ e₁, e.map θ = b := by
  obtain ⟨e, he₁, he₀, heb⟩ := hθ.exists_edge_lift e₀ e₁ b.edge b.src_eq b.tgt_eq
  exact ⟨Edge.mk e he₁ he₀, Edge.ext heb⟩

/-- **`2`-simplex triangular prism coherence**: along a trivial Kan fibration `θ : E ⟶ B`, given a
`2`-simplex `b : B _⦋2⦌` and three `1`-simplices `e₀₁ e₁₂ e₀₂ : E _⦋1⦌` lifting `B.δ 2 b`,
`B.δ 0 b`, `B.δ 1 b` with matching boundary vertices, there exists a `2`-simplex `σ : E _⦋2⦌` with
faces `e₀₁, e₁₂, e₀₂` projecting to `b`. -/
theorem IsTrivialKanFibration.exists_simplex2_lift {E B : SSet.{u}} {θ : E ⟶ B}
    (hθ : IsTrivialKanFibration θ) (b : B _⦋2⦌) (e₀₁ e₁₂ e₀₂ : E _⦋1⦌)
    (hb₂ : θ.app (op ⦋1⦌) e₀₁ = B.δ 2 b)
    (hb₀ : θ.app (op ⦋1⦌) e₁₂ = B.δ 0 b)
    (hb₁ : θ.app (op ⦋1⦌) e₀₂ = B.δ 1 b)
    (hd₀ : E.δ 1 e₀₁ = E.δ 1 e₀₂)
    (hd₁ : E.δ 0 e₀₁ = E.δ 1 e₁₂)
    (hd₂ : E.δ 0 e₁₂ = E.δ 0 e₀₂) :
    ∃ σ : E _⦋2⦌,
      E.δ 2 σ = e₀₁ ∧ E.δ 0 σ = e₁₂ ∧ E.δ 1 σ = e₀₂ ∧ θ.app (op ⦋2⦌) σ = b := by
  let faces : Fin 3 → ((Δ[1] : SSet.{u}) ⟶ E) := fun j ↦
    match j with
    | 0 => yonedaEquiv.symm e₁₂
    | 1 => yonedaEquiv.symm e₀₂
    | 2 => yonedaEquiv.symm e₀₁
  have hf : boundary.IsCompatible faces := by
    rw [boundary.isCompatible_iff]
    intro j k hjk
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k
    · exact absurd hjk (lt_irrefl _)
    · simpa [faces] using hd₂
    · simpa [faces] using hd₁.symm
    · exact absurd hjk (by decide)
    · exact absurd hjk (lt_irrefl _)
    · simpa [faces] using hd₀.symm
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)
    · exact absurd hjk (lt_irrefl _)
  let u : (∂Δ[2] : SSet.{u}) ⟶ E := hf.desc
  let g : (Δ[2] : SSet.{u}) ⟶ B := yonedaEquiv.symm b
  have hcomm : u ≫ θ = ∂Δ[2].ι ≫ g := by
    refine (boundary.eq_ι_comp_iff (u ≫ θ) g).2 fun j ↦ ?_
    rw [← Category.assoc, hf.ι_desc, yonedaEquiv_comp, Equiv.apply_symm_apply]
    fin_cases j <;> dsimp only [faces] <;> rw [Equiv.apply_symm_apply]
    · exact hb₀
    · exact hb₁
    · exact hb₂
  obtain ⟨f, hfb, hfθ⟩ := hθ.exists_lift_boundary u g hcomm
  have hfaces := (boundary.eq_ι_comp_iff u f).1 hfb.symm
  refine ⟨yonedaEquiv f, ?_, ?_, ?_, ?_⟩
  · have h2 := hfaces 2; rw [hf.ι_desc] at h2
    dsimp only [faces] at h2; rw [Equiv.apply_symm_apply] at h2; exact h2.symm
  · have h0 := hfaces 0; rw [hf.ι_desc] at h0
    dsimp only [faces] at h0; rw [Equiv.apply_symm_apply] at h0; exact h0.symm
  · have h1 := hfaces 1; rw [hf.ι_desc] at h1
    dsimp only [faces] at h1; rw [Equiv.apply_symm_apply] at h1; exact h1.symm
  · have hθf := congrArg yonedaEquiv hfθ
    rwa [yonedaEquiv_comp, Equiv.apply_symm_apply] at hθf

/-- Typed `Edge.CompStruct` formulation of `IsTrivialKanFibration.exists_simplex2_lift`. -/
theorem IsTrivialKanFibration.exists_compStruct_lift {E B : SSet.{u}} {θ : E ⟶ B}
    (hθ : IsTrivialKanFibration θ) {x₀ x₁ x₂ : E _⦋0⦌}
    (e₀₁ : E.Edge x₀ x₁) (e₁₂ : E.Edge x₁ x₂) (e₀₂ : E.Edge x₀ x₂)
    (hb : Edge.CompStruct (e₀₁.map θ) (e₁₂.map θ) (e₀₂.map θ)) :
    ∃ hσ : Edge.CompStruct e₀₁ e₁₂ e₀₂, hσ.map θ = hb := by
  obtain ⟨σ, h2, h0, h1, hθσ⟩ := hθ.exists_simplex2_lift hb.simplex e₀₁.edge e₁₂.edge e₀₂.edge
    hb.d₂.symm hb.d₀.symm hb.d₁.symm
    (e₀₁.src_eq.trans e₀₂.src_eq.symm)
    (e₀₁.tgt_eq.trans e₁₂.src_eq.symm)
    (e₁₂.tgt_eq.trans e₀₂.tgt_eq.symm)
  exact ⟨Edge.CompStruct.mk σ h2 h0 h1, Edge.CompStruct.ext hθσ⟩

/-- **Homotopy-category triangle commutativity**: if three composable edges in `E` bound a
`2`-simplex after projecting along a trivial Kan fibration `θ : E ⟶ B`, then they commute in
`E.HomotopyCategory` (in particular whenever `E` is a quasicategory). -/
theorem IsTrivialKanFibration.homotopyCategory_comp_eq_of_lift {E B : SSet.{u}} {θ : E ⟶ B}
    (hθ : IsTrivialKanFibration θ) {x₀ x₁ x₂ : E _⦋0⦌}
    (e₀₁ : E.Edge x₀ x₁) (e₁₂ : E.Edge x₁ x₂) (e₀₂ : E.Edge x₀ x₂)
    (hb : Edge.CompStruct (e₀₁.map θ) (e₁₂.map θ) (e₀₂.map θ)) :
    HomotopyCategory.homMk e₀₁ ≫ HomotopyCategory.homMk e₁₂ = HomotopyCategory.homMk e₀₂ := by
  obtain ⟨hσ, _⟩ := hθ.exists_compStruct_lift e₀₁ e₁₂ e₀₂ hb
  exact HomotopyCategory.homMk_comp_homMk hσ

/-- **Projected `2`-simplex lifting**: under any simplicial projection `π : E ⟶ C` and trivial Kan
fibration `θ : E ⟶ B`, three `1`-simplices `e₀₁, e₁₂, e₀₂` in `E` lifting the faces of `b : B _⦋2⦌`
project to the boundary faces of a `2`-simplex `τ : C _⦋2⦌` in `C`. -/
theorem IsTrivialKanFibration.exists_projected_simplex2_lift {E B C : SSet.{u}} {θ : E ⟶ B}
    (hθ : IsTrivialKanFibration θ) (π : E ⟶ C) (b : B _⦋2⦌) (e₀₁ e₁₂ e₀₂ : E _⦋1⦌)
    (hb₂ : θ.app (op ⦋1⦌) e₀₁ = B.δ 2 b)
    (hb₀ : θ.app (op ⦋1⦌) e₁₂ = B.δ 0 b)
    (hb₁ : θ.app (op ⦋1⦌) e₀₂ = B.δ 1 b)
    (hd₀ : E.δ 1 e₀₁ = E.δ 1 e₀₂)
    (hd₁ : E.δ 0 e₀₁ = E.δ 1 e₁₂)
    (hd₂ : E.δ 0 e₁₂ = E.δ 0 e₀₂) :
    ∃ τ : C _⦋2⦌,
      C.δ 2 τ = π.app (op ⦋1⦌) e₀₁ ∧
      C.δ 0 τ = π.app (op ⦋1⦌) e₁₂ ∧
      C.δ 1 τ = π.app (op ⦋1⦌) e₀₂ := by
  obtain ⟨σ, h2, h0, h1, _⟩ :=
    hθ.exists_simplex2_lift b e₀₁ e₁₂ e₀₂ hb₂ hb₀ hb₁ hd₀ hd₁ hd₂
  have hnat (i : Fin 3) : C.δ i (π.app (op ⦋2⦌) σ) = π.app (op ⦋1⦌) (E.δ i σ) :=
    ConcreteCategory.congr_hom (π.naturality (SimplexCategory.δ (n := 1) i).op).symm σ
  exact ⟨π.app (op ⦋2⦌) σ, (hnat 2).trans (congrArg _ h2),
    (hnat 0).trans (congrArg _ h0), (hnat 1).trans (congrArg _ h1)⟩

/-- **Projected homotopy-category triangle commutativity**: under any simplicial map `π : E ⟶ C`,
edges in `E` whose `θ`-images bound a `2`-simplex in `B` project to a `2`-simplex in `C` and commute
in `C.HomotopyCategory` (in particular whenever `C` is a quasicategory). -/
theorem IsTrivialKanFibration.projected_homotopyCategory_comp_eq_of_lift
    {E B C : SSet.{u}} {θ : E ⟶ B} (hθ : IsTrivialKanFibration θ) (π : E ⟶ C)
    {x₀ x₁ x₂ : E _⦋0⦌} (e₀₁ : E.Edge x₀ x₁) (e₁₂ : E.Edge x₁ x₂) (e₀₂ : E.Edge x₀ x₂)
    (hb : Edge.CompStruct (e₀₁.map θ) (e₁₂.map θ) (e₀₂.map θ)) :
    Nonempty (Edge.CompStruct (e₀₁.map π) (e₁₂.map π) (e₀₂.map π)) ∧
      HomotopyCategory.homMk (e₀₁.map π) ≫ HomotopyCategory.homMk (e₁₂.map π) =
        HomotopyCategory.homMk (e₀₂.map π) := by
  obtain ⟨hσ, _⟩ := hθ.exists_compStruct_lift e₀₁ e₁₂ e₀₂ hb
  exact ⟨⟨hσ.map π⟩, HomotopyCategory.homMk_comp_homMk (hσ.map π)⟩

end TrivialKanFibration

/-! ### 2. Simplicial square subdivision and `3`-cube face API -/

section SimplicialCube

private lemma δ_yonedaEquiv {C : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{u}) ⟶ C) :
    C.δ i (yonedaEquiv f) = yonedaEquiv (stdSimplex.δ i ≫ f) := by
  have h := stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv f) i
  rw [Equiv.symm_apply_apply] at h
  exact (yonedaEquiv.apply_symm_apply _).symm.trans (congrArg yonedaEquiv h.symm)

private lemma stdSimplex_δ_one_eq_const_zero :
    stdSimplex.δ (1 : Fin 2) = const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

private lemma stdSimplex_δ_zero_eq_const_one :
    stdSimplex.δ (0 : Fin 2) = const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

private lemma const_app_zero_apply {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const (X := X) y).app (op ⦋0⦌) x = y := by
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [const_app, h0, op_id]
  exact Y.map_id (op ⦋0⦌) ▸ rfl

namespace Square

/-- The corner vertex `(i, j)` of a simplicial square `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
noncomputable def vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
    C _⦋0⦌ :=
  σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- Propositional unfolding of `SSet.Square.vertex`. -/
lemma vertex_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
    vertex σ i j = σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) := by
  rfl

@[simp, grind =]
lemma vertex_comp {C D : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) (i j : Fin 2) :
    vertex (σ ≫ F) i j = F.app (op ⦋0⦌) (vertex σ i j) := by rfl

/-- The main diagonal `1`-simplex `(0, 0) → (1, 1)` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
noncomputable def diagEdge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : C _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ σ)

/-- Propositional unfolding of `SSet.Square.diagEdge`. -/
lemma diagEdge_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    diagEdge σ = yonedaEquiv (lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ σ) := by rfl

@[simp, grind =] lemma topEdge_comp {C D : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    topEdge (σ ≫ F) = F.app (op ⦋1⦌) (topEdge σ) := by
  rw [topEdge_def, topEdge_def, ← Category.assoc, yonedaEquiv_comp]
@[simp, grind =] lemma bottomEdge_comp {C D : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    bottomEdge (σ ≫ F) = F.app (op ⦋1⦌) (bottomEdge σ) := by
  rw [bottomEdge_def, bottomEdge_def, ← Category.assoc, yonedaEquiv_comp]
@[simp, grind =] lemma leftEdge_comp {C D : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    leftEdge (σ ≫ F) = F.app (op ⦋1⦌) (leftEdge σ) := by
  rw [leftEdge_def, leftEdge_def, ← Category.assoc, yonedaEquiv_comp]
@[simp, grind =] lemma rightEdge_comp {C D : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    rightEdge (σ ≫ F) = F.app (op ⦋1⦌) (rightEdge σ) := by
  rw [rightEdge_def, rightEdge_def, ← Category.assoc, yonedaEquiv_comp]
@[simp, grind =] lemma diagEdge_comp {C D : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    diagEdge (σ ≫ F) = F.app (op ⦋1⦌) (diagEdge σ) := by
  rw [diagEdge_def, diagEdge_def, ← Category.assoc, yonedaEquiv_comp]

private lemma yonedaEquiv_const_pair {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (i j : Fin 2) :
    yonedaEquiv (lift (const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm i))
        (const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm j)) ≫ σ) =
      vertex σ i j := by
  rw [stdSimplex.yonedaEquiv_eq_app_id, SSet.comp_app, CategoryTheory.comp_apply, lift_app_apply,
    const_app_zero_apply, const_app_zero_apply]
  rfl

private lemma edge_endpoint {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (k i j : Fin 2) {u : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
    (h1 : stdSimplex.δ k ≫ u ≫ fst Δ[1] Δ[1] =
      const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm i))
    (h2 : stdSimplex.δ k ≫ u ≫ snd Δ[1] Δ[1] =
      const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm j)) :
    C.δ k (yonedaEquiv (u ≫ σ)) = vertex σ i j := by
  rw [δ_yonedaEquiv, ← Category.assoc, ← yonedaEquiv_const_pair σ i j]
  congr 2
  exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h1) (by simpa using h2)

/-- The top edge `(0, 0) ⟶ (1, 0)` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ C` as a typed `SSet.Edge`. -/
noncomputable def topEdgeTyped {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    C.Edge (vertex σ 0 0) (vertex σ 1 0) :=
  Edge.mk (topEdge σ)
    (by
      rw [topEdge_def]
      exact edge_endpoint σ 1 0 0 (by simp [stdSimplex_δ_one_eq_const_zero]) (by simp))
    (by
      rw [topEdge_def]
      exact edge_endpoint σ 0 1 0 (by simp [stdSimplex_δ_zero_eq_const_one]) (by simp))
@[simp, grind =] lemma topEdgeTyped_edge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (topEdgeTyped σ).edge = topEdge σ := by rfl

/-- The bottom edge `(0, 1) ⟶ (1, 1)` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ C` as a typed `SSet.Edge`. -/
noncomputable def bottomEdgeTyped {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    C.Edge (vertex σ 0 1) (vertex σ 1 1) :=
  Edge.mk (bottomEdge σ)
    (by
      rw [bottomEdge_def]
      exact edge_endpoint σ 1 0 1 (by simp [stdSimplex_δ_one_eq_const_zero]) (by simp))
    (by
      rw [bottomEdge_def]
      exact edge_endpoint σ 0 1 1 (by simp [stdSimplex_δ_zero_eq_const_one]) (by simp))
@[simp, grind =] lemma bottomEdgeTyped_edge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (bottomEdgeTyped σ).edge = bottomEdge σ := by rfl

/-- The left edge `(0, 0) ⟶ (0, 1)` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ C` as a typed `SSet.Edge`. -/
noncomputable def leftEdgeTyped {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    C.Edge (vertex σ 0 0) (vertex σ 0 1) :=
  Edge.mk (leftEdge σ)
    (by
      rw [leftEdge_def]
      exact edge_endpoint σ 1 0 0 (by simp) (by simp [stdSimplex_δ_one_eq_const_zero]))
    (by
      rw [leftEdge_def]
      exact edge_endpoint σ 0 0 1 (by simp) (by simp [stdSimplex_δ_zero_eq_const_one]))
@[simp, grind =] lemma leftEdgeTyped_edge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (leftEdgeTyped σ).edge = leftEdge σ := by rfl

/-- The right edge `(1, 0) ⟶ (1, 1)` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ C` as a typed `SSet.Edge`. -/
noncomputable def rightEdgeTyped {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    C.Edge (vertex σ 1 0) (vertex σ 1 1) :=
  Edge.mk (rightEdge σ)
    (by
      rw [rightEdge_def]
      exact edge_endpoint σ 1 1 0 (by simp) (by simp [stdSimplex_δ_one_eq_const_zero]))
    (by
      rw [rightEdge_def]
      exact edge_endpoint σ 0 1 1 (by simp) (by simp [stdSimplex_δ_zero_eq_const_one]))
@[simp, grind =] lemma rightEdgeTyped_edge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (rightEdgeTyped σ).edge = rightEdge σ := by rfl

/-- The diagonal edge `(0, 0) ⟶ (1, 1)` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ C` as a typed `SSet.Edge`. -/
noncomputable def diagEdgeTyped {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    C.Edge (vertex σ 0 0) (vertex σ 1 1) :=
  Edge.mk (diagEdge σ)
    (by
      rw [diagEdge_def]
      exact edge_endpoint σ 1 0 0 (by simp [stdSimplex_δ_one_eq_const_zero])
        (by simp [stdSimplex_δ_one_eq_const_zero]))
    (by
      rw [diagEdge_def]
      exact edge_endpoint σ 0 1 1 (by simp [stdSimplex_δ_zero_eq_const_one])
        (by simp [stdSimplex_δ_zero_eq_const_one]))
@[simp, grind =] lemma diagEdgeTyped_edge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (diagEdgeTyped σ).edge = diagEdge σ := by rfl

private lemma stdSimplex_δ_comp_σ_eq (i : Fin 3) (j : Fin 2)
    (target : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (h : ∀ t : Fin 2, (SimplexCategory.δ i ≫ SimplexCategory.σ j).toOrderHom t =
      yonedaEquiv target t) :
    stdSimplex.δ i ≫ stdSimplex.σ j = target :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ h t)

private lemma simplex2_face_eq {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (i : Fin 3) (j₁ j₂ : Fin 2) (t₁ t₂ : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (h₁ : ∀ t : Fin 2, (SimplexCategory.δ i ≫ SimplexCategory.σ j₁).toOrderHom t =
      yonedaEquiv t₁ t)
    (h₂ : ∀ t : Fin 2, (SimplexCategory.δ i ≫ SimplexCategory.σ j₂).toOrderHom t =
      yonedaEquiv t₂ t) :
    C.δ i (yonedaEquiv (lift (stdSimplex.σ j₁) (stdSimplex.σ j₂) ≫ σ)) =
      yonedaEquiv (lift t₁ t₂ ≫ σ) := by
  rw [δ_yonedaEquiv, ← Category.assoc]
  congr 2
  exact CartesianMonoidalCategory.hom_ext _ _
    (by simpa using stdSimplex_δ_comp_σ_eq i j₁ t₁ h₁)
    (by simpa using stdSimplex_δ_comp_σ_eq i j₂ t₂ h₂)

/-- The upper-right `2`-simplex `(0, 0) → (1, 0) → (1, 1)` of a simplicial square
`σ : Δ[1] ⊗ Δ[1] ⟶ C`, witnessing `topEdge ≫ rightEdge = diagEdge`. -/
noncomputable def upperCompStruct {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    Edge.CompStruct (topEdgeTyped σ) (rightEdgeTyped σ) (diagEdgeTyped σ) :=
  Edge.CompStruct.mk
    (yonedaEquiv (lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) ≫ σ))
    (by
      rw [topEdgeTyped_edge, topEdge_def]
      exact simplex2_face_eq σ 2 1 0 (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0))
        (fun t ↦ by fin_cases t <;> rfl) (fun t ↦ by fin_cases t <;> rfl))
    (by
      rw [rightEdgeTyped_edge, rightEdge_def]
      exact simplex2_face_eq σ 0 1 0 (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])
        (fun t ↦ by fin_cases t <;> rfl) (fun t ↦ by fin_cases t <;> rfl))
    (by
      rw [diagEdgeTyped_edge, diagEdge_def]
      exact simplex2_face_eq σ 1 1 0 (𝟙 Δ[1]) (𝟙 Δ[1])
        (fun t ↦ by fin_cases t <;> rfl) (fun t ↦ by fin_cases t <;> rfl))

/-- Propositional unfolding of the underlying `2`-simplex of `SSet.Square.upperCompStruct`. -/
lemma upperCompStruct_simplex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (upperCompStruct σ).simplex =
      yonedaEquiv (lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) ≫ σ) := by rfl

/-- The lower-left `2`-simplex `(0, 0) → (0, 1) → (1, 1)` of a simplicial square
`σ : Δ[1] ⊗ Δ[1] ⟶ C`, witnessing `leftEdge ≫ bottomEdge = diagEdge`. -/
noncomputable def lowerCompStruct {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    Edge.CompStruct (leftEdgeTyped σ) (bottomEdgeTyped σ) (diagEdgeTyped σ) :=
  Edge.CompStruct.mk
    (yonedaEquiv (lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) ≫ σ))
    (by
      rw [leftEdgeTyped_edge, leftEdge_def]
      exact simplex2_face_eq σ 2 0 1 (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])
        (fun t ↦ by fin_cases t <;> rfl) (fun t ↦ by fin_cases t <;> rfl))
    (by
      rw [bottomEdgeTyped_edge, bottomEdge_def]
      exact simplex2_face_eq σ 0 0 1 (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1))
        (fun t ↦ by fin_cases t <;> rfl) (fun t ↦ by fin_cases t <;> rfl))
    (by
      rw [diagEdgeTyped_edge, diagEdge_def]
      exact simplex2_face_eq σ 1 0 1 (𝟙 Δ[1]) (𝟙 Δ[1])
        (fun t ↦ by fin_cases t <;> rfl) (fun t ↦ by fin_cases t <;> rfl))

/-- Propositional unfolding of the underlying `2`-simplex of `SSet.Square.lowerCompStruct`. -/
lemma lowerCompStruct_simplex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (lowerCompStruct σ).simplex =
      yonedaEquiv (lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) ≫ σ) := by rfl

/-- Every simplicial square `σ : Δ[1] ⊗ Δ[1] ⟶ C` induces a commutative square in
`C.HomotopyCategory` (in particular whenever `C` is a quasicategory). -/
theorem homotopyCategory_comm {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    HomotopyCategory.homMk (topEdgeTyped σ) ≫ HomotopyCategory.homMk (rightEdgeTyped σ) =
      HomotopyCategory.homMk (leftEdgeTyped σ) ≫ HomotopyCategory.homMk (bottomEdgeTyped σ) :=
  (HomotopyCategory.homMk_comp_homMk (upperCompStruct σ)).trans
    (HomotopyCategory.homMk_comp_homMk (lowerCompStruct σ)).symm

end Square

namespace Cube

/-- The front face `z = 0` (`((x, y) ↦ ((x, y), 0))`) of a simplicial `3`-cube
`γ : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C`. -/
noncomputable def frontFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  lift (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ γ
lemma frontFace_def {C : SSet.{u}} (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    frontFace γ = lift (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ γ :=
  by rfl

/-- The back face `z = 1` (`((x, y) ↦ ((x, y), 1))`) of a simplicial `3`-cube
`γ : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C`. -/
noncomputable def backFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  lift (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ γ
lemma backFace_def {C : SSet.{u}} (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    backFace γ = lift (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ γ :=
  by rfl

/-- The top face `y = 0` (`((x, z) ↦ ((x, 0), z))`) of a simplicial `3`-cube
`γ : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C`. -/
noncomputable def topFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  lift (lift (fst Δ[1] Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0))) (snd Δ[1] Δ[1]) ≫ γ
lemma topFace_def {C : SSet.{u}} (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    topFace γ =
      lift (lift (fst Δ[1] Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0))) (snd Δ[1] Δ[1]) ≫ γ :=
  by rfl

/-- The bottom face `y = 1` (`((x, z) ↦ ((x, 1), z))`) of a simplicial `3`-cube
`γ : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C`. -/
noncomputable def bottomFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  lift (lift (fst Δ[1] Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1))) (snd Δ[1] Δ[1]) ≫ γ
lemma bottomFace_def {C : SSet.{u}} (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    bottomFace γ =
      lift (lift (fst Δ[1] Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1))) (snd Δ[1] Δ[1]) ≫ γ :=
  by rfl

/-- The left face `x = 0` (`((y, z) ↦ ((0, y), z))`) of a simplicial `3`-cube
`γ : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C`. -/
noncomputable def leftFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (fst Δ[1] Δ[1])) (snd Δ[1] Δ[1]) ≫ γ
lemma leftFace_def {C : SSet.{u}} (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    leftFace γ =
      lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (fst Δ[1] Δ[1])) (snd Δ[1] Δ[1]) ≫ γ :=
  by rfl

/-- The right face `x = 1` (`((y, z) ↦ ((1, y), z))`) of a simplicial `3`-cube
`γ : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C`. -/
noncomputable def rightFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  lift (lift (const (stdSimplex.obj₀Equiv.symm 1)) (fst Δ[1] Δ[1])) (snd Δ[1] Δ[1]) ≫ γ
lemma rightFace_def {C : SSet.{u}} (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    rightFace γ =
      lift (lift (const (stdSimplex.obj₀Equiv.symm 1)) (fst Δ[1] Δ[1])) (snd Δ[1] Δ[1]) ≫ γ :=
  by rfl

@[simp, grind =] lemma frontFace_comp {C D : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    frontFace (γ ≫ F) = frontFace γ ≫ F := by rw [frontFace_def, frontFace_def, Category.assoc]
@[simp, grind =] lemma backFace_comp {C D : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    backFace (γ ≫ F) = backFace γ ≫ F := by rw [backFace_def, backFace_def, Category.assoc]
@[simp, grind =] lemma topFace_comp {C D : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    topFace (γ ≫ F) = topFace γ ≫ F := by rw [topFace_def, topFace_def, Category.assoc]
@[simp, grind =] lemma bottomFace_comp {C D : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    bottomFace (γ ≫ F) = bottomFace γ ≫ F := by rw [bottomFace_def, bottomFace_def, Category.assoc]
@[simp, grind =] lemma leftFace_comp {C D : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    leftFace (γ ≫ F) = leftFace γ ≫ F := by rw [leftFace_def, leftFace_def, Category.assoc]
@[simp, grind =] lemma rightFace_comp {C D : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    rightFace (γ ≫ F) = rightFace γ ≫ F := by rw [rightFace_def, rightFace_def, Category.assoc]

private lemma cube_edge_eq {C : SSet.{u}} (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    {u₁ v₁ : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
    {u₂ v₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]}
    (h1 : (u₁ ≫ u₂) ≫ fst _ _ ≫ fst _ _ = (v₁ ≫ v₂) ≫ fst _ _ ≫ fst _ _)
    (h2 : (u₁ ≫ u₂) ≫ fst _ _ ≫ snd _ _ = (v₁ ≫ v₂) ≫ fst _ _ ≫ snd _ _)
    (h3 : (u₁ ≫ u₂) ≫ snd _ _ = (v₁ ≫ v₂) ≫ snd _ _) :
    yonedaEquiv (u₁ ≫ (u₂ ≫ γ)) = yonedaEquiv (v₁ ≫ (v₂ ≫ γ)) := by
  rw [← Category.assoc, ← Category.assoc]
  congr 2
  exact CartesianMonoidalCategory.hom_ext _ _
    (CartesianMonoidalCategory.hom_ext _ _ (by simpa using h1) (by simpa using h2)) h3

/-- The front and top faces share the edge `(t, 0, 0)`. -/
lemma topEdge_frontFace_eq_topEdge_topFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.topEdge (frontFace γ) = Square.topEdge (topFace γ) := by
  rw [Square.topEdge_def, Square.topEdge_def, frontFace_def, topFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The front and bottom faces share the edge `(t, 1, 0)`. -/
lemma bottomEdge_frontFace_eq_topEdge_bottomFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.bottomEdge (frontFace γ) = Square.topEdge (bottomFace γ) := by
  rw [Square.bottomEdge_def, Square.topEdge_def, frontFace_def, bottomFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The front and left faces share the edge `(0, t, 0)`. -/
lemma leftEdge_frontFace_eq_topEdge_leftFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.leftEdge (frontFace γ) = Square.topEdge (leftFace γ) := by
  rw [Square.leftEdge_def, Square.topEdge_def, frontFace_def, leftFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The front and right faces share the edge `(1, t, 0)`. -/
lemma rightEdge_frontFace_eq_topEdge_rightFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.rightEdge (frontFace γ) = Square.topEdge (rightFace γ) := by
  rw [Square.rightEdge_def, Square.topEdge_def, frontFace_def, rightFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The back and top faces share the edge `(t, 0, 1)`. -/
lemma topEdge_backFace_eq_bottomEdge_topFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.topEdge (backFace γ) = Square.bottomEdge (topFace γ) := by
  rw [Square.topEdge_def, Square.bottomEdge_def, backFace_def, topFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The back and bottom faces share the edge `(t, 1, 1)`. -/
lemma bottomEdge_backFace_eq_bottomEdge_bottomFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.bottomEdge (backFace γ) = Square.bottomEdge (bottomFace γ) := by
  rw [Square.bottomEdge_def, Square.bottomEdge_def, backFace_def, bottomFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The back and left faces share the edge `(0, t, 1)`. -/
lemma leftEdge_backFace_eq_bottomEdge_leftFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.leftEdge (backFace γ) = Square.bottomEdge (leftFace γ) := by
  rw [Square.leftEdge_def, Square.bottomEdge_def, backFace_def, leftFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The back and right faces share the edge `(1, t, 1)`. -/
lemma rightEdge_backFace_eq_bottomEdge_rightFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.rightEdge (backFace γ) = Square.bottomEdge (rightFace γ) := by
  rw [Square.rightEdge_def, Square.bottomEdge_def, backFace_def, rightFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The top and left faces share the edge `(0, 0, t)`. -/
lemma leftEdge_topFace_eq_leftEdge_leftFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.leftEdge (topFace γ) = Square.leftEdge (leftFace γ) := by
  rw [Square.leftEdge_def, Square.leftEdge_def, topFace_def, leftFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The top and right faces share the edge `(1, 0, t)`. -/
lemma rightEdge_topFace_eq_leftEdge_rightFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.rightEdge (topFace γ) = Square.leftEdge (rightFace γ) := by
  rw [Square.rightEdge_def, Square.leftEdge_def, topFace_def, rightFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The bottom and left faces share the edge `(0, 1, t)`. -/
lemma leftEdge_bottomFace_eq_rightEdge_leftFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.leftEdge (bottomFace γ) = Square.rightEdge (leftFace γ) := by
  rw [Square.leftEdge_def, Square.rightEdge_def, bottomFace_def, leftFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)
/-- The bottom and right faces share the edge `(1, 1, t)`. -/
lemma rightEdge_bottomFace_eq_rightEdge_rightFace {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    Square.rightEdge (bottomFace γ) = Square.rightEdge (rightFace γ) := by
  rw [Square.rightEdge_def, Square.rightEdge_def, bottomFace_def, rightFace_def]
  exact cube_edge_eq γ (by simp) (by simp) (by simp)

/-- Every simplicial `3`-cube `γ : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C` has all six of its square faces
commuting in `C.HomotopyCategory` (in particular whenever `C` is a quasicategory). -/
theorem homotopyCategory_faces_comm {C : SSet.{u}}
    (γ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    let comm (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
      HomotopyCategory.homMk (Square.topEdgeTyped σ) ≫
          HomotopyCategory.homMk (Square.rightEdgeTyped σ) =
        HomotopyCategory.homMk (Square.leftEdgeTyped σ) ≫
          HomotopyCategory.homMk (Square.bottomEdgeTyped σ)
    comm (frontFace γ) ∧ comm (backFace γ) ∧ comm (topFace γ) ∧
      comm (bottomFace γ) ∧ comm (leftFace γ) ∧ comm (rightFace γ) :=
  ⟨Square.homotopyCategory_comm (frontFace γ), Square.homotopyCategory_comm (backFace γ),
    Square.homotopyCategory_comm (topFace γ), Square.homotopyCategory_comm (bottomFace γ),
    Square.homotopyCategory_comm (leftFace γ), Square.homotopyCategory_comm (rightFace γ)⟩

end Cube

end SimplicialCube

end SSet

/-! ### 3. Additive difference-homotopy prisms and triangulated difference lifting -/

namespace CategoryTheory.Triangulated

open CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Pretriangulated

section Fold

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- The codiagonal *fold* morphism `Q ⊞ Q ⟶ Q` sending `(q₁, q₂) ↦ q₁ + q₂`. -/
noncomputable def fold (Q : C) : Q ⊞ Q ⟶ Q := biprod.desc (𝟙 Q) (𝟙 Q)
/-- Propositional unfolding of `CategoryTheory.Triangulated.fold`. -/
lemma fold_def (Q : C) : fold Q = biprod.desc (𝟙 Q) (𝟙 Q) := by rfl
@[reassoc (attr := simp), grind =] lemma inl_fold (Q : C) : biprod.inl ≫ fold Q = 𝟙 Q := by
  rw [fold_def, biprod.inl_desc]
@[reassoc (attr := simp), grind =] lemma inr_fold (Q : C) : biprod.inr ≫ fold Q = 𝟙 Q := by
  rw [fold_def, biprod.inr_desc]

end Fold

section AntiDiagAndBiprodDifference

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- The *antidiagonal* morphism `P ⟶ P ⊞ P` sending `p ↦ (p, -p)`. -/
noncomputable def antiDiag (P : C) : P ⟶ P ⊞ P := biprod.lift (𝟙 P) (-𝟙 P)
/-- Propositional unfolding of `CategoryTheory.Triangulated.antiDiag`. -/
lemma antiDiag_def (P : C) : antiDiag P = biprod.lift (𝟙 P) (-𝟙 P) := by rfl
@[reassoc (attr := simp), grind =] lemma antiDiag_fst (P : C) : antiDiag P ≫ biprod.fst = 𝟙 P := by
  rw [antiDiag_def, biprod.lift_fst]
@[reassoc (attr := simp), grind =] lemma antiDiag_snd (P : C) : antiDiag P ≫ biprod.snd = -𝟙 P := by
  rw [antiDiag_def, biprod.lift_snd]
@[reassoc (attr := simp), grind =] lemma antiDiag_comp_fold (P : C) : antiDiag P ≫ fold P = 0 := by
  rw [antiDiag_def, fold_def, biprod.lift_desc, Category.comp_id, Category.comp_id, add_neg_cancel]

/-- **Canonical biproduct difference factorization**: in any preadditive category with binary
biproducts, the difference `f - h` of two parallel morphisms `f h : P ⟶ Q` factors as
`antiDiag P ≫ biprod.map f h ≫ fold Q`. -/
theorem sub_eq_antiDiag_comp_biprodMap_comp_fold {P Q : C} (f h : P ⟶ Q) :
    f - h = antiDiag P ≫ biprod.map f h ≫ fold Q := by
  have hmap : biprod.map f h ≫ biprod.desc (𝟙 Q) (𝟙 Q) = biprod.desc f h := by
    apply biprod.hom_ext' <;> simp
  rw [antiDiag_def, fold_def, hmap, biprod.lift_desc, Category.id_comp, Preadditive.neg_comp,
    Category.id_comp, sub_eq_add_neg]

/-- Biproduct-factored difference null-homotopy square: if `f ≫ g = g' ≫ f'` and `h ≫ g = g' ≫ f'`,
then `antiDiag P ≫ biprod.map f h ≫ fold Q ≫ g = 0`. -/
theorem antiDiag_biprodMap_fold_comp_eq_zero_of_comm {P P' Q Q' : C}
    {g' : P ⟶ P'} {f h : P ⟶ Q} {f' : P' ⟶ Q'} {g : Q ⟶ Q'}
    (hf : f ≫ g = g' ≫ f') (hh : h ≫ g = g' ≫ f') :
    antiDiag P ≫ biprod.map f h ≫ fold Q ≫ g = 0 := by
  have hsub := congrArg (· ≫ g) (sub_eq_antiDiag_comp_biprodMap_comp_fold f h).symm
  simpa only [Category.assoc, Preadditive.sub_comp, hf, hh, sub_self] using hsub

end AntiDiagAndBiprodDifference

section DifferencePrisms

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Difference null-homotopy square**: if two parallel morphisms `f h : P ⟶ Q` make the same
square commute (`f ≫ g = g' ≫ f'` and `h ≫ g = g' ≫ f'`), then `(f - h) ≫ g = 0`. -/
theorem diff_comp_eq_zero_of_comm {P P' Q Q' : C}
    {g' : P ⟶ P'} {f h : P ⟶ Q} {f' : P' ⟶ Q'} {g : Q ⟶ Q'}
    (hf : f ≫ g = g' ≫ f') (hh : h ≫ g = g' ≫ f') :
    (f - h) ≫ g = 0 := by
  rw [Preadditive.sub_comp, hf, hh, sub_self]

/-- **Difference triangular prism**: given parallel squares `f ≫ g = g' ≫ f'` and `h ≫ g = g' ≫ f'`
extended by a commuting square `g ≫ r' = r ≫ s`, the difference `(f - h) ≫ r` equals
`f ≫ r - h ≫ r` and is annihilated upon postcomposition with `s`. -/
theorem diff_prism_comm {P P' Q Q' R R' : C}
    {g' : P ⟶ P'} {f h : P ⟶ Q} {f' : P' ⟶ Q'} {g : Q ⟶ Q'}
    {r : Q ⟶ R} {r' : Q' ⟶ R'} {s : R ⟶ R'}
    (hf : f ≫ g = g' ≫ f') (hh : h ≫ g = g' ≫ f') (hrs : g ≫ r' = r ≫ s) :
    (f - h) ≫ r = f ≫ r - h ≫ r ∧ (f ≫ r - h ≫ r) ≫ s = 0 := by
  refine ⟨Preadditive.sub_comp f h r, ?_⟩
  rw [← Preadditive.sub_comp, Category.assoc, ← hrs, ← Category.assoc,
    diff_comp_eq_zero_of_comm hf hh, Limits.zero_comp]

end DifferencePrisms

section TriangulatedDifferenceLifting

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]

/-- **Relative uniqueness of difference lifts**: given a triangle `T : Triangle D`, a morphism
`u : T.obj₁ ⟶ A'` whose postcomposition on `P ⟶ T.obj₁` is injective, a difference lift `L`
satisfying `L ≫ T.mor₁ = f - h` and `L ≫ u = cZ`, and any morphism `L' : P ⟶ T.obj₁` satisfying
`L' ≫ u = cZ`, we have `L = L'` and `f = h + L' ≫ T.mor₁`. -/
theorem eq_add_of_lift_sub_comm {T : Triangle D} {P A' : D}
    {f h : P ⟶ T.obj₂} {u : T.obj₁ ⟶ A'}
    (hu : Function.Injective (fun x : P ⟶ T.obj₁ ↦ x ≫ u))
    {L L' : P ⟶ T.obj₁} {cZ : P ⟶ A'}
    (hL : L ≫ T.mor₁ = f - h) (hLu : L ≫ u = cZ) (hL'u : L' ≫ u = cZ) :
    L = L' ∧ f = h + L' ≫ T.mor₁ := by
  have hLL' : L = L' := hu (hLu.trans hL'u.symm)
  refine ⟨hLL', ?_⟩
  rw [← hLL', hL, add_sub_cancel]

end TriangulatedDifferenceLifting

section PretriangulatedDifferenceLifting

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

/-- **Triangulated difference lifting**: in a pretriangulated category `D`, if two morphisms
`f h : P ⟶ T.obj₂` into a distinguished triangle `T ∈ distTriang D` have equal postcomposites with
`T.mor₂`, then there exists `L : P ⟶ T.obj₁` with `L ≫ T.mor₁ = f - h`, equivalently
`f = h + L ≫ T.mor₁`. -/
theorem exists_lift_sub_of_distTriang {T : Triangle D} (hT : T ∈ distTriang D)
    {P : D} {f h : P ⟶ T.obj₂} (hcomm : f ≫ T.mor₂ = h ≫ T.mor₂) :
    ∃ L : P ⟶ T.obj₁, L ≫ T.mor₁ = f - h ∧ f = h + L ≫ T.mor₁ := by
  have hzero : (f - h) ≫ T.mor₂ = 0 := by
    rw [Preadditive.sub_comp, hcomm, sub_self]
  obtain ⟨L, hL⟩ := Triangle.coyoneda_exact₂ T hT (f - h) hzero
  exact ⟨L, hL.symm, by rw [← hL, add_sub_cancel]⟩

end PretriangulatedDifferenceLifting

end CategoryTheory.Triangulated

/-! ### 4. Concrete `[Nontrivial]` positive and sharpness witnesses -/

namespace SSet

section Witnesses

/-- The `0`-simplices of `nerve (Discrete (ULift Bool))` form a `[Nontrivial]` type. -/
instance instNontrivialNerveDiscreteULiftBoolObjZero :
    Nontrivial ((nerve (Discrete (ULift.{u} Bool))) _⦋0⦌) :=
  ⟨nerveEquiv.symm (Discrete.mk (ULift.up false)),
    nerveEquiv.symm (Discrete.mk (ULift.up true)),
    fun h ↦ Bool.false_ne_true <| ULift.up.inj <| Discrete.ext_iff.1 <|
      nerveEquiv.symm.injective h⟩

/-- Positive edge-lifting witness on the `[Nontrivial]` carrier
`nerve (Discrete (ULift Bool))`: the identity map is a trivial Kan fibration and lifts degenerate
edges on distinct vertices. -/
theorem exists_edge_lift_id_nerve_discrete_bool :
    let B := nerve (Discrete (ULift.{u} Bool))
    IsTrivialKanFibration (𝟙 B) ∧
      ∀ x : B _⦋0⦌,
        ∃ e : B _⦋1⦌, B.δ 1 e = x ∧ B.δ 0 e = x ∧ NatTrans.app (𝟙 B) (op ⦋1⦌) e = B.σ 0 x := by
  intro B
  exact ⟨isTrivialKanFibration_id B, fun x ↦
    (isTrivialKanFibration_id B).exists_edge_lift x x (B.σ 0 x)
      (δ_one_σ_zero x) (δ_zero_σ_zero x)⟩

/-- Positive `1`-simplex and `2`-simplex lifting witness on the `[Nontrivial]` quasicategory
`Δ[2]`, instantiating both `exists_edge_lift` (on the composite edge `0 → 2`) and
`exists_simplex2_lift` (on the nondegenerate `2`-simplex `0 → 1 → 2`). -/
theorem exists_edge_and_simplex2_lift_id_stdSimplex_two :
    let X : SSet.{u} := Δ[2]
    let v0 : X _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v2 : X _⦋0⦌ := stdSimplex.obj₀Equiv.symm 2
    let e01 : X _⦋1⦌ := stdSimplex.edge 2 0 1 (by decide)
    let e12 : X _⦋1⦌ := stdSimplex.edge 2 1 2 (by decide)
    let e02 : X _⦋1⦌ := stdSimplex.edge 2 0 2 (by decide)
    let top2 : X _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
    v0 ≠ v2 ∧ e01 ≠ e02 ∧ IsTrivialKanFibration (𝟙 X) ∧
      (∃ e : X _⦋1⦌, X.δ 1 e = v0 ∧ X.δ 0 e = v2 ∧ NatTrans.app (𝟙 X) (op ⦋1⦌) e = e02) ∧
      (∃ σ : X _⦋2⦌,
        X.δ 2 σ = e01 ∧ X.δ 0 σ = e12 ∧ X.δ 1 σ = e02 ∧
          NatTrans.app (𝟙 X) (op ⦋2⦌) σ = top2) := by
  intro X v0 v2 e01 e12 e02 top2
  have hv : v0 ≠ v2 := fun h ↦ absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)
  have he : e01 ≠ e02 := fun h ↦ absurd (congrArg (fun s : X _⦋1⦌ ↦ s 1) h) (by decide)
  have hθ : IsTrivialKanFibration (𝟙 X) := isTrivialKanFibration_id X
  refine ⟨hv, he, hθ, ?_, ?_⟩
  · exact hθ.exists_edge_lift v0 v2 e02
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
  · exact hθ.exists_simplex2_lift top2 e01 e12 e02
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

/-- Positive simplicial `3`-cube witnesses on `nerve (Discrete (ULift Bool))` and on `Δ[1]`,
exhibiting non-constant corner values together with shared-edge incidence and face commutativity in
`HomotopyCategory`. -/
theorem cube_witness_nerve_discrete_bool_and_stdSimplex_one :
    let B := nerve (Discrete (ULift.{u} Bool))
    let γB : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ B :=
      const (nerveEquiv.symm (Discrete.mk (ULift.up true)))
    let γ1 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) :=
      fst _ _ ≫ fst _ _
    Square.topEdge (Cube.frontFace γB) = Square.topEdge (Cube.topFace γB) ∧
      Square.vertex (Cube.frontFace γ1) 0 0 ≠ Square.vertex (Cube.frontFace γ1) 1 0 ∧
      HomotopyCategory.homMk (Square.topEdgeTyped (Cube.frontFace γ1)) ≫
          HomotopyCategory.homMk (Square.rightEdgeTyped (Cube.frontFace γ1)) =
        HomotopyCategory.homMk (Square.leftEdgeTyped (Cube.frontFace γ1)) ≫
          HomotopyCategory.homMk (Square.bottomEdgeTyped (Cube.frontFace γ1)) := by
  intro B γB γ1
  refine ⟨Cube.topEdge_frontFace_eq_topEdge_topFace γB, ?_,
    (Cube.homotopyCategory_faces_comm γ1).1⟩
  intro h
  have hval : stdSimplex.obj₀Equiv (Square.vertex (Cube.frontFace γ1) 0 0) =
      stdSimplex.obj₀Equiv (Square.vertex (Cube.frontFace γ1) 1 0) := congrArg _ h
  change (0 : Fin 2) = 1 at hval
  exact Fin.zero_ne_one hval

/-- **Sharpness counterexample**: no morphism `p : nerve (Discrete (ULift Bool)) ⟶ Δ[0]` is a
trivial Kan fibration, because `∂Δ[1] ↪ Δ[1]` mapping the endpoints to `false` and `true` admits no
lift in `nerve (Discrete (ULift Bool))`. -/
theorem not_isTrivialKanFibration_nerve_discrete_bool_to_stdSimplex_zero
    (p : nerve (Discrete (ULift.{u} Bool)) ⟶ (Δ[0] : SSet.{u})) :
    ¬ IsTrivialKanFibration p := by
  intro hp
  let B := nerve (Discrete (ULift.{u} Bool))
  let e₀ : B _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up false))
  let e₁ : B _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up true))
  let b : (Δ[0] : SSet.{u}) _⦋1⦌ := (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)
  have hb₁ : (Δ[0] : SSet.{u}).δ 1 b = p.app (op ⦋0⦌) e₀ :=
    stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hb₀ : (Δ[0] : SSet.{u}).δ 0 b = p.app (op ⦋0⦌) e₁ :=
    stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  obtain ⟨e, he₁, he₀, _⟩ := hp.exists_edge_lift e₀ e₁ b hb₁ hb₀
  have hsrc : (e.obj 0).as.down = false :=
    congrArg (fun z : B _⦋0⦌ ↦ (z.obj 0).as.down) he₁
  have htgt : (e.obj 1).as.down = true :=
    congrArg (fun z : B _⦋0⦌ ↦ (z.obj 0).as.down) he₀
  have heq : (e.obj 0).as.down = (e.obj 1).as.down :=
    congrArg ULift.down (Discrete.eq_of_hom (e.map' 0 1))
  exact Bool.false_ne_true (hsrc.symm.trans (heq.trans htgt))

end Witnesses

end SSet

namespace CategoryTheory.Triangulated

open CategoryTheory.Limits

/-- Non-degenerate additive difference-prism witness in `ModuleCat.{0} ℚ` on `M = ℚ` and
`Q = ℚ ⊞ ℚ`, exhibiting distinct parallel morphisms `f ≠ h` with non-zero difference
`f - h = antiDiag M ≠ 0` satisfying `sub_eq_antiDiag_comp_biprodMap_comp_fold` and
`diff_prism_comm`. -/
theorem exists_nontrivial_diff_prism_moduleCat_rat :
    let M : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let Q : ModuleCat.{0} ℚ := M ⊞ M
    ∃ (f h : M ⟶ Q) (g : Q ⟶ M),
      f ≠ h ∧
      f - h ≠ 0 ∧
      f - h = antiDiag M ≫ biprod.map f h ≫ fold Q ∧
      (f - h) ≫ 𝟙 Q = f ≫ 𝟙 Q - h ≫ 𝟙 Q ∧
      (f ≫ 𝟙 Q - h ≫ 𝟙 Q) ≫ g = 0 := by
  let M : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let Q : ModuleCat.{0} ℚ := M ⊞ M
  let f : M ⟶ Q := biprod.inl
  let h : M ⟶ Q := biprod.inr
  let g : Q ⟶ M := fold M
  have hid_ne : (𝟙 M : M ⟶ M) ≠ 0 := fun h0 ↦
    one_ne_zero (α := ℚ) (ConcreteCategory.congr_hom h0 (1 : ℚ))
  have hf_ne_h : f ≠ h := fun hfh ↦ by
    have hcomp : f ≫ (biprod.fst : Q ⟶ M) = h ≫ biprod.fst := congrArg (· ≫ biprod.fst) hfh
    simp only [f, h, biprod.inl_fst, biprod.inr_fst] at hcomp
    exact hid_ne hcomp
  have hsub_ne : f - h ≠ 0 := sub_ne_zero.2 hf_ne_h
  have hprism := diff_prism_comm (g' := 𝟙 M) (f := f) (h := h) (f' := 𝟙 M) (g := g)
    (r := 𝟙 Q) (r' := 𝟙 M) (s := g)
    (by simp [f, g]) (by simp [h, g]) (by simp)
  exact ⟨f, h, g, hf_ne_h, hsub_ne, sub_eq_antiDiag_comp_biprodMap_comp_fold f h,
    hprism.1, hprism.2⟩

end CategoryTheory.Triangulated
