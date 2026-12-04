module

public import PaperLib.LowDimTopology.Plumbing.DisjointUnion.Basic

/-!
# Product Plumbing Cubes, Face Exponents, and Maslov Degree Additivity

This module develops the cubical geometry on the disjoint union `P₁.disjointUnion P₂` of two
plumbing graphs on `V₁ ⊕ V₂`:

1. **Product cubes and projections (`PlumbingCube.prod`, `PlumbingCube.fst`, `PlumbingCube.snd`)**:
   the canonical equivalence `PlumbingCube.sumEquiv : PlumbingCube (V₁ ⊕ V₂) ≃
   PlumbingCube V₁ × PlumbingCube V₂`, cubical dimension additivity (`dimension_prod`), and
   coordinatewise splitting of `eraseDirection`, `lowerFace`, and `upperFace`.
2. **Cube weight and face `U`-exponent compatibility**: exact additivity of characteristic cube
   weights (`characteristicWeight_prod`), together with preservation of left and right lower-face
   and upper-face `U`-exponents (`characteristicLowerFaceExponent_prod_inl`,
   `characteristicLowerFaceExponent_prod_inr`, `characteristicUpperFaceExponent_prod_inl`,
   `characteristicUpperFaceExponent_prod_inr`).
3. **Relative Maslov degree additivity (`maslovDegree_prod`)**:
   $\mathrm{gr}(U^{j_1 + j_2}(C_1 \times C_2)) = \mathrm{gr}(U^{j_1} C_1) +
   \mathrm{gr}(U^{j_2} C_2)$.

## Main declarations

- `TauCeti.PlumbingCube.prod`, `TauCeti.PlumbingCube.fst`, `TauCeti.PlumbingCube.snd`,
  `TauCeti.PlumbingCube.sumEquiv`, `TauCeti.PlumbingCube.dimension_prod`:
  product decomposition of plumbing cubes on `V₁ ⊕ V₂` and additivity of cubical dimension.
- `TauCeti.PlumbingCube.eraseDirection_prod_inl`, `TauCeti.PlumbingCube.eraseDirection_prod_inr`,
  `TauCeti.PlumbingCube.lowerFace_prod_inl`, `TauCeti.PlumbingCube.lowerFace_prod_inr`,
  `TauCeti.PlumbingCube.upperFace_prod_inl`, `TauCeti.PlumbingCube.upperFace_prod_inr`:
  compatibility of product cubes with lower and upper cubical boundary faces.
- `TauCeti.PlumbingCube.characteristicWeight_prod`,
  `TauCeti.PlumbingCube.characteristicLowerFaceExponent_prod_inl`,
  `TauCeti.PlumbingCube.characteristicLowerFaceExponent_prod_inr`,
  `TauCeti.PlumbingCube.characteristicUpperFaceExponent_prod_inl`,
  `TauCeti.PlumbingCube.characteristicUpperFaceExponent_prod_inr`,
  `TauCeti.PlumbingCube.maslovDegree_prod`:
  additivity of characteristic cube weights, invariance of face `U`-exponents, and additivity of
  relative Maslov degrees.
-/

public section

namespace TauCeti

namespace PlumbingCube

section CubeProduct

variable {V₁ V₂ : Type*}

/-- The **product plumbing cube** on `V₁ ⊕ V₂` formed from cubes `C₁` on `V₁` and `C₂` on `V₂`. -/
def prod (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) : PlumbingCube (V₁ ⊕ V₂) where
  base := Sum.elim C₁.base C₂.base
  directions := C₁.directions.disjSum C₂.directions

/-- Left projection of a plumbing cube on `V₁ ⊕ V₂` onto `V₁`. -/
def fst (C : PlumbingCube (V₁ ⊕ V₂)) : PlumbingCube V₁ where
  base := C.base ∘ Sum.inl
  directions := C.directions.toLeft

/-- Right projection of a plumbing cube on `V₁ ⊕ V₂` onto `V₂`. -/
def snd (C : PlumbingCube (V₁ ⊕ V₂)) : PlumbingCube V₂ where
  base := C.base ∘ Sum.inr
  directions := C.directions.toRight

/-- The base point of `C₁.prod C₂` is `Sum.elim C₁.base C₂.base`. -/
@[simp] theorem prod_base (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) :
    (C₁.prod C₂).base = Sum.elim C₁.base C₂.base := by rfl

/-- The direction set of `C₁.prod C₂` is `C₁.directions.disjSum C₂.directions`. -/
@[simp] theorem prod_directions (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) :
    (C₁.prod C₂).directions = C₁.directions.disjSum C₂.directions := by rfl

/-- The base point of `C.fst` is `C.base ∘ Sum.inl`. -/
@[simp] theorem fst_base (C : PlumbingCube (V₁ ⊕ V₂)) : C.fst.base = C.base ∘ Sum.inl := by rfl

/-- The direction set of `C.fst` is `C.directions.toLeft`. -/
@[simp] theorem fst_directions (C : PlumbingCube (V₁ ⊕ V₂)) :
    C.fst.directions = C.directions.toLeft := by rfl

/-- The base point of `C.snd` is `C.base ∘ Sum.inr`. -/
@[simp] theorem snd_base (C : PlumbingCube (V₁ ⊕ V₂)) : C.snd.base = C.base ∘ Sum.inr := by rfl

/-- The direction set of `C.snd` is `C.directions.toRight`. -/
@[simp] theorem snd_directions (C : PlumbingCube (V₁ ⊕ V₂)) :
    C.snd.directions = C.directions.toRight := by rfl

/-- Left projection of a product cube `C₁.prod C₂` recovers `C₁`. -/
@[simp] theorem fst_prod (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) :
    (C₁.prod C₂).fst = C₁ := by
  apply PlumbingCube.ext
  · rfl
  · ext u; simp

/-- Right projection of a product cube `C₁.prod C₂` recovers `C₂`. -/
@[simp] theorem snd_prod (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) :
    (C₁.prod C₂).snd = C₂ := by
  apply PlumbingCube.ext
  · rfl
  · ext v; simp

/-- Every plumbing cube on `V₁ ⊕ V₂` is the product of its left and right projections. -/
@[simp] theorem prod_fst_snd (C : PlumbingCube (V₁ ⊕ V₂)) :
    C.fst.prod C.snd = C := by
  apply PlumbingCube.ext
  · funext z; cases z <;> rfl
  · simp [Finset.toLeft_disjSum_toRight]

/-- **Product decomposition of plumbing cubes** on `V₁ ⊕ V₂`. -/
def sumEquiv (V₁ V₂ : Type*) :
    PlumbingCube (V₁ ⊕ V₂) ≃ PlumbingCube V₁ × PlumbingCube V₂ where
  toFun C := (C.fst, C.snd)
  invFun p := p.1.prod p.2
  left_inv := prod_fst_snd
  right_inv p := Prod.ext (fst_prod p.1 p.2) (snd_prod p.1 p.2)

/-- Forward evaluation of `PlumbingCube.sumEquiv` sends `C` to `(C.fst, C.snd)`. -/
@[simp] theorem sumEquiv_apply (C : PlumbingCube (V₁ ⊕ V₂)) :
    sumEquiv V₁ V₂ C = (C.fst, C.snd) := by rfl

/-- Inverse evaluation of `PlumbingCube.sumEquiv` sends `(C₁, C₂)` to `C₁.prod C₂`. -/
@[simp] theorem sumEquiv_symm_apply (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) :
    (sumEquiv V₁ V₂).symm (C₁, C₂) = C₁.prod C₂ := by rfl

/-- **Cubical dimension additivity** on product cubes. -/
@[simp] theorem dimension_prod (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) :
    (C₁.prod C₂).dimension = C₁.dimension + C₂.dimension := by
  rw [dimension, prod_directions, Finset.card_disjSum]

/-- Left inclusion of a direction `v₁ ∈ C₁.directions` into `(C₁.prod C₂).directions`. -/
theorem mem_prod_directions_inl {C₁ : PlumbingCube V₁} (C₂ : PlumbingCube V₂)
    {v₁ : V₁} (hv₁ : v₁ ∈ C₁.directions) :
    Sum.inl v₁ ∈ (C₁.prod C₂).directions := by simp [hv₁]

/-- Right inclusion of a direction `v₂ ∈ C₂.directions` into `(C₁.prod C₂).directions`. -/
theorem mem_prod_directions_inr (C₁ : PlumbingCube V₁) {C₂ : PlumbingCube V₂}
    {v₂ : V₂} (hv₂ : v₂ ∈ C₂.directions) :
    Sum.inr v₂ ∈ (C₁.prod C₂).directions := by simp [hv₂]

section Decidable

variable [DecidableEq V₁] [DecidableEq V₂]

private lemma erase_disjSum_inl (S₁ : Finset V₁) (S₂ : Finset V₂) (v₁ : V₁) :
    (S₁.disjSum S₂).erase (Sum.inl v₁) = (S₁.erase v₁).disjSum S₂ := by
  ext z; cases z <;> simp [Finset.mem_erase]

private lemma erase_disjSum_inr (S₁ : Finset V₁) (S₂ : Finset V₂) (v₂ : V₂) :
    (S₁.disjSum S₂).erase (Sum.inr v₂) = S₁.disjSum (S₂.erase v₂) := by
  ext z; cases z <;> simp [Finset.mem_erase]

/-- Erasing a left direction `Sum.inl v₁` from `C₁.prod C₂` erases `v₁` from `C₁`. -/
@[simp] theorem eraseDirection_prod_inl (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) (v₁ : V₁) :
    (C₁.prod C₂).eraseDirection (Sum.inl v₁) = (C₁.eraseDirection v₁).prod C₂ := by
  apply PlumbingCube.ext
  · simp
  · simp [erase_disjSum_inl]

/-- Erasing a right direction `Sum.inr v₂` from `C₁.prod C₂` erases `v₂` from `C₂`. -/
@[simp] theorem eraseDirection_prod_inr (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) (v₂ : V₂) :
    (C₁.prod C₂).eraseDirection (Sum.inr v₂) = C₁.prod (C₂.eraseDirection v₂) := by
  apply PlumbingCube.ext
  · simp
  · simp [erase_disjSum_inr]

/-- The lower face of `C₁.prod C₂` in a left direction `Sum.inl v₁` acts on `C₁` alone. -/
@[simp] theorem lowerFace_prod_inl (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂)
    {v₁ : V₁} (hv₁ : v₁ ∈ C₁.directions)
    (hv : Sum.inl v₁ ∈ (C₁.prod C₂).directions := mem_prod_directions_inl C₂ hv₁) :
    (C₁.prod C₂).lowerFace (Sum.inl v₁) hv = (C₁.lowerFace v₁ hv₁).prod C₂ := by
  apply PlumbingCube.ext
  · simp
  · simp [erase_disjSum_inl]

/-- The lower face of `C₁.prod C₂` in a right direction `Sum.inr v₂` acts on `C₂` alone. -/
@[simp] theorem lowerFace_prod_inr (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂)
    {v₂ : V₂} (hv₂ : v₂ ∈ C₂.directions)
    (hv : Sum.inr v₂ ∈ (C₁.prod C₂).directions := mem_prod_directions_inr C₁ hv₂) :
    (C₁.prod C₂).lowerFace (Sum.inr v₂) hv = C₁.prod (C₂.lowerFace v₂ hv₂) := by
  apply PlumbingCube.ext
  · simp
  · simp [erase_disjSum_inr]

/-- The upper face of `C₁.prod C₂` in a left direction `Sum.inl v₁` acts on `C₁` alone. -/
@[simp] theorem upperFace_prod_inl (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂)
    {v₁ : V₁} (hv₁ : v₁ ∈ C₁.directions)
    (hv : Sum.inl v₁ ∈ (C₁.prod C₂).directions := mem_prod_directions_inl C₂ hv₁) :
    (C₁.prod C₂).upperFace (Sum.inl v₁) hv = (C₁.upperFace v₁ hv₁).prod C₂ := by
  apply PlumbingCube.ext
  · funext z; cases z <;> simp [Pi.single_apply]
  · simp [erase_disjSum_inl]

/-- The upper face of `C₁.prod C₂` in a right direction `Sum.inr v₂` acts on `C₂` alone. -/
@[simp] theorem upperFace_prod_inr (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂)
    {v₂ : V₂} (hv₂ : v₂ ∈ C₂.directions)
    (hv : Sum.inr v₂ ∈ (C₁.prod C₂).directions := mem_prod_directions_inr C₁ hv₂) :
    (C₁.prod C₂).upperFace (Sum.inr v₂) hv = C₁.prod (C₂.upperFace v₂ hv₂) := by
  apply PlumbingCube.ext
  · funext z; cases z <;> simp [Pi.single_apply]
  · simp [erase_disjSum_inr]

private lemma cubeVertex_sumElim_disjSum (x₁ : V₁ → ℤ) (x₂ : V₂ → ℤ)
    (T₁ : Finset V₁) (T₂ : Finset V₂) :
    PlumbingGraph.cubeVertex (Sum.elim x₁ x₂) (T₁.disjSum T₂) =
      Sum.elim (PlumbingGraph.cubeVertex x₁ T₁) (PlumbingGraph.cubeVertex x₂ T₂) := by
  funext z; cases z <;> simp [PlumbingGraph.cubeVertex_apply]

/-- **Additivity of characteristic cube weights** across product cubes on `P₁.disjointUnion P₂`. -/
@[simp]
theorem characteristicWeight_prod [Fintype V₁] [Fintype V₂]
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) :
    characteristicWeight (P₁.disjointUnion P₂)
        (P₁.sumElimCharacteristic P₂ k₁ k₂) (C₁.prod C₂) =
      characteristicWeight P₁ k₁ C₁ + characteristicWeight P₂ k₂ C₂ := by
  classical
  rw [characteristicWeight_def, characteristicWeight_def, characteristicWeight_def,
    prod_base, prod_directions]
  apply le_antisymm
  · refine (P₁.disjointUnion P₂).characteristicCubeWeight_le _ fun y hy ↦ ?_
    obtain ⟨T, hT, rfl⟩ := (PlumbingGraph.mem_cubeVertices _ _ y).mp hy
    have hT_split : T.toLeft ⊆ C₁.directions ∧ T.toRight ⊆ C₂.directions :=
      Finset.subset_disjSum.mp hT
    rw [← Finset.toLeft_disjSum_toRight (u := T), cubeVertex_sumElim_disjSum,
      PlumbingGraph.characteristicWeight_disjointUnion_sumElim]
    exact add_le_add
      (P₁.characteristicWeight_cubeVertex_le_characteristicCubeWeight k₁ hT_split.1 C₁.base)
      (P₂.characteristicWeight_cubeVertex_le_characteristicCubeWeight k₂ hT_split.2 C₂.base)
  · obtain ⟨y₁, hy₁, hwy₁⟩ :=
      P₁.exists_characteristicWeight_eq_characteristicCubeWeight k₁ C₁.base C₁.directions
    obtain ⟨y₂, hy₂, hwy₂⟩ :=
      P₂.exists_characteristicWeight_eq_characteristicCubeWeight k₂ C₂.base C₂.directions
    obtain ⟨T₁, hT₁, rfl⟩ := (PlumbingGraph.mem_cubeVertices _ _ y₁).mp hy₁
    obtain ⟨T₂, hT₂, rfl⟩ := (PlumbingGraph.mem_cubeVertices _ _ y₂).mp hy₂
    rw [← hwy₁, ← hwy₂, ← PlumbingGraph.characteristicWeight_disjointUnion_sumElim,
      ← cubeVertex_sumElim_disjSum]
    exact (P₁.disjointUnion P₂).characteristicWeight_cubeVertex_le_characteristicCubeWeight _
      (Finset.disjSum_mono hT₁ hT₂) (Sum.elim C₁.base C₂.base)

/-- Left lower-face `U`-exponents on `C₁.prod C₂` agree with those on `C₁`. -/
@[simp]
theorem characteristicLowerFaceExponent_prod_inl [Fintype V₁] [Fintype V₂]
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) (v₁ : V₁) :
    characteristicLowerFaceExponent (P₁.disjointUnion P₂)
        (P₁.sumElimCharacteristic P₂ k₁ k₂) (C₁.prod C₂) (Sum.inl v₁) =
      characteristicLowerFaceExponent P₁ k₁ C₁ v₁ := by
  apply Nat.cast_injective (R := ℤ)
  rw [characteristicLowerFaceExponent_natCast, characteristicLowerFaceExponent_natCast,
    eraseDirection_prod_inl, characteristicWeight_prod, characteristicWeight_prod]
  omega

/-- Right lower-face `U`-exponents on `C₁.prod C₂` agree with those on `C₂`. -/
@[simp]
theorem characteristicLowerFaceExponent_prod_inr [Fintype V₁] [Fintype V₂]
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) (v₂ : V₂) :
    characteristicLowerFaceExponent (P₁.disjointUnion P₂)
        (P₁.sumElimCharacteristic P₂ k₁ k₂) (C₁.prod C₂) (Sum.inr v₂) =
      characteristicLowerFaceExponent P₂ k₂ C₂ v₂ := by
  apply Nat.cast_injective (R := ℤ)
  rw [characteristicLowerFaceExponent_natCast, characteristicLowerFaceExponent_natCast,
    eraseDirection_prod_inr, characteristicWeight_prod, characteristicWeight_prod]
  omega

/-- Left upper-face `U`-exponents on `C₁.prod C₂` agree with those on `C₁`. -/
@[simp]
theorem characteristicUpperFaceExponent_prod_inl [Fintype V₁] [Fintype V₂]
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) {v₁ : V₁} (hv₁ : v₁ ∈ C₁.directions)
    (hv : Sum.inl v₁ ∈ (C₁.prod C₂).directions := mem_prod_directions_inl C₂ hv₁) :
    characteristicUpperFaceExponent (P₁.disjointUnion P₂)
        (P₁.sumElimCharacteristic P₂ k₁ k₂) (C₁.prod C₂) hv =
      characteristicUpperFaceExponent P₁ k₁ C₁ hv₁ := by
  apply Nat.cast_injective (R := ℤ)
  rw [characteristicUpperFaceExponent_natCast, characteristicUpperFaceExponent_natCast,
    upperFace_prod_inl C₁ C₂ hv₁ hv, characteristicWeight_prod, characteristicWeight_prod]
  omega

/-- Right upper-face `U`-exponents on `C₁.prod C₂` agree with those on `C₂`. -/
@[simp]
theorem characteristicUpperFaceExponent_prod_inr [Fintype V₁] [Fintype V₂]
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) {v₂ : V₂} (hv₂ : v₂ ∈ C₂.directions)
    (hv : Sum.inr v₂ ∈ (C₁.prod C₂).directions := mem_prod_directions_inr C₁ hv₂) :
    characteristicUpperFaceExponent (P₁.disjointUnion P₂)
        (P₁.sumElimCharacteristic P₂ k₁ k₂) (C₁.prod C₂) hv =
      characteristicUpperFaceExponent P₂ k₂ C₂ hv₂ := by
  apply Nat.cast_injective (R := ℤ)
  rw [characteristicUpperFaceExponent_natCast, characteristicUpperFaceExponent_natCast,
    upperFace_prod_inr C₁ C₂ hv₂ hv, characteristicWeight_prod, characteristicWeight_prod]
  omega

/-- **Additivity of relative Maslov degree** across product cubes:
$\mathrm{gr}(U^{j_1 + j_2}(C_1 \times C_2)) =
\mathrm{gr}(U^{j_1} C_1) + \mathrm{gr}(U^{j_2} C_2)$. -/
@[simp]
theorem maslovDegree_prod [Fintype V₁] [Fintype V₂]
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) (j₁ j₂ : ℕ) :
    maslovDegree (P₁.disjointUnion P₂) (P₁.sumElimCharacteristic P₂ k₁ k₂)
        (C₁.prod C₂) (j₁ + j₂) =
      maslovDegree P₁ k₁ C₁ j₁ + maslovDegree P₂ k₂ C₂ j₂ := by
  simp only [maslovDegree_def, dimension_prod, characteristicWeight_prod, Nat.cast_add]
  omega

end Decidable

end CubeProduct

end PlumbingCube

end TauCeti
