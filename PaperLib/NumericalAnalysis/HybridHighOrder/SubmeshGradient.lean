module

public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh

/-!
# Simplicial Submesh Refinements, Discrete Divergence, and Submesh Gradient Reconstruction

Foundations for Hybrid High-Order (HHO) mixed and submesh-stabilized discretizations on polytopal
meshes under standard Lean axioms:

* **Simplicial submesh refinements**: `HybridHighOrder.SimplicialSubmesh` partitioning each
  polytopal cell `K` into subcells `S.subCells K` with interior subfaces `S.interiorSubFaces K`
  and boundary subfaces `S.boundarySubFaces F`, shape/submesh regularity
  `SimplicialSubmesh.IsSubmeshRegular`, the uniform 1D midpoint bisection refinement
  `bisectUniformIntervalSubmesh`, and the non-regular witness `unbalancedIntervalSubmesh`.
* **Interior subface jump calculus**: `subFaceJump` and `subFaceAvg`, algebraic linearity,
  vanishing on parent-cell-valued functions (`subFaceJump_const_parent`), and discrete flux and
  jump-average pairing identities (`sum_subFaceJump_pairing`, `sum_subFaceJump_avg_pairing`).
* **Abstract HHO discrete divergence**: `IsHHODivOp` characterizing `D_T^k` via cell-face
  integration by parts (Di Pietro–Ern 2015), uniqueness (`IsHHODivOp.unique`), discrete
  integration by parts (`IsHHODivOp.ibp`), and commuting diagram
  `D_T^k (π_V v, π_F v) = π_Q (div v)` (`IsHHODivOp.commutes_with_interp`).
* **Abstract submesh gradient reconstruction**: `IsSubmeshGradRecon` characterizing `G_{𝔗_T}^l`,
  equivalence with the interior subface jump-divergence identity
  (`IsSubmeshGradRecon.eq_jump_div_form`), orthogonal projection consistency
  `π_T (G_sub v̂) = G_T v̂` (`IsSubmeshGradRecon.proj_eq_cellGradRecon`), local discrete $H^1$
  boundedness (`IsSubmeshGradRecon.norm_le`), and optimal $O(h_K^k)$ interpolation consistency
  (`IsSubmeshGradRecon.interp_error_le`).

## Main declarations

* Submesh refinement: `HybridHighOrder.SimplicialSubmesh`,
  `HybridHighOrder.SimplicialSubmesh.disjoint_subCells`,
  `HybridHighOrder.SimplicialSubmesh.biUnion_subCells`,
  `HybridHighOrder.SimplicialSubmesh.subCellDiam_le_meshSize`,
  `HybridHighOrder.SimplicialSubmesh.IsSubmeshRegular`,
  `HybridHighOrder.bisectUniformIntervalSubmesh`,
  `HybridHighOrder.isSubmeshRegular_bisectUniformIntervalSubmesh`,
  `HybridHighOrder.unbalancedIntervalSubmesh`,
  `HybridHighOrder.not_isSubmeshRegular_unbalancedIntervalSubmesh`.
* Interior subface jumps: `HybridHighOrder.subFaceJump`, `HybridHighOrder.subFaceAvg`,
  `HybridHighOrder.subFaceJump_const_parent`, `HybridHighOrder.sum_subFaceJump_pairing`,
  `HybridHighOrder.sum_subFaceJump_avg_pairing`.
* HHO discrete divergence: `HybridHighOrder.IsHHODivOp`,
  `HybridHighOrder.IsHHODivOp.ibp`, `HybridHighOrder.IsHHODivOp.unique`,
  `HybridHighOrder.IsHHODivOp.commutes_with_interp`.
* Submesh gradient reconstruction: `HybridHighOrder.IsSubmeshGradRecon`,
  `HybridHighOrder.IsSubmeshGradRecon.unique`,
  `HybridHighOrder.IsSubmeshGradRecon.eq_jump_div_form`,
  `HybridHighOrder.IsSubmeshGradRecon.proj_eq_cellGradRecon`,
  `HybridHighOrder.localH1NormSq`, `HybridHighOrder.localH1Norm`,
  `HybridHighOrder.IsSubmeshGradRecon.norm_le`,
  `HybridHighOrder.IsSubmeshGradRecon.apply_interp_eq_proj_grad`,
  `HybridHighOrder.IsSubmeshGradRecon.interp_error_le`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace HybridHighOrder

/-! ### 1. Simplicial Submesh Refinements and Submesh Regularity -/

/-- A conforming simplicial submesh refinement `𝔗_h` over a polytopal mesh
`M : PolytopalMesh Cell Face`, partitioning each cell `K` into subcells `subCells K` with
oriented interior subfaces `interiorSubFaces K` and boundary subfaces `boundarySubFaces F`. -/
@[ext]
structure SimplicialSubmesh {Cell Face : Type*} (M : PolytopalMesh Cell Face)
    (SubCell SubFace : Type*) where
  /-- Parent polytopal cell containing each subcell `τ`. -/
  parentCell : SubCell → Cell
  /-- Finite set of subcells partitioning each polytopal cell `K`. -/
  subCells : Cell → Finset SubCell
  /-- Every subcell belongs to `subCells K` if and only if its parent cell is `K`. -/
  mem_subCells_iff : ∀ K τ, τ ∈ subCells K ↔ parentCell τ = K
  /-- Finite set of interior subfaces strictly inside cell `K`. -/
  interiorSubFaces : Cell → Finset SubFace
  /-- Ordered pair `(τ₁, τ₂)` of adjacent subcells defining the orientation of subface `σ`. -/
  subFaceCells : SubFace → SubCell × SubCell
  /-- Finite set of subfaces refining a polytopal mesh face `F`. -/
  boundarySubFaces : Face → Finset SubFace
  /-- Positive Euclidean diameter `h_τ` of each subcell `τ`. -/
  subCellDiam : SubCell → ℝ
  /-- Positive Euclidean diameter (or 1D local scale) `h_σ` of each subface `σ`. -/
  subFaceDiam : SubFace → ℝ
  /-- Every subcell diameter is strictly positive. -/
  subCellDiam_pos : ∀ τ, 0 < subCellDiam τ
  /-- Every subface diameter is strictly positive. -/
  subFaceDiam_pos : ∀ σ, 0 < subFaceDiam σ
  /-- Every subcell diameter is bounded above by its parent cell diameter `h_{parent(τ)}`. -/
  subCellDiam_le_cellDiam : ∀ τ, subCellDiam τ ≤ M.cellDiam (parentCell τ)

attribute [simp, grind =] SimplicialSubmesh.mem_subCells_iff

namespace SimplicialSubmesh

section SubmeshAPI

variable {Cell Face SubCell SubFace : Type*} {M : PolytopalMesh Cell Face}

/-- Subcell sets of distinct polytopal cells `K₁ ≠ K₂` are disjoint. -/
theorem disjoint_subCells (S : SimplicialSubmesh M SubCell SubFace) {K₁ K₂ : Cell}
    (hne : K₁ ≠ K₂) : Disjoint (S.subCells K₁) (S.subCells K₂) := by
  rw [Finset.disjoint_left]
  intro τ h₁ h₂
  exact hne (((S.mem_subCells_iff K₁ τ).mp h₁).symm.trans ((S.mem_subCells_iff K₂ τ).mp h₂))

/-- The disjoint union of `S.subCells K` over all `K : Cell` covers `Finset.univ`. -/
@[simp]
theorem biUnion_subCells [Fintype Cell] [Fintype SubCell] [DecidableEq SubCell]
    (S : SimplicialSubmesh M SubCell SubFace) :
    Finset.univ.biUnion S.subCells = Finset.univ := by
  ext τ
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S.mem_subCells_iff]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨S.parentCell τ, rfl⟩⟩

/-- Every subcell diameter is bounded above by the global mesh size `M.meshSize`. -/
theorem subCellDiam_le_meshSize [Fintype Cell] [Nonempty Cell]
    (S : SimplicialSubmesh M SubCell SubFace) (τ : SubCell) :
    S.subCellDiam τ ≤ M.meshSize :=
  (S.subCellDiam_le_cellDiam τ).trans (M.cellDiam_le_meshSize (S.parentCell τ))

/-- Shape and submesh regularity of `S` with parameter `ρ > 0` and uniform cardinality bounds
`N_sub` on subcells per cell and `N_face` on faces per cell. -/
def IsSubmeshRegular (S : SimplicialSubmesh M SubCell SubFace) (ρ : ℝ)
    (N_sub N_face : ℕ) : Prop :=
  0 < ρ ∧ M.IsShapeRegular ρ ∧
    (∀ τ, ρ * M.cellDiam (S.parentCell τ) ≤ S.subCellDiam τ) ∧
    (∀ K, ∀ σ ∈ S.interiorSubFaces K, ρ * M.cellDiam K ≤ S.subFaceDiam σ) ∧
    (∀ K, (S.subCells K).card ≤ N_sub) ∧
    (∀ K, (M.cellFaces K).card ≤ N_face)

/-- Definitional unfolding of `SimplicialSubmesh.IsSubmeshRegular`. -/
theorem isSubmeshRegular_def (S : SimplicialSubmesh M SubCell SubFace) (ρ : ℝ)
    (N_sub N_face : ℕ) :
    S.IsSubmeshRegular ρ N_sub N_face =
      (0 < ρ ∧ M.IsShapeRegular ρ ∧
        (∀ τ, ρ * M.cellDiam (S.parentCell τ) ≤ S.subCellDiam τ) ∧
        (∀ K, ∀ σ ∈ S.interiorSubFaces K, ρ * M.cellDiam K ≤ S.subFaceDiam σ) ∧
        (∀ K, (S.subCells K).card ≤ N_sub) ∧
        (∀ K, (M.cellFaces K).card ≤ N_face)) := by
  unfold IsSubmeshRegular; rfl

@[simp, grind =]
theorem isSubmeshRegular_iff {S : SimplicialSubmesh M SubCell SubFace} {ρ : ℝ}
    {N_sub N_face : ℕ} :
    S.IsSubmeshRegular ρ N_sub N_face ↔
      0 < ρ ∧ M.IsShapeRegular ρ ∧
        (∀ τ, ρ * M.cellDiam (S.parentCell τ) ≤ S.subCellDiam τ) ∧
        (∀ K, ∀ σ ∈ S.interiorSubFaces K, ρ * M.cellDiam K ≤ S.subFaceDiam σ) ∧
        (∀ K, (S.subCells K).card ≤ N_sub) ∧
        (∀ K, (M.cellFaces K).card ≤ N_face) := by
  rw [isSubmeshRegular_def]

/-- Submesh regularity entails `0 < ρ`. -/
theorem IsSubmeshRegular.pos {S : SimplicialSubmesh M SubCell SubFace} {ρ : ℝ}
    {N_sub N_face : ℕ} (h : S.IsSubmeshRegular ρ N_sub N_face) : 0 < ρ := h.1

/-- Submesh regularity entails `M.IsShapeRegular ρ`. -/
theorem IsSubmeshRegular.isShapeRegular {S : SimplicialSubmesh M SubCell SubFace} {ρ : ℝ}
    {N_sub N_face : ℕ} (h : S.IsSubmeshRegular ρ N_sub N_face) : M.IsShapeRegular ρ := h.2.1

/-- Lower subcell-to-parent diameter bound `ρ * h_{parent(τ)} ≤ h_τ`. -/
theorem IsSubmeshRegular.mul_cellDiam_le_subCellDiam
    {S : SimplicialSubmesh M SubCell SubFace} {ρ : ℝ} {N_sub N_face : ℕ}
    (h : S.IsSubmeshRegular ρ N_sub N_face) (τ : SubCell) :
    ρ * M.cellDiam (S.parentCell τ) ≤ S.subCellDiam τ := h.2.2.1 τ

/-- Lower interior subface-to-cell diameter bound `ρ * h_K ≤ h_σ` for `σ ∈ S.interiorSubFaces K`. -/
theorem IsSubmeshRegular.mul_cellDiam_le_interiorSubFaceDiam
    {S : SimplicialSubmesh M SubCell SubFace} {ρ : ℝ} {N_sub N_face : ℕ}
    (h : S.IsSubmeshRegular ρ N_sub N_face) {K : Cell} {σ : SubFace}
    (hσ : σ ∈ S.interiorSubFaces K) :
    ρ * M.cellDiam K ≤ S.subFaceDiam σ := h.2.2.2.1 K σ hσ

/-- Uniform upper bound `(S.subCells K).card ≤ N_sub`. -/
theorem IsSubmeshRegular.card_subCells_le {S : SimplicialSubmesh M SubCell SubFace} {ρ : ℝ}
    {N_sub N_face : ℕ} (h : S.IsSubmeshRegular ρ N_sub N_face) (K : Cell) :
    (S.subCells K).card ≤ N_sub := h.2.2.2.2.1 K

/-- Uniform upper bound `(M.cellFaces K).card ≤ N_face`. -/
theorem IsSubmeshRegular.card_cellFaces_le {S : SimplicialSubmesh M SubCell SubFace} {ρ : ℝ}
    {N_sub N_face : ℕ} (h : S.IsSubmeshRegular ρ N_sub N_face) (K : Cell) :
    (M.cellFaces K).card ≤ N_face := h.2.2.2.2.2 K

/-- Monotonicity of `IsSubmeshRegular` in smaller `0 < ρ' ≤ ρ` and larger cardinality bounds. -/
theorem IsSubmeshRegular.mono {S : SimplicialSubmesh M SubCell SubFace}
    {ρ ρ' : ℝ} {N_sub N_sub' N_face N_face' : ℕ}
    (hρ' : 0 < ρ') (hρ : ρ' ≤ ρ) (hSub : N_sub ≤ N_sub') (hFace : N_face ≤ N_face')
    (h : S.IsSubmeshRegular ρ N_sub N_face) : S.IsSubmeshRegular ρ' N_sub' N_face' := by
  refine ⟨hρ', h.isShapeRegular.mono hρ' hρ, fun τ ↦ ?_, fun K σ hσ ↦ ?_,
    fun K ↦ (h.card_subCells_le K).trans hSub, fun K ↦ (h.card_cellFaces_le K).trans hFace⟩
  · exact (mul_le_mul_of_nonneg_right hρ (M.cellDiam_pos _).le).trans
      (h.mul_cellDiam_le_subCellDiam τ)
  · exact (mul_le_mul_of_nonneg_right hρ (M.cellDiam_pos K).le).trans
      (h.mul_cellDiam_le_interiorSubFaceDiam hσ)

end SubmeshAPI

end SimplicialSubmesh

section SubmeshWitnesses

/-- Uniform 1D 2-subcell midpoint bisection refinement of `uniformIntervalMesh N hN`, splitting
each interval cell `i : Fin N` into left and right subintervals `(i, 0)` and `(i, 1)`. -/
def bisectUniformIntervalSubmesh (N : ℕ) (hN : 0 < N) :
    SimplicialSubmesh (uniformIntervalMesh N hN) (Fin N × Fin 2) (Fin N ⊕ Fin (N + 1)) where
  parentCell τ := τ.1
  subCells i := {(i, 0), (i, 1)}
  mem_subCells_iff i τ := by
    rcases τ with ⟨i', b⟩; fin_cases b <;> simp [eq_comm]
  interiorSubFaces i := {Sum.inl i}
  subFaceCells := Sum.elim (fun i ↦ ((i, 0), (i, 1))) fun j ↦
    if hj : j.1 < N then ((⟨j.1, hj⟩, 0), (⟨j.1, hj⟩, 0))
    else ((⟨N - 1, by omega⟩, 1), (⟨N - 1, by omega⟩, 1))
  boundarySubFaces j := {Sum.inr j}
  subCellDiam _ := 1 / (2 * (N : ℝ))
  subFaceDiam _ := 1 / (2 * (N : ℝ))
  subCellDiam_pos _ := by have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity
  subFaceDiam_pos _ := by have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity
  subCellDiam_le_cellDiam _ := by
    simp only [cellDiam_uniformIntervalMesh]
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact div_le_div_of_nonneg_left zero_le_one hpos (by linarith)

/-- `bisectUniformIntervalSubmesh N hN` is submesh-regular with `ρ = 1 / 2`, `N_sub = 2`, and
`N_face = 2`. -/
theorem isSubmeshRegular_bisectUniformIntervalSubmesh (N : ℕ) (hN : 0 < N) :
    (bisectUniformIntervalSubmesh N hN).IsSubmeshRegular (1 / 2) 2 2 := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨by norm_num, ⟨by norm_num, fun i F _ ↦ ⟨?_, ?_⟩⟩, fun τ ↦ ?_, fun i σ _ ↦ ?_,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [cellDiam_uniformIntervalMesh, faceDiam_uniformIntervalMesh]
    nlinarith [one_div_pos.mpr hpos]
  · simp only [cellDiam_uniformIntervalMesh, faceDiam_uniformIntervalMesh]; exact le_rfl
  · simp only [bisectUniformIntervalSubmesh, cellDiam_uniformIntervalMesh]
    exact (by ring : (1 / 2 : ℝ) * (1 / (N : ℝ)) = 1 / (2 * (N : ℝ))).le
  · simp only [bisectUniformIntervalSubmesh, cellDiam_uniformIntervalMesh]
    exact (by ring : (1 / 2 : ℝ) * (1 / (N : ℝ)) = 1 / (2 * (N : ℝ))).le
  · simp only [bisectUniformIntervalSubmesh]; exact (Finset.card_insert_le _ _).trans (by simp)
  · simp only [cellFaces_uniformIntervalMesh]; exact (Finset.card_insert_le _ _).trans (by simp)

/-- Unbalanced 1D submesh partitioning `(0, 1)` into `(0, 1/4)` and `(1/4, 1)` over
`uniformIntervalMesh 1 zero_lt_one`, serving as a non-regular separation witness. -/
def unbalancedIntervalSubmesh :
    SimplicialSubmesh (uniformIntervalMesh 1 zero_lt_one) (Fin 2) (Fin 1 ⊕ Fin 2) where
  parentCell _ := 0
  subCells _ := Finset.univ
  mem_subCells_iff i τ := by fin_cases i; simp
  interiorSubFaces _ := {Sum.inl 0}
  subFaceCells := Sum.elim (fun _ ↦ (0, 1)) (fun j ↦ if j.1 = 0 then (0, 0) else (1, 1))
  boundarySubFaces j := {Sum.inr j}
  subCellDiam b := if b = 0 then 1 / 4 else 3 / 4
  subFaceDiam _ := 1 / 4
  subCellDiam_pos b := by fin_cases b <;> norm_num
  subFaceDiam_pos _ := by norm_num
  subCellDiam_le_cellDiam b := by
    simp only [cellDiam_uniformIntervalMesh, Nat.cast_one, div_one]
    fin_cases b <;> norm_num

/-- Negative submesh-regularity witness: `unbalancedIntervalSubmesh` fails
`IsSubmeshRegular (1 / 2) 2 2` because subcell `0` has diameter `1 / 4 < (1 / 2) * 1`. -/
theorem not_isSubmeshRegular_unbalancedIntervalSubmesh :
    ¬ unbalancedIntervalSubmesh.IsSubmeshRegular (1 / 2) 2 2 := by
  intro h
  have hle := h.mul_cellDiam_le_subCellDiam 0
  simp only [unbalancedIntervalSubmesh, cellDiam_uniformIntervalMesh, Nat.cast_one, div_one,
    ↓reduceIte] at hle
  norm_num at hle

end SubmeshWitnesses

/-! ### 2. Interior Subface Jump Operator and Conservation Identities -/

section SubFaceJump

variable {Cell Face SubCell SubFace : Type*} {M : PolytopalMesh Cell Face}

/-- Oriented interior subface jump `⟦u⟧_σ := u(τ₁) - u(τ₂)` across `S.subFaceCells σ = (τ₁, τ₂)`. -/
def subFaceJump {V : Type*} [Sub V] (S : SimplicialSubmesh M SubCell SubFace)
    (u : SubCell → V) (σ : SubFace) : V :=
  u (S.subFaceCells σ).1 - u (S.subFaceCells σ).2

/-- Definitional unfolding of `HybridHighOrder.subFaceJump`. -/
theorem subFaceJump_def {V : Type*} [Sub V] (S : SimplicialSubmesh M SubCell SubFace)
    (u : SubCell → V) (σ : SubFace) :
    subFaceJump S u σ = u (S.subFaceCells σ).1 - u (S.subFaceCells σ).2 := by
  unfold subFaceJump; rfl

@[simp, grind =]
theorem subFaceJump_apply {V : Type*} [Sub V] (S : SimplicialSubmesh M SubCell SubFace)
    (u : SubCell → V) (σ : SubFace) :
    subFaceJump S u σ = u (S.subFaceCells σ).1 - u (S.subFaceCells σ).2 := by
  rw [subFaceJump_def]

/-- Jump of the zero subcell field vanishes. -/
theorem subFaceJump_zero {V : Type*} [AddGroup V] (S : SimplicialSubmesh M SubCell SubFace)
    (σ : SubFace) : subFaceJump S (0 : SubCell → V) σ = 0 := by
  simp [subFaceJump]

/-- Additivity of `subFaceJump` in the subcell field. -/
theorem subFaceJump_add {V : Type*} [AddCommGroup V] (S : SimplicialSubmesh M SubCell SubFace)
    (u w : SubCell → V) (σ : SubFace) :
    subFaceJump S (u + w) σ = subFaceJump S u σ + subFaceJump S w σ := by
  simp only [subFaceJump_apply, Pi.add_apply]; abel

/-- Subtractivity of `subFaceJump` in the subcell field. -/
theorem subFaceJump_sub {V : Type*} [AddCommGroup V] (S : SimplicialSubmesh M SubCell SubFace)
    (u w : SubCell → V) (σ : SubFace) :
    subFaceJump S (u - w) σ = subFaceJump S u σ - subFaceJump S w σ := by
  simp only [subFaceJump_apply, Pi.sub_apply]; abel

/-- Negation compatibility of `subFaceJump`. -/
theorem subFaceJump_neg {V : Type*} [AddCommGroup V] (S : SimplicialSubmesh M SubCell SubFace)
    (u : SubCell → V) (σ : SubFace) :
    subFaceJump S (-u) σ = -subFaceJump S u σ := by
  simp only [subFaceJump_apply, Pi.neg_apply]; abel

/-- Scalar homogeneity of `subFaceJump`. -/
theorem subFaceJump_smul {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (S : SimplicialSubmesh M SubCell SubFace) (c : R) (u : SubCell → V) (σ : SubFace) :
    subFaceJump S (c • u) σ = c • subFaceJump S u σ := by
  simp only [subFaceJump_apply, Pi.smul_apply, smul_sub]

/-- Single-valued parent-cell fields `u(τ) = u_parent (S.parentCell τ)` have zero jump across any
subface `σ` whose adjacent subcells share the same parent cell. -/
theorem subFaceJump_const_parent {V : Type*} [AddGroup V]
    (S : SimplicialSubmesh M SubCell SubFace) (u_parent : Cell → V) {σ : SubFace}
    (hparent : S.parentCell (S.subFaceCells σ).1 = S.parentCell (S.subFaceCells σ).2) :
    subFaceJump S (fun τ ↦ u_parent (S.parentCell τ)) σ = 0 := by
  simp [subFaceJump_apply, hparent]

/-- Oriented interior subface average `{{u}}_σ := (1 / 2 : ℝ) • (u(τ₁) + u(τ₂))`. -/
def subFaceAvg {V : Type*} [Add V] [SMul ℝ V] (S : SimplicialSubmesh M SubCell SubFace)
    (u : SubCell → V) (σ : SubFace) : V :=
  (1 / 2 : ℝ) • (u (S.subFaceCells σ).1 + u (S.subFaceCells σ).2)

/-- Definitional unfolding of `HybridHighOrder.subFaceAvg`. -/
theorem subFaceAvg_def {V : Type*} [Add V] [SMul ℝ V] (S : SimplicialSubmesh M SubCell SubFace)
    (u : SubCell → V) (σ : SubFace) :
    subFaceAvg S u σ = (1 / 2 : ℝ) • (u (S.subFaceCells σ).1 + u (S.subFaceCells σ).2) := by
  unfold subFaceAvg; rfl

@[simp, grind =]
theorem subFaceAvg_apply {V : Type*} [Add V] [SMul ℝ V] (S : SimplicialSubmesh M SubCell SubFace)
    (u : SubCell → V) (σ : SubFace) :
    subFaceAvg S u σ = (1 / 2 : ℝ) • (u (S.subFaceCells σ).1 + u (S.subFaceCells σ).2) := by
  rw [subFaceAvg_def]

/-- Single-sided interior subface flux pairing identity on cell `K`: summing opposed normal
inner products across `S.interiorSubFaces K` pairs the jump `subFaceJump S u σ` with `φ σ`. -/
theorem sum_subFaceJump_pairing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : SimplicialSubmesh M SubCell SubFace) (K : Cell) (u : SubCell → V) (φ : SubFace → V) :
    (∑ σ ∈ S.interiorSubFaces K,
      (⟪u (S.subFaceCells σ).1, φ σ⟫_ℝ - ⟪u (S.subFaceCells σ).2, φ σ⟫_ℝ)) =
      ∑ σ ∈ S.interiorSubFaces K, ⟪subFaceJump S u σ, φ σ⟫_ℝ :=
  Finset.sum_congr rfl fun σ _ ↦ by rw [subFaceJump_apply, inner_sub_left]

/-- Two-sided DG/HHO interior subface jump-average conservation identity on cell `K`. -/
theorem sum_subFaceJump_avg_pairing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : SimplicialSubmesh M SubCell SubFace) (K : Cell) (u w : SubCell → V) :
    (∑ σ ∈ S.interiorSubFaces K,
      (⟪u (S.subFaceCells σ).1, w (S.subFaceCells σ).1⟫_ℝ -
        ⟪u (S.subFaceCells σ).2, w (S.subFaceCells σ).2⟫_ℝ)) =
      ∑ σ ∈ S.interiorSubFaces K,
        (⟪subFaceJump S u σ, subFaceAvg S w σ⟫_ℝ + ⟪subFaceAvg S u σ, subFaceJump S w σ⟫_ℝ) := by
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [subFaceJump_apply, subFaceAvg_apply, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  ring

end SubFaceJump

/-! ### 3. Abstract HHO Discrete Divergence Operator and Commuting Property -/

section HHODiv

variable {Cell Face V_T Q_T : Type*} {V_F : Face → Type*}
  [NormedAddCommGroup V_T] [InnerProductSpace ℝ V_T]
  [∀ F, NormedAddCommGroup (V_F F)] [∀ F, InnerProductSpace ℝ (V_F F)]
  [NormedAddCommGroup Q_T] [InnerProductSpace ℝ Q_T]

/-- Characterization of the local HHO discrete divergence operator
`D_T : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] Q_T` (Di Pietro–Ern 2015): for every
`v̂ = (v_T, v_F)` and `q : Q_T`,
`⟪D_T (v_T, v_F), q⟫_ℝ = -⟪v_T, gradQ q⟫_ℝ + ∑ F : M.cellFaces K, ⟪v_F F, traceQ F q⟫_ℝ`. -/
def IsHHODivOp (M : PolytopalMesh Cell Face) (K : Cell) (gradQ : Q_T →ₗ[ℝ] V_T)
    (traceQ : ∀ F : M.cellFaces K, Q_T →ₗ[ℝ] V_F F.1)
    (D_T : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] Q_T) : Prop :=
  ∀ (v_T : V_T) (v_F : ∀ F : M.cellFaces K, V_F F.1) (q : Q_T),
    ⟪D_T (v_T, v_F), q⟫_ℝ =
      -⟪v_T, gradQ q⟫_ℝ + ∑ F : M.cellFaces K, ⟪v_F F, traceQ F q⟫_ℝ

/-- Definitional unfolding of `HybridHighOrder.IsHHODivOp`. -/
theorem isHHODivOp_def (M : PolytopalMesh Cell Face) (K : Cell) (gradQ : Q_T →ₗ[ℝ] V_T)
    (traceQ : ∀ F : M.cellFaces K, Q_T →ₗ[ℝ] V_F F.1)
    (D_T : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] Q_T) :
    IsHHODivOp M K gradQ traceQ D_T =
      (∀ (v_T : V_T) (v_F : ∀ F : M.cellFaces K, V_F F.1) (q : Q_T),
        ⟪D_T (v_T, v_F), q⟫_ℝ =
          -⟪v_T, gradQ q⟫_ℝ + ∑ F : M.cellFaces K, ⟪v_F F, traceQ F q⟫_ℝ) := by
  unfold IsHHODivOp; rfl

@[simp, grind =]
theorem isHHODivOp_iff {M : PolytopalMesh Cell Face} {K : Cell} {gradQ : Q_T →ₗ[ℝ] V_T}
    {traceQ : ∀ F : M.cellFaces K, Q_T →ₗ[ℝ] V_F F.1}
    {D_T : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] Q_T} :
    IsHHODivOp M K gradQ traceQ D_T ↔
      ∀ (v_T : V_T) (v_F : ∀ F : M.cellFaces K, V_F F.1) (q : Q_T),
        ⟪D_T (v_T, v_F), q⟫_ℝ =
          -⟪v_T, gradQ q⟫_ℝ + ∑ F : M.cellFaces K, ⟪v_F F, traceQ F q⟫_ℝ := by
  rw [isHHODivOp_def]

namespace IsHHODivOp

variable {M : PolytopalMesh Cell Face} {K : Cell} {gradQ : Q_T →ₗ[ℝ] V_T}
  {traceQ : ∀ F : M.cellFaces K, Q_T →ₗ[ℝ] V_F F.1}
  {D_T : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] Q_T}

/-- Inner-product evaluation of `D_T` against `q : Q_T`. -/
theorem apply_inner (hD : IsHHODivOp M K gradQ traceQ D_T)
    (v_T : V_T) (v_F : ∀ F : M.cellFaces K, V_F F.1) (q : Q_T) :
    ⟪D_T (v_T, v_F), q⟫_ℝ =
      -⟪v_T, gradQ q⟫_ℝ + ∑ F : M.cellFaces K, ⟪v_F F, traceQ F q⟫_ℝ :=
  hD v_T v_F q

/-- Discrete integration-by-parts identity for `D_T`. -/
theorem ibp (hD : IsHHODivOp M K gradQ traceQ D_T)
    (v_T : V_T) (v_F : ∀ F : M.cellFaces K, V_F F.1) (q : Q_T) :
    ⟪D_T (v_T, v_F), q⟫_ℝ + ⟪v_T, gradQ q⟫_ℝ =
      ∑ F : M.cellFaces K, ⟪v_F F, traceQ F q⟫_ℝ := by
  rw [hD.apply_inner]; abel

/-- Uniqueness of the HHO discrete divergence operator `D_T` on an inner product space `Q_T`. -/
theorem unique {D₁ D₂ : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] Q_T}
    (hD₁ : IsHHODivOp M K gradQ traceQ D₁) (hD₂ : IsHHODivOp M K gradQ traceQ D₂) :
    D₁ = D₂ :=
  DFunLike.ext D₁ D₂ fun ⟨v_T, v_F⟩ ↦
    ext_inner_right ℝ fun q ↦ by rw [hD₁.apply_inner, hD₂.apply_inner]

/-- Commuting diagram `D_T (π_V v, π_F v) = π_Q (divOp v)` for the HHO discrete divergence
when `π_Q : H_q →ₗ[ℝ] H_q` is an orthogonal $L^2$-projection onto `S_Q : Submodule ℝ H_q` and
`(divOp, π_V, π_F)` satisfy Stokes integration by parts against `S_Q`. -/
theorem commutes_with_interp {H_v H_q : Type*}
    [NormedAddCommGroup H_q] [InnerProductSpace ℝ H_q]
    {S_Q : Submodule ℝ H_q} {π_Q : H_q →ₗ[ℝ] H_q}
    (hProj : FiniteElement.IsLocalL2Proj S_Q π_Q) {gradQ' : S_Q →ₗ[ℝ] V_T}
    {traceQ' : ∀ F : M.cellFaces K, S_Q →ₗ[ℝ] V_F F.1}
    {D_S : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] S_Q}
    (hD : IsHHODivOp M K gradQ' traceQ' D_S)
    (divOp : H_v → H_q) (π_V : H_v → V_T) (π_F : ∀ F : M.cellFaces K, H_v → V_F F.1)
    (hStokes : ∀ (v : H_v) (q : S_Q),
      ⟪divOp v, (q : H_q)⟫_ℝ =
        -⟪π_V v, gradQ' q⟫_ℝ + ∑ F : M.cellFaces K, ⟪π_F F v, traceQ' F q⟫_ℝ)
    (v : H_v) :
    (D_S (π_V v, fun F ↦ π_F F v) : H_q) = π_Q (divOp v) := by
  have hmem : (D_S (π_V v, fun F ↦ π_F F v) : H_q) - π_Q (divOp v) ∈ S_Q :=
    Submodule.sub_mem S_Q (D_S (π_V v, fun F ↦ π_F F v)).2 (hProj.mem_range (divOp v))
  have horth : ∀ q : S_Q,
      ⟪(D_S (π_V v, fun F ↦ π_F F v) : H_q) - π_Q (divOp v), (q : H_q)⟫_ℝ = 0 := by
    intro q
    rw [inner_sub_left, ← Submodule.coe_inner, hD.apply_inner, ← hStokes v q,
      hProj.inner_eq (divOp v) q.2, sub_self]
  have hself := horth ⟨(D_S (π_V v, fun F ↦ π_F F v) : H_q) - π_Q (divOp v), hmem⟩
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
  exact hself

end IsHHODivOp

end HHODiv

/-! ### 4. Abstract Submesh Gradient Reconstruction, Jump-Divergence Form, Stability, and Error -/

section SubmeshGradRecon

variable {Cell Face V_T W_sub : Type*} {V_F : Face → Type*}
  [NormedAddCommGroup V_T] [InnerProductSpace ℝ V_T]
  [∀ F, NormedAddCommGroup (V_F F)] [∀ F, InnerProductSpace ℝ (V_F F)]
  [NormedAddCommGroup W_sub] [InnerProductSpace ℝ W_sub]

/-- Characterization of the local submesh gradient reconstruction operator
`G_sub : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] W_sub`: for every `v̂ = (v_T, v_F)` and
`τ : W_sub`,
`⟪G_sub v̂, τ⟫_ℝ = ⟪gradV v_T, τ⟫_ℝ + ∑ F, ⟪v_F F - traceV F v_T, normalTraceF F τ⟫_ℝ`. -/
def IsSubmeshGradRecon (M : PolytopalMesh Cell Face) (K : Cell) (gradV : V_T →ₗ[ℝ] W_sub)
    (traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1)
    (normalTraceF : ∀ F : M.cellFaces K, W_sub →ₗ[ℝ] V_F F.1)
    (G_sub : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] W_sub) : Prop :=
  ∀ (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) (τ : W_sub),
    ⟪G_sub vHat, τ⟫_ℝ =
      ⟪gradV vHat.1, τ⟫_ℝ +
        ∑ F : M.cellFaces K, ⟪vHat.2 F - traceV F vHat.1, normalTraceF F τ⟫_ℝ

/-- Definitional unfolding of `HybridHighOrder.IsSubmeshGradRecon`. -/
theorem isSubmeshGradRecon_def (M : PolytopalMesh Cell Face) (K : Cell) (gradV : V_T →ₗ[ℝ] W_sub)
    (traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1)
    (normalTraceF : ∀ F : M.cellFaces K, W_sub →ₗ[ℝ] V_F F.1)
    (G_sub : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] W_sub) :
    IsSubmeshGradRecon M K gradV traceV normalTraceF G_sub =
      (∀ (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) (τ : W_sub),
        ⟪G_sub vHat, τ⟫_ℝ =
          ⟪gradV vHat.1, τ⟫_ℝ +
            ∑ F : M.cellFaces K, ⟪vHat.2 F - traceV F vHat.1, normalTraceF F τ⟫_ℝ) := by
  unfold IsSubmeshGradRecon; rfl

@[simp, grind =]
theorem isSubmeshGradRecon_iff {M : PolytopalMesh Cell Face} {K : Cell} {gradV : V_T →ₗ[ℝ] W_sub}
    {traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1}
    {normalTraceF : ∀ F : M.cellFaces K, W_sub →ₗ[ℝ] V_F F.1}
    {G_sub : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] W_sub} :
    IsSubmeshGradRecon M K gradV traceV normalTraceF G_sub ↔
      ∀ (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) (τ : W_sub),
        ⟪G_sub vHat, τ⟫_ℝ =
          ⟪gradV vHat.1, τ⟫_ℝ +
            ∑ F : M.cellFaces K, ⟪vHat.2 F - traceV F vHat.1, normalTraceF F τ⟫_ℝ := by
  rw [isSubmeshGradRecon_def]

/-- Squared local discrete $H^1$-like seminorm
`‖gradV v_T‖^2 + ∑ F : M.cellFaces K, (M.faceDiam F.1)⁻¹ * ‖v_F F - traceV F v_T‖^2`
on `V_T × (∀ F : M.cellFaces K, V_F F.1)`. -/
def localH1NormSq (M : PolytopalMesh Cell Face) (K : Cell) (gradV : V_T →ₗ[ℝ] W_sub)
    (traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1)
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) : ℝ :=
  ‖gradV vHat.1‖ ^ 2 +
    ∑ F : M.cellFaces K, (M.faceDiam F.1)⁻¹ * ‖vHat.2 F - traceV F vHat.1‖ ^ 2

/-- Local discrete $H^1$-like seminorm `√(localH1NormSq M K gradV traceV v̂)`. -/
def localH1Norm (M : PolytopalMesh Cell Face) (K : Cell) (gradV : V_T →ₗ[ℝ] W_sub)
    (traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1)
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) : ℝ :=
  Real.sqrt (localH1NormSq M K gradV traceV vHat)

/-- Definitional unfolding of `HybridHighOrder.localH1NormSq`. -/
theorem localH1NormSq_def (M : PolytopalMesh Cell Face) (K : Cell) (gradV : V_T →ₗ[ℝ] W_sub)
    (traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1)
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) :
    localH1NormSq M K gradV traceV vHat =
      ‖gradV vHat.1‖ ^ 2 +
        ∑ F : M.cellFaces K, (M.faceDiam F.1)⁻¹ * ‖vHat.2 F - traceV F vHat.1‖ ^ 2 := by
  unfold localH1NormSq; rfl

/-- Nonnegativity of `localH1NormSq`. -/
theorem localH1NormSq_nonneg (M : PolytopalMesh Cell Face) (K : Cell) (gradV : V_T →ₗ[ℝ] W_sub)
    (traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1)
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) :
    0 ≤ localH1NormSq M K gradV traceV vHat :=
  add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun F _ ↦ mul_nonneg (inv_nonneg.mpr (M.faceDiam_pos F.1).le) (sq_nonneg _))

/-- Definitional unfolding of `HybridHighOrder.localH1Norm`. -/
theorem localH1Norm_def (M : PolytopalMesh Cell Face) (K : Cell) (gradV : V_T →ₗ[ℝ] W_sub)
    (traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1)
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) :
    localH1Norm M K gradV traceV vHat = Real.sqrt (localH1NormSq M K gradV traceV vHat) := by
  unfold localH1Norm; rfl

/-- Nonnegativity of `localH1Norm`. -/
theorem localH1Norm_nonneg (M : PolytopalMesh Cell Face) (K : Cell) (gradV : V_T →ₗ[ℝ] W_sub)
    (traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1)
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) :
    0 ≤ localH1Norm M K gradV traceV vHat :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem localH1Norm_sq (M : PolytopalMesh Cell Face) (K : Cell) (gradV : V_T →ₗ[ℝ] W_sub)
    (traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1)
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) :
    localH1Norm M K gradV traceV vHat ^ 2 = localH1NormSq M K gradV traceV vHat :=
  Real.sq_sqrt (localH1NormSq_nonneg M K gradV traceV vHat)

namespace IsSubmeshGradRecon

variable {M : PolytopalMesh Cell Face} {K : Cell} {gradV : V_T →ₗ[ℝ] W_sub}
  {traceV : ∀ F : M.cellFaces K, V_T →ₗ[ℝ] V_F F.1}
  {normalTraceF : ∀ F : M.cellFaces K, W_sub →ₗ[ℝ] V_F F.1}
  {G_sub : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] W_sub}

/-- Inner-product evaluation of `G_sub v̂` against `τ : W_sub`. -/
theorem apply_inner (hG : IsSubmeshGradRecon M K gradV traceV normalTraceF G_sub)
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) (τ : W_sub) :
    ⟪G_sub vHat, τ⟫_ℝ =
      ⟪gradV vHat.1, τ⟫_ℝ +
        ∑ F : M.cellFaces K, ⟪vHat.2 F - traceV F vHat.1, normalTraceF F τ⟫_ℝ :=
  hG vHat τ

/-- Uniqueness of the submesh gradient reconstruction `G_sub` on `W_sub`. -/
theorem unique {G₁ G₂ : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] W_sub}
    (hG₁ : IsSubmeshGradRecon M K gradV traceV normalTraceF G₁)
    (hG₂ : IsSubmeshGradRecon M K gradV traceV normalTraceF G₂) :
    G₁ = G₂ :=
  DFunLike.ext G₁ G₂ fun vHat ↦
    ext_inner_right ℝ fun τ ↦ by rw [hG₁.apply_inner, hG₂.apply_inner]

/-- Equivalent jump-divergence identity for `G_sub v̂` when elementwise Stokes integration by
parts holds over the subcells `S.subCells K` with interior subfaces `S.interiorSubFaces K`. -/
theorem eq_jump_div_form (hG : IsSubmeshGradRecon M K gradV traceV normalTraceF G_sub)
    {SubCell SubFace : Type*} (S : SimplicialSubmesh M SubCell SubFace)
    {V_sub : SubCell → Type*} {V_subF : SubFace → Type*}
    [∀ τ, NormedAddCommGroup (V_sub τ)] [∀ τ, InnerProductSpace ℝ (V_sub τ)]
    [∀ σ, NormedAddCommGroup (V_subF σ)] [∀ σ, InnerProductSpace ℝ (V_subF σ)]
    (resSub : ∀ τ, V_T →ₗ[ℝ] V_sub τ) (divSub : ∀ τ, W_sub →ₗ[ℝ] V_sub τ)
    (traceSubF : ∀ σ, V_T →ₗ[ℝ] V_subF σ) (normalTraceSubF : W_sub → SubCell → ∀ σ, V_subF σ)
    (hStokesSub : ∀ (v_T : V_T) (ψ : W_sub),
      ⟪gradV v_T, ψ⟫_ℝ =
        -(∑ τ ∈ S.subCells K, ⟪resSub τ v_T, divSub τ ψ⟫_ℝ) +
          (∑ F : M.cellFaces K, ⟪traceV F v_T, normalTraceF F ψ⟫_ℝ) +
          ∑ σ ∈ S.interiorSubFaces K,
            (⟪traceSubF σ v_T, normalTraceSubF ψ (S.subFaceCells σ).1 σ⟫_ℝ -
              ⟪traceSubF σ v_T, normalTraceSubF ψ (S.subFaceCells σ).2 σ⟫_ℝ))
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) (ψ : W_sub) :
    ⟪G_sub vHat, ψ⟫_ℝ =
      -(∑ τ ∈ S.subCells K, ⟪resSub τ vHat.1, divSub τ ψ⟫_ℝ) +
        (∑ F : M.cellFaces K, ⟪vHat.2 F, normalTraceF F ψ⟫_ℝ) +
        ∑ σ ∈ S.interiorSubFaces K,
          ⟪traceSubF σ vHat.1, subFaceJump S (fun τ ↦ normalTraceSubF ψ τ σ) σ⟫_ℝ := by
  have hjump :
      (∑ σ ∈ S.interiorSubFaces K,
        (⟪traceSubF σ vHat.1, normalTraceSubF ψ (S.subFaceCells σ).1 σ⟫_ℝ -
          ⟪traceSubF σ vHat.1, normalTraceSubF ψ (S.subFaceCells σ).2 σ⟫_ℝ)) =
      ∑ σ ∈ S.interiorSubFaces K,
        ⟪traceSubF σ vHat.1, subFaceJump S (fun τ ↦ normalTraceSubF ψ τ σ) σ⟫_ℝ := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [subFaceJump_apply, inner_sub_right]
  have hface :
      (∑ F : M.cellFaces K, ⟪vHat.2 F - traceV F vHat.1, normalTraceF F ψ⟫_ℝ) =
      (∑ F : M.cellFaces K, ⟪vHat.2 F, normalTraceF F ψ⟫_ℝ) -
        (∑ F : M.cellFaces K, ⟪traceV F vHat.1, normalTraceF F ψ⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun F _ ↦ inner_sub_left _ _ _
  rw [hG.apply_inner, hStokesSub vHat.1 ψ, hjump, hface]; abel

/-- Orthogonal $L^2$-projection consistency `π_T (G_sub v̂) = G_T v̂` onto a coarse cell polynomial
subspace `W_T : Submodule ℝ W_sub` whenever `G_T` solves the same variational problem on `W_T`. -/
theorem proj_eq_cellGradRecon (hG : IsSubmeshGradRecon M K gradV traceV normalTraceF G_sub)
    {W_T : Submodule ℝ W_sub} {π_T : W_sub →ₗ[ℝ] W_sub}
    (hProj : FiniteElement.IsLocalL2Proj W_T π_T)
    (G_T : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] W_T)
    (hGT : ∀ (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) (τ : W_T),
      ⟪(G_T vHat : W_sub), (τ : W_sub)⟫_ℝ =
        ⟪gradV vHat.1, (τ : W_sub)⟫_ℝ +
          ∑ F : M.cellFaces K, ⟪vHat.2 F - traceV F vHat.1, normalTraceF F (τ : W_sub)⟫_ℝ)
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) :
    π_T (G_sub vHat) = (G_T vHat : W_sub) := by
  have hmem : π_T (G_sub vHat) - (G_T vHat : W_sub) ∈ W_T :=
    Submodule.sub_mem W_T (hProj.mem_range (G_sub vHat)) (G_T vHat).2
  have horth : ∀ τ : W_T, ⟪π_T (G_sub vHat) - (G_T vHat : W_sub), (τ : W_sub)⟫_ℝ = 0 := by
    intro τ
    rw [inner_sub_left, hProj.inner_eq (G_sub vHat) τ.2, hG.apply_inner, hGT vHat τ, sub_self]
  have hself := horth ⟨π_T (G_sub vHat) - (G_T vHat : W_sub), hmem⟩
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
  exact hself

/-- Uniform $L^2$-stability `‖G_sub v̂‖ ≤ (1 + √N_face * C_tr) * localH1Norm M K gradV traceV v̂`
under submesh regularity and the local discrete face trace inequality
`h_F * ‖normalTraceF F τ‖^2 ≤ C_tr^2 * ‖τ‖^2`. -/
theorem norm_le (hG : IsSubmeshGradRecon M K gradV traceV normalTraceF G_sub)
    {SubCell SubFace : Type*} {S : SimplicialSubmesh M SubCell SubFace}
    {ρ : ℝ} {N_sub N_face : ℕ} (hReg : S.IsSubmeshRegular ρ N_sub N_face)
    {C_tr : ℝ} (hCtr : 0 ≤ C_tr)
    (hTrace : ∀ (F : M.cellFaces K) (τ : W_sub),
      M.faceDiam F.1 * ‖normalTraceF F τ‖ ^ 2 ≤ C_tr ^ 2 * ‖τ‖ ^ 2)
    (vHat : V_T × (∀ F : M.cellFaces K, V_F F.1)) :
    ‖G_sub vHat‖ ≤ (1 + Real.sqrt N_face * C_tr) * localH1Norm M K gradV traceV vHat := by
  by_cases hzero : ‖G_sub vHat‖ = 0
  · rw [hzero]; exact mul_nonneg (by positivity) (localH1Norm_nonneg M K gradV traceV vHat)
  have hpos_norm : 0 < ‖G_sub vHat‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  set τ : W_sub := G_sub vHat
  set a : M.cellFaces K → ℝ := fun F ↦
    Real.sqrt (M.faceDiam F.1)⁻¹ * ‖vHat.2 F - traceV F vHat.1‖
  set b : M.cellFaces K → ℝ := fun F ↦
    Real.sqrt (M.faceDiam F.1) * ‖normalTraceF F τ‖
  have hface_term : ∀ F : M.cellFaces K,
      ⟪vHat.2 F - traceV F vHat.1, normalTraceF F τ⟫_ℝ ≤ a F * b F := by
    intro F
    have hdiam : 0 < M.faceDiam F.1 := M.faceDiam_pos F.1
    refine (real_inner_le_norm _ _).trans_eq ?_
    have hsqrt : Real.sqrt (M.faceDiam F.1)⁻¹ * Real.sqrt (M.faceDiam F.1) = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hdiam.le), inv_mul_cancel₀ hdiam.ne', Real.sqrt_one]
    calc
      ‖vHat.2 F - traceV F vHat.1‖ * ‖normalTraceF F τ‖
        = (Real.sqrt (M.faceDiam F.1)⁻¹ * Real.sqrt (M.faceDiam F.1)) *
            ‖vHat.2 F - traceV F vHat.1‖ * ‖normalTraceF F τ‖ := by
          rw [hsqrt, one_mul]
      _ = a F * b F := by dsimp only [a, b]; ring
  have hsum_a_sq : (∑ F : M.cellFaces K, a F ^ 2) ≤ localH1Norm M K gradV traceV vHat ^ 2 := by
    rw [localH1Norm_sq, localH1NormSq_def]
    have heq : (∑ F : M.cellFaces K, a F ^ 2) =
        ∑ F : M.cellFaces K, (M.faceDiam F.1)⁻¹ * ‖vHat.2 F - traceV F vHat.1‖ ^ 2 :=
      Finset.sum_congr rfl fun F _ ↦ by
        dsimp only [a]; rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (M.faceDiam_pos F.1).le)]
    rw [heq]; linarith [sq_nonneg ‖gradV vHat.1‖]
  have hsum_b_sq : (∑ F : M.cellFaces K, b F ^ 2) ≤ (Real.sqrt N_face * C_tr * ‖τ‖) ^ 2 := by
    have heq : (∑ F : M.cellFaces K, b F ^ 2) =
        ∑ F : M.cellFaces K, M.faceDiam F.1 * ‖normalTraceF F τ‖ ^ 2 :=
      Finset.sum_congr rfl fun F _ ↦ by
        dsimp only [b]; rw [mul_pow, Real.sq_sqrt (M.faceDiam_pos F.1).le]
    rw [heq]
    calc
      (∑ F : M.cellFaces K, M.faceDiam F.1 * ‖normalTraceF F τ‖ ^ 2)
        ≤ ∑ _F : M.cellFaces K, C_tr ^ 2 * ‖τ‖ ^ 2 :=
          Finset.sum_le_sum fun F _ ↦ hTrace F τ
      _ = ((M.cellFaces K).card : ℝ) * (C_tr ^ 2 * ‖τ‖ ^ 2) := by simp
      _ ≤ (N_face : ℝ) * (C_tr ^ 2 * ‖τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hReg.card_cellFaces_le K)) (by positivity)
      _ = (Real.sqrt N_face * C_tr * ‖τ‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N_face)]; ring
  have hsum_ab : (∑ F : M.cellFaces K, a F * b F) ≤
      Real.sqrt N_face * C_tr * ‖τ‖ * localH1Norm M K gradV traceV vHat := by
    have hnonneg_lhs : 0 ≤ ∑ F : M.cellFaces K, a F * b F :=
      Finset.sum_nonneg fun F _ ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hnonneg_rhs : 0 ≤ Real.sqrt N_face * C_tr * ‖τ‖ * localH1Norm M K gradV traceV vHat :=
      mul_nonneg (by positivity) (localH1Norm_nonneg M K gradV traceV vHat)
    rw [← sq_le_sq₀ hnonneg_lhs hnonneg_rhs]
    calc
      (∑ F : M.cellFaces K, a F * b F) ^ 2
        ≤ (∑ F : M.cellFaces K, a F ^ 2) * (∑ F : M.cellFaces K, b F ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ a b
      _ ≤ (localH1Norm M K gradV traceV vHat ^ 2) * (Real.sqrt N_face * C_tr * ‖τ‖) ^ 2 :=
          mul_le_mul hsum_a_sq hsum_b_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = (Real.sqrt N_face * C_tr * ‖τ‖ * localH1Norm M K gradV traceV vHat) ^ 2 := by ring
  have hgrad_le : ‖gradV vHat.1‖ ≤ localH1Norm M K gradV traceV vHat := by
    rw [← sq_le_sq₀ (norm_nonneg _) (localH1Norm_nonneg M K gradV traceV vHat),
      localH1Norm_sq, localH1NormSq_def]
    have hsum_nonneg : 0 ≤ ∑ F : M.cellFaces K,
        (M.faceDiam F.1)⁻¹ * ‖vHat.2 F - traceV F vHat.1‖ ^ 2 :=
      Finset.sum_nonneg fun F _ ↦ mul_nonneg (inv_nonneg.mpr (M.faceDiam_pos F.1).le) (sq_nonneg _)
    linarith
  have hsq : ‖τ‖ ^ 2 ≤
      ((1 + Real.sqrt N_face * C_tr) * localH1Norm M K gradV traceV vHat) * ‖τ‖ := by
    calc
      ‖τ‖ ^ 2 = ⟪G_sub vHat, τ⟫_ℝ := (real_inner_self_eq_norm_sq τ).symm
      _ = ⟪gradV vHat.1, τ⟫_ℝ +
            ∑ F : M.cellFaces K, ⟪vHat.2 F - traceV F vHat.1, normalTraceF F τ⟫_ℝ :=
          hG.apply_inner vHat τ
      _ ≤ ‖gradV vHat.1‖ * ‖τ‖ + ∑ F : M.cellFaces K, a F * b F :=
          add_le_add (real_inner_le_norm _ _) (Finset.sum_le_sum fun F _ ↦ hface_term F)
      _ ≤ localH1Norm M K gradV traceV vHat * ‖τ‖ +
            Real.sqrt N_face * C_tr * ‖τ‖ * localH1Norm M K gradV traceV vHat :=
          add_le_add (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _)) hsum_ab
      _ = ((1 + Real.sqrt N_face * C_tr) * localH1Norm M K gradV traceV vHat) * ‖τ‖ := by ring
  nlinarith

/-- Commuting identity `(G_sub' (I_K v) : H_w) = π_W (gradEx v)` when `π_W` is the orthogonal
$L^2$-projector onto `W_sub_sub : Submodule ℝ H_w` and `(I_K, gradEx)` satisfy local Stokes and
projection orthogonality against `W_sub_sub`. -/
theorem apply_interp_eq_proj_grad {H_v H_w : Type*}
    [NormedAddCommGroup H_w] [InnerProductSpace ℝ H_w]
    {W_sub_sub : Submodule ℝ H_w} {π_W : H_w →ₗ[ℝ] H_w}
    (hProjW : FiniteElement.IsLocalL2Proj W_sub_sub π_W)
    {gradV' : V_T →ₗ[ℝ] W_sub_sub}
    {normalTraceF' : ∀ F : M.cellFaces K, W_sub_sub →ₗ[ℝ] V_F F.1}
    {G_sub' : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] W_sub_sub}
    (hG : IsSubmeshGradRecon M K gradV' traceV normalTraceF' G_sub')
    (gradEx : H_v → H_w) (I_K : H_v → V_T × (∀ F : M.cellFaces K, V_F F.1))
    (hStokesInterp : ∀ (v : H_v) (τ : W_sub_sub),
      ⟪gradEx v, (τ : H_w)⟫_ℝ =
        ⟪gradV' (I_K v).1, τ⟫_ℝ +
          ∑ F : M.cellFaces K, ⟪(I_K v).2 F - traceV F (I_K v).1, normalTraceF' F τ⟫_ℝ)
    (v : H_v) :
    (G_sub' (I_K v) : H_w) = π_W (gradEx v) := by
  have hmem : (G_sub' (I_K v) : H_w) - π_W (gradEx v) ∈ W_sub_sub :=
    Submodule.sub_mem W_sub_sub (G_sub' (I_K v)).2 (hProjW.mem_range (gradEx v))
  have horth : ∀ τ : W_sub_sub,
      ⟪(G_sub' (I_K v) : H_w) - π_W (gradEx v), (τ : H_w)⟫_ℝ = 0 := by
    intro τ
    rw [inner_sub_left, ← Submodule.coe_inner, hG.apply_inner, ← hStokesInterp v τ,
      hProjW.inner_eq (gradEx v) τ.2, sub_self]
  have hself := horth ⟨(G_sub' (I_K v) : H_w) - π_W (gradEx v), hmem⟩
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
  exact hself

/-- Optimal $O(h_K^k)$ consistency error bound
`‖(G_sub' (I_K v) : H_w) - gradEx v‖ ≤ C * M.cellDiam K ^ k * semiNorm v`
derived from `apply_interp_eq_proj_grad` and the $L^2$-projector approximation bound on
`W_sub_sub`. -/
theorem interp_error_le {H_v H_w : Type*}
    [NormedAddCommGroup H_w] [InnerProductSpace ℝ H_w]
    {W_sub_sub : Submodule ℝ H_w} {π_W : H_w →ₗ[ℝ] H_w}
    (hProjW : FiniteElement.IsLocalL2Proj W_sub_sub π_W)
    {gradV' : V_T →ₗ[ℝ] W_sub_sub}
    {normalTraceF' : ∀ F : M.cellFaces K, W_sub_sub →ₗ[ℝ] V_F F.1}
    {G_sub' : (V_T × (∀ F : M.cellFaces K, V_F F.1)) →ₗ[ℝ] W_sub_sub}
    (hG : IsSubmeshGradRecon M K gradV' traceV normalTraceF' G_sub')
    (gradEx : H_v → H_w) (I_K : H_v → V_T × (∀ F : M.cellFaces K, V_F F.1))
    (hStokesInterp : ∀ (v : H_v) (τ : W_sub_sub),
      ⟪gradEx v, (τ : H_w)⟫_ℝ =
        ⟪gradV' (I_K v).1, τ⟫_ℝ +
          ∑ F : M.cellFaces K, ⟪(I_K v).2 F - traceV F (I_K v).1, normalTraceF' F τ⟫_ℝ)
    {k : ℕ} {C : ℝ} {semiNorm : H_v → ℝ}
    (hApprox : ∀ v : H_v, ‖π_W (gradEx v) - gradEx v‖ ≤ C * M.cellDiam K ^ k * semiNorm v)
    (v : H_v) :
    ‖(G_sub' (I_K v) : H_w) - gradEx v‖ ≤ C * M.cellDiam K ^ k * semiNorm v := by
  rw [hG.apply_interp_eq_proj_grad hProjW gradEx I_K hStokesInterp v]
  exact hApprox v

end IsSubmeshGradRecon

end SubmeshGradRecon

end HybridHighOrder

end
