module

public import PaperLib.Combinatorics.Polytope.PointConfiguration.Flip
public import PaperLib.Combinatorics.Polytope.PointConfiguration.SecondaryPolytope
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Wall-Crossing and Flip-Connectedness of Regular Triangulations

Proof under standard Lean axioms of De Loera–Rambau–Santos Theorem 5.3.1: the subgraph
`regularFlipGraph A` of regular triangulations of any full-dimensional finite point configuration
$A : J \to \mathbb{R}^\iota$ is nonempty and connected by bistellar flips. Along a generic
straight-line homotopy between two regularity height vectors $\omega_0'$ and $\omega_1'$, circuit
functionals vanish at finitely many simple critical times in $(0, 1)$, and each single-circuit
wall-crossing either preserves the lower-envelope regular triangulation or performs a single
bistellar flip.

## Main definitions

- `PaperLib.PointConfiguration.regularFlipGraph`,
  `PaperLib.PointConfiguration.regularFlipGraphEmbedding`: the simple bistellar flip graph on
  regular triangulations of `A` and its induced-subgraph embedding into `flipGraph A`.

## Main results

- `PaperLib.PointConfiguration.liftedHyperplaneEval_add`,
  `PaperLib.PointConfiguration.liftedHyperplaneEval_smul`,
  `PaperLib.PointConfiguration.continuous_liftedHyperplaneEval_left`: linearity and continuity of
  `liftedHyperplaneEval A ω s x` in the height vector `ω` on a full-dimensional simplex `s`.
- `PaperLib.PointConfiguration.isOpen_setOf_isRegularTriangulationWith`,
  `PaperLib.PointConfiguration.IsRegularTriangulationWith.mem_iff`,
  `PaperLib.PointConfiguration.IsRegularTriangulationWith.unique`: openness of the regularity cone
  of `T` and lower-envelope characterization and uniqueness of `T` for a fixed height vector `ω`.
- `PaperLib.PointConfiguration.IsFullDim.exists_isRegularTriangulation`,
  `PaperLib.PointConfiguration.IsFullDim.exists_isTriangulation`,
  `PaperLib.PointConfiguration.IsFullDim.secondaryPolytope_nonempty`: existence of regular and
  geometric triangulations and nonemptiness of `secondaryPolytope A` for full-dimensional finite
  point configurations.
- `PaperLib.PointConfiguration.reachable_regularFlipGraph`,
  `PaperLib.PointConfiguration.connected_regularFlipGraph`,
  `PaperLib.PointConfiguration.reachable_flipGraph_of_isRegularTriangulation`: connectedness of
  regular triangulations by bistellar flips (DRS Theorem 5.3.1).
- `PaperLib.PointConfiguration.regularFlipGraph_adj_unitSquareTriangDiag_unitSquareTriangAntiDiag`,
  `PaperLib.PointConfiguration.connected_regularFlipGraph_unitSquareConfig`: concrete adjacency and
  connectedness witnesses on `unitSquareConfig`.

## References

- J. A. De Loera, J. Rambau, and F. Santos, *Triangulations: Structures for Algorithms and
  Applications*, Springer, 2010.
- I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, DOI 10.1007/978-0-8176-4771-1.
- L. J. Billera, P. Filliman, and B. Sturmfels, *Constructions and complexity of secondary
  polytopes*, Adv. Math. 83 (1990), 155–179, DOI 10.1016/0001-8708(90)90077-z.
- H. Edelsbrunner and N. R. Shah, *Incremental topological flipping works for regular
  triangulations*, Algorithmica 15 (1996), 223–241, DOI 10.1007/bf01975867.
-/

public section

open Function MeasureTheory Set SimpleGraph

namespace PaperLib.PointConfiguration

/-! ### 1. Linearity in Heights, Openness, and Lower-Envelope Uniqueness -/

section RegularOpenUnique
variable {J ι : Type*} [Fintype ι]

/-- Additivity of `liftedHyperplaneEval A ω s x` in the height vector `ω` on a full-dimensional
simplex `s`. -/
theorem liftedHyperplaneEval_add {A : J → (ι → ℝ)} (ω₁ ω₂ : J → ℝ) {s : Finset J}
    (hs : IsFullSimplex A s) (x : ι → ℝ) :
    liftedHyperplaneEval A (ω₁ + ω₂) s x =
      liftedHyperplaneEval A ω₁ s x + liftedHyperplaneEval A ω₂ s x := by
  obtain ⟨f₁, hf₁⟩ := exists_affineMap_apply_eq ω₁ hs
  obtain ⟨f₂, hf₂⟩ := exists_affineMap_apply_eq ω₂ hs
  have h1 := eq_liftedHyperplaneEval_of_forall_mem hs (ω := ω₁ + ω₂) (f := f₁ + f₂)
    (fun j hj ↦ by simp [hf₁ j hj, hf₂ j hj]) x
  simpa [eq_liftedHyperplaneEval_of_forall_mem hs hf₁ x,
    eq_liftedHyperplaneEval_of_forall_mem hs hf₂ x] using h1.symm

/-- Scalar homogeneity of `liftedHyperplaneEval A ω s x` in the height vector `ω` on a
full-dimensional simplex `s`. -/
theorem liftedHyperplaneEval_smul {A : J → (ι → ℝ)} (c : ℝ) (ω : J → ℝ) {s : Finset J}
    (hs : IsFullSimplex A s) (x : ι → ℝ) :
    liftedHyperplaneEval A (c • ω) s x = c * liftedHyperplaneEval A ω s x := by
  obtain ⟨f, hf⟩ := exists_affineMap_apply_eq ω hs
  have h1 := eq_liftedHyperplaneEval_of_forall_mem hs (ω := c • ω) (f := c • f)
    (fun j hj ↦ by simp [hf j hj]) x
  simpa [eq_liftedHyperplaneEval_of_forall_mem hs hf x] using h1.symm

/-- Continuity of `ω ↦ liftedHyperplaneEval A ω s x` on a finite index type `J` for any
full-dimensional simplex `s`. -/
theorem continuous_liftedHyperplaneEval_left [Finite J] {A : J → (ι → ℝ)} {s : Finset J}
    (hs : IsFullSimplex A s) (x : ι → ℝ) :
    Continuous (fun ω : J → ℝ ↦ liftedHyperplaneEval A ω s x) :=
  ({ toFun := fun ω : J → ℝ ↦ liftedHyperplaneEval A ω s x
     map_add' := fun ω₁ ω₂ ↦ liftedHyperplaneEval_add ω₁ ω₂ hs x
     map_smul' := fun c ω ↦ by simp [liftedHyperplaneEval_smul c ω hs x] } :
    (J → ℝ) →ₗ[ℝ] ℝ).continuous_of_finiteDimensional

/-- For any finite point configuration `A` and facet collection `T`, the regularity locus
`{ω : J → ℝ | IsRegularTriangulationWith A ω T}` is open in `J → ℝ`. -/
theorem isOpen_setOf_isRegularTriangulationWith [DecidableEq J] [Finite J] (A : J → (ι → ℝ))
    (T : Finset (Finset J)) :
    IsOpen {ω : J → ℝ | IsRegularTriangulationWith A ω T} := by
  cases nonempty_fintype J
  by_cases hT : IsTriangulation A T
  · have heq : {ω : J → ℝ | IsRegularTriangulationWith A ω T} =
        ⋂ s ∈ T, ⋂ j ∈ Finset.univ \ s,
          {ω : J → ℝ | liftedHyperplaneEval A ω s (A j) < ω j} := by
      ext ω; simp [isRegularTriangulationWith_iff, hT]
    rw [heq]
    exact T.finite_toSet.isOpen_biInter fun s hs ↦
      (Finset.univ \ s).finite_toSet.isOpen_biInter fun j _ ↦
        isOpen_lt (continuous_liftedHyperplaneEval_left (hT.isFullSimplex hs) (A j))
          (continuous_apply j)
  · have heq : {ω : J → ℝ | IsRegularTriangulationWith A ω T} = ∅ := by
      ext ω; simp [isRegularTriangulationWith_iff, hT]
    rw [heq]
    exact isOpen_empty

/-- **Lower-Envelope Facet Characterization**: if `T` is regular with respect to `ω`, then the
facets of `T` are precisely the full-dimensional simplices of `A` whose lifted hyperplanes lie
strictly below `(A j, ω j)` for every `j ∉ s`. -/
theorem IsRegularTriangulationWith.mem_iff [DecidableEq J] {A : J → (ι → ℝ)} {ω : J → ℝ}
    {T : Finset (Finset J)} (hT : IsRegularTriangulationWith A ω T) {s : Finset J} :
    s ∈ T ↔ IsFullSimplex A s ∧ ∀ j : J, j ∉ s → liftedHyperplaneEval A ω s (A j) < ω j := by
  refine ⟨fun hs ↦ ⟨hT.isTriangulation.isFullSimplex hs, fun j hj ↦
    hT.liftedHyperplaneEval_lt hs hj⟩, fun ⟨hs_full, hs_lt⟩ ↦ ?_⟩
  have hs_card_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_full.nonempty.card_pos
  let b : ι → ℝ := ∑ j ∈ s, ((s.card : ℝ))⁻¹ • A j
  have hb_sum : ∑ _j ∈ s, ((s.card : ℝ))⁻¹ = 1 := by simp [mul_inv_cancel₀ hs_card_pos.ne']
  have hb_s : b ∈ simplexHull A s := mem_simplexHull_iff.mpr
    ⟨fun _ ↦ ((s.card : ℝ))⁻¹, fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), hb_sum, rfl⟩
  obtain ⟨s₀, hs₀T, hbs₀⟩ := Set.mem_iUnion₂.mp
    (hT.isTriangulation.biUnion_simplexHull.symm ▸ simplexHull_subset_configHull A s hb_s)
  have hs₀_full := hT.isTriangulation.isFullSimplex hs₀T
  rcases mem_simplexHull_iff.mp hbs₀ with ⟨α, hα0, hα1, hα_eq⟩
  have hs_le : ∀ k : J, liftedHyperplaneEval A ω s (A k) ≤ ω k := fun k ↦ by
    by_cases hks : k ∈ s
    · rw [liftedHyperplaneEval_apply_mem ω hs_full hks]
    · exact (hs_lt k hks).le
  have hineq₁ : liftedHyperplaneEval A ω s b ≤ liftedHyperplaneEval A ω s₀ b := by
    rw [← hα_eq, liftedHyperplaneEval_sum_smul ω hs_full s₀ α A hα1,
      liftedHyperplaneEval_sum_smul ω hs₀_full s₀ α A hα1]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [liftedHyperplaneEval_apply_mem ω hs₀_full hk]
    exact mul_le_mul_of_nonneg_left (hs_le k) (hα0 k hk)
  have hsub : s ⊆ s₀ := by
    intro jStar hjStar
    by_contra hjStar_not
    have hlt : liftedHyperplaneEval A ω s₀ b < liftedHyperplaneEval A ω s b := by
      dsimp only [b]
      rw [liftedHyperplaneEval_sum_smul ω hs₀_full s _ A hb_sum,
        liftedHyperplaneEval_sum_smul ω hs_full s _ A hb_sum, ← sub_pos, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]; rw [← Finset.add_sum_erase _ _ hjStar]
      refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun j hj ↦ ?_)
      · rw [liftedHyperplaneEval_apply_mem ω hs_full hjStar]
        exact mul_pos (inv_pos.mpr hs_card_pos)
          (sub_pos.mpr (hT.liftedHyperplaneEval_lt hs₀T hjStar_not))
      · rw [liftedHyperplaneEval_apply_mem ω hs_full (Finset.mem_of_mem_erase hj)]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (sub_nonneg.mpr (hT.liftedHyperplaneEval_le hs₀T j))
    exact lt_irrefl _ (hineq₁.trans_lt hlt)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hs_full.card_eq, hs₀_full.card_eq]) ▸ hs₀T

/-- At most one triangulation can be regular with respect to a given height vector `ω`. -/
theorem IsRegularTriangulationWith.unique [DecidableEq J] {A : J → (ι → ℝ)} {ω : J → ℝ}
    {T₁ T₂ : Finset (Finset J)} (h₁ : IsRegularTriangulationWith A ω T₁)
    (h₂ : IsRegularTriangulationWith A ω T₂) : T₁ = T₂ := by
  ext s; rw [h₁.mem_iff, h₂.mem_iff]

end RegularOpenUnique

/-! ### 2. Generic Height Perturbation & Existence of Regular Triangulations -/

section CircuitForms
variable {J ι : Type*} [Fintype J]

private noncomputable def circuitDepVec {A : J → (ι → ℝ)} (Z : {Z : Finset J // IsCircuit A Z}) :
    J → ℝ :=
  Z.2.exists_isAffineDepVec.choose

private lemma circuitDepVec_spec {A : J → (ι → ℝ)} (Z : {Z : Finset J // IsCircuit A Z}) :
    IsAffineDepVec A (circuitDepVec Z) ∧ Function.support (circuitDepVec Z) = (Z.1 : Set J) :=
  Z.2.exists_isAffineDepVec.choose_spec

private noncomputable def circuitLinearForm {A : J → (ι → ℝ)}
    (Z : {Z : Finset J // IsCircuit A Z}) : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun η := ∑ j : J, circuitDepVec Z j * η j
  map_add' η₁ η₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c η := by simp [mul_left_comm, ← Finset.mul_sum]

private lemma ker_circuitLinearForm_ne_top {A : J → (ι → ℝ)}
    (Z : {Z : Finset J // IsCircuit A Z}) :
    LinearMap.ker (circuitLinearForm Z) ≠ ⊤ := by
  classical
  intro htop; obtain ⟨z, hz⟩ := Z.2.nonempty
  have hmem : Pi.single z (1 : ℝ) ∈ LinearMap.ker (circuitLinearForm Z) :=
    htop.symm ▸ Submodule.mem_top
  exact Function.mem_support.mp ((circuitDepVec_spec Z).2.symm ▸ Finset.mem_coe.mpr hz)
    (by simpa [circuitLinearForm, Pi.single_apply] using hmem)

private lemma circuit_generic_of_circuitLinearForm_ne_zero {A : J → (ι → ℝ)} {ω : J → ℝ}
    (hω : ∀ Z : {Z : Finset J // IsCircuit A Z}, circuitLinearForm Z ω ≠ 0) :
    ∀ Z, IsCircuit A Z → ∀ w, IsAffineDepVec A w → Function.support w ⊆ (Z : Set J) →
      ∑ j : J, w j * ω j ≠ 0 := by
  intro Z hZ w hw hsupp
  let Zc : {Z : Finset J // IsCircuit A Z} := ⟨Z, hZ⟩
  obtain ⟨c, hc_ne, rfl⟩ :=
    hZ.exists_ne_zero_eq_smul (circuitDepVec_spec Zc).1 (circuitDepVec_spec Zc).2.subset hw hsupp
  have hsc : (∑ j : J, (c • circuitDepVec Zc) j * ω j) = c * circuitLinearForm Zc ω := by
    simp [circuitLinearForm, mul_assoc, ← Finset.mul_sum]
  rw [hsc]; exact mul_ne_zero hc_ne (hω Zc)

private lemma exists_mem_open_circuit_generic (A : J → (ι → ℝ)) {U : Set (J → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ ω ∈ U, ∀ Z : {Z : Finset J // IsCircuit A Z}, circuitLinearForm Z ω ≠ 0 := by
  let Bad : Set (J → ℝ) :=
    ⋃ Z : {Z : Finset J // IsCircuit A Z}, (LinearMap.ker (circuitLinearForm Z) : Set (J → ℝ))
  have hBad_null : volume Bad = 0 :=
    measure_iUnion_null fun Z ↦
      Measure.addHaar_submodule volume _ (ker_circuitLinearForm_ne_top Z)
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hex : ∃ ω ∈ U, ω ∉ Bad := by
    by_contra hall; push Not at hall; exact hU_pos.ne' (measure_mono_null hall hBad_null)
  rcases hex with ⟨ω, hωU, hωBad⟩
  exact ⟨ω, hωU, fun Z h0 ↦ hωBad (Set.mem_iUnion.mpr ⟨Z, h0⟩)⟩

end CircuitForms

section Existence
variable {J ι : Type*} [DecidableEq J] [Finite J] [Fintype ι]

/-- Every full-dimensional finite point configuration admits at least one regular triangulation. -/
theorem IsFullDim.exists_isRegularTriangulation {A : J → (ι → ℝ)} (hA : IsFullDim A) :
    ∃ T : Finset (Finset J), IsRegularTriangulation A T := by
  cases nonempty_fintype J
  obtain ⟨ω, -, hω⟩ := exists_mem_open_circuit_generic A isOpen_univ ⟨0, Set.mem_univ 0⟩
  obtain ⟨T, hT⟩ :=
    hA.exists_isRegularTriangulationWith (circuit_generic_of_circuitLinearForm_ne_zero hω)
  exact ⟨T, hT.isRegularTriangulation⟩

/-- Every full-dimensional finite point configuration admits at least one geometric triangulation.
-/
theorem IsFullDim.exists_isTriangulation {A : J → (ι → ℝ)} (hA : IsFullDim A) :
    ∃ T : Finset (Finset J), IsTriangulation A T := by
  obtain ⟨T, hT⟩ := hA.exists_isRegularTriangulation
  exact ⟨T, hT.isTriangulation⟩

/-- For any full-dimensional finite point configuration `A`, `secondaryPolytope A` is nonempty. -/
theorem IsFullDim.secondaryPolytope_nonempty {A : J → (ι → ℝ)} (hA : IsFullDim A) :
    (secondaryPolytope A).Nonempty := by
  obtain ⟨T, hT⟩ := hA.exists_isTriangulation
  exact ⟨gkzVector A T, gkzVector_mem_secondaryPolytope hT⟩

end Existence

/-! ### 3. The Regular Bistellar Flip Graph -/

section RegularFlipGraph
variable {J ι : Type*} [DecidableEq J] [Fintype J] [Fintype ι]

/-- **Regular bistellar flip graph** on the subtype of all regular triangulations of `A`, induced
by `flipGraph A`. -/
@[expose] def regularFlipGraph (A : J → (ι → ℝ)) :
    SimpleGraph {T : Finset (Finset J) // IsRegularTriangulation A T} where
  Adj T₁ T₂ := AreFlipAdjacent A T₁.1 T₂.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

@[simp, grind =]
lemma regularFlipGraph_adj {A : J → (ι → ℝ)}
    {T₁ T₂ : {T : Finset (Finset J) // IsRegularTriangulation A T}} :
    (regularFlipGraph A).Adj T₁ T₂ ↔ AreFlipAdjacent A T₁.1 T₂.1 := Iff.rfl

/-- Canonical induced-subgraph embedding of `regularFlipGraph A` into `flipGraph A`. -/
def regularFlipGraphEmbedding (A : J → (ι → ℝ)) :
    regularFlipGraph A ↪g flipGraph A where
  toFun T := ⟨T.1, T.2.isTriangulation⟩
  inj' T₁ T₂ h := Subtype.ext (by simpa using congrArg Subtype.val h)
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma regularFlipGraphEmbedding_apply (A : J → (ι → ℝ))
    (T : {T : Finset (Finset J) // IsRegularTriangulation A T}) :
    regularFlipGraphEmbedding A T = ⟨T.1, T.2.isTriangulation⟩ := by rfl

end RegularFlipGraph

/-! ### 4. Wall-Crossing and Connectedness of Regular Triangulations (DRS Theorem 5.3.1) -/

section FlipConnected
variable {J ι : Type*} [DecidableEq J] [Fintype J] [Fintype ι]

private def lineHeight (ω₀ ω₁ : J → ℝ) (t : ℝ) : J → ℝ :=
  (1 - t) • ω₀ + t • ω₁

omit [DecidableEq J] in
private lemma sum_mul_lineHeight (u ω₀ ω₁ : J → ℝ) (t : ℝ) :
    (∑ k : J, u k * lineHeight ω₀ ω₁ t k) =
      (1 - t) * (∑ k : J, u k * ω₀ k) + t * (∑ k : J, u k * ω₁ k) := by
  simp only [lineHeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma pos_of_affine_ne_zero {I : Set ℝ} (hI : Convex ℝ I) {p q t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) (hne : ∀ t ∈ I, (1 - t) * p + t * q ≠ 0)
    (hpos : 0 < (1 - t₀) * p + t₀ * q) :
    0 < (1 - t₁) * p + t₁ * q := by
  by_contra hnot
  have hneg : (1 - t₁) * p + t₁ * q < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hne t₁ ht₁)
  let v₀ : ℝ := (1 - t₀) * p + t₀ * q
  let v₁ : ℝ := (1 - t₁) * p + t₁ * q
  have hdiff : 0 < v₀ - v₁ := by dsimp [v₀, v₁]; linarith
  let a : ℝ := -v₁ / (v₀ - v₁)
  let b : ℝ := v₀ / (v₀ - v₁)
  have ha : 0 ≤ a := div_nonneg (by dsimp [v₁]; linarith) hdiff.le
  have hb : 0 ≤ b := div_nonneg hpos.le hdiff.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hdiff.ne']; ring
  refine hne (a * t₀ + b * t₁) (hI ht₀ ht₁ ha hb hab) ?_
  calc (1 - (a * t₀ + b * t₁)) * p + (a * t₀ + b * t₁) * q
    _ = ((a + b) - (a * t₀ + b * t₁)) * p + (a * t₀ + b * t₁) * q := by rw [hab]
    _ = a * v₀ + b * v₁ := by dsimp [v₀, v₁]; ring
    _ = 0 := by dsimp [a, b]; field_simp [hdiff.ne']; ring

private lemma sum_mul_eq_mul_sub_liftedHyperplaneEval {A : J → (ι → ℝ)} {s : Finset J}
    (hs : IsFullSimplex A s) {z : J} (hz : z ∉ s) {w : J → ℝ}
    (hw_sum : ∑ k : J, w k = 0) (hw_vec : ∑ k : J, w k • A k = 0)
    (hw_out : ∀ k, k ∉ insert z s → w k = 0) (ω : J → ℝ) :
    ∑ k : J, w k * ω k = w z * (ω z - liftedHyperplaneEval A ω s (A z)) := by
  have hsplit_sum : w z + ∑ k ∈ s, w k = 0 := by
    rw [← Finset.sum_insert hz,
      Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hw_out k hk, hw_sum]
  have hsplit_vec : w z • A z + ∑ k ∈ s, w k • A k = 0 := by
    rw [← Finset.sum_insert (f := fun k ↦ w k • A k) hz,
      Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by simp [hw_out k hk], hw_vec]
  have hsplit_ω : ∑ k : J, w k * ω k = w z * ω z + ∑ k ∈ s, w k * ω k := by
    rw [← Finset.sum_subset (Finset.subset_univ (insert z s))
      (fun k _ hk ↦ by simp [hw_out k hk]), Finset.sum_insert hz]
  by_cases hwz : w z = 0
  · have hw0 : w = 0 := by
      by_contra hw_ne
      have hsupp : Function.support w ⊆ (s : Set J) := fun k hk ↦ by
        by_contra hks
        have hkz : k ≠ z := fun h ↦ hk (h ▸ hwz)
        exact hk (hw_out k fun hm ↦ (Finset.mem_insert.mp hm).elim hkz hks)
      exact isAffinelyDependentSet_iff.mp
        (isAffinelyDependentSet_iff_exists_isAffineDepVec.mpr
          ⟨w, ⟨hw_ne, hw_sum, hw_vec⟩, hsupp⟩)
        hs.affineIndependent
    simp [hw0]
  · let c : J → ℝ := fun k ↦ -w k / w z
    have hc_sum : ∑ k ∈ s, c k = 1 := by
      dsimp only [c]
      rw [← Finset.sum_div, Finset.sum_neg_distrib, show -∑ k ∈ s, w k = w z by linarith,
        div_self hwz]
    have hc_vec : ∑ k ∈ s, c k • A k = A z := by
      ext i; have hi := congrFun hsplit_vec i
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have hrew : ∑ k ∈ s, (-w k / w z) * A k i = -(∑ k ∈ s, w k * A k i) / w z := by
        calc ∑ k ∈ s, (-w k / w z) * A k i
          _ = ∑ k ∈ s, -(w k * A k i) / w z := Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = -(∑ k ∈ s, w k * A k i) / w z := by rw [← Finset.sum_div, Finset.sum_neg_distrib]
      dsimp only [c]
      rw [hrew, show -(∑ k ∈ s, w k * A k i) = w z * A z i by linarith,
        mul_div_cancel_left₀ _ hwz]
    have heval : liftedHyperplaneEval A ω s (A z) = -(∑ k ∈ s, w k * ω k) / w z := by
      rw [← hc_vec, liftedHyperplaneEval_sum_smul ω hs s c A hc_sum]
      calc ∑ k ∈ s, c k * liftedHyperplaneEval A ω s (A k)
        _ = ∑ k ∈ s, -(w k * ω k) / w z := Finset.sum_congr rfl fun k hk ↦ by
            rw [liftedHyperplaneEval_apply_mem ω hs hk]; dsimp [c]; ring
        _ = -(∑ k ∈ s, w k * ω k) / w z := by rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [heval, hsplit_ω]; field_simp [hwz]; ring

private lemma exists_fundamentalCircuit {A : J → (ι → ℝ)} {s : Finset J}
    (hs : IsFullSimplex A s) {j : J} (hj : j ∉ s) :
    ∃ (Z : Finset J) (u : J → ℝ), IsCircuit A Z ∧ Z ⊆ insert j s ∧ j ∈ Z ∧
      IsAffineDepVec A u ∧ Function.support u = (Z : Set J) ∧
      (∀ ω : J → ℝ, ∑ k : J, u k * ω k = ω j - liftedHyperplaneEval A ω s (A j)) := by
  have hdep : IsAffinelyDependentSet A (insert j s) := isAffinelyDependentSet_of_card_gt A
    (by rw [Finset.card_insert_of_notMem hj, hs.card_eq]; omega)
  obtain ⟨Z, hZ_sub, hZ⟩ := exists_subset_isCircuit_of_isAffinelyDependentSet hdep
  have hjZ : j ∈ Z := by
    by_contra hjZ
    exact isAffinelyDependentSet_iff.mp (hZ.isAffinelyDependentSet.mono fun k hk ↦
      (Finset.mem_insert.mp (hZ_sub hk)).resolve_left fun hkj ↦ hjZ (hkj ▸ hk))
      hs.affineIndependent
  obtain ⟨w, hw, hw_supp⟩ := hZ.exists_isAffineDepVec
  have hwj : w j ≠ 0 := Function.mem_support.mp (hw_supp.symm ▸ hjZ)
  let u : J → ℝ := (w j)⁻¹ • w
  have hu_dep : IsAffineDepVec A u := hw.smul (inv_ne_zero hwj)
  have hu_supp : Function.support u = (Z : Set J) :=
    hZ.support_eq_of_isAffineDepVec hu_dep fun k hk ↦
      hw_supp ▸ Function.mem_support.mpr fun h0 ↦ hk (by simp [u, h0])
  have huj : u j = 1 := inv_mul_cancel₀ hwj
  have hu_out : ∀ k, k ∉ insert j s → u k = 0 := fun k hk ↦
    Function.notMem_support.mp fun hm ↦ hk (hZ_sub (Finset.mem_coe.mp (hu_supp ▸ hm)))
  refine ⟨Z, u, hZ, hZ_sub, hjZ, hu_dep, hu_supp, fun ω ↦ ?_⟩
  rw [sum_mul_eq_mul_sub_liftedHyperplaneEval hs hj hu_dep.sum_eq_zero hu_dep.sum_smul_eq_zero
    hu_out ω, huj, one_mul]

private lemma isRegularTriangulationWith_of_convex_circuit_free {A : J → (ι → ℝ)}
    {ω₀ ω₁ : J → ℝ} {I : Set ℝ} (hI : Convex ℝ I) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I)
    (hgen : ∀ t ∈ I, ∀ Z, IsCircuit A Z → ∀ w, IsAffineDepVec A w →
      Function.support w ⊆ (Z : Set J) → ∑ k : J, w k * lineHeight ω₀ ω₁ t k ≠ 0)
    {T : Finset (Finset J)} (hT : IsRegularTriangulationWith A (lineHeight ω₀ ω₁ t₀) T) :
    IsRegularTriangulationWith A (lineHeight ω₀ ω₁ t₁) T := by
  refine isRegularTriangulationWith_iff.mpr ⟨hT.isTriangulation, fun s hs j hj ↦ ?_⟩
  obtain ⟨Z, u, hZ, -, -, hu_dep, hu_supp, hu_eval⟩ :=
    exists_fundamentalCircuit (hT.isTriangulation.isFullSimplex hs) hj
  have hpos₀ : 0 < (1 - t₀) * (∑ k : J, u k * ω₀ k) + t₀ * (∑ k : J, u k * ω₁ k) := by
    rw [← sum_mul_lineHeight, hu_eval, sub_pos]; exact hT.liftedHyperplaneEval_lt hs hj
  have hpos₁ := pos_of_affine_ne_zero hI ht₀ ht₁
    (fun t ht ↦ sum_mul_lineHeight u ω₀ ω₁ t ▸ hgen t ht Z hZ u hu_dep hu_supp.subset) hpos₀
  rw [← sum_mul_lineHeight, hu_eval, sub_pos] at hpos₁; exact hpos₁

omit [Fintype J] in
private lemma eq_of_isTriangulation_of_subset {A : J → (ι → ℝ)} {T₁ T₂ : Finset (Finset J)}
    (h₁ : IsTriangulation A T₁) (h₂ : IsTriangulation A T₂) (hsub : T₁ ⊆ T₂) :
    T₁ = T₂ := by
  have hsum := Finset.sum_sdiff hsub (f := normalizedSimplexVolume A)
  rw [sum_normalizedSimplexVolume_eq h₁, sum_normalizedSimplexVolume_eq h₂] at hsum
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
    normalizedSimplexVolume_nonneg A s).mp (by linarith)
  refine Finset.Subset.antisymm hsub fun s hs₂ ↦ ?_
  by_contra hs₁
  exact (h₂.isFullSimplex hs₂).normalizedSimplexVolume_pos.ne'
    (hall0 s (Finset.mem_sdiff.mpr ⟨hs₂, hs₁⟩))

private lemma wall_crossing_oriented {A : J → (ι → ℝ)} {ω₀ ω₁ : J → ℝ} {a tk b : ℝ}
    (hatk : a < tk) (htkb : tk < b) {Zpos Zneg : Finset J}
    (hZ_ori : IsOrientedCircuit A Zpos Zneg) {w : J → ℝ} (hw : IsAffineDepVec A w)
    (hpos : ∀ j, 0 < w j ↔ j ∈ Zpos) (hneg : ∀ j, w j < 0 ↔ j ∈ Zneg)
    (hwa_pos : 0 < ∑ k : J, w k * lineHeight ω₀ ω₁ a k)
    (hwtk_zero : ∑ k : J, w k * lineHeight ω₀ ω₁ tk k = 0)
    (hwb_neg : ∑ k : J, w k * lineHeight ω₀ ω₁ b k < 0)
    (hother : ∀ Z', IsCircuit A Z' → Z' ≠ Zpos ∪ Zneg → ∀ t ∈ Set.Icc a b,
      ∀ u, IsAffineDepVec A u → Function.support u ⊆ (Z' : Set J) →
        ∑ k : J, u k * lineHeight ω₀ ω₁ t k ≠ 0)
    {Ua Ub : Finset (Finset J)}
    (hUa : IsRegularTriangulationWith A (lineHeight ω₀ ω₁ a) Ua)
    (hUb : IsRegularTriangulationWith A (lineHeight ω₀ ω₁ b) Ub)
    (hne : Ua ≠ Ub) :
    SupportsFlip A Ua Zpos Zneg ∧ flipTriangulation Ua Zpos Zneg = Ub := by
  let Z : Finset J := Zpos ∪ Zneg
  have hZ : IsCircuit A Z := hZ_ori.isCircuit_union
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, (hatk.trans htkb).le⟩
  have htk_mem : tk ∈ Set.Icc a b := ⟨hatk.le, htkb.le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨(hatk.trans htkb).le, le_rfl⟩
  have hw_supp : Function.support w = (Z : Set J) := by
    ext j
    simp only [Function.mem_support, ne_eq, Z, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      ← hpos, ← hneg]
    exact ⟨fun h ↦ (lt_or_gt_of_ne h).symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
  have hw_out_Z : ∀ j, j ∉ Z → w j = 0 := fun j hj ↦ Function.notMem_support.mp (hw_supp ▸ hj)
  have hZ_zero_all : ∀ u, IsAffineDepVec A u → Function.support u ⊆ (Z : Set J) →
      ∑ k : J, u k * lineHeight ω₀ ω₁ tk k = 0 := by
    intro u hu hsupp
    obtain ⟨c, -, rfl⟩ := hZ.exists_ne_zero_eq_smul hw hw_supp.subset hu hsupp
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hwtk_zero]
  have hdiff_decomp : ∀ s ∈ Ua, s ∉ Ub →
      ∃ j₀ ∈ Zpos, ∃ η : Finset J,
        Disjoint η Z ∧ Z.erase j₀ ⊆ s ∧ s \ Z.erase j₀ = η ∧ s = Z.erase j₀ ∪ η := by
    intro s hsUa hsUb
    have hs_full := hUa.isTriangulation.isFullSimplex hsUa
    have hex_j₀ : ∃ j₀, j₀ ∉ s ∧
        ∃ u, IsAffineDepVec A u ∧ Function.support u = (Z : Set J) ∧ Z ⊆ insert j₀ s ∧ j₀ ∈ Z := by
      by_contra hall; push Not at hall
      refine hsUb (hUb.mem_iff.mpr ⟨hs_full, fun j hj ↦ ?_⟩)
      obtain ⟨Z', u, hZ', hZ'_sub, hjZ', hu_dep, hu_supp, hu_eval⟩ :=
        exists_fundamentalCircuit hs_full hj
      have hZ'_ne : Z' ≠ Z := fun heq ↦ hall j hj u hu_dep (heq ▸ hu_supp) (heq ▸ hZ'_sub)
        (heq ▸ hjZ')
      have hpos_a : 0 < (1 - a) * (∑ k : J, u k * ω₀ k) + a * (∑ k : J, u k * ω₁ k) := by
        rw [← sum_mul_lineHeight, hu_eval, sub_pos]; exact hUa.liftedHyperplaneEval_lt hsUa hj
      have hpos_b := pos_of_affine_ne_zero (convex_Icc a b) ha_mem hb_mem
        (fun t ht ↦ sum_mul_lineHeight u ω₀ ω₁ t ▸ hother Z' hZ' hZ'_ne t ht u hu_dep
          hu_supp.subset) hpos_a
      rw [← sum_mul_lineHeight, hu_eval, sub_pos] at hpos_b; exact hpos_b
    rcases hex_j₀ with ⟨j₀, hj₀_not_s, -, -, -, hZ_sub, -⟩
    have her_sub : Z.erase j₀ ⊆ s := fun x hx ↦
      (Finset.mem_insert.mp (hZ_sub (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.ne_of_mem_erase hx)
    have hwa_eq := sum_mul_eq_mul_sub_liftedHyperplaneEval hs_full hj₀_not_s hw.sum_eq_zero
      hw.sum_smul_eq_zero (fun k hk ↦ hw_out_Z k fun hkZ ↦ hk (hZ_sub hkZ)) (lineHeight ω₀ ω₁ a)
    have hexcess_pos := sub_pos.mpr (hUa.liftedHyperplaneEval_lt hsUa hj₀_not_s)
    have hwj₀_pos : 0 < w j₀ := pos_of_mul_pos_left (hwa_eq ▸ hwa_pos) hexcess_pos.le
    let η : Finset J := s \ Z.erase j₀
    have hdisj : Disjoint η Z := Finset.disjoint_left.mpr fun x hxη hxZ ↦ by
      rcases Finset.mem_sdiff.mp hxη with ⟨hxs, hx_not_er⟩
      have hxj₀ : x = j₀ := by
        by_contra hne_x; exact hx_not_er (Finset.mem_erase.mpr ⟨hne_x, hxZ⟩)
      exact hj₀_not_s (hxj₀ ▸ hxs)
    exact ⟨j₀, (hpos j₀).mp hwj₀_pos, η, hdisj, her_sub, rfl,
      (Finset.union_sdiff_of_subset her_sub).symm⟩
  let La : Finset (Finset J) := flipMaxLink Ua Z Zpos
  have hlink_facets : ∀ η ∈ La, Disjoint η Z ∧
      (∀ z ∈ Zpos, Z.erase z ∪ η ∈ Ua) ∧ (∀ z ∈ Zneg, Z.erase z ∪ η ∈ Ub) := by
    intro η hηLa
    obtain ⟨z₁, hz₁_pos, hη_ml⟩ := mem_flipMaxLink.mp hηLa
    obtain ⟨s₁, hs₁Ua, her₁_sub, hs₁_sdiff⟩ := mem_maxLink.mp hη_ml
    have hs₁_full := hUa.isTriangulation.isFullSimplex hs₁Ua
    have hz₁Z : z₁ ∈ Z := Finset.mem_union_left Zneg hz₁_pos
    have hz₁_not_s₁ : z₁ ∉ s₁ := fun hz₁s ↦ by
      refine isAffinelyDependentSet_iff.mp
        (hZ.isAffinelyDependentSet.mono fun x hxZ ↦ ?_) hs₁_full.affineIndependent
      by_cases hxz : x = z₁
      · exact hxz ▸ hz₁s
      · exact her₁_sub (Finset.mem_erase.mpr ⟨hxz, hxZ⟩)
    have hdisj_ηZ : Disjoint η Z := by
      rw [← hs₁_sdiff, Finset.disjoint_left]; intro x hx_sd hxZ
      rcases Finset.mem_sdiff.mp hx_sd with ⟨hxs₁, hx_not_er⟩
      have hxz₁ : x = z₁ := by
        by_contra hne_x; exact hx_not_er (Finset.mem_erase.mpr ⟨hne_x, hxZ⟩)
      exact hz₁_not_s₁ (hxz₁ ▸ hxs₁)
    have hs₁_eq : s₁ = Z.erase z₁ ∪ η := by
      rw [← hs₁_sdiff, Finset.union_sdiff_of_subset her₁_sub]
    have hins₁_eq : insert z₁ s₁ = Z ∪ η := by
      rw [hs₁_eq, ← Finset.insert_union, Finset.insert_erase hz₁Z]
    have hw_out_ins₁ : ∀ k, k ∉ insert z₁ s₁ → w k = 0 := fun k hk ↦
      hw_out_Z k fun hkZ ↦ hk (hins₁_eq ▸ Finset.mem_union_left η hkZ)
    have hs₁_eval_z₁_tk :
        liftedHyperplaneEval A (lineHeight ω₀ ω₁ tk) s₁ (A z₁) = lineHeight ω₀ ω₁ tk z₁ := by
      have h0 := sum_mul_eq_mul_sub_liftedHyperplaneEval hs₁_full hz₁_not_s₁ hw.sum_eq_zero
        hw.sum_smul_eq_zero hw_out_ins₁ (lineHeight ω₀ ω₁ tk)
      rw [hwtk_zero] at h0
      linarith [(mul_eq_zero.mp h0.symm).resolve_left ((hpos z₁).mpr hz₁_pos).ne']
    have hsz_core : ∀ z ∈ Z, IsFullSimplex A (Z.erase z ∪ η) ∧
        (∀ x, liftedHyperplaneEval A (lineHeight ω₀ ω₁ tk) (Z.erase z ∪ η) x =
          liftedHyperplaneEval A (lineHeight ω₀ ω₁ tk) s₁ x) ∧
        (∀ j, j ∉ Z ∪ η →
          liftedHyperplaneEval A (lineHeight ω₀ ω₁ a) (Z.erase z ∪ η) (A j) <
            lineHeight ω₀ ω₁ a j ∧
          liftedHyperplaneEval A (lineHeight ω₀ ω₁ b) (Z.erase z ∪ η) (A j) <
            lineHeight ω₀ ω₁ b j) := by
      intro z hzZ
      have hsz_full : IsFullSimplex A (Z.erase z ∪ η) := by
        by_cases hzz₁ : z = z₁
        · exact hzz₁ ▸ hs₁_eq ▸ hs₁_full
        · have hz_s₁ : z ∈ s₁ := hs₁_eq ▸
            Finset.mem_union_left η (Finset.mem_erase.mpr ⟨hzz₁, hzZ⟩)
          have hz_not_η : z ∉ η := fun hm ↦ Finset.disjoint_left.mp hdisj_ηZ hm hzZ
          have hsz_ins : Z.erase z ∪ η = insert z₁ (s₁.erase z) := by
            ext k; simp only [hs₁_eq, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
            by_cases hkz₁ : k = z₁
            · subst hkz₁; simp [Ne.symm hzz₁, hz₁Z]
            · by_cases hkz : k = z
              · subst hkz; simp [hkz₁, hz_not_η]
              · simp [hkz₁, hkz]
          have hvol := abs_mul_normalizedSimplexVolume_insert_erase_eq hs₁_full.card_eq hz_s₁
            hz₁_not_s₁ hw.sum_eq_zero hw.sum_smul_eq_zero hw_out_ins₁
          rw [← hsz_ins] at hvol
          have hwz₁_abs : 0 < |w z₁| := abs_pos.mpr ((hpos z₁).mpr hz₁_pos).ne'
          have hrhs : 0 < |w z| * normalizedSimplexVolume A s₁ :=
            mul_pos (abs_pos.mpr (Function.mem_support.mp (hw_supp.symm ▸ hzZ)))
              hs₁_full.normalizedSimplexVolume_pos
          have hvol_pos : 0 < normalizedSimplexVolume A (Z.erase z ∪ η) := by
            by_contra hle; push Not at hle
            linarith [mul_nonpos_of_nonneg_of_nonpos hwz₁_abs.le hle]
          have hcard : (Z.erase z ∪ η).card = Fintype.card ι + 1 := by
            rw [hsz_ins,
              Finset.card_insert_of_notMem fun hm ↦ hz₁_not_s₁ (Finset.mem_of_mem_erase hm),
              Finset.card_erase_of_mem hz_s₁]
            have hc := hs₁_full.card_eq; omega
          exact isFullSimplex_iff_card_and_normalizedSimplexVolume_pos.mpr ⟨hcard, hvol_pos⟩
      have hsz_eval_tk : ∀ x, liftedHyperplaneEval A (lineHeight ω₀ ω₁ tk) (Z.erase z ∪ η) x =
          liftedHyperplaneEval A (lineHeight ω₀ ω₁ tk) s₁ x := by
        obtain ⟨f₁, hf₁⟩ := exists_affineMap_apply_eq (lineHeight ω₀ ω₁ tk) hs₁_full
        have hf₁_eq := eq_liftedHyperplaneEval_of_forall_mem hs₁_full hf₁
        have hf₁_on_sz : ∀ m ∈ Z.erase z ∪ η, f₁ (A m) = lineHeight ω₀ ω₁ tk m := fun m hm ↦ by
          by_cases hmz₁ : m = z₁
          · rw [hmz₁, hf₁_eq, hs₁_eval_z₁_tk]
          · refine hf₁ m (hs₁_eq ▸ ?_)
            exact (Finset.mem_union.mp hm).elim
              (fun hmZ ↦ Finset.mem_union_left η
                (Finset.mem_erase.mpr ⟨hmz₁, Finset.mem_of_mem_erase hmZ⟩))
              (Finset.mem_union_right _)
        exact fun x ↦ by
          rw [← hf₁_eq x, ← eq_liftedHyperplaneEval_of_forall_mem hsz_full hf₁_on_sz x]
      refine ⟨hsz_full, hsz_eval_tk, fun j hj_out ↦ ?_⟩
      have hj_not_s₁ : j ∉ s₁ := fun hjs₁ ↦
        hj_out (hins₁_eq ▸ Finset.mem_insert_of_mem hjs₁)
      have hj_not_sz : j ∉ Z.erase z ∪ η := fun hjsz ↦ hj_out <|
        (Finset.mem_union.mp hjsz).elim
          (fun hm ↦ Finset.mem_union_left η (Finset.mem_of_mem_erase hm))
          (Finset.mem_union_right Z)
      obtain ⟨Z₁, u₁, hZ₁, -, hjZ₁, hu₁_dep, hu₁_supp, hu₁_eval⟩ :=
        exists_fundamentalCircuit hs₁_full hj_not_s₁
      have hZ₁_ne : Z₁ ≠ Z := fun heq ↦ hj_out (Finset.mem_union_left η (heq ▸ hjZ₁))
      have hpos₁_a : 0 < (1 - a) * (∑ k : J, u₁ k * ω₀ k) + a * (∑ k : J, u₁ k * ω₁ k) := by
        rw [← sum_mul_lineHeight, hu₁_eval, sub_pos]
        exact hUa.liftedHyperplaneEval_lt hs₁Ua hj_not_s₁
      have hpos₁_tk := pos_of_affine_ne_zero (convex_Icc a b) ha_mem htk_mem
        (fun t ht ↦ sum_mul_lineHeight u₁ ω₀ ω₁ t ▸ hother Z₁ hZ₁ hZ₁_ne t ht u₁ hu₁_dep
          hu₁_supp.subset) hpos₁_a
      rw [← sum_mul_lineHeight, hu₁_eval, ← hsz_eval_tk (A j)] at hpos₁_tk
      obtain ⟨Z₂, u₂, hZ₂, -, -, hu₂_dep, hu₂_supp, hu₂_eval⟩ :=
        exists_fundamentalCircuit hsz_full hj_not_sz
      have hpos₂_tk : 0 < (1 - tk) * (∑ k : J, u₂ k * ω₀ k) + tk * (∑ k : J, u₂ k * ω₁ k) := by
        rw [← sum_mul_lineHeight, hu₂_eval]; exact hpos₁_tk
      have hZ₂_ne : Z₂ ≠ Z := fun heq ↦ by
        have h0 := hZ_zero_all u₂ hu₂_dep (heq ▸ hu₂_supp.subset)
        rw [sum_mul_lineHeight] at h0; linarith
      have hpos₂_a := pos_of_affine_ne_zero (convex_Icc a b) htk_mem ha_mem
        (fun t ht ↦ sum_mul_lineHeight u₂ ω₀ ω₁ t ▸ hother Z₂ hZ₂ hZ₂_ne t ht u₂ hu₂_dep
          hu₂_supp.subset) hpos₂_tk
      have hpos₂_b := pos_of_affine_ne_zero (convex_Icc a b) htk_mem hb_mem
        (fun t ht ↦ sum_mul_lineHeight u₂ ω₀ ω₁ t ▸ hother Z₂ hZ₂ hZ₂_ne t ht u₂ hu₂_dep
          hu₂_supp.subset) hpos₂_tk
      rw [← sum_mul_lineHeight, hu₂_eval, sub_pos] at hpos₂_a hpos₂_b
      exact ⟨hpos₂_a, hpos₂_b⟩
    refine ⟨hdisj_ηZ, fun z hz_pos ↦ ?_, fun z hz_neg ↦ ?_⟩
    · have hzZ : z ∈ Z := Finset.mem_union_left Zneg hz_pos
      obtain ⟨hsz_full, -, hsz_out⟩ := hsz_core z hzZ
      refine hUa.mem_iff.mpr ⟨hsz_full, fun j hj_not_sz ↦ ?_⟩
      by_cases hjz : j = z
      · subst hjz
        have hins_z : insert j (Z.erase j ∪ η) = Z ∪ η := by
          rw [← Finset.insert_union, Finset.insert_erase hzZ]
        have hwa_z := sum_mul_eq_mul_sub_liftedHyperplaneEval hsz_full hj_not_sz hw.sum_eq_zero
          hw.sum_smul_eq_zero
          (fun k hk ↦ hw_out_Z k fun hkZ ↦ hk (hins_z ▸ Finset.mem_union_left η hkZ))
          (lineHeight ω₀ ω₁ a)
        exact sub_pos.mp (pos_of_mul_pos_right (hwa_z ▸ hwa_pos) ((hpos j).mpr hz_pos).le)
      · exact (hsz_out j fun hj_in ↦ hj_not_sz <| (Finset.mem_union.mp hj_in).elim
          (fun hjZ ↦ Finset.mem_union_left η (Finset.mem_erase.mpr ⟨hjz, hjZ⟩))
          (Finset.mem_union_right _)).1
    · have hzZ : z ∈ Z := Finset.mem_union_right Zpos hz_neg
      obtain ⟨hsz_full, -, hsz_out⟩ := hsz_core z hzZ
      refine hUb.mem_iff.mpr ⟨hsz_full, fun j hj_not_sz ↦ ?_⟩
      by_cases hjz : j = z
      · subst hjz
        have hins_z : insert j (Z.erase j ∪ η) = Z ∪ η := by
          rw [← Finset.insert_union, Finset.insert_erase hzZ]
        have hwb_z := sum_mul_eq_mul_sub_liftedHyperplaneEval hsz_full hj_not_sz hw.sum_eq_zero
          hw.sum_smul_eq_zero
          (fun k hk ↦ hw_out_Z k fun hkZ ↦ hk (hins_z ▸ Finset.mem_union_left η hkZ))
          (lineHeight ω₀ ω₁ b)
        have hwj_neg : w j < 0 := (hneg j).mpr hz_neg
        have hprod_pos : 0 < (-w j) * (lineHeight ω₀ ω₁ b j -
            liftedHyperplaneEval A (lineHeight ω₀ ω₁ b) (Z.erase j ∪ η) (A j)) := by linarith
        exact sub_pos.mp (pos_of_mul_pos_right hprod_pos (neg_pos.mpr hwj_neg).le)
      · exact (hsz_out j fun hj_in ↦ hj_not_sz <| (Finset.mem_union.mp hj_in).elim
          (fun hjZ ↦ Finset.mem_union_left η (Finset.mem_erase.mpr ⟨hjz, hjZ⟩))
          (Finset.mem_union_right _)).2
  have hex_diff : ∃ s₀ ∈ Ua, s₀ ∉ Ub := by
    by_contra hsub; push Not at hsub
    exact hne (eq_of_isTriangulation_of_subset hUa.isTriangulation hUb.isTriangulation hsub)
  rcases hex_diff with ⟨s₀, hs₀Ua, hs₀Ub⟩
  obtain ⟨j₀, hj₀_pos, η₀, -, her₀_sub, hs₀_sd, -⟩ := hdiff_decomp s₀ hs₀Ua hs₀Ub
  have hLa_ne : La.Nonempty :=
    ⟨η₀, mem_flipMaxLink.mpr ⟨j₀, hj₀_pos, mem_maxLink.mpr ⟨s₀, hs₀Ua, her₀_sub, hs₀_sd⟩⟩⟩
  have hsup : SupportsFlip A Ua Zpos Zneg := by
    refine (supportsFlip_iff_maxLink hUa.isTriangulation hZ_ori).mpr ⟨hLa_ne, fun z hz ↦ ?_⟩
    refine Finset.Subset.antisymm (fun η hη ↦ mem_flipMaxLink.mpr ⟨z, hz, hη⟩) fun η hηLa ↦ ?_
    obtain ⟨hdisj_ηZ, hmem_Ua, -⟩ := hlink_facets η hηLa
    exact mem_maxLink.mpr ⟨Z.erase z ∪ η, hmem_Ua z hz, Finset.subset_union_left,
      Finset.union_sdiff_cancel_left (hdisj_ηZ.symm.mono_left (Finset.erase_subset z Z))⟩
  refine ⟨hsup, eq_of_isTriangulation_of_subset (isTriangulation_flipTriangulation hsup)
    hUb.isTriangulation fun s hs_flip ↦ ?_⟩
  rw [flipTriangulation_def, Finset.mem_union] at hs_flip
  rcases hs_flip with hs_sdiff | hs_neg
  · rcases Finset.mem_sdiff.mp hs_sdiff with ⟨hsUa, hs_not_pos⟩
    by_contra hsUb
    obtain ⟨j₁, hj₁_pos, η₁, -, her₁_sub, hs_sd₁, hs_eq₁⟩ := hdiff_decomp s hsUa hsUb
    exact hs_not_pos (hs_eq₁ ▸ mem_join.mpr
      ⟨Z.erase j₁, mem_circuitTriangulation.mpr ⟨j₁, hj₁_pos, rfl⟩, η₁,
        mem_flipMaxLink.mpr ⟨j₁, hj₁_pos, mem_maxLink.mpr ⟨s, hsUa, her₁_sub, hs_sd₁⟩⟩, rfl⟩)
  · rcases mem_join.mp hs_neg with ⟨_, ha_circ, η, hηLa, rfl⟩
    rcases mem_circuitTriangulation.mp ha_circ with ⟨z, hz_neg, rfl⟩
    exact (hlink_facets η hηLa).2.2 z hz_neg

private lemma wall_crossing_step {A : J → (ι → ℝ)} {ω₀ ω₁ : J → ℝ} {a tk b : ℝ}
    (hatk : a < tk) (htkb : tk < b) {Z : {Z : Finset J // IsCircuit A Z}}
    (hZ_zero : circuitLinearForm Z (lineHeight ω₀ ω₁ tk) = 0)
    (hZ_a_ne : circuitLinearForm Z (lineHeight ω₀ ω₁ a) ≠ 0)
    (hZ_b_ne : circuitLinearForm Z (lineHeight ω₀ ω₁ b) ≠ 0)
    (hother : ∀ Z' : {Z : Finset J // IsCircuit A Z}, Z' ≠ Z → ∀ t ∈ Set.Icc a b,
      circuitLinearForm Z' (lineHeight ω₀ ω₁ t) ≠ 0)
    {Ua Ub : Finset (Finset J)}
    (hUa : IsRegularTriangulationWith A (lineHeight ω₀ ω₁ a) Ua)
    (hUb : IsRegularTriangulationWith A (lineHeight ω₀ ω₁ b) Ub) :
    Ua = Ub ∨ AreFlipAdjacent A Ua Ub := by
  by_cases hne : Ua = Ub
  · exact Or.inl hne
  · right
    obtain ⟨Zpos, Zneg, hZ_ori, hZ_union⟩ := Z.2.exists_isOrientedCircuit
    rcases isOrientedCircuit_iff.mp hZ_ori with ⟨-, -, w, hw, hpos, hneg⟩
    have hw_supp : Function.support w = (Z.1 : Set J) := by
      rw [← hZ_union]; ext j
      simp only [Function.mem_support, ne_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe,
        ← hpos, ← hneg]
      exact ⟨fun h ↦ (lt_or_gt_of_ne h).symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
    obtain ⟨c, hc_ne, hcw⟩ :=
      Z.2.exists_ne_zero_eq_smul (circuitDepVec_spec Z).1 (circuitDepVec_spec Z).2.subset hw
        hw_supp.subset
    have hw_eval : ∀ η : J → ℝ, ∑ k : J, w k * η k = c * circuitLinearForm Z η := fun η ↦ by
      rw [hcw]; simp [circuitLinearForm, mul_assoc, ← Finset.mul_sum]
    have hwtk : ∑ k : J, w k * lineHeight ω₀ ω₁ tk k = 0 := by rw [hw_eval, hZ_zero, mul_zero]
    have hwa_ne : ∑ k : J, w k * lineHeight ω₀ ω₁ a k ≠ 0 := by
      rw [hw_eval]; exact mul_ne_zero hc_ne hZ_a_ne
    have hwb_ne : ∑ k : J, w k * lineHeight ω₀ ω₁ b k ≠ 0 := by
      rw [hw_eval]; exact mul_ne_zero hc_ne hZ_b_ne
    have htk_comb : (b - tk) * (∑ k : J, w k * lineHeight ω₀ ω₁ a k) +
        (tk - a) * (∑ k : J, w k * lineHeight ω₀ ω₁ b k) = 0 := by
      have hlin : (b - tk) * ((1 - a) * (∑ k : J, w k * ω₀ k) + a * (∑ k : J, w k * ω₁ k)) +
          (tk - a) * ((1 - b) * (∑ k : J, w k * ω₀ k) + b * (∑ k : J, w k * ω₁ k)) =
            (b - a) * ((1 - tk) * (∑ k : J, w k * ω₀ k) + tk * (∑ k : J, w k * ω₁ k)) := by ring
      rw [← sum_mul_lineHeight, ← sum_mul_lineHeight, ← sum_mul_lineHeight, hwtk, mul_zero] at hlin
      exact hlin
    have hother' : ∀ Z', IsCircuit A Z' → Z' ≠ Z.1 → ∀ t ∈ Set.Icc a b,
        ∀ u, IsAffineDepVec A u → Function.support u ⊆ (Z' : Set J) →
          ∑ k : J, u k * lineHeight ω₀ ω₁ t k ≠ 0 := by
      intro Z' hZ' hZ'_ne t ht u hu hu_supp
      let Zc' : {Z : Finset J // IsCircuit A Z} := ⟨Z', hZ'⟩
      obtain ⟨d, hd_ne, rfl⟩ := hZ'.exists_ne_zero_eq_smul
        (circuitDepVec_spec Zc').1 (circuitDepVec_spec Zc').2.subset hu hu_supp
      have hsc : (∑ k : J, (d • circuitDepVec Zc') k * lineHeight ω₀ ω₁ t k) =
          d * circuitLinearForm Zc' (lineHeight ω₀ ω₁ t) := by
        simp [circuitLinearForm, mul_assoc, ← Finset.mul_sum]
      rw [hsc]
      exact mul_ne_zero hd_ne (hother Zc' (fun heq ↦ hZ'_ne (congrArg Subtype.val heq)) t ht)
    rcases lt_or_gt_of_ne hwa_ne with hwa_neg | hwa_pos
    · have hwb_pos : 0 < ∑ k : J, w k * lineHeight ω₀ ω₁ b k := by
        by_contra hle
        have hwb_neg := lt_of_le_of_ne (not_lt.mp hle) hwb_ne
        linarith [mul_neg_of_pos_of_neg (sub_pos.mpr htkb) hwa_neg,
          mul_neg_of_pos_of_neg (sub_pos.mpr hatk) hwb_neg]
      have hneg_sum : ∀ η : J → ℝ, (∑ k : J, (-w) k * η k) = -∑ k : J, w k * η k := fun η ↦ by
        simp [neg_mul, Finset.sum_neg_distrib]
      obtain ⟨hsup, hflip⟩ := wall_crossing_oriented hatk htkb hZ_ori.symm hw.neg
        (fun j ↦ by simp [hneg j]) (fun j ↦ by simp [hpos j]) (by rw [hneg_sum]; linarith)
        (by rw [hneg_sum, hwtk, neg_zero]) (by rw [hneg_sum]; linarith)
        (by simpa [Finset.union_comm Zneg Zpos, hZ_union] using hother') hUa hUb hne
      exact ⟨Zneg, Zpos, hsup, hflip⟩
    · have hwb_neg : ∑ k : J, w k * lineHeight ω₀ ω₁ b k < 0 := by
        by_contra hge
        have hwb_pos := lt_of_le_of_ne (not_lt.mp hge) hwb_ne.symm
        linarith [mul_pos (sub_pos.mpr htkb) hwa_pos, mul_pos (sub_pos.mpr hatk) hwb_pos]
      obtain ⟨hsup, hflip⟩ := wall_crossing_oriented hatk htkb hZ_ori hw hpos hneg hwa_pos hwtk
        hwb_neg (by simpa [hZ_union] using hother') hUa hUb hne
      exact ⟨Zpos, Zneg, hsup, hflip⟩

private lemma exists_generic_homotopy_endpoints (A : J → (ι → ℝ)) {T₀ T₁ : Finset (Finset J)}
    (hT₀ : IsRegularTriangulation A T₀) (hT₁ : IsRegularTriangulation A T₁) :
    ∃ ω₀' ω₁' : J → ℝ,
      IsRegularTriangulationWith A ω₀' T₀ ∧
      IsRegularTriangulationWith A ω₁' T₁ ∧
      (∀ Z : {Z : Finset J // IsCircuit A Z}, circuitLinearForm Z ω₀' ≠ 0) ∧
      (∀ Z : {Z : Finset J // IsCircuit A Z}, circuitLinearForm Z ω₁' ≠ 0) ∧
      (∀ Z : {Z : Finset J // IsCircuit A Z},
        circuitLinearForm Z ω₁' - circuitLinearForm Z ω₀' ≠ 0) ∧
      (∀ Z₁ Z₂ : {Z : Finset J // IsCircuit A Z}, Z₁ ≠ Z₂ → ∀ t : ℝ,
        circuitLinearForm Z₁ (lineHeight ω₀' ω₁' t) = 0 →
        circuitLinearForm Z₂ (lineHeight ω₀' ω₁' t) = 0 → False) := by
  rcases isRegularTriangulation_iff.mp hT₀ with ⟨ω₀, hω₀⟩
  rcases isRegularTriangulation_iff.mp hT₁ with ⟨ω₁, hω₁⟩
  obtain ⟨ω₁', hω₁'_reg, hω₁'_gen⟩ := exists_mem_open_circuit_generic A
    (isOpen_setOf_isRegularTriangulationWith A T₁) ⟨ω₁, hω₁⟩
  let U₀ : Set (J → ℝ) := {ω | IsRegularTriangulationWith A ω T₀}
  have hU₀_pos : 0 < volume U₀ :=
    (isOpen_setOf_isRegularTriangulationWith A T₀).measure_pos volume ⟨ω₀, hω₀⟩
  let Bad₁ : Set (J → ℝ) :=
    ⋃ Z : {Z : Finset J // IsCircuit A Z}, (LinearMap.ker (circuitLinearForm Z) : Set (J → ℝ))
  let Bad₂ : Set (J → ℝ) :=
    ⋃ Z : {Z : Finset J // IsCircuit A Z},
      ((ω₁' + ·) '' (LinearMap.ker (circuitLinearForm Z) : Set (J → ℝ)))
  let pairForm : {Z : Finset J // IsCircuit A Z} → {Z : Finset J // IsCircuit A Z} →
      ((J → ℝ) →ₗ[ℝ] ℝ) := fun Z₁ Z₂ ↦
    circuitLinearForm Z₂ ω₁' • circuitLinearForm Z₁ -
      circuitLinearForm Z₁ ω₁' • circuitLinearForm Z₂
  let Bad₃ : Set (J → ℝ) :=
    ⋃ p : {p : {Z : Finset J // IsCircuit A Z} × {Z : Finset J // IsCircuit A Z} // p.1 ≠ p.2},
      (LinearMap.ker (pairForm p.1.1 p.1.2) : Set (J → ℝ))
  have hBad₁_null : volume Bad₁ = 0 :=
    measure_iUnion_null fun Z ↦
      Measure.addHaar_submodule volume _ (ker_circuitLinearForm_ne_top Z)
  have hBad₂_null : volume Bad₂ = 0 :=
    measure_iUnion_null fun Z ↦ by
      rw [Set.image_add_left, measure_preimage_add]
      exact Measure.addHaar_submodule volume _ (ker_circuitLinearForm_ne_top Z)
  have hBad₃_null : volume Bad₃ = 0 := by
    refine measure_iUnion_null fun ⟨⟨Z₁, Z₂⟩, hne⟩ ↦
      Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have heq_vec : ∀ j : J,
        circuitLinearForm Z₂ ω₁' * circuitDepVec Z₁ j =
          circuitLinearForm Z₁ ω₁' * circuitDepVec Z₂ j := fun j ↦ by
      have hmem : Pi.single j (1 : ℝ) ∈ LinearMap.ker (pairForm Z₁ Z₂) :=
        htop.symm ▸ Submodule.mem_top
      have h0 : circuitLinearForm Z₂ ω₁' * circuitLinearForm Z₁ (Pi.single j 1) -
          circuitLinearForm Z₁ ω₁' * circuitLinearForm Z₂ (Pi.single j 1) = 0 := hmem
      have hs₁ : circuitLinearForm Z₁ (Pi.single j 1) = circuitDepVec Z₁ j := by
        simp [circuitLinearForm, Pi.single_apply]
      have hs₂ : circuitLinearForm Z₂ (Pi.single j 1) = circuitDepVec Z₂ j := by
        simp [circuitLinearForm, Pi.single_apply]
      rw [hs₁, hs₂] at h0; linarith
    let c : ℝ := circuitLinearForm Z₁ ω₁' / circuitLinearForm Z₂ ω₁'
    have hc_ne : c ≠ 0 := div_ne_zero (hω₁'_gen Z₁) (hω₁'_gen Z₂)
    have hw_smul : circuitDepVec Z₁ = c • circuitDepVec Z₂ := by
      ext j; simp only [Pi.smul_apply, smul_eq_mul, c]
      have h2_ne := hω₁'_gen Z₂; have hj := heq_vec j; field_simp [h2_ne]; linarith
    have hsupp_eq : (Z₁.1 : Set J) = (Z₂.1 : Set J) := by
      rw [← (circuitDepVec_spec Z₁).2, ← (circuitDepVec_spec Z₂).2, hw_smul]
      ext j; simp [Function.mem_support, hc_ne]
    exact hne (Subtype.ext (Finset.coe_inj.mp hsupp_eq))
  have hBad_null : volume (Bad₁ ∪ Bad₂ ∪ Bad₃) = 0 :=
    measure_union_null (measure_union_null hBad₁_null hBad₂_null) hBad₃_null
  have hex₀ : ∃ ω₀' ∈ U₀, ω₀' ∉ Bad₁ ∪ Bad₂ ∪ Bad₃ := by
    by_contra hall; push Not at hall; exact hU₀_pos.ne' (measure_mono_null hall hBad_null)
  rcases hex₀ with ⟨ω₀', hω₀'_reg, hω₀'_good⟩
  refine ⟨ω₀', ω₁', hω₀'_reg, hω₁'_reg,
    fun Z h0 ↦ hω₀'_good (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨Z, h0⟩))), hω₁'_gen,
    fun Z hsub ↦ hω₀'_good (Or.inl (Or.inr (Set.mem_iUnion.mpr
      ⟨Z, ⟨ω₀' - ω₁', show circuitLinearForm Z (ω₀' - ω₁') = 0 by rw [map_sub]; linarith,
        add_sub_cancel ω₁' ω₀'⟩⟩))),
    fun Z₁ Z₂ hne t ht₁ ht₂ ↦ ?_⟩
  have ht_ne_one : 1 - t ≠ 0 := fun h1t ↦ by
    have ht1 : t = 1 := by linarith
    rw [ht1, lineHeight, sub_self, zero_smul, zero_add, one_smul] at ht₁
    exact hω₁'_gen Z₁ ht₁
  have hlin₁ : (1 - t) * circuitLinearForm Z₁ ω₀' + t * circuitLinearForm Z₁ ω₁' = 0 := by
    simpa [lineHeight] using ht₁
  have hlin₂ : (1 - t) * circuitLinearForm Z₂ ω₀' + t * circuitLinearForm Z₂ ω₁' = 0 := by
    simpa [lineHeight] using ht₂
  have hdet : (1 - t) * (circuitLinearForm Z₂ ω₁' * circuitLinearForm Z₁ ω₀' -
      circuitLinearForm Z₁ ω₁' * circuitLinearForm Z₂ ω₀') = 0 := by
    linear_combination circuitLinearForm Z₂ ω₁' * hlin₁ - circuitLinearForm Z₁ ω₁' * hlin₂
  have hker : ω₀' ∈ LinearMap.ker (pairForm Z₁ Z₂) := by
    change circuitLinearForm Z₂ ω₁' * circuitLinearForm Z₁ ω₀' -
      circuitLinearForm Z₁ ω₁' * circuitLinearForm Z₂ ω₀' = 0
    exact (mul_eq_zero.mp hdet).resolve_left ht_ne_one
  exact hω₀'_good (Or.inr (Set.mem_iUnion.mpr ⟨⟨(Z₁, Z₂), hne⟩, hker⟩))

/-- **Flip-Connectedness of Regular Triangulations**: between any two regular triangulations `T₀`
and `T₁` of a full-dimensional finite point configuration `A`, there exists a walk of bistellar
flips through regular triangulations in `regularFlipGraph A`. -/
theorem reachable_regularFlipGraph {A : J → (ι → ℝ)} (hA : IsFullDim A)
    (T₀ T₁ : {T : Finset (Finset J) // IsRegularTriangulation A T}) :
    (regularFlipGraph A).Reachable T₀ T₁ := by
  classical
  obtain ⟨ω₀', ω₁', hω₀', hω₁', hgen₀, hgen₁, hslope_ne, hdistinct⟩ :=
    exists_generic_homotopy_endpoints A T₀.2 T₁.2
  let root : {Z : Finset J // IsCircuit A Z} → ℝ := fun Z ↦
    -circuitLinearForm Z ω₀' / (circuitLinearForm Z ω₁' - circuitLinearForm Z ω₀')
  have hzero_iff_root : ∀ (Z : {Z : Finset J // IsCircuit A Z}) (t : ℝ),
      circuitLinearForm Z (lineHeight ω₀' ω₁' t) = 0 ↔ t = root Z := by
    intro Z t
    have hsl := hslope_ne Z
    have hexp : circuitLinearForm Z (lineHeight ω₀' ω₁' t) =
        circuitLinearForm Z ω₀' + t * (circuitLinearForm Z ω₁' - circuitLinearForm Z ω₀') := by
      simp only [lineHeight, map_add, map_smul, smul_eq_mul]; ring
    rw [hexp]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · dsimp only [root]; rw [eq_div_iff hsl]; linarith
    · rintro rfl; dsimp only [root]; field_simp [hsl]; ring
  let Crit : Finset ℝ := (Finset.univ.image root).filter fun t ↦ 0 < t ∧ t < 1
  have hmem_Crit_iff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∈ Crit ↔ ∃ Z : {Z : Finset J // IsCircuit A Z},
        circuitLinearForm Z (lineHeight ω₀' ω₁' t) = 0 := by
    intro t ht
    simp only [Crit, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨Z, rfl⟩, -⟩; exact ⟨Z, (hzero_iff_root Z (root Z)).mpr rfl⟩
    · rintro ⟨Z, h0⟩
      have ht_eq := (hzero_iff_root Z t).mp h0
      have ht_ne0 : t ≠ 0 := fun h ↦ by
        rw [h, lineHeight, sub_zero, one_smul, zero_smul, add_zero] at h0; exact hgen₀ Z h0
      have ht_ne1 : t ≠ 1 := fun h ↦ by
        rw [h, lineHeight, sub_self, zero_smul, zero_add, one_smul] at h0; exact hgen₁ Z h0
      exact ⟨⟨Z, ht_eq.symm⟩, lt_of_le_of_ne ht.1 ht_ne0.symm, lt_of_le_of_ne ht.2 ht_ne1⟩
  have hω0_eq : lineHeight ω₀' ω₁' 0 = ω₀' := by simp [lineHeight]
  have hω1_eq : lineHeight ω₀' ω₁' 1 = ω₁' := by simp [lineHeight]
  have hU1 : IsRegularTriangulationWith A (lineHeight ω₀' ω₁' 1) T₁.1 := hω1_eq.symm ▸ hω₁'
  suffices hstep : ∀ (n : ℕ) (a : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → a ∉ Crit →
      ∀ (Ua : Finset (Finset J)) (hUa : IsRegularTriangulationWith A (lineHeight ω₀' ω₁' a) Ua),
      (Crit.filter (a < ·)).card = n →
      (regularFlipGraph A).Reachable ⟨Ua, hUa.isRegularTriangulation⟩ T₁ by
    have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0_not : (0 : ℝ) ∉ Crit := fun hm ↦ (lt_irrefl (0 : ℝ)) (Finset.mem_filter.mp hm).2.1
    simpa using hstep _ 0 h0_Icc h0_not T₀.1 (hω0_eq.symm ▸ hω₀') rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha_Icc ha_not Ua hUa hcard
    rcases (Crit.filter (a < ·)).eq_empty_or_nonempty with hemp | hne_crit
    · have hfree : ∀ t ∈ Set.Icc a 1, ∀ Z, IsCircuit A Z → ∀ w, IsAffineDepVec A w →
          Function.support w ⊆ (Z : Set J) → ∑ k : J, w k * lineHeight ω₀' ω₁' t k ≠ 0 := by
        intro t ht
        refine circuit_generic_of_circuitLinearForm_ne_zero fun Z h0 ↦ ?_
        have ht_Crit : t ∈ Crit := (hmem_Crit_iff t ⟨ha_Icc.1.trans ht.1, ht.2⟩).mpr ⟨Z, h0⟩
        rcases eq_or_lt_of_le ht.1 with rfl | hat
        · exact ha_not ht_Crit
        · exact Finset.notMem_empty t (hemp ▸ Finset.mem_filter.mpr ⟨ht_Crit, hat⟩)
      have hUa_at_1 : IsRegularTriangulationWith A (lineHeight ω₀' ω₁' 1) Ua :=
        isRegularTriangulationWith_of_convex_circuit_free (convex_Icc a 1)
          ⟨le_rfl, ha_Icc.2⟩ ⟨ha_Icc.2, le_rfl⟩ hfree hUa
      have hsub_eq : (⟨Ua, hUa.isRegularTriangulation⟩ :
          {T : Finset (Finset J) // IsRegularTriangulation A T}) = T₁ :=
        Subtype.ext (hUa_at_1.unique hU1)
      rw [hsub_eq]
    · let tk : ℝ := (Crit.filter (a < ·)).min' hne_crit
      have htk_mem_f := Finset.min'_mem (Crit.filter (a < ·)) hne_crit
      rcases Finset.mem_filter.mp htk_mem_f with ⟨htk_Crit, hatk⟩
      have htk_lt1 : tk < 1 := (Finset.mem_filter.mp htk_Crit).2.2
      have htk_Icc : tk ∈ Set.Icc (0 : ℝ) 1 := ⟨(ha_Icc.1.trans_lt hatk).le, htk_lt1.le⟩
      obtain ⟨Zcrit, hZcrit_zero⟩ := (hmem_Crit_iff tk htk_Icc).mp htk_Crit
      let Cnext : Finset ℝ := Crit.filter (tk < ·)
      let b : ℝ := if hCn : Cnext.Nonempty then (tk + Cnext.min' hCn) / 2 else 1
      have htkb_and_b : tk < b ∧ b ≤ 1 ∧ (∀ t ∈ Crit, a ≤ t → t ≤ b → t = tk) := by
        by_cases hCn : Cnext.Nonempty
        · have hm_mem := Finset.min'_mem Cnext hCn
          rcases Finset.mem_filter.mp hm_mem with ⟨hm_Crit, htk_lt_m⟩
          have hm_lt1 : Cnext.min' hCn < 1 := (Finset.mem_filter.mp hm_Crit).2.2
          have hb_eq : b = (tk + Cnext.min' hCn) / 2 := dite_eq_left hCn
          refine ⟨by linarith, by linarith, fun t ht_Crit hat htb ↦ ?_⟩
          have hat_lt : a < t := lt_of_le_of_ne hat fun heq ↦ ha_not (heq ▸ ht_Crit)
          refine le_antisymm ?_ (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht_Crit, hat_lt⟩))
          by_contra hlt_tk
          have hm_le := Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht_Crit, not_le.mp hlt_tk⟩)
          linarith
        · have hb_eq : b = 1 := dite_eq_right hCn
          refine ⟨hb_eq ▸ htk_lt1, hb_eq.le, fun t ht_Crit hat _ ↦ ?_⟩
          have hat_lt : a < t := lt_of_le_of_ne hat fun heq ↦ ha_not (heq ▸ ht_Crit)
          refine le_antisymm ?_ (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht_Crit, hat_lt⟩))
          by_contra hlt_tk
          exact hCn ⟨t, Finset.mem_filter.mpr ⟨ht_Crit, not_le.mp hlt_tk⟩⟩
      rcases htkb_and_b with ⟨htkb, hb_le1, honly_tk⟩
      have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨(htk_Icc.1.trans_lt htkb).le, hb_le1⟩
      have hb_not : b ∉ Crit := fun hb_Crit ↦
        htkb.ne (honly_tk b hb_Crit (hatk.trans htkb).le le_rfl).symm
      have hb_gen : ∀ Z : {Z : Finset J // IsCircuit A Z},
          circuitLinearForm Z (lineHeight ω₀' ω₁' b) ≠ 0 := fun Z h0 ↦
        hb_not ((hmem_Crit_iff b hb_Icc).mpr ⟨Z, h0⟩)
      obtain ⟨Ub, hUb⟩ :=
        hA.exists_isRegularTriangulationWith (circuit_generic_of_circuitLinearForm_ne_zero hb_gen)
      have ha_gen : ∀ Z : {Z : Finset J // IsCircuit A Z},
          circuitLinearForm Z (lineHeight ω₀' ω₁' a) ≠ 0 := fun Z h0 ↦
        ha_not ((hmem_Crit_iff a ha_Icc).mpr ⟨Z, h0⟩)
      have hother_ab : ∀ Z' : {Z : Finset J // IsCircuit A Z}, Z' ≠ Zcrit → ∀ t ∈ Set.Icc a b,
          circuitLinearForm Z' (lineHeight ω₀' ω₁' t) ≠ 0 := by
        intro Z' hZ'_ne t ht h0
        have ht_Crit : t ∈ Crit :=
          (hmem_Crit_iff t ⟨ha_Icc.1.trans ht.1, ht.2.trans hb_le1⟩).mpr ⟨Z', h0⟩
        exact hdistinct Z' Zcrit hZ'_ne tk (honly_tk t ht_Crit ht.1 ht.2 ▸ h0) hZcrit_zero
      have hstep_ab : (regularFlipGraph A).Reachable
          ⟨Ua, hUa.isRegularTriangulation⟩ ⟨Ub, hUb.isRegularTriangulation⟩ := by
        rcases wall_crossing_step hatk htkb hZcrit_zero (ha_gen Zcrit) (hb_gen Zcrit)
          hother_ab hUa hUb with rfl | hadj
        · exact Reachable.refl _
        · exact Adj.reachable hadj
      have hssub : Crit.filter (b < ·) ⊂ Crit.filter (a < ·) :=
        Finset.ssubset_iff_of_subset
          (fun t ht ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
            (hatk.trans htkb).trans (Finset.mem_filter.mp ht).2⟩) |>.mpr
          ⟨tk, htk_mem_f, by simp [not_lt.mpr htkb.le]⟩
      exact hstep_ab.trans
        (ih _ (hcard ▸ Finset.card_lt_card hssub) b hb_Icc hb_not Ub hUb rfl)

/-- **Connectedness of `regularFlipGraph A`**: for any full-dimensional finite point configuration
`A`, the bistellar flip graph of regular triangulations is connected (and nonempty). -/
theorem connected_regularFlipGraph {A : J → (ι → ℝ)} (hA : IsFullDim A) :
    (regularFlipGraph A).Connected := by
  obtain ⟨T₀, hT₀⟩ := hA.exists_isRegularTriangulation
  exact (regularFlipGraph A).connected_iff_exists_forall_reachable.mpr
    ⟨⟨T₀, hT₀⟩, fun T₁ ↦ reachable_regularFlipGraph hA ⟨T₀, hT₀⟩ T₁⟩

/-- Any two regular triangulations of a full-dimensional finite point configuration `A` are
reachable from one another in `flipGraph A`. -/
theorem reachable_flipGraph_of_isRegularTriangulation {A : J → (ι → ℝ)} (hA : IsFullDim A)
    {T₀ T₁ : Finset (Finset J)} (hT₀ : IsRegularTriangulation A T₀)
    (hT₁ : IsRegularTriangulation A T₁) :
    (flipGraph A).Reachable ⟨T₀, hT₀.isTriangulation⟩ ⟨T₁, hT₁.isTriangulation⟩ :=
  (reachable_regularFlipGraph hA ⟨T₀, hT₀⟩ ⟨T₁, hT₁⟩).map (regularFlipGraphEmbedding A).toHom

end FlipConnected

/-! ### 5. Concrete Unit-Square Witness for `regularFlipGraph` -/

section UnitSquareRegularFlip

/-- The diagonal and anti-diagonal regular triangulations of `unitSquareConfig` are adjacent in
`regularFlipGraph unitSquareConfig`. -/
theorem regularFlipGraph_adj_unitSquareTriangDiag_unitSquareTriangAntiDiag :
    (regularFlipGraph unitSquareConfig).Adj
      ⟨unitSquareTriangDiag, isRegularTriangulation_unitSquareTriangDiag⟩
      ⟨unitSquareTriangAntiDiag, isRegularTriangulation_unitSquareTriangAntiDiag⟩ :=
  flipGraph_adj_unitSquareTriangDiag_unitSquareTriangAntiDiag

/-- `regularFlipGraph unitSquareConfig` is connected. -/
theorem connected_regularFlipGraph_unitSquareConfig :
    (regularFlipGraph unitSquareConfig).Connected :=
  connected_regularFlipGraph isFullDim_unitSquareConfig

end UnitSquareRegularFlip

end PaperLib.PointConfiguration
