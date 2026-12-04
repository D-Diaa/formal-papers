module

public import PaperLib.Geometry.StrebelDessinModuli.MetricRibbon.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Instances.RealVectorSpace

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Trivalent Dimension Formulas, Moduli Cones, Compact Slices, and Witnesses

Trivalent edge/vertex count formulas, Deligne–Mumford stability bounds, moduli cone and compact
perimeter-slice geometry, and explicit six-dart trivalent `[Nontrivial]` witnesses on
`PaperLib.RibbonGraph`:

1. **Trivalent dimension count and stability**: for connected ribbon graphs of genus `g` with `F`
   faces and minimum vertex degree at least `3`, `3 V ≤ 2 E` forces `0 < 2g - 2 + F`,
   `V ≤ 4g - 4 + 2F`, and `E ≤ 6g - 6 + 3F`, with a full `List.TFAE` characterizing `IsTrivalent`.
2. **Moduli cone geometry and compact perimeter slices**: `metricCone` is nonempty, open, and
   convex in `M.Edge → ℝ` (of dimension `6g - 6 + 3F = (6g - 6 + 2F) + F` in the connected
   trivalent case), and every `nonnegPerimeterSlice M p` is convex, closed, and compact.
3. **Explicit six-dart trivalent and separation witnesses**: `thetaRibbon` (`g = 0, V = 2, E = 3,
   F = 3`) and `torusThetaRibbon` (`g = 1, V = 2, E = 3, F = 1`) on `Fin 6`, together with
   `planarBouquet` and `disconnectedPair` on `Fin 4`, give domain-authentic `[Nontrivial]`
   positive and negative witnesses for `IsTrivalent`, `HasMinVertexDegreeThree`, and `IsMetric`.

## Main declarations

* `PaperLib.RibbonGraph.IsConnected.two_mul_genus_sub_two_add_faceCount_pos`,
  `PaperLib.RibbonGraph.IsConnected.isTrivalent_tfae`,
  `PaperLib.RibbonGraph.finrank_edgeWeight_of_isTrivalent`: stability and trivalent dimension count.
* `PaperLib.RibbonGraph.nonnegPerimeterSlice`, `PaperLib.RibbonGraph.isOpen_metricCone`,
  `PaperLib.RibbonGraph.convex_metricCone`, `PaperLib.RibbonGraph.isCompact_nonnegPerimeterSlice`:
  open metric cone and compact convex perimeter slices.
* `PaperLib.RibbonGraph.thetaRibbon`, `PaperLib.RibbonGraph.torusThetaRibbon`: explicit trivalent
  ribbon graphs of genus `0` and `1` on `Fin 6`.
-/

public section

universe u

namespace PaperLib.RibbonGraph
open TauCeti

/-! ### Trivalent dimension count, stability bound, and moduli cell polytope -/

section TrivalentDimension

variable {M : RibbonGraph.{u}}

/-- If every vertex of `M` has degree at least `3`, then `3 * M.vertexCount ≤ 2 * M.edgeCount`. -/
theorem three_mul_vertexCount_le_two_mul_edgeCount
    (h3 : M.HasMinVertexDegreeThree) : 3 * M.vertexCount ≤ 2 * M.edgeCount := by
  calc
    3 * M.vertexCount = ∑ _ : M.Vertex, 3 := by
      rw [Finset.sum_const, Finset.card_univ, ← M.vertexCount_def, smul_eq_mul, mul_comm]
    _ ≤ ∑ v : M.Vertex, M.vertexDegree v :=
      Finset.sum_le_sum fun v _ ↦ (M.hasMinVertexDegreeThree_iff.mp h3) v
    _ = 2 * M.edgeCount := M.sum_vertexDegree_eq_two_mul_edgeCount

/-- Under `M.HasMinVertexDegreeThree`, `M` is trivalent if and only if
`3 * M.vertexCount = 2 * M.edgeCount`. -/
theorem isTrivalent_iff_three_mul_vertexCount_eq_two_mul_edgeCount
    (h3 : M.HasMinVertexDegreeThree) : M.IsTrivalent ↔ 3 * M.vertexCount = 2 * M.edgeCount := by
  have hconst : ∑ _ : M.Vertex, 3 = 3 * M.vertexCount := by
    rw [Finset.sum_const, Finset.card_univ, ← M.vertexCount_def, smul_eq_mul, mul_comm]
  rw [M.isTrivalent_iff, ← M.sum_vertexDegree_eq_two_mul_edgeCount, ← hconst]
  exact ⟨fun h ↦ Finset.sum_congr rfl fun v _ ↦ (h v).symm,
    fun hsum v ↦ ((Finset.sum_eq_sum_iff_of_le
      fun u _ ↦ (M.hasMinVertexDegreeThree_iff.mp h3) u).mp hsum v (Finset.mem_univ v)).symm⟩

/-- Every trivalent ribbon graph satisfies `3 * M.vertexCount = 2 * M.edgeCount`. -/
theorem IsTrivalent.three_mul_vertexCount_eq_two_mul_edgeCount (hM : M.IsTrivalent) :
    3 * M.vertexCount = 2 * M.edgeCount :=
  (isTrivalent_iff_three_mul_vertexCount_eq_two_mul_edgeCount hM.hasMinVertexDegreeThree).mp hM

/-- Every connected ribbon graph has at least one vertex. -/
theorem IsConnected.vertexCount_pos (hconn : M.IsConnected) : 0 < M.vertexCount := by
  obtain ⟨d⟩ := (M.isConnected_iff.mp hconn).1
  rw [M.vertexCount_def]
  exact Fintype.card_pos_iff.mpr ⟨M.vertexOf d⟩

/-- Every connected ribbon graph has at least one edge. -/
theorem IsConnected.edgeCount_pos (hconn : M.IsConnected) : 0 < M.edgeCount := by
  obtain ⟨d⟩ := (M.isConnected_iff.mp hconn).1
  rw [M.edgeCount_def]
  exact Fintype.card_pos_iff.mpr ⟨M.edgeOf d⟩

/-- Every connected ribbon graph has at least one face. -/
theorem IsConnected.faceCount_pos (hconn : M.IsConnected) : 0 < M.faceCount := by
  obtain ⟨d⟩ := (M.isConnected_iff.mp hconn).1
  rw [M.faceCount_def]
  exact Fintype.card_pos_iff.mpr ⟨M.faceOf d⟩

/-- **Stability inequality.** Every connected ribbon graph `M` of minimum vertex degree at least
`3` satisfies `0 < 2 * (M.genus : ℤ) - 2 + (M.faceCount : ℤ)` (equivalently `2 - 2g - F < 0`,
matching Deligne–Mumford stability of the punctured surface). -/
theorem IsConnected.two_mul_genus_sub_two_add_faceCount_pos
    (hconn : M.IsConnected) (h3 : M.HasMinVertexDegreeThree) :
    0 < 2 * (M.genus : ℤ) - 2 + (M.faceCount : ℤ) := by
  have hVpos := hconn.vertexCount_pos
  have h3V := three_mul_vertexCount_le_two_mul_edgeCount h3
  have hχ := hconn.two_sub_two_mul_genus
  rw [M.eulerChar_def] at hχ
  omega

/-- No connected ribbon graph with minimum vertex degree at least `3` has `(genus, faceCount) =
(0, 1)`. -/
theorem IsConnected.not_genus_zero_and_faceCount_one_of_hasMinVertexDegreeThree
    (hconn : M.IsConnected) (h3 : M.HasMinVertexDegreeThree) :
    ¬ (M.genus = 0 ∧ M.faceCount = 1) := by
  rintro ⟨hg, hF⟩
  have hstab := hconn.two_mul_genus_sub_two_add_faceCount_pos h3
  omega

/-- No connected ribbon graph with minimum vertex degree at least `3` has `(genus, faceCount) =
(0, 2)`. -/
theorem IsConnected.not_genus_zero_and_faceCount_two_of_hasMinVertexDegreeThree
    (hconn : M.IsConnected) (h3 : M.HasMinVertexDegreeThree) :
    ¬ (M.genus = 0 ∧ M.faceCount = 2) := by
  rintro ⟨hg, hF⟩
  have hstab := hconn.two_mul_genus_sub_two_add_faceCount_pos h3
  omega

/-- No connected ribbon graph has `faceCount = 0` (in particular `(genus, faceCount) = (1, 0)` is
impossible). -/
theorem IsConnected.not_genus_one_and_faceCount_zero (hconn : M.IsConnected) :
    ¬ (M.genus = 1 ∧ M.faceCount = 0) := by
  rintro ⟨_, hF⟩
  have hpos := hconn.faceCount_pos
  omega

/-- Sharp vertex-count upper bound for a connected ribbon graph of genus `g` with `F` faces and
minimum vertex degree at least `3`: `V ≤ 4g - 4 + 2F`. -/
theorem IsConnected.vertexCount_le_of_hasMinVertexDegreeThree
    (hconn : M.IsConnected) (h3 : M.HasMinVertexDegreeThree) :
    (M.vertexCount : ℤ) ≤ 4 * (M.genus : ℤ) - 4 + 2 * (M.faceCount : ℤ) := by
  have h3V := three_mul_vertexCount_le_two_mul_edgeCount h3
  have hχ := hconn.two_sub_two_mul_genus
  rw [M.eulerChar_def] at hχ
  omega

/-- Sharp edge-count upper bound for a connected ribbon graph of genus `g` with `F` faces and
minimum vertex degree at least `3`: `E ≤ 6g - 6 + 3F`. -/
theorem IsConnected.edgeCount_le_of_hasMinVertexDegreeThree
    (hconn : M.IsConnected) (h3 : M.HasMinVertexDegreeThree) :
    (M.edgeCount : ℤ) ≤ 6 * (M.genus : ℤ) - 6 + 3 * (M.faceCount : ℤ) := by
  have h3V := three_mul_vertexCount_le_two_mul_edgeCount h3
  have hχ := hconn.two_sub_two_mul_genus
  rw [M.eulerChar_def] at hχ
  omega

/-- Under connectedness and `HasMinVertexDegreeThree`, `M` is trivalent iff `E = 6g - 6 + 3F`. -/
theorem IsConnected.isTrivalent_iff_edgeCount_eq
    (hconn : M.IsConnected) (h3 : M.HasMinVertexDegreeThree) :
    M.IsTrivalent ↔ (M.edgeCount : ℤ) = 6 * (M.genus : ℤ) - 6 + 3 * (M.faceCount : ℤ) := by
  rw [isTrivalent_iff_three_mul_vertexCount_eq_two_mul_edgeCount h3]
  have hχ := hconn.two_sub_two_mul_genus
  rw [M.eulerChar_def] at hχ
  omega

/-- Under connectedness and `HasMinVertexDegreeThree`, `M` is trivalent iff `V = 4g - 4 + 2F`. -/
theorem IsConnected.isTrivalent_iff_vertexCount_eq
    (hconn : M.IsConnected) (h3 : M.HasMinVertexDegreeThree) :
    M.IsTrivalent ↔ (M.vertexCount : ℤ) = 4 * (M.genus : ℤ) - 4 + 2 * (M.faceCount : ℤ) := by
  rw [isTrivalent_iff_three_mul_vertexCount_eq_two_mul_edgeCount h3]
  have hχ := hconn.two_sub_two_mul_genus
  rw [M.eulerChar_def] at hχ
  omega

/-- **Trivalent dimension characterization (`List.TFAE`).** For a connected ribbon graph `M` of
genus `g` with `F` faces and minimum vertex degree at least `3`, the following are equivalent:
1. `M.IsTrivalent`;
2. `3 * M.vertexCount = 2 * M.edgeCount`;
3. `(M.edgeCount : ℤ) = 6 * (M.genus : ℤ) - 6 + 3 * (M.faceCount : ℤ)`;
4. `(M.vertexCount : ℤ) = 4 * (M.genus : ℤ) - 4 + 2 * (M.faceCount : ℤ)`. -/
theorem IsConnected.isTrivalent_tfae
    (hconn : M.IsConnected) (h3 : M.HasMinVertexDegreeThree) :
    [M.IsTrivalent,
      3 * M.vertexCount = 2 * M.edgeCount,
      (M.edgeCount : ℤ) = 6 * (M.genus : ℤ) - 6 + 3 * (M.faceCount : ℤ),
      (M.vertexCount : ℤ) = 4 * (M.genus : ℤ) - 4 + 2 * (M.faceCount : ℤ)].TFAE := by
  tfae_have 1 ↔ 2 := isTrivalent_iff_three_mul_vertexCount_eq_two_mul_edgeCount h3
  tfae_have 1 ↔ 3 := hconn.isTrivalent_iff_edgeCount_eq h3
  tfae_have 1 ↔ 4 := hconn.isTrivalent_iff_vertexCount_eq h3
  tfae_finish

/-- Every connected trivalent ribbon graph of genus `g` with `F` faces has `E = 6g - 6 + 3F`
edges. -/
theorem IsConnected.edgeCount_eq_of_isTrivalent
    (hconn : M.IsConnected) (htriv : M.IsTrivalent) :
    (M.edgeCount : ℤ) = 6 * (M.genus : ℤ) - 6 + 3 * (M.faceCount : ℤ) :=
  (hconn.isTrivalent_iff_edgeCount_eq htriv.hasMinVertexDegreeThree).mp htriv

/-- Every connected trivalent ribbon graph of genus `g` with `F` faces has `V = 4g - 4 + 2F`
vertices. -/
theorem IsConnected.vertexCount_eq_of_isTrivalent
    (hconn : M.IsConnected) (htriv : M.IsTrivalent) :
    (M.vertexCount : ℤ) = 4 * (M.genus : ℤ) - 4 + 2 * (M.faceCount : ℤ) :=
  (hconn.isTrivalent_iff_vertexCount_eq htriv.hasMinVertexDegreeThree).mp htriv

end TrivalentDimension

/-! ### Metric cone geometry, edge-weight space dimension, and compact perimeter slices -/

section ModuliConeAndSlices

variable (M : RibbonGraph.{u})

/-- The constant-`1` function belongs to the open metric cone `M.metricCone`. -/
theorem const_one_mem_metricCone : (fun _ : M.Edge ↦ (1 : ℝ)) ∈ M.metricCone :=
  (M.mem_metricCone_iff _).mpr ((M.isMetric_iff _).mpr fun _ ↦ zero_lt_one)

/-- The open metric cone `M.metricCone` is always nonempty. -/
theorem metricCone_nonempty : M.metricCone.Nonempty :=
  ⟨fun _ ↦ (1 : ℝ), M.const_one_mem_metricCone⟩

/-- The metric cone `M.metricCone` is an open subset of `M.Edge → ℝ`. -/
theorem isOpen_metricCone : IsOpen M.metricCone := by
  have heq : M.metricCone = Set.univ.pi (fun _ : M.Edge ↦ Set.Ioi (0 : ℝ)) := by ext ℓ; simp
  rw [heq]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- The metric cone `M.metricCone` is a convex subset of `M.Edge → ℝ`. -/
theorem convex_metricCone : Convex ℝ M.metricCone := by
  have heq : M.metricCone = Set.univ.pi (fun _ : M.Edge ↦ Set.Ioi (0 : ℝ)) := by ext ℓ; simp
  rw [heq]
  exact convex_pi fun _ _ ↦ convex_Ioi (0 : ℝ)

/-- The real vector space `M.Edge → ℝ` has `Module.finrank` equal to `M.edgeCount`. -/
theorem finrank_edgeWeight : Module.finrank ℝ (M.Edge → ℝ) = M.edgeCount := by
  rw [Module.finrank_fintype_fun_eq_card ℝ, M.edgeCount_def]

/-- For a connected trivalent ribbon graph of genus `g` with `F` faces, the edge-weight space
`M.Edge → ℝ` has real dimension `6g - 6 + 3F`. -/
theorem finrank_edgeWeight_of_isTrivalent {M : RibbonGraph.{u}}
    (hconn : M.IsConnected) (htriv : M.IsTrivalent) :
    (Module.finrank ℝ (M.Edge → ℝ) : ℤ) = 6 * (M.genus : ℤ) - 6 + 3 * (M.faceCount : ℤ) := by
  rw [M.finrank_edgeWeight, hconn.edgeCount_eq_of_isTrivalent htriv]

/-- Decomposition of the trivalent edge-space dimension into the real Teichmüller dimension
`6g - 6 + 2F` of `ℳ_{g, F}` plus the `F` Strebel face-perimeter parameters. -/
theorem finrank_edgeWeight_eq_moduli_add_faceCount_of_isTrivalent {M : RibbonGraph.{u}}
    (hconn : M.IsConnected) (htriv : M.IsTrivalent) :
    (Module.finrank ℝ (M.Edge → ℝ) : ℤ) =
      (6 * (M.genus : ℤ) - 6 + 2 * (M.faceCount : ℤ)) + (M.faceCount : ℤ) := by
  have h := finrank_edgeWeight_of_isTrivalent hconn htriv
  omega

/-- The closed nonnegative perimeter slice `{w : M.Edge → ℝ | (∀ e, 0 ≤ w e) ∧ Π_M w = p}` of edge
weights with prescribed face perimeters `p : M.Face → ℝ`. -/
def nonnegPerimeterSlice (p : M.Face → ℝ) : Set (M.Edge → ℝ) :=
  {w | (∀ e : M.Edge, 0 ≤ w e) ∧ M.facePerimeterLinearMap w = p}

/-- Definitional characterization of `RibbonGraph.nonnegPerimeterSlice`. -/
theorem nonnegPerimeterSlice_def (p : M.Face → ℝ) :
    M.nonnegPerimeterSlice p = {w | (∀ e : M.Edge, 0 ≤ w e) ∧ M.facePerimeterLinearMap w = p} :=
  (rfl)

/-- Membership characterization for `RibbonGraph.nonnegPerimeterSlice`. -/
@[simp, grind =]
theorem mem_nonnegPerimeterSlice_iff (p : M.Face → ℝ) (w : M.Edge → ℝ) :
    w ∈ M.nonnegPerimeterSlice p ↔ (∀ e : M.Edge, 0 ≤ w e) ∧ M.facePerimeterLinearMap w = p :=
  Iff.rfl

/-- Continuity of the linear face perimeter operator `M.facePerimeterLinearMap`. -/
theorem continuous_facePerimeterLinearMap : Continuous M.facePerimeterLinearMap := by
  rw [continuous_pi_iff]
  intro f
  have hf : (fun w : M.Edge → ℝ ↦ M.facePerimeterLinearMap w f) =
      fun w ↦ ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), w (M.edgeOf d) :=
    funext fun w ↦ by rw [M.facePerimeterLinearMap_apply w f]; simp only [M.dartWeight_def]
  rw [hf]
  exact continuous_finsetSum _ fun d _ ↦ continuous_apply (M.edgeOf d)

/-- Every nonnegative perimeter slice `M.nonnegPerimeterSlice p` is convex in `M.Edge → ℝ`. -/
theorem convex_nonnegPerimeterSlice (p : M.Face → ℝ) : Convex ℝ (M.nonnegPerimeterSlice p) := by
  have heq : M.nonnegPerimeterSlice p =
      Set.univ.pi (fun _ : M.Edge ↦ Set.Ici (0 : ℝ)) ∩ M.facePerimeterLinearMap ⁻¹' {p} := by
    ext w
    simp only [mem_nonnegPerimeterSlice_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Ici, forall_const, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact (convex_pi fun _ _ ↦ convex_Ici (0 : ℝ)).inter
    ((convex_singleton p).linear_preimage M.facePerimeterLinearMap)

/-- Every nonnegative perimeter slice `M.nonnegPerimeterSlice p` is closed in `M.Edge → ℝ`. -/
theorem isClosed_nonnegPerimeterSlice (p : M.Face → ℝ) : IsClosed (M.nonnegPerimeterSlice p) := by
  have horth : IsClosed {w : M.Edge → ℝ | ∀ e : M.Edge, 0 ≤ w e} := by
    have heq : {w : M.Edge → ℝ | ∀ e : M.Edge, 0 ≤ w e} =
        ⋂ e : M.Edge, {w : M.Edge → ℝ | 0 ≤ w e} := by ext w; simp
    rw [heq]
    exact isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)
  exact horth.inter (isClosed_eq M.continuous_facePerimeterLinearMap continuous_const)

/-- Every nonnegative edge weight `w ∈ M.nonnegPerimeterSlice p` is bounded coordinatewise by
`(1 / 2) * ∑ f, p f`. -/
theorem le_half_sum_of_mem_nonnegPerimeterSlice {p : M.Face → ℝ} {w : M.Edge → ℝ}
    (hw : w ∈ M.nonnegPerimeterSlice p) (e : M.Edge) :
    w e ≤ (1 / 2 : ℝ) * ∑ f : M.Face, p f := by
  obtain ⟨hnonneg, hper⟩ := hw
  have hle : w e ≤ M.totalLength w := by
    rw [totalLength_def]
    exact Finset.single_le_sum (fun e' _ ↦ hnonneg e') (Finset.mem_univ e)
  have hsum : ∑ f : M.Face, p f = 2 * M.totalLength w := by
    rw [← hper]
    exact M.sum_facePerimeterLinearMap w
  linarith

/-- Every nonnegative perimeter slice `M.nonnegPerimeterSlice p` is compact in `M.Edge → ℝ`. -/
theorem isCompact_nonnegPerimeterSlice (p : M.Face → ℝ) :
    IsCompact (M.nonnegPerimeterSlice p) := by
  let B : ℝ := max 0 ((1 / 2 : ℝ) * ∑ f : M.Face, p f)
  have hbox : IsCompact {w : M.Edge → ℝ | ∀ e : M.Edge, w e ∈ Set.Icc 0 B} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (M.isClosed_nonnegPerimeterSlice p) fun w hw e ↦ ?_
  exact ⟨hw.1 e, (M.le_half_sum_of_mem_nonnegPerimeterSlice hw e).trans (le_max_right _ _)⟩

end ModuliConeAndSlices

/-! ### Explicit six-dart trivalent witnesses and `[Nontrivial]` separation -/

private theorem isPretransitive_of_fin_orbit {n : ℕ} [NeZero n] {H : Subgroup (Equiv.Perm (Fin n))}
    (horb : ∀ z : Fin n, ∃ g : Equiv.Perm (Fin n), g ∈ H ∧ g 0 = z) :
    MulAction.IsPretransitive H (Fin n) :=
  ⟨fun x y ↦ by
    obtain ⟨gx, hgx, rfl⟩ := horb x
    obtain ⟨gy, hgy, rfl⟩ := horb y
    exact ⟨⟨gy * gx⁻¹, mul_mem hgy (inv_mem hgx)⟩, by
      change (gy * gx⁻¹) (gx 0) = gy 0
      simp⟩⟩

private theorem vertexDegree_vertexOf_eq_card_sameCycle (M : RibbonGraph.{u}) (d : M.D) :
    M.vertexDegree (M.vertexOf d) =
      @Fintype.card {x : M.D // M.rot.SameCycle x d}
        (Subtype.fintype fun x ↦ M.rot.SameCycle x d) := by
  rw [M.vertexDegree_def, ← Fintype.card_subtype]
  exact @Fintype.card_congr _ _ _ (Subtype.fintype fun x ↦ M.rot.SameCycle x d)
    (Equiv.subtypeEquivRight fun x ↦ M.vertexOf_eq_vertexOf_iff (d := x) (d' := d))

/-- The planar trivalent theta ribbon graph on `Fin 6`, with two degree-three vertices `{0, 1, 2}`
and `{3, 4, 5}` (`rot = (0 1 2)(3 4 5)`), three parallel edges `(0 5)(1 4)(2 3)`, three bigon
faces (`F = 3`), and genus `0` (`E = 3 = 6 * 0 - 6 + 3 * 3`). -/
@[expose] def thetaRibbon : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 3 4 * Equiv.swap 4 5)
  edgeRev := Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

/-- `thetaRibbon` has `6` darts. -/
@[simp]
theorem card_D_thetaRibbon : Fintype.card thetaRibbon.D = 6 := Fintype.card_fin 6

/-- `thetaRibbon` has `2` vertices. -/
@[simp]
theorem vertexCount_thetaRibbon : thetaRibbon.vertexCount = 2 := by
  rw [thetaRibbon.vertexCount_def]; decide

/-- `thetaRibbon` has `3` edges. -/
@[simp]
theorem edgeCount_thetaRibbon : thetaRibbon.edgeCount = 3 := by
  rw [thetaRibbon.edgeCount_def]; decide

/-- `thetaRibbon` has `3` faces. -/
@[simp]
theorem faceCount_thetaRibbon : thetaRibbon.faceCount = 3 := by
  rw [thetaRibbon.faceCount_def]; decide

/-- `thetaRibbon` has Euler characteristic `2`. -/
@[simp]
theorem eulerChar_thetaRibbon : thetaRibbon.eulerChar = 2 := by
  rw [thetaRibbon.eulerChar_def, vertexCount_thetaRibbon, edgeCount_thetaRibbon,
    faceCount_thetaRibbon]; rfl

/-- `thetaRibbon` has genus `0`. -/
@[simp]
theorem genus_thetaRibbon : thetaRibbon.genus = 0 := by
  rw [thetaRibbon.genus_def, eulerChar_thetaRibbon]; rfl

/-- `thetaRibbon` is connected. -/
@[simp]
theorem isConnected_thetaRibbon : thetaRibbon.IsConnected := by
  rw [thetaRibbon.isConnected_iff]
  refine ⟨⟨(0 : Fin 6)⟩, isPretransitive_of_fin_orbit fun z ↦ ?_⟩
  let H : Subgroup (Equiv.Perm (Fin 6)) := thetaRibbon.monodromyGroup
  let ρ : Equiv.Perm (Fin 6) := thetaRibbon.rot
  let α : Equiv.Perm (Fin 6) := thetaRibbon.edgeRev
  have hrot : ρ ∈ H := thetaRibbon.rot_mem_monodromyGroup
  have hrev : α ∈ H := thetaRibbon.edgeRev_mem_monodromyGroup
  fin_cases z
  · exact ⟨1, one_mem H, rfl⟩
  · exact ⟨ρ, hrot, by decide⟩
  · exact ⟨ρ ^ 2, pow_mem hrot 2, by decide⟩
  · exact ⟨α * ρ ^ 2, mul_mem hrev (pow_mem hrot 2), by decide⟩
  · exact ⟨α * ρ, mul_mem hrev hrot, by decide⟩
  · exact ⟨α, hrev, by decide⟩

/-- `thetaRibbon` is planar (`IsConnected` of genus `0`). -/
@[simp]
theorem isPlanar_thetaRibbon : thetaRibbon.IsPlanar :=
  thetaRibbon.isPlanar_iff.mpr ⟨isConnected_thetaRibbon, genus_thetaRibbon⟩

/-- `thetaRibbon` is trivalent (`∀ v, vertexDegree v = 3`). -/
theorem isTrivalent_thetaRibbon : thetaRibbon.IsTrivalent := by
  rw [thetaRibbon.isTrivalent_iff]
  intro v
  obtain ⟨d, rfl⟩ := thetaRibbon.vertexOf_surjective v
  rw [vertexDegree_vertexOf_eq_card_sameCycle]
  let ρ : Equiv.Perm (Fin 6) := thetaRibbon.rot
  have hdec : ∀ a : Fin 6, @Fintype.card {x : Fin 6 // ρ.SameCycle x a}
      (Subtype.fintype fun x ↦ ρ.SameCycle x a) = 3 := by decide
  exact hdec d

/-- The genus-one trivalent theta ribbon graph (hexagonal torus map) on `Fin 6`, with two
degree-three vertices `{0, 1, 2}` and `{3, 4, 5}`, three cyclic edges `(0 3)(1 4)(2 5)`, a single
hexagonal face (`F = 1`), and genus `1` (`E = 3 = 6 * 1 - 6 + 3 * 1`). -/
@[expose] def torusThetaRibbon : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 3 4 * Equiv.swap 4 5)
  edgeRev := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

/-- `torusThetaRibbon` has `6` darts. -/
@[simp]
theorem card_D_torusThetaRibbon : Fintype.card torusThetaRibbon.D = 6 := Fintype.card_fin 6

/-- `torusThetaRibbon` has `2` vertices. -/
@[simp]
theorem vertexCount_torusThetaRibbon : torusThetaRibbon.vertexCount = 2 := by
  rw [torusThetaRibbon.vertexCount_def]; decide

/-- `torusThetaRibbon` has `3` edges. -/
@[simp]
theorem edgeCount_torusThetaRibbon : torusThetaRibbon.edgeCount = 3 := by
  rw [torusThetaRibbon.edgeCount_def]; decide

/-- `torusThetaRibbon` has `1` face. -/
@[simp]
theorem faceCount_torusThetaRibbon : torusThetaRibbon.faceCount = 1 := by
  rw [torusThetaRibbon.faceCount_def]; decide

/-- `torusThetaRibbon` has Euler characteristic `0`. -/
@[simp]
theorem eulerChar_torusThetaRibbon : torusThetaRibbon.eulerChar = 0 := by
  rw [torusThetaRibbon.eulerChar_def, vertexCount_torusThetaRibbon, edgeCount_torusThetaRibbon,
    faceCount_torusThetaRibbon]; rfl

/-- `torusThetaRibbon` has genus `1`. -/
@[simp]
theorem genus_torusThetaRibbon : torusThetaRibbon.genus = 1 := by
  rw [torusThetaRibbon.genus_def, eulerChar_torusThetaRibbon]; rfl

/-- `torusThetaRibbon` is connected. -/
@[simp]
theorem isConnected_torusThetaRibbon : torusThetaRibbon.IsConnected := by
  rw [torusThetaRibbon.isConnected_iff]
  refine ⟨⟨(0 : Fin 6)⟩, isPretransitive_of_fin_orbit fun z ↦ ?_⟩
  let H : Subgroup (Equiv.Perm (Fin 6)) := torusThetaRibbon.monodromyGroup
  let ρ : Equiv.Perm (Fin 6) := torusThetaRibbon.rot
  let α : Equiv.Perm (Fin 6) := torusThetaRibbon.edgeRev
  have hrot : ρ ∈ H := torusThetaRibbon.rot_mem_monodromyGroup
  have hrev : α ∈ H := torusThetaRibbon.edgeRev_mem_monodromyGroup
  fin_cases z
  · exact ⟨1, one_mem H, rfl⟩
  · exact ⟨ρ, hrot, by decide⟩
  · exact ⟨ρ ^ 2, pow_mem hrot 2, by decide⟩
  · exact ⟨α, hrev, by decide⟩
  · exact ⟨α * ρ, mul_mem hrev hrot, by decide⟩
  · exact ⟨α * ρ ^ 2, mul_mem hrev (pow_mem hrot 2), by decide⟩

/-- `torusThetaRibbon` is not planar (`genus = 1`). -/
theorem not_isPlanar_torusThetaRibbon : ¬ torusThetaRibbon.IsPlanar := by
  rw [torusThetaRibbon.isPlanar_iff, genus_torusThetaRibbon]
  exact fun h ↦ one_ne_zero h.2

/-- `torusThetaRibbon` is trivalent (`∀ v, vertexDegree v = 3`). -/
theorem isTrivalent_torusThetaRibbon : torusThetaRibbon.IsTrivalent := by
  rw [torusThetaRibbon.isTrivalent_iff]
  intro v
  obtain ⟨d, rfl⟩ := torusThetaRibbon.vertexOf_surjective v
  rw [vertexDegree_vertexOf_eq_card_sameCycle]
  let ρ : Equiv.Perm (Fin 6) := torusThetaRibbon.rot
  have hdec : ∀ a : Fin 6, @Fintype.card {x : Fin 6 // ρ.SameCycle x a}
      (Subtype.fintype fun x ↦ ρ.SameCycle x a) = 3 := by decide
  exact hdec d

/-- `planarBouquet` has a single vertex of degree `4`, so it has minimum vertex degree at least
`3`. -/
theorem hasMinVertexDegreeThree_planarBouquet : planarBouquet.HasMinVertexDegreeThree := by
  rw [planarBouquet.hasMinVertexDegreeThree_iff]
  intro v
  obtain ⟨d, rfl⟩ := planarBouquet.vertexOf_surjective v
  rw [vertexDegree_vertexOf_eq_card_sameCycle]
  let ρ : Equiv.Perm (Fin 4) := planarBouquet.rot
  have hdec : ∀ a : Fin 4, 3 ≤ @Fintype.card {x : Fin 4 // ρ.SameCycle x a}
      (Subtype.fintype fun x ↦ ρ.SameCycle x a) := by decide
  exact hdec d

/-- `planarBouquet` is not trivalent (`3 * 1 ≠ 2 * 2`). -/
theorem not_isTrivalent_planarBouquet : ¬ planarBouquet.IsTrivalent := by
  intro h
  have h3 := h.three_mul_vertexCount_eq_two_mul_edgeCount
  rw [vertexCount_planarBouquet, edgeCount_planarBouquet] at h3
  omega

/-- `disconnectedPair` has `4` degree-one vertices and `2` edges, so it does not have minimum
vertex degree at least `3`. -/
theorem not_hasMinVertexDegreeThree_disconnectedPair :
    ¬ disconnectedPair.HasMinVertexDegreeThree := by
  intro h
  have hle := three_mul_vertexCount_le_two_mul_edgeCount h
  rw [vertexCount_disconnectedPair, edgeCount_disconnectedPair] at hle
  omega

/-- Non-vacuity and strict separation of `IsTrivalent` inside `HasMinVertexDegreeThree` on
connected ribbon graphs with `[Nontrivial M.Edge]`. -/
theorem exists_nontrivial_isTrivalent_and_not_isTrivalent :
    (∃ M : RibbonGraph.{0}, Nontrivial M.Edge ∧ M.IsConnected ∧ M.IsTrivalent) ∧
      (∃ M : RibbonGraph.{0}, Nontrivial M.Edge ∧ M.IsConnected ∧
        M.HasMinVertexDegreeThree ∧ ¬ M.IsTrivalent) :=
  ⟨⟨thetaRibbon,
      Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← thetaRibbon.edgeCount_def, edgeCount_thetaRibbon]; decide),
      isConnected_thetaRibbon, isTrivalent_thetaRibbon⟩,
    ⟨planarBouquet,
      Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← planarBouquet.edgeCount_def, edgeCount_planarBouquet]; decide),
      isConnected_planarBouquet, hasMinVertexDegreeThree_planarBouquet,
      not_isTrivalent_planarBouquet⟩⟩

/-- Non-vacuity and non-tautology of `HasMinVertexDegreeThree` on ribbon graphs with
`[Nontrivial M.Edge]`. -/
theorem exists_nontrivial_hasMinVertexDegreeThree_and_not :
    (∃ M : RibbonGraph.{0}, Nontrivial M.Edge ∧ M.HasMinVertexDegreeThree) ∧
      (∃ M : RibbonGraph.{0}, Nontrivial M.Edge ∧ ¬ M.HasMinVertexDegreeThree) :=
  ⟨⟨thetaRibbon,
      Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← thetaRibbon.edgeCount_def, edgeCount_thetaRibbon]; decide),
      isTrivalent_thetaRibbon.hasMinVertexDegreeThree⟩,
    ⟨disconnectedPair,
      Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← disconnectedPair.edgeCount_def, edgeCount_disconnectedPair]; decide),
      not_hasMinVertexDegreeThree_disconnectedPair⟩⟩

/-- Non-vacuity and separation of planarity inside connected trivalent ribbon graphs with
`[Nontrivial M.Edge]`: `thetaRibbon` (`g = 0, F = 3, E = 3`) is planar and trivalent, whereas
`torusThetaRibbon` (`g = 1, F = 1, E = 3`) is connected, trivalent, and nonplanar. -/
theorem exists_nontrivial_isTrivalent_isPlanar_and_not_isPlanar :
    (∃ M : RibbonGraph.{0}, Nontrivial M.Edge ∧ M.IsTrivalent ∧ M.IsPlanar) ∧
      (∃ M : RibbonGraph.{0}, Nontrivial M.Edge ∧ M.IsConnected ∧
        M.IsTrivalent ∧ ¬ M.IsPlanar) :=
  ⟨⟨thetaRibbon,
      Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← thetaRibbon.edgeCount_def, edgeCount_thetaRibbon]; decide),
      isTrivalent_thetaRibbon, isPlanar_thetaRibbon⟩,
    ⟨torusThetaRibbon,
      Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← torusThetaRibbon.edgeCount_def, edgeCount_torusThetaRibbon]; decide),
      isConnected_torusThetaRibbon, isTrivalent_torusThetaRibbon,
      not_isPlanar_torusThetaRibbon⟩⟩

/-- Non-vacuity and non-tautology of `IsMetric` on `[Nontrivial thetaRibbon.Edge]`. -/
theorem exists_nontrivial_isMetric_and_not_isMetric :
    Nontrivial thetaRibbon.Edge ∧
      (∃ ℓ : thetaRibbon.Edge → ℝ, thetaRibbon.IsMetric ℓ) ∧
      (∃ w : thetaRibbon.Edge → ℝ, ¬ thetaRibbon.IsMetric w) := by
  have hnt : Nontrivial thetaRibbon.Edge :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [← thetaRibbon.edgeCount_def, edgeCount_thetaRibbon]; decide)
  refine ⟨hnt,
    ⟨fun _ ↦ 1, (thetaRibbon.mem_metricCone_iff _).mp thetaRibbon.const_one_mem_metricCone⟩,
    ⟨0, fun h0 ↦ ?_⟩⟩
  exact lt_irrefl (0 : ℝ) (((thetaRibbon.isMetric_iff 0).mp h0) (thetaRibbon.edgeOf (0 : Fin 6)))

end PaperLib.RibbonGraph
