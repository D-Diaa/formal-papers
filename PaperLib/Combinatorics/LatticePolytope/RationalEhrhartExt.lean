module

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.Combinatorics.LatticePolytope.RationalSimplexEhrhart
public import PaperLib.Combinatorics.LatticePolytope.RationalTriangulation

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Positivity

/-!
# General Rational Ehrhart Theory and Ehrhart–Macdonald Reciprocity

This module proves the general Rational Ehrhart Theorem and Ehrhart–Macdonald reciprocity for
every nonempty rational polytope $P \subseteq \mathbb{R}^\iota$ (`[Finite ι]` / `[Fintype ι]`),
extending `PaperLib.Combinatorics.LatticePolytope.RationalSimplexEhrhart` via the half-open
and dual-open simplicial partitions of
`PaperLib.Combinatorics.LatticePolytope.RationalTriangulation`:

- **Rational Ehrhart constituent polynomials and integer evaluation**:
  `LatticePolytope.ehrConstituents` and `LatticePolytope.ehrQuasiPoly` define the canonical
  period-`polytopeDenominator P` quasi-polynomial via inclusion-exclusion over a half-open
  simplicial partition of $P$.
- **General Rational Ehrhart Theorem**:
  `LatticePolytope.ehrCount_eq_ehrQuasiPoly`, `LatticePolytope.isQuasiPolynomialOfPeriod_ehrCount`,
  `LatticePolytope.isQuasiPolynomial_ehrCount`, `LatticePolytope.exists_rational_ehrQuasiPoly`,
  `LatticePolytope.ehrConstituents_natDegree_le`, and
  `LatticePolytope.ehrConstituents_zero_natDegree_eq`.
- **General Ehrhart–Macdonald Reciprocity**:
  `LatticePolytope.ehrhart_macdonald_reciprocity`,
  `LatticePolytope.ehrhart_macdonald_reciprocity_of_isQuasiPolynomialOfPeriod`, and
  `LatticePolytope.isQuasiPolynomialOfPeriod_openEhrCount`.
- **Integer lattice polytope specializations**:
  `LatticePolytope.exists_ehrhartPoly_of_latticePolytope`,
  `LatticePolytope.ehrhart_macdonald_reciprocity_latticePolytope`, and
  `LatticePolytope.hasEhrhartRationalSeries_of_latticePolytope`.
- **Concrete witnesses**:
  `halfUnitIntervalPolytope` ($[0, 1/2] \subseteq \mathbb{R}^1$ with period-$2$ constituents) and
  `nonUnimodularTriangle` ($\mathrm{conv}\{(0,0),(1,2),(2,1)\} \subseteq \mathbb{R}^2$).
-/

public section

open scoped Pointwise Polynomial BigOperators

namespace LatticePolytope

/-! ### Triangulation data and constituent polynomials -/

section TriangulationConstituents

private noncomputable def ratVertices {ι : Type*} {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) : Finset (ι → ℚ) :=
  hP.exists_finset_ratCast_eq_extremePoints.choose

private lemma ratVertices_spec {ι : Type*} {P : Set (ι → ℝ)} (hP : IsRationalPolytope P) :
    ratCast '' (ratVertices hP : Set (ι → ℚ)) = P.extremePoints ℝ :=
  hP.exists_finset_ratCast_eq_extremePoints.choose_spec

private lemma eq_rationalPolytope_ratVertices {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) : P = rationalPolytope (ratVertices hP) := by
  have := Fintype.ofFinite ι
  rw [rationalPolytope_def, ratVertices_spec hP]
  exact hP.isPolytope.convexHull_extremePoints

private lemma ratVertices_nonempty {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) : (ratVertices hP).Nonempty :=
  rationalPolytope_nonempty_iff.mp ((eq_rationalPolytope_ratVertices hP) ▸ hPne)

private lemma polytopeDenominator_clears_ratVertices {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) {v : ι → ℚ} (hv : v ∈ ratVertices hP) :
    ∃ w : ι → ℤ, (polytopeDenominator P : ℝ) • ratCast v = intCast w := by
  have hmem : ratCast v ∈ P.extremePoints ℝ := (ratVertices_spec hP) ▸ ⟨v, hv, rfl⟩
  rcases (polytopeDenominator_dvd_iff hP).mp dvd_rfl (ratCast v) hmem with ⟨w, hw⟩
  exact ⟨w, hw.symm⟩

private noncomputable def triCover {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) : Finset (Finset (ι → ℚ)) :=
  (exists_halfOpen_rationalSimplex_partition (ratVertices_nonempty hP hPne)).choose

private noncomputable def triVis {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) : Finset (ι → ℚ) → Finset (ι → ℚ) :=
  (exists_halfOpen_rationalSimplex_partition (ratVertices_nonempty hP hPne)).choose_spec.choose

private lemma triCover_nonempty {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) : (triCover hP hPne).Nonempty :=
  (exists_halfOpen_rationalSimplex_partition
    (ratVertices_nonempty hP hPne)).choose_spec.choose_spec.1

private lemma triCover_mem {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) {σ : Finset (ι → ℚ)}
    (hσ : σ ∈ triCover hP hPne) :
    σ ⊆ ratVertices hP ∧ σ.Nonempty ∧
      AffineIndependent ℝ (fun v : ↥σ ↦ ratCast v.1) ∧ σ.card = affineDim P + 1 := by
  have h := (exists_halfOpen_rationalSimplex_partition
    (ratVertices_nonempty hP hPne)).choose_spec.choose_spec.2.1 σ hσ
  rwa [← eq_rationalPolytope_ratVertices hP] at h

private lemma triVis_ssubset {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) {σ : Finset (ι → ℚ)}
    (hσ : σ ∈ triCover hP hPne) : triVis hP hPne σ ⊂ σ :=
  (exists_halfOpen_rationalSimplex_partition
    (ratVertices_nonempty hP hPne)).choose_spec.choose_spec.2.2.1 σ hσ

private lemma triCover_union {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) :
    P = ⋃ σ ∈ triCover hP hPne,
      (rationalPolytope σ \ ⋃ v ∈ triVis hP hPne σ, rationalPolytope (σ.erase v)) := by
  have h := (exists_halfOpen_rationalSimplex_partition
    (ratVertices_nonempty hP hPne)).choose_spec.choose_spec.2.2.2.1
  exact (eq_rationalPolytope_ratVertices hP).trans h

private lemma triCover_disjoint {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) {σ₁ σ₂ : Finset (ι → ℚ)}
    (hσ₁ : σ₁ ∈ triCover hP hPne) (hσ₂ : σ₂ ∈ triCover hP hPne) (hne : σ₁ ≠ σ₂) :
    Disjoint (rationalPolytope σ₁ \ ⋃ v ∈ triVis hP hPne σ₁, rationalPolytope (σ₁.erase v))
      (rationalPolytope σ₂ \ ⋃ v ∈ triVis hP hPne σ₂, rationalPolytope (σ₂.erase v)) :=
  (exists_halfOpen_rationalSimplex_partition
    (ratVertices_nonempty hP hPne)).choose_spec.choose_spec.2.2.2.2.1 σ₁ hσ₁ σ₂ hσ₂ hne

private lemma triCover_interior_union {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) :
    intrinsicInterior ℝ P = ⋃ σ ∈ triCover hP hPne,
      ⋃ J ∈ (triVis hP hPne σ).powerset, intrinsicInterior ℝ (rationalPolytope (σ \ J)) := by
  have h := (exists_halfOpen_rationalSimplex_partition
    (ratVertices_nonempty hP hPne)).choose_spec.choose_spec.2.2.2.2.2.1
  exact (congrArg (intrinsicInterior ℝ) (eq_rationalPolytope_ratVertices hP)).trans h

private lemma triCover_interior_disjoint {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) {σ₁ J₁ σ₂ J₂ : Finset (ι → ℚ)}
    (hσ₁ : σ₁ ∈ triCover hP hPne) (hJ₁ : J₁ ∈ (triVis hP hPne σ₁).powerset)
    (hσ₂ : σ₂ ∈ triCover hP hPne) (hJ₂ : J₂ ∈ (triVis hP hPne σ₂).powerset)
    (hne : (σ₁, J₁) ≠ (σ₂, J₂)) :
    Disjoint (intrinsicInterior ℝ (rationalPolytope (σ₁ \ J₁)))
      (intrinsicInterior ℝ (rationalPolytope (σ₂ \ J₂))) :=
  (exists_halfOpen_rationalSimplex_partition
    (ratVertices_nonempty hP hPne)).choose_spec.choose_spec.2.2.2.2.2.2.1
    σ₁ hσ₁ J₁ hJ₁ σ₂ hσ₂ J₂ hJ₂ hne

private lemma triCover_unique_empty_vis {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) :
    ∃ σ₀ ∈ triCover hP hPne, ∀ σ ∈ triCover hP hPne, triVis hP hPne σ = ∅ ↔ σ = σ₀ :=
  (exists_halfOpen_rationalSimplex_partition
    (ratVertices_nonempty hP hPne)).choose_spec.choose_spec.2.2.2.2.2.2.2

private lemma triFace_nonempty {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) {σ J : Finset (ι → ℚ)}
    (hσ : σ ∈ triCover hP hPne) (hJ : J ∈ (triVis hP hPne σ).powerset) :
    (σ \ J).Nonempty := by
  obtain ⟨v, hvσ, hvE⟩ := Finset.exists_of_ssubset (triVis_ssubset hP hPne hσ)
  exact ⟨v, Finset.mem_sdiff.mpr ⟨hvσ, fun hvJ ↦ hvE (Finset.mem_powerset.mp hJ hvJ)⟩⟩

private lemma triFace_affineIndependent {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) {σ J : Finset (ι → ℚ)}
    (hσ : σ ∈ triCover hP hPne) :
    AffineIndependent ℝ (fun v : ↥(σ \ J) ↦ ratCast v.1) := by
  have hAff := (triCover_mem hP hPne hσ).2.2.1
  let emb : ↥(σ \ J) ↪ ↥σ :=
    ⟨fun v ↦ ⟨v.1, Finset.sdiff_subset v.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥σ → _) h)⟩
  exact hAff.comp_embedding emb

private lemma triFace_clears {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) {σ J : Finset (ι → ℚ)}
    (hσ : σ ∈ triCover hP hPne) (v : ↥(σ \ J)) :
    ∃ w : ι → ℤ, (polytopeDenominator P : ℝ) • ratCast v.1 = intCast w :=
  polytopeDenominator_clears_ratVertices hP
    ((triCover_mem hP hPne hσ).1 (Finset.sdiff_subset v.2))

private noncomputable def ehrSum {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) (r : Fin (polytopeDenominator P)) : ℝ[X] :=
  ∑ σ ∈ triCover hP hPne, ∑ J ∈ (triVis hP hPne σ).powerset,
    (-1 : ℝ) ^ J.card • simplexEhrConstituents (σ \ J) (polytopeDenominator P) r

/-- Period-`polytopeDenominator P` constituent polynomials for any rational polytope
$P \subseteq \mathbb{R}^\iota$, defined via inclusion-exclusion over a half-open simplicial
partition of $P$ (and $0$ when $P$ is empty or not a rational polytope). -/
noncomputable def ehrConstituents {ι : Type*} [Fintype ι] (P : Set (ι → ℝ))
    (r : Fin (polytopeDenominator P)) : ℝ[X] := by
  classical
  exact if h : IsRationalPolytope P ∧ P.Nonempty then ehrSum h.1 h.2 r else 0

private lemma ehrConstituents_eq_ehrSum {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) (r : Fin (polytopeDenominator P)) :
    ehrConstituents P r = ehrSum hP hPne r := by
  dsimp only [ehrConstituents]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hP, hPne⟩)

/-- Canonical integer-extended Ehrhart quasi-polynomial of a polytope $P \subseteq \mathbb{R}^\iota$
for all $t \in \mathbb{Z}$. -/
noncomputable def ehrQuasiPoly {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (t : ℤ) : ℝ :=
  quasiPolyEval (polytopeDenominator_pos P) (ehrConstituents P) t

/-- Definitional unfolding of `LatticePolytope.ehrQuasiPoly`. -/
theorem ehrQuasiPoly_def {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (t : ℤ) :
    ehrQuasiPoly P t = quasiPolyEval (polytopeDenominator_pos P) (ehrConstituents P) t := by rfl

/-- On nonnegative integers $q \in \mathbb{N}$, `ehrQuasiPoly` evaluates the `q % D`-th constituent
of $P$ at `q`. -/
@[simp] theorem ehrQuasiPoly_natCast {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (q : ℕ) :
    ehrQuasiPoly P (q : ℤ) =
      (ehrConstituents P ⟨q % polytopeDenominator P,
        Nat.mod_lt q (polytopeDenominator_pos P)⟩).eval (q : ℝ) := by
  rw [ehrQuasiPoly_def, quasiPolyEval_natCast]

end TriangulationConstituents

/-! ### General Rational Ehrhart Theorem -/

section GeneralRationalEhrhart

private lemma mem_latticeSet_iff_inv_smul {ι : Type*} {A : Set (ι → ℝ)} {q : ℕ} (hq : 0 < q)
    {z : ι → ℤ} :
    z ∈ latticeSet A q ↔ (q : ℝ)⁻¹ • intCast z ∈ A := by
  have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  rw [mem_latticeSet, ← intCast_def, Set.mem_smul_set]
  refine ⟨fun ⟨x, hx, hqx⟩ ↦ ?_, fun hx ↦ ⟨(q : ℝ)⁻¹ • intCast z, hx, ?_⟩⟩
  · have : x = (q : ℝ)⁻¹ • intCast z := by
      rw [← hqx, smul_smul, inv_mul_cancel₀ hq0, one_smul]
    exact this ▸ hx
  · rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]

private lemma mem_openLatticeSet_iff_inv_smul {ι : Type*} {A : Set (ι → ℝ)} {q : ℕ} (hq : 0 < q)
    {z : ι → ℤ} :
    z ∈ openLatticeSet A q ↔ (q : ℝ)⁻¹ • intCast z ∈ intrinsicInterior ℝ A := by
  have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  rw [mem_openLatticeSet, Set.mem_smul_set]
  refine ⟨fun ⟨x, hx, hqx⟩ ↦ ?_, fun hx ↦ ⟨(q : ℝ)⁻¹ • intCast z, hx, ?_⟩⟩
  · have : x = (q : ℝ)⁻¹ • intCast z := by
      rw [← hqx, smul_smul, inv_mul_cancel₀ hq0, one_smul]
    exact this ▸ hx
  · rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]

private lemma halfOpen_simplex_ehrCount_eq {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) {σ : Finset (ι → ℚ)}
    (hσ : σ ∈ triCover hP hPne) {q : ℕ} (hq : 0 < q) :
    (Set.ncard (latticeSet
      (rationalPolytope σ \ ⋃ v ∈ triVis hP hPne σ, rationalPolytope (σ.erase v)) q) : ℝ) =
      ∑ J ∈ (triVis hP hPne σ).powerset,
        (-1 : ℝ) ^ J.card * (ehrCount (rationalPolytope (σ \ J)) q : ℝ) := by
  classical
  let H : Set (ι → ℝ) :=
    rationalPolytope σ \ ⋃ v ∈ triVis hP hPne σ, rationalPolytope (σ.erase v)
  let Lσ : Finset (ι → ℤ) :=
    (finite_latticeSet_of_isBounded (isBounded_rationalPolytope σ) q).toFinset
  let Lv : (ι → ℚ) → Finset (ι → ℤ) := fun v ↦
    Lσ.filter fun z ↦ z ∈ latticeSet (rationalPolytope (σ.erase v)) q
  have hfinH : (latticeSet H q).Finite :=
    (finite_latticeSet_of_isBounded (isBounded_rationalPolytope σ) q).subset fun z hz ↦ by
      rcases (mem_latticeSet_iff_inv_smul hq).mp hz with ⟨hxσ, -⟩
      exact (mem_latticeSet_iff_inv_smul hq).mpr hxσ
  have hH_finset : hfinH.toFinset = Lσ \ (triVis hP hPne σ).biUnion Lv := by
    ext z
    simp only [Set.Finite.mem_toFinset, Finset.mem_sdiff, Finset.mem_biUnion, Lv,
      Finset.mem_filter, Lσ, mem_latticeSet_iff_inv_smul hq, H,
      Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    refine ⟨fun ⟨hxσ, hxnot⟩ ↦ ⟨hxσ, fun v hv _ hzv ↦ hxnot v hv hzv⟩,
      fun ⟨hxσ, hxnot⟩ ↦ ⟨hxσ, fun v hv hzv ↦ hxnot v hv hxσ hzv⟩⟩
  have hsub : (triVis hP hPne σ).biUnion Lv ⊆ Lσ :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
  have hie : ((Lσ \ (triVis hP hPne σ).biUnion Lv).card : ℤ) =
      (Lσ.card : ℤ) - ∑ t : (triVis hP hPne σ).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (t.1.card + 1) * (t.1.inf' (Finset.mem_filter.mp t.2).2 Lv).card := by
    rw [Finset.card_sdiff_of_subset hsub, Int.ofNat_sub (Finset.card_le_card hsub),
      Finset.inclusion_exclusion_card_biUnion]
  have hcard_inf : ∀ J ∈ (triVis hP hPne σ).powerset, ∀ hJne : J.Nonempty,
      (J.inf' hJne Lv).card = ehrCount (rationalPolytope (σ \ J)) q := fun J _ hJne ↦ by
    have hfinJ := finite_latticeSet_of_isBounded (isBounded_rationalPolytope (σ \ J)) q
    have hAff := (triCover_mem hP hPne hσ).2.2.1
    have hset : J.inf' hJne Lv = hfinJ.toFinset := by
      ext z
      rw [Finset.mem_inf', Set.Finite.mem_toFinset, mem_latticeSet_iff_inv_smul hq,
        ← biInter_rationalSimplex_erase hAff, Set.mem_inter_iff, Set.mem_iInter₂]
      refine ⟨fun hall ↦ ?_, fun ⟨hzσ, hzJ⟩ v hvJ ↦ Finset.mem_filter.mpr ?_⟩
      · obtain ⟨v₀, hv₀⟩ := hJne
        have hzσ := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp (hall v₀ hv₀)).1
        exact ⟨(mem_latticeSet_iff_inv_smul hq).mp hzσ, fun v hvJ ↦
          (mem_latticeSet_iff_inv_smul hq).mp (Finset.mem_filter.mp (hall v hvJ)).2⟩
      · exact ⟨(Set.Finite.mem_toFinset _).mpr ((mem_latticeSet_iff_inv_smul hq).mpr hzσ),
          (mem_latticeSet_iff_inv_smul hq).mpr (hzJ v hvJ)⟩
    rw [hset, ehrCount_def, Set.ncard_eq_toFinset_card _ hfinJ]
  have hLσ_card : (Lσ.card : ℝ) = (ehrCount (rationalPolytope (σ \ ∅)) q : ℝ) := by
    rw [Finset.sdiff_empty, ehrCount_def, Set.ncard_eq_toFinset_card _
      (finite_latticeSet_of_isBounded (isBounded_rationalPolytope σ) q)]
  have hsum_inf : (∑ t : (triVis hP hPne σ).powerset.filter (·.Nonempty),
      (-1 : ℝ) ^ (t.1.card + 1) *
        ((t.1.inf' (Finset.mem_filter.mp t.2).2 Lv).card : ℝ)) =
      ∑ J ∈ (triVis hP hPne σ).powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (J.card + 1) * (ehrCount (rationalPolytope (σ \ J)) q : ℝ) := by
    rw [← Finset.sum_coe_sort ((triVis hP hPne σ).powerset.filter (·.Nonempty))
      (fun J ↦ (-1 : ℝ) ^ (J.card + 1) * (ehrCount (rationalPolytope (σ \ J)) q : ℝ))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht := Finset.mem_filter.mp t.2
    rw [hcard_inf t.1 ht.1 ht.2]
  have hieR := congrArg (Int.cast (R := ℝ)) hie
  rw [← hH_finset, ← Set.ncard_eq_toFinset_card _ hfinH] at hieR
  push_cast at hieR
  rw [hieR, hsum_inf, sub_eq_add_neg, ← Finset.sum_neg_distrib, hLσ_card]
  have hsplit : ∑ J ∈ (triVis hP hPne σ).powerset,
      (-1 : ℝ) ^ J.card * (ehrCount (rationalPolytope (σ \ J)) q : ℝ) =
      (ehrCount (rationalPolytope (σ \ ∅)) q : ℝ) +
        ∑ J ∈ (triVis hP hPne σ).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ J.card * (ehrCount (rationalPolytope (σ \ J)) q : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    simp only [Finset.card_empty, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr
      (by ext J; simp [Finset.nonempty_iff_ne_empty, and_comm]) fun _ _ ↦ rfl
  rw [hsplit]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [pow_succ, mul_neg_one, neg_mul, neg_neg]

/-- **General Rational Ehrhart Theorem (Evaluation Identity)**: for every nonempty rational
polytope $P \subseteq \mathbb{R}^\iota$ (`[Fintype ι]`) and every $q \in \mathbb{N}$,
`(ehrCount P q : ℝ) = ehrQuasiPoly P (q : ℤ)`. -/
theorem ehrCount_eq_ehrQuasiPoly {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) (q : ℕ) :
    (ehrCount P q : ℝ) = ehrQuasiPoly P (q : ℤ) := by
  classical
  let D := polytopeDenominator P
  let hD := polytopeDenominator_pos P
  rw [ehrQuasiPoly_natCast, ehrConstituents_eq_ehrSum hP hPne]
  simp only [ehrSum, Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [ehrCount_zero hPne, Nat.cast_one, Nat.cast_zero]
    have hterm : ∀ σ ∈ triCover hP hPne,
        (∑ J ∈ (triVis hP hPne σ).powerset,
          (-1 : ℝ) ^ J.card *
            (simplexEhrConstituents (σ \ J) D ⟨0 % D, Nat.mod_lt 0 hD⟩).eval (0 : ℝ)) =
          if triVis hP hPne σ = ∅ then 1 else 0 := fun σ hσ ↦ by
      have hsimp : ∀ J ∈ (triVis hP hPne σ).powerset,
          (simplexEhrConstituents (σ \ J) D ⟨0 % D, Nat.mod_lt 0 hD⟩).eval (0 : ℝ) = 1 :=
        fun J hJ ↦ by
          have hne := triFace_nonempty hP hPne hσ hJ
          have hev := ehrCount_simplex_eq_eval hne (triFace_affineIndependent hP hPne hσ)
            hD (triFace_clears hP hPne hσ) 0
          rw [ehrCount_zero (rationalPolytope_nonempty_iff.mpr hne), Nat.cast_one,
            Nat.cast_zero] at hev
          exact hev.symm
      calc
        ∑ J ∈ (triVis hP hPne σ).powerset,
            (-1 : ℝ) ^ J.card *
              (simplexEhrConstituents (σ \ J) D ⟨0 % D, Nat.mod_lt 0 hD⟩).eval (0 : ℝ) =
            ∑ J ∈ (triVis hP hPne σ).powerset, (-1 : ℝ) ^ J.card :=
          Finset.sum_congr rfl fun J hJ ↦ by rw [hsimp J hJ, mul_one]
        _ = ∏ _ ∈ triVis hP hPne σ, ((1 : ℝ) + (-1 : ℝ)) := by
          simpa using (Finset.prod_one_add (f := fun _ ↦ (-1 : ℝ)) (triVis hP hPne σ)).symm
        _ = (0 : ℝ) ^ (triVis hP hPne σ).card := by simp
        _ = if triVis hP hPne σ = ∅ then 1 else 0 := by
          split_ifs with hE
          · simp [hE]
          · exact zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hE))
    obtain ⟨σ₀, hσ₀, huniq⟩ := triCover_unique_empty_vis hP hPne
    calc
      (1 : ℝ) = ∑ σ ∈ triCover hP hPne, if σ = σ₀ then (1 : ℝ) else 0 := by
        simp [Finset.sum_ite_eq', hσ₀]
      _ = ∑ σ ∈ triCover hP hPne, if triVis hP hPne σ = ∅ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun σ hσ ↦ by simp only [huniq σ hσ]
      _ = ∑ σ ∈ triCover hP hPne, ∑ J ∈ (triVis hP hPne σ).powerset,
          (-1 : ℝ) ^ J.card *
            (simplexEhrConstituents (σ \ J) D ⟨0 % D, Nat.mod_lt 0 hD⟩).eval (0 : ℝ) :=
        (Finset.sum_congr rfl hterm).symm
  · have hfinP := finite_latticeSet_of_isBounded hP.isBounded q
    let LP := hfinP.toFinset
    let LH : Finset (ι → ℚ) → Finset (ι → ℤ) := fun σ ↦
      LP.filter fun z ↦
        z ∈ latticeSet (rationalPolytope σ \ ⋃ v ∈ triVis hP hPne σ, rationalPolytope (σ.erase v)) q
    have hbiU : (triCover hP hPne).biUnion LH = LP := by
      ext z
      simp only [Finset.mem_biUnion, LH, Finset.mem_filter, Set.Finite.mem_toFinset, LP,
        mem_latticeSet_iff_inv_smul hq]
      refine ⟨fun ⟨_, _, hzP, _⟩ ↦ hzP, fun hzP ↦ ?_⟩
      have hU := triCover_union hP hPne ▸ hzP
      rcases Set.mem_iUnion₂.mp hU with ⟨σ, hσ, hzσ⟩
      exact ⟨σ, hσ, hzP, hzσ⟩
    have hdisj : Set.PairwiseDisjoint (triCover hP hPne : Set (Finset (ι → ℚ))) LH := by
      intro σ₁ hσ₁ σ₂ hσ₂ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      have hz₁' := (mem_latticeSet_iff_inv_smul hq).mp (Finset.mem_filter.mp hz₁).2
      have hz₂' := (mem_latticeSet_iff_inv_smul hq).mp (Finset.mem_filter.mp hz₂).2
      exact (triCover_disjoint hP hPne hσ₁ hσ₂ hne).le_bot ⟨hz₁', hz₂'⟩
    have hcardLH : ∀ σ ∈ triCover hP hPne, (LH σ).card = Set.ncard (latticeSet
        (rationalPolytope σ \ ⋃ v ∈ triVis hP hPne σ, rationalPolytope (σ.erase v)) q) :=
      fun σ hσ ↦ by
        have hfinH : (latticeSet
            (rationalPolytope σ \
              ⋃ v ∈ triVis hP hPne σ, rationalPolytope (σ.erase v)) q).Finite :=
          (finite_latticeSet_of_isBounded (isBounded_rationalPolytope σ) q).subset fun z hz ↦
            (mem_latticeSet_iff_inv_smul hq).mpr ((mem_latticeSet_iff_inv_smul hq).mp hz).1
        have heq : LH σ = hfinH.toFinset := by
          ext z
          simp only [LH, Finset.mem_filter, Set.Finite.mem_toFinset, LP,
            mem_latticeSet_iff_inv_smul hq]
          refine ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨?_, hz⟩⟩
          rw [triCover_union hP hPne]
          exact Set.mem_iUnion₂.mpr ⟨σ, hσ, hz⟩
        rw [heq, Set.ncard_eq_toFinset_card _ hfinH]
    calc
      (ehrCount P q : ℝ) = (LP.card : ℝ) := by
        rw [ehrCount_def, Set.ncard_eq_toFinset_card _ hfinP]
      _ = ∑ σ ∈ triCover hP hPne, ((LH σ).card : ℝ) := by
        rw [← hbiU, Finset.card_biUnion hdisj, Nat.cast_sum]
      _ = ∑ σ ∈ triCover hP hPne, ∑ J ∈ (triVis hP hPne σ).powerset,
          (-1 : ℝ) ^ J.card * (ehrCount (rationalPolytope (σ \ J)) q : ℝ) := by
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        rw [hcardLH σ hσ, halfOpen_simplex_ehrCount_eq hP hPne hσ hq]
      _ = ∑ σ ∈ triCover hP hPne, ∑ J ∈ (triVis hP hPne σ).powerset,
          (-1 : ℝ) ^ J.card *
            (simplexEhrConstituents (σ \ J) D ⟨q % D, Nat.mod_lt q hD⟩).eval (q : ℝ) := by
        refine Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr rfl fun J hJ ↦ ?_
        rw [ehrCount_simplex_eq_eval (triFace_nonempty hP hPne hσ hJ)
          (triFace_affineIndependent hP hPne hσ) hD (triFace_clears hP hPne hσ) q]

/-- **General Rational Ehrhart Theorem (Periodicity)**: for every nonempty rational polytope
$P \subseteq \mathbb{R}^\iota$ (`[Fintype ι]`), `fun q ↦ (ehrCount P q : ℝ)` is a
quasi-polynomial of period `polytopeDenominator P`. -/
theorem isQuasiPolynomialOfPeriod_ehrCount {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) :
    IsQuasiPolynomialOfPeriod ℝ (polytopeDenominator P) (fun q ↦ (ehrCount P q : ℝ)) :=
  (isQuasiPolynomialOfPeriod_def ℝ).mpr ⟨polytopeDenominator_pos P, ehrConstituents P, fun q ↦ by
    simpa [ehrQuasiPoly_natCast] using ehrCount_eq_ehrQuasiPoly hP hPne q⟩

/-- **General Rational Ehrhart Theorem (Quasi-polynomiality)**: for every nonempty rational
polytope $P \subseteq \mathbb{R}^\iota$ (`[Finite ι]`), `fun q ↦ (ehrCount P q : ℝ)` is a
quasi-polynomial. -/
theorem isQuasiPolynomial_ehrCount {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) :
    IsQuasiPolynomial ℝ (fun q ↦ (ehrCount P q : ℝ)) := by
  have := Fintype.ofFinite ι
  exact (isQuasiPolynomialOfPeriod_ehrCount hP hPne).isQuasiPolynomial

/-- **Constituent degree upper bound**: every constituent polynomial `ehrConstituents P r` of a
nonempty rational polytope $P \subseteq \mathbb{R}^\iota$ has degree at most `affineDim P`. -/
theorem ehrConstituents_natDegree_le {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) (r : Fin (polytopeDenominator P)) :
    (ehrConstituents P r).natDegree ≤ affineDim P := by
  rw [ehrConstituents_eq_ehrSum hP hPne]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ hσ ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun J _ ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (simplexEhrConstituents_natDegree_le (σ \ J) (polytopeDenominator P) r).trans ?_
  have hcard : σ.card = affineDim P + 1 := (triCover_mem hP hPne hσ).2.2.2
  have hsdiff : (σ \ J).card ≤ σ.card := Finset.card_le_card Finset.sdiff_subset
  omega

private lemma coeff_comp_linear_preHilbertPoly (d D : ℕ) (hD : (D : ℝ) ≠ 0) (m : ℝ) :
    ((Polynomial.preHilbertPoly ℝ d 0).comp
      (Polynomial.C ((D : ℝ)⁻¹) * (Polynomial.X - Polynomial.C m))).coeff d =
      (d.factorial : ℝ)⁻¹ * ((D : ℝ)⁻¹) ^ d := by
  let L : ℝ[X] := Polynomial.C ((D : ℝ)⁻¹) * (Polynomial.X - Polynomial.C m)
  have hL_deg : L.natDegree = 1 := by
    dsimp only [L]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hD), Polynomial.natDegree_X_sub_C]
  have hL_lead : L.leadingCoeff = (D : ℝ)⁻¹ := by
    dsimp only [L]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_X_sub_C, mul_one]
  have hcomp_deg : ((Polynomial.preHilbertPoly ℝ d 0).comp L).natDegree = d := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_preHilbertPoly ℝ d 0, hL_deg, mul_one]
  conv_lhs => arg 2; rw [← hcomp_deg]
  rw [Polynomial.coeff_natDegree,
    Polynomial.leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero),
    Polynomial.leadingCoeff_preHilbertPoly, Polynomial.natDegree_preHilbertPoly ℝ d 0, hL_lead]

/-- **Exact degree of the `0`-th constituent**: the period-multiple constituent
`ehrConstituents P 0` has degree equal to `affineDim P`. -/
theorem ehrConstituents_zero_natDegree_eq {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) :
    (ehrConstituents P ⟨0, polytopeDenominator_pos P⟩).natDegree = affineDim P := by
  let D := polytopeDenominator P
  let hD := polytopeDenominator_pos P
  let d := affineDim P
  let r₀ : Fin D := ⟨0, hD⟩
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_neR : (D : ℝ) ≠ 0 := hD_posR.ne'
  refine le_antisymm (ehrConstituents_natDegree_le hP hPne r₀) ?_
  rw [ehrConstituents_eq_ehrSum hP hPne]
  have hcoeff_j_ne : ∀ σ ∈ triCover hP hPne, ∀ J ∈ (triVis hP hPne σ).powerset, J ≠ ∅ →
      (simplexEhrConstituents (σ \ J) D r₀).coeff d = 0 := fun σ hσ J hJ hJne ↦ by
    obtain ⟨v, hvJ⟩ := Finset.nonempty_iff_ne_empty.mpr hJne
    have hvσ : v ∈ σ := (triVis_ssubset hP hPne hσ).subset (Finset.mem_powerset.mp hJ hvJ)
    have hlt : (σ \ J).card < σ.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ hvσ)).2 hvJ⟩)
    have hcard : σ.card = d + 1 := (triCover_mem hP hPne hσ).2.2.2
    have hpos : 0 < (σ \ J).card := (triFace_nonempty hP hPne hσ hJ).card_pos
    have hdeg_lt : (simplexEhrConstituents (σ \ J) D r₀).natDegree < d :=
      (simplexEhrConstituents_natDegree_le (σ \ J) D r₀).trans_lt (by omega)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
  have hcoeff_σ : ∀ σ ∈ triCover hP hPne,
      0 < (simplexEhrConstituents σ D r₀).coeff d := fun σ hσ ↦ by
    have hcard : σ.card - 1 = d := by have := (triCover_mem hP hPne hσ).2.2.2; omega
    rw [simplexEhrConstituents_def, hcard, Polynomial.finsetSum_coeff]
    have h0mem : (0 : Option ι → ℤ) ∈ (finite_ratHalfOpenBox σ D).toFinset := by
      rw [Set.Finite.mem_toFinset, mem_ratHalfOpenBox]
      exact ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩, by simp⟩
    have hterm_nonneg : ∀ p ∈ (finite_ratHalfOpenBox σ D).toFinset,
        0 ≤ (if (p none).toNat % D = r₀.val then
          (Polynomial.preHilbertPoly ℝ d 0).comp
            (Polynomial.C ((D : ℝ)⁻¹) * (Polynomial.X - Polynomial.C (((p none).toNat : ℝ))))
          else 0).coeff d := fun p _ ↦ by
      split_ifs
      · rw [coeff_comp_linear_preHilbertPoly d D hD_neR _]
        positivity
      · simp
    have h0pos : 0 < (if ((0 : Option ι → ℤ) none).toNat % D = r₀.val then
        (Polynomial.preHilbertPoly ℝ d 0).comp
          (Polynomial.C ((D : ℝ)⁻¹) *
            (Polynomial.X - Polynomial.C ((((0 : Option ι → ℤ) none).toNat : ℝ))))
        else 0).coeff d := by
      have hmod0 : ((0 : Option ι → ℤ) none).toNat % D = r₀.val := by simp [r₀]
      simp only [hmod0, ↓reduceIte]
      rw [coeff_comp_linear_preHilbertPoly d D hD_neR _]
      positivity
    exact Finset.sum_pos' hterm_nonneg ⟨0, h0mem, h0pos⟩
  have hsum_pos : 0 < (ehrSum hP hPne r₀).coeff d := by
    simp only [ehrSum, Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    refine Finset.sum_pos (fun σ hσ ↦ ?_) (triCover_nonempty hP hPne)
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), Finset.card_empty, pow_zero,
      one_mul, Finset.sdiff_empty]
    have hrest : ∑ J ∈ (triVis hP hPne σ).powerset.erase ∅,
        (-1 : ℝ) ^ J.card * (simplexEhrConstituents (σ \ J) D r₀).coeff d = 0 :=
      Finset.sum_eq_zero fun J hJ ↦ by
        rw [hcoeff_j_ne σ hσ J (Finset.erase_subset _ _ hJ) (Finset.ne_of_mem_erase hJ), mul_zero]
    rw [hrest, add_zero]
    exact hcoeff_σ σ hσ
  exact Polynomial.le_natDegree_of_ne_zero hsum_pos.ne'

/-- **General Rational Ehrhart Theorem (Existential Form)**: every nonempty rational polytope
$P \subseteq \mathbb{R}^\iota$ (`[Finite ι]`) admits a positive period $T$ and constituent
polynomials $C : \mathrm{Fin}\,T \to \mathbb{R}[X]$ of degree at most `affineDim P` (with
$(C_0).\mathrm{natDegree} = \mathrm{affineDim}\,P$) matching `ehrCount P q` for all
$q \in \mathbb{N}$. -/
theorem exists_rational_ehrQuasiPoly {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) :
    ∃ (T : ℕ) (hT : 0 < T) (C : Fin T → ℝ[X]),
      (∀ r : Fin T, (C r).natDegree ≤ affineDim P) ∧
      (C ⟨0, hT⟩).natDegree = affineDim P ∧
      ∀ q : ℕ, (ehrCount P q : ℝ) = (C ⟨q % T, Nat.mod_lt q hT⟩).eval (q : ℝ) := by
  have := Fintype.ofFinite ι
  refine ⟨polytopeDenominator P, polytopeDenominator_pos P, ehrConstituents P,
    ehrConstituents_natDegree_le hP hPne, ehrConstituents_zero_natDegree_eq hP hPne, fun q ↦ ?_⟩
  simpa [ehrQuasiPoly_natCast] using ehrCount_eq_ehrQuasiPoly hP hPne q

end GeneralRationalEhrhart

/-! ### General Ehrhart–Macdonald Reciprocity -/

section EhrhartMacdonaldReciprocity

private lemma neg_natCast_emod_toNat (q : ℕ) {D : ℕ} (hD : 0 < D) :
    (-(q : ℤ) % (D : ℤ)).toNat = (D - q % D) % D := by
  by_cases hr0 : q % D = 0
  · have hdvd : (D : ℤ) ∣ -(q : ℤ) :=
      Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hr0))
    rw [Int.emod_eq_zero_of_dvd hdvd, hr0, Nat.sub_zero, Nat.mod_self]; rfl
  · have hmod_lt : q % D < D := Nat.mod_lt q hD
    have hmod_pos : 0 < q % D := Nat.pos_of_ne_zero hr0
    have hdecomp :
        -(q : ℤ) = ((D - q % D : ℕ) : ℤ) + (-((q / D : ℕ) : ℤ) - 1) * (D : ℤ) := by
      have hqdiv := Nat.div_add_mod q D
      have hle : q % D ≤ D := hmod_lt.le
      zify [hle] at hqdiv ⊢
      linarith
    have heq : -(q : ℤ) % (D : ℤ) = ((D - q % D : ℕ) : ℤ) := by
      rw [hdecomp, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by positivity) (by omega)]
    have hsub_lt : D - q % D < D := by omega
    rw [heq, Int.toNat_natCast, Nat.mod_eq_of_lt hsub_lt]

/-- **General Ehrhart–Macdonald Reciprocity**: for any nonempty rational polytope
$P \subseteq \mathbb{R}^\iota$ (`[Fintype ι]`) and any positive integer $q > 0$,
$$(-1)^{\dim(P)} \mathrm{ehr}^{\mathrm{qp}}_P(-q) = \mathrm{openEhr}_P(q).$$ -/
theorem ehrhart_macdonald_reciprocity {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) {q : ℕ} (hq : 0 < q) :
    (-1 : ℝ) ^ affineDim P * ehrQuasiPoly P (-(q : ℤ)) = (openEhrCount P q : ℝ) := by
  let D := polytopeDenominator P
  let hD := polytopeDenominator_pos P
  let d := affineDim P
  rw [ehrQuasiPoly_def, quasiPolyEval_def, ehrConstituents_eq_ehrSum hP hPne]
  simp only [ehrSum, Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Finset.mul_sum]
  have hLHS : ∑ σ ∈ triCover hP hPne, ∑ J ∈ (triVis hP hPne σ).powerset,
      (-1 : ℝ) ^ d * ((-1 : ℝ) ^ J.card *
        (simplexEhrConstituents (σ \ J) D (intModFin (-(q : ℤ)) hD)).eval
          (((-(q : ℤ) : ℤ) : ℝ))) =
      ∑ σ ∈ triCover hP hPne, ∑ J ∈ (triVis hP hPne σ).powerset,
        (openEhrCount (rationalPolytope (σ \ J)) q : ℝ) := by
    refine Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr rfl fun J hJ ↦ ?_
    have hcard : σ.card = d + 1 := (triCover_mem hP hPne hσ).2.2.2
    have hJ_sub_σ : J ⊆ σ := (Finset.mem_powerset.mp hJ).trans (triVis_ssubset hP hPne hσ).subset
    have hJ_lt : J.card < d + 1 := by
      have := Finset.card_lt_card
        ((Finset.mem_powerset.mp hJ).trans_ssubset (triVis_ssubset hP hPne hσ))
      omega
    have hsdiff_card : (σ \ J).card = σ.card - J.card := Finset.card_sdiff_of_subset hJ_sub_σ
    have hsign : (-1 : ℝ) ^ d * (-1 : ℝ) ^ J.card = (-1 : ℝ) ^ ((σ \ J).card - 1) := by
      rw [← pow_add, show d + J.card = (σ \ J).card - 1 + 2 * J.card by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    rw [← mul_assoc, hsign, ← quasiPolyEval_def]
    exact ehrhart_macdonald_simplex (triFace_nonempty hP hPne hσ hJ)
      (triFace_affineIndependent hP hPne hσ) hD (triFace_clears hP hPne hσ) hq
  have hfinO := finite_openLatticeSet_of_isBounded hP.isBounded q
  let O := hfinO.toFinset
  let Oface : Finset (ι → ℚ) → Finset (ι → ℚ) → Finset (ι → ℤ) := fun σ J ↦
    (finite_openLatticeSet_of_isBounded (isBounded_rationalPolytope (σ \ J)) q).toFinset
  have hbiU : ((triCover hP hPne).biUnion fun σ ↦ (triVis hP hPne σ).powerset.biUnion
      (Oface σ)) = O := by
    ext z
    simp only [Finset.mem_biUnion, Oface, Set.Finite.mem_toFinset, O,
      mem_openLatticeSet_iff_inv_smul hq]
    rw [triCover_interior_union hP hPne]
    simp only [Set.mem_iUnion, exists_prop]
  have hdisj_outer : Set.PairwiseDisjoint (triCover hP hPne : Set (Finset (ι → ℚ)))
      (fun σ ↦ (triVis hP hPne σ).powerset.biUnion (Oface σ)) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases Finset.mem_biUnion.mp hz₁ with ⟨J₁, hJ₁, hz₁'⟩
    rcases Finset.mem_biUnion.mp hz₂ with ⟨J₂, hJ₂, hz₂'⟩
    have hz₁'' := (mem_openLatticeSet_iff_inv_smul hq).mp ((Set.Finite.mem_toFinset _).mp hz₁')
    have hz₂'' := (mem_openLatticeSet_iff_inv_smul hq).mp ((Set.Finite.mem_toFinset _).mp hz₂')
    have hpair_ne : (σ₁, J₁) ≠ (σ₂, J₂) := fun h ↦ hne (congrArg Prod.fst h)
    exact (triCover_interior_disjoint hP hPne hσ₁ hJ₁ hσ₂ hJ₂ hpair_ne).le_bot ⟨hz₁'', hz₂''⟩
  have hdisj_inner : ∀ σ ∈ triCover hP hPne,
      Set.PairwiseDisjoint ((triVis hP hPne σ).powerset : Set (Finset (ι → ℚ))) (Oface σ) := by
    intro σ hσ J₁ hJ₁ J₂ hJ₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    have hz₁'' := (mem_openLatticeSet_iff_inv_smul hq).mp ((Set.Finite.mem_toFinset _).mp hz₁)
    have hz₂'' := (mem_openLatticeSet_iff_inv_smul hq).mp ((Set.Finite.mem_toFinset _).mp hz₂)
    have hpair_ne : (σ, J₁) ≠ (σ, J₂) := fun h ↦ hne (congrArg Prod.snd h)
    exact (triCover_interior_disjoint hP hPne hσ hJ₁ hσ hJ₂ hpair_ne).le_bot ⟨hz₁'', hz₂''⟩
  have hRHS : (openEhrCount P q : ℝ) =
      ∑ σ ∈ triCover hP hPne, ∑ J ∈ (triVis hP hPne σ).powerset,
        (openEhrCount (rationalPolytope (σ \ J)) q : ℝ) := by
    rw [openEhrCount_def, Set.ncard_eq_toFinset_card _ hfinO]
    change (O.card : ℝ) = _
    rw [← hbiU, Finset.card_biUnion hdisj_outer, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [Finset.card_biUnion (hdisj_inner σ hσ), Nat.cast_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [openEhrCount_def, Set.ncard_eq_toFinset_card _
      (finite_openLatticeSet_of_isBounded (isBounded_rationalPolytope (σ \ J)) q)]
  exact hLHS.trans hRHS.symm

private lemma intModFin_mod_dvd (t : ℤ) {a M : ℕ} (ha : 0 < a) (hM : 0 < M) (hdvd : a ∣ M) :
    (intModFin t ha).val = (intModFin t hM).val % a := by
  have ha0 : (a : ℤ) ≠ 0 := (Int.natCast_pos.mpr ha).ne'
  have hM0 : (M : ℤ) ≠ 0 := (Int.natCast_pos.mpr hM).ne'
  have hdvdZ : (a : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
  have hmod_eq : (t % (M : ℤ)) % (a : ℤ) = t % (a : ℤ) := Int.emod_emod_of_dvd t hdvdZ
  rw [intModFin_val, intModFin_val]
  zify
  rw [Int.toNat_of_nonneg (Int.emod_nonneg t ha0),
    Int.toNat_of_nonneg (Int.emod_nonneg t hM0), hmod_eq]

/-- **Constituent-independent Ehrhart–Macdonald Reciprocity**: any quasi-polynomial family
`C : Fin T → ℝ[X]` (`T > 0`) that eventually matches `ehrCount P q` for all `q ≥ N` recovers
`openEhrCount P q` at all negative integers `-q` (`q > 0`). -/
theorem ehrhart_macdonald_reciprocity_of_isQuasiPolynomialOfPeriod {ι : Type*} [Finite ι]
    {P : Set (ι → ℝ)} (hP : IsRationalPolytope P) (hPne : P.Nonempty)
    {T N : ℕ} (hT : 0 < T) (C : Fin T → ℝ[X])
    (hC : ∀ q : ℕ, N ≤ q → (ehrCount P q : ℝ) = (C ⟨q % T, Nat.mod_lt q hT⟩).eval (q : ℝ))
    {q : ℕ} (hq : 0 < q) :
    (-1 : ℝ) ^ affineDim P * quasiPolyEval hT C (-(q : ℤ)) = (openEhrCount P q : ℝ) := by
  have := Fintype.ofFinite ι
  let D := polytopeDenominator P
  let hD := polytopeDenominator_pos P
  let M := T * D
  have hM : 0 < M := Nat.mul_pos hT hD
  let C₁ : Fin M → ℝ[X] := fun r ↦ C ⟨r.val % T, Nat.mod_lt _ hT⟩
  let C₂ : Fin M → ℝ[X] := fun r ↦ ehrConstituents P ⟨r.val % D, Nat.mod_lt _ hD⟩
  have hC₁ : ∀ n : ℕ, N ≤ n → (ehrCount P n : ℝ) = (C₁ ⟨n % M, Nat.mod_lt n hM⟩).eval (n : ℝ) :=
    fun n hn ↦ by
      rw [hC n hn]
      dsimp only [C₁]
      congr 2
      exact Fin.ext (by dsimp only; exact (Nat.mod_mod_of_dvd n (dvd_mul_right T D)).symm)
  have hC₂ : ∀ n : ℕ, 0 ≤ n → (ehrCount P n : ℝ) = (C₂ ⟨n % M, Nat.mod_lt n hM⟩).eval (n : ℝ) :=
    fun n _ ↦ by
      rw [ehrCount_eq_ehrQuasiPoly hP hPne n, ehrQuasiPoly_natCast]
      dsimp only [C₂]
      congr 2
      exact Fin.ext (by dsimp only; exact (Nat.mod_mod_of_dvd n (dvd_mul_left D T)).symm)
  have hCeq : C₁ = C₂ := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents hM C₁ C₂ hC₁ hC₂
  have hpoly : C (intModFin (-(q : ℤ)) hT) = ehrConstituents P (intModFin (-(q : ℤ)) hD) := by
    have hr := congrFun hCeq (intModFin (-(q : ℤ)) hM)
    dsimp only [C₁, C₂] at hr
    rwa [show ⟨(intModFin (-(q : ℤ)) hM).val % T, Nat.mod_lt _ hT⟩ = intModFin (-(q : ℤ)) hT from
        Fin.ext (intModFin_mod_dvd _ hT hM (dvd_mul_right T D)).symm,
      show ⟨(intModFin (-(q : ℤ)) hM).val % D, Nat.mod_lt _ hD⟩ = intModFin (-(q : ℤ)) hD from
        Fin.ext (intModFin_mod_dvd _ hD hM (dvd_mul_left D T)).symm] at hr
  have heval : quasiPolyEval hT C (-(q : ℤ)) = ehrQuasiPoly P (-(q : ℤ)) := by
    rw [quasiPolyEval_def, ehrQuasiPoly_def, quasiPolyEval_def, hpoly]
  rw [heval]
  exact ehrhart_macdonald_reciprocity hP hPne hq

/-- **Eventual quasi-polynomiality of open Ehrhart counts**: for every nonempty rational polytope
$P \subseteq \mathbb{R}^\iota$ (`[Fintype ι]`), `fun q ↦ (openEhrCount P q : ℝ)` is eventually
a quasi-polynomial of period `polytopeDenominator P` (holding for all $q \ge 1$). -/
theorem isQuasiPolynomialOfPeriod_openEhrCount {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hPne : P.Nonempty) :
    EventuallyIsQuasiPolynomialOfPeriod ℝ (polytopeDenominator P)
      (fun q ↦ (openEhrCount P q : ℝ)) := by
  let D := polytopeDenominator P
  let hD := polytopeDenominator_pos P
  let Q : Fin D → ℝ[X] := fun r ↦
    (-1 : ℝ) ^ affineDim P •
      (ehrConstituents P ⟨(D - r.val) % D, Nat.mod_lt _ hD⟩).comp (-Polynomial.X)
  refine (eventuallyIsQuasiPolynomialOfPeriod_def ℝ).mpr ⟨hD, 1, Q, fun q hq ↦ ?_⟩
  rw [← ehrhart_macdonald_reciprocity hP hPne hq, ehrQuasiPoly_def, quasiPolyEval_def]
  have hmod : intModFin (-(q : ℤ)) hD = ⟨(D - q % D) % D, Nat.mod_lt _ hD⟩ :=
    Fin.ext ((intModFin_val _ hD).trans (neg_natCast_emod_toNat q hD))
  rw [hmod]
  simp only [D, Q, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Int.cast_neg,
    Int.cast_natCast]

end EhrhartMacdonaldReciprocity

/-! ### Integer lattice polytope specializations -/

section LatticePolytopeSpecializations

/-- **Integer Lattice Polytope Ehrhart Theorem and Reciprocity**: for every nonempty integer
lattice polytope `latticePolytope S` (`[Finite ι]`), there exists a polynomial `p : ℝ[X]` of
exact degree `affineDim (latticePolytope S)` matching `ehrCount` for all $q \in \mathbb{N}$ and
satisfying `(-1)^d * p(-q) = openEhrCount (latticePolytope S) q` for all $q > 0$. -/
theorem exists_ehrhartPoly_of_latticePolytope {ι : Type*} [Finite ι] {S : Finset (ι → ℤ)}
    (hS : S.Nonempty) :
    ∃ p : ℝ[X], p.natDegree = affineDim (latticePolytope S) ∧
      (∀ q : ℕ, (ehrCount (latticePolytope S) q : ℝ) = p.eval (q : ℝ)) ∧
      (∀ q : ℕ, 0 < q →
        (-1 : ℝ) ^ affineDim (latticePolytope S) * p.eval (-(q : ℝ)) =
          (openEhrCount (latticePolytope S) q : ℝ)) := by
  have := Fintype.ofFinite ι
  let P := latticePolytope S
  have hP := isRationalPolytope_latticePolytope S
  have hPne : P.Nonempty := latticePolytope_nonempty_iff.mpr hS
  have hD : polytopeDenominator P = 1 := polytopeDenominator_latticePolytope S
  let r₀ : Fin (polytopeDenominator P) := ⟨0, polytopeDenominator_pos P⟩
  refine ⟨ehrConstituents P r₀, ehrConstituents_zero_natDegree_eq hP hPne, fun q ↦ ?_,
    fun q hq ↦ ?_⟩
  · have hq_eval := ehrCount_eq_ehrQuasiPoly hP hPne q
    rw [ehrQuasiPoly_natCast] at hq_eval
    have hidx : (⟨q % polytopeDenominator P, Nat.mod_lt q (polytopeDenominator_pos P)⟩ :
        Fin (polytopeDenominator P)) = r₀ := Fin.ext (by simp [r₀, hD, Nat.mod_one])
    rwa [hidx] at hq_eval
  · have hrec := ehrhart_macdonald_reciprocity hP hPne hq
    rw [ehrQuasiPoly_def, quasiPolyEval_def] at hrec
    have hidx : intModFin (-(q : ℤ)) (polytopeDenominator_pos P) = r₀ :=
      Fin.ext (by simp [r₀, intModFin_val, hD])
    rw [hidx, Int.cast_neg, Int.cast_natCast] at hrec
    exact hrec

/-- **Polynomial Ehrhart–Macdonald Reciprocity for Lattice Polytopes**: any polynomial `p : ℝ[X]`
that eventually agrees with `ehrCount (latticePolytope S) q` for $q \ge N$ satisfies
`(-1)^d * p(-q) = openEhrCount (latticePolytope S) q` for all $q > 0$. -/
theorem ehrhart_macdonald_reciprocity_latticePolytope {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty) {N : ℕ} {p : ℝ[X]}
    (hp : ∀ q : ℕ, N ≤ q → (ehrCount (latticePolytope S) q : ℝ) = p.eval (q : ℝ))
    {q : ℕ} (hq : 0 < q) :
    (-1 : ℝ) ^ affineDim (latticePolytope S) * p.eval (-(q : ℝ)) =
      (openEhrCount (latticePolytope S) q : ℝ) := by
  have hrec := ehrhart_macdonald_reciprocity_of_isQuasiPolynomialOfPeriod
    (isRationalPolytope_latticePolytope S) (latticePolytope_nonempty_iff.mpr hS)
    Nat.one_pos (fun _ ↦ p) (fun k hk ↦ by simpa using hp k hk) hq
  simpa [quasiPolyEval_def] using hrec

/-- Recovery of `HasEhrhartRationalSeries` for every nonempty integer lattice polytope from the
general rational Ehrhart theorem. -/
theorem hasEhrhartRationalSeries_of_latticePolytope {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty) :
    HasEhrhartRationalSeries (latticePolytope S) := by
  obtain ⟨p, hdeg, heval, -⟩ := exists_ehrhartPoly_of_latticePolytope hS
  exact hasEhrhartRationalSeries_iff_exists_poly.mpr ⟨p, hdeg.le, heval⟩

end LatticePolytopeSpecializations

/-! ### Concrete witnesses -/

section Witnesses

private lemma halfUnitIntervalPolytope_eq_Icc :
    halfUnitIntervalPolytope = {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 / 2} := by
  ext x
  rw [halfUnitIntervalPolytope_def, rationalPolytope_def]
  refine ⟨fun hx ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  · have hconv : Convex ℝ {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 / 2} :=
      convex_iff_add_mem.mpr fun a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ u v hu hv _ ↦
        ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩
    refine convexHull_min (fun y hy ↦ ?_) hconv hx
    rcases hy with ⟨q, hq, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num
  · let v₀ : Fin 1 → ℝ := ratCast (0 : Fin 1 → ℚ)
    let v₁ : Fin 1 → ℝ := ratCast (fun _ : Fin 1 ↦ (1 / 2 : ℚ))
    have hv₀ : v₀ ∈ ratCast '' (({0, fun _ ↦ (1 / 2 : ℚ)} : Finset (Fin 1 → ℚ)) :
        Set (Fin 1 → ℚ)) := ⟨0, by simp, rfl⟩
    have hv₁ : v₁ ∈ ratCast '' (({0, fun _ ↦ (1 / 2 : ℚ)} : Finset (Fin 1 → ℚ)) :
        Set (Fin 1 → ℚ)) := ⟨fun _ ↦ 1 / 2, by simp, rfl⟩
    have hx_eq : x = (1 - 2 * x 0) • v₀ + (2 * x 0) • v₁ := by
      funext i; rw [Fin.eq_zero i]; simp only [v₀, v₁, Pi.add_apply, Pi.smul_apply,
        ratCast_apply, Pi.zero_apply, Rat.cast_zero, Rat.cast_div, Rat.cast_one,
        Rat.cast_ofNat, smul_eq_mul]; ring
    rw [hx_eq]
    exact convex_iff_add_mem.mp (convex_convexHull ℝ _) (subset_convexHull ℝ _ hv₀)
      (subset_convexHull ℝ _ hv₁) (by linarith) (by linarith) (by ring)

private lemma affineDim_halfUnitIntervalPolytope : affineDim halfUnitIntervalPolytope = 1 := by
  have hball : Metric.ball (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (1 / 4) ⊆ halfUnitIntervalPolytope := by
    intro x hx
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    have h0 := abs_lt.mp (Real.dist_eq (x 0) (1 / 4) ▸ hx 0)
    rw [halfUnitIntervalPolytope_eq_Icc]
    exact ⟨by linarith, by linarith⟩
  have hint : (interior halfUnitIntervalPolytope).Nonempty :=
    ⟨fun _ ↦ 1 / 4, interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩
  simpa using affineDim_eq_card_of_nonempty_interior hint

private lemma ehrCount_halfUnitIntervalPolytope (q : ℕ) :
    ehrCount halfUnitIntervalPolytope q = q / 2 + 1 := by
  rw [halfUnitIntervalPolytope_eq_Icc, show {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 / 2} =
      {x : Fin 1 → ℝ | ((0 : ℚ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((1 / 2 : ℚ) : ℝ)} by norm_num,
    ehrCount_ratIcc (by norm_num : (0 : ℚ) ≤ 1 / 2), ratIccCount_eq_toNat]
  norm_num
  have h1 : ⌊(q : ℚ) * (1 / 2)⌋ = ((q / 2 : ℕ) : ℤ) := by
    have hqdiv : (q : ℚ) = 2 * ((q / 2 : ℕ) : ℚ) + ((q % 2 : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod q 2).symm
    have hm0 : (0 : ℚ) ≤ ((q % 2 : ℕ) : ℚ) := Nat.cast_nonneg _
    have hm2 : ((q % 2 : ℕ) : ℚ) < 2 := by exact_mod_cast Nat.mod_lt q (by norm_num)
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  rw [h1]; omega

private lemma poly_eq_of_natDegree_le_one {p q : ℝ[X]} (hp : p.natDegree ≤ 1)
    (hq : q.natDegree ≤ 1) {a b : ℝ} (hab : a ≠ b) (ha : p.eval a = q.eval a)
    (hb : p.eval b = q.eval b) : p = q := by
  have hp' := Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  have hq' := Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hp' hq'
  have hpa : p.eval a = p.coeff 0 + p.coeff 1 * a := by
    conv_lhs => rw [hp']
    simp
  have hqa : q.eval a = q.coeff 0 + q.coeff 1 * a := by
    conv_lhs => rw [hq']
    simp
  have hpb : p.eval b = p.coeff 0 + p.coeff 1 * b := by
    conv_lhs => rw [hp']
    simp
  have hqb : q.eval b = q.coeff 0 + q.coeff 1 * b := by
    conv_lhs => rw [hq']
    simp
  have hc1' : (p.coeff 1 - q.coeff 1) * (a - b) = 0 := by linarith
  have hc1 : p.coeff 1 = q.coeff 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc1').resolve_right (sub_ne_zero.mpr hab))
  have hc0 : p.coeff 0 = q.coeff 0 := by rw [hc1] at hpa; linarith
  rw [hp', hq', hc0, hc1]

private lemma ehrConstituents_halfUnitIntervalPolytope_zero :
    ehrConstituents halfUnitIntervalPolytope
        ⟨0, polytopeDenominator_pos halfUnitIntervalPolytope⟩ =
      Polynomial.C (1 / 2 : ℝ) * Polynomial.X + 1 := by
  have hP := isRationalPolytope_halfUnitIntervalPolytope
  have hPne : halfUnitIntervalPolytope.Nonempty :=
    ⟨0, by rw [halfUnitIntervalPolytope_eq_Icc]; norm_num⟩
  have hD : polytopeDenominator halfUnitIntervalPolytope = 2 :=
    polytopeDenominator_halfUnitIntervalPolytope
  let r₀ : Fin (polytopeDenominator halfUnitIntervalPolytope) := ⟨0, polytopeDenominator_pos _⟩
  let rhs : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * Polynomial.X + 1
  have hrhsdeg : rhs.natDegree ≤ 1 := by
    dsimp [rhs]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  refine poly_eq_of_natDegree_le_one
    ((ehrConstituents_natDegree_le hP hPne r₀).trans affineDim_halfUnitIntervalPolytope.le)
    hrhsdeg (by norm_num : (0 : ℝ) ≠ 2) ?_ ?_
  · have h0 := ehrCount_eq_ehrQuasiPoly hP hPne 0
    rw [ehrCount_halfUnitIntervalPolytope 0, ehrQuasiPoly_natCast] at h0
    have hidx : (⟨0 % polytopeDenominator halfUnitIntervalPolytope,
        Nat.mod_lt 0 (polytopeDenominator_pos _)⟩ :
        Fin (polytopeDenominator halfUnitIntervalPolytope)) = r₀ := rfl
    rw [hidx, Nat.cast_zero] at h0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    linarith
  · have h2 := ehrCount_eq_ehrQuasiPoly hP hPne 2
    rw [ehrCount_halfUnitIntervalPolytope 2, ehrQuasiPoly_natCast] at h2
    have hidx : (⟨2 % polytopeDenominator halfUnitIntervalPolytope,
        Nat.mod_lt 2 (polytopeDenominator_pos _)⟩ :
        Fin (polytopeDenominator halfUnitIntervalPolytope)) = r₀ := Fin.ext (by simp [r₀, hD])
    rw [hidx] at h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    norm_num at h2 ⊢; linarith

private lemma ehrConstituents_halfUnitIntervalPolytope_one :
    ehrConstituents halfUnitIntervalPolytope
        ⟨1 % polytopeDenominator halfUnitIntervalPolytope,
          Nat.mod_lt 1 (polytopeDenominator_pos halfUnitIntervalPolytope)⟩ =
      Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ) := by
  have hP := isRationalPolytope_halfUnitIntervalPolytope
  have hPne : halfUnitIntervalPolytope.Nonempty :=
    ⟨0, by rw [halfUnitIntervalPolytope_eq_Icc]; norm_num⟩
  have hD : polytopeDenominator halfUnitIntervalPolytope = 2 :=
    polytopeDenominator_halfUnitIntervalPolytope
  let r₁ : Fin (polytopeDenominator halfUnitIntervalPolytope) :=
    ⟨1 % polytopeDenominator halfUnitIntervalPolytope, Nat.mod_lt 1 (polytopeDenominator_pos _)⟩
  let rhs : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ)
  have hrhsdeg : rhs.natDegree ≤ 1 := by
    dsimp [rhs]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  refine poly_eq_of_natDegree_le_one
    ((ehrConstituents_natDegree_le hP hPne r₁).trans affineDim_halfUnitIntervalPolytope.le)
    hrhsdeg (by norm_num : (1 : ℝ) ≠ 3) ?_ ?_
  · have h1 := ehrCount_eq_ehrQuasiPoly hP hPne 1
    rw [ehrCount_halfUnitIntervalPolytope 1, ehrQuasiPoly_natCast] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num at h1 ⊢; exact h1.symm
  · have h3 := ehrCount_eq_ehrQuasiPoly hP hPne 3
    rw [ehrCount_halfUnitIntervalPolytope 3, ehrQuasiPoly_natCast] at h3
    have hidx : (⟨3 % polytopeDenominator halfUnitIntervalPolytope,
        Nat.mod_lt 3 (polytopeDenominator_pos _)⟩ :
        Fin (polytopeDenominator halfUnitIntervalPolytope)) = r₁ := Fin.ext (by simp [r₁, hD])
    rw [hidx] at h3
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num at h3 ⊢; exact h3.symm

/-- Even-residue quasi-polynomial formula for `halfUnitIntervalPolytope` ($[0, 1/2]$):
`ehrQuasiPoly halfUnitIntervalPolytope t = t / 2 + 1` whenever $t \in \mathbb{Z}$ is even. -/
theorem ehrQuasiPoly_halfUnitIntervalPolytope_even {t : ℤ} (ht : Even t) :
    ehrQuasiPoly halfUnitIntervalPolytope t = (t : ℝ) / 2 + 1 := by
  have hD : polytopeDenominator halfUnitIntervalPolytope = 2 :=
    polytopeDenominator_halfUnitIntervalPolytope
  have hmod : intModFin t (polytopeDenominator_pos halfUnitIntervalPolytope) =
      ⟨0, polytopeDenominator_pos _⟩ := Fin.ext <| by
    have heven := Int.even_iff.mp ht
    conv_lhs => rw [intModFin_val, hD, show (t % ((2 : ℕ) : ℤ)) = 0 from by simpa using heven]
    rfl
  rw [ehrQuasiPoly_def, quasiPolyEval_def, hmod, ehrConstituents_halfUnitIntervalPolytope_zero]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

/-- Odd-residue quasi-polynomial formula for `halfUnitIntervalPolytope` ($[0, 1/2]$):
`ehrQuasiPoly halfUnitIntervalPolytope t = (t + 1) / 2` whenever $t \in \mathbb{Z}$ is odd. -/
theorem ehrQuasiPoly_halfUnitIntervalPolytope_odd {t : ℤ} (ht : Odd t) :
    ehrQuasiPoly halfUnitIntervalPolytope t = ((t : ℝ) + 1) / 2 := by
  have hD : polytopeDenominator halfUnitIntervalPolytope = 2 :=
    polytopeDenominator_halfUnitIntervalPolytope
  have hmod : intModFin t (polytopeDenominator_pos halfUnitIntervalPolytope) =
      ⟨1 % polytopeDenominator halfUnitIntervalPolytope,
        Nat.mod_lt 1 (polytopeDenominator_pos _)⟩ := Fin.ext <| by
    have hodd := Int.odd_iff.mp ht
    conv_lhs => rw [intModFin_val, hD, show (t % ((2 : ℕ) : ℤ)) = 1 from by simpa using hodd]
    conv_rhs => dsimp only; rw [hD]
    rfl
  rw [ehrQuasiPoly_def, quasiPolyEval_def, hmod, ehrConstituents_halfUnitIntervalPolytope_one]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Concrete rational Ehrhart–Macdonald reciprocity witness on `halfUnitIntervalPolytope`
($[0, 1/2] \subseteq \mathbb{R}^1$): verifies period-$2$ reciprocity for all $q > 0$ along with
explicit values at $q = 1, 3, 4$. -/
theorem ehrhart_macdonald_halfUnitIntervalPolytope_witness :
    affineDim halfUnitIntervalPolytope = 1 ∧
    ehrQuasiPoly halfUnitIntervalPolytope (-1) = 0 ∧
    openEhrCount halfUnitIntervalPolytope 1 = 0 ∧
    ehrQuasiPoly halfUnitIntervalPolytope (-3) = -1 ∧
    openEhrCount halfUnitIntervalPolytope 3 = 1 ∧
    ehrQuasiPoly halfUnitIntervalPolytope (-4) = -1 ∧
    openEhrCount halfUnitIntervalPolytope 4 = 1 ∧
    ∀ q : ℕ, 0 < q →
      (-1 : ℝ) ^ affineDim halfUnitIntervalPolytope *
          ehrQuasiPoly halfUnitIntervalPolytope (-(q : ℤ)) =
        (openEhrCount halfUnitIntervalPolytope q : ℝ) := by
  have hP := isRationalPolytope_halfUnitIntervalPolytope
  have hPne : halfUnitIntervalPolytope.Nonempty :=
    ⟨0, by rw [halfUnitIntervalPolytope_eq_Icc]; norm_num⟩
  have hrec : ∀ q : ℕ, 0 < q →
      (-1 : ℝ) ^ affineDim halfUnitIntervalPolytope *
          ehrQuasiPoly halfUnitIntervalPolytope (-(q : ℤ)) =
        (openEhrCount halfUnitIntervalPolytope q : ℝ) :=
    fun q hq ↦ ehrhart_macdonald_reciprocity hP hPne hq
  have hm1 : ehrQuasiPoly halfUnitIntervalPolytope (-1) = 0 := by
    rw [ehrQuasiPoly_halfUnitIntervalPolytope_odd (by decide : Odd (-1 : ℤ))]; norm_num
  have hm3 : ehrQuasiPoly halfUnitIntervalPolytope (-3) = -1 := by
    rw [ehrQuasiPoly_halfUnitIntervalPolytope_odd (by decide : Odd (-3 : ℤ))]; norm_num
  have hm4 : ehrQuasiPoly halfUnitIntervalPolytope (-4) = -1 := by
    rw [ehrQuasiPoly_halfUnitIntervalPolytope_even (by decide : Even (-4 : ℤ))]; norm_num
  have ho1 : openEhrCount halfUnitIntervalPolytope 1 = 0 := by
    have := hrec 1 (by omega)
    rw [affineDim_halfUnitIntervalPolytope, Nat.cast_one, hm1, pow_one, mul_zero] at this
    exact_mod_cast this.symm
  have ho3 : openEhrCount halfUnitIntervalPolytope 3 = 1 := by
    have := hrec 3 (by omega)
    rw [affineDim_halfUnitIntervalPolytope, show (-(3 : ℕ) : ℤ) = (-3 : ℤ) by rfl, hm3,
      pow_one, neg_one_mul, neg_neg] at this
    exact_mod_cast this.symm
  have ho4 : openEhrCount halfUnitIntervalPolytope 4 = 1 := by
    have := hrec 4 (by omega)
    rw [affineDim_halfUnitIntervalPolytope, show (-(4 : ℕ) : ℤ) = (-4 : ℤ) by rfl, hm4,
      pow_one, neg_one_mul, neg_neg] at this
    exact_mod_cast this.symm
  exact ⟨affineDim_halfUnitIntervalPolytope, hm1, ho1, hm3, ho3, hm4, ho4, hrec⟩

/-- The area-$3/2$ non-unimodular integer lattice triangle
$\mathrm{conv}\{(0, 0), (1, 2), (2, 1)\} \subseteq \mathbb{R}^2$. -/
def nonUnimodularTriangle : Set (Fin 2 → ℝ) :=
  latticePolytope ({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ℤ))

/-- Definitional unfolding of `LatticePolytope.nonUnimodularTriangle`. -/
theorem nonUnimodularTriangle_def :
    nonUnimodularTriangle =
      latticePolytope ({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ℤ)) := by rfl

private lemma sum_nonUnimodular_vertices {α : Type*} [AddCommMonoid α]
    (f : ↥({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ℤ)) → α) :
    ∑ v, f v =
      f ⟨![0, 0], by decide⟩ + f ⟨![1, 2], by decide⟩ + f ⟨![2, 1], by decide⟩ := by
  have huniv :
      (Finset.univ : Finset ↥({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ℤ))) =
        {⟨![0, 0], by decide⟩, ⟨![1, 2], by decide⟩, ⟨![2, 1], by decide⟩} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    simpa using hv
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← add_assoc]

private lemma mem_nonUnimodularTriangle_iff {x : Fin 2 → ℝ} :
    x ∈ nonUnimodularTriangle ↔ 0 ≤ 2 * x 0 - x 1 ∧ 0 ≤ 2 * x 1 - x 0 ∧ x 0 + x 1 ≤ 3 := by
  rw [nonUnimodularTriangle_def, mem_latticePolytope_iff_exists_weights]
  constructor
  · rintro ⟨c, hc0, hcsum, rfl⟩
    have hx0 : (∑ v, c v • intCast v.1) 0 =
        c ⟨![1, 2], by decide⟩ + 2 * c ⟨![2, 1], by decide⟩ := by
      simp only [Finset.sum_apply, Pi.smul_apply, intCast_apply, smul_eq_mul]
      rw [sum_nonUnimodular_vertices]
      norm_num; ring
    have hx1 : (∑ v, c v • intCast v.1) 1 =
        2 * c ⟨![1, 2], by decide⟩ + c ⟨![2, 1], by decide⟩ := by
      simp only [Finset.sum_apply, Pi.smul_apply, intCast_apply, smul_eq_mul]
      rw [sum_nonUnimodular_vertices]
      norm_num; ring
    rw [sum_nonUnimodular_vertices] at hcsum
    have h0 := hc0 ⟨![0, 0], by decide⟩
    have h1 := hc0 ⟨![1, 2], by decide⟩
    have h2 := hc0 ⟨![2, 1], by decide⟩
    rw [hx0, hx1]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    let S : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 2], ![2, 1]}
    let c : S → ℝ := fun v ↦
      if v.1 = ![0, 0] then (3 - x 0 - x 1) / 3
      else if v.1 = ![1, 2] then (2 * x 1 - x 0) / 3
      else (2 * x 0 - x 1) / 3
    refine ⟨c, fun v ↦ ?_, ?_, funext fun i ↦ ?_⟩
    · dsimp only [c]; split_ifs <;> linarith
    · rw [sum_nonUnimodular_vertices]
      simp only [c, ↓reduceIte, show (![1, 2] : Fin 2 → ℤ) ≠ ![0, 0] by decide,
        show (![2, 1] : Fin 2 → ℤ) ≠ ![0, 0] by decide,
        show (![2, 1] : Fin 2 → ℤ) ≠ ![1, 2] by decide]
      ring
    · simp only [Finset.sum_apply, Pi.smul_apply, intCast_apply, smul_eq_mul]
      rw [sum_nonUnimodular_vertices]
      simp only [c, ↓reduceIte, show (![1, 2] : Fin 2 → ℤ) ≠ ![0, 0] by decide,
        show (![2, 1] : Fin 2 → ℤ) ≠ ![0, 0] by decide,
        show (![2, 1] : Fin 2 → ℤ) ≠ ![1, 2] by decide]
      fin_cases i <;> simp <;> ring

private lemma latticeSet_nonUnimodularTriangle_eq_box (q : ℕ) (hq : 0 < q) :
    latticeSet nonUnimodularTriangle q =
      {z : Fin 2 → ℤ | 0 ≤ 2 * z 0 - z 1 ∧ 0 ≤ 2 * z 1 - z 0 ∧ z 0 + z 1 ≤ 3 * (q : ℤ)} := by
  ext z
  rw [mem_latticeSet_iff_inv_smul hq, mem_nonUnimodularTriangle_iff]
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  simp only [Pi.smul_apply, intCast_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' : (0 : ℝ) ≤ ((2 * z 0 - z 1 : ℤ) : ℝ) := by
      push_cast
      have := mul_nonneg hqR.le h1
      have hmul : (q : ℝ) * (2 * ((q : ℝ)⁻¹ * (z 0 : ℝ)) - (q : ℝ)⁻¹ * (z 1 : ℝ)) =
          2 * (z 0 : ℝ) - (z 1 : ℝ) := by field_simp [hqR.ne']
      linarith
    have h2' : (0 : ℝ) ≤ ((2 * z 1 - z 0 : ℤ) : ℝ) := by
      push_cast
      have := mul_nonneg hqR.le h2
      have hmul : (q : ℝ) * (2 * ((q : ℝ)⁻¹ * (z 1 : ℝ)) - (q : ℝ)⁻¹ * (z 0 : ℝ)) =
          2 * (z 1 : ℝ) - (z 0 : ℝ) := by field_simp [hqR.ne']
      linarith
    have h3' : ((z 0 + z 1 : ℤ) : ℝ) ≤ ((3 * (q : ℤ) : ℤ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left h3 hqR.le
      have hmul : (q : ℝ) * ((q : ℝ)⁻¹ * (z 0 : ℝ) + (q : ℝ)⁻¹ * (z 1 : ℝ)) =
          (z 0 : ℝ) + (z 1 : ℝ) := by field_simp [hqR.ne']
      linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2', by exact_mod_cast h3'⟩
  · rintro ⟨h1, h2, h3⟩
    have h1R : (0 : ℝ) ≤ 2 * (z 0 : ℝ) - (z 1 : ℝ) := by exact_mod_cast h1
    have h2R : (0 : ℝ) ≤ 2 * (z 1 : ℝ) - (z 0 : ℝ) := by exact_mod_cast h2
    have h3R : (z 0 : ℝ) + (z 1 : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast h3
    have e1 : 2 * ((q : ℝ)⁻¹ * (z 0 : ℝ)) - (q : ℝ)⁻¹ * (z 1 : ℝ) =
        (q : ℝ)⁻¹ * (2 * (z 0 : ℝ) - (z 1 : ℝ)) := by ring
    have e2 : 2 * ((q : ℝ)⁻¹ * (z 1 : ℝ)) - (q : ℝ)⁻¹ * (z 0 : ℝ) =
        (q : ℝ)⁻¹ * (2 * (z 1 : ℝ) - (z 0 : ℝ)) := by ring
    have e3 : (q : ℝ)⁻¹ * (z 0 : ℝ) + (q : ℝ)⁻¹ * (z 1 : ℝ) =
        (q : ℝ)⁻¹ * ((z 0 : ℝ) + (z 1 : ℝ)) := by ring
    refine ⟨e1 ▸ mul_nonneg (inv_nonneg.mpr hqR.le) h1R,
      e2 ▸ mul_nonneg (inv_nonneg.mpr hqR.le) h2R, ?_⟩
    rw [e3]
    calc
      (q : ℝ)⁻¹ * ((z 0 : ℝ) + (z 1 : ℝ)) ≤ (q : ℝ)⁻¹ * (3 * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left h3R (inv_nonneg.mpr hqR.le)
      _ = 3 := by field_simp [hqR.ne']

private lemma ehrCount_nonUnimodularTriangle_small (q : ℕ) (hq : 0 < q) :
    let B : Finset (ℤ × ℤ) :=
      (Finset.Icc 0 (2 * (q : ℤ)) ×ˢ Finset.Icc 0 (2 * (q : ℤ))).filter
        fun p ↦ 0 ≤ 2 * p.1 - p.2 ∧ 0 ≤ 2 * p.2 - p.1 ∧ p.1 + p.2 ≤ 3 * (q : ℤ)
    ehrCount nonUnimodularTriangle q = B.card := by
  intro B
  have hfin := finite_latticeSet_of_isBounded
    (isBounded_latticePolytope ({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ℤ))) q
  let e : latticeSet nonUnimodularTriangle q ≃ B :=
    { toFun := fun z ↦ ⟨(z.1 0, z.1 1), by
        have hz := (latticeSet_nonUnimodularTriangle_eq_box q hq).subset z.2
        rcases hz with ⟨h1, h2, h3⟩
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h1, h2, h3⟩⟩
      invFun := fun p ↦ ⟨![p.1.1, p.1.2], by
        have hp := Finset.mem_filter.mp p.2
        rw [latticeSet_nonUnimodularTriangle_eq_box q hq]
        exact hp.2⟩
      left_inv := fun z ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun _ ↦ rfl }
  rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe]

private lemma affineDim_nonUnimodularTriangle : affineDim nonUnimodularTriangle = 2 := by
  have hball : Metric.ball (fun _ : Fin 2 ↦ (1 : ℝ)) (1 / 4) ⊆ nonUnimodularTriangle := by
    intro x hx
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    have h0 := abs_lt.mp (Real.dist_eq (x 0) 1 ▸ hx 0)
    have h1 := abs_lt.mp (Real.dist_eq (x 1) 1 ▸ hx 1)
    rw [mem_nonUnimodularTriangle_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hint : (interior nonUnimodularTriangle).Nonempty :=
    ⟨fun _ ↦ 1, interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩
  simpa using affineDim_eq_card_of_nonempty_interior hint

/-- Concrete 2D integer lattice triangle witness for `nonUnimodularTriangle`
($\mathrm{conv}\{(0,0), (1,2), (2,1)\} \subseteq \mathbb{R}^2$): verifies $\dim = 2$,
exact closed and open Ehrhart polynomials $(3/2) q^2 \pm (3/2) q + 1$, and values at $q = 1$. -/
theorem ehrhart_macdonald_nonUnimodularTriangle_witness :
    affineDim nonUnimodularTriangle = 2 ∧
    ehrCount nonUnimodularTriangle 1 = 4 ∧
    openEhrCount nonUnimodularTriangle 1 = 1 ∧
    (∀ q : ℕ, (ehrCount nonUnimodularTriangle q : ℝ) =
      (3 / 2 : ℝ) * (q : ℝ) ^ 2 + (3 / 2 : ℝ) * (q : ℝ) + 1) ∧
    (∀ q : ℕ, 0 < q → (openEhrCount nonUnimodularTriangle q : ℝ) =
      (3 / 2 : ℝ) * (q : ℝ) ^ 2 - (3 / 2 : ℝ) * (q : ℝ) + 1) := by
  have hdim : affineDim nonUnimodularTriangle = 2 := affineDim_nonUnimodularTriangle
  have hS : ({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ℤ)).Nonempty := by simp
  obtain ⟨p, hpdeg, hpeval, hprec⟩ := exists_ehrhartPoly_of_latticePolytope hS
  rw [← nonUnimodularTriangle_def] at hpdeg hpeval hprec
  have h0 : ehrCount nonUnimodularTriangle 0 = 1 :=
    ehrCount_zero (latticePolytope_nonempty_iff.mpr hS)
  have h1 : ehrCount nonUnimodularTriangle 1 = 4 := by
    rw [ehrCount_nonUnimodularTriangle_small 1 Nat.one_pos]; decide
  have h2 : ehrCount nonUnimodularTriangle 2 = 10 := by
    rw [ehrCount_nonUnimodularTriangle_small 2 (by omega)]; decide
  let rhs : ℝ[X] :=
    Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (3 / 2 : ℝ) * Polynomial.X + 1
  have hrhsdeg : rhs.natDegree ≤ 2 := by
    dsimp [rhs]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega))
  have hpdeg2 : p.natDegree ≤ 2 := by rw [hpdeg, hdim]
  have hsum := Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hpdeg2)
  have hsumR := Polynomial.as_sum_range_C_mul_X_pow' rhs (Nat.lt_succ_of_le hrhsdeg)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum hsumR
  have hp0 : p.eval 0 = 1 := by simpa [h0] using (hpeval 0).symm
  have hp1 : p.eval 1 = 4 := by simpa [h1] using (hpeval 1).symm
  have hp2 : p.eval 2 = 10 := by simpa [h2] using (hpeval 2).symm
  have hpe0 : p.eval 0 = p.coeff 0 := by
    conv_lhs => rw [hsum]
    simp
  have hpe1 : p.eval 1 = p.coeff 0 + p.coeff 1 + p.coeff 2 := by
    conv_lhs => rw [hsum]
    simp
  have hpe2 : p.eval 2 = p.coeff 0 + 2 * p.coeff 1 + 4 * p.coeff 2 := by
    conv_lhs => rw [hsum]
    simp; ring
  have hre0 : rhs.eval 0 = 1 := by
    dsimp only [rhs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  have hre1 : rhs.eval 1 = 4 := by
    dsimp only [rhs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  have hre2 : rhs.eval 2 = 10 := by
    dsimp only [rhs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  have hr0 : rhs.eval 0 = rhs.coeff 0 := by
    conv_lhs => rw [hsumR]
    simp
  have hr1 : rhs.eval 1 = rhs.coeff 0 + rhs.coeff 1 + rhs.coeff 2 := by
    conv_lhs => rw [hsumR]
    simp
  have hr2 : rhs.eval 2 = rhs.coeff 0 + 2 * rhs.coeff 1 + 4 * rhs.coeff 2 := by
    conv_lhs => rw [hsumR]
    simp; ring
  have hc0 : p.coeff 0 = rhs.coeff 0 := by linarith
  have hc1 : p.coeff 1 = rhs.coeff 1 := by linarith
  have hc2 : p.coeff 2 = rhs.coeff 2 := by linarith
  have hpeq : p = rhs := by rw [hsum, hsumR, hc0, hc1, hc2]
  have hclosed : ∀ q : ℕ, (ehrCount nonUnimodularTriangle q : ℝ) =
      (3 / 2 : ℝ) * (q : ℝ) ^ 2 + (3 / 2 : ℝ) * (q : ℝ) + 1 := fun q ↦ by
    rw [hpeval q, hpeq]
    dsimp only [rhs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
  have hopen : ∀ q : ℕ, 0 < q → (openEhrCount nonUnimodularTriangle q : ℝ) =
      (3 / 2 : ℝ) * (q : ℝ) ^ 2 - (3 / 2 : ℝ) * (q : ℝ) + 1 := fun q hq ↦ by
    have hr := hprec q hq
    rw [hdim, hpeq, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul] at hr
    rw [← hr]
    dsimp only [rhs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    ring
  have ho1 : openEhrCount nonUnimodularTriangle 1 = 1 := by
    have := hopen 1 Nat.one_pos
    norm_num at this
    exact_mod_cast this
  exact ⟨hdim, h1, ho1, hclosed, hopen⟩

end Witnesses

end LatticePolytope
