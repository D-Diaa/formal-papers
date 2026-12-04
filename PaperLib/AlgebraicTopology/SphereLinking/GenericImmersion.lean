module

public import PaperLib.AlgebraicTopology.SphereLinking.SimplicialApproximation
public import Mathlib.Data.Finset.Sym

import PaperLib.Topology.Dimension.CoveringDimension
import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.SphereExtension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Topology.Maps.Proper.Metric

/-!
# Double-Point Counts and Transversal Linking-Number Parity for Generic PL Immersions

This module develops the double-point locus (`doublePointSet`, `doublePointCount`), finiteness
and open-interior localization of transverse double points
(`finite_doublePointSet_of_isGenericPLImmersion`), the van Kampen double-point sum
(`disjointNSimplexPairs`, `vanKampenDoublePointSum`), and the transversal linking-number parity
theorem (`zmod2LinkingNumber_eq_sum_doublePointCount_of_homotopy`,
`zmod2LinkingNumber_eq_sum_doublePointCount`,
`zmod2LinkingNumber_eq_sum_doublePointCount_of_dist_lt`) relating
`AlgebraicTopology.zmod2LinkingNumber` to the mod-`2` double-point count of a generic PL
immersion.

## Main declarations

- `AlgebraicTopology.doublePointSet`, `AlgebraicTopology.doublePointSet_def`,
  `AlgebraicTopology.mem_doublePointSet`, `AlgebraicTopology.doublePointCount`,
  `AlgebraicTopology.doublePointCount_def`, `AlgebraicTopology.doublePointCount_comm`,
  `AlgebraicTopology.support_eq_of_mem_doublePointSet_of_isGenericPLImmersion`,
  `AlgebraicTopology.finite_doublePointSet_of_isGenericPLImmersion`,
  `AlgebraicTopology.disjointNSimplexPairs`, `AlgebraicTopology.disjointNSimplexPairs_def`,
  `AlgebraicTopology.mem_disjointNSimplexPairs_mk`,
  `AlgebraicTopology.vanKampenDoublePointSum`,
  `AlgebraicTopology.vanKampenDoublePointSum_def`:
  double-point sets, finiteness and open-interior property for generic PL immersions, and the
  van Kampen double-point sum over disjoint `n`-simplex pairs.
- `AlgebraicTopology.zmod2LinkingNumber_eq_sum_doublePointCount_of_homotopy`,
  `AlgebraicTopology.zmod2LinkingNumber_eq_sum_doublePointCount`,
  `AlgebraicTopology.zmod2LinkingNumber_eq_sum_doublePointCount_of_dist_lt`:
  transversal linking-number parity identifying `zmod2LinkingNumber (n - 1) n` on a simplex
  boundary and a disjoint `n`-sphere subcomplex with the mod-`2` sum of interior double points.
-/

public section

noncomputable section

open AbstractSimplicialComplex Filter Metric Module Set Topology
open scoped unitInterval

namespace AlgebraicTopology

universe u

/-! ### 1. Double-point sets, finiteness, and the van Kampen double-point sum -/

section DoublePointSum

/-- The set of double-point pairs `(x, y)` of `φ` lying in the closed simplices `s` and `s'`. -/
def doublePointSet {ι : Type*} {K : AbstractSimplicialComplex ι} {E : Type*}
    (φ : K.Realization → E) (s s' : Finset ι) : Set (K.Realization × K.Realization) :=
  {p | p.1.1.support ⊆ s ∧ p.2.1.support ⊆ s' ∧ φ p.1 = φ p.2}

/-- Definitional unfolding of `AlgebraicTopology.doublePointSet`. -/
theorem doublePointSet_def {ι : Type*} {K : AbstractSimplicialComplex ι} {E : Type*}
    (φ : K.Realization → E) (s s' : Finset ι) :
    doublePointSet φ s s' = {p | p.1.1.support ⊆ s ∧ p.2.1.support ⊆ s' ∧ φ p.1 = φ p.2} := by
  rfl

/-- Membership characterization of `AlgebraicTopology.doublePointSet`. -/
@[simp, grind =]
theorem mem_doublePointSet {ι : Type*} {K : AbstractSimplicialComplex ι} {E : Type*}
    {φ : K.Realization → E} {s s' : Finset ι} {p : K.Realization × K.Realization} :
    p ∈ doublePointSet φ s s' ↔ p.1.1.support ⊆ s ∧ p.2.1.support ⊆ s' ∧ φ p.1 = φ p.2 :=
  Iff.rfl

/-- The cardinality `ncard` of `doublePointSet φ s s'`. -/
def doublePointCount {ι : Type*} {K : AbstractSimplicialComplex ι} {E : Type*}
    (φ : K.Realization → E) (s s' : Finset ι) : ℕ :=
  (doublePointSet φ s s').ncard

/-- Definitional unfolding of `AlgebraicTopology.doublePointCount`. -/
theorem doublePointCount_def {ι : Type*} {K : AbstractSimplicialComplex ι} {E : Type*}
    (φ : K.Realization → E) (s s' : Finset ι) :
    doublePointCount φ s s' = (doublePointSet φ s s').ncard := by
  rfl

/-- Symmetry of the double-point count in its two simplices. -/
theorem doublePointCount_comm {ι : Type*} {K : AbstractSimplicialComplex ι} {E : Type*}
    (φ : K.Realization → E) (s s' : Finset ι) :
    doublePointCount φ s' s = doublePointCount φ s s' := by
  have himg : Prod.swap '' doublePointSet φ s' s = doublePointSet φ s s' := by
    ext ⟨x, y⟩
    simp only [mem_image, Prod.exists, Prod.swap_prod_mk, mem_doublePointSet, Prod.mk.injEq]
    exact ⟨by rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl, rfl⟩; exact ⟨hb, ha, hab.symm⟩,
      fun ⟨hx, hy, hxy⟩ ↦ ⟨y, x, ⟨hy, hx, hxy.symm⟩, rfl, rfl⟩⟩
  rw [doublePointCount_def, doublePointCount_def, ← himg,
    Set.ncard_image_of_injective _ Prod.swap_injective]

private lemma support_nonempty {ι : Type u} (K : AbstractSimplicialComplex ι) (x : K.Realization) :
    x.1.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
    have hsum := Realization.sum_eq_one K x; rw [h0] at hsum; simp at hsum

/-- Every double point of a generic PL immersion `φ` on a pair of disjoint `n`-simplices `(s, s')`
lies in the open simplex interiors `p.1.1.support = s` and `p.2.1.support = s'`. -/
theorem support_eq_of_mem_doublePointSet_of_isGenericPLImmersion {ι : Type u} {n : ℕ}
    {K : AbstractSimplicialComplex ι} {φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n))}
    (hφ : IsGenericPLImmersion n K φ) {s s' : Finset ι} (hsc : s.card = n + 1)
    (hs'c : s'.card = n + 1) (hdisj : Disjoint s s')
    {p : K.Realization × K.Realization} (hp : p ∈ doublePointSet φ s s') :
    p.1.1.support = s ∧ p.2.1.support = s' := by
  rcases hp with ⟨hp1, hp2, hpeq⟩
  have hne : p.1 ≠ p.2 := by
    intro heq
    obtain ⟨v, hv⟩ := support_nonempty K p.1
    exact Finset.disjoint_left.mp hdisj (hp1 hv) (hp2 (heq ▸ hv))
  obtain ⟨_, S, _, _, _, hdouble⟩ := isGenericPLImmersion_iff.mp hφ
  obtain ⟨_, _, hc1, hc2, _⟩ := hdouble p.1 p.2 hne hpeq
  exact ⟨Finset.eq_of_subset_of_card_le hp1 (by omega),
    Finset.eq_of_subset_of_card_le hp2 (by omega)⟩

private lemma setOf_support_subset_eq {ι : Type u} {K : AbstractSimplicialComplex ι}
    (s : Finset ι) : {x : K.Realization | x.1.support ⊆ s} =
      {x : K.Realization | x.1.support ∈ PreAbstractSimplicialComplex.simplex s} := by
  ext x; simp only [mem_ofPred_eq, PreAbstractSimplicialComplex.mem_simplex]
  exact ⟨fun h ↦ ⟨support_nonempty K x, h⟩, fun h ↦ h.2⟩

private lemma isClosed_simplex_sub {ι : Type u} {K : AbstractSimplicialComplex ι} (s : Finset ι)
    (hs : s ∈ K) : IsClosed {x : K.Realization | x.1.support ⊆ s} :=
  setOf_support_subset_eq s ▸
    isClosed_setOf_support_mem (PreAbstractSimplicialComplex.simplex_le_iff.mpr fun _ ↦ hs)

private lemma isCompact_simplex_sub {ι : Type u} {K : AbstractSimplicialComplex ι} (s : Finset ι)
    (hs : s ∈ K) : IsCompact {x : K.Realization | x.1.support ⊆ s} :=
  setOf_support_subset_eq s ▸ isCompact_setOf_support_mem K
    (PreAbstractSimplicialComplex.simplex_le_iff.mpr fun _ ↦ hs)
    (PreAbstractSimplicialComplex.finite_faces_simplex s)

private lemma affine_sub_mem_vectorSpan_simplex {ι : Type u} {n : ℕ}
    {K : AbstractSimplicialComplex ι} {φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n))}
    (S : SimplicialSubdivision.{u, u} K)
    (haff : ∀ x : S.complex.Realization,
      φ (S.homeomorph x) = ∑ a ∈ x.1.support, x.1 a • φ (S.vertexPos a))
    {τ : Finset S.Vertex} (hτ_ne : τ.Nonempty)
    {z z₀ : S.complex.Realization} (hz : z.1.support = τ) (hz₀ : z₀.1.support = τ) :
    φ (S.homeomorph z) - φ (S.homeomorph z₀) ∈
      vectorSpan ℝ (Set.range fun a : τ ↦ φ (S.vertexPos a.1)) := by
  rw [haff z, haff z₀, hz, hz₀, ← Finset.sum_sub_distrib]
  have h1 := Realization.sum_eq_one S.complex z; rw [Finsupp.sum, hz] at h1
  have h2 := Realization.sum_eq_one S.complex z₀; rw [Finsupp.sum, hz₀] at h2
  obtain ⟨a₀, ha₀⟩ := hτ_ne
  have hrew : ∑ a ∈ τ, (z.1 a • φ (S.vertexPos a) - z₀.1 a • φ (S.vertexPos a)) =
      ∑ a ∈ τ, (z.1 a - z₀.1 a) • (φ (S.vertexPos a) - φ (S.vertexPos a₀)) := by
    simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, h2, sub_self,
      sub_zero]
  rw [hrew]
  exact Submodule.sum_mem _ fun a ha ↦
    Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ ⟨⟨a, ha⟩, rfl⟩ ⟨⟨a₀, ha₀⟩, rfl⟩)

private lemma eq_of_affine_eq_on_simplex {ι : Type u} {n : ℕ}
    {K : AbstractSimplicialComplex ι} {φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n))}
    (S : SimplicialSubdivision.{u, u} K)
    (haff : ∀ x : S.complex.Realization,
      φ (S.homeomorph x) = ∑ a ∈ x.1.support, x.1 a • φ (S.vertexPos a))
    {τ : Finset S.Vertex} (hind : AffineIndependent ℝ (fun a : τ ↦ φ (S.vertexPos a.1)))
    {z z₀ : S.complex.Realization} (hz : z.1.support = τ) (hz₀ : z₀.1.support = τ)
    (heq : φ (S.homeomorph z) = φ (S.homeomorph z₀)) : z = z₀ := by
  have h1 : φ (S.homeomorph z) = ∑ a : τ, z.1 a.1 • φ (S.vertexPos a.1) := by
    rw [haff z, hz, ← Finset.sum_coe_sort τ]
  have h2 : φ (S.homeomorph z₀) = ∑ a : τ, z₀.1 a.1 • φ (S.vertexPos a.1) := by
    rw [haff z₀, hz₀, ← Finset.sum_coe_sort τ]
  have hs1 : ∑ a : τ, z.1 a.1 = 1 := by
    rw [Finset.sum_coe_sort τ]
    have h := Realization.sum_eq_one S.complex z; rwa [Finsupp.sum, hz] at h
  have hs2 : ∑ a : τ, z₀.1 a.1 = 1 := by
    rw [Finset.sum_coe_sort τ]
    have h := Realization.sum_eq_one S.complex z₀; rwa [Finsupp.sum, hz₀] at h
  have hw_eq := hind.eq_of_sum_eq_sum (s := Finset.univ) (hs1.trans hs2.symm)
    (h1.symm.trans (heq.trans h2))
  apply Subtype.ext; ext a
  by_cases ha : a ∈ τ
  · exact hw_eq ⟨a, ha⟩ (Finset.mem_univ _)
  · rw [Finsupp.notMem_support_iff.mp (by rwa [hz]), Finsupp.notMem_support_iff.mp (by rwa [hz₀])]

/-- Under a generic PL immersion `φ`, the double-point locus `doublePointSet φ s s'` of two
disjoint `n`-simplices `s, s' ∈ K` is finite. -/
theorem finite_doublePointSet_of_isGenericPLImmersion {ι : Type u} {n : ℕ}
    {K : AbstractSimplicialComplex ι} {φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n))}
    (hφ : IsGenericPLImmersion n K φ) {s s' : Finset ι} (hs : s ∈ K) (hs' : s' ∈ K)
    (hsc : s.card = n + 1) (hs'c : s'.card = n + 1) (hdisj : Disjoint s s') :
    (doublePointSet φ s s').Finite := by
  classical
  have hφ_cont : Continuous φ := hφ.continuous
  obtain ⟨hn, S, haff, hind, hloc_inj, hdouble⟩ := isGenericPLImmersion_iff.mp hφ
  have hclosed : IsClosed (doublePointSet φ s s') := by
    have heq : doublePointSet φ s s' =
        ({x : K.Realization | x.1.support ⊆ s} ×ˢ {y : K.Realization | y.1.support ⊆ s'}) ∩
          {p : K.Realization × K.Realization | φ p.1 = φ p.2} := by
      ext ⟨x, y⟩; simp [doublePointSet, and_assoc]
    rw [heq]
    exact ((isClosed_simplex_sub s hs).prod (isClosed_simplex_sub s' hs')).inter
      (isClosed_eq (hφ_cont.comp continuous_fst) (hφ_cont.comp continuous_snd))
  have hcomp : IsCompact (doublePointSet φ s s') :=
    ((isCompact_simplex_sub s hs).prod (isCompact_simplex_sub s' hs')).of_isClosed_subset hclosed
      fun p hp ↦ ⟨hp.1, hp.2.1⟩
  refine hcomp.finite ?_
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro ⟨x₀, y₀⟩ hp
  have hne₀ : x₀ ≠ y₀ := fun heq ↦ by
    obtain ⟨v, hv⟩ := support_nonempty K x₀
    exact Finset.disjoint_left.mp hdisj (hp.1 hv) (hp.2.1 (heq ▸ hv))
  obtain ⟨hc1, hc2, _, _, _, htrans⟩ := hdouble x₀ y₀ hne₀ hp.2.2
  set z₁₀ := S.homeomorph.symm x₀; set z₂₀ := S.homeomorph.symm y₀
  set τ₁ := z₁₀.1.support; set τ₂ := z₂₀.1.support
  let starInt (τ : Finset S.Vertex) : Set K.Realization :=
    ⋂ a ∈ τ, S.homeomorph '' S.complex.openStarRealization a
  have hstar_open : ∀ τ : Finset S.Vertex, IsOpen (starInt τ) := fun τ ↦
    isOpen_biInter_finset fun a _ ↦ by
      rw [S.homeomorph.image_eq_preimage_symm]
      exact (S.complex.isOpen_openStarRealization a).preimage S.homeomorph.symm.continuous
  have hx₀_O₁ : x₀ ∈ starInt τ₁ := mem_iInter₂.mpr fun a ha ↦ ⟨z₁₀,
    (S.complex.mem_openStarRealization_iff_mem_support).mpr ha, S.homeomorph.apply_symm_apply _⟩
  have hy₀_O₂ : y₀ ∈ starInt τ₂ := mem_iInter₂.mpr fun b hb ↦ ⟨z₂₀,
    (S.complex.mem_openStarRealization_iff_mem_support).mpr hb, S.homeomorph.apply_symm_apply _⟩
  refine ⟨starInt τ₁ ×ˢ starInt τ₂, (hstar_open τ₁).prod (hstar_open τ₂), ?_⟩
  ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨⟨hx_O₁, hy_O₂⟩, hx_dp⟩ ↦ ?_, fun ⟨rfl, rfl⟩ ↦ ⟨⟨hx₀_O₁, hy₀_O₂⟩, hp⟩⟩
  obtain ⟨hxs, hys'⟩ := support_eq_of_mem_doublePointSet_of_isGenericPLImmersion hφ hsc hs'c
    hdisj hx_dp
  set z₁ := S.homeomorph.symm x; set z₂ := S.homeomorph.symm y
  have hsub_star : ∀ {τ : Finset S.Vertex} {u : K.Realization}, u ∈ starInt τ →
      τ ⊆ (S.homeomorph.symm u).1.support := fun {τ u} hu a ha ↦ by
    obtain ⟨w, hw, hwu⟩ := mem_iInter₂.mp hu a ha
    have hwz : w = S.homeomorph.symm u := by simpa using congrArg S.homeomorph.symm hwu
    exact hwz ▸ (S.complex.mem_openStarRealization_iff_mem_support).mp hw
  have hcard₁ : z₁.1.support.card ≤ n + 1 := by
    have hle := S.card_support_symm_le x; rwa [hxs, hsc] at hle
  have hcard₂ : z₂.1.support.card ≤ n + 1 := by
    have hle := S.card_support_symm_le y; rwa [hys', hs'c] at hle
  have hz₁_supp : z₁.1.support = τ₁ :=
    (Finset.eq_of_subset_of_card_le (hsub_star hx_O₁) (hcard₁.trans_eq hc1.symm)).symm
  have hz₂_supp : z₂.1.support = τ₂ :=
    (Finset.eq_of_subset_of_card_le (hsub_star hy_O₂) (hcard₂.trans_eq hc2.symm)).symm
  let V₁ := vectorSpan ℝ (Set.range fun a : τ₁ ↦ φ (S.vertexPos a.1))
  let V₂ := vectorSpan ℝ (Set.range fun b : τ₂ ↦ φ (S.vertexPos b.1))
  have hV_le : ∀ {τ : Finset S.Vertex}, τ.card = n + 1 →
      Module.finrank ℝ (vectorSpan ℝ (Set.range fun a : τ ↦ φ (S.vertexPos a.1))) ≤ n := by
    intro τ hτ
    let g : τ → EuclideanSpace ℝ (Fin (2 * n)) := fun a ↦ φ (S.vertexPos a.1)
    have hrng : Set.range g = (Finset.univ.image g : Set _) := by ext z; simp [g]
    rw [show vectorSpan ℝ (Set.range fun a : τ ↦ φ (S.vertexPos a.1)) =
      vectorSpan ℝ (Set.range g) from rfl, hrng]
    exact finrank_vectorSpan_image_finset_le ℝ g Finset.univ (by simp [hτ])
  have hV₁_le : Module.finrank ℝ V₁ ≤ n := hV_le hc1
  have hV₂_le : Module.finrank ℝ V₂ ≤ n := hV_le hc2
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  have htop_dim : Module.finrank ℝ ↥(V₁ ⊔ V₂) = 2 * n := by
    rw [htrans, finrank_top, finrank_euclideanSpace_fin]
  have hinf_bot : V₁ ⊓ V₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hdiff₁ : φ x - φ x₀ ∈ V₁ := by
    have := affine_sub_mem_vectorSpan_simplex S haff (Finset.card_pos.mp (by omega)) hz₁_supp rfl
    rwa [S.homeomorph.apply_symm_apply, S.homeomorph.apply_symm_apply] at this
  have hdiff₂ : φ y - φ y₀ ∈ V₂ := by
    have := affine_sub_mem_vectorSpan_simplex S haff (Finset.card_pos.mp (by omega)) hz₂_supp rfl
    rwa [S.homeomorph.apply_symm_apply, S.homeomorph.apply_symm_apply] at this
  have hzero : φ x - φ x₀ = 0 := by
    have hEq : φ y - φ y₀ = φ x - φ x₀ := congrArg₂ (· - ·) hx_dp.2.2.symm hp.2.2.symm
    have hmem : φ x - φ x₀ ∈ V₁ ⊓ V₂ := ⟨hdiff₁, hEq ▸ hdiff₂⟩
    rwa [hinf_bot] at hmem
  have hφx : φ x = φ x₀ := sub_eq_zero.mp hzero
  have hφy : φ y = φ y₀ := hx_dp.2.2.symm.trans (hφx.trans hp.2.2)
  refine ⟨S.homeomorph.symm.injective (eq_of_affine_eq_on_simplex S haff
      (hind τ₁ (support_mem S.complex z₁₀)) hz₁_supp rfl (by
        simpa [z₁, z₁₀, S.homeomorph.apply_symm_apply] using hφx)),
    S.homeomorph.symm.injective (eq_of_affine_eq_on_simplex S haff
      (hind τ₂ (support_mem S.complex z₂₀)) hz₂_supp rfl (by
        simpa [z₂, z₂₀, S.homeomorph.apply_symm_apply] using hφy))⟩

/-- The finite set of unordered pairs of disjoint `n`-simplices in a finite simplicial complex
`K`. -/
def disjointNSimplexPairs {ι : Type*} [Fintype ι]
    (n : ℕ) (K : AbstractSimplicialComplex ι) : Finset (Sym2 (Finset ι)) :=
  let nSimp := @Finset.filter (Finset ι) (fun s ↦ s ∈ K ∧ s.card = n + 1)
    (Classical.decPred _) Finset.univ
  @Finset.filter (Sym2 (Finset ι)) (Sym2.lift ⟨fun s s' ↦ Disjoint s s',
    fun _ _ ↦ propext disjoint_comm⟩) (Classical.decPred _) nSimp.sym2

/-- Definitional unfolding of `AlgebraicTopology.disjointNSimplexPairs`. -/
theorem disjointNSimplexPairs_def {ι : Type*} [Fintype ι]
    (n : ℕ) (K : AbstractSimplicialComplex ι) :
    disjointNSimplexPairs n K =
      let nSimp := @Finset.filter (Finset ι) (fun s ↦ s ∈ K ∧ s.card = n + 1)
        (Classical.decPred _) Finset.univ
      @Finset.filter (Sym2 (Finset ι)) (Sym2.lift ⟨fun s s' ↦ Disjoint s s',
        fun _ _ ↦ propext disjoint_comm⟩) (Classical.decPred _) nSimp.sym2 := by rfl

/-- Membership characterization for unordered pairs in `disjointNSimplexPairs`. -/
@[simp, grind =]
theorem mem_disjointNSimplexPairs_mk {ι : Type*} [Fintype ι]
    {n : ℕ} {K : AbstractSimplicialComplex ι} {s s' : Finset ι} :
    s(s, s') ∈ disjointNSimplexPairs n K ↔
      s ∈ K ∧ s' ∈ K ∧ s.card = n + 1 ∧ s'.card = n + 1 ∧ Disjoint s s' := by
  classical
  simp only [disjointNSimplexPairs_def, Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_univ,
    true_and, Sym2.lift_mk]; tauto

/-- The van Kampen double-point sum of `φ` over all unordered pairs of disjoint `n`-simplices
of `K`. -/
def vanKampenDoublePointSum {ι : Type*} [Fintype ι] {E : Type*}
    (n : ℕ) (K : AbstractSimplicialComplex ι) (φ : K.Realization → E) : ℕ :=
  ∑ p ∈ disjointNSimplexPairs n K,
    Sym2.lift ⟨doublePointCount φ, fun s s' ↦ doublePointCount_comm φ s' s⟩ p

/-- Definitional unfolding of `AlgebraicTopology.vanKampenDoublePointSum`. -/
theorem vanKampenDoublePointSum_def {ι : Type*} [Fintype ι] {E : Type*}
    (n : ℕ) (K : AbstractSimplicialComplex ι) (φ : K.Realization → E) :
    vanKampenDoublePointSum n K φ =
      ∑ p ∈ disjointNSimplexPairs n K,
        Sym2.lift ⟨doublePointCount φ, fun s s' ↦ doublePointCount_comm φ s' s⟩ p := by rfl

end DoublePointSum

/-! ### 2. Transversal linking-number parity for generic PL immersions -/

section TransversalLinkingParity

private lemma hasCoveringDimLE_sphereModel (n : ℕ) : HasCoveringDimLE (SphereModel n) n := by
  let Hpos : Set (SphereModel n) := {x | 0 ≤ x.1 ⟨0, Nat.succ_pos n⟩}
  let Hneg : Set (SphereModel n) := {x | x.1 ⟨0, Nat.succ_pos n⟩ ≤ 0}
  have hcoord0 : Continuous (fun x : SphereModel n ↦ x.1 ⟨0, Nat.succ_pos n⟩) :=
    (continuous_apply (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  let projTail : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) := fun x ↦
    WithLp.toLp 2 fun i : Fin n ↦ x i.succ
  have hproj_norm_sq : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      (x ⟨0, Nat.succ_pos n⟩) ^ 2 + ‖projTail x‖ ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [projTail, Real.norm_eq_abs, sq_abs]
  let liftTail : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun s y ↦
    WithLp.toLp 2 (Fin.cons (s * Real.sqrt (1 - ‖y‖ ^ 2)) (y.ofLp))
  have hH_homeo : ∀ s : ℝ, s = 1 ∨ s = -1 →
      {x : SphereModel n | 0 ≤ s * x.1 ⟨0, Nat.succ_pos n⟩} ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := fun s hs ↦ by
    have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hto_mem : ∀ x : {x : SphereModel n | 0 ≤ s * x.1 ⟨0, Nat.succ_pos n⟩},
        projTail x.1.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := fun x ↦ by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖projTail x.1.1‖ ^ 2 ≤ 1 := by
        have h := hproj_norm_sq x.1.1; rw [mem_sphere_zero_iff_norm.mp x.1.2, one_pow] at h
        nlinarith [sq_nonneg (x.1.1 ⟨0, Nat.succ_pos n⟩)]
      exact le_of_sq_le_sq (by simpa using hsq) zero_le_one
    have hinv_mem : ∀ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        liftTail s y.1 ∈ SphereModel n := fun y ↦ by
      rw [mem_sphere_zero_iff_norm]
      have hy1 : ‖y.1‖ ^ 2 ≤ 1 := by
        have := mem_closedBall_zero_iff.mp y.2; nlinarith [norm_nonneg y.1]
      have hsq : ‖liftTail s y.1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [liftTail, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs,
          sq_abs, mul_pow, hs_sq, one_mul, Real.sq_sqrt (sub_nonneg.mpr hy1)]
        have hy_sq : ∑ i : Fin n, y.1.ofLp i ^ 2 = ‖y.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        linarith
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (liftTail s y.1)])
    have hinv_sign : ∀ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 ≤ s * (liftTail s y.1) ⟨0, Nat.succ_pos n⟩ := fun y ↦ by
      change 0 ≤ s * (s * Real.sqrt (1 - ‖y.1‖ ^ 2))
      rw [← mul_assoc, ← sq, hs_sq, one_mul]; exact Real.sqrt_nonneg _
    have hproj_cont : Continuous projTail := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _))
    have hlift_cont : Continuous (liftTail s) :=
      (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
        Fin.cases (continuous_const.mul ((continuous_const.sub (continuous_norm.pow 2)).sqrt))
          (fun i ↦ (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)) j
    exact
      { toFun := fun x ↦ ⟨projTail x.1.1, hto_mem x⟩
        invFun := fun y ↦ ⟨⟨liftTail s y.1, hinv_mem y⟩, hinv_sign y⟩
        left_inv := fun x ↦ by
          apply Subtype.ext; apply Subtype.ext; ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j
          have hsq : (x.1.1 ⟨0, Nat.succ_pos n⟩) ^ 2 = 1 - ‖projTail x.1.1‖ ^ 2 := by
            have h := hproj_norm_sq x.1.1; rw [mem_sphere_zero_iff_norm.mp x.1.2, one_pow] at h
            linarith
          have hsqrt : Real.sqrt (1 - ‖projTail x.1.1‖ ^ 2) = s * x.1.1 ⟨0, Nat.succ_pos n⟩ := by
            rw [← Real.sqrt_sq x.2, mul_pow, hs_sq, one_mul, hsq]
          change s * Real.sqrt (1 - ‖projTail x.1.1‖ ^ 2) = x.1.1 0
          rw [hsqrt, ← mul_assoc, ← sq, hs_sq, one_mul]; rfl
        right_inv := fun _ ↦ by apply Subtype.ext; ext _; rfl
        continuous_toFun :=
          (hproj_cont.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun :=
          ((hlift_cont.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have hpos_dim : HasCoveringDimLE Hpos n := by
    have hset : Hpos = {x : SphereModel n | 0 ≤ (1 : ℝ) * x.1 ⟨0, Nat.succ_pos n⟩} := by
      ext x; simp [Hpos]
    rw [hset]
    exact ((hH_homeo 1 (Or.inl rfl)).hasCoveringDimLE n).mpr
      (hasCoveringDimLE_closedBall_euclideanSpace n)
  have hneg_dim : HasCoveringDimLE Hneg n := by
    have hset : Hneg = {x : SphereModel n | 0 ≤ (-1 : ℝ) * x.1 ⟨0, Nat.succ_pos n⟩} := by
      ext x; simp [Hneg]
    rw [hset]
    exact ((hH_homeo (-1) (Or.inr rfl)).hasCoveringDimLE n).mpr
      (hasCoveringDimLE_closedBall_euclideanSpace n)
  refine hasCoveringDimLE_of_finite_closed_cover (X := SphereModel n) (α := Bool)
    (F := fun b ↦ bif b then Hpos else Hneg)
    (fun b ↦ by cases b <;> [exact isClosed_le hcoord0 continuous_const;
      exact isClosed_le continuous_const hcoord0]) ?_
    (fun b ↦ by cases b <;> [exact hneg_dim; exact hpos_dim])
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  rcases le_total 0 (x.1 ⟨0, Nat.succ_pos n⟩) with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

private lemma card_le_succ_of_isSphereSubspace {ι : Type*} {n : ℕ}
    {H : AbstractSimplicialComplex ι} {γ' : PreAbstractSimplicialComplex ι}
    (hγ' : γ' ≤ H.toPreAbstractSimplicialComplex)
    (hB : IsSphereSubspace n {x : H.Realization | x.1.support ∈ γ'})
    {s_face : Finset ι} (hs_face : s_face ∈ γ') : s_face.card ≤ n + 1 := by
  classical
  by_contra! hgt
  obtain ⟨τ, hτ_sub, hτ_card⟩ := Finset.exists_subset_card_eq (by omega : n + 2 ≤ s_face.card)
  have hτ_simplex : PreAbstractSimplicialComplex.simplex τ ≤ γ' :=
    PreAbstractSimplicialComplex.simplex_le_iff.mpr fun _ ↦
      γ'.isRelLowerSet_faces.mem_of_le hs_face hτ_sub (Finset.card_pos.mp (by omega))
  obtain ⟨eB⟩ := isSphereSubspace_iff.mp hB
  obtain ⟨eBall⟩ := PreAbstractSimplicialComplex.nonempty_homeomorph_simplex_closedBall
    (A := H) (n := n + 1) hτ_card (hτ_simplex.trans hγ')
  exact not_hasCoveringDimLT_closedBall_euclideanSpace (n + 1)
    ((eBall.hasCoveringDimLT (n + 1)).mp
      ((isClosed_setOf_support_mem (hτ_simplex.trans hγ')).hasCoveringDimLT_of_subset
        (fun _ hx ↦ hτ_simplex hx) ((eB.hasCoveringDimLE n).mpr (hasCoveringDimLE_sphereModel n))))

private lemma diskHomeomorph_of_simplex {ι : Type u} {p : ℕ}
    {H : AbstractSimplicialComplex ι} {s : Finset ι} (hs : s ∈ H) (hsc : s.card = (p + 1) + 1) :
    ∃ eD : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 ≃ₜ
        {x : H.Realization | x.1.support ⊆ s},
      ∀ u, ‖u.1‖ = 1 ↔ (eD u).1.1.support ⊂ s := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_eq_finset (α := Fin (p + 2)) (s := s)
    (by simpa using hsc.symm)
  have hs_img : Finset.univ.image f = s := by rw [← Finset.map_eq_image, hf]
  have hf_mem : Finset.univ.image f ∈ H := hs_img ▸ hs
  let eD := (realizationTopHomeomorphClosedBall (p + 1)).symm.trans
    (realizationTopHomeomorphFace H f hf_mem)
  have heD_set : {x : H.Realization | x.1.support ⊆ Finset.univ.image f} =
      {x : H.Realization | x.1.support ⊆ s} := by simp [hs_img]
  refine ⟨eD.trans (Homeomorph.setCongr heD_set), fun u ↦ ?_⟩
  have hnorm := realizationTopHomeomorphClosedBall_norm_eq_one_iff (p + 1)
    ((realizationTopHomeomorphClosedBall (p + 1)).symm u)
  rw [Homeomorph.apply_symm_apply] at hnorm
  have hval : ((eD.trans (Homeomorph.setCongr heD_set)) u).1.1 =
      Finsupp.mapDomain f ((realizationTopHomeomorphClosedBall (p + 1)).symm u).1 :=
    realizationTopHomeomorphFace_val H f hf_mem _
  have hsupp_eq : ((eD.trans (Homeomorph.setCongr heD_set)) u).1.1.support =
      ((realizationTopHomeomorphClosedBall (p + 1)).symm u).1.support.image f := by
    rw [hval, Finsupp.mapDomain_support_of_injective f.injective]
  have hsub : ((eD.trans (Homeomorph.setCongr heD_set)) u).1.1.support ⊆ s :=
    ((eD.trans (Homeomorph.setCongr heD_set)) u).2
  rw [hnorm, Finset.ssubset_iff_subset_ne, and_iff_right hsub, ne_eq, ne_eq, hsupp_eq, ← hs_img,
    Finset.image_inj f.injective]

private lemma openSimplexChart {V : Type*} {m : ℕ}
    (C : AbstractSimplicialComplex V) {τ : Finset V} (hτ_mem : τ ∈ C)
    (eτ : Fin (m + 1) ≃ τ) :
    ∃ (U_open : Set (EuclideanSpace ℝ (Fin m)))
      (χ : U_open ≃ₜ {z : C.Realization | z.1.support = τ}),
      IsOpen U_open ∧
      (∀ (z : {z : C.Realization | z.1.support = τ}) (i : Fin m),
        (χ.symm z).1 i = z.1.1 (eτ i.castSucc).1) ∧
      (∀ (w : U_open) (i : Fin m), (χ w).1.1 (eτ i.castSucc).1 = w.1 i) ∧
      (∀ (w : U_open), (χ w).1.1 (eτ (Fin.last m)).1 = 1 - ∑ i : Fin m, w.1 i) := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  let U_open : Set E := {w | (∀ i : Fin m, 0 < w i) ∧ ∑ i : Fin m, w i < 1}
  have hcoord_cont : ∀ i : Fin m, Continuous (fun w : E ↦ w i) := fun i ↦
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hU_open : IsOpen U_open := by
    have h1 : IsOpen {w : E | ∀ i : Fin m, 0 < w i} := by
      rw [show {w : E | ∀ i : Fin m, 0 < w i} = ⋂ i : Fin m, {w : E | 0 < w i} by ext; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcoord_cont i)
    exact h1.inter (isOpen_lt (continuous_finsetSum _ fun i _ ↦ hcoord_cont i) continuous_const)
  let v₀ : V := (eτ (Fin.last m)).1
  let v : Fin m → V := fun i ↦ (eτ i.castSucc).1
  let wt : U_open → Fin (m + 1) → ℝ := fun w ↦
    Fin.lastCases (1 - ∑ i : Fin m, w.1 i) (fun i ↦ w.1 i)
  have hwt_last : ∀ w : U_open, wt w (Fin.last m) = 1 - ∑ i : Fin m, w.1 i := fun _ ↦
    Fin.lastCases_last
  have hwt_cast : ∀ (w : U_open) (i : Fin m), wt w i.castSucc = w.1 i := fun _ _ ↦
    Fin.lastCases_castSucc _
  have hwt_pos : ∀ (w : U_open) (k : Fin (m + 1)), 0 < wt w k := fun w k ↦
    Fin.lastCases (motive := fun j ↦ 0 < wt w j)
      (by rw [hwt_last]; exact sub_pos.mpr w.2.2) (fun i ↦ by rw [hwt_cast]; exact w.2.1 i) k
  have hwt_sum : ∀ w : U_open, ∑ k : Fin (m + 1), wt w k = 1 := fun w ↦ by
    rw [Fin.sum_univ_castSucc]; simp_rw [hwt_cast, hwt_last]; ring
  let toCoord : {z : C.Realization | z.1.support = τ} → U_open := fun z ↦
    ⟨WithLp.toLp 2 (fun i : Fin m ↦ z.1.1 (v i)), by
      have hsum : (∑ i : Fin m, z.1.1 (v i)) + z.1.1 v₀ = 1 := by
        have hz_sum := Realization.sum_eq_one C z.1
        rwa [Finsupp.sum, z.2, ← Finset.sum_coe_sort τ, ← eτ.sum_comp,
          Fin.sum_univ_castSucc] at hz_sum
      refine ⟨fun i ↦ Realization.pos_of_mem_support C z.1 (z.2.symm ▸ (eτ i.castSucc).2), ?_⟩
      have hv₀_pos : 0 < z.1.1 v₀ :=
        Realization.pos_of_mem_support C z.1 (z.2.symm ▸ (eτ (Fin.last m)).2)
      change ∑ i : Fin m, z.1.1 (v i) < 1; linarith⟩
  let toSimpFun : U_open → V →₀ ℝ := fun w ↦ ∑ k : Fin (m + 1), Finsupp.single (eτ k).1 (wt w k)
  have htoSimp_apply : ∀ (w : U_open) (a : V),
      toSimpFun w a = if ha : a ∈ τ then wt w (eτ.symm ⟨a, ha⟩) else 0 := fun w a ↦ by
    dsimp [toSimpFun]; rw [Finset.sum_apply']
    by_cases ha : a ∈ τ
    · rw [dite_eq_left ha, Finset.sum_eq_single (eτ.symm ⟨a, ha⟩)]
      · simp
      · intro k _ hk
        exact Finsupp.single_eq_of_ne (fun h ↦ hk (eτ.symm_apply_eq.mpr (Subtype.ext h)).symm)
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [dite_eq_right ha]
      exact Finset.sum_eq_zero fun k _ ↦
        Finsupp.single_eq_of_ne (fun h ↦ ha (h ▸ (eτ k).2))
  have htoSimp_mem : ∀ w : U_open,
      toSimpFun w ∈ convexHull ℝ ((fun v : V ↦ Finsupp.single v (1 : ℝ)) '' (τ : Set V)) :=
    fun w ↦ by
      rw [mem_standardSimplex_iff]
      refine ⟨fun a ↦ ?_, ?_, fun a ha ↦ ?_⟩
      · rw [htoSimp_apply]; split_ifs with h
        · exact (hwt_pos w (eτ.symm ⟨a, h⟩)).le
        · exact le_rfl
      · change ∑ a ∈ (toSimpFun w).support, toSimpFun w a = 1
        have hsupp : (toSimpFun w).support = τ := by
          ext a; rw [Finsupp.mem_support_iff, htoSimp_apply]
          by_cases ha : a ∈ τ
          · simp only [ha, ↓reduceDIte, iff_true]; exact (hwt_pos w _).ne'
          · simp [ha]
        rw [hsupp, ← Finset.sum_coe_sort τ, ← eτ.sum_comp]
        have hterm : ∀ k : Fin (m + 1), toSimpFun w (eτ k).1 = wt w k := fun k ↦ by
          rw [htoSimp_apply, dite_eq_left (eτ k).2]; congr 1; simp
        simp_rw [hterm]; exact hwt_sum w
      · rw [Finsupp.mem_support_iff, htoSimp_apply] at ha; by_contra hna; simp [hna] at ha
  let fromCoord : U_open → {z : C.Realization | z.1.support = τ} := fun w ↦
    ⟨faceInclusion C ⟨τ, hτ_mem⟩ ⟨toSimpFun w, by
      change toSimpFun w ∈ convexHull ℝ (Finset.image (fun v : V ↦ Finsupp.single v (1 : ℝ)) τ)
      rw [Finset.coe_image]; exact htoSimp_mem w⟩, by
      ext a; rw [faceInclusion_val, Finsupp.mem_support_iff, htoSimp_apply]
      by_cases ha : a ∈ τ
      · simp only [ha, ↓reduceDIte, iff_true]; exact (hwt_pos w _).ne'
      · simp [ha]⟩
  have hcont_to : Continuous toCoord := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (continuous_apply (v i)).comp ((continuous_realization_coe C).comp continuous_subtype_val))) _
  have hcont_from : Continuous fromCoord := by
    refine Continuous.subtype_mk ((continuous_faceInclusion C ⟨τ, hτ_mem⟩).comp
      (continuous_induced_rng.mpr (continuous_pi fun a ↦ ?_))) _
    change Continuous (fun w : U_open ↦ toSimpFun w a); simp_rw [htoSimp_apply]
    by_cases ha : a ∈ τ
    · simp only [ha, ↓reduceDIte]
      have hc : Continuous (fun w : U_open ↦ (w.1 : Fin m → ℝ)) :=
        (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
      refine Fin.lastCases (motive := fun k ↦ Continuous (fun w : U_open ↦ wt w k)) ?_
        (fun i ↦ ?_) (eτ.symm ⟨a, ha⟩)
      · simp_rw [hwt_last]
        exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp hc)
      · simp_rw [hwt_cast]; exact (continuous_apply i).comp hc
    · simp only [ha, ↓reduceDIte]; exact continuous_const
  let χ : U_open ≃ₜ {z : C.Realization | z.1.support = τ} :=
    { toFun := fromCoord, invFun := toCoord
      left_inv := fun w ↦ by
        apply Subtype.ext; ext i
        change (faceInclusion C ⟨τ, hτ_mem⟩ ⟨toSimpFun w, _⟩).1 (v i) = w.1 i
        rw [faceInclusion_val, htoSimp_apply, dite_eq_left (eτ i.castSucc).2]
        have heq : eτ.symm ⟨v i, (eτ i.castSucc).2⟩ = i.castSucc := eτ.injective (by simp [v])
        rw [heq]; exact hwt_cast w i
      right_inv := fun z ↦ by
        apply Subtype.ext; apply Subtype.ext; ext a
        change (faceInclusion C ⟨τ, hτ_mem⟩ ⟨toSimpFun (toCoord z), _⟩).1 a = z.1.1 a
        rw [faceInclusion_val, htoSimp_apply]
        by_cases ha : a ∈ τ
        · rw [dite_eq_left ha]
          refine Fin.lastCases (motive := fun k ↦ eτ.symm ⟨a, ha⟩ = k → _) ?_ (fun i ↦ ?_)
            (eτ.symm ⟨a, ha⟩) rfl
          · intro hk
            have ha_eq : a = v₀ := by simpa [v₀] using congrArg (fun x ↦ (eτ x).1) hk
            have hz_sum := Realization.sum_eq_one C z.1
            rw [Finsupp.sum, z.2, ← Finset.sum_coe_sort τ, ← eτ.sum_comp,
              Fin.sum_univ_castSucc] at hz_sum
            rw [hk, hwt_last]; change 1 - ∑ i : Fin m, z.1.1 (v i) = z.1.1 a; rw [ha_eq]; linarith
          · intro hk
            have ha_eq : a = v i := by simpa [v] using congrArg (fun x ↦ (eτ x).1) hk
            rw [hk, hwt_cast]; change z.1.1 (v i) = z.1.1 a; rw [ha_eq]
        · rw [dite_eq_right ha]; exact (Finsupp.notMem_support_iff.mp (fun h ↦ ha (z.2 ▸ h))).symm
      continuous_toFun := hcont_from, continuous_invFun := hcont_to }
  have hev : ∀ (w : U_open) (k : Fin (m + 1)), (χ w).1.1 (eτ k).1 = wt w k := fun w k ↦ by
    change (faceInclusion C ⟨τ, hτ_mem⟩ ⟨toSimpFun w, _⟩).1 (eτ k).1 = wt w k
    rw [faceInclusion_val, htoSimp_apply, dite_eq_left (eτ k).2]; congr 1; simp
  exact ⟨U_open, χ, hU_open, fun _ _ ↦ rfl, fun w i ↦ (hev w i.castSucc).trans (hwt_cast w i),
    fun w ↦ (hev w (Fin.last m)).trans (hwt_last w)⟩

private lemma barycentric_sum_affine {V E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {τ : Finset V} (eτ : Fin (m + 1) ≃ τ) {f : V →₀ ℝ} (hf : f.support = τ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, f (eτ i.castSucc).1 = w i)
    (hlast : f (eτ (Fin.last m)).1 = 1 - ∑ i : Fin m, w i) (q : V → E) :
    ∑ a ∈ f.support, f a • q a =
      q (eτ (Fin.last m)).1 +
        ∑ i : Fin m, w i • (q (eτ i.castSucc).1 - q (eτ (Fin.last m)).1) := by
  rw [hf, ← Finset.sum_coe_sort τ, ← eτ.sum_comp, Fin.sum_univ_castSucc]
  simp_rw [hw, hlast, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
  abel

private lemma affineLinear_range_eq_vectorSpan {m d : ℕ} {v₀ : EuclideanSpace ℝ (Fin d)}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} {τ_pts : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hv₀ : τ_pts (Fin.last m) = v₀) (hv : ∀ i : Fin m, τ_pts i.castSucc = v i) :
    LinearMap.range (LinearMap.lsum ℝ (fun _ : Fin m ↦ ℝ) ℝ
      (fun i : Fin m ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (v i - v₀)) ∘ₗ
      (EuclideanSpace.equiv (Fin m) ℝ).toLinearMap) =
      vectorSpan ℝ (Set.range τ_pts) := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.lsum ℝ (fun _ : Fin m ↦ ℝ) ℝ
      (fun i : Fin m ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (v i - v₀)) ∘ₗ
      (EuclideanSpace.equiv (Fin m) ℝ).toLinearMap
  change LinearMap.range L = vectorSpan ℝ (Set.range τ_pts)
  have hL_apply : ∀ w : EuclideanSpace ℝ (Fin m), L w = ∑ i : Fin m, w i • (v i - v₀) := fun w ↦ by
    simp [L, LinearMap.lsum_apply]
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    rw [hL_apply]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [← hv i, ← hv₀]; exact vsub_mem_vectorSpan ℝ ⟨i.castSucc, rfl⟩ ⟨Fin.last m, rfl⟩
  · rw [vectorSpan_eq_span_vsub_set_right ℝ (⟨Fin.last m, hv₀⟩ : v₀ ∈ Set.range τ_pts),
      Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change τ_pts (Fin.last m) -ᵥ v₀ ∈ LinearMap.range L
      rw [hv₀, vsub_self]; exact Submodule.zero_mem _
    · refine ⟨EuclideanSpace.single i 1, ?_⟩
      rw [hL_apply, Finset.sum_eq_single i]
      · simp [hv i]
      · intro j _ hji; simp [EuclideanSpace.single, hji]
      · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma zmod2_neg_eq_self (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

private lemma intCast_zmod2_eq_one_of_eq_one_or_neg_one {d : ℤ} (h : d = 1 ∨ d = -1) :
    (d : ZMod 2) = 1 := by
  rcases h with rfl | rfl
  · rfl
  · rw [Int.cast_neg, Int.cast_one, zmod2_neg_eq_self]

private lemma isOpenEmbedding_domRestrict_comp_homeomorph {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Set X} {V : Set Y} (hU : IsOpen U)
    (e : U ≃ₜ V) {f : X → Z} {g : Y → Z} (hfg : ∀ u : U, f u.1 = g (e u).1)
    {W : Set Y} (hW_open : IsOpen W) (hWV : W ⊆ V)
    (hg : Topology.IsOpenEmbedding (W.domRestrict g)) :
    let U₀ : Set X := Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' W))
    IsOpen U₀ ∧ Topology.IsOpenEmbedding (U₀.domRestrict f) := by
  intro U₀
  have hU₀_open : IsOpen U₀ := hU.isOpenMap_subtype_val _
    ((hW_open.preimage continuous_subtype_val).preimage e.continuous)
  let incl : U₀ → W := fun x ↦ ⟨(e ⟨x.1, let ⟨u, _, hu⟩ := x.2; hu ▸ u.2⟩).1, by
    obtain ⟨u, hu, hux⟩ := x.2
    have hu_eq : (⟨x.1, hux ▸ u.2⟩ : U) = u := Subtype.ext hux.symm
    change (e ⟨x.1, hux ▸ u.2⟩).1 ∈ W; rw [hu_eq]; exact hu⟩
  let e_sub : U₀ ≃ₜ W :=
    { toFun := incl
      invFun := fun y ↦ ⟨(e.symm ⟨y.1, hWV y.2⟩).1, ⟨e.symm ⟨y.1, hWV y.2⟩, by
        change (e (e.symm ⟨y.1, hWV y.2⟩)).1 ∈ W; rw [e.apply_symm_apply]; exact y.2, rfl⟩⟩
      left_inv := fun x ↦ by
        obtain ⟨x_val, ⟨u, hu, hux⟩⟩ := x; apply Subtype.ext; dsimp [incl]
        have hu_eq : (⟨x_val, hux ▸ u.2⟩ : U) = u := Subtype.ext hux.symm
        have he_sub : (⟨(e ⟨x_val, hux ▸ u.2⟩).1,
            hWV (incl ⟨x_val, ⟨u, hu, hux⟩⟩).2⟩ : V) = e u :=
          Subtype.ext (congrArg (fun v : V ↦ v.1) (congrArg e hu_eq))
        change ((e.symm ⟨(e ⟨x_val, hux ▸ u.2⟩).1, _⟩ : U) : X) = x_val
        rw [he_sub, e.symm_apply_apply]; exact hux
      right_inv := fun y ↦ by
        apply Subtype.ext; dsimp [incl]
        have hu_eq : (⟨(e.symm ⟨y.1, hWV y.2⟩).1, (e.symm ⟨y.1, hWV y.2⟩).2⟩ : U) =
            e.symm ⟨y.1, hWV y.2⟩ := Subtype.ext rfl
        change ((e ⟨(e.symm ⟨y.1, hWV y.2⟩).1, _⟩ : V) : Y) = y.1
        rw [hu_eq, e.apply_symm_apply]
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (e.continuous.comp (Continuous.subtype_mk
          continuous_subtype_val _))) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (e.symm.continuous.comp (Continuous.subtype_mk
          continuous_subtype_val _))) _ }
  have hcomp : U₀.domRestrict f = W.domRestrict g ∘ e_sub := by
    funext x; obtain ⟨u, _, hux⟩ := x.2; change f x.1 = g (incl x).1
    have hu_eq : (⟨x.1, hux ▸ u.2⟩ : U) = u := Subtype.ext hux.symm
    have hx_eq : x.1 = u.1 := hux.symm
    rw [hx_eq, hfg u]; exact congrArg g (congrArg (fun v : V ↦ v.1) (congrArg e hu_eq.symm))
  exact ⟨hU₀_open, hcomp ▸ hg.comp e_sub.isOpenEmbedding⟩

private lemma ncard_biUnion_finset_of_pairwiseDisjoint {α β : Type*}
    {s : Finset α} {f : α → Set β} (hfin : ∀ a ∈ s, (f a).Finite)
    (hdisj : (s : Set α).PairwiseDisjoint f) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  let t : α → Finset β := fun a ↦ if h : a ∈ s then (hfin a h).toFinset else ∅
  have hbi : (s.biUnion t).card = ∑ a ∈ s, (t a).card := Finset.card_biUnion fun a ha b hb hab ↦
    Finset.disjoint_iff_ne.mpr fun x hx y hy hxy ↦
      Set.disjoint_left.mp (hdisj ha hb hab)
        (show x ∈ f a by simpa [t, Finset.mem_coe.mp ha] using hx)
        (hxy ▸ show y ∈ f b by simpa [t, Finset.mem_coe.mp hb] using hy)
  have hset : (⋃ a ∈ s, f a) = ↑(s.biUnion t) := by
    ext z; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨fun ⟨a, ha, hz⟩ ↦ ⟨a, ha, by simpa [t, ha] using hz⟩,
      fun ⟨a, ha, hz⟩ ↦ ⟨a, ha, by simpa [t, ha] using hz⟩⟩
  rw [hset, Set.ncard_coe_finset, hbi]
  exact Finset.sum_congr rfl fun a ha ↦ by
    simp only [t, dite_eq_left ha, Set.ncard_eq_toFinset_card _ (hfin a ha)]

private def ballSimplexInteriorHomeomorph {ι : Type u} {p : ℕ}
    {H : AbstractSimplicialComplex ι} {s : Finset ι}
    (eD : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 ≃ₜ
      {x : H.Realization | x.1.support ⊆ s})
    (heD_int : ∀ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1,
      ‖u.1‖ < 1 ↔ (eD u).1.1.support = s) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 ≃ₜ
      {x : H.Realization | x.1.support = s} :=
  let toCb : Metric.ball (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 :=
    fun u ↦ ⟨u.1, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp u.2).le⟩
  let toSub : {x : H.Realization | x.1.support = s} → {x : H.Realization | x.1.support ⊆ s} :=
    fun x ↦ ⟨x.1, x.2.subset⟩
  have hinv : ∀ x : {x : H.Realization | x.1.support = s},
      (eD.symm (toSub x)).1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 := fun x ↦ by
    rw [mem_ball_zero_iff, heD_int]
    exact (congrArg (fun y : {z : H.Realization | z.1.support ⊆ s} ↦ y.1.1.support)
      (eD.apply_symm_apply _)).trans x.2
  { toFun := fun u ↦ ⟨(eD (toCb u)).1, (heD_int (toCb u)).mp (mem_ball_zero_iff.mp u.2)⟩
    invFun := fun x ↦ ⟨(eD.symm (toSub x)).1, hinv x⟩
    left_inv := fun u ↦ Subtype.ext <| by
      change (eD.symm (eD (toCb u))).1 = u.1; rw [eD.symm_apply_apply]
    right_inv := fun x ↦ Subtype.ext <| by
      change (eD (eD.symm (toSub x))).1 = x.1; rw [eD.apply_symm_apply]
    continuous_toFun := (continuous_subtype_val.comp (eD.continuous.comp
      (continuous_subtype_val.subtype_mk fun u : Metric.ball (0 : _) 1 ↦
        mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp u.2).le))).subtype_mk
      fun u ↦ (heD_int (toCb u)).mp (mem_ball_zero_iff.mp u.2)
    continuous_invFun := (continuous_subtype_val.comp (eD.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun x : {x : H.Realization | x.1.support = s} ↦
        x.2.subset))).subtype_mk hinv }

private lemma exists_affine_transition_on_simplex {ι : Type u} {p : ℕ}
    {H : AbstractSimplicialComplex ι} {s : Finset ι}
    (S : SimplicialSubdivision H) {z₁₀ : S.complex.Realization}
    (hx₀_supp : (S.homeomorph z₁₀).1.support = s)
    (U_sub₁ U_s : Set (EuclideanSpace ℝ (Fin (p + 1))))
    (χ_sub₁ : U_sub₁ ≃ₜ {z : S.complex.Realization | z.1.support = z₁₀.1.support})
    (χ_s : U_s ≃ₜ {z : H.Realization | z.1.support = s})
    (hU_sub₁_open : IsOpen U_sub₁)
    (eτ₁ : Fin (p + 2) ≃ z₁₀.1.support) (es : Fin (p + 2) ≃ s)
    (hχ_s_symm : ∀ (z : {z : H.Realization | z.1.support = s}) (i : Fin (p + 1)),
      (χ_s.symm z).1 i = z.1.1 (es i.castSucc).1)
    (hχ_sub₁_w : ∀ (w : U_sub₁) (i : Fin (p + 1)),
      (χ_sub₁ w).1.1 (eτ₁ i.castSucc).1 = w.1 i)
    (hχ_sub₁_last : ∀ (w : U_sub₁),
      (χ_sub₁ w).1.1 (eτ₁ (Fin.last (p + 1))).1 = 1 - ∑ i : Fin (p + 1), w.1 i) :
    ∃ (eT : EuclideanSpace ℝ (Fin (p + 1)) ≃ₜ EuclideanSpace ℝ (Fin (p + 1))),
      ∀ (w : U_sub₁), ∃ h : (S.homeomorph (χ_sub₁ w).1).1.support = s,
        eT w.1 = (χ_s.symm ⟨S.homeomorph (χ_sub₁ w).1, h⟩).1 := by
  classical
  let E_u := EuclideanSpace ℝ (Fin (p + 1))
  have hτ₁_union : z₁₀.1.support.biUnion (fun a ↦ (S.vertexPos a).1.support) = s := by
    rw [← S.support_homeomorph]; exact hx₀_supp
  have hsupp_s : ∀ w : U_sub₁, (S.homeomorph (χ_sub₁ w).1).1.support = s := fun w ↦ by
    rw [S.support_homeomorph, (χ_sub₁ w).2, hτ₁_union]
  let w₁₀ : U_sub₁ := χ_sub₁.symm ⟨z₁₀, rfl⟩
  let ψ_sub : U_sub₁ → U_s := fun w ↦ χ_s.symm ⟨S.homeomorph (χ_sub₁ w).1, hsupp_s w⟩
  have hψ_inj : Function.Injective ψ_sub := fun _ _ h ↦
    χ_sub₁.injective (Subtype.ext (S.homeomorph.injective
      (congrArg Subtype.val (χ_s.symm.injective h))))
  let c₀ : Fin (p + 1) → ℝ := fun i ↦
    (S.vertexPos (eτ₁ (Fin.last (p + 1))).1).1 (es i.castSucc).1
  let M_ij : Fin (p + 1) → Fin (p + 1) → ℝ := fun i j ↦
    (S.vertexPos (eτ₁ j.castSucc).1).1 (es i.castSucc).1 - c₀ i
  let L_T : E_u →ₗ[ℝ] E_u :=
    (EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm.toLinearMap ∘ₗ
      (LinearMap.pi fun i : Fin (p + 1) ↦
        LinearMap.lsum ℝ (fun _ : Fin (p + 1) ↦ ℝ) ℝ
          (fun j : Fin (p + 1) ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (M_ij i j))) ∘ₗ
      (EuclideanSpace.equiv (Fin (p + 1)) ℝ).toLinearMap
  have hT_formula : ∀ w : U_sub₁, WithLp.toLp 2 c₀ + L_T w.1 = (ψ_sub w).1 := fun w ↦ by
    ext i
    rw [hχ_s_symm ⟨S.homeomorph (χ_sub₁ w).1, hsupp_s w⟩ i, S.homeomorph_val,
      barycentric_sum_affine eτ₁ (χ_sub₁ w).2 (hχ_sub₁_w w) (hχ_sub₁_last w)
        (fun a ↦ (S.vertexPos a).1)]
    change c₀ i + L_T w.1 i = _
    simp [L_T, LinearMap.lsum_apply, Finsupp.add_apply, Finset.sum_apply', c₀, M_ij]; rfl
  have hL_T_inj : Function.Injective L_T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro d hd; rw [LinearMap.mem_ker] at hd
    by_contra hd0
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_sub₁_open w₁₀.1 w₁₀.2
    let t : ℝ := (r / 2) / ‖d‖
    have ht_pos : 0 < t := div_pos (half_pos hr_pos) (norm_pos_iff.mpr hd0)
    have hw₁_mem : w₁₀.1 + t • d ∈ U_sub₁ := hr_ball <| by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]; rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd0)]; linarith
    have hTeq : (ψ_sub ⟨w₁₀.1 + t • d, hw₁_mem⟩).1 = (ψ_sub w₁₀).1 := by
      rw [← hT_formula, ← hT_formula, map_add, map_smul, hd, smul_zero, add_zero]
    have htd0 : t • d = 0 := add_left_cancel
      ((congrArg Subtype.val (hψ_inj (Subtype.ext hTeq))).trans (add_zero w₁₀.1).symm)
    exact hd0 ((smul_eq_zero.mp htd0).resolve_left ht_pos.ne')
  exact ⟨(LinearEquiv.ofInjectiveEndo L_T hL_T_inj).toContinuousLinearEquiv.toHomeomorph.trans
    (Homeomorph.addLeft (WithLp.toLp 2 c₀)), fun w ↦ ⟨hsupp_s w, hT_formula w⟩⟩

private lemma exists_reparam_ball_affine_on_simplex {ι : Type u} {p : ℕ}
    {H : AbstractSimplicialComplex ι} {s : Finset ι} (hs : s ∈ H) (hsc : s.card = (p + 1) + 1)
    {eD : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 ≃ₜ
      {x : H.Realization | x.1.support ⊆ s}}
    (heD_int : ∀ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1,
      ‖u.1‖ < 1 ↔ (eD u).1.1.support = s)
    {φ : H.Realization → EuclideanSpace ℝ (Fin (2 * (p + 1)))}
    {Φ_φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin (2 * (p + 1)))}
    (hΦ_φ_le : ∀ u : EuclideanSpace ℝ (Fin (p + 1)), ∀ hu : ‖u‖ ≤ 1,
      Φ_φ u = φ (eD ⟨u, mem_closedBall_zero_iff.mpr hu⟩).1)
    (S : SimplicialSubdivision H)
    (hS_aff : ∀ x : S.complex.Realization,
      φ (S.homeomorph x) = ∑ a ∈ x.1.support, x.1 a • φ (S.vertexPos a))
    {u₀ : EuclideanSpace ℝ (Fin (p + 1))} (hu₀_lt : ‖u₀‖ < 1)
    (hcτ₁ : (S.homeomorph.symm (eD ⟨u₀, mem_closedBall_zero_iff.mpr hu₀_lt.le⟩).1).1.support.card =
      (p + 1) + 1) :
    ∃ (W_u U_u : Set (EuclideanSpace ℝ (Fin (p + 1)))) (_ : IsOpen W_u) (_ : IsOpen U_u)
      (h0_Wu : (0 : EuclideanSpace ℝ (Fin (p + 1))) ∈ W_u)
      (_ : W_u ⊆ Metric.ball 0 1) (_ : U_u ⊆ Metric.ball 0 1)
      (hu₀_Uu : u₀ ∈ U_u) (θ_u : W_u ≃ₜ U_u)
      (A_aff : EuclideanSpace ℝ (Fin (p + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (2 * (p + 1)))),
      θ_u ⟨0, h0_Wu⟩ = ⟨u₀, hu₀_Uu⟩ ∧ (∀ u' : W_u, Φ_φ (θ_u u').1 = A_aff u'.1) ∧
      LinearMap.range A_aff.linear =
        vectorSpan ℝ (Set.range fun a :
          (S.homeomorph.symm (eD ⟨u₀, mem_closedBall_zero_iff.mpr hu₀_lt.le⟩).1).1.support ↦
            φ (S.vertexPos a.1)) := by
  classical
  let E_u := EuclideanSpace ℝ (Fin (p + 1))
  let x₀ : H.Realization := (eD ⟨u₀, mem_closedBall_zero_iff.mpr hu₀_lt.le⟩).1
  have hx₀_supp : x₀.1.support = s := (heD_int _).mp hu₀_lt
  set z₁₀ := S.homeomorph.symm x₀; set τ₁ := z₁₀.1.support
  let eτ₁ : Fin (p + 2) ≃ τ₁ := (Finset.equivFinOfCardEq hcτ₁).symm
  let es : Fin (p + 2) ≃ s := (Finset.equivFinOfCardEq hsc).symm
  obtain ⟨U_sub₁, χ_sub₁, hU_sub₁_open, _, hχ_sub₁_w, hχ_sub₁_last⟩ :=
    openSimplexChart S.complex (support_mem S.complex z₁₀) eτ₁
  obtain ⟨U_s, χ_s, _, hχ_s_symm, _, _⟩ := openSimplexChart H hs es
  obtain ⟨eT, heT⟩ := exists_affine_transition_on_simplex S
    (by rw [S.homeomorph.apply_symm_apply]; exact hx₀_supp) U_sub₁ U_s χ_sub₁ χ_s hU_sub₁_open
    eτ₁ es hχ_s_symm hχ_sub₁_w hχ_sub₁_last
  let w₁₀ : U_sub₁ := χ_sub₁.symm ⟨z₁₀, rfl⟩
  let W_u : Set E_u := ((· + w₁₀.1) ⁻¹' U_sub₁) ∩ Metric.ball 0 1
  have hW_u_open : IsOpen W_u :=
    (hU_sub₁_open.preimage (continuous_id.add continuous_const)).inter Metric.isOpen_ball
  have h0_Wu : (0 : E_u) ∈ W_u :=
    ⟨by change 0 + w₁₀.1 ∈ U_sub₁; rw [zero_add]; exact w₁₀.2, Metric.mem_ball_self zero_lt_one⟩
  let Θ_global : E_u ≃ₜ E_u := (Homeomorph.addRight w₁₀.1).trans eT
  let eD_int := ballSimplexInteriorHomeomorph eD heD_int
  have heD_int_val : ∀ u : Metric.ball (0 : E_u) 1,
      (eD_int u).1 = (eD ⟨u.1, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp u.2).le⟩).1 :=
    fun _ ↦ rfl
  let Φ_int : Metric.ball (0 : E_u) 1 → E_u := fun u ↦ Θ_global.symm (χ_s.symm (eD_int u)).1
  let U_u : Set E_u := Subtype.val '' (Φ_int ⁻¹' W_u)
  have hU_u_open : IsOpen U_u := Metric.isOpen_ball.isOpenMap_subtype_val _
    (hW_u_open.preimage (Θ_global.symm.continuous.comp
      (continuous_subtype_val.comp (χ_s.symm.continuous.comp eD_int.continuous))))
  have hΘ0 : Θ_global 0 = (χ_s.symm ⟨x₀, hx₀_supp⟩).1 := by
    obtain ⟨h0s, h0eq⟩ := heT w₁₀
    change eT (0 + w₁₀.1) = _; rw [zero_add, h0eq]
    refine congrArg (fun y ↦ (χ_s.symm y).1) (Subtype.ext ?_)
    change S.homeomorph (χ_sub₁ (χ_sub₁.symm ⟨z₁₀, rfl⟩)).1 = x₀
    rw [congrArg Subtype.val (χ_sub₁.apply_symm_apply _), S.homeomorph.apply_symm_apply]
  have heD_u₀ : eD_int ⟨u₀, mem_ball_zero_iff.mpr hu₀_lt⟩ = ⟨x₀, hx₀_supp⟩ :=
    Subtype.ext (heD_int_val _)
  have hu₀_Uu : u₀ ∈ U_u := ⟨⟨u₀, mem_ball_zero_iff.mpr hu₀_lt⟩, by
    change Θ_global.symm (χ_s.symm (eD_int ⟨u₀, mem_ball_zero_iff.mpr hu₀_lt⟩)).1 ∈ W_u
    rw [heD_u₀, ← hΘ0, Θ_global.symm_apply_apply]; exact h0_Wu, rfl⟩
  have hmem_Us : ∀ u' : W_u, Θ_global u'.1 ∈ U_s := fun u' ↦ by
    obtain ⟨_, heq'⟩ := heT ⟨u'.1 + w₁₀.1, u'.2.1⟩
    change eT (u'.1 + w₁₀.1) ∈ U_s; rw [heq']; exact (χ_s.symm _).2
  have hUu_ball : ∀ u : U_u, u.1 ∈ Metric.ball (0 : E_u) 1 := fun u ↦
    let ⟨ub, _, hubeq⟩ := u.2; hubeq ▸ ub.2
  have hθ_to : ∀ u' : W_u, (eD_int.symm (χ_s ⟨Θ_global u'.1, hmem_Us u'⟩)).1 ∈ U_u := fun u' ↦
    ⟨eD_int.symm (χ_s ⟨Θ_global u'.1, hmem_Us u'⟩), by
      change Θ_global.symm (χ_s.symm (eD_int (eD_int.symm (χ_s _)))).1 ∈ W_u
      rw [eD_int.apply_symm_apply, χ_s.symm_apply_apply, Θ_global.symm_apply_apply]; exact u'.2,
      rfl⟩
  have hθ_inv : ∀ u : U_u, Φ_int ⟨u.1, hUu_ball u⟩ ∈ W_u := fun u ↦ by
    rcases u.2 with ⟨ub, hub, hubeq⟩
    exact (congrArg Φ_int (Subtype.ext hubeq.symm : (⟨u.1, hUu_ball u⟩ : Metric.ball (0 : E_u) 1) =
      ub)).symm ▸ hub
  let θ_u : W_u ≃ₜ U_u :=
    { toFun := fun u' ↦ ⟨(eD_int.symm (χ_s ⟨Θ_global u'.1, hmem_Us u'⟩)).1, hθ_to u'⟩
      invFun := fun u ↦ ⟨Φ_int ⟨u.1, hUu_ball u⟩, hθ_inv u⟩
      left_inv := fun u' ↦ Subtype.ext <| by
        dsimp only [Φ_int]; set y_s : U_s := ⟨Θ_global u'.1, hmem_Us u'⟩
        have h1 : (⟨(eD_int.symm (χ_s y_s)).1, _⟩ : Metric.ball (0 : E_u) 1) =
            eD_int.symm (χ_s y_s) := Subtype.ext rfl
        rw [h1, eD_int.apply_symm_apply, χ_s.symm_apply_apply, Θ_global.symm_apply_apply]
      right_inv := fun u ↦ Subtype.ext <| by
        obtain ⟨ub, _, hubeq⟩ := u.2; dsimp only [Φ_int]
        have hub_eq : (⟨u.1, hUu_ball u⟩ : Metric.ball (0 : E_u) 1) = ub := Subtype.ext hubeq.symm
        have harg : Θ_global (Θ_global.symm (χ_s.symm (eD_int ⟨u.1, hUu_ball u⟩)).1) =
            (χ_s.symm (eD_int ub)).1 := by rw [hub_eq, Θ_global.apply_symm_apply]
        exact (congrArg (fun y : U_s ↦ (eD_int.symm (χ_s y)).1)
          (Subtype.ext harg : (⟨_, harg ▸ (χ_s.symm (eD_int ub)).2⟩ : U_s) =
            χ_s.symm (eD_int ub))).trans
          (by rw [χ_s.apply_symm_apply, eD_int.symm_apply_apply]; exact hubeq)
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (eD_int.symm.continuous.comp (χ_s.continuous.comp
          (Continuous.subtype_mk (Θ_global.continuous.comp continuous_subtype_val) hmem_Us)))) hθ_to
      continuous_invFun := Continuous.subtype_mk
        ((Θ_global.symm.continuous.comp (continuous_subtype_val.comp
          (χ_s.symm.continuous.comp eD_int.continuous))).comp
          (Continuous.subtype_mk continuous_subtype_val hUu_ball)) hθ_inv }
  let q_base := φ (S.vertexPos (eτ₁ (Fin.last (p + 1))).1)
  let q_dir : Fin (p + 1) → EuclideanSpace ℝ (Fin (2 * (p + 1))) := fun j ↦
    φ (S.vertexPos (eτ₁ j.castSucc).1) - q_base
  let L_A : E_u →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * (p + 1))) :=
    LinearMap.lsum ℝ (fun _ : Fin (p + 1) ↦ ℝ) ℝ
      (fun j : Fin (p + 1) ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (q_dir j)) ∘ₗ
      (EuclideanSpace.equiv (Fin (p + 1)) ℝ).toLinearMap
  let A_aff : E_u →ᵃ[ℝ] EuclideanSpace ℝ (Fin (2 * (p + 1))) :=
    ⟨fun u' ↦ (q_base + L_A w₁₀.1) + L_A u', L_A, fun _ _ ↦ by simp; abel⟩
  refine ⟨W_u, U_u, hW_u_open, hU_u_open, h0_Wu, Set.inter_subset_right,
    fun u hu ↦ hUu_ball ⟨u, hu⟩, hu₀_Uu, θ_u, A_aff, ?_, ?_, ?_⟩
  · apply Subtype.ext
    have hys : (⟨Θ_global 0, hΘ0 ▸ (χ_s.symm ⟨x₀, hx₀_supp⟩).2⟩ : U_s) =
        χ_s.symm ⟨x₀, hx₀_supp⟩ := Subtype.ext hΘ0
    change (eD_int.symm (χ_s ⟨Θ_global 0, _⟩)).1 = u₀; rw [hys, χ_s.apply_symm_apply, ← heD_u₀]
    exact congrArg Subtype.val (eD_int.symm_apply_apply ⟨u₀, mem_ball_zero_iff.mpr hu₀_lt⟩)
  · intro u'
    have hu_lt1 : ‖(θ_u u').1‖ < 1 := mem_ball_zero_iff.mp (eD_int.symm _).2
    rw [hΦ_φ_le (θ_u u').1 hu_lt1.le]
    have heD_eq : (eD ⟨(θ_u u').1, mem_closedBall_zero_iff.mpr hu_lt1.le⟩).1 =
        S.homeomorph (χ_sub₁ ⟨u'.1 + w₁₀.1, u'.2.1⟩).1 := by
      obtain ⟨hs', heq'⟩ := heT ⟨u'.1 + w₁₀.1, u'.2.1⟩
      have hys : (⟨Θ_global u'.1, hmem_Us u'⟩ : U_s) =
          χ_s.symm ⟨S.homeomorph (χ_sub₁ ⟨u'.1 + w₁₀.1, u'.2.1⟩).1, hs'⟩ := Subtype.ext heq'
      refine (heD_int_val (eD_int.symm (χ_s ⟨Θ_global u'.1, hmem_Us u'⟩))).symm.trans ?_
      rw [eD_int.apply_symm_apply, hys]; exact congrArg Subtype.val (χ_s.apply_symm_apply _)
    rw [heD_eq, hS_aff, barycentric_sum_affine eτ₁ (χ_sub₁ ⟨u'.1 + w₁₀.1, u'.2.1⟩).2
      (hχ_sub₁_w ⟨u'.1 + w₁₀.1, u'.2.1⟩) (hχ_sub₁_last ⟨u'.1 + w₁₀.1, u'.2.1⟩)
      (fun a ↦ φ (S.vertexPos a))]
    have hL_ev : ∀ v : E_u, L_A v = ∑ j : Fin (p + 1), v j • q_dir j := fun v ↦ by
      simp [L_A, LinearMap.lsum_apply]; rfl
    change q_base + ∑ j : Fin (p + 1), (u'.1 j + w₁₀.1 j) • q_dir j =
      (q_base + L_A w₁₀.1) + L_A u'.1
    rw [hL_ev, hL_ev]; simp only [add_smul, Finset.sum_add_distrib]; abel
  · rw [← eτ₁.surjective.range_comp (fun a : τ₁ ↦ φ (S.vertexPos a.1))]
    exact affineLinear_range_eq_vectorSpan rfl (fun _ ↦ rfl)

private lemma isLocalHomeomorphOn_linkingConeMap_of_genericPLImmersion {ι : Type u}
    {p : ℕ} {H : AbstractSimplicialComplex ι}
    {s : Finset ι} (hs : s ∈ H) (hsc : s.card = (p + 1) + 1)
    {γ' : PreAbstractSimplicialComplex ι} (hγ' : γ' ≤ H.toPreAbstractSimplicialComplex)
    (hdisj_s : ∀ s_face ∈ γ', Disjoint s s_face)
    (hB_sph : IsSphereSubspace (p + 1) {x : H.Realization | x.1.support ∈ γ'})
    {eD : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 ≃ₜ
      {x : H.Realization | x.1.support ⊆ s}}
    (heD_int : ∀ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1,
      ‖u.1‖ < 1 ↔ (eD u).1.1.support = s)
    (eB_dom : {x : H.Realization | x.1.support ∈ γ'} ≃ₜ SphereModel (p + 1))
    {φ : H.Realization → EuclideanSpace ℝ (Fin (2 * (p + 1)))}
    (hφ : IsGenericPLImmersion (p + 1) H φ)
    {Φ_φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin (2 * (p + 1)))}
    (hΦ_φ_cont : Continuous Φ_φ)
    (hΦ_φ_le : ∀ u : EuclideanSpace ℝ (Fin (p + 1)), ∀ hu : ‖u‖ ≤ 1,
      Φ_φ u = φ (eD ⟨u, mem_closedBall_zero_iff.mpr hu⟩).1)
    (hβ_φ_cont : Continuous (fun y : SphereModel (p + 1) ↦ φ (eB_dom.symm y).1))
    (hdisj_φ : Disjoint (Set.range (fun x : SphereModel p ↦
      φ (eD ⟨x.1, sphere_subset_closedBall x.2⟩).1))
      (Set.range (fun y : SphereModel (p + 1) ↦ φ (eB_dom.symm y).1)))
    (hΦ_φ_ext : ∀ u, 1 ≤ ‖u‖ → Φ_φ u = radialCone (fun x : SphereModel p ↦
      φ (eD ⟨x.1, sphere_subset_closedBall x.2⟩).1) u) :
    IsLocalHomeomorphOn (linkingConeMap Φ_φ (fun y ↦ φ (eB_dom.symm y).1) hΦ_φ_cont hβ_φ_cont)
      (linkingConeMap Φ_φ (fun y ↦ φ (eB_dom.symm y).1) hΦ_φ_cont hβ_φ_cont ⁻¹' {(0, 0)}) := by
  classical
  have hm : p + (p + 1) + 1 = 2 * (p + 1) := by omega
  let E_u := EuclideanSpace ℝ (Fin (p + 1))
  let B : Set H.Realization := {x | x.1.support ∈ γ'}
  let β_φ : SphereModel (p + 1) → EuclideanSpace ℝ (Fin (2 * (p + 1))) :=
    fun y ↦ φ (eB_dom.symm y).1
  let F_φ := linkingConeMap Φ_φ β_φ hΦ_φ_cont hβ_φ_cont
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro ⟨u₀, v₀⟩ hz₀
  obtain ⟨hv₀_norm, hu₀_lt, hΦu₀_eq⟩ := (Set.ext_iff.mp
    (linkingConeMap_preimage_zero hΦ_φ_cont hβ_φ_cont hdisj_φ hΦ_φ_ext) (u₀, v₀)).mp hz₀
  let u₀_cb : Metric.closedBall (0 : E_u) 1 := ⟨u₀, mem_closedBall_zero_iff.mpr hu₀_lt.le⟩
  let v₀_sph : SphereModel (p + 1) := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
  let x₀ : H.Realization := (eD u₀_cb).1
  let y₀ : H.Realization := (eB_dom.symm v₀_sph).1
  have hx₀_supp : x₀.1.support = s := (heD_int u₀_cb).mp hu₀_lt
  have hy₀_mem : y₀.1.support ∈ γ' := (eB_dom.symm v₀_sph).2
  have hxy₀_ne : x₀ ≠ y₀ := fun heq ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact Finset.disjoint_left.mp (hdisj_s y₀.1.support hy₀_mem) hw (heq ▸ hx₀_supp.symm ▸ hw)
  have hφxy₀ : φ x₀ = φ y₀ := (hΦ_φ_le u₀ hu₀_lt.le).symm.trans hΦu₀_eq
  obtain ⟨_, S, hS_aff, _, _, hS_double⟩ := isGenericPLImmersion_iff.mp hφ
  obtain ⟨hcτ₁, hcτ₂, _, _, _, htrans⟩ := hS_double x₀ y₀ hxy₀_ne hφxy₀
  obtain ⟨W_u, U_u, hW_u_open, hU_u_open, h0_Wu, hW_u_ball, hU_u_ball, hu₀_Uu, θ_u, A_aff,
    hθ_zero, hΦ_θ_eq, hA_rng⟩ :=
    exists_reparam_ball_affine_on_simplex hs hsc heD_int hΦ_φ_le S hS_aff hu₀_lt hcτ₁
  have hA_cont : Continuous A_aff := by
    have : (A_aff : E_u → EuclideanSpace ℝ (Fin (2 * (p + 1)))) =
        fun u' ↦ A_aff 0 + A_aff.linear u' := funext fun u' ↦ by
      simpa using (A_aff.map_vadd (0 : E_u) u').trans (add_comm _ _)
    rw [this]; exact continuous_const.add A_aff.linear.continuous_of_finiteDimensional
  set z₂₀ := S.homeomorph.symm y₀; set τ₂ := z₂₀.1.support
  let eτ₂ : Fin (p + 2) ≃ τ₂ := (Finset.equivFinOfCardEq hcτ₂).symm
  have hτ₂_union : τ₂.biUnion (fun b ↦ (S.vertexPos b).1.support) = y₀.1.support := by
    rw [← S.support_homeomorph, S.homeomorph.apply_symm_apply]
  obtain ⟨U_sub₂, χ_sub₂, hU_sub₂_open, _, hχ_sub₂_w, hχ_sub₂_last⟩ :=
    openSimplexChart S.complex (support_mem S.complex z₂₀) eτ₂
  have hmem_B : ∀ w : U_sub₂, S.homeomorph (χ_sub₂ w).1 ∈ B := fun w ↦ by
    change (S.homeomorph (χ_sub₂ w).1).1.support ∈ γ'
    rw [S.support_homeomorph, (χ_sub₂ w).2, hτ₂_union]; exact hy₀_mem
  let W₂_star : Set H.Realization :=
    ⋂ b ∈ τ₂, S.homeomorph '' S.complex.openStarRealization b
  have hW₂_star_open : IsOpen W₂_star := isOpen_biInter_finset fun b _ ↦ by
    rw [S.homeomorph.image_eq_preimage_symm]
    exact (S.complex.isOpen_openStarRealization b).preimage S.homeomorph.symm.continuous
  have hy₀_W₂ : y₀ ∈ W₂_star := mem_iInter₂.mpr fun b hb ↦
    ⟨z₂₀, (S.complex.mem_openStarRealization_iff_mem_support).mpr hb,
      S.homeomorph.apply_symm_apply _⟩
  have hsupp_τ₂ : ∀ y : B, y.1 ∈ W₂_star → (S.homeomorph.symm y.1).1.support = τ₂ := fun y hyW ↦ by
    set z₂ := S.homeomorph.symm y.1
    have hsub₂ : τ₂ ⊆ z₂.1.support := fun b hb ↦ by
      obtain ⟨w, hw, hwy⟩ := mem_iInter₂.mp hyW b hb
      have hwz : w = z₂ := by simpa [z₂] using congrArg S.homeomorph.symm hwy
      exact hwz ▸ (S.complex.mem_openStarRealization_iff_mem_support).mp hw
    have hcard_z : z₂.1.support.card ≤ (p + 1) + 1 :=
      (S.card_support_symm_le y.1).trans (card_le_succ_of_isSphereSubspace hγ' hB_sph y.2)
    exact (Finset.eq_of_subset_of_card_le hsub₂ (by omega)).symm
  let V_sphere : Set (SphereModel (p + 1)) := eB_dom.symm ⁻¹' (Subtype.val ⁻¹' W₂_star)
  have hV_sphere_open : IsOpen V_sphere :=
    (hW₂_star_open.preimage continuous_subtype_val).preimage eB_dom.symm.continuous
  have hv₀_mem : (⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩ : SphereModel (p + 1)) ∈
      V_sphere := hy₀_W₂
  have hmem_Vsph : ∀ w : U_sub₂, eB_dom ⟨S.homeomorph (χ_sub₂ w).1, hmem_B w⟩ ∈ V_sphere :=
    fun w ↦ by
      change (eB_dom.symm (eB_dom ⟨S.homeomorph (χ_sub₂ w).1, hmem_B w⟩)).1 ∈ W₂_star
      rw [eB_dom.symm_apply_apply]
      exact mem_iInter₂.mpr fun b hb ↦ ⟨(χ_sub₂ w).1,
        (S.complex.mem_openStarRealization_iff_mem_support).mpr ((χ_sub₂ w).2.symm ▸ hb), rfl⟩
  let χ_sph : U_sub₂ ≃ₜ V_sphere :=
    { toFun := fun w ↦ ⟨eB_dom ⟨S.homeomorph (χ_sub₂ w).1, hmem_B w⟩, hmem_Vsph w⟩
      invFun := fun v ↦ χ_sub₂.symm ⟨S.homeomorph.symm (eB_dom.symm v.1).1,
        hsupp_τ₂ (eB_dom.symm v.1) v.2⟩
      left_inv := fun w ↦ χ_sub₂.injective <| Subtype.ext <| by
        dsimp only; rw [congrArg Subtype.val (χ_sub₂.apply_symm_apply _)]
        change S.homeomorph.symm (eB_dom.symm (eB_dom ⟨S.homeomorph (χ_sub₂ w).1, hmem_B w⟩)).1 = _
        rw [congrArg Subtype.val (eB_dom.symm_apply_apply _), S.homeomorph.symm_apply_apply]
      right_inv := fun v ↦ Subtype.ext <| eB_dom.symm.injective <| Subtype.ext <| by
        dsimp only; rw [congrArg Subtype.val (eB_dom.symm_apply_apply _)]
        change S.homeomorph (χ_sub₂ (χ_sub₂.symm ⟨S.homeomorph.symm (eB_dom.symm v.1).1, _⟩)).1 = _
        rw [congrArg Subtype.val (χ_sub₂.apply_symm_apply _), S.homeomorph.apply_symm_apply]
      continuous_toFun := Continuous.subtype_mk (eB_dom.continuous.comp (Continuous.subtype_mk
        (S.homeomorph.continuous.comp (continuous_subtype_val.comp χ_sub₂.continuous)) hmem_B))
        hmem_Vsph
      continuous_invFun := χ_sub₂.symm.continuous.comp (Continuous.subtype_mk
        (S.homeomorph.symm.continuous.comp (continuous_subtype_val.comp
          (eB_dom.symm.continuous.comp continuous_subtype_val)))
        fun v : V_sphere ↦ hsupp_τ₂ (eB_dom.symm v.1) v.2) }
  let r_base := φ (S.vertexPos (eτ₂ (Fin.last (p + 1))).1)
  let r_dir : Fin (p + 1) → EuclideanSpace ℝ (Fin (2 * (p + 1))) := fun j ↦
    φ (S.vertexPos (eτ₂ j.castSucc).1) - r_base
  let L_B : E_u →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * (p + 1))) :=
    LinearMap.lsum ℝ (fun _ : Fin (p + 1) ↦ ℝ) ℝ
      (fun j : Fin (p + 1) ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (r_dir j)) ∘ₗ
      (EuclideanSpace.equiv (Fin (p + 1)) ℝ).toLinearMap
  let B_aff : E_u →ᵃ[ℝ] EuclideanSpace ℝ (Fin (2 * (p + 1))) :=
    ⟨fun w ↦ r_base + L_B w, L_B, fun _ _ ↦ by simp; abel⟩
  have hβ_aff : ∀ w : U_sub₂, β_φ (χ_sph w).1 = B_aff w.1 := fun w ↦ by
    change φ (eB_dom.symm (eB_dom ⟨S.homeomorph (χ_sub₂ w).1, hmem_B w⟩)).1 = B_aff w.1
    rw [eB_dom.symm_apply_apply, hS_aff, barycentric_sum_affine eτ₂ (χ_sub₂ w).2
      (hχ_sub₂_w w) (hχ_sub₂_last w) (fun b ↦ φ (S.vertexPos b))]
    change r_base + ∑ j : Fin (p + 1), w.1 j • r_dir j = r_base + L_B w.1
    simp [L_B, LinearMap.lsum_apply]; rfl
  have htrans_AB : LinearMap.range A_aff.linear ⊔ LinearMap.range B_aff.linear = ⊤ := by
    rw [hA_rng, show LinearMap.range B_aff.linear =
      vectorSpan ℝ (Set.range fun b : τ₂ ↦ φ (S.vertexPos b.1)) by
        rw [← eτ₂.surjective.range_comp (fun b : τ₂ ↦ φ (S.vertexPos b.1))]
        exact affineLinear_range_eq_vectorSpan rfl (fun _ ↦ rfl)]; exact htrans
  obtain ⟨W_lin, hW_lin_open, h0v₀_Wlin, hW_lin_loc⟩ :=
    exists_isOpen_isLocalHomeomorphOn_linkingConeMap_of_affine hm hA_cont hβ_φ_cont
      (by simp : ‖(0 : E_u)‖ < 1) hv₀_norm A_aff (Eventually.of_forall fun _ ↦ rfl)
      hU_sub₂_open hV_sphere_open hv₀_mem χ_sph B_aff hβ_aff htrans_AB
  let E_v := EuclideanSpace ℝ (Fin ((p + 1) + 1)); let V_nz : Set E_v := {v | v ≠ 0}
  have hv₀_nz : v₀ ∈ V_nz := fun h0 ↦ by rw [h0, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict] at hW_lin_loc
  obtain ⟨O', hO'_nhds, hO'_emb⟩ := hW_lin_loc (0, v₀) h0v₀_Wlin
  obtain ⟨O, hO_sub, hO_open, h0v₀_O⟩ := _root_.mem_nhds_iff.mp hO'_nhds
  let W_sub : Set (E_u × E_v) := O ∩ (W_u ×ˢ V_nz)
  have hW_sub_open : IsOpen W_sub := hO_open.inter (hW_u_open.prod isOpen_ne)
  have hW_sub_emb : Topology.IsOpenEmbedding
      (W_sub.domRestrict (linkingConeMap A_aff β_φ hA_cont hβ_φ_cont)) :=
    hO'_emb.comp ⟨Topology.IsEmbedding.inclusion (Set.inter_subset_left.trans hO_sub), by
      have hrng : Set.range (fun x : W_sub ↦ (⟨x.1, hO_sub x.2.1⟩ : O')) =
          (Subtype.val : O' → E_u × E_v) ⁻¹' W_sub :=
        Set.ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y.1, hy⟩, Subtype.ext rfl⟩⟩
      rw [hrng]; exact hW_sub_open.preimage continuous_subtype_val⟩
  let e_prod : (U_u ×ˢ V_nz : Set (E_u × E_v)) ≃ₜ (W_u ×ˢ V_nz : Set (E_u × E_v)) :=
    (Homeomorph.Set.prod U_u V_nz).trans
      ((θ_u.symm.prodCongr (Homeomorph.refl ↥V_nz)).trans (Homeomorph.Set.prod W_u V_nz).symm)
  have hF_eq : ∀ uv : (U_u ×ˢ V_nz : Set (E_u × E_v)),
      F_φ uv.1 = linkingConeMap A_aff β_φ hA_cont hβ_φ_cont (e_prod uv).1 := fun uv ↦ by
    have hu_mem : uv.1.1 ∈ U_u := (Set.mem_prod.mp uv.2).1
    have hmax1 : max (1 : ℝ) ‖uv.1.1‖ = 1 :=
      max_eq_left (mem_ball_zero_iff.mp (hU_u_ball hu_mem)).le
    have hmax2 : max (1 : ℝ) ‖(θ_u.symm ⟨uv.1.1, hu_mem⟩).1‖ = 1 :=
      max_eq_left (mem_ball_zero_iff.mp (hW_u_ball (θ_u.symm ⟨uv.1.1, hu_mem⟩).2)).le
    have hΦ_eq : Φ_φ uv.1.1 = A_aff (θ_u.symm ⟨uv.1.1, hu_mem⟩).1 :=
      (congrArg Φ_φ (congrArg Subtype.val (θ_u.apply_symm_apply ⟨uv.1.1, hu_mem⟩)).symm).trans
        (hΦ_θ_eq _)
    dsimp only [F_φ]; rw [linkingConeMap_apply, linkingConeMap_apply]
    exact Prod.ext (by change Φ_φ uv.1.1 - _ = A_aff _ - _; rw [hΦ_eq]; rfl)
      (by change ‖uv.1.2‖ - max 1 ‖uv.1.1‖ = ‖uv.1.2‖ - max 1 ‖(θ_u.symm ⟨uv.1.1, hu_mem⟩).1‖
          rw [hmax1, hmax2])
  let U₀ : Set (E_u × E_v) := Subtype.val '' (e_prod ⁻¹' (Subtype.val ⁻¹' W_sub))
  obtain ⟨hU₀_open, hU₀_emb⟩ := isOpenEmbedding_domRestrict_comp_homeomorph
    (hU_u_open.prod isOpen_ne) e_prod hF_eq hW_sub_open Set.inter_subset_right hW_sub_emb
  have hu₀v₀_U₀ : (u₀, v₀) ∈ U₀ := ⟨⟨(u₀, v₀), hu₀_Uu, hv₀_nz⟩, by
    have he_val : (e_prod ⟨(u₀, v₀), hu₀_Uu, hv₀_nz⟩).1 = (0, v₀) :=
      Prod.ext (by change (θ_u.symm ⟨u₀, hu₀_Uu⟩).1 = 0; rw [← hθ_zero, θ_u.symm_apply_apply]) rfl
    change (e_prod _).1 ∈ W_sub; rw [he_val]; exact ⟨h0v₀_O, h0_Wu, hv₀_nz⟩, rfl⟩
  exact ⟨U₀, hU₀_open.mem_nhds hu₀v₀_U₀, hU₀_emb⟩

/-- **Transversal linking-number parity (homotopy form)**: if `f : H.Realization → ℝ^{2n}` (`1 ≤ n`)
embeds the boundary `A = {x | x.1.support ⊂ s}` of an `n`-simplex `s ∈ H` and a disjoint `n`-sphere
subcomplex `B = {x | x.1.support ∈ γ'}` with disjoint images, and `φ` is a generic PL immersion on
`H` whose straight-line homotopy to `f` keeps `A` and `B` disjoint, then
`zmod2LinkingNumber (n - 1) n` of `(f '' A, f '' B)` equals the mod-`2` sum of
`doublePointCount φ s s'` over all `n`-simplices `s' ∈ γ'`. -/
theorem zmod2LinkingNumber_eq_sum_doublePointCount_of_homotopy {ι : Type u} [Fintype ι]
    {n : ℕ} (hn : 1 ≤ n) {H : AbstractSimplicialComplex ι}
    {s : Finset ι} (hs : s ∈ H) (hsc : s.card = n + 1)
    {γ' : PreAbstractSimplicialComplex ι} (hγ' : γ' ≤ H.toPreAbstractSimplicialComplex)
    (hdisj_s : ∀ s_face ∈ γ', Disjoint s s_face)
    (hB_sph : IsSphereSubspace n {x : H.Realization | x.1.support ∈ γ'})
    {f : H.Realization → EuclideanSpace ℝ (Fin (2 * n))} (hf_cont : Continuous f)
    (hfA : Topology.IsEmbedding ({x : H.Realization | x.1.support ⊂ s}.domRestrict f))
    (hfB : Topology.IsEmbedding ({x : H.Realization | x.1.support ∈ γ'}.domRestrict f))
    (hf_disj : Disjoint (f '' {x : H.Realization | x.1.support ⊂ s})
      (f '' {x : H.Realization | x.1.support ∈ γ'}))
    {φ : H.Realization → EuclideanSpace ℝ (Fin (2 * n))} (hφ : IsGenericPLImmersion n H φ)
    (h_hom : ∀ (t : unitInterval) (x : H.Realization), x.1.support ⊂ s →
      ∀ (y : H.Realization), y.1.support ∈ γ' →
      ((1 - (t : ℝ)) • f x + (t : ℝ) • φ x) ≠ ((1 - (t : ℝ)) • f y + (t : ℝ) • φ y)) :
    zmod2LinkingNumber (n - 1) n
        (f '' {x : H.Realization | x.1.support ⊂ s})
        (f '' {x : H.Realization | x.1.support ∈ γ'}) =
      ∑ s' ∈ (@Finset.filter (Finset ι) (fun τ ↦ τ ∈ γ' ∧ τ.card = n + 1)
          (Classical.decPred _) Finset.univ),
        (doublePointCount φ s s' : ZMod 2) := by
  classical
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  simp only [Nat.succ_sub_one]
  have hm : p + (p + 1) + 1 = 2 * (p + 1) := by omega
  let A : Set H.Realization := {x | x.1.support ⊂ s}
  let B : Set H.Realization := {x | x.1.support ∈ γ'}
  obtain ⟨eD, heD_bd⟩ := diskHomeomorph_of_simplex hs hsc
  have heD_int : ∀ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1,
      ‖u.1‖ < 1 ↔ (eD u).1.1.support = s := fun u ↦ by
    have hsub : (eD u).1.1.support ⊆ s := (eD u).2
    have hne := (heD_bd u).not
    rw [Finset.ssubset_iff_subset_ne, and_iff_right hsub, not_not] at hne; rw [← hne]
    exact ⟨fun h h1 ↦ absurd h1 h.ne, fun h ↦ lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) h⟩
  let eA_dom : SphereModel p ≃ₜ A :=
    { toFun := fun x ↦ ⟨(eD ⟨x.1, sphere_subset_closedBall x.2⟩).1,
        (heD_bd ⟨x.1, sphere_subset_closedBall x.2⟩).mp (mem_sphere_zero_iff_norm.mp x.2)⟩
      invFun := fun y ↦
        ⟨(eD.symm ⟨y.1, (Finset.ssubset_iff_subset_ne.mp y.2).1⟩).1, by
          rw [mem_sphere_zero_iff_norm, heD_bd, eD.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        change (eD.symm (eD ⟨x.1, sphere_subset_closedBall x.2⟩)).1 = x.1; rw [eD.symm_apply_apply]
      right_inv := fun y ↦ by
        apply Subtype.ext; change (eD (eD.symm ⟨y.1, _⟩)).1 = y.1; rw [eD.apply_symm_apply]
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp (eD.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val
          fun x : SphereModel p ↦ sphere_subset_closedBall x.2)))
        fun x ↦ (heD_bd ⟨x.1, sphere_subset_closedBall x.2⟩).mp (mem_sphere_zero_iff_norm.mp x.2)
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (eD.symm.continuous.comp (Continuous.subtype_mk
          (continuous_subtype_val : Continuous (Subtype.val : A → H.Realization))
          fun y : A ↦ (Finset.ssubset_iff_subset_ne.mp y.2).1)))
        fun y ↦ by rw [Function.comp_apply, Function.comp_apply, mem_sphere_zero_iff_norm,
          heD_bd, eD.apply_symm_apply]; exact y.2 }
  obtain ⟨eB_dom⟩ := isSphereSubspace_iff.mp hB_sph
  have hrange_A : Set.range (A.domRestrict f) = f '' A := by ext z; simp
  have hrange_B : Set.range (B.domRestrict f) = f '' B := by ext z; simp
  let α_f : SphereModel p ≃ₜ (f '' A) :=
    eA_dom.trans (hfA.toHomeomorph.trans (Homeomorph.setCongr hrange_A))
  let β_f : SphereModel (p + 1) ≃ₜ (f '' B) :=
    eB_dom.symm.trans (hfB.toHomeomorph.trans (Homeomorph.setCongr hrange_B))
  have hα_f_val : ∀ x : SphereModel p, (α_f x).1 = f (eA_dom x).1 := fun _ ↦ rfl
  let α_φ : SphereModel p → EuclideanSpace ℝ (Fin (2 * (p + 1))) := fun x ↦ φ (eA_dom x).1
  let β_φ : SphereModel (p + 1) → EuclideanSpace ℝ (Fin (2 * (p + 1))) :=
    fun y ↦ φ (eB_dom.symm y).1
  have hφ_cont : Continuous φ := hφ.continuous
  have hα_φ_cont : Continuous α_φ := hφ_cont.comp (continuous_subtype_val.comp eA_dom.continuous)
  have hβ_φ_cont : Continuous β_φ :=
    hφ_cont.comp (continuous_subtype_val.comp eB_dom.symm.continuous)
  let g_φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 →
      EuclideanSpace ℝ (Fin (2 * (p + 1))) := fun u ↦ φ (eD u).1
  have hg_φ_cont : Continuous g_φ := hφ_cont.comp (continuous_subtype_val.comp eD.continuous)
  let Φ_f := radialCone (Subtype.val ∘ α_f); let Φ_φ := radialDiskExtension g_φ
  have hΦ_f_cont : Continuous Φ_f :=
    continuous_radialCone (continuous_subtype_val.comp α_f.continuous)
  have hΦ_φ_cont : Continuous Φ_φ := continuous_radialDiskExtension hg_φ_cont
  have hΦ_φ_ext : ∀ u, 1 ≤ ‖u‖ → Φ_φ u = radialCone α_φ u :=
    fun u hu ↦ radialDiskExtension_of_one_le_norm g_φ (fun _ ↦ rfl) hu
  have hdim₁ : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin ((p + 1) + 1))) =
      2 * (p + 1) + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega
  have hdim₂ : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * (p + 1))) × ℝ) = 2 * (p + 1) + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  let o₁ := Classical.choice (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin ((p + 1) + 1))) hdim₁)
  let o₂ := Classical.choice (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := EuclideanSpace ℝ (Fin (2 * (p + 1))) × ℝ) hdim₂)
  rw [zmod2LinkingNumber_eq_degree_linkingConeMap hm hf_disj α_f β_f o₁ o₂ hdim₁ hΦ_f_cont
    (fun _ _ ↦ rfl)]
  let A_hom : unitInterval × SphereModel p → EuclideanSpace ℝ (Fin (2 * (p + 1))) :=
    fun q_pt ↦ (1 - (q_pt.1 : ℝ)) • f (eA_dom q_pt.2).1 + (q_pt.1 : ℝ) • φ (eA_dom q_pt.2).1
  let B_hom : unitInterval × SphereModel (p + 1) → EuclideanSpace ℝ (Fin (2 * (p + 1))) :=
    fun q_pt ↦ (1 - (q_pt.1 : ℝ)) • f (eB_dom.symm q_pt.2).1 +
      (q_pt.1 : ℝ) • φ (eB_dom.symm q_pt.2).1
  have ht_a : Continuous (fun q_pt : unitInterval × SphereModel p ↦ (q_pt.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht_b : Continuous (fun q_pt : unitInterval × SphereModel (p + 1) ↦ (q_pt.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hA_hom_cont : Continuous A_hom :=
    have hA_pt := continuous_subtype_val.comp (eA_dom.continuous.comp continuous_snd)
    ((continuous_const.sub ht_a).smul (hf_cont.comp hA_pt)).add (ht_a.smul (hφ_cont.comp hA_pt))
  have hB_hom_cont : Continuous B_hom :=
    have hB_pt := continuous_subtype_val.comp (eB_dom.symm.continuous.comp continuous_snd)
    ((continuous_const.sub ht_b).smul (hf_cont.comp hB_pt)).add (ht_b.smul (hφ_cont.comp hB_pt))
  have hhom_disj : ∀ t (x : SphereModel p) (y : SphereModel (p + 1)), A_hom (t, x) ≠ B_hom (t, y) :=
    fun t x y ↦ h_hom t (eA_dom x).1 (eA_dom x).2 (eB_dom.symm y).1 (eB_dom.symm y).2
  let F_f := linkingConeMap Φ_f (Subtype.val ∘ β_f) hΦ_f_cont
    (continuous_subtype_val.comp β_f.continuous)
  let F_φ := linkingConeMap Φ_φ β_φ hΦ_φ_cont hβ_φ_cont
  let H_cone : F_f.Homotopy F_φ :=
    { toFun := fun q_pt ↦
        ((1 - (q_pt.1 : ℝ)) • Φ_f q_pt.2.1 + (q_pt.1 : ℝ) • Φ_φ q_pt.2.1 -
          radialCone (fun y ↦ B_hom (q_pt.1, y)) q_pt.2.2,
          ‖q_pt.2.2‖ - max 1 ‖q_pt.2.1‖)
      continuous_toFun := by
        have ht : Continuous (fun q_pt : unitInterval × (EuclideanSpace ℝ (Fin (p + 1)) ×
            EuclideanSpace ℝ (Fin ((p + 1) + 1))) ↦ (q_pt.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        exact Continuous.prodMk
          ((((continuous_const.sub ht).smul
              (hΦ_f_cont.comp (continuous_fst.comp continuous_snd))).add
            (ht.smul (hΦ_φ_cont.comp (continuous_fst.comp continuous_snd)))).sub
            ((continuous_radialCone_uncurry hB_hom_cont).comp
              (Continuous.prodMk continuous_fst (continuous_snd.comp continuous_snd))))
          ((continuous_norm.comp (continuous_snd.comp continuous_snd)).sub
            (continuous_const.max (continuous_norm.comp (continuous_fst.comp continuous_snd))))
      map_zero_left := fun z ↦ by
        ext1 <;> simp [F_f, linkingConeMap_apply, B_hom]; rfl
      map_one_left := fun z ↦ by
        ext1 <;> simp [F_φ, linkingConeMap_apply, B_hom, β_φ] }
  have hF₀_prop := isProperMap_radialCone_sub_homotopy hA_hom_cont hB_hom_cont hhom_disj
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := ((isCompact_univ.prod (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin (p + 1))) 1)).image
      ((continuous_radialCone_uncurry hA_hom_cont).sub
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hΦ_f_cont.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (hΦ_φ_cont.comp continuous_snd))))).isBounded.exists_pos_norm_le
  have hH_prop : IsProperMap H_cone := by
    refine hF₀_prop.of_dist_le H_cone.continuous (C := max C₁ 1) fun ⟨t, u, v⟩ ↦ ?_
    rw [Prod.dist_eq]; refine max_le ?_ ?_
    · change dist (radialCone (fun x ↦ A_hom (t, x)) u - radialCone (fun y ↦ B_hom (t, y)) v)
          ((1 - (t : ℝ)) • Φ_f u + (t : ℝ) • Φ_φ u - radialCone (fun y ↦ B_hom (t, y)) v) ≤
          max C₁ 1
      rw [dist_eq_norm, sub_sub_sub_cancel_right]
      by_cases hu : ‖u‖ ≤ 1
      · exact (hC₁ _ ⟨(t, u), ⟨mem_univ _, mem_closedBall_zero_iff.mpr hu⟩, rfl⟩).trans
          (le_max_left _ _)
      · push Not at hu
        have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; linarith
        have hlin : radialCone (fun x ↦ A_hom (t, x)) u =
            (1 - (t : ℝ)) • Φ_f u + (t : ℝ) • Φ_φ u := by
          rw [hΦ_φ_ext u hu.le]
          change radialCone (fun x ↦ A_hom (t, x)) u =
            (1 - (t : ℝ)) • radialCone (Subtype.val ∘ α_f) u + (t : ℝ) • radialCone α_φ u
          rw [radialCone_of_ne_zero _ hu0, radialCone_of_ne_zero _ hu0,
            radialCone_of_ne_zero _ hu0]
          dsimp only [A_hom, Function.comp_apply, α_φ]; rw [hα_f_val]; module
        rw [hlin, sub_self, norm_zero]; exact hC₁_pos.le.trans (le_max_left _ _)
    · change |(‖v‖ - ‖u‖) - (‖v‖ - max 1 ‖u‖)| ≤ max C₁ 1
      rw [show (‖v‖ - ‖u‖) - (‖v‖ - max 1 ‖u‖) = max 1 ‖u‖ - ‖u‖ by ring]
      exact (abs_max_one_sub_self_le_one (norm_nonneg u)).trans (le_max_right _ _)
  rw [o₁.degree_eq_of_homotopy o₂ hdim₁ hdim₂ H_cone hH_prop]
  have hdisj_φ : Disjoint (Set.range α_φ) (Set.range β_φ) := Set.disjoint_left.mpr fun _ ⟨x, hx⟩
    ⟨y, hy⟩ ↦ by
      have h1 := hhom_disj 1 x y
      simp only [A_hom, B_hom, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] at h1
      exact h1 (hx.trans hy.symm)
  have hF_φ_prop : IsProperMap F_φ :=
    isProperMap_linkingConeMap hα_φ_cont hβ_φ_cont hΦ_φ_cont hdisj_φ hΦ_φ_ext
  set S₀ := F_φ ⁻¹' {(0, 0)}
  have hloc : IsLocalHomeomorphOn F_φ S₀ :=
    isLocalHomeomorphOn_linkingConeMap_of_genericPLImmersion hs hsc hγ' hdisj_s hB_sph heD_int
      eB_dom hφ hΦ_φ_cont (fun u hu ↦ radialDiskExtension_of_norm_le_one g_φ hu) hβ_φ_cont hdisj_φ
      hΦ_φ_ext
  have hS₀_fin : S₀.Finite := (hF_φ_prop.isCompact_preimage isCompact_singleton).finite <|
    isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx ↦ by
      have hloc' := hloc; rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict] at hloc'
      obtain ⟨U', hU'_nhds, hU'_emb⟩ := hloc' x hx
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hU'_nhds
      refine ⟨U, hU_open, Set.ext fun z ↦ ⟨fun ⟨hzU, hzS⟩ ↦ congrArg Subtype.val
        (hU'_emb.injective (a₁ := ⟨z, hU_sub hzU⟩) (a₂ := ⟨x, hU_sub hxU⟩) (hzS.trans hx.symm)),
        fun hzx ↦ hzx ▸ ⟨hxU, hx⟩⟩⟩
  rw [o₁.degree_eq_sum_localIndex o₂ hdim₁ hdim₂ hF_φ_prop hS₀_fin, Int.cast_sum]
  have hsum_ones : ∑ x ∈ hS₀_fin.toFinset, ((o₁.localIndex o₂ F_φ x : ℤ) : ZMod 2) =
      (S₀.ncard : ZMod 2) := by
    rw [Finset.sum_congr rfl fun x hx ↦ intCast_zmod2_eq_one_of_eq_one_or_neg_one
      (o₁.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o₂ hdim₂ hloc
        (hS₀_fin.mem_toFinset.mp hx)),
      Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card S₀ hS₀_fin]
  rw [hsum_ones]
  let Δ_γ' : Finset (Finset ι) := Finset.univ.filter fun τ ↦ τ ∈ γ' ∧ τ.card = (p + 1) + 1
  let fibInv : ↥(⋃ s' ∈ Δ_γ', doublePointSet φ s s') →
      {q : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) × SphereModel (p + 1) |
        radialDiskExtension g_φ q.1.1 = β_φ q.2} := fun xy ↦
    have hxy_ex := Set.mem_iUnion₂.mp xy.2; let s' := Classical.choose hxy_ex
    have hs'_spec := Classical.choose_spec hxy_ex
    have hs'_mem : s' ∈ Δ_γ' := Classical.choose hs'_spec
    have hxy_dp : xy.1 ∈ doublePointSet φ s s' := Classical.choose_spec hs'_spec
    have hs'_γ' : s' ∈ γ' := (Finset.mem_filter.mp hs'_mem).2.1
    have hs'_card : s'.card = (p + 1) + 1 := (Finset.mem_filter.mp hs'_mem).2.2
    have hsupp := support_eq_of_mem_doublePointSet_of_isGenericPLImmersion hφ hsc hs'_card
      (hdisj_s s' hs'_γ') hxy_dp
    have hy_γ' : xy.1.2.1.support ∈ γ' := hsupp.2.symm ▸ hs'_γ'
    let u_cb := eD.symm ⟨xy.1.1, hxy_dp.1⟩
    have hu_lt : ‖u_cb.1‖ < 1 := by
      rw [heD_int, congrArg Subtype.val (eD.apply_symm_apply _)]; exact hsupp.1
    ⟨(⟨u_cb.1, mem_ball_zero_iff.mpr hu_lt⟩, eB_dom ⟨xy.1.2, hy_γ'⟩), by
      have h1 : (⟨u_cb.1, mem_closedBall_zero_iff.mpr hu_lt.le⟩ :
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) = u_cb := Subtype.ext rfl
      change radialDiskExtension g_φ u_cb.1 = β_φ (eB_dom ⟨xy.1.2, hy_γ'⟩)
      rw [radialDiskExtension_of_norm_le_one g_φ hu_lt.le]; dsimp only [g_φ, β_φ]
      rw [h1, congrArg Subtype.val (eD.apply_symm_apply _),
        congrArg Subtype.val (eB_dom.symm_apply_apply _)]; exact hxy_dp.2.2⟩
  have he_fib : ↥S₀ ≃ ↥(⋃ s' ∈ Δ_γ', doublePointSet φ s s') :=
    (linkingConeMapZeroFiberEquiv hΦ_φ_cont hβ_φ_cont hdisj_φ hΦ_φ_ext).trans
      { toFun := fun q ↦
          have hq_lt : ‖q.1.1.1‖ < 1 := mem_ball_zero_iff.mp q.1.1.2
          let x : H.Realization := (eD ⟨q.1.1.1, mem_closedBall_zero_iff.mpr hq_lt.le⟩).1
          let y : H.Realization := (eB_dom.symm q.1.2).1
          have hx_supp : x.1.support = s := (heD_int _).mp hq_lt
          have hy_mem : y.1.support ∈ γ' := (eB_dom.symm q.1.2).2
          have hφxy : φ x = φ y :=
            (radialDiskExtension_of_norm_le_one g_φ hq_lt.le).symm.trans q.2
          have hxy_ne : x ≠ y := fun heq ↦ by
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
            exact Finset.disjoint_left.mp (hdisj_s y.1.support hy_mem) hw (heq ▸ hx_supp.symm ▸ hw)
          have hy_card : y.1.support.card = (p + 1) + 1 :=
            let ⟨_, _, _, _, _, hS_double⟩ := isGenericPLImmersion_iff.mp hφ
            (hS_double x y hxy_ne hφxy).2.2.2.1
          ⟨(x, y), Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_mem, hy_card⟩)
            ⟨hx_supp.subset, Finset.Subset.rfl, hφxy⟩⟩
        invFun := fibInv
        left_inv := fun q ↦ Subtype.ext <| Prod.ext (Subtype.ext <| by
          have hq_lt : ‖q.1.1.1‖ < 1 := mem_ball_zero_iff.mp q.1.1.2
          have h1 : (⟨(eD ⟨q.1.1.1, mem_closedBall_zero_iff.mpr hq_lt.le⟩).1, _⟩ :
              {x : H.Realization | x.1.support ⊆ s}) =
              eD ⟨q.1.1.1, mem_closedBall_zero_iff.mpr hq_lt.le⟩ := Subtype.ext rfl
          change ((eD.symm _).1 : EuclideanSpace ℝ (Fin (p + 1))) = q.1.1.1
          rw [h1, eD.symm_apply_apply]) (by
          have h1 : (⟨(eB_dom.symm q.1.2).1, _⟩ : B) = eB_dom.symm q.1.2 := Subtype.ext rfl
          change eB_dom _ = q.1.2; rw [h1, eB_dom.apply_symm_apply])
        right_inv := fun xy ↦ Subtype.ext <| Prod.ext (by
          change (eD ⟨(fibInv xy).1.1.1, _⟩).1 = xy.1.1; dsimp only [fibInv]
          set hxy_dp := Classical.choose_spec (Classical.choose_spec (Set.mem_iUnion₂.mp xy.2))
          have h1 : (⟨(eD.symm ⟨xy.1.1, hxy_dp.1⟩).1, _⟩ :
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) =
              eD.symm ⟨xy.1.1, hxy_dp.1⟩ := Subtype.ext rfl
          rw [h1, congrArg Subtype.val (eD.apply_symm_apply _)]) (by
          change (eB_dom.symm (fibInv xy).1.2).1 = xy.1.2
          dsimp only [fibInv]; rw [eB_dom.symm_apply_apply]) }
  rw [show S₀.ncard = (⋃ s' ∈ Δ_γ', doublePointSet φ s s').ncard by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr he_fib]
  have hfin_dp : ∀ s' ∈ Δ_γ', (doublePointSet φ s s').Finite := fun s' hs' ↦ by
    obtain ⟨_, hs'_γ', hs'_card⟩ := Finset.mem_filter.mp hs'
    exact finite_doublePointSet_of_isGenericPLImmersion hφ hs (hγ' hs'_γ') hsc hs'_card
      (hdisj_s s' hs'_γ')
  have hdisj_dp : (Δ_γ' : Set (Finset ι)).PairwiseDisjoint (doublePointSet φ s) :=
    fun s₁ hs₁ s₂ hs₂ hne ↦ Set.disjoint_left.mpr fun ⟨x, y⟩ hxy₁ hxy₂ ↦ by
      obtain ⟨_, hs₁_γ', hs₁_card⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨_, hs₂_γ', hs₂_card⟩ := Finset.mem_filter.mp hs₂
      have h1 := (support_eq_of_mem_doublePointSet_of_isGenericPLImmersion hφ hsc hs₁_card
        (hdisj_s s₁ hs₁_γ') hxy₁).2
      have h2 := (support_eq_of_mem_doublePointSet_of_isGenericPLImmersion hφ hsc hs₂_card
        (hdisj_s s₂ hs₂_γ') hxy₂).2
      exact hne (h1.symm.trans h2)
  rw [ncard_biUnion_finset_of_pairwiseDisjoint hfin_dp hdisj_dp, Nat.cast_sum]
  congr 1; ext s'; simp [Δ_γ']

/-- **Transversal linking-number parity (generic PL immersion form)**: if `φ : H.Realization →
EuclideanSpace ℝ (Fin (2 * n))` (`1 ≤ n`) is a generic PL immersion that embeds the boundary
`A = {x | x.1.support ⊂ s}` of an `n`-simplex `s ∈ H` and a disjoint `n`-sphere subcomplex
`B = {x | x.1.support ∈ γ'}` with disjoint images, then `zmod2LinkingNumber (n - 1) n` of
`(φ '' A, φ '' B)` equals the mod-`2` sum of `doublePointCount φ s s'` over all `n`-simplices
`s' ∈ γ'`. -/
theorem zmod2LinkingNumber_eq_sum_doublePointCount {ι : Type u} [Fintype ι]
    {n : ℕ} (hn : 1 ≤ n) {H : AbstractSimplicialComplex ι}
    {s : Finset ι} (hs : s ∈ H) (hsc : s.card = n + 1)
    {γ' : PreAbstractSimplicialComplex ι} (hγ' : γ' ≤ H.toPreAbstractSimplicialComplex)
    (hdisj_s : ∀ s_face ∈ γ', Disjoint s s_face)
    (hB_sph : IsSphereSubspace n {x : H.Realization | x.1.support ∈ γ'})
    {φ : H.Realization → EuclideanSpace ℝ (Fin (2 * n))} (hφ : IsGenericPLImmersion n H φ)
    (hφA : Topology.IsEmbedding ({x : H.Realization | x.1.support ⊂ s}.domRestrict φ))
    (hφB : Topology.IsEmbedding ({x : H.Realization | x.1.support ∈ γ'}.domRestrict φ))
    (hφ_disj : Disjoint (φ '' {x : H.Realization | x.1.support ⊂ s})
      (φ '' {x : H.Realization | x.1.support ∈ γ'})) :
    zmod2LinkingNumber (n - 1) n
        (φ '' {x : H.Realization | x.1.support ⊂ s})
        (φ '' {x : H.Realization | x.1.support ∈ γ'}) =
      ∑ s' ∈ (@Finset.filter (Finset ι) (fun τ ↦ τ ∈ γ' ∧ τ.card = n + 1)
          (Classical.decPred _) Finset.univ),
        (doublePointCount φ s s' : ZMod 2) := by
  refine zmod2LinkingNumber_eq_sum_doublePointCount_of_homotopy hn hs hsc hγ' hdisj_s hB_sph
    hφ.continuous hφA hφB hφ_disj hφ fun t x hx y hy h_eq ↦ ?_
  simp only [sub_smul, one_smul, sub_add_cancel] at h_eq
  exact Set.disjoint_left.mp hφ_disj ⟨x, hx, rfl⟩ ⟨y, hy, h_eq.symm⟩

/-- **Transversal linking-number parity (`δ/2`-approximation form)**: if `f` embeds `A` and `B`
with separation `δ ≤ ‖f x - f y‖` for all `x ∈ A, y ∈ B`, and `φ` is a generic PL immersion within
`< δ / 2` of `f` on `A ∪ B`, then `zmod2LinkingNumber (n - 1) n (f '' A) (f '' B)` equals the
mod-`2` sum of `doublePointCount φ s s'` over all `n`-simplices `s' ∈ γ'`. -/
theorem zmod2LinkingNumber_eq_sum_doublePointCount_of_dist_lt {ι : Type u} [Fintype ι]
    {n : ℕ} (hn : 1 ≤ n) {H : AbstractSimplicialComplex ι}
    {s : Finset ι} (hs : s ∈ H) (hsc : s.card = n + 1)
    {γ' : PreAbstractSimplicialComplex ι} (hγ' : γ' ≤ H.toPreAbstractSimplicialComplex)
    (hdisj_s : ∀ s_face ∈ γ', Disjoint s s_face)
    (hB_sph : IsSphereSubspace n {x : H.Realization | x.1.support ∈ γ'})
    {f : H.Realization → EuclideanSpace ℝ (Fin (2 * n))} (hf_cont : Continuous f)
    (hfA : Topology.IsEmbedding ({x : H.Realization | x.1.support ⊂ s}.domRestrict f))
    (hfB : Topology.IsEmbedding ({x : H.Realization | x.1.support ∈ γ'}.domRestrict f))
    {φ : H.Realization → EuclideanSpace ℝ (Fin (2 * n))} (hφ : IsGenericPLImmersion n H φ)
    {δ : ℝ}
    (hsep : ∀ x : H.Realization, x.1.support ⊂ s → ∀ y : H.Realization, y.1.support ∈ γ' →
      δ ≤ ‖f x - f y‖)
    (hnear : ∀ x ∈ {x : H.Realization | x.1.support ⊂ s} ∪ {x : H.Realization | x.1.support ∈ γ'},
      ‖φ x - f x‖ < δ / 2) :
    zmod2LinkingNumber (n - 1) n
        (f '' {x : H.Realization | x.1.support ⊂ s})
        (f '' {x : H.Realization | x.1.support ∈ γ'}) =
      ∑ s' ∈ (@Finset.filter (Finset ι) (fun τ ↦ τ ∈ γ' ∧ τ.card = n + 1)
          (Classical.decPred _) Finset.univ),
        (doublePointCount φ s s' : ZMod 2) := by
  have hf_disj : Disjoint (f '' {x : H.Realization | x.1.support ⊂ s})
      (f '' {x : H.Realization | x.1.support ∈ γ'}) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hδ_le : δ ≤ 0 := by simpa [hxy] using hsep x hx y hy
    linarith [norm_nonneg (φ x - f x), hnear x (Or.inl hx)]
  refine zmod2LinkingNumber_eq_sum_doublePointCount_of_homotopy hn hs hsc hγ' hdisj_s hB_sph
    hf_cont hfA hfB hf_disj hφ fun t x hx y hy h_eq ↦ ?_
  have hstep : ∀ z, ‖φ z - f z‖ < δ / 2 →
      ‖((1 - (t : ℝ)) • f z + (t : ℝ) • φ z) - f z‖ < δ / 2 := fun z hz ↦ by
    rw [show ((1 - (t : ℝ)) • f z + (t : ℝ) • φ z) - f z = (t : ℝ) • (φ z - f z) by
      rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg t.2.1]
    exact ((mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)).trans_eq (one_mul _)).trans_lt hz
  have htri : ‖f x - f y‖ ≤ ‖((1 - (t : ℝ)) • f x + (t : ℝ) • φ x) - f x‖ +
      ‖((1 - (t : ℝ)) • f y + (t : ℝ) • φ y) - f y‖ := by
    rw [show f x - f y = (f x - ((1 - (t : ℝ)) • f x + (t : ℝ) • φ x)) +
      (((1 - (t : ℝ)) • f y + (t : ℝ) • φ y) - f y) by rw [h_eq]; abel,
      ← norm_neg (((1 - (t : ℝ)) • f x + (t : ℝ) • φ x) - f x), neg_sub]
    exact norm_add_le _ _
  linarith [hsep x hx y hy, hstep x (hnear x (Or.inl hx)), hstep y (hnear y (Or.inr hy))]
end TransversalLinkingParity
end AlgebraicTopology
end
