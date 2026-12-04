module

public import PaperLib.Geometry.Orbifold.Triangulation.AtlasSubdivision
public import PaperLib.Geometry.Orbifold.Triangulation.CenteredAtlas
public import PaperLib.Geometry.Orbifold.Triangulation.EquivariantEdgewise
public import PaperLib.Geometry.Orbifold.Triangulation.InductionStep
public import PaperLib.Geometry.Orbifold.Triangulation.SubdivisionExtension

import Mathlib.Topology.Compactness.Compact
import PaperLib.Geometry.Orbifold.Chart
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Realization
import all PaperLib.Geometry.Orbifold.Triangulation.AtlasSubdivision
import all PaperLib.Geometry.Orbifold.Triangulation.ChartTransfer
import all PaperLib.Geometry.Orbifold.Triangulation.SubdivisionExtension

/-!
# Local Chart Straightening and Subdivision Extension

This module implements the straightening half of the single-chart induction step in the
triangulation of compact Hausdorff effective orbifolds (Moerdijk--Pronk, Proposition 1.2.1):

Given a finite centered polytopal atlas `(C_j, r_j, ρ_j, Q_j)` on a compact Hausdorff orbifold `B`,
a chart index `k`, a partial triangulation `(K, f)` with atlas star-immersion lifts, and a finite
family of previously covered compact/open pairs `D_j ⊆ W_j ⊆ range f`, the main theorem
`exists_overlap_straightened_extension` produces a refined complex `(V_ext, K_ext)` and continuous
injective map `f_ext : |K_ext| → B` such that:

1. `K_ext` has simplex cardinalities `≤ dim + 1` and `HasAtlasStarImmersionLifts C K_ext f_ext`;
2. Every previously covered compact set `D_j` remains inside `Set.range f_ext` (via uniform
   Brouwer perturbation coverage);
3. On every simplex `τ` of `K_ext` sharing a vertex with the `4 / 5`-shell subcomplex `A_faces`,
   `f_ext ∘ K_ext.faceInclusion τ` admits a strictly **affine** stratified `C^∞` simplex-immersion
   lift into `(C k).chartSet`.

## References

* I. Moerdijk and D. A. Pronk, *Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) **10**
  (1999), 269–293, Proposition 1.2.1, doi:10.1016/s0019-3577(99)80021-4.
* J. R. Munkres, *Elementary Differential Topology*, Annals of Mathematics Studies **54**,
  Princeton University Press, 1966, Chapter II, §§8–10.
-/

public section

namespace PaperLib.Geometry.Orbifold

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike Set
open scoped Pointwise Manifold ContDiff

universe u v

/-! ### 1. Local Polytope Shell Helpers -/

section ShellHelpers

private lemma isOpen_proj_interior_smul {B : Type u} [TopologicalSpace B] {dim : ℕ}
    (C : OrbifoldChart.{u, v} B dim) (Q : Set (EuclideanSpace ℝ (Fin dim))) (t : ℝ) :
    IsOpen (C.proj '' {z : C.chartSet | z.1 ∈ interior (t • Q)}) :=
  C.isOpenMap_proj _ (isOpen_interior.preimage continuous_subtype_val)

private lemma isCompact_proj_smul {B : Type u} [TopologicalSpace B] {dim : ℕ}
    (C : OrbifoldChart.{u, v} B dim) {Q : Set (EuclideanSpace ℝ (Fin dim))}
    (hQpoly : Cslib.Polyhedra.IsPolytope Q) {t : ℝ}
    (htsub : t • Q ⊆ C.chartSet) :
    IsCompact (C.proj '' {z : C.chartSet | z.1 ∈ t • Q}) := by
  have hcompE : IsCompact (t • Q) := hQpoly.isCompact.image (continuous_const_smul t)
  have hcompC : IsCompact {z : C.chartSet | z.1 ∈ t • Q} := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' {z : C.chartSet | z.1 ∈ t • Q} = t • Q := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hx; exact ⟨⟨x, htsub hx⟩, hx, rfl⟩
    rw [himg]; exact hcompE
  exact hcompC.image C.proj.continuous

private lemma proj_mem_smul_iff {B : Type u} [TopologicalSpace B] {dim : ℕ}
    (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {Q : Set (EuclideanSpace ℝ (Fin dim))} (hQinv : ∀ g : C.IsotropyGroup, ρ g '' Q = Q)
    (t : ℝ) (z : C.chartSet) :
    C.proj z ∈ C.proj '' {w : C.chartSet | w.1 ∈ t • Q} ↔ z.1 ∈ t • Q := by
  constructor
  · rintro ⟨w, hw, hproj⟩
    have hmk : (Quotient.mk'' w : Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet)) =
        Quotient.mk'' z := C.quotientHomeomorph.injective (Subtype.ext hproj)
    obtain ⟨g, hg⟩ := Quotient.exact' hmk.symm
    have hg' : g • w = z := hg
    have hinv := (image_smul_interior_invariant ρ hQinv t g).1
    have hgz : z.1 = ρ g w.1 := by rw [← hρ g w, hg']
    rw [hgz, ← hinv]; exact ⟨w.1, hw, rfl⟩
  · intro hz; exact ⟨z, hz, rfl⟩

private lemma proj_mem_interior_smul_iff {B : Type u} [TopologicalSpace B] {dim : ℕ}
    (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {Q : Set (EuclideanSpace ℝ (Fin dim))} (hQinv : ∀ g : C.IsotropyGroup, ρ g '' Q = Q)
    (t : ℝ) (z : C.chartSet) :
    C.proj z ∈ C.proj '' {w : C.chartSet | w.1 ∈ interior (t • Q)} ↔ z.1 ∈ interior (t • Q) := by
  constructor
  · rintro ⟨w, hw, hproj⟩
    have hmk : (Quotient.mk'' w : Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet)) =
        Quotient.mk'' z := C.quotientHomeomorph.injective (Subtype.ext hproj)
    obtain ⟨g, hg⟩ := Quotient.exact' hmk.symm
    have hg' : g • w = z := hg
    have hinv := (image_smul_interior_invariant ρ hQinv t g).2
    have hgz : z.1 = ρ g w.1 := by rw [← hρ g w, hg']
    rw [hgz, ← hinv]; exact ⟨w.1, hw, rfl⟩
  · intro hz; exact ⟨z, hz, rfl⟩

private lemma smul_polytope_subset_self {dim : ℕ} {Q : Set (EuclideanSpace ℝ (Fin dim))}
    (hQpoly : Cslib.Polyhedra.IsPolytope Q) (hQ0 : (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior Q)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : t • Q ⊆ Q :=
  (smul_polytope_subset_interior hQpoly hQ0 ht0 ht1).trans
    (by rw [one_smul]; exact interior_subset)

private lemma exists_linearOrder_of_finite (α : Type*) [Finite α] : Nonempty (LinearOrder α) := by
  let _ : Fintype α := Fintype.ofFinite α
  exact ⟨LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective⟩

private def mkStandardSimplex {α : Type*} (σ : Finset α) (x : α →₀ ℝ)
    (hnn : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ c ↦ c) = 1) (hsupp : x.support ⊆ σ) :
    StandardSimplex σ :=
  ⟨x, by
    classical
    convert (mem_standardSimplex_iff (σ := σ) (x := x)).mpr ⟨hnn, hsum, hsupp⟩ using 2
    exact Finset.coe_image⟩

end ShellHelpers

/-! ### 2. Overlap Straightening and Subdivision Extension -/

section OverlapStraightening

/-- **Overlap straightening and subdivision extension**: given a finite centered polytopal atlas,
a chart index `k`, a partial triangulation `(K, f)` with atlas star-immersion lifts, and a finite
family of previously covered compact/open pairs `D_j ⊆ W_j ⊆ Set.range f`, produces a refined
triangulation `(V_ext, K_ext, f_ext)` such that:
1. `∀ σ ∈ K_ext, σ.card ≤ dim + 1`, `Continuous f_ext`, `Function.Injective f_ext`, and
   `HasAtlasStarImmersionLifts C K_ext f_ext`;
2. Every previously covered compact set `D_j` remains contained in `Set.range f_ext`;
3. Every face `τ` of `K_ext` sharing a vertex with the `(4 / 5) • Q k` closed-star subcomplex
   admits a strictly **affine** stratified `C^∞` simplex-immersion lift into `(C k).chartSet`. -/
theorem exists_overlap_straightened_extension
    {B : Type u} [TopologicalSpace B] [T2Space B] {dim m : ℕ}
    {Index : Type*} (charts : Index → OrbifoldChart.{u, v} B dim)
    (faithfulSMul : ∀ i : Index, FaithfulSMul (charts i).IsotropyGroup (charts i).chartSet)
    (linearAction : ∀ i : Index, (charts i).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (linearAction_apply : ∀ (i : Index) (g : (charts i).IsotropyGroup) (x : (charts i).chartSet),
      (g • x).1 = linearAction i g x.1)
    (compat : ∀ (i j : Index), ∀ b ∈ (charts i).targetSet ∩ (charts j).targetSet,
      ∃ k : Index, b ∈ (charts k).targetSet ∧
        Nonempty (ChartTransition (charts k) (charts i)) ∧
        Nonempty (ChartTransition (charts k) (charts j)))
    (C : Fin m → OrbifoldChart.{u, v} B dim)
    (hfaith : ∀ j, FaithfulSMul (C j).IsotropyGroup (C j).chartSet)
    (ρ : ∀ j, (C j).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ j (g : (C j).IsotropyGroup) (x : (C j).chartSet), (g • x).1 = ρ j g x.1)
    (idx : Fin m → Index) (trans : ∀ j, ChartTransition (C j) (charts (idx j)))
    (Q : Fin m → Set (EuclideanSpace ℝ (Fin dim)))
    (hQpoly : ∀ j, Cslib.Polyhedra.IsPolytope (Q j))
    (hQsub : ∀ j, Q j ⊆ (C j).chartSet)
    (hQzero : ∀ j, (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior (Q j))
    (hQinv : ∀ j (g : (C j).IsotropyGroup), ρ j g '' Q j = Q j)
    (k : Fin m)
    {V : Type} [Finite V] (K : AbstractSimplicialComplex V)
    (hKdim : ∀ σ ∈ K, σ.card ≤ dim + 1)
    (f : K.Realization → B) (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (hK_atlas : HasAtlasStarImmersionLifts C K f)
    {s : ℕ} (D W_prev : Fin s → Set B)
    (hD_comp : ∀ j, IsCompact (D j)) (hW_open : ∀ j, IsOpen (W_prev j))
    (hDW : ∀ j, D j ⊆ W_prev j) (hW_range : ∀ j, W_prev j ⊆ Set.range f) :
    ∃ (V_ext : Type) (_ : Finite V_ext) (K_ext : AbstractSimplicialComplex V_ext)
      (f_ext : K_ext.Realization → B),
      (∀ σ ∈ K_ext, σ.card ≤ dim + 1) ∧
      Continuous f_ext ∧
      Function.Injective f_ext ∧
      HasAtlasStarImmersionLifts C K_ext f_ext ∧
      (∀ j : Fin s, D j ⊆ Set.range f_ext) ∧
      (let P_b1 : Set B := (C k).proj '' {z : (C k).chartSet | z.1 ∈ (4 / 5 : ℝ) • Q k}
       let A_faces : Set (Finset V_ext) :=
         {ρ ∈ K_ext.faces | ∃ τ ∈ K_ext.faces, ρ ⊆ τ ∧
           ∃ y : K_ext.Realization, y.1.support ⊆ τ ∧ f_ext y ∈ P_b1}
       ∀ (τ : Face K_ext), (∃ u ∈ τ.1, ({u} : Finset V_ext) ∈ A_faces) →
         ∃ (p : τ.1 → EuclideanSpace ℝ (Fin dim)) (g : StandardSimplex τ.1 → (C k).chartSet),
           (∀ z, (g z).1 = ∑ a : τ.1, z.1 a • p a) ∧
           (∀ z, (C k).proj (g z) = f_ext (K_ext.faceInclusion τ z)) ∧
           TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g) ∧
           (∀ x y : StandardSimplex τ.1, (∀ w ∈ τ.1, 0 < x.1 w) → (∀ w ∈ τ.1, 0 < y.1 w) →
             ∀ h : (C k).IsotropyGroup, h • g x = g x ↔ h • g y = g y)) := by
  classical
  -- Concentric shell radii: `r₁ < r₁₅ < r₂ < r₃ < r₃₅ < r₄ < r₅ < 1`.
  let r₁ : ℝ := 4 / 5
  let r₁₅ : ℝ := 5 / 6
  let r₂ : ℝ := 6 / 7
  let r₃ : ℝ := 8 / 9
  let r₃₅ : ℝ := 9 / 10
  let r₄ : ℝ := 10 / 11
  let r₅ : ℝ := 11 / 12
  let P_e : ℝ → Set (EuclideanSpace ℝ (Fin dim)) := fun t ↦ t • Q k
  let P_b : ℝ → Set B := fun t ↦ (C k).proj '' {z : (C k).chartSet | z.1 ∈ P_e t}
  let U_b : ℝ → Set B := fun t ↦ (C k).proj '' {z : (C k).chartSet | z.1 ∈ interior (P_e t)}
  have hPe_sub : ∀ {t : ℝ}, 0 < t → t < 1 → P_e t ⊆ (C k).chartSet := fun ht0 ht1 ↦
    (smul_polytope_subset_self (hQpoly k) (hQzero k) ht0 ht1).trans (hQsub k)
  have hPe_mono : ∀ {a b : ℝ}, 0 < a → a < b → P_e a ⊆ interior (P_e b) := fun ha hab ↦
    smul_polytope_subset_interior (hQpoly k) (hQzero k) ha hab
  have hPb_sub_Ub : ∀ {a b : ℝ}, 0 < a → a < b → P_b a ⊆ U_b b := fun ha hab ↦
    Set.image_mono fun _ hz ↦ hPe_mono ha hab hz
  have hUb_sub_Pb : ∀ t : ℝ, U_b t ⊆ P_b t := fun t ↦
    Set.image_mono fun z (hz : z.1 ∈ interior (P_e t)) ↦ (interior_subset hz : z.1 ∈ P_e t)
  have hPb_closed : ∀ {t : ℝ}, 0 < t → t < 1 → IsClosed (P_b t) := fun ht0 ht1 ↦
    (isCompact_proj_smul (C k) (hQpoly k) (hPe_sub ht0 ht1)).isClosed
  have hUb_open : ∀ t : ℝ, IsOpen (U_b t) := fun t ↦ isOpen_proj_interior_smul (C k) (Q k) t
  -- Step 1: Four binary shell open covers passed to `exists_iterBary_chart_transfer`.
  let pairA : Fin 4 → ℝ := ![r₁₅, r₂, r₃₅, r₄]
  let pairB : Fin 4 → ℝ := ![r₂, r₃, r₄, r₅]
  have hpair_pos : ∀ i : Fin 4, 0 < pairA i ∧ pairA i < pairB i ∧ pairB i < 1 := by
    intro i; fin_cases i <;> norm_num [pairA, pairB, r₁₅, r₂, r₃, r₃₅, r₄, r₅]
  let W_shell : (i : Fin 4) → Bool → Set K.Realization := fun i b ↦
    if b then f ⁻¹' U_b (pairB i) else f ⁻¹' (P_b (pairA i))ᶜ
  have hW_shell_open : ∀ (i : Fin 4) (b : Bool), IsOpen (W_shell i b) := fun i b ↦ by
    cases b
    · exact (hPb_closed (hpair_pos i).1
        ((hpair_pos i).2.1.trans (hpair_pos i).2.2)).isOpen_compl.preimage hf_cont
    · exact (hUb_open (pairB i)).preimage hf_cont
  have hW_shell_cov : ∀ i : Fin 4, (Set.univ : Set K.Realization) ⊆ ⋃ b : Bool, W_shell i b := by
    intro i x _
    by_cases hx : f x ∈ P_b (pairA i)
    · exact Set.mem_iUnion.mpr ⟨true, hPb_sub_Ub (hpair_pos i).1 (hpair_pos i).2.1 hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  have hS_comp : IsCompact (P_b r₅) :=
    isCompact_proj_smul (C k) (hQpoly k) (hPe_sub (by norm_num [r₅]) (by norm_num [r₅]))
  have hS_sub : P_b r₅ ⊆ (C k).targetSet := by
    rintro _ ⟨z, -, rfl⟩; exact (C k).proj_mem_targetSet z
  obtain ⟨n, hK'_atlas, hK'_star_shell, hK'_transfer⟩ :=
    exists_iterBary_chart_transfer charts faithfulSMul linearAction linearAction_apply compat
      C hfaith ρ hρ idx trans k hS_comp hS_sub K hf_cont hK_atlas
      (ιW := fun _ : Fin 4 ↦ Bool) W_shell hW_shell_open hW_shell_cov
  let K' := iterBaryComplex K (n + 1)
  let V' := iterBaryVertex K (n + 1)
  let h_iter : K'.Realization ≃ₜ K.Realization := iterBaryHomeomorph K (n + 1)
  let f' : K'.Realization → B := f ∘ h_iter
  have _ : Finite V' := iterBaryVertex_finite K (n + 1)
  have hK'dim : ∀ σ ∈ K', σ.card ≤ dim + 1 := iterBaryComplex_card_le K hKdim (n + 1)
  have hf'_cont : Continuous f' := hf_cont.comp h_iter.continuous
  have hf'_inj : Function.Injective f' := hf_inj.comp h_iter.injective
  -- Helper: shell star-refinement dichotomy on `K'`.
  have hshell_star : ∀ (i : Fin 4) (v : V'),
      (∀ σ : Face K', v ∈ σ.1 → f' '' Set.range (K'.faceInclusion σ) ⊆ U_b (pairB i)) ∨
      (∀ σ : Face K', v ∈ σ.1 → f' '' Set.range (K'.faceInclusion σ) ⊆ (P_b (pairA i))ᶜ) := by
    intro i v
    obtain ⟨b, hb⟩ := hK'_star_shell i v
    cases b
    · refine Or.inr fun σ hvσ y hy ↦ ?_
      rcases hy with ⟨_, ⟨z, rfl⟩, rfl⟩
      exact hb σ hvσ ⟨K'.faceInclusion σ z, ⟨z, rfl⟩, rfl⟩
    · refine Or.inl fun σ hvσ y hy ↦ ?_
      rcases hy with ⟨_, ⟨z, rfl⟩, rfl⟩
      exact hb σ hvσ ⟨K'.faceInclusion σ z, ⟨z, rfl⟩, rfl⟩
  -- Step 2: Define the local closed-star subcomplex `L` of simplices in `K'` meeting `P_b r₄`.
  let L_faces : Set (Finset V') :=
    {σ ∈ K'.faces | ∃ τ ∈ K'.faces, σ ⊆ τ ∧
      ∃ x : K'.Realization, x.1.support ⊆ τ ∧ f' x ∈ P_b r₄}
  have hLsub : L_faces ⊆ K'.faces := fun _ h ↦ h.1
  have hLlow : IsRelLowerSet L_faces Finset.Nonempty := by
    rintro σ ⟨hσK', τ, hτK', hστ, x, hxτ, hfx⟩
    exact ⟨K'.isRelLowerSet_faces.prop_of_mem hσK', fun σ' hσ'σ hσ'ne ↦
      ⟨K'.isRelLowerSet_faces.mem_of_le hσK' hσ'σ hσ'ne, τ, hτK', hσ'σ.trans hστ, x, hxτ, hfx⟩⟩
  let V_L : Type := {v : V' // ({v} : Finset V') ∈ L_faces}
  let _ : Finite V_L := Subtype.finite
  let _ : Fintype V_L := Fintype.ofFinite V_L
  obtain ⟨hLO_VL⟩ := exists_linearOrder_of_finite V_L
  let _ : LinearOrder V_L := hLO_VL
  let incl : V_L → V' := Subtype.val
  have hincl_inj : Function.Injective incl := Subtype.val_injective
  let L : AbstractSimplicialComplex V_L :=
    { faces := {σ : Finset V_L | σ.image incl ∈ L_faces}
      isRelLowerSet_faces := by
        intro σ hσ
        have hne : σ.Nonempty := Finset.image_nonempty.mp (hLlow.prop_of_mem hσ)
        refine ⟨hne, fun σ' hσ'σ hσ'ne ↦ ?_⟩
        exact hLlow.mem_of_le hσ (Finset.image_subset_image hσ'σ) (hσ'ne.image incl)
      singleton_mem := fun v ↦ by simpa [incl] using v.2 }
  have hincl_face : ∀ σ ∈ L, σ.image incl ∈ K' := fun σ hσ ↦ hLsub hσ
  let ι_sim : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.SimplicialMap.mk incl hincl_face
  let ι_real : L.Realization → K'.Realization := ι_sim.realizationMap
  have hι_inj : Function.Injective ι_real := fun x y hxy ↦ Subtype.ext <| by
    have h1 := congrArg Subtype.val hxy
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val] at h1
    exact Finsupp.mapDomain_injective hincl_inj h1
  have hι_range : Set.range ι_real = {x : K'.Realization | x.1.support ∈ L_faces} := by
    ext x; constructor
    · rintro ⟨a, rfl⟩
      have hsupp : (ι_real a).1.support = a.1.support.image incl := by
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
        ext w; simp only [Finset.mem_image, Finsupp.mem_support_iff]
        constructor
        · intro hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp
            (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hw))
          exact ⟨u, Finsupp.mem_support_iff.mp hu, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          rwa [show (Finsupp.mapDomain (⇑ι_sim) a.1) (incl u) = a.1 u from
            Finsupp.mapDomain_apply_of_injective hincl_inj a.1 u]
      change (ι_real a).1.support ∈ L_faces
      rw [hsupp]
      exact AbstractSimplicialComplex.support_mem L a
    · intro hx
      have hmemV : ∀ w ∈ x.1.support, ({w} : Finset V') ∈ L_faces := fun w hw ↦
        hLlow.mem_of_le hx (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
      let a0 : V_L →₀ ℝ := Finsupp.comapDomain incl x.1 (hincl_inj.injOn)
      have ha0_supp : a0.support.image incl = x.1.support := by
        ext w; simp only [Finset.mem_image, Finsupp.mem_support_iff, a0,
          Finsupp.comapDomain_apply, incl]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hw; exact ⟨⟨w, hmemV w (Finsupp.mem_support_iff.mpr hw)⟩, hw, rfl⟩
      have ha0_mem : a0 ∈ (standardGeometricComplex L).space := by
        refine TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨?_, ?_, ?_⟩
        · intro u; exact AbstractSimplicialComplex.Realization.nonneg K' x u.1
        · have hsum : a0.sum (fun _ c ↦ c) = x.1.sum (fun _ c ↦ c) := by
            rw [Finsupp.sum, Finsupp.sum, ← ha0_supp, Finset.sum_image (hincl_inj.injOn)]
            rfl
          rw [hsum]; exact AbstractSimplicialComplex.Realization.sum_eq_one K' x
        · change a0.support.image incl ∈ L_faces
          rw [ha0_supp]; exact hx
      refine ⟨⟨a0, ha0_mem⟩, Subtype.ext ?_⟩
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
      ext w
      by_cases hw : w ∈ x.1.support
      · let u : V_L := ⟨w, hmemV w hw⟩
        have h1 : Finsupp.mapDomain (⇑ι_sim) a0 (incl u) = a0 u :=
          Finsupp.mapDomain_apply_of_injective hincl_inj a0 u
        exact h1
      · have hw0 : x.1 w = 0 := Finsupp.notMem_support_iff.mp hw
        rw [hw0]
        by_cases hmem : ({w} : Finset V') ∈ L_faces
        · let u : V_L := ⟨w, hmem⟩
          have h1 : Finsupp.mapDomain (⇑ι_sim) a0 (incl u) = a0 u :=
            Finsupp.mapDomain_apply_of_injective hincl_inj a0 u
          exact h1.trans hw0
        · exact Finsupp.mapDomain_of_notMem_range a0 w (fun ⟨u, hu⟩ ↦ hmem (hu ▸ u.2))
  let f_L : L.Realization → B := f' ∘ ι_real
  have hfL_inj : Function.Injective f_L := hf'_inj.comp hι_inj
  -- Every simplex of `L` maps into `U_b r₅ ⊆ P_b r₅` (by the `(r₄, r₅)` shell cover `i = 3`).
  have hL_S : ∀ σ : Face L, f' '' (ι_real '' Set.range (L.faceInclusion σ)) ⊆ P_b r₅ := by
    intro σ
    obtain ⟨v, hvσ⟩ := L.isRelLowerSet_faces.prop_of_mem σ.2
    obtain ⟨τ, hτK', hvτ, x₀, hx₀τ, hfx₀⟩ := v.2.2
    have hstar_v : ∀ ρ : Face K', v.1 ∈ ρ.1 → f' '' Set.range (K'.faceInclusion ρ) ⊆ U_b r₅ := by
      rcases hshell_star 3 v.1 with h_in | h_out
      · exact h_in
      · exfalso
        have hτv : v.1 ∈ τ := Finset.singleton_subset_iff.mp hvτ
        have hx₀_mem : f' x₀ ∈ f' '' Set.range (K'.faceInclusion ⟨τ, hτK'⟩) := by
          let z₀ : StandardSimplex τ := ⟨x₀.1, by
            rw [Finset.coe_image, mem_standardSimplex_iff]
            exact ⟨fun w ↦ AbstractSimplicialComplex.Realization.nonneg K' x₀ w,
              AbstractSimplicialComplex.Realization.sum_eq_one K' x₀, hx₀τ⟩⟩
          exact ⟨K'.faceInclusion ⟨τ, hτK'⟩ z₀, ⟨z₀, rfl⟩, by
            congr 1; exact Subtype.ext (faceInclusion_val K' ⟨τ, hτK'⟩ z₀)⟩
        exact h_out ⟨τ, hτK'⟩ hτv hx₀_mem hfx₀
    rintro _ ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
    let σ' : Face K' := ⟨σ.1.image incl, hincl_face σ.1 σ.2⟩
    have hvσ' : v.1 ∈ σ'.1 := Finset.mem_image_of_mem incl hvσ
    have hmem' : ι_real (L.faceInclusion σ z) ∈ Set.range (K'.faceInclusion σ') := by
      let z' : StandardSimplex σ'.1 := ⟨(ι_real (L.faceInclusion σ z)).1, by
        rw [Finset.coe_image, mem_standardSimplex_iff]
        refine ⟨fun w ↦ AbstractSimplicialComplex.Realization.nonneg K' _ w,
          AbstractSimplicialComplex.Realization.sum_eq_one K' _, ?_⟩
        have hsub : (L.faceInclusion σ z).1.support ⊆ σ.1 := by
          rw [faceInclusion_val]; exact StandardSimplex.support_subset z
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
        exact Finsupp.mapDomain_support.trans (Finset.image_subset_image hsub)⟩
      exact ⟨z', Subtype.ext (faceInclusion_val K' σ' z')⟩
    exact hUb_sub_Pb r₅ (hstar_v σ' hvσ' ⟨_, hmem', rfl⟩)
  -- Transfer star-immersion lifts & top-vertex isotropy to `(L, f_L)` over `C k`.
  obtain ⟨hL_starLifts, hL_top⟩ := hK'_transfer V_L L incl hincl_inj hincl_face hL_S
  have hL_strat : HasStratifiedLifts L (C k) f_L := hL_starLifts.1
  have hL_star : TauCeti.IsStarImmersion ∞ (liftedMap L (C k) f_L) :=
    isStarImmersion_liftedMap_of_hasStarImmersionLifts (ρ k) (hρ k) hL_starLifts hL_top hfL_inj
  -- Step 3: Smooth `H`-invariant cutoff `χ_k` (`1` on `P_e r₃`, `0` outside `interior (P_e r₃₅)`).
  obtain ⟨χ_k, hχ_diff, hχ_inv, hχ_01, hχ_one, hχ_zero⟩ :=
    exists_invariant_smooth_cutoff (ρ k) (hQpoly k) (hQzero k) (hQinv k)
      (by norm_num [r₃] : (0 : ℝ) < r₃) (by norm_num [r₃, r₃₅] : r₃ < r₃₅)
  -- Step 4: Choose `ε > 0` below shell thickening radii AND Brouwer coverage radii for all `D j`.
  obtain ⟨δ₁, hδ₁, hball₁⟩ := exists_pos_ball_subset_interior_smul_polytope (hQpoly k) (hQzero k)
    (by norm_num [r₁] : (0 : ℝ) < r₁) (by norm_num [r₁, r₁₅] : r₁ < r₁₅)
  obtain ⟨δ₃₅, hδ₃₅, hball₃₅⟩ := exists_pos_ball_subset_interior_smul_polytope (hQpoly k) (hQzero k)
    (by norm_num [r₃₅] : (0 : ℝ) < r₃₅) (by norm_num [r₃₅, r₄] : r₃₅ < r₄)
  let _ : Finite (LiftedVertex L (C k) f_L) := liftedVertex_finite hL_strat
  let _ : Fintype (LiftedVertex L (C k) f_L) := Fintype.ofFinite _
  have hF_cont : Continuous (liftedMap L (C k) f_L) :=
    liftedMap_continuous (ρ k) (hρ k) hL_strat hL_top
  have hF_inj : Function.Injective (liftedMap L (C k) f_L) :=
    liftedMap_injective (ρ k) (hρ k) hL_strat hfL_inj
  -- Surjectivity of `liftedProj` via `edgewiseProj_surjective` at `p = 1`.
  have hliftedProj_surj : Function.Surjective (liftedProj L (C k) f_L) := by
    intro a
    obtain ⟨a', ha'⟩ :=
      (L.edgewiseSubdivisionRealizationHomeomorph (k := 1) one_ne_zero).surjective a
    obtain ⟨x', hx'⟩ := edgewiseProj_surjective (L := L) (C := C k) (f := f_L) (p := 1) hL_strat a'
    refine ⟨liftedEdgewiseRealizationMap L (C k) f_L 1 x', ?_⟩
    rw [← edgewiseSubdivisionRealizationMap_comp_edgewiseProj, hx',
      ← L.edgewiseSubdivisionRealizationHomeomorph_apply one_ne_zero]
    exact ha'
  -- For each `j : Fin s`, build compact `K_j ⊆ interior (Set.range (liftedMap L (C k) f_L))`
  -- and get Brouwer radius `ε_j > 0`.
  let K_cov : Fin s → Set (EuclideanSpace ℝ (Fin dim)) := fun j ↦
    Subtype.val '' ({z : (C k).chartSet | z.1 ∈ P_e r₃₅} ∩ (C k).proj ⁻¹' D j)
  have hKcov_spec : ∀ j : Fin s, ∃ εj > 0,
      ∀ g' : (liftedComplex L (C k) f_L).Realization → EuclideanSpace ℝ (Fin dim),
        Continuous g' →
        (∀ x, ‖g' x - liftedMap L (C k) f_L x‖ ≤ εj) → K_cov j ⊆ Set.range g' := by
    intro j
    have hSc_comp : IsCompact {z : (C k).chartSet | z.1 ∈ P_e r₃₅} := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' {z : (C k).chartSet | z.1 ∈ P_e r₃₅} = P_e r₃₅ := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hx
          exact ⟨⟨x, hPe_sub (by norm_num [r₃₅]) (by norm_num [r₃₅]) hx⟩, hx, rfl⟩
      rw [himg]; exact (hQpoly k).isCompact.image (continuous_const_smul r₃₅)
    have hKj_comp : IsCompact (K_cov j) :=
      (hSc_comp.inter_right ((hD_comp j).isClosed.preimage (C k).proj.continuous)).image
        continuous_subtype_val
    let Uj : Set (EuclideanSpace ℝ (Fin dim)) :=
      interior (P_e r₄) ∩ Subtype.val '' ((C k).proj ⁻¹' W_prev j)
    have hUj_open : IsOpen Uj :=
      isOpen_interior.inter ((C k).isOpen_chartSet.isOpenMap_subtype_val _
        ((hW_open j).preimage (C k).proj.continuous))
    have hKj_sub_Uj : K_cov j ⊆ Uj := by
      rintro _ ⟨z, ⟨hzP, hzD⟩, rfl⟩
      exact ⟨hPe_mono (by norm_num [r₃₅]) (by norm_num [r₃₅, r₄]) hzP, z, hDW j hzD, rfl⟩
    have hUj_sub_range : Uj ⊆ Set.range (liftedMap L (C k) f_L) := by
      rintro x ⟨hx_int, z, hzW, rfl⟩
      have hx_P4 : z.1 ∈ P_e r₄ := interior_subset hx_int
      obtain ⟨wK, hwK⟩ := hW_range j hzW
      let xK' : K'.Realization := h_iter.symm wK
      have hfxK' : f' xK' = (C k).proj z := by simp [f', xK', hwK]
      have hxK'_L : xK'.1.support ∈ L_faces :=
        ⟨AbstractSimplicialComplex.support_mem K' xK', xK'.1.support,
          AbstractSimplicialComplex.support_mem K' xK', Subset.rfl, xK', Subset.rfl,
          hfxK'.symm ▸ ⟨z, hx_P4, rfl⟩⟩
      obtain ⟨a, ha⟩ : xK' ∈ Set.range ι_real := hι_range.symm ▸ hxK'_L
      obtain ⟨y₀, hy₀⟩ := hliftedProj_surj a
      have hproj_eq : (C k).proj (liftedMapChart y₀) = (C k).proj z := by
        rw [liftedMapChart_proj, hy₀]
        change f' (ι_real a) = (C k).proj z
        rw [ha, hfxK']
      have hmk : (Quotient.mk'' (liftedMapChart y₀) :
          Quotient (MulAction.orbitRel (C k).IsotropyGroup (C k).chartSet)) =
          Quotient.mk'' z := (C k).quotientHomeomorph.injective (Subtype.ext hproj_eq)
      obtain ⟨g, hg⟩ := Quotient.exact' hmk.symm
      have hg' : g • liftedMapChart y₀ = z := hg
      refine ⟨liftedRealizationSmul g y₀, ?_⟩
      rw [liftedMap_smul (ρ k) (hρ k) hL_strat hL_top, liftedMap_eq_val, ← hρ k g _, hg']
    exact exists_pos_subset_range_of_norm_sub_le hF_cont hF_inj hKj_comp
      (hKj_sub_Uj.trans (interior_maximal hUj_sub_range hUj_open))
  choose εj hεj_pos hεj_cov using hKcov_spec
  -- Cleanly handle `s = 0` vs `s > 0` for `ε`.
  have hε_exists : ∃ ε₀ > 0, ε₀ ≤ δ₁ ∧ ε₀ ≤ δ₃₅ ∧ ∀ j : Fin s, ε₀ ≤ εj j := by
    by_cases hs : (Finset.univ : Finset (Fin s)).Nonempty
    · refine ⟨min (min δ₁ δ₃₅) ((Finset.univ : Finset (Fin s)).inf' hs εj),
        lt_min (lt_min hδ₁ hδ₃₅) ((Finset.lt_inf'_iff hs).mpr fun j _ ↦ hεj_pos j),
        (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _),
        fun j ↦ (min_le_right _ _).trans (Finset.inf'_le εj (Finset.mem_univ j))⟩
    · refine ⟨min δ₁ δ₃₅, lt_min hδ₁ hδ₃₅, min_le_left _ _, min_le_right _ _,
        fun j ↦ (hs ⟨j, Finset.mem_univ j⟩).elim⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_δ₁, hε₀_δ₃₅, hε₀_j⟩ := hε_exists
  -- Step 5: Equivariant edgewise straightening on `(L, f_L)`.
  obtain ⟨p, fl', f'_edge, hp_ne, -, hfl'_mem, hfl'_star, hfl'_inj, hfl'_cont, hfl'_smul,
      hfl'_close, -, -, -, hfl'_aff, hf'_edge_desc, hf'_edge_cont, hf'_edge_inj, hf'_edge_strat,
      hf'_edge_zero, hf'_edge_star⟩ :=
    exists_equivariant_edgewise_straightening L (C k) (ρ k) (hρ k) f_L hfL_inj
      hL_strat hL_top hL_star χ_k hχ_diff hχ_inv hχ_01 hε₀_pos
  let L_edge := L.edgewiseSubdivision p
  let L_lift := liftedEdgewiseSubdivision L (C k) f_L p
  let _ : Finite (L.EdgewiseVertex p) := inferInstance
  let _ : Finite (LiftedEdgewiseVertex L (C k) f_L p) := inferInstance
  -- Step 6: Build `K_ext := subdivExtComplex K' L_faces L_edge pos_edge`.
  let pos_edge : L.EdgewiseVertex p → K'.Realization := fun u ↦
    ι_real (L.edgewiseSubdivisionRealizationMap p (L_edge.vertex u))
  have hpos_edge_vert : ∀ u : L.EdgewiseVertex p,
      (L.edgewiseSubdivisionRealizationMap p (L_edge.vertex u)).1 = TauCeti.edgewisePoint u.1 := by
    intro u
    rw [L.edgewiseSubdivisionRealizationMap_val, AbstractSimplicialComplex.vertex_val,
      Finsupp.linearCombination_single, one_smul]
  have hpos_edge_hpos : ∀ ρ ∈ L_edge, ∃ σ ∈ L_faces, ∀ u ∈ ρ, (pos_edge u).1.support ⊆ σ := by
    intro ρ hρ
    have hσL_raw :=
      biUnion_image_mem_of_mem_edgewiseSubdivision (K := L.toPreAbstractSimplicialComplex) hρ
    refine ⟨_, hσL_raw, fun u hu ↦ ?_⟩
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    refine Finsupp.mapDomain_support.trans (Finset.image_subset_image fun v hv ↦ ?_)
    rw [hpos_edge_vert u, TauCeti.support_edgewisePoint] at hv
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hv
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨u, hu, l, rfl⟩
  have hpos_edge_K' : ∀ ρ ∈ L_edge, ∃ σ ∈ K', ∀ u ∈ ρ, (pos_edge u).1.support ⊆ σ :=
    fun ρ hρ ↦ let ⟨σ, hσ, hs⟩ := hpos_edge_hpos ρ hρ; ⟨σ, hLsub hσ, hs⟩
  have hpos_edge_eq : affineRealizationMap pos_edge hpos_edge_K' =
      ι_real ∘ L.edgewiseSubdivisionRealizationMap p := by
    funext a; apply Subtype.ext
    rw [affineRealizationMap_val, Function.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      L.edgewiseSubdivisionRealizationMap_val, Finsupp.linearCombination_apply]
    rw [Finsupp.sum, Finsupp.sum]
    change (∑ x ∈ a.1.support, a.1 x • (pos_edge x).1) =
      (Finsupp.mapDomain.addMonoidHom (⇑ι_sim))
        (∑ x ∈ a.1.support, a.1 x • TauCeti.edgewisePoint x.1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change a.1 u • (pos_edge u).1 = Finsupp.mapDomain (⇑ι_sim) (a.1 u • TauCeti.edgewisePoint u.1)
    rw [Finsupp.mapDomain_smul]
    congr 1
    dsimp only [pos_edge]
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, hpos_edge_vert]
  have hpos_edge_inj : Function.Injective (affineRealizationMap pos_edge hpos_edge_K') := by
    rw [hpos_edge_eq]
    exact hι_inj.comp L.edgewiseSubdivisionRealizationMap_injective
  have hpos_edge_range : Set.range (affineRealizationMap pos_edge hpos_edge_K') =
      {x : K'.Realization | x.1.support ∈ L_faces} := by
    rw [hpos_edge_eq, Set.range_comp]
    have hsurj : Function.Surjective (L.edgewiseSubdivisionRealizationMap p) := fun a ↦ by
      obtain ⟨a', ha'⟩ := (L.edgewiseSubdivisionRealizationHomeomorph (k := p) hp_ne).surjective a
      exact ⟨a', by rwa [← L.edgewiseSubdivisionRealizationHomeomorph_apply hp_ne]⟩
    rw [hsurj.range_eq, Set.image_univ]
    exact hι_range
  let K_ext := subdivExtComplex K' L_faces L_edge pos_edge
  let V_ext := SubdivExtVertex K' L_faces (L.EdgewiseVertex p)
  let _ : Finite V_ext := inferInstance
  let h_ext : K_ext.Realization ≃ₜ K'.Realization :=
    subdivExtHomeomorph hLsub hLlow pos_edge hpos_edge_hpos hpos_edge_inj hpos_edge_range
  let inl_ext : L_edge.Realization → K_ext.Realization :=
    subdivExtInlMap K' L_faces L_edge pos_edge
  have hinl_ext_inj : Function.Injective inl_ext := fun a₁ a₂ h ↦ by
    have h1 := congrArg h_ext h
    rw [subdivExtHomeomorph_inl, subdivExtHomeomorph_inl] at h1
    exact hpos_edge_inj h1
  have hK_ext_dim : ∀ σ ∈ K_ext, σ.card ≤ dim + 1 :=
    subdivExtComplex_card_le hLsub hLlow pos_edge hpos_edge_hpos hpos_edge_inj hK'dim
  -- Define `f_ext : |K_ext| → B`: equals `f'_edge` on `range inl_ext`, and `f' ∘ h_ext` outside.
  let F₁ : Set K_ext.Realization := Set.range inl_ext
  let f_ext : K_ext.Realization → B := fun y ↦
    if hy : y ∈ F₁ then f'_edge hy.choose else f' (h_ext y)
  have hf_ext_inl : ∀ a : L_edge.Realization, f_ext (inl_ext a) = f'_edge a := fun a ↦ by
    have hmem : inl_ext a ∈ F₁ := ⟨a, rfl⟩
    simp only [f_ext, hmem, ↓reduceDIte]
    congr 1; exact hinl_ext_inj hmem.choose_spec
  have hf_ext_not_mem : ∀ {y : K_ext.Realization}, y ∉ F₁ → f_ext y = f' (h_ext y) :=
    fun hy ↦ by simp only [f_ext, hy, ↓reduceDIte]
  have hnot_F₁_not_P4 : ∀ {y : K_ext.Realization}, y ∉ F₁ → f' (h_ext y) ∉ P_b r₄ := by
    intro y hy hmem
    have hsupp : (h_ext y).1.support ∈ L_faces :=
      ⟨AbstractSimplicialComplex.support_mem K' (h_ext y), (h_ext y).1.support,
        AbstractSimplicialComplex.support_mem K' (h_ext y), Subset.rfl, h_ext y, Subset.rfl, hmem⟩
    obtain ⟨a, ha⟩ : h_ext y ∈ Set.range (affineRealizationMap pos_edge hpos_edge_K') :=
      hpos_edge_range.symm ▸ hsupp
    have hy_eq : inl_ext a = y := h_ext.injective (by rw [subdivExtHomeomorph_inl, ha])
    exact hy ⟨a, hy_eq⟩
  -- Key agreement lemma: whenever `f' (h_ext y) ∉ U_b r₃₅`, we have `f_ext y = f' (h_ext y)`.
  have hf_ext_eq_outside : ∀ {y : K_ext.Realization},
      f' (h_ext y) ∉ U_b r₃₅ → f_ext y = f' (h_ext y) := by
    intro y hy
    by_cases h1 : y ∈ F₁
    · obtain ⟨a, rfl⟩ := h1
      rw [hf_ext_inl]
      have hha : h_ext (inl_ext a) = ι_real (L.edgewiseSubdivisionRealizationMap p a) := by
        rw [subdivExtHomeomorph_inl, hpos_edge_eq]; rfl
      rw [hha] at hy ⊢
      refine hf'_edge_zero a fun x hx ↦ hχ_zero _ fun hint ↦ hy ?_
      have hproj : (C k).proj (liftedMapChart (liftedEdgewiseRealizationMap L (C k) f_L p x)) =
          f' (ι_real (L.edgewiseSubdivisionRealizationMap p a)) := by
        rw [liftedMapChart_proj, ← edgewiseSubdivisionRealizationMap_comp_edgewiseProj, hx]; rfl
      rw [← hproj, proj_mem_interior_smul_iff (C k) (ρ k) (hρ k) (hQinv k) r₃₅]
      rwa [← liftedMap_eq_val]
    · exact hf_ext_not_mem h1
  -- Step 7: Continuity of `f_ext` via pasting on two closed sets `F₁` and `F₂`.
  have hf_ext_cont : Continuous f_ext := by
    let F₂ : Set K_ext.Realization := {y : K_ext.Realization | f' (h_ext y) ∉ U_b r₃₅}
    have hF₁_closed : IsClosed F₁ := by
      change IsClosed (Set.range inl_ext)
      rw [← Set.image_univ]
      exact (isCompact_univ.image (subdivExtInlMap_continuous pos_edge)).isClosed
    have hF₂_closed : IsClosed F₂ :=
      (hUb_open r₃₅).isClosed_compl.preimage (hf'_cont.comp h_ext.continuous)
    have hcov : F₁ ∪ F₂ = Set.univ := by
      ext y; simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hy : y ∈ F₁
      · exact Or.inl hy
      · exact Or.inr fun hmem ↦ hnot_F₁_not_P4 hy
          (hPb_sub_Ub (by norm_num [r₃₅]) (by norm_num [r₃₅, r₄]) (hUb_sub_Pb r₃₅ hmem) |>
            hUb_sub_Pb r₄)
    have hcont₁ : ContinuousOn f_ext F₁ := by
      let e_inl : L_edge.Realization ≃ₜ F₁ :=
        ((subdivExtInlMap_continuous pos_edge).subtype_mk fun a ↦ ⟨a, rfl⟩).homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (fun a ↦ ⟨inl_ext a, ⟨a, rfl⟩⟩)
            ⟨fun _ _ h ↦ hinl_ext_inj (congrArg Subtype.val h),
             fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : F₁.domRestrict f_ext = f'_edge ∘ e_inl.symm := by
        funext ⟨y, hy⟩
        have h1 : inl_ext (e_inl.symm ⟨y, hy⟩) = y :=
          congrArg Subtype.val (e_inl.apply_symm_apply ⟨y, hy⟩)
        calc
          f_ext y = f_ext (inl_ext (e_inl.symm ⟨y, hy⟩)) := congrArg f_ext h1.symm
          _ = f'_edge (e_inl.symm ⟨y, hy⟩) := hf_ext_inl _
      rw [heq]; exact hf'_edge_cont.comp e_inl.symm.continuous
    have hcont₂ : ContinuousOn f_ext F₂ :=
      (hf'_cont.comp h_ext.continuous).continuousOn.congr fun y hy ↦ hf_ext_eq_outside hy
    exact continuousOn_univ.mp (hcov ▸ hcont₁.union_of_isClosed hcont₂ hF₁_closed hF₂_closed)
  -- Step 8: Injectivity of `f_ext`.
  have hf_ext_inj : Function.Injective f_ext := by
    intro y₁ y₂ heq
    by_cases h1 : y₁ ∈ F₁ <;> by_cases h2 : y₂ ∈ F₁
    · obtain ⟨a₁, rfl⟩ := h1; obtain ⟨a₂, rfl⟩ := h2
      rw [hf_ext_inl, hf_ext_inl] at heq
      rw [hf'_edge_inj heq]
    · exfalso
      have hnot4 : f' (h_ext y₂) ∉ P_b r₄ := hnot_F₁_not_P4 h2
      by_cases hu : f' (h_ext y₁) ∈ U_b r₃₅
      · obtain ⟨a₁, rfl⟩ := h1
        obtain ⟨x₁, hx₁⟩ := edgewiseProj_surjective hL_strat a₁
        let z₁ := liftedMap L (C k) f_L (liftedEdgewiseRealizationMap L (C k) f_L p x₁)
        have hproj_z₁ : (C k).proj (liftedMapChart
            (liftedEdgewiseRealizationMap L (C k) f_L p x₁)) = f' (h_ext (inl_ext a₁)) := by
          rw [liftedMapChart_proj, ← edgewiseSubdivisionRealizationMap_comp_edgewiseProj, hx₁,
            subdivExtHomeomorph_inl, hpos_edge_eq]; rfl
        have hz₁_P35 : z₁ ∈ P_e r₃₅ := by
          have hmem : (C k).proj (liftedMapChart
              (liftedEdgewiseRealizationMap L (C k) f_L p x₁)) ∈ P_b r₃₅ :=
            hproj_z₁.symm ▸ hUb_sub_Pb r₃₅ hu
          rw [proj_mem_smul_iff (C k) (ρ k) (hρ k) (hQinv k) r₃₅] at hmem
          simpa only [z₁, liftedMap_eq_val] using hmem
        have hfl'_P4 : fl' x₁ ∈ P_e r₄ :=
          interior_subset (hball₃₅ z₁ hz₁_P35 (Metric.mem_ball.mpr
            ((hfl'_close x₁).trans_le hε₀_δ₃₅)))
        have hf1_P4 : f_ext (inl_ext a₁) ∈ P_b r₄ := by
          rw [hf_ext_inl, ← hx₁, ← hf'_edge_desc x₁ (hfl'_mem x₁)]
          exact ⟨⟨fl' x₁, hfl'_mem x₁⟩, hfl'_P4, rfl⟩
        rw [heq, hf_ext_not_mem h2] at hf1_P4
        exact hnot4 hf1_P4
      · rw [hf_ext_eq_outside hu, hf_ext_not_mem h2] at heq
        exact h2 (h_ext.injective (hf'_inj heq) ▸ h1)
    · exfalso
      have hnot4 : f' (h_ext y₁) ∉ P_b r₄ := hnot_F₁_not_P4 h1
      by_cases hu : f' (h_ext y₂) ∈ U_b r₃₅
      · obtain ⟨a₂, rfl⟩ := h2
        obtain ⟨x₂, hx₂⟩ := edgewiseProj_surjective hL_strat a₂
        let z₂ := liftedMap L (C k) f_L (liftedEdgewiseRealizationMap L (C k) f_L p x₂)
        have hproj_z₂ : (C k).proj (liftedMapChart
            (liftedEdgewiseRealizationMap L (C k) f_L p x₂)) = f' (h_ext (inl_ext a₂)) := by
          rw [liftedMapChart_proj, ← edgewiseSubdivisionRealizationMap_comp_edgewiseProj, hx₂,
            subdivExtHomeomorph_inl, hpos_edge_eq]; rfl
        have hz₂_P35 : z₂ ∈ P_e r₃₅ := by
          have hmem : (C k).proj (liftedMapChart
              (liftedEdgewiseRealizationMap L (C k) f_L p x₂)) ∈ P_b r₃₅ :=
            hproj_z₂.symm ▸ hUb_sub_Pb r₃₅ hu
          rw [proj_mem_smul_iff (C k) (ρ k) (hρ k) (hQinv k) r₃₅] at hmem
          simpa only [z₂, liftedMap_eq_val] using hmem
        have hfl'_P4 : fl' x₂ ∈ P_e r₄ :=
          interior_subset (hball₃₅ z₂ hz₂_P35 (Metric.mem_ball.mpr
            ((hfl'_close x₂).trans_le hε₀_δ₃₅)))
        have hf2_P4 : f_ext (inl_ext a₂) ∈ P_b r₄ := by
          rw [hf_ext_inl, ← hx₂, ← hf'_edge_desc x₂ (hfl'_mem x₂)]
          exact ⟨⟨fl' x₂, hfl'_mem x₂⟩, hfl'_P4, rfl⟩
        rw [← heq, hf_ext_not_mem h1] at hf2_P4
        exact hnot4 hf2_P4
      · rw [hf_ext_not_mem h1, hf_ext_eq_outside hu] at heq
        exact h1 (h_ext.injective (hf'_inj heq) ▸ h2)
    · rw [hf_ext_not_mem h1, hf_ext_not_mem h2] at heq
      exact h_ext.injective (hf'_inj heq)
  -- Step 9: Previously covered compact sets `D j` remain in `Set.range f_ext`.
  have hD_range : ∀ j : Fin s, D j ⊆ Set.range f_ext := by
    intro j b hbD
    by_cases hb35 : b ∈ P_b r₃₅
    · obtain ⟨z, hzP35, rfl⟩ := hb35
      let e_lift : L_lift.Realization ≃ₜ (liftedComplex L (C k) f_L).Realization :=
        @AbstractSimplicialComplex.edgewiseSubdivisionRealizationHomeomorph _
          (liftedVertexLinearOrder L (C k) f_L) (liftedComplex L (C k) f_L) p hp_ne
      let g' : (liftedComplex L (C k) f_L).Realization → EuclideanSpace ℝ (Fin dim) :=
        fl' ∘ e_lift.symm
      have hg'_cont : Continuous g' := hfl'_cont.comp e_lift.symm.continuous
      have hg'_close : ∀ x, ‖g' x - liftedMap L (C k) f_L x‖ ≤ εj j := fun x ↦ by
        have h1 := hfl'_close (e_lift.symm x)
        have h2 : liftedEdgewiseRealizationMap L (C k) f_L p (e_lift.symm x) = x := by
          change @AbstractSimplicialComplex.edgewiseSubdivisionRealizationMap _
            (liftedVertexLinearOrder L (C k) f_L) (liftedComplex L (C k) f_L) p (e_lift.symm x) = x
          rw [← @AbstractSimplicialComplex.edgewiseSubdivisionRealizationHomeomorph_apply _
            (liftedVertexLinearOrder L (C k) f_L) (liftedComplex L (C k) f_L) p hp_ne]
          exact e_lift.apply_symm_apply x
        rw [h2] at h1
        exact h1.le.trans (hε₀_j j)
      have hzK : z.1 ∈ K_cov j := ⟨z, ⟨hzP35, hbD⟩, rfl⟩
      obtain ⟨x_l, hx_l⟩ := hεj_cov j g' hg'_cont hg'_close hzK
      let x := e_lift.symm x_l
      refine ⟨inl_ext (edgewiseProj x), ?_⟩
      rw [hf_ext_inl, ← hf'_edge_desc x (hfl'_mem x)]
      congr 1; exact Subtype.ext hx_l
    · obtain ⟨wK, hwK⟩ := hW_range j (hDW j hbD)
      let y : K_ext.Realization := h_ext.symm (h_iter.symm wK)
      have hfy : f' (h_ext y) = b := by simp [f', y, hwK]
      refine ⟨y, ?_⟩
      rw [hf_ext_eq_outside (fun hmem ↦ hb35 (hfy ▸ hUb_sub_Pb r₃₅ hmem)), hfy]
  -- Step 10: `HasAtlasStarImmersionLifts C K_ext f_ext`.
  have hK_ext_base_atlas : HasAtlasStarImmersionLifts C K_ext (f' ∘ h_ext) := by
    have haff_inj : Function.Injective (affineRealizationMap (subdivExtPos K' L_faces pos_edge)
        (subdivExtPos_hpos hLsub pos_edge hpos_edge_hpos)) := fun y₁ y₂ h ↦
      h_ext.injective (by rwa [subdivExtHomeomorph_apply, subdivExtHomeomorph_apply])
    have h1 := hasAtlasStarImmersionLifts_comp_affineRealizationMap C ρ hρ hK'_atlas
      (subdivExtPos K' L_faces pos_edge) (subdivExtPos_hpos hLsub pos_edge hpos_edge_hpos)
      haff_inj
    have heq : f' ∘ h_ext = f' ∘ affineRealizationMap (subdivExtPos K' L_faces pos_edge)
        (subdivExtPos_hpos hLsub pos_edge hpos_edge_hpos) := funext fun y ↦ by
      rw [Function.comp_apply, Function.comp_apply, subdivExtHomeomorph_apply]
    rwa [heq]
  -- Helper: if a face `τ` of `K_ext` has `f' (h_ext (K_ext.vertex v)) ∈ P_b r₄` for some `v ∈ τ`,
  -- then `τ` is purely in `Sum.inl` (i.e., a face of `L_edge`).
  have hface_pure_inl : ∀ (τ : Face K_ext) (v : V_ext), v ∈ τ.1 →
      f' (h_ext (K_ext.vertex v)) ∈ P_b r₄ →
      ∃ ρ : Face L_edge, τ.1 = ρ.1.map Function.Embedding.inl := by
    intro τ v hvτ hvP4
    obtain ⟨hτne, ρ_f, C_chain, hτeq, -, hρL, hρC⟩ := τ.2
    have hCempty : C_chain = ∅ := by
      by_contra hCne
      obtain ⟨σC, hσC⟩ := Finset.nonempty_iff_ne_empty.mpr hCne
      have hv_in_σC : (h_ext (K_ext.vertex v)).1.support ⊆ σC.1 := by
        have hv_mem := hvτ; rw [hτeq] at hv_mem
        rcases Finset.mem_union.mp hv_mem with h1 | h2
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
          change (h_ext (K_ext.vertex (Sum.inl u))).1.support ⊆ σC.1
          have hvpos : h_ext (K_ext.vertex (Sum.inl u)) = pos_edge u := by
            rw [subdivExtHomeomorph_apply, affineRealizationMap_vertex, subdivExtPos_inl]
          rw [hvpos]; exact hρC ⟨u, hu⟩ σC hσC u hu
        · obtain ⟨σ', hσ', rfl⟩ := Finset.mem_map.mp h2
          exfalso
          have hsupp : (h_ext (K_ext.vertex (Sum.inr σ'))).1.support = σ'.1 := by
            rw [subdivExtHomeomorph_apply, affineRealizationMap_vertex, subdivExtPos_inr]
            exact support_faceBarycenter ⟨σ'.1, σ'.2.1⟩
          exact σ'.2.2 ⟨σ'.2.1, σ'.1, σ'.2.1, Subset.rfl,
            h_ext (K_ext.vertex (Sum.inr σ')), hsupp.le, hvP4⟩
      exact σC.2.2 ⟨σC.2.1, σC.1, σC.2.1, Subset.rfl,
        h_ext (K_ext.vertex v), hv_in_σC, hvP4⟩
    subst hCempty
    simp only [Finset.map_empty, Finset.union_empty] at hτeq
    have hρne : ρ_f.Nonempty := by
      obtain ⟨w, hw⟩ := hτne; rw [hτeq] at hw
      obtain ⟨u, hu, _⟩ := Finset.mem_map.mp hw; exact ⟨u, hu⟩
    exact ⟨⟨ρ_f, hρL hρne⟩, hτeq⟩
  have hK_ext_atlas : HasAtlasStarImmersionLifts C K_ext f_ext := by
    intro v
    by_cases hv4 : f' (h_ext (K_ext.vertex v)) ∈ P_b r₄
    · -- Case A: every face containing `v` lies purely in `L_edge` (`Sum.inl`), use chart `C k`.
      refine ⟨k, ?_, ?_⟩
      · intro τ hvτ
        obtain ⟨ρ_f, hτρ⟩ := hface_pure_inl τ v hvτ hv4
        obtain ⟨gρ, hgρp, hgρi, hgρs⟩ := hf'_edge_strat ρ_f
        let toRho : StandardSimplex τ.1 → StandardSimplex ρ_f.1 := fun z ↦
          mkStandardSimplex ρ_f.1 (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn)
            (fun u ↦ StandardSimplex.nonneg z (Sum.inl u))
            (by
              have hsupp : (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn).support.map
                  Function.Embedding.inl = z.1.support := by
                ext w; simp only [Finset.mem_map, Finsupp.mem_support_iff,
                  Finsupp.comapDomain_apply, Function.Embedding.inl_apply]
                constructor
                · rintro ⟨u, hu, rfl⟩; exact hu
                · intro hw
                  have hwt : w ∈ τ.1 :=
                    StandardSimplex.support_subset z (Finsupp.mem_support_iff.mpr hw)
                  rw [hτρ] at hwt; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hwt
                  exact ⟨u, hw, rfl⟩
              calc
                (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn).sum (fun _ c ↦ c) =
                    ∑ u ∈ (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn).support,
                      z.1 (Function.Embedding.inl u) := rfl
                _ = ∑ w ∈ z.1.support, z.1 w :=
                    (Finset.sum_map _ Function.Embedding.inl (fun w ↦ z.1 w)).symm.trans
                      (congrArg (fun s ↦ ∑ w ∈ s, z.1 w) hsupp)
                _ = 1 := StandardSimplex.sum_eq_one z)
            (fun u hu ↦ by
              have hu' : Sum.inl u ∈ z.1.support :=
                Finsupp.mem_support_iff.mpr (by
                  simpa only [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp hu)
              have hwt : Sum.inl u ∈ τ.1 := StandardSimplex.support_subset z hu'
              rw [hτρ] at hwt; obtain ⟨u', hu', heq⟩ := Finset.mem_map.mp hwt
              exact Sum.inl_injective heq ▸ hu')
        have htoRho_inl : ∀ z, inl_ext (L_edge.faceInclusion ρ_f (toRho z)) =
            K_ext.faceInclusion τ z := fun z ↦ Subtype.ext <| by
          rw [subdivExtInlMap_val, faceInclusion_val, faceInclusion_val]
          ext w
          cases w with
          | inl u =>
              rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
              rfl
          | inr σ' =>
              rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
              symm; refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
              have hwt := StandardSimplex.support_subset z hmem
              rw [hτρ] at hwt; obtain ⟨_, _, hne⟩ := Finset.mem_map.mp hwt
              simp at hne
        refine ⟨gρ ∘ toRho, ?_, ?_, ?_⟩
        · intro z; rw [Function.comp_apply, hgρp, ← hf_ext_inl, htoRho_inl]
        · let Llin : (τ.1 → ℝ) →ₗ[ℝ] (ρ_f.1 → ℝ) :=
            { toFun := fun f_v u ↦ f_v ⟨Sum.inl u.1, hτρ ▸ Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          refine hgρi.comp_linear Llin (fun z ↦ funext fun u ↦ rfl)
            (fun f_v _ hf_v ↦ funext fun w ↦ ?_)
          have hwt : w.1 ∈ ρ_f.1.map Function.Embedding.inl := hτρ ▸ w.2
          obtain ⟨u, hu, huw⟩ := Finset.mem_map.mp hwt
          have := congrFun hf_v ⟨u, hu⟩
          have hw_eq : (⟨Sum.inl u, hτρ ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩ : τ.1) = w :=
            Subtype.ext huw
          simpa only [Llin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hw_eq] using this
        · intro x y hx hy h
          exact (hgρs (toRho x) (toRho y)
            (fun u hu ↦ hx (Sum.inl u) (hτρ ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩))
            (fun u hu ↦ hy (Sum.inl u) (hτρ ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩)) h).1
      · intro τ₁ τ₂ hv₁ hv₂ g₁ g₂ hg₁p hg₁i _ hg₂p hg₂i _ b x b' y u hbb' hgb hdu₁ hdu₂
        obtain ⟨ρ₁, hτρ₁⟩ := hface_pure_inl τ₁ v hv₁ hv4
        obtain ⟨ρ₂, hτρ₂⟩ := hface_pure_inl τ₂ v hv₂ hv4
        let fromRho : ∀ {τ_f : Face K_ext} {ρ_f : Face L_edge},
            τ_f.1 = ρ_f.1.map Function.Embedding.inl →
            StandardSimplex ρ_f.1 → StandardSimplex τ_f.1 := fun {τ_f} {ρ_f} hτρ z ↦
          mkStandardSimplex τ_f.1 (Finsupp.mapDomain Sum.inl z.1)
            (fun w ↦ by
              cases w with
              | inl a =>
                  rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                  exact StandardSimplex.nonneg z a
              | inr _ => rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)])
            (by
              rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
              exact StandardSimplex.sum_eq_one z)
            (fun w hw ↦ by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
              exact hτρ ▸ Finset.mem_map.mpr ⟨a, StandardSimplex.support_subset z ha, rfl⟩)
        let toRho : ∀ {τ_f : Face K_ext} {ρ_f : Face L_edge},
            τ_f.1 = ρ_f.1.map Function.Embedding.inl →
            StandardSimplex τ_f.1 → StandardSimplex ρ_f.1 := fun {τ_f} {ρ_f} hτρ z ↦
          mkStandardSimplex ρ_f.1 (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn)
            (fun a ↦ StandardSimplex.nonneg z (Sum.inl a))
            (by
              have hsupp : (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn).support.map
                  Function.Embedding.inl = z.1.support := by
                ext w; simp only [Finset.mem_map, Finsupp.mem_support_iff,
                  Finsupp.comapDomain_apply, Function.Embedding.inl_apply]
                constructor
                · rintro ⟨a, ha, rfl⟩; exact ha
                · intro hw
                  have hwt := StandardSimplex.support_subset z (Finsupp.mem_support_iff.mpr hw)
                  rw [hτρ] at hwt; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hwt
                  exact ⟨a, hw, rfl⟩
              calc
                (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn).sum (fun _ c ↦ c) =
                    ∑ a ∈ (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn).support,
                      z.1 (Function.Embedding.inl a) := rfl
                _ = ∑ w ∈ z.1.support, z.1 w :=
                    (Finset.sum_map _ Function.Embedding.inl (fun w ↦ z.1 w)).symm.trans
                      (congrArg (fun s ↦ ∑ w ∈ s, z.1 w) hsupp)
                _ = 1 := StandardSimplex.sum_eq_one z)
            (fun a ha ↦ by
              have ha' : Sum.inl a ∈ z.1.support :=
                Finsupp.mem_support_iff.mpr (by
                  simpa only [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp ha)
              have hwt := StandardSimplex.support_subset z ha'
              rw [hτρ] at hwt; obtain ⟨a', ha', heq⟩ := Finset.mem_map.mp hwt
              exact Sum.inl_injective heq ▸ ha')
        have hfrom_to : ∀ {τ_f : Face K_ext} {ρ_f : Face L_edge}
            (hτρ : τ_f.1 = ρ_f.1.map Function.Embedding.inl) (z : StandardSimplex τ_f.1),
            fromRho hτρ (toRho hτρ z) = z := fun {τ_f} {ρ_f} hτρ z ↦ Subtype.ext <| by
          ext w; cases w with
          | inl a => exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ a
          | inr σ' =>
              change Finsupp.mapDomain Sum.inl _ (Sum.inr σ') = z.1 (Sum.inr σ')
              rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
              symm; refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
              have hwt := StandardSimplex.support_subset z hmem
              rw [hτρ] at hwt; obtain ⟨_, _, hne⟩ := Finset.mem_map.mp hwt
              simp only [Function.Embedding.inl_apply, reduceCtorEq] at hne
        have hfrom_cont : ∀ {τ_f : Face K_ext} {ρ_f : Face L_edge}
            (hτρ : τ_f.1 = ρ_f.1.map Function.Embedding.inl),
            Continuous (fromRho hτρ) := fun {τ_f} {ρ_f} hτρ ↦ by
          refine continuous_induced_rng.mpr (continuous_pi fun w ↦ ?_)
          cases w with
          | inl a =>
              have hEq : (fun z : StandardSimplex ρ_f.1 ↦ (fromRho hτρ z).1 (Sum.inl a)) =
                  fun z ↦ z.1 a := funext fun z ↦
                Finsupp.mapDomain_apply_of_injective Sum.inl_injective z.1 a
              change Continuous (fun z : StandardSimplex ρ_f.1 ↦ (fromRho hτρ z).1 (Sum.inl a))
              rw [hEq]
              exact (continuous_apply a).comp continuous_induced_dom
          | inr σ' =>
              have hEq : (fun z : StandardSimplex ρ_f.1 ↦ (fromRho hτρ z).1 (Sum.inr σ')) =
                  fun _ ↦ 0 := funext fun z ↦ Finsupp.mapDomain_of_notMem_range z.1 _ (by simp)
              change Continuous (fun z : StandardSimplex ρ_f.1 ↦ (fromRho hτρ z).1 (Sum.inr σ'))
              rw [hEq]; exact continuous_const
        have hfrom_face : ∀ {τ_f : Face K_ext} {ρ_f : Face L_edge}
            (hτρ : τ_f.1 = ρ_f.1.map Function.Embedding.inl) (z : StandardSimplex ρ_f.1),
            K_ext.faceInclusion τ_f (fromRho hτρ z) = inl_ext (L_edge.faceInclusion ρ_f z) :=
          fun _ _ ↦ Subtype.ext (by
            rw [faceInclusion_val, subdivExtInlMap_val, faceInclusion_val]; rfl)
        have hfrom_line : ∀ {τ_f : Face K_ext} {ρ_f : Face L_edge}
            (hτρ : τ_f.1 = ρ_f.1.map Function.Embedding.inl) (p₀ q₀ : StandardSimplex τ_f.1)
            (t : unitInterval),
            fromRho hτρ (StandardSimplex.lineMap (toRho hτρ p₀) (toRho hτρ q₀) t) =
              StandardSimplex.lineMap p₀ q₀ t := fun {τ_f} {ρ_f} hτρ p₀ q₀ t ↦ Subtype.ext <| by
          ext w; cases w with
          | inl a =>
              rw [show (fromRho hτρ _).1 (Sum.inl a) =
                (StandardSimplex.lineMap (toRho hτρ p₀) (toRho hτρ q₀) t).1 a from
                Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ a]
              simp only [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module,
                Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rfl
          | inr σ' =>
              rw [show (fromRho hτρ _).1 (Sum.inr σ') = 0 from
                Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
              have hz0 : ∀ z : StandardSimplex τ_f.1, z.1 (Sum.inr σ') = 0 := fun z ↦
                Finsupp.notMem_support_iff.mp fun hmem ↦ by
                  have hwt := StandardSimplex.support_subset z hmem
                  rw [hτρ] at hwt; obtain ⟨_, _, hne⟩ := Finset.mem_map.mp hwt
                  simp only [Function.Embedding.inl_apply, reduceCtorEq] at hne
              simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module,
                hz0 p₀, hz0 q₀]
        have hres := hf'_edge_star ρ₁ ρ₂ (g₁ ∘ fromRho hτρ₁) (g₂ ∘ fromRho hτρ₂)
          ((continuous_induced_rng.mpr hg₁i.continuous).comp (hfrom_cont hτρ₁))
          ((continuous_induced_rng.mpr hg₂i.continuous).comp (hfrom_cont hτρ₂))
          (fun z ↦ by
            rw [Function.comp_apply, hg₁p, hfrom_face hτρ₁]
            exact hf_ext_inl (L_edge.faceInclusion ρ₁ z))
          (fun z ↦ by
            rw [Function.comp_apply, hg₂p, hfrom_face hτρ₂]
            exact hf_ext_inl (L_edge.faceInclusion ρ₂ z))
          (toRho hτρ₁ b) (toRho hτρ₁ x) (toRho hτρ₂ b') (toRho hτρ₂ y) u
          (by ext a; exact congrFun (congrArg DFunLike.coe hbb') (Sum.inl a))
          (by simp only [Function.comp_apply, hfrom_to]; exact hgb)
          (by
            have hfun : (Subtype.val ∘ (g₁ ∘ fromRho hτρ₁) ∘
                StandardSimplex.lineMap (toRho hτρ₁ b) (toRho hτρ₁ x)) =
                Subtype.val ∘ g₁ ∘ StandardSimplex.lineMap b x :=
              funext fun t ↦ by simp only [Function.comp_apply, hfrom_line]
            rwa [hfun])
          (by
            have hfun : (Subtype.val ∘ (g₂ ∘ fromRho hτρ₂) ∘
                StandardSimplex.lineMap (toRho hτρ₂ b') (toRho hτρ₂ y)) =
                Subtype.val ∘ g₂ ∘ StandardSimplex.lineMap b' y :=
              funext fun t ↦ by simp only [Function.comp_apply, hfrom_line]
            rwa [hfun])
        refine ⟨?_, ?_⟩
        · have h1 := congrArg (Finsupp.mapDomain (Sum.inl : L.EdgewiseVertex p → V_ext)) hres.1
          change (fromRho hτρ₁ (toRho hτρ₁ x)).1 = (fromRho hτρ₂ (toRho hτρ₂ y)).1 at h1
          rwa [hfrom_to, hfrom_to] at h1
        · simpa only [Function.comp_apply, hfrom_to] using hres.2
    · -- Case B: `f' (h_ext (K_ext.vertex v)) ∉ P_b r₄`, so `f_ext = f' ∘ h_ext` on star of `v`.
      obtain ⟨j, hj_lift, hj_star⟩ := hK_ext_base_atlas v
      have hstar_eq : ∀ (τ : Face K_ext), v ∈ τ.1 → ∀ z : StandardSimplex τ.1,
          f_ext (K_ext.faceInclusion τ z) = (f' ∘ h_ext) (K_ext.faceInclusion τ z) := by
        intro τ hvτ z
        refine hf_ext_eq_outside fun hmem ↦ ?_
        obtain ⟨σ, hσK', hτ_sub⟩ := subdivExtPos_hpos hLsub pos_edge hpos_edge_hpos τ.1 τ.2
        have hv_ne : (h_ext (K_ext.vertex v)).1.support.Nonempty :=
          K'.isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem K' _)
        obtain ⟨u, hu⟩ := hv_ne
        have hu_pos : (subdivExtPos K' L_faces pos_edge v).1 = (h_ext (K_ext.vertex v)).1 := by
          rw [subdivExtHomeomorph_apply, affineRealizationMap_vertex]
        have huσ : u ∈ σ := hτ_sub v hvτ (hu_pos ▸ hu)
        have hmem_v : f' (h_ext (K_ext.vertex v)) ∈
            f' '' Set.range (K'.faceInclusion ⟨σ, hσK'⟩) := by
          let zv : StandardSimplex σ := mkStandardSimplex σ (h_ext (K_ext.vertex v)).1
            (fun w ↦ AbstractSimplicialComplex.Realization.nonneg K' _ w)
            (AbstractSimplicialComplex.Realization.sum_eq_one K' _)
            (hu_pos ▸ hτ_sub v hvτ)
          exact ⟨K'.faceInclusion ⟨σ, hσK'⟩ zv, ⟨zv, rfl⟩,
            congrArg f' (Subtype.ext (faceInclusion_val K' ⟨σ, hσK'⟩ zv))⟩
        have hmem_z : f' (h_ext (K_ext.faceInclusion τ z)) ∈
            f' '' Set.range (K'.faceInclusion ⟨σ, hσK'⟩) := by
          have hz_supp : (h_ext (K_ext.faceInclusion τ z)).1.support ⊆ σ := by
            intro w hw
            rw [subdivExtHomeomorph_apply, affineRealizationMap_val, Finsupp.mem_support_iff] at hw
            by_contra hwσ; apply hw
            rw [Finsupp.sum_apply]
            refine Finset.sum_eq_zero fun a ha ↦ ?_
            have haτ : a ∈ τ.1 := StandardSimplex.support_subset z (by
              rwa [← faceInclusion_val K_ext τ z])
            have ha0 : (subdivExtPos K' L_faces pos_edge a).1 w = 0 :=
              Finsupp.notMem_support_iff.mp fun hwa ↦ hwσ (hτ_sub a haτ hwa)
            dsimp only
            rw [Finsupp.smul_apply, smul_eq_mul, ha0, mul_zero]
          let zz : StandardSimplex σ := mkStandardSimplex σ (h_ext (K_ext.faceInclusion τ z)).1
            (fun w ↦ AbstractSimplicialComplex.Realization.nonneg K' _ w)
            (AbstractSimplicialComplex.Realization.sum_eq_one K' _)
            hz_supp
          exact ⟨K'.faceInclusion ⟨σ, hσK'⟩ zz, ⟨zz, rfl⟩,
            congrArg f' (Subtype.ext (faceInclusion_val K' ⟨σ, hσK'⟩ zz))⟩
        rcases hshell_star 2 u with h_in | h_out
        · exact hv4 (hUb_sub_Pb r₄ (h_in ⟨σ, hσK'⟩ huσ hmem_v))
        · exact h_out ⟨σ, hσK'⟩ huσ hmem_z (hUb_sub_Pb r₃₅ hmem)
      refine ⟨j, fun τ hvτ ↦ ?_, fun τ₁ τ₂ hv₁ hv₂ g₁ g₂ hg₁p hg₁i hg₁s hg₂p hg₂i hg₂s ↦ ?_⟩
      · obtain ⟨g, hgp, hgi, hgs⟩ := hj_lift τ hvτ
        exact ⟨g, fun z ↦ (hgp z).trans (hstar_eq τ hvτ z).symm, hgi, hgs⟩
      · exact hj_star τ₁ τ₂ hv₁ hv₂ g₁ g₂
          (fun z ↦ (hg₁p z).trans (hstar_eq τ₁ hv₁ z)) hg₁i hg₁s
          (fun z ↦ (hg₂p z).trans (hstar_eq τ₂ hv₂ z)) hg₂i hg₂s
  -- Step 11: Affine stratified lifts on every face of `K_ext` sharing a vertex with `A_faces`.
  let A_faces : Set (Finset V_ext) :=
    {ρ ∈ K_ext.faces | ∃ τ ∈ K_ext.faces, ρ ⊆ τ ∧
      ∃ y : K_ext.Realization, y.1.support ⊆ τ ∧ f_ext y ∈ P_b r₁}
  refine ⟨V_ext, inferInstance, K_ext, f_ext, hK_ext_dim, hf_ext_cont, hf_ext_inj,
    hK_ext_atlas, hD_range, ?_⟩
  dsimp only
  intro τ ⟨u, huτ, huA⟩
  obtain ⟨-, τ₀, hτ₀K, huτ₀, y₀, hy₀τ₀, hfy₀⟩ := huA
  -- Claim 1: `f' (h_ext y₀) ∈ P_b r₁₅`.
  have hfy₀_15 : f' (h_ext y₀) ∈ P_b r₁₅ := by
    by_cases hy₀F : y₀ ∈ F₁
    · obtain ⟨a₀, rfl⟩ := hy₀F
      obtain ⟨x₀, hx₀⟩ := edgewiseProj_surjective hL_strat a₀
      have hfl'_P1 : fl' x₀ ∈ P_e r₁ := by
        have hmem : (C k).proj ⟨fl' x₀, hfl'_mem x₀⟩ ∈ P_b r₁ := by
          rw [hf'_edge_desc, hx₀, ← hf_ext_inl]; exact hfy₀
        rwa [proj_mem_smul_iff (C k) (ρ k) (hρ k) (hQinv k) r₁] at hmem
      let z₀ := liftedMap L (C k) f_L (liftedEdgewiseRealizationMap L (C k) f_L p x₀)
      have hz₀_P15 : z₀ ∈ P_e r₁₅ :=
        interior_subset (hball₁ (fl' x₀) hfl'_P1 (Metric.mem_ball.mpr
          (by rw [dist_comm]; exact (hfl'_close x₀).trans_le hε₀_δ₁)))
      have hproj_z₀ : (C k).proj (liftedMapChart
          (liftedEdgewiseRealizationMap L (C k) f_L p x₀)) = f' (h_ext (inl_ext a₀)) := by
        rw [liftedMapChart_proj, ← edgewiseSubdivisionRealizationMap_comp_edgewiseProj, hx₀,
          subdivExtHomeomorph_inl, hpos_edge_eq]; rfl
      rw [← hproj_z₀]
      exact ⟨liftedMapChart _, by
        change (liftedMapChart _).1 ∈ P_e r₁₅
        rwa [← liftedMap_eq_val], rfl⟩
    · rw [hf_ext_not_mem hy₀F] at hfy₀
      exact hUb_sub_Pb r₁₅ (hPb_sub_Ub (by norm_num [r₁]) (by norm_num [r₁, r₁₅]) hfy₀)
  -- Helper: any point `y` with `y.1.support ⊆ σ_ext` maps under `h_ext` into the support face `σ`.
  have hmem_face_of_supp : ∀ {τ_e : Face K_ext} {σ : Face K'}
      (hsub : ∀ w ∈ τ_e.1, (subdivExtPos K' L_faces pos_edge w).1.support ⊆ σ.1)
      (y : K_ext.Realization), y.1.support ⊆ τ_e.1 →
      f' (h_ext y) ∈ f' '' Set.range (K'.faceInclusion σ) := by
    intro τ_e σ hsub y hy
    have hysupp : (h_ext y).1.support ⊆ σ.1 := by
      intro w hw
      rw [subdivExtHomeomorph_apply, affineRealizationMap_val, Finsupp.mem_support_iff] at hw
      by_contra hwσ; apply hw
      rw [Finsupp.sum_apply]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha0 : (subdivExtPos K' L_faces pos_edge a).1 w = 0 :=
        Finsupp.notMem_support_iff.mp fun hwa ↦ hwσ (hsub a (hy ha) hwa)
      dsimp only
      rw [Finsupp.smul_apply, smul_eq_mul, ha0, mul_zero]
    let zy : StandardSimplex σ.1 := mkStandardSimplex σ.1 (h_ext y).1
      (fun w ↦ AbstractSimplicialComplex.Realization.nonneg K' _ w)
      (AbstractSimplicialComplex.Realization.sum_eq_one K' _)
      hysupp
    exact ⟨K'.faceInclusion σ zy, ⟨zy, rfl⟩, congrArg f' (Subtype.ext (faceInclusion_val K' σ zy))⟩
  -- Claim 2: `f' (h_ext (K_ext.vertex u)) ∈ P_b r₂` (via `(r₁₅, r₂)` shell cover `i = 0`).
  have hfu_2 : f' (h_ext (K_ext.vertex u)) ∈ P_b r₂ := by
    obtain ⟨σ₀, hσ₀K', hτ₀_sub⟩ := subdivExtPos_hpos hLsub pos_edge hpos_edge_hpos τ₀ hτ₀K
    have hu_ne : (h_ext (K_ext.vertex u)).1.support.Nonempty :=
      K'.isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem K' _)
    obtain ⟨w₀, hw₀⟩ := hu_ne
    have hu_pos : (subdivExtPos K' L_faces pos_edge u).1 = (h_ext (K_ext.vertex u)).1 := by
      rw [subdivExtHomeomorph_apply, affineRealizationMap_vertex]
    have hw₀σ₀ : w₀ ∈ σ₀ := hτ₀_sub u (Finset.singleton_subset_iff.mp huτ₀) (hu_pos ▸ hw₀)
    have hmem_y₀ := hmem_face_of_supp (τ_e := ⟨τ₀, hτ₀K⟩) (σ := ⟨σ₀, hσ₀K'⟩) hτ₀_sub y₀ hy₀τ₀
    have hmem_u := hmem_face_of_supp (τ_e := ⟨τ₀, hτ₀K⟩) (σ := ⟨σ₀, hσ₀K'⟩) hτ₀_sub
      (K_ext.vertex u) (by
        rw [AbstractSimplicialComplex.vertex_val]
        exact Finsupp.support_single_subset.trans huτ₀)
    rcases hshell_star 0 w₀ with h_in | h_out
    · exact hUb_sub_Pb r₂ (h_in ⟨σ₀, hσ₀K'⟩ hw₀σ₀ hmem_u)
    · exact (h_out ⟨σ₀, hσ₀K'⟩ hw₀σ₀ hmem_y₀ hfy₀_15).elim
  -- Claim 3: Every point `y` supported in `τ` satisfies `f' (h_ext y) ∈ P_b r₃` (via `i = 1`).
  have hτ_P3 : ∀ y : K_ext.Realization, y.1.support ⊆ τ.1 → f' (h_ext y) ∈ P_b r₃ := by
    intro y hy
    obtain ⟨σ, hσK', hτ_sub⟩ := subdivExtPos_hpos hLsub pos_edge hpos_edge_hpos τ.1 τ.2
    have hu_ne : (h_ext (K_ext.vertex u)).1.support.Nonempty :=
      K'.isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem K' _)
    obtain ⟨w, hw⟩ := hu_ne
    have hu_pos : (subdivExtPos K' L_faces pos_edge u).1 = (h_ext (K_ext.vertex u)).1 := by
      rw [subdivExtHomeomorph_apply, affineRealizationMap_vertex]
    have hwσ : w ∈ σ := hτ_sub u huτ (hu_pos ▸ hw)
    have hmem_u := hmem_face_of_supp (τ_e := τ) (σ := ⟨σ, hσK'⟩) hτ_sub (K_ext.vertex u) (by
      rw [AbstractSimplicialComplex.vertex_val]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr huτ))
    have hmem_y := hmem_face_of_supp (τ_e := τ) (σ := ⟨σ, hσK'⟩) hτ_sub y hy
    rcases hshell_star 1 w with h_in | h_out
    · exact hUb_sub_Pb r₃ (h_in ⟨σ, hσK'⟩ hwσ hmem_y)
    · exact (h_out ⟨σ, hσK'⟩ hwσ hmem_u hfu_2).elim
  -- Since `f' (h_ext (K_ext.vertex u)) ∈ P_b r₂ ⊆ P_b r₄`, `τ` lies purely in `L_edge` (`Sum.inl`).
  have hfu_4 : f' (h_ext (K_ext.vertex u)) ∈ P_b r₄ :=
    hUb_sub_Pb r₄ (hPb_sub_Ub (by norm_num [r₂]) (by norm_num [r₂, r₄]) hfu_2)
  obtain ⟨ρ_f, hτρ⟩ := hface_pure_inl τ u huτ hfu_4
  -- Lift `ρ_f : Face L_edge` to a lifted face `ρl : Face L_lift`; on `ρl`, `χ_k = 1`.
  obtain ⟨ρl, himg, hinj⟩ := exists_liftedEdgewiseFace hL_strat ρ_f
  have hχ_on_ρl : ∀ x : StandardSimplex ρl.1,
      χ_k (liftedMap L (C k) f_L (liftedEdgewiseRealizationMap L (C k) f_L p
        (L_lift.faceInclusion ρl x))) = 1 := by
    intro x
    refine hχ_one _ ?_
    let a := edgewiseProj (L_lift.faceInclusion ρl x)
    have ha_supp : (inl_ext a).1.support ⊆ τ.1 := by
      have ha_ρ : a.1.support ⊆ ρ_f.1 := by
        dsimp only [a]
        rw [edgewiseProj_val]
        intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
        have hwρl : w ∈ ρl.1 := by
          rw [faceInclusion_val] at hw; exact StandardSimplex.support_subset x hw
        exact himg ▸ Finset.mem_image_of_mem edgewiseProjVertex hwρl
      rw [subdivExtInlMap_val, hτρ]
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
      exact Finset.mem_map.mpr ⟨w, ha_ρ hw, rfl⟩
    have hP3 : f' (h_ext (inl_ext a)) ∈ P_b r₃ := hτ_P3 (inl_ext a) ha_supp
    have hproj : (C k).proj (liftedMapChart
        (liftedEdgewiseRealizationMap L (C k) f_L p (L_lift.faceInclusion ρl x))) =
        f' (h_ext (inl_ext a)) := by
      rw [liftedMapChart_proj, ← edgewiseSubdivisionRealizationMap_comp_edgewiseProj,
        subdivExtHomeomorph_inl, hpos_edge_eq]; rfl
    rw [← hproj, proj_mem_smul_iff (C k) (ρ k) (hρ k) (hQinv k) r₃] at hP3
    rwa [liftedMap_eq_val]
  -- Vertex bijection `e_vert : τ.1 ≃ ρl.1` lifting `Sum.inl ∘ edgewiseProjVertex`.
  have hex_lift : ∀ a : τ.1, ∃ w ∈ ρl.1, Sum.inl (edgewiseProjVertex w) = a.1 := fun a ↦ by
    have ha : a.1 ∈ ρ_f.1.map Function.Embedding.inl := hτρ ▸ a.2
    obtain ⟨v, hvρ, hva⟩ := Finset.mem_map.mp ha
    obtain ⟨w, hwρl, hwv⟩ := Finset.mem_image.mp (himg.symm ▸ hvρ)
    exact ⟨w, hwρl, hwv.symm ▸ hva⟩
  let liftV : τ.1 → ρl.1 := fun a ↦ ⟨(hex_lift a).choose, (hex_lift a).choose_spec.1⟩
  have hliftV_eq : ∀ a : τ.1, Sum.inl (edgewiseProjVertex (liftV a).1) = a.1 :=
    fun a ↦ (hex_lift a).choose_spec.2
  have hliftV_inj : Function.Injective liftV := fun a₁ a₂ h ↦ Subtype.ext <| by
    rw [← hliftV_eq a₁, ← hliftV_eq a₂, h]
  have hliftV_surj : Function.Surjective liftV := fun w ↦ by
    have ha : (Sum.inl (edgewiseProjVertex w.1) : V_ext) ∈ τ.1 :=
      hτρ ▸ Finset.mem_map.mpr ⟨edgewiseProjVertex w.1,
        himg ▸ Finset.mem_image_of_mem edgewiseProjVertex w.2, rfl⟩
    let a : τ.1 := ⟨Sum.inl (edgewiseProjVertex w.1), ha⟩
    refine ⟨a, Subtype.ext (hinj (liftV a).2 w.2 (Sum.inl_injective (hliftV_eq a)))⟩
  let e_vert : τ.1 ≃ ρl.1 := Equiv.ofBijective liftV ⟨hliftV_inj, hliftV_surj⟩
  -- Pull back `StandardSimplex τ.1 → StandardSimplex ρl.1` along `e_vert`.
  let toLift : StandardSimplex τ.1 → StandardSimplex ρl.1 := fun z ↦
    mkStandardSimplex ρl.1
      (Finsupp.mapDomain (Subtype.val ∘ e_vert) (Finsupp.subtypeDomain (· ∈ τ.1) z.1))
      (fun w ↦ by
        by_cases hw : w ∈ ρl.1
        · let a := e_vert.symm ⟨w, hw⟩
          have heq : (Subtype.val ∘ e_vert) a = w :=
            congrArg Subtype.val (e_vert.apply_symm_apply ⟨w, hw⟩)
          rw [← heq,
            Finsupp.mapDomain_apply_of_injective (Subtype.val_injective.comp e_vert.injective)]
          exact StandardSimplex.nonneg z a.1
        · rw [Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨a, ha⟩ ↦ hw (ha ▸ (e_vert a).2))])
      (by
        rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        have hsub : z.1.support ⊆ τ.1 := StandardSimplex.support_subset z
        trans (z.1.sum fun _ c ↦ c)
        · exact Finsupp.sum_subtypeDomain_index hsub (h := fun _ c ↦ c)
        · exact StandardSimplex.sum_eq_one z)
      (fun w hw ↦ by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
        exact (e_vert a).2)
  have htoLift_apply : ∀ (z : StandardSimplex τ.1) (a : τ.1),
      (toLift z).1 (e_vert a).1 = z.1 a.1 := fun z a ↦ by
    change Finsupp.mapDomain (Subtype.val ∘ e_vert)
      (Finsupp.subtypeDomain (· ∈ τ.1) z.1) ((Subtype.val ∘ e_vert) a) = z.1 a.1
    rw [Finsupp.mapDomain_apply_of_injective (Subtype.val_injective.comp e_vert.injective)]
    rfl
  let p_aff : τ.1 → EuclideanSpace ℝ (Fin dim) := fun a ↦ fl' (L_lift.vertex (e_vert a).1)
  let g_aff : StandardSimplex τ.1 → (C k).chartSet := fun z ↦
    ⟨fl' (L_lift.faceInclusion ρl (toLift z)), hfl'_mem _⟩
  have hg_aff_eq : ∀ z : StandardSimplex τ.1, (g_aff z).1 = ∑ a : τ.1, z.1 a • p_aff a := by
    intro z
    change fl' (L_lift.faceInclusion ρl (toLift z)) =
      ∑ a : τ.1, z.1 a • fl' (L_lift.vertex (e_vert a).1)
    rw [hfl'_aff ρl hχ_on_ρl (toLift z)]
    refine Fintype.sum_equiv e_vert.symm _ _ fun w ↦ ?_
    have h1 : (e_vert (e_vert.symm w)).1 = w.1 := congrArg Subtype.val (e_vert.apply_symm_apply w)
    rw [← htoLift_apply z (e_vert.symm w), h1]
  have hg_aff_proj : ∀ z : StandardSimplex τ.1,
      (C k).proj (g_aff z) = f_ext (K_ext.faceInclusion τ z) := by
    intro z
    rw [hf'_edge_desc, ← hf_ext_inl]
    congr 1; apply Subtype.ext
    rw [subdivExtInlMap_val, edgewiseProj_val, faceInclusion_val, faceInclusion_val,
      ← Finsupp.mapDomain_comp]
    change Finsupp.mapDomain (Sum.inl ∘ edgewiseProjVertex)
      (Finsupp.mapDomain (Subtype.val ∘ e_vert) (Finsupp.subtypeDomain (· ∈ τ.1) z.1)) = z.1
    rw [← Finsupp.mapDomain_comp]
    have hcomp : ((Sum.inl ∘ edgewiseProjVertex) ∘ (Subtype.val ∘ e_vert)) = Subtype.val :=
      funext fun a ↦ hliftV_eq a
    rw [hcomp]
    ext w
    by_cases hw : w ∈ τ.1
    · change Finsupp.mapDomain Subtype.val (Finsupp.subtypeDomain (· ∈ τ.1) z.1)
        (Subtype.val (⟨w, hw⟩ : τ.1)) = z.1 w
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]; rfl
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨a, ha⟩ ↦ hw (ha ▸ a.2))]
      symm
      exact Finsupp.notMem_support_iff.mp fun hmem ↦ hw (StandardSimplex.support_subset z hmem)
  have hg_aff_inj : Function.Injective (Subtype.val ∘ g_aff) := fun z₁ z₂ h ↦ by
    have h1 : g_aff z₁ = g_aff z₂ := Subtype.ext h
    have h2 : f_ext (K_ext.faceInclusion τ z₁) = f_ext (K_ext.faceInclusion τ z₂) := by
      rw [← hg_aff_proj z₁, ← hg_aff_proj z₂, h1]
    have h3 := congrArg Subtype.val (hf_ext_inj h2)
    rw [faceInclusion_val, faceInclusion_val] at h3
    exact Subtype.ext h3
  have hg_aff_imm : TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
      (Subtype.val ∘ g_aff) := by
    have hfun : Subtype.val ∘ g_aff = fun z : StandardSimplex τ.1 ↦ ∑ a : τ.1, z.1 a • p_aff a :=
      funext hg_aff_eq
    rw [hfun]
    exact isSimplexImmersion_of_affine_injective (K_ext.isRelLowerSet_faces.prop_of_mem τ.2)
      p_aff (hfun ▸ hg_aff_inj)
  -- Constant open-simplex stabilizer: compare `g_aff` with the lift from `hf'_edge_strat` via
  -- `exists_smul_eq_lift`.
  have hg_aff_stab : ∀ x y : StandardSimplex τ.1,
      (∀ w ∈ τ.1, 0 < x.1 w) → (∀ w ∈ τ.1, 0 < y.1 w) →
      ∀ h : (C k).IsotropyGroup, h • g_aff x = g_aff x ↔ h • g_aff y = g_aff y := by
    obtain ⟨g_strat, hg_sp, hg_si, hg_ss⟩ := hf'_edge_strat ρ_f
    let toRho : StandardSimplex τ.1 → StandardSimplex ρ_f.1 := fun z ↦
      mkStandardSimplex ρ_f.1 (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn)
        (fun a ↦ StandardSimplex.nonneg z (Sum.inl a))
        (by
          have hsupp : (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn).support.map
              Function.Embedding.inl = z.1.support := by
            ext w; simp only [Finset.mem_map, Finsupp.mem_support_iff,
              Finsupp.comapDomain_apply, Function.Embedding.inl_apply]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hw
              have hwt := StandardSimplex.support_subset z (Finsupp.mem_support_iff.mpr hw)
              rw [hτρ] at hwt; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hwt
              exact ⟨a, hw, rfl⟩
          calc
            (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn).sum (fun _ c ↦ c) =
                ∑ a ∈ (Finsupp.comapDomain Sum.inl z.1 Sum.inl_injective.injOn).support,
                  z.1 (Function.Embedding.inl a) := rfl
            _ = ∑ w ∈ z.1.support, z.1 w :=
                (Finset.sum_map _ Function.Embedding.inl (fun w ↦ z.1 w)).symm.trans
                  (congrArg (fun s ↦ ∑ w ∈ s, z.1 w) hsupp)
            _ = 1 := StandardSimplex.sum_eq_one z)
        (fun a ha ↦ by
          have ha' : Sum.inl a ∈ z.1.support :=
            Finsupp.mem_support_iff.mpr (by
              simpa only [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp ha)
          have hwt := StandardSimplex.support_subset z ha'
          rw [hτρ] at hwt; obtain ⟨a', ha', heq⟩ := Finset.mem_map.mp hwt
          exact Sum.inl_injective heq ▸ ha')
    have htoRho_cont : Continuous toRho := by
      refine continuous_induced_rng.mpr (continuous_pi fun a ↦ ?_)
      exact (continuous_apply (Sum.inl a)).comp continuous_induced_dom
    have htoRho_inl : ∀ z, inl_ext (L_edge.faceInclusion ρ_f (toRho z)) =
        K_ext.faceInclusion τ z := fun z ↦ Subtype.ext <| by
      rw [subdivExtInlMap_val, faceInclusion_val, faceInclusion_val]
      ext w; cases w with
      | inl a => exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ a
      | inr _ =>
          rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
          symm; refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
          have hwt := StandardSimplex.support_subset z hmem
          rw [hτρ] at hwt; obtain ⟨_, _, hne⟩ := Finset.mem_map.mp hwt
          have hne' : Sum.inl _ = Sum.inr _ := hne; cases hne'
    let g_ref : StandardSimplex τ.1 → (C k).chartSet := g_strat ∘ toRho
    have hg_ref_cont : Continuous g_ref :=
      (continuous_induced_rng.mpr hg_si.continuous).comp htoRho_cont
    have hg_ref_proj : ∀ z, (C k).proj (g_ref z) = f_ext (K_ext.faceInclusion τ z) := fun z ↦ by
      dsimp only [g_ref, Function.comp_apply]
      rw [hg_sp]
      exact (hf_ext_inl (L_edge.faceInclusion ρ_f (toRho z))).symm.trans
        (congrArg f_ext (htoRho_inl z))
    have hg_ref_stab : ∀ x y : StandardSimplex τ.1,
        (∀ w ∈ τ.1, 0 < x.1 w) → (∀ w ∈ τ.1, 0 < y.1 w) →
        ∀ h : (C k).IsotropyGroup, h • g_ref x = g_ref x ↔ h • g_ref y = g_ref y :=
      fun x y hx hy h ↦ hg_ss (toRho x) (toRho y)
        (fun a ha ↦ hx (Sum.inl a) (hτρ ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩))
        (fun a ha ↦ hy (Sum.inl a) (hτρ ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩)) h
    obtain ⟨k₀, hk₀⟩ := exists_smul_eq_lift (ρ k) (hρ k) hg_ref_cont
      (continuous_induced_rng.mpr hg_aff_imm.continuous) hg_ref_proj hg_aff_proj hg_ref_stab
    intro x y hx hy h
    have hconj : ∀ z : StandardSimplex τ.1,
        h • g_aff z = g_aff z ↔ (k₀⁻¹ * h * k₀) • g_ref z = g_ref z := fun z ↦ by
      rw [hk₀]
      change h • (k₀ • g_ref z) = k₀ • g_ref z ↔ _
      constructor
      · intro hfix
        calc
          (k₀⁻¹ * h * k₀) • g_ref z = k₀⁻¹ • (h • (k₀ • g_ref z)) := by rw [mul_smul, mul_smul]
          _ = k₀⁻¹ • (k₀ • g_ref z) := by rw [hfix]
          _ = g_ref z := inv_smul_smul k₀ _
      · intro hfix
        calc
          h • (k₀ • g_ref z) = k₀ • ((k₀⁻¹ * h * k₀) • g_ref z) := by
            rw [mul_smul, mul_smul, smul_inv_smul]
          _ = k₀ • g_ref z := by rw [hfix]
    rw [hconj x, hconj y]
    exact hg_ref_stab x y hx hy (k₀⁻¹ * h * k₀)
  exact ⟨p_aff, g_aff, hg_aff_eq, hg_aff_proj, hg_aff_imm, hg_aff_stab⟩

end OverlapStraightening

end PaperLib.Geometry.Orbifold
