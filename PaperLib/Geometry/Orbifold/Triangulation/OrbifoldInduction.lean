module

public import PaperLib.Geometry.Orbifold.Triangulation.ChartGluing

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import all PaperLib.Geometry.Orbifold.Triangulation.AtlasSubdivision

/-!
# Finite-Atlas Triangulation of Compact Hausdorff Effective Orbifolds

This module completes the finite-atlas induction proving the Moerdijk–Pronk triangulation theorem
for compact Hausdorff effective orbifolds. Given a smooth effective orbifold atlas on a compact
Hausdorff space `B`, we extract a finite centered orthogonal polytopal atlas `(C_j, ρ_j, Q_j)` via
`exists_finite_centered_polytope_atlas` and inductively extend a finite partial triangulation
`(K_s, f_s)` with `HasAtlasStarImmersionLifts` across the `m` charts using
`exists_chart_extension_overlap` at strictly decreasing dilate scales `c_s ∈ [1/2, 3/4]`. At `s = m`
the map `f_m : |K_m| → B` is a continuous bijection from a compact space to a Hausdorff space, hence
a homeomorphism; relabeling the finite vertex set into the universe of `B` via
`relabel_triangulation_ulift` concludes the proof.

## Main results

* `PaperLib.Geometry.Orbifold.exists_triangulation_of_compact_orbifoldAtlas`: every compact
  Hausdorff space `B` equipped with a smooth effective `dim`-dimensional orbifold atlas admits a
  finite triangulation `|K| ≃ₜ B` whose simplices all have cardinality at most `dim + 1`.

## References

* I. Moerdijk and D. A. Pronk, *Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) **10**
  (1999), 269–293, Proposition 1.2.1 (`doi:10.1016/s0019-3577(99)80021-4`).
* J. R. Munkres, *Elementary Differential Topology*, Annals of Math. Studies **54**, Princeton
  University Press, 1966, Chapter II, §§8–10.
-/

public section

open Filter Function Set Topology TopologicalSpace PaperLib.Geometry AbstractSimplicialComplex
open scoped Pointwise

namespace PaperLib.Geometry.Orbifold

universe u v w

section InductionHelpers

private lemma smul_polytope_subset_self {dim : ℕ} {Q : Set (EuclideanSpace ℝ (Fin dim))}
    (hQpoly : Cslib.Polyhedra.IsPolytope Q) (hQ0 : (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior Q)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : a • Q ⊆ Q := by
  rintro _ ⟨q, hq, rfl⟩
  have h := hQpoly.convex hq (interior_subset hQ0) ha0 (sub_nonneg.mpr ha1) (by ring)
  simpa using h

private lemma isCompact_proj_smul {B : Type u} [TopologicalSpace B] {dim : ℕ}
    (C : OrbifoldChart.{u, v} B dim) {Q : Set (EuclideanSpace ℝ (Fin dim))}
    (hQpoly : Cslib.Polyhedra.IsPolytope Q) (hQsub : Q ⊆ C.chartSet)
    (hQ0 : (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior Q)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsCompact (C.proj '' {z : C.chartSet | z.1 ∈ a • Q}) := by
  let S : Set (EuclideanSpace ℝ (Fin dim)) := a • Q
  have hsub : S ⊆ C.chartSet := (smul_polytope_subset_self hQpoly hQ0 ha0 ha1).trans hQsub
  have hcomp_S : IsCompact S := hQpoly.isCompact.image (continuous_const_smul a)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hcomp_S
  have heq : C.proj '' {z : C.chartSet | z.1 ∈ a • Q} =
      Set.range (fun x : S ↦ C.proj ⟨x.1, hsub x.2⟩) := by
    ext b; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z.1, hz⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨⟨x.1, hsub x.2⟩, x.2, rfl⟩
  rw [heq]
  exact isCompact_range (C.proj.continuous.comp (continuous_subtype_val.subtype_mk _))

private lemma isOpen_proj_interior_smul {B : Type u} [TopologicalSpace B] {dim : ℕ}
    (C : OrbifoldChart.{u, v} B dim) (Q : Set (EuclideanSpace ℝ (Fin dim))) (a : ℝ) :
    IsOpen (C.proj '' {z : C.chartSet | z.1 ∈ interior (a • Q)}) :=
  C.isOpenMap_proj _ (isOpen_interior.preimage continuous_subtype_val)

private def emptyComplex : AbstractSimplicialComplex PEmpty where
  faces := ∅
  isRelLowerSet_faces := fun _ h ↦ h.elim
  singleton_mem := fun v ↦ v.elim

end InductionHelpers

/-! ### Finite-Atlas Triangulation Theorem -/

section MainTheorem

/-- **Triangulation of compact Hausdorff effective orbifolds** (Moerdijk–Pronk 1999,
Proposition 1.2.1): every compact Hausdorff topological space `B` equipped with a smooth effective
`dim`-dimensional orbifold atlas admits a finite triangulation `|K| ≃ₜ B` whose simplices all have
cardinality at most `dim + 1`. -/
theorem exists_triangulation_of_compact_orbifoldAtlas
    {B : Type u} [TopologicalSpace B] [T2Space B] [CompactSpace B] {dim : ℕ}
    {Index : Type w}
    (charts : Index → OrbifoldChart.{u, v} B dim)
    (cover : ⋃ i : Index, (charts i).targetSet = Set.univ)
    (faithfulSMul : ∀ i : Index, FaithfulSMul (charts i).IsotropyGroup (charts i).chartSet)
    (linearAction : ∀ i : Index, (charts i).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (linearAction_apply : ∀ (i : Index) (g : (charts i).IsotropyGroup) (x : (charts i).chartSet),
      (g • x).1 = linearAction i g x.1)
    (compat : ∀ (i j : Index), ∀ b ∈ (charts i).targetSet ∩ (charts j).targetSet,
      ∃ k : Index, b ∈ (charts k).targetSet ∧
        Nonempty (ChartTransition (charts k) (charts i)) ∧
        Nonempty (ChartTransition (charts k) (charts j))) :
    ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V)
      (K : AbstractSimplicialComplex V),
      (∀ σ ∈ K, σ.card ≤ dim + 1) ∧ Nonempty (K.Realization ≃ₜ B) := by
  classical
  obtain ⟨m, r, _, C, hfaith, ρ, idx, trans, Q, hcs, hρ, hQpoly, hQball, hQzero, hQinv, -,
    hcov_closed⟩ :=
    exists_finite_centered_polytope_atlas charts cover faithfulSMul linearAction linearAction_apply
  have hQsub : ∀ j : Fin m, Q j ⊆ (C j).chartSet := fun j ↦ (hcs j).symm ▸ hQball j
  -- Strictly decreasing dilate scales `scale s ∈ [1/2, 3/4]` for `s = 0, ..., m`.
  let scale : ℕ → ℝ := fun s ↦ 1 / 2 + ((m - s : ℕ) : ℝ) / (4 * (max m 1 : ℕ))
  have hdenom_pos : (0 : ℝ) < 4 * (max m 1 : ℕ) := by positivity
  have hscale_pos : ∀ s : ℕ, 0 < scale s := fun s ↦ by
    dsimp only [scale]
    have hnn : (0 : ℝ) ≤ ((m - s : ℕ) : ℝ) / (4 * (max m 1 : ℕ)) :=
      div_nonneg (Nat.cast_nonneg _) hdenom_pos.le
    linarith
  have hscale_le : ∀ s : ℕ, scale s ≤ 3 / 4 := fun s ↦ by
    dsimp only [scale]
    have hle_nat : m - s ≤ max m 1 := (Nat.sub_le m s).trans (le_max_left m 1)
    have hle_real : ((m - s : ℕ) : ℝ) ≤ (max m 1 : ℕ) := Nat.cast_le.mpr hle_nat
    have hdiv : ((m - s : ℕ) : ℝ) / (4 * (max m 1 : ℕ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hscale_lt : ∀ {s : ℕ}, s < m → scale (s + 1) < scale s := fun {s} hs ↦ by
    dsimp only [scale]
    have hlt_nat : m - (s + 1) < m - s := by omega
    have hlt_real : ((m - (s + 1) : ℕ) : ℝ) < ((m - s : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_nat
    linarith [div_lt_div_of_pos_right hlt_real hdenom_pos]
  have hscale_m : scale m = 1 / 2 := by
    dsimp only [scale]
    rw [Nat.sub_self, Nat.cast_zero, zero_div, add_zero]
  -- Induct on `s ≤ m`, building a partial triangulation covering `scale s • Q j` for `j < s`.
  have hind : ∀ s : ℕ, s ≤ m →
      ∃ (V_s : Type) (_ : Finite V_s) (K_s : AbstractSimplicialComplex V_s)
        (f_s : K_s.Realization → B),
        (∀ σ ∈ K_s, σ.card ≤ dim + 1) ∧
        Continuous f_s ∧
        Function.Injective f_s ∧
        HasAtlasStarImmersionLifts C K_s f_s ∧
        ∀ j : Fin m, j.1 < s →
          (C j).proj '' {z : (C j).chartSet | z.1 ∈ scale s • Q j} ⊆ Set.range f_s := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨PEmpty, inferInstance, emptyComplex, fun x ↦ False.elim (support_mem emptyComplex x),
        fun _ h ↦ False.elim h, ?_, fun x ↦ False.elim (support_mem emptyComplex x),
        fun v ↦ v.elim, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim⟩
      exact continuous_def.mpr fun U _ ↦
        isOpen_iff_forall_mem_open.mpr fun x _ ↦ False.elim (support_mem emptyComplex x)
    | succ s ih =>
      intro hsm
      have hs : s < m := Nat.lt_of_succ_le hsm
      obtain ⟨V_s, _, K_s, f_s, hK_s_dim, hf_s_cont, hf_s_inj, hK_s_atlas, hK_s_cov⟩ :=
        ih (Nat.le_of_lt hs)
      let k : Fin m := ⟨s, hs⟩
      let D : Fin s → Set B := fun j ↦
        (C ⟨j.1, j.2.trans hs⟩).proj ''
          {z : (C ⟨j.1, j.2.trans hs⟩).chartSet | z.1 ∈ scale (s + 1) • Q ⟨j.1, j.2.trans hs⟩}
      let W_prev : Fin s → Set B := fun j ↦
        (C ⟨j.1, j.2.trans hs⟩).proj ''
          {z : (C ⟨j.1, j.2.trans hs⟩).chartSet | z.1 ∈ interior (scale s • Q ⟨j.1, j.2.trans hs⟩)}
      have hD_comp : ∀ j : Fin s, IsCompact (D j) := fun j ↦
        isCompact_proj_smul (C ⟨j.1, j.2.trans hs⟩) (hQpoly _) (hQsub _) (hQzero _)
          (hscale_pos (s + 1)).le ((hscale_le (s + 1)).trans (by norm_num))
      have hW_open : ∀ j : Fin s, IsOpen (W_prev j) := fun j ↦
        isOpen_proj_interior_smul (C ⟨j.1, j.2.trans hs⟩) (Q _) (scale s)
      have hDW : ∀ j : Fin s, D j ⊆ W_prev j := by
        rintro j _ ⟨z, hz, rfl⟩
        exact ⟨z, smul_polytope_subset_interior (hQpoly _) (hQzero _)
          (hscale_pos (s + 1)) (hscale_lt hs) hz, rfl⟩
      have hW_range : ∀ j : Fin s, W_prev j ⊆ Set.range f_s := by
        rintro j _ ⟨z, hz, rfl⟩
        have hz' : z.1 ∈ scale s • Q ⟨j.1, j.2.trans hs⟩ := interior_subset hz
        exact hK_s_cov ⟨j.1, j.2.trans hs⟩ j.2 ⟨z, hz', rfl⟩
      obtain ⟨V_new, _, K_new, f_new, hK_new_dim, hf_new_cont, hf_new_inj, hK_new_atlas,
        hD_new, hPk_new⟩ :=
        exists_chart_extension_overlap charts faithfulSMul linearAction linearAction_apply compat
          C hfaith ρ hρ idx trans Q hQpoly hQsub hQzero hQinv k K_s hK_s_dim f_s hf_s_cont
          hf_s_inj hK_s_atlas D W_prev hD_comp hW_open hDW hW_range
      refine ⟨V_new, inferInstance, K_new, f_new, hK_new_dim, hf_new_cont, hf_new_inj, hK_new_atlas,
        fun j hj ↦ ?_⟩
      by_cases hj_lt : j.1 < s
      · exact hD_new ⟨j.1, hj_lt⟩
      · have hjk : j = k := Fin.ext (show j.1 = s by omega)
        subst hjk
        rintro _ ⟨z, hz, rfl⟩
        have hz45 : z.1 ∈ (4 / 5 : ℝ) • Q k :=
          interior_subset (smul_polytope_subset_interior (hQpoly k) (hQzero k)
            (hscale_pos (s + 1)) ((hscale_le (s + 1)).trans_lt (by norm_num)) hz)
        exact hPk_new ⟨z, hz45, rfl⟩
  -- At `s = m`, `f_m` is surjective onto `B`, hence a homeomorphism from compact `|K_m|` to T2 `B`.
  obtain ⟨V_m, _, K_m, f_m, hK_m_dim, hf_m_cont, hf_m_inj, -, hK_m_cov⟩ := hind m le_rfl
  have hf_m_surj : Function.Surjective f_m := fun b ↦ by
    have hb : b ∈ ⋃ j : Fin m, (C j).proj '' {z : (C j).chartSet | z.1 ∈ (1 / 2 : ℝ) • Q j} := by
      rw [hcov_closed]; trivial
    obtain ⟨j, hb_j⟩ := Set.mem_iUnion.mp hb
    exact hK_m_cov j j.2 (hscale_m.symm ▸ hb_j)
  let e : K_m.Realization ≃ₜ B :=
    hf_m_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f_m ⟨hf_m_inj, hf_m_surj⟩)
  exact relabel_triangulation_ulift K_m hK_m_dim e

end MainTheorem

end PaperLib.Geometry.Orbifold
