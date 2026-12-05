module

public import PaperLib.Topology.Connected.SquareSeparation

/-!
# Stretching Along Paths (SAP) Relation and Fixed-Point Crossing

This module introduces `PaperLib.Dynamics.StretchesAlongPaths` between
`TopologicalSpace.OrientedRectangle`s in $\mathbb{R}^2$, identifies the connected components of
`OrientedRectangle.sides`, establishes the SAP monotonicity and composition calculus, derives
`PaperLib.Dynamics.exists_fixedPt_of_stretchesAlongPaths`, and provides a vertical-slab criterion
with positive and negative witnesses on `unitSquareRectangle`.

## Main definitions

* `PaperLib.Dynamics.StretchesAlongPaths`: the planar Stretching Along Paths (SAP) relation
  between oriented rectangles across a compact domain subset.

## Main results

* `PaperLib.TopologicalSpace.OrientedRectangle.connectedComponentIn_sides_of_mem_leftSide`,
  `PaperLib.TopologicalSpace.OrientedRectangle.connectedComponentIn_sides_of_mem_rightSide`,
  `PaperLib.TopologicalSpace.OrientedRectangle.connectedComponentIn_sides_ne_iff`: identification
  of connected components of the vertical sides of an oriented rectangle.
* `PaperLib.Dynamics.stretchesAlongPaths_of_left_to_right`,
  `PaperLib.Dynamics.stretchesAlongPaths_iff_connectedComponentIn`,
  `PaperLib.Dynamics.StretchesAlongPaths.refl`, `PaperLib.Dynamics.StretchesAlongPaths.mono`,
  `PaperLib.Dynamics.StretchesAlongPaths.mono_fun`, `PaperLib.Dynamics.StretchesAlongPaths.comp`,
  `PaperLib.Dynamics.StretchesAlongPaths.comp_of_mapsTo`: one-sided verification,
  connected-component characterization, monotonicity, and composition calculus for SAP.
* `PaperLib.Dynamics.exists_fixedPt_of_stretchesAlongPaths`: fixed-point existence for any
  self-stretching pair `(K, F)` on an oriented rectangle.
* `PaperLib.Dynamics.stretchesAlongPaths_unitSquare_slab`,
  `PaperLib.Dynamics.not_stretchesAlongPaths_const`,
  `PaperLib.Dynamics.not_stretchesAlongPaths_half_x`: vertical-slab criterion and non-stretching
  obstructions on `unitSquareRectangle`.

## References

* A. Medio, M. Pireddu, and F. Zanolin, *Chaotic dynamics for maps in one and two dimensions: a
  geometrical method and applications to economics*, Internat. J. Bifur. Chaos (2009),
  `doi:10.1142/s0218127409024761`.
* D. Papini and F. Zanolin, *Periodic points and chaotic-like dynamics of planar maps associated to
  nonlinear Hill's equations with indefinite weight*, Georgian Math. J. (2002),
  `doi:10.1515/gmj.2002.339`.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983,
  `doi:10.1007/978-1-4612-1140-2`.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000,
  `ISBN:0-13-181629-2`.
-/

public section

namespace PaperLib.TopologicalSpace.OrientedRectangle

open Set _root_.TopologicalSpace

private lemma connectedComponentIn_union_eq_left {A B : Set (ℝ × ℝ)}
    (hA_conn : IsConnected A) (hA_cl : IsClosed A) (hB_cl : IsClosed B)
    (hdisj : Disjoint A B) {p : ℝ × ℝ} (hp : p ∈ A) :
    connectedComponentIn (A ∪ B) p = A := by
  refine Subset.antisymm ?_
    (hA_conn.isPreconnected.subset_connectedComponentIn hp subset_union_left)
  intro x hx
  by_contra hxA
  have hcov : connectedComponentIn (A ∪ B) p ⊆ Bᶜ ∪ Aᶜ := fun _ _ ↦ by
    by_contra hnot
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    exact disjoint_left.mp hdisj hnot.2 hnot.1
  obtain ⟨y, hy, hyB, hyA⟩ := isPreconnected_connectedComponentIn Bᶜ Aᶜ
    hB_cl.isOpen_compl hA_cl.isOpen_compl hcov
    ⟨p, mem_connectedComponentIn (subset_union_left hp), fun hpB ↦ disjoint_left.mp hdisj hp hpB⟩
    ⟨x, hx, hxA⟩
  exact (connectedComponentIn_subset (A ∪ B) p hy).elim hyA hyB

/-- On any oriented rectangle `R`, the connected component inside `R.sides` of any point of
`R.leftSide` is `R.leftSide`. -/
theorem connectedComponentIn_sides_of_mem_leftSide (R : OrientedRectangle) {p : ℝ × ℝ}
    (hp : p ∈ R.leftSide) : connectedComponentIn R.sides p = R.leftSide :=
  connectedComponentIn_union_eq_left R.isConnected_leftSide R.isClosed_leftSide
    R.isClosed_rightSide R.disjoint_leftSide_rightSide hp

/-- On any oriented rectangle `R`, the connected component inside `R.sides` of any point of
`R.rightSide` is `R.rightSide`. -/
theorem connectedComponentIn_sides_of_mem_rightSide (R : OrientedRectangle) {p : ℝ × ℝ}
    (hp : p ∈ R.rightSide) : connectedComponentIn R.sides p = R.rightSide := by
  rw [OrientedRectangle.sides_def, union_comm]
  exact connectedComponentIn_union_eq_left R.isConnected_rightSide R.isClosed_rightSide
    R.isClosed_leftSide R.disjoint_leftSide_rightSide.symm hp

/-- Two points `p, q ∈ R.sides` lie in distinct connected components of `R.sides` if and only if
one belongs to `R.leftSide` and the other belongs to `R.rightSide`. -/
theorem connectedComponentIn_sides_ne_iff (R : OrientedRectangle) {p q : ℝ × ℝ}
    (hp : p ∈ R.sides) (hq : q ∈ R.sides) :
    connectedComponentIn R.sides p ≠ connectedComponentIn R.sides q ↔
      (p ∈ R.leftSide ∧ q ∈ R.rightSide) ∨ (p ∈ R.rightSide ∧ q ∈ R.leftSide) := by
  have hLR_ne : R.leftSide ≠ R.rightSide := fun h ↦ by
    obtain ⟨x, hx⟩ := R.isConnected_leftSide.nonempty
    exact disjoint_left.mp R.disjoint_leftSide_rightSide hx (h ▸ hx)
  rcases hp with hpL | hpR <;> rcases hq with hqL | hqR
  · simp [connectedComponentIn_sides_of_mem_leftSide R hpL,
      connectedComponentIn_sides_of_mem_leftSide R hqL,
      disjoint_left.mp R.disjoint_leftSide_rightSide hpL,
      disjoint_left.mp R.disjoint_leftSide_rightSide hqL]
  · simp [connectedComponentIn_sides_of_mem_leftSide R hpL,
      connectedComponentIn_sides_of_mem_rightSide R hqR, hLR_ne, hpL, hqR]
  · simp [connectedComponentIn_sides_of_mem_rightSide R hpR,
      connectedComponentIn_sides_of_mem_leftSide R hqL, hLR_ne.symm, hpR, hqL]
  · simp [connectedComponentIn_sides_of_mem_rightSide R hpR,
      connectedComponentIn_sides_of_mem_rightSide R hqR,
      disjoint_left.mp R.disjoint_leftSide_rightSide.symm hpR,
      disjoint_left.mp R.disjoint_leftSide_rightSide.symm hqR]

end PaperLib.TopologicalSpace.OrientedRectangle

namespace PaperLib.Dynamics

open Set _root_.TopologicalSpace PaperLib.TopologicalSpace.OrientedRectangle

section StretchingAlongPathsDefs

/-- A pair `(K, F)` *stretches `A` to `B` along paths*
(`PaperLib.Dynamics.StretchesAlongPaths K F A B`) if `K ⊆ A.base` is compact, `F` is continuous on
`K`, and every continuous path `γ : unitInterval → ℝ × ℝ` inside `A.base` with endpoints in
opposite vertical sides `A.leftSide` and `A.rightSide` admits a subinterval `[t', t'']` (`t' ≤ t''`)
such that `γ([t', t'']) ⊆ K`, `F(γ([t', t''])) ⊆ B.base`, and `F(γ(t'))`, `F(γ(t''))` lie in
opposite vertical sides of `B`. -/
def StretchesAlongPaths (K : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ)
    (A B : OrientedRectangle) : Prop :=
  IsCompact K ∧ K ⊆ A.base ∧ ContinuousOn F K ∧
    ∀ γ : unitInterval → ℝ × ℝ, Continuous γ → range γ ⊆ A.base →
      ((γ 0 ∈ A.leftSide ∧ γ 1 ∈ A.rightSide) ∨
        (γ 0 ∈ A.rightSide ∧ γ 1 ∈ A.leftSide)) →
      ∃ t' t'' : unitInterval, t' ≤ t'' ∧ γ '' Icc t' t'' ⊆ K ∧
        F '' (γ '' Icc t' t'') ⊆ B.base ∧
        ((F (γ t') ∈ B.leftSide ∧ F (γ t'') ∈ B.rightSide) ∨
          (F (γ t') ∈ B.rightSide ∧ F (γ t'') ∈ B.leftSide))

lemma stretchesAlongPaths_def (K : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ) (A B : OrientedRectangle) :
    StretchesAlongPaths K F A B = (IsCompact K ∧ K ⊆ A.base ∧ ContinuousOn F K ∧
      ∀ γ : unitInterval → ℝ × ℝ, Continuous γ → range γ ⊆ A.base →
        ((γ 0 ∈ A.leftSide ∧ γ 1 ∈ A.rightSide) ∨
          (γ 0 ∈ A.rightSide ∧ γ 1 ∈ A.leftSide)) →
        ∃ t' t'' : unitInterval, t' ≤ t'' ∧ γ '' Icc t' t'' ⊆ K ∧ F '' (γ '' Icc t' t'') ⊆ B.base
          ∧ ((F (γ t') ∈ B.leftSide ∧ F (γ t'') ∈ B.rightSide) ∨
            (F (γ t') ∈ B.rightSide ∧ F (γ t'') ∈ B.leftSide))) := by rfl

lemma stretchesAlongPaths_iff {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} {A B : OrientedRectangle} :
    StretchesAlongPaths K F A B ↔ IsCompact K ∧ K ⊆ A.base ∧ ContinuousOn F K ∧
      ∀ γ : unitInterval → ℝ × ℝ, Continuous γ → range γ ⊆ A.base →
        ((γ 0 ∈ A.leftSide ∧ γ 1 ∈ A.rightSide) ∨
          (γ 0 ∈ A.rightSide ∧ γ 1 ∈ A.leftSide)) →
        ∃ t' t'' : unitInterval, t' ≤ t'' ∧ γ '' Icc t' t'' ⊆ K ∧ F '' (γ '' Icc t' t'') ⊆ B.base
          ∧ ((F (γ t') ∈ B.leftSide ∧ F (γ t'') ∈ B.rightSide) ∨
            (F (γ t') ∈ B.rightSide ∧ F (γ t'') ∈ B.leftSide)) := by rfl

lemma StretchesAlongPaths.isCompact {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {A B : OrientedRectangle} (h : StretchesAlongPaths K F A B) : IsCompact K := by exact h.1

lemma StretchesAlongPaths.subset {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {A B : OrientedRectangle} (h : StretchesAlongPaths K F A B) : K ⊆ A.base := by exact h.2.1

lemma StretchesAlongPaths.continuousOn {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {A B : OrientedRectangle} (h : StretchesAlongPaths K F A B) : ContinuousOn F K := by
  exact h.2.2.1

lemma StretchesAlongPaths.stretch {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {A B : OrientedRectangle} (h : StretchesAlongPaths K F A B)
    {γ : unitInterval → ℝ × ℝ} (hγ : Continuous γ) (hγ_sub : range γ ⊆ A.base)
    (hγ_ends : (γ 0 ∈ A.leftSide ∧ γ 1 ∈ A.rightSide) ∨
      (γ 0 ∈ A.rightSide ∧ γ 1 ∈ A.leftSide)) :
    ∃ t' t'' : unitInterval, t' ≤ t'' ∧ γ '' Icc t' t'' ⊆ K ∧ F '' (γ '' Icc t' t'') ⊆ B.base ∧
      ((F (γ t') ∈ B.leftSide ∧ F (γ t'') ∈ B.rightSide) ∨
        (F (γ t') ∈ B.rightSide ∧ F (γ t'') ∈ B.leftSide)) := by
  exact h.2.2.2 γ hγ hγ_sub hγ_ends

end StretchingAlongPathsDefs

section Calculus

private lemma continuous_unitInterval_symm : Continuous unitInterval.symm :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- To establish `StretchesAlongPaths K F A B`, it suffices to check paths directed from
`A.leftSide` to `A.rightSide`; the opposite orientation follows by path reversal
`γ ∘ unitInterval.symm`. -/
theorem stretchesAlongPaths_of_left_to_right {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {A B : OrientedRectangle} (hK_comp : IsCompact K) (hK_sub : K ⊆ A.base)
    (hF_cont : ContinuousOn F K)
    (hstretch : ∀ γ : unitInterval → ℝ × ℝ, Continuous γ → range γ ⊆ A.base →
      γ 0 ∈ A.leftSide → γ 1 ∈ A.rightSide →
      ∃ t' t'' : unitInterval, t' ≤ t'' ∧ γ '' Icc t' t'' ⊆ K ∧
        F '' (γ '' Icc t' t'') ⊆ B.base ∧
        ((F (γ t') ∈ B.leftSide ∧ F (γ t'') ∈ B.rightSide) ∨
          (F (γ t') ∈ B.rightSide ∧ F (γ t'') ∈ B.leftSide))) :
    StretchesAlongPaths K F A B := by
  refine ⟨hK_comp, hK_sub, hF_cont, fun γ hγ hγ_sub hγ_ends ↦ ?_⟩
  rcases hγ_ends with ⟨h0L, h1R⟩ | ⟨h0R, h1L⟩
  · exact hstretch γ hγ hγ_sub h0L h1R
  · let γ' : unitInterval → ℝ × ℝ := γ ∘ unitInterval.symm
    have hγ'_cont : Continuous γ' := hγ.comp continuous_unitInterval_symm
    obtain ⟨s', s'', hss, hs_K, hs_B, hs_ends⟩ :=
      hstretch γ' hγ'_cont ((range_comp_subset_range _ _).trans hγ_sub)
        (by simpa [γ'] using h1L) (by simpa [γ'] using h0R)
    let t' := unitInterval.symm s''; let t'' := unitInterval.symm s'
    have htt : t' ≤ t'' := Subtype.coe_le_coe.mp (by
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      linarith [show (s' : ℝ) ≤ s'' from hss])
    have himg : γ '' Icc t' t'' = γ' '' Icc s' s'' := by
      ext q
      simp only [mem_image, mem_Icc, γ', Function.comp_apply]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨unitInterval.symm t, ⟨Subtype.coe_le_coe.mp ?_, Subtype.coe_le_coe.mp ?_⟩,
          by simp⟩
        · simp only [unitInterval.coe_symm_eq, t''] at ht ⊢
          linarith [show (t : ℝ) ≤ 1 - s' from ht.2]
        · simp only [unitInterval.coe_symm_eq, t'] at ht ⊢
          linarith [show 1 - (s'' : ℝ) ≤ t from ht.1]
      · rintro ⟨s, hs, rfl⟩
        refine ⟨unitInterval.symm s, ⟨Subtype.coe_le_coe.mp ?_, Subtype.coe_le_coe.mp ?_⟩, rfl⟩
        · simp only [unitInterval.coe_symm_eq, t'] at hs ⊢
          linarith [show (s : ℝ) ≤ s'' from hs.2]
        · simp only [unitInterval.coe_symm_eq, t''] at hs ⊢
          linarith [show (s' : ℝ) ≤ s from hs.1]
    refine ⟨t', t'', htt, himg ▸ hs_K, himg ▸ hs_B, ?_⟩
    rw [show F (γ t') = F (γ' s'') by simp [γ', t'], show F (γ t'') = F (γ' s') by simp [γ', t'']]
    exact hs_ends.symm.imp And.symm And.symm

/-- Connected-component formulation of `PaperLib.Dynamics.StretchesAlongPaths` matching the
topological formulation on `A.sides` and `B.sides`. -/
theorem stretchesAlongPaths_iff_connectedComponentIn {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {A B : OrientedRectangle} :
    StretchesAlongPaths K F A B ↔
      IsCompact K ∧ K ⊆ A.base ∧ ContinuousOn F K ∧
        ∀ γ : unitInterval → ℝ × ℝ, Continuous γ → range γ ⊆ A.base →
          γ 0 ∈ A.sides → γ 1 ∈ A.sides →
          connectedComponentIn A.sides (γ 0) ≠ connectedComponentIn A.sides (γ 1) →
          ∃ t' t'' : unitInterval, t' ≤ t'' ∧ γ '' Icc t' t'' ⊆ K ∧
            F '' (γ '' Icc t' t'') ⊆ B.base ∧
            F (γ t') ∈ B.sides ∧ F (γ t'') ∈ B.sides ∧
            connectedComponentIn B.sides (F (γ t')) ≠
              connectedComponentIn B.sides (F (γ t'')) := by
  rw [stretchesAlongPaths_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h γ hγ hγ_sub h0 h1 hne
    obtain ⟨t', t'', htt, hK, hB, hends⟩ :=
      h γ hγ hγ_sub ((connectedComponentIn_sides_ne_iff A h0 h1).mp hne)
    have ht'B : F (γ t') ∈ B.sides := hends.elim (fun hL ↦ Or.inl hL.1) (fun hR ↦ Or.inr hR.1)
    have ht''B : F (γ t'') ∈ B.sides := hends.elim (fun hL ↦ Or.inr hL.2) (fun hR ↦ Or.inl hR.2)
    exact ⟨t', t'', htt, hK, hB, ht'B, ht''B,
      (connectedComponentIn_sides_ne_iff B ht'B ht''B).mpr hends⟩
  · intro h γ hγ hγ_sub hends
    have h0 : γ 0 ∈ A.sides := hends.elim (fun hL ↦ Or.inl hL.1) (fun hR ↦ Or.inr hR.1)
    have h1 : γ 1 ∈ A.sides := hends.elim (fun hL ↦ Or.inr hL.2) (fun hR ↦ Or.inl hR.2)
    obtain ⟨t', t'', htt, hK, hB, ht'B, ht''B, hne⟩ :=
      h γ hγ hγ_sub h0 h1 ((connectedComponentIn_sides_ne_iff A h0 h1).mpr hends)
    exact ⟨t', t'', htt, hK, hB, (connectedComponentIn_sides_ne_iff B ht'B ht''B).mp hne⟩

/-- Reflexivity of `StretchesAlongPaths`: `(A.base, id)` stretches `A` to `A` along paths. -/
theorem StretchesAlongPaths.refl (A : OrientedRectangle) :
    StretchesAlongPaths A.base id A A := by
  refine ⟨A.isCompact, Subset.rfl, continuousOn_id, fun γ _ hγ_sub hγ_ends ↦ ?_⟩
  refine ⟨0, 1, zero_le_one, (image_subset_range _ _).trans hγ_sub, ?_, hγ_ends⟩
  rw [image_id]; exact (image_subset_range _ _).trans hγ_sub

/-- Enlarging the compact domain `K ⊆ K'` preserves `StretchesAlongPaths` provided `K'` is compact,
lies in `A.base`, and `F` remains continuous on `K'`. -/
theorem StretchesAlongPaths.mono {K K' : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {A B : OrientedRectangle} (h : StretchesAlongPaths K F A B) (hKK' : K ⊆ K')
    (hK'_comp : IsCompact K') (hK'_sub : K' ⊆ A.base) (hF_cont : ContinuousOn F K') :
    StretchesAlongPaths K' F A B := by
  exact ⟨hK'_comp, hK'_sub, hF_cont, fun _ hγ hγ_sub hγ_ends ↦
    let ⟨t', t'', htt, hK, hB, hends⟩ := h.stretch hγ hγ_sub hγ_ends
    ⟨t', t'', htt, hK.trans hKK', hB, hends⟩⟩

/-- Replacing `F` by a map `F'` agreeing with `F` on `K` preserves `StretchesAlongPaths`. -/
theorem StretchesAlongPaths.mono_fun {K : Set (ℝ × ℝ)} {F F' : ℝ × ℝ → ℝ × ℝ}
    {A B : OrientedRectangle} (h : StretchesAlongPaths K F A B) (hEq : EqOn F F' K) :
    StretchesAlongPaths K F' A B := by
  refine ⟨h.isCompact, h.subset, h.continuousOn.congr fun x hx ↦ (hEq hx).symm, ?_⟩
  intro γ hγ hγ_sub hγ_ends
  obtain ⟨t', t'', htt, hK, hB, hends⟩ := h.stretch hγ hγ_sub hγ_ends
  have ht' : γ t' ∈ K := hK ⟨t', left_mem_Icc.mpr htt, rfl⟩
  have ht'' : γ t'' ∈ K := hK ⟨t'', right_mem_Icc.mpr htt, rfl⟩
  have himg : F' '' (γ '' Icc t' t'') = F '' (γ '' Icc t' t'') :=
    image_congr fun _ hx ↦ (hEq (hK hx)).symm
  exact ⟨t', t'', htt, hK, himg ▸ hB, by rwa [← hEq ht', ← hEq ht'']⟩

private def subintervalMap (s' s'' u : unitInterval) : unitInterval :=
  ⟨(1 - (u : ℝ)) * (s' : ℝ) + (u : ℝ) * (s'' : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) s'.2.1) (mul_nonneg u.2.1 s''.2.1),
    by nlinarith [u.2.1, u.2.2, s'.2.2, s''.2.2]⟩

private lemma subintervalMap_zero (s' s'' : unitInterval) : subintervalMap s' s'' 0 = s' :=
  Subtype.ext (by simp [subintervalMap])

private lemma subintervalMap_one (s' s'' : unitInterval) : subintervalMap s' s'' 1 = s'' :=
  Subtype.ext (by simp [subintervalMap])

private lemma continuous_subintervalMap (s' s'' : unitInterval) :
    Continuous (subintervalMap s' s'') :=
  (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)).subtype_mk _

private lemma monotone_subintervalMap {s' s'' : unitInterval} (hss : s' ≤ s'') :
    Monotone (subintervalMap s' s'') := fun a b hab ↦ Subtype.coe_le_coe.mp (by
  dsimp only [subintervalMap]
  have hs : (0 : ℝ) ≤ (s'' : ℝ) - (s' : ℝ) := sub_nonneg.mpr hss
  have hu : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  nlinarith)

private lemma subintervalMap_image_Icc {s' s'' : unitInterval} (hss : s' ≤ s'')
    {u' u'' : unitInterval} (huu : u' ≤ u'') :
    subintervalMap s' s'' '' Icc u' u'' =
      Icc (subintervalMap s' s'' u') (subintervalMap s' s'' u'') := by
  ext t
  refine ⟨by rintro ⟨u, hu, rfl⟩
             exact ⟨monotone_subintervalMap hss hu.1, monotone_subintervalMap hss hu.2⟩,
    fun ht ↦ ?_⟩
  let φ : ℝ → ℝ := fun r ↦ (1 - r) * (s' : ℝ) + r * (s'' : ℝ)
  have hφ : ContinuousOn φ (Icc (u' : ℝ) (u'' : ℝ)) := Continuous.continuousOn (by fun_prop)
  obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc (Subtype.coe_le_coe.mpr huu) hφ ⟨ht.1, ht.2⟩
  exact ⟨⟨r, u'.2.1.trans hr.1, hr.2.trans u''.2.2⟩, ⟨hr.1, hr.2⟩, Subtype.ext hrt⟩

/-- **Composition Law for Stretching Along Paths**: if `(K, F)` stretches `A` to `B` and `(L, G)`
stretches `B` to `C`, then `(K ∩ F ⁻¹' L, G ∘ F)` stretches `A` to `C`. -/
theorem StretchesAlongPaths.comp {K L : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ × ℝ}
    {A B C : OrientedRectangle} (hF : StretchesAlongPaths K F A B)
    (hG : StretchesAlongPaths L G B C) :
    StretchesAlongPaths (K ∩ F ⁻¹' L) (G ∘ F) A C := by
  have hcomp : IsCompact (K ∩ F ⁻¹' L) :=
    hF.isCompact.of_isClosed_subset
      (hF.continuousOn.preimage_isClosed_of_isClosed hF.isCompact.isClosed hG.isCompact.isClosed)
      inter_subset_left
  refine ⟨hcomp, inter_subset_left.trans hF.subset,
    hG.continuousOn.comp (hF.continuousOn.mono inter_subset_left) fun _ hx ↦ hx.2, ?_⟩
  intro γ hγ hγ_sub hγ_ends
  obtain ⟨s', s'', hss, hγ_K, hF_B, hF_ends⟩ := hF.stretch hγ hγ_sub hγ_ends
  let σ : unitInterval → unitInterval := subintervalMap s' s''
  have hσ_range : ∀ u : unitInterval, σ u ∈ Icc s' s'' := fun u ↦ by
    have hmem : σ u ∈ σ '' Icc (0 : unitInterval) 1 :=
      ⟨u, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩
    rw [subintervalMap_image_Icc hss zero_le_one, subintervalMap_zero, subintervalMap_one] at hmem
    exact hmem
  let η : unitInterval → ℝ × ℝ := F ∘ γ ∘ σ
  have hη_cont : Continuous η :=
    hF.continuousOn.comp_continuous (hγ.comp (continuous_subintervalMap s' s''))
      fun u ↦ hγ_K ⟨σ u, hσ_range u, rfl⟩
  have hη_sub : range η ⊆ B.base := by
    rintro _ ⟨u, rfl⟩; exact hF_B ⟨γ (σ u), ⟨σ u, hσ_range u, rfl⟩, rfl⟩
  have hη_ends : (η 0 ∈ B.leftSide ∧ η 1 ∈ B.rightSide) ∨
      (η 0 ∈ B.rightSide ∧ η 1 ∈ B.leftSide) := by
    simpa [η, σ, subintervalMap_zero, subintervalMap_one] using hF_ends
  obtain ⟨u', u'', huu, hη_L, hG_C, hG_ends⟩ := hG.stretch hη_cont hη_sub hη_ends
  have himg_σ : σ '' Icc u' u'' = Icc (σ u') (σ u'') := subintervalMap_image_Icc hss huu
  refine ⟨σ u', σ u'', monotone_subintervalMap hss huu, ?_, ?_, by simpa [η] using hG_ends⟩
  · rw [← himg_σ]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨hγ_K ⟨σ u, hσ_range u, rfl⟩, hη_L ⟨u, hu, rfl⟩⟩
  · rw [← himg_σ]
    rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    exact hG_C ⟨η u, ⟨u, hu, rfl⟩, rfl⟩

/-- **Composition Law under `MapsTo`**: if `(K, F)` stretches `A` to `B`, `(L, G)` stretches `B`
to `C`, and `F` maps `K` into `L`, then `(K, G ∘ F)` stretches `A` to `C`. -/
theorem StretchesAlongPaths.comp_of_mapsTo {K L : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ × ℝ}
    {A B C : OrientedRectangle} (hF : StretchesAlongPaths K F A B)
    (hG : StretchesAlongPaths L G B C) (hKL : MapsTo F K L) :
    StretchesAlongPaths K (G ∘ F) A C := by
  have h := hF.comp hG
  rwa [inter_eq_left.mpr hKL] at h

end Calculus

section FixedPoint

/-- **SAP Fixed-Point Theorem**: if `(K, F)` stretches an oriented rectangle `A` to itself along
paths (`PaperLib.Dynamics.StretchesAlongPaths K F A A`), then `F` admits a fixed point in `K`. -/
theorem exists_fixedPt_of_stretchesAlongPaths {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {A : OrientedRectangle} (h : StretchesAlongPaths K F A A) :
    ∃ p ∈ K, F p = p := by
  let M : Set (ℝ × ℝ) := K ∩ F ⁻¹' A.base
  have hM_comp : IsCompact M :=
    h.isCompact.of_isClosed_subset
      (h.continuousOn.preimage_isClosed_of_isClosed h.isCompact.isClosed A.isClosed)
      inter_subset_left
  have hstretch : ∀ γ : unitInterval → ℝ × ℝ, Continuous γ → range γ ⊆ A.base →
      γ 0 ∈ A.leftSide → γ 1 ∈ A.rightSide →
      ∃ t' t'' : unitInterval, t' ≤ t'' ∧ γ '' Icc t' t'' ⊆ M ∧
        ((F (γ t') ∈ A.leftSide ∧ F (γ t'') ∈ A.rightSide) ∨
          (F (γ t') ∈ A.rightSide ∧ F (γ t'') ∈ A.leftSide)) := by
    intro γ hγ hγ_sub h0 h1
    obtain ⟨t', t'', htt, hK, hB, hends⟩ := h.stretch hγ hγ_sub (Or.inl ⟨h0, h1⟩)
    exact ⟨t', t'', htt, subset_inter hK fun p hp ↦ hB (mem_image_of_mem F hp), hends⟩
  obtain ⟨p, hpM, hfix⟩ := exists_fixedPt_of_stretches_orientedRectangle A hM_comp
    (inter_subset_left.trans h.subset) (h.continuousOn.mono inter_subset_left)
    (fun _ hp ↦ hp.2) hstretch
  exact ⟨p, hpM.1, hfix⟩

end FixedPoint

section Witnesses

/-- Vertical-slab criterion on `unitSquareRectangle`: any continuous map `F` on
`[a, b] × [0, 1] ⊆ [0, 1]²` (`0 ≤ a < b ≤ 1`) taking values in `[0, 1]²` and mapping `{a} × [0, 1]`
and `{b} × [0, 1]` into opposite vertical sides of `[0, 1]²` satisfies
`StretchesAlongPaths (Icc a b ×ˢ Icc 0 1) F unitSquareRectangle unitSquareRectangle`. -/
theorem stretchesAlongPaths_unitSquare_slab {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    {F : ℝ × ℝ → ℝ × ℝ} (hF_cont : ContinuousOn F (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hF_maps : ∀ p ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, F p ∈ planarUnitSquare)
    (hF_sides : (∀ y ∈ Icc (0 : ℝ) 1, (F (a, y)).1 = 0 ∧ (F (b, y)).1 = 1) ∨
      (∀ y ∈ Icc (0 : ℝ) 1, (F (a, y)).1 = 1 ∧ (F (b, y)).1 = 0)) :
    StretchesAlongPaths (Icc a b ×ˢ Icc (0 : ℝ) 1) F
      unitSquareRectangle unitSquareRectangle := by
  refine stretchesAlongPaths_of_left_to_right (isCompact_Icc.prod isCompact_Icc) ?_ hF_cont ?_
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact mem_planarUnitSquare_iff.mpr ⟨ha0.trans hx.1, hx.2.trans hb1, hy⟩
  · intro γ hγ hγ_sub h0 h1
    obtain ⟨_, h0L⟩ := unitSquareRectangle.mem_leftSide_iff.mp h0
    obtain ⟨_, h1R⟩ := unitSquareRectangle.mem_rightSide_iff.mp h1
    have h0' : (γ 0).1 = 0 := (mem_unitSquareLeft_iff.mp h0L).1
    have h1' : (γ 1).1 = 1 := (mem_unitSquareRight_iff.mp h1R).1
    obtain ⟨t', t'', htt, himg, hend⟩ := exists_Icc_mapsTo_Icc_endpoints (continuous_fst.comp hγ)
      hab ⟨0, by dsimp; linarith⟩ ⟨1, by dsimp; linarith⟩
    have hK : γ '' Icc t' t'' ⊆ Icc a b ×ˢ Icc 0 1 := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨himg ⟨t, ht, rfl⟩, (mem_planarUnitSquare_iff.mp (hγ_sub ⟨t, rfl⟩)).2.2⟩
    have hB : F '' (γ '' Icc t' t'') ⊆ unitSquareRectangle.base := by
      rintro _ ⟨p, hp, rfl⟩; exact hF_maps p (hK hp)
    have hpt' := hK ⟨t', left_mem_Icc.mpr htt, rfl⟩
    have hpt'' := hK ⟨t'', right_mem_Icc.mpr htt, rfl⟩
    have hL : ∀ q ∈ planarUnitSquare, q.1 = 0 → q ∈ unitSquareRectangle.leftSide := fun q hq h0 ↦
      unitSquareRectangle.mem_leftSide_iff.mpr
        ⟨hq, mem_unitSquareLeft_iff.mpr ⟨h0, (mem_planarUnitSquare_iff.mp hq).2.2⟩⟩
    have hR : ∀ q ∈ planarUnitSquare, q.1 = 1 → q ∈ unitSquareRectangle.rightSide := fun q hq h1 ↦
      unitSquareRectangle.mem_rightSide_iff.mpr
        ⟨hq, mem_unitSquareRight_iff.mpr ⟨h1, (mem_planarUnitSquare_iff.mp hq).2.2⟩⟩
    have hf1 := hF_maps _ hpt'; have hf2 := hF_maps _ hpt''
    refine ⟨t', t'', htt, hK, hB, ?_⟩
    rcases hend with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases hF_sides with hs | hs
    · exact Or.inl ⟨hL _ hf1 ((Prod.ext ha.symm rfl : (a, (γ t').2) = γ t') ▸ (hs _ hpt'.2).1),
        hR _ hf2 ((Prod.ext hb.symm rfl : (b, (γ t'').2) = γ t'') ▸ (hs _ hpt''.2).2)⟩
    · exact Or.inr ⟨hR _ hf1 ((Prod.ext ha.symm rfl : (a, (γ t').2) = γ t') ▸ (hs _ hpt'.2).1),
        hL _ hf2 ((Prod.ext hb.symm rfl : (b, (γ t'').2) = γ t'') ▸ (hs _ hpt''.2).2)⟩
    · exact Or.inr ⟨hR _ hf1 ((Prod.ext hb.symm rfl : (b, (γ t').2) = γ t') ▸ (hs _ hpt'.2).2),
        hL _ hf2 ((Prod.ext ha.symm rfl : (a, (γ t'').2) = γ t'') ▸ (hs _ hpt''.2).1)⟩
    · exact Or.inl ⟨hL _ hf1 ((Prod.ext hb.symm rfl : (b, (γ t').2) = γ t') ▸ (hs _ hpt'.2).2),
        hR _ hf2 ((Prod.ext ha.symm rfl : (a, (γ t'').2) = γ t'') ▸ (hs _ hpt''.2).1)⟩

/-- Positive SAP witness: the horizontal expanding affine map
`(x, y) ↦ (2 * x - 1 / 2, y / 2 + 1 / 4)` on `[1 / 4, 3 / 4] × [0, 1]` stretches
`unitSquareRectangle` to itself along paths. -/
private theorem stretchesAlongPaths_affine_unitSquare_witness :
    StretchesAlongPaths (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) 1)
      (fun q ↦ (2 * q.1 - 1 / 2, q.2 / 2 + 1 / 4))
      unitSquareRectangle unitSquareRectangle :=
  stretchesAlongPaths_unitSquare_slab (by norm_num) (by norm_num) (by norm_num)
    (Continuous.continuousOn (by fun_prop))
    (fun _ hp ↦ mem_planarUnitSquare_iff.mpr
      ⟨by linarith [hp.1.1], by linarith [hp.1.2], by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    (Or.inl fun _ _ ↦ ⟨by norm_num, by norm_num⟩)

private lemma horizontal_midline_crossing :
    let γ : unitInterval → ℝ × ℝ := fun t ↦ ((t : ℝ), 1 / 2)
    Continuous γ ∧ range γ ⊆ unitSquareRectangle.base ∧
      γ 0 ∈ unitSquareRectangle.leftSide ∧ γ 1 ∈ unitSquareRectangle.rightSide := by
  refine ⟨continuous_subtype_val.prodMk continuous_const, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact mem_planarUnitSquare_iff.mpr ⟨t.2.1, t.2.2, by norm_num, by norm_num⟩
  · exact unitSquareRectangle.mem_leftSide_iff.mpr
      ⟨mem_planarUnitSquare_iff.mpr ⟨le_rfl, zero_le_one, by norm_num, by norm_num⟩,
       (mem_unitSquareLeft_iff (p := (0, 1 / 2))).mpr ⟨rfl, by norm_num, by norm_num⟩⟩
  · exact unitSquareRectangle.mem_rightSide_iff.mpr
      ⟨mem_planarUnitSquare_iff.mpr ⟨zero_le_one, le_rfl, by norm_num, by norm_num⟩,
       (mem_unitSquareRight_iff (p := (1, 1 / 2))).mpr ⟨rfl, by norm_num, by norm_num⟩⟩

/-- Negative SAP witness: no constant map `fun _ ↦ c` stretches any subset `K` from
`unitSquareRectangle` to `unitSquareRectangle` along paths. -/
theorem not_stretchesAlongPaths_const (K : Set (ℝ × ℝ)) (c : ℝ × ℝ) :
    ¬ StretchesAlongPaths K (fun _ ↦ c) unitSquareRectangle unitSquareRectangle := by
  intro h
  obtain ⟨hγ_cont, hγ_sub, h0, h1⟩ := horizontal_midline_crossing
  obtain ⟨_, _, _, _, _, hcases⟩ := h.stretch hγ_cont hγ_sub (Or.inl ⟨h0, h1⟩)
  rcases hcases with ⟨hcL, hcR⟩ | ⟨hcR, hcL⟩
  · exact disjoint_left.mp unitSquareRectangle.disjoint_leftSide_rightSide hcL hcR
  · exact disjoint_left.mp unitSquareRectangle.disjoint_leftSide_rightSide hcL hcR

/-- Negative SAP witness: the horizontal contraction `(x, y) ↦ (x / 2, y)` maps `planarUnitSquare`
continuously into `planarUnitSquare`, yet misses `unitSquareRectangle.rightSide` and therefore fails
to stretch `planarUnitSquare` to `unitSquareRectangle` along paths. -/
theorem not_stretchesAlongPaths_half_x :
    ¬ StretchesAlongPaths planarUnitSquare (fun q : ℝ × ℝ ↦ (q.1 / 2, q.2))
      unitSquareRectangle unitSquareRectangle := by
  intro h
  obtain ⟨hγ_cont, hγ_sub, h0, h1⟩ := horizontal_midline_crossing
  obtain ⟨t', t'', _, _, _, hcases⟩ := h.stretch hγ_cont hγ_sub (Or.inl ⟨h0, h1⟩)
  have hnot_right : ∀ t : unitInterval, (t : ℝ) / 2 ≠ 1 := fun t ↦ by linarith [t.2.2]
  rcases hcases with ⟨_, hR⟩ | ⟨hR, _⟩
  · obtain ⟨_, hR'⟩ := unitSquareRectangle.mem_rightSide_iff.mp hR
    exact hnot_right t'' (mem_unitSquareRight_iff.mp hR').1
  · obtain ⟨_, hR'⟩ := unitSquareRectangle.mem_rightSide_iff.mp hR
    exact hnot_right t' (mem_unitSquareRight_iff.mp hR').1

end Witnesses

end PaperLib.Dynamics
