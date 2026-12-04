module

public import PaperLib.Dynamics.Surface.StaircaseAffineCriterion
import all PaperLib.Dynamics.Surface.AffineVeechSymmetry
import all PaperLib.Dynamics.Surface.InfiniteStaircase

/-!
# Affine Symmetry Generators of Hooper's `λ`-Staircase

This module constructs the three generating orientation-preserving affine homeomorphisms of Hooper's
`λ`-staircase `lambdaStaircaseSurface lam hlam` (`λ ≥ 2`) and proves the subgroup inclusion
`hooperStaircaseAffineGroup lam hlam ⊆ oneFormPosAffineDerivSet`:

* `PaperLib.Dynamics.hooperNegOneHomeo`: the central involution with linear derivative `-I₂`.
* `PaperLib.Dynamics.hooperRotHomeo`: the scaled quarter-turn with linear derivative
  `hooperStaircaseRotGL lam hlam = [[0, r], [-r, 0]]`.
* `PaperLib.Dynamics.hooperShearHomeo`: the horizontal parabolic shear with linear derivative
  `mapGL ℝ (parabolicHoriz lam) = [[1, λ], [0, 1]]`.

## Main results

* `PaperLib.Dynamics.hooperNegOneHomeo`, `PaperLib.Dynamics.isAffine_hooperNegOneHomeo`
* `PaperLib.Dynamics.hooperRotHomeo`, `PaperLib.Dynamics.isAffine_hooperRotHomeo`
* `PaperLib.Dynamics.hooperShearHomeo`, `PaperLib.Dynamics.isAffine_hooperShearHomeo`
* `PaperLib.Dynamics.hooperStaircaseAffineGroup_subset_oneFormPosAffineDerivSet`:
  `(hooperStaircaseAffineGroup lam hlam : Set (GL (Fin 2) ℝ)) ⊆
    oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form`.

## References

* W. P. Hooper, P. Hubert, and B. Weiss, *Dynamics on the infinite staircase*,
  *Discrete Contin. Dyn. Syst.* **33** (2013), no. 9, 4341–4355,
  DOI `10.3934/dcds.2013.33.4341`.
* W. P. Hooper, *The invariant measures of some infinite interval exchange maps*,
  *Geom. Topol.* **19** (2015), 1895–2038, DOI `10.2140/gt.2015.19.1895`.
-/

public section
noncomputable section

open Complex Filter Function Set Topology TauCeti.RiemannSurface
open scoped ContDiff Manifold

namespace PaperLib.Dynamics
open _root_.Dynamics

private abbrev Spt := ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1

private lemma spt_ext {p q : Spt} (h1 : p.1 = q.1) (hx : p.2.1.1 = q.2.1.1)
    (hy : p.2.2.1 = q.2.2.1) : p = q :=
  Prod.ext h1 (Prod.ext (Subtype.ext hx) (Subtype.ext hy))

/-! ### 7. Generator 2: Scaled Quarter-Turn (`R_λ = [[0, r], [-r, 0]]`) -/

private def rotRaw (p : StaircaseRegPt) : StaircaseRegPt :=
  if h : p.1.2.1.1 ≤ 1 then
    ⟨(p.1.1 + 1, ⟨1 + p.1.2.2.1, by linarith [p.1.2.2.2.1], by linarith [p.1.2.2.2.2]⟩,
      ⟨1 - p.1.2.1.1, by linarith, by linarith [p.1.2.1.2.1]⟩),
      fun ⟨hx, hy⟩ ↦ p.2 ⟨by
        rcases hy with h1 | h1
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by linarith),
        by rcases hx with h1 | h1 | h1
           · linarith [p.1.2.2.2.1]
           · exact Or.inl (by linarith)
           · exact Or.inr (by linarith)⟩⟩
  else
    ⟨(p.1.1, ⟨p.1.2.2.1, p.1.2.2.2.1, by linarith [p.1.2.2.2.2]⟩,
      ⟨2 - p.1.2.1.1, by linarith [p.1.2.1.2.2], by linarith⟩),
      fun ⟨hx, hy⟩ ↦ p.2 ⟨by
        rcases hy with h1 | h1
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inr (Or.inl (by linarith)),
        by rcases hx with h1 | h1 | h1
           · exact Or.inl h1
           · exact Or.inr h1
           · linarith [p.1.2.2.2.2]⟩⟩

private def rotInvRaw (p : StaircaseRegPt) : StaircaseRegPt :=
  if h : p.1.2.1.1 ≤ 1 then
    ⟨(p.1.1, ⟨2 - p.1.2.2.1, by linarith [p.1.2.2.2.2], by linarith [p.1.2.2.2.1]⟩,
      ⟨p.1.2.1.1, p.1.2.1.2.1, h⟩),
      fun ⟨hx, hy⟩ ↦ p.2 ⟨by
        rcases hy with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1),
        by rcases hx with h1 | h1 | h1
           · linarith [p.1.2.2.2.2]
           · exact Or.inr (by linarith)
           · exact Or.inl (by linarith)⟩⟩
  else
    ⟨(p.1.1 - 1, ⟨1 - p.1.2.2.1, by linarith [p.1.2.2.2.2], by linarith [p.1.2.2.2.1]⟩,
      ⟨p.1.2.1.1 - 1, by linarith, by linarith [p.1.2.1.2.2]⟩),
      fun ⟨hx, hy⟩ ↦ p.2 ⟨by
        rcases hy with h1 | h1
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith)),
        by rcases hx with h1 | h1 | h1
           · exact Or.inr (by linarith)
           · exact Or.inl (by linarith)
           · linarith [p.1.2.2.2.1]⟩⟩

private lemma rotRaw_mk_eq {p q : StaircaseRegPt} (h : staircaseRegMk p = staircaseRegMk q) :
    staircaseRegMk (rotRaw p) = staircaseRegMk (rotRaw q) := by
  have hrel : ∀ {a b : StaircaseRegPt}, generalizedStaircaseRel a.1 b.1 →
      staircaseRegMk (rotRaw a) = staircaseRegMk (rotRaw b) := by
    intro a b hr
    rcases generalizedStaircaseRel_iff.mp hr with ⟨h1, h0, h2, hy⟩ | ⟨ha1, hb0, hxle, h1, hx⟩ |
      ⟨ha1, hb0, hxge, h1, hx⟩
    · have hy' := congrArg Subtype.val hy
      unfold rotRaw; split_ifs with ha hb
      · linarith
      · exact mk_rel_reg' (Or.inr (Or.inr ⟨by dsimp only; linarith, by dsimp only; linarith,
          by dsimp only; linarith [a.1.2.2.2.1], by dsimp only; omega, by dsimp only; linarith⟩))
      · linarith
      · linarith
    · have hxa : a.1.2.1.1 ≠ 0 := fun h0 ↦ a.2 ⟨Or.inl h0, Or.inr ha1⟩
      have hagt : 0 < a.1.2.1.1 := lt_of_le_of_ne a.1.2.1.2.1 hxa.symm
      unfold rotRaw; split_ifs with ha hb
      · linarith
      · symm; exact mk_rel_reg' (Or.inl ⟨by dsimp only; omega, by dsimp only; linarith,
          by dsimp only; linarith, Subtype.ext (by dsimp only; linarith)⟩)
      · linarith
      · linarith
    · have hxa : a.1.2.1.1 ≠ 1 := fun h1' ↦ a.2 ⟨Or.inr (Or.inl h1'), Or.inr ha1⟩
      have hagt : 1 < a.1.2.1.1 := lt_of_le_of_ne hxge hxa.symm
      unfold rotRaw; split_ifs with ha hb
      · linarith
      · linarith
      · congr 1; apply Subtype.ext
        exact spt_ext (by dsimp only; omega) (by dsimp only; linarith) (by dsimp only; linarith)
      · linarith [a.1.2.1.2.2]
  rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
  · rw [Subtype.ext heq]
  · exact hrel hr
  · exact (hrel hr).symm

private lemma rotInvRaw_mk_eq {p q : StaircaseRegPt} (h : staircaseRegMk p = staircaseRegMk q) :
    staircaseRegMk (rotInvRaw p) = staircaseRegMk (rotInvRaw q) := by
  have hrel : ∀ {a b : StaircaseRegPt}, generalizedStaircaseRel a.1 b.1 →
      staircaseRegMk (rotInvRaw a) = staircaseRegMk (rotInvRaw b) := by
    intro a b hr
    rcases generalizedStaircaseRel_iff.mp hr with ⟨h1, h0, h2, hy⟩ | ⟨ha1, hb0, hxle, h1, hx⟩ |
      ⟨ha1, hb0, hxge, h1, hx⟩
    · have hy' := congrArg Subtype.val hy
      unfold rotInvRaw; split_ifs with ha hb
      · linarith
      · symm; exact mk_rel_reg' (Or.inr (Or.inl ⟨by dsimp only; linarith, by dsimp only; linarith,
          by dsimp only; linarith [b.1.2.2.2.1], by dsimp only; omega, by dsimp only; linarith⟩))
      · linarith
      · linarith
    · have hxa : a.1.2.1.1 ≠ 0 := fun h0 ↦ a.2 ⟨Or.inl h0, Or.inr ha1⟩
      have hagt : 0 < a.1.2.1.1 := lt_of_le_of_ne a.1.2.1.2.1 hxa.symm
      unfold rotInvRaw; split_ifs with ha hb
      · linarith
      · congr 1; apply Subtype.ext
        exact spt_ext (by dsimp only; omega) (by dsimp only; linarith) (by dsimp only; linarith)
      · linarith
      · linarith
    · have hxa : a.1.2.1.1 ≠ 1 := fun h1' ↦ a.2 ⟨Or.inr (Or.inl h1'), Or.inr ha1⟩
      have hagt : 1 < a.1.2.1.1 := lt_of_le_of_ne hxge hxa.symm
      unfold rotInvRaw; split_ifs with ha hb
      · linarith
      · linarith
      · exact mk_rel_reg' (Or.inl ⟨by dsimp only; omega, by dsimp only; linarith,
          by dsimp only; linarith, Subtype.ext (by dsimp only; linarith)⟩)
      · linarith [a.1.2.1.2.2]
  rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
  · rw [Subtype.ext heq]
  · exact hrel hr
  · exact (hrel hr).symm

private lemma continuous_rotRaw_mk : Continuous (fun p : StaircaseRegPt ↦
    staircaseRegMk (rotRaw p)) := by
  refine continuous_of_closed_le_ge (ψ := fun _ ↦ (1 : ℝ)) regPt_cont_x continuous_const ?_ ?_
  · have heq : (fun p : {p : StaircaseRegPt // p.1.2.1.1 ≤ 1} ↦
        staircaseRegMk (rotRaw p.1)) = fun p ↦ staircaseRegMk
        ⟨(p.1.1.1 + 1, ⟨1 + p.1.1.2.2.1, by linarith [p.1.1.2.2.2.1],
          by linarith [p.1.1.2.2.2.2]⟩,
          ⟨1 - p.1.1.2.1.1, by linarith [p.2], by linarith [p.1.1.2.1.2.1]⟩),
          fun ⟨hx, hy⟩ ↦ p.1.2 ⟨by
            rcases hy with h | h
            · exact Or.inr (Or.inl (by linarith))
            · exact Or.inl (by linarith),
            by rcases hx with h | h | h
               · linarith [p.1.1.2.2.2.1]
               · exact Or.inl (by linarith)
               · exact Or.inr (by linarith)⟩⟩ := by
      ext p; unfold rotRaw; split_ifs with h
      · rfl
      · exact absurd p.2 h
    rw [heq]
    exact continuous_regPt_mk
      ((regPt_cont_fst.comp continuous_subtype_val).add continuous_const)
      (continuous_const.add (regPt_cont_y.comp continuous_subtype_val))
      (continuous_const.sub (regPt_cont_x.comp continuous_subtype_val)) _ _ _
  · have heq : (fun p : {p : StaircaseRegPt // 1 ≤ p.1.2.1.1} ↦
        staircaseRegMk (rotRaw p.1)) = fun p ↦ staircaseRegMk
        ⟨(p.1.1.1, ⟨p.1.1.2.2.1, p.1.1.2.2.2.1, by linarith [p.1.1.2.2.2.2]⟩,
          ⟨2 - p.1.1.2.1.1, by linarith [p.1.1.2.1.2.2], by linarith [p.2]⟩),
          fun ⟨hx, hy⟩ ↦ p.1.2 ⟨by
            rcases hy with h | h
            · exact Or.inr (Or.inr (by linarith))
            · exact Or.inr (Or.inl (by linarith)),
            by rcases hx with h | h | h
               · exact Or.inl h
               · exact Or.inr h
               · linarith [p.1.1.2.2.2.2]⟩⟩ := by
      funext p; unfold rotRaw; split_ifs with h
      · symm; exact mk_rel_reg' (Or.inr (Or.inl ⟨by dsimp only; linarith [p.2],
          by dsimp only; linarith [p.2], p.1.1.2.2.2.2, rfl, by dsimp only; ring⟩))
      · rfl
    rw [heq]
    exact continuous_regPt_mk (regPt_cont_fst.comp continuous_subtype_val)
      (regPt_cont_y.comp continuous_subtype_val)
      (continuous_const.sub (regPt_cont_x.comp continuous_subtype_val)) _ _ _

private lemma continuous_rotInvRaw_mk : Continuous (fun p : StaircaseRegPt ↦
    staircaseRegMk (rotInvRaw p)) := by
  refine continuous_of_closed_le_ge (ψ := fun _ ↦ (1 : ℝ)) regPt_cont_x continuous_const ?_ ?_
  · have heq : (fun p : {p : StaircaseRegPt // p.1.2.1.1 ≤ 1} ↦
        staircaseRegMk (rotInvRaw p.1)) = fun p ↦ staircaseRegMk
        ⟨(p.1.1.1, ⟨2 - p.1.1.2.2.1, by linarith [p.1.1.2.2.2.2],
          by linarith [p.1.1.2.2.2.1]⟩, ⟨p.1.1.2.1.1, p.1.1.2.1.2.1, p.2⟩),
          fun ⟨hx, hy⟩ ↦ p.1.2 ⟨by
            rcases hy with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h),
            by rcases hx with h | h | h
               · linarith [p.1.1.2.2.2.2]
               · exact Or.inr (by linarith)
               · exact Or.inl (by linarith)⟩⟩ := by
      funext p; unfold rotInvRaw; split_ifs with h
      · rfl
      · exact absurd p.2 h
    rw [heq]
    exact continuous_regPt_mk (regPt_cont_fst.comp continuous_subtype_val)
      (continuous_const.sub (regPt_cont_y.comp continuous_subtype_val))
      (regPt_cont_x.comp continuous_subtype_val) _ _ _
  · have heq : (fun p : {p : StaircaseRegPt // 1 ≤ p.1.2.1.1} ↦
        staircaseRegMk (rotInvRaw p.1)) = fun p ↦ staircaseRegMk
        ⟨(p.1.1.1 - 1, ⟨1 - p.1.1.2.2.1, by linarith [p.1.1.2.2.2.2],
          by linarith [p.1.1.2.2.2.1]⟩,
          ⟨p.1.1.2.1.1 - 1, by linarith [p.2], by linarith [p.1.1.2.1.2.2]⟩),
          fun ⟨hx, hy⟩ ↦ p.1.2 ⟨by
            rcases hy with h | h
            · exact Or.inr (Or.inl (by linarith))
            · exact Or.inr (Or.inr (by linarith)),
            by rcases hx with h | h | h
               · exact Or.inr (by linarith)
               · exact Or.inl (by linarith)
               · linarith [p.1.1.2.2.2.1]⟩⟩ := by
      funext p; unfold rotInvRaw; split_ifs with h
      · exact mk_rel_reg' (Or.inr (Or.inr ⟨by dsimp only; linarith [p.2],
          by dsimp only; linarith [p.2], by dsimp only; linarith [p.1.1.2.2.2.2],
          rfl, by dsimp only; ring⟩))
      · rfl
    rw [heq]
    exact continuous_regPt_mk
      ((regPt_cont_fst.comp continuous_subtype_val).sub continuous_const)
      (continuous_const.sub (regPt_cont_y.comp continuous_subtype_val))
      ((regPt_cont_x.comp continuous_subtype_val).sub continuous_const) _ _ _

private lemma rotInv_rot (p : StaircaseRegPt) :
    staircaseRegMk (rotInvRaw (rotRaw p)) = staircaseRegMk p := by
  unfold rotRaw rotInvRaw; split_ifs with h1 h2 h3
  · dsimp only at h2
    have hy0 : p.1.2.2.1 = 0 := by linarith [p.1.2.2.2.1]
    exact mk_rel_reg' (Or.inr (Or.inr ⟨by dsimp only; linarith [p.1.2.1.2.1], hy0,
      by dsimp only; linarith [p.1.2.1.2.1], by dsimp only; omega, by dsimp only; linarith⟩))
  · congr 1; apply Subtype.ext
    exact spt_ext (by dsimp only; omega) (by dsimp only; linarith) (by dsimp only; linarith)
  · congr 1; apply Subtype.ext
    exact spt_ext rfl (by dsimp only; linarith) rfl
  · dsimp only at h3; linarith [p.1.2.2.2.2]

private lemma rot_rotInv (p : StaircaseRegPt) :
    staircaseRegMk (rotRaw (rotInvRaw p)) = staircaseRegMk p := by
  unfold rotInvRaw rotRaw; split_ifs with h1 h2 h3
  · dsimp only at h2
    have hy1 : p.1.2.2.1 = 1 := by linarith [p.1.2.2.2.2]
    symm; exact mk_rel_reg' (Or.inr (Or.inl ⟨hy1, by dsimp only; linarith, h1, rfl,
      by dsimp only; linarith⟩))
  · congr 1; apply Subtype.ext
    exact spt_ext rfl rfl (by dsimp only; linarith)
  · congr 1; apply Subtype.ext
    exact spt_ext (by dsimp only; omega) (by dsimp only; linarith) (by dsimp only; linarith)
  · dsimp only at h3; linarith [p.1.2.2.2.1]

/-- Scaled quarter-turn homeomorphism on `InfiniteStaircaseRegular` with linear derivative
`hooperStaircaseRotGL lam hlam = [[0, r], [-r, 0]]`. -/
def hooperRotHomeo : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular :=
  liftRegHomeo rotRaw rotInvRaw rotRaw_mk_eq rotInvRaw_mk_eq
    continuous_rotRaw_mk continuous_rotInvRaw_mk rotInv_rot rot_rotInv

private lemma hooperRotHomeo_apply_mk (p : StaircaseRegPt) :
    hooperRotHomeo (staircaseRegMk p) = staircaseRegMk (rotRaw p) :=
  liftRegHomeo_apply_mk p

theorem hooperRotHomeo_mem_hSeam_iff (q : InfiniteStaircaseRegular) :
    hooperRotHomeo q ∈ staircaseHSeam ↔ q ∈ staircaseVSeam := by
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  rw [hooperRotHomeo_apply_mk]
  constructor
  · rintro ⟨q', hq', hy'⟩
    have hrot_y : (rotRaw p).1.2.2.1 = 0 ∨ (rotRaw p).1.2.2.1 = 1 := by
      rcases staircaseRegMk_eq_iff.mp hq' with heq | hr | hr
      · rwa [heq] at hy'
      · rcases generalizedStaircaseRel_iff.mp hr with
          ⟨-, -, -, hy⟩ | ⟨-, hb0, -⟩ | ⟨-, hb0, -⟩
        · rwa [congrArg Subtype.val hy] at hy'
        · exact Or.inl hb0
        · exact Or.inl hb0
      · rcases generalizedStaircaseRel_iff.mp hr with
          ⟨-, -, -, hy⟩ | ⟨ha1, -⟩ | ⟨ha1, -⟩
        · rwa [← congrArg Subtype.val hy] at hy'
        · exact Or.inr ha1
        · exact Or.inr ha1
    refine ⟨p, rfl, ?_⟩
    unfold rotRaw at hrot_y; split_ifs at hrot_y with h
    · rcases hrot_y with h0 | h1
      · exact Or.inr (Or.inl (by dsimp only at h0; linarith))
      · exact Or.inl (by dsimp only at h1; linarith)
    · rcases hrot_y with h0 | h1
      · exact Or.inr (Or.inr (by dsimp only at h0; linarith))
      · exact Or.inr (Or.inl (by dsimp only at h1; linarith))
  · rintro ⟨p', hp', hx'⟩
    rw [← hooperRotHomeo_apply_mk, ← hp', hooperRotHomeo_apply_mk]
    refine ⟨rotRaw p', rfl, ?_⟩
    unfold rotRaw; split_ifs with h
    · rcases hx' with h0 | h1 | h2
      · exact Or.inr (by dsimp only; linarith)
      · exact Or.inl (by dsimp only; linarith)
      · linarith
    · rcases hx' with h0 | h1 | h2
      · linarith
      · linarith
      · exact Or.inl (by dsimp only; linarith)

theorem isAffine_hooperRotHomeo {lam : ℝ} (hlam : 2 ≤ lam) :
    IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam hooperRotHomeo)
      (hooperStaircaseRotGL lam hlam) := by
  let r := lambdaStaircaseRoot lam
  have hr_pos : 0 < r := lambdaStaircaseRoot_pos hlam
  have hM : (hooperStaircaseRotGL lam hlam).val = Matrix.of ![![0, r], ![-r, 0]] := by
    have hJ : (Matrix.SpecialLinearGroup.mapGL ℝ
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseRotJ)).val =
        Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.map, staircaseRotJ_coe]
    rw [hooperStaircaseRotGL_eq, Units.val_mul, hJ, coe_scalarGL2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, r]
  refine isAffine_of_halfStep hlam hooperRotHomeo _ (fun n ↦ ?_) (fun n ↦ ?_)
  · refine ⟨n + 1, ![r ^ (2 * n + 2), r ^ (2 * n + 1)], ?_, fun p h1 hx hy ↦ ?_⟩
    · rintro _ ⟨_, ⟨p, rfl, h1, hx, hy⟩, rfl⟩
      rw [hooperRotHomeo_apply_mk, mem_lambdaChartInt_source_iff]
      unfold rotRaw; split_ifs with h
      · exact ⟨by dsimp only; omega,
          ⟨by dsimp only; linarith [hy.1], by dsimp only; linarith [hy.2]⟩,
          ⟨by dsimp only; linarith [hx.2], by dsimp only; linarith [hx.1]⟩⟩
      · linarith [hx.2]
    · rw [hooperRotHomeo_apply_mk]
      have hle : p.1.2.1.1 ≤ 1 := hx.2.le
      have h1' : (rotRaw p).1.1 = n + 1 := by
        simp only [rotRaw, hle, ↓reduceDIte]; omega
      have hx' : (rotRaw p).1.2.1.1 ∈ Set.Ioo (0 : ℝ) 2 := by
        simp only [rotRaw, hle, ↓reduceDIte]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hy' : (rotRaw p).1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 := by
        simp only [rotRaw, hle, ↓reduceDIte]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [lambdaChartInt_apply_mk hlam (n + 1) h1' hx' hy',
        lambdaChartInt_apply_mk hlam n h1 ⟨hx.1, hx.2.trans one_lt_two⟩ hy]
      have hxval : (rotRaw p).1.2.1.1 = 1 + p.1.2.2.1 := by
        simp only [rotRaw, hle, ↓reduceDIte]
      have hyval : (rotRaw p).1.2.2.1 = 1 - p.1.2.1.1 := by
        simp only [rotRaw, hle, ↓reduceDIte]
      rw [hxval, hyval, hM]
      have hp1 : lambdaStaircaseRoot lam * lambdaStaircaseRoot lam ^ (2 * n - 1) =
          lambdaStaircaseRoot lam ^ (2 * n) := by
        rw [← zpow_one_add₀ hr_pos.ne']; congr 1; omega
      have hp2 : lambdaStaircaseRoot lam * lambdaStaircaseRoot lam ^ (2 * n) =
          lambdaStaircaseRoot lam ^ (2 * n + 1) := by
        rw [← zpow_one_add₀ hr_pos.ne']; congr 1; omega
      apply Complex.ext
      · simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
          zero_mul, mul_one, sub_self, add_zero, zero_add, vecToComplex_apply, Pi.add_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, complexToVec_apply, lambdaStaircaseStepX_eq, lambdaStepHeight_eq, r]
        split_ifs with hgt
        · linarith [hy.1]
        · have he1 : 2 * (n + 1) = 2 * n + 2 := by omega
          have he2 : 2 * (n + 1) - 2 = 2 * n := by omega
          rw [he2, he1]; linear_combination -p.1.2.2.1 * hp1
      · simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
          zero_mul, mul_one, sub_self, add_zero, zero_add, vecToComplex_apply, Pi.add_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, complexToVec_apply, lambdaStaircaseStepX_eq, lambdaStepHeight_eq, r,
          hle, ↓reduceIte]
        have he3 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        rw [he3]; linear_combination p.1.2.1.1 * hp2
  · refine ⟨n, ![0, r ^ (2 * n - 1) + r ^ (2 * n + 1)], ?_, fun p h1 hx hy ↦ ?_⟩
    · rintro _ ⟨_, ⟨p, rfl, h1, hx, hy⟩, rfl⟩
      rw [hooperRotHomeo_apply_mk, mem_lambdaChartInt_source_iff]
      unfold rotRaw; split_ifs with h
      · linarith [hx.1]
      · exact ⟨h1, ⟨hy.1, hy.2.trans one_lt_two⟩,
          ⟨by dsimp only; linarith [hx.2], by dsimp only; linarith [hx.1]⟩⟩
    · rw [hooperRotHomeo_apply_mk]
      have hgt : ¬ p.1.2.1.1 ≤ 1 := not_le.mpr hx.1
      have h1' : (rotRaw p).1.1 = n := by
        simp only [rotRaw, hgt, ↓reduceDIte]; exact h1
      have hx' : (rotRaw p).1.2.1.1 ∈ Set.Ioo (0 : ℝ) 2 := by
        simp only [rotRaw, hgt, ↓reduceDIte]
        exact ⟨hy.1, hy.2.trans one_lt_two⟩
      have hy' : (rotRaw p).1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 := by
        simp only [rotRaw, hgt, ↓reduceDIte]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [lambdaChartInt_apply_mk hlam n h1' hx' hy',
        lambdaChartInt_apply_mk hlam n h1 ⟨zero_lt_one.trans hx.1, hx.2⟩ hy]
      have hxval : (rotRaw p).1.2.1.1 = p.1.2.2.1 := by
        simp only [rotRaw, hgt, ↓reduceDIte]
      have hyval : (rotRaw p).1.2.2.1 = 2 - p.1.2.1.1 := by
        simp only [rotRaw, hgt, ↓reduceDIte]
      rw [hxval, hyval, hM]
      have hp1 : lambdaStaircaseRoot lam * lambdaStaircaseRoot lam ^ (2 * n - 1) =
          lambdaStaircaseRoot lam ^ (2 * n) := by
        rw [← zpow_one_add₀ hr_pos.ne']; congr 1; omega
      have hp2 : lambdaStaircaseRoot lam * lambdaStaircaseRoot lam ^ (2 * n) =
          lambdaStaircaseRoot lam ^ (2 * n + 1) := by
        rw [← zpow_one_add₀ hr_pos.ne']; congr 1; omega
      have hp3 : lambdaStaircaseRoot lam * lambdaStaircaseRoot lam ^ (2 * n - 2) =
          lambdaStaircaseRoot lam ^ (2 * n - 1) := by
        rw [← zpow_one_add₀ hr_pos.ne']; congr 1; omega
      apply Complex.ext
      · simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
          zero_mul, mul_one, sub_self, add_zero, zero_add, vecToComplex_apply, Pi.add_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, complexToVec_apply, lambdaStaircaseStepX_eq, lambdaStepHeight_eq, r]
        split_ifs with hle
        · linear_combination -p.1.2.2.1 * hp1
        · linarith [hy.2]
      · simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
          zero_mul, mul_one, sub_self, add_zero, zero_add, vecToComplex_apply, Pi.add_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, complexToVec_apply, lambdaStaircaseStepX_eq, lambdaStepHeight_eq, r,
          hgt, ↓reduceIte]
        linear_combination hp2 + (p.1.2.1.1 - 1) * hp3

/-! ### 8. Generator 3: Horizontal Parabolic Shear (`[[1, λ], [0, 1]]`) -/

private lemma lambdaStaircaseStepX_zero (lam : ℝ) (n : ℤ) :
    lambdaStaircaseStepX lam n 0 = 0 := by
  simp [lambdaStaircaseStepX_eq]

private lemma lambdaStaircaseStepX_two_val (lam : ℝ) (n : ℤ) :
    lambdaStaircaseStepX lam n 2 = lambdaStepWidth lam n := by
  rw [lambdaStaircaseStepX_eq, lambdaStepWidth_eq]
  simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, ↓reduceIte]; ring

private lemma lambdaStaircaseStepX_mem_Icc {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    lambdaStaircaseStepX lam n x ∈ Set.Icc 0 (lambdaStepWidth lam n) := by
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hp1 : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
  have hp2 : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
  rw [lambdaStaircaseStepX_eq, lambdaStepWidth_eq]
  split_ifs with h
  · exact ⟨by nlinarith [hx.1], by nlinarith [hx.1]⟩
  · exact ⟨by nlinarith, by nlinarith [hx.2]⟩

private lemma lambdaStaircaseStepXInv_mem_Icc {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X : ℝ}
    (hX : X ∈ Set.Icc 0 (lambdaStepWidth lam n)) :
    lambdaStaircaseStepXInv lam n X ∈ Set.Icc (0 : ℝ) 2 := by
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hp1 : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
  have hp2 : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
  rw [lambdaStaircaseStepXInv_eq]
  split_ifs with h
  · exact ⟨div_nonneg hX.1 hp1.le, (div_le_one hp1).mpr h |>.trans (by norm_num)⟩
  · have hW : X ≤ lambdaStaircaseRoot lam ^ (2 * n) + lambdaStaircaseRoot lam ^ (2 * n - 2) := hX.2
    have h1 : 0 ≤ (X - lambdaStaircaseRoot lam ^ (2 * n)) /
        lambdaStaircaseRoot lam ^ (2 * n - 2) := div_nonneg (by linarith) hp2.le
    have h2 : (X - lambdaStaircaseRoot lam ^ (2 * n)) /
        lambdaStaircaseRoot lam ^ (2 * n - 2) ≤ 1 := (div_le_one hp2).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩

private lemma lambdaStaircaseStepXInv_eq_zero_iff {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X : ℝ} :
    lambdaStaircaseStepXInv lam n X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have := congrArg (lambdaStaircaseStepX lam n) h
    rwa [lambdaStaircaseStepX_right_inv hlam n, lambdaStaircaseStepX_zero] at this
  · rintro rfl
    calc lambdaStaircaseStepXInv lam n 0
        = lambdaStaircaseStepXInv lam n (lambdaStaircaseStepX lam n 0) := by
            rw [lambdaStaircaseStepX_zero]
      _ = 0 := lambdaStaircaseStepXInv_left_inv hlam n 0

private lemma lambdaStaircaseStepXInv_eq_two_iff {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X : ℝ} :
    lambdaStaircaseStepXInv lam n X = 2 ↔ X = lambdaStepWidth lam n := by
  constructor
  · intro h
    have := congrArg (lambdaStaircaseStepX lam n) h
    rwa [lambdaStaircaseStepX_right_inv hlam n, lambdaStaircaseStepX_two_val] at this
  · rintro rfl
    calc lambdaStaircaseStepXInv lam n (lambdaStepWidth lam n)
        = lambdaStaircaseStepXInv lam n (lambdaStaircaseStepX lam n 2) := by
            rw [lambdaStaircaseStepX_two_val]
      _ = 2 := lambdaStaircaseStepXInv_left_inv hlam n 2

private def shearXRaw (lam : ℝ) (p : StaircaseRegPt) : ℝ :=
  let X := lambdaStaircaseStepX lam p.1.1 p.1.2.1.1
  let s := X + lam * (lambdaStepHeight lam p.1.1 * p.1.2.2.1)
  if s ≤ lambdaStepWidth lam p.1.1 then s else s - lambdaStepWidth lam p.1.1

private def shearInvXRaw (lam : ℝ) (p : StaircaseRegPt) : ℝ :=
  let X := lambdaStaircaseStepX lam p.1.1 p.1.2.1.1
  let d := X - lam * (lambdaStepHeight lam p.1.1 * p.1.2.2.1)
  if 0 ≤ d then d else d + lambdaStepWidth lam p.1.1

private lemma shearShift_eq {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt) :
    lam * (lambdaStepHeight lam p.1.1 * p.1.2.2.1) =
      lambdaStepWidth lam p.1.1 * p.1.2.2.1 := by
  rw [← mul_assoc, ← lambdaStepWidth_eq_mul_height hlam p.1.1]

private lemma shearXRaw_mem_Icc {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt) :
    shearXRaw lam p ∈ Set.Icc 0 (lambdaStepWidth lam p.1.1) := by
  have hX := lambdaStaircaseStepX_mem_Icc hlam p.1.1 p.1.2.1.2
  have hWpos := lambdaStepWidth_pos hlam p.1.1
  unfold shearXRaw; dsimp only; rw [shearShift_eq hlam p]; split_ifs with h
  · exact ⟨by nlinarith [hX.1, p.1.2.2.2.1], h⟩
  · exact ⟨by linarith, by nlinarith [hX.2, p.1.2.2.2.2]⟩

private lemma shearInvXRaw_mem_Icc {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt) :
    shearInvXRaw lam p ∈ Set.Icc 0 (lambdaStepWidth lam p.1.1) := by
  have hX := lambdaStaircaseStepX_mem_Icc hlam p.1.1 p.1.2.1.2
  have hWpos := lambdaStepWidth_pos hlam p.1.1
  unfold shearInvXRaw; dsimp only; rw [shearShift_eq hlam p]; split_ifs with h
  · exact ⟨h, by nlinarith [hX.2, p.1.2.2.2.1]⟩
  · exact ⟨by nlinarith [hX.1, p.1.2.2.2.2], by linarith⟩

private lemma shearXRaw_eq_of_y01 {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt)
    (hy : p.1.2.2.1 = 0 ∨ p.1.2.2.1 = 1) :
    shearXRaw lam p = lambdaStaircaseStepX lam p.1.1 p.1.2.1.1 := by
  have hX := lambdaStaircaseStepX_mem_Icc hlam p.1.1 p.1.2.1.2
  unfold shearXRaw; dsimp only; rw [shearShift_eq hlam p]
  rcases hy with hy0 | hy1
  · rw [hy0, mul_zero, add_zero]; simp only [hX.2, ↓reduceIte]
  · have hx0 : p.1.2.1.1 ≠ 0 := fun h0 ↦ p.2 ⟨Or.inl h0, Or.inr hy1⟩
    have hx2 : p.1.2.1.1 ≠ 2 := fun h2 ↦ p.2 ⟨Or.inr (Or.inr h2), Or.inr hy1⟩
    have hXpos : 0 < lambdaStaircaseStepX lam p.1.1 p.1.2.1.1 :=
      (lambdaStaircaseStepX_mem_Ioo hlam p.1.1
        ⟨lt_of_le_of_ne p.1.2.1.2.1 hx0.symm, lt_of_le_of_ne p.1.2.1.2.2 hx2⟩).1
    rw [hy1, mul_one]; simp only [show ¬ lambdaStaircaseStepX lam p.1.1 p.1.2.1.1 +
      lambdaStepWidth lam p.1.1 ≤ lambdaStepWidth lam p.1.1 by linarith, ↓reduceIte]; ring

private lemma shearInvXRaw_eq_of_y01 {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt)
    (hy : p.1.2.2.1 = 0 ∨ p.1.2.2.1 = 1) :
    shearInvXRaw lam p = lambdaStaircaseStepX lam p.1.1 p.1.2.1.1 := by
  have hX := lambdaStaircaseStepX_mem_Icc hlam p.1.1 p.1.2.1.2
  unfold shearInvXRaw; dsimp only; rw [shearShift_eq hlam p]
  rcases hy with hy0 | hy1
  · rw [hy0, mul_zero, sub_zero]; simp only [hX.1, ↓reduceIte]
  · have hx0 : p.1.2.1.1 ≠ 0 := fun h0 ↦ p.2 ⟨Or.inl h0, Or.inr hy1⟩
    have hx2 : p.1.2.1.1 ≠ 2 := fun h2 ↦ p.2 ⟨Or.inr (Or.inr h2), Or.inr hy1⟩
    have hXlt : lambdaStaircaseStepX lam p.1.1 p.1.2.1.1 < lambdaStepWidth lam p.1.1 :=
      (lambdaStaircaseStepX_mem_Ioo hlam p.1.1
        ⟨lt_of_le_of_ne p.1.2.1.2.1 hx0.symm, lt_of_le_of_ne p.1.2.1.2.2 hx2⟩).2
    rw [hy1, mul_one]; simp only [show ¬ (0 : ℝ) ≤ lambdaStaircaseStepX lam p.1.1 p.1.2.1.1 -
      lambdaStepWidth lam p.1.1 by linarith, ↓reduceIte]; ring

private def shearRaw {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt) : StaircaseRegPt :=
  ⟨(p.1.1, ⟨lambdaStaircaseStepXInv lam p.1.1 (shearXRaw lam p),
    lambdaStaircaseStepXInv_mem_Icc hlam p.1.1 (shearXRaw_mem_Icc hlam p)⟩, p.1.2.2),
    fun ⟨hx, hy⟩ ↦ by
      dsimp only at hx hy
      rw [shearXRaw_eq_of_y01 hlam p hy, lambdaStaircaseStepXInv_left_inv hlam p.1.1] at hx
      exact p.2 ⟨hx, hy⟩⟩

private def shearInvRaw {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt) : StaircaseRegPt :=
  ⟨(p.1.1, ⟨lambdaStaircaseStepXInv lam p.1.1 (shearInvXRaw lam p),
    lambdaStaircaseStepXInv_mem_Icc hlam p.1.1 (shearInvXRaw_mem_Icc hlam p)⟩, p.1.2.2),
    fun ⟨hx, hy⟩ ↦ by
      dsimp only at hx hy
      rw [shearInvXRaw_eq_of_y01 hlam p hy, lambdaStaircaseStepXInv_left_inv hlam p.1.1] at hx
      exact p.2 ⟨hx, hy⟩⟩

private lemma shearRaw_eq_self_of_y01 {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt)
    (hy : p.1.2.2.1 = 0 ∨ p.1.2.2.1 = 1) : shearRaw hlam p = p := by
  apply Subtype.ext; refine spt_ext rfl ?_ rfl
  change lambdaStaircaseStepXInv lam p.1.1 (shearXRaw lam p) = p.1.2.1.1
  rw [shearXRaw_eq_of_y01 hlam p hy, lambdaStaircaseStepXInv_left_inv hlam p.1.1]

private lemma shearInvRaw_eq_self_of_y01 {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt)
    (hy : p.1.2.2.1 = 0 ∨ p.1.2.2.1 = 1) : shearInvRaw hlam p = p := by
  apply Subtype.ext; refine spt_ext rfl ?_ rfl
  change lambdaStaircaseStepXInv lam p.1.1 (shearInvXRaw lam p) = p.1.2.1.1
  rw [shearInvXRaw_eq_of_y01 hlam p hy, lambdaStaircaseStepXInv_left_inv hlam p.1.1]

private lemma shearRaw_mk_eq {lam : ℝ} (hlam : 2 ≤ lam) {p q : StaircaseRegPt}
    (h : staircaseRegMk p = staircaseRegMk q) :
    staircaseRegMk (shearRaw hlam p) = staircaseRegMk (shearRaw hlam q) := by
  have hrel : ∀ {a b : StaircaseRegPt}, generalizedStaircaseRel a.1 b.1 →
      staircaseRegMk (shearRaw hlam a) = staircaseRegMk (shearRaw hlam b) := by
    intro a b hr
    rcases generalizedStaircaseRel_iff.mp hr with ⟨h1, h0, h2, hy⟩ | ⟨ha1, hb0, _, _, _⟩ |
      ⟨ha1, hb0, _, _, _⟩
    · have hy0 : a.1.2.2.1 ≠ 0 := fun h' ↦ a.2 ⟨Or.inl h0, Or.inl h'⟩
      have hy1 : a.1.2.2.1 ≠ 1 := fun h' ↦ a.2 ⟨Or.inl h0, Or.inr h'⟩
      have hyIoo : a.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne a.1.2.2.2.1 hy0.symm, lt_of_le_of_ne a.1.2.2.2.2 hy1⟩
      have hWpos := lambdaStepWidth_pos hlam a.1.1
      have hW : lam * lambdaStepHeight lam a.1.1 = lambdaStepWidth lam a.1.1 :=
        (lambdaStepWidth_eq_mul_height hlam a.1.1).symm
      congr 1; apply Subtype.ext; refine spt_ext h1 ?_ (congrArg Subtype.val hy)
      change lambdaStaircaseStepXInv lam a.1.1 (shearXRaw lam a) =
        lambdaStaircaseStepXInv lam b.1.1 (shearXRaw lam b)
      rw [← h1]; congr 1; unfold shearXRaw; dsimp only
      rw [← h1, h0, h2, ← hy, lambdaStaircaseStepX_zero, lambdaStaircaseStepX_two_val]
      have hY : lam * (lambdaStepHeight lam a.1.1 * a.1.2.2.1) =
          lambdaStepWidth lam a.1.1 * a.1.2.2.1 := by rw [← mul_assoc, hW]
      rw [hY]; simp only [show 0 + lambdaStepWidth lam a.1.1 * a.1.2.2.1 ≤
        lambdaStepWidth lam a.1.1 by nlinarith [hyIoo.2], ↓reduceIte,
        show ¬ lambdaStepWidth lam a.1.1 + lambdaStepWidth lam a.1.1 * a.1.2.2.1 ≤
        lambdaStepWidth lam a.1.1 by nlinarith [hyIoo.1]]; ring
    · rw [shearRaw_eq_self_of_y01 hlam a (Or.inr ha1),
        shearRaw_eq_self_of_y01 hlam b (Or.inl hb0)]
      exact mk_rel_reg hr
    · rw [shearRaw_eq_self_of_y01 hlam a (Or.inr ha1),
        shearRaw_eq_self_of_y01 hlam b (Or.inl hb0)]
      exact mk_rel_reg hr
  rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
  · rw [Subtype.ext heq]
  · exact hrel hr
  · exact (hrel hr).symm

private lemma shearInvRaw_mk_eq {lam : ℝ} (hlam : 2 ≤ lam) {p q : StaircaseRegPt}
    (h : staircaseRegMk p = staircaseRegMk q) :
    staircaseRegMk (shearInvRaw hlam p) = staircaseRegMk (shearInvRaw hlam q) := by
  have hrel : ∀ {a b : StaircaseRegPt}, generalizedStaircaseRel a.1 b.1 →
      staircaseRegMk (shearInvRaw hlam a) = staircaseRegMk (shearInvRaw hlam b) := by
    intro a b hr
    rcases generalizedStaircaseRel_iff.mp hr with ⟨h1, h0, h2, hy⟩ | ⟨ha1, hb0, _, _, _⟩ |
      ⟨ha1, hb0, _, _, _⟩
    · have hy0 : a.1.2.2.1 ≠ 0 := fun h' ↦ a.2 ⟨Or.inl h0, Or.inl h'⟩
      have hy1 : a.1.2.2.1 ≠ 1 := fun h' ↦ a.2 ⟨Or.inl h0, Or.inr h'⟩
      have hyIoo : a.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne a.1.2.2.2.1 hy0.symm, lt_of_le_of_ne a.1.2.2.2.2 hy1⟩
      have hWpos := lambdaStepWidth_pos hlam a.1.1
      have hW : lam * lambdaStepHeight lam a.1.1 = lambdaStepWidth lam a.1.1 :=
        (lambdaStepWidth_eq_mul_height hlam a.1.1).symm
      congr 1; apply Subtype.ext; refine spt_ext h1 ?_ (congrArg Subtype.val hy)
      change lambdaStaircaseStepXInv lam a.1.1 (shearInvXRaw lam a) =
        lambdaStaircaseStepXInv lam b.1.1 (shearInvXRaw lam b)
      rw [← h1]; congr 1; unfold shearInvXRaw; dsimp only
      rw [← h1, h0, h2, ← hy, lambdaStaircaseStepX_zero, lambdaStaircaseStepX_two_val]
      have hY : lam * (lambdaStepHeight lam a.1.1 * a.1.2.2.1) =
          lambdaStepWidth lam a.1.1 * a.1.2.2.1 := by rw [← mul_assoc, hW]
      rw [hY]; simp only [show ¬ (0 : ℝ) ≤ 0 - lambdaStepWidth lam a.1.1 * a.1.2.2.1 by
        nlinarith [hyIoo.1], ↓reduceIte, show (0 : ℝ) ≤ lambdaStepWidth lam a.1.1 -
        lambdaStepWidth lam a.1.1 * a.1.2.2.1 by nlinarith [hyIoo.2]]; ring
    · rw [shearInvRaw_eq_self_of_y01 hlam a (Or.inr ha1),
        shearInvRaw_eq_self_of_y01 hlam b (Or.inl hb0)]
      exact mk_rel_reg hr
    · rw [shearInvRaw_eq_self_of_y01 hlam a (Or.inr ha1),
        shearInvRaw_eq_self_of_y01 hlam b (Or.inl hb0)]
      exact mk_rel_reg hr
  rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
  · rw [Subtype.ext heq]
  · exact hrel hr
  · exact (hrel hr).symm

private lemma continuous_on_step_fiber {f : StaircaseRegPt → InfiniteStaircaseRegular}
    (hf : ∀ n : ℤ, Continuous (fun p : {p : StaircaseRegPt // p.1.1 = n} ↦ f p.1)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p₀; let n := p₀.1.1
  have hopen : IsOpen {p : StaircaseRegPt | p.1.1 = n} :=
    (isOpen_discrete ({n} : Set ℤ)).preimage regPt_cont_fst
  exact (continuousOn_iff_continuous_domRestrict.mpr (hf n)).continuousAt (hopen.mem_nhds rfl)

private lemma continuous_shearRaw_mk {lam : ℝ} (hlam : 2 ≤ lam) :
    Continuous (fun p : StaircaseRegPt ↦ staircaseRegMk (shearRaw hlam p)) := by
  refine continuous_on_step_fiber fun n ↦ ?_
  let φ : {p : StaircaseRegPt // p.1.1 = n} → ℝ := fun p ↦
    lambdaStaircaseStepX lam n p.1.1.2.1.1 + lam * (lambdaStepHeight lam n * p.1.1.2.2.1)
  have hφ : Continuous φ :=
    ((continuous_lambdaStaircaseStepX lam n).comp (regPt_cont_x.comp continuous_subtype_val)).add
      (continuous_const.mul (continuous_const.mul (regPt_cont_y.comp continuous_subtype_val)))
  rw [← continuousOn_univ, show (Set.univ : Set {p : StaircaseRegPt // p.1.1 = n}) =
    {p | φ p ≤ lambdaStepWidth lam n} ∪ {p | lambdaStepWidth lam n ≤ φ p} from by
      ext p; simp [le_total]]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le hφ continuous_const) (isClosed_le continuous_const hφ)
  · rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ p : {q : {p : StaircaseRegPt // p.1.1 = n} // φ q ≤ lambdaStepWidth lam n},
        φ p.1 ∈ Set.Icc 0 (lambdaStepWidth lam n) := fun p ↦
      ⟨by have hX0 := (lambdaStaircaseStepX_mem_Icc hlam n p.1.1.1.2.1.2).1
          have hH := lambdaStepHeight_pos hlam n
          have hy0 := p.1.1.1.2.2.2.1
          have hmul : 0 ≤ lam * (lambdaStepHeight lam n * p.1.1.1.2.2.1) := by positivity
          dsimp only [φ]; linarith, p.2⟩
    have hnv : ∀ p : {q : {p : StaircaseRegPt // p.1.1 = n} // φ q ≤ lambdaStepWidth lam n},
        ¬ isStaircaseVertexPt (n, ⟨lambdaStaircaseStepXInv lam n (φ p.1),
          lambdaStaircaseStepXInv_mem_Icc hlam n (hmem p)⟩, p.1.1.1.2.2) := fun p ⟨hx, hy⟩ ↦ by
      dsimp only at hx hy
      have hW : lam * lambdaStepHeight lam n = lambdaStepWidth lam n :=
        (lambdaStepWidth_eq_mul_height hlam n).symm
      have hX := lambdaStaircaseStepX_mem_Icc hlam n p.1.1.1.2.1.2
      rcases hy with hy0 | hy1
      · have hφeq : φ p.1 = lambdaStaircaseStepX lam n p.1.1.1.2.1.1 := by
          simp only [φ, hy0, mul_zero, add_zero]
        rw [hφeq, lambdaStaircaseStepXInv_left_inv hlam n] at hx
        exact p.1.1.2 ⟨hx, Or.inl hy0⟩
      · have hφeq : φ p.1 = lambdaStaircaseStepX lam n p.1.1.1.2.1.1 + lambdaStepWidth lam n := by
          dsimp only [φ]; rw [hy1, mul_one, hW]
        have hX0 : lambdaStaircaseStepX lam n p.1.1.1.2.1.1 = 0 := by linarith [p.2, hX.1]
        have hx0 : p.1.1.1.2.1.1 = 0 := by
          have := congrArg (lambdaStaircaseStepXInv lam n) hX0
          rw [lambdaStaircaseStepXInv_left_inv hlam n] at this
          exact this.trans ((lambdaStaircaseStepXInv_eq_zero_iff hlam n).mpr rfl)
        exact p.1.1.2 ⟨Or.inl hx0, Or.inr hy1⟩
    have heq : (fun p : {q : {p : StaircaseRegPt // p.1.1 = n} // φ q ≤ lambdaStepWidth lam n} ↦
        staircaseRegMk (shearRaw hlam p.1.1)) = fun p ↦ staircaseRegMk
        ⟨(n, ⟨lambdaStaircaseStepXInv lam n (φ p.1),
          lambdaStaircaseStepXInv_mem_Icc hlam n (hmem p)⟩, p.1.1.1.2.2), hnv p⟩ := by
      funext p; refine congrArg staircaseRegMk (Subtype.ext (spt_ext p.1.2 ?_ rfl))
      change lambdaStaircaseStepXInv lam p.1.1.1.1 (shearXRaw lam p.1.1) = _
      rw [p.1.2]; congr 1; unfold shearXRaw; dsimp only; rw [p.1.2]
      split_ifs with h
      · rfl
      · exact absurd p.2 h
    change Continuous (fun p : {q : {p : StaircaseRegPt // p.1.1 = n} //
      φ q ≤ lambdaStepWidth lam n} ↦ staircaseRegMk (shearRaw hlam p.1.1))
    rw [heq]
    exact continuous_regPt_mk continuous_const
      ((continuous_lambdaStaircaseStepXInv hlam n).comp (hφ.comp continuous_subtype_val))
      (regPt_cont_y.comp (continuous_subtype_val.comp continuous_subtype_val)) _ _ _
  · rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ p : {q : {p : StaircaseRegPt // p.1.1 = n} // lambdaStepWidth lam n ≤ φ q},
        φ p.1 - lambdaStepWidth lam n ∈ Set.Icc 0 (lambdaStepWidth lam n) := fun p ↦ by
      have hW : lam * lambdaStepHeight lam n = lambdaStepWidth lam n :=
        (lambdaStepWidth_eq_mul_height hlam n).symm
      have hX := lambdaStaircaseStepX_mem_Icc hlam n p.1.1.1.2.1.2
      have hWpos := lambdaStepWidth_pos hlam n
      have hY : lam * (lambdaStepHeight lam n * p.1.1.1.2.2.1) =
          lambdaStepWidth lam n * p.1.1.1.2.2.1 := by rw [← mul_assoc, hW]
      exact ⟨by linarith [p.2], by dsimp only [φ]; rw [hY]; nlinarith [hX.2, p.1.1.1.2.2.2.2]⟩
    have hnv : ∀ p : {q : {p : StaircaseRegPt // p.1.1 = n} // lambdaStepWidth lam n ≤ φ q},
        ¬ isStaircaseVertexPt (n, ⟨lambdaStaircaseStepXInv lam n (φ p.1 - lambdaStepWidth lam n),
          lambdaStaircaseStepXInv_mem_Icc hlam n (hmem p)⟩, p.1.1.1.2.2) := fun p ⟨hx, hy⟩ ↦ by
      dsimp only at hx hy
      have hW : lam * lambdaStepHeight lam n = lambdaStepWidth lam n :=
        (lambdaStepWidth_eq_mul_height hlam n).symm
      have hX := lambdaStaircaseStepX_mem_Icc hlam n p.1.1.1.2.1.2
      rcases hy with hy0 | hy1
      · have hφeq : φ p.1 = lambdaStaircaseStepX lam n p.1.1.1.2.1.1 := by
          simp only [φ, hy0, mul_zero, add_zero]
        have hXW : lambdaStaircaseStepX lam n p.1.1.1.2.1.1 = lambdaStepWidth lam n := by
          linarith [p.2, hX.2]
        have hx2 : p.1.1.1.2.1.1 = 2 := by
          have := congrArg (lambdaStaircaseStepXInv lam n) hXW
          rw [lambdaStaircaseStepXInv_left_inv hlam n] at this
          exact this.trans ((lambdaStaircaseStepXInv_eq_two_iff hlam n).mpr rfl)
        exact p.1.1.2 ⟨Or.inr (Or.inr hx2), Or.inl hy0⟩
      · have hφeq : φ p.1 - lambdaStepWidth lam n = lambdaStaircaseStepX lam n p.1.1.1.2.1.1 := by
          dsimp only [φ]; rw [hy1, mul_one, hW]; ring
        rw [hφeq, lambdaStaircaseStepXInv_left_inv hlam n] at hx
        exact p.1.1.2 ⟨hx, Or.inr hy1⟩
    have heq : (fun p : {q : {p : StaircaseRegPt // p.1.1 = n} // lambdaStepWidth lam n ≤ φ q} ↦
        staircaseRegMk (shearRaw hlam p.1.1)) = fun p ↦ staircaseRegMk
        ⟨(n, ⟨lambdaStaircaseStepXInv lam n (φ p.1 - lambdaStepWidth lam n),
          lambdaStaircaseStepXInv_mem_Icc hlam n (hmem p)⟩, p.1.1.1.2.2), hnv p⟩ := by
      funext p
      by_cases hle : φ p.1 ≤ lambdaStepWidth lam n
      · have hEq : φ p.1 = lambdaStepWidth lam n := le_antisymm hle p.2
        symm; refine mk_rel_reg' (Or.inl ⟨p.1.2.symm, ?_, ?_, rfl⟩)
        · change lambdaStaircaseStepXInv lam n (φ p.1 - lambdaStepWidth lam n) = 0
          rw [hEq, sub_self, lambdaStaircaseStepXInv_eq_zero_iff hlam n]
        · change lambdaStaircaseStepXInv lam p.1.1.1.1 (shearXRaw lam p.1.1) = 2
          rw [p.1.2]; unfold shearXRaw; dsimp only; rw [p.1.2]
          split_ifs with h
          · change lambdaStaircaseStepXInv lam n (φ p.1) = 2
            rw [hEq, lambdaStaircaseStepXInv_eq_two_iff hlam n]
          · exact absurd hle h
      · refine congrArg staircaseRegMk (Subtype.ext (spt_ext p.1.2 ?_ rfl))
        change lambdaStaircaseStepXInv lam p.1.1.1.1 (shearXRaw lam p.1.1) = _
        rw [p.1.2]; congr 1; unfold shearXRaw; dsimp only; rw [p.1.2]
        split_ifs with h
        · exact absurd h hle
        · rfl
    change Continuous (fun p : {q : {p : StaircaseRegPt // p.1.1 = n} //
      lambdaStepWidth lam n ≤ φ q} ↦ staircaseRegMk (shearRaw hlam p.1.1))
    rw [heq]
    exact continuous_regPt_mk continuous_const
      ((continuous_lambdaStaircaseStepXInv hlam n).comp
        ((hφ.comp continuous_subtype_val).sub continuous_const))
      (regPt_cont_y.comp (continuous_subtype_val.comp continuous_subtype_val)) _ _ _

private lemma continuous_shearInvRaw_mk {lam : ℝ} (hlam : 2 ≤ lam) :
    Continuous (fun p : StaircaseRegPt ↦ staircaseRegMk (shearInvRaw hlam p)) := by
  refine continuous_on_step_fiber fun n ↦ ?_
  let ψ : {p : StaircaseRegPt // p.1.1 = n} → ℝ := fun p ↦
    lambdaStaircaseStepX lam n p.1.1.2.1.1 - lam * (lambdaStepHeight lam n * p.1.1.2.2.1)
  have hψ : Continuous ψ :=
    ((continuous_lambdaStaircaseStepX lam n).comp (regPt_cont_x.comp continuous_subtype_val)).sub
      (continuous_const.mul (continuous_const.mul (regPt_cont_y.comp continuous_subtype_val)))
  rw [← continuousOn_univ, show (Set.univ : Set {p : StaircaseRegPt // p.1.1 = n}) =
    {p | 0 ≤ ψ p} ∪ {p | ψ p ≤ 0} from by ext p; simp [le_total]]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le continuous_const hψ) (isClosed_le hψ continuous_const)
  · rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ p : {q : {p : StaircaseRegPt // p.1.1 = n} // 0 ≤ ψ q},
        ψ p.1 ∈ Set.Icc 0 (lambdaStepWidth lam n) := fun p ↦
      ⟨p.2, by have := (lambdaStaircaseStepX_mem_Icc hlam n p.1.1.1.2.1.2).2
               have hH := lambdaStepHeight_pos hlam n
               have hy0 := p.1.1.1.2.2.2.1
               have hmul : 0 ≤ lam * (lambdaStepHeight lam n * p.1.1.1.2.2.1) := by positivity
               dsimp only [ψ]; linarith⟩
    have hnv : ∀ p : {q : {p : StaircaseRegPt // p.1.1 = n} // 0 ≤ ψ q},
        ¬ isStaircaseVertexPt (n, ⟨lambdaStaircaseStepXInv lam n (ψ p.1),
          lambdaStaircaseStepXInv_mem_Icc hlam n (hmem p)⟩, p.1.1.1.2.2) := fun p ⟨hx, hy⟩ ↦ by
      dsimp only at hx hy
      have hW : lam * lambdaStepHeight lam n = lambdaStepWidth lam n :=
        (lambdaStepWidth_eq_mul_height hlam n).symm
      have hX := lambdaStaircaseStepX_mem_Icc hlam n p.1.1.1.2.1.2
      rcases hy with hy0 | hy1
      · have hψeq : ψ p.1 = lambdaStaircaseStepX lam n p.1.1.1.2.1.1 := by
          simp only [ψ, hy0, mul_zero, sub_zero]
        rw [hψeq, lambdaStaircaseStepXInv_left_inv hlam n] at hx
        exact p.1.1.2 ⟨hx, Or.inl hy0⟩
      · have hψeq : ψ p.1 = lambdaStaircaseStepX lam n p.1.1.1.2.1.1 - lambdaStepWidth lam n := by
          dsimp only [ψ]; rw [hy1, mul_one, hW]
        have hXW : lambdaStaircaseStepX lam n p.1.1.1.2.1.1 = lambdaStepWidth lam n := by
          linarith [p.2, hX.2]
        have hx2 : p.1.1.1.2.1.1 = 2 := by
          have := congrArg (lambdaStaircaseStepXInv lam n) hXW
          rw [lambdaStaircaseStepXInv_left_inv hlam n] at this
          exact this.trans ((lambdaStaircaseStepXInv_eq_two_iff hlam n).mpr rfl)
        exact p.1.1.2 ⟨Or.inr (Or.inr hx2), Or.inr hy1⟩
    have heq : (fun p : {q : {p : StaircaseRegPt // p.1.1 = n} // 0 ≤ ψ q} ↦
        staircaseRegMk (shearInvRaw hlam p.1.1)) = fun p ↦ staircaseRegMk
        ⟨(n, ⟨lambdaStaircaseStepXInv lam n (ψ p.1),
          lambdaStaircaseStepXInv_mem_Icc hlam n (hmem p)⟩, p.1.1.1.2.2), hnv p⟩ := by
      funext p; refine congrArg staircaseRegMk (Subtype.ext (spt_ext p.1.2 ?_ rfl))
      change lambdaStaircaseStepXInv lam p.1.1.1.1 (shearInvXRaw lam p.1.1) = _
      rw [p.1.2]; congr 1; unfold shearInvXRaw; dsimp only; rw [p.1.2]
      split_ifs with h
      · rfl
      · exact absurd p.2 h
    change Continuous (fun p : {q : {p : StaircaseRegPt // p.1.1 = n} // 0 ≤ ψ q} ↦
      staircaseRegMk (shearInvRaw hlam p.1.1))
    rw [heq]
    exact continuous_regPt_mk continuous_const
      ((continuous_lambdaStaircaseStepXInv hlam n).comp (hψ.comp continuous_subtype_val))
      (regPt_cont_y.comp (continuous_subtype_val.comp continuous_subtype_val)) _ _ _
  · rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ p : {q : {p : StaircaseRegPt // p.1.1 = n} // ψ q ≤ 0},
        ψ p.1 + lambdaStepWidth lam n ∈ Set.Icc 0 (lambdaStepWidth lam n) := fun p ↦ by
      have hW : lam * lambdaStepHeight lam n = lambdaStepWidth lam n :=
        (lambdaStepWidth_eq_mul_height hlam n).symm
      have hX := lambdaStaircaseStepX_mem_Icc hlam n p.1.1.1.2.1.2
      have hWpos := lambdaStepWidth_pos hlam n
      have hY : lam * (lambdaStepHeight lam n * p.1.1.1.2.2.1) =
          lambdaStepWidth lam n * p.1.1.1.2.2.1 := by rw [← mul_assoc, hW]
      exact ⟨by dsimp only [ψ]; rw [hY]; nlinarith [hX.1, p.1.1.1.2.2.2.2], by linarith [p.2]⟩
    have hnv : ∀ p : {q : {p : StaircaseRegPt // p.1.1 = n} // ψ q ≤ 0},
        ¬ isStaircaseVertexPt (n, ⟨lambdaStaircaseStepXInv lam n (ψ p.1 + lambdaStepWidth lam n),
          lambdaStaircaseStepXInv_mem_Icc hlam n (hmem p)⟩, p.1.1.1.2.2) := fun p ⟨hx, hy⟩ ↦ by
      dsimp only at hx hy
      have hW : lam * lambdaStepHeight lam n = lambdaStepWidth lam n :=
        (lambdaStepWidth_eq_mul_height hlam n).symm
      have hX := lambdaStaircaseStepX_mem_Icc hlam n p.1.1.1.2.1.2
      rcases hy with hy0 | hy1
      · have hψeq : ψ p.1 = lambdaStaircaseStepX lam n p.1.1.1.2.1.1 := by
          simp only [ψ, hy0, mul_zero, sub_zero]
        have hX0 : lambdaStaircaseStepX lam n p.1.1.1.2.1.1 = 0 := by linarith [p.2, hX.1]
        have hx0 : p.1.1.1.2.1.1 = 0 := by
          have := congrArg (lambdaStaircaseStepXInv lam n) hX0
          rw [lambdaStaircaseStepXInv_left_inv hlam n] at this
          exact this.trans ((lambdaStaircaseStepXInv_eq_zero_iff hlam n).mpr rfl)
        exact p.1.1.2 ⟨Or.inl hx0, Or.inl hy0⟩
      · have hψeq : ψ p.1 + lambdaStepWidth lam n = lambdaStaircaseStepX lam n p.1.1.1.2.1.1 := by
          dsimp only [ψ]; rw [hy1, mul_one, hW]; ring
        rw [hψeq, lambdaStaircaseStepXInv_left_inv hlam n] at hx
        exact p.1.1.2 ⟨hx, Or.inr hy1⟩
    have heq : (fun p : {q : {p : StaircaseRegPt // p.1.1 = n} // ψ q ≤ 0} ↦
        staircaseRegMk (shearInvRaw hlam p.1.1)) = fun p ↦ staircaseRegMk
        ⟨(n, ⟨lambdaStaircaseStepXInv lam n (ψ p.1 + lambdaStepWidth lam n),
          lambdaStaircaseStepXInv_mem_Icc hlam n (hmem p)⟩, p.1.1.1.2.2), hnv p⟩ := by
      funext p
      by_cases hge : 0 ≤ ψ p.1
      · have hEq : ψ p.1 = 0 := le_antisymm p.2 hge
        refine mk_rel_reg' (Or.inl ⟨p.1.2, ?_, ?_, rfl⟩)
        · change lambdaStaircaseStepXInv lam p.1.1.1.1 (shearInvXRaw lam p.1.1) = 0
          rw [p.1.2]; unfold shearInvXRaw; dsimp only; rw [p.1.2]
          split_ifs with h
          · change lambdaStaircaseStepXInv lam n (ψ p.1) = 0
            rw [hEq, lambdaStaircaseStepXInv_eq_zero_iff hlam n]
          · exact absurd hge h
        · change lambdaStaircaseStepXInv lam n (ψ p.1 + lambdaStepWidth lam n) = 2
          rw [hEq, zero_add, lambdaStaircaseStepXInv_eq_two_iff hlam n]
      · refine congrArg staircaseRegMk (Subtype.ext (spt_ext p.1.2 ?_ rfl))
        change lambdaStaircaseStepXInv lam p.1.1.1.1 (shearInvXRaw lam p.1.1) = _
        rw [p.1.2]; congr 1; unfold shearInvXRaw; dsimp only; rw [p.1.2]
        split_ifs with h
        · exact absurd h hge
        · rfl
    change Continuous (fun p : {q : {p : StaircaseRegPt // p.1.1 = n} // ψ q ≤ 0} ↦
      staircaseRegMk (shearInvRaw hlam p.1.1))
    rw [heq]
    exact continuous_regPt_mk continuous_const
      ((continuous_lambdaStaircaseStepXInv hlam n).comp
        ((hψ.comp continuous_subtype_val).add continuous_const))
      (regPt_cont_y.comp (continuous_subtype_val.comp continuous_subtype_val)) _ _ _

private lemma shearInv_shear {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt) :
    staircaseRegMk (shearInvRaw hlam (shearRaw hlam p)) = staircaseRegMk p := by
  have hX := lambdaStaircaseStepX_mem_Icc hlam p.1.1 p.1.2.1.2
  have hY : lam * (lambdaStepHeight lam p.1.1 * p.1.2.2.1) =
      lambdaStepWidth lam p.1.1 * p.1.2.2.1 := by
    rw [← mul_assoc, ← lambdaStepWidth_eq_mul_height hlam p.1.1]
  have hWpos := lambdaStepWidth_pos hlam p.1.1
  have hSX_eval : shearInvXRaw lam (shearRaw hlam p) =
      let d := shearXRaw lam p - lam * (lambdaStepHeight lam p.1.1 * p.1.2.2.1)
      if 0 ≤ d then d else d + lambdaStepWidth lam p.1.1 := by
    unfold shearInvXRaw; dsimp only [shearRaw]
    rw [lambdaStaircaseStepX_right_inv hlam p.1.1]
  have hcases : shearInvXRaw lam (shearRaw hlam p) = lambdaStaircaseStepX lam p.1.1 p.1.2.1.1 ∨
      (shearInvXRaw lam (shearRaw hlam p) = 0 ∧
        lambdaStaircaseStepX lam p.1.1 p.1.2.1.1 = lambdaStepWidth lam p.1.1) := by
    rw [hSX_eval]; dsimp only; unfold shearXRaw; dsimp only; rw [hY]
    split_ifs with h1 h2 h3
    · exact Or.inl (by ring)
    · linarith [hX.1]
    · exact Or.inr ⟨by linarith [hX.2], by linarith [hX.2]⟩
    · exact Or.inl (by ring)
  rcases hcases with heq | ⟨h0, hW⟩
  · refine congrArg staircaseRegMk (Subtype.ext (spt_ext rfl ?_ rfl))
    change lambdaStaircaseStepXInv lam p.1.1 (shearInvXRaw lam (shearRaw hlam p)) = p.1.2.1.1
    rw [heq, lambdaStaircaseStepXInv_left_inv hlam p.1.1]
  · refine mk_rel_reg' (Or.inl ⟨rfl, ?_, ?_, rfl⟩)
    · change lambdaStaircaseStepXInv lam p.1.1 (shearInvXRaw lam (shearRaw hlam p)) = 0
      rw [h0, lambdaStaircaseStepXInv_eq_zero_iff hlam p.1.1]
    · have := congrArg (lambdaStaircaseStepXInv lam p.1.1) hW
      rw [lambdaStaircaseStepXInv_left_inv hlam p.1.1] at this
      exact this.trans ((lambdaStaircaseStepXInv_eq_two_iff hlam p.1.1).mpr rfl)

private lemma shear_shearInv {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt) :
    staircaseRegMk (shearRaw hlam (shearInvRaw hlam p)) = staircaseRegMk p := by
  have hX := lambdaStaircaseStepX_mem_Icc hlam p.1.1 p.1.2.1.2
  have hY : lam * (lambdaStepHeight lam p.1.1 * p.1.2.2.1) =
      lambdaStepWidth lam p.1.1 * p.1.2.2.1 := by
    rw [← mul_assoc, ← lambdaStepWidth_eq_mul_height hlam p.1.1]
  have hWpos := lambdaStepWidth_pos hlam p.1.1
  have hSX_eval : shearXRaw lam (shearInvRaw hlam p) =
      let s := shearInvXRaw lam p + lam * (lambdaStepHeight lam p.1.1 * p.1.2.2.1)
      if s ≤ lambdaStepWidth lam p.1.1 then s else s - lambdaStepWidth lam p.1.1 := by
    unfold shearXRaw; dsimp only [shearInvRaw]
    rw [lambdaStaircaseStepX_right_inv hlam p.1.1]; rfl
  have hcases : shearXRaw lam (shearInvRaw hlam p) = lambdaStaircaseStepX lam p.1.1 p.1.2.1.1 ∨
      (shearXRaw lam (shearInvRaw hlam p) = lambdaStepWidth lam p.1.1 ∧
        lambdaStaircaseStepX lam p.1.1 p.1.2.1.1 = 0) := by
    rw [hSX_eval]; dsimp only; unfold shearInvXRaw; dsimp only; rw [hY]
    split_ifs with h1 h2 h3
    · exact Or.inl (by ring)
    · linarith [hX.2]
    · exact Or.inr ⟨by linarith [hX.1], by linarith [hX.1]⟩
    · exact Or.inl (by ring)
  rcases hcases with heq | ⟨hW, h0⟩
  · refine congrArg staircaseRegMk (Subtype.ext (spt_ext rfl ?_ rfl))
    change lambdaStaircaseStepXInv lam p.1.1 (shearXRaw lam (shearInvRaw hlam p)) = p.1.2.1.1
    rw [heq, lambdaStaircaseStepXInv_left_inv hlam p.1.1]
  · symm; refine mk_rel_reg' (Or.inl ⟨rfl, ?_, ?_, rfl⟩)
    · have := congrArg (lambdaStaircaseStepXInv lam p.1.1) h0
      rw [lambdaStaircaseStepXInv_left_inv hlam p.1.1] at this
      exact this.trans ((lambdaStaircaseStepXInv_eq_zero_iff hlam p.1.1).mpr rfl)
    · change lambdaStaircaseStepXInv lam p.1.1 (shearXRaw lam (shearInvRaw hlam p)) = 2
      rw [hW, lambdaStaircaseStepXInv_eq_two_iff hlam p.1.1]

/-- Horizontal parabolic shear homeomorphism on `InfiniteStaircaseRegular` with linear derivative
`mapGL ℝ (parabolicHoriz lam) = [[1, λ], [0, 1]]`. -/
def hooperShearHomeo (lam : ℝ) (hlam : 2 ≤ lam) :
    InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular :=
  liftRegHomeo (shearRaw hlam) (shearInvRaw hlam) (shearRaw_mk_eq hlam) (shearInvRaw_mk_eq hlam)
    (continuous_shearRaw_mk hlam) (continuous_shearInvRaw_mk hlam)
    (shearInv_shear hlam) (shear_shearInv hlam)

private lemma hooperShearHomeo_apply_mk {lam : ℝ} (hlam : 2 ≤ lam) (p : StaircaseRegPt) :
    hooperShearHomeo lam hlam (staircaseRegMk p) = staircaseRegMk (shearRaw hlam p) :=
  liftRegHomeo_apply_mk p

theorem hooperShearHomeo_fix_hSeam {lam : ℝ} (hlam : 2 ≤ lam) {q : InfiniteStaircaseRegular}
    (hq : q ∈ staircaseHSeam) : hooperShearHomeo lam hlam q = q := by
  obtain ⟨p, rfl, hy⟩ := hq
  rw [hooperShearHomeo_apply_mk, shearRaw_eq_self_of_y01 hlam p hy]

theorem isAffine_hooperShearHomeo {lam : ℝ} (hlam : 2 ≤ lam) :
    IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam (hooperShearHomeo lam hlam))
      (Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)) := by
  let A := Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)
  have hM : A.val = Matrix.of ![![1, lam], ![0, 1]] := by
    ext i j; change (parabolicHoriz lam).1 i j = _
    fin_cases i <;> fin_cases j <;> simp [parabolicHoriz]
  let Lshear : ℂ →ₗ[ℝ] ℝ := Complex.reLm + lam • Complex.imLm
  have hLshear_ne : ∃ u : ℂ, Lshear u ≠ 0 := ⟨1, by simp [Lshear]⟩
  have hre_xy : ∀ x y : ℝ, Complex.reLm ((x : ℂ) + (y : ℂ) * Complex.I) = x := fun x y ↦ by
    change ((x : ℂ) + (y : ℂ) * Complex.I).re = x; simp
  have him_xy : ∀ x y : ℝ, Complex.imLm ((x : ℂ) + (y : ℂ) * Complex.I) = y := fun x y ↦ by
    change ((x : ℂ) + (y : ℂ) * Complex.I).im = y; simp
  have hLval_xy : ∀ x y : ℝ, Lshear ((x : ℂ) + (y : ℂ) * Complex.I) = x + lam * y := fun x y ↦ by
    change Complex.reLm _ + lam * Complex.imLm _ = _; rw [hre_xy, him_xy]
  have hInt_good : ∀ (n : ℤ) (q : InfiniteStaircaseRegular),
      q ∈ (lambdaChartInt lam hlam n).source →
      Lshear (lambdaChartInt lam hlam n q) ≠ lambdaStepWidth lam n →
      ∃ v : Fin 2 → ℝ,
        hooperShearHomeo lam hlam q ∈ (lambdaChartInt lam hlam n).source ∧
        ((lambdaChartInt lam hlam n) ∘ hooperShearHomeo lam hlam ∘
          (lambdaChartInt lam hlam n).symm) =ᶠ[𝓝 (lambdaChartInt lam hlam n q)]
          fun z ↦ vecToComplex (A.val.mulVec (complexToVec z) + v) := by
    intro n q hq hne
    obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
    rw [mem_lambdaChartInt_source_iff] at hq
    have hW := lambdaStepWidth_eq_mul_height hlam n
    have hWpos := lambdaStepWidth_pos hlam n
    have hform : ∀ (z : ℂ), z ∈ (lambdaChartInt lam hlam n).target →
        Lshear z ≠ lambdaStepWidth lam n →
        hooperShearHomeo lam hlam ((lambdaChartInt lam hlam n).symm z) ∈
          (lambdaChartInt lam hlam n).source ∧
        lambdaChartInt lam hlam n (hooperShearHomeo lam hlam
          ((lambdaChartInt lam hlam n).symm z)) =
          if Lshear z < lambdaStepWidth lam n then
            vecToComplex (A.val.mulVec (complexToVec z) + ![0, 0])
          else vecToComplex (A.val.mulVec (complexToVec z) + ![-lambdaStepWidth lam n, 0]) := by
      intro z hz hzne
      have hsrc := (lambdaChartInt lam hlam n).map_target hz
      obtain ⟨p', hp'⟩ := staircaseRegMk_surjective ((lambdaChartInt lam hlam n).symm z)
      rw [← hp', mem_lambdaChartInt_source_iff] at hsrc
      have hz_eq : z = lambdaChartInt lam hlam n (staircaseRegMk p') := by
        rw [hp', (lambdaChartInt lam hlam n).right_inv hz]
      rw [lambdaChartInt_apply_mk hlam n hsrc.1 hsrc.2.1 hsrc.2.2] at hz_eq
      have hL' : Lshear z = lambdaStaircaseStepX lam n p'.1.2.1.1 +
          lam * (lambdaStepHeight lam n * p'.1.2.2.1) := by rw [hz_eq, hLval_xy]
      have hX' := lambdaStaircaseStepX_mem_Ioo hlam n hsrc.2.1
      have hY' : lam * (lambdaStepHeight lam n * p'.1.2.2.1) =
          lambdaStepWidth lam n * p'.1.2.2.1 := by rw [← mul_assoc, ← hW]
      have hSX_Ioo : shearXRaw lam p' ∈ Set.Ioo 0 (lambdaStepWidth lam n) := by
        unfold shearXRaw; dsimp only; rw [hsrc.1]
        split_ifs with hle
        · exact ⟨by nlinarith [hX'.1, hY', hsrc.2.2.1],
            lt_of_le_of_ne hle (by rwa [← hL'])⟩
        · exact ⟨by linarith, by rw [hY']; nlinarith [hX'.2, hsrc.2.2.2]⟩
      have hshe_src : hooperShearHomeo lam hlam (staircaseRegMk p') ∈
          (lambdaChartInt lam hlam n).source := by
        rw [hooperShearHomeo_apply_mk, mem_lambdaChartInt_source_iff]
        refine ⟨hsrc.1, ?_, hsrc.2.2⟩
        change lambdaStaircaseStepXInv lam p'.1.1 (shearXRaw lam p') ∈ Set.Ioo (0 : ℝ) 2
        rw [hsrc.1]; exact lambdaStaircaseStepXInv_mem_Ioo hlam n hSX_Ioo
      refine ⟨hp' ▸ hshe_src, ?_⟩
      rw [← hp', hooperShearHomeo_apply_mk]
      have hsrc_s := (mem_lambdaChartInt_source_iff hlam n (shearRaw hlam p')).mp
        (by rwa [← hooperShearHomeo_apply_mk])
      rw [lambdaChartInt_apply_mk hlam n hsrc_s.1 hsrc_s.2.1 hsrc_s.2.2]
      change (lambdaStaircaseStepX lam n (lambdaStaircaseStepXInv lam p'.1.1
        (shearXRaw lam p')) : ℂ) + ((lambdaStepHeight lam n * p'.1.2.2.1 : ℝ) : ℂ) * Complex.I = _
      rw [hsrc.1, lambdaStaircaseStepX_right_inv hlam n]
      unfold shearXRaw; dsimp only; rw [hsrc.1]
      split_ifs with h1 h2
      · apply Complex.ext <;> simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
          I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add, vecToComplex_apply,
          Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, complexToVec_apply, hz_eq] <;> ring
      · exact absurd (lt_of_le_of_ne h1 (by rwa [← hL'])) (by rwa [hL'] at h2)
      · linarith [hL']
      · apply Complex.ext <;> simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
          I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add, vecToComplex_apply,
          Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, complexToVec_apply, hz_eq] <;> ring
    have hopenL : IsOpen {z : ℂ | Lshear z < lambdaStepWidth lam n} :=
      isOpen_lt (LinearMap.continuous_of_finiteDimensional Lshear) continuous_const
    have hopenG : IsOpen {z : ℂ | lambdaStepWidth lam n < Lshear z} :=
      isOpen_lt continuous_const (LinearMap.continuous_of_finiteDimensional Lshear)
    have hmem_t : lambdaChartInt lam hlam n (staircaseRegMk p) ∈
        (lambdaChartInt lam hlam n).target :=
      (lambdaChartInt lam hlam n).map_source
        ((mem_lambdaChartInt_source_iff hlam n p).mpr hq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨![0, 0], ?_, Filter.eventually_of_mem
          (((lambdaChartInt lam hlam n).open_target.inter hopenL).mem_nhds ⟨hmem_t, hlt⟩)
          fun z hz ↦ ?_⟩
      · have := (hform _ hmem_t hne).1
        rwa [(lambdaChartInt lam hlam n).left_inv
          ((mem_lambdaChartInt_source_iff hlam n p).mpr hq)] at this
      · have hlt' : Lshear z < lambdaStepWidth lam n := hz.2
        have hfz := (hform z hz.1 (ne_of_lt hlt')).2
        simp only [hlt', ↓reduceIte] at hfz; exact hfz
    · refine ⟨![-lambdaStepWidth lam n, 0], ?_, Filter.eventually_of_mem
          (((lambdaChartInt lam hlam n).open_target.inter hopenG).mem_nhds ⟨hmem_t, hgt⟩)
          fun z hz ↦ ?_⟩
      · have := (hform _ hmem_t hne).1
        rwa [(lambdaChartInt lam hlam n).left_inv
          ((mem_lambdaChartInt_source_iff hlam n p).mpr hq)] at this
      · have hgt' : lambdaStepWidth lam n < Lshear z := hz.2
        have hfz := (hform z hz.1 (ne_of_gt hgt')).2
        simp only [not_lt.mpr hgt'.le, ↓reduceIte] at hfz; exact hfz
  refine isAffine_transportRegularHomeo hlam (hooperShearHomeo lam hlam) A fun i₁ i₂ q hq _ ↦ ?_
  obtain ⟨n, k⟩ := i₁
  fin_cases k
  · refine ⟨1, fun _ ↦ Lshear, fun _ ↦ lambdaStepWidth lam n, fun _ ↦ hLshear_ne,
      Filter.eventually_of_mem ((lambdaChartInt lam hlam n).open_target.mem_nhds
        ((lambdaChartInt lam hlam n).map_source hq)) fun w hw hnot ↦ ?_⟩
    have hsrc := (lambdaChartInt lam hlam n).map_target hw
    have hne : Lshear (lambdaChartInt lam hlam n ((lambdaChartInt lam hlam n).symm w)) ≠
        lambdaStepWidth lam n := by rw [(lambdaChartInt lam hlam n).right_inv hw]; exact hnot 0
    obtain ⟨v, hfv, hloc⟩ := hInt_good n _ hsrc hne
    exact ⟨(n, 0), (n, 0), v, hsrc, hfv, hloc⟩
  · refine ⟨3, ![Complex.reLm, Lshear, Lshear], ![0, lambdaStepWidth lam n, 0], fun j ↦ by
      fin_cases j; · exact ⟨1, by simp⟩
      · exact hLshear_ne
      · exact hLshear_ne,
      Filter.eventually_of_mem ((lambdaChartVert lam hlam n).open_target.mem_nhds
        ((lambdaChartVert lam hlam n).map_source hq)) fun w hw hnot ↦ ?_⟩
    have hsrc := (lambdaChartVert lam hlam n).map_target hw
    obtain ⟨p, hp⟩ := staircaseRegMk_surjective ((lambdaChartVert lam hlam n).symm w)
    rw [← hp, mem_lambdaChartVert_source_iff] at hsrc
    have hw_eq : w = lambdaChartVert lam hlam n (staircaseRegMk p) := by
      rw [hp, (lambdaChartVert lam hlam n).right_inv hw]
    rw [lambdaChartVert_apply_mk hlam n hsrc.1 hsrc.2.1 hsrc.2.2] at hw_eq
    have hx0 : p.1.2.1.1 ≠ 0 := fun h0 ↦ hnot 0 (by
      change Complex.reLm w = 0; rw [hw_eq, hre_xy, h0]
      simp only [zero_le_one, ↓reduceIte, mul_zero])
    have hx2 : p.1.2.1.1 ≠ 2 := fun h2 ↦ hnot 0 (by
      change Complex.reLm w = 0; rw [hw_eq, hre_xy, h2]
      simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, ↓reduceIte, sub_self, mul_zero])
    have hxIoo : p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 2 :=
      ⟨lt_of_le_of_ne p.1.2.1.2.1 hx0.symm, lt_of_le_of_ne p.1.2.1.2.2 hx2⟩
    have hInt_src : staircaseRegMk p ∈ (lambdaChartInt lam hlam n).source :=
      (mem_lambdaChartInt_source_iff hlam n p).mpr ⟨hsrc.1, hxIoo, hsrc.2.2⟩
    have hLne : Lshear (lambdaChartInt lam hlam n (staircaseRegMk p)) ≠ lambdaStepWidth lam n := by
      rw [lambdaChartInt_apply_mk hlam n hsrc.1 hxIoo hsrc.2.2, hLval_xy]
      rcases lt_or_gt_of_ne hsrc.2.1 with hlt | hgt
      · have hLw : Lshear w = lambdaStaircaseRoot lam ^ (2 * n) * p.1.2.1.1 +
            lam * (lambdaStepHeight lam n * p.1.2.2.1) := by
          rw [hw_eq, hLval_xy]; simp only [hlt.le, ↓reduceIte]
        intro heq; apply hnot 1; change Lshear w = lambdaStepWidth lam n; rw [hLw]
        rw [lambdaStaircaseStepX_eq] at heq; simp only [hlt.le, ↓reduceIte] at heq; exact heq
      · have hLw : Lshear w = lambdaStaircaseRoot lam ^ (2 * n - 2) * (p.1.2.1.1 - 2) +
            lam * (lambdaStepHeight lam n * p.1.2.2.1) := by
          rw [hw_eq, hLval_xy]; simp only [show ¬ p.1.2.1.1 ≤ 1 by linarith, ↓reduceIte]
        have hstep : lambdaStaircaseStepX lam n p.1.2.1.1 =
            lambdaStepWidth lam n + lambdaStaircaseRoot lam ^ (2 * n - 2) * (p.1.2.1.1 - 2) := by
          rw [lambdaStaircaseStepX_eq, lambdaStepWidth_eq]
          simp only [show ¬ p.1.2.1.1 ≤ 1 by linarith, ↓reduceIte]; ring
        intro heq; apply hnot 2; change Lshear w = 0; rw [hLw]; linarith
    obtain ⟨v, hfv, hloc⟩ := hInt_good n (staircaseRegMk p) hInt_src hLne
    exact ⟨(n, 0), (n, 0), v, hp ▸ hInt_src, hp ▸ hfv, hp ▸ hloc⟩
  · refine ⟨3, ![Complex.imLm, Lshear, Lshear],
      ![0, 0, lambdaStaircaseRoot lam ^ (2 * (n + 1) - 2)], fun j ↦ by
      fin_cases j; · exact ⟨Complex.I, by simp⟩
      · exact hLshear_ne
      · exact hLshear_ne,
      Filter.eventually_of_mem ((lambdaChartHorizL lam hlam n).open_target.mem_nhds
        ((lambdaChartHorizL lam hlam n).map_source hq)) fun w hw hnot ↦ ?_⟩
    have hsrc := (lambdaChartHorizL lam hlam n).map_target hw
    obtain ⟨p, hp⟩ := staircaseRegMk_surjective ((lambdaChartHorizL lam hlam n).symm w)
    rw [← hp, mem_lambdaChartHorizL_source_iff] at hsrc
    have hw_eq : w = lambdaChartHorizL lam hlam n (staircaseRegMk p) := by
      rw [hp, (lambdaChartHorizL lam hlam n).right_inv hw]
    rw [lambdaChartHorizL_apply_mk hlam n hsrc] at hw_eq
    rcases hsrc with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
    · have hy1 : p.1.2.2.1 ≠ 1 := fun h ↦ hnot 0 (by
        change Complex.imLm w = 0; rw [hw_eq]; simp only [h1, ↓reduceIte, him_xy, h, sub_self,
          mul_zero])
      have hyIoo : p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
      have hInt_src : staircaseRegMk p ∈ (lambdaChartInt lam hlam n).source :=
        (mem_lambdaChartInt_source_iff hlam n p).mpr ⟨h1, ⟨hx.1, hx.2.trans one_lt_two⟩, hyIoo⟩
      have hLne : Lshear (lambdaChartInt lam hlam n (staircaseRegMk p)) ≠
          lambdaStepWidth lam n := by
        rw [lambdaChartInt_apply_mk hlam n h1 ⟨hx.1, hx.2.trans one_lt_two⟩ hyIoo, hLval_xy]
        have hLw : Lshear w = lambdaStaircaseRoot lam ^ (2 * n) * p.1.2.1.1 +
            lam * (lambdaStepHeight lam n * (p.1.2.2.1 - 1)) := by
          rw [hw_eq]; simp only [h1, ↓reduceIte, hLval_xy]
        have hW := lambdaStepWidth_eq_mul_height hlam n
        intro heq; apply hnot 1; change Lshear w = 0; rw [hLw]
        rw [lambdaStaircaseStepX_eq] at heq; simp only [hx.2.le, ↓reduceIte] at heq; linarith
      obtain ⟨v, hfv, hloc⟩ := hInt_good n (staircaseRegMk p) hInt_src hLne
      exact ⟨(n, 0), (n, 0), v, hp ▸ hInt_src, hp ▸ hfv, hp ▸ hloc⟩
    · have hne1 : p.1.1 ≠ n := by omega
      have hy0 : p.1.2.2.1 ≠ 0 := fun h ↦ hnot 0 (by
        change Complex.imLm w = 0; rw [hw_eq]; simp only [hne1, ↓reduceIte, him_xy, h, mul_zero])
      have hyIoo : p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hy.1 hy0.symm, hy.2⟩
      have hInt_src : staircaseRegMk p ∈ (lambdaChartInt lam hlam (n + 1)).source :=
        (mem_lambdaChartInt_source_iff hlam (n + 1) p).mpr
          ⟨h1, ⟨zero_lt_one.trans hx.1, hx.2⟩, hyIoo⟩
      have hLne : Lshear (lambdaChartInt lam hlam (n + 1) (staircaseRegMk p)) ≠
          lambdaStepWidth lam (n + 1) := by
        rw [lambdaChartInt_apply_mk hlam (n + 1) h1 ⟨zero_lt_one.trans hx.1, hx.2⟩ hyIoo, hLval_xy]
        have hLw : Lshear w = lambdaStaircaseRoot lam ^ (2 * n) * (p.1.2.1.1 - 1) +
            lam * (lambdaStepHeight lam (n + 1) * p.1.2.2.1) := by
          rw [hw_eq]; simp only [hne1, ↓reduceIte, hLval_xy]
        have hexp : 2 * (n + 1) - 2 = 2 * n := by omega
        intro heq; apply hnot 2
        change Lshear w = lambdaStaircaseRoot lam ^ (2 * (n + 1) - 2); rw [hLw]
        rw [lambdaStaircaseStepX_eq, lambdaStepWidth_eq] at heq
        simp only [not_le.mpr hx.1, ↓reduceIte] at heq
        rw [hexp] at heq ⊢; linarith
      obtain ⟨v, hfv, hloc⟩ := hInt_good (n + 1) (staircaseRegMk p) hInt_src hLne
      exact ⟨(n + 1, 0), (n + 1, 0), v, hp ▸ hInt_src, hp ▸ hfv, hp ▸ hloc⟩
  · refine ⟨3, ![Complex.imLm, Lshear, Lshear],
      ![0, -(lambdaStaircaseRoot lam ^ (2 * n)), lambdaStepWidth lam (n - 1)], fun j ↦ by
      fin_cases j; · exact ⟨Complex.I, by simp⟩
      · exact hLshear_ne
      · exact hLshear_ne,
      Filter.eventually_of_mem ((lambdaChartHorizR lam hlam n).open_target.mem_nhds
        ((lambdaChartHorizR lam hlam n).map_source hq)) fun w hw hnot ↦ ?_⟩
    have hsrc := (lambdaChartHorizR lam hlam n).map_target hw
    obtain ⟨p, hp⟩ := staircaseRegMk_surjective ((lambdaChartHorizR lam hlam n).symm w)
    rw [← hp, mem_lambdaChartHorizR_source_iff] at hsrc
    have hw_eq : w = lambdaChartHorizR lam hlam n (staircaseRegMk p) := by
      rw [hp, (lambdaChartHorizR lam hlam n).right_inv hw]
    rw [lambdaChartHorizR_apply_mk hlam n hsrc] at hw_eq
    rcases hsrc with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
    · have hy1 : p.1.2.2.1 ≠ 1 := fun h ↦ hnot 0 (by
        change Complex.imLm w = 0; rw [hw_eq]; simp only [h1, ↓reduceIte, him_xy, h, sub_self,
          mul_zero])
      have hyIoo : p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
      have hInt_src : staircaseRegMk p ∈ (lambdaChartInt lam hlam n).source :=
        (mem_lambdaChartInt_source_iff hlam n p).mpr ⟨h1, ⟨zero_lt_one.trans hx.1, hx.2⟩, hyIoo⟩
      have hLne : Lshear (lambdaChartInt lam hlam n (staircaseRegMk p)) ≠
          lambdaStepWidth lam n := by
        rw [lambdaChartInt_apply_mk hlam n h1 ⟨zero_lt_one.trans hx.1, hx.2⟩ hyIoo, hLval_xy]
        have hLw : Lshear w = lambdaStaircaseRoot lam ^ (2 * n - 2) * (p.1.2.1.1 - 1) +
            lam * (lambdaStepHeight lam n * (p.1.2.2.1 - 1)) := by
          rw [hw_eq]; simp only [h1, ↓reduceIte, hLval_xy]
        have hW := lambdaStepWidth_eq_mul_height hlam n
        intro heq; apply hnot 1; change Lshear w = -(lambdaStaircaseRoot lam ^ (2 * n)); rw [hLw]
        rw [lambdaStaircaseStepX_eq] at heq
        simp only [not_le.mpr hx.1, ↓reduceIte] at heq; linarith
      obtain ⟨v, hfv, hloc⟩ := hInt_good n (staircaseRegMk p) hInt_src hLne
      exact ⟨(n, 0), (n, 0), v, hp ▸ hInt_src, hp ▸ hfv, hp ▸ hloc⟩
    · have hne1 : p.1.1 ≠ n := by omega
      have hy0 : p.1.2.2.1 ≠ 0 := fun h ↦ hnot 0 (by
        change Complex.imLm w = 0; rw [hw_eq]; simp only [hne1, ↓reduceIte, him_xy, h, mul_zero])
      have hyIoo : p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hy.1 hy0.symm, hy.2⟩
      have hInt_src : staircaseRegMk p ∈ (lambdaChartInt lam hlam (n - 1)).source :=
        (mem_lambdaChartInt_source_iff hlam (n - 1) p).mpr
          ⟨h1, ⟨hx.1, hx.2.trans one_lt_two⟩, hyIoo⟩
      have hLne : Lshear (lambdaChartInt lam hlam (n - 1) (staircaseRegMk p)) ≠
          lambdaStepWidth lam (n - 1) := by
        rw [lambdaChartInt_apply_mk hlam (n - 1) h1 ⟨hx.1, hx.2.trans one_lt_two⟩ hyIoo, hLval_xy]
        have hLw : Lshear w = lambdaStaircaseRoot lam ^ (2 * n - 2) * p.1.2.1.1 +
            lam * (lambdaStepHeight lam (n - 1) * p.1.2.2.1) := by
          rw [hw_eq]; simp only [hne1, ↓reduceIte, hLval_xy]
        have hexp : 2 * (n - 1) = 2 * n - 2 := by omega
        intro heq; apply hnot 2; change Lshear w = lambdaStepWidth lam (n - 1); rw [hLw]
        rw [lambdaStaircaseStepX_eq] at heq; simp only [hx.2.le, ↓reduceIte] at heq
        rw [hexp] at heq; exact heq
      obtain ⟨v, hfv, hloc⟩ := hInt_good (n - 1) (staircaseRegMk p) hInt_src hLne
      exact ⟨(n - 1, 0), (n - 1, 0), v, hp ▸ hInt_src, hp ▸ hfv, hp ▸ hloc⟩

/-! ### 9. Subgroup Inclusion `hooperStaircaseAffineGroup ⊆ oneFormPosAffineDerivSet` -/

/-- Every element of `hooperStaircaseAffineGroup lam hlam` is realized as the positive-determinant
affine derivative of a homeomorphism of `lambdaStaircaseSurface lam hlam`. -/
theorem hooperStaircaseAffineGroup_subset_oneFormPosAffineDerivSet {lam : ℝ} (hlam : 2 ≤ lam) :
    (hooperStaircaseAffineGroup lam hlam : Set (GL (Fin 2) ℝ)) ⊆
      oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form := by
  let S := lambdaStaircaseSurface lam hlam
  let H : Subgroup (GL (Fin 2) ℝ) :=
    { carrier := oneFormPosAffineDerivSet S.form
      one_mem' := one_mem_oneFormPosAffineDerivSet S
      mul_mem' := fun hA hB ↦ mul_mem_oneFormPosAffineDerivSet hA hB
      inv_mem' := fun hA ↦ inv_mem_oneFormPosAffineDerivSet hA }
  change (hooperStaircaseAffineGroup lam hlam : Set (GL (Fin 2) ℝ)) ⊆ (H : Set (GL (Fin 2) ℝ))
  rw [SetLike.coe_subset_coe, hooperStaircaseAffineGroup, Subgroup.closure_le]
  rintro A (rfl | rfl | rfl)
  · exact (mem_oneFormPosAffineDerivSet_iff S.form _).mpr
      ⟨by change 0 < (parabolicHoriz lam).1.det; rw [(parabolicHoriz lam).2]; exact zero_lt_one,
      transportRegularHomeo lam hlam (hooperShearHomeo lam hlam), isAffine_hooperShearHomeo hlam⟩
  · exact (mem_oneFormPosAffineDerivSet_iff S.form _).mpr
      ⟨by change 0 < (-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ).1.det
          rw [(-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ).2]; exact zero_lt_one,
      transportRegularHomeo lam hlam hooperNegOneHomeo, isAffine_hooperNegOneHomeo hlam⟩
  · refine (mem_oneFormPosAffineDerivSet_iff S.form _).mpr
      ⟨?_, transportRegularHomeo lam hlam hooperRotHomeo, isAffine_hooperRotHomeo hlam⟩
    have hr := lambdaStaircaseRoot_pos hlam
    have hdet : (hooperStaircaseRotGL lam hlam).val.det = lambdaStaircaseRoot lam ^ 2 := by
      have hJ : (Matrix.SpecialLinearGroup.mapGL ℝ
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseRotJ)).val.det = 1 := by
        change (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseRotJ).1.det = 1
        exact (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseRotJ).2
      rw [hooperStaircaseRotGL_eq, Units.val_mul, Matrix.det_mul, hJ, mul_one, coe_scalarGL2]
      simp [sq]
    rw [hdet]; positivity

end PaperLib.Dynamics
