/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.ODE.CompactExit

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Competitive Systems: South-East Orders and Kamke–Müller Comparison

Orders, vector-field predicates, and Kamke–Müller differential comparison theorems for planar
autonomous competitive ODEs $\dot{x}_1 = v_1(x_1, x_2)$, $\dot{x}_2 = v_2(x_1, x_2)$ on open
convex rectangles $I \times J \subseteq \mathbb{R}^2$:

1. **South-East competitive orders and predicates (`ODE.LeSE`, `ODE.LtSE`,
   `ODE.IsPlanarCompetitiveOn`, `ODE.IsPlanarStronglyCompetitiveOn`)**.
2. **Planar Kamke–Müller competitive comparison theorems**:
   `ODE.leSE_of_planarCompetitiveOn`,
   `ODE.ltSE_of_leSE_ne_of_planarStronglyCompetitiveOn`,
   `ODE.ltSE_of_planarStronglyCompetitiveOn`.

## Main declarations

* `ODE.LeSE`, `ODE.LtSE`, `ODE.IsPlanarCompetitiveOn`, `ODE.IsPlanarStronglyCompetitiveOn`.
* `ODE.leSE_of_planarCompetitiveOn`, `ODE.ltSE_of_leSE_ne_of_planarStronglyCompetitiveOn`,
  `ODE.ltSE_of_planarStronglyCompetitiveOn`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace ODE

/-! ### 1. South-East Competitive Order and Competitive Vector Fields -/

section OrderAndPreds

/-- South-East partial order on `ℝ × ℝ`: `LeSE p q` holds when `p.1 ≤ q.1` and `q.2 ≤ p.2`. -/
def LeSE (p q : ℝ × ℝ) : Prop := p.1 ≤ q.1 ∧ q.2 ≤ p.2

theorem leSE_def (p q : ℝ × ℝ) : LeSE p q = (p.1 ≤ q.1 ∧ q.2 ≤ p.2) := rfl

@[simp, grind =]
theorem leSE_iff {p q : ℝ × ℝ} : LeSE p q ↔ p.1 ≤ q.1 ∧ q.2 ≤ p.2 := Iff.rfl

/-- Reflexivity of `ODE.LeSE`. -/
theorem leSE_refl (p : ℝ × ℝ) : LeSE p p := ⟨le_rfl, le_rfl⟩

/-- Transitivity of `ODE.LeSE`. -/
theorem leSE_trans {p q r : ℝ × ℝ} (hpq : LeSE p q) (hqr : LeSE q r) : LeSE p r :=
  ⟨hpq.1.trans hqr.1, hqr.2.trans hpq.2⟩

/-- Antisymmetry of `ODE.LeSE`. -/
theorem leSE_antisymm {p q : ℝ × ℝ} (hpq : LeSE p q) (hqp : LeSE q p) : p = q :=
  Prod.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hqp.2 hpq.2)

/-- Strict South-East order on `ℝ × ℝ`: `LtSE p q` holds when `p.1 < q.1` and `q.2 < p.2`. -/
def LtSE (p q : ℝ × ℝ) : Prop := p.1 < q.1 ∧ q.2 < p.2

theorem ltSE_def (p q : ℝ × ℝ) : LtSE p q = (p.1 < q.1 ∧ q.2 < p.2) := rfl

@[simp, grind =]
theorem ltSE_iff {p q : ℝ × ℝ} : LtSE p q ↔ p.1 < q.1 ∧ q.2 < p.2 := Iff.rfl

/-- Strict South-East order `ODE.LtSE` implies nonstrict `ODE.LeSE`. -/
theorem LtSE.leSE {p q : ℝ × ℝ} (h : LtSE p q) : LeSE p q := ⟨h.1.le, h.2.le⟩

/-- Two `ODE.LtSE`-ordered points are distinct. -/
theorem LtSE.ne {p q : ℝ × ℝ} (h : LtSE p q) : p ≠ q := fun heq ↦ by
  rw [heq] at h; exact lt_irrefl q.1 h.1

/-- Irreflexivity of `ODE.LtSE`. -/
theorem ltSE_irrefl (p : ℝ × ℝ) : ¬ LtSE p p := fun h ↦ lt_irrefl p.1 h.1

/-- Mixed transitivity `LtSE p q → LeSE q r → LtSE p r`. -/
theorem ltSE_of_ltSE_of_leSE {p q r : ℝ × ℝ} (hpq : LtSE p q) (hqr : LeSE q r) : LtSE p r :=
  ⟨lt_of_lt_of_le hpq.1 hqr.1, lt_of_le_of_lt hqr.2 hpq.2⟩

/-- Mixed transitivity `LeSE p q → LtSE q r → LtSE p r`. -/
theorem ltSE_of_leSE_of_ltSE {p q r : ℝ × ℝ} (hpq : LeSE p q) (hqr : LtSE q r) : LtSE p r :=
  ⟨lt_of_le_of_lt hpq.1 hqr.1, lt_of_lt_of_le hqr.2 hpq.2⟩

/-- A planar vector field `v : ℝ × ℝ → ℝ × ℝ` is **competitive** on `U` if `∂₂ v₁ ≤ 0` and
`∂₁ v₂ ≤ 0` throughout `U`. -/
def IsPlanarCompetitiveOn (v : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, partialSnd (fun q ↦ (v q).1) p ≤ 0 ∧ partialFst (fun q ↦ (v q).2) p ≤ 0

theorem isPlanarCompetitiveOn_def (v : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    IsPlanarCompetitiveOn v U =
      (∀ p ∈ U, partialSnd (fun q ↦ (v q).1) p ≤ 0 ∧ partialFst (fun q ↦ (v q).2) p ≤ 0) := rfl

@[simp, grind =]
theorem isPlanarCompetitiveOn_iff {v : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} :
    IsPlanarCompetitiveOn v U ↔
      ∀ p ∈ U, partialSnd (fun q ↦ (v q).1) p ≤ 0 ∧ partialFst (fun q ↦ (v q).2) p ≤ 0 :=
  Iff.rfl

/-- A planar vector field `v : ℝ × ℝ → ℝ × ℝ` is **strongly competitive** on `U` if `∂₂ v₁ < 0`
and `∂₁ v₂ < 0` throughout `U`. -/
def IsPlanarStronglyCompetitiveOn (v : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, partialSnd (fun q ↦ (v q).1) p < 0 ∧ partialFst (fun q ↦ (v q).2) p < 0

theorem isPlanarStronglyCompetitiveOn_def (v : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    IsPlanarStronglyCompetitiveOn v U =
      (∀ p ∈ U, partialSnd (fun q ↦ (v q).1) p < 0 ∧ partialFst (fun q ↦ (v q).2) p < 0) := rfl

@[simp, grind =]
theorem isPlanarStronglyCompetitiveOn_iff {v : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} :
    IsPlanarStronglyCompetitiveOn v U ↔
      ∀ p ∈ U, partialSnd (fun q ↦ (v q).1) p < 0 ∧ partialFst (fun q ↦ (v q).2) p < 0 :=
  Iff.rfl

/-- Every strongly competitive planar vector field on `U` is competitive on `U`. -/
theorem IsPlanarStronglyCompetitiveOn.isPlanarCompetitiveOn {v : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hv : IsPlanarStronglyCompetitiveOn v U) : IsPlanarCompetitiveOn v U := fun p hp ↦
  ⟨(hv p hp).1.le, (hv p hp).2.le⟩

end OrderAndPreds

/-! ### 2. Kamke–Müller Competitive Comparison Theorems on Rectangles -/

section KamkeComparison

private lemma hasDerivWithinAt_fst_comp {x : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {S : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v S t) : HasDerivWithinAt (fun s ↦ (x s).1) v.1 S t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hx

private lemma hasDerivWithinAt_snd_comp {x : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {S : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v S t) : HasDerivWithinAt (fun s ↦ (x s).2) v.2 S t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hx

private lemma contDiffOn_fst_comp {v : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hv : ContDiffOn ℝ 1 v U) : ContDiffOn ℝ 1 (fun q ↦ (v q).1) U :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp_contDiffOn hv

private lemma contDiffOn_snd_comp {v : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hv : ContDiffOn ℝ 1 v U) : ContDiffOn ℝ 1 (fun q ↦ (v q).2) U :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn hv

private lemma antitoneOn_snd_of_competitive {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hJc : Convex ℝ J) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v (I ×ˢ J))
    (hcomp : IsPlanarCompetitiveOn v (I ×ˢ J)) {x y₁ y₂ : ℝ} (hx : x ∈ I)
    (hy₁ : y₁ ∈ J) (hy₂ : y₂ ∈ J) (hle : y₁ ≤ y₂) :
    (v (x, y₂)).1 ≤ (v (x, y₁)).1 := by
  have hv₁ := contDiffOn_fst_comp hv
  refine antitoneOn_of_deriv_nonpos hJc (hv₁.continuousOn.comp (continuousOn_const.prodMk
    continuousOn_id) fun y hy ↦ ⟨hx, hy⟩) (fun y hy ↦ ?_) (fun y hy ↦ ?_) hy₁ hy₂ hle
  · have hmem : ((x, y) : ℝ × ℝ) ∈ I ×ˢ J := ⟨hx, hJ.interior_eq ▸ hy⟩
    exact (hv₁.differentiableAt_snd (hI.prod hJ) le_rfl hmem).differentiableWithinAt
  · have hmem : ((x, y) : ℝ × ℝ) ∈ I ×ˢ J := ⟨hx, hJ.interior_eq ▸ hy⟩
    change deriv (fun s ↦ (v (x, s)).1) y ≤ 0
    simpa only [partialSnd_def] using (hcomp (x, y) hmem).1

private lemma antitoneOn_fst_of_competitive {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v (I ×ˢ J))
    (hcomp : IsPlanarCompetitiveOn v (I ×ˢ J)) {x₁ x₂ y : ℝ} (hx₁ : x₁ ∈ I)
    (hx₂ : x₂ ∈ I) (hy : y ∈ J) (hle : x₁ ≤ x₂) :
    (v (x₂, y)).2 ≤ (v (x₁, y)).2 := by
  have hv₂ := contDiffOn_snd_comp hv
  refine antitoneOn_of_deriv_nonpos hIc (hv₂.continuousOn.comp (continuousOn_id.prodMk
    continuousOn_const) fun x hx ↦ ⟨hx, hy⟩) (fun x hx ↦ ?_) (fun x hx ↦ ?_) hx₁ hx₂ hle
  · have hmem : ((x, y) : ℝ × ℝ) ∈ I ×ˢ J := ⟨hI.interior_eq ▸ hx, hy⟩
    exact (hv₂.differentiableAt_fst (hI.prod hJ) le_rfl hmem).differentiableWithinAt
  · have hmem : ((x, y) : ℝ × ℝ) ∈ I ×ˢ J := ⟨hI.interior_eq ▸ hx, hy⟩
    change deriv (fun s ↦ (v (s, y)).2) x ≤ 0
    simpa only [partialFst_def] using (hcomp (x, y) hmem).2

private lemma strictAntiOn_snd_of_stronglyCompetitive {I J : Set ℝ} (hJ : IsOpen J)
    (hJc : Convex ℝ J) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v (I ×ˢ J))
    (hcomp : IsPlanarStronglyCompetitiveOn v (I ×ˢ J)) {x y₁ y₂ : ℝ} (hx : x ∈ I)
    (hy₁ : y₁ ∈ J) (hy₂ : y₂ ∈ J) (hlt : y₁ < y₂) :
    (v (x, y₂)).1 < (v (x, y₁)).1 := by
  have hv₁ := contDiffOn_fst_comp hv
  refine strictAntiOn_of_deriv_neg hJc (hv₁.continuousOn.comp (continuousOn_const.prodMk
    continuousOn_id) fun y hy ↦ ⟨hx, hy⟩) (fun y hy ↦ ?_) hy₁ hy₂ hlt
  have hmem : ((x, y) : ℝ × ℝ) ∈ I ×ˢ J := ⟨hx, hJ.interior_eq ▸ hy⟩
  change deriv (fun s ↦ (v (x, s)).1) y < 0
  simpa only [partialSnd_def] using (hcomp (x, y) hmem).1

private lemma strictAntiOn_fst_of_stronglyCompetitive {I J : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v (I ×ˢ J))
    (hcomp : IsPlanarStronglyCompetitiveOn v (I ×ˢ J)) {x₁ x₂ y : ℝ} (hx₁ : x₁ ∈ I)
    (hx₂ : x₂ ∈ I) (hy : y ∈ J) (hlt : x₁ < x₂) :
    (v (x₂, y)).2 < (v (x₁, y)).2 := by
  have hv₂ := contDiffOn_snd_comp hv
  refine strictAntiOn_of_deriv_neg hIc (hv₂.continuousOn.comp (continuousOn_id.prodMk
    continuousOn_const) fun x hx ↦ ⟨hx, hy⟩) (fun x hx ↦ ?_) hx₁ hx₂ hlt
  have hmem : ((x, y) : ℝ × ℝ) ∈ I ×ˢ J := ⟨hI.interior_eq ▸ hx, hy⟩
  change deriv (fun s ↦ (v (s, y)).2) x < 0
  simpa only [partialFst_def] using (hcomp (x, y) hmem).2

private lemma exists_hull_closed_box {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v (I ×ˢ J))
    {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → ℝ × ℝ} (hx_cont : ContinuousOn x (Icc 0 T))
    (hy_cont : ContinuousOn y (Icc 0 T)) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ I ×ˢ J)
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ I ×ˢ J) :
    ∃ a₁ b₁ a₂ b₂ L : ℝ, 0 ≤ L ∧ Icc a₁ b₁ ×ˢ Icc a₂ b₂ ⊆ I ×ˢ J ∧
      (∀ t ∈ Icc 0 T, x t ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ ∧ y t ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂) ∧
      ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
        ‖v p - v q‖ ≤ L * ‖p - q‖ := by
  let S : Set (ℝ × ℝ) := (x '' Icc 0 T) ∪ (y '' Icc 0 T)
  have hS_comp : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hx_cont).union
      (isCompact_Icc.image_of_continuousOn hy_cont)
  have hS_ne : S.Nonempty := ⟨x 0, Or.inl ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
  let a₁ : ℝ := sInf (Prod.fst '' S)
  let b₁ : ℝ := sSup (Prod.fst '' S)
  let a₂ : ℝ := sInf (Prod.snd '' S)
  let b₂ : ℝ := sSup (Prod.snd '' S)
  have hS₁ : IsCompact (Prod.fst '' S) := hS_comp.image continuous_fst
  have hS₂ : IsCompact (Prod.snd '' S) := hS_comp.image continuous_snd
  have hS₁_ne : (Prod.fst '' S).Nonempty := hS_ne.image _
  have hS₂_ne : (Prod.snd '' S).Nonempty := hS_ne.image _
  have ha₁ : a₁ ∈ Prod.fst '' S := hS₁.isClosed.csInf_mem hS₁_ne hS₁.bddBelow
  have hb₁ : b₁ ∈ Prod.fst '' S := hS₁.isClosed.csSup_mem hS₁_ne hS₁.bddAbove
  have ha₂ : a₂ ∈ Prod.snd '' S := hS₂.isClosed.csInf_mem hS₂_ne hS₂.bddBelow
  have hb₂ : b₂ ∈ Prod.snd '' S := hS₂.isClosed.csSup_mem hS₂_ne hS₂.bddAbove
  have hS_sub : S ⊆ I ×ˢ J := union_subset
    (by rintro _ ⟨t, ht, rfl⟩; exact hx_mem t ht)
    (by rintro _ ⟨t, ht, rfl⟩; exact hy_mem t ht)
  have ha₁I : a₁ ∈ I := by rcases ha₁ with ⟨p, hp, hpeq⟩; rw [← hpeq]; exact (hS_sub hp).1
  have hb₁I : b₁ ∈ I := by rcases hb₁ with ⟨p, hp, hpeq⟩; rw [← hpeq]; exact (hS_sub hp).1
  have ha₂J : a₂ ∈ J := by rcases ha₂ with ⟨p, hp, hpeq⟩; rw [← hpeq]; exact (hS_sub hp).2
  have hb₂J : b₂ ∈ J := by rcases hb₂ with ⟨p, hp, hpeq⟩; rw [← hpeq]; exact (hS_sub hp).2
  let K : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ I ×ˢ J := fun p hp ↦
    ⟨hIc.ordConnected.out ha₁I hb₁I hp.1, hJc.ordConnected.out ha₂J hb₂J hp.2⟩
  have hK_conv : Convex ℝ K := (convex_Icc a₁ b₁).prod (convex_Icc a₂ b₂)
  have hS_K : S ⊆ K := fun p hp ↦
    ⟨⟨csInf_le hS₁.bddBelow ⟨p, hp, rfl⟩, le_csSup hS₁.bddAbove ⟨p, hp, rfl⟩⟩,
     ⟨csInf_le hS₂.bddBelow ⟨p, hp, rfl⟩, le_csSup hS₂.bddAbove ⟨p, hp, rfl⟩⟩⟩
  have hfderiv_cont : ContinuousOn (fderiv ℝ v) K :=
    (hv.continuousOn_fderiv_of_isOpen (hI.prod hJ) le_rfl).mono hK_sub
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hfderiv_cont
  let L : ℝ := max M₀ 0
  refine ⟨a₁, b₁, a₂, b₂, L, le_max_right _ _, hK_sub,
    fun t ht ↦ ⟨hS_K (Or.inl ⟨t, ht, rfl⟩), hS_K (Or.inr ⟨t, ht, rfl⟩)⟩, fun p hp q hq ↦ ?_⟩
  rw [norm_sub_rev (v p), norm_sub_rev p]
  exact hK_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ ((hv.contDiffAt ((hI.prod hJ).mem_nhds (hK_sub hz))).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)) hp hq

/-- **Kamke–Müller nonstrict competitive comparison on open rectangles**:
if `v` is `C¹` and competitive (`∂₂ v₁ ≤ 0` and `∂₁ v₂ ≤ 0`) on an open convex rectangle
`I ×ˢ J`, and `x, y : ℝ → ℝ × ℝ` are trajectories on `[0, T]` (`0 ≤ T`) in `I ×ˢ J` with
`LeSE (x 0) (y 0)`, then `LeSE (x t) (y t)` for all `t ∈ [0, T]`. -/
theorem leSE_of_planarCompetitiveOn {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v (I ×ˢ J))
    (hcomp : IsPlanarCompetitiveOn v (I ×ˢ J)) {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → ℝ × ℝ}
    (hx : ∀ t ∈ Icc 0 T, x t ∈ I ×ˢ J ∧ HasDerivWithinAt x (v (x t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, y t ∈ I ×ˢ J ∧ HasDerivWithinAt y (v (y t)) (Icc 0 T) t)
    (hinit : LeSE (x 0) (y 0)) :
    ∀ t ∈ Icc 0 T, LeSE (x t) (y t) := by
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hx t ht).2.continuousWithinAt
  have hy_cont : ContinuousOn y (Icc 0 T) := fun t ht ↦ (hy t ht).2.continuousWithinAt
  obtain ⟨a₁, b₁, a₂, b₂, L, hL, hK_sub, hxyK, hLip⟩ :=
    exists_hull_closed_box hI hIc hJ hJc hv hT hx_cont hy_cont
      (fun t ht ↦ (hx t ht).1) (fun t ht ↦ (hy t ht).1)
  let K : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  have h_eps : ∀ ε > (0 : ℝ), ∀ t ∈ Icc 0 T,
      (x t).1 ≤ (y t).1 + ε * Real.exp ((2 * L + 1) * t) ∧
      (y t).2 ≤ (x t).2 + ε * Real.exp ((2 * L + 1) * t) := by
    intro ε hε
    let R : ℝ → ℝ := fun t ↦ ε * Real.exp ((2 * L + 1) * t)
    let w₁ : ℝ → ℝ := fun t ↦ (y t).1 - (x t).1 + R t
    let w₂ : ℝ → ℝ := fun t ↦ (x t).2 - (y t).2 + R t
    have hR_deriv : ∀ t : ℝ, HasDerivAt R ((2 * L + 1) * R t) t := fun t ↦ by
      have hd := ((hasDerivAt_id' t).const_mul (2 * L + 1)).exp.const_mul ε
      exact hd.congr_deriv (by simp [R]; ring)
    have hR_pos : ∀ t : ℝ, 0 < R t := fun t ↦ mul_pos hε (Real.exp_pos _)
    have hR_cont : Continuous R :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hw₁_cont : ContinuousOn w₁ (Icc 0 T) :=
      ((continuous_fst.comp_continuousOn hy_cont).sub
        (continuous_fst.comp_continuousOn hx_cont)).add hR_cont.continuousOn
    have hw₂_cont : ContinuousOn w₂ (Icc 0 T) :=
      ((continuous_snd.comp_continuousOn hx_cont).sub
        (continuous_snd.comp_continuousOn hy_cont)).add hR_cont.continuousOn
    have hw_pos : ∀ t ∈ Icc 0 T, 0 < w₁ t ∧ 0 < w₂ t := by
      by_contra hnot
      push Not at hnot
      let B : Set ℝ := {t ∈ Icc 0 T | w₁ t ≤ 0} ∪ {t ∈ Icc 0 T | w₂ t ≤ 0}
      have hB_ne : B.Nonempty := by
        rcases hnot with ⟨t, ht, hbad⟩
        by_cases hw1 : w₁ t ≤ 0
        · exact ⟨t, Or.inl ⟨ht, hw1⟩⟩
        · exact ⟨t, Or.inr ⟨ht, hbad (not_le.mp hw1)⟩⟩
      have hB_closed : IsClosed B :=
        (hw₁_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
          (hw₂_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      let τ : ℝ := sInf B
      have hτ_mem : τ ∈ B :=
        hB_closed.csInf_mem hB_ne ⟨0, by rintro t (h | h); exacts [h.1.1, h.1.1]⟩
      have hτIcc : τ ∈ Icc 0 T := hτ_mem.elim (fun h ↦ h.1) (fun h ↦ h.1)
      have hτ_pos : 0 < τ := by
        refine lt_of_le_of_ne hτIcc.1 (fun h0 ↦ ?_)
        have hw10 : 0 < w₁ 0 := by simp [w₁, R]; linarith [hinit.1]
        have hw20 : 0 < w₂ 0 := by simp [w₂, R]; linarith [hinit.2]
        rw [← h0] at hτ_mem
        rcases hτ_mem with h | h <;> linarith [h.2]
      have hbefore : ∀ s ∈ Ico 0 τ, 0 < w₁ s ∧ 0 < w₂ s := fun s hs ↦ by
        by_contra hnot_s
        have hsIcc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hτIcc.2⟩
        have hsB : s ∈ B := by
          by_cases h1 : w₁ s ≤ 0
          · exact Or.inl ⟨hsIcc, h1⟩
          · refine Or.inr ⟨hsIcc, ?_⟩; push Not at hnot_s; exact hnot_s (not_le.mp h1)
        exact absurd (csInf_le ⟨0, by rintro t (h | h); exacts [h.1.1, h.1.1]⟩ hsB)
          (not_le_of_gt hs.2)
      have hmin_ge : 0 ≤ w₁ τ ∧ 0 ≤ w₂ τ := by
        have hsubI : Ioo 0 τ ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hτIcc.2⟩
        have hne : (𝓝[Ioo 0 τ] τ).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hτ_pos]; infer_instance
        refine ⟨?_, ?_⟩
        · exact ge_of_tendsto ((hw₁_cont τ hτIcc).mono_left (nhdsWithin_mono τ hsubI))
            (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioo 0 τ) ↦
              (hbefore s ⟨hs.1.le, hs.2⟩).1.le)
        · exact ge_of_tendsto ((hw₂_cont τ hτIcc).mono_left (nhdsWithin_mono τ hsubI))
            (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioo 0 τ) ↦
              (hbefore s ⟨hs.1.le, hs.2⟩).2.le)
      have hxK : x τ ∈ K := (hxyK τ hτIcc).1
      have hyK : y τ ∈ K := (hxyK τ hτIcc).2
      have hmxK : ((x τ).1, (y τ).2) ∈ K := ⟨hxK.1, hyK.2⟩
      have hlt_slope_nonpos : ∀ (f : ℝ → ℝ) (d : ℝ), HasDerivWithinAt f d (Icc 0 τ) τ →
          f τ = 0 → (∀ s ∈ Ico 0 τ, 0 < f s) → d ≤ 0 := by
        intro f d hfd hf0 hfpos
        have hmn : ∀ᶠ s in 𝓝[<] τ, s ∈ Icc 0 τ ∧ s ≠ τ :=
          mem_of_superset (Ioo_mem_nhdsLT hτ_pos) fun s hs ↦ ⟨⟨hs.1.le, hs.2.le⟩, hs.2.ne⟩
        have hslope : Tendsto (slope f τ) (𝓝[<] τ) (𝓝 d) :=
          (hasDerivWithinAt_iff_tendsto_slope.mp hfd).mono_left (nhdsWithin_le_iff.mpr hmn)
        refine le_of_tendsto hslope ?_
        filter_upwards [Ioo_mem_nhdsLT hτ_pos] with s hs
        rw [slope_def_field, hf0, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hfpos s ⟨hs.1.le, hs.2⟩).le
          (sub_nonpos.mpr hs.2.le)
      rcases hτ_mem with ⟨_, hw1_le⟩ | ⟨_, hw2_le⟩
      · have hw1_eq : w₁ τ = 0 := le_antisymm hw1_le hmin_ge.1
        have hw1_deriv : HasDerivWithinAt w₁ ((v (y τ)).1 - (v (x τ)).1 + (2 * L + 1) * R τ)
            (Icc 0 τ) τ :=
          (((hasDerivWithinAt_fst_comp (hy τ hτIcc).2).mono (Icc_subset_Icc_right hτIcc.2)).sub
            ((hasDerivWithinAt_fst_comp (hx τ hτIcc).2).mono (Icc_subset_Icc_right hτIcc.2))).add
            (hR_deriv τ).hasDerivWithinAt
        have hd_nonpos := hlt_slope_nonpos w₁ _ hw1_deriv hw1_eq fun s hs ↦ (hbefore s hs).1
        have hx1_eq : (y τ).1 - (x τ).1 = -R τ := by dsimp [w₁] at hw1_eq; linarith
        have hlip1 : |(v (y τ)).1 - (v ((x τ).1, (y τ).2)).1| ≤ L * R τ := by
          have hnorm := (norm_fst_le (v (y τ) - v ((x τ).1, (y τ).2))).trans
            (hLip (y τ) hyK ((x τ).1, (y τ).2) hmxK)
          have hdx : ‖y τ - ((x τ).1, (y τ).2)‖ = R τ := by
            change max |(y τ).1 - (x τ).1| |(y τ).2 - (y τ).2| = R τ
            rw [sub_self, abs_zero, hx1_eq, abs_neg, abs_of_pos (hR_pos τ),
              max_eq_left (hR_pos τ).le]
          simpa [Real.norm_eq_abs, hdx] using hnorm
        have hcomp1 : -L * R τ ≤ (v ((x τ).1, (y τ).2)).1 - (v (x τ)).1 := by
          by_cases hle2 : (y τ).2 ≤ (x τ).2
          · have hmono := antitoneOn_snd_of_competitive hI hJ hJc hv hcomp
              (hK_sub hxK).1 (hK_sub hyK).2 (hK_sub hxK).2 hle2
            linarith [mul_nonneg hL (hR_pos τ).le]
          · have hlt2 : (x τ).2 < (y τ).2 := not_le.mp hle2
            have hy2_bound : (y τ).2 - (x τ).2 ≤ R τ := by
              dsimp [w₂] at hmin_ge; linarith [hmin_ge.2]
            have hnorm := (norm_fst_le (v ((x τ).1, (y τ).2) - v (x τ))).trans
              (hLip ((x τ).1, (y τ).2) hmxK (x τ) hxK)
            have hdy : ‖((x τ).1, (y τ).2) - x τ‖ ≤ R τ := by
              change max |(x τ).1 - (x τ).1| |(y τ).2 - (x τ).2| ≤ R τ
              rw [sub_self, abs_zero, abs_of_pos (sub_pos.mpr hlt2)]
              exact max_le (hR_pos τ).le hy2_bound
            have hle_abs : |(v ((x τ).1, (y τ).2)).1 - (v (x τ)).1| ≤ L * R τ :=
              hnorm.trans (mul_le_mul_of_nonneg_left hdy hL)
            linarith [(abs_le.mp hle_abs).1]
        have hstep1 : -L * R τ ≤ (v (y τ)).1 - (v ((x τ).1, (y τ).2)).1 := by
          linarith [(abs_le.mp hlip1).1]
        linarith [hR_pos τ]
      · have hw2_eq : w₂ τ = 0 := le_antisymm hw2_le hmin_ge.2
        have hw2_deriv : HasDerivWithinAt w₂ ((v (x τ)).2 - (v (y τ)).2 + (2 * L + 1) * R τ)
            (Icc 0 τ) τ :=
          (((hasDerivWithinAt_snd_comp (hx τ hτIcc).2).mono (Icc_subset_Icc_right hτIcc.2)).sub
            ((hasDerivWithinAt_snd_comp (hy τ hτIcc).2).mono (Icc_subset_Icc_right hτIcc.2))).add
            (hR_deriv τ).hasDerivWithinAt
        have hd_nonpos := hlt_slope_nonpos w₂ _ hw2_deriv hw2_eq fun s hs ↦ (hbefore s hs).2
        have hy2_eq : (x τ).2 - (y τ).2 = -R τ := by dsimp [w₂] at hw2_eq; linarith
        have hlip2 : |(v (x τ)).2 - (v ((x τ).1, (y τ).2)).2| ≤ L * R τ := by
          have hnorm := (norm_snd_le (v (x τ) - v ((x τ).1, (y τ).2))).trans
            (hLip (x τ) hxK ((x τ).1, (y τ).2) hmxK)
          have hdy : ‖x τ - ((x τ).1, (y τ).2)‖ = R τ := by
            change max |(x τ).1 - (x τ).1| |(x τ).2 - (y τ).2| = R τ
            rw [sub_self, abs_zero, hy2_eq, abs_neg, abs_of_pos (hR_pos τ),
              max_eq_right (hR_pos τ).le]
          simpa [Real.norm_eq_abs, hdy] using hnorm
        have hcomp2 : -L * R τ ≤ (v ((x τ).1, (y τ).2)).2 - (v (y τ)).2 := by
          by_cases hle1 : (x τ).1 ≤ (y τ).1
          · have hmono := antitoneOn_fst_of_competitive hI hIc hJ hv hcomp
              (hK_sub hxK).1 (hK_sub hyK).1 (hK_sub hyK).2 hle1
            linarith [mul_nonneg hL (hR_pos τ).le]
          · have hlt1 : (y τ).1 < (x τ).1 := not_le.mp hle1
            have hx1_bound : (x τ).1 - (y τ).1 ≤ R τ := by
              dsimp [w₁] at hmin_ge; linarith [hmin_ge.1]
            have hnorm := (norm_snd_le (v ((x τ).1, (y τ).2) - v (y τ))).trans
              (hLip ((x τ).1, (y τ).2) hmxK (y τ) hyK)
            have hdx : ‖((x τ).1, (y τ).2) - y τ‖ ≤ R τ := by
              change max |(x τ).1 - (y τ).1| |(y τ).2 - (y τ).2| ≤ R τ
              rw [sub_self, abs_zero, abs_of_pos (sub_pos.mpr hlt1)]
              exact max_le hx1_bound (hR_pos τ).le
            have hle_abs : |(v ((x τ).1, (y τ).2)).2 - (v (y τ)).2| ≤ L * R τ :=
              hnorm.trans (mul_le_mul_of_nonneg_left hdx hL)
            linarith [(abs_le.mp hle_abs).1]
        have hstep2 : -L * R τ ≤ (v (x τ)).2 - (v ((x τ).1, (y τ).2)).2 := by
          linarith [(abs_le.mp hlip2).1]
        linarith [hR_pos τ]
    intro t ht
    have h := hw_pos t ht
    exact ⟨by dsimp [w₁, R] at h; linarith, by dsimp [w₂, R] at h; linarith⟩
  intro t ht
  refine ⟨le_of_forall_pos_le_add fun δ hδ ↦ ?_, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  · have hE_pos : 0 < Real.exp ((2 * L + 1) * t) := Real.exp_pos _
    have h1 := (h_eps (δ / Real.exp ((2 * L + 1) * t)) (div_pos hδ hE_pos) t ht).1
    rwa [div_mul_cancel₀ _ hE_pos.ne'] at h1
  · have hE_pos : 0 < Real.exp ((2 * L + 1) * t) := Real.exp_pos _
    have h2 := (h_eps (δ / Real.exp ((2 * L + 1) * t)) (div_pos hδ hE_pos) t ht).2
    rwa [div_mul_cancel₀ _ hE_pos.ne'] at h2

private lemma strict_barrier_of_nonneg {f d : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L) {t₀ T : ℝ}
    (ht₀T : t₀ ≤ T) (hf_cont : ContinuousOn f (Icc t₀ T))
    (hf_deriv : ∀ t ∈ Icc t₀ T, HasDerivWithinAt f (d t) (Icc t₀ T) t)
    (hf_pos : 0 < f t₀) (hd_ge : ∀ t ∈ Icc t₀ T, -L * f t ≤ d t) :
    ∀ t ∈ Icc t₀ T, 0 < f t := by
  let g : ℝ → ℝ := fun t ↦ f t * Real.exp (L * t)
  have hg_mono : MonotoneOn g (Icc t₀ T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ d t * Real.exp (L * t) + f t * (L * Real.exp (L * t)))
      (convex_Icc t₀ T)
      (hf_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      ?_ ?_
    · intro t ht
      have he : HasDerivAt (fun s ↦ Real.exp (L * s)) (L * Real.exp (L * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul L).exp
      exact ((hf_deriv t (interior_subset ht)).mul he.hasDerivWithinAt).mono interior_subset
    · intro t ht
      rw [interior_Icc] at ht
      have htIcc := Ioo_subset_Icc_self ht
      have hge := hd_ge t htIcc
      have he_pos := Real.exp_pos (L * t)
      nlinarith
  intro t ht
  have hg_le : g t₀ ≤ g t := hg_mono ⟨le_rfl, ht₀T⟩ ht ht.1
  have h0_lt : 0 < g t₀ := mul_pos hf_pos (Real.exp_pos _)
  exact pos_of_mul_pos_left (h0_lt.trans_le hg_le) (Real.exp_pos _).le

private lemma eq_le_strict_pos_of_integral_pos {f g : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L) {t₀ t₁ : ℝ}
    (ht₀₁ : t₀ < t₁) (hf_cont : ContinuousOn f (Icc t₀ t₁))
    (hf_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt f (g t) (Icc t₀ t₁) t)
    (hf_nn : ∀ t ∈ Icc t₀ t₁, 0 ≤ f t)
    (hstrict : ∀ t ∈ Ioo t₀ t₁, -L * f t < g t) :
    0 < f t₁ := by
  by_contra hle
  have hf1_eq : f t₁ = 0 := le_antisymm (not_lt.mp hle) (hf_nn t₁ ⟨ht₀₁.le, le_rfl⟩)
  let h : ℝ → ℝ := fun t ↦ f t * Real.exp (L * t)
  have hh_deriv : ∀ t ∈ interior (Icc t₀ t₁),
      HasDerivWithinAt h (g t * Real.exp (L * t) + f t * (L * Real.exp (L * t)))
        (interior (Icc t₀ t₁)) t := fun t ht ↦ by
    have htIoo : t ∈ Ioo t₀ t₁ := interior_Icc (a := t₀) (b := t₁) ▸ ht
    have he : HasDerivAt (fun s ↦ Real.exp (L * s)) (L * Real.exp (L * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul L).exp
    exact ((hf_deriv t (Ioo_subset_Icc_self htIoo)).mul he.hasDerivWithinAt).mono
      (interior_Icc (a := t₀) (b := t₁) ▸ Ioo_subset_Icc_self)
  have hh_smono : StrictMonoOn h (Icc t₀ t₁) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t₀ t₁)
      (hf_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      hh_deriv ?_
    intro t ht
    have htIoo : t ∈ Ioo t₀ t₁ := interior_Icc (a := t₀) (b := t₁) ▸ ht
    have hgt := hstrict t htIoo
    have he_pos := Real.exp_pos (L * t)
    nlinarith
  have hh_lt : h t₀ < h t₁ := hh_smono ⟨le_rfl, ht₀₁.le⟩ ⟨ht₀₁.le, le_rfl⟩ ht₀₁
  have hh0_nn : 0 ≤ h t₀ := mul_nonneg (hf_nn t₀ ⟨le_rfl, ht₀₁.le⟩) (Real.exp_pos _).le
  have hh1_0 : h t₁ = 0 := by simp [h, hf1_eq]
  linarith

/-- **Kamke–Müller strict competitive comparison on open rectangles from distinct ordered
initial states**: if `v` is `C¹` and strongly competitive (`∂₂ v₁ < 0` and `∂₁ v₂ < 0`) on
`I ×ˢ J`, and `x, y` are trajectories on `[0, T]` in `I ×ˢ J` with `LeSE (x 0) (y 0)` and
`x 0 ≠ y 0`, then `LtSE (x t) (y t)` for all `t ∈ (0, T]`. -/
theorem ltSE_of_leSE_ne_of_planarStronglyCompetitiveOn {I J : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J) {v : ℝ × ℝ → ℝ × ℝ}
    (hv : ContDiffOn ℝ 1 v (I ×ˢ J)) (hcomp : IsPlanarStronglyCompetitiveOn v (I ×ˢ J))
    {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → ℝ × ℝ}
    (hx : ∀ t ∈ Icc 0 T, x t ∈ I ×ˢ J ∧ HasDerivWithinAt x (v (x t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, y t ∈ I ×ˢ J ∧ HasDerivWithinAt y (v (y t)) (Icc 0 T) t)
    (hinit : LeSE (x 0) (y 0)) (hne : x 0 ≠ y 0) :
    ∀ t ∈ Ioc 0 T, LtSE (x t) (y t) := by
  have hle :=
    leSE_of_planarCompetitiveOn hI hIc hJ hJc hv hcomp.isPlanarCompetitiveOn hT hx hy hinit
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hx t ht).2.continuousWithinAt
  have hy_cont : ContinuousOn y (Icc 0 T) := fun t ht ↦ (hy t ht).2.continuousWithinAt
  obtain ⟨a₁, b₁, a₂, b₂, L, hL, hK_sub, hxyK, hLip⟩ :=
    exists_hull_closed_box hI hIc hJ hJc hv hT hx_cont hy_cont
      (fun t ht ↦ (hx t ht).1) (fun t ht ↦ (hy t ht).1)
  let K : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  let u₁ : ℝ → ℝ := fun t ↦ (y t).1 - (x t).1
  let u₂ : ℝ → ℝ := fun t ↦ (x t).2 - (y t).2
  have hu₁_cont : ContinuousOn u₁ (Icc 0 T) :=
    (continuous_fst.comp_continuousOn hy_cont).sub (continuous_fst.comp_continuousOn hx_cont)
  have hu₂_cont : ContinuousOn u₂ (Icc 0 T) :=
    (continuous_snd.comp_continuousOn hx_cont).sub (continuous_snd.comp_continuousOn hy_cont)
  have hu₁_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u₁ ((v (y t)).1 - (v (x t)).1) (Icc 0 T) t :=
    fun t ht ↦ (hasDerivWithinAt_fst_comp (hy t ht).2).sub (hasDerivWithinAt_fst_comp (hx t ht).2)
  have hu₂_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u₂ ((v (x t)).2 - (v (y t)).2) (Icc 0 T) t :=
    fun t ht ↦ (hasDerivWithinAt_snd_comp (hx t ht).2).sub (hasDerivWithinAt_snd_comp (hy t ht).2)
  have hu₁_ge : ∀ t ∈ Icc 0 T, -L * u₁ t ≤ (v (y t)).1 - (v (x t)).1 := fun t ht ↦ by
    have hxy := hxyK t ht
    have hmx : ((x t).1, (y t).2) ∈ K := ⟨hxy.1.1, hxy.2.2⟩
    have hlip : |(v (y t)).1 - (v ((x t).1, (y t).2)).1| ≤ L * u₁ t := by
      have hnorm := (norm_fst_le (v (y t) - v ((x t).1, (y t).2))).trans
        (hLip (y t) hxy.2 ((x t).1, (y t).2) hmx)
      have hdx : ‖y t - ((x t).1, (y t).2)‖ = u₁ t := by
        change max |(y t).1 - (x t).1| |(y t).2 - (y t).2| = u₁ t
        rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.mpr (hle t ht).1),
          max_eq_left (sub_nonneg.mpr (hle t ht).1)]
      simpa [Real.norm_eq_abs, hdx] using hnorm
    have hmono := antitoneOn_snd_of_competitive hI hJ hJc hv hcomp.isPlanarCompetitiveOn
      (hx t ht).1.1 (hy t ht).1.2 (hx t ht).1.2 (hle t ht).2
    linarith [(abs_le.mp hlip).1]
  have hu₂_ge : ∀ t ∈ Icc 0 T, -L * u₂ t ≤ (v (x t)).2 - (v (y t)).2 := fun t ht ↦ by
    have hxy := hxyK t ht
    have hmx : ((x t).1, (y t).2) ∈ K := ⟨hxy.1.1, hxy.2.2⟩
    have hlip : |(v (x t)).2 - (v ((x t).1, (y t).2)).2| ≤ L * u₂ t := by
      have hnorm := (norm_snd_le (v (x t) - v ((x t).1, (y t).2))).trans
        (hLip (x t) hxy.1 ((x t).1, (y t).2) hmx)
      have hdy : ‖x t - ((x t).1, (y t).2)‖ = u₂ t := by
        change max |(x t).1 - (x t).1| |(x t).2 - (y t).2| = u₂ t
        rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.mpr (hle t ht).2),
          max_eq_right (sub_nonneg.mpr (hle t ht).2)]
      simpa [Real.norm_eq_abs, hdy] using hnorm
    have hmono := antitoneOn_fst_of_competitive hI hIc hJ hv hcomp.isPlanarCompetitiveOn
      (hx t ht).1.1 (hy t ht).1.1 (hy t ht).1.2 (hle t ht).1
    linarith [(abs_le.mp hlip).1]
  have h_pos1 : 0 < u₁ 0 → ∀ t ∈ Ioc 0 T, LtSE (x t) (y t) := fun hu10 t ht ↦ by
    have h1 : ∀ s ∈ Icc 0 T, 0 < u₁ s :=
      strict_barrier_of_nonneg hL hT hu₁_cont hu₁_deriv hu10 hu₁_ge
    have h2 : 0 < u₂ t := by
      refine eq_le_strict_pos_of_integral_pos hL ht.1 (hu₂_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hu₂_deriv s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ sub_nonneg.mpr (hle s ⟨hs.1, hs.2.trans ht.2⟩).2) fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hxy := hxyK s hsT
      have hmx : ((x s).1, (y s).2) ∈ K := ⟨hxy.1.1, hxy.2.2⟩
      have hlip : |(v (x s)).2 - (v ((x s).1, (y s).2)).2| ≤ L * u₂ s := by
        have hnorm := (norm_snd_le (v (x s) - v ((x s).1, (y s).2))).trans
          (hLip (x s) hxy.1 ((x s).1, (y s).2) hmx)
        have hdy : ‖x s - ((x s).1, (y s).2)‖ = u₂ s := by
          change max |(x s).1 - (x s).1| |(x s).2 - (y s).2| = u₂ s
          rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.mpr (hle s hsT).2),
            max_eq_right (sub_nonneg.mpr (hle s hsT).2)]
        simpa [Real.norm_eq_abs, hdy] using hnorm
      have hs_lt : (v ((x s).1, (y s).2)).2 > (v (y s)).2 :=
        strictAntiOn_fst_of_stronglyCompetitive hI hIc hv hcomp (hx s hsT).1.1 (hy s hsT).1.1
          (hy s hsT).1.2 (sub_pos.mp (h1 s hsT))
      linarith [(abs_le.mp hlip).1]
    exact ⟨sub_pos.mp (h1 t (Ioc_subset_Icc_self ht)), sub_pos.mp h2⟩
  have h_pos2 : 0 < u₂ 0 → ∀ t ∈ Ioc 0 T, LtSE (x t) (y t) := fun hu20 t ht ↦ by
    have h2 : ∀ s ∈ Icc 0 T, 0 < u₂ s :=
      strict_barrier_of_nonneg hL hT hu₂_cont hu₂_deriv hu20 hu₂_ge
    have h1 : 0 < u₁ t := by
      refine eq_le_strict_pos_of_integral_pos hL ht.1 (hu₁_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hu₁_deriv s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ sub_nonneg.mpr (hle s ⟨hs.1, hs.2.trans ht.2⟩).1) fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hxy := hxyK s hsT
      have hmx : ((x s).1, (y s).2) ∈ K := ⟨hxy.1.1, hxy.2.2⟩
      have hlip : |(v (y s)).1 - (v ((x s).1, (y s).2)).1| ≤ L * u₁ s := by
        have hnorm := (norm_fst_le (v (y s) - v ((x s).1, (y s).2))).trans
          (hLip (y s) hxy.2 ((x s).1, (y s).2) hmx)
        have hdx : ‖y s - ((x s).1, (y s).2)‖ = u₁ s := by
          change max |(y s).1 - (x s).1| |(y s).2 - (y s).2| = u₁ s
          rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.mpr (hle s hsT).1),
            max_eq_left (sub_nonneg.mpr (hle s hsT).1)]
        simpa [Real.norm_eq_abs, hdx] using hnorm
      have hs_lt : (v (x s)).1 < (v ((x s).1, (y s).2)).1 :=
        strictAntiOn_snd_of_stronglyCompetitive hJ hJc hv hcomp (hx s hsT).1.1 (hy s hsT).1.2
          (hx s hsT).1.2 (sub_pos.mp (h2 s hsT))
      linarith [(abs_le.mp hlip).1]
    exact ⟨sub_pos.mp h1, sub_pos.mp (h2 t (Ioc_subset_Icc_self ht))⟩
  rcases hinit.1.eq_or_lt with heq1 | hlt1
  · rcases hinit.2.eq_or_lt with heq2 | hlt2
    · exact absurd (Prod.ext heq1 heq2.symm) hne
    · exact h_pos2 (sub_pos.mpr hlt2)
  · exact h_pos1 (sub_pos.mpr hlt1)

/-- **Kamke–Müller strict competitive comparison on open rectangles**:
if `v` is `C¹` and strongly competitive on an open convex rectangle `I ×ˢ J`, and `x, y` are
trajectories on `[0, T]` (`0 ≤ T`) in `I ×ˢ J` with `LtSE (x 0) (y 0)`, then `LtSE (x t) (y t)`
for all `t ∈ [0, T]`. -/
theorem ltSE_of_planarStronglyCompetitiveOn {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v (I ×ˢ J))
    (hcomp : IsPlanarStronglyCompetitiveOn v (I ×ˢ J)) {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → ℝ × ℝ}
    (hx : ∀ t ∈ Icc 0 T, x t ∈ I ×ˢ J ∧ HasDerivWithinAt x (v (x t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, y t ∈ I ×ˢ J ∧ HasDerivWithinAt y (v (y t)) (Icc 0 T) t)
    (hinit : LtSE (x 0) (y 0)) :
    ∀ t ∈ Icc 0 T, LtSE (x t) (y t) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hpos
  · exact hinit
  · exact ltSE_of_leSE_ne_of_planarStronglyCompetitiveOn hI hIc hJ hJc hv hcomp hT hx hy
      hinit.leSE hinit.ne t ⟨hpos, ht.2⟩

end KamkeComparison


end ODE

end
