module

public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceSummary.Curves
public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramWasserstein
public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceLandscape.Diagram

/-!
# $L^1(\mathbb{R})$ Betti-Curve Stability Under the $1$-Wasserstein Distance

This module establishes Proposition 1 of Dłotko and Gurnari (2023): the $L^1(\mathbb{R})$
distance between two Betti curves is bounded by twice the persistence diagram $1$-Wasserstein
distance,
$$\int_{\mathbb{R}} |\beta(D_1)(t) - \beta(D_2)(t)| \, dt \le 2 \, W_1(D_1, D_2),$$
for finite indexed planar diagrams $D_1 : \iota_1 \to \mathbb{R} \times \mathbb{R}$ and
$D_2 : \iota_2 \to \mathbb{R} \times \mathbb{R}$, for quotient classes in
`AlgebraicTopology.PlanarDiagramSpace`, and for `PaperLib.AlgebraicTopology.PersistenceDiagram`,
together with a concrete sharpness witness attaining equality $2 = 2 \cdot 1$.

## Main declarations

- `PaperLib.AlgebraicTopology.intervalIntegral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinCost`
- `PaperLib.AlgebraicTopology.intervalIntegral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinDist`
- `PaperLib.AlgebraicTopology.integrable_abs_bettiCurve_sub`
- `PaperLib.AlgebraicTopology.integral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinDist`
- `PaperLib.AlgebraicTopology.PlanarDiagramSpace.intervalIntegral_abs_bettiCurve_sub_le`
- `PaperLib.AlgebraicTopology.PlanarDiagramSpace.integrable_abs_bettiCurve_sub`
- `PaperLib.AlgebraicTopology.PlanarDiagramSpace.integral_abs_bettiCurve_sub_le`
- `PaperLib.AlgebraicTopology.PersistenceDiagram.integral_abs_bettiCurve_sub_le`
- `PaperLib.AlgebraicTopology.bettiCurve_l1_stability_two_bar_sharp`
-/

public section

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology MeasureTheory

section IndexedDiagrams

variable {ι₁ ι₂ : Type*}

private abbrev PaddedIndex (m : ι₁ ≃. ι₂) : Type _ :=
  {i : ι₁ // (m i).isSome} ⊕ {i : ι₁ // m i = none} ⊕ {j : ι₂ // m.symm j = none}

private noncomputable def paddedLeft (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    PaddedIndex m → ℝ × ℝ
  | Sum.inl i => D₁ i.1
  | Sum.inr (Sum.inl i) => D₁ i.1
  | Sum.inr (Sum.inr j) => diagonalProj (D₂ j.1)

private noncomputable def paddedRight (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    PaddedIndex m → ℝ × ℝ
  | Sum.inl i => D₂ (Option.get (m i.1) i.2)
  | Sum.inr (Sum.inl i) => diagonalProj (D₁ i.1)
  | Sum.inr (Sum.inr j) => D₂ j.1

private def splitSomeEquiv {α β : Type*} (f : α → Option β) :
    ({a : α // (f a).isSome} ⊕ {a : α // f a = none}) ≃ α where
  toFun
    | Sum.inl x => x.1
    | Sum.inr x => x.1
  invFun a :=
    if h : (f a).isSome then Sum.inl ⟨a, h⟩
    else Sum.inr ⟨a, Option.not_isSome_iff_eq_none.mp h⟩
  left_inv
    | Sum.inl x => by simp [x.2]
    | Sum.inr x => by simp [Option.not_isSome_iff_eq_none.mpr x.2]
  right_inv a := by by_cases h : (f a).isSome <;> simp [h]

private def matchedEquiv (m : ι₁ ≃. ι₂) :
    {i : ι₁ // (m i).isSome} ≃ {j : ι₂ // (m.symm j).isSome} where
  toFun x := ⟨Option.get (m x.1) x.2, Option.isSome_iff_exists.mpr ⟨x.1, by
    have h := (Option.some_get x.2).symm; simp only [m.eq_some_iff] at h ⊢; exact h⟩⟩
  invFun y := ⟨Option.get (m.symm y.1) y.2, Option.isSome_iff_exists.mpr ⟨y.1, by
    have h := (Option.some_get y.2).symm; simp only [m.eq_some_iff] at h ⊢; exact h⟩⟩
  left_inv x := Subtype.ext <| Option.some.inj <| by
    have h1 := (Option.some_get x.2).symm
    have h2 := Option.some_get (Option.isSome_iff_exists.mpr ⟨x.1, by
      have h := h1; simp only [m.eq_some_iff] at h ⊢; exact h⟩ :
        (m.symm (Option.get (m x.1) x.2)).isSome)
    rw [h2]
    simp only [m.eq_some_iff] at h1 ⊢; exact h1
  right_inv y := Subtype.ext <| Option.some.inj <| by
    have h1 := (Option.some_get y.2).symm
    have h2 := Option.some_get (Option.isSome_iff_exists.mpr ⟨y.1, by
      have h := h1; simp only [m.eq_some_iff] at h ⊢; exact h⟩ :
        (m (Option.get (m.symm y.1) y.2)).isSome)
    rw [h2]
    simp only [m.eq_some_iff] at h1 ⊢; exact h1

private def paddedLeftEquiv (m : ι₁ ≃. ι₂) :
    PaddedIndex m ≃ ι₁ ⊕ {j : ι₂ // m.symm j = none} :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (splitSomeEquiv m) (Equiv.refl _))

private def paddedRightEquiv (m : ι₁ ≃. ι₂) :
    PaddedIndex m ≃ ι₂ ⊕ {i : ι₁ // m i = none} :=
  let e1 : PaddedIndex m ≃
      ({i : ι₁ // (m i).isSome} ⊕ {j : ι₂ // m.symm j = none}) ⊕ {i : ι₁ // m i = none} :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm
  let e2 : ({i : ι₁ // (m i).isSome} ⊕ {j : ι₂ // m.symm j = none}) ≃ ι₂ :=
    (Equiv.sumCongr (matchedEquiv m) (Equiv.refl _)).trans (splitSomeEquiv m.symm)
  e1.trans (Equiv.sumCongr e2 (Equiv.refl _))

private lemma paddedLeft_comp_symm (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    paddedLeft D₁ D₂ m ∘ (paddedLeftEquiv m).symm =
      Sum.elim D₁ (fun j : {j : ι₂ // m.symm j = none} ↦ diagonalProj (D₂ j.1)) := by
  funext x
  rcases x with i | j
  · dsimp only [paddedLeftEquiv, splitSomeEquiv, Function.comp_apply, Equiv.symm_trans_apply,
      Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.coe_trans, Equiv.sumCongr_apply,
      Equiv.refl_symm, Equiv.coe_refl]
    by_cases h : (m i).isSome <;> simp [h, paddedLeft]
  · rfl

private lemma paddedRight_comp_symm (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    paddedRight D₁ D₂ m ∘ (paddedRightEquiv m).symm =
      Sum.elim D₂ (fun i : {i : ι₁ // m i = none} ↦ diagonalProj (D₁ i.1)) := by
  funext x
  rcases x with j | i
  · dsimp only [Function.comp_apply, Sum.elim_inl]
    by_cases h : (m.symm j).isSome
    · have hs : m (Option.get (m.symm j) h) = some j := by
        have h' := (Option.some_get h).symm
        simp only [m.eq_some_iff] at h' ⊢
        exact h'
      have ha : (m (Option.get (m.symm j) h)).isSome := Option.isSome_iff_exists.mpr ⟨j, hs⟩
      have heq : paddedRightEquiv m (Sum.inl ⟨Option.get (m.symm j) h, ha⟩) = Sum.inl j := by
        change Sum.inl (Option.get (m (Option.get (m.symm j) h)) ha) = Sum.inl j
        exact congrArg Sum.inl (Option.some.inj ((Option.some_get ha).trans hs))
      rw [← heq, (paddedRightEquiv m).symm_apply_apply]
      change D₂ (Option.get (m (Option.get (m.symm j) h)) ha) = D₂ j
      exact congrArg D₂ (Option.some.inj ((Option.some_get ha).trans hs))
    · have hj : m.symm j = none := Option.not_isSome_iff_eq_none.mp h
      have heq : paddedRightEquiv m (Sum.inr (Sum.inr ⟨j, hj⟩)) = Sum.inl j := rfl
      rw [← heq, (paddedRightEquiv m).symm_apply_apply]
      rfl
  · rfl

private lemma bettiCurve_paddedLeft [Fintype ι₁] {m : ι₁ ≃. ι₂}
    [Fintype (PaddedIndex m)] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (t : ℝ) :
    bettiCurve (paddedLeft D₁ D₂ m) t = bettiCurve D₁ t := by
  classical
  have : Fintype {j : ι₂ // m.symm j = none} :=
    Fintype.ofInjective
      (fun j : {j : ι₂ // m.symm j = none} ↦ (Sum.inr (Sum.inr j) : PaddedIndex m))
      fun _ _ h ↦ by cases h; rfl
  have h1 := bettiCurve_comp_equiv (paddedLeft D₁ D₂ m) (paddedLeftEquiv m).symm t
  rw [← h1, paddedLeft_comp_symm]
  exact bettiCurve_sumElim_diagonal_right D₁ (fun j ↦ diagonalProj_mem_diagonal _) t

private lemma bettiCurve_paddedRight [Fintype ι₂] {m : ι₁ ≃. ι₂}
    [Fintype (PaddedIndex m)] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (t : ℝ) :
    bettiCurve (paddedRight D₁ D₂ m) t = bettiCurve D₂ t := by
  classical
  have : Fintype {i : ι₁ // m i = none} :=
    Fintype.ofInjective (fun i : {i : ι₁ // m i = none} ↦ (Sum.inr (Sum.inl i) : PaddedIndex m))
      fun _ _ h ↦ by cases h; rfl
  have h1 := bettiCurve_comp_equiv (paddedRight D₁ D₂ m) (paddedRightEquiv m).symm t
  rw [← h1, paddedRight_comp_symm]
  exact bettiCurve_sumElim_diagonal_right D₂ (fun i ↦ diagonalProj_mem_diagonal _) t

private lemma sum_padded_l1_le [Fintype ι₁] [Fintype ι₂] (m : ι₁ ≃. ι₂)
    [Fintype {i : ι₁ // (m i).isSome}] [Fintype {i : ι₁ // m i = none}]
    [Fintype {j : ι₂ // m.symm j = none}] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ∑ k : PaddedIndex m,
        (|(paddedLeft D₁ D₂ m k).1 - (paddedRight D₁ D₂ m k).1| +
          |(paddedLeft D₁ D₂ m k).2 - (paddedRight D₁ D₂ m k).2|) ≤
      2 * diagramWassersteinCost 1 D₁ D₂ m := by
  classical
  have hterm : ∀ k : PaddedIndex m,
      |(paddedLeft D₁ D₂ m k).1 - (paddedRight D₁ D₂ m k).1| +
        |(paddedLeft D₁ D₂ m k).2 - (paddedRight D₁ D₂ m k).2| ≤
      match k with
      | Sum.inl i => 2 * diagramBottleneckLeftCost D₁ D₂ m i.1
      | Sum.inr (Sum.inl i) => 2 * diagramBottleneckLeftCost D₁ D₂ m i.1
      | Sum.inr (Sum.inr j) => 2 * dist (D₂ j.1) (diagonalProj (D₂ j.1)) := by
    rintro (i | i | j)
    · dsimp only [paddedLeft, paddedRight]
      rw [← planarL1Dist_def, diagramBottleneckLeftCost_of_eq_some _ _ _ (Option.some_get i.2).symm]
      exact planarL1Dist_le_two_mul_dist _ _
    · dsimp only [paddedLeft, paddedRight]
      rw [← planarL1Dist_def, diagramBottleneckLeftCost_of_eq_none _ _ _ i.2,
        ← planarDiagL1Dist_eq_planarL1Dist_diagonalProj,
        planarDiagL1Dist_eq_two_mul_dist_diagonalProj]
    · dsimp only [paddedLeft, paddedRight]
      rw [← planarL1Dist_def, planarL1Dist_comm, ← planarDiagL1Dist_eq_planarL1Dist_diagonalProj,
        planarDiagL1Dist_eq_two_mul_dist_diagonalProj]
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  have hL : (∑ i : {i : ι₁ // (m i).isSome}, 2 * diagramBottleneckLeftCost D₁ D₂ m i.1) +
        (∑ i : {i : ι₁ // m i = none}, 2 * diagramBottleneckLeftCost D₁ D₂ m i.1) =
      2 * ∑ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m i := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    rw [← Fintype.sum_equiv (splitSomeEquiv m)
      (Sum.elim (fun i : {i : ι₁ // (m i).isSome} ↦ diagramBottleneckLeftCost D₁ D₂ m i.1)
        (fun i : {i : ι₁ // m i = none} ↦ diagramBottleneckLeftCost D₁ D₂ m i.1))
      (diagramBottleneckLeftCost D₁ D₂ m) (fun x ↦ by rcases x with i | i <;> rfl),
      Fintype.sum_sum_type]
    rfl
  have hR : (∑ j : {j : ι₂ // m.symm j = none}, 2 * dist (D₂ j.1) (diagonalProj (D₂ j.1))) =
      2 * ∑ j : ι₂, match m.symm j with
        | none => dist (D₂ j) (diagonalProj (D₂ j)) | some _ => 0 := by
    rw [← Finset.mul_sum]; congr 1
    rw [← Fintype.sum_equiv (splitSomeEquiv m.symm)
      (Sum.elim (fun _ ↦ (0 : ℝ)) (fun j ↦ dist (D₂ j.1) (diagonalProj (D₂ j.1))))
      (fun j ↦ match m.symm j with | none => dist (D₂ j) (diagonalProj (D₂ j)) | some _ => 0)
      (fun x ↦ by
        rcases x with j | j
        · dsimp [splitSomeEquiv]
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp j.2
          rw [ha]
        · dsimp [splitSomeEquiv]; rw [j.2]),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add]
  rw [hL, hR, ← mul_add, diagramWassersteinCost_one_eq]
  congr 2

/-- **Dłotko–Gurnari (2023) Proposition 1** (matching-cost bound on any interval `[u, v]`):
for any finite diagrams $D_1 : \iota_1 \to \mathbb{R} \times \mathbb{R}$,
$D_2 : \iota_2 \to \mathbb{R} \times \mathbb{R}$, partial bijection $m : \iota_1 \simeq. \iota_2$,
and $u \le v$,
$\int_u^v |\beta(D_1)(t) - \beta(D_2)(t)| \, dt \le 2 \, \mathrm{cost}_1(m; D_1, D_2)$. -/
theorem intervalIntegral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinCost
    [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, |bettiCurve D₁ t - bettiCurve D₂ t| ≤
      2 * diagramWassersteinCost 1 D₁ D₂ m := by
  classical
  have hcongr : ∀ t, |bettiCurve D₁ t - bettiCurve D₂ t| =
      |bettiCurve (paddedLeft D₁ D₂ m) t - bettiCurve (paddedRight D₁ D₂ m) t| := fun t ↦ by
    rw [bettiCurve_paddedLeft, bettiCurve_paddedRight]
  simp_rw [hcongr]
  refine (intervalIntegral_abs_bettiCurve_sub_le
    (paddedLeft D₁ D₂ m) (paddedRight D₁ D₂ m) huv).trans ?_
  convert sum_padded_l1_le m D₁ D₂

/-- **Dłotko–Gurnari (2023) Proposition 1** (interval $L^1$ Betti-curve stability):
for any finite diagrams $D_1 : \iota_1 \to \mathbb{R} \times \mathbb{R}$,
$D_2 : \iota_2 \to \mathbb{R} \times \mathbb{R}$, and $u \le v$,
$\int_u^v |\beta(D_1)(t) - \beta(D_2)(t)| \, dt \le 2 \, W_1(D_1, D_2)$. -/
theorem intervalIntegral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinDist
    [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, |bettiCurve D₁ t - bettiCurve D₂ t| ≤
      2 * diagramWassersteinDist 1 D₁ D₂ := by
  obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq 1 D₁ D₂
  rw [← hm]
  exact intervalIntegral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinCost D₁ D₂ m huv

private lemma integrable_bettiCurve [Fintype ι₁] (D : ι₁ → ℝ × ℝ) :
    Integrable (bettiCurve D) := by
  classical
  have heq : bettiCurve D =
      ∑ i ∈ (Finset.univ : Finset ι₁),
        fun t ↦ (Set.Ico (D i).1 (D i).2).indicator (fun _ ↦ (1 : ℝ)) t := by
    ext t; simp [bettiCurve_eq_sum_indicator]
  rw [heq]
  induction (Finset.univ : Finset ι₁) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((integrableOn_const (C := (1 : ℝ)) measure_Ico_lt_top.ne).integrable_indicator
      measurableSet_Ico).add ih

/-- The absolute Betti-curve difference $t \mapsto |\beta(D_1)(t) - \beta(D_2)(t)|$ of two finite
planar diagrams is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_abs_bettiCurve_sub [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    Integrable (fun t ↦ |bettiCurve D₁ t - bettiCurve D₂ t|) :=
  ((integrable_bettiCurve D₁).sub (integrable_bettiCurve D₂)).norm

private lemma exists_common_interval_bounds [Finite ι₁] [Finite ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ∃ u v : ℝ, u ≤ v ∧
      (∀ i, u ≤ (D₁ i).1 ∧ (D₁ i).2 ≤ v) ∧ (∀ j, u ≤ (D₂ j).1 ∧ (D₂ j).2 ≤ v) := by
  classical
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  let s : Finset ℝ :=
    insert 0 (Finset.univ.image (fun i ↦ (D₁ i).1) ∪ Finset.univ.image (fun i ↦ (D₁ i).2) ∪
      Finset.univ.image (fun j ↦ (D₂ j).1) ∪ Finset.univ.image (fun j ↦ (D₂ j).2))
  have hs : s.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  refine ⟨s.min' hs, s.max' hs, (s.min'_le 0 (Finset.mem_insert_self 0 _)).trans
    (s.le_max' 0 (Finset.mem_insert_self 0 _)), fun i ↦ ⟨s.min'_le _ ?_, s.le_max' _ ?_⟩,
    fun j ↦ ⟨s.min'_le _ ?_, s.le_max' _ ?_⟩⟩ <;> simp [s]

/-- **Dłotko–Gurnari (2023) Proposition 1** ($L^1(\mathbb{R})$ Betti-curve stability):
for any finite diagrams $D_1 : \iota_1 \to \mathbb{R} \times \mathbb{R}$ and
$D_2 : \iota_2 \to \mathbb{R} \times \mathbb{R}$,
$\int_{\mathbb{R}} |\beta(D_1)(t) - \beta(D_2)(t)| \, dt \le 2 \, W_1(D_1, D_2)$. -/
theorem integral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinDist
    [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ∫ t, |bettiCurve D₁ t - bettiCurve D₂ t| ≤ 2 * diagramWassersteinDist 1 D₁ D₂ := by
  obtain ⟨u, v, huv, h1, h2⟩ := exists_common_interval_bounds D₁ D₂
  have hcompl : ∀ t : ℝ, t ∉ Set.Icc u v → |bettiCurve D₁ t - bettiCurve D₂ t| = 0 := by
    intro t ht
    have hnot : t ∉ Set.Ico u v := fun hmem ↦ ht (Set.Ico_subset_Icc_self hmem)
    rw [bettiCurve_eq_zero_of_notMem_Ico (fun i ↦ (h1 i).1) (fun i ↦ (h1 i).2) hnot,
      bettiCurve_eq_zero_of_notMem_Ico (fun j ↦ (h2 j).1) (fun j ↦ (h2 j).2) hnot,
      sub_zero, abs_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le huv]
  exact intervalIntegral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinDist D₁ D₂ huv

end IndexedDiagrams

namespace PlanarDiagramSpace

/-- **Dłotko–Gurnari (2023) Proposition 1** on `PlanarDiagramSpace` (interval integral):
for any `P₁ P₂ : PlanarDiagramSpace` and `u ≤ v`,
$\int_u^v |\beta(P_1)(t) - \beta(P_2)(t)| \, dt \le 2 \, W_1(P_1, P_2)$. -/
theorem intervalIntegral_abs_bettiCurve_sub_le (P₁ P₂ : PlanarDiagramSpace) {u v : ℝ}
    (huv : u ≤ v) :
    ∫ t in u..v, |PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve P₁ t -
        PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve P₂ t| ≤
      2 * P₁.wassersteinDist 1 P₂ := by
  obtain ⟨n₁, D₁, rfl⟩ := PaperLib.AlgebraicTopology.PlanarDiagramSpace.exists_ofFamily P₁
  obtain ⟨n₂, D₂, rfl⟩ := PaperLib.AlgebraicTopology.PlanarDiagramSpace.exists_ofFamily P₂
  simp_rw [PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve_ofFamily]
  rw [_root_.AlgebraicTopology.PlanarDiagramSpace.wassersteinDist_ofFamily zero_lt_one]
  exact intervalIntegral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinDist D₁ D₂ huv

/-- The absolute Betti-curve difference of two classes in `PlanarDiagramSpace` is integrable on
$\mathbb{R}$. -/
theorem integrable_abs_bettiCurve_sub (P₁ P₂ : PlanarDiagramSpace) :
    Integrable (fun t ↦ |PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve P₁ t -
      PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve P₂ t|) := by
  obtain ⟨n₁, D₁, rfl⟩ := PaperLib.AlgebraicTopology.PlanarDiagramSpace.exists_ofFamily P₁
  obtain ⟨n₂, D₂, rfl⟩ := PaperLib.AlgebraicTopology.PlanarDiagramSpace.exists_ofFamily P₂
  simp_rw [PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve_ofFamily]
  exact PaperLib.AlgebraicTopology.integrable_abs_bettiCurve_sub D₁ D₂

/-- **Dłotko–Gurnari (2023) Proposition 1** on `PlanarDiagramSpace` ($L^1(\mathbb{R})$ stability):
for any `P₁ P₂ : PlanarDiagramSpace`,
$\int_{\mathbb{R}} |\beta(P_1)(t) - \beta(P_2)(t)| \, dt \le 2 \, W_1(P_1, P_2)$. -/
theorem integral_abs_bettiCurve_sub_le (P₁ P₂ : PlanarDiagramSpace) :
    ∫ t, |PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve P₁ t -
        PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve P₂ t| ≤
      2 * P₁.wassersteinDist 1 P₂ := by
  obtain ⟨n₁, D₁, rfl⟩ := PaperLib.AlgebraicTopology.PlanarDiagramSpace.exists_ofFamily P₁
  obtain ⟨n₂, D₂, rfl⟩ := PaperLib.AlgebraicTopology.PlanarDiagramSpace.exists_ofFamily P₂
  simp_rw [PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve_ofFamily]
  rw [_root_.AlgebraicTopology.PlanarDiagramSpace.wassersteinDist_ofFamily zero_lt_one]
  exact PaperLib.AlgebraicTopology.integral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinDist
    D₁ D₂

end PlanarDiagramSpace

namespace PersistenceDiagram

private lemma wassersteinDist_eq_diagramWassersteinDist (p : ℝ) (D₁ D₂ : PersistenceDiagram) :
    wassersteinDist p D₁ D₂ = diagramWassersteinDist p D₁.toFamily D₂.toFamily := by
  rw [wassersteinDist_def, diagramWassersteinDist_def]
  refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun m ↦ ?_)
  rw [wassersteinMatchingCost_def, diagramWassersteinCost_def, diagramWassersteinPowSum_def,
    one_div]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hm : m i with _ | j
    · simp [diagramBottleneckLeftCost_of_eq_none _ _ _ hm]
    · simp [diagramBottleneckLeftCost_of_eq_some _ _ _ hm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases m.symm j <;> rfl

/-- **Dłotko–Gurnari (2023) Proposition 1** on `PersistenceDiagram`:
for any `D₁ D₂ : PersistenceDiagram`,
$\int_{\mathbb{R}} |\beta(D_1)(t) - \beta(D_2)(t)| \, dt \le 2 \, W_1(D_1, D_2)$. -/
theorem integral_abs_bettiCurve_sub_le (D₁ D₂ : PersistenceDiagram) :
    ∫ t, |PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve D₁.toPlanarDiagramSpace t -
        PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve D₂.toPlanarDiagramSpace t| ≤
      2 * wassersteinDist 1 D₁ D₂ := by
  rw [D₁.toPlanarDiagramSpace_def, D₂.toPlanarDiagramSpace_def,
    wassersteinDist_eq_diagramWassersteinDist]
  simp_rw [PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve_ofFamily]
  exact PaperLib.AlgebraicTopology.integral_abs_bettiCurve_sub_le_two_mul_diagramWassersteinDist
    D₁.toFamily D₂.toFamily

end PersistenceDiagram

section Sharpness

/-- Sharpness witness for Dłotko–Gurnari (2023) Proposition 1: for
$D_1 = \{(0, 4)\}$ and $D_2 = \{(1, 3)\}$, we have $W_1(D_1, D_2) = 1$ and
$\int_{\mathbb{R}} |\beta(D_1)(t) - \beta(D_2)(t)| \, dt = 2 = 2 \, W_1(D_1, D_2)$. -/
theorem bettiCurve_l1_stability_two_bar_sharp :
    let D₁ : Fin 1 → ℝ × ℝ := ![(0, 4)]
    let D₂ : Fin 1 → ℝ × ℝ := ![(1, 3)]
    diagramWassersteinDist 1 D₁ D₂ = 1 ∧
      ∫ t, |bettiCurve D₁ t - bettiCurve D₂ t| = 2 ∧
      ∫ t, |bettiCurve D₁ t - bettiCurve D₂ t| = 2 * diagramWassersteinDist 1 D₁ D₂ := by
  intro D₁ D₂
  have hD₁0 : D₁ 0 = (0, 4) := rfl
  have hD₂0 : D₂ 0 = (1, 3) := rfl
  have hd00 : dist (D₁ 0) (D₂ 0) = 1 := by
    rw [hD₁0, hD₂0, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  have hdiag1 : dist (D₁ 0) (diagonalProj (D₁ 0)) = 2 := by
    rw [hD₁0, dist_diagonalProj]
    norm_num
  have hW : diagramWassersteinDist 1 D₁ D₂ = 1 := by
    apply le_antisymm
    · refine (diagramWassersteinDist_le_diagramWassersteinCost 1 D₁ D₂ (PEquiv.refl _)).trans ?_
      rw [diagramWassersteinCost_one_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      have hm0 : (PEquiv.refl (Fin 1)) 0 = some 0 := rfl
      have hs0 : (PEquiv.refl (Fin 1)).symm 0 = some 0 := rfl
      rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hm0, hs0, hd00, add_zero]
    · rw [le_diagramWassersteinDist_iff]
      intro m
      rw [diagramWassersteinCost_one_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      have hL : 1 ≤ diagramBottleneckLeftCost D₁ D₂ m 0 := by
        rcases hm : m 0 with _ | j
        · rw [diagramBottleneckLeftCost_of_eq_none _ _ _ hm, hdiag1]
          norm_num
        · rw [Fin.eq_zero j] at hm
          rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hm, hd00]
      refine le_add_of_le_of_nonneg hL ?_
      cases m.symm _ <;> [exact dist_nonneg; exact le_rfl]
  have hpt : ∀ t : ℝ, |bettiCurve D₁ t - bettiCurve D₂ t| = bettiCurve D₁ t - bettiCurve D₂ t := by
    intro t
    refine abs_of_nonneg (sub_nonneg.mpr ?_)
    rw [bettiCurve_eq_sum_indicator, bettiCurve_eq_sum_indicator, Fin.sum_univ_one,
      Fin.sum_univ_one, hD₁0, hD₂0]
    exact Set.indicator_le_indicator_of_subset (Set.Ico_subset_Ico (by norm_num) (by norm_num))
      (fun _ ↦ zero_le_one) t
  have hint : ∫ t, |bettiCurve D₁ t - bettiCurve D₂ t| = 2 := by
    simp_rw [hpt]
    have hcompl : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) 4 → bettiCurve D₁ t - bettiCurve D₂ t = 0 := by
      intro t ht
      have hnot : t ∉ Set.Ico (0 : ℝ) 4 := fun hmem ↦ ht (Set.Ico_subset_Icc_self hmem)
      rw [bettiCurve_eq_zero_of_notMem_Ico (u := 0) (v := 4)
          (fun i ↦ by rw [Fin.eq_zero i, hD₁0]) (fun i ↦ by rw [Fin.eq_zero i, hD₁0]) hnot,
        bettiCurve_eq_zero_of_notMem_Ico (u := 0) (v := 4)
          (fun i ↦ by rw [Fin.eq_zero i, hD₂0]; norm_num)
          (fun i ↦ by rw [Fin.eq_zero i, hD₂0]; norm_num) hnot,
        sub_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
      intervalIntegral.integral_sub (intervalIntegrable_bettiCurve D₁ 0 4)
        (intervalIntegrable_bettiCurve D₂ 0 4),
      intervalIntegral_bettiCurve_of_subset (fun i ↦ by rw [Fin.eq_zero i, hD₁0])
        (fun i ↦ by rw [Fin.eq_zero i, hD₁0, isBirthDeathPair_iff]; norm_num)
        (fun i ↦ by rw [Fin.eq_zero i, hD₁0]),
      intervalIntegral_bettiCurve_of_subset
        (fun i ↦ by rw [Fin.eq_zero i, hD₂0]; norm_num)
        (fun i ↦ by rw [Fin.eq_zero i, hD₂0, isBirthDeathPair_iff]; norm_num)
        (fun i ↦ by rw [Fin.eq_zero i, hD₂0]; norm_num),
      totalPersistence_def, totalPersistence_def, Fin.sum_univ_one, Fin.sum_univ_one, hD₁0, hD₂0]
    norm_num
  exact ⟨hW, hint, by rw [hint, hW]; norm_num⟩

end Sharpness

end PaperLib.AlgebraicTopology
