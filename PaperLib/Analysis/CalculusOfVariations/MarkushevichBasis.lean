module

public import PaperLib.Analysis.CalculusOfVariations.SymmetricMountainPass
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Markushevich Bases, Fountain Subspaces, and Compact-Operator Tail Vanishing

Under standard Lean axioms, this module develops Markushevich's existence theorem on
infinite-dimensional separable reflexive real Banach spaces together with the geometric and
operator-theoretic subspace filtrations used in Bartsch--Willem--Liu Fountain critical point
theory:

- **Markushevich basis existence (`PaperLib.CalculusOfVariations.isTotalDual_of_isFundamental`,
  `PaperLib.CalculusOfVariations.exists_isMarkushevichBasis_of_reflexive`)**: every
  infinite-dimensional separable reflexive real normed space admits a sequence `e : ℕ → X` and
  continuous biorthogonal functionals `eStar : ℕ → StrongDual ℝ X` forming a Markushevich basis
  whose dual span is also norm-dense in `StrongDual ℝ X`.
- **Fountain subspace filtration and Hahn--Banach tail identity
  (`PaperLib.CalculusOfVariations.fountainLine`,
  `PaperLib.CalculusOfVariations.fountainPrefix`,
  `PaperLib.CalculusOfVariations.fountainTail`,
  `PaperLib.CalculusOfVariations.finrank_fountainPrefix`,
  `PaperLib.CalculusOfVariations.mem_fountainTail_iff`,
  `PaperLib.CalculusOfVariations.isCompl_fountainPrefix_fountainTail`)**: coordinate lines
  `X_j = ℝ ∙ e_j`, finite-dimensional prefix subspaces `Y_j = span {e_0, …, e_j}` of exact
  dimension `j + 1`, closed tail subspaces `Z_j = closure (span {e_k : k ≥ j})`, the exact finite
  annihilator characterization `x ∈ Z_j ↔ ∀ i < j, eStar i x = 0`, topological complementation
  `Y_j ⊕ Z_{j+1} = X`, and nonemptiness of tail spheres `{u ∈ Z_j | ‖u‖ = r}`.
- **Borsuk--Ulam Fountain intersection lemma
  (`PaperLib.CalculusOfVariations.exists_mem_fountainTail_and_norm_eq`)**: for every `0 < γ < ρ`
  and every admissible odd boundary map `g ∈ oddBoundaryMapSpace Y_j ρ`, some point `x` in the
  closed `ρ`-ball of `Y_j` satisfies `g x ∈ Z_j` and `‖g x‖ = γ`.
- **Compact-operator tail vanishing
  (`PaperLib.CalculusOfVariations.tendsto_sSup_norm_compactOperator_fountainTail`)**: on any
  reflexive real normed space equipped with a Markushevich basis `(e, eStar)`, for any compact
  continuous linear operator `T : X →L[ℝ] Y` into a seminormed space `Y`, the restricted
  unit-sphere suprema `β_j = sup {‖T u‖ : u ∈ Z_j, ‖u‖ = 1}` satisfy `0 ≤ β_j`,
  `‖T u‖ ≤ β_j * ‖u‖` on `Z_j`, and `β_j → 0` as `j → ∞`.

## Main declarations

- `PaperLib.CalculusOfVariations.isTotalDual_of_isFundamental`,
  `PaperLib.CalculusOfVariations.exists_isMarkushevichBasis_of_reflexive`
- `PaperLib.CalculusOfVariations.fountainLine`,
  `PaperLib.CalculusOfVariations.fountainPrefix`,
  `PaperLib.CalculusOfVariations.fountainTail`,
  `PaperLib.CalculusOfVariations.instFiniteDimensionalFountainPrefix`,
  `PaperLib.CalculusOfVariations.finrank_fountainLine`,
  `PaperLib.CalculusOfVariations.finrank_fountainPrefix`
- `PaperLib.CalculusOfVariations.mem_fountainTail_iff`,
  `PaperLib.CalculusOfVariations.isCompl_fountainPrefix_fountainTail`,
  `PaperLib.CalculusOfVariations.nonempty_fountainTail_norm_eq`
- `PaperLib.CalculusOfVariations.exists_mem_fountainTail_and_norm_eq`
- `PaperLib.CalculusOfVariations.tendsto_sSup_norm_compactOperator_fountainTail`
- `PaperLib.CalculusOfVariations.exists_isMarkushevichBasis_l2_nat`,
  `PaperLib.CalculusOfVariations.not_exists_isBiorthogonal_nat_of_finite`,
  `PaperLib.CalculusOfVariations.not_tendsto_sSup_norm_id_fountainTail_l2_nat`

## References

* A. I. Markushevich, *On bases (in the wide sense) for linear spaces*, Dokl. Akad. Nauk SSSR
  **41** (1943), 227--229.
* T. Bartsch and M. Willem, *On an elliptic equation with concave and convex nonlinearities*,
  Proc. Amer. Math. Soc. **123** (1995), 3555--3561.
* S. B. Liu, *On superlinear problems without the Ambrosetti and Rabinowitz condition*, Nonlinear
  Analysis **73** (2010), 788--795.
-/

public section

open Filter Function Metric Module Set TauCeti TopologicalSpace Topology
open scoped ENNReal

namespace PaperLib.CalculusOfVariations

open PaperLib.Analysis.CalculusOfVariations

/-! ### Part 1: Markushevich's existence theorem on separable reflexive Banach spaces -/

section MarkushevichExistence

/-- In any real normed space `X`, a dual family `f : ι → StrongDual ℝ X` with dense linear span in
`StrongDual ℝ X` (`NormedSpace.IsFundamental ℝ f`) separates points of `X`
(`NormedSpace.IsTotalDual f`). -/
theorem isTotalDual_of_isFundamental {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ι → StrongDual ℝ X} (hfund : NormedSpace.IsFundamental ℝ f) :
    NormedSpace.IsTotalDual f := by
  rw [NormedSpace.isTotalDual_iff]
  intro v hv
  let ev : StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDual ℝ X v
  have hle : Submodule.span ℝ (range f) ≤ LinearMap.ker (ev : StrongDual ℝ X →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hv i
  have htop : (⊤ : Submodule ℝ (StrongDual ℝ X)) ≤
      LinearMap.ker (ev : StrongDual ℝ X →ₗ[ℝ] ℝ) := by
    rw [← NormedSpace.isFundamental_iff.mp hfund]
    exact Submodule.topologicalClosure_minimal _ hle ev.isClosed_ker
  by_contra hv_ne
  obtain ⟨ψ, _, hψv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv_ne)
  have hzero : ψ v = 0 := htop Submodule.mem_top
  rw [hψv, RCLike.ofReal_real_eq_id, id_eq] at hzero
  exact hv_ne (norm_eq_zero.mp hzero)

private lemma separableSpace_of_countable_dense_span {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS_cnt : S.Countable)
    (hS_dense : (Submodule.span ℝ S).topologicalClosure = ⊤) : SeparableSpace E := by
  let qSpan : List (ℚ × S) → E := fun l ↦ (l.map fun p ↦ (p.1 : ℝ) • p.2.1).sum
  have hq_cnt : Set.Countable (range qSpan) := by
    let _ : Countable S := hS_cnt.to_subtype
    exact countable_range qSpan
  have hqSpan_smul : ∀ (q : ℚ) (l : List (ℚ × S)),
      qSpan (l.map fun p ↦ (q * p.1, p.2)) = (q : ℝ) • qSpan l := by
    intro q l
    induction l with
    | nil => simp [qSpan]
    | cons hd tl ih =>
      simp only [qSpan, List.map_cons, List.sum_cons, smul_add] at ih ⊢
      rw [ih, Rat.cast_mul, mul_smul]
  have hsub : (Submodule.span ℝ S : Set E) ⊆ closure (range qSpan) := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ ↦ y ∈ closure (range qSpan)) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact subset_closure ⟨[(1, ⟨y, hy⟩)], by simp [qSpan]⟩
    · exact subset_closure ⟨[], by simp [qSpan]⟩
    · intro y z _ _ hy hz
      rw [Metric.mem_closure_iff] at hy hz ⊢
      intro ε hε
      obtain ⟨_, ⟨l₁, rfl⟩, hl₁⟩ := hy (ε / 2) (half_pos hε)
      obtain ⟨_, ⟨l₂, rfl⟩, hl₂⟩ := hz (ε / 2) (half_pos hε)
      refine ⟨qSpan (l₁ ++ l₂), ⟨l₁ ++ l₂, rfl⟩, ?_⟩
      have hsum : qSpan (l₁ ++ l₂) = qSpan l₁ + qSpan l₂ := by
        simp [qSpan, List.map_append, List.sum_append]
      rw [hsum, dist_eq_norm,
        show y + z - (qSpan l₁ + qSpan l₂) = (y - qSpan l₁) + (z - qSpan l₂) by abel]
      rw [dist_eq_norm] at hl₁ hl₂
      exact (norm_add_le _ _).trans_lt (by linarith)
    · intro c y _ hy
      rw [Metric.mem_closure_iff] at hy ⊢
      intro ε hε
      let δ : ℝ := ε / (2 * (|c| + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy δ hδ
      obtain ⟨q, hq⟩ := exists_rat_btwn (show c - ε / (2 * (‖qSpan l‖ + 1)) < c by
        linarith [div_pos hε (by positivity : 0 < 2 * (‖qSpan l‖ + 1))])
      refine ⟨qSpan (l.map fun p ↦ (q * p.1, p.2)), ⟨_, rfl⟩, ?_⟩
      rw [hqSpan_smul q l, dist_eq_norm,
        show c • y - (q : ℝ) • qSpan l = c • (y - qSpan l) + (c - (q : ℝ)) • qSpan l by
          rw [smul_sub, sub_smul]; abel]
      rw [dist_eq_norm] at hl
      have h1 : ‖c • (y - qSpan l)‖ < ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |c| * ‖y - qSpan l‖ ≤ |c| * δ := mul_le_mul_of_nonneg_left hl.le (abs_nonneg c)
          _ < (|c| + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
          _ = ε / 2 := by dsimp only [δ]; field_simp
      have h2 : ‖(c - (q : ℝ)) • qSpan l‖ < ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hq.2)]
        have hcq : c - (q : ℝ) < ε / (2 * (‖qSpan l‖ + 1)) := by linarith [hq.1]
        calc (c - (q : ℝ)) * ‖qSpan l‖
            ≤ (ε / (2 * (‖qSpan l‖ + 1))) * ‖qSpan l‖ :=
              mul_le_mul_of_nonneg_right hcq.le (norm_nonneg _)
          _ < (ε / (2 * (‖qSpan l‖ + 1))) * (‖qSpan l‖ + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
          _ = ε / 2 := by field_simp
      exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨⟨range qSpan, hq_cnt, ?_⟩⟩
  rw [dense_iff_closure_eq]
  have hdense : closure (Submodule.span ℝ S : Set E) = univ :=
    dense_iff_closure_eq.mp (Submodule.dense_iff_topologicalClosure_eq_top.mpr hS_dense)
  exact eq_univ_of_subset (closure_minimal hsub isClosed_closure) hdense

private lemma exists_strongDual_eq_one_of_notMem_closed {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {M : Submodule ℝ X} (hM : IsClosed (M : Set X)) {v : X} (hv : v ∉ M) :
    ∃ ψ : StrongDual ℝ X, (∀ y ∈ M, ψ y = 0) ∧ ψ v = 1 := by
  obtain ⟨f, c, hfv, hM_gt⟩ := geometric_hahn_banach_point_closed M.convex hM hv
  have hf_zero : ∀ y ∈ M, f y = 0 := by
    intro y hy
    by_contra hne
    have hmem : ((c - 1) / f y) • y ∈ M := M.smul_mem _ hy
    have hlt := hM_gt _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    linarith
  have h0 : c < 0 := by simpa only [map_zero] using hM_gt 0 M.zero_mem
  have hfv_ne : f v ≠ 0 := by linarith
  exact ⟨(f v)⁻¹ • f, fun y hy ↦ by simp [hf_zero y hy], inv_mul_cancel₀ hfv_ne⟩

private lemma exists_notMem_of_not_finite {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ Module.Finite ℝ X) (M : Submodule ℝ X) [FiniteDimensional ℝ M] :
    ∃ w : X, w ∉ M := by
  by_contra! hall
  have htop : M = ⊤ := Submodule.eq_top_iff'.mpr hall
  have : FiniteDimensional ℝ (⊤ : Submodule ℝ X) := htop ▸ inferInstance
  exact hinf (Submodule.topEquiv (R := ℝ) (M := X)).finiteDimensional

private structure PartialBiorthogonal (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) where
  e : Fin n → X
  eStar : Fin n → StrongDual ℝ X
  apply_same : ∀ i : Fin n, eStar i (e i) = 1
  apply_ne : ∀ i j : Fin n, i ≠ j → eStar i (e j) = 0

private lemma PartialBiorthogonal.apply_eq_ite {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} (P : PartialBiorthogonal X n) (i j : Fin n) :
    P.eStar i (P.e j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · exact hij ▸ P.apply_same i
  · exact P.apply_ne i j hij

private noncomputable def extendPrimalNotMem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (P : PartialBiorthogonal X n) {w : X} (hw : w ∉ Submodule.span ℝ (range P.e)) :
    {P' : PartialBiorthogonal X (n + 1) //
      (∀ i : Fin n, P'.e (Fin.castSucc i) = P.e i) ∧
      (∀ i : Fin n, P'.eStar (Fin.castSucc i) = P.eStar i) ∧
      w ∈ Submodule.span ℝ (range P'.e)} := by
  let proj : X := ∑ i : Fin n, (P.eStar i w) • P.e i
  let v : X := w - proj
  have hproj_mem : proj ∈ Submodule.span ℝ (range P.e) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hv_notMem : v ∉ Submodule.span ℝ (range P.e) := fun hv ↦
    hw (by simpa only [v, sub_add_cancel] using Submodule.add_mem _ hv hproj_mem)
  have hv_orth : ∀ i : Fin n, P.eStar i v = 0 := fun i ↦ by
    simp only [v, proj, map_sub, map_sum, map_smul, P.apply_eq_ite, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  have : FiniteDimensional ℝ (Submodule.span ℝ (range P.e)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range P.e)
  have hclosed : IsClosed ((Submodule.span ℝ (range P.e) : Submodule ℝ X) : Set X) :=
    (Submodule.span ℝ (range P.e)).isClosed_of_finiteDimensional
  let hψ := Classical.indefiniteDescription _
    (exists_strongDual_eq_one_of_notMem_closed hclosed hv_notMem)
  let ψ : StrongDual ℝ X := hψ.1
  have hψ_orth : ∀ j : Fin n, ψ (P.e j) = 0 := fun j ↦
    hψ.2.1 (P.e j) (Submodule.subset_span ⟨j, rfl⟩)
  let P' : PartialBiorthogonal X (n + 1) :=
    { e := Fin.snoc P.e v
      eStar := Fin.snoc P.eStar ψ
      apply_same := Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]; exact hψ.2.2)
        (fun i ↦ by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact P.apply_same i)
      apply_ne := Fin.lastCases
        (Fin.lastCases (fun h ↦ (h rfl).elim)
          (fun j _ ↦ by rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hψ_orth j))
        (fun i ↦ Fin.lastCases (fun _ ↦ by rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hv_orth i)
          (fun j hij ↦ by
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact P.apply_ne i j (Fin.castSucc_inj.not.mp hij))) }
  refine ⟨P', fun i ↦ by simp [P'], fun i ↦ by simp [P'], ?_⟩
  have hv_mem : v ∈ Submodule.span ℝ (range P'.e) :=
    Submodule.subset_span ⟨Fin.last n, by simp [P']⟩
  have hsub : range P.e ⊆ range P'.e := fun _ ⟨i, h⟩ ↦ ⟨Fin.castSucc i, by simp [P', h]⟩
  simpa only [v, sub_add_cancel] using
    Submodule.add_mem _ hv_mem (Submodule.span_mono hsub hproj_mem)

private noncomputable def extendPrimal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ Module.Finite ℝ X) {n : ℕ} (P : PartialBiorthogonal X n) (x : X) :
    {P' : PartialBiorthogonal X (n + 1) //
      (∀ i : Fin n, P'.e (Fin.castSucc i) = P.e i) ∧
      (∀ i : Fin n, P'.eStar (Fin.castSucc i) = P.eStar i) ∧
      x ∈ Submodule.span ℝ (range P'.e)} := by
  classical
  by_cases hx : x ∈ Submodule.span ℝ (range P.e)
  · have : FiniteDimensional ℝ (Submodule.span ℝ (range P.e)) :=
      FiniteDimensional.span_of_finite ℝ (finite_range P.e)
    let hw := Classical.indefiniteDescription _
      (exists_notMem_of_not_finite hinf (Submodule.span ℝ (range P.e)))
    let res := extendPrimalNotMem P hw.2
    refine ⟨res.1, res.2.1, res.2.2.1, Submodule.span_mono ?_ hx⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castSucc i, res.2.1 i⟩
  · exact extendPrimalNotMem P hx

private noncomputable def extendDual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ Module.Finite ℝ X) {n : ℕ} (P : PartialBiorthogonal X n) (η : StrongDual ℝ X) :
    {P' : PartialBiorthogonal X (n + 1) //
      (∀ i : Fin n, P'.e (Fin.castSucc i) = P.e i) ∧
      (∀ i : Fin n, P'.eStar (Fin.castSucc i) = P.eStar i) ∧
      η ∈ Submodule.span ℝ (range P'.eStar)} := by
  classical
  by_cases hη : η ∈ Submodule.span ℝ (range P.eStar)
  · have : FiniteDimensional ℝ (Submodule.span ℝ (range P.e)) :=
      FiniteDimensional.span_of_finite ℝ (finite_range P.e)
    let hw := Classical.indefiniteDescription _
      (exists_notMem_of_not_finite hinf (Submodule.span ℝ (range P.e)))
    let res := extendPrimalNotMem P hw.2
    refine ⟨res.1, res.2.1, res.2.2.1, Submodule.span_mono ?_ hη⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castSucc i, res.2.2.1 i⟩
  · let proj : StrongDual ℝ X := ∑ i : Fin n, (η (P.e i)) • P.eStar i
    let ψ : StrongDual ℝ X := η - proj
    have hproj_mem : proj ∈ Submodule.span ℝ (range P.eStar) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ hη ((sub_eq_zero.mp h0).symm ▸ hproj_mem)
    have hex_w : ∃ w : X, ψ w = 1 := by
      obtain ⟨w₀, hw₀⟩ := DFunLike.ne_iff.mp hψ_ne
      have hw₀' : ψ w₀ ≠ 0 := hw₀
      exact ⟨(ψ w₀)⁻¹ • w₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀']⟩
    let hw := Classical.indefiniteDescription _ hex_w
    let w : X := hw.1
    have hψ_orth : ∀ j : Fin n, ψ (P.e j) = 0 := fun j ↦ by
      simp only [ψ, proj, sub_apply, sum_apply, smul_apply, P.apply_eq_ite, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
    let v : X := w - ∑ i : Fin n, (P.eStar i w) • P.e i
    have hψ_v : ψ v = 1 := by
      have hw1 : ψ w = 1 := hw.2
      simp only [v, map_sub, map_sum, map_smul, hψ_orth, smul_zero, Finset.sum_const_zero,
        sub_zero, hw1]
    have hv_orth : ∀ i : Fin n, P.eStar i v = 0 := fun i ↦ by
      simp only [v, map_sub, map_sum, map_smul, P.apply_eq_ite, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
    let P' : PartialBiorthogonal X (n + 1) :=
      { e := Fin.snoc P.e v
        eStar := Fin.snoc P.eStar ψ
        apply_same := Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]; exact hψ_v)
          (fun i ↦ by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact P.apply_same i)
        apply_ne := Fin.lastCases
          (Fin.lastCases (fun h ↦ (h rfl).elim)
            (fun j _ ↦ by rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hψ_orth j))
          (fun i ↦ Fin.lastCases (fun _ ↦ by rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hv_orth i)
            (fun j hij ↦ by
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact P.apply_ne i j (Fin.castSucc_inj.not.mp hij))) }
    refine ⟨P', fun i ↦ by simp [P'], fun i ↦ by simp [P'], ?_⟩
    have hψ_mem : ψ ∈ Submodule.span ℝ (range P'.eStar) :=
      Submodule.subset_span ⟨Fin.last n, by simp [P']⟩
    have hsub : range P.eStar ⊆ range P'.eStar := fun _ ⟨i, h⟩ ↦ ⟨Fin.castSucc i, by simp [P', h]⟩
    simpa only [ψ, sub_add_cancel] using
      Submodule.add_mem _ hψ_mem (Submodule.span_mono hsub hproj_mem)

private theorem separableSpace_of_separableSpace_strongDual {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SeparableSpace (StrongDual ℝ F)] :
    SeparableSpace F := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense (StrongDual ℝ F)
  have hpick : ∀ Φ : StrongDual ℝ F, ∃ f : F, ‖f‖ ≤ 1 ∧ (1 / 2 : ℝ) * ‖Φ‖ ≤ |Φ f| := by
    intro Φ
    by_cases hΦ : Φ = 0
    · exact ⟨0, by simp, by simp [hΦ]⟩
    · by_contra! hno
      have hpos : 0 < ‖Φ‖ := norm_pos_iff.mpr hΦ
      have hle : ‖Φ‖ ≤ (1 / 2 : ℝ) * ‖Φ‖ := by
        refine ContinuousLinearMap.opNorm_le_bound Φ (by positivity) fun f ↦ ?_
        by_cases hf : f = 0
        · simp [hf]
        · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
          have hunit : ‖‖f‖⁻¹ • f‖ ≤ 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hf_pos.ne']
          have hlt := hno (‖f‖⁻¹ • f) hunit
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hf_pos)] at hlt
          rw [Real.norm_eq_abs]
          exact ((inv_mul_lt_iff₀ hf_pos).mp hlt).le.trans (by rw [mul_comm])
      linarith
  choose pick hpick_norm hpick_val using hpick
  refine separableSpace_of_countable_dense_span (hD_cnt.image pick) ?_
  by_contra hne
  have hss : ((Submodule.span ℝ (pick '' D)).topologicalClosure : Set F) ⊂ univ :=
    ssubset_univ_iff.mpr fun heq ↦ hne (SetLike.ext' heq)
  obtain ⟨f₀, _, hf₀⟩ := exists_of_ssubset hss
  obtain ⟨Ψ₀, hΨ₀_zero, hΨ₀_f₀⟩ := exists_strongDual_eq_one_of_notMem_closed
    (Submodule.span ℝ (pick '' D)).isClosed_topologicalClosure hf₀
  have hΨ₀_ne : Ψ₀ ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hΨ₀_f₀, h0, zero_apply])
  let g : StrongDual ℝ F := ‖Ψ₀‖⁻¹ • Ψ₀
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΨ₀_ne)]
  obtain ⟨Φ, hΦD, hΦ_dist⟩ := Metric.mem_closure_iff.mp (hD_dense g) (1 / 4 : ℝ) (by norm_num)
  rw [dist_eq_norm] at hΦ_dist
  have hΦ_norm : (3 / 4 : ℝ) ≤ ‖Φ‖ := by
    have htri := norm_sub_norm_le g Φ
    rw [hg_norm] at htri
    linarith
  have hval_ge : (3 / 8 : ℝ) ≤ |Φ (pick Φ)| :=
    (by linarith : (3 / 8 : ℝ) ≤ (1 / 2 : ℝ) * ‖Φ‖).trans (hpick_val Φ)
  have hg_pick : g (pick Φ) = 0 := by
    have hmem : pick Φ ∈ (Submodule.span ℝ (pick '' D)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Φ, hΦD, rfl⟩)
    simp [g, hΨ₀_zero (pick Φ) hmem]
  have hval_le : |Φ (pick Φ)| ≤ ‖g - Φ‖ := by
    have heq : Φ (pick Φ) = -(g - Φ) (pick Φ) := by simp [hg_pick]
    rw [heq, abs_neg, ← Real.norm_eq_abs]
    exact ((g - Φ).le_opNorm (pick Φ)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hpick_norm Φ))
  linarith

/-- **Markushevich's Existence Theorem for Reflexive Separable Infinite-Dimensional Spaces.**
Every infinite-dimensional separable reflexive real normed space `X` admits an indexed sequence
`e : ℕ → X` and continuous biorthogonal functionals `eStar : ℕ → StrongDual ℝ X` forming a
Markushevich basis (`NormedSpace.IsMarkushevichBasis e eStar`) whose dual linear span is also
norm-dense in `StrongDual ℝ X` (`NormedSpace.IsFundamental ℝ eStar`). -/
theorem exists_isMarkushevichBasis_of_reflexive {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [SeparableSpace X]
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hinf : ¬ Module.Finite ℝ X) :
    ∃ (e : ℕ → X) (eStar : ℕ → StrongDual ℝ X),
      NormedSpace.IsMarkushevichBasis e eStar ∧ NormedSpace.IsFundamental ℝ eStar := by
  have : SeparableSpace (StrongDual ℝ (StrongDual ℝ X)) :=
    hrefl.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual ℝ X).continuous
  have : SeparableSpace (StrongDual ℝ X) := separableSpace_of_separableSpace_strongDual
  let u : ℕ → X := denseSeq X
  have hu_dense : DenseRange u := denseRange_denseSeq X
  let φ : ℕ → StrongDual ℝ X := denseSeq (StrongDual ℝ X)
  have hφ_dense : DenseRange φ := denseRange_denseSeq (StrongDual ℝ X)
  let step : ∀ (n : ℕ) (P : PartialBiorthogonal X n),
      {P' : PartialBiorthogonal X (n + 1) //
        (∀ i : Fin n, P'.e (Fin.castSucc i) = P.e i) ∧
        (∀ i : Fin n, P'.eStar (Fin.castSucc i) = P.eStar i) ∧
        (n % 2 = 0 → u (n / 2) ∈ Submodule.span ℝ (range P'.e)) ∧
        (n % 2 ≠ 0 → φ (n / 2) ∈ Submodule.span ℝ (range P'.eStar))} := fun n P ↦
    if hn : n % 2 = 0 then
      let res := extendPrimal hinf P (u (n / 2))
      ⟨res.1, res.2.1, res.2.2.1, fun _ ↦ res.2.2.2, fun hne ↦ (hne hn).elim⟩
    else
      let res := extendDual hinf P (φ (n / 2))
      ⟨res.1, res.2.1, res.2.2.1, fun heq ↦ (hn heq).elim, fun _ ↦ res.2.2.2⟩
  let chain : ∀ n : ℕ, PartialBiorthogonal X n :=
    Nat.rec ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ fun n P ↦ (step n P).1
  let e : ℕ → X := fun k ↦ (chain (k + 1)).e (Fin.last k)
  let eStar : ℕ → StrongDual ℝ X := fun k ↦ (chain (k + 1)).eStar (Fin.last k)
  have hchain_e : ∀ (n : ℕ) (i : Fin n), (chain n).e i = e i.1 := by
    intro n
    induction n with
    | zero => exact fun i ↦ i.elim0
    | succ n ih =>
      refine Fin.lastCases rfl fun i ↦ ?_
      change ((step n (chain n)).1).e (Fin.castSucc i) = e (Fin.castSucc i).1
      rw [(step n (chain n)).2.1 i, ih i, Fin.val_castSucc]
  have hchain_eStar : ∀ (n : ℕ) (i : Fin n), (chain n).eStar i = eStar i.1 := by
    intro n
    induction n with
    | zero => exact fun i ↦ i.elim0
    | succ n ih =>
      refine Fin.lastCases rfl fun i ↦ ?_
      change ((step n (chain n)).1).eStar (Fin.castSucc i) = eStar (Fin.castSucc i).1
      rw [(step n (chain n)).2.2.1 i, ih i, Fin.val_castSucc]
  have hbio : NormedSpace.IsBiorthogonal e eStar := by
    rw [NormedSpace.isBiorthogonal_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · exact (chain (i + 1)).apply_same (Fin.last i)
    · let N : ℕ := max i j + 1
      let i' : Fin N := ⟨i, by omega⟩
      let j' : Fin N := ⟨j, by omega⟩
      have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.val h)
      rw [← hchain_eStar N i', ← hchain_e N j']
      exact (chain N).apply_ne i' j' hne
  have hu_mem : ∀ m : ℕ, u m ∈ Submodule.span ℝ (range e) := fun m ↦ by
    have hm_step : u m ∈ Submodule.span ℝ (range (chain (2 * m + 1)).e) := by
      simpa [chain] using (step (2 * m) (chain (2 * m))).2.2.2.1 (by omega)
    refine Submodule.span_mono ?_ hm_step
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, (hchain_e (2 * m + 1) i).symm⟩
  have hφ_mem : ∀ m : ℕ, φ m ∈ Submodule.span ℝ (range eStar) := fun m ↦ by
    have hm_step : φ m ∈ Submodule.span ℝ (range (chain (2 * m + 2)).eStar) := by
      have hdiv : (2 * m + 1) / 2 = m := by omega
      have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      have hraw := (step (2 * m + 1) (chain (2 * m + 1))).2.2.2.2 hmod
      simpa only [hdiv] using hraw
    refine Submodule.span_mono ?_ hm_step
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, (hchain_eStar (2 * m + 2) i).symm⟩
  have hfund_e : NormedSpace.IsFundamental ℝ e := by
    rw [NormedSpace.isFundamental_iff, ← Submodule.dense_iff_topologicalClosure_eq_top,
      dense_iff_closure_eq]
    refine eq_univ_of_subset (closure_minimal ?_ isClosed_closure) hu_dense.closure_eq
    rintro _ ⟨m, rfl⟩
    exact subset_closure (hu_mem m)
  have hfund_eStar : NormedSpace.IsFundamental ℝ eStar := by
    rw [NormedSpace.isFundamental_iff, ← Submodule.dense_iff_topologicalClosure_eq_top,
      dense_iff_closure_eq]
    refine eq_univ_of_subset (closure_minimal ?_ isClosed_closure) hφ_dense.closure_eq
    rintro _ ⟨m, rfl⟩
    exact subset_closure (hφ_mem m)
  exact ⟨e, eStar, NormedSpace.isMarkushevichBasis_iff.mpr
    ⟨hbio, hfund_e, isTotalDual_of_isFundamental hfund_eStar⟩, hfund_eStar⟩

end MarkushevichExistence

/-! ### Part 2: Fountain coordinate lines, prefix subspaces, and closed tail subspaces -/

section FountainSubspaces

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The `j`-th coordinate line `X_j = ℝ ∙ e j` associated with a sequence `e : ℕ → X`. -/
def fountainLine (e : ℕ → X) (j : ℕ) : Submodule ℝ X := ℝ ∙ e j

/-- Definitional equality for `PaperLib.CalculusOfVariations.fountainLine`. -/
theorem fountainLine_def (e : ℕ → X) (j : ℕ) : fountainLine e j = (ℝ ∙ e j) := by rfl

@[grind =] theorem mem_fountainLine_iff {e : ℕ → X} {j : ℕ} {x : X} :
    x ∈ fountainLine e j ↔ ∃ c : ℝ, c • e j = x := by
  exact Submodule.mem_span_singleton

/-- The basis vector `e j` belongs to `PaperLib.CalculusOfVariations.fountainLine e j`. -/
theorem self_mem_fountainLine (e : ℕ → X) (j : ℕ) : e j ∈ fountainLine e j :=
  Submodule.mem_span_singleton_self (e j)

/-- Under continuous biorthogonality, each coordinate line `fountainLine e j` has dimension `1`. -/
theorem finrank_fountainLine {e : ℕ → X} {eStar : ℕ → StrongDual ℝ X}
    (hbio : NormedSpace.IsBiorthogonal e eStar) (j : ℕ) :
    Module.finrank ℝ (fountainLine e j) = 1 :=
  finrank_span_singleton (hbio.toModule.ne_zero_left j)

/-- The `j`-th finite-dimensional prefix subspace `Y_j = span ℝ {e 0, …, e j}`. -/
def fountainPrefix (e : ℕ → X) (j : ℕ) : Submodule ℝ X := Submodule.span ℝ (e '' Iic j)

/-- Definitional equality for `PaperLib.CalculusOfVariations.fountainPrefix`. -/
theorem fountainPrefix_def (e : ℕ → X) (j : ℕ) :
    fountainPrefix e j = Submodule.span ℝ (e '' Iic j) := by rfl

/-- At `j = 0`, `fountainPrefix e 0` coincides with `fountainLine e 0`. -/
@[simp, grind =] theorem fountainPrefix_zero (e : ℕ → X) :
    fountainPrefix e 0 = fountainLine e 0 := by
  have h0 : Iic (0 : ℕ) = {0} := by ext k; simp
  rw [fountainPrefix_def, fountainLine_def, h0, image_singleton]

/-- Stepwise direct-sum decomposition `Y_{j+1} = Y_j ⊔ X_{j+1}`. -/
theorem fountainPrefix_succ (e : ℕ → X) (j : ℕ) :
    fountainPrefix e (j + 1) = fountainPrefix e j ⊔ fountainLine e (j + 1) := by
  have hiic : Iic (j + 1) = Iic j ∪ {j + 1} := by
    ext k
    simp only [mem_Iic, mem_union, mem_singleton_iff]
    omega
  rw [fountainPrefix_def, fountainPrefix_def, fountainLine_def, hiic, image_union, image_singleton,
    Submodule.span_union]

/-- Every coordinate line `fountainLine e i` with `i ≤ j` lies in `fountainPrefix e j`. -/
theorem fountainLine_le_fountainPrefix {e : ℕ → X} {i j : ℕ} (hij : i ≤ j) :
    fountainLine e i ≤ fountainPrefix e j := by
  rw [fountainLine_def, Submodule.span_singleton_le_iff_mem]
  exact Submodule.subset_span ⟨i, hij, rfl⟩

/-- Monotonicity of `PaperLib.CalculusOfVariations.fountainPrefix` in the truncation index `j`.
-/
theorem fountainPrefix_mono {e : ℕ → X} {i j : ℕ} (hij : i ≤ j) :
    fountainPrefix e i ≤ fountainPrefix e j :=
  Submodule.span_mono (image_mono (Iic_subset_Iic.mpr hij))

/-- Every prefix subspace `PaperLib.CalculusOfVariations.fountainPrefix e j` is finite-dimensional
over `ℝ`. -/
instance instFiniteDimensionalFountainPrefix (e : ℕ → X) (j : ℕ) :
    FiniteDimensional ℝ (fountainPrefix e j) :=
  FiniteDimensional.span_of_finite ℝ ((finite_Iic j).image e)

/-- Under continuous biorthogonality, `fountainPrefix e j` has exact dimension `j + 1`. -/
theorem finrank_fountainPrefix {e : ℕ → X} {eStar : ℕ → StrongDual ℝ X}
    (hbio : NormedSpace.IsBiorthogonal e eStar) (j : ℕ) :
    Module.finrank ℝ (fountainPrefix e j) = j + 1 := by
  let v : Fin (j + 1) → X := fun i ↦ e i.1
  have hv_lin : LinearIndependent ℝ v :=
    hbio.toModule.linearIndependent_left.comp Fin.val Fin.val_injective
  have hrange : range v = e '' Iic j := by
    ext x
    simp only [v, mem_range, mem_image, mem_Iic]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, Nat.lt_succ_iff.mp i.2, hi⟩,
      fun ⟨k, hk, hx⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hx⟩⟩
  rw [fountainPrefix_def, ← hrange, finrank_span_eq_card hv_lin, Fintype.card_fin]

/-- The `j`-th closed tail subspace `Z_j = closure (span ℝ {e k : k ≥ j})`. -/
def fountainTail (e : ℕ → X) (j : ℕ) : Submodule ℝ X :=
  (Submodule.span ℝ (e '' Ici j)).topologicalClosure

/-- Definitional equality for `PaperLib.CalculusOfVariations.fountainTail`. -/
theorem fountainTail_def (e : ℕ → X) (j : ℕ) :
    fountainTail e j = (Submodule.span ℝ (e '' Ici j)).topologicalClosure := by rfl

/-- Every tail subspace `PaperLib.CalculusOfVariations.fountainTail e j` is closed in `X`. -/
theorem isClosed_fountainTail (e : ℕ → X) (j : ℕ) :
    IsClosed (fountainTail e j : Set X) :=
  (Submodule.span ℝ (e '' Ici j)).isClosed_topologicalClosure

/-- Every vector `e k` with `j ≤ k` belongs to `PaperLib.CalculusOfVariations.fountainTail e j`.
-/
theorem self_mem_fountainTail {e : ℕ → X} {j k : ℕ} (hjk : j ≤ k) :
    e k ∈ fountainTail e j :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hjk, rfl⟩)

/-- Every coordinate line `fountainLine e k` with `j ≤ k` is contained in `fountainTail e j`. -/
theorem fountainLine_le_fountainTail {e : ℕ → X} {j k : ℕ} (hjk : j ≤ k) :
    fountainLine e k ≤ fountainTail e j := by
  rw [fountainLine_def, Submodule.span_singleton_le_iff_mem]
  exact self_mem_fountainTail hjk

/-- Antitonicity of `PaperLib.CalculusOfVariations.fountainTail`: `i ≤ j` implies `Z_j ≤ Z_i`. -/
theorem fountainTail_anti {e : ℕ → X} {i j : ℕ} (hij : i ≤ j) :
    fountainTail e j ≤ fountainTail e i :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono (Ici_subset_Ici.mpr hij)))

/-- When `e` is fundamental (`NormedSpace.IsFundamental ℝ e`), `fountainTail e 0 = ⊤`. -/
theorem fountainTail_zero_of_isFundamental {e : ℕ → X}
    (hfund : NormedSpace.IsFundamental ℝ e) : fountainTail e 0 = ⊤ := by
  have h0 : e '' Ici 0 = range e := by simp
  rw [fountainTail_def, h0, NormedSpace.isFundamental_iff.mp hfund]

/-- **Hahn--Banach Tail Annihilator Identity.**
For any continuous biorthogonal system `(e, eStar)` with fundamental primal sequence
(`NormedSpace.IsFundamental ℝ e`), a vector `x : X` belongs to the closed tail subspace
`fountainTail e j` if and only if `eStar i x = 0` for all `i < j`. -/
theorem mem_fountainTail_iff {e : ℕ → X} {eStar : ℕ → StrongDual ℝ X}
    (hbio : NormedSpace.IsBiorthogonal e eStar) (hfund : NormedSpace.IsFundamental ℝ e)
    {j : ℕ} {x : X} :
    x ∈ fountainTail e j ↔ ∀ i < j, eStar i x = 0 := by
  refine ⟨fun hx i hij ↦ ?_, fun hzero ↦ ?_⟩
  · have hle : Submodule.span ℝ (e '' Ici j) ≤ LinearMap.ker (eStar i : X →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hjk, rfl⟩
      exact hbio.apply_ne (Nat.ne_of_lt (lt_of_lt_of_le hij hjk))
    exact Submodule.topologicalClosure_minimal _ hle (eStar i).isClosed_ker hx
  · by_contra hx
    obtain ⟨ψ, hψ_tail, hψ_x⟩ :=
      exists_strongDual_eq_one_of_notMem_closed (isClosed_fountainTail e j) hx
    let Φ : StrongDual ℝ X := ψ - ∑ i ∈ Finset.range j, (ψ (e i)) • eStar i
    have hΦ_e : ∀ k : ℕ, Φ (e k) = 0 := fun k ↦ by
      simp only [Φ, sub_apply, sum_apply, smul_apply, hbio.apply_eq_ite, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
      by_cases hkj : k < j
      · simp [hkj]
      · simp [hkj, hψ_tail (e k) (self_mem_fountainTail (not_lt.mp hkj))]
    have hle : Submodule.span ℝ (range e) ≤ LinearMap.ker (Φ : X →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hΦ_e k
    have htop : (⊤ : Submodule ℝ X) ≤ LinearMap.ker (Φ : X →ₗ[ℝ] ℝ) := by
      rw [← NormedSpace.isFundamental_iff.mp hfund]
      exact Submodule.topologicalClosure_minimal _ hle Φ.isClosed_ker
    have hΦ_x : Φ x = 0 := htop Submodule.mem_top
    have hΦ_eval : Φ x = 1 := by
      simp only [Φ, sub_apply, sum_apply, smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [hzero i (Finset.mem_range.mp hi), mul_zero],
        sub_zero, hψ_x]
    linarith

/-- Algebraic and topological complementation `Y_j ⊕ Z_{j+1} = X` for any fundamental continuous
biorthogonal sequence `(e, eStar)`. -/
theorem isCompl_fountainPrefix_fountainTail {e : ℕ → X} {eStar : ℕ → StrongDual ℝ X}
    (hbio : NormedSpace.IsBiorthogonal e eStar) (hfund : NormedSpace.IsFundamental ℝ e) (j : ℕ) :
    IsCompl (fountainPrefix e j) (fountainTail e (j + 1)) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro x ⟨hx_pre, hx_tail⟩
    have hzero : ∀ i ≤ j, eStar i x = 0 := fun i hij ↦
      (mem_fountainTail_iff hbio hfund).mp hx_tail i (Nat.lt_succ_of_le hij)
    let P : X →ₗ[ℝ] X := ∑ i ∈ Finset.range (j + 1), (eStar i : X →ₗ[ℝ] ℝ).smulRight (e i)
    have hP_id : ∀ y ∈ fountainPrefix e j, P y = y := by
      intro y hy
      refine Submodule.span_induction ?_ (by simp [P])
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb])
        (fun c a _ ha ↦ by rw [map_smul, ha]) hy
      rintro _ ⟨k, hkj, rfl⟩
      simp only [P, LinearMap.sum_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
        hbio.apply_eq_ite, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_range,
        Nat.lt_succ_of_le hkj, ↓reduceIte]
    have hPx : P x = 0 := by
      simp only [P, LinearMap.sum_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [hzero i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), zero_smul]
    exact (hP_id x hx_pre).symm.trans hPx
  · rw [eq_top_iff]
    intro x _
    let p : X := ∑ i ∈ Finset.range (j + 1), (eStar i x) • e i
    have hp : p ∈ fountainPrefix e j :=
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), rfl⟩)
    have hq : x - p ∈ fountainTail e (j + 1) := by
      rw [mem_fountainTail_iff hbio hfund]
      intro i hi
      simp only [p, map_sub, map_sum, map_smul, hbio.apply_eq_ite, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_range, hi, ↓reduceIte, sub_self]
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hp hq

/-- For every `0 ≤ r` and every continuous biorthogonal sequence `(e, eStar)`, the tail sphere
`{u : X | u ∈ fountainTail e j ∧ ‖u‖ = r}` is nonempty. -/
theorem nonempty_fountainTail_norm_eq {e : ℕ → X} {eStar : ℕ → StrongDual ℝ X}
    (hbio : NormedSpace.IsBiorthogonal e eStar) (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    {u : X | u ∈ fountainTail e j ∧ ‖u‖ = r}.Nonempty := by
  have hpos : 0 < ‖e j‖ := hbio.norm_pos_left j
  refine ⟨(r / ‖e j‖) • e j, (fountainTail e j).smul_mem _ (self_mem_fountainTail le_rfl), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ r hpos.ne']

end Seminormed

end FountainSubspaces

/-! ### Part 3: Borsuk--Ulam Fountain intersection lemma -/

section FountainIntersection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Borsuk--Ulam Fountain Intersection Lemma.**
Let `(e, eStar)` be a continuous biorthogonal system with `NormedSpace.IsFundamental ℝ e` in a real
normed space `X`. For every `j : ℕ`, radii `0 < γ < ρ`, and odd boundary-preserving map
`g ∈ oddBoundaryMapSpace (fountainPrefix e j) ρ`, there exists a point
`x : Metric.closedBall (0 : fountainPrefix e j) ρ` such that `g x ∈ fountainTail e j` and
`‖g x‖ = γ`. -/
theorem exists_mem_fountainTail_and_norm_eq {e : ℕ → X} {eStar : ℕ → StrongDual ℝ X}
    (hbio : NormedSpace.IsBiorthogonal e eStar) (hfund : NormedSpace.IsFundamental ℝ e)
    (j : ℕ) {γ ρ : ℝ} (hγ : 0 < γ) (hγρ : γ < ρ)
    {g : C(closedBall (0 : fountainPrefix e j) ρ, X)}
    (hg : g ∈ oddBoundaryMapSpace (fountainPrefix e j) ρ) :
    ∃ x : closedBall (0 : fountainPrefix e j) ρ, g x ∈ fountainTail e j ∧ ‖g x‖ = γ := by
  let V : Submodule ℝ X := fountainPrefix e j
  have hρ_pos : 0 < ρ := hγ.trans hγρ
  let U : Set V := {v : V | ∃ hv : v ∈ closedBall (0 : V) ρ, ‖g ⟨v, hv⟩‖ < γ}
  have hU_sub_ball : U ⊆ ball (0 : V) ρ := by
    rintro v ⟨hv, hlt⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv) fun heq ↦ ?_
    have hbdry : g ⟨v, hv⟩ = (v : X) := hg.2 ⟨v, hv⟩ heq
    have hnv : ‖(v : X)‖ = ‖v‖ := rfl
    rw [hbdry, hnv, heq] at hlt
    exact hγρ.not_gt hlt
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro v ⟨hv_cb, hv_lt⟩
    obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
      Metric.isOpen_iff.mp isOpen_ball v (hU_sub_ball ⟨hv_cb, hv_lt⟩)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
      Metric.eventually_nhds_iff.mp (g.continuous.norm.continuousAt.eventually (gt_mem_nhds hv_lt))
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun w hw ↦ ?_⟩
    have hw_cb : w ∈ closedBall (0 : V) ρ :=
      ball_subset_closedBall (hr₁_ball (Metric.ball_subset_ball (min_le_left _ _) hw))
    exact ⟨hw_cb, hr₂ (y := ⟨w, hw_cb⟩) ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))⟩
  have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset hU_sub_ball
  have hU_symm : ∀ v ∈ U, -v ∈ U := by
    rintro v ⟨hv, hlt⟩
    have hnv : -v ∈ closedBall (0 : V) ρ := by
      simpa only [mem_closedBall_zero_iff, norm_neg] using hv
    refine ⟨hnv, ?_⟩
    have heq : (⟨-v, hnv⟩ : closedBall (0 : V) ρ) = negClosedBall V ρ ⟨v, hv⟩ := rfl
    rw [heq, hg.1 ⟨v, hv⟩, norm_neg]
    exact hlt
  have h0U : (0 : V) ∈ U := ⟨mem_closedBall_self hρ_pos.le, by
    rw [map_zero_of_mem_oddBoundaryMapSpace hρ_pos.le hg, norm_zero]; exact hγ⟩
  have hfr_sub_cb : frontier U ⊆ closedBall (0 : V) ρ :=
    frontier_subset_closure.trans ((closure_mono hU_sub_ball).trans closure_ball_subset_closedBall)
  have hfr_norm : ∀ v (hv : v ∈ frontier U), ‖g ⟨v, hfr_sub_cb hv⟩‖ = γ := by
    intro v hv
    have hv_cb := hfr_sub_cb hv
    have hnotU : v ∉ U := by simpa only [hU_open.interior_eq] using hv.2
    have hge : γ ≤ ‖g ⟨v, hv_cb⟩‖ := by
      by_contra hlt
      exact hnotU ⟨hv_cb, not_le.mp hlt⟩
    have hle : ‖g ⟨v, hv_cb⟩‖ ≤ γ := by
      by_contra hgt
      have hgt' : γ < ‖g ⟨v, hv_cb⟩‖ := not_le.mp hgt
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
        (g.continuous.norm.continuousAt.eventually (lt_mem_nhds hgt'))
      obtain ⟨w, ⟨hw_cb, hw_lt⟩, hw_dist⟩ := Metric.mem_closure_iff.mp hv.1 r hr_pos
      linarith [hr (y := ⟨w, hw_cb⟩) (by rwa [dist_comm])]
    exact le_antisymm hle hge
  classical
  let f : V → (Fin j → ℝ) := fun v ↦
    if hv : v ∈ closedBall (0 : V) ρ then fun i : Fin j ↦ eStar i.1 (g ⟨v, hv⟩) else 0
  have hf_eq : ∀ v (hv : v ∈ closedBall (0 : V) ρ),
      f v = fun i : Fin j ↦ eStar i.1 (g ⟨v, hv⟩) := fun v hv ↦
    dite_eq_left_of_eq_true (eq_true hv)
  have hf_cont : ContinuousOn f (frontier U) := by
    refine continuousOn_pi.mpr fun i ↦ Metric.continuousOn_iff.mpr fun v hv ε hε ↦ ?_
    have hcont_i : Continuous (fun x : closedBall (0 : V) ρ ↦ eStar i.1 (g x)) :=
      (eStar i.1).continuous.comp g.continuous
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hcont_i ⟨v, hfr_sub_cb hv⟩ ε hε
    refine ⟨δ, hδ_pos, fun w hw hdist ↦ ?_⟩
    rw [hf_eq v (hfr_sub_cb hv), hf_eq w (hfr_sub_cb hw)]
    exact hδ ⟨w, hfr_sub_cb hw⟩ hdist
  have hf_odd : ∀ v ∈ frontier U, f (-v) = -f v := fun v hv ↦ by
    have hv_cb := hfr_sub_cb hv
    have hnv_cb : -v ∈ closedBall (0 : V) ρ := by
      simpa only [mem_closedBall_zero_iff, norm_neg] using hv_cb
    rw [hf_eq (-v) hnv_cb, hf_eq v hv_cb]
    ext i
    have heq : (⟨-v, hnv_cb⟩ : closedBall (0 : V) ρ) = negClosedBall V ρ ⟨v, hv_cb⟩ := rfl
    have hodd : g (negClosedBall V ρ ⟨v, hv_cb⟩) = -g ⟨v, hv_cb⟩ := hg.1 ⟨v, hv_cb⟩
    rw [heq, hodd, map_neg, Pi.neg_apply]
  have hdim_lt : j < Module.finrank ℝ V := by
    rw [finrank_fountainPrefix hbio j]
    omega
  obtain ⟨v₀, hv₀_fr, hv₀_zero⟩ := borsuk_no_odd_map_frontier_of_finrank_lt
    hU_open hU_bdd hU_symm h0U hdim_lt hf_cont hf_odd
  let x₀ : closedBall (0 : V) ρ := ⟨v₀, hfr_sub_cb hv₀_fr⟩
  refine ⟨x₀, (mem_fountainTail_iff hbio hfund).mpr fun i hij ↦ ?_, hfr_norm v₀ hv₀_fr⟩
  have hval := congrFun hv₀_zero ⟨i, hij⟩
  rwa [hf_eq v₀ (hfr_sub_cb hv₀_fr), Pi.zero_apply] at hval

end FountainIntersection

/-! ### Part 4: Compact-operator tail vanishing along Markushevich bases -/

section CompactOperatorTailVanishing

private lemma bddAbove_norm_image_fountainTail_unit {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (e : ℕ → X) (j : ℕ) :
    BddAbove ((fun u ↦ ‖T u‖) '' {u : X | u ∈ fountainTail e j ∧ ‖u‖ = 1}) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨u, ⟨_, hu1⟩, rfl⟩
  exact (T.le_opNorm u).trans_eq (by rw [hu1, mul_one])

private lemma norm_le_sSup_fountainTail_mul {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {e : ℕ → X} {eStar : ℕ → StrongDual ℝ X}
    (hbio : NormedSpace.IsBiorthogonal e eStar) (T : X →L[ℝ] Y) (j : ℕ) :
    let β := sSup ((fun u ↦ ‖T u‖) '' {u : X | u ∈ fountainTail e j ∧ ‖u‖ = 1})
    0 ≤ β ∧ ∀ u ∈ fountainTail e j, ‖T u‖ ≤ β * ‖u‖ := by
  intro β
  have hbdd := bddAbove_norm_image_fountainTail_unit T e j
  obtain ⟨u₀, hu₀⟩ := nonempty_fountainTail_norm_eq hbio j zero_le_one
  have hβ_nn : 0 ≤ β :=
    (norm_nonneg (T u₀)).trans (le_csSup hbdd (mem_image_of_mem (fun u ↦ ‖T u‖) hu₀))
  refine ⟨hβ_nn, fun u hu ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · have hTu : ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
    rw [← hu0] at hTu ⊢
    linarith [norm_nonneg (T u)]
  · let w : X := ‖u‖⁻¹ • u
    have hw_mem : w ∈ {v : X | v ∈ fountainTail e j ∧ ‖v‖ = 1} :=
      ⟨(fountainTail e j).smul_mem _ hu, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']⟩
    have hw_le : ‖T w‖ ≤ β := le_csSup hbdd (mem_image_of_mem (fun v ↦ ‖T v‖) hw_mem)
    have hTw : ‖T w‖ = ‖u‖⁻¹ * ‖T u‖ := by
      simp only [w, map_smul, norm_smul, norm_inv, norm_norm]
    rw [hTw, inv_mul_le_iff₀ hu_pos, mul_comm] at hw_le
    exact hw_le

/-- **Compact-Operator Tail Vanishing Lemma along a Markushevich Basis.**
Let `X` be a reflexive real normed space (`Surjective (NormedSpace.inclusionInDoubleDual ℝ X)`)
equipped with a Markushevich basis `(e, eStar)`, let `Y` be a real seminormed space, and let
`T : X →L[ℝ] Y` be a compact operator (`IsCompactOperator T`). Setting
`β j := sSup ((fun u ↦ ‖T u‖) '' {u : X | u ∈ fountainTail e j ∧ ‖u‖ = 1})`, one has `0 ≤ β j` and
`∀ u ∈ fountainTail e j, ‖T u‖ ≤ β j * ‖u‖` for every `j : ℕ`, and `Tendsto β atTop (𝓝 0)`. -/
theorem tendsto_sSup_norm_compactOperator_fountainTail
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {e : ℕ → X} {eStar : ℕ → StrongDual ℝ X}
    (hm : NormedSpace.IsMarkushevichBasis e eStar)
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) :
    let β : ℕ → ℝ := fun j ↦ sSup ((fun u ↦ ‖T u‖) '' {u : X | u ∈ fountainTail e j ∧ ‖u‖ = 1})
    (∀ j, 0 ≤ β j) ∧ (∀ j, ∀ u ∈ fountainTail e j, ‖T u‖ ≤ β j * ‖u‖) ∧
      Tendsto β atTop (𝓝 0) := by
  intro β
  have hbase := fun j ↦ norm_le_sSup_fountainTail_mul hm.isBiorthogonal T j
  refine ⟨fun j ↦ (hbase j).1, fun j ↦ (hbase j).2, ?_⟩
  have hanti : Antitone β := fun i j hij ↦ by
    refine csSup_le_csSup (bddAbove_norm_image_fountainTail_unit T e i)
      ((nonempty_fountainTail_norm_eq hm.isBiorthogonal j zero_le_one).image _) ?_
    exact image_mono fun u ⟨hu_tail, hu1⟩ ↦ ⟨fountainTail_anti hij hu_tail, hu1⟩
  rw [Metric.tendsto_atTop]
  by_contra! hnot
  obtain ⟨ε, hε_pos, hε_seq⟩ := hnot
  have hge_all : ∀ j : ℕ, ε ≤ β j := fun j ↦ by
    obtain ⟨k, hjk, hk⟩ := hε_seq j
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbase k).1] at hk
    exact hk.trans (hanti hjk)
  have hex_u : ∀ j : ℕ, ∃ u : X, u ∈ fountainTail e j ∧ ‖u‖ = 1 ∧ ε / 2 < ‖T u‖ := fun j ↦ by
    have hlt : ε / 2 < β j := (half_lt_self hε_pos).trans_le (hge_all j)
    obtain ⟨_, ⟨u, ⟨hu_tail, hu1⟩, rfl⟩, hu_gt⟩ := exists_lt_of_lt_csSup
      ((nonempty_fountainTail_norm_eq hm.isBiorthogonal j zero_le_one).image _) hlt
    exact ⟨u, hu_tail, hu1, hu_gt⟩
  choose u hu_tail hu_norm hu_gt using hex_u
  have hweak_ball : IsCompact (toWeakSpace ℝ X '' closedBall (0 : X) 1) :=
    isCompact_toWeakSpace_closedBall hrefl 0 1
  have hu_cb : ∀ j : ℕ, toWeakSpace ℝ X (u j) ∈ toWeakSpace ℝ X '' closedBall (0 : X) 1 :=
    fun j ↦ mem_image_of_mem _ (by simp [hu_norm j])
  obtain ⟨_, ⟨w, _, rfl⟩, φ₁, hφ₁, hweak_lim⟩ :=
    isSeqCompact_toWeakSpace_of_isCompact hweak_ball hu_cb
  have hw_eval : ∀ ψ : StrongDual ℝ X, Tendsto (fun n ↦ ψ (u (φ₁ n))) atTop (𝓝 (ψ w)) :=
    fun ψ ↦ ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip ψ).tendsto _).comp hweak_lim
  have hw_zero : w = 0 := by
    refine (NormedSpace.isTotalDual_iff.mp hm.isTotalDual) w fun i ↦ ?_
    have hev : (fun _ : ℕ ↦ (0 : ℝ)) =ᶠ[atTop] fun n ↦ eStar i (u (φ₁ n)) := by
      filter_upwards [eventually_gt_atTop i] with n hn
      exact ((mem_fountainTail_iff hm.isBiorthogonal hm.isFundamental).mp
        (hu_tail (φ₁ n)) i (hn.trans_le (hφ₁.id_le n))).symm
    exact tendsto_nhds_unique (hw_eval (eStar i)) (tendsto_const_nhds.congr' hev)
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    (show IsCompactOperator (T : X →ₗ[ℝ] Y) from hT).image_closedBall_subset_compact
      (𝕜₁ := ℝ) (σ₁₂ := RingHom.id ℝ) 1
  have hTu_K : ∀ n : ℕ, T (u (φ₁ n)) ∈ K := fun n ↦
    hK_sub (mem_image_of_mem _ (by simp [hu_norm (φ₁ n)]))
  obtain ⟨y, _, φ₂, hφ₂, hy_lim⟩ := hK_comp.isSeqCompact hTu_K
  have hy_norm_zero : ‖y‖ = 0 := by
    by_contra hy_ne
    have hy_not_cb : y ∉ closedBall (0 : Y) 0 := by
      simp [lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy_ne)]
    obtain ⟨η, c, hηy, hη_cb⟩ :=
      geometric_hahn_banach_point_closed (convex_closedBall (0 : Y) 0) isClosed_closedBall hy_not_cb
    have hc_neg : c < 0 := by simpa using hη_cb 0 (mem_closedBall_self le_rfl)
    have hηy_ne : η y ≠ 0 := by linarith
    have hlim₁ : Tendsto (fun n ↦ η (T (u (φ₁ (φ₂ n))))) atTop (𝓝 (η y)) := by
      simpa only [Function.comp_def] using (η.continuous.tendsto y).comp hy_lim
    have hlim₂ : Tendsto (fun n ↦ (η.comp T) (u (φ₁ (φ₂ n)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hw_zero, map_zero] using
        (hw_eval (η.comp T)).comp hφ₂.tendsto_atTop
    exact hηy_ne (tendsto_nhds_unique hlim₁ hlim₂)
  have hnorm_lim : Tendsto (fun n ↦ ‖T (u (φ₁ (φ₂ n)))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hy_norm_zero] using (continuous_norm.tendsto y).comp hy_lim
  linarith [ge_of_tendsto' hnorm_lim fun n ↦ (hu_gt (φ₁ (φ₂ n))).le]

end CompactOperatorTailVanishing

/-! ### Part 5: Domain-authentic witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

private theorem surjective_inclusionInDoubleDual_of_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let J : H ≃ₗᵢ[ℝ] StrongDual ℝ H := InnerProductSpace.toDual ℝ H
  let x : H := J.symm (Φ.comp J.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  let y : H := J.symm f
  have hf : f = J y := (J.apply_symm_apply f).symm
  have hx_inner : inner ℝ x y = Φ (J y) := by
    rw [← InnerProductSpace.toDual_apply_apply]
    change J x y = (Φ.comp J.toContinuousLinearEquiv.toContinuousLinearMap) y
    rw [J.apply_symm_apply]
  calc
    NormedSpace.inclusionInDoubleDual ℝ H x f = f x := rfl
    _ = (J y) x := by rw [hf]
    _ = inner ℝ y x := InnerProductSpace.toDual_apply_apply
    _ = inner ℝ x y := real_inner_comm x y
    _ = Φ f := by rw [hx_inner, ← hf]

private theorem not_finite_l2_nat : ¬ Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  intro hfin
  have hsum_eval : ∀ (t : Finset ℕ) (g : ℕ → ℝ) (i : ℕ),
      (∑ j ∈ t, g j • lp.single 2 j (1 : ℝ) : H) i =
        ∑ j ∈ t, g j * (lp.single 2 j (1 : ℝ) : H) i := by
    intro t g i
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (g a • lp.single 2 a (1 : ℝ) + ∑ j ∈ t, g j • lp.single 2 j (1 : ℝ) : H) i = _
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih]
  have hlin : LinearIndependent ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ) : ℕ → H) := by
    refine linearIndependent_iff'.mpr fun s g hsum i hi ↦ ?_
    have hval := congrArg (fun f : H ↦ (f : ℕ → ℝ) i) hsum
    rw [hsum_eval s g i, lp.coeFn_zero, Pi.zero_apply] at hval
    have hsingle : ∀ j ∈ s, g j * (lp.single 2 j (1 : ℝ) : H) i =
        if j = i then g i else 0 := fun j _ ↦ by
      split_ifs with hji
      · subst hji; simp
      · simp [lp.single_apply, Pi.single_eq_of_ne (Ne.symm hji)]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' s i] at hval
    simpa [hi] using hval
  have hfin_nat : Finite ℕ := hlin.finite
  exact Infinite.not_finite hfin_nat

private theorem separableSpace_l2_nat : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  exact separableSpace_of_countable_dense_span (countable_range b) b.dense_span

/-- **Positive infinite-dimensional witness on `ℓ²(ℕ, ℝ)`.**
The Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` satisfies all hypotheses of
`PaperLib.CalculusOfVariations.exists_isMarkushevichBasis_of_reflexive` (separable, reflexive,
infinite-dimensional) and therefore admits a Markushevich basis `(e, eStar)` with norm-dense dual
span. -/
theorem exists_isMarkushevichBasis_l2_nat :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    SeparableSpace H ∧ Surjective (NormedSpace.inclusionInDoubleDual ℝ H) ∧ ¬ Module.Finite ℝ H ∧
      ∃ (e : ℕ → H) (eStar : ℕ → StrongDual ℝ H),
        NormedSpace.IsMarkushevichBasis e eStar ∧ NormedSpace.IsFundamental ℝ eStar := by
  intro H
  have hsep : SeparableSpace H := separableSpace_l2_nat
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    surjective_inclusionInDoubleDual_of_hilbert
  have hinf : ¬ Module.Finite ℝ H := not_finite_l2_nat
  exact ⟨hsep, hrefl, hinf, exists_isMarkushevichBasis_of_reflexive hrefl hinf⟩

/-- **Sharpness of `¬ Module.Finite ℝ X` in `exists_isMarkushevichBasis_of_reflexive`.**
No finite-dimensional real seminormed space admits an `ℕ`-indexed continuous biorthogonal system
`(e : ℕ → X, eStar : ℕ → StrongDual ℝ X)`. -/
theorem not_exists_isBiorthogonal_nat_of_finite {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Module.Finite ℝ X] :
    ¬ ∃ (e : ℕ → X) (eStar : ℕ → StrongDual ℝ X), NormedSpace.IsBiorthogonal e eStar := by
  rintro ⟨e, eStar, hbio⟩
  have hfin_nat : Finite ℕ := hbio.toModule.linearIndependent_left.finite
  exact Infinite.not_finite hfin_nat

/-- **Sharpness of `IsCompactOperator T` in `tendsto_sSup_norm_compactOperator_fountainTail`.**
On `H = lp (fun _ : ℕ ↦ ℝ) 2`, for every Markushevich basis `(e, eStar)` and the non-compact
identity operator `id : H →L[ℝ] H`, the tail unit-sphere suprema equal `1` for every `j : ℕ` and
do not converge to `0`. -/
theorem not_tendsto_sSup_norm_id_fountainTail_l2_nat :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ∀ (e : ℕ → H) (eStar : ℕ → StrongDual ℝ H), NormedSpace.IsMarkushevichBasis e eStar →
      ¬ Tendsto (fun j : ℕ ↦ sSup ((fun u ↦ ‖ContinuousLinearMap.id ℝ H u‖) ''
          {u : H | u ∈ fountainTail e j ∧ ‖u‖ = 1})) atTop (𝓝 0) := by
  intro H e eStar hm hlim
  have heq : (fun j : ℕ ↦ sSup ((fun u ↦ ‖ContinuousLinearMap.id ℝ H u‖) ''
      {u : H | u ∈ fountainTail e j ∧ ‖u‖ = 1})) = fun _ ↦ (1 : ℝ) := by
    ext j
    obtain ⟨u₀, hu₀⟩ := nonempty_fountainTail_norm_eq hm.isBiorthogonal j zero_le_one
    have himg : (fun u ↦ ‖ContinuousLinearMap.id ℝ H u‖) ''
        {u : H | u ∈ fountainTail e j ∧ ‖u‖ = 1} = {1} := by
      ext r
      simp only [ContinuousLinearMap.id_apply, mem_image, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun ⟨_, ⟨_, hu1⟩, hr⟩ ↦ hr.symm.trans hu1, fun hr ↦ ⟨u₀, hu₀, hu₀.2.trans hr.symm⟩⟩
    rw [himg, csSup_singleton]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (heq ▸ hlim))
end Witnesses
end PaperLib.CalculusOfVariations
