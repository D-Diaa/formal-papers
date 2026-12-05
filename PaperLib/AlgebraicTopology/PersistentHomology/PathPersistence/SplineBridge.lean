module

public import PaperLib.AlgebraicTopology.PersistentHomology.PathPersistence.ElderPairing
public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import TauCeti.Analysis.BoundedVariation.TotalVariation

/-!
# Piecewise-Linear Spline Bridge, Good-Cover Nerve Isomorphism, and Distributional TV

This module constructs the continuous piecewise-linear interpolant
`AlgebraicTopology.pathPLInterpolant` of a discrete vertex signal `q : Fin (n + 1) → ℝ` over
strictly increasing nodes `x`, identifies
the connected components of its closed sublevels with left-endpoint path roots, establishes the
contractible open-star good-cover nerve isomorphism with the strict sublevel complex
`PreAbstractSimplicialComplex.pathStrictSublevel`, proves the distributional total variation
identity `|D q_PL|((x 0, x n)) = TV_disc(q)`, and verifies positive and zero/monotone witnesses.

## Main declarations

- `AlgebraicTopology.pathPLInterpolant`, `AlgebraicTopology.pathPLClosedSublevel`,
  `AlgebraicTopology.pathPLOpenSublevel`, `AlgebraicTopology.openStarInterval`,
  `AlgebraicTopology.pathOpenStarCover`: continuous piecewise-linear spline interpolant, sublevel
  sets, and open-star cover.
- `AlgebraicTopology.pathSublevelConnectedComponentsEquiv`,
  `AlgebraicTopology.natCard_connectedComponents_pathPLClosedSublevel`: bijection between closed
  sublevel connected components and `PreAbstractSimplicialComplex.pathSublevelRoots`.
- `AlgebraicTopology.nerve_pathOpenStarCover_iff`,
  `AlgebraicTopology.pathOpenStarCoverNerveHomologyIso`,
  `AlgebraicTopology.pathStrictSublevelHomologyIso`: good-cover nerve equivalence and singular
  homology isomorphism for strict sublevels.
- `AlgebraicTopology.totalVariationOn_pathPLInterpolant`,
  `AlgebraicTopology.totalVariationOn_pathPLInterpolant_eq_persistence_add_range`: exact
  distributional total variation identity via `TauCeti.totalVariationOn`.
- `AlgebraicTopology.monotone_pathPersistenceDist_eq_zero`,
  `AlgebraicTopology.pathSampleSignal`, `AlgebraicTopology.pathSampleSignal_zero`,
  `AlgebraicTopology.pathSampleSignal_one`, `AlgebraicTopology.pathSampleSignal_two`,
  `AlgebraicTopology.pathSampleSignal_three`, `AlgebraicTopology.pathSampleSignal_invariants`,
  `AlgebraicTopology.totalVariationOn_pathSampleSignal`,
  `AlgebraicTopology.pathMonotoneSampleSignal`, `AlgebraicTopology.pathMonotoneSampleSignal_zero`,
  `AlgebraicTopology.pathMonotoneSampleSignal_one`,
  `AlgebraicTopology.pathMonotoneSampleSignal_two`,
  `AlgebraicTopology.discreteTV_pathMonotoneSampleSignal`,
  `AlgebraicTopology.pathPersistenceDist_pathMonotoneSampleSignal`: monotone zero-persistence and
  non-monotone `![0, 2, 1, 3]` witnesses.
-/

public section

open CategoryTheory

namespace AlgebraicTopology

/-! ### Piecewise-linear spline bridge, good-cover nerve isomorphism, and distributional TV -/

section PLSplineBridge

/-- Continuous piecewise-linear interpolant `q_PL` on `ℝ` through nodes `(x j, q j)`,
extended constantly outside `[x 0, x (Fin.last n)]`. -/
@[expose] noncomputable def pathPLInterpolant {n : ℕ} (x q : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  q 0 + ∑ j : Fin n, ((q j.succ - q j.castSucc) / (x j.succ - x j.castSucc)) *
    (min (max t (x j.castSucc)) (x j.succ) - x j.castSucc)

/-- Definitional unfolding of `AlgebraicTopology.pathPLInterpolant`. -/
lemma pathPLInterpolant_def {n : ℕ} (x q : Fin (n + 1) → ℝ) (t : ℝ) :
    pathPLInterpolant x q t = q 0 + ∑ j : Fin n,
      ((q j.succ - q j.castSucc) / (x j.succ - x j.castSucc)) *
        (min (max t (x j.castSucc)) (x j.succ) - x j.castSucc) := rfl

private lemma fin_sum_sub_lt :
    ∀ {n : ℕ} (g : Fin (n + 1) → ℝ) (k : Fin n),
      ∑ j : Fin n, (if j < k then g j.succ - g j.castSucc else 0) = g k.castSucc - g 0
  | 0, _, k => Fin.elim0 k
  | n + 1, g, k => by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp
    · rw [Fin.sum_univ_succ]
      have ih := fin_sum_sub_lt (fun i : Fin (n + 1) ↦ g i.succ) k'
      simp only [Fin.succ_lt_succ_iff, Fin.castSucc_succ] at *
      rw [ite_eq_left (Fin.succ_pos k'), ih, Fin.castSucc_zero]; ring

/-- Affine formula for `pathPLInterpolant` on each interval `[x k.castSucc, x k.succ]`. -/
lemma pathPLInterpolant_eq_on_Icc {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (q : Fin (n + 1) → ℝ) (k : Fin n) {t : ℝ} (ht1 : x k.castSucc ≤ t) (ht2 : t ≤ x k.succ) :
    pathPLInterpolant x q t = q k.castSucc +
      ((q k.succ - q k.castSucc) / (x k.succ - x k.castSucc)) * (t - x k.castSucc) := by
  rw [pathPLInterpolant_def]
  have hterm (j : Fin n) :
      ((q j.succ - q j.castSucc) / (x j.succ - x j.castSucc)) *
          (min (max t (x j.castSucc)) (x j.succ) - x j.castSucc) =
        (if j < k then q j.succ - q j.castSucc else 0) +
          (if j = k then ((q k.succ - q k.castSucc) / (x k.succ - x k.castSucc)) *
            (t - x k.castSucc) else 0) := by
    have hden : x j.succ - x j.castSucc ≠ 0 := sub_ne_zero.mpr (hx j.castSucc_lt_succ).ne'
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [max_eq_left ((hx.monotone hjk.le).trans ht1),
        min_eq_right ((hx.monotone (Nat.succ_le_of_lt hjk)).trans ht1),
        ite_eq_left hjk, ite_eq_right hjk.ne, add_zero, div_mul_cancel₀ _ hden]
    · rw [ite_eq_right (lt_irrefl j), ite_eq_left rfl, zero_add, max_eq_left ht1, min_eq_left ht2]
    · rw [max_eq_right (ht2.trans (hx.monotone (Nat.succ_le_of_lt hkj))),
        min_eq_left (hx.monotone (Fin.castSucc_le_succ j)), sub_self, mul_zero,
        ite_eq_right (not_lt_of_gt hkj), ite_eq_right hkj.ne', add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, fin_sum_sub_lt, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]; ring

/-- Node evaluation identity `pathPLInterpolant x q (x j) = q j`. -/
@[simp]
lemma pathPLInterpolant_node {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : pathPLInterpolant x q (x j) = q j := by
  by_cases hj : j = 0
  · subst hj; rw [pathPLInterpolant_def]
    have h0 : ∀ k : Fin n, min (max (x 0) (x k.castSucc)) (x k.succ) - x k.castSucc = 0 :=
      fun k ↦ by rw [max_eq_right (hx.monotone (Fin.zero_le _)),
        min_eq_left (hx.monotone (Fin.castSucc_le_succ k)), sub_self]
    simp [h0]
  · have hpos : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
    let k : Fin n := ⟨j.1 - 1, by omega⟩
    have hjk : j = k.succ := Fin.ext (by change j.1 = (j.1 - 1) + 1; omega)
    rw [hjk, pathPLInterpolant_eq_on_Icc hx q k (hx.monotone (Fin.castSucc_le_succ k)) le_rfl]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hx k.castSucc_lt_succ).ne')]; ring

/-- Global Lipschitz bound for `AlgebraicTopology.pathPLInterpolant`. -/
lemma lipschitzWith_pathPLInterpolant {n : ℕ} (x q : Fin (n + 1) → ℝ) :
    LipschitzWith (∑ j : Fin n, ‖(q j.succ - q j.castSucc) / (x j.succ - x j.castSucc)‖₊)
      (pathPLInterpolant x q) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [pathPLInterpolant_def, pathPLInterpolant_def, Real.dist_eq, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [← mul_sub, abs_mul, NNReal.coe_sum, Finset.sum_mul, coe_nnNorm, Real.norm_eq_abs]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : LipschitzWith 1
      (fun t : ℝ ↦ min (max t (x j.castSucc)) (x j.succ) - x j.castSucc) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [Real.dist_eq] using
        ((LipschitzWith.id.max_const (x j.castSucc)).min_const (x j.succ)).dist_le_mul a b
  simpa [Real.dist_eq] using h1.dist_le_mul t₁ t₂

/-- `AlgebraicTopology.pathPLInterpolant x q` is globally continuous. -/
theorem continuous_pathPLInterpolant {n : ℕ} (x q : Fin (n + 1) → ℝ) :
    Continuous (pathPLInterpolant x q) := (lipschitzWith_pathPLInterpolant x q).continuous

/-- Closed sublevel set `S_{≤ c}(q_PL) = {t ∈ [x 0, x n] | q_PL(t) ≤ c}`. -/
@[expose] noncomputable def pathPLClosedSublevel {n : ℕ} (x q : Fin (n + 1) → ℝ) (c : ℝ) : Set ℝ :=
  {t ∈ Set.Icc (x 0) (x (Fin.last n)) | pathPLInterpolant x q t ≤ c}

/-- Definitional unfolding of `AlgebraicTopology.pathPLClosedSublevel`. -/
lemma pathPLClosedSublevel_def {n : ℕ} (x q : Fin (n + 1) → ℝ) (c : ℝ) :
    pathPLClosedSublevel x q c =
      {t ∈ Set.Icc (x 0) (x (Fin.last n)) | pathPLInterpolant x q t ≤ c} := rfl

/-- Open sublevel set `S_{< c}(q_PL) = {t ∈ [x 0, x n] | q_PL(t) < c}`. -/
@[expose] noncomputable def pathPLOpenSublevel {n : ℕ} (x q : Fin (n + 1) → ℝ) (c : ℝ) : Set ℝ :=
  {t ∈ Set.Icc (x 0) (x (Fin.last n)) | pathPLInterpolant x q t < c}

/-- Definitional unfolding of `AlgebraicTopology.pathPLOpenSublevel`. -/
lemma pathPLOpenSublevel_def {n : ℕ} (x q : Fin (n + 1) → ℝ) (c : ℝ) :
    pathPLOpenSublevel x q c =
      {t ∈ Set.Icc (x 0) (x (Fin.last n)) | pathPLInterpolant x q t < c} := rfl

/-- Open star interval `(x_{j-1}, x_{j+1})` (extended by `±∞` at the endpoints). -/
@[expose] def openStarInterval {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : Set ℝ :=
  {t : ℝ | (∀ h : 0 < j.1, x ⟨j.1 - 1, by omega⟩ < t) ∧
    (∀ h : j.1 < n, t < x ⟨j.1 + 1, by omega⟩)}

/-- Definitional unfolding of `AlgebraicTopology.openStarInterval`. -/
lemma openStarInterval_def {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    openStarInterval x j = {t : ℝ | (∀ h : 0 < j.1, x ⟨j.1 - 1, by omega⟩ < t) ∧
      (∀ h : j.1 < n, t < x ⟨j.1 + 1, by omega⟩)} := rfl

/-- Open star cover `U_j = S_{< c}(q_PL) ∩ (x_{j-1}, x_{j+1})` inside `[x 0, x n]` over active
vertices `{j | q j < c}`. -/
@[expose] noncomputable def pathOpenStarCover {n : ℕ} (x q : Fin (n + 1) → ℝ) (c : ℝ)
    (j : {j : Fin (n + 1) // q j < c}) : Set ↥(Set.Icc (x 0) (x (Fin.last n))) :=
  {t | pathPLInterpolant x q t.1 < c ∧ t.1 ∈ openStarInterval x j.1}

/-- Definitional unfolding of `AlgebraicTopology.pathOpenStarCover`. -/
lemma pathOpenStarCover_def {n : ℕ} (x q : Fin (n + 1) → ℝ) (c : ℝ)
    (j : {j : Fin (n + 1) // q j < c}) :
    pathOpenStarCover x q c j =
      {t | pathPLInterpolant x q t.1 < c ∧ t.1 ∈ openStarInterval x j.1} := rfl

private lemma exists_interval_of_mem_Icc {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc (x 0) (x (Fin.last n))) :
    ∃ k : Fin n, t ∈ Set.Icc (x k.castSucc) (x k.succ) := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ x j ≤ t
  have hS : S.Nonempty := ⟨0, by simp [S, ht.1]⟩; let m := S.max' hS
  have hm_mem : x m ≤ t := by
    have := Finset.max'_mem S hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  by_cases hlast : m = Fin.last n
  · have hsub : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := Fin.ext (by simp; omega)
    have htx : x (Fin.last n) = t := le_antisymm (hlast ▸ hm_mem) ht.2
    refine ⟨⟨n - 1, by omega⟩, ?_, hsub ▸ ht.2⟩
    exact (hx.monotone (Fin.castSucc_le_succ _)).trans ((congrArg x hsub).le.trans htx.le)
  · have hm_lt : m.1 < n := lt_of_le_of_ne (Fin.is_le m) (fun h ↦ hlast (Fin.ext h))
    refine ⟨⟨m.1, hm_lt⟩, hm_mem, ?_⟩; by_contra hnot
    have hmem : (⟨m.1, hm_lt⟩ : Fin n).succ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact (not_le.mp hnot).le
    have hle_m := Finset.le_max' S _ hmem; change m.1 + 1 ≤ m.1 at hle_m; omega

private lemma pathPLInterpolant_le_max_of_between {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (q : Fin (n + 1) → ℝ) (k : Fin n) {t₁ t t₂ : ℝ}
    (h1 : x k.castSucc ≤ t₁) (ht1 : t₁ ≤ t) (ht2 : t ≤ t₂) (h2 : t₂ ≤ x k.succ) :
    pathPLInterpolant x q t ≤ max (pathPLInterpolant x q t₁) (pathPLInterpolant x q t₂) := by
  rw [pathPLInterpolant_eq_on_Icc hx q k h1 (ht1.trans (ht2.trans h2)),
    pathPLInterpolant_eq_on_Icc hx q k (h1.trans ht1) (ht2.trans h2),
    pathPLInterpolant_eq_on_Icc hx q k ((h1.trans ht1).trans ht2) h2]
  rcases le_total 0 ((q k.succ - q k.castSucc) / (x k.succ - x k.castSucc)) with hs | hs <;>
    [exact le_max_of_le_right
      (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ht2 _) hs) _);
     exact le_max_of_le_left
      (add_le_add_right (mul_le_mul_of_nonpos_left (sub_le_sub_right ht1 _) hs) _)]

private lemma pathPLInterpolant_min_le_of_Icc {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (q : Fin (n + 1) → ℝ) (k : Fin n) {t : ℝ} (ht1 : x k.castSucc ≤ t) (ht2 : t ≤ x k.succ) :
    min (q k.castSucc) (q k.succ) ≤ pathPLInterpolant x q t := by
  rw [pathPLInterpolant_eq_on_Icc hx q k ht1 ht2]
  have hden : x k.succ - x k.castSucc ≠ 0 := sub_ne_zero.mpr (hx k.castSucc_lt_succ).ne'
  rcases le_total 0 ((q k.succ - q k.castSucc) / (x k.succ - x k.castSucc)) with hs | hs
  · exact min_le_of_left_le (le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr ht1)))
  · refine min_le_of_right_le ?_
    have hmul := mul_le_mul_of_nonpos_left (sub_le_sub_right ht2 (x k.castSucc)) hs
    rw [div_mul_cancel₀ _ hden] at hmul; linarith

/-- Equivalence between connected components of `pathPLClosedSublevel x q c` and left-endpoint roots
`PreAbstractSimplicialComplex.pathSublevelRoots q c`. -/
noncomputable def pathSublevelConnectedComponentsEquiv {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (q : Fin (n + 1) → ℝ) (c : ℝ) :
    ConnectedComponents ↥(pathPLClosedSublevel x q c) ≃
      PreAbstractSimplicialComplex.pathSublevelRoots q c := by
  classical
  let S := pathPLClosedSublevel x q c
  have hx_mem {j : Fin (n + 1)} (hj : q j ≤ c) : x j ∈ S :=
    ⟨⟨hx.monotone (Fin.zero_le _), hx.monotone (Fin.le_last _)⟩,
      by rw [pathPLInterpolant_node hx]; exact hj⟩
  have hself (j : Fin (n + 1)) (hj : q j ≤ c) :
      j ∈ Finset.univ.filter fun i ↦ i ≤ j ∧ ∀ s, i ≤ s → s ≤ j → q s ≤ c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun s h1 h2 ↦ (le_antisymm h2 h1) ▸ hj⟩
  let leftRoot (j : Fin (n + 1)) (hj : q j ≤ c) : Fin (n + 1) :=
    (Finset.univ.filter fun i ↦ i ≤ j ∧ ∀ s, i ≤ s → s ≤ j → q s ≤ c).min' ⟨j, hself j hj⟩
  have hleft_seg (j : Fin (n + 1)) (hj : q j ≤ c) :
      leftRoot j hj ≤ j ∧ ∀ s, leftRoot j hj ≤ s → s ≤ j → q s ≤ c := by
    have := Finset.min'_mem
      (Finset.univ.filter fun i ↦ i ≤ j ∧ ∀ s, i ≤ s → s ≤ j → q s ≤ c) ⟨j, hself j hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  have hleft_mem (j : Fin (n + 1)) (hj : q j ≤ c) :
      leftRoot j hj ∈ PreAbstractSimplicialComplex.pathSublevelRoots q c := by
    let F := Finset.univ.filter fun i ↦ i ≤ j ∧ ∀ s, i ≤ s → s ≤ j → q s ≤ c
    have hm := hleft_seg j hj; rw [PreAbstractSimplicialComplex.mem_pathSublevelRoots]
    refine ⟨hm.2 _ le_rfl hm.1, fun hpos ↦ ?_⟩; by_contra hle
    have hmem : (⟨(leftRoot j hj).1 - 1, by omega⟩ : Fin (n + 1)) ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨le_trans (by change (leftRoot j hj).1 - 1 ≤ (leftRoot j hj).1; omega) hm.1,
        fun s hs1 hs2 ↦ ?_⟩
      by_cases hse : s = ⟨(leftRoot j hj).1 - 1, by omega⟩
      · exact hse ▸ not_lt.mp hle
      · have h1 : (leftRoot j hj).1 - 1 ≤ s.1 := hs1
        have h2 : s.1 ≠ (leftRoot j hj).1 - 1 := fun h ↦ hse (Fin.ext h)
        exact hm.2 s (by change (leftRoot j hj).1 ≤ s.1; omega) hs2
    have := Finset.min'_le F _ hmem
    change (leftRoot j hj).1 ≤ (leftRoot j hj).1 - 1 at this; omega
  have h_icc_cc {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ S) (ha : a ∈ S) (hb : b ∈ S) :
      ConnectedComponents.mk (⟨a, ha⟩ : ↥S) = ConnectedComponents.mk ⟨b, hb⟩ := by
    have hpre : _root_.IsPreconnected (((↑) : S → ℝ) ⁻¹' Set.Icc a b) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp (by
        rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub]; exact (isConnected_Icc hab).2)
    rw [ConnectedComponents.coe_eq_coe']
    exact hpre.subset_connectedComponent (Set.mem_preimage.mpr ⟨hab, le_rfl⟩)
      (Set.mem_preimage.mpr ⟨le_rfl, hab⟩)
  have hIcc_conn (a b : Fin (n + 1)) (hab : a ≤ b) (hseg : ∀ s, a ≤ s → s ≤ b → q s ≤ c) :
      ConnectedComponents.mk (⟨x a, hx_mem (hseg a le_rfl hab)⟩ : ↥S) =
        ConnectedComponents.mk ⟨x b, hx_mem (hseg b hab le_rfl)⟩ := by
    refine h_icc_cc (hx.monotone hab) (fun u ⟨hua, hub⟩ ↦ ?_) _ _
    refine ⟨⟨(hx.monotone (Fin.zero_le _)).trans hua, hub.trans (hx.monotone (Fin.le_last _))⟩, ?_⟩
    by_cases hn : n = 0
    · have ha0 : a = 0 := Fin.ext (by have := a.isLt; omega)
      have hb0 : b = 0 := Fin.ext (by have := b.isLt; omega)
      subst ha0; subst hb0
      have hxa : u = x 0 := le_antisymm hub hua
      rw [hxa, pathPLInterpolant_node hx]; exact hseg 0 le_rfl le_rfl
    · obtain ⟨k, hku1, hku2⟩ := exists_interval_of_mem_Icc hx (Nat.pos_of_ne_zero hn)
        ⟨(hx.monotone (Fin.zero_le _)).trans hua, hub.trans (hx.monotone (Fin.le_last _))⟩
      rcases le_or_gt a k.castSucc with ha_le | ha_gt
      · by_cases hk_le_b : k.succ ≤ b
        · have h1 := pathPLInterpolant_le_max_of_between hx q k le_rfl hku1 hku2 le_rfl
          rw [pathPLInterpolant_node hx, pathPLInterpolant_node hx] at h1
          exact h1.trans (max_le (hseg _ ha_le (Fin.castSucc_le_succ k |>.trans hk_le_b))
            (hseg _ (ha_le.trans (Fin.castSucc_le_succ k)) hk_le_b))
        · have hbk : b ≤ k.castSucc := Fin.le_castSucc_iff.mpr (lt_of_not_ge hk_le_b)
          have hux : u = x k.castSucc := le_antisymm (hub.trans (hx.monotone hbk)) hku1
          have hkb : k.castSucc ≤ b := hx.le_iff_le.mp (hku1.trans hub)
          rw [hux, pathPLInterpolant_node hx]; exact hseg k.castSucc ha_le hkb
      · have hax : u = x a :=
          le_antisymm (hku2.trans (hx.monotone (Nat.succ_le_of_lt ha_gt))) hua
        rw [hax, pathPLInterpolant_node hx]; exact hseg a le_rfl hab
  let fwd : PreAbstractSimplicialComplex.pathSublevelRoots q c → ConnectedComponents ↥S :=
    fun l ↦ ConnectedComponents.mk
      ⟨x l.1, hx_mem (PreAbstractSimplicialComplex.mem_pathSublevelRoots.mp l.2).1⟩
  have hinj_lt (l₁ l₂ : PreAbstractSimplicialComplex.pathSublevelRoots q c) (hlt : l₁.1 < l₂.1)
      (heq : fwd l₁ = fwd l₂) : False := by
    have hl₂' := PreAbstractSimplicialComplex.mem_pathSublevelRoots.mp l₂.2
    have hpos : 0 < l₂.1.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    let m : Fin (n + 1) := ⟨l₂.1.1 - 1, by omega⟩
    have hm_not : x m ∉ S := fun hm_in ↦ by
      have hqm := hm_in.2; rw [pathPLInterpolant_node hx] at hqm; linarith [hl₂'.2 hpos]
    have h_l1_lt_m : l₁.1 < m := lt_of_le_of_ne
      (by change l₁.1.1 ≤ l₂.1.1 - 1; have : l₁.1.1 < l₂.1.1 := hlt; omega) fun hm_eq ↦ hm_not
        (hm_eq ▸ hx_mem (PreAbstractSimplicialComplex.mem_pathSublevelRoots.mp l₁.2).1)
    let U : Set ↥S := {u | u.1 < x m}
    have hUo : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
    have hUc : IsClosed U := by
      have : U = {u : ↥S | u.1 ≤ x m} := by
        ext u
        refine ⟨fun (h : u.1 < x m) ↦ h.le, fun (h : u.1 ≤ x m) ↦ lt_of_le_of_ne h fun hu ↦ ?_⟩
        have hxm : x m ∈ S := by rw [← hu]; exact u.2
        exact hm_not hxm
      rw [this]; exact isClosed_Iic.preimage continuous_subtype_val
    exact absurd ((IsClopen.connectedComponent_subset ⟨hUc, hUo⟩ (hx h_l1_lt_m))
      (ConnectedComponents.coe_eq_coe'.mp heq.symm))
      (not_lt_of_gt (hx (by change l₂.1.1 - 1 < l₂.1.1; omega)))
  have hinj : Function.Injective fwd := fun l₁ l₂ heq ↦ by
    rcases lt_trichotomy l₁.1 l₂.1 with h | h | h
    · exact (hinj_lt l₁ l₂ h heq).elim
    · exact Subtype.ext h
    · exact (hinj_lt l₂ l₁ h heq.symm).elim
  have hsurj : Function.Surjective fwd := by
    intro y; obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe y
    by_cases hn : n = 0
    · have hlast : Fin.last n = 0 := Fin.ext (by simp [hn])
      have ht0 : t.1 = x 0 := le_antisymm (hlast ▸ t.2.1.2) t.2.1.1
      have hq0 : q 0 ≤ c := by
        have := t.2.2; rw [ht0, pathPLInterpolant_node hx] at this; exact this
      refine ⟨⟨0, PreAbstractSimplicialComplex.mem_pathSublevelRoots.mpr
        ⟨hq0, fun h ↦ absurd h (by omega)⟩⟩, ?_⟩
      change ConnectedComponents.mk (⟨x 0, _⟩ : ↥S) = ConnectedComponents.mk t
      congr 1; exact Subtype.ext ht0.symm
    · obtain ⟨k, hkt1, hkt2⟩ := exists_interval_of_mem_Icc hx (Nat.pos_of_ne_zero hn) t.2.1
      rcases min_le_iff.mp ((pathPLInterpolant_min_le_of_Icc hx q k hkt1 hkt2).trans t.2.2) with
        hq | hq
      · refine ⟨⟨leftRoot k.castSucc hq, hleft_mem _ hq⟩, ?_⟩
        rw [show fwd ⟨leftRoot k.castSucc hq, _⟩ =
            ConnectedComponents.mk ⟨x (leftRoot k.castSucc hq), _⟩ from rfl,
          hIcc_conn (leftRoot k.castSucc hq) k.castSucc (hleft_seg _ hq).1 (hleft_seg _ hq).2]
        refine h_icc_cc hkt1 (fun u ⟨hu1, hu2⟩ ↦ ⟨⟨(hx.monotone (Fin.zero_le _)).trans hu1,
          hu2.trans t.2.1.2⟩, ?_⟩) _ _
        have h1 := pathPLInterpolant_le_max_of_between hx q k le_rfl hu1 hu2 hkt2
        rw [pathPLInterpolant_node hx] at h1; exact h1.trans (max_le hq t.2.2)
      · refine ⟨⟨leftRoot k.succ hq, hleft_mem _ hq⟩, ?_⟩
        rw [show fwd ⟨leftRoot k.succ hq, _⟩ =
            ConnectedComponents.mk ⟨x (leftRoot k.succ hq), _⟩ from rfl,
          hIcc_conn (leftRoot k.succ hq) k.succ (hleft_seg _ hq).1 (hleft_seg _ hq).2]
        refine (h_icc_cc hkt2 (fun u ⟨hu1, hu2⟩ ↦ ⟨⟨t.2.1.1.trans hu1,
          hu2.trans (hx.monotone (Fin.le_last _))⟩, ?_⟩) _ _).symm
        have h1 := pathPLInterpolant_le_max_of_between hx q k hkt1 hu1 hu2 le_rfl
        rw [pathPLInterpolant_node hx] at h1; exact h1.trans (max_le t.2.2 hq)
  exact (Equiv.ofBijective fwd ⟨hinj, hsurj⟩).symm

/-- The number of connected components of `pathPLClosedSublevel x q c` equals
`finrank H_0((P_n)_{≤ c}(w_q); ZMod 2)`. -/
theorem natCard_connectedComponents_pathPLClosedSublevel {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (q : Fin (n + 1) → ℝ) (c : ℝ) :
    Nat.card (ConnectedComponents ↥(pathPLClosedSublevel x q c)) =
      Module.finrank (ZMod 2)
        ((PreAbstractSimplicialComplex.pathSublevelHomologyDiagram q).obj c) := by
  rw [Nat.card_congr (pathSublevelConnectedComponentsEquiv hx q c),
    PreAbstractSimplicialComplex.finrank_pathSublevelHomologyDiagram_eq_rootCard,
    Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma openStarInterval_eq_inter {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    openStarInterval x j = (if h : 0 < j.1 then Set.Ioi (x ⟨j.1 - 1, by omega⟩) else Set.univ) ∩
      (if h : j.1 < n then Set.Iio (x ⟨j.1 + 1, by omega⟩) else Set.univ) := by
  ext t; simp only [openStarInterval, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by split_ifs with h <;> [exact h1 h; trivial],
      by split_ifs with h <;> [exact h2 h; trivial]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ by rwa [dite_eq_left h] at h1, fun h ↦ by rwa [dite_eq_left h] at h2⟩⟩

private lemma isOpen_openStarInterval {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    IsOpen (openStarInterval x j) := by
  rw [openStarInterval_eq_inter]
  refine IsOpen.inter ?_ ?_ <;> split_ifs <;> simp [isOpen_Ioi, isOpen_Iio, isOpen_univ]

private lemma convex_openStarInterval {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    Convex ℝ (openStarInterval x j) := by
  rw [openStarInterval_eq_inter]
  refine Convex.inter ?_ ?_ <;> split_ifs <;> simp [convex_Ioi, convex_Iio, convex_univ]

/-- Each cover piece `pathOpenStarCover x q c j` is open in `[x 0, x n]`. -/
lemma isOpen_pathOpenStarCover {n : ℕ} (x q : Fin (n + 1) → ℝ) (c : ℝ)
    (j : {j : Fin (n + 1) // q j < c}) : IsOpen (pathOpenStarCover x q c j) :=
  (isOpen_Iio.preimage ((continuous_pathPLInterpolant x q).comp continuous_subtype_val)).inter
    ((isOpen_openStarInterval x j.1).preimage continuous_subtype_val)

/-- Each cover piece `pathOpenStarCover x q c j` contains `x j`. -/
lemma nonempty_pathOpenStarCover {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (q : Fin (n + 1) → ℝ) (c : ℝ) (j : {j : Fin (n + 1) // q j < c}) :
    (pathOpenStarCover x q c j).Nonempty :=
  ⟨⟨x j.1, ⟨hx.monotone (Fin.zero_le _), hx.monotone (Fin.le_last _)⟩⟩,
    by rw [pathPLInterpolant_node hx]; exact j.2,
    ⟨fun h ↦ hx (by change j.1.1 - 1 < j.1.1; omega),
      fun h ↦ hx (by change j.1.1 < j.1.1 + 1; omega)⟩⟩

private lemma pathPLInterpolant_lt_max_of_between {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (q : Fin (n + 1) → ℝ) (k : Fin n) {t₁ t t₂ c : ℝ}
    (h1 : x k.castSucc ≤ t₁) (ht1 : t₁ ≤ t) (ht2 : t ≤ t₂) (h2 : t₂ ≤ x k.succ)
    (hc1 : pathPLInterpolant x q t₁ < c) (hc2 : pathPLInterpolant x q t₂ < c) :
    pathPLInterpolant x q t < c :=
  (pathPLInterpolant_le_max_of_between hx q k h1 ht1 ht2 h2).trans_lt (max_lt hc1 hc2)

private lemma convex_image_pathOpenStarCover {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (q : Fin (n + 1) → ℝ) (c : ℝ) (j : {j : Fin (n + 1) // q j < c}) :
    Convex ℝ (Subtype.val '' pathOpenStarCover x q c j) := by
  rw [convex_iff_forall_pos]; rintro t₁ ⟨z₁, hz₁, rfl⟩ t₂ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
  let t := a * z₁.1 + b * z₂.1
  have hmin_t : min z₁.1 z₂.1 ≤ t := by
    have : a * min z₁.1 z₂.1 + b * min z₁.1 z₂.1 ≤ a * z₁.1 + b * z₂.1 :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)
    linarith [show a * min z₁.1 z₂.1 + b * min z₁.1 z₂.1 = min z₁.1 z₂.1 by
      rw [← add_mul, hab, one_mul]]
  have ht_max : t ≤ max z₁.1 z₂.1 := by
    have : a * z₁.1 + b * z₂.1 ≤ a * max z₁.1 z₂.1 + b * max z₁.1 z₂.1 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
    linarith [show a * max z₁.1 z₂.1 + b * max z₁.1 z₂.1 = max z₁.1 z₂.1 by
      rw [← add_mul, hab, one_mul]]
  have hlt_c : pathPLInterpolant x q t < c := by
    rcases lt_trichotomy t (x j.1) with hlt | heq | hgt
    · have hpos : 0 < j.1.1 := by
        by_contra h0
        have hj0 : j.1 = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
        have hmin0 : x 0 ≤ min z₁.1 z₂.1 := le_min z₁.2.1 z₂.2.1
        have hx0 : x j.1 = x 0 := congrArg x hj0
        linarith [hx0, hmin0, hmin_t.trans_lt hlt]
      let k : Fin n := ⟨j.1.1 - 1, by omega⟩
      have hks : k.succ = j.1 := Fin.ext (by change (j.1.1 - 1) + 1 = j.1.1; omega)
      have hmin_gt : x k.castSucc < min z₁.1 z₂.1 := lt_min (hz₁.2.1 hpos) (hz₂.2.1 hpos)
      have hmin_q : pathPLInterpolant x q (min z₁.1 z₂.1) < c := by
        rcases min_choice z₁.1 z₂.1 with h | h <;> rw [h] <;> [exact hz₁.1; exact hz₂.1]
      refine pathPLInterpolant_lt_max_of_between hx q k hmin_gt.le hmin_t
        (hks ▸ hlt.le) (hks ▸ le_rfl) hmin_q (by rw [hks, pathPLInterpolant_node hx]; exact j.2)
    · rw [heq, pathPLInterpolant_node hx]; exact j.2
    · have hlt_n : j.1.1 < n := by
        have hjlt := j.1.isLt; by_contra hn
        have hj_val : j.1.1 = n := by omega
        have hjn : j.1 = Fin.last n := Fin.ext hj_val
        have hmax_n : max z₁.1 z₂.1 ≤ x (Fin.last n) := max_le z₁.2.2 z₂.2.2
        have hxn : x j.1 = x (Fin.last n) := congrArg x hjn
        linarith [hxn, hmax_n, hgt.trans_le ht_max]
      let k : Fin n := ⟨j.1.1, hlt_n⟩; have hkc : k.castSucc = j.1 := Fin.ext rfl
      have hmax_lt : max z₁.1 z₂.1 < x k.succ := max_lt (hz₁.2.2 hlt_n) (hz₂.2.2 hlt_n)
      have hmax_q : pathPLInterpolant x q (max z₁.1 z₂.1) < c := by
        rcases max_choice z₁.1 z₂.1 with h | h <;> rw [h] <;> [exact hz₁.1; exact hz₂.1]
      refine pathPLInterpolant_lt_max_of_between hx q k (hkc ▸ le_rfl) (hkc ▸ hgt.le) ht_max
        hmax_lt.le (by rw [hkc, pathPLInterpolant_node hx]; exact j.2) hmax_q
  exact ⟨⟨t, (convex_Icc (x 0) (x (Fin.last n))) z₁.2 z₂.2 ha.le hb.le hab⟩,
    ⟨hlt_c, (convex_openStarInterval x j.1) hz₁.2 hz₂.2 ha.le hb.le hab⟩, rfl⟩

/-- Every nonempty finite intersection of `pathOpenStarCover x q c` pieces is contractible. -/
lemma contractibleSpace_iInter_pathOpenStarCover {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (q : Fin (n + 1) → ℝ) (c : ℝ)
    (s : Finset {j : Fin (n + 1) // q j < c}) (hs : s.Nonempty)
    (hne : (⋂ j ∈ s, pathOpenStarCover x q c j).Nonempty) :
    ContractibleSpace ↥(⋂ j ∈ s, pathOpenStarCover x q c j) := by
  let S := ⋂ j ∈ s, pathOpenStarCover x q c j; let T : Set ℝ := Subtype.val '' S
  have hT_eq : T = ⋂ j ∈ s, Subtype.val '' pathOpenStarCover x q c j := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; simp only [Set.mem_iInter, Set.mem_image] at hz ⊢
      exact fun j hj ↦ ⟨z, Set.mem_iInter₂.mp hz j hj, rfl⟩
    · intro hy; simp only [Set.mem_iInter, Set.mem_image] at hy
      obtain ⟨j₀, hj₀⟩ := hs; obtain ⟨z, hz₀, rfl⟩ := hy j₀ hj₀
      refine ⟨z, Set.mem_iInter₂.mpr fun j hj ↦ ?_, rfl⟩
      obtain ⟨z', hz', hzz⟩ := hy j hj; exact Subtype.ext hzz ▸ hz'
  have hconv : Convex ℝ T := by
    rw [hT_eq]; exact convex_iInter₂ fun j _ ↦ convex_image_pathOpenStarCover hx q c j
  have hc_inv : Continuous (fun y : ↥T ↦ y.2.choose) :=
    continuous_induced_rng.mpr (continuous_subtype_val.congr fun y ↦ y.2.choose_spec.2.symm)
  let e : ↥S ≃ₜ ↥T :=
    { toFun := fun z ↦ ⟨z.1.1, z.1, z.2, rfl⟩, invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩,
      left_inv := fun z ↦ Subtype.ext (Subtype.ext (⟨z.1, z.2, rfl⟩ : z.1.1 ∈ T).choose_spec.2),
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2,
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
      continuous_invFun := hc_inv.subtype_mk _ }
  exact @Homeomorph.contractibleSpace ↥S ↥T _ _ (hconv.contractibleSpace (hne.image Subtype.val))
    e

/-- The union of `pathOpenStarCover x q c` equals `pathPLOpenSublevel x q c`. -/
lemma iUnion_pathOpenStarCover_eq {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (q : Fin (n + 1) → ℝ) (c : ℝ) :
    Subtype.val '' (⋃ j, pathOpenStarCover x q c j) = pathPLOpenSublevel x q c := by
  ext t; constructor
  · rintro ⟨z, hz, rfl⟩; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz; exact ⟨z.2, hj.1⟩
  · rintro ⟨htIcc, htc⟩; by_cases hn : n = 0
    · have hlast : Fin.last n = 0 := Fin.ext (by simp [hn])
      have ht0 : t = x 0 := le_antisymm (hlast ▸ htIcc.2) htIcc.1
      have hq0 : q 0 < c := by have := htc; rw [ht0, pathPLInterpolant_node hx] at this; exact this
      exact ⟨⟨t, htIcc⟩, Set.mem_iUnion.mpr ⟨⟨0, hq0⟩, htc, fun h ↦ absurd h (by omega),
        fun h ↦ absurd h (by omega)⟩, rfl⟩
    · obtain ⟨k, hkt1, hkt2⟩ := exists_interval_of_mem_Icc hx (Nat.pos_of_ne_zero hn) htIcc
      rcases eq_or_lt_of_le hkt1 with rfl | hlt1
      · have hq : q k.castSucc < c := by rwa [pathPLInterpolant_node hx] at htc
        exact ⟨⟨x k.castSucc, htIcc⟩, Set.mem_iUnion.mpr ⟨⟨k.castSucc, hq⟩, htc,
          fun h ↦ hx (Nat.sub_lt h zero_lt_one), fun _ ↦ hx (Nat.lt_succ_self _)⟩, rfl⟩
      · rcases eq_or_lt_of_le hkt2 with rfl | hlt2
        · have hq : q k.succ < c := by rwa [pathPLInterpolant_node hx] at htc
          exact ⟨⟨x k.succ, htIcc⟩, Set.mem_iUnion.mpr ⟨⟨k.succ, hq⟩, htc,
            fun h ↦ hx (Nat.sub_lt h zero_lt_one), fun _ ↦ hx (Nat.lt_succ_self _)⟩, rfl⟩
        · rcases min_lt_iff.mp
            ((pathPLInterpolant_min_le_of_Icc hx q k hlt1.le hlt2.le).trans_lt htc) with hq | hq
          · exact ⟨⟨t, htIcc⟩, Set.mem_iUnion.mpr ⟨⟨k.castSucc, hq⟩, htc,
              fun h ↦ (hx (Nat.sub_lt h zero_lt_one)).trans hlt1, fun _ ↦ hlt2⟩, rfl⟩
          · exact ⟨⟨t, htIcc⟩, Set.mem_iUnion.mpr ⟨⟨k.succ, hq⟩, htc,
              fun _ ↦ hlt1, fun _ ↦ hlt2.trans (hx (Nat.lt_succ_self _))⟩, rfl⟩

/-- The nerve of `pathOpenStarCover x q c` matches
`PreAbstractSimplicialComplex.pathStrictSublevel q c`. -/
theorem nerve_pathOpenStarCover_iff {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (q : Fin (n + 1) → ℝ) (c : ℝ) (σ : Finset {j : Fin (n + 1) // q j < c}) :
    σ ∈ AbstractSimplicialComplex.nerve (pathOpenStarCover x q c)
        (nonempty_pathOpenStarCover hx q c) ↔
      σ.image Subtype.val ∈ PreAbstractSimplicialComplex.pathStrictSublevel q c := by
  classical
  rw [AbstractSimplicialComplex.mem_nerve_iff,
    PreAbstractSimplicialComplex.mem_pathStrictSublevel_iff,
    PreAbstractSimplicialComplex.mem_pathComplex_iff]
  constructor
  · rintro ⟨hσne, t, ht⟩; simp only [Set.mem_iInter] at ht
    let τ := σ.image Subtype.val; have hτne : τ.Nonempty := hσne.image _
    refine ⟨?_, (PreAbstractSimplicialComplex.maxExtensionWeight_lt_iff _ hτne).mpr fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨j', _, rfl⟩; exact j'.2⟩
    rcases le_or_gt τ.card 1 with hcard | hcard
    · exact Or.inl (le_antisymm hcard (Finset.card_pos.mpr hτne))
    · right; let j₀ := τ.min' hτne; let j₁ := τ.max' hτne
      have hj₀_lt_j₁ : j₀ < j₁ := by
        by_contra hge
        have hsing : τ ⊆ {j₀} := fun a ha ↦ Finset.mem_singleton.mpr
          (le_antisymm ((Finset.le_max' τ a ha).trans (not_lt.mp hge)) (Finset.min'_le τ a ha))
        have : τ.card ≤ 1 := (Finset.card_le_card hsing).trans (by simp); omega
      obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem τ hτne)
      obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.mem_image.mp (Finset.max'_mem τ hτne)
      have hk₀_lt_n : k₀.1.1 < n := by
        have hlt1 : k₀.1 < k₁.1 := by rw [hk₀_eq, hk₁_eq]; exact hj₀_lt_j₁
        have : k₀.1.1 < k₁.1.1 := hlt1; have := k₁.1.isLt; omega
      have hk₁_pos : 0 < k₁.1.1 := by
        have hlt1 : k₀.1 < k₁.1 := by rw [hk₀_eq, hk₁_eq]; exact hj₀_lt_j₁
        have : k₀.1.1 < k₁.1.1 := hlt1; omega
      have hlt_idx := hx.lt_iff_lt.mp
        (((ht k₁ hk₁).2.1 hk₁_pos).trans ((ht k₀ hk₀).2.2 hk₀_lt_n))
      have hidx_eq : k₁.1.1 = k₀.1.1 + 1 := by
        have hlt1 : k₀.1 < k₁.1 := by rw [hk₀_eq, hk₁_eq]; exact hj₀_lt_j₁
        have h1 : k₀.1.1 < k₁.1.1 := hlt1; have h2 : k₁.1.1 - 1 < k₀.1.1 + 1 := hlt_idx; omega
      let k : Fin n := ⟨k₀.1.1, hk₀_lt_n⟩; refine ⟨k, ?_⟩; ext a; constructor
      · intro ha; have ha_nat : a.1 = k.castSucc.1 ∨ a.1 = k.succ.1 := by
          have h1 : k₀.1.1 ≤ a.1 := by rw [hk₀_eq]; exact Finset.min'_le τ a ha
          have h2 : a.1 ≤ k₁.1.1 := by rw [hk₁_eq]; exact Finset.le_max' τ a ha
          dsimp [k]; omega
        rcases ha_nat with ha1 | ha1 <;>
          [exact (Fin.ext ha1).symm ▸ Finset.mem_insert_self _ _;
           exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ha1))]
      · intro ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> [exact Finset.mem_image_of_mem _ hk₀;
          exact by convert Finset.mem_image_of_mem _ hk₁; ext; simp [k, hidx_eq]]
  · rintro ⟨hmem, hw⟩
    have hτne := (PreAbstractSimplicialComplex.pathComplex n).isRelLowerSet_faces hmem |>.1
    have hσne : σ.Nonempty := Finset.image_nonempty.mp hτne; refine ⟨hσne, ?_⟩
    rcases hmem with h1 | ⟨k, hk_eq⟩
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      obtain ⟨a₀, ha₀⟩ := hσne; obtain ⟨t, ht⟩ := nonempty_pathOpenStarCover hx q c a₀
      exact ⟨t, Set.mem_iInter₂.mpr fun a ha ↦ (Subtype.ext ((Finset.mem_singleton.mp
        (hj ▸ Finset.mem_image_of_mem _ ha)).trans (Finset.mem_singleton.mp
          (hj ▸ Finset.mem_image_of_mem _ ha₀)).symm) : a = a₀) ▸ ht⟩
    · let tmid : ℝ := (x k.castSucc + x k.succ) / 2
      have hxk := hx k.castSucc_lt_succ
      have hmid_mem : tmid ∈ Set.Icc (x 0) (x (Fin.last n)) :=
        ⟨le_trans (hx.monotone (Fin.zero_le k.castSucc)) (by dsimp [tmid]; linarith),
         le_trans (by dsimp [tmid]; linarith) (hx.monotone (Fin.le_last k.succ))⟩
      have hmid_c : pathPLInterpolant x q tmid < c := by
        rw [PreAbstractSimplicialComplex.maxExtensionWeight_lt_iff _ hτne] at hw
        refine pathPLInterpolant_lt_max_of_between hx q k le_rfl (by dsimp [tmid]; linarith)
          (by dsimp [tmid]; linarith) le_rfl ?_ ?_
        · rw [pathPLInterpolant_node hx]; exact hw _ (hk_eq ▸ Finset.mem_insert_self _ _)
        · rw [pathPLInterpolant_node hx]
          exact hw _ (hk_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      refine ⟨⟨tmid, hmid_mem⟩, Set.mem_iInter₂.mpr fun a ha ↦ ⟨hmid_c, ?_⟩⟩
      have ha_mem : a.1 ∈ ({k.castSucc, k.succ} : Finset (Fin (n + 1))) :=
        hk_eq ▸ Finset.mem_image_of_mem _ ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      have hmid1 : x k.castSucc < tmid := by dsimp [tmid]; linarith
      have hmid2 : tmid < x k.succ := by dsimp [tmid]; linarith
      rcases ha_mem with ha_eq | ha_eq <;> rw [ha_eq]
      · refine ⟨fun h ↦ (hx (show (⟨k.castSucc.1 - 1, by omega⟩ : Fin (n + 1)) < k.castSucc from
            Nat.sub_lt h zero_lt_one)).trans hmid1, fun _ ↦ ?_⟩
        have h1 : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (n + 1)) = k.succ := Fin.ext rfl
        rw [h1]; exact hmid2
      · refine ⟨fun _ ↦ ?_, fun _ ↦ hmid2.trans
            (hx (show k.succ < ⟨k.succ.1 + 1, by omega⟩ from Nat.lt_succ_self _))⟩
        have h1 : (⟨k.succ.1 - 1, by omega⟩ : Fin (n + 1)) = k.castSucc := Fin.ext (by simp)
        rw [h1]; exact hmid1

/-- Good-cover homological nerve isomorphism for `S_{< c}(q_PL)`. -/
noncomputable def pathOpenStarCoverNerveHomologyIso {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (q : Fin (n + 1) → ℝ) (c : ℝ) (R : Type) [Ring R] (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of (AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.nerve
          (pathOpenStarCover x q c) (nonempty_pathOpenStarCover hx q c)))) ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of ↥(pathPLOpenSublevel x q c)) :=
  let hU := nonempty_pathOpenStarCover hx q c
  let eU : ↥(⋃ j, pathOpenStarCover x q c j) ≃ₜ ↥(pathPLOpenSublevel x q c) :=
    { toFun := fun z ↦ ⟨z.1.1, (iUnion_pathOpenStarCover_eq hx q c) ▸ Set.mem_image_of_mem _ z.2⟩,
      invFun := fun y ↦ ⟨((iUnion_pathOpenStarCover_eq hx q c).symm ▸ y.2 :
          y.1 ∈ Subtype.val '' (⋃ j, pathOpenStarCover x q c j)).choose,
        ((iUnion_pathOpenStarCover_eq hx q c).symm ▸ y.2 :
          y.1 ∈ Subtype.val '' (⋃ j, pathOpenStarCover x q c j)).choose_spec.1⟩,
      left_inv := fun z ↦ Subtype.ext (Subtype.ext
        (Set.mem_image_of_mem Subtype.val z.2 : z.1.1 ∈ _).choose_spec.2),
      right_inv := fun y ↦ Subtype.ext ((iUnion_pathOpenStarCover_eq hx q c).symm ▸ y.2 :
        y.1 ∈ Subtype.val '' (⋃ j, pathOpenStarCover x q c j)).choose_spec.2,
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
      continuous_invFun := (continuous_induced_rng.mpr (continuous_subtype_val.congr fun y ↦
        ((iUnion_pathOpenStarCover_eq hx q c).symm ▸ y.2 :
          y.1 ∈ Subtype.val '' (⋃ j, pathOpenStarCover x q c j)).choose_spec.2.symm)).subtype_mk _ }
  (AbstractSimplicialComplex.nerveHomologyIsoUnion (pathOpenStarCover x q c)
    (isOpen_pathOpenStarCover x q c) hU (contractibleSpace_iInter_pathOpenStarCover hx q c) R k) ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).mapIso
      (TopCat.isoOfHomeo eU)

/-- Active vertex characterization for `PreAbstractSimplicialComplex.pathStrictSublevel`. -/
@[grind =]
lemma mem_vertices_pathStrictSublevel {n : ℕ} {q : Fin (n + 1) → ℝ} {c : ℝ} {j : Fin (n + 1)} :
    j ∈ (PreAbstractSimplicialComplex.pathStrictSublevel q c).vertices ↔ q j < c := by
  simp [PreAbstractSimplicialComplex.mem_vertices,
    PreAbstractSimplicialComplex.mem_pathStrictSublevel_iff]

/-- Singular homology isomorphism between the geometric realization of the strict sublevel complex
`|(pathStrictSublevel q c).vertexComplex|` and `pathPLOpenSublevel x q c`. -/
noncomputable def pathStrictSublevelHomologyIso {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (q : Fin (n + 1) → ℝ) (c : ℝ) (R : Type) [Ring R] (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of (AbstractSimplicialComplex.Realization
          (PreAbstractSimplicialComplex.pathStrictSublevel q c).vertexComplex)) ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of ↥(pathPLOpenSublevel x q c)) := by
  classical
  let K := AbstractSimplicialComplex.nerve (pathOpenStarCover x q c)
    (nonempty_pathOpenStarCover hx q c)
  let L := (PreAbstractSimplicialComplex.pathStrictSublevel q c).vertexComplex
  let fFun : {j : Fin (n + 1) // q j < c} →
      (PreAbstractSimplicialComplex.pathStrictSublevel q c).vertices :=
    fun j ↦ ⟨j.1, mem_vertices_pathStrictSublevel.mpr j.2⟩
  have hf_inj : Function.Injective fFun := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val :
      (PreAbstractSimplicialComplex.pathStrictSublevel q c).vertices → Fin (n + 1)) h)
  let f : {j : Fin (n + 1) // q j < c} ↪
      (PreAbstractSimplicialComplex.pathStrictSublevel q c).vertices := ⟨fFun, hf_inj⟩
  have hmap : K.toPreAbstractSimplicialComplex.map f = L.toPreAbstractSimplicialComplex := by
    ext σ
    change σ ∈ K.toPreAbstractSimplicialComplex.map f ↔ σ ∈ L.toPreAbstractSimplicialComplex
    rw [PreAbstractSimplicialComplex.mem_map_iff,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      change (τ.image f).image Subtype.val ∈ PreAbstractSimplicialComplex.pathStrictSublevel q c
      rw [Finset.image_image]
      have hτ' : τ ∈ K := hτ
      have himg : τ.image (Subtype.val ∘ ⇑f) = τ.image Subtype.val := rfl
      rw [himg]; exact (nerve_pathOpenStarCover_iff hx q c τ).mp hτ'
    · intro hσ
      change σ ∈ L at hσ
      have hσ' : σ.image Subtype.val ∈ PreAbstractSimplicialComplex.pathStrictSublevel q c :=
        (PreAbstractSimplicialComplex.mem_vertexComplex).mp hσ
      let σ₀ : Finset {j : Fin (n + 1) // q j < c} :=
        σ.attach.image fun v ↦ ⟨v.1.1, mem_vertices_pathStrictSublevel.mp v.1.2⟩
      refine ⟨σ₀, ?_, ?_⟩
      · change σ₀ ∈ K
        rw [nerve_pathOpenStarCover_iff hx q c]
        have himg : σ₀.image Subtype.val = σ.image Subtype.val := by
          ext a; rw [Finset.mem_image, Finset.mem_image]; constructor
          · rintro ⟨x, hx, rfl⟩; obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨v, hv, rfl⟩
          · rintro ⟨v, hv, rfl⟩
            exact ⟨⟨v.1, mem_vertices_pathStrictSublevel.mp v.2⟩,
              Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach σ _, rfl⟩, rfl⟩
        rw [himg]; exact hσ'
      · ext v; rw [Finset.mem_image]; constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨⟨b, hb⟩, _, hab⟩ := Finset.mem_image.mp ha; cases hab; exact hb
        · intro hv; exact ⟨⟨v.1, mem_vertices_pathStrictSublevel.mp v.2⟩,
            Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach σ _, rfl⟩, rfl⟩
  let hRel := PreAbstractSimplicialComplex.realizationRelabelingHomeomorph (K := K) (L := L)
    (P := K.toPreAbstractSimplicialComplex) f hmap rfl le_rfl
  let hUniv : {y : AbstractSimplicialComplex.Realization L //
      y.1.support ∈ L.toPreAbstractSimplicialComplex} ≃ₜ AbstractSimplicialComplex.Realization L :=
    (Homeomorph.setCongr
      (s := {y : AbstractSimplicialComplex.Realization L |
        y.1.support ∈ L.toPreAbstractSimplicialComplex})
      (t := Set.univ)
      (Set.eq_univ_of_forall (AbstractSimplicialComplex.support_mem L))).trans
      (Homeomorph.Set.univ (AbstractSimplicialComplex.Realization L))
  exact (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).mapIso
      (TopCat.isoOfHomeo (hRel.trans hUniv))).symm ≪≫ pathOpenStarCoverNerveHomologyIso hx q c R k

/-- Distributional total variation identity on `(x 0, x n)`:
`|D q_PL|((x 0, x n)) = TV_disc(q)`. -/
theorem totalVariationOn_pathPLInterpolant {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (q : Fin (n + 1) → ℝ) :
    TauCeti.totalVariationOn MeasureTheory.volume
        ⟨Set.Ioo (x 0) (x (Fin.last n)), isOpen_Ioo⟩ (pathPLInterpolant x q) =
      ENNReal.ofReal (discreteTV q) := by
  have hloc : LocallyLipschitzOn (Set.Ioo (x 0) (x (Fin.last n))) (pathPLInterpolant x q) :=
    (lipschitzWith_pathPLInterpolant x q).locallyLipschitz.locallyLipschitzOn
  rw [hloc.totalVariationOn_eq_setLIntegral_enorm_fderiv]
  have hfderiv (t : ℝ) :
      ‖fderiv ℝ (pathPLInterpolant x q) t‖ₑ = ‖deriv (pathPLInterpolant x q) t‖ₑ := by
    have hfd : fderiv ℝ (pathPLInterpolant x q) t =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (pathPLInterpolant x q) t) :=
      ContinuousLinearMap.ext_ring (by
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]; rfl)
    rw [← ofReal_norm, ← ofReal_norm, hfd, ContinuousLinearMap.norm_smulRight_apply, norm_one,
      one_mul]
  let U : Set ℝ := ⋃ j ∈ (Finset.univ : Finset (Fin n)), Set.Ioo (x j.castSucc) (x j.succ)
  have hae : Set.Ioo (x 0) (x (Fin.last n)) =ᵐ[MeasureTheory.volume] U := by
    rw [MeasureTheory.ae_eq_set]; refine ⟨?_, ?_⟩
    · refine MeasureTheory.measure_mono_null (t := (Finset.univ.image x : Set ℝ))
        (fun t ⟨ht, htU⟩ ↦ ?_) ((Finset.finite_toSet _).measure_zero MeasureTheory.volume)
      by_contra hnot
      have hne : ∀ k : Fin (n + 1), x k ≠ t := fun k hk ↦ hnot (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩))
      have hn : 0 < n := by
        by_contra h0; have hn0 : n = 0 := by omega
        have : x (Fin.last n) = x 0 := by congr 1; ext; simp [hn0]
        linarith [ht.1, ht.2]
      obtain ⟨k, hkt1, hkt2⟩ := exists_interval_of_mem_Icc hx hn ⟨ht.1.le, ht.2.le⟩
      exact htU (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ _,
        lt_of_le_of_ne hkt1 (hne k.castSucc), lt_of_le_of_ne hkt2 (hne k.succ).symm⟩)
    · refine MeasureTheory.measure_mono_null (t := ∅) (fun t ⟨htU, ht⟩ ↦ ?_)
        MeasureTheory.measure_empty
      obtain ⟨k, _, hkt⟩ := Set.mem_iUnion₂.mp htU
      exact ht ⟨(hx.monotone (Fin.zero_le _)).trans_lt hkt.1,
        hkt.2.trans_le (hx.monotone (Fin.le_last _))⟩
  change ∫⁻ t in Set.Ioo (x 0) (x (Fin.last n)), ‖fderiv ℝ (pathPLInterpolant x q) t‖ₑ =
    ENNReal.ofReal (discreteTV q)
  rw [MeasureTheory.setLIntegral_congr hae]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun j ↦ Set.Ioo (x j.castSucc) (x j.succ)) := fun j _ k _ hjk ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_iff]; rintro t ⟨hj, hk⟩
    rcases lt_or_gt_of_ne hjk with h | h <;>
      [linarith [hx.monotone (show j.succ ≤ k.castSucc from Nat.succ_le_of_lt h), hj.2, hk.1];
       linarith [hx.monotone (show k.succ ≤ j.castSucc from Nat.succ_le_of_lt h), hk.2, hj.1]]
  rw [MeasureTheory.lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)]
  have hterm (j : Fin n) :
      ∫⁻ t in Set.Ioo (x j.castSucc) (x j.succ), ‖fderiv ℝ (pathPLInterpolant x q) t‖ₑ =
        ENNReal.ofReal |q j.succ - q j.castSucc| := by
    let slope := (q j.succ - q j.castSucc) / (x j.succ - x j.castSucc)
    have hcongr : Set.EqOn (fun t ↦ ‖fderiv ℝ (pathPLInterpolant x q) t‖ₑ)
        (fun _ ↦ ENNReal.ofReal |slope|) (Set.Ioo (x j.castSucc) (x j.succ)) := fun t ht ↦ by
      have hlin : HasDerivAt (fun u ↦ q j.castSucc + slope * (u - x j.castSucc)) slope t := by
        simpa using (((hasDerivAt_id t).sub_const (x j.castSucc)).const_mul slope).const_add
          (q j.castSucc)
      have hderiv := hlin.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
        fun u hu ↦ pathPLInterpolant_eq_on_Icc hx q j hu.1.le hu.2.le)
      dsimp only; rw [hfderiv, hderiv.deriv, Real.eNorm_eq_ofReal_abs]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hcongr,
      MeasureTheory.setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (abs_nonneg _)]
    have hpos : 0 < x j.succ - x j.castSucc := sub_pos.mpr (hx j.castSucc_lt_succ)
    rw [abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ abs_nonneg _), discreteTV_def]

/-- Combined distributional total variation and persistence identity:
`|D q_PL|((x 0, x n)) = ENNReal.ofReal (‖q‖_per + range(q))`. -/
theorem totalVariationOn_pathPLInterpolant_eq_persistence_add_range {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (q : Fin (n + 1) → ℝ) :
    TauCeti.totalVariationOn MeasureTheory.volume
        ⟨Set.Ioo (x 0) (x (Fin.last n)), isOpen_Ioo⟩ (pathPLInterpolant x q) =
      ENNReal.ofReal (pathPersistenceDist q + discreteRange q) := by
  rw [pathPersistenceDist_add_discreteRange_eq_discreteTV, totalVariationOn_pathPLInterpolant hx]

end PLSplineBridge

/-! ### Positive and monotone/zero witnesses -/

section Witnesses

/-- Every monotone signal `q` has vanishing persistence distance and empty positive/negative
persistence pair multisets. -/
theorem monotone_pathPersistenceDist_eq_zero {n : ℕ} {q : Fin (n + 1) → ℝ} (hq : Monotone q) :
    pathPosPairs q = 0 ∧ pathNegPairs q = 0 ∧ pathPersistenceDist q = 0 := by
  have htv : discreteTV q = q (Fin.last n) - q 0 := by
    rw [discreteTV_def]; simp_rw [fun j : Fin n ↦
      abs_of_nonneg (sub_nonneg.mpr (hq (Fin.castSucc_le_succ j)))]
    exact fin_sum_sub_telescope n q
  have hrange : discreteRange q = q (Fin.last n) - q 0 := by
    rw [discreteRange_eq_sub_global, le_antisymm (q_globalMinVertex_le q 0) (hq (Fin.zero_le _)),
      le_antisymm (hq (Fin.le_last _)) (q_le_globalMaxVertex q (Fin.last n))]
  have hdist : pathPersistenceDist q = 0 := by
    linarith [pathPersistenceDist_add_discreteRange_eq_discreteTV q]
  have hpos_nn : ∀ r ∈ (pathPosPairs q).map (fun p ↦ |q p.2 - q p.1|), 0 ≤ r := fun r hr ↦ by
    rcases Multiset.mem_map.mp hr with ⟨p, _, rfl⟩; exact abs_nonneg _
  have hneg_nn : ∀ r ∈ (pathNegPairs q).map (fun p ↦ |q p.2 - q p.1|), 0 ≤ r := fun r hr ↦ by
    rcases Multiset.mem_map.mp hr with ⟨p, _, rfl⟩; exact abs_nonneg _
  have hpos_s : ((pathPosPairs q).map (fun p ↦ |q p.2 - q p.1|)).sum = 0 := by
    have := Multiset.sum_nonneg hpos_nn; have := Multiset.sum_nonneg hneg_nn
    rw [pathPersistenceDist_def] at hdist; linarith
  have hneg_s : ((pathNegPairs q).map (fun p ↦ |q p.2 - q p.1|)).sum = 0 := by
    have := Multiset.sum_nonneg hpos_nn; have := Multiset.sum_nonneg hneg_nn
    rw [pathPersistenceDist_def] at hdist; linarith
  have hpos_z : pathPosPairs q = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]; intro p hp
    have hle := Multiset.single_le_sum hpos_nn _ (Multiset.mem_map_of_mem _ hp)
    rw [hpos_s] at hle
    have hlt : q p.1 < q p.2 := by rw [pathPosPairs_def] at hp; exact (Multiset.mem_filter.mp hp).2
    linarith [abs_of_pos (sub_pos.mpr hlt)]
  have hneg_z : pathNegPairs q = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]; intro p hp
    have hle := Multiset.single_le_sum hneg_nn _ (Multiset.mem_map_of_mem _ hp)
    rw [hneg_s] at hle
    rw [pathNegPairs_def, Multiset.mem_map] at hp; rcases hp with ⟨p', hp', rfl⟩
    rw [pathPosPairs_def] at hp'
    have hlt : (-q) p'.1 < (-q) p'.2 := (Multiset.mem_filter.mp hp').2
    simp only [Pi.neg_apply, neg_lt_neg_iff] at hlt
    simp only [Prod.fst_swap, Prod.snd_swap] at hle
    linarith [abs_of_pos (sub_pos.mpr hlt)]
  exact ⟨hpos_z, hneg_z, hdist⟩

/-- Benchmark non-monotone signal `q = (0, 2, 1, 3)` on `Fin 4`. -/
def pathSampleSignal : Fin 4 → ℝ := ![0, 2, 1, 3]

/-- Coordinate evaluations of `AlgebraicTopology.pathSampleSignal`. -/
@[simp] lemma pathSampleSignal_zero : pathSampleSignal 0 = 0 := by simp [pathSampleSignal]

@[simp] lemma pathSampleSignal_one : pathSampleSignal 1 = 2 := by simp [pathSampleSignal]

@[simp] lemma pathSampleSignal_two : pathSampleSignal 2 = 1 := by simp [pathSampleSignal]

@[simp] lemma pathSampleSignal_three : pathSampleSignal 3 = 3 := by simp [pathSampleSignal]

private lemma pathSampleSignal_eval :
    pathSampleSignal 0 = 0 ∧ pathSampleSignal 1 = 2 ∧
      pathSampleSignal 2 = 1 ∧ pathSampleSignal 3 = 3 := by simp

/-- Positive-persistence pairs of `pathSampleSignal` equal `{(2, 1)}`. -/
theorem pathPosPairs_pathSampleSignal : pathPosPairs pathSampleSignal = {(2, 1)} := by
  classical
  have ⟨h0, h1, h2, h3⟩ := pathSampleSignal_eval
  have hmax1 : IsElderInteriorLocalMax pathSampleSignal 1 := by
    rw [isElderInteriorLocalMax_def]; refine ⟨by decide, by decide, ?_, ?_⟩
    · intro _; rw [elderLt_def]
      exact Or.inl (by change pathSampleSignal 0 < pathSampleSignal 1; linarith)
    · intro _; rw [elderLt_def]
      exact Or.inl (by change pathSampleSignal 2 < pathSampleSignal 1; linarith)
  have hmax : Finset.univ.filter (IsElderInteriorLocalMax pathSampleSignal) = {1} := by
    ext t; fin_cases t <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    · exact ⟨fun h ↦ absurd ((isElderInteriorLocalMax_def _ _).mp h).1 (by decide),
        fun h ↦ absurd h (by decide)⟩
    · simp [hmax1]
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      have hlt := ((isElderInteriorLocalMax_def _ _).mp h).2.2.2 (by decide)
      rw [elderLt_def] at hlt; rcases hlt with hlt | ⟨hlt, hidx⟩
      · change pathSampleSignal 3 < pathSampleSignal 2 at hlt; linarith
      · exact absurd hidx (by decide)
    · exact ⟨fun h ↦ absurd ((isElderInteriorLocalMax_def _ _).mp h).2.1 (by decide),
        fun h ↦ absurd h (by decide)⟩
  have hbL : elderLeftMin pathSampleSignal 1 = 0 := elderLeftMin_eq_of_singleton (by
    ext j; fin_cases j <;> simp only [mem_elderLeftValley_iff, Finset.mem_singleton] <;>
      try exact ⟨fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h (by decide)⟩
    refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, fun s _ hs2 ↦ ?_⟩⟩
    have hs0 : s = 0 := by fin_cases s <;> first | rfl | exact absurd hs2 (by decide)
    subst hs0; rw [elderLt_def]; exact Or.inl (by linarith))
  have hbR : elderRightMin pathSampleSignal 1 = 2 := elderRightMin_eq_of_singleton (by
    ext j; fin_cases j <;> simp only [mem_elderRightValley_iff, Finset.mem_singleton] <;>
      try exact ⟨fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h (by decide)⟩
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, fun s hs1 hs2 ↦ ?_⟩⟩
      have hs2' : s = 2 := by
        fin_cases s <;> first | rfl | exact absurd hs1 (by decide) | exact absurd hs2 (by decide)
      subst hs2'; rw [elderLt_def]; exact Or.inl (by linarith)
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      have hlt := h.2 3 (by decide) le_rfl; rw [elderLt_def] at hlt
      rcases hlt with hlt | ⟨_, hidx⟩ <;> [linarith; exact absurd hidx (by decide)])
  have hpartner : elderPartner pathSampleSignal 1 = 2 := by
    rw [elderPartner_def, hbL, hbR, ite_eq_left]
    rw [elderLt_def]; exact Or.inl (by linarith)
  rw [pathPosPairs_def, hmax]
  simp only [Finset.singleton_val, Multiset.map_singleton, hpartner, Multiset.filter_singleton]
  rw [ite_eq_left (by linarith)]

/-- Dual negative-persistence pairs of `pathSampleSignal` equal `{(2, 1)}`. -/
theorem pathNegPairs_pathSampleSignal : pathNegPairs pathSampleSignal = {(2, 1)} := by
  classical
  have ⟨h0, h1, h2, h3⟩ := pathSampleSignal_eval
  have hmax2 : IsElderInteriorLocalMax (-pathSampleSignal) 2 := by
    rw [isElderInteriorLocalMax_def]; refine ⟨by decide, by decide, ?_, ?_⟩
    · intro _; rw [elderLt_def]
      exact Or.inl (by change -pathSampleSignal 1 < -pathSampleSignal 2; linarith)
    · intro _; rw [elderLt_def]
      exact Or.inl (by change -pathSampleSignal 3 < -pathSampleSignal 2; linarith)
  have hmax : Finset.univ.filter (IsElderInteriorLocalMax (-pathSampleSignal)) = {2} := by
    ext t; fin_cases t <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    · exact ⟨fun h ↦ absurd ((isElderInteriorLocalMax_def _ _).mp h).1 (by decide),
        fun h ↦ absurd h (by decide)⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      have hlt := ((isElderInteriorLocalMax_def _ _).mp h).2.2.1 (by decide)
      rw [elderLt_def] at hlt; rcases hlt with hlt | ⟨hlt, _⟩ <;>
        [change -pathSampleSignal 0 < -pathSampleSignal 1 at hlt;
         change -pathSampleSignal 0 = -pathSampleSignal 1 at hlt] <;> linarith
    · simp [hmax2]
    · exact ⟨fun h ↦ absurd ((isElderInteriorLocalMax_def _ _).mp h).2.1 (by decide),
        fun h ↦ absurd h (by decide)⟩
  have hbL : elderLeftMin (-pathSampleSignal) 2 = 1 := elderLeftMin_eq_of_singleton (by
    ext j; fin_cases j <;> simp only [mem_elderLeftValley_iff, Finset.mem_singleton] <;>
      try exact ⟨fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h (by decide)⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      have hlt := h.2 0 le_rfl (by decide); rw [elderLt_def] at hlt
      rcases hlt with hlt | ⟨hlt, _⟩ <;>
        [change -pathSampleSignal 0 < -pathSampleSignal 2 at hlt;
         change -pathSampleSignal 0 = -pathSampleSignal 2 at hlt] <;> linarith
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, fun s hs1 hs2 ↦ ?_⟩⟩
      have hs1' : s = 1 := by
        fin_cases s <;> first | rfl | exact absurd hs1 (by decide) | exact absurd hs2 (by decide)
      subst hs1'; rw [elderLt_def]
      exact Or.inl (by change -pathSampleSignal 1 < -pathSampleSignal 2; linarith))
  have hbR : elderRightMin (-pathSampleSignal) 2 = 3 := elderRightMin_eq_of_singleton (by
    ext j; fin_cases j <;> simp only [mem_elderRightValley_iff, Finset.mem_singleton] <;>
      try exact ⟨fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h (by decide)⟩
    refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, fun s hs1 hs2 ↦ ?_⟩⟩
    have hs3 : s = 3 := by fin_cases s <;> first | rfl | exact absurd hs1 (by decide)
    subst hs3; rw [elderLt_def]
    exact Or.inl (by change -pathSampleSignal 3 < -pathSampleSignal 2; linarith))
  have hpartner : elderPartner (-pathSampleSignal) 2 = 1 := by
    rw [elderPartner_def, hbL, hbR, ite_eq_right]
    intro h; rw [elderLt_def] at h; rcases h with h | ⟨h, _⟩ <;>
      [change -pathSampleSignal 1 < -pathSampleSignal 3 at h;
       change -pathSampleSignal 1 = -pathSampleSignal 3 at h] <;> linarith
  have hpos : pathPosPairs (-pathSampleSignal) = {(1, 2)} := by
    rw [pathPosPairs_def, hmax]
    simp only [Finset.singleton_val, Multiset.map_singleton, hpartner, Multiset.filter_singleton]
    rw [ite_eq_left (by change -pathSampleSignal 1 < -pathSampleSignal 2; linarith)]
  rw [pathNegPairs_def, hpos]; simp

/-- Unordered vertex pair `{1, 2}` appears with multiplicity `2` in `P_+(q) + P_-(q)` for
`q = (0, 2, 1, 3)`, and `‖q‖_per = 2`, `range(q) = 3`, `TV_disc(q) = 5`. -/
theorem pathSampleSignal_invariants :
    Multiset.count ({1, 2} : Finset (Fin 4))
        ((pathPosPairs pathSampleSignal + pathNegPairs pathSampleSignal).map
          fun p ↦ ({p.1, p.2} : Finset (Fin 4))) = 2 ∧
      pathPersistenceDist pathSampleSignal = 2 ∧ discreteRange pathSampleSignal = 3 ∧
      discreteTV pathSampleSignal = 5 := by
  have ⟨h0, h1, h2, h3⟩ := pathSampleSignal_eval
  have hdist : pathPersistenceDist pathSampleSignal = 2 := by
    rw [pathPersistenceDist_def, pathPosPairs_pathSampleSignal, pathNegPairs_pathSampleSignal]
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    have ha : |pathSampleSignal 1 - pathSampleSignal 2| = 1 := by rw [h1, h2]; norm_num
    have hb : |pathSampleSignal 2 - pathSampleSignal 1| = 1 := by rw [h1, h2]; norm_num
    linarith [ha, hb]
  have htv : discreteTV pathSampleSignal = 5 := by
    rw [discreteTV_def, Fin.sum_univ_three]
    change |pathSampleSignal 1 - pathSampleSignal 0| + |pathSampleSignal 2 - pathSampleSignal 1| +
      |pathSampleSignal 3 - pathSampleSignal 2| = 5
    rw [h0, h1, h2, h3]; norm_num
  have hrange : discreteRange pathSampleSignal = 3 := by
    linarith [pathPersistenceDist_add_discreteRange_eq_discreteTV pathSampleSignal]
  refine ⟨?_, hdist, hrange, htv⟩
  rw [pathPosPairs_pathSampleSignal, pathNegPairs_pathSampleSignal]; simp [Finset.pair_comm]

/-- Distributional total variation of `pathPLInterpolant x pathSampleSignal` on `(x 0, x 3)`
equals `ENNReal.ofReal 5`. -/
theorem totalVariationOn_pathSampleSignal {x : Fin 4 → ℝ} (hx : StrictMono x) :
    TauCeti.totalVariationOn MeasureTheory.volume
        ⟨Set.Ioo (x 0) (x (Fin.last 3)), isOpen_Ioo⟩
        (pathPLInterpolant x pathSampleSignal) = ENNReal.ofReal 5 := by
  rw [totalVariationOn_pathPLInterpolant hx, pathSampleSignal_invariants.2.2.2]

/-- Benchmark monotone signal `(1 / 2, 1, 3 / 2)` on `Fin 3`. -/
noncomputable def pathMonotoneSampleSignal : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]

/-- Coordinate evaluations of `AlgebraicTopology.pathMonotoneSampleSignal`. -/
@[simp] lemma pathMonotoneSampleSignal_zero : pathMonotoneSampleSignal 0 = 1 / 2 := by
  simp [pathMonotoneSampleSignal]

@[simp] lemma pathMonotoneSampleSignal_one : pathMonotoneSampleSignal 1 = 1 := by
  simp [pathMonotoneSampleSignal]

@[simp] lemma pathMonotoneSampleSignal_two : pathMonotoneSampleSignal 2 = 3 / 2 := by
  simp [pathMonotoneSampleSignal]

/-- Exact discrete total variation of `pathMonotoneSampleSignal`. -/
theorem discreteTV_pathMonotoneSampleSignal : discreteTV pathMonotoneSampleSignal = 1 := by
  rw [discreteTV_def, Fin.sum_univ_two]
  change |pathMonotoneSampleSignal 1 - pathMonotoneSampleSignal 0| +
    |pathMonotoneSampleSignal 2 - pathMonotoneSampleSignal 1| = 1
  simp; norm_num

/-- Positive witness of vanishing persistence distance for `pathMonotoneSampleSignal`. -/
theorem pathPersistenceDist_pathMonotoneSampleSignal :
    pathPersistenceDist pathMonotoneSampleSignal = 0 := by
  have h01 : pathMonotoneSampleSignal 0 ≤ pathMonotoneSampleSignal 1 := by simp; norm_num
  have h12 : pathMonotoneSampleSignal 1 ≤ pathMonotoneSampleSignal 2 := by simp; norm_num
  have h02 : pathMonotoneSampleSignal 0 ≤ pathMonotoneSampleSignal 2 := by simp; norm_num
  have hmono : Monotone pathMonotoneSampleSignal := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact le_rfl | exact h01 | exact h12 | exact h02
  exact (monotone_pathPersistenceDist_eq_zero hmono).2.2

end Witnesses

end AlgebraicTopology
