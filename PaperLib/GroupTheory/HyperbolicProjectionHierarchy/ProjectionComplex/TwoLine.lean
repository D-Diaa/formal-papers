module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.QuasiTree

/-!
# Closed-Form Geometry and Geodesicity of the Two-Line Quasi-Tree of Spaces

This module computes the exact metric geometry of the two-line quasi-tree blowup
`Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9` obtained by attaching a length-$9$ bridge
between the origins of two copies of $\mathbb{R}$. It proves that each line piece embeds
isometrically, gives closed-form piece-to-piece and piece-to-bridge distance formulas, and
establishes that `Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9` is a geodesic metric space
(`TauCeti.IsGeodesicSpace`).

## Main declarations

- `Metric.instMetricSpaceTwoLineQuasiTree`, `Metric.adj_twoLineBBFProj_zero_one`,
  `Metric.mem_twoLineBBFProj_zero`: metric space instance and canonical edge data for the two-line
  blowup.
- `Metric.dist_pieceIncl_self_twoLineBBFProj`, `Metric.dist_pieceIncl_ne_twoLineBBFProj`,
  `Metric.isometry_pieceIncl_twoLineBBFProj`: closed-form intra-piece and inter-piece distances
  and isometric piece embeddings.
- `Metric.twoLineBridge`, `Metric.twoLineBridge_def`, `Metric.twoLineBridge_zero`,
  `Metric.twoLineBridge_nine`, `Metric.dist_twoLineBridge_eq`,
  `Metric.dist_pieceIncl_zero_twoLineBridge`, `Metric.dist_twoLineBridge_pieceIncl_one`:
  unit-speed bridge parametrization and closed-form bridge distance formulas.
- `Metric.isGeodesicSpace_twoLineQuasiTree`: global `TauCeti.IsGeodesicSpace` structure on the
  two-line quasi-tree of spaces.
-/

public section

open Set

namespace Metric

/-! ### Closed-Form Geometry and Geodesicity of the Two-Line Quasi-Tree of Spaces -/

section TwoLineQuasiTree

/-- Metric space instance on `Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9`. -/
noncomputable instance instMetricSpaceTwoLineQuasiTree :
    MetricSpace (QuasiTreeOfSpaces twoLineBBFProj 3 9) :=
  isBBFProjection_twoLineBBFProj.metricSpaceQuasiTreeOfSpaces
    connected_projectionGraph_twoLineBBFProj (by norm_num : (0 : ℝ) < 9)

/-- Unique undirected edge `{0, 1}` in `Metric.projectionGraph Metric.twoLineBBFProj 3`. -/
theorem adj_twoLineBBFProj_zero_one : (projectionGraph twoLineBBFProj 3).Adj 0 1 :=
  ⟨by decide, by ext; simp⟩

/-- Origin membership $0 \in \pi_i(j)$ for `Metric.twoLineBBFProj`. -/
theorem mem_twoLineBBFProj_zero (i j : Fin 2) : (0 : ℝ) ∈ twoLineBBFProj i j := by simp

private def twoLineVertexDist (u v : Σ _ : Fin 2, ℝ) : ℝ :=
  if u.1 = v.1 then |u.2 - v.2| else |u.2| + 9 + |v.2|

private lemma twoLineVertexDist_triangle (u v w : Σ _ : Fin 2, ℝ) :
    twoLineVertexDist u w ≤ twoLineVertexDist u v + twoLineVertexDist v w := by
  rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; rcases w with ⟨k, z⟩
  have hxz : |x - z| ≤ |x| + |z| := by simpa [sub_eq_add_neg] using abs_add_le x (-z)
  have hxy : |y| - |x| ≤ |x - y| := abs_sub_comm y x ▸ abs_sub_abs_le_abs_sub y x
  have hyz : |y| - |z| ≤ |y - z| := abs_sub_abs_le_abs_sub y z
  have hzy : |z| - |y| ≤ |y - z| := abs_sub_comm z y ▸ abs_sub_abs_le_abs_sub z y
  have hyx : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
  simp only [twoLineVertexDist]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
    first | exact abs_sub_le x y z | linarith [abs_nonneg y]

private lemma dist_pieceIncl_twoLineBBFProj_eq (i j : Fin 2) (x y : ℝ) :
    dist (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i x)
      (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 j y) =
      twoLineVertexDist ⟨i, x⟩ ⟨j, y⟩ := by
  refine le_antisymm ?_ ?_
  · by_cases hij : i = j
    · subst hij; simpa [twoLineVertexDist, Real.dist_eq] using
        QuasiTreeOfSpaces.pieceIncl_dist_le (π := twoLineBBFProj) (K := 3)
          (by norm_num : (0 : ℝ) ≤ 9) i x y
    · have hadj : (projectionGraph twoLineBBFProj 3).Adj i j := ⟨hij, by ext; simp⟩
      have h1 := dist_triangle
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i x)
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i 0)
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 j y)
      have h2 := dist_triangle
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i 0)
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 j 0)
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 j y)
      have hx0 : dist (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i x)
          (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i 0) ≤ |x| := by
        simpa [Real.dist_eq] using QuasiTreeOfSpaces.pieceIncl_dist_le (π := twoLineBBFProj)
          (K := 3) (by norm_num : (0 : ℝ) ≤ 9) i x 0
      have h0y : dist (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 j 0)
          (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 j y) ≤ |y| := by
        simpa [Real.dist_eq] using QuasiTreeOfSpaces.pieceIncl_dist_le (π := twoLineBBFProj)
          (K := 3) (by norm_num : (0 : ℝ) ≤ 9) j 0 y
      have hmid := QuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj (L := 9) (by norm_num) hadj
        (mem_twoLineBBFProj_zero i j) (mem_twoLineBBFProj_zero j i)
      simp only [twoLineVertexDist, hij, ↓reduceIte]; linarith
  · exact QuasiTreeOfSpaces.le_dist_pieceIncl_of_triangle
      isBBFProjection_twoLineBBFProj.nonempty_proj connected_projectionGraph_twoLineBBFProj
      (f := twoLineVertexDist) (fun u ↦ by simp [twoLineVertexDist]) twoLineVertexDist_triangle
      (fun k p p' ↦ by simp [twoLineVertexDist, Real.dist_eq])
      (fun k l hadj p hp q hq ↦ by
        rw [twoLineBBFProj_apply] at hp hq
        rcases mem_singleton_iff.mp hp with rfl; rcases mem_singleton_iff.mp hq with rfl
        simp [twoLineVertexDist, hadj.1]) i j x y

/-- Each line piece $\mathbb{R}$ embeds isometrically into
`Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9` with intra-piece distance $|x - y|$. -/
theorem dist_pieceIncl_self_twoLineBBFProj (i : Fin 2) (x y : ℝ) :
    dist (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i x)
      (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i y) = |x - y| := by
  rw [dist_pieceIncl_twoLineBBFProj_eq]; simp [twoLineVertexDist]

/-- Closed-form inter-piece distance on `Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9`: for
$i \ne j$, $\mathrm{dist}(\iota_i(x), \iota_j(y)) = |x| + 9 + |y|$. -/
theorem dist_pieceIncl_ne_twoLineBBFProj {i j : Fin 2} (hij : i ≠ j) (x y : ℝ) :
    dist (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i x)
      (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 j y) = |x| + 9 + |y| := by
  rw [dist_pieceIncl_twoLineBBFProj_eq]; simp [twoLineVertexDist, hij]

/-- Isometric embedding of each piece $\mathbb{R}$ into
`Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9`. -/
theorem isometry_pieceIncl_twoLineBBFProj (i : Fin 2) :
    Isometry (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i) :=
  Isometry.of_dist_eq fun x y ↦ by rw [dist_pieceIncl_self_twoLineBBFProj, Real.dist_eq]

/-- Unit-speed bridge curve $t \mapsto u_t$ ($t \in [0, 9]$) along the attached edge of length $9$
between $(0, 0)$ and $(1, 0)$ in `Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9`. -/
@[expose] noncomputable def twoLineBridge (t : ℝ) : QuasiTreeOfSpaces twoLineBBFProj 3 9 :=
  QuasiTreeOfSpaces.edgeCurve 9 adj_twoLineBBFProj_zero_one
    (mem_twoLineBBFProj_zero 0 1) (mem_twoLineBBFProj_zero 1 0) (t / 9)

/-- Definitional unfolding of `Metric.twoLineBridge` in terms of `QuasiTreeOfSpaces.edgeCurve`. -/
theorem twoLineBridge_def (t : ℝ) :
    twoLineBridge t = QuasiTreeOfSpaces.edgeCurve 9 adj_twoLineBBFProj_zero_one
      (mem_twoLineBBFProj_zero 0 1) (mem_twoLineBBFProj_zero 1 0) (t / 9) := rfl

/-- At `t = 0`, `Metric.twoLineBridge` equals the origin of piece `0`. -/
@[simp] theorem twoLineBridge_zero :
    twoLineBridge 0 = QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 0 0 := by
  rw [twoLineBridge_def, zero_div]; exact QuasiTreeOfSpaces.edgeCurve_zero (by norm_num) _ _ _

/-- At `t = 9`, `Metric.twoLineBridge` equals the origin of piece `1`. -/
@[simp] theorem twoLineBridge_nine :
    twoLineBridge 9 = QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 1 0 := by
  rw [twoLineBridge_def, div_self (by norm_num)]
  exact QuasiTreeOfSpaces.edgeCurve_one (by norm_num) _ _ _

/-- Isometric unit-speed distance $\mathrm{dist}(u_s, u_t) = |s - t|$ along `Metric.twoLineBridge`
for $s, t \in [0, 9]$. -/
theorem dist_twoLineBridge_eq {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 9) (ht : t ∈ Icc (0 : ℝ) 9) :
    dist (twoLineBridge s) (twoLineBridge t) = |s - t| := by
  rw [twoLineBridge_def, twoLineBridge_def, QuasiTreeOfSpaces.dist_edgeCurve_eq (by norm_num) _ _ _
    ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9), div_mul_cancel₀ _ (by norm_num)]

/-- Closed-form distance $\mathrm{dist}(\iota_0(x), u_t) = |x| + t$ from piece $0$ to the attached
bridge point `Metric.twoLineBridge t` for $t \in [0, 9]$. -/
theorem dist_pieceIncl_zero_twoLineBridge (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 9) :
    dist (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 0 x) (twoLineBridge t) = |x| + t := by
  rw [twoLineBridge_def, QuasiTreeOfSpaces.dist_pieceIncl_edgeCurve_eq (X := fun _ : Fin 2 ↦ ℝ)
    (π := twoLineBBFProj) (K := 3) (L := 9) (by norm_num) 0 x _ _ _
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, dist_pieceIncl_self_twoLineBBFProj,
    dist_pieceIncl_ne_twoLineBBFProj (by decide : (0 : Fin 2) ≠ 1)]
  rw [sub_zero, abs_zero, add_zero, div_mul_cancel₀ _ (by norm_num),
    show (1 - t / 9) * 9 = 9 - t by ring, min_eq_left (by linarith [ht.2])]

/-- Closed-form distance $\mathrm{dist}(u_t, \iota_1(y)) = (9 - t) + |y|$ from the attached bridge
point `Metric.twoLineBridge t` ($t \in [0, 9]$) to piece $1$. -/
theorem dist_twoLineBridge_pieceIncl_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 9) (y : ℝ) :
    dist (twoLineBridge t) (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 1 y) =
      (9 - t) + |y| := by
  rw [dist_comm, twoLineBridge_def, QuasiTreeOfSpaces.dist_pieceIncl_edgeCurve_eq
    (X := fun _ : Fin 2 ↦ ℝ) (π := twoLineBBFProj) (K := 3) (L := 9) (by norm_num) 1 y _ _ _
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, dist_pieceIncl_self_twoLineBBFProj,
    dist_pieceIncl_ne_twoLineBBFProj (by decide : (1 : Fin 2) ≠ 0)]
  rw [sub_zero, abs_zero, add_zero, div_mul_cancel₀ _ (by norm_num),
    show (1 - t / 9) * 9 = 9 - t by ring, min_eq_right (by linarith [ht.1]), add_comm]

private lemma exists_isGeodesicSegment_of_dist_eq_add {M : Type*} [MetricSpace M] {x y z : M}
    {γ₁ γ₂ : ℝ → M} (h₁ : TauCeti.IsGeodesicSegment γ₁ x y)
    (h₂ : TauCeti.IsGeodesicSegment γ₂ y z) (hcol : dist x z = dist x y + dist y z) :
    ∃ γ : ℝ → M, TauCeti.IsGeodesicSegment γ x z := by
  by_cases hxy0 : dist x y = 0; · exact eq_of_dist_eq_zero hxy0 ▸ ⟨γ₂, h₂⟩
  by_cases hyz0 : dist y z = 0; · exact eq_of_dist_eq_zero hyz0 ▸ ⟨γ₁, h₁⟩
  have hxy_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy0)
  have hyz_pos : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm hyz0)
  have hxz_pos : 0 < dist x z := by linarith
  let a : ℝ := dist x y / dist x z
  have ha0 : 0 < a := div_pos hxy_pos hxz_pos
  have ha1 : a < 1 := (div_lt_one hxz_pos).mpr (by linarith)
  have h1a : 0 < 1 - a := by linarith
  have ha_mul : a * dist x z = dist x y := div_mul_cancel₀ _ hxz_pos.ne'
  have h1a_mul : (1 - a) * dist x z = dist y z := by linear_combination -ha_mul + hcol
  let γ : ℝ → M := fun t ↦ if t ≤ a then γ₁ (t / a) else γ₂ ((t - a) / (1 - a))
  have hγR (u : ℝ) (hu : a ≤ u) : γ u = γ₂ ((u - a) / (1 - a)) := by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · simp [γ, div_self ha0.ne', h₁.target, h₂.source]
    · simp [γ, not_le.mpr hlt]
  have hdistL {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hva : v ≤ a) :
      dist (γ u) (γ v) = (v - u) * dist x z := by
    simp only [γ, huv.trans hva, hva, ↓reduceIte]
    rw [h₁.dist_eq _ ⟨div_nonneg hu ha0.le, (div_le_one ha0).mpr (huv.trans hva)⟩
      _ ⟨div_nonneg (hu.trans huv) ha0.le, (div_le_one ha0).mpr hva⟩,
      abs_sub_comm, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv) ha0.le), ← ha_mul]
    field_simp [ha0.ne']
  have hdistR {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
      dist (γ u) (γ v) = (v - u) * dist x z := by
    rw [hγR u hau, hγR v (hau.trans huv), h₂.dist_eq _
      ⟨div_nonneg (sub_nonneg.mpr hau) h1a.le, (div_le_one h1a).mpr (by linarith)⟩ _
      ⟨div_nonneg (sub_nonneg.mpr (hau.trans huv)) h1a.le, (div_le_one h1a).mpr (by linarith)⟩,
      abs_sub_comm, ← sub_div, sub_sub_sub_cancel_right,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv) h1a.le), ← h1a_mul]
    field_simp [h1a.ne']
  refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le (by simp [γ, ha0.le, h₁.source])
    (by simp [γ, not_le.mpr ha1, div_self h1a.ne', h₂.target]) fun s hs t ht hst ↦ ?_⟩
  by_cases hta : t ≤ a; · exact (hdistL hs.1 hst hta).le
  by_cases has : a ≤ s; · exact (hdistR has hst ht.2).le
  have htri := dist_triangle (γ s) (γ a) (γ t)
  rw [hdistL hs.1 (le_of_not_ge has) le_rfl, hdistR le_rfl (le_of_not_ge hta) ht.2] at htri
  linarith

private lemma twoLinePoint_cases (z : QuasiTreeOfSpaces twoLineBBFProj 3 9) :
    (∃ x : ℝ, z = QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 0 x) ∨
      (∃ y : ℝ, z = QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 1 y) ∨
      (∃ t ∈ Icc (0 : ℝ) 9, z = twoLineBridge t) := by
  have hL9 : (0 : ℝ) ≤ 9 := by norm_num
  rcases QuasiTreeOfSpaces.eq_pieceIncl_or_eq_edgeCurve hL9 z with
      ⟨i, x, rfl⟩ | ⟨i, j, hadj, p, hp, q, hq, s, hs, rfl⟩
  · fin_cases i <;> [exact Or.inl ⟨x, rfl⟩; exact Or.inr (Or.inl ⟨x, rfl⟩)]
  · rw [twoLineBBFProj_apply] at hp hq
    rcases mem_singleton_iff.mp hp with rfl; rcases mem_singleton_iff.mp hq with rfl
    fin_cases i <;> fin_cases j
    · exact False.elim (hadj.1 rfl)
    · refine Or.inr (Or.inr ⟨s * 9, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩)
      rw [twoLineBridge_def, mul_div_cancel_right₀ s (by norm_num)]
    · refine Or.inr (Or.inr ⟨(1 - s) * 9, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩)
      rw [twoLineBridge_def, mul_div_cancel_right₀ (1 - s) (by norm_num)]
      exact QuasiTreeOfSpaces.edgeCurve_symm hL9 adj_twoLineBBFProj_zero_one
        (mem_twoLineBBFProj_zero 0 1) (mem_twoLineBBFProj_zero 1 0) hs
    · exact False.elim (hadj.1 rfl)

/-- The concrete two-line blowup `Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9` is a geodesic
metric space (`TauCeti.IsGeodesicSpace`). -/
theorem isGeodesicSpace_twoLineQuasiTree :
    TauCeti.IsGeodesicSpace (QuasiTreeOfSpaces twoLineBBFProj 3 9) := by
  have hseg_line (i : Fin 2) (x y : ℝ) :
      ∃ γ, TauCeti.IsGeodesicSegment γ
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i x)
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 i y) :=
    ⟨_, (TauCeti.isGeodesicSegment_lineMap x y).comp_isometry (isometry_pieceIncl_twoLineBBFProj i)⟩
  have hbridge_base : TauCeti.IsGeodesicSegment
      (QuasiTreeOfSpaces.edgeCurve 9 adj_twoLineBBFProj_zero_one
        (mem_twoLineBBFProj_zero 0 1) (mem_twoLineBBFProj_zero 1 0))
      (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 0 0)
      (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 1 0) :=
    QuasiTreeOfSpaces.isGeodesicSegment_edgeCurve isBBFProjection_twoLineBBFProj.nonempty_proj
      connected_projectionGraph_twoLineBBFProj (by norm_num : (0 : ℝ) < 9)
      adj_twoLineBBFProj_zero_one _ _
  have hseg_bridge {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 9) (ht : t ∈ Icc (0 : ℝ) 9) :
      ∃ γ, TauCeti.IsGeodesicSegment γ (twoLineBridge s) (twoLineBridge t) := by
    rw [twoLineBridge_def, twoLineBridge_def]
    exact ⟨_, hbridge_base.comp_lineMap ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 9 := ⟨le_rfl, by norm_num⟩
  have h9_mem : (9 : ℝ) ∈ Icc (0 : ℝ) 9 := ⟨by norm_num, le_rfl⟩
  have hseg_0_bridge (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 9) :
      ∃ γ, TauCeti.IsGeodesicSegment γ
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 0 x) (twoLineBridge t) := by
    obtain ⟨γ₁, hγ₁⟩ := hseg_line 0 x 0; obtain ⟨γ₂, hγ₂⟩ := hseg_bridge h0_mem ht
    rw [twoLineBridge_zero] at hγ₂
    refine exists_isGeodesicSegment_of_dist_eq_add hγ₁ hγ₂ ?_
    rw [dist_pieceIncl_zero_twoLineBridge x ht, dist_pieceIncl_self_twoLineBBFProj,
      ← twoLineBridge_zero, dist_twoLineBridge_eq h0_mem ht]; simp [abs_of_nonneg ht.1]
  have hseg_bridge_1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 9) (y : ℝ) :
      ∃ γ, TauCeti.IsGeodesicSegment γ
        (twoLineBridge t) (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 1 y) := by
    obtain ⟨γ₁, hγ₁⟩ := hseg_bridge ht h9_mem; obtain ⟨γ₂, hγ₂⟩ := hseg_line 1 0 y
    rw [twoLineBridge_nine] at hγ₁
    refine exists_isGeodesicSegment_of_dist_eq_add hγ₁ hγ₂ ?_
    rw [dist_twoLineBridge_pieceIncl_one ht y, dist_pieceIncl_self_twoLineBBFProj,
      ← twoLineBridge_nine, dist_twoLineBridge_eq ht h9_mem]
    simp [abs_sub_comm t 9, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have hseg_0_1 (x y : ℝ) :
      ∃ γ, TauCeti.IsGeodesicSegment γ
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 0 x)
        (QuasiTreeOfSpaces.pieceIncl twoLineBBFProj 3 9 1 y) := by
    obtain ⟨γ₁, hγ₁⟩ := hseg_0_bridge x h9_mem; obtain ⟨γ₂, hγ₂⟩ := hseg_line 1 0 y
    rw [twoLineBridge_nine] at hγ₁
    refine exists_isGeodesicSegment_of_dist_eq_add hγ₁ hγ₂ ?_
    rw [dist_pieceIncl_ne_twoLineBBFProj (by decide : (0 : Fin 2) ≠ 1) x y,
      dist_pieceIncl_ne_twoLineBBFProj (by decide : (0 : Fin 2) ≠ 1) x 0,
      dist_pieceIncl_self_twoLineBBFProj]; simp
  refine ⟨fun a b ↦ ?_⟩
  rcases twoLinePoint_cases a with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩ <;>
    rcases twoLinePoint_cases b with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩ | ⟨t₂, ht₂, rfl⟩
  · exact hseg_line 0 x₁ x₂
  · exact hseg_0_1 x₁ y₂
  · exact hseg_0_bridge x₁ ht₂
  · exact let ⟨_, hγ⟩ := hseg_0_1 x₂ y₁; ⟨_, hγ.reverse⟩
  · exact hseg_line 1 y₁ y₂
  · exact let ⟨_, hγ⟩ := hseg_bridge_1 ht₂ y₁; ⟨_, hγ.reverse⟩
  · exact let ⟨_, hγ⟩ := hseg_0_bridge x₂ ht₁; ⟨_, hγ.reverse⟩
  · exact hseg_bridge_1 ht₁ y₂
  · exact hseg_bridge ht₁ ht₂
end TwoLineQuasiTree

end Metric

end
