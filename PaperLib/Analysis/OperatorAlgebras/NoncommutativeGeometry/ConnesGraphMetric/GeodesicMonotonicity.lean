module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.ConnesGraphMetric.GraphDirac

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Geodesic Upper Bounds, Bridge Exactness, and Subgraph Monotonicity

This module proves that Connes' spectral distance on a finite weighted simple graph is bounded
above by the extended geodesic walk distance, agrees with the single-edge weight (and geodesic
distance) across bridges, and increases monotonically under vertex restriction, vertex deletion,
and induced-subgraph compression.

## Main declarations

* `SimpleGraph.connesDist_le_geodesicDist`: geodesic upper bound
  `D.connesDist x y ≤ G.geodesicDist D x y` on finite vertex sets.
* `SimpleGraph.IsCompatibleDirac.geodesicDist_eq_edgeWeight_of_isBridge`,
  `SimpleGraph.IsCompatibleDirac.connesDist_eq_edgeWeight_of_isBridge`,
  `SimpleGraph.IsCompatibleDirac.connesDist_eq_geodesicDist_of_isBridge`: exactness of geodesic
  and Connes spectral distances along bridges `G.IsBridge s(x, y)`.
* `Matrix.IsAdmissibleDiag.restrictVerts`, `Matrix.connesDist_le_restrictVerts`,
  `Matrix.connesDist_le_deleteVert`, `Matrix.connesDist_le_induceVerts`,
  `Matrix.connesDist_induceVerts_eq_restrictVerts`: monotonicity under zero-extended vertex
  restriction, single-vertex deletion, and principal compression, and equality between compressed
  and zero-extended Connes distances on `S × S`.

## Source correspondence

Corresponds to `ConnesGraphMetric/GeodesicMonotonicity.tex`
(`\label{sec:cgm-geodesic-monotonicity}`):
* `\label{prop:cgm-geodesic-bridge}`: `SimpleGraph.connesDist_le_geodesicDist`,
  `SimpleGraph.IsCompatibleDirac.geodesicDist_eq_edgeWeight_of_isBridge`,
  `SimpleGraph.IsCompatibleDirac.connesDist_eq_edgeWeight_of_isBridge`,
  `SimpleGraph.IsCompatibleDirac.connesDist_eq_geodesicDist_of_isBridge`.
* `\label{prop:cgm-vertex-deletion}`: `Matrix.IsAdmissibleDiag.restrictVerts`,
  `Matrix.connesDist_le_restrictVerts`, `Matrix.connesDist_le_deleteVert`,
  `Matrix.connesDist_le_induceVerts`, `Matrix.connesDist_induceVerts_eq_restrictVerts`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal

/-! ### Geodesic upper bound and exactness on bridges -/

namespace SimpleGraph

section GeodesicAndBridges

private lemma Walk.edgeWeight_le_diracLength_of_mem_edges {V : Type*} {G : SimpleGraph V}
    {D : Matrix V V ℝ} (hSymm : D.IsSymm) {a b : V} :
    ∀ {u v : V} {p : G.Walk u v}, s(a, b) ∈ p.edges → D.edgeWeight a b ≤ p.diracLength D
  | _, _, .nil, he => by simp at he
  | _, _, .cons _ q, he => by
    rw [Walk.edges_cons, List.mem_cons] at he
    rw [Walk.diracLength_cons]
    rcases he with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact le_self_add
      · rw [h1, h2, hSymm.edgeWeight_symm]; exact le_self_add
    · exact (Walk.edgeWeight_le_diracLength_of_mem_edges hSymm hmem).trans le_add_self

/-- Along any bridge `s(x, y)` of `G`, the geodesic walk distance `G.geodesicDist D x y` of a
compatible Dirac matrix `D` equals the single-edge weight `D.edgeWeight x y`. -/
theorem IsCompatibleDirac.geodesicDist_eq_edgeWeight_of_isBridge {V : Type*}
    {G : SimpleGraph V} {D : Matrix V V ℝ} (hD : G.IsCompatibleDirac D)
    {x y : V} (hb : G.IsBridge s(x, y)) : G.geodesicDist D x y = D.edgeWeight x y := by
  have hxy : x ≠ y := by rintro rfl; exact isBridge_iff.mp hb Reachable.rfl
  by_cases hr : G.Reachable x y
  · have hadj : G.Adj x y := hb.reachable_iff_adj.mp hr
    refine le_antisymm ?_ ?_
    · simpa using geodesicDist_le_diracLength D (Walk.cons hadj Walk.nil)
    · rw [geodesicDist_def]
      exact le_iInf fun p ↦ Walk.edgeWeight_le_diracLength_of_mem_edges hD.isSymm
        (isBridge_iff_forall_walk_mem_edges.mp hb p)
  · have hd0 : D x y = 0 := hD.eq_zero_of_not_adj hxy fun h ↦ hr h.reachable
    have hempty : IsEmpty (G.Walk x y) := ⟨fun p ↦ hr ⟨p⟩⟩
    rw [geodesicDist_def, iInf_of_empty, Matrix.edgeWeight_eq_top_iff.mpr hd0.le]

section FiniteGeodesicAndBridges
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma ofReal_abs_sub_le_diracLength {G : SimpleGraph V} {D : Matrix V V ℝ} {a : V → ℝ}
    (ha : D.IsAdmissibleDiag a) :
    ∀ {u v : V} (p : G.Walk u v), ENNReal.ofReal |a u - a v| ≤ p.diracLength D
  | _, _, .nil => by simp
  | u₀, v₀, .cons (v := w₀) _ q => by
    rw [Walk.diracLength_cons]
    by_cases hpos : 0 < D u₀ w₀
    · have hnorm : ‖⁅Matrix.diagonal a, D⁆‖ ≤ 1 := Matrix.isAdmissibleDiag_real_iff.mp ha
      have hentry : ‖(⁅Matrix.diagonal a, D⁆) u₀ w₀‖ ≤ 1 :=
        (Matrix.norm_apply_le_l2_opNorm (⁅Matrix.diagonal a, D⁆) u₀ w₀).trans hnorm
      rw [Matrix.commutator_diagonal_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hpos] at hentry
      have hstep : |a u₀ - a w₀| ≤ (D u₀ w₀)⁻¹ := by
        rw [← one_div]; exact (le_div_iff₀ hpos).mpr hentry
      calc ENNReal.ofReal |a u₀ - a v₀|
          ≤ ENNReal.ofReal (|a u₀ - a w₀| + |a w₀ - a v₀|) :=
            ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
        _ = ENNReal.ofReal |a u₀ - a w₀| + ENNReal.ofReal |a w₀ - a v₀| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ D.edgeWeight u₀ w₀ + q.diracLength D := by
            rw [Matrix.edgeWeight_of_pos hpos]
            exact add_le_add (ENNReal.ofReal_le_ofReal hstep)
              (ofReal_abs_sub_le_diracLength ha q)
    · simp [Matrix.edgeWeight_eq_top_iff.mpr (not_lt.mp hpos)]

/-- **Geodesic upper bound**: for any simple graph `G` on a finite vertex set `V` and any real
matrix `D : Matrix V V ℝ`, `D.connesDist x y ≤ G.geodesicDist D x y`. -/
theorem connesDist_le_geodesicDist (G : SimpleGraph V) (D : Matrix V V ℝ) (x y : V) :
    D.connesDist x y ≤ G.geodesicDist D x y := by
  rw [geodesicDist_def]
  exact le_iInf fun p ↦ Matrix.connesDist_le_iff_real.mpr fun _ ha ↦
    ofReal_abs_sub_le_diracLength ha p

/-- Along any bridge `s(x, y)` of `G`, the Connes spectral distance `D.connesDist x y` of a
compatible Dirac matrix `D` equals `D.edgeWeight x y`. -/
theorem IsCompatibleDirac.connesDist_eq_edgeWeight_of_isBridge {G : SimpleGraph V}
    {D : Matrix V V ℝ} (hD : G.IsCompatibleDirac D) {x y : V} (hb : G.IsBridge s(x, y)) :
    D.connesDist x y = D.edgeWeight x y := by
  have hxy : x ≠ y := by rintro rfl; exact isBridge_iff.mp hb Reachable.rfl
  refine le_antisymm
    ((G.connesDist_le_geodesicDist D x y).trans_eq
      (hD.geodesicDist_eq_edgeWeight_of_isBridge hb)) ?_
  by_cases hpos : 0 < D x y
  · classical
    let H : SimpleGraph V := G.deleteEdges {s(x, y)}
    have hnot : ¬ H.Reachable x y := isBridge_iff.mp hb
    let b : V → ℝ := fun u ↦ if H.Reachable x u then (D x y)⁻¹ else 0
    let M : Matrix V V ℝ := ⁅Matrix.diagonal b, D⁆
    have hM_entry (i j : V) :
        M i j = if i = x ∧ j = y then 1 else if i = y ∧ j = x then -1 else 0 := by
      simp only [M, Matrix.commutator_diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [sub_self, zero_mul]
        split_ifs with h1 h2
        · exact (hxy (h1.1.symm.trans h1.2)).elim
        · exact (hxy (h2.2.symm.trans h2.1)).elim
        · rfl
      · by_cases he : s(i, j) = s(x, y)
        · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; simp [b, Reachable.rfl, hnot, inv_mul_cancel₀ hpos.ne']
          · rw [h1, h2, hD.isSymm.apply x y]
            simp [b, Reachable.rfl, hnot, hxy.symm, inv_mul_cancel₀ hpos.ne']
        · have hne1 : ¬ (i = x ∧ j = y) := fun ⟨rfl, rfl⟩ ↦ he rfl
          have hne2 : ¬ (i = y ∧ j = x) := fun ⟨rfl, rfl⟩ ↦ he Sym2.eq_swap
          simp only [hne1, hne2, ↓reduceIte]
          by_cases hadj : G.Adj i j
          · have hHadj : H.Adj i j := by
              rw [deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨hadj, he⟩
            have hiff : H.Reachable x i ↔ H.Reachable x j :=
              ⟨fun h ↦ h.trans hHadj.reachable, fun h ↦ h.trans hHadj.symm.reachable⟩
            simp [b, hiff]
          · rw [hD.eq_zero_of_not_adj hij hadj, mul_zero]
    have hb_adm : D.IsAdmissibleDiag b := by
      rw [Matrix.isAdmissibleDiag_real_iff, Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      let Mu : EuclideanSpace ℝ V :=
        (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M u
      refine (sq_le_sq₀ (norm_nonneg Mu) (mul_nonneg zero_le_one (norm_nonneg u))).mp ?_
      rw [one_mul]
      have hMu_x : Mu.ofLp x = u.ofLp y := by
        simp only [Mu, Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearEquiv.trans_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, hM_entry]
        rw [Finset.sum_eq_single y]
        · simp
        · intro j _ hjy; simp [hjy, hxy]
        · intro hy; exact (hy (Finset.mem_univ y)).elim
      have hMu_y : Mu.ofLp y = -u.ofLp x := by
        simp only [Mu, Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearEquiv.trans_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, hM_entry]
        rw [Finset.sum_eq_single x]
        · simp [hxy.symm]
        · intro j _ hjx; simp [hjx, hxy.symm]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      have hMu_other {i : V} (hix : i ≠ x) (hiy : i ≠ y) : Mu.ofLp i = 0 := by
        simp only [Mu, Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearEquiv.trans_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, hM_entry]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hix, hiy]
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hsub : (∑ i : V, (Mu.ofLp i) ^ 2) = ∑ i ∈ ({x, y} : Finset V), (Mu.ofLp i) ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hMu_other hi.1 hi.2]
      have hpair : (u.ofLp x) ^ 2 + (u.ofLp y) ^ 2 =
          ∑ i ∈ ({x, y} : Finset V), (u.ofLp i) ^ 2 :=
        (Finset.sum_pair (f := fun i : V ↦ (u.ofLp i) ^ 2) hxy).symm
      rw [hsub, Finset.sum_pair hxy, hMu_x, hMu_y, neg_sq, add_comm ((u.ofLp y) ^ 2), hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hle := Matrix.le_connesDist_of_isAdmissibleDiag_real hb_adm x y
    simpa [b, Reachable.rfl, hnot, Matrix.edgeWeight_of_pos hpos, abs_of_pos (inv_pos.mpr hpos)]
      using hle
  · have hd0 : D x y = 0 := le_antisymm (not_lt.mp hpos) (hD.nonneg x y)
    have hdel : D.deleteEdge s(x, y) = D := by
      ext i j; simp only [Matrix.deleteEdge_apply]; split_ifs with h
      · rcases Sym2.eq_iff.mp h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hd0]
        · rw [h1, h2, hD.isSymm.apply x y, hd0]
      · rfl
    have htop : D.connesDist x y = ⊤ := by
      rw [← hdel]
      exact (hD.deleteEdge s(x, y)).connesDist_eq_top_of_not_reachable (isBridge_iff.mp hb)
    rw [htop]; exact le_top

/-- **Bridge exactness**: when `s(x, y)` is a bridge of `G`, the Connes spectral distance equals
the geodesic walk distance: `D.connesDist x y = G.geodesicDist D x y`. -/
theorem IsCompatibleDirac.connesDist_eq_geodesicDist_of_isBridge {G : SimpleGraph V}
    {D : Matrix V V ℝ} (hD : G.IsCompatibleDirac D) {x y : V} (hb : G.IsBridge s(x, y)) :
    D.connesDist x y = G.geodesicDist D x y :=
  (hD.connesDist_eq_edgeWeight_of_isBridge hb).trans
    (hD.geodesicDist_eq_edgeWeight_of_isBridge hb).symm

end FiniteGeodesicAndBridges

end GeodesicAndBridges

end SimpleGraph

/-! ### Vertex deletion and induced-subgraph monotonicity -/

namespace Matrix

section SubgraphMonotonicity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Zero-extending rows and columns outside `S : Set V` preserves diagonal admissibility:
if `D.IsAdmissibleDiag a`, then `(D.restrictVerts S).IsAdmissibleDiag a`. -/
theorem IsAdmissibleDiag.restrictVerts {𝕜 : Type*} [RCLike 𝕜] {D : Matrix V V ℝ} {a : V → 𝕜}
    (ha : D.IsAdmissibleDiag a) (S : Set V) : (D.restrictVerts S).IsAdmissibleDiag a := by
  classical
  rw [isAdmissibleDiag_iff] at ha ⊢
  let P : Matrix V V 𝕜 := Matrix.diagonal fun u ↦ if u ∈ S then (1 : 𝕜) else 0
  have hP : ‖P‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun u ↦ by split_ifs <;> simp
  have hcomm : ⁅Matrix.diagonal a, (D.restrictVerts S).map (algebraMap ℝ 𝕜)⁆ =
      P * ⁅Matrix.diagonal a, D.map (algebraMap ℝ 𝕜)⁆ * P := by
    ext i j
    simp only [P, commutator_diagonal_apply, mul_diagonal, diagonal_mul, map_apply,
      restrictVerts_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  rw [hcomm]
  have hPM : ‖P * ⁅Matrix.diagonal a, D.map (algebraMap ℝ 𝕜)⁆‖ ≤ 1 := (l2_opNorm_mul _ _).trans
    ((mul_le_mul hP ha (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  exact (l2_opNorm_mul _ _).trans
    ((mul_le_mul hPM hP (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- Restricting `D` to `S : Set V` by zeroing rows and columns outside `S` weakly increases the
Connes spectral distance on all vertex pairs. -/
theorem connesDist_le_restrictVerts (D : Matrix V V ℝ) (S : Set V) (x y : V) :
    D.connesDist x y ≤ (D.restrictVerts S).connesDist x y :=
  connesDist_le_iff_real.mpr fun _ ha ↦
    le_connesDist_of_isAdmissibleDiag_real (ha.restrictVerts S) x y

/-- Deleting a single vertex `z : V` (zeroing row and column `z`) weakly increases `connesDist`. -/
theorem connesDist_le_deleteVert (D : Matrix V V ℝ) (z x y : V) :
    D.connesDist x y ≤ (D.deleteVert z).connesDist x y := by
  rw [deleteVert_def]; exact connesDist_le_restrictVerts D {z}ᶜ x y

/-- Inducing `D` onto a vertex subset `S : Set V` weakly increases `connesDist` on `S`. -/
theorem connesDist_le_induceVerts (D : Matrix V V ℝ) (S : Set V) [Fintype S] [DecidableEq S]
    (x y : S) : D.connesDist x.1 y.1 ≤ (D.induceVerts S).connesDist x y :=
  connesDist_le_iff_real.mpr fun _ ha ↦
    le_connesDist_of_isAdmissibleDiag_real (ha.induceVerts S) x y

/-- On `S × S`, the Connes spectral distance of the principal compression `D.induceVerts S` agrees
with that of the zero-extended restriction `D.restrictVerts S`. -/
theorem connesDist_induceVerts_eq_restrictVerts (D : Matrix V V ℝ) (S : Set V)
    [Fintype S] [DecidableEq S] (x y : S) :
    (D.induceVerts S).connesDist x y = (D.restrictVerts S).connesDist x.1 y.1 := by
  refine le_antisymm ?_ ?_
  · rw [connesDist_le_iff_real]; intro c hc; classical
    let a : V → ℝ := fun u ↦ if hu : u ∈ S then c ⟨u, hu⟩ else 0
    let M : Matrix V V ℝ := ⁅Matrix.diagonal a, D.restrictVerts S⁆
    let MS : Matrix S S ℝ := ⁅Matrix.diagonal c, D.induceVerts S⁆
    have hMS : ‖MS‖ ≤ 1 := isAdmissibleDiag_real_iff.mp hc
    have ha : (D.restrictVerts S).IsAdmissibleDiag a := by
      rw [isAdmissibleDiag_real_iff, l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul]
      let uS : EuclideanSpace ℝ S := WithLp.toLp 2 fun i : S ↦ u.ofLp i.1
      let wV : EuclideanSpace ℝ V :=
        (toEuclideanLin.trans LinearMap.toContinuousLinearMap) M u
      let wS : EuclideanSpace ℝ S := (EuclideanSpace.equiv S ℝ).symm (MS *ᵥ uS.ofLp)
      have huS : ‖uS‖ ≤ ‖u‖ := by
        refine (sq_le_sq₀ (norm_nonneg uS) (norm_nonneg u)).mp ?_
        simp only [EuclideanSpace.norm_sq_eq, uS]
        rw [← Finset.sum_image (f := fun v : V ↦ ‖u.ofLp v‖ ^ 2) (g := Subtype.val)
          fun _ _ _ _ h ↦ Subtype.ext h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      have hw_eq : ‖wV‖ = ‖wS‖ := by
        refine (sq_eq_sq₀ (norm_nonneg wV) (norm_nonneg wS)).mp ?_
        simp only [EuclideanSpace.norm_sq_eq]
        have hzero {v : V} (hv : v ∉ S) : wV.ofLp v = 0 := by
          simp only [wV, M, toEuclideanLin, toLpLin_apply, LinearEquiv.trans_apply,
            LinearMap.coe_toContinuousLinearMap', mulVec, dotProduct, commutator_diagonal_apply]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [restrictVerts_apply_of_not_mem_left D hv j, mul_zero, zero_mul]
        have hin (i : S) : wV.ofLp i.1 = wS.ofLp i := by
          simp only [wV, wS, M, MS, uS, toEuclideanLin, toLpLin_apply, LinearEquiv.trans_apply,
            LinearMap.coe_toContinuousLinearMap', PiLp.coe_symm_continuousLinearEquiv, mulVec,
            dotProduct, commutator_diagonal_apply, induceVerts_apply]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Subtype.val : S → V)))
            fun j _ hj ↦ by
              have hjS : j ∉ S := fun hjS ↦
                hj (Finset.mem_image.mpr ⟨⟨j, hjS⟩, Finset.mem_univ _, rfl⟩)
              rw [restrictVerts_apply_of_not_mem_right D i.1 hjS, mul_zero, zero_mul],
            Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [a, i.2, j.2]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Subtype.val : S → V)))
          fun v _ hv ↦ by
            have hvS : v ∉ S := fun hvS ↦
              hv (Finset.mem_image.mpr ⟨⟨v, hvS⟩, Finset.mem_univ _, rfl⟩)
            simp [hzero hvS],
          Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hin i]
      rw [hw_eq]
      exact (MS.l2_opNorm_mulVec uS).trans
        ((mul_le_mul hMS huS (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    simpa [a, x.2, y.2] using le_connesDist_of_isAdmissibleDiag_real ha x.1 y.1
  · have hind : (D.restrictVerts S).induceVerts S = D.induceVerts S := by
      ext i j; simp only [induceVerts_apply]; exact restrictVerts_apply_of_mem D i.2 j.2
    simpa [hind] using connesDist_le_induceVerts (D.restrictVerts S) S x y

end SubgraphMonotonicity

end Matrix
