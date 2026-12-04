module

public import PaperLib.AlgebraicTopology.LatticeHomology.GraphZeta
public import PaperLib.AlgebraicTopology.LatticeHomology.RectangleEuler

import TauCeti.LowDimTopology.Plumbing.DiagonalDominance

/-!
# Plumbing Tree Zeta Identities, Chamber Stabilization, and Coordinate Slice Sums

This module completes the cubical Euler-characteristic and multivariable zeta-series bridge in
Némethi's lattice cohomology theory for plumbed $3$-manifolds:

1. **Vertex-maximum step-cancellation and plumbing-matrix tree zeta identity**
   (`LatticeHomology.isDirInvariantAt_maxVertexWeight_of_step_nonpos`,
   `LatticeHomology.sum_powerset_maxVertexWeight_eq_zero_of_step_nonpos`,
   `LatticeHomology.IsPlumbingMatrix.isCharacteristicCovector_adjunctionCovector`,
   `LatticeHomology.IsPlumbingMatrix.plumbingVertexWeight_cubeIndicator`,
   `LatticeHomology.IsPlumbingMatrix.plumbingCubeWeight_eq_add_graphMaxCubeWeight`,
   `LatticeHomology.localAltCubeWeight_plumbingCubeWeight_eq_treeZetaCoeff`,
   `LatticeHomology.treeZetaCoeff_eq_alternating_plumbingCubeWeight`): non-increasing coordinate
   steps on $w_0 : \mathbb{Z}^V \to \mathbb{Z}$ induce direction-invariance and powerset
   cancellation for `TauCeti.maxVertexWeight`. For any plumbing intersection matrix $M$ on $G$, the
   adjunction covector $k(M, m_0)$ is characteristic, $\chi_{M, k(M, m)}(E_F) = \Phi_G(m, F)$, and
   when $G$ is a finite tree, $z_{w_{M, k(M, m_0)}}(x) = z_G(m_0 - M x)$ for all
   $m_0, x \in \mathbb{Z}^V$, with specialization to `TauCeti.PlumbingGraph` and
   `TauCeti.PlumbingCube.characteristicWeight`.
2. **Lipman sign positivity, chamber stabilization, and coordinate slice zeta sums**
   (`LatticeHomology.exists_mem_mulVec_pos_of_neg_on_subset`,
   `LatticeHomology.weightedCubeEuler_plumbingCubeWeight_sub_single_left`,
   `LatticeHomology.nemethiRectEuler_plumbingCubeWeight_sub_single_left`,
   `LatticeHomology.nemethiRectEuler_plumbingCubeWeight_slice_eq_sum_treeZetaCoeff`,
   `LatticeHomology.weightedCubeEuler_plumbingCubeWeight_slice_eq_neg_sum_treeZetaCoeff`):
   negative-definite matrices with non-negative off-diagonal entries satisfy Lipman's sign
   positivity lemma on subsets $S \subseteq V$; shifting a lower rectangle wall
   $a_u \mapsto a_u - 1$ outside the shifted Lipman cone leaves $\chi_w(\mathcal{Q}([a, b]))$ and
   $\widetilde{\chi}_w(a, b)$ invariant; and slicing a rectangle along $\{x_v < s\}$ expresses the
   Euler-characteristic difference as the finite slice sum of tree zeta coefficients
   $z_G(m_0 - M x)$.
3. **Two-vertex $A_2$ Lipman positivity, chamber stabilization, and slice witnesses**
   (`LatticeHomology.a2CartanPlumbingMatrix`,
   `LatticeHomology.dotProduct_mulVec_a2CartanPlumbingMatrix_neg`,
   `LatticeHomology.exists_mem_mulVec_pos_a2CartanPlumbingMatrix`,
   `LatticeHomology.nemethiRectEuler_a2CartanPlumbingMatrix_neg_one_zero_one`,
   `LatticeHomology.weightedCubeEuler_a2CartanPlumbingMatrix_neg_one_zero_one`,
   `LatticeHomology.nemethiRectEuler_a2CartanPlumbingMatrix_slice_eq_one`): explicit
   negative-definiteness, Lipman positivity witness at $(-1, 0)$, chamber stabilization across
   $[(-1, 0), (1, 1)]$ and $[(0, 0), (1, 1)]$, and non-vanishing slice zeta identity on $K_2$.

## Main declarations
- `LatticeHomology.isDirInvariantAt_maxVertexWeight_of_step_nonpos`,
  `LatticeHomology.sum_powerset_maxVertexWeight_eq_zero_of_step_nonpos`,
  `LatticeHomology.sum_powerset_neg_one_pow_succ_maxVertexWeight_eq_zero_of_step_nonpos`:
  step-cancellation and direction-invariance for `TauCeti.maxVertexWeight`.
- `LatticeHomology.IsPlumbingMatrix.isCharacteristicCovector_adjunctionCovector`,
  `LatticeHomology.IsPlumbingMatrix.plumbingVertexWeight_cubeIndicator`,
  `LatticeHomology.IsPlumbingMatrix.plumbingVertexWeight_add_cubeIndicator`,
  `LatticeHomology.IsPlumbingMatrix.plumbingCubeWeight_eq_add_graphMaxCubeWeight`,
  `LatticeHomology.localAltCubeWeight_plumbingCubeWeight_eq_treeZetaCoeff`,
  `LatticeHomology.treeZetaCoeff_eq_alternating_plumbingCubeWeight`,
  `LatticeHomology.PlumbingGraph.localAltCubeWeight_characteristicWeight_eq_treeZetaCoeff`,
  `LatticeHomology.PlumbingGraph.localAltCubeWeight_canonicalCharacteristic_eq_treeZetaCoeff`:
  plumbing quadratic-increment identities and Némethi's tree zeta theorem.
- `LatticeHomology.exists_mem_mulVec_pos_of_neg_on_subset`,
  `LatticeHomology.IsPlumbingMatrix.isDirInvariantAt_plumbingCubeWeight_of_neg`,
  `LatticeHomology.IsPlumbingMatrix.sum_powerset_plumbingCubeWeight_eq_zero_of_neg`,
  `LatticeHomology.weightedCubeEuler_plumbingCubeWeight_sub_single_left`,
  `LatticeHomology.nemethiRectEuler_plumbingCubeWeight_sub_single_left`,
  `LatticeHomology.PlumbingGraph.IsNegativeDefinite.dotProduct_intersectionMatrix_mulVec_neg`,
  `LatticeHomology.PlumbingGraph.IsNegativeDefinite.nemethiRectEuler_sub_single_left`,
  `LatticeHomology.nemethiRectEuler_plumbingCubeWeight_slice_eq_sum_treeZetaCoeff`,
  `LatticeHomology.weightedCubeEuler_plumbingCubeWeight_slice_eq_neg_sum_treeZetaCoeff`,
  `LatticeHomology.mem_filter_Icc_of_treeZetaCoeff_ne_zero`: Lipman positivity, lower chamber-wall
  stabilization, and coordinate hyperplane slice zeta-sum identities.
- `LatticeHomology.a2CartanPlumbingMatrix`,
  `LatticeHomology.dotProduct_mulVec_a2CartanPlumbingMatrix`,
  `LatticeHomology.dotProduct_mulVec_a2CartanPlumbingMatrix_neg`,
  `LatticeHomology.exists_mem_mulVec_pos_a2CartanPlumbingMatrix`,
  `LatticeHomology.nemethiRectEuler_a2CartanPlumbingMatrix_zero_one`,
  `LatticeHomology.nemethiRectEuler_a2CartanPlumbingMatrix_neg_one_zero_one`,
  `LatticeHomology.weightedCubeEuler_a2CartanPlumbingMatrix_neg_one_zero_one`,
  `LatticeHomology.nemethiRectEuler_a2CartanPlumbingMatrix_slice_eq_one`: concrete two-vertex $A_2$
  witnesses.
-/

public section

namespace LatticeHomology

open TauCeti

/-! ### 1. Vertex-maximum step-cancellation and plumbing-matrix tree zeta identity -/

section StepCancellation
variable {V : Type*} [DecidableEq V]

/-- If adding unit step $E_u$ ($u \in S$) never increases $w_0$ on subsets $F \subseteq S \setminus
\{u\}$, then `TauCeti.maxVertexWeight` $w_0$ is direction-invariant along $u$ at $x$ on $S$. -/
theorem isDirInvariantAt_maxVertexWeight_of_step_nonpos {w₀ : (V → ℤ) → ℤ} {x : V → ℤ}
    {S : Finset V} {u : V} (huS : u ∈ S)
    (hle : ∀ F ⊆ S.erase u, w₀ (x + cubeIndicator (insert u F)) ≤ w₀ (x + cubeIndicator F)) :
    IsDirInvariantAt (maxVertexWeight w₀) x S u := by
  rw [isDirInvariantAt_iff]
  refine ⟨huS, fun I hIS huI ↦ ?_⟩
  rw [maxVertexWeight_def, maxVertexWeight_def]
  exact sup'_powerset_insert_eq_of_insert_le fun F hFI ↦
    hle F fun v hv ↦ Finset.mem_erase.mpr ⟨fun hvu ↦ huI (hvu ▸ hFI hv), hIS (hFI hv)⟩

/-- Even-sign powerset cancellation for `TauCeti.maxVertexWeight` along a non-increasing coordinate
step $u \in S$: $\sum_{I \subseteq S} (-1)^{|I|} w_{\max}(x, I) = 0$. -/
theorem sum_powerset_maxVertexWeight_eq_zero_of_step_nonpos {w₀ : (V → ℤ) → ℤ} {x : V → ℤ}
    {S : Finset V} {u : V} (huS : u ∈ S)
    (hle : ∀ F ⊆ S.erase u, w₀ (x + cubeIndicator (insert u F)) ≤ w₀ (x + cubeIndicator F)) :
    ∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * maxVertexWeight w₀ ⟨x, I⟩ = 0 :=
  sum_powerset_neg_one_pow_eq_zero_of_isDirInvariantAt
    (isDirInvariantAt_maxVertexWeight_of_step_nonpos huS hle)

/-- Odd-sign powerset cancellation for `TauCeti.maxVertexWeight` along a non-increasing coordinate
step $u \in S$: $\sum_{I \subseteq S} (-1)^{|I| + 1} w_{\max}(x, I) = 0$. -/
theorem sum_powerset_neg_one_pow_succ_maxVertexWeight_eq_zero_of_step_nonpos {w₀ : (V → ℤ) → ℤ}
    {x : V → ℤ} {S : Finset V} {u : V} (huS : u ∈ S)
    (hle : ∀ F ⊆ S.erase u, w₀ (x + cubeIndicator (insert u F)) ≤ w₀ (x + cubeIndicator F)) :
    ∑ I ∈ S.powerset, (-1 : ℤ) ^ (I.card + 1) * maxVertexWeight w₀ ⟨x, I⟩ = 0 :=
  sum_powerset_neg_one_pow_succ_eq_zero_of_isDirInvariantAt
    (isDirInvariantAt_maxVertexWeight_of_step_nonpos huS hle)

end StepCancellation

section PlumbingTreeZeta

/-- For any plumbing intersection matrix $M$ on a simple graph $G$ and any $m : V \to \mathbb{Z}$,
the adjunction covector $k(M, m)$ satisfies `TauCeti.IsCharacteristicCovector`. -/
theorem IsPlumbingMatrix.isCharacteristicCovector_adjunctionCovector {V : Type*}
    {G : SimpleGraph V} {M : Matrix V V ℤ} (hM : IsPlumbingMatrix G M) (m : V → ℤ) :
    IsCharacteristicCovector M (adjunctionCovector M m) := by
  rw [isCharacteristicCovector_iff]
  exact ⟨hM.isSymm, even_diag_add_adjunctionCovector M m⟩

section FinitePlumbing
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On an indicator vector $E_F$ ($F \subseteq V$), the plumbing vertex weight with adjunction
covector $k(M, m)$ equals the graph Riemann–Roch increment $\Phi_G(m, F)$. -/
theorem IsPlumbingMatrix.plumbingVertexWeight_cubeIndicator {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Matrix V V ℤ} (hM : IsPlumbingMatrix G M) (m : V → ℤ)
    (F : Finset V) :
    plumbingVertexWeight M (adjunctionCovector M m) (cubeIndicator F) =
      graphCubeIncrement G m F := by
  have h2 := (IsPlumbingMatrix.isCharacteristicCovector_adjunctionCovector hM
    m).two_mul_plumbingVertexWeight (cubeIndicator F)
  have hexp : (∑ u : V, ∑ v : V, cubeIndicator F u * M u v * cubeIndicator F v) =
      ∑ u ∈ F, ∑ v ∈ F, M u v := by
    rw [← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun u hu ↦
        (Finset.sum_subset (Finset.subset_univ F) fun v _ hv ↦ by simp [hv]).symm.trans
          (Finset.sum_congr rfl fun v hv ↦ by simp [hu, hv])
    · intro u _ hu; simp [hu]
  have hsplit : ∀ u ∈ F, ∑ v ∈ F, M u v = M u u + ((F.filter (G.Adj u)).card : ℤ) := fun u hu ↦ by
    rw [← Finset.add_sum_erase _ _ hu]; congr 1
    have hcongr : ∑ v ∈ F.erase u, M u v = ∑ v ∈ F.erase u, if G.Adj u v then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun v hv ↦ by
        by_cases hadj : G.Adj u v
        · rw [ite_eq_left hadj, hM.apply_of_adj hadj]
        · rw [ite_eq_right hadj, hM.apply_of_not_adj (Finset.ne_of_mem_erase hv).symm hadj]
    have her : (F.erase u).filter (G.Adj u) = F.filter (G.Adj u) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hv⟩, hadj⟩ ↦ ⟨hv, hadj⟩, fun ⟨hv, hadj⟩ ↦ ⟨⟨hadj.ne.symm, hv⟩, hadj⟩⟩
    rw [hcongr, ← her, Finset.card_filter]; simp
  have hquad : (∑ u : V, ∑ v : V, cubeIndicator F u * M u v * cubeIndicator F v) =
      (∑ u ∈ F, M u u) + 2 * (inducedEdgeCount G F : ℤ) := by
    rw [hexp, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Nat.cast_sum,
      ← two_mul_inducedEdgeCount G F]
    push_cast; ring
  have hlin : (∑ u : V, adjunctionCovector M m u * cubeIndicator F u) =
      ∑ u ∈ F, (-M u u - 2 - 2 * m u) :=
    (Finset.sum_subset (Finset.subset_univ F) fun u _ hu ↦ by simp [hu]).symm.trans
      (Finset.sum_congr rfl fun u hu ↦ by simp [hu])
  have hinc : 2 * graphCubeIncrement G m F =
      2 * (∑ u ∈ F, (m u + 1)) - 2 * (inducedEdgeCount G F : ℤ) := by
    rw [graphCubeIncrement_def]; ring
  have hsum : (∑ u ∈ F, M u u) + ∑ u ∈ F, (-M u u - 2 - 2 * m u) =
      -2 * ∑ u ∈ F, (m u + 1) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad, hlin] at h2
  omega

/-- Shifted vertex-increment formula $\chi_{M, k(M, m_0)}(x + E_F) = \chi_{M, k(M, m_0)}(x) +
\Phi_G(m_0 - M x, F)$ for a plumbing intersection matrix $M$ on $G$. -/
theorem IsPlumbingMatrix.plumbingVertexWeight_add_cubeIndicator {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Matrix V V ℤ} (hM : IsPlumbingMatrix G M) (m₀ x : V → ℤ)
    (F : Finset V) :
    plumbingVertexWeight M (adjunctionCovector M m₀) (x + cubeIndicator F) =
      plumbingVertexWeight M (adjunctionCovector M m₀) x +
        graphCubeIncrement G (m₀ - M.mulVec x) F := by
  rw [(IsPlumbingMatrix.isCharacteristicCovector_adjunctionCovector hM m₀).plumbingVertexWeight_add
      x (cubeIndicator F),
    adjunctionCovector_add_two_smul_mulVec, IsPlumbingMatrix.plumbingVertexWeight_cubeIndicator hM]

/-- Decomposition $w_{M, k(M, m_0)}(x, I) = \chi_{M, k(M, m_0)}(x) + \mu_G(m_0 - M x, I)$ for a
plumbing intersection matrix $M$ on $G$. -/
theorem IsPlumbingMatrix.plumbingCubeWeight_eq_add_graphMaxCubeWeight {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Matrix V V ℤ} (hM : IsPlumbingMatrix G M) (m₀ x : V → ℤ)
    (I : Finset V) :
    plumbingCubeWeight M (adjunctionCovector M m₀) ⟨x, I⟩ =
      plumbingVertexWeight M (adjunctionCovector M m₀) x +
        graphMaxCubeWeight G (m₀ - M.mulVec x) I := by
  apply le_antisymm
  · rw [plumbingCubeWeight_le_iff]
    intro F hF
    rw [IsPlumbingMatrix.plumbingVertexWeight_add_cubeIndicator hM]
    exact add_le_add_right (le_graphMaxCubeWeight_of_subset G (m₀ - M.mulVec x) hF) _
  · obtain ⟨F₀, hF₀, hmax₀⟩ := exists_mem_powerset_eq_graphMaxCubeWeight G (m₀ - M.mulVec x) I
    rw [hmax₀, ← IsPlumbingMatrix.plumbingVertexWeight_add_cubeIndicator hM]
    exact le_plumbingCubeWeight_of_subset M (adjunctionCovector M m₀) ⟨x, I⟩
      (Finset.mem_powerset.mp hF₀)

/-- Local alternating cube weight form of Némethi's tree zeta identity: for a finite tree $G$ and
plumbing matrix $M$ on $G$, $z_{w_{M, k(M, m_0)}}(x) = z_G(m_0 - M x)$. -/
theorem localAltCubeWeight_plumbingCubeWeight_eq_treeZetaCoeff {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Matrix V V ℤ} (hG : G.IsTree) (hM : IsPlumbingMatrix G M)
    (m₀ x : V → ℤ) :
    localAltCubeWeight (plumbingCubeWeight M (adjunctionCovector M m₀)) x =
      treeZetaCoeff G (m₀ - M.mulVec x) := by
  have := hG.connected.nonempty
  have hconst := localAltCubeWeight_const
    (plumbingVertexWeight M (adjunctionCovector M m₀) x) x
  rw [localAltCubeWeight_def] at hconst ⊢
  rw [treeZetaCoeff_eq_alternating_graphMaxCubeWeight hG (m₀ - M.mulVec x)]
  simp_rw [IsPlumbingMatrix.plumbingCubeWeight_eq_add_graphMaxCubeWeight hM, mul_add]
  rw [Finset.sum_add_distrib, hconst, zero_add]

/-- Plumbing-matrix form of Némethi's tree zeta identity: for a finite tree $G$ and plumbing
matrix $M$ on $G$, $\sum_{I \subseteq V} (-1)^{|I| + 1} w_{M, k(M, m_0)}(x, I) = z_G(m_0 - M x)$. -/
theorem treeZetaCoeff_eq_alternating_plumbingCubeWeight {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Matrix V V ℤ} (hG : G.IsTree) (hM : IsPlumbingMatrix G M)
    (m₀ x : V → ℤ) :
    ∑ I : Finset V,
        (-1 : ℤ) ^ (I.card + 1) * plumbingCubeWeight M (adjunctionCovector M m₀) ⟨x, I⟩ =
      treeZetaCoeff G (m₀ - M.mulVec x) := by
  rw [← localAltCubeWeight_def, localAltCubeWeight_plumbingCubeWeight_eq_treeZetaCoeff hG hM]

namespace PlumbingGraph

/-- For a tree plumbing graph $P$, the local alternating cube weight of
`TauCeti.PlumbingCube.characteristicWeight` at the adjunction covector of $m_0$ equals
$z_{P.\mathrm{toSimpleGraph}}(m_0 - M_P x)$. -/
theorem localAltCubeWeight_characteristicWeight_eq_treeZetaCoeff (P : PlumbingGraph V)
    (hP : P.toSimpleGraph.IsTree) (m₀ x : V → ℤ) :
    localAltCubeWeight
        (PlumbingCube.characteristicWeight P
          ⟨adjunctionCovector P.intersectionMatrix m₀,
            P.isCharacteristicVector_adjunctionCovector m₀⟩) x =
      treeZetaCoeff P.toSimpleGraph (m₀ - P.intersectionMatrix.mulVec x) := by
  rw [← PlumbingCube.plumbingCubeWeight_intersectionMatrix_eq]
  exact localAltCubeWeight_plumbingCubeWeight_eq_treeZetaCoeff hP
    P.isPlumbingMatrix_intersectionMatrix m₀ x

/-- At the canonical characteristic covector ($m_0 = 0$) of a tree plumbing graph $P$, the local
alternating cube weight equals $z_{P.\mathrm{toSimpleGraph}}(-M_P x)$. -/
@[simp] theorem localAltCubeWeight_canonicalCharacteristic_eq_treeZetaCoeff (P : PlumbingGraph V)
    (hP : P.toSimpleGraph.IsTree) (x : V → ℤ) :
    localAltCubeWeight
        (PlumbingCube.characteristicWeight P
          ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩) x =
      treeZetaCoeff P.toSimpleGraph (-P.intersectionMatrix.mulVec x) := by
  have hk : (⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ :
      P.characteristicVectors) =
      ⟨adjunctionCovector P.intersectionMatrix 0, P.isCharacteristicVector_adjunctionCovector 0⟩ :=
    Subtype.ext P.adjunctionCovector_zero.symm
  rw [hk, PlumbingGraph.localAltCubeWeight_characteristicWeight_eq_treeZetaCoeff P hP 0 x, zero_sub]

end PlumbingGraph
end FinitePlumbing
end PlumbingTreeZeta

/-! ### 2. Lipman sign positivity, chamber stabilization, and coordinate slice zeta sums -/

section LipmanPositivity

/-- Lipman sign positivity lemma: for a matrix $M \in \mathrm{Mat}_{V \times V}(\mathbb{Z})$ with
non-negative off-diagonal entries and negative-definite quadratic form on $\mathbb{Z}^V$, if
$z \in \mathbb{Z}^V$ satisfies $z_u < 0$ for some $u \in S$ and $z_q \ge 0$ outside $S$, then there
exists $u' \in S$ such that $z_{u'} < 0$ and $(M z)_{u'} > 0$. -/
theorem exists_mem_mulVec_pos_of_neg_on_subset {V : Type*} [Fintype V] {M : Matrix V V ℤ}
    (hoff : ∀ u v : V, u ≠ v → 0 ≤ M u v)
    (hneg : ∀ z : V → ℤ, z ≠ 0 → dotProduct z (M.mulVec z) < 0)
    {S : Finset V} {z : V → ℤ} (hS : ∃ u ∈ S, z u < 0) (hout : ∀ q, q ∉ S → 0 ≤ z q) :
    ∃ u' ∈ S, z u' < 0 ∧ 0 < (M.mulVec z) u' := by
  let zNeg : V → ℤ := fun q ↦ min (z q) 0
  let zPos : V → ℤ := fun q ↦ max (z q) 0
  rcases hS with ⟨u₀, _, hu₀_neg⟩
  have hz_ne : zNeg ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 u₀
    simp only [zNeg, Pi.zero_apply, min_eq_left hu₀_neg.le] at h; omega
  have hlt := hneg zNeg hz_ne
  have hdecomp : z = zNeg + zPos := by
    ext q; simp only [Pi.add_apply, zNeg, zPos]
    by_cases hq : z q ≤ 0
    · simp [min_eq_left hq, max_eq_right hq]
    · simp [min_eq_right (le_of_not_ge hq), max_eq_left (le_of_not_ge hq)]
  have hcross : dotProduct zNeg (M.mulVec zPos) ≤ 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_nonpos fun p _ ↦ Finset.sum_nonpos fun q _ ↦ ?_
    rcases eq_or_ne p q with rfl | hpq
    · by_cases hzp : z p ≤ 0
      · simp [zNeg, zPos, max_eq_right hzp]
      · simp [zNeg, zPos, min_eq_right (le_of_not_ge hzp)]
    · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right (z p) 0)
        (mul_nonneg (hoff p q hpq) (le_max_right (z q) 0))
  have hprod_lt : dotProduct zNeg (M.mulVec z) < 0 := by
    rw [hdecomp, Matrix.mulVec_add, dotProduct_add]; omega
  by_contra hall
  push Not at hall
  have hprod_ge : 0 ≤ dotProduct zNeg (M.mulVec z) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    by_cases hzq : z q < 0
    · have hqS : q ∈ S := by
        by_contra hnotS
        have hge := hout q hnotS; omega
      exact mul_nonneg_of_nonpos_of_nonpos (min_le_right (z q) 0) (hall q hqS hzq)
    · simp [zNeg, min_eq_right (not_lt.mp hzq)]
  omega

end LipmanPositivity

section ChamberAndSlice
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When $(m_0 - M x)_u < 0$ at a direction $u \in S$, `TauCeti.plumbingCubeWeight` with adjunction
covector $k(M, m_0)$ is direction-invariant along $u$ at $x$ on $S$. -/
theorem IsPlumbingMatrix.isDirInvariantAt_plumbingCubeWeight_of_neg {G : SimpleGraph V}
    {M : Matrix V V ℤ} (hM : IsPlumbingMatrix G M) {m₀ x : V → ℤ} {S : Finset V} {u : V}
    (huS : u ∈ S) (hneg : (m₀ - M.mulVec x) u < 0) :
    IsDirInvariantAt (plumbingCubeWeight M (adjunctionCovector M m₀)) x S u := by
  classical
  have hw_eq : plumbingCubeWeight M (adjunctionCovector M m₀) =
      maxVertexWeight (plumbingVertexWeight M (adjunctionCovector M m₀)) :=
    funext (plumbingCubeWeight_def M (adjunctionCovector M m₀))
  rw [hw_eq]
  refine isDirInvariantAt_maxVertexWeight_of_step_nonpos huS fun F hF ↦ ?_
  have huF : u ∉ F := fun hm ↦ (Finset.notMem_erase u S) (hF hm)
  rw [IsPlumbingMatrix.plumbingVertexWeight_add_cubeIndicator hM,
    IsPlumbingMatrix.plumbingVertexWeight_add_cubeIndicator hM,
    graphCubeIncrement_insert G (m₀ - M.mulVec x) huF]
  omega

/-- When $(m_0 - M x)_u < 0$ at $u \in S$, the even-sign powerset sum of
`TauCeti.plumbingCubeWeight` at base point $x$ vanishes. -/
theorem IsPlumbingMatrix.sum_powerset_plumbingCubeWeight_eq_zero_of_neg {G : SimpleGraph V}
    {M : Matrix V V ℤ} (hM : IsPlumbingMatrix G M) {m₀ x : V → ℤ} {S : Finset V} {u : V}
    (huS : u ∈ S) (hneg : (m₀ - M.mulVec x) u < 0) :
    ∑ I ∈ S.powerset,
      (-1 : ℤ) ^ I.card * plumbingCubeWeight M (adjunctionCovector M m₀) ⟨x, I⟩ = 0 :=
  sum_powerset_neg_one_pow_eq_zero_of_isDirInvariantAt
    (IsPlumbingMatrix.isDirInvariantAt_plumbingCubeWeight_of_neg hM huS hneg)

/-- Lower chamber-wall stabilization for `TauCeti.weightedCubeEuler`: on a negative-definite
plumbing matrix $M$, shifting $a_u \mapsto a_u - 1$ outside the shifted Lipman cone leaves
$\chi_w(\mathcal{Q}([a, b]))$ unchanged. -/
theorem weightedCubeEuler_plumbingCubeWeight_sub_single_left {G : SimpleGraph V}
    {M : Matrix V V ℤ} (hM : IsPlumbingMatrix G M)
    (hneg : ∀ z : V → ℤ, z ≠ 0 → dotProduct z (M.mulVec z) < 0)
    {m₀ y₀ a b : V → ℤ} {d : ℕ} (hy₀ : -M.mulVec y₀ = (d : ℤ) • m₀)
    (hab : a ≤ b) (hb_pos : 0 ≤ y₀ + (d : ℤ) • b) {u : V}
    (hau : y₀ u + (d : ℤ) * (a u - 1) < 0) :
    weightedCubeEuler (plumbingCubeWeight M (adjunctionCovector M m₀))
        (rectangleCubes (a - Pi.single u 1) b) =
      weightedCubeEuler (plumbingCubeWeight M (adjunctionCovector M m₀))
        (rectangleCubes a b) := by
  set a₀ : V → ℤ := a - Pi.single u 1
  set w := plumbingCubeWeight M (adjunctionCovector M m₀)
  rw [weightedCubeEuler_rectangleCubes_eq_sum_Icc w a₀ b,
    weightedCubeEuler_rectangleCubes_eq_sum_Icc w a b,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc a₀ b) (fun x ↦ x u < a u)]
  have hzero : ∑ x ∈ (Finset.Icc a₀ b).filter (fun x ↦ x u < a u),
      ∑ I ∈ (allowedCubeDirs b x).powerset, (-1 : ℤ) ^ I.card * w ⟨x, I⟩ = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases Finset.mem_filter.mp hx with ⟨hxmem, hxlt⟩
    rcases Finset.mem_Icc.mp hxmem with ⟨ha₀x, hxb⟩
    have hxu : x u = a u - 1 := by
      have h1 : a₀ u ≤ x u := ha₀x u
      simp only [a₀, Pi.sub_apply, Pi.single_eq_same] at h1; omega
    set z : V → ℤ := y₀ + (d : ℤ) • x with hz_def
    have huS : u ∈ allowedCubeDirs b x := by
      rw [mem_allowedCubeDirs]; have habu : a u ≤ b u := hab u; omega
    have hzu : z u < 0 := by simp [hz_def, hxu, hau]
    have hout : ∀ q, q ∉ allowedCubeDirs b x → 0 ≤ z q := fun q hq ↦ by
      rw [mem_allowedCubeDirs, not_lt] at hq
      simpa [hz_def, le_antisymm (hxb q) hq] using hb_pos q
    obtain ⟨u', hu'S, _, hpos'⟩ := exists_mem_mulVec_pos_of_neg_on_subset
      (fun p q hpq ↦ hM.offDiag_nonneg hpq) hneg ⟨u, huS, hzu⟩ hout
    have hmul : (M.mulVec z) u' = -(d : ℤ) * (m₀ - M.mulVec x) u' := by
      have hz_mul : M.mulVec z = -((d : ℤ) • m₀) + (d : ℤ) • M.mulVec x := by
        rw [hz_def, Matrix.mulVec_add, Matrix.mulVec_smul, neg_eq_iff_eq_neg.mp hy₀]
      have hval := congr_fun hz_mul u'
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hval ⊢
      linarith
    have hmu'_neg : (m₀ - M.mulVec x) u' < 0 := by rw [hmul] at hpos'; nlinarith
    exact IsPlumbingMatrix.sum_powerset_plumbingCubeWeight_eq_zero_of_neg hM hu'S hmu'_neg
  rw [hzero, zero_add]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
  refine ⟨fun ⟨⟨ha₀x, hxb⟩, hge⟩ ↦ ⟨fun v ↦ ?_, hxb⟩,
    fun ⟨hax, hxb⟩ ↦ ⟨⟨fun v ↦ ?_, hxb⟩, hax u⟩⟩
  · rcases eq_or_ne v u with rfl | hvu
    · exact hge
    · simpa [a₀, Pi.single_eq_of_ne hvu] using ha₀x v
  · rcases eq_or_ne v u with rfl | hvu
    · have h1 : a v ≤ x v := hax v
      simp only [a₀, Pi.sub_apply, Pi.single_eq_same]; omega
    · simpa [a₀, Pi.single_eq_of_ne hvu] using hax v

/-- Lower chamber-wall stabilization for `TauCeti.nemethiRectEuler`: on a negative-definite plumbing
matrix $M$, shifting $a_u \mapsto a_u - 1$ outside the shifted Lipman cone leaves
$\widetilde{\chi}_w(a, b)$ unchanged. -/
theorem nemethiRectEuler_plumbingCubeWeight_sub_single_left {G : SimpleGraph V}
    {M : Matrix V V ℤ} (hM : IsPlumbingMatrix G M)
    (hneg : ∀ z : V → ℤ, z ≠ 0 → dotProduct z (M.mulVec z) < 0)
    {m₀ y₀ a b : V → ℤ} {d : ℕ} (hy₀ : -M.mulVec y₀ = (d : ℤ) • m₀)
    (hab : a ≤ b) (hb_pos : 0 ≤ y₀ + (d : ℤ) • b) {u : V}
    (hau : y₀ u + (d : ℤ) * (a u - 1) < 0) :
    nemethiRectEuler (plumbingCubeWeight M (adjunctionCovector M m₀)) (a - Pi.single u 1) b =
      nemethiRectEuler (plumbingCubeWeight M (adjunctionCovector M m₀)) a b := by
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, nemethiRectEuler_eq_neg_weightedCubeEuler,
    weightedCubeEuler_plumbingCubeWeight_sub_single_left hM hneg hy₀ hab hb_pos hau]

namespace PlumbingGraph

/-- On a negative-definite `TauCeti.PlumbingGraph`, $z^{\mathsf{T}} M_P z < 0$ for every nonzero
lattice vector $z \in \mathbb{Z}^V$. -/
theorem IsNegativeDefinite.dotProduct_intersectionMatrix_mulVec_neg {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) {z : V → ℤ} (hz : z ≠ 0) :
    dotProduct z (P.intersectionMatrix.mulVec z) < 0 := by
  have hsum : dotProduct z (P.intersectionMatrix.mulVec z) = P.intersectionForm z z := by
    rw [dotProduct_comm]
    exact P.sum_intersectionMatrix_mulVec_mul z z
  rw [hsum]
  exact hP.intersectionForm_self_neg hz

/-- Lower chamber-wall stabilization for `TauCeti.nemethiRectEuler` of
`TauCeti.PlumbingCube.characteristicWeight` on a negative-definite `TauCeti.PlumbingGraph`. -/
theorem IsNegativeDefinite.nemethiRectEuler_sub_single_left {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) {m₀ y₀ a b : V → ℤ} {d : ℕ}
    (hy₀ : -P.intersectionMatrix.mulVec y₀ = (d : ℤ) • m₀) (hab : a ≤ b)
    (hb_pos : 0 ≤ y₀ + (d : ℤ) • b) {u : V} (hau : y₀ u + (d : ℤ) * (a u - 1) < 0) :
    nemethiRectEuler
        (PlumbingCube.characteristicWeight P
          ⟨adjunctionCovector P.intersectionMatrix m₀,
            P.isCharacteristicVector_adjunctionCovector m₀⟩)
        (a - Pi.single u 1) b =
      nemethiRectEuler
        (PlumbingCube.characteristicWeight P
          ⟨adjunctionCovector P.intersectionMatrix m₀,
            P.isCharacteristicVector_adjunctionCovector m₀⟩) a b := by
  rw [← PlumbingCube.plumbingCubeWeight_intersectionMatrix_eq]
  exact nemethiRectEuler_plumbingCubeWeight_sub_single_left P.isPlumbingMatrix_intersectionMatrix
    (fun _ hz ↦ PlumbingGraph.IsNegativeDefinite.dotProduct_intersectionMatrix_mulVec_neg hP hz)
    hy₀ hab hb_pos hau

end PlumbingGraph

/-- Coordinate hyperplane slice zeta-sum identity for `TauCeti.nemethiRectEuler` on a finite tree
$G$: when $a_v \le s$, every $x \ge a$ with $m_0 - M x \ge 0$ and $x_v < s$ satisfies $x_q < b_q$
for $q \neq v$ (generalizing two-sided enclosure $a \le x \wedge x_q < b_q$), and
$(m_0 - M b')_q \ge 0$ for $q \neq v$ ($b' = b[v \mapsto s]$), the lower-slice Euler difference
equals $\sum_{x \in [a, b'],\, x_v < s} z_G(m_0 - M x)$. -/
theorem nemethiRectEuler_plumbingCubeWeight_slice_eq_sum_treeZetaCoeff {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Matrix V V ℤ} (hG : G.IsTree) (hM : IsPlumbingMatrix G M)
    {m₀ a b : V → ℤ} {v : V} {s : ℤ} (has : a v ≤ s)
    (hbound : ∀ x : V → ℤ, a ≤ x → 0 ≤ m₀ - M.mulVec x → x v < s → ∀ q ≠ v, x q < b q)
    (hwall : ∀ q ≠ v, 0 ≤ (m₀ - M.mulVec (Function.update b v s)) q) :
    nemethiRectEuler (plumbingCubeWeight M (adjunctionCovector M m₀)) a (Function.update b v s) -
        nemethiRectEuler (plumbingCubeWeight M (adjunctionCovector M m₀))
          (Function.update a v s) (Function.update b v s) =
      ∑ x ∈ (Finset.Icc a (Function.update b v s)).filter (fun x ↦ x v < s),
        treeZetaCoeff G (m₀ - M.mulVec x) := by
  set b' := Function.update b v s
  set w := plumbingCubeWeight M (adjunctionCovector M m₀)
  rw [nemethiRectEuler_update_right_sub_eq_sum_filter w has]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rcases Finset.mem_filter.mp hx with ⟨hxmem, hxv⟩
  rcases Finset.mem_Icc.mp hxmem with ⟨hax, hxb'⟩
  by_cases hint : ∀ q ≠ v, x q < b q
  · rw [allowedCubeDirs_eq_univ_of_le_sub_one fun q ↦ by
        rcases eq_or_ne q v with rfl | hqv
        · simp; omega
        · have := hint q hqv; simp [hqv]; omega,
      Finset.powerset_univ, treeZetaCoeff_eq_alternating_plumbingCubeWeight hG hM m₀ x]
  · push Not at hint
    rcases hint with ⟨q₀, hq₀v, hq₀_ge⟩
    have hnot_nonneg : ¬ (0 ≤ m₀ - M.mulVec x) := fun hnn ↦
      not_lt_of_ge hq₀_ge (hbound x hax hnn hxv q₀ hq₀v)
    rw [Pi.le_def] at hnot_nonneg
    push Not at hnot_nonneg
    rcases hnot_nonneg with ⟨q, hq_neg⟩
    rw [Pi.zero_apply] at hq_neg
    have hqS : q ∈ allowedCubeDirs b' x := by
      by_contra hq_not
      rw [mem_allowedCubeDirs, not_lt] at hq_not
      have hqb' : x q = b' q := le_antisymm (hxb' q) hq_not
      have hqv : q ≠ v := fun h ↦ by subst h; simp [b'] at hqb'; omega
      have hdiff : 0 ≤ (m₀ - M.mulVec x) q - (m₀ - M.mulVec b') q := by
        have hrew : (m₀ - M.mulVec x) q - (m₀ - M.mulVec b') q =
            ∑ p : V, M q p * (b' p - x p) := by
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
          rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ ↦ (mul_sub (M q p) (b' p) (x p)).symm
        rw [hrew]
        refine Finset.sum_nonneg fun p _ ↦ ?_
        rcases eq_or_ne p q with rfl | hpq
        · simp [hqb']
        · exact mul_nonneg (hM.offDiag_nonneg (Ne.symm hpq)) (sub_nonneg.mpr (hxb' p))
      have hwq := hwall q hqv
      linarith
    rw [sum_powerset_neg_one_pow_succ_eq_zero_of_isDirInvariantAt
        (IsPlumbingMatrix.isDirInvariantAt_plumbingCubeWeight_of_neg hM hqS hq_neg),
      treeZetaCoeff_eq_zero_of_neg G ⟨q, hq_neg⟩]

/-- Coordinate hyperplane slice zeta-sum identity for `TauCeti.weightedCubeEuler` on a finite tree
$G$: under the hypotheses of
`LatticeHomology.nemethiRectEuler_plumbingCubeWeight_slice_eq_sum_treeZetaCoeff`,
$\chi_w(\mathcal{Q}([a, b'])) - \chi_w(\mathcal{Q}([a', b'])) =
-\sum_{x \in [a, b'],\, x_v < s} z_G(m_0 - M x)$. -/
theorem weightedCubeEuler_plumbingCubeWeight_slice_eq_neg_sum_treeZetaCoeff {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Matrix V V ℤ} (hG : G.IsTree) (hM : IsPlumbingMatrix G M)
    {m₀ a b : V → ℤ} {v : V} {s : ℤ} (has : a v ≤ s)
    (hbound : ∀ x : V → ℤ, a ≤ x → 0 ≤ m₀ - M.mulVec x → x v < s → ∀ q ≠ v, x q < b q)
    (hwall : ∀ q ≠ v, 0 ≤ (m₀ - M.mulVec (Function.update b v s)) q) :
    weightedCubeEuler (plumbingCubeWeight M (adjunctionCovector M m₀))
        (rectangleCubes a (Function.update b v s)) -
      weightedCubeEuler (plumbingCubeWeight M (adjunctionCovector M m₀))
        (rectangleCubes (Function.update a v s) (Function.update b v s)) =
      -∑ x ∈ (Finset.Icc a (Function.update b v s)).filter (fun x ↦ x v < s),
        treeZetaCoeff G (m₀ - M.mulVec x) := by
  have h := congrArg Neg.neg
    (nemethiRectEuler_plumbingCubeWeight_slice_eq_sum_treeZetaCoeff hG hM has hbound hwall)
  simpa only [nemethiRectEuler_eq_neg_weightedCubeEuler, neg_sub_neg, neg_sub] using h

/-- Under the full two-sided Lipman slice enclosure ($m_0 - M x \ge 0$ and $x_v < s$ imply
$a \le x$ and $x_q < b_q$ for $q \neq v$), every lattice point in $\{x \mid x_v < s\}$ with
$z_G(m_0 - M x) \neq 0$ lies inside `(Finset.Icc a (Function.update b v s)).filter (· v < s)`. -/
theorem mem_filter_Icc_of_treeZetaCoeff_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Matrix V V ℤ} {m₀ a b : V → ℤ} {v : V} {s : ℤ}
    (hbound : ∀ x : V → ℤ, 0 ≤ m₀ - M.mulVec x → x v < s → a ≤ x ∧ ∀ q ≠ v, x q < b q)
    {x : V → ℤ} (hxv : x v < s) (hne : treeZetaCoeff G (m₀ - M.mulVec x) ≠ 0) :
    x ∈ (Finset.Icc a (Function.update b v s)).filter (fun x ↦ x v < s) := by
  have hnn : 0 ≤ m₀ - M.mulVec x := by
    rw [Pi.le_def]; intro q
    by_contra hlt
    exact hne (treeZetaCoeff_eq_zero_of_neg G ⟨q, not_le.mp hlt⟩)
  rcases hbound x hnn hxv with ⟨hax, hltb⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hax, fun q ↦ ?_⟩, hxv⟩
  rcases eq_or_ne q v with rfl | hqv
  · simp [hxv.le]
  · simp [Function.update_of_ne hqv, (hltb q hqv).le]

end ChamberAndSlice

/-! ### 3. Two-vertex $A_2$ Lipman positivity, chamber stabilization, and slice witnesses -/

section A2Witnesses

/-- Canonical $(-2)$-framed $A_2$ plumbing intersection matrix
$\bigl(\begin{smallmatrix} -2 & 1 \\ 1 & -2 \end{smallmatrix}\bigr)$ on $K_2$ (`⊤` on `Fin 2`). -/
def a2CartanPlumbingMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  plumbingMatrix ⊤ (fun _ ↦ -2)

/-- Definitional unfolding of `LatticeHomology.a2CartanPlumbingMatrix` as a plumbing matrix on
$K_2$. -/
theorem a2CartanPlumbingMatrix_def :
    a2CartanPlumbingMatrix = plumbingMatrix ⊤ (fun _ ↦ -2) := by
  rfl

/-- Entrywise evaluation of `LatticeHomology.a2CartanPlumbingMatrix`: $-2$ on the diagonal and $1$
off the diagonal. -/
@[simp, grind =] theorem a2CartanPlumbingMatrix_apply (u v : Fin 2) :
    a2CartanPlumbingMatrix u v = if u = v then -2 else 1 := by
  rw [a2CartanPlumbingMatrix_def, plumbingMatrix_apply]
  by_cases huv : u = v <;> simp [huv]

/-- `LatticeHomology.a2CartanPlumbingMatrix` agrees with `TauCeti.a2Plumbing.intersectionMatrix`. -/
theorem a2CartanPlumbingMatrix_eq_a2Plumbing_intersectionMatrix :
    a2CartanPlumbingMatrix = a2Plumbing.intersectionMatrix := by
  rw [a2Plumbing_intersectionMatrix]
  ext u v; fin_cases u <;> fin_cases v <;> simp

/-- `LatticeHomology.a2CartanPlumbingMatrix` is a plumbing intersection matrix on $K_2$. -/
theorem isPlumbingMatrix_a2CartanPlumbingMatrix :
    IsPlumbingMatrix (⊤ : SimpleGraph (Fin 2)) a2CartanPlumbingMatrix :=
  isPlumbingMatrix_plumbingMatrix ⊤ (fun _ ↦ -2)

/-- At $m_0 = 0$, the adjunction covector of the $(-2)$-framed $A_2$ plumbing matrix vanishes. -/
@[simp, grind =] theorem adjunctionCovector_a2CartanPlumbingMatrix_zero :
    adjunctionCovector a2CartanPlumbingMatrix 0 = 0 := by
  ext u; simp

/-- Sum-of-squares identity $z^{\mathsf{T}} M z = -(z_0 - z_1)^2 - z_0^2 - z_1^2$ for the $A_2$
plumbing matrix. -/
theorem dotProduct_mulVec_a2CartanPlumbingMatrix (z : Fin 2 → ℤ) :
    dotProduct z (a2CartanPlumbingMatrix.mulVec z) = -(z 0 - z 1) ^ 2 - z 0 ^ 2 - z 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, a2CartanPlumbingMatrix_apply]
  norm_num; ring

/-- Strict negative-definiteness of `LatticeHomology.a2CartanPlumbingMatrix` on nonzero integer
vectors. -/
theorem dotProduct_mulVec_a2CartanPlumbingMatrix_neg {z : Fin 2 → ℤ} (hz : z ≠ 0) :
    dotProduct z (a2CartanPlumbingMatrix.mulVec z) < 0 := by
  rw [a2CartanPlumbingMatrix_eq_a2Plumbing_intersectionMatrix]
  exact PlumbingGraph.IsNegativeDefinite.dotProduct_intersectionMatrix_mulVec_neg
    a2Plumbing_isNegativeDefinite hz

/-- Explicit evaluation of $M z$ at $z = (-1, 0)$ for the $A_2$ plumbing matrix:
$z_0 = -1 < 0$ and $(M z)_0 = 2 > 0$. -/
theorem mulVec_a2CartanPlumbingMatrix_neg_one_zero :
    ![(-1 : ℤ), 0] 0 = -1 ∧ (a2CartanPlumbingMatrix.mulVec ![-1, 0]) 0 = 2 := by
  refine ⟨rfl, ?_⟩
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Active Lipman sign positivity witness on `Fin 2` for `LatticeHomology.a2CartanPlumbingMatrix` at
$z = (-1, 0)$ and $S = \{0, 1\}$. -/
theorem exists_mem_mulVec_pos_a2CartanPlumbingMatrix :
    ∃ u' ∈ (Finset.univ : Finset (Fin 2)),
      ![(-1 : ℤ), 0] u' < 0 ∧ 0 < (a2CartanPlumbingMatrix.mulVec ![-1, 0]) u' :=
  exists_mem_mulVec_pos_of_neg_on_subset
    (fun _ _ huv ↦ isPlumbingMatrix_a2CartanPlumbingMatrix.offDiag_nonneg huv)
    (fun _ hz ↦ dotProduct_mulVec_a2CartanPlumbingMatrix_neg hz)
    ⟨0, Finset.mem_univ 0, by norm_num⟩
    (fun _ hnot ↦ (hnot (Finset.mem_univ _)).elim)

/-- Explicit evaluation $\widetilde{\chi}_{w_{M, 0}}((0, 0), (1, 1)) =
z_{K_2}(0) - \chi_{M, 0}(1, 1) = 1 - 1 = 0$ for the $A_2$ plumbing matrix $M$. -/
theorem nemethiRectEuler_a2CartanPlumbingMatrix_zero_one :
    nemethiRectEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0) 0 ![1, 1] = 0 := by
  have hab : (0 : Fin 2 → ℤ) ≤ ![1, 1] := fun i ↦ by fin_cases i <;> norm_num
  have hbdy : ∀ x ∈ Finset.Icc (0 : Fin 2 → ℤ) ![1, 1], x ≠ ![1, 1] → ¬ x ≤ ![1, 1] - 1 →
      ∃ u : Fin 2, IsDirInvariantAt (plumbingCubeWeight a2CartanPlumbingMatrix 0) x
        (allowedCubeDirs ![1, 1] x) u := by
    intro x hx hne hnot
    rcases Finset.mem_Icc.mp hx with ⟨hx0, hx1⟩
    have h0_le : 0 ≤ x 0 := hx0 0; have h0_ub : x 0 ≤ 1 := by simpa using hx1 0
    have h1_le : 0 ≤ x 1 := hx0 1; have h1_ub : x 1 ≤ 1 := by simpa using hx1 1
    have hor : x 0 = 1 ∨ x 1 = 1 := by
      by_contra hboth; push Not at hboth
      exact hnot fun i ↦ by fin_cases i <;> simp <;> omega
    have hnot_both : ¬ (x 0 = 1 ∧ x 1 = 1) := fun ⟨h0, h1⟩ ↦
      hne (funext fun i ↦ by fin_cases i <;> assumption)
    have hw0 : plumbingCubeWeight a2CartanPlumbingMatrix 0 =
        plumbingCubeWeight a2CartanPlumbingMatrix (adjunctionCovector a2CartanPlumbingMatrix 0) :=
      by rw [adjunctionCovector_a2CartanPlumbingMatrix_zero]
    rw [hw0]
    rcases hor with h0 | h1
    · have hx1_eq : x 1 = 0 := by omega
      refine ⟨1, IsPlumbingMatrix.isDirInvariantAt_plumbingCubeWeight_of_neg
        isPlumbingMatrix_a2CartanPlumbingMatrix (m₀ := 0) ?_ ?_⟩
      · rw [mem_allowedCubeDirs]; simp [hx1_eq]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, hx1_eq]
    · have hx0_eq : x 0 = 0 := by omega
      refine ⟨0, IsPlumbingMatrix.isDirInvariantAt_plumbingCubeWeight_of_neg
        isPlumbingMatrix_a2CartanPlumbingMatrix (m₀ := 0) ?_ ?_⟩
      · rw [mem_allowedCubeDirs]; simp [hx0_eq]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0_eq, h1]
  rw [nemethiRectEuler_eq_sum_Icc_sub_one_sub _ hab hbdy]
  have hIcc : Finset.Icc (0 : Fin 2 → ℤ) (![1, 1] - 1) = {0} := by
    have h1 : (![1, 1] : Fin 2 → ℤ) - 1 = 0 := by ext i; fin_cases i <;> rfl
    rw [h1, Finset.Icc_self]
  have hvert : plumbingVertexWeight a2CartanPlumbingMatrix 0 ![1, 1] = 1 := by
    have h2 := (IsPlumbingMatrix.isCharacteristicCovector_adjunctionCovector
      isPlumbingMatrix_a2CartanPlumbingMatrix 0).two_mul_plumbingVertexWeight ![1, 1]
    rw [adjunctionCovector_a2CartanPlumbingMatrix_zero] at h2
    have hnum : -((∑ u : Fin 2, ∑ v : Fin 2,
          ![1, 1] u * a2CartanPlumbingMatrix u v * ![1, 1] v) +
        ∑ u : Fin 2, (0 : Fin 2 → ℤ) u * ![1, 1] u) = 2 := by
      simp [Fin.sum_univ_two]
    omega
  have hloc : localAltCubeWeight (plumbingCubeWeight a2CartanPlumbingMatrix 0) 0 = 1 := by
    have h := localAltCubeWeight_plumbingCubeWeight_eq_treeZetaCoeff isTree_top_fin_two
      isPlumbingMatrix_a2CartanPlumbingMatrix 0 0
    simpa [treeZetaCoeff_top_fin_two_zero] using h
  rw [hIcc, Finset.sum_singleton, hloc, plumbingCubeWeight_empty, hvert, sub_self]

/-- Chamber stabilization witness on $A_2$: extending the lower bound from $(0, 0)$ to $(-1, 0)$
preserves $\widetilde{\chi}_{w_{M, 0}}((-1, 0), (1, 1)) =
\widetilde{\chi}_{w_{M, 0}}((0, 0), (1, 1)) = 0$. -/
theorem nemethiRectEuler_a2CartanPlumbingMatrix_neg_one_zero_one :
    nemethiRectEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0) ![-1, 0] ![1, 1] =
      nemethiRectEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0) 0 ![1, 1] ∧
    nemethiRectEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0) ![-1, 0] ![1, 1] = 0 := by
  have hsub : (0 : Fin 2 → ℤ) - Pi.single 0 1 = ![-1, 0] := by
    ext i; fin_cases i <;> rfl
  have hstab : nemethiRectEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0) ![-1, 0] ![1, 1] =
      nemethiRectEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0) 0 ![1, 1] := by
    have h := nemethiRectEuler_plumbingCubeWeight_sub_single_left (m₀ := 0) (y₀ := 0)
      (a := 0) (b := ![1, 1]) (d := 1) (u := 0)
      isPlumbingMatrix_a2CartanPlumbingMatrix
      (fun _ hz ↦ dotProduct_mulVec_a2CartanPlumbingMatrix_neg hz)
      (by simp) (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (by norm_num)
    rwa [adjunctionCovector_a2CartanPlumbingMatrix_zero, hsub] at h
  exact ⟨hstab, hstab.trans nemethiRectEuler_a2CartanPlumbingMatrix_zero_one⟩

/-- Even-sign chamber stabilization witness on $A_2$:
$\chi_{w_{M, 0}}(\mathcal{Q}([(-1, 0), (1, 1)])) = \chi_{w_{M, 0}}(\mathcal{Q}([(0, 0), (1, 1)])) =
0$. -/
theorem weightedCubeEuler_a2CartanPlumbingMatrix_neg_one_zero_one :
    weightedCubeEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0)
        (rectangleCubes ![-1, 0] ![1, 1]) =
      weightedCubeEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0)
        (rectangleCubes 0 ![1, 1]) ∧
    weightedCubeEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0)
        (rectangleCubes ![-1, 0] ![1, 1]) = 0 := by
  rcases nemethiRectEuler_a2CartanPlumbingMatrix_neg_one_zero_one with ⟨hstab, hzero⟩
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, nemethiRectEuler_eq_neg_weightedCubeEuler,
    neg_inj] at hstab
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, neg_eq_zero] at hzero
  exact ⟨hstab, hzero⟩

/-- Active coordinate-slice witness on $A_2$: slicing $[(0, 0), (1, 1)]$ along $x_0 < 1$ yields
$\widetilde{\chi}_{w_{M, 0}}((0, 0), (1, 1)) - \widetilde{\chi}_{w_{M, 0}}((1, 0), (1, 1)) =
z_{K_2}(0) = 1$. -/
theorem nemethiRectEuler_a2CartanPlumbingMatrix_slice_eq_one :
    nemethiRectEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0) 0 ![1, 1] -
      nemethiRectEuler (plumbingCubeWeight a2CartanPlumbingMatrix 0) ![1, 0] ![1, 1] = 1 := by
  have hupd_b : Function.update (![1, 1] : Fin 2 → ℤ) 0 1 = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  have hupd_a : Function.update (0 : Fin 2 → ℤ) 0 1 = ![1, 0] := by
    ext i; fin_cases i <;> rfl
  have hslice := nemethiRectEuler_plumbingCubeWeight_slice_eq_sum_treeZetaCoeff
    isTree_top_fin_two isPlumbingMatrix_a2CartanPlumbingMatrix
    (m₀ := 0) (a := 0) (b := ![1, 1]) (v := 0) (s := 1) (by norm_num)
    (fun x hax hnn hxv q hqv ↦ by
      have h0 : 0 ≤ 2 * x 0 - x 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hnn 0
      have h1 : 0 ≤ -x 0 + 2 * x 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hnn 1
      have hx0_nn : 0 ≤ x 0 := hax 0
      have hq1 : q = 1 := by fin_cases q <;> simp_all
      subst hq1; simp; omega)
    (fun q hqv ↦ by
      have hq1 : q = 1 := by fin_cases q <;> simp_all
      subst hq1; rw [hupd_b]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  rw [adjunctionCovector_a2CartanPlumbingMatrix_zero, hupd_a, hupd_b] at hslice
  rw [hslice]
  have hfilt : (Finset.Icc (0 : Fin 2 → ℤ) ![1, 1]).filter (fun x ↦ x 0 < 1) =
      {0, ![0, 1]} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hlt⟩
      have h0_le : 0 ≤ x 0 := hx0 0
      have h1_le : 0 ≤ x 1 := hx0 1; have h1_ub : x 1 ≤ 1 := by simpa using hx1 1
      have hx0_eq : x 0 = 0 := by omega
      rcases (by omega : x 1 = 0 ∨ x 1 = 1) with h1 | h1
      · left; ext i; fin_cases i <;> assumption
      · right; ext i; fin_cases i <;> assumption
    · rintro (rfl | rfl) <;> refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, by norm_num⟩ <;>
        (fin_cases i <;> norm_num)
  have hne : (0 : Fin 2 → ℤ) ≠ ![0, 1] := fun h ↦ by
    have h1 := congr_fun h 1; norm_num at h1
  have hneg01 : treeZetaCoeff (⊤ : SimpleGraph (Fin 2))
      (0 - a2CartanPlumbingMatrix.mulVec ![0, 1]) = 0 :=
    treeZetaCoeff_eq_zero_of_neg _ ⟨0, by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  rw [hfilt, Finset.sum_pair hne, hneg01, add_zero]
  simp

end A2Witnesses

end LatticeHomology
