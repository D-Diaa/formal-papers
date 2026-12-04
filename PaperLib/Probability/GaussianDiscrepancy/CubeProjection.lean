module

public import PaperLib.Probability.GaussianDiscrepancy.EntropyCubeDistance

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Nearest-Cube Gaussian Projection on Full Spaces, Subspaces, and Translates

Building on `PaperLib.Probability.GaussianDiscrepancy.EntropyCubeDistance`, this module proves
Rothvoss's nearest-cube Gaussian projection theorems on $\mathbb{R}^n$, low-codimension subspaces
$H \subseteq \mathbb{R}^n$, and translated bodies $c + K$ with $c \in (-1, 1)^n$:

1. **Euclidean cube-body projection (`ProbabilityTheory.nearestCubePoint`,
   `ProbabilityTheory.tightCubeCoords`)**: unique nearest-point projection onto $K \cap [-1, 1]^n$,
   $1$-Lipschitz continuity, and inactive-constraint reduction showing
   $\mathrm{dist}(x^*, [-1, 1]^n) \le \mathrm{dist}(x^*, K(I^*(x^*)))$ where
   $K(I) = K \cap \{z : \forall i \in I, |z_i| \le 1\}$.
2. **Full-space nearest-cube projection (`ProbabilityTheory.stdGaussian_tightCubeCoords_ge`)**:
   for $0 < \varepsilon \le
   1 / 9000$ and $\gamma_n(K) \ge e^{-\delta(\varepsilon) n}$, at least $\varepsilon n$ coordinates
   of $y^*(x^*)$ lie in $\{-1, 1\}$ with probability
   $\ge 1 - e^{-n / 800} - e^{-\delta(\varepsilon) n}$.
3. **Low-codimension subspace nearest-cube projection
   (`ProbabilityTheory.stdGaussian_subspace_tightCubeCoords_ge`)**: extends the projection theorem
   to subspaces $H \subseteq \mathbb{R}^n$ of codimension $\le 2\delta n$ for $0 < \varepsilon \le
   1 / 60000$.

## Main declarations

- `ProbabilityTheory.nearestCubePoint`, `ProbabilityTheory.tightCubeCoords`,
  `ProbabilityTheory.cubeFaceSlab`: nearest-point projection onto $K \cap [-1, 1]^n$, tight $\pm 1$
  coordinate finset, and partial-slab intersection $K(I)$.
- `ProbabilityTheory.stdGaussian_tightCubeCoords_ge`: full-space nearest-cube Gaussian projection
  theorem ($\varepsilon \le 1 / 9000$).
- `ProbabilityTheory.stdGaussian_subspace_tightCubeCoords_ge`: subspace nearest-cube Gaussian
  projection theorem ($\varepsilon \le 1 / 60000$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Nearest-Cube Hilbert Projection and Inactive-Slab Distance -/

section ProjectionCore

/-- Partial-slab body $K(I) = K \cap \{z \in \mathbb{R}^n : \forall i \in I, |z_i| \le 1\}$. -/
def cubeFaceSlab {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  K ∩ {z | ∀ i ∈ I, |z.ofLp i| ≤ 1}

/-- Definitional unfolding of `cubeFaceSlab K I`. -/
theorem cubeFaceSlab_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    cubeFaceSlab K I = K ∩ {z | ∀ i ∈ I, |z.ofLp i| ≤ 1} := by rfl

/-- Restricting to the empty index set leaves $K$ unchanged. -/
theorem cubeFaceSlab_empty {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    cubeFaceSlab K ∅ = K := by
  ext z; simp [cubeFaceSlab]

/-- Coordinate finset $I^*(y) = \{i \in \mathrm{Fin}\,n : y_i = 1 \lor y_i = -1\}$. -/
def tightCubeCoords {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ y.ofLp i = 1 ∨ y.ofLp i = -1

/-- Coordinate $i$ belongs to `tightCubeCoords y` iff $y_i \in \{1, -1\}$. -/
theorem mem_tightCubeCoords_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ tightCubeCoords y ↔ (y.ofLp i = 1 ∨ y.ofLp i = -1) := by
  classical
  simp [tightCubeCoords]

/-- Equivalence between $|y_i| = 1$ and membership in `tightCubeCoords y`. -/
theorem abs_eq_one_iff_mem_tightCubeCoords {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    |y.ofLp i| = 1 ↔ i ∈ tightCubeCoords y := by
  rw [mem_tightCubeCoords_iff, abs_eq (by positivity)]

/-- Compactness of the standard hypercube $[-1, 1]^n \subseteq \mathbb{R}^n$. -/
theorem isCompact_stdCube (n : ℕ) : IsCompact (stdCube n) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) √(n : ℝ)).of_isClosed_subset
    (isClosed_stdCube n) fun y hy ↦ ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖y‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (y.ofLp i), mem_stdCube_iff.mp hy i]
  exact (Real.sqrt_sq (norm_nonneg y)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Euclidean nearest-point projection of $x \in \mathbb{R}^n$ onto $K \cap [-1, 1]^n$ (defaulting
to $0$ if $K \cap [-1, 1]^n$ is empty or $K$ is non-closed). -/
noncomputable def nearestCubePoint {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : (K ∩ stdCube n).Nonempty ∧ IsClosed K then
    ((isCompact_stdCube n).inter_left h.2 |>.exists_isMinOn (f := fun w ↦ ‖x - w‖) h.1
      (continuous_norm.comp ((continuous_const (y := x)).sub continuous_id)).continuousOn).choose
  else 0

/-- Membership, optimality, and variational inequality for `nearestCubePoint`. -/
theorem nearestCubePoint_spec {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : (K ∩ stdCube n).Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin n)) :
    nearestCubePoint K x ∈ K ∩ stdCube n ∧
    (∀ w ∈ K ∩ stdCube n, ‖x - nearestCubePoint K x‖ ≤ ‖x - w‖) ∧
    (∀ w ∈ K ∩ stdCube n, ⟪x - nearestCubePoint K x, w - nearestCubePoint K x⟫ ≤ 0) := by
  classical
  have hcond : (K ∩ stdCube n).Nonempty ∧ IsClosed K := ⟨hK_ne, hK_closed⟩
  let hex := (isCompact_stdCube n).inter_left hK_closed |>.exists_isMinOn (f := fun w ↦ ‖x - w‖)
    hK_ne (continuous_norm.comp ((continuous_const (y := x)).sub continuous_id)).continuousOn
  have hdef : nearestCubePoint K x = hex.choose := by simp [nearestCubePoint, hcond]
  have hmem : nearestCubePoint K x ∈ K ∩ stdCube n := hdef ▸ hex.choose_spec.1
  have hmin : ∀ w ∈ K ∩ stdCube n, ‖x - nearestCubePoint K x‖ ≤ ‖x - w‖ :=
    fun w hw ↦ hdef ▸ hex.choose_spec.2 hw
  refine ⟨hmem, hmin, fun w hw ↦ ?_⟩
  let p := nearestCubePoint K x
  by_contra hpos
  have hgt : 0 < ⟪x - p, w - p⟫ := not_le.mp hpos
  let d := w - p
  rcases eq_or_ne d 0 with hd0 | hd_ne
  · simp [d, hd0] at hgt
  · have hdn : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    let t : ℝ := min (1 / 2) (⟪x - p, d⟫ / ‖d‖ ^ 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hgt hdn)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let wt := (1 - t) • p + t • w
    have hwt_mem : wt ∈ K ∩ stdCube n :=
      (hK_conv.inter (convex_stdCube n)) hmem hw (by linarith) ht_pos.le (by ring)
    have hdiff : x - wt = (x - p) - t • d := by dsimp [wt, d]; module
    have hsq : ‖x - wt‖ ^ 2 < ‖x - p‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, mul_pow]
      have htd : t * ‖d‖ ^ 2 ≤ ⟪x - p, d⟫ :=
        (le_div_iff₀ hdn).mp (min_le_right (1 / 2 : ℝ) (⟪x - p, d⟫ / ‖d‖ ^ 2))
      nlinarith
    have hge_sq : ‖x - p‖ ^ 2 ≤ ‖x - wt‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin wt hwt_mem) 2
    linarith

/-- Uniqueness of the Euclidean nearest point in $K \cap [-1, 1]^n$. -/
theorem eq_nearestCubePoint_of_norm_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {x y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ K ∩ stdCube n) (hmin : ∀ w ∈ K ∩ stdCube n, ‖x - y‖ ≤ ‖x - w‖) :
    y = nearestCubePoint K x := by
  obtain ⟨hp_mem, hp_min, hp_in⟩ := nearestCubePoint_spec ⟨y, hy⟩ hK_closed hK_conv x
  let p := nearestCubePoint K x
  have hle1 : ‖x - y‖ ^ 2 ≤ ‖x - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hmin p hp_mem) 2
  have hvar := hp_in y hy
  have hsq : ‖y - p‖ ^ 2 ≤ 0 := by
    have hsp : x - y = (x - p) - (y - p) := by abel
    rw [hsp, norm_sub_sq_real] at hle1
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (y - p)]))

/-- $1$-Lipschitz continuity (and hence Borel measurability) of `nearestCubePoint K`. -/
theorem continuous_nearestCubePoint {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : (K ∩ stdCube n).Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    Continuous (nearestCubePoint K) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  obtain ⟨hm1, _, hin1⟩ := nearestCubePoint_spec hK_ne hK_closed hK_conv x₁
  obtain ⟨hm2, _, hin2⟩ := nearestCubePoint_spec hK_ne hK_closed hK_conv x₂
  set y₁ := nearestCubePoint K x₁
  set y₂ := nearestCubePoint K x₂
  rcases eq_or_ne y₁ y₂ with heq | hne
  · simp [heq, norm_nonneg]
  · have hy_pos : 0 < ‖y₁ - y₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsum : ‖y₁ - y₂‖ ^ 2 ≤ ⟪x₁ - x₂, y₁ - y₂⟫ := by
      have h1 := hin1 y₂ hm2
      have h2 := hin2 y₁ hm1
      rw [← real_inner_self_eq_norm_sq]
      have hid : ⟪x₁ - y₁, y₂ - y₁⟫ + ⟪x₂ - y₂, y₁ - y₂⟫ =
          ⟪y₁ - y₂, y₁ - y₂⟫ - ⟪x₁ - x₂, y₁ - y₂⟫ := by
        simp only [inner_sub_left, inner_sub_right]
        rw [real_inner_comm y₂ y₁]
        ring
      linarith
    have hcs := hsum.trans (real_inner_le_norm (x₁ - x₂) (y₁ - y₂))
    nlinarith

/-- Inactive-slab projection distance bound: for every $x \in \mathbb{R}^n$, $y^* =
\mathrm{nearestCubePoint}\,K\,x$ minimizes $\|x - z\|$ over $K(I^*(y^*))$, so
$\mathrm{dist}(x, [-1, 1]^n) \le \|x - y^*\| \le \mathrm{dist}(x, K(I^*(y^*)))$. -/
theorem infDist_stdCube_le_infDist_cubeFaceSlab {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : (K ∩ stdCube n).Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (x : EuclideanSpace ℝ (Fin n)) :
    let y := nearestCubePoint K x
    infDist x (stdCube n) ≤ ‖x - y‖ ∧
    ‖x - y‖ ≤ infDist x (cubeFaceSlab K (tightCubeCoords y)) := by
  set y := nearestCubePoint K x
  obtain ⟨hy_mem, hy_min, _⟩ := nearestCubePoint_spec hK_ne hK_closed hK_conv x
  set I := tightCubeCoords y
  let P := cubeFaceSlab K I
  let Q : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i ∉ I, |z.ofLp i| ≤ 1}
  have hP_conv : Convex ℝ P := by
    refine hK_conv.inter fun u hu v hv a b ha hb hab i hi ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * u.ofLp i + b * v.ofLp i|
        ≤ a * |u.ofLp i| + b * |v.ofLp i| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hu i hi) ha)
            (mul_le_mul_of_nonneg_left (hv i hi) hb)
      _ = 1 := by linarith
  have hPQ_eq : P ∩ Q = K ∩ stdCube n := by
    ext z
    simp only [P, Q, cubeFaceSlab, mem_inter_iff, mem_stdCube_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hzK, hzI⟩, hzIc⟩ ↦ ⟨hzK, fun i ↦ ?_⟩,
      fun ⟨hzK, hzC⟩ ↦ ⟨⟨hzK, fun i _ ↦ hzC i⟩, fun i _ ↦ hzC i⟩⟩
    by_cases hi : i ∈ I
    · exact hzI i hi
    · exact hzIc i hi
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖x - z‖
  have hg_conv : ConvexOn ℝ P g := by
    refine ⟨hP_conv, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp [g]
    have hcomb : x - (a • u + b • v) = a • (x - u) + b • (x - v) := by
      calc x - (a • u + b • v) = (a + b) • x - (a • u + b • v) := by rw [hab, one_smul]
        _ = a • (x - u) + b • (x - v) := by module
    rw [hcomb]
    calc ‖a • (x - u) + b • (x - v)‖
        ≤ ‖a • (x - u)‖ + ‖b • (x - v)‖ := norm_add_le _ _
      _ = a * ‖x - u‖ + b * ‖x - v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
  have hy_in_P : y ∈ P := ⟨hy_mem.1, fun i _ ↦ mem_stdCube_iff.mp hy_mem.2 i⟩
  have hy_int_Q : y ∈ interior Q := by
    classical
    let U : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i ∈ (Finset.univ \ I),
      {z : EuclideanSpace ℝ (Fin n) | |z.ofLp i| < 1}
    have hU_open : IsOpen U := isOpen_biInter_finset fun i _ ↦
      isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const
    have hU_sub : U ⊆ Q := fun z hz i hi ↦ by
      have hm : i ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      exact (Set.mem_iInter₂.mp hz i hm).le
    refine mem_interior.mpr ⟨U, hU_sub, hU_open, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    have hi_not : i ∉ I := (Finset.mem_sdiff.mp hi).2
    have hle1 : |y.ofLp i| ≤ 1 := mem_stdCube_iff.mp hy_mem.2 i
    exact lt_of_le_of_ne hle1 fun heq ↦ hi_not (abs_eq_one_iff_mem_tightCubeCoords.mp heq)
  have hmin_PQ : IsMinOn g (P ∩ Q) y := by
    rw [hPQ_eq]; exact fun w hw ↦ hy_min w hw
  have hmin_P : IsMinOn g P y :=
    hP_conv.isMinOn_of_isMinOn_inter_of_mem_interior hg_conv hmin_PQ hy_in_P hy_int_Q
  refine ⟨(infDist_le_dist_of_mem hy_mem.2).trans_eq (dist_eq_norm x y), ?_⟩
  obtain ⟨z₀, hz₀⟩ := hK_ne
  have hP_ne : P.Nonempty := ⟨z₀, hz₀.1, fun i _ ↦ mem_stdCube_iff.mp hz₀.2 i⟩
  refine (le_infDist hP_ne).mpr fun z hz ↦ ?_
  rw [dist_eq_norm]
  exact hmin_P hz

end ProjectionCore

/-! ### Section 2: Full-Space and Subspace Nearest-Cube Projection Theorems -/

section SubspaceProjection

/-- Iterated Šidák–Khatri slab intersection inside an arbitrary linear subspace
$H \subseteq \mathbb{R}^n$: $\gamma_H(K_H \cap \{z \in H : \forall i \in I, |z_i| \le 1\}) \ge
\gamma_H(K_H) \cdot e^{-|I| / 2}$. -/
private lemma stdGaussian_subspace_cubeFaceSlab_ge {n : ℕ}
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) (I : Finset (Fin n)) :
    (stdGaussian H).real ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' K) *
        Real.exp (-(I.card : ℝ) / 2) ≤
      (stdGaussian H).real
        ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' cubeFaceSlab K I) := by
  classical
  induction I using Finset.induction with
  | empty =>
      simp [cubeFaceSlab_empty]
  | @insert i₀ J hi₀ ih =>
      let valH : H → EuclideanSpace ℝ (Fin n) := Subtype.val
      let KJ : Set H := valH ⁻¹' cubeFaceSlab K J
      have hKJ_conv : Convex ℝ KJ := by
        refine (hK_conv.inter ?_).linear_preimage H.subtype
        intro u hu v hv a b ha hb hab i hi
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |a * u.ofLp i + b * v.ofLp i|
            ≤ a * |u.ofLp i| + b * |v.ofLp i| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (hu i hi) ha)
                (mul_le_mul_of_nonneg_left (hv i hi) hb)
          _ = 1 := by linarith
      have hKJ_sym : ∀ z ∈ KJ, -z ∈ KJ := fun z hz ↦
        ⟨hK_sym z.1 hz.1, fun i hi ↦ by change |(-z.1).ofLp i| ≤ 1; simpa using hz.2 i hi⟩
      let vH : H := H.orthogonalProjectionOnto (EuclideanSpace.single i₀ 1)
      have hvH_norm : ‖vH‖ ≤ 1 := by
        calc ‖vH‖ = ‖H.starProjection (EuclideanSpace.single i₀ 1)‖ := rfl
          _ ≤ ‖(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ := by
              have hsq := Submodule.norm_sq_eq_add_norm_sq_starProjection
                (EuclideanSpace.single i₀ (1 : ℝ)) H
              nlinarith [norm_nonneg (H.starProjection (EuclideanSpace.single i₀ 1)),
                norm_nonneg (EuclideanSpace.single i₀ (1 : ℝ))]
          _ = 1 := by simp
      have hinner_vH : ∀ z : H, ⟪vH, z⟫ = (z.1).ofLp i₀ := fun z ↦ by
        have horth : ⟪(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) -
            (vH : EuclideanSpace ℝ (Fin n)), (z : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
          H.starProjection_inner_eq_zero _ z.1 z.2
        have heq : ⟪(vH : EuclideanSpace ℝ (Fin n)), (z : EuclideanSpace ℝ (Fin n))⟫ =
            ⟪(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)),
              (z : EuclideanSpace ℝ (Fin n))⟫ := by
          rw [inner_sub_left] at horth; linarith
        simpa [EuclideanSpace.inner_single_left] using heq
      have hins_eq : valH ⁻¹' cubeFaceSlab K (insert i₀ J) =
          KJ ∩ gaussianStrip vH 1 := by
        ext z
        simp only [KJ, cubeFaceSlab, mem_preimage, mem_inter_iff, Set.mem_ofPred_eq,
          Finset.forall_mem_insert, mem_gaussianStrip_iff, hinner_vH]
        tauto
      have hstep : (stdGaussian H).real KJ * Real.exp (-1 / 2) ≤
          (stdGaussian H).real (KJ ∩ gaussianStrip vH 1) := by
        rcases eq_or_ne vH 0 with hv0 | hv_ne
        · have huniv : gaussianStrip vH 1 = univ := by ext z; simp [hv0]
          rw [huniv, inter_univ]
          exact mul_le_of_le_one_right measureReal_nonneg
            (Real.exp_le_one_iff.mpr (by norm_num))
        · have hvp : 0 < ‖vH‖ := norm_pos_iff.mpr hv_ne
          set uH : H := ‖vH‖⁻¹ • vH
          have huH : ‖uH‖ = 1 := by
            have hvE : 0 < ‖(vH : EuclideanSpace ℝ (Fin n))‖ := hvp
            dsimp [uH]; rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hvE,
              inv_mul_cancel₀ hvE.ne']
          set t : ℝ := 1 / ‖vH‖
          have ht_ge1 : 1 ≤ t := (one_le_div hvp).mpr hvH_norm
          have hstrip_eq : gaussianStrip vH 1 = gaussianStrip uH t := by
            ext z
            simp only [mem_gaussianStrip_iff, uH, t, inner_smul_left, RCLike.conj_to_real,
              abs_mul, abs_inv, abs_of_pos hvp, one_div]
            rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hvp), mul_one]
          rw [hstrip_eq]
          calc (stdGaussian H).real KJ * Real.exp (-1 / 2)
              ≤ (stdGaussian H).real KJ * gaussianSymStripMass 1 :=
                mul_le_mul_of_nonneg_left gaussianSymStripMass_one_ge_exp_neg_half
                  measureReal_nonneg
            _ ≤ (stdGaussian H).real KJ * gaussianSymStripMass t :=
                mul_le_mul_of_nonneg_left (gaussianSymStripMass_mono ht_ge1) measureReal_nonneg
            _ ≤ (stdGaussian H).real (KJ ∩ gaussianStrip uH t) :=
                stdGaussian_real_inter_gaussianStrip_ge hKJ_conv hKJ_sym huH t
      rw [hins_eq, Finset.card_insert_of_notMem hi₀, Nat.cast_add, Nat.cast_one]
      calc (stdGaussian H).real (valH ⁻¹' K) * Real.exp (-((J.card : ℝ) + 1) / 2)
          = ((stdGaussian H).real (valH ⁻¹' K) * Real.exp (-(J.card : ℝ) / 2)) *
              Real.exp (-1 / 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (stdGaussian H).real KJ * Real.exp (-1 / 2) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ ≤ (stdGaussian H).real (KJ ∩ gaussianStrip vH 1) := hstep

/-- Two-step subspace thickening bound: if $\mathrm{codim}(H) \le
2\delta n$, $K \subseteq H$ has $\gamma_H(K) \ge e^{-\delta n}$, and $|I| \le \varepsilon n$ with
$\varepsilon / 2 \le \delta$, then $\gamma_n(K(I)_{7\sqrt{2\delta n}}) \ge 1 - 2 e^{-2\delta n}$. -/
private lemma stdGaussian_cthickening_four_subspace_ge {n : ℕ}
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hcodim : ((Module.finrank ℝ Hᗮ : ℕ) : ℝ) ≤ 2 * δ * (n : ℝ)) :
    1 - Real.exp (-(2 * δ * (n : ℝ))) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        (cthickening (4 * √(2 * δ * (n : ℝ))) (H : Set (EuclideanSpace ℝ (Fin n)))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set r : ℝ := √(2 * δ * (n : ℝ))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  let k := Module.finrank ℝ Hᗮ
  let bperp : OrthonormalBasis (Fin k) ℝ Hᗮ := stdOrthonormalBasis ℝ Hᗮ
  let S_perp : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ j : Fin k, gaussianStrip ((bperp j : EuclideanSpace ℝ (Fin n))) 1
  have hS_sub_Hr : S_perp ⊆ cthickening r (H : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦ by
    let p_perp : Hᗮ := Hᗮ.orthogonalProjectionOnto x
    have hp_sq : ‖p_perp‖ ^ 2 ≤ (k : ℝ) := by
      rw [← bperp.sum_sq_inner_right p_perp]
      refine (Finset.sum_le_sum (g := fun _ : Fin k ↦ (1 : ℝ)) fun j _ ↦ ?_).trans_eq (by simp)
      have hj : |⟪(bperp j : EuclideanSpace ℝ (Fin n)), x⟫| ≤ 1 :=
        mem_gaussianStrip_iff.mp (Set.mem_iInter.mp hx j)
      have hin_eq : ⟪bperp j, p_perp⟫ = ⟪(bperp j : EuclideanSpace ℝ (Fin n)), x⟫ := by
        have horth : ⟪x - (p_perp : EuclideanSpace ℝ (Fin n)),
            (bperp j : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
          Hᗮ.starProjection_inner_eq_zero x _ (bperp j).2
        rw [inner_sub_left] at horth
        have h1 := sub_eq_zero.mp horth
        calc ⟪bperp j, p_perp⟫
            = ⟪(bperp j : EuclideanSpace ℝ (Fin n)), (p_perp : EuclideanSpace ℝ (Fin n))⟫ := rfl
          _ = ⟪(p_perp : EuclideanSpace ℝ (Fin n)), (bperp j : EuclideanSpace ℝ (Fin n))⟫ :=
              real_inner_comm _ _
          _ = ⟪x, (bperp j : EuclideanSpace ℝ (Fin n))⟫ := h1.symm
          _ = ⟪(bperp j : EuclideanSpace ℝ (Fin n)), x⟫ := real_inner_comm _ _
      rw [hin_eq]; nlinarith [abs_le.mp hj]
    have hdist_H : dist x (H.starProjection x) ≤ r := by
      have hdiff : x - H.starProjection x = (p_perp : EuclideanSpace ℝ (Fin n)) := by simp [p_perp]
      rw [dist_eq_norm, hdiff]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (hp_sq.trans hcodim))
    exact mem_cthickening_of_dist_le x (H.starProjection x) r _
      (H.starProjection_apply_mem x) hdist_H
  have hS_gauss : Real.exp (-2 * δ * (n : ℝ)) ≤ μ.real S_perp := by
    have hroy := stdGaussian_finset_prod_le_iInter_of_convex_symmetric
      (Finset.univ : Finset (Fin k))
      (K := fun j : Fin k ↦ gaussianStrip ((bperp j : EuclideanSpace ℝ (Fin n))) 1)
      (fun j _ ↦ convex_gaussianStrip _ 1) (fun j _ _ hz ↦ neg_mem_gaussianStrip hz)
    have hreal := ENNReal.toReal_mono (measure_ne_top μ _) hroy
    have hiInter_eq : (⋂ j ∈ (Finset.univ : Finset (Fin k)),
        gaussianStrip ((bperp j : EuclideanSpace ℝ (Fin n))) 1) = S_perp := by ext x; simp [S_perp]
    rw [ENNReal.toReal_prod, hiInter_eq, ← measureReal_def] at hreal
    have hunit : ∀ j : Fin k, ‖(bperp j : EuclideanSpace ℝ (Fin n))‖ = 1 :=
      fun j ↦ bperp.orthonormal.1 j
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        Real.exp (-1 / 2) ≤ (μ (gaussianStrip ((bperp j : EuclideanSpace ℝ (Fin n))) 1)).toReal :=
      fun j _ ↦ by
        rw [← measureReal_def, stdGaussian_real_gaussianStrip_of_norm_eq_one (hunit j) 1]
        exact gaussianSymStripMass_one_ge_exp_neg_half
    calc Real.exp (-2 * δ * (n : ℝ))
        ≤ Real.exp (-(k : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (∑ _j : Fin k, (-1 / 2 : ℝ)) := by simp [div_eq_mul_inv, mul_comm]
      _ = ∏ _j : Fin k, Real.exp (-1 / 2) := Real.exp_sum _ _
      _ ≤ ∏ j ∈ (Finset.univ : Finset (Fin k)),
            (μ (gaussianStrip ((bperp j : EuclideanSpace ℝ (Fin n))) 1)).toReal := by
          gcongr with j hj; exact hterm j hj
      _ ≤ μ.real S_perp := hreal
  have hHr_gauss : Real.exp (-(2 * δ * (n : ℝ))) ≤
      μ.real (cthickening r (H : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [show -(2 * δ * (n : ℝ)) = -2 * δ * (n : ℝ) by ring]
    exact hS_gauss.trans (measureReal_mono hS_sub_Hr)
  have h3 := stdGaussian_cthickening_three_sqrt_ge
    (K := cthickening r (H : Set (EuclideanSpace ℝ (Fin n))))
    isClosed_cthickening.measurableSet (mul_nonneg zero_le_two hδ0) (Nat.cast_nonneg n) hHr_gauss
  have hsub4 : cthickening (3 * r) (cthickening r (H : Set (EuclideanSpace ℝ (Fin n)))) ⊆
      cthickening (4 * r) (H : Set (EuclideanSpace ℝ (Fin n))) := by
    refine (cthickening_cthickening_subset (by positivity) hr_nn _).trans ?_
    rw [show 3 * r + r = 4 * r by ring]
  exact h3.trans (measureReal_mono hsub4)

private lemma stdGaussian_subspace_cthickening_seven_ge {n : ℕ}
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hcodim : ((Module.finrank ℝ Hᗮ : ℕ) : ℝ) ≤ 2 * δ * (n : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-δ * (n : ℝ)) ≤
      (stdGaussian H).real ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' K))
    {I : Finset (Fin n)} (hI_le : (I.card : ℝ) / 2 ≤ δ * (n : ℝ)) :
    1 - 2 * Real.exp (-2 * δ * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        (cthickening (7 * √(2 * δ * (n : ℝ))) (cubeFaceSlab K I)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set r : ℝ := √(2 * δ * (n : ℝ))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hH4r_gauss : 1 - Real.exp (-(2 * δ * (n : ℝ))) ≤
      μ.real (cthickening (4 * r) (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    stdGaussian_cthickening_four_subspace_ge H hδ0 hcodim
  -- Step 2: Inside `H`, `K_H(I)` has `γ_H(cthickening (3 * r) K_H(I)) ≥ 1 - exp (-2 * δ * n)`.
  let valH : H → EuclideanSpace ℝ (Fin n) := Subtype.val
  let KHI : Set H := valH ⁻¹' cubeFaceSlab K I
  have hKHI_meas : MeasurableSet KHI := by
    refine (hK_meas.inter ?_).preimage continuous_subtype_val.measurable
    have heq : {z : EuclideanSpace ℝ (Fin n) | ∀ i ∈ I, |z.ofLp i| ≤ 1} =
        ⋂ i ∈ I, {z : EuclideanSpace ℝ (Fin n) | |z.ofLp i| ≤ 1} := by ext z; simp
    rw [heq]
    exact MeasurableSet.biInter I.countable_toSet fun i _ ↦
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i))
        continuous_const).measurableSet
  have hKHI_gauss : Real.exp (-(2 * δ * (n : ℝ))) ≤ (stdGaussian H).real KHI := by
    have hslab := stdGaussian_subspace_cubeFaceSlab_ge H hK_conv hK_sym I
    calc Real.exp (-(2 * δ * (n : ℝ)))
        ≤ Real.exp (-δ * (n : ℝ) + -(I.card : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-δ * (n : ℝ)) * Real.exp (-(I.card : ℝ) / 2) := Real.exp_add _ _
      _ ≤ (stdGaussian H).real (valH ⁻¹' K) * Real.exp (-(I.card : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hK_gauss (Real.exp_pos _).le
      _ ≤ (stdGaussian H).real KHI := hslab
  have hKHI_3r : 1 - Real.exp (-(2 * δ * (n : ℝ))) ≤
      (stdGaussian H).real (cthickening (3 * r) KHI) :=
    stdGaussian_cthickening_three_sqrt_ge hKHI_meas (mul_nonneg zero_le_two hδ0)
      (Nat.cast_nonneg n) hKHI_gauss
  -- Push `(stdGaussian ℝ^n)` to `stdGaussian H` via `H.orthogonalProjectionOnto`:
  have hproj_map : μ.map H.orthogonalProjectionOnto = stdGaussian H := by
    have hprod := map_orthogonalProd_stdGaussian H
    let addOrth : Hᗮ × H → EuclideanSpace ℝ (Fin n) := fun p ↦ (p.1 : _) + (p.2 : _)
    have hcomp : H.orthogonalProjectionOnto ∘ addOrth = Prod.snd := by
      funext p
      apply Subtype.ext
      change (H.starProjection ((p.1 : EuclideanSpace ℝ (Fin n)) + (p.2 : _)) :
        EuclideanSpace ℝ (Fin n)) = (p.2 : _)
      rw [map_add, H.starProjection_mem_subspace_eq_self p.2]
      have h0 : H.starProjection (p.1 : EuclideanSpace ℝ (Fin n)) = 0 :=
        H.starProjection_apply_eq_zero_iff.mpr p.1.2
      simp [h0]
    have hm1 : Measurable addOrth :=
      ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).measurable
    calc μ.map H.orthogonalProjectionOnto
        = (((stdGaussian Hᗮ).prod (stdGaussian H)).map addOrth).map H.orthogonalProjectionOnto := by
            dsimp [μ, addOrth]; rw [hprod]
      _ = ((stdGaussian Hᗮ).prod (stdGaussian H)).map Prod.snd := by
            rw [Measure.map_map H.orthogonalProjectionOnto.continuous.measurable hm1, hcomp]
      _ = stdGaussian H := Measure.snd_prod
  let E1 : Set (EuclideanSpace ℝ (Fin n)) :=
    cthickening (4 * r) (H : Set (EuclideanSpace ℝ (Fin n)))
  let E2 : Set (EuclideanSpace ℝ (Fin n)) :=
    H.orthogonalProjectionOnto ⁻¹' cthickening (3 * r) KHI
  have hE1_meas : MeasurableSet E1 := isClosed_cthickening.measurableSet
  have hE2_meas : MeasurableSet E2 :=
    isClosed_cthickening.measurableSet.preimage H.orthogonalProjectionOnto.continuous.measurable
  have hE2_gauss : 1 - Real.exp (-(2 * δ * (n : ℝ))) ≤ μ.real E2 := by
    have heq : μ.real E2 = (stdGaussian H).real (cthickening (3 * r) KHI) := by
      rw [← hproj_map]
      simp [E2, measureReal_def, Measure.map_apply
        H.orthogonalProjectionOnto.continuous.measurable isClosed_cthickening.measurableSet]
    rwa [heq]
  have hsub_7r : E1 ∩ E2 ⊆ cthickening (7 * r) (cubeFaceSlab K I) := fun x ⟨hx1, hx2⟩ ↦ by
    rw [mem_cthickening_iff]
    have hx_H : edist x (H.starProjection x) ≤ ENNReal.ofReal (4 * r) := by
      rw [H.edist_starProjection_eq_infEDist]
      exact mem_cthickening_iff.mp hx1
    have hz_KHI : infEDist (H.orthogonalProjectionOnto x) KHI ≤ ENNReal.ofReal (3 * r) :=
      mem_cthickening_iff.mp hx2
    have himg : infEDist (H.starProjection x) (cubeFaceSlab K I) ≤
        infEDist (H.orthogonalProjectionOnto x) KHI := by
      refine le_iInf₂ fun w hw ↦ ?_
      have hw_mem : (w : EuclideanSpace ℝ (Fin n)) ∈ cubeFaceSlab K I := hw
      exact (infEDist_le_edist_of_mem hw_mem).trans_eq rfl
    calc infEDist x (cubeFaceSlab K I)
        ≤ edist x (H.starProjection x) + infEDist (H.starProjection x) (cubeFaceSlab K I) :=
          infEDist_le_edist_add_infEDist
      _ ≤ ENNReal.ofReal (4 * r) + ENNReal.ofReal (3 * r) :=
          add_le_add hx_H (himg.trans hz_KHI)
      _ = ENNReal.ofReal (7 * r) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Combine `E1` and `E2` via probability union bound:
  have hinter_ge : 1 - 2 * Real.exp (-2 * δ * (n : ℝ)) ≤ μ.real (E1 ∩ E2) := by
    have hc1 : μ.real E1ᶜ ≤ Real.exp (-(2 * δ * (n : ℝ))) := by
      rw [probReal_compl_eq_one_sub hE1_meas]; linarith
    have hc2 : μ.real E2ᶜ ≤ Real.exp (-(2 * δ * (n : ℝ))) := by
      rw [probReal_compl_eq_one_sub hE2_meas]; linarith
    have hcu : μ.real (E1ᶜ ∪ E2ᶜ) ≤ 2 * Real.exp (-(2 * δ * (n : ℝ))) :=
      (measureReal_union_le E1ᶜ E2ᶜ).trans (by linarith)
    have hcompl_eq : (E1ᶜ ∪ E2ᶜ)ᶜ = E1 ∩ E2 := by ext x; simp
    have hpr := probReal_compl_eq_one_sub (hE1_meas.compl.union hE2_meas.compl) (μ := μ)
    rw [hcompl_eq] at hpr
    rw [show -2 * δ * (n : ℝ) = -(2 * δ * (n : ℝ)) by ring]
    linarith
  exact hinter_ge.trans (measureReal_mono hsub_7r)

/-- **Subspace Nearest-Cube Gaussian Projection Theorem**:
for $0 < \varepsilon \le 1 / 60000$, $\delta = \frac{3}{2}\varepsilon \log_2(1 / \varepsilon)$,
any linear subspace $H \subseteq \mathbb{R}^n$ of codimension $\le 2\delta n$, and any closed
convex origin-symmetric body $K \subseteq H$ with $\gamma_H(K) \ge e^{-\delta n}$,
$\gamma_n(\{x^* : |I^*(y^*(x^*))| \ge \varepsilon n\}) \ge
1 - e^{-n / 800} - 2 e^{-\delta n}$. -/
theorem stdGaussian_subspace_tightCubeCoords_ge {n : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 60000)
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hcodim : ((Module.finrank ℝ Hᗮ : ℕ) : ℝ) ≤ 2 * rothvossDelta ε * (n : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian H).real ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' K)) :
    1 - Real.exp (-(n : ℝ) / 800) - 2 * Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {x | nearestCubePoint K x ∈ (H : Set (EuclideanSpace ℝ (Fin n))) ∧
          ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have huniv : {x : EuclideanSpace ℝ (Fin 0) |
        nearestCubePoint K x ∈ (H : Set (EuclideanSpace ℝ (Fin 0))) ∧
          ε * ((0 : ℕ) : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} = univ := by
      ext x
      simp [Subsingleton.elim (nearestCubePoint K x) 0, H.zero_mem]
    rw [huniv]
    have h1 : (stdGaussian (EuclideanSpace ℝ (Fin 0))).real univ = 1 := by simp
    rw [h1]
    linarith [Real.exp_pos (-(0 : ℝ) / 800), Real.exp_pos (-rothvossDelta ε * (0 : ℝ))]
  · let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    set δ := rothvossDelta ε
    obtain ⟨hδ_pos, hhalf_δ, h7_lt, _⟩ := rothvossDelta_bounds_60000 hε0 hε
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
      have hKH_ne : ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' K).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK_gauss
        linarith [Real.exp_pos (-δ * (n : ℝ))]
      obtain ⟨z₀, hz₀⟩ := hKH_ne
      simpa using hK_conv hz₀ (hK_sym z₀.1 hz₀) (a := 1 / 2) (b := 1 / 2)
        (by positivity) (by positivity) (by ring)
    have hKC_ne : (K ∩ stdCube n).Nonempty := ⟨0, h0_mem, zero_mem_stdCube n⟩
    let smallSets := Finset.univ.filter fun I : Finset (Fin n) ↦ (I.card : ℝ) ≤ ε * (n : ℝ)
    let r7 : ℝ := 7 * √(2 * δ * (n : ℝ))
    have hr7_lt : r7 < (1 / 5 : ℝ) * √(n : ℝ) := by
      dsimp [r7]
      have hnR : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
      rw [Real.sqrt_mul (by positivity)]
      calc 7 * (√(2 * δ) * √(n : ℝ)) = (7 * √(2 * δ)) * √(n : ℝ) := by ring
        _ < (1 / 5 : ℝ) * √(n : ℝ) := mul_lt_mul_of_pos_right h7_lt hnR
    let BadCube : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | infDist x (stdCube n) < (1 / 5 : ℝ) * √(n : ℝ)}
    let BadSlab : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋃ I ∈ smallSets, (cthickening r7 (cubeFaceSlab K I))ᶜ
    have hBadCube_meas : MeasurableSet BadCube :=
      (isOpen_lt (continuous_infDist_pt (stdCube n)) continuous_const).measurableSet
    have hBadSlab_meas : MeasurableSet BadSlab :=
      MeasurableSet.biUnion smallSets.countable_toSet fun I _ ↦
        isClosed_cthickening.measurableSet.compl
    have hBadSlab_le : μ.real BadSlab ≤ 2 * Real.exp (-δ * (n : ℝ)) := by
      have hterm : ∀ I ∈ smallSets,
          μ.real (cthickening r7 (cubeFaceSlab K I))ᶜ ≤ 2 * Real.exp (-2 * δ * (n : ℝ)) :=
        fun I hI ↦ by
          have hI_card : (I.card : ℝ) ≤ ε * (n : ℝ) := (Finset.mem_filter.mp hI).2
          have hI_half : (I.card : ℝ) / 2 ≤ δ * (n : ℝ) := by nlinarith
          have hge := stdGaussian_subspace_cthickening_seven_ge H hδ_pos.le hcodim
            hK_closed.measurableSet hK_conv hK_sym hK_gauss hI_half
          rw [probReal_compl_eq_one_sub isClosed_cthickening.measurableSet]
          linarith
      calc μ.real BadSlab
          ≤ ∑ I ∈ smallSets, μ.real (cthickening r7 (cubeFaceSlab K I))ᶜ :=
            measureReal_biUnion_finset_le smallSets _
        _ ≤ ∑ _I ∈ smallSets, 2 * Real.exp (-2 * δ * (n : ℝ)) := Finset.sum_le_sum hterm
        _ = (smallSets.card : ℝ) * (2 * Real.exp (-2 * δ * (n : ℝ))) := by simp
        _ ≤ Real.exp (δ * (n : ℝ)) * (2 * Real.exp (-2 * δ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (card_filter_card_le_le_exp_rothvossDelta hε0 (hε.trans (by norm_num)))
              (by positivity)
        _ = 2 * Real.exp (-δ * (n : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hgood_sub : (BadCube ∪ BadSlab)ᶜ ⊆
        {x | nearestCubePoint K x ∈ (H : Set (EuclideanSpace ℝ (Fin n))) ∧
          ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} := by
      intro x hx
      simp only [mem_compl_iff, mem_union, not_or] at hx
      obtain ⟨hnot_cube, hnot_slab⟩ := hx
      refine ⟨hK_sub (nearestCubePoint_spec hKC_ne hK_closed hK_conv x).1.1, ?_⟩
      have hdist_ge : (1 / 5 : ℝ) * √(n : ℝ) ≤ infDist x (stdCube n) :=
        le_of_not_gt hnot_cube
      by_contra hlt
      have hlt' : ((tightCubeCoords (nearestCubePoint K x)).card : ℝ) < ε * (n : ℝ) :=
        not_le.mp hlt
      let I := tightCubeCoords (nearestCubePoint K x)
      have hI_mem : I ∈ smallSets := Finset.mem_filter.mpr ⟨Finset.mem_univ I, hlt'.le⟩
      have hx_cth : x ∈ cthickening r7 (cubeFaceSlab K I) := by
        by_contra hnot
        exact hnot_slab (Set.mem_iUnion₂.mpr ⟨I, hI_mem, hnot⟩)
      have hinf_slab : infDist x (cubeFaceSlab K I) ≤ r7 := by
        rw [mem_cthickening_iff] at hx_cth
        unfold Metric.infDist
        exact ENNReal.toReal_le_of_le_ofReal (by dsimp [r7]; positivity) hx_cth
      have hproj_dist := infDist_stdCube_le_infDist_cubeFaceSlab hKC_ne hK_closed hK_conv x
      linarith [hproj_dist.1, hproj_dist.2]
    calc 1 - Real.exp (-(n : ℝ) / 800) - 2 * Real.exp (-δ * (n : ℝ))
        ≤ 1 - (μ.real BadCube + μ.real BadSlab) := by
          linarith [stdGaussian_infDist_stdCube_lt_le n, hBadSlab_le]
      _ ≤ 1 - μ.real (BadCube ∪ BadSlab) := by
          linarith [measureReal_union_le BadCube BadSlab (μ := μ)]
      _ = μ.real (BadCube ∪ BadSlab)ᶜ :=
          (probReal_compl_eq_one_sub (hBadCube_meas.union hBadSlab_meas)).symm
      _ ≤ μ.real {x | nearestCubePoint K x ∈ (H : Set (EuclideanSpace ℝ (Fin n))) ∧
            ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} :=
          measureReal_mono hgood_sub

/-- **Full-Space Nearest-Cube Gaussian Projection Theorem**:
for $0 < \varepsilon \le 1 / 9000$, $\delta = \frac{3}{2}\varepsilon \log_2(1 / \varepsilon)$,
and any closed convex origin-symmetric body $K \subseteq \mathbb{R}^n$ with
$\gamma_n(K) \ge e^{-\delta n}$,
$\gamma_n(\{x^* : |I^*(y^*(x^*))| \ge \varepsilon n\}) \ge
1 - e^{-n / 800} - e^{-\delta n}$. -/
theorem stdGaussian_tightCubeCoords_ge {n : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 9000)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K) :
    1 - Real.exp (-(n : ℝ) / 800) - Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {x | ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have huniv : {x : EuclideanSpace ℝ (Fin 0) |
        ε * ((0 : ℕ) : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} = univ := by
      ext x; simp
    rw [huniv]
    have h1 : (stdGaussian (EuclideanSpace ℝ (Fin 0))).real univ = 1 := by simp
    rw [h1]
    linarith [Real.exp_pos (-(0 : ℝ) / 800), Real.exp_pos (-rothvossDelta ε * (0 : ℝ))]
  · let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    set δ := rothvossDelta ε
    obtain ⟨hδ_pos, hhalf_δ, h3_lt, _⟩ := rothvossDelta_bounds_9000 hε0 hε
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
      have hK_ne : K.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK_gauss
        linarith [Real.exp_pos (-δ * (n : ℝ))]
      obtain ⟨z₀, hz₀⟩ := hK_ne
      simpa using hK_conv hz₀ (hK_sym z₀ hz₀) (a := 1 / 2) (b := 1 / 2)
        (by positivity) (by positivity) (by ring)
    have hKC_ne : (K ∩ stdCube n).Nonempty := ⟨0, h0_mem, zero_mem_stdCube n⟩
    let smallSets := Finset.univ.filter fun I : Finset (Fin n) ↦ (I.card : ℝ) ≤ ε * (n : ℝ)
    let r3 : ℝ := 3 * √(2 * δ * (n : ℝ))
    have hr3_lt : r3 < (1 / 5 : ℝ) * √(n : ℝ) := by
      dsimp [r3]
      have hnR : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
      rw [Real.sqrt_mul (by positivity)]
      calc 3 * (√(2 * δ) * √(n : ℝ)) = (3 * √(2 * δ)) * √(n : ℝ) := by ring
        _ < (1 / 5 : ℝ) * √(n : ℝ) := mul_lt_mul_of_pos_right h3_lt hnR
    let BadCube : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | infDist x (stdCube n) < (1 / 5 : ℝ) * √(n : ℝ)}
    let BadSlab : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋃ I ∈ smallSets, (cthickening r3 (cubeFaceSlab K I))ᶜ
    have hBadCube_meas : MeasurableSet BadCube :=
      (isOpen_lt (continuous_infDist_pt (stdCube n)) continuous_const).measurableSet
    have hBadSlab_meas : MeasurableSet BadSlab :=
      MeasurableSet.biUnion smallSets.countable_toSet fun I _ ↦
        isClosed_cthickening.measurableSet.compl
    -- Full-space slab Gaussian measure via `(⊤ : Submodule ℝ ...)`:
    have htop_iso : (stdGaussian (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))).real
        ((Subtype.val : (⊤ : Submodule ℝ _) → _) ⁻¹' K) = μ.real K := by
      let eTop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
        LinearIsometryEquiv.ofBounds
          { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            invFun := fun x ↦ ⟨x, trivial⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      dsimp only [μ]
      rw [← map_linearIsometryEquiv_stdGaussian eTop, measureReal_def, measureReal_def,
        Measure.map_apply eTop.continuous.measurable hK_closed.measurableSet]
      rfl
    have hBadSlab_le : μ.real BadSlab ≤ Real.exp (-δ * (n : ℝ)) := by
      have hterm : ∀ I ∈ smallSets,
          μ.real (cthickening r3 (cubeFaceSlab K I))ᶜ ≤ Real.exp (-2 * δ * (n : ℝ)) :=
        fun I hI ↦ by
          have hI_card : (I.card : ℝ) ≤ ε * (n : ℝ) := (Finset.mem_filter.mp hI).2
          have hI_half : (I.card : ℝ) / 2 ≤ δ * (n : ℝ) := by nlinarith
          have hslab_top := stdGaussian_subspace_cubeFaceSlab_ge (⊤ : Submodule ℝ _)
            hK_conv hK_sym I
          let eTop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℝ]
              EuclideanSpace ℝ (Fin n) :=
            LinearIsometryEquiv.ofBounds
              { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
                invFun := fun x ↦ ⟨x, trivial⟩, left_inv := fun _ ↦ rfl,
                right_inv := fun _ ↦ rfl }
              (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
          have hslab_meas : MeasurableSet (cubeFaceSlab K I) := by
            refine hK_closed.measurableSet.inter ?_
            have heq : {z : EuclideanSpace ℝ (Fin n) | ∀ i ∈ I, |z.ofLp i| ≤ 1} =
                ⋂ i ∈ I, {z : EuclideanSpace ℝ (Fin n) | |z.ofLp i| ≤ 1} := by ext z; simp
            rw [heq]
            exact MeasurableSet.biInter I.countable_toSet fun i _ ↦
              (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i))
                continuous_const).measurableSet
          have hslab_eq : (stdGaussian (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))).real
              ((Subtype.val : (⊤ : Submodule ℝ _) → _) ⁻¹' cubeFaceSlab K I) =
              μ.real (cubeFaceSlab K I) := by
            dsimp only [μ]
            rw [← map_linearIsometryEquiv_stdGaussian eTop, measureReal_def, measureReal_def,
              Measure.map_apply eTop.continuous.measurable hslab_meas]
            rfl
          rw [htop_iso, hslab_eq] at hslab_top
          have hKI_ge : Real.exp (-(2 * δ * (n : ℝ))) ≤ μ.real (cubeFaceSlab K I) := by
            calc Real.exp (-(2 * δ * (n : ℝ)))
                ≤ Real.exp (-δ * (n : ℝ) + -(I.card : ℝ) / 2) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = Real.exp (-δ * (n : ℝ)) * Real.exp (-(I.card : ℝ) / 2) := Real.exp_add _ _
              _ ≤ μ.real K * Real.exp (-(I.card : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_right hK_gauss (Real.exp_pos _).le
              _ ≤ μ.real (cubeFaceSlab K I) := hslab_top
          have h3 := stdGaussian_cthickening_three_sqrt_ge hslab_meas
            (mul_nonneg zero_le_two hδ_pos.le) (Nat.cast_nonneg n) hKI_ge
          rw [probReal_compl_eq_one_sub isClosed_cthickening.measurableSet,
            show -2 * δ * (n : ℝ) = -(2 * δ * (n : ℝ)) by ring]
          linarith
      calc μ.real BadSlab
          ≤ ∑ I ∈ smallSets, μ.real (cthickening r3 (cubeFaceSlab K I))ᶜ :=
            measureReal_biUnion_finset_le smallSets _
        _ ≤ ∑ _I ∈ smallSets, Real.exp (-2 * δ * (n : ℝ)) := Finset.sum_le_sum hterm
        _ = (smallSets.card : ℝ) * Real.exp (-2 * δ * (n : ℝ)) := by simp
        _ ≤ Real.exp (δ * (n : ℝ)) * Real.exp (-2 * δ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (card_filter_card_le_le_exp_rothvossDelta hε0 (hε.trans (by norm_num)))
              (by positivity)
        _ = Real.exp (-δ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hgood_sub : (BadCube ∪ BadSlab)ᶜ ⊆
        {x | ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} := by
      intro x hx
      simp only [mem_compl_iff, mem_union, not_or] at hx
      obtain ⟨hnot_cube, hnot_slab⟩ := hx
      have hdist_ge : (1 / 5 : ℝ) * √(n : ℝ) ≤ infDist x (stdCube n) :=
        le_of_not_gt hnot_cube
      by_contra hlt
      have hlt' : ((tightCubeCoords (nearestCubePoint K x)).card : ℝ) < ε * (n : ℝ) :=
        not_le.mp hlt
      let I := tightCubeCoords (nearestCubePoint K x)
      have hI_mem : I ∈ smallSets := Finset.mem_filter.mpr ⟨Finset.mem_univ I, hlt'.le⟩
      have hx_cth : x ∈ cthickening r3 (cubeFaceSlab K I) := by
        by_contra hnot
        exact hnot_slab (Set.mem_iUnion₂.mpr ⟨I, hI_mem, hnot⟩)
      have hinf_slab : infDist x (cubeFaceSlab K I) ≤ r3 := by
        rw [mem_cthickening_iff] at hx_cth
        unfold Metric.infDist
        exact ENNReal.toReal_le_of_le_ofReal (by dsimp [r3]; positivity) hx_cth
      have hproj_dist := infDist_stdCube_le_infDist_cubeFaceSlab hKC_ne hK_closed hK_conv x
      linarith [hproj_dist.1, hproj_dist.2]
    calc 1 - Real.exp (-(n : ℝ) / 800) - Real.exp (-δ * (n : ℝ))
        ≤ 1 - (μ.real BadCube + μ.real BadSlab) := by
          linarith [stdGaussian_infDist_stdCube_lt_le n, hBadSlab_le]
      _ ≤ 1 - μ.real (BadCube ∪ BadSlab) := by
          linarith [measureReal_union_le BadCube BadSlab (μ := μ)]
      _ = μ.real (BadCube ∪ BadSlab)ᶜ :=
          (probReal_compl_eq_one_sub (hBadCube_meas.union hBadSlab_meas)).symm
      _ ≤ μ.real {x | ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} :=
          measureReal_mono hgood_sub

end SubspaceProjection

end ProbabilityTheory

end
