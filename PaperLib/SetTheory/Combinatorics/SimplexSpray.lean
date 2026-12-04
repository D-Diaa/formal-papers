module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Euclidean Simplex Spray Conjecture and Dimension Descent

A *spray* in $\mathbb{R}^d$ centered at $c \in \mathbb{R}^d$ is a subset
$X \subseteq \mathbb{R}^d$ whose intersection with every sphere
$\{x \in \mathbb{R}^d \mid \|x - c\| = r\}$ is finite. J. H. Schmerl proved in ZFC that
$\mathbb{R}^2$ is covered by three sprays centered at any three non-collinear points, whereas in
dimensions $d \ge 3$ it remains open in ZFC whether $\mathbb{R}^d$ is always covered by $d + 1$
sprays centered at the vertices of any non-degenerate $d$-simplex.

This module defines the open-conjecture predicates
`PaperLib.EuclideanSpace.SimplexSprayConjectureAt` and
`PaperLib.EuclideanSpace.SimplexSprayConjecture` and proves unconditional base-case,
dimension-descent, and planar-sharpness theorems under standard Lean axioms:

1. **Simplex spray conjecture predicates (`PaperLib.EuclideanSpace`)**:
   `PaperLib.EuclideanSpace.SimplexSprayConjectureAt d` asserts that every affinely independent
   $(d + 1)$-tuple $c : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$ admits a covering
   $\bigcup_i X_i = \mathbb{R}^d$ by sprays centered at $c_i$, and
   `PaperLib.EuclideanSpace.SimplexSprayConjecture` asserts this property for all $d \ge 3$.
2. **Base cases and dimension descent under standard Lean axioms**:
   unconditional proofs at $d = 0$ and $d = 1$, isometric hyperplane-slice descent
   `PaperLib.EuclideanSpace.SimplexSprayConjectureAt.of_succ` from $d + 1$ to $d$, downward
   monotonicity `PaperLib.EuclideanSpace.SimplexSprayConjectureAt.of_le`, and recovery of $d = 2$
   and all $d \in \mathbb{N}$ from `PaperLib.EuclideanSpace.SimplexSprayConjecture`.
3. **Planar sharpness under standard Lean axioms**:
   no single spray (`PaperLib.EuclideanSpace.not_exists_single_spray_cover_fin_two`) and no finite
   family of sprays sharing one center $c \in \mathbb{R}^2$
   (`PaperLib.EuclideanSpace.not_exists_constant_spray_cover_fin_two`) can cover $\mathbb{R}^2$.

## Main definitions

- `PaperLib.EuclideanSpace.SimplexSprayConjectureAt`,
  `PaperLib.EuclideanSpace.simplexSprayConjectureAt_def`,
  `PaperLib.EuclideanSpace.simplexSprayConjectureAt_iff`.
- `PaperLib.EuclideanSpace.SimplexSprayConjecture`,
  `PaperLib.EuclideanSpace.simplexSprayConjecture_def`,
  `PaperLib.EuclideanSpace.simplexSprayConjecture_iff`.

## Main results

- `PaperLib.EuclideanSpace.simplexSprayConjectureAt_zero`,
  `PaperLib.EuclideanSpace.simplexSprayConjectureAt_one`,
  `PaperLib.EuclideanSpace.SimplexSprayConjectureAt.of_succ`,
  `PaperLib.EuclideanSpace.SimplexSprayConjectureAt.of_le`,
  `PaperLib.EuclideanSpace.SimplexSprayConjecture.simplexSprayConjectureAt_two`,
  `PaperLib.EuclideanSpace.SimplexSprayConjecture.simplexSprayConjectureAt`.
- `PaperLib.EuclideanSpace.not_exists_single_spray_cover_fin_two`,
  `PaperLib.EuclideanSpace.not_exists_constant_spray_cover_fin_two`.

## References

- P. Komjáth and V. Totik, *Problems and Theorems in Classical Set Theory*, Problem Books in
  Mathematics, Springer, New York, 2006. DOI: 10.1007/0-387-36219-3.
- J. H. Schmerl, *How many clouds cover the plane?*, Fundamenta Mathematicae 177 (2003), no. 3,
  209–211. DOI: 10.4064/fm177-3-2.
- J. H. Schmerl, *Covering the plane with sprays*, Fundamenta Mathematicae 208 (2010), no. 3.
  DOI: 10.4064/fm208-3-3.
- A. Andretta and I. Izmestiev, *How many sprays cover the space?*, Pacific Journal of Mathematics
  341 (2026), 1–32. DOI: 10.34726/8059.
-/

public section

namespace PaperLib.EuclideanSpace

/-- **Simplex Spray Conjecture in Dimension `d`**: for every affinely independent `(d + 1)`-tuple
`c : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` (the vertices of a non-degenerate `d`-simplex in
`ℝ^d`), Euclidean space `ℝ^d` can be covered by `d + 1` sets `X i` (`i : Fin (d + 1)`) such that
every sphere centered at `c i` meets `X i` in a finite set. See A. Andretta and I. Izmestiev
(2026), *Pacific J. Math.* 341, 1–32. -/
def SimplexSprayConjectureAt (d : ℕ) : Prop :=
  ∀ c : Fin (d + 1) → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ c →
    ∃ X : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)),
      (⋃ i, X i) = Set.univ ∧
      ∀ (i : Fin (d + 1)) (r : ℝ), (Metric.sphere (c i) r ∩ X i).Finite

/-- Definitional equality unfolding `PaperLib.EuclideanSpace.SimplexSprayConjectureAt`. -/
theorem simplexSprayConjectureAt_def (d : ℕ) :
    SimplexSprayConjectureAt d =
      (∀ c : Fin (d + 1) → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ c →
        ∃ X : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)),
          (⋃ i, X i) = Set.univ ∧
          ∀ (i : Fin (d + 1)) (r : ℝ), (Metric.sphere (c i) r ∩ X i).Finite) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.EuclideanSpace.SimplexSprayConjectureAt`. -/
@[grind =]
theorem simplexSprayConjectureAt_iff {d : ℕ} :
    SimplexSprayConjectureAt d ↔
      ∀ c : Fin (d + 1) → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ c →
        ∃ X : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)),
          (⋃ i, X i) = Set.univ ∧
          ∀ (i : Fin (d + 1)) (r : ℝ), (Metric.sphere (c i) r ∩ X i).Finite := by
  rfl

/-- **The Euclidean Simplex Spray Conjecture**: for every dimension `d ≥ 3` and every affinely
independent `(d + 1)`-tuple `c : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`, Euclidean space `ℝ^d` is
covered by `d + 1` sprays centered at `c 0, …, c d` (whereas `d = 2` holds in ZFC by J. H. Schmerl
(2010), *Fund. Math.* 208; see A. Andretta and I. Izmestiev (2026), *Pacific J. Math.* 341,
1–32). -/
def SimplexSprayConjecture : Prop :=
  ∀ d : ℕ, 3 ≤ d → SimplexSprayConjectureAt d

/-- Definitional equality unfolding `PaperLib.EuclideanSpace.SimplexSprayConjecture`. -/
theorem simplexSprayConjecture_def :
    SimplexSprayConjecture = (∀ d : ℕ, 3 ≤ d → SimplexSprayConjectureAt d) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.EuclideanSpace.SimplexSprayConjecture`. -/
@[grind =]
theorem simplexSprayConjecture_iff :
    SimplexSprayConjecture ↔ ∀ d : ℕ, 3 ≤ d → SimplexSprayConjectureAt d := by
  rfl

/-- **Zero-Dimensional Base Case (`d = 0`)**: `EuclideanSpace ℝ (Fin 0)` is a subsingleton, so a
single spray covers the space with finite sphere intersections. -/
theorem simplexSprayConjectureAt_zero : SimplexSprayConjectureAt 0 := fun _ _ ↦
  ⟨fun _ ↦ Set.univ, Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.mpr ⟨0, trivial⟩,
    fun _ _ ↦ Set.toFinite _⟩

/-- **One-Dimensional Base Case (`d = 1`)**: every sphere in `EuclideanSpace ℝ (Fin 1)` has at
most two points, so setting `X 0 = Set.univ` and `X 1 = ∅` covers `ℝ^1` by sprays centered at
`c 0` and `c 1`. -/
theorem simplexSprayConjectureAt_one : SimplexSprayConjectureAt 1 := by
  intro c _
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
    fun x y hxy ↦ by ext k; fin_cases k; exact hxy
  refine ⟨![Set.univ, ∅], Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.mpr ⟨0, by simp⟩,
    fun i r ↦ ?_⟩
  refine ((({(c i).ofLp 0 + r, (c i).ofLp 0 - r} : Set ℝ).toFinite).preimage hinj.injOn).subset
    fun x hx ↦ ?_
  have hsq : (x.ofLp 0 - (c i).ofLp 0) ^ 2 = r ^ 2 := by
    have h1 := EuclideanSpace.dist_sq_eq x (c i)
    rw [hx.1, Fin.sum_univ_one, Real.dist_eq, sq_abs] at h1
    exact h1.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exact Or.inl (by linarith)
  · exact Or.inr (Set.mem_singleton_iff.mpr (by linarith))

private noncomputable def snocVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp t)

private lemma dist_sq_snocVec {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    dist (snocVec x s) (snocVec y t) ^ 2 = dist x y ^ 2 + (s - t) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by simp [snocVec])
    (by simp [snocVec, Real.dist_eq, sq_abs])

private lemma injective_snocVec_zero {d : ℕ} :
    Function.Injective (fun x : EuclideanSpace ℝ (Fin d) ↦ snocVec x 0) :=
  fun x y hxy ↦ by ext k; simpa [snocVec] using congrFun (congrArg WithLp.ofLp hxy) k.castSucc

/-- **Dimension Descent (`d + 1 → d`)**: if `SimplexSprayConjectureAt (d + 1)` holds, then
`SimplexSprayConjectureAt d` holds. Given an affinely independent `(d + 1)`-tuple `c` in `ℝ^d`,
embedding `c 0, …, c (d - 1)` into `ℝ^d × {0} ⊆ ℝ^{d + 1}` and splitting `c d` into `(c d, -1)`
and `(c d, 1)` produces an affinely independent `(d + 2)`-tuple in `ℝ^{d + 1}` whose spray cover
pulls back to `ℝ^d`. -/
theorem SimplexSprayConjectureAt.of_succ {d : ℕ} (h : SimplexSprayConjectureAt (d + 1)) :
    SimplexSprayConjectureAt d := by
  intro c hc
  let ι : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun x ↦ snocVec x 0
  let c' : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) :=
    Fin.lastCases (snocVec (c (Fin.last d)) 1)
      (Fin.lastCases (snocVec (c (Fin.last d)) (-1)) (fun k : Fin d ↦ snocVec (c k.castSucc) 0))
  have hc' : AffineIndependent ℝ c' := by
    rw [affineIndependent_iff]
    intro s w hw_sum hw_vsub j hj
    let u : Fin (d + 2) → ℝ := fun m ↦ if m ∈ s then w m else 0
    have hu_sum : ∑ m : Fin (d + 2), u m = 0 := by
      simpa [u, Finset.sum_ite_mem, Finset.univ_inter] using hw_sum
    have hu_vec : ∑ m : Fin (d + 2), u m • c' m = 0 := by
      simpa [u, ite_smul, Finset.sum_ite_mem, Finset.univ_inter] using hw_vsub
    have hlast_coord : u (Fin.last d).castSucc = u (Fin.last (d + 1)) := by
      have hcoord := congrFun (congrArg WithLp.ofLp hu_vec) (Fin.last d)
      simp only [Pi.zero_apply, WithLp.ofLp_zero, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hcoord
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hcoord
      simp only [c', snocVec, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_last, mul_zero,
        Finset.sum_const_zero, zero_add, mul_neg, mul_one] at hcoord
      linarith
    let v : Fin (d + 1) → ℝ :=
      Fin.lastCases (u (Fin.last d).castSucc + u (Fin.last (d + 1)))
        (fun k : Fin d ↦ u k.castSucc.castSucc)
    have hv_sum : ∑ i : Fin (d + 1), v i = 0 := by
      rw [Fin.sum_univ_castSucc]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hu_sum
      simp only [v, Fin.lastCases_last, Fin.lastCases_castSucc]; linarith
    have hv_vec : ∑ i : Fin (d + 1), v i • c i = 0 := by
      ext m
      have hcoord := congrFun (congrArg WithLp.ofLp hu_vec) m.castSucc
      simp only [Pi.zero_apply, WithLp.ofLp_zero, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hcoord ⊢
      rw [Fin.sum_univ_castSucc]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hcoord
      simp only [c', v, snocVec, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.snoc_castSucc] at hcoord ⊢
      linarith
    have hv_zero : ∀ i : Fin (d + 1), v i = 0 := fun i ↦
      affineIndependent_iff.mp hc Finset.univ v hv_sum hv_vec i (Finset.mem_univ i)
    have hu_zero : u j = 0 := by
      refine Fin.lastCases ?_ (fun i ↦ Fin.lastCases ?_ (fun k ↦ ?_) i) j
      · have h0 := hv_zero (Fin.last d); simp only [v, Fin.lastCases_last] at h0; linarith
      · have h0 := hv_zero (Fin.last d); simp only [v, Fin.lastCases_last] at h0; linarith
      · simpa [v] using hv_zero k.castSucc
    simpa [u, hj] using hu_zero
  obtain ⟨Y, hY_cov, hY_fin⟩ := h c' hc'
  let X : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)) :=
    Fin.lastCases (ι ⁻¹' (Y (Fin.last d).castSucc ∪ Y (Fin.last (d + 1))))
      (fun k : Fin d ↦ ι ⁻¹' Y k.castSucc.castSucc)
  refine ⟨X, Set.eq_univ_of_forall fun x ↦ ?_, fun i r ↦ ?_⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hY_cov ▸ Set.mem_univ (ι x))
    refine Fin.lastCases ?_ (fun m ↦ Fin.lastCases ?_ (fun k ↦ ?_) m) j hj
    · exact fun hlast ↦ Set.mem_iUnion.mpr ⟨Fin.last d, by simp [X, hlast]⟩
    · exact fun hpen ↦ Set.mem_iUnion.mpr ⟨Fin.last d, by simp [X, hpen]⟩
    · exact fun hk ↦ Set.mem_iUnion.mpr ⟨k.castSucc, by simp [X, hk]⟩
  · refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · let R : ℝ := √(r ^ 2 + 1)
      have hfinR : ((Metric.sphere (c' (Fin.last d).castSucc) R ∩ Y (Fin.last d).castSucc) ∪
          (Metric.sphere (c' (Fin.last (d + 1))) R ∩ Y (Fin.last (d + 1)))).Finite :=
        (hY_fin (Fin.last d).castSucc R).union (hY_fin (Fin.last (d + 1)) R)
      refine (hfinR.preimage injective_snocVec_zero.injOn).subset fun x hx ↦ ?_
      have hx_dist : dist x (c (Fin.last d)) = r := hx.1
      have hneg : dist (ι x) (c' (Fin.last d).castSucc) = R := by
        rw [← Real.sqrt_sq dist_nonneg]
        exact congrArg Real.sqrt
          (by simpa [ι, c', hx_dist] using dist_sq_snocVec x (c (Fin.last d)) 0 (-1))
      have hpos : dist (ι x) (c' (Fin.last (d + 1))) = R := by
        rw [← Real.sqrt_sq dist_nonneg]
        exact congrArg Real.sqrt
          (by simpa [ι, c', hx_dist] using dist_sq_snocVec x (c (Fin.last d)) 0 1)
      rcases (by simpa [X] using hx.2 : ι x ∈ Y (Fin.last d).castSucc ∪ Y (Fin.last (d + 1))) with
        hY1 | hY2
      · exact Or.inl ⟨hneg, hY1⟩
      · exact Or.inr ⟨hpos, hY2⟩
    · refine ((hY_fin k.castSucc.castSucc r).preimage injective_snocVec_zero.injOn).subset
        fun x hx ↦ ⟨?_, by simpa [X] using hx.2⟩
      have hsq : dist (ι x) (c' k.castSucc.castSucc) ^ 2 = dist x (c k.castSucc) ^ 2 := by
        simpa [ι, c'] using dist_sq_snocVec x (c k.castSucc) 0 0
      have heq : dist (ι x) (c' k.castSucc.castSucc) = dist x (c k.castSucc) := by
        nlinarith [dist_nonneg (x := ι x) (y := c' k.castSucc.castSucc),
          dist_nonneg (x := x) (y := c k.castSucc)]
      exact heq.trans hx.1

/-- Downward monotonicity of `PaperLib.EuclideanSpace.SimplexSprayConjectureAt` in the dimension
`d ≤ d'`. -/
theorem SimplexSprayConjectureAt.of_le {d d' : ℕ} (hle : d ≤ d')
    (h : SimplexSprayConjectureAt d') : SimplexSprayConjectureAt d := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- `PaperLib.EuclideanSpace.SimplexSprayConjecture` implies the planar `d = 2` three-spray
property via dimension descent from `d = 3`. -/
theorem SimplexSprayConjecture.simplexSprayConjectureAt_two (h : SimplexSprayConjecture) :
    SimplexSprayConjectureAt 2 :=
  (h 3 le_rfl).of_succ

/-- `PaperLib.EuclideanSpace.SimplexSprayConjecture` implies
`PaperLib.EuclideanSpace.SimplexSprayConjectureAt d` for every dimension `d : ℕ`. -/
theorem SimplexSprayConjecture.simplexSprayConjectureAt (h : SimplexSprayConjecture) (d : ℕ) :
    SimplexSprayConjectureAt d := by
  by_cases hd : 3 ≤ d
  · exact h d hd
  · exact (h 3 le_rfl).of_le (by omega)

private lemma infinite_unit_sphere_fin_two (c : EuclideanSpace ℝ (Fin 2)) :
    (Metric.sphere c 1).Infinite := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ c + WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hf_inj : Set.InjOn f (Set.Icc 0 1) := fun θ₁ hθ₁ θ₂ hθ₂ hfeq ↦ by
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      simpa [f] using congrFun (congrArg WithLp.ofLp hfeq) 0
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc 0 Real.pi :=
      Set.Icc_subset_Icc_right (by linarith [Real.two_le_pi])
    exact Real.strictAntiOn_cos.injOn (hsub hθ₁) (hsub hθ₂) hcos
  refine ((Set.Icc_infinite zero_lt_one).image hf_inj).mono ?_
  rintro _ ⟨θ, -, rfl⟩
  rw [Metric.mem_sphere]
  have hsq : dist (f θ) c ^ 2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [f, WithLp.ofLp_add, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq, add_sub_cancel_left, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [dist_nonneg (x := f θ) (y := c)]

/-- **Single-Spray Impossibility in `ℝ^2`**: for any center `c : EuclideanSpace ℝ (Fin 2)`, no
single spray centered at `c` covers `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_single_spray_cover_fin_two (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ X : Set (EuclideanSpace ℝ (Fin 2)),
      X = Set.univ ∧ ∀ r : ℝ, (Metric.sphere c r ∩ X).Finite := by
  rintro ⟨X, rfl, hfin⟩
  exact infinite_unit_sphere_fin_two c (by simpa using hfin 1)

/-- **Sharpness of Affine Independence in `ℝ^2`**: for any integer `m : ℕ` and any center
`c : EuclideanSpace ℝ (Fin 2)`, no `m`-tuple of sprays all centered at `c` can cover
`EuclideanSpace ℝ (Fin 2)`. In particular, at `m = 3`, three collapsed centers `(c, c, c)` failing
`AffineIndependent ℝ` admit no three-spray cover of `ℝ^2`. -/
theorem not_exists_constant_spray_cover_fin_two {m : ℕ} (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ X : Fin m → Set (EuclideanSpace ℝ (Fin 2)),
      (⋃ i, X i) = Set.univ ∧ ∀ (i : Fin m) (r : ℝ), (Metric.sphere c r ∩ X i).Finite := by
  rintro ⟨X, hcov, hfin⟩
  have hunion : Metric.sphere c 1 = ⋃ i : Fin m, (Metric.sphere c 1 ∩ X i) := by
    rw [← Set.inter_iUnion, hcov, Set.inter_univ]
  exact infinite_unit_sphere_fin_two c (hunion ▸ Set.finite_iUnion fun i ↦ hfin i 1)

end PaperLib.EuclideanSpace
