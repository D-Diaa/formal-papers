module

public import PaperLib.Geometry.Euclidean.HausdorffOpening
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Subgraphs of Vanishing Global Mean and Sublinear Growth Geometry

Euclidean and measure-theoretic geometry for subgraphs
$U = \{(x', x_N) \in \mathbb{R}^{N-1} \times \mathbb{R} \mid x_N \le \gamma(x')\}$
of functions $\gamma \colon \mathbb{R}^{N-1} \to \mathbb{R}$ with vanishing global mean or
nonpositive asymptotic linear growth, supporting asymptotic one-dimensional symmetry theorems
(Ducrot--Giletti--Matano / Hamel--Rossi) in arbitrary dimension $N \ge 2$:

1. **Product decomposition of `EuclideanSpace ℝ (Fin N)` (`2 ≤ N`)**: `eLast`, `dropLast`,
   `lastCoord`, `appendLast`, the isometric splitting `splitLastEquiv` (via `WithLp 2`), and the
   subgraph set `subgraph γ` with measurability for measurable `γ`.
2. **Local essential boundedness and vanishing global mean**: $L^\infty_{\mathrm{loc}}$ via
   `LocallyEssBounded` (with essential lower bounds on balls) and `IsVanishingGlobalMean`
   characterizing $(\gamma(x') - \gamma(y')) / \|x' - y'\| \to 0$ as $\|x' - y'\| \to \infty$.
3. **Global mean slope-offset bound**: `vgm_quotient_bddAbove` and
   `abs_lastCoord_sub_le_of_mem_frontier_subgraph` showing
   $|x_N - \gamma(x')| \le M$ on $\partial(\mathrm{subgraph}\,\gamma)$.
4. **Geometric hypotheses of Corollary `cor:DGVGM`**: finite extended Hausdorff distance to every
   `posDistInterior (subgraph γ) δ`, vanishing horizontal projection ratio
   `‖dropLast x - dropLast ξ‖ / R → 0`, asymptotic normal convergence
   `(‖xₙ - ξₙ‖⁻¹ • (xₙ - ξₙ)) → eLast N`, and `HasAsympNonposOpening (subgraph γ)`.
5. **Sublinear growth geometry for directional symmetry**: conical truncation containment
   (`U \ {x | ‖dropLast x‖ < L} ⊆ {x | lastCoord x ≤ α * ‖dropLast x‖}`) and asymptotic
   distance ratio `dist(xₙ, U) / lastCoord (xₙ) → 1` along diverging sequences in direction
   `eLast N`.
6. **Non-vacuity and sharpness witnesses**: `sqrtOneAddNorm` on `EuclideanSpace ℝ (Fin 1)`
   (unbounded yet vanishing global mean, giving `HasAsympNonposOpening` for its subgraph in
   `EuclideanSpace ℝ (Fin 2)`), contrasted with `fun x' ↦ ‖x'‖` which fails
   `IsVanishingGlobalMean` and yields `planarVCone` failing `HasAsympNonposOpening`.

## Main declarations
- `eLast`, `dropLast`, `lastCoord`, `appendLast`, `splitLastEquiv`, `subgraph`,
  `measurableSet_subgraph`.
- `LocallyEssBounded`, `locallyEssBounded_of_locallyBounded`, `exists_ae_lower_bound_on_ball`.
- `IsVanishingGlobalMean`, `isVanishingGlobalMean_iff_tendsto`, `IsVanishingGlobalMean.of_bounded`.
- `vgm_quotient_bddAbove`, `abs_lastCoord_sub_le_of_mem_frontier_subgraph`.
- `hausdorffEDist_subgraph_posDistInterior_lt_top`, `tendsto_dropLast_proj_div_dist_subgraph`,
  `tendsto_proj_unit_vec_eq_eLast_subgraph`, `hasAsympNonposOpening_subgraph`.
- `subset_conical_of_subset_subgraph_of_asymptotic_nonpos`,
  `tendsto_infDist_div_lastCoord_of_subset_subgraph`.
- `sqrtOneAddNorm`, `isVanishingGlobalMean_sqrtOneAddNorm`,
  `hasAsympNonposOpening_subgraph_sqrtOneAddNorm`, `not_isVanishingGlobalMean_norm`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace EuclideanGeometry

/-! ### Product decomposition and subgraphs in `EuclideanSpace ℝ (Fin N)` -/

section ProductSubgraph

/-- The last standard basis vector `e_N = (0, …, 0, 1)` in `EuclideanSpace ℝ (Fin N)` for `N > 0`
(defaulting to `0` at `N = 0`). -/
noncomputable def eLast (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  if hN : 0 < N then EuclideanSpace.single ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ 1 else 0

/-- Definitional unfolding of `EuclideanGeometry.eLast`. -/
theorem eLast_def (N : ℕ) :
    eLast N = if hN : 0 < N then
      EuclideanSpace.single ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ 1 else 0 := rfl

/-- For `N > 0`, `eLast N` equals `EuclideanSpace.single ⟨N - 1, _⟩ 1`. -/
theorem eLast_of_pos {N : ℕ} (hN : 0 < N) :
    eLast N = EuclideanSpace.single ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ 1 := by
  simp [eLast_def, hN]

/-- For `N > 0`, `eLast N` is a unit vector: `‖eLast N‖ = 1`. -/
@[simp]
theorem norm_eLast {N : ℕ} (hN : 0 < N) : ‖eLast N‖ = 1 := by
  rw [eLast_of_pos hN, PiLp.norm_single, norm_one]

/-- Coordinate evaluation of `eLast N` for `N > 0`. -/
@[simp]
theorem eLast_apply {N : ℕ} (hN : 0 < N) (i : Fin N) :
    eLast N i = if i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ then 1 else 0 := by
  rw [eLast_of_pos hN, PiLp.single_apply, eq_comm]

/-- The last coordinate $x_N$ of `x : EuclideanSpace ℝ (Fin N)` (returning `0` at `N = 0`). -/
def lastCoord {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if hN : 0 < N then x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0

/-- Definitional unfolding of `EuclideanGeometry.lastCoord`. -/
theorem lastCoord_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord x = if hN : 0 < N then x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0 := rfl

/-- For `N > 0`, `lastCoord x` is `x ⟨N - 1, _⟩`. -/
theorem lastCoord_of_pos {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord x = x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  simp [lastCoord_def, hN]

/-- For `N > 0`, `lastCoord x` equals the inner product `⟪x, eLast N⟫_ℝ`. -/
@[simp]
theorem inner_eLast {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, eLast N⟫_ℝ = lastCoord x := by
  rw [eLast_of_pos hN, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    lastCoord_of_pos hN]

/-- The first `N - 1` coordinates $x' \in \mathbb{R}^{N-1}$ of `x : EuclideanSpace ℝ (Fin N)`. -/
def dropLast {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin (N - 1)) :=
  WithLp.toLp 2 fun i : Fin (N - 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le N 1)⟩

/-- Definitional unfolding of `EuclideanGeometry.dropLast`. -/
theorem dropLast_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    dropLast x =
      WithLp.toLp 2 fun i : Fin (N - 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le N 1)⟩ := rfl

/-- Coordinate evaluation of `dropLast x`. -/
@[simp, grind =]
theorem dropLast_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin (N - 1)) :
    dropLast x i = x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le N 1)⟩ := rfl

/-- Coordinate `dropLast (eLast N)` vanishes for every `N`. -/
@[simp]
theorem dropLast_eLast {N : ℕ} : dropLast (eLast N) = 0 := by
  ext i
  by_cases hN : 0 < N
  · have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le N 1)⟩ : Fin N) ≠
        ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp at this
      omega
    simp [dropLast_apply, eLast_apply hN, hne]
  · have : N = 0 := Nat.eq_zero_of_not_pos hN
    subst this
    exact Fin.elim0 i

/-- `lastCoord (eLast N) = 1` when `0 < N`. -/
@[simp]
theorem lastCoord_eLast {N : ℕ} (hN : 0 < N) : lastCoord (eLast N) = 1 := by
  simp [lastCoord_of_pos hN, eLast_apply hN]

/-- Assemble a point `(x', t)` in `EuclideanSpace ℝ (Fin N)`. -/
def appendLast {N : ℕ} (x' : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    if hi : i.1 < N - 1 then x' ⟨i.1, hi⟩ else t

/-- Definitional unfolding of `EuclideanGeometry.appendLast`. -/
theorem appendLast_def {N : ℕ} (x' : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    appendLast x' t =
      WithLp.toLp 2 fun i : Fin N ↦ if hi : i.1 < N - 1 then x' ⟨i.1, hi⟩ else t := rfl

/-- Dropping the last coordinate of `appendLast x' t` recovers `x'`. -/
@[simp, grind =]
theorem dropLast_appendLast {N : ℕ} (x' : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    dropLast (appendLast x' t) = x' := by
  ext i
  simp [dropLast, appendLast]

/-- The last coordinate of `appendLast x' t` is `t` when `0 < N`. -/
@[simp, grind =]
theorem lastCoord_appendLast {N : ℕ} (hN : 0 < N)
    (x' : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    lastCoord (appendLast x' t) = t := by
  simp [lastCoord_of_pos hN, appendLast]

/-- For `0 < N`, every `x : EuclideanSpace ℝ (Fin N)` reconstructs as
`appendLast (dropLast x) (lastCoord x)`. -/
@[simp]
theorem appendLast_dropLast_lastCoord {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    appendLast (dropLast x) (lastCoord x) = x := by
  ext i
  dsimp [appendLast]
  split_ifs with hi
  · rfl
  · have hi_val : i.1 = N - 1 := by
      have hi_lt : i.1 < N := i.2
      have hge : N - 1 ≤ i.1 := not_lt.mp hi
      omega
    have hi_eq : i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := Fin.ext hi_val
    rw [hi_eq, lastCoord_of_pos hN]

/-- `dropLast` as a continuous linear map. -/
def dropLastCLM (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N - 1)) where
  toFun := dropLast
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  cont := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (N - 1) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    exact (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) _).comp continuous_id

@[simp]
theorem dropLastCLM_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    dropLastCLM N x = dropLast x := rfl

/-- `lastCoord` as a continuous linear map. -/
def lastCoordCLM (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ where
  toFun := lastCoord
  map_add' x y := by
    by_cases hN : 0 < N <;> simp [lastCoord, hN]
  map_smul' c x := by
    by_cases hN : 0 < N <;> simp [lastCoord, hN]
  cont := by
    by_cases hN : 0 < N
    · have hfn : (lastCoord : EuclideanSpace ℝ (Fin N) → ℝ) =
          fun x ↦ x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
        ext x; exact lastCoord_of_pos hN x
      rw [hfn]
      exact (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) _).comp continuous_id
    · have hfn : (lastCoord : EuclideanSpace ℝ (Fin N) → ℝ) = fun _ ↦ 0 := by
        ext x; simp [lastCoord_def, hN]
      rw [hfn]
      exact continuous_const

@[simp]
theorem lastCoordCLM_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    lastCoordCLM N x = lastCoord x := rfl

/-- Linearity of `dropLast` under addition. -/
@[simp]
theorem dropLast_add {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    dropLast (x + y) = dropLast x + dropLast y :=
  (dropLastCLM N).map_add x y

/-- Linearity of `dropLast` under subtraction. -/
@[simp]
theorem dropLast_sub {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    dropLast (x - y) = dropLast x - dropLast y :=
  (dropLastCLM N).map_sub x y

/-- Linearity of `dropLast` under scalar multiplication. -/
@[simp]
theorem dropLast_smul {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dropLast (c • x) = c • dropLast x :=
  (dropLastCLM N).map_smul c x

/-- `dropLast` maps zero to zero. -/
@[simp]
theorem dropLast_zero {N : ℕ} : dropLast (0 : EuclideanSpace ℝ (Fin N)) = 0 :=
  (dropLastCLM N).map_zero

/-- Linearity of `lastCoord` under addition. -/
@[simp]
theorem lastCoord_add {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    lastCoord (x + y) = lastCoord x + lastCoord y :=
  (lastCoordCLM N).map_add x y

/-- Linearity of `lastCoord` under subtraction. -/
@[simp]
theorem lastCoord_sub {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    lastCoord (x - y) = lastCoord x - lastCoord y :=
  (lastCoordCLM N).map_sub x y

/-- Linearity of `lastCoord` under scalar multiplication. -/
@[simp]
theorem lastCoord_smul {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord (c • x) = c * lastCoord x :=
  (lastCoordCLM N).map_smul c x

/-- `lastCoord` maps zero to zero. -/
@[simp]
theorem lastCoord_zero {N : ℕ} : lastCoord (0 : EuclideanSpace ℝ (Fin N)) = 0 :=
  (lastCoordCLM N).map_zero

@[simp]
theorem appendLast_add {N : ℕ} (x' y' : EuclideanSpace ℝ (Fin (N - 1))) (a b : ℝ) :
    appendLast (x' + y') (a + b) = appendLast x' a + appendLast y' b := by
  ext i
  dsimp [appendLast]
  split_ifs <;> simp

@[simp]
theorem appendLast_sub {N : ℕ} (x' y' : EuclideanSpace ℝ (Fin (N - 1))) (a b : ℝ) :
    appendLast (x' - y') (a - b) = appendLast x' a - appendLast y' b := by
  ext i
  dsimp [appendLast]
  split_ifs <;> simp

/-- For `N > 0`, `‖x‖^2 = ‖dropLast x‖^2 + (lastCoord x)^2`. -/
theorem norm_sq_eq_norm_dropLast_sq_add_lastCoord_sq {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖x‖ ^ 2 = ‖dropLast x‖ ^ 2 + (lastCoord x) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simp only [Nat.succ_sub_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc,
    dropLast_apply, lastCoord_of_pos hN, Fin.last]
  rfl

/-- For `N > 0`, `‖dropLast x‖ ≤ ‖x‖`. -/
theorem norm_dropLast_le {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖dropLast x‖ ≤ ‖x‖ := by
  have hsq := norm_sq_eq_norm_dropLast_sq_add_lastCoord_sq hN x
  nlinarith only [hsq, norm_nonneg x, norm_nonneg (dropLast x), sq_nonneg (lastCoord x)]

/-- For `N > 0`, `|lastCoord x| ≤ ‖x‖`. -/
theorem abs_lastCoord_le {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    |lastCoord x| ≤ ‖x‖ := by
  have hsq := norm_sq_eq_norm_dropLast_sq_add_lastCoord_sq hN x
  have h2 : (lastCoord x) ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖dropLast x‖]
  nlinarith only [h2, abs_nonneg (lastCoord x), norm_nonneg x, sq_abs (lastCoord x)]

/-- For `N > 0`, the isometric linear equivalence
`EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × ℝ)`. -/
def splitLastEquiv (N : ℕ) (hN : 0 < N) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × ℝ) where
  toFun x := WithLp.toLp 2 (dropLast x, lastCoord x)
  invFun p := appendLast (WithLp.ofLp p).1 (WithLp.ofLp p).2
  left_inv x := appendLast_dropLast_lastCoord hN x
  right_inv p := by
    apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin (N - 1)) × ℝ)).injective
    ext
    · simp
    · change lastCoord (appendLast (WithLp.ofLp p).1 (WithLp.ofLp p).2) = (WithLp.ofLp p).2
      rw [lastCoord_appendLast hN]
  map_add' x y := by
    apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin (N - 1)) × ℝ)).injective
    ext <;> simp
  map_smul' c x := by
    apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin (N - 1)) × ℝ)).injective
    ext <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (dropLast x, lastCoord x)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (dropLast x, lastCoord x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
        sq_abs, norm_sq_eq_norm_dropLast_sq_add_lastCoord_sq hN x]
    nlinarith only [hsq, norm_nonneg x,
      norm_nonneg (WithLp.toLp 2 (dropLast x, lastCoord x))]

@[simp]
theorem splitLastEquiv_apply {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    splitLastEquiv N hN x = WithLp.toLp 2 (dropLast x, lastCoord x) := rfl

@[simp]
theorem splitLastEquiv_symm_apply {N : ℕ} (hN : 0 < N)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × ℝ)) :
    (splitLastEquiv N hN).symm p = appendLast (WithLp.ofLp p).1 (WithLp.ofLp p).2 := rfl

/-- Inner product decomposition in `EuclideanSpace ℝ (Fin N)` for `N > 0`. -/
theorem inner_eq_inner_dropLast_add_lastCoord_mul {N : ℕ} (hN : 0 < N)
    (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪x, y⟫_ℝ = ⟪dropLast x, dropLast y⟫_ℝ + lastCoord x * lastCoord y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simp only [Nat.succ_sub_one, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_castSucc, dropLast_apply, lastCoord_of_pos hN, Fin.last]
  rw [mul_comm (y ⟨m, _⟩) (x ⟨m, _⟩)]
  rfl

/-- Distance formula for `appendLast` in `EuclideanSpace ℝ (Fin N)` when `0 < N`. -/
theorem norm_appendLast_sub_sq {N : ℕ} (hN : 0 < N)
    (x' y' : EuclideanSpace ℝ (Fin (N - 1))) (a b : ℝ) :
    ‖appendLast x' a - appendLast y' b‖ ^ 2 = ‖x' - y'‖ ^ 2 + (a - b) ^ 2 := by
  rw [← appendLast_sub, norm_sq_eq_norm_dropLast_sq_add_lastCoord_sq hN,
    dropLast_appendLast, lastCoord_appendLast hN]

/-- The subgraph $\{(x', x_N) \in \mathbb{R}^{N-1} \times \mathbb{R} \mid x_N \le \gamma(x')\}$
associated with $\gamma \colon \mathbb{R}^{N-1} \to \mathbb{R}$ in `EuclideanSpace ℝ (Fin N)`. -/
def subgraph {N : ℕ} (γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | lastCoord x ≤ γ (dropLast x)}

/-- Definitional unfolding of `EuclideanGeometry.subgraph`. -/
theorem subgraph_def {N : ℕ} (γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) :
    subgraph γ = {x : EuclideanSpace ℝ (Fin N) | lastCoord x ≤ γ (dropLast x)} := rfl

/-- Membership characterization of `EuclideanGeometry.subgraph`. -/
@[simp, grind =]
theorem mem_subgraph_iff {N : ℕ} {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ subgraph γ ↔ lastCoord x ≤ γ (dropLast x) := Iff.rfl

/-- Membership of `appendLast x' t` in `subgraph γ`. -/
theorem appendLast_mem_subgraph_iff {N : ℕ} (hN : 0 < N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} {x' : EuclideanSpace ℝ (Fin (N - 1))} {t : ℝ} :
    appendLast x' t ∈ subgraph γ ↔ t ≤ γ x' := by
  rw [mem_subgraph_iff, lastCoord_appendLast hN, dropLast_appendLast]

/-- Every subgraph of a measurable function `γ` is Borel measurable. -/
theorem measurableSet_subgraph {N : ℕ} {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hγ : Measurable γ) : MeasurableSet (subgraph γ) := by
  rw [subgraph_def]
  exact measurableSet_le (lastCoordCLM N).continuous.measurable
    (hγ.comp (dropLastCLM N).continuous.measurable)

/-- Every subgraph of a continuous function `γ` is closed. -/
theorem isClosed_subgraph_of_continuous {N : ℕ} {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hγ : Continuous γ) : IsClosed (subgraph γ) := by
  rw [subgraph_def]
  exact isClosed_le (lastCoordCLM N).continuous (hγ.comp (dropLastCLM N).continuous)

/-- For `0 < N`, `subgraph γ` is nonempty and nontrivial (`(subgraph γ).Nontrivial`). -/
theorem nontrivial_subgraph {N : ℕ} (hN : 0 < N) (γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) :
    (subgraph γ).Nontrivial := by
  refine ⟨appendLast 0 (γ 0), (appendLast_mem_subgraph_iff hN).mpr le_rfl,
    appendLast 0 (γ 0 - 1), (appendLast_mem_subgraph_iff hN).mpr (by linarith), ?_⟩
  intro heq
  have hcoord := congrArg lastCoord heq
  simp only [lastCoord_appendLast hN] at hcoord
  linarith

end ProductSubgraph

/-! ### Local essential boundedness and vanishing global mean -/

section LocallyEssBoundedAndVGM

section LocallyEssBounded

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A function `γ : E → ℝ` is locally essentially bounded (`L^∞_loc`) with respect to a measure
`μ` (defaulting to `volume`) if it is `AEStronglyMeasurable` and essentially bounded on every
compact subset `K ⊆ E`. -/
def LocallyEssBounded (γ : E → ℝ) (μ : Measure E := by volume_tac) : Prop :=
  MeasureTheory.AEStronglyMeasurable γ μ ∧
    ∀ K : Set E, IsCompact K → ∃ M : ℝ, ∀ᵐ x ∂(μ.restrict K), |γ x| ≤ M

/-- Definitional unfolding of `EuclideanGeometry.LocallyEssBounded`. -/
theorem locallyEssBounded_def (γ : E → ℝ) (μ : Measure E) :
    LocallyEssBounded γ μ =
      (MeasureTheory.AEStronglyMeasurable γ μ ∧
        ∀ K : Set E, IsCompact K → ∃ M : ℝ, ∀ᵐ x ∂(μ.restrict K), |γ x| ≤ M) := rfl

/-- Equivalence characterization of `EuclideanGeometry.LocallyEssBounded`. -/
@[simp, grind =]
theorem locallyEssBounded_iff (γ : E → ℝ) (μ : Measure E) :
    LocallyEssBounded γ μ ↔
      MeasureTheory.AEStronglyMeasurable γ μ ∧
        ∀ K : Set E, IsCompact K → ∃ M : ℝ, ∀ᵐ x ∂(μ.restrict K), |γ x| ≤ M := Iff.rfl

/-- An `AEStronglyMeasurable` function that is pointwise bounded on every compact set is
locally essentially bounded. -/
theorem locallyEssBounded_of_locallyBounded [BorelSpace E] {γ : E → ℝ} {μ : Measure E}
    (hmeas : MeasureTheory.AEStronglyMeasurable γ μ)
    (hbd : ∀ K : Set E, IsCompact K → ∃ M : ℝ, ∀ x ∈ K, |γ x| ≤ M) :
    LocallyEssBounded γ μ := by
  refine ⟨hmeas, fun K hK ↦ ?_⟩
  obtain ⟨M, hM⟩ := hbd K hK
  refine ⟨M, ?_⟩
  rw [ae_restrict_iff' hK.measurableSet]
  exact Filter.Eventually.of_forall hM

/-- A continuous function on a normed space is locally essentially bounded for any measure. -/
theorem locallyEssBounded_of_continuous [BorelSpace E] {γ : E → ℝ} {μ : Measure E}
    (hγ : Continuous γ) :
    LocallyEssBounded γ μ := by
  refine locallyEssBounded_of_locallyBounded hγ.aestronglyMeasurable fun K hK ↦ ?_
  by_cases hKne : K.Nonempty
  · obtain ⟨M, hM⟩ := (hK.image hγ.abs).bddAbove
    exact ⟨M, fun x hx ↦ hM ⟨x, hx, rfl⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, fun x hx ↦ False.elim (by rw [hKne] at hx; exact hx)⟩

/-- On a proper normed space, a locally essentially bounded function `γ` admits an `a.e.` lower
bound `-M ≤ γ x` on every open ball `Metric.ball x₀ δ`. -/
theorem exists_ae_lower_bound_on_ball [ProperSpace E] {γ : E → ℝ} {μ : Measure E}
    (hγ : LocallyEssBounded γ μ) (x₀ : E) (δ : ℝ) :
    ∃ M : ℝ, ∀ᵐ x ∂(μ.restrict (Metric.ball x₀ δ)), -M ≤ γ x := by
  obtain ⟨M, hM⟩ := hγ.2 (Metric.closedBall x₀ δ) (isCompact_closedBall x₀ δ)
  refine ⟨M, ?_⟩
  have hsub := ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall hM
  filter_upwards [hsub] with x hx
  exact (abs_le.mp hx).1

end LocallyEssBounded

section VGM

variable {E : Type*} [NormedAddCommGroup E]

/-- Vanishing global mean (`\eqref{VGM}`):
$\frac{|\gamma(x) - \gamma(y)|}{\|x - y\|} \to 0$ as $\|x - y\| \to +\infty$, formalized as
$\forall \varepsilon > 0,\; \exists L > 0,\; \forall x\, y,\; L \le \|x - y\| \implies
|\gamma(x) - \gamma(y)| \le \varepsilon \|x - y\|$. -/
def IsVanishingGlobalMean (γ : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L > 0, ∀ x y : E, L ≤ ‖x - y‖ → |γ x - γ y| ≤ ε * ‖x - y‖

/-- Definitional unfolding of `EuclideanGeometry.IsVanishingGlobalMean`. -/
theorem isVanishingGlobalMean_def (γ : E → ℝ) :
    IsVanishingGlobalMean γ =
      (∀ ε : ℝ, 0 < ε → ∃ L > 0, ∀ x y : E, L ≤ ‖x - y‖ → |γ x - γ y| ≤ ε * ‖x - y‖) := rfl

/-- Equivalence characterization of `EuclideanGeometry.IsVanishingGlobalMean`. -/
@[simp, grind =]
theorem isVanishingGlobalMean_iff (γ : E → ℝ) :
    IsVanishingGlobalMean γ ↔
      ∀ ε : ℝ, 0 < ε → ∃ L > 0, ∀ x y : E, L ≤ ‖x - y‖ → |γ x - γ y| ≤ ε * ‖x - y‖ := Iff.rfl

/-- Filter-limit characterization of vanishing global mean:
`IsVanishingGlobalMean γ` holds if and only if
`|γ p.1 - γ p.2| / ‖p.1 - p.2‖ → 0` along
`Filter.comap (fun p : E × E ↦ ‖p.1 - p.2‖) Filter.atTop`. -/
theorem isVanishingGlobalMean_iff_tendsto (γ : E → ℝ) :
    IsVanishingGlobalMean γ ↔
      Filter.Tendsto (fun p : E × E ↦ |γ p.1 - γ p.2| / ‖p.1 - p.2‖)
        (Filter.comap (fun p : E × E ↦ ‖p.1 - p.2‖) Filter.atTop) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  simp only [Filter.eventually_comap, Filter.eventually_atTop, Real.dist_eq, sub_zero,
    abs_div, abs_abs, abs_norm]
  constructor
  · intro h ε hε
    obtain ⟨L, hL_pos, hL⟩ := h (ε / 2) (half_pos hε)
    refine ⟨L, fun r hr p hp ↦ ?_⟩
    have hp_pos : 0 < ‖p.1 - p.2‖ := hL_pos.trans_le (hp ▸ hr)
    have hdiv : |γ p.1 - γ p.2| / ‖p.1 - p.2‖ ≤ ε / 2 :=
      (div_le_iff₀ hp_pos).mpr (hL p.1 p.2 (hp ▸ hr))
    linarith [half_lt_self hε]
  · intro h ε hε
    obtain ⟨a, ha⟩ := h ε hε
    refine ⟨max a 1, by positivity, fun x y hxy ↦ ?_⟩
    have hxy_a : a ≤ ‖x - y‖ := (le_max_left a 1).trans hxy
    have hxy_pos : 0 < ‖x - y‖ := (zero_lt_one.trans_le (le_max_right a 1)).trans_le hxy
    have hlt := ha ‖x - y‖ hxy_a (x, y) rfl
    exact (div_le_iff₀ hxy_pos).mp hlt.le

/-- Any bounded function `γ : E → ℝ` has vanishing global mean. -/
theorem IsVanishingGlobalMean.of_bounded {γ : E → ℝ} (hbd : ∃ C : ℝ, ∀ x : E, |γ x| ≤ C) :
    IsVanishingGlobalMean γ := fun ε hε ↦ by
  obtain ⟨C, hC⟩ := hbd
  refine ⟨max (2 * |C| / ε) 1, by positivity, fun x y hxy ↦ ?_⟩
  have h2C : |γ x - γ y| ≤ 2 * |C| := by
    have hx := (hC x).trans (le_abs_self C)
    have hy := (hC y).trans (le_abs_self C)
    have htri : |γ x - γ y| ≤ |γ x| + |γ y| := by
      simpa [sub_zero, abs_neg] using abs_sub_le (γ x) 0 (γ y)
    linarith
  have h1 : 2 * |C| ≤ ε * ‖x - y‖ := by
    have hdiv : 2 * |C| / ε ≤ ‖x - y‖ := (le_max_left _ 1).trans hxy
    nlinarith [(div_le_iff₀ hε).mp hdiv]
  exact h2C.trans h1

/-- Vanishing global mean is preserved by adding a constant. -/
theorem IsVanishingGlobalMean.add_const {γ : E → ℝ} (hγ : IsVanishingGlobalMean γ) (c : ℝ) :
    IsVanishingGlobalMean (fun x ↦ γ x + c) := fun ε hε ↦ by
  obtain ⟨L, hL_pos, hL⟩ := hγ ε hε
  exact ⟨L, hL_pos, fun x y hxy ↦ by simpa [add_sub_add_right_eq_sub] using hL x y hxy⟩

end VGM

end LocallyEssBoundedAndVGM

/-! ### Global mean slope-offset lemma (`lem:vgm`) -/

section LemmaVGM

private lemma exists_vgm_slope_offset_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {γ : E → ℝ} (hγ : IsVanishingGlobalMean γ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : E, |γ x - γ y| ≤ M * (‖x - y‖ + 1) := by
  obtain ⟨L, hL_pos, hL⟩ := hγ 1 zero_lt_one
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set v : E := (2 * L / ‖u‖) • u
  have hv_norm : ‖v‖ = 2 * L := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hu_pos.le),
      div_mul_cancel₀ (2 * L) hu_pos.ne']
  refine ⟨max (4 * L) 1, by positivity, fun x y ↦ ?_⟩
  by_cases hxy : L ≤ ‖x - y‖
  · have h1 := hL x y hxy
    rw [one_mul] at h1
    have hM1 : 1 ≤ max (4 * L) 1 := le_max_right _ _
    nlinarith only [h1, hM1, norm_nonneg (x - y)]
  · push Not at hxy
    set z : E := x + v
    have hxz : L ≤ ‖x - z‖ := by
      rw [show x - z = -v by dsimp [z]; abel, norm_neg, hv_norm]
      linarith
    have hzy : L ≤ ‖z - y‖ := by
      have htri : ‖v‖ ≤ ‖z - y‖ + ‖x - y‖ := by
        have heq : v = (z - y) - (x - y) := by dsimp [z]; abel
        calc ‖v‖ = ‖(z - y) - (x - y)‖ := by rw [heq]
          _ ≤ ‖z - y‖ + ‖x - y‖ := norm_sub_le _ _
      linarith
    have h1 := hL x z hxz
    have h2 := hL z y hzy
    rw [one_mul] at h1 h2
    have hxz_norm : ‖x - z‖ = 2 * L := by
      rw [show x - z = -v by dsimp [z]; abel, norm_neg, hv_norm]
    have hzy_norm : ‖z - y‖ ≤ 2 * L + ‖x - y‖ := by
      rw [show z - y = v + (x - y) by dsimp [z]; abel]
      exact (norm_add_le _ _).trans_eq (by rw [hv_norm])
    have htri_γ : |γ x - γ y| ≤ |γ x - γ z| + |γ z - γ y| := abs_sub_le (γ x) (γ z) (γ y)
    have hsum : |γ x - γ y| ≤ 4 * L + ‖x - y‖ := by linarith
    have hM4L : 4 * L ≤ max (4 * L) 1 := le_max_left _ _
    have hM1 : 1 ≤ max (4 * L) 1 := le_max_right _ _
    nlinarith only [hsum, hM4L, hM1, norm_nonneg (x - y)]

/-- Lemma `lem:vgm`: if `γ : E → ℝ` on a nontrivial real normed space `[NormedSpace ℝ E]`
satisfies `IsVanishingGlobalMean γ`, then the set of difference quotients
`{|γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1) | p : E × E}` is bounded above. -/
theorem vgm_quotient_bddAbove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {γ : E → ℝ} (hγ : IsVanishingGlobalMean γ) :
    BddAbove (Set.range fun p : E × E ↦ |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)) := by
  obtain ⟨M, _, hM⟩ := exists_vgm_slope_offset_bound hγ
  refine ⟨M, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hpos : 0 < ‖p.1 - p.2‖ + 1 := by positivity
  exact (div_le_iff₀ hpos).mpr (hM p.1 p.2)

/-- Uniform bound on `|γ x - γ y|` in terms of the global supremum
`M = ⨆ p : E × E, |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)`. -/
theorem abs_sub_le_iSup_vgm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {γ : E → ℝ} (hγ : IsVanishingGlobalMean γ) (x y : E) :
    |γ x - γ y| ≤ (⨆ p : E × E, |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)) * (‖x - y‖ + 1) := by
  have hpos : 0 < ‖x - y‖ + 1 := by positivity
  refine (div_le_iff₀ hpos).mp ?_
  exact le_ciSup (vgm_quotient_bddAbove hγ) (x, y)

private lemma nontrivial_euclideanSpace_fin {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin n) ↦ p ⟨0, hn⟩) h
    simp at h0⟩⟩

private lemma vgm_iSup_nonneg_and_le {N : ℕ} (hN : 2 ≤ N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hγ : IsVanishingGlobalMean γ) :
    0 ≤ (⨆ p : EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)),
        |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)) ∧
      ∀ a b : EuclideanSpace ℝ (Fin (N - 1)), |γ a - γ b| ≤
        (⨆ p : EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)),
          |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)) * (‖a - b‖ + 1) := by
  let instNT : Nontrivial (EuclideanSpace ℝ (Fin (N - 1))) :=
    nontrivial_euclideanSpace_fin (by omega)
  have hle : ∀ a b, |γ a - γ b| ≤
      (⨆ p : EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)),
        |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)) * (‖a - b‖ + 1) :=
    fun a b ↦ @abs_sub_le_iSup_vgm _ _ _ instNT γ hγ a b
  have h0 := hle 0 0
  simp only [sub_self, abs_zero, norm_zero, zero_add, mul_one] at h0
  exact ⟨h0, hle⟩

/-- Second part of Lemma `lem:vgm`: if `2 ≤ N` and `γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ`
satisfies `IsVanishingGlobalMean γ`, then for every `x ∈ frontier (subgraph γ)`,
`|lastCoord x - γ (dropLast x)| ≤ ⨆ p, |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)`. -/
theorem abs_lastCoord_sub_le_of_mem_frontier_subgraph {N : ℕ} (hN : 2 ≤ N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hγ : IsVanishingGlobalMean γ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ frontier (subgraph γ)) :
    |lastCoord x - γ (dropLast x)| ≤
      ⨆ p : EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)),
        |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1) := by
  have hNpos : 0 < N := by omega
  obtain ⟨hM_nonneg, hle_M⟩ := vgm_iSup_nonneg_and_le hN hγ
  set M : ℝ := ⨆ p : EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)),
    |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)
  have hupper : lastCoord x ≤ γ (dropLast x) + M := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set r : ℝ := ε / (M + 1)
    have hr_pos : 0 < r := div_pos hε (by positivity)
    obtain ⟨y, hy_U, hy_ball⟩ := Metric.mem_closure_iff.mp hx.1 r hr_pos
    rw [dist_eq_norm] at hy_ball
    have hy' : ‖dropLast y - dropLast x‖ ≤ r := by
      rw [← dropLast_sub]
      exact (norm_dropLast_le hNpos (y - x)).trans (by rw [norm_sub_rev]; exact hy_ball.le)
    have hyN : lastCoord x - lastCoord y ≤ r := by
      rw [← lastCoord_sub]
      exact ((le_abs_self _).trans (abs_lastCoord_le hNpos (x - y))).trans hy_ball.le
    have hγy : γ (dropLast y) ≤ γ (dropLast x) + M * (r + 1) := by
      have h1 := (abs_le.mp (hle_M (dropLast y) (dropLast x))).2
      have h2 : M * (‖dropLast y - dropLast x‖ + 1) ≤ M * (r + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
      linarith
    have h_calc : M * (r + 1) + r = M + ε := by
      dsimp [r]; field_simp [show M + 1 ≠ 0 by positivity]; ring
    linarith [mem_subgraph_iff.mp hy_U]
  have hlower : γ (dropLast x) ≤ lastCoord x + M := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set r : ℝ := ε / (M + 1)
    have hr_pos : 0 < r := div_pos hε (by positivity)
    have hx_compl : x ∈ closure (subgraph γ)ᶜ := by
      rw [closure_compl]
      exact hx.2
    obtain ⟨z, hz_not, hz_ball⟩ := Metric.mem_closure_iff.mp hx_compl r hr_pos
    rw [dist_eq_norm] at hz_ball
    have hz_gt : γ (dropLast z) < lastCoord z := by
      simpa [mem_subgraph_iff] using hz_not
    have hz' : ‖dropLast x - dropLast z‖ ≤ r := by
      rw [← dropLast_sub]; exact (norm_dropLast_le hNpos (x - z)).trans hz_ball.le
    have hzN : lastCoord z - lastCoord x ≤ r := by
      have hle_z : lastCoord (z - x) ≤ ‖z - x‖ :=
        (le_abs_self _).trans (abs_lastCoord_le hNpos (z - x))
      rw [lastCoord_sub, norm_sub_rev] at hle_z
      linarith
    have hγx : γ (dropLast x) ≤ γ (dropLast z) + M * (r + 1) := by
      have h1 := (abs_le.mp (hle_M (dropLast x) (dropLast z))).2
      have h2 : M * (‖dropLast x - dropLast z‖ + 1) ≤ M * (r + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
      linarith
    have h_calc : M * (r + 1) + r = M + ε := by
      dsimp [r]; field_simp [show M + 1 ≠ 0 by positivity]; ring
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LemmaVGM

/-! ### Geometric hypotheses of Corollary `cor:DGVGM` -/

section SubgraphOpening

/-- First geometric hypothesis (`\eqref{UUdelta}`) for subgraphs with vanishing global mean:
if `2 ≤ N` and `γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ` satisfies `IsVanishingGlobalMean γ`,
then for every `δ > 0`, `Metric.hausdorffEDist (subgraph γ) (posDistInterior (subgraph γ) δ) < ⊤`.
-/
theorem hausdorffEDist_subgraph_posDistInterior_lt_top {N : ℕ} (hN : 2 ≤ N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hγ : IsVanishingGlobalMean γ)
    {δ : ℝ} (hδ : 0 < δ) :
    Metric.hausdorffEDist (subgraph γ) (posDistInterior (subgraph γ) δ) < ⊤ := by
  have hNpos : 0 < N := by omega
  have hN1pos : 0 < N - 1 := by omega
  obtain ⟨L, hL_pos, hL⟩ := hγ 1 zero_lt_one
  set u' : EuclideanSpace ℝ (Fin (N - 1)) := EuclideanSpace.single ⟨0, hN1pos⟩ 1
  have hu'_norm : ‖u'‖ = 1 := by simp [u']
  set r : ℝ := Real.sqrt ((L + δ) ^ 2 + (L + 3 * δ) ^ 2)
  refine lt_of_le_of_lt (Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal r) ?_ ?_)
    ENNReal.ofReal_lt_top
  · intro x hx
    set y' : EuclideanSpace ℝ (Fin (N - 1)) := dropLast x + (L + δ) • u'
    set yN : ℝ := lastCoord x - (L + 3 * δ)
    set y : EuclideanSpace ℝ (Fin N) := appendLast y' yN
    have hy_mem : y ∈ posDistInterior (subgraph γ) δ := by
      refine mem_posDistInterior_of_ball_subset hδ fun z hz ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzy' : ‖dropLast z - y'‖ < δ := by
        rw [← dropLast_appendLast y' yN, ← dropLast_sub]
        exact (norm_dropLast_le hNpos (z - y)).trans_lt hz
      have hz_dist_ge : L ≤ ‖dropLast z - dropLast x‖ := by
        have hyx' : ‖y' - dropLast x‖ = L + δ := by
          rw [show y' - dropLast x = (L + δ) • u' by dsimp [y']; abel,
            norm_smul, Real.norm_of_nonneg (by positivity), hu'_norm, mul_one]
        have htri : ‖y' - dropLast x‖ ≤ ‖y' - dropLast z‖ + ‖dropLast z - dropLast x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [norm_sub_rev y' (dropLast z)] at htri
        linarith
      have hz_dist_lt : ‖dropLast z - dropLast x‖ < L + 2 * δ := by
        have hyx' : ‖y' - dropLast x‖ = L + δ := by
          rw [show y' - dropLast x = (L + δ) • u' by dsimp [y']; abel,
            norm_smul, Real.norm_of_nonneg (by positivity), hu'_norm, mul_one]
        have htri : ‖dropLast z - dropLast x‖ ≤ ‖dropLast z - y'‖ + ‖y' - dropLast x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith
      have hγ_lower : γ (dropLast x) - ‖dropLast z - dropLast x‖ ≤ γ (dropLast z) := by
        have h1 := hL (dropLast x) (dropLast z) (by rwa [norm_sub_rev])
        rw [one_mul, norm_sub_rev] at h1
        linarith [(abs_le.mp h1).2]
      have hzN_lt : lastCoord z < yN + δ := by
        have h1 : |lastCoord z - yN| ≤ ‖z - y‖ := by
          rw [← lastCoord_appendLast hNpos y' yN, ← lastCoord_sub]
          exact abs_lastCoord_le hNpos (z - y)
        linarith [(abs_le.mp h1).2, hz]
      rw [mem_subgraph_iff]
      linarith [mem_subgraph_iff.mp hx]
    have hxy_ed : edist x y ≤ ENNReal.ofReal r := by
      rw [edist_dist, dist_eq_norm]
      apply ENNReal.ofReal_le_ofReal
      have hsq : ‖x - y‖ ^ 2 = r ^ 2 := by
        rw [show x = appendLast (dropLast x) (lastCoord x) from
            (appendLast_dropLast_lastCoord hNpos x).symm,
          norm_appendLast_sub_sq hNpos,
          show dropLast x - y' = -((L + δ) • u') by dsimp [y']; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hu'_norm, mul_one,
          show lastCoord x - yN = L + 3 * δ by dsimp [yN]; ring,
          Real.sq_sqrt (by positivity)]
      nlinarith only [hsq, norm_nonneg (x - y), Real.sqrt_nonneg ((L + δ) ^ 2 + (L + 3 * δ) ^ 2)]
    exact ⟨y, hy_mem, hxy_ed⟩
  · exact fun y hy ↦ ⟨y, posDistInterior_subset (subgraph γ) δ hy, by simp⟩

private lemma lastCoord_sub_gamma_ge_of_infEDist {N : ℕ} (hNpos : 0 < N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} {x : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hR : 0 < R) (hinf : Metric.infEDist x (subgraph γ) = ENNReal.ofReal R) :
    R ≤ lastCoord x - γ (dropLast x) := by
  have hx_not : γ (dropLast x) < lastCoord x := by
    by_contra! hle
    have h0 : Metric.infEDist x (subgraph γ) = 0 := Metric.infEDist_zero_of_mem hle
    rw [hinf, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hmem : appendLast (dropLast x) (γ (dropLast x)) ∈ subgraph γ :=
    (appendLast_mem_subgraph_iff hNpos).mpr le_rfl
  have hed : ENNReal.ofReal R ≤ edist x (appendLast (dropLast x) (γ (dropLast x))) :=
    hinf ▸ Metric.infEDist_le_edist_of_mem hmem
  rw [edist_dist, dist_eq_norm,
    show x - appendLast (dropLast x) (γ (dropLast x)) =
      appendLast (dropLast x) (lastCoord x) - appendLast (dropLast x) (γ (dropLast x)) by
        rw [appendLast_dropLast_lastCoord hNpos]] at hed
  have hnorm_eq : ‖appendLast (dropLast x) (lastCoord x) -
      appendLast (dropLast x) (γ (dropLast x))‖ = lastCoord x - γ (dropLast x) := by
    have hsq : ‖appendLast (dropLast x) (lastCoord x) -
        appendLast (dropLast x) (γ (dropLast x))‖ ^ 2 = (lastCoord x - γ (dropLast x)) ^ 2 := by
      rw [norm_appendLast_sub_sq hNpos, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    nlinarith only [hsq, norm_nonneg (appendLast (dropLast x) (lastCoord x) -
      appendLast (dropLast x) (γ (dropLast x))), hx_not]
  rw [hnorm_eq] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hx_not.le)).mp hed

private lemma norm_sub_eq_of_mem_metricProjSet_subgraph {N : ℕ}
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} {x ξ : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hR : 0 ≤ R) (hinf : Metric.infEDist x (subgraph γ) = ENNReal.ofReal R)
    (hξ : ξ ∈ metricProjSet (subgraph γ) x) :
    ‖x - ξ‖ = R := by
  have hed : edist x ξ = ENNReal.ofReal R := (mem_metricProjSet_iff.mp hξ).2.trans hinf
  rw [edist_dist, dist_eq_norm] at hed
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) hR).mp hed

/-- Second geometric hypothesis (`\eqref{Rinfty}`) for subgraphs with vanishing global mean:
as `R → +∞`, `‖dropLast x - dropLast ξ‖ / R → 0` uniformly over all `x` at distance `R` from
`subgraph γ` and all metric projections `ξ ∈ metricProjSet (subgraph γ) x`. -/
theorem tendsto_dropLast_proj_div_dist_subgraph {N : ℕ} (hN : 2 ≤ N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hγ : IsVanishingGlobalMean γ) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ > 0, ∀ x : EuclideanSpace ℝ (Fin N), ∀ R ≥ R₀,
      Metric.infEDist x (subgraph γ) = ENNReal.ofReal R →
      ∀ ξ ∈ metricProjSet (subgraph γ) x, ‖dropLast x - dropLast ξ‖ / R ≤ ε := by
  have hNpos : 0 < N := by omega
  obtain ⟨_, _⟩ := vgm_iSup_nonneg_and_le hN hγ
  set M : ℝ := ⨆ p : EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)),
    |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)
  intro ε hε
  set η : ℝ := min (ε / (4 * Real.sqrt 2)) (1 / 4)
  have hη_pos : 0 < η := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
  have hη_le_ε : 4 * Real.sqrt 2 * η ≤ ε := by
    have h1 : η ≤ ε / (4 * Real.sqrt 2) := min_le_left _ _
    have hs2 : 0 < 4 * Real.sqrt 2 := by positivity
    exact (le_div_iff₀' hs2).mp h1
  obtain ⟨L₁, hL₁_pos, hL₁⟩ := hγ η hη_pos
  set D₀ : ℝ := max L₁ (max (M / η) 1)
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le hL₁_pos (le_max_left _ _)
  set R₀ : ℝ := max (D₀ / ε) 1
  refine ⟨R₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x R hR hinf ξ hξ ↦ ?_⟩
  have hR_pos : 0 < R := (zero_lt_one.trans_le (le_max_right _ _)).trans_le hR
  set d' : ℝ := ‖dropLast x - dropLast ξ‖
  by_cases hd' : d' ≤ D₀
  · have hD₀_le : D₀ / R ≤ ε := by
      have h1 : D₀ / ε ≤ R := (le_max_left _ _).trans hR
      exact (div_le_iff₀ hR_pos).mpr ((div_le_iff₀' hε).mp h1)
    exact (div_le_div_of_nonneg_right hd' hR_pos.le).trans hD₀_le
  · push Not at hd'
    have hd'_pos : 0 < d' := hD₀_pos.trans hd'
    have hL₁_le : L₁ ≤ d' := (le_max_left _ _).trans hd'.le
    have hM_le : M ≤ η * d' := by
      have h1 : M / η ≤ d' := ((le_max_left _ _).trans (le_max_right _ _)).trans hd'.le
      linarith [(div_le_iff₀ hη_pos).mp h1]
    have hx_not_cl : x ∉ closure (subgraph γ) :=
      Metric.infEDist_pos_iff_notMem_closure.mp (hinf ▸ ENNReal.ofReal_pos.mpr hR_pos)
    have hξ_fr : ξ ∈ frontier (subgraph γ) := metricProjSet_subset_frontier hx_not_cl hξ
    have hξ_M : |lastCoord ξ - γ (dropLast ξ)| ≤ M :=
      abs_lastCoord_sub_le_of_mem_frontier_subgraph hN hγ hξ_fr
    have hγ_est : |γ (dropLast x) - lastCoord ξ| ≤ 2 * η * d' := by
      have htri : |γ (dropLast x) - lastCoord ξ| ≤
          |γ (dropLast x) - γ (dropLast ξ)| + |γ (dropLast ξ) - lastCoord ξ| :=
        abs_sub_le _ _ _
      rw [abs_sub_comm (γ (dropLast ξ)) (lastCoord ξ)] at htri
      have h1 := hL₁ (dropLast x) (dropLast ξ) hL₁_le
      linarith
    have hγ_half : |γ (dropLast x) - lastCoord ξ| ≤ (1 / 2) * d' := by
      nlinarith only [hγ_est, hη_le_quarter, hd'_pos]
    set h : ℝ := lastCoord x - γ (dropLast x)
    have hh_ge : R ≤ h := lastCoord_sub_gamma_ge_of_infEDist hNpos hR_pos hinf
    have hnorm_xξ : ‖x - ξ‖ = R := norm_sub_eq_of_mem_metricProjSet_subgraph hR_pos.le hinf hξ
    have hR2 : R ^ 2 = d' ^ 2 + (lastCoord x - lastCoord ξ) ^ 2 := by
      rw [← hnorm_xξ, norm_sq_eq_norm_dropLast_sq_add_lastCoord_sq hNpos,
        dropLast_sub, lastCoord_sub]
    have hR2_low : d' ^ 2 + h ^ 2 - 2 * h * |γ (dropLast x) - lastCoord ξ| ≤ R ^ 2 := by
      have hsplit : lastCoord x - lastCoord ξ = h + (γ (dropLast x) - lastCoord ξ) := by
        dsimp [h]; ring
      have hsq :
          h ^ 2 - 2 * h * |γ (dropLast x) - lastCoord ξ| ≤ (lastCoord x - lastCoord ξ) ^ 2 := by
        rw [hsplit]
        have h1 :
            -(h * |γ (dropLast x) - lastCoord ξ|) ≤ h * (γ (dropLast x) - lastCoord ξ) := by
          have h2 :
              |h * (γ (dropLast x) - lastCoord ξ)| = h * |γ (dropLast x) - lastCoord ξ| := by
            rw [abs_mul, abs_of_nonneg (hR_pos.le.trans hh_ge)]
          linarith [(abs_le.mp h2.le).1]
        nlinarith only [h1, sq_nonneg (γ (dropLast x) - lastCoord ξ)]
      linarith
    have hh_sq : h ^ 2 ≤ 2 * R ^ 2 := by
      have h1 : d' ^ 2 + h ^ 2 - h * d' ≤ R ^ 2 := by
        nlinarith only [hR2_low, hγ_half, hR_pos.le.trans hh_ge]
      nlinarith only [h1, sq_nonneg (d' - h / 2)]
    have hh_le : h ≤ Real.sqrt 2 * R := by
      have hsq : h ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; exact hh_sq
      have hnonneg : 0 ≤ Real.sqrt 2 * R := mul_nonneg (Real.sqrt_nonneg 2) hR_pos.le
      nlinarith only [hsq, hR_pos.le.trans hh_ge, hnonneg]
    have hd'_sq : d' ^ 2 ≤ 4 * Real.sqrt 2 * η * R * d' := by
      have hh2 : R ^ 2 ≤ h ^ 2 := by nlinarith only [hh_ge, hR_pos]
      have h1 : d' ^ 2 ≤ 2 * h * |γ (dropLast x) - lastCoord ξ| := by linarith
      have h2 : 2 * h * |γ (dropLast x) - lastCoord ξ| ≤ 2 * (Real.sqrt 2 * R) * (2 * η * d') :=
        mul_le_mul (by linarith) hγ_est (abs_nonneg _) (by positivity)
      linarith
    have hd'_div : d' / R ≤ 4 * Real.sqrt 2 * η := by
      rw [div_le_iff₀ hR_pos]
      nlinarith only [hd'_sq, hd'_pos]
    exact hd'_div.trans hη_le_ε

private lemma shell_unit_vec_and_lastCoord_subgraph {N : ℕ} (hN : 2 ≤ N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hγ : IsVanishingGlobalMean γ) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ > 0, ∀ x : EuclideanSpace ℝ (Fin N), ∀ R ≥ R₀,
      Metric.infEDist x (subgraph γ) = ENNReal.ofReal R →
      ∀ ξ ∈ metricProjSet (subgraph γ) x,
        1 - ε ≤ (lastCoord x - lastCoord ξ) / R ∧
          ‖R⁻¹ • (x - ξ) - eLast N‖ ≤ ε := by
  have hNpos : 0 < N := by omega
  obtain ⟨hM_nonneg, hle_M⟩ := vgm_iSup_nonneg_and_le hN hγ
  set M : ℝ := ⨆ p : EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)),
    |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)
  intro ε hε
  set η : ℝ := min (ε / 2) (ε ^ 2 / 8)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by positivity)
  set δ₁ : ℝ := min (η / (2 * (M + 1))) (ε / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (div_pos hη_pos (by positivity)) (half_pos hε)
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := tendsto_dropLast_proj_div_dist_subgraph hN hγ δ₁ hδ₁_pos
  set R₀ : ℝ := max R₁ (4 * (M + 1) / η)
  refine ⟨R₀, lt_of_lt_of_le hR₁_pos (le_max_left _ _), fun x R hR hinf ξ hξ ↦ ?_⟩
  have hR_pos : 0 < R := hR₁_pos.trans_le ((le_max_left _ _).trans hR)
  have hx_not_cl : x ∉ closure (subgraph γ) :=
    Metric.infEDist_pos_iff_notMem_closure.mp (hinf ▸ ENNReal.ofReal_pos.mpr hR_pos)
  have hξ_fr : ξ ∈ frontier (subgraph γ) := metricProjSet_subset_frontier hx_not_cl hξ
  have hξ_M : |lastCoord ξ - γ (dropLast ξ)| ≤ M :=
    abs_lastCoord_sub_le_of_mem_frontier_subgraph hN hγ hξ_fr
  have hdrop : ‖dropLast x - dropLast ξ‖ / R ≤ δ₁ :=
    hR₁ x R ((le_max_left _ _).trans hR) hinf ξ hξ
  have hh_ge : R ≤ lastCoord x - γ (dropLast x) :=
    lastCoord_sub_gamma_ge_of_infEDist hNpos hR_pos hinf
  have hγ_diff : -(M * (‖dropLast x - dropLast ξ‖ + 1)) ≤ γ (dropLast x) - γ (dropLast ξ) :=
    (abs_le.mp (hle_M (dropLast x) (dropLast ξ))).1
  have hξ_up : lastCoord ξ ≤ γ (dropLast ξ) + M := by linarith [(abs_le.mp hξ_M).2]
  have hlow : R - 2 * M - M * ‖dropLast x - dropLast ξ‖ ≤ lastCoord x - lastCoord ξ := by
    linarith [hh_ge, hγ_diff, hξ_up]
  have hM_div : 2 * M / R ≤ η / 2 := by
    have h1 : 4 * (M + 1) / η ≤ R := (le_max_right _ _).trans hR
    have h2 : 4 * (M + 1) ≤ η * R := (div_le_iff₀' hη_pos).mp h1
    rw [div_le_iff₀ hR_pos]
    nlinarith only [h2, hM_nonneg, hη_pos, hR_pos]
  have hMd_div : M * (‖dropLast x - dropLast ξ‖ / R) ≤ η / 2 := by
    have h1 : δ₁ ≤ η / (2 * (M + 1)) := min_le_left _ _
    have h2 : M * δ₁ ≤ M * (η / (2 * (M + 1))) := mul_le_mul_of_nonneg_left h1 hM_nonneg
    have h3 : M * (η / (2 * (M + 1))) ≤ η / 2 := by
      have hpos : 0 < 2 * (M + 1) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hpos zero_lt_two]
      nlinarith only [hM_nonneg, hη_pos]
    exact (mul_le_mul_of_nonneg_left hdrop hM_nonneg).trans (h2.trans h3)
  have hratio_ge : 1 - η ≤ (lastCoord x - lastCoord ξ) / R := by
    have h1 : (R - 2 * M - M * ‖dropLast x - dropLast ξ‖) / R =
        1 - 2 * M / R - M * (‖dropLast x - dropLast ξ‖ / R) := by
      field_simp [hR_pos.ne']
    have h2 :
        (R - 2 * M - M * ‖dropLast x - dropLast ξ‖) / R ≤ (lastCoord x - lastCoord ξ) / R :=
      div_le_div_of_nonneg_right hlow hR_pos.le
    linarith
  have hratio_le : (lastCoord x - lastCoord ξ) / R ≤ 1 := by
    have hnorm : ‖x - ξ‖ = R := norm_sub_eq_of_mem_metricProjSet_subgraph hR_pos.le hinf hξ
    have h1 : lastCoord x - lastCoord ξ ≤ R := by
      rw [← hnorm, ← lastCoord_sub]
      exact (le_abs_self _).trans (abs_lastCoord_le hNpos (x - ξ))
    exact (div_le_one hR_pos).mpr h1
  refine ⟨by linarith [show η ≤ ε / 2 from min_le_left _ _], ?_⟩
  set u : EuclideanSpace ℝ (Fin N) := R⁻¹ • (x - ξ)
  have hu_drop : ‖dropLast u‖ ≤ ε / 2 := by
    dsimp [u]
    rw [dropLast_smul, dropLast_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
      inv_mul_eq_div]
    exact hdrop.trans (min_le_right _ _)
  have hu_last : |lastCoord u - 1| ≤ η := by
    have hu_eq : lastCoord u = (lastCoord x - lastCoord ξ) / R := by
      dsimp [u]; rw [lastCoord_smul, lastCoord_sub, inv_mul_eq_div]
    rw [hu_eq, abs_le]
    refine ⟨by linarith, by linarith⟩
  have hsq : ‖u - eLast N‖ ^ 2 ≤ ε ^ 2 := by
    rw [norm_sq_eq_norm_dropLast_sq_add_lastCoord_sq hNpos, dropLast_sub, dropLast_eLast,
      sub_zero, lastCoord_sub, lastCoord_eLast hNpos]
    have h1 : ‖dropLast u‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      nlinarith only [hu_drop, norm_nonneg (dropLast u), hε]
    have h2 : (lastCoord u - 1) ^ 2 ≤ η ^ 2 := by
      nlinarith only [hu_last, abs_nonneg (lastCoord u - 1), hη_pos, sq_abs (lastCoord u - 1)]
    have h3 : η ^ 2 ≤ (ε / 2) ^ 2 := by
      have hη1 : η ≤ ε / 2 := min_le_left _ _
      nlinarith only [hη1, hη_pos, hε]
    nlinarith only [h1, h2, h3, hε]
  nlinarith only [hsq, norm_nonneg (u - eLast N), hε]

/-- Third geometric hypothesis (`\eqref{e=eN}`) for subgraphs with vanishing global mean:
along any sequence `xₙ` with `Metric.infEDist (xₙ n) (subgraph γ) = ENNReal.ofReal (R n)` and
`R n → +∞`, and any choice of metric projections `ξₙ n ∈ metricProjSet (subgraph γ) (xₙ n)`,
the normalized vectors `‖xₙ n - ξₙ n‖⁻¹ • (xₙ n - ξₙ n)` converge to `eLast N`. -/
theorem tendsto_proj_unit_vec_eq_eLast_subgraph {N : ℕ} (hN : 2 ≤ N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hγ : IsVanishingGlobalMean γ)
    {x ξ : ℕ → EuclideanSpace ℝ (Fin N)} {R : ℕ → ℝ}
    (hR : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hinf : ∀ n, Metric.infEDist (x n) (subgraph γ) = ENNReal.ofReal (R n))
    (hξ : ∀ n, ξ n ∈ metricProjSet (subgraph γ) (x n)) :
    Filter.Tendsto (fun n ↦ ‖x n - ξ n‖⁻¹ • (x n - ξ n)) Filter.atTop (nhds (eLast N)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := shell_unit_vec_and_lastCoord_subgraph hN hγ (ε / 2) (half_pos hε)
  filter_upwards [Filter.tendsto_atTop.mp hR R₀] with n hn
  have hRn_pos : 0 < R n := hR₀_pos.trans_le hn
  have hnorm : ‖x n - ξ n‖ = R n :=
    norm_sub_eq_of_mem_metricProjSet_subgraph hRn_pos.le (hinf n) (hξ n)
  rw [dist_eq_norm, hnorm]
  exact lt_of_le_of_lt (hR₀ (x n) (R n) hn (hinf n) (ξ n) (hξ n)).2 (half_lt_self hε)

/-- Fourth geometric hypothesis (`\eqref{ballcone}`) for subgraphs with vanishing global mean:
if `2 ≤ N` and `γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ` satisfies `IsVanishingGlobalMean γ`,
then `HasAsympNonposOpening (subgraph γ)`. -/
theorem hasAsympNonposOpening_subgraph {N : ℕ} (hN : 2 ≤ N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hγ : IsVanishingGlobalMean γ) :
    HasAsympNonposOpening (subgraph γ) := by
  have hNpos : 0 < N := by omega
  obtain ⟨hM_nonneg, hle_M⟩ := vgm_iSup_nonneg_and_le hN hγ
  set M : ℝ := ⨆ p : EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)),
    |γ p.1 - γ p.2| / (‖p.1 - p.2‖ + 1)
  rw [hasAsympNonposOpening_iff]
  intro ε hε
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := tendsto_dropLast_proj_div_dist_subgraph hN hγ (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂_pos, hR₂⟩ := shell_unit_vec_and_lastCoord_subgraph hN hγ (1 / 2) (by norm_num)
  obtain ⟨L₂, hL₂_pos, hL₂⟩ := hγ (ε / 4) (by positivity)
  set Q₀ : ℝ := max (max L₂ (4 * M / ε)) (max (6 * M / ε) 1)
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  set R₀ : ℝ := max (max R₁ R₂) (max (Q₀ ^ 4) (1 / (4 * ε ^ 2) + 1))
  have hR₀_pos : 0 < R₀ :=
    lt_of_lt_of_le hR₁_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨R₀, hR₀_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := hR₀_pos.trans_le hR
  rw [openingShellSup_def]
  refine iSup₂_le fun x hx ↦ ?_
  have hx_not_cl : x ∉ closure (subgraph γ) :=
    Metric.infEDist_pos_iff_notMem_closure.mp (hx ▸ ENNReal.ofReal_pos.mpr hR_pos)
  rw [opening_def]
  split_ifs with htriv
  · exact bot_le
  · refine iSup₂_le fun ξ hξ ↦ iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
    have hnorm_xξ : ‖x - ξ‖ = R := norm_sub_eq_of_mem_metricProjSet_subgraph hR_pos.le hx hξ
    have hy_ne : y ≠ ξ := hy.2
    have hyξ_pos : 0 < ‖y - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
    rw [hnorm_xξ]
    by_cases hy_small : ‖y - ξ‖ < Real.sqrt R
    · have hinner_le : 2 * ⟪x - ξ, y - ξ⟫_ℝ ≤ ‖y - ξ‖ ^ 2 := by
        have hed : edist x ξ ≤ edist x y :=
          (mem_metricProjSet_iff.mp hξ).2.trans_le (Metric.infEDist_le_edist_of_mem hy.1)
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm] at hed
        have hnorm_le : ‖x - ξ‖ ≤ ‖x - y‖ :=
          (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hed
        have hsq : ‖x - ξ‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith only [hnorm_le, norm_nonneg (x - ξ)]
        have hexp : ‖x - y‖ ^ 2 = ‖x - ξ‖ ^ 2 - 2 * ⟪x - ξ, y - ξ⟫_ℝ + ‖y - ξ‖ ^ 2 := by
          rw [show x - y = (x - ξ) - (y - ξ) by abel, norm_sub_sq_real]
        linarith
      have hdiv : ⟪x - ξ, y - ξ⟫_ℝ / (R * ‖y - ξ‖) ≤ ‖y - ξ‖ / (2 * R) := by
        rw [div_le_div_iff₀ (mul_pos hR_pos hyξ_pos) (by positivity)]
        nlinarith only [hinner_le, hR_pos, hyξ_pos]
      have hsR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
      have hsR_sq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
      have hdiv2 : ‖y - ξ‖ / (2 * R) ≤ 1 / (2 * Real.sqrt R) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hy_small, hsR_pos, hsR_sq]
      have hdiv3 : 1 / (2 * Real.sqrt R) ≤ ε := by
        have h1 : 1 / (4 * ε ^ 2) ≤ R := by
          linarith [((le_max_right _ _).trans (le_max_right _ _)).trans hR]
        have h2 : 1 ≤ (2 * ε * Real.sqrt R) ^ 2 := by
          have h3 : 1 ≤ 4 * ε ^ 2 * R := by nlinarith only [(div_le_iff₀' (by positivity)).mp h1]
          nlinarith only [h3, hsR_sq]
        have h4 : 1 ≤ 2 * ε * Real.sqrt R := by
          have hnonneg : 0 ≤ 2 * ε * Real.sqrt R := by positivity
          nlinarith only [h2, hnonneg]
        rw [div_le_iff₀ (by positivity)]
        linarith
      exact hdiv.trans (hdiv2.trans hdiv3)
    · push Not at hy_small
      have hsplit : ⟪x - ξ, y - ξ⟫_ℝ / (R * ‖y - ξ‖) =
          ⟪dropLast x - dropLast ξ, dropLast y - dropLast ξ⟫_ℝ / (R * ‖y - ξ‖) +
            (lastCoord x - lastCoord ξ) * (lastCoord y - lastCoord ξ) / (R * ‖y - ξ‖) := by
        rw [inner_eq_inner_dropLast_add_lastCoord_mul hNpos, dropLast_sub, dropLast_sub,
          lastCoord_sub, lastCoord_sub, add_div]
      have hterm1 :
          ⟪dropLast x - dropLast ξ, dropLast y - dropLast ξ⟫_ℝ / (R * ‖y - ξ‖) ≤ ε / 2 := by
        have hcs : ⟪dropLast x - dropLast ξ, dropLast y - dropLast ξ⟫_ℝ ≤
            ‖dropLast x - dropLast ξ‖ * ‖dropLast y - dropLast ξ‖ :=
          (abs_le.mp (abs_real_inner_le_norm _ _)).2
        have hdrop_y : ‖dropLast y - dropLast ξ‖ ≤ ‖y - ξ‖ := by
          rw [← dropLast_sub]; exact norm_dropLast_le hNpos (y - ξ)
        have hnum : ⟪dropLast x - dropLast ξ, dropLast y - dropLast ξ⟫_ℝ ≤
            ‖dropLast x - dropLast ξ‖ * ‖y - ξ‖ :=
          hcs.trans (mul_le_mul_of_nonneg_left hdrop_y (norm_nonneg _))
        have hdrop_x : ‖dropLast x - dropLast ξ‖ / R ≤ ε / 2 :=
          hR₁ x R (((le_max_left _ _).trans (le_max_left _ _)).trans hR) hx ξ hξ
        have hdiv : ⟪dropLast x - dropLast ξ, dropLast y - dropLast ξ⟫_ℝ / (R * ‖y - ξ‖) ≤
            ‖dropLast x - dropLast ξ‖ / R := by
          rw [div_le_div_iff₀ (mul_pos hR_pos hyξ_pos) hR_pos]
          nlinarith only [hnum, hR_pos]
        exact hdiv.trans hdrop_x
      have hterm2 :
          (lastCoord x - lastCoord ξ) * (lastCoord y - lastCoord ξ) / (R * ‖y - ξ‖) ≤ ε / 2 := by
        have hlast_ge : 0 ≤ (lastCoord x - lastCoord ξ) / R := by
          have h1 := (hR₂ x R (((le_max_right _ _).trans (le_max_left _ _)).trans hR) hx ξ hξ).1
          linarith
        have hlast_le : (lastCoord x - lastCoord ξ) / R ≤ 1 := by
          rw [div_le_one hR_pos, ← hnorm_xξ, ← lastCoord_sub]
          exact (le_abs_self _).trans (abs_lastCoord_le hNpos (x - ξ))
        have hξ_fr : ξ ∈ frontier (subgraph γ) := metricProjSet_subset_frontier hx_not_cl hξ
        have hξ_M : |lastCoord ξ - γ (dropLast ξ)| ≤ M :=
          abs_lastCoord_sub_le_of_mem_frontier_subgraph hN hγ hξ_fr
        have hy_diff : lastCoord y - lastCoord ξ ≤ |γ (dropLast y) - γ (dropLast ξ)| + M := by
          have hy_le : lastCoord y ≤ γ (dropLast y) := mem_subgraph_iff.mp hy.1
          have hξ_ge : γ (dropLast ξ) - M ≤ lastCoord ξ := by linarith [(abs_le.mp hξ_M).1]
          linarith [le_abs_self (γ (dropLast y) - γ (dropLast ξ))]
        have hprod : (lastCoord x - lastCoord ξ) * (lastCoord y - lastCoord ξ) / (R * ‖y - ξ‖) ≤
            (|γ (dropLast y) - γ (dropLast ξ)| + M) / ‖y - ξ‖ := by
          rw [show (lastCoord x - lastCoord ξ) * (lastCoord y - lastCoord ξ) / (R * ‖y - ξ‖) =
              ((lastCoord x - lastCoord ξ) / R) * ((lastCoord y - lastCoord ξ) / ‖y - ξ‖) by ring]
          have hnonneg : 0 ≤ (|γ (dropLast y) - γ (dropLast ξ)| + M) / ‖y - ξ‖ := by positivity
          have h1 : (lastCoord y - lastCoord ξ) / ‖y - ξ‖ ≤
              (|γ (dropLast y) - γ (dropLast ξ)| + M) / ‖y - ξ‖ :=
            div_le_div_of_nonneg_right hy_diff hyξ_pos.le
          exact (mul_le_mul_of_nonneg_left h1 hlast_ge).trans
            (mul_le_of_le_one_left hnonneg hlast_le)
        set s : ℝ := Real.sqrt R
        set q : ℝ := Real.sqrt s
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hR_pos
        have hq_pos : 0 < q := Real.sqrt_pos.mpr hs_pos
        have hs_sq : s ^ 2 = R := Real.sq_sqrt hR_pos.le
        have hq_sq : q ^ 2 = s := Real.sq_sqrt hs_pos.le
        have hQ₀_le_q : Q₀ ≤ q := by
          have hR_ge_Q4 : Q₀ ^ 4 ≤ R :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans hR
          have hq4 : q ^ 4 = R := by
            calc q ^ 4 = (q ^ 2) ^ 2 := by ring
              _ = s ^ 2 := by rw [hq_sq]
              _ = R := hs_sq
          have hq4_ge : Q₀ ^ 4 ≤ q ^ 4 := hq4 ▸ hR_ge_Q4
          by_contra! hlt
          have h1 : q ^ 4 < Q₀ ^ 4 := pow_lt_pow_left₀ hlt hq_pos.le (by norm_num)
          linarith
        have hfinal : (|γ (dropLast y) - γ (dropLast ξ)| + M) / ‖y - ξ‖ ≤ ε / 2 := by
          by_cases hdy : q ≤ ‖dropLast y - dropLast ξ‖
          · have hdy_pos : 0 < ‖dropLast y - dropLast ξ‖ := hq_pos.trans_le hdy
            have hdrop_le : ‖dropLast y - dropLast ξ‖ ≤ ‖y - ξ‖ := by
              rw [← dropLast_sub]; exact norm_dropLast_le hNpos (y - ξ)
            have hdiv_le : (|γ (dropLast y) - γ (dropLast ξ)| + M) / ‖y - ξ‖ ≤
                (|γ (dropLast y) - γ (dropLast ξ)| + M) / ‖dropLast y - dropLast ξ‖ :=
              div_le_div_of_nonneg_left (by positivity) hdy_pos hdrop_le
            have hL₂_le : L₂ ≤ ‖dropLast y - dropLast ξ‖ :=
              ((le_max_left _ _).trans (le_max_left _ _)).trans (hQ₀_le_q.trans hdy)
            have hM_le : M / ‖dropLast y - dropLast ξ‖ ≤ ε / 4 := by
              have h1 : 4 * M / ε ≤ ‖dropLast y - dropLast ξ‖ :=
                ((le_max_right _ _).trans (le_max_left _ _)).trans (hQ₀_le_q.trans hdy)
              rw [div_le_iff₀ hdy_pos]
              linarith [(div_le_iff₀' hε).mp h1]
            have hγ_le :
                |γ (dropLast y) - γ (dropLast ξ)| / ‖dropLast y - dropLast ξ‖ ≤ ε / 4 :=
              (div_le_iff₀ hdy_pos).mpr (hL₂ (dropLast y) (dropLast ξ) hL₂_le)
            have hsum_le :
                (|γ (dropLast y) - γ (dropLast ξ)| + M) / ‖dropLast y - dropLast ξ‖ ≤ ε / 2 := by
              rw [add_div]; linarith
            exact hdiv_le.trans hsum_le
          · push Not at hdy
            have hbd1 : |γ (dropLast y) - γ (dropLast ξ)| + M ≤ M * (q + 1) + M := by
              have h1 := hle_M (dropLast y) (dropLast ξ)
              have h2 : M * (‖dropLast y - dropLast ξ‖ + 1) ≤ M * (q + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
              linarith
            have hq_ge_1 : 1 ≤ q :=
              ((le_max_right _ _).trans (le_max_right _ _)).trans hQ₀_le_q
            have hbd2 : M * (q + 1) + M ≤ 3 * M * q := by nlinarith only [hq_ge_1, hM_nonneg]
            have hdiv_le :
                (|γ (dropLast y) - γ (dropLast ξ)| + M) / ‖y - ξ‖ ≤ 3 * M * q / q ^ 2 := by
              rw [hq_sq]
              exact div_le_div₀ (by positivity) (hbd1.trans hbd2) hs_pos hy_small
            have h3M : 3 * M * q / q ^ 2 = 3 * M / q := by field_simp [hq_pos.ne']
            have h6M : 6 * M / ε ≤ q :=
              ((le_max_left _ _).trans (le_max_right _ _)).trans hQ₀_le_q
            have hq_div : 3 * M / q ≤ ε / 2 := by
              rw [div_le_iff₀ hq_pos]
              linarith [(div_le_iff₀' hε).mp h6M]
            linarith [hdiv_le, h3M, hq_div]
        exact hprod.trans hfinal
      linarith

end SubgraphOpening

/-! ### Sublinear growth geometry for directional symmetry (`thm:DGe`) -/

section SublinearGrowth

/-- Characterization of nonpositive asymptotic linear growth
$\limsup_{\|x'\| \to +\infty} \gamma(x') / \|x'\| \le 0$ in `EReal` (avoiding `ℝ`-valued
`limsup` totalization) on `EuclideanSpace ℝ (Fin d)` when `0 < d`. -/
theorem limsup_div_norm_le_zero_iff {d : ℕ} (hd : 0 < d)
    {γ : EuclideanSpace ℝ (Fin d) → ℝ} :
    Filter.limsup (fun x' : EuclideanSpace ℝ (Fin d) ↦ ((γ x' / ‖x'‖ : ℝ) : EReal))
        (Filter.comap norm Filter.atTop) ≤ 0 ↔
      ∀ ε : ℝ, 0 < ε → ∃ R > 0, ∀ x' : EuclideanSpace ℝ (Fin d), R ≤ ‖x'‖ → γ x' ≤ ε * ‖x'‖ := by
  have hne : (Filter.comap (norm : EuclideanSpace ℝ (Fin d) → ℝ) Filter.atTop).NeBot := by
    refine Filter.comap_neBot fun S hS ↦ ?_
    obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hS
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ (max R 0), hR _ ?_⟩
    rw [PiLp.norm_single, Real.norm_of_nonneg (le_max_right _ _)]
    exact le_max_left _ _
  constructor
  · intro hlim ε hε
    have hev : ∀ᶠ x' : EuclideanSpace ℝ (Fin d) in Filter.comap norm Filter.atTop,
        ((γ x' / ‖x'‖ : ℝ) : EReal) < (ε : EReal) :=
      Filter.eventually_lt_of_limsup_lt (hlim.trans_lt (EReal.coe_pos.mpr hε))
    rw [Filter.eventually_comap, Filter.eventually_atTop] at hev
    obtain ⟨R₁, hR₁⟩ := hev
    refine ⟨max R₁ 1, by positivity, fun x' hx' ↦ ?_⟩
    have hx'_pos : 0 < ‖x'‖ := (zero_lt_one.trans_le (le_max_right R₁ 1)).trans_le hx'
    have hlt := EReal.coe_lt_coe_iff.mp (hR₁ ‖x'‖ ((le_max_left R₁ 1).trans hx') x' rfl)
    exact ((div_lt_iff₀ hx'_pos).mp hlt).le
  · intro hε_all
    refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
    obtain ⟨R, hR_pos, hR⟩ := hε_all r (EReal.coe_pos.mp hr)
    refine Filter.limsup_le_of_le (hf := ⟨⊥, fun _ _ ↦ bot_le⟩) ?_
    rw [Filter.eventually_comap, Filter.eventually_atTop]
    exact ⟨R, fun r' hr' x' hx' ↦ EReal.coe_le_coe_iff.mpr
      ((div_le_iff₀ (hR_pos.trans_le (hx' ▸ hr'))).mpr (hR x' (hx' ▸ hr')))⟩

/-- Conical truncation inclusion (`\eqref{assapprox}`) for sets `U ⊆ subgraph γ` when
$\limsup_{\|x'\| \to +\infty} \gamma(x') / \|x'\| \le 0$: for every `α > 0`, there exists `L > 0`
such that `U \ {x | ‖dropLast x‖ < L} ⊆ {x | lastCoord x ≤ α * ‖dropLast x‖}`. -/
theorem subset_conical_of_subset_subgraph_of_asymptotic_nonpos {N : ℕ} (hN : 2 ≤ N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : U ⊆ subgraph γ)
    (hγ : Filter.limsup (fun x' : EuclideanSpace ℝ (Fin (N - 1)) ↦ ((γ x' / ‖x'‖ : ℝ) : EReal))
      (Filter.comap norm Filter.atTop) ≤ 0)
    {α : ℝ} (hα : 0 < α) :
    ∃ L > 0, U \ {x : EuclideanSpace ℝ (Fin N) | ‖dropLast x‖ < L} ⊆
      {x : EuclideanSpace ℝ (Fin N) | lastCoord x ≤ α * ‖dropLast x‖} := by
  obtain ⟨L, hL_pos, hL⟩ := (limsup_div_norm_le_zero_iff (by omega)).mp hγ α hα
  exact ⟨L, hL_pos, fun x hx ↦
    (mem_subgraph_iff.mp (hU hx.1)).trans (hL (dropLast x) (not_lt.mp hx.2))⟩

/-- Asymptotic distance ratio `dist(xₙ, U) / lastCoord (xₙ) → 1` along any sequence `xₙ` with
`‖xₙ‖ → +∞` and `‖xₙ‖⁻¹ • xₙ → eLast N`, for any nonempty `U ⊆ subgraph γ` with `γ` locally
bounded above and satisfying $\limsup_{\|x'\| \to +\infty} \gamma(x') / \|x'\| \le 0$. -/
theorem tendsto_infDist_div_lastCoord_of_subset_subgraph {N : ℕ} (hN : 2 ≤ N)
    {γ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU_ne : U.Nonempty) (hU : U ⊆ subgraph γ)
    (hγ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y' : EuclideanSpace ℝ (Fin (N - 1)), ‖y'‖ ≤ R → γ y' ≤ M)
    (hγ_asymp : Filter.limsup
      (fun x' : EuclideanSpace ℝ (Fin (N - 1)) ↦ ((γ x' / ‖x'‖ : ℝ) : EReal))
      (Filter.comap norm Filter.atTop) ≤ 0)
    {x : ℕ → EuclideanSpace ℝ (Fin N)}
    (hx_norm : Filter.Tendsto (fun n ↦ ‖x n‖) Filter.atTop Filter.atTop)
    (hx_dir : Filter.Tendsto (fun n ↦ ‖x n‖⁻¹ • x n) Filter.atTop (nhds (eLast N))) :
    Filter.Tendsto (fun n ↦ Metric.infDist (x n) U / lastCoord (x n)) Filter.atTop (nhds 1) := by
  have hNpos : 0 < N := by omega
  have hlast_ratio : Filter.Tendsto (fun n ↦ lastCoord (x n) / ‖x n‖) Filter.atTop (nhds 1) := by
    have hcont := ((lastCoordCLM N).continuous.tendsto (eLast N)).comp hx_dir
    rw [lastCoordCLM_apply, lastCoord_eLast hNpos] at hcont
    exact hcont.congr fun n ↦ by simp [inv_mul_eq_div]
  have hdrop_ratio : Filter.Tendsto (fun n ↦ ‖dropLast (x n)‖ / ‖x n‖) Filter.atTop (nhds 0) := by
    have hcont := ((dropLastCLM N).continuous.norm.tendsto (eLast N)).comp hx_dir
    rw [dropLastCLM_apply, dropLast_eLast, norm_zero] at hcont
    refine hcont.congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp hx_norm 1] with n hn
    have hpos : 0 < ‖x n‖ := zero_lt_one.trans_le hn
    simp [dropLast_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨R_γ, _, hR_γ⟩ :=
    (limsup_div_norm_le_zero_iff (by omega)).mp hγ_asymp (δ / 4) (by positivity)
  obtain ⟨M₀, hM₀⟩ := hγ_loc R_γ
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hγ_bd : ∀ y' : EuclideanSpace ℝ (Fin (N - 1)), γ y' ≤ M + (δ / 4) * ‖y'‖ := fun y' ↦ by
    by_cases hy' : R_γ ≤ ‖y'‖
    · linarith [hR_γ y' hy', hM_nonneg]
    · have h1 := (hM₀ y' (not_le.mp hy').le).trans (le_max_left M₀ 0)
      have h2 : 0 ≤ (δ / 4) * ‖y'‖ := mul_nonneg (by positivity) (norm_nonneg _)
      linarith
  obtain ⟨y₀, hy₀⟩ := hU_ne
  have h1_ev := (Metric.tendsto_nhds.mp hlast_ratio) (δ / 4) (by positivity)
  have h2_ev := (Metric.tendsto_nhds.mp hdrop_ratio) (δ / 4) (by positivity)
  have h3_ev := Filter.tendsto_atTop.mp hx_norm (max 1 (4 * (M + ‖y₀‖ + 1) / δ))
  filter_upwards [h1_ev, h2_ev, h3_ev] with n hn1 hn2 hn3
  have hx_pos : 0 < ‖x n‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hn3)
  rw [Real.dist_eq] at hn1 hn2; rw [sub_zero] at hn2
  have hlast_low : (1 - δ / 4) * ‖x n‖ ≤ lastCoord (x n) := by
    have hlt : 1 - δ / 4 < lastCoord (x n) / ‖x n‖ := by linarith [(abs_lt.mp hn1).1]
    nlinarith [(lt_div_iff₀ hx_pos).mp hlt]
  have hlast_up : lastCoord (x n) ≤ (1 + δ / 4) * ‖x n‖ := by
    have hlt : lastCoord (x n) / ‖x n‖ < 1 + δ / 4 := by linarith [(abs_lt.mp hn1).2]
    nlinarith [(div_lt_iff₀ hx_pos).mp hlt]
  have hlast_pos : 0 < lastCoord (x n) := by nlinarith only [hlast_low, hδ_le_half, hx_pos]
  have hdrop_up : ‖dropLast (x n)‖ ≤ (δ / 4) * ‖x n‖ := by
    have hlt : ‖dropLast (x n)‖ / ‖x n‖ < δ / 4 := by linarith [(abs_lt.mp hn2).2]
    nlinarith [(div_lt_iff₀ hx_pos).mp hlt]
  have hM_up : M ≤ (δ / 4) * ‖x n‖ := by
    have h2 := (div_le_iff₀' hδ_pos).mp ((le_max_right _ _).trans hn3)
    nlinarith only [h2, norm_nonneg y₀, hδ_pos]
  have hy₀_up : ‖y₀‖ ≤ (δ / 4) * ‖x n‖ := by
    have h2 := (div_le_iff₀' hδ_pos).mp ((le_max_right _ _).trans hn3)
    nlinarith only [h2, hM_nonneg, hδ_pos]
  have hinf_up : Metric.infDist (x n) U ≤ ‖x n‖ + ‖y₀‖ :=
    ((Metric.infDist_le_dist_of_mem hy₀).trans_eq (dist_eq_norm _ _)).trans (norm_sub_le _ _)
  have hinf_low : (1 - δ) * ‖x n‖ ≤ Metric.infDist (x n) U := by
    refine (Metric.le_infDist ⟨y₀, hy₀⟩).mpr fun y hy ↦ ?_
    rw [dist_eq_norm]
    by_cases hy_drop : 2 * ‖x n‖ ≤ ‖dropLast y‖
    · have h1 : ‖dropLast y‖ - ‖dropLast (x n)‖ ≤ ‖dropLast (x n) - dropLast y‖ := by
        rw [norm_sub_rev]
        have htri : ‖dropLast y‖ ≤ ‖dropLast y - dropLast (x n)‖ + ‖dropLast (x n)‖ := by
          simpa [sub_add_cancel] using norm_add_le (dropLast y - dropLast (x n)) (dropLast (x n))
        linarith
      have h2 : ‖dropLast (x n) - dropLast y‖ ≤ ‖x n - y‖ := by
        rw [← dropLast_sub]; exact norm_dropLast_le hNpos _
      nlinarith only [hy_drop, hdrop_up, h1, h2, hδ_pos, hδ_le_half, hx_pos]
    · have hy_last : lastCoord y ≤ (3 * δ / 4) * ‖x n‖ := by
        nlinarith only [mem_subgraph_iff.mp (hU hy), hγ_bd (dropLast y),
          not_le.mp hy_drop, hM_up, hδ_pos]
      have h3 : lastCoord (x n) - lastCoord y ≤ ‖x n - y‖ := by
        rw [← lastCoord_sub]; exact (le_abs_self _).trans (abs_lastCoord_le hNpos _)
      nlinarith only [hlast_low, hy_last, h3]
  have hinf_nonneg : 0 ≤ Metric.infDist (x n) U := Metric.infDist_nonneg
  have hratio_up : Metric.infDist (x n) U / lastCoord (x n) ≤ 1 + ε / 2 := by
    have h1 : Metric.infDist (x n) U ≤ (1 + δ / 4) * ‖x n‖ := by linarith
    have h2 : (1 + δ / 4) * ‖x n‖ / ((1 - δ / 4) * ‖x n‖) = (1 + δ / 4) / (1 - δ / 4) := by
      field_simp [hx_pos.ne']
    have h3 : (1 + δ / 4) / (1 - δ / 4) ≤ 1 + ε / 2 := by
      rw [div_le_iff₀ (by linarith [hδ_le_half])]
      nlinarith only [min_le_left (ε / 4) (1 / 2), hδ_le_half, hδ_pos, hε]
    have hden_pos : 0 < (1 - δ / 4) * ‖x n‖ := by nlinarith only [hδ_le_half, hx_pos]
    have h4 : Metric.infDist (x n) U / lastCoord (x n) ≤
        (1 + δ / 4) * ‖x n‖ / ((1 - δ / 4) * ‖x n‖) :=
      div_le_div₀ (by positivity) h1 hden_pos hlast_low
    linarith
  have hratio_low : 1 - ε / 2 ≤ Metric.infDist (x n) U / lastCoord (x n) := by
    have h1 : (1 - δ) * ‖x n‖ / ((1 + δ / 4) * ‖x n‖) ≤
        Metric.infDist (x n) U / lastCoord (x n) :=
      div_le_div₀ hinf_nonneg hinf_low hlast_pos hlast_up
    have h2 : (1 - δ) * ‖x n‖ / ((1 + δ / 4) * ‖x n‖) = (1 - δ) / (1 + δ / 4) := by
      field_simp [hx_pos.ne']
    have h3 : 1 - ε / 2 ≤ (1 - δ) / (1 + δ / 4) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [min_le_left (ε / 4) (1 / 2), hδ_le_half, hδ_pos, hε]
    linarith
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith, by linarith⟩

end SublinearGrowth

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Unbounded sublinear witness $\gamma(x') = \sqrt{1 + \|x'\|}$ on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def sqrtOneAddNorm (x' : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (1 + ‖x'‖)

/-- Definitional unfolding of `EuclideanGeometry.sqrtOneAddNorm`. -/
theorem sqrtOneAddNorm_def (x' : EuclideanSpace ℝ (Fin 1)) :
    sqrtOneAddNorm x' = Real.sqrt (1 + ‖x'‖) := rfl

/-- `sqrtOneAddNorm` is continuous and hence locally essentially bounded. -/
theorem locallyEssBounded_sqrtOneAddNorm :
    LocallyEssBounded sqrtOneAddNorm (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  locallyEssBounded_of_continuous (by
    change Continuous (fun x' : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (1 + ‖x'‖))
    fun_prop)

/-- `sqrtOneAddNorm` is unbounded above on `EuclideanSpace ℝ (Fin 1)`. -/
theorem unbounded_sqrtOneAddNorm :
    ∀ C : ℝ, ∃ x' : EuclideanSpace ℝ (Fin 1), C < sqrtOneAddNorm x' := by
  intro C
  set r : ℝ := max C 0 ^ 2 + 1
  refine ⟨EuclideanSpace.single 0 r, ?_⟩
  rw [sqrtOneAddNorm_def, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have h2 : max C 0 < Real.sqrt (1 + r) := by
    rw [Real.lt_sqrt (le_max_right C 0)]
    dsimp [r]; linarith
  exact lt_of_le_of_lt (le_max_left C 0) h2

private lemma sqrtOneAddNorm_diff_sq_le (x' y' : EuclideanSpace ℝ (Fin 1)) :
    (sqrtOneAddNorm x' - sqrtOneAddNorm y') ^ 2 ≤ ‖x' - y'‖ := by
  suffices h : ∀ a b : EuclideanSpace ℝ (Fin 1), ‖b‖ ≤ ‖a‖ →
      (sqrtOneAddNorm a - sqrtOneAddNorm b) ^ 2 ≤ ‖a‖ - ‖b‖ by
    rcases le_total ‖y'‖ ‖x'‖ with hle | hle
    · exact (h x' y' hle).trans ((le_abs_self _).trans (abs_norm_sub_norm_le x' y'))
    · have h1 := h y' x' hle
      rw [show (sqrtOneAddNorm y' - sqrtOneAddNorm x') ^ 2 =
          (sqrtOneAddNorm x' - sqrtOneAddNorm y') ^ 2 by ring] at h1
      have h2 : ‖y'‖ - ‖x'‖ ≤ |‖x'‖ - ‖y'‖| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact h1.trans (h2.trans (abs_norm_sub_norm_le x' y'))
  intro a b hab
  have ha : 0 ≤ ‖a‖ := norm_nonneg _
  have hb : 0 ≤ ‖b‖ := norm_nonneg _
  rw [sqrtOneAddNorm_def, sqrtOneAddNorm_def, sub_sq,
    Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hprod : 1 + ‖b‖ ≤ Real.sqrt (1 + ‖a‖) * Real.sqrt (1 + ‖b‖) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  linarith

/-- `sqrtOneAddNorm` satisfies `IsVanishingGlobalMean`. -/
theorem isVanishingGlobalMean_sqrtOneAddNorm : IsVanishingGlobalMean sqrtOneAddNorm := by
  intro ε hε
  refine ⟨1 / ε ^ 2 + 1, by positivity, fun x' y' hxy ↦ ?_⟩
  have hdiff_sq := sqrtOneAddNorm_diff_sq_le x' y'
  have hxy_ge : 1 / ε ^ 2 ≤ ‖x' - y'‖ := by linarith
  have hxy_pos : 0 < ‖x' - y'‖ := lt_of_lt_of_le (by positivity) hxy_ge
  have hmul : ‖x' - y'‖ ≤ ε ^ 2 * ‖x' - y'‖ ^ 2 := by
    have h1 : 1 ≤ ε ^ 2 * ‖x' - y'‖ := (div_le_iff₀' (by positivity)).mp hxy_ge
    nlinarith only [h1, hxy_pos]
  have hsq : |sqrtOneAddNorm x' - sqrtOneAddNorm y'| ^ 2 ≤ (ε * ‖x' - y'‖) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact hdiff_sq.trans hmul
  have hnonneg : 0 ≤ ε * ‖x' - y'‖ := mul_nonneg hε.le hxy_pos.le
  nlinarith only [hsq, abs_nonneg (sqrtOneAddNorm x' - sqrtOneAddNorm y'), hnonneg]

/-- Non-vacuity witness: the subgraph of `sqrtOneAddNorm` in `EuclideanSpace ℝ (Fin 2)` satisfies
`HasAsympNonposOpening`. -/
theorem hasAsympNonposOpening_subgraph_sqrtOneAddNorm :
    HasAsympNonposOpening (subgraph (N := 2) sqrtOneAddNorm) :=
  hasAsympNonposOpening_subgraph (le_refl 2) isVanishingGlobalMean_sqrtOneAddNorm

/-- Sharpness witness: `fun x' : EuclideanSpace ℝ (Fin 1) ↦ ‖x'‖` does NOT satisfy
`IsVanishingGlobalMean`. -/
theorem not_isVanishingGlobalMean_norm :
    ¬ IsVanishingGlobalMean (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ‖x'‖) := by
  rw [isVanishingGlobalMean_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun L hL ↦ ⟨EuclideanSpace.single 0 L, 0, ?_, ?_⟩⟩
  · simp [PiLp.norm_single, Real.norm_of_nonneg hL.le]
  · simp [PiLp.norm_single, Real.norm_of_nonneg hL.le, abs_of_pos hL]
    linarith

/-- Sharpness witness: the subgraph of `fun x' : EuclideanSpace ℝ (Fin 1) ↦ ‖x'‖` in
`EuclideanSpace ℝ (Fin 2)` equals `planarVCone` and therefore fails `HasAsympNonposOpening`. -/
theorem not_hasAsympNonposOpening_subgraph_norm :
    ¬ HasAsympNonposOpening (subgraph (N := 2) (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ‖x'‖)) := by
  have heq : subgraph (N := 2) (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ‖x'‖) = planarVCone := by
    ext p
    rw [mem_subgraph_iff, mem_planarVCone_iff, lastCoord_of_pos (by norm_num)]
    have hnorm : ‖dropLast p‖ = |p 0| := by
      have hsq : ‖dropLast p‖ ^ 2 = |p 0| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        simp [dropLast_apply, sq_abs]
      nlinarith only [hsq, norm_nonneg (dropLast p), abs_nonneg (p 0)]
    rw [hnorm]; rfl
  rw [heq]
  exact not_hasAsympNonposOpening_planarVCone

end Witnesses

end EuclideanGeometry
