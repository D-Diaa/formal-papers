module

public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous

/-!
# Coordinate Inclusions and Segre Embeddings of Complex Projective Spaces

Finite-dimensional complex projective space `ComplexProjectiveSpace n` ($\mathbb{CP}^n$) is modeled
as the circle quotient of the unit sphere $S^{2n+1} \subset \mathbb{C}^{n+1}$
(`TauCeti.ComplexProjectiveSpace`). Skeletal inclusions $\mathbb{CP}^m \hookrightarrow
\mathbb{CP}^n$ ($m \le n$) arise by zero-padding homogeneous coordinates, while external tensor
products of tautological complex line bundles over $\mathbb{CP}^m \times \mathbb{CP}^n$ are
classified geometrically by the Segre outer-product embedding
$\sigma_{m,n} : \mathbb{CP}^m \times \mathbb{CP}^n \to \mathbb{CP}^{mn + m + n}$.

## Main declarations

- `PaperLib.ComplexProjectiveSpace.coordLinearIsometry`,
  `PaperLib.ComplexProjectiveSpace.coordSphereMap`,
  `PaperLib.ComplexProjectiveSpace.coordInclusion`,
  `PaperLib.ComplexProjectiveSpace.coordInclusionContinuousMap`: zero-padded $\mathbb{C}$-linear
  isometry $\mathbb{C}^{m+1} \to \mathbb{C}^{n+1}$ ($m \le n$), sphere map, and projective
  inclusion $\iota_{m,n}$.
- `PaperLib.ComplexProjectiveSpace.segreIndex`,
  `PaperLib.ComplexProjectiveSpace.segreEuclidean`,
  `PaperLib.ComplexProjectiveSpace.segreSphere`,
  `PaperLib.ComplexProjectiveSpace.segre`,
  `PaperLib.ComplexProjectiveSpace.segreContinuousMap`: lexicographic index equivalence, Euclidean
  outer product $\Sigma_{m,n}$, sphere restriction, and projective Segre map $\sigma_{m,n}$.
- `PaperLib.ComplexProjectiveSpace.IsSegreDecomposable`,
  `PaperLib.ComplexProjectiveSpace.segreQuadricLocus`: homogeneous $2 \times 2$ Segre Plücker
  equations and their descended quadric locus in $\mathbb{CP}^{mn + m + n}$.
- `PaperLib.ComplexProjectiveSpace.segreSliceLeft`,
  `PaperLib.ComplexProjectiveSpace.segreSliceRight`,
  `PaperLib.ComplexProjectiveSpace.castHomeomorph`: basepoint Segre slice maps and
  dimension-transport homeomorphism.
- `PaperLib.ComplexProjectiveSpace.isClosedEmbedding_coordInclusion`,
  `PaperLib.ComplexProjectiveSpace.mem_range_coordInclusion_iff`,
  `PaperLib.ComplexProjectiveSpace.isClosedEmbedding_segre`,
  `PaperLib.ComplexProjectiveSpace.range_segre_eq_segreQuadricLocus`,
  `PaperLib.ComplexProjectiveSpace.segreHomeomorphQuadricLocus`,
  `PaperLib.ComplexProjectiveSpace.segreDiagPoint`: closed embeddings, exact image descriptions,
  quadric homeomorphism, and normalized diagonal non-surjectivity witness.

## References

- R. Hartshorne, *Algebraic Geometry*, Springer, 1977, doi:10.1007/978-1-4757-3849-0.
- P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1994 (original 1978),
  doi:10.1002/9781118032527.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002.
-/

public section

noncomputable section

open Metric Set Topology

namespace PaperLib.ComplexProjectiveSpace

open TauCeti TauCeti.ComplexProjectiveSpace

section CoordInclusion

/-- Zero-padded $\mathbb{C}$-linear isometry $E_{m,n} : \mathbb{C}^{m+1} \to \mathbb{C}^{n+1}$
for $m \le n$, sending $v$ to $v_j$ for $j \le m$ and $0$ for $j > m$. -/
def coordLinearIsometry {m n : ℕ} (hmn : m ≤ n) :
    EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.succ_le_succ hmn))

/-- Explicit unfolding formula for `coordLinearIsometry`. -/
theorem coordLinearIsometry_def {m n : ℕ} (hmn : m ≤ n) :
    coordLinearIsometry hmn =
      LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.succ_le_succ hmn)) := (rfl)

/-- Coordinate formula for `coordLinearIsometry hmn`: keeps indices `j ≤ m` and pads with `0`. -/
theorem coordLinearIsometry_apply {m n : ℕ} (hmn : m ≤ n)
    (v : EuclideanSpace ℂ (Fin (m + 1))) (j : Fin (n + 1)) :
    coordLinearIsometry hmn v j =
      if h : (j : ℕ) ≤ m then v ⟨j, Nat.lt_succ_of_le h⟩ else 0 := by
  rw [coordLinearIsometry_def, LinearIsometry.piLpExtendByZero_castLEEmb_apply]
  by_cases hj : (j : ℕ) ≤ m
  · rw [dite_eq_left (Nat.lt_succ_of_le hj), dite_eq_left hj]
  · rw [dite_eq_right (by omega), dite_eq_right hj]

/-- For `(j : ℕ) ≤ m`, `coordLinearIsometry hmn v j` equals `v ⟨j, _⟩`. -/
@[simp, grind =]
theorem coordLinearIsometry_apply_of_le {m n : ℕ} (hmn : m ≤ n)
    (v : EuclideanSpace ℂ (Fin (m + 1))) {j : Fin (n + 1)} (hj : (j : ℕ) ≤ m) :
    coordLinearIsometry hmn v j = v ⟨j, Nat.lt_succ_of_le hj⟩ := by
  rw [coordLinearIsometry_apply, dite_eq_left hj]

/-- For `m < (j : ℕ)`, `coordLinearIsometry hmn v j` vanishes. -/
@[simp, grind =]
theorem coordLinearIsometry_apply_of_gt {m n : ℕ} (hmn : m ≤ n)
    (v : EuclideanSpace ℂ (Fin (m + 1))) {j : Fin (n + 1)} (hj : m < (j : ℕ)) :
    coordLinearIsometry hmn v j = 0 := by
  rw [coordLinearIsometry_apply, dite_eq_right (by omega)]

/-- Evaluating `coordLinearIsometry hmn v` at `Fin.castLE _ i` recovers `v i`. -/
@[simp, grind =]
theorem coordLinearIsometry_apply_castLE {m n : ℕ} (hmn : m ≤ n)
    (v : EuclideanSpace ℂ (Fin (m + 1))) (i : Fin (m + 1)) :
    coordLinearIsometry hmn v (Fin.castLE (Nat.succ_le_succ hmn) i) = v i :=
  LinearIsometry.piLpExtendByZero_apply_apply (Fin.castLEEmb (Nat.succ_le_succ hmn)) v i

/-- At $m = n$, `coordLinearIsometry (le_refl n)` is the identity linear isometry. -/
@[simp, grind =]
theorem coordLinearIsometry_refl (n : ℕ) :
    coordLinearIsometry (le_refl n) = LinearIsometry.id := by
  ext v j; exact coordLinearIsometry_apply_of_le (le_refl n) v (Nat.le_of_lt_succ j.2)

/-- Functoriality of `coordLinearIsometry` on chains $m \le n \le k$. -/
@[simp, grind =]
theorem coordLinearIsometry_comp {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    (coordLinearIsometry hnk).comp (coordLinearIsometry hmn) =
      coordLinearIsometry (hmn.trans hnk) := by
  ext v j; rw [LinearIsometry.coe_comp, Function.comp_apply]
  by_cases hjm : (j : ℕ) ≤ m
  · rw [coordLinearIsometry_apply_of_le hnk _ (hjm.trans hmn),
      coordLinearIsometry_apply_of_le hmn v hjm,
      coordLinearIsometry_apply_of_le (hmn.trans hnk) v hjm]
  · rw [coordLinearIsometry_apply_of_gt (hmn.trans hnk) v (by omega)]
    by_cases hjn : (j : ℕ) ≤ n
    · rw [coordLinearIsometry_apply_of_le hnk _ hjn,
        coordLinearIsometry_apply_of_gt hmn v (Nat.lt_of_not_ge hjm)]
    · exact coordLinearIsometry_apply_of_gt hnk _ (by omega)

/-- `coordLinearIsometry hmn` fixes the `0`-th standard basis vector scaled by `c`. -/
@[simp, grind =]
theorem coordLinearIsometry_single_zero {m n : ℕ} (hmn : m ≤ n) (c : ℂ) :
    coordLinearIsometry hmn (EuclideanSpace.single 0 c) = EuclideanSpace.single 0 c :=
  LinearIsometry.piLpExtendByZero_apply_single (Fin.castLEEmb (Nat.succ_le_succ hmn)) 0 c

/-- Unit-sphere restriction $S^{2m+1} \to S^{2n+1}$ of `coordLinearIsometry hmn`. -/
def coordSphereMap {m n : ℕ} (hmn : m ≤ n) :
    sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  (coordLinearIsometry hmn).unitSphereMap

/-- Explicit unfolding formula for `coordSphereMap`. -/
theorem coordSphereMap_def {m n : ℕ} (hmn : m ≤ n) :
    coordSphereMap hmn = (coordLinearIsometry hmn).unitSphereMap := (rfl)

/-- Coercing `coordSphereMap hmn v` to Euclidean space gives `coordLinearIsometry hmn v.1`. -/
@[simp, grind =]
theorem coe_coordSphereMap_apply {m n : ℕ} (hmn : m ≤ n)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    (coordSphereMap hmn v : EuclideanSpace ℂ (Fin (n + 1))) = coordLinearIsometry hmn v.1 :=
  LinearIsometry.coe_unitSphereMap_apply (coordLinearIsometry hmn) v

/-- $S^1$-equivariance of `coordSphereMap hmn`. -/
@[simp, grind =]
theorem coordSphereMap_smul {m n : ℕ} (hmn : m ≤ n) (c : sphere (0 : ℂ) 1)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    coordSphereMap hmn (c • v) = c • coordSphereMap hmn v :=
  Subtype.ext <| by simp [Sphere.coe_sphere_smul]

/-- Continuity of `coordSphereMap hmn`. -/
@[fun_prop]
theorem continuous_coordSphereMap {m n : ℕ} (hmn : m ≤ n) : Continuous (coordSphereMap hmn) :=
  (coordLinearIsometry hmn).continuous_unitSphereMap

/-- Projective coordinate inclusion $\iota_{m,n} : \mathbb{CP}^m \to \mathbb{CP}^n$ for $m \le n$,
descending `coordSphereMap hmn` to circle orbits. -/
def coordInclusion {m n : ℕ} (hmn : m ≤ n) :
    ComplexProjectiveSpace m → ComplexProjectiveSpace n :=
  ComplexProjectiveSpace.lift m (fun v ↦ mk n (coordSphereMap hmn v)) fun c v ↦ by
    rw [coordSphereMap_smul, mk_smul]

/-- Explicit quotient-lift unfolding for `coordInclusion`. -/
theorem coordInclusion_def {m n : ℕ} (hmn : m ≤ n) :
    coordInclusion hmn =
      ComplexProjectiveSpace.lift m (fun v ↦ mk n (coordSphereMap hmn v)) (fun c v ↦ by
        rw [coordSphereMap_smul, mk_smul]) := (rfl)

/-- Action of `coordInclusion hmn` on a unit-sphere representative `mk m v`. -/
@[simp, grind =]
theorem coordInclusion_mk {m n : ℕ} (hmn : m ≤ n)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    coordInclusion hmn (mk m v) = mk n (coordSphereMap hmn v) :=
  ComplexProjectiveSpace.lift_mk m _ _ v

/-- The projective coordinate inclusion $\iota_{m,n} : \mathbb{CP}^m \to \mathbb{CP}^n$ is
continuous. -/
@[fun_prop]
theorem continuous_coordInclusion {m n : ℕ} (hmn : m ≤ n) : Continuous (coordInclusion hmn) :=
  (isOpenQuotientMap_mk m).isQuotientMap.continuous_iff.2 <|
    ((continuous_mk n).comp (continuous_coordSphereMap hmn)).congr fun v ↦
      (coordInclusion_mk hmn v).symm

/-- Bundled continuous map $C(\mathbb{CP}^m, \mathbb{CP}^n)$ for $\iota_{m,n}$. -/
def coordInclusionContinuousMap {m n : ℕ} (hmn : m ≤ n) :
    C(ComplexProjectiveSpace m, ComplexProjectiveSpace n) :=
  ⟨coordInclusion hmn, continuous_coordInclusion hmn⟩

/-- Explicit unfolding formula for `coordInclusionContinuousMap`. -/
theorem coordInclusionContinuousMap_def {m n : ℕ} (hmn : m ≤ n) :
    coordInclusionContinuousMap hmn = ⟨coordInclusion hmn, continuous_coordInclusion hmn⟩ := (rfl)

/-- Evaluation formula for `coordInclusionContinuousMap hmn`. -/
@[simp, grind =]
theorem coordInclusionContinuousMap_apply {m n : ℕ} (hmn : m ≤ n) (p : ComplexProjectiveSpace m) :
    coordInclusionContinuousMap hmn p = coordInclusion hmn p := (rfl)

/-- At $m = n$, $\iota_{n,n}$ is the identity map on $\mathbb{CP}^n$. -/
@[simp, grind =]
theorem coordInclusion_refl (n : ℕ) : coordInclusion (le_refl n) = id := by
  funext p; induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [coordInclusion_mk]; exact congrArg (mk n) (Subtype.ext (by simp))

/-- Projective coordinate inclusions compose functorially:
$\iota_{n,k} \circ \iota_{m,n} = \iota_{m,k}$ for $m \le n \le k$. -/
@[simp, grind =]
theorem coordInclusion_comp {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    coordInclusion hnk ∘ coordInclusion hmn = coordInclusion (hmn.trans hnk) := by
  funext p; induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  simp only [Function.comp_apply, coordInclusion_mk]; refine congrArg (mk k) (Subtype.ext ?_)
  rw [coe_coordSphereMap_apply, coe_coordSphereMap_apply, coe_coordSphereMap_apply]
  exact DFunLike.congr_fun (coordLinearIsometry_comp hmn hnk) v.1

/-- Pointwise composition law $\iota_{n,k}(\iota_{m,n}(p)) = \iota_{m,k}(p)$. -/
@[simp, grind =]
theorem coordInclusion_comp_apply {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k)
    (p : ComplexProjectiveSpace m) :
    coordInclusion hnk (coordInclusion hmn p) = coordInclusion (hmn.trans hnk) p :=
  congrFun (coordInclusion_comp hmn hnk) p

/-- The coordinate inclusion $\iota_{m,n}$ preserves the canonical basepoint $[e_0]$. -/
@[simp, grind =]
theorem coordInclusion_basePoint {m n : ℕ} (hmn : m ≤ n) :
    coordInclusion hmn (basePoint m) = basePoint n := by
  rw [basePoint_def, basePoint_def, coordInclusion_mk]; refine congrArg (mk n) (Subtype.ext ?_)
  rw [coe_coordSphereMap_apply]; exact coordLinearIsometry_single_zero hmn 1

end CoordInclusion

section SegreMaps

/-- Lexicographic index equivalence $\mathrm{Fin}(m + 1) \times \mathrm{Fin}(n + 1) \simeq
\mathrm{Fin}(mn + m + n + 1)$ sending $(i, j)$ to $i(n + 1) + j$. -/
def segreIndex (m n : ℕ) : Fin (m + 1) × Fin (n + 1) ≃ Fin (m * n + m + n + 1) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- Explicit unfolding formula for `segreIndex`. -/
theorem segreIndex_def (m n : ℕ) :
    segreIndex m n = finProdFinEquiv.trans (finCongr (by ring)) := (rfl)

/-- The natural-number value of `segreIndex m n (i, j)` is $i (n + 1) + j$. -/
theorem val_segreIndex (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreIndex m n (i, j) : ℕ) = (i : ℕ) * (n + 1) + (j : ℕ) := by
  simp only [segreIndex, Equiv.trans_apply, finProdFinEquiv, Equiv.coe_fn_mk,
    finCongr_apply, Fin.val_cast]; ring

/-- The lexicographic Segre index sends `(0, 0)` to `0`. -/
@[simp, grind =]
theorem segreIndex_zero_zero (m n : ℕ) : segreIndex m n (0, 0) = 0 := by
  apply Fin.ext; simp [val_segreIndex]

/-- Euclidean Segre outer-product map $\Sigma_{m,n} : \mathbb{C}^{m+1} \to \mathbb{C}^{n+1} \to
\mathbb{C}^{mn + m + n + 1}$, whose coordinate at `segreIndex m n (i, j)` equals $v_i w_j$. -/
def segreEuclidean (m n : ℕ) (v : EuclideanSpace ℂ (Fin (m + 1)))
    (w : EuclideanSpace ℂ (Fin (n + 1))) : EuclideanSpace ℂ (Fin (m * n + m + n + 1)) :=
  WithLp.toLp 2 fun k ↦ v ((segreIndex m n).symm k).1 * w ((segreIndex m n).symm k).2

/-- Explicit unfolding formula for `segreEuclidean`. -/
theorem segreEuclidean_def (m n : ℕ) (v : EuclideanSpace ℂ (Fin (m + 1)))
    (w : EuclideanSpace ℂ (Fin (n + 1))) :
    segreEuclidean m n v w =
      WithLp.toLp 2 fun k ↦ v ((segreIndex m n).symm k).1 * w ((segreIndex m n).symm k).2 := (rfl)

/-- The coordinate of `segreEuclidean m n v w` at `segreIndex m n (i, j)` is `v i * w j`. -/
@[simp, grind =]
theorem segreEuclidean_apply_segreIndex (m n : ℕ)
    (v : EuclideanSpace ℂ (Fin (m + 1))) (w : EuclideanSpace ℂ (Fin (n + 1)))
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    segreEuclidean m n v w (segreIndex m n (i, j)) = v i * w j := by simp [segreEuclidean]

/-- Squared $\ell^2$-norm multiplicativity:
$\lVert \Sigma_{m,n}(v, w) \rVert^2 = \lVert v \rVert^2 \lVert w \rVert^2$. -/
theorem norm_segreEuclidean_sq (m n : ℕ)
    (v : EuclideanSpace ℂ (Fin (m + 1))) (w : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖segreEuclidean m n v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← (segreIndex m n).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖segreEuclidean m n v w (segreIndex m n (i, j))‖ ^ 2 = ‖v i‖ ^ 2 * ‖w j‖ ^ 2
  rw [segreEuclidean_apply_segreIndex, norm_mul, mul_pow]

/-- $\ell^2$-norm multiplicativity:
$\lVert \Sigma_{m,n}(v, w) \rVert = \lVert v \rVert \, \lVert w \rVert$. -/
@[simp, grind =]
theorem norm_segreEuclidean (m n : ℕ)
    (v : EuclideanSpace ℂ (Fin (m + 1))) (w : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖segreEuclidean m n v w‖ = ‖v‖ * ‖w‖ := by
  have hsq := norm_segreEuclidean_sq m n v w
  have hnn : 0 ≤ ‖v‖ * ‖w‖ := mul_nonneg (norm_nonneg v) (norm_nonneg w)
  nlinarith [norm_nonneg (segreEuclidean m n v w),
    sq_nonneg (‖segreEuclidean m n v w‖ - ‖v‖ * ‖w‖)]

/-- Left scalar homogeneity: $\Sigma_{m,n}(c v, w) = c \, \Sigma_{m,n}(v, w)$. -/
@[simp, grind =]
theorem segreEuclidean_smul_left (m n : ℕ) (c : ℂ)
    (v : EuclideanSpace ℂ (Fin (m + 1))) (w : EuclideanSpace ℂ (Fin (n + 1))) :
    segreEuclidean m n (c • v) w = c • segreEuclidean m n v w := by
  ext k; simp [segreEuclidean, mul_assoc]

/-- Right scalar homogeneity: $\Sigma_{m,n}(v, c w) = c \, \Sigma_{m,n}(v, w)$. -/
@[simp, grind =]
theorem segreEuclidean_smul_right (m n : ℕ) (c : ℂ)
    (v : EuclideanSpace ℂ (Fin (m + 1))) (w : EuclideanSpace ℂ (Fin (n + 1))) :
    segreEuclidean m n v (c • w) = c • segreEuclidean m n v w := by
  ext k; simp [segreEuclidean, mul_left_comm]

/-- Joint continuity of `segreEuclidean` on $\mathbb{C}^{m+1} \times \mathbb{C}^{n+1}$. -/
@[fun_prop]
theorem continuous_segreEuclidean (m n : ℕ) :
    Continuous (fun vw : EuclideanSpace ℂ (Fin (m + 1)) × EuclideanSpace ℂ (Fin (n + 1)) ↦
      segreEuclidean m n vw.1 vw.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  exact ((PiLp.continuous_apply 2 _ ((segreIndex m n).symm k).1).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 _ ((segreIndex m n).symm k).2).comp continuous_snd)

/-- Unit-sphere restriction $S^{2m+1} \to S^{2n+1} \to S^{2(mn + m + n) + 1}$ of
`segreEuclidean`. -/
def segreSphere (m n : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin (m * n + m + n + 1))) 1 :=
  ⟨segreEuclidean m n v.1 w.1, by
    rw [mem_sphere_zero_iff_norm, norm_segreEuclidean,
      mem_sphere_zero_iff_norm.1 v.2, mem_sphere_zero_iff_norm.1 w.2, mul_one]⟩

/-- Explicit unfolding formula for `segreSphere`. -/
theorem segreSphere_def (m n : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    segreSphere m n v w = ⟨segreEuclidean m n v.1 w.1, by
      rw [mem_sphere_zero_iff_norm, norm_segreEuclidean,
        mem_sphere_zero_iff_norm.1 v.2, mem_sphere_zero_iff_norm.1 w.2, mul_one]⟩ := (rfl)

/-- Coercing `segreSphere m n v w` to Euclidean space gives `segreEuclidean m n v.1 w.1`. -/
@[simp, grind =]
theorem coe_segreSphere_apply (m n : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (segreSphere m n v w : EuclideanSpace ℂ (Fin (m * n + m + n + 1))) =
      segreEuclidean m n v.1 w.1 := (rfl)

/-- Left $S^1$-equivariance of `segreSphere m n`. -/
@[simp, grind =]
theorem segreSphere_smul_left (m n : ℕ) (c : sphere (0 : ℂ) 1)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    segreSphere m n (c • v) w = c • segreSphere m n v w :=
  Subtype.ext (segreEuclidean_smul_left m n c.1 v.1 w.1)

/-- Right $S^1$-equivariance of `segreSphere m n`. -/
@[simp, grind =]
theorem segreSphere_smul_right (m n : ℕ) (c : sphere (0 : ℂ) 1)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    segreSphere m n v (c • w) = c • segreSphere m n v w :=
  Subtype.ext (segreEuclidean_smul_right m n c.1 v.1 w.1)

/-- Joint continuity of `segreSphere m n`. -/
@[fun_prop]
theorem continuous_segreSphere (m n : ℕ) :
    Continuous (fun vw : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 ×
        sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ segreSphere m n vw.1 vw.2) :=
  Continuous.subtype_mk ((continuous_segreEuclidean m n).comp
    (continuous_subtype_val.prodMap continuous_subtype_val)) _

/-- Projective Segre map $\sigma_{m,n} : \mathbb{CP}^m \times \mathbb{CP}^n \to
\mathbb{CP}^{mn + m + n}$, descending `segreSphere m n` along both $S^1$-quotient factors. -/
def segre (m n : ℕ) (pq : ComplexProjectiveSpace m × ComplexProjectiveSpace n) :
    ComplexProjectiveSpace (m * n + m + n) :=
  ComplexProjectiveSpace.lift m
    (fun v ↦ ComplexProjectiveSpace.lift n
      (fun w ↦ mk (m * n + m + n) (segreSphere m n v w))
      (fun c₂ w ↦ by rw [segreSphere_smul_right, mk_smul]) pq.2)
    (fun c₁ v ↦ by
      induction pq.2 using ComplexProjectiveSpace.inductionOn with
      | h w => simp only [ComplexProjectiveSpace.lift_mk, segreSphere_smul_left, mk_smul]) pq.1

/-- Explicit quotient-lift unfolding for `segre`. -/
theorem segre_def (m n : ℕ) (pq : ComplexProjectiveSpace m × ComplexProjectiveSpace n) :
    segre m n pq =
      ComplexProjectiveSpace.lift m
        (fun v ↦ ComplexProjectiveSpace.lift n
          (fun w ↦ mk (m * n + m + n) (segreSphere m n v w))
          (fun c₂ w ↦ by rw [segreSphere_smul_right, mk_smul]) pq.2)
        (fun c₁ v ↦ by
          induction pq.2 using ComplexProjectiveSpace.inductionOn with
          | h w => simp only [ComplexProjectiveSpace.lift_mk, segreSphere_smul_left, mk_smul])
        pq.1 := (rfl)

/-- Action of `segre m n` on unit-sphere representatives `(mk m v, mk n w)`. -/
@[simp, grind =]
theorem segre_mk (m n : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    segre m n (mk m v, mk n w) = mk (m * n + m + n) (segreSphere m n v w) := by
  rw [segre_def, ComplexProjectiveSpace.lift_mk, ComplexProjectiveSpace.lift_mk]

/-- The projective Segre map $\sigma_{m,n} : \mathbb{CP}^m \times \mathbb{CP}^n \to
\mathbb{CP}^{mn + m + n}$ is continuous. -/
@[fun_prop]
theorem continuous_segre (m n : ℕ) : Continuous (segre m n) := by
  have hq := ((isOpenQuotientMap_mk m).prodMap (isOpenQuotientMap_mk n)).isQuotientMap
  exact hq.continuous_iff.2 <|
    ((continuous_mk (m * n + m + n)).comp (continuous_segreSphere m n)).congr fun vw ↦
      (segre_mk m n vw.1 vw.2).symm

/-- Bundled continuous map $C(\mathbb{CP}^m \times \mathbb{CP}^n, \mathbb{CP}^{mn + m + n})$ for
$\sigma_{m,n}$. -/
def segreContinuousMap (m n : ℕ) :
    C(ComplexProjectiveSpace m × ComplexProjectiveSpace n,
      ComplexProjectiveSpace (m * n + m + n)) :=
  ⟨segre m n, continuous_segre m n⟩

/-- Explicit unfolding formula for `segreContinuousMap`. -/
theorem segreContinuousMap_def (m n : ℕ) :
    segreContinuousMap m n = ⟨segre m n, continuous_segre m n⟩ := (rfl)

/-- Evaluation formula for `segreContinuousMap m n`. -/
@[simp, grind =]
theorem segreContinuousMap_apply (m n : ℕ)
    (pq : ComplexProjectiveSpace m × ComplexProjectiveSpace n) :
    segreContinuousMap m n pq = segre m n pq := (rfl)

/-- The projective Segre map sends $([e_0], [e_0])$ to $[e_0]$. -/
@[simp, grind =]
theorem segre_basePoint (m n : ℕ) :
    segre m n (basePoint m, basePoint n) = basePoint (m * n + m + n) := by
  rw [basePoint_def, basePoint_def, basePoint_def, segre_mk]
  refine congrArg (mk (m * n + m + n)) (Subtype.ext ?_)
  ext k; obtain ⟨⟨i, j⟩, rfl⟩ := (segreIndex m n).surjective k
  change segreEuclidean m n (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    (segreIndex m n (i, j)) = EuclideanSpace.single 0 1 (segreIndex m n (i, j))
  rw [segreEuclidean_apply_segreIndex, PiLp.single_apply, PiLp.single_apply, PiLp.single_apply]
  by_cases hi : i = 0
  · subst hi; by_cases hj : j = 0
    · subst hj; simp [segreIndex_zero_zero]
    · have hne : segreIndex m n (0, j) ≠ 0 := by
        rw [← segreIndex_zero_zero m n]
        exact fun h ↦ hj (congrArg Prod.snd ((segreIndex m n).injective h))
      simp [hj, hne]
  · have hne : segreIndex m n (i, j) ≠ 0 := by
      rw [← segreIndex_zero_zero m n]
      exact fun h ↦ hi (congrArg Prod.fst ((segreIndex m n).injective h))
    simp [hi, hne]

end SegreMaps

section SegreQuadric

/-- Homogeneous Segre Plücker rank-one decomposability predicate on $\mathbb{C}^{mn + m + n + 1}$:
for all $i_1, i_2 \in \mathrm{Fin}(m + 1)$ and $j_1, j_2 \in \mathrm{Fin}(n + 1)$,
$z_{i_1, j_1} z_{i_2, j_2} = z_{i_1, j_2} z_{i_2, j_1}$. -/
def IsSegreDecomposable {m n : ℕ} (z : EuclideanSpace ℂ (Fin (m * n + m + n + 1))) : Prop :=
  ∀ i₁ i₂ : Fin (m + 1), ∀ j₁ j₂ : Fin (n + 1),
    z (segreIndex m n (i₁, j₁)) * z (segreIndex m n (i₂, j₂)) =
      z (segreIndex m n (i₁, j₂)) * z (segreIndex m n (i₂, j₁))

/-- Explicit Plücker characterization of `IsSegreDecomposable`. -/
@[grind =]
theorem isSegreDecomposable_iff {m n : ℕ} {z : EuclideanSpace ℂ (Fin (m * n + m + n + 1))} :
    IsSegreDecomposable z ↔
      ∀ i₁ i₂ : Fin (m + 1), ∀ j₁ j₂ : Fin (n + 1),
        z (segreIndex m n (i₁, j₁)) * z (segreIndex m n (i₂, j₂)) =
          z (segreIndex m n (i₁, j₂)) * z (segreIndex m n (i₂, j₁)) := Iff.rfl

/-- Every Segre outer product $\Sigma_{m,n}(v, w)$ is rank-one decomposable. -/
theorem isSegreDecomposable_segreEuclidean (m n : ℕ)
    (v : EuclideanSpace ℂ (Fin (m + 1))) (w : EuclideanSpace ℂ (Fin (n + 1))) :
    IsSegreDecomposable (segreEuclidean m n v w) := by
  intro i₁ i₂ j₁ j₂; simp only [segreEuclidean_apply_segreIndex]; ring

/-- Rank-one decomposability is preserved under complex scalar multiplication. -/
theorem isSegreDecomposable_smul {m n : ℕ} (c : ℂ)
    {z : EuclideanSpace ℂ (Fin (m * n + m + n + 1))} (hz : IsSegreDecomposable z) :
    IsSegreDecomposable (c • z) := by
  intro i₁ i₂ j₁ j₂; simp only [PiLp.smul_apply, smul_eq_mul]
  calc
    (c * z (segreIndex m n (i₁, j₁))) * (c * z (segreIndex m n (i₂, j₂))) =
        (c * c) * (z (segreIndex m n (i₁, j₁)) * z (segreIndex m n (i₂, j₂))) := by ring
    _ = (c * c) * (z (segreIndex m n (i₁, j₂)) * z (segreIndex m n (i₂, j₁))) := by
        rw [hz i₁ i₂ j₁ j₂]
    _ = (c * z (segreIndex m n (i₁, j₂))) * (c * z (segreIndex m n (i₂, j₁))) := by ring

/-- Nonzero complex scalar multiples preserve `IsSegreDecomposable` in both directions. -/
@[grind =]
theorem isSegreDecomposable_smul_iff {m n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (z : EuclideanSpace ℂ (Fin (m * n + m + n + 1))) :
    IsSegreDecomposable (c • z) ↔ IsSegreDecomposable z :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using isSegreDecomposable_smul c⁻¹ h,
    isSegreDecomposable_smul c⟩

/-- The Segre quadric locus in $\mathbb{CP}^{mn + m + n}$, obtained by descending the
$S^1$-invariant Plücker rank-one predicate `IsSegreDecomposable` from the unit sphere. -/
def segreQuadricLocus (m n : ℕ) : Set (ComplexProjectiveSpace (m * n + m + n)) :=
  {p | ComplexProjectiveSpace.lift (m * n + m + n)
    (fun z ↦ IsSegreDecomposable (m := m) (n := n) z.1)
    (fun c z ↦ propext <| by
      rw [Sphere.coe_sphere_smul,
        isSegreDecomposable_smul_iff (ne_zero_of_mem_unit_sphere c)]) p}

/-- Explicit unfolding formula for `segreQuadricLocus`. -/
theorem segreQuadricLocus_def (m n : ℕ) :
    segreQuadricLocus m n =
      {p | ComplexProjectiveSpace.lift (m * n + m + n)
        (fun z ↦ IsSegreDecomposable (m := m) (n := n) z.1)
        (fun c z ↦ propext <| by
          rw [Sphere.coe_sphere_smul,
            isSegreDecomposable_smul_iff (ne_zero_of_mem_unit_sphere c)]) p} := (rfl)

/-- Unit-sphere representatives lie in `segreQuadricLocus m n` iff they satisfy
`IsSegreDecomposable`. -/
@[simp, grind =]
theorem mk_mem_segreQuadricLocus_iff (m n : ℕ)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (m * n + m + n + 1))) 1) :
    mk (m * n + m + n) z ∈ segreQuadricLocus m n ↔
      IsSegreDecomposable (m := m) (n := n) z.1 := by
  rw [segreQuadricLocus_def, Set.mem_ofPred_eq, ComplexProjectiveSpace.lift_mk]

end SegreQuadric

section BasepointSlices

/-- Right-basepoint slice map $p \mapsto \sigma_{m,n}(p, [e_0])$ from $\mathbb{CP}^m$ into
$\mathbb{CP}^{mn + m + n}$. -/
def segreSliceLeft (m n : ℕ) (p : ComplexProjectiveSpace m) :
    ComplexProjectiveSpace (m * n + m + n) := segre m n (p, basePoint n)

/-- Evaluation formula for `segreSliceLeft m n`. -/
@[simp, grind =]
theorem segreSliceLeft_apply (m n : ℕ) (p : ComplexProjectiveSpace m) :
    segreSliceLeft m n p = segre m n (p, basePoint n) := (rfl)

/-- Left-basepoint slice map $q \mapsto \sigma_{m,n}([e_0], q)$ from $\mathbb{CP}^n$ into
$\mathbb{CP}^{mn + m + n}$. -/
def segreSliceRight (m n : ℕ) (q : ComplexProjectiveSpace n) :
    ComplexProjectiveSpace (m * n + m + n) := segre m n (basePoint m, q)

/-- Evaluation formula for `segreSliceRight m n`. -/
@[simp, grind =]
theorem segreSliceRight_apply (m n : ℕ) (q : ComplexProjectiveSpace n) :
    segreSliceRight m n q = segre m n (basePoint m, q) := (rfl)

/-- Continuity of the right-basepoint Segre slice map `segreSliceLeft m n`. -/
@[fun_prop]
theorem continuous_segreSliceLeft (m n : ℕ) : Continuous (segreSliceLeft m n) :=
  (continuous_segre m n).comp (continuous_id.prodMk continuous_const)

/-- Continuity of the left-basepoint Segre slice map `segreSliceRight m n`. -/
@[fun_prop]
theorem continuous_segreSliceRight (m n : ℕ) : Continuous (segreSliceRight m n) :=
  (continuous_segre m n).comp (continuous_const.prodMk continuous_id)

/-- Injectivity of the right-basepoint Segre slice map $p \mapsto \sigma_{m,n}(p, [e_0])$. -/
theorem segreSliceLeft_injective (m n : ℕ) : Function.Injective (segreSliceLeft m n) := by
  intro p₁ p₂ hp
  induction p₁ using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction p₂ using ComplexProjectiveSpace.inductionOn with | h v' => ?_
  rw [segreSliceLeft_apply, segreSliceLeft_apply, basePoint_def, segre_mk, segre_mk,
    mk_eq_mk_iff] at hp
  obtain ⟨c, hc⟩ := hp; refine (mk_eq_mk_iff m v v').2 ⟨c, Subtype.ext ?_⟩; ext i
  have h := congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin (m * n + m + n + 1))) 1 ↦
    u.1 (segreIndex m n (i, 0))) hc
  simpa [segreSphere, Sphere.coe_sphere_smul] using h

/-- Injectivity of the left-basepoint Segre slice map $q \mapsto \sigma_{m,n}([e_0], q)$. -/
theorem segreSliceRight_injective (m n : ℕ) : Function.Injective (segreSliceRight m n) := by
  intro q₁ q₂ hq
  induction q₁ using ComplexProjectiveSpace.inductionOn with | h w => ?_
  induction q₂ using ComplexProjectiveSpace.inductionOn with | h w' => ?_
  rw [segreSliceRight_apply, segreSliceRight_apply, basePoint_def, segre_mk, segre_mk,
    mk_eq_mk_iff] at hq
  obtain ⟨c, hc⟩ := hq; refine (mk_eq_mk_iff n w w').2 ⟨c, Subtype.ext ?_⟩; ext j
  have h := congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin (m * n + m + n + 1))) 1 ↦
    u.1 (segreIndex m n (0, j))) hc
  simpa [segreSphere, Sphere.coe_sphere_smul] using h

/-- Canonical dimension-transport homeomorphism $\mathbb{CP}^m \simeq_t \mathbb{CP}^n$ induced by
an equality $m = n$. -/
def castHomeomorph {m n : ℕ} (h : m = n) :
    ComplexProjectiveSpace m ≃ₜ ComplexProjectiveSpace n :=
  h ▸ Homeomorph.refl (ComplexProjectiveSpace m)

/-- Explicit unfolding formula for `castHomeomorph`. -/
theorem castHomeomorph_def {m n : ℕ} (h : m = n) :
    castHomeomorph h = (h ▸ Homeomorph.refl (ComplexProjectiveSpace m)) := (rfl)

/-- Dimension transport along `rfl` is `Homeomorph.refl`. -/
@[simp, grind =]
theorem castHomeomorph_refl (n : ℕ) :
    castHomeomorph (rfl : n = n) = Homeomorph.refl (ComplexProjectiveSpace n) := (rfl)

/-- The inverse of `castHomeomorph h` is `castHomeomorph h.symm`. -/
@[simp, grind =]
theorem castHomeomorph_symm {m n : ℕ} (h : m = n) :
    (castHomeomorph h).symm = castHomeomorph h.symm := by subst h; rfl

/-- Action of `castHomeomorph h` on a unit-sphere representative `mk m v`. -/
@[simp, grind =]
theorem castHomeomorph_mk {m n : ℕ} (h : m = n)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    castHomeomorph h (mk m v) =
      mk n ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (finCongr (congrArg (· + 1) h))).unitSphereEquiv v) := by
  subst h; refine congrArg (mk m) (Subtype.ext ?_); ext i; simp [LinearIsometryEquiv.piLpCongrLeft]

/-- Fixing $[e_0] \in \mathbb{CP}^0$ in the right factor identifies $\sigma_{m,0}(p, [e_0])$ with
$p \in \mathbb{CP}^m$ along $m \cdot 0 + m + 0 = m$. -/
@[simp, grind =]
theorem segreSliceLeft_zero (m : ℕ) (p : ComplexProjectiveSpace m) :
    castHomeomorph (by ring : m * 0 + m + 0 = m) (segre m 0 (p, basePoint 0)) = p := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [basePoint_def, segre_mk, castHomeomorph_mk]; refine congrArg (mk m) (Subtype.ext ?_)
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, coe_segreSphere_apply]; ext i
  have hsymm : (finCongr (congrArg (· + 1) (by ring : m * 0 + m + 0 = m))).symm i =
      segreIndex m 0 (i, 0) := Fin.ext (by simp [val_segreIndex])
  change segreEuclidean m 0 v.1 (EuclideanSpace.single 0 1)
    ((finCongr (congrArg (· + 1) (by ring : m * 0 + m + 0 = m))).symm i) = v.1 i
  rw [hsymm, segreEuclidean_apply_segreIndex]; simp

/-- Fixing $[e_0] \in \mathbb{CP}^0$ in the left factor identifies $\sigma_{0,n}([e_0], q)$ with
$q \in \mathbb{CP}^n$ along $0 \cdot n + 0 + n = n$. -/
@[simp, grind =]
theorem segreSliceRight_zero (n : ℕ) (q : ComplexProjectiveSpace n) :
    castHomeomorph (by ring : 0 * n + 0 + n = n) (segre 0 n (basePoint 0, q)) = q := by
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [basePoint_def, segre_mk, castHomeomorph_mk]; refine congrArg (mk n) (Subtype.ext ?_)
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, coe_segreSphere_apply]; ext j
  have hsymm : (finCongr (congrArg (· + 1) (by ring : 0 * n + 0 + n = n))).symm j =
      segreIndex 0 n (0, j) := Fin.ext (by simp [val_segreIndex])
  change segreEuclidean 0 n (EuclideanSpace.single 0 1) w.1
    ((finCongr (congrArg (· + 1) (by ring : 0 * n + 0 + n = n))).symm j) = w.1 j
  rw [hsymm, segreEuclidean_apply_segreIndex]; simp

/-- When $m = 0$ and $n = 0$, both $\mathbb{CP}^m \times \mathbb{CP}^n$ and
$\mathbb{CP}^{mn + m + n}$ reduce to a single point. -/
theorem subsingleton_segre_of_eq_zero {m n : ℕ} (hmn : m = 0 ∧ n = 0) :
    Subsingleton (ComplexProjectiveSpace m × ComplexProjectiveSpace n) ∧
      Subsingleton (ComplexProjectiveSpace (m * n + m + n)) := by
  rcases hmn with ⟨rfl, rfl⟩
  exact ⟨inferInstance, inferInstanceAs (Subsingleton (ComplexProjectiveSpace 0))⟩

/-- For $1 \le m$ and $1 \le n$, the projective dimension $mn + m + n$ of the Segre codomain
strictly exceeds $m + n$. -/
theorem lt_segre_dim_of_one_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m + n < m * n + m + n := by have := Nat.mul_le_mul hm hn; omega

end BasepointSlices

section ClosedEmbeddings

/-- For every $m \le n$, $\iota_{m,n} : \mathbb{CP}^m \to \mathbb{CP}^n$ is injective. -/
theorem coordInclusion_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (coordInclusion hmn) := by
  intro p₁ p₂ hp
  induction p₁ using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction p₂ using ComplexProjectiveSpace.inductionOn with | h v' => ?_
  rw [coordInclusion_mk, coordInclusion_mk, mk_eq_mk_iff] at hp
  obtain ⟨c, hc⟩ := hp; refine (mk_eq_mk_iff m v v').2 ⟨c, Subtype.ext ?_⟩; ext i
  have h := congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
    u.1 (Fin.castLE (Nat.succ_le_succ hmn) i)) hc
  simpa [Sphere.coe_sphere_smul] using h

/-- For every $m \le n$, $\iota_{m,n} : \mathbb{CP}^m \to \mathbb{CP}^n$ is a closed topological
embedding. -/
theorem isClosedEmbedding_coordInclusion {m n : ℕ} (hmn : m ≤ n) :
    Topology.IsClosedEmbedding (coordInclusion hmn) :=
  (continuous_coordInclusion hmn).isClosedEmbedding (coordInclusion_injective hmn)

/-- The image of $\iota_{m,n} : \mathbb{CP}^m \to \mathbb{CP}^n$ is closed in $\mathbb{CP}^n$. -/
theorem isClosed_range_coordInclusion {m n : ℕ} (hmn : m ≤ n) :
    IsClosed (Set.range (coordInclusion hmn)) :=
  (isClosedEmbedding_coordInclusion hmn).isClosed_range

/-- Exact homogeneous-coordinate description of $\mathrm{range}(\iota_{m,n})$: a class
$[w] \in \mathbb{CP}^n$ lies in $\mathrm{range}(\iota_{m,n})$ iff $w_j = 0$ for all $j > m$. -/
theorem mem_range_coordInclusion_iff {m n : ℕ} (hmn : m ≤ n)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    mk n w ∈ Set.range (coordInclusion hmn) ↔
      ∀ j : Fin (n + 1), m < (j : ℕ) → w.1 j = 0 := by
  constructor
  · rintro ⟨p, hp⟩ j hj
    induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
    rw [coordInclusion_mk, mk_eq_mk_iff] at hp; obtain ⟨c, hc⟩ := hp
    have h := congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ u.1 j) hc
    rw [Sphere.coe_sphere_smul, PiLp.smul_apply, coe_coordSphereMap_apply,
      coordLinearIsometry_apply_of_gt hmn v.1 hj, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_zero_of_mem_unit_sphere c)
  · intro hw
    have hmem : w.1 ∈ Set.range (coordLinearIsometry hmn) := by
      rw [coordLinearIsometry_def, LinearIsometry.range_piLpExtendByZero_castLEEmb]
      exact fun j hj ↦ hw j (by omega)
    obtain ⟨vvec, hpad⟩ := hmem
    have hvnorm : ‖vvec‖ = 1 := by
      rw [← (coordLinearIsometry hmn).norm_map vvec, hpad, mem_sphere_zero_iff_norm.1 w.2]
    refine ⟨mk m ⟨vvec, mem_sphere_zero_iff_norm.2 hvnorm⟩, ?_⟩
    rw [coordInclusion_mk]; refine congrArg (mk n) (Subtype.ext ?_)
    rw [coe_coordSphereMap_apply]; exact hpad

private lemma exists_coord_ne_zero {d : ℕ} (v : sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) :
    ∃ i : Fin (d + 1), v.1 i ≠ 0 := by
  by_contra! hv0
  have hvz : v.1 = 0 := by ext i; exact hv0 i
  simpa [hvz] using v.2

/-- The projective Segre map $\sigma_{m,n} : \mathbb{CP}^m \times \mathbb{CP}^n \to
\mathbb{CP}^{mn + m + n}$ is injective. -/
theorem segre_injective (m n : ℕ) : Function.Injective (segre m n) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ hpq
  induction p₁ using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q₁ using ComplexProjectiveSpace.inductionOn with | h w => ?_
  induction p₂ using ComplexProjectiveSpace.inductionOn with | h v' => ?_
  induction q₂ using ComplexProjectiveSpace.inductionOn with | h w' => ?_
  rw [segre_mk, segre_mk, mk_eq_mk_iff] at hpq; obtain ⟨c, hc⟩ := hpq
  have hcoord : ∀ i : Fin (m + 1), ∀ j : Fin (n + 1),
      v.1 i * w.1 j = (c : ℂ) * (v'.1 i * w'.1 j) := fun i j ↦ by
    have h := congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin (m * n + m + n + 1))) 1 ↦
      u.1 (segreIndex m n (i, j))) hc
    simpa [segreSphere, Sphere.coe_sphere_smul] using h.symm
  obtain ⟨i₀, hvi₀⟩ := exists_coord_ne_zero v
  obtain ⟨j₀, hwj₀⟩ := exists_coord_ne_zero w
  have hv'i₀ : v'.1 i₀ ≠ 0 := fun h0 ↦
    mul_ne_zero hvi₀ hwj₀ (by rw [hcoord i₀ j₀, h0, zero_mul, mul_zero])
  let α : ℂ := v.1 i₀ / v'.1 i₀
  have hvv' : v.1 = α • v'.1 := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, α]
    have h3 : v.1 i * w.1 j₀ * v'.1 i₀ = v.1 i₀ * w.1 j₀ * v'.1 i := by
      calc
        v.1 i * w.1 j₀ * v'.1 i₀ = ((c : ℂ) * (v'.1 i * w'.1 j₀)) * v'.1 i₀ := by rw [hcoord i j₀]
        _ = ((c : ℂ) * (v'.1 i₀ * w'.1 j₀)) * v'.1 i := by ring
        _ = v.1 i₀ * w.1 j₀ * v'.1 i := by rw [← hcoord i₀ j₀]
    have h4 : (v.1 i * v'.1 i₀ - v.1 i₀ * v'.1 i) * w.1 j₀ = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h4 with hsub | hw0
    · rw [div_mul_eq_mul_div, eq_div_iff hv'i₀]; exact sub_eq_zero.mp hsub
    · exact absurd hw0 hwj₀
  have hα_norm : ‖α‖ = 1 := by
    have h := congrArg norm hvv'
    simpa [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mem_sphere_zero_iff_norm.1 v'.2] using h.symm
  have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα_norm]; exact one_ne_zero)
  have hvp : mk m v = mk m v' :=
    (mk_eq_mk_iff m v v').2 ⟨⟨α, mem_sphere_zero_iff_norm.2 hα_norm⟩, Subtype.ext hvv'.symm⟩
  let β : ℂ := (c : ℂ) * α⁻¹
  have hww' : w.1 = β • w'.1 := by
    ext j; simp only [PiLp.smul_apply, smul_eq_mul, β]
    have hj := hcoord i₀ j; rw [(div_mul_cancel₀ (v.1 i₀) hv'i₀).symm] at hj
    have hj' : α * (w.1 j * v'.1 i₀) = α * (((c : ℂ) * α⁻¹ * w'.1 j) * v'.1 i₀) := by
      calc
        α * (w.1 j * v'.1 i₀) = (α * v'.1 i₀) * w.1 j := by ring
        _ = (c : ℂ) * (v'.1 i₀ * w'.1 j) := hj
        _ = (α * α⁻¹) * ((c : ℂ) * (v'.1 i₀ * w'.1 j)) := by rw [mul_inv_cancel₀ hα_ne, one_mul]
        _ = α * (((c : ℂ) * α⁻¹ * w'.1 j) * v'.1 i₀) := by ring
    exact mul_right_cancel₀ hv'i₀ (mul_left_cancel₀ hα_ne hj')
  have hβ_norm : ‖β‖ = 1 := by simp [β, mem_sphere_zero_iff_norm.1 c.2, hα_norm]
  exact Prod.ext hvp
    ((mk_eq_mk_iff n w w').2 ⟨⟨β, mem_sphere_zero_iff_norm.2 hβ_norm⟩, Subtype.ext hww'.symm⟩)

/-- The projective Segre map $\sigma_{m,n} : \mathbb{CP}^m \times \mathbb{CP}^n \to
\mathbb{CP}^{mn + m + n}$ is a closed topological embedding. -/
theorem isClosedEmbedding_segre (m n : ℕ) : Topology.IsClosedEmbedding (segre m n) :=
  (continuous_segre m n).isClosedEmbedding (segre_injective m n)

/-- The image of $\sigma_{m,n}$ is closed in $\mathbb{CP}^{mn + m + n}$. -/
theorem isClosed_range_segre (m n : ℕ) : IsClosed (Set.range (segre m n)) :=
  (isClosedEmbedding_segre m n).isClosed_range

/-- Exact Segre quadric characterization: $\mathrm{range}(\sigma_{m,n})$ in
$\mathbb{CP}^{mn + m + n}$ coincides with `segreQuadricLocus m n`. -/
theorem range_segre_eq_segreQuadricLocus (m n : ℕ) :
    Set.range (segre m n) = segreQuadricLocus m n := by
  ext p; constructor
  · rintro ⟨⟨q₁, q₂⟩, rfl⟩
    induction q₁ using ComplexProjectiveSpace.inductionOn with | h v => ?_
    induction q₂ using ComplexProjectiveSpace.inductionOn with | h w => ?_
    rw [segre_mk, mk_mem_segreQuadricLocus_iff]
    exact isSegreDecomposable_segreEuclidean m n v.1 w.1
  · intro hp
    induction p using ComplexProjectiveSpace.inductionOn with | h z => ?_
    rw [mk_mem_segreQuadricLocus_iff] at hp
    obtain ⟨k₀, hk₀⟩ := exists_coord_ne_zero z
    let i₀ : Fin (m + 1) := ((segreIndex m n).symm k₀).1
    let j₀ : Fin (n + 1) := ((segreIndex m n).symm k₀).2
    have hzij₀ : z.1 (segreIndex m n (i₀, j₀)) ≠ 0 := by
      simpa only [i₀, j₀, Prod.mk.eta, Equiv.apply_symm_apply] using hk₀
    let vtil : EuclideanSpace ℂ (Fin (m + 1)) :=
      WithLp.toLp 2 fun i ↦ z.1 (segreIndex m n (i, j₀))
    let wtil : EuclideanSpace ℂ (Fin (n + 1)) :=
      WithLp.toLp 2 fun j ↦ z.1 (segreIndex m n (i₀, j))
    have hvnorm_pos : 0 < ‖vtil‖ := norm_pos_iff.mpr fun h0 ↦
      hzij₀ (by simpa [vtil] using congrArg (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ u i₀) h0)
    have hwnorm_pos : 0 < ‖wtil‖ := norm_pos_iff.mpr fun h0 ↦
      hzij₀ (by simpa [wtil] using congrArg (fun u : EuclideanSpace ℂ (Fin (n + 1)) ↦ u j₀) h0)
    let v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 :=
      ⟨(‖vtil‖⁻¹ : ℝ) • vtil, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvnorm_pos.le),
          inv_mul_cancel₀ hvnorm_pos.ne']⟩
    let w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
      ⟨(‖wtil‖⁻¹ : ℝ) • wtil, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm_pos.le),
          inv_mul_cancel₀ hwnorm_pos.ne']⟩
    let lam : ℂ := z.1 (segreIndex m n (i₀, j₀)) / ((‖vtil‖ : ℂ) * (‖wtil‖ : ℂ))
    have hseg_eq : segreEuclidean m n v.1 w.1 = lam • z.1 := by
      ext k; obtain ⟨⟨i, j⟩, rfl⟩ := (segreIndex m n).surjective k
      change segreEuclidean m n v.1 w.1 (segreIndex m n (i, j)) =
        lam * z.1 (segreIndex m n (i, j))
      rw [segreEuclidean_apply_segreIndex]
      have hminor := hp i i₀ j j₀
      simp only [v, w, vtil, wtil, lam, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv]
      calc
        ((‖vtil‖ : ℂ)⁻¹ * z.1 (segreIndex m n (i, j₀))) *
            ((‖wtil‖ : ℂ)⁻¹ * z.1 (segreIndex m n (i₀, j))) =
            ((‖vtil‖ : ℂ) * (‖wtil‖ : ℂ))⁻¹ *
              (z.1 (segreIndex m n (i, j₀)) * z.1 (segreIndex m n (i₀, j))) := by ring
        _ = ((‖vtil‖ : ℂ) * (‖wtil‖ : ℂ))⁻¹ *
              (z.1 (segreIndex m n (i, j)) * z.1 (segreIndex m n (i₀, j₀))) := by rw [← hminor]
        _ = (z.1 (segreIndex m n (i₀, j₀)) / ((‖vtil‖ : ℂ) * (‖wtil‖ : ℂ))) *
              z.1 (segreIndex m n (i, j)) := by ring
    have hlam_norm : ‖lam‖ = 1 := by
      have h := congrArg norm hseg_eq
      simpa [norm_segreEuclidean, norm_smul, mem_sphere_zero_iff_norm.1 v.2,
        mem_sphere_zero_iff_norm.1 w.2, mem_sphere_zero_iff_norm.1 z.2] using h.symm
    refine ⟨(mk m v, mk n w), ?_⟩
    rw [segre_mk]
    exact (mk_eq_mk_iff (m * n + m + n) (segreSphere m n v w) z).2
      ⟨⟨lam, mem_sphere_zero_iff_norm.2 hlam_norm⟩, Subtype.ext hseg_eq.symm⟩

/-- The Segre quadric locus `segreQuadricLocus m n` is closed in $\mathbb{CP}^{mn + m + n}$. -/
theorem isClosed_segreQuadricLocus (m n : ℕ) : IsClosed (segreQuadricLocus m n) :=
  range_segre_eq_segreQuadricLocus m n ▸ isClosed_range_segre m n

/-- Every value of `segre m n` belongs to `segreQuadricLocus m n`. -/
theorem segre_mem_segreQuadricLocus (m n : ℕ)
    (pq : ComplexProjectiveSpace m × ComplexProjectiveSpace n) :
    segre m n pq ∈ segreQuadricLocus m n :=
  range_segre_eq_segreQuadricLocus m n ▸ ⟨pq, rfl⟩

/-- Bundled homeomorphism $\mathbb{CP}^m \times \mathbb{CP}^n \simeq_t
\mathrm{segreQuadricLocus}\, m\, n$ induced by the closed Segre embedding. -/
def segreHomeomorphQuadricLocus (m n : ℕ) :
    ComplexProjectiveSpace m × ComplexProjectiveSpace n ≃ₜ segreQuadricLocus m n :=
  (isClosedEmbedding_segre m n).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_segre_eq_segreQuadricLocus m n))

/-- Explicit unfolding formula for `segreHomeomorphQuadricLocus`. -/
theorem segreHomeomorphQuadricLocus_def (m n : ℕ) :
    segreHomeomorphQuadricLocus m n =
      (isClosedEmbedding_segre m n).toIsEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (range_segre_eq_segreQuadricLocus m n)) := (rfl)

/-- Coercing `segreHomeomorphQuadricLocus m n pq` back to $\mathbb{CP}^{mn + m + n}$ recovers
`segre m n pq`. -/
@[simp, grind =]
theorem coe_segreHomeomorphQuadricLocus_apply (m n : ℕ)
    (pq : ComplexProjectiveSpace m × ComplexProjectiveSpace n) :
    (segreHomeomorphQuadricLocus m n pq : ComplexProjectiveSpace (m * n + m + n)) =
      segre m n pq := (rfl)

/-- The inverse of `segreHomeomorphQuadricLocus m n` sends `⟨segre m n pq, hpq⟩` back to `pq`. -/
@[simp, grind =]
theorem segreHomeomorphQuadricLocus_symm_apply_segre (m n : ℕ)
    (pq : ComplexProjectiveSpace m × ComplexProjectiveSpace n)
    (hpq : segre m n pq ∈ segreQuadricLocus m n := segre_mem_segreQuadricLocus m n pq) :
    (segreHomeomorphQuadricLocus m n).symm ⟨segre m n pq, hpq⟩ = pq :=
  (segreHomeomorphQuadricLocus m n).symm_apply_apply pq

/-- Normalized diagonal rank-two vector $\frac{1}{\sqrt{2}}(e_{0,0} + e_{1,1})$ in
$\mathbb{C}^{mn + m + n + 1}$ for $1 \le m$ and $1 \le n$. -/
def segreDiagEuclidean {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    EuclideanSpace ℂ (Fin (m * n + m + n + 1)) :=
  (1 / Real.sqrt 2 : ℝ) •
    (EuclideanSpace.single (segreIndex m n (0, 0)) (1 : ℂ) +
      EuclideanSpace.single (segreIndex m n (⟨1, by omega⟩, ⟨1, by omega⟩)) (1 : ℂ))

/-- Explicit unfolding formula for `segreDiagEuclidean`. -/
theorem segreDiagEuclidean_def {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    segreDiagEuclidean hm hn =
      (1 / Real.sqrt 2 : ℝ) •
        (EuclideanSpace.single (segreIndex m n (0, 0)) (1 : ℂ) +
          EuclideanSpace.single (segreIndex m n (⟨1, by omega⟩, ⟨1, by omega⟩)) (1 : ℂ)) := (rfl)

/-- The diagonal rank-two vector `segreDiagEuclidean hm hn` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_segreDiagEuclidean {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ‖segreDiagEuclidean hm hn‖ = 1 := by
  let idx0 : Fin (m * n + m + n + 1) := segreIndex m n (0, 0)
  let idx1 : Fin (m * n + m + n + 1) := segreIndex m n (⟨1, by omega⟩, ⟨1, by omega⟩)
  have hne : idx0 ≠ idx1 := fun h ↦
    Nat.zero_ne_one (congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ))
      ((segreIndex m n).injective h))
  let u : EuclideanSpace ℂ (Fin (m * n + m + n + 1)) :=
    EuclideanSpace.single idx0 1 + EuclideanSpace.single idx1 1
  have hu : ‖u‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ k : Fin (m * n + m + n + 1), ‖u.ofLp k‖ ^ 2) =
        ∑ k ∈ ({idx0, idx1} : Finset (Fin (m * n + m + n + 1))), ‖u.ofLp k‖ ^ 2 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [u, hk.1, hk.2]
    rw [hsum, Finset.sum_pair hne]; simp [u, hne, hne.symm]; norm_num
  have hunorm : ‖u‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg u), hu]
  change ‖(1 / Real.sqrt 2 : ℝ) • u‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hunorm, one_div,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by positivity))]

/-- Unit-sphere representative $\frac{1}{\sqrt{2}}(e_{0,0} + e_{1,1}) \in S^{2(mn + m + n) + 1}$
for $1 \le m$ and $1 \le n$. -/
def segreDiagSphere {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sphere (0 : EuclideanSpace ℂ (Fin (m * n + m + n + 1))) 1 :=
  ⟨segreDiagEuclidean hm hn, mem_sphere_zero_iff_norm.2 (norm_segreDiagEuclidean hm hn)⟩

/-- Explicit unfolding formula for `segreDiagSphere`. -/
theorem segreDiagSphere_def {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    segreDiagSphere hm hn =
      ⟨segreDiagEuclidean hm hn, mem_sphere_zero_iff_norm.2 (norm_segreDiagEuclidean hm hn)⟩ :=
  (rfl)

/-- Coercing `segreDiagSphere hm hn` to Euclidean space gives `segreDiagEuclidean hm hn`. -/
@[simp, grind =]
theorem coe_segreDiagSphere {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (segreDiagSphere hm hn : EuclideanSpace ℂ (Fin (m * n + m + n + 1))) =
      segreDiagEuclidean hm hn := (rfl)

/-- Projective point $[\frac{1}{\sqrt{2}}(e_{0,0} + e_{1,1})] \in \mathbb{CP}^{mn + m + n}$
witnessing rank-two non-decomposability when $1 \le m$ and $1 \le n$. -/
def segreDiagPoint {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ComplexProjectiveSpace (m * n + m + n) :=
  mk (m * n + m + n) (segreDiagSphere hm hn)

/-- Explicit unfolding formula for `segreDiagPoint`. -/
theorem segreDiagPoint_def {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    segreDiagPoint hm hn = mk (m * n + m + n) (segreDiagSphere hm hn) := (rfl)

/-- For $1 \le m$ and $1 \le n$, `segreDiagEuclidean hm hn` is not Segre decomposable. -/
theorem not_isSegreDecomposable_segreDiagEuclidean {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ IsSegreDecomposable (segreDiagEuclidean hm hn) := by
  intro hdec
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let j1 : Fin (n + 1) := ⟨1, by omega⟩
  have hrel := hdec 0 i1 0 j1
  have h0_ne_11 : (0 : Fin (m * n + m + n + 1)) ≠ segreIndex m n (i1, j1) := by
    rw [← segreIndex_zero_zero m n]
    exact fun h ↦ Nat.zero_ne_one (congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ))
      ((segreIndex m n).injective h))
  have h01_ne_0 : segreIndex m n (0, j1) ≠ 0 := by
    rw [← segreIndex_zero_zero m n]
    exact fun h ↦ Nat.one_ne_zero (congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.2 : ℕ))
      ((segreIndex m n).injective h))
  have h01_ne_11 : segreIndex m n (0, j1) ≠ segreIndex m n (i1, j1) := fun h ↦
    Nat.zero_ne_one (congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ))
      ((segreIndex m n).injective h))
  have hc00 : segreDiagEuclidean hm hn (segreIndex m n (0, 0)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [segreDiagEuclidean, i1, j1, h0_ne_11, Complex.real_smul]
  have hc11 : segreDiagEuclidean hm hn (segreIndex m n (i1, j1)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [segreDiagEuclidean, i1, j1, h0_ne_11.symm, Complex.real_smul]
  have hc01 : segreDiagEuclidean hm hn (segreIndex m n (0, j1)) = 0 := by
    simp [segreDiagEuclidean, i1, j1, h01_ne_0, h01_ne_11]
  rw [hc00, hc11, hc01, zero_mul] at hrel
  have hs : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, one_div]
    exact inv_ne_zero (Real.sqrt_ne_zero'.2 (by positivity))
  exact mul_ne_zero hs hs hrel

/-- The projective class `segreDiagPoint hm hn` does not belong to `segreQuadricLocus m n`. -/
theorem segreDiagPoint_notMem_segreQuadricLocus {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    segreDiagPoint hm hn ∉ segreQuadricLocus m n := by
  rw [segreDiagPoint_def, mk_mem_segreQuadricLocus_iff, coe_segreDiagSphere]
  exact not_isSegreDecomposable_segreDiagEuclidean hm hn

/-- For $1 \le m$ and $1 \le n$, $\sigma_{m,n} : \mathbb{CP}^m \times \mathbb{CP}^n \to
\mathbb{CP}^{mn + m + n}$ is not surjective. -/
theorem not_surjective_segre {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ Function.Surjective (segre m n) := fun hsurj ↦
  segreDiagPoint_notMem_segreQuadricLocus hm hn
    (range_segre_eq_segreQuadricLocus m n ▸ hsurj (segreDiagPoint hm hn))

/-- For $1 \le n$, complex projective space $\mathbb{CP}^n$ is nontrivial. -/
theorem nontrivial_of_one_le {n : ℕ} (hn : 1 ≤ n) : Nontrivial (ComplexProjectiveSpace n) := by
  refine ⟨⟨basePoint n, mk n ⟨EuclideanSpace.single ⟨1, by omega⟩ 1, by simp⟩, ?_⟩⟩
  rw [basePoint_def, ne_eq, mk_eq_mk_iff]; rintro ⟨c, hc⟩
  have h := congrArg (fun v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ v.1 0) hc
  have h01 : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ :=
    fun heq ↦ Nat.zero_ne_one (congrArg Fin.val heq)
  simp [Sphere.coe_sphere_smul, h01] at h

/-- Non-vacuity and non-tautology witness on nontrivial $\mathbb{CP}^{mn + m + n}$ for
$1 \le m$ and $1 \le n$: the Segre image of $([e_0], [e_0])$ lies in `segreQuadricLocus m n`,
while `segreDiagPoint hm hn` lies outside `segreQuadricLocus m n`. -/
theorem exists_mem_and_notMem_segreQuadricLocus {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nontrivial (ComplexProjectiveSpace (m * n + m + n)) ∧
      segre m n (basePoint m, basePoint n) ∈ segreQuadricLocus m n ∧
      segreDiagPoint hm hn ∉ segreQuadricLocus m n :=
  ⟨nontrivial_of_one_le (by omega),
    segre_mem_segreQuadricLocus m n (basePoint m, basePoint n),
    segreDiagPoint_notMem_segreQuadricLocus hm hn⟩

end ClosedEmbeddings

end PaperLib.ComplexProjectiveSpace

end
