module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.Riemannian.Induced

import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Coordinate Metric Matrices and Liouville–Stäckel Parametrizations

This module develops general-dimension coordinate metric matrices (`metricMatrix`) for maps
`x : TauCeti.CoordinateSpace n → F` into an arbitrary real inner product space `F`, together with
coordinate boxes and rectangles, bridges to `ParametricSurface.firstFundForm` and
`TauCeti.inducedRiemannianMetric`, curve velocity pullbacks, and the classical hierarchy of
orthogonal, isothermal, Liouville, Clairaut, cross-Liouville, and Stäckel parametrizations.
All definitions and theorems are formalized under standard Lean axioms:

1. **Coordinate boxes and rectangles (`rectSet`, `boxSet`)**: product boxes in
   `TauCeti.CoordinateSpace n` (`ℝⁿ`) and coordinate rectangles in `TauCeti.CoordinateSpace 2`
   (`ℝ²`), with membership characterizations (`mem_rectSet_iff` with `@[simp, grind =]`,
   `mem_boxSet_iff` with `@[grind =]`), openness, and convexity.
2. **Coordinate metric matrices (`metricMatrix`)**: the `n × n` Gram matrix
   `g_{ij}(p) = ⟪∂ᵢx(p), ∂ⱼx(p)⟫` of coordinate tangent vectors, symmetry, positive
   semidefiniteness, the immersion criterion `(metricMatrix x p).PosDef ↔ Injective (fderiv ℝ x p)`,
   `C^m` regularity of metric entries on open sets, identification with
   `ParametricSurface.firstFundForm` for `ℝ² → ℝ³`, and identification with
   `TauCeti.inducedRiemannianMetric` on open submanifolds
   `U : TopologicalSpace.Opens (TauCeti.CoordinateSpace n)`.
3. **Curve speed pullback (`norm_deriv_comp_sq_eq_dotProduct_metricMatrix`)**: the chain-rule
   formula `‖deriv (x ∘ c) t‖ ^ 2 = c' ⬝ᵥ (metricMatrix x (c t) *ᵥ c')`, its diagonal sum form on
   orthogonal charts, and the explicit two-dimensional line element
   `g₁₁ (c₀')² + 2 g₁₂ c₀' c₁' + g₂₂ (c₁')²`.
4. **Canonical parametrization hierarchy**: `IsOrthogonalParamOn`, `IsIsothermalParamOn`,
   `IsOrthogonalLiouvilleOn`, and `IsIsothermalLiouvilleOn` in arbitrary dimension `n`, alongside
   two-dimensional `IsOrthogonalClairautFstOn`, `IsOrthogonalClairautSndOn`,
   `IsIsothermalClairautFstOn`, `IsIsothermalClairautSndOn`,
   `IsOrthogonalLiouvilleCrossFstSndOn`, `IsOrthogonalLiouvilleCrossSndFstOn`, and
   `IsStackelParamOn`, the multiplicative factorization equivalence `isStackelParamOn_iff_factor`,
   and all structural implications among these classes.
5. **Non-degenerate separating witnesses**: standard polar coordinates `polarParam` on
   `{p | 0 < p₀}` (immersed, orthogonal Clairaut in `u`, orthogonal Liouville, and Stäckel, yet not
   isothermal) and the six-dimensional helical immersion `crossLiouvilleSixParam`
   `x(u, v) = (u, v, u cos v, u sin v, v cos u, v sin u)` (globally immersed with metric
   `(2 + v²) du² + (2 + u²) dv²`, orthogonal cross-Liouville in `(V₁(v), U₂(u))` and orthogonal
   Liouville, yet not Stäckel on open coordinate rectangles).

## Main declarations

- `PaperLib.DifferentialGeometry.rectSet`,
  `PaperLib.DifferentialGeometry.mem_rectSet_iff`,
  `PaperLib.DifferentialGeometry.isOpen_rectSet`,
  `PaperLib.DifferentialGeometry.convex_rectSet`.
- `PaperLib.DifferentialGeometry.boxSet`,
  `PaperLib.DifferentialGeometry.mem_boxSet_iff`,
  `PaperLib.DifferentialGeometry.isOpen_boxSet`,
  `PaperLib.DifferentialGeometry.convex_boxSet`.
- `PaperLib.DifferentialGeometry.metricMatrix`,
  `PaperLib.DifferentialGeometry.metricMatrix_apply`,
  `PaperLib.DifferentialGeometry.metricMatrix_eq_gram`,
  `PaperLib.DifferentialGeometry.metricMatrix_isSymm`,
  `PaperLib.DifferentialGeometry.metricMatrix_posSemidef`,
  `PaperLib.DifferentialGeometry.metricMatrix_posDef_iff`,
  `PaperLib.DifferentialGeometry.metricMatrix_eq_firstFundForm`,
  `PaperLib.DifferentialGeometry.contDiffOn_metricMatrix_entry`,
  `PaperLib.DifferentialGeometry.inducedRiemannianMetric_inner_eq_metricMatrix`.
- `PaperLib.DifferentialGeometry.norm_deriv_comp_sq_eq_dotProduct_metricMatrix`,
  `PaperLib.DifferentialGeometry.norm_deriv_comp_sq_fin_two`.
- `PaperLib.DifferentialGeometry.IsOrthogonalParamOn`,
  `PaperLib.DifferentialGeometry.IsIsothermalParamOn`,
  `PaperLib.DifferentialGeometry.IsOrthogonalLiouvilleOn`,
  `PaperLib.DifferentialGeometry.IsIsothermalLiouvilleOn`,
  `PaperLib.DifferentialGeometry.IsOrthogonalClairautFstOn`,
  `PaperLib.DifferentialGeometry.IsOrthogonalClairautSndOn`,
  `PaperLib.DifferentialGeometry.IsIsothermalClairautFstOn`,
  `PaperLib.DifferentialGeometry.IsIsothermalClairautSndOn`,
  `PaperLib.DifferentialGeometry.IsOrthogonalLiouvilleCrossFstSndOn`,
  `PaperLib.DifferentialGeometry.IsOrthogonalLiouvilleCrossSndFstOn`,
  `PaperLib.DifferentialGeometry.IsStackelParamOn`,
  `PaperLib.DifferentialGeometry.isStackelParamOn_iff_factor`.
- `PaperLib.DifferentialGeometry.polarParam`,
  `PaperLib.DifferentialGeometry.isStackelParamOn_polarParam_pos`,
  `PaperLib.DifferentialGeometry.crossLiouvilleSixParam`,
  `PaperLib.DifferentialGeometry.isOrthogonalLiouvilleCrossSndFstOn_crossLiouvilleSixParam`,
  `PaperLib.DifferentialGeometry.not_isStackelParamOn_crossLiouvilleSixParam_rect`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser Boston, 1992
  (ISBN `9780817634902`, DOI: `10.1007/978-1-4757-2201-7`).
* T. Banchoff and S. Lovett, *Differential Geometry of Curves and Surfaces*, CRC Press,
  Boca Raton, FL, 2016 (DOI: `10.1201/b18913`).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics
  **176**, Springer, Cham, 2018 (ISBN `978-3-319-91754-2`, DOI: `10.1007/978-3-319-91755-9`).
* P. Stäckel, *Ueber die Bewegung eines Punktes in einer n-fachen Mannigfaltigkeit*, Math. Ann.
  **42** (1893), no. 4, 537–563 (DOI: `10.1007/bf01447379`).
* L. P. Eisenhart, *Separable Systems of Stackel*, Ann. of Math. **35** (1934), no. 2, 284
  (DOI: `10.2307/1968433`).
* S. Benenti, *Intrinsic characterization of the variable separation in the Hamilton–Jacobi
  equation*, J. Math. Phys. **38** (1997), no. 12, 6578–6602 (DOI: `10.1063/1.532226`).
* I. Izmestiev and S. Tabachnikov, *Ivory’s theorem revisited*, J. Integrable Syst. **2** (2017),
  no. 1 (DOI: `10.1093/integr/xyx006`).
-/

public section

open Bundle Function Manifold Matrix WithLp
open scoped ComplexOrder ContDiff Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.DifferentialGeometry

/-! ### Coordinate rectangles and boxes -/

section Boxes

/-- The coordinate rectangle `I × J` in `TauCeti.CoordinateSpace 2` (`ℝ²`), consisting of all
points `p` with `p 0 ∈ I` and `p 1 ∈ J`. -/
@[expose] def rectSet (I J : Set ℝ) : Set (TauCeti.CoordinateSpace 2) :=
  {p | p 0 ∈ I ∧ p 1 ∈ J}

/-- Defining formula for `PaperLib.DifferentialGeometry.rectSet`. -/
theorem rectSet_def (I J : Set ℝ) : rectSet I J = {p | p 0 ∈ I ∧ p 1 ∈ J} := rfl

@[simp, grind =]
theorem mem_rectSet_iff {I J : Set ℝ} {p : TauCeti.CoordinateSpace 2} :
    p ∈ rectSet I J ↔ p 0 ∈ I ∧ p 1 ∈ J := Iff.rfl

/-- Openness of `rectSet I J` for open `I, J ⊆ ℝ`. -/
theorem isOpen_rectSet {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) :
    IsOpen (rectSet I J) :=
  (hI.preimage (PiLp.continuous_apply 2 _ 0)).inter (hJ.preimage (PiLp.continuous_apply 2 _ 1))

/-- Convexity of `rectSet I J` for convex `I, J ⊆ ℝ`. -/
theorem convex_rectSet {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J) :
    Convex ℝ (rectSet I J) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_rectSet_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  exact ⟨hI hp.1 hq.1 ha hb hab, hJ hp.2 hq.2 ha hb hab⟩

/-- The coordinate box `∏ᵢ I i` in `TauCeti.CoordinateSpace n` (`ℝⁿ`), consisting of all points
`p` with `p i ∈ I i` for every `i : Fin n`. -/
@[expose] def boxSet {n : ℕ} (I : Fin n → Set ℝ) : Set (TauCeti.CoordinateSpace n) :=
  {p | ∀ i, p i ∈ I i}

/-- Defining formula for `PaperLib.DifferentialGeometry.boxSet`. -/
theorem boxSet_def {n : ℕ} (I : Fin n → Set ℝ) : boxSet I = {p | ∀ i, p i ∈ I i} := rfl

@[grind =]
theorem mem_boxSet_iff {n : ℕ} {I : Fin n → Set ℝ} {p : TauCeti.CoordinateSpace n} :
    p ∈ boxSet I ↔ ∀ i, p i ∈ I i := Iff.rfl

/-- Openness of `boxSet I` when each `I i` is open in `ℝ`. -/
theorem isOpen_boxSet {n : ℕ} {I : Fin n → Set ℝ} (hI : ∀ i, IsOpen (I i)) :
    IsOpen (boxSet I) := by
  have heq : boxSet I = ⋂ i : Fin n, (fun p : TauCeti.CoordinateSpace n ↦ p i) ⁻¹' I i := by
    ext p; simp [mem_boxSet_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (hI i).preimage (PiLp.continuous_apply 2 _ i)

/-- Convexity of `boxSet I` when each `I i` is convex in `ℝ`. -/
theorem convex_boxSet {n : ℕ} {I : Fin n → Set ℝ} (hI : ∀ i, Convex ℝ (I i)) :
    Convex ℝ (boxSet I) := by
  intro p hp q hq a b ha hb hab i
  simp only [mem_boxSet_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  exact hI i (hp i) (hq i) ha hb hab

/-- A two-dimensional rectangle `rectSet I J` coincides with the coordinate box `boxSet ![I, J]`. -/
theorem rectSet_eq_boxSet (I J : Set ℝ) : rectSet I J = boxSet ![I, J] := by
  ext p; simp [mem_boxSet_iff, Fin.forall_fin_two]

end Boxes

/-! ### General-dimension coordinate metric matrices and geometric bridges -/

section MetricMatrix

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **coordinate metric matrix** `G(p) = (⟪∂ᵢx(p), ∂ⱼx(p)⟫)_{i, j}` of a map
`x : TauCeti.CoordinateSpace n → F` into a real inner product space `F` at `p`. Where `x` is not
differentiable at `p`, `fderiv ℝ x p = 0` so `metricMatrix x p = 0`. -/
@[expose] def metricMatrix (x : TauCeti.CoordinateSpace n → F) (p : TauCeti.CoordinateSpace n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    inner ℝ (fderiv ℝ x p (EuclideanSpace.single i 1))
      (fderiv ℝ x p (EuclideanSpace.single j 1))

/-- Defining formula for `PaperLib.DifferentialGeometry.metricMatrix`. -/
theorem metricMatrix_def (x : TauCeti.CoordinateSpace n → F) (p : TauCeti.CoordinateSpace n) :
    metricMatrix x p = Matrix.of fun i j ↦
      inner ℝ (fderiv ℝ x p (EuclideanSpace.single i 1))
        (fderiv ℝ x p (EuclideanSpace.single j 1)) := rfl

@[simp, grind =]
theorem metricMatrix_apply (x : TauCeti.CoordinateSpace n → F)
    (p : TauCeti.CoordinateSpace n) (i j : Fin n) :
    metricMatrix x p i j =
      inner ℝ (fderiv ℝ x p (EuclideanSpace.single i 1))
        (fderiv ℝ x p (EuclideanSpace.single j 1)) := rfl

/-- Entrywise representation of `metricMatrix x p` via `TauCeti.coordinateDeriv`. -/
theorem metricMatrix_apply_eq_inner_coordinateDeriv (x : TauCeti.CoordinateSpace n → F)
    (p : TauCeti.CoordinateSpace n) (i j : Fin n) :
    metricMatrix x p i j =
      inner ℝ (TauCeti.coordinateDeriv [i] x p) (TauCeti.coordinateDeriv [j] x p) := by
  simp only [metricMatrix_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

/-- `metricMatrix x p` coincides with the Gram matrix of the coordinate tangent vectors. -/
theorem metricMatrix_eq_gram (x : TauCeti.CoordinateSpace n → F) (p : TauCeti.CoordinateSpace n) :
    metricMatrix x p =
      Matrix.gram ℝ (fun i : Fin n ↦ fderiv ℝ x p (EuclideanSpace.single i 1)) := rfl

/-- Symmetry of entries of `metricMatrix x p`. -/
theorem metricMatrix_comm (x : TauCeti.CoordinateSpace n → F)
    (p : TauCeti.CoordinateSpace n) (i j : Fin n) :
    metricMatrix x p i j = metricMatrix x p j i := real_inner_comm _ _

/-- `metricMatrix x p` is a symmetric `n × n` real matrix. -/
theorem metricMatrix_isSymm (x : TauCeti.CoordinateSpace n → F) (p : TauCeti.CoordinateSpace n) :
    (metricMatrix x p).IsSymm := by
  ext i j; exact metricMatrix_comm x p j i

/-- `metricMatrix x p` is Hermitian. -/
theorem metricMatrix_isHermitian (x : TauCeti.CoordinateSpace n → F)
    (p : TauCeti.CoordinateSpace n) : (metricMatrix x p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (metricMatrix_isSymm x p)

/-- `metricMatrix x p` is always positive semidefinite. -/
theorem metricMatrix_posSemidef (x : TauCeti.CoordinateSpace n → F)
    (p : TauCeti.CoordinateSpace n) : (metricMatrix x p).PosSemidef :=
  Matrix.posSemidef_gram ℝ (fun i : Fin n ↦ fderiv ℝ x p (EuclideanSpace.single i 1))

/-- Diagonal entries of `metricMatrix x p` equal squared norms of coordinate tangent vectors. -/
theorem metricMatrix_diag_eq_norm_sq (x : TauCeti.CoordinateSpace n → F)
    (p : TauCeti.CoordinateSpace n) (i : Fin n) :
    metricMatrix x p i i = ‖fderiv ℝ x p (EuclideanSpace.single i 1)‖ ^ 2 := by simp

/-- Diagonal entries of `metricMatrix x p` are nonnegative. -/
theorem metricMatrix_diag_nonneg (x : TauCeti.CoordinateSpace n → F)
    (p : TauCeti.CoordinateSpace n) (i : Fin n) : 0 ≤ metricMatrix x p i i := by
  rw [metricMatrix_diag_eq_norm_sq]; positivity

/-- Expansion of `fderiv ℝ x p v` in the standard coordinate basis of `CoordinateSpace n`. -/
theorem fderiv_eq_sum_single (x : TauCeti.CoordinateSpace n → F)
    (p v : TauCeti.CoordinateSpace n) :
    fderiv ℝ x p v = ∑ i : Fin n, v i • fderiv ℝ x p (EuclideanSpace.single i 1) := by
  have hv : ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  calc
    fderiv ℝ x p v = fderiv ℝ x p (∑ i : Fin n, v i • EuclideanSpace.single i 1) := by rw [hv]
    _ = ∑ i : Fin n, v i • fderiv ℝ x p (EuclideanSpace.single i 1) := by simp [map_smul]

/-- The ambient inner product `⟪Dx(p) v, Dx(p) w⟫` equals
`ofLp v ⬝ᵥ (metricMatrix x p *ᵥ ofLp w)`. -/
theorem inner_fderiv_eq_dotProduct_metricMatrix_mulVec (x : TauCeti.CoordinateSpace n → F)
    (p v w : TauCeti.CoordinateSpace n) :
    inner ℝ (fderiv ℝ x p v) (fderiv ℝ x p w) = ofLp v ⬝ᵥ (metricMatrix x p *ᵥ ofLp w) := by
  rw [fderiv_eq_sum_single x p v, fderiv_eq_sum_single x p w, metricMatrix_eq_gram,
    ← Matrix.star_dotProduct_gram_mulVec]
  simp

/-- **Immersion criterion via `metricMatrix`.** At `p`, `metricMatrix x p` is positive definite
if and only if `fderiv ℝ x p` is injective. -/
theorem metricMatrix_posDef_iff (x : TauCeti.CoordinateSpace n → F)
    (p : TauCeti.CoordinateSpace n) :
    (metricMatrix x p).PosDef ↔ Injective (fderiv ℝ x p) := by
  rw [metricMatrix_eq_gram, Matrix.posDef_gram_iff_linearIndependent]
  refine ⟨fun hli ↦ ?_, fun hinj ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    rw [fderiv_eq_sum_single] at hv
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun i ↦ v i) hv
    ext i; exact hcoeff i
  · have hcomp : (fun i : Fin n ↦ fderiv ℝ x p (EuclideanSpace.single i 1)) =
        (fderiv ℝ x p : TauCeti.CoordinateSpace n →ₗ[ℝ] F) ∘
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := by
      funext i; simp [EuclideanSpace.basisFun_apply]
    rw [hcomp]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr hinj)

/-- Strict positivity of `det (metricMatrix x p)` is equivalent to injectivity of `fderiv ℝ x p`. -/
theorem metricMatrix_det_pos_iff (x : TauCeti.CoordinateSpace n → F)
    (p : TauCeti.CoordinateSpace n) :
    0 < (metricMatrix x p).det ↔ Injective (fderiv ℝ x p) := by
  rw [← metricMatrix_posDef_iff]
  exact ⟨fun hdet ↦ (metricMatrix_posSemidef x p).posDef_iff_det_ne_zero.mpr hdet.ne',
    fun hpd ↦ hpd.det_pos⟩

/-- **Regularity of `metricMatrix` entries.** If `x` is `C^(m + 1)` on an open subset `O`, then
each entry `p ↦ metricMatrix x p i j` is `C^m` on `O`. -/
theorem contDiffOn_metricMatrix_entry {m : ℕ∞ω} {x : TauCeti.CoordinateSpace n → F}
    {O : Set (TauCeti.CoordinateSpace n)} (hx : ContDiffOn ℝ (m + 1) x O) (hO : IsOpen O)
    (i j : Fin n) : ContDiffOn ℝ m (fun p ↦ metricMatrix x p i j) O := by
  have hfd : ContDiffOn ℝ m (fderiv ℝ x) O := hx.fderiv_of_isOpen hO le_rfl
  exact (hfd.clm_apply contDiffOn_const).inner ℝ (hfd.clm_apply contDiffOn_const)

/-- Global `C^m` regularity of `metricMatrix` entries for a `C^(m + 1)` map `x`. -/
theorem contDiff_metricMatrix_entry {m : ℕ∞ω} {x : TauCeti.CoordinateSpace n → F}
    (hx : ContDiff ℝ (m + 1) x) (i j : Fin n) : ContDiff ℝ m (fun p ↦ metricMatrix x p i j) := by
  rw [← contDiffOn_univ] at hx ⊢
  exact contDiffOn_metricMatrix_entry hx isOpen_univ i j

/-- **Bridge to `ParametricSurface.firstFundForm`.** For `x : CoordinateSpace 2 → ℝ³`,
`metricMatrix x p` coincides with `ParametricSurface.firstFundForm x p`. -/
theorem metricMatrix_eq_firstFundForm
    (x : TauCeti.CoordinateSpace 2 → EuclideanSpace ℝ (Fin 3))
    (p : TauCeti.CoordinateSpace 2) : metricMatrix x p = ParametricSurface.firstFundForm x p := by
  ext i j; simp [ParametricSurface.paramTangent_def]

/-- On `U : TopologicalSpace.Opens (TauCeti.CoordinateSpace n)`, `mvfderiv` of `x ∘ Subtype.val`
at `p : U` agrees with `fderiv ℝ x p`. -/
theorem mvfderiv_comp_subtype_val_apply (U : TopologicalSpace.Opens (TauCeti.CoordinateSpace n))
    (x : TauCeti.CoordinateSpace n → F) (p : U)
    (v : TangentSpace 𝓘(ℝ, TauCeti.CoordinateSpace n) p) :
    mvfderiv 𝓘(ℝ, TauCeti.CoordinateSpace n)
        (x ∘ (Subtype.val : U → TauCeti.CoordinateSpace n)) p v = fderiv ℝ x p v := by
  rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_comp_subtype_val_apply,
    mfderiv_eq_fderiv]
  rfl

/-- Restricting a `ContDiffOn ℝ k x U` map to `U : TopologicalSpace.Opens (CoordinateSpace n)`
yields a `ContMDiff` map. -/
theorem contMDiff_comp_subtype_val_of_contDiffOn {k : ℕ∞ω}
    {U : TopologicalSpace.Opens (TauCeti.CoordinateSpace n)}
    {x : TauCeti.CoordinateSpace n → F} (hx : ContDiffOn ℝ k x U) :
    ContMDiff 𝓘(ℝ, TauCeti.CoordinateSpace n) 𝓘(ℝ, F) k
      (x ∘ (Subtype.val : U → TauCeti.CoordinateSpace n)) :=
  hx.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun p ↦ p.2

/-- On `U : TopologicalSpace.Opens (TauCeti.CoordinateSpace n)`, injectivity of `mvfderiv` of
`x ∘ Subtype.val` at `p : U` is equivalent to `(metricMatrix x p).PosDef`. -/
theorem injective_mvfderiv_comp_subtype_val_iff_posDef
    (U : TopologicalSpace.Opens (TauCeti.CoordinateSpace n))
    (x : TauCeti.CoordinateSpace n → F) (p : U) :
    Injective (mvfderiv 𝓘(ℝ, TauCeti.CoordinateSpace n)
        (x ∘ (Subtype.val : U → TauCeti.CoordinateSpace n)) p) ↔ (metricMatrix x p).PosDef := by
  rw [metricMatrix_posDef_iff]
  refine ⟨fun hinj v w hvw ↦ hinj ?_, fun hinj v w hvw ↦ hinj ?_⟩
  · exact (mvfderiv_comp_subtype_val_apply U x p v).trans
      (hvw.trans (mvfderiv_comp_subtype_val_apply U x p w).symm)
  · exact (mvfderiv_comp_subtype_val_apply U x p v).symm.trans
      (hvw.trans (mvfderiv_comp_subtype_val_apply U x p w))

/-- **Bridge to `TauCeti.inducedRiemannianMetric`.** On an open submanifold
`U : TopologicalSpace.Opens (TauCeti.CoordinateSpace n)`, the Riemannian metric induced by an
immersion `x ∘ Subtype.val : U → F` pairs tangent vectors `v, w` at `p : U` via
`ofLp v ⬝ᵥ (metricMatrix x p *ᵥ ofLp w)`. -/
theorem inducedRiemannianMetric_inner_eq_metricMatrix {m : ℕ∞ω}
    (U : TopologicalSpace.Opens (TauCeti.CoordinateSpace n)) (x : TauCeti.CoordinateSpace n → F)
    (hf : ContMDiff 𝓘(ℝ, TauCeti.CoordinateSpace n) 𝓘(ℝ, F) (m + 1)
      (x ∘ (Subtype.val : U → TauCeti.CoordinateSpace n)))
    (hinj : ∀ q : U, Injective (mvfderiv 𝓘(ℝ, TauCeti.CoordinateSpace n)
      (x ∘ (Subtype.val : U → TauCeti.CoordinateSpace n)) q))
    (p : U) (v w : TangentSpace 𝓘(ℝ, TauCeti.CoordinateSpace n) p) :
    (TauCeti.inducedRiemannianMetric
        (x ∘ (Subtype.val : U → TauCeti.CoordinateSpace n)) hf hinj).inner p v w =
      ofLp (v : TauCeti.CoordinateSpace n) ⬝ᵥ
        (metricMatrix x p *ᵥ ofLp (w : TauCeti.CoordinateSpace n)) :=
  (TauCeti.inducedRiemannianMetric_inner _ hf hinj p v w).trans <|
    (congrArg₂ (inner ℝ) (mvfderiv_comp_subtype_val_apply U x p v)
      (mvfderiv_comp_subtype_val_apply U x p w)).trans
      (inner_fderiv_eq_dotProduct_metricMatrix_mulVec x p v w)

/-- Evaluating `TauCeti.inducedRiemannianMetric` on standard coordinate basis vectors at `p : U`
recovers `metricMatrix x p i j`. -/
theorem inducedRiemannianMetric_inner_single_eq_metricMatrix {m : ℕ∞ω}
    (U : TopologicalSpace.Opens (TauCeti.CoordinateSpace n)) (x : TauCeti.CoordinateSpace n → F)
    (hf : ContMDiff 𝓘(ℝ, TauCeti.CoordinateSpace n) 𝓘(ℝ, F) (m + 1)
      (x ∘ (Subtype.val : U → TauCeti.CoordinateSpace n)))
    (hinj : ∀ q : U, Injective (mvfderiv 𝓘(ℝ, TauCeti.CoordinateSpace n)
      (x ∘ (Subtype.val : U → TauCeti.CoordinateSpace n)) q))
    (p : U) (i j : Fin n) :
    (TauCeti.inducedRiemannianMetric
        (x ∘ (Subtype.val : U → TauCeti.CoordinateSpace n)) hf hinj).inner p
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = metricMatrix x p i j :=
  (TauCeti.inducedRiemannianMetric_inner _ hf hinj p _ _).trans
    (congrArg₂ (inner ℝ)
      (mvfderiv_comp_subtype_val_apply U x p (EuclideanSpace.single i 1))
      (mvfderiv_comp_subtype_val_apply U x p (EuclideanSpace.single j 1)))

end MetricMatrix

/-! ### Curve velocity pullback -/

section CurveVelocity

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Pullback curve speed squared.** If `x : TauCeti.CoordinateSpace n → F` is differentiable at
`c t` and `HasDerivAt c c' t`, then `‖deriv (x ∘ c) t‖ ^ 2` equals the metric quadratic form
`ofLp c' ⬝ᵥ (metricMatrix x (c t) *ᵥ ofLp c')`. -/
theorem norm_deriv_comp_sq_eq_dotProduct_metricMatrix
    {x : TauCeti.CoordinateSpace n → F} {c : ℝ → TauCeti.CoordinateSpace n}
    {c' : TauCeti.CoordinateSpace n} {t : ℝ}
    (hx : DifferentiableAt ℝ x (c t)) (hc : HasDerivAt c c' t) :
    ‖deriv (x ∘ c) t‖ ^ 2 = ofLp c' ⬝ᵥ (metricMatrix x (c t) *ᵥ ofLp c') := by
  have hxc : deriv (x ∘ c) t = fderiv ℝ x (c t) c' :=
    (hx.hasFDerivAt.comp_hasDerivAt t hc).deriv
  rw [hxc, ← real_inner_self_eq_norm_sq, inner_fderiv_eq_dotProduct_metricMatrix_mulVec]

/-- Two-dimensional expansion `ofLp v ⬝ᵥ (metricMatrix x p *ᵥ ofLp v) = g₀₀ v₀² + 2 g₀₁ v₀ v₁ +
g₁₁ v₁²`. -/
theorem dotProduct_metricMatrix_mulVec_fin_two
    (x : TauCeti.CoordinateSpace 2 → F) (p v : TauCeti.CoordinateSpace 2) :
    ofLp v ⬝ᵥ (metricMatrix x p *ᵥ ofLp v) =
      metricMatrix x p 0 0 * v 0 ^ 2 + 2 * metricMatrix x p 0 1 * v 0 * v 1 +
        metricMatrix x p 1 1 * v 1 ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two]
  rw [metricMatrix_comm x p 1 0]
  ring

/-- **Two-dimensional pullback curve speed squared.** If `x` is differentiable at `c t` and
`HasDerivAt c c' t`, then
`‖deriv (x ∘ c) t‖ ^ 2 = g₀₀ (c' 0)² + 2 g₀₁ (c' 0) (c' 1) + g₁₁ (c' 1)²`. -/
theorem norm_deriv_comp_sq_fin_two
    {x : TauCeti.CoordinateSpace 2 → F} {c : ℝ → TauCeti.CoordinateSpace 2}
    {c' : TauCeti.CoordinateSpace 2} {t : ℝ}
    (hx : DifferentiableAt ℝ x (c t)) (hc : HasDerivAt c c' t) :
    ‖deriv (x ∘ c) t‖ ^ 2 =
      metricMatrix x (c t) 0 0 * c' 0 ^ 2 + 2 * metricMatrix x (c t) 0 1 * c' 0 * c' 1 +
        metricMatrix x (c t) 1 1 * c' 1 ^ 2 := by
  rw [norm_deriv_comp_sq_eq_dotProduct_metricMatrix hx hc, dotProduct_metricMatrix_mulVec_fin_two]

end CurveVelocity

/-! ### Canonical parametrization predicates and structural hierarchy -/

section ParametrizationsGeneral

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `x` is an **orthogonal parametrization** on `O` if all off-diagonal metric entries vanish on
`O`. -/
@[expose] def IsOrthogonalParamOn (x : TauCeti.CoordinateSpace n → F)
    (O : Set (TauCeti.CoordinateSpace n)) : Prop :=
  ∀ p ∈ O, ∀ i j : Fin n, i ≠ j → metricMatrix x p i j = 0

theorem isOrthogonalParamOn_def (x : TauCeti.CoordinateSpace n → F)
    (O : Set (TauCeti.CoordinateSpace n)) :
    IsOrthogonalParamOn x O = (∀ p ∈ O, ∀ i j : Fin n, i ≠ j → metricMatrix x p i j = 0) := rfl

@[grind =]
theorem isOrthogonalParamOn_iff {x : TauCeti.CoordinateSpace n → F}
    {O : Set (TauCeti.CoordinateSpace n)} :
    IsOrthogonalParamOn x O ↔ ∀ p ∈ O, ∀ i j : Fin n, i ≠ j → metricMatrix x p i j = 0 := Iff.rfl

/-- `IsOrthogonalParamOn` restricts to subsets. -/
theorem IsOrthogonalParamOn.mono {x : TauCeti.CoordinateSpace n → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace n)} (h : IsOrthogonalParamOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsOrthogonalParamOn x O₁ := fun p hp ↦ h p (hsub hp)

/-- At an orthogonal point `p ∈ O`, the metric quadratic form reduces to
`∑ k, metricMatrix x p k k * v k ^ 2`. -/
theorem dotProduct_metricMatrix_mulVec_of_isOrthogonalParamOn
    {x : TauCeti.CoordinateSpace n → F} {O : Set (TauCeti.CoordinateSpace n)}
    (horth : IsOrthogonalParamOn x O) {p : TauCeti.CoordinateSpace n} (hp : p ∈ O)
    (v : TauCeti.CoordinateSpace n) :
    ofLp v ⬝ᵥ (metricMatrix x p *ᵥ ofLp v) = ∑ k : Fin n, metricMatrix x p k k * v k ^ 2 := by
  simp only [dotProduct, mulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrow : ∑ j : Fin n, metricMatrix x p k j * v j = metricMatrix x p k k * v k := by
    rw [Finset.sum_eq_single k]
    · intro j _ hjk; rw [horth p hp k j hjk.symm, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hrow]; ring

/-- Along a curve in an orthogonal parametrization domain `O`, squared speed equals
`∑ k, metricMatrix x (c t) k k * c' k ^ 2`. -/
theorem norm_deriv_comp_sq_of_isOrthogonalParamOn
    {x : TauCeti.CoordinateSpace n → F} {O : Set (TauCeti.CoordinateSpace n)}
    {c : ℝ → TauCeti.CoordinateSpace n} {c' : TauCeti.CoordinateSpace n} {t : ℝ}
    (horth : IsOrthogonalParamOn x O) (hmem : c t ∈ O)
    (hx : DifferentiableAt ℝ x (c t)) (hc : HasDerivAt c c' t) :
    ‖deriv (x ∘ c) t‖ ^ 2 = ∑ k : Fin n, metricMatrix x (c t) k k * c' k ^ 2 := by
  rw [norm_deriv_comp_sq_eq_dotProduct_metricMatrix hx hc,
    dotProduct_metricMatrix_mulVec_of_isOrthogonalParamOn horth hmem]

/-- `x` is an **isothermal (conformal) parametrization** on `O` if it is orthogonal on `O` and
all diagonal metric entries coincide at each `p ∈ O`. -/
@[expose] def IsIsothermalParamOn (x : TauCeti.CoordinateSpace n → F)
    (O : Set (TauCeti.CoordinateSpace n)) : Prop :=
  IsOrthogonalParamOn x O ∧ ∀ p ∈ O, ∀ i j : Fin n, metricMatrix x p i i = metricMatrix x p j j

theorem isIsothermalParamOn_def (x : TauCeti.CoordinateSpace n → F)
    (O : Set (TauCeti.CoordinateSpace n)) :
    IsIsothermalParamOn x O = (IsOrthogonalParamOn x O ∧
      ∀ p ∈ O, ∀ i j : Fin n, metricMatrix x p i i = metricMatrix x p j j) := rfl

@[grind =]
theorem isIsothermalParamOn_iff {x : TauCeti.CoordinateSpace n → F}
    {O : Set (TauCeti.CoordinateSpace n)} :
    IsIsothermalParamOn x O ↔ IsOrthogonalParamOn x O ∧
      ∀ p ∈ O, ∀ i j : Fin n, metricMatrix x p i i = metricMatrix x p j j := Iff.rfl

/-- Every isothermal parametrization on `O` is orthogonal on `O`. -/
theorem IsIsothermalParamOn.isOrthogonalParamOn {x : TauCeti.CoordinateSpace n → F}
    {O : Set (TauCeti.CoordinateSpace n)} (h : IsIsothermalParamOn x O) :
    IsOrthogonalParamOn x O := h.1

/-- `IsIsothermalParamOn` restricts to subsets. -/
theorem IsIsothermalParamOn.mono {x : TauCeti.CoordinateSpace n → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace n)} (h : IsIsothermalParamOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsIsothermalParamOn x O₁ :=
  ⟨h.1.mono hsub, fun p hp ↦ h.2 p (hsub hp)⟩

/-- Scalar conformal-factor characterization of `IsIsothermalParamOn x O`. -/
theorem isIsothermalParamOn_iff_exists_conformalFactor
    {x : TauCeti.CoordinateSpace n → F} {O : Set (TauCeti.CoordinateSpace n)} :
    IsIsothermalParamOn x O ↔ IsOrthogonalParamOn x O ∧
      ∃ c : TauCeti.CoordinateSpace n → ℝ, ∀ p ∈ O, ∀ i : Fin n, metricMatrix x p i i = c p := by
  rw [isIsothermalParamOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ p hp i j ↦ by
    rw [hc p hp i, hc p hp j]⟩
  cases n with
  | zero => exact ⟨fun _ ↦ 0, fun _ _ i ↦ Fin.elim0 i⟩
  | succ m => exact ⟨fun p ↦ metricMatrix x p 0 0, fun p hp i ↦ heq p hp i 0⟩

/-- `x` is an **orthogonal Liouville parametrization** on `O` if it is orthogonal on `O` and
`metricMatrix x p k k = ∑ i, U i k (p i)` on `O` for univariate `U : Fin n → Fin n → ℝ → ℝ`. -/
@[expose] def IsOrthogonalLiouvilleOn (x : TauCeti.CoordinateSpace n → F)
    (O : Set (TauCeti.CoordinateSpace n)) : Prop :=
  IsOrthogonalParamOn x O ∧
    ∃ U : Fin n → Fin n → ℝ → ℝ, ∀ p ∈ O, ∀ k : Fin n,
      metricMatrix x p k k = ∑ i : Fin n, U i k (p i)

theorem isOrthogonalLiouvilleOn_def (x : TauCeti.CoordinateSpace n → F)
    (O : Set (TauCeti.CoordinateSpace n)) :
    IsOrthogonalLiouvilleOn x O = (IsOrthogonalParamOn x O ∧
      ∃ U : Fin n → Fin n → ℝ → ℝ, ∀ p ∈ O, ∀ k : Fin n,
        metricMatrix x p k k = ∑ i : Fin n, U i k (p i)) := rfl

@[grind =]
theorem isOrthogonalLiouvilleOn_iff {x : TauCeti.CoordinateSpace n → F}
    {O : Set (TauCeti.CoordinateSpace n)} :
    IsOrthogonalLiouvilleOn x O ↔ IsOrthogonalParamOn x O ∧
      ∃ U : Fin n → Fin n → ℝ → ℝ, ∀ p ∈ O, ∀ k : Fin n,
        metricMatrix x p k k = ∑ i : Fin n, U i k (p i) := Iff.rfl

/-- Every orthogonal Liouville parametrization on `O` is orthogonal on `O`. -/
theorem IsOrthogonalLiouvilleOn.isOrthogonalParamOn {x : TauCeti.CoordinateSpace n → F}
    {O : Set (TauCeti.CoordinateSpace n)} (h : IsOrthogonalLiouvilleOn x O) :
    IsOrthogonalParamOn x O := h.1

/-- `IsOrthogonalLiouvilleOn` restricts to subsets. -/
theorem IsOrthogonalLiouvilleOn.mono {x : TauCeti.CoordinateSpace n → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace n)} (h : IsOrthogonalLiouvilleOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsOrthogonalLiouvilleOn x O₁ :=
  let ⟨horth, U, hU⟩ := h
  ⟨horth.mono hsub, U, fun p hp ↦ hU p (hsub hp)⟩

/-- `x` is an **isothermal Liouville parametrization** on `O` if it is isothermal on `O` and
`metricMatrix x p k k = ∑ i, U i (p i)` on `O` for univariate `U : Fin n → ℝ → ℝ`. -/
@[expose] def IsIsothermalLiouvilleOn (x : TauCeti.CoordinateSpace n → F)
    (O : Set (TauCeti.CoordinateSpace n)) : Prop :=
  IsIsothermalParamOn x O ∧
    ∃ U : Fin n → ℝ → ℝ, ∀ p ∈ O, ∀ k : Fin n, metricMatrix x p k k = ∑ i : Fin n, U i (p i)

theorem isIsothermalLiouvilleOn_def (x : TauCeti.CoordinateSpace n → F)
    (O : Set (TauCeti.CoordinateSpace n)) :
    IsIsothermalLiouvilleOn x O = (IsIsothermalParamOn x O ∧
      ∃ U : Fin n → ℝ → ℝ, ∀ p ∈ O, ∀ k : Fin n, metricMatrix x p k k = ∑ i : Fin n, U i (p i)) :=
  rfl

@[grind =]
theorem isIsothermalLiouvilleOn_iff {x : TauCeti.CoordinateSpace n → F}
    {O : Set (TauCeti.CoordinateSpace n)} :
    IsIsothermalLiouvilleOn x O ↔ IsIsothermalParamOn x O ∧
      ∃ U : Fin n → ℝ → ℝ, ∀ p ∈ O, ∀ k : Fin n, metricMatrix x p k k = ∑ i : Fin n, U i (p i) :=
  Iff.rfl

/-- Every isothermal Liouville parametrization on `O` is isothermal on `O`. -/
theorem IsIsothermalLiouvilleOn.isIsothermalParamOn {x : TauCeti.CoordinateSpace n → F}
    {O : Set (TauCeti.CoordinateSpace n)} (h : IsIsothermalLiouvilleOn x O) :
    IsIsothermalParamOn x O := h.1

/-- Every isothermal Liouville parametrization on `O` is orthogonal on `O`. -/
theorem IsIsothermalLiouvilleOn.isOrthogonalParamOn {x : TauCeti.CoordinateSpace n → F}
    {O : Set (TauCeti.CoordinateSpace n)} (h : IsIsothermalLiouvilleOn x O) :
    IsOrthogonalParamOn x O := h.1.isOrthogonalParamOn

/-- Every isothermal Liouville parametrization on `O` is an orthogonal Liouville parametrization
on `O`. -/
theorem IsIsothermalLiouvilleOn.isOrthogonalLiouvilleOn {x : TauCeti.CoordinateSpace n → F}
    {O : Set (TauCeti.CoordinateSpace n)} (h : IsIsothermalLiouvilleOn x O) :
    IsOrthogonalLiouvilleOn x O :=
  let ⟨hiso, U, hU⟩ := h
  ⟨hiso.isOrthogonalParamOn, fun i _ ↦ U i, hU⟩

/-- `IsIsothermalLiouvilleOn` restricts to subsets. -/
theorem IsIsothermalLiouvilleOn.mono {x : TauCeti.CoordinateSpace n → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace n)} (h : IsIsothermalLiouvilleOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsIsothermalLiouvilleOn x O₁ :=
  let ⟨hiso, U, hU⟩ := h
  ⟨hiso.mono hsub, U, fun p hp ↦ hU p (hsub hp)⟩

end ParametrizationsGeneral

/-! ### Two-dimensional Clairaut, cross-Liouville, and Stäckel parametrizations -/

section ParametrizationsSurface

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- In dimension `2`, orthogonality on `O` is equivalent to `metricMatrix x p 0 1 = 0` on `O`. -/
theorem isOrthogonalParamOn_fin_two_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsOrthogonalParamOn x O ↔ ∀ p ∈ O, metricMatrix x p 0 1 = 0 := by
  refine ⟨fun h p hp ↦ h p hp 0 1 (by decide), fun h p hp i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h p hp
  · rw [metricMatrix_comm]; exact h p hp
  · exact absurd rfl hij

/-- In dimension `2`, isothermality on `O` is equivalent to `g₀₁ = 0` and `g₀₀ = g₁₁` on `O`. -/
theorem isIsothermalParamOn_fin_two_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsIsothermalParamOn x O ↔ (∀ p ∈ O, metricMatrix x p 0 1 = 0) ∧
      ∀ p ∈ O, metricMatrix x p 0 0 = metricMatrix x p 1 1 := by
  rw [isIsothermalParamOn_iff, isOrthogonalParamOn_fin_two_iff]
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ h p hp 0 1, fun h p hp i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact h p hp
  · exact (h p hp).symm
  · rfl

/-- Two-dimensional characterization of `IsOrthogonalLiouvilleOn`:
`g₀₀(u, v) = U₁(u) + V₁(v)` and `g₁₁(u, v) = U₂(u) + V₂(v)` with `g₀₁ = 0`. -/
theorem isOrthogonalLiouvilleOn_fin_two_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsOrthogonalLiouvilleOn x O ↔ IsOrthogonalParamOn x O ∧
      ∃ U₁ V₁ U₂ V₂ : ℝ → ℝ, ∀ p ∈ O,
        metricMatrix x p 0 0 = U₁ (p 0) + V₁ (p 1) ∧
          metricMatrix x p 1 1 = U₂ (p 0) + V₂ (p 1) := by
  rw [isOrthogonalLiouvilleOn_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU⟩
    exact ⟨U 0 0, U 1 0, U 0 1, U 1 1, fun p hp ↦
      ⟨by simpa only [Fin.sum_univ_two] using hU p hp 0,
        by simpa only [Fin.sum_univ_two] using hU p hp 1⟩⟩
  · rintro ⟨U₁, V₁, U₂, V₂, hUV⟩
    refine ⟨fun i k ↦ if i = 0 then (if k = 0 then U₁ else U₂) else (if k = 0 then V₁ else V₂),
      fun p hp k ↦ ?_⟩
    fin_cases k
    · simpa [Fin.sum_univ_two] using (hUV p hp).1
    · simpa [Fin.sum_univ_two] using (hUV p hp).2

/-- Two-dimensional characterization of `IsIsothermalLiouvilleOn`:
`g₀₀(u, v) = g₁₁(u, v) = U(u) + V(v)` with `g₀₁ = 0`. -/
theorem isIsothermalLiouvilleOn_fin_two_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsIsothermalLiouvilleOn x O ↔ IsIsothermalParamOn x O ∧
      ∃ U V : ℝ → ℝ, ∀ p ∈ O,
        metricMatrix x p 0 0 = U (p 0) + V (p 1) ∧ metricMatrix x p 1 1 = U (p 0) + V (p 1) := by
  rw [isIsothermalLiouvilleOn_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU⟩
    exact ⟨U 0, U 1, fun p hp ↦
      ⟨by simpa only [Fin.sum_univ_two] using hU p hp 0,
        by simpa only [Fin.sum_univ_two] using hU p hp 1⟩⟩
  · rintro ⟨U, V, hUV⟩
    refine ⟨![U, V], fun p hp k ↦ ?_⟩
    fin_cases k
    · simpa [Fin.sum_univ_two] using (hUV p hp).1
    · simpa [Fin.sum_univ_two] using (hUV p hp).2

/-- `x` is an **orthogonal Clairaut parametrization in `u`** on `O` if `g₀₁ = 0`,
`g₀₀ = U₁(p 0)`, and `g₁₁ = U₂(p 0)` on `O`. -/
@[expose] def IsOrthogonalClairautFstOn (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) : Prop :=
  IsOrthogonalParamOn x O ∧
    ∃ U₁ U₂ : ℝ → ℝ, ∀ p ∈ O, metricMatrix x p 0 0 = U₁ (p 0) ∧ metricMatrix x p 1 1 = U₂ (p 0)

theorem isOrthogonalClairautFstOn_def (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) :
    IsOrthogonalClairautFstOn x O = (IsOrthogonalParamOn x O ∧
      ∃ U₁ U₂ : ℝ → ℝ, ∀ p ∈ O,
        metricMatrix x p 0 0 = U₁ (p 0) ∧ metricMatrix x p 1 1 = U₂ (p 0)) := rfl

@[grind =]
theorem isOrthogonalClairautFstOn_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsOrthogonalClairautFstOn x O ↔ IsOrthogonalParamOn x O ∧
      ∃ U₁ U₂ : ℝ → ℝ, ∀ p ∈ O,
        metricMatrix x p 0 0 = U₁ (p 0) ∧ metricMatrix x p 1 1 = U₂ (p 0) := Iff.rfl

/-- Every orthogonal Clairaut parametrization in `u` is orthogonal. -/
theorem IsOrthogonalClairautFstOn.isOrthogonalParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalClairautFstOn x O) :
    IsOrthogonalParamOn x O := h.1

/-- `IsOrthogonalClairautFstOn` restricts to subsets. -/
theorem IsOrthogonalClairautFstOn.mono {x : TauCeti.CoordinateSpace 2 → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalClairautFstOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsOrthogonalClairautFstOn x O₁ :=
  let ⟨horth, U₁, U₂, hU⟩ := h
  ⟨horth.mono hsub, U₁, U₂, fun p hp ↦ hU p (hsub hp)⟩

/-- Every orthogonal Clairaut parametrization in `u` is an orthogonal Liouville parametrization. -/
theorem IsOrthogonalClairautFstOn.isOrthogonalLiouvilleOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalClairautFstOn x O) :
    IsOrthogonalLiouvilleOn x O := by
  rcases h with ⟨horth, U₁, U₂, hU⟩
  rw [isOrthogonalLiouvilleOn_fin_two_iff]
  exact ⟨horth, U₁, fun _ ↦ 0, U₂, fun _ ↦ 0, fun p hp ↦
    ⟨by rw [add_zero]; exact (hU p hp).1, by rw [add_zero]; exact (hU p hp).2⟩⟩

/-- `x` is an **orthogonal Clairaut parametrization in `v`** on `O` if `g₀₁ = 0`,
`g₀₀ = V₁(p 1)`, and `g₁₁ = V₂(p 1)` on `O`. -/
@[expose] def IsOrthogonalClairautSndOn (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) : Prop :=
  IsOrthogonalParamOn x O ∧
    ∃ V₁ V₂ : ℝ → ℝ, ∀ p ∈ O, metricMatrix x p 0 0 = V₁ (p 1) ∧ metricMatrix x p 1 1 = V₂ (p 1)

theorem isOrthogonalClairautSndOn_def (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) :
    IsOrthogonalClairautSndOn x O = (IsOrthogonalParamOn x O ∧
      ∃ V₁ V₂ : ℝ → ℝ, ∀ p ∈ O,
        metricMatrix x p 0 0 = V₁ (p 1) ∧ metricMatrix x p 1 1 = V₂ (p 1)) := rfl

@[grind =]
theorem isOrthogonalClairautSndOn_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsOrthogonalClairautSndOn x O ↔ IsOrthogonalParamOn x O ∧
      ∃ V₁ V₂ : ℝ → ℝ, ∀ p ∈ O,
        metricMatrix x p 0 0 = V₁ (p 1) ∧ metricMatrix x p 1 1 = V₂ (p 1) := Iff.rfl

/-- Every orthogonal Clairaut parametrization in `v` is orthogonal. -/
theorem IsOrthogonalClairautSndOn.isOrthogonalParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalClairautSndOn x O) :
    IsOrthogonalParamOn x O := h.1

/-- `IsOrthogonalClairautSndOn` restricts to subsets. -/
theorem IsOrthogonalClairautSndOn.mono {x : TauCeti.CoordinateSpace 2 → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalClairautSndOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsOrthogonalClairautSndOn x O₁ :=
  let ⟨horth, V₁, V₂, hV⟩ := h
  ⟨horth.mono hsub, V₁, V₂, fun p hp ↦ hV p (hsub hp)⟩

/-- Every orthogonal Clairaut parametrization in `v` is an orthogonal Liouville parametrization. -/
theorem IsOrthogonalClairautSndOn.isOrthogonalLiouvilleOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalClairautSndOn x O) :
    IsOrthogonalLiouvilleOn x O := by
  rcases h with ⟨horth, V₁, V₂, hV⟩
  rw [isOrthogonalLiouvilleOn_fin_two_iff]
  exact ⟨horth, fun _ ↦ 0, V₁, fun _ ↦ 0, V₂, fun p hp ↦
    ⟨by rw [zero_add]; exact (hV p hp).1, by rw [zero_add]; exact (hV p hp).2⟩⟩

/-- `x` is an **isothermal Clairaut parametrization in `u`** on `O` if it is isothermal on `O`
and `g₀₀ = g₁₁ = U(p 0)` on `O`. -/
@[expose] def IsIsothermalClairautFstOn (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) : Prop :=
  IsIsothermalParamOn x O ∧
    ∃ U : ℝ → ℝ, ∀ p ∈ O, metricMatrix x p 0 0 = U (p 0) ∧ metricMatrix x p 1 1 = U (p 0)

theorem isIsothermalClairautFstOn_def (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) :
    IsIsothermalClairautFstOn x O = (IsIsothermalParamOn x O ∧
      ∃ U : ℝ → ℝ, ∀ p ∈ O, metricMatrix x p 0 0 = U (p 0) ∧ metricMatrix x p 1 1 = U (p 0)) := rfl

@[grind =]
theorem isIsothermalClairautFstOn_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsIsothermalClairautFstOn x O ↔ IsIsothermalParamOn x O ∧
      ∃ U : ℝ → ℝ, ∀ p ∈ O, metricMatrix x p 0 0 = U (p 0) ∧ metricMatrix x p 1 1 = U (p 0) :=
  Iff.rfl

/-- Every isothermal Clairaut parametrization in `u` is isothermal. -/
theorem IsIsothermalClairautFstOn.isIsothermalParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautFstOn x O) :
    IsIsothermalParamOn x O := h.1

/-- `IsIsothermalClairautFstOn` restricts to subsets. -/
theorem IsIsothermalClairautFstOn.mono {x : TauCeti.CoordinateSpace 2 → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautFstOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsIsothermalClairautFstOn x O₁ :=
  let ⟨hiso, U, hU⟩ := h
  ⟨hiso.mono hsub, U, fun p hp ↦ hU p (hsub hp)⟩

/-- Every isothermal Clairaut parametrization in `u` is orthogonal Clairaut in `u`. -/
theorem IsIsothermalClairautFstOn.isOrthogonalClairautFstOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautFstOn x O) :
    IsOrthogonalClairautFstOn x O :=
  let ⟨hiso, U, hU⟩ := h
  ⟨hiso.isOrthogonalParamOn, U, U, hU⟩

/-- Every isothermal Clairaut parametrization in `u` is isothermal Liouville. -/
theorem IsIsothermalClairautFstOn.isIsothermalLiouvilleOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautFstOn x O) :
    IsIsothermalLiouvilleOn x O := by
  rcases h with ⟨hiso, U, hU⟩
  rw [isIsothermalLiouvilleOn_fin_two_iff]
  exact ⟨hiso, U, fun _ ↦ 0, fun p hp ↦
    ⟨by rw [add_zero]; exact (hU p hp).1, by rw [add_zero]; exact (hU p hp).2⟩⟩

/-- Every isothermal Clairaut parametrization in `u` is orthogonal Liouville. -/
theorem IsIsothermalClairautFstOn.isOrthogonalLiouvilleOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautFstOn x O) :
    IsOrthogonalLiouvilleOn x O :=
  h.isIsothermalLiouvilleOn.isOrthogonalLiouvilleOn

/-- `x` is an **isothermal Clairaut parametrization in `v`** on `O` if it is isothermal on `O`
and `g₀₀ = g₁₁ = V(p 1)` on `O`. -/
@[expose] def IsIsothermalClairautSndOn (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) : Prop :=
  IsIsothermalParamOn x O ∧
    ∃ V : ℝ → ℝ, ∀ p ∈ O, metricMatrix x p 0 0 = V (p 1) ∧ metricMatrix x p 1 1 = V (p 1)

theorem isIsothermalClairautSndOn_def (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) :
    IsIsothermalClairautSndOn x O = (IsIsothermalParamOn x O ∧
      ∃ V : ℝ → ℝ, ∀ p ∈ O, metricMatrix x p 0 0 = V (p 1) ∧ metricMatrix x p 1 1 = V (p 1)) := rfl

@[grind =]
theorem isIsothermalClairautSndOn_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsIsothermalClairautSndOn x O ↔ IsIsothermalParamOn x O ∧
      ∃ V : ℝ → ℝ, ∀ p ∈ O, metricMatrix x p 0 0 = V (p 1) ∧ metricMatrix x p 1 1 = V (p 1) :=
  Iff.rfl

/-- Every isothermal Clairaut parametrization in `v` is isothermal. -/
theorem IsIsothermalClairautSndOn.isIsothermalParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautSndOn x O) :
    IsIsothermalParamOn x O := h.1

/-- `IsIsothermalClairautSndOn` restricts to subsets. -/
theorem IsIsothermalClairautSndOn.mono {x : TauCeti.CoordinateSpace 2 → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautSndOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsIsothermalClairautSndOn x O₁ :=
  let ⟨hiso, V, hV⟩ := h
  ⟨hiso.mono hsub, V, fun p hp ↦ hV p (hsub hp)⟩

/-- Every isothermal Clairaut parametrization in `v` is orthogonal Clairaut in `v`. -/
theorem IsIsothermalClairautSndOn.isOrthogonalClairautSndOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautSndOn x O) :
    IsOrthogonalClairautSndOn x O :=
  let ⟨hiso, V, hV⟩ := h
  ⟨hiso.isOrthogonalParamOn, V, V, hV⟩

/-- Every isothermal Clairaut parametrization in `v` is isothermal Liouville. -/
theorem IsIsothermalClairautSndOn.isIsothermalLiouvilleOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautSndOn x O) :
    IsIsothermalLiouvilleOn x O := by
  rcases h with ⟨hiso, V, hV⟩
  rw [isIsothermalLiouvilleOn_fin_two_iff]
  exact ⟨hiso, fun _ ↦ 0, V, fun p hp ↦
    ⟨by rw [zero_add]; exact (hV p hp).1, by rw [zero_add]; exact (hV p hp).2⟩⟩

/-- Every isothermal Clairaut parametrization in `v` is orthogonal Liouville. -/
theorem IsIsothermalClairautSndOn.isOrthogonalLiouvilleOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautSndOn x O) :
    IsOrthogonalLiouvilleOn x O :=
  h.isIsothermalLiouvilleOn.isOrthogonalLiouvilleOn

/-- `x` is an **orthogonal cross-Liouville parametrization of `(U₁(u), V₂(v))` type** on `O` if
`ds² = U₁(u) du² + V₂(v) dv²` on `O`. -/
@[expose] def IsOrthogonalLiouvilleCrossFstSndOn (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) : Prop :=
  IsOrthogonalParamOn x O ∧
    ∃ U₁ V₂ : ℝ → ℝ, ∀ p ∈ O, metricMatrix x p 0 0 = U₁ (p 0) ∧ metricMatrix x p 1 1 = V₂ (p 1)

theorem isOrthogonalLiouvilleCrossFstSndOn_def (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) :
    IsOrthogonalLiouvilleCrossFstSndOn x O = (IsOrthogonalParamOn x O ∧
      ∃ U₁ V₂ : ℝ → ℝ, ∀ p ∈ O,
        metricMatrix x p 0 0 = U₁ (p 0) ∧ metricMatrix x p 1 1 = V₂ (p 1)) := rfl

@[grind =]
theorem isOrthogonalLiouvilleCrossFstSndOn_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsOrthogonalLiouvilleCrossFstSndOn x O ↔ IsOrthogonalParamOn x O ∧
      ∃ U₁ V₂ : ℝ → ℝ, ∀ p ∈ O,
        metricMatrix x p 0 0 = U₁ (p 0) ∧ metricMatrix x p 1 1 = V₂ (p 1) := Iff.rfl

/-- Every `(U₁(u), V₂(v))` cross-Liouville parametrization is orthogonal. -/
theorem IsOrthogonalLiouvilleCrossFstSndOn.isOrthogonalParamOn
    {x : TauCeti.CoordinateSpace 2 → F} {O : Set (TauCeti.CoordinateSpace 2)}
    (h : IsOrthogonalLiouvilleCrossFstSndOn x O) : IsOrthogonalParamOn x O := h.1

/-- `IsOrthogonalLiouvilleCrossFstSndOn` restricts to subsets. -/
theorem IsOrthogonalLiouvilleCrossFstSndOn.mono {x : TauCeti.CoordinateSpace 2 → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalLiouvilleCrossFstSndOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsOrthogonalLiouvilleCrossFstSndOn x O₁ :=
  let ⟨horth, U₁, V₂, hUV⟩ := h
  ⟨horth.mono hsub, U₁, V₂, fun p hp ↦ hUV p (hsub hp)⟩

/-- Every `(U₁(u), V₂(v))` cross-Liouville parametrization is orthogonal Liouville. -/
theorem IsOrthogonalLiouvilleCrossFstSndOn.isOrthogonalLiouvilleOn
    {x : TauCeti.CoordinateSpace 2 → F} {O : Set (TauCeti.CoordinateSpace 2)}
    (h : IsOrthogonalLiouvilleCrossFstSndOn x O) : IsOrthogonalLiouvilleOn x O := by
  rcases h with ⟨horth, U₁, V₂, hUV⟩
  rw [isOrthogonalLiouvilleOn_fin_two_iff]
  exact ⟨horth, U₁, fun _ ↦ 0, fun _ ↦ 0, V₂, fun p hp ↦
    ⟨by rw [add_zero]; exact (hUV p hp).1, by rw [zero_add]; exact (hUV p hp).2⟩⟩

/-- `x` is an **orthogonal cross-Liouville parametrization of `(V₁(v), U₂(u))` type** on `O` if
`ds² = V₁(v) du² + U₂(u) dv²` on `O`. -/
@[expose] def IsOrthogonalLiouvilleCrossSndFstOn (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) : Prop :=
  IsOrthogonalParamOn x O ∧
    ∃ V₁ U₂ : ℝ → ℝ, ∀ p ∈ O, metricMatrix x p 0 0 = V₁ (p 1) ∧ metricMatrix x p 1 1 = U₂ (p 0)

theorem isOrthogonalLiouvilleCrossSndFstOn_def (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) :
    IsOrthogonalLiouvilleCrossSndFstOn x O = (IsOrthogonalParamOn x O ∧
      ∃ V₁ U₂ : ℝ → ℝ, ∀ p ∈ O,
        metricMatrix x p 0 0 = V₁ (p 1) ∧ metricMatrix x p 1 1 = U₂ (p 0)) := rfl

@[grind =]
theorem isOrthogonalLiouvilleCrossSndFstOn_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsOrthogonalLiouvilleCrossSndFstOn x O ↔ IsOrthogonalParamOn x O ∧
      ∃ V₁ U₂ : ℝ → ℝ, ∀ p ∈ O,
        metricMatrix x p 0 0 = V₁ (p 1) ∧ metricMatrix x p 1 1 = U₂ (p 0) := Iff.rfl

/-- Every `(V₁(v), U₂(u))` cross-Liouville parametrization is orthogonal. -/
theorem IsOrthogonalLiouvilleCrossSndFstOn.isOrthogonalParamOn
    {x : TauCeti.CoordinateSpace 2 → F} {O : Set (TauCeti.CoordinateSpace 2)}
    (h : IsOrthogonalLiouvilleCrossSndFstOn x O) : IsOrthogonalParamOn x O := h.1

/-- `IsOrthogonalLiouvilleCrossSndFstOn` restricts to subsets. -/
theorem IsOrthogonalLiouvilleCrossSndFstOn.mono {x : TauCeti.CoordinateSpace 2 → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalLiouvilleCrossSndFstOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsOrthogonalLiouvilleCrossSndFstOn x O₁ :=
  let ⟨horth, V₁, U₂, hVU⟩ := h
  ⟨horth.mono hsub, V₁, U₂, fun p hp ↦ hVU p (hsub hp)⟩

/-- Every `(V₁(v), U₂(u))` cross-Liouville parametrization is orthogonal Liouville. -/
theorem IsOrthogonalLiouvilleCrossSndFstOn.isOrthogonalLiouvilleOn
    {x : TauCeti.CoordinateSpace 2 → F} {O : Set (TauCeti.CoordinateSpace 2)}
    (h : IsOrthogonalLiouvilleCrossSndFstOn x O) : IsOrthogonalLiouvilleOn x O := by
  rcases h with ⟨horth, V₁, U₂, hVU⟩
  rw [isOrthogonalLiouvilleOn_fin_two_iff]
  exact ⟨horth, fun _ ↦ 0, V₁, U₂, fun _ ↦ 0, fun p hp ↦
    ⟨by rw [zero_add]; exact (hVU p hp).1, by rw [add_zero]; exact (hVU p hp).2⟩⟩

/-- `x` is a **Stäckel parametrization** on `O` if it is orthogonal on `O` and there exist
`U, V, U₁, V₁ : ℝ → ℝ` with `U₁(p 0) ≠ 0` and `V₁(p 1) ≠ 0` on `O` such that, setting
`det = U(p 0) V₁(p 1) - V(p 1) U₁(p 0)`, we have `g₀₀ = det / V₁(p 1)` and
`g₁₁ = -det / U₁(p 0)` on `O`. -/
@[expose] def IsStackelParamOn (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) : Prop :=
  IsOrthogonalParamOn x O ∧
    ∃ U V U₁ V₁ : ℝ → ℝ,
      (∀ p ∈ O, U₁ (p 0) ≠ 0 ∧ V₁ (p 1) ≠ 0) ∧
      ∀ p ∈ O,
        let det := U (p 0) * V₁ (p 1) - V (p 1) * U₁ (p 0)
        metricMatrix x p 0 0 = det / V₁ (p 1) ∧ metricMatrix x p 1 1 = -det / U₁ (p 0)

theorem isStackelParamOn_def (x : TauCeti.CoordinateSpace 2 → F)
    (O : Set (TauCeti.CoordinateSpace 2)) :
    IsStackelParamOn x O = (IsOrthogonalParamOn x O ∧
      ∃ U V U₁ V₁ : ℝ → ℝ, (∀ p ∈ O, U₁ (p 0) ≠ 0 ∧ V₁ (p 1) ≠ 0) ∧
        ∀ p ∈ O, let det := U (p 0) * V₁ (p 1) - V (p 1) * U₁ (p 0)
          metricMatrix x p 0 0 = det / V₁ (p 1) ∧ metricMatrix x p 1 1 = -det / U₁ (p 0)) := rfl

@[grind =]
theorem isStackelParamOn_iff {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsStackelParamOn x O ↔ IsOrthogonalParamOn x O ∧
      ∃ U V U₁ V₁ : ℝ → ℝ, (∀ p ∈ O, U₁ (p 0) ≠ 0 ∧ V₁ (p 1) ≠ 0) ∧
        ∀ p ∈ O, let det := U (p 0) * V₁ (p 1) - V (p 1) * U₁ (p 0)
          metricMatrix x p 0 0 = det / V₁ (p 1) ∧ metricMatrix x p 1 1 = -det / U₁ (p 0) := Iff.rfl

/-- Every Stäckel parametrization on `O` is orthogonal on `O`. -/
theorem IsStackelParamOn.isOrthogonalParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsStackelParamOn x O) :
    IsOrthogonalParamOn x O := h.1

/-- `IsStackelParamOn` restricts to subsets. -/
theorem IsStackelParamOn.mono {x : TauCeti.CoordinateSpace 2 → F}
    {O₁ O₂ : Set (TauCeti.CoordinateSpace 2)} (h : IsStackelParamOn x O₂)
    (hsub : O₁ ⊆ O₂) : IsStackelParamOn x O₁ := by
  rcases h with ⟨horth, U, V, U₁, V₁, hne, hdet⟩
  exact ⟨horth.mono hsub, U, V, U₁, V₁, fun p hp ↦ hne p (hsub hp), fun p hp ↦ hdet p (hsub hp)⟩

/-- **Multiplicative Stäckel factorization.** `x` is a Stäckel parametrization on `O` if and only
if it is orthogonal on `O` and there exist `A, B, α, β : ℝ → ℝ` with `α(p 0) ≠ 0` and
`β(p 1) ≠ 0` on `O` such that `g₀₀ = (A(u) + B(v)) α(u)` and `g₁₁ = (A(u) + B(v)) β(v)`. -/
theorem isStackelParamOn_iff_factor {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} :
    IsStackelParamOn x O ↔ IsOrthogonalParamOn x O ∧
      ∃ A B α β : ℝ → ℝ, (∀ p ∈ O, α (p 0) ≠ 0 ∧ β (p 1) ≠ 0) ∧
        ∀ p ∈ O, metricMatrix x p 0 0 = (A (p 0) + B (p 1)) * α (p 0) ∧
          metricMatrix x p 1 1 = (A (p 0) + B (p 1)) * β (p 1) := by
  rw [isStackelParamOn_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, V, U₁, V₁, hne, hdet⟩
    refine ⟨fun u ↦ U u / U₁ u, fun v ↦ -(V v / V₁ v), U₁, fun v ↦ -V₁ v,
      fun p hp ↦ ⟨(hne p hp).1, neg_ne_zero.mpr (hne p hp).2⟩, fun p hp ↦ ?_⟩
    obtain ⟨hU₁, hV₁⟩ := hne p hp
    obtain ⟨hg₀, hg₁⟩ := hdet p hp
    dsimp only at hg₀ hg₁; rw [hg₀, hg₁]
    constructor <;> field_simp <;> ring
  · rintro ⟨A, B, α, β, hne, hfac⟩
    refine ⟨fun u ↦ A u * α u, fun v ↦ B v * β v, α, fun v ↦ -β v,
      fun p hp ↦ ⟨(hne p hp).1, neg_ne_zero.mpr (hne p hp).2⟩, fun p hp ↦ ?_⟩
    obtain ⟨hα, hβ⟩ := hne p hp
    obtain ⟨hg₀, hg₁⟩ := hfac p hp
    have hβ' : -β (p 1) ≠ 0 := neg_ne_zero.mpr hβ
    dsimp only; rw [hg₀, hg₁]
    constructor <;> field_simp [hα, hβ, hβ'] <;> ring

/-- Every two-dimensional isothermal Liouville parametrization on `O` is Stäckel on `O`. -/
theorem IsIsothermalLiouvilleOn.isStackelParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalLiouvilleOn x O) :
    IsStackelParamOn x O := by
  rw [isIsothermalLiouvilleOn_fin_two_iff] at h
  rcases h with ⟨hiso, U, V, hUV⟩
  rw [isStackelParamOn_iff_factor]
  exact ⟨hiso.isOrthogonalParamOn, U, V, fun _ ↦ 1, fun _ ↦ 1,
    fun _ _ ↦ ⟨one_ne_zero, one_ne_zero⟩, fun p hp ↦
      ⟨by rw [mul_one]; exact (hUV p hp).1, by rw [mul_one]; exact (hUV p hp).2⟩⟩

/-- Every isothermal Clairaut parametrization in `u` is Stäckel. -/
theorem IsIsothermalClairautFstOn.isStackelParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautFstOn x O) :
    IsStackelParamOn x O := h.isIsothermalLiouvilleOn.isStackelParamOn

/-- Every isothermal Clairaut parametrization in `v` is Stäckel. -/
theorem IsIsothermalClairautSndOn.isStackelParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsIsothermalClairautSndOn x O) :
    IsStackelParamOn x O := h.isIsothermalLiouvilleOn.isStackelParamOn

/-- An orthogonal Clairaut parametrization in `u` with nonvanishing diagonal metric entries on `O`
is Stäckel on `O`. -/
theorem IsOrthogonalClairautFstOn.isStackelParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalClairautFstOn x O)
    (hne : ∀ p ∈ O, metricMatrix x p 0 0 ≠ 0 ∧ metricMatrix x p 1 1 ≠ 0) :
    IsStackelParamOn x O := by
  rcases h with ⟨horth, U₁, U₂, hU⟩
  rw [isStackelParamOn_iff_factor]
  refine ⟨horth, U₂, fun _ ↦ 0, fun u ↦ U₁ u / U₂ u, fun _ ↦ 1, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := hne p hp; obtain ⟨e0, e1⟩ := hU p hp
    exact ⟨div_ne_zero (e0 ▸ h0) (e1 ▸ h1), one_ne_zero⟩
  · obtain ⟨_, h1⟩ := hne p hp; obtain ⟨e0, e1⟩ := hU p hp
    have hU₂ : U₂ (p 0) ≠ 0 := e1 ▸ h1
    exact ⟨by rw [add_zero, mul_div_cancel₀ _ hU₂, e0], by rw [add_zero, mul_one, e1]⟩

/-- An orthogonal Clairaut parametrization in `v` with nonvanishing diagonal metric entries on `O`
is Stäckel on `O`. -/
theorem IsOrthogonalClairautSndOn.isStackelParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalClairautSndOn x O)
    (hne : ∀ p ∈ O, metricMatrix x p 0 0 ≠ 0 ∧ metricMatrix x p 1 1 ≠ 0) :
    IsStackelParamOn x O := by
  rcases h with ⟨horth, V₁, V₂, hV⟩
  rw [isStackelParamOn_iff_factor]
  refine ⟨horth, fun _ ↦ 0, V₁, fun _ ↦ 1, fun v ↦ V₂ v / V₁ v, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := hne p hp; obtain ⟨e0, e1⟩ := hV p hp
    exact ⟨one_ne_zero, div_ne_zero (e1 ▸ h1) (e0 ▸ h0)⟩
  · obtain ⟨h0, _⟩ := hne p hp; obtain ⟨e0, e1⟩ := hV p hp
    have hV₁ : V₁ (p 1) ≠ 0 := e0 ▸ h0
    exact ⟨by rw [zero_add, mul_one, e0], by rw [zero_add, mul_div_cancel₀ _ hV₁, e1]⟩

/-- An orthogonal cross-Liouville parametrization of `(U₁(u), V₂(v))` type with nonvanishing
diagonal metric entries on `O` is Stäckel on `O`. -/
theorem IsOrthogonalLiouvilleCrossFstSndOn.isStackelParamOn {x : TauCeti.CoordinateSpace 2 → F}
    {O : Set (TauCeti.CoordinateSpace 2)} (h : IsOrthogonalLiouvilleCrossFstSndOn x O)
    (hne : ∀ p ∈ O, metricMatrix x p 0 0 ≠ 0 ∧ metricMatrix x p 1 1 ≠ 0) :
    IsStackelParamOn x O := by
  rcases h with ⟨horth, U₁, V₂, hUV⟩
  rw [isStackelParamOn_iff_factor]
  refine ⟨horth, fun _ ↦ 1, fun _ ↦ 0, U₁, V₂, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := hne p hp; obtain ⟨e0, e1⟩ := hUV p hp
    exact ⟨e0 ▸ h0, e1 ▸ h1⟩
  · obtain ⟨e0, e1⟩ := hUV p hp
    exact ⟨by rw [add_zero, one_mul, e0], by rw [add_zero, one_mul, e1]⟩

end ParametrizationsSurface

/-! ### Concrete non-degenerate witnesses -/

section Witnesses

/-- Standard **polar coordinates** `x(u, v) = (u cos v, u sin v)` on `TauCeti.CoordinateSpace 2`. -/
@[expose] def polarParam (p : TauCeti.CoordinateSpace 2) : TauCeti.CoordinateSpace 2 :=
  toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)]

theorem polarParam_def (p : TauCeti.CoordinateSpace 2) :
    polarParam p = toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)] := rfl

@[simp, grind =]
theorem polarParam_apply_zero (p : TauCeti.CoordinateSpace 2) :
    polarParam p 0 = p 0 * Real.cos (p 1) := rfl

@[simp, grind =]
theorem polarParam_apply_one (p : TauCeti.CoordinateSpace 2) :
    polarParam p 1 = p 0 * Real.sin (p 1) := rfl

private lemma hasFDerivAt_toLp_pi {m : ℕ} {g : TauCeti.CoordinateSpace 2 → Fin m → ℝ}
    {g' : Fin m → TauCeti.CoordinateSpace 2 →L[ℝ] ℝ} {q : TauCeti.CoordinateSpace 2}
    (hg : ∀ k, HasFDerivAt (fun p ↦ g p k) (g' k) q) :
    HasFDerivAt (fun p ↦ toLp 2 (g p))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi g')) q :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.hasFDerivAt.comp q
    (hasFDerivAt_pi.mpr hg)

private lemma fderiv_toLp_pi_apply {m : ℕ} {g : TauCeti.CoordinateSpace 2 → Fin m → ℝ}
    {g' : Fin m → TauCeti.CoordinateSpace 2 →L[ℝ] ℝ} {q v : TauCeti.CoordinateSpace 2}
    (hg : ∀ k, HasFDerivAt (fun p ↦ g p k) (g' k) q) :
    fderiv ℝ (fun p ↦ toLp 2 (g p)) q v = toLp 2 (fun k ↦ g' k v) := by
  rw [(hasFDerivAt_toLp_pi hg).fderiv]; rfl

private abbrev coordProj (i : Fin 2) : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma hasFDerivAt_fst_mul_cos_snd (q : TauCeti.CoordinateSpace 2) :
    HasFDerivAt (fun p : TauCeti.CoordinateSpace 2 ↦ p 0 * Real.cos (p 1))
      (Real.cos (q 1) • coordProj 0 - (q 0 * Real.sin (q 1)) • coordProj 1) q := by
  have hcos : HasFDerivAt (fun p ↦ Real.cos (coordProj 1 p))
      ((-Real.sin (coordProj 1 q)) • coordProj 1) q :=
    HasDerivAt.comp_hasFDerivAt q (Real.hasDerivAt_cos (coordProj 1 q)) (coordProj 1).hasFDerivAt
  exact (((coordProj 0).hasFDerivAt (x := q)).mul hcos).congr_fderiv (by
    ext v; simp [coordProj]; ring)

private lemma hasFDerivAt_fst_mul_sin_snd (q : TauCeti.CoordinateSpace 2) :
    HasFDerivAt (fun p : TauCeti.CoordinateSpace 2 ↦ p 0 * Real.sin (p 1))
      (Real.sin (q 1) • coordProj 0 + (q 0 * Real.cos (q 1)) • coordProj 1) q := by
  have hsin : HasFDerivAt (fun p ↦ Real.sin (coordProj 1 p))
      (Real.cos (coordProj 1 q) • coordProj 1) q :=
    HasDerivAt.comp_hasFDerivAt q (Real.hasDerivAt_sin (coordProj 1 q)) (coordProj 1).hasFDerivAt
  exact (((coordProj 0).hasFDerivAt (x := q)).mul hsin).congr_fderiv (by
    ext v; simp [coordProj]; ring)

private lemma hasFDerivAt_snd_mul_cos_fst (q : TauCeti.CoordinateSpace 2) :
    HasFDerivAt (fun p : TauCeti.CoordinateSpace 2 ↦ p 1 * Real.cos (p 0))
      ((-q 1 * Real.sin (q 0)) • coordProj 0 + Real.cos (q 0) • coordProj 1) q := by
  have hcos : HasFDerivAt (fun p ↦ Real.cos (coordProj 0 p))
      ((-Real.sin (coordProj 0 q)) • coordProj 0) q :=
    HasDerivAt.comp_hasFDerivAt q (Real.hasDerivAt_cos (coordProj 0 q)) (coordProj 0).hasFDerivAt
  exact (((coordProj 1).hasFDerivAt (x := q)).mul hcos).congr_fderiv (by
    ext v; simp [coordProj]; ring)

private lemma hasFDerivAt_snd_mul_sin_fst (q : TauCeti.CoordinateSpace 2) :
    HasFDerivAt (fun p : TauCeti.CoordinateSpace 2 ↦ p 1 * Real.sin (p 0))
      ((q 1 * Real.cos (q 0)) • coordProj 0 + Real.sin (q 0) • coordProj 1) q := by
  have hsin : HasFDerivAt (fun p ↦ Real.sin (coordProj 0 p))
      (Real.cos (coordProj 0 q) • coordProj 0) q :=
    HasDerivAt.comp_hasFDerivAt q (Real.hasDerivAt_sin (coordProj 0 q)) (coordProj 0).hasFDerivAt
  exact (((coordProj 1).hasFDerivAt (x := q)).mul hsin).congr_fderiv (by
    ext v; simp [coordProj]; ring)

/-- `polarParam` is smooth (`C^∞`) on `TauCeti.CoordinateSpace 2`. -/
theorem contDiff_polarParam : ContDiff ℝ ∞ polarParam := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun k ↦ ?_)
  fin_cases k
  · exact (coordProj 0).contDiff.mul (Real.contDiff_cos.comp (coordProj 1).contDiff)
  · exact (coordProj 0).contDiff.mul (Real.contDiff_sin.comp (coordProj 1).contDiff)

private lemma fderiv_polarParam_apply (p v : TauCeti.CoordinateSpace 2) :
    fderiv ℝ polarParam p v =
      toLp 2 ![Real.cos (p 1) * v 0 - p 0 * Real.sin (p 1) * v 1,
        Real.sin (p 1) * v 0 + p 0 * Real.cos (p 1) * v 1] := by
  have hd := fderiv_toLp_pi_apply (g := fun q ↦ ![q 0 * Real.cos (q 1), q 0 * Real.sin (q 1)])
    (g' := ![Real.cos (p 1) • coordProj 0 - (p 0 * Real.sin (p 1)) • coordProj 1,
      Real.sin (p 1) • coordProj 0 + (p 0 * Real.cos (p 1)) • coordProj 1])
    (q := p) (v := v) fun k ↦ by
      fin_cases k
      · exact hasFDerivAt_fst_mul_cos_snd p
      · exact hasFDerivAt_fst_mul_sin_snd p
  refine hd.trans (congrArg (toLp 2) ?_)
  ext k; fin_cases k <;> simp [coordProj]

/-- For polar coordinates, `metricMatrix polarParam p 0 0 = 1`. -/
theorem metricMatrix_polarParam_zero_zero (p : TauCeti.CoordinateSpace 2) :
    metricMatrix polarParam p 0 0 = 1 := by
  rw [metricMatrix_apply, fderiv_polarParam_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc
    (Real.cos (p 1) * 1 - p 0 * Real.sin (p 1) * 0) *
        (Real.cos (p 1) * 1 - p 0 * Real.sin (p 1) * 0) +
      (Real.sin (p 1) * 1 + p 0 * Real.cos (p 1) * 0) *
        (Real.sin (p 1) * 1 + p 0 * Real.cos (p 1) * 0)
      = Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2 := by ring
    _ = 1 := Real.cos_sq_add_sin_sq (p 1)

/-- For polar coordinates, `metricMatrix polarParam p 0 1 = 0`. -/
theorem metricMatrix_polarParam_zero_one (p : TauCeti.CoordinateSpace 2) :
    metricMatrix polarParam p 0 1 = 0 := by
  rw [metricMatrix_apply, fderiv_polarParam_apply, fderiv_polarParam_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- For polar coordinates, `metricMatrix polarParam p 1 1 = p 0 ^ 2`. -/
theorem metricMatrix_polarParam_one_one (p : TauCeti.CoordinateSpace 2) :
    metricMatrix polarParam p 1 1 = p 0 ^ 2 := by
  rw [metricMatrix_apply, fderiv_polarParam_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc
    (Real.cos (p 1) * 0 - p 0 * Real.sin (p 1) * 1) *
        (Real.cos (p 1) * 0 - p 0 * Real.sin (p 1) * 1) +
      (Real.sin (p 1) * 0 + p 0 * Real.cos (p 1) * 1) *
        (Real.sin (p 1) * 0 + p 0 * Real.cos (p 1) * 1)
      = p 0 ^ 2 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) := by ring
    _ = p 0 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- On `{p | 0 < p 0}`, `polarParam` is an immersion (`(metricMatrix polarParam p).PosDef`). -/
theorem metricMatrix_polarParam_posDef {p : TauCeti.CoordinateSpace 2} (hp : 0 < p 0) :
    (metricMatrix polarParam p).PosDef := by
  rw [(metricMatrix_posSemidef polarParam p).posDef_iff_det_ne_zero, Matrix.det_fin_two,
    metricMatrix_polarParam_zero_zero, metricMatrix_polarParam_zero_one,
    metricMatrix_polarParam_one_one]
  nlinarith [sq_pos_of_pos hp]

/-- `polarParam` is an orthogonal Clairaut parametrization in `u` on every `O`. -/
theorem isOrthogonalClairautFstOn_polarParam (O : Set (TauCeti.CoordinateSpace 2)) :
    IsOrthogonalClairautFstOn polarParam O :=
  ⟨isOrthogonalParamOn_fin_two_iff.mpr fun p _ ↦ metricMatrix_polarParam_zero_one p,
    fun _ ↦ 1, fun u ↦ u ^ 2, fun p _ ↦
      ⟨metricMatrix_polarParam_zero_zero p, metricMatrix_polarParam_one_one p⟩⟩

/-- **Polar Stäckel witness.** On `{p | 0 < p 0}`, `polarParam` is a Stäckel parametrization. -/
theorem isStackelParamOn_polarParam_pos :
    IsStackelParamOn polarParam {p : TauCeti.CoordinateSpace 2 | 0 < p 0} :=
  (isOrthogonalClairautFstOn_polarParam _).isStackelParamOn fun p hp ↦
    ⟨by rw [metricMatrix_polarParam_zero_zero]; exact one_ne_zero,
      by rw [metricMatrix_polarParam_one_one]; exact (sq_pos_of_pos hp).ne'⟩

/-- `polarParam` is **not** isothermal on `{p | 0 < p 0}`. -/
theorem not_isIsothermalParamOn_polarParam_pos :
    ¬ IsIsothermalParamOn polarParam {p : TauCeti.CoordinateSpace 2 | 0 < p 0} := by
  rw [isIsothermalParamOn_fin_two_iff]
  rintro ⟨_, hdiag⟩
  have hmem : (toLp 2 ![2, 0] : TauCeti.CoordinateSpace 2) ∈
      {p : TauCeti.CoordinateSpace 2 | 0 < p 0} := by change (0 : ℝ) < 2; norm_num
  have heq := hdiag (toLp 2 ![2, 0]) hmem
  rw [metricMatrix_polarParam_zero_zero, metricMatrix_polarParam_one_one] at heq
  change (1 : ℝ) = (2 : ℝ) ^ 2 at heq
  norm_num at heq

/-- Six-dimensional smooth immersion
`x(u, v) = (u, v, u cos v, u sin v, v cos u, v sin u)` in `TauCeti.CoordinateSpace 6`, whose
induced metric is `(2 + v²) du² + (2 + u²) dv²`. -/
@[expose] def crossLiouvilleSixParam (p : TauCeti.CoordinateSpace 2) : TauCeti.CoordinateSpace 6 :=
  toLp 2 ![p 0, p 1, p 0 * Real.cos (p 1), p 0 * Real.sin (p 1),
    p 1 * Real.cos (p 0), p 1 * Real.sin (p 0)]

theorem crossLiouvilleSixParam_def (p : TauCeti.CoordinateSpace 2) :
    crossLiouvilleSixParam p = toLp 2 ![p 0, p 1, p 0 * Real.cos (p 1), p 0 * Real.sin (p 1),
      p 1 * Real.cos (p 0), p 1 * Real.sin (p 0)] := rfl

/-- `crossLiouvilleSixParam` is smooth (`C^∞`) on `TauCeti.CoordinateSpace 2`. -/
theorem contDiff_crossLiouvilleSixParam : ContDiff ℝ ∞ crossLiouvilleSixParam := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun k ↦ ?_)
  fin_cases k
  · exact (coordProj 0).contDiff
  · exact (coordProj 1).contDiff
  · exact (coordProj 0).contDiff.mul (Real.contDiff_cos.comp (coordProj 1).contDiff)
  · exact (coordProj 0).contDiff.mul (Real.contDiff_sin.comp (coordProj 1).contDiff)
  · exact (coordProj 1).contDiff.mul (Real.contDiff_cos.comp (coordProj 0).contDiff)
  · exact (coordProj 1).contDiff.mul (Real.contDiff_sin.comp (coordProj 0).contDiff)

private lemma fderiv_crossLiouvilleSixParam_apply (p v : TauCeti.CoordinateSpace 2) :
    fderiv ℝ crossLiouvilleSixParam p v =
      toLp 2 ![v 0, v 1,
        Real.cos (p 1) * v 0 - p 0 * Real.sin (p 1) * v 1,
        Real.sin (p 1) * v 0 + p 0 * Real.cos (p 1) * v 1,
        -p 1 * Real.sin (p 0) * v 0 + Real.cos (p 0) * v 1,
        p 1 * Real.cos (p 0) * v 0 + Real.sin (p 0) * v 1] := by
  have hd := fderiv_toLp_pi_apply
    (g := fun q ↦ ![q 0, q 1, q 0 * Real.cos (q 1), q 0 * Real.sin (q 1),
      q 1 * Real.cos (q 0), q 1 * Real.sin (q 0)])
    (g' := ![coordProj 0, coordProj 1,
      Real.cos (p 1) • coordProj 0 - (p 0 * Real.sin (p 1)) • coordProj 1,
      Real.sin (p 1) • coordProj 0 + (p 0 * Real.cos (p 1)) • coordProj 1,
      (-p 1 * Real.sin (p 0)) • coordProj 0 + Real.cos (p 0) • coordProj 1,
      (p 1 * Real.cos (p 0)) • coordProj 0 + Real.sin (p 0) • coordProj 1])
    (q := p) (v := v) fun k ↦ by
      fin_cases k
      · exact (coordProj 0).hasFDerivAt
      · exact (coordProj 1).hasFDerivAt
      · exact hasFDerivAt_fst_mul_cos_snd p
      · exact hasFDerivAt_fst_mul_sin_snd p
      · exact hasFDerivAt_snd_mul_cos_fst p
      · exact hasFDerivAt_snd_mul_sin_fst p
  refine hd.trans (congrArg (toLp 2) ?_)
  ext k; fin_cases k <;> simp [coordProj]

/-- For `crossLiouvilleSixParam`, `metricMatrix crossLiouvilleSixParam p 0 0 = 2 + p 1 ^ 2`. -/
theorem metricMatrix_crossLiouvilleSixParam_zero_zero (p : TauCeti.CoordinateSpace 2) :
    metricMatrix crossLiouvilleSixParam p 0 0 = 2 + p 1 ^ 2 := by
  rw [metricMatrix_apply, fderiv_crossLiouvilleSixParam_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  calc
    1 * 1 + (0 * 0 +
      ((Real.cos (p 1) * 1 - p 0 * Real.sin (p 1) * 0) *
          (Real.cos (p 1) * 1 - p 0 * Real.sin (p 1) * 0) +
        ((Real.sin (p 1) * 1 + p 0 * Real.cos (p 1) * 0) *
            (Real.sin (p 1) * 1 + p 0 * Real.cos (p 1) * 0) +
          ((-p 1 * Real.sin (p 0) * 1 + Real.cos (p 0) * 0) *
              (-p 1 * Real.sin (p 0) * 1 + Real.cos (p 0) * 0) +
            ((p 1 * Real.cos (p 0) * 1 + Real.sin (p 0) * 0) *
                (p 1 * Real.cos (p 0) * 1 + Real.sin (p 0) * 0) + 0)))))
      = 1 + (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) +
          p 1 ^ 2 * (Real.cos (p 0) ^ 2 + Real.sin (p 0) ^ 2) := by ring
    _ = 2 + p 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq]; ring

/-- For `crossLiouvilleSixParam`, `metricMatrix crossLiouvilleSixParam p 0 1 = 0`. -/
theorem metricMatrix_crossLiouvilleSixParam_zero_one (p : TauCeti.CoordinateSpace 2) :
    metricMatrix crossLiouvilleSixParam p 0 1 = 0 := by
  rw [metricMatrix_apply, fderiv_crossLiouvilleSixParam_apply,
    fderiv_crossLiouvilleSixParam_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- For `crossLiouvilleSixParam`, `metricMatrix crossLiouvilleSixParam p 1 1 = 2 + p 0 ^ 2`. -/
theorem metricMatrix_crossLiouvilleSixParam_one_one (p : TauCeti.CoordinateSpace 2) :
    metricMatrix crossLiouvilleSixParam p 1 1 = 2 + p 0 ^ 2 := by
  rw [metricMatrix_apply, fderiv_crossLiouvilleSixParam_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  calc
    0 * 0 + (1 * 1 +
      ((Real.cos (p 1) * 0 - p 0 * Real.sin (p 1) * 1) *
          (Real.cos (p 1) * 0 - p 0 * Real.sin (p 1) * 1) +
        ((Real.sin (p 1) * 0 + p 0 * Real.cos (p 1) * 1) *
            (Real.sin (p 1) * 0 + p 0 * Real.cos (p 1) * 1) +
          ((-p 1 * Real.sin (p 0) * 0 + Real.cos (p 0) * 1) *
              (-p 1 * Real.sin (p 0) * 0 + Real.cos (p 0) * 1) +
            ((p 1 * Real.cos (p 0) * 0 + Real.sin (p 0) * 1) *
                (p 1 * Real.cos (p 0) * 0 + Real.sin (p 0) * 1) + 0)))))
      = 1 + p 0 ^ 2 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) +
          (Real.cos (p 0) ^ 2 + Real.sin (p 0) ^ 2) := by ring
    _ = 2 + p 0 ^ 2 := by rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq]; ring

/-- `crossLiouvilleSixParam` is an immersion at every `p : TauCeti.CoordinateSpace 2`
(`(metricMatrix crossLiouvilleSixParam p).PosDef`). -/
theorem metricMatrix_crossLiouvilleSixParam_posDef (p : TauCeti.CoordinateSpace 2) :
    (metricMatrix crossLiouvilleSixParam p).PosDef := by
  rw [(metricMatrix_posSemidef crossLiouvilleSixParam p).posDef_iff_det_ne_zero,
    Matrix.det_fin_two, metricMatrix_crossLiouvilleSixParam_zero_zero,
    metricMatrix_crossLiouvilleSixParam_zero_one, metricMatrix_crossLiouvilleSixParam_one_one]
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- `crossLiouvilleSixParam` is an orthogonal cross-Liouville parametrization of
`(V₁(v), U₂(u))` type on every `O`. -/
theorem isOrthogonalLiouvilleCrossSndFstOn_crossLiouvilleSixParam
    (O : Set (TauCeti.CoordinateSpace 2)) :
    IsOrthogonalLiouvilleCrossSndFstOn crossLiouvilleSixParam O :=
  ⟨isOrthogonalParamOn_fin_two_iff.mpr fun p _ ↦ metricMatrix_crossLiouvilleSixParam_zero_one p,
    fun v ↦ 2 + v ^ 2, fun u ↦ 2 + u ^ 2, fun p _ ↦
      ⟨metricMatrix_crossLiouvilleSixParam_zero_zero p,
        metricMatrix_crossLiouvilleSixParam_one_one p⟩⟩

/-- `crossLiouvilleSixParam` is an orthogonal Liouville parametrization on every `O`. -/
theorem isOrthogonalLiouvilleOn_crossLiouvilleSixParam (O : Set (TauCeti.CoordinateSpace 2)) :
    IsOrthogonalLiouvilleOn crossLiouvilleSixParam O :=
  (isOrthogonalLiouvilleCrossSndFstOn_crossLiouvilleSixParam O).isOrthogonalLiouvilleOn

/-- **Non-Stäckel cross-Liouville witness.** On any set `O` containing `{1, 2} × {1, 2}`, the
immersed `(V₁(v), U₂(u))` cross-Liouville surface `crossLiouvilleSixParam` is **not** Stäckel. -/
theorem not_isStackelParamOn_crossLiouvilleSixParam_of_subset
    {O : Set (TauCeti.CoordinateSpace 2)}
    (h11 : (toLp 2 ![1, 1] : TauCeti.CoordinateSpace 2) ∈ O)
    (h12 : (toLp 2 ![1, 2] : TauCeti.CoordinateSpace 2) ∈ O)
    (h21 : (toLp 2 ![2, 1] : TauCeti.CoordinateSpace 2) ∈ O)
    (h22 : (toLp 2 ![2, 2] : TauCeti.CoordinateSpace 2) ∈ O) :
    ¬ IsStackelParamOn crossLiouvilleSixParam O := by
  rw [isStackelParamOn_iff_factor]
  rintro ⟨_, A, B, α, β, hne, hfac⟩
  have hα1 : α 1 ≠ 0 := (hne (toLp 2 ![1, 1]) h11).1
  have hα2 : α 2 ≠ 0 := (hne (toLp 2 ![2, 1]) h21).1
  have hf11 := hfac (toLp 2 ![1, 1]) h11
  have hf12 := hfac (toLp 2 ![1, 2]) h12
  have hf21 := hfac (toLp 2 ![2, 1]) h21
  have hf22 := hfac (toLp 2 ![2, 2]) h22
  rw [metricMatrix_crossLiouvilleSixParam_zero_zero,
    metricMatrix_crossLiouvilleSixParam_one_one] at hf11 hf12 hf21 hf22
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hf11 hf12 hf21 hf22
  have hA1 : A 1 + B 2 = 2 * (A 1 + B 1) :=
    mul_right_cancel₀ hα1 (by linarith [hf11.1, hf12.1])
  have hA2 : A 2 + B 2 = 2 * (A 2 + B 1) :=
    mul_right_cancel₀ hα2 (by linarith [hf21.1, hf22.1])
  have hAeq : A 2 = A 1 := by linarith
  have hβ_eq : (A 2 + B 1) * β 1 = (A 1 + B 1) * β 1 := by rw [hAeq]
  linarith [hf11.2, hf21.2, hβ_eq]

/-- `crossLiouvilleSixParam` is not Stäckel on `rectSet (Set.Ioo 0 3) (Set.Ioo 0 3)`. -/
theorem not_isStackelParamOn_crossLiouvilleSixParam_rect :
    ¬ IsStackelParamOn crossLiouvilleSixParam (rectSet (Set.Ioo 0 3) (Set.Ioo 0 3)) :=
  not_isStackelParamOn_crossLiouvilleSixParam_of_subset
    (by norm_num [mem_rectSet_iff]) (by norm_num [mem_rectSet_iff])
    (by norm_num [mem_rectSet_iff]) (by norm_num [mem_rectSet_iff])

/-- `crossLiouvilleSixParam` is not Stäckel on `Set.univ`. -/
theorem not_isStackelParamOn_crossLiouvilleSixParam_univ :
    ¬ IsStackelParamOn crossLiouvilleSixParam Set.univ :=
  not_isStackelParamOn_crossLiouvilleSixParam_of_subset
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)

end Witnesses

end PaperLib.DifferentialGeometry

end
