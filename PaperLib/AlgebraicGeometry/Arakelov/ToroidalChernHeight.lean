module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.LogLogGrowth
public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.PoincareLogForm
public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.BoundaryStokesResidue
public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.GreenPairCalculus
public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.HyperbolicCuspGreen
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.GoodHermitianBundle
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.LogArithmeticChow
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.LogChernIntersection
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.HilbertShimuraVolume

/-!
# Toroidal Arithmetic Chow Intersections and Pre-Log-Log Chern Heights

This headline module synthesizes the analytic Burgos–Kramer–Kühn pre-log-log current calculus
(`BurgosGreen.*`) with toroidal boundary fans, logarithmic arithmetic Chow rings, multilinear
toroidal Chern heights, modular curve Petersson self-intersections, and Hilbert–Shimura toroidal
compactifications (`ToroidalHeight.*`):

1. **Toroidal Boundary Fan Subdivisions and Pre-Log-Log Mumford Good Metrics**:
   Unifies the BKK collar radii and iterated logarithmic envelopes across `ToroidalConeFan`,
   `GoodHermitianBundle`, `LogLogGrowth`, `PoincareLogForm`, and `BoundaryStokesResidue`, proving
   dominant monomial pullback invariance of pre-log-log growth and zero boundary Lelong slope.
2. **Gillet–Soulé Comparison, Logarithmic Chow Heights, and Toroidal Blow-Up Calculus**:
   Constructs `IsLogArithmeticChowRing` → `LogChernPairingRing` → `IsToroidalSurfaceChowRing`,
   proving faithfulness and strict cuspidal enlargement of `gsToBkkComparison`, Green star-product
   bridges, and toroidal Bézout and blow-up discrepancy formulas in dimensions `1`, `2`, and `m+1`.
3. **Modular Curve Petersson Heights, Manin–Drinfeld, and Pointed Arithmetic Riemann–Roch**:
   Identifies Petersson curvature with Poincaré planar density, unifies Gauss–Bonnet areas across
   levels `N ∈ {1, 2, 3, 5}`, and synthesizes Kühn's `Δ`-Bézout formula, Bost–Faltings `M̄_{1,1}`,
   Manin–Drinfeld zero cusp heights, and Freixas–Kühn weight-`2` cancellation.
4. **Hilbert–Shimura Toroidal Compactifications and Five-Hypothesis Sharpness Suite**:
   Synthesizes Hirzebruch cusp matrices, Hodge `(1, m)` pairings, Baily–Borel cusp orthogonality,
   Mumford proportionality, fan refinement invariance, and `ℚ(√5)` / `ℚ(√2)` invariants alongside
   a five-hypothesis sharpness suite (`bkk_toroidal_five_hypotheses_sharp`).

## References

* J. I. Burgos Gil, J. Kramer, and U. Kühn (2007), J. Inst. Math. Jussieu **6**, 1–172.
* G. Freixas i Montplet (2009), Ann. Sci. Éc. Norm. Supér. (4) **42**, 335–369.
* U. Kühn (2001), Ann. of Math. (2) **153**, 429–480, and J. Reine Angew. Math. **534**, 209–236.
* D. Mumford (1977), Invent. Math. **42**, 239–272.
* H. Gillet and C. Soulé (1990), Publ. Math. Inst. Hautes Études Sci. **72**, 93–174.
* G. van der Geer (1988), *Hilbert Modular Surfaces*, Ergebnisse (3) **16**, Springer-Verlag.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.ToroidalChernHeight

open Filter Topology
open scoped BigOperators Matrix
open AlgebraicGeometry.Arakelov.BurgosGreen
open AlgebraicGeometry.Arakelov.ToroidalHeight

universe u v w

/-! ### Section 1: Toroidal Boundary Fan Subdivisions and Pre-Log-Log Mumford Good Metrics -/

/-- Exact agreement of the canonical Burgos–Kramer–Kühn collar radius `exp(-exp 1)` across all
analytic and toroidal leaf modules. -/
theorem bkkCollarThresholds_coincide :
    ToroidalConeFan.bkkRadiusThreshold = GoodHermitianBundle.polydiskCutoff ∧
      GoodHermitianBundle.polydiskCutoff = LogLogGrowth.llThreshold ∧
      LogLogGrowth.llThreshold = PoincareLogForm.iteratedExpRadius ∧
      PoincareLogForm.iteratedExpRadius = BoundaryStokesResidue.cuspCutoffRadius ∧
      BoundaryStokesResidue.cuspCutoffRadius = HyperbolicCuspGreen.preLogLogCollarRadius :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Equivalence between `ToroidalConeFan.InBkkPolycylinder` and
`GoodHermitianBundle.IsPolydiskPoint` in arbitrary boundary rank `r`. -/
@[scoped simp]
theorem inBkkPolycylinder_iff_isPolydiskPoint (r : ℕ) (t : Fin r → ℝ) :
    ToroidalConeFan.InBkkPolycylinder t ↔ GoodHermitianBundle.IsPolydiskPoint r t :=
  Iff.rfl

/-- Pointwise agreement of the first logarithmic gauge `log(1 / x)` across `ToroidalConeFan`,
`GoodHermitianBundle`, `LogLogGrowth`, and `BoundaryStokesResidue`. -/
theorem toroidal_logInv_eq_good_logInv (x : ℝ) :
    ToroidalConeFan.logInv x = GoodHermitianBundle.logInv x ∧
      GoodHermitianBundle.logInv x = LogLogGrowth.logInvWeight x ∧
      LogLogGrowth.logInvWeight x = BoundaryStokesResidue.invLog x := by
  refine ⟨?_, rfl, rfl⟩
  change Real.log (x⁻¹) = Real.log (1 / x)
  rw [one_div]

/-- Pointwise agreement of the iterated log-log gauge `log(log(1 / x))` across `ToroidalConeFan`,
`GoodHermitianBundle`, `LogLogGrowth`, and `BoundaryStokesResidue`. -/
theorem toroidal_logLogInv_eq_good_logLogInv (x : ℝ) :
    ToroidalConeFan.logLogInv x = GoodHermitianBundle.logLogInv x ∧
      GoodHermitianBundle.logLogInv x = LogLogGrowth.logLogInvWeight x ∧
      LogLogGrowth.logLogInvWeight x = BoundaryStokesResidue.iterLog x := by
  refine ⟨?_, rfl, rfl⟩
  change Real.log (ToroidalConeFan.logInv x) = Real.log (GoodHermitianBundle.logInv x)
  rw [(toroidal_logInv_eq_good_logInv x).1]

/-- Exact identification of `ToroidalConeFan.preLogLogWeight` with
`GoodHermitianBundle.logLogEnvelope` on `Fin m → ℝ`. -/
theorem preLogLogWeight_eq_logLogEnvelope (m N : ℕ) (z : Fin m → ℝ) :
    ToroidalConeFan.preLogLogWeight N z = GoodHermitianBundle.logLogEnvelope m N z := by
  change (∏ j : Fin m, (ToroidalConeFan.logLogInv (z j)) ^ N) =
    ∏ j : Fin m, (GoodHermitianBundle.logLogInv (z j)) ^ N
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [(toroidal_logLogInv_eq_good_logLogInv (z j)).1]

/-- A dominant boundary-preserving toroidal monomial chart morphism `Φ_A : Δ_k^ll → Δ_m^ll`
governed by an integral exponent matrix with nonnegative entries and non-vanishing columns. -/
structure ToroidalMonomialMorphism (k m : ℕ) where
  /-- Integral exponent matrix `A : Matrix (Fin k) (Fin m) ℤ` whose `(i, j)` entry is the order of
  new boundary coordinate `i` in old boundary coordinate `j`. -/
  expMatrix : Matrix (Fin k) (Fin m) ℤ
  /-- Certificate that `expMatrix` has nonnegative entries and non-zero columns. -/
  isDominant : ToroidalConeFan.IsDominantBoundaryMatrix expMatrix

/-- Identity dominant toroidal monomial morphism in boundary rank `r`. -/
def idMonomialMorphism (r : ℕ) : ToroidalMonomialMorphism r r where
  expMatrix := 1
  isDominant := ToroidalConeFan.isDominantBoundaryMatrix_one r

/-- Canonical rank-`1` identity toroidal monomial morphism witness. -/
def unitMonomialMorphism : ToroidalMonomialMorphism 1 1 := idMonomialMorphism 1

/-- First 2D Hirzebruch cusp blow-up monomial morphism `[[1, 1], [0, 1]]`. -/
def hirzebruchOneMorphism : ToroidalMonomialMorphism 2 2 where
  expMatrix := ToroidalConeFan.hirzebruchConeOne
  isDominant := ToroidalConeFan.isDominantBoundaryMatrix_hirzebruchConeOne

/-- Second 2D Hirzebruch cusp blow-up monomial morphism `[[1, 2], [0, 1]]`. -/
def hirzebruchTwoMorphism : ToroidalMonomialMorphism 2 2 where
  expMatrix := ToroidalConeFan.hirzebruchConeTwo
  isDominant := ToroidalConeFan.isDominantBoundaryMatrix_hirzebruchConeTwo

/-- Three-dimensional Siegel genus-`2` cusp subdivision monomial morphism. -/
def siegelThreeMorphism : ToroidalMonomialMorphism 3 3 where
  expMatrix := ToroidalConeFan.siegelSubdivisionCone3D
  isDominant := ToroidalConeFan.isDominantBoundaryMatrix_siegelSubdivisionCone3D

/-- Inhabited instance on `ToroidalMonomialMorphism r r` via `idMonomialMorphism r`. -/
scoped instance instInhabitedToroidalMonomialMorphism (r : ℕ) :
    Inhabited (ToroidalMonomialMorphism r r) := ⟨idMonomialMorphism r⟩

namespace ToroidalMonomialMorphism

/-- Covariant composition of dominant toroidal monomial chart morphisms `(f, g) ↦ g ∘ f`. -/
def comp {k m n : ℕ} (f : ToroidalMonomialMorphism k m)
    (g : ToroidalMonomialMorphism m n) : ToroidalMonomialMorphism k n where
  expMatrix := f.expMatrix * g.expMatrix
  isDominant := f.isDominant.mul g.isDominant

/-- Elementary left stellar subdivision of a square dominant monomial morphism (`i ≠ j`). -/
def subdivideLeft {r : ℕ} (f : ToroidalMonomialMorphism r r) {i j : Fin r}
    (hij : i ≠ j) : ToroidalMonomialMorphism r r where
  expMatrix := ToroidalConeFan.subdivideLeft f.expMatrix i j
  isDominant := ToroidalConeFan.isDominantBoundaryMatrix_subdivideLeft f.isDominant hij

/-- Evaluates a toroidal monomial morphism on radial polydisk coordinates `t : Fin k → ℝ`. -/
noncomputable def evalCoords {k m : ℕ} (f : ToroidalMonomialMorphism k m)
    (t : Fin k → ℝ) : Fin m → ℝ :=
  ToroidalConeFan.torusMonomialMap f.expMatrix t

@[scoped simp]
theorem evalCoords_id (r : ℕ) (t : Fin r → ℝ) :
    (idMonomialMorphism r).evalCoords t = t :=
  ToroidalConeFan.torusMonomialMap_one t

/-- Covariant functoriality `(f.comp g).evalCoords t = g.evalCoords (f.evalCoords t)` on
strictly positive radial coordinates. -/
theorem evalCoords_comp {k m n : ℕ} (f : ToroidalMonomialMorphism k m)
    (g : ToroidalMonomialMorphism m n) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) :
    (f.comp g).evalCoords t = g.evalCoords (f.evalCoords t) :=
  (ToroidalConeFan.torusMonomialMap_comp f.expMatrix g.expMatrix ht).symm

/-- Every dominant toroidal monomial morphism maps `Δ_k^ll` into `Δ_m^ll`. -/
theorem evalCoords_isPolydiskPoint {k m : ℕ} (f : ToroidalMonomialMorphism k m)
    {t : Fin k → ℝ} (ht : GoodHermitianBundle.IsPolydiskPoint k t) :
    GoodHermitianBundle.IsPolydiskPoint m (f.evalCoords t) :=
  ToroidalConeFan.inBkkPolycylinder_torusMonomialMap f.isDominant.1 f.isDominant.2 ht

/-- Contravariant pullback of a real-valued potential `Φ : (Fin m → ℝ) → ℝ` along `f`. -/
noncomputable def pullbackPotential {k m : ℕ} (f : ToroidalMonomialMorphism k m)
    (Φ : (Fin m → ℝ) → ℝ) : (Fin k → ℝ) → ℝ :=
  fun t ↦ Φ (f.evalCoords t)

@[scoped simp]
theorem pullbackPotential_apply {k m : ℕ} (f : ToroidalMonomialMorphism k m)
    (Φ : (Fin m → ℝ) → ℝ) (t : Fin k → ℝ) :
    f.pullbackPotential Φ t = Φ (f.evalCoords t) := rfl

@[scoped simp]
theorem pullbackPotential_const {k m : ℕ} (f : ToroidalMonomialMorphism k m) (c : ℝ) :
    f.pullbackPotential (fun _ ↦ c) = fun _ ↦ c := rfl

/-- Bundled additive group homomorphism pulling back potentials along `f`. -/
noncomputable def pullbackPotentialHom {k m : ℕ} (f : ToroidalMonomialMorphism k m) :
    ((Fin m → ℝ) → ℝ) →+ ((Fin k → ℝ) → ℝ) where
  toFun := f.pullbackPotential
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Contravariant pullback of boundary Lelong slope vectors `α : Fin m → ℝ` along `f`. -/
def pullbackSlope {k m : ℕ} (f : ToroidalMonomialMorphism k m)
    (α : Fin m → ℝ) : Fin k → ℝ :=
  fun i ↦ ∑ j : Fin m, (f.expMatrix i j : ℝ) * α j

@[scoped simp]
theorem pullbackSlope_zero {k m : ℕ} (f : ToroidalMonomialMorphism k m) :
    f.pullbackSlope 0 = 0 := by
  ext i
  simp [pullbackSlope]

/-- Bundled `ℝ`-linear map transforming boundary Lelong slope vectors contravariantly. -/
def pullbackSlopeLinear {k m : ℕ} (f : ToroidalMonomialMorphism k m) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun := f.pullbackSlope
  map_add' α β := by
    ext i
    simp only [pullbackSlope, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r α := by
    ext i
    simp only [pullbackSlope, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contravariant functoriality `(f.comp g).pullbackSlope α = f.pullbackSlope (g.pullbackSlope α)`
for composed toroidal monomial morphisms. -/
theorem pullbackSlope_comp {k m n : ℕ} (f : ToroidalMonomialMorphism k m)
    (g : ToroidalMonomialMorphism m n) (α : Fin n → ℝ) :
    (f.comp g).pullbackSlope α = f.pullbackSlope (g.pullbackSlope α) := by
  ext i
  simp only [pullbackSlope, comp, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Additive Picard-element pullback homomorphism induced by `f` on pre-log-log potential pairs. -/
noncomputable def pullbackPicardHom {k m : ℕ} (f : ToroidalMonomialMorphism k m) :
    LogChernIntersection.LogHermitianPicardElem ((Fin m → ℝ) → ℝ) →+
      LogChernIntersection.LogHermitianPicardElem ((Fin k → ℝ) → ℝ) where
  toFun L := ⟨f.pullbackPotential L.bundleClass, L.metricTwist⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[scoped simp]
theorem pullbackPicardHom_twist {k m : ℕ} (f : ToroidalMonomialMorphism k m)
    (L : LogChernIntersection.LogHermitianPicardElem ((Fin m → ℝ) → ℝ)) (c : ℝ) :
    f.pullbackPicardHom (L.twist c) = (f.pullbackPicardHom L).twist c := rfl

end ToroidalMonomialMorphism

/-- Concrete non-vacuity check on `hirzebruchOneMorphism` and `siegelThreeMorphism` verifying
non-trivial composed dominant matrices and explicit Lelong slope transformations. -/
theorem concrete_monomial_morphisms_nonvacuous :
    (hirzebruchOneMorphism.comp hirzebruchTwoMorphism).expMatrix 0 1 = 3 ∧
      hirzebruchOneMorphism.pullbackSlope ![2, 5] 0 = 7 ∧
      siegelThreeMorphism.pullbackSlope ![1, 2, 4] 1 = 6 := by
  refine ⟨by decide, ?_, ?_⟩
  · unfold ToroidalMonomialMorphism.pullbackSlope hirzebruchOneMorphism
    rw [Fin.sum_univ_two]
    change ((1 : ℤ) : ℝ) * 2 + ((1 : ℤ) : ℝ) * 5 = 7
    norm_num
  · unfold ToroidalMonomialMorphism.pullbackSlope siegelThreeMorphism
    rw [Fin.sum_univ_three]
    change ((0 : ℤ) : ℝ) * 1 + ((1 : ℤ) : ℝ) * 2 + ((1 : ℤ) : ℝ) * 4 = 6
    norm_num

/-- **Explicit Fixed-Order Pre-Log-Log Monomial Pullback Bound**: pulling back an order-`N`
pre-log-log bounded potential along `f : ToroidalMonomialMorphism k m` yields an order-`(m * N)`
pre-log-log bounded potential on `Δ_k^ll`. -/
theorem isPreLogLogBoundedOfOrder_pullbackPotential {k m N : ℕ}
    (f : ToroidalMonomialMorphism k m) {ψ : (Fin m → ℝ) → ℝ}
    (hψ : GoodHermitianBundle.IsPreLogLogBoundedOfOrder m N ψ) :
    GoodHermitianBundle.IsPreLogLogBoundedOfOrder k (m * N) (f.pullbackPotential ψ) := by
  rcases hψ with ⟨C, hC, hb⟩
  have hK_pos := ToroidalConeFan.monomialPullbackConst_pos f.isDominant.1 f.isDominant.2 N
  refine ⟨C * ToroidalConeFan.monomialPullbackConst f.expMatrix N,
    mul_nonneg hC hK_pos.le, fun t ht ↦ ?_⟩
  have hft : GoodHermitianBundle.IsPolydiskPoint m (f.evalCoords t) :=
    f.evalCoords_isPolydiskPoint ht
  have h1 := hb (f.evalCoords t) hft
  have hpull := ToroidalConeFan.preLogLog_monomial_pullback_explicit
    f.expMatrix f.isDominant.1 f.isDominant.2 N ht
  rw [preLogLogWeight_eq_logLogEnvelope m N, preLogLogWeight_eq_logLogEnvelope k (m * N)] at hpull
  have hmul := mul_le_mul_of_nonneg_left hpull hC
  rw [← mul_assoc] at hmul
  exact le_trans h1 hmul

/-- **Pre-Log-Log Pullback Functoriality**: dominant toroidal monomial chart morphisms preserve
`GoodHermitianBundle.IsPreLogLogBounded`. -/
theorem isPreLogLogBounded_pullbackPotential {k m : ℕ}
    (f : ToroidalMonomialMorphism k m) {ψ : (Fin m → ℝ) → ℝ}
    (hψ : GoodHermitianBundle.IsPreLogLogBounded m ψ) :
    GoodHermitianBundle.IsPreLogLogBounded k (f.pullbackPotential ψ) := by
  rcases hψ with ⟨N, hN⟩
  exact ⟨m * N, isPreLogLogBoundedOfOrder_pullbackPotential f hN⟩

/-- Exact linear-logarithmic pullback identity `L_α(Φ_A(t)) = L_{f^* α}(t)` on `(0, ∞)^k`. -/
theorem lelongLinearPart_evalCoords {k m : ℕ} (f : ToroidalMonomialMorphism k m)
    (α : Fin m → ℝ) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) :
    GoodHermitianBundle.lelongLinearPart m α (f.evalCoords t) =
      GoodHermitianBundle.lelongLinearPart k (f.pullbackSlope α) t := by
  have hcoord : ∀ j : Fin m,
      GoodHermitianBundle.logInv (f.evalCoords t j) =
        ∑ i : Fin k, (f.expMatrix i j : ℝ) * GoodHermitianBundle.logInv (t i) := by
    intro j
    rw [← (toroidal_logInv_eq_good_logInv (f.evalCoords t j)).1]
    change ToroidalConeFan.logInv (ToroidalConeFan.torusMonomialMap f.expMatrix t j) = _
    rw [ToroidalConeFan.logInv_torusMonomialMap f.expMatrix ht j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(toroidal_logInv_eq_good_logInv (t i)).1]
  change (∑ j : Fin m, α j * GoodHermitianBundle.logInv (f.evalCoords t j)) =
    ∑ i : Fin k, f.pullbackSlope α i * GoodHermitianBundle.logInv (t i)
  have h1 :
      (∑ j : Fin m, α j * GoodHermitianBundle.logInv (f.evalCoords t j)) =
        ∑ j : Fin m, ∑ i : Fin k,
          α j * ((f.expMatrix i j : ℝ) * GoodHermitianBundle.logInv (t i)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoord j, Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ToroidalMonomialMorphism.pullbackSlope, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Toroidal Monomial Lelong Slope Transformation Theorem**: pulling back any potential `Φ` with
boundary Lelong slope `α` along `f` produces a potential with exact Lelong slope
`f.pullbackSlope α`. -/
theorem hasLelongSlope_pullbackPotential {k m : ℕ} (f : ToroidalMonomialMorphism k m)
    {Φ : (Fin m → ℝ) → ℝ} {α : Fin m → ℝ}
    (hΦ : GoodHermitianBundle.HasLelongSlope m Φ α) :
    GoodHermitianBundle.HasLelongSlope k (f.pullbackPotential Φ) (f.pullbackSlope α) := by
  rw [GoodHermitianBundle.hasLelongSlope_iff_exists_decomposition] at hΦ ⊢
  rcases hΦ with ⟨ψ, hψ, heq⟩
  refine ⟨f.pullbackPotential ψ, isPreLogLogBounded_pullbackPotential f hψ, fun t ht ↦ ?_⟩
  have hpos : ∀ i : Fin k, 0 < t i := fun i ↦ (ht i).1
  rw [ToroidalMonomialMorphism.pullbackPotential_apply, heq (f.evalCoords t)
    (f.evalCoords_isPolydiskPoint ht), lelongLinearPart_evalCoords f α hpos]
  rfl

/-- Exact asymptotic recovery `lelongSlopeVec k (f.pullbackPotential Φ) = f.pullbackSlope α`
for every potential with boundary Lelong slope `α`. -/
theorem lelongSlopeVec_pullbackPotential_eq {k m : ℕ} (f : ToroidalMonomialMorphism k m)
    {Φ : (Fin m → ℝ) → ℝ} {α : Fin m → ℝ}
    (hΦ : GoodHermitianBundle.HasLelongSlope m Φ α) :
    GoodHermitianBundle.lelongSlopeVec k (f.pullbackPotential Φ) = f.pullbackSlope α :=
  GoodHermitianBundle.lelongSlopeVec_eq_of_hasLelongSlope (hasLelongSlope_pullbackPotential f hΦ)

/-- **Toroidal Pullback Invariance of Zero Lelong Slope & Defect-Free Section Multiplicities**:
for every pre-log-log Hermitian bundle `L` and meromorphic section `s`, pulling back along any
dominant toroidal monomial morphism `f` preserves vanishing metric Lelong slope and transforms
normalized section divisor multiplicities without metric defect. -/
theorem toroidal_pullback_bundle_and_section_defect_free {k m : ℕ}
    (f : ToroidalMonomialMorphism k m) (L : GoodHermitianBundle.PreLogLogHermitianSheaf m)
    (s : GoodHermitianBundle.BoundaryMeromorphicSection m) :
    let Φ_sec : (Fin m → ℝ) → ℝ :=
      fun z ↦ -Real.log (GoodHermitianBundle.sectionNormSq L s z)
    GoodHermitianBundle.HasLelongSlope k (f.pullbackPotential L.potential) 0 ∧
      GoodHermitianBundle.lelongSlopeVec k (f.pullbackPotential L.potential) = 0 ∧
      (∀ i : Fin k,
        GoodHermitianBundle.lelongDivisorOrder k (f.pullbackPotential Φ_sec) i =
          ∑ j : Fin m, (f.expMatrix i j : ℝ) * (s.sectionBoundaryOrder j : ℝ)) := by
  intro Φ_sec
  have hL0 : GoodHermitianBundle.HasLelongSlope k (f.pullbackPotential L.potential) 0 := by
    rw [← f.pullbackSlope_zero]
    exact hasLelongSlope_pullbackPotential f L.isGood.1
  have hsec := (GoodHermitianBundle.poincare_lelong_preLogLog_defect_free L s).2.1
  have hp_sec := hasLelongSlope_pullbackPotential f hsec
  refine ⟨hL0, GoodHermitianBundle.lelongSlopeVec_eq_of_hasLelongSlope hL0, fun i ↦ ?_⟩
  change (1 / 2 : ℝ) * GoodHermitianBundle.lelongSlopeVec k (f.pullbackPotential Φ_sec) i = _
  rw [GoodHermitianBundle.lelongSlopeVec_eq_of_hasLelongSlope hp_sec]
  simp only [ToroidalMonomialMorphism.pullbackSlope, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Analytic collar bridge between `GoodHermitianBundle.IsPreLogLogBoundedOfOrder 1 N` and
`BoundaryStokesResidue.preLogLogWeight N`: pre-log-log potentials have `O(w_N(ε)) → 0`
asymptotic Lelong ratios as `ε → 0⁺`, matching zero boundary Stokes residue jump. -/
theorem preLogLog_collar_ratio_le_stokesWeight {N : ℕ} {ψ : (Fin 1 → ℝ) → ℝ}
    (hψ : GoodHermitianBundle.IsPreLogLogBoundedOfOrder 1 N ψ) :
    (∃ C ≥ 0, ∀ ε : ℝ, 0 < ε → ε ≤ BoundaryStokesResidue.cuspCutoffRadius →
      |ψ ![ε] / BoundaryStokesResidue.invLog ε| ≤
        C * BoundaryStokesResidue.preLogLogWeight N ε) ∧
      Tendsto (BoundaryStokesResidue.preLogLogWeight N) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rcases hψ with ⟨C, hC, hb⟩
  refine ⟨⟨C, hC, fun ε hε0 hε1 ↦ ?_⟩, BoundaryStokesResidue.tendsto_preLogLogWeight_zero N⟩
  have ht : GoodHermitianBundle.IsPolydiskPoint 1 ![ε] := fun j ↦ by
    rw [Subsingleton.elim j 0]
    exact ⟨hε0, hε1⟩
  have hlog_pos : 0 < BoundaryStokesResidue.invLog ε :=
    BoundaryStokesResidue.invLog_pos hε0 hε1
  have h1 := hb ![ε] ht
  have henv : GoodHermitianBundle.logLogEnvelope 1 N ![ε] =
      (BoundaryStokesResidue.iterLog ε) ^ N := by
    change (∏ j : Fin 1, (GoodHermitianBundle.logLogInv (![ε] j)) ^ N) = _
    rw [Fin.prod_univ_one, Matrix.cons_val_zero,
      (toroidal_logLogInv_eq_good_logLogInv ε).2.1,
      (toroidal_logLogInv_eq_good_logLogInv ε).2.2]
  rw [henv] at h1
  rw [abs_div, abs_of_pos hlog_pos]
  calc
    |ψ ![ε]| / BoundaryStokesResidue.invLog ε
        ≤ (C * (BoundaryStokesResidue.iterLog ε) ^ N) / BoundaryStokesResidue.invLog ε :=
          div_le_div_of_nonneg_right h1 hlog_pos.le
    _ = C * BoundaryStokesResidue.preLogLogWeight N ε := by
          change _ = C * ((BoundaryStokesResidue.iterLog ε) ^ N / BoundaryStokesResidue.invLog ε)
          ring

/-- A unimodular dominant toroidal maximal cone in rank `r`, unifying smooth normal-crossing chart
invertibility (`IsUnimodular`) with BKK polycylinder preservation (`IsDominantBoundaryMatrix`). -/
structure UnimodularSubdivisionCone (r : ℕ) where
  /-- Underlying `r`-ray maximal cone in `ℤ^r`. -/
  cone : ToroidalConeFan.ToroidalMaximalCone r
  /-- Smooth normal-crossing chart unimodularity `|det rayMatrix| = 1`. -/
  isUnimodular : cone.IsUnimodular
  /-- Dominant boundary preservation (`HasNonnegEntries` and `HasNonzeroCols`). -/
  isDominant : ToroidalConeFan.IsDominantBoundaryMatrix cone.rayMatrix

/-- Canonical standard orthant unimodular subdivision cone in every rank `r ≥ 1`. -/
def stdUnimodularSubdivisionCone (r : ℕ) : UnimodularSubdivisionCone r where
  cone := ToroidalConeFan.ToroidalMaximalCone.stdOrthant r
  isUnimodular := ToroidalConeFan.ToroidalMaximalCone.isUnimodular_stdOrthant r
  isDominant := ToroidalConeFan.isDominantBoundaryMatrix_one r

/-- Concrete planar standard orthant witness for `UnimodularSubdivisionCone 2`. -/
def planarStdSubdivisionCone : UnimodularSubdivisionCone 2 := stdUnimodularSubdivisionCone 2

/-- First 2D Hirzebruch cusp unimodular subdivision cone `[[1, 1], [0, 1]]`. -/
def hirzebruchOneSubdivisionCone : UnimodularSubdivisionCone 2 where
  cone := ⟨ToroidalConeFan.hirzebruchConeOne⟩
  isUnimodular := ToroidalConeFan.isUnimodularCone_hirzebruchConeOne
  isDominant := ToroidalConeFan.isDominantBoundaryMatrix_hirzebruchConeOne

/-- Second 2D Hirzebruch cusp unimodular subdivision cone `[[1, 2], [0, 1]]`. -/
def hirzebruchTwoSubdivisionCone : UnimodularSubdivisionCone 2 where
  cone := ⟨ToroidalConeFan.hirzebruchConeTwo⟩
  isUnimodular := ToroidalConeFan.isUnimodularCone_hirzebruchConeTwo
  isDominant := ToroidalConeFan.isDominantBoundaryMatrix_hirzebruchConeTwo

/-- Three-dimensional Siegel genus-`2` unimodular subdivision cone. -/
def siegelSubdivisionCone : UnimodularSubdivisionCone 3 where
  cone := ⟨ToroidalConeFan.siegelSubdivisionCone3D⟩
  isUnimodular := ToroidalConeFan.isUnimodularCone_siegelSubdivisionCone3D
  isDominant := ToroidalConeFan.isDominantBoundaryMatrix_siegelSubdivisionCone3D

/-- Underlying `ToroidalMonomialMorphism` of a `UnimodularSubdivisionCone`. -/
def UnimodularSubdivisionCone.toMonomialMorphism {r : ℕ}
    (C : UnimodularSubdivisionCone r) : ToroidalMonomialMorphism r r :=
  ⟨C.cone.rayMatrix, C.isDominant⟩

/-- Elementary left stellar subdivision of a `UnimodularSubdivisionCone` along distinct rays. -/
def UnimodularSubdivisionCone.subdivideLeft {r : ℕ} (C : UnimodularSubdivisionCone r)
    {k l : Fin r} (hkl : k ≠ l) : UnimodularSubdivisionCone r where
  cone := C.cone.subdivideLeft k l
  isUnimodular := C.cone.isUnimodular_subdivideLeft C.isUnimodular hkl
  isDominant := ToroidalConeFan.isDominantBoundaryMatrix_subdivideLeft C.isDominant hkl

/-- **Unimodular Stellar Subdivision Synthesis**: every `UnimodularSubdivisionCone` induces
two-sided invertible smooth boundary coordinates on `(0, ∞)^r`, preserves unimodularity across
both left and right stellar subdivisions, preserves zero Lelong slope under pullback, and matches
barycentric boundary support-function pullbacks. -/
theorem unimodular_stellar_subdivision_synthesis {r : ℕ} (C : UnimodularSubdivisionCone r)
    {k l : Fin r} (hkl : k ≠ l) (D : ToroidalConeFan.ToroidalBoundaryDivisor r)
    (hD : D.cone = C.cone.rayMatrix) (m : ℝ) :
    (∀ z : Fin r → ℝ, (∀ i, 0 < z i) →
      C.toMonomialMorphism.evalCoords
        (ToroidalConeFan.boundaryChartCoords C.cone.rayMatrix z) = z) ∧
      (C.subdivideLeft hkl).cone.IsUnimodular ∧
      (C.cone.subdivideRight k l).IsUnimodular ∧
      (∀ L : GoodHermitianBundle.PreLogLogHermitianSheaf r,
        GoodHermitianBundle.lelongSlopeVec r
          ((C.subdivideLeft hkl).toMonomialMorphism.pullbackPotential L.potential) = 0) ∧
      (∀ v : Fin r → ℝ, (D.pullbackLeft k l).supportFun v = D.supportFun v) ∧
      (∀ y : Fin r → ℝ,
        (D.twistedPullbackLeft k l m).supportFun
            ((ToroidalConeFan.coneRealMatrix (ToroidalConeFan.subdivideLeft D.cone k l)).mulVec y) =
          D.supportFun
            ((ToroidalConeFan.coneRealMatrix (ToroidalConeFan.subdivideLeft D.cone k l)).mulVec y) +
            m * y k) := by
  have hU_D : ToroidalConeFan.IsUnimodularCone D.cone := by
    rw [hD]
    exact C.isUnimodular
  have hsupp := ToroidalConeFan.pullbackSupport_barycentric D hU_D hkl m
  refine ⟨fun z hz ↦ ToroidalConeFan.boundaryChartCoords_leftInv C.cone.rayMatrix
    C.isUnimodular hz, (C.subdivideLeft hkl).isUnimodular,
    C.cone.isUnimodular_subdivideRight C.isUnimodular hkl, fun L ↦ ?_,
    hsupp.2.1, hsupp.2.2⟩
  exact (toroidal_pullback_bundle_and_section_defect_free
    (C.subdivideLeft hkl).toMonomialMorphism L
    (GoodHermitianBundle.monomialFrameSection 0)).2.1

/-! ### Section 2: Logarithmic Chow Rings, Gillet–Soulé Comparison, and Toroidal Blow-Ups -/

/-- Canonical bridge constructing a `LogChernIntersection.LogChernPairingRing` from any
`LogArithmeticChow.IsLogArithmeticChowRing`, mapping norm-rescaling parameter `c` (`‖·‖' =
e^{-c/2} ‖·‖`) to the half-scaled archimedean shift `constMetricLog aLog (c / 2)`. -/
noncomputable def logChernPairingOfLogChow {R : Type u} {Ω : Type v}
    [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [LogArithmeticChow.IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] :
    LogChernIntersection.LogChernPairingRing R where
  arithDeg := arithDegLog
  geomDeg := openInt.comp chernLog.toLinearMap
  constClass :=
    { toFun := fun c ↦ LogArithmeticChow.constMetricLog aLog (c / 2)
      map_zero' := by rw [zero_div, LogArithmeticChow.constMetricLog_zero]
      map_add' := fun c₁ c₂ ↦ by rw [add_div, LogArithmeticChow.constMetricLog_add] }
  constClass_smul r c := by
    change aLog (((r * c) / 2) • (1 : Ω)) = r • aLog ((c / 2) • (1 : Ω))
    rw [← map_smul, smul_smul, mul_div_assoc]
  constClass_mul_constClass c₁ c₂ := by
    change aLog ((c₁ / 2) • (1 : Ω)) * aLog ((c₂ / 2) • (1 : Ω)) = 0
    exact LogArithmeticChow.aLog_mul_aLog_apply chernLog openInt aLog arithDegLog _ _
  geomDeg_mul_constClass u c := by
    change openInt (chernLog (u * aLog ((c / 2) • (1 : Ω)))) = 0
    rw [map_mul, LogArithmeticChow.chernLog_aLog_apply chernLog openInt aLog arithDegLog,
      mul_zero, map_zero]
  arithDeg_mul_constClass u c := by
    change arithDegLog (u * aLog ((c / 2) • (1 : Ω))) = (c / 2) * openInt (chernLog u)
    rw [LogArithmeticChow.arithDegLog_mul_aLog chernLog openInt aLog arithDegLog,
      mul_smul_comm, mul_one, map_smul, smul_eq_mul]

@[scoped simp]
theorem logChernPairingOfLogChow_arithDeg {R : Type u} {Ω : Type v}
    [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [LogArithmeticChow.IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (x : R) :
    (logChernPairingOfLogChow chernLog openInt aLog arithDegLog).arithDeg x =
      arithDegLog x := rfl

@[scoped simp]
theorem logChernPairingOfLogChow_geomDeg {R : Type u} {Ω : Type v}
    [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [LogArithmeticChow.IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (x : R) :
    (logChernPairingOfLogChow chernLog openInt aLog arithDegLog).geomDeg x =
      openInt (chernLog x) := rfl

@[scoped simp]
theorem logChernPairingOfLogChow_constClass {R : Type u} {Ω : Type v}
    [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [LogArithmeticChow.IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (c : ℝ) :
    (logChernPairingOfLogChow chernLog openInt aLog arithDegLog).constClass c =
      LogArithmeticChow.constMetricLog aLog (c / 2) := rfl

/-- Concrete `LogChernPairingRing` on the smooth Gillet–Soulé Chow ring `SmoothChowRing d`. -/
noncomputable def smoothGilletSouleChernPairing (d : ℕ) :
    LogChernIntersection.LogChernPairingRing (LogArithmeticChow.SmoothChowRing d) :=
  let _inst := LogArithmeticChow.isLogArithmeticChowRing_smooth d (LogArithmeticChow.smoothInt d)
  logChernPairingOfLogChow (LogArithmeticChow.gsChernSm d) (LogArithmeticChow.smoothInt d)
    (LogArithmeticChow.gsASm d) (LogArithmeticChow.gsArithDeg d (LogArithmeticChow.smoothInt d))

/-- Concrete `0`-hypothesis smooth surface pairing witness (`d = 1`). -/
noncomputable def unitSmoothSurfacePairing :
    LogChernIntersection.LogChernPairingRing (LogArithmeticChow.SmoothChowRing 1) :=
  smoothGilletSouleChernPairing 1

/-- Concrete `LogChernPairingRing` on the Burgos–Kramer–Kühn ring `BkkLogChowRing d`. -/
noncomputable def bkkCuspidalChernPairing (d : ℕ) (κ τ : ℝ) :
    LogChernIntersection.LogChernPairingRing (LogArithmeticChow.BkkLogChowRing d) :=
  let _inst := LogArithmeticChow.isLogArithmeticChowRing_bkk d (LogArithmeticChow.smoothInt d) κ τ
  logChernPairingOfLogChow (LogArithmeticChow.bkkChernLog d) (LogArithmeticChow.bkkOpenInt d κ)
    (LogArithmeticChow.bkkALog d)
    (LogArithmeticChow.bkkArithDeg d (LogArithmeticChow.smoothInt d) κ τ)

/-- Concrete `0`-hypothesis cuspidal surface pairing witness (`d = 1, κ = 1, τ = 0`). -/
noncomputable def unitBkkSurfacePairing :
    LogChernIntersection.LogChernPairingRing (LogArithmeticChow.BkkLogChowRing 1) :=
  bkkCuspidalChernPairing 1 1 0

/-- Exact dictionary identifying `toroidalChernHeight`, `toroidalSelfHeight`, and `geomDeg` on the
fundamental cycle `1` with `multilinearLogIntersection`, `logArithVol`, and `openComplexVol`,
and reconciling constant-metric Hilbert–Samuel volume shifts with unique volume normalization. -/
theorem toroidalHeight_logChow_volume_dictionary {R : Type u} {Ω : Type v}
    [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [LogArithmeticChow.IsLogArithmeticChowRing chernLog openInt aLog arithDegLog]
    (d : ℕ) (L : Fin (d + 1) → R) (x : R) (c : ℝ) :
    let C := logChernPairingOfLogChow chernLog openInt aLog arithDegLog
    LogChernIntersection.toroidalChernHeight d C.arithDeg 1 L =
        LogArithmeticChow.multilinearLogIntersection arithDegLog L ∧
      LogChernIntersection.toroidalSelfHeight d C.arithDeg 1 x =
        LogArithmeticChow.logArithVol arithDegLog (d + 1) x ∧
      C.geomDeg (1 * x ^ d) = LogArithmeticChow.openComplexVol chernLog openInt (d + 1) x ∧
      LogChernIntersection.toroidalSelfHeight d C.arithDeg 1 (x + C.constClass c) =
        LogArithmeticChow.logArithVol arithDegLog (d + 1) x +
          ((d + 1 : ℝ) * c / 2) *
            LogArithmeticChow.openComplexVol chernLog openInt (d + 1) x := by
  intro C
  have hmult : LogChernIntersection.toroidalChernHeight d C.arithDeg 1 L =
      LogArithmeticChow.multilinearLogIntersection arithDegLog L := by
    change arithDegLog (1 * ∏ i : Fin (d + 1), L i) = arithDegLog (∏ i : Fin (d + 1), L i)
    rw [one_mul]
  have hself : LogChernIntersection.toroidalSelfHeight d C.arithDeg 1 x =
      LogArithmeticChow.logArithVol arithDegLog (d + 1) x := by
    rw [LogChernIntersection.toroidalSelfHeight_eq_pow, one_mul]
    rfl
  have hgeom : C.geomDeg (1 * x ^ d) =
      LogArithmeticChow.openComplexVol chernLog openInt (d + 1) x := by
    rw [one_mul, logChernPairingOfLogChow_geomDeg, map_pow, LogArithmeticChow.openComplexVol_succ]
  refine ⟨hmult, hself, hgeom, ?_⟩
  rw [LogChernIntersection.toroidalSelfHeight_metricTwist C d 1 x c, hself, hgeom]

/-- Unique constant metric twist normalizing `toroidalSelfHeight d` to zero whenever the
open-stratum geometric volume is non-zero. -/
theorem existsUnique_metricTwist_toroidalSelfHeight_zero {R : Type u} {Ω : Type v}
    [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [LogArithmeticChow.IsLogArithmeticChowRing chernLog openInt aLog arithDegLog]
    (d : ℕ) (x : R)
    (hvol : LogArithmeticChow.openComplexVol chernLog openInt (d + 1) x ≠ 0) :
    let C := logChernPairingOfLogChow chernLog openInt aLog arithDegLog
    ∃! c : ℝ, LogChernIntersection.toroidalSelfHeight d C.arithDeg 1 (x + C.constClass c) = 0 := by
  intro C
  rcases LogArithmeticChow.existsUnique_constMetricLog_logArithVol_eq_zero
      chernLog openInt aLog arithDegLog (Nat.succ_le_succ (Nat.zero_le d)) x hvol with
    ⟨c₀, hc₀, huniq⟩
  refine ⟨2 * c₀, ?_, fun c hc ↦ ?_⟩
  · dsimp only
    have hhalf : 2 * c₀ / 2 = c₀ := by ring
    rw [LogChernIntersection.toroidalSelfHeight_eq_pow, one_mul,
      logChernPairingOfLogChow_arithDeg, logChernPairingOfLogChow_constClass, hhalf]
    exact hc₀
  · dsimp only at hc
    rw [LogChernIntersection.toroidalSelfHeight_eq_pow, one_mul,
      logChernPairingOfLogChow_arithDeg, logChernPairingOfLogChow_constClass] at hc
    have hhalf : c / 2 = c₀ := huniq (c / 2) hc
    linarith

/-- Invariance of multilinear `toroidalChernHeight` under `IsLogNumericallyEquiv` in both the
ambient cycle `Z` and every bundle slot `L i`. -/
theorem toroidalChernHeight_congr_of_isLogNumericallyEquiv {R : Type u}
    [CommRing R] [Algebra ℝ R] (arithDegLog : R →ₗ[ℝ] ℝ) (d : ℕ)
    {Z₁ Z₂ : R} {L₁ L₂ : Fin (d + 1) → R}
    (hZ : LogArithmeticChow.IsLogNumericallyEquiv arithDegLog Z₁ Z₂)
    (hL : ∀ i : Fin (d + 1), LogArithmeticChow.IsLogNumericallyEquiv arithDegLog (L₁ i) (L₂ i)) :
    LogChernIntersection.toroidalChernHeight d arithDegLog Z₁ L₁ =
      LogChernIntersection.toroidalChernHeight d arithDegLog Z₂ L₂ := by
  have hprod := LogArithmeticChow.finset_prod_isLogNumericallyEquiv arithDegLog Finset.univ
    (fun i _ ↦ hL i)
  exact (hZ.mul hprod).arithDegLog_eq

/-- **Faithfulness and Strict Cuspidal Enlargement of Gillet–Soulé Intersections in BKK Chow**:
`gsToBkkComparison d` is injective, strictly non-surjective (missing `poincareArchClass d`),
preserves all `(m + 1)`-fold multilinear `toroidalChernHeight` intersection numbers identically,
and evaluates `toroidalSelfHeight 1` on `peterssonBundleClass dGeom h₀` to `2 * h₀ * (dGeom + κ)`.
-/
theorem gsToBkk_toroidalChernHeight_faithful_and_enlarged (d m : ℕ)
    (degSm : LogArithmeticChow.SmoothFormAlg d →ₗ[ℝ] ℝ) (κ τ : ℝ)
    (Z : LogArithmeticChow.SmoothChowRing d)
    (L : Fin (m + 1) → LogArithmeticChow.SmoothChowRing d) (dGeom h₀ : ℝ) :
    Function.Injective (LogArithmeticChow.gsToBkkComparison d) ∧
      ¬ Function.Surjective (LogArithmeticChow.gsToBkkComparison d) ∧
      LogChernIntersection.toroidalChernHeight m
          (LogArithmeticChow.bkkArithDeg d degSm κ τ)
          (LogArithmeticChow.gsToBkkComparison d Z)
          (fun i ↦ LogArithmeticChow.gsToBkkComparison d (L i)) =
        LogChernIntersection.toroidalChernHeight m
          (LogArithmeticChow.gsArithDeg d degSm) Z L ∧
      LogChernIntersection.toroidalSelfHeight 1
          (LogArithmeticChow.bkkArithDeg 1 (LogArithmeticChow.smoothInt 1) κ τ) 1
          (LogArithmeticChow.peterssonBundleClass dGeom h₀) =
        2 * h₀ * (dGeom + κ) := by
  refine ⟨LogArithmeticChow.gsToBkkComparison_injective d,
    LogArithmeticChow.not_surjective_gsToBkkComparison d, ?_, ?_⟩
  · change LogArithmeticChow.bkkArithDeg d degSm κ τ
        (LogArithmeticChow.gsToBkkComparison d Z *
          ∏ i : Fin (m + 1), LogArithmeticChow.gsToBkkComparison d (L i)) = _
    rw [← map_prod (LogArithmeticChow.gsToBkkComparison d) L Finset.univ,
      ← map_mul (LogArithmeticChow.gsToBkkComparison d),
      LogArithmeticChow.bkkArithDeg_gsToBkkComparison]
    rfl
  · rw [LogChernIntersection.toroidalSelfHeight_eq_pow, one_mul]
    exact LogArithmeticChow.logArithVol_peterssonBundleClass
      (LogArithmeticChow.smoothInt 1) dGeom h₀ κ τ

/-- **Green Star-Product and Cohomological Chow Height Compatibility**: under `IsStokesBalanced`,
Gillet–Soulé and symmetrized Burgos star products coincide, `BurgosCohomologicalChow` is
isomorphic as an `ℝ`-algebra to `DualNumber B`, and concrete star-product self-heights on `ℙ^n`
and `ℙ¹ × ℙ¹` evaluate to `(n + 1) * h` and `6 * (h₁ + h₂)` independently of representative
shifts. -/
theorem greenStar_cohomologicalChow_height_eq (n : ℕ) (c₀ h h₁ h₂ : ℝ)
    (u : GreenPairCalculus.TruncatedPolyAlg n)
    (v₁ v₂ : GreenPairCalculus.BivariateDivisorAlg) :
    GreenPairCalculus.IsStokesBalanced (GreenPairCalculus.truncatedGreenComplex n) ∧
      GreenPairCalculus.IsStokesBalanced GreenPairCalculus.bivariateGreenComplex ∧
      GreenPairCalculus.truncatedArithHeight n c₀
        (GreenPairCalculus.hyperplaneGreenTriple n h u ^ (n + 1)) = (n + 1 : ℝ) * h ∧
      GreenPairCalculus.bivariateArithHeight
        ((GreenPairCalculus.bivGreenTriple₁ h₁ v₁ +
          GreenPairCalculus.bivGreenTriple₂ h₂ v₂) ^ 3) = 6 * (h₁ + h₂) :=
  ⟨GreenPairCalculus.isStokesBalanced_truncatedGreenComplex n,
    GreenPairCalculus.isStokesBalanced_bivariateGreenComplex,
    GreenPairCalculus.truncatedArithHeight_self_pow n c₀ h u,
    (GreenPairCalculus.bivariateArithHeight_segre_cube h₁ h₂ v₁ v₂).1⟩

/-- **Unified Toroidal Bézout Induction and Iterated Blow-Up Discrepancy Theorem**:
composing birational toroidal modifications `B₁ : R → R₁` and `B₂ : R₁ → R₂` preserves the
toroidal arithmetic Bézout decomposition of any meromorphic section `S` on `R` and satisfies the
exact exceptional-twist discrepancy formulas in dimensions `d = 1`, `d = 2`, and `d = m + 1`. -/
theorem toroidal_bezout_and_iterated_blowup_synthesis
    {R : Type u} {R₁ : Type v} {R₂ : Type w}
    [CommRing R] [Algebra ℝ R] [CommRing R₁] [Algebra ℝ R₁] [CommRing R₂] [Algebra ℝ R₂]
    {v r s t : ℕ} (S : LogChernIntersection.ToroidalSectionDecomposition R v r)
    (B₁ : LogChernIntersection.ToroidalBlowupPullback R R₁ s)
    (B₂ : LogChernIntersection.ToroidalBlowupPullback R₁ R₂ t)
    (hdeg : B₂.degDown = B₁.degUp) (m : ℕ) (Lprev : Fin (m + 1) → R)
    (Z L₀ L₁ x : R) (a b e : Fin (s + t) → ℝ) :
    let B := B₁.comp B₂ hdeg
    let Lfull : Fin (m + 2) → R := Fin.snoc Lprev S.sectionedBundle
    LogChernIntersection.toroidalChernHeight (m + 1) B.degUp 1 (fun i ↦ B.pullback (Lfull i)) =
      LogChernIntersection.toroidalChernHeight m B₁.degDown S.horizCycle Lprev +
        (∑ p : Fin v, (S.vertMult p : ℝ) *
          LogChernIntersection.toroidalChernHeight m B₁.degDown (S.vertFiber p) Lprev) +
        (∑ ρ : Fin r, (S.boundaryOrder ρ : ℝ) *
          LogChernIntersection.toroidalChernHeight m B₁.degDown (S.boundaryDivisor ρ) Lprev) +
        S.archimedeanIntegral (m + 1) B₁.degDown 1 Lprev ∧
      LogChernIntersection.toroidalChernHeight 1 B.degUp (B.pullback Z)
          ![B.pullback L₀ + B.exceptionalCombo a, B.pullback L₁ + B.exceptionalCombo b] =
        LogChernIntersection.toroidalChernHeight 1 B₁.degDown Z ![L₀, L₁] +
          ∑ j : Fin (s + t), ∑ k : Fin (s + t),
            a j * b k * B.degUp (B.pullback Z * B.exceptional j * B.exceptional k) ∧
      LogChernIntersection.toroidalSelfHeight 2 B.degUp (B.pullback Z)
          (B.pullback x + B.exceptionalCombo e) =
        LogChernIntersection.toroidalSelfHeight 2 B₁.degDown Z x +
          3 * B.degUp (B.pullback (Z * x) * B.exceptionalCombo e ^ 2) +
          B.degUp (B.pullback Z * B.exceptionalCombo e ^ 3) ∧
      LogChernIntersection.toroidalSelfHeight (m + 1) B.degUp (B.pullback Z)
          (B.pullback x + B.exceptionalCombo e) -
        LogChernIntersection.toroidalSelfHeight (m + 1) B₁.degDown Z x =
      ∑ k : Fin (m + 1), (Nat.choose (m + 2) ((k : ℕ) + 2) : ℝ) *
        B.degUp (B.pullback (Z * x ^ (k.rev : ℕ)) * B.exceptionalCombo e ^ ((k : ℕ) + 2)) := by
  intro B Lfull
  have hpull := LogChernIntersection.toroidalChernHeight_pullback_fundamental B (m + 1) Lfull
  have hbez := LogChernIntersection.toroidalChernHeight_bezout_succ S m B₁.degDown Lprev
  exact ⟨hpull.trans hbez,
    LogChernIntersection.toroidalChernHeight_pullback_twist_dim_one B Z L₀ L₁ a b,
    LogChernIntersection.toroidalSelfHeight_pullback_twist_dim_two B Z x e,
    LogChernIntersection.toroidalSelfHeight_pullback_twist_succ B m Z x e⟩

/-! ### Section 3: Modular Curve Petersson Heights, Manin–Drinfeld, and Pointed Riemann–Roch -/

/-- Canonical bridge equipping any `LogChernIntersection.LogChernPairingRing R` with a
`ModularCurveHeight.IsToroidalSurfaceChowRing R` structure via `constArchShift c :=
C.constClass (2 * c)`. -/
@[instance_reducible]
def toroidalSurfaceChowOfLogChernPairing {R : Type u} [CommRing R] [Algebra ℝ R]
    (C : LogChernIntersection.LogChernPairingRing R) :
    ModularCurveHeight.IsToroidalSurfaceChowRing R where
  arithDeg := C.arithDeg
  genericDegree := C.geomDeg
  constArchShift :=
    { toFun := fun c ↦ C.constClass (2 * c)
      map_add' := fun c₁ c₂ ↦ by rw [mul_add, map_add]
      map_smul' := fun r c ↦ by
        change C.constClass (2 * (r • c)) = r • C.constClass (2 * c)
        have hmul : 2 * (r • c) = r * (2 * c) := by
          rw [smul_eq_mul]
          ring
        rw [hmul, C.constClass_smul] }
  genericDegree_constArchShift c := by
    change C.geomDeg (C.constClass (2 * c)) = 0
    rw [← one_mul (C.constClass (2 * c)), C.geomDeg_mul_constClass]
  constArchShift_mul_constArchShift c₁ c₂ := C.constClass_mul_constClass (2 * c₁) (2 * c₂)
  arithDeg_mul_constArchShift x c := by
    change C.arithDeg (x * C.constClass (2 * c)) = c * C.geomDeg x
    rw [C.arithDeg_mul_constClass]
    ring

/-- Concrete `0`-hypothesis `IsToroidalSurfaceChowRing` witness 1 via `SurfaceLogChowRing`. -/
@[instance_reducible]
noncomputable def surfaceLogChowSurfaceInst :
    ModularCurveHeight.IsToroidalSurfaceChowRing LogChernIntersection.SurfaceLogChowRing :=
  toroidalSurfaceChowOfLogChernPairing LogChernIntersection.surfaceLogChernPairing

/-- Concrete `0`-hypothesis `IsToroidalSurfaceChowRing` witness 2 via `BkkLogChowRing 1`. -/
@[instance_reducible]
noncomputable def bkkSurfaceChowInst :
    ModularCurveHeight.IsToroidalSurfaceChowRing (LogArithmeticChow.BkkLogChowRing 1) :=
  toroidalSurfaceChowOfLogChernPairing unitBkkSurfacePairing

/-- Inverse surface bridge equipping `ModularCurveHeight.ToroidalSurfaceChowElem` with a
`LogChernIntersection.LogChernPairingRing` structure. -/
noncomputable def toroidalSurfaceElemChernPairing :
    LogChernIntersection.LogChernPairingRing ModularCurveHeight.ToroidalSurfaceChowElem where
  arithDeg := ModularCurveHeight.IsToroidalSurfaceChowRing.arithDeg
  geomDeg := ModularCurveHeight.IsToroidalSurfaceChowRing.genericDegree
  constClass :=
    { toFun := fun c ↦ ModularCurveHeight.IsToroidalSurfaceChowRing.constArchShift (c / 2)
      map_zero' := by rw [zero_div, map_zero]
      map_add' := fun c₁ c₂ ↦ by rw [add_div, map_add] }
  constClass_smul r c := by
    change ModularCurveHeight.IsToroidalSurfaceChowRing.constArchShift ((r * c) / 2) =
      r • ModularCurveHeight.IsToroidalSurfaceChowRing.constArchShift (c / 2)
    rw [← LinearMap.map_smul, smul_eq_mul, mul_div_assoc]
  constClass_mul_constClass c₁ c₂ :=
    ModularCurveHeight.IsToroidalSurfaceChowRing.constArchShift_mul_constArchShift
      (c₁ / 2) (c₂ / 2)
  geomDeg_mul_constClass u c := by
    change u.codimZero * 0 + u.genDeg * 0 = 0
    ring
  arithDeg_mul_constClass u c :=
    ModularCurveHeight.IsToroidalSurfaceChowRing.arithDeg_mul_constArchShift u (c / 2)

/-- Exact identification of `toroidalChernHeight 1` and `toroidalSelfHeight 1` on
`ToroidalSurfaceChowElem` with `ModularCurveHeight.arithPairing` and `arithSelfIntersection`. -/
theorem toroidalSurfaceElem_pairing_eq_toroidalChernHeight
    (x y : ModularCurveHeight.ToroidalSurfaceChowElem) :
    LogChernIntersection.toroidalChernHeight 1 toroidalSurfaceElemChernPairing.arithDeg 1
        ![x, y] = ModularCurveHeight.arithPairing x y ∧
      LogChernIntersection.toroidalSelfHeight 1 toroidalSurfaceElemChernPairing.arithDeg 1 x =
        ModularCurveHeight.arithSelfIntersection x := by
  refine ⟨?_, ?_⟩
  · rw [LogChernIntersection.toroidalChernHeight_dim_one_apply, one_mul]
    rfl
  · rw [LogChernIntersection.toroidalSelfHeight_eq_pow, one_mul]
    rfl

/-- **Exact Petersson–Poincaré Planar Curvature Identity**: on the BKK punctured collar
`0 < r₀ ≤ exp(-exp 1)`, the smooth Chern curvature density of `GoodHermitianBundle.peterssonBundle`
equals `k` times `PoincareLogForm.poincarePlanarDensity`, with identically zero boundary Lelong
residue. -/
theorem peterssonCurvatureDensity_eq_poincarePlanarDensity (k deg : ℤ) (r₀ : ℝ)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ PoincareLogForm.iteratedExpRadius) :
    (GoodHermitianBundle.peterssonBundle k deg).chernCurvatureDensity ![r₀] =
        (k : ℝ) * PoincareLogForm.poincarePlanarDensity r₀ ∧
      (GoodHermitianBundle.peterssonBundle k deg).boundaryLelongResidue = 0 := by
  have ht : GoodHermitianBundle.IsPolydiskPoint 1 ![r₀] := fun j ↦ by
    rw [Subsingleton.elim j 0]
    exact ⟨hr₀_pos, hr₀_le⟩
  refine ⟨?_, GoodHermitianBundle.PreLogLogHermitianSheaf.boundaryLelongResidue_eq_zero _⟩
  rw [GoodHermitianBundle.chernCurvatureDensity_peterssonBundle k deg ht]
  change (k : ℝ) / (4 * Real.pi * (![r₀] 0) ^ 2 * (Real.log (1 / (![r₀] 0))) ^ 2) =
    (k : ℝ) * (1 / (4 * Real.pi * r₀ ^ 2 * Real.log (1 / r₀) ^ 2))
  simp only [Matrix.cons_val_zero]
  ring

/-- **Unified Gauss–Bonnet, Orbifold Area, and Cusp Horoball Chern Integral Theorem**:
across `ModularCurveHeight` and `HyperbolicCuspGreen`, the open-stratum Petersson curvature
integral equals `deg_ℚ(ℒ_k) = k d_Γ / 12` without cusp Dirac residue, hyperbolic areas agree on
`X(1)`, `X₀(2)`, `X₀(3)`, and `X(2)`, and improper cusp-collar radial integrals converge to
`k / (2 log(1 / r₀))`. -/
theorem modularCurve_gaussBonnet_and_orbifold_eq
    (S : ModularCurveHeight.ModularCurveSurface) (k : ℤ) (r₀ : ℝ)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1) :
    S.peterssonCurvatureIntegral k = (S.modularBundleDegree k : ℝ) ∧
      ModularCurveHeight.modularSurfaceSL2Z.hyperbolicArea =
        HyperbolicCuspGreen.modularCurveX1.hyperbolicArea ∧
      ModularCurveHeight.modularSurfaceGamma0Two.hyperbolicArea =
        HyperbolicCuspGreen.modularCurveX0Two.hyperbolicArea ∧
      ModularCurveHeight.modularSurfaceGamma0Three.hyperbolicArea =
        HyperbolicCuspGreen.modularCurveX0Three.hyperbolicArea ∧
      ModularCurveHeight.modularSurfaceGammaTwo.hyperbolicArea =
        HyperbolicCuspGreen.thricePuncturedLine.hyperbolicArea ∧
      Tendsto (fun ε : ℝ ↦ ∫ ρ in ε..r₀, ModularCurveHeight.peterssonRadialDensity k ρ)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (ModularCurveHeight.peterssonHoroballCuspIntegral k 1 r₀)) := by
  refine ⟨ModularCurveHeight.peterssonCurvatureIntegral_eq_modularBundleDegree S k,
    ?_, ?_, ?_, ?_,
    ModularCurveHeight.tendsto_integral_peterssonRadialDensity_nhdsWithin_zero k hr₀_pos hr₀_lt⟩
  · rw [HyperbolicCuspGreen.modularCurveX1_gaussBonnet_and_weight12.2.2.1]
    change ((1 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3
    push_cast
    ring
  · rw [HyperbolicCuspGreen.modularCurveX0_two_and_three_areas.2.1]
    change ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi
    push_cast
    ring
  · rw [HyperbolicCuspGreen.modularCurveX0_two_and_three_areas.2.2.2]
    change ((4 : ℕ) : ℝ) * (Real.pi / 3) = 4 * Real.pi / 3
    push_cast
    ring
  · rw [HyperbolicCuspGreen.thricePuncturedLine_invariants.1]
    change ((6 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi
    push_cast
    ring

/-- Integrated modular curve Petersson tower pairing a compactified modular curve arithmetic
surface `S` with a Kronecker–Rohrlich–Kühn spectral invariant `K`. -/
structure PeterssonCurveTower where
  /-- Underlying compactified modular curve arithmetic surface `𝒳_Γ`. -/
  surface : ModularCurveHeight.ModularCurveSurface
  /-- Spectral invariant `z_{-1} = ζ'(-1)/ζ(-1)` governing Kühn's `Δ`-Bézout formula. -/
  kuhn : ModularCurveHeight.KuhnModularSelfIntersection

/-- Concrete `0`-hypothesis `PeterssonCurveTower` witness 1 on `𝒳(1)` at `z_{-1} = 0`. -/
def levelOneZeroZetaTower : PeterssonCurveTower where
  surface := ModularCurveHeight.modularSurfaceSL2Z
  kuhn := ⟨0⟩

/-- Concrete `0`-hypothesis `PeterssonCurveTower` witness 2 on `𝒳(2)` at `z_{-1} = 1`. -/
def gammaTwoUnitZetaTower : PeterssonCurveTower where
  surface := ModularCurveHeight.modularSurfaceGammaTwo
  kuhn := ⟨1⟩

/-- Concrete `0`-hypothesis `PeterssonCurveTower` witness 3 on `𝒳_1(5)` at `z_{-1} = 1`. -/
def gamma1FiveUnitZetaTower : PeterssonCurveTower where
  surface := ModularCurveHeight.modularSurfaceGamma1Five
  kuhn := ⟨1⟩

/-- Concrete `0`-hypothesis `PeterssonCurveTower` witness 4 on `𝒳(5)` at `z_{-1} = 1`. -/
def gammaFiveUnitZetaTower : PeterssonCurveTower where
  surface := ModularCurveHeight.modularSurfaceGammaFive
  kuhn := ⟨1⟩

/-- Inhabited instance on `PeterssonCurveTower` witnessed by `levelOneZeroZetaTower`. -/
scoped instance instInhabitedPeterssonCurveTower : Inhabited PeterssonCurveTower :=
  ⟨levelOneZeroZetaTower⟩

namespace PeterssonCurveTower

/-- Analytic pre-log-log Hermitian modular bundle `ℳ̄_k` associated to weight `k` on `T`. -/
noncomputable def analyticBundle (T : PeterssonCurveTower) (k : ℤ) :
    GoodHermitianBundle.PreLogLogHermitianSheaf 1 :=
  GoodHermitianBundle.peterssonBundle k (k * (T.surface.levelIndex : ℤ))

/-- Pre-log-log arithmetic Chow class `ĉ₁(ℒ̄_k)` in `ToroidalSurfaceChowElem`. -/
noncomputable def chowWeightClass (T : PeterssonCurveTower) (k : ℤ) :
    ModularCurveHeight.ToroidalSurfaceChowElem :=
  (T.kuhn.canonicalBundle T.surface).weightClass k

/-- Squared-norm rescaled Chow class `ĉ₁(ℒ̄_k[λ])` for `‖·‖^2 ↦ e^{-λ k} ‖·‖^2`. -/
noncomputable def rescaledSqNormClass (T : PeterssonCurveTower) (k : ℤ) (lam : ℝ) :
    ModularCurveHeight.ToroidalSurfaceChowElem :=
  (T.kuhn.canonicalBundle T.surface).rescaledSqNormWeightClass k lam

/-- Toroidal arithmetic self-height `h_{ℒ̄_k}(𝒳_Γ)` computed via `toroidalSelfHeight 1`. -/
noncomputable def selfHeight (T : PeterssonCurveTower) (k : ℤ) : ℝ :=
  LogChernIntersection.toroidalSelfHeight 1 toroidalSurfaceElemChernPairing.arithDeg 1
    (T.chowWeightClass k)

@[scoped simp]
theorem boundaryLelongResidue_analyticBundle (T : PeterssonCurveTower) (k : ℤ) :
    (T.analyticBundle k).boundaryLelongResidue = 0 :=
  GoodHermitianBundle.PreLogLogHermitianSheaf.boundaryLelongResidue_eq_zero _

/-- Exact identification of `T.selfHeight k` with Kühn's closed-form Petersson self-intersection
`-(d_Γ k^2 / 12) (z_{-1} + 1/2)`. -/
theorem selfHeight_eq_kuhn (T : PeterssonCurveTower) (k : ℤ) :
    T.selfHeight k =
      -(T.surface.levelIndex : ℝ) * (k : ℝ) ^ 2 / 12 *
        (T.kuhn.zetaLogDerivMinusOne + 1 / 2) := by
  unfold selfHeight chowWeightClass
  rw [(toroidalSurfaceElem_pairing_eq_toroidalChernHeight _ 0).2,
    T.kuhn.selfIntersection_canonicalBundle, T.kuhn.modularSelfIntersection_eq]

/-- Squared-norm rescaling law for `toroidalSelfHeight 1` on `T.rescaledSqNormClass k lam`. -/
theorem selfHeight_rescaledSqNorm (T : PeterssonCurveTower) (k : ℤ) (lam : ℝ) :
    LogChernIntersection.toroidalSelfHeight 1 toroidalSurfaceElemChernPairing.arithDeg 1
        (T.rescaledSqNormClass k lam) =
      T.selfHeight k + (k : ℝ) ^ 2 * (T.surface.levelIndex : ℝ) / 12 * lam := by
  unfold rescaledSqNormClass selfHeight chowWeightClass
  rw [(toroidalSurfaceElem_pairing_eq_toroidalChernHeight _ 0).2,
    (toroidalSurfaceElem_pairing_eq_toroidalChernHeight _ 0).2,
    (T.kuhn.canonicalBundle T.surface).selfIntersection_rescaledSqNormWeightClass,
    ← (T.kuhn.canonicalBundle T.surface).selfIntersection_weightClass]
  rfl

end PeterssonCurveTower

/-- Unconditional numerical evaluations of `PeterssonCurveTower.selfHeight` across levels
`N ∈ {1, 2, 5}`. -/
theorem concrete_petersson_towers_evaluations :
    levelOneZeroZetaTower.selfHeight 12 = -6 ∧
      gammaTwoUnitZetaTower.selfHeight 2 = -3 ∧
      gamma1FiveUnitZetaTower.selfHeight 2 = -6 ∧
      gammaFiveUnitZetaTower.selfHeight 2 = -30 := by
  rw [levelOneZeroZetaTower.selfHeight_eq_kuhn, gammaTwoUnitZetaTower.selfHeight_eq_kuhn,
    gamma1FiveUnitZetaTower.selfHeight_eq_kuhn, gammaFiveUnitZetaTower.selfHeight_eq_kuhn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change -((1 : ℕ) : ℝ) * ((12 : ℤ) : ℝ) ^ 2 / 12 * ((0 : ℝ) + 1 / 2) = -6
    norm_num
  · change -((6 : ℕ) : ℝ) * ((2 : ℤ) : ℝ) ^ 2 / 12 * ((1 : ℝ) + 1 / 2) = -3
    norm_num
  · change -((12 : ℕ) : ℝ) * ((2 : ℤ) : ℝ) ^ 2 / 12 * ((1 : ℝ) + 1 / 2) = -6
    norm_num
  · change -((60 : ℕ) : ℝ) * ((2 : ℤ) : ℝ) ^ 2 / 12 * ((1 : ℝ) + 1 / 2) = -30
    norm_num

/-- **Unified Kühn Petersson Self-Intersection, Ramanujan `Δ`-Bézout, and Bost–Faltings Theorem**:
combines Ramanujan's weight-`12` cusp order `1` and `O(|q|)` unit remainder, scalar rescaling
invariance of modular Bézout, quadratic weight/level scaling across `N ∈ {1, 2, 3, 5}`, and the
Bost–Faltings stack Hodge self-intersection on `M̄_{1,1}`. -/
theorem kuhn_petersson_ramanujan_synthesis (T : PeterssonCurveTower) (k : ℤ)
    (cuspTerm archIntegral u : ℝ) :
    GoodHermitianBundle.lelongDivisorOrder 1
        (fun t ↦ -Real.log (GoodHermitianBundle.sectionNormSq
          (GoodHermitianBundle.peterssonBundle 12 1)
          GoodHermitianBundle.ramanujanCuspModelSection t)) 0 = 1 ∧
      (cuspTerm + (T.surface.levelIndex : ℝ) * u) -
          (archIntegral + u * T.surface.peterssonCurvatureIntegral 12) =
        cuspTerm - archIntegral ∧
      T.selfHeight k =
        -(T.surface.levelIndex : ℝ) * (k : ℝ) ^ 2 / 12 *
          (T.kuhn.zetaLogDerivMinusOne + 1 / 2) ∧
      T.kuhn.modularSelfIntersection ModularCurveHeight.modularSurfaceGamma1Five 2 =
        (1 / 3 : ℝ) * T.kuhn.levelOneSelfIntersectionTwelve ∧
      T.kuhn.stackFaltingsHodgeSelfIntersection =
        -(1 / 24 : ℝ) * (T.kuhn.zetaLogDerivMinusOne + 1 / 2 - Real.log (2 * Real.pi)) :=
  ⟨GoodHermitianBundle.ramanujan_delta_petersson_decomposition.2,
    ModularCurveHeight.bezout_scalar_rescaling_invariance T.surface cuspTerm archIntegral u,
    T.selfHeight_eq_kuhn k,
    (ModularCurveHeight.concrete_selfIntersection_ratios T.kuhn).2.2.2.2.2.2,
    T.kuhn.stackFaltingsHodgeSelfIntersection_eq⟩

/-- **Wolpert Cusp Green Extraction, Manin–Drinfeld Zero Height, and Freixas Cancellation**:
unifies the BKK cusp Green decomposition and asymptotic recovery of Wolpert's constant `κ_P`,
vanishing of the Néron–Tate cusp height `ĥ_NT(D_P - D_Q) = 0` under Manin–Drinfeld torsion,
and Freixas–Kühn's exact cancellation between `h_{ℒ̄_2}` and `(2g - 2 + c_∞)(2 z_{-1} + 1)` on
torsion-free modular curves. -/
theorem cuspGreen_maninDrinfeld_and_freixas_riemannRoch
    {A : Type u} {C : Type v} [CommRing A] [Algebra ℝ A]
    [ModularCurveHeight.IsToroidalSurfaceChowRing A]
    (H : ModularCurveHeight.CuspHeightPairing A C) (P Q : C)
    (T : PeterssonCurveTower) (htf : T.surface.IsTorsionFree) (κ_P w : ℝ) :
    Tendsto
        (fun r : ℝ ↦
          (HyperbolicCuspGreen.bkkCuspGreenPotential κ_P r + (0 : ℝ)) -
            2 * Real.log (1 / r) + 2 * Real.log (2 * Real.log (1 / r)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds κ_P) ∧
      H.neronTateCuspHeight P Q = 0 ∧
      ModularCurveHeight.arithSelfIntersection (H.cuspClass P - H.cuspClass Q) ≤ 0 ∧
      ModularCurveHeight.arithSelfIntersection
          ((ModularCurveHeight.twoCuspModelPairing w).cuspClass true -
            (ModularCurveHeight.twoCuspModelPairing w).cuspClass false) = -(w ^ 2) ∧
      T.kuhn.modularSelfIntersection T.surface 2 +
          (T.surface.logCanonicalEulerChar : ℝ) * T.kuhn.gilletSouleConstant = 0 ∧
      ModularCurveHeight.arithSelfIntersection (T.rescaledSqNormClass 2 (Real.log 2)) +
          (T.surface.logCanonicalEulerChar : ℝ) * T.kuhn.gilletSouleConstant =
        2 * (T.surface.logCanonicalEulerChar : ℝ) * Real.log 2 := by
  have hfreixas :=
    ModularCurveHeight.freixas_kuhn_modularCurve_cancellation T.kuhn T.surface htf
  refine ⟨HyperbolicCuspGreen.tendsto_wolpertConstant_extraction κ_P tendsto_const_nhds,
    H.neronTateCuspHeight_eq_zero P Q,
    (H.cuspDiff_selfIntersection_nonpos P Q).2.1,
    ModularCurveHeight.twoCuspModelPairing_diff_selfIntersection w,
    hfreixas.1, hfreixas.2⟩

/-! ### Section 4: Hilbert–Shimura Toroidal Compactifications and Unified Sharpness Suite -/

/-- Standard totally positive unimodular cusp cone `((2, 1), (1, 1))` (`det = 1`). -/
def stdToroidalCuspCone : HilbertShimuraVolume.ToroidalCuspCone :=
  ⟨2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Second totally positive unimodular Hirzebruch cusp cone `((3, 1), (2, 1))` (`det = 1`). -/
def hirzebruchToroidalCuspCone : HilbertShimuraVolume.ToroidalCuspCone :=
  ⟨3, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Toroidally resolved Hilbert modular automorphic bundle uniting an admissible Hirzebruch cusp
resolution chain, positive Hodge volume `ν > 0`, unimodular totally positive cusp cone `σ`, unit
BKK arithmetic height `h_BB(𝓜̄₁)`, and parallel weight `k`. -/
structure ToroidalHilbertSheaf (m : ℕ) where
  /-- Admissible linear Hirzebruch cusp resolution chain (`2 ≤ bᵢ`). -/
  chain : HilbertShimuraVolume.HirzebruchCuspChain m
  /-- Positive normalized hyperbolic Hodge volume `ν(X) > 0`. -/
  hodgeVol : ℚ
  /-- Positivity of `hodgeVol`. -/
  hodgeVol_pos : 0 < hodgeVol
  /-- Unimodular totally positive toroidal cusp cone governing local Petersson coordinates. -/
  cuspCone : HilbertShimuraVolume.ToroidalCuspCone
  /-- Unit-weight Burgos–Kramer–Kühn cubic self-height `h_BB(𝓜̄₁)`. -/
  unitHeight : ℝ
  /-- Parallel automorphic weight `(k, k)` (`k = 2` is the log-canonical bundle `ω_{X̄_Σ}(D)`). -/
  weight : ℤ

/-- Concrete `0`-hypothesis `ToroidalHilbertSheaf` witness 1 on `chainWitnessA1` (`b = ![2]`). -/
def hilbertA1UnitBundle : ToroidalHilbertSheaf 1 :=
  ⟨HilbertShimuraVolume.chainWitnessA1, 1 / 12, by norm_num, stdToroidalCuspCone, 1, 2⟩

/-- Concrete `0`-hypothesis `ToroidalHilbertSheaf` witness 2 on `chainWitnessThreeTwo` (`![3, 2]`).
-/
def hilbertJungThreeTwoBundle : ToroidalHilbertSheaf 2 :=
  ⟨HilbertShimuraVolume.chainWitnessThreeTwo, 1 / 6, by norm_num, hirzebruchToroidalCuspCone, 2, 2⟩

/-- Concrete `0`-hypothesis `ToroidalHilbertSheaf` witness 3 on `chainWitnessA3` (`![2, 2, 2]`). -/
def hilbertA3ThreeChainBundle : ToroidalHilbertSheaf 3 :=
  ⟨HilbertShimuraVolume.chainWitnessA3, 1 / 2, by norm_num, stdToroidalCuspCone, 3, 4⟩

namespace ToroidalHilbertSheaf

/-- Underlying untwisted `BailyBorelPullbackSheaf` (`c = 0`) associated to `H`. -/
def pureBailyBorel {m : ℕ} (H : ToroidalHilbertSheaf m) :
    HilbertShimuraVolume.BailyBorelPullbackSheaf m :=
  HilbertShimuraVolume.BailyBorelPullbackSheaf.purePullback
    H.chain H.hodgeVol H.hodgeVol_pos H.unitHeight H.weight

/-- Geometric top self-intersection volume `(π* c₁(𝓜_k))²` on `X̄_Σ`. -/
def topGeometricVol {m : ℕ} (H : ToroidalHilbertSheaf m) : ℝ :=
  HilbertShimuraVolume.toroidalTopGeometricDegree (d := 2)
    H.chain.realMatrix (2 * (H.hodgeVol : ℝ)) H.weight 0

/-- Arithmetic Burgos–Kramer–Kühn cubic self-height `deĝ(ĉ₁(π* 𝓜̄_k)^3)` on `X̄_Σ`. -/
def topArithmeticHeight {m : ℕ} (H : ToroidalHilbertSheaf m) : ℝ :=
  HilbertShimuraVolume.toroidalTopArithmeticHeight (d := 2)
    H.chain.realMatrix H.unitHeight H.weight 0

@[scoped simp]
theorem topGeometricVol_eq {m : ℕ} (H : ToroidalHilbertSheaf m) :
    H.topGeometricVol = (H.weight : ℝ) ^ 2 * (2 * (H.hodgeVol : ℝ)) :=
  HilbertShimuraVolume.toroidalTopGeometricDegree_pure H.chain.realMatrix _ H.weight

@[scoped simp]
theorem topArithmeticHeight_eq {m : ℕ} (H : ToroidalHilbertSheaf m) :
    H.topArithmeticHeight = (H.weight : ℝ) ^ 3 * H.unitHeight :=
  HilbertShimuraVolume.toroidalTopArithmeticHeight_pure H.chain.realMatrix H.unitHeight H.weight

end ToroidalHilbertSheaf

/-- **Hirzebruch Cusp Negative-Definiteness, Hodge `(1, m)` Signature, and Cusp Orthogonality**:
unifies negative-definiteness of linear Hirzebruch chains and closed cycles, the Hodge-index
`(1, m)` signature on the resolved lattice, analytic zero Lelong slope of the Hilbert Petersson
potential, and exact orthogonality `deg_{Eᵢ}(π* 𝓜̄_k) = 0` to all cusp resolution curves. -/
theorem hilbert_hirzebruch_hodge_and_orthogonality {m n : ℕ}
    (H : ToroidalHilbertSheaf m) (Cyc : HilbertShimuraVolume.HirzebruchCuspCycle n)
    (u₂ : ℝ) (hu₂ : 0 < u₂) :
    (∀ c : Fin m → ℝ, c ≠ 0 → H.chain.quadForm c < 0) ∧
      (∀ c : Fin (n + 1) → ℝ, c ≠ 0 →
        dotProduct c ((HilbertShimuraVolume.hirzebruchCycleRealMatrix Cyc.selfNeg).mulVec c) <
          0) ∧
      (∀ w : ℝ, w ≠ 0 →
        0 < HilbertShimuraVolume.resolvedIntersectionPairing H.hodgeVol H.chain.selfNeg
          (w, 0) (w, 0)) ∧
      Tendsto
        (fun t : ℝ ↦
          (-(H.weight : ℝ) *
            Real.log (4 * (H.cuspCone.α₁ * t + H.cuspCone.β₁ * u₂) *
              (H.cuspCone.α₂ * t + H.cuspCone.β₂ * u₂))) / t)
        atTop (nhds 0) ∧
      (∀ i : Fin m, H.pureBailyBorel.cuspCurveDegree i = 0) ∧
      H.pureBailyBorel.lelongDefectNormSq = 0 := by
  have hhodge := HilbertShimuraVolume.resolvedIntersectionPairing_hodge_signature
    H.hodgeVol_pos H.chain.selfNeg H.chain.two_le_selfNeg
  have horth := HilbertShimuraVolume.purePullback_cuspCurve_degree_zero
    H.chain H.hodgeVol H.hodgeVol_pos H.unitHeight H.weight
  exact ⟨fun _ hc ↦ H.chain.quadForm_neg_of_ne_zero hc,
    HilbertShimuraVolume.hirzebruchCycleMatrix_neg_def
      Cyc.selfNeg Cyc.two_le_selfNeg Cyc.exists_three_le,
    hhodge.1,
    HilbertShimuraVolume.peterssonLogPotential_lelongSlope_tendsto_zero H.cuspCone H.weight hu₂,
    horth.1, horth.2⟩

/-- **Mumford Proportionality, Common Toroidal Refinement Invariance, and Canonical Discrepancy**:
synthesizes Mumford's Hilbert volume formula `2 k² ν = (k² / 2) χ_orb`, common toroidal fan
refinement invariance of BKK heights, crossing blowup log-canonical invariance, and Hirzebruch's
canonical square formula `K² = 2 χ_orb - ∑(bᵢ - 2) < 2 χ_orb`. -/
theorem hilbert_mumford_subdivision_and_logCanonical {m n d m₁ m₂ m₁₂ : ℕ}
    (H : ToroidalHilbertSheaf m) (Cyc : HilbertShimuraVolume.HirzebruchCuspCycle n)
    (ρ₁ : HilbertShimuraVolume.ToroidalRefinementMorphism d m₁ m₁₂)
    (ρ₂ : HilbertShimuraVolume.ToroidalRefinementMorphism d m₂ m₁₂)
    (hcompat : ρ₁.targetMatrix = ρ₂.targetMatrix) (b : Fin (n + 2) → ℤ) :
    H.pureBailyBorel.geometricSelfIntersection = H.topGeometricVol ∧
      H.pureBailyBorel.geometricSelfIntersection =
        ((H.weight : ℝ) ^ 2 / 2) * (H.pureBailyBorel.eulerVolume : ℝ) ∧
      HilbertShimuraVolume.toroidalTopArithmeticHeight (d := d) ρ₁.sourceMatrix
          H.unitHeight H.weight 0 =
        HilbertShimuraVolume.toroidalTopArithmeticHeight (d := d) ρ₂.sourceMatrix
          H.unitHeight H.weight 0 ∧
      dotProduct (fun _ : Fin (n + 3) ↦ (1 : ℝ))
          ((HilbertShimuraVolume.hirzebruchChainRealMatrix
            (HilbertShimuraVolume.blowupFirstCrossingWeights b)).mulVec (fun _ ↦ 1)) =
        dotProduct (fun _ : Fin (n + 2) ↦ (1 : ℝ))
          ((HilbertShimuraVolume.hirzebruchChainRealMatrix b).mulVec (fun _ ↦ 1)) - 1 ∧
      2 * (4 * (H.hodgeVol : ℝ)) +
          dotProduct (fun _ : Fin (n + 1) ↦ (1 : ℝ))
            ((HilbertShimuraVolume.hirzebruchCycleRealMatrix Cyc.selfNeg).mulVec (fun _ ↦ 1)) <
        2 * (4 * (H.hodgeVol : ℝ)) := by
  have hmum := HilbertShimuraVolume.mumford_hilbert_volume_proportionality
    H.chain H.hodgeVol H.hodgeVol_pos H.unitHeight H.weight
  have href := HilbertShimuraVolume.toroidal_common_refinement_height_invariant
    ρ₁ ρ₂ hcompat H.unitHeight H.weight
  have hblow := HilbertShimuraVolume.blowupFirstCrossing_logCanonical_invariant b
  have hmin := HilbertShimuraVolume.hirzebruch_minimal_surface_canonical_sq Cyc H.hodgeVol
  refine ⟨?_, hmum.2, href.1, hblow.2, hmin.2⟩
  unfold ToroidalHilbertSheaf.pureBailyBorel
  rw [H.topGeometricVol_eq, hmum.1]
  ring

/-- **Real Quadratic Hilbert Modular Cusp Cycles and Level-`2` Icosahedral Noether Genus**:
unifies the `det = 2, 5, 4` Hirzebruch chain determinants, periodic continued-fraction cusp units
and cusp cycles for `ℚ(√5)` (`b = ![3]`) and `ℚ(√2)` (`b = ![4, 2]`), concrete heights on
`hilbertJungThreeTwoBundle`, and Hirzebruch's level-`2` icosahedral surface over `ℚ(√5)` having
`(π* 𝓜₂)² = 8`, `K² = -7`, `χ_top = 19`, and Noether arithmetic genus `(K² + χ_top) / 12 = 1`. -/
theorem hilbert_quadratic_fields_and_noether_genus :
    (-HilbertShimuraVolume.hirzebruchChainMatrix ![2]).det = 2 ∧
      (-HilbertShimuraVolume.hirzebruchChainMatrix ![3, 2]).det = 5 ∧
      (-HilbertShimuraVolume.hirzebruchChainMatrix ![2, 2, 2]).det = 4 ∧
      (HilbertShimuraVolume.qSqrtFiveCuspCycle.selfNeg 0 = 3 ∧
        3 - 1 / ((3 + Real.sqrt 5) / 2) = (3 + Real.sqrt 5) / 2) ∧
      (HilbertShimuraVolume.qSqrtTwoCuspCycle.selfNeg 0 = 4 ∧
        4 - 1 / (2 - 1 / (2 + Real.sqrt 2)) = 2 + Real.sqrt 2) ∧
      hilbertJungThreeTwoBundle.topArithmeticHeight = 16 ∧
      ((-7 : ℝ) + ((4 : ℝ) + 15)) / 12 = 1 := by
  refine ⟨HilbertShimuraVolume.det_neg_hirzebruchChainMatrix_two,
    HilbertShimuraVolume.det_neg_hirzebruchChainMatrix_three_two,
    HilbertShimuraVolume.det_neg_hirzebruchChainMatrix_two_two_two,
    ⟨rfl, HilbertShimuraVolume.qSqrtFive_hirzebruch_period.2⟩,
    ⟨rfl, HilbertShimuraVolume.qSqrtTwo_hirzebruch_period.2⟩, ?_, ?_⟩
  · rw [hilbertJungThreeTwoBundle.topArithmeticHeight_eq]
    change ((2 : ℤ) : ℝ) ^ 3 * 2 = 16
    norm_num
  · linarith [HilbertShimuraVolume.qSqrtFive_levelTwo_noether_genus.2.2.2]

/-! ### Section 5: Five-Pillar Sharpness Suite for Logarithmic Arakelov Intersection Theory -/

/-- **Sharpness Pillar A (Necessity of Unimodularity, Non-Zero Columns, and `e^{-e}` Collar)**:
the singular `A₁`-cone `[[1, 1], [0, 2]]` (`det = 2`) fails unimodularity and lattice
surjectivity, a zero-column matrix sends boundary coordinates to `1` outside the punctured locus,
and at interior radius `e^{-1/2} ∈ (e^{-e}, 1)` the iterated gauge `logLogInv` becomes negative. -/
theorem sharpness_nonunimodular_and_escape (r : Fin 2 → ℝ) :
    ¬ ToroidalConeFan.IsUnimodularCone ToroidalConeFan.a1SingularCone ∧
      ¬ Function.Surjective ToroidalConeFan.a1SingularCone.mulVec ∧
      ToroidalConeFan.torusMonomialMap ToroidalConeFan.zeroColEscapeMatrix r 0 = 1 ∧
      ToroidalConeFan.logLogInv (Real.exp (-(1 / 2 : ℝ))) < 0 :=
  ⟨ToroidalConeFan.not_isUnimodularCone_a1SingularCone,
    ToroidalConeFan.a1SingularCone_not_surjective,
    (ToroidalConeFan.zeroColEscapeMatrix_leaves_punctured_locus r).1,
    ToroidalConeFan.interior_radius_logLogInv_neg.2.2.2⟩

/-- **Sharpness Pillar B (Non-Smoothability and Unboundedness of Cusp Metrics)**:
for every non-zero modular weight `k ≠ 0` and cusp collar radius `r₀ > 0`, no continuous density
`β` on `[0, r₀]` matches the Poincaré–Petersson curvature integral on sub-annuli, and no bounded
potential `|ψ| ≤ M` on `(0, r₀]` approximates Wolpert's hyperbolic cusp potential within `1`. -/
theorem sharpness_no_smooth_or_bounded_cusp {k : ℤ} (hk : k ≠ 0) (r₀ M : ℝ)
    (hr₀ : 0 < r₀) (ψ : ℝ → ℝ) (hψ : ∀ r ∈ Set.Ioc (0 : ℝ) r₀, |ψ r| ≤ M) :
    (¬ ∃ β : ℝ → ℝ, ContinuousOn β (Set.Icc 0 r₀) ∧
        ∀ ε r : ℝ, 0 < ε → ε ≤ r → r ≤ min r₀ (1 / 2) →
          (∫ ρ in ε..r, 2 * ρ * β ρ) =
            ∫ ρ in ε..r, ModularCurveHeight.peterssonRadialDensity k ρ) ∧
      (∃ r ∈ Set.Ioc (0 : ℝ) r₀,
        1 < |ψ r - HyperbolicCuspGreen.logCanonicalHypPotential r|) :=
  ⟨ModularCurveHeight.no_smooth_petersson_curvature hk hr₀,
    HyperbolicCuspGreen.no_bounded_potential_matches_wolpert hr₀ M ψ hψ⟩

/-- **Sharpness Pillar C (Anomalous Non-Zero Lelong Slope Breaking Poincaré–Lelong and Bézout)**:
any non-zero polynomial-growth parameter `α₀ ≠ 0` (`‖e(z)‖² = |z_{j₀}|^{2 α₀}`) violates
`IsPreLogLogHermitianMetric`, shifts the normalized section Lelong multiplicity from `m` to
`m + α₀ ≠ m`, creates a non-zero origin Stokes jump, and falsifies naive toroidal Bézout
(`41 / 2 ≠ 20` on `SurfaceLogChowRing`). -/
theorem sharpness_anomalous_lelong_defect {r : ℕ} (j₀ : Fin r) (α₀ : ℝ)
    (hα₀ : α₀ ≠ 0) (m : ℤ) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ¬ GoodHermitianBundle.IsPreLogLogHermitianMetric r
        (GoodHermitianBundle.logSingularPotential r j₀ α₀) ∧
      GoodHermitianBundle.lelongDivisorOrder r
        (fun t ↦ -Real.log ((t j₀) ^ (2 * m) *
          Real.exp (-GoodHermitianBundle.logSingularPotential r j₀ α₀ t))) j₀ ≠ (m : ℝ) ∧
      Tendsto
        (fun ε ↦ (∫ s in ε..r₀, BoundaryStokesResidue.logGreenLaplacian s * (r₀ - s)) +
          (∫ s in ε..r₀, (s * BoundaryStokesResidue.logGreenDeriv s) * (-1 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds r₀) ∧
      (∃ (A : LogChernIntersection.AnomalousLelongSection
            LogChernIntersection.SurfaceLogChowRing 1 1)
          (L₀ : LogChernIntersection.SurfaceLogChowRing),
        LogChernIntersection.toroidalChernHeight 1
            LogChernIntersection.surfaceLogChernPairing.arithDeg 1 (Fin.snoc ![L₀] A.naiveBundle) ≠
          A.naiveBezoutRHS 0 LogChernIntersection.surfaceLogChernPairing.arithDeg ![L₀]) := by
  rcases LogChernIntersection.exists_anomalous_lelong_bezout_counterexample with
    ⟨A, L₀, _, _, _, hne⟩
  exact ⟨(GoodHermitianBundle.not_isPreLogLogHermitianMetric_logSingularPotential j₀ hα₀).2.2.1,
    (GoodHermitianBundle.anomalous_lelong_residue_of_logSingularPotential j₀ hα₀ m).2.2,
    (BoundaryStokesResidue.poincare_lelong_nonzero_origin_residue hr₀).1,
    ⟨A, L₀, hne⟩⟩

/-- **Sharpness Pillar D (Boundary-Divisor Twists Breaking Orthogonality and Lowering Volumes)**:
twisting `π* 𝓜̄_k` by any non-zero boundary divisor `c ≠ 0` introduces positive Lelong defect
`0 < ∑ cᵢ²`, breaks cusp-curve orthogonality `deg_{Eᵢ}(L_tw) ≠ 0` for some `Eᵢ`, and strictly
lowers geometric self-intersection `L_tw² < L²` (and likewise on closed Hirzebruch cusp cycles). -/
theorem sharpness_boundary_twist_drop {m n : ℕ}
    (H : ToroidalHilbertSheaf m) (Cyc : HilbertShimuraVolume.HirzebruchCuspCycle n)
    {c : Fin m → ℝ} (hc : c ≠ 0) {d : Fin (n + 1) → ℝ} (hd : d ≠ 0) :
    let L_tw := H.pureBailyBorel.twistByBoundary c
    0 < L_tw.lelongDefectNormSq ∧
      (∃ i : Fin m, L_tw.cuspCurveDegree i ≠ 0) ∧
      L_tw.geometricSelfIntersection < H.pureBailyBorel.geometricSelfIntersection ∧
      dotProduct d ((HilbertShimuraVolume.hirzebruchCycleRealMatrix Cyc.selfNeg).mulVec d) < 0 := by
  intro L_tw
  have hbrk := HilbertShimuraVolume.boundaryTwist_breaks_cuspCurve_orthogonality
    H.chain H.hodgeVol H.hodgeVol_pos H.unitHeight H.weight hc
  have hlt := HilbertShimuraVolume.boundaryTwist_selfIntersection_strict_lt
    H.chain H.hodgeVol H.hodgeVol_pos H.unitHeight H.weight hc
  have hcyc := HilbertShimuraVolume.boundaryTwist_cycle_sharpness Cyc hd
  exact ⟨hbrk.1, hbrk.2, hlt.2, hcyc.1⟩

/-- **Sharpness Pillar E (Un-Damped Boundary Stokes Residue Breaking Star Commutativity & Volume)**:
when boundary Stokes residues do not vanish, `BoundaryResidueAlgebra` fails
`IsLogArithmeticChowRing` and acquires a strict quadratic `+ c²` volume shift anomaly (`c ≠ 0`),
while `boundaryResidueComplex` fails `IsStokesBalanced` and star-product commutativity
(`T(1) * T(0) ≠ T(0) * T(1)`). -/
theorem sharpness_stokes_residue_anomaly (z c : ℝ) (hc : c ≠ 0) :
    ¬ LogArithmeticChow.IsLogArithmeticChowRing LogArithmeticChow.resChern
        LogArithmeticChow.resOpenInt LogArithmeticChow.resArch LogArithmeticChow.resArithDeg ∧
      LogArithmeticChow.logArithVol LogArithmeticChow.resArithDeg 2
          (⟨z, 0⟩ + LogArithmeticChow.resConstMetric c) =
        LogArithmeticChow.logArithVol LogArithmeticChow.resArithDeg 2 ⟨z, 0⟩ +
          2 * c * LogArithmeticChow.openComplexVol LogArithmeticChow.resChern
            LogArithmeticChow.resOpenInt 2 ⟨z, 0⟩ + c ^ 2 ∧
      LogArithmeticChow.logArithVol LogArithmeticChow.resArithDeg 2
          (⟨z, 0⟩ + LogArithmeticChow.resConstMetric c) ≠
        LogArithmeticChow.logArithVol LogArithmeticChow.resArithDeg 2 ⟨z, 0⟩ +
          2 * c * LogArithmeticChow.openComplexVol LogArithmeticChow.resChern
            LogArithmeticChow.resOpenInt 2 ⟨z, 0⟩ ∧
      ¬ GreenPairCalculus.IsStokesBalanced GreenPairCalculus.boundaryResidueComplex ∧
      GreenPairCalculus.logSingularTriple 1 * GreenPairCalculus.logSingularTriple 0 ≠
        GreenPairCalculus.logSingularTriple 0 * GreenPairCalculus.logSingularTriple 1 :=
  ⟨LogArithmeticChow.not_isLogArithmeticChowRing_boundaryResidue,
    LogArithmeticChow.boundaryResidue_vol_quadratic_anomaly z c,
    LogArithmeticChow.boundaryResidue_linear_shift_ne_of_ne_zero z hc,
    GreenPairCalculus.boundaryResidue_noncomm_and_not_stokesBalanced.1,
    GreenPairCalculus.boundaryResidue_noncomm_and_not_stokesBalanced.2.2.1⟩

/-- **Five-Hypothesis Sharpness Theorem for Burgos–Kramer–Kühn Toroidal Intersection Theory**:
simultaneously witnesses (1) non-unimodular `A₁`-cone failure, (2) non-smoothability of Petersson
cusp curvature on `[0, 1]`, (3) anomalous Lelong slope falsifying naive toroidal Bézout,
(4) non-zero boundary-divisor twist strictly lowering Hilbert–Shimura self-intersection, and
(5) un-damped boundary Stokes residue breaking `IsLogArithmeticChowRing` and star commutativity. -/
theorem bkk_toroidal_five_hypotheses_sharp :
    ¬ ToroidalConeFan.IsUnimodularCone ToroidalConeFan.a1SingularCone ∧
      (¬ ∃ β : ℝ → ℝ, ContinuousOn β (Set.Icc 0 1) ∧
        ∀ ε r : ℝ, 0 < ε → ε ≤ r → r ≤ min 1 (1 / 2) →
          (∫ ρ in ε..r, 2 * ρ * β ρ) =
            ∫ ρ in ε..r, ModularCurveHeight.peterssonRadialDensity 12 ρ) ∧
      (∃ (A : LogChernIntersection.AnomalousLelongSection
            LogChernIntersection.SurfaceLogChowRing 1 1)
          (L₀ : LogChernIntersection.SurfaceLogChowRing),
        LogChernIntersection.toroidalChernHeight 1
            LogChernIntersection.surfaceLogChernPairing.arithDeg 1 (Fin.snoc ![L₀] A.naiveBundle) ≠
          A.naiveBezoutRHS 0 LogChernIntersection.surfaceLogChernPairing.arithDeg ![L₀]) ∧
      (hilbertA1UnitBundle.pureBailyBorel.twistByBoundary ![1]).geometricSelfIntersection <
        hilbertA1UnitBundle.pureBailyBorel.geometricSelfIntersection ∧
      (¬ LogArithmeticChow.IsLogArithmeticChowRing LogArithmeticChow.resChern
          LogArithmeticChow.resOpenInt LogArithmeticChow.resArch LogArithmeticChow.resArithDeg ∧
        GreenPairCalculus.logSingularTriple 1 * GreenPairCalculus.logSingularTriple 0 ≠
          GreenPairCalculus.logSingularTriple 0 * GreenPairCalculus.logSingularTriple 1) := by
  have hc_ne : (![1] : Fin 1 → ℝ) ≠ 0 := fun h ↦ by
    have h0 : (1 : ℝ) = 0 := congrFun h 0
    norm_num at h0
  rcases LogChernIntersection.exists_anomalous_lelong_bezout_counterexample with
    ⟨A, L₀, _, _, _, hne⟩
  exact ⟨ToroidalConeFan.not_isUnimodularCone_a1SingularCone,
    ModularCurveHeight.no_smooth_petersson_curvature (by decide : (12 : ℤ) ≠ 0) zero_lt_one,
    ⟨A, L₀, hne⟩,
    (HilbertShimuraVolume.boundaryTwist_selfIntersection_strict_lt
      hilbertA1UnitBundle.chain hilbertA1UnitBundle.hodgeVol
      hilbertA1UnitBundle.hodgeVol_pos hilbertA1UnitBundle.unitHeight
      hilbertA1UnitBundle.weight hc_ne).2,
    ⟨LogArithmeticChow.not_isLogArithmeticChowRing_boundaryResidue,
      GreenPairCalculus.boundaryResidue_noncomm_and_not_stokesBalanced.2.2.1⟩⟩

end AlgebraicGeometry.Arakelov.ToroidalChernHeight

end
