module

public import PaperLib.NumberTheory.UnitaryShimura.MacdonaldBesselIntegral.SatakeEulerFactors
public import PaperLib.NumberTheory.UnitaryShimura.MacdonaldBesselIntegral.CauchySchurIdentity
public import PaperLib.NumberTheory.UnitaryShimura.MacdonaldBesselIntegral.SphericalCartanFormula
public import
  PaperLib.NumberTheory.UnitaryShimura.MacdonaldBesselIntegral.WhittakerSphericalUnfolding

/-!
# Unramified Local Ichino–Ikeda–Harris Period Ratio Synthesis

This headline module synthesizes the four unramified local sub-pillars for unitary
Gan–Gross–Prasad triples $(\mathrm{U}(n + 1), \mathrm{U}(n))$ over a non-archimedean local field
$F_v$ with quadratic unramified or split extension $E_v / F_v$ and residue cardinality $q_v > 1$:

1. **Satake & Twisted Asai Euler Ratios (`SatakeEuler`)**: Gross motive Euler factors
   $\Delta_{\mathrm{U}(n + 1), v}$, split and inert base-change Rankin–Selberg central factors
   $L_v(1/2, \mathrm{BC}(\pi_v) \times \mathrm{BC}(\sigma_v))$, split adjoint and inert twisted
   Asai factors $L_v(1, \pi_v, \mathrm{Ad})$, tempered real positivity, and $q_v \to \infty$
   asymptotics.
2. **Schur Bialternants & Rectangular Cauchy–Littlewood (`CauchySchur`)**: Everywhere-defined
   Gelfand–Tsetlin Schur polynomials $s_\mu$ on $\mathbb{C}^m$, $(n + 1) \times n$
   Cauchy–Littlewood summation, and Kondo–Jacquet–Shalika mirabolic adjoint summation.
3. **Macdonald Zonal Spherical Cartan Integration (`SphericalCartan`)**: Direct Cartan
   double-coset summation for split $\mathrm{U}(1) \hookrightarrow \mathrm{U}(2)$, inert
   anisotropic $\mathrm{U}(1) \hookrightarrow \mathrm{U}(1, 1)$, and inert quasi-split
   relative-$BC_1$ $\mathrm{U}(1, 1) \hookrightarrow \mathrm{U}(2, 1)$.
4. **Shintani–Casselman–Shalika Whittaker–Plancherel Unfolding (`WhittakerUnfold`)**: Iwasawa
   coweight cones, Borel modulus cancellation, mirabolic Whittaker inner products, and all-rank
   Whittaker–Plancherel ratio identities.

## Main Results

* `dominantWeightEquivNonnegCone`: Bijection between `CauchySchur.DominantWeight m` and
  `WhittakerUnfold.nonnegDominantCone m` preserving total degree and mirabolic zero-padding.
* `canonicalSchurCoweight`: Central-character-equivariant lift of `CauchySchur.schurPoly` to all
  integer coweights $\lambda \in \mathbb{Z}^{m + 1}$, agreeing identically with `schurPoly` on
  $\Lambda_{m + 1, \ge 0}^+$.
* `allRank_split_ichinoIkeda_unfolding` & `tempered_allRank_split_ichinoIkeda_unfolding`:
  **Arbitrary-Rank ($n = r + 1 \ge 1$) Split Unramified Ichino–Ikeda–Harris Formula** proving
  that the Shintani–Whittaker–Plancherel ratio evaluated on `canonicalSchurCoweight` equals
  `SatakeEuler.ichinoIkedaSplitRatio q α β` and is real and strictly positive for all tempered
  Satake parameters.
* `rankOne_three_way_ichinoIkeda_unification`: **Three-Way Rank-One Agreement** equating direct
  Macdonald Cartan summation (`SphericalCartan.splitCartanIntegral`), matrix Cartan summation
  (`WhittakerUnfold.cartanMatrixIntegralGL2`), Whittaker–Plancherel unfolding, and
  `SatakeEuler.ichinoIkedaSplitRatio`.
* `inert_anisotropic_rankOne_unification` & `inert_quasiSplit_rankTwo_unification`: Exact
  agreement of inert $\mathrm{U}(1) \hookrightarrow \mathrm{U}(1, 1)$ and
  $\mathrm{U}(1, 1) \hookrightarrow \mathrm{U}(2, 1)$ Macdonald Cartan integrals with
  `SatakeEuler.ichinoIkedaInertRatio`.
* `UnramifiedSatakePair`: Unified split/inert local unramified period package with compact
  calibration, tempered strict positivity, concrete rational witnesses, and sharpness theorems.

## References

* A. Ichino and T. Ikeda, *On the periods of automorphic forms on special orthogonal groups and
  the Gross–Prasad conjecture*, Geom. Funct. Anal. **19** (2010), 1378–1425.
* R. N. Harris, *The refined Gross–Prasad conjecture for unitary groups*, Int. Math. Res. Not.
  **2014** (2014), 303–389.
* I. G. Macdonald, *Spherical Functions on a Group of $p$-adic Type*, Ramanujan Institute, 1971.
-/

@[expose] public section

open scoped BigOperators
open Complex Filter Topology

namespace UnitaryShimura.MacdonaldBesselIntegral

open scoped CauchySchur CauchySchur.DominantWeight SphericalCartan SatakeEuler WhittakerUnfold

/-! ### 1. Dominant-Weight to Nonnegative-Coweight Bridge & Canonical Schur Lift -/

/-- Natural embedding of a `CauchySchur.DominantWeight m` into the nonnegative dominant Iwasawa
coweight cone `WhittakerUnfold.nonnegDominantCone m`. -/
def dominantWeightToNonnegCone (m : ℕ) (μ : CauchySchur.DominantWeight m) :
    WhittakerUnfold.nonnegDominantCone m :=
  ⟨fun i ↦ (μ i : ℤ),
    ⟨fun {_ _} hij ↦ Int.ofNat_le.mpr (μ.antitone hij),
      fun _ ↦ Int.natCast_nonneg _⟩⟩

/-- Inverse projection from `WhittakerUnfold.nonnegDominantCone m` to
`CauchySchur.DominantWeight m` via `Int.toNat`. -/
def nonnegConeToDominantWeight (m : ℕ) (lam : WhittakerUnfold.nonnegDominantCone m) :
    CauchySchur.DominantWeight m where
  toFun i := (lam.1 i).toNat
  antitone' _ _ hij := Int.toNat_le_toNat (lam.2.1 hij)

/-- Bijection between `CauchySchur.DominantWeight m` and `WhittakerUnfold.nonnegDominantCone m`. -/
def dominantWeightEquivNonnegCone (m : ℕ) :
    CauchySchur.DominantWeight m ≃ WhittakerUnfold.nonnegDominantCone m where
  toFun := dominantWeightToNonnegCone m
  invFun := nonnegConeToDominantWeight m
  left_inv μ := by
    ext i
    simp [dominantWeightToNonnegCone, nonnegConeToDominantWeight]
  right_inv lam := by
    apply Subtype.ext
    funext i
    exact Int.toNat_of_nonneg (lam.2.2 i)

@[scoped simp]
theorem coe_dominantWeightEquivNonnegCone_apply {m : ℕ}
    (μ : CauchySchur.DominantWeight m) (i : Fin m) :
    ((dominantWeightEquivNonnegCone m μ).1 i) = (μ i : ℤ) :=
  rfl

@[scoped simp]
theorem dominantWeightEquivNonnegCone_symm_apply {m : ℕ}
    (lam : WhittakerUnfold.nonnegDominantCone m) (i : Fin m) :
    ((dominantWeightEquivNonnegCone m).symm lam) i = (lam.1 i).toNat :=
  rfl

/-- Total coweight degree of `dominantWeightEquivNonnegCone m μ` equals `(μ.weight : ℤ)`. -/
theorem coweightDegree_dominantWeightEquivNonnegCone {m : ℕ}
    (μ : CauchySchur.DominantWeight m) :
    WhittakerUnfold.coweightDegree (dominantWeightEquivNonnegCone m μ).1 = (μ.weight : ℤ) := by
  simp [WhittakerUnfold.coweightDegree_def, CauchySchur.DominantWeight.weight_def]

/-- Mirabolic extension commutes with `dominantWeightEquivNonnegCone` and `padZero`. -/
theorem mirabolicExtend_dominantWeightEquivNonnegCone {n : ℕ}
    (μ : CauchySchur.DominantWeight n) :
    WhittakerUnfold.mirabolicExtend (dominantWeightEquivNonnegCone n μ).1 =
      (dominantWeightEquivNonnegCone (n + 1) μ.padZero).1 := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp

/-- Total partition-to-complex adapter evaluating `CauchySchur.schurPoly` on antitone tuples and
returning `0` otherwise. -/
noncomputable def schurPolyNatTuple {m : ℕ} (ν : Fin m → ℕ) (α : Fin m → ℂ) : ℂ :=
  if h : Antitone ν then CauchySchur.schurPoly ⟨ν, h⟩ α else 0

@[simp]
theorem schurPolyNatTuple_of_dominantWeight {m : ℕ}
    (μ : CauchySchur.DominantWeight m) (α : Fin m → ℂ) :
    schurPolyNatTuple μ α = CauchySchur.schurPoly μ α := by
  simp [schurPolyNatTuple, μ.antitone]

/-- Canonical central-character-equivariant extension of Gelfand–Tsetlin Schur polynomials from
partitions to all integer Iwasawa coweights $\lambda \in \mathbb{Z}^{m + 1}$. -/
noncomputable def canonicalSchurCoweight {m : ℕ}
    (lam : Fin (m + 1) → ℤ) (α : Fin (m + 1) → ℂ) : ℂ :=
  WhittakerUnfold.coweightSchurLift schurPolyNatTuple lam α

/-- At the zero coweight $0 \in \mathbb{Z}^{m + 1}$, `canonicalSchurCoweight 0 α = 1`. -/
@[simp]
theorem canonicalSchurCoweight_zero {m : ℕ} (α : Fin (m + 1) → ℂ) :
    canonicalSchurCoweight 0 α = 1 := by
  rw [canonicalSchurCoweight, WhittakerUnfold.coweightSchurLift_def]
  have hzero : (fun _ : Fin (m + 1) ↦ (0 : ℕ)) = ((0 : CauchySchur.DominantWeight (m + 1)) :
      Fin (m + 1) → ℕ) := rfl
  simp [hzero]

/-- Central-shift equivariance of `canonicalSchurCoweight` on all of $\mathbb{Z}^{m + 1}$. -/
theorem canonicalSchurCoweight_centralShift {m : ℕ}
    {α : Fin (m + 1) → ℂ} (hα : ∀ i : Fin (m + 1), α i ≠ 0)
    (c : ℤ) (lam : Fin (m + 1) → ℤ) :
    canonicalSchurCoweight (WhittakerUnfold.centralShift c lam) α =
      (∏ i : Fin (m + 1), α i) ^ c * canonicalSchurCoweight lam α :=
  WhittakerUnfold.coweightSchurLift_centralShift schurPolyNatTuple hα c lam

/-- On any nonnegative dominant coweight $\lambda \in \Lambda_{m + 1, \ge 0}^+$,
`canonicalSchurCoweight` agrees identically with `CauchySchur.schurPoly`. -/
theorem canonicalSchurCoweight_eq_schurPoly_of_nonnegDominant {m : ℕ}
    (lam : WhittakerUnfold.nonnegDominantCone (m + 1)) (α : Fin (m + 1) → ℂ) :
    canonicalSchurCoweight lam.1 α =
      CauchySchur.schurPoly ((dominantWeightEquivNonnegCone (m + 1)).symm lam) α := by
  rw [canonicalSchurCoweight, WhittakerUnfold.coweightSchurLift_def]
  have hlast_nn : 0 ≤ lam.1 (Fin.last m) := lam.2.2 (Fin.last m)
  have hsub_nn (i : Fin (m + 1)) : 0 ≤ lam.1 i - lam.1 (Fin.last m) :=
    sub_nonneg.mpr (lam.2.1 (Fin.le_last i))
  have hant : Antitone (fun i : Fin (m + 1) ↦ (lam.1 i - lam.1 (Fin.last m)).toNat) := by
    intro i j hij
    exact Int.toNat_le_toNat (sub_le_sub_right (lam.2.1 hij) _)
  let μ₀ : CauchySchur.DominantWeight (m + 1) :=
    ⟨fun i ↦ (lam.1 i - lam.1 (Fin.last m)).toNat, hant⟩
  let c : ℕ := (lam.1 (Fin.last m)).toNat
  have hshift : μ₀.shift c = (dominantWeightEquivNonnegCone (m + 1)).symm lam := by
    ext i
    simp only [CauchySchur.DominantWeight.shift_apply,
      dominantWeightEquivNonnegCone_symm_apply, μ₀, c]
    have h1 : ((lam.1 i - lam.1 (Fin.last m)).toNat : ℤ) = lam.1 i - lam.1 (Fin.last m) :=
      Int.toNat_of_nonneg (hsub_nn i)
    have h2 : ((lam.1 (Fin.last m)).toNat : ℤ) = lam.1 (Fin.last m) :=
      Int.toNat_of_nonneg hlast_nn
    omega
  have hc_cast : (c : ℤ) = lam.1 (Fin.last m) := Int.toNat_of_nonneg hlast_nn
  have htuple : schurPolyNatTuple (fun i ↦ (lam.1 i - lam.1 (Fin.last m)).toNat) α =
      CauchySchur.schurPoly μ₀ α := by
    simp [schurPolyNatTuple, hant, μ₀]
  rw [htuple, ← hshift, CauchySchur.schurPoly_shift, ← hc_cast, zpow_natCast]

/-- On `dominantWeightEquivNonnegCone (m + 1) μ`, `canonicalSchurCoweight` evaluates directly to
`CauchySchur.schurPoly μ α`. -/
@[simp]
theorem canonicalSchurCoweight_dominantWeight {m : ℕ}
    (μ : CauchySchur.DominantWeight (m + 1)) (α : Fin (m + 1) → ℂ) :
    canonicalSchurCoweight (dominantWeightEquivNonnegCone (m + 1) μ).1 α =
      CauchySchur.schurPoly μ α := by
  rw [canonicalSchurCoweight_eq_schurPoly_of_nonnegDominant]
  simp

/-- On mirabolic extensions of nonnegative dominant coweights, `canonicalSchurCoweight` evaluates
to `CauchySchur.schurPoly μ.padZero α`. -/
theorem canonicalSchurCoweight_mirabolicExtend {n : ℕ}
    (μ : CauchySchur.DominantWeight n) (α : Fin (n + 1) → ℂ) :
    canonicalSchurCoweight
        (WhittakerUnfold.mirabolicExtend (dominantWeightEquivNonnegCone n μ).1) α =
      CauchySchur.schurPoly μ.padZero α := by
  rw [mirabolicExtend_dominantWeightEquivNonnegCone]
  exact canonicalSchurCoweight_dominantWeight μ.padZero α

/-- Canonical all-rank Shintani–Casselman–Shalika spherical Whittaker function built directly from
Gelfand–Tsetlin Schur polynomials `canonicalSchurCoweight`. -/
noncomputable def shintaniWhittakerCanonical {m : ℕ}
    (qHalf : ℂ) (α : Fin (m + 1) → ℂ) (lam : Fin (m + 1) → ℤ) : ℂ :=
  WhittakerUnfold.shintaniWhittaker canonicalSchurCoweight qHalf α lam

/-- Unramified normalization $W_\alpha^\circ(0) = 1$ of `shintaniWhittakerCanonical`. -/
@[simp]
theorem shintaniWhittakerCanonical_zero {m : ℕ} (qHalf : ℂ) (α : Fin (m + 1) → ℂ) :
    shintaniWhittakerCanonical qHalf α 0 = 1 :=
  WhittakerUnfold.shintaniWhittaker_zero canonicalSchurCoweight qHalf α
    (canonicalSchurCoweight_zero α)

/-- Central-character equivariance of `shintaniWhittakerCanonical`. -/
theorem shintaniWhittakerCanonical_centralShift {m : ℕ}
    (qHalf : ℂ) {α : Fin (m + 1) → ℂ} (hα : ∀ i : Fin (m + 1), α i ≠ 0)
    (c : ℤ) (lam : Fin (m + 1) → ℤ) :
    shintaniWhittakerCanonical qHalf α (WhittakerUnfold.centralShift c lam) =
      (∏ i : Fin (m + 1), α i) ^ c * shintaniWhittakerCanonical qHalf α lam :=
  WhittakerUnfold.shintaniWhittaker_centralShift canonicalSchurCoweight qHalf α c lam
    (canonicalSchurCoweight_centralShift hα c lam)

/-! ### 2. All-Rank Cauchy–Littlewood & Whittaker–Plancherel Synthesis (`n = r + 1 ≥ 1`) -/

/-- All-rank coweight Rankin–Selberg Cauchy–Littlewood evaluation for `canonicalSchurCoweight`. -/
theorem tsum_canonicalSchurCoweight_rankinSelberg {r : ℕ}
    {qHalf : ℂ} (α : Fin (r + 2) → ℂ) (β : Fin (r + 1) → ℂ)
    (hz : ∀ (i : Fin (r + 2)) (j : Fin (r + 1)), ‖qHalf⁻¹ * α i * β j‖ < 1) :
    (∑' lam : WhittakerUnfold.nonnegDominantCone (r + 1),
        qHalf ^ (-WhittakerUnfold.coweightDegree lam.1) *
          canonicalSchurCoweight (WhittakerUnfold.mirabolicExtend lam.1) α *
          canonicalSchurCoweight lam.1 β) =
      WhittakerUnfold.localRankinSelbergL α β qHalf⁻¹ := by
  rw [← (dominantWeightEquivNonnegCone (r + 1)).tsum_eq]
  have hterm (μ : CauchySchur.DominantWeight (r + 1)) :
      qHalf ^ (-WhittakerUnfold.coweightDegree (dominantWeightEquivNonnegCone (r + 1) μ).1) *
          canonicalSchurCoweight
            (WhittakerUnfold.mirabolicExtend (dominantWeightEquivNonnegCone (r + 1) μ).1) α *
          canonicalSchurCoweight (dominantWeightEquivNonnegCone (r + 1) μ).1 β =
        (qHalf⁻¹) ^ μ.weight * CauchySchur.schurPoly μ.padZero α *
          CauchySchur.schurPoly μ β := by
    rw [coweightDegree_dominantWeightEquivNonnegCone, canonicalSchurCoweight_mirabolicExtend,
      canonicalSchurCoweight_dominantWeight, zpow_neg, ← inv_zpow, zpow_natCast]
  rw [tsum_congr hterm, CauchySchur.tsum_cauchyLittlewood_rankinSelberg α β qHalf⁻¹ hz]
  rfl

/-- All-rank coweight adjoint Cauchy–Littlewood summability and evaluation for
`canonicalSchurCoweight`. -/
theorem summable_and_tsum_canonicalSchurCoweight_adjoint {m : ℕ}
    {qHalf : ℂ} (α : Fin (m + 1) → ℂ)
    (hadj : ∀ i i' : Fin (m + 1), ‖(qHalf ^ 2)⁻¹ * α i * (α i')⁻¹‖ < 1) :
    Summable (fun lam : WhittakerUnfold.nonnegDominantCone (m + 1) ↦
        (qHalf ^ 2) ^ (-WhittakerUnfold.coweightDegree lam.1) *
          canonicalSchurCoweight lam.1 α *
          canonicalSchurCoweight lam.1 (WhittakerUnfold.satakeDual α)) ∧
      (∑' lam : WhittakerUnfold.nonnegDominantCone (m + 1),
          (qHalf ^ 2) ^ (-WhittakerUnfold.coweightDegree lam.1) *
            canonicalSchurCoweight lam.1 α *
            canonicalSchurCoweight lam.1 (WhittakerUnfold.satakeDual α)) =
        WhittakerUnfold.localUnitaryAdjointL α (qHalf ^ 2) := by
  let x : Fin (m + 1) → ℂ := (qHalf ^ 2)⁻¹ • α
  let y : Fin (m + 1) → ℂ := WhittakerUnfold.satakeDual α
  have hxy : ∀ i i' : Fin (m + 1), ‖x i * y i'‖ < 1 := fun i i' ↦ by
    simpa [x, y, WhittakerUnfold.satakeDual_apply, mul_assoc] using hadj i i'
  have hsum_dom : Summable (fun μ : CauchySchur.DominantWeight (m + 1) ↦
      CauchySchur.schurPoly μ x * CauchySchur.schurPoly μ y) :=
    (CauchySchur.summable_norm_schurPoly_mul x y hxy).of_norm
  have hval_dom : (∑' μ : CauchySchur.DominantWeight (m + 1),
      CauchySchur.schurPoly μ x * CauchySchur.schurPoly μ y) =
      WhittakerUnfold.localUnitaryAdjointL α (qHalf ^ 2) := by
    rw [CauchySchur.tsum_schurPoly_mul x y hxy, WhittakerUnfold.localUnitaryAdjointL_def,
      WhittakerUnfold.localRankinSelbergL_def]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun i' _ ↦ ?_
    simp [x, y, mul_assoc]
  let f : WhittakerUnfold.nonnegDominantCone (m + 1) → ℂ := fun lam ↦
    (qHalf ^ 2) ^ (-WhittakerUnfold.coweightDegree lam.1) *
      canonicalSchurCoweight lam.1 α *
      canonicalSchurCoweight lam.1 (WhittakerUnfold.satakeDual α)
  have hcomp : (f ∘ dominantWeightEquivNonnegCone (m + 1)) =
      fun μ : CauchySchur.DominantWeight (m + 1) ↦
        CauchySchur.schurPoly μ x * CauchySchur.schurPoly μ y := by
    funext μ
    simp only [Function.comp_apply, f, x, y, coweightDegree_dominantWeightEquivNonnegCone,
      canonicalSchurCoweight_dominantWeight, CauchySchur.schurPoly_smul,
      zpow_neg, ← inv_zpow, zpow_natCast]
  have hsum_f : Summable f :=
    (dominantWeightEquivNonnegCone (m + 1)).summable_iff.mp (hcomp.symm ▸ hsum_dom)
  refine ⟨hsum_f, ?_⟩
  rw [← (dominantWeightEquivNonnegCone (m + 1)).tsum_eq f]
  exact (tsum_congr (congrFun hcomp)).trans hval_dom

/-- **Arbitrary-Rank ($n = r + 1 \ge 1$) Complex Whittaker–Plancherel Formula**: for any nonzero
Satake parameters $\alpha \in (\mathbb{C}^\times)^{r + 2}$ and
$\beta \in (\mathbb{C}^\times)^{r + 1}$ inside the Rankin–Selberg and adjoint convergence
polydiscs, the Shintani–Whittaker–Plancherel ratio equals
`WhittakerUnfold.ichinoIkedaUnramifiedRatio α β qHalf`. -/
theorem allRank_split_ichinoIkeda_whittaker {r : ℕ}
    {qHalf : ℂ} (hq : qHalf ≠ 0) (hnorm : ‖(qHalf ^ 2)⁻¹‖ < 1)
    {α : Fin (r + 2) → ℂ} (hα : ∀ i : Fin (r + 2), α i ≠ 0)
    {β : Fin (r + 1) → ℂ} (hβ : ∀ j : Fin (r + 1), β j ≠ 0)
    (hrs : ∀ (i : Fin (r + 2)) (j : Fin (r + 1)), ‖qHalf⁻¹ * α i * β j‖ < 1)
    (hrs_dual : ∀ (i : Fin (r + 2)) (j : Fin (r + 1)), ‖qHalf⁻¹ * (α i)⁻¹ * (β j)⁻¹‖ < 1)
    (hadj_pi : ∀ i i' : Fin (r + 2), ‖(qHalf ^ 2)⁻¹ * α i * (α i')⁻¹‖ < 1)
    (hadj_sig : ∀ j j' : Fin (r + 1), ‖(qHalf ^ 2)⁻¹ * β j * (β j')⁻¹‖ < 1) :
    WhittakerUnfold.whittakerPlancherelRatio
        canonicalSchurCoweight canonicalSchurCoweight qHalf α β =
      WhittakerUnfold.ichinoIkedaUnramifiedRatio α β qHalf := by
  have hα_dual : ∀ i : Fin (r + 2), WhittakerUnfold.satakeDual α i ≠ 0 :=
    fun i ↦ inv_ne_zero (hα i)
  have hβ_dual : ∀ j : Fin (r + 1), WhittakerUnfold.satakeDual β j ≠ 0 :=
    fun j ↦ inv_ne_zero (hβ j)
  obtain ⟨hsum_pi, hcl_pi⟩ := summable_and_tsum_canonicalSchurCoweight_adjoint α hadj_pi
  obtain ⟨hsum_sig, hcl_sig⟩ := summable_and_tsum_canonicalSchurCoweight_adjoint β hadj_sig
  exact WhittakerUnfold.whittakerPlancherelRatio_eq_ichinoIkedaRatio_of_cauchyLittlewood
    canonicalSchurCoweight canonicalSchurCoweight hq hnorm hα hβ
    (fun c lam ↦ canonicalSchurCoweight_centralShift hα c lam)
    (fun c lam ↦ canonicalSchurCoweight_centralShift hα_dual c lam)
    (fun c mu ↦ canonicalSchurCoweight_centralShift hβ c mu)
    (fun c mu ↦ canonicalSchurCoweight_centralShift hβ_dual c mu)
    (tsum_canonicalSchurCoweight_rankinSelberg α β hrs)
    (tsum_canonicalSchurCoweight_rankinSelberg
      (WhittakerUnfold.satakeDual α) (WhittakerUnfold.satakeDual β) hrs_dual)
    hsum_pi hcl_pi hsum_sig hcl_sig

/-! ### 3. Euler-Ratio Dictionary & Three-Way Split / Inert Cartan Unification -/

/-- Exact identity between `WhittakerUnfold.localUnitaryAdjointL` and
`SatakeEuler.splitAdjointFactor`. -/
theorem whittakerLocalAdjoint_eq_satakeSplitAdjoint {m : ℕ}
    (α : Fin m → ℂ) (q : ℝ) :
    WhittakerUnfold.localUnitaryAdjointL α (q : ℂ) =
      SatakeEuler.splitAdjointFactor ((q : ℂ)⁻¹) α := by
  simp only [WhittakerUnfold.localUnitaryAdjointL_def, WhittakerUnfold.localRankinSelbergL_def,
    WhittakerUnfold.satakeDual_apply, SatakeEuler.splitAdjointFactor_def,
    SatakeEuler.singleEulerFactor_eq_inv]

/-- Exact identity between `WhittakerUnfold.splitUnitaryVolumeFactor` and
`SatakeEuler.grossMotiveDelta` at a split place ($\eta = 1$). -/
theorem whittakerVolume_eq_satakeGrossDelta (m : ℕ) (q : ℝ) :
    WhittakerUnfold.splitUnitaryVolumeFactor m (q : ℂ) =
      SatakeEuler.grossMotiveDelta m q 1 := by
  rw [SatakeEuler.grossMotiveDelta_split, WhittakerUnfold.splitUnitaryVolumeFactor_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [inv_pow]

/-- Exact identity between `WhittakerUnfold.localBaseChangeRankinSelbergL` and
`SatakeEuler.splitRankinSelbergFactor`. -/
theorem whittakerBaseChangeL_eq_satakeSplitRS {n : ℕ}
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) (X : ℂ) :
    WhittakerUnfold.localBaseChangeRankinSelbergL α β X⁻¹ =
      SatakeEuler.splitRankinSelbergFactor X α β := by
  simp only [WhittakerUnfold.localBaseChangeRankinSelbergL_def,
    WhittakerUnfold.localRankinSelbergL_def, WhittakerUnfold.satakeDual_apply,
    SatakeEuler.splitRankinSelbergFactor_def, SatakeEuler.singleEulerFactor_eq_inv, inv_inv]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

/-- **All-Rank Split Euler-Ratio Dictionary**: for every $n \ge 0$ and $q \ge 0$,
`WhittakerUnfold.ichinoIkedaUnramifiedRatio α β (Real.sqrt q : ℂ)` coincides identically with
`SatakeEuler.ichinoIkedaSplitRatio q α β`. -/
theorem whittakerUnramifiedRatio_eq_satakeSplitRatio {n : ℕ}
    {q : ℝ} (hq : 0 ≤ q) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) :
    WhittakerUnfold.ichinoIkedaUnramifiedRatio α β (Real.sqrt q : ℂ) =
      SatakeEuler.ichinoIkedaSplitRatio q α β := by
  have hsq : ((Real.sqrt q : ℂ) ^ 2) = (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt hq
  rw [WhittakerUnfold.ichinoIkedaUnramifiedRatio_def, SatakeEuler.ichinoIkedaSplitRatio_def,
    hsq, whittakerVolume_eq_satakeGrossDelta, whittakerLocalAdjoint_eq_satakeSplitAdjoint,
    whittakerLocalAdjoint_eq_satakeSplitAdjoint]
  have hbc : WhittakerUnfold.localBaseChangeRankinSelbergL α β (Real.sqrt q : ℂ) =
      SatakeEuler.splitRankinSelbergFactor ((Real.sqrt q : ℂ)⁻¹) α β := by
    simpa only [inv_inv] using
      whittakerBaseChangeL_eq_satakeSplitRS α β ((Real.sqrt q : ℂ)⁻¹)
  rw [hbc]

/-- **Arbitrary-Rank ($n = r + 1 \ge 1$) Split Unramified Ichino–Ikeda–Harris Theorem**: for
$q > 1$ and nonzero Satake parameters inside the Rankin–Selberg and adjoint convergence polydiscs,
the Shintani–Whittaker–Plancherel ratio equals `SatakeEuler.ichinoIkedaSplitRatio q α β`. -/
theorem allRank_split_ichinoIkeda_unfolding {r : ℕ}
    {q : ℝ} (hq : 1 < q)
    {α : Fin (r + 2) → ℂ} (hα : SatakeEuler.IsNonvanishingSatake α)
    {β : Fin (r + 1) → ℂ} (hβ : SatakeEuler.IsNonvanishingSatake β)
    (hrs : ∀ (i : Fin (r + 2)) (j : Fin (r + 1)), ‖(Real.sqrt q : ℂ)⁻¹ * α i * β j‖ < 1)
    (hrs_dual : ∀ (i : Fin (r + 2)) (j : Fin (r + 1)),
      ‖(Real.sqrt q : ℂ)⁻¹ * (α i)⁻¹ * (β j)⁻¹‖ < 1)
    (hadj_pi : ∀ i i' : Fin (r + 2), ‖(q : ℂ)⁻¹ * α i * (α i')⁻¹‖ < 1)
    (hadj_sig : ∀ j j' : Fin (r + 1), ‖(q : ℂ)⁻¹ * β j * (β j')⁻¹‖ < 1) :
    WhittakerUnfold.whittakerPlancherelRatio
        canonicalSchurCoweight canonicalSchurCoweight (Real.sqrt q : ℂ) α β =
      SatakeEuler.ichinoIkedaSplitRatio q α β := by
  have hq0 : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_ne : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have hsq2 : ((Real.sqrt q : ℂ) ^ 2) = (q : ℂ) := by exact_mod_cast Real.sq_sqrt hq0.le
  have hnorm : ‖(((Real.sqrt q : ℂ) ^ 2))⁻¹‖ < 1 := by
    rw [hsq2, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact inv_lt_one_of_one_lt₀ hq
  rw [allRank_split_ichinoIkeda_whittaker hsq_ne hnorm hα hβ hrs hrs_dual
    (by simpa only [hsq2] using hadj_pi) (by simpa only [hsq2] using hadj_sig)]
  exact whittakerUnramifiedRatio_eq_satakeSplitRatio hq0.le α β

/-- **Tempered Arbitrary-Rank ($n = r + 1 \ge 1$) Split Unramified Ichino–Ikeda–Harris Theorem**:
for every $q > 1$ and every pair of tempered Satake parameters $\alpha \in (S^1)^{r + 2}$,
$\beta \in (S^1)^{r + 1}$, the Whittaker–Plancherel ratio converges unconditionally to
`SatakeEuler.ichinoIkedaSplitRatio q α β`, which is real and strictly positive. -/
theorem tempered_allRank_split_ichinoIkeda_unfolding {r : ℕ}
    {q : ℝ} (hq : 1 < q)
    {α : Fin (r + 2) → ℂ} (hα : SatakeEuler.IsTemperedSatake α)
    {β : Fin (r + 1) → ℂ} (hβ : SatakeEuler.IsTemperedSatake β) :
    WhittakerUnfold.whittakerPlancherelRatio
        canonicalSchurCoweight canonicalSchurCoweight (Real.sqrt q : ℂ) α β =
      SatakeEuler.ichinoIkedaSplitRatio q α β ∧
      (SatakeEuler.ichinoIkedaSplitRatio q α β).im = 0 ∧
      0 < (SatakeEuler.ichinoIkedaSplitRatio q α β).re := by
  have hq0 : 0 < q := by linarith
  have hsq1 : 1 < Real.sqrt q := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hsq_inv_lt : ‖(Real.sqrt q : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg q)]
    exact inv_lt_one_of_one_lt₀ hsq1
  have hq_inv_lt : ‖(q : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact inv_lt_one_of_one_lt₀ hq
  have hrs (i : Fin (r + 2)) (j : Fin (r + 1)) : ‖(Real.sqrt q : ℂ)⁻¹ * α i * β j‖ < 1 := by
    rw [norm_mul, norm_mul, hα i, hβ j, mul_one, mul_one]
    exact hsq_inv_lt
  have hrs_dual (i : Fin (r + 2)) (j : Fin (r + 1)) :
      ‖(Real.sqrt q : ℂ)⁻¹ * (α i)⁻¹ * (β j)⁻¹‖ < 1 := by
    have ha : ‖(α i)⁻¹‖ = 1 := by rw [norm_inv, hα i, inv_one]
    have hb : ‖(β j)⁻¹‖ = 1 := by rw [norm_inv, hβ j, inv_one]
    rw [norm_mul, norm_mul, ha, hb, mul_one, mul_one]
    exact hsq_inv_lt
  have hadj_pi (i i' : Fin (r + 2)) : ‖(q : ℂ)⁻¹ * α i * (α i')⁻¹‖ < 1 := by
    have ha : ‖(α i')⁻¹‖ = 1 := by rw [norm_inv, hα i', inv_one]
    rw [norm_mul, norm_mul, hα i, ha, mul_one, mul_one]
    exact hq_inv_lt
  have hadj_sig (j j' : Fin (r + 1)) : ‖(q : ℂ)⁻¹ * β j * (β j')⁻¹‖ < 1 := by
    have hb : ‖(β j')⁻¹‖ = 1 := by rw [norm_inv, hβ j', inv_one]
    rw [norm_mul, norm_mul, hβ j, hb, mul_one, mul_one]
    exact hq_inv_lt
  refine ⟨allRank_split_ichinoIkeda_unfolding hq hα.isNonvanishing hβ.isNonvanishing
    hrs hrs_dual hadj_pi hadj_sig, SatakeEuler.ichinoIkedaSplitRatio_real_pos hq hα hβ⟩

/-- **Rank-One Split Cartan-to-Satake Ratio Dictionary**: for nonzero $\alpha_0, \alpha_1, \beta_0$,
`SphericalCartan.ichinoIkedaRatioU2U1Split` agrees identically with
`SatakeEuler.ichinoIkedaSplitRatio`. -/
theorem cartanSplitRatio_eq_satakeSplitRatio (q : ℝ)
    {α : Fin 2 → ℂ} (hα₀ : α 0 ≠ 0) (hα₁ : α 1 ≠ 0)
    {β : Fin 1 → ℂ} (hβ₀ : β 0 ≠ 0) :
    SphericalCartan.ichinoIkedaRatioU2U1Split q (α 0) (α 1) (β 0) =
      SatakeEuler.ichinoIkedaSplitRatio q α β := by
  rw [SphericalCartan.ichinoIkedaRatioU2U1Split_def, SatakeEuler.ichinoIkedaSplitRatio_def]
  have hdelta : SphericalCartan.grossFactorU2Split q = SatakeEuler.grossMotiveDelta 2 q 1 := by
    rw [SatakeEuler.grossMotiveDelta_two]
    simp only [SphericalCartan.grossFactorU2Split_def, Int.cast_one, one_mul, one_pow, inv_pow]
  have hbc : SphericalCartan.localBaseChangeHalfU2U1Split q (α 0) (α 1) (β 0) =
      SatakeEuler.splitRankinSelbergFactor ((Real.sqrt q : ℂ)⁻¹) α β := by
    simp only [SphericalCartan.localBaseChangeHalfU2U1Split_def,
      SatakeEuler.splitRankinSelbergFactor_def, SatakeEuler.singleEulerFactor_eq_inv,
      Fin.prod_univ_two, Fin.prod_univ_one, Fin.isValue]
    ring
  have had1 : SphericalCartan.localAdjointLU1Split q =
      SatakeEuler.splitAdjointFactor ((q : ℂ)⁻¹) β := by
    simp only [SphericalCartan.localAdjointLU1Split_def, SatakeEuler.splitAdjointFactor_def,
      SatakeEuler.singleEulerFactor_eq_inv, Fin.prod_univ_one, Fin.isValue,
      mul_inv_cancel_right₀ hβ₀]
  have had2 : SphericalCartan.localAdjointLU2Split q (α 0) (α 1) =
      SatakeEuler.splitAdjointFactor ((q : ℂ)⁻¹) α := by
    rw [SphericalCartan.localAdjointLU2Split_def, ← inv_pow]
    simp only [SatakeEuler.splitAdjointFactor_def, SatakeEuler.singleEulerFactor_eq_inv,
      Fin.prod_univ_two, Fin.isValue, mul_inv_cancel_right₀ hα₀, mul_inv_cancel_right₀ hα₁]
    ring
  rw [hdelta, hbc, had1, had2]

/-- **Three-Way Rank-One ($\mathrm{U}(1) \hookrightarrow \mathrm{U}(2)$) Split Unification**:
for $q > 1$ and tempered Satake parameters $\alpha \in (S^1)^2$, $\beta \in (S^1)^1$, direct
Macdonald zonal spherical Cartan summation, $\mathrm{GL}_2$ matrix Cartan summation, and
Shintani–Whittaker–Plancherel unfolding all agree with `SatakeEuler.ichinoIkedaSplitRatio q α β`
and take a strictly positive real value. -/
theorem rankOne_three_way_ichinoIkeda_unification
    {q : ℝ} (hq : 1 < q)
    {α : Fin 2 → ℂ} (hα : SatakeEuler.IsTemperedSatake α)
    {β : Fin 1 → ℂ} (hβ : SatakeEuler.IsTemperedSatake β) :
    SphericalCartan.splitCartanIntegral q (α 0) (α 1) (β 0) =
      SatakeEuler.ichinoIkedaSplitRatio q α β ∧
    WhittakerUnfold.cartanMatrixIntegralGL2 α (β 0) (Real.sqrt q : ℂ) =
      SatakeEuler.ichinoIkedaSplitRatio q α β ∧
    WhittakerUnfold.whittakerPlancherelRatio
        canonicalSchurCoweight canonicalSchurCoweight (Real.sqrt q : ℂ) α β =
      SatakeEuler.ichinoIkedaSplitRatio q α β ∧
    (SatakeEuler.ichinoIkedaSplitRatio q α β).im = 0 ∧
    0 < (SatakeEuler.ichinoIkedaSplitRatio q α β).re := by
  have hq0 : 0 < q := by linarith
  have hsq1 : 1 < Real.sqrt q := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hsq_ne : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq0).ne'
  have hsq2 : ((Real.sqrt q : ℂ) ^ 2) = (q : ℂ) := by exact_mod_cast Real.sq_sqrt hq0.le
  have h1 : ‖α 0 * β 0‖ < Real.sqrt q := by
    rw [norm_mul, hα 0, hβ 0, mul_one]
    exact hsq1
  have h2 : ‖α 1 * β 0‖ < Real.sqrt q := by
    rw [norm_mul, hα 1, hβ 0, mul_one]
    exact hsq1
  have h3 : ‖(α 0)⁻¹ * (β 0)⁻¹‖ < Real.sqrt q := by
    rw [norm_mul, norm_inv, norm_inv, hα 0, hβ 0, inv_one, mul_one]
    exact hsq1
  have h4 : ‖(α 1)⁻¹ * (β 0)⁻¹‖ < Real.sqrt q := by
    rw [norm_mul, norm_inv, norm_inv, hα 1, hβ 0, inv_one, mul_one]
    exact hsq1
  have hcart1 : SphericalCartan.splitCartanIntegral q (α 0) (α 1) (β 0) =
      SatakeEuler.ichinoIkedaSplitRatio q α β := by
    rw [SphericalCartan.splitCartanIntegral_eq_ichinoIkedaRatio hq
      (hα.ne_zero 0) (hα.ne_zero 1) (hβ.ne_zero 0) h1 h2 h3 h4]
    exact cartanSplitRatio_eq_satakeSplitRatio q (hα.ne_zero 0) (hα.ne_zero 1) (hβ.ne_zero 0)
  have h1q_add : 1 + (((Real.sqrt q : ℂ) ^ 2))⁻¹ ≠ 0 := by
    rw [hsq2]
    have hp : 0 < 1 + q⁻¹ := by positivity
    exact_mod_cast hp.ne'
  have h1q_sub : 1 - (((Real.sqrt q : ℂ) ^ 2))⁻¹ ≠ 0 := by
    rw [hsq2]
    have hi : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    have hp : 0 < 1 - q⁻¹ := by linarith
    exact_mod_cast hp.ne'
  have hsq_inv_lt : ‖(Real.sqrt q : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg q)]
    exact inv_lt_one_of_one_lt₀ hsq1
  have hq_inv_lt : ‖(q : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact inv_lt_one_of_one_lt₀ hq
  have had_ne (i i' : Fin 2) :
      1 - (((Real.sqrt q : ℂ) ^ 2))⁻¹ * α i * (α i')⁻¹ ≠ 0 := by
    intro h0
    have ha : ‖(α i')⁻¹‖ = 1 := by rw [norm_inv, hα i', inv_one]
    have hn : ‖(((Real.sqrt q : ℂ) ^ 2))⁻¹ * α i * (α i')⁻¹‖ < 1 := by
      rw [hsq2, norm_mul, norm_mul, hα i, ha, mul_one, mul_one]
      exact hq_inv_lt
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hn
    exact lt_irrefl 1 hn
  have hpos_i (i : Fin 2) : ‖(Real.sqrt q : ℂ)⁻¹ * α i * β 0‖ < 1 := by
    rw [norm_mul, norm_mul, hα i, hβ 0, mul_one, mul_one]
    exact hsq_inv_lt
  have hneg_i (i : Fin 2) : ‖(Real.sqrt q : ℂ)⁻¹ * (α i)⁻¹ * (β 0)⁻¹‖ < 1 := by
    have ha : ‖(α i)⁻¹‖ = 1 := by rw [norm_inv, hα i, inv_one]
    have hb : ‖(β 0)⁻¹‖ = 1 := by rw [norm_inv, hβ 0, inv_one]
    rw [norm_mul, norm_mul, ha, hb, mul_one, mul_one]
    exact hsq_inv_lt
  have hbeta_eq : (![β 0] : Fin 1 → ℂ) = β := by
    ext j
    fin_cases j
    rfl
  have hcart2 : WhittakerUnfold.cartanMatrixIntegralGL2 α (β 0) (Real.sqrt q : ℂ) =
      SatakeEuler.ichinoIkedaSplitRatio q α β := by
    rw [WhittakerUnfold.cartanMatrixIntegralGL2_eq_ichinoIkedaRatio hsq_ne h1q_add h1q_sub
      (hα.ne_zero 0) (hα.ne_zero 1) (hβ.ne_zero 0)
      (hpos_i 0) (hpos_i 1) (hneg_i 0) (hneg_i 1) (had_ne 0 1) (had_ne 1 0),
      hbeta_eq, whittakerUnramifiedRatio_eq_satakeSplitRatio hq0.le α β]
  obtain ⟨hwhit, him, hre⟩ := tempered_allRank_split_ichinoIkeda_unfolding hq hα hβ
  exact ⟨hcart1, hcart2, hwhit, him, hre⟩

/-- **Inert Anisotropic Rank-One ($\mathrm{U}(1) \hookrightarrow \mathrm{U}(1, 1)$) Unification**:
for $q > 1$ and tempered parameter $\gamma \in S^1$, `SphericalCartan.ichinoIkedaRatioU11U1Inert`,
`SatakeEuler.ichinoIkedaInertRatio q ![γ, γ⁻¹] ![1]`, and the compact open cell integral
`SphericalCartan.compactOpenSubgroupCell 1 1 1` are all identically equal to $1$. -/
theorem inert_anisotropic_rankOne_unification
    {q : ℝ} (hq : 1 < q) {γ : ℂ} (hγ : ‖γ‖ = 1) :
    SphericalCartan.ichinoIkedaRatioU11U1Inert q γ =
      SatakeEuler.ichinoIkedaInertRatio q ![γ, γ⁻¹] ![1] ∧
    SatakeEuler.ichinoIkedaInertRatio q ![γ, γ⁻¹] ![1] = 1 ∧
    SphericalCartan.ichinoIkedaRatioU11U1Inert q γ =
      SphericalCartan.compactOpenSubgroupCell 1 1 1 := by
  have hq0 : 0 < q := by linarith
  have hq_inv : ‖(q : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact inv_lt_one_of_one_lt₀ hq
  have hγ1 : 1 - (q : ℂ)⁻¹ * γ ≠ 0 := by
    intro h0
    have hn : ‖(q : ℂ)⁻¹ * γ‖ < 1 := by
      rw [norm_mul, hγ, mul_one]
      exact hq_inv
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hn
    exact lt_irrefl 1 hn
  have hγ2 : 1 - (q : ℂ)⁻¹ * γ⁻¹ ≠ 0 := by
    intro h0
    have hγi : ‖γ⁻¹‖ = 1 := by rw [norm_inv, hγ, inv_one]
    have hn : ‖(q : ℂ)⁻¹ * γ⁻¹‖ < 1 := by
      rw [norm_mul, hγi, mul_one]
      exact hq_inv
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hn
    exact lt_irrefl 1 hn
  obtain ⟨hc1, hc_cell⟩ := SphericalCartan.ichinoIkedaRatioU11U1Inert_eq_one hq hγ1 hγ2
  have hs1 : SatakeEuler.ichinoIkedaInertRatio q ![γ, γ⁻¹] ![1] = 1 :=
    SatakeEuler.ichinoIkedaInertRatio_rankOne_tempered_eq_one hq hγ
  exact ⟨hc1.trans hs1.symm, hs1, hc_cell⟩

/-- **Inert Quasi-Split Rank-Two ($\mathrm{U}(1, 1) \hookrightarrow \mathrm{U}(2, 1)$) Cartan
Unification**: for $q > 1$ and tempered $\alpha, \beta \in S^1$, the relative-$BC_1$ Macdonald
Cartan integral converges unconditionally to `SatakeEuler.ichinoIkedaInertRatio` for
$(\alpha, 1, \alpha^{-1})$ and $(\beta, \beta^{-1})$, which is real and strictly positive. -/
theorem inert_quasiSplit_rankTwo_unification
    {q : ℝ} (hq : 1 < q) {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    SphericalCartan.inertBC1CartanIntegral q α β =
      SatakeEuler.ichinoIkedaInertRatio q ![α, 1, α⁻¹] ![β, β⁻¹] ∧
    (SatakeEuler.ichinoIkedaInertRatio q ![α, 1, α⁻¹] ![β, β⁻¹]).im = 0 ∧
    0 < (SatakeEuler.ichinoIkedaInertRatio q ![α, 1, α⁻¹] ![β, β⁻¹]).re := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have h1 : ‖α * β‖ < q := by
    rw [norm_mul, hα, hβ, mul_one]
    exact hq
  have h2 : ‖α * β⁻¹‖ < q := by
    rw [norm_mul, norm_inv, hα, hβ, inv_one, mul_one]
    exact hq
  have h3 : ‖α⁻¹ * β‖ < q := by
    rw [norm_mul, norm_inv, hα, hβ, inv_one, one_mul]
    exact hq
  have h4 : ‖α⁻¹ * β⁻¹‖ < q := by
    rw [norm_mul, norm_inv, norm_inv, hα, hβ, inv_one, mul_one]
    exact hq
  have hcart := SphericalCartan.inertBC1CartanIntegral_eq_ichinoIkedaRatio
    hq hα0 hβ0 h1 h2 h3 h4
  have hgross : SphericalCartan.grossFactorU3Inert q =
      SatakeEuler.grossMotiveDelta 3 q (-1) := by
    rw [SatakeEuler.grossMotiveDelta_succ, SatakeEuler.grossMotiveDelta_inert_two]
    simp only [SphericalCartan.grossFactorU3Inert_def, SatakeEuler.singleEulerFactor_eq_inv,
      Int.cast_neg, Int.cast_one, inv_pow]
    ring
  have hv2 : (![α, 1, α⁻¹] : Fin 3 → ℂ) 2 = α⁻¹ := rfl
  have hrs : SphericalCartan.localBaseChangeHalfU21U11Inert q α β =
      SatakeEuler.inertRankinSelbergFactor ((q : ℂ)⁻¹) ![α, 1, α⁻¹] ![β, β⁻¹] := by
    simp only [SphericalCartan.localBaseChangeHalfU21U11Inert_def,
      SatakeEuler.inertRankinSelbergFactor_def, SatakeEuler.singleEulerFactor_eq_inv,
      Fin.prod_univ_three, Fin.prod_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, hv2]
    ring
  have hasai2 : SphericalCartan.localAdjointLU11Inert q β =
      SatakeEuler.inertAsaiFactor ((q : ℂ)⁻¹) ((-1 : ℤ) ^ 2) ![β, β⁻¹] := by
    rw [SatakeEuler.inertAsaiFactor_rankTwo]
    simp only [SphericalCartan.localAdjointLU11Inert_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, mul_inv_cancel_right₀ hβ0]
    norm_num
    ring
  have hasai3 : SphericalCartan.localAdjointLU21Inert q α =
      SatakeEuler.inertAsaiFactor ((q : ℂ)⁻¹) ((-1 : ℤ) ^ 3) ![α, 1, α⁻¹] := by
    have hfilt : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2)) =
        {(0, 1), (0, 2), (1, 2)} := by decide
    rw [SphericalCartan.localAdjointLU21Inert_def, SatakeEuler.inertAsaiFactor_def, hfilt]
    simp only [SatakeEuler.singleEulerFactor_eq_inv, Fin.prod_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, hv2,
      Finset.prod_insert (by decide : ((0 : Fin 3), (1 : Fin 3)) ∉
        ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3))),
      Finset.prod_insert (by decide : ((0 : Fin 3), (2 : Fin 3)) ∉
        ({(1, 2)} : Finset (Fin 3 × Fin 3))),
      Finset.prod_singleton]
    rw [mul_assoc (((q : ℂ)⁻¹) ^ 2) α α⁻¹, mul_inv_cancel₀ hα0, mul_one]
    norm_num
    ring
  have hdict : SphericalCartan.ichinoIkedaRatioU21U11Inert q α β =
      SatakeEuler.ichinoIkedaInertRatio q ![α, 1, α⁻¹] ![β, β⁻¹] := by
    rw [SphericalCartan.ichinoIkedaRatioU21U11Inert_def, SatakeEuler.ichinoIkedaInertRatio_def,
      hgross, hrs, hasai2, hasai3]
  have hΓ_temp : SatakeEuler.IsTemperedSatake (![α, 1, α⁻¹] : Fin 3 → ℂ) := by
    intro i
    fin_cases i
    · exact hα
    · simp
    · simp [hα]
  have hΓ_sd : SatakeEuler.IsConjugateSelfDualSatake (![α, 1, α⁻¹] : Fin 3 → ℂ) := by
    intro i
    fin_cases i
    · simp [Fin.rev]
    · simp [Fin.rev]
    · simp [Fin.rev]
  have hΛ_temp : SatakeEuler.IsTemperedSatake (![β, β⁻¹] : Fin 2 → ℂ) := by
    intro j
    fin_cases j
    · exact hβ
    · simp [hβ]
  have hΛ_sd : SatakeEuler.IsConjugateSelfDualSatake (![β, β⁻¹] : Fin 2 → ℂ) := by
    intro j
    fin_cases j
    · simp [Fin.rev]
    · simp [Fin.rev]
  exact ⟨hcart.trans hdict,
    SatakeEuler.ichinoIkedaInertRatio_real_pos hq hΓ_temp hΓ_sd hΛ_temp hΛ_sd⟩

/-! ### 4. Unified Unramified Local Period Package (`UnramifiedSatakePair`) & Sharpness -/

/-- Unified unramified local Gan–Gross–Prasad period package at a non-archimedean place $v$ of
quadratic splitting sign $\eta_v \in \{\pm 1\}$ and residue cardinality $q_v$. -/
structure UnramifiedSatakePair (n : ℕ) where
  /-- Quadratic splitting character value $\eta_v = +1$ (split) or $\eta_v = -1$ (inert). -/
  eta : ℤ
  /-- Residue field cardinality $q_v$ of the base field $F_v$. -/
  q : ℝ
  /-- Base-change Satake parameters of $\pi_v$ on $\mathrm{U}(n + 1)(F_v)$. -/
  satakeG : Fin (n + 1) → ℂ
  /-- Base-change Satake parameters of $\sigma_v$ on $\mathrm{U}(n)(F_v)$. -/
  satakeH : Fin n → ℂ

namespace UnramifiedSatakePair

/-- Tempered conjugate-self-dual admissibility predicate for an `UnramifiedSatakePair`:
$q_v > 1$, $\eta_v^2 = 1$, tempered parameters on $S^1$, and conjugate-self-duality when
$\eta_v < 0$. -/
def IsTemperedUnramified {n : ℕ} (D : UnramifiedSatakePair n) : Prop :=
  1 < D.q ∧ D.eta ^ 2 = 1 ∧
    SatakeEuler.IsTemperedSatake D.satakeG ∧
    SatakeEuler.IsTemperedSatake D.satakeH ∧
    (D.eta < 0 → SatakeEuler.IsConjugateSelfDualSatake D.satakeG ∧
      SatakeEuler.IsConjugateSelfDualSatake D.satakeH)

/-- Normalized unramified local Euler ratio $\mathcal{L}_v^\sharp(D)$ dispatching seamlessly
between split ($\eta_v \ge 0$) and inert ($\eta_v < 0$) places. -/
noncomputable def eulerFactorRatio {n : ℕ} (D : UnramifiedSatakePair n) : ℂ :=
  SatakeEuler.ichinoIkedaUnramifiedRatio D.eta D.q D.satakeG D.satakeH

/-- Normalized compact-open subgroup spherical cell integral on $K_{H, v}$ evaluating to $1$. -/
noncomputable def compactCalibration : ℂ :=
  SphericalCartan.compactOpenSubgroupCell 1 1 1

@[simp]
theorem compactCalibration_eq_one :
    compactCalibration = 1 :=
  SphericalCartan.compactOpenSubgroupCell_unit

@[simp]
theorem eulerFactorRatio_split {n : ℕ} (q : ℝ)
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) :
    (UnramifiedSatakePair.mk 1 q α β).eulerFactorRatio =
      SatakeEuler.ichinoIkedaSplitRatio q α β :=
  SatakeEuler.ichinoIkedaUnramifiedRatio_split q α β

@[simp]
theorem eulerFactorRatio_inert {n : ℕ} (q : ℝ)
    (Γ : Fin (n + 1) → ℂ) (Λ : Fin n → ℂ) :
    (UnramifiedSatakePair.mk (-1) q Γ Λ).eulerFactorRatio =
      SatakeEuler.ichinoIkedaInertRatio q Γ Λ :=
  SatakeEuler.ichinoIkedaUnramifiedRatio_inert q Γ Λ

/-- **Tempered Reality and Strict Positivity of $\mathcal{L}_v^\sharp(D)$**: every tempered
unramified local datum (split or inert, in arbitrary rank $n \ge 0$) has real and strictly
positive Euler ratio $\mathcal{L}_v^\sharp(D) > 0$. -/
theorem eulerFactorRatio_real_pos {n : ℕ} {D : UnramifiedSatakePair n}
    (hD : D.IsTemperedUnramified) :
    D.eulerFactorRatio.im = 0 ∧ 0 < D.eulerFactorRatio.re := by
  rcases hD with ⟨hq, _, hG, hH, hsd⟩
  rw [eulerFactorRatio, SatakeEuler.ichinoIkedaUnramifiedRatio_def]
  by_cases hnonneg : 0 ≤ D.eta
  · rw [ite_eq_left hnonneg]
    exact SatakeEuler.ichinoIkedaSplitRatio_real_pos hq hG hH
  · rw [ite_eq_right hnonneg]
    obtain ⟨hG_sd, hH_sd⟩ := hsd (not_le.mp hnonneg)
    exact SatakeEuler.ichinoIkedaInertRatio_real_pos hq hG hG_sd hH hH_sd

/-- Every tempered unramified local datum has nonvanishing Euler ratio
$\mathcal{L}_v^\sharp \ne 0$. -/
theorem eulerFactorRatio_ne_zero {n : ℕ} {D : UnramifiedSatakePair n}
    (hD : D.IsTemperedUnramified) :
    D.eulerFactorRatio ≠ 0 := by
  intro h0
  have hpos := (eulerFactorRatio_real_pos hD).2
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Finite-set partial product of `UnramifiedSatakePair.eulerFactorRatio` over any finite set of
unramified places is real and strictly positive. -/
theorem prod_eulerFactorRatio_real_pos {ι : Type*} {n : ℕ}
    (U : Finset ι) (D : ι → UnramifiedSatakePair n)
    (hD : ∀ v ∈ U, (D v).IsTemperedUnramified) :
    (∏ v ∈ U, (D v).eulerFactorRatio).im = 0 ∧ 0 < (∏ v ∈ U, (D v).eulerFactorRatio).re := by
  classical
  induction U using Finset.induction_on with
  | empty =>
      simp
  | @insert v₀ S hv₀ ih =>
      rw [Finset.prod_insert hv₀]
      have h0 := eulerFactorRatio_real_pos (hD v₀ (Finset.mem_insert_self v₀ S))
      have hS := ih (fun v hv ↦ hD v (Finset.mem_insert_of_mem hv))
      exact SatakeEuler.mul_pos_re_zero_im h0.1 h0.2 hS.1 hS.2

end UnramifiedSatakePair

/-! ### 5. Concrete Split & Inert Witnesses and Hypothesis-Sharpness Suite -/

/-- Concrete split rank-one unramified datum at $q = 4$, $\alpha = (1, 1)$, $\beta = (1)$. -/
def splitRankOnePairQ4 : UnramifiedSatakePair 1 :=
  ⟨1, 4, ![1, 1], ![1]⟩

/-- Concrete split rank-one imaginary tempered datum at $q = 5$, $\alpha = (i, -i)$ and
$\beta = (1)$. -/
noncomputable def splitRankOneImagPairQ5 : UnramifiedSatakePair 1 :=
  ⟨1, 5, ![Complex.I, -Complex.I], ![1]⟩

/-- Concrete inert anisotropic rank-one datum at $q = 5$, $\Gamma = (1, 1)$, $\Lambda = (1)$. -/
def inertRankOnePairQ5 : UnramifiedSatakePair 1 :=
  ⟨-1, 5, ![1, 1], ![1]⟩

/-- Concrete inert quasi-split rank-two datum at $q = 3$, $\Gamma = (1, 1, 1)$ and
$\Lambda = (1, 1)$. -/
def inertRankTwoPairQ3 : UnramifiedSatakePair 2 :=
  ⟨-1, 3, ![1, 1, 1], ![1, 1]⟩

/-- `splitRankOneImagPairQ5` is a concrete tempered unramified split local datum. -/
theorem isTemperedUnramified_splitRankOneImagPairQ5 :
    UnramifiedSatakePair.IsTemperedUnramified splitRankOneImagPairQ5 := by
  have h1_temp : SatakeEuler.IsTemperedSatake (![1] : Fin 1 → ℂ) := by
    intro j
    fin_cases j
    simp
  refine ⟨by norm_num [splitRankOneImagPairQ5], by norm_num [splitRankOneImagPairQ5],
    SatakeEuler.isTemperedSatake_imagPair, h1_temp, ?_⟩
  intro hlt
  norm_num [splitRankOneImagPairQ5] at hlt

/-- `inertRankOnePairQ5` is a concrete tempered unramified inert local datum. -/
theorem isTemperedUnramified_inertRankOnePairQ5 :
    UnramifiedSatakePair.IsTemperedUnramified inertRankOnePairQ5 := by
  have h1_temp : SatakeEuler.IsTemperedSatake (![1] : Fin 1 → ℂ) := by
    intro j
    fin_cases j
    simp
  have h2_temp : SatakeEuler.IsTemperedSatake (![1, 1] : Fin 2 → ℂ) := by
    intro i
    fin_cases i
    · simp
    · simp
  have h1_sd : SatakeEuler.IsConjugateSelfDualSatake (![1] : Fin 1 → ℂ) := by
    intro j
    fin_cases j
    simp [Fin.rev]
  have h2_sd : SatakeEuler.IsConjugateSelfDualSatake (![1, 1] : Fin 2 → ℂ) := by
    intro i
    fin_cases i
    · simp [Fin.rev]
    · simp [Fin.rev]
  exact ⟨by norm_num [inertRankOnePairQ5], by norm_num [inertRankOnePairQ5],
    h2_temp, h1_temp, fun _ ↦ ⟨h2_sd, h1_sd⟩⟩

/-- `splitRankOneImagPairQ5` and `inertRankOnePairQ5` are tempered unramified data with explicit
rational Euler ratios $2/3$ and $1$, while `splitRankOnePairQ4` and `inertRankTwoPairQ3`
evaluate to $27/5$ and $128/21$. -/
theorem concrete_unramified_datum_evaluations :
    UnramifiedSatakePair.IsTemperedUnramified splitRankOneImagPairQ5 ∧
    UnramifiedSatakePair.IsTemperedUnramified inertRankOnePairQ5 ∧
    splitRankOnePairQ4.eulerFactorRatio = (27 / 5 : ℂ) ∧
    splitRankOneImagPairQ5.eulerFactorRatio = (2 / 3 : ℂ) ∧
    inertRankOnePairQ5.eulerFactorRatio = 1 ∧
    inertRankTwoPairQ3.eulerFactorRatio = (128 / 21 : ℂ) :=
  ⟨isTemperedUnramified_splitRankOneImagPairQ5,
    isTemperedUnramified_inertRankOnePairQ5,
    SatakeEuler.ichinoIkedaSplitRatio_witness_one,
    SatakeEuler.ichinoIkedaUnramifiedRatio_split_witness,
    SatakeEuler.ichinoIkedaUnramifiedRatio_inert_witness,
    by simpa [inertRankTwoPairQ3] using SatakeEuler.ichinoIkedaInertRatio_rankTwo_witness⟩

/-- **Sharpness Synthesis for Unramified Local Ichino–Ikeda–Harris Theory**:
1. Dropping temperedness at the untempered boundary $\alpha = (q^{1/2}, q^{-1/2})$, $\beta = (1)$
   produces a pole (`splitRankinSelbergInvPoly = 0`) and breaks strict positivity,
2. Dropping the convergence-strip bound at $q = 4$, $\alpha = (2, 1)$, $\beta = (1)$ causes
   `SphericalCartan.splitCartanSummand` to diverge,
3. Omitting the mirabolic $(1 - q^{-2})^{-1}$ volume factor breaks agreement between the Euler
   ratio and `WhittakerUnfold.cartanMatrixIntegralGL2` at $q = 9$. -/
theorem unramified_ichinoIkeda_sharpness_suite :
    (∀ q : ℝ, 1 < q →
      let α : Fin 2 → ℂ := ![(Real.sqrt q : ℂ), (Real.sqrt q : ℂ)⁻¹]
      let β : Fin 1 → ℂ := ![(1 : ℂ)]
      ¬ SatakeEuler.IsTemperedSatake α ∧
        SatakeEuler.splitRankinSelbergInvPoly ((Real.sqrt q : ℂ)⁻¹) α β = 0 ∧
        ¬ 0 < (SatakeEuler.ichinoIkedaSplitRatio q α β).re) ∧
    ¬ Summable (SphericalCartan.splitCartanSummand 4 2 1 1) ∧
    ((1 - ((3 : ℂ) ^ 2)⁻¹)⁻¹ *
        WhittakerUnfold.localBaseChangeRankinSelbergL (![1, 1] : Fin 2 → ℂ) (![1] : Fin 1 → ℂ) 3 /
        (WhittakerUnfold.localUnitaryAdjointL (![1, 1] : Fin 2 → ℂ) ((3 : ℂ) ^ 2) *
          WhittakerUnfold.localUnitaryAdjointL (![1] : Fin 1 → ℂ) ((3 : ℂ) ^ 2)) ≠
      WhittakerUnfold.cartanMatrixIntegralGL2 (![1, 1] : Fin 2 → ℂ) 1 3) := by
  refine ⟨fun q hq ↦ ?_,
    SphericalCartan.not_summable_splitCartanSummand_four_two_one_one,
    WhittakerUnfold.mirabolicFactor_omission_breaks_cartanUnfolding⟩
  have hp := SatakeEuler.pole_at_untampered_boundary hq
  exact ⟨hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

end UnitaryShimura.MacdonaldBesselIntegral
