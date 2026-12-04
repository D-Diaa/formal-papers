/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.LatticeEulerDegree
public import TauCeti.Analysis.Convex.Body

import PaperLib.NumberTheory.GeometryOfNumbers.BlichfeldtBound
import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
import PaperLib.NumberTheory.GeometryOfNumbers.VanDerCorput
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Small Section Bounds for Adelic Hermitian Lattices

This module develops the discrete small-section counting theory, exact archimedean polydisc
volumes, and geometry-of-numbers lattice-point bounds for adelic Hermitian lattices $\overline{E}
= (V, \Lambda, \{\lVert\cdot\rVert_w\}_{w \mid \infty})$ over a number field $K$, under standard
Lean axioms:

* **Small sections and counting API**: `HermitianLattice.smallSections`,
  `HermitianLattice.finite_smallSections`, `HermitianLattice.smallSectionCount`,
  `HermitianLattice.logSmallSectionCount`, comparison with Arakelov divisor global sections, and
  the lower bound on Gillet–Soulé's `h0Hat`.
* **Polydisc convex body and exact volume**: `polydiscVolumeFactor`,
  `HermitianLattice.unitPolydiscBody`, and `HermitianLattice.volume_unitPolydiscBody`, accounting
  for the $\sqrt{2}$ weighting in `WeightedComplexFiber`.
* **Geometry-of-numbers bounds**: Minkowski's convex-body and Euclidean first theorems, van der
  Corput's antipodal-free lattice-point lower bound, and Blichfeldt's full-rank upper bound.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.polydiscVolumeFactor`: unit polydisc volume factor.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.smallSections`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.smallSectionCount`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.logSmallSectionCount`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.unitPolydiscBody`: small-section sets,
  counts, and convex polydisc bodies.

## Main results

- In `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice`:
  `smallSectionCount_ofArakelovDivisor_one`, `logSmallSectionCount_sub_le_h0Hat`,
  `volume_unitPolydiscBody`, `exists_nonzero_mem_smallSections`,
  `exists_nonzero_mem_lattice_globalNormSq_le`, `arakelovDeg_le_logSmallSectionCount_add`, and
  `smallSectionCount_le_of_span_eq_top`.

## References

* E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), 11--32.
* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
open scoped Pointwise RealInnerProductSpace nonZeroDivisors ENNReal

namespace PaperLib.AlgebraicGeometry.Hermitian

section PolydiscFactor

/-- The unit polydisc volume factor in the $n_w$-weighted ambient archimedean space for a rank-$r$
adelic Hermitian lattice over $K$:
$\left(\frac{\pi^{r/2}}{\Gamma(r/2 + 1)}\right)^{r_1}
\left(\frac{(2\pi)^r}{r!}\right)^{r_2}$. -/
noncomputable def polydiscVolumeFactor (K : Type*) [Field K] [NumberField K] (r : ℕ) : ℝ :=
  (Real.pi ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2 + 1)) ^ nrRealPlaces K *
    ((2 * Real.pi) ^ r / (r.factorial : ℝ)) ^ nrComplexPlaces K

lemma polydiscVolumeFactor_def (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    polydiscVolumeFactor K r =
      (Real.pi ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2 + 1)) ^ nrRealPlaces K *
        ((2 * Real.pi) ^ r / (r.factorial : ℝ)) ^ nrComplexPlaces K := by
  unfold polydiscVolumeFactor; rfl

@[simp]
lemma polydiscVolumeFactor_zero (K : Type*) [Field K] [NumberField K] :
    polydiscVolumeFactor K 0 = 1 := by
  simp [polydiscVolumeFactor]

/-- Strict positivity of the polydisc volume factor `polydiscVolumeFactor K r`. -/
lemma polydiscVolumeFactor_pos (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    0 < polydiscVolumeFactor K r := by
  rw [polydiscVolumeFactor_def]
  have h1 : 0 < Real.pi ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2 + 1) :=
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  have h2 : 0 < (2 * Real.pi) ^ r / (r.factorial : ℝ) :=
    div_pos (pow_pos (by positivity) r) (Nat.cast_pos.mpr (Nat.factorial_pos r))
  exact mul_pos (pow_pos h1 _) (pow_pos h2 _)

end PolydiscFactor

namespace HermitianLattice

section SmallSections

variable {K V W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]

/-- The set of small sections $S(\overline{E}, R) := \{v \in \Lambda \mid \forall w \mid \infty,\,
\lVert v \rVert_w \le R\}$ of an adelic Hermitian lattice $\overline{E}$ at radius $R$. -/
noncomputable def smallSections (E : HermitianLattice K V) (R : ℝ) : Set E.lattice :=
  {v : E.lattice | ∀ w : InfinitePlace K, E.placeNorm w (v : V) ≤ R}

lemma smallSections_def (E : HermitianLattice K V) (R : ℝ) :
    E.smallSections R = {v : E.lattice | ∀ w : InfinitePlace K, E.placeNorm w (v : V) ≤ R} := by
  unfold smallSections; rfl

lemma mem_smallSections (E : HermitianLattice K V) (R : ℝ) (v : E.lattice) :
    v ∈ E.smallSections R ↔ ∀ w : InfinitePlace K, E.placeNorm w (v : V) ≤ R := by
  rw [smallSections_def]; rfl

lemma zero_mem_smallSections (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R) :
    (0 : E.lattice) ∈ E.smallSections R := by
  rw [mem_smallSections]
  intro w
  simpa using hR

lemma neg_mem_smallSections (E : HermitianLattice K V) {R : ℝ} {v : E.lattice}
    (hv : v ∈ E.smallSections R) : -v ∈ E.smallSections R := by
  rw [mem_smallSections] at hv ⊢
  intro w
  simpa using hv w

lemma neg_mem_smallSections_iff (E : HermitianLattice K V) (R : ℝ) (v : E.lattice) :
    -v ∈ E.smallSections R ↔ v ∈ E.smallSections R :=
  ⟨fun h ↦ by simpa using E.neg_mem_smallSections h, E.neg_mem_smallSections⟩

lemma smallSections_mono (E : HermitianLattice K V) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    E.smallSections R₁ ⊆ E.smallSections R₂ := fun _ hv ↦
  (mem_smallSections E R₂ _).mpr fun w ↦ ((mem_smallSections E R₁ _).mp hv w).trans h

lemma smallSections_eq_empty_of_lt_zero (E : HermitianLattice K V) {R : ℝ} (hR : R < 0) :
    E.smallSections R = ∅ := by
  ext v
  simp only [mem_smallSections, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact ⟨w, hR.trans_le (E.placeNorm_nonneg w (v : V))⟩

@[simp]
lemma smallSections_zero_eq_singleton (E : HermitianLattice K V) :
    E.smallSections 0 = {(0 : E.lattice)} := by
  ext v
  simp only [mem_smallSections, Set.mem_singleton_iff]
  constructor
  · intro hv
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have h0 : E.placeNorm w (v : V) = 0 :=
      le_antisymm (hv w) (E.placeNorm_nonneg w (v : V))
    exact Subtype.ext ((E.placeNorm_eq_zero_iff w (v : V)).mp h0)
  · rintro rfl w
    simp

lemma globalNormSq_le_finrank_mul_sq_of_mem_smallSections (E : HermitianLattice K V)
    {R : ℝ} (hR : 0 ≤ R) {v : E.lattice} (hv : v ∈ E.smallSections R) :
    E.globalNormSq (v : V) ≤ (Module.finrank ℚ K : ℝ) * R ^ 2 := by
  rw [mem_smallSections] at hv
  calc E.globalNormSq (v : V)
      = ∑ w : InfinitePlace K, (w.mult : ℝ) * E.placeNorm w (v : V) ^ 2 := E.globalNormSq_def _
    _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * R ^ 2 := by
        refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        nlinarith [E.placeNorm_nonneg w (v : V), hv w]
    _ = (Module.finrank ℚ K : ℝ) * R ^ 2 := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

/-- Finiteness of small sections $S(\overline{E}, R)$ for every adelic Hermitian lattice
$\overline{E}$ and radius $R \in \mathbb{R}$. -/
theorem finite_smallSections (E : HermitianLattice K V) (R : ℝ) :
    (E.smallSections R).Finite := by
  classical
  rcases lt_or_ge R 0 with hR | hR
  · rw [E.smallSections_eq_empty_of_lt_zero hR]
    exact Set.finite_empty
  · have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    let _ : Module.Free ℤ E.realLattice := inferInstance
    let b := Free.chooseBasis ℤ E.realLattice
    let B : ℝ := Real.sqrt (Module.finrank ℚ K) * R
    have hfin : (Metric.closedBall (0 : ambientArchSpace E.metric) B ∩
        (E.realLattice : Set (ambientArchSpace E.metric))).Finite := by
      rw [← b.ofZLatticeBasis_span ℝ E.realLattice]
      exact ZSpan.setFinite_inter (b.ofZLatticeBasis ℝ E.realLattice) Metric.isBounded_closedBall
    refine Set.Finite.of_finite_image (f := fun v : E.lattice ↦
        (E.archEmbedEquivRealLattice v : ambientArchSpace E.metric)) (hfin.subset ?_) ?_
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨?_, (E.archEmbedEquivRealLattice v).2⟩
      dsimp only
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
        archEmbedEquivRealLattice_apply, norm_archEmbed_sq, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      exact E.globalNormSq_le_finrank_mul_sq_of_mem_smallSections hR hv
    · intro a _ b _ hab
      exact E.archEmbedEquivRealLattice.injective (Subtype.ext hab)

/-- The cardinality $\lvert S(\overline{E}, R) \rvert$ of small sections of radius $R$. -/
noncomputable def smallSectionCount (E : HermitianLattice K V) (R : ℝ) : ℕ :=
  Set.ncard (E.smallSections R)

lemma smallSectionCount_def (E : HermitianLattice K V) (R : ℝ) :
    E.smallSectionCount R = Set.ncard (E.smallSections R) := by
  unfold smallSectionCount; rfl

lemma smallSectionCount_eq_card_toFinset (E : HermitianLattice K V) (R : ℝ) :
    E.smallSectionCount R = (E.finite_smallSections R).toFinset.card := by
  rw [smallSectionCount_def, Set.ncard_eq_toFinset_card _ (E.finite_smallSections R)]

lemma smallSectionCount_eq_zero_of_lt_zero (E : HermitianLattice K V) {R : ℝ} (hR : R < 0) :
    E.smallSectionCount R = 0 := by
  rw [smallSectionCount_def, E.smallSections_eq_empty_of_lt_zero hR, Set.ncard_empty]

@[simp]
lemma smallSectionCount_zero (E : HermitianLattice K V) : E.smallSectionCount 0 = 1 := by
  rw [smallSectionCount_def, E.smallSections_zero_eq_singleton, Set.ncard_singleton]

lemma one_le_smallSectionCount (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R) :
    1 ≤ E.smallSectionCount R := by
  rw [smallSectionCount_def, ← Set.ncard_singleton (0 : E.lattice)]
  exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr (E.zero_mem_smallSections hR))
    (E.finite_smallSections R)

lemma smallSectionCount_pos (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R) :
    0 < E.smallSectionCount R :=
  E.one_le_smallSectionCount hR

lemma smallSectionCount_mono (E : HermitianLattice K V) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    E.smallSectionCount R₁ ≤ E.smallSectionCount R₂ := by
  rw [smallSectionCount_def, smallSectionCount_def]
  exact Set.ncard_le_ncard (E.smallSections_mono h) (E.finite_smallSections R₂)

lemma smallSectionCount_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) (R : ℝ) :
    (E.comapEquiv e).smallSectionCount R = E.smallSectionCount R := by
  rw [smallSectionCount_def, smallSectionCount_def]
  let f : (E.comapEquiv e).lattice → E.lattice := fun x ↦
    ⟨e x.1, by simpa [comapEquiv_lattice] using x.2⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (e.injective (congrArg Subtype.val hxy))
  have himg : f '' (E.comapEquiv e).smallSections R = E.smallSections R := by
    ext v
    simp only [Set.mem_image, mem_smallSections, placeNorm_comapEquiv, f]
    constructor
    · rintro ⟨x, hx, rfl⟩ w
      exact hx w
    · intro hv
      refine ⟨⟨e.symm v.1, ?_⟩, fun w ↦ ?_, Subtype.ext (e.apply_symm_apply v.1)⟩
      · simp only [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
          LinearEquiv.coe_coe, e.apply_symm_apply]
        exact v.2
      · simpa using hv w
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

lemma smallSectionCount_subspace_le (E : HermitianLattice K V) (U : Submodule K V) (R : ℝ) :
    (E.subspace U).smallSectionCount R ≤ E.smallSectionCount R := by
  rw [smallSectionCount_def, smallSectionCount_def]
  let f : (E.subspace U).lattice → E.lattice := fun u ↦
    ⟨(u.1 : V), (E.mem_subspace_lattice U u.1).mp u.2⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : E.lattice ↦ (x : V)) hab))
  have hsub : f '' (E.subspace U).smallSections R ⊆ E.smallSections R := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_smallSections] at hu ⊢
    intro w
    simpa [f] using hu w
  rw [← Set.ncard_image_of_injective ((E.subspace U).smallSections R) hf_inj]
  exact Set.ncard_le_ncard hsub (E.finite_smallSections R)

/-- Identification of `(HermitianLattice.ofArakelovDivisor D).smallSectionCount 1` with the
global section count `Nat.card D.globalSections`. -/
theorem smallSectionCount_ofArakelovDivisor_one (D : ArakelovDivisor K) :
    (HermitianLattice.ofArakelovDivisor D).smallSectionCount 1 = Nat.card D.globalSections := by
  rw [smallSectionCount_def, Nat.card_coe_set_eq]
  let f : (HermitianLattice.ofArakelovDivisor D).lattice → K := Subtype.val
  have himg : f '' (HermitianLattice.ofArakelovDivisor D).smallSections 1 = D.globalSections := by
    ext x
    simp only [Set.mem_image, mem_smallSections, placeNorm_ofArakelovDivisor,
      ArakelovDivisor.mem_globalSections, f]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa using y.2, hy⟩
    · rintro ⟨hx_mem, hx_arch⟩
      exact ⟨⟨x, by simpa using hx_mem⟩, hx_arch, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Logarithmic small section count $h^0_{\mathrm{Ar}}(\overline{E}, R) :=
\log \lvert S(\overline{E}, R) \rvert$. -/
noncomputable def logSmallSectionCount (E : HermitianLattice K V) (R : ℝ) : ℝ :=
  Real.log (E.smallSectionCount R : ℝ)

lemma logSmallSectionCount_def (E : HermitianLattice K V) (R : ℝ) :
    E.logSmallSectionCount R = Real.log (E.smallSectionCount R : ℝ) := by
  unfold logSmallSectionCount; rfl

lemma logSmallSectionCount_nonneg (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ E.logSmallSectionCount R := by
  rw [logSmallSectionCount_def]
  exact Real.log_nonneg (by exact_mod_cast E.one_le_smallSectionCount hR)

lemma logSmallSectionCount_mono (E : HermitianLattice K V) {R₁ R₂ : ℝ} (h₁ : 0 ≤ R₁)
    (h : R₁ ≤ R₂) : E.logSmallSectionCount R₁ ≤ E.logSmallSectionCount R₂ := by
  rw [logSmallSectionCount_def, logSmallSectionCount_def]
  exact Real.log_le_log (by exact_mod_cast E.smallSectionCount_pos h₁)
    (by exact_mod_cast E.smallSectionCount_mono h)

/-- Lower bound on Gillet–Soulé theta count via small sections of radius `R ≥ 0`. -/
theorem exp_neg_pi_mul_smallSectionCount_le_thetaCount (E : HermitianLattice K V)
    {R : ℝ} (hR : 0 ≤ R) :
    Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ) * R ^ 2) * (E.smallSectionCount R : ℝ) ≤
      E.thetaCount := by
  let S : Finset E.lattice := (E.finite_smallSections R).toFinset
  calc Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ) * R ^ 2) * (E.smallSectionCount R : ℝ)
      = ∑ _ ∈ S, Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ) * R ^ 2) := by
          rw [Finset.sum_const, ← E.smallSectionCount_eq_card_toFinset R, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ S, Real.exp (-Real.pi * E.globalNormSq (v : V)) := by
          refine Finset.sum_le_sum fun v hv ↦ Real.exp_le_exp.mpr ?_
          have hv_mem : v ∈ E.smallSections R := (E.finite_smallSections R).mem_toFinset.mp hv
          have hsq := E.globalNormSq_le_finrank_mul_sq_of_mem_smallSections hR hv_mem
          nlinarith [Real.pi_pos]
    _ ≤ E.thetaCount := by
          rw [E.thetaCount_def]
          exact E.summable_thetaCount.sum_le_tsum S fun _ _ ↦ (Real.exp_pos _).le

/-- Logarithmic comparison between `E.logSmallSectionCount R` and `E.h0Hat` for `R ≥ 0`. -/
theorem logSmallSectionCount_sub_le_h0Hat (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R) :
    E.logSmallSectionCount R - Real.pi * (Module.finrank ℚ K : ℝ) * R ^ 2 ≤ E.h0Hat := by
  have hpos : (0 : ℝ) < (E.smallSectionCount R : ℝ) := by
    exact_mod_cast E.smallSectionCount_pos hR
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hpos)
    (E.exp_neg_pi_mul_smallSectionCount_le_thetaCount hR)
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, ← E.h0Hat_def,
    ← E.logSmallSectionCount_def] at hlog
  linarith

/-- Radius-1 specialization of `logSmallSectionCount_sub_le_h0Hat`. -/
theorem logSmallSectionCount_one_sub_le_h0Hat (E : HermitianLattice K V) :
    E.logSmallSectionCount 1 - Real.pi * (Module.finrank ℚ K : ℝ) ≤ E.h0Hat := by
  simpa using E.logSmallSectionCount_sub_le_h0Hat zero_le_one

end SmallSections

section Polydisc

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma finrank_weightedComplexFiber (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsComplex}) :
    Module.finrank ℝ (WeightedComplexFiber M w) = 2 * Module.finrank K V := by
  let b := Module.finBasis K V
  let e : WeightedComplexFiber M w ≃ₗ[ℝ] PlaceFiber w.1.embedding V :=
    { toFun := WeightedComplexFiber.val, invFun := WeightedComplexFiber.of
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let e_fin : PlaceFiber w.1.embedding V ≃ₗ[ℂ] (Fin (Module.finrank K V) → ℂ) :=
    ((b.baseChange (ScalarLift w.1.embedding)).equivFun.restrictScalars ℂ).trans
      (LinearEquiv.piCongrRight fun _ ↦
        (ScalarLift.algEquiv (φ := w.1.embedding)).toLinearEquiv)
  rw [e.finrank_eq, (e_fin.restrictScalars ℝ).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Complex.finrank_real_complex, mul_comm]

/-- Real dimension of `ambientArchSpace E.metric` equals `[K : ℚ] * E.rank`. -/
lemma finrank_ambientArchSpace (E : HermitianLattice K V) :
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    Module.finrank ℝ (ambientArchSpace E.metric) = Module.finrank ℚ K * E.rank := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let _ : Fintype {w : InfinitePlace K // w.IsReal} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let e0 : ambientArchSpace E.metric ≃ₗ[ℝ]
      ((w : {w : InfinitePlace K // w.IsReal}) → ArchRealFiber E.metric w) ×
      ((w : {w : InfinitePlace K // w.IsComplex}) → WeightedComplexFiber E.metric w) :=
    { toFun := fun z ↦ (z.realPart, z.complexPart), invFun := fun p ↦ ⟨p.1, p.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e0.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp_rw [fun w ↦ (ArchRealFiber.linearEquiv E.metric w).finrank_eq.trans
      (finrank_placeFiber (φ := w.1.embedding_of_isReal w.2) (V := V)),
    finrank_weightedComplexFiber, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← rank_def E]
  have hcard := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  change Fintype.card {w : InfinitePlace K // w.IsReal} * E.rank +
      Fintype.card {w : InfinitePlace K // w.IsComplex} * (2 * E.rank) = _
  change InfinitePlace.nrRealPlaces K * E.rank +
      InfinitePlace.nrComplexPlaces K * (2 * E.rank) = _
  linear_combination E.rank * hcard

private noncomputable def ambientArchProdIso (E : HermitianLattice K V)
    [Fintype {w : InfinitePlace K // w.IsReal}]
    [Fintype {w : InfinitePlace K // w.IsComplex}] :
    ambientArchSpace E.metric ≃ₗᵢ[ℝ]
      WithLp 2
        (PiLp 2 (fun _ : {w : InfinitePlace K // w.IsReal} ↦
            EuclideanSpace ℝ (Fin E.rank)) ×
          PiLp 2 (fun _ : {w : InfinitePlace K // w.IsComplex} ↦
            EuclideanSpace ℝ (Fin (2 * E.rank)))) :=
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let br (w : {w : InfinitePlace K // w.IsReal}) :
      OrthonormalBasis (Fin E.rank) ℝ (ArchRealFiber E.metric w) :=
    (stdOrthonormalBasis ℝ (ArchRealFiber E.metric w)).reindex
      (finCongr (((ArchRealFiber.linearEquiv E.metric w).finrank_eq.trans
        (finrank_placeFiber (φ := w.1.embedding_of_isReal w.2))).trans (rank_def E).symm))
  let bc (w : {w : InfinitePlace K // w.IsComplex}) :
      OrthonormalBasis (Fin (2 * E.rank)) ℝ (WeightedComplexFiber E.metric w) :=
    (stdOrthonormalBasis ℝ (WeightedComplexFiber E.metric w)).reindex
      (finCongr ((finrank_weightedComplexFiber E.metric w).trans
        (congrArg (2 * ·) (rank_def E).symm)))
  { toFun := fun z ↦
      WithLp.toLp 2
        (WithLp.toLp 2 fun w ↦ (br w).repr (z.realPart w),
         WithLp.toLp 2 fun w ↦ (bc w).repr (z.complexPart w))
    invFun := fun y ↦
      ⟨fun w ↦ (br w).repr.symm ((WithLp.ofLp y).1 w),
       fun w ↦ (bc w).repr.symm ((WithLp.ofLp y).2 w)⟩
    map_add' := fun x y ↦ by
      apply (WithLp.equiv 2 _).injective
      refine Prod.ext ?_ ?_ <;> apply (WithLp.equiv 2 _).injective <;> funext w
      · change (br w).repr (x.realPart w + y.realPart w) = _
        rw [map_add]; rfl
      · change (bc w).repr (x.complexPart w + y.complexPart w) = _
        rw [map_add]; rfl
    map_smul' := fun r x ↦ by
      apply (WithLp.equiv 2 _).injective
      refine Prod.ext ?_ ?_ <;> apply (WithLp.equiv 2 _).injective <;> funext w
      · change (br w).repr (r • x.realPart w) = _
        rw [map_smul]; rfl
      · change (bc w).repr (r • x.complexPart w) = _
        rw [map_smul]; rfl
    left_inv := fun z ↦ ambientArchSpace.ext
      (funext fun w ↦ (br w).repr.symm_apply_apply _)
      (funext fun w ↦ (bc w).repr.symm_apply_apply _)
    right_inv := fun y ↦ by
      apply (WithLp.equiv 2 _).injective
      refine Prod.ext ?_ ?_ <;> apply (WithLp.equiv 2 _).injective <;> funext w <;>
        simp [(br _).repr.apply_symm_apply, (bc _).repr.apply_symm_apply]
    norm_map' := fun z ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ambientArchSpace.norm_sq_eq]
      congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ ?_
      · change ‖(br w).repr (z.realPart w)‖ ^ 2 = ‖z.realPart w‖ ^ 2
        rw [(br w).repr.norm_map]
      · change ‖(bc w).repr (z.complexPart w)‖ ^ 2 = ‖z.complexPart w‖ ^ 2
        rw [(bc w).repr.norm_map] }

/-- The closed polydisc of radius $R \ge 0$ in `ambientArchSpace E.metric`, given by
$\lVert z_w \rVert_w \le R$ at real places and $\lVert z_w \rVert_{\mathrm{weighted}, w} \le
\sqrt{2}\,R$ at complex places. -/
noncomputable def unitPolydiscBody (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R) :
    ConvexBody (ambientArchSpace E.metric) where
  carrier := {z : ambientArchSpace E.metric |
    (∀ w : {w : InfinitePlace K // w.IsReal}, ‖z.realPart w‖ ≤ R) ∧
    (∀ w : {w : InfinitePlace K // w.IsComplex}, ‖z.complexPart w‖ ≤ Real.sqrt 2 * R)}
  convex' := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · calc ‖(a • x + b • y).realPart w‖
          = ‖a • x.realPart w + b • y.realPart w‖ := rfl
        _ ≤ ‖a • x.realPart w‖ + ‖b • y.realPart w‖ := norm_add_le _ _
        _ = a * ‖x.realPart w‖ + b * ‖y.realPart w‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left (hx.1 w) ha)
            (mul_le_mul_of_nonneg_left (hy.1 w) hb)
        _ = R := by rw [← add_mul, hab, one_mul]
    · calc ‖(a • x + b • y).complexPart w‖
          = ‖a • x.complexPart w + b • y.complexPart w‖ := rfl
        _ ≤ ‖a • x.complexPart w‖ + ‖b • y.complexPart w‖ := norm_add_le _ _
        _ = a * ‖x.complexPart w‖ + b * ‖y.complexPart w‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (Real.sqrt 2 * R) + b * (Real.sqrt 2 * R) :=
            add_le_add (mul_le_mul_of_nonneg_left (hx.2 w) ha)
              (mul_le_mul_of_nonneg_left (hy.2 w) hb)
        _ = Real.sqrt 2 * R := by rw [← add_mul, hab, one_mul]
  isCompact' := by
    classical
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    let _ : Fintype {w : InfinitePlace K // w.IsReal} :=
      @Subtype.fintype _ _ (Classical.decPred _) inferInstance
    let _ : Fintype {w : InfinitePlace K // w.IsComplex} :=
      @Subtype.fintype _ _ (Classical.decPred _) inferInstance
    have hclosed_real : ∀ w : {w : InfinitePlace K // w.IsReal},
        IsClosed {z : ambientArchSpace E.metric | ‖z.realPart w‖ ≤ R} := fun w ↦ by
      let L : ambientArchSpace E.metric →ₗ[ℝ] ArchRealFiber E.metric w :=
        { toFun := fun z ↦ z.realPart w, map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
      exact isClosed_le (L.continuous_of_finiteDimensional.norm) continuous_const
    have hclosed_cplx : ∀ w : {w : InfinitePlace K // w.IsComplex},
        IsClosed {z : ambientArchSpace E.metric | ‖z.complexPart w‖ ≤ Real.sqrt 2 * R} :=
      fun w ↦ by
        let L : ambientArchSpace E.metric →ₗ[ℝ] WeightedComplexFiber E.metric w :=
          { toFun := fun z ↦ z.complexPart w, map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl }
        exact isClosed_le (L.continuous_of_finiteDimensional.norm) continuous_const
    have hclosed : IsClosed {z : ambientArchSpace E.metric |
        (∀ w : {w : InfinitePlace K // w.IsReal}, ‖z.realPart w‖ ≤ R) ∧
        (∀ w : {w : InfinitePlace K // w.IsComplex},
          ‖z.complexPart w‖ ≤ Real.sqrt 2 * R)} := by
      rw [show {z : ambientArchSpace E.metric |
          (∀ w, ‖z.realPart w‖ ≤ R) ∧ (∀ w, ‖z.complexPart w‖ ≤ Real.sqrt 2 * R)} =
          (⋂ w, {z : ambientArchSpace E.metric | ‖z.realPart w‖ ≤ R}) ∩
            (⋂ w, {z : ambientArchSpace E.metric | ‖z.complexPart w‖ ≤ Real.sqrt 2 * R}) by
        ext z; simp]
      exact (isClosed_iInter hclosed_real).inter (isClosed_iInter hclosed_cplx)
    have hsub : {z : ambientArchSpace E.metric |
        (∀ w : {w : InfinitePlace K // w.IsReal}, ‖z.realPart w‖ ≤ R) ∧
        (∀ w : {w : InfinitePlace K // w.IsComplex},
          ‖z.complexPart w‖ ≤ Real.sqrt 2 * R)} ⊆
        Metric.closedBall (0 : ambientArchSpace E.metric)
          (Real.sqrt (Module.finrank ℚ K) * R) := by
      intro z ⟨hzr, hzc⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
        ambientArchSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have h1 : ∑ w : {w : InfinitePlace K // w.IsReal}, ‖z.realPart w‖ ^ 2 ≤
          (InfinitePlace.nrRealPlaces K : ℝ) * R ^ 2 := by
        calc ∑ w : {w : InfinitePlace K // w.IsReal}, ‖z.realPart w‖ ^ 2
            ≤ ∑ _ : {w : InfinitePlace K // w.IsReal}, R ^ 2 :=
              Finset.sum_le_sum fun w _ ↦ by nlinarith [norm_nonneg (z.realPart w), hzr w]
          _ = (InfinitePlace.nrRealPlaces K : ℝ) * R ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h2 : ∑ w : {w : InfinitePlace K // w.IsComplex}, ‖z.complexPart w‖ ^ 2 ≤
          (2 * InfinitePlace.nrComplexPlaces K : ℝ) * R ^ 2 := by
        calc ∑ w : {w : InfinitePlace K // w.IsComplex}, ‖z.complexPart w‖ ^ 2
            ≤ ∑ _ : {w : InfinitePlace K // w.IsComplex}, (Real.sqrt 2 * R) ^ 2 :=
              Finset.sum_le_sum fun w _ ↦ by nlinarith [norm_nonneg (z.complexPart w), hzc w]
          _ = (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℝ) * (2 * R ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
                Real.sq_sqrt zero_le_two]
          _ = (2 * InfinitePlace.nrComplexPlaces K : ℝ) * R ^ 2 := by
              change (InfinitePlace.nrComplexPlaces K : ℝ) * (2 * R ^ 2) = _; ring
      have hcard := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
      have hcardR : (InfinitePlace.nrRealPlaces K : ℝ) +
          2 * (InfinitePlace.nrComplexPlaces K : ℝ) = (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast hcard
      calc (∑ w : {w : InfinitePlace K // w.IsReal}, ‖z.realPart w‖ ^ 2) +
            ∑ w : {w : InfinitePlace K // w.IsComplex}, ‖z.complexPart w‖ ^ 2
          ≤ (InfinitePlace.nrRealPlaces K : ℝ) * R ^ 2 +
              (2 * InfinitePlace.nrComplexPlaces K : ℝ) * R ^ 2 := add_le_add h1 h2
        _ = ((InfinitePlace.nrRealPlaces K : ℝ) +
              2 * (InfinitePlace.nrComplexPlaces K : ℝ)) * R ^ 2 := by ring
        _ = (Module.finrank ℚ K : ℝ) * R ^ 2 := by rw [hcardR]
    exact (isCompact_closedBall (0 : ambientArchSpace E.metric)
      (Real.sqrt (Module.finrank ℚ K) * R)).of_isClosed_subset hclosed hsub
  nonempty' := ⟨0,
    fun _ ↦ by change ‖(0 : ArchRealFiber E.metric _)‖ ≤ R; simpa using hR,
    fun _ ↦ by
      change ‖(0 : WeightedComplexFiber E.metric _)‖ ≤ Real.sqrt 2 * R
      simpa using mul_nonneg (Real.sqrt_nonneg 2) hR⟩

lemma mem_unitPolydiscBody_iff (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R)
    (z : ambientArchSpace E.metric) :
    z ∈ E.unitPolydiscBody hR ↔
      (∀ w : {w : InfinitePlace K // w.IsReal}, ‖z.realPart w‖ ≤ R) ∧
      (∀ w : {w : InfinitePlace K // w.IsComplex}, ‖z.complexPart w‖ ≤ Real.sqrt 2 * R) :=
  Iff.rfl

lemma zero_mem_unitPolydiscBody (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R) :
    (0 : ambientArchSpace E.metric) ∈ E.unitPolydiscBody hR :=
  ⟨fun _ ↦ by change ‖(0 : ArchRealFiber E.metric _)‖ ≤ R; simpa using hR,
   fun _ ↦ by
     change ‖(0 : WeightedComplexFiber E.metric _)‖ ≤ Real.sqrt 2 * R
     simpa using mul_nonneg (Real.sqrt_nonneg 2) hR⟩

lemma neg_mem_unitPolydiscBody (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R)
    {z : ambientArchSpace E.metric} (hz : z ∈ E.unitPolydiscBody hR) :
    -z ∈ E.unitPolydiscBody hR := by
  rw [mem_unitPolydiscBody_iff] at hz ⊢
  exact ⟨fun w ↦ by simpa [show (-z).realPart w = -z.realPart w from rfl] using hz.1 w,
    fun w ↦ by simpa [show (-z).complexPart w = -z.complexPart w from rfl] using hz.2 w⟩

lemma archEmbed_mem_unitPolydiscBody_iff (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R)
    (v : E.lattice) :
    E.archEmbed (v : V) ∈ E.unitPolydiscBody hR ↔ v ∈ E.smallSections R := by
  rw [mem_unitPolydiscBody_iff, mem_smallSections]
  constructor
  · rintro ⟨hr, hc⟩ w
    by_cases hw : w.IsReal
    · rw [E.placeNorm_of_isReal hw, ← E.archEmbed_realPart (v : V) ⟨w, hw⟩]
      exact hr ⟨w, hw⟩
    · have hwc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [E.placeNorm_of_isComplex hwc]
      have hnorm : ‖(E.archEmbed (v : V)).complexPart ⟨w, hwc⟩‖ =
          Real.sqrt 2 * ‖ArchComplexFiber.of (M := E.metric) (w := ⟨w, hwc⟩)
            ((1 : ScalarLift w.embedding) ⊗ₜ[K] (v : V))‖ := by
        rw [archEmbed_complexPart, ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
          WeightedComplexFiber.norm_of_sq_eq, mul_pow, Real.sq_sqrt zero_le_two]
      have hle := hc ⟨w, hwc⟩
      rw [hnorm] at hle
      exact le_of_mul_le_mul_left hle (Real.sqrt_pos.mpr zero_lt_two)
  · intro hv
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · rw [archEmbed_realPart, ← E.placeNorm_of_isReal w.2]
      exact hv w.1
    · rw [archEmbed_complexPart, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
        WeightedComplexFiber.norm_of_sq_eq, mul_pow, Real.sq_sqrt zero_le_two,
        ← E.placeNorm_of_isComplex w.2]
      have hvw := hv w.1
      nlinarith [E.placeNorm_nonneg w.1 (v : V)]

lemma ncard_inter_unitPolydiscBody_eq_smallSectionCount (E : HermitianLattice K V)
    {R : ℝ} (hR : 0 ≤ R) :
    ((E.unitPolydiscBody hR : Set (ambientArchSpace E.metric)) ∩
        (E.realLattice : Set (ambientArchSpace E.metric))).ncard =
      E.smallSectionCount R := by
  rw [smallSectionCount_def]
  let f : E.lattice → ambientArchSpace E.metric := fun v ↦ E.archEmbed (v : V)
  have hf_inj : Function.Injective f := fun a b hab ↦
    Subtype.ext (E.archEmbed_injective hab)
  have himg : f '' E.smallSections R =
      (E.unitPolydiscBody hR : Set (ambientArchSpace E.metric)) ∩
        (E.realLattice : Set (ambientArchSpace E.metric)) := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, mem_realLattice, f]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(E.archEmbed_mem_unitPolydiscBody_iff hR v).mpr hv, v.1, v.2, rfl⟩
    · rintro ⟨hz, v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, (E.archEmbed_mem_unitPolydiscBody_iff hR ⟨v, hv⟩).mp hz, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

/-- Lebesgue volume of a closed Euclidean ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin d)`. -/
lemma volume_euclideanSpace_closedBall_eq_ofReal (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
      ENNReal.ofReal ((Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) * r ^ d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) r = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by
        rw [Metric.mem_closedBall, Subsingleton.elim x 0, dist_self]
        exact hr
    have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      have hpre := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        (s := (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))) MeasurableSet.univ.nullMeasurableSet
      rw [Set.preimage_univ] at hpre
      rw [← hpre, show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by simp,
        MeasureTheory.volume_pi, Measure.pi_pi]
      simp
    simp [hball, hvol]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
    have hpow : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg,
        one_div_mul_eq_div]
    have hGamma : 0 ≤ Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) :=
      div_nonneg (Real.rpow_nonneg Real.pi_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le
    rw [hpow, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d), mul_comm]

private lemma volume_euclideanSpace_closedBall_even_eq_ofReal (r : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * r))) (Real.sqrt 2 * R)) =
      ENNReal.ofReal (((2 * Real.pi) ^ r / (r.factorial : ℝ)) * R ^ (2 * r)) := by
  rw [volume_euclideanSpace_closedBall_eq_ofReal (2 * r) (mul_nonneg (Real.sqrt_nonneg 2) hR)]
  congr 1
  have hhalf : ((2 * r : ℕ) : ℝ) / 2 = (r : ℝ) := by push_cast; ring
  rw [hhalf, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, mul_pow, pow_mul,
    Real.sq_sqrt zero_le_two]
  ring

/-- Exact Lebesgue volume of the radius-$R$ polydisc `E.unitPolydiscBody hR` in
`ambientArchSpace E.metric`:
$\mathrm{vol}(P(\overline{E}, R)) = \mathrm{polydiscVolumeFactor}(K, \mathrm{rk}(\overline{E}))
\cdot R^{[K:\mathbb{Q}] \cdot \mathrm{rk}(\overline{E})}$. -/
theorem volume_unitPolydiscBody (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R) :
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    volume (E.unitPolydiscBody hR : Set (ambientArchSpace E.metric)) =
      ENNReal.ofReal (polydiscVolumeFactor K E.rank * R ^ (Module.finrank ℚ K * E.rank)) := by
  classical
  dsimp only
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let _ : Fintype {w : InfinitePlace K // w.IsReal} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let Φ := ambientArchProdIso E
  let S₁ : Set (PiLp 2 (fun _ : {w : InfinitePlace K // w.IsReal} ↦
      EuclideanSpace ℝ (Fin E.rank))) :=
    WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Metric.closedBall 0 R
  let S₂ : Set (PiLp 2 (fun _ : {w : InfinitePlace K // w.IsComplex} ↦
      EuclideanSpace ℝ (Fin (2 * E.rank)))) :=
    WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Metric.closedBall 0 (Real.sqrt 2 * R)
  let P : Set (WithLp 2
      (PiLp 2 (fun _ : {w : InfinitePlace K // w.IsReal} ↦
          EuclideanSpace ℝ (Fin E.rank)) ×
        PiLp 2 (fun _ : {w : InfinitePlace K // w.IsComplex} ↦
          EuclideanSpace ℝ (Fin (2 * E.rank))))) :=
    WithLp.ofLp ⁻¹' (S₁ ×ˢ S₂)
  have hP_meas : MeasurableSet P := by
    have hS₁ : MeasurableSet S₁ :=
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall).preimage
        (WithLp.measurable_ofLp 2 _)
    have hS₂ : MeasurableSet S₂ :=
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall).preimage
        (WithLp.measurable_ofLp 2 _)
    exact (hS₁.prod hS₂).preimage (WithLp.measurable_ofLp 2 _)
  have hpre_eq : Φ ⁻¹' P = (E.unitPolydiscBody hR : Set (ambientArchSpace E.metric)) := by
    ext z
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_unitPolydiscBody_iff, P, S₁, S₂,
      Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, Metric.mem_closedBall,
      dist_zero_right]
    refine and_congr (forall_congr' fun w ↦ ?_) (forall_congr' fun w ↦ ?_)
    · change ‖(WithLp.ofLp (E.ambientArchProdIso z)).1 w‖ ≤ R ↔ ‖z.realPart w‖ ≤ R
      have hnorm : ‖(WithLp.ofLp (E.ambientArchProdIso z)).1 w‖ = ‖z.realPart w‖ := by
        dsimp only [ambientArchProdIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]
        exact LinearIsometryEquiv.norm_map _ _
      rw [hnorm]
    · change ‖(WithLp.ofLp (E.ambientArchProdIso z)).2 w‖ ≤ Real.sqrt 2 * R ↔
        ‖z.complexPart w‖ ≤ Real.sqrt 2 * R
      have hnorm : ‖(WithLp.ofLp (E.ambientArchProdIso z)).2 w‖ = ‖z.complexPart w‖ := by
        dsimp only [ambientArchProdIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]
        exact LinearIsometryEquiv.norm_map _ _
      rw [hnorm]
  rw [← hpre_eq, Φ.measurePreserving.measure_preimage hP_meas.nullMeasurableSet]
  have hS₁_meas : MeasurableSet S₁ :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall).preimage (WithLp.measurable_ofLp 2 _)
  have hS₂_meas : MeasurableSet S₂ :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall).preimage (WithLp.measurable_ofLp 2 _)
  have hprod_mp := (WithLp.volume_preserving_ofLp
    (PiLp 2 (fun _ : {w : InfinitePlace K // w.IsReal} ↦ EuclideanSpace ℝ (Fin E.rank)))
    (PiLp 2 (fun _ : {w : InfinitePlace K // w.IsComplex} ↦
      EuclideanSpace ℝ (Fin (2 * E.rank))))).measure_preimage
      (hS₁_meas.prod hS₂_meas).nullMeasurableSet
  rw [show P = WithLp.ofLp ⁻¹' (S₁ ×ˢ S₂) from rfl, hprod_mp,
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  have hS₁_mp : volume S₁ =
      volume (Set.pi Set.univ fun _ : {w : InfinitePlace K // w.IsReal} ↦
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin E.rank)) R) :=
    (PiLp.volume_preserving_symm_measurableEquiv_toLp
      (fun _ : {w : InfinitePlace K // w.IsReal} ↦ EuclideanSpace ℝ (Fin E.rank))).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall).nullMeasurableSet
  have hS₂_mp : volume S₂ =
      volume (Set.pi Set.univ fun _ : {w : InfinitePlace K // w.IsComplex} ↦
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * E.rank))) (Real.sqrt 2 * R)) :=
    (PiLp.volume_preserving_symm_measurableEquiv_toLp
      (fun _ : {w : InfinitePlace K // w.IsComplex} ↦
        EuclideanSpace ℝ (Fin (2 * E.rank)))).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall).nullMeasurableSet
  rw [hS₁_mp, hS₂_mp, MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi]
  simp_rw [Finset.prod_const, Finset.card_univ,
    volume_euclideanSpace_closedBall_eq_ofReal E.rank hR,
    volume_euclideanSpace_closedBall_even_eq_ofReal E.rank hR]
  have hr1_card : Fintype.card {w : InfinitePlace K // w.IsReal} = nrRealPlaces K := rfl
  have hr2_card : Fintype.card {w : InfinitePlace K // w.IsComplex} = nrComplexPlaces K := rfl
  rw [hr1_card, hr2_card]
  have h1nn : 0 ≤ Real.pi ^ ((E.rank : ℝ) / 2) / Real.Gamma ((E.rank : ℝ) / 2 + 1) *
      R ^ E.rank :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg Real.pi_nonneg _)
      (Real.Gamma_pos_of_pos (by positivity)).le) (pow_nonneg hR _)
  have h2nn : 0 ≤ (2 * Real.pi) ^ E.rank / (E.rank.factorial : ℝ) * R ^ (2 * E.rank) :=
    mul_nonneg (div_nonneg (pow_pos (by positivity) _).le (Nat.cast_nonneg _)) (pow_nonneg hR _)
  rw [← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_pow h2nn,
    ← ENNReal.ofReal_mul (pow_nonneg h1nn _)]
  congr 1
  have hcard := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  have hexp : E.rank * nrRealPlaces K + (2 * E.rank) * nrComplexPlaces K =
      Module.finrank ℚ K * E.rank := by
    linear_combination E.rank * hcard
  rw [mul_pow, mul_pow, polydiscVolumeFactor_def, ← pow_mul, ← pow_mul,
    ← hexp, pow_add]
  ring

/-- Real-valued Lebesgue volume of the radius-$R$ polydisc `E.unitPolydiscBody hR`. -/
theorem volume_real_unitPolydiscBody (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R) :
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    volume.real (E.unitPolydiscBody hR : Set (ambientArchSpace E.metric)) =
      polydiscVolumeFactor K E.rank * R ^ (Module.finrank ℚ K * E.rank) := by
  dsimp only
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [measureReal_def, E.volume_unitPolydiscBody hR, ENNReal.toReal_ofReal
    (mul_nonneg (polydiscVolumeFactor_pos K E.rank).le (pow_nonneg hR _))]

end Polydisc

section MinkowskiAndVanDerCorput

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

lemma smallSectionCount_of_rank_zero (E : HermitianLattice K V) (h0 : E.rank = 0)
    {R : ℝ} (hR : 0 ≤ R) : E.smallSectionCount R = 1 := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [rank_def, Module.finrank_zero_iff] at h0
  have hsub : E.smallSections R = {(0 : E.lattice)} := by
    ext v; simp only [Set.mem_singleton_iff, mem_smallSections]
    exact ⟨fun _ ↦ Subtype.ext (Subsingleton.elim _ _), fun hv w ↦ by rw [hv]; simp [hR]⟩
  rw [smallSectionCount_def, hsub, Set.ncard_singleton]

lemma ambientArchSpace_nontrivial (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    Nontrivial (ambientArchSpace E.metric) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [← Module.finrank_pos_iff (R := ℝ), E.finrank_ambientArchSpace]
  exact mul_pos Module.finrank_pos hrk

/-- Existence of a measurable fundamental domain for `E.realLattice` of volume `E.covolume`. -/
lemma exists_fundamentalDomain_realLattice (E : HermitianLattice K V) :
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    ∃ F : Set (ambientArchSpace E.metric),
      IsAddFundamentalDomain E.realLattice.toAddSubgroup F volume ∧
        volume F = ENNReal.ofReal E.covolume := by
  classical
  dsimp only
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let _ : Module.Free ℤ E.realLattice := inferInstance
  let b := Free.chooseBasis ℤ E.realLattice
  let B := b.ofZLatticeBasis ℝ E.realLattice
  let F := ZSpan.fundamentalDomain B
  have hspan : Submodule.span ℤ (Set.range B) = E.realLattice :=
    b.ofZLatticeBasis_span ℝ E.realLattice
  have hfund : IsAddFundamentalDomain E.realLattice.toAddSubgroup F volume := by
    have h0 := ZSpan.isAddFundamentalDomain' B volume
    rwa [← hspan]
  have hF_cov : E.covolume = volume.real F := by
    rw [E.covolume_def, ambientVolume_def]
    exact ZLattice.covolume_eq_measure_fundamentalDomain E.realLattice volume
      (ZLattice.isAddFundamentalDomain b volume)
  have hF_ne_top : volume F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded B).measure_lt_top.ne
  exact ⟨F, hfund, by rw [hF_cov, MeasureTheory.ofReal_measureReal hF_ne_top]⟩

/-- **Minkowski's convex body theorem for small sections**: if `0 < E.rank`, `0 ≤ R`, and
$\mathrm{covol}(\overline{E}) \cdot 2^{[K:\mathbb{Q}] \cdot \mathrm{rk}(\overline{E})} \le
\mathrm{polydiscVolumeFactor}(K, \mathrm{rk}(\overline{E})) \cdot
R^{[K:\mathbb{Q}] \cdot \mathrm{rk}(\overline{E})}$,
then there exists a nonzero small section `v ∈ E.smallSections R`. -/
theorem exists_nonzero_mem_smallSections (E : HermitianLattice K V) (hrk : 0 < E.rank)
    {R : ℝ} (hR : 0 ≤ R)
    (hvol : E.covolume * 2 ^ (Module.finrank ℚ K * E.rank) ≤
      polydiscVolumeFactor K E.rank * R ^ (Module.finrank ℚ K * E.rank)) :
    ∃ v ∈ E.smallSections R, v ≠ 0 := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : Nontrivial (ambientArchSpace E.metric) := E.ambientArchSpace_nontrivial hrk
  have _ : Countable E.realLattice.toAddSubgroup := (inferInstance : Countable E.realLattice)
  have _ : DiscreteTopology E.realLattice.toAddSubgroup :=
    (inferInstance : DiscreteTopology E.realLattice)
  obtain ⟨F, hfund, hF_vol⟩ := E.exists_fundamentalDomain_realLattice
  have hmeas : volume F * 2 ^ Module.finrank ℝ (ambientArchSpace E.metric) ≤
      volume (E.unitPolydiscBody hR : Set (ambientArchSpace E.metric)) := by
    rw [hF_vol, E.finrank_ambientArchSpace, E.volume_unitPolydiscBody hR,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul E.covolume_pos.le]
    exact ENNReal.ofReal_le_ofReal hvol
  obtain ⟨x, hx0, hx_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure hfund
      (fun _ hx ↦ E.neg_mem_unitPolydiscBody hR hx)
      (E.unitPolydiscBody hR).convex (E.unitPolydiscBody hR).isCompact hmeas
  let v : E.lattice := E.archEmbedEquivRealLattice.symm ⟨x.1, x.2⟩
  have heq : E.archEmbed (v : V) = x.1 := by
    rw [← E.archEmbedEquivRealLattice_apply v, LinearEquiv.apply_symm_apply]
  refine ⟨v, (E.archEmbed_mem_unitPolydiscBody_iff hR v).mp (by rwa [heq]), fun hv0 ↦ hx0 ?_⟩
  ext1
  have h0 := congrArg (fun y : E.lattice ↦ (E.archEmbedEquivRealLattice y :
      ambientArchSpace E.metric)) hv0
  rwa [LinearEquiv.apply_symm_apply, map_zero, Submodule.coe_zero] at h0

/-- Explicit-radius Minkowski existence theorem: every positive-rank adelic Hermitian lattice
contains a nonzero lattice section bounded at every infinite place by
$2 \cdot \mathrm{polydiscVolumeFactor}(K, r)^{-1/([K:\mathbb{Q}] r)} \cdot
\mathrm{covol}(\overline{E})^{1/([K:\mathbb{Q}] r)}$. -/
theorem exists_nonzero_mem_smallSections_rpow (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    ∃ v ∈ E.smallSections
      (2 * (polydiscVolumeFactor K E.rank) ^ (-(1 : ℝ) / (Module.finrank ℚ K * E.rank : ℕ)) *
        E.covolume ^ ((1 : ℝ) / (Module.finrank ℚ K * E.rank : ℕ))), v ≠ 0 := by
  set D : ℕ := Module.finrank ℚ K * E.rank
  have hD : 0 < D := mul_pos Module.finrank_pos hrk
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  set V₀ : ℝ := polydiscVolumeFactor K E.rank
  have hV₀ : 0 < V₀ := polydiscVolumeFactor_pos K E.rank
  have hcov : 0 < E.covolume := E.covolume_pos
  set R : ℝ := 2 * V₀ ^ (-(1 : ℝ) / D) * E.covolume ^ ((1 : ℝ) / D)
  have hR : 0 ≤ R := by positivity
  refine E.exists_nonzero_mem_smallSections hrk hR (le_of_eq ?_)
  have hRD : R ^ D = 2 ^ D * V₀⁻¹ * E.covolume := by
    rw [← Real.rpow_natCast R D, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast,
      ← Real.rpow_mul hV₀.le, ← Real.rpow_mul hcov.le,
      show -(1 : ℝ) / D * D = -1 by field_simp [hDR],
      show (1 : ℝ) / D * D = 1 by field_simp [hDR], Real.rpow_neg_one, Real.rpow_one]
  change E.covolume * 2 ^ D = V₀ * R ^ D
  rw [hRD]; field_simp [hV₀.ne']

/-- **Euclidean Minkowski's first theorem** for an adelic Hermitian lattice of positive rank:
there exists a nonzero vector `v ∈ E.lattice` with
$E.\mathrm{globalNormSq}\; v \le ([K:\mathbb{Q}] \cdot \mathrm{rk}(\overline{E})) \cdot
\mathrm{covol}(\overline{E})^{2 / ([K:\mathbb{Q}] \cdot \mathrm{rk}(\overline{E}))}$. -/
theorem exists_nonzero_mem_lattice_globalNormSq_le (E : HermitianLattice K V)
    (hrk : 0 < E.rank) :
    ∃ v ∈ E.lattice, v ≠ 0 ∧
      E.globalNormSq v ≤
        ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) *
          E.covolume ^ ((2 : ℝ) / ((Module.finrank ℚ K * E.rank : ℕ) : ℝ)) := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hcov_pos : 0 < E.covolume := E.covolume_pos
  set d : ℕ := Module.finrank ℚ K * E.rank
  have hd : 0 < d := mul_pos Module.finrank_pos hrk
  let o : OrthonormalBasis (Fin d) ℝ (ambientArchSpace E.metric) :=
    (stdOrthonormalBasis ℝ (ambientArchSpace E.metric)).reindex
      (finCongr E.finrank_ambientArchSpace)
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
    ZLattice.comap ℝ E.realLattice o.repr.symm.toLinearMap
  have _ : DiscreteTopology L :=
    ZLattice.comap_discreteTopology ℝ E.realLattice
      o.repr.symm.continuous o.repr.symm.injective
  have _ : IsZLattice ℝ L :=
    ⟨ZLattice.comap_span_top ℝ E.realLattice
      (inferInstance : IsZLattice ℝ E.realLattice).span_top
      fun x _ ↦ ⟨o.repr x, o.repr.symm_apply_apply x⟩⟩
  have hcov : ZLattice.covolume L volume = E.covolume := by
    rw [E.covolume_def, ambientVolume_def]
    exact ZLattice.covolume_comap E.realLattice volume volume
      (e := o.repr.symm.toContinuousLinearEquiv) o.repr.symm.measurePreserving
  obtain ⟨x, hxL, hx0, hxnorm⟩ := ZLattice.exists_nonzero_mem_norm_le_sqrt_mul_covolume L hd
  have hx_real : o.repr.symm x ∈ E.realLattice := by
    rwa [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe] at hxL
  obtain ⟨v, hvL, hv_eq⟩ := (E.mem_realLattice _).mp hx_real
  have hv0 : v ≠ 0 :=
    fun h0 ↦ hx0 <| o.repr.symm.injective (by rw [← hv_eq, h0, map_zero, map_zero])
  refine ⟨v, hvL, hv0, ?_⟩
  have hnorm_v : ‖E.archEmbed v‖ ≤ Real.sqrt d * E.covolume ^ ((1 : ℝ) / d) := by
    rw [hv_eq, o.repr.symm.norm_map, ← hcov]; exact hxnorm
  calc E.globalNormSq v
      = ‖E.archEmbed v‖ ^ 2 := (E.norm_archEmbed_sq v).symm
    _ ≤ (Real.sqrt d * E.covolume ^ ((1 : ℝ) / d)) ^ 2 := by nlinarith [norm_nonneg (E.archEmbed v)]
    _ = (d : ℝ) * E.covolume ^ ((2 : ℝ) / d) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← Real.rpow_natCast (_ ^ _),
          ← Real.rpow_mul hcov_pos.le]
        congr 2; push_cast; ring

/-- **Arakelov-degree Euclidean Minkowski theorem**: every positive-rank adelic Hermitian lattice
contains a nonzero lattice vector `v ∈ E.lattice` with
$E.\mathrm{globalNormSq}\; v \le ([K:\mathbb{Q}] \cdot \mathrm{rk}(\overline{E})) \cdot
\exp(-2 \widehat{\mu}(\overline{E}) / [K:\mathbb{Q}]) \cdot
\lvert \Delta_K \rvert^{1 / [K:\mathbb{Q}]}$. -/
theorem exists_nonzero_mem_lattice_globalNormSq_le_arakelovDeg (E : HermitianLattice K V)
    (hrk : 0 < E.rank) :
    ∃ v ∈ E.lattice, v ≠ 0 ∧
      E.globalNormSq v ≤
        ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) *
          Real.exp (-2 * E.muHat / (Module.finrank ℚ K : ℝ)) *
          |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨v, hvL, hv0, hsq⟩ := E.exists_nonzero_mem_lattice_globalNormSq_le hrk
  refine ⟨v, hvL, hv0, hsq.trans_eq ?_⟩
  have hΔ : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  have hK0 : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hrk0 : (E.rank : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrk.ne'
  have hcov : E.covolume =
      Real.exp (-E.arakelovDeg) * |(NumberField.discr K : ℝ)| ^ ((E.rank : ℝ) / 2) := by
    rw [E.covolume_eq_exp_neg_arakelovDeg, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hΔ.le]
    congr 2; ring
  rw [hcov, Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hΔ.le _),
    ← Real.exp_mul, ← Real.rpow_mul hΔ.le,
    show -E.arakelovDeg * (2 / ((Module.finrank ℚ K * E.rank : ℕ) : ℝ)) =
      -2 * E.muHat / (Module.finrank ℚ K : ℝ) by rw [E.muHat_def, Nat.cast_mul]; field_simp [hK0,
        hrk0],
    show (E.rank : ℝ) / 2 * (2 / ((Module.finrank ℚ K * E.rank : ℕ) : ℝ)) =
      1 / (Module.finrank ℚ K : ℝ) by rw [Nat.cast_mul]; field_simp [hK0, hrk0],
    mul_assoc]

/-- **Van der Corput's convex body theorem for small sections**: if `0 < E.rank`, `0 ≤ R`, and
$\mathrm{covol}(\overline{E}) \cdot k \cdot 2^{[K:\mathbb{Q}] \cdot \mathrm{rk}(\overline{E})}
\le \mathrm{polydiscVolumeFactor}(K, \mathrm{rk}(\overline{E})) \cdot
R^{[K:\mathbb{Q}] \cdot \mathrm{rk}(\overline{E})}$,
then `2 * k + 1 ≤ E.smallSectionCount R`. -/
theorem two_mul_add_one_le_smallSectionCount (E : HermitianLattice K V) (hrk : 0 < E.rank)
    {R : ℝ} (hR : 0 ≤ R) {k : ℕ}
    (hvol : E.covolume * (k : ℝ) * 2 ^ (Module.finrank ℚ K * E.rank) ≤
      polydiscVolumeFactor K E.rank * R ^ (Module.finrank ℚ K * E.rank)) :
    2 * k + 1 ≤ E.smallSectionCount R := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using E.one_le_smallSectionCount hR
  · have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have _ : Nontrivial (ambientArchSpace E.metric) := E.ambientArchSpace_nontrivial hrk
    have _ : Countable E.realLattice.toAddSubgroup := (inferInstance : Countable E.realLattice)
    have _ : DiscreteTopology E.realLattice.toAddSubgroup :=
      (inferInstance : DiscreteTopology E.realLattice)
    obtain ⟨F, hfund, hF_vol⟩ := E.exists_fundamentalDomain_realLattice
    have hmeas : volume F * (k : ℝ≥0∞) * 2 ^ Module.finrank ℝ (ambientArchSpace E.metric) ≤
        volume (E.unitPolydiscBody hR : Set (ambientArchSpace E.metric)) := by
      rw [hF_vol, E.finrank_ambientArchSpace, E.volume_unitPolydiscBody hR,
        ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
        ← ENNReal.ofReal_mul E.covolume_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg E.covolume_pos.le (Nat.cast_nonneg k))]
      exact ENNReal.ofReal_le_ofReal hvol
    obtain ⟨_, hcard, _⟩ :=
      MeasureTheory.exists_finset_antipodalFree_mem_lattice_of_measure_mul_two_pow_le_measure
        hfund (fun _ hx ↦ E.neg_mem_unitPolydiscBody hR hx) (E.unitPolydiscBody hR).convex
        (E.unitPolydiscBody hR).isCompact hk hmeas
    simpa [E.ncard_inter_unitPolydiscBody_eq_smallSectionCount hR] using hcard

/-- Arithmetic Euler-characteristic lower bound on `E.logSmallSectionCount R` via van der Corput's
lattice-point theorem. -/
theorem chiHat_le_logSmallSectionCount_add (E : HermitianLattice K V) {R : ℝ} (hR : 0 < R) :
    E.chiHat ≤ E.logSmallSectionCount R +
      ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) * Real.log (2 / R) -
      Real.log (polydiscVolumeFactor K E.rank) := by
  rcases Nat.eq_zero_or_pos E.rank with h0 | hrk
  · rw [E.chiHat_of_rank_zero h0, E.logSmallSectionCount_def,
      E.smallSectionCount_of_rank_zero h0 hR.le, Nat.cast_one, Real.log_one, h0, mul_zero,
      Nat.cast_zero, zero_mul, polydiscVolumeFactor_zero, Real.log_one]
    norm_num
  · set D : ℕ := Module.finrank ℚ K * E.rank
    set V₀ : ℝ := polydiscVolumeFactor K E.rank
    have hV₀ : 0 < V₀ := polydiscVolumeFactor_pos K E.rank
    have hcov : 0 < E.covolume := E.covolume_pos
    set x : ℝ := V₀ * R ^ D / (E.covolume * 2 ^ D)
    have hx_pos : 0 < x := by positivity
    set k : ℕ := Nat.floor x
    have hkx : (k : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hvol : E.covolume * (k : ℝ) * 2 ^ D ≤ V₀ * R ^ D := by
      have h1 : E.covolume * (k : ℝ) * 2 ^ D ≤ E.covolume * x * 2 ^ D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkx hcov.le) (by positivity)
      exact h1.trans_eq (by dsimp only [x]; field_simp [hcov.ne'])
    have hvc := E.two_mul_add_one_le_smallSectionCount hrk hR.le hvol
    have hx_le_card : x ≤ (E.smallSectionCount R : ℝ) := by
      have : (2 * k + 1 : ℝ) ≤ (E.smallSectionCount R : ℝ) := by exact_mod_cast hvc
      linarith
    have hlog := Real.log_le_log hx_pos hx_le_card
    have hden_pos : 0 < E.covolume * (2 : ℝ) ^ D := by positivity
    have hnum_pos : 0 < V₀ * R ^ D := by positivity
    rw [show x = V₀ * R ^ D / (E.covolume * (2 : ℝ) ^ D) from rfl,
      Real.log_div hnum_pos.ne' hden_pos.ne', Real.log_mul hV₀.ne' (pow_pos hR D).ne',
      Real.log_mul hcov.ne' (pow_pos zero_lt_two D).ne',
      Real.log_pow, Real.log_pow, ← E.logSmallSectionCount_def, ← neg_neg (Real.log E.covolume),
      ← E.chiHat_def] at hlog
    rw [Real.log_div two_ne_zero hR.ne']
    linarith

/-- **Gillet–Soulé arithmetic degree bound via van der Corput**: for every `R > 0`,
$\widehat{\deg}(\overline{E}) \le \log\lvert S(\overline{E}, R) \rvert +
\frac{\mathrm{rk}(\overline{E})}{2} \log\lvert \Delta_K \rvert +
[K:\mathbb{Q}] \mathrm{rk}(\overline{E}) \log(2/R) -
\log\mathrm{polydiscVolumeFactor}(K, \mathrm{rk}(\overline{E}))$. -/
theorem arakelovDeg_le_logSmallSectionCount_add (E : HermitianLattice K V)
    {R : ℝ} (hR : 0 < R) :
    E.arakelovDeg ≤ E.logSmallSectionCount R +
      (E.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) +
      ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) * Real.log (2 / R) -
      Real.log (polydiscVolumeFactor K E.rank) := by
  have hchi := E.chiHat_le_logSmallSectionCount_add hR
  rw [E.arakelovDeg_def]; linarith

/-- Radius-1 specialization of `arakelovDeg_le_logSmallSectionCount_add`. -/
theorem arakelovDeg_le_logSmallSectionCount_one_add (E : HermitianLattice K V) :
    E.arakelovDeg ≤ E.logSmallSectionCount 1 +
      (E.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) +
      ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) * Real.log 2 -
      Real.log (polydiscVolumeFactor K E.rank) := by
  simpa using E.arakelovDeg_le_logSmallSectionCount_add zero_lt_one

/-- **Blichfeldt's upper bound on small sections**: if the embedded small sections
`E.archEmbed '' smallSections R` span `ambientArchSpace E.metric` over `ℝ`, then
$\lvert S(\overline{E}, R) \rvert \le d! \cdot \frac{\mathrm{vol}(P(\overline{E}, R))}
{\mathrm{covol}(\overline{E})} + d$, where $d = [K:\mathbb{Q}] \cdot \mathrm{rk}(\overline{E})$.
-/
theorem smallSectionCount_le_of_span_eq_top (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R)
    (hspan : Submodule.span ℝ
      ((fun v : E.lattice ↦ E.archEmbed (v : V)) '' E.smallSections R) = ⊤) :
    (E.smallSectionCount R : ℝ) ≤
      ((Module.finrank ℚ K * E.rank).factorial : ℝ) *
        (polydiscVolumeFactor K E.rank * R ^ (Module.finrank ℚ K * E.rank)) /
        E.covolume +
        ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have himg : ((fun v : E.lattice ↦ E.archEmbed (v : V)) '' E.smallSections R) =
      (E.realLattice : Set (ambientArchSpace E.metric)) ∩
        (E.unitPolydiscBody hR : Set (ambientArchSpace E.metric)) := by
    ext z; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, mem_realLattice]
    exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ ⟨⟨v.1, v.2, rfl⟩,
      (E.archEmbed_mem_unitPolydiscBody_iff hR v).mpr hv⟩,
      fun ⟨⟨v, hv, h⟩, hz⟩ ↦ ⟨⟨v, hv⟩, (E.archEmbed_mem_unitPolydiscBody_iff hR ⟨v,
        hv⟩).mp (h ▸ hz), h⟩⟩
  have hrank : Module.finrank ℝ (Submodule.span ℝ
      ((E.realLattice : Set (ambientArchSpace E.metric)) ∩
        (E.unitPolydiscBody hR : Set (ambientArchSpace E.metric)))) =
      Module.finrank ℝ (ambientArchSpace E.metric) := by rw [← himg, hspan, finrank_top]
  have hbl := ZLattice.card_inter_le_factorial_mul_measureReal_div_covolume_add_of_zero_mem
    E.realLattice volume (E.zero_mem_unitPolydiscBody hR) (E.unitPolydiscBody hR).convex
    (E.unitPolydiscBody hR).isBounded hrank
  rwa [Set.inter_comm, E.ncard_inter_unitPolydiscBody_eq_smallSectionCount hR,
    E.finrank_ambientArchSpace, E.volume_real_unitPolydiscBody hR,
    ← ambientVolume_def E.metric, ← E.covolume_def] at hbl

end MinkowskiAndVanDerCorput

section Witness

private lemma rat_infinitePlace_isReal (w : InfinitePlace ℚ) : w.IsReal := by
  have hsum : ∑ u : InfinitePlace ℚ, u.mult = 1 := by
    rw [InfinitePlace.sum_mult_eq, Module.finrank_self]
  have hw_le : w.mult ≤ ∑ u : InfinitePlace ℚ, u.mult :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
  rcases w.isReal_or_isComplex with hr | hc
  · exact hr
  · have hm := InfinitePlace.mult_isComplex ⟨w, hc⟩
    change w.mult = 2 at hm
    omega

private lemma rat_infinitePlace_apply (w : InfinitePlace ℚ) (q : ℚ) : w q = |q| := by
  have hw := rat_infinitePlace_isReal w
  have hq : w.embedding_of_isReal hw q = (q : ℝ) := map_ratCast (w.embedding_of_isReal hw) q
  rw [← InfinitePlace.norm_embedding_of_isReal hw q, hq, Real.norm_eq_abs]
  push_cast; rfl

private lemma mem_one_rat_iff (q : ℚ) :
    q ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ).coeToSubmodule ↔ ∃ a : ℤ, q = a := by
  rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp x.2
    exact ⟨a, by change (x : ℚ) = (a : ℚ); exact ha.symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(a : 𝓞 ℚ), map_intCast _ a⟩

private lemma rat_finTwo_lattice_mem_iff (x : Fin 2 → ℚ) :
    x ∈ ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ) |>.comapEquiv
      (LinearEquiv.finTwoArrow ℚ ℚ)).lattice ↔ ∃ a b : ℤ, x 0 = a ∧ x 1 = b := by
  simp only [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, LinearEquiv.finTwoArrow_apply, orthSum_lattice, Submodule.mem_prod,
    trivial_def, ofArakelovDivisor_lattice, ArakelovDivisor.fractionalIdeal_zero,
    Units.val_one, mem_one_rat_iff]
  exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩,
    fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩

private lemma rat_finTwo_placeNorm_sq (w : InfinitePlace ℚ) (x : Fin 2 → ℚ) :
    (((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ) |>.comapEquiv
      (LinearEquiv.finTwoArrow ℚ ℚ)).placeNorm w x) ^ 2 = (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 := by
  rw [placeNorm_comapEquiv]
  change ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).placeNorm w
      (x 0, x 1) ^ 2 = _
  rw [placeNorm_orthSum_sq, trivial_def, placeNorm_ofArakelovDivisor,
    placeNorm_ofArakelovDivisor, ArakelovDivisor.zero_archNormAt, ArakelovDivisor.zero_archNormAt,
    rat_infinitePlace_apply, rat_infinitePlace_apply]
  push_cast; rw [sq_abs, sq_abs]

/-- Non-degeneracy witness over `ℚ²`: the standard rank-2 trivial orthogonal sum lattice
satisfies `rank = 2`, `covolume = 1`, `polydiscVolumeFactor ℚ 2 = π`,
`volume (unitPolydiscBody E 1) = π`, `smallSectionCount 1 = 5`, and
`0 < logSmallSectionCount 1`. -/
private theorem exists_nondegenerate_small_section_bounds_witness :
    ∃ (E : HermitianLattice ℚ (Fin 2 → ℚ)),
      E.rank = 2 ∧ E.covolume = 1 ∧ polydiscVolumeFactor ℚ 2 = Real.pi ∧
      volume (E.unitPolydiscBody zero_le_one : Set (ambientArchSpace E.metric)) =
        ENNReal.ofReal Real.pi ∧
      E.smallSectionCount 1 = 5 ∧ 0 < E.logSmallSectionCount 1 := by
  classical
  let E : HermitianLattice ℚ (Fin 2 → ℚ) :=
    ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).comapEquiv
      (LinearEquiv.finTwoArrow ℚ ℚ)
  have hE_rk : E.rank = 2 := by rw [rank_def, Module.finrank_fin_fun]
  have hE_cov : E.covolume = 1 := by
    rw [covolume_comapEquiv, covolume_orthSum, covolume_trivial, NumberField.discr_rat]; simp
  have hpoly : polydiscVolumeFactor ℚ 2 = Real.pi := by
    have hsum := InfinitePlace.card_add_two_mul_card_eq_rank (K := ℚ)
    rw [Module.finrank_self] at hsum
    have hcp : nrComplexPlaces ℚ = 0 := by omega
    have hrp : nrRealPlaces ℚ = 1 := by omega
    rw [polydiscVolumeFactor_def, hrp, hcp, pow_one, pow_zero, mul_one,
      show ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 by norm_num,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      Real.rpow_one, mul_one, div_one]
  have hvol : volume (E.unitPolydiscBody zero_le_one : Set (ambientArchSpace E.metric)) =
      ENNReal.ofReal Real.pi := by
    rw [E.volume_unitPolydiscBody zero_le_one, hE_rk, hpoly, one_pow, mul_one]
  have hcount : E.smallSectionCount 1 = 5 := by
    let p0 : E.lattice := 0
    let p1 : E.lattice := ⟨![1, 0], (rat_finTwo_lattice_mem_iff _).mpr ⟨1, 0, by simp⟩⟩
    let p2 : E.lattice := ⟨![-1, 0], (rat_finTwo_lattice_mem_iff _).mpr ⟨-1, 0, by simp⟩⟩
    let p3 : E.lattice := ⟨![0, 1], (rat_finTwo_lattice_mem_iff _).mpr ⟨0, 1, by simp⟩⟩
    let p4 : E.lattice := ⟨![0, -1], (rat_finTwo_lattice_mem_iff _).mpr ⟨0, -1, by simp⟩⟩
    have hset : E.smallSections 1 = {p0, p1, p2, p3, p4} := by
      ext v; simp only [mem_smallSections, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hv
        obtain ⟨a, b, ha, hb⟩ := (rat_finTwo_lattice_mem_iff (v : Fin 2 → ℚ)).mp v.2
        obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
        have hsq : ((v : Fin 2 → ℚ) 0 : ℝ) ^ 2 + ((v : Fin 2 → ℚ) 1 : ℝ) ^ 2 ≤ 1 := by
          rw [← rat_finTwo_placeNorm_sq w (v : Fin 2 → ℚ)]
          nlinarith [E.placeNorm_nonneg w (v : Fin 2 → ℚ), hv w]
        have hsqZ : a ^ 2 + b ^ 2 ≤ 1 := by
          have : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 1 := by rw [ha, hb] at hsq; exact_mod_cast hsq
          exact_mod_cast this
        have ha_c : a = 0 ∨ a = 1 ∨ a = -1 := by
          have : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
          have : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
        have hb_c : b = 0 ∨ b = 1 ∨ b = -1 := by
          have : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
          have : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
        rcases ha_c with rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl
        · left; ext i; fin_cases i <;> simp [p0, ha, hb]
        · right; right; right; left; ext i; fin_cases i <;> simp [p3, ha, hb]
        · right; right; right; right; ext i; fin_cases i <;> simp [p4, ha, hb]
        · right; left; ext i; fin_cases i <;> simp [p1, ha, hb]
        · exfalso; norm_num at hsqZ
        · exfalso; norm_num at hsqZ
        · right; right; left; ext i; fin_cases i <;> simp [p2, ha, hb]
        · exfalso; norm_num at hsqZ
        · exfalso; norm_num at hsqZ
      · rintro (rfl | rfl | rfl | rfl | rfl) w
        · simp [p0]
        all_goals
          rw [← sq_le_sq₀ (E.placeNorm_nonneg w _) zero_le_one, rat_finTwo_placeNorm_sq]
          simp [p1, p2, p3, p4]
    have hcard_set : ({p0, p1, p2, p3, p4} : Set E.lattice).ncard = 5 := by
      have hp01 : p0 ≠ p1 := fun h ↦ by
        have h0 := congrFun (congrArg Subtype.val h) 0; simp [p0, p1] at h0
      have hp02 : p0 ≠ p2 := fun h ↦ by
        have h0 := congrFun (congrArg Subtype.val h) 0; simp [p0, p2] at h0
      have hp03 : p0 ≠ p3 := fun h ↦ by
        have h1 := congrFun (congrArg Subtype.val h) 1; simp [p0, p3] at h1
      have hp04 : p0 ≠ p4 := fun h ↦ by
        have h1 := congrFun (congrArg Subtype.val h) 1; simp [p0, p4] at h1
      have hp12 : p1 ≠ p2 := fun h ↦ by
        have h0 := congrFun (congrArg Subtype.val h) 0; simp [p1, p2] at h0; norm_num at h0
      have hp13 : p1 ≠ p3 := fun h ↦ by
        have h0 := congrFun (congrArg Subtype.val h) 0; simp [p1, p3] at h0
      have hp14 : p1 ≠ p4 := fun h ↦ by
        have h0 := congrFun (congrArg Subtype.val h) 0; simp [p1, p4] at h0
      have hp23 : p2 ≠ p3 := fun h ↦ by
        have h0 := congrFun (congrArg Subtype.val h) 0; simp [p2, p3] at h0
      have hp24 : p2 ≠ p4 := fun h ↦ by
        have h0 := congrFun (congrArg Subtype.val h) 0; simp [p2, p4] at h0
      have hp34 : p3 ≠ p4 := fun h ↦ by
        have h1 := congrFun (congrArg Subtype.val h) 1; simp [p3, p4] at h1; norm_num at h1
      rw [Set.ncard_insert_of_notMem (by simp [hp01, hp02, hp03, hp04]),
        Set.ncard_insert_of_notMem (by simp [hp12, hp13, hp14]),
        Set.ncard_insert_of_notMem (by simp [hp23, hp24]),
        Set.ncard_insert_of_notMem (by simp [hp34]), Set.ncard_singleton]
    rw [smallSectionCount_def, hset, hcard_set]
  have hlog_pos : 0 < E.logSmallSectionCount 1 := by
    rw [logSmallSectionCount_def, hcount]; exact Real.log_pos (by norm_num)
  exact ⟨E, hE_rk, hE_cov, hpoly, hvol, hcount, hlog_pos⟩

end Witness

end HermitianLattice

end PaperLib.AlgebraicGeometry.Hermitian


