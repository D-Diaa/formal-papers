module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.AffineJoin
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure

import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Almost-Sure Subspace–Cone Transversality on the Grassmannian and Matrix Spaces

This module proves that a random $k$-dimensional linear subspace of $\mathbb{R}^n$ drawn from the
canonical $O(n)$-invariant Grassmannian Haar probability measure
`MeasureTheory.grassmannianMeasure n k hk` (or spanned by a standard Gaussian $n \times k$ matrix,
or realized as the kernel of a generic $m \times n$ matrix) meets any scale-invariant cone
$Z \subseteq \mathbb{R}^n$ of affine Krull dimension $\mathrm{affineDim}(Z) \le n - k$ trivially at
$\{0\}$ almost surely:

1. **Closedness and Borel measurability of cone-intersection loci**: real polynomial zero loci and
   Zariski closures are closed in the Euclidean topology (`isClosed_zeroLocus_real`,
   `isClosed_zariskiClosure_real`). For any closed scale-invariant cone $Z \subseteq \mathbb{R}^n$,
   rescaling nonzero intersection vectors to the compact unit sphere proves that both the
   Grassmannian intersection locus `interConeNontrivial k Z` and the matrix cone-hitting locus
   `matrixInterConeNontrivial k Z` are closed (hence Borel measurable, and compact on the
   Grassmannian).
2. **Almost-sure Gaussian column-span and Grassmannian transversality**: for any scale-invariant
   cone $Z \subseteq \mathbb{R}^n$ with `MvPolynomial.affineDim Z + k ≤ n`, replacing $Z$ by its
   Zariski closure and inducting on $k$ via column-by-column Tonelli integration,
   `MvPolynomial.affineDim_add_submodule_le`,
   `MvPolynomial.vanishingIdeal_ne_bot_of_affineDim_lt_card`, and
   `MvPolynomial.measure_pi_setOfPred_eval_eq_zero` proves that
   `stdGaussianMatrixMeasure n k`-almost every matrix $G \in \mathbb{R}^{n \times k}$ satisfies
   $\mathrm{im}(G) \cap Z \subseteq \{0\}$. Pushing forward along `rangeProjOrStd` yields the
   Grassmannian transversality theorem `ae_grassmannianMeasure_range_inter_subset_zero` and its
   countable-family extension `ae_grassmannianMeasure_forall_range_inter_subset_zero`.
3. **Lebesgue absolute continuity and matrix kernel transversality**: mutual absolute continuity
   between `volume` and `stdGaussianMatrixMeasure`, transpose invariance of
   `stdGaussianMatrixMeasure`, and orthogonal-complement invariance
   `measurePreserving_orthComplProj` transfer transversality to Lebesgue-almost every column span
   (`ae_volume_range_inter_subset_zero`) and to the kernel of Gaussian- and Lebesgue-almost every
   matrix $A \in \mathbb{R}^{m \times n}$ whenever `MvPolynomial.affineDim Z ≤ m`
   (`ae_stdGaussianMatrixMeasure_ker_inter_subset_zero`, `ae_volume_ker_inter_subset_zero`,
   `ae_volume_forall_ker_inter_subset_zero`).
4. **Planar witnesses and sharpness (`n = 2`)**: for the coordinate axis cone
   $Z = \{(t, 0) : t \in \mathbb{R}\}$ of affine Krull dimension $1$, almost every line in
   $\mathrm{Gr}_1(\mathbb{R}^2)$ meets $Z$ only at $\{0\}$ while `interConeNontrivial 1 Z` is
   neither empty nor universal; at $k = 2$ ($1 + 2 > 2$), transversality fails for every plane in
   $\mathrm{Gr}_2(\mathbb{R}^2)$, demonstrating sharpness of the dimension threshold.

## Main declarations

- `MeasureTheory.isClosed_zeroLocus_real`, `MeasureTheory.isClosed_zariskiClosure_real`,
  `MeasureTheory.interConeNontrivial`, `MeasureTheory.interConeNontrivial_def`,
  `MeasureTheory.mem_interConeNontrivial_iff`, `MeasureTheory.notMem_interConeNontrivial_iff`,
  `MeasureTheory.interConeNontrivial_mono`, `MeasureTheory.isClosed_interConeNontrivial`,
  `MeasureTheory.isCompact_interConeNontrivial`, `MeasureTheory.measurableSet_interConeNontrivial`,
  `MeasureTheory.matrixInterConeNontrivial`, `MeasureTheory.matrixInterConeNontrivial_def`,
  `MeasureTheory.mem_matrixInterConeNontrivial_iff`,
  `MeasureTheory.range_inter_subset_zero_of_notMem_matrixInterConeNontrivial`,
  `MeasureTheory.isClosed_matrixInterConeNontrivial`,
  `MeasureTheory.measurableSet_matrixInterConeNontrivial`
- `MeasureTheory.stdGaussianMatrixMeasure_matrixInterConeNontrivial_eq_zero`,
  `MeasureTheory.ae_stdGaussianMatrixMeasure_range_inter_subset_zero`,
  `MeasureTheory.grassmannianMeasure_interConeNontrivial_eq_zero`,
  `MeasureTheory.ae_grassmannianMeasure_range_inter_subset_zero`,
  `MeasureTheory.ae_grassmannianMeasure_forall_range_inter_subset_zero`
- `MeasureTheory.volume_absolutelyContinuous_stdGaussianMatrixMeasure`,
  `MeasureTheory.stdGaussianMatrixMeasure_absolutelyContinuous_volume`,
  `MeasureTheory.measurePreserving_transpose_stdGaussianMatrixMeasure`,
  `MeasureTheory.ae_volume_range_inter_subset_zero`,
  `MeasureTheory.ae_stdGaussianMatrixMeasure_ker_inter_subset_zero`,
  `MeasureTheory.ae_volume_ker_inter_subset_zero`,
  `MeasureTheory.ae_volume_forall_ker_inter_subset_zero`
- `MeasureTheory.ae_grassmannianMeasure_two_one_xAxis_inter_subset_zero`,
  `MeasureTheory.stdCoordProj_two_one_mem_interConeNontrivial_xAxis`,
  `MeasureTheory.orthComplProjEquiv_two_one_notMem_interConeNontrivial_xAxis`,
  `MeasureTheory.not_range_inter_xAxis_subset_zero_fin_two_two`,
  `MeasureTheory.not_ae_grassmannianMeasure_two_two_xAxis_inter_subset_zero`
-/

@[expose] public section

noncomputable section

open Set Module Topology
open scoped InnerProductSpace ENNReal Matrix

namespace MeasureTheory

/-! ### 1. Closedness and Borel Measurability of Subspace–Cone Intersection Loci -/

section ConeIntersectionLoci

/-- Every real polynomial zero locus `MvPolynomial.zeroLocus ℝ I` is closed in the product
topology on `ι → ℝ`. -/
theorem isClosed_zeroLocus_real {ι : Type*} (I : Ideal (MvPolynomial ι ℝ)) :
    IsClosed (MvPolynomial.zeroLocus ℝ I) := by
  have hEq : MvPolynomial.zeroLocus ℝ I = ⋂ p ∈ (I : Set (MvPolynomial ι ℝ)),
      {x : ι → ℝ | MvPolynomial.eval x p = 0} := by
    ext x
    simp [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
  rw [hEq]
  exact isClosed_biInter fun p _ ↦ isClosed_singleton.preimage (MvPolynomial.continuous_eval p)

/-- The real Zariski closure `MvPolynomial.zariskiClosure ℝ S` of any subset `S ⊆ (ι → ℝ)` is
closed in the product topology on `ι → ℝ`. -/
theorem isClosed_zariskiClosure_real {ι : Type*} (S : Set (ι → ℝ)) :
    IsClosed (MvPolynomial.zariskiClosure ℝ S) := by
  rw [MvPolynomial.zariskiClosure_apply]
  exact isClosed_zeroLocus_real (MvPolynomial.vanishingIdeal ℝ S)

/-- The locus of rank-`k` orthogonal projections
`P ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k` whose range meets a subset
`Z ⊆ (Fin n → ℝ)` in a nonzero vector. -/
def interConeNontrivial {n : ℕ} (k : ℕ) (Z : Set (Fin n → ℝ)) :
    Set (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :=
  {P | ∃ w ∈ LinearMap.range P.1.toLinearMap, w ≠ 0 ∧ EuclideanSpace.equiv (Fin n) ℝ w ∈ Z}

/-- Definitional unfolding of `MeasureTheory.interConeNontrivial`. -/
theorem interConeNontrivial_def {n : ℕ} (k : ℕ) (Z : Set (Fin n → ℝ)) :
    interConeNontrivial k Z =
      {P | ∃ w ∈ LinearMap.range P.1.toLinearMap, w ≠ 0 ∧ EuclideanSpace.equiv (Fin n) ℝ w ∈ Z} :=
  rfl

/-- Membership characterization for `MeasureTheory.interConeNontrivial`. -/
@[simp, grind =]
theorem mem_interConeNontrivial_iff {n k : ℕ} {Z : Set (Fin n → ℝ)}
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k} :
    P ∈ interConeNontrivial k Z ↔
      ∃ w ∈ LinearMap.range P.1.toLinearMap, w ≠ 0 ∧ EuclideanSpace.equiv (Fin n) ℝ w ∈ Z :=
  Iff.rfl

/-- A projection `P` lies outside `interConeNontrivial k Z` if and only if the coordinate image of
its range intersects `Z` at most at `{0}`. -/
theorem notMem_interConeNontrivial_iff {n k : ℕ} {Z : Set (Fin n → ℝ)}
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k} :
    P ∉ interConeNontrivial k Z ↔
      ((EuclideanSpace.equiv (Fin n) ℝ) ''
        (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin n)))) ∩ Z ⊆ {0} := by
  constructor
  · rintro hP _ ⟨⟨w, hw, rfl⟩, hwZ⟩
    by_contra hne
    have hw0 : w ≠ 0 := fun h0 ↦ hne (by simp [h0])
    exact hP ⟨w, hw, hw0, hwZ⟩
  · rintro hsub ⟨w, hw, hw0, hwZ⟩
    have hmem : EuclideanSpace.equiv (Fin n) ℝ w ∈ ({0} : Set (Fin n → ℝ)) :=
      hsub ⟨⟨w, hw, rfl⟩, hwZ⟩
    exact hw0 ((EuclideanSpace.equiv (Fin n) ℝ).injective (by simpa using hmem))

/-- `interConeNontrivial k` is monotone in the cone `Z`. -/
theorem interConeNontrivial_mono {n k : ℕ} {Z₁ Z₂ : Set (Fin n → ℝ)} (hZ : Z₁ ⊆ Z₂) :
    interConeNontrivial k Z₁ ⊆ interConeNontrivial k Z₂ := by
  rintro P ⟨w, hw, hw0, hwZ⟩
  exact ⟨w, hw, hw0, hZ hwZ⟩

/-- For any closed scale-invariant cone `Z ⊆ (Fin n → ℝ)`, the Grassmannian intersection locus
`interConeNontrivial k Z` is closed. -/
theorem isClosed_interConeNontrivial {n k : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ_closed : IsClosed Z) (hZ_cone : MvPolynomial.IsScaleInvariantCone ℝ Z) :
    IsClosed (interConeNontrivial k Z) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let C : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k × S) :=
    {p | p.1.1 p.2.1 = p.2.1 ∧ EuclideanSpace.equiv (Fin n) ℝ p.2.1 ∈ Z}
  have hC : IsClosed C := by
    have hcont_eval : Continuous fun p : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k × S ↦
        p.1.1 p.2.1 :=
      (continuous_subtype_val.comp continuous_fst).clm_apply
        (continuous_subtype_val.comp continuous_snd)
    have h1 : IsClosed {p : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k × S |
        p.1.1 p.2.1 = p.2.1} :=
      isClosed_eq hcont_eval (continuous_subtype_val.comp continuous_snd)
    have h2 : IsClosed {p : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k × S |
        EuclideanSpace.equiv (Fin n) ℝ p.2.1 ∈ Z} :=
      hZ_closed.preimage
        ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp
          (continuous_subtype_val.comp continuous_snd))
    exact h1.inter h2
  have hEq : interConeNontrivial k Z = Prod.fst '' C := by
    ext P; constructor
    · rintro ⟨w, ⟨x, hx⟩, hw0, hwZ⟩
      have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
      have huS : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hnorm
      have hPw : P.1 w = w := by
        change P.1.toLinearMap w = w
        rw [← hx]
        exact congr($(P.2.2.1.eq) x)
      refine ⟨(P, ⟨u, huS⟩), ⟨?_, ?_⟩, rfl⟩
      · simp only [u, map_smul, hPw]
      · simpa [u] using hZ_cone ‖w‖⁻¹ (EuclideanSpace.equiv (Fin n) ℝ w) hwZ
    · rintro ⟨⟨P', ⟨u, huS⟩⟩, ⟨hPu, huZ⟩, rfl⟩
      have hu0 : u ≠ 0 := by
        intro h0
        simp [S, h0] at huS
      exact ⟨u, ⟨u, hPu⟩, hu0, huZ⟩
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ hC

/-- For any closed scale-invariant cone `Z ⊆ (Fin n → ℝ)`, the Grassmannian intersection locus
`interConeNontrivial k Z` is compact. -/
theorem isCompact_interConeNontrivial {n k : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ_closed : IsClosed Z) (hZ_cone : MvPolynomial.IsScaleInvariantCone ℝ Z) :
    IsCompact (interConeNontrivial k Z) := by
  have : CompactSpace (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :=
    isCompact_iff_compactSpace.mp isCompact_projectionGrassmannian
  exact (isClosed_interConeNontrivial hZ_closed hZ_cone).isCompact

/-- For any closed scale-invariant cone `Z ⊆ (Fin n → ℝ)`, the Grassmannian intersection locus
`interConeNontrivial k Z` is Borel measurable. -/
theorem measurableSet_interConeNontrivial {n k : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ_closed : IsClosed Z) (hZ_cone : MvPolynomial.IsScaleInvariantCone ℝ Z) :
    MeasurableSet (interConeNontrivial k Z) :=
  (isClosed_interConeNontrivial hZ_closed hZ_cone).measurableSet

/-- The locus of real `n × k` matrices `G` sending some nonzero vector `u : Fin k → ℝ` into
`Z ⊆ (Fin n → ℝ)`. -/
def matrixInterConeNontrivial {n : ℕ} (k : ℕ) (Z : Set (Fin n → ℝ)) :
    Set (Matrix (Fin n) (Fin k) ℝ) :=
  {G | ∃ u : Fin k → ℝ, u ≠ 0 ∧ G *ᵥ u ∈ Z}

/-- Definitional unfolding of `MeasureTheory.matrixInterConeNontrivial`. -/
theorem matrixInterConeNontrivial_def {n : ℕ} (k : ℕ) (Z : Set (Fin n → ℝ)) :
    matrixInterConeNontrivial k Z = {G | ∃ u : Fin k → ℝ, u ≠ 0 ∧ G *ᵥ u ∈ Z} :=
  rfl

/-- Membership characterization for `MeasureTheory.matrixInterConeNontrivial`. -/
@[simp, grind =]
theorem mem_matrixInterConeNontrivial_iff {n k : ℕ} {Z : Set (Fin n → ℝ)}
    {G : Matrix (Fin n) (Fin k) ℝ} :
    G ∈ matrixInterConeNontrivial k Z ↔ ∃ u : Fin k → ℝ, u ≠ 0 ∧ G *ᵥ u ∈ Z :=
  Iff.rfl

/-- If `G ∉ matrixInterConeNontrivial k Z`, then the column span of `G` meets `Z` only at `{0}`. -/
theorem range_inter_subset_zero_of_notMem_matrixInterConeNontrivial {n k : ℕ}
    {Z : Set (Fin n → ℝ)} {G : Matrix (Fin n) (Fin k) ℝ}
    (hG : G ∉ matrixInterConeNontrivial k Z) :
    ((LinearMap.range G.mulVecLin : Set (Fin n → ℝ)) ∩ Z) ⊆ {0} := by
  rintro _ ⟨⟨u, rfl⟩, huZ⟩
  by_cases hu : u = 0
  · simp [hu]
  · exact (hG ⟨u, hu, huZ⟩).elim

/-- For any closed scale-invariant cone `Z ⊆ (Fin n → ℝ)`, `matrixInterConeNontrivial k Z` is
closed in `Matrix (Fin n) (Fin k) ℝ`. -/
theorem isClosed_matrixInterConeNontrivial {n k : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ_closed : IsClosed Z) (hZ_cone : MvPolynomial.IsScaleInvariantCone ℝ Z) :
    IsClosed (matrixInterConeNontrivial k Z) := by
  let S := Metric.sphere (0 : Fin k → ℝ) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let C : Set (Matrix (Fin n) (Fin k) ℝ × S) := {p | p.1 *ᵥ p.2.1 ∈ Z}
  have hcont_mulVec : Continuous fun p : Matrix (Fin n) (Fin k) ℝ × S ↦ p.1 *ᵥ p.2.1 := by
    have hbase : Continuous fun p : Matrix (Fin n) (Fin k) ℝ × (Fin k → ℝ) ↦ p.1 *ᵥ p.2 := by
      refine continuous_pi fun i ↦ ?_
      change Continuous fun p : Matrix (Fin n) (Fin k) ℝ × (Fin k → ℝ) ↦
        ∑ j : Fin k, p.1 i j * p.2 j
      fun_prop
    exact hbase.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hC : IsClosed C := hZ_closed.preimage hcont_mulVec
  have hEq : matrixInterConeNontrivial k Z = Prod.fst '' C := by
    ext G; constructor
    · rintro ⟨u, hu0, huZ⟩
      have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
      let v : Fin k → ℝ := ‖u‖⁻¹ • u
      have hvS : v ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, v, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hnorm
      refine ⟨(G, ⟨v, hvS⟩), ?_, rfl⟩
      change G *ᵥ v ∈ Z
      simpa [v, Matrix.mulVec_smul] using hZ_cone ‖u‖⁻¹ (G *ᵥ u) huZ
    · rintro ⟨⟨G', ⟨v, hvS⟩⟩, hvZ, rfl⟩
      have hv0 : v ≠ 0 := by
        intro h0
        simp [S, h0] at hvS
      exact ⟨v, hv0, hvZ⟩
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ hC

/-- For any closed scale-invariant cone `Z ⊆ (Fin n → ℝ)`, `matrixInterConeNontrivial k Z` is
Borel measurable. -/
theorem measurableSet_matrixInterConeNontrivial {n k : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ_closed : IsClosed Z) (hZ_cone : MvPolynomial.IsScaleInvariantCone ℝ Z) :
    MeasurableSet (matrixInterConeNontrivial k Z) :=
  (isClosed_matrixInterConeNontrivial hZ_closed hZ_cone).measurableSet

end ConeIntersectionLoci

/-! ### 2. Almost-Sure Gaussian Matrix and Grassmannian Subspace–Cone Transversality -/

section Transversality

private def prependColEquiv (n k : ℕ) :
    (Fin n → ℝ) × Matrix (Fin n) (Fin k) ℝ ≃ᵐ Matrix (Fin n) (Fin (k + 1)) ℝ where
  toFun p := Matrix.of fun i j ↦ Fin.cons (α := fun _ ↦ ℝ) (p.1 i) (p.2 i) j
  invFun G := (fun i ↦ G i 0, Matrix.of fun i j ↦ G i j.succ)
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv G := by
    ext i j
    refine Fin.cases ?_ ?_ j <;> simp
  measurable_toFun := by
    rw [Matrix.measurable_iff]
    intro i j
    refine Fin.cases ?_ ?_ j
    · simpa [Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
    · intro r
      simpa [Function.comp_def] using
        (Matrix.measurable_apply (i := i) (j := r)).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := 0)).prodMk
      (Matrix.measurable_iff.mpr fun i r ↦ Matrix.measurable_apply (i := i) (j := r.succ))

private lemma prependColEquiv_mulVec {n k : ℕ} (v : Fin n → ℝ) (G : Matrix (Fin n) (Fin k) ℝ)
    (u : Fin (k + 1) → ℝ) :
    prependColEquiv n k (v, G) *ᵥ u = u 0 • v + G *ᵥ (u ∘ Fin.succ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, prependColEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma measurePreserving_prependColEquiv (n k : ℕ) :
    MeasurePreserving (prependColEquiv n k)
      ((Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1).prod
        (stdGaussianMatrixMeasure n k))
      (stdGaussianMatrixMeasure n (k + 1)) := by
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let eFin : (Fin n → ℝ) × (Fin n × Fin k → ℝ) ≃ᵐ (Fin n × Fin (k + 1) → ℝ) :=
    { toFun := fun p q ↦ Fin.cons (α := fun _ ↦ ℝ) (p.1 q.1) (fun r ↦ p.2 (q.1, r)) q.2
      invFun := fun f ↦ (fun i ↦ f (i, 0), fun q ↦ f (q.1, q.2.succ))
      left_inv := fun p ↦ by
        ext i
        · simp
        · simp
      right_inv := fun f ↦ by
        ext ⟨i, j⟩
        refine Fin.cases ?_ ?_ j <;> simp
      measurable_toFun := by
        refine measurable_pi_iff.mpr fun ⟨i, j⟩ ↦ ?_
        refine Fin.cases ?_ ?_ j
        · simpa [Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
        · intro r
          simpa [Function.comp_def] using (measurable_pi_apply (i, r)).comp measurable_snd
      measurable_invFun :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, 0)).prodMk
          (measurable_pi_iff.mpr fun ⟨i, r⟩ ↦ measurable_pi_apply (i, r.succ)) }
  have hpi : ((Measure.pi fun _ : Fin n ↦ γ).prod (Measure.pi fun _ : Fin n × Fin k ↦ γ)).map eFin =
      Measure.pi fun _ : Fin n × Fin (k + 1) ↦ γ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply eFin.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eFin ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun i : Fin n ↦ s (i, 0)) ×ˢ
          (Set.univ.pi fun q : Fin n × Fin k ↦ s (q.1, q.2.succ)) := by
      ext ⟨v, f⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
        Prod.forall, eFin, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h ↦ ⟨fun i ↦ by simpa using h i 0, fun i r ↦ by simpa using h i r.succ⟩,
        fun ⟨h0, hsuc⟩ i j ↦ Fin.cases (by simpa using h0 i) (fun r ↦ by simpa using hsuc i r) j⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    conv_rhs => rw [Fintype.prod_prod_type]
    simp_rw [Fin.prod_univ_succ]
    rw [Finset.prod_mul_distrib, Fintype.prod_prod_type]
  let mkMat (m : ℕ) : (Fin n × Fin m → ℝ) → Matrix (Fin n) (Fin m) ℝ :=
    fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have hmk_meas (m : ℕ) : Measurable (mkMat m) := by
    rw [Matrix.measurable_iff]; intro i j; exact measurable_pi_apply (i, j)
  refine ⟨(prependColEquiv n k).measurable, ?_⟩
  rw [stdGaussianMatrixMeasure_def, stdGaussianMatrixMeasure_def, ← hpi,
    Measure.map_map (hmk_meas (k + 1)) eFin.measurable]
  have hprod : (Measure.pi fun _ : Fin n ↦ γ).prod
        ((Measure.pi fun _ : Fin n × Fin k ↦ γ).map (mkMat k)) =
      ((Measure.pi fun _ : Fin n ↦ γ).prod (Measure.pi fun _ : Fin n × Fin k ↦ γ)).map
        (Prod.map id (mkMat k)) := by
    rw [← Measure.map_id (μ := Measure.pi fun _ : Fin n ↦ γ),
      Measure.map_prod_map _ _ measurable_id (hmk_meas k)]
    simp
  rw [hprod, Measure.map_map (prependColEquiv n k).measurable (measurable_id.prodMap (hmk_meas k))]
  congr 1

/-- **Gaussian matrix cone-avoidance theorem**: for any closed scale-invariant cone
`Z ⊆ (Fin n → ℝ)` with `MvPolynomial.affineDim Z + k ≤ n`, the locus
`matrixInterConeNontrivial k Z` is null under `stdGaussianMatrixMeasure n k`. -/
theorem stdGaussianMatrixMeasure_matrixInterConeNontrivial_eq_zero {n : ℕ} :
    ∀ {k : ℕ} {Z : Set (Fin n → ℝ)},
      IsClosed Z → MvPolynomial.IsScaleInvariantCone ℝ Z →
      MvPolynomial.affineDim Z + k ≤ n →
      stdGaussianMatrixMeasure n k (matrixInterConeNontrivial k Z) = 0
  | 0, Z, _, _, _ => by
    have hempty : matrixInterConeNontrivial 0 Z = ∅ := by
      ext G
      simp only [mem_matrixInterConeNontrivial_iff, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro u hu
      exact (hu (Subsingleton.elim u 0)).elim
    rw [hempty, measure_empty]
  | k + 1, Z, hZ_closed, hZ_cone, hdim => by
    have ih := stdGaussianMatrixMeasure_matrixInterConeNontrivial_eq_zero (n := n) (k := k)
      hZ_closed hZ_cone (by omega)
    let γn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1
    let μk : Measure (Matrix (Fin n) (Fin k) ℝ) := stdGaussianMatrixMeasure n k
    have hmp := measurePreserving_prependColEquiv n k
    have hB_meas : MeasurableSet (matrixInterConeNontrivial (k + 1) Z) :=
      measurableSet_matrixInterConeNontrivial hZ_closed hZ_cone
    rw [← hmp.measure_preimage hB_meas.nullMeasurableSet]
    set T := prependColEquiv n k ⁻¹' matrixInterConeNontrivial (k + 1) Z
    have hT_meas : MeasurableSet T := (prependColEquiv n k).measurable hB_meas
    rw [Measure.prod_apply_symm hT_meas]
    have hae_slice :
        (fun G : Matrix (Fin n) (Fin k) ℝ ↦ γn ((fun v ↦ (v, G)) ⁻¹' T)) =ᵐ[μk] 0 := by
      have hae_good : ∀ᵐ G ∂μk, G ∉ matrixInterConeNontrivial k Z :=
        compl_mem_ae_iff.mpr ih
      filter_upwards [hae_good] with G hG
      let W : Submodule ℝ (Fin n → ℝ) := LinearMap.range G.mulVecLin
      let S : Set (Fin n → ℝ) := {z | ∃ a ∈ Z, ∃ w ∈ W, z = a + w}
      have hW_dim : Module.finrank ℝ W ≤ k := by
        have hle := LinearMap.finrank_range_le G.mulVecLin
        simpa [W] using hle
      have hS_dim : MvPolynomial.affineDim S < Fintype.card (Fin n) := by
        have hle : MvPolynomial.affineDim S ≤ MvPolynomial.affineDim Z + Module.finrank ℝ W :=
          MvPolynomial.affineDim_add_submodule_le Z W
        rw [Fintype.card_fin]
        omega
      have hvan_ne : MvPolynomial.vanishingIdeal ℝ S ≠ ⊥ :=
        MvPolynomial.vanishingIdeal_ne_bot_of_affineDim_lt_card hS_dim
      obtain ⟨p, hp_mem, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hvan_ne
      have hslice_sub :
          ((fun v ↦ (v, G)) ⁻¹' T) ⊆ {v : Fin n → ℝ | MvPolynomial.eval v p = 0} := by
        intro v hv
        rcases hv with ⟨u, hu0, huZ⟩
        rw [prependColEquiv_mulVec] at huZ
        by_cases h0 : u 0 = 0
        · have hu_tail : u ∘ Fin.succ ≠ 0 := by
            intro htail
            apply hu0
            ext j
            refine Fin.cases h0 (fun r ↦ ?_) j
            exact congrFun htail r
          have hmem : G *ᵥ (u ∘ Fin.succ) ∈ Z := by simpa [h0] using huZ
          exact (hG ⟨u ∘ Fin.succ, hu_tail, hmem⟩).elim
        · have hvS : v ∈ S := by
            refine ⟨(u 0)⁻¹ • (u 0 • v + G *ᵥ (u ∘ Fin.succ)), hZ_cone (u 0)⁻¹ _ huZ,
              G *ᵥ (-((u 0)⁻¹ • (u ∘ Fin.succ))), ⟨-((u 0)⁻¹ • (u ∘ Fin.succ)), rfl⟩, ?_⟩
            rw [smul_add, inv_smul_smul₀ h0, Matrix.mulVec_neg, Matrix.mulVec_smul,
              add_assoc, add_neg_cancel, add_zero]
          simpa [MvPolynomial.aeval_eq_eval] using
            MvPolynomial.mem_vanishingIdeal_iff.mp hp_mem v hvS
      have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
      exact measure_mono_null hslice_sub
        (MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ p hp_ne)
    rw [lintegral_congr_ae hae_slice]
    simp

/-- **Almost-sure Gaussian column-span transversality**: for any scale-invariant cone
`Z ⊆ (Fin n → ℝ)` with `MvPolynomial.affineDim Z + k ≤ n`, `stdGaussianMatrixMeasure n k`-almost
every matrix `G : Matrix (Fin n) (Fin k) ℝ` has column span intersecting `Z` only at `{0}`. -/
theorem ae_stdGaussianMatrixMeasure_range_inter_subset_zero {n k : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ : MvPolynomial.IsScaleInvariantCone ℝ Z) (hdim : MvPolynomial.affineDim Z + k ≤ n) :
    ∀ᵐ G ∂stdGaussianMatrixMeasure n k,
      ((LinearMap.range G.mulVecLin : Set (Fin n → ℝ)) ∩ Z) ⊆ {0} := by
  let Z' := MvPolynomial.zariskiClosure ℝ Z
  have hZ'_closed : IsClosed Z' := isClosed_zariskiClosure_real Z
  have hZ'_cone : MvPolynomial.IsScaleInvariantCone ℝ Z' :=
    MvPolynomial.isScaleInvariantCone_zariskiClosure hZ
  have hZ'_dim : MvPolynomial.affineDim Z' + k ≤ n := by
    simpa [Z', MvPolynomial.affineDim_zariskiClosure] using hdim
  have hnull := stdGaussianMatrixMeasure_matrixInterConeNontrivial_eq_zero
    hZ'_closed hZ'_cone hZ'_dim
  filter_upwards [compl_mem_ae_iff.mpr hnull] with G hG
  have hsub := range_inter_subset_zero_of_notMem_matrixInterConeNontrivial hG
  exact (Set.inter_subset_inter_right _ ((MvPolynomial.zariskiClosure ℝ).le_closure Z)).trans hsub

/-- **Nullity of the Grassmannian cone-intersection locus**: for any scale-invariant cone
`Z ⊆ (Fin n → ℝ)` with `MvPolynomial.affineDim Z + k ≤ n`, `interConeNontrivial k Z` has
`grassmannianMeasure n k hk`-measure zero. -/
theorem grassmannianMeasure_interConeNontrivial_eq_zero {n k : ℕ} (hk : k ≤ n)
    {Z : Set (Fin n → ℝ)} (hZ : MvPolynomial.IsScaleInvariantCone ℝ Z)
    (hdim : MvPolynomial.affineDim Z + k ≤ n) :
    grassmannianMeasure n k hk (interConeNontrivial k Z) = 0 := by
  let Z' := MvPolynomial.zariskiClosure ℝ Z
  have hZ'_closed : IsClosed Z' := isClosed_zariskiClosure_real Z
  have hZ'_cone : MvPolynomial.IsScaleInvariantCone ℝ Z' :=
    MvPolynomial.isScaleInvariantCone_zariskiClosure hZ
  have hZ'_dim : MvPolynomial.affineDim Z' + k ≤ n := by
    simpa [Z', MvPolynomial.affineDim_zariskiClosure] using hdim
  have hmeas : MeasurableSet (interConeNontrivial k Z') :=
    measurableSet_interConeNontrivial hZ'_closed hZ'_cone
  have hnull' : grassmannianMeasure n k hk (interConeNontrivial k Z') = 0 := by
    rw [← map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure n k hk,
      Measure.map_apply (measurable_rangeProjOrStd n k hk) hmeas]
    refine compl_mem_ae_iff.mp ?_
    filter_upwards [ae_finrank_range_stdGaussianMatrixMeasure n k hk,
      ae_stdGaussianMatrixMeasure_range_inter_subset_zero hZ'_cone hZ'_dim] with G hG_rank hG_int
    change rangeProjOrStd n k hk G ∉ interConeNontrivial k Z'
    rw [notMem_interConeNontrivial_iff]
    have hrange : LinearMap.range (rangeProjOrStd n k hk G).1.toLinearMap =
        LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin) := by
      rw [coe_rangeProjOrStd_of_finrank_eq hk hG_rank, Submodule.range_starProjection]
    have himg : (EuclideanSpace.equiv (Fin n) ℝ) ''
        (LinearMap.range (rangeProjOrStd n k hk G).1.toLinearMap :
          Set (EuclideanSpace ℝ (Fin n))) =
        (LinearMap.range G.mulVecLin : Set (Fin n → ℝ)) := by
      rw [hrange]
      ext v; constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (G *ᵥ u), ⟨u, rfl⟩, rfl⟩
    rwa [himg]
  exact measure_mono_null
    (interConeNontrivial_mono ((MvPolynomial.zariskiClosure ℝ).le_closure Z)) hnull'

/-- **Almost-sure Grassmannian subspace–cone transversality**: for `k ≤ n` and any
scale-invariant cone `Z ⊆ (Fin n → ℝ)` with `MvPolynomial.affineDim Z + k ≤ n`,
`grassmannianMeasure n k hk`-almost every `k`-plane projection `P` has range meeting `Z` only at
`{0}`. -/
theorem ae_grassmannianMeasure_range_inter_subset_zero {n k : ℕ} (hk : k ≤ n)
    {Z : Set (Fin n → ℝ)} (hZ : MvPolynomial.IsScaleInvariantCone ℝ Z)
    (hdim : MvPolynomial.affineDim Z + k ≤ n) :
    ∀ᵐ P ∂grassmannianMeasure n k hk,
      ((EuclideanSpace.equiv (Fin n) ℝ) ''
        (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin n)))) ∩ Z ⊆ {0} := by
  have hae : ∀ᵐ P ∂grassmannianMeasure n k hk, P ∉ interConeNontrivial k Z :=
    compl_mem_ae_iff.mpr (grassmannianMeasure_interConeNontrivial_eq_zero hk hZ hdim)
  filter_upwards [hae] with P hP
  exact notMem_interConeNontrivial_iff.mp hP

/-- **Countable-family Grassmannian subspace–cone transversality**: for any countable family of
scale-invariant cones `(Z i)` in `Fin n → ℝ` each satisfying `MvPolynomial.affineDim (Z i) + k ≤ n`,
`grassmannianMeasure n k hk`-almost every `k`-plane projection `P` simultaneously meets every `Z i`
only at `{0}`. -/
theorem ae_grassmannianMeasure_forall_range_inter_subset_zero {n k : ℕ} (hk : k ≤ n)
    {ι : Type*} [Countable ι] (Z : ι → Set (Fin n → ℝ))
    (hZ : ∀ i, MvPolynomial.IsScaleInvariantCone ℝ (Z i))
    (hdim : ∀ i, MvPolynomial.affineDim (Z i) + k ≤ n) :
    ∀ᵐ P ∂grassmannianMeasure n k hk,
      ∀ i, ((EuclideanSpace.equiv (Fin n) ℝ) ''
        (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin n)))) ∩ Z i ⊆ {0} :=
  ae_all_iff.mpr fun i ↦ ae_grassmannianMeasure_range_inter_subset_zero hk (hZ i) (hdim i)

end Transversality

/-! ### 3. Lebesgue Absolute Continuity and Matrix Kernel Transversality -/

section MatrixVolumeAndKernel

/-- Product Lebesgue measure on `Matrix (Fin n) (Fin k) ℝ` is absolutely continuous with respect to
`stdGaussianMatrixMeasure n k`. -/
theorem volume_absolutelyContinuous_stdGaussianMatrixMeasure (n k : ℕ) :
    (volume : Measure (Matrix (Fin n) (Fin k) ℝ)) ≪ stdGaussianMatrixMeasure n k := by
  rw [stdGaussianMatrixMeasure_eq_withDensity n k]
  let w : Matrix (Fin n) (Fin k) ℝ → ℝ := fun G ↦
    (2 * Real.pi) ^ (-((n * k : ℕ) : ℝ) / 2) *
      Real.exp (-(∑ i : Fin n, ∑ j : Fin k, (G i j) ^ 2) / 2)
  have hw_cont : Continuous w := by
    dsimp only [w]
    fun_prop
  have hw_pos : ∀ G, 0 < w G := fun G ↦ by
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    exact mul_pos (Real.rpow_pos_of_pos hpi _) (Real.exp_pos _)
  exact absolutelyContinuous_withDensity_ofReal hw_cont.measurable.aemeasurable
    (Filter.Eventually.of_forall hw_pos)

/-- `stdGaussianMatrixMeasure n k` is absolutely continuous with respect to product Lebesgue
measure on `Matrix (Fin n) (Fin k) ℝ`. -/
theorem stdGaussianMatrixMeasure_absolutelyContinuous_volume (n k : ℕ) :
    stdGaussianMatrixMeasure n k ≪ (volume : Measure (Matrix (Fin n) (Fin k) ℝ)) := by
  rw [stdGaussianMatrixMeasure_eq_withDensity n k]
  exact withDensity_absolutelyContinuous _ _

/-- Matrix transposition preserves the standard Gaussian matrix measure, carrying
`stdGaussianMatrixMeasure m n` to `stdGaussianMatrixMeasure n m`. -/
theorem measurePreserving_transpose_stdGaussianMatrixMeasure (m n : ℕ) :
    MeasurePreserving (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ)
      (stdGaussianMatrixMeasure m n) (stdGaussianMatrixMeasure n m) := by
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let eSwap : (Fin m × Fin n → ℝ) ≃ᵐ (Fin n × Fin m → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin m ↦ ℝ) (Equiv.prodComm (Fin m) (Fin n))
  have hpi : (Measure.pi fun _ : Fin m × Fin n ↦ γ).map eSwap =
      Measure.pi fun _ : Fin n × Fin m ↦ γ :=
    (measurePreserving_piCongrLeft (fun _ : Fin n × Fin m ↦ γ)
      (Equiv.prodComm (Fin m) (Fin n))).map_eq
  let mkMat (r c : ℕ) : (Fin r × Fin c → ℝ) → Matrix (Fin r) (Fin c) ℝ :=
    fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have hmk_meas (r c : ℕ) : Measurable (mkMat r c) := by
    rw [Matrix.measurable_iff]; intro i j; exact measurable_pi_apply (i, j)
  have ht_meas :
      Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
    continuous_id.matrix_transpose.measurable
  refine ⟨ht_meas, ?_⟩
  rw [stdGaussianMatrixMeasure_def, stdGaussianMatrixMeasure_def, ← hpi,
    Measure.map_map ht_meas (hmk_meas m n), Measure.map_map (hmk_meas n m) eSwap.measurable]
  congr 1

/-- **Lebesgue-almost-sure column-span transversality**: for any scale-invariant cone
`Z ⊆ (Fin n → ℝ)` with `MvPolynomial.affineDim Z + k ≤ n`, `volume`-almost every matrix
`G : Matrix (Fin n) (Fin k) ℝ` has column span intersecting `Z` only at `{0}`. -/
theorem ae_volume_range_inter_subset_zero {n k : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ : MvPolynomial.IsScaleInvariantCone ℝ Z) (hdim : MvPolynomial.affineDim Z + k ≤ n) :
    ∀ᵐ G ∂(volume : Measure (Matrix (Fin n) (Fin k) ℝ)),
      ((LinearMap.range G.mulVecLin : Set (Fin n → ℝ)) ∩ Z) ⊆ {0} :=
  (volume_absolutelyContinuous_stdGaussianMatrixMeasure n k).ae_le
    (ae_stdGaussianMatrixMeasure_range_inter_subset_zero hZ hdim)

private lemma ker_mulVecLin_eq_image_orthogonal_range_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (LinearMap.ker A.mulVecLin : Set (Fin n → ℝ)) =
      (EuclideanSpace.equiv (Fin n) ℝ) ''
        ((LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
          Aᵀ.mulVecLin))ᗮ : Set (EuclideanSpace ℝ (Fin n))) := by
  ext v; constructor
  · intro hv
    refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm v, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    change ⟪WithLp.toLp 2 (Aᵀ *ᵥ u), WithLp.toLp 2 v⟫_ℝ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    have hAv : A *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    calc v ⬝ᵥ (Aᵀ *ᵥ u) = (v ᵥ* Aᵀ) ⬝ᵥ u := Matrix.dotProduct_mulVec v Aᵀ u
      _ = (A *ᵥ v) ⬝ᵥ u := by rw [Matrix.vecMul_transpose]
      _ = 0 := by rw [hAv, zero_dotProduct]
  · rintro ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    have hinner := (Submodule.mem_orthogonal _ w).mp hw
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Aᵀ *ᵥ Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
    change ⟪WithLp.toLp 2 (Aᵀ *ᵥ Pi.single i 1), w⟫_ℝ = 0 at hinner
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [star_trivial] at hinner
    have hdot : (A *ᵥ w.ofLp) ⬝ᵥ Pi.single i (1 : ℝ) = 0 := by
      calc (A *ᵥ w.ofLp) ⬝ᵥ Pi.single i (1 : ℝ)
          = (w.ofLp ᵥ* Aᵀ) ⬝ᵥ Pi.single i (1 : ℝ) := by rw [Matrix.vecMul_transpose]
        _ = w.ofLp ⬝ᵥ (Aᵀ *ᵥ Pi.single i (1 : ℝ)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = 0 := hinner
    change (A *ᵥ w.ofLp) i = 0
    simpa [dotProduct_single] using hdot

/-- **Gaussian-almost-sure matrix kernel transversality**: for any `m, n : ℕ` and any
scale-invariant cone `Z ⊆ (Fin n → ℝ)` with `MvPolynomial.affineDim Z ≤ m`,
`stdGaussianMatrixMeasure m n`-almost every `m × n` matrix `A` has kernel intersecting `Z` only at
`{0}`. -/
theorem ae_stdGaussianMatrixMeasure_ker_inter_subset_zero {m n : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ : MvPolynomial.IsScaleInvariantCone ℝ Z) (hdim : MvPolynomial.affineDim Z ≤ m) :
    ∀ᵐ A ∂stdGaussianMatrixMeasure m n,
      ((LinearMap.ker A.mulVecLin : Set (Fin n → ℝ)) ∩ Z) ⊆ {0} := by
  by_cases hm : m ≤ n
  · let Z' := MvPolynomial.zariskiClosure ℝ Z
    have hZ'_closed : IsClosed Z' := isClosed_zariskiClosure_real Z
    have hZ'_cone : MvPolynomial.IsScaleInvariantCone ℝ Z' :=
      MvPolynomial.isScaleInvariantCone_zariskiClosure hZ
    have hZ'_dim : MvPolynomial.affineDim Z' + (n - m) ≤ n := by
      rw [MvPolynomial.affineDim_zariskiClosure]; omega
    let φ : Matrix (Fin m) (Fin n) ℝ →
        projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - m) :=
      fun A ↦ orthComplProjEquiv n m hm (rangeProjOrStd n m hm Aᵀ)
    have ht_meas :
        Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
      continuous_id.matrix_transpose.measurable
    have hφ_meas : Measurable φ :=
      (orthComplProjEquiv n m hm).continuous.measurable.comp
        ((measurable_rangeProjOrStd n m hm).comp ht_meas)
    have hφ_map : (stdGaussianMatrixMeasure m n).map φ =
        grassmannianMeasure n (n - m) (Nat.sub_le n m) := by
      change (stdGaussianMatrixMeasure m n).map
          (orthComplProjEquiv n m hm ∘ rangeProjOrStd n m hm ∘ Matrix.transpose) = _
      rw [← Measure.map_map (orthComplProjEquiv n m hm).continuous.measurable
            ((measurable_rangeProjOrStd n m hm).comp ht_meas),
        ← Measure.map_map (measurable_rangeProjOrStd n m hm) ht_meas,
        (measurePreserving_transpose_stdGaussianMatrixMeasure m n).map_eq,
        map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure n m hm,
        (measurePreserving_orthComplProj n m hm).map_eq]
    have hae_avoid : ∀ᵐ A ∂stdGaussianMatrixMeasure m n,
        φ A ∉ interConeNontrivial (n - m) Z' := by
      have hmeas := measurableSet_interConeNontrivial (k := n - m) hZ'_closed hZ'_cone
      have hnull : (stdGaussianMatrixMeasure m n) (φ ⁻¹' interConeNontrivial (n - m) Z') = 0 := by
        rw [← Measure.map_apply hφ_meas hmeas, hφ_map]
        exact grassmannianMeasure_interConeNontrivial_eq_zero (Nat.sub_le n m) hZ'_cone hZ'_dim
      exact compl_mem_ae_iff.mpr hnull
    have hae_rank : ∀ᵐ A ∂stdGaussianMatrixMeasure m n,
        Module.finrank ℝ
          (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ Aᵀ.mulVecLin)) =
          m :=
      (measurePreserving_transpose_stdGaussianMatrixMeasure m n).quasiMeasurePreserving.ae
        (ae_finrank_range_stdGaussianMatrixMeasure n m hm)
    filter_upwards [hae_rank, hae_avoid] with A hrank havoid
    have hrange_φ : LinearMap.range (φ A).1.toLinearMap =
        (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ Aᵀ.mulVecLin))ᗮ := by
      change LinearMap.range (rangeProjOrStd n m hm Aᵀ).1.orthCompl.toLinearMap = _
      rw [coe_rangeProjOrStd_of_finrank_eq hm hrank, ContinuousLinearMap.starProjection_orthCompl,
        Submodule.range_starProjection]
    have hker_sub := notMem_interConeNontrivial_iff.mp havoid
    rw [hrange_φ, ← ker_mulVecLin_eq_image_orthogonal_range_transpose A] at hker_sub
    exact (Set.inter_subset_inter_right _ ((MvPolynomial.zariskiClosure ℝ).le_closure Z)).trans
      hker_sub
  · have hn : n ≤ m := Nat.le_of_not_ge hm
    filter_upwards [ae_finrank_range_stdGaussianMatrixMeasure m n hn] with A hrank
    have hker_dim : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have hrg : Module.finrank ℝ (LinearMap.range A.mulVecLin) = n := by
        have hcomp : LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
            A.mulVecLin) =
            (LinearMap.range A.mulVecLin).map (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap :=
          LinearMap.range_comp _ _
        rw [hcomp, LinearEquiv.finrank_map_eq] at hrank
        exact hrank
      have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by simp
      omega
    have hker_bot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker_dim
    rintro v ⟨hv, _⟩
    rw [SetLike.mem_coe, hker_bot, Submodule.mem_bot] at hv
    exact Set.mem_singleton_iff.mpr hv

/-- **Lebesgue-almost-sure matrix kernel transversality**: for any `m, n : ℕ` and any
scale-invariant cone `Z ⊆ (Fin n → ℝ)` with `MvPolynomial.affineDim Z ≤ m`, `volume`-almost every
`m × n` matrix `A` has kernel intersecting `Z` only at `{0}`. -/
theorem ae_volume_ker_inter_subset_zero {m n : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ : MvPolynomial.IsScaleInvariantCone ℝ Z) (hdim : MvPolynomial.affineDim Z ≤ m) :
    ∀ᵐ A ∂(volume : Measure (Matrix (Fin m) (Fin n) ℝ)),
      ((LinearMap.ker A.mulVecLin : Set (Fin n → ℝ)) ∩ Z) ⊆ {0} :=
  (volume_absolutelyContinuous_stdGaussianMatrixMeasure m n).ae_le
    (ae_stdGaussianMatrixMeasure_ker_inter_subset_zero hZ hdim)

/-- **Countable-family Lebesgue matrix kernel transversality**: for any countable family of
scale-invariant cones `(Z i)` in `Fin n → ℝ` each satisfying `MvPolynomial.affineDim (Z i) ≤ m`,
`volume`-almost every `m × n` matrix `A` has kernel simultaneously meeting every `Z i` only at
`{0}`. -/
theorem ae_volume_forall_ker_inter_subset_zero {m n : ℕ} {ι : Type*} [Countable ι]
    (Z : ι → Set (Fin n → ℝ))
    (hZ : ∀ i, MvPolynomial.IsScaleInvariantCone ℝ (Z i))
    (hdim : ∀ i, MvPolynomial.affineDim (Z i) ≤ m) :
    ∀ᵐ A ∂(volume : Measure (Matrix (Fin m) (Fin n) ℝ)),
      ∀ i, ((LinearMap.ker A.mulVecLin : Set (Fin n → ℝ)) ∩ Z i) ⊆ {0} :=
  ae_all_iff.mpr fun i ↦ ae_volume_ker_inter_subset_zero (hZ i) (hdim i)

end MatrixVolumeAndKernel

/-! ### 4. Concrete Planar Witnesses and Sharpness (`n = 2`) -/

section PlanarWitness

private lemma xAxis_eq_span_singleton :
    ({v : Fin 2 → ℝ | v 1 = 0} : Set (Fin 2 → ℝ)) =
      (Submodule.span ℝ ({![(1 : ℝ), 0]} : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) := by
  ext v
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨v 0, funext fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · simp
    · simp [hv]
  · rintro ⟨t, rfl⟩
    simp

private lemma isScaleInvariantCone_xAxis :
    MvPolynomial.IsScaleInvariantCone ℝ ({v : Fin 2 → ℝ | v 1 = 0} : Set (Fin 2 → ℝ)) := by
  intro c v hv
  change (c • v) 1 = 0
  have hv' : v 1 = 0 := hv
  simp [hv']

private lemma affineDim_xAxis :
    MvPolynomial.affineDim ({v : Fin 2 → ℝ | v 1 = 0} : Set (Fin 2 → ℝ)) = 1 := by
  rw [xAxis_eq_span_singleton, MvPolynomial.affineDim_submodule]
  have hne : ![(1 : ℝ), 0] ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  exact finrank_span_singleton hne

/-- **Positive planar witness (`n = 2, k = 1`)**: for the horizontal axis cone
`Z = {v : Fin 2 → ℝ | v 1 = 0}` (`affineDim Z = 1`, `1 + 1 ≤ 2`), `grassmannianMeasure 2 1`-almost
every line in `EuclideanSpace ℝ (Fin 2)` meets `Z` only at `{0}`. -/
theorem ae_grassmannianMeasure_two_one_xAxis_inter_subset_zero :
    ∀ᵐ P ∂grassmannianMeasure 2 1 (by decide),
      ((EuclideanSpace.equiv (Fin 2) ℝ) ''
        (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin 2)))) ∩
        {v : Fin 2 → ℝ | v 1 = 0} ⊆ {0} :=
  ae_grassmannianMeasure_range_inter_subset_zero (by decide) isScaleInvariantCone_xAxis
    (by rw [affineDim_xAxis])

/-- Non-emptiness witness: the standard horizontal line `stdCoordProj 2 1` lies in
`interConeNontrivial 1 {v : Fin 2 → ℝ | v 1 = 0}`. -/
theorem stdCoordProj_two_one_mem_interConeNontrivial_xAxis :
    stdCoordProj 2 1 (by decide) ∈
      interConeNontrivial 1 ({v : Fin 2 → ℝ | v 1 = 0} : Set (Fin 2 → ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_mem : e₀ ∈ LinearMap.range (stdCoordProj 2 1 (by decide)).1.toLinearMap := by
    rw [range_stdCoordProj]
    exact Submodule.subset_span ⟨0, rfl⟩
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [e₀] at h0
  exact ⟨e₀, he₀_mem, he₀_ne, by simp [e₀]⟩

/-- Non-universality witness: the vertical line `orthComplProjEquiv 2 1 (stdCoordProj 2 1)` does
not lie in `interConeNontrivial 1 {v : Fin 2 → ℝ | v 1 = 0}`. -/
theorem orthComplProjEquiv_two_one_notMem_interConeNontrivial_xAxis :
    orthComplProjEquiv 2 1 (by decide) (stdCoordProj 2 1 (by decide)) ∉
      interConeNontrivial 1 ({v : Fin 2 → ℝ | v 1 = 0} : Set (Fin 2 → ℝ)) := by
  rintro ⟨w, ⟨x, hx⟩, hw0, hw1⟩
  have h0 : w.ofLp 0 = 0 := by
    have hx' : (orthComplProjEquiv 2 1 (by decide) (stdCoordProj 2 1 (by decide))).1 x = w := hx
    rw [← hx', coe_orthComplProjEquiv, ContinuousLinearMap.orthCompl_apply, WithLp.ofLp_sub,
      Pi.sub_apply, stdCoordProj_apply_ofLp]
    simp
  apply hw0
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact h0
  · exact hw1

/-- **Sharpness witness (`n = 2, k = 2`, `affineDim Z + k = 3 > 2`)**: every `2`-plane projection
`P ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 2` meets the horizontal axis cone
`{v : Fin 2 → ℝ | v 1 = 0}` nontrivially. -/
theorem not_range_inter_xAxis_subset_zero_fin_two_two
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 2) :
    ¬ (((EuclideanSpace.equiv (Fin 2) ℝ) ''
        (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin 2)))) ∩
        {v : Fin 2 → ℝ | v 1 = 0} ⊆ {0}) := by
  rw [← notMem_interConeNontrivial_iff, not_not]
  have htop : LinearMap.range P.1.toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_range_of_mem_projectionGrassmannian P.2).trans finrank_euclideanSpace_fin.symm)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [e₀] at h0
  exact ⟨e₀, htop.symm ▸ Submodule.mem_top, he₀_ne, by simp [e₀]⟩

/-- **Measure-theoretic sharpness witness (`n = 2, k = 2`)**: almost-sure transversality fails for
`grassmannianMeasure 2 2` on the `1`-dimensional horizontal axis cone (`1 + 2 > 2`). -/
theorem not_ae_grassmannianMeasure_two_two_xAxis_inter_subset_zero :
    ¬ (∀ᵐ P ∂grassmannianMeasure 2 2 (by decide),
      ((EuclideanSpace.equiv (Fin 2) ℝ) ''
        (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin 2)))) ∩
        {v : Fin 2 → ℝ | v 1 = 0} ⊆ {0}) := by
  intro hae
  have hfalse : ∀ᵐ (_ : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 2)
      ∂grassmannianMeasure 2 2 (by decide), False := by
    filter_upwards [hae] with P hP
    exact not_range_inter_xAxis_subset_zero_fin_two_two P hP
  simp [ae_iff] at hfalse

end PlanarWitness

end MeasureTheory

end
