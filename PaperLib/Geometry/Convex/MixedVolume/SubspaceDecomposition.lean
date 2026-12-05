module

public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolynomial
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Intrinsic Subspace Mixed Volumes, Orthogonal Factorization, and Simplex Reflections

Develops the intrinsic mixed volume `Convex.subspaceMixedVolume` relative to a linear subspace
$E \le \mathbb{R}^N$, proves Schneider's subspace mixed-volume factorization theorem, deduces the
Rogers--Shephard simplex reflection mixed-volume formula
$V(K[k], (-K)[n - k]) = \binom{n}{k} \mathrm{vol}_n(K)$ for every full-dimensional simplex $K$,
and records explicit low-dimensional examples.

## Main declarations

- `Convex.subspaceMixedVolume`, `Convex.subspaceMixedVolume_def`: intrinsic subspace mixed volume
  relative to $E \le \mathbb{R}^N$ via polarization of the canonical Euclidean volume on $E$.
- `Convex.subspaceMixedVolume_eq_of_linearIsometryEquiv`,
  `Convex.subspaceMixedVolume_image_scaled_isometry`, `Convex.subspaceMixedVolume_const`,
  `Convex.subspaceMixedVolume_comp_equiv`, `Convex.subspaceMixedVolume_vadd`,
  `Convex.subspaceMixedVolume_smul_const`, `Convex.subspaceMixedVolume_neg`,
  `Convex.subspaceMixedVolume_top`, `Convex.subspaceMixedVolume_bot`,
  `Convex.subspaceMixedVolume_fin_zero`: basis independence, scaled linear isometry pullback,
  diagonal normalization, elementary invariances, and boundary dimensions.
- `Convex.choose_mul_mixedVolume_eq_of_subset`,
  `Convex.choose_mul_mixedVolume_sumElim_eq_of_subset`,
  `Convex.choose_mul_mixedVolumePair_eq_of_subset`,
  `Convex.mixedVolume_eq_zero_of_card_gt_finrank_submodule`: Schneider's subspace mixed-volume
  factorization theorem, its `Sum.elim` and binary specializations, and dimensionality vanishing.
- `Convex.mixedVolumePair_fullSimplex_neg`, `Convex.IsSimplex.mixedVolumePair_neg`: Rogers--Shephard
  mixed-volume reflection formula for the standard coordinate simplex and arbitrary full-dimensional
  simplices.
- `Convex.subspaceMixedVolume_coord_fin_two`, `Convex.mixedVolumePair_fullSimplex_two_neg`,
  `Convex.mixedVolume_eq_zero_coord_line_fin_two`: concrete examples in $\mathbb{R}^2$.
-/

public section

open Filter MeasureTheory Metric Module Set Topology WithLp
open scoped ENNReal Nat Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

/-! ### Private algebraic and geometric helpers -/

private lemma finset_sum_vadd_sub {ι E : Type*} [AddCommGroup E] (I : Finset ι)
    (v : ι → E) (K : ι → Set E) : ∑ i ∈ I, (v i +ᵥ K i) = (∑ i ∈ I, v i) +ᵥ (∑ i ∈ I, K i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, vadd_add_vadd_comm]

private lemma finset_sum_image_lm {ι E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (I : Finset ι) (T : E →ₗ[ℝ] F) (K : ι → Set E) :
    ∑ i ∈ I, (T '' K i) = T '' (∑ i ∈ I, K i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; change ({0} : Set F) = T '' ({0} : Set E); simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]; ext y
    simp only [Set.mem_add, Set.mem_image]
    exact ⟨fun ⟨_, ⟨x₁, h1, e1⟩, _, ⟨x₂, h2, e2⟩, e3⟩ ↦
        ⟨x₁ + x₂, ⟨x₁, h1, x₂, h2, rfl⟩, by rw [map_add, e1, e2, e3]⟩,
      fun ⟨_, ⟨x₁, h1, x₂, h2, e1⟩, e2⟩ ↦
        ⟨T x₁, ⟨x₁, h1, rfl⟩, T x₂, ⟨x₂, h2, rfl⟩, by rw [← map_add, e1, e2]⟩⟩

private lemma finset_sum_neg_sub {ι E : Type*} [AddCommGroup E] (I : Finset ι) (K : ι → Set E) :
    ∑ i ∈ I, (-K i) = -(∑ i ∈ I, K i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; change ({0} : Set E) = -({0} : Set E); simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, neg_add]

private lemma finset_sum_subset_sub {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (I : Finset ι) (K : ι → Set E) (hK : ∀ i ∈ I, K i ⊆ (V : Set E)) :
    (∑ i ∈ I, K i) ⊆ (V : Set E) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; rintro x hx; change x = 0 at hx; subst hx; exact V.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; rintro x ⟨u, hu, v, hv, rfl⟩
    exact V.add_mem (hK a (Finset.mem_insert_self a s) hu)
      (ih (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi)) hv)

private lemma preimage_subtype_finset_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (I : Finset ι) (K : ι → Set E) (hK : ∀ i ∈ I, K i ⊆ (V : Set E)) :
    (Subtype.val : V → E) ⁻¹' (∑ i ∈ I, K i) = ∑ i ∈ I, ((Subtype.val : V → E) ⁻¹' K i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; ext x
    exact ⟨fun hx ↦ Subtype.ext hx, fun hx ↦ congrArg Subtype.val hx⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ← ih (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))]
    ext x; simp only [Set.mem_preimage, Set.mem_add]
    exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨⟨u, hK a (Finset.mem_insert_self a s) hu⟩, hu,
        ⟨v, finset_sum_subset_sub V s K (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi)) hv⟩,
        hv, Subtype.ext huv⟩,
      fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨(u : E), hu, (v : E), hv, congrArg Subtype.val huv⟩⟩

private noncomputable def subspaceIso {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : Module.finrank ℝ E = k) :
    E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr

private lemma volumeReal_image_iso {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) (S : Set E) :
    volume.real (e '' S) = volume.real S := by
  have hpre : (e : E → F) '' S = e.symm.toHomeomorph.toMeasurableEquiv ⁻¹' S :=
    e.toEquiv.image_eq_preimage_symm S
  rw [Measure.real, hpre, e.symm.measurePreserving.measure_preimage_equiv S, ← Measure.real]

private lemma isCompact_preimage_sub {N : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) :
    IsCompact ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' K) :=
  (Submodule.isClosed_of_finiteDimensional E).isClosedEmbedding_subtypeVal.isCompact_preimage hK

/-! ### 1. Intrinsic subspace mixed volume -/

/-- The intrinsic subspace mixed volume $V_E(L_1, \dots, L_k)$ of a `k`-tuple of subsets of
`EuclideanSpace ℝ (Fin N)` relative to a linear subspace `E`, defined by polarization of the
canonical Euclidean volume on `E` applied to `Subtype.val ⁻¹' L i`. -/
noncomputable def subspaceMixedVolume {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (L : Fin k → Set (EuclideanSpace ℝ (Fin N))) : ℝ :=
  (k ! : ℝ)⁻¹ * ∑ I : Finset (Fin k), (-1 : ℝ) ^ (k - I.card) *
    volume.real (∑ i ∈ I, ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' L i))

/-- Definitional unfolding of `Convex.subspaceMixedVolume`. -/
theorem subspaceMixedVolume_def {N k : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (L : Fin k → Set (EuclideanSpace ℝ (Fin N))) :
    subspaceMixedVolume E L = (k ! : ℝ)⁻¹ * ∑ I : Finset (Fin k), (-1 : ℝ) ^ (k - I.card) *
      volume.real (∑ i ∈ I, ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' L i)) := (rfl)

/-- Basis independence of `Convex.subspaceMixedVolume`: for any linear isometry equivalence
`e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)`, `subspaceMixedVolume E L` equals the ambient
`k`-dimensional mixed volume of `e '' (Subtype.val ⁻¹' L i)`. -/
theorem subspaceMixedVolume_eq_of_linearIsometryEquiv {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (L : Fin k → Set (EuclideanSpace ℝ (Fin N))) :
    subspaceMixedVolume E L =
      mixedVolume (fun i ↦ e '' ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' L i)) := by
  rw [subspaceMixedVolume_def, mixedVolume_def]; congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsum : ∑ i ∈ I, (e : E → EuclideanSpace ℝ (Fin k)) ''
        ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' L i) =
      (e : E → EuclideanSpace ℝ (Fin k)) ''
        (∑ i ∈ I, ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' L i)) :=
    finset_sum_image_lm I e.toLinearEquiv.toLinearMap _
  rw [hsum, volumeReal_image_iso e]

/-- In dimension `0`, the intrinsic `0`-ary subspace mixed volume is `1`. -/
theorem subspaceMixedVolume_fin_zero {N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hE : Module.finrank ℝ E = 0)
    (L : Fin 0 → Set (EuclideanSpace ℝ (Fin N))) :
    subspaceMixedVolume E L = 1 := by
  rw [subspaceMixedVolume_eq_of_linearIsometryEquiv E (subspaceIso E hE) L, mixedVolume_fin_zero]

/-- On the trivial subspace `⊥`, the intrinsic `0`-ary subspace mixed volume is `1`. -/
@[simp]
theorem subspaceMixedVolume_bot {N : ℕ} (L : Fin 0 → Set (EuclideanSpace ℝ (Fin N))) :
    subspaceMixedVolume (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) L = 1 :=
  subspaceMixedVolume_fin_zero ⊥ (by simp) L

/-- On `⊤`, `Convex.subspaceMixedVolume` coincides with `Convex.mixedVolume`. -/
@[simp]
theorem subspaceMixedVolume_top {N : ℕ} (L : Fin N → Set (EuclideanSpace ℝ (Fin N))) :
    subspaceMixedVolume (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) L = mixedVolume L := by
  let e : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toLinearEquiv := Submodule.topEquiv, norm_map' := fun _ ↦ rfl }
  rw [subspaceMixedVolume_eq_of_linearIsometryEquiv ⊤ e L]
  congr 1; funext i; ext x; simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Submodule.mem_top⟩, hx, rfl⟩⟩

/-- `Convex.subspaceMixedVolume` is invariant under permuting its arguments. -/
theorem subspaceMixedVolume_comp_equiv {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (L : Fin k → Set (EuclideanSpace ℝ (Fin N))) (e : Equiv.Perm (Fin k)) :
    subspaceMixedVolume E (L ∘ e) = subspaceMixedVolume E L := by
  rw [subspaceMixedVolume_def, subspaceMixedVolume_def]; congr 1
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun I ↦ ?_
  simp [Equiv.finsetCongr_apply, Finset.sum_map]

/-- `Convex.subspaceMixedVolume` is invariant under independent translations in `E`. -/
theorem subspaceMixedVolume_vadd {N k : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (v : Fin k → E) (L : Fin k → Set (EuclideanSpace ℝ (Fin N))) :
    subspaceMixedVolume E (fun i ↦ (v i : EuclideanSpace ℝ (Fin N)) +ᵥ L i) =
      subspaceMixedVolume E L := by
  rw [subspaceMixedVolume_def, subspaceMixedVolume_def]; congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hpre : ∀ i : Fin k, (Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹'
      ((v i : EuclideanSpace ℝ (Fin N)) +ᵥ L i) =
      v i +ᵥ ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' L i) := fun i ↦ by
    ext x; simp only [Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨x - v i, by
        change (x : EuclideanSpace ℝ (Fin N)) - (v i : EuclideanSpace ℝ (Fin N)) ∈ L i
        rwa [← hyx, add_sub_cancel_left], add_sub_cancel _ _⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨(y : EuclideanSpace ℝ (Fin N)), hy, congrArg Subtype.val hyx⟩⟩
  simp_rw [hpre]; rw [finset_sum_vadd_sub, Measure.real, measure_vadd, ← Measure.real]

/-- `Convex.subspaceMixedVolume` is invariant under simultaneous reflection `L i ↦ -L i`. -/
theorem subspaceMixedVolume_neg {N k : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (L : Fin k → Set (EuclideanSpace ℝ (Fin N))) :
    subspaceMixedVolume E (fun i ↦ -L i) = subspaceMixedVolume E L := by
  rw [subspaceMixedVolume_def, subspaceMixedVolume_def]; congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hpre : ∀ i : Fin k, (Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' (-L i) =
      -((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' L i) := fun i ↦ by ext x; simp
  simp_rw [hpre]; rw [finset_sum_neg_sub, Measure.real, Measure.measure_neg, ← Measure.real]

/-- Uniform nonnegative scaling multiplies `Convex.subspaceMixedVolume` by `r ^ k` when
`Module.finrank ℝ E = k`. -/
theorem subspaceMixedVolume_smul_const {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : Module.finrank ℝ E = k)
    {r : ℝ} (hr : 0 ≤ r) (L : Fin k → Set (EuclideanSpace ℝ (Fin N))) :
    subspaceMixedVolume E (fun i ↦ r • L i) = r ^ k * subspaceMixedVolume E L := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · cases k with
    | zero =>
      rw [pow_zero, one_mul, subspaceMixedVolume_fin_zero E hdim,
        subspaceMixedVolume_fin_zero E hdim]
    | succ k' =>
      rw [zero_pow (Nat.succ_ne_zero k'), zero_mul, subspaceMixedVolume_def]
      have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
      have hsub0 : ∀ I : Finset (Fin (k' + 1)),
          (∑ i ∈ I, ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' ((0 : ℝ) • L i))) ⊆
            ({0} : Set E) := fun I ↦ by
        induction I using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact Subset.rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]; rintro x ⟨u, hu, v, hv, rfl⟩
          simp only [Set.mem_preimage, Set.mem_smul_set, zero_smul] at hu
          obtain ⟨_, _, hu0⟩ := hu
          have hu' : u = 0 := Subtype.ext (hu0.symm : (u : EuclideanSpace ℝ (Fin N)) = 0)
          simp [hu', Set.mem_singleton_iff.mp (ih hv)]
      have hzero : ∀ I : Finset (Fin (k' + 1)),
          volume.real (∑ i ∈ I,
            ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' ((0 : ℝ) • L i))) = 0 := fun I ↦ by
        have hle : volume (∑ i ∈ I,
            ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' ((0 : ℝ) • L i))) ≤ 0 := by
          simpa [measure_singleton] using measure_mono (μ := (volume : Measure E)) (hsub0 I)
        rw [Measure.real, nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]
      simp [hzero]
  · let e := subspaceIso E hdim
    rw [subspaceMixedVolume_eq_of_linearIsometryEquiv E e (fun i ↦ r • L i),
      subspaceMixedVolume_eq_of_linearIsometryEquiv E e L, ← mixedVolume_smul_const hr_pos.le]
    congr 1; funext i; ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set]
    exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ ↦ ⟨e (r⁻¹ • x), ⟨r⁻¹ • x, by
        change r⁻¹ • (x : EuclideanSpace ℝ (Fin N)) ∈ L i
        rwa [← hzx, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul], rfl⟩,
        by rw [map_smul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, hxy]⟩,
      fun ⟨_, ⟨x, hx, h1⟩, h2⟩ ↦
        ⟨r • x, ⟨(x : EuclideanSpace ℝ (Fin N)), hx, rfl⟩, by rw [map_smul, h1, h2]⟩⟩

/-- Diagonal normalization of `Convex.subspaceMixedVolume`: when `Module.finrank ℝ E = k` and
`K ⊆ E` is nonempty, compact, and convex, `subspaceMixedVolume E (fun _ ↦ K)` equals the
intrinsic volume `volume.real (Subtype.val ⁻¹' K)` on `E`. -/
theorem subspaceMixedVolume_const {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : Module.finrank ℝ E = k)
    {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K) (hK_ne : K.Nonempty)
    (hK_sub : K ⊆ (E : Set (EuclideanSpace ℝ (Fin N)))) :
    subspaceMixedVolume E (fun _ : Fin k ↦ K) =
      volume.real ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' K) := by
  let e := subspaceIso E hdim
  let S : Set E := (Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' K
  let K' : ConvexBody (EuclideanSpace ℝ (Fin k)) :=
    ⟨e '' S, (hK_conv.linear_preimage E.subtype).linear_image e.toLinearEquiv.toLinearMap,
      (isCompact_preimage_sub E hK_cpt).image e.continuous,
      by obtain ⟨x, hx⟩ := hK_ne; exact ⟨e ⟨x, hK_sub hx⟩, ⟨⟨x, hK_sub hx⟩, hx, rfl⟩⟩⟩
  rw [subspaceMixedVolume_eq_of_linearIsometryEquiv E e (fun _ ↦ K)]
  change mixedVolume (fun _ : Fin k ↦ (K' : Set (EuclideanSpace ℝ (Fin k)))) = volume.real S
  rw [mixedVolume_const K']
  exact volumeReal_image_iso e S

/-- Scaled linear isometry pullback: if `T` is a linear map from `EuclideanSpace ℝ (Fin k)` into
`EuclideanSpace ℝ (Fin N)` with range `E` and `‖T x‖ = c * ‖x‖` (`c > 0`), then
`subspaceMixedVolume E (fun i ↦ T '' K i) = c ^ k * mixedVolume K`. -/
theorem subspaceMixedVolume_image_scaled_isometry {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hrange : LinearMap.range T = E) {c : ℝ} (hc : 0 < c)
    (hnorm : ∀ x, ‖T x‖ = c * ‖x‖) (K : Fin k → Set (EuclideanSpace ℝ (Fin k))) :
    subspaceMixedVolume E (fun i ↦ T '' K i) = c ^ k * mixedVolume K := by
  have hT_inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun x hx ↦
    norm_eq_zero.mp ((mul_eq_zero.mp (by rw [← hnorm x, hx, norm_zero])).resolve_left hc.ne')
  let fLin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E :=
    { toFun := fun x ↦ ⟨c⁻¹ • T x, E.smul_mem c⁻¹ (hrange ▸ LinearMap.mem_range_self T x)⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change c⁻¹ • T (x + y) = c⁻¹ • T x + c⁻¹ • T y; rw [map_add, smul_add])
      map_smul' := fun r x ↦ Subtype.ext (by
        change c⁻¹ • T (r • x) = r • (c⁻¹ • T x); rw [map_smul, smul_comm]) }
  have hf_norm : ∀ x, ‖fLin x‖ = ‖x‖ := fun x ↦ by
    change ‖c⁻¹ • T x‖ = ‖x‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hnorm x, ← mul_assoc,
      inv_mul_cancel₀ hc.ne', one_mul]
  let fIso : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := LinearEquiv.ofBijective fLin
        ⟨fun x y hxy ↦ sub_eq_zero.mp (norm_eq_zero.mp (by
          rw [← hf_norm (x - y), map_sub, hxy, sub_self, norm_zero])),
         fun y ↦ by
          obtain ⟨x, hx⟩ : y.1 ∈ LinearMap.range T := hrange.symm ▸ y.2
          exact ⟨c • x, Subtype.ext (by
            change c⁻¹ • T (c • x) = y.1
            rw [map_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, hx])⟩⟩
      norm_map' := hf_norm }
  rw [subspaceMixedVolume_eq_of_linearIsometryEquiv E fIso.symm (fun i ↦ T '' K i),
    ← mixedVolume_smul_const hc.le]
  congr 1; funext i; ext y
  have himg : y ∈ (fIso.symm : E → EuclideanSpace ℝ (Fin k)) ''
        ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' (T '' K i)) ↔
      (fIso y : EuclideanSpace ℝ (Fin N)) ∈ T '' K i :=
    ⟨fun ⟨z, hz, hzy⟩ ↦ by subst hzy; simpa using hz,
      fun hy ↦ ⟨fIso y, hy, fIso.symm_apply_apply y⟩⟩
  rw [himg]; simp only [Set.mem_image, Set.mem_smul_set]
  change (∃ x ∈ K i, T x = c⁻¹ • T y) ↔ ∃ x ∈ K i, c • x = y
  exact ⟨fun ⟨x, hx, hTx⟩ ↦ ⟨x, hx, hT_inj (by
      rw [map_smul, hTx, smul_smul, mul_inv_cancel₀ hc.ne', one_smul])⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by
      rw [← hxy, map_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩⟩

/-! ### 2. Schneider's subspace mixed-volume factorization theorem -/

private lemma starProjection_orth_eq_zero {N : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ E) : Eᗮ.starProjection x = 0 := by
  have h := E.starProjection_add_starProjection_orthogonal x
  rw [E.starProjection_eq_self_iff.mpr hx] at h
  exact add_left_cancel (h.trans (add_zero x).symm)

private lemma starProjection_eq_zero_of_orth {N : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ Eᗮ) : E.starProjection w = 0 := by
  have h := E.starProjection_add_starProjection_orthogonal w
  rw [Eᗮ.starProjection_eq_self_iff.mpr hw] at h
  exact add_right_cancel (h.trans (zero_add w).symm)

private lemma norm_starProjection_le {N : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N)) : ‖E.starProjection y‖ ≤ ‖y‖ := by
  have horth : ⟪E.starProjection y, Eᗮ.starProjection y⟫ = 0 :=
    E.inner_right_of_mem_orthogonal (E.starProjection_apply_mem y) (Eᗮ.starProjection_apply_mem y)
  have h := norm_add_sq_real (E.starProjection y) (Eᗮ.starProjection y)
  rw [E.starProjection_add_starProjection_orthogonal y, horth, mul_zero, add_zero] at h
  nlinarith [sq_nonneg ‖Eᗮ.starProjection y‖, norm_nonneg (E.starProjection y), norm_nonneg y]

private lemma tendsto_volumeReal_subspace_add_ball {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : Module.finrank ℝ E = k)
    (A : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (hA_sub : (A : Set (EuclideanSpace ℝ (Fin N))) ⊆ (E : Set (EuclideanSpace ℝ (Fin N))))
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto
      (fun t : ℝ ↦ volume.real (((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹'
          (A : Set (EuclideanSpace ℝ (Fin N)))) + t⁻¹ • Metric.closedBall (0 : E) R))
      atTop (𝓝 (volume.real ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹'
        (A : Set (EuclideanSpace ℝ (Fin N)))))) := by
  let e := subspaceIso E hdim
  let A_E : Set E := (Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹'
    (A : Set (EuclideanSpace ℝ (Fin N)))
  let K : ConvexBody (EuclideanSpace ℝ (Fin k)) :=
    ⟨e '' A_E, (A.convex.linear_preimage E.subtype).linear_image e.toLinearEquiv.toLinearMap,
      (isCompact_preimage_sub E A.isCompact).image e.continuous,
      by obtain ⟨x, hx⟩ := A.nonempty; exact ⟨e ⟨x, hA_sub hx⟩, ⟨⟨x, hA_sub hx⟩, hx, rfl⟩⟩⟩
  let BR : ConvexBody (EuclideanSpace ℝ (Fin k)) := ConvexBody.closedBall 0 _ hR
  let C : ℝ → ConvexBody (EuclideanSpace ℝ (Fin k)) := fun t ↦ K + (max t⁻¹ 0) • BR
  have hC_tend : Tendsto C atTop (𝓝 K) := by
    have hmax : Tendsto (fun t : ℝ ↦ max t⁻¹ (0 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).max (tendsto_const_nhds (x := (0 : ℝ)))
    have h0 : K + (0 : ℝ) • BR = K := by
      ext x; simp [ConvexBody.coe_add, ConvexBody.coe_smul, zero_smul_set BR.nonempty]
    simpa [C, h0] using (tendsto_const_nhds (x := K)).add (hmax.smul (tendsto_const_nhds (x := BR)))
  have hvol := (continuous_volumeReal_convexBody.continuousAt.tendsto.comp hC_tend)
  rw [show volume.real (K : Set (EuclideanSpace ℝ (Fin k))) = volume.real A_E from
    volumeReal_image_iso e A_E] at hvol
  refine hvol.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have hCt : (C t : Set (EuclideanSpace ℝ (Fin k))) =
      (e '' A_E) + t⁻¹ • Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
    rw [ConvexBody.coe_add, ConvexBody.coe_smul, max_eq_left (inv_nonneg.mpr ht.le),
      ConvexBody.coe_closedBall]; rfl
  have himg : e '' (A_E + t⁻¹ • Metric.closedBall (0 : E) R) =
      (C t : Set (EuclideanSpace ℝ (Fin k))) := by
    rw [hCt]; ext y
    simp only [Set.mem_image, Set.mem_add, Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨_, ⟨a, ha, _, ⟨b, hb, h1⟩, h2⟩, h3⟩ ↦
        ⟨e a, ⟨a, ha, rfl⟩, t⁻¹ • e b, ⟨e b, by rwa [e.norm_map], rfl⟩,
          by rw [← h3, ← h2, ← h1, map_add, map_smul]⟩,
      fun ⟨_, ⟨a, ha, h1⟩, _, ⟨b, hb, h2⟩, h3⟩ ↦
        ⟨a + t⁻¹ • e.symm b,
          ⟨a, ha, t⁻¹ • e.symm b, ⟨e.symm b, by rwa [e.symm.norm_map], rfl⟩, rfl⟩,
          by rw [map_add, map_smul, e.apply_symm_apply, h1, h2, h3]⟩⟩
  change volume.real (C t : Set (EuclideanSpace ℝ (Fin k))) = _
  rw [← himg, volumeReal_image_iso e]

private lemma tendsto_subspace_volumeReal_smul_add {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : Module.finrank ℝ E = k)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (hA_sub : (A : Set (EuclideanSpace ℝ (Fin N))) ⊆ (E : Set (EuclideanSpace ℝ (Fin N)))) :
    Tendsto
      (fun t : ℝ ↦ t⁻¹ ^ k * volume.real (t • (A : Set (EuclideanSpace ℝ (Fin N))) +
        (B : Set (EuclideanSpace ℝ (Fin N)))))
      atTop
      (𝓝 (volume.real ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹'
            (A : Set (EuclideanSpace ℝ (Fin N)))) *
          volume.real ((Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
            (Eᗮ.starProjection '' (B : Set (EuclideanSpace ℝ (Fin N))))))) := by
  let A_E : Set E := (Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹'
    (A : Set (EuclideanSpace ℝ (Fin N)))
  let B_perp : Set Eᗮ := (Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
    (Eᗮ.starProjection '' (B : Set (EuclideanSpace ℝ (Fin N))))
  have hAE_cpt : IsCompact A_E := isCompact_preimage_sub E A.isCompact
  have hBperp_cpt : IsCompact B_perp :=
    isCompact_preimage_sub Eᗮ (B.isCompact.image Eᗮ.starProjection.continuous)
  have hBperp_meas : MeasurableSet B_perp := hBperp_cpt.isClosed.measurableSet
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin N))).mp
    B.isCompact.isBounded
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hB_norm : ∀ y ∈ (B : Set (EuclideanSpace ℝ (Fin N))), ‖y‖ ≤ R := fun y hy ↦ by
    have h1 := hR₀ hy; rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  have hbounds : ∀ t : ℝ, 0 < t →
      volume.real A_E * volume.real B_perp ≤
        t⁻¹ ^ k * volume.real (t • (A : Set (EuclideanSpace ℝ (Fin N))) +
          (B : Set (EuclideanSpace ℝ (Fin N)))) ∧
      t⁻¹ ^ k * volume.real (t • (A : Set (EuclideanSpace ℝ (Fin N))) +
          (B : Set (EuclideanSpace ℝ (Fin N)))) ≤
        volume.real (A_E + t⁻¹ • Metric.closedBall (0 : E) R) * volume.real B_perp := by
    intro t ht
    let S : Set (EuclideanSpace ℝ (Fin N)) :=
      t • (A : Set (EuclideanSpace ℝ (Fin N))) + (B : Set (EuclideanSpace ℝ (Fin N)))
    have hS_cpt : IsCompact S := (A.isCompact.smul t).add B.isCompact
    have hS_meas : MeasurableSet S := hS_cpt.isClosed.measurableSet
    let sec : Eᗮ → Set E := fun w ↦
      {a : E | (w : EuclideanSpace ℝ (Fin N)) + (a : EuclideanSpace ℝ (Fin N)) ∈ S}
    have htonelli : volume S = ∫⁻ w : Eᗮ, volume (sec w) := by
      have hind : volume S = ∫⁻ x : EuclideanSpace ℝ (Fin N), S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
        (lintegral_indicator_one hS_meas).symm
      rw [hind, Submodule.lintegral_eq_lintegral_lintegral_add E
        (measurable_const.indicator hS_meas).aemeasurable]
      refine lintegral_congr fun w ↦ ?_
      have hsec_meas : MeasurableSet (sec w) :=
        (hS_cpt.isClosed.preimage (continuous_const.add continuous_subtype_val)).measurableSet
      rw [← lintegral_indicator_one hsec_meas]
      exact lintegral_congr fun a ↦ by
        by_cases ha : (w : EuclideanSpace ℝ (Fin N)) + (a : EuclideanSpace ℝ (Fin N)) ∈ S
        · have ha' : a ∈ sec w := ha; simp [ha, ha']
        · have ha' : a ∉ sec w := ha; simp [ha, ha']
    have hslice_empty : ∀ w : Eᗮ, w ∉ B_perp → sec w = ∅ := fun w hw ↦ by
      ext a; simp only [sec, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, hxy⟩
      apply hw; refine ⟨y, hy, ?_⟩
      simpa only [map_add, map_smul, starProjection_orth_eq_zero E (hA_sub hx),
        starProjection_orth_eq_zero E a.2, smul_zero, zero_add, add_zero,
        Eᗮ.starProjection_eq_self_iff.mpr w.2] using congrArg Eᗮ.starProjection hxy
    have hslice_lo : ∀ w : Eᗮ, w ∈ B_perp → ENNReal.ofReal (t ^ k) * volume A_E ≤ volume (sec w) :=
      fun w ⟨b, hb, hbw⟩ ↦ by
        let b_E : E := ⟨E.starProjection b, E.starProjection_apply_mem b⟩
        have hsub : b_E +ᵥ (t • A_E) ⊆ sec w := by
          rintro a ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨t • (x : EuclideanSpace ℝ (Fin N)), ⟨(x : EuclideanSpace ℝ (Fin N)), hx, rfl⟩,
            b, hb, ?_⟩
          have hb_eq : (b_E : EuclideanSpace ℝ (Fin N)) + (w : EuclideanSpace ℝ (Fin N)) = b := by
            change E.starProjection b + (w : EuclideanSpace ℝ (Fin N)) = b
            rw [← hbw, E.starProjection_add_starProjection_orthogonal b]
          rw [← hb_eq]; change t • (x : EuclideanSpace ℝ (Fin N)) + ((b_E : _) + (w : _)) =
            (w : _) + ((b_E : _) + t • (x : _)); abel
        calc ENNReal.ofReal (t ^ k) * volume A_E
            = volume (t • A_E) := by rw [Measure.addHaar_smul_of_nonneg volume ht.le, hdim]
          _ = volume (b_E +ᵥ (t • A_E)) := (measure_vadd volume b_E (t • A_E)).symm
          _ ≤ volume (sec w) := measure_mono hsub
    have hslice_hi : ∀ w : Eᗮ, w ∈ B_perp → volume (sec w) ≤
        ENNReal.ofReal (t ^ k) * volume (A_E + t⁻¹ • Metric.closedBall (0 : E) R) := fun w _ ↦ by
      have hsub : sec w ⊆ t • (A_E + t⁻¹ • Metric.closedBall (0 : E) R) := by
        rintro a ⟨_, ⟨x, hx, rfl⟩, y, hy, hxy⟩
        have hproj := congrArg E.starProjection hxy
        simp only [map_add, map_smul, E.starProjection_eq_self_iff.mpr (hA_sub hx),
          E.starProjection_eq_self_iff.mpr a.2, starProjection_eq_zero_of_orth E w.2,
          zero_add] at hproj
        let y_E : E := ⟨E.starProjection y, E.starProjection_apply_mem y⟩
        refine ⟨⟨x, hA_sub hx⟩ + t⁻¹ • y_E, ⟨⟨x, hA_sub hx⟩, hx, t⁻¹ • y_E, ⟨y_E, by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (norm_starProjection_le E y).trans (hB_norm y hy), rfl⟩, rfl⟩,
          Subtype.ext (by
            change t • (x + t⁻¹ • E.starProjection y) = (a : EuclideanSpace ℝ (Fin N))
            rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, hproj])⟩
      calc volume (sec w)
          ≤ volume (t • (A_E + t⁻¹ • Metric.closedBall (0 : E) R)) := measure_mono hsub
        _ = ENNReal.ofReal (t ^ k) * volume (A_E + t⁻¹ • Metric.closedBall (0 : E) R) := by
            rw [Measure.addHaar_smul_of_nonneg volume ht.le, hdim]
    have hvol_lo : ENNReal.ofReal (t ^ k) * volume A_E * volume B_perp ≤ volume S := by
      rw [htonelli, ← setLIntegral_const, ← lintegral_indicator hBperp_meas]
      exact lintegral_mono fun w ↦ by
        by_cases hw : w ∈ B_perp
        · rw [Set.indicator_of_mem hw]; exact hslice_lo w hw
        · rw [Set.indicator_of_notMem hw]; exact bot_le
    have hvol_hi : volume S ≤
        ENNReal.ofReal (t ^ k) * volume (A_E + t⁻¹ • Metric.closedBall (0 : E) R) *
          volume B_perp := by
      rw [htonelli, ← setLIntegral_const, ← lintegral_indicator hBperp_meas]
      exact lintegral_mono fun w ↦ by
        by_cases hw : w ∈ B_perp
        · rw [Set.indicator_of_mem hw]; exact hslice_hi w hw
        · rw [Set.indicator_of_notMem hw, hslice_empty w hw, measure_empty]
    have hball_cpt : IsCompact (A_E + t⁻¹ • Metric.closedBall (0 : E) R) :=
      hAE_cpt.add ((isCompact_closedBall (0 : E) R).smul t⁻¹)
    have hreal_lo : t ^ k * volume.real A_E * volume.real B_perp ≤ volume.real S := by
      simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le k)]
        using ENNReal.toReal_mono (hS_cpt.measure_lt_top (μ := volume)).ne hvol_lo
    have hreal_hi : volume.real S ≤
        t ^ k * volume.real (A_E + t⁻¹ • Metric.closedBall (0 : E) R) * volume.real B_perp := by
      have hfin : ENNReal.ofReal (t ^ k) * volume (A_E + t⁻¹ • Metric.closedBall (0 : E) R) *
          volume B_perp ≠ ∞ := ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hball_cpt.measure_lt_top (μ := volume)).ne)
        (hBperp_cpt.measure_lt_top (μ := volume)).ne
      simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le k)]
        using ENNReal.toReal_mono hfin hvol_hi
    have hinv : t⁻¹ ^ k * t ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
    have htnn : 0 ≤ t⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr ht.le) k
    have hlo' := mul_le_mul_of_nonneg_left hreal_lo htnn
    have hhi' := mul_le_mul_of_nonneg_left hreal_hi htnn
    rw [← mul_assoc, ← mul_assoc, hinv, one_mul] at hlo' hhi'
    exact ⟨hlo', hhi'⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_volumeReal_subspace_add_ball E hdim A hA_sub hR).mul tendsto_const_nhds) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht using (hbounds t ht).1
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht using (hbounds t ht).2

private lemma tendsto_inv_pow_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (fun t : ℝ ↦ t⁻¹ ^ m) atTop (𝓝 (0 : ℝ)) := by
  simpa [zero_pow hm.ne'] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow m

private lemma tendsto_poly_div_pow_atTop {N : ℕ} (c : Fin (N + 1) → ℝ) (M : Fin (N + 1)) :
    Tendsto (fun t : ℝ ↦ ∑ r : Fin (N + 1),
      if (r : ℕ) ≤ (M : ℕ) then c r * t⁻¹ ^ ((M : ℕ) - (r : ℕ)) else 0) atTop (𝓝 (c M)) := by
  have hsum : ∀ (s : Finset (Fin (N + 1))) (f : Fin (N + 1) → ℝ → ℝ) (l : Fin (N + 1) → ℝ),
      (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) →
      Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, l i)) := fun s f l hf ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  simpa using hsum Finset.univ _ (fun r ↦ if r = M then c M else 0) fun r _ ↦ by
    by_cases hrM : r = M
    · subst hrM; simp
    · by_cases hle : r ≤ M
      · have hlt : (r : ℕ) < (M : ℕ) := lt_of_le_of_ne hle (fun h ↦ hrM (Fin.ext h))
        simp only [hle, ite_true, hrM, ite_false]
        simpa [mul_zero] using
          (tendsto_const_nhds (x := c r)).mul (tendsto_inv_pow_atTop (Nat.sub_pos_of_lt hlt))
      · simp [hle, hrM]

private lemma poly_coeff_eq_of_tendsto_inv_pow {N k : ℕ} (hk : k ≤ N)
    (c : Fin (N + 1) → ℝ) (L : ℝ)
    (htend : Tendsto (fun t : ℝ ↦ t⁻¹ ^ k * ∑ r : Fin (N + 1), c r * t ^ (r : ℕ)) atTop (𝓝 L)) :
    (∀ r : Fin (N + 1), k < (r : ℕ) → c r = 0) ∧ c ⟨k, Nat.lt_succ_of_le hk⟩ = L := by
  have hev_div : ∀ (M : Fin (N + 1)) (hzero : ∀ r : Fin (N + 1), (M : ℕ) < (r : ℕ) → c r = 0),
      (fun t : ℝ ↦ t⁻¹ ^ (M : ℕ) * ∑ r : Fin (N + 1), c r * t ^ (r : ℕ)) =ᶠ[atTop]
        (fun t : ℝ ↦ ∑ r : Fin (N + 1),
          if (r : ℕ) ≤ (M : ℕ) then c r * t⁻¹ ^ ((M : ℕ) - (r : ℕ)) else 0) := fun M hzero ↦ by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hle : (r : ℕ) ≤ (M : ℕ)
    · simp only [hle, ite_true]
      have hpow : t⁻¹ ^ (M : ℕ) * t ^ (r : ℕ) = t⁻¹ ^ ((M : ℕ) - (r : ℕ)) := by
        conv_lhs => rw [show (M : ℕ) = ((M : ℕ) - (r : ℕ)) + (r : ℕ) by omega, pow_add,
          mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, mul_one]
      rw [← mul_left_comm, hpow]
    · simp only [hle, ite_false, hzero r (not_le.mp hle), zero_mul, mul_zero]
  have hgt : ∀ r : Fin (N + 1), k < (r : ℕ) → c r = 0 := by
    by_contra hne; push Not at hne
    let S : Finset (Fin (N + 1)) := Finset.univ.filter fun r ↦ k < (r : ℕ) ∧ c r ≠ 0
    have hS_ne : S.Nonempty := by
      obtain ⟨r, hr, hcr⟩ := hne
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, hcr⟩⟩
    let M : Fin (N + 1) := S.max' hS_ne
    have hM_gt : k < (M : ℕ) := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2.1
    have hM_ne : c M ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2.2
    have hzero_above : ∀ r : Fin (N + 1), (M : ℕ) < (r : ℕ) → c r = 0 := fun r hr ↦ by
      by_contra hcr
      exact absurd (Finset.le_max' S r (Finset.mem_filter.mpr
        ⟨Finset.mem_univ r, hM_gt.trans hr, hcr⟩)) (not_le_of_gt (show M < r from hr))
    have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ ^ (M : ℕ) * ∑ r : Fin (N + 1), c r * t ^ (r : ℕ))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun t : ℝ ↦ t⁻¹ ^ ((M : ℕ) - k) *
          (t⁻¹ ^ k * ∑ r : Fin (N + 1), c r * t ^ (r : ℕ))) atTop (𝓝 0) := by
        simpa [zero_mul] using (tendsto_inv_pow_atTop (Nat.sub_pos_of_lt hM_gt)).mul htend
      exact hmul.congr fun t ↦ by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hM_gt.le]
    exact hM_ne (tendsto_nhds_unique
      ((tendsto_poly_div_pow_atTop c M).congr' (hev_div M hzero_above).symm) h1)
  exact ⟨hgt, tendsto_nhds_unique
    ((tendsto_poly_div_pow_atTop c ⟨k, Nat.lt_succ_of_le hk⟩).congr'
      (hev_div ⟨k, Nat.lt_succ_of_le hk⟩ hgt).symm) htend⟩

private lemma sum_powerset_filter_subset_neg_one_pow {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) :
    (∑ I ∈ U.powerset with A ⊆ I, (-1 : ℝ) ^ (U.card - I.card)) = if A = U then 1 else 0 := by
  by_cases hEq : A = U
  · subst hEq; simp only [ite_true]
    have hfilt : A.powerset.filter (fun I ↦ A ⊆ I) = {A} := by
      ext I; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
        fun h ↦ h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    rw [hfilt, Finset.sum_singleton]; simp
  · simp only [hEq, ite_false]
    let T : Finset α := U \ A
    have hT_ne : T.Nonempty :=
      Finset.sdiff_nonempty.mpr fun hUA ↦ hEq (Finset.Subset.antisymm hAU hUA)
    have hbij : (∑ I ∈ U.powerset with A ⊆ I, (-1 : ℝ) ^ (U.card - I.card)) =
        ∑ J ∈ T.powerset, (-1 : ℝ) ^ (T.card - J.card) :=
      Finset.sum_bij (fun I _ ↦ I \ A)
        (fun I hI ↦ Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1) Finset.Subset.rfl))
        (fun I₁ hI₁ I₂ hI₂ heq ↦ by
          rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI₁).2,
            ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI₂).2, heq])
        (fun J hJ ↦ ⟨A ∪ J, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset hAU
            ((Finset.mem_powerset.mp hJ).trans Finset.sdiff_subset)), Finset.subset_union_left⟩,
          Finset.union_sdiff_cancel_left
            (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hJ))⟩)
        fun I hI ↦ by
          have hIU : I ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
          have hAI : A ⊆ I := (Finset.mem_filter.mp hI).2
          have hT : T.card = U.card - A.card := Finset.card_sdiff_of_subset hAU
          have hJ : (I \ A).card = I.card - A.card := Finset.card_sdiff_of_subset hAI
          have h1 := Finset.card_le_card hAI; have h2 := Finset.card_le_card hIU
          congr 1; omega
    rw [hbij, show (∑ J ∈ T.powerset, (-1 : ℝ) ^ (T.card - J.card)) =
        ∑ k ∈ Finset.range (T.card + 1), (T.card.choose k : ℝ) * (-1 : ℝ) ^ (T.card - k) by
      simpa [nsmul_eq_mul, mul_comm] using
        Finset.sum_powerset_apply_card (x := T) (f := fun k ↦ (-1 : ℝ) ^ (T.card - k)),
      show (∑ k ∈ Finset.range (T.card + 1), (T.card.choose k : ℝ) * (-1 : ℝ) ^ (T.card - k)) =
        ((1 : ℝ) + (-1 : ℝ)) ^ T.card by
      rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    simp [hT_ne.card_pos.ne']

private lemma slice_coeff_eq_and_vanish {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : Module.finrank ℝ E = k)
    (F : Fin N → ConvexBody (EuclideanSpace ℝ (Fin N)))
    (S : Finset (Fin N)) (hS_sub : ∀ i ∈ S, (F i : Set (EuclideanSpace ℝ (Fin N))) ⊆ (E : Set _))
    (I' J' : Finset (Fin N)) (hI' : I' ⊆ S) (hJ' : J' ⊆ Sᶜ) :
    let c : Fin (N + 1) → ℝ := fun r ↦
      ∑ g : Fin N → Fin N with (Finset.univ.filter fun a ↦ g a ∈ S).card = (r : ℕ),
        (if Finset.univ.image g ⊆ I' ∪ J' then (1 : ℝ) else 0) *
          mixedVolume (fun a ↦ (F (g a) : Set (EuclideanSpace ℝ (Fin N))))
    (∀ r : Fin (N + 1), k < (r : ℕ) → c r = 0) ∧
    c ⟨k, Nat.lt_succ_of_le (hdim ▸ (Submodule.finrank_le E).trans_eq finrank_euclideanSpace_fin)⟩ =
      volume.real (∑ i ∈ I', ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹'
        (F i : Set (EuclideanSpace ℝ (Fin N))))) *
      volume.real (∑ j ∈ J', ((Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
        (Eᗮ.starProjection '' (F j : Set (EuclideanSpace ℝ (Fin N)))))) := by
  classical
  have hkN : k ≤ N := hdim ▸ (Submodule.finrank_le E).trans_eq finrank_euclideanSpace_fin
  let A : ConvexBody (EuclideanSpace ℝ (Fin N)) := ∑ i ∈ I', F i
  let B : ConvexBody (EuclideanSpace ℝ (Fin N)) := ∑ j ∈ J', F j
  have hA_sub : (A : Set (EuclideanSpace ℝ (Fin N))) ⊆ (E : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [coe_finset_sum_convexBody]
    exact finset_sum_subset_sub E I' (fun i ↦ (F i : Set _)) fun i hi ↦ hS_sub i (hI' hi)
  let c : Fin (N + 1) → ℝ := fun r ↦
    ∑ g : Fin N → Fin N with (Finset.univ.filter fun a ↦ g a ∈ S).card = (r : ℕ),
      (if Finset.univ.image g ⊆ I' ∪ J' then (1 : ℝ) else 0) *
        mixedVolume (fun a ↦ (F (g a) : Set (EuclideanSpace ℝ (Fin N))))
  have hpoly : ∀ t : ℝ, 0 ≤ t →
      volume.real (t • (A : Set (EuclideanSpace ℝ (Fin N))) +
        (B : Set (EuclideanSpace ℝ (Fin N)))) = ∑ r : Fin (N + 1), c r * t ^ (r : ℕ) := by
    intro t ht
    let lam : Fin N → ℝ := fun r ↦ if r ∈ I' then t else if r ∈ J' then 1 else 0
    have hlam : ∀ r, 0 ≤ lam r := fun r ↦ by
      dsimp [lam]; split_ifs <;> [exact ht; exact zero_le_one; exact le_rfl]
    have hdisj : Disjoint I' J' := Finset.disjoint_left.mpr fun r hrI hrJ ↦
      (Finset.mem_compl.mp (hJ' hrJ)) (hI' hrI)
    have hsum_cb : (∑ r : Fin N, lam r • F r : ConvexBody (EuclideanSpace ℝ (Fin N))) =
        t • A + B := by
      rw [ConvexBody.eq_iff_supportFun_eq]; ext f
      rw [supportFun_finset_sum_convexBody, ConvexBody.supportFun_add,
        ConvexBody.supportFun_smul_eq_mul_of_nonneg ht,
        supportFun_finset_sum_convexBody, supportFun_finset_sum_convexBody]
      simp_rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (hlam _)]
      rw [← Finset.sum_subset (Finset.subset_univ (I' ∪ J')) fun r _ hr ↦ by
        have hrI : r ∉ I' := fun h ↦ hr (Finset.mem_union_left _ h)
        have hrJ : r ∉ J' := fun h ↦ hr (Finset.mem_union_right _ h)
        simp [lam, hrI, hrJ], Finset.sum_union hdisj, Finset.mul_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun r hr ↦ by simp [lam, hr])
        (Finset.sum_congr rfl fun r hr ↦ by simp [lam, Finset.disjoint_right.mp hdisj hr, hr])
    have hvol_eq : volume.real (t • (A : Set (EuclideanSpace ℝ (Fin N))) +
          (B : Set (EuclideanSpace ℝ (Fin N)))) =
        volume.real ((∑ r : Fin N, lam r • F r : ConvexBody (EuclideanSpace ℝ (Fin N))) :
          Set (EuclideanSpace ℝ (Fin N))) := by
      rw [hsum_cb, ConvexBody.coe_add, ConvexBody.coe_smul]
    rw [hvol_eq, volumeReal_sum_smul_eq_sum_mixedVolume F hlam]
    have hprod : ∀ g : Fin N → Fin N,
        (∏ a : Fin N, lam (g a)) = (if Finset.univ.image g ⊆ I' ∪ J' then (1 : ℝ) else 0) *
            t ^ (Finset.univ.filter fun a ↦ g a ∈ S).card := fun g ↦ by
      by_cases himg : Finset.univ.image g ⊆ I' ∪ J'
      · simp only [himg, ite_true, one_mul]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a ↦ g a ∈ S)]
        have h1 : (∏ a ∈ Finset.univ.filter (fun a ↦ g a ∈ S), lam (g a)) =
            t ^ (Finset.univ.filter fun a ↦ g a ∈ S).card :=
          (Finset.prod_congr rfl fun a ha ↦ by
            have hgaS : g a ∈ S := (Finset.mem_filter.mp ha).2
            have hgaI : g a ∈ I' := (Finset.mem_union.mp (himg (Finset.mem_image_of_mem g
              (Finset.mem_univ a)))).resolve_right fun hJ ↦ (Finset.mem_compl.mp (hJ' hJ)) hgaS
            simp [lam, hgaI]).trans (Finset.prod_const t)
        have h2 : (∏ a ∈ Finset.univ.filter (fun a ↦ ¬ g a ∈ S), lam (g a)) = 1 :=
          Finset.prod_eq_one fun a ha ↦ by
            have hgaS : g a ∉ S := (Finset.mem_filter.mp ha).2
            have hgaI : g a ∉ I' := fun hI ↦ hgaS (hI' hI)
            have hgaJ : g a ∈ J' := (Finset.mem_union.mp (himg (Finset.mem_image_of_mem g
              (Finset.mem_univ a)))).resolve_left hgaI
            simp [lam, hgaI, hgaJ]
        rw [h1, h2, mul_one]
      · simp only [himg, ite_false, zero_mul]
        rw [Finset.subset_iff] at himg; push Not at himg
        obtain ⟨b, hb, hbU⟩ := himg; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
        have haI : g a ∉ I' := fun h ↦ hbU (Finset.mem_union_left _ h)
        have haJ : g a ∉ J' := fun h ↦ hbU (Finset.mem_union_right _ h)
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [lam, haI, haJ])
    simp_rw [hprod]
    let deg : (Fin N → Fin N) → Fin (N + 1) := fun g ↦
      ⟨(Finset.univ.filter fun a ↦ g a ∈ S).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (N + 1))))
      (g := deg) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul, show Finset.univ.filter (fun g : Fin N → Fin N ↦ deg g = r) =
      Finset.univ.filter (fun g : Fin N → Fin N ↦
        (Finset.univ.filter fun a ↦ g a ∈ S).card = (r : ℕ)) by ext g; simp [deg, Fin.ext_iff]]
    exact Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]; ring
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ ^ k * ∑ r : Fin (N + 1), c r * t ^ (r : ℕ)) atTop
      (𝓝 (volume.real ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹'
            (A : Set (EuclideanSpace ℝ (Fin N)))) *
          volume.real ((Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
            (Eᗮ.starProjection '' (B : Set (EuclideanSpace ℝ (Fin N))))))) :=
    (tendsto_subspace_volumeReal_smul_add E hdim A B hA_sub).congr'
      (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht using by rw [hpoly t ht])
  have hres := poly_coeff_eq_of_tendsto_inv_pow hkN c _ htend
  have hA_pre : (Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹'
        (A : Set (EuclideanSpace ℝ (Fin N))) =
      ∑ i ∈ I', ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹'
        (F i : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [coe_finset_sum_convexBody]
    exact preimage_subtype_finset_sum E I' (fun i ↦ (F i : Set _)) fun i hi ↦ hS_sub i (hI' hi)
  have hB_pre : (Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
        (Eᗮ.starProjection '' (B : Set (EuclideanSpace ℝ (Fin N)))) =
      ∑ j ∈ J', ((Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
        (Eᗮ.starProjection '' (F j : Set (EuclideanSpace ℝ (Fin N))))) := by
    have himg : Eᗮ.starProjection '' (∑ j ∈ J', (F j : Set (EuclideanSpace ℝ (Fin N)))) =
        ∑ j ∈ J', (Eᗮ.starProjection '' (F j : Set (EuclideanSpace ℝ (Fin N)))) :=
      (finset_sum_image_lm J' Eᗮ.starProjection.toLinearMap _).symm
    rw [coe_finset_sum_convexBody, himg]
    exact preimage_subtype_finset_sum Eᗮ J' (fun j ↦ Eᗮ.starProjection '' (F j : Set _))
      fun j _ y ⟨x, _, hyx⟩ ↦ hyx ▸ Eᗮ.starProjection_apply_mem x
  rwa [hA_pre, hB_pre] at hres

private lemma double_polarization_mixedVolume {N : ℕ}
    (F : Fin N → Set (EuclideanSpace ℝ (Fin N))) (S : Finset (Fin N)) :
    (∑ I' ∈ S.powerset, ∑ J' ∈ Sᶜ.powerset,
      (-1 : ℝ) ^ (S.card - I'.card) * (-1 : ℝ) ^ (Sᶜ.card - J'.card) *
        ∑ g : Fin N → Fin N with (Finset.univ.filter fun a ↦ g a ∈ S).card = S.card,
          (if Finset.univ.image g ⊆ I' ∪ J' then (1 : ℝ) else 0) *
            mixedVolume (fun a ↦ F (g a))) =
      (N ! : ℝ) * mixedVolume F := by
  classical
  let G : Finset (Fin N → Fin N) :=
    Finset.univ.filter fun g ↦ (Finset.univ.filter fun a ↦ g a ∈ S).card = S.card
  have hsplit : ∀ (I' J' : Finset (Fin N)) (_ : I' ⊆ S) (_ : J' ⊆ Sᶜ) (g : Fin N → Fin N),
      (if Finset.univ.image g ⊆ I' ∪ J' then (1 : ℝ) else 0) =
        (if Finset.univ.image g ∩ S ⊆ I' then (1 : ℝ) else 0) *
        (if Finset.univ.image g ∩ Sᶜ ⊆ J' then (1 : ℝ) else 0) := fun I' J' hI' hJ' g ↦ by
    have hiff : Finset.univ.image g ⊆ I' ∪ J' ↔
        (Finset.univ.image g ∩ S ⊆ I') ∧ (Finset.univ.image g ∩ Sᶜ ⊆ J') :=
      ⟨fun h ↦ ⟨fun x hx ↦ (Finset.mem_union.mp (h (Finset.mem_inter.mp hx).1)).resolve_right
          fun hxJ ↦ (Finset.mem_compl.mp (hJ' hxJ)) (Finset.mem_inter.mp hx).2,
        fun x hx ↦ (Finset.mem_union.mp (h (Finset.mem_inter.mp hx).1)).resolve_left
          fun hxI ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp hx).2) (hI' hxI)⟩,
       fun ⟨h1, h2⟩ x hx ↦ by
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_left _ (h1 (Finset.mem_inter.mpr ⟨hx, hxS⟩))
        · exact Finset.mem_union_right _
            (h2 (Finset.mem_inter.mpr ⟨hx, Finset.mem_compl.mpr hxS⟩))⟩
    by_cases h1 : Finset.univ.image g ∩ S ⊆ I' <;>
      by_cases h2 : Finset.univ.image g ∩ Sᶜ ⊆ J' <;> simp [hiff, h1, h2]
  have hswap : (∑ I' ∈ S.powerset, ∑ J' ∈ Sᶜ.powerset,
        (-1 : ℝ) ^ (S.card - I'.card) * (-1 : ℝ) ^ (Sᶜ.card - J'.card) *
          ∑ g ∈ G, (if Finset.univ.image g ⊆ I' ∪ J' then (1 : ℝ) else 0) *
            mixedVolume (fun a ↦ F (g a))) =
      ∑ g ∈ G,
        (∑ I' ∈ S.powerset with (Finset.univ.image g ∩ S) ⊆ I', (-1 : ℝ) ^ (S.card - I'.card)) *
        (∑ J' ∈ Sᶜ.powerset with (Finset.univ.image g ∩ Sᶜ) ⊆ J',
          (-1 : ℝ) ^ (Sᶜ.card - J'.card)) * mixedVolume (fun a ↦ F (g a)) := by
    calc _ = ∑ I' ∈ S.powerset, ∑ g ∈ G, ∑ J' ∈ Sᶜ.powerset,
            (-1 : ℝ) ^ (S.card - I'.card) * (-1 : ℝ) ^ (Sᶜ.card - J'.card) *
              ((if Finset.univ.image g ⊆ I' ∪ J' then (1 : ℝ) else 0) *
                mixedVolume (fun a ↦ F (g a))) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm.trans <| Finset.sum_congr rfl fun g _ ↦ by
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun I' hI' ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
          rw [hsplit I' J' (Finset.mem_powerset.mp hI') (Finset.mem_powerset.mp hJ') g]
          by_cases h1 : Finset.univ.image g ∩ S ⊆ I' <;>
            by_cases h2 : Finset.univ.image g ∩ Sᶜ ⊆ J' <;> simp [h1, h2]
  rw [hswap]
  have hterm : ∀ g ∈ G,
      (∑ I' ∈ S.powerset with (Finset.univ.image g ∩ S) ⊆ I', (-1 : ℝ) ^ (S.card - I'.card)) *
      (∑ J' ∈ Sᶜ.powerset with (Finset.univ.image g ∩ Sᶜ) ⊆ J', (-1 : ℝ) ^ (Sᶜ.card - J'.card)) *
      mixedVolume (fun a ↦ F (g a)) =
      if Finset.univ.image g = Finset.univ then mixedVolume (fun a ↦ F (g a)) else 0 := fun g _ ↦ by
    rw [sum_powerset_filter_subset_neg_one_pow S _ Finset.inter_subset_right,
      sum_powerset_filter_subset_neg_one_pow Sᶜ _ Finset.inter_subset_right]
    have hiff : Finset.univ.image g = Finset.univ ↔
        (Finset.univ.image g ∩ S = S) ∧ (Finset.univ.image g ∩ Sᶜ = Sᶜ) :=
      ⟨fun h ↦ by simp [h], fun ⟨h1, h2⟩ ↦ by
        ext x; simp only [Finset.mem_univ, iff_true]
        by_cases hxS : x ∈ S
        · exact (Finset.mem_inter.mp (h1.symm ▸ hxS)).1
        · exact (Finset.mem_inter.mp (h2.symm ▸ Finset.mem_compl.mpr hxS)).1⟩
    by_cases h1 : Finset.univ.image g ∩ S = S <;>
      by_cases h2 : Finset.univ.image g ∩ Sᶜ = Sᶜ <;> simp [hiff, h1, h2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hbij : (∑ g ∈ G.filter (fun g ↦ Finset.univ.image g = Finset.univ),
        mixedVolume (fun a ↦ F (g a))) = ∑ e : Equiv.Perm (Fin N), mixedVolume (F ∘ e) :=
    (Finset.sum_bij (fun (e : Equiv.Perm (Fin N)) _ ↦ (e : Fin N → Fin N))
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩,
            e.apply_symm_apply b⟩)⟩, by
        ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨e.symm b, e.apply_symm_apply b⟩⟩)
      (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
      (fun g hg ↦ by
        have hsurj : Function.Surjective g := fun b ↦ by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp
            ((Finset.mem_filter.mp hg).2.symm ▸ Finset.mem_univ b)
          exact ⟨a, ha⟩
        exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
          Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl).symm
  rw [hbij]; simp_rw [mixedVolume_comp_equiv F]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Dimensionality vanishing**: if strictly more than `Module.finrank ℝ E` bodies among
`F 0, ..., F (N - 1)` lie in the linear subspace `E`, then `mixedVolume F = 0`. -/
theorem mixedVolume_eq_zero_of_card_gt_finrank_submodule {N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (F : Fin N → Set (EuclideanSpace ℝ (Fin N)))
    (hF_conv : ∀ i, Convex ℝ (F i)) (hF_cpt : ∀ i, IsCompact (F i))
    (hF_ne : ∀ i, (F i).Nonempty)
    (S : Finset (Fin N)) (hS_card : Module.finrank ℝ E < S.card)
    (hS_sub : ∀ i ∈ S, F i ⊆ (E : Set (EuclideanSpace ℝ (Fin N)))) :
    mixedVolume F = 0 := by
  let Fcb : Fin N → ConvexBody (EuclideanSpace ℝ (Fin N)) :=
    fun i ↦ ⟨F i, hF_conv i, hF_cpt i, hF_ne i⟩
  have hS_le : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hprod0 : (N ! : ℝ) * mixedVolume F = 0 := by
    rw [← double_polarization_mixedVolume F S]
    refine Finset.sum_eq_zero fun I' hI' ↦ Finset.sum_eq_zero fun J' hJ' ↦ ?_
    have h0 := (slice_coeff_eq_and_vanish E rfl Fcb S hS_sub I' J'
      (Finset.mem_powerset.mp hI') (Finset.mem_powerset.mp hJ')).1
      ⟨S.card, Nat.lt_succ_of_le hS_le⟩ hS_card
    change (-1 : ℝ) ^ (S.card - I'.card) * (-1 : ℝ) ^ (Sᶜ.card - J'.card) * _ = 0
    rw [show (∑ g : Fin N → Fin N with (Finset.univ.filter fun a ↦ g a ∈ S).card = S.card,
        (if Finset.univ.image g ⊆ I' ∪ J' then (1 : ℝ) else 0) * mixedVolume (fun a ↦ F (g a))) = 0
      from h0, mul_zero]
  exact (mul_eq_zero.mp hprod0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))

/-- **Schneider's Subspace Mixed-Volume Factorization Theorem**: for a linear subspace
`E ≤ EuclideanSpace ℝ (Fin N)` of dimension `k` and compact convex nonempty sets
`F : Fin N → Set (EuclideanSpace ℝ (Fin N))` where the `k` bodies indexed by `I` lie in `E`,
`(N.choose k : ℝ) * mixedVolume F` factors into the intrinsic subspace mixed volume on `E` of the
`I`-subfamily times the intrinsic subspace mixed volume on `Eᗮ` of the orthogonal projections onto
`Eᗮ` of the complementary `Iᶜ`-subfamily. -/
theorem choose_mul_mixedVolume_eq_of_subset {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : Module.finrank ℝ E = k)
    (F : Fin N → Set (EuclideanSpace ℝ (Fin N)))
    (hF_conv : ∀ i, Convex ℝ (F i)) (hF_cpt : ∀ i, IsCompact (F i))
    (hF_ne : ∀ i, (F i).Nonempty)
    (I : Finset (Fin N)) (hI_card : I.card = k)
    (hI_sub : ∀ i ∈ I, F i ⊆ (E : Set (EuclideanSpace ℝ (Fin N))))
    (e₁ : Fin k → Fin N) (he₁ : Finset.univ.image e₁ = I)
    (e₂ : Fin (N - k) → Fin N) (he₂ : Finset.univ.image e₂ = Iᶜ) :
    (N.choose k : ℝ) * mixedVolume F =
      subspaceMixedVolume E (F ∘ e₁) *
        subspaceMixedVolume Eᗮ (fun j ↦ Eᗮ.starProjection '' F (e₂ j)) := by
  classical
  have hkN : k ≤ N := hdim ▸ (Submodule.finrank_le E).trans_eq finrank_euclideanSpace_fin
  have hIc_card : Iᶜ.card = N - k := by rw [Finset.card_compl, Fintype.card_fin, hI_card]
  have he₁_inj : Function.Injective e₁ := fun a b hab ↦
    (Finset.card_image_iff.mp (by rw [he₁, hI_card, Finset.card_univ, Fintype.card_fin]))
      (Finset.mem_univ a) (Finset.mem_univ b) hab
  have he₂_inj : Function.Injective e₂ := fun a b hab ↦
    (Finset.card_image_iff.mp (by rw [he₂, hIc_card, Finset.card_univ, Fintype.card_fin]))
      (Finset.mem_univ a) (Finset.mem_univ b) hab
  let Fcb : Fin N → ConvexBody (EuclideanSpace ℝ (Fin N)) :=
    fun i ↦ ⟨F i, hF_conv i, hF_cpt i, hF_ne i⟩
  have hfact : (N ! : ℝ) * mixedVolume F =
      (∑ I' ∈ I.powerset, (-1 : ℝ) ^ (k - I'.card) *
        volume.real (∑ i ∈ I', ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' F i))) *
      (∑ J' ∈ Iᶜ.powerset, (-1 : ℝ) ^ ((N - k) - J'.card) *
        volume.real (∑ j ∈ J', ((Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
          (Eᗮ.starProjection '' F j)))) := by
    rw [← double_polarization_mixedVolume F I, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I' hI' ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
    have h := (slice_coeff_eq_and_vanish E hdim Fcb I hI_sub I' J'
      (Finset.mem_powerset.mp hI') (Finset.mem_powerset.mp hJ')).2
    change (-1 : ℝ) ^ (I.card - I'.card) * (-1 : ℝ) ^ (Iᶜ.card - J'.card) * _ = _
    rw [hI_card, hIc_card]
    have h' : (∑ g : Fin N → Fin N with (Finset.univ.filter fun a ↦ g a ∈ I).card = k,
        (if Finset.univ.image g ⊆ I' ∪ J' then (1 : ℝ) else 0) * mixedVolume (fun a ↦ F (g a))) =
        volume.real (∑ i ∈ I', ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' F i)) *
        volume.real (∑ j ∈ J', ((Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
          (Eᗮ.starProjection '' F j))) := h
    rw [h']; ring
  have hsum_reidx : ∀ (m : ℕ) (U : Finset (Fin N)) (e : Fin m → Fin N)
      (_ : Finset.univ.image e = U) (_ : Function.Injective e) (g : Finset (Fin N) → ℝ),
      (∑ A ∈ U.powerset, (-1 : ℝ) ^ (m - A.card) * g A) =
        ∑ B : Finset (Fin m), (-1 : ℝ) ^ (m - B.card) * g (B.image e) := fun m U e he he_inj g ↦
    (Finset.sum_bij (fun (B : Finset (Fin m)) _ ↦ B.image e)
      (fun B _ ↦ Finset.mem_powerset.mpr (he ▸ Finset.image_subset_image (Finset.subset_univ B)))
      (fun _ _ _ _ h ↦ Finset.image_injective he_inj h)
      (fun A hA ↦ ⟨Finset.univ.filter (fun a ↦ e a ∈ A), Finset.mem_univ _, by
        ext x; exact ⟨fun hx ↦ by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
                                  exact (Finset.mem_filter.mp ha).2,
          fun hxA ↦ by
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (he.symm ▸ Finset.mem_powerset.mp hA hxA)
            exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hxA⟩, rfl⟩⟩⟩)
      fun B _ ↦ by rw [Finset.card_image_of_injective B he_inj]).symm
  have hsum1 : (∑ I' ∈ I.powerset, (-1 : ℝ) ^ (k - I'.card) *
        volume.real (∑ i ∈ I', ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' F i))) =
      (k ! : ℝ) * subspaceMixedVolume E (F ∘ e₁) := by
    rw [hsum_reidx k I e₁ he₁ he₁_inj, subspaceMixedVolume_def,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    exact Finset.sum_congr rfl fun B _ ↦ by
      rw [Finset.sum_image (fun a _ b _ hab ↦ he₁_inj hab)]; rfl
  have hsum2 : (∑ J' ∈ Iᶜ.powerset, (-1 : ℝ) ^ ((N - k) - J'.card) *
        volume.real (∑ j ∈ J', ((Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
          (Eᗮ.starProjection '' F j)))) =
      ((N - k)! : ℝ) * subspaceMixedVolume Eᗮ (fun j ↦ Eᗮ.starProjection '' F (e₂ j)) := by
    rw [hsum_reidx (N - k) Iᶜ e₂ he₂ he₂_inj, subspaceMixedVolume_def,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k)))]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [Finset.sum_image (fun a _ b _ hab ↦ he₂_inj hab)]
  have hfac : ((N.choose k : ℝ) * (k ! : ℝ) * ((N - k)! : ℝ)) = (N ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
  refine mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k)))) ?_
  calc (k ! : ℝ) * ((N - k)! : ℝ) * ((N.choose k : ℝ) * mixedVolume F)
      = ((N.choose k : ℝ) * (k ! : ℝ) * ((N - k)! : ℝ)) * mixedVolume F := by ring
    _ = ((k ! : ℝ) * subspaceMixedVolume E (F ∘ e₁)) *
        (((N - k)! : ℝ) * subspaceMixedVolume Eᗮ (fun j ↦ Eᗮ.starProjection '' F (e₂ j))) := by
        rw [hfac, hfact, hsum1, hsum2]
    _ = _ := by ring

/-- `Sum.elim` specialization of Schneider's subspace mixed-volume factorization theorem in
`EuclideanSpace ℝ (Fin (k + m))`. -/
theorem choose_mul_mixedVolume_sumElim_eq_of_subset {k m : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (k + m)))) (hdim : Module.finrank ℝ E = k)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin (k + m))))
    (B : Fin m → Set (EuclideanSpace ℝ (Fin (k + m))))
    (hA_conv : ∀ i, Convex ℝ (A i)) (hA_cpt : ∀ i, IsCompact (A i))
    (hA_ne : ∀ i, (A i).Nonempty)
    (hA_sub : ∀ i, A i ⊆ (E : Set (EuclideanSpace ℝ (Fin (k + m)))))
    (hB_conv : ∀ j, Convex ℝ (B j)) (hB_cpt : ∀ j, IsCompact (B j))
    (hB_ne : ∀ j, (B j).Nonempty) :
    ((k + m).choose k : ℝ) * mixedVolume (Sum.elim A B ∘ finSumFinEquiv.symm) =
      subspaceMixedVolume E A *
        subspaceMixedVolume Eᗮ (fun j ↦ Eᗮ.starProjection '' B j) := by
  let F : Fin (k + m) → Set (EuclideanSpace ℝ (Fin (k + m))) :=
    Sum.elim A B ∘ finSumFinEquiv.symm
  let e₁ : Fin k → Fin (k + m) := Fin.castAdd m
  let e₂ : Fin (k + m - k) → Fin (k + m) :=
    fun j ↦ Fin.natAdd k (j.cast (Nat.add_sub_cancel_left k m))
  let I : Finset (Fin (k + m)) := Finset.univ.image e₁
  have hFe₁ : F ∘ e₁ = A := funext fun a ↦ by
    change Sum.elim A B (finSumFinEquiv.symm (finSumFinEquiv (.inl a))) = A a
    rw [Equiv.symm_apply_apply]; rfl
  have he₂ : Finset.univ.image e₂ = Iᶜ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl, I, e₁, e₂]
    refine ⟨fun ⟨j, hj⟩ ⟨a, ha⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hv := congrArg Fin.val (ha.trans hj.symm)
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast] at hv; omega
    · have hge : k ≤ (x : ℕ) := by
        by_contra hlt; exact hx ⟨⟨(x : ℕ), Nat.lt_of_not_ge hlt⟩, Fin.ext rfl⟩
      exact ⟨⟨(x : ℕ) - k, by omega⟩, Fin.ext (by simp; omega)⟩
  have h := choose_mul_mixedVolume_eq_of_subset E hdim F
    (fun i ↦ by dsimp [F]; cases finSumFinEquiv.symm i with
      | inl a => exact hA_conv a | inr b => exact hB_conv b)
    (fun i ↦ by dsimp [F]; cases finSumFinEquiv.symm i with
      | inl a => exact hA_cpt a | inr b => exact hB_cpt b)
    (fun i ↦ by dsimp [F]; cases finSumFinEquiv.symm i with
      | inl a => exact hA_ne a | inr b => exact hB_ne b)
    I (by rw [Finset.card_image_of_injective _ (Fin.castAdd_injective k m), Finset.card_univ,
      Fintype.card_fin])
    (fun i hi ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      change (F ∘ e₁) a ⊆ (E : Set _); rw [hFe₁]; exact hA_sub a)
    e₁ rfl e₂ he₂
  rw [h, hFe₁]; congr 1
  have hm : k + m - k = m := Nat.add_sub_cancel_left k m
  have hB_eq : ∀ j : Fin (k + m - k), F (e₂ j) = B (j.cast hm) := fun j ↦ by
    change Sum.elim A B (finSumFinEquiv.symm (finSumFinEquiv (.inr (j.cast hm)))) = B (j.cast hm)
    rw [Equiv.symm_apply_apply]; rfl
  simp_rw [hB_eq]; rw [subspaceMixedVolume_def, subspaceMixedVolume_def]
  rw [show ((k + m - k)! : ℝ)⁻¹ = (m ! : ℝ)⁻¹ by rw [hm]]; congr 1
  refine Fintype.sum_equiv (Equiv.finsetCongr (finCongr hm)) _ _ fun J ↦ ?_
  have hcard : (Equiv.finsetCongr (finCongr hm) J).card = J.card := by
    simp [Equiv.finsetCongr_apply]
  rw [show k + m - k - J.card = m - (Equiv.finsetCongr (finCongr hm) J).card by omega]
  congr 2; rw [Equiv.finsetCongr_apply, Finset.sum_map]; rfl

/-- Binary specialization of Schneider's subspace mixed-volume factorization theorem: for a
`k`-dimensional subspace `E ≤ EuclideanSpace ℝ (Fin N)` and compact convex nonempty sets `A, B`
with `A ⊆ E`, `(N.choose k : ℝ) * mixedVolumePair k A B` equals
`volume.real (Subtype.val ⁻¹' A) * volume.real (Subtype.val ⁻¹' (Eᗮ.starProjection '' B))`. -/
theorem choose_mul_mixedVolumePair_eq_of_subset {N k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : Module.finrank ℝ E = k)
    {A B : Set (EuclideanSpace ℝ (Fin N))}
    (hA_conv : Convex ℝ A) (hA_cpt : IsCompact A) (hA_ne : A.Nonempty)
    (hA_sub : A ⊆ (E : Set (EuclideanSpace ℝ (Fin N))))
    (hB_conv : Convex ℝ B) (hB_cpt : IsCompact B) (hB_ne : B.Nonempty) :
    (N.choose k : ℝ) * mixedVolumePair k A B =
      volume.real ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' A) *
        volume.real ((Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
          (Eᗮ.starProjection '' B)) := by
  have hkN : k ≤ N := hdim ▸ (Submodule.finrank_le E).trans_eq finrank_euclideanSpace_fin
  let Acb : ConvexBody (EuclideanSpace ℝ (Fin N)) := ⟨A, hA_conv, hA_cpt, hA_ne⟩
  let Bcb : ConvexBody (EuclideanSpace ℝ (Fin N)) := ⟨B, hB_conv, hB_cpt, hB_ne⟩
  let c : Fin (N + 1) → ℝ := fun r ↦ (N.choose (r : ℕ) : ℝ) * mixedVolumePair (r : ℕ) A B
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ ^ k * ∑ r : Fin (N + 1), c r * t ^ (r : ℕ)) atTop
      (𝓝 (volume.real ((Subtype.val : E → EuclideanSpace ℝ (Fin N)) ⁻¹' A) *
        volume.real ((Subtype.val : Eᗮ → EuclideanSpace ℝ (Fin N)) ⁻¹'
          (Eᗮ.starProjection '' B)))) :=
    (tendsto_subspace_volumeReal_smul_add E hdim Acb Bcb hA_sub).congr' (by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      congr 1
      have h1 := volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair Acb Bcb ht zero_le_one
      rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul, one_smul] at h1
      rw [h1, Fin.sum_univ_eq_sum_range (fun r ↦ (N.choose r : ℝ) * mixedVolumePair r A B * t ^ r)]
      exact Finset.sum_congr rfl fun r _ ↦ by
        change (N.choose r : ℝ) * t ^ r * 1 ^ (N - r) * mixedVolumePair r A B = _
        rw [one_pow, mul_one]; ring)
  exact (poly_coeff_eq_of_tendsto_inv_pow hkN c _ htend).2

/-! ### 3. Rogers–Shephard simplex reflection mixed-volume formula -/

private lemma mem_smul_coordinateSimplex_iff_sub {m : ℕ} {r : ℝ} (hr : 0 ≤ r) {u : Fin m → ℝ} :
    u ∈ r • TauCeti.coordinateSimplex (Fin m) ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [zero_smul_set ⟨0, (TauCeti.mem_coordinateSimplex _ _).mpr ⟨fun _ ↦ le_rfl, by simp⟩⟩]
    change u = 0 ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 0
    exact ⟨fun hu ↦ by simp [hu], fun ⟨hu0, hsum⟩ ↦ funext fun i ↦
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ hu0 j) (Finset.mem_univ i)).trans hsum) (hu0 i)⟩
  · rw [mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', TauCeti.mem_coordinateSimplex]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ by nlinarith [h0 i, inv_mul_cancel₀ hr_pos.ne'],
      (inv_mul_le_one₀ hr_pos).mp h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (h0 i),
        (inv_mul_le_one₀ hr_pos).mpr h1⟩⟩

private lemma mem_smul_fullSimplex_iff_sub {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ r • TauCeti.fullSimplex n ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r := by
  have hcoe : (u : Fin n → ℝ) ∈ r • TauCeti.coordinateSimplex (Fin n) ↔
      u ∈ r • TauCeti.fullSimplex n := by
    simp only [Set.mem_smul_set]
    exact ⟨fun ⟨v, hv, hv_eq⟩ ↦ ⟨toLp 2 v, TauCeti.mem_fullSimplex_iff.mpr
        ((TauCeti.mem_coordinateSimplex _ _).mp hv), by ext i; exact congrFun hv_eq i⟩,
      fun ⟨v, hv, hv_eq⟩ ↦ ⟨(v : Fin n → ℝ), (TauCeti.mem_coordinateSimplex _ _).mpr
        (TauCeti.mem_fullSimplex_iff.mp hv),
        funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hv_eq⟩⟩
  exact hcoe.symm.trans (mem_smul_coordinateSimplex_iff_sub hr (u := (u : Fin n → ℝ)))

private def orthantSimplexBox {n : ℕ} (a b : ℝ) (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {y : Fin n → ℝ | (∀ i ∈ s, 0 ≤ y i) ∧ (∀ i ∈ sᶜ, y i ≤ 0) ∧
    (∑ i ∈ s, y i) ≤ a ∧ (∑ i ∈ sᶜ, -y i) ≤ b}

private lemma isCompact_orthantSimplexBox {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : Finset (Fin n)) : IsCompact (orthantSimplexBox a b s) := by
  have hclosed : IsClosed (orthantSimplexBox a b s) := by
    rw [show orthantSimplexBox a b s =
        (⋂ i ∈ s, {y : Fin n → ℝ | 0 ≤ y i}) ∩ (⋂ i ∈ sᶜ, {y : Fin n → ℝ | y i ≤ 0}) ∩
        {y : Fin n → ℝ | ∑ i ∈ s, y i ≤ a} ∩ {y : Fin n → ℝ | ∑ i ∈ sᶜ, -y i ≤ b}
      by ext y; simp [orthantSimplexBox, and_assoc]]
    exact (((isClosed_biInter fun i _ ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_biInter fun i _ ↦ isClosed_le (continuous_apply i) continuous_const)).inter
      (isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_le (by fun_prop) continuous_const)
  refine (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := -b) (b := a)).of_isClosed_subset
    hclosed fun y ⟨h1, h2, h3, h4⟩ i _ ↦ ?_
  by_cases his : i ∈ s
  · exact ⟨by linarith [h1 i his], (Finset.single_le_sum h1 his).trans h3⟩
  · have hisc : i ∈ sᶜ := Finset.mem_compl.mpr his
    have hyi : -y i ≤ b :=
      (Finset.single_le_sum (fun j hj ↦ neg_nonneg.mpr (h2 j hj)) hisc).trans h4
    exact ⟨by linarith, by linarith [h2 i hisc]⟩

private lemma preimage_toLp_smul_fullSimplex_eq_iUnion {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
        (a • TauCeti.fullSimplex n + b • (-TauCeti.fullSimplex n)) =
      ⋃ s : Finset (Fin n), orthantSimplexBox a b s := by
  have hmem : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ a • TauCeti.fullSimplex n + b • (-TauCeti.fullSimplex n) ↔
        (∑ i : Fin n, max (x i) 0) ≤ a ∧ (∑ i : Fin n, max (-x i) 0) ≤ b := fun x ↦ by
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      have hv' : -v ∈ TauCeti.fullSimplex n := Set.mem_neg.mp hv
      rw [TauCeti.mem_fullSimplex_iff] at hu hv'
      have hc : ∀ i : Fin n, (a • u + b • v) i = a * u i - b * (-v) i := fun i ↦ by
        simp [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, sub_eq_add_neg]
      constructor
      · exact (Finset.sum_le_sum fun i _ ↦ max_le
            (by rw [hc i]; linarith [mul_nonneg hb (hv'.1 i)]) (mul_nonneg ha (hu.1 i))).trans
          (by rw [← Finset.mul_sum]; nlinarith [hu.2])
      · exact (Finset.sum_le_sum fun i _ ↦ max_le
            (by rw [hc i]; linarith [mul_nonneg ha (hu.1 i)]) (mul_nonneg hb (hv'.1 i))).trans
          (by rw [← Finset.mul_sum]; nlinarith [hv'.2])
    · rintro ⟨hpos, hneg⟩
      let uVec : EuclideanSpace ℝ (Fin n) := toLp 2 (fun i : Fin n ↦ max (x i) 0)
      let vVec : EuclideanSpace ℝ (Fin n) := toLp 2 (fun i : Fin n ↦ max (-x i) 0)
      have hu_m : uVec ∈ a • TauCeti.fullSimplex n :=
        (mem_smul_fullSimplex_iff_sub ha).mpr ⟨fun i ↦ le_max_right (x i) 0, hpos⟩
      have hv_m : vVec ∈ b • TauCeti.fullSimplex n :=
        (mem_smul_fullSimplex_iff_sub hb).mpr ⟨fun i ↦ le_max_right (-x i) 0, hneg⟩
      obtain ⟨v, hv, hv_eq⟩ := Set.mem_smul_set.mp hv_m
      refine ⟨uVec, hu_m, -vVec,
        ⟨-v, Set.neg_mem_neg.mpr hv, by change b • (-v) = -vVec; rw [smul_neg, hv_eq]⟩, ?_⟩
      ext i; simp only [uVec, vVec, PiLp.add_apply, PiLp.neg_apply]
      rcases le_total 0 (x i) with hxi | hxi
      · rw [max_eq_left hxi, max_eq_right (neg_nonpos.mpr hxi), neg_zero, add_zero]
      · rw [max_eq_right hxi, max_eq_left (neg_nonneg.mpr hxi), zero_add, neg_neg]
  ext y; rw [Set.mem_preimage, hmem, Set.mem_iUnion]
  constructor
  · rintro ⟨hpos, hneg⟩
    refine ⟨Finset.univ.filter fun i : Fin n ↦ 0 ≤ y i, fun i hi ↦ (Finset.mem_filter.mp hi).2,
      fun i hi ↦ le_of_not_ge (by simpa [Finset.mem_compl, Finset.mem_filter] using hi), ?_, ?_⟩
    · rw [Finset.sum_filter]
      exact (Finset.sum_congr rfl fun i _ ↦ by
        split_ifs with h
        · exact (max_eq_left h).symm
        · exact (max_eq_right (le_of_not_ge h)).symm).trans_le hpos
    · rw [show (Finset.univ.filter (fun i : Fin n ↦ 0 ≤ y i))ᶜ =
        Finset.univ.filter (fun i : Fin n ↦ ¬ 0 ≤ y i) by ext i; simp, Finset.sum_filter]
      exact (Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : 0 ≤ y i
        · simp [h]
        · simp [h, max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]).trans_le hneg
  · rintro ⟨s, h1, h2, h3, h4⟩
    have hpos : (∑ i : Fin n, max (y i) 0) = ∑ i ∈ s, y i := by
      rw [← Finset.sum_add_sum_compl s, Finset.sum_congr rfl fun i hi ↦ max_eq_left (h1 i hi),
        Finset.sum_eq_zero fun i hi ↦ max_eq_right (h2 i hi), add_zero]
    have hneg : (∑ i : Fin n, max (-y i) 0) = ∑ i ∈ sᶜ, -y i := by
      rw [← Finset.sum_add_sum_compl s,
        Finset.sum_eq_zero fun i hi ↦ max_eq_right (neg_nonpos.mpr (h1 i hi)),
        Finset.sum_congr rfl fun i hi ↦ max_eq_left (neg_nonneg.mpr (h2 i hi)), zero_add]
    exact ⟨hpos ▸ h3, hneg ▸ h4⟩

private lemma volumeReal_orthantSimplexBox {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : Finset (Fin n)) :
    volume.real (orthantSimplexBox a b s) =
      (a ^ s.card / (s.card ! : ℝ)) * (b ^ sᶜ.card / (sᶜ.card ! : ℝ)) := by
  let signFn : Fin n → ℝ → ℝ := fun i ↦ if i ∈ s then id else Neg.neg
  have hsign_inv : ∀ (i : Fin n) (r : ℝ), signFn i (signFn i r) = r := fun i r ↦ by
    dsimp [signFn]; split_ifs <;> simp
  have hsign_meas : Measurable (fun y : Fin n → ℝ ↦ fun i ↦ signFn i (y i)) :=
    measurable_pi_iff.mpr fun i ↦ by
      dsimp [signFn]; split_ifs; · exact measurable_pi_apply i
      · exact (measurable_pi_apply i).neg
  let signMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toEquiv := ⟨fun y i ↦ signFn i (y i), fun y i ↦ signFn i (y i),
        fun y ↦ funext fun i ↦ hsign_inv i (y i), fun y ↦ funext fun i ↦ hsign_inv i (y i)⟩
      measurable_toFun := hsign_meas, measurable_invFun := hsign_meas }
  have hmp_sign : MeasurePreserving signMap volume volume :=
    volume_preserving_pi (f := signFn) fun i ↦ by
      dsimp [signFn]; split_ifs; · exact MeasurePreserving.id (volume : Measure ℝ)
      · exact Measure.measurePreserving_neg (volume : Measure ℝ)
  have hdisj : Disjoint (s : Set (Fin n)) (sᶜ : Finset (Fin n)) :=
    Set.disjoint_left.mpr fun i hi1 hi2 ↦ (Finset.mem_compl.mp hi2) hi1
  let eIdx : Fin s.card ⊕ Fin sᶜ.card ≃ Fin n :=
    (s.equivFin.symm.sumCongr sᶜ.equivFin.symm).trans ((Equiv.Set.union hdisj).symm.trans
      ((Equiv.subtypeEquivRight fun _ : Fin n ↦ by simp).trans (Equiv.Set.univ (Fin n))))
  let Ψ := (signMap.trans (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eIdx).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s.card ⊕ Fin sᶜ.card ↦ ℝ))
  have hmp_Ψ : MeasurePreserving Ψ volume volume :=
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin s.card ⊕ Fin sᶜ.card ↦ ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) eIdx).symm).comp hmp_sign
  have hΨ_fst : ∀ (y : Fin n → ℝ) (i : Fin s.card), (Ψ y).1 i = y (s.equivFin.symm i) :=
    fun y i ↦ by
      change signFn (eIdx (.inl i)) (y (eIdx (.inl i))) = _
      have he : eIdx (.inl i) = (s.equivFin.symm i : Fin n) := rfl
      rw [he]; simp [signFn, (s.equivFin.symm i).2]
  have hΨ_snd : ∀ (y : Fin n → ℝ) (j : Fin sᶜ.card), (Ψ y).2 j = -y (sᶜ.equivFin.symm j) :=
    fun y j ↦ by
      change signFn (eIdx (.inr j)) (y (eIdx (.inr j))) = _
      have he : eIdx (.inr j) = (sᶜ.equivFin.symm j : Fin n) := rfl
      rw [he]; simp [signFn, Finset.mem_compl.mp (sᶜ.equivFin.symm j).2]
  let prodSet : Set ((Fin s.card → ℝ) × (Fin sᶜ.card → ℝ)) :=
    (a • TauCeti.coordinateSimplex (Fin s.card)) ×ˢ (b • TauCeti.coordinateSimplex (Fin sᶜ.card))
  have hpre : Ψ ⁻¹' prodSet = orthantSimplexBox a b s := by
    ext y
    simp only [Set.mem_preimage, prodSet, Set.mem_prod, mem_smul_coordinateSimplex_iff_sub ha,
      mem_smul_coordinateSimplex_iff_sub hb, orthantSimplexBox, Set.mem_ofPred_eq, hΨ_fst, hΨ_snd]
    rw [show (∑ i : Fin s.card, y (s.equivFin.symm i)) = ∑ i ∈ s, y i by
        rw [← Finset.sum_coe_sort s]; exact s.equivFin.symm.sum_comp (fun x : s ↦ y x),
      show (∑ j : Fin sᶜ.card, -y (sᶜ.equivFin.symm j)) = ∑ i ∈ sᶜ, -y i by
        rw [← Finset.sum_coe_sort sᶜ]; exact sᶜ.equivFin.symm.sum_comp (fun x : ↥(sᶜ) ↦ -y x)]
    exact ⟨fun ⟨⟨hp1, h3⟩, ⟨hp2, h4⟩⟩ ↦ ⟨fun i hi ↦ by simpa using hp1 (s.equivFin ⟨i, hi⟩),
        fun i hi ↦ by
          have hle := hp2 (sᶜ.equivFin ⟨i, hi⟩); simp only [Equiv.symm_apply_apply] at hle
          linarith, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨fun i ↦ h1 _ (s.equivFin.symm i).2, h3⟩,
        ⟨fun j ↦ neg_nonneg.mpr (h2 _ (sᶜ.equivFin.symm j).2), h4⟩⟩⟩
  have hvol_cs : ∀ (m : ℕ) {r : ℝ}, 0 ≤ r →
      volume.real (r • TauCeti.coordinateSimplex (Fin m)) = r ^ m / (m ! : ℝ) := fun m r hr ↦ by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hr, Module.finrank_fin_fun,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr m), ← measureReal_def,
      TauCeti.volume_real_coordinateSimplex_fin, div_eq_mul_inv]
  rw [measureReal_def, ← hpre, hmp_Ψ.measure_preimage_equiv prodSet]
  change ((volume.prod volume) prodSet).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    hvol_cs _ ha, hvol_cs _ hb]

private lemma volumeReal_smul_add_smul_neg_fullSimplex (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (a • TauCeti.fullSimplex n + b • (-TauCeti.fullSimplex n)) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 * a ^ j * b ^ (n - j) * volume.real (TauCeti.fullSimplex n) := by
  let D : Set (EuclideanSpace ℝ (Fin n)) :=
    a • TauCeti.fullSimplex n + b • (-TauCeti.fullSimplex n)
  have hD_cpt : IsCompact D :=
    ((TauCeti.isCompact_fullSimplex n).smul a).add ((TauCeti.isCompact_fullSimplex n).neg.smul b)
  have hvol_eq : volume.real D =
      volume.real (⋃ s ∈ (Finset.univ : Finset (Finset (Fin n))), orthantSimplexBox a b s) := by
    have hpre : (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' D =
        ⋃ s ∈ (Finset.univ : Finset (Finset (Fin n))), orthantSimplexBox a b s := by
      rw [show (⋃ s ∈ (Finset.univ : Finset (Finset (Fin n))), orthantSimplexBox a b s) =
          ⋃ s : Finset (Fin n), orthantSimplexBox a b s by simp]
      exact preimage_toLp_smul_fullSimplex_eq_iUnion (n := n) ha hb
    rw [measureReal_def, ← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      hD_cpt.isClosed.measurableSet.nullMeasurableSet, hpre, ← measureReal_def]
  have haed : Pairwise (Function.onFun (AEDisjoint (volume : Measure (Fin n → ℝ)))
      (orthantSimplexBox a b)) := fun s₁ s₂ hne ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, (i ∈ s₁ ∧ i ∉ s₂) ∨ (i ∈ s₂ ∧ i ∉ s₁) := by
      by_contra h; push Not at h
      exact hne (Finset.ext fun i ↦ ⟨fun h1 ↦ (h i).1 h1, fun h2 ↦ (h i).2 h2⟩)
    have hsub : orthantSimplexBox a b s₁ ∩ orthantSimplexBox a b s₂ ⊆
        {y : Fin n → ℝ | y i₀ = 0} := by
      rintro y ⟨⟨h1₁, h2₁, -, -⟩, ⟨h1₂, h2₂, -, -⟩⟩
      rcases hi₀ with ⟨hs₁, hs₂⟩ | ⟨hs₂, hs₁⟩
      · exact le_antisymm (h2₂ i₀ (Finset.mem_compl.mpr hs₂)) (h1₁ i₀ hs₁)
      · exact le_antisymm (h2₁ i₀ (Finset.mem_compl.mpr hs₁)) (h1₂ i₀ hs₂)
    let H : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj i₀)
    have hne_top : H ≠ ⊤ := fun htop ↦ by
      have hmem : Pi.single i₀ (1 : ℝ) ∈ LinearMap.ker (LinearMap.proj (R := ℝ) i₀) :=
        htop ▸ Submodule.mem_top
      have hval : (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i₀ = 0 := LinearMap.mem_ker.mp hmem
      simp at hval
    exact measure_mono_null hsub (Measure.addHaar_submodule volume H hne_top)
  rw [hvol_eq, measureReal_biUnion_finset₀ (haed.set_pairwise _)
    (fun s _ ↦ (isCompact_orthantSimplexBox ha hb s).isClosed.measurableSet.nullMeasurableSet)
    (fun s _ ↦ (isCompact_orthantSimplexBox ha hb s).measure_lt_top.ne)]
  simp_rw [volumeReal_orthantSimplexBox ha hb]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := Finset.card)
    (fun s _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using s.card_le_univ))))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsum_j : (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = j),
        (a ^ s.card / (s.card ! : ℝ)) * (b ^ sᶜ.card / (sᶜ.card ! : ℝ))) =
      ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (a ^ j / (j ! : ℝ)) * (b ^ (n - j) / ((n - j)! : ℝ)) := by
    rw [show (Finset.univ : Finset (Fin n)).powersetCard j =
        Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = j) by
      ext s; simp [Finset.mem_powersetCard]]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsc : s.card = j := (Finset.mem_filter.mp hs).2
    rw [hsc, Finset.card_compl, Fintype.card_fin, hsc]
  rw [hsum_j, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul,
    TauCeti.volume_real_fullSimplex n]
  have hfac : (n.choose j : ℝ) * (j ! : ℝ) * ((n - j)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj_ne : ((n - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hj_ne, hnj_ne, hn_ne]; rw [← hfac]; ring

/-- **Rogers–Shephard Simplex Reflection Mixed-Volume Formula (standard simplex)**:
for every `n : ℕ` and `k ≤ n`, `mixedVolumePair k (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n)`
equals `(n.choose k : ℝ) * volume.real (TauCeti.fullSimplex n)`. -/
theorem mixedVolumePair_fullSimplex_neg {n k : ℕ} (hk : k ≤ n) :
    mixedVolumePair k (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n) =
      (n.choose k : ℝ) * volume.real (TauCeti.fullSimplex n) := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    ⟨TauCeti.fullSimplex n, TauCeti.convex_fullSimplex n, TauCeti.isCompact_fullSimplex n,
      TauCeti.fullSimplex_nonempty n⟩
  let L : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    ⟨-TauCeti.fullSimplex n, (TauCeti.convex_fullSimplex n).neg,
      (TauCeti.isCompact_fullSimplex n).neg, (TauCeti.fullSimplex_nonempty n).neg⟩
  let d : Fin (n + 1) → ℝ := fun j ↦
    (n.choose (j : ℕ) : ℝ) * mixedVolumePair (j : ℕ) (TauCeti.fullSimplex n)
        (-TauCeti.fullSimplex n) -
      (n.choose (j : ℕ) : ℝ) ^ 2 * volume.real (TauCeti.fullSimplex n)
  have hzero_poly : ∀ a : ℝ, 0 ≤ a → ∑ j : Fin (n + 1), d j * a ^ (j : ℕ) = 0 := fun a ha ↦ by
    have hv1 := volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair K L ha zero_le_one
    have hv2 := volumeReal_smul_add_smul_neg_fullSimplex n ha zero_le_one
    rw [show ((a • K + (1 : ℝ) • L : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) =
        a • TauCeti.fullSimplex n + (1 : ℝ) • (-TauCeti.fullSimplex n) by
      rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul]; rfl] at hv1
    have hdiff : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          mixedVolumePair j (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n) * a ^ j) =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 * volume.real (TauCeti.fullSimplex n) * a ^ j := by
      rw [← hv1.trans (Finset.sum_congr rfl fun j _ ↦ by
        change (n.choose j : ℝ) * a ^ j * 1 ^ (n - j) *
          mixedVolumePair j (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n) = _
        rw [one_pow, mul_one]; ring)]
      exact hv2.trans (Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]; ring)
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      ((n.choose j : ℝ) * mixedVolumePair j (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n) -
        (n.choose j : ℝ) ^ 2 * volume.real (TauCeti.fullSimplex n)) * a ^ j)]
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hdiff, sub_self]
  have ⟨hd_gt, hd_0⟩ := poly_coeff_eq_of_tendsto_inv_pow (Nat.zero_le n) d 0
    (tendsto_const_nhds.congr' (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
                                   rw [pow_zero, one_mul, hzero_poly t ht]))
  have hdk : d ⟨k, Nat.lt_succ_of_le hk⟩ = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · exact hd_0
    · exact hd_gt ⟨k, Nat.lt_succ_of_le hk⟩ hk_pos
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne') ?_
  dsimp [d] at hdk; linarith [sq (n.choose k : ℝ)]

/-- **Rogers–Shephard Simplex Reflection Mixed-Volume Formula**: for any full-dimensional simplex
`K ⊆ EuclideanSpace ℝ (Fin n)` (`Convex.IsSimplex K`) and every `k ≤ n`,
`mixedVolumePair k K (-K) = (n.choose k : ℝ) * volume.real K`. -/
theorem IsSimplex.mixedVolumePair_neg {n k : ℕ} (hk : k ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsSimplex K) :
    mixedVolumePair k K (-K) = (n.choose k : ℝ) * volume.real K := by
  obtain ⟨_, s, rfl⟩ := isSimplex_iff.mp hK
  let s' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n :=
    s.reindex (finCongr (congrArg (· + 1) finrank_euclideanSpace_fin))
  rw [show s.closedSimplex = s'.closedSimplex by
    rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def, s.reindex_range_points]]
  let p₀ : EuclideanSpace ℝ (Fin n) := s'.points 0
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := s'.coordLinear
  have hK_eq : s'.closedSimplex = p₀ +ᵥ (T '' TauCeti.fullSimplex n) := by
    rw [← s'.image_coordMap_fullSimplex]; ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨T x, ⟨x, hx, rfl⟩, hxy ▸ (s'.coordMap_eq_add_coordLinear x).symm⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy ▸ s'.coordMap_eq_add_coordLinear x⟩⟩
  have hnegK_eq : -s'.closedSimplex = (-p₀) +ᵥ (T '' (-TauCeti.fullSimplex n)) := by
    rw [hK_eq]; ext y; simp only [Set.mem_neg, Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨T (-x), ⟨-x, by simpa using hx, rfl⟩, by
        rw [map_neg]; have h1 := congrArg Neg.neg hxy; rwa [neg_neg, neg_add] at h1⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨T (-x), ⟨-x, Set.mem_neg.mp hx, rfl⟩, by
        rw [map_neg, ← hxy]; abel⟩⟩
  have hvol : volume.real s'.closedSimplex =
      |LinearMap.det T| * volume.real (TauCeti.fullSimplex n) := by
    rw [hK_eq, Measure.real, measure_vadd, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]
  rw [mixedVolumePair_def, hvol]
  have hvadd : (fun i : Fin n ↦ if (i : ℕ) < k then s'.closedSimplex else -s'.closedSimplex) =
      fun i : Fin n ↦ (if (i : ℕ) < k then p₀ else -p₀) +ᵥ
        (T '' (if (i : ℕ) < k then TauCeti.fullSimplex n else -TauCeti.fullSimplex n)) :=
    funext fun i ↦ by split_ifs <;> [exact hK_eq; exact hnegK_eq]
  rw [hvadd, mixedVolume_vadd, mixedVolume_image_linearMap T, ← mixedVolumePair_def,
    mixedVolumePair_fullSimplex_neg hk]; ring

/-! ### 4. Concrete witnesses in `ℝ²` -/

private lemma isCompact_rect_fin_two (u v : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 u ∧ x 1 ∈ Set.Icc 0 v} := by
  rw [show {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 u ∧ x 1 ∈ Set.Icc 0 v} =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ''
        (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Icc 0 u else Set.Icc 0 v) by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
    exact ⟨fun hx ↦ ⟨WithLp.equiv 2 (Fin 2 → ℝ) x, fun i ↦ by fin_cases i <;> simp [hx.1, hx.2],
      rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨by simpa using hy 0, by simpa using hy 1⟩⟩]
  exact (isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))

private lemma coord_seg_fin_two_props (a : ℝ) (ha : 0 ≤ a) :
    let E : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc 0 a ∧ x 1 = 0}
    Module.finrank ℝ E = 1 ∧ Convex ℝ L ∧ IsCompact L ∧ L.Nonempty ∧
      L ⊆ (E : Set (EuclideanSpace ℝ (Fin 2))) ∧
      L = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 a ∧ x 1 ∈ Set.Icc 0 0} := by
  intro E L
  have hL_eq : L = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 a ∧ x 1 ∈ Set.Icc 0 0} := by
    ext x; simp [L, Set.Icc_self]
  refine ⟨finrank_span_singleton fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at h0,
    fun x hx y hy r s hr hs hrs ↦ ⟨(convex_Icc 0 a) hx.1 hy.1 hr hs hrs,
      by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2, hy.2, mul_zero, add_zero]⟩,
    hL_eq ▸ isCompact_rect_fin_two a 0, ⟨0, ⟨⟨le_rfl, ha⟩, rfl⟩⟩,
    fun x hx ↦ (Submodule.mem_span_singleton).mpr
      ⟨x 0, by ext i; fin_cases i <;> simp [PiLp.smul_apply, EuclideanSpace.single, hx.2]⟩, hL_eq⟩

/-- Subspace mixed-volume factorization witness in `EuclideanSpace ℝ (Fin 2)`: for
`E = ℝ ∙ e₀`, `L = [0, a] × {0} ⊆ E`, and `M = [0, c] × [0, d]` (`a, c, d ≥ 0`),
`2 * V(L, M) = V_E(L) * V_{Eᗮ}(π_{Eᗮ}(M)) = a * d`. -/
theorem subspaceMixedVolume_coord_fin_two {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let E : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc 0 a ∧ x 1 = 0}
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc 0 c ∧ x 1 ∈ Set.Icc 0 d}
    2 * mixedVolumePair 1 L M =
      subspaceMixedVolume E (fun _ : Fin 1 ↦ L) *
        subspaceMixedVolume Eᗮ (fun _ : Fin 1 ↦ Eᗮ.starProjection '' M) ∧
    2 * mixedVolumePair 1 L M = a * d := by
  intro E L M
  obtain ⟨hdimE, hL_conv, hL_cpt, hL_ne, hL_sub, hL_eq⟩ := coord_seg_fin_two_props a ha
  have hM_conv : Convex ℝ M := fun x hx y hy r s hr hs hrs ↦
    ⟨(convex_Icc 0 c) hx.1 hy.1 hr hs hrs, (convex_Icc 0 d) hx.2 hy.2 hr hs hrs⟩
  have hfact := choose_mul_mixedVolume_eq_of_subset E hdimE
    (fun i : Fin 2 ↦ if (i : ℕ) < 1 then L else M)
    (fun i ↦ by fin_cases i <;> [exact hL_conv; exact hM_conv])
    (fun i ↦ by fin_cases i <;> [exact hL_cpt; exact isCompact_rect_fin_two c d])
    (fun i ↦ by fin_cases i <;> [exact hL_ne; exact ⟨0, ⟨⟨le_rfl, hc⟩, ⟨le_rfl, hd⟩⟩⟩])
    ({(0 : Fin 2)} : Finset (Fin 2)) (by decide)
    (fun i hi ↦ by
      have hi0 : i = 0 := Finset.mem_singleton.mp hi; subst hi0
      simpa only [Fin.val_zero, zero_lt_one, ite_true] using hL_sub)
    (fun _ : Fin 1 ↦ (0 : Fin 2)) (by decide) (fun _ : Fin (2 - 1) ↦ (1 : Fin 2)) (by decide)
  have hval : 2 * mixedVolumePair 1 L M = a * d := by
    change 2 * mixedVolumePair 1 {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 a ∧ x 1 = 0} M = _
    rw [hL_eq, mixedVolumePair_one_rectangle_fin_two ha le_rfl hc hd]; ring
  refine ⟨?_, hval⟩; rw [mixedVolumePair_def]
  have h1 : ((fun i : Fin 2 ↦ if (i : ℕ) < 1 then L else M) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) =
      fun _ : Fin 1 ↦ L := funext fun _ ↦ rfl
  have h2 : (fun _ : Fin (2 - 1) ↦
      Eᗮ.starProjection '' (if ((1 : Fin 2) : ℕ) < 1 then L else M)) =
      fun _ : Fin 1 ↦ Eᗮ.starProjection '' M := funext fun _ ↦ by simp
  rw [h1, h2] at hfact; simpa [Nat.choose_one_right] using hfact

/-- Simplex reflection mixed-volume witness in `EuclideanSpace ℝ (Fin 2)`: `V(Δ₂, -Δ₂) = 1`. -/
theorem mixedVolumePair_fullSimplex_two_neg :
    mixedVolumePair 1 (TauCeti.fullSimplex 2) (-TauCeti.fullSimplex 2) = 1 := by
  rw [mixedVolumePair_fullSimplex_neg (by omega), TauCeti.volume_real_fullSimplex 2]; norm_num

/-- Dimensionality vanishing witness in `EuclideanSpace ℝ (Fin 2)`: for the unit coordinate
segment `L₀ = [0, 1] × {0} ⊆ ℝ ∙ e₀`, `V(L₀, L₀) = 0`. -/
theorem mixedVolume_eq_zero_coord_line_fin_two :
    let L₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0}
    mixedVolume (fun _ : Fin 2 ↦ L₀) = 0 := by
  dsimp only; obtain ⟨hdimE, hL0c, hL0k, hL0n, hL0s, _⟩ := coord_seg_fin_two_props 1 zero_le_one
  exact mixedVolume_eq_zero_of_card_gt_finrank_submodule _ _ (fun _ ↦ hL0c) (fun _ ↦ hL0k)
    (fun _ ↦ hL0n) Finset.univ (by rw [hdimE, Finset.card_univ, Fintype.card_fin]; omega)
    (fun _ _ ↦ hL0s)
end Convex
