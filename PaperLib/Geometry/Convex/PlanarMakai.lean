module

public import PaperLib.Geometry.Convex.OrthogonalShadow
public import PaperLib.Geometry.Convex.Polytope.MakaiVolume

import PaperLib.Geometry.Convex.ConvexJoin
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Planar Makai Inequality, Symmetric Mahler Inequality, and Lassak's Inscribed Bound

Planar lower bounds for the Makai and Mahler volume products in any two-dimensional real inner
product space, together with Lassak's bounding-chord area inequality and concrete witnesses:

- **Lassak's inscribed-chord bound** (`Convex.exists_four_mem_volumeReal_le_abs_areaForm`): every
  planar full-dimensional convex body `K` contains four points `p₁, p₂, p₃, p₄ ∈ K` satisfying
  `volume.real K ≤ |o.areaForm (p₃ - p₁) (p₄ - p₂)|`.
- **Planar Makai theorem (`d = 2`)** (`Convex.three_div_two_le_makaiVolume_of_finrank_two`,
  `Convex.makaiConjecture_two`): for every full-dimensional convex body `K` in any two-dimensional
  real inner product space, `3 / 2 ≤ makaiVolume K`, yielding an unconditional proof of
  `Convex.MakaiConjecture 2` under standard Lean axioms.
- **Planar symmetric Mahler theorem (`d = 2`)**
  (`Convex.eight_le_volumeReal_mul_oneSidedPolar_of_finrank_two`,
  `Convex.symmetricMahlerConjecture_two`): for every origin-symmetric (`-K = K`) planar
  full-dimensional convex body `K`, `8 ≤ volume.real K * volume.real (oneSidedPolar K)`
  (equivalently `2 ≤ makaiVolume K`), proving `Convex.SymmetricMahlerConjecture 2`.
- **Concrete benchmarks and sharpness witnesses**: equality on `TauCeti.fullSimplex 2` (`3 / 2`)
  and `Convex.symmUnitCube 2` (`2`, Mahler product `8`); strict inequality on
  `Metric.closedBall 0 1` (`π ^ 2 / 4 > 3 / 2`, Mahler product `π ^ 2 > 8`); necessity of
  origin-symmetry for `2 ≤ makaiVolume K` and of nonempty interior for `3 / 2 ≤ makaiVolume K`.

## Main declarations

- `Convex.exists_four_mem_volumeReal_le_abs_areaForm`.
- `Convex.three_div_two_le_makaiVolume_of_finrank_two`, `Convex.makaiConjecture_two`.
- `Convex.eight_le_volumeReal_mul_oneSidedPolar_of_finrank_two`,
  `Convex.symmetricMahlerConjecture_two`.
- `Convex.makaiVolume_closedBall_two`, `Convex.makaiConjecture_two_strict_closedBall`,
  `Convex.exists_not_symmetric_makaiVolume_lt_two`,
  `Convex.exists_empty_interior_makaiVolume_zero`.
-/

public section

open Module MeasureTheory Set
open scoped EuclideanGeometry InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Disjoint-interior volume additivity, planar volume helpers, and Lassak's bound -/

section PlanarHelpers

private lemma volumeReal_biUnion_of_pairwise_null {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} (s : Finset ι) (S : ι → Set E)
    (hcpt : ∀ i ∈ s, IsCompact (S i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → volume (S i ∩ S j) = 0) :
    volume.real (⋃ i ∈ s, S i) = ∑ i ∈ s, volume.real (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.real]
  | @insert a t ha ih =>
    have hcpt_t : ∀ i ∈ t, IsCompact (S i) := fun i hi ↦ hcpt i (Finset.mem_insert_of_mem hi)
    have hdisj_t : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → volume (S i ∩ S j) = 0 := fun i hi j hj hij ↦
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have ih' := ih hcpt_t hdisj_t
    have hcpt_a : IsCompact (S a) := hcpt a (Finset.mem_insert_self a t)
    have hcpt_U : IsCompact (⋃ i ∈ t, S i) := t.isCompact_biUnion hcpt_t
    have hinter : volume (S a ∩ ⋃ i ∈ t, S i) = 0 := by
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff t.countable_toSet).mpr fun j hj ↦ ?_
      exact hdisj a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ ha (h ▸ hj))
    have hunion : volume (S a ∪ ⋃ i ∈ t, S i) = volume (S a) + volume (⋃ i ∈ t, S i) := by
      have h := measure_union_add_inter (μ := volume) (S a) hcpt_U.isClosed.measurableSet
      rw [hinter, add_zero] at h
      exact h
    rw [Finset.set_biUnion_insert, measureReal_def, hunion,
      ENNReal.toReal_add hcpt_a.measure_lt_top.ne hcpt_U.measure_lt_top.ne,
      ← measureReal_def, ← measureReal_def, ih', Finset.sum_insert ha]

private lemma volumeReal_triangle_finTwo (a b c : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ (Set.range ![a, b, c])) =
      2⁻¹ * |EuclideanGeometry.stdPlaneOrientation.areaForm (b - a) (c - a)| := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![a, b, c]
  have hvol := volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap p
  let bas := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M := LinearMap.toMatrix bas bas (vertexDiffLinearMap p)
  have hdet : LinearMap.det (vertexDiffLinearMap p) = M.det :=
    (LinearMap.det_toMatrix bas (vertexDiffLinearMap p)).symm
  have hM (k j : Fin 2) : M k j = p k.castSucc j - p k.succ j := by
    rw [show M k j = bas.repr (vertexDiffLinearMap p (bas j)) k from
      LinearMap.toMatrix_apply bas bas (vertexDiffLinearMap p) k j,
      show bas j = EuclideanSpace.single j 1 by simp [bas]]
    simp [bas, EuclideanSpace.basisFun_repr, vertexDiffLinearMap_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
  have hdet_eq : M.det = EuclideanGeometry.stdPlaneOrientation.areaForm (b - a) (c - a) := by
    rw [Matrix.det_fin_two, hM 0 0, hM 0 1, hM 1 0, hM 1 1]
    simp [p, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    ring
  rw [hvol, hdet, hdet_eq]; norm_num [Nat.factorial]

private noncomputable def finTwoBasisEquiv (e₁ e₂ : EuclideanSpace ℝ (Fin 2))
    (hd : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun z ↦ z 0 • e₁ + z 1 • e₂
    invFun := fun z ↦
      !₂[(z 0 * e₂ 1 - z 1 * e₂ 0) / (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0),
        (e₁ 0 * z 1 - e₁ 1 * z 0) / (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0)]
    map_add' := fun x y ↦ by simp [add_smul]; abel
    map_smul' := fun c x ↦ by simp [smul_add, smul_smul]
    left_inv := fun z ↦ by
      have hd' : e₁ 0 * e₂ 1 - e₂ 0 * e₁ 1 ≠ 0 := fun h ↦ hd (by linear_combination h)
      ext i; revert i; rw [Fin.forall_fin_two]; constructor
      · dsimp; field_simp [hd, hd']; ring
      · dsimp; field_simp [hd, hd']; ring
    right_inv := fun z ↦ by
      have hd'' : e₂ 1 * e₁ 0 - e₂ 0 * e₁ 1 ≠ 0 := fun h ↦ hd (by linear_combination h)
      ext i; revert i; rw [Fin.forall_fin_two]; constructor
      · dsimp; field_simp [hd'']; ring
      · dsimp; field_simp [hd'']; ring }

private lemma finTwoBasisEquiv_apply (e₁ e₂ : EuclideanSpace ℝ (Fin 2))
    (hd : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    finTwoBasisEquiv e₁ e₂ hd z = z 0 • e₁ + z 1 • e₂ := rfl

private lemma finTwoBasisEquiv_areaForm (e₁ e₂ : EuclideanSpace ℝ (Fin 2))
    (hd : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0) (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm
        (finTwoBasisEquiv e₁ e₂ hd u) (finTwoBasisEquiv e₁ e₂ hd v) =
      (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) * EuclideanGeometry.stdPlaneOrientation.areaForm u v := by
  simp only [finTwoBasisEquiv_apply, EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma volume_line_zero_finTwo (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hf : f ≠ 0) (c : ℝ) : volume {x : EuclideanSpace ℝ (Fin 2) | f x = c} = 0 := by
  by_cases hne : ({x : EuclideanSpace ℝ (Fin 2) | f x = c}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hker : LinearMap.ker f ≠ ⊤ := fun h ↦ hf (LinearMap.ker_eq_top.mp h)
    have himg : x₀ +ᵥ (LinearMap.ker f : Set (EuclideanSpace ℝ (Fin 2))) =
        {x : EuclideanSpace ℝ (Fin 2) | f x = c} := by
      ext x; simp only [mem_vadd_set, SetLike.mem_coe, LinearMap.mem_ker, vadd_eq_add,
        mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz, rfl⟩; rw [map_add, hx₀, hz, add_zero]
      · intro hx; exact ⟨x - x₀, by rw [map_sub, hx, hx₀, sub_self], add_sub_cancel x₀ x⟩
    rw [← himg, measure_vadd, Measure.addHaar_submodule volume _ hker]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma coord_eq_null {c : ℝ} (i : Fin 2) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x i = c} = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
  have hf : f ≠ 0 := fun h ↦ by
    have := congrArg (fun g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ ↦
      g (EuclideanSpace.single i 1)) h
    simp [f] at this
  exact volume_line_zero_finTwo f hf c

private lemma coord_add_eq_null (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = c} = 0 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := p0.toLinearMap + p1.toLinearMap
  have hf : f ≠ 0 := fun h ↦ by
    have := congrArg (fun g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ ↦ g !₂[1, 0]) h
    simp [f, p0, p1] at this
  exact volume_line_zero_finTwo f hf c

private lemma coord_sub_eq_null (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x 0 - x 1 = c} = 0 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := p0.toLinearMap - p1.toLinearMap
  have hf : f ≠ 0 := fun h ↦ by
    have := congrArg (fun g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ ↦ g !₂[1, 0]) h
    simp [f, p0, p1] at this
  exact volume_line_zero_finTwo f hf c

private lemma volumeReal_triangle_zero (p q : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ (Set.range ![(0 : EuclideanSpace ℝ (Fin 2)), p, q])) =
      2⁻¹ * |p 0 * q 1 - p 1 * q 0| := by
  rw [volumeReal_triangle_finTwo]
  simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]

private lemma isCompact_triangle_finTwo (a b c : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (convexHull ℝ (Set.range ![a, b, c])) :=
  (Set.finite_range ![a, b, c]).isCompact.convexHull

private lemma convex_linear_Ici (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | c ≤ f x} :=
  (convex_Ici c).linear_preimage f

private lemma convex_linear_Iic (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | f x ≤ c} :=
  (convex_Iic c).linear_preimage f

private noncomputable def proj0L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap

private noncomputable def proj1L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap

private noncomputable def projAddL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := proj0L + proj1L

private noncomputable def projSubL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := proj0L - proj1L

private noncomputable def quadrant (q : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  match q with
  | 0 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  | 1 => {x | x 0 ≤ 0 ∧ 0 ≤ x 1}
  | 2 => {x | x 0 ≤ 0 ∧ x 1 ≤ 0}
  | 3 => {x | 0 ≤ x 0 ∧ x 1 ≤ 0}

private lemma quadrant_inter_null {q₁ q₂ : Fin 4} (hq : q₁ ≠ q₂) :
    volume (quadrant q₁ ∩ quadrant q₂) = 0 := by
  have hsub : quadrant q₁ ∩ quadrant q₂ ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ∪
      {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by
    intro x ⟨hx1, hx2⟩
    fin_cases q₁ <;> fin_cases q₂ <;> try exact (hq rfl).elim
    all_goals
      simp only [quadrant, mem_ofPred_eq, mem_union] at hx1 hx2 ⊢
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  exact measure_mono_null hsub (measure_union_null (coord_eq_null 0) (coord_eq_null 1))

/-- **Lassak's bounding-chord area inequality**: every full-dimensional planar convex body `K`
contains four points `p₁, p₂, p₃, p₄ ∈ K` satisfying
`volume.real K ≤ |o.areaForm (p₃ - p₁) (p₄ - p₂)|`. -/
theorem exists_four_mem_volumeReal_le_abs_areaForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2)) {K : Set E}
    (hK : IsConvexBody K) :
    ∃ p₁ p₂ p₃ p₄ : E,
      p₁ ∈ K ∧ p₂ ∈ K ∧ p₃ ∈ K ∧ p₄ ∈ K ∧
      volume.real K ≤ |o.areaForm (p₃ - p₁) (p₄ - p₂)| := by
  have hK_prod : IsCompact (K ×ˢ K) := hK.isCompact.prod hK.isCompact
  have hK_prod_ne : (K ×ˢ K).Nonempty := hK.nonempty.prod hK.nonempty
  obtain ⟨⟨p₁, p₃⟩, hp₁₃, hmax⟩ := hK_prod.exists_isMaxOn hK_prod_ne
    (continuous_fst.dist continuous_snd).continuousOn
  have hp₁ : p₁ ∈ K := hp₁₃.1
  have hp₃ : p₃ ∈ K := hp₁₃.2
  have hp₁₃_ne : p₃ - p₁ ≠ 0 := by
    intro h0
    have heq : p₁ = p₃ := (sub_eq_zero.mp h0).symm
    obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have hx_mem : x₀ ∈ K := interior_subset hx₀
    have hnorm0 : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 0 := fun x hx y hy ↦ by
      have h1 := hmax (⟨hx, hy⟩ : (x, y) ∈ K ×ˢ K)
      dsimp only at h1
      rwa [← heq, dist_self] at h1
    let v : E := (stdOrthonormalBasis ℝ E) ⟨0, by rw [(Fact.out : Module.finrank ℝ E = 2)]; decide⟩
    have hv_norm : ‖v‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 _
    let x' : E := x₀ + (r / 2) • v
    have hx'_mem : x' ∈ K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show x' - x₀ = (r / 2) • v by dsimp [x']; abel,
        norm_smul, Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
      linarith
    have hdist : dist x₀ x' = r / 2 := by
      rw [dist_eq_norm, show x₀ - x' = -((r / 2) • v) by dsimp [x']; abel, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
    have := hnorm0 x₀ hx_mem x' hx'_mem
    linarith
  let u : E := p₃ - p₁
  obtain ⟨e, he, hu_dir⟩ : ∃ e : E, ‖e‖ = 1 ∧ u = ‖u‖ • e :=
    ⟨‖u‖⁻¹ • u, norm_smul_inv_norm hp₁₃_ne,
      by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp₁₃_ne), one_smul]⟩
  let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)))
      (finCongr (by rw [(Fact.out : Module.finrank ℝ E = 2), finrank_euclideanSpace_fin]))
  let e' : E := U.symm (ConvexBody.planarRot90 (U e))
  have he' : ‖e'‖ = 1 := by simp [e', he]
  have hee' : ⟪e, e'⟫_ℝ = 0 := by
    rw [← U.inner_map_map, show U e' = ConvexBody.planarRot90 (U e) by simp [e'],
      real_inner_comm, ConvexBody.inner_planarRot90_self]
  have harea_ee' : |o.areaForm e e'| = 1 := by
    have h1 := o.inner_sq_add_areaForm_sq e e'
    rw [he, he', hee'] at h1
    rcases le_total 0 (o.areaForm e e') with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith
    · rw [abs_of_nonpos h0]; nlinarith
  have he'_cont : Continuous fun x : E ↦ ⟪e', x⟫_ℝ := continuous_const.inner continuous_id
  obtain ⟨p₂, hp₂, hp₂_min⟩ := hK.isCompact.exists_isMinOn hK.nonempty he'_cont.continuousOn
  obtain ⟨p₄, hp₄, hp₄_max⟩ := hK.isCompact.exists_isMaxOn hK.nonempty he'_cont.continuousOn
  have he_bounds : ∀ x ∈ K, ⟪e, p₁⟫_ℝ ≤ ⟪e, x⟫_ℝ ∧ ⟪e, x⟫_ℝ ≤ ⟪e, p₃⟫_ℝ := fun x hx ↦ by
    have h1 : dist x p₃ ≤ dist p₁ p₃ := hmax (⟨hx, hp₃⟩ : (x, p₃) ∈ K ×ˢ K)
    have h2 : dist p₁ x ≤ dist p₁ p₃ := hmax (⟨hp₁, hx⟩ : (p₁, x) ∈ K ×ˢ K)
    have hdist_p₁p₃ : dist p₁ p₃ = ‖u‖ := by rw [dist_eq_norm, norm_sub_rev]
    have h_inner_p₁p₃ : ⟪e, p₃⟫_ℝ - ⟪e, p₁⟫_ℝ = ‖u‖ := by
      rw [← inner_sub_right, show p₃ - p₁ = u from rfl]
      nth_rw 1 [hu_dir]
      rw [real_inner_smul_right e e ‖u‖, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    constructor
    · by_contra hlt; rw [not_le] at hlt
      have hge : ‖u‖ < ⟪e, p₃ - x⟫_ℝ := by rw [inner_sub_right]; linarith
      have hnorm_le : ‖p₃ - x‖ ≤ ‖u‖ := by
        rw [dist_eq_norm, norm_sub_rev, hdist_p₁p₃] at h1; exact h1
      have hinner_le : ⟪e, p₃ - x⟫_ℝ ≤ ‖p₃ - x‖ := by
        have := abs_real_inner_le_norm e (p₃ - x)
        rw [he, one_mul] at this; exact (abs_le.mp this).2
      linarith
    · by_contra hlt; rw [not_le] at hlt
      have hge : ‖u‖ < ⟪e, x - p₁⟫_ℝ := by rw [inner_sub_right]; linarith
      have hnorm_le : ‖x - p₁‖ ≤ ‖u‖ := by
        rw [dist_eq_norm, norm_sub_rev, hdist_p₁p₃] at h2; exact h2
      have hinner_le : ⟪e, x - p₁⟫_ℝ ≤ ‖x - p₁‖ := by
        have := abs_real_inner_le_norm e (x - p₁)
        rw [he, one_mul] at this; exact (abs_le.mp this).2
      linarith
  let φ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] E :=
    { toFun := fun z ↦ z 0 • e + z 1 • e'
      map_add' := fun x y ↦ by simp [add_smul]; abel
      map_smul' := fun c x ↦ by simp [smul_add, smul_smul]
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        change ‖z 0 • e + z 1 • e'‖ ^ 2 = ‖z‖ ^ 2
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          he, he', mul_one, mul_one, real_inner_smul_left, real_inner_smul_right, hee',
          mul_zero, mul_zero, mul_zero, add_zero, sq_abs, sq_abs,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs] }
  have he'e : ⟪e', e⟫_ℝ = 0 := by rw [real_inner_comm]; exact hee'
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    refine ⟨!₂[⟪e, x⟫_ℝ, ⟪e', x⟫_ℝ], ?_⟩
    have hee_self : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have he'e'_self : ⟪e', e'⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he', one_pow]
    have hx_sub : x - (⟪e, x⟫_ℝ • e + ⟪e', x⟫_ℝ • e') = 0 := by
      have horth1 : ⟪e, x - (⟪e, x⟫_ℝ • e + ⟪e', x⟫_ℝ • e')⟫_ℝ = 0 := by
        rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hee_self, hee']; ring
      have horth2 : ⟪e', x - (⟪e, x⟫_ℝ • e + ⟪e', x⟫_ℝ • e')⟫_ℝ = 0 := by
        rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          he'e, he'e'_self]; ring
      let w := x - (⟪e, x⟫_ℝ • e + ⟪e', x⟫_ℝ • e')
      by_contra hw0
      have hlin : LinearIndependent ℝ ![e, e', w] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hc' : c 0 • e + c 1 • e' + c 2 • w = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hc
        have hi0 := congrArg (fun v ↦ ⟪e, v⟫_ℝ) hc'
        have hi1 := congrArg (fun v ↦ ⟪e', v⟫_ℝ) hc'
        have hi2 := congrArg (fun v ↦ ⟪w, v⟫_ℝ) hc'
        have hwe : ⟪w, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth1
        have hwe' : ⟪w, e'⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth2
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hee_self, hee', horth1, inner_zero_right] at hi0
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, he'e, he'e'_self, horth2, inner_zero_right] at hi1
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hwe, hwe', real_inner_self_eq_norm_sq, inner_zero_right] at hi2
        have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
        have hc0 : c 0 = 0 := by linarith
        have hc1 : c 1 = 0 := by linarith
        have hc2 : c 2 = 0 := by nlinarith
        fin_cases i <;> [exact hc0; exact hc1; exact hc2]
      have hle := hlin.fintype_card_le_finrank
      rw [Fintype.card_fin, (Fact.out : Module.finrank ℝ E = 2)] at hle; omega
    have hxy := (sub_eq_zero.mp hx_sub).symm
    have hval : φ !₂[⟪e, x⟫_ℝ, ⟪e', x⟫_ℝ] = ⟪e, x⟫_ℝ • e + ⟪e', x⟫_ℝ • e' := rfl
    rw [hval]; exact hxy
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofSurjective φ hφ_surj
  let R₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | z 0 ∈ Icc ⟪e, p₁⟫_ℝ ⟪e, p₃⟫_ℝ ∧ z 1 ∈ Icc ⟪e', p₂⟫_ℝ ⟪e', p₄⟫_ℝ}
  have hK_sub : K ⊆ Φ '' R₀ := fun x hx ↦ by
    have hz := Φ.apply_symm_apply x
    refine ⟨Φ.symm x, ?_, hz⟩
    have h01 : (Φ.symm x) 0 = ⟪e, x⟫_ℝ ∧ (Φ.symm x) 1 = ⟪e', x⟫_ℝ := by
      have h1 := congrArg (fun v : E ↦ ⟪e, v⟫_ℝ) hz
      have h2 := congrArg (fun v : E ↦ ⟪e', v⟫_ℝ) hz
      have hΦz (w : EuclideanSpace ℝ (Fin 2)) : Φ w = w 0 • e + w 1 • e' := rfl
      have hee_self : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
      have he'e'_self : ⟪e', e'⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he', one_pow]
      rw [hΦz, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hee_self, hee', mul_one, mul_zero, add_zero] at h1
      rw [hΦz, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        he'e, mul_zero, zero_add, he'e'_self, mul_one] at h2
      exact ⟨h1, h2⟩
    exact ⟨by rw [h01.1]; exact he_bounds x hx, by rw [h01.2]; exact ⟨hp₂_min hx, hp₄_max hx⟩⟩
  have hvol_R₀ : volume.real R₀ = (⟪e, p₃⟫_ℝ - ⟪e, p₁⟫_ℝ) * (⟪e', p₄⟫_ℝ - ⟪e', p₂⟫_ℝ) := by
    let Bpi : Set (Fin 2 → ℝ) := Set.univ.pi ![Icc ⟪e, p₁⟫_ℝ ⟪e, p₃⟫_ℝ, Icc ⟪e', p₂⟫_ℝ ⟪e', p₄⟫_ℝ]
    have hpre : R₀ = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Bpi := by
      ext z; simp [Bpi, R₀, Fin.forall_fin_two]
    have hvol_pi : volume Bpi =
        volume (Icc ⟪e, p₁⟫_ℝ ⟪e, p₃⟫_ℝ) * volume (Icc ⟪e', p₂⟫_ℝ ⟪e', p₄⟫_ℝ) := by
      rw [show Bpi = Set.univ.pi ![Icc ⟪e, p₁⟫_ℝ ⟪e, p₃⟫_ℝ, Icc ⟪e', p₂⟫_ℝ ⟪e', p₄⟫_ℝ] from rfl,
        volume_pi, Measure.pi_pi, Fin.prod_univ_two]
      rfl
    have hmeas : MeasurableSet Bpi :=
      MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
    rw [measureReal_def, hpre,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
        hmeas.nullMeasurableSet,
      hvol_pi, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      Real.volume_real_Icc, Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr (he_bounds p₃ hp₃).1),
      max_eq_left (sub_nonneg.mpr (hp₂_min hp₄))]
  have harea_eq : |o.areaForm (p₃ - p₁) (p₄ - p₂)| =
      (⟪e, p₃⟫_ℝ - ⟪e, p₁⟫_ℝ) * (⟪e', p₄⟫_ℝ - ⟪e', p₂⟫_ℝ) := by
    have hdec1 : p₃ - p₁ = (⟪e, p₃⟫_ℝ - ⟪e, p₁⟫_ℝ) • e := by
      have h1 : ⟪e, p₃⟫_ℝ - ⟪e, p₁⟫_ℝ = ‖u‖ := by
        rw [← inner_sub_right, show p₃ - p₁ = u from rfl]
        nth_rw 1 [hu_dir]
        rw [real_inner_smul_right e e ‖u‖, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      rw [h1]; exact hu_dir
    have hdec2 : p₄ - p₂ = ⟪e, p₄ - p₂⟫_ℝ • e + (⟪e', p₄⟫_ℝ - ⟪e', p₂⟫_ℝ) • e' := by
      have hz := (Φ.apply_symm_apply (p₄ - p₂)).symm
      have h01 : (Φ.symm (p₄ - p₂)) 0 = ⟪e, p₄ - p₂⟫_ℝ ∧
          (Φ.symm (p₄ - p₂)) 1 = ⟪e', p₄ - p₂⟫_ℝ := by
        have h1 := congrArg (fun v : E ↦ ⟪e, v⟫_ℝ) hz.symm
        have h2 := congrArg (fun v : E ↦ ⟪e', v⟫_ℝ) hz.symm
        have hΦz (w : EuclideanSpace ℝ (Fin 2)) : Φ w = w 0 • e + w 1 • e' := rfl
        rw [hΦz, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one, hee', mul_zero, add_zero] at h1
        rw [hΦz, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          he'e, mul_zero, zero_add, real_inner_self_eq_norm_sq, he', one_pow, mul_one] at h2
        exact ⟨h1, h2⟩
      have hΦz (w : EuclideanSpace ℝ (Fin 2)) : Φ w = w 0 • e + w 1 • e' := rfl
      nth_rw 1 [hz]
      rw [hΦz, h01.1, h01.2, inner_sub_right, inner_sub_right]
    rw [hdec1, hdec2, map_smul, map_add, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      o.areaForm_apply_self, mul_zero, mul_zero, zero_add, abs_mul, abs_mul, harea_ee', mul_one,
      abs_of_nonneg (sub_nonneg.mpr (he_bounds p₃ hp₃).1),
      abs_of_nonneg (sub_nonneg.mpr (hp₂_min hp₄))]; ring
  have hR₀_cpt : IsCompact R₀ := by
    have himg : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ''
        Set.univ.pi ![Icc ⟪e, p₁⟫_ℝ ⟪e, p₃⟫_ℝ, Icc ⟪e', p₂⟫_ℝ ⟪e', p₄⟫_ℝ] = R₀ := by
      ext z; exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ ⟨hw 0 trivial, hw 1 trivial⟩,
        fun ⟨hz0, hz1⟩ ↦ ⟨z.ofLp, fun i _ ↦ by fin_cases i <;> assumption, rfl⟩⟩
    rw [← himg]
    exact (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc).image
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))
  refine ⟨p₁, p₂, p₃, p₄, hp₁, hp₂, hp₃, hp₄, ?_⟩
  calc volume.real K ≤ volume.real (Φ '' R₀) :=
        measureReal_mono hK_sub (hR₀_cpt.image Φ.continuous).measure_lt_top.ne
    _ = volume.real R₀ := by
        rw [measureReal_def, measureReal_def, volume_image_linearIsometryEquiv Φ]
    _ = |o.areaForm (p₃ - p₁) (p₄ - p₂)| := by rw [hvol_R₀, harea_eq]

end PlanarHelpers

/-! ### 2. Planar Makai inequality (`d = 2`) -/

section PlanarMakaiTheorem

private lemma makaiK_pairwise_null (TK : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)))
    (h0 : TK 0 ⊆ {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1})
    (h1 : TK 1 ⊆ quadrant 1) (h2 : TK 2 ⊆ quadrant 3)
    (h3 : TK 3 ⊆ {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1}) :
    ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      i ≠ j → volume (TK i ∩ TK j) = 0 := by
  let qmap : Fin 4 → Fin 4 := ![0, 1, 3, 0]
  have hq : ∀ i : Fin 4, TK i ⊆ quadrant (qmap i) := fun i ↦ by
    fin_cases i
    · exact fun x hx ↦ ⟨(h0 hx).1, (h0 hx).2.1⟩
    · exact h1
    · exact h2
    · exact fun x hx ↦ ⟨(h3 hx).1, (h3 hx).2.1⟩
  intro i _ j _ hij
  by_cases hqm : qmap i = qmap j
  · fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals try exact absurd hqm (by decide)
    · exact measure_mono_null (fun x hx ↦ le_antisymm (h0 hx.1).2.2 (h3 hx.2).2.2)
        (coord_add_eq_null 1)
    · exact measure_mono_null (fun x hx ↦ le_antisymm (h0 hx.2).2.2 (h3 hx.1).2.2)
        (coord_add_eq_null 1)
  · exact measure_mono_null (inter_subset_inter (hq i) (hq j)) (quadrant_inter_null hqm)

private lemma makaiQ_pairwise_null (TQ : Fin 6 → Set (EuclideanSpace ℝ (Fin 2)))
    (h0 : TQ 0 ⊆ {x | 0 ≤ x 1 ∧ x 1 ≤ x 0})
    (h1 : TQ 1 ⊆ {x | 0 ≤ x 0 ∧ x 0 ≤ x 1})
    (h2 : TQ 2 ⊆ quadrant 1)
    (h3 : TQ 3 ⊆ {x | x 1 ≤ 0 ∧ x 0 ≤ x 1})
    (h4 : TQ 4 ⊆ {x | x 0 ≤ 0 ∧ x 1 ≤ x 0})
    (h5 : TQ 5 ⊆ quadrant 3) :
    ∀ i ∈ (Finset.univ : Finset (Fin 6)), ∀ j ∈ (Finset.univ : Finset (Fin 6)),
      i ≠ j → volume (TQ i ∩ TQ j) = 0 := by
  let qmap : Fin 6 → Fin 4 := ![0, 0, 1, 2, 2, 3]
  have hq : ∀ i : Fin 6, TQ i ⊆ quadrant (qmap i) := by
    intro i; fin_cases i
    · exact fun x hx ↦ ⟨(h0 hx).1.trans (h0 hx).2, (h0 hx).1⟩
    · exact fun x hx ↦ ⟨(h1 hx).1, (h1 hx).1.trans (h1 hx).2⟩
    · exact h2
    · exact fun x hx ↦ ⟨(h3 hx).2.trans (h3 hx).1, (h3 hx).1⟩
    · exact fun x hx ↦ ⟨(h4 hx).1, (h4 hx).2.trans (h4 hx).1⟩
    · exact h5
  intro i _ j _ hij
  by_cases hqm : qmap i = qmap j
  · fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals try exact absurd hqm (by decide)
    · exact measure_mono_null (fun x hx ↦ show x 0 - x 1 = 0 by
        linarith [(h0 hx.1).2, (h1 hx.2).2]) (coord_sub_eq_null 0)
    · exact measure_mono_null (fun x hx ↦ show x 0 - x 1 = 0 by
        linarith [(h1 hx.1).2, (h0 hx.2).2]) (coord_sub_eq_null 0)
    · exact measure_mono_null (fun x hx ↦ show x 0 - x 1 = 0 by
        linarith [(h3 hx.1).2, (h4 hx.2).2]) (coord_sub_eq_null 0)
    · exact measure_mono_null (fun x hx ↦ show x 0 - x 1 = 0 by
        linarith [(h4 hx.1).2, (h3 hx.2).2]) (coord_sub_eq_null 0)
  · exact measure_mono_null (inter_subset_inter (hq i) (hq j)) (quadrant_inter_null hqm)

private lemma planar_makai_in_euclidean_finTwo {K₁ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₁ : IsConvexBody K₁) : 3 / 2 ≤ makaiVolume K₁ := by
  let S₃ := K₁ ×ˢ (K₁ ×ˢ K₁)
  have hS₃_cpt : IsCompact S₃ := hK₁.isCompact.prod (hK₁.isCompact.prod hK₁.isCompact)
  have hS₃_ne : S₃.Nonempty := hK₁.nonempty.prod (hK₁.nonempty.prod hK₁.nonempty)
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ |EuclideanGeometry.stdPlaneOrientation.areaForm (p.2.1 - p.1) (p.2.2 - p.1)|
  have hf_cont : Continuous f := by
    simp only [f, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    fun_prop
  obtain ⟨⟨v₀, v₁, v₂⟩, hv_mem, hv_max⟩ := hS₃_cpt.exists_isMaxOn hS₃_ne hf_cont.continuousOn
  have hv₀ : v₀ ∈ K₁ := hv_mem.1
  have hv₁ : v₁ ∈ K₁ := hv_mem.2.1
  have hv₂ : v₂ ∈ K₁ := hv_mem.2.2
  let d : ℝ := EuclideanGeometry.stdPlaneOrientation.areaForm (v₁ - v₀) (v₂ - v₀)
  have hd_pos : 0 < |d| := by
    obtain ⟨x₀, hx₀⟩ := hK₁.nonempty_interior
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have h0 : x₀ ∈ K₁ := interior_subset hx₀
    have h1 : x₀ + !₂[r / 2, 0] ∈ K₁ := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show x₀ + !₂[r / 2, 0] - x₀ = !₂[r / 2, 0] by abel,
        ← sq_lt_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp; nlinarith [sq_abs r]
    have h2 : x₀ + !₂[0, r / 2] ∈ K₁ := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show x₀ + !₂[0, r / 2] - x₀ = !₂[0, r / 2] by abel,
        ← sq_lt_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp; nlinarith [sq_abs r]
    have hle := hv_max (⟨h0, h1, h2⟩ : (x₀, x₀ + !₂[r / 2, 0], x₀ + !₂[0, r / 2]) ∈ S₃)
    have hf_eq : f (x₀, x₀ + !₂[r / 2, 0], x₀ + !₂[0, r / 2]) = (r / 2) ^ 2 := by
      have hs1 : (x₀ + !₂[r / 2, 0]) - x₀ = !₂[r / 2, 0] := by abel
      have hs2 : (x₀ + !₂[0, r / 2]) - x₀ = !₂[0, r / 2] := by abel
      simp only [f, hs1, hs2, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      simp [abs_of_pos (by positivity : 0 < r / 2), sq]
    have hf_pos : 0 < f (x₀, x₀ + !₂[r / 2, 0], x₀ + !₂[0, r / 2]) := by
      rw [hf_eq]; positivity
    exact hf_pos.trans_le hle
  have hd_ne : d ≠ 0 := abs_pos.mp hd_pos
  let e₁ := v₁ - v₀
  let e₂ := v₂ - v₀
  have hd' : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0 := by
    rw [← EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; exact hd_ne
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := finTwoBasisEquiv e₁ e₂ hd'
  let A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ v₀)
  let K' : Set (EuclideanSpace ℝ (Fin 2)) := A.symm '' K₁
  have hK' : IsConvexBody K' := hK₁.image_affineEquiv A.symm
  have hmakai_eq : makaiVolume K' = makaiVolume K₁ := makaiVolume_image_affineEquiv A.symm K₁
  have hA0 : A !₂[(0 : ℝ), 0] = v₀ := by
    have hL0 : L !₂[(0 : ℝ), 0] = 0 := by simp [L, finTwoBasisEquiv_apply]
    change L !₂[(0 : ℝ), 0] + v₀ = v₀
    rw [hL0, zero_add]
  have hA1 : A !₂[(1 : ℝ), 0] = v₁ := by
    have hL1 : L !₂[(1 : ℝ), 0] = e₁ := by simp [L, finTwoBasisEquiv_apply]
    change L !₂[(1 : ℝ), 0] + v₀ = v₁
    rw [hL1]; simp [e₁]
  have hA2 : A !₂[(0 : ℝ), 1] = v₂ := by
    have hL2 : L !₂[(0 : ℝ), 1] = e₂ := by simp [L, finTwoBasisEquiv_apply]
    change L !₂[(0 : ℝ), 1] + v₀ = v₂
    rw [hL2]; simp [e₂]
  have h0_mem : !₂[(0 : ℝ), 0] ∈ K' := ⟨v₀, hv₀, by rw [← hA0, A.symm_apply_apply]⟩
  have h1_mem : !₂[(1 : ℝ), 0] ∈ K' := ⟨v₁, hv₁, by rw [← hA1, A.symm_apply_apply]⟩
  have h2_mem : !₂[(0 : ℝ), 1] ∈ K' := ⟨v₂, hv₂, by rw [← hA2, A.symm_apply_apply]⟩
  have harea_A (u v : EuclideanSpace ℝ (Fin 2)) :
      EuclideanGeometry.stdPlaneOrientation.areaForm (L u) (L v) =
        d * EuclideanGeometry.stdPlaneOrientation.areaForm u v := by
    simpa [d, e₁, e₂] using finTwoBasisEquiv_areaForm e₁ e₂ hd' u v
  have harea_le (x y z : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ K') (hy : y ∈ K') (hz : z ∈ K') :
      |EuclideanGeometry.stdPlaneOrientation.areaForm (y - x) (z - x)| ≤ 1 := by
    obtain ⟨x₁, hx₁, rfl⟩ := hx
    obtain ⟨y₁, hy₁, rfl⟩ := hy
    obtain ⟨z₁, hz₁, rfl⟩ := hz
    have hL_sub (p q : EuclideanSpace ℝ (Fin 2)) : L (A.symm p - A.symm q) = p - q := by
      have h1 : L (A.symm p) + v₀ = p := A.apply_symm_apply p
      have h2 : L (A.symm q) + v₀ = q := A.apply_symm_apply q
      rw [map_sub]
      calc L (A.symm p) - L (A.symm q)
          = (L (A.symm p) + v₀) - (L (A.symm q) + v₀) := by abel
        _ = p - q := by rw [h1, h2]
    have hmax1 := hv_max (⟨hx₁, hy₁, hz₁⟩ : (x₁, y₁, z₁) ∈ S₃)
    dsimp [f] at hmax1
    rw [show |EuclideanGeometry.stdPlaneOrientation.areaForm (v₁ - v₀) (v₂ - v₀)| = |d| from rfl,
      ← hL_sub y₁ x₁, ← hL_sub z₁ x₁, harea_A, abs_mul] at hmax1
    exact le_of_mul_le_mul_left (by simpa [mul_one] using hmax1) hd_pos
  have hx_bounds (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ K') :
      -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 2 := by
    have h1 : |x 1| ≤ 1 := by
      simpa [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] using
        harea_le !₂[0, 0] !₂[1, 0] x h0_mem h1_mem hx
    have h0 : |x 0| ≤ 1 := by
      simpa [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] using
        harea_le !₂[0, 0] !₂[0, 1] x h0_mem h2_mem hx
    have h2 : |1 - (x 0 + x 1)| ≤ 1 := by
      have h := harea_le !₂[1, 0] !₂[0, 1] x h1_mem h2_mem hx
      rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] at h
      have hval : (!₂[(0 : ℝ), 1] - !₂[(1 : ℝ), 0]) 0 * (x - !₂[(1 : ℝ), 0]) 1 -
          (!₂[(0 : ℝ), 1] - !₂[(1 : ℝ), 0]) 1 * (x - !₂[(1 : ℝ), 0]) 0 =
          1 - (x 0 + x 1) := by
        simp; ring
      rw [hval] at h
      exact h
    exact ⟨(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h1).1, (abs_le.mp h1).2,
      by linarith [(abs_le.mp h2).2], by linarith [(abs_le.mp h2).1]⟩
  obtain ⟨pa, hpa_mem, hpa_min⟩ := hK'.isCompact.exists_isMinOn hK'.nonempty
    (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn
  obtain ⟨pb, hpb_mem, hpb_min⟩ := hK'.isCompact.exists_isMinOn hK'.nonempty
    (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn
  obtain ⟨pc, hpc_mem, hpc_max⟩ := hK'.isCompact.exists_isMaxOn hK'.nonempty
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.add
      (EuclideanSpace.proj (1 : Fin 2)).continuous).continuousOn
  let a : ℝ := -(pa 0)
  let b : ℝ := -(pb 1)
  let c : ℝ := pc 0 + pc 1 - 1
  have hpa_le0 : pa 0 ≤ 0 := by simpa using hpa_min h0_mem
  have hpb_le0 : pb 1 ≤ 0 := by simpa using hpb_min h0_mem
  have hpc_ge1 : 1 ≤ pc 0 + pc 1 := by simpa using hpc_max h1_mem
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [(hx_bounds pa hpa_mem).1]
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith [(hx_bounds pb hpb_mem).2.2.1]
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith [(hx_bounds pc hpc_mem).2.2.2.2.2]
  have hpa_y : 0 ≤ pa 1 := by linarith [(hx_bounds pa hpa_mem).2.2.2.2.1]
  have hpb_x : 0 ≤ pb 0 := by linarith [(hx_bounds pb hpb_mem).2.2.2.2.1]
  have hpc_0 : 0 ≤ pc 0 := by linarith [(hx_bounds pc hpc_mem).2.2.2.1]
  have hpc_1 : 0 ≤ pc 1 := by linarith [(hx_bounds pc hpc_mem).2.1]
  let TK : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![convexHull ℝ (Set.range ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]]),
      convexHull ℝ (Set.range ![!₂[(0 : ℝ), 0], !₂[(0 : ℝ), 1], pa]),
      convexHull ℝ (Set.range ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], pb]),
      convexHull ℝ (Set.range ![!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1], pc])]
  have hTK_sub : (⋃ i ∈ (Finset.univ : Finset (Fin 4)), TK i) ⊆ K' := by
    intro x hx; rw [Set.mem_iUnion₂] at hx; obtain ⟨i, -, hx⟩ := hx
    fin_cases i <;> refine convexHull_min (fun _ hy ↦ ?_) hK'.convex hx <;>
      · rcases hy with ⟨k, rfl⟩; fin_cases k <;>
          first
          | exact h0_mem | exact h1_mem | exact h2_mem
          | exact hpa_mem | exact hpb_mem | exact hpc_mem
  have hTK_cpt (i : Fin 4) : IsCompact (TK i) := by
    fin_cases i <;> exact isCompact_triangle_finTwo _ _ _
  have hTK_sector0 : TK 0 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp)
      ((convex_linear_Ici proj0L 0).inter
        ((convex_linear_Ici proj1L 0).inter (convex_linear_Iic projAddL 1)))
  have hTK_sector1 : TK 1 ⊆ quadrant 1 :=
    convexHull_min (by
        rintro _ ⟨k, rfl⟩; fin_cases k <;>
          [simp [quadrant]; simp [quadrant]; exact ⟨hpa_le0, hpa_y⟩])
      ((convex_linear_Iic proj0L 0).inter (convex_linear_Ici proj1L 0))
  have hTK_sector2 : TK 2 ⊆ quadrant 3 :=
    convexHull_min (by
        rintro _ ⟨k, rfl⟩; fin_cases k <;>
          [simp [quadrant]; simp [quadrant]; exact ⟨hpb_x, hpb_le0⟩])
      ((convex_linear_Ici proj0L 0).inter (convex_linear_Iic proj1L 0))
  have hTK_sector3 : TK 3 ⊆
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1} :=
    convexHull_min (by
        rintro _ ⟨k, rfl⟩; fin_cases k <;> [simp; simp; exact ⟨hpc_0, hpc_1, hpc_ge1⟩])
      ((convex_linear_Ici proj0L 0).inter
        ((convex_linear_Ici proj1L 0).inter (convex_linear_Ici projAddL 1)))
  have hTK_disj := makaiK_pairwise_null TK hTK_sector0 hTK_sector1 hTK_sector2 hTK_sector3
  have hvol_K' : 2⁻¹ * (1 + a + b + c) ≤ volume.real K' := by
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), volume.real (TK i) =
        2⁻¹ * (1 + a + b + c) := by
      rw [Fin.sum_univ_four]
      have hv0 : volume.real (TK 0) = 2⁻¹ := by
        rw [show TK 0 = convexHull ℝ (Set.range ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]])
          from rfl, volumeReal_triangle_finTwo]
        simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      have hv1 : volume.real (TK 1) = 2⁻¹ * a := by
        rw [show TK 1 = convexHull ℝ (Set.range ![!₂[(0 : ℝ), 0], !₂[(0 : ℝ), 1], pa]) from rfl,
          volumeReal_triangle_finTwo]
        simp only [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Fin.isValue,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_zero, zero_mul, one_mul, zero_sub, abs_neg]
        rw [show |pa 0| = a from by
          rw [show pa 0 = -a by dsimp [a]; ring, abs_neg, abs_of_nonneg ha0]]
      have hv2 : volume.real (TK 2) = 2⁻¹ * b := by
        rw [show TK 2 = convexHull ℝ (Set.range ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], pb]) from rfl,
          volumeReal_triangle_finTwo]
        simp only [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Fin.isValue,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_zero, one_mul, zero_mul]
        rw [show |pb 1| = b from by
          rw [show pb 1 = -b by dsimp [b]; ring, abs_neg, abs_of_nonneg hb0]]
      have hv3 : volume.real (TK 3) = 2⁻¹ * c := by
        rw [show TK 3 = convexHull ℝ (Set.range ![!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1], pc]) from rfl,
          volumeReal_triangle_finTwo]
        simp only [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Fin.isValue,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_zero, one_mul, zero_sub]
        rw [show |-1 * pc 1 - (pc 0 - 1)| = c from by
          rw [show -1 * pc 1 - (pc 0 - 1) = -c by dsimp [c]; ring, abs_neg, abs_of_nonneg hc0]]
      rw [hv0, hv1, hv2, hv3]; ring
    rw [← hsum, ← volumeReal_biUnion_of_pairwise_null Finset.univ TK (fun i _ ↦ hTK_cpt i) hTK_disj]
    exact measureReal_mono hTK_sub hK'.isCompact.measure_lt_top.ne
  let Q' := InnerProductSpace.oneSidedPolar (K' - K')
  have hQ'_conv : Convex ℝ Q' := InnerProductSpace.convex_oneSidedPolar (K' - K')
  let q₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 + a)⁻¹, 0]
  let q₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 + c)⁻¹, (1 + c)⁻¹]
  let q₃ : EuclideanSpace ℝ (Fin 2) := !₂[0, (1 + b)⁻¹]
  have ha_pos : 0 < 1 + a := by linarith
  have hb_pos : 0 < 1 + b := by linarith
  have hc_pos : 0 < 1 + c := by linarith
  have hq₁_mem : q₁ ∈ Q' := by
    rw [mem_oneSidedPolar_sub_self_iff]; intro x hx y hy
    have hpy : pa 0 ≤ y 0 := by simpa using hpa_min hy
    have hya : -a ≤ y 0 := by dsimp [a]; linarith
    have hx1 : x 0 ≤ 1 := (hx_bounds x hx).2.1
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [q₁, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    calc ((1 + a)⁻¹ * x 0 + 0 * x 1) - ((1 + a)⁻¹ * y 0 + 0 * y 1)
        = (x 0 - y 0) * (1 + a)⁻¹ := by ring
      _ ≤ (1 + a) * (1 + a)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ha_pos.le)
      _ = 1 := mul_inv_cancel₀ ha_pos.ne'
  have hq₁_neg : -q₁ ∈ Q' := by
    rw [mem_oneSidedPolar_sub_self_iff]; intro x hx y hy
    have h1 := mem_oneSidedPolar_sub_self_iff.mp hq₁_mem y hy x hx
    rw [inner_neg_right, inner_neg_right]; linarith
  have hq₂_mem : q₂ ∈ Q' := by
    rw [mem_oneSidedPolar_sub_self_iff]; intro x hx y hy
    have hpx : x 0 + x 1 ≤ pc 0 + pc 1 := by simpa using hpc_max hx
    have hxc : x 0 + x 1 ≤ 1 + c := by dsimp [c]; linarith
    have hy0 := (hx_bounds y hy).2.2.2.2.1
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [q₂, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    calc ((1 + c)⁻¹ * x 0 + (1 + c)⁻¹ * x 1) - ((1 + c)⁻¹ * y 0 + (1 + c)⁻¹ * y 1)
        = ((x 0 + x 1) - (y 0 + y 1)) * (1 + c)⁻¹ := by ring
      _ ≤ (1 + c) * (1 + c)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hc_pos.le)
      _ = 1 := mul_inv_cancel₀ hc_pos.ne'
  have hq₂_neg : -q₂ ∈ Q' := by
    rw [mem_oneSidedPolar_sub_self_iff]; intro x hx y hy
    have h1 := mem_oneSidedPolar_sub_self_iff.mp hq₂_mem y hy x hx
    rw [inner_neg_right, inner_neg_right]; linarith
  have hq₃_mem : q₃ ∈ Q' := by
    rw [mem_oneSidedPolar_sub_self_iff]; intro x hx y hy
    have hpy : pb 1 ≤ y 1 := by simpa using hpb_min hy
    have hyb : -b ≤ y 1 := by dsimp [b]; linarith
    have hx1 := (hx_bounds x hx).2.2.2.1
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [q₃, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    calc (0 * x 0 + (1 + b)⁻¹ * x 1) - (0 * y 0 + (1 + b)⁻¹ * y 1)
        = (x 1 - y 1) * (1 + b)⁻¹ := by ring
      _ ≤ (1 + b) * (1 + b)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hb_pos.le)
      _ = 1 := mul_inv_cancel₀ hb_pos.ne'
  have hq₃_neg : -q₃ ∈ Q' := by
    rw [mem_oneSidedPolar_sub_self_iff]; intro x hx y hy
    have h1 := mem_oneSidedPolar_sub_self_iff.mp hq₃_mem y hy x hx
    rw [inner_neg_right, inner_neg_right]; linarith
  have h0_Q' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q' := InnerProductSpace.zero_mem_oneSidedPolar _
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let TQ : Fin 6 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![convexHull ℝ (Set.range ![z₀, q₁, q₂]),
      convexHull ℝ (Set.range ![z₀, q₂, q₃]),
      convexHull ℝ (Set.range ![z₀, q₃, -q₁]),
      convexHull ℝ (Set.range ![z₀, -q₁, -q₂]),
      convexHull ℝ (Set.range ![z₀, -q₂, -q₃]),
      convexHull ℝ (Set.range ![z₀, -q₃, q₁])]
  have hTQ_sub : (⋃ i ∈ (Finset.univ : Finset (Fin 6)), TQ i) ⊆ Q' := by
    intro x hx; rw [Set.mem_iUnion₂] at hx; obtain ⟨i, -, hx⟩ := hx
    fin_cases i <;> refine convexHull_min (fun _ hy ↦ ?_) hQ'_conv hx <;>
      · rcases hy with ⟨k, rfl⟩; fin_cases k <;>
          first
          | exact h0_Q' | exact hq₁_mem | exact hq₂_mem | exact hq₃_mem
          | exact hq₁_neg | exact hq₂_neg | exact hq₃_neg
  have hTQ_cpt (i : Fin 6) : IsCompact (TQ i) := by
    fin_cases i <;> exact isCompact_triangle_finTwo _ _ _
  have hS0 : TQ 0 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ x 0} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;>
        simp [z₀, q₁, q₂, ha_pos.le, hc_pos.le])
      (by convert (convex_linear_Ici proj1L 0).inter (convex_linear_Ici projSubL 0) using 1
          ext x; change 0 ≤ x 1 ∧ x 1 ≤ x 0 ↔ 0 ≤ x 1 ∧ 0 ≤ x 0 - x 1
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hS1 : TQ 1 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ x 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;>
        simp [z₀, q₂, q₃, hb_pos.le, hc_pos.le])
      (by convert (convex_linear_Ici proj0L 0).inter (convex_linear_Iic projSubL 0) using 1
          ext x; change 0 ≤ x 0 ∧ x 0 ≤ x 1 ↔ 0 ≤ x 0 ∧ x 0 - x 1 ≤ 0
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hS2 : TQ 2 ⊆ quadrant 1 :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;>
        simp [z₀, q₃, q₁, quadrant, hb_pos.le, ha_pos.le])
      ((convex_linear_Iic proj0L 0).inter (convex_linear_Ici proj1L 0))
  have hS3 : TQ 3 ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0 ∧ x 0 ≤ x 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;>
        simp [z₀, q₁, q₂, ha_pos.le, hc_pos.le])
      (by convert (convex_linear_Iic proj1L 0).inter (convex_linear_Iic projSubL 0) using 1
          ext x; change x 1 ≤ 0 ∧ x 0 ≤ x 1 ↔ x 1 ≤ 0 ∧ x 0 - x 1 ≤ 0
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hS4 : TQ 4 ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ x 0} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;>
        simp [z₀, q₂, q₃, hb_pos.le, hc_pos.le])
      (by convert (convex_linear_Iic proj0L 0).inter (convex_linear_Ici projSubL 0) using 1
          ext x; change x 0 ≤ 0 ∧ x 1 ≤ x 0 ↔ x 0 ≤ 0 ∧ 0 ≤ x 0 - x 1
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hS5 : TQ 5 ⊆ quadrant 3 :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;>
        simp [z₀, q₃, q₁, quadrant, hb_pos.le, ha_pos.le])
      ((convex_linear_Ici proj0L 0).inter (convex_linear_Iic proj1L 0))
  have hTQ_disj := makaiQ_pairwise_null TQ hS0 hS1 hS2 hS3 hS4 hS5
  have hvol_Q' : (1 + a)⁻¹ * (1 + c)⁻¹ + (1 + c)⁻¹ * (1 + b)⁻¹ + (1 + b)⁻¹ * (1 + a)⁻¹ ≤
      volume.real Q' := by
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 6)), volume.real (TQ i) =
        (1 + a)⁻¹ * (1 + c)⁻¹ + (1 + c)⁻¹ * (1 + b)⁻¹ + (1 + b)⁻¹ * (1 + a)⁻¹ := by
      have ha_inv : |(1 + a)⁻¹| = (1 + a)⁻¹ := abs_of_pos (inv_pos.mpr ha_pos)
      have hb_inv : |(1 + b)⁻¹| = (1 + b)⁻¹ := abs_of_pos (inv_pos.mpr hb_pos)
      have hc_inv : |(1 + c)⁻¹| = (1 + c)⁻¹ := abs_of_pos (inv_pos.mpr hc_pos)
      rw [Fin.sum_univ_six,
        show TQ 0 = convexHull ℝ (Set.range ![0, q₁, q₂]) from rfl, volumeReal_triangle_zero,
        show TQ 1 = convexHull ℝ (Set.range ![0, q₂, q₃]) from rfl, volumeReal_triangle_zero,
        show TQ 2 = convexHull ℝ (Set.range ![0, q₃, -q₁]) from rfl, volumeReal_triangle_zero,
        show TQ 3 = convexHull ℝ (Set.range ![0, -q₁, -q₂]) from rfl, volumeReal_triangle_zero,
        show TQ 4 = convexHull ℝ (Set.range ![0, -q₂, -q₃]) from rfl, volumeReal_triangle_zero,
        show TQ 5 = convexHull ℝ (Set.range ![0, -q₃, q₁]) from rfl, volumeReal_triangle_zero]
      simp [q₁, q₂, q₃, abs_mul, ha_inv, hb_inv, hc_inv]; ring
    rw [← hsum, ← volumeReal_biUnion_of_pairwise_null Finset.univ TQ (fun i _ ↦ hTQ_cpt i) hTQ_disj]
    exact measureReal_mono hTQ_sub hK'.oneSidedPolar_sub_self.isCompact.measure_lt_top.ne
  have halg : 3 / 2 ≤
      (2⁻¹ * (1 + a + b + c)) *
        ((1 + a)⁻¹ * (1 + c)⁻¹ + (1 + c)⁻¹ * (1 + b)⁻¹ + (1 + b)⁻¹ * (1 + a)⁻¹) := by
    have hdenom : 0 < (1 + a) * (1 + b) * (1 + c) := mul_pos (mul_pos ha_pos hb_pos) hc_pos
    have hmul_eq : (1 + a)⁻¹ * (1 + c)⁻¹ + (1 + c)⁻¹ * (1 + b)⁻¹ + (1 + b)⁻¹ * (1 + a)⁻¹ =
        (3 + a + b + c) / ((1 + a) * (1 + b) * (1 + c)) := by
      field_simp [ha_pos.ne', hb_pos.ne', hc_pos.ne']; ring
    rw [hmul_eq, ← mul_div_assoc, le_div_iff₀ hdenom]
    have hsq : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
    have hc1' : 0 ≤ a * (1 - b * c) :=
      mul_nonneg ha0 (sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_left hc1 hb0) (by linarith)))
    have hc2' : 0 ≤ b * (1 - c * a) :=
      mul_nonneg hb0 (sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_left ha1 hc0) (by linarith)))
    have hc3' : 0 ≤ c * (1 - a * b) :=
      mul_nonneg hc0 (sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_left hb1 ha0) (by linarith)))
    nlinarith
  rw [← hmakai_eq, makaiVolume_def]
  exact halg.trans (mul_le_mul hvol_K' hvol_Q' (by positivity) (by linarith))

/-- **Planar Makai theorem**: for every full-dimensional convex body `K ⊆ E` in any
two-dimensional real inner product space, `3 / 2 ≤ makaiVolume K`. -/
theorem three_div_two_le_makaiVolume_of_finrank_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (Module.finrank ℝ E = 2)] {K : Set E} (hK : IsConvexBody K) :
    3 / 2 ≤ makaiVolume K := by
  let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)))
      (finCongr (by rw [(Fact.out : Module.finrank ℝ E = 2), finrank_euclideanSpace_fin]))
  rw [← makaiVolume_image_linearIsometryEquiv U K]
  exact planar_makai_in_euclidean_finTwo (hK.image_affineEquiv U.toLinearEquiv.toAffineEquiv)

/-- **Unconditional proof of `MakaiConjecture 2`**: every `2`-dimensional full-dimensional convex
body satisfies `3 / 2 ≤ makaiVolume K`. -/
theorem makaiConjecture_two : MakaiConjecture 2 := fun K hK ↦ by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := three_div_two_le_makaiVolume_of_finrank_two hK
  norm_num [Nat.factorial] at h ⊢
  exact h

end PlanarMakaiTheorem

/-! ### 3. Planar symmetric Mahler inequality (`d = 2`) -/

section PlanarSymmetricMahler

private lemma mahlerK_pairwise_null (TK : Fin 8 → Set (EuclideanSpace ℝ (Fin 2)))
    (h0 : TK 0 ⊆ {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1})
    (h1 : TK 1 ⊆ {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1})
    (h2 : TK 2 ⊆ {x | x 0 ≤ 0 ∧ 0 ≤ x 1 ∧ -1 ≤ x 0 - x 1})
    (h3 : TK 3 ⊆ {x | x 0 ≤ 0 ∧ 0 ≤ x 1 ∧ x 0 - x 1 ≤ -1})
    (h4 : TK 4 ⊆ {x | x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ -1 ≤ x 0 + x 1})
    (h5 : TK 5 ⊆ {x | x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ x 0 + x 1 ≤ -1})
    (h6 : TK 6 ⊆ {x | 0 ≤ x 0 ∧ x 1 ≤ 0 ∧ x 0 - x 1 ≤ 1})
    (h7 : TK 7 ⊆ {x | 0 ≤ x 0 ∧ x 1 ≤ 0 ∧ 1 ≤ x 0 - x 1}) :
    ∀ i ∈ (Finset.univ : Finset (Fin 8)), ∀ j ∈ (Finset.univ : Finset (Fin 8)),
      i ≠ j → volume (TK i ∩ TK j) = 0 := by
  let qmap : Fin 8 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3, 3]
  have hq : ∀ i : Fin 8, TK i ⊆ quadrant (qmap i) := fun i ↦ by
    fin_cases i <;>
      exact fun x hx ↦ by first
        | exact ⟨(h0 hx).1, (h0 hx).2.1⟩ | exact ⟨(h1 hx).1, (h1 hx).2.1⟩
        | exact ⟨(h2 hx).1, (h2 hx).2.1⟩ | exact ⟨(h3 hx).1, (h3 hx).2.1⟩
        | exact ⟨(h4 hx).1, (h4 hx).2.1⟩ | exact ⟨(h5 hx).1, (h5 hx).2.1⟩
        | exact ⟨(h6 hx).1, (h6 hx).2.1⟩ | exact ⟨(h7 hx).1, (h7 hx).2.1⟩
  intro i _ j _ hij
  by_cases hqm : qmap i = qmap j
  · fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals try exact absurd hqm (by decide)
    · exact measure_mono_null (fun x hx ↦ le_antisymm (h0 hx.1).2.2 (h1 hx.2).2.2)
        (coord_add_eq_null 1)
    · exact measure_mono_null (fun x hx ↦ le_antisymm (h0 hx.2).2.2 (h1 hx.1).2.2)
        (coord_add_eq_null 1)
    · exact measure_mono_null (fun x hx ↦ le_antisymm (h3 hx.2).2.2 (h2 hx.1).2.2)
        (coord_sub_eq_null (-1))
    · exact measure_mono_null (fun x hx ↦ le_antisymm (h3 hx.1).2.2 (h2 hx.2).2.2)
        (coord_sub_eq_null (-1))
    · exact measure_mono_null (fun x hx ↦ le_antisymm (h5 hx.2).2.2 (h4 hx.1).2.2)
        (coord_add_eq_null (-1))
    · exact measure_mono_null (fun x hx ↦ le_antisymm (h5 hx.1).2.2 (h4 hx.2).2.2)
        (coord_add_eq_null (-1))
    · exact measure_mono_null (fun x hx ↦ le_antisymm (h6 hx.1).2.2 (h7 hx.2).2.2)
        (coord_sub_eq_null 1)
    · exact measure_mono_null (fun x hx ↦ le_antisymm (h6 hx.2).2.2 (h7 hx.1).2.2)
        (coord_sub_eq_null 1)
  · exact measure_mono_null (inter_subset_inter (hq i) (hq j)) (quadrant_inter_null hqm)

private lemma mahlerQ_pairwise_null (TQ : Fin 8 → Set (EuclideanSpace ℝ (Fin 2)))
    (h0 : TQ 0 ⊆ {x | 0 ≤ x 1 ∧ x 1 ≤ x 0}) (h1 : TQ 1 ⊆ {x | 0 ≤ x 0 ∧ x 0 ≤ x 1})
    (h2 : TQ 2 ⊆ {x | x 0 ≤ 0 ∧ -x 0 ≤ x 1}) (h3 : TQ 3 ⊆ {x | 0 ≤ x 1 ∧ x 1 ≤ -x 0})
    (h4 : TQ 4 ⊆ {x | x 1 ≤ 0 ∧ x 0 ≤ x 1}) (h5 : TQ 5 ⊆ {x | x 0 ≤ 0 ∧ x 1 ≤ x 0})
    (h6 : TQ 6 ⊆ {x | 0 ≤ x 0 ∧ x 1 ≤ -x 0}) (h7 : TQ 7 ⊆ {x | x 1 ≤ 0 ∧ -x 0 ≤ x 1}) :
    ∀ i ∈ (Finset.univ : Finset (Fin 8)), ∀ j ∈ (Finset.univ : Finset (Fin 8)),
      i ≠ j → volume (TQ i ∩ TQ j) = 0 := by
  let qmap : Fin 8 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3, 3]
  have hq : ∀ i : Fin 8, TQ i ⊆ quadrant (qmap i) := fun i ↦ by
    fin_cases i
    · exact fun x hx ↦ ⟨(h0 hx).1.trans (h0 hx).2, (h0 hx).1⟩
    · exact fun x hx ↦ ⟨(h1 hx).1, (h1 hx).1.trans (h1 hx).2⟩
    · exact fun x hx ↦ ⟨(h2 hx).1, by linarith [(h2 hx).1, (h2 hx).2]⟩
    · exact fun x hx ↦ ⟨by linarith [(h3 hx).1, (h3 hx).2], (h3 hx).1⟩
    · exact fun x hx ↦ ⟨(h4 hx).2.trans (h4 hx).1, (h4 hx).1⟩
    · exact fun x hx ↦ ⟨(h5 hx).1, (h5 hx).2.trans (h5 hx).1⟩
    · exact fun x hx ↦ ⟨(h6 hx).1, by linarith [(h6 hx).1, (h6 hx).2]⟩
    · exact fun x hx ↦ ⟨by linarith [(h7 hx).1, (h7 hx).2], (h7 hx).1⟩
  intro i _ j _ hij
  by_cases hqm : qmap i = qmap j
  · fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals try exact absurd hqm (by decide)
    · exact measure_mono_null (fun x hx ↦ show x 0 - x 1 = 0 by linarith [(h0 hx.1).2, (h1 hx.2).2])
        (coord_sub_eq_null 0)
    · exact measure_mono_null (fun x hx ↦ show x 0 - x 1 = 0 by linarith [(h1 hx.1).2, (h0 hx.2).2])
        (coord_sub_eq_null 0)
    · exact measure_mono_null (fun x hx ↦ show x 0 + x 1 = 0 by linarith [(h2 hx.1).2, (h3 hx.2).2])
        (coord_add_eq_null 0)
    · exact measure_mono_null (fun x hx ↦ show x 0 + x 1 = 0 by linarith [(h3 hx.1).2, (h2 hx.2).2])
        (coord_add_eq_null 0)
    · exact measure_mono_null (fun x hx ↦ show x 0 - x 1 = 0 by linarith [(h4 hx.1).2, (h5 hx.2).2])
        (coord_sub_eq_null 0)
    · exact measure_mono_null (fun x hx ↦ show x 0 - x 1 = 0 by linarith [(h5 hx.1).2, (h4 hx.2).2])
        (coord_sub_eq_null 0)
    · exact measure_mono_null (fun x hx ↦ show x 0 + x 1 = 0 by linarith [(h6 hx.1).2, (h7 hx.2).2])
        (coord_add_eq_null 0)
    · exact measure_mono_null (fun x hx ↦ show x 0 + x 1 = 0 by linarith [(h7 hx.1).2, (h6 hx.2).2])
        (coord_add_eq_null 0)
  · exact measure_mono_null (inter_subset_inter (hq i) (hq j)) (quadrant_inter_null hqm)

/-- **Planar symmetric Mahler theorem**: for every origin-symmetric (`-K = K`) full-dimensional
convex body `K ⊆ E` in any two-dimensional real inner product space,
`8 ≤ volume.real K * volume.real (InnerProductSpace.oneSidedPolar K)`. -/
theorem eight_le_volumeReal_mul_oneSidedPolar_of_finrank_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (Module.finrank ℝ E = 2)] {K : Set E} (hK : IsConvexBody K) (hsym : -K = K) :
    8 ≤ volume.real K * volume.real (InnerProductSpace.oneSidedPolar K) := by
  let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)))
      (finCongr (by rw [(Fact.out : Module.finrank ℝ E = 2), finrank_euclideanSpace_fin]))
  let K₁ : Set (EuclideanSpace ℝ (Fin 2)) := U '' K
  have hK₁ : IsConvexBody K₁ := hK.image_affineEquiv U.toLinearEquiv.toAffineEquiv
  have hsym₁ : -K₁ = K₁ := by
    ext y; simp only [K₁, mem_neg, mem_image]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨-x, hsym ▸ (mem_neg.mpr (by simpa using hx)), by rw [map_neg, hxy, neg_neg]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hsym ▸ (mem_neg.mpr (by simpa using hx)), by rw [map_neg]⟩
  have hprod_eq : volume.real K₁ * volume.real (InnerProductSpace.oneSidedPolar K₁) =
      volume.real K * volume.real (InnerProductSpace.oneSidedPolar K) := by
    rw [volumeReal_mul_oneSidedPolar_eq_two_pow_mul_makaiVolume hK₁.convex hsym₁,
      volumeReal_mul_oneSidedPolar_eq_two_pow_mul_makaiVolume hK.convex hsym,
      finrank_euclideanSpace_fin, (Fact.out : Module.finrank ℝ E = 2),
      makaiVolume_image_linearIsometryEquiv U K]
  rw [← hprod_eq]
  let S₂ := K₁ ×ˢ K₁
  have hS₂_cpt : IsCompact S₂ := hK₁.isCompact.prod hK₁.isCompact
  have hS₂_ne : S₂.Nonempty := hK₁.nonempty.prod hK₁.nonempty
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ |EuclideanGeometry.stdPlaneOrientation.areaForm p.1 p.2|
  have hf_cont : Continuous f := by
    simp only [f, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; fun_prop
  obtain ⟨⟨v₁, v₂⟩, hv_mem, hv_max⟩ := hS₂_cpt.exists_isMaxOn hS₂_ne hf_cont.continuousOn
  have hv₁ : v₁ ∈ K₁ := hv_mem.1
  have hv₂ : v₂ ∈ K₁ := hv_mem.2
  let d : ℝ := EuclideanGeometry.stdPlaneOrientation.areaForm v₁ v₂
  have hd_pos : 0 < |d| := by
    obtain ⟨x₀, hx₀⟩ := hK₁.nonempty_interior
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have h0 : x₀ ∈ K₁ := interior_subset hx₀
    have h1 : x₀ + !₂[r / 2, 0] ∈ K₁ := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show x₀ + !₂[r / 2, 0] - x₀ = !₂[r / 2, 0] by abel,
        ← sq_lt_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp; nlinarith [sq_abs r]
    have h2 : x₀ + !₂[0, r / 2] ∈ K₁ := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show x₀ + !₂[0, r / 2] - x₀ = !₂[0, r / 2] by abel,
        ← sq_lt_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp; nlinarith [sq_abs r]
    have hle1 := hv_max (⟨h0, h1⟩ : (x₀, x₀ + !₂[r / 2, 0]) ∈ S₂)
    have hle2 := hv_max (⟨h0, h2⟩ : (x₀, x₀ + !₂[0, r / 2]) ∈ S₂)
    have hle3 := hv_max (⟨h1, h2⟩ : (x₀ + !₂[r / 2, 0], x₀ + !₂[0, r / 2]) ∈ S₂)
    by_contra h0'; have hd0 : |d| = 0 := le_antisymm (not_lt.mp h0') (abs_nonneg d)
    have hfd : f (v₁, v₂) = 0 := by simpa [f, d] using hd0
    have hf1 : EuclideanGeometry.stdPlaneOrientation.areaForm x₀ (x₀ + !₂[r / 2, 0]) = 0 :=
      abs_nonpos_iff.mp (hfd ▸ hle1)
    have hf2 : EuclideanGeometry.stdPlaneOrientation.areaForm x₀ (x₀ + !₂[0, r / 2]) = 0 :=
      abs_nonpos_iff.mp (hfd ▸ hle2)
    have hf3 : EuclideanGeometry.stdPlaneOrientation.areaForm
        (x₀ + !₂[r / 2, 0]) (x₀ + !₂[0, r / 2]) = 0 :=
      abs_nonpos_iff.mp (hfd ▸ hle3)
    simp only [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hf1 hf2 hf3
    have hsq : (r / 2) ^ 2 = 0 := by
      have h1' : -(r / 2 * x₀ 1) = 0 := by linarith
      have h2' : x₀ 0 * (r / 2) = 0 := by linarith
      have h3' : x₀ 0 * (r / 2) + r / 2 * x₀ 1 + (r / 2) ^ 2 = 0 := by linarith
      linarith
    nlinarith
  have hd_ne : d ≠ 0 := abs_pos.mp hd_pos
  have hd' : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
    simpa [d, EuclideanGeometry.stdPlaneOrientation_areaForm_apply] using hd_ne
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := finTwoBasisEquiv v₁ v₂ hd'
  let K' : Set (EuclideanSpace ℝ (Fin 2)) := L.symm '' K₁
  have hK' : IsConvexBody K' := hK₁.image_affineEquiv L.symm.toAffineEquiv
  have hsym' : -K' = K' := by
    ext y; simp only [K', mem_neg, mem_image]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨-x, hsym₁ ▸ (mem_neg.mpr (by simpa using hx)), by rw [map_neg, hxy, neg_neg]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hsym₁ ▸ (mem_neg.mpr (by simpa using hx)), by rw [map_neg]⟩
  have hprod_eq' : volume.real K' * volume.real (InnerProductSpace.oneSidedPolar K') =
      volume.real K₁ * volume.real (InnerProductSpace.oneSidedPolar K₁) := by
    rw [volumeReal_mul_oneSidedPolar_eq_two_pow_mul_makaiVolume hK'.convex hsym',
      volumeReal_mul_oneSidedPolar_eq_two_pow_mul_makaiVolume hK₁.convex hsym₁,
      show K' = L.symm.toAffineEquiv '' K₁ from rfl,
      makaiVolume_image_affineEquiv L.symm.toAffineEquiv K₁]
  rw [← hprod_eq']
  have hL1 : L !₂[(1 : ℝ), 0] = v₁ := by simp [L, finTwoBasisEquiv_apply]
  have hL2 : L !₂[(0 : ℝ), 1] = v₂ := by simp [L, finTwoBasisEquiv_apply]
  have he₁_mem : !₂[(1 : ℝ), 0] ∈ K' := ⟨v₁, hv₁, by rw [← hL1, L.symm_apply_apply]⟩
  have he₂_mem : !₂[(0 : ℝ), 1] ∈ K' := ⟨v₂, hv₂, by rw [← hL2, L.symm_apply_apply]⟩
  have he₁_neg : !₂[(-1 : ℝ), 0] ∈ K' := by
    have h : -!₂[(1 : ℝ), 0] ∈ K' := hsym' ▸ (mem_neg.mpr (by simpa using he₁_mem))
    convert h using 1; ext i; fin_cases i <;> simp
  have he₂_neg : !₂[(0 : ℝ), -1] ∈ K' := by
    have h : -!₂[(0 : ℝ), 1] ∈ K' := hsym' ▸ (mem_neg.mpr (by simpa using he₂_mem))
    convert h using 1; ext i; fin_cases i <;> simp
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K' := by
    have h := hK'.convex he₁_mem he₁_neg (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    convert h using 1; ext i; fin_cases i <;> simp
  have harea_L (u v : EuclideanSpace ℝ (Fin 2)) :
      EuclideanGeometry.stdPlaneOrientation.areaForm (L u) (L v) =
        d * EuclideanGeometry.stdPlaneOrientation.areaForm u v := by
    simpa [d] using finTwoBasisEquiv_areaForm v₁ v₂ hd' u v
  have hx_box (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ K') : |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
    obtain ⟨x₁, hx₁, rfl⟩ := hx
    have h1 := hv_max (⟨hx₁, hv₂⟩ : (x₁, v₂) ∈ S₂)
    have h2 := hv_max (⟨hv₁, hx₁⟩ : (v₁, x₁) ∈ S₂)
    dsimp [f] at h1 h2
    have h1' : |EuclideanGeometry.stdPlaneOrientation.areaForm (L (L.symm x₁)) (L !₂[(0 : ℝ), 1])| ≤
        |d| := by simpa [hL2, L.apply_symm_apply, d] using h1
    have h2' : |EuclideanGeometry.stdPlaneOrientation.areaForm (L !₂[(1 : ℝ), 0]) (L (L.symm x₁))| ≤
        |d| := by simpa [hL1, L.apply_symm_apply, d] using h2
    rw [harea_L, abs_mul, mul_comm |d|] at h1' h2'
    have hx0 : |(L.symm x₁) 0| ≤ 1 := by
      simpa [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] using
        le_of_mul_le_mul_right (by simpa [one_mul] using h1') hd_pos
    have hx1 : |(L.symm x₁) 1| ≤ 1 := by
      simpa [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] using
        le_of_mul_le_mul_right (by simpa [one_mul] using h2') hd_pos
    exact ⟨hx0, hx1⟩
  obtain ⟨pp, hpp_mem, hpp_max⟩ := hK'.isCompact.exists_isMaxOn hK'.nonempty
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.add
      (EuclideanSpace.proj (1 : Fin 2)).continuous).continuousOn
  obtain ⟨pn, hpn_mem, hpn_max⟩ := hK'.isCompact.exists_isMaxOn hK'.nonempty
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub
      (EuclideanSpace.proj (1 : Fin 2)).continuous).continuousOn
  let α : ℝ := pp 0 + pp 1 - 1
  let β : ℝ := pn 0 - pn 1 - 1
  have hpp_ge1 : 1 ≤ pp 0 + pp 1 := by simpa using hpp_max he₁_mem
  have hpn_ge1 : 1 ≤ pn 0 - pn 1 := by simpa using hpn_max he₁_mem
  have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have hα1 : α ≤ 1 := by
    have := abs_le.mp (hx_box pp hpp_mem).1; have := abs_le.mp (hx_box pp hpp_mem).2
    dsimp [α]; linarith
  have hβ0 : 0 ≤ β := by dsimp [β]; linarith
  have hβ1 : β ≤ 1 := by
    have := abs_le.mp (hx_box pn hpn_mem).1; have := abs_le.mp (hx_box pn hpn_mem).2
    dsimp [β]; linarith
  have hpp_pos : 0 ≤ pp 0 ∧ 0 ≤ pp 1 := by
    have := abs_le.mp (hx_box pp hpp_mem).1; have := abs_le.mp (hx_box pp hpp_mem).2
    exact ⟨by linarith, by linarith⟩
  have hpn_pos : 0 ≤ pn 0 ∧ pn 1 ≤ 0 := by
    have := abs_le.mp (hx_box pn hpn_mem).1; have := abs_le.mp (hx_box pn hpn_mem).2
    exact ⟨by linarith, by linarith⟩
  have hpp_neg_mem : -pp ∈ K' := hsym' ▸ (mem_neg.mpr (by simpa using hpp_mem))
  have hpn_neg_mem : -pn ∈ K' := hsym' ▸ (mem_neg.mpr (by simpa using hpn_mem))
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p10 : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let p01 : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  let pm10 : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
  let p0m1 : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), -1]
  let TK : Fin 8 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![convexHull ℝ (Set.range ![z₀, p10, p01]),
      convexHull ℝ (Set.range ![p10, p01, pp]),
      convexHull ℝ (Set.range ![z₀, p01, pm10]),
      convexHull ℝ (Set.range ![pm10, p01, -pn]),
      convexHull ℝ (Set.range ![z₀, pm10, p0m1]),
      convexHull ℝ (Set.range ![pm10, p0m1, -pp]),
      convexHull ℝ (Set.range ![z₀, p0m1, p10]),
      convexHull ℝ (Set.range ![p10, p0m1, pn])]
  have hTK_sub : (⋃ i ∈ (Finset.univ : Finset (Fin 8)), TK i) ⊆ K' := by
    intro x hx; rw [Set.mem_iUnion₂] at hx; obtain ⟨i, -, hx⟩ := hx
    fin_cases i <;> refine convexHull_min (fun _ hy ↦ ?_) hK'.convex hx <;>
      · rcases hy with ⟨k, rfl⟩; fin_cases k <;>
          first
          | exact h0_mem | exact he₁_mem | exact he₂_mem | exact he₁_neg
          | exact he₂_neg | exact hpp_mem | exact hpp_neg_mem | exact hpn_mem | exact hpn_neg_mem
  have hTK_cpt (i : Fin 8) : IsCompact (TK i) := by
    fin_cases i <;> exact isCompact_triangle_finTwo _ _ _
  have hK_sec0 : TK 0 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, p10, p01])
      ((convex_linear_Ici proj0L 0).inter
        ((convex_linear_Ici proj1L 0).inter (convex_linear_Iic projAddL 1)))
  have hK_sec1 : TK 1 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1} :=
    convexHull_min (by
        rintro _ ⟨k, rfl⟩; fin_cases k <;>
          [simp [p10]; simp [p01]; exact ⟨hpp_pos.1, hpp_pos.2, hpp_ge1⟩])
      ((convex_linear_Ici proj0L 0).inter
        ((convex_linear_Ici proj1L 0).inter (convex_linear_Ici projAddL 1)))
  have hK_sec2 : TK 2 ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ 0 ≤ x 1 ∧ -1 ≤ x 0 - x 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, p01, pm10])
      ((convex_linear_Iic proj0L 0).inter
        ((convex_linear_Ici proj1L 0).inter (convex_linear_Ici projSubL (-1))))
  have hK_sec3 : TK 3 ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ 0 ≤ x 1 ∧ x 0 - x 1 ≤ -1} :=
    convexHull_min (by
        rintro _ ⟨k, rfl⟩; fin_cases k <;>
          [simp [pm10]; simp [p01];
            exact ⟨by simp [hpn_pos.1], by simp [hpn_pos.2], by simp; linarith⟩])
      ((convex_linear_Iic proj0L 0).inter
        ((convex_linear_Ici proj1L 0).inter (convex_linear_Iic projSubL (-1))))
  have hK_sec4 : TK 4 ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ -1 ≤ x 0 + x 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, pm10, p0m1])
      ((convex_linear_Iic proj0L 0).inter
        ((convex_linear_Iic proj1L 0).inter (convex_linear_Ici projAddL (-1))))
  have hK_sec5 : TK 5 ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ x 0 + x 1 ≤ -1} :=
    convexHull_min (by
        rintro _ ⟨k, rfl⟩; fin_cases k <;>
          [simp [pm10]; simp [p0m1];
            exact ⟨by simp [hpp_pos.1], by simp [hpp_pos.2], by simp; linarith⟩])
      ((convex_linear_Iic proj0L 0).inter
        ((convex_linear_Iic proj1L 0).inter (convex_linear_Iic projAddL (-1))))
  have hK_sec6 : TK 6 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 ≤ 0 ∧ x 0 - x 1 ≤ 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, p0m1, p10])
      ((convex_linear_Ici proj0L 0).inter
        ((convex_linear_Iic proj1L 0).inter (convex_linear_Iic projSubL 1)))
  have hK_sec7 : TK 7 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 ≤ 0 ∧ 1 ≤ x 0 - x 1} :=
    convexHull_min (by
        rintro _ ⟨k, rfl⟩; fin_cases k <;>
          [simp [p10]; simp [p0m1]; exact ⟨hpn_pos.1, hpn_pos.2, hpn_ge1⟩])
      ((convex_linear_Ici proj0L 0).inter
        ((convex_linear_Iic proj1L 0).inter (convex_linear_Ici projSubL 1)))
  have hTK_disj := mahlerK_pairwise_null TK
    hK_sec0 hK_sec1 hK_sec2 hK_sec3 hK_sec4 hK_sec5 hK_sec6 hK_sec7
  have hvol_K' : 2 + α + β ≤ volume.real K' := by
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 8)), volume.real (TK i) = 2 + α + β := by
      rw [Fin.sum_univ_eight]
      have hv0 : volume.real (TK 0) = 2⁻¹ := by
        rw [show TK 0 = convexHull ℝ (Set.range ![0, p10, p01]) from rfl, volumeReal_triangle_zero]
        simp [p10, p01]
      have hv1 : volume.real (TK 1) = 2⁻¹ * α := by
        rw [show TK 1 = convexHull ℝ (Set.range ![p10, p01, pp]) from rfl,
          volumeReal_triangle_finTwo]
        simp only [p10, p01, EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Fin.isValue,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_zero, zero_sub, neg_mul, one_mul]
        rw [show |-pp 1 - (pp 0 - 1)| = α from by
          rw [show -pp 1 - (pp 0 - 1) = -α by dsimp [α]; ring, abs_neg, abs_of_nonneg hα0]]
      have hv2 : volume.real (TK 2) = 2⁻¹ := by
        rw [show TK 2 = convexHull ℝ (Set.range ![0, p01, pm10]) from rfl, volumeReal_triangle_zero]
        simp [p01, pm10]
      have hv3 : volume.real (TK 3) = 2⁻¹ * β := by
        rw [show TK 3 = convexHull ℝ (Set.range ![pm10, p01, -pn]) from rfl,
          volumeReal_triangle_finTwo]
        simp only [pm10, p01, EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Fin.isValue,
          PiLp.sub_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, sub_zero, sub_neg_eq_add, one_mul]
        rw [show |(0 + 1) * -pn 1 - (-pn 0 + 1)| = β from by
          rw [show (0 + 1) * -pn 1 - (-pn 0 + 1) = β by dsimp [β]; ring, abs_of_nonneg hβ0]]
      have hv4 : volume.real (TK 4) = 2⁻¹ := by
        rw [show TK 4 = convexHull ℝ (Set.range ![0, pm10, p0m1]) from rfl,
          volumeReal_triangle_zero]
        simp [pm10, p0m1]
      have hv5 : volume.real (TK 5) = 2⁻¹ * α := by
        rw [show TK 5 = convexHull ℝ (Set.range ![pm10, p0m1, -pp]) from rfl,
          volumeReal_triangle_finTwo]
        simp only [pm10, p0m1, EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Fin.isValue,
          PiLp.sub_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, sub_zero, sub_neg_eq_add, one_mul, neg_mul, mul_neg]
        rw [show |-((0 + 1) * pp 1) + (-pp 0 + 1)| = α from by
          rw [show -((0 + 1) * pp 1) + (-pp 0 + 1) = -α by dsimp [α]; ring, abs_neg,
            abs_of_nonneg hα0]]
      have hv6 : volume.real (TK 6) = 2⁻¹ := by
        rw [show TK 6 = convexHull ℝ (Set.range ![0, p0m1, p10]) from rfl, volumeReal_triangle_zero]
        simp [p0m1, p10]
      have hv7 : volume.real (TK 7) = 2⁻¹ * β := by
        rw [show TK 7 = convexHull ℝ (Set.range ![p10, p0m1, pn]) from rfl,
          volumeReal_triangle_finTwo]
        simp only [p10, p0m1, EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Fin.isValue,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_zero, zero_sub, neg_mul, one_mul, sub_neg_eq_add]
        rw [show |-pn 1 + (pn 0 - 1)| = β from by
          rw [show -pn 1 + (pn 0 - 1) = β by dsimp [β]; ring, abs_of_nonneg hβ0]]
      rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]; ring
    rw [← hsum, ← volumeReal_biUnion_of_pairwise_null Finset.univ TK (fun i _ ↦ hTK_cpt i) hTK_disj]
    exact measureReal_mono hTK_sub hK'.isCompact.measure_lt_top.ne
  let Q' := InnerProductSpace.oneSidedPolar K'
  have hQ'_conv : Convex ℝ Q' := InnerProductSpace.convex_oneSidedPolar K'
  let qp : EuclideanSpace ℝ (Fin 2) := !₂[(1 + α)⁻¹, (1 + α)⁻¹]
  let qn : EuclideanSpace ℝ (Fin 2) := !₂[-(1 + β)⁻¹, (1 + β)⁻¹]
  have hα_pos : 0 < 1 + α := by linarith
  have hβ_pos : 0 < 1 + β := by linarith
  have h0_Q' : z₀ ∈ Q' := InnerProductSpace.zero_mem_oneSidedPolar _
  have h10_Q' : p10 ∈ Q' := by
    rw [InnerProductSpace.mem_oneSidedPolar]; intro x hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simpa [p10] using (abs_le.mp (hx_box x hx).1).2
  have h01_Q' : p01 ∈ Q' := by
    rw [InnerProductSpace.mem_oneSidedPolar]; intro x hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simpa [p01] using (abs_le.mp (hx_box x hx).2).2
  have h10n_Q' : pm10 ∈ Q' := by
    rw [InnerProductSpace.mem_oneSidedPolar]; intro x hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have := (abs_le.mp (hx_box x hx).1).1; simp [pm10]; linarith
  have h01n_Q' : p0m1 ∈ Q' := by
    rw [InnerProductSpace.mem_oneSidedPolar]; intro x hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have := (abs_le.mp (hx_box x hx).2).1; simp [p0m1]; linarith
  have hqp_Q' : qp ∈ Q' := by
    rw [InnerProductSpace.mem_oneSidedPolar]; intro x hx
    have hx_le : x 0 + x 1 ≤ 1 + α := by simpa [α] using hpp_max hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [qp, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    calc (1 + α)⁻¹ * x 0 + (1 + α)⁻¹ * x 1 = (x 0 + x 1) * (1 + α)⁻¹ := by ring
      _ ≤ (1 + α) * (1 + α)⁻¹ := mul_le_mul_of_nonneg_right hx_le (inv_nonneg.mpr hα_pos.le)
      _ = 1 := mul_inv_cancel₀ hα_pos.ne'
  have hqp_neg : -qp ∈ Q' := by
    rw [InnerProductSpace.mem_oneSidedPolar]; intro x hx
    have hnx : -x ∈ K' := hsym' ▸ (mem_neg.mpr (by simpa using hx))
    simpa [inner_neg_left, inner_neg_right] using
      InnerProductSpace.mem_oneSidedPolar.mp hqp_Q' (-x) hnx
  have hqn_Q' : qn ∈ Q' := by
    rw [InnerProductSpace.mem_oneSidedPolar]; intro x hx
    have hnx : -x ∈ K' := hsym' ▸ (mem_neg.mpr (by simpa using hx))
    have hx_le : (-x) 0 - (-x) 1 ≤ 1 + β := by simpa [β] using hpn_max hnx
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [qn, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    calc -(1 + β)⁻¹ * x 0 + (1 + β)⁻¹ * x 1 = ((-x) 0 - (-x) 1) * (1 + β)⁻¹ := by simp; ring
      _ ≤ (1 + β) * (1 + β)⁻¹ := mul_le_mul_of_nonneg_right hx_le (inv_nonneg.mpr hβ_pos.le)
      _ = 1 := mul_inv_cancel₀ hβ_pos.ne'
  have hqn_neg : -qn ∈ Q' := by
    rw [InnerProductSpace.mem_oneSidedPolar]; intro x hx
    have hnx : -x ∈ K' := hsym' ▸ (mem_neg.mpr (by simpa using hx))
    simpa [inner_neg_left, inner_neg_right] using
      InnerProductSpace.mem_oneSidedPolar.mp hqn_Q' (-x) hnx
  let TQ : Fin 8 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![convexHull ℝ (Set.range ![z₀, p10, qp]),
      convexHull ℝ (Set.range ![z₀, qp, p01]),
      convexHull ℝ (Set.range ![z₀, p01, qn]),
      convexHull ℝ (Set.range ![z₀, qn, pm10]),
      convexHull ℝ (Set.range ![z₀, pm10, -qp]),
      convexHull ℝ (Set.range ![z₀, -qp, p0m1]),
      convexHull ℝ (Set.range ![z₀, p0m1, -qn]),
      convexHull ℝ (Set.range ![z₀, -qn, p10])]
  have hTQ_sub : (⋃ i ∈ (Finset.univ : Finset (Fin 8)), TQ i) ⊆ Q' := by
    intro x hx; rw [Set.mem_iUnion₂] at hx; obtain ⟨i, -, hx⟩ := hx
    fin_cases i <;> refine convexHull_min (fun _ hy ↦ ?_) hQ'_conv hx <;>
      · rcases hy with ⟨k, rfl⟩; fin_cases k <;>
          first
          | exact h0_Q' | exact h10_Q' | exact h01_Q' | exact h10n_Q'
          | exact h01n_Q' | exact hqp_Q' | exact hqp_neg | exact hqn_Q' | exact hqn_neg
  have hTQ_cpt (i : Fin 8) : IsCompact (TQ i) := by
    fin_cases i <;> exact isCompact_triangle_finTwo _ _ _
  have hQ_sec0 : TQ 0 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ x 0} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, p10, qp, hα_pos.le])
      (by convert (convex_linear_Ici proj1L 0).inter (convex_linear_Ici projSubL 0) using 1
          ext x; change 0 ≤ x 1 ∧ x 1 ≤ x 0 ↔ 0 ≤ x 1 ∧ 0 ≤ x 0 - x 1
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hQ_sec1 : TQ 1 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ x 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, qp, p01, hα_pos.le])
      (by convert (convex_linear_Ici proj0L 0).inter (convex_linear_Iic projSubL 0) using 1
          ext x; change 0 ≤ x 0 ∧ x 0 ≤ x 1 ↔ 0 ≤ x 0 ∧ x 0 - x 1 ≤ 0
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hQ_sec2 : TQ 2 ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ -x 0 ≤ x 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, p01, qn, hβ_pos.le])
      (by convert (convex_linear_Iic proj0L 0).inter (convex_linear_Ici projAddL 0) using 1
          ext x; change x 0 ≤ 0 ∧ -x 0 ≤ x 1 ↔ x 0 ≤ 0 ∧ 0 ≤ x 0 + x 1
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hQ_sec3 : TQ 3 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ -x 0} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, qn, pm10, hβ_pos.le])
      (by convert (convex_linear_Ici proj1L 0).inter (convex_linear_Iic projAddL 0) using 1
          ext x; change 0 ≤ x 1 ∧ x 1 ≤ -x 0 ↔ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 0
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hQ_sec4 : TQ 4 ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0 ∧ x 0 ≤ x 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, pm10, qp, hα_pos.le])
      (by convert (convex_linear_Iic proj1L 0).inter (convex_linear_Iic projSubL 0) using 1
          ext x; change x 1 ≤ 0 ∧ x 0 ≤ x 1 ↔ x 1 ≤ 0 ∧ x 0 - x 1 ≤ 0
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hQ_sec5 : TQ 5 ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ x 0} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, qp, p0m1, hα_pos.le])
      (by convert (convex_linear_Iic proj0L 0).inter (convex_linear_Ici projSubL 0) using 1
          ext x; change x 0 ≤ 0 ∧ x 1 ≤ x 0 ↔ x 0 ≤ 0 ∧ 0 ≤ x 0 - x 1
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hQ_sec6 : TQ 6 ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 ≤ -x 0} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, p0m1, qn, hβ_pos.le])
      (by convert (convex_linear_Ici proj0L 0).inter (convex_linear_Iic projAddL 0) using 1
          ext x; change 0 ≤ x 0 ∧ x 1 ≤ -x 0 ↔ 0 ≤ x 0 ∧ x 0 + x 1 ≤ 0
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hQ_sec7 : TQ 7 ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0 ∧ -x 0 ≤ x 1} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [z₀, qn, p10, hβ_pos.le])
      (by convert (convex_linear_Iic proj1L 0).inter (convex_linear_Ici projAddL 0) using 1
          ext x; change x 1 ≤ 0 ∧ -x 0 ≤ x 1 ↔ x 1 ≤ 0 ∧ 0 ≤ x 0 + x 1
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  have hTQ_disj := mahlerQ_pairwise_null TQ
    hQ_sec0 hQ_sec1 hQ_sec2 hQ_sec3 hQ_sec4 hQ_sec5 hQ_sec6 hQ_sec7
  have hQ'_bdd : volume Q' ≠ ⊤ := by
    have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K' := by
      obtain ⟨x, hx⟩ := hK'.nonempty_interior
      have hneg_sub : -(interior K') ⊆ K' := by
        intro y hy; rw [← hsym']; exact mem_neg.mpr (interior_subset (mem_neg.mp hy))
      have hnx : -x ∈ interior K' :=
        interior_maximal hneg_sub isOpen_interior.neg (mem_neg.mpr (by simpa using hx))
      simpa using (hK'.convex.interior) hx hnx (by norm_num) (by norm_num)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    let B : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      ⟨K', hK'.convex, hK'.isCompact, hK'.nonempty⟩
    have hQ'_eq : Q' = (B.polarBody h0_int : Set (EuclideanSpace ℝ (Fin 2))) :=
      (B.coe_polarBody h0_int).symm
    rw [hQ'_eq]
    exact (B.polarBody h0_int).isCompact.measure_lt_top.ne
  have hvol_Q' : 2 * (1 + α)⁻¹ + 2 * (1 + β)⁻¹ ≤ volume.real Q' := by
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 8)), volume.real (TQ i) =
        2 * (1 + α)⁻¹ + 2 * (1 + β)⁻¹ := by
      have ha_inv : |(1 + α)⁻¹| = (1 + α)⁻¹ := abs_of_pos (inv_pos.mpr hα_pos)
      have hb_inv : |(1 + β)⁻¹| = (1 + β)⁻¹ := abs_of_pos (inv_pos.mpr hβ_pos)
      rw [Fin.sum_univ_eight,
        show TQ 0 = convexHull ℝ (Set.range ![0, p10, qp]) from rfl, volumeReal_triangle_zero,
        show TQ 1 = convexHull ℝ (Set.range ![0, qp, p01]) from rfl, volumeReal_triangle_zero,
        show TQ 2 = convexHull ℝ (Set.range ![0, p01, qn]) from rfl, volumeReal_triangle_zero,
        show TQ 3 = convexHull ℝ (Set.range ![0, qn, pm10]) from rfl, volumeReal_triangle_zero,
        show TQ 4 = convexHull ℝ (Set.range ![0, pm10, -qp]) from rfl, volumeReal_triangle_zero,
        show TQ 5 = convexHull ℝ (Set.range ![0, -qp, p0m1]) from rfl, volumeReal_triangle_zero,
        show TQ 6 = convexHull ℝ (Set.range ![0, p0m1, -qn]) from rfl, volumeReal_triangle_zero,
        show TQ 7 = convexHull ℝ (Set.range ![0, -qn, p10]) from rfl, volumeReal_triangle_zero]
      simp [p10, p01, pm10, p0m1, qp, qn, ha_inv, hb_inv]; ring
    rw [← hsum, ← volumeReal_biUnion_of_pairwise_null Finset.univ TQ (fun i _ ↦ hTQ_cpt i) hTQ_disj]
    exact measureReal_mono hTQ_sub hQ'_bdd
  have halg : 8 ≤ (2 + α + β) * (2 * (1 + α)⁻¹ + 2 * (1 + β)⁻¹) := by
    have hdenom : 0 < (1 + α) * (1 + β) := mul_pos hα_pos hβ_pos
    have hmul_eq : 2 * (1 + α)⁻¹ + 2 * (1 + β)⁻¹ = 2 * (2 + α + β) / ((1 + α) * (1 + β)) := by
      field_simp [hα_pos.ne', hβ_pos.ne']; ring
    rw [hmul_eq, ← mul_div_assoc, le_div_iff₀ hdenom]
    nlinarith [sq_nonneg (α - β)]
  exact halg.trans (mul_le_mul hvol_K' hvol_Q' (by positivity) (by linarith))

/-- **Unconditional proof of `SymmetricMahlerConjecture 2`**: every origin-symmetric
`2`-dimensional full-dimensional convex body satisfies
`8 ≤ volume.real K * volume.real (InnerProductSpace.oneSidedPolar K)` (equivalently
`2 ≤ makaiVolume K`). -/
theorem symmetricMahlerConjecture_two : SymmetricMahlerConjecture 2 := fun K hK hsym ↦ by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := eight_le_volumeReal_mul_oneSidedPolar_of_finrank_two hK hsym
  norm_num [Nat.factorial] at h ⊢
  exact h

end PlanarSymmetricMahler

/-! ### 4. Concrete benchmarks and sharpness witnesses -/

section BenchmarksAndSharpness

/-- Exact Makai volume of the unit disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`:
`makaiVolume (closedBall 0 1) = Real.pi ^ 2 / 4`. -/
theorem makaiVolume_closedBall_two :
    makaiVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi ^ 2 / 4 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hB_conv : Convex ℝ B := convex_closedBall 0 1
  have hsym : -B = B := by ext x; simp [B]
  have hpolar : InnerProductSpace.oneSidedPolar B = B := by
    ext y; rw [InnerProductSpace.mem_oneSidedPolar]
    constructor
    · intro hy
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hunit : ‖y‖⁻¹ • y ∈ B := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
        have h1 := hy (‖y‖⁻¹ • y) hunit
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0), one_mul] at h1
        exact h1
    · intro hy x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hy hx
      have h1 := (abs_le.mp (abs_real_inner_le_norm x y)).2
      exact h1.trans (le_trans (mul_le_mul_of_nonneg_right hx (norm_nonneg y)) (by linarith))
  have hvol : volume.real B = Real.pi := by
    rw [measureReal_def, InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin]
    have hpi : (√Real.pi ^ 2 / Real.Gamma ((2 : ℝ) / 2 + 1)) = Real.pi := by
      norm_num [Real.Gamma_add_one, Real.sq_sqrt Real.pi_pos.le]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat, hpi,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  have hbridge := volumeReal_mul_oneSidedPolar_eq_two_pow_mul_makaiVolume hB_conv hsym
  rw [hpolar, hvol, finrank_euclideanSpace_fin] at hbridge
  linarith

/-- **Strict planar Makai benchmark**: the closed unit disk in `ℝ²` satisfies strict inequality
`3 / 2 < makaiVolume (closedBall 0 1)` (`π ^ 2 / 4 > 3 / 2`). -/
theorem makaiConjecture_two_strict_closedBall :
    3 / 2 < makaiVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [makaiVolume_closedBall_two]
  nlinarith [Real.pi_gt_three]

/-- **Symmetry sharpness witness**: the `2`-simplex `TauCeti.fullSimplex 2` is a full-dimensional
convex body whose Makai volume is `3 / 2 < 2`, showing that origin-symmetry cannot be omitted
from the symmetric Mahler lower bound `2 ≤ makaiVolume K`. -/
theorem exists_not_symmetric_makaiVolume_lt_two :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConvexBody K ∧ -K ≠ K ∧ makaiVolume K < 2 := by
  refine ⟨TauCeti.fullSimplex 2, ?_, ?_, ?_⟩
  · have hs : IsSimplex (TauCeti.fullSimplex 2) :=
      (Affine.Simplex.stdEuclideanSimplex_closedSimplex 2 ▸ isSimplex_stdEuclideanSimplex 2)
    exact ⟨hs.convex, hs.isCompact, hs.nonempty_interior⟩
  · intro hsym
    have hmem : -!₂[(1 : ℝ), 0] ∈ TauCeti.fullSimplex 2 := by
      have h1 : !₂[(1 : ℝ), 0] ∈ TauCeti.fullSimplex 2 := TauCeti.mem_fullSimplex_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
      rw [← hsym]; exact mem_neg.mpr (by rw [neg_neg]; exact h1)
    have h0 := (TauCeti.mem_fullSimplex_iff.mp hmem).1 0
    simp at h0; linarith
  · rw [makaiVolume_fullSimplex]; norm_num [Nat.factorial]

/-- **Nonempty-interior sharpness witness**: the segment `K = segment ℝ !₂[0, 0] !₂[1, 0]` is
nonempty, compact, and convex, yet `makaiVolume K = 0 < 3 / 2`, showing that nonempty interior
cannot be omitted from `MakaiConjecture 2`. -/
theorem exists_empty_interior_makaiVolume_zero :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      Convex ℝ K ∧ IsCompact K ∧ K.Nonempty ∧ makaiVolume K = 0 := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ !₂[(0 : ℝ), 0] !₂[1, 0]
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {!₂[(1 : ℝ), 0]}
  have hp0_L : !₂[(0 : ℝ), 0] ∈ L :=
    (show (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 from by ext i; fin_cases i <;> rfl) ▸
      L.zero_mem
  have hK_sub : K ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))) := fun _ ⟨a, b, _, _, _, hx⟩ ↦
    hx ▸ L.add_mem (L.smul_mem a hp0_L) (L.smul_mem b (Submodule.subset_span (mem_singleton _)))
  have hL_ne : L ≠ ⊤ := fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ▸ trivial : !₂[(0 : ℝ), 1] ∈ (L : Set _))
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc; simp at h2
  have hvol0 : volume.real K = 0 := by
    rw [measureReal_def, measure_mono_null hK_sub (Measure.addHaar_submodule volume _ hL_ne),
      ENNReal.toReal_zero]
  have hK_cpt : IsCompact K := by
    rw [show K = segment ℝ !₂[(0 : ℝ), 0] !₂[1, 0] from rfl, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  refine ⟨K, convex_segment _ _, hK_cpt, ⟨!₂[0, 0], left_mem_segment _ _ _⟩, ?_⟩
  rw [makaiVolume_def, hvol0, zero_mul]

end BenchmarksAndSharpness

end Convex
