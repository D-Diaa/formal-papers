module

public import PaperLib.Geometry.Convex.Zonoid.CosineTransform
public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volumes of Zonotopes and Curve Zonoids

This module establishes volume formulas for discrete symmetric zonotopes
(`ConvexBody.symmZonotope`) and continuous curve zonoids (`ConvexBody.curveZonoid`) in
`EuclideanSpace ℝ (Fin n)`:

- **Euclidean unit cube volume and mixed volume of segments**:
  `ConvexBody.volume_real_unitCubeBody` computes $\mathrm{vol}_n([-1, 1]^n) = 2^n$, and
  `ConvexBody.mixedVolume_originSegment_eq` evaluates the mixed volume of $n$ origin-symmetric
  segments $[-v_1, v_1], \dots, [-v_n, v_n]$ as $\frac{2^n}{n!} |\det(v_1, \dots, v_n)|$.
- **Discrete symmetric zonotope volume**:
  `ConvexBody.volume_real_symmZonotope_eq_sum_abs_det` and its ordered-tuple refinement
  `ConvexBody.volume_real_symmZonotope_eq_sum_strictMono_abs_det` express the volume of a finite
  Minkowski sum $\sum_{j=1}^m [-v_j, v_j]$ as a sum of $2^n |\det(v_{j_1}, \dots, v_{j_n})|$ over
  $n$-element subsets of generators.
- **Curve zonoids**:
  `ConvexBody.curveZonoid` bundles the Minkowski expectation zonoid of a curve
  $\gamma \colon [a, b] \to \mathbb{R}^n$, together with `ConvexBody.innerSupportFun_curveZonoid`
  and the measurable control-integral characterization
  `ConvexBody.mem_curveZonoid_iff_exists_measurable_abs_le_one`.
- **Hausdorff approximations and integral volume formulas**:
  Riemann and trapezoidal zonotope approximations converge in the Hausdorff metric to
  `ConvexBody.curveZonoid` (`ConvexBody.tendsto_symmZonotope_riemann_curveZonoid`,
  `ConvexBody.tendsto_symmZonotope_trapezoidal_curveZonoid`), yielding the $n$-cube integral
  formula `ConvexBody.volume_real_curveZonoid_eq_cube_integral`, the ordered-simplex integral
  formula `ConvexBody.volume_real_curveZonoid_eq_simplex_integral`, and the infinite-horizon
  extension `ConvexBody.volume_real_randomZonoid_Ici_eq_simplex_integral`.

## Main declarations

- `ConvexBody.volume_real_unitCubeBody`, `ConvexBody.mixedVolume_originSegment_eq`
- `ConvexBody.volume_real_symmZonotope_eq_sum_abs_det`,
  `ConvexBody.volume_real_symmZonotope_eq_sum_strictMono_abs_det`
- `ConvexBody.curveZonoid`, `ConvexBody.curveZonoid_def`, `ConvexBody.isZonoid_curveZonoid`,
  `ConvexBody.innerSupportFun_curveZonoid`,
  `ConvexBody.mem_curveZonoid_iff_exists_measurable_abs_le_one`
- `ConvexBody.tendsto_symmZonotope_riemann_curveZonoid`,
  `ConvexBody.tendsto_symmZonotope_trapezoidal_curveZonoid`
- `ConvexBody.volume_real_curveZonoid_eq_cube_integral`,
  `ConvexBody.volume_real_curveZonoid_eq_simplex_integral`,
  `ConvexBody.tendsto_curveZonoid_randomZonoid_Ici`,
  `ConvexBody.volume_real_randomZonoid_Ici_eq_simplex_integral`
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Unit cube volume and mixed volume of origin-symmetric segments -/

section UnitCubeAndSegment

/-- The $n$-dimensional Lebesgue volume of `unitCubeBody n` in `EuclideanSpace ℝ (Fin n)`
equals $2^n$. -/
theorem volume_real_unitCubeBody (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
      (unitCubeBody n : Set (EuclideanSpace ℝ (Fin n))) = (2 : ℝ) ^ n := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hpre : (unitCubeBody n : Set (EuclideanSpace ℝ (Fin n))) =
      e ⁻¹' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [SetLike.mem_coe, mem_unitCubeBody, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Icc, abs_le]
    rfl
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  rw [hpre, Measure.real, hmp.measure_preimage_equiv, volume_pi_pi]
  simp [Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num]

private lemma map_finset_sum_body {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →L[ℝ] W) (I : Finset ι)
    (K : ι → ConvexBody V) :
    (∑ i ∈ I, K i).map T = ∑ i ∈ I, (K i).map T := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    ext y
    simp [coe_map]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext y
    simp only [coe_map, coe_add, Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨T u, ⟨u, hu, rfl⟩, T v, ⟨v, hv, rfl⟩, (map_add T u v).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, map_add T u v⟩

private lemma mixedVolume_map_continuousLinearMap {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun i ↦ (K i).map T) = |LinearMap.det T.toLinearMap| * mixedVolume K := by
  rw [mixedVolume_def, mixedVolume_def, ← mul_assoc, mul_comm |LinearMap.det T.toLinearMap|,
    mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← map_finset_sum_body T I K, coe_map, Measure.real]
  have himg : (T '' ((∑ i ∈ I, K i : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _)) =
      T.toLinearMap '' ((∑ i ∈ I, K i : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) := rfl
  rw [himg, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]
  ring

private lemma coe_finset_sum_subset_submodule {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (I : Finset ι) (K : ι → ConvexBody E) {H : Submodule ℝ E}
    (hK : ∀ i ∈ I, (K i : Set E) ⊆ (H : Set E)) :
    ((∑ i ∈ I, K i : ConvexBody E) : Set E) ⊆ (H : Set E) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro x hx
    rw [Finset.sum_empty, coe_zero] at hx
    rw [Set.mem_zero.mp hx]
    exact H.zero_mem
  | insert a s ha ih =>
    intro x hx
    rw [Finset.sum_insert ha, coe_add] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact H.add_mem (hK a (Finset.mem_insert_self a s) hu)
      (ih (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi)) hv)

private lemma mixedVolume_basis_segments {n : ℕ} (hn : 1 ≤ n) :
    mixedVolume (fun i : Fin n ↦ originSegment (EuclideanSpace.single i (1 : ℝ))) =
      (2 : ℝ) ^ n / (Nat.factorial n : ℝ) := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun i ↦ originSegment (e i)
  have hsum_cube : (∑ r : Fin n, (1 : ℝ) • K r) = unitCubeBody n := by
    rw [unitCubeBody_def, symmZonotope_def]
    exact Finset.sum_congr rfl fun r _ ↦ SetLike.coe_injective (by rw [coe_smul, one_smul])
  have hpoly := volume_sum_smul_eq_sum_mixedVolume hn K (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  rw [hsum_cube, volume_real_unitCubeBody] at hpoly
  have hnoninj : ∀ j : Fin n → Fin n, ¬ Function.Injective j → mixedVolume (K ∘ j) = 0 := by
    intro j hj
    have hnsurj : ¬ Function.Surjective j := fun hs ↦ hj (Finite.injective_iff_surjective.mpr hs)
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin n, r₀ ∉ Set.range j := by
      by_contra hcon; push Not at hcon; exact hnsurj hcon
    let proj : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x r₀
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker proj
    have hH_ne : H ≠ ⊤ := fun htop ↦ by
      have hmem : e r₀ ∈ H := htop.symm ▸ Submodule.mem_top
      have hval : (e r₀) r₀ = 0 := LinearMap.mem_ker.mp hmem
      have hsingle : (e r₀) r₀ = 1 := PiLp.single_eq_same (p := 2) (β := fun _ : Fin n ↦ ℝ) r₀ 1
      linarith
    have hH_vol : (volume : Measure (EuclideanSpace ℝ (Fin n))) (H : Set _) = 0 :=
      Measure.addHaar_submodule volume H hH_ne
    have hslot : ∀ i : Fin n, (K (j i) : Set (EuclideanSpace ℝ (Fin n))) ⊆ (H : Set _) := by
      intro i x hx
      rw [SetLike.mem_coe, mem_originSegment, segment_eq_image] at hx
      obtain ⟨t, -, rfl⟩ := hx
      change (((1 - t) • (-e (j i)) + t • e (j i)) r₀) = 0
      have hjne : j i ≠ r₀ := fun heq ↦ hr₀ ⟨i, heq⟩
      have he0 : (e (j i)) r₀ = 0 :=
        PiLp.single_eq_of_ne' (p := 2) (β := fun _ : Fin n ↦ ℝ) hjne (1 : ℝ)
      simp [he0]
    rw [mixedVolume_def, Finset.sum_eq_zero, mul_zero]
    intro I _
    have hsub :
        ((∑ i ∈ I, (K ∘ j) i : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) ⊆ (H : Set (EuclideanSpace ℝ (Fin n))) :=
      coe_finset_sum_subset_submodule I (K ∘ j) fun i _ ↦ hslot i
    rw [Measure.real, measure_mono_null hsub hH_vol, ENNReal.toReal_zero, mul_zero]
  have hinj : ∀ j : Fin n → Fin n, Function.Injective j →
      mixedVolume (K ∘ j) = mixedVolume K := by
    intro j hj
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
    change mixedVolume (K ∘ σ) = mixedVolume K
    exact mixedVolume_comp_perm K σ
  have hsplit : (∑ j : Fin n → Fin n, mixedVolume (K ∘ j) * ∏ _ : Fin n, (1 : ℝ)) =
      ∑ j : Fin n → Fin n, if Function.Injective j then mixedVolume K else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one]
    split_ifs with hj
    · exact hinj j hj
    · exact hnoninj j hj
  rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hpoly
  have hcard : ((Finset.univ : Finset (Fin n → Fin n)).filter Function.Injective).card =
      Nat.factorial n := by
    let F := (Finset.univ : Finset (Fin n → Fin n)).filter Function.Injective
    have heq := Fintype.card_congr
      { toFun := fun j : F ↦
          Equiv.ofBijective j.1 (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp j.2).2)
        invFun := fun σ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩⟩
        left_inv := fun j ↦ by ext i; rfl
        right_inv := fun σ ↦ by ext i; rfl }
    rw [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] at heq
    exact heq
  rw [hcard] at hpoly
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (by linarith)

/-- Mixed volume of $n$ origin-symmetric segments $[-v_0, v_0], \dots, [-v_{n-1}, v_{n-1}]$ in
`EuclideanSpace ℝ (Fin n)`:
$$V([-v_0, v_0], \dots, [-v_{n-1}, v_{n-1}]) = \frac{2^n}{n!} |\det(v_0, \dots, v_{n-1})|.$$ -/
theorem mixedVolume_originSegment_eq {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    mixedVolume (fun i ↦ originSegment (v i)) =
      ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * |(Matrix.of fun i j ↦ v j i).det| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mixedVolume_fin_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Matrix.det_fin_zero, abs_one, mul_one]
  · let T_lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun x ↦ ∑ j : Fin n, x j • v j
        map_add' := fun x y ↦ by
          simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := T_lin.toContinuousLinearMap
    have hTe : ∀ j : Fin n, T (EuclideanSpace.single j (1 : ℝ)) = v j := fun j ↦ by
      change (∑ k : Fin n, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) k • v k) =
        v j
      simp
    have hmap : (fun i : Fin n ↦ originSegment (v i)) =
        fun i : Fin n ↦ (originSegment (EuclideanSpace.single i (1 : ℝ))).map T := by
      funext i
      rw [map_originSegment, hTe i]
    have hdet : LinearMap.det T_lin = (Matrix.of fun i j ↦ v j i).det := by
      let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b T_lin]
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.of_apply]
      have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by
        simp [b, EuclideanSpace.basisFun_apply]
      change (T (b j)) i = v j i
      rw [hbj, hTe j]
    rw [hmap, mixedVolume_map_continuousLinearMap, show T.toLinearMap = T_lin from rfl, hdet,
      mixedVolume_basis_segments hn, mul_comm]

end UnitCubeAndSegment

/-! ### Section 2: Volumes of discrete symmetric zonotopes -/

section DiscreteZonotopeVolume

private lemma exists_perm_strictMono_of_injective {n : ℕ} {α : Type*} [LinearOrder α]
    {t : Fin n → α} (ht : Function.Injective t) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (t ∘ σ) := by
  let A : Finset α := Finset.univ.image t
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injective _ ht, Finset.card_fin]
  let e := A.orderEmbOfFin hA_card
  have he_surj : ∀ k : Fin n, ∃ i : Fin n, e i = t k := fun k ↦ by
    have hmem : t k ∈ Finset.image (A.orderEmbOfFin hA_card) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    exact (Finset.mem_image.mp hmem).imp fun i hi ↦ hi.2
  choose g hg using he_surj
  have hg_inj : Function.Injective g := fun k₁ k₂ hk ↦ ht (by rw [← hg k₁, ← hg k₂, hk])
  let τ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hτ_eq : t ∘ τ.symm = e := funext fun k ↦ by
    change t (τ.symm k) = e k
    rw [← hg (τ.symm k)]
    exact congrArg e (τ.apply_symm_apply k)
  exact ⟨τ.symm, hτ_eq ▸ e.strictMono⟩

/-- Volume of a discrete centrally symmetric zonotope $\sum_{r=0}^{m-1} [-v_r, v_r]$ in
`EuclideanSpace ℝ (Fin n)` ($n \ge 1$) as an unordered sum of determinants over all $n$-tuples
`j : Fin n → Fin m`. -/
theorem volume_real_symmZonotope_eq_sum_abs_det {n m : ℕ} (hn : 1 ≤ n)
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (symmZonotope Finset.univ v : Set (EuclideanSpace ℝ (Fin n))) =
      ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
        ∑ j : Fin n → Fin m, |(Matrix.of fun i k ↦ v (j k) i).det| := by
  let K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun r ↦ originSegment (v r)
  have hsum : (∑ r : Fin m, (1 : ℝ) • K r) = symmZonotope Finset.univ v := by
    rw [symmZonotope_def]
    exact Finset.sum_congr rfl fun r _ ↦ SetLike.coe_injective (by rw [coe_smul, one_smul])
  have hpoly := volume_sum_smul_eq_sum_mixedVolume hn K (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  rw [hsum] at hpoly
  rw [hpoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one]
  exact mixedVolume_originSegment_eq (fun k ↦ v (j k))

/-- Volume of a discrete centrally symmetric zonotope $\sum_{r=0}^{m-1} [-v_r, v_r]$ in
`EuclideanSpace ℝ (Fin n)` ($n \ge 1$) as a sum of $2^n |\det(v_{j_0}, \dots, v_{j_{n-1}})|$
over strictly increasing $n$-tuples `j : Fin n → Fin m`. -/
theorem volume_real_symmZonotope_eq_sum_strictMono_abs_det {n m : ℕ} (hn : 1 ≤ n)
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (symmZonotope Finset.univ v : Set (EuclideanSpace ℝ (Fin n))) =
      (2 : ℝ) ^ n *
        ∑ j ∈ (Finset.univ : Finset (Fin n → Fin m)).filter StrictMono,
          |(Matrix.of fun i k ↦ v (j k) i).det| := by
  rw [volume_real_symmZonotope_eq_sum_abs_det hn v]
  let F_inj : Finset (Fin n → Fin m) := Finset.univ.filter Function.Injective
  let F_mono : Finset (Fin n → Fin m) := Finset.univ.filter StrictMono
  have hnoninj : ∑ j : Fin n → Fin m, |(Matrix.of fun i k ↦ v (j k) i).det| =
      ∑ j ∈ F_inj, |(Matrix.of fun i k ↦ v (j k) i).det| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n → Fin m ↦ ¬ Function.Injective j),
        |(Matrix.of fun i k ↦ v (j k) i).det| = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨k₁, k₂, hjk, hne⟩ := Function.not_injective_iff.mp (Finset.mem_filter.mp hj).2
      rw [Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [hjk]), abs_zero]
    rw [hzero, add_zero]
  have hperm_eq : ∀ (j₀ : Fin n → Fin m) (σ : Equiv.Perm (Fin n)),
      |(Matrix.of fun i k ↦ v (j₀ (σ k)) i).det| = |(Matrix.of fun i k ↦ v (j₀ k) i).det| := by
    intro j₀ σ
    have hsub : (Matrix.of fun i k ↦ v (j₀ (σ k)) i) =
        (Matrix.of fun i k ↦ v (j₀ k) i).submatrix id σ := by
      ext i k; rfl
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by exact_mod_cast Equiv.Perm.sign_abs σ
    rw [hsub, Matrix.det_permute', abs_mul, hsign, one_mul]
  let φ : F_mono × Equiv.Perm (Fin n) → F_inj := fun p ↦
    ⟨p.1.1 ∘ p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp p.1.2).2.injective.comp p.2.injective⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨j₁, hj₁⟩, σ₁⟩ ⟨⟨j₂, hj₂⟩, σ₂⟩ heq
      have hfn : j₁ ∘ σ₁ = j₂ ∘ σ₂ := congrArg Subtype.val heq
      have hj₁_m : StrictMono j₁ := (Finset.mem_filter.mp hj₁).2
      have hj₂_m : StrictMono j₂ := (Finset.mem_filter.mp hj₂).2
      have hset : Finset.univ.image j₁ = Finset.univ.image j₂ := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hk⟩ ↦
            ⟨σ₂ (σ₁.symm k), by simpa [hk] using (congrFun hfn (σ₁.symm k)).symm⟩,
          fun ⟨k, hk⟩ ↦ ⟨σ₁ (σ₂.symm k), by simpa [hk] using congrFun hfn (σ₂.symm k)⟩⟩
      have hcard₁ : (Finset.univ.image j₁).card = n := by
        rw [Finset.card_image_of_injective _ hj₁_m.injective, Finset.card_fin]
      have hj₁_eq := Finset.orderEmbOfFin_unique hcard₁
        (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)) hj₁_m
      have hj₂_eq := Finset.orderEmbOfFin_unique hcard₁
        (fun k ↦ hset ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) hj₂_m
      have hj_eq : j₁ = j₂ := hj₁_eq.trans hj₂_eq.symm
      subst hj_eq
      have hσ : σ₁ = σ₂ := Equiv.ext fun k ↦ hj₁_m.injective (congrFun hfn k)
      subst hσ
      rfl
    · rintro ⟨j, hj⟩
      obtain ⟨σ, hσ⟩ := exists_perm_strictMono_of_injective (Finset.mem_filter.mp hj).2
      refine ⟨⟨⟨j ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩, σ.symm⟩,
        Subtype.ext (funext fun k ↦ ?_)⟩
      change j (σ (σ.symm k)) = j k
      rw [σ.apply_symm_apply]
  have hbij_sum : ∑ j ∈ F_inj, |(Matrix.of fun i k ↦ v (j k) i).det| =
      ∑ j₀ ∈ F_mono, (Nat.factorial n : ℝ) * |(Matrix.of fun i k ↦ v (j₀ k) i).det| := by
    rw [← Finset.sum_coe_sort F_inj, ← Fintype.sum_bijective φ hφ_bij
      (fun p ↦ |(Matrix.of fun i k ↦ v ((φ p).1 k) i).det|)
      (fun j ↦ |(Matrix.of fun i k ↦ v (j.1 k) i).det|) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hinner : ∀ j₀ : F_mono,
        (∑ σ : Equiv.Perm (Fin n), |(Matrix.of fun i k ↦ v ((φ (j₀, σ)).1 k) i).det|) =
          (Nat.factorial n : ℝ) * |(Matrix.of fun i k ↦ v (j₀.1 k) i).det| := fun j₀ ↦ by
      have hperm_j₀ : ∀ σ : Equiv.Perm (Fin n),
          |(Matrix.of fun i k ↦ v ((φ (j₀, σ)).1 k) i).det| =
            |(Matrix.of fun i k ↦ v (j₀.1 k) i).det| := fun σ ↦ by
        simpa only [φ, Function.comp_apply] using hperm_eq j₀.1 σ
      simp_rw [hperm_j₀, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hinner]
    exact Finset.sum_coe_sort F_mono
      (fun j₀ ↦ (Nat.factorial n : ℝ) * |(Matrix.of fun i k ↦ v (j₀ k) i).det|)
  rw [hnoninj, hbij_sum, ← Finset.mul_sum]
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  dsimp only [F_mono]
  field_simp [hfac_ne]

end DiscreteZonotopeVolume

/-! ### Section 3: Curve zonoids and measurable control-integral characterization -/

section CurveZonoid

private lemma integral_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Set.Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma intervalIntegral_smul_inner_eq {n : ℕ} {a b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → ℝ}
    (hu : IntervalIntegrable (fun t ↦ u t • γ t) volume a b)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪∫ t in a..b, u t • γ t, w⟫_ℝ = ∫ t in a..b, u t * ⟪γ t, w⟫_ℝ := by
  rw [real_inner_comm]
  change (innerSL ℝ w) (∫ t in a..b, u t • γ t) = _
  rw [← (innerSL ℝ w).intervalIntegral_comp_comm hu]
  simp [innerSL_apply_apply, real_inner_comm]

/-- The **curve zonoid** associated with a Bochner-integrable curve
$\gamma \colon [a, b] \to \mathbb{R}^n$, defined as the random-segment / Minkowski expectation
zonoid `randomZonoid γ hγ.integrable` with respect to Lebesgue measure restricted to `[a, b]`. -/
noncomputable def curveZonoid {n : ℕ} {a b : ℝ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : IntegrableOn γ (Set.Icc a b) volume) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  randomZonoid γ hγ.integrable

/-- Definitional unfolding of `ConvexBody.curveZonoid`. -/
theorem curveZonoid_def {n : ℕ} {a b : ℝ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : IntegrableOn γ (Set.Icc a b) volume) :
    curveZonoid γ hγ = randomZonoid γ hγ.integrable :=
  (rfl)

/-- Every `ConvexBody.curveZonoid` is a zonoid. -/
theorem isZonoid_curveZonoid {n : ℕ} {a b : ℝ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : IntegrableOn γ (Set.Icc a b) volume) :
    (curveZonoid γ hγ).IsZonoid :=
  isZonoid_randomZonoid γ hγ.integrable

/-- Inner-product support function of `ConvexBody.curveZonoid γ hγ` for $a \le b$:
$h_{Z(\gamma)}(u) = \int_a^b |\langle \gamma(t), u \rangle|\,\mathrm{d}t$. -/
@[simp, grind =]
theorem innerSupportFun_curveZonoid {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : IntegrableOn γ (Set.Icc a b) volume)
    (u : EuclideanSpace ℝ (Fin n)) :
    (curveZonoid γ hγ).innerSupportFun u = ∫ t in a..b, |⟪γ t, u⟫_ℝ| := by
  rw [curveZonoid_def, innerSupportFun_randomZonoid, integral_Icc_eq_intervalIntegral hab]

private lemma integrableOn_smul_of_abs_le_one {n : ℕ} {a b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IntegrableOn γ (Set.Icc a b) volume)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_le : ∀ t, |u t| ≤ 1) :
    IntegrableOn (fun t ↦ u t • γ t) (Set.Icc a b) volume := by
  refine Integrable.mono' hγ.norm (hu_meas.aestronglyMeasurable.smul hγ.1) ?_
  filter_upwards with t
  simpa [norm_smul, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right (hu_le t) (norm_nonneg (γ t))

/-- Bang-bang / $L^\infty([a,b], [-1,1])$ control-integral representation of `curveZonoid γ hγ`
for $a \le b$:
$x \in Z(\gamma) \iff \exists u \colon \mathbb{R} \to [-1, 1]$ measurable with
$x = \int_a^b u(t)\,\gamma(t)\,\mathrm{d}t$. -/
theorem mem_curveZonoid_iff_exists_measurable_abs_le_one {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : IntegrableOn γ (Set.Icc a b) volume)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (curveZonoid γ hγ : Set (EuclideanSpace ℝ (Fin n))) ↔
      ∃ u : ℝ → ℝ, Measurable u ∧ (∀ t, |u t| ≤ 1) ∧ x = ∫ t in a..b, u t • γ t := by
  let Kset : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | ∃ u : ℝ → ℝ, Measurable u ∧ (∀ t, |u t| ≤ 1) ∧ y = ∫ t in a..b, u t • γ t}
  have hK_ne : Kset.Nonempty := ⟨0, ⟨0, measurable_zero, fun _ ↦ by simp, by simp⟩⟩
  have hK_conv : Convex ℝ Kset := by
    rintro _ ⟨u₁, hu₁_m, hu₁_b, rfl⟩ _ ⟨u₂, hu₂_m, hu₂_b, rfl⟩ c₁ c₂ hc₁ hc₂ hc
    refine ⟨fun t ↦ c₁ * u₁ t + c₂ * u₂ t, (hu₁_m.const_mul c₁).add (hu₂_m.const_mul c₂),
      fun t ↦ ?_, ?_⟩
    · calc |c₁ * u₁ t + c₂ * u₂ t|
          ≤ |c₁ * u₁ t| + |c₂ * u₂ t| := abs_add_le _ _
        _ = c₁ * |u₁ t| + c₂ * |u₂ t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
        _ ≤ c₁ * 1 + c₂ * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (hu₁_b t) hc₁)
            (mul_le_mul_of_nonneg_left (hu₂_b t) hc₂)
        _ = 1 := by linarith
    · have hi₁ : IntervalIntegrable (fun t ↦ u₁ t • γ t) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (integrableOn_smul_of_abs_le_one hγ hu₁_m hu₁_b)
      have hi₂ : IntervalIntegrable (fun t ↦ u₂ t • γ t) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (integrableOn_smul_of_abs_le_one hγ hu₂_m hu₂_b)
      have hsmul : (fun t ↦ (c₁ * u₁ t + c₂ * u₂ t) • γ t) =
          fun t ↦ c₁ • (u₁ t • γ t) + c₂ • (u₂ t • γ t) := by
        funext t
        rw [add_smul, smul_smul, smul_smul]
      have hi₁' : IntervalIntegrable (fun t ↦ c₁ • (u₁ t • γ t)) volume a b := hi₁.smul c₁
      have hi₂' : IntervalIntegrable (fun t ↦ c₂ • (u₂ t • γ t)) volume a b := hi₂.smul c₂
      symm
      rw [hsmul, intervalIntegral.integral_add hi₁' hi₂',
        intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  have hK_seq : IsSeqCompact Kset := by
    intro y hy
    choose u hu_m hu_b hy_eq using hy
    let U : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1)
    have hU_comp : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hU_conv : Convex ℝ U := convex_pi fun _ _ ↦ convex_Icc (-1) 1
    let v : ℕ → ℝ → (Fin 1 → ℝ) := fun j t _ ↦ u j t
    have hv_meas : ∀ j, AEStronglyMeasurable (v j) (volume.restrict (Set.Icc a b)) := fun j ↦
      (measurable_pi_iff.mpr fun _ ↦ hu_m j).aestronglyMeasurable
    have hv_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Set.Icc a b), v j t ∈ U := fun j ↦
      Filter.Eventually.of_forall fun t _ _ ↦ abs_le.mp (hu_b j t)
    obtain ⟨φ, v_lim, hφ_mono, hv_lim_meas, hv_lim_mem, hweak⟩ :=
      Dynamics.exists_subseq_weak_tendsto_mem_convex hab hU_comp hU_conv hv_meas hv_mem
    let w := hv_lim_meas.mk v_lim
    have hw_meas : Measurable w := hv_lim_meas.stronglyMeasurable_mk.measurable
    have hw_ae : v_lim =ᵐ[volume.restrict (Set.Icc a b)] w := hv_lim_meas.ae_eq_mk
    let u_lim : ℝ → ℝ := fun t ↦ max (-1) (min 1 (w t 0))
    have hu_lim_m : Measurable u_lim :=
      measurable_const.max (measurable_const.min ((measurable_pi_apply 0).comp hw_meas))
    have hu_lim_b : ∀ t, |u_lim t| ≤ 1 := fun t ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hu_lim_ae : (fun t ↦ v_lim t 0) =ᵐ[volume.restrict (Set.Icc a b)] u_lim := by
      filter_upwards [hv_lim_mem, hw_ae] with t ht_mem ht_eq
      have hw_mem : w t 0 ∈ Set.Icc (-1 : ℝ) 1 := ht_eq ▸ ht_mem 0 (Set.mem_univ 0)
      simp only [u_lim, ht_eq, min_eq_right hw_mem.2, max_eq_right hw_mem.1]
    refine ⟨∫ t in a..b, u_lim t • γ t, ⟨u_lim, hu_lim_m, hu_lim_b, rfl⟩,
      φ, hφ_mono, ?_⟩
    have hpi : Tendsto (fun r ↦ WithLp.ofLp (y (φ r))) atTop
        (𝓝 (WithLp.ofLp (∫ t in a..b, u_lim t • γ t))) := by
      rw [tendsto_pi_nhds]
      intro i
      let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj i).comp
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap
      have hγi_int : IntegrableOn (fun t ↦ γ t i) (Set.Icc a b) volume := proj.integrable_comp hγ
      have hlim_i := hweak 0 (fun t ↦ γ t i) hγi_int
      have hval_r : ∀ r, (WithLp.ofLp (y (φ r))) i =
          ∫ t in a..b, v (φ r) t 0 * γ t i := fun r ↦ by
        rw [hy_eq (φ r)]
        change proj (∫ t in a..b, u (φ r) t • γ t) = _
        have hi_r : IntervalIntegrable (fun t ↦ u (φ r) t • γ t) volume a b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            (integrableOn_smul_of_abs_le_one hγ (hu_m (φ r)) (hu_b (φ r)))
        rw [← proj.intervalIntegral_comp_comm hi_r]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        change (WithLp.ofLp (u (φ r) t • γ t)) i = u (φ r) t * (WithLp.ofLp (γ t)) i
        rw [PiLp.smul_apply, smul_eq_mul]
      have hval_lim : ∫ t in a..b, v_lim t 0 * γ t i =
          (WithLp.ofLp (∫ t in a..b, u_lim t • γ t)) i := by
        change _ = proj (∫ t in a..b, u_lim t • γ t)
        have hi_lim : IntervalIntegrable (fun t ↦ u_lim t • γ t) volume a b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            (integrableOn_smul_of_abs_le_one hγ hu_lim_m hu_lim_b)
        rw [← proj.intervalIntegral_comp_comm hi_lim,
          ← integral_Icc_eq_intervalIntegral hab, ← integral_Icc_eq_intervalIntegral hab]
        refine integral_congr_ae ?_
        filter_upwards [hu_lim_ae] with t ht
        change v_lim t 0 * γ t i = (u_lim t • γ t) i
        rw [ht, PiLp.smul_apply, smul_eq_mul]
      simpa only [hval_r, hval_lim] using hlim_i
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp hpi
  let K : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    ⟨Kset, hK_conv, hK_seq.isCompact, hK_ne⟩
  have hK_eq : K = curveZonoid γ hγ := by
    rw [curveZonoid_def]
    refine eq_randomZonoid_of_forall_innerSupportFun_eq fun w ↦ ?_
    rw [integral_Icc_eq_intervalIntegral hab]
    refine le_antisymm (K.innerSupportFun_le_iff.mpr ?_) ?_
    · rintro _ ⟨u, hu_m, hu_b, rfl⟩
      have hi_ug : IntervalIntegrable (fun t ↦ u t • γ t) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (integrableOn_smul_of_abs_le_one hγ hu_m hu_b)
      rw [intervalIntegral_smul_inner_eq hi_ug w,
        ← integral_Icc_eq_intervalIntegral hab, ← integral_Icc_eq_intervalIntegral hab]
      have h_int1 : IntegrableOn (fun t ↦ u t * ⟪γ t, w⟫_ℝ) (Set.Icc a b) volume :=
        ((innerSL ℝ w).integrable_comp (integrableOn_smul_of_abs_le_one hγ hu_m hu_b)).congr
          (Filter.Eventually.of_forall fun t ↦ by simp [innerSL_apply_apply, real_inner_comm])
      have h_int2 : IntegrableOn (fun t ↦ |⟪γ t, w⟫_ℝ|) (Set.Icc a b) volume :=
        ((innerSL ℝ w).integrable_comp hγ).norm.congr
          (Filter.Eventually.of_forall fun t ↦ by simp [innerSL_apply_apply, real_inner_comm])
      refine integral_mono_ae h_int1 h_int2 (Filter.Eventually.of_forall fun t ↦ ?_)
      calc u t * ⟪γ t, w⟫_ℝ ≤ |u t * ⟪γ t, w⟫_ℝ| := le_abs_self _
        _ = |u t| * |⟪γ t, w⟫_ℝ| := abs_mul _ _
        _ ≤ 1 * |⟪γ t, w⟫_ℝ| := mul_le_mul_of_nonneg_right (hu_b t) (abs_nonneg _)
        _ = |⟪γ t, w⟫_ℝ| := one_mul _
    · let γ' := hγ.1.mk γ
      have hγ'_meas : Measurable γ' := hγ.1.stronglyMeasurable_mk.measurable
      have hγ'_ae : γ =ᵐ[volume.restrict (Set.Icc a b)] γ' := hγ.1.ae_eq_mk
      let u_w : ℝ → ℝ := fun t ↦ if 0 ≤ ⟪γ' t, w⟫_ℝ then 1 else -1
      have hu_w_m : Measurable u_w :=
        Measurable.ite
          (measurableSet_le measurable_const
            ((continuous_id.inner continuous_const).measurable.comp hγ'_meas))
          measurable_const measurable_const
      have hu_w_b : ∀ t, |u_w t| ≤ 1 := fun t ↦ by dsimp only [u_w]; split_ifs <;> norm_num
      have hmem_w : (∫ t in a..b, u_w t • γ t) ∈ K := ⟨u_w, hu_w_m, hu_w_b, rfl⟩
      have hi_uw : IntervalIntegrable (fun t ↦ u_w t • γ t) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (integrableOn_smul_of_abs_le_one hγ hu_w_m hu_w_b)
      have hle := K.inner_le_innerSupportFun w hmem_w
      have hinner_w : ⟪∫ t in a..b, u_w t • γ t, w⟫_ℝ = ∫ t in a..b, |⟪γ t, w⟫_ℝ| := by
        rw [intervalIntegral_smul_inner_eq hi_uw w,
          ← integral_Icc_eq_intervalIntegral hab, ← integral_Icc_eq_intervalIntegral hab]
        refine integral_congr_ae ?_
        filter_upwards [hγ'_ae] with t ht
        rw [ht]
        dsimp only [u_w]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      rwa [hinner_w] at hle
  rw [← hK_eq]
  rfl

end CurveZonoid

/-! ### Section 4: Riemann and trapezoidal Hausdorff approximations -/

section HausdorffApproximation

private lemma dist_le_of_forall_innerSupportFun_sub_le {n : ℕ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} {C : ℝ}
    (h : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 →
      |K.innerSupportFun u - L.innerSupportFun u| ≤ C) :
    dist K L ≤ C := by
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  let u : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hK := K.innerSupportFun_eq_supportFun_toDual u
  have hL := L.innerSupportFun_eq_supportFun_toDual u
  simp only [u, LinearIsometryEquiv.apply_symm_apply] at hK hL
  dsimp only
  rw [← hK, ← hL]
  exact h u (by simpa [u, LinearIsometryEquiv.norm_map] using mem_closedBall_zero_iff.mp hf)

/-- Riemann zonotope approximations converge in the Hausdorff metric to `curveZonoid γ hγ` for
any continuous curve `γ` on `[a, b]` (`a ≤ b`). -/
theorem tendsto_symmZonotope_riemann_curveZonoid {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : IntegrableOn γ (Set.Icc a b) volume)
    (hγ_cont : ContinuousOn γ (Set.Icc a b)) :
    Tendsto
      (fun N : ℕ ↦
        symmZonotope Finset.univ
          (fun k : Fin N ↦ ((b - a) / (N : ℝ)) • γ (a + (k : ℝ) * ((b - a) / (N : ℝ)))))
      atTop (𝓝 (curveZonoid γ hγ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨0, fun N _ ↦ ?_⟩
    refine (dist_le_of_forall_innerSupportFun_sub_le fun u _ ↦ ?_).trans_lt hε
    rw [innerSupportFun_symmZonotope, innerSupportFun_curveZonoid le_rfl]
    simp [sub_self]
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hγ_unif : UniformContinuousOn γ (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont
    set η : ℝ := ε / (2 * (b - a))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hγ_unif η hη_pos
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN_ge1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
    set h : ℝ := (b - a) / (N : ℝ)
    have hh_pos : 0 < h := div_pos hba hN_pos
    have hh_lt_δ : h < δ := by
      have hN_gt : (b - a) / δ < (N : ℝ) :=
        hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
      have hmul : b - a < δ * (N : ℝ) := by rw [div_lt_iff₀ hδ_pos] at hN_gt; linarith
      exact (div_lt_iff₀ hN_pos).mpr hmul
    have hdist_le : dist (symmZonotope Finset.univ
        (fun k : Fin N ↦ h • γ (a + (k : ℝ) * h))) (curveZonoid γ hγ) ≤ ε / 2 := by
      refine dist_le_of_forall_innerSupportFun_sub_le fun u hu ↦ ?_
      rw [innerSupportFun_symmZonotope, innerSupportFun_curveZonoid hab]
      let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
      have ht0 : t 0 = a := by simp [t]
      have htN : t N = b := by
        dsimp only [t, h]; rw [mul_div_cancel₀ _ hN_pos.ne', add_sub_cancel]
      have ht_mem : ∀ k ≤ N, t k ∈ Set.Icc a b := fun k hk ↦ by
        refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_pos.le), ?_⟩
        calc a + (k : ℝ) * h ≤ a + (N : ℝ) * h :=
              add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le) a
          _ = b := htN
      have h_int : ∀ k < N,
          IntervalIntegrable (fun s ↦ |⟪γ s, u⟫_ℝ|) volume (t k) (t (k + 1)) := by
        intro k hk
        have hle : t k ≤ t (k + 1) := by dsimp only [t]; push_cast; linarith [hh_pos]
        have hsub : Set.Icc (t k) (t (k + 1)) ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc (ht_mem k hk.le).1 (ht_mem (k + 1) hk).2
        exact ((hγ_cont.mono hsub).inner continuousOn_const).abs.intervalIntegrable_of_Icc hle
      have hsum_int : ∫ s in a..b, |⟪γ s, u⟫_ℝ| =
          ∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), |⟪γ s, u⟫_ℝ| := by
        rw [← ht0, ← htN]
        exact (intervalIntegral.sum_integral_adjacent_intervals h_int).symm
      have hsum_riem : ∑ k : Fin N, |⟪h • γ (a + (k : ℝ) * h), u⟫_ℝ| =
          ∑ k ∈ Finset.range N, h * |⟪γ (t k), u⟫_ℝ| := by
        have hswap : (∑ k : Fin N, |⟪h • γ (a + (k : ℝ) * h), u⟫_ℝ|) =
            ∑ k : Fin N, h * |⟪γ (t k.1), u⟫_ℝ| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_smul_left, abs_mul, abs_of_nonneg hh_pos.le]
        rw [hswap, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ h * |⟪γ (t k), u⟫_ℝ|)]
      rw [hsum_riem, hsum_int, ← Finset.sum_sub_distrib]
      have hstep : ∀ k ∈ Finset.range N,
          |(h * |⟪γ (t k), u⟫_ℝ| - ∫ s in t k..t (k + 1), |⟪γ s, u⟫_ℝ|)| ≤ h * η := by
        intro k hk
        rw [Finset.mem_range] at hk
        have htk_le : t k ≤ t (k + 1) := by dsimp only [t]; push_cast; linarith [hh_pos]
        have hdiff_t : t (k + 1) - t k = h := by dsimp only [t]; push_cast; ring
        have hconst : h * |⟪γ (t k), u⟫_ℝ| = ∫ _ in t k..t (k + 1), |⟪γ (t k), u⟫_ℝ| := by
          rw [intervalIntegral.integral_const, hdiff_t, smul_eq_mul]
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (h_int k hk)]
        calc |∫ s in t k..t (k + 1), (|⟪γ (t k), u⟫_ℝ| - |⟪γ s, u⟫_ℝ|)|
            ≤ ∫ s in t k..t (k + 1), ‖|⟪γ (t k), u⟫_ℝ| - |⟪γ s, u⟫_ℝ|‖ :=
              Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm htk_le
          _ ≤ ∫ _ in t k..t (k + 1), η := by
              have hsub : Set.Icc (t k) (t (k + 1)) ⊆ Set.Icc a b :=
                Set.Icc_subset_Icc (ht_mem k hk.le).1 (ht_mem (k + 1) hk).2
              have hcont_diff :
                  ContinuousOn (fun s ↦ ‖|⟪γ (t k), u⟫_ℝ| - |⟪γ s, u⟫_ℝ|‖)
                    (Set.Icc (t k) (t (k + 1))) :=
                (continuousOn_const.sub
                  ((hγ_cont.mono hsub).inner continuousOn_const).abs).norm
              refine intervalIntegral.integral_mono_on htk_le
                (hcont_diff.intervalIntegrable_of_Icc htk_le) intervalIntegrable_const ?_
              intro s hs
              have hdist_s : dist s (t k) < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
                calc s - t k ≤ t (k + 1) - t k := sub_le_sub_right hs.2 _
                  _ = h := hdiff_t
                  _ < δ := hh_lt_δ
              have hγ_diff : dist (γ s) (γ (t k)) < η :=
                hδ s (hsub hs) (t k) (ht_mem k hk.le) hdist_s
              rw [Real.norm_eq_abs]
              calc |(|⟪γ (t k), u⟫_ℝ| - |⟪γ s, u⟫_ℝ|)|
                  ≤ |⟪γ (t k), u⟫_ℝ - ⟪γ s, u⟫_ℝ| := abs_abs_sub_abs_le _ _
                _ = |⟪γ (t k) - γ s, u⟫_ℝ| := by rw [inner_sub_left]
                _ ≤ ‖γ (t k) - γ s‖ * ‖u‖ := abs_real_inner_le_norm _ _
                _ ≤ η * 1 := mul_le_mul ((dist_comm (γ s) (γ (t k)) ▸ hγ_diff).le) hu
                    (norm_nonneg _) hη_pos.le
                _ = η := mul_one _
          _ = h * η := by rw [intervalIntegral.integral_const, hdiff_t, smul_eq_mul]
      calc |∑ k ∈ Finset.range N, (h * |⟪γ (t k), u⟫_ℝ| - ∫ s in t k..t (k + 1), |⟪γ s, u⟫_ℝ|)|
          ≤ ∑ k ∈ Finset.range N,
              |(h * |⟪γ (t k), u⟫_ℝ| - ∫ s in t k..t (k + 1), |⟪γ s, u⟫_ℝ|)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range N, h * η := Finset.sum_le_sum hstep
        _ = (N : ℝ) * (h * η) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (b - a) * η := by
            rw [← mul_assoc, show (N : ℝ) * h = b - a by
              dsimp only [h]; exact mul_div_cancel₀ _ hN_pos.ne']
        _ = ε / 2 := by simp only [η]; field_simp [hba.ne']
    exact hdist_le.trans_lt (half_lt_self hε)

/-- Trapezoidal zonotope approximations converge in the Hausdorff metric to `curveZonoid γ hγ` for
any continuous curve `γ` on `[a, b]` (`a ≤ b`). -/
theorem tendsto_symmZonotope_trapezoidal_curveZonoid {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : IntegrableOn γ (Set.Icc a b) volume)
    (hγ_cont : ContinuousOn γ (Set.Icc a b)) :
    Tendsto
      (fun N : ℕ ↦
        symmZonotope Finset.univ
          (fun k : Fin (N + 1) ↦
            let h := (b - a) / (N : ℝ)
            if k.1 = 0 then (h / 2) • γ a
            else if k.1 = N then (h / 2) • γ b
            else h • γ (a + (k : ℝ) * h)))
      atTop (𝓝 (curveZonoid γ hγ)) := by
  let R : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun N ↦
    symmZonotope Finset.univ
      (fun k : Fin N ↦ ((b - a) / (N : ℝ)) • γ (a + (k : ℝ) * ((b - a) / (N : ℝ))))
  let T : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun N ↦
    symmZonotope Finset.univ
      (fun k : Fin (N + 1) ↦
        let h := (b - a) / (N : ℝ)
        if k.1 = 0 then (h / 2) • γ a
        else if k.1 = N then (h / 2) • γ b
        else h • γ (a + (k : ℝ) * h))
  have hR := tendsto_symmZonotope_riemann_curveZonoid hab γ hγ hγ_cont
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hdiff_bound : ∀ N : ℕ, 1 ≤ N →
      dist (T N) (R N) ≤ ((b - a) / (2 * (N : ℝ))) * (‖γ b‖ + ‖γ a‖) := by
    intro N hN
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
    set h : ℝ := (b - a) / ((M + 1 : ℕ) : ℝ)
    have hh_nn : 0 ≤ h := div_nonneg hba_nn (Nat.cast_nonneg _)
    have hh2_nn : 0 ≤ h / 2 := div_nonneg hh_nn zero_le_two
    refine dist_le_of_forall_innerSupportFun_sub_le fun u hu ↦ ?_
    rw [innerSupportFun_symmZonotope, innerSupportFun_symmZonotope]
    let fT : Fin (M + 2) → ℝ := fun k ↦
      |⟪if k.1 = 0 then (h / 2) • γ a else if k.1 = M + 1 then (h / 2) • γ b
        else h • γ (a + (k : ℝ) * h), u⟫_ℝ|
    let fR : Fin (M + 1) → ℝ := fun k ↦ |⟪h • γ (a + (k : ℝ) * h), u⟫_ℝ|
    have hT_split : ∑ k : Fin (M + 2), fT k =
        (h / 2) * |⟪γ a, u⟫_ℝ| +
          (∑ j : Fin M, h * |⟪γ (a + ((j : ℝ) + 1) * h), u⟫_ℝ|) +
          (h / 2) * |⟪γ b, u⟫_ℝ| := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : fT 0 = (h / 2) * |⟪γ a, u⟫_ℝ| := by
        simp [fT, real_inner_smul_left, abs_mul, abs_of_nonneg hh2_nn]
      have hlast : fT (Fin.last M).succ = (h / 2) * |⟪γ b, u⟫_ℝ| := by
        simp [fT, real_inner_smul_left, abs_mul, abs_of_nonneg hh2_nn]
      have hmid : ∑ j : Fin M, fT j.castSucc.succ =
          ∑ j : Fin M, h * |⟪γ (a + ((j : ℝ) + 1) * h), u⟫_ℝ| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (j.castSucc.succ : Fin (M + 2)).1 ≠ 0 := by simp
        have h2 : (j.castSucc.succ : Fin (M + 2)).1 ≠ M + 1 := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega
        simp only [fT, h1, ↓reduceIte, h2, real_inner_smul_left, abs_mul, abs_of_nonneg hh_nn]
        push_cast [Fin.val_succ, Fin.val_castSucc]
        ring_nf
      rw [h0, hlast, hmid]
      ring
    have hR_split : ∑ k : Fin (M + 1), fR k =
        h * |⟪γ a, u⟫_ℝ| + ∑ j : Fin M, h * |⟪γ (a + ((j : ℝ) + 1) * h), u⟫_ℝ| := by
      rw [Fin.sum_univ_succ]
      have h0 : fR 0 = h * |⟪γ a, u⟫_ℝ| := by
        simp [fR, real_inner_smul_left, abs_mul, abs_of_nonneg hh_nn]
      have hmid : ∑ j : Fin M, fR j.succ =
          ∑ j : Fin M, h * |⟪γ (a + ((j : ℝ) + 1) * h), u⟫_ℝ| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [fR, real_inner_smul_left, abs_mul, abs_of_nonneg hh_nn]
        push_cast [Fin.val_succ]
        ring_nf
      rw [h0, hmid]
    change |∑ k : Fin (M + 2), fT k - ∑ k : Fin (M + 1), fR k| ≤ _
    rw [hT_split, hR_split]
    have hdiff_eq :
        ((h / 2) * |⟪γ a, u⟫_ℝ| + (∑ j : Fin M, h * |⟪γ (a + ((j : ℝ) + 1) * h), u⟫_ℝ|) +
          (h / 2) * |⟪γ b, u⟫_ℝ|) -
          (h * |⟪γ a, u⟫_ℝ| + ∑ j : Fin M, h * |⟪γ (a + ((j : ℝ) + 1) * h), u⟫_ℝ|) =
          (h / 2) * (|⟪γ b, u⟫_ℝ| - |⟪γ a, u⟫_ℝ|) := by
      ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg hh2_nn]
    have h2 : |(|⟪γ b, u⟫_ℝ| - |⟪γ a, u⟫_ℝ|)| ≤ ‖γ b‖ + ‖γ a‖ := by
      calc |(|⟪γ b, u⟫_ℝ| - |⟪γ a, u⟫_ℝ|)|
          = |(|⟪γ b, u⟫_ℝ|) + (-|⟪γ a, u⟫_ℝ|)| := by ring_nf
        _ ≤ |(|⟪γ b, u⟫_ℝ|)| + |(-|⟪γ a, u⟫_ℝ|)| := abs_add_le _ _
        _ = |⟪γ b, u⟫_ℝ| + |⟪γ a, u⟫_ℝ| := by rw [abs_neg, abs_abs, abs_abs]
        _ ≤ ‖γ b‖ * ‖u‖ + ‖γ a‖ * ‖u‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ ‖γ b‖ * 1 + ‖γ a‖ * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
        _ = ‖γ b‖ + ‖γ a‖ := by ring
    calc (h / 2) * |(|⟪γ b, u⟫_ℝ| - |⟪γ a, u⟫_ℝ|)|
        ≤ (h / 2) * (‖γ b‖ + ‖γ a‖) := mul_le_mul_of_nonneg_left h2 hh2_nn
      _ = ((b - a) / (2 * ((M + 1 : ℕ) : ℝ))) * (‖γ b‖ + ‖γ a‖) := by
          simp only [h]; ring
  have hzero : Tendsto (fun N : ℕ ↦ ((b - a) / (2 * (N : ℝ))) * (‖γ b‖ + ‖γ a‖))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun N : ℕ ↦ ((b - a) / 2 * (‖γ b‖ + ‖γ a‖)) * (N : ℝ)⁻¹) atTop
        (𝓝 (((b - a) / 2 * (‖γ b‖ + ‖γ a‖)) * 0)) := hinv.const_mul _
    rw [mul_zero] at hlim
    refine hlim.congr fun N ↦ ?_
    ring
  rw [Metric.tendsto_atTop] at hR ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hR (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hzero (ε / 2) (half_pos hε)
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hN)
  have hN_ge1 : 1 ≤ N := (le_max_right _ 1).trans hN
  have hb1 : ((b - a) / (2 * (N : ℝ))) * (‖γ b‖ + ‖γ a‖) < ε / 2 := by
    have := hN₂ N hN2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg hba_nn (by positivity))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))] at this
    exact this
  calc dist (T N) (curveZonoid γ hγ)
      ≤ dist (T N) (R N) + dist (R N) (curveZonoid γ hγ) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((hdiff_bound N hN_ge1).trans_lt hb1) (hN₁ N hN1)
    _ = ε := add_halves ε

end HausdorffApproximation

/-! ### Section 5: Cube and ordered-simplex integral volume formulas -/

section CurveZonoidVolume

private lemma continuousOn_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Finset ι} {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_abs_det_curve {n : ℕ} {S : Set ℝ}
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ_cont : ContinuousOn γ S) :
    ContinuousOn (fun t : Fin n → ℝ ↦ |(Matrix.of fun i j ↦ γ (t j) i).det|)
      (Set.pi Set.univ fun _ : Fin n ↦ S) := by
  have hdet_eq : (fun t : Fin n → ℝ ↦ (Matrix.of fun i j ↦ γ (t j) i).det) =
      fun t ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) • ∏ i : Fin n, γ (t i) (σ i) := by
    funext t
    rw [Matrix.det_apply']
    rfl
  refine ContinuousOn.abs ?_
  rw [hdet_eq]
  refine continuousOn_sum fun σ _ ↦ ?_
  refine ContinuousOn.const_smul ?_ (Equiv.Perm.sign σ : ℝ)
  refine continuousOn_finsetProd (X := Fin n → ℝ) (M := ℝ) (Finset.univ : Finset (Fin n))
    fun i _ ↦ ?_
  have hi_cont : ContinuousOn (fun t : Fin n → ℝ ↦ γ (t i))
      (Set.pi Set.univ fun _ : Fin n ↦ S) :=
    hγ_cont.comp (continuous_apply i).continuousOn fun t ht ↦ ht i (Set.mem_univ i)
  have hlp : ContinuousOn (fun t : Fin n → ℝ ↦ WithLp.ofLp (γ (t i)))
      (Set.pi Set.univ fun _ : Fin n ↦ S) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).continuousOn.comp hi_cont (Set.mapsTo_univ _ _)
  exact (continuous_apply (σ i)).continuousOn.comp hlp (Set.mapsTo_univ _ _)

private lemma measurableSet_strictMono_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {t : Fin n → ℝ | StrictMono (t ∘ σ)} := by
  have hsm : {t : Fin n → ℝ | StrictMono (t ∘ σ)} =
      ⋂ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        {t : Fin n → ℝ | t (σ p.1) < t (σ p.2)} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.forall]
    exact ⟨fun h i j hij ↦ h hij, fun h i j hij ↦ h i j hij⟩
  rw [hsm]
  refine Finset.measurableSet_biInter _ fun p _ ↦ ?_
  exact (isOpen_lt (continuous_apply (σ p.1)) (continuous_apply (σ p.2))).measurableSet

private lemma pi_ae_eq_pi_Icc {n : ℕ} {a b : ℝ} {s : Set ℝ}
    (hs_sub : s ⊆ Set.Icc a b) (hs_meas : MeasurableSet s)
    (hs_vol : (volume : Measure ℝ) s = ENNReal.ofReal (b - a)) :
    (Set.pi Set.univ fun _ : Fin n ↦ s) =ᵐ[volume]
      Set.pi Set.univ fun _ : Fin n ↦ Set.Icc a b := by
  let Qs : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ s
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc a b
  have hsub : Qs ⊆ Q := Set.pi_mono fun _ _ ↦ hs_sub
  have hQs_meas : MeasurableSet Qs := MeasurableSet.univ_pi fun _ ↦ hs_meas
  have hvol_eq : (volume : Measure (Fin n → ℝ)) Qs = (volume : Measure (Fin n → ℝ)) Q := by
    rw [volume_pi_pi, volume_pi_pi]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [hs_vol, Real.volume_Icc]
  have hQs_fin : (volume : Measure (Fin n → ℝ)) Qs ≠ ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_ne_top (fun _ _ ↦ by rw [hs_vol]; exact ENNReal.ofReal_ne_top)
  have hdiff0 : (volume : Measure (Fin n → ℝ)) (Q \ Qs) = 0 := by
    rw [measure_sdiff hsub hQs_meas.nullMeasurableSet hQs_fin, hvol_eq, tsub_self]
  rw [ae_eq_set, Set.sdiff_eq_empty.mpr hsub, measure_empty, hdiff0, and_self]

/-- Cube integral formula for the volume of a curve zonoid `curveZonoid γ hγ` ($n \ge 1$,
$a \le b$):
$$\mathrm{vol}_n(Z(\gamma)) = \frac{2^n}{n!} \int_{[a,b]^n}
  |\det(\gamma(t_0), \dots, \gamma(t_{n-1}))|\,\mathrm{d}t.$$ -/
theorem volume_real_curveZonoid_eq_cube_integral {n : ℕ} {a b : ℝ} (hn : 1 ≤ n) (hab : a ≤ b)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : IntegrableOn γ (Set.Icc a b) volume)
    (hγ_cont : ContinuousOn γ (Set.Icc a b)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (curveZonoid γ hγ : Set (EuclideanSpace ℝ (Fin n))) =
      ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
        ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a b),
          |(Matrix.of fun i j ↦ γ (t j) i).det| := by
  let R : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun N ↦
    symmZonotope Finset.univ
      (fun k : Fin N ↦ ((b - a) / (N : ℝ)) • γ (a + (k : ℝ) * ((b - a) / (N : ℝ))))
  have hR_lim : Tendsto (fun N : ℕ ↦
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (R N : Set _))
      atTop (𝓝 ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (curveZonoid γ hγ : Set _))) :=
    (continuous_volume_real.continuousAt.tendsto).comp
      (tendsto_symmZonotope_riemann_curveZonoid hab γ hγ hγ_cont)
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc a b
  let f : (Fin n → ℝ) → ℝ := fun t ↦ |(Matrix.of fun i j ↦ γ (t j) i).det|
  have hf_cont : ContinuousOn f Q := continuousOn_abs_det_curve γ hγ_cont
  have hriem_eq : ∀ N : ℕ, 1 ≤ N →
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (R N : Set _) =
        ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
          ((((b - a) / (N : ℝ)) ^ n) *
            ∑ k : Fin n → Fin N, f (fun j ↦ a + (k j : ℝ) * ((b - a) / (N : ℝ)))) := by
    intro N _
    set h : ℝ := (b - a) / (N : ℝ)
    have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
    rw [volume_real_symmZonotope_eq_sum_abs_det hn]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmat : (Matrix.of fun i j ↦ (h • γ (a + (k j : ℝ) * h)) i) =
        h • Matrix.of fun i j ↦ γ (a + (k j : ℝ) * h) i := by
      ext i j
      simp [PiLp.smul_apply, smul_eq_mul]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_nonneg (pow_nonneg hh_nn n)]
  have hriem_tend : Tendsto
      (fun N : ℕ ↦ ((b - a) / (N : ℝ)) ^ n *
        ∑ k : Fin n → Fin N, f (fun j ↦ a + (k j : ℝ) * ((b - a) / (N : ℝ))))
      atTop (𝓝 (∫ t in Q, f t)) := by
    rcases hab.eq_or_lt with rfl | hlt
    · have hQ_vol : (volume : Measure (Fin n → ℝ)) Q = 0 := by
        rw [volume_pi_pi]
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) ?_
        rw [Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
      have hint0 : ∫ t in Q, f t = 0 := by
        rw [Measure.restrict_eq_zero.mpr hQ_vol, integral_zero_measure]
      rw [hint0]
      refine tendsto_const_nhds.congr fun N ↦ ?_
      simp [sub_self, zero_pow (by omega : n ≠ 0)]
    · have hba : 0 < b - a := sub_pos.mpr hlt
      have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hQ_unif : UniformContinuousOn f Q := hQ_comp.uniformContinuousOn_of_continuous hf_cont
      have hf_int : IntegrableOn f Q volume := hf_cont.integrableOn_compact hQ_comp
      let Qco : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ico a b
      have hQco_sub : Qco ⊆ Q := Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self
      have hQco_ae : Qco =ᵐ[volume] Q :=
        pi_ae_eq_pi_Icc Set.Ico_subset_Icc_self measurableSet_Ico Real.volume_Ico
      rw [Metric.tendsto_atTop]
      intro ε hε
      set η : ℝ := ε / (2 * (b - a) ^ n)
      have hη_pos : 0 < η := div_pos hε (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hQ_unif η hη_pos
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
      refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
      have hN_ge1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
      set h : ℝ := (b - a) / (N : ℝ)
      have hh_pos : 0 < h := div_pos hba hN_pos
      have hh_lt_δ : h < δ := by
        have hN_gt : (b - a) / δ < (N : ℝ) :=
          hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
        have hmul : b - a < δ * (N : ℝ) := by rw [div_lt_iff₀ hδ_pos] at hN_gt; linarith
        exact (div_lt_iff₀ hN_pos).mpr hmul
      have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN_pos.ne'
      let C : (Fin n → Fin N) → Set (Fin n → ℝ) := fun k ↦
        Set.pi Set.univ fun j ↦ Set.Ico (a + (k j : ℝ) * h) (a + ((k j : ℝ) + 1) * h)
      let x : (Fin n → Fin N) → (Fin n → ℝ) := fun k j ↦ a + (k j : ℝ) * h
      have hx_mem : ∀ k : Fin n → Fin N, x k ∈ Q := fun k j _ ↦ by
        refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le), ?_⟩
        calc a + (k j : ℝ) * h ≤ a + (N : ℝ) * h :=
              add_le_add_right
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (k j).2.le) hh_pos.le) a
          _ = b := by rw [hNh, add_sub_cancel]
      have hC_meas : ∀ k ∈ (Finset.univ : Finset (Fin n → Fin N)), MeasurableSet (C k) :=
        fun _ _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
      have hC_disj : Set.Pairwise (Finset.univ : Finset (Fin n → Fin N))
          (fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂)) := by
        intro k₁ _ k₂ _ hne
        rw [Set.disjoint_left]
        intro t ht₁ ht₂
        obtain ⟨j, hj⟩ : ∃ j : Fin n, k₁ j ≠ k₂ j := by
          by_contra hcon; push Not at hcon; exact hne (funext hcon)
        have ht₁j := ht₁ j (Set.mem_univ j)
        have ht₂j := ht₂ j (Set.mem_univ j)
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt' | hgt'
        · have hle : ((k₁ j : ℝ) + 1) ≤ (k₂ j : ℝ) := by exact_mod_cast hlt'
          linarith [ht₁j.2, ht₂j.1, mul_le_mul_of_nonneg_right hle hh_pos.le]
        · have hle : ((k₂ j : ℝ) + 1) ≤ (k₁ j : ℝ) := by exact_mod_cast hgt'
          linarith [ht₂j.2, ht₁j.1, mul_le_mul_of_nonneg_right hle hh_pos.le]
      have hC_union : (⋃ k ∈ (Finset.univ : Finset (Fin n → Fin N)), C k) = Qco := by
        ext t
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_pi,
          Set.mem_Ico, C, Qco]
        constructor
        · rintro ⟨k, hk⟩ j hj
          have hk' := hk j hj
          refine ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)).trans hk'.1,
            hk'.2.trans_le ?_⟩
          calc a + ((k j : ℝ) + 1) * h ≤ a + (N : ℝ) * h :=
                add_le_add_right (mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (k j).2) hh_pos.le) a
            _ = b := by rw [hNh, add_sub_cancel]
        · intro ht
          have hex : ∀ j : Fin n, ∃ m : Fin N,
              a + (m : ℝ) * h ≤ t j ∧ t j < a + ((m : ℝ) + 1) * h := fun j ↦ by
            have htj := ht j (Set.mem_univ j)
            have hnonneg : 0 ≤ (t j - a) / h := div_nonneg (sub_nonneg.mpr htj.1) hh_pos.le
            have hlt_N : (t j - a) / h < (N : ℝ) := by
              rw [div_lt_iff₀ hh_pos]
              linarith [htj.2, hNh]
            let m : ℕ := Nat.floor ((t j - a) / h)
            have hm_lt : m < N := by
              exact_mod_cast (Nat.floor_le hnonneg).trans_lt hlt_N
            refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
            · have hm1 : (m : ℝ) ≤ (t j - a) / h := Nat.floor_le hnonneg
              rw [le_div_iff₀ hh_pos] at hm1
              linarith
            · have hm2 : (t j - a) / h < (m : ℝ) + 1 := Nat.lt_floor_add_one _
              rw [div_lt_iff₀ hh_pos] at hm2
              linarith
          choose k hk using hex
          exact ⟨k, fun j _ ↦ hk j⟩
      have hC_int : ∀ k ∈ (Finset.univ : Finset (Fin n → Fin N)), IntegrableOn f (C k) volume :=
        fun k _ ↦ hf_int.mono_set
          (fun t ht ↦ hQco_sub (hC_union ▸ Set.mem_biUnion (Finset.mem_univ k) ht))
      have hC_vol_enn : ∀ k : Fin n → Fin N,
          (volume : Measure (Fin n → ℝ)) (C k) = ENNReal.ofReal (h ^ n) := fun k ↦ by
        rw [volume_pi_pi]
        simp only [Real.volume_Ico,
          show ∀ j : Fin n, a + ((k j : ℝ) + 1) * h - (a + (k j : ℝ) * h) = h by intro j; ring,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hh_pos.le]
      have hC_vol : ∀ k : Fin n → Fin N, (volume : Measure (Fin n → ℝ)).real (C k) = h ^ n :=
        fun k ↦ by rw [Measure.real, hC_vol_enn k, ENNReal.toReal_ofReal (pow_nonneg hh_pos.le n)]
      have hint_eq : ∫ t in Q, f t = ∑ k : Fin n → Fin N, ∫ t in C k, f t := by
        rw [← Measure.restrict_congr_set hQco_ae, ← hC_union,
          integral_biUnion_finset Finset.univ hC_meas hC_disj hC_int]
      have hdiff_bound : |h ^ n * ∑ k : Fin n → Fin N, f (x k) - ∫ t in Q, f t| ≤ ε / 2 := by
        rw [hint_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hterm : ∀ k : Fin n → Fin N,
            |h ^ n * f (x k) - ∫ t in C k, f t| ≤ h ^ n * η := fun k ↦ by
          have hconst : h ^ n * f (x k) = ∫ _ in C k, f (x k) := by
            rw [setIntegral_const, hC_vol k, smul_eq_mul]
          have hC_sub : C k ⊆ Q :=
            fun t ht ↦ hQco_sub (hC_union ▸ Set.mem_biUnion (Finset.mem_univ k) ht)
          have hc_int : IntegrableOn (fun _ : Fin n → ℝ ↦ f (x k)) (C k) volume :=
            integrableOn_const (hs := by rw [hC_vol_enn k]; exact ENNReal.ofReal_ne_top)
          rw [hconst, ← integral_sub hc_int (hC_int k (Finset.mem_univ k)), ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hbound_int : ∫ t in C k, ‖f (x k) - f t‖ ≤ ∫ _ in C k, η := by
            refine setIntegral_mono_on (hc_int.sub (hC_int k (Finset.mem_univ k))).norm
              (integrableOn_const (hs := by rw [hC_vol_enn k]; exact ENNReal.ofReal_ne_top))
              (hC_meas k (Finset.mem_univ k)) fun t ht ↦ ?_
            have hdist_tx : dist t (x k) < δ := by
              rw [dist_pi_lt_iff hδ_pos]
              intro j
              have htj := ht j (Set.mem_univ j)
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htj.1)]
              calc t j - x k j < a + ((k j : ℝ) + 1) * h - (a + (k j : ℝ) * h) :=
                    sub_lt_sub_right htj.2 _
                _ = h := by ring
                _ < δ := hh_lt_δ
            have hf_diff : dist (f t) (f (x k)) < η := hδ t (hC_sub ht) (x k) (hx_mem k) hdist_tx
            rw [Real.norm_eq_abs]
            exact (dist_comm (f t) (f (x k)) ▸ hf_diff).le
          calc ∫ t in C k, ‖f (x k) - f t‖ ≤ ∫ _ in C k, η := hbound_int
            _ = h ^ n * η := by rw [setIntegral_const, hC_vol k, smul_eq_mul]
        calc |∑ k : Fin n → Fin N, (h ^ n * f (x k) - ∫ t in C k, f t)|
            ≤ ∑ k : Fin n → Fin N, |h ^ n * f (x k) - ∫ t in C k, f t| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n → Fin N, h ^ n * η := Finset.sum_le_sum fun k _ ↦ hterm k
          _ = ((N : ℝ) ^ n) * (h ^ n * η) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
              simp_rw [Fintype.card_fin]
              rw [nsmul_eq_mul, Nat.cast_pow]
          _ = ((N : ℝ) * h) ^ n * η := by rw [← mul_assoc, ← mul_pow]
          _ = (b - a) ^ n * η := by rw [hNh]
          _ = ε / 2 := by simp only [η]; field_simp [(pow_pos hba n).ne']
      rw [Real.dist_eq]
      exact hdiff_bound.trans_lt (half_lt_self hε)
  have hR_lim2 : Tendsto
      (fun N : ℕ ↦ (volume : Measure (EuclideanSpace ℝ (Fin n))).real (R N : Set _))
      atTop (𝓝 (((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * ∫ t in Q, f t)) := by
    refine (hriem_tend.const_mul ((2 : ℝ) ^ n / (Nat.factorial n : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hriem_eq N hN).symm
  exact tendsto_nhds_unique hR_lim hR_lim2

/-- Ordered-simplex integral formula for the volume of a curve zonoid `curveZonoid γ hγ`
($n \ge 1$, $a \le b$):
$$\mathrm{vol}_n(Z(\gamma)) = 2^n \int_{a < t_0 < \dots < t_{n-1} < b}
  |\det(\gamma(t_0), \dots, \gamma(t_{n-1}))|\,\mathrm{d}t.$$ -/
theorem volume_real_curveZonoid_eq_simplex_integral {n : ℕ} {a b : ℝ} (hn : 1 ≤ n) (hab : a ≤ b)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : IntegrableOn γ (Set.Icc a b) volume)
    (hγ_cont : ContinuousOn γ (Set.Icc a b)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (curveZonoid γ hγ : Set (EuclideanSpace ℝ (Fin n))) =
      (2 : ℝ) ^ n *
        ∫ t in {t : Fin n → ℝ | (∀ i, t i ∈ Set.Ioo a b) ∧ StrictMono t},
          |(Matrix.of fun i j ↦ γ (t j) i).det| := by
  rw [volume_real_curveZonoid_eq_cube_integral hn hab γ hγ hγ_cont]
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc a b
  let Qoo : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo a b
  let Sopen : Set (Fin n → ℝ) := {t : Fin n → ℝ | (∀ i, t i ∈ Set.Ioo a b) ∧ StrictMono t}
  let f : (Fin n → ℝ) → ℝ := fun t ↦ |(Matrix.of fun i j ↦ γ (t j) i).det|
  have hf_int_Q : IntegrableOn f Q volume :=
    (continuousOn_abs_det_curve γ hγ_cont).integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hf_int_Qoo : IntegrableOn f Qoo volume :=
    hf_int_Q.mono_set (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self)
  have hQoo_meas : MeasurableSet Qoo := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  let S : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ ↦
    Qoo ∩ {t : Fin n → ℝ | StrictMono (t ∘ σ)}
  have hS_meas : ∀ σ : Equiv.Perm (Fin n), MeasurableSet (S σ) := fun σ ↦
    hQoo_meas.inter (measurableSet_strictMono_comp σ)
  have hS_disj : Set.Pairwise (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun σ₁ σ₂ ↦ Disjoint (S σ₁) (S σ₂)) := by
    intro σ₁ _ σ₂ _ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    have ht_inj : Function.Injective t := fun i j hij ↦ by
      have h1 : (t ∘ σ₁) (σ₁.symm i) = (t ∘ σ₁) (σ₁.symm j) := by simp [hij]
      exact σ₁.symm.injective (ht₁.2.injective h1) |> fun heq ↦ by simpa using heq
    let A : Finset ℝ := Finset.univ.image t
    have hA_card : A.card = n := by
      rw [Finset.card_image_of_injective _ ht_inj, Finset.card_fin]
    have h1 := Finset.orderEmbOfFin_unique hA_card
      (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ (σ₁ k))) ht₁.2
    have h2 := Finset.orderEmbOfFin_unique hA_card
      (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ (σ₂ k))) ht₂.2
    have hcomp : t ∘ σ₁ = t ∘ σ₂ := h1.trans h2.symm
    exact hne (Equiv.ext fun k ↦ ht_inj (congrFun hcomp k))
  let U : Set (Fin n → ℝ) := ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), S σ
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun σ _ ↦ hS_meas σ
  have hind_eq : Qoo.indicator f = U.indicator f := by
    funext t
    by_cases htU : t ∈ U
    · have htQoo : t ∈ Qoo := by
        rcases Set.mem_iUnion₂.mp htU with ⟨σ, _, hσ⟩
        exact hσ.1
      rw [Set.indicator_of_mem htQoo, Set.indicator_of_mem htU]
    · by_cases htQoo : t ∈ Qoo
      · rw [Set.indicator_of_mem htQoo, Set.indicator_of_notMem htU]
        have hnotinj : ¬ Function.Injective t := fun ht_inj ↦ by
          obtain ⟨σ, hmono⟩ := exists_perm_strictMono_of_injective ht_inj
          exact htU (Set.mem_biUnion (Finset.mem_univ σ) ⟨htQoo, hmono⟩)
        obtain ⟨k₁, k₂, htk, hkne⟩ := Function.not_injective_iff.mp hnotinj
        dsimp only [f]
        rw [Matrix.det_zero_of_column_eq hkne (fun i ↦ by simp [htk]), abs_zero]
      · rw [Set.indicator_of_notMem htQoo, Set.indicator_of_notMem htU]
  have hQoo_ae : Qoo =ᵐ[volume] Q :=
    pi_ae_eq_pi_Icc Set.Ioo_subset_Icc_self measurableSet_Ioo Real.volume_Ioo
  have hQ_eq_U : ∫ t in Q, f t = ∫ t in U, f t := by
    rw [← Measure.restrict_congr_set hQoo_ae,
      ← integral_indicator hQoo_meas, ← integral_indicator hU_meas, hind_eq]
  have hS_int : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), IntegrableOn f (S σ) volume :=
    fun σ _ ↦ hf_int_Qoo.mono_set fun _ h ↦ h.1
  have hperm_int : ∀ σ : Equiv.Perm (Fin n), ∫ t in S σ, f t = ∫ t in Sopen, f t := fun σ ↦ by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
    have he_mp : MeasurePreserving e.symm volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm
    have he_symm_apply : ∀ t : Fin n → ℝ, e.symm t = t ∘ σ := fun t ↦ rfl
    have hpre : e.symm ⁻¹' Sopen = S σ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Sopen, S, Qoo,
        Set.mem_pi, Set.mem_univ, forall_true_left, he_symm_apply]
      refine and_congr ?_ Iff.rfl
      exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
    have hf_perm : ∀ t : Fin n → ℝ, f (e.symm t) = f t := fun t ↦ by
      dsimp only [f]
      have hsub : (Matrix.of fun i j ↦ γ (e.symm t j) i) =
          (Matrix.of fun i j ↦ γ (t j) i).submatrix id σ := by
        ext i j; rfl
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by exact_mod_cast Equiv.Perm.sign_abs σ
      rw [hsub, Matrix.det_permute', abs_mul, hsign, one_mul]
    rw [← hpre, ← he_mp.setIntegral_preimage_emb e.symm.measurableEmbedding f Sopen]
    refine setIntegral_congr_fun ((hS_meas σ).congr hpre.symm) fun t _ ↦ (hf_perm t).symm
  have hU_eq : ∫ t in U, f t = (Nat.factorial n : ℝ) * ∫ t in Sopen, f t := by
    rw [integral_biUnion_finset Finset.univ (fun σ _ ↦ hS_meas σ) hS_disj hS_int]
    simp_rw [hperm_int]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hQ_eq_U, hU_eq]
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  dsimp only [Sopen, f]
  field_simp [hfac_ne]

/-- Truncations `curveZonoid γ (hγ.mono_set Set.Icc_subset_Ici_self)` on `[0, T]` converge in
the Hausdorff metric as $T \to \infty$ to `randomZonoid γ hγ.integrable` on `[0, ∞)`. -/
theorem tendsto_curveZonoid_randomZonoid_Ici {n : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : IntegrableOn γ (Set.Ici 0) volume) :
    Tendsto
      (fun T : ℝ ↦ curveZonoid (b := T) γ (hγ.mono_set Set.Icc_subset_Ici_self))
      atTop (𝓝 (randomZonoid γ hγ.integrable)) := by
  let Z : ConvexBody (EuclideanSpace ℝ (Fin n)) := randomZonoid γ hγ.integrable
  let ZT : ℝ → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun T ↦
    curveZonoid (b := T) γ (hγ.mono_set Set.Icc_subset_Ici_self)
  have htail_bound : ∀ T : ℝ, 0 ≤ T →
      dist (ZT T) Z ≤ ∫ t in Set.Ioi T, ‖γ t‖ := by
    intro T hT
    refine dist_le_of_forall_innerSupportFun_sub_le fun u hu ↦ ?_
    have hZ_u : Z.innerSupportFun u = ∫ t in Set.Ici (0 : ℝ), |⟪γ t, u⟫_ℝ| :=
      innerSupportFun_randomZonoid γ hγ.integrable u
    have hZT_u : (ZT T).innerSupportFun u = ∫ t in Set.Icc (0 : ℝ) T, |⟪γ t, u⟫_ℝ| := by
      dsimp only [ZT]
      rw [curveZonoid_def, innerSupportFun_randomZonoid]
    have hint_u : IntegrableOn (fun t ↦ |⟪γ t, u⟫_ℝ|) (Set.Ici (0 : ℝ)) volume := by
      refine Integrable.mono' hγ.norm
        ((continuous_id.inner continuous_const).abs.comp_aestronglyMeasurable hγ.1)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      calc |⟪γ t, u⟫_ℝ| ≤ ‖γ t‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖γ t‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ = ‖γ t‖ := mul_one _
    have hsplit : Set.Icc (0 : ℝ) T ∪ Set.Ioi T = Set.Ici (0 : ℝ) := Set.Icc_union_Ioi_eq_Ici hT
    have hdisj : Disjoint (Set.Icc (0 : ℝ) T) (Set.Ioi T) := Set.disjoint_left.mpr fun t h1 h2 ↦
      not_lt_of_ge h1.2 h2
    have hint_cc : IntegrableOn (fun t ↦ |⟪γ t, u⟫_ℝ|) (Set.Icc (0 : ℝ) T) volume :=
      hint_u.mono_set Set.Icc_subset_Ici_self
    have hint_oi : IntegrableOn (fun t ↦ |⟪γ t, u⟫_ℝ|) (Set.Ioi T) volume :=
      hint_u.mono_set (fun _ ht ↦ hT.trans ht.le)
    have hadd : ∫ t in Set.Ici (0 : ℝ), |⟪γ t, u⟫_ℝ| =
        (∫ t in Set.Icc (0 : ℝ) T, |⟪γ t, u⟫_ℝ|) + ∫ t in Set.Ioi T, |⟪γ t, u⟫_ℝ| := by
      rw [← hsplit, setIntegral_union hdisj measurableSet_Ioi hint_cc hint_oi]
    rw [hZT_u, hZ_u, hadd, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hnorm_oi : IntegrableOn (fun t ↦ ‖γ t‖) (Set.Ioi T) volume :=
      IntegrableOn.mono_set hγ.norm (fun _ ht ↦ hT.trans ht.le)
    refine setIntegral_mono_on hint_oi hnorm_oi measurableSet_Ioi fun t _ ↦ ?_
    calc |⟪γ t, u⟫_ℝ| ≤ ‖γ t‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖γ t‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ = ‖γ t‖ := mul_one _
  have htail_zero : Tendsto (fun T : ℝ ↦ ∫ t in Set.Ioi T, ‖γ t‖) atTop (𝓝 0) := by
    have heq : (fun T : ℝ ↦ ∫ t in Set.Ioi T, ‖γ t‖) =ᶠ[atTop]
        fun T : ℝ ↦ ∫ t in Set.Ici (0 : ℝ), (Set.Ioi T).indicator (fun s ↦ ‖γ s‖) t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hinter : Set.Ici (0 : ℝ) ∩ Set.Ioi T = Set.Ioi T :=
        Set.inter_eq_self_of_subset_right (fun _ ht ↦ hT.trans ht.le)
      nth_rw 1 [← hinter]
      rw [setIntegral_indicator measurableSet_Ioi]
    have hdct : Tendsto
        (fun T : ℝ ↦ ∫ t in Set.Ici (0 : ℝ), (Set.Ioi T).indicator (fun s ↦ ‖γ s‖) t)
        atTop (𝓝 (∫ _ in Set.Ici (0 : ℝ), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖γ t‖) ?_ ?_ hγ.norm ?_
      · exact Filter.Eventually.of_forall fun T ↦ hγ.norm.1.indicator measurableSet_Ioi
      · refine Filter.Eventually.of_forall fun T ↦ Filter.Eventually.of_forall fun t ↦ ?_
        by_cases ht : t ∈ Set.Ioi T <;> simp [ht]
      · refine Filter.Eventually.of_forall fun t ↦ ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop t] with T hT
        rw [Set.indicator_of_notMem (not_lt.mpr hT)]
    rw [integral_zero] at hdct
    exact hdct.congr' heq.symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp htail_zero ε hε
  refine ⟨max T₁ 0, fun T hT ↦ ?_⟩
  have hT_nn : 0 ≤ T := (le_max_right T₁ 0).trans hT
  have hT_ge1 : T₁ ≤ T := (le_max_left T₁ 0).trans hT
  have hlt := hT₁ T hT_ge1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hlt
  exact (htail_bound T hT_nn).trans_lt hlt

/-- Infinite-horizon ordered-simplex integral formula for the volume of
`randomZonoid γ hγ.integrable` on `[0, ∞)` ($n \ge 1$):
$$\mathrm{vol}_n\bigl(\mathbb{E}_{[0, \infty)}[-\gamma, \gamma]\bigr) =
  2^n \int_{0 < t_0 < \dots < t_{n-1}}
    |\det(\gamma(t_0), \dots, \gamma(t_{n-1}))|\,\mathrm{d}t.$$ -/
theorem volume_real_randomZonoid_Ici_eq_simplex_integral {n : ℕ} (hn : 1 ≤ n)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : IntegrableOn γ (Set.Ici 0) volume)
    (hγ_cont : ContinuousOn γ (Set.Ici 0)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (randomZonoid γ hγ.integrable : Set (EuclideanSpace ℝ (Fin n))) =
      (2 : ℝ) ^ n *
        ∫ t in {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ StrictMono t},
          |(Matrix.of fun i j ↦ γ (t j) i).det| := by
  have hZT_lim : Tendsto
      (fun T : ℝ ↦ (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (curveZonoid (b := T) γ (hγ.mono_set Set.Icc_subset_Ici_self) : Set _))
      atTop (𝓝 ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (randomZonoid γ hγ.integrable : Set _))) :=
    (continuous_volume_real.continuousAt.tendsto).comp (tendsto_curveZonoid_randomZonoid_Ici γ hγ)
  let Qinf : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ici (0 : ℝ)
  let Sinf : Set (Fin n → ℝ) := {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ StrictMono t}
  let ST : ℝ → Set (Fin n → ℝ) := fun T ↦
    {t : Fin n → ℝ | (∀ i, t i ∈ Set.Ioo 0 T) ∧ StrictMono t}
  let f : (Fin n → ℝ) → ℝ := fun t ↦ |(Matrix.of fun i j ↦ γ (t j) i).det|
  have hSinf_sub : Sinf ⊆ Qinf := fun t ht i _ ↦ (ht.1 i).le
  have hsm_meas : MeasurableSet {t : Fin n → ℝ | StrictMono t} :=
    measurableSet_strictMono_comp (Equiv.refl (Fin n))
  have hSinf_meas : MeasurableSet Sinf := by
    have hpos : MeasurableSet {t : Fin n → ℝ | ∀ i : Fin n, 0 < t i} := by
      rw [show {t : Fin n → ℝ | ∀ i : Fin n, 0 < t i} =
          Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)) by ext t; simp]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    exact hpos.inter hsm_meas
  have hST_meas : ∀ T : ℝ, MeasurableSet (ST T) := fun T ↦ by
    have hoo : MeasurableSet {t : Fin n → ℝ | ∀ i : Fin n, t i ∈ Set.Ioo 0 T} := by
      rw [show {t : Fin n → ℝ | ∀ i : Fin n, t i ∈ Set.Ioo 0 T} =
          Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) T) by ext t; simp]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    exact hoo.inter hsm_meas
  have hprod_int :
      IntegrableOn (fun t : Fin n → ℝ ↦ (Nat.factorial n : ℝ) * ∏ i : Fin n, ‖γ (t i)‖)
        Qinf volume := by
    have h1 : Integrable (fun t : Fin n → ℝ ↦ ∏ i : Fin n, ‖γ (t i)‖)
        (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))) :=
      Integrable.fintype_prod (fun _ : Fin n ↦ hγ.norm)
    have h2 : (volume : Measure (Fin n → ℝ)).restrict Qinf =
        Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ)) := by
      rw [volume_pi, Measure.restrict_pi_pi]
    rw [IntegrableOn, h2]
    exact h1.const_mul (Nat.factorial n : ℝ)
  have hf_int_Sinf : IntegrableOn f Sinf volume := by
    have hf_cont_Qinf : ContinuousOn f Qinf := continuousOn_abs_det_curve γ hγ_cont
    have hf_meas : AEStronglyMeasurable f (volume.restrict Sinf) :=
      (hf_cont_Qinf.mono hSinf_sub).aestronglyMeasurable hSinf_meas
    refine Integrable.mono' (hprod_int.mono_set hSinf_sub) hf_meas
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    dsimp only [f]
    rw [Matrix.det_apply']
    calc |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) • ∏ i : Fin n, γ (t i) (σ i)|
        ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℝ) • ∏ i : Fin n, γ (t i) (σ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Equiv.Perm (Fin n), ∏ i : Fin n, ‖γ (t i)‖ := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by exact_mod_cast Equiv.Perm.sign_abs σ
          rw [smul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
            PiLp.norm_apply_le (γ (t i)) (σ i)
      _ = (Nat.factorial n : ℝ) * ∏ i : Fin n, ‖γ (t i)‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  have hf_lim : Tendsto (fun T : ℝ ↦ ∫ t in ST T, f t) atTop (𝓝 (∫ t in Sinf, f t)) := by
    have heq : (fun T : ℝ ↦ ∫ t in ST T, f t) =
        fun T : ℝ ↦ ∫ t in Sinf, (ST T).indicator f t := by
      funext T
      have hsub : ST T ⊆ Sinf := fun t ht ↦ ⟨fun i ↦ (ht.1 i).1, ht.2⟩
      have hinter : Sinf ∩ ST T = ST T := Set.inter_eq_self_of_subset_right hsub
      nth_rw 1 [← hinter]
      rw [setIntegral_indicator (hST_meas T)]
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hf_int_Sinf ?_
    · exact Filter.Eventually.of_forall fun T ↦ hf_int_Sinf.1.indicator (hST_meas T)
    · refine Filter.Eventually.of_forall fun T ↦ Filter.Eventually.of_forall fun t ↦ ?_
      by_cases ht : t ∈ ST T <;> simp [ht, f]
    · refine (ae_restrict_iff' hSinf_meas).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let M : ℝ := Finset.univ.sup' hne t
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop M] with T hT
      have htST : t ∈ ST T :=
        ⟨fun i ↦ ⟨ht.1 i, (Finset.le_sup' t (Finset.mem_univ i)).trans_lt hT⟩, ht.2⟩
      rw [Set.indicator_of_mem htST]
  have hvol_lim2 : Tendsto
      (fun T : ℝ ↦ (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (curveZonoid (b := T) γ (hγ.mono_set Set.Icc_subset_Ici_self) : Set _))
      atTop (𝓝 ((2 : ℝ) ^ n * ∫ t in Sinf, f t)) := by
    refine (hf_lim.const_mul ((2 : ℝ) ^ n)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (volume_real_curveZonoid_eq_simplex_integral hn hT γ
      (hγ.mono_set Set.Icc_subset_Ici_self) (hγ_cont.mono Set.Icc_subset_Ici_self)).symm
  exact tendsto_nhds_unique hZT_lim hvol_lim2

end CurveZonoidVolume

end ConvexBody

end
