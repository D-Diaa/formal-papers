module

public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.Polytope.MakaiVolume
public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart

import PaperLib.Geometry.Convex.Polytope.SimplexCriteria

/-!
# Mahler Volume Product, Non-Symmetric Mahler Conjecture, and Makai Equality Conjecture

Canonical definition and boundary divergence of the Mahler volume product
`Convex.volumeProduct K = sInf { vol(K) · vol((K - z)°) | z ∈ interior K }`, exact Makai volume of
arbitrary full-dimensional simplices, and canonical formulations of the Non-Symmetric Mahler
Conjecture (Mahler 1939) and the Makai Equality Conjecture (Makai 1978), with unconditional proofs
in dimensions `0` and `1`.

## Main declarations

- `Convex.makaiVolume_eq_of_isSimplex`: for any full-dimensional simplex `K` in a finite-dimensional
  real inner product space `E`, `makaiVolume K = (dim E + 1) / (dim E)!`.
- `Convex.volumeProduct`, `Convex.volumeProduct_def`, `Convex.le_volumeProduct_iff`,
  `Convex.volume_oneSidedPolar_vadd_neg_eq_top_of_notMem_interior`: Mahler volume product over
  `interior K` and infinite polar volume `⊤` outside `interior K`.
- `Convex.NonSymmetricMahlerConjecture`, `Convex.nonSymmetricMahlerConjecture_def`,
  `Convex.nonSymmetricMahlerConjecture_iff`,
  `Convex.nonSymmetricMahlerConjecture_iff_volumeProduct`,
  `Convex.nonSymmetricMahlerConjecture_iff_ennreal`,
  `Convex.nonSymmetricMahlerConjecture_zero`, `Convex.nonSymmetricMahlerConjecture_one`.
- `Convex.MakaiEqualityConjecture`, `Convex.makaiEqualityConjecture_def`,
  `Convex.makaiEqualityConjecture_iff`, `Convex.makaiEqualityConjecture_zero`,
  `Convex.makaiEqualityConjecture_one`.
-/

@[expose] public section

open Function MeasureTheory Module Set WithLp
open scoped ENNReal InnerProductSpace Matrix Nat Pointwise Topology

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Exact Makai volume of arbitrary full-dimensional simplices -/

section SimplexMakaiVolume

/-- Exact Makai volume of any full-dimensional simplex `K` in a finite-dimensional real inner
product space `E`: `makaiVolume K = (dim E + 1) / (dim E)!`. -/
theorem makaiVolume_eq_of_isSimplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsSimplex K) :
    makaiVolume K = ((Module.finrank ℝ E + 1 : ℝ) / ((Module.finrank ℝ E)! : ℝ)) := by
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hK
  let d : ℕ := Module.finrank ℝ E
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E :=
    finrank_euclideanSpace_fin
  have hbij : Function.Bijective s.coordLinear :=
    ⟨s.coordLinear_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp s.coordLinear_injective⟩
  let L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] E := LinearEquiv.ofBijective s.coordLinear hbij
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] E :=
    L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E (s.points 0))
  have he_eq : (e : EuclideanSpace ℝ (Fin d) → E) = s.coordMap := funext fun α ↦ by
    rw [s.coordMap_eq_add_coordLinear]; rfl
  have himg : e '' TauCeti.fullSimplex d = s.closedSimplex := by
    rw [he_eq, s.image_coordMap_fullSimplex]
  rw [← himg, makaiVolume_image_affineEquiv e, makaiVolume_fullSimplex d]

end SimplexMakaiVolume

/-! ### 2. Mahler volume product and boundary polar divergence -/

section VolumeProduct

/-- The **Mahler volume product** of a subset `K ⊆ E`:
`volumeProduct K = sInf { vol(K) · vol((K - z)°) | z ∈ interior K }`. Taking the infimum over
`interior K` matches the minimum over `K` in extended reals while avoiding the totalized real
Lebesgue value `volume.real ⊤ = 0` at boundary points `z ∉ interior K`. -/
noncomputable def volumeProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (K : Set E) : ℝ :=
  sInf ((fun z : E ↦
    volume.real K * volume.real (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K))) '' interior K)

/-- Definitional unfolding of `Convex.volumeProduct`. -/
theorem volumeProduct_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (K : Set E) :
    volumeProduct K = sInf ((fun z : E ↦
      volume.real K * volume.real (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K))) '' interior K) :=
  rfl

/-- Lower bound characterization of `Convex.volumeProduct` when `interior K` is nonempty. -/
theorem le_volumeProduct_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] {K : Set E} (hK : (interior K).Nonempty) {c : ℝ} :
    c ≤ volumeProduct K ↔ ∀ z ∈ interior K,
      c ≤ volume.real K * volume.real (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K)) := by
  rw [volumeProduct_def]
  refine ⟨fun hc z hz ↦ hc.trans (csInf_le ⟨0, ?_⟩ ⟨z, hz, rfl⟩), fun hc ↦ le_csInf (hK.image _) ?_⟩
  · rintro _ ⟨w, -, rfl⟩; exact mul_nonneg measureReal_nonneg measureReal_nonneg
  · rintro _ ⟨z, hz, rfl⟩; exact hc z hz

/-- **Boundary polar-volume divergence**: if `K ⊆ E` is a full-dimensional convex body in a
finite-dimensional real inner product space and `z ∉ interior K`, then the one-sided polar
`(K - z)°` contains an infinite sequence of pairwise disjoint congruent open balls and therefore
has infinite Lebesgue measure `⊤`. -/
theorem volume_oneSidedPolar_vadd_neg_eq_top_of_notMem_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {K : Set E} (hK : IsConvexBody K) {z : E} (hz : z ∉ interior K) :
    volume (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K)) = ⊤ := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK.convex.interior isOpen_interior hz
  let w : E := -((InnerProductSpace.toDual ℝ E).symm f)
  have hinner_f (x : E) : ⟪x, w⟫_ℝ = -(f x) := by
    rw [inner_neg_right, real_inner_comm]
    simp
  have hw_lt : ∀ b ∈ interior K, ⟪b - z, w⟫_ℝ < 0 := fun b hb ↦ by
    rw [inner_sub_left, hinner_f, hinner_f]; linarith [hf b hb]
  obtain ⟨b₀, hb₀⟩ := hK.nonempty_interior
  have hw_ne : w ≠ 0 := fun h0 ↦ by have hlt := hw_lt b₀ hb₀; simp [h0] at hlt
  let e : E := ‖w‖⁻¹ • w
  have he_norm : ‖e‖ = 1 := by
    simp [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hle_zero : ∀ x ∈ K, ⟪x - z, e⟫_ℝ ≤ 0 := by
    have hcl : K ⊆ closure (interior K) := by
      rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior,
        hK.isClosed.closure_eq]
    have hclosed : IsClosed {x : E | ⟪x - z, e⟫_ℝ ≤ 0} :=
      isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
    intro x hx
    refine (closure_minimal (fun b hb ↦ ?_) hclosed) (hcl hx)
    change ⟪b - z, e⟫_ℝ ≤ 0
    rw [show e = ‖w‖⁻¹ • w from rfl, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg w)) (hw_lt b hb).le
  obtain ⟨R₀, hR₀⟩ := (hK.vadd (-z)).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hbound : ∀ y ∈ (-z) +ᵥ K, ‖y‖ ≤ R := fun y hy ↦ by
    have hy0 := hR₀ hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy0
    exact hy0.trans (le_max_left R₀ 1)
  let c (k : ℕ) : E := (2 * R⁻¹ * (k : ℝ)) • e
  let B (k : ℕ) : Set E := Metric.ball (c k) R⁻¹
  have hB_sub (k : ℕ) : B k ⊆ InnerProductSpace.oneSidedPolar ((-z) +ᵥ K) := by
    intro u hu
    rw [InnerProductSpace.mem_oneSidedPolar]
    rintro _ ⟨x, hx, rfl⟩
    have hy_mem : (-z) +ᵥ x ∈ (-z) +ᵥ K := vadd_mem_vadd_set hx
    have hye : ⟪(-z) +ᵥ x, e⟫_ℝ ≤ 0 := by
      simpa [vadd_eq_add, sub_eq_add_neg, add_comm] using hle_zero x hx
    have hu_diff : ‖u - c k‖ < R⁻¹ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hu
    have hfirst : ⟪(-z) +ᵥ x, c k⟫_ℝ ≤ 0 := by
      dsimp [c]; rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hye
    have hsecond : ⟪(-z) +ᵥ x, u - c k⟫_ℝ ≤ 1 := by
      calc ⟪(-z) +ᵥ x, u - c k⟫_ℝ
          ≤ ‖(-z) +ᵥ x‖ * ‖u - c k‖ := (abs_le.mp (abs_real_inner_le_norm _ _)).2
        _ ≤ R * R⁻¹ := mul_le_mul (hbound _ hy_mem) hu_diff.le (norm_nonneg _) hR_pos.le
        _ = 1 := mul_inv_cancel₀ hR_pos.ne'
    have hsum : ⟪(-z) +ᵥ x, u⟫_ℝ = ⟪(-z) +ᵥ x, c k⟫_ℝ + ⟪(-z) +ᵥ x, u - c k⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    linarith
  have hB_disj : Pairwise (Disjoint on B) := by
    intro j k hne
    rw [Function.onFun, Set.disjoint_left]
    intro u huj huk
    have hj_lt : ‖u - c j‖ < R⁻¹ := by simpa [B, Metric.mem_ball, dist_eq_norm] using huj
    have hk_lt : ‖u - c k‖ < R⁻¹ := by simpa [B, Metric.mem_ball, dist_eq_norm] using huk
    have hcdist : 2 * R⁻¹ ≤ ‖c j - c k‖ := by
      dsimp [c]; rw [← sub_smul, ← mul_sub, norm_smul, he_norm, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * R⁻¹)]
      have hdiff1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
        rcases lt_or_gt_of_ne hne with h | h
        · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      nlinarith [show 0 ≤ 2 * R⁻¹ by positivity]
    have htri : ‖c j - c k‖ ≤ ‖u - c j‖ + ‖u - c k‖ := by
      calc ‖c j - c k‖ = ‖(u - c k) - (u - c j)‖ := by abel_nf
        _ ≤ ‖u - c k‖ + ‖u - c j‖ := norm_sub_le _ _
        _ = ‖u - c j‖ + ‖u - c k‖ := add_comm _ _
    linarith
  let b0 : ℝ≥0∞ := volume (Metric.ball (0 : E) R⁻¹)
  have hb0_pos : 0 < b0 :=
    Metric.isOpen_ball.measure_pos volume ⟨(0 : E), Metric.mem_ball_self (inv_pos.mpr hR_pos)⟩
  have hB_vol (k : ℕ) : volume (B k) = b0 := by
    have himg : c k +ᵥ Metric.ball (0 : E) R⁻¹ = B k := by
      ext u; simp [B, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_comm]
    rw [← himg, measure_vadd]
  have hmul_le (n : ℕ) : (n : ℝ≥0∞) * b0 ≤
      volume (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K)) := by
    calc (n : ℝ≥0∞) * b0
        = ∑ _i ∈ Finset.range n, b0 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.range n, volume (B k) := Finset.sum_congr rfl fun k _ ↦ (hB_vol k).symm
      _ = volume (⋃ k ∈ Finset.range n, B k) :=
          (measure_biUnion_finset (Finset.coe_range n ▸ hB_disj.set_pairwise _)
            fun _ _ ↦ measurableSet_ball).symm
      _ ≤ volume (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K)) :=
          measure_mono (Set.iUnion₂_subset fun k _ ↦ hB_sub k)
  by_contra hne_top
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hb0_pos.ne' hne_top
  exact (not_le_of_gt hn) (hmul_le n)

end VolumeProduct

/-! ### 3. Non-Symmetric Mahler Conjecture and Makai Equality Conjecture -/

section Conjectures

private lemma volumeReal_univ_euclideanSpace_zero :
    volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  simpa [show TauCeti.fullSimplex 0 = Set.univ by ext x; simp] using volumeReal_fullSimplex 0

private lemma interval_of_isConvexBody_one {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK : IsConvexBody K) :
    ∃ a b : ℝ, a < b ∧ ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ K ↔ x 0 ∈ Set.Icc a b := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let S : Set ℝ := p0 '' K
  have hS_comp : IsCompact S := hK.isCompact.image p0.continuous
  have hS_ne : S.Nonempty := hK.nonempty.image p0
  have hS_conv : Convex ℝ S := hK.convex.linear_image p0.toLinearMap
  let a : ℝ := sInf S; let b : ℝ := sSup S
  have ha_mem : a ∈ S := hS_comp.sInf_mem hS_ne
  have hb_mem : b ∈ S := hS_comp.sSup_mem hS_ne
  have hS_eq : S = Set.Icc a b :=
    Subset.antisymm (fun t ht ↦ ⟨csInf_le hS_comp.bddBelow ht, le_csSup hS_comp.bddAbove ht⟩)
      fun t ht ↦ hS_conv.segment_subset ha_mem hb_mem
        ((segment_eq_Icc (csInf_le hS_comp.bddBelow hb_mem)).symm ▸ ht)
  have hab : a < b := lt_of_le_of_ne (csInf_le hS_comp.bddBelow hb_mem) fun heq ↦ by
    have hK_sing : K = {toLp 2 (fun _ : Fin 1 ↦ a)} := Subset.antisymm
      (fun x hx ↦ by
        have hxS : x 0 ∈ S := ⟨x, hx, rfl⟩
        rw [hS_eq, ← heq, Set.Icc_self, mem_singleton_iff] at hxS
        ext i; rw [Fin.eq_zero i]; exact hxS)
      (by
        obtain ⟨x₀, hx₀, hx₀a⟩ := ha_mem; rw [singleton_subset_iff]
        convert hx₀ using 1; ext i; rw [Fin.eq_zero i]; exact hx₀a.symm)
    exact not_isConvexBody_singleton (toLp 2 (fun _ : Fin 1 ↦ a)) (hK_sing ▸ hK)
  refine ⟨a, b, hab, fun x ↦ ⟨fun hx ↦ hS_eq ▸ ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩⟩
  obtain ⟨y, hy, hy0⟩ := hS_eq.symm ▸ hx
  convert hy using 1; ext i; rw [Fin.eq_zero i]; exact hy0.symm

private lemma eq_vadd_smul_symmUnitCube_of_coord_Icc {K : Set (EuclideanSpace ℝ (Fin 1))}
    {a b : ℝ} (hab : a < b) (hK : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ K ↔ x 0 ∈ Set.Icc a b) :
    K = toLp 2 (fun _ : Fin 1 ↦ (a + b) / 2) +ᵥ (((b - a) / 2) • symmUnitCube 1) := by
  let r : ℝ := (b - a) / 2; let m : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (a + b) / 2)
  have hr : 0 < r := by dsimp [r]; linarith
  refine Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · have hxS := (hK x).mp hx
    refine ⟨x - m, ⟨r⁻¹ • (x - m), mem_symmUnitCube_iff.mpr fun i ↦ ?_,
      smul_inv_smul₀ hr.ne' (x - m)⟩, add_sub_cancel m x⟩
    rw [Fin.eq_zero i]; change |r⁻¹ * (x 0 - (a + b) / 2)| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one, abs_le]
    dsimp [r]; exact ⟨by linarith [hxS.1], by linarith [hxS.2]⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hu0 := abs_le.mp ((mem_symmUnitCube_iff.mp hu) 0)
    exact (hK _).mpr ⟨by dsimp [r, m]; nlinarith, by dsimp [r, m]; nlinarith⟩

private lemma volumeReal_of_coord_Icc {K : Set (EuclideanSpace ℝ (Fin 1))} {a b : ℝ} (hab : a < b)
    (hK : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ K ↔ x 0 ∈ Set.Icc a b) :
    volume.real K = b - a := by
  rw [eq_vadd_smul_symmUnitCube_of_coord_Icc hab hK, measureReal_def, measure_vadd,
    ← measureReal_def, volumeReal_smul_nonneg (by linarith : 0 ≤ (b - a) / 2),
    volumeReal_symmUnitCube 1, finrank_euclideanSpace_fin]
  ring

/-- **Non-Symmetric Mahler Conjecture** (Mahler 1939, *Ein Übertragungsprinzip für konvexe
Körper*, Časopis Pěst. Mat. Fys. **68**, 93–102): for every full-dimensional convex body
`K ⊆ ℝ^d` and interior point `z ∈ interior K`,
`(d + 1)^(d + 1) / (d!)^2 ≤ vol(K) · vol((K - z)°)` (attained by `d`-simplices). -/
def NonSymmetricMahlerConjecture (d : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K → ∀ z ∈ interior K,
    ((d + 1 : ℝ) ^ (d + 1)) / (d ! : ℝ) ^ 2 ≤
      volume.real K * volume.real (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K))

/-- Definitional unfolding of `Convex.NonSymmetricMahlerConjecture`. -/
theorem nonSymmetricMahlerConjecture_def (d : ℕ) :
    NonSymmetricMahlerConjecture d = (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      ∀ z ∈ interior K, ((d + 1 : ℝ) ^ (d + 1)) / (d ! : ℝ) ^ 2 ≤
        volume.real K * volume.real (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K))) :=
  rfl

/-- Characterization of `Convex.NonSymmetricMahlerConjecture`. -/
@[simp, grind =]
theorem nonSymmetricMahlerConjecture_iff {d : ℕ} :
    NonSymmetricMahlerConjecture d ↔ ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      ∀ z ∈ interior K, ((d + 1 : ℝ) ^ (d + 1)) / (d ! : ℝ) ^ 2 ≤
        volume.real K * volume.real (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K)) :=
  Iff.rfl

/-- Reformulation of `Convex.NonSymmetricMahlerConjecture` via `Convex.volumeProduct`. -/
theorem nonSymmetricMahlerConjecture_iff_volumeProduct {d : ℕ} :
    NonSymmetricMahlerConjecture d ↔ ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      ((d + 1 : ℝ) ^ (d + 1)) / (d ! : ℝ) ^ 2 ≤ volumeProduct K :=
  ⟨fun h K hK ↦ (le_volumeProduct_iff hK.nonempty_interior).mpr (h K hK),
    fun h K hK ↦ (le_volumeProduct_iff hK.nonempty_interior).mp (h K hK)⟩

/-- Extended-real reformulation of `Convex.NonSymmetricMahlerConjecture` over all points `z ∈ K`,
including boundary points where `volume ((K - z)°) = ⊤`. -/
theorem nonSymmetricMahlerConjecture_iff_ennreal {d : ℕ} :
    NonSymmetricMahlerConjecture d ↔ ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      ∀ z ∈ K, ENNReal.ofReal (((d + 1 : ℝ) ^ (d + 1)) / (d ! : ℝ) ^ 2) ≤
        volume K * volume (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K)) := by
  constructor
  · intro h K hK z hzK
    by_cases hz : z ∈ interior K
    · have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior ((-z) +ᵥ K) := by
        have hmem : (0 : EuclideanSpace ℝ (Fin d)) ∈ (Homeomorph.addLeft (-z)) '' interior K :=
          ⟨z, hz, by simp⟩
        rw [Homeomorph.image_interior] at hmem; simpa [← image_vadd] using hmem
      have hKz : IsConvexBody ((-z) +ᵥ K) := hK.vadd (-z)
      let B : ConvexBody (EuclideanSpace ℝ (Fin d)) := hKz.toConvexBody
      have hpol_lt : volume (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K)) ≠ ⊤ := by
        rw [← IsConvexBody.coe_toConvexBody hKz, ← ConvexBody.coe_polarBody B h0]
        exact (B.polarBody h0).isCompact.measure_lt_top.ne
      rw [← ENNReal.ofReal_toReal hK.volume_ne_top, ← ENNReal.ofReal_toReal hpol_lt,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← measureReal_def, ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (h K hK z hz)
    · rw [volume_oneSidedPolar_vadd_neg_eq_top_of_notMem_interior hK hz,
        ENNReal.mul_top hK.volume_ne_zero]
      exact le_top
  · intro h K hK z hz
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior ((-z) +ᵥ K) := by
      have hmem : (0 : EuclideanSpace ℝ (Fin d)) ∈ (Homeomorph.addLeft (-z)) '' interior K :=
        ⟨z, hz, by simp⟩
      rw [Homeomorph.image_interior] at hmem; simpa [← image_vadd] using hmem
    have hKz : IsConvexBody ((-z) +ᵥ K) := hK.vadd (-z)
    let B : ConvexBody (EuclideanSpace ℝ (Fin d)) := hKz.toConvexBody
    have hpol_lt : volume (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K)) ≠ ⊤ := by
      rw [← IsConvexBody.coe_toConvexBody hKz, ← ConvexBody.coe_polarBody B h0]
      exact (B.polarBody h0).isCompact.measure_lt_top.ne
    have h1 := h K hK z (interior_subset hz)
    rw [← ENNReal.ofReal_toReal hK.volume_ne_top, ← ENNReal.ofReal_toReal hpol_lt,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← measureReal_def, ← measureReal_def] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg measureReal_nonneg measureReal_nonneg)).mp h1

/-- Unconditional proof of `NonSymmetricMahlerConjecture 0` in dimension `d = 0`. -/
theorem nonSymmetricMahlerConjecture_zero : NonSymmetricMahlerConjecture 0 := fun K hK z _ ↦ by
  rw [Subsingleton.eq_univ_of_nonempty hK.nonempty,
    Subsingleton.eq_univ_of_nonempty ⟨0, InnerProductSpace.zero_mem_oneSidedPolar _⟩,
    volumeReal_univ_euclideanSpace_zero]
  norm_num

/-- Unconditional proof of `NonSymmetricMahlerConjecture 1`: every `1`-dimensional convex body
and interior point satisfies `4 ≤ vol(K) · vol((K - z)°)`. -/
theorem nonSymmetricMahlerConjecture_one : NonSymmetricMahlerConjecture 1 := by
  intro K hK z hz
  obtain ⟨a, b, hab, hK_eq⟩ := interval_of_isConvexBody_one hK
  have hvolK : volume.real K = b - a := volumeReal_of_coord_Icc hab hK_eq
  have hz_int : a < z 0 ∧ z 0 < b := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    let δ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ r / 2)
    have hδ_norm : ‖δ‖ < r := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have hsq : √(‖δ 0‖ ^ 2) = r / 2 := by
        rw [Real.sqrt_sq (norm_nonneg _), show δ 0 = r / 2 from rfl,
          Real.norm_of_nonneg (by positivity)]
      rw [hsq]
      linarith
    have hsub : z - δ ∈ K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show z - δ - z = -δ by abel, norm_neg]
      exact hδ_norm
    have hadd : z + δ ∈ K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show z + δ - z = δ by abel]
      exact hδ_norm
    have h1 := ((hK_eq _).mp hsub).1
    have h2 := ((hK_eq _).mp hadd).2
    have hδ0 : δ 0 = r / 2 := rfl
    change a ≤ z 0 - δ 0 at h1
    change z 0 + δ 0 ≤ b at h2
    rw [hδ0] at h1 h2
    exact ⟨by linarith, by linarith⟩
  let u : ℝ := z 0 - a
  let v : ℝ := b - z 0
  have hu : 0 < u := sub_pos.mpr hz_int.1
  have hv : 0 < v := sub_pos.mpr hz_int.2
  have hpol_eq : ∀ y : EuclideanSpace ℝ (Fin 1),
      y ∈ InnerProductSpace.oneSidedPolar ((-z) +ᵥ K) ↔ y 0 ∈ Set.Icc (-u⁻¹) v⁻¹ := fun y ↦ by
    rw [InnerProductSpace.mem_oneSidedPolar]
    constructor
    · intro hy
      have ha_mem : (-z) +ᵥ toLp 2 (fun _ : Fin 1 ↦ a) ∈ (-z) +ᵥ K :=
        vadd_mem_vadd_set ((hK_eq _).mpr ⟨le_rfl, hab.le⟩)
      have hb_mem : (-z) +ᵥ toLp 2 (fun _ : Fin 1 ↦ b) ∈ (-z) +ᵥ K :=
        vadd_mem_vadd_set ((hK_eq _).mpr ⟨hab.le, le_rfl⟩)
      have ha_in := hy _ ha_mem
      have hb_in := hy _ hb_mem
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one] at ha_in hb_in
      have ha_val : ((-z) +ᵥ toLp 2 (fun _ : Fin 1 ↦ a)) 0 = -z 0 + a := rfl
      have hb_val : ((-z) +ᵥ toLp 2 (fun _ : Fin 1 ↦ b)) 0 = -z 0 + b := rfl
      simp only [star_trivial] at ha_in hb_in
      change y 0 * ((-z) +ᵥ toLp 2 (fun _ : Fin 1 ↦ a)) 0 ≤ 1 at ha_in
      change y 0 * ((-z) +ᵥ toLp 2 (fun _ : Fin 1 ↦ b)) 0 ≤ 1 at hb_in
      rw [ha_val] at ha_in
      rw [hb_val] at hb_in
      have ha' : (-y 0) * u ≤ 1 := by
        calc (-y 0) * u = y 0 * (-z 0 + a) := by dsimp [u]; ring
          _ ≤ 1 := ha_in
      have hb' : y 0 * v ≤ 1 := by
        calc y 0 * v = y 0 * (-z 0 + b) := by dsimp [v]; ring
          _ ≤ 1 := hb_in
      refine ⟨?_, ?_⟩
      · have hle : (-y 0) * u ≤ u⁻¹ * u := by rw [inv_mul_cancel₀ hu.ne']; exact ha'
        exact neg_le.mp (le_of_mul_le_mul_right hle hu)
      · have hle : y 0 * v ≤ v⁻¹ * v := by rw [inv_mul_cancel₀ hv.ne']; exact hb'
        exact le_of_mul_le_mul_right hle hv
    · rintro ⟨hyL, hyR⟩ _ ⟨x, hx, rfl⟩
      have hx_ab := (hK_eq x).mp hx
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      have hx_val : ((-z) +ᵥ x) 0 = -z 0 + x 0 := rfl
      simp only [star_trivial]
      change y 0 * ((-z) +ᵥ x) 0 ≤ 1
      rw [hx_val]
      rcases le_total (z 0) (x 0) with hzx | hxz
      · have hx0 : 0 ≤ -z 0 + x 0 := by linarith
        calc y 0 * (-z 0 + x 0) ≤ v⁻¹ * (-z 0 + x 0) := mul_le_mul_of_nonneg_right hyR hx0
          _ ≤ v⁻¹ * v := mul_le_mul_of_nonneg_left (by dsimp [v]; linarith [hx_ab.2])
              (inv_nonneg.mpr hv.le)
          _ = 1 := inv_mul_cancel₀ hv.ne'
      · have hx0 : 0 ≤ z 0 - x 0 := by linarith
        calc y 0 * (-z 0 + x 0) = (-y 0) * (z 0 - x 0) := by ring
          _ ≤ u⁻¹ * (z 0 - x 0) := mul_le_mul_of_nonneg_right (by linarith) hx0
          _ ≤ u⁻¹ * u := mul_le_mul_of_nonneg_left (by dsimp [u]; linarith [hx_ab.1])
              (inv_nonneg.mpr hu.le)
          _ = 1 := inv_mul_cancel₀ hu.ne'
  have hpol_vol : volume.real (InnerProductSpace.oneSidedPolar ((-z) +ᵥ K)) = v⁻¹ + u⁻¹ := by
    rw [volumeReal_of_coord_Icc (by linarith [inv_pos.mpr hu, inv_pos.mpr hv]) hpol_eq,
      sub_neg_eq_add]
  rw [hvolK, hpol_vol]
  norm_num [Nat.factorial]
  have huv : 0 < u * v := mul_pos hu hv
  have hprod : (b - a) * (v⁻¹ + u⁻¹) = (u + v) * (u⁻¹ + v⁻¹) := by dsimp [u, v]; ring
  rw [hprod, show (u + v) * (u⁻¹ + v⁻¹) = (u + v) * (v + u) / (u * v) by
      field_simp [hu.ne', hv.ne'],
    le_div_iff₀ huv]
  nlinarith [sq_nonneg (u - v)]

/-- **Makai Equality Conjecture** (E. Makai Jr. 1978, *On the thinnest non-separable lattice of
convex bodies*, Studia Sci. Math. Hungar. **13**, 19–23): for every full-dimensional convex body
`K ⊆ ℝ^d`, equality `makaiVolume K = (d + 1) / d!` holds if and only if `K` is a `d`-simplex
(`Convex.IsSimplex K`). -/
def MakaiEqualityConjecture (d : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
    (makaiVolume K = (d + 1 : ℝ) / (d ! : ℝ) ↔ IsSimplex K)

/-- Definitional unfolding of `Convex.MakaiEqualityConjecture`. -/
theorem makaiEqualityConjecture_def (d : ℕ) :
    MakaiEqualityConjecture d = (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      (makaiVolume K = (d + 1 : ℝ) / (d ! : ℝ) ↔ IsSimplex K)) :=
  rfl

/-- Characterization of `Convex.MakaiEqualityConjecture`. -/
@[simp, grind =]
theorem makaiEqualityConjecture_iff {d : ℕ} :
    MakaiEqualityConjecture d ↔ ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      (makaiVolume K = (d + 1 : ℝ) / (d ! : ℝ) ↔ IsSimplex K) :=
  Iff.rfl

/-- Unconditional proof of `MakaiEqualityConjecture 0` in dimension `d = 0`. -/
theorem makaiEqualityConjecture_zero : MakaiEqualityConjecture 0 := by
  intro K hK
  refine ⟨fun _ ↦ ?_, fun hS ↦ by
    rw [makaiVolume_eq_of_isSimplex hS, finrank_euclideanSpace_fin]⟩
  rw [Subsingleton.eq_univ_of_nonempty hK.nonempty,
    show (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = TauCeti.fullSimplex 0 by ext x; simp]
  exact (by simpa using isSimplex_stdEuclideanSimplex 0)

/-- Unconditional proof of `MakaiEqualityConjecture 1`: every `1`-dimensional convex body is a
non-degenerate closed interval, hence a `1`-simplex with Makai volume `2 = (1 + 1) / 1!`. -/
theorem makaiEqualityConjecture_one : MakaiEqualityConjecture 1 := by
  intro K hK
  refine ⟨fun _ ↦ ?_, fun hS ↦ by
    rw [makaiVolume_eq_of_isSimplex hS, finrank_euclideanSpace_fin]⟩
  obtain ⟨a, b, hab, hK_eq⟩ := interval_of_isConvexBody_one hK
  let L : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearEquiv.smulOfNeZero ℝ _ (b - a) (sub_ne_zero.mpr hab.ne')
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ (toLp 2 (fun _ : Fin 1 ↦ a)))
  have himg : e '' TauCeti.fullSimplex 1 = K := by
    ext x
    simp only [Set.mem_image, TauCeti.mem_fullSimplex_iff, Fin.sum_univ_one, hK_eq]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have h0 : (e u) 0 = a + (b - a) * u 0 := by
        simp [e, L]
      rw [h0]
      exact ⟨by nlinarith [hu0 0], by nlinarith [hu0 0]⟩
    · intro hx
      let t : ℝ := (x 0 - a) / (b - a)
      refine ⟨toLp 2 (fun _ : Fin 1 ↦ t), ⟨fun i ↦ ?_, ?_⟩, ?_⟩
      · rw [Fin.eq_zero i]
        exact div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
      · exact (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])
      · ext i; rw [Fin.eq_zero i]
        change a + (b - a) * t = x 0
        dsimp [t]; field_simp [(sub_pos.mpr hab).ne']; ring
  rw [← himg]
  exact (isSimplex_image_affineEquiv e (TauCeti.fullSimplex 1)).mpr
    (by simpa using isSimplex_stdEuclideanSimplex 1 : IsSimplex (TauCeti.fullSimplex 1))

end Conjectures

end Convex
