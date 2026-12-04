module

public import PaperLib.Analysis.Fourier.DiscreteSpectralSet.MultiCubeTransference

/-!
# Three-Scale Periodic Density Obstruction to Translational Tiling

Establishes the quantitative volume-packing obstruction against translational tilings of
$\mathbb{R}^d$ and $\mathbb{Z}^d$ by $q$-adic box inflations of non-divisible subsets
$\Omega_0 \subseteq (\mathbb{Z}/q\mathbb{Z})^d$, and deduces the general finite-torus spectral
criterion refuting `MeasureTheory.FugledeConjecture`:

1. **Exact periodic multi-cube volume identity**: every $q\mathbb{Z}^d$-periodic unit-cube union
   associated to $\Omega_0 \subseteq (\mathbb{Z}/q\mathbb{Z})^d$ intersects every real cube
   $x_0 + [0, q)^d \subset \mathbb{R}^d$ in exact Lebesgue measure $|\Omega_0|$.
2. **Three-scale non-tiling theorem (`PaperLib.MeasureTheory.exists_scale_not_tile_of_not_dvd`)**:
   when $d \ge 1$, $q \ge 2$, and $|\Omega_0| \nmid q^d$, for all $M \ge 2 d (8 q)^d + 2$ neither
   `closedMultiCube (AddChar.boxInflateSet q M Ω₀)` tiles $\mathbb{R}^d$ nor
   `AddChar.boxInflateSet q M Ω₀` tiles $\mathbb{Z}^d$.
3. **Fuglede refutation criterion**
   (`PaperLib.MeasureTheory.not_fugledeConjecture_of_zmod_spectral_not_dvd`)
   and concrete positive/negative witnesses on `EuclideanSpace ℝ (Fin 1)`.

## Main definitions

This module defines no new public constants; it establishes non-tiling obstructions and
Fuglede-conjecture refutation criteria on `PaperLib.AddChar.boxInflateSet` and
`PaperLib.MeasureTheory.closedMultiCube`.

## Main results

* `PaperLib.MeasureTheory.exists_scale_not_tile_of_not_dvd`,
  `PaperLib.MeasureTheory.exists_compact_spectral_nonTile_of_zmod_spectral_not_dvd`,
  `PaperLib.MeasureTheory.not_fugledeConjecture_of_zmod_spectral_not_dvd`.
* `PaperLib.MeasureTheory.exists_compact_isSpectralSet_and_isTranslationalTile_finOne`,
  `PaperLib.MeasureTheory.exists_compact_multiCube_not_isTranslationalTile_finOne`.

## References

* T. Tao, *Fuglede's conjecture is false in 5 and higher dimensions*, Mathematical Research Letters
  11 (2004), no. 2, 251–258, DOI: `10.4310/mrl.2004.v11.n2.a8`.
* M. Matolcsi, *Fuglede's conjecture fails in dimension 4*, Proceedings of the American
  Mathematical Society 133 (2005), no. 10, 3021–3026, DOI: `10.1090/s0002-9939-05-07874-3`.
* M. N. Kolountzakis and M. Matolcsi, *Tiles with no spectra*, Forum Mathematicum 18 (2006),
  no. 3, DOI: `10.1515/forum.2006.026`.
* B. Farkas and Sz. Gy. Révész, *Tiles with no spectra in dimension 4*, Mathematica Scandinavica
  98 (2006), no. 1, 44–52, DOI: `10.7146/math.scand.a-14982`.
* B. Farkas, M. Matolcsi, and P. Móra, *On Fuglede's conjecture and the existence of universal
  spectra*, Journal of Fourier Analysis and Applications 12 (2006), no. 5, 483–494,
  DOI: `10.1007/s00041-005-5069-7`.
* W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons (1990),
  DOI: `10.1002/9781118165621`, ISBN `978-0-471-52364-2`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press
  (1995), DOI: `10.1017/cbo9780511623813`.
-/

public section
noncomputable section

open Function _root_.MeasureTheory Set PaperLib
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix Pointwise
  RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### 3. Three-scale periodic density obstruction to translational tiling -/

section NonTilingObstruction

private def periodicUnitUnion1D (q : ℕ) : Set ℝ :=
  ⋃ k : ℤ, Set.Ico ((q : ℝ) * (k : ℝ)) ((q : ℝ) * (k : ℝ) + 1)

private lemma measurableSet_periodicUnitUnion1D (q : ℕ) :
    MeasurableSet (periodicUnitUnion1D q) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

private lemma volume_periodicUnitUnion1D_inter_Ico {q : ℕ} (hq : 1 ≤ q) (a : ℝ) :
    volume (periodicUnitUnion1D q ∩ Set.Ico a (a + q)) = 1 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let k₀ : ℤ := ⌊a / (q : ℝ)⌋
  have hk₀_le : (q : ℝ) * (k₀ : ℝ) ≤ a := by
    have hle := Int.floor_le (a / (q : ℝ))
    have hm := mul_le_mul_of_nonneg_left hle hq_pos.le
    rwa [mul_div_cancel₀ a hq_pos.ne'] at hm
  have ha_lt : a < (q : ℝ) * ((k₀ + 1 : ℤ) : ℝ) := by
    have hlt := Int.lt_floor_add_one (a / (q : ℝ))
    have hm := mul_lt_mul_of_pos_left hlt hq_pos
    rw [mul_div_cancel₀ a hq_pos.ne'] at hm
    simpa [Int.cast_add, Int.cast_one] using hm
  let I₀ : Set ℝ := Set.Ico ((q : ℝ) * (k₀ : ℝ)) ((q : ℝ) * (k₀ : ℝ) + 1) ∩ Set.Ico a (a + q)
  let I₁ : Set ℝ :=
    Set.Ico ((q : ℝ) * ((k₀ + 1 : ℤ) : ℝ)) ((q : ℝ) * ((k₀ + 1 : ℤ) : ℝ) + 1) ∩ Set.Ico a (a + q)
  have hsplit : periodicUnitUnion1D q ∩ Set.Ico a (a + q) = I₀ ∪ I₁ := by
    ext x
    simp only [periodicUnitUnion1D, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_union, I₀, I₁,
      Set.mem_Ico]
    constructor
    · rintro ⟨⟨k, hkx1, hkx2⟩, hax1, hax2⟩
      have hk_ge : k₀ ≤ k := by
        by_contra hlt_k
        have hkle : (k : ℝ) ≤ ((k₀ - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : k ≤ k₀ - 1)
        have hbd : (q : ℝ) * (k : ℝ) + 1 ≤ a := by
          calc (q : ℝ) * (k : ℝ) + 1
              ≤ (q : ℝ) * ((k₀ - 1 : ℤ) : ℝ) + 1 := by gcongr
            _ = (q : ℝ) * (k₀ : ℝ) - (q : ℝ) + 1 := by push_cast; ring
            _ ≤ (q : ℝ) * (k₀ : ℝ) := by linarith
            _ ≤ a := hk₀_le
        linarith
      have hk_le : k ≤ k₀ + 1 := by
        by_contra hgt_k
        have hkge2 : ((k₀ + 2 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k₀ + 2 ≤ k)
        have hbd : a + (q : ℝ) < (q : ℝ) * (k : ℝ) := by
          calc a + (q : ℝ)
              < (q : ℝ) * ((k₀ + 1 : ℤ) : ℝ) + (q : ℝ) := by linarith
            _ = (q : ℝ) * ((k₀ + 2 : ℤ) : ℝ) := by push_cast; ring
            _ ≤ (q : ℝ) * (k : ℝ) := by gcongr
        linarith
      have hcases : k = k₀ ∨ k = k₀ + 1 := by omega
      rcases hcases with rfl | rfl
      · exact Or.inl ⟨⟨hkx1, hkx2⟩, hax1, hax2⟩
      · exact Or.inr ⟨⟨hkx1, hkx2⟩, hax1, hax2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨k₀, h1⟩, h2⟩
      · exact ⟨⟨k₀ + 1, h1⟩, h2⟩
  have hdisj : Disjoint I₀ I₁ := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨_, hx0⟩, _⟩ ⟨⟨hx1, _⟩, _⟩
    have hgap : (q : ℝ) * (k₀ : ℝ) + 1 ≤ (q : ℝ) * ((k₀ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    linarith
  rw [hsplit, measure_union hdisj (measurableSet_Ico.inter measurableSet_Ico)]
  by_cases hcase : (q : ℝ) * (k₀ : ℝ) + 1 ≤ a
  · have hI₀_empty : I₀ = ∅ := by
      ext x; simp only [I₀, Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hx1⟩, hx2, _⟩; linarith
    have hI₁_eq : I₁ = Set.Ico ((q : ℝ) * ((k₀ + 1 : ℤ) : ℝ))
        ((q : ℝ) * ((k₀ + 1 : ℤ) : ℝ) + 1) := by
      ext x; simp only [I₁, Set.mem_inter_iff, Set.mem_Ico]
      refine ⟨fun h ↦ h.1, fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, hx2⟩, by linarith, ?_⟩⟩
      have hbd : (q : ℝ) * ((k₀ + 1 : ℤ) : ℝ) + 1 ≤ a + (q : ℝ) := by push_cast; linarith
      linarith
    rw [hI₀_empty, hI₁_eq, measure_empty, zero_add, Real.volume_Ico]
    simp
  · push Not at hcase
    have hI₀_eq : I₀ = Set.Ico a ((q : ℝ) * (k₀ : ℝ) + 1) := by
      ext x; simp only [I₀, Set.mem_inter_iff, Set.mem_Ico]
      refine ⟨fun ⟨⟨_, hx1⟩, hx2, _⟩ ↦ ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ ↦ ⟨⟨by linarith, hx2⟩, hx1, ?_⟩⟩
      linarith
    have hI₁_eq : I₁ = Set.Ico ((q : ℝ) * ((k₀ + 1 : ℤ) : ℝ)) (a + (q : ℝ)) := by
      ext x; simp only [I₁, Set.mem_inter_iff, Set.mem_Ico]
      refine ⟨fun ⟨⟨hx1, _⟩, _, hx2⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, ?_⟩, by linarith, hx2⟩⟩
      have hbd : a + (q : ℝ) < (q : ℝ) * ((k₀ + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
      linarith
    rw [hI₀_eq, hI₁_eq, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_add (by linarith) (by push_cast; linarith)]
    have hsum1 : ((q : ℝ) * (k₀ : ℝ) + 1 - a) +
        (a + (q : ℝ) - (q : ℝ) * ((k₀ + 1 : ℤ) : ℝ)) = 1 := by push_cast; ring
    rw [hsum1, ENNReal.ofReal_one]

private def periodicMultiCube {d : ℕ} (q : ℕ) (Ω₀ : Set (Fin d → ZMod q)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ b ∈ Ω₀, {z | ∀ i : Fin d, z i - ((b i).val : ℝ) ∈ periodicUnitUnion1D q}

private lemma volume_vadd_periodicMultiCube_inter_box {d q : ℕ} [NeZero q] (hq : 1 ≤ q)
    (Ω₀ : Set (Fin d → ZMod q)) (t x₀ : EuclideanSpace ℝ (Fin d)) :
    volume ((t +ᵥ periodicMultiCube q Ω₀) ∩
        {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ico (x₀ i) (x₀ i + q)}) =
      (Ω₀.ncard : ℝ≥0∞) := by
  classical
  have hΩ₀ : Ω₀.Finite := Set.toFinite Ω₀
  let Qbox : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ∈ Set.Ico (x₀ i) (x₀ i + q)}
  let fiber : (Fin d → ZMod q) → Set (EuclideanSpace ℝ (Fin d)) := fun b ↦
    {z | ∀ i, z i - t i - ((b i).val : ℝ) ∈ periodicUnitUnion1D q ∧
      z i ∈ Set.Ico (x₀ i) (x₀ i + q)}
  have hrewrite : (t +ᵥ periodicMultiCube q Ω₀) ∩ Qbox = ⋃ b ∈ hΩ₀.toFinset, fiber b := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      periodicMultiCube, Set.mem_iUnion, Set.Finite.mem_toFinset, Qbox, fiber, PiLp.add_apply,
      PiLp.neg_apply, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨b, hb, hz1⟩, hz2⟩
      refine ⟨b, hb, fun i ↦ ⟨?_, hz2 i⟩⟩
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hz1 i
    · rintro ⟨b, hb, hz⟩
      refine ⟨⟨b, hb, fun i ↦ ?_⟩, fun i ↦ (hz i).2⟩
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using (hz i).1
  have hdisj : (hΩ₀.toFinset : Set (Fin d → ZMod q)).PairwiseDisjoint fiber := by
    intro b₁ _ b₂ _ hb
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro z hz1 hz2
    apply hb
    ext i
    obtain ⟨k₁, hk1a, hk1b⟩ := Set.mem_iUnion.mp (hz1 i).1
    obtain ⟨k₂, hk2a, hk2b⟩ := Set.mem_iUnion.mp (hz2 i).1
    let diff_z : ℤ := ((b₁ i).val : ℤ) - ((b₂ i).val : ℤ) + (q : ℤ) * (k₁ - k₂)
    have hlt1 : (diff_z : ℝ) < 1 := by dsimp only [diff_z]; push_cast; linarith
    have hgt1 : (-1 : ℝ) < (diff_z : ℝ) := by dsimp only [diff_z]; push_cast; linarith
    have h0 : diff_z = 0 := by
      have ha : (-1 : ℤ) < diff_z := by exact_mod_cast hgt1
      have hb' : diff_z < (1 : ℤ) := by exact_mod_cast hlt1
      omega
    have hsub : ((b₁ i).val : ℤ) - ((b₂ i).val : ℤ) = (q : ℤ) * (k₂ - k₁) := by
      dsimp only [diff_z] at h0; linarith
    have hcast := congrArg (Int.cast : ℤ → ZMod q) hsub
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      sub_eq_zero] at hcast
    simpa using hcast
  have hmeas_fiber : ∀ b : Fin d → ZMod q, MeasurableSet (fiber b) := fun b ↦ by
    have hpre : fiber b = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦
          ((fun u : ℝ ↦ u - t i - ((b i).val : ℝ)) ⁻¹' periodicUnitUnion1D q) ∩
            Set.Ico (x₀ i) (x₀ i + q)) := by
      ext z; simp only [fiber, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi,
        Set.mem_inter_iff]; rfl
    rw [hpre]
    have hpi : MeasurableSet (Set.univ.pi fun i : Fin d ↦
        ((fun u : ℝ ↦ u - t i - ((b i).val : ℝ)) ⁻¹' periodicUnitUnion1D q) ∩
          Set.Ico (x₀ i) (x₀ i + q)) :=
      MeasurableSet.univ_pi fun i ↦
        ((measurableSet_periodicUnitUnion1D q).preimage (by fun_prop)).inter measurableSet_Ico
    exact hpi.preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hvol_fiber : ∀ b : Fin d → ZMod q, volume (fiber b) = 1 := fun b ↦ by
    have hpre : fiber b = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦
          ((fun u : ℝ ↦ u - t i - ((b i).val : ℝ)) ⁻¹' periodicUnitUnion1D q) ∩
            Set.Ico (x₀ i) (x₀ i + q)) := by
      ext z; simp only [fiber, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi,
        Set.mem_inter_iff]; rfl
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun i ↦
        ((measurableSet_periodicUnitUnion1D q).preimage (by fun_prop)).inter
          measurableSet_Ico).nullMeasurableSet,
      volume_pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    let shift : ℝ := -(t i + ((b i).val : ℝ))
    have hshift_eq : ((fun u : ℝ ↦ u - t i - ((b i).val : ℝ)) ⁻¹' periodicUnitUnion1D q) ∩
        Set.Ico (x₀ i) (x₀ i + q) =
        (-shift) +ᵥ (periodicUnitUnion1D q ∩ Set.Ico (x₀ i + shift) (x₀ i + shift + q)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg, shift]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by convert h1 using 1; ring, by linarith [h2], by linarith [h3]⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by convert h1 using 1; ring, by linarith [h2], by linarith [h3]⟩⟩
    rw [hshift_eq, measure_vadd, volume_periodicUnitUnion1D_inter_Ico hq]
  rw [hrewrite, measure_biUnion_finset hdisj (fun b _ ↦ hmeas_fiber b)]
  simp [hvol_fiber, Set.ncard_eq_toFinset_card Ω₀ hΩ₀]

private lemma periodicMultiCube_inter_box_eq_icoMultiCube {d q M : ℕ} [NeZero q]
    (Ω₀ : Set (Fin d → ZMod q)) :
    periodicMultiCube q Ω₀ ∩
        {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ico (0 : ℝ) ((q * M : ℕ) : ℝ)} =
      icoMultiCube (AddChar.boxInflateSet q M Ω₀) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  ext z
  simp only [Set.mem_inter_iff, periodicMultiCube, Set.mem_iUnion, Set.mem_ofPred_eq,
    Set.mem_Ico, mem_icoMultiCube_iff, AddChar.mem_boxInflateSet_iff, AddChar.mem_intCubeIco_iff]
  constructor
  · rintro ⟨⟨b, hb, hz_per⟩, hz_box⟩
    have hex : ∀ i : Fin d, ∃ k : ℤ, (0 ≤ k ∧ k < (M : ℤ)) ∧
        (q : ℝ) * (k : ℝ) ≤ z i - ((b i).val : ℝ) ∧
        z i - ((b i).val : ℝ) < (q : ℝ) * (k : ℝ) + 1 := fun i ↦ by
      obtain ⟨k, hk1, hk2⟩ := Set.mem_iUnion.mp (hz_per i)
      have hb_le : ((b i).val : ℝ) ≤ (q : ℝ) - 1 := by
        have hlt : (b i).val + 1 ≤ q := ZMod.val_lt (b i)
        have hr : ((b i).val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
        linarith
      have hb_nn : (0 : ℝ) ≤ ((b i).val : ℝ) := Nat.cast_nonneg _
      have hz0 := (hz_box i).1
      have hzM := (hz_box i).2
      have hk_nn : 0 ≤ k := by
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
        have hpos_k1 : (0 : ℝ) < (q : ℝ) * ((k + 1 : ℤ) : ℝ) := by
          push_cast; rw [mul_add, mul_one]; linarith [hb_le, hq1]
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℤ) : ℝ) :=
          pos_of_mul_pos_right hpos_k1 hq_pos.le
        have hk1_z : (0 : ℤ) < k + 1 := by exact_mod_cast hk1_pos
        omega
      have hk_lt : k < (M : ℤ) := by
        have hlt_qM : (q : ℝ) * (k : ℝ) < (q : ℝ) * (M : ℝ) := by
          push_cast at hzM; linarith [hb_nn]
        have hlt_r : (k : ℝ) < (M : ℝ) := lt_of_mul_lt_mul_left hlt_qM hq_pos.le
        exact_mod_cast hlt_r
      exact ⟨k, ⟨hk_nn, hk_lt⟩, hk1, hk2⟩
    choose k hk_mem hk_lo hk_hi using hex
    refine ⟨fun i ↦ (q : ℤ) * k i + ((b i).val : ℤ), ⟨k, hk_mem, b, hb, rfl⟩, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    refine mem_unitCubeIco_iff.mpr fun i ↦ ?_
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, zLatticeVec_apply, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, Set.mem_Ico]
    exact ⟨by linarith [hk_lo i], by linarith [hk_hi i]⟩
  · rintro ⟨_, ⟨k, hk_mem, b, hb, rfl⟩, hz_cube⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hz_cube
    have hcube := mem_unitCubeIco_iff.mp hz_cube
    refine ⟨⟨b, hb, fun i ↦ Set.mem_iUnion.mpr ⟨k i, ?_⟩⟩, fun i ↦ ?_⟩
    · have hi := hcube i
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, zLatticeVec_apply, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, Set.mem_Ico] at hi
      exact Set.mem_Ico.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    · have hi := hcube i
      have hki := hk_mem i
      have hb_le : ((b i).val : ℝ) ≤ (q : ℝ) - 1 := by
        have hlt : (b i).val + 1 ≤ q := ZMod.val_lt (b i)
        have hr : ((b i).val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
        linarith
      have hb_nn : (0 : ℝ) ≤ ((b i).val : ℝ) := Nat.cast_nonneg _
      have hk_nn : (0 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hki.1
      have hk_le : (k i : ℝ) ≤ (M : ℝ) - 1 := by
        have hle_z : k i ≤ (M : ℤ) - 1 := by omega
        exact_mod_cast hle_z
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, zLatticeVec_apply, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, Set.mem_Ico] at hi
      constructor
      · linarith [hi.1, mul_nonneg hq_pos.le hk_nn, hb_nn]
      · push_cast
        have hmul_le : (q : ℝ) * (k i : ℝ) ≤ (q : ℝ) * ((M : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hk_le hq_pos.le
        have hmul_le' : (q : ℝ) * (k i : ℝ) ≤ (q : ℝ) * (M : ℝ) - (q : ℝ) := by
          linear_combination hmul_le
        linarith [hi.2, hmul_le']

private lemma pow_sub_pow_le_mul_sub {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ n : ℕ, a ^ n - b ^ n ≤ (n : ℝ) * (a - b) * a ^ (n - 1)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_pow_le_mul_sub hb hba n
    have hdecomp : a ^ (n + 1) - b ^ (n + 1) = (a - b) * a ^ n + b * (a ^ n - b ^ n) := by ring
    have hdiff_nn : 0 ≤ a ^ n - b ^ n := sub_nonneg.mpr (pow_le_pow_left₀ hb hba n)
    have ha_nn : 0 ≤ a := hb.trans hba
    calc a ^ (n + 1) - b ^ (n + 1)
        = (a - b) * a ^ n + b * (a ^ n - b ^ n) := hdecomp
      _ ≤ (a - b) * a ^ n + a * ((n : ℝ) * (a - b) * a ^ (n - 1)) := by
          gcongr
      _ ≤ (a - b) * a ^ n + (n : ℝ) * (a - b) * a ^ n := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at ih ⊢
            have hapow : a * (((m : ℝ) + 1) * (a - b) * a ^ m) =
                ((m : ℝ) + 1) * (a - b) * a ^ (m + 1) := by ring
            linarith [hapow]
      _ = ((n + 1 : ℕ) : ℝ) * (a - b) * a ^ n := by push_cast; ring

private lemma volume_euclidean_Ico_box {d : ℕ} (a b : Fin d → ℝ) :
    volume {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ico (a i) (b i)} =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  have hpre : {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ico (a i) (b i)} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Set.Ico (a i) (b i)) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico]

private lemma measurableSet_euclidean_Ico_box {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ico (a i) (b i)} := by
  have hpre : {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ico (a i) (b i)} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Set.Ico (a i) (b i)) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

private lemma poly_shell_volume_lt_midBox {d q M : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hM_ge : 2 * d * (8 * q) ^ d + 2 ≤ M) :
    ((4 : ℝ) ^ d * ((q * M : ℕ) : ℝ) ^ d / (M : ℝ) ^ d) *
      ((q : ℝ) ^ d * (((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d)) < ((q * M : ℕ) : ℝ) ^ d := by
  let K : ℕ := q * M
  have hM_pos : 0 < M := by omega
  have hM_ge2 : 2 ≤ M := by omega
  have hK_pos : 0 < K := Nat.mul_pos (by omega) hM_pos
  have hM1_nn : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM_ge2
    linarith
  have hp_diff := pow_sub_pow_le_mul_sub hM1_nn (by linarith : (M : ℝ) - 1 ≤ (M : ℝ) + 1) d
  rw [show ((M : ℝ) + 1) - ((M : ℝ) - 1) = 2 by ring] at hp_diff
  have hM_plus_le : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM_ge2
    linarith
  have hpow_le : ((M : ℝ) + 1) ^ (d - 1) ≤ (2 * (M : ℝ)) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity) hM_plus_le (d - 1)
  have hdiff_le : ((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d ≤
      2 * (d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ (d - 1) := by
    have h2pow : (2 : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
    calc ((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d
        ≤ (d : ℝ) * 2 * ((M : ℝ) + 1) ^ (d - 1) := hp_diff
      _ ≤ (d : ℝ) * 2 * (2 * (M : ℝ)) ^ (d - 1) := by gcongr
      _ = 2 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * (M : ℝ) ^ (d - 1) := by rw [mul_pow]; ring
      _ ≤ 2 * (d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ (d - 1) := by gcongr
  have hcoeff_lt : 2 * (d : ℝ) * (8 * (q : ℝ)) ^ d < (M : ℝ) := by
    have hnat : 2 * d * (8 * q) ^ d < M := by omega
    exact_mod_cast hnat
  have hMd_split : (M : ℝ) * (M : ℝ) ^ (d - 1) = (M : ℝ) ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hMd_pos : (0 : ℝ) < (M : ℝ) ^ d := by positivity
  have hKd_pos : (0 : ℝ) < (K : ℝ) ^ d :=
    Nat.cast_pos.mpr (Nat.pow_pos hK_pos) |>.trans_eq (Nat.cast_pow K d)
  have hnum_lt : (4 : ℝ) ^ d * (q : ℝ) ^ d * (((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d) <
      (M : ℝ) ^ d := by
    calc (4 : ℝ) ^ d * (q : ℝ) ^ d * (((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d)
        ≤ (4 : ℝ) ^ d * (q : ℝ) ^ d * (2 * (d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ (d - 1)) := by
          gcongr
      _ = (2 * (d : ℝ) * (8 * (q : ℝ)) ^ d) * (M : ℝ) ^ (d - 1) := by
          rw [mul_pow 8 (q : ℝ) d, show (8 : ℝ) ^ d = (4 : ℝ) ^ d * (2 : ℝ) ^ d by
            rw [← mul_pow]; norm_num]
          ring
      _ < (M : ℝ) * (M : ℝ) ^ (d - 1) := mul_lt_mul_of_pos_right hcoeff_lt (by positivity)
      _ = (M : ℝ) ^ d := hMd_split
  change ((4 : ℝ) ^ d * (K : ℝ) ^ d / (M : ℝ) ^ d) * _ < (K : ℝ) ^ d
  calc ((4 : ℝ) ^ d * (K : ℝ) ^ d / (M : ℝ) ^ d) *
        ((q : ℝ) ^ d * (((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d))
      = ((4 : ℝ) ^ d * (q : ℝ) ^ d * (((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d) / (M : ℝ) ^ d) *
          (K : ℝ) ^ d := by ring
    _ < 1 * (K : ℝ) ^ d := mul_lt_mul_of_pos_right ((div_lt_one hMd_pos).mpr hnum_lt) hKd_pos
    _ = (K : ℝ) ^ d := one_mul _

private lemma exists_interior_point_avoiding_shells {d q M : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q)
    (hM_ge : 2 * d * (8 * q) ^ d + 2 ≤ M) {Ω₀ : Set (Fin d → ZMod q)} (hne₀ : Ω₀.Nonempty)
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hmeasΩ : MeasurableSet (icoMultiCube (AddChar.boxInflateSet q M Ω₀)))
    (hdisj_ae : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      AEDisjoint volume (t₁ +ᵥ icoMultiCube (AddChar.boxInflateSet q M Ω₀))
        (t₂ +ᵥ icoMultiCube (AddChar.boxInflateSet q M Ω₀))) :
    ∃ (F_SN : Finset (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)),
      (∀ t, t ∈ F_SN ↔
        t ∈ T ∩ {t | ∀ i, t i ∈ Set.Ico (0 : ℝ) ((3 * (q * M) : ℕ) : ℝ)}) ∧
      (∀ i, x₀ i ∈ Set.Ico ((q * M : ℕ) : ℝ) (2 * ((q * M : ℕ) : ℝ))) ∧
      x₀ ∉ ⋃ t ∈ F_SN, t +ᵥ
        ({z | ∀ i, z i ∈ Set.Ico (-(q : ℝ)) ((q * M : ℕ) : ℝ)} \
          {z | ∀ i, z i ∈ Set.Ico (0 : ℝ) (((q * M : ℕ) : ℝ) - (q : ℝ))}) := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hΩ₀_fin : Ω₀.Finite := Set.toFinite Ω₀
  let m : ℕ := Ω₀.ncard
  have hm_pos : 1 ≤ m := (Set.ncard_pos hΩ₀_fin).mpr hne₀
  have hM_pos : 0 < M := by omega
  have hM_ge2 : 2 ≤ M := by omega
  let Ω₂o := icoMultiCube (AddChar.boxInflateSet q M Ω₀)
  have hΩ₂o_vol : volume Ω₂o = ((m * M ^ d : ℕ) : ℝ≥0∞) := by
    rw [volume_icoMultiCube (AddChar.finite_boxInflateSet Ω₀), AddChar.ncard_boxInflateSet]
  have hΩ₂o_sub : Ω₂o ⊆
      {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ico (0 : ℝ) ((q * M : ℕ) : ℝ)} := by
    dsimp only [Ω₂o]
    rw [← periodicMultiCube_inter_box_eq_icoMultiCube]
    exact Set.inter_subset_right
  let K : ℕ := q * M
  let N : ℕ := 3 * K
  let boxN : Set (EuclideanSpace ℝ (Fin d)) := {t | ∀ i, t i ∈ Set.Ico (0 : ℝ) (N : ℝ)}
  let box4K : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ∈ Set.Ico (0 : ℝ) ((4 * K : ℕ) : ℝ)}
  let SN : Set (EuclideanSpace ℝ (Fin d)) := T ∩ boxN
  have hvadd_sub_4K : ∀ t ∈ SN, t +ᵥ Ω₂o ⊆ box4K := by
    rintro t ⟨_, htN⟩ z ⟨u, hu, rfl⟩ i
    have hti := htN i
    have hui := hΩ₂o_sub hu i
    simp only [vadd_eq_add, PiLp.add_apply, Set.mem_Ico] at hti hui ⊢
    have hNK : (N : ℝ) + ((q * M : ℕ) : ℝ) = ((4 * K : ℕ) : ℝ) := by
      dsimp only [N, K]; push_cast; ring
    exact ⟨by linarith [hti.1, hui.1], by linarith [hti.2, hui.2, hNK]⟩
  have hfinset_card_le : ∀ F : Finset (EuclideanSpace ℝ (Fin d)),
      (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ SN → F.card * (m * M ^ d) ≤ (4 * K) ^ d := by
    intro F hF
    have hpa : (F : Set (EuclideanSpace ℝ (Fin d))).Pairwise (AEDisjoint volume on (· +ᵥ Ω₂o)) :=
      fun t₁ ht₁ t₂ ht₂ hne ↦ hdisj_ae t₁ (hF ht₁).1 t₂ (hF ht₂).1 hne
    have hmeas_u : ∀ t ∈ F, NullMeasurableSet (t +ᵥ Ω₂o) volume :=
      fun t _ ↦ (hmeasΩ.const_vadd t).nullMeasurableSet
    have hle_vol : ∑ t ∈ F, volume (t +ᵥ Ω₂o) ≤ volume box4K := by
      rw [← measure_biUnion_finset₀ hpa hmeas_u]
      exact measure_mono (Set.iUnion₂_subset fun t ht ↦ hvadd_sub_4K t (hF ht))
    have hvol4K : volume box4K = (((4 * K) ^ d : ℕ) : ℝ≥0∞) := by
      rw [volume_euclidean_Ico_box]
      simp [ENNReal.ofReal_natCast]
    simp_rw [measure_vadd, hΩ₂o_vol] at hle_vol
    rw [Finset.sum_const, nsmul_eq_mul, hvol4K, ← Nat.cast_mul] at hle_vol
    exact Nat.cast_le.mp hle_vol
  have hSN_fin : SN.Finite := by
    by_contra hinf
    have : Infinite SN := Set.infinite_coe_iff.mpr hinf
    obtain ⟨Fsub, hcardF⟩ := Infinite.exists_subset_card_eq SN ((4 * K) ^ d + 1)
    let F : Finset (EuclideanSpace ℝ (Fin d)) :=
      Fsub.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF_sub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ SN := by
      rintro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
    have hbound := hfinset_card_le F hF_sub
    have hFcard : F.card = (4 * K) ^ d + 1 := by simp [F, hcardF]
    rw [hFcard] at hbound
    have hmM_pos : 1 ≤ m * M ^ d := Nat.mul_pos hm_pos (Nat.pow_pos hM_pos)
    nlinarith
  have hSN_card : (hSN_fin.toFinset.card : ℝ) ≤ (4 : ℝ) ^ d * (K : ℝ) ^ d / (M : ℝ) ^ d := by
    have hb := hfinset_card_le hSN_fin.toFinset (by simp)
    have hbR : (hSN_fin.toFinset.card : ℝ) * (M : ℝ) ^ d ≤ (4 : ℝ) ^ d * (K : ℝ) ^ d := by
      have h1 : (hSN_fin.toFinset.card : ℝ) * ((m : ℝ) * (M : ℝ) ^ d) ≤
          ((4 * K : ℕ) : ℝ) ^ d := by
        exact_mod_cast hb
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) ^ d := by positivity
      calc (hSN_fin.toFinset.card : ℝ) * (M : ℝ) ^ d
          ≤ (hSN_fin.toFinset.card : ℝ) * ((m : ℝ) * (M : ℝ) ^ d) := by gcongr; nlinarith
        _ ≤ ((4 * K : ℕ) : ℝ) ^ d := h1
        _ = (4 : ℝ) ^ d * (K : ℝ) ^ d := by push_cast; ring
    exact (le_div_iff₀ (by positivity)).mpr hbR
  let A_out : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ∈ Set.Ico (-(q : ℝ)) (K : ℝ)}
  let A_in : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ∈ Set.Ico (0 : ℝ) ((K : ℝ) - (q : ℝ))}
  let A_shell : Set (EuclideanSpace ℝ (Fin d)) := A_out \ A_in
  have hKin_sub : A_in ⊆ A_out := fun z hz i ↦
    ⟨by linarith [(hz i).1, show (0 : ℝ) ≤ q from Nat.cast_nonneg q],
     by linarith [(hz i).2, show (0 : ℝ) ≤ q from Nat.cast_nonneg q]⟩
  have hKq_nn : (0 : ℝ) ≤ (K : ℝ) - (q : ℝ) := by
    dsimp only [K]; push_cast
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM_ge2
    nlinarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
  have hvol_A : volume A_shell =
      ENNReal.ofReal ((q : ℝ) ^ d * (((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d)) := by
    rw [measure_sdiff hKin_sub (measurableSet_euclidean_Ico_box _ _).nullMeasurableSet]
    · rw [volume_euclidean_Ico_box, volume_euclidean_Ico_box]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_neg_eq_add, sub_zero]
      have h1 : (K : ℝ) + (q : ℝ) = (q : ℝ) * ((M : ℝ) + 1) := by dsimp only [K]; push_cast; ring
      have h2 : (K : ℝ) - (q : ℝ) = (q : ℝ) * ((M : ℝ) - 1) := by dsimp only [K]; push_cast; ring
      have h1_nn : (0 : ℝ) ≤ (q : ℝ) * ((M : ℝ) + 1) := by positivity
      have h2_nn : (0 : ℝ) ≤ (q : ℝ) * ((M : ℝ) - 1) := by linarith [h2, hKq_nn]
      rw [h1, h2, ← ENNReal.ofReal_pow h1_nn, ← ENNReal.ofReal_pow h2_nn,
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; rw [mul_pow, mul_pow, ← mul_sub]
    · rw [volume_euclidean_Ico_box]
      exact ne_of_lt (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
  let midBox : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i, x i ∈ Set.Ico (K : ℝ) (2 * (K : ℝ))}
  have hvol_mid : volume midBox = ENNReal.ofReal ((K : ℝ) ^ d) := by
    rw [volume_euclidean_Ico_box]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show 2 * (K : ℝ) - (K : ℝ) = (K : ℝ) by ring]
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg K)]
  have hpoly_lt := poly_shell_volume_lt_midBox hd (by omega : 1 ≤ q) hM_ge
  have hbad_vol_lt : volume (⋃ t ∈ hSN_fin.toFinset, t +ᵥ A_shell) < volume midBox := by
    have hdiff_nn : 0 ≤ ((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by
        have : (2 : ℝ) ≤ M := by exact_mod_cast hM_ge2
        linarith) (by linarith) d)
    have hA_nn : 0 ≤ (q : ℝ) ^ d * (((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d) :=
      mul_nonneg (by positivity) hdiff_nn
    calc volume (⋃ t ∈ hSN_fin.toFinset, t +ᵥ A_shell)
        ≤ ∑ t ∈ hSN_fin.toFinset, volume (t +ᵥ A_shell) := measure_biUnion_finset_le _ _
      _ = (hSN_fin.toFinset.card : ℝ≥0∞) * volume A_shell := by simp [measure_vadd]
      _ = ENNReal.ofReal ((hSN_fin.toFinset.card : ℝ) *
            ((q : ℝ) ^ d * (((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d))) := by
          rw [hvol_A, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (((4 : ℝ) ^ d * (K : ℝ) ^ d / (M : ℝ) ^ d) *
            ((q : ℝ) ^ d * (((M : ℝ) + 1) ^ d - ((M : ℝ) - 1) ^ d))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hSN_card hA_nn)
      _ < ENNReal.ofReal ((K : ℝ) ^ d) :=
          (ENNReal.ofReal_lt_ofReal_iff (by
            have _hK_pos : 0 < K := Nat.mul_pos (by omega) hM_pos
            positivity)).mpr hpoly_lt
      _ = volume midBox := hvol_mid.symm
  have hnot_sub : ¬ midBox ⊆ ⋃ t ∈ hSN_fin.toFinset, t +ᵥ A_shell :=
    fun hsub ↦ not_le_of_gt hbad_vol_lt (measure_mono hsub)
  obtain ⟨x₀, hx₀_mid, hx₀_not_shell⟩ := Set.not_subset.mp hnot_sub
  exact ⟨hSN_fin.toFinset, x₀, fun t ↦ hSN_fin.mem_toFinset, hx₀_mid, hx₀_not_shell⟩

/-- **Three-scale periodic density obstruction to translational tiling**: for $d \ge 1$, $q \ge 2$,
and any nonempty $\Omega_0 \subseteq (\mathbb{Z}/q\mathbb{Z})^d$ with $|\Omega_0| \nmid q^d$, there
exists $M_0 \in \mathbb{N}$ such that for every $M \ge M_0$:
1. neither `icoMultiCube (boxInflateSet q M Ω₀)` nor `closedMultiCube (boxInflateSet q M Ω₀)` is a
   translational tile of $\mathbb{R}^d$;
2. `boxInflateSet q M Ω₀` does not tile $\mathbb{Z}^d$ by translations. -/
theorem exists_scale_not_tile_of_not_dvd {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q)
    {Ω₀ : Set (Fin d → ZMod q)} (hne₀ : Ω₀.Nonempty) (hndvd : ¬ (Ω₀.ncard ∣ q ^ d)) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀,
      ¬ IsTranslationalTile (icoMultiCube (AddChar.boxInflateSet q M Ω₀)) ∧
      ¬ IsTranslationalTile (closedMultiCube (AddChar.boxInflateSet q M Ω₀)) ∧
      (∀ T : Set (Fin d → ℤ), ¬ AddSubgroup.IsComplement T (AddChar.boxInflateSet q M Ω₀)) := by
  classical
  have : NeZero q := ⟨by omega⟩
  let m : ℕ := Ω₀.ncard
  let M₀ : ℕ := 2 * d * (8 * q) ^ d + 2
  refine ⟨M₀, by dsimp only [M₀]; omega, fun M hM_ge ↦ ?_⟩
  have hM_pos : 0 < M := by dsimp only [M₀] at hM_ge; omega
  suffices hnot_ico : ¬ IsTranslationalTile (icoMultiCube (AddChar.boxInflateSet q M Ω₀)) by
    have hnot_closed : ¬ IsTranslationalTile (closedMultiCube (AddChar.boxInflateSet q M Ω₀)) :=
      fun hc ↦ hnot_ico (hc.congr_ae (measurableSet_icoMultiCube _)
        (icoMultiCube_ae_eq_closedMultiCube _).symm)
    have hnot_int : ∀ T : Set (Fin d → ℤ),
        ¬ AddSubgroup.IsComplement T (AddChar.boxInflateSet q M Ω₀) :=
      fun T hT ↦ hnot_ico (isTranslationalTile_icoMultiCube_of_isComplement
        (AddChar.finite_boxInflateSet Ω₀) (AddChar.nonempty_boxInflateSet hM_pos hne₀) hT)
    exact ⟨hnot_ico, hnot_closed, hnot_int⟩
  intro htile
  obtain ⟨hmeasΩ, _, _, T, _, hdisj_ae, hcov_ae⟩ := isTranslationalTile_iff.mp htile
  let Ω₂o := icoMultiCube (AddChar.boxInflateSet q M Ω₀)
  have hΩ₂o_sub : Ω₂o ⊆
      {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ico (0 : ℝ) ((q * M : ℕ) : ℝ)} := by
    dsimp only [Ω₂o]
    rw [← periodicMultiCube_inter_box_eq_icoMultiCube]
    exact Set.inter_subset_right
  let K : ℕ := q * M
  let N : ℕ := 3 * K
  let boxN : Set (EuclideanSpace ℝ (Fin d)) := {t | ∀ i, t i ∈ Set.Ico (0 : ℝ) (N : ℝ)}
  let SN : Set (EuclideanSpace ℝ (Fin d)) := T ∩ boxN
  let A_out : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ∈ Set.Ico (-(q : ℝ)) (K : ℝ)}
  let A_in : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ∈ Set.Ico (0 : ℝ) ((K : ℝ) - (q : ℝ))}
  let A_shell : Set (EuclideanSpace ℝ (Fin d)) := A_out \ A_in
  obtain ⟨F_SN, x₀, hmem_FSN, hx₀_mid, hx₀_not_shell⟩ :=
    exists_interior_point_avoiding_shells hd hq hM_ge hne₀ hmeasΩ hdisj_ae
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ∈ Set.Ico (x₀ i) (x₀ i + q)}
  have hmeasQ : MeasurableSet Q := measurableSet_euclidean_Ico_box _ _
  have hvolQ : volume Q = ((q ^ d : ℕ) : ℝ≥0∞) := by
    rw [volume_euclidean_Ico_box]
    simp [ENNReal.ofReal_natCast]
  have hmeet_imp : ∀ t ∈ T, ((t +ᵥ Ω₂o) ∩ Q).Nonempty →
      t ∈ SN ∧ Q ⊆ t +ᵥ {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ico (0 : ℝ) (K : ℝ)} := by
    rintro t ht ⟨z, ⟨u, hu, rfl⟩, hzQ⟩
    have ht_boxN : t ∈ boxN := fun i ↦ by
      have hui := hΩ₂o_sub hu i
      have hzi := hzQ i
      have hx0i := hx₀_mid i
      simp only [vadd_eq_add, PiLp.add_apply, Set.mem_Ico] at hui hzi hx0i ⊢
      have hKm : ((q * M : ℕ) : ℝ) = (K : ℝ) := by rfl
      have hqK : (q : ℝ) ≤ (K : ℝ) := by
        dsimp only [K]; push_cast
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
        nlinarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
      have hN3K : (N : ℝ) = 3 * (K : ℝ) := by dsimp only [N]; push_cast; rfl
      exact ⟨by linarith [hui.2, hzi.1, hx0i.1, hKm],
        by linarith [hui.1, hzi.2, hx0i.2, hqK, hN3K]⟩
    have htSN : t ∈ SN := ⟨ht, ht_boxN⟩
    have hx₀_out : x₀ ∈ t +ᵥ A_out := by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem]
      intro i
      have hui := hΩ₂o_sub hu i
      have hzi := hzQ i
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, Set.mem_Ico] at hui hzi ⊢
      have hKm : ((q * M : ℕ) : ℝ) = (K : ℝ) := by rfl
      exact ⟨by linarith [hui.1, hzi.2], by linarith [hui.2, hzi.1, hKm]⟩
    have hx₀_not_A : x₀ ∉ t +ᵥ A_shell := fun hmem ↦
      hx₀_not_shell (Set.mem_iUnion₂.mpr ⟨t, (hmem_FSN t).mpr htSN, hmem⟩)
    have hx₀_in : x₀ ∈ t +ᵥ A_in := by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hx₀_out ⊢
      by_contra hnin
      exact hx₀_not_A (Set.mem_vadd_set_iff_neg_vadd_mem.mpr ⟨hx₀_out, hnin⟩)
    refine ⟨htSN, fun y hyQ ↦ ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hx₀_in ⊢
    intro i
    have hyi := hyQ i
    have hx0_in_i := hx₀_in i
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, Set.mem_Ico] at hyi hx0_in_i ⊢
    exact ⟨by linarith [hyi.1, hx0_in_i.1], by linarith [hyi.2, hx0_in_i.2]⟩
  have hQ_cov : volume (Q \ ⋃ t ∈ F_SN, (t +ᵥ Ω₂o) ∩ Q) = 0 := by
    refine measure_mono_null (t := Set.univ \ ⋃ t ∈ T, t +ᵥ Ω₂o) (fun y ⟨hyQ, hnot⟩ ↦ ?_) hcov_ae
    refine ⟨Set.mem_univ y, fun hyU ↦ hnot ?_⟩
    obtain ⟨t, htT, hyt⟩ := Set.mem_iUnion₂.mp hyU
    have htSN := (hmeet_imp t htT ⟨y, hyt, hyQ⟩).1
    exact Set.mem_iUnion₂.mpr ⟨t, (hmem_FSN t).mpr htSN, hyt, hyQ⟩
  have hQ_union_sub : (⋃ t ∈ F_SN, (t +ᵥ Ω₂o) ∩ Q) ⊆ Q :=
    Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hQ_vol_eq : volume Q = volume (⋃ t ∈ F_SN, (t +ᵥ Ω₂o) ∩ Q) := by
    have hmeas_u : NullMeasurableSet (⋃ t ∈ F_SN, (t +ᵥ Ω₂o) ∩ Q) volume :=
      (F_SN.measurableSet_biUnion fun t _ ↦
        ((hmeasΩ.const_vadd t).inter hmeasQ)).nullMeasurableSet
    have hu_fin : volume (⋃ t ∈ F_SN, (t +ᵥ Ω₂o) ∩ Q) ≠ ⊤ :=
      ne_of_lt ((measure_mono hQ_union_sub).trans_lt
        (by rw [hvolQ]; exact ENNReal.natCast_lt_top _))
    have hs := measure_sdiff hQ_union_sub hmeas_u hu_fin
    rw [hQ_cov] at hs
    exact le_antisymm (tsub_eq_zero_iff_le.mp hs.symm) (measure_mono hQ_union_sub)
  have hpa_Q : (F_SN : Set (EuclideanSpace ℝ (Fin d))).Pairwise
      (AEDisjoint volume on fun t ↦ (t +ᵥ Ω₂o) ∩ Q) := by
    intro t₁ ht₁ t₂ ht₂ hne
    change volume (((t₁ +ᵥ Ω₂o) ∩ Q) ∩ ((t₂ +ᵥ Ω₂o) ∩ Q)) = 0
    refine measure_mono_null (t := (t₁ +ᵥ Ω₂o) ∩ (t₂ +ᵥ Ω₂o))
      (fun y ⟨⟨hy1, _⟩, ⟨hy2, _⟩⟩ ↦ ⟨hy1, hy2⟩)
      (hdisj_ae t₁ ((hmem_FSN t₁).mp ht₁).1 t₂ ((hmem_FSN t₂).mp ht₂).1 hne)
  have hnm_Q : ∀ t ∈ F_SN, NullMeasurableSet ((t +ᵥ Ω₂o) ∩ Q) volume :=
    fun t _ ↦ ((hmeasΩ.const_vadd t).inter hmeasQ).nullMeasurableSet
  rw [measure_biUnion_finset₀ hpa_Q hnm_Q] at hQ_vol_eq
  let S_pos := F_SN.filter fun t ↦ ((t +ᵥ Ω₂o) ∩ Q).Nonempty
  have hterm_vol : ∀ t ∈ F_SN,
      volume ((t +ᵥ Ω₂o) ∩ Q) = if ((t +ᵥ Ω₂o) ∩ Q).Nonempty then (m : ℝ≥0∞) else 0 := by
    intro t ht
    by_cases hne_inter : ((t +ᵥ Ω₂o) ∩ Q).Nonempty
    · simp only [hne_inter, ↓reduceIte]
      have hQ_sub := (hmeet_imp t ((hmem_FSN t).mp ht).1 hne_inter).2
      have hinter_eq : (t +ᵥ Ω₂o) ∩ Q = (t +ᵥ periodicMultiCube q Ω₀) ∩ Q := by
        ext y
        simp only [Set.mem_inter_iff]
        refine ⟨fun ⟨hyt, hyQ⟩ ↦ ⟨?_, hyQ⟩, fun ⟨hyt, hyQ⟩ ↦ ⟨?_, hyQ⟩⟩
        · rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hyt ⊢
          have hsub_per : Ω₂o ⊆ periodicMultiCube q Ω₀ := by
            dsimp only [Ω₂o]
            rw [← periodicMultiCube_inter_box_eq_icoMultiCube]
            exact Set.inter_subset_left
          exact hsub_per hyt
        · have hyK := hQ_sub hyQ
          rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hyt hyK ⊢
          change (-t) +ᵥ y ∈ icoMultiCube (AddChar.boxInflateSet q M Ω₀)
          rw [← periodicMultiCube_inter_box_eq_icoMultiCube]
          exact ⟨hyt, hyK⟩
      rw [hinter_eq, volume_vadd_periodicMultiCube_inter_box (by omega) Ω₀ t x₀]
    · simp only [hne_inter, ↓reduceIte]
      rw [Set.not_nonempty_iff_eq_empty.mp hne_inter, measure_empty]
  rw [Finset.sum_congr rfl hterm_vol, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    hvolQ, ← Nat.cast_mul] at hQ_vol_eq
  have hdvd : m ∣ q ^ d := ⟨S_pos.card,
    (Nat.cast_inj (R := ℝ≥0∞).mp hQ_vol_eq).trans (Nat.mul_comm _ _)⟩
  exact hndvd hdvd

/-- **Finite-torus non-divisible spectral criterion**: if $(\mathbb{Z}/q\mathbb{Z})^d$ ($d \ge 1$,
$q \ge 2$) admits a discrete spectral set $\Omega_0$ whose cardinality $|\Omega_0|$ does not divide
$q^d$, then:
1. there exists a discrete spectral pair $(\Omega_1, \Lambda_1)$ on $\mathbb{Z}^d$ such that
   $\Omega_1$ does not tile $\mathbb{Z}^d$ by translations;
2. there exist a compact set $\Omega_2 \subseteq \mathbb{R}^d$ of positive finite Lebesgue measure
   and $\Lambda_2 \subseteq \mathbb{R}^d$ such that `L^2(Ω₂)` admits an orthonormal `HilbertBasis`
   of normalized exponentials, `IsSpectralSet Ω₂` holds, and `¬ IsTranslationalTile Ω₂`. -/
theorem exists_compact_spectral_nonTile_of_zmod_spectral_not_dvd {d q : ℕ} (hd : 1 ≤ d)
    (hq : 2 ≤ q) {Ω₀ : Set (Fin d → ZMod q)} (hspec₀ : AddChar.IsDiscreteSpectralSet Ω₀)
    (hndvd : ¬ (Ω₀.ncard ∣ q ^ d)) :
    (∃ (Ω₁ : Set (Fin d → ℤ)) (Λ₁ : Set (Fin d → _root_.AddCircle (1 : ℝ))),
      AddChar.IsDiscreteSpectralPair Ω₁ (AddCircle.piIntCircleAddChar '' Λ₁) ∧
      ∀ T : Set (Fin d → ℤ), ¬ AddSubgroup.IsComplement T Ω₁) ∧
    (∃ (Ω₂ Λ₂ : Set (EuclideanSpace ℝ (Fin d))) (hfin : volume Ω₂ ≠ ⊤),
      IsCompact Ω₂ ∧ MeasurableSet Ω₂ ∧ 0 < volume Ω₂ ∧
      IsSpectralSet Ω₂ ∧ ¬ IsTranslationalTile Ω₂ ∧
      ∃ b : HilbertBasis Λ₂ ℂ (Lp ℂ 2 (volume.restrict Ω₂)),
        ∀ η : Λ₂, b η = (((volume.real Ω₂).sqrt : ℂ)⁻¹) • expBasisLp Ω₂ hfin η.1) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨Λ_char, hpair_char⟩ := AddChar.isDiscreteSpectralSet_iff.mp hspec₀
  have hsurj : Surjective (PaperLib.ZMod.piCircleAddChar :
      (Fin d → ZMod q) → _root_.AddChar (Fin d → ZMod q) Circle) :=
    PaperLib.ZMod.piCircleAddChar_surjective
  let Λ₀ : Set (Fin d → ZMod q) := PaperLib.ZMod.piCircleAddChar ⁻¹' Λ_char
  have himg_Λ₀ : PaperLib.ZMod.piCircleAddChar '' Λ₀ = Λ_char :=
    Set.image_preimage_eq Λ_char hsurj
  have hpair₀ : AddChar.IsDiscreteSpectralPair Ω₀ (PaperLib.ZMod.piCircleAddChar '' Λ₀) := by
    rwa [himg_Λ₀]
  obtain ⟨M₀, hM₀_pos, hM₀_spec⟩ :=
    exists_scale_not_tile_of_not_dvd hd hq hpair_char.nonempty hndvd
  obtain ⟨_, hnot_closed, hnot_int⟩ := hM₀_spec M₀ le_rfl
  have hpair₁ := AddChar.isDiscreteSpectralPair_boxInflateSet hM₀_pos hpair₀
  obtain ⟨hspec₂, hfin₂, b₂, hb₂⟩ := isSpectralSet_and_hilbertBasis_closedMultiCube hpair₁
  refine ⟨⟨_, _, hpair₁, hnot_int⟩,
    ⟨_, _, hfin₂, isCompact_closedMultiCube (AddChar.finite_boxInflateSet Ω₀),
      hspec₂.measurableSet, hspec₂.volume_pos, hspec₂, hnot_closed, b₂, hb₂⟩⟩

/-- **Refutation of `MeasureTheory.FugledeConjecture` from a finite-torus spectral non-tile**:
if $(\mathbb{Z}/q\mathbb{Z})^d$ ($d \ge 1$, $q \ge 2$) admits a discrete spectral set $\Omega_0$
with $|\Omega_0| \nmid q^d$, then `¬ MeasureTheory.FugledeConjecture d`. -/
theorem not_fugledeConjecture_of_zmod_spectral_not_dvd {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q)
    {Ω₀ : Set (Fin d → ZMod q)} (hspec₀ : AddChar.IsDiscreteSpectralSet Ω₀)
    (hndvd : ¬ (Ω₀.ncard ∣ q ^ d)) :
    ¬ FugledeConjecture d := by
  intro hfug
  obtain ⟨_, Ω₂, _, _, _, _, _, hspec₂, hnot_tile₂, _⟩ :=
    exists_compact_spectral_nonTile_of_zmod_spectral_not_dvd hd hq hspec₀ hndvd
  exact hnot_tile₂ ((fugledeConjecture_iff_isSpectralSet d).mp hfug Ω₂ |>.mp hspec₂)

/-- Concrete positive witness on $d = 1, q = 3$: the full set `Set.univ` on `Fin 1 → ZMod 3`
inflates at scale $M = 1$ to a compact spectral translational tile of $\mathbb{R}^1$. -/
theorem exists_compact_isSpectralSet_and_isTranslationalTile_finOne :
    ∃ Ω₂ : Set (EuclideanSpace ℝ (Fin 1)),
      IsCompact Ω₂ ∧ IsSpectralSet Ω₂ ∧ IsTranslationalTile Ω₂ := by
  let Ω₁ := AddChar.boxInflateSet 3 1 (Set.univ : Set (Fin 1 → ZMod 3))
  have hpair₀ : AddChar.IsDiscreteSpectralPair (Set.univ : Set (Fin 1 → ZMod 3))
      (PaperLib.ZMod.piCircleAddChar '' Set.univ) := by
    simpa using PaperLib.ZMod.isDiscreteSpectralPair_univ_pi (ι := Fin 1) (q := 3)
  have hpair₁ := AddChar.isDiscreteSpectralPair_boxInflateSet (by omega : 0 < 1) hpair₀
  obtain ⟨hspec₂, _⟩ := isSpectralSet_and_hilbertBasis_closedMultiCube hpair₁
  have hΩ₁_eq : Ω₁ = AddChar.intCubeIco 1 3 := by
    ext x
    simp only [Ω₁, AddChar.mem_boxInflateSet_iff, AddChar.mem_intCubeIco_iff, Set.mem_univ,
      true_and]
    constructor
    · rintro ⟨k, hk, x₀, rfl⟩ j
      have h0 := hk j
      have hv : (x₀ j).val < 3 := _root_.ZMod.val_lt _
      have hk0 : k j = 0 := by omega
      dsimp only
      rw [hk0]; constructor <;> omega
    · intro hx
      have hx0 := hx 0
      obtain ⟨m, hm3, hxm⟩ : ∃ m : ℕ, m < 3 ∧ x 0 = m :=
        ⟨(x 0).natAbs, by omega, by omega⟩
      refine ⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩, fun _ ↦ (m : _root_.ZMod 3), ?_⟩
      ext j
      fin_cases j
      simp [hxm, Nat.mod_eq_of_lt hm3]
  have hcomp₁ : AddSubgroup.IsComplement {t : Fin 1 → ℤ | 3 ∣ t 0} Ω₁ := by
    rw [hΩ₁_eq, _root_.AddSubgroup.isComplement_iff_existsUnique]
    intro g
    refine ⟨(⟨fun _ ↦ 3 * (g 0 / 3), ⟨g 0 / 3, rfl⟩⟩,
        ⟨fun _ ↦ g 0 % 3, AddChar.mem_intCubeIco_iff.mpr fun j ↦ by
          fin_cases j; dsimp
          exact ⟨by omega, by omega⟩⟩),
      ?_, ?_⟩
    · ext j; fin_cases j; dsimp; omega
    · rintro ⟨⟨t, m, hm⟩, ⟨u, hu⟩⟩ htu
      have hg0 : t 0 + u 0 = g 0 := congrFun htu 0
      have hu0 := (AddChar.mem_intCubeIco_iff.mp hu) 0
      refine Prod.ext
        (Subtype.ext (funext fun j ↦ by fin_cases j; dsimp at *; omega))
        (Subtype.ext (funext fun j ↦ by fin_cases j; dsimp at *; omega))
  have htile₂ := isTranslationalTile_closedMultiCube_of_isComplement
    (AddChar.finite_boxInflateSet _)
    (AddChar.nonempty_boxInflateSet (by omega) Set.univ_nonempty) hcomp₁
  exact ⟨closedMultiCube Ω₁, isCompact_closedMultiCube (AddChar.finite_boxInflateSet _),
    hspec₂, htile₂⟩

/-- Concrete negative witness on $d = 1, q = 3$: inflating `{0, 1}` (`2 ∤ 3`) yields a compact
multi-cube of positive finite volume that fails to tile $\mathbb{R}^1$ by translations. -/
theorem exists_compact_multiCube_not_isTranslationalTile_finOne :
    ∃ Ω₂ : Set (EuclideanSpace ℝ (Fin 1)),
      IsCompact Ω₂ ∧ 0 < volume Ω₂ ∧ volume Ω₂ < ⊤ ∧ ¬ IsTranslationalTile Ω₂ := by
  let Ω₀ : Set (Fin 1 → _root_.ZMod 3) := {0, fun _ ↦ 1}
  have hne₀ : Ω₀.Nonempty := ⟨0, by simp [Ω₀]⟩
  have hne01 : (0 : Fin 1 → _root_.ZMod 3) ≠ (fun _ ↦ 1) := by
    intro h; have h0 := congrFun h 0; exact zero_ne_one h0
  have hnc₀ : Ω₀.ncard = 2 := Set.ncard_pair hne01
  have hndvd : ¬ (Ω₀.ncard ∣ 3 ^ 1) := by rw [hnc₀]; decide
  obtain ⟨M, hM, hspec⟩ := exists_scale_not_tile_of_not_dvd le_rfl (by omega) hne₀ hndvd
  obtain ⟨_, hnot_closed, _⟩ := hspec M le_rfl
  let Ω₁ := AddChar.boxInflateSet 3 M Ω₀
  have hfin₁ := AddChar.finite_boxInflateSet Ω₀ (M := M)
  have hne₁ := AddChar.nonempty_boxInflateSet hM hne₀
  refine ⟨closedMultiCube Ω₁, isCompact_closedMultiCube hfin₁, ?_, ?_, hnot_closed⟩
  · rw [volume_closedMultiCube hfin₁]
    exact Nat.cast_pos.mpr ((Set.ncard_pos hfin₁).mpr hne₁)
  · rw [volume_closedMultiCube hfin₁]
    exact ENNReal.natCast_lt_top _

end NonTilingObstruction

end PaperLib.MeasureTheory
