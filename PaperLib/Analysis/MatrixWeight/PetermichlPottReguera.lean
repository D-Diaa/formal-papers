module

public import PaperLib.Analysis.MatrixWeight.CarlesonEmbedding

import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Petermichl--Pott--Reguera Matrix-Weighted Dyadic Maximal Theorem

Proves the unconditional $L^2_W(\mathbb{R}^d) \to L^2(\mathbb{R})$ boundedness of the
matrix-weighted dyadic maximal operator $M_W$ (Petermichl--Pott--Reguera, with no $A_2$ assumption
on $W$) over both the full-line dyadic lattice `MeasureTheory.DyadicInterval`
($\mathcal{D}(\mathbb{R})$) and the unit-interval dyadic lattice `MeasureTheory.UnitDyadic`
($\mathcal{D}([0, 1))$), with operator norm bounded solely in terms of the dimension $d$.

The proof linearizes each finite exhaustion `matrixDyadicMaximalFullTrunc n W f` by partitioning
$\bigcup_{I \in \mathcal{F}_n} I$ into pairwise-disjoint measurable tie-breaking sets
$E_I \subseteq I$ selecting the minimum-`equivNat` maximizing interval, sets
$A_I = \langle W \rangle_I^{-1} (\int_{E_I} W) \langle W \rangle_I^{-1}$, verifies the Carleson
testing condition with constant $c_1 = 1$, and applies the finite Culiuc--Treil matrix Carleson
embedding inequality.

## Main declarations

* `MeasureTheory.matrixDyadicMaximalDimConstSq`: explicit `ℝ≥0` squared-norm constant
  `max(1, 4 e^2 d^2)`.
* `MeasureTheory.hasMatrixDyadicMaximalBoundFull_of_isMatrixWeight`:
  `IsMatrixWeight W → HasMatrixDyadicMaximalBoundFull W (matrixDyadicMaximalDimConstSq d)`.
* `MeasureTheory.isMatrixDyadicMaximalBoundedFull_of_isMatrixWeight`:
  `IsMatrixWeight W → IsMatrixDyadicMaximalBoundedFull W`.
* `MeasureTheory.hasMatrixDyadicMaximalBoundOn_of_isMatrixWeightOn`:
  `IsMatrixWeightOn (Set.Ico 0 1) W →
    HasMatrixDyadicMaximalBoundOn W (matrixDyadicMaximalDimConstSq d)`.
* `MeasureTheory.isMatrixDyadicMaximalBounded_of_isMatrixWeightOn`:
  `IsMatrixWeightOn (Set.Ico 0 1) W → IsMatrixDyadicMaximalBounded W`.
* `MeasureTheory.matrixDyadicMaximal_ppr_fin_two_witness`: nontrivial `Fin 2` witness and
  sharpness counterexamples.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  NNReal RealInnerProductSpace

namespace MeasureTheory

section PetermichlPottReguera

variable {d : ℕ}

/-- Explicit `ℝ≥0` squared-norm dimensional constant `⟨matrixCarlesonDimConst d, ...⟩` in the
Petermichl--Pott--Reguera matrix dyadic maximal theorem. -/
noncomputable def matrixDyadicMaximalDimConstSq (d : ℕ) : ℝ≥0 :=
  ⟨matrixCarlesonDimConst d, (matrixCarlesonDimConst_pos d).le⟩

@[simp, grind =] theorem coe_matrixDyadicMaximalDimConstSq (d : ℕ) :
    (matrixDyadicMaximalDimConstSq d : ℝ) = matrixCarlesonDimConst d := rfl

theorem matrixDyadicMaximalDimConstSq_pos (d : ℕ) : 0 < matrixDyadicMaximalDimConstSq d :=
  matrixCarlesonDimConst_pos d

private noncomputable def dyadicMaximalTerm (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (I : DyadicInterval) (x : ℝ) : ℝ≥0∞ :=
  by classical exact
    if x ∈ I.toSet then
      ENNReal.ofReal (Matrix.weightedNorm (W x)
        ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
          (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume)))
    else 0

private noncomputable def dyadicTieBreakSet (n : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (I : DyadicInterval) : Set ℝ :=
  if I ∈ DyadicInterval.finiteSet n then
    {x ∈ I.toSet | matrixDyadicMaximalFullTrunc n W f x = dyadicMaximalTerm W f I x ∧
      ∀ J ∈ DyadicInterval.finiteSet n, J.equivNat < I.equivNat → x ∈ J.toSet →
        dyadicMaximalTerm W f J x < matrixDyadicMaximalFullTrunc n W f x}
  else ∅

private lemma dyadicTieBreakSet_partition (n : ℕ) {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hWm : Measurable W) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    let F := DyadicInterval.finiteSet n
    let E := dyadicTieBreakSet n W f
    (∀ I, E I ⊆ I.toSet) ∧
      (∀ I, MeasurableSet (E I)) ∧
      Set.PairwiseDisjoint (F : Set DyadicInterval) E ∧
      (⋃ I ∈ F, E I) = (⋃ I ∈ F, I.toSet) ∧
      (∀ x, x ∉ (⋃ I ∈ F, I.toSet) → matrixDyadicMaximalFullTrunc n W f x = 0) ∧
      (∀ I ∈ F, ∀ x ∈ E I,
        matrixDyadicMaximalFullTrunc n W f x =
          ENNReal.ofReal (Matrix.weightedNorm (W x)
            ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
              (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume)))) := by
  classical
  intro F E
  have hterm_meas (I : DyadicInterval) : Measurable (dyadicMaximalTerm W f I) := by
    change Measurable (fun x ↦ if x ∈ I.toSet then _ else 0)
    exact (ENNReal.measurable_ofReal.comp
      (Matrix.measurable_weightedNorm hWm measurable_const)).piecewise
      I.measurableSet_toSet measurable_const
  have htrunc_eq_sup (x : ℝ) :
      matrixDyadicMaximalFullTrunc n W f x = F.sup (fun I ↦ dyadicMaximalTerm W f I x) := by
    rw [matrixDyadicMaximalFullTrunc_def, Finset.sup_eq_iSup]
    refine iSup_congr fun I ↦ ?_
    by_cases hIF : I ∈ F
    · rw [iSup_pos hIF, iSup_pos hIF]
      dsimp only [dyadicMaximalTerm]
      by_cases hx : x ∈ I.toSet
      · rw [iSup_pos hx, ite_eq_left hx]
      · rw [iSup_neg hx, ite_eq_right hx]; rfl
    · rw [iSup_neg hIF, iSup_neg hIF]
  have hE_sub (I : DyadicInterval) : E I ⊆ I.toSet := by
    dsimp only [E, dyadicTieBreakSet]; split_ifs with hIF
    · exact fun _ hx ↦ hx.1
    · exact Set.empty_subset _
  have hE_meas (I : DyadicInterval) : MeasurableSet (E I) := by
    dsimp only [E, dyadicTieBreakSet]; split_ifs with hIF
    · have hM := measurable_matrixDyadicMaximalFullTrunc n hWm f
      have h1 : MeasurableSet {x | matrixDyadicMaximalFullTrunc n W f x =
          dyadicMaximalTerm W f I x} := measurableSet_eq_fun hM (hterm_meas I)
      have h2 : MeasurableSet {x | ∀ J ∈ F, J.equivNat < I.equivNat → x ∈ J.toSet →
          dyadicMaximalTerm W f J x < matrixDyadicMaximalFullTrunc n W f x} := by
        have hEq : {x | ∀ J ∈ F, J.equivNat < I.equivNat → x ∈ J.toSet →
            dyadicMaximalTerm W f J x < matrixDyadicMaximalFullTrunc n W f x} =
            ⋂ J ∈ F.filter (fun J ↦ J.equivNat < I.equivNat),
              (J.toSetᶜ ∪ {x | dyadicMaximalTerm W f J x <
                matrixDyadicMaximalFullTrunc n W f x}) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Set.mem_union,
            Set.mem_compl_iff]
          exact ⟨fun h J ⟨hJF, hlt⟩ ↦ by
              by_cases hxJ : x ∈ J.toSet
              · exact Or.inr (h J hJF hlt hxJ)
              · exact Or.inl hxJ,
            fun h J hJF hlt hxJ ↦ (h J ⟨hJF, hlt⟩).resolve_left (not_not.mpr hxJ)⟩
        rw [hEq]
        exact Finset.measurableSet_biInter _ fun J _ ↦
          J.measurableSet_toSet.compl.union (measurableSet_lt (hterm_meas J) hM)
      exact I.measurableSet_toSet.inter (h1.inter h2)
    · exact MeasurableSet.empty
  have hE_disj : Set.PairwiseDisjoint (F : Set DyadicInterval) E :=
    fun I hI J hJ hne ↦ Set.disjoint_left.mpr fun x hxI hxJ ↦ by
      have hIF : I ∈ F := Finset.mem_coe.mp hI
      have hJF : J ∈ F := Finset.mem_coe.mp hJ
      dsimp only [E, dyadicTieBreakSet] at hxI hxJ
      rw [ite_eq_left hIF] at hxI; rw [ite_eq_left hJF] at hxJ
      rcases lt_trichotomy I.equivNat J.equivNat with hlt | hEq | hgt
      · have := hxJ.2.2 I hIF hlt hxI.1; rw [← hxI.2.1] at this; exact lt_irrefl _ this
      · exact hne (DyadicInterval.equivNat.injective hEq)
      · have := hxI.2.2 J hJF hgt hxJ.1; rw [← hxJ.2.1] at this; exact lt_irrefl _ this
  have hS_cover : ∀ x, (∃ I ∈ F, x ∈ I.toSet) → ∃ I ∈ F, x ∈ E I := fun x ⟨I₀, hI₀F, hxI₀⟩ ↦ by
    let M := matrixDyadicMaximalFullTrunc n W f x
    have hG_ne : (F.filter fun I ↦ x ∈ I.toSet ∧ M = dyadicMaximalTerm W f I x).Nonempty := by
      by_cases hM0 : M = 0
      · refine ⟨I₀, Finset.mem_filter.mpr ⟨hI₀F, hxI₀, ?_⟩⟩
        have hle : dyadicMaximalTerm W f I₀ x ≤ M := by
          dsimp only [M]; rw [htrunc_eq_sup]
          exact Finset.le_sup (f := fun I ↦ dyadicMaximalTerm W f I x) hI₀F
        rw [hM0] at hle ⊢; exact (nonpos_iff_eq_zero.mp hle).symm
      · obtain ⟨I₁, hI₁F, hsup_eq⟩ :=
          Finset.exists_mem_eq_sup F ⟨I₀, hI₀F⟩ (fun I ↦ dyadicMaximalTerm W f I x)
        have hMx : M = dyadicMaximalTerm W f I₁ x := by dsimp only [M]; rwa [htrunc_eq_sup]
        have hxI₁ : x ∈ I₁.toSet := by
          by_contra hx_not
          have ht0 : dyadicMaximalTerm W f I₁ x = 0 := by
            dsimp only [dyadicMaximalTerm]; rw [ite_eq_right hx_not]
          exact hM0 (hMx.trans ht0)
        exact ⟨I₁, Finset.mem_filter.mpr ⟨hI₁F, hxI₁, hMx⟩⟩
    obtain ⟨I_min, hI_min, hmin_le⟩ := Finset.exists_min_image _ DyadicInterval.equivNat hG_ne
    obtain ⟨hIF, hxI, hMeq⟩ := Finset.mem_filter.mp hI_min
    refine ⟨I_min, hIF, ?_⟩
    dsimp only [E, dyadicTieBreakSet]; rw [ite_eq_left hIF]
    refine ⟨hxI, hMeq, fun J hJF hlt hxJ ↦ ?_⟩
    have hle : dyadicMaximalTerm W f J x ≤ M := by
      dsimp only [M]; rw [htrunc_eq_sup]
      exact Finset.le_sup (f := fun I ↦ dyadicMaximalTerm W f I x) hJF
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    exact not_le_of_gt hlt (hmin_le J (Finset.mem_filter.mpr ⟨hJF, hxJ, hEq.symm⟩))
  have hS_union : (⋃ I ∈ F, E I) = ⋃ I ∈ F, I.toSet := by
    ext x; simp only [Set.mem_iUnion₂, exists_prop]
    exact ⟨fun ⟨I, hIF, hxE⟩ ↦ ⟨I, hIF, hE_sub I hxE⟩, hS_cover x⟩
  have hzero_out (x : ℝ) (hx : x ∉ ⋃ I ∈ F, I.toSet) :
      matrixDyadicMaximalFullTrunc n W f x = 0 := by
    rw [htrunc_eq_sup]
    refine nonpos_iff_eq_zero.mp (Finset.sup_le fun I hIF ↦ ?_)
    have hx_not : x ∉ I.toSet := fun hxI ↦ hx (Set.mem_iUnion₂.mpr ⟨I, hIF, hxI⟩)
    dsimp only [dyadicMaximalTerm]; rw [ite_eq_right hx_not]
  have hval_on (I : DyadicInterval) (hIF : I ∈ F) (x : ℝ) (hxE : x ∈ E I) :
      matrixDyadicMaximalFullTrunc n W f x =
        ENNReal.ofReal (Matrix.weightedNorm (W x)
          ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
            (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume))) := by
    have hxI : x ∈ I.toSet := hE_sub I hxE
    dsimp only [E, dyadicTieBreakSet] at hxE
    rw [ite_eq_left hIF] at hxE
    rw [hxE.2.1]; dsimp only [dyadicMaximalTerm]; rw [ite_eq_left hxI]
  exact ⟨hE_sub, hE_meas, hE_disj, hS_union, hzero_out, hval_on⟩

private lemma lintegral_sq_matrixDyadicMaximalFullTrunc_le (n : ℕ)
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeight W)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : MemMatrixWeightedL2 W f) :
    ∫⁻ x, (matrixDyadicMaximalFullTrunc n W f x) ^ 2 ∂volume ≤
      (matrixDyadicMaximalDimConstSq d : ℝ≥0∞) * matrixWeightedL2ENormSq W f := by
  let F := DyadicInterval.finiteSet n
  let E := dyadicTieBreakSet n W f
  obtain ⟨hE_sub, hE_meas, hE_disj, hS_union, htrunc_zero_outside, hval_on⟩ :=
    dyadicTieBreakSet_partition n hW.1 f
  let avgW : DyadicInterval → Matrix (Fin d) (Fin d) ℝ := fun I ↦ ⨍ y in I.toSet, W y ∂volume
  let v : DyadicInterval → EuclideanSpace ℝ (Fin d) :=
    fun I ↦ ⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume
  let u : DyadicInterval → EuclideanSpace ℝ (Fin d) := fun I ↦ (avgW I)⁻¹.toEuclideanLin (v I)
  have havgW_pd (I : DyadicInterval) : (avgW I).PosDef :=
    let hWI := hW.isMatrixWeightOn_dyadicInterval I
    Matrix.posDef_setAverage hWI.2.1 I.volume_toSet_pos I.volume_toSet_ne_top hWI.2.2
  let intW : DyadicInterval → Matrix (Fin d) (Fin d) ℝ := fun I ↦ ∫ x in E I, W x ∂volume
  let A_lin : DyadicInterval → Matrix (Fin d) (Fin d) ℝ :=
    fun I ↦ if I ∈ F then (avgW I)⁻¹ * intW I * (avgW I)⁻¹ else 0
  have hintW_psd (I : DyadicInterval) : (intW I).PosSemidef :=
    Matrix.posSemidef_setIntegral
      ((hW.isMatrixWeightOn_dyadicInterval I).2.1.mono_set (hE_sub I))
      fun x _ ↦ (hW.2.2 x).posSemidef
  have hA_psd (I : DyadicInterval) (hIF : I ∈ F) : (A_lin I).PosSemidef := by
    dsimp only [A_lin]; rw [ite_eq_left hIF]
    simpa only [(havgW_pd I).inv.isHermitian.eq] using
      (hintW_psd I).conjTranspose_mul_mul_same (avgW I)⁻¹
  have hconj_eq (I : DyadicInterval) (hIF : I ∈ F) :
      avgW I * A_lin I * avgW I = intW I := by
    dsimp only [A_lin]; rw [ite_eq_left hIF]
    have hdetI : IsUnit (avgW I).det := isUnit_iff_ne_zero.mpr (havgW_pd I).det_pos.ne'
    have hMM : avgW I * (avgW I)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetI
    have hMM' : (avgW I)⁻¹ * avgW I = 1 := Matrix.nonsing_inv_mul _ hdetI
    calc avgW I * ((avgW I)⁻¹ * intW I * (avgW I)⁻¹) * avgW I
        = (avgW I * (avgW I)⁻¹) * intW I * ((avgW I)⁻¹ * avgW I) := by
          simp only [Matrix.mul_assoc]
      _ = intW I := by rw [hMM, hMM', Matrix.one_mul, Matrix.mul_one]
  have htest1 (K : DyadicInterval) :
      K.length⁻¹ • ∑ I ∈ F with I.toSet ⊆ K.toSet, avgW I * A_lin I * avgW I ≤
        (1 : ℝ) • avgW K := by
    rw [one_smul]
    let FK := F.filter fun I ↦ I.toSet ⊆ K.toSet
    have hsum_int : ∑ I ∈ FK, avgW I * A_lin I * avgW I =
        ∫ x in ⋃ I ∈ FK, E I, W x ∂volume := by
      have hFK_disj : Set.PairwiseDisjoint (FK : Set DyadicInterval) E :=
        hE_disj.subset fun _ hI ↦ (Finset.mem_filter.mp hI).1
      rw [integral_biUnion_finset FK (fun I _ ↦ hE_meas I) hFK_disj fun I hI ↦
        (hW.isMatrixWeightOn_dyadicInterval K).2.1.mono_set
          ((hE_sub I).trans (Finset.mem_filter.mp hI).2)]
      exact Finset.sum_congr rfl fun I hI ↦ hconj_eq I (Finset.mem_filter.mp hI).1
    rw [hsum_int]
    have hsub_K : (⋃ I ∈ FK, E I) ⊆ K.toSet := fun x hx ↦ by
      obtain ⟨I, hI, hxE⟩ := Set.mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hI).2 (hE_sub I hxE)
    have hmeas_U : MeasurableSet (⋃ I ∈ FK, E I) :=
      Finset.measurableSet_biUnion _ fun I _ ↦ hE_meas I
    have hWK := hW.isMatrixWeightOn_dyadicInterval K
    have hint_le : (∫ x in ⋃ I ∈ FK, E I, W x ∂volume) ≤ ∫ x in K.toSet, W x ∂volume := by
      have hsplit : ∫ x in K.toSet, W x ∂volume =
          (∫ x in ⋃ I ∈ FK, E I, W x ∂volume) +
            ∫ x in K.toSet \ ⋃ I ∈ FK, E I, W x ∂volume := by
        rw [← setIntegral_union disjoint_sdiff_self_right
          (K.measurableSet_toSet.diff hmeas_U) (hWK.2.1.mono_set hsub_K)
          (hWK.2.1.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hsub_K]
      rw [hsplit, Matrix.le_iff, add_sub_cancel_left]
      exact Matrix.posSemidef_setIntegral (hWK.2.1.mono_set Set.sdiff_subset)
        fun x _ ↦ (hW.2.2 x).posSemidef
    have hsmul : K.length⁻¹ • ∫ x in ⋃ I ∈ FK, E I, W x ∂volume ≤
        K.length⁻¹ • ∫ x in K.toSet, W x ∂volume := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hint_le).smul (inv_nonneg.mpr K.length_pos.le)
    dsimp only [avgW]
    rwa [← K.volume_real_toSet, ← setAverage_eq, K.volume_real_toSet] at hsmul
  have hlint_eq : ∫⁻ x, (matrixDyadicMaximalFullTrunc n W f x) ^ 2 ∂volume =
      ENNReal.ofReal (∑ I ∈ F, ‖(CFC.sqrt (A_lin I)).toEuclideanLin (v I)‖ ^ 2) := by
    have hmeas_S : MeasurableSet (⋃ I ∈ F, I.toSet) :=
      Finset.measurableSet_biUnion _ fun I _ ↦ I.measurableSet_toSet
    have hcompl0 : ∫⁻ x in (⋃ I ∈ F, I.toSet)ᶜ,
        (matrixDyadicMaximalFullTrunc n W f x) ^ 2 ∂volume = 0 :=
      (setLIntegral_congr_fun hmeas_S.compl (g := fun _ ↦ 0) fun x hx ↦ by
        simp [htrunc_zero_outside x hx]).trans (by simp)
    have htot : ∫⁻ x, (matrixDyadicMaximalFullTrunc n W f x) ^ 2 ∂volume =
        ∫⁻ x in ⋃ I ∈ F, E I, (matrixDyadicMaximalFullTrunc n W f x) ^ 2 ∂volume := by
      rw [← lintegral_add_compl _ hmeas_S, hcompl0, add_zero, hS_union]
    rw [htot, lintegral_biUnion_finset hE_disj fun I _ ↦ hE_meas I,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun I hIF ↦ ?_
    have hpiece : ∫⁻ x in E I, (matrixDyadicMaximalFullTrunc n W f x) ^ 2 ∂volume =
        ∫⁻ x in E I, ENNReal.ofReal (Matrix.weightedNorm (W x) (u I) ^ 2) ∂volume :=
      setLIntegral_congr_fun (hE_meas I) fun x hxE ↦ by
        rw [hval_on I hIF x hxE, ← ENNReal.ofReal_pow (Matrix.weightedNorm_nonneg _ _)]
    rw [hpiece, ← matrixWeightedL2ENormSqOn_def,
      matrixWeightedL2ENormSqOn_const_vec
        ((hW.isMatrixWeightOn_dyadicInterval I).mono (hE_sub I)) (u I)]
    congr 1
    rw [← Matrix.weightedNorm_sq_of_posSemidef (hintW_psd I), ← hconj_eq I hIF,
      Matrix.weightedNorm_sq_mul_mul_inv (havgW_pd I),
      Matrix.weightedNorm_eq_norm_sqrt (hA_psd I hIF)]
  rw [hlint_eq]
  refine (finset_carleson_embedding_le hW F hA_psd zero_le_one htest1 hf).trans ?_
  rw [mul_one, show (matrixDyadicMaximalDimConstSq d : ℝ≥0∞) =
    ENNReal.ofReal (matrixCarlesonDimConst d) by
      rw [← ENNReal.ofReal_coe_nnreal, coe_matrixDyadicMaximalDimConstSq]]
  gcongr
  exact four_mul_exp_sq_mul_sq_le_matrixCarlesonDimConst d

/-- **Petermichl--Pott--Reguera Matrix Dyadic Maximal Theorem** on $\mathcal{D}(\mathbb{R})$:
for every global matrix weight $W$ (with no $A_2$ hypothesis), $M_W$ is bounded from
$L^2_W(\mathbb{R}^d)$ to $L^2(\mathbb{R})$ with squared norm constant
`matrixDyadicMaximalDimConstSq d = max(1, 4 e^2 d^2)` depending only on $d$. -/
theorem hasMatrixDyadicMaximalBoundFull_of_isMatrixWeight
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeight W) :
    HasMatrixDyadicMaximalBoundFull W (matrixDyadicMaximalDimConstSq d) := by
  intro f hf
  have hEq_iSup : (fun x ↦ (matrixDyadicMaximalFull W f x) ^ 2) =
      fun x ↦ ⨆ n : ℕ, (matrixDyadicMaximalFullTrunc n W f x) ^ 2 := by
    ext x; rw [← iSup_matrixDyadicMaximalFullTrunc, sq, ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    exact le_antisymm (iSup₂_le fun m n ↦ le_iSup_of_le (max m n) (by
      rw [sq]; exact mul_le_mul' (matrixDyadicMaximalFullTrunc_mono (le_max_left m n) W f x)
        (matrixDyadicMaximalFullTrunc_mono (le_max_right m n) W f x)))
      (iSup_le fun n ↦ le_iSup₂_of_le n n (by rw [sq]))
  rw [hEq_iSup, lintegral_iSup
    (fun n ↦ (measurable_matrixDyadicMaximalFullTrunc n hW.1 f).pow_const 2)
    (fun _ _ hmn x ↦ pow_le_pow_left' (matrixDyadicMaximalFullTrunc_mono hmn W f x) 2)]
  exact iSup_le fun n ↦ lintegral_sq_matrixDyadicMaximalFullTrunc_le n hW hf

/-- Unconditional global $L^2_W(\mathbb{R}^d) \to L^2(\mathbb{R})$ boundedness of
`matrixDyadicMaximalFull W` for every matrix weight $W$ (Petermichl--Pott--Reguera). -/
theorem isMatrixDyadicMaximalBoundedFull_of_isMatrixWeight
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeight W) :
    IsMatrixDyadicMaximalBoundedFull W :=
  ⟨matrixDyadicMaximalDimConstSq d, hasMatrixDyadicMaximalBoundFull_of_isMatrixWeight hW⟩

/-- **Petermichl--Pott--Reguera Matrix Dyadic Maximal Theorem** on $\mathcal{D}([0, 1))$:
for every matrix weight $W$ on $[0, 1)$ (with no $A_2$ hypothesis), `matrixDyadicMaximal W` is
bounded from $L^2_W([0, 1))$ to $L^2([0, 1))$ with squared norm constant
`matrixDyadicMaximalDimConstSq d = max(1, 4 e^2 d^2)`. -/
theorem hasMatrixDyadicMaximalBoundOn_of_isMatrixWeightOn
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W) :
    HasMatrixDyadicMaximalBoundOn W (matrixDyadicMaximalDimConstSq d) := by
  let W' := extendWeightUnit W
  have hW' : IsMatrixWeight W' := isMatrixWeight_extendWeightUnit hW
  have hunit := (hasMatrixDyadicMaximalBoundFull_of_isMatrixWeight hW').on_unit
  intro f hf
  have hnorm_eq : matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W' f =
      matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f :=
    setLIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
      dsimp only [W']; rw [extendWeightUnit_eq_of_mem hx]
  have hf' : MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) W' f := ⟨hf.1, hnorm_eq ▸ hf.2⟩
  have hmax_eq : Set.EqOn (fun x ↦ (matrixDyadicMaximal W f x) ^ 2)
      (fun x ↦ (matrixDyadicMaximal W' f x) ^ 2) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only
    congr 1
    rw [matrixDyadicMaximal_def, matrixDyadicMaximal_def]
    refine iSup_congr fun I ↦ iSup_congr fun _ ↦ ?_
    have havgW_eq : (⨍ y in I.toSet, W y ∂volume) = ⨍ y in I.toSet, W' y ∂volume := by
      rw [setAverage_eq, setAverage_eq]
      exact congrArg (_ • ·) (setIntegral_congr_fun I.measurableSet_toSet fun y hy ↦ by
        dsimp only [W']; exact (extendWeightUnit_eq_of_mem (I.toSet_subset_Ico hy)).symm)
    have havgWf_eq : (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume) =
        ⨍ y in I.toSet, (W' y).toEuclideanLin (f y) ∂volume := by
      rw [setAverage_eq, setAverage_eq]
      exact congrArg (_ • ·) (setIntegral_congr_fun I.measurableSet_toSet fun y hy ↦ by
        dsimp only [W']; rw [extendWeightUnit_eq_of_mem (I.toSet_subset_Ico hy)])
    dsimp only [W']
    rw [extendWeightUnit_eq_of_mem hx, havgW_eq, havgWf_eq]
  rw [setLIntegral_congr_fun measurableSet_Ico hmax_eq, ← hnorm_eq]
  exact hunit f hf'

/-- Unconditional $L^2_W([0, 1)) \to L^2([0, 1))$ boundedness of `matrixDyadicMaximal W` for every
matrix weight $W$ on $[0, 1)$. -/
theorem isMatrixDyadicMaximalBounded_of_isMatrixWeightOn
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W) :
    IsMatrixDyadicMaximalBounded W :=
  ⟨matrixDyadicMaximalDimConstSq d, hasMatrixDyadicMaximalBoundOn_of_isMatrixWeightOn hW⟩

private lemma not_hasMatrixDyadicMaximalBoundFull_one_half :
    ¬ HasMatrixDyadicMaximalBoundFull
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 / 2) := by
  intro hHalf
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let I₀ : DyadicInterval := ⟨1, 0⟩
  have hI₀ : I₀.toSet = Set.Ico (0 : ℝ) (1 / 2) := by
    ext x
    simp only [I₀, DyadicInterval.mem_toSet, DyadicInterval.leftEndpoint_def,
      DyadicInterval.rightEndpoint_def, DyadicInterval.length_def]
    norm_num
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := I₀.toSet.indicator fun _ ↦ e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hf_norm : matrixWeightedL2ENormSq (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) f =
      ENNReal.ofReal (1 / 2) := by
    rw [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_indicator _ I₀.measurableSet_toSet,
      Set.univ_inter, matrixWeightedL2ENormSqOn_def]
    simp only [Matrix.weightedNorm_one, he₀_norm, one_pow, ENNReal.ofReal_one, lintegral_const,
      Measure.restrict_apply_univ, hI₀, Real.volume_Ico]
    norm_num
  have hf_mem : MemMatrixWeightedL2 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) f :=
    ⟨measurable_const.indicator I₀.measurableSet_toSet, hf_norm ▸ ENNReal.ofReal_lt_top⟩
  have hbound := hHalf f hf_mem
  rw [hf_norm] at hbound
  have hone_lin (v : EuclideanSpace ℝ (Fin 2)) :
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by ext i; simp
  have hone_ge : ∀ x ∈ I₀.toSet, (1 : ℝ≥0∞) ≤
      matrixDyadicMaximalFull (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) f x := fun x hx ↦ by
    have hle := le_matrixDyadicMaximalFull (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) f hx
    have havg1 : (⨍ y in I₀.toSet, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∂volume) = 1 :=
      setAverage_const I₀.volume_toSet_pos.ne' I₀.volume_toSet_ne_top 1
    have havgf : (⨍ y in I₀.toSet, f y ∂volume) = e₀ := by
      have hind : f =ᵐ[volume.restrict I₀.toSet] fun _ ↦ e₀ := by
        filter_upwards [ae_restrict_mem I₀.measurableSet_toSet] with y hy
        simp [f, Set.indicator_of_mem hy]
      rw [setAverage_eq, integral_congr_ae hind, ← setAverage_eq,
        setAverage_const I₀.volume_toSet_pos.ne' I₀.volume_toSet_ne_top e₀]
    simp_rw [havg1, inv_one, hone_lin, havgf, Matrix.weightedNorm_one, he₀_norm,
      ENNReal.ofReal_one] at hle
    exact hle
  let I₁ : DyadicInterval := ⟨1, 1⟩
  have hI₁ : I₁.toSet = Set.Ico (1 / 2 : ℝ) 1 := by
    ext x
    simp only [I₁, DyadicInterval.mem_toSet, DyadicInterval.leftEndpoint_def,
      DyadicInterval.rightEndpoint_def, DyadicInterval.length_def]
    norm_num
  have hhalf_ge : ∀ x ∈ I₁.toSet, ENNReal.ofReal (1 / 2) ≤
      matrixDyadicMaximalFull (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) f x := fun x hx ↦ by
    have hxU : x ∈ DyadicInterval.unit.toSet := by
      rw [DyadicInterval.toSet_unit]; rw [hI₁] at hx
      exact ⟨by linarith [hx.1], hx.2⟩
    have hle := le_matrixDyadicMaximalFull (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) f hxU
    have havg1 : (⨍ y in DyadicInterval.unit.toSet, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∂volume) = 1 :=
      setAverage_const DyadicInterval.unit.volume_toSet_pos.ne'
        DyadicInterval.unit.volume_toSet_ne_top 1
    have hsub : I₀.toSet ⊆ DyadicInterval.unit.toSet := by
      rw [hI₀, DyadicInterval.toSet_unit]
      exact fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
    have havgf : (⨍ y in DyadicInterval.unit.toSet, f y ∂volume) = (1 / 2 : ℝ) • e₀ := by
      rw [setAverage_eq, DyadicInterval.unit.volume_real_toSet, DyadicInterval.length_unit,
        inv_one, one_smul]
      dsimp only [f]
      rw [setIntegral_indicator I₀.measurableSet_toSet, Set.inter_eq_right.mpr hsub,
        setIntegral_const, I₀.volume_real_toSet, show I₀.length = 1 / 2 by
          simp [I₀, DyadicInterval.length_def]]
    simp_rw [havg1, inv_one, hone_lin, havgf, Matrix.weightedNorm_one, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), he₀_norm, mul_one] at hle
    exact hle
  have hdisj : Disjoint I₀.toSet I₁.toSet := by
    rw [hI₀, hI₁, Set.disjoint_left]; intro x hx0 hx1; linarith [hx0.2, hx1.1]
  have hlow : ENNReal.ofReal (5 / 8) ≤
      ∫⁻ x, (matrixDyadicMaximalFull (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) f x) ^ 2
        ∂volume := by
    let W_id : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    calc ENNReal.ofReal (5 / 8)
        = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 8) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
      _ ≤ (∫⁻ x in I₀.toSet, (matrixDyadicMaximalFull W_id f x) ^ 2 ∂volume) +
          ∫⁻ x in I₁.toSet, (matrixDyadicMaximalFull W_id f x) ^ 2 ∂volume := by
          refine add_le_add ?_ ?_
          · calc ENNReal.ofReal (1 / 2)
                = ∫⁻ _ in I₀.toSet, (1 : ℝ≥0∞) ^ 2 ∂volume := by simp [hI₀, Real.volume_Ico]
              _ ≤ _ := setLIntegral_mono' I₀.measurableSet_toSet fun x hx ↦
                  pow_le_pow_left' (hone_ge x hx) 2
          · calc ENNReal.ofReal (1 / 8)
                = ∫⁻ _ in I₁.toSet, (ENNReal.ofReal (1 / 2)) ^ 2 ∂volume := by
                  simp only [lintegral_const, Measure.restrict_apply_univ, hI₁, Real.volume_Ico,
                    ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 2)]
                  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
                    ← ENNReal.ofReal_mul (by positivity)]; norm_num
              _ ≤ _ := setLIntegral_mono' I₁.measurableSet_toSet fun x hx ↦
                  pow_le_pow_left' (hhalf_ge x hx) 2
      _ = ∫⁻ x in I₀.toSet ∪ I₁.toSet, (matrixDyadicMaximalFull W_id f x) ^ 2 ∂volume :=
          (lintegral_union I₁.measurableSet_toSet hdisj).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hle_rhs : ENNReal.ofReal (5 / 8) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) :=
    hlow.trans hbound
  have hrhs_eq : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) := by
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal]; norm_num
    rw [hcoe, ← ENNReal.ofReal_mul (by positivity)]; norm_num
  rw [hrhs_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle_rhs
  linarith

private lemma setAverage_swap_piecewise_unit :
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let I₀ : DyadicInterval := ⟨1, 0⟩
    let I₁ : DyadicInterval := ⟨1, 1⟩
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), -1]
    let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 3]
    let f : ℝ → EuclideanSpace ℝ (Fin 2) :=
      I₀.toSet.indicator (fun _ ↦ v₀) + I₁.toSet.indicator (fun _ ↦ v₁)
    (⨍ y in DyadicInterval.unit.toSet, S₂.toEuclideanLin (f y) ∂volume) =
      S₂.toEuclideanLin !₂[(1 : ℝ), 1] := by
  intro S₂ I₀ I₁ v₀ v₁ f
  have hI₀ : I₀.toSet = Set.Ico (0 : ℝ) (1 / 2) := by
    ext x
    simp only [I₀, DyadicInterval.mem_toSet, DyadicInterval.leftEndpoint_def,
      DyadicInterval.rightEndpoint_def, DyadicInterval.length_def]
    norm_num
  have hI₁ : I₁.toSet = Set.Ico (1 / 2 : ℝ) 1 := by
    ext x
    simp only [I₁, DyadicInterval.mem_toSet, DyadicInterval.leftEndpoint_def,
      DyadicInterval.rightEndpoint_def, DyadicInterval.length_def]
    norm_num
  have hdisj : Disjoint I₀.toSet I₁.toSet := by
    rw [hI₀, hI₁, Set.disjoint_left]; intro x hx0 hx1; linarith [hx0.2, hx1.1]
  have hunit_union : DyadicInterval.unit.toSet = I₀.toSet ∪ I₁.toSet := by
    ext x; rw [DyadicInterval.toSet_unit, hI₀, hI₁, Set.mem_union, Set.mem_Ico, Set.mem_Ico,
      Set.mem_Ico]
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, by rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith⟩
    by_cases h : x < 1 / 2
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr ⟨by linarith, h1⟩
  have hlin_int : IntegrableOn (fun y ↦ S₂.toEuclideanLin (f y))
      DyadicInterval.unit.toSet volume := by
    have heq : (fun y ↦ S₂.toEuclideanLin (f y)) =
        I₀.toSet.indicator (fun _ ↦ S₂.toEuclideanLin v₀) +
        I₁.toSet.indicator (fun _ ↦ S₂.toEuclideanLin v₁) := by
      ext y i
      by_cases hy0 : y ∈ I₀.toSet
      · have hy1 : y ∉ I₁.toSet := Set.disjoint_left.mp hdisj hy0
        simp [S₂, f, Set.indicator_of_mem hy0, Set.indicator_of_notMem hy1]
      · by_cases hy1 : y ∈ I₁.toSet
        · simp [S₂, f, Set.indicator_of_notMem hy0, Set.indicator_of_mem hy1]
        · simp [S₂, f, Set.indicator_of_notMem hy0, Set.indicator_of_notMem hy1]
    rw [heq]
    exact ((integrable_indicator_iff I₀.measurableSet_toSet).mpr
      (integrableOn_const I₀.volume_toSet_ne_top)).add
      ((integrable_indicator_iff I₁.measurableSet_toSet).mpr
        (integrableOn_const I₁.volume_toSet_ne_top)) |>.integrableOn
  rw [setAverage_eq, DyadicInterval.unit.volume_real_toSet, DyadicInterval.length_unit,
    inv_one, one_smul, hunit_union,
    setIntegral_union hdisj I₁.measurableSet_toSet
      (hlin_int.mono_set (hunit_union ▸ Set.subset_union_left))
      (hlin_int.mono_set (hunit_union ▸ Set.subset_union_right))]
  have hint0 : ∫ y in I₀.toSet, S₂.toEuclideanLin (f y) ∂volume =
      (1 / 2 : ℝ) • S₂.toEuclideanLin v₀ := by
    have hind : (fun y ↦ S₂.toEuclideanLin (f y)) =ᵐ[volume.restrict I₀.toSet]
        fun _ ↦ S₂.toEuclideanLin v₀ := by
      filter_upwards [ae_restrict_mem I₀.measurableSet_toSet] with y hy0
      have hy1 : y ∉ I₁.toSet := Set.disjoint_left.mp hdisj hy0
      simp [S₂, f, Set.indicator_of_mem hy0, Set.indicator_of_notMem hy1]
    rw [integral_congr_ae hind, setIntegral_const, I₀.volume_real_toSet]
    simp [I₀, DyadicInterval.length_def]
  have hint1 : ∫ y in I₁.toSet, S₂.toEuclideanLin (f y) ∂volume =
      (1 / 2 : ℝ) • S₂.toEuclideanLin v₁ := by
    have hind : (fun y ↦ S₂.toEuclideanLin (f y)) =ᵐ[volume.restrict I₁.toSet]
        fun _ ↦ S₂.toEuclideanLin v₁ := by
      filter_upwards [ae_restrict_mem I₁.measurableSet_toSet] with y hy1
      have hy0 : y ∉ I₀.toSet := Set.disjoint_right.mp hdisj hy1
      simp [S₂, f, Set.indicator_of_notMem hy0, Set.indicator_of_mem hy1]
    rw [integral_congr_ae hind, setIntegral_const, I₁.volume_real_toSet]
    simp [I₁, DyadicInterval.length_def]
  rw [hint0, hint1, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext i; fin_cases i <;> simp [v₀, v₁] <;> norm_num

private lemma not_isMatrixDyadicMaximalBoundedFull_swap :
    ¬ IsMatrixDyadicMaximalBoundedFull
      (fun _ : ℝ ↦ Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) := by
  rintro ⟨C, hC⟩
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  let W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ S₂
  let I₀ : DyadicInterval := ⟨1, 0⟩
  let I₁ : DyadicInterval := ⟨1, 1⟩
  have hdisj : Disjoint I₀.toSet I₁.toSet :=
    DyadicInterval.disjoint_of_level_eq_ne rfl (by decide)
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), -1]
  let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 3]
  let f : ℝ → EuclideanSpace ℝ (Fin 2) :=
    I₀.toSet.indicator (fun _ ↦ v₀) + I₁.toSet.indicator (fun _ ↦ v₁)
  have hW2_quad (u : EuclideanSpace ℝ (Fin 2)) :
      ⟪u, S₂.toEuclideanLin u⟫_ℝ = 2 * u 0 * u 1 := by
    have h1 : ⟪u, S₂.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ S₂ *ᵥ u.ofLp := by
      simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM S₂ u u
    rw [h1]; simp [S₂, Fin.sum_univ_two, dotProduct, Matrix.mulVec]; ring
  have hf_wn0 (x : ℝ) : Matrix.weightedNorm (W₂ x) (f x) = 0 := by
    rw [Matrix.weightedNorm_def, Real.sqrt_eq_zero']
    dsimp only [W₂]; rw [hW2_quad]
    by_cases hx0 : x ∈ I₀.toSet
    · have hx1 : x ∉ I₁.toSet := Set.disjoint_left.mp hdisj hx0
      simp [f, v₀, Set.indicator_of_mem hx0, Set.indicator_of_notMem hx1]
    · by_cases hx1 : x ∈ I₁.toSet
      · simp [f, v₁, Set.indicator_of_notMem hx0, Set.indicator_of_mem hx1]
      · simp [f, Set.indicator_of_notMem hx0, Set.indicator_of_notMem hx1]
  have hf_norm0 : matrixWeightedL2ENormSq W₂ f = 0 := by
    simp [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_def, hf_wn0]
  have hf_mem : MemMatrixWeightedL2 W₂ f :=
    ⟨(measurable_const.indicator I₀.measurableSet_toSet).add
      (measurable_const.indicator I₁.measurableSet_toSet), hf_norm0 ▸ ENNReal.zero_lt_top⟩
  have hbound := hC f hf_mem
  rw [hf_norm0, mul_zero] at hbound
  have hA_sq : S₂ * S₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_inv : S₂⁻¹ = S₂ := Matrix.inv_eq_left_inv hA_sq
  have havgW2 : (⨍ y in DyadicInterval.unit.toSet, W₂ y ∂volume) = S₂ :=
    setAverage_const DyadicInterval.unit.volume_toSet_pos.ne'
      DyadicInterval.unit.volume_toSet_ne_top _
  have havgWf : (⨍ y in DyadicInterval.unit.toSet, (W₂ y).toEuclideanLin (f y) ∂volume) =
      S₂.toEuclideanLin !₂[(1 : ℝ), 1] := setAverage_swap_piecewise_unit
  have hge_unit : ∀ x ∈ DyadicInterval.unit.toSet,
      ENNReal.ofReal (Real.sqrt 2) ≤ matrixDyadicMaximalFull W₂ f x := fun x hx ↦ by
    have hle := le_matrixDyadicMaximalFull W₂ f hx
    rw [havgW2, hA_inv, havgWf] at hle
    have hprod : S₂.toEuclideanLin (S₂.toEuclideanLin !₂[(1 : ℝ), 1]) = !₂[(1 : ℝ), 1] := by
      apply WithLp.ofLp_injective
      rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
        Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, hA_sq,
        Matrix.one_mulVec]
    have hwn : Matrix.weightedNorm (W₂ x) !₂[(1 : ℝ), 1] = Real.sqrt 2 := by
      rw [Matrix.weightedNorm_def]; dsimp only [W₂]; rw [hW2_quad]; norm_num
    rwa [hprod, hwn] at hle
  have hpos_lint : (2 : ℝ≥0∞) ≤ ∫⁻ x, (matrixDyadicMaximalFull W₂ f x) ^ 2 ∂volume := by
    calc (2 : ℝ≥0∞)
        = ∫⁻ _ in DyadicInterval.unit.toSet, (ENNReal.ofReal (Real.sqrt 2)) ^ 2 ∂volume := by
          simp [DyadicInterval.toSet_unit, Real.volume_Ico,
            ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2)]
      _ ≤ ∫⁻ x in DyadicInterval.unit.toSet, (matrixDyadicMaximalFull W₂ f x) ^ 2 ∂volume :=
          setLIntegral_mono' DyadicInterval.unit.measurableSet_toSet fun x hx ↦
            pow_le_pow_left' (hge_unit x hx) 2
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact absurd (hpos_lint.trans hbound) (by norm_num)

/-- Nontrivial `Fin 2` witnesses and sharpness checks for the Petermichl--Pott--Reguera theorem:
both the unbounded weight $W_1(x) = (1 + x^2) I_2$ and the genuinely non-commuting matrix weight
$W_{\mathrm{nc}}(x) = M_2 + \mathbf{1}_{[0, 1/2)}(x)(M_1 - M_2)$
($W_{\mathrm{nc}}(1/4) W_{\mathrm{nc}}(3/4) \neq W_{\mathrm{nc}}(3/4) W_{\mathrm{nc}}(1/4)$)
satisfy `IsMatrixWeight` and `HasMatrixDyadicMaximalBoundFull · (matrixDyadicMaximalDimConstSq 2)`,
whereas the constant `(1/2)` fails for $W \equiv I_2$ and an indefinite constant matrix field fails
`IsMatrixDyadicMaximalBoundedFull`. -/
theorem matrixDyadicMaximal_ppr_fin_two_witness :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
    let W_nc : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ M₂ + (Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ ↦ M₁ - M₂) x
    let W₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ (1 + x ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    Nontrivial (Fin 2) ∧
      W_nc (1 / 4) * W_nc (3 / 4) ≠ W_nc (3 / 4) * W_nc (1 / 4) ∧
      IsMatrixWeight W_nc ∧
      HasMatrixDyadicMaximalBoundFull W_nc (matrixDyadicMaximalDimConstSq 2) ∧
      IsMatrixDyadicMaximalBoundedFull W_nc ∧
      IsMatrixWeight W₁ ∧
      HasMatrixDyadicMaximalBoundFull W₁ (matrixDyadicMaximalDimConstSq 2) ∧
      IsMatrixDyadicMaximalBoundedFull W₁ ∧
      ¬ HasMatrixDyadicMaximalBoundFull (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 / 2) ∧
      ¬ IsMatrixDyadicMaximalBoundedFull W₂ := by
  dsimp only
  obtain ⟨hWnc_ne, hWnc, _, _, _, _⟩ := matrixCarlesonEmbedding_noncommuting_fin_two_witness
  have hW₁ : IsMatrixWeight (fun x : ℝ ↦ (1 + x ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    ⟨(continuous_const.add (continuous_pow 2)).measurable.smul_const 1,
      ((continuous_const.add (continuous_pow 2)).smul continuous_const).locallyIntegrable,
      fun _ ↦ Matrix.PosDef.one.smul (by positivity)⟩
  exact ⟨inferInstance, hWnc_ne, hWnc,
    hasMatrixDyadicMaximalBoundFull_of_isMatrixWeight hWnc,
    isMatrixDyadicMaximalBoundedFull_of_isMatrixWeight hWnc,
    hW₁, hasMatrixDyadicMaximalBoundFull_of_isMatrixWeight hW₁,
    isMatrixDyadicMaximalBoundedFull_of_isMatrixWeight hW₁,
    not_hasMatrixDyadicMaximalBoundFull_one_half,
    not_isMatrixDyadicMaximalBoundedFull_swap⟩

end PetermichlPottReguera

end MeasureTheory
