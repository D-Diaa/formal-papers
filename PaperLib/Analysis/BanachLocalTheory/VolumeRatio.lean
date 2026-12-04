module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Volume Ratio of Finite-Dimensional Normed Spaces

The **volume ratio** $\mathrm{vr}(E)$ of a finite-dimensional real normed space $E$ of dimension
$d = \dim_{\mathbb{R}} E$ compares the volume of the closed unit ball $B_E$ to the volume of its
maximal-volume inscribed ellipsoid (its John ellipsoid):
\[
  \mathrm{vr}(E) \coloneqq \left( \frac{\mathrm{vol}(T^{-1}(B_E))}{\mathrm{vol}(B_{\ell_2^d})}
    \right)^{1/d},
\]
where $T \colon \ell_2^d \xrightarrow{\sim} E$ is a maximal-volume ellipsoid
(`ContinuousLinearEquiv.IsMaxVolumeEllipsoid T`), so $T(B_{\ell_2^d}) \subseteq B_E$ and
$|\det(T^{-1} \circ S)| \le 1$ for every contraction $S \colon \ell_2^d \to E$. Since any two
maximal-volume ellipsoids $T, S$ satisfy $|\det(T^{-1} \circ S)| = 1$, the volume ratio is
independent of the choice of maximal-volume ellipsoid, and in fact may be computed using any
maximal-volume ellipsoid from any $d$-dimensional real inner product space $H$.

We establish:
- well-definedness of `NormedSpace.volumeRatio` across all maximal-volume ellipsoids on
  `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` and across arbitrary $d$-dimensional real inner
  product spaces (`NormedSpace.volumeRatio_eq_of_isMaxVolumeEllipsoid`,
  `NormedSpace.volumeRatio_eq_of_innerProductSpace_isMaxVolumeEllipsoid`),
- basic properties (`NormedSpace.volumeRatio_nonneg`, `NormedSpace.volumeRatio_subsingleton`,
  `NormedSpace.one_le_volumeRatio`, `NormedSpace.volumeRatio_euclideanSpace`,
  `LinearIsometryEquiv.volumeRatio_eq`),
- the rescaled coordinate formula when the Euclidean unit ball is in John's position up to
  operator norm scaling (`NormedSpace.volumeRatio_eq_of_euclideanBall_johnEllipsoid`),
- two-sided $\Theta(\sqrt{d})$ asymptotic scaling for $\mathrm{vol}(B_{\ell_2^d})^{-1/d}$
  (`NormedSpace.exists_euclidean_unitBall_volume_rpow_bounds`), and
- two-sided universal-constant volume ratio bounds in dimension $d = n^3$
  (`NormedSpace.exists_johnPosition_volumeRatio_cube_bounds`).

## Main declarations

- `NormedSpace.volumeRatio`: the volume ratio $\mathrm{vr}(E) \in \mathbb{R}$ of a
  finite-dimensional real normed space $E$.
- `NormedSpace.volumeRatio_def`: unfolding lemma for `NormedSpace.volumeRatio`.
- `NormedSpace.volumeRatio_eq_of_isMaxVolumeEllipsoid`: invariance under the choice of
  maximal-volume ellipsoid from `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`.
- `NormedSpace.volumeRatio_eq_of_innerProductSpace_isMaxVolumeEllipsoid`: evaluation using a
  maximal-volume ellipsoid from any finite-dimensional real inner product space of the same
  dimension.
- `NormedSpace.volumeRatio_nonneg`, `NormedSpace.volumeRatio_subsingleton`,
  `NormedSpace.one_le_volumeRatio`: nonnegativity, evaluation on subsingletons (`= 1`), and the
  universal lower bound $\mathrm{vr}(E) \ge 1$.
- `NormedSpace.volumeRatio_euclideanSpace`, `NormedSpace.volumeRatio_euclideanSpace_fin`:
  exact evaluation $\mathrm{vr}(\ell_2^\iota) = 1$.
- `LinearIsometryEquiv.volumeRatio_eq`: invariance of `NormedSpace.volumeRatio` under linear
  isometric equivalences.
- `NormedSpace.volumeRatio_eq_of_euclideanBall_johnEllipsoid`,
  `NormedSpace.volumeRatio_eq_of_euclideanBall_johnEllipsoid_of_apply`: evaluation when
  $\|e\|^{-1} e$ is a maximal-volume ellipsoid for $e \colon \ell_2^\iota \simeq E$.
- `NormedSpace.exists_euclidean_unitBall_volume_rpow_bounds`: universal constants
  $0 < c_1 \le c_2$ with
  $c_1 \sqrt{d} \le \mathrm{vol}(B_{\ell_2^d})^{-1/d} \le c_2 \sqrt{d}$ for all $d \ge 1$.
- `NormedSpace.exists_johnPosition_volumeRatio_cube_bounds`: universal-constant two-sided bounds
  for `NormedSpace.volumeRatio E` when `e : EuclideanSpace ℝ (Fin (n ^ 3)) ≃ₗ[ℝ] E` places the
  Euclidean ball in John's position up to scalar rescaling.
-/

@[expose] public section

open MeasureTheory Metric Module
open scoped ENNReal

namespace ContinuousLinearEquiv.IsMaxVolumeEllipsoid

/-- Precomposing a maximal-volume ellipsoid with a linear isometry equivalence preserves the
maximal-volume ellipsoid property. -/
theorem comp_linearIsometryEquiv {H₁ H₂ E : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) {S : H₂ ≃L[ℝ] E} (hS : S.IsMaxVolumeEllipsoid) :
    (e.toContinuousLinearEquiv.trans S).IsMaxVolumeEllipsoid where
  norm_le_one := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa [one_mul, e.norm_map] using
      (S : H₂ →L[ℝ] E).le_of_opNorm_le hS.norm_le_one (e x)
  norm_det_le_one U hU := by
    let U' : H₂ →L[ℝ] E := U.comp (e.symm.toContinuousLinearEquiv : H₂ →L[ℝ] H₁)
    have hU' : ‖U'‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      simpa [U', one_mul, e.symm.norm_map] using U.le_of_opNorm_le hU (e.symm y)
    have hconj :
        (((e.toContinuousLinearEquiv.trans S).symm : E →L[ℝ] H₁).comp U : H₁ →ₗ[ℝ] H₁) =
          (e.symm.toLinearEquiv : H₂ →ₗ[ℝ] H₁).comp
            ((((S.symm : E →L[ℝ] H₂).comp U' : H₂ →ₗ[ℝ] H₂)).comp
              (e.symm.toLinearEquiv.symm : H₁ →ₗ[ℝ] H₂)) := by
      ext x
      simp [U']
    rw [ContinuousLinearMap.det, hconj, LinearMap.det_conj]
    exact hS.norm_det_le_one U' hU'

/-- Postcomposing a maximal-volume ellipsoid with a linear isometry equivalence preserves the
maximal-volume ellipsoid property. -/
theorem trans_linearIsometryEquiv {H E F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : H ≃L[ℝ] E} (hT : T.IsMaxVolumeEllipsoid) (e : E ≃ₗᵢ[ℝ] F) :
    (T.trans e.toContinuousLinearEquiv).IsMaxVolumeEllipsoid where
  norm_le_one := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa [one_mul, e.norm_map] using
      (T : H →L[ℝ] E).le_of_opNorm_le hT.norm_le_one x
  norm_det_le_one U hU := by
    let U' : H →L[ℝ] E := (e.symm.toContinuousLinearEquiv : F →L[ℝ] E).comp U
    have hU' : ‖U'‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simpa [U', one_mul, e.symm.norm_map] using U.le_of_opNorm_le hU x
    have heq :
        (((T.trans e.toContinuousLinearEquiv).symm : F →L[ℝ] H).comp U) =
          (T.symm : E →L[ℝ] H).comp U' := by
      ext x
      simp [U']
    rw [heq]
    exact hT.norm_det_le_one U' hU'

/-- The identity equivalence on any finite-dimensional real normed space is a maximal-volume
ellipsoid. -/
theorem refl_real (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] :
    (ContinuousLinearEquiv.refl ℝ H).IsMaxVolumeEllipsoid where
  norm_le_one := ContinuousLinearMap.norm_id_le
  norm_det_le_one S hS := by
    have heq : ((ContinuousLinearEquiv.refl ℝ H).symm : H →L[ℝ] H).comp S = S := by
      ext x
      simp
    rw [heq]
    exact S.norm_det_le_opNorm_pow.trans (pow_le_one₀ (norm_nonneg S) hS)

end ContinuousLinearEquiv.IsMaxVolumeEllipsoid

namespace NormedSpace

section Definition

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **volume ratio** $\mathrm{vr}(E) \in \mathbb{R}$ of a finite-dimensional real normed
space $E$, defined via a maximal-volume ellipsoid
$T \colon \ell_2^d \xrightarrow{\sim} E$ ($d = \dim_{\mathbb{R}} E$) as
$(\mathrm{vol}(T^{-1}(B_E)) / \mathrm{vol}(B_{\ell_2^d}))^{1/d}$. -/
noncomputable def volumeRatio : ℝ :=
  let T :=
    (TauCeti.exists_isMaxVolumeEllipsoid
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E))).choose
  (MeasureTheory.volume.real (T ⁻¹' Metric.closedBall (0 : E) 1) /
    MeasureTheory.volume.real
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)) ^
    (1 / (Module.finrank ℝ E : ℝ))

/-- Defining formula for `NormedSpace.volumeRatio`. -/
theorem volumeRatio_def :
    volumeRatio E =
      let T :=
        (TauCeti.exists_isMaxVolumeEllipsoid
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E))).choose
      (MeasureTheory.volume.real (T ⁻¹' Metric.closedBall (0 : E) 1) /
        MeasureTheory.volume.real
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) :=
  rfl

end Definition

section WellDefined

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Well-definedness of `NormedSpace.volumeRatio`.** Any maximal-volume ellipsoid
`S : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E` computes the same volume ratio. -/
theorem volumeRatio_eq_of_isMaxVolumeEllipsoid
    {S : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E}
    (hS : S.IsMaxVolumeEllipsoid) :
    volumeRatio E =
      (MeasureTheory.volume.real (S ⁻¹' Metric.closedBall (0 : E) 1) /
        MeasureTheory.volume.real
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) := by
  let hEx := TauCeti.exists_isMaxVolumeEllipsoid
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E))
  let T := hEx.choose
  have hT : T.IsMaxVolumeEllipsoid := hEx.choose_spec
  let U := S.trans T.symm
  have hdetU := hT.norm_det_eq_one hS
  have habsU :
      |LinearMap.det (U.toLinearEquiv : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ₗ[ℝ] _)| =
        1 := by
    simpa [U, ContinuousLinearMap.det] using hdetU
  have hpre :
      S ⁻¹' Metric.closedBall (0 : E) 1 = U ⁻¹' (T ⁻¹' Metric.closedBall (0 : E) 1) := by
    ext x
    simp [U]
  have hvol :
      MeasureTheory.volume (S ⁻¹' Metric.closedBall (0 : E) 1) =
        MeasureTheory.volume (T ⁻¹' Metric.closedBall (0 : E) 1) := by
    rw [hpre, Measure.addHaar_preimage_continuousLinearEquiv volume U]
    change ENNReal.ofReal
      |LinearMap.det (U.toLinearEquiv.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ₗ[ℝ] _)| *
        MeasureTheory.volume (T ⁻¹' Metric.closedBall (0 : E) 1) = _
    rw [LinearEquiv.det_coe_symm, abs_inv, habsU, inv_one, ENNReal.ofReal_one, one_mul]
  rw [volumeRatio_def]
  dsimp only [T] at hvol ⊢
  rw [measureReal_def, measureReal_def, ← hvol]
  rfl

/-- **Coordinate-free evaluation of `NormedSpace.volumeRatio`.** Any maximal-volume ellipsoid
`S : H ≃L[ℝ] E` from a finite-dimensional real inner product space `H` of the same dimension
computes `volumeRatio E`. -/
theorem volumeRatio_eq_of_innerProductSpace_isMaxVolumeEllipsoid
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (hdim : Module.finrank ℝ H = Module.finrank ℝ E)
    {S : H ≃L[ℝ] E} (hS : S.IsMaxVolumeEllipsoid) :
    volumeRatio E =
      (MeasureTheory.volume.real (S ⁻¹' Metric.closedBall (0 : E) 1) /
        MeasureTheory.volume.real (Metric.closedBall (0 : H) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) := by
  let b := (stdOrthonormalBasis ℝ H).reindex
    (Fintype.equivFinOfCardEq (n := Module.finrank ℝ E) (by simp only [Fintype.card_fin, hdim]))
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] H := b.repr.symm
  have hT : (e.toContinuousLinearEquiv.trans S).IsMaxVolumeEllipsoid :=
    hS.comp_linearIsometryEquiv e
  rw [volumeRatio_eq_of_isMaxVolumeEllipsoid hT]
  have hpre1 :
      (e.toContinuousLinearEquiv.trans S) ⁻¹' Metric.closedBall (0 : E) 1 =
        e ⁻¹' (S ⁻¹' Metric.closedBall (0 : E) 1) := by
    ext x
    simp
  have hpre2 :
      e ⁻¹' Metric.closedBall (0 : H) 1 =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 := by
    ext x
    simp
  have hS_meas : NullMeasurableSet (S ⁻¹' Metric.closedBall (0 : E) 1) volume :=
    (isClosed_closedBall.preimage S.continuous).nullMeasurableSet
  have hB_meas : NullMeasurableSet (Metric.closedBall (0 : H) 1) volume :=
    isClosed_closedBall.nullMeasurableSet
  have hvol1 :
      MeasureTheory.volume ((e.toContinuousLinearEquiv.trans S) ⁻¹' Metric.closedBall (0 : E) 1) =
        MeasureTheory.volume (S ⁻¹' Metric.closedBall (0 : E) 1) := by
    rw [hpre1, e.measurePreserving.measure_preimage hS_meas]
  have hvol2 :
      MeasureTheory.volume
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) =
        MeasureTheory.volume (Metric.closedBall (0 : H) 1) := by
    rw [← hpre2, e.measurePreserving.measure_preimage hB_meas]
  simp only [measureReal_def, hvol1, hvol2]

end WellDefined

section BasicProperties

/-- The volume ratio of any finite-dimensional real normed space is nonnegative. -/
theorem volumeRatio_nonneg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 ≤ volumeRatio E := by
  rw [volumeRatio_def]
  exact Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _

/-- The volume ratio of a trivial (zero-dimensional) real normed space equals `1`. -/
theorem volumeRatio_subsingleton (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Subsingleton E] : volumeRatio E = 1 := by
  rw [volumeRatio_def]
  have h0 : (Module.finrank ℝ E : ℝ) = 0 := by simp [finrank_zero_of_subsingleton]
  rw [h0, div_zero, Real.rpow_zero]

/-- **Universal lower bound.** Every finite-dimensional real normed space has volume ratio at
least `1`. -/
theorem one_le_volumeRatio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 1 ≤ volumeRatio E := by
  rw [volumeRatio_def]
  let hEx := TauCeti.exists_isMaxVolumeEllipsoid
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E))
  let T := hEx.choose
  have hT : T.IsMaxVolumeEllipsoid := hEx.choose_spec
  have hsub :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ⊆
        T ⁻¹' Metric.closedBall (0 : E) 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    calc ‖T x‖ ≤ ‖(T : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ * ‖x‖ :=
          (T : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E).le_opNorm x
      _ ≤ 1 * 1 :=
          mul_le_mul
            (hT.norm_le_one : ‖(T : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ ≤ 1)
            hx (norm_nonneg x) zero_le_one
      _ = 1 := one_mul 1
  have hfin : MeasureTheory.volume (T ⁻¹' Metric.closedBall (0 : E) 1) ≠ ⊤ := by
    have hpre_eq : T ⁻¹' Metric.closedBall (0 : E) 1 = T.symm '' Metric.closedBall (0 : E) 1 := by
      rw [T.symm.image_eq_preimage_symm (Metric.closedBall (0 : E) 1), T.symm_symm]
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    rw [hpre_eq]
    exact (isCompact_closedBall (0 : E) 1).image T.symm.continuous |>.measure_lt_top.ne
  have hpos :
      0 < MeasureTheory.volume.real
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hle :
      MeasureTheory.volume.real
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) ≤
        MeasureTheory.volume.real (T ⁻¹' Metric.closedBall (0 : E) 1) :=
    measureReal_mono hsub hfin
  refine Real.one_le_rpow ((one_le_div hpos).2 hle) ?_
  positivity

/-- Every finite-dimensional Euclidean space `EuclideanSpace ℝ ι` has volume ratio `1`. -/
theorem volumeRatio_euclideanSpace (ι : Type*) [Fintype ι] :
    volumeRatio (EuclideanSpace ℝ ι) = 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact volumeRatio_subsingleton (EuclideanSpace ℝ ι)
  · rw [volumeRatio_eq_of_innerProductSpace_isMaxVolumeEllipsoid rfl
      (ContinuousLinearEquiv.IsMaxVolumeEllipsoid.refl_real (EuclideanSpace ℝ ι))]
    have hpos : 0 < MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne'
        measure_closedBall_lt_top.ne
    have hpre :
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)) ⁻¹'
          Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 =
          Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 := rfl
    rw [hpre, div_self hpos.ne', Real.one_rpow]

/-- `EuclideanSpace ℝ (Fin d)` has volume ratio `1`. -/
@[simp]
theorem volumeRatio_euclideanSpace_fin (d : ℕ) :
    volumeRatio (EuclideanSpace ℝ (Fin d)) = 1 :=
  volumeRatio_euclideanSpace (Fin d)

end BasicProperties

end NormedSpace

namespace LinearIsometryEquiv

/-- Linear isometric equivalences preserve `NormedSpace.volumeRatio`. -/
theorem volumeRatio_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    NormedSpace.volumeRatio E = NormedSpace.volumeRatio F := by
  let hEx := TauCeti.exists_isMaxVolumeEllipsoid
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E))
  let T := hEx.choose
  have hT : T.IsMaxVolumeEllipsoid := hEx.choose_spec
  have hS : (T.trans e.toContinuousLinearEquiv).IsMaxVolumeEllipsoid :=
    hT.trans_linearIsometryEquiv e
  rw [NormedSpace.volumeRatio_eq_of_innerProductSpace_isMaxVolumeEllipsoid
    (H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (by rw [finrank_euclideanSpace_fin, e.finrank_eq]) hS,
    NormedSpace.volumeRatio_def]
  have hpre :
      (T.trans e.toContinuousLinearEquiv) ⁻¹' Metric.closedBall (0 : F) 1 =
        T ⁻¹' Metric.closedBall (0 : E) 1 := by
    ext x
    simp [e.norm_map]
  have hdimR : (Module.finrank ℝ F : ℝ) = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast e.finrank_eq.symm
  rw [hpre, hdimR]

end LinearIsometryEquiv

namespace NormedSpace

section JohnPositionFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **John-position volume ratio formula (general equivalence form).** If
`e : EuclideanSpace ℝ ι ≃ₗ[ℝ] E` (`[Fintype ι] [Nonempty ι]`) and `S : EuclideanSpace ℝ ι ≃L[ℝ] E`
is a maximal-volume ellipsoid agreeing pointwise with `‖eCLM‖⁻¹ • e`, then `volumeRatio E` equals
`(vol(e⁻¹(B_E)) / vol(B_{ℓ_2^ι}))^{1 / |ι|} * ‖eCLM‖`. -/
theorem volumeRatio_eq_of_euclideanBall_johnEllipsoid_of_apply
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : EuclideanSpace ℝ ι ≃ₗ[ℝ] E)
    {S : EuclideanSpace ℝ ι ≃L[ℝ] E}
    (hS : S.IsMaxVolumeEllipsoid)
    (hS_apply : ∀ x, S x = ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖⁻¹ • e x) :
    volumeRatio E =
      (MeasureTheory.volume.real (e ⁻¹' Metric.closedBall (0 : E) 1) /
        MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)) ^
        (1 / (Fintype.card ι : ℝ)) *
        ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
  classical
  let eCLM : EuclideanSpace ℝ ι →L[ℝ] E := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ ι) = Module.finrank ℝ E :=
    e.finrank_eq
  have hcard : Module.finrank ℝ E = Fintype.card ι :=
    e.finrank_eq.symm.trans finrank_euclideanSpace
  have he_ne : eCLM ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 := DFunLike.congr_fun h0 (EuclideanSpace.single i 1)
    simp only [eCLM, ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
      zero_apply, map_eq_zero_iff _ e.injective] at h1
    have h2 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h1
    simp at h2
  have he_pos : 0 < ‖eCLM‖ := norm_pos_iff.2 he_ne
  have hpre :
      S ⁻¹' Metric.closedBall (0 : E) 1 =
        (‖eCLM‖⁻¹ • ·) ⁻¹' (e ⁻¹' Metric.closedBall (0 : E) 1) := by
    ext x
    simp [eCLM, hS_apply]
  have hvol_pre :
      MeasureTheory.volume.real (S ⁻¹' Metric.closedBall (0 : E) 1) =
        ‖eCLM‖ ^ Fintype.card ι *
          MeasureTheory.volume.real (e ⁻¹' Metric.closedBall (0 : E) 1) := by
    rw [hpre, measureReal_def,
      Measure.addHaar_preimage_smul volume (inv_ne_zero he_pos.ne'),
      finrank_euclideanSpace, inv_pow, inv_inv, abs_of_pos (pow_pos he_pos _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg he_pos.le _), ← measureReal_def]
  rw [volumeRatio_eq_of_innerProductSpace_isMaxVolumeEllipsoid hdim hS, hcard, hvol_pre,
    mul_div_assoc,
    Real.mul_rpow (pow_nonneg he_pos.le _) (div_nonneg measureReal_nonneg measureReal_nonneg),
    one_div, Real.pow_rpow_inv_natCast he_pos.le Fintype.card_ne_zero, mul_comm]

/-- **John-position volume ratio formula.** If `e : EuclideanSpace ℝ ι ≃ₗ[ℝ] E`
(`[Fintype ι] [Nonempty ι]`) has `0 < ‖eCLM‖` and the rescaled equivalence
`e.toContinuousLinearEquiv.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 ‖eCLM‖⁻¹ ...))` is a
maximal-volume ellipsoid, then
`volumeRatio E = (vol(e⁻¹(B_E)) / vol(B_{ℓ_2^ι}))^{1 / |ι|} * ‖eCLM‖`. -/
theorem volumeRatio_eq_of_euclideanBall_johnEllipsoid
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : EuclideanSpace ℝ ι ≃ₗ[ℝ] E)
    (he : 0 < ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖)
    (hS : (e.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.smulLeft
        (Units.mk0 ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖⁻¹
          (inv_ne_zero he.ne')))).IsMaxVolumeEllipsoid) :
    volumeRatio E =
      (MeasureTheory.volume.real (e ⁻¹' Metric.closedBall (0 : E) 1) /
        MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)) ^
        (1 / (Fintype.card ι : ℝ)) *
        ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖ :=
  volumeRatio_eq_of_euclideanBall_johnEllipsoid_of_apply e hS fun _ ↦ rfl

end JohnPositionFormula

section EuclideanUnitBallScaling

private theorem one_half_le_Gamma_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 / 2 ≤ Real.Gamma x := by
  rcases le_or_gt 2 x with hx2 | hx2
  · have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
      (by simp : (2 : ℝ) ∈ Set.Ici 2) hx2 hx2
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial] at hmono
    norm_num at hmono
    linarith
  · have hx2' : 2 ≤ x + 1 := by linarith
    have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
      (by simp : (2 : ℝ) ∈ Set.Ici 2) hx2' hx2'
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Real.Gamma_add_one (by linarith : x ≠ 0)] at hmono
    norm_num at hmono
    have hGpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
    nlinarith

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  calc Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
    _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
    _ ≤ 2 * 2 := mul_le_mul h2 h2 (Real.exp_pos _).le zero_le_two
    _ = 4 := by norm_num

private theorem div_exp_one_pow_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one]
      exact (div_le_one (Real.exp_pos 1)).2 (Real.one_le_exp zero_le_one)
    · have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
      have hstep : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
        have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
          push_cast
          field_simp
        rw [h1]
        calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / (k : ℝ)) ^ k :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
          _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by
              rw [mul_one_div_cancel hkR.ne']
      have hpow : (((k + 1 : ℕ) : ℝ)) ^ k ≤ Real.exp 1 * (k : ℝ) ^ k := by
        have hmul := mul_le_mul_of_nonneg_right hstep (pow_nonneg hkR.le k)
        rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hkR.ne')] at hmul
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hepos : 0 < Real.exp 1 := Real.exp_pos 1
      calc (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k * (((k + 1 : ℕ) : ℝ) / Real.exp 1)
          = (((k + 1 : ℕ) : ℝ) ^ k / Real.exp 1 ^ k) *
              (((k + 1 : ℕ) : ℝ) / Real.exp 1) := by rw [div_pow]
        _ ≤ ((Real.exp 1 * (k : ℝ) ^ k) / Real.exp 1 ^ k) *
              (((k + 1 : ℕ) : ℝ) / Real.exp 1) := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
              rw [div_pow]
              field_simp
        _ ≤ ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by gcongr

private theorem rpow_div_two_le_Gamma {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) / 140) ^ ((d : ℝ) / 2) ≤ Real.Gamma ((d : ℝ) / 2 + 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rcases le_or_gt d 35 with hd35 | hd35
  · have hbase : (d : ℝ) / 140 ≤ 1 / 4 := by
      have : (d : ℝ) ≤ 35 := by exact_mod_cast hd35
      linarith
    calc ((d : ℝ) / 140) ^ ((d : ℝ) / 2)
        ≤ (1 / 4 : ℝ) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by linarith)
      _ = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ Real.Gamma ((d : ℝ) / 2 + 1) :=
          one_half_le_Gamma_of_one_le (by linarith)
  · set k := d / 2
    have hk_pos : 1 ≤ k := by omega
    have hk_le : 2 * k ≤ d := by omega
    have hk_ge : d ≤ 2 * k + 1 := by omega
    have hk3 : d ≤ 3 * k := by omega
    have hGamma_ge : (k.factorial : ℝ) ≤ Real.Gamma ((d : ℝ) / 2 + 1) := by
      have h2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show 2 ≤ k + 1 by omega)
      have hle : (k : ℝ) + 1 ≤ (d : ℝ) / 2 + 1 := by
        have : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_le
        linarith
      have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn h2 (h2.trans hle) hle
      rwa [Real.Gamma_nat_eq_factorial] at hmono
    have hbase1 : (d : ℝ) / 24 ≤ (k : ℝ) / Real.exp 1 := by
      have hd3k : (d : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hk3
      have he4 : Real.exp 1 ≤ 4 := exp_one_le_four
      have hepos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [div_le_div_iff₀ (by norm_num) hepos]
      nlinarith
    have hb24_ge1 : (1 : ℝ) ≤ (d : ℝ) / 24 := by
      have : (36 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd35
      linarith
    have hk_exp : ((d : ℝ) - 1) / 2 ≤ (k : ℝ) := by
      have : (d : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hk_ge
      linarith
    have hd_le_pow : (d : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ)) := by
      have hnat : d ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le
      exact_mod_cast hnat
    have hstep1 :
        ((d : ℝ) / 48) ^ ((d : ℝ) / 2) ≤ ((d : ℝ) / 24) ^ (((d : ℝ) - 1) / 2) := by
      have hsplit : ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 + (-(1 / 2 : ℝ)) := by ring
      rw [hsplit, Real.rpow_add (by positivity),
        show (d : ℝ) / 48 = ((d : ℝ) / 24) * (1 / 2 : ℝ) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
      have hsqrt : ((d : ℝ) / 24) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
        calc ((d : ℝ) / 24) ^ (1 / 2 : ℝ)
            ≤ (d : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          _ ≤ ((2 : ℝ) ^ (d : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hd_le_pow (by positivity)
          _ = (2 : ℝ) ^ ((d : ℝ) / 2) := by
              rw [← Real.rpow_mul zero_le_two]
              ring_nf
      rw [one_div] at hsqrt
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) hsqrt
    calc ((d : ℝ) / 140) ^ ((d : ℝ) / 2)
        ≤ ((d : ℝ) / 48) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ ((d : ℝ) / 24) ^ (((d : ℝ) - 1) / 2) := hstep1
      _ ≤ ((d : ℝ) / 24) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb24_ge1 hk_exp
      _ = ((d : ℝ) / 24) ^ k := Real.rpow_natCast _ k
      _ ≤ ((k : ℝ) / Real.exp 1) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase1 k
      _ ≤ (k.factorial : ℝ) := div_exp_one_pow_le_factorial k
      _ ≤ Real.Gamma ((d : ℝ) / 2 + 1) := hGamma_ge

private theorem Gamma_le_two_mul_sqrt_pow {d : ℕ} (hd : 1 ≤ d) :
    Real.Gamma ((d : ℝ) / 2 + 1) ≤ (2 * Real.sqrt d) ^ d := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · norm_num
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hpi : Real.sqrt Real.pi ≤ 2 := by
      rw [← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
    linarith
  · set k := d / 2
    have hk_pos : 1 ≤ k := by omega
    have hk_le : 2 * k ≤ d := by omega
    have hk_ge : d ≤ 2 * k + 1 := by omega
    have hk1_le_d : k + 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hGamma_le : Real.Gamma ((d : ℝ) / 2 + 1) ≤ ((k + 1).factorial : ℝ) := by
      have hlo : (2 : ℝ) ≤ (d : ℝ) / 2 + 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        linarith
      have hhi : (d : ℝ) / 2 + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
        have : (d : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hk_ge
        push_cast
        linarith
      have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn hlo (hlo.trans hhi) hhi
      rwa [Real.Gamma_nat_eq_factorial] at hmono
    have hfact : ((k + 1).factorial : ℝ) ≤ (2 : ℝ) ^ d * (Real.sqrt d) ^ d := by
      have hf1 : ((k + 1).factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.factorial_le_pow k) (Nat.cast_nonneg _)
      have hk1_pow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by
        calc ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk1_le_d
          _ ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
          _ = (2 : ℝ) ^ d := by push_cast; rfl
      have hkk : (k : ℝ) ^ k ≤ (Real.sqrt d) ^ d := by
        have hk_le_d : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show k ≤ d by omega)
        have h2k_le_d : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_le
        calc (k : ℝ) ^ k ≤ (d : ℝ) ^ k :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_d k
          _ = (d : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
          _ ≤ (d : ℝ) ^ ((d : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le hd1R (by linarith)
          _ = (Real.sqrt d) ^ (d : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]
              ring_nf
          _ = (Real.sqrt d) ^ d := Real.rpow_natCast _ d
      exact hf1.trans (mul_le_mul hk1_pow hkk (pow_nonneg (Nat.cast_nonneg _) _) (by positivity))
    calc Real.Gamma ((d : ℝ) / 2 + 1)
        ≤ ((k + 1).factorial : ℝ) := hGamma_le
      _ ≤ (2 : ℝ) ^ d * (Real.sqrt d) ^ d := hfact
      _ = (2 * Real.sqrt d) ^ d := (mul_pow _ _ _).symm

/-- **Asymptotic scaling of the Euclidean unit ball volume.** There exist universal constants
$0 < c_1 \le c_2$ such that for every dimension $d \ge 1$,
\[
  c_1 \sqrt{d} \le \mathrm{vol}(B_{\ell_2^d})^{-1/d} \le c_2 \sqrt{d}.
\] -/
theorem exists_euclidean_unitBall_volume_rpow_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (d : ℕ), 1 ≤ d →
        c₁ * Real.sqrt d ≤
          (MeasureTheory.volume.real
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / (d : ℝ))) ∧
        (MeasureTheory.volume.real
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / (d : ℝ))) ≤
          c₂ * Real.sqrt d := by
  refine ⟨1 / (Real.sqrt 140 * Real.sqrt Real.pi), 2 / Real.sqrt Real.pi,
    by positivity, by positivity, fun d hd ↦ ?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd_ne0 : d ≠ 0 := Nat.one_le_iff_ne_zero.1 hd
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hG_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hvol :
      MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
        Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [measureReal_def, EuclideanSpace.volume_closedBall]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt Real.pi ^ d /
      Real.Gamma ((d : ℝ) / 2 + 1))]
  have hvol_inv :
      (MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
          (-(1 / (d : ℝ))) =
        (Real.Gamma ((d : ℝ) / 2 + 1)) ^ (1 / (d : ℝ)) / Real.sqrt Real.pi := by
    rw [hvol, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      Real.div_rpow hG_pos.le (pow_nonneg hpi_pos.le d),
      one_div, Real.pow_rpow_inv_natCast hpi_pos.le hd_ne0]
  rw [hvol_inv]
  constructor
  · have hlow := rpow_div_two_le_Gamma hd
    have hlow_rpow :
        Real.sqrt d / Real.sqrt 140 ≤ (Real.Gamma ((d : ℝ) / 2 + 1)) ^ (1 / (d : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlow (by positivity : 0 ≤ 1 / (d : ℝ))
      have h2 :
          (((d : ℝ) / 140) ^ ((d : ℝ) / 2)) ^ (1 / (d : ℝ)) = Real.sqrt d / Real.sqrt 140 := by
        rw [← Real.rpow_mul (by positivity),
          show ((d : ℝ) / 2) * (1 / (d : ℝ)) = 1 / 2 by field_simp,
          Real.div_rpow hd_pos.le (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      rwa [h2] at h1
    calc (1 / (Real.sqrt 140 * Real.sqrt Real.pi)) * Real.sqrt d
        = (Real.sqrt d / Real.sqrt 140) / Real.sqrt Real.pi := by ring
      _ ≤ (Real.Gamma ((d : ℝ) / 2 + 1)) ^ (1 / (d : ℝ)) / Real.sqrt Real.pi := by gcongr
  · have hup := Gamma_le_two_mul_sqrt_pow hd
    have hup_rpow :
        (Real.Gamma ((d : ℝ) / 2 + 1)) ^ (1 / (d : ℝ)) ≤ 2 * Real.sqrt d := by
      have h1 := Real.rpow_le_rpow hG_pos.le hup (by positivity : 0 ≤ 1 / (d : ℝ))
      rw [one_div] at h1 ⊢
      rwa [Real.pow_rpow_inv_natCast (by positivity) hd_ne0] at h1
    calc (Real.Gamma ((d : ℝ) / 2 + 1)) ^ (1 / (d : ℝ)) / Real.sqrt Real.pi
        ≤ (2 * Real.sqrt d) / Real.sqrt Real.pi := by gcongr
      _ = (2 / Real.sqrt Real.pi) * Real.sqrt d := by ring

end EuclideanUnitBallScaling

section JohnPositionCubeScaling

/-- **Symmetric John-position volume ratio scaling on `n ^ 3`-dimensional spaces.** There exist
universal constants `0 < c₁ ≤ c₂` such that for every `n ≥ 1`, every finite-dimensional real
normed space `E`, and every linear equivalence `e : EuclideanSpace ℝ (Fin (n ^ 3)) ≃ₗ[ℝ] E` whose
rescaled map `‖eCLM‖⁻¹ • e` is a maximal-volume ellipsoid, `NormedSpace.volumeRatio E` satisfies
`c₁ * n ^ (3 / 2 : ℝ) * vol(e ⁻¹' B_E) ^ (1 / n ^ 3) * ‖eCLM‖ ≤ volumeRatio E ≤`
`c₂ * n ^ (3 / 2 : ℝ) * vol(e ⁻¹' B_E) ^ (1 / n ^ 3) * ‖eCLM‖`. -/
theorem exists_johnPosition_volumeRatio_cube_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
          (e : EuclideanSpace ℝ (Fin (n ^ 3)) ≃ₗ[ℝ] E)
          (he : 0 < ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖),
          (e.toContinuousLinearEquiv.trans
            (ContinuousLinearEquiv.smulLeft
              (Units.mk0 ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖⁻¹
                (inv_ne_zero he.ne')))).IsMaxVolumeEllipsoid →
            c₁ * (n : ℝ) ^ (3 / 2 : ℝ) *
              (MeasureTheory.volume.real (e ⁻¹' Metric.closedBall (0 : E) 1)) ^
                (1 / (n ^ 3 : ℝ)) *
              ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ volumeRatio E ∧
            volumeRatio E ≤
              c₂ * (n : ℝ) ^ (3 / 2 : ℝ) *
                (MeasureTheory.volume.real (e ⁻¹' Metric.closedBall (0 : E) 1)) ^
                  (1 / (n ^ 3 : ℝ)) *
                ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
  obtain ⟨c₁, c₂, hc₁, _hc₂, hball⟩ := exists_euclidean_unitBall_volume_rpow_bounds
  have hc₁₂ : c₁ ≤ c₂ := by
    have h1 := hball 1 le_rfl
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h1
    exact h1.1.trans h1.2
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun n hn {E} _ _ _ e he hS ↦ ?_⟩
  have hd : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
  have : Nonempty (Fin (n ^ 3)) := ⟨⟨0, hd⟩⟩
  have hvr := volumeRatio_eq_of_euclideanBall_johnEllipsoid e he hS
  simp only [Fintype.card_fin, Nat.cast_pow] at hvr
  obtain ⟨hlow, hup⟩ := hball (n ^ 3) hd
  simp only [Nat.cast_pow] at hlow hup
  have hsqrt : Real.sqrt ((n : ℝ) ^ 3) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rw [hsqrt] at hlow hup
  set A : ℝ := MeasureTheory.volume.real (e ⁻¹' Metric.closedBall (0 : E) 1)
  set B : ℝ := MeasureTheory.volume.real
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n ^ 3))) 1)
  set p : ℝ := 1 / (n : ℝ) ^ 3
  set r : ℝ := ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖
  have hA : 0 ≤ A := measureReal_nonneg
  have hB : 0 ≤ B := measureReal_nonneg
  have hvr_split : volumeRatio E = B ^ (-p) * (A ^ p * r) := by
    rw [hvr, Real.div_rpow hA hB, div_eq_mul_inv, ← Real.rpow_neg hB]
    ring
  have hfactor : 0 ≤ A ^ p * r :=
    mul_nonneg (Real.rpow_nonneg hA p) (norm_nonneg _)
  rw [hvr_split]
  constructor
  · calc c₁ * (n : ℝ) ^ (3 / 2 : ℝ) * A ^ p * r
        = (c₁ * (n : ℝ) ^ (3 / 2 : ℝ)) * (A ^ p * r) := by ring
      _ ≤ B ^ (-p) * (A ^ p * r) := mul_le_mul_of_nonneg_right hlow hfactor
  · calc B ^ (-p) * (A ^ p * r)
        ≤ (c₂ * (n : ℝ) ^ (3 / 2 : ℝ)) * (A ^ p * r) := mul_le_mul_of_nonneg_right hup hfactor
      _ = c₂ * (n : ℝ) ^ (3 / 2 : ℝ) * A ^ p * r := by ring

end JohnPositionCubeScaling

end NormedSpace
