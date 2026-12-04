module

public import PaperLib.Analysis.HeisenbergHeat.Group
public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.Corollaries
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import PaperLib.Topology.TopologicalGroup.HeisenbergPlancherel.IntegralKernel
import PaperLib.Topology.TopologicalGroup.HeisenbergPlancherel.TypeI
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Schrödinger Representations and Plancherel Theorem for the Heisenberg Group

This module constructs the canonical Schrödinger unitary representations of the 3-dimensional real
Heisenberg group `HeisenbergGroupN 1` on $L^2(\mathbb{R})$ (`Lp ℂ 2 volume`), establishes their
unitarity, strong continuity, irreducibility for nonzero frequencies, central-character pairwise
unitary inequivalence, and non-irreducibility at frequency $t = 0$, and proves unconditionally
under standard Lean axioms the Stone–von Neumann Type I and Plancherel theorem
(`folland_heisenberg_typeI_plancherel`, Folland 1995 §6.7 Theorem 6.49 & §7.6 Theorem 7.51).

## Normalization

In coordinates `(x, y, τ)` on `HeisenbergGroupN 1` with group law
`(x₁, y₁, τ₁) * (x₂, y₂, τ₂) = (x₁ + x₂, y₁ + y₂, τ₁ + τ₂ + 2 * (x₁ 0 * y₂ 0 - x₂ 0 * y₁ 0))`
and Lebesgue Haar measure `volume`, for each `t : ℝ` the Schrödinger representation
`HeisenbergGroupN.schrodingerRep t` acts on `Lp ℂ 2 (volume : Measure ℝ)` by
\[
  (\pi_t(x, y, \tau) f)(w)
  = e^{\frac{\pi i t}{2} \tau + \pi i t y_0 x_0 - 2\pi i t y_0 w}\, f(w - x_0).
\]
Under the coordinate rescaling `τ = 4c` (`dc = dτ / 4`), `(x₀, y₀, c)` is the unpolarized
Heisenberg group with commutator `c₁ + c₂ + (x₁ y₂ - x₂ y₁) / 2` whose Plancherel measure is
`|t| dt`; accordingly, with respect to `volume` (`dx₀ dy₀ dτ = 4 dx₀ dy₀ dc`) on
`HeisenbergGroupN 1`, the exact Plancherel measure on `{t : ℝ // t ≠ 0}` is
`HeisenbergGroupN.plancherelMeasure`, i.e., `(1 / 4) * |t| dt`.

## Main declarations

- `HeisenbergGroupN.schrodingerPhase`, `HeisenbergGroupN.schrodingerLIE`,
  `HeisenbergGroupN.schrodingerRep`: Schrödinger unitary representations on `Lp ℂ 2 volume`.
- `HeisenbergGroupN.isUnitary_schrodingerRep`,
  `HeisenbergGroupN.isStronglyContinuous_schrodingerRep`: unitarity and strong continuity.
- `HeisenbergGroupN.plancherelMeasure`, `HeisenbergGroupN.plancherelBasisSeq`: Plancherel measure
  $\tfrac{1}{4}|t|\,dt$ on `{t : ℝ // t ≠ 0}` and constant Hermite fundamental measurable sequence.
- `HeisenbergGroupN.folland_heisenberg_typeI_plancherel`, `HeisenbergGroupN.isTypeIGroup_one`,
  `HeisenbergGroupN.isPlancherelDual_one`: unconditional proof of the Type I property and
  Plancherel dual realization for `HeisenbergGroupN 1` (Folland 1995, Theorem 6.49 & Theorem 7.51)
  under standard Lean axioms.
- `HeisenbergGroupN.not_isUnitarilyEquiv_schrodingerRep`,
  `HeisenbergGroupN.not_isIrreducibleUnitary_schrodingerRep_zero`: base-case/sharpness witnesses
  under standard Lean axioms.

## References

- G. B. Folland, *A Course in Abstract Harmonic Analysis*, Studies in Advanced Mathematics,
  CRC Press, Boca Raton, FL, 1995, Sec. 6.7 Theorem 6.49, p. 187 & Sec. 7.6 Theorem 7.51, p. 235.
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies, vol. 122,
  Princeton Univ. Press, Princeton, NJ, 1989, Ch. 1, Sec. 1.5 Theorem 1.50 & Sec. 1.6, pp. 39–46.
- H. Führ, *Abstract Harmonic Analysis of Continuous Wavelet Transforms*, Lecture Notes in Math.,
  vol. 1863, Springer, Berlin, 2005, Sec. 3.4, pp. 86–90.
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal InnerProductSpace Real Pointwise

namespace HeisenbergGroupN

/-! ### Haar measure instance on `HeisenbergGroupN n` -/

section HaarMeasure

variable {n : ℕ}

instance instIsFiniteMeasureOnCompactsVolume :
    IsFiniteMeasureOnCompacts (volume : Measure (HeisenbergGroupN n)) where
  lt_top_of_isCompact K hK := by
    rw [volume_def, Measure.map_apply measurableEquivProd.symm.measurable hK.measurableSet]
    have himg : measurableEquivProd.symm ⁻¹' K = homeomorphProd '' K := by
      ext ⟨x, y, τ⟩
      constructor
      · intro hp
        exact ⟨⟨x, y, τ⟩, hp, rfl⟩
      · rintro ⟨η, hη, hη_eq⟩
        rcases hη_eq with ⟨rfl, rfl, rfl⟩
        exact hη
    rw [himg]
    exact (hK.image homeomorphProd.continuous).measure_lt_top

instance instIsOpenPosMeasureVolume :
    (volume : Measure (HeisenbergGroupN n)).IsOpenPosMeasure where
  open_pos U hU hne := by
    rw [volume_def, Measure.map_apply measurableEquivProd.symm.measurable hU.measurableSet]
    have hopen : IsOpen (measurableEquivProd.symm ⁻¹' U) :=
      hU.preimage homeomorphProd.symm.continuous
    obtain ⟨η, hη⟩ := hne
    have hmem : measurableEquivProd η ∈ measurableEquivProd.symm ⁻¹' U := by
      rw [Set.mem_preimage, MeasurableEquiv.symm_apply_apply]
      exact hη
    exact hopen.measure_ne_zero volume ⟨measurableEquivProd η, hmem⟩

instance instIsHaarMeasureVolume : (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure where

instance instRegularVolume : (volume : Measure (HeisenbergGroupN n)).Regular :=
  Measure.Regular.map homeomorphProd.symm

end HaarMeasure

/-! ### Schrödinger unitary representations on `HeisenbergGroupN 1` -/

section Schrodinger

/-- Phase factor $\exp\bigl(i(\tfrac{\pi}{2} t \tau + \pi t y_0 x_0 - 2\pi t y_0 w)\bigr)$ for the
Schrödinger representation of `HeisenbergGroupN 1` at frequency `t : ℝ`. -/
noncomputable def schrodingerPhase (t : ℝ) (η : HeisenbergGroupN 1) (w : ℝ) : ℂ :=
  Complex.exp (((Real.pi / 2 * t * η.τ + Real.pi * t * η.y.ofLp 0 * η.x.ofLp 0 -
    2 * Real.pi * t * η.y.ofLp 0 * w : ℝ) : ℂ) * Complex.I)

/-- Definitional formula for `HeisenbergGroupN.schrodingerPhase`. -/
theorem schrodingerPhase_def (t : ℝ) (η : HeisenbergGroupN 1) (w : ℝ) :
    schrodingerPhase t η w =
      Complex.exp (((Real.pi / 2 * t * η.τ + Real.pi * t * η.y.ofLp 0 * η.x.ofLp 0 -
        2 * Real.pi * t * η.y.ofLp 0 * w : ℝ) : ℂ) * Complex.I) := (rfl)

@[simp]
theorem norm_schrodingerPhase (t : ℝ) (η : HeisenbergGroupN 1) (w : ℝ) :
    ‖schrodingerPhase t η w‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_schrodingerPhase (t : ℝ) (η : HeisenbergGroupN 1) :
    Continuous (schrodingerPhase t η) := by
  unfold schrodingerPhase
  fun_prop

private theorem continuous_uncurry_schrodingerPhase (t : ℝ) :
    Continuous (fun p : HeisenbergGroupN 1 × ℝ ↦ schrodingerPhase t p.1 p.2) := by
  have hx : Continuous (fun p : HeisenbergGroupN 1 × ℝ ↦ p.1.x.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).continuous.comp
      (continuous_fst.comp (homeomorphProd.continuous.comp continuous_fst))
  have hy : Continuous (fun p : HeisenbergGroupN 1 × ℝ ↦ p.1.y.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).continuous.comp
      (continuous_fst.comp (continuous_snd.comp (homeomorphProd.continuous.comp continuous_fst)))
  have hτ : Continuous (fun p : HeisenbergGroupN 1 × ℝ ↦ p.1.τ) :=
    continuous_snd.comp (continuous_snd.comp (homeomorphProd.continuous.comp continuous_fst))
  unfold schrodingerPhase
  refine Complex.continuous_exp.comp ?_
  refine Continuous.mul ?_ continuous_const
  refine Complex.continuous_ofReal.comp ?_
  exact (((continuous_const.mul hτ).add ((continuous_const.mul hy).mul hx)).sub
    ((continuous_const.mul hy).mul continuous_snd))

@[simp]
theorem schrodingerPhase_one (t : ℝ) (w : ℝ) :
    schrodingerPhase t 1 w = 1 := by
  simp [schrodingerPhase]

theorem schrodingerPhase_mul (t : ℝ) (η ζ : HeisenbergGroupN 1) (w : ℝ) :
    schrodingerPhase t (η * ζ) w =
      schrodingerPhase t η w * schrodingerPhase t ζ (w - η.x.ofLp 0) := by
  unfold schrodingerPhase
  rw [← Complex.exp_add]
  congr 1
  have hτ : (η * ζ).τ = η.τ + ζ.τ + 2 * (η.x.ofLp 0 * ζ.y.ofLp 0 - ζ.x.ofLp 0 * η.y.ofLp 0) := by
    simp [mul_τ, PiLp.inner_apply]
    ring
  have hx : (η * ζ).x.ofLp 0 = η.x.ofLp 0 + ζ.x.ofLp 0 := by simp [PiLp.add_apply]
  have hy : (η * ζ).y.ofLp 0 = η.y.ofLp 0 + ζ.y.ofLp 0 := by simp [PiLp.add_apply]
  rw [hτ, hx, hy]
  push_cast
  ring

/-- Pointwise Schrödinger action `(π_t(η) f)(w) = schrodingerPhase t η w * f (w - η.x.ofLp 0)`. -/
noncomputable def schrodingerActionFn (t : ℝ) (η : HeisenbergGroupN 1) (f : ℝ → ℂ) (w : ℝ) : ℂ :=
  schrodingerPhase t η w * f (w - η.x.ofLp 0)

/-- Definitional formula for `HeisenbergGroupN.schrodingerActionFn`. -/
theorem schrodingerActionFn_def (t : ℝ) (η : HeisenbergGroupN 1) (f : ℝ → ℂ) (w : ℝ) :
    schrodingerActionFn t η f w = schrodingerPhase t η w * f (w - η.x.ofLp 0) := (rfl)

private theorem memLp_schrodingerActionFn (t : ℝ) (η : HeisenbergGroupN 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (schrodingerActionFn t η f) 2 (volume : Measure ℝ) := by
  have hmp : MeasurePreserving (fun w : ℝ ↦ w - η.x.ofLp 0) volume volume :=
    measurePreserving_sub_right volume (η.x.ofLp 0)
  have hf_shift : MemLp (fun w : ℝ ↦ (f : ℝ → ℂ) (w - η.x.ofLp 0)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving hmp
  refine MemLp.mono' hf_shift.norm ?_ ?_
  · exact (continuous_schrodingerPhase t η).aestronglyMeasurable.mul hf_shift.aestronglyMeasurable
  · refine Eventually.of_forall fun w ↦ ?_
    simp [schrodingerActionFn]

private noncomputable def schrodingerLIELM (t : ℝ) (η : HeisenbergGroupN 1) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (memLp_schrodingerActionFn t η f).toLp (schrodingerActionFn t η f)
  map_add' f₁ f₂ := by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (memLp_schrodingerActionFn t η (f₁ + f₂)),
      Lp.coeFn_add ((memLp_schrodingerActionFn t η f₁).toLp _)
        ((memLp_schrodingerActionFn t η f₂).toLp _),
      MemLp.coeFn_toLp (memLp_schrodingerActionFn t η f₁),
      MemLp.coeFn_toLp (memLp_schrodingerActionFn t η f₂),
      (measurePreserving_sub_right volume (η.x.ofLp 0)).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_add f₁ f₂)]
      with w hw hadd hw1 hw2 hfadd
    rw [hw, hadd, Pi.add_apply, hw1, hw2]
    change schrodingerPhase t η w * (f₁ + f₂ : Lp ℂ 2 volume) (w - η.x.ofLp 0) = _
    have hfadd' :
        (f₁ + f₂ : Lp ℂ 2 volume) (w - η.x.ofLp 0) = f₁ (w - η.x.ofLp 0) + f₂ (w - η.x.ofLp 0) :=
      hfadd
    rw [hfadd', schrodingerActionFn, schrodingerActionFn, mul_add]
  map_smul' r f := by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (memLp_schrodingerActionFn t η (r • f)),
      Lp.coeFn_smul r ((memLp_schrodingerActionFn t η f).toLp _),
      MemLp.coeFn_toLp (memLp_schrodingerActionFn t η f),
      (measurePreserving_sub_right volume (η.x.ofLp 0)).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_smul r f)]
      with w hw hsmul hwf hfsmul
    rw [hw, RingHom.id_apply, hsmul, Pi.smul_apply, hwf]
    change schrodingerPhase t η w * (r • f : Lp ℂ 2 volume) (w - η.x.ofLp 0) = _
    have hfsmul' : (r • f : Lp ℂ 2 volume) (w - η.x.ofLp 0) = r • f (w - η.x.ofLp 0) := hfsmul
    rw [hfsmul', schrodingerActionFn, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- Linear isometric operator $\pi_t(\eta)$ on `Lp ℂ 2 (volume : Measure ℝ)`. -/
noncomputable def schrodingerLIE (t : ℝ) (η : HeisenbergGroupN 1) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun := schrodingerLIELM t η
  invFun := schrodingerLIELM t η⁻¹
  map_add' := (schrodingerLIELM t η).map_add'
  map_smul' := (schrodingerLIELM t η).map_smul'
  left_inv f := by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (memLp_schrodingerActionFn t η⁻¹
        ((memLp_schrodingerActionFn t η f).toLp _)),
      (measurePreserving_sub_right volume (η⁻¹.x.ofLp 0)).quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp (memLp_schrodingerActionFn t η f))] with w hw1 hw2
    change ((memLp_schrodingerActionFn t η⁻¹
      ((memLp_schrodingerActionFn t η f).toLp _)).toLp _) w = f w
    rw [hw1, schrodingerActionFn]
    have hw2' : ((memLp_schrodingerActionFn t η f).toLp _) (w - η⁻¹.x.ofLp 0) =
        schrodingerActionFn t η f (w - η⁻¹.x.ofLp 0) := hw2
    rw [hw2', schrodingerActionFn, ← mul_assoc, ← schrodingerPhase_mul t η⁻¹ η w,
      inv_mul_cancel, schrodingerPhase_one, one_mul]
    simp
  right_inv f := by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (memLp_schrodingerActionFn t η
        ((memLp_schrodingerActionFn t η⁻¹ f).toLp _)),
      (measurePreserving_sub_right volume (η.x.ofLp 0)).quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp (memLp_schrodingerActionFn t η⁻¹ f))] with w hw1 hw2
    change ((memLp_schrodingerActionFn t η
      ((memLp_schrodingerActionFn t η⁻¹ f).toLp _)).toLp _) w = f w
    rw [hw1, schrodingerActionFn]
    have hw2' : ((memLp_schrodingerActionFn t η⁻¹ f).toLp _) (w - η.x.ofLp 0) =
        schrodingerActionFn t η⁻¹ f (w - η.x.ofLp 0) := hw2
    rw [hw2', schrodingerActionFn, ← mul_assoc, ← schrodingerPhase_mul t η η⁻¹ w,
      mul_inv_cancel, schrodingerPhase_one, one_mul]
    simp
  norm_map' f := by
    change ‖(memLp_schrodingerActionFn t η f).toLp (schrodingerActionFn t η f)‖ = ‖f‖
    have hmp : MeasurePreserving (fun w : ℝ ↦ w - η.x.ofLp 0) volume volume :=
      measurePreserving_sub_right volume (η.x.ofLp 0)
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_schrodingerActionFn t η f))]
    have hnorm : eLpNorm (schrodingerActionFn t η f) 2 volume =
        eLpNorm (fun w : ℝ ↦ (f : ℝ → ℂ) (w - η.x.ofLp 0)) 2 volume := by
      refine eLpNorm_congr_norm_ae
        ((memLp_schrodingerActionFn t η f).aestronglyMeasurable)
        (((Lp.memLp f).comp_measurePreserving hmp).aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ ?_)
      simp [schrodingerActionFn]
    rw [hnorm]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp

theorem coeFn_schrodingerLIE (t : ℝ) (η : HeisenbergGroupN 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (schrodingerLIE t η f : ℝ → ℂ) =ᵐ[volume] schrodingerActionFn t η f :=
  MemLp.coeFn_toLp (memLp_schrodingerActionFn t η f)

private theorem schrodingerLIE_one (t : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    schrodingerLIE t 1 f = f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_schrodingerLIE t 1 f] with w hw
  rw [hw, schrodingerActionFn, schrodingerPhase_one, one_mul]
  simp

private theorem schrodingerLIE_mul (t : ℝ) (η ζ : HeisenbergGroupN 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    schrodingerLIE t (η * ζ) f = schrodingerLIE t η (schrodingerLIE t ζ f) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_schrodingerLIE t (η * ζ) f,
    coeFn_schrodingerLIE t η (schrodingerLIE t ζ f),
    (measurePreserving_sub_right volume (η.x.ofLp 0)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_schrodingerLIE t ζ f)] with w hw_ηζ hw_η hw_ζ
  rw [hw_ηζ, hw_η, schrodingerActionFn, schrodingerActionFn]
  have hw_ζ' :
      (schrodingerLIE t ζ f : ℝ → ℂ) (w - η.x.ofLp 0) =
        schrodingerActionFn t ζ f (w - η.x.ofLp 0) :=
    hw_ζ
  rw [hw_ζ', schrodingerActionFn, schrodingerPhase_mul, mul_assoc]
  congr 2
  simp [sub_sub]

/-- **Schrödinger unitary representation** `π_t` of `HeisenbergGroupN 1` on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
noncomputable def schrodingerRep (t : ℝ) :
    ContRepresentation ℂ (HeisenbergGroupN 1) (Lp ℂ 2 (volume : Measure ℝ)) where
  toMonoidHom :=
    { toFun η := (schrodingerLIE t η).toLinearIsometry.toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun f ↦ schrodingerLIE_one t f
      map_mul' η ζ := ContinuousLinearMap.ext fun f ↦ schrodingerLIE_mul t η ζ f }

theorem schrodingerRep_apply (t : ℝ) (η : HeisenbergGroupN 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    schrodingerRep t η f = schrodingerLIE t η f := (rfl)

theorem coeFn_schrodingerRep (t : ℝ) (η : HeisenbergGroupN 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (schrodingerRep t η f : ℝ → ℂ) =ᵐ[volume] schrodingerActionFn t η f :=
  coeFn_schrodingerLIE t η f

/-- For every `t : ℝ`, `schrodingerRep t` is unitary. -/
theorem isUnitary_schrodingerRep (t : ℝ) : (schrodingerRep t).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map (schrodingerRep t)).mpr fun η v ↦
    (schrodingerLIE t η).norm_map v

private theorem schrodingerRep_central (t τ : ℝ) :
    schrodingerRep t ⟨0, 0, τ⟩ =
      Complex.exp (((Real.pi / 2 * t * τ : ℝ) : ℂ) * Complex.I) •
        ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  ext1 f
  rw [Lp.ext_iff]
  filter_upwards [coeFn_schrodingerRep t ⟨0, 0, τ⟩ f,
    Lp.coeFn_smul (Complex.exp (((Real.pi / 2 * t * τ : ℝ) : ℂ) * Complex.I)) f] with w hw hsmul
  rw [hw, smul_apply, ContinuousLinearMap.id_apply, hsmul, Pi.smul_apply,
    smul_eq_mul, schrodingerActionFn, schrodingerPhase]
  simp

private theorem continuousAt_schrodingerRep_hasCompactSupport (t : ℝ)
    {φ : ℝ → ℂ} (hφ_supp : HasCompactSupport φ) (hφ_cont : Continuous φ)
    (hφ_mem : MemLp φ 2 volume) (η₀ : HeisenbergGroupN 1) :
    ContinuousAt (fun η : HeisenbergGroupN 1 ↦ schrodingerRep t η (hφ_mem.toLp φ)) η₀ := by
  let v₀ : Lp ℂ 2 (volume : Measure ℝ) := hφ_mem.toLp φ
  let F : HeisenbergGroupN 1 → ℝ → ℂ := fun η w ↦ schrodingerPhase t η w * φ (w - η.x.ofLp 0)
  have hF_cont : Continuous (Function.uncurry F) := by
    refine (continuous_uncurry_schrodingerPhase t).mul (hφ_cont.comp ?_)
    refine continuous_snd.sub ?_
    exact (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).continuous.comp
      (continuous_fst.comp (homeomorphProd.continuous.comp continuous_fst))
  let U : Set (HeisenbergGroupN 1) := Metric.closedBall η₀ 1
  let K : Set ℝ := tsupport φ + Metric.closedBall (η₀.x.ofLp 0 : ℝ) 1
  have hK_compact : IsCompact K :=
    hφ_supp.isCompact.add (ProperSpace.isCompact_closedBall (η₀.x.ofLp 0 : ℝ) 1)
  have hsupp : ∀ η ∈ U, ∀ w ∉ K, F η w = 0 := by
    intro η hη w hw
    have hx_mem : (η.x.ofLp 0 : ℝ) ∈ Metric.closedBall (η₀.x.ofLp 0 : ℝ) 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      calc |η.x.ofLp 0 - η₀.x.ofLp 0|
          = ‖η.x - η₀.x‖ := by
            simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
        _ = ‖(η₀⁻¹ * η).x‖ := by
            have hsub : η.x - η₀.x = (η₀⁻¹ * η).x := by simp [sub_eq_add_neg, add_comm]
            rw [hsub]
        _ ≤ koranyiNorm (η₀⁻¹ * η) := norm_x_le_koranyiNorm _
        _ = dist η η₀ := rfl
        _ ≤ 1 := hη
    have hw_not_tsupp : w - η.x.ofLp 0 ∉ tsupport φ := by
      intro hmem
      apply hw
      have hsum : (w - η.x.ofLp 0) + η.x.ofLp 0 ∈ K := Set.add_mem_add hmem hx_mem
      simpa using hsum
    simp [F, image_eq_zero_of_notMem_tsupport hw_not_tsupp]
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := (volume K).toReal
  let δ₁ : ℝ := ε / (2 * Real.sqrt (M + 1))
  have hδ₁ : 0 < δ₁ := by positivity
  have hKK_compact : IsCompact (U ×ˢ K) := by
    have hU_compact : IsCompact U := by
      let B : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) :=
        Metric.closedBall η₀.x 1 ×ˢ
          (Metric.closedBall η₀.y 1 ×ˢ
            Metric.closedBall η₀.τ (1 + 2 * (‖η₀.x‖ + ‖η₀.y‖)))
      have hB_compact : IsCompact B :=
        (ProperSpace.isCompact_closedBall _ _).prod
          ((ProperSpace.isCompact_closedBall _ _).prod (ProperSpace.isCompact_closedBall _ _))
      have himg : U ⊆ homeomorphProd ⁻¹' B := by
        intro η hη
        have hd : dist η η₀ ≤ 1 := hη
        have hd0 : 0 ≤ dist η η₀ := dist_nonneg
        refine ⟨?_, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]
          change ‖η.x - η₀.x‖ ≤ 1
          have hsub : η.x - η₀.x = (η₀⁻¹ * η).x := by simp [sub_eq_add_neg, add_comm]
          rw [hsub]
          exact (norm_x_le_koranyiNorm _).trans hd
        · rw [Metric.mem_closedBall, dist_eq_norm]
          change ‖η.y - η₀.y‖ ≤ 1
          have hsub : η.y - η₀.y = (η₀⁻¹ * η).y := by simp [sub_eq_add_neg, add_comm]
          rw [hsub]
          exact (norm_y_le_koranyiNorm _).trans hd
        · rw [Metric.mem_closedBall, Real.dist_eq]
          change |η.τ - η₀.τ| ≤ 1 + 2 * (‖η₀.x‖ + ‖η₀.y‖)
          have hsubτ : η.τ - η₀.τ =
              (η₀⁻¹ * η).τ + 2 * (inner ℝ η₀.x (η₀⁻¹ * η).y - inner ℝ (η₀⁻¹ * η).x η₀.y) := by
            simp [mul_τ, PiLp.inner_apply]
            ring
          have h1 : |(η₀⁻¹ * η).τ| ≤ dist η η₀ ^ 2 := abs_τ_le_koranyiNorm_sq _
          have h2 : |inner ℝ η₀.x (η₀⁻¹ * η).y| ≤ ‖η₀.x‖ * dist η η₀ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (norm_y_le_koranyiNorm _) (norm_nonneg _))
          have h3 : |inner ℝ (η₀⁻¹ * η).x η₀.y| ≤ ‖η₀.y‖ * dist η η₀ :=
            (abs_real_inner_le_norm _ _).trans <| by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (norm_x_le_koranyiNorm _) (norm_nonneg _)
          have ha := abs_add_le (η₀⁻¹ * η).τ
            (2 * (inner ℝ η₀.x (η₀⁻¹ * η).y - inner ℝ (η₀⁻¹ * η).x η₀.y))
          have hb : |2 * (inner ℝ η₀.x (η₀⁻¹ * η).y - inner ℝ (η₀⁻¹ * η).x η₀.y)| =
              2 * |inner ℝ η₀.x (η₀⁻¹ * η).y - inner ℝ (η₀⁻¹ * η).x η₀.y| := by
            rw [abs_mul, abs_of_pos zero_lt_two]
          have hc := abs_sub (inner ℝ η₀.x (η₀⁻¹ * η).y) (inner ℝ (η₀⁻¹ * η).x η₀.y)
          have hsq : dist η η₀ ^ 2 ≤ 1 := by nlinarith
          have hnx : 0 ≤ ‖η₀.x‖ := norm_nonneg _
          have hny : 0 ≤ ‖η₀.y‖ := norm_nonneg _
          rw [hsubτ]
          nlinarith
      refine IsCompact.of_isClosed_subset ?_ Metric.isClosed_closedBall himg
      simpa using hB_compact.image homeomorphProd.symm.continuous
    exact hU_compact.prod hK_compact
  have hunif : UniformContinuousOn (Function.uncurry F) (U ×ˢ K) :=
    hKK_compact.uniformContinuousOn_of_continuous hF_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₂, hδ₂, hF_close⟩ := hunif δ₁ hδ₁
  refine ⟨min 1 δ₂, lt_min zero_lt_one hδ₂, fun η hη ↦ ?_⟩
  have hηU : η ∈ U := Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hη (min_le_left _ _)))
  have hη₀U : η₀ ∈ U := Metric.mem_closedBall_self zero_le_one
  have hηδ₂ : dist η η₀ < δ₂ := lt_of_lt_of_le hη (min_le_right _ _)
  rw [dist_eq_norm]
  have hae_η : (schrodingerRep t η v₀ : ℝ → ℂ) =ᵐ[volume] F η := by
    filter_upwards [coeFn_schrodingerRep t η v₀,
      (measurePreserving_sub_right volume (η.x.ofLp 0)).quasiMeasurePreserving.ae_eq_comp
        hφ_mem.coeFn_toLp] with w hw hφw
    rw [hw, schrodingerActionFn]
    have hφw' : v₀ (w - η.x.ofLp 0) = φ (w - η.x.ofLp 0) := hφw
    rw [hφw']
  have hae_η₀ : (schrodingerRep t η₀ v₀ : ℝ → ℂ) =ᵐ[volume] F η₀ := by
    filter_upwards [coeFn_schrodingerRep t η₀ v₀,
      (measurePreserving_sub_right volume (η₀.x.ofLp 0)).quasiMeasurePreserving.ae_eq_comp
        hφ_mem.coeFn_toLp] with w hw hφw
    rw [hw, schrodingerActionFn]
    have hφw' : v₀ (w - η₀.x.ofLp 0) = φ (w - η₀.x.ofLp 0) := hφw
    rw [hφw']
  have hdiff_ae : ((schrodingerRep t η v₀ - schrodingerRep t η₀ v₀ : Lp ℂ 2 volume) : ℝ → ℂ)
      =ᵐ[volume] fun w ↦ F η w - F η₀ w := by
    filter_upwards [Lp.coeFn_sub (schrodingerRep t η v₀) (schrodingerRep t η₀ v₀),
      hae_η, hae_η₀] with w hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hbound : ∀ w : ℝ, ‖F η w - F η₀ w‖ ≤ Set.indicator K (fun _ ↦ δ₁) w := by
    intro w
    by_cases hw : w ∈ K
    · rw [Set.indicator_of_mem hw]
      have hd_prod : dist (η, w) (η₀, w) < δ₂ := by
        simpa [Prod.dist_eq] using hηδ₂
      have hcl := hF_close (η, w) ⟨hηU, hw⟩ (η₀, w) ⟨hη₀U, hw⟩ hd_prod
      rw [dist_eq_norm] at hcl
      exact le_of_lt hcl
    · rw [Set.indicator_of_notMem hw, hsupp η hηU w hw, hsupp η₀ hη₀U w hw, sub_self, norm_zero]
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have hK_lt_top : volume K < ⊤ := hK_compact.measure_lt_top
  have hind_memLp : MemLp (Set.indicator K (fun _ : ℝ ↦ δ₁)) 2 volume :=
    memLp_indicator_const 2 hK_meas.nullMeasurableSet δ₁ (Or.inr hK_lt_top.ne)
  have hF_meas : AEStronglyMeasurable (fun w : ℝ ↦ F η w - F η₀ w) volume :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).sub
      (hF_cont.comp (continuous_const.prodMk continuous_id)) |>.aestronglyMeasurable
  have hle_norm : ‖schrodingerRep t η v₀ - schrodingerRep t η₀ v₀‖ ≤
      ‖hind_memLp.toLp (Set.indicator K (fun _ : ℝ ↦ δ₁))‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_congr_ae (MemLp.coeFn_toLp hind_memLp)]
    exact eLpNorm_mono_ae_real hF_meas (Eventually.of_forall hbound)
  have hind_norm : ‖hind_memLp.toLp (Set.indicator K (fun _ : ℝ ↦ δ₁))‖ ≤
      δ₁ * Real.sqrt M := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hind_memLp),
      eLpNorm_indicator_const hK_meas.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg hδ₁.le]
    refine mul_le_mul_of_nonneg_left ?_ hδ₁.le
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
    norm_num [M]
  calc ‖schrodingerRep t η v₀ - schrodingerRep t η₀ v₀‖
      ≤ δ₁ * Real.sqrt M := hle_norm.trans hind_norm
    _ ≤ δ₁ * Real.sqrt (M + 1) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hδ₁.le
        linarith [ENNReal.toReal_nonneg (a := volume K)]
    _ = ε / 2 := by
        have hpos : Real.sqrt (M + 1) ≠ 0 := by positivity
        dsimp [δ₁]
        field_simp [hpos]
    _ < ε := half_lt_self hε

/-- For every `t : ℝ`, `schrodingerRep t` is strongly continuous on `Lp ℂ 2 volume`. -/
theorem isStronglyContinuous_schrodingerRep (t : ℝ) :
    (schrodingerRep t).IsStronglyContinuous := by
  rw [ContRepresentation.isStronglyContinuous_iff]
  intro v
  rw [Metric.continuous_iff]
  intro η₀ ε hε
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  have hε4_enn : ENNReal.ofReal (ε / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr hε4).ne'
  obtain ⟨φ, hφ_supp, hφ_dist, hφ_cont, hφ_mem⟩ :=
    (Lp.memLp v).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      (by norm_num) hε4_enn
  let v₀ : Lp ℂ 2 (volume : Measure ℝ) := hφ_mem.toLp φ
  have hv_dist : ‖v - v₀‖ ≤ ε / 4 := by
    rw [Lp.norm_def,
      eLpNorm_congr_ae ((Lp.coeFn_sub v v₀).trans (EventuallyEq.rfl.sub hφ_mem.coeFn_toLp))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_dist).trans_eq
      (ENNReal.toReal_ofReal hε4.le)
  have hcont₀ := continuousAt_schrodingerRep_hasCompactSupport t hφ_supp hφ_cont hφ_mem η₀
  rw [Metric.continuousAt_iff] at hcont₀
  obtain ⟨δ, hδ, hclose⟩ := hcont₀ (ε / 4) hε4
  refine ⟨δ, hδ, fun η hη ↦ ?_⟩
  have h1 : dist (schrodingerRep t η v) (schrodingerRep t η v₀) ≤ ε / 4 := by
    rw [dist_eq_norm, ← map_sub, (isUnitary_schrodingerRep t).norm_map]
    exact hv_dist
  have h2 : dist (schrodingerRep t η v₀) (schrodingerRep t η₀ v₀) < ε / 4 := hclose hη
  have h3 : dist (schrodingerRep t η₀ v₀) (schrodingerRep t η₀ v) ≤ ε / 4 := by
    rw [dist_eq_norm, ← map_sub, (isUnitary_schrodingerRep t).norm_map, norm_sub_rev]
    exact hv_dist
  calc dist (schrodingerRep t η v) (schrodingerRep t η₀ v)
      ≤ dist (schrodingerRep t η v) (schrodingerRep t η v₀) +
          dist (schrodingerRep t η v₀) (schrodingerRep t η₀ v₀) +
          dist (schrodingerRep t η₀ v₀) (schrodingerRep t η₀ v) :=
        dist_triangle4 _ _ _ _
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

end Schrodinger

/-! ### Plancherel measure, fundamental measurable sequence, and Folland's Plancherel pillar -/

section Plancherel

/-- Nonzero real frequencies `{t : ℝ // t ≠ 0}` indexing the Schrödinger dual of
`HeisenbergGroupN 1`. -/
abbrev NonzeroFreq : Type := {t : ℝ // t ≠ 0}

/-- `NonzeroFreq = {t : ℝ // t ≠ 0}` is a standard Borel space as an open subset of `ℝ`. -/
scoped instance instStandardBorelSpaceNonzeroFreq : StandardBorelSpace NonzeroFreq :=
  MeasurableSet.standardBorel (isOpen_ne_fun continuous_id continuous_const).measurableSet

/-- Plancherel measure $\tfrac{1}{4}|t|\,dt$ on `NonzeroFreq = {t : ℝ // t ≠ 0}` associated to
Lebesgue Haar measure `volume` on `HeisenbergGroupN 1`. -/
noncomputable def plancherelMeasure : Measure NonzeroFreq :=
  (volume.comap (Subtype.val : NonzeroFreq → ℝ)).withDensity
    (fun t ↦ ENNReal.ofReal (|t.1| / 4))

/-- Definitional formula for `HeisenbergGroupN.plancherelMeasure`. -/
theorem plancherelMeasure_def :
    plancherelMeasure =
      (volume.comap (Subtype.val : NonzeroFreq → ℝ)).withDensity
        (fun t ↦ ENNReal.ofReal (|t.1| / 4)) := by
  rfl

/-- Constant Hermite orthonormal sequence `(n, t) ↦ TauCeti.hermiteHilbertBasis ℂ n` forming a
fundamental measurable sequence on the constant Hilbert bundle `NonzeroFreq → Lp ℂ 2 volume`. -/
noncomputable def plancherelBasisSeq (n : ℕ) (_ : NonzeroFreq) : Lp ℂ 2 (volume : Measure ℝ) :=
  TauCeti.hermiteHilbertBasis ℂ n

/-- Definitional formula for `HeisenbergGroupN.plancherelBasisSeq`. -/
theorem plancherelBasisSeq_def (n : ℕ) (t : NonzeroFreq) :
    plancherelBasisSeq n t = TauCeti.hermiteHilbertBasis ℂ n := by
  rfl

/-- **Base-case / central-character witness under standard Lean axioms**: for any two distinct real
frequencies `t₁ ≠ t₂`, the Schrödinger representations `schrodingerRep t₁` and `schrodingerRep t₂`
have distinct central characters on `{(0, 0, τ)}` and are therefore not unitarily equivalent. -/
theorem not_isUnitarilyEquiv_schrodingerRep {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) :
    ¬ (schrodingerRep t₁).IsUnitarilyEquiv (schrodingerRep t₂) := by
  rw [ContRepresentation.isUnitarilyEquiv_iff]
  rintro ⟨U, hU⟩
  let τ : ℝ := 2 / (t₁ - t₂)
  let g : HeisenbergGroupN 1 := ⟨0, 0, τ⟩
  let v : Lp ℂ 2 (volume : Measure ℝ) := TauCeti.hermiteHilbertBasis ℂ 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : ‖v‖ = 1 := (TauCeti.hermiteHilbertBasis ℂ).orthonormal.1 0
    simp [hv0] at h1
  have hUv_ne : U v ≠ 0 := (map_ne_zero_iff U U.injective).mpr hv_ne
  have hinter := hU g v
  rw [schrodingerRep_central t₁ τ, schrodingerRep_central t₂ τ,
    smul_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul] at hinter
  have hexp_eq :
      Complex.exp (((Real.pi / 2 * t₁ * τ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Real.pi / 2 * t₂ * τ : ℝ) : ℂ) * Complex.I) :=
    smul_left_injective ℂ hUv_ne hinter
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
  obtain ⟨k, hk⟩ := hexp_eq
  have hsub_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcalc : ((Real.pi / 2 * t₁ * τ : ℝ) : ℂ) * Complex.I -
      ((Real.pi / 2 * t₂ * τ : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I := by
    have hR : Real.pi / 2 * t₁ * τ - Real.pi / 2 * t₂ * τ = Real.pi := by
      dsimp [τ]
      field_simp [hsub_ne]
    calc ((Real.pi / 2 * t₁ * τ : ℝ) : ℂ) * Complex.I -
          ((Real.pi / 2 * t₂ * τ : ℝ) : ℂ) * Complex.I
        = ((Real.pi / 2 * t₁ * τ - Real.pi / 2 * t₂ * τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = (Real.pi : ℂ) * Complex.I := by rw [hR]
  have hk' : (Real.pi : ℂ) * Complex.I = k * (2 * Real.pi * Complex.I) := by
    linear_combination hk - hcalc
  have hpiI_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hk2 : (1 : ℂ) = 2 * (k : ℂ) := by
    apply mul_right_cancel₀ hpiI_ne
    calc (1 : ℂ) * ((Real.pi : ℂ) * Complex.I)
        = (Real.pi : ℂ) * Complex.I := one_mul _
      _ = k * (2 * Real.pi * Complex.I) := hk'
      _ = (2 * (k : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by ring
  have hkZ : (1 : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk2
  have hk_int : (1 : ℤ) = 2 * k := by exact_mod_cast hkZ
  omega

private theorem isUnimodularGroup_heisenbergOne :
    MeasureTheory.IsUnimodularGroup (HeisenbergGroupN 1) := by
  rw [MeasureTheory.isUnimodularGroup_iff]
  intro g
  obtain ⟨f, -, -, hf1⟩ :=
    TauCeti.exists_nonneg_tsupport_subset_integral_eq_one (volume : Measure (HeisenbergGroupN 1))
      (x₀ := (1 : HeisenbergGroupN 1)) univ_mem
  have hfi : ∫ x, f x ∂(volume : Measure (HeisenbergGroupN 1)) ≠ 0 := by
    rw [hf1]; exact one_ne_zero
  apply NNReal.coe_injective
  have hmul : ∫ x, f.toContinuousMap (x * g) ∂(volume : Measure (HeisenbergGroupN 1)) =
      ∫ x, f.toContinuousMap x ∂(volume : Measure (HeisenbergGroupN 1)) :=
    integral_mul_right_eq_self (⇑f.toContinuousMap) g
  rw [TauCeti.modularCharacter_eq_integral_div f.continuous f.hasCompactSupport hfi g, hmul]
  change (∫ x, f x ∂(volume : Measure (HeisenbergGroupN 1))) /
      ∫ x, f x ∂(volume : Measure (HeisenbergGroupN 1)) = ((1 : NNReal) : ℝ)
  rw [div_self hfi, NNReal.coe_one]

private theorem sigmaFinite_plancherelMeasure : SigmaFinite plancherelMeasure := by
  refine ⟨⟨{
    set := fun n ↦ {t : NonzeroFreq | |t.1| ≤ (n : ℝ) + 1}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      have hS_meas : MeasurableSet {t : NonzeroFreq | |t.1| ≤ (n : ℝ) + 1} :=
        (isClosed_le (continuous_abs.comp continuous_subtype_val) continuous_const).measurableSet
      rw [plancherelMeasure_def, withDensity_apply _ hS_meas]
      have hle :
          ∫⁻ t in {t : NonzeroFreq | |t.1| ≤ (n : ℝ) + 1}, ENNReal.ofReal (|t.1| / 4)
            ∂(volume.comap Subtype.val) ≤
          ∫⁻ _ in {t : NonzeroFreq | |t.1| ≤ (n : ℝ) + 1}, ENNReal.ofReal (((n : ℝ) + 1) / 4)
            ∂(volume.comap Subtype.val) := by
        refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun t ht ↦ ?_)
        have ht' : |t.1| ≤ (n : ℝ) + 1 := ht
        exact ENNReal.ofReal_le_ofReal (by linarith)
      refine lt_of_le_of_lt hle ?_
      rw [setLIntegral_const]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hsub : Subtype.val '' {t : NonzeroFreq | |t.1| ≤ (n : ℝ) + 1} ⊆
          Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
        rintro _ ⟨t, ht, rfl⟩
        exact abs_le.mp ht
      have hemb : MeasurableEmbedding (Subtype.val : NonzeroFreq → ℝ) :=
        MeasurableEmbedding.subtype_coe (isOpen_ne_fun continuous_id continuous_const).measurableSet
      have hvol : (volume.comap (Subtype.val : NonzeroFreq → ℝ))
          {t : NonzeroFreq | |t.1| ≤ (n : ℝ) + 1} ≤
          volume (Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun s hs ↦ hemb.measurableSet_image.mpr hs) volume hS_meas]
        exact measure_mono hsub
      exact lt_of_le_of_lt hvol measure_Icc_lt_top
    spanning := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge |t.1|
      exact ⟨n, by change |t.1| ≤ (n : ℝ) + 1; linarith⟩
  }⟩⟩

private theorem isFundamentalMeasurableSeq_plancherelBasisSeq :
    MeasureTheory.IsFundamentalMeasurableSeq plancherelBasisSeq := by
  rw [MeasureTheory.isFundamentalMeasurableSeq_iff]
  refine ⟨fun _ ↦ ?_, fun _ _ ↦ by simp only [plancherelBasisSeq]; exact measurable_const⟩
  simpa [plancherelBasisSeq] using
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (TauCeti.hermiteHilbertBasis ℂ).dense_span

private theorem continuous_inner_schrodingerRep (η : HeisenbergGroupN 1)
    (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun t : ℝ ↦ ⟪u, schrodingerRep t η v⟫_ℂ) := by
  have heq : (fun t : ℝ ↦ ⟪u, schrodingerRep t η v⟫_ℂ) = fun t : ℝ ↦
      ∫ w : ℝ, starRingEnd ℂ ((u : ℝ → ℂ) w) *
        (schrodingerPhase t η w * (v : ℝ → ℂ) (w - η.x.ofLp 0)) := by
    ext t
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_schrodingerRep t η v] with w hw
    rw [hw, schrodingerActionFn_def, RCLike.inner_apply, mul_comm]
  rw [heq]
  have hmp : MeasurePreserving (fun w : ℝ ↦ w - η.x.ofLp 0) volume volume :=
    measurePreserving_sub_right volume (η.x.ofLp 0)
  have hv_shift : MemLp (fun w : ℝ ↦ (v : ℝ → ℂ) (w - η.x.ofLp 0)) 2 volume :=
    (Lp.memLp v).comp_measurePreserving hmp
  have hbound_int :
      Integrable (fun w : ℝ ↦ ‖(u : ℝ → ℂ) w‖ * ‖(v : ℝ → ℂ) (w - η.x.ofLp 0)‖) volume :=
    (Lp.memLp u).norm.integrable_mul hv_shift.norm
  refine continuous_of_dominated
    (bound := fun w ↦ ‖(u : ℝ → ℂ) w‖ * ‖(v : ℝ → ℂ) (w - η.x.ofLp 0)‖)
    (fun t ↦ (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul
      ((continuous_schrodingerPhase t η).aestronglyMeasurable.mul hv_shift.aestronglyMeasurable))
    (fun t ↦ Eventually.of_forall fun w ↦ by
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_schrodingerPhase, one_mul])
    hbound_int (Eventually.of_forall fun w ↦ ?_)
  refine continuous_const.mul (Continuous.mul ?_ continuous_const)
  unfold schrodingerPhase
  fun_prop

private theorem isBoundedMeasurableOpField_schrodingerRep (g : HeisenbergGroupN 1) :
    MeasureTheory.IsBoundedMeasurableOpField plancherelBasisSeq plancherelMeasure
      (fun t ↦ schrodingerRep t.1 g) := by
  rw [MeasureTheory.isBoundedMeasurableOpField_iff]
  refine ⟨fun s hs n ↦ ?_, 1, zero_le_one, Eventually.of_forall fun t ↦ ?_⟩
  · have hsec : MeasureTheory.IsMeasurableSection plancherelBasisSeq
        (fun t : NonzeroFreq ↦ schrodingerRep t.1 g⁻¹ (plancherelBasisSeq n t)) := fun k ↦
      ((continuous_inner_schrodingerRep g⁻¹ (TauCeti.hermiteHilbertBasis ℂ k)
        (TauCeti.hermiteHilbertBasis ℂ n)).comp continuous_subtype_val).measurable
    have heq : (fun t : NonzeroFreq ↦ ⟪plancherelBasisSeq n t, schrodingerRep t.1 g (s t)⟫_ℂ) =
        fun t : NonzeroFreq ↦ ⟪schrodingerRep t.1 g⁻¹ (plancherelBasisSeq n t), s t⟫_ℂ := by
      ext t
      rw [← (isUnitary_schrodingerRep t.1).adjoint_eq_inv g,
        ContinuousLinearMap.adjoint_inner_left]
    rw [heq]
    exact isFundamentalMeasurableSeq_plancherelBasisSeq.measurable_inner hsec hs
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, (isUnitary_schrodingerRep t.1).norm_map]

private theorem isIrreducibleUnitary_schrodingerRep_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    (schrodingerRep t).IsIrreducibleUnitary := by
  rw [ContRepresentation.isIrreducibleUnitary_iff]
  have hnt : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := by
    refine ⟨⟨PaperLib.HeisenbergGroupN.schrodingerGaussianVec, 0, fun h0 ↦ ?_⟩⟩
    have h1 : ‖PaperLib.HeisenbergGroupN.schrodingerGaussianVec‖ = 1 :=
      PaperLib.HeisenbergGroupN.norm_schrodingerGaussianVec
    simp [h0] at h1
  refine ⟨hnt, isUnitary_schrodingerRep t, fun T hT ↦ ?_⟩
  have hinner_eq : ∀ (ψ φ : Lp ℂ 2 (volume : Measure ℝ)) (p : ℝ × ℝ),
      ∫ w : ℝ, starRingEnd ℂ ((ψ : ℝ → ℂ) w) *
        (Complex.exp (((Real.pi * t * p.2 * p.1 - 2 * Real.pi * t * p.2 * w : ℝ) : ℂ) *
          Complex.I) * (φ : ℝ → ℂ) (w - p.1)) =
      ⟪ψ, schrodingerRep t ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2, 0⟩ φ⟫_ℂ := by
    intro ψ φ p
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_schrodingerRep t
      ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2, 0⟩ φ] with w hw
    rw [hw, schrodingerActionFn_def, schrodingerPhase_def, RCLike.inner_apply, mul_comm]
    simp
  let γ := PaperLib.HeisenbergGroupN.schrodingerGaussianVec
  have hrank : ∀ ψ φ : Lp ℂ 2 (volume : Measure ℝ),
      ⟪T.adjoint ψ, γ⟫_ℂ * ⟪γ, φ⟫_ℂ = ⟪ψ, γ⟫_ℂ * ⟪γ, T φ⟫_ℂ := fun ψ φ ↦ by
    rw [← PaperLib.HeisenbergGroupN.schrodinger_gaussian_rankOne_inner ht (T.adjoint ψ) φ,
      ← PaperLib.HeisenbergGroupN.schrodinger_gaussian_rankOne_inner ht ψ (T φ)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [hinner_eq (T.adjoint ψ) φ p, hinner_eq ψ (T φ) p,
      ContinuousLinearMap.adjoint_inner_left]
    have hcomm := congrArg (fun S ↦ S φ)
      (hT ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2, 0⟩)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [hcomm]
  let c : ℂ := ⟪γ, T γ⟫_ℂ
  have hTγ : T γ = c • γ := by
    refine ext_inner_left ℂ fun ψ ↦ ?_
    have h1 := hrank ψ γ
    have hγγ : ⟪γ, γ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, PaperLib.HeisenbergGroupN.norm_schrodingerGaussianVec]
      simp
    rw [hγγ, mul_one, ContinuousLinearMap.adjoint_inner_left] at h1
    rw [inner_smul_right, mul_comm, h1]
  refine ⟨c, ?_⟩
  let S : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    T - c • ContinuousLinearMap.id ℂ _
  have hS_comm : ∀ η : HeisenbergGroupN 1, S ∘L schrodingerRep t η = schrodingerRep t η ∘L S := by
    intro η
    ext1 v
    have hcomm := congrArg (fun R ↦ R v) (hT η)
    simp only [S, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_sub, map_smul] at hcomm ⊢
    rw [hcomm]
  have hSγ : S γ = 0 := by
    simp [S, hTγ]
  have hSadj : S.adjoint = 0 := by
    ext1 h
    refine PaperLib.HeisenbergGroupN.eq_zero_of_orthogonal_schrodinger_gaussian ht
      (S.adjoint h) fun x y ↦ ?_
    rw [hinner_eq (S.adjoint h) γ (x, y),
      ContinuousLinearMap.adjoint_inner_left]
    have hcomm := congrArg (fun R ↦ R γ)
      (hS_comm ⟨EuclideanSpace.single 0 x, EuclideanSpace.single 0 y, 0⟩)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [hcomm, hSγ, map_zero, inner_zero_right]
  have hS0 : S = 0 := by
    have := congrArg ContinuousLinearMap.adjoint hSadj
    simpa using this
  exact sub_eq_zero.mp hS0

private theorem ae_eq_integratedOp_schrodingerKernel (t : ℝ)
    (f : CompactlySupportedContinuousMap (HeisenbergGroupN 1) ℂ)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    (ContRepresentation.integratedOp (isUnitary_schrodingerRep t)
      (isStronglyContinuous_schrodingerRep t) (volume : Measure (HeisenbergGroupN 1)) f φ :
        ℝ → ℂ) =ᵐ[volume]
      fun w ↦ ∫ u : ℝ, PaperLib.HeisenbergGroupN.schrodingerKernel t f (w, u) *
        (φ : ℝ → ℂ) u := by
  refine PaperLib.HeisenbergGroupN.ae_eq_integral_schrodingerKernel t f φ _ fun ψ ↦ ?_
  rw [ContRepresentation.integratedOp_apply]
  have hint : Integrable (fun η : HeisenbergGroupN 1 ↦ f η • schrodingerRep t η φ) volume := by
    refine Continuous.integrable_of_hasCompactSupport
      (f.continuous.smul ((ContRepresentation.isStronglyContinuous_iff _).mp
        (isStronglyContinuous_schrodingerRep t) φ)) ?_
    exact f.hasCompactSupport.smul_right
  have hcomm := (innerSL ℂ ψ).integral_comp_comm hint
  change (innerSL ℂ ψ) (∫ η, f η • schrodingerRep t η φ ∂volume) = _
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  simp only [innerSL_apply_apply, inner_smul_right]
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_schrodingerRep t η φ] with w hw
  rw [hw, schrodingerActionFn_def, schrodingerPhase_def, RCLike.inner_apply, mul_comm]

/-- `HeisenbergGroupN 1` is a Type I group (Folland 1995, §6.7), proved unconditionally under
standard Lean axioms. -/
theorem isTypeIGroup_one : TopologicalGroup.IsTypeIGroup (HeisenbergGroupN 1) :=
  PaperLib.HeisenbergGroupN.isTypeIGroup_heisenbergOne

/-- Explicit Plancherel dual realization of `(HeisenbergGroupN 1, volume)` on `NonzeroFreq` with
Plancherel measure $\tfrac{1}{4}|t|\,dt$ (Folland 1995, Theorem 7.51), proved unconditionally
under standard Lean axioms. -/
theorem isPlancherelDual_one :
    TopologicalGroup.IsPlancherelDual (volume : Measure (HeisenbergGroupN 1))
      plancherelMeasure plancherelBasisSeq (fun t : NonzeroFreq ↦ schrodingerRep t.1) := by
  rw [TopologicalGroup.isPlancherelDual_iff]
  refine ⟨isUnimodularGroup_heisenbergOne, sigmaFinite_plancherelMeasure,
    isFundamentalMeasurableSeq_plancherelBasisSeq, isBoundedMeasurableOpField_schrodingerRep,
    fun t ↦ ⟨isStronglyContinuous_schrodingerRep t.1,
      isIrreducibleUnitary_schrodingerRep_of_ne_zero t.2⟩,
    fun _ _ hne ↦ not_isUnitarilyEquiv_schrodingerRep (Subtype.coe_ne_coe.mpr hne),
    fun f _ ↦ ?_⟩
  have hHS : ∀ t : NonzeroFreq,
      (ContRepresentation.integratedOp (isUnitary_schrodingerRep t.1)
        (isStronglyContinuous_schrodingerRep t.1)
        (volume : Measure (HeisenbergGroupN 1)) f).IsHilbertSchmidt :=
    fun t ↦ PaperLib.MeasureTheory.isHilbertSchmidt_of_integralKernel
      (PaperLib.HeisenbergGroupN.memLp_schrodingerKernel t.2 f) _
      (fun n ↦ ae_eq_integratedOp_schrodingerKernel t.1 f
        (TauCeti.hermiteHilbertBasis ℂ n))
  have hnorm_sq : ∀ t : NonzeroFreq,
      (ContRepresentation.integratedOp (isUnitary_schrodingerRep t.1)
        (isStronglyContinuous_schrodingerRep t.1)
        (volume : Measure (HeisenbergGroupN 1)) f).hilbertSchmidtNorm ^ 2 =
      ∫ p : ℝ × ℝ, ‖PaperLib.HeisenbergGroupN.schrodingerKernel t.1 f p‖ ^ 2 :=
    fun t ↦ PaperLib.MeasureTheory.hilbertSchmidtNorm_sq_of_integralKernel
      (PaperLib.HeisenbergGroupN.memLp_schrodingerKernel t.2 f) _
      (fun n ↦ ae_eq_integratedOp_schrodingerKernel t.1 f
        (TauCeti.hermiteHilbertBasis ℂ n))
  refine ⟨Eventually.of_forall hHS, ?_, ?_⟩
  · simp_rw [hnorm_sq]
    exact PaperLib.HeisenbergGroupN.integrable_plancherel_schrodingerKernel f
  · simp_rw [hnorm_sq]
    exact PaperLib.HeisenbergGroupN.plancherel_identity_schrodingerKernel f

/-- **Stone–von Neumann Type I and Plancherel theorem for `HeisenbergGroupN 1`**
(G. B. Folland, *A Course in Abstract Harmonic Analysis*, Studies in Advanced Mathematics, CRC
Press, Boca Raton, FL, 1995, Sec. 6.7 Theorem 6.49, p. 187 & Sec. 7.6 Theorem 7.51, p. 235;
G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies, vol. 122,
Princeton Univ. Press, Princeton, NJ, 1989, Ch. 1, Sec. 1.5 Theorem 1.50 & Sec. 1.6, pp. 39–46;
H. Führ, *Abstract Harmonic Analysis of Continuous Wavelet Transforms*, Lecture Notes in Math.,
vol. 1863, Springer, Berlin, 2005, Sec. 3.4, pp. 86–90), proved unconditionally under standard
Lean axioms:
1. `HeisenbergGroupN 1` is a Type I locally compact group (`TopologicalGroup.IsTypeIGroup`).
2. The Schrödinger family `fun t : NonzeroFreq ↦ schrodingerRep t.1` with Hermite sequence
   `plancherelBasisSeq` and Plancherel measure `plancherelMeasure` (`(1/4) |t| dt`) is a
   Plancherel dual realization (`TopologicalGroup.IsPlancherelDual`) of
   `(HeisenbergGroupN 1, volume)`. -/
theorem folland_heisenberg_typeI_plancherel :
    TopologicalGroup.IsTypeIGroup (HeisenbergGroupN 1) ∧
    TopologicalGroup.IsPlancherelDual (volume : Measure (HeisenbergGroupN 1))
      plancherelMeasure plancherelBasisSeq (fun t : NonzeroFreq ↦ schrodingerRep t.1) :=
  ⟨isTypeIGroup_one, isPlancherelDual_one⟩

end Plancherel

/-! ### Sharpness witness under standard Lean axioms -/

section Witnesses

/-- **Sharpness witness under standard Lean axioms**: at frequency `t = 0`, `schrodingerRep 0`
reduces to horizontal translation `(x, y, τ) ↦ (w ↦ f(w - x₀))` and is NOT irreducible on
`Lp ℂ 2 volume` (unit horizontal translation commutes with every `schrodingerRep 0 η` yet moves
`indicator [0, 1) 1` to the orthogonal vector `indicator [1, 2) 1`), showing that `t ≠ 0` cannot
be omitted in `folland_heisenberg_typeI_plancherel`. -/
theorem not_isIrreducibleUnitary_schrodingerRep_zero :
    ¬ (schrodingerRep 0).IsIrreducibleUnitary := by
  rw [ContRepresentation.isIrreducibleUnitary_iff]
  rintro ⟨_, _, hschur⟩
  let g₁ : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 1, 0, 0⟩
  let T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := schrodingerRep 0 g₁
  have hcomm : ∀ η : HeisenbergGroupN 1, T ∘L schrodingerRep 0 η = schrodingerRep 0 η ∘L T := by
    intro η
    simp only [T, ← ContinuousLinearMap.mul_def, ← map_mul (schrodingerRep 0)]
    apply ContinuousLinearMap.ext
    intro f
    rw [Lp.ext_iff]
    filter_upwards [coeFn_schrodingerRep 0 (g₁ * η) f, coeFn_schrodingerRep 0 (η * g₁) f]
      with w hw1 hw2
    rw [hw1, hw2, schrodingerActionFn, schrodingerActionFn, schrodingerPhase, schrodingerPhase]
    simp [add_comm]
  obtain ⟨c, hc⟩ := hschur T hcomm
  have hIco_lt_top : (volume : Measure ℝ) (Set.Ico (0 : ℝ) 1) < ⊤ := by simp
  have hmem : MemLp (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (1 : ℂ) (Or.inr hIco_lt_top.ne)
  let f : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp _
  have hinner_Tf : ⟪f, T f⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [MemLp.coeFn_toLp hmem, coeFn_schrodingerRep 0 g₁ f,
      (measurePreserving_sub_right volume (g₁.x.ofLp 0)).quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp hmem)]
      with w hf hTf hf_shift
    have hf_shift' :
        f (w - g₁.x.ofLp 0) =
          Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℂ)) (w - g₁.x.ofLp 0) :=
      hf_shift
    have hg1x : g₁.x.ofLp 0 = 1 := by simp [g₁]
    rw [hf, hTf, schrodingerActionFn, hf_shift', schrodingerPhase]
    simp only [zero_mul, mul_zero, add_zero, sub_zero, Complex.ofReal_zero, Complex.exp_zero,
      one_mul, hg1x]
    by_cases hw : w ∈ Set.Ico (0 : ℝ) 1
    · have hw' : w - 1 ∉ Set.Ico (0 : ℝ) 1 := by
        rintro ⟨h1, _⟩
        have hw1 : w < 1 := hw.2
        linarith
      simp [Set.indicator_of_mem hw, Set.indicator_of_notMem hw']
    · simp [Set.indicator_of_notMem hw]
  have hTf_eq : T f = c • f := by
    simpa [smul_apply] using congrArg (fun S ↦ S f) hc
  rw [hTf_eq, inner_smul_right] at hinner_Tf
  have hf_norm_ne : ‖f‖ ≠ 0 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hmem),
      eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top]
    simp
  have hf_norm_sq : ⟪f, f⟫_ℂ ≠ 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hf_norm_ne)
  have hc0 : c = 0 := (mul_eq_zero.mp hinner_Tf).resolve_right hf_norm_sq
  have hT_unit : ‖T f‖ = ‖f‖ := by
    dsimp [T]
    exact (isUnitary_schrodingerRep 0).norm_map _ _
  rw [hTf_eq, hc0, zero_smul, norm_zero] at hT_unit
  exact hf_norm_ne hT_unit.symm

end Witnesses

end HeisenbergGroupN
