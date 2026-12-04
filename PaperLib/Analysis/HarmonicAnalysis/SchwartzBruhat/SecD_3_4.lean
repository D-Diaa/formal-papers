module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_4.FourierMellin
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_4.SharpnessCore
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.ZPow

/-!
# Fourier–Mellin Calculus on Modulated Groups: Non-Vacuity, Specializations, and Sharpness

Umbrella module assembling the Fourier–Mellin theory for strip-weighted Schwartz spaces on
commutative locally compact second-countable topological groups equipped with a modulation
(`PaperLib.LocallyConvex.ModulatedGroup`), together with general non-vacuity and unbounded-symbol
witnesses, concrete specializations, and an open-strip sharpness counterexample:

* **General non-vacuity and unbounded-symbol witnesses**: exact evaluation and nonvanishing of
  `fourierMellin M μ (gaussianStripFun M I) 1`, and unboundedness of `‖symbol (dirDerivOp
  M.expOneParam) c‖` along every vertical strip fiber `M.quasiCharStripFiber (Set.Icc a b) ω`.
* **Positive real multiplicative group `ℝ≥0ˣ`**: the Euler operator `rPosEulerOp`, identification of
  `fourierMellin ModulatedGroup.nnrealUnits μ ϕ` with a positive scalar multiple of the classical
  Mellin transform `MeasureTheory.mellin (rPosToRealFun ϕ)`, and uniform rapid decay in `‖s‖` on
  closed vertical strips.
* **Torus × `ℝ>0` (`Circle × ℝ≥0ˣ`)**: rotational derivative operator `circleProdRPosCircleDerivOp`,
  integer unitary characters `zpowNormOneChar m`, exact symbols `2π i m`, and uniform rapid decay in
  `2π |m|` across closed vertical strips.
* **Idele class group `C_K` of a number field `K`**: uniform Riemann–Lebesgue estimates on closed
  strips and on compact subintervals of general strips for `ModulatedGroup.ideleClassGroup K w`.
* **Open-strip sharpness on `ℝ≥0ˣ`**: construction of the explicit strip-weighted Schwartz function
  `sharpStripFun : StripSchwartzFun ModulatedGroup.nnrealUnits (Set.Ioo 0 1)` and proof that no
  uniform `C / ‖symbol rPosEulerOp c‖` bound holds on the unshrunk open strip `I = (0, 1)`, even
  for the compact singleton family `{sharpStripFun}`.

## Main declarations

* `SchwartzBruhat.fourierMellin_gaussianStripFun_one_eq`,
  `SchwartzBruhat.fourierMellin_gaussianStripFun_one_ne_zero`,
  `SchwartzBruhat.exists_quasiCharStripFiber_norm_symbol_ge`.
* `SchwartzBruhat.rPosEulerOp`, `SchwartzBruhat.rPosEulerOp_def`,
  `SchwartzBruhat.symbol_rPosEulerOp`, `SchwartzBruhat.symbol_rPosEulerOp_pow`,
  `SchwartzBruhat.rPosToRealFun`, `SchwartzBruhat.rPosToRealFun_exp`,
  `SchwartzBruhat.exists_fourierMellin_rPos_eq_const_mul_mellin`,
  `SchwartzBruhat.rPos_uniform_riemann_lebesgue_Icc`,
  `SchwartzBruhat.rPos_mellin_uniform_riemann_lebesgue_Icc`.
* `SchwartzBruhat.circleProdRPosCircleOneParam`, `SchwartzBruhat.circleProdRPosCircleDerivOp`,
  `SchwartzBruhat.zpowNormOneChar`, `SchwartzBruhat.symbol_circleProdRPosCircleDerivOp`,
  `SchwartzBruhat.symbol_circleProdRPosCircleDerivOp_pow`,
  `SchwartzBruhat.circleProdRPos_uniform_riemann_lebesgue_Icc`.
* `SchwartzBruhat.ideleClassGroup_uniform_riemann_lebesgue_Icc`,
  `SchwartzBruhat.ideleClassGroup_uniform_riemann_lebesgue_compact_subinterval`.
* `SchwartzBruhat.sharpStripFun`, `SchwartzBruhat.sharpStripFun_apply`,
  `SchwartzBruhat.isCompact_singleton_sharpStripFun`,
  `SchwartzBruhat.isVonNBounded_singleton_sharpStripFun`,
  `SchwartzBruhat.not_uniform_riemann_lebesgue_open_strip`.

## Source correspondence

* Reusable harmonic analysis infrastructure for Fourier–Mellin transforms of strip-weighted
  Schwartz functions on modulated locally compact abelian groups, their specializations to
  `ℝ>0`, `Circle × ℝ>0`, and number-field idele class groups `C_K`, and open-strip sharpness.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

namespace SchwartzBruhat

open PaperLib.LocallyConvex

/-! ### Borel and second-countable structure on `ℝ≥0ˣ` -/

private lemma isInducing_unitsVal_rPos : Topology.IsInducing (Units.val : ℝ≥0ˣ → ℝ≥0) := by
  refine ⟨le_antisymm (Units.continuous_val.le_induced) ?_⟩
  rw [← continuous_id_iff_le]
  let _ : TopologicalSpace ℝ≥0ˣ := TopologicalSpace.induced Units.val inferInstance
  have hval : Continuous (Units.val : ℝ≥0ˣ → ℝ≥0) := continuous_induced_dom
  have hinv : Continuous (fun t : ℝ≥0ˣ ↦ ((t⁻¹ : ℝ≥0ˣ) : ℝ≥0)) := by
    have h : (fun t : ℝ≥0ˣ ↦ ((t⁻¹ : ℝ≥0ˣ) : ℝ≥0)) = fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0))⁻¹ :=
      funext fun t ↦ Units.val_inv_eq_inv_val t
    rw [h]
    exact hval.inv₀ fun t ↦ t.ne_zero
  exact Units.continuous_iff.mpr ⟨hval, hinv⟩

private lemma borelSpace_rPos : BorelSpace ℝ≥0ˣ := by
  refine ⟨?_⟩
  change MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance = borel ℝ≥0ˣ
  rw [BorelSpace.measurable_eq (α := ℝ≥0), ← borel_comap, isInducing_unitsVal_rPos.eq_induced]

private lemma secondCountableTopology_rPos : SecondCountableTopology ℝ≥0ˣ :=
  isInducing_unitsVal_rPos.secondCountableTopology

/-! ### General non-vacuity and unbounded-symbol witnesses -/

section NonVacuityAndUnboundedSymbol

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Along any vertical strip fiber over a nonempty closed interval `[a, b]`, the symbol of the
canonical exponential directional derivative attains arbitrarily large modulus. -/
theorem exists_quasiCharStripFiber_norm_symbol_ge (M : ModulatedGroup G) {a b : ℝ} (hab : a ≤ b)
    (ω : _root_.PontryaginDual M.kerSubgroup) (R : ℝ) :
    ∃ c ∈ M.quasiCharStripFiber (Set.Icc a b) ω,
      R ≤ ‖symbol (dirDerivOp M.expOneParam) c‖ := by
  let s : ℂ := (a : ℂ) + ((max 0 R : ℝ) : ℂ) * Complex.I
  refine ⟨M.quasiCharOfPair ω s, ?_, ?_⟩
  · rw [M.quasiCharOfPair_mem_quasiCharStripFiber_iff]
    have hs_re : s.re = a := by simp [s]
    rw [hs_re]
    exact Set.left_mem_Icc.mpr hab
  · rw [symbol_dirDerivOp, M.charSlope_expOneParam_quasiCharOfPair]
    have hs_im : s.im = max 0 R := by simp [s]
    calc
      R ≤ max 0 R := le_max_right 0 R
      _ = |s.im| := by rw [hs_im, abs_of_nonneg (le_max_left 0 R)]
      _ ≤ ‖s‖ := Complex.abs_im_le_norm s

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- The Fourier–Mellin transform of the universal Gaussian strip test function at the trivial
character equals a positive Haar scaling multiple of `√π`. -/
theorem fourierMellin_gaussianStripFun_one_eq (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] (I : Set ℝ) :
    ∃ c : ℝ, 0 < c ∧
      fourierMellin M μ (gaussianStripFun M I) 1 = ((c * Real.sqrt Real.pi : ℝ) : ℂ) := by
  obtain ⟨c, hc, hsplit⟩ := M.exists_haar_logNorm_integral_eq μ
  refine ⟨c, hc, ?_⟩
  rw [fourierMellin_def]
  have heq : (fun g : G ↦ gaussianStripFun M I g * (1 : QuasiChar G).eval g) =
      fun g : G ↦ Complex.exp (-(M.logNorm g : ℂ) ^ 2) :=
    funext fun g ↦ by simp
  rw [heq, (hsplit (fun u : ℝ ↦ Complex.exp (-(u : ℂ) ^ 2))).2]
  have hgauss : (∫ u : ℝ, Complex.exp (-(u : ℂ) ^ 2)) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have hfun : (fun u : ℝ ↦ Complex.exp (-(u : ℂ) ^ 2)) =
        fun u : ℝ ↦ Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2) :=
      funext fun u ↦ by ring_nf
    rw [hfun, integral_gaussian_complex (by simp : (0 : ℝ) < (1 : ℂ).re), div_one,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [hgauss, Complex.ofReal_mul]

/-- The Fourier–Mellin transform of the universal Gaussian strip test function at the trivial
character is nonzero. -/
theorem fourierMellin_gaussianStripFun_one_ne_zero (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] (I : Set ℝ) :
    fourierMellin M μ (gaussianStripFun M I) 1 ≠ 0 := by
  obtain ⟨c, hc, heq⟩ := fourierMellin_gaussianStripFun_one_eq M μ I
  rw [heq, Complex.ofReal_ne_zero]
  exact mul_ne_zero hc.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne'

end NonVacuityAndUnboundedSymbol

/-! ### Specialization 1: Multiplicative positive reals `ℝ≥0ˣ` and classical Mellin transform -/

section RPosSpecialization

/-- The Euler invariant differential operator `t ∂_t` on the multiplicative group `ℝ≥0ˣ`. -/
noncomputable def rPosEulerOp : invariantDiffOpAlgebra ℝ≥0ˣ :=
  dirDerivOp ModulatedGroup.nnrealUnits.expOneParam

/-- Definitional expansion of `rPosEulerOp`. -/
theorem rPosEulerOp_def : rPosEulerOp = dirDerivOp ModulatedGroup.nnrealUnits.expOneParam :=
  rfl

@[simp]
theorem symbol_rPosEulerOp (s : ℂ) :
    symbol rPosEulerOp (ModulatedGroup.nnrealUnits.quasiCharOfPair 1 s) = s := by
  rw [rPosEulerOp_def, symbol_dirDerivOp, ModulatedGroup.charSlope_expOneParam_quasiCharOfPair]

/-- The `r`-th power of the Euler operator `rPosEulerOp` has symbol `s ^ r` at `t ↦ t ^ s`. -/
theorem symbol_rPosEulerOp_pow (r : ℕ) (s : ℂ) :
    symbol (rPosEulerOp ^ r) (ModulatedGroup.nnrealUnits.quasiCharOfPair 1 s) = s ^ r := by
  rw [symbol_pow, symbol_rPosEulerOp]

/-- View a strip-weighted Schwartz function on `ℝ≥0ˣ` as a function on `ℝ` extended by zero on
`(-∞, 0]`. -/
noncomputable def rPosToRealFun {I : Set ℝ}
    (ϕ : StripSchwartzFun ModulatedGroup.nnrealUnits I) (t : ℝ) : ℂ :=
  if ht : 0 < t then
    ϕ (Units.mk0 (⟨t, ht.le⟩ : ℝ≥0) (fun h ↦ ht.ne' (congrArg Subtype.val h)))
  else 0

/-- Evaluation of `rPosToRealFun ϕ` at `Real.exp u` agrees with evaluation of `ϕ` along
`expNNRealPos`. -/
theorem rPosToRealFun_exp {I : Set ℝ} (ϕ : StripSchwartzFun ModulatedGroup.nnrealUnits I) (u : ℝ) :
    rPosToRealFun ϕ (Real.exp u) = ϕ (expNNRealPos (Multiplicative.ofAdd u)) := by
  rw [rPosToRealFun, dite_eq_left_of_eq_true (eq_true (Real.exp_pos u))]
  rfl

/-- For every Haar measure `μ` on `ℝ≥0ˣ`, there exists `c > 0` such that the Fourier–Mellin
transform on `ℝ≥0ˣ` equals `c` times the classical Mellin transform `MeasureTheory.mellin`. -/
theorem exists_fourierMellin_rPos_eq_const_mul_mellin (μ : Measure ℝ≥0ˣ) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Set ℝ) (ϕ : StripSchwartzFun ModulatedGroup.nnrealUnits I) (s : ℂ),
      fourierMellin ModulatedGroup.nnrealUnits μ ϕ
          (ModulatedGroup.nnrealUnits.quasiCharOfPair 1 s) =
        (c : ℂ) * mellin (rPosToRealFun ϕ) s := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_rPos
  have : SecondCountableTopology ℝ≥0ˣ := secondCountableTopology_rPos
  obtain ⟨c, hc, hsplit⟩ := ModulatedGroup.nnrealUnits.exists_haar_logNorm_integral_eq μ
  refine ⟨c, hc, fun I ϕ s ↦ ?_⟩
  rw [fourierMellin_def]
  let f : ℝ → ℂ := fun u ↦ ϕ (expNNRealPos (Multiplicative.ofAdd u)) * Complex.exp (s * (u : ℂ))
  have hfun :
      (fun t : ℝ≥0ˣ ↦ ϕ t * (ModulatedGroup.nnrealUnits.quasiCharOfPair 1 s).eval t) =
        fun t : ℝ≥0ˣ ↦ f (ModulatedGroup.nnrealUnits.logNorm t) := by
    funext t
    have ht : expNNRealPos (Multiplicative.ofAdd (ModulatedGroup.nnrealUnits.logNorm t)) = t := by
      apply Units.ext
      apply NNReal.coe_injective
      change Real.exp (Real.log ((t : ℝ≥0) : ℝ)) = ((t : ℝ≥0) : ℝ)
      exact Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)
    dsimp only [f]
    rw [ht, ModulatedGroup.eval_quasiCharOfPair]
    simp
  rw [hfun, (hsplit f).2]
  congr 1
  rw [mellin]
  have hsub := integral_comp_exp (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • rPosToRealFun ϕ t)
  rw [← hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [f]
  rw [rPosToRealFun_exp, Complex.real_smul, smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← mul_assoc,
    ← Complex.exp_add]
  have hexp : (u : ℂ) + (u : ℂ) * (s - 1) = s * (u : ℂ) := by ring
  rw [hexp, mul_comm]

/-- **Uniform Riemann–Lebesgue estimate on `ℝ≥0ˣ`:** for any von Neumann bounded subset `B` of
`StripSchwartzFun ModulatedGroup.nnrealUnits (Set.Icc a b)` and `r : ℕ`,
`‖s‖ ^ r * ‖fourierMellin ...‖` is uniformly bounded on `s.re ∈ [a, b]`. -/
theorem rPos_uniform_riemann_lebesgue_Icc (μ : Measure ℝ≥0ˣ) [μ.IsHaarMeasure] {a b : ℝ}
    (hab : a ≤ b) (r : ℕ) {B : Set (StripSchwartzFun ModulatedGroup.nnrealUnits (Set.Icc a b))}
    (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ϕ ∈ B, ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖s‖ ^ r * ‖fourierMellin ModulatedGroup.nnrealUnits μ ϕ
        (ModulatedGroup.nnrealUnits.quasiCharOfPair 1 s)‖ ≤ C := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_rPos
  have : SecondCountableTopology ℝ≥0ˣ := secondCountableTopology_rPos
  obtain ⟨C, hC, hbound⟩ :=
    uniform_riemann_lebesgue_pow_Icc ModulatedGroup.nnrealUnits μ r hab rPosEulerOp hB
  refine ⟨C, hC, fun ϕ hϕ s hs ↦ ?_⟩
  have hmem : ModulatedGroup.nnrealUnits.quasiCharOfPair 1 s ∈
      ModulatedGroup.nnrealUnits.quasiCharStrip (Set.Icc a b) := by
    simpa using hs
  simpa only [symbol_rPosEulerOp] using hbound ϕ hϕ _ hmem

/-- **Uniform rapid decay of the classical Mellin transform on `[a, b]`:** for any von Neumann
bounded subset `B` of `StripSchwartzFun ModulatedGroup.nnrealUnits (Set.Icc a b)` and `r : ℕ`,
`‖s‖ ^ r * ‖mellin (rPosToRealFun ϕ) s‖` is uniformly bounded on `s.re ∈ [a, b]`. -/
theorem rPos_mellin_uniform_riemann_lebesgue_Icc {a b : ℝ} (hab : a ≤ b) (r : ℕ)
    {B : Set (StripSchwartzFun ModulatedGroup.nnrealUnits (Set.Icc a b))}
    (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ϕ ∈ B, ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖s‖ ^ r * ‖mellin (rPosToRealFun ϕ) s‖ ≤ C := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_rPos
  let μ : Measure ℝ≥0ˣ := Measure.haar
  obtain ⟨c, hc, hmellin⟩ := exists_fourierMellin_rPos_eq_const_mul_mellin μ
  obtain ⟨C, hC, hbound⟩ := rPos_uniform_riemann_lebesgue_Icc μ hab r hB
  refine ⟨C / c, div_pos hC hc, fun ϕ hϕ s hs ↦ ?_⟩
  have h := hbound ϕ hϕ s hs
  rw [hmellin (Set.Icc a b) ϕ s, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le] at h
  rw [le_div_iff₀ hc]
  linarith

end RPosSpecialization

/-! ### Specialization 2: Torus × `ℝ>0` (`Circle × ℝ≥0ˣ`) -/

section CircleProdRPosSpecialization

/-- The one-parameter subgroup `t ↦ (exp (2π i t), 1)` rotating the `Circle` factor of
`Circle × ℝ≥0ˣ`. -/
noncomputable def circleProdRPosCircleOneParam : OneParamSubgroup (Circle × ℝ≥0ˣ) where
  toHom :=
    { toFun := fun x ↦ (Circle.exp (2 * Real.pi * Multiplicative.toAdd x), 1)
      map_one' := Prod.ext (by simp) rfl
      map_mul' := fun x y ↦ Prod.ext (by
        change Circle.exp (2 * Real.pi * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          Circle.exp (2 * Real.pi * Multiplicative.toAdd x) *
            Circle.exp (2 * Real.pi * Multiplicative.toAdd y)
        rw [mul_add, Circle.exp_add]) (by simp)
      continuous_toFun :=
        (Circle.exp.continuous.comp (continuous_const.mul Homeomorph.ofAdd.symm.continuous)).prodMk
          continuous_const }

/-- The invariant angular derivative operator along `circleProdRPosCircleOneParam` on
`Circle × ℝ≥0ˣ`. -/
noncomputable def circleProdRPosCircleDerivOp : invariantDiffOpAlgebra (Circle × ℝ≥0ˣ) :=
  dirDerivOp circleProdRPosCircleOneParam

/-- The `m`-th Fourier character `x ↦ x.1.1 ^ m` on the kernel subgroup
`ModulatedGroup.circleProd.kerSubgroup`. -/
noncomputable def zpowNormOneChar (m : ℤ) :
    _root_.PontryaginDual ModulatedGroup.circleProd.kerSubgroup where
  toFun x := x.1.1 ^ m
  map_one' := one_zpow m
  map_mul' x y := mul_zpow x.1.1 y.1.1 m
  continuous_toFun := (continuous_zpow m).comp (continuous_fst.comp continuous_subtype_val)

/-- The symbol of `circleProdRPosCircleDerivOp` at `(zpowNormOneChar m, s)` equals `2π i m`. -/
theorem symbol_circleProdRPosCircleDerivOp (m : ℤ) (s : ℂ) :
    symbol circleProdRPosCircleDerivOp
        (ModulatedGroup.circleProd.quasiCharOfPair (zpowNormOneChar m) s) =
      2 * Real.pi * Complex.I * (m : ℂ) := by
  rw [circleProdRPosCircleDerivOp, symbol_dirDerivOp]
  let c := ModulatedGroup.circleProd.quasiCharOfPair (zpowNormOneChar m) s
  have h1 : HasDerivAt (fun u : ℝ ↦ c.eval (circleProdRPosCircleOneParam u))
      (charSlope circleProdRPosCircleOneParam c) 0 := by
    simpa using hasDerivAt_quasiChar_oneParam circleProdRPosCircleOneParam c 0
  have heq : (fun u : ℝ ↦ c.eval (circleProdRPosCircleOneParam u)) =
      fun u : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (u : ℂ)) := by
    funext u
    have hlog : ModulatedGroup.circleProd.logNorm (circleProdRPosCircleOneParam u) = 0 := by
      rw [ModulatedGroup.circleProd_logNorm]
      change Real.log (((1 : ℝ≥0ˣ) : ℝ≥0) : ℝ) = 0
      simp
    have hfst : ((ModulatedGroup.circleProd.splittingEquiv
        (circleProdRPosCircleOneParam u)).1 : Circle × ℝ≥0ˣ).1 =
        Circle.exp (2 * Real.pi * u) := by
      rw [ModulatedGroup.coe_splittingEquiv_fst]
      change ((Circle.exp (2 * Real.pi * u), (1 : ℝ≥0ˣ)) *
        (ModulatedGroup.circleProd.sec
          (ModulatedGroup.circleProd.norm
            (Circle.exp (2 * Real.pi * u), (1 : ℝ≥0ˣ))))⁻¹).1 = _
      rw [ModulatedGroup.circleProd_norm, ModulatedGroup.circleProd_sec]
      simp
    rw [ModulatedGroup.eval_quasiCharOfPair, hlog, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
    have hchar : ((zpowNormOneChar m)
        (ModulatedGroup.circleProd.splittingEquiv (circleProdRPosCircleOneParam u)).1 : ℂ) =
        (((ModulatedGroup.circleProd.splittingEquiv
          (circleProdRPosCircleOneParam u)).1 : Circle × ℝ≥0ˣ).1 ^ m : Circle) := rfl
    rw [hchar, hfst, ← Circle.exp_intCast_mul, Circle.coe_exp]
    congr 1
    push_cast
    ring
  have hlin : HasDerivAt (fun u : ℝ ↦ (2 * Real.pi * Complex.I * (m : ℂ)) * (u : ℂ))
      (2 * Real.pi * Complex.I * (m : ℂ)) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      (2 * Real.pi * Complex.I * (m : ℂ))
  have h2 : HasDerivAt (fun u : ℝ ↦ c.eval (circleProdRPosCircleOneParam u))
      (2 * Real.pi * Complex.I * (m : ℂ)) 0 := by
    rw [heq]
    simpa using hlin.cexp
  exact h1.unique h2

/-- The symbol of `circleProdRPosCircleDerivOp ^ r` at `(zpowNormOneChar m, s)` equals
`(2π i m) ^ r`. -/
theorem symbol_circleProdRPosCircleDerivOp_pow (r : ℕ) (m : ℤ) (s : ℂ) :
    symbol (circleProdRPosCircleDerivOp ^ r)
        (ModulatedGroup.circleProd.quasiCharOfPair (zpowNormOneChar m) s) =
      (2 * Real.pi * Complex.I * (m : ℂ)) ^ r := by
  rw [symbol_pow, symbol_circleProdRPosCircleDerivOp]

/-- **Uniform Riemann–Lebesgue estimate on `Circle × ℝ≥0ˣ`:** for any von Neumann bounded subset
`B` of `StripSchwartzFun ModulatedGroup.circleProd (Set.Icc a b)` and `r : ℕ`,
`(2π |m|) ^ r * ‖fourierMellin ...‖` is uniformly bounded across all `m : ℤ` and `s.re ∈ [a, b]`.
-/
theorem circleProdRPos_uniform_riemann_lebesgue_Icc (μ : Measure (Circle × ℝ≥0ˣ)) [μ.IsHaarMeasure]
    {a b : ℝ} (hab : a ≤ b) (r : ℕ)
    {B : Set (StripSchwartzFun ModulatedGroup.circleProd (Set.Icc a b))}
    (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ϕ ∈ B, ∀ (m : ℤ) (s : ℂ), s.re ∈ Set.Icc a b →
      (2 * Real.pi * |(m : ℝ)|) ^ r *
        ‖fourierMellin ModulatedGroup.circleProd μ ϕ
          (ModulatedGroup.circleProd.quasiCharOfPair (zpowNormOneChar m) s)‖ ≤ C := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_rPos
  have : SecondCountableTopology ℝ≥0ˣ := secondCountableTopology_rPos
  obtain ⟨C, hC, hbound⟩ := uniform_riemann_lebesgue_pow_Icc
    ModulatedGroup.circleProd μ r hab circleProdRPosCircleDerivOp hB
  refine ⟨C, hC, fun ϕ hϕ m s hs ↦ ?_⟩
  have hmem : ModulatedGroup.circleProd.quasiCharOfPair (zpowNormOneChar m) s ∈
      ModulatedGroup.circleProd.quasiCharStrip (Set.Icc a b) := by
    simpa using hs
  have h := hbound ϕ hϕ _ hmem
  rw [symbol_circleProdRPosCircleDerivOp] at h
  have hnorm : ‖2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
  rwa [hnorm] at h

end CircleProdRPosSpecialization

/-! ### Specialization 3: Idele class group `C_K` of a number field `K` -/

section IdeleClassGroupSpecialization

/-- **Uniform Riemann–Lebesgue estimate on the idele class group `C_K` over a closed strip**
`[a, b]` along a fixed kernel-subgroup fiber `ω`. -/
theorem ideleClassGroup_uniform_riemann_lebesgue_Icc (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K)
    [MeasurableSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [BorelSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [SecondCountableTopology (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    (μ : Measure (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K))
    [μ.IsHaarMeasure] {a b : ℝ} (hab : a ≤ b)
    (D : invariantDiffOpAlgebra (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K))
    {B : Set (StripSchwartzFun (ModulatedGroup.ideleClassGroup K w) (Set.Icc a b))}
    (hB : Bornology.IsVonNBounded ℂ B)
    (ω : _root_.PontryaginDual (ModulatedGroup.ideleClassGroup K w).kerSubgroup) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ ϕ ∈ B, ∀ c ∈ (ModulatedGroup.ideleClassGroup K w).quasiCharStripFiber (Set.Icc a b) ω,
        M₀ ≤ ‖symbol D c‖ →
          ‖fourierMellin (ModulatedGroup.ideleClassGroup K w) μ ϕ c‖ ≤ C / ‖symbol D c‖ :=
  uniform_riemann_lebesgue_Icc_fiber (ModulatedGroup.ideleClassGroup K w) μ hab D hB ω

/-- **Uniform Riemann–Lebesgue estimate on the idele class group `C_K` over a compact subinterval
`[a₀, b₀] ⊆ I`** along a fixed kernel-subgroup fiber `ω`. -/
theorem ideleClassGroup_uniform_riemann_lebesgue_compact_subinterval (K : Type*) [Field K]
    [NumberField K] (w : NumberField.InfinitePlace K)
    [MeasurableSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [BorelSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [SecondCountableTopology (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    (μ : Measure (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K))
    [μ.IsHaarMeasure] {I : Set ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (D : invariantDiffOpAlgebra (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K))
    {B : Set (StripSchwartzFun (ModulatedGroup.ideleClassGroup K w) I)}
    (hB : Bornology.IsVonNBounded ℂ B)
    (ω : _root_.PontryaginDual (ModulatedGroup.ideleClassGroup K w).kerSubgroup) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ ϕ ∈ B, ∀ c ∈ (ModulatedGroup.ideleClassGroup K w).quasiCharStripFiber (Set.Icc a₀ b₀) ω,
        M₀ ≤ ‖symbol D c‖ →
          ‖fourierMellin (ModulatedGroup.ideleClassGroup K w) μ ϕ c‖ ≤ C / ‖symbol D c‖ :=
  uniform_riemann_lebesgue_compact_subinterval_fiber
    (ModulatedGroup.ideleClassGroup K w) μ hab hsub D hB ω

end IdeleClassGroupSpecialization

/-! ### Open-strip sharpness counterexample on `ℝ≥0ˣ` (`I = (0, 1)`) -/

section OpenStripSharpness

/-- Explicit strip-weighted Schwartz function on `ℝ≥0ˣ` over the open strip `(0, 1)` obtained by
pulling back `sharpKernel` along `ModulatedGroup.nnrealUnits.logNorm`. -/
noncomputable def sharpStripFun :
    StripSchwartzFun ModulatedGroup.nnrealUnits (Set.Ioo (0 : ℝ) 1) :=
  stripSchwartzFunOfLogNorm ModulatedGroup.nnrealUnits (Set.Ioo (0 : ℝ) 1) contDiff_sharpKernel
    (fun _ hσ k n ↦ exp_mul_sharpKernel_rapidDecay hσ k n)

@[simp]
theorem sharpStripFun_apply (t : ℝ≥0ˣ) :
    sharpStripFun t = sharpKernel (Real.log ((t : ℝ≥0) : ℝ)) :=
  rfl

/-- The singleton `{sharpStripFun}` is compact in
`StripSchwartzFun ModulatedGroup.nnrealUnits (0, 1)`. -/
theorem isCompact_singleton_sharpStripFun :
    IsCompact
      ({sharpStripFun} : Set (StripSchwartzFun ModulatedGroup.nnrealUnits (Set.Ioo (0 : ℝ) 1))) :=
  isCompact_singleton

/-- The singleton `{sharpStripFun}` is von Neumann bounded over `ℂ` in
`StripSchwartzFun ModulatedGroup.nnrealUnits (0, 1)`. -/
theorem isVonNBounded_singleton_sharpStripFun :
    Bornology.IsVonNBounded ℂ
      ({sharpStripFun} : Set (StripSchwartzFun ModulatedGroup.nnrealUnits (Set.Ioo (0 : ℝ) 1))) :=
  isCompact_singleton_sharpStripFun.isVonNBounded ℂ

/-- **Open-strip sharpness:** on the unshrunk open strip `I = (0, 1)`, even for the compact
singleton family `{sharpStripFun}`, no uniform `C / ‖symbol rPosEulerOp c‖` decay bound holds for
the Fourier–Mellin transform on `ℝ≥0ˣ`. -/
theorem not_uniform_riemann_lebesgue_open_strip (μ : Measure ℝ≥0ˣ) [μ.IsHaarMeasure] :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ ϕ ∈ ({sharpStripFun} :
          Set (StripSchwartzFun ModulatedGroup.nnrealUnits (Set.Ioo (0 : ℝ) 1))),
        ∀ c ∈ ModulatedGroup.nnrealUnits.quasiCharStripFiber (Set.Ioo (0 : ℝ) 1) 1,
          M₀ ≤ ‖symbol rPosEulerOp c‖ →
            ‖fourierMellin ModulatedGroup.nnrealUnits μ ϕ c‖ ≤ C / ‖symbol rPosEulerOp c‖ := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_rPos
  have : SecondCountableTopology ℝ≥0ˣ := secondCountableTopology_rPos
  rintro ⟨C, hC, M₀, hM₀, hbound⟩
  obtain ⟨c₀, hc₀, hsplit⟩ := ModulatedGroup.nnrealUnits.exists_haar_logNorm_integral_eq μ
  obtain ⟨N, σ, _, hσ_mem, hM₀_le, hviol⟩ :=
    exists_sharpKernel_violation (C := C / c₀) (M₀ := M₀) (div_pos hC hc₀) hM₀
  let s : ℂ := (σ : ℂ) + (N : ℂ) * Complex.I
  let c : QuasiChar ℝ≥0ˣ := ModulatedGroup.nnrealUnits.quasiCharOfPair 1 s
  have hc_mem : c ∈ ModulatedGroup.nnrealUnits.quasiCharStripFiber (Set.Ioo (0 : ℝ) 1) 1 := by
    rw [ModulatedGroup.quasiCharOfPair_mem_quasiCharStripFiber_iff]
    simpa [s] using hσ_mem
  have hsym : symbol rPosEulerOp c = s := symbol_rPosEulerOp s
  have hFM_eq : fourierMellin ModulatedGroup.nnrealUnits μ sharpStripFun c =
      (c₀ : ℂ) * ∫ u : ℝ, Complex.exp (s * (u : ℂ)) * sharpKernel u := by
    rw [fourierMellin_def]
    let f : ℝ → ℂ := fun u ↦ Complex.exp (s * (u : ℂ)) * sharpKernel u
    have hfun : (fun t : ℝ≥0ˣ ↦ sharpStripFun t * c.eval t) =
        fun t : ℝ≥0ˣ ↦ f (ModulatedGroup.nnrealUnits.logNorm t) := by
      funext t
      dsimp only [f]
      rw [sharpStripFun_apply, ModulatedGroup.eval_quasiCharOfPair]
      simp [mul_comm]
    rw [hfun, (hsplit f).2]
  have hle := hbound sharpStripFun rfl c hc_mem (by rwa [hsym])
  rw [hsym, hFM_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀.le] at hle
  have hlt : C / ‖s‖ <
      c₀ * ‖∫ u : ℝ, Complex.exp (s * (u : ℂ)) * sharpKernel u‖ := by
    have hmul := mul_lt_mul_of_pos_left hviol hc₀
    have hsimp : c₀ * (C / c₀ / ‖s‖) = C / ‖s‖ := by
      field_simp [hc₀.ne']
    rwa [hsimp] at hmul
  linarith

end OpenStripSharpness

end SchwartzBruhat
