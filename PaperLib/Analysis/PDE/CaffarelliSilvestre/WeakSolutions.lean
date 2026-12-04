module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Operator
public import PaperLib.Analysis.Sobolev.WeightedSpace.Basic
public import PaperLib.Analysis.Sobolev.WeightedSpace.Local

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Weak Weighted Sobolev Solutions for the Caffarelli–Silvestre Operator

Genuine weak `H¹_loc(|x_{N+1}|^a dx)` theory for the Caffarelli–Silvestre operator
`L_a u = div (|x_{N+1}|^a ∇ u)` (`-1 < a`), complementing the Neumann-tested distributional
formulation in `PaperLib.Analysis.PDE.CaffarelliSilvestre.Operator`:

- `MemWeightedH1LocLa`, `IsWeakLaSupersol`, `IsWeakLaHarmonic`, `SatisfiesWeakSurfaceMeasureLa`:
  membership in `H¹_loc(interior U, |x_{N+1}|^a dx)` and weak `L_a`-supersolutions,
  `L_a`-harmonic functions, and surface-measure equations tested against all smooth compactly
  supported test functions `φ ∈ C_c^∞(interior U)`.
- Basic functoriality, linearity, horizontal translation invariance (`translate_horizontal`), and
  horizontal second-difference supersolution preservation (`isWeakLaSupersol_secondDiff`,
  `isWeakLaSupersol_secondDiffQuot`).
- Weak Green's integration by parts (`integral_weighted_gradient_inner_eq_neg`) and weak `L_a`
  characterization for vertically even `C²` functions (`isWeakLaHarmonic_of_contDiff_of_even`,
  `isWeakLaSupersol_of_contDiff_of_even`, `isWeakLaHarmonic_const`).
- Quadratic non-vacuity and strictness witnesses, together with the `sign(x_{N+1})` jump-function
  separation witness proving `¬ MemWeightedH1LocLa a Set.univ sign` and `¬ IsWeakLaHarmonic`,
  contrasting with `isNeumannDistributionalLaHarmonic_verticalSign`.

## References

- L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), no. 7–9, 1245–1260,
  `doi:10.1080/03605300600987306`.
- E. B. Fabes, C. E. Kenig, and R. P. Serapioni, *The local regularity of solutions of degenerate
  elliptic equations*, Comm. Partial Differential Equations 7 (1982), no. 1, 77–116,
  `doi:10.1080/03605308208820218`.
- L. Caffarelli and S. Salsa, *A Geometric Approach to Free Boundary Problems*, Graduate Studies in
  Mathematics 68, American Mathematical Society, 2005, `doi:10.1090/gsm/068`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace WeightedSobolev
open PaperLib.Analysis.PDE (partialDeriv partialDeriv_def partialDeriv_apply partialDeriv_zero
  partialDeriv_const partialDeriv_neg partialDeriv_fun_mul partialDeriv_congr_nhds
  partialDeriv_clm laplacian_eq_sum_partialDeriv_of_contDiffAt)
open scoped _root_.ContDiff Distributions Gradient InnerProductSpace Topology

section WeakSobolevPDE

variable {N : ℕ} {a : ℝ} {U V : Set (EuclideanSpace ℝ (Fin (N + 1)))}
  {u v φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
  {K : Set (EuclideanSpace ℝ (Fin N))} {g : EuclideanSpace ℝ (Fin N) → ℝ}
  {h : EuclideanSpace ℝ (Fin (N + 1))}

/-- Membership in `H¹_loc(interior U, |x_{N+1}|^a dx)`: `u` admits an unweighted weak gradient
`g` on `interior U` (`HasWeakFDerivOn volume`), and both `u` and `g` lie in
`L²_loc(interior U, |x_{N+1}|^a dx)`. -/
@[expose] def MemWeightedH1LocLa (a : ℝ) (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1)),
    HasWeakFDerivOn volume ⟨interior U, isOpen_interior⟩ u (fun x ↦ innerSL ℝ (g x)) ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin (N + 1))), IsCompact K → K ⊆ interior U →
      MemLp u 2 ((weightedLebesgue (fun x ↦ |verticalCoord x| ^ a)).restrict K) ∧
      MemLp g 2 ((weightedLebesgue (fun x ↦ |verticalCoord x| ^ a)).restrict K)

/-- Weak `H¹_loc(|x_{N+1}|^a dx)` `L_a`-supersolution on `U`: `u ∈ H¹_loc(interior U)`
and `∫ |x_{N+1}|^a ⟪∇u, ∇φ⟫ ≥ 0` for every nonnegative `φ ∈ C_c^∞(interior U)`. -/
@[expose] def IsWeakLaSupersol (a : ℝ) (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  MemWeightedH1LocLa a U u ∧
    ∀ φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior U → (∀ x, 0 ≤ φ x) →
      Integrable (fun x ↦ |verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ) volume ∧
      0 ≤ ∫ x, |verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ

/-- Weak `H¹_loc(|x_{N+1}|^a dx)` `L_a`-harmonicity on `U`: `u ∈ H¹_loc(interior U, |x_{N+1}|^a dx)`
and `∫ |x_{N+1}|^a ⟪∇u, ∇φ⟫ = 0` for every `φ ∈ C_c^∞(interior U)`. -/
@[expose] def IsWeakLaHarmonic (a : ℝ) (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  MemWeightedH1LocLa a U u ∧
    ∀ φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior U →
      Integrable (fun x ↦ |verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ) volume ∧
      ∫ x, |verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ = 0

/-- Weak `H¹_loc(|x_{N+1}|^a dx)` surface-measure equation `L_a u = g H^N ⌞ (thinEmbed '' K)` on
`U`: `u ∈ H¹_loc(interior U, |x_{N+1}|^a dx)` and
`∫ |x_{N+1}|^a ⟪∇u, ∇φ⟫ = - ∫_K g(y') φ(y', 0) dy'` for every `φ ∈ C_c^∞(interior U)`. -/
@[expose] def SatisfiesWeakSurfaceMeasureLa (a : ℝ) (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  MemWeightedH1LocLa a U u ∧
    ∀ φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior U →
      Integrable (fun x ↦ |verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ) volume ∧
      IntegrableOn (fun y' ↦ g y' * φ (thinEmbed y')) K volume ∧
      ∫ x, |verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ =
        -∫ y' in K, g y' * φ (thinEmbed y')

theorem MemWeightedH1LocLa.memWeightedH1 (hu : MemWeightedH1LocLa a U u)
    {W : Opens (EuclideanSpace ℝ (Fin (N + 1)))}
    (hWc : IsCompact (closure (↑W : Set (EuclideanSpace ℝ (Fin (N + 1))))))
    (hWU : closure (↑W : Set (EuclideanSpace ℝ (Fin (N + 1)))) ⊆ interior U) :
    MemWeightedH1 (fun x ↦ |verticalCoord x| ^ a) W u := by
  obtain ⟨g, hdg, hloc⟩ := hu
  obtain ⟨huK, hgK⟩ := hloc (closure (↑W : Set _)) hWc hWU
  have hle : (weightedLebesgue fun x ↦ |verticalCoord x| ^ a).restrict
        (↑W : Set (EuclideanSpace ℝ (Fin (N + 1)))) ≤
      (weightedLebesgue fun x ↦ |verticalCoord x| ^ a).restrict
        (closure (↑W : Set (EuclideanSpace ℝ (Fin (N + 1))))) :=
    Measure.restrict_mono (subset_closure (s := (↑W : Set (EuclideanSpace ℝ (Fin (N + 1)))))) le_rfl
  exact (memWeightedH1_def).mpr
    ⟨huK.mono_measure hle, g, hgK.mono_measure hle,
      hdg.mono (show W ≤ ⟨interior U, isOpen_interior⟩ from subset_closure.trans hWU)⟩

theorem MemWeightedH1LocLa.hasWeakFDerivOn (hu : MemWeightedH1LocLa a U u) :
    HasWeakFDerivOn volume ⟨interior U, isOpen_interior⟩ u
      (fun x ↦ innerSL ℝ (locWeakGrad ⟨interior U, isOpen_interior⟩ u x)) := by
  obtain ⟨g, hdg, _⟩ := hu
  exact hdg.congr_ae_deriv ((locWeakGrad_ae_eq_of_hasWeakFDerivOn hdg).symm.mono fun x hx ↦
    congrArg (innerSL ℝ) hx)

theorem MemWeightedH1LocLa.mono (hu : MemWeightedH1LocLa a U u) (hVU : V ⊆ U) :
    MemWeightedH1LocLa a V u := by
  obtain ⟨g, hdg, hloc⟩ := hu
  exact ⟨g, hdg.mono (interior_mono hVU), fun K hK hKV ↦ hloc K hK (hKV.trans (interior_mono hVU))⟩

theorem MemWeightedH1LocLa.add (hu : MemWeightedH1LocLa a U u) (hv : MemWeightedH1LocLa a U v) :
    MemWeightedH1LocLa a U (u + v) := by
  obtain ⟨gu, hdu, hlu⟩ := hu; obtain ⟨gv, hdv, hlv⟩ := hv
  refine ⟨gu + gv, (hdu.add hdv).congr_ae_deriv (Eventually.of_forall fun x ↦ by ext y; simp),
    fun K hK hKU ↦ ⟨(hlu K hK hKU).1.add (hlv K hK hKU).1,
      (hlu K hK hKU).2.add (hlv K hK hKU).2⟩⟩

theorem MemWeightedH1LocLa.neg (hu : MemWeightedH1LocLa a U u) :
    MemWeightedH1LocLa a U (-u) := by
  obtain ⟨g, hd, hl⟩ := hu
  refine ⟨-g, hd.neg.congr_ae_deriv (Eventually.of_forall fun x ↦ by ext y; simp),
    fun K hK hKU ↦ ⟨(hl K hK hKU).1.neg, (hl K hK hKU).2.neg⟩⟩

theorem MemWeightedH1LocLa.sub (hu : MemWeightedH1LocLa a U u) (hv : MemWeightedH1LocLa a U v) :
    MemWeightedH1LocLa a U (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem MemWeightedH1LocLa.smul (c : ℝ) (hu : MemWeightedH1LocLa a U u) :
    MemWeightedH1LocLa a U (c • u) := by
  obtain ⟨g, hd, hl⟩ := hu
  refine ⟨c • g, (hd.const_smul c).congr_ae_deriv (Eventually.of_forall fun x ↦ by ext y; simp),
    fun K hK hKU ↦ ⟨(hl K hK hKU).1.const_smul c, (hl K hK hKU).2.const_smul c⟩⟩

/-- The zero function belongs to `H¹_loc(interior U, |x_{N+1}|^a dx)` for every `a` and `U`. -/
@[simp] theorem memWeightedH1LocLa_zero (a : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) :
    MemWeightedH1LocLa a U 0 :=
  ⟨0, (hasWeakFDerivOn_gradient_of_contDiffOn
    (contDiffOn_const (c := (0 : ℝ)))).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp [gradient]),
    fun _ _ _ ↦ ⟨MemLp.zero, MemLp.zero⟩⟩

private lemma gradient_eq_zero_of_notMem_tsupport {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : x ∉ tsupport φ) : gradient φ x = 0 :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))).injective <| by
    rw [toDual_gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

private lemma integrable_and_integral_weighted_inner_congr
    {f₁ f₂ : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1))}
    {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hts : tsupport φ ⊆ interior U)
    (hae : f₁ =ᵐ[volume.restrict (interior U)] f₂) :
    (fun x ↦ |verticalCoord x| ^ a * ⟪f₁ x, gradient φ x⟫_ℝ) =ᵐ[volume]
      fun x ↦ |verticalCoord x| ^ a * ⟪f₂ x, gradient φ x⟫_ℝ := by
  have h1 : ∀ᵐ x ∂volume, x ∈ interior U → f₁ x = f₂ x := by
    rwa [← ae_restrict_iff' measurableSet_interior]
  filter_upwards [h1] with x hx
  by_cases hxm : x ∈ tsupport φ
  · rw [hx (hts hxm)]
  · rw [gradient_eq_zero_of_notMem_tsupport hxm, inner_zero_right, inner_zero_right, mul_zero]

theorem IsWeakLaHarmonic.isWeakLaSupersol (hu : IsWeakLaHarmonic a U u) :
    IsWeakLaSupersol a U u :=
  ⟨hu.1, fun φ hφ hcs hts _ ↦ let ⟨hi, heq⟩ := hu.2 φ hφ hcs hts; ⟨hi, heq.symm.le⟩⟩

/-- The zero function is weakly `L_a`-harmonic on every `U` and for every `a : ℝ`. -/
@[simp] theorem isWeakLaHarmonic_zero (a : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) :
    IsWeakLaHarmonic a U 0 := by
  refine ⟨memWeightedH1LocLa_zero a U, fun φ _ _ hts ↦ ?_⟩
  have hwd : HasWeakFDerivOn volume ⟨interior U, isOpen_interior⟩
      (0 : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
      (fun _ ↦ innerSL ℝ (0 : EuclideanSpace ℝ (Fin (N + 1)))) :=
    (hasWeakFDerivOn_gradient_of_contDiffOn
      (contDiffOn_const (c := (0 : ℝ)))).congr_ae_deriv
        (Eventually.of_forall fun _ ↦ by simp [gradient])
  have hgrad : locWeakGrad ⟨interior U, isOpen_interior⟩ 0 =ᵐ[volume.restrict (interior U)]
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin (N + 1)))) :=
    locWeakGrad_ae_eq_of_hasWeakFDerivOn hwd
  have hc : (fun x ↦ |verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ 0 x, gradient φ x⟫_ℝ) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) :=
    (integrable_and_integral_weighted_inner_congr (a := a) (φ := φ) hts hgrad).trans
      (Eventually.of_forall fun _ ↦ by simp)
  exact ⟨(integrable_zero _ _ _).congr hc.symm, by simpa using integral_congr_ae hc⟩

/-- The zero function is a weak `L_a`-supersolution on every `U` and for every `a : ℝ`. -/
@[simp] theorem isWeakLaSupersol_zero (a : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) :
    IsWeakLaSupersol a U 0 :=
  (isWeakLaHarmonic_zero a U).isWeakLaSupersol

theorem IsWeakLaHarmonic.mono (hu : IsWeakLaHarmonic a U u) (hVU : V ⊆ U) :
    IsWeakLaHarmonic a V u := by
  refine ⟨hu.1.mono hVU, fun φ hφ hcs hts ↦ ?_⟩
  obtain ⟨hi, heq⟩ := hu.2 φ hφ hcs (hts.trans (interior_mono hVU))
  have hae : locWeakGrad ⟨interior U, isOpen_interior⟩ u =ᵐ[volume.restrict (interior V)]
      locWeakGrad ⟨interior V, isOpen_interior⟩ u :=
    (locWeakGrad_ae_eq_of_hasWeakFDerivOn (hu.1.hasWeakFDerivOn.mono (interior_mono hVU))).symm
  have hc := integrable_and_integral_weighted_inner_congr (a := a) hts hae
  exact ⟨hi.congr hc, (integral_congr_ae hc.symm).trans heq⟩

theorem IsWeakLaSupersol.mono (hu : IsWeakLaSupersol a U u) (hVU : V ⊆ U) :
    IsWeakLaSupersol a V u := by
  refine ⟨hu.1.mono hVU, fun φ hφ hcs hts hnn ↦ ?_⟩
  obtain ⟨hi, hge⟩ := hu.2 φ hφ hcs (hts.trans (interior_mono hVU)) hnn
  have hae : locWeakGrad ⟨interior U, isOpen_interior⟩ u =ᵐ[volume.restrict (interior V)]
      locWeakGrad ⟨interior V, isOpen_interior⟩ u :=
    (locWeakGrad_ae_eq_of_hasWeakFDerivOn (hu.1.hasWeakFDerivOn.mono (interior_mono hVU))).symm
  have hc := integrable_and_integral_weighted_inner_congr (a := a) hts hae
  exact ⟨hi.congr hc, hge.trans_eq (integral_congr_ae hc)⟩

theorem SatisfiesWeakSurfaceMeasureLa.mono (hu : SatisfiesWeakSurfaceMeasureLa a U u K g)
    (hVU : V ⊆ U) : SatisfiesWeakSurfaceMeasureLa a V u K g := by
  refine ⟨hu.1.mono hVU, fun φ hφ hcs hts ↦ ?_⟩
  obtain ⟨hi, his, heq⟩ := hu.2 φ hφ hcs (hts.trans (interior_mono hVU))
  have hae : locWeakGrad ⟨interior U, isOpen_interior⟩ u =ᵐ[volume.restrict (interior V)]
      locWeakGrad ⟨interior V, isOpen_interior⟩ u :=
    (locWeakGrad_ae_eq_of_hasWeakFDerivOn (hu.1.hasWeakFDerivOn.mono (interior_mono hVU))).symm
  have hc := integrable_and_integral_weighted_inner_congr (a := a) hts hae
  exact ⟨hi.congr hc, his, (integral_congr_ae hc.symm).trans heq⟩

theorem IsWeakLaHarmonic.add (hu : IsWeakLaHarmonic a U u) (hv : IsWeakLaHarmonic a U v) :
    IsWeakLaHarmonic a U (u + v) := by
  refine ⟨hu.1.add hv.1, fun φ hφ hcs hts ↦ ?_⟩
  obtain ⟨hiu, hequ⟩ := hu.2 φ hφ hcs hts; obtain ⟨hiv, heqv⟩ := hv.2 φ hφ hcs hts
  have hc := integrable_and_integral_weighted_inner_congr (a := a) hts
    (locWeakGrad_ae_eq_of_hasWeakFDerivOn ((hu.1.hasWeakFDerivOn.add
      hv.1.hasWeakFDerivOn).congr_ae_deriv (W := fun x ↦ innerSL ℝ
        ((locWeakGrad ⟨interior U, isOpen_interior⟩ u +
          locWeakGrad ⟨interior U, isOpen_interior⟩ v) x))
      (Eventually.of_forall fun x ↦ by ext y; simp)))
  have hsum : (fun x ↦ |verticalCoord x| ^ a *
      ⟪(locWeakGrad ⟨interior U, isOpen_interior⟩ u +
        locWeakGrad ⟨interior U, isOpen_interior⟩ v) x, gradient φ x⟫_ℝ) =
      fun x ↦ |verticalCoord x| ^ a *
          ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ +
        |verticalCoord x| ^ a *
          ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ v x, gradient φ x⟫_ℝ :=
    funext fun x ↦ by simp only [Pi.add_apply, inner_add_left, mul_add]
  refine ⟨(hiu.add hiv).congr ?_,
    (integral_congr_ae hc).trans (by rw [hsum, integral_add hiu hiv, hequ, heqv, add_zero])⟩
  filter_upwards [hc] with x hx; simpa [Pi.add_apply, inner_add_left, mul_add] using hx.symm

theorem IsWeakLaHarmonic.neg (hu : IsWeakLaHarmonic a U u) : IsWeakLaHarmonic a U (-u) := by
  refine ⟨hu.1.neg, fun φ hφ hcs hts ↦ ?_⟩
  obtain ⟨hiu, hequ⟩ := hu.2 φ hφ hcs hts
  have hc := integrable_and_integral_weighted_inner_congr (a := a) hts
    (locWeakGrad_ae_eq_of_hasWeakFDerivOn (hu.1.hasWeakFDerivOn.neg.congr_ae_deriv
      (W := fun x ↦ innerSL ℝ ((-locWeakGrad ⟨interior U, isOpen_interior⟩ u) x))
      (Eventually.of_forall fun x ↦ by ext y; simp)))
  have hneg : (fun x ↦ |verticalCoord x| ^ a *
      ⟪(-locWeakGrad ⟨interior U, isOpen_interior⟩ u) x, gradient φ x⟫_ℝ) =
      fun x ↦ -(|verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ) :=
    funext fun x ↦ by rw [Pi.neg_apply, inner_neg_left, mul_neg]
  refine ⟨hiu.neg.congr ?_,
    (integral_congr_ae hc).trans (by rw [hneg, integral_neg, hequ, neg_zero])⟩
  filter_upwards [hc] with x hx; simpa [Pi.neg_apply] using hx.symm

theorem IsWeakLaHarmonic.sub (hu : IsWeakLaHarmonic a U u) (hv : IsWeakLaHarmonic a U v) :
    IsWeakLaHarmonic a U (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem IsWeakLaHarmonic.smul (c : ℝ) (hu : IsWeakLaHarmonic a U u) :
    IsWeakLaHarmonic a U (c • u) := by
  refine ⟨hu.1.smul c, fun φ hφ hcs hts ↦ ?_⟩
  obtain ⟨hiu, hequ⟩ := hu.2 φ hφ hcs hts
  have hc := integrable_and_integral_weighted_inner_congr (a := a) hts
    (locWeakGrad_ae_eq_of_hasWeakFDerivOn ((hu.1.hasWeakFDerivOn.const_smul c).congr_ae_deriv
      (W := fun x ↦ innerSL ℝ ((c • locWeakGrad ⟨interior U, isOpen_interior⟩ u) x))
      (Eventually.of_forall fun x ↦ by ext y; simp)))
  have hsm : (fun x ↦ |verticalCoord x| ^ a *
      ⟪(c • locWeakGrad ⟨interior U, isOpen_interior⟩ u) x, gradient φ x⟫_ℝ) =
      fun x ↦ c * (|verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ) :=
    funext fun x ↦ by simp only [Pi.smul_apply, real_inner_smul_left]; ring
  exact ⟨(hiu.const_mul c).congr (hsm ▸ hc.symm),
    (integral_congr_ae hc).trans (by rw [hsm, integral_const_mul, hequ, mul_zero])⟩

theorem IsWeakLaSupersol.add (hu : IsWeakLaSupersol a U u) (hv : IsWeakLaSupersol a U v) :
    IsWeakLaSupersol a U (u + v) := by
  refine ⟨hu.1.add hv.1, fun φ hφ hcs hts hnn ↦ ?_⟩
  obtain ⟨hiu, hgeu⟩ := hu.2 φ hφ hcs hts hnn; obtain ⟨hiv, hgev⟩ := hv.2 φ hφ hcs hts hnn
  have hc := integrable_and_integral_weighted_inner_congr (a := a) hts
    (locWeakGrad_ae_eq_of_hasWeakFDerivOn ((hu.1.hasWeakFDerivOn.add
      hv.1.hasWeakFDerivOn).congr_ae_deriv (W := fun x ↦ innerSL ℝ
        ((locWeakGrad ⟨interior U, isOpen_interior⟩ u +
          locWeakGrad ⟨interior U, isOpen_interior⟩ v) x))
      (Eventually.of_forall fun x ↦ by ext y; simp)))
  have hsum : (fun x ↦ |verticalCoord x| ^ a *
      ⟪(locWeakGrad ⟨interior U, isOpen_interior⟩ u +
        locWeakGrad ⟨interior U, isOpen_interior⟩ v) x, gradient φ x⟫_ℝ) =
      fun x ↦ |verticalCoord x| ^ a *
          ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ +
        |verticalCoord x| ^ a *
          ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ v x, gradient φ x⟫_ℝ :=
    funext fun x ↦ by simp only [Pi.add_apply, inner_add_left, mul_add]
  refine ⟨(hiu.add hiv).congr ?_,
    by rw [integral_congr_ae hc, hsum, integral_add hiu hiv]; linarith⟩
  filter_upwards [hc] with x hx; simpa [Pi.add_apply, inner_add_left, mul_add] using hx.symm

theorem IsWeakLaSupersol.smul {c : ℝ} (hc : 0 ≤ c) (hu : IsWeakLaSupersol a U u) :
    IsWeakLaSupersol a U (c • u) := by
  refine ⟨hu.1.smul c, fun φ hφ hcs hts hnn ↦ ?_⟩
  obtain ⟨hiu, hgeu⟩ := hu.2 φ hφ hcs hts hnn
  have hcg := integrable_and_integral_weighted_inner_congr (a := a) hts
    (locWeakGrad_ae_eq_of_hasWeakFDerivOn ((hu.1.hasWeakFDerivOn.const_smul c).congr_ae_deriv
      (W := fun x ↦ innerSL ℝ ((c • locWeakGrad ⟨interior U, isOpen_interior⟩ u) x))
      (Eventually.of_forall fun x ↦ by ext y; simp)))
  have hsm : (fun x ↦ |verticalCoord x| ^ a *
      ⟪(c • locWeakGrad ⟨interior U, isOpen_interior⟩ u) x, gradient φ x⟫_ℝ) =
      fun x ↦ c * (|verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ) :=
    funext fun x ↦ by simp only [Pi.smul_apply, real_inner_smul_left]; ring
  exact ⟨(hiu.const_mul c).congr (hsm ▸ hcg.symm),
    by rw [integral_congr_ae hcg, hsm, integral_const_mul]; exact mul_nonneg hc hgeu⟩

theorem isWeakLaHarmonic_sub_of_satisfiesWeakSurfaceMeasureLa
    (hu : SatisfiesWeakSurfaceMeasureLa a U u K g)
    (hv : SatisfiesWeakSurfaceMeasureLa a U v K g) :
    IsWeakLaHarmonic a U (u - v) := by
  refine ⟨hu.1.sub hv.1, fun φ hφ hcs hts ↦ ?_⟩
  obtain ⟨hiu, _, hequ⟩ := hu.2 φ hφ hcs hts; obtain ⟨hiv, _, heqv⟩ := hv.2 φ hφ hcs hts
  have hc := integrable_and_integral_weighted_inner_congr (a := a) hts
    (locWeakGrad_ae_eq_of_hasWeakFDerivOn ((hu.1.hasWeakFDerivOn.sub
      hv.1.hasWeakFDerivOn).congr_ae_deriv (W := fun x ↦ innerSL ℝ
        ((locWeakGrad ⟨interior U, isOpen_interior⟩ u -
          locWeakGrad ⟨interior U, isOpen_interior⟩ v) x))
      (Eventually.of_forall fun x ↦ by ext y; simp)))
  have hsub : (fun x ↦ |verticalCoord x| ^ a *
      ⟪(locWeakGrad ⟨interior U, isOpen_interior⟩ u -
        locWeakGrad ⟨interior U, isOpen_interior⟩ v) x, gradient φ x⟫_ℝ) =
      fun x ↦ |verticalCoord x| ^ a *
          ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ -
        |verticalCoord x| ^ a *
          ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ v x, gradient φ x⟫_ℝ :=
    funext fun x ↦ by simp only [Pi.sub_apply, inner_sub_left, mul_sub]
  refine ⟨(hiu.sub hiv).congr ?_,
    (integral_congr_ae hc).trans (by rw [hsub, integral_sub hiu hiv, hequ, heqv, sub_self])⟩
  filter_upwards [hc] with x hx; simpa [Pi.sub_apply, inner_sub_left, mul_sub] using hx.symm

theorem SatisfiesWeakSurfaceMeasureLa.isWeakLaHarmonic_of_disjoint
    (hu : SatisfiesWeakSurfaceMeasureLa a U u K g) (hdisj : Disjoint U (thinEmbed '' K)) :
    IsWeakLaHarmonic a U u := by
  refine ⟨hu.1, fun φ hφ hcs hts ↦ ?_⟩
  obtain ⟨hiu, _, hequ⟩ := hu.2 φ hφ hcs hts
  refine ⟨hiu, hequ.trans ?_⟩
  rw [setIntegral_eq_zero_of_forall_eq_zero fun y' hy' ↦ ?_, neg_zero]
  have hnot : thinEmbed y' ∉ tsupport φ :=
    fun hm ↦ Set.disjoint_left.mp hdisj (interior_subset (hts hm)) ⟨y', hy', rfl⟩
  simp [image_eq_zero_of_notMem_tsupport hnot]


private lemma measurePreserving_weightedLebesgue_add_right {N : ℕ} {a : ℝ}
    {h : EuclideanSpace ℝ (Fin (N + 1))} (hh : h ∈ thinHyperplane N) :
    MeasurePreserving (· + h)
      (weightedLebesgue fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord x| ^ a)
      (weightedLebesgue fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord x| ^ a) := by
  have hw : ∀ x, |verticalCoord (x + h)| ^ a = |verticalCoord x| ^ a := fun x ↦ by
    rw [verticalCoord_add, mem_thinHyperplane_iff.mp hh, add_zero]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ x + h) :=
    continuous_id.add continuous_const
  refine ⟨hcont.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hcont.measurable hs,
    weightedLebesgue_def, withDensity_apply _ (hcont.measurable hs), withDensity_apply _ hs]
  have hlint := (measurePreserving_add_right volume h).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight h).measurableEmbedding
    (fun y ↦ ENNReal.ofReal (|verticalCoord y| ^ a)) s
  simpa only [hw] using hlint

private lemma hasWeakFDerivOn_translate_horizontal {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1))}
    {h : EuclideanSpace ℝ (Fin (N + 1))}
    (hdg : HasWeakFDerivOn volume ⟨interior U, isOpen_interior⟩ u (fun x ↦ innerSL ℝ (g x))) :
    HasWeakFDerivOn volume ⟨interior ((· + h) ⁻¹' U), isOpen_interior⟩ (fun x ↦ u (x + h))
      (fun x ↦ innerSL ℝ (g (x + h))) := by
  let ΩU : Opens (EuclideanSpace ℝ (Fin (N + 1))) := ⟨interior U, isOpen_interior⟩
  let ΩV : Opens (EuclideanSpace ℝ (Fin (N + 1))) :=
    ⟨interior ((· + h) ⁻¹' U), isOpen_interior⟩
  have hpre_int : (· + h) ⁻¹' interior U = interior ((· + h) ⁻¹' U) :=
    (Homeomorph.addRight h).preimage_interior U
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ x + h) :=
    continuous_id.add continuous_const
  have hloc_comp : ∀ {f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ},
      LocallyIntegrableOn f ΩU volume →
      LocallyIntegrableOn (fun x ↦ f (x + h)) ΩV volume := fun {f} hf ↦ by
    change LocallyIntegrableOn (fun x ↦ f (x + h)) (interior ((· + h) ⁻¹' U)) volume
    rw [locallyIntegrableOn_iff isOpen_interior.isLocallyClosed]
    intro K hKV hK
    have hKU : (fun x ↦ x + h) '' K ⊆ ΩU := by
      rintro _ ⟨x, hx, rfl⟩; simpa [ΩU, ← hpre_int] using hKV hx
    have hi := (hf.mono_set hKU).integrableOn_isCompact (hK.image hcont)
    rw [← (measurePreserving_add_right volume h).integrableOn_comp_preimage
      (MeasurableEquiv.addRight h).measurableEmbedding] at hi
    exact hi.mono_set (Set.subset_preimage_image _ K)
  rw [hasWeakFDerivOn_iff]
  intro v
  have hv := hasWeakFDerivOn_iff.1 hdg v
  rw [hasWeakLineDerivOn_iff (hloc_comp hv.locallyIntegrableOn)
    (hloc_comp hv.locallyIntegrableOn_deriv)]
  intro ψ hψ_cd hψ_cs hψ_ts
  let e := Homeomorph.addRight (-h)
  let φ_fn : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦ ψ (y + (-h))
  have hφ_ts : tsupport φ_fn ⊆ ΩU := fun y hy ↦ by
    rw [show φ_fn = ψ ∘ e from rfl, tsupport_comp_eq_preimage ψ e] at hy
    simpa [ΩU, ΩV, ← hpre_int, e, add_assoc] using hψ_ts hy
  let φ : 𝓓(ΩU, ℝ) := ⟨φ_fn, hψ_cd.comp (contDiff_id.add contDiff_const),
    hψ_cs.comp_homeomorph e, hφ_ts⟩
  have hline : ∀ x, lineDeriv ℝ ψ x v =
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (x + h) v := fun x ↦ by
    have hψd := hψ_cd.differentiable (by simp) x
    have hφd := φ.contDiff.differentiable (by simp) (x + h)
    have hpeq : ψ = fun z ↦ (φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (z + h) :=
      funext fun z ↦ by change ψ z = φ_fn (z + h); simp [φ_fn]
    rw [hψd.lineDeriv_eq_fderiv, hφd.lineDeriv_eq_fderiv, hpeq, fderiv_comp_add_right]
  have hibp := hv.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hl : ∫ x, lineDeriv ℝ ψ x v • u (x + h) =
      ∫ y, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) y v • u y := by
    simp_rw [hline]
    exact integral_add_right_eq_self (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y v • u y) h
  have hr : ∫ x, ψ x • innerSL ℝ (g (x + h)) v =
      ∫ y, (φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) y • innerSL ℝ (g y) v := by
    have hrw : ∀ x, ψ x = (φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (x + h) := fun x ↦ by
      change ψ x = φ_fn (x + h); simp [φ_fn]
    simp_rw [hrw]
    exact integral_add_right_eq_self (fun y ↦ (φ : _ → ℝ) y • innerSL ℝ (g y) v) h
  rw [hl, hr]; exact hibp

/-- Horizontal translation invariance of `H¹_loc(interior U, |x_{N+1}|^a dx)`. -/
theorem MemWeightedH1LocLa.translate_horizontal {a : ℝ} {U : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {h : EuclideanSpace ℝ (Fin (N + 1))}
    (hu : MemWeightedH1LocLa a U u) (hh : h ∈ thinHyperplane N) :
    MemWeightedH1LocLa a ((· + h) ⁻¹' U) (fun x ↦ u (x + h)) := by
  obtain ⟨g, hdg, hloc⟩ := hu
  refine ⟨fun x ↦ g (x + h), hasWeakFDerivOn_translate_horizontal hdg, fun K hK hKV ↦ ?_⟩
  have hpre_int : (· + h) ⁻¹' interior U = interior ((· + h) ⁻¹' U) :=
    (Homeomorph.addRight h).preimage_interior U
  have hKU : (· + h) '' K ⊆ interior U := by
    rintro _ ⟨x, hx, rfl⟩; simpa [← hpre_int] using hKV hx
  obtain ⟨huK, hgK⟩ := hloc ((· + h) '' K) (hK.image (continuous_id.add continuous_const)) hKU
  have hmp := (measurePreserving_weightedLebesgue_add_right (N := N) (a := a)
    hh).restrict_preimage_emb (MeasurableEquiv.addRight h).measurableEmbedding ((· + h) '' K)
  rw [(add_left_injective h).preimage_image K] at hmp
  exact ⟨huK.comp_measurePreserving hmp, hgK.comp_measurePreserving hmp⟩

private lemma locWeakGrad_translate_horizontal_ae {a : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {h : EuclideanSpace ℝ (Fin (N + 1))} (hu : MemWeightedH1LocLa a U u) :
    locWeakGrad ⟨interior ((· + h) ⁻¹' U), isOpen_interior⟩ (fun x ↦ u (x + h)) =ᵐ[volume.restrict
      (interior ((· + h) ⁻¹' U))]
      fun x ↦ locWeakGrad ⟨interior U, isOpen_interior⟩ u (x + h) :=
  locWeakGrad_ae_eq_of_hasWeakFDerivOn (hasWeakFDerivOn_translate_horizontal hu.hasWeakFDerivOn)

private lemma testFun_translate_neg_weak {U : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    {h : EuclideanSpace ℝ (Fin (N + 1))} {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hts : tsupport φ ⊆ interior ((· + h) ⁻¹' U)) :
    ContDiff ℝ ∞ (fun y ↦ φ (y + (-h))) ∧ HasCompactSupport (fun y ↦ φ (y + (-h))) ∧
      tsupport (fun y ↦ φ (y + (-h))) ⊆ interior U := by
  let e := Homeomorph.addRight (-h)
  have hpre_int : (· + h) ⁻¹' interior U = interior ((· + h) ⁻¹' U) :=
    (Homeomorph.addRight h).preimage_interior U
  refine ⟨hφ.comp (contDiff_id.add contDiff_const), hcs.comp_homeomorph e, fun y hy ↦ ?_⟩
  rw [show (fun y ↦ φ (y + (-h))) = φ ∘ e from rfl, tsupport_comp_eq_preimage φ e] at hy
  simpa [← hpre_int, e, add_assoc] using hts hy

private lemma integrable_and_integral_weighted_inner_translate {a : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} {u φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {h : EuclideanSpace ℝ (Fin (N + 1))} (hu : MemWeightedH1LocLa a U u)
    (hh : h ∈ thinHyperplane N) (hts : tsupport φ ⊆ interior ((· + h) ⁻¹' U))
    (hi : Integrable (fun y ↦ |verticalCoord y| ^ a *
      ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u y,
        gradient (fun z ↦ φ (z + (-h))) y⟫_ℝ) volume) :
    Integrable (fun x ↦ |verticalCoord x| ^ a *
      ⟪locWeakGrad ⟨interior ((· + h) ⁻¹' U), isOpen_interior⟩ (fun z ↦ u (z + h)) x,
        gradient φ x⟫_ℝ) volume ∧
      ∫ x, |verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior ((· + h) ⁻¹' U), isOpen_interior⟩ (fun z ↦ u (z + h)) x,
          gradient φ x⟫_ℝ =
        ∫ y, |verticalCoord y| ^ a *
          ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u y,
            gradient (fun z ↦ φ (z + (-h))) y⟫_ℝ := by
  have hw : ∀ x, |verticalCoord (x + h)| ^ a = |verticalCoord x| ^ a := fun x ↦ by
    rw [verticalCoord_add, mem_thinHyperplane_iff.mp hh, add_zero]
  have hgrad : ∀ x, gradient φ x = gradient (fun z ↦ φ (z + (-h))) (x + h) := fun x ↦ by
    have hfd := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ φ (z + (-h))) h (x := x)
    have hpeq : (fun y ↦ φ (y + h + -h)) = φ := funext fun y ↦ by simp
    rw [hpeq] at hfd
    simp only [gradient, hfd]
  let F : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦
    |verticalCoord y| ^ a *
      ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u y, gradient (fun z ↦ φ (z + (-h))) y⟫_ℝ
  have htr : Integrable (fun x ↦ F (x + h)) volume ∧ ∫ x, F (x + h) = ∫ y, F y :=
    ⟨hi.comp_add_right h, integral_add_right_eq_self F h⟩
  have hcongr : (fun x ↦ |verticalCoord x| ^ a *
      ⟪locWeakGrad ⟨interior ((· + h) ⁻¹' U), isOpen_interior⟩ (fun z ↦ u (z + h)) x,
        gradient φ x⟫_ℝ) =ᵐ[volume] fun x ↦ F (x + h) := by
    refine (integrable_and_integral_weighted_inner_congr hts
      (locWeakGrad_translate_horizontal_ae hu)).trans (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]; rw [hw x, hgrad x]
  exact ⟨htr.1.congr hcongr.symm, (integral_congr_ae hcongr).trans htr.2⟩

/-- Horizontal translation invariance of weak `L_a`-harmonicity. -/
theorem IsWeakLaHarmonic.translate_horizontal (hu : IsWeakLaHarmonic a U u)
    (hh : h ∈ thinHyperplane N) :
    IsWeakLaHarmonic a ((· + h) ⁻¹' U) (fun x ↦ u (x + h)) := by
  refine ⟨hu.1.translate_horizontal hh, fun φ hφ hcs hts ↦ ?_⟩
  obtain ⟨hφ', hcs', hts'⟩ := testFun_translate_neg_weak hφ hcs hts
  obtain ⟨hi, heq⟩ := hu.2 _ hφ' hcs' hts'
  obtain ⟨hi', heq'⟩ := integrable_and_integral_weighted_inner_translate hu.1 hh hts hi
  exact ⟨hi', heq'.trans heq⟩

/-- Horizontal translation invariance of weak `L_a`-supersolutions. -/
theorem IsWeakLaSupersol.translate_horizontal (hu : IsWeakLaSupersol a U u)
    (hh : h ∈ thinHyperplane N) :
    IsWeakLaSupersol a ((· + h) ⁻¹' U) (fun x ↦ u (x + h)) := by
  refine ⟨hu.1.translate_horizontal hh, fun φ hφ hcs hts hnn ↦ ?_⟩
  obtain ⟨hφ', hcs', hts'⟩ := testFun_translate_neg_weak hφ hcs hts
  obtain ⟨hi, hle⟩ := hu.2 _ hφ' hcs' hts' (fun y ↦ hnn (y + (-h)))
  obtain ⟨hi', heq'⟩ := integrable_and_integral_weighted_inner_translate hu.1 hh hts hi
  exact ⟨hi', by rwa [heq']⟩

end WeakSobolevPDE

/-! ### Horizontal Second-Difference Preservation for Weak `L_a`-Supersolutions -/

section SecondDiffPDE

variable {N : ℕ} {a : ℝ} {U V : Set (EuclideanSpace ℝ (Fin (N + 1)))}
  {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {h : EuclideanSpace ℝ (Fin (N + 1))}

/-- Horizontal second differences of a weak `L_a`-supersolution on `U` that is weakly `L_a`-harmonic
on `V` remain weak `L_a`-supersolutions on `V` when `V ± h ⊆ U`. -/
theorem isWeakLaSupersol_secondDiff (hh : h ∈ thinHyperplane N)
    (hsuper : IsWeakLaSupersol a U u) (hharm : IsWeakLaHarmonic a V u)
    (hVplus : ∀ x ∈ V, x + h ∈ U) (hVminus : ∀ x ∈ V, x - h ∈ U) :
    IsWeakLaSupersol a V (secondDiff h u) := by
  have hneg : -h ∈ thinHyperplane N := by simp [mem_thinHyperplane_iff.mp hh]
  have hplus : IsWeakLaSupersol a V (fun x ↦ u (x + h)) :=
    (hsuper.translate_horizontal hh).mono fun x hx ↦ hVplus x hx
  have hminus : IsWeakLaSupersol a V (fun x ↦ u (x + (-h))) :=
    (hsuper.translate_horizontal hneg).mono fun x hx ↦ by
      simpa [sub_eq_add_neg] using hVminus x hx
  have hsum : (fun x ↦ u (x + h)) + (-2 : ℝ) • u + (fun x ↦ u (x + (-h))) = secondDiff h u := by
    ext x; simp [secondDiff_def, sub_eq_add_neg]
  rw [← hsum]; exact (hplus.add (hharm.smul (-2 : ℝ)).isWeakLaSupersol).add hminus

/-- Horizontal second-difference quotients of a weak `L_a`-supersolution on `U` that is weakly
`L_a`-harmonic on `V` remain weak `L_a`-supersolutions on `V` when `V ± h ⊆ U`. -/
theorem isWeakLaSupersol_secondDiffQuot (hh : h ∈ thinHyperplane N)
    (hsuper : IsWeakLaSupersol a U u) (hharm : IsWeakLaHarmonic a V u)
    (hVplus : ∀ x ∈ V, x + h ∈ U) (hVminus : ∀ x ∈ V, x - h ∈ U) :
    IsWeakLaSupersol a V (secondDiffQuot h u) :=
  (isWeakLaSupersol_secondDiff hh hsuper hharm hVplus hVminus).smul
    (inv_nonneg.mpr (sq_nonneg ‖h‖))

end SecondDiffPDE

/-! ### Weak `C²` Green's Identity -/

section WeakGreen

variable {N : ℕ}

private lemma hasDerivAt_abs_rpow {a t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ a) ((a / t) * |t| ^ a) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hpos' : 0 < -t := neg_pos.mpr hneg
    have hval : a * (-t) ^ (a - 1) * (-1) = (a / t) * |t| ^ a := by
      rw [abs_of_neg hneg, Real.rpow_sub hpos', Real.rpow_one]; field_simp [ht]
    exact (hval ▸ (Real.hasDerivAt_rpow_const (p := a) (Or.inl hpos'.ne')).comp t
      (hasDerivAt_neg t)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hneg] with s hs; simp [abs_of_neg hs])
  · have hval : a * t ^ (a - 1) = (a / t) * |t| ^ a := by
      rw [abs_of_pos hpos, Real.rpow_sub hpos, Real.rpow_one]; field_simp [ht]
    exact (hval ▸ Real.hasDerivAt_rpow_const (p := a) (Or.inl hpos.ne')).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hpos] with s hs; rw [abs_of_pos hs])


private lemma hasDerivAt_comp_splitVec {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) (hu : DifferentiableAt ℝ u (splitVec x' t)) :
    HasDerivAt (fun s : ℝ ↦ u (splitVec x' s))
      (partialDeriv (Fin.last N) u (splitVec x' t)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ splitVec x' s) (EuclideanSpace.single (Fin.last N) 1) t := by
    have hfun : (fun s : ℝ ↦ splitVec x' s) =
        fun s : ℝ ↦ thinEmbed x' + s • EuclideanSpace.single (Fin.last N) 1 := by
      ext s j; exact Fin.lastCases (by simp [thinEmbed_def])
        (fun i ↦ by simp [thinEmbed_def, Fin.castSucc_ne_last]) j
    rw [hfun]
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single (Fin.last N) (1 : ℝ))).const_add
        (thinEmbed x')
  exact hu.hasFDerivAt.comp_hasDerivAt t hline


private lemma contDiff_deriv_of_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2

private lemma continuous_deriv_deriv_of_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (deriv (deriv g)) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp (contDiff_deriv_of_two hg)).2.2.continuous

private lemma abs_le_mul_of_deriv_bound {f f' : ℝ → ℝ} {R C t : ℝ} (hR : 0 ≤ R) (hf0 : f 0 = 0)
    (hderiv : ∀ s ∈ Icc (-R) R, HasDerivAt f (f' s) s)
    (hbound : ∀ s ∈ Icc (-R) R, |f' s| ≤ C) (ht : t ∈ Icc (-R) R) : |f t| ≤ C * |t| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-R) R)
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) (fun s hs ↦ by simpa using hbound s hs)
    (convex_Icc _ _) ⟨by linarith, hR⟩ ht
  simpa [hf0, Real.norm_eq_abs] using hmv


private lemma integral_eq_intervalIntegral_of_ae_vanish {R : ℝ} (hR : 0 ≤ R) {F G : ℝ → ℝ}
    (hae : F =ᵐ[volume] G) (hF : ∀ t, R ≤ |t| → F t = 0) :
    ∫ t : ℝ, F t = ∫ t in (-R)..R, G t := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ← setIntegral_congr_ae measurableSet_Ioc (hae.mono fun t ht _ ↦ ht)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hF t ?_).symm
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

private lemma isCompact_splitBox (R : ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin (N + 1)) |
      ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} := by
  have hEq : {y : EuclideanSpace ℝ (Fin (N + 1)) |
      ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} =
      splitVecCLE '' (closedBall (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Icc (-R) R) := by
    ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(horizontalProj y, verticalCoord y),
        ⟨by simpa [mem_closedBall_zero_iff] using h1, abs_le.mp h2⟩,
        splitVec_horizontalProj_verticalCoord y⟩,
      fun ⟨⟨_, _⟩, ⟨h1, h2⟩, h⟩ ↦ h ▸ ⟨by simpa [mem_closedBall_zero_iff] using h1,
        by simpa [abs_le] using h2⟩⟩
  rw [hEq]; exact ((isCompact_closedBall 0 R).prod isCompact_Icc).image splitVecCLE.continuous


private lemma integrable_abs_rpow_on_compact {a : ℝ} (ha : -1 < a)
    {K : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hK : IsCompact K) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord x| ^ a) K volume := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  let R : ℝ := max R₀ 1; have hR0 : 0 ≤ R := by positivity
  have hKsub : K ⊆ {y | ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} := fun y hy ↦ by
    have hnorm : ‖y‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₀ hy)).trans (le_max_left _ _)
    exact ⟨(norm_horizontalProj_le y).trans hnorm, (abs_verticalCoord_le_norm y).trans hnorm⟩
  have hmeas : AEStronglyMeasurable (K.indicator fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      |verticalCoord x| ^ a) volume :=
    ((continuous_abs.comp continuous_verticalCoord).measurable.pow_const
      a).aestronglyMeasurable.indicator
      hK.measurableSet
  refine (integrable_indicator_iff hK.measurableSet).mp ?_
  refine integrable_of_box_rpow_bound (R := R) (M := 1) ha hR0 hmeas
    (fun x hx ↦ indicator_of_notMem (fun hm ↦ hx (hKsub hm)) _)
    fun x _ _ _ ↦ ?_
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a), one_mul]
  · rw [indicator_of_notMem hxK, norm_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) a)


private lemma partialDeriv_eq_inner_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (_hf : DifferentiableAt ℝ f x) (i : Fin d) :
    partialDeriv i f x = ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
  rw [partialDeriv_apply, ← toDual_gradient]
  rfl

private lemma inner_gradient_eq_sum_partialDeriv {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ⟪gradient f x, gradient g x⟫_ℝ = ∑ i : Fin d, partialDeriv i f x * partialDeriv i g x := by
  have hinner : ⟪gradient f x, gradient g x⟫_ℝ = ∑ i : Fin d, gradient g x i * gradient f x i :=
    PiLp.inner_apply (gradient f x) (gradient g x)
  rw [hinner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi : partialDeriv i f x = gradient f x i := by
    rw [partialDeriv_eq_inner_gradient hf i, PiLp.inner_apply]; simp [PiLp.single_apply]
  have hgi : partialDeriv i g x = gradient g x i := by
    rw [partialDeriv_eq_inner_gradient hg i, PiLp.inner_apply]; simp [PiLp.single_apply]
  rw [hfi, hgi, mul_comm]

private lemma hasCompactSupport_partialDeriv {d : ℕ} (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hsupp : HasCompactSupport g) :
    HasCompactSupport (partialDeriv i g) := by
  rw [partialDeriv_def]
  exact HasCompactSupport.comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i 1)) (hsupp.fderiv ℝ) rfl

private lemma integral_mul_partialDeriv_eq_neg {d : ℕ} (i : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) :
    ∫ x, f x * partialDeriv i g x = -∫ x, partialDeriv i f x * g x := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ k =>
    obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1)))
    let R : ℝ := max R₀ 0 + 1; have hR0 : 0 ≤ R := by linarith [le_max_right R₀ 0]
    let emb : ℝ × (Fin k → ℝ) → EuclideanSpace ℝ (Fin (k + 1)) :=
      fun p ↦ WithLp.toLp 2 (i.insertNth p.1 p.2)
    have hmp : MeasurePreserving emb (volume.prod volume) volume :=
      (PiLp.volume_preserving_toLp (Fin (k + 1))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
    have hme : MeasurableEmbedding emb :=
      (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).measurableEmbedding.comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm.measurableEmbedding
    have hi1 : Integrable (fun p ↦ f (emb p) * partialDeriv i g (emb p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb hme).mpr
        ((hf.continuous.mul
          (PaperLib.Analysis.PDE.ContDiff.partialDeriv hg (m := 0) (by norm_num) i).continuous
          ).integrable_of_hasCompactSupport (hasCompactSupport_partialDeriv i hsupp).mul_left)
    have hi2 : Integrable (fun p ↦ partialDeriv i f (emb p) * g (emb p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb hme).mpr
        (((PaperLib.Analysis.PDE.ContDiff.partialDeriv hf (m := 0)
            (by norm_num) i).continuous.mul hg.continuous
          ).integrable_of_hasCompactSupport hsupp.mul_left)
    rw [← hmp.integral_comp hme (fun x ↦ f x * partialDeriv i g x),
      ← hmp.integral_comp hme (fun x ↦ partialDeriv i f x * g x),
      integral_prod_symm _ hi1, integral_prod_symm _ hi2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ emb (t, y)) (EuclideanSpace.single i 1) s := by
      intro s
      have hfun : (fun t : ℝ ↦ emb (t, y)) =
          fun t : ℝ ↦ emb (0, y) + t • EuclideanSpace.single i 1 := by
        ext t j; refine i.succAboveCases (by simp [emb])
          (fun m ↦ by simp [emb, Fin.succAbove_ne]) j
      rw [hfun]; simpa only [one_smul, id_eq] using
        ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (emb (0, y))
    have hvan : ∀ s : ℝ, R ≤ |s| → g (emb (s, y)) = 0 ∧ partialDeriv i g (emb (s, y)) = 0 := by
      intro s hs
      have hnot : emb (s, y) ∉ tsupport g := fun hm ↦ by
        have hle : ‖emb (s, y)‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hm)
        have hsi : |s| ≤ ‖emb (s, y)‖ := by simpa [emb] using PiLp.norm_apply_le (emb (s, y)) i
        linarith [le_max_left R₀ 0]
      exact ⟨image_eq_zero_of_notMem_tsupport hnot,
        by rw [partialDeriv_congr_nhds i (notMem_tsupport_iff_eventuallyEq.mp hnot),
          partialDeriv_zero]⟩
    dsimp only
    rw [integral_eq_intervalIntegral_of_ae_vanish hR0 EventuallyEq.rfl
          (fun s hs ↦ by rw [(hvan s hs).2, mul_zero]),
      integral_eq_intervalIntegral_of_ae_vanish hR0 EventuallyEq.rfl
          (fun s hs ↦ by rw [(hvan s hs).1, mul_zero])]
    have hcl : Continuous (fun s : ℝ ↦ emb (s, y)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        i.succAboveCases (by simp only [Fin.insertNth_apply_same]; exact continuous_id)
          (fun _ ↦ by simp only [Fin.insertNth_apply_succAbove]; exact continuous_const) j)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
      (u := fun s ↦ f (emb (s, y))) (v := fun s ↦ g (emb (s, y)))
      (u' := fun s ↦ partialDeriv i f (emb (s, y))) (v' := fun s ↦ partialDeriv i g (emb (s, y)))
      (fun s _ ↦ (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline s))
      (fun s _ ↦ (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline s))
      (((PaperLib.Analysis.PDE.ContDiff.partialDeriv hf (m := 0)
        (by norm_num) i).continuous.comp hcl).intervalIntegrable _ _)
      (((PaperLib.Analysis.PDE.ContDiff.partialDeriv hg (m := 0)
        (by norm_num) i).continuous.comp hcl).intervalIntegrable _ _)
    rw [hibp, (hvan R (by rw [abs_of_nonneg hR0])).1,
      (hvan (-R) (by rw [abs_neg, abs_of_nonneg hR0])).1]; ring

private lemma vertical_weak_ibp_side_1d {a b c : ℝ} (ha : -1 < a) (hbc : b ≤ c)
    (h0not : (0 : ℝ) ∉ Ioo b c) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf0 : deriv f 0 = 0)
    (hb : (|b| ^ a * deriv f b) * g b = 0) (hc : (|c| ^ a * deriv f c) * g c = 0) :
    ∫ t in b..c, (|t| ^ a * deriv f t) * deriv g t =
      -∫ t in b..c, (|t| ^ a * (deriv (deriv f) t + (a / t) * deriv f t)) * g t := by
  let F : ℝ → ℝ := fun t ↦ |t| ^ a * deriv f t
  let F' : ℝ → ℝ := fun t ↦ |t| ^ a * (deriv (deriv f) t + (a / t) * deriv f t)
  have hF_cont : Continuous F := continuous_weightedVerticalFlux_1d ha hf hf0
  have hF_deriv : ∀ t ∈ Ioo (min b c) (max b c), HasDerivAt F (F' t) t := fun t ht ↦ by
    rw [min_eq_left hbc, max_eq_right hbc] at ht
    have ht0 : t ≠ 0 := fun h ↦ h0not (h ▸ ht)
    convert (hasDerivAt_abs_rpow ht0).mul
      ((contDiff_deriv_of_two hf).differentiable (by simp) t).hasDerivAt using 1
    dsimp only [F']; ring
  have hG_deriv : ∀ t ∈ Ioo (min b c) (max b c), HasDerivAt g (deriv g t) t := fun t _ ↦
    (hg.differentiable (by simp) t).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := b) (b := c) (u := F) (v := g) (u' := F') (v' := deriv g)
    hF_cont.continuousOn hg.continuous.continuousOn hF_deriv hG_deriv
    (intervalIntegrable_weightedDiv_1d ha hf hf0 b c)
    ((hg.continuous_deriv le_rfl).intervalIntegrable b c)
  dsimp only [F] at hibp; rw [hibp, hb, hc]; ring


private lemma contDiff_splitVec_slice {N : ℕ} (t : ℝ) :
    ContDiff ℝ 2 (fun x' : EuclideanSpace ℝ (Fin N) ↦ splitVec x' t) :=
  (splitVecCLE (N := N)).contDiff.comp (contDiff_id.prodMk contDiff_const)

private lemma partialDeriv_splitVec_slice {N : ℕ} (t : ℝ)
    {f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (i : Fin N) (x' : EuclideanSpace ℝ (Fin N))
    (hf : DifferentiableAt ℝ f (splitVec x' t)) :
    partialDeriv i (fun y' ↦ f (splitVec y' t)) x' = partialDeriv i.castSucc f (splitVec x' t) := by
  have hfd : HasFDerivAt (fun y' ↦ splitVec y' t)
      (splitVecCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).prod 0)) x' :=
    splitVecCLE.hasFDerivAt.comp x' ((hasFDerivAt_id x').prodMk (hasFDerivAt_const t x'))
  have hcomp : HasFDerivAt (fun y' ↦ f (splitVec y' t))
      ((fderiv ℝ f (splitVec x' t)).comp
        (splitVecCLE.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).prod 0))) x' :=
    hf.hasFDerivAt.comp x' hfd
  rw [partialDeriv_apply, hcomp.fderiv, partialDeriv_apply]
  change fderiv ℝ f (splitVec x' t) (splitVec (EuclideanSpace.single i 1) 0) = _
  congr 1; ext j; exact Fin.lastCases (by simp [Fin.castSucc_ne_last])
    (fun m ↦ by rw [splitVec_castSucc]; simp [PiLp.single_apply, Fin.castSucc_inj]) j

private lemma partialDeriv2_splitVec_slice {N : ℕ} (t : ℝ)
    {f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin N) :
    partialDeriv i (partialDeriv i (fun y' ↦ f (splitVec y' t))) =
      fun y' ↦ partialDeriv i.castSucc (partialDeriv i.castSucc f) (splitVec y' t) := by
  rw [show partialDeriv i (fun y' ↦ f (splitVec y' t)) =
      fun y' ↦ partialDeriv i.castSucc f (splitVec y' t) from
    funext fun y' ↦ partialDeriv_splitVec_slice t i y' (hf.differentiable (by simp) _)]
  exact funext fun y' ↦ partialDeriv_splitVec_slice t i y'
    ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hf (m := 1) (by norm_num)
      i.castSucc).differentiable (by simp) _)

/-- Every `C¹` function on `interior U` belongs to `H¹_loc(interior U, |x_{N+1}|^a dx)` when
`-1 < a`. -/
theorem memWeightedH1LocLa_of_contDiffOn {a : ℝ} (ha : -1 < a)
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : ContDiffOn ℝ 1 u (interior U)) : MemWeightedH1LocLa a U u := by
  refine ⟨gradient u, hasWeakFDerivOn_gradient_of_contDiffOn hu, fun K hK hKU ↦ ?_⟩
  have hfin : ((weightedLebesgue fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      |verticalCoord x| ^ a).restrict K) Set.univ < ⊤ := by
    have hint := integrable_abs_rpow_on_compact (N := N) ha hK
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, weightedLebesgue_def,
      withDensity_apply _ hK.measurableSet]
    refine (lintegral_mono fun x ↦ ?_).trans_lt hint.hasFiniteIntegral
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hfin_inst : IsFiniteMeasure ((weightedLebesgue fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      |verticalCoord x| ^ a).restrict K) := ⟨hfin⟩
  have hg_cont : ContinuousOn (gradient u) (interior U) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl)
  obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn.mono hKU)
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn (hg_cont.mono hKU)
  have hu_m : AEStronglyMeasurable u
      ((weightedLebesgue fun x ↦ |verticalCoord x| ^ a).restrict K) := by
    rw [weightedLebesgue_def, MeasureTheory.restrict_withDensity' K]
    exact ((hu.continuousOn.mono hKU).aestronglyMeasurable hK.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hg_m : AEStronglyMeasurable (gradient u)
      ((weightedLebesgue fun x ↦ |verticalCoord x| ^ a).restrict K) := by
    rw [weightedLebesgue_def, MeasureTheory.restrict_withDensity' K]
    exact ((hg_cont.mono hKU).aestronglyMeasurable hK.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  refine ⟨MemLp.of_bound hu_m Mu ?_, MemLp.of_bound hg_m Mg ?_⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx; exact hMu x hx
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx; exact hMg x hx


/-- **Weak Green's integration by parts for `L_a`** (`-1 < a`): for every vertically even `C²`
function `u` and every smooth compactly supported test function `φ` (with no vertical Neumann
restriction on `φ`), both `|x_{N+1}|^a ⟪∇ u, ∇ φ⟫` and `(L_a u) · φ` are integrable on `ℝ^{N+1}`
and satisfy `∫ |x_{N+1}|^a ⟪∇ u, ∇ φ⟫ = - ∫ (L_a u) · φ`. -/
theorem integral_weighted_gradient_inner_eq_neg {N : ℕ} {a : ℝ} (ha : -1 < a)
    {u φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : ContDiff ℝ 2 u) (heven : IsVerticallyEven u)
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    Integrable (fun x ↦ |verticalCoord x| ^ a * ⟪gradient u x, gradient φ x⟫_ℝ) volume ∧
      Integrable (fun x ↦ caffarelliSilvestreOp a u x * φ x) volume ∧
      ∫ x, |verticalCoord x| ^ a * ⟪gradient u x, gradient φ x⟫_ℝ =
        -∫ x, caffarelliSilvestreOp a u x * φ x := by
  have hu0 := partialDeriv_last_thinEmbed_eq_zero_of_isVerticallyEven
    (hu.differentiable (by simp)) heven
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  let R₁ : ℝ := max R₀ 0; let R : ℝ := R₁ + 1; have hR0 : 0 ≤ R := by positivity
  have hts : tsupport φ ⊆ {y | ‖horizontalProj y‖ ≤ R₁ ∧ |verticalCoord y| ≤ R₁} := fun y hy ↦ by
    have hnorm : ‖y‖ ≤ R₁ := (mem_closedBall_zero_iff.mp (hR₀ hy)).trans (le_max_left _ _)
    exact ⟨(norm_horizontalProj_le y).trans hnorm, (abs_verticalCoord_le_norm y).trans hnorm⟩
  have htsR : tsupport φ ⊆ {y | ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} :=
    hts.trans fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  obtain ⟨M₁u, M₂u, _, _, hhlu, hvdu⟩ := exists_box_bound_of_contDiff_two hu hu0 a R
  obtain ⟨Mφ, hMφ⟩ :=
    (isCompact_splitBox R).exists_bound_of_continuousOn hφ1.continuous.continuousOn
  have hw_m : Measurable (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord x| ^ a) :=
    (continuous_abs.comp continuous_verticalCoord).measurable.pow_const a
  have hgu_cont : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))).symm.continuous.comp
      (hu1.continuous_fderiv one_ne_zero)
  have hgφ_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))).symm.continuous.comp
      (hφ1.continuous_fderiv one_ne_zero)
  obtain ⟨Mgu, hMgu⟩ := (isCompact_splitBox R).exists_bound_of_continuousOn hgu_cont.continuousOn
  obtain ⟨Mgφ, hMgφ⟩ := (isCompact_splitBox R).exists_bound_of_continuousOn hgφ_cont.continuousOn
  have hi_grad : Integrable (fun x ↦ |verticalCoord x| ^ a * ⟪gradient u x, gradient φ x⟫_ℝ)
      volume := by
    refine integrable_of_box_rpow_bound (R := R) (M := max Mgu 0 * max Mgφ 0) ha hR0
      (hw_m.aestronglyMeasurable.mul (hgu_cont.inner hgφ_cont).aestronglyMeasurable)
      (fun x hx ↦ by rw [gradient_eq_zero_of_notMem_tsupport fun h ↦ hx (htsR h),
        inner_zero_right, mul_zero]) fun x h1 h2 _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a),
      mul_comm (max Mgu 0 * max Mgφ 0)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((hMgu x ⟨h1, h2⟩).trans (le_max_left _ _)) ((hMgφ x ⟨h1, h2⟩).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))) (Real.rpow_nonneg (abs_nonneg _) a)
  have hi_hl : Integrable (fun x ↦ |verticalCoord x| ^ a * horizontalLaplacian u x * φ x)
      volume := by
    refine integrable_of_box_rpow_bound (R := R) (M := M₁u * max Mφ 0) ha hR0
      (((hw_m.mul (continuous_horizontalLaplacian hu).measurable).aestronglyMeasurable).mul
        hφ1.continuous.aestronglyMeasurable)
      (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (htsR h), mul_zero])
      fun x h1 h2 _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a)]
    calc (|verticalCoord x| ^ a * |horizontalLaplacian u x|) * |φ x|
        ≤ (|verticalCoord x| ^ a * M₁u) * max Mφ 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hhlu x h1 h2) (Real.rpow_nonneg (abs_nonneg _) a))
            ((hMφ x ⟨h1, h2⟩).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      _ = M₁u * max Mφ 0 * |verticalCoord x| ^ a := by ring
  have hi_vd : Integrable (fun x ↦ weightedVerticalDiv a u x * φ x) volume := by
    refine integrable_of_box_rpow_bound (R := R) (M := M₂u * max Mφ 0) ha hR0
      ((aestronglyMeasurable_weightedVerticalDiv a hu).mul hφ1.continuous.aestronglyMeasurable)
      (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (htsR h), mul_zero])
      fun x h1 h2 hne ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |weightedVerticalDiv a u x| * |φ x|
        ≤ (M₂u * |verticalCoord x| ^ a) * max Mφ 0 :=
          mul_le_mul (hvdu x h1 h2 hne) ((hMφ x ⟨h1, h2⟩).trans (le_max_left _ _))
            (abs_nonneg _) (by positivity)
      _ = M₂u * max Mφ 0 * |verticalCoord x| ^ a := by ring
  have hi_op : Integrable (fun x ↦ caffarelliSilvestreOp a u x * φ x) volume := by
    have hrew : (fun x ↦ caffarelliSilvestreOp a u x * φ x) =
        fun x ↦ |verticalCoord x| ^ a * horizontalLaplacian u x * φ x +
          weightedVerticalDiv a u x * φ x := funext fun x ↦ by
      simp [caffarelliSilvestreOp_def, add_mul]
    rw [hrew]; exact hi_hl.add hi_vd
  refine ⟨hi_grad, hi_op, ?_⟩
  have hms : MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) :=
    (splitVecCLE (N := N)).toHomeomorph.measurableEmbedding
  have hi_pd : ∀ j : Fin (N + 1), Integrable (fun x ↦ |verticalCoord x| ^ a *
      (partialDeriv j u x * partialDeriv j φ x)) volume := fun j ↦ by
    let pdu := PaperLib.Analysis.PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) j
    let pdφ := PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ1 (m := 0) le_rfl j
    obtain ⟨A, hA⟩ :=
      (isCompact_splitBox R).exists_bound_of_continuousOn pdu.continuous.continuousOn
    obtain ⟨B, hB⟩ :=
      (isCompact_splitBox R).exists_bound_of_continuousOn pdφ.continuous.continuousOn
    refine integrable_of_box_rpow_bound (R := R) (M := max A 0 * max B 0) ha hR0
      (hw_m.aestronglyMeasurable.mul (pdu.continuous.mul pdφ.continuous).aestronglyMeasurable)
      (fun x hx ↦ by
        have h0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (htsR h)
        rw [partialDeriv_congr_nhds j h0, partialDeriv_zero, mul_zero, mul_zero])
      fun x h1 h2 _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a)]
    calc |verticalCoord x| ^ a * (|partialDeriv j u x| * |partialDeriv j φ x|)
        ≤ |verticalCoord x| ^ a * (max A 0 * max B 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ((hA x ⟨h1, h2⟩).trans (le_max_left _ _))
            ((hB x ⟨h1, h2⟩).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
            (Real.rpow_nonneg (abs_nonneg _) a)
      _ = max A 0 * max B 0 * |verticalCoord x| ^ a := by ring
  have hinner_eq : (fun x ↦ |verticalCoord x| ^ a * ⟪gradient u x, gradient φ x⟫_ℝ) =
      fun x ↦ (∑ i : Fin N, |verticalCoord x| ^ a *
          (partialDeriv i.castSucc u x * partialDeriv i.castSucc φ x)) +
        |verticalCoord x| ^ a *
          (partialDeriv (Fin.last N) u x * partialDeriv (Fin.last N) φ x) := funext fun x ↦ by
    rw [inner_gradient_eq_sum_partialDeriv (hu1.differentiable one_ne_zero x)
      (hφ1.differentiable one_ne_zero x), Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
  rw [hinner_eq, integral_add (integrable_finsetSum _ fun i _ ↦ hi_pd i.castSucc)
    (hi_pd (Fin.last N))]
  have hhoriz : ∫ x, (∑ i : Fin N, |verticalCoord x| ^ a *
      (partialDeriv i.castSucc u x * partialDeriv i.castSucc φ x)) =
      -∫ x, |verticalCoord x| ^ a * horizontalLaplacian u x * φ x := by
    have hi_hsum' : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        ∑ i : Fin N, |verticalCoord (splitVec p.1 p.2)| ^ a *
          (partialDeriv i.castSucc u (splitVec p.1 p.2) *
            partialDeriv i.castSucc φ (splitVec p.1 p.2))) (volume.prod volume) :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (measurePreserving_splitVec.integrable_comp_emb hms).mpr (hi_pd i.castSucc)
    have hi_hl' : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        |verticalCoord (splitVec p.1 p.2)| ^ a *
          horizontalLaplacian u (splitVec p.1 p.2) * φ (splitVec p.1 p.2)) (volume.prod volume) :=
      (measurePreserving_splitVec.integrable_comp_emb hms).mpr hi_hl
    rw [← measurePreserving_splitVec.integral_comp hms,
      ← measurePreserving_splitVec.integral_comp hms,
      integral_prod_symm _ hi_hsum', integral_prod_symm _ hi_hl', ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; simp only [verticalCoord_splitVec]
    let slice : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N + 1)) := fun x' ↦ splitVec x' t
    have hslice_cd := contDiff_splitVec_slice (N := N) t
    have hsupp_slice : HasCompactSupport (fun x' ↦ φ (slice x')) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x' hx' ↦
        mem_closedBall_zero_iff.mpr (by simpa [slice] using (htsR (subset_tsupport φ hx')).1)
    have hpd1_u : ∀ (i : Fin N) (x' : EuclideanSpace ℝ (Fin N)),
        partialDeriv i.castSucc u (slice x') = partialDeriv i (fun y' ↦ u (slice y')) x' :=
      fun i x' ↦ (partialDeriv_splitVec_slice t i x' (hu1.differentiable one_ne_zero _)).symm
    have hpd1_φ : ∀ (i : Fin N) (x' : EuclideanSpace ℝ (Fin N)),
        partialDeriv i.castSucc φ (slice x') = partialDeriv i (fun y' ↦ φ (slice y')) x' :=
      fun i x' ↦ (partialDeriv_splitVec_slice t i x' (hφ1.differentiable one_ne_zero _)).symm
    have hint1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun x' ↦ |t| ^ a *
          (partialDeriv i.castSucc u (slice x') * partialDeriv i.castSucc φ (slice x'))) volume :=
      fun i _ ↦ by
        simp_rw [hpd1_u i, hpd1_φ i]
        exact ((((PaperLib.Analysis.PDE.ContDiff.partialDeriv (hu1.comp (hslice_cd.of_le
          (by norm_num))) (m := 0) le_rfl i).continuous.mul
          (PaperLib.Analysis.PDE.ContDiff.partialDeriv (hφ1.comp (hslice_cd.of_le (by norm_num)))
            (m := 0) le_rfl i).continuous).const_mul _).integrable_of_hasCompactSupport
          (hasCompactSupport_partialDeriv i hsupp_slice).mul_left.mul_left)
    have hint2 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun x' ↦ |t| ^ a *
          (partialDeriv i.castSucc (partialDeriv i.castSucc u) (slice x') * φ (slice x')))
          volume := fun i _ ↦
      ((((PaperLib.Analysis.PDE.ContDiff.partialDeriv
        (PaperLib.Analysis.PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) i.castSucc)
        (m := 0) (by norm_num) i.castSucc).continuous.comp hslice_cd.continuous).mul
        (hφ1.continuous.comp hslice_cd.continuous)).const_mul _).integrable_of_hasCompactSupport
        hsupp_slice.mul_left.mul_left
    simp_rw [horizontalLaplacian_def, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum Finset.univ hint1, integral_finsetSum Finset.univ hint2,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    have hibp := integral_mul_partialDeriv_eq_neg i
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv (hu.comp hslice_cd) (m := 1) (by norm_num) i)
      (hφ1.comp (hslice_cd.of_le (by norm_num))) hsupp_slice
    have hpd2_u : ∀ x', partialDeriv i.castSucc (partialDeriv i.castSucc u) (slice x') =
        partialDeriv i (partialDeriv i (fun y' ↦ u (slice y'))) x' := fun x' ↦
      (congrFun (partialDeriv2_splitVec_slice t hu i) x').symm
    simp_rw [hpd1_u i, hpd1_φ i, hpd2_u]
    change |t| ^ a * ∫ x', partialDeriv i (u ∘ slice) x' *
        partialDeriv i (φ ∘ slice) x' =
      -(|t| ^ a * ∫ x', partialDeriv i (partialDeriv i (u ∘ slice)) x' * (φ ∘ slice) x')
    rw [hibp]; ring
  have hvert : ∫ x, |verticalCoord x| ^ a *
      (partialDeriv (Fin.last N) u x * partialDeriv (Fin.last N) φ x) =
      -∫ x, weightedVerticalDiv a u x * φ x := by
    have hi_v' : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        |verticalCoord (splitVec p.1 p.2)| ^ a *
          (partialDeriv (Fin.last N) u (splitVec p.1 p.2) *
            partialDeriv (Fin.last N) φ (splitVec p.1 p.2))) (volume.prod volume) :=
      (measurePreserving_splitVec.integrable_comp_emb hms).mpr (hi_pd (Fin.last N))
    have hi_vd' : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        weightedVerticalDiv a u (splitVec p.1 p.2) * φ (splitVec p.1 p.2)) (volume.prod volume) :=
      (measurePreserving_splitVec.integrable_comp_emb hms).mpr hi_vd
    rw [← measurePreserving_splitVec.integral_comp hms,
      ← measurePreserving_splitVec.integral_comp hms,
      integral_prod _ hi_v', integral_prod _ hi_vd', ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    let f : ℝ → ℝ := fun t ↦ u (splitVec x' t); let g : ℝ → ℝ := fun t ↦ φ (splitVec x' t)
    have hline_cd : ContDiff ℝ 2 (fun t : ℝ ↦ splitVec x' t) :=
      (splitVecCLE (N := N)).contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hf_cd : ContDiff ℝ 2 f := hu.comp hline_cd
    have hg_cd : ContDiff ℝ 1 g := hφ1.comp (hline_cd.of_le (by norm_num))
    have hderiv1_u : ∀ t, deriv f t = partialDeriv (Fin.last N) u (splitVec x' t) := fun t ↦
      (hasDerivAt_comp_splitVec x' t (hu.differentiable (by simp) _)).deriv
    have hderiv1_φ : ∀ t, deriv g t = partialDeriv (Fin.last N) φ (splitVec x' t) := fun t ↦
      (hasDerivAt_comp_splitVec x' t (hφ1.differentiable one_ne_zero _)).deriv
    have hderiv2_u : ∀ t, deriv (deriv f) t =
        partialDeriv (Fin.last N) (partialDeriv (Fin.last N) u) (splitVec x' t) := fun t ↦ by
      rw [show deriv f = fun s ↦ partialDeriv (Fin.last N) u (splitVec x' s) from funext hderiv1_u]
      exact (hasDerivAt_comp_splitVec x' t
        ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num)
          (Fin.last N)).differentiable (by simp) _)).deriv
    have hvan : ∀ t : ℝ, R ≤ |t| → g t = 0 ∧ deriv g t = 0 := fun t ht ↦ by
      have hnot : splitVec x' t ∉ tsupport φ := fun hm ↦ by
        have hvt := (hts hm).2; rw [verticalCoord_splitVec] at hvt; linarith
      exact ⟨by dsimp only [g]; exact image_eq_zero_of_notMem_tsupport hnot,
        by rw [hderiv1_φ, partialDeriv_congr_nhds (Fin.last N)
          (notMem_tsupport_iff_eventuallyEq.mp hnot), partialDeriv_zero]⟩
    have hae0 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
    have haeR : (fun t ↦ weightedVerticalDiv a u (splitVec x' t) * φ (splitVec x' t)) =ᵐ[volume]
        fun t ↦ (|t| ^ a * (deriv (deriv f) t + (a / t) * deriv f t)) * g t :=
      hae0.mono fun t ht ↦ by
        dsimp only; rw [weightedVerticalDiv_eq_of_verticalCoord_ne_zero hu.contDiffAt
          (by simpa using ht), verticalCoord_splitVec, ← hderiv1_u, ← hderiv2_u]
    dsimp only
    rw [show (fun t ↦ |verticalCoord (splitVec x' t)| ^ a *
          (partialDeriv (Fin.last N) u (splitVec x' t) *
            partialDeriv (Fin.last N) φ (splitVec x' t))) =
        fun t ↦ (|t| ^ a * deriv f t) * deriv g t from
        funext fun t ↦ by rw [verticalCoord_splitVec, hderiv1_u, hderiv1_φ]; ring]
    rw [integral_eq_intervalIntegral_of_ae_vanish hR0 EventuallyEq.rfl
          (fun t ht ↦ by rw [(hvan t ht).2, mul_zero]),
      integral_eq_intervalIntegral_of_ae_vanish hR0 haeR
          (fun t ht ↦ by rw [show φ (splitVec x' t) = g t from rfl, (hvan t ht).1, mul_zero])]
    have hf0 : deriv f 0 = 0 := by rw [hderiv1_u]; exact hu0 x'
    have hneg := vertical_weak_ibp_side_1d ha (by linarith : -R ≤ 0) (fun h ↦ lt_irrefl 0 h.2)
      hf_cd hg_cd hf0 (by rw [(hvan (-R) (by rw [abs_neg, abs_of_nonneg hR0])).1, mul_zero])
      (by rw [hf0, mul_zero, zero_mul])
    have hpos := vertical_weak_ibp_side_1d ha hR0 (fun h ↦ lt_irrefl 0 h.1) hf_cd hg_cd hf0
      (by rw [hf0, mul_zero, zero_mul])
      (by rw [(hvan R (by rw [abs_of_nonneg hR0])).1, mul_zero])
    have hfg_int : ∀ c d : ℝ,
        IntervalIntegrable (fun t ↦ (|t| ^ a * deriv f t) * deriv g t) volume c d := fun c d ↦
      ((continuous_weightedVerticalFlux_1d ha hf_cd hf0).mul
        (hg_cd.continuous_deriv le_rfl)).intervalIntegrable c d
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfg_int (-R) 0) (hfg_int 0 R),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_weightedDiv_1d ha hf_cd hf0 (-R) 0).mul_continuousOn
          hg_cd.continuous.continuousOn)
        ((intervalIntegrable_weightedDiv_1d ha hf_cd hf0 0 R).mul_continuousOn
          hg_cd.continuous.continuousOn), hneg, hpos]
    ring
  rw [hhoriz, hvert]
  simp only [caffarelliSilvestreOp_def, add_mul, integral_add hi_hl hi_vd]; ring

/-- A vertically even `C²` function satisfying `L_a u = 0` off `{x_{N+1} = 0}` (`-1 < a`) is
globally weakly `L_a`-harmonic in `H¹_loc(ℝ^{N+1}, |x_{N+1}|^a dx)`. -/
theorem isWeakLaHarmonic_of_contDiff_of_even {a : ℝ} (ha : -1 < a)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : ContDiff ℝ 2 u) (heven : IsVerticallyEven u)
    (hzero : ∀ x, verticalCoord x ≠ 0 → caffarelliSilvestreOp a u x = 0) :
    IsWeakLaHarmonic a Set.univ u := by
  have hmem :=
    memWeightedH1LocLa_of_contDiffOn ha (U := Set.univ) (hu.of_le (by norm_num)).contDiffOn
  refine ⟨hmem, fun φ hφ hcs _ ↦ ?_⟩
  obtain ⟨hiL, _, heq⟩ := integral_weighted_gradient_inner_eq_neg ha hu heven hφ hcs
  have hgrad : locWeakGrad ⟨interior (Set.univ : Set (EuclideanSpace ℝ (Fin (N + 1)))),
      isOpen_interior⟩ u =ᵐ[volume] gradient u := by
    simpa using locWeakGrad_ae_eq_gradient_of_contDiffOn
      (Ω := ⟨interior Set.univ, isOpen_interior⟩) ((hu.of_le (by norm_num)).contDiffOn)
  have hcongr : (fun x ↦ |verticalCoord x| ^ a *
      ⟪locWeakGrad ⟨interior Set.univ, isOpen_interior⟩ u x, gradient φ x⟫_ℝ) =ᵐ[volume]
      fun x ↦ |verticalCoord x| ^ a * ⟪gradient u x, gradient φ x⟫_ℝ :=
    hgrad.mono fun x hx ↦ by dsimp only; rw [hx]
  refine ⟨hiL.congr hcongr.symm, (integral_congr_ae hcongr).trans (heq.trans ?_)⟩
  rw [integral_eq_zero_of_ae (ae_verticalCoord_ne_zero.mono fun x hx ↦ by simp [hzero x hx]),
    neg_zero]

/-- A vertically even `C²` function satisfying `L_a u ≤ 0` off `{x_{N+1} = 0}` (`-1 < a`) is a
global weak `L_a`-supersolution in `H¹_loc(ℝ^{N+1}, |x_{N+1}|^a dx)`. -/
theorem isWeakLaSupersol_of_contDiff_of_even {a : ℝ} (ha : -1 < a)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : ContDiff ℝ 2 u) (heven : IsVerticallyEven u)
    (hnonpos : ∀ x, verticalCoord x ≠ 0 → caffarelliSilvestreOp a u x ≤ 0) :
    IsWeakLaSupersol a Set.univ u := by
  have hmem :=
    memWeightedH1LocLa_of_contDiffOn ha (U := Set.univ) (hu.of_le (by norm_num)).contDiffOn
  refine ⟨hmem, fun φ hφ hcs _ hnn ↦ ?_⟩
  obtain ⟨hiL, _, heq⟩ := integral_weighted_gradient_inner_eq_neg ha hu heven hφ hcs
  have hgrad : locWeakGrad ⟨interior (Set.univ : Set (EuclideanSpace ℝ (Fin (N + 1)))),
      isOpen_interior⟩ u =ᵐ[volume] gradient u := by
    simpa using locWeakGrad_ae_eq_gradient_of_contDiffOn
      (Ω := ⟨interior Set.univ, isOpen_interior⟩) ((hu.of_le (by norm_num)).contDiffOn)
  have hcongr : (fun x ↦ |verticalCoord x| ^ a *
      ⟪locWeakGrad ⟨interior Set.univ, isOpen_interior⟩ u x, gradient φ x⟫_ℝ) =ᵐ[volume]
      fun x ↦ |verticalCoord x| ^ a * ⟪gradient u x, gradient φ x⟫_ℝ :=
    hgrad.mono fun x hx ↦ by dsimp only; rw [hx]
  refine ⟨hiL.congr hcongr.symm, ?_⟩
  rw [integral_congr_ae hcongr, heq, neg_nonneg]
  exact integral_nonpos_of_ae (ae_verticalCoord_ne_zero.mono fun x hx ↦
    mul_nonpos_of_nonpos_of_nonneg (hnonpos x hx) (hnn x))

/-- Constant functions are weakly `L_a`-harmonic on every set when `-1 < a`. -/
theorem isWeakLaHarmonic_const {a : ℝ} (ha : -1 < a)
    (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) (c : ℝ) :
    IsWeakLaHarmonic a U (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ c) :=
  (isWeakLaHarmonic_of_contDiff_of_even ha contDiff_const (isVerticallyEven_const c)
    fun x _ ↦ caffarelliSilvestreOp_const a c x).mono (subset_univ U)

end WeakGreen

section Witnesses

variable {N : ℕ}

/-- Non-constant vertically even weakly `L_a`-harmonic quadratic polynomial
`u(x) = x₀² - (1 / (1 + a)) x_{N+1}²` on `ℝ^{N+1}` (`0 < N`, `-1 < a`). -/
theorem isWeakLaHarmonic_quadPoly {a : ℝ} (ha : -1 < a) (hN : 0 < N) :
    let i₀ : Fin (N + 1) := (⟨0, hN⟩ : Fin N).castSucc
    let u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
      fun x ↦ (x i₀) ^ 2 - (1 / (1 + a)) * (verticalCoord x) ^ 2
    IsVerticallyEven u ∧ IsWeakLaHarmonic a Set.univ u ∧
      u (EuclideanSpace.single i₀ 1) ≠ u 0 := by
  intro i₀ u
  have h1a : 1 + a ≠ 0 := by linarith
  have heven : IsVerticallyEven u := fun x ↦ by
    dsimp only [u, i₀]; rw [verticalCoord_reflectVertical, neg_sq]
    rw [show reflectVertical x (⟨0, hN⟩ : Fin N).castSucc = x (⟨0, hN⟩ : Fin N).castSucc by
      rw [reflectVertical_def, splitVec_castSucc, horizontalProj_apply]]
  have hu_eq : u = fun y ↦ (1 : ℝ) * (y (⟨0, hN⟩ : Fin N).castSucc) ^ 2 +
      (-(1 / (1 + a))) * (verticalCoord y) ^ 2 := funext fun y ↦ by dsimp [u, i₀]; ring
  have hu_cd : ContDiff ℝ 2 u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.pow 2).sub
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff.pow 2))
  refine ⟨heven, isWeakLaHarmonic_of_contDiff_of_even ha hu_cd heven fun x hx ↦ ?_, ?_⟩
  · rw [hu_eq, caffarelliSilvestreOp_quad ⟨0, hN⟩ hx]; field_simp [h1a]; ring
  · have hv0 : verticalCoord (EuclideanSpace.single i₀ (1 : ℝ)) = 0 := by
      rw [verticalCoord_def, PiLp.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.castSucc_ne_last _)
    simp [u, hv0]


/-- The vertically even quadratic function `u(x) = -x_{N+1}²` is a global weak `L_a`-supersolution
whenever `-1 < a`. -/
theorem isWeakLaSupersol_neg_verticalCoord_sq {a : ℝ} (ha : -1 < a) :
    IsVerticallyEven (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord x) ^ 2) ∧
      IsWeakLaSupersol a Set.univ
        (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord x) ^ 2) := by
  have heven : IsVerticallyEven (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord x) ^ 2) :=
    fun x ↦ by simp
  have hu_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord x) ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff.pow 2).neg
  refine ⟨heven, isWeakLaSupersol_of_contDiff_of_even ha hu_cd heven fun x hx ↦ ?_⟩
  rw [caffarelliSilvestreOp_neg_verticalCoord_sq hx]
  have hpos : 0 < (1 + a) * |verticalCoord x| ^ a :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (abs_pos.mpr hx) a)
  linarith


/-- The jump function `sign(x_{N+1})` does not belong to `H¹_loc(ℝ^{N+1}, |x_{N+1}|^a dx)` for
any `a : ℝ`, and hence is not weakly `L_a`-harmonic (separating `IsWeakLaHarmonic` from
`IsNeumannDistributionalLaHarmonic`). -/
theorem not_memWeightedH1LocLa_verticalSign (a : ℝ) :
    ¬ MemWeightedH1LocLa a Set.univ
      (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ if 0 ≤ verticalCoord x then (1 : ℝ) else -1) := by
  let v : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun x ↦ if 0 ≤ verticalCoord x then 1 else -1
  rintro ⟨g, hdg, _⟩
  let Ωpos : Opens (EuclideanSpace ℝ (Fin (N + 1))) :=
    ⟨{x | 0 < verticalCoord x}, isOpen_lt continuous_const continuous_verticalCoord⟩
  let Ωneg : Opens (EuclideanSpace ℝ (Fin (N + 1))) :=
    ⟨{x | verticalCoord x < 0}, isOpen_lt continuous_verticalCoord continuous_const⟩
  have hdg_pos : HasWeakFDerivOn volume Ωpos (fun _ ↦ (1 : ℝ)) (fun x ↦ innerSL ℝ (g x)) :=
    (hdg.mono (by simp)).congr_ae
      (ae_restrict_of_forall_mem Ωpos.isOpen.measurableSet fun x hx ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hx.le h)
  have hdg_neg : HasWeakFDerivOn volume Ωneg (fun _ ↦ (-1 : ℝ)) (fun x ↦ innerSL ℝ (g x)) :=
    (hdg.mono (by simp)).congr_ae
      (ae_restrict_of_forall_mem Ωneg.isOpen.measurableSet fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge)
  have hdg_pos0 : HasWeakFDerivOn volume Ωpos (fun _ ↦ (1 : ℝ))
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ)) :=
    hasWeakFDerivOn_iff.2 fun v' ↦ by
      simpa using hasWeakLineDerivOn_const (μ := volume) (Ω := Ωpos) (v := v') (1 : ℝ)
  have hdg_neg0 : HasWeakFDerivOn volume Ωneg (fun _ ↦ (-1 : ℝ))
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ)) :=
    hasWeakFDerivOn_iff.2 fun v' ↦ by
      simpa using hasWeakLineDerivOn_const (μ := volume) (Ω := Ωneg) (v := v') (-1 : ℝ)
  have hg_pos : ∀ᵐ x ∂volume.restrict Ωpos, g x = 0 :=
    (hdg_pos.ae_eq hdg_pos0).mono fun x hx ↦ innerSL_inj.mp (hx.trans (map_zero (innerSL ℝ)).symm)
  have hg_neg : ∀ᵐ x ∂volume.restrict Ωneg, g x = 0 :=
    (hdg_neg.ae_eq hdg_neg0).mono fun x hx ↦ innerSL_inj.mp (hx.trans (map_zero (innerSL ℝ)).symm)
  have hg0 : g =ᵐ[volume] 0 := by
    rw [ae_restrict_iff' Ωpos.isOpen.measurableSet] at hg_pos
    rw [ae_restrict_iff' Ωneg.isOpen.measurableSet] at hg_neg
    filter_upwards [ae_verticalCoord_ne_zero, hg_pos, hg_neg] with x hx h1 h2
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact h2 hlt
    · exact h1 hgt
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin (N + 1))) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ψ : 𝓓(⟨interior (Set.univ : Set (EuclideanSpace ℝ (Fin (N + 1)))), isOpen_interior⟩, ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, by simp⟩
  have hibp := (hasWeakFDerivOn_iff.1 hdg
    (EuclideanSpace.single (Fin.last N) (1 : ℝ))).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hrhs : ∫ x, (ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) x •
      innerSL ℝ (g x) (EuclideanSpace.single (Fin.last N) (1 : ℝ)) = 0 :=
    integral_eq_zero_of_ae (hg0.mono fun x hx ↦ by simp [hx])
  rw [hrhs, neg_zero] at hibp
  have hlhs : ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) x
      (EuclideanSpace.single (Fin.last N) (1 : ℝ)) • v x =
      -2 * ∫ x' : EuclideanSpace ℝ (Fin N), b (thinEmbed x') := by
    have hms : MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) :=
      (splitVecCLE (N := N)).toHomeomorph.measurableEmbedding
    have hb1 : ContDiff ℝ 1 (b : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) := b.contDiff (n := 1)
    have hb_pd : ContDiff ℝ 0 (partialDeriv (Fin.last N) b) :=
      PaperLib.Analysis.PDE.ContDiff.partialDeriv hb1 (m := 0) le_rfl (Fin.last N)
    have hi_lhs : Integrable (fun x ↦ partialDeriv (Fin.last N) b x * v x) volume :=
      (hb_pd.continuous.norm.integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv (Fin.last N) b.hasCompactSupport).norm).mono'
        (hb_pd.continuous.aestronglyMeasurable.mul
          (measurable_const.ite (measurableSet_le measurable_const
            continuous_verticalCoord.measurable) measurable_const).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hv1 : |v x| = 1 := by dsimp [v]; split_ifs <;> norm_num
          rw [hv1, mul_one, Real.norm_eq_abs])
    have hld : (fun x ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) x
        (EuclideanSpace.single (Fin.last N) (1 : ℝ)) • v x) =
        fun x ↦ partialDeriv (Fin.last N) b x * v x := funext fun x ↦ by
      change lineDeriv ℝ (b : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) x
        (EuclideanSpace.single (Fin.last N) (1 : ℝ)) * v x = _
      rw [(hb1.differentiable one_ne_zero x).lineDeriv_eq_fderiv, partialDeriv_apply]
    rw [hld, ← measurePreserving_splitVec.integral_comp hms
        (fun x ↦ partialDeriv (Fin.last N) b x * v x)]
    rw [integral_prod (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        partialDeriv (Fin.last N) b (splitVec p.1 p.2) * v (splitVec p.1 p.2))
      ((measurePreserving_splitVec.integrable_comp_emb hms).mpr hi_lhs)]
    have hslice : ∀ x' : EuclideanSpace ℝ (Fin N),
        ∫ t : ℝ, partialDeriv (Fin.last N) b (splitVec x' t) * v (splitVec x' t) =
          -2 * b (thinEmbed x') := fun x' ↦ by
      let f : ℝ → ℝ := fun t ↦ b (splitVec x' t)
      have hline : ContDiff ℝ 1 (fun t : ℝ ↦ splitVec x' t) :=
        (splitVecCLE (N := N)).contDiff.comp (contDiff_const.prodMk contDiff_id)
      have hf_cd : ContDiff ℝ 1 f := hb1.comp hline
      have hderiv : ∀ t, deriv f t = partialDeriv (Fin.last N) b (splitVec x' t) := fun t ↦
        (hasDerivAt_comp_splitVec x' t (hb1.differentiable one_ne_zero _)).deriv
      have hvan : ∀ t : ℝ, (3 : ℝ) ≤ |t| → f t = 0 ∧ deriv f t = 0 := fun t ht ↦ by
        have hnot : splitVec x' t ∉ tsupport b := fun hm ↦ by
          have h2 : ‖splitVec x' t‖ ≤ 2 := mem_closedBall_zero_iff.mp (b.tsupport_eq ▸ hm)
          have ht2 : |t| ≤ ‖splitVec x' t‖ := by
            simpa using abs_verticalCoord_le_norm (splitVec x' t)
          linarith
        exact ⟨by dsimp only [f]; exact image_eq_zero_of_notMem_tsupport hnot, by
          rw [hderiv, partialDeriv_congr_nhds (Fin.last N)
            (notMem_tsupport_iff_eventuallyEq.mp hnot), partialDeriv_zero]⟩
      rw [integral_eq_intervalIntegral_of_ae_vanish (R := 3) (by norm_num) EventuallyEq.rfl
            (fun t ht ↦ by rw [← hderiv, (hvan t ht).2, zero_mul])]
      have hsimp_int : (fun t ↦ partialDeriv (Fin.last N) b (splitVec x' t) * v (splitVec x' t)) =
          fun t ↦ deriv f t * v (splitVec x' t) := funext fun t ↦ by rw [hderiv]
      rw [hsimp_int]
      have hint_d : ∀ c d : ℝ,
          IntervalIntegrable (fun t ↦ deriv f t * v (splitVec x' t)) volume c d :=
        fun c d ↦ ((hf_cd.continuous_deriv le_rfl).intervalIntegrable c d).mono_fun
          ((hf_cd.continuous_deriv le_rfl).aestronglyMeasurable.mul
            (measurable_const.ite (measurableSet_le measurable_const
              (continuous_verticalCoord.comp hline.continuous).measurable)
              measurable_const).aestronglyMeasurable)
          (ae_of_all _ fun t ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            have hv1 : |v (splitVec x' t)| = 1 := by dsimp [v]; split_ifs <;> norm_num
            rw [hv1, mul_one, Real.norm_eq_abs])
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_d (-3) 0) (hint_d 0 3)]
      have hneg : ∫ t in (-3 : ℝ)..0, deriv f t * v (splitVec x' t) = -f 0 := by
        have hcon : ∫ t in (-3 : ℝ)..0, deriv f t * v (splitVec x' t) =
            ∫ t in (-3 : ℝ)..0, -deriv f t := by
          refine intervalIntegral.integral_congr_ae ?_
          have hae0 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
          filter_upwards [hae0] with t ht hmem
          rw [Set.uIoc_of_le (by norm_num : (-3 : ℝ) ≤ 0)] at hmem
          have hlt : t < 0 := lt_of_le_of_ne hmem.2 ht
          simp [v, hlt.not_ge]
        rw [hcon, intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
          (fun t _ ↦ hf_cd.differentiable one_ne_zero t)
          ((hf_cd.continuous_deriv le_rfl).intervalIntegrable _ _),
          (hvan (-3) (by norm_num)).1, sub_zero]
      have hpos : ∫ t in (0 : ℝ)..3, deriv f t * v (splitVec x' t) = -f 0 := by
        have hcon : ∫ t in (0 : ℝ)..3, deriv f t * v (splitVec x' t) =
            ∫ t in (0 : ℝ)..3, deriv f t := by
          refine intervalIntegral.integral_congr fun t hmem ↦ ?_
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hmem
          simp [v, hmem.1]
        rw [hcon, intervalIntegral.integral_deriv_eq_sub
          (fun t _ ↦ hf_cd.differentiable one_ne_zero t)
          ((hf_cd.continuous_deriv le_rfl).intervalIntegrable _ _),
          (hvan 3 (by norm_num)).1, zero_sub]
      rw [hneg, hpos]; dsimp [f]; rw [← thinEmbed_def]; ring
    simp_rw [hslice, integral_const_mul]
  have hpos_int : 0 < ∫ x' : EuclideanSpace ℝ (Fin N), b (thinEmbed x') := by
    have hsupp' : HasCompactSupport (fun x' : EuclideanSpace ℝ (Fin N) ↦ b (thinEmbed x')) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x' hx' ↦ by
        rw [mem_closedBall_zero_iff, ← norm_thinEmbed]
        exact mem_closedBall_zero_iff.mp (b.tsupport_eq ▸
          subset_tsupport (b : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) hx')
    have hint' : Integrable (fun x' : EuclideanSpace ℝ (Fin N) ↦ b (thinEmbed x'))
        (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
      (b.continuous.comp continuous_thinEmbed).integrable_of_hasCompactSupport hsupp'
    have hnn' : ∀ x' : EuclideanSpace ℝ (Fin N), 0 ≤ b (thinEmbed x') := fun _ ↦ b.nonneg
    by_contra hle; push Not at hle
    have hzero : (fun x' : EuclideanSpace ℝ (Fin N) ↦ b (thinEmbed x')) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn' hint').mp
        (le_antisymm hle (integral_nonneg hnn'))
    have hpos_ball : 0 < (volume : Measure (EuclideanSpace ℝ (Fin N)))
        (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin N))) 0 zero_lt_one
    have h1 : ∀ᵐ x' ∂volume, x' ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1 → b (thinEmbed x') = 0 :=
      hzero.mono fun x' hx _ ↦ hx
    have hmem : ∃ x' ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, b (thinEmbed x') = 0 := by
      by_contra hno; push Not at hno
      exact hpos_ball.ne' (measure_mono_null (fun x' hx ↦ hno x' hx) hzero)
    obtain ⟨x', hx', hx0⟩ := hmem
    have hbx1 : b (thinEmbed x') = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_thinEmbed]; exact (mem_ball_zero_iff.mp hx').le)
    linarith
  linarith

/-- The jump function `sign(x_{N+1})` is NOT weakly `L_a`-harmonic on `ℝ^{N+1}` for any `a : ℝ`.
-/
theorem not_isWeakLaHarmonic_verticalSign (a : ℝ) :
    ¬ IsWeakLaHarmonic a Set.univ
      (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ if 0 ≤ verticalCoord x then (1 : ℝ) else -1) :=
  fun h ↦ not_memWeightedH1LocLa_verticalSign a h.1

end Witnesses

end PaperLib.Analysis.PDE.CaffarelliSilvestre
