module

public import PaperLib.Analysis.FractionalSobolev.Embedding
public import PaperLib.Analysis.FractionalSobolev.Gagliardo
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.Sobolev.CompactBesselPotential.Embedding
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# RKHS Structure, Restriction Spaces, and Smooth/Hölder Inclusions for Fractional Sobolev Spaces

Develops the reproducing kernel Hilbert space (RKHS) structure of supercritical real fractional
Sobolev spaces `PaperLib.RealFracSobolev E s` (`dim E / 2 < s`), their restriction spaces
`PaperLib.RealFracSobolevOn E s T`, smooth-cutoff and Hölder-to-Sobolev inclusions, and
nontriviality/sharpness witnesses.

## Main declarations

* Supercritical `C₀` embedding & RKHS structure: `TauCeti.RealFracSobolev.toZeroAtInftyCLM`,
  `TauCeti.RealFracSobolev.toLp_ae_eq_toZeroAtInftyCLM`,
  `TauCeti.RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport`,
  `PaperLib.RealFracSobolevRKHS`, `PaperLib.RealFracSobolevRKHS.ofRealFracSobolevₗᵢ`,
  `PaperLib.RealFracSobolevRKHS.instRKHS`.
* Restriction spaces & canonical operators: `PaperLib.RealFracSobolevOn`,
  `PaperLib.RealFracSobolevOn.mkCLM`, `PaperLib.RealFracSobolevOn.continuous`,
  `PaperLib.RealFracSobolevOn.exists_abs_le_mul_norm`,
  `PaperLib.RealFracSobolevOn.bddAbove_range_abs`,
  `PaperLib.RealFracSobolevOn.memLp_top_extend`, `PaperLib.RealFracSobolevOn.restrictCLM`,
  `PaperLib.RealFracSobolevOn.norm_restrictCLM_le`,
  `PaperLib.RealFracSobolevOn.ball_subset_image_restrictCLM_ball`,
  `PaperLib.RealFracSobolevOn.embCLM`, `PaperLib.RealFracSobolevOn.toLpCLM`.
* Smooth, Hölder, and sharpness witnesses:
  `PaperLib.RealFracSobolevOn.exists_eq_of_contDiff`,
  `PaperLib.RealFracSobolevOn.exists_eq_of_holderWith`,
  `PaperLib.RealFracSobolevOn.exists_nonzero_const_one`,
  `PaperLib.RealFracSobolevOn.exists_holder_nonDifferentiable_mem`,
  `TauCeti.RealFracSobolev.not_exists_pointwise_bound_of_lt_half`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal FourierTransform InnerProductSpace NNReal Real
  SchwartzMap Topology ZeroAtInfty

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti

/-! ### 1. Supercritical `C₀` Embedding and RKHS Structure on `RealFracSobolev E s` -/

section SupercriticalEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace RealFracSobolev

private lemma exists_zeroAtInfty_ae_eq {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    (u : RealFracSobolev E s) : ∃ g : C₀(E, ℝ), u.toLp =ᵐ[volume] g := by
  have hs2 : (Module.finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨g, hg⟩ := u.mem_sobolev.exists_zeroAtInftyContinuousMap_ae_eq hs2
  refine ⟨⟨⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩, by
    simpa [Function.comp_def] using
      (Complex.continuous_re.tendsto 0).comp g.zero_at_infty'⟩, ?_⟩
  filter_upwards [hg, Complex.ofRealCLM.coeFn_compLp u.toLp] with x hgx hx
  simp [← hgx, hx]

private lemma eq_of_toLp_ae_eq {s : ℝ} {u : RealFracSobolev E s} {g g' : C₀(E, ℝ)}
    (hg : u.toLp =ᵐ[volume] g) (hg' : u.toLp =ᵐ[volume] g') : g = g' :=
  ZeroAtInftyContinuousMap.ext <| congrFun <|
    (Continuous.ae_eq_iff_eq (volume : Measure E) g.continuous g'.continuous).mp (hg.symm.trans hg')

private def toZeroAtInftyLinear {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) :
    RealFracSobolev E s →ₗ[ℝ] C₀(E, ℝ) where
  toFun u := (exists_zeroAtInfty_ae_eq hs u).choose
  map_add' u v := by
    refine eq_of_toLp_ae_eq (u := u + v) (exists_zeroAtInfty_ae_eq hs (u + v)).choose_spec ?_
    filter_upwards [(exists_zeroAtInfty_ae_eq hs u).choose_spec,
      (exists_zeroAtInfty_ae_eq hs v).choose_spec, Lp.coeFn_add u.toLp v.toLp] with x hu hv hadd
    rw [toLp_add, hadd, Pi.add_apply, hu, hv, _root_.add_apply]
  map_smul' c u := by
    refine eq_of_toLp_ae_eq (u := c • u) (exists_zeroAtInfty_ae_eq hs (c • u)).choose_spec ?_
    filter_upwards [(exists_zeroAtInfty_ae_eq hs u).choose_spec,
      Lp.coeFn_smul c u.toLp] with x hu hsmul
    rw [toLp_smul, hsmul, Pi.smul_apply, hu, RingHom.id_apply, _root_.smul_apply]

private lemma toLp_ae_eq_toZeroAtInftyLinear {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    (u : RealFracSobolev E s) : u.toLp =ᵐ[volume] toZeroAtInftyLinear hs u :=
  (exists_zeroAtInfty_ae_eq hs u).choose_spec

private lemma toZeroAtInftyLinear_closedGraph {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    (u : ℕ → RealFracSobolev E s) (w : RealFracSobolev E s) (g : C₀(E, ℝ))
    (hu : Tendsto u atTop (𝓝 w)) (hg : Tendsto (toZeroAtInftyLinear hs ∘ u) atTop (𝓝 g)) :
    g = toZeroAtInftyLinear hs w := by
  refine eq_of_toLp_ae_eq (u := w) ?_ (toLp_ae_eq_toZeroAtInftyLinear hs w)
  have hval : Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 w.toLp) := by
    simpa only [Function.comp_def, toLpCLM_apply] using (toLpCLM.continuous.tendsto w).comp hu
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂(volume : Measure E), ∀ i,
      (u (ns i)).toLp x = toZeroAtInftyLinear hs (u (ns i)) x :=
    ae_all_iff.mpr fun i ↦ toLp_ae_eq_toZeroAtInftyLinear hs (u (ns i))
  filter_upwards [hns, hrep] with x hx hxrep
  have heval : Tendsto (fun i ↦ toZeroAtInftyLinear hs (u (ns i)) x) atTop (𝓝 (g x)) :=
    (((continuous_apply x).comp (BoundedContinuousFunction.continuous_coe.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous)).tendsto g).comp
        (hg.comp hmono.tendsto_atTop)
  exact tendsto_nhds_unique (hx.congr hxrep) heval

/-- Continuous real-linear Sobolev embedding `RealFracSobolev E s →L[ℝ] C₀(E, ℝ)` for
`dim E / 2 < s`, mapping each element to its unique continuous representative vanishing at
infinity. -/
def toZeroAtInftyCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) :
    RealFracSobolev E s →L[ℝ] C₀(E, ℝ) :=
  ContinuousLinearMap.ofSeqClosedGraph (g := toZeroAtInftyLinear hs)
    (toZeroAtInftyLinear_closedGraph hs)

/-- The `L²` function underlying `u` agrees almost everywhere with `toZeroAtInftyCLM hs u`. -/
theorem toLp_ae_eq_toZeroAtInftyCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    (u : RealFracSobolev E s) : u.toLp =ᵐ[volume] toZeroAtInftyCLM hs u :=
  toLp_ae_eq_toZeroAtInftyLinear hs u

/-- Characterization of `toZeroAtInftyCLM hs u`: it is the unique `C₀(E, ℝ)` function agreeing
almost everywhere with `u.toLp`. -/
theorem toZeroAtInftyCLM_eq_iff {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    (u : RealFracSobolev E s) (g : C₀(E, ℝ)) :
    toZeroAtInftyCLM hs u = g ↔ u.toLp =ᵐ[volume] g :=
  ⟨fun h ↦ h ▸ toLp_ae_eq_toZeroAtInftyCLM hs u,
    fun h ↦ eq_of_toLp_ae_eq (toLp_ae_eq_toZeroAtInftyCLM hs u) h⟩

/-- The supercritical embedding `toZeroAtInftyCLM hs` is injective. -/
theorem toZeroAtInftyCLM_injective {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) :
    Function.Injective (toZeroAtInftyCLM (E := E) hs) := fun u v huv ↦
  RealFracSobolev.ext <| Lp.ext <|
    (toLp_ae_eq_toZeroAtInftyCLM hs u).trans <|
      huv ▸ (toLp_ae_eq_toZeroAtInftyCLM hs v).symm

/-- For any smooth compactly supported function `f`, the continuous representative of
`ofCompactSupport hf hc` equals `f` everywhere on `E`. -/
@[simp]
theorem toZeroAtInftyCLM_ofCompactSupport {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (x : E) :
    toZeroAtInftyCLM hs (ofCompactSupport (s := s) hf hc) x = f x := by
  have hae : (toZeroAtInftyCLM hs (ofCompactSupport (s := s) hf hc) : E → ℝ) =ᵐ[volume] f :=
    (toLp_ae_eq_toZeroAtInftyCLM hs _).symm.trans (ofCompactSupport_toLp_ae hf hc)
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure E)
    (toZeroAtInftyCLM hs _).continuous hf.continuous).mp hae) x

/-- Compatibility of `toZeroAtInftyCLM` with order monotonicity `RealFracSobolev.mono`. -/
@[simp]
theorem toZeroAtInftyCLM_mono {r s : ℝ} (hr : (Module.finrank ℝ E : ℝ) / 2 < r)
    (hrs : r ≤ s) (u : RealFracSobolev E s) :
    toZeroAtInftyCLM hr (mono hrs u) = toZeroAtInftyCLM (hr.trans_le hrs) u := by
  rw [toZeroAtInftyCLM_eq_iff, mono_toLp]
  exact toLp_ae_eq_toZeroAtInftyCLM (hr.trans_le hrs) u

end RealFracSobolev

/-! ### 2. Canonical RKHS Wrapper `RealFracSobolevRKHS` and Restriction Space `RealFracSobolevOn` -/

variable (E) in
/-- Reproducing-kernel realization of `RealFracSobolev E s`, carrying the continuous-representative
`RKHS` coercion to `E → ℝ` (for `dim E / 2 < s`) without colliding with the a.e. `L²` coercion
on `RealFracSobolev E s`. -/
@[ext]
structure RealFracSobolevRKHS (s : ℝ) where
  /-- The underlying `RealFracSobolev E s` element. -/
  toSobolev : RealFracSobolev E s

namespace RealFracSobolevRKHS

section HilbertInstances

variable {s : ℝ}

instance : Zero (RealFracSobolevRKHS E s) := ⟨⟨0⟩⟩

instance : Add (RealFracSobolevRKHS E s) := ⟨fun u v ↦ ⟨u.toSobolev + v.toSobolev⟩⟩

instance : Neg (RealFracSobolevRKHS E s) := ⟨fun u ↦ ⟨-u.toSobolev⟩⟩

instance : Sub (RealFracSobolevRKHS E s) := ⟨fun u v ↦ ⟨u.toSobolev - v.toSobolev⟩⟩

instance : SMul ℕ (RealFracSobolevRKHS E s) := ⟨fun n u ↦ ⟨n • u.toSobolev⟩⟩

instance : SMul ℤ (RealFracSobolevRKHS E s) := ⟨fun n u ↦ ⟨n • u.toSobolev⟩⟩

instance : SMul ℝ (RealFracSobolevRKHS E s) := ⟨fun c u ↦ ⟨c • u.toSobolev⟩⟩

@[simp] theorem toSobolev_zero : (0 : RealFracSobolevRKHS E s).toSobolev = 0 := by rfl

@[simp] theorem toSobolev_add (u v : RealFracSobolevRKHS E s) :
    (u + v).toSobolev = u.toSobolev + v.toSobolev := by rfl

@[simp] theorem toSobolev_neg (u : RealFracSobolevRKHS E s) :
    (-u).toSobolev = -u.toSobolev := by rfl

@[simp] theorem toSobolev_sub (u v : RealFracSobolevRKHS E s) :
    (u - v).toSobolev = u.toSobolev - v.toSobolev := by rfl

@[simp] theorem toSobolev_smul (c : ℝ) (u : RealFracSobolevRKHS E s) :
    (c • u).toSobolev = c • u.toSobolev := by rfl

theorem toSobolev_injective : Function.Injective (toSobolev (E := E) (s := s)) :=
  fun _ _ h ↦ RealFracSobolevRKHS.ext h

instance instAddCommGroup : AddCommGroup (RealFracSobolevRKHS E s) :=
  fast_instance% toSobolev_injective.addCommGroup _ toSobolev_zero toSobolev_add toSobolev_neg
    toSobolev_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (RealFracSobolevRKHS E s) :=
  fast_instance% toSobolev_injective.module ℝ
    { toFun := toSobolev, map_zero' := toSobolev_zero, map_add' := toSobolev_add } toSobolev_smul

/-- Inner product core transferred isometrically from `RealFracSobolev E s`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (RealFracSobolevRKHS E s) where
  inner u v := ⟪u.toSobolev, v.toSobolev⟫_ℝ
  conj_inner_symm u v := by simp [real_inner_comm]
  re_inner_nonneg u := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite u hu := toSobolev_injective (inner_self_eq_zero.mp hu)
  add_left u v w := inner_add_left u.toSobolev v.toSobolev w.toSobolev
  smul_left u v r := inner_smul_left u.toSobolev v.toSobolev r

instance instNormedAddCommGroup : NormedAddCommGroup (RealFracSobolevRKHS E s) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace : InnerProductSpace ℝ (RealFracSobolevRKHS E s) :=
  InnerProductSpace.ofCore innerCore.toCore

@[simp] theorem norm_toSobolev (u : RealFracSobolevRKHS E s) : ‖u.toSobolev‖ = ‖u‖ := by
  have h : ‖u.toSobolev‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rfl
  nlinarith [norm_nonneg u.toSobolev, norm_nonneg u]

variable (E s) in
/-- Canonical linear isometry equivalence
`RealFracSobolev E s ≃ₗᵢ[ℝ] RealFracSobolevRKHS E s`. -/
def ofRealFracSobolevₗᵢ : RealFracSobolev E s ≃ₗᵢ[ℝ] RealFracSobolevRKHS E s where
  toFun u := ⟨u⟩
  invFun u := u.toSobolev
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := (norm_toSobolev ⟨u⟩).symm

@[simp] theorem toSobolev_ofRealFracSobolevₗᵢ (u : RealFracSobolev E s) :
    (ofRealFracSobolevₗᵢ E s u).toSobolev = u := by rfl

@[simp] theorem ofRealFracSobolevₗᵢ_toSobolev (u : RealFracSobolevRKHS E s) :
    ofRealFracSobolevₗᵢ E s u.toSobolev = u := by rfl

instance instCompleteSpace : CompleteSpace (RealFracSobolevRKHS E s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcov : CauchySeq (fun n ↦ (u n).toSobolev) :=
    (ofRealFracSobolevₗᵢ E s).symm.isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcov
  refine ⟨⟨v⟩, ?_⟩
  have hfn : (fun n ↦ (ofRealFracSobolevₗᵢ E s) (u n).toSobolev) = u := by
    ext1 n; exact ofRealFracSobolevₗᵢ_toSobolev (u n)
  rw [← hfn]
  exact ((ofRealFracSobolevₗᵢ E s).continuous.tendsto v).comp hv

instance instNontrivial : Nontrivial (RealFracSobolevRKHS E s) :=
  (ofRealFracSobolevₗᵢ E s).injective.nontrivial

/-- Canonical `RKHS` structure on `RealFracSobolevRKHS E s` for `dim E / 2 < s`, via continuous
point evaluation `toZeroAtInftyCLM`. -/
instance instRKHS [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] :
    RKHS ℝ (RealFracSobolevRKHS E s) E ℝ where
  coeCLM :=
    (ContinuousLinearMap.pi fun x : E ↦
      LinearMap.mkContinuous
        { toFun := fun g : C₀(E, ℝ) ↦ g x
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 (fun g ↦ by simpa using BoundedContinuousFunction.norm_coe_le_norm g.toBCF x)).comp
      ((RealFracSobolev.toZeroAtInftyCLM Fact.out).comp
        (ofRealFracSobolevₗᵢ E s).symm.toLinearIsometry.toContinuousLinearMap)
  coeCLM_injective := fun u v huv ↦ by
    apply toSobolev_injective
    apply RealFracSobolev.toZeroAtInftyCLM_injective
      (Fact.out (p := (Module.finrank ℝ E : ℝ) / 2 < s))
    ext x
    exact congrFun huv x

/-- Pointwise evaluation of `u : RealFracSobolevRKHS E s` equals its continuous `C₀`
representative. -/
@[simp, grind =]
theorem coe_apply [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (u : RealFracSobolevRKHS E s) (x : E) :
    u x = RealFracSobolev.toZeroAtInftyCLM Fact.out u.toSobolev x := by rfl

/-- Every element of `RealFracSobolevRKHS E s` is continuous on `E`. -/
theorem continuous [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (u : RealFracSobolevRKHS E s) : Continuous (u : E → ℝ) := by
  have heq : (u : E → ℝ) = RealFracSobolev.toZeroAtInftyCLM Fact.out u.toSobolev := by
    ext x; rfl
  rw [heq]
  exact (RealFracSobolev.toZeroAtInftyCLM Fact.out u.toSobolev).continuous

/-- Pointwise uniform bound `|u x| ≤ ‖toZeroAtInftyCLM‖ * ‖u‖` for all `x : E`. -/
theorem abs_le_opNorm_mul_norm [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (u : RealFracSobolevRKHS E s) (x : E) :
    |u x| ≤ ‖RealFracSobolev.toZeroAtInftyCLM (E := E) (s := s) Fact.out‖ * ‖u‖ := by
  rw [coe_apply, ← Real.norm_eq_abs, ← norm_toSobolev u]
  exact (BoundedContinuousFunction.norm_coe_le_norm
    (RealFracSobolev.toZeroAtInftyCLM Fact.out u.toSobolev).toBCF x).trans
    ((RealFracSobolev.toZeroAtInftyCLM Fact.out).le_opNorm u.toSobolev)

end HilbertInstances

end RealFracSobolevRKHS

variable (E) in
/-- Restriction reproducing kernel Hilbert space `H^s(T)` on a subset `T : Set E` for
`dim E / 2 < s`, defined as `RKHS.RestrictSpace (RealFracSobolevRKHS E s) T`. -/
abbrev RealFracSobolevOn (s : ℝ) [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] (T : Set E) :=
  RKHS.RestrictSpace (RealFracSobolevRKHS E s) T

namespace RealFracSobolevOn

section BasicAPI

variable {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]

/-- Canonical quotient map `RealFracSobolevRKHS E s →L[ℝ] RealFracSobolevOn E s T`. -/
def mkCLM (T : Set E) : RealFracSobolevRKHS E s →L[ℝ] RealFracSobolevOn E s T :=
  (RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T → E)).mkQL

/-- Unfolding equation for `RealFracSobolevOn.mkCLM`. -/
theorem mkCLM_def (T : Set E) :
    mkCLM (E := E) (s := s) T =
      (RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T → E)).mkQL := by rfl

@[simp, grind =]
theorem mkCLM_apply (T : Set E) (u : RealFracSobolevRKHS E s) (x : T) :
    mkCLM T u x = u x.1 :=
  RKHS.pullbackSpace_mk_apply (Subtype.val : T → E) u x

/-- Minimum-norm extension operator `RealFracSobolevOn E s T →L[ℝ] RealFracSobolevRKHS E s`,
realizing the isometric identification with `(pullbackKer)ᗮ`. -/
def minNormExtCLM (T : Set E) : RealFracSobolevOn E s T →L[ℝ] RealFracSobolevRKHS E s :=
  (RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T → E))ᗮ.subtypeL.comp
    (RKHS.pullbackKer (RealFracSobolevRKHS E s)
      (Subtype.val : T → E)).quotientEquivOrthogonal.toLinearIsometry.toContinuousLinearMap

/-- `minNormExtCLM T` is a linear isometry: `‖minNormExtCLM T u‖ = ‖u‖`. -/
@[simp]
theorem norm_minNormExtCLM (T : Set E) (u : RealFracSobolevOn E s T) :
    ‖minNormExtCLM T u‖ = ‖u‖ := by
  change ‖((RKHS.pullbackKer (RealFracSobolevRKHS E s)
    (Subtype.val : T → E)).quotientEquivOrthogonal u : RealFracSobolevRKHS E s)‖ = ‖u‖
  exact (RKHS.pullbackKer (RealFracSobolevRKHS E s)
    (Subtype.val : T → E)).quotientEquivOrthogonal.norm_map u

/-- `minNormExtCLM T u` evaluates to `u x` at every point `x : T`. -/
@[grind =]
theorem minNormExtCLM_apply (T : Set E) (u : RealFracSobolevOn E s T) (x : T) :
    minNormExtCLM T u x.1 = u x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  let K := RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T → E)
  let p := Kᗮ.starProjection f
  have hp_mem : p ∈ Kᗮ := Kᗮ.starProjection_apply_mem f
  have hmk : (Submodule.Quotient.mk f : RealFracSobolevOn E s T) = Submodule.Quotient.mk p := by
    rw [Submodule.Quotient.eq]
    have hmem := Kᗮ.sub_starProjection_mem_orthogonal f
    rwa [Submodule.orthogonal_orthogonal] at hmem
  have hq : K.quotientEquivOrthogonal (Submodule.Quotient.mk f) = ⟨p, hp_mem⟩ := by
    rw [hmk, K.quotientEquivOrthogonal_mk p hp_mem]
  change (K.quotientEquivOrthogonal (Submodule.Quotient.mk f) : RealFracSobolevRKHS E s) x.1 = _
  rw [hq, RKHS.pullbackSpace_mk_apply]
  exact RKHS.starProjection_pullbackKer_orthogonal_comp_eq (Subtype.val : T → E) f x

/-- `mkCLM T` is a left inverse to `minNormExtCLM T`. -/
@[simp]
theorem mkCLM_minNormExtCLM (T : Set E) (u : RealFracSobolevOn E s T) :
    mkCLM T (minNormExtCLM T u) = u := by
  ext x
  rw [mkCLM_apply, minNormExtCLM_apply]

/-- Every element of `RealFracSobolevOn E s T` is continuous on `T`. -/
theorem continuous {T : Set E} (u : RealFracSobolevOn E s T) : Continuous (u : T → ℝ) := by
  have heq : (u : T → ℝ) = (minNormExtCLM T u : E → ℝ) ∘ Subtype.val := by
    ext x; exact (minNormExtCLM_apply T u x).symm
  rw [heq]
  exact (RealFracSobolevRKHS.continuous _).comp continuous_subtype_val

/-- Uniform pointwise bound on `RealFracSobolevOn E s T`: there exists `C ≥ 0` (independent of
`T` and `u`) such that `|u x| ≤ C * ‖u‖` for all `u` and `x : T`. -/
theorem exists_abs_le_mul_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Set E) (u : RealFracSobolevOn E s T) (x : T),
      |u x| ≤ C * ‖u‖ := by
  refine ⟨‖RealFracSobolev.toZeroAtInftyCLM (E := E) (s := s) Fact.out‖,
    norm_nonneg (RealFracSobolev.toZeroAtInftyCLM (E := E) (s := s) Fact.out),
    fun T u x ↦ ?_⟩
  rw [← minNormExtCLM_apply T u x, ← norm_minNormExtCLM T u]
  exact RealFracSobolevRKHS.abs_le_opNorm_mul_norm (minNormExtCLM T u) x.1

/-- Every element of `RealFracSobolevOn E s T` has bounded absolute value on `T`. -/
theorem bddAbove_range_abs {T : Set E} (u : RealFracSobolevOn E s T) :
    BddAbove (Set.range fun x : T ↦ |u x|) := by
  obtain ⟨C, -, hC⟩ := exists_abs_le_mul_norm (E := E) (s := s)
  exact ⟨C * ‖u‖, by rintro _ ⟨x, rfl⟩; exact hC T u x⟩

/-- Extending `u : RealFracSobolevOn E s T` by `0` outside a measurable set `T` defines an
`L^∞(T)` function with respect to `volume.restrict T`. -/
theorem memLp_top_extend {T : Set E} (hTm : MeasurableSet T) (u : RealFracSobolevOn E s T) :
    MemLp (Function.extend (Subtype.val : T → E) (u : T → ℝ) 0) ∞ (volume.restrict T) := by
  have hae : Function.extend (Subtype.val : T → E) (u : T → ℝ) 0 =ᵐ[volume.restrict T]
      (minNormExtCLM T u : E → ℝ) := by
    filter_upwards [ae_restrict_mem hTm] with x hx
    rw [show x = (⟨x, hx⟩ : T).1 from rfl, Subtype.val_injective.extend_apply,
      minNormExtCLM_apply T u ⟨x, hx⟩]
  refine (memLp_top_of_bound
    (RealFracSobolevRKHS.continuous (minNormExtCLM T u)).aestronglyMeasurable
    (‖RealFracSobolev.toZeroAtInftyCLM (E := E) (s := s) Fact.out‖ * ‖u‖)
    (.of_forall fun x ↦ ?_)).ae_eq hae.symm
  rw [Real.norm_eq_abs, ← norm_minNormExtCLM T u]
  exact RealFracSobolevRKHS.abs_le_opNorm_mul_norm (minNormExtCLM T u) x

/-- Canonical restriction operator `RealFracSobolevOn E s T₂ →L[ℝ] RealFracSobolevOn E s T₁`
for `T₁ ⊆ T₂`. -/
def restrictCLM {T₁ T₂ : Set E} (hT : T₁ ⊆ T₂) :
    RealFracSobolevOn E s T₂ →L[ℝ] RealFracSobolevOn E s T₁ :=
  (RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T₂ → E)).liftQL (mkCLM T₁)
    fun f hf ↦ by
      rw [LinearMap.mem_ker]
      change (Submodule.Quotient.mk f : RealFracSobolevOn E s T₁) = 0
      rw [Submodule.Quotient.mk_eq_zero, RKHS.mem_pullbackKer_iff]
      intro x
      exact RKHS.mem_pullbackKer_iff.mp hf ⟨x.1, hT x.2⟩

/-- Pointwise action of `restrictCLM hT`. -/
@[simp, grind =]
theorem restrictCLM_apply {T₁ T₂ : Set E} (hT : T₁ ⊆ T₂) (u : RealFracSobolevOn E s T₂)
    (x : T₁) : restrictCLM hT u x = u ⟨x.1, hT x.2⟩ := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  change mkCLM T₁ f x = _
  rw [mkCLM_apply, RKHS.pullbackSpace_mk_apply]

/-- Restriction to a subset is a contraction: `‖restrictCLM hT‖ ≤ 1`. -/
theorem norm_restrictCLM_le {T₁ T₂ : Set E} (hT : T₁ ⊆ T₂) :
    ‖restrictCLM (E := E) (s := s) hT‖ ≤ 1 :=
  (Submodule.norm_liftQL_le _ _ _).trans (Submodule.norm_mkQL_le _)

/-- Metric surjection of restriction on open unit balls: every `u₁` in the open unit ball of
`RealFracSobolevOn E s T₁` lifts to `u₂` in the open unit ball of `RealFracSobolevOn E s T₂`
via minimum-norm extension. -/
theorem ball_subset_image_restrictCLM_ball {T₁ T₂ : Set E} (hT : T₁ ⊆ T₂) :
    Metric.ball (0 : RealFracSobolevOn E s T₁) 1 ⊆
      restrictCLM hT '' Metric.ball (0 : RealFracSobolevOn E s T₂) 1 := by
  intro u₁ hu₁
  rw [mem_ball_zero_iff] at hu₁
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
  let g : RealFracSobolevRKHS E s :=
    (RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T₁ → E))ᗮ.starProjection f
  refine ⟨mkCLM T₂ g, ?_, ?_⟩
  · rw [mem_ball_zero_iff]
    have h1 : ‖mkCLM T₂ g‖ ≤ ‖g‖ := by
      rw [mkCLM_def]
      exact ((RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T₂ → E)).mkQL.le_opNorm
        g).trans (mul_le_of_le_one_left (norm_nonneg g) (Submodule.norm_mkQL_le _))
    have h2 : ‖g‖ = ‖(Submodule.Quotient.mk f : RealFracSobolevOn E s T₁)‖ :=
      (RKHS.norm_mk_pullbackSpace_eq_norm_starProjection (Subtype.val : T₁ → E) f).symm
    exact (h1.trans_eq h2).trans_lt hu₁
  · ext x
    rw [restrictCLM_apply, mkCLM_apply, RKHS.pullbackSpace_mk_apply]
    exact RKHS.starProjection_pullbackKer_orthogonal_comp_eq (Subtype.val : T₁ → E) f x

/-- Restriction of `Lp ℝ 2 volume` to `Lp ℝ 2 (volume.restrict T)` as a contractive CLM. -/
private def lpRestrictCLM (T : Set E) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume.restrict T) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).restrict T).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (f + g)).restrict T).coeFn_toLp,
          ((Lp.memLp f).restrict T).coeFn_toLp, ((Lp.memLp g).restrict T).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).restrict T).toLp f) (((Lp.memLp g).restrict T).toLp g),
          ae_restrict_of_ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • f)).restrict T).coeFn_toLp,
          ((Lp.memLp f).restrict T).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).restrict T).toLp f),
          ae_restrict_of_ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply] }
    1 (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      rw [eLpNorm_congr_ae ((Lp.memLp f).restrict T).coeFn_toLp]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self)

private lemma lpRestrictCLM_apply (T : Set E) (f : Lp ℝ 2 (volume : Measure E)) :
    lpRestrictCLM T f = ((Lp.memLp f).restrict T).toLp f := by rfl

private lemma norm_lpRestrictCLM_apply_le (T : Set E) (f : Lp ℝ 2 (volume : Measure E)) :
    ‖lpRestrictCLM T f‖ ≤ ‖f‖ := by
  rw [lpRestrictCLM_apply, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  rw [eLpNorm_congr_ae ((Lp.memLp f).restrict T).coeFn_toLp]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

private lemma lpRestrictCLM_ae (T : Set E) (f : Lp ℝ 2 (volume : Measure E)) :
    (lpRestrictCLM T f : E → ℝ) =ᵐ[volume.restrict T] f :=
  ((Lp.memLp f).restrict T).coeFn_toLp

private def toLpLift (T : Set E) :
    RealFracSobolevRKHS E s →L[ℝ] Lp ℝ 2 (volume.restrict T) :=
  (lpRestrictCLM T).comp
    (RealFracSobolev.toLpCLM.comp
      (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s).symm.toLinearIsometry.toContinuousLinearMap)

omit [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] in
private lemma toLpLift_apply (T : Set E) (f : RealFracSobolevRKHS E s) :
    toLpLift T f = lpRestrictCLM T f.toSobolev.toLp := by
  simp only [toLpLift, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, RealFracSobolev.toLpCLM_apply]
  rfl

/-- Continuous real-linear `L²(T)` embedding
`RealFracSobolevOn E s T →L[ℝ] Lp ℝ 2 (volume.restrict T)` for a measurable set `T`. -/
def toLpCLM {T : Set E} (hTm : MeasurableSet T) :
    RealFracSobolevOn E s T →L[ℝ] Lp ℝ 2 (volume.restrict T) :=
  (RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T → E)).liftQL (toLpLift T)
    fun f hf ↦ by
      rw [LinearMap.mem_ker]
      refine Lp.ext ?_
      change (toLpLift T f : E → ℝ) =ᵐ[volume.restrict T] (0 : Lp ℝ 2 (volume.restrict T))
      rw [toLpLift_apply]
      have hae_rep : f.toSobolev.toLp =ᵐ[volume] (f : E → ℝ) :=
        RealFracSobolev.toLp_ae_eq_toZeroAtInftyCLM Fact.out f.toSobolev
      have hres : (lpRestrictCLM T f.toSobolev.toLp : E → ℝ) =ᵐ[volume.restrict T]
          f.toSobolev.toLp :=
        lpRestrictCLM_ae T f.toSobolev.toLp
      filter_upwards [hres, ae_restrict_of_ae hae_rep,
        ae_restrict_mem hTm, Lp.coeFn_zero ℝ 2 (volume.restrict T)] with x hx1 hx2 hxT hx0
      have hfx : f x = 0 := RKHS.mem_pullbackKer_iff.mp hf ⟨x, hxT⟩
      rw [hx1, hx2, hfx, hx0, Pi.zero_apply]

/-- Almost-everywhere evaluation of `toLpCLM hTm (mkCLM T f)`. -/
theorem toLpCLM_mk_ae {T : Set E} (hTm : MeasurableSet T) (f : RealFracSobolevRKHS E s) :
    (toLpCLM hTm (mkCLM T f) : E → ℝ) =ᵐ[volume.restrict T] f.toSobolev.toLp := by
  have heq : toLpCLM hTm (mkCLM T f) = toLpLift T f := rfl
  rw [heq, toLpLift_apply]
  exact lpRestrictCLM_ae T f.toSobolev.toLp

/-- `toLpCLM hTm` is a contraction: `‖toLpCLM hTm‖ ≤ 1`. -/
theorem norm_toLpCLM_le {T : Set E} (hTm : MeasurableSet T) :
    ‖toLpCLM (E := E) (s := s) hTm‖ ≤ 1 := by
  refine (Submodule.norm_liftQL_le _ _ _).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, toLpLift_apply, ← RealFracSobolevRKHS.norm_toSobolev f]
  exact (norm_lpRestrictCLM_apply_le T f.toSobolev.toLp).trans
    (RealFracSobolev.norm_toLp_le f.toSobolev)

end BasicAPI

section OrderEmbedding

variable {r s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)]
  [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]

private def embLift (T : Set E) (hrs : r ≤ s) :
    RealFracSobolevRKHS E s →L[ℝ] RealFracSobolevOn E r T :=
  have hr0 : 0 ≤ r := by
    have hr : (Module.finrank ℝ E : ℝ) / 2 < r := Fact.out
    have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  (mkCLM T).comp
    ((RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E r).toLinearIsometry.toContinuousLinearMap.comp
      ((RealFracSobolev.monoCLM hr0 hrs).comp
        (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s).symm.toLinearIsometry.toContinuousLinearMap))

omit [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)] in
private lemma embLift_eq (T : Set E) (hrs : r ≤ s) (f : RealFracSobolevRKHS E s) :
    embLift T hrs f =
      mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E r
        (RealFracSobolev.mono hrs f.toSobolev)) := by
  simp only [embLift, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, RealFracSobolev.monoCLM_apply]
  rfl

/-- Canonical order-monotonicity embedding `RealFracSobolevOn E s T →L[ℝ] RealFracSobolevOn E r T`
for `dim E / 2 < r ≤ s`. -/
def embCLM (T : Set E) (hrs : r ≤ s) :
    RealFracSobolevOn E s T →L[ℝ] RealFracSobolevOn E r T :=
  (RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T → E)).liftQL (embLift T hrs)
    fun f hf ↦ by
      rw [LinearMap.mem_ker]
      change embLift T hrs f = 0
      rw [embLift_eq]
      ext x
      rw [mkCLM_apply, RKHS.coe_zero, Pi.zero_apply]
      change RealFracSobolev.toZeroAtInftyCLM Fact.out (RealFracSobolev.mono hrs f.toSobolev) x.1 =
        0
      rw [RealFracSobolev.toZeroAtInftyCLM_mono Fact.out hrs f.toSobolev]
      exact RKHS.mem_pullbackKer_iff.mp hf x

/-- `embCLM T hrs` preserves pointwise values on `T`. -/
@[simp, grind =]
theorem embCLM_apply (T : Set E) (hrs : r ≤ s) (u : RealFracSobolevOn E s T) (x : T) :
    embCLM T hrs u x = u x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have h1 : embCLM T hrs (Submodule.Quotient.mk f) = embLift T hrs f := rfl
  rw [h1, embLift_eq, mkCLM_apply]
  change RealFracSobolev.toZeroAtInftyCLM Fact.out (RealFracSobolev.mono hrs f.toSobolev) x.1 = _
  rw [RealFracSobolev.toZeroAtInftyCLM_mono Fact.out hrs f.toSobolev,
    RKHS.pullbackSpace_mk_apply]
  rfl

/-- Naturality of `embCLM` with respect to restriction `restrictCLM`. -/
theorem restrictCLM_comp_embCLM {T₁ T₂ : Set E} (hT : T₁ ⊆ T₂) (hrs : r ≤ s) :
    restrictCLM hT ∘L embCLM T₂ hrs = embCLM T₁ hrs ∘L restrictCLM hT := by
  ext u x
  simp

/-- Factorization of `toLpCLM` through `embCLM`: `toLpCLM hTm ∘L embCLM T hrs = toLpCLM hTm`. -/
theorem toLpCLM_comp_embCLM {T : Set E} (hTm : MeasurableSet T) (hrs : r ≤ s) :
    toLpCLM (E := E) (s := r) hTm ∘L embCLM T hrs = toLpCLM (E := E) (s := s) hTm := by
  ext1 u
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  refine Lp.ext ?_
  have h1 : embCLM T hrs (Submodule.Quotient.mk f) =
      mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E r
        (RealFracSobolev.mono hrs f.toSobolev)) :=
    embLift_eq T hrs f
  rw [ContinuousLinearMap.comp_apply, h1]
  filter_upwards [toLpCLM_mk_ae hTm
      (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E r (RealFracSobolev.mono hrs f.toSobolev)),
    toLpCLM_mk_ae hTm f] with x hx1 hx2
  change (toLpCLM hTm (mkCLM T _) : E → ℝ) x = (toLpCLM hTm (mkCLM T f) : E → ℝ) x
  rw [hx1, hx2]
  simp

end OrderEmbedding

end RealFracSobolevOn

/-! ### 3. Smooth-Cutoff and Hölder-to-Sobolev Inclusions -/

section SmoothAndHolder

namespace RealFracSobolevOn

/-- Every globally smooth function `f : E → ℝ` restricts on any bounded set `T : Set E` to an
element of `RealFracSobolevOn E s T` (`dim E / 2 < s`). -/
theorem exists_eq_of_contDiff {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    {T : Set E} (hTb : Bornology.IsBounded T) {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ u : RealFracSobolevOn E s T, ∀ x : T, u x = f x.1 := by
  obtain ⟨R, hR⟩ := hTb.subset_closedBall (0 : E)
  let R' : ℝ := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let φ : ContDiffBump (0 : E) := ⟨R', R' + 1, hR'pos, by linarith⟩
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ φ x * f x) := φ.contDiff.mul hf
  have hg_cs : HasCompactSupport (fun x : E ↦ φ x * f x) := φ.hasCompactSupport.mul_right
  let u_sob : RealFracSobolev E s := RealFracSobolev.ofCompactSupport hg_cd hg_cs
  refine ⟨mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s u_sob), fun x ↦ ?_⟩
  rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply, RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
    RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
  have hx : x.1 ∈ Metric.closedBall (0 : E) φ.rIn :=
    (Metric.closedBall_subset_closedBall (le_max_left R 1)) (hR x.2)
  rw [φ.one_of_mem_closedBall hx, one_mul]

/-- Every `β`-Hölder function `f : ℝ → ℝ` (`0 < β ≤ 1`) restricts on any bounded set `T : Set ℝ`
to an element of `RealFracSobolevOn ℝ s T` for every `1 / 2 < s < β`. -/
theorem exists_eq_of_holderWith {s β : ℝ} {C : ℝ≥0}
    [Fact ((Module.finrank ℝ ℝ : ℝ) / 2 < s)]
    (hβ1 : β ≤ 1) (hsβ : s < β) {T : Set ℝ} (hTb : Bornology.IsBounded T)
    {f : ℝ → ℝ} (hf : HolderWith C (⟨β, by
      have hs : (1 : ℝ) / 2 < s := by
        simpa [Module.finrank_self] using (Fact.out : (Module.finrank ℝ ℝ : ℝ) / 2 < s)
      linarith⟩ : ℝ≥0) f) :
    ∃ u : RealFracSobolevOn ℝ s T, ∀ x : T, u x = f x.1 := by
  have hs_half : (1 : ℝ) / 2 < s := by
    simpa [Module.finrank_self] using (Fact.out : (Module.finrank ℝ ℝ : ℝ) / 2 < s)
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := lt_of_lt_of_le hsβ hβ1
  have hβ0 : 0 < β := by linarith
  obtain ⟨R, hR⟩ := hTb.subset_closedBall (0 : ℝ)
  let R' : ℝ := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let φ : ContDiffBump (0 : ℝ) := ⟨R', R' + 1, hR'pos, by linarith⟩
  let g : ℝ → ℝ := fun x ↦ φ x * f x
  have hg_cont : Continuous g := φ.continuous.mul (hf.continuous hβ0)
  have hg_cs : HasCompactSupport g := φ.hasCompactSupport.mul_right
  have hg_memLp : MemLp g 2 (volume : Measure ℝ) :=
    hg_cont.memLp_of_hasCompactSupport hg_cs
  let gLp : Lp ℝ 2 (volume : Measure ℝ) := hg_memLp.toLp g
  have hφ_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y| := by
    have hcd : ContDiff ℝ (1 : WithTop ℕ∞) (φ : ℝ → ℝ) :=
      φ.contDiff.of_le (by exact_mod_cast le_top)
    obtain ⟨L, hL⟩ := (hcd.continuous_deriv le_rfl).bounded_above_of_compact_support
      φ.hasCompactSupport.deriv
    refine ⟨max L 0, le_max_right _ _, fun x y ↦ ?_⟩
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := (φ : ℝ → ℝ))
      (fun z _ ↦ (hcd.differentiable one_ne_zero).differentiableAt)
      (fun z _ ↦ (hL z).trans (le_max_left L 0)) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hlip
  obtain ⟨L, hL0, hL⟩ := hφ_lip
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ) (R' + 2)).exists_bound_of_continuousOn
    (hf.continuous hβ0).continuousOn
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ x ∈ Metric.closedBall (0 : ℝ) (R' + 2), |f x| ≤ M := fun x hx ↦
    (by simpa [Real.norm_eq_abs] using hM₀ x hx : |f x| ≤ M₀).trans (le_max_left _ _)
  have hg_supp_small : ∀ x h : ℝ, |h| ≤ 1 → x ∉ Metric.closedBall (0 : ℝ) (R' + 2) →
      g (x + h) - g x = 0 := fun x h hh hx ↦ by
    have hgt : R' + 2 < |x| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    have hgt2 : φ.rOut < |x + h| := by
      change R' + 1 < |x + h|
      have := abs_sub_abs_le_abs_sub x (-h); simp only [sub_neg_eq_add, abs_neg] at this; linarith
    have hφ1 : φ x = 0 := φ.zero_of_le_dist (by simpa [Real.dist_eq] using (show φ.rOut < |x| by
      change R' + 1 < |x|; linarith).le)
    have hφ2 : φ (x + h) = 0 := φ.zero_of_le_dist (by simpa [Real.dist_eq] using hgt2.le)
    simp [g, hφ1, hφ2]
  have hg_diff_small : ∀ x h : ℝ, |h| ≤ 1 →
      |g (x + h) - g x| ≤ (L * M + (C : ℝ)) * |h| ^ β := fun x h hh ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : ℝ) (R' + 2)
    · have hf_est : |f (x + h) - f x| ≤ (C : ℝ) * |h| ^ β := by
        have h1 := hf.dist_le (x + h) x
        rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at h1
        exact h1
      have hpow : |h| ≤ |h| ^ β := by
        rcases eq_or_lt_of_le (abs_nonneg h) with h0 | hpos
        · rw [← h0, Real.zero_rpow hβ0.ne']
        · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hh hβ1
      have hφ_est : |φ (x + h) - φ x| ≤ L * |h| ^ β :=
        (show |φ (x + h) - φ x| ≤ L * |h| by simpa [add_sub_cancel_left] using hL (x + h) x).trans
          (mul_le_mul_of_nonneg_left hpow hL0)
      have hφ1 : |φ (x + h)| ≤ 1 := by rw [abs_of_nonneg φ.nonneg]; exact φ.le_one
      calc |g (x + h) - g x|
          = |φ (x + h) * (f (x + h) - f x) + (φ (x + h) - φ x) * f x| := by dsimp [g]; ring_nf
        _ ≤ |φ (x + h)| * |f (x + h) - f x| + |φ (x + h) - φ x| * |f x| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ 1 * ((C : ℝ) * |h| ^ β) + (L * |h| ^ β) * M := by gcongr; exact hM x hx
        _ = (L * M + (C : ℝ)) * |h| ^ β := by ring
    · rw [hg_supp_small x h hh hx, abs_zero]; positivity
  have hg_gag_lt_top : RealFracSobolev.gagliardoLIntegral s gLp < ⊤ := by
    rw [RealFracSobolev.gagliardoLIntegral_def]; simp only [Module.finrank_self, Nat.cast_one]
    have hinner_eq (h : ℝ) :
        (∫⁻ x : ℝ, ‖gLp (x + h) - gLp x‖ₑ ^ 2) = ∫⁻ x : ℝ, ‖g (x + h) - g x‖ₑ ^ 2 :=
      lintegral_congr_ae <| by
        filter_upwards [hg_memLp.coeFn_toLp,
          (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
            hg_memLp.coeFn_toLp] with x hx hxh
        simp only [Function.comp_apply] at hxh; rw [hxh, hx]
    simp_rw [hinner_eq]
    have hsplit := lintegral_add_compl (μ := (volume : Measure ℝ))
      (s := Metric.closedBall (0 : ℝ) 1)
      (fun h : ℝ ↦ ‖h‖ₑ ^ (-(1 + 2 * s)) * ∫⁻ x : ℝ, ‖g (x + h) - g x‖ₑ ^ 2)
      isClosed_closedBall.measurableSet
    rw [← hsplit]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · set K₁ : ℝ≥0∞ :=
        ENNReal.ofReal ((L * M + (C : ℝ)) ^ 2) * volume (Metric.closedBall (0 : ℝ) (R' + 2))
      have hK₁_ne : K₁ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
      have hsmall : ∀ h ∈ Metric.closedBall (0 : ℝ) 1,
          (∫⁻ x : ℝ, ‖g (x + h) - g x‖ₑ ^ 2) ≤ K₁ * ‖h‖ₑ ^ (2 * β) := fun h hh ↦ by
        have hh1 : |h| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hh
        have hsupp : (∫⁻ x : ℝ, ‖g (x + h) - g x‖ₑ ^ 2) =
            ∫⁻ x in Metric.closedBall (0 : ℝ) (R' + 2), ‖g (x + h) - g x‖ₑ ^ 2 := by
          rw [← lintegral_indicator isClosed_closedBall.measurableSet]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ Metric.closedBall (0 : ℝ) (R' + 2)
          · simp [hx]
          · simp [hx, hg_supp_small x h hh1 hx]
        rw [hsupp]
        calc (∫⁻ x in Metric.closedBall (0 : ℝ) (R' + 2), ‖g (x + h) - g x‖ₑ ^ 2)
            ≤ ∫⁻ _x in Metric.closedBall (0 : ℝ) (R' + 2),
                ENNReal.ofReal ((L * M + (C : ℝ)) ^ 2) * ‖h‖ₑ ^ (2 * β) := by
              refine lintegral_mono fun x ↦ ?_
              rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
              have hsq : |g (x + h) - g x| ^ 2 ≤ (L * M + (C : ℝ)) ^ 2 * (|h| ^ β) ^ 2 := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_diff_small x h hh1) 2
              calc ENNReal.ofReal (|g (x + h) - g x| ^ 2)
                  ≤ ENNReal.ofReal ((L * M + (C : ℝ)) ^ 2 * (|h| ^ β) ^ 2) :=
                    ENNReal.ofReal_le_ofReal hsq
                _ = ENNReal.ofReal ((L * M + (C : ℝ)) ^ 2) * ‖h‖ₑ ^ (2 * β) := by
                    rw [ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast (|h| ^ β) 2,
                      ← Real.rpow_mul (abs_nonneg h), Nat.cast_ofNat, mul_comm β 2,
                      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg h) (by positivity),
                      ← Real.norm_eq_abs, ofReal_norm]
          _ = K₁ * ‖h‖ₑ ^ (2 * β) := by rw [setLIntegral_const]; ring
      have hball_int : IntegrableOn (fun h : ℝ ↦ ‖h‖ ^ (-(1 + 2 * s - 2 * β)))
          (Metric.closedBall (0 : ℝ) 1) volume := by
        have h := MeasureTheory.integrableOn_ball_of_norm_le_rpow (E := ℝ) (μ := volume)
          (by simp : 1 ≤ Module.finrank ℝ ℝ) (C := 1) (α := 1 + 2 * s - 2 * β) (r := 2)
          (by simp; linarith) (f := fun h : ℝ ↦ ‖h‖ ^ (-(1 + 2 * s - 2 * β)))
          (.of_forall fun h ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul])
          (measurable_norm.pow_const _).aestronglyMeasurable
        exact h.mono_set (Metric.closedBall_subset_ball (by norm_num))
      have hfin : (∫⁻ h in Metric.closedBall (0 : ℝ) 1,
          ‖h‖ₑ ^ (-(1 + 2 * s)) * ‖h‖ₑ ^ (2 * β)) < ⊤ := by
        have hae : ∀ᵐ h ∂(volume.restrict (Metric.closedBall (0 : ℝ) 1)),
            ‖h‖ₑ ^ (-(1 + 2 * s)) * ‖h‖ₑ ^ (2 * β) =
              ENNReal.ofReal (‖h‖ ^ (-(1 + 2 * s - 2 * β))) := by
          have hne0 : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := by rw [ae_iff]; simp
          filter_upwards [ae_restrict_of_ae hne0] with h hh
          rw [← ENNReal.rpow_add _ _ (eNorm_ne_zero.mpr hh) eNorm_ne_top,
            show -(1 + 2 * s) + 2 * β = -(1 + 2 * s - 2 * β) by ring,
            ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hh)]
        rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hball_int
          (.of_forall fun _ ↦ by positivity)]
        exact ENNReal.ofReal_lt_top
      calc (∫⁻ h in Metric.closedBall (0 : ℝ) 1,
              ‖h‖ₑ ^ (-(1 + 2 * s)) * ∫⁻ x : ℝ, ‖g (x + h) - g x‖ₑ ^ 2)
          ≤ ∫⁻ h in Metric.closedBall (0 : ℝ) 1,
              K₁ * (‖h‖ₑ ^ (-(1 + 2 * s)) * ‖h‖ₑ ^ (2 * β)) := by
            refine setLIntegral_mono_ae' isClosed_closedBall.measurableSet
              (.of_forall fun h hh ↦ ?_)
            calc ‖h‖ₑ ^ (-(1 + 2 * s)) * ∫⁻ x : ℝ, ‖g (x + h) - g x‖ₑ ^ 2
                ≤ ‖h‖ₑ ^ (-(1 + 2 * s)) * (K₁ * ‖h‖ₑ ^ (2 * β)) := by gcongr; exact hsmall h hh
              _ = K₁ * (‖h‖ₑ ^ (-(1 + 2 * s)) * ‖h‖ₑ ^ (2 * β)) := by ring
        _ = K₁ * ∫⁻ h in Metric.closedBall (0 : ℝ) 1,
              ‖h‖ₑ ^ (-(1 + 2 * s)) * ‖h‖ₑ ^ (2 * β) := lintegral_const_mul' _ _ hK₁_ne
        _ < ⊤ := ENNReal.mul_lt_top hK₁_ne.lt_top hfin
    · set K₂ : ℝ≥0∞ := 4 * ∫⁻ x : ℝ, ‖g x‖ₑ ^ 2
      have hK₂_ne : K₂ ≠ ⊤ := by
        have hg2 : (∫⁻ x : ℝ, ‖g x‖ₑ ^ 2) < ⊤ := by
          have hmem := hg_memLp.eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hg_memLp.aestronglyMeasurable] at hmem
          simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two] at hmem
          by_contra htop
          rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hmem
          exact lt_irrefl ⊤ hmem
        exact ENNReal.mul_ne_top (by norm_num) hg2.ne
      have hgm : Measurable (fun x : ℝ ↦ ‖g x‖ₑ ^ 2) := hg_cont.measurable.eNorm.pow_const 2
      have hlarge (h : ℝ) : (∫⁻ x : ℝ, ‖g (x + h) - g x‖ₑ ^ 2) ≤ K₂ := by
        have hpt (x : ℝ) : ‖g (x + h) - g x‖ₑ ^ 2 ≤ 2 * ‖g (x + h)‖ₑ ^ 2 + 2 * ‖g x‖ₑ ^ 2 := by
          have h2 : (‖g (x + h)‖ₑ + ‖g x‖ₑ) ^ 2 ≤ 2 * ‖g (x + h)‖ₑ ^ 2 + 2 * ‖g x‖ₑ ^ 2 := by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
              ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (norm_nonneg _),
              ← ENNReal.ofReal_pow (norm_nonneg _), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖g (x + h)‖ - ‖g x‖)])
          exact (pow_le_pow_left' eNorm_sub_le 2).trans h2
        have hgmh : Measurable (fun x : ℝ ↦ ‖g (x + h)‖ₑ ^ 2) :=
          hgm.comp (measurable_id.add_const h)
        calc (∫⁻ x : ℝ, ‖g (x + h) - g x‖ₑ ^ 2)
            ≤ ∫⁻ x : ℝ, (2 * ‖g (x + h)‖ₑ ^ 2 + 2 * ‖g x‖ₑ ^ 2) := lintegral_mono hpt
          _ = (∫⁻ x : ℝ, 2 * ‖g (x + h)‖ₑ ^ 2) + ∫⁻ x : ℝ, 2 * ‖g x‖ₑ ^ 2 :=
              lintegral_add_left (hgmh.const_mul 2) _
          _ = 2 * (∫⁻ x : ℝ, ‖g (x + h)‖ₑ ^ 2) + 2 * ∫⁻ x : ℝ, ‖g x‖ₑ ^ 2 := by
              rw [lintegral_const_mul _ hgmh, lintegral_const_mul _ hgm]
          _ = K₂ := by rw [lintegral_add_right_eq_self (fun x : ℝ ↦ ‖g x‖ₑ ^ 2) h]; dsimp [K₂]; ring
      have hout : (∫⁻ h in (Metric.closedBall (0 : ℝ) 1)ᶜ, ‖h‖ₑ ^ (-(1 + 2 * s))) < ⊤ := by
        have hdom : IntegrableOn (fun h : ℝ ↦ (2 ^ (1 + 2 * s)) * (1 + ‖h‖) ^ (-(1 + 2 * s)))
            (Metric.closedBall (0 : ℝ) 1)ᶜ volume :=
          ((integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 1 + 2 * s)
            (by simp; linarith)).const_mul _).integrableOn
        have hle : ∀ᵐ h ∂(volume.restrict (Metric.closedBall (0 : ℝ) 1)ᶜ),
            ‖h‖ₑ ^ (-(1 + 2 * s)) ≤
              ENNReal.ofReal ((2 ^ (1 + 2 * s)) * (1 + ‖h‖) ^ (-(1 + 2 * s))) := by
          filter_upwards [ae_restrict_mem isClosed_closedBall.isOpen_compl.measurableSet] with h hh
          have hgt : 1 < ‖h‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
          have h1 : (2 * ‖h‖) ^ (-(1 + 2 * s)) ≤ (1 + ‖h‖) ^ (-(1 + 2 * s)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
          rw [Real.mul_rpow zero_le_two (by linarith : 0 ≤ ‖h‖), Real.rpow_neg zero_le_two] at h1
          have h2 : ‖h‖ ^ (-(1 + 2 * s)) ≤ 2 ^ (1 + 2 * s) * (1 + ‖h‖) ^ (-(1 + 2 * s)) :=
            calc ‖h‖ ^ (-(1 + 2 * s))
                = 2 ^ (1 + 2 * s) * ((2 ^ (1 + 2 * s))⁻¹ * ‖h‖ ^ (-(1 + 2 * s))) := by
                  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
              _ ≤ 2 ^ (1 + 2 * s) * (1 + ‖h‖) ^ (-(1 + 2 * s)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (by linarith)]
          exact ENNReal.ofReal_le_ofReal h2
        calc (∫⁻ h in (Metric.closedBall (0 : ℝ) 1)ᶜ, ‖h‖ₑ ^ (-(1 + 2 * s)))
            ≤ ∫⁻ h in (Metric.closedBall (0 : ℝ) 1)ᶜ,
                ENNReal.ofReal ((2 ^ (1 + 2 * s)) * (1 + ‖h‖) ^ (-(1 + 2 * s))) :=
              lintegral_mono_ae hle
          _ = ENNReal.ofReal (∫ h in (Metric.closedBall (0 : ℝ) 1)ᶜ,
                (2 ^ (1 + 2 * s)) * (1 + ‖h‖) ^ (-(1 + 2 * s))) :=
              (ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun _ ↦ by positivity)).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      calc (∫⁻ h in (Metric.closedBall (0 : ℝ) 1)ᶜ,
              ‖h‖ₑ ^ (-(1 + 2 * s)) * ∫⁻ x : ℝ, ‖g (x + h) - g x‖ₑ ^ 2)
          ≤ ∫⁻ h in (Metric.closedBall (0 : ℝ) 1)ᶜ, ‖h‖ₑ ^ (-(1 + 2 * s)) * K₂ :=
            lintegral_mono fun h ↦ by gcongr; exact hlarge h
        _ = (∫⁻ h in (Metric.closedBall (0 : ℝ) 1)ᶜ, ‖h‖ₑ ^ (-(1 + 2 * s))) * K₂ :=
            lintegral_mul_const' _ _ hK₂_ne
        _ < ⊤ := ENNReal.mul_lt_top hout hK₂_ne.lt_top
  have hg_mem_sob : TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp gLp)) := by
    rw [RealFracSobolev.memSobolev_iff_memLp_rpow_smul_fourier hs0.le]
    set F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (Complex.ofRealCLM.compLp gLp)
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
      ((continuous_const.mul continuous_norm).rpow_const
        (fun _ ↦ Or.inr hs0.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
    rw [RealFracSobolev.gagliardoLIntegral_eq_mul_fourier hs0 hs1 gLp] at hg_gag_lt_top
    have hfour_lt_top :
        (∫⁻ ξ : ℝ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (RealFracSobolev.gagliardoConst_pos (E := ℝ) s).ne']
        at hg_gag_lt_top
      exact lt_irrefl ⊤ hg_gag_lt_top
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    have hpt : ∀ ξ : ℝ, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
      rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
    simp_rw [hpt]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfour_lt_top.ne
  let u_sob : RealFracSobolev ℝ s := ⟨gLp, hg_mem_sob⟩
  refine ⟨mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ ℝ s u_sob), fun x ↦ ?_⟩
  rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply, RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ]
  have hae : (RealFracSobolev.toZeroAtInftyCLM Fact.out u_sob : ℝ → ℝ) =ᵐ[volume] g :=
    (RealFracSobolev.toLp_ae_eq_toZeroAtInftyCLM Fact.out u_sob).symm.trans hg_memLp.coeFn_toLp
  have heq : (RealFracSobolev.toZeroAtInftyCLM Fact.out u_sob : ℝ → ℝ) = g :=
    (Continuous.ae_eq_iff_eq (volume : Measure ℝ)
      (RealFracSobolev.toZeroAtInftyCLM Fact.out u_sob).continuous hg_cont).mp hae
  rw [congrFun heq x.1]
  have hx : x.1 ∈ Metric.closedBall (0 : ℝ) φ.rIn :=
    (Metric.closedBall_subset_closedBall (le_max_left R 1)) (hR x.2)
  change φ x.1 * f x.1 = f x.1
  rw [φ.one_of_mem_closedBall hx, one_mul]

end RealFracSobolevOn

end SmoothAndHolder

/-! ### 4. Nontriviality and Sharpness Witnesses -/

section Witnesses

namespace RealFracSobolevOn

/-- Non-vacuity witness: on any nonempty bounded set `T : Set E`, the constant function `1`
belongs to `RealFracSobolevOn E s T` (`dim E / 2 < s`) and is nonzero. -/
theorem exists_nonzero_const_one {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    {T : Set E} (hTb : Bornology.IsBounded T) (hTne : T.Nonempty) :
    ∃ u : RealFracSobolevOn E s T, u ≠ 0 ∧ ∀ x : T, u x = 1 := by
  obtain ⟨u, hu⟩ := exists_eq_of_contDiff (s := s) hTb (contDiff_const (c := (1 : ℝ)))
  obtain ⟨x₀, hx₀⟩ := hTne
  refine ⟨u, fun h0 ↦ ?_, hu⟩
  have h1 := hu ⟨x₀, hx₀⟩
  rw [h0, RKHS.coe_zero, Pi.zero_apply] at h1
  exact zero_ne_one h1

/-- Non-vacuity witness for the Hölder-to-Sobolev inclusion: the nondifferentiable `3/4`-Hölder
function `x ↦ |x| ^ (3 / 4)` restricts on `[-1, 1]` to a nonzero element of
`RealFracSobolevOn ℝ (5 / 8) [-1, 1]`. -/
theorem exists_holder_nonDifferentiable_mem :
    let : Fact ((Module.finrank ℝ ℝ : ℝ) / 2 < (5 / 8 : ℝ)) := ⟨by simp; norm_num⟩
    ∃ u : RealFracSobolevOn ℝ (5 / 8) (Set.Icc (-1 : ℝ) 1),
      u ≠ 0 ∧ (∀ x : Set.Icc (-1 : ℝ) 1, u x = |x.1| ^ (3 / 4 : ℝ)) ∧
        ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x| ^ (3 / 4 : ℝ)) 0 := by
  let : Fact ((Module.finrank ℝ ℝ : ℝ) / 2 < (5 / 8 : ℝ)) := ⟨by simp; norm_num⟩
  have hhold : HolderWith 1 (⟨3 / 4, by norm_num⟩ : ℝ≥0) (fun x : ℝ ↦ |x| ^ (3 / 4 : ℝ)) := by
    intro x y
    simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    change ENNReal.ofReal (|(|x| ^ (3 / 4 : ℝ) - |y| ^ (3 / 4 : ℝ))|) ≤
      ENNReal.ofReal |x - y| ^ (3 / 4 : ℝ)
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (x - y)) (by norm_num : (0 : ℝ) ≤ 3 / 4)).symm
    have hsub_rpow : |(|x| - |y|)| ^ (3 / 4 : ℝ) ≤ |x - y| ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub x y) (by norm_num)
    refine le_trans ?_ hsub_rpow
    have hconc : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |a ^ (3 / 4 : ℝ) - b ^ (3 / 4 : ℝ)| ≤
        |a - b| ^ (3 / 4 : ℝ) := by
      intro a b ha hb
      wlog hle : b ≤ a generalizing a b
      · rw [abs_sub_comm (a ^ _), abs_sub_comm a b]; exact this b a hb ha (le_of_not_ge hle)
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hle (by norm_num))),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      have hadd := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hle) hb
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      rw [sub_add_cancel] at hadd; linarith
    exact hconc |x| |y| (abs_nonneg x) (abs_nonneg y)
  obtain ⟨u, hu⟩ := exists_eq_of_holderWith (s := 5 / 8) (β := 3 / 4) (C := 1)
    (by norm_num) (by norm_num) (isBounded_Icc (-1 : ℝ) 1) hhold
  refine ⟨u, fun h0 ↦ ?_, hu, fun hdiff ↦ ?_⟩
  · have h1 := hu ⟨1, by norm_num, by norm_num⟩
    rw [h0, RKHS.coe_zero, Pi.zero_apply] at h1; norm_num at h1
  · have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        (by filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
            exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')))
    have hgrow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ n : ℕ in atTop,
        (((n : ℝ)⁻¹ : ℝ)⁻¹ • (|(0 : ℝ) + (n : ℝ)⁻¹| ^ (3 / 4 : ℝ) - |(0 : ℝ)| ^ (3 / 4 : ℝ))) =
          (n : ℝ) ^ (1 / 4 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [inv_inv, zero_add, abs_zero, Real.zero_rpow (by norm_num), sub_zero,
        abs_of_pos (inv_pos.mpr hn0), Real.inv_rpow hn0.le, smul_eq_mul,
        ← Real.rpow_neg hn0.le, ← Real.rpow_one_add' hn0.le (by norm_num)]
      congr 1; norm_num
    exact not_tendsto_atTop_of_tendsto_nhds (hlim.congr' hev) hgrow

end RealFracSobolevOn

namespace RealFracSobolev

/-- **Sharpness of `s > dim E / 2` in dimension `1`**: for every `0 ≤ s < 1 / 2`, no constant `C`
bounds `|f 0|` by `C * ‖ofCompactSupport hf hc‖` over smooth compactly supported functions
`f : ℝ → ℝ` supported in `(-1, 1)`. -/
theorem not_exists_pointwise_bound_of_lt_half {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 2) :
    ¬ ∃ C : ℝ, ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
      Function.support f ⊆ Set.Ioo (-1 : ℝ) 1 →
      |f 0| ≤ C * ‖ofCompactSupport (s := s) hf hc‖ := by
  rintro ⟨C, hC⟩
  let C' : ℝ := max C 0 * Real.sqrt (1 + (2 * π) ^ (2 * s))
  refine TemperedDistribution.not_exists_pointwise_bound_of_lt_half hs ⟨2 * C', fun f hf ↦ ?_⟩
  have hre_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (f x).re) :=
    Complex.reCLM.contDiff.comp (f.smooth ⊤)
  have him_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (f x).im) :=
    Complex.imCLM.contDiff.comp (f.smooth ⊤)
  have hre_supp : Function.support (fun x : ℝ ↦ (f x).re) ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ hf fun h0 ↦ hx (by simp [h0])
  have him_supp : Function.support (fun x : ℝ ↦ (f x).im) ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ hf fun h0 ↦ hx (by simp [h0])
  have hre_cs : HasCompactSupport (fun x : ℝ ↦ (f x).re) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (hre_supp.trans Set.Ioo_subset_Icc_self)
  have him_cs : HasCompactSupport (fun x : ℝ ↦ (f x).im) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (him_supp.trans Set.Ioo_subset_Icc_self)
  have hconj_eq (ξ : ℝ) : ‖𝓕 (fun x : ℝ ↦ starRingEnd ℂ (f x)) ξ‖ = ‖𝓕 (f : ℝ → ℂ) (-ξ)‖ := by
    rw [Real.fourier_eq', Real.fourier_eq', ← Complex.norm_conj, ← integral_conj]
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      Real.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
    congr 2; push_cast; ring
  have hker_int (ξ : ℝ) (g : ℝ → ℂ) (hg : Integrable g volume) :
      Integrable (fun x : ℝ ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) • g x) volume :=
    hg.norm.mono' (by
      have h1 : Continuous fun x : ℝ ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) := by
        fun_prop
      exact h1.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (.of_forall fun x ↦ by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hfconj_int : Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (f.integrable (μ := volume))
  have hre_fourier (ξ : ℝ) :
      𝓕 (fun x : ℝ ↦ ((f x).re : ℂ)) ξ =
        (2 : ℂ)⁻¹ * (𝓕 (f : ℝ → ℂ) ξ + 𝓕 (fun x : ℝ ↦ starRingEnd ℂ (f x)) ξ) := by
    have hpt : (fun x : ℝ ↦ ((f x).re : ℂ)) =
        fun x : ℝ ↦ (2 : ℂ)⁻¹ * (f x + starRingEnd ℂ (f x)) := funext fun x ↦ by
      rw [Complex.add_conj]; push_cast; ring
    rw [hpt, Real.fourier_eq', Real.fourier_eq', Real.fourier_eq',
      ← integral_add (hker_int ξ _ (f.integrable (μ := volume))) (hker_int ξ _ hfconj_int),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); simp [smul_eq_mul]; ring
  have him_fourier (ξ : ℝ) :
      𝓕 (fun x : ℝ ↦ ((f x).im : ℂ)) ξ =
        (2 * Complex.I)⁻¹ * (𝓕 (f : ℝ → ℂ) ξ - 𝓕 (fun x : ℝ ↦ starRingEnd ℂ (f x)) ξ) := by
    have hpt : (fun x : ℝ ↦ ((f x).im : ℂ)) =
        fun x : ℝ ↦ (2 * Complex.I)⁻¹ * (f x - starRingEnd ℂ (f x)) := funext fun x ↦ by
      rw [Complex.sub_conj]; push_cast; field_simp [Complex.I_ne_zero]
    rw [hpt, Real.fourier_eq', Real.fourier_eq', Real.fourier_eq',
      ← integral_sub (hker_int ξ _ (f.integrable (μ := volume))) (hker_int ξ _ hfconj_int),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); simp [smul_eq_mul]; ring
  have hnorm_half (g : ℝ → ℝ) (hgc : ContDiff ℝ (⊤ : ℕ∞) g) (hgs : HasCompactSupport g)
      (hle : ∀ ξ : ℝ, ‖𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ‖ ≤
        (1 / 2 : ℝ) * (‖𝓕 (f : ℝ → ℂ) ξ‖ + ‖𝓕 (f : ℝ → ℂ) (-ξ)‖)) :
      ‖ofCompactSupport (s := s) hgc hgs‖ ≤
        Real.sqrt (1 + (2 * π) ^ (2 * s)) *
          (TemperedDistribution.besselPotentialNorm 2 s (f : ℝ → ℂ)).toReal := by
    refine (norm_le_norm_toBessel hs0 _).trans <| mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [TemperedDistribution.besselPotentialNorm_two_schwartzMap_eq_eLpNorm_fourier,
      ← BesselPotentialSpace.norm_fourier_toLp_eq, Lp.norm_def]
    set F₁ : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 (f : ℝ → ℂ) ξ
    set F₂ : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 (f : ℝ → ℂ) (-ξ)
    have hF₁_mem : MemLp F₁ 2 volume := by
      have hw : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
      refine ((SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (𝓕 f)).memLp 2 volume).ae_eq (.of_forall fun ξ ↦ ?_)
      rw [SchwartzMap.smulLeftCLM_apply_apply hw]
      rfl
    have hF₂_eq : eLpNorm F₂ 2 volume = eLpNorm F₁ 2 volume := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      refine (eLpNorm_congr_ae (.of_forall fun ξ ↦ ?_)).trans
        (MeasureTheory.eLpNorm_comp_measurePreserving hF₁_mem.aestronglyMeasurable hmp)
      change F₂ ξ = F₁ (-ξ); simp [F₁, F₂]
    have hsum_le : eLpNorm (fun ξ : ℝ ↦ (1 / 2 : ℝ) * (‖F₁ ξ‖ + ‖F₂ ξ‖)) 2 volume ≤
        eLpNorm F₁ 2 volume := by
      have hF₂_m : AEStronglyMeasurable F₂ volume :=
        ((hF₁_mem.comp_measurePreserving (Measure.measurePreserving_neg volume)).ae_eq
          (.of_forall fun ξ ↦ by simp [F₁, F₂])).aestronglyMeasurable
      have htri : eLpNorm (fun ξ ↦ ‖F₁ ξ‖ + ‖F₂ ξ‖) 2 volume ≤
          eLpNorm (fun ξ ↦ ‖F₁ ξ‖) 2 volume + eLpNorm (fun ξ ↦ ‖F₂ ξ‖) 2 volume :=
        eLpNorm_add_le (f := fun ξ ↦ ‖F₁ ξ‖) (g := fun ξ ↦ ‖F₂ ξ‖) one_le_two
      have hsmul : eLpNorm (fun ξ : ℝ ↦ (1 / 2 : ℝ) * (‖F₁ ξ‖ + ‖F₂ ξ‖)) 2 volume =
          ‖(1 / 2 : ℝ)‖ₑ * eLpNorm (fun ξ : ℝ ↦ ‖F₁ ξ‖ + ‖F₂ ξ‖) 2 volume :=
        eLpNorm_const_smul (1 / 2 : ℝ) (fun ξ : ℝ ↦ ‖F₁ ξ‖ + ‖F₂ ξ‖) 2 volume
      rw [hsmul, Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc ENNReal.ofReal (1 / 2) * eLpNorm (fun ξ : ℝ ↦ ‖F₁ ξ‖ + ‖F₂ ξ‖) 2 volume
          ≤ ENNReal.ofReal (1 / 2) * (eLpNorm (fun ξ ↦ ‖F₁ ξ‖) 2 volume +
              eLpNorm (fun ξ ↦ ‖F₂ ξ‖) 2 volume) := by gcongr
        _ = (ENNReal.ofReal (1 / 2) * 2) * eLpNorm F₁ 2 volume := by
            rw [eLpNorm_norm, eLpNorm_norm, hF₂_eq]; · ring
            · exact hF₂_m
            · exact hF₁_mem.aestronglyMeasurable
        _ = eLpNorm F₁ 2 volume := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
              ENNReal.ofReal_one, one_mul]
    refine ENNReal.toReal_mono hF₁_mem.eLpNorm_ne_top (le_trans ?_ hsum_le)
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    have hg_int : Integrable (fun x : ℝ ↦ (g x : ℂ)) volume :=
      (Complex.continuous_ofReal.comp hgc.continuous).integrable_of_hasCompactSupport
        (hgs.comp_left Complex.ofReal_zero)
    have hg_m2 : MemLp (fun x : ℝ ↦ (g x : ℂ)) 2 volume :=
      (Complex.continuous_ofReal.comp hgc.continuous).memLp_of_hasCompactSupport
        (hgs.comp_left Complex.ofReal_zero)
    have hg_eq : Complex.ofRealCLM.compLp (ofCompactSupport (s := s) hgc hgs).toLp =
        hg_m2.toLp _ := Lp.ext <| by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp _,
        ofCompactSupport_toLp_ae (s := s) hgc hgs, hg_m2.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3]; rfl
    filter_upwards [fourier_toBessel_toLp_ae (ofCompactSupport (s := s) hgc hgs),
      hg_eq ▸ hg_int.coeFn_fourier_toLp hg_m2] with ξ h1 h2
    rw [h1, fourierLp_def, h2, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (‖F₁ ξ‖ + ‖F₂ ξ‖))]
    have hmul : ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)‖ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)‖ * ‖𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ‖
        ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) *
            ((1 / 2 : ℝ) * (‖𝓕 (f : ℝ → ℂ) ξ‖ + ‖𝓕 (f : ℝ → ℂ) (-ξ)‖)) := by
          rw [hmul]; exact mul_le_mul_of_nonneg_left (hle ξ) (by positivity)
      _ = (1 / 2 : ℝ) * (‖F₁ ξ‖ + ‖F₂ ξ‖) := by simp only [F₁, F₂, norm_mul, hmul]; ring
  have hre_bd := hnorm_half (fun x ↦ (f x).re) hre_cd hre_cs fun ξ ↦ by
    rw [hre_fourier, norm_mul, norm_inv, Complex.norm_ofNat, ← hconj_eq]
    calc (2 : ℝ)⁻¹ * ‖𝓕 (f : ℝ → ℂ) ξ + 𝓕 (fun x : ℝ ↦ starRingEnd ℂ (f x)) ξ‖
        ≤ (2 : ℝ)⁻¹ * (‖𝓕 (f : ℝ → ℂ) ξ‖ + ‖𝓕 (fun x : ℝ ↦ starRingEnd ℂ (f x)) ξ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = (1 / 2 : ℝ) * (‖𝓕 (f : ℝ → ℂ) ξ‖ + ‖𝓕 (fun x : ℝ ↦ starRingEnd ℂ (f x)) ξ‖) := by ring
  have him_bd := hnorm_half (fun x ↦ (f x).im) him_cd him_cs fun ξ ↦ by
    rw [him_fourier, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      ← hconj_eq]
    calc (2 : ℝ)⁻¹ * ‖𝓕 (f : ℝ → ℂ) ξ - 𝓕 (fun x : ℝ ↦ starRingEnd ℂ (f x)) ξ‖
        ≤ (2 : ℝ)⁻¹ * (‖𝓕 (f : ℝ → ℂ) ξ‖ + ‖𝓕 (fun x : ℝ ↦ starRingEnd ℂ (f x)) ξ‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ = (1 / 2 : ℝ) * (‖𝓕 (f : ℝ → ℂ) ξ‖ + ‖𝓕 (fun x : ℝ ↦ starRingEnd ℂ (f x)) ξ‖) := by ring
  have hC1 : |(f 0).re| ≤ C' * (TemperedDistribution.besselPotentialNorm 2 s (f : ℝ → ℂ)).toReal :=
    (hC _ hre_cd hre_cs hre_supp).trans <|
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans <|
        (mul_le_mul_of_nonneg_left hre_bd (le_max_right C 0)).trans_eq (by dsimp [C']; ring)
  have hC2 : |(f 0).im| ≤ C' * (TemperedDistribution.besselPotentialNorm 2 s (f : ℝ → ℂ)).toReal :=
    (hC _ him_cd him_cs him_supp).trans <|
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans <|
        (mul_le_mul_of_nonneg_left him_bd (le_max_right C 0)).trans_eq (by dsimp [C']; ring)
  calc ‖f 0‖ ≤ |(f 0).re| + |(f 0).im| := Complex.norm_le_abs_re_add_abs_im (f 0)
    _ ≤ C' * (TemperedDistribution.besselPotentialNorm 2 s (f : ℝ → ℂ)).toReal +
          C' * (TemperedDistribution.besselPotentialNorm 2 s (f : ℝ → ℂ)).toReal :=
        add_le_add hC1 hC2
    _ = 2 * C' * (TemperedDistribution.besselPotentialNorm 2 s (f : ℝ → ℂ)).toReal := by ring

end RealFracSobolev

end Witnesses

end SupercriticalEmbedding

end TauCeti
