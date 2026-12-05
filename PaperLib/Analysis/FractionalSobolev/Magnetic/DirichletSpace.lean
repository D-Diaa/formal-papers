module

public import PaperLib.Analysis.FractionalSobolev.ExteriorDirichlet
public import PaperLib.Analysis.FractionalSobolev.Magnetic.Basic

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Zero-Exterior Magnetic Fractional Dirichlet Hilbert Spaces

For a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` with
Lebesgue measure `volume`, domain `Ω : Set E`, fractional order `s : ℝ`, and magnetic vector
potential `A : E → E`, this module develops the zero-exterior magnetic fractional Dirichlet space
`PaperLib.MagneticSobolev.MagneticFracDirichlet Ω s A` (`X_{0, A}(Ω)`):

1. **Zero-exterior magnetic Dirichlet carrier (`PaperLib.MagneticSobolev.MagneticFracDirichlet`)**:
   functions `u ∈ L²(E; ℂ)` vanishing almost everywhere outside `Ω` whose midpoint-twisted
   difference quotient `PaperLib.MagneticSobolev.magneticDiffFun s A u` belongs to `L²(E × E; ℂ)`,
   equipped with real and complex vector space structures, `diffLp`, and isometric restriction
   `restrictL2`.
2. **Positive definiteness, real inner product structure, and separability**:
   when `Nontrivial E`, `u.diffLp = 0` forces `‖u.toLp‖` to be a.e. constant on infinite-measure
   `E`, hence `u = 0`. Pulling back the real `L²(E × E; ℂ)` inner product along `diffLp` makes
   `MagneticFracDirichlet Ω s A` a second-countable, separable real inner product space with linear
   isometry `diffLinearIsometry`.
3. **Fractional diamagnetic inequality and unconditional magnetic Poincaré inequality**:
   for every `u : MagneticFracDirichlet Ω s A`, the pointwise diamagnetic bound yields
   `gagliardoLIntegral s ‖u‖ ≤ ENNReal.ofReal (‖u.diffLp‖ ^ 2)`, placing `‖u‖` in
   `zeroOutsideSubmodule E s Ω` (`0 < s < 1`) and transferring the unconditional fractional
   Poincaré inequality on bounded `Ω` independently of `A`, with `L²` embeddings `toLpCLM` and
   `restrictL2CLM`.
4. **Hilbert completeness and weak sequential compactness**:
   when `Nontrivial E`, `0 < s < 1`, and `Bornology.IsBounded Ω`, `MagneticFracDirichlet Ω s A` is
   a complete real Hilbert space (`completeSpace_of_isBounded`, `instCompleteSpace`) whose bounded
   sequences admit weakly convergent subsequences (`exists_weak_tendsto_subseq`) satisfying weak
   norm lower semicontinuity (`norm_le_of_tendsto_inner`, `norm_le_liminf_of_tendsto_inner`).

## Main declarations

* `PaperLib.MagneticSobolev.MagneticFracDirichlet`, `.diffLp`, `.restrictL2`, `.norm_restrictL2`,
  `.restrictL2_injective`: zero-exterior carrier, difference quotient, and `L²(Ω)` restriction.
* `PaperLib.MagneticSobolev.MagneticFracDirichlet.eq_zero_of_diffLp_eq_zero`,
  `.instNormedAddCommGroup`, `.instInnerProductSpace`, `.inner_def`, `.inner_eq_re_integral`,
  `.norm_eq_norm_diffLp`, `.norm_sq_eq_norm_diffLp_sq`, `.ofReal_norm_sq_eq_lintegral`,
  `.diffLinearIsometry`, `.instSecondCountableTopology`, `.instSeparableSpace`: Hilbert inner
  product and separability.
* `PaperLib.MagneticSobolev.MagneticFracDirichlet.gagliardoLIntegral_norm_toLp_le`, `.absSobolev`,
  `.absSobolev_toLp_ae`, `.norm_absSobolev_toLp`, `.absSobolev_mem_zeroOutsideSubmodule`,
  `.mul_fracSeminormSq_absSobolev_le`, `.ofRealZeroOutside`, `.absDirichlet`,
  `.exists_nonzero_zeroPot`, `.exists_norm_toLp_sq_le_norm_sq`, `.toLpCLM`, `.restrictL2CLM`:
  fractional diamagnetic inequality, zero-potential bridge, and magnetic Poincaré embeddings.
* `PaperLib.MagneticSobolev.MagneticFracDirichlet.completeSpace_of_isBounded`,
  `.instCompleteSpace`, `.norm_le_of_tendsto_inner`, `.eventually_half_norm_le_of_tendsto_inner`,
  `.norm_le_liminf_of_tendsto_inner`, `.exists_weak_tendsto_subseq`: completeness and weak
  sequential compactness.
-/

public section

noncomputable section

namespace PaperLib.MagneticSobolev

open Filter _root_.MeasureTheory Metric Set TopologicalSpace TauCeti
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

private theorem magneticDiffFun_const_smul {E 𝕜 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Semiring 𝕜] [Module 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ]
    [SMulCommClass 𝕜 ℂ ℂ] (s : ℝ) (A : E → E) (c : 𝕜) (f : E → ℂ) (p : E × E) :
    magneticDiffFun s A (c • f) p = c • magneticDiffFun s A f p := by
  simp only [magneticDiffFun_def, Pi.smul_apply]
  have hmul : magneticPhase A p.1 p.2 * c • f p.2 = c • (magneticPhase A p.1 p.2 * f p.2) :=
    (smul_comm c (magneticPhase A p.1 p.2) (f p.2)).symm
  rw [hmul, ← smul_sub, div_eq_mul_inv, smul_mul_assoc, ← div_eq_mul_inv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 1: Zero-Exterior Magnetic Fractional Dirichlet Carrier -/

/-- The zero-exterior magnetic fractional Dirichlet space `X_{0, A}(Ω)`, consisting of functions
`u ∈ L²(E; ℂ)` vanishing almost everywhere outside `Ω` whose magnetic fractional difference
quotient `PaperLib.MagneticSobolev.magneticDiffFun s A u` belongs to `L²(E × E; ℂ)`. -/
@[ext]
structure MagneticFracDirichlet (Ω : Set E) (s : ℝ) (A : E → E) where
  /-- Underlying `L²(E; ℂ)` representative. -/
  toLp : Lp ℂ 2 (volume : Measure E)
  /-- Zero-exterior Dirichlet condition `u = 0` almost everywhere outside `Ω`. -/
  ae_zero_outside : ∀ᵐ x ∂(volume : Measure E), x ∉ Ω → toLp x = 0
  /-- Square-integrability of the magnetic fractional difference quotient on `E × E`. -/
  memLp_diff : MemLp (magneticDiffFun s A toLp) 2 ((volume : Measure E).prod (volume : Measure E))

namespace MagneticFracDirichlet

section AlgebraicAndRestriction

variable {Ω : Set E} {s : ℝ} {A : E → E}

/-- Coercion to a representative function `E → ℂ` via the underlying `L²(E; ℂ)` element. -/
instance : CoeFun (MagneticFracDirichlet Ω s A) (fun _ ↦ E → ℂ) where coe u := u.toLp

@[simp] theorem coe_apply (u : MagneticFracDirichlet Ω s A) (x : E) : u x = u.toLp x := rfl

/-- Injectivity of `MagneticFracDirichlet.toLp`. -/
theorem toLp_injective : Function.Injective (toLp (Ω := Ω) (s := s) (A := A)) :=
  fun _ _ h ↦ MagneticFracDirichlet.ext h

/-- The magnetic fractional difference quotient of `u : MagneticFracDirichlet Ω s A` as an element
of `L²(E × E; ℂ)`. -/
def diffLp (u : MagneticFracDirichlet Ω s A) :
    Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)) := u.memLp_diff.toLp _

/-- Definitional formula for `MagneticFracDirichlet.diffLp`. -/
theorem diffLp_def (u : MagneticFracDirichlet Ω s A) : u.diffLp = u.memLp_diff.toLp _ := by rfl

/-- Almost-everywhere representative of `MagneticFracDirichlet.diffLp` on `E × E`. -/
theorem coeFn_diffLp (u : MagneticFracDirichlet Ω s A) :
    u.diffLp =ᵐ[(volume : Measure E).prod (volume : Measure E)] magneticDiffFun s A u.toLp :=
  u.memLp_diff.coeFn_toLp

private theorem magneticDiffFun_ae_eq {f g : E → ℂ} (h : f =ᵐ[volume] g) :
    magneticDiffFun s A f =ᵐ[(volume : Measure E).prod (volume : Measure E)]
      magneticDiffFun s A g := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
    (ν := (volume : Measure E))).ae_eq_comp h
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
    (ν := (volume : Measure E))).ae_eq_comp h
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [Function.comp_apply] at hp1 hp2; simp only [magneticDiffFun_def, hp1, hp2]

/-- Zero element of `MagneticFracDirichlet Ω s A`. -/
instance : Zero (MagneticFracDirichlet Ω s A) where
  zero := ⟨0, (Lp.coeFn_zero ℂ 2 (volume : Measure E)).mono fun _ hx _ ↦ hx, by
    have hz : magneticDiffFun s A (0 : E → ℂ) = 0 := by ext p; simp [magneticDiffFun_def]
    exact (hz ▸ MemLp.zero).ae_eq
      (magneticDiffFun_ae_eq (Lp.coeFn_zero ℂ 2 (volume : Measure E))).symm⟩

/-- Addition on `MagneticFracDirichlet Ω s A`. -/
instance : Add (MagneticFracDirichlet Ω s A) where
  add u v := ⟨u.toLp + v.toLp, by
    filter_upwards [Lp.coeFn_add u.toLp v.toLp, u.ae_zero_outside, v.ae_zero_outside]
      with x hadd hu hv hxΩ
    rw [hadd, Pi.add_apply, hu hxΩ, hv hxΩ, add_zero], by
    refine (u.memLp_diff.add v.memLp_diff).ae_eq ?_
    filter_upwards [magneticDiffFun_ae_eq (Lp.coeFn_add u.toLp v.toLp)] with p hp
    rw [Pi.add_apply, hp]; simp only [magneticDiffFun_def, Pi.add_apply, mul_add]; ring⟩

section SMul

variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
  [IsScalarTower 𝕜 ℂ ℂ] [SMulCommClass 𝕜 ℂ ℂ]

/-- Scalar multiplication on `MagneticFracDirichlet Ω s A` (covering both `ℝ` and `ℂ`). -/
instance instSMul : SMul 𝕜 (MagneticFracDirichlet Ω s A) where
  smul c u := ⟨c • u.toLp, by
    filter_upwards [Lp.coeFn_smul c u.toLp, u.ae_zero_outside] with x hsmul hu hxΩ
    rw [hsmul, Pi.smul_apply, hu hxΩ, smul_zero], by
    refine (u.memLp_diff.const_smul c).ae_eq ?_
    filter_upwards [magneticDiffFun_ae_eq (Lp.coeFn_smul c u.toLp)] with p hp
    rw [Pi.smul_apply, hp, magneticDiffFun_const_smul]⟩

@[simp] theorem toLp_smul (c : 𝕜) (u : MagneticFracDirichlet Ω s A) : (c • u).toLp = c • u.toLp :=
  rfl

@[simp] theorem diffLp_smul (c : 𝕜) (u : MagneticFracDirichlet Ω s A) :
    (c • u).diffLp = c • u.diffLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_diffLp (c • u), coeFn_diffLp u,
    magneticDiffFun_ae_eq (Lp.coeFn_smul c u.toLp), Lp.coeFn_smul c u.diffLp] with p h1 h2 h3 h4
  rw [h1, toLp_smul, h3, magneticDiffFun_const_smul, h4, Pi.smul_apply, h2]

end SMul

/-- Negation on `MagneticFracDirichlet Ω s A`. -/
instance : Neg (MagneticFracDirichlet Ω s A) where
  neg u := ⟨-u.toLp,
    neg_one_smul ℝ u.toLp ▸ ((-1 : ℝ) • u).ae_zero_outside,
    neg_one_smul ℝ u.toLp ▸ ((-1 : ℝ) • u).memLp_diff⟩

/-- Subtraction on `MagneticFracDirichlet Ω s A`. -/
instance : Sub (MagneticFracDirichlet Ω s A) where
  sub u v := ⟨u.toLp - v.toLp,
    (sub_eq_add_neg u.toLp v.toLp).symm ▸ (u + -v).ae_zero_outside,
    (sub_eq_add_neg u.toLp v.toLp).symm ▸ (u + -v).memLp_diff⟩

/-- Natural scalar multiplication on `MagneticFracDirichlet Ω s A`. -/
instance : SMul ℕ (MagneticFracDirichlet Ω s A) where
  smul n u := ⟨n • u.toLp,
    Nat.cast_smul_eq_nsmul ℝ n u.toLp ▸ ((n : ℝ) • u).ae_zero_outside,
    Nat.cast_smul_eq_nsmul ℝ n u.toLp ▸ ((n : ℝ) • u).memLp_diff⟩

/-- Integer scalar multiplication on `MagneticFracDirichlet Ω s A`. -/
instance : SMul ℤ (MagneticFracDirichlet Ω s A) where
  smul n u := ⟨n • u.toLp,
    Int.cast_smul_eq_zsmul ℝ n u.toLp ▸ ((n : ℝ) • u).ae_zero_outside,
    Int.cast_smul_eq_zsmul ℝ n u.toLp ▸ ((n : ℝ) • u).memLp_diff⟩

@[simp] theorem toLp_zero : (0 : MagneticFracDirichlet Ω s A).toLp = 0 := rfl

@[simp] theorem toLp_add (u v : MagneticFracDirichlet Ω s A) : (u + v).toLp = u.toLp + v.toLp := rfl

@[simp] theorem toLp_neg (u : MagneticFracDirichlet Ω s A) : (-u).toLp = -u.toLp := rfl

@[simp] theorem toLp_sub (u v : MagneticFracDirichlet Ω s A) : (u - v).toLp = u.toLp - v.toLp := rfl

/-- Additive commutative group structure on `MagneticFracDirichlet Ω s A`. -/
instance instAddCommGroup : AddCommGroup (MagneticFracDirichlet Ω s A) :=
  fast_instance% toLp_injective.addCommGroup _ toLp_zero toLp_add toLp_neg toLp_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `MagneticFracDirichlet Ω s A` over any normed scalar ring acting boundedly
and centrally on `ℂ` (in particular `ℝ` and `ℂ`). -/
instance instModule {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] [SMulCommClass 𝕜 ℂ ℂ] : Module 𝕜 (MagneticFracDirichlet Ω s A) :=
  fast_instance% toLp_injective.module 𝕜
    { toFun := toLp, map_zero' := toLp_zero, map_add' := toLp_add } toLp_smul

/-- Scalar tower compatibility (in particular `IsScalarTower ℝ ℂ`) on
`MagneticFracDirichlet Ω s A`. -/
instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedRing 𝕜] [NormedRing 𝕜']
    [Module 𝕜 ℂ] [Module 𝕜' ℂ] [IsBoundedSMul 𝕜 ℂ] [IsBoundedSMul 𝕜' ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] [SMulCommClass 𝕜 ℂ ℂ]
    [IsScalarTower 𝕜' ℂ ℂ] [SMulCommClass 𝕜' ℂ ℂ]
    [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' ℂ] :
    IsScalarTower 𝕜 𝕜' (MagneticFracDirichlet Ω s A) where
  smul_assoc r c u := toLp_injective (smul_assoc r c u.toLp)

@[simp] theorem diffLp_zero : (0 : MagneticFracDirichlet Ω s A).diffLp = 0 := by
  rw [← zero_smul ℝ (0 : MagneticFracDirichlet Ω s A), diffLp_smul, zero_smul]

@[simp] theorem diffLp_add (u v : MagneticFracDirichlet Ω s A) :
    (u + v).diffLp = u.diffLp + v.diffLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_diffLp (u + v), coeFn_diffLp u, coeFn_diffLp v,
    magneticDiffFun_ae_eq (Lp.coeFn_add u.toLp v.toLp),
    Lp.coeFn_add u.diffLp v.diffLp] with p h1 h2 h3 h4 h5
  rw [h1, toLp_add, h4, h5, Pi.add_apply, h2, h3]
  simp only [magneticDiffFun_def, Pi.add_apply, mul_add]; ring

@[simp] theorem diffLp_neg (u : MagneticFracDirichlet Ω s A) : (-u).diffLp = -u.diffLp := by
  rw [← neg_one_smul ℝ u, diffLp_smul, neg_one_smul]

@[simp] theorem diffLp_sub (u v : MagneticFracDirichlet Ω s A) :
    (u - v).diffLp = u.diffLp - v.diffLp := by
  rw [sub_eq_add_neg, diffLp_add, diffLp_neg, ← sub_eq_add_neg]

/-- Restriction of `u : MagneticFracDirichlet Ω s A` to `L²(Ω; ℂ)`. -/
def restrictL2 (u : MagneticFracDirichlet Ω s A) : Lp ℂ 2 ((volume : Measure E).restrict Ω) :=
  ((Lp.memLp u.toLp).restrict Ω).toLp u.toLp

/-- Definitional formula for `MagneticFracDirichlet.restrictL2`. -/
theorem restrictL2_def (u : MagneticFracDirichlet Ω s A) :
    u.restrictL2 = ((Lp.memLp u.toLp).restrict Ω).toLp u.toLp := by rfl

/-- Almost-everywhere representative of `MagneticFracDirichlet.restrictL2` on `Ω`. -/
theorem coeFn_restrictL2 (u : MagneticFracDirichlet Ω s A) :
    u.restrictL2 =ᵐ[(volume : Measure E).restrict Ω] u.toLp :=
  ((Lp.memLp u.toLp).restrict Ω).coeFn_toLp

@[simp] theorem restrictL2_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] [SMulCommClass 𝕜 ℂ ℂ] (c : 𝕜) (u : MagneticFracDirichlet Ω s A) :
    (c • u).restrictL2 = c • u.restrictL2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restrictL2 (c • u), coeFn_restrictL2 u,
    ae_restrict_of_ae (Lp.coeFn_smul c u.toLp), Lp.coeFn_smul c u.restrictL2] with x h1 h2 h3 h4
  rw [h1, toLp_smul, h3, h4, Pi.smul_apply, Pi.smul_apply, h2]

@[simp] theorem restrictL2_zero : (0 : MagneticFracDirichlet Ω s A).restrictL2 = 0 := by
  rw [← zero_smul ℝ (0 : MagneticFracDirichlet Ω s A), restrictL2_smul, zero_smul]

@[simp] theorem restrictL2_add (u v : MagneticFracDirichlet Ω s A) :
    (u + v).restrictL2 = u.restrictL2 + v.restrictL2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restrictL2 (u + v), coeFn_restrictL2 u, coeFn_restrictL2 v,
    ae_restrict_of_ae (Lp.coeFn_add u.toLp v.toLp),
    Lp.coeFn_add u.restrictL2 v.restrictL2] with x h1 h2 h3 h4 h5
  rw [h1, toLp_add, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3]

@[simp] theorem restrictL2_neg (u : MagneticFracDirichlet Ω s A) :
    (-u).restrictL2 = -u.restrictL2 := by
  rw [← neg_one_smul ℝ u, restrictL2_smul, neg_one_smul]

@[simp] theorem restrictL2_sub (u v : MagneticFracDirichlet Ω s A) :
    (u - v).restrictL2 = u.restrictL2 - v.restrictL2 := by
  rw [sub_eq_add_neg, restrictL2_add, restrictL2_neg, ← sub_eq_add_neg]

/-- Because `u.toLp` vanishes almost everywhere outside `Ω`, restricting to `L²(Ω; ℂ)` preserves
the `L²` norm. -/
@[simp] theorem norm_restrictL2 (u : MagneticFracDirichlet Ω s A) : ‖u.restrictL2‖ = ‖u.toLp‖ := by
  have hind : Ω.indicator (u.toLp : E → ℂ) =ᵐ[volume] u.toLp := by
    filter_upwards [u.ae_zero_outside] with x hx
    by_cases hxΩ : x ∈ Ω
    · exact indicator_of_mem hxΩ _
    · rw [indicator_of_notMem hxΩ, hx hxΩ]
  have hmeas : AEStronglyMeasurable (Ω.indicator (u.toLp : E → ℂ)) volume :=
    (Lp.aestronglyMeasurable u.toLp).congr hind.symm
  have hsupp : Function.support (Ω.indicator (u.toLp : E → ℂ)) ⊆ Ω :=
    fun _ hx ↦ by_contra fun hxΩ ↦ hx (indicator_of_notMem hxΩ _)
  rw [restrictL2_def, Lp.norm_toLp, Lp.norm_def]; congr 1
  rw [← eLpNorm_congr_ae (ae_restrict_of_ae hind),
    eLpNorm_restrict_eq_of_support_subset hmeas hsupp, eLpNorm_congr_ae hind]

/-- Injectivity of the restricted `L²(Ω; ℂ)` projection `restrictL2`. -/
theorem restrictL2_injective : Function.Injective (restrictL2 (Ω := Ω) (s := s) (A := A)) := by
  intro u v h
  have hsub : ‖(u - v).toLp‖ = 0 := by
    rw [← norm_restrictL2, restrictL2_sub, h, sub_self, norm_zero]
  exact toLp_injective (sub_eq_zero.mp (norm_eq_zero.mp hsub))

end AlgebraicAndRestriction

/-! ### Part 2: Positive Definiteness, Real Inner Product Space, and Separability -/

section InnerProductAndSeparability

variable {Ω : Set E} {s : ℝ} {A : E → E}

private theorem ae_prod_ne [Nontrivial E] :
    ∀ᵐ p : E × E ∂((volume : Measure E).prod (volume : Measure E)), p.1 ≠ p.2 := by
  have h0 : ∀ᵐ h : E ∂(volume : Measure E), h ≠ 0 := by rw [ae_iff]; simp
  simpa [sub_ne_zero] using (quasiMeasurePreserving_sub (volume : Measure E) volume).ae h0

private theorem ofReal_norm_diffLp_sq_eq_lintegral (u : MagneticFracDirichlet Ω s A) :
    ENNReal.ofReal (‖u.diffLp‖ ^ 2) =
      ∫⁻ p : E × E,
        ‖u.toLp p.1 - magneticPhase A p.1 p.2 * u.toLp p.2‖ₑ ^ 2 /
          ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E)) := by
  have he : eLpNorm (magneticDiffFun s A u.toLp) 2
      ((volume : Measure E).prod (volume : Measure E)) ^ 2 =
      ∫⁻ p : E × E,
        ‖u.toLp p.1 - magneticPhase A p.1 p.2 * u.toLp p.2‖ₑ ^ 2 /
          ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E)) := by
    have he' := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero
      u.memLp_diff.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at he'
    rw [he']
    refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
    dsimp only
    by_cases hxy : x = y
    · subst hxy
      rw [magneticDiffFun_diag, eNorm_zero, zero_pow two_ne_zero,
        magneticPhase_self, one_mul, sub_self, eNorm_zero, zero_pow two_ne_zero, ENNReal.zero_div]
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hden_pos : 0 < ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos hpos _
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        norm_magneticDiffFun_sq s A u.toLp (p := (x, y)) hxy]
      dsimp only
      rw [← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hpos,
        ENNReal.eq_div_iff (ENNReal.ofReal_ne_zero_iff.mpr hden_pos) ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hden_pos.le, mul_div_cancel₀ _ hden_pos.ne',
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [diffLp_def, Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal u.memLp_diff.eLpNorm_ne_top, he]

/-- **Positive definiteness**: on any nontrivial finite-dimensional real inner product space `E`,
if `u : MagneticFracDirichlet Ω s A` has `u.diffLp = 0`, then `u = 0`. -/
theorem eq_zero_of_diffLp_eq_zero [Nontrivial E] {u : MagneticFracDirichlet Ω s A}
    (h : u.diffLp = 0) : u = 0 := by
  have hdiff0 : magneticDiffFun s A u.toLp =ᵐ[(volume : Measure E).prod (volume : Measure E)] 0 :=
    u.coeFn_diffLp.symm.trans
      (h ▸ Lp.coeFn_zero ℂ 2 ((volume : Measure E).prod (volume : Measure E)))
  set g : E → ℝ := fun x ↦ ‖u.toLp x‖
  have hg_meas : AEMeasurable g volume := (Lp.aestronglyMeasurable u.toLp).norm.aemeasurable
  set g₀ : E → ℝ := hg_meas.mk g
  have hg_ae : g =ᵐ[volume] g₀ := hg_meas.ae_eq_mk
  have hprod_eq : ∀ᵐ p : E × E ∂((volume : Measure E).prod (volume : Measure E)),
      g₀ p.1 = g₀ p.2 := by
    filter_upwards [hdiff0, ae_prod_ne (E := E),
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hg_ae,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hg_ae] with p hp0 hpne hp1 hp2
    simp only [Function.comp_apply, g] at hp1 hp2
    rw [← hp1, ← hp2]
    have hden_ne : (((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) / 2 + s) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpne)) _).ne'
    have hp0' : (u.toLp p.1 - magneticPhase A p.1 p.2 * u.toLp p.2) /
        (((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) / 2 + s) : ℝ) : ℂ)) = 0 := by
      simpa only [magneticDiffFun_def, Pi.zero_apply] using hp0
    rw [sub_eq_zero.mp ((div_eq_zero_iff.mp hp0').resolve_right hden_ne),
      norm_mul, norm_magneticPhase, one_mul]
  have hmeas_eq : MeasurableSet {p : E × E | g₀ p.1 = g₀ p.2} :=
    measurableSet_eq_fun (hg_meas.measurable_mk.comp measurable_fst)
      (hg_meas.measurable_mk.comp measurable_snd)
  obtain ⟨x₀, hx₀⟩ := ((Measure.ae_prod_iff_ae_ae hmeas_eq).mp hprod_eq).exists
  have hconst_lp : MemLp (fun _ : E ↦ g₀ x₀) 2 (volume : Measure E) :=
    (Lp.memLp u.toLp).norm.ae_eq (hg_ae.trans (hx₀.mono fun _ hy ↦ hy.symm))
  have hc0 : g₀ x₀ = 0 :=
    ((memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).mp hconst_lp).resolve_right
      (by simp [measure_univ_of_isAddLeftInvariant])
  have hu_ae0 : (u.toLp : E → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hg_ae, hx₀] with y hy1 hy2
    exact norm_eq_zero.mp (hy1.trans (hy2.symm.trans hc0))
  exact toLp_injective (Lp.ext (hu_ae0.trans (Lp.coeFn_zero ℂ 2 (volume : Measure E)).symm))

/-- Real Hilbert inner product core `⟪u, v⟫_ℝ = Re ⟪u.diffLp, v.diffLp⟫_ℂ` on
`MagneticFracDirichlet Ω s A` for nontrivial `E`. -/
abbrev innerCore [Nontrivial E] : InnerProductSpace.Core ℝ (MagneticFracDirichlet Ω s A) where
  inner u v := RCLike.re ⟪u.diffLp, v.diffLp⟫_ℂ
  conj_inner_symm u v := by
    simp only [conj_trivial, ← inner_conj_symm u.diffLp v.diffLp, RCLike.conj_re]
  re_inner_nonneg u := by simp only [RCLike.re_to_real, ← norm_sq_eq_re_inner]; positivity
  definite u hu := by
    have hsq : ‖u.diffLp‖ ^ 2 = 0 := by simpa only [← norm_sq_eq_re_inner] using hu
    exact eq_zero_of_diffLp_eq_zero (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  add_left u v w := by simp only [diffLp_add, inner_add_left, map_add]
  smul_left u v r := by
    simp only [diffLp_smul]
    have hs : r • u.diffLp = (r : ℂ) • u.diffLp := by
      simpa only [Complex.coe_algebraMap] using (algebraMap_smul ℂ r u.diffLp).symm
    rw [hs, inner_smul_left]
    simp only [conj_trivial, RCLike.re_to_complex, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- Normed additive commutative group structure on `MagneticFracDirichlet Ω s A`. -/
instance instNormedAddCommGroup [Nontrivial E] :
    NormedAddCommGroup (MagneticFracDirichlet Ω s A) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `MagneticFracDirichlet Ω s A`. -/
instance instInnerProductSpace [Nontrivial E] :
    InnerProductSpace ℝ (MagneticFracDirichlet Ω s A) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit formula for the real inner product on `MagneticFracDirichlet Ω s A`. -/
theorem inner_def [Nontrivial E] (u v : MagneticFracDirichlet Ω s A) :
    ⟪u, v⟫_ℝ = RCLike.re ⟪u.diffLp, v.diffLp⟫_ℂ := rfl

private theorem inner_diffLp_ae_eq [Nontrivial E] (u v : MagneticFracDirichlet Ω s A) :
    (fun p : E × E ↦ ⟪v.diffLp p, u.diffLp p⟫_ℂ) =ᵐ[(volume : Measure E).prod (volume : Measure E)]
      fun p : E × E ↦
        (u.toLp p.1 - magneticPhase A p.1 p.2 * u.toLp p.2) *
          starRingEnd ℂ (v.toLp p.1 - magneticPhase A p.1 p.2 * v.toLp p.2) /
          ((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ) := by
  filter_upwards [u.coeFn_diffLp, v.coeFn_diffLp, ae_prod_ne (E := E)] with p hu hv hpne
  have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpne)
  have hrpow : ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) / 2 + s) *
      ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) / 2 + s) =
      ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  rw [RCLike.inner_apply, hu, hv, magneticDiffFun_def, magneticDiffFun_def, map_div₀,
    Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul, hrpow]

/-- Integrability of the bilinear magnetic Gagliardo integrand on `E × E` for
`u, v : MagneticFracDirichlet Ω s A`. -/
theorem integrable_inner_integrand [Nontrivial E] (u v : MagneticFracDirichlet Ω s A) :
    Integrable (fun p : E × E ↦
      (u.toLp p.1 - magneticPhase A p.1 p.2 * u.toLp p.2) *
        starRingEnd ℂ (v.toLp p.1 - magneticPhase A p.1 p.2 * v.toLp p.2) /
        ((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ))
      ((volume : Measure E).prod (volume : Measure E)) :=
  (L2.integrable_inner v.diffLp u.diffLp).congr (inner_diffLp_ae_eq u v)

/-- Integral representation of the real inner product on `MagneticFracDirichlet Ω s A`. -/
theorem inner_eq_re_integral [Nontrivial E] (u v : MagneticFracDirichlet Ω s A) :
    ⟪u, v⟫_ℝ =
      RCLike.re (∫ p : E × E,
        (u.toLp p.1 - magneticPhase A p.1 p.2 * u.toLp p.2) *
          starRingEnd ℂ (v.toLp p.1 - magneticPhase A p.1 p.2 * v.toLp p.2) /
          ((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)
        ∂((volume : Measure E).prod (volume : Measure E))) := by
  rw [← integral_congr_ae (inner_diffLp_ae_eq u v), ← L2.inner_def, inner_def,
    ← inner_conj_symm u.diffLp v.diffLp, RCLike.conj_re]

/-- Squared norm identity: `‖u‖ ^ 2 = ‖u.diffLp‖ ^ 2`. -/
theorem norm_sq_eq_norm_diffLp_sq [Nontrivial E] (u : MagneticFracDirichlet Ω s A) :
    ‖u‖ ^ 2 = ‖u.diffLp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, ← norm_sq_eq_re_inner]

@[simp] theorem norm_eq_norm_diffLp [Nontrivial E] (u : MagneticFracDirichlet Ω s A) :
    ‖u‖ = ‖u.diffLp‖ :=
  (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg u.diffLp)).mp (norm_sq_eq_norm_diffLp_sq u)

/-- Extended-nonnegative-real double `lintegral` formula for `‖u‖ ^ 2`. -/
theorem ofReal_norm_sq_eq_lintegral [Nontrivial E] (u : MagneticFracDirichlet Ω s A) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ p : E × E,
        ‖u.toLp p.1 - magneticPhase A p.1 p.2 * u.toLp p.2‖ₑ ^ 2 /
          ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E)) := by
  rw [norm_sq_eq_norm_diffLp_sq, ofReal_norm_diffLp_sq_eq_lintegral]

/-- Canonical real-linear isometry `u ↦ u.diffLp` from `MagneticFracDirichlet Ω s A` into
`L²(E × E; ℂ)`. -/
def diffLinearIsometry [Nontrivial E] :
    MagneticFracDirichlet Ω s A →ₗᵢ[ℝ] Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)) where
  toFun := diffLp
  map_add' := diffLp_add
  map_smul' := diffLp_smul
  norm_map' u := (norm_eq_norm_diffLp u).symm

/-- Definitional formula for `MagneticFracDirichlet.diffLinearIsometry`. -/
theorem diffLinearIsometry_def [Nontrivial E] (u : MagneticFracDirichlet Ω s A) :
    diffLinearIsometry u = u.diffLp := by rfl

@[simp] theorem diffLinearIsometry_apply [Nontrivial E] (u : MagneticFracDirichlet Ω s A) :
    diffLinearIsometry u = u.diffLp := by rfl

/-- Second-countability of `MagneticFracDirichlet Ω s A` via the linear isometry into
`L²(E × E; ℂ)`. -/
instance instSecondCountableTopology [Nontrivial E] :
    SecondCountableTopology (MagneticFracDirichlet Ω s A) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  exact (diffLinearIsometry (Ω := Ω) (s := s)
    (A := A)).isometry.isUniformInducing.isInducing.secondCountableTopology

/-- Separability of `MagneticFracDirichlet Ω s A` for arbitrary `Ω`, `s`, and `A`. -/
instance instSeparableSpace [Nontrivial E] :
    TopologicalSpace.SeparableSpace (MagneticFracDirichlet Ω s A) :=
  inferInstance

end InnerProductAndSeparability

/-! ### Part 3: Fractional Diamagnetic Inequality and Magnetic Poincaré Inequality -/

section DiamagneticAndPoincare

private theorem gagliardoLIntegral_eq_lintegral_prod [Nontrivial E] (s : ℝ)
    (v : Lp ℝ 2 (volume : Measure E)) :
    RealFracSobolev.gagliardoLIntegral s v =
      ∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ‖v p.1 - v p.2‖ₑ ^ 2 ∂((volume : Measure E).prod (volume : Measure E)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hmeas_v : AEMeasurable v volume := (Lp.aestronglyMeasurable v).aemeasurable
  have hmeas_prod : AEMeasurable
      (fun p : E × E ↦ ‖p.1 - p.2‖ₑ ^ (-α) * ‖v p.1 - v p.2‖ₑ ^ 2)
      ((volume : Measure E).prod volume) :=
    ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const (-α)).aemeasurable.mul
      (((hmeas_v.comp_fst.sub hmeas_v.comp_snd).eNorm).pow_const 2)
  have hmeas_shear : AEMeasurable
      (Function.uncurry fun h x : E ↦ ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2)
      ((volume : Measure E).prod volume) := by
    have hm1 : AEMeasurable (fun q : E × E ↦ v (q.2 + q.1)) ((volume : Measure E).prod volume) :=
      hmeas_v.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_swap _ _)
    exact (measurable_fst.eNorm.pow_const (-α)).aemeasurable.mul
      (((hm1.sub hmeas_v.comp_snd).eNorm).pow_const 2)
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  calc RealFracSobolev.gagliardoLIntegral s v
      = ∫⁻ h : E, ∫⁻ x : E, ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2 := by
          rw [RealFracSobolev.gagliardoLIntegral_def]
          refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
          dsimp only; rw [← lintegral_const_mul' _ _ (by simp [eNorm_ne_zero.mpr hh])]
    _ = ∫⁻ x : E, ∫⁻ h : E, ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2 :=
          lintegral_lintegral_swap hmeas_shear
    _ = ∫⁻ x : E, ∫⁻ y : E, ‖x - y‖ₑ ^ (-α) * ‖v x - v y‖ₑ ^ 2 := by
          refine lintegral_congr fun x ↦ ?_
          rw [← lintegral_sub_right_eq_self (μ := (volume : Measure E))
            (fun h : E ↦ ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2) x]
          refine lintegral_congr fun y ↦ ?_
          rw [add_sub_cancel,
            show ‖y - x‖ₑ = ‖x - y‖ₑ by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev],
            show ‖v y - v x‖ₑ = ‖v x - v y‖ₑ by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]]
    _ = ∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ (-α) * ‖v p.1 - v p.2‖ₑ ^ 2
          ∂((volume : Measure E).prod (volume : Measure E)) := (lintegral_prod _ hmeas_prod).symm

section DiamagneticModulus

variable {Ω : Set E} {s : ℝ} {A : E → E}

/-- **Integrated fractional diamagnetic inequality**: for every `u : MagneticFracDirichlet Ω s A`
(without dimensional assumptions on `E`), the non-magnetic Gagliardo energy of `‖u.toLp‖` is at
most `ENNReal.ofReal (‖u.diffLp‖ ^ 2)`. -/
theorem gagliardoLIntegral_norm_toLp_le (u : MagneticFracDirichlet Ω s A) :
    RealFracSobolev.gagliardoLIntegral s ((Lp.memLp u.toLp).norm.toLp _) ≤
      ENNReal.ofReal (‖u.diffLp‖ ^ 2) := by
  set v : Lp ℝ 2 (volume : Measure E) := (Lp.memLp u.toLp).norm.toLp _
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero_inner : ∀ h : E, (∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2) = 0 := fun h ↦ by
      have hh : ∀ x : E, x + h = x := fun _ ↦ Subsingleton.elim _ _
      simp [hh]
    simp [RealFracSobolev.gagliardoLIntegral_def, hzero_inner]
  · rw [gagliardoLIntegral_eq_lintegral_prod s v, ofReal_norm_diffLp_sq_eq_lintegral u]
    have hv_ae : (v : E → ℝ) =ᵐ[volume] fun x ↦ ‖u.toLp x‖ := (Lp.memLp u.toLp).norm.coeFn_toLp
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hv_ae,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hv_ae,
      ae_prod_ne (E := E)] with p hp1 hp2 _
    simp only [Function.comp_apply] at hp1 hp2
    set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
    have hdiamag : ‖v p.1 - v p.2‖ₑ ≤ ‖u.toLp p.1 - magneticPhase A p.1 p.2 * u.toLp p.2‖ₑ := by
      rw [hp1, hp2, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal
        (abs_norm_sub_norm_le_norm_sub_magneticPhase A p.1 p.2 (u.toLp p.1) (u.toLp p.2))
    rw [div_eq_mul_inv, mul_comm _ (‖p.1 - p.2‖ₑ ^ α)⁻¹, ← ENNReal.rpow_neg]
    gcongr

private theorem mem_sobolev_norm_toLp (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : MagneticFracDirichlet Ω s A) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp ((Lp.memLp u.toLp).norm.toLp _))) := by
  set v : Lp ℝ 2 (volume : Measure E) := (Lp.memLp u.toLp).norm.toLp _
  rw [RealFracSobolev.memSobolev_iff_memLp_rpow_smul_fourier hs₀.le]
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp v)
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hs₀.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) = 0 := by
      ext ξ; simp [Subsingleton.elim ξ 0, Real.zero_rpow hs₀.ne']
    exact hzero ▸ MemLp.zero
  · have hgag := gagliardoLIntegral_norm_toLp_le u
    rw [RealFracSobolev.gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ v] at hgag
    have hc0 : RealFracSobolev.gagliardoConst E s ≠ 0 :=
      (RealFracSobolev.gagliardoConst_pos (E := E) s).ne'
    have hct : RealFracSobolev.gagliardoConst E s ≠ ⊤ :=
      RealFracSobolev.gagliardoConst_ne_top hs₀ hs₁
    have hfour_lt :
        (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) < ⊤ := by
      have hmul : (RealFracSobolev.gagliardoConst E s)⁻¹ *
          (RealFracSobolev.gagliardoConst E s *
            ∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) ≤
          (RealFracSobolev.gagliardoConst E s)⁻¹ * ENNReal.ofReal (‖u.diffLp‖ ^ 2) := by gcongr
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul] at hmul
      exact hmul.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr
        (RealFracSobolev.gagliardoConst_pos (E := E) s)) ENNReal.ofReal_lt_top)
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    have hpt : ∀ ξ : E, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
      rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
    simp_rw [hpt]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfour_lt.ne

/-- Pointwise modulus `|u|` of `u : MagneticFracDirichlet Ω s A` as an element of the non-magnetic
real fractional Sobolev space `PaperLib.RealFracSobolev E s` for `0 < s < 1`. -/
def absSobolev (hs₀ : 0 < s) (hs₁ : s < 1) (u : MagneticFracDirichlet Ω s A) :
    RealFracSobolev E s :=
  ⟨(Lp.memLp u.toLp).norm.toLp _, mem_sobolev_norm_toLp hs₀ hs₁ u⟩

/-- Underlying `L²(E; ℝ)` projection of `MagneticFracDirichlet.absSobolev`. -/
theorem absSobolev_toLp (hs₀ : 0 < s) (hs₁ : s < 1) (u : MagneticFracDirichlet Ω s A) :
    (u.absSobolev hs₀ hs₁).toLp = (Lp.memLp u.toLp).norm.toLp _ := by rfl

/-- The `L²(E; ℝ)` representative of `u.absSobolev hs₀ hs₁` agrees almost everywhere with
`x ↦ ‖u.toLp x‖`. -/
theorem absSobolev_toLp_ae (hs₀ : 0 < s) (hs₁ : s < 1) (u : MagneticFracDirichlet Ω s A) :
    (u.absSobolev hs₀ hs₁).toLp =ᵐ[volume] fun x ↦ ‖u.toLp x‖ :=
  (Lp.memLp u.toLp).norm.coeFn_toLp

@[simp] theorem norm_absSobolev_toLp (hs₀ : 0 < s) (hs₁ : s < 1) (u : MagneticFracDirichlet Ω s A) :
    ‖(u.absSobolev hs₀ hs₁).toLp‖ = ‖u.toLp‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [u.absSobolev_toLp_ae hs₀ hs₁] with x hx; simp [hx]

/-- `u.absSobolev hs₀ hs₁` belongs to `PaperLib.RealFracSobolev.zeroOutsideSubmodule E s Ω`. -/
theorem absSobolev_mem_zeroOutsideSubmodule (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : MagneticFracDirichlet Ω s A) :
    u.absSobolev hs₀ hs₁ ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω := by
  rw [RealFracSobolev.mem_zeroOutsideSubmodule_iff]
  filter_upwards [u.absSobolev_toLp_ae hs₀ hs₁, u.ae_zero_outside] with x hx h0 hxΩ
  rw [hx, h0 hxΩ, norm_zero]

/-- **Fourier--Gagliardo diamagnetic inequality**: for `[Nontrivial E]` and `0 < s < 1`,
`(gagliardoConst E s).toReal * (u.absSobolev hs₀ hs₁).fracSeminormSq ≤ ‖u‖ ^ 2`. -/
theorem mul_fracSeminormSq_absSobolev_le [Nontrivial E] (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : MagneticFracDirichlet Ω s A) :
    (RealFracSobolev.gagliardoConst E s).toReal *
      (u.absSobolev hs₀ hs₁).fracSeminormSq ≤ ‖u‖ ^ 2 := by
  have hle : RealFracSobolev.gagliardoConst E s *
      ENNReal.ofReal (u.absSobolev hs₀ hs₁).fracSeminormSq ≤ ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [← RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ (u.absSobolev hs₀ hs₁),
      norm_sq_eq_norm_diffLp_sq]
    exact gagliardoLIntegral_norm_toLp_le u
  rw [← ENNReal.ofReal_toReal (RealFracSobolev.gagliardoConst_ne_top hs₀ hs₁),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖u‖)).mp hle

end DiamagneticModulus

section ZeroPotentialBridge

variable {Ω : Set E} {s : ℝ}

private theorem norm_magneticDiffFun_ofReal_sq_ae [Nontrivial E] (w : RealFracSobolev E s) :
    (fun p : E × E ↦ ‖magneticDiffFun s (0 : E → E) (Complex.ofRealCLM.compLp w.toLp) p‖ ^ 2)
      =ᵐ[volume.prod volume]
      fun p : E × E ↦ (w.toLp p.1 - w.toLp p.2) ^ 2 /
        ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  have hc := Complex.ofRealCLM.coeFn_compLp w.toLp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hc,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hc, ae_prod_ne (E := E)] with p hp1 hp2 hpne
  simp only [Function.comp_apply, Complex.ofRealCLM_apply] at hp1 hp2
  rw [norm_magneticDiffFun_sq s (0 : E → E) _ hpne, hp1, hp2, magneticPhase_zero_pot, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Canonical zero-potential embedding of any real fractional Sobolev element
`w ∈ zeroOutsideSubmodule E s Ω` (`0 < s < 1`) into `MagneticFracDirichlet Ω s 0`. -/
def ofRealZeroOutside (hs₀ : 0 < s) (hs₁ : s < 1)
    {w : RealFracSobolev E s} (hw : w ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω) :
    MagneticFracDirichlet Ω s (0 : E → E) where
  toLp := Complex.ofRealCLM.compLp w.toLp
  ae_zero_outside := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp w.toLp,
      RealFracSobolev.mem_zeroOutsideSubmodule_iff.mp hw] with x hc hw0 hxΩ
    rw [hc, Complex.ofRealCLM_apply, hw0 hxΩ, Complex.ofReal_zero]
  memLp_diff := by
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · have h0 : magneticDiffFun s (0 : E → E) (Complex.ofRealCLM.compLp w.toLp) = 0 := by
        ext p; rw [show p = (p.1, p.1) from Subsingleton.elim p (p.1, p.1), magneticDiffFun_diag]
        rfl
      exact h0 ▸ MemLp.zero
    · exact (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_magneticDiffFun s
        aestronglyMeasurable_zero (Lp.aestronglyMeasurable _))).mpr
        ((FractionalSobolev.integrable_gagliardo_sq hs₀ hs₁ w).congr
          (norm_magneticDiffFun_ofReal_sq_ae w).symm)

@[simp] theorem ofRealZeroOutside_toLp (hs₀ : 0 < s) (hs₁ : s < 1)
    {w : RealFracSobolev E s} (hw : w ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω) :
    (ofRealZeroOutside hs₀ hs₁ hw).toLp = Complex.ofRealCLM.compLp w.toLp := by rfl

/-- `L²` norm preservation for `ofRealZeroOutside`. -/
theorem norm_ofRealZeroOutside_toLp (hs₀ : 0 < s) (hs₁ : s < 1)
    {w : RealFracSobolev E s} (hw : w ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω) :
    ‖(ofRealZeroOutside hs₀ hs₁ hw).toLp‖ = ‖w.toLp‖ := by
  rw [ofRealZeroOutside_toLp, Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp w.toLp] with x hx; simp [hx]

/-- Squared zero-potential Dirichlet norm of `ofRealZeroOutside hs₀ hs₁ hw`:
`‖ofRealZeroOutside hs₀ hs₁ hw‖ ^ 2 = (gagliardoConst E s).toReal * w.fracSeminormSq`. -/
theorem norm_sq_ofRealZeroOutside [Nontrivial E] (hs₀ : 0 < s) (hs₁ : s < 1)
    {w : RealFracSobolev E s} (hw : w ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω) :
    ‖ofRealZeroOutside hs₀ hs₁ hw‖ ^ 2 =
      (RealFracSobolev.gagliardoConst E s).toReal * w.fracSeminormSq := by
  set u := ofRealZeroOutside hs₀ hs₁ hw
  rw [norm_sq_eq_norm_diffLp_sq, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ p : E × E, ⟪u.diffLp p, u.diffLp p⟫_ℂ ∂(volume.prod volume)) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u.diffLp u.diffLp),
    ← FractionalSobolev.integral_gagliardo_sq_eq hs₀ hs₁ w]
  refine integral_congr_ae ?_
  filter_upwards [u.coeFn_diffLp, norm_magneticDiffFun_ofReal_sq_ae w] with p h1 h2
  simp [Complex.reCLM_apply, ← Complex.ofReal_pow, h1, u, h2]

/-- Pointwise modulus `|u|` of `u : MagneticFracDirichlet Ω s A` viewed directly as an element of
the non-magnetic Dirichlet space `MagneticFracDirichlet Ω s 0` (`0 < s < 1`). -/
def absDirichlet {A : E → E} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : MagneticFracDirichlet Ω s A) : MagneticFracDirichlet Ω s (0 : E → E) :=
  ofRealZeroOutside hs₀ hs₁ (u.absSobolev_mem_zeroOutsideSubmodule hs₀ hs₁)

/-- Definitional formula for `MagneticFracDirichlet.absDirichlet`. -/
theorem absDirichlet_def {A : E → E} (hs₀ : 0 < s) (hs₁ : s < 1) (u : MagneticFracDirichlet Ω s A) :
    u.absDirichlet hs₀ hs₁ =
      ofRealZeroOutside hs₀ hs₁ (u.absSobolev_mem_zeroOutsideSubmodule hs₀ hs₁) := by rfl

@[simp] theorem norm_absDirichlet_toLp {A : E → E} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : MagneticFracDirichlet Ω s A) : ‖(u.absDirichlet hs₀ hs₁).toLp‖ = ‖u.toLp‖ := by
  rw [absDirichlet_def, norm_ofRealZeroOutside_toLp, norm_absSobolev_toLp]

/-- Diamagnetic norm contraction into `MagneticFracDirichlet Ω s 0`:
`‖u.absDirichlet hs₀ hs₁‖ ≤ ‖u‖`. -/
theorem norm_absDirichlet_le [Nontrivial E] {A : E → E} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : MagneticFracDirichlet Ω s A) : ‖u.absDirichlet hs₀ hs₁‖ ≤ ‖u‖ :=
  le_of_sq_le_sq
    ((norm_sq_ofRealZeroOutside hs₀ hs₁ _).trans_le (u.mul_fracSeminormSq_absSobolev_le hs₀ hs₁))
    (norm_nonneg u)

/-- Non-vacuity witness: on every nonempty open set `Ω ⊆ E` and for every `0 < s < 1`,
`MagneticFracDirichlet Ω s 0` contains a nonzero element. -/
theorem exists_nonzero_zeroPot (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : MagneticFracDirichlet Ω s (0 : E → E), u ≠ 0 := by
  obtain ⟨w, hw_mem, hw_ne⟩ :=
    RealFracSobolev.exists_nonzero_mem_zeroOutsideSubmodule (s := s) hΩ hne
  refine ⟨ofRealZeroOutside hs₀ hs₁ hw_mem, fun h0 ↦ hw_ne ?_⟩
  have hn : ‖w.toLp‖ = 0 := by
    rw [← norm_ofRealZeroOutside_toLp hs₀ hs₁ hw_mem, h0, toLp_zero, norm_zero]
  exact RealFracSobolev.toLp_injective (norm_eq_zero.mp hn)

end ZeroPotentialBridge

/-- **Unconditional fractional magnetic Poincaré inequality on bounded sets**: for nontrivial `E`,
`0 < s < 1`, and bounded `Ω ⊆ E`, there exists `C > 0` *independent of the magnetic vector
potential `A`* such that `‖u.toLp‖ ^ 2 ≤ C * ‖u‖ ^ 2` for all `A : E → E` and all
`u : MagneticFracDirichlet Ω s A`. -/
theorem exists_norm_toLp_sq_le_norm_sq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : E → E, ∀ u : MagneticFracDirichlet Ω s A,
      ‖u.toLp‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ :=
    FractionalSobolev.exists_toLp_norm_sq_le_gagliardoLIntegral_of_isBounded hs₀ hs₁ hΩ
  refine ⟨C, hC_pos, fun A u ↦ ?_⟩
  have h1 := hC (u.absSobolev hs₀ hs₁) (u.absSobolev_mem_zeroOutsideSubmodule hs₀ hs₁)
  rw [norm_absSobolev_toLp] at h1
  have h2 : ENNReal.ofReal (‖u.toLp‖ ^ 2) ≤ ENNReal.ofReal (C * ‖u‖ ^ 2) :=
    (h1.trans (mul_le_mul_of_nonneg_left (gagliardoLIntegral_norm_toLp_le u) zero_le)).trans_eq
      (by rw [← norm_sq_eq_norm_diffLp_sq, ← ENNReal.ofReal_mul hC_pos.le])
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (sq_nonneg ‖u‖))).mp h2

/-- Continuous real-linear embedding `MagneticFracDirichlet Ω s A →L[ℝ] L²(E; ℂ)` when `E` is
nontrivial, `0 < s < 1`, and `Ω` is bounded. -/
def toLpCLM [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {A : E → E} :
    MagneticFracDirichlet Ω s A →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  let hspec := exists_norm_toLp_sq_le_norm_sq hs₀ hs₁ hΩ
  LinearMap.mkContinuous
    { toFun := toLp (Ω := Ω) (s := s) (A := A), map_add' := toLp_add, map_smul' := toLp_smul }
    (Real.sqrt hspec.choose) fun u ↦ le_of_sq_le_sq
      (by rw [mul_pow, Real.sq_sqrt hspec.choose_spec.1.le]; exact hspec.choose_spec.2 A u)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))

/-- Definitional evaluation formula for `MagneticFracDirichlet.toLpCLM`. -/
theorem toLpCLM_def [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {A : E → E}
    (u : MagneticFracDirichlet Ω s A) : toLpCLM hs₀ hs₁ hΩ u = u.toLp := by rfl

@[simp] theorem toLpCLM_apply [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {A : E → E}
    (u : MagneticFracDirichlet Ω s A) : toLpCLM hs₀ hs₁ hΩ u = u.toLp := by rfl

/-- Continuous real-linear restricted `L²(Ω; ℂ)` embedding
`MagneticFracDirichlet Ω s A →L[ℝ] L²(Ω; ℂ)` when `E` is nontrivial, `0 < s < 1`, and `Ω` is
bounded. -/
def restrictL2CLM [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {A : E → E} :
    MagneticFracDirichlet Ω s A →L[ℝ] Lp ℂ 2 ((volume : Measure E).restrict Ω) :=
  let hspec := exists_norm_toLp_sq_le_norm_sq hs₀ hs₁ hΩ
  LinearMap.mkContinuous
    { toFun := restrictL2 (Ω := Ω) (s := s) (A := A)
      map_add' := restrictL2_add
      map_smul' := restrictL2_smul }
    (Real.sqrt hspec.choose) fun u ↦ by
      change ‖u.restrictL2‖ ≤ _; rw [norm_restrictL2]
      exact le_of_sq_le_sq
        (by rw [mul_pow, Real.sq_sqrt hspec.choose_spec.1.le]; exact hspec.choose_spec.2 A u)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))

/-- Definitional evaluation formula for `MagneticFracDirichlet.restrictL2CLM`. -/
theorem restrictL2CLM_def [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {A : E → E}
    (u : MagneticFracDirichlet Ω s A) : restrictL2CLM hs₀ hs₁ hΩ u = u.restrictL2 := by rfl

@[simp] theorem restrictL2CLM_apply [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {A : E → E}
    (u : MagneticFracDirichlet Ω s A) : restrictL2CLM hs₀ hs₁ hΩ u = u.restrictL2 := by rfl

end DiamagneticAndPoincare

/-! ### Part 4: Hilbert Completeness and Weak Sequential Compactness -/

section CompletenessAndWeakCompactness

/-- **Hilbert completeness**: when `E` is nontrivial, `0 < s < 1`, and `Ω ⊆ E` is bounded,
`MagneticFracDirichlet Ω s A` is a complete real Hilbert space for any potential `A : E → E`. -/
theorem completeSpace_of_isBounded [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (A : E → E) :
    CompleteSpace (MagneticFracDirichlet Ω s A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let ι := toLpCLM (A := A) hs₀ hs₁ hΩ
  let δ := diffLinearIsometry (Ω := Ω) (s := s) (A := A)
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete (ι.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨D, hD⟩ := cauchySeq_tendsto_of_complete (δ.isometry.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨φ, hφ, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hU).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hD.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  let τ : ℕ → ℕ := φ ∘ ψ
  have hU_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ (u (τ k)).toLp x) atTop (𝓝 (U x)) :=
    hφ_ae.mono fun _ hx ↦ hx.comp hψ.tendsto_atTop
  have hU_zero : ∀ᵐ x ∂volume, x ∉ Ω → U x = 0 := by
    filter_upwards [hU_ae, ae_all_iff.mpr fun k ↦ (u (τ k)).ae_zero_outside]
      with x hx_lim hx_zero hxΩ
    exact tendsto_nhds_unique hx_lim (tendsto_const_nhds.congr fun k ↦ (hx_zero k hxΩ).symm)
  have hD_eq : (D : E × E → ℂ) =ᵐ[volume.prod volume] magneticDiffFun s A U := by
    filter_upwards [hψ_ae, ae_all_iff.mpr fun k ↦ (u (τ k)).coeFn_diffLp,
      Measure.quasiMeasurePreserving_fst.ae hU_ae,
      Measure.quasiMeasurePreserving_snd.ae hU_ae] with p hp_D hp_eq hp_1 hp_2
    exact tendsto_nhds_unique hp_D (by
      rw [magneticDiffFun_def]
      exact ((hp_1.sub (hp_2.const_mul (magneticPhase A p.1 p.2))).div_const _).congr
        fun k ↦ by rw [← magneticDiffFun_def]; exact (hp_eq k).symm)
  let u₀ : MagneticFracDirichlet Ω s A := ⟨U, hU_zero, (Lp.memLp D).ae_eq hD_eq⟩
  have hu₀_diff : u₀.diffLp = D := Lp.ext (u₀.coeFn_diffLp.trans hD_eq.symm)
  refine ⟨u₀, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hnorm_eq : (fun k ↦ ‖u k - u₀‖) = fun k ↦ ‖(u k).diffLp - D‖ := by
    ext k; rw [norm_eq_norm_diffLp, diffLp_sub, hu₀_diff]
  exact hnorm_eq ▸ tendsto_iff_norm_sub_tendsto_zero.mp hD

/-- Typeclass instance witnessing Hilbert completeness of `MagneticFracDirichlet Ω s A` under
`[Nontrivial E]`, `[Fact (0 < s)]`, `[Fact (s < 1)]`, and `[Fact (Bornology.IsBounded Ω)]`. -/
instance instCompleteSpace [Nontrivial E] {Ω : Set E} {s : ℝ} {A : E → E}
    [Fact (0 < s)] [Fact (s < 1)] [Fact (Bornology.IsBounded Ω)] :
    CompleteSpace (MagneticFracDirichlet Ω s A) :=
  completeSpace_of_isBounded Fact.out Fact.out Fact.out A

section WeakLowerSemicontinuity

variable [Nontrivial E] {Ω : Set E} {s : ℝ} {A : E → E}
  {u : ℕ → MagneticFracDirichlet Ω s A} {v : MagneticFracDirichlet Ω s A}

/-- **Weak norm lower semicontinuity (uniform bound form)**: if `⟪w, u k⟫_ℝ → ⟪w, v⟫_ℝ` for all
`w : MagneticFracDirichlet Ω s A` and `‖u k‖ ≤ M` for all `k`, then `‖v‖ ≤ M`. -/
theorem norm_le_of_tendsto_inner {M : ℝ}
    (h : ∀ w : MagneticFracDirichlet Ω s A, Tendsto (fun k ↦ ⟪w, u k⟫_ℝ) atTop (𝓝 ⟪w, v⟫_ℝ))
    (hM : ∀ k, ‖u k‖ ≤ M) : ‖v‖ ≤ M := by
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact (norm_nonneg (u 0)).trans (hM 0)
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hlim : Tendsto (fun k ↦ ⟪v, u k⟫_ℝ) atTop (𝓝 (‖v‖ ^ 2)) := by
      simpa only [real_inner_self_eq_norm_sq] using h v
    have hbd : ∀ k : ℕ, ⟪v, u k⟫_ℝ ≤ ‖v‖ * M := fun k ↦
      (le_abs_self _).trans ((abs_real_inner_le_norm v (u k)).trans
        (mul_le_mul_of_nonneg_left (hM k) hv_pos.le))
    have hsq : ‖v‖ * ‖v‖ ≤ ‖v‖ * M := by simpa only [sq] using le_of_tendsto' hlim hbd
    exact le_of_mul_le_mul_left hsq hv_pos

/-- If `⟪w, u k⟫_ℝ → ⟪w, v⟫_ℝ` for all `w` and `v ≠ 0`, then eventually `‖v‖ / 2 ≤ ‖u k‖`. -/
theorem eventually_half_norm_le_of_tendsto_inner
    (h : ∀ w : MagneticFracDirichlet Ω s A, Tendsto (fun k ↦ ⟪w, u k⟫_ℝ) atTop (𝓝 ⟪w, v⟫_ℝ))
    (hv : v ≠ 0) : ∀ᶠ k in atTop, ‖v‖ / 2 ≤ ‖u k‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlim : Tendsto (fun k ↦ ⟪v, u k⟫_ℝ) atTop (𝓝 (‖v‖ ^ 2)) := by
    simpa only [real_inner_self_eq_norm_sq] using h v
  filter_upwards [hlim.eventually (Ioi_mem_nhds (by nlinarith : ‖v‖ * (‖v‖ / 2) < ‖v‖ ^ 2))]
    with k hk
  exact le_of_mul_le_mul_left
    ((mem_Ioi.mp hk).le.trans ((le_abs_self _).trans (abs_real_inner_le_norm v (u k)))) hv_pos

/-- **Weak sequential `liminf` norm lower semicontinuity**: if `⟪w, u k⟫_ℝ → ⟪w, v⟫_ℝ` for all `w`
and `{u k}` is norm-bounded, then `‖v‖ ≤ liminf (fun k ↦ ‖u k‖) atTop`. -/
theorem norm_le_liminf_of_tendsto_inner
    (h : ∀ w : MagneticFracDirichlet Ω s A, Tendsto (fun k ↦ ⟪w, u k⟫_ℝ) atTop (𝓝 ⟪w, v⟫_ℝ))
    (hbdd : ∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) :
    ‖v‖ ≤ liminf (fun k ↦ ‖u k‖) atTop := by
  obtain ⟨M, hM⟩ := hbdd
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖u k‖) :=
    IsCoboundedUnder.of_frequently_le (a := M) (Frequently.of_forall hM)
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact le_liminf_of_le hcobdd (.of_forall fun k ↦ norm_nonneg (u k))
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hlim : Tendsto (fun k ↦ ⟪v, u k⟫_ℝ) atTop (𝓝 (‖v‖ ^ 2)) := by
      simpa only [real_inner_self_eq_norm_sq] using h v
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ k in atTop, ‖v‖ - ε ≤ ‖u k‖ := by
      filter_upwards [hlim.eventually (Ioi_mem_nhds (by nlinarith : ‖v‖ * (‖v‖ - ε) < ‖v‖ ^ 2))]
        with k hk
      exact le_of_mul_le_mul_left
        ((mem_Ioi.mp hk).le.trans ((le_abs_self _).trans (abs_real_inner_le_norm v (u k)))) hv_pos
    linarith [le_liminf_of_le hcobdd hev]

end WeakLowerSemicontinuity

/-- **Weak sequential compactness of `MagneticFracDirichlet Ω s A`**: when `E` is nontrivial,
`0 < s < 1`, and `Ω ⊆ E` is bounded, every sequence `{u k}` satisfying `‖u k‖ ≤ M` admits a
strictly increasing subsequence `φ` and a limit `v` with `‖v‖ ≤ M` such that `u (φ k) ⇀ v` in
`WeakSpace ℝ (MagneticFracDirichlet Ω s A)` and `⟪w, u (φ k)⟫_ℝ → ⟪w, v⟫_ℝ` for every `w`. -/
theorem exists_weak_tendsto_subseq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {A : E → E}
    {u : ℕ → MagneticFracDirichlet Ω s A} {M : ℝ} (hM : ∀ k, ‖u k‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : MagneticFracDirichlet Ω s A,
      ‖v‖ ≤ M ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (MagneticFracDirichlet Ω s A) (u (φ k)))
        atTop (𝓝 (toWeakSpace ℝ (MagneticFracDirichlet Ω s A) v)) ∧
      ∀ w : MagneticFracDirichlet Ω s A,
        Tendsto (fun k ↦ ⟪w, u (φ k)⟫_ℝ) atTop (𝓝 ⟪w, v⟫_ℝ) := by
  let : Fact (0 < s) := ⟨hs₀⟩
  let : Fact (s < 1) := ⟨hs₁⟩
  let : Fact (Bornology.IsBounded Ω) := ⟨hΩ⟩
  have hcmp : IsCompact (toWeakSpace ℝ (MagneticFracDirichlet Ω s A) ''
      closedBall (0 : MagneticFracDirichlet Ω s A) M) :=
    isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_innerProductSpace 0 M
  obtain ⟨_, ⟨v, hv_ball, rfl⟩, φ, hφ, hlim⟩ := isSeqCompact_toWeakSpace_of_isCompact hcmp
    (x := fun k ↦ toWeakSpace ℝ (MagneticFracDirichlet Ω s A) (u k))
    (fun k ↦ ⟨u k, mem_closedBall_zero_iff.mpr (hM k), rfl⟩)
  refine ⟨φ, hφ, v, mem_closedBall_zero_iff.mp hv_ball, hlim, fun w ↦ ?_⟩
  simpa only [innerSL_apply_apply] using
    (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (innerSL ℝ w)

end CompletenessAndWeakCompactness

end MagneticFracDirichlet

end PaperLib.MagneticSobolev
