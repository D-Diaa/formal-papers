/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.TorusSmooth
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.NoncommProd
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial

/-!
# Equivalent Fréchet seminorm families on smooth functions on the torus

This module develops multi-index partial derivatives `UnitAddTorus.partialDeriv β` and the three
standard defining families of Fréchet seminorms on the canonical carrier
`SchwartzBruhat.SmoothTorus d` (aliased as `UnitAddTorus.SmoothTorus d`) for the space
`C^∞(𝕋^d)` of smooth complex-valued functions on the `d`-dimensional unit torus
`UnitAddTorus d = (ℝ / ℤ)^d` (`[Fintype d]`):

* the `C^∞` uniform derivative seminorms `UnitAddTorus.supDerivSeminorm d β`,
* the `L^p` derivative seminorms `UnitAddTorus.lpDerivSeminorm d p β` for `1 ≤ p ≤ ∞`, and
* the `L^2` Sobolev seminorms `UnitAddTorus.sobolevSeminorm d s` (`s : ℕ`) defined in Fourier
  coordinates by `‖f‖_{H^s} = (∑_{ξ ∈ ℤ^d} (1 + ∑_i ξ_i^2)^s |f̂(ξ)|^2)^{1/2}`.

The central results are the Sobolev supremum inequality
`UnitAddTorus.exists_sup_le_sobolevSeminorm` (valid whenever `Fintype.card d < 2 * s`), the
reverse bound of `sobolevSeminorm` by `L^1` derivative seminorms
`UnitAddTorus.exists_sobolevSeminorm_le_lpDerivSeminorm_one`, and the equivalence of all three
seminorm families with the canonical Fréchet topology of `SchwartzBruhat.SmoothTorus d`
(`UnitAddTorus.withSeminorms_supDerivSeminorm`, `UnitAddTorus.withSeminorms_lpDerivSeminorm`,
`UnitAddTorus.withSeminorms_sobolevSeminorm`) as well as the resulting characterizations of von
Neumann bounded subsets.

## Main declarations

* `UnitAddTorus.SmoothTorus`: alias for the canonical Fréchet carrier
  `SchwartzBruhat.SmoothTorus` of smooth functions `C^∞(𝕋^d)`.
* `UnitAddTorus.coordDeriv` and `UnitAddTorus.partialDeriv`: coordinate and multi-index partial
  derivative operators on `SmoothTorus d`.
* `UnitAddTorus.supDerivSeminorm`, `UnitAddTorus.lpDerivSeminorm`,
  `UnitAddTorus.sobolevSeminorm`: the `C^∞`, `L^p`, and `L^2`-Sobolev seminorm families.
* `UnitAddTorus.exists_sup_le_sobolevSeminorm`: Sobolev inequality bounding `‖f z‖` by
  `C * sobolevSeminorm d s f` for `Fintype.card d < 2 * s`.
* `UnitAddTorus.exists_sobolevSeminorm_le_lpDerivSeminorm_one`: reverse bound controlling
  `sobolevSeminorm d s` by finitely many `L^1`-derivative seminorms.
* `UnitAddTorus.withSeminorms_supDerivSeminorm`, `UnitAddTorus.withSeminorms_lpDerivSeminorm`,
  `UnitAddTorus.withSeminorms_sobolevSeminorm`: equivalence of the three seminorm families with
  the canonical Fréchet topology on `SchwartzBruhat.SmoothTorus d`.
* `UnitAddTorus.isVonNBounded_iff_lpDerivSeminorm_bddAbove` and
  `UnitAddTorus.isVonNBounded_iff_sobolevSeminorm_bddAbove`: characterizations of von Neumann
  bounded sets in `SmoothTorus d`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Topology Set
open scoped Real ENNReal NNReal Function

namespace UnitAddTorus

open TauCeti.UnitAddTorus

/-! ### Smooth functions on the unit torus -/

/-- Alias for the canonical Fréchet carrier `SchwartzBruhat.SmoothTorus d` of smooth
complex-valued functions `C^∞(𝕋^d)` on the `d`-dimensional unit torus
`UnitAddTorus d = (ℝ / ℤ)^d`. -/
abbrev SmoothTorus (d : Type*) [Fintype d] : Type _ :=
  SchwartzBruhat.SmoothTorus d

namespace SmoothTorus

variable {d : Type*} [Fintype d]

/-- Every element of `SmoothTorus d` belongs to `smoothFunctions d`. -/
theorem smooth (f : SmoothTorus d) : (f : UnitAddTorus d → ℂ) ∈ smoothFunctions d := by
  rw [← SchwartzBruhat.SmoothTorus.toSmoothFunctionsEquiv_apply f]
  exact (SchwartzBruhat.SmoothTorus.toSmoothFunctionsEquiv f).2

/-- Function-equality extensionality for `SmoothTorus d`. -/
theorem ext {f g : SmoothTorus d} (h : (f : UnitAddTorus d → ℂ) = g) : f = g :=
  SchwartzBruhat.SmoothTorus.ext (congrFun h)

/-- Pointwise extensionality for smooth functions on the torus. -/
theorem ext_apply {f g : SmoothTorus d} (h : ∀ z, f z = g z) : f = g :=
  SchwartzBruhat.SmoothTorus.ext h

/-- Coercion of `⟨f, hf⟩ : SmoothTorus d` to a function `UnitAddTorus d → ℂ`. -/
theorem coe_mk (f : UnitAddTorus d → ℂ) (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) :
    ((⟨f, hf⟩ : SmoothTorus d) : UnitAddTorus d → ℂ) = f :=
  SchwartzBruhat.SmoothTorus.coe_mk f hf

/-- Every smooth function on the torus is continuous. -/
theorem continuous (f : SmoothTorus d) : Continuous f :=
  SchwartzBruhat.SmoothTorus.continuous f

/-- Every smooth function on the torus is integrable with respect to Haar volume. -/
theorem integrable (f : SmoothTorus d) : Integrable f :=
  SchwartzBruhat.SmoothTorus.integrable f

/-- View a smooth function on the torus as a continuous map `C(UnitAddTorus d, ℂ)`. -/
def toContinuousMap (f : SmoothTorus d) : C(UnitAddTorus d, ℂ) := ⟨f, f.continuous⟩

@[simp]
theorem toContinuousMap_apply (f : SmoothTorus d) (z : UnitAddTorus d) :
    toContinuousMap f z = f z := rfl

/-- Coercion of `0 : SmoothTorus d`. -/
theorem coe_zero : ((0 : SmoothTorus d) : UnitAddTorus d → ℂ) = 0 :=
  SchwartzBruhat.SmoothTorus.coe_zero

/-- Coercion of `f + g : SmoothTorus d`. -/
theorem coe_add (f g : SmoothTorus d) :
    ((f + g : SmoothTorus d) : UnitAddTorus d → ℂ) = f + g :=
  SchwartzBruhat.SmoothTorus.coe_add f g

/-- Coercion of `-f : SmoothTorus d`. -/
theorem coe_neg (f : SmoothTorus d) :
    ((-f : SmoothTorus d) : UnitAddTorus d → ℂ) = -f :=
  SchwartzBruhat.SmoothTorus.coe_neg f

/-- Coercion of `f - g : SmoothTorus d`. -/
theorem coe_sub (f g : SmoothTorus d) :
    ((f - g : SmoothTorus d) : UnitAddTorus d → ℂ) = f - g :=
  SchwartzBruhat.SmoothTorus.coe_sub f g

/-- Coercion of `c • f : SmoothTorus d` for `c : ℂ`. -/
theorem coe_smul (c : ℂ) (f : SmoothTorus d) :
    ((c • f : SmoothTorus d) : UnitAddTorus d → ℂ) = c • (f : UnitAddTorus d → ℂ) :=
  SchwartzBruhat.SmoothTorus.coe_smul c f

/-- Coercion of `r • f : SmoothTorus d` for `r : ℝ`. -/
theorem coe_real_smul (r : ℝ) (f : SmoothTorus d) :
    ((r • f : SmoothTorus d) : UnitAddTorus d → ℂ) = (r : ℂ) • (f : UnitAddTorus d → ℂ) := by
  rw [SchwartzBruhat.SmoothTorus.coe_real_smul]
  funext z
  exact Complex.real_smul

/-- The Fourier monomial `mFourier ξ` as an element of `SmoothTorus d`. -/
def mFourierSmoothTorus (ξ : d → ℤ) : SmoothTorus d :=
  SchwartzBruhat.SmoothTorus.mFourier ξ

@[simp] theorem coe_mFourierSmoothTorus (ξ : d → ℤ) :
    (mFourierSmoothTorus ξ : UnitAddTorus d → ℂ) = mFourier ξ :=
  SchwartzBruhat.SmoothTorus.coe_mFourier ξ

end SmoothTorus

section SmoothTorusMaps

variable (d : Type*) [Fintype d]

/-- Canonical `ℂ`-linear equivalence between `SmoothTorus d` and
`TauCeti.UnitAddTorus.smoothFunctions d`. -/
def SmoothTorus.equivSmoothFunctions :
    SmoothTorus d ≃ₗ[ℂ] TauCeti.UnitAddTorus.smoothFunctions d :=
  SchwartzBruhat.SmoothTorus.toSmoothFunctionsEquiv

@[simp] theorem SmoothTorus.equivSmoothFunctions_apply (f : SmoothTorus d) :
    (SmoothTorus.equivSmoothFunctions d f : UnitAddTorus d → ℂ) = f :=
  SchwartzBruhat.SmoothTorus.toSmoothFunctionsEquiv_apply f

@[simp] theorem SmoothTorus.equivSmoothFunctions_symm_apply
    (f : TauCeti.UnitAddTorus.smoothFunctions d) :
    ((SmoothTorus.equivSmoothFunctions d).symm f : UnitAddTorus d → ℂ) = f :=
  SchwartzBruhat.SmoothTorus.toSmoothFunctionsEquiv_symm_apply f

/-- Inclusion `SmoothTorus d →ₗ[ℂ] C(UnitAddTorus d, ℂ)`. -/
def SmoothTorus.toContinuousMapLM : SmoothTorus d →ₗ[ℂ] C(UnitAddTorus d, ℂ) where
  toFun := SmoothTorus.toContinuousMap
  map_add' f g := by ext z; simp
  map_smul' c f := by ext z; simp

@[simp] theorem SmoothTorus.toContinuousMapLM_apply (f : SmoothTorus d) :
    SmoothTorus.toContinuousMapLM d f = SmoothTorus.toContinuousMap f := rfl

end SmoothTorusMaps

/-! ### Multi-index partial derivatives -/

section PartialDeriv

variable {d : Type*} [Fintype d]

/-- Partial derivative along the `i`-th coordinate direction on `UnitAddTorus d`. -/
def coordDeriv (i : d) (f : UnitAddTorus d → ℂ) : UnitAddTorus d → ℂ :=
  let _ := Classical.decEq d
  lineDeriv f (fun j ↦ if j = i then (1 : ℝ) else 0)

/-- The `i`-th coordinate derivative of a smooth function on the torus is smooth. -/
theorem coordDeriv_mem_smoothFunctions (i : d) {f : UnitAddTorus d → ℂ}
    (hf : f ∈ smoothFunctions d) : coordDeriv i f ∈ smoothFunctions d := by
  let _ := Classical.decEq d
  exact lineDeriv_mem_smoothFunctions hf (fun j ↦ if j = i then (1 : ℝ) else 0)

/-- Differentiating a smooth function along coordinate `i` multiplies its `ξ`-th Fourier
coefficient by `2πi ξ_i`. -/
theorem mFourierCoeff_coordDeriv (i : d) {f : UnitAddTorus d → ℂ}
    (hf : f ∈ smoothFunctions d) (ξ : d → ℤ) :
    mFourierCoeff (coordDeriv i f) ξ = (2 * π * I * (ξ i : ℂ)) * mFourierCoeff f ξ := by
  classical
  have h := mFourierCoeff_lineDeriv hf (fun j ↦ if j = i then (1 : ℝ) else 0) ξ
  have hsum : (∑ j : d, (ξ j : ℂ) * (((if j = i then (1 : ℝ) else 0) : ℝ) : ℂ)) = (ξ i : ℂ) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  simpa only [coordDeriv, hsum] using h

/-- Coordinate partial derivatives commute on smooth functions on the torus. -/
theorem coordDeriv_comm (i j : d) {f : UnitAddTorus d → ℂ} (hf : f ∈ smoothFunctions d) :
    coordDeriv i (coordDeriv j f) = coordDeriv j (coordDeriv i f) := by
  refine eq_of_mFourierCoeff_eq
    (coordDeriv_mem_smoothFunctions i (coordDeriv_mem_smoothFunctions j hf))
    (coordDeriv_mem_smoothFunctions j (coordDeriv_mem_smoothFunctions i hf)) fun ξ ↦ ?_
  rw [mFourierCoeff_coordDeriv i (coordDeriv_mem_smoothFunctions j hf),
    mFourierCoeff_coordDeriv j hf,
    mFourierCoeff_coordDeriv j (coordDeriv_mem_smoothFunctions i hf),
    mFourierCoeff_coordDeriv i hf]
  ring

/-- The `i`-th coordinate derivative as a `ℂ`-linear endomorphism of `SmoothTorus d`. -/
def coordDerivLM (i : d) : Module.End ℂ (SmoothTorus d) where
  toFun f := ⟨coordDeriv i f, coordDeriv_mem_smoothFunctions i (SmoothTorus.smooth f)⟩
  map_add' f g := by
    have hfi := integrable_of_mem_smoothFunctions
      (coordDeriv_mem_smoothFunctions i (SmoothTorus.smooth f))
    have hgi := integrable_of_mem_smoothFunctions
      (coordDeriv_mem_smoothFunctions i (SmoothTorus.smooth g))
    refine SmoothTorus.ext ?_
    simp only [SmoothTorus.coe_mk, SmoothTorus.coe_add]
    refine eq_of_mFourierCoeff_eq
      (coordDeriv_mem_smoothFunctions i
        ((smoothFunctions d).add_mem (SmoothTorus.smooth f) (SmoothTorus.smooth g)))
      ((smoothFunctions d).add_mem (coordDeriv_mem_smoothFunctions i (SmoothTorus.smooth f))
        (coordDeriv_mem_smoothFunctions i (SmoothTorus.smooth g))) fun ξ ↦ ?_
    rw [mFourierCoeff_coordDeriv i
        ((smoothFunctions d).add_mem (SmoothTorus.smooth f) (SmoothTorus.smooth g)),
      mFourierCoeff_add f.integrable g.integrable, mFourierCoeff_add hfi hgi,
      mFourierCoeff_coordDeriv i (SmoothTorus.smooth f),
      mFourierCoeff_coordDeriv i (SmoothTorus.smooth g)]
    ring
  map_smul' c f := by
    refine SmoothTorus.ext ?_
    simp only [SmoothTorus.coe_mk, RingHom.id_apply, SmoothTorus.coe_smul]
    refine eq_of_mFourierCoeff_eq
      (coordDeriv_mem_smoothFunctions i ((smoothFunctions d).smul_mem c (SmoothTorus.smooth f)))
      ((smoothFunctions d).smul_mem c
        (coordDeriv_mem_smoothFunctions i (SmoothTorus.smooth f))) fun ξ ↦ ?_
    rw [mFourierCoeff_coordDeriv i ((smoothFunctions d).smul_mem c (SmoothTorus.smooth f)),
      mFourierCoeff_smul, mFourierCoeff_smul, mFourierCoeff_coordDeriv i (SmoothTorus.smooth f)]
    simp only [smul_eq_mul]
    ring

@[simp] theorem coe_coordDerivLM (i : d) (f : SmoothTorus d) :
    ((coordDerivLM i f : SmoothTorus d) : UnitAddTorus d → ℂ) = coordDeriv i f :=
  SmoothTorus.coe_mk _ _

/-- Any two coordinate derivative operators commute in `Module.End ℂ (SmoothTorus d)`. -/
theorem commute_coordDerivLM (i j : d) : Commute (coordDerivLM i) (coordDerivLM j) := by
  ext f z
  change coordDerivLM i (coordDerivLM j f) z = coordDerivLM j (coordDerivLM i f) z
  rw [show (coordDerivLM i (coordDerivLM j f) : UnitAddTorus d → ℂ) =
      coordDeriv i (coordDeriv j f) by rw [coe_coordDerivLM, coe_coordDerivLM],
    show (coordDerivLM j (coordDerivLM i f) : UnitAddTorus d → ℂ) =
      coordDeriv j (coordDeriv i f) by rw [coe_coordDerivLM, coe_coordDerivLM]]
  exact congrFun (coordDeriv_comm i j (SmoothTorus.smooth f)) z

/-- Fourier coefficients of a power of a coordinate derivative operator. -/
theorem mFourierCoeff_coordDerivLM_pow (i : d) (k : ℕ) (f : SmoothTorus d) (ξ : d → ℤ) :
    mFourierCoeff (((coordDerivLM i ^ k) f : SmoothTorus d) : UnitAddTorus d → ℂ) ξ =
      (2 * π * I * (ξ i : ℂ)) ^ k * mFourierCoeff f ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_coordDerivLM,
      mFourierCoeff_coordDeriv i (SmoothTorus.smooth ((coordDerivLM i ^ k) f)), ih, pow_succ']
    ring

/-- The multi-index partial derivative `∂^β` on `SmoothTorus d`, defined as the commutative
product `∏ i, (∂_i)^(β i)` in `Module.End ℂ (SmoothTorus d)`. -/
def partialDeriv (β : d → ℕ) : SmoothTorus d →ₗ[ℂ] SmoothTorus d :=
  Finset.univ.noncommProd (fun i ↦ coordDerivLM i ^ β i) fun i _ j _ _ ↦
    (commute_coordDerivLM i j).pow_pow (β i) (β j)

/-- Action of a multi-index partial derivative on Fourier coefficients:
`mFourierCoeff (partialDeriv β f) ξ = (∏ i, (2πi ξ_i)^(β i)) * mFourierCoeff f ξ`. -/
theorem mFourierCoeff_partialDeriv (β : d → ℕ) (f : SmoothTorus d) (ξ : d → ℤ) :
    mFourierCoeff ((partialDeriv β f : SmoothTorus d) : UnitAddTorus d → ℂ) ξ =
      (∏ i : d, (2 * π * I * (ξ i : ℂ)) ^ β i) * mFourierCoeff f ξ := by
  classical
  have hgen : ∀ (s : Finset d)
      (comm : (s : Set d).Pairwise (Commute on fun i ↦ coordDerivLM i ^ β i))
      (g : SmoothTorus d),
      mFourierCoeff ((s.noncommProd (fun i ↦ coordDerivLM i ^ β i) comm g : SmoothTorus d) :
        UnitAddTorus d → ℂ) ξ =
        (∏ i ∈ s, (2 * π * I * (ξ i : ℂ)) ^ β i) * mFourierCoeff g ξ := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ g; simp
    | insert a s ha ih =>
      intro comm g
      have hcomm' : (s : Set d).Pairwise (Commute on fun i ↦ coordDerivLM i ^ β i) :=
        comm.mono (by simp)
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.prod_insert ha,
        mul_apply_eq_comp, mFourierCoeff_coordDerivLM_pow, ih hcomm' g]
      ring
  exact hgen Finset.univ _ f

@[simp]
theorem partialDeriv_zero (f : SmoothTorus d) : partialDeriv (0 : d → ℕ) f = f := by
  refine SmoothTorus.ext (eq_of_mFourierCoeff_eq
    (SmoothTorus.smooth (partialDeriv 0 f)) (SmoothTorus.smooth f) fun ξ ↦ ?_)
  rw [mFourierCoeff_partialDeriv]; simp

theorem partialDeriv_add (α β : d → ℕ) (f : SmoothTorus d) :
    partialDeriv (α + β) f = partialDeriv α (partialDeriv β f) := by
  refine SmoothTorus.ext (eq_of_mFourierCoeff_eq (SmoothTorus.smooth (partialDeriv (α + β) f))
    (SmoothTorus.smooth (partialDeriv α (partialDeriv β f))) fun ξ ↦ ?_)
  rw [mFourierCoeff_partialDeriv, mFourierCoeff_partialDeriv, mFourierCoeff_partialDeriv,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Pi.add_apply, pow_add]

theorem partialDeriv_single [DecidableEq d] (j : d) (N : ℕ) (f : SmoothTorus d) :
    partialDeriv (Pi.single j N) f = (coordDerivLM j ^ N) f := by
  refine SmoothTorus.ext (eq_of_mFourierCoeff_eq
    (SmoothTorus.smooth (partialDeriv (Pi.single j N) f))
    (SmoothTorus.smooth ((coordDerivLM j ^ N) f)) fun ξ ↦ ?_)
  rw [mFourierCoeff_partialDeriv, mFourierCoeff_coordDerivLM_pow]
  congr 1
  rw [Finset.prod_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]; simp

end PartialDeriv

/-! ### `C^∞`, `L^p`, and `L^2`-Sobolev seminorms on `SmoothTorus d` -/

section Seminorms

variable (d : Type*) [Fintype d]

/-- The `C^∞` supremum derivative seminorm `p_β(f) = sup_{z ∈ 𝕋^d} ‖∂^β f(z)‖` on
`SmoothTorus d`. -/
def supDerivSeminorm (β : d → ℕ) : Seminorm ℂ (SmoothTorus d) :=
  (normSeminorm ℂ C(UnitAddTorus d, ℂ)).comp
    ((SmoothTorus.toContinuousMapLM d).comp (partialDeriv β))

theorem supDerivSeminorm_apply (β : d → ℕ) (f : SmoothTorus d) :
    supDerivSeminorm d β f = ‖SmoothTorus.toContinuousMap (partialDeriv β f)‖ := rfl

theorem norm_partialDeriv_le_supDerivSeminorm (β : d → ℕ) (f : SmoothTorus d) (z : UnitAddTorus d) :
    ‖partialDeriv β f z‖ ≤ supDerivSeminorm d β f :=
  (SmoothTorus.toContinuousMap (partialDeriv β f)).norm_coe_le_norm z

theorem norm_le_supDerivSeminorm_zero (f : SmoothTorus d) (z : UnitAddTorus d) :
    ‖f z‖ ≤ supDerivSeminorm d 0 f := by
  simpa [partialDeriv_zero] using norm_partialDeriv_le_supDerivSeminorm d 0 f z

theorem supDerivSeminorm_le_of_forall_le (β : d → ℕ) (f : SmoothTorus d) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : UnitAddTorus d, ‖partialDeriv β f z‖ ≤ M) :
    supDerivSeminorm d β f ≤ M :=
  (ContinuousMap.norm_le _ hM).2 h

/-- The `L^p` derivative seminorm `p_{β,p}(f) = ‖∂^β f‖_{L^p(𝕋^d)}` on `SmoothTorus d` for
`1 ≤ p ≤ ∞`. -/
def lpDerivSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : d → ℕ) : Seminorm ℂ (SmoothTorus d) :=
  (normSeminorm ℂ (Lp ℂ p (volume : Measure (UnitAddTorus d)))).comp
    (((ContinuousMap.toLp (E := ℂ) p (volume : Measure (UnitAddTorus d)) ℂ).toLinearMap.comp
      (SmoothTorus.toContinuousMapLM d)).comp (partialDeriv β))

theorem lpDerivSeminorm_eq_eLpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : d → ℕ) (f : SmoothTorus d) :
    lpDerivSeminorm d p β f = (eLpNorm (partialDeriv β f) p volume).toReal := by
  change ‖ContinuousMap.toLp (E := ℂ) p (volume : Measure (UnitAddTorus d)) ℂ
    (SmoothTorus.toContinuousMap (partialDeriv β f))‖ = _
  rw [Lp.norm_def]
  congr 1
  exact eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (E := ℂ) (p := p) (μ := volume) (𝕜 := ℂ)
    (SmoothTorus.toContinuousMap (partialDeriv β f)))

theorem lpDerivSeminorm_one_eq_integral (β : d → ℕ) (f : SmoothTorus d) :
    lpDerivSeminorm d 1 β f = ∫ z : UnitAddTorus d, ‖partialDeriv β f z‖ := by
  have hmeas : AEStronglyMeasurable (partialDeriv β f : UnitAddTorus d → ℂ) volume :=
    (partialDeriv β f).continuous.aestronglyMeasurable
  rw [lpDerivSeminorm_eq_eLpNorm, eLpNorm_one_eq_lintegral_eNorm hmeas,
    integral_norm_eq_lintegral_eNorm hmeas]

/-- Real Sobolev weight `(1 + ∑ i, (ξ i : ℝ)^2) ^ ((s : ℝ) / 2)` on `d → ℤ`. -/
def sobolevWeight (s : ℕ) (ξ : d → ℤ) : ℝ :=
  (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ ((s : ℝ) / 2)

/-- Definitional formula for `sobolevWeight`. -/
theorem sobolevWeight_def (s : ℕ) (ξ : d → ℤ) :
    sobolevWeight d s ξ = (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ ((s : ℝ) / 2) := rfl

private theorem one_le_one_add_sum_sq (ξ : d → ℤ) :
    (1 : ℝ) ≤ 1 + ∑ i : d, (ξ i : ℝ) ^ 2 :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The Sobolev weight `sobolevWeight d s ξ` is strictly positive. -/
theorem sobolevWeight_pos (s : ℕ) (ξ : d → ℤ) : 0 < sobolevWeight d s ξ :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_sum_sq d ξ)) _

/-- Squaring `sobolevWeight d s ξ` gives `(1 + ∑ i, (ξ i : ℝ)^2) ^ s`. -/
theorem sobolevWeight_sq (s : ℕ) (ξ : d → ℤ) :
    (sobolevWeight d s ξ) ^ 2 = (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s := by
  have hpos : 0 ≤ 1 + ∑ i : d, (ξ i : ℝ) ^ 2 := le_trans zero_le_one (one_le_one_add_sum_sq d ξ)
  rw [sobolevWeight, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  have h2 : (s : ℝ) / 2 * (2 : ℕ) = (s : ℝ) := by push_cast; ring
  rw [h2, Real.rpow_natCast]

private theorem one_add_sum_sq_le_sq_one_add_norm (ξ : d → ℤ) :
    1 + ∑ i : d, (ξ i : ℝ) ^ 2 ≤ (1 + (Fintype.card d : ℝ)) * (1 + ‖ξ‖) ^ 2 := by
  have hsum : ∑ i : d, (ξ i : ℝ) ^ 2 ≤ (Fintype.card d : ℝ) * ‖ξ‖ ^ 2 := by
    calc ∑ i : d, (ξ i : ℝ) ^ 2
        ≤ ∑ _i : d, ‖ξ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |(ξ i : ℝ)| ≤ ‖ξ‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm ξ i
          nlinarith [abs_nonneg (ξ i : ℝ), sq_abs (ξ i : ℝ)]
      _ = (Fintype.card d : ℝ) * ‖ξ‖ ^ 2 := by simp
  have h1 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
  have h2 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
  have hc : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  nlinarith

theorem memℓp_sobolevCoeff (s : ℕ) (f : SmoothTorus d) :
    Memℓp (fun ξ : d → ℤ ↦ ((sobolevWeight d s ξ : ℝ) : ℂ) * mFourierCoeff f ξ) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hnorm (ξ : d → ℤ) :
      ‖((sobolevWeight d s ξ : ℝ) : ℂ) * mFourierCoeff f ξ‖ ^ (2 : ℝ≥0∞).toReal =
        (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s * ‖mFourierCoeff f ξ‖ ^ 2 := by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeight_pos d s ξ).le, mul_pow, sobolevWeight_sq]
  simp_rw [hnorm]
  have hsum := summable_norm_mFourierCoeff_mul_pow
    (SmoothTorus.smooth f) (R := 1) zero_le_one (2 * s)
  have hbdd : ∀ ξ : d → ℤ, ‖mFourierCoeff f ξ‖ ≤ supDerivSeminorm d 0 f := fun ξ ↦
    norm_mFourierCoeff_le (norm_le_supDerivSeminorm_zero d f) ξ
  refine Summable.of_nonneg_of_le (fun ξ ↦ by positivity) (fun ξ ↦ ?_)
    (hsum.mul_left ((1 + (Fintype.card d : ℝ)) ^ s * supDerivSeminorm d 0 f))
  have hpow : (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s ≤
      (1 + (Fintype.card d : ℝ)) ^ s * (1 + 1 * ‖ξ‖) ^ (2 * s) := by
    rw [one_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (one_add_sum_sq_le_sq_one_add_norm d ξ) s
  calc (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s * ‖mFourierCoeff f ξ‖ ^ 2
      ≤ ((1 + (Fintype.card d : ℝ)) ^ s * (1 + 1 * ‖ξ‖) ^ (2 * s)) *
          (supDerivSeminorm d 0 f * ‖mFourierCoeff f ξ‖) := by
        refine mul_le_mul hpow ?_ (by positivity) (by positivity)
        rw [sq]; exact mul_le_mul_of_nonneg_right (hbdd ξ) (norm_nonneg _)
    _ = (1 + (Fintype.card d : ℝ)) ^ s * supDerivSeminorm d 0 f *
          (‖mFourierCoeff f ξ‖ * (1 + 1 * ‖ξ‖) ^ (2 * s)) := by ring

/-- The weighted Fourier-coefficient linear map `SmoothTorus d →ₗ[ℂ] ℓ²(ℤ^d, ℂ)` defining the
`s`-th `L^2`-Sobolev seminorm. -/
def sobolevLM (s : ℕ) : SmoothTorus d →ₗ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 where
  toFun f := ⟨fun ξ ↦ ((sobolevWeight d s ξ : ℝ) : ℂ) * mFourierCoeff f ξ,
    memℓp_sobolevCoeff d s f⟩
  map_add' f g := by
    ext ξ
    change ((sobolevWeight d s ξ : ℝ) : ℂ) * mFourierCoeff (f + g : UnitAddTorus d → ℂ) ξ =
      ((sobolevWeight d s ξ : ℝ) : ℂ) * mFourierCoeff f ξ +
        ((sobolevWeight d s ξ : ℝ) : ℂ) * mFourierCoeff g ξ
    rw [mFourierCoeff_add f.integrable g.integrable, mul_add]
  map_smul' c f := by
    ext ξ
    change ((sobolevWeight d s ξ : ℝ) : ℂ) * mFourierCoeff (c • (f : UnitAddTorus d → ℂ)) ξ =
      c • (((sobolevWeight d s ξ : ℝ) : ℂ) * mFourierCoeff f ξ)
    rw [mFourierCoeff_smul]; simp only [smul_eq_mul]; ring

/-- The `L^2`-Sobolev seminorm of order `s : ℕ` on `SmoothTorus d`, defined in Fourier coordinates
by `‖f‖_{H^s} = (∑_{ξ ∈ ℤ^d} (1 + ∑_i ξ_i^2)^s ‖mFourierCoeff f ξ‖^2)^{1/2}`. -/
def sobolevSeminorm (s : ℕ) : Seminorm ℂ (SmoothTorus d) :=
  (normSeminorm ℂ (lp (fun _ : d → ℤ ↦ ℂ) 2)).comp (sobolevLM d s)

/-- Explicit `L^2` Fourier series identity for the square of `sobolevSeminorm`. -/
theorem sobolevSeminorm_sq (s : ℕ) (f : SmoothTorus d) :
    (sobolevSeminorm d s f) ^ 2 =
      ∑' ξ : d → ℤ, (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s * ‖mFourierCoeff f ξ‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (sobolevLM d s f)
  change ‖sobolevLM d s f‖ ^ 2 = _
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]
  refine tsum_congr fun ξ ↦ ?_
  change ‖((sobolevWeight d s ξ : ℝ) : ℂ) * mFourierCoeff f ξ‖ ^ (2 : ℝ) = _
  rw [Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_pos d s ξ).le, mul_pow, sobolevWeight_sq]

/-- Summability of the weighted squared Fourier coefficients for any `SmoothTorus d`. -/
theorem summable_sobolevSeminorm_term (s : ℕ) (f : SmoothTorus d) :
    Summable fun ξ : d → ℤ ↦ (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s * ‖mFourierCoeff f ξ‖ ^ 2 := by
  have h := (memℓp_sobolevCoeff d s f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine h.congr fun ξ ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_pos d s ξ).le, mul_pow, sobolevWeight_sq]

end Seminorms

/-! ### Core inequalities: Sobolev embedding and reverse `L¹` bounds -/

section CoreInequalities

variable {d : Type*} [Fintype d]

/-- Every `L^p` derivative seminorm (`1 ≤ p ≤ ∞`) is bounded above by the corresponding `C^∞`
supremum derivative seminorm. -/
theorem lpDerivSeminorm_le_supDerivSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : d → ℕ)
    (f : SmoothTorus d) :
    lpDerivSeminorm d p β f ≤ supDerivSeminorm d β f := by
  let T := ContinuousMap.toLp (α := UnitAddTorus d) (E := ℂ) p (volume : Measure (UnitAddTorus d)) ℂ
  change ‖T (SmoothTorus.toContinuousMap (partialDeriv β f))‖ ≤
    ‖SmoothTorus.toContinuousMap (partialDeriv β f)‖
  refine (T.le_opNorm _).trans ?_
  have hop := ContinuousMap.toLp_norm_le (α := UnitAddTorus d) (E := ℂ) (p := p) (𝕜 := ℂ)
    (volume : Measure (UnitAddTorus d))
  have huniv : measureUnivNNReal (volume : Measure (UnitAddTorus d)) = 1 := by
    simp [measureUnivNNReal]
  rw [huniv, NNReal.coe_one, Real.one_rpow] at hop
  exact (mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (one_mul _)

/-- Monotonicity of the `L^p` derivative seminorms from `L^1` to any `p ≥ 1`. -/
theorem lpDerivSeminorm_one_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : d → ℕ) (f : SmoothTorus d) :
    lpDerivSeminorm d 1 β f ≤ lpDerivSeminorm d p β f := by
  rw [lpDerivSeminorm_eq_eLpNorm, lpDerivSeminorm_eq_eLpNorm]
  have hmem : MemLp (partialDeriv β f) p volume :=
    ContinuousMap.memLp (μ := volume) ℂ (SmoothTorus.toContinuousMap (partialDeriv β f))
  exact ENNReal.toReal_mono hmem.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : (1 : ℝ≥0∞) ≤ p))

/-- Each Fourier coefficient is bounded in norm by the `L^1` norm of `f`. -/
theorem norm_mFourierCoeff_le_lpDerivSeminorm_one (f : SmoothTorus d) (ξ : d → ℤ) :
    ‖mFourierCoeff f ξ‖ ≤ lpDerivSeminorm d 1 0 f := by
  rw [lpDerivSeminorm_one_eq_integral, partialDeriv_zero, mFourierCoeff_eq_integral_volume]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_smul, norm_mFourier_apply, one_mul]

/-- Decay of Fourier coefficients controlled by the `L^1` norms of pure `N`-th coordinate
derivatives: for `ξ ≠ 0` and `N : ℕ`,
`‖mFourierCoeff f ξ‖ ≤ (2π ‖ξ‖)⁻¹ ^ N * ∑ j, lpDerivSeminorm d 1 (Pi.single j N) f`. -/
theorem norm_mFourierCoeff_le_inv_pow_mul_sum_lpDerivSeminorm_one [DecidableEq d]
    (f : SmoothTorus d) {ξ : d → ℤ} (hξ : ξ ≠ 0) (N : ℕ) :
    ‖mFourierCoeff f ξ‖ ≤
      (2 * π * ‖ξ‖)⁻¹ ^ N * ∑ j : d, lpDerivSeminorm d 1 (Pi.single j N) f := by
  have hne : Nonempty d := by
    by_contra h; rw [not_nonempty_iff] at h; exact hξ (Subsingleton.elim ξ 0)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j : d ↦ ‖ξ j‖₊
  have hξj : ‖ξ‖ = |(ξ j : ℝ)| := by
    rw [← coe_nnNorm, Pi.nnNorm_def, hj, coe_nnNorm, Int.norm_eq_abs]
  have hpos : 0 < 2 * π * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 hξ)
  have hcoeff := mFourierCoeff_partialDeriv (Pi.single j N) f ξ
  have hprod : (∏ i : d, (2 * π * I * (ξ i : ℂ)) ^ (Pi.single j N : d → ℕ) i) =
      (2 * π * I * (ξ j : ℂ)) ^ N := by
    rw [Finset.prod_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]; simp
  rw [hprod] at hcoeff
  have h1 : (2 * π * ‖ξ‖) ^ N * ‖mFourierCoeff f ξ‖ ≤ lpDerivSeminorm d 1 (Pi.single j N) f := by
    have hnorm : ‖(2 * π * I * (ξ j : ℂ)) ^ N * mFourierCoeff f ξ‖ =
        (2 * π * ‖ξ‖) ^ N * ‖mFourierCoeff f ξ‖ := by
      rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one, Complex.norm_intCast, hξj]
    rw [← hnorm, ← hcoeff]
    have hle := norm_mFourierCoeff_le_lpDerivSeminorm_one (partialDeriv (Pi.single j N) f) ξ
    simpa [lpDerivSeminorm_eq_eLpNorm, partialDeriv_zero] using hle
  have hsum : lpDerivSeminorm d 1 (Pi.single j N) f ≤
      ∑ i : d, lpDerivSeminorm d 1 (Pi.single i N) f :=
    Finset.single_le_sum (f := fun i : d ↦ lpDerivSeminorm d 1 (Pi.single i N) f)
      (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ j)
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀' (pow_pos hpos N)]
  exact h1.trans hsum

/-- Summability of `(1 + ∑ i, (ξ i : ℝ)^2) ^ (-s)` over `ℤ^d` when `card d < 2 * s`. -/
private theorem summable_inv_one_add_sum_sq_pow {s : ℕ} (hs : Fintype.card d < 2 * s) :
    Summable fun ξ : d → ℤ ↦ ((1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s)⁻¹ := by
  refine Summable.of_norm_bounded_eventually
    (TauCeti.summable_pi_int_norm_rpow (d := d) (-(2 * (s : ℝ))) (by exact_mod_cast by omega)) ?_
  filter_upwards [(Set.finite_singleton (0 : d → ℤ)).compl_mem_cofinite] with ξ hξ
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hsq : ‖ξ‖ ^ 2 ≤ 1 + ∑ i : d, (ξ i : ℝ) ^ 2 := by
    rcases isEmpty_or_nonempty d with hd | hd
    · exact absurd (Subsingleton.elim ξ 0) hξ
    · obtain ⟨j, -, hj⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j : d ↦ ‖ξ j‖₊
      have hξj : ‖ξ‖ = |(ξ j : ℝ)| := by
        rw [← coe_nnNorm, Pi.nnNorm_def, hj, coe_nnNorm, Int.norm_eq_abs]
      have hle : (ξ j : ℝ) ^ 2 ≤ ∑ i : d, (ξ i : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun i : d ↦ (ξ i : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hsqj : ‖ξ‖ ^ 2 = (ξ j : ℝ) ^ 2 := by rw [hξj, sq_abs]
      linarith
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hpos.le,
    show (2 : ℝ) * (s : ℝ) = ((2 * s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hsq s)

/-- **Sobolev inequality on the `n`-torus**: whenever `Fintype.card d < 2 * s`, there is a constant
`C > 0` depending only on `d` and `s` such that `‖f z‖ ≤ C * sobolevSeminorm d s f` for every
`f : SmoothTorus d` and every `z : UnitAddTorus d`. -/
theorem exists_sup_le_sobolevSeminorm {s : ℕ} (hs : Fintype.card d < 2 * s) :
    ∃ C > 0, ∀ (f : SmoothTorus d) (z : UnitAddTorus d), ‖f z‖ ≤ C * sobolevSeminorm d s f := by
  have hinv : Summable fun ξ : d → ℤ ↦ ((1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s)⁻¹ :=
    summable_inv_one_add_sum_sq_pow hs
  set S : ℝ := ∑' ξ : d → ℤ, ((1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s)⁻¹
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (by simp : 0 < ((1 + ∑ i : d, ((0 : d → ℤ) i : ℝ) ^ 2) ^ s)⁻¹)
      (hinv.le_tsum (0 : d → ℤ) fun ξ _ ↦ by positivity)
  refine ⟨Real.sqrt S, Real.sqrt_pos.2 hS_pos, fun f z ↦ ?_⟩
  have hmem_w : Memℓp (fun ξ : d → ℤ ↦ (sobolevWeight d s ξ)⁻¹) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine hinv.congr fun ξ ↦ ?_
    have hw_nonneg : 0 ≤ (sobolevWeight d s ξ)⁻¹ := inv_nonneg.2 (sobolevWeight_pos d s ξ).le
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg hw_nonneg,
      inv_pow, sobolevWeight_sq]
  let w : lp (fun _ : d → ℤ ↦ ℝ) 2 := ⟨fun ξ ↦ (sobolevWeight d s ξ)⁻¹, hmem_w⟩
  let u : lp (fun _ : d → ℤ ↦ ℝ) 2 := lp.toNorm (sobolevLM d s f)
  have hw_norm : ‖w‖ = Real.sqrt S := by
    have hsq := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
    have hts : (∑' ξ : d → ℤ, ‖w ξ‖ ^ (2 : ℝ)) = S := tsum_congr fun ξ ↦ by
      change ‖(sobolevWeight d s ξ)⁻¹‖ ^ (2 : ℝ) = _
      rw [Real.rpow_two, Real.norm_of_nonneg (inv_nonneg.2 (sobolevWeight_pos d s ξ).le),
        inv_pow, sobolevWeight_sq]
    rw [← Real.sqrt_sq (norm_nonneg w), hsq, hts]
  have hu_norm : ‖u‖ = sobolevSeminorm d s f := lp.norm_toNorm
  have hcs := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
    (by rw [ENNReal.toReal_ofNat]; exact Real.HolderConjugate.two_two) w u
  have hsum_coeff : Summable fun ξ : d → ℤ ↦ ‖mFourierCoeff f ξ‖ := by
    simpa using summable_norm_mFourierCoeff_mul_pow (SmoothTorus.smooth f) le_rfl 0
  have hpt : HasSum (fun ξ : d → ℤ ↦ mFourierCoeff f ξ • mFourier ξ z) (f z) :=
    Pi.hasSum.1 (hasSum_mFourierCoeff_smul_mFourier (SmoothTorus.smooth f)) z
  have hbound : ‖f z‖ ≤ ∑' ξ : d → ℤ, ‖mFourierCoeff f ξ‖ := by
    rw [← hpt.tsum_eq]
    have hnorm_eq (ξ : d → ℤ) : ‖mFourierCoeff f ξ • mFourier ξ z‖ = ‖mFourierCoeff f ξ‖ := by
      rw [norm_smul, norm_mFourier_apply, mul_one]
    exact (norm_tsum_le_tsum_norm (hsum_coeff.congr fun ξ ↦ (hnorm_eq ξ).symm)).trans_eq
      (tsum_congr hnorm_eq)
  refine hbound.trans ?_
  have heq : (∑' ξ : d → ℤ, ‖mFourierCoeff f ξ‖) = ∑' ξ : d → ℤ, ‖w ξ‖ * ‖u ξ‖ :=
    tsum_congr fun ξ ↦ by
      change ‖mFourierCoeff f ξ‖ =
        ‖(sobolevWeight d s ξ)⁻¹‖ * ‖‖((sobolevWeight d s ξ : ℝ) : ℂ) * mFourierCoeff f ξ‖‖
      rw [Real.norm_of_nonneg (inv_nonneg.2 (sobolevWeight_pos d s ξ).le),
        Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sobolevWeight_pos d s ξ).le,
        inv_mul_cancel_left₀ (sobolevWeight_pos d s ξ).ne']
  rw [heq, ← hw_norm, ← hu_norm]
  exact hcs

/-- Supremum version of the Sobolev inequality on `SmoothTorus d`. -/
theorem exists_supDerivSeminorm_zero_le_sobolevSeminorm {s : ℕ} (hs : Fintype.card d < 2 * s) :
    ∃ C > 0, ∀ f : SmoothTorus d, supDerivSeminorm d 0 f ≤ C * sobolevSeminorm d s f := by
  obtain ⟨C, hC, h⟩ := exists_sup_le_sobolevSeminorm (d := d) hs
  exact ⟨C, hC, fun f ↦ supDerivSeminorm_le_of_forall_le d 0 f (by positivity) fun z ↦ by
    simpa [partialDeriv_zero] using h f z⟩

/-- Any `C^∞` derivative seminorm `supDerivSeminorm d β` is bounded by a constant multiple of
`sobolevSeminorm d (s + ∑ i, β i)` once `Fintype.card d < 2 * s`. -/
theorem exists_supDerivSeminorm_le_sobolevSeminorm (β : d → ℕ) {s : ℕ}
    (hs : Fintype.card d < 2 * s) :
    ∃ C > 0, ∀ f : SmoothTorus d,
      supDerivSeminorm d β f ≤ C * sobolevSeminorm d (s + ∑ i : d, β i) f := by
  obtain ⟨C₀, hC₀, hsob⟩ := exists_sup_le_sobolevSeminorm (d := d) hs
  set K : ℕ := ∑ i : d, β i
  refine ⟨C₀ * (2 * π) ^ K, by positivity, fun f ↦
    supDerivSeminorm_le_of_forall_le d β f (by positivity) fun z ↦ ?_⟩
  have h2 : sobolevSeminorm d s (partialDeriv β f) ≤ (2 * π) ^ K * sobolevSeminorm d (s + K) f := by
    have hsq : (sobolevSeminorm d s (partialDeriv β f)) ^ 2 ≤
        ((2 * π) ^ K * sobolevSeminorm d (s + K) f) ^ 2 := by
      rw [mul_pow, sobolevSeminorm_sq, sobolevSeminorm_sq, ← tsum_mul_left]
      refine (summable_sobolevSeminorm_term d s (partialDeriv β f)).tsum_le_tsum (fun ξ ↦ ?_)
        ((summable_sobolevSeminorm_term d (s + K) f).mul_left _)
      rw [mFourierCoeff_partialDeriv, norm_mul, mul_pow, norm_prod]
      have hprod : (∏ i : d, ‖(2 * π * I * (ξ i : ℂ)) ^ β i‖) ^ 2 ≤
          ((2 * π) ^ K) ^ 2 * (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ K := by
        have hterm (i : d) : ‖(2 * π * I * (ξ i : ℂ)) ^ β i‖ ^ 2 ≤
            ((2 * π) ^ 2 * (1 + ∑ j : d, (ξ j : ℝ) ^ 2)) ^ β i := by
          rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one, Complex.norm_intCast,
            ← pow_mul, mul_comm (β i) 2, pow_mul, mul_pow, sq_abs]
          refine pow_le_pow_left₀ (by positivity) ?_ (β i)
          gcongr
          have hle : (ξ i : ℝ) ^ 2 ≤ ∑ j : d, (ξ j : ℝ) ^ 2 :=
            Finset.single_le_sum (f := fun j : d ↦ (ξ j : ℝ) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          linarith
        rw [← Finset.prod_pow]
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ hterm i).trans_eq ?_
        rw [Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 K]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hprod (sq_nonneg _)) (by positivity)).trans_eq ?_
      rw [pow_add]; ring
    have hnonneg : 0 ≤ (2 * π) ^ K * sobolevSeminorm d (s + K) f := by positivity
    nlinarith [sq_nonneg (sobolevSeminorm d s (partialDeriv β f) -
      (2 * π) ^ K * sobolevSeminorm d (s + K) f),
      apply_nonneg (sobolevSeminorm d s) (partialDeriv β f)]
  exact (hsob (partialDeriv β f) z).trans
    ((mul_le_mul_of_nonneg_left h2 hC₀.le).trans_eq (by ring))

/-- Reverse bound of every `L^2`-Sobolev seminorm by finitely many `L^1`-derivative seminorms:
with `N = s + Fintype.card d + 1`, there is `C > 0` bounding `sobolevSeminorm d s f` by
`C * (lpDerivSeminorm d 1 0 f + ∑ j, lpDerivSeminorm d 1 (Pi.single j N) f)`. -/
theorem exists_sobolevSeminorm_le_lpDerivSeminorm_one [DecidableEq d] (s : ℕ) :
    ∃ C > 0, ∀ f : SmoothTorus d,
      sobolevSeminorm d s f ≤
        C * (lpDerivSeminorm d 1 0 f +
          ∑ j : d, lpDerivSeminorm d 1 (Pi.single j (s + Fintype.card d + 1)) f) := by
  set N : ℕ := s + Fintype.card d + 1
  have hsum_rpow : Summable fun ξ : d → ℤ ↦ ‖ξ‖ ^ (-(2 * (N : ℝ) - 2 * (s : ℝ))) := by
    refine TauCeti.summable_pi_int_norm_rpow (d := d) _ ?_
    have h1 : ((Fintype.card d + 2 * s : ℕ) : ℝ) < ((2 * N : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Fintype.card d + 2 * s < 2 * N)
    push_cast at h1; linarith
  set A : ℝ := (1 + (Fintype.card d : ℝ)) ^ s * (4 ^ s / (2 * π) ^ (2 * N))
  set B : ℝ := 1 + A * (∑' ξ : d → ℤ, ‖ξ‖ ^ (-(2 * (N : ℝ) - 2 * (s : ℝ))))
  have hB_pos : 0 < B := by
    have hts : 0 ≤ ∑' ξ : d → ℤ, ‖ξ‖ ^ (-(2 * (N : ℝ) - 2 * (s : ℝ))) :=
      tsum_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg ξ) _
    linarith [mul_nonneg (show 0 ≤ A by positivity) hts]
  refine ⟨Real.sqrt B, Real.sqrt_pos.2 hB_pos, fun f ↦ ?_⟩
  set M : ℝ := lpDerivSeminorm d 1 0 f + ∑ j : d, lpDerivSeminorm d 1 (Pi.single j N) f
  have hM_nonneg : 0 ≤ M :=
    add_nonneg (apply_nonneg _ _) (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
  have hsum_le_M : ∑ j : d, lpDerivSeminorm d 1 (Pi.single j N) f ≤ M :=
    le_add_of_nonneg_left (apply_nonneg _ _)
  have hzero_le_M : lpDerivSeminorm d 1 0 f ≤ M :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
  set g : (d → ℤ) → ℝ := fun ξ ↦
    if ξ = 0 then M ^ 2 else (A * M ^ 2) * ‖ξ‖ ^ (-(2 * (N : ℝ) - 2 * (s : ℝ)))
  have hg_sum : Summable g := by
    refine (hsum_rpow.mul_left (A * M ^ 2)).congr_cofinite ?_
    filter_upwards [(Set.finite_singleton (0 : d → ℤ)).compl_mem_cofinite] with ξ hξ
    simp [g, Set.mem_compl_singleton_iff.1 hξ]
  have hterm_le (ξ : d → ℤ) :
      (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s * ‖mFourierCoeff f ξ‖ ^ 2 ≤ g ξ := by
    by_cases hξ : ξ = 0
    · subst hξ
      simp only [g, ↓reduceIte, Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, one_pow, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_mFourierCoeff_le_lpDerivSeminorm_one f 0).trans hzero_le_M) 2
    · simp only [g, hξ, ↓reduceIte]
      have hnorm_ge_one : (1 : ℝ) ≤ ‖ξ‖ := by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hξ
        exact (by exact_mod_cast Int.one_le_abs hj : (1 : ℝ) ≤ |(ξ j : ℝ)|).trans
          (by simpa [Int.norm_eq_abs] using norm_le_pi_norm ξ j)
      have hnorm_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hnorm_ge_one
      have hpoly : (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s ≤
          (1 + (Fintype.card d : ℝ)) ^ s * 4 ^ s * ‖ξ‖ ^ (2 * s) := by
        have h1 : 1 + ∑ i : d, (ξ i : ℝ) ^ 2 ≤ (1 + (Fintype.card d : ℝ)) * (4 * ‖ξ‖ ^ 2) :=
          (one_add_sum_sq_le_sq_one_add_norm d ξ).trans
            (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
        refine (pow_le_pow_left₀ (by positivity) h1 s).trans_eq ?_
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 s, mul_assoc]
      have hcoeff : ‖mFourierCoeff f ξ‖ ≤ (2 * π * ‖ξ‖)⁻¹ ^ N * M :=
        (norm_mFourierCoeff_le_inv_pow_mul_sum_lpDerivSeminorm_one f hξ N).trans
          (mul_le_mul_of_nonneg_left hsum_le_M (by positivity))
      have hcoeff_sq : ‖mFourierCoeff f ξ‖ ^ 2 ≤
          ((2 * π) ^ (2 * N))⁻¹ * (‖ξ‖ ^ (2 * N))⁻¹ * M ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hcoeff 2).trans_eq ?_
        rw [mul_pow, ← pow_mul, inv_pow, mul_comm N 2, mul_pow, mul_inv]
      have hrpow_eq : ‖ξ‖ ^ (2 * s) * (‖ξ‖ ^ (2 * N))⁻¹ =
          ‖ξ‖ ^ (-(2 * (N : ℝ) - 2 * (s : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hnorm_pos.le,
          ← Real.rpow_add hnorm_pos]
        congr 1; push_cast; ring
      refine (mul_le_mul hpoly hcoeff_sq (by positivity) (by positivity)).trans_eq ?_
      rw [← hrpow_eq]; simp only [A, div_eq_mul_inv]; ring
  have htsum_g : ∑' ξ : d → ℤ, g ξ ≤ B * M ^ 2 := by
    have h1 : ∀ ξ : d → ℤ, g ξ ≤
        (if ξ = 0 then M ^ 2 else 0) + (A * M ^ 2) * ‖ξ‖ ^ (-(2 * (N : ℝ) - 2 * (s : ℝ))) := by
      intro ξ; by_cases hξ : ξ = 0
      · subst hξ; simp only [g, ↓reduceIte, le_add_iff_nonneg_right]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      · simp [g, hξ]
    have hsum_delta : Summable fun ξ : d → ℤ ↦ if ξ = 0 then M ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun ξ hξ ↦ by simp [Finset.mem_singleton.not.1 hξ]
    have hle := hg_sum.tsum_le_tsum h1 (hsum_delta.add (hsum_rpow.mul_left (A * M ^ 2)))
    rw [hsum_delta.tsum_add (hsum_rpow.mul_left (A * M ^ 2)), tsum_ite_eq, tsum_mul_left] at hle
    exact hle.trans_eq (by simp only [B]; ring)
  have hsq : (sobolevSeminorm d s f) ^ 2 ≤ (Real.sqrt B * M) ^ 2 := by
    rw [sobolevSeminorm_sq, mul_pow, Real.sq_sqrt hB_pos.le]
    exact ((summable_sobolevSeminorm_term d s f).tsum_le_tsum hterm_le hg_sum).trans htsum_g
  nlinarith [sq_nonneg (sobolevSeminorm d s f - Real.sqrt B * M),
    apply_nonneg (sobolevSeminorm d s) f, mul_nonneg (Real.sqrt_nonneg B) hM_nonneg]

/-- Auxiliary lemma bounding a finite linear combination of `L¹` derivative seminorms by a
finite supremum of any family `q` dominating `lpDerivSeminorm d 1`. -/
private theorem sum_lpDerivSeminorm_one_le_sup [DecidableEq d]
    (q : (d → ℕ) → Seminorm ℂ (SmoothTorus d))
    (hq : ∀ β f, lpDerivSeminorm d 1 β f ≤ q β f) (N : ℕ) (f : SmoothTorus d) :
    lpDerivSeminorm d 1 0 f + ∑ j : d, lpDerivSeminorm d 1 (Pi.single j N) f ≤
      (1 + (Fintype.card d : ℝ)) *
        (insert (0 : d → ℕ) (Finset.univ.image fun j : d ↦ Pi.single j N)).sup q f := by
  set S : Finset (d → ℕ) := insert 0 (Finset.univ.image fun j : d ↦ Pi.single j N)
  have h0 : lpDerivSeminorm d 1 0 f ≤ S.sup q f :=
    (hq 0 f).trans (Seminorm.le_def.1 (Finset.le_sup (f := q) (Finset.mem_insert_self 0 _)) f)
  have hj (j : d) : lpDerivSeminorm d 1 (Pi.single j N) f ≤ S.sup q f :=
    (hq _ f).trans (Seminorm.le_def.1 (Finset.le_sup (f := q) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun k : d ↦ Pi.single k N) (Finset.mem_univ j)))) f)
  have hsum : ∑ j : d, lpDerivSeminorm d 1 (Pi.single j N) f ≤
      (Fintype.card d : ℝ) * S.sup q f := (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq (by simp)
  linarith

/-- Every `C^∞` supremum derivative seminorm `supDerivSeminorm d β` is bounded by a finite
supremum of `L^p` derivative seminorms (`1 ≤ p ≤ ∞`). -/
theorem exists_supDerivSeminorm_le_lpDerivSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : d → ℕ) :
    ∃ (S : Finset (d → ℕ)) (C : ℝ≥0),
      supDerivSeminorm d β ≤ C • S.sup (lpDerivSeminorm d p) := by
  classical
  set s : ℕ := Fintype.card d + 1
  obtain ⟨C₁, hC₁, hsob⟩ :=
    exists_supDerivSeminorm_le_sobolevSeminorm (d := d) β (by omega : Fintype.card d < 2 * s)
  set r : ℕ := s + ∑ i : d, β i
  obtain ⟨C₂, hC₂, hrev⟩ := exists_sobolevSeminorm_le_lpDerivSeminorm_one (d := d) r
  set N : ℕ := r + Fintype.card d + 1
  set S : Finset (d → ℕ) := insert 0 (Finset.univ.image fun j : d ↦ Pi.single j N)
  set C : ℝ := C₁ * C₂ * (1 + (Fintype.card d : ℝ))
  refine ⟨S, ⟨C, by positivity⟩, fun f ↦ ?_⟩
  change supDerivSeminorm d β f ≤ C * S.sup (lpDerivSeminorm d p) f
  calc supDerivSeminorm d β f
      ≤ C₁ * sobolevSeminorm d r f := hsob f
    _ ≤ C₁ * (C₂ * (lpDerivSeminorm d 1 0 f +
          ∑ j : d, lpDerivSeminorm d 1 (Pi.single j N) f)) := by gcongr; exact hrev f
    _ ≤ C₁ * (C₂ * ((1 + (Fintype.card d : ℝ)) * S.sup (lpDerivSeminorm d p) f)) := by
        gcongr
        exact sum_lpDerivSeminorm_one_le_sup (lpDerivSeminorm d p)
          (fun γ g ↦ lpDerivSeminorm_one_le p γ g) N f
    _ = C * S.sup (lpDerivSeminorm d p) f := by ring

end CoreInequalities

/-! ### Fréchet topology and equivalence of seminorm families -/

section Topology

private theorem summable_inv_one_add_norm_pow {d : Type*} [Fintype d] {m : ℕ}
    (hm : Fintype.card d < m) :
    Summable fun ξ : d → ℤ ↦ ((1 + ‖ξ‖) ^ m)⁻¹ := by
  refine Summable.of_norm_bounded_eventually
    (TauCeti.summable_pi_int_norm_rpow (d := d) (-(m : ℝ))
      (neg_lt_neg (by exact_mod_cast hm))) ?_
  filter_upwards [(Set.finite_singleton (0 : d → ℤ)).compl_mem_cofinite] with ξ hξ
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hpos.le, Real.rpow_natCast]
  exact inv_anti₀ (pow_pos hpos m) (pow_le_pow_left₀ hpos.le (by linarith) m)

private theorem one_add_norm_le_two_sobolevWeight_one {d : Type*} [Fintype d] (ξ : d → ℤ) :
    1 + ‖ξ‖ ≤ 2 * sobolevWeight d 1 ξ := by
  have hnorm_sq : ‖ξ‖ ^ 2 ≤ ∑ i : d, (ξ i : ℝ) ^ 2 := by
    rcases isEmpty_or_nonempty d with hd | hd
    · have h0 : ξ = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · obtain ⟨j, -, hj⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j : d ↦ ‖ξ j‖₊
      have hξj : ‖ξ‖ = |(ξ j : ℝ)| := by
        rw [← coe_nnNorm, Pi.nnNorm_def, hj, coe_nnNorm, Int.norm_eq_abs]
      rw [hξj, sq_abs]
      exact Finset.single_le_sum (f := fun i : d ↦ (ξ i : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hsq : (1 + ‖ξ‖) ^ 2 ≤ (2 * sobolevWeight d 1 ξ) ^ 2 := by
    rw [mul_pow, sobolevWeight_sq, pow_one]
    nlinarith [sq_nonneg (‖ξ‖ - 1)]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg zero_le_two (sobolevWeight_pos d 1 ξ).le) hsq

private theorem sobolevWeight_pow {d : Type*} [Fintype d] (N : ℕ) (ξ : d → ℤ) :
    (sobolevWeight d 1 ξ) ^ N = sobolevWeight d N ξ := by
  have hpos : 0 ≤ 1 + ∑ i : d, (ξ i : ℝ) ^ 2 := le_trans zero_le_one (one_le_one_add_sum_sq d ξ)
  rw [sobolevWeight, sobolevWeight, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  congr 1; push_cast; ring

private theorem sobolevWeight_add {d : Type*} [Fintype d] (m n : ℕ) (ξ : d → ℤ) :
    sobolevWeight d m ξ * sobolevWeight d n ξ = sobolevWeight d (m + n) ξ := by
  have hpos : 0 < 1 + ∑ i : d, (ξ i : ℝ) ^ 2 :=
    lt_of_lt_of_le zero_lt_one (one_le_one_add_sum_sq d ξ)
  rw [sobolevWeight, sobolevWeight, sobolevWeight, ← Real.rpow_add hpos]
  congr 1; push_cast; ring

variable (d : Type*) [Fintype d]

/-- **Equivalence with `L^2`-Sobolev seminorms**: the `L^2`-Sobolev seminorms
`sobolevSeminorm d` induce the exact same canonical Fréchet topology on `SmoothTorus d`
(`SchwartzBruhat.SmoothTorus d`) as `SchwartzBruhat.SmoothTorus.derivSeminorm`. -/
theorem withSeminorms_sobolevSeminorm : WithSeminorms (sobolevSeminorm d) := by
  refine (SchwartzBruhat.SmoothTorus.withSeminorms (d := d)).congr ?_ ?_
  · intro s
    set k : ℕ := Fintype.card d + 1
    set N : ℕ := s + k
    have hinv : Summable fun ξ : d → ℤ ↦ ((1 + ‖ξ‖) ^ (2 * k))⁻¹ :=
      summable_inv_one_add_norm_pow (by omega : Fintype.card d < 2 * k)
    set S : ℝ := ∑' ξ : d → ℤ, ((1 + ‖ξ‖) ^ (2 * k))⁻¹
    have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
    set C : ℝ := Real.sqrt ((1 + (Fintype.card d : ℝ)) ^ s * S) * (2 : ℝ) ^ (N + 1)
    refine ⟨{N}, ⟨C, by positivity⟩, fun f ↦ ?_⟩
    change sobolevSeminorm d s f ≤
      C * ({N} : Finset ℕ).sup (SchwartzBruhat.SmoothTorus.derivSeminorm (d := d)) f
    rw [Finset.sup_singleton]
    set D : ℝ := SchwartzBruhat.SmoothTorus.derivSeminorm N f
    have hD : 0 ≤ D := apply_nonneg _ _
    have hsq : (sobolevSeminorm d s f) ^ 2 ≤ (C * D) ^ 2 := by
      rw [sobolevSeminorm_sq]
      have hterm (ξ : d → ℤ) :
          (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s * ‖mFourierCoeff f ξ‖ ^ 2 ≤
            ((1 + (Fintype.card d : ℝ)) ^ s * ((2 : ℝ) ^ (N + 1) * D) ^ 2) *
              ((1 + ‖ξ‖) ^ (2 * k))⁻¹ := by
        have hpow : (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s ≤
            (1 + (Fintype.card d : ℝ)) ^ s * (1 + ‖ξ‖) ^ (2 * s) := by
          rw [pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (one_add_sum_sq_le_sq_one_add_norm d ξ) s
        have hdec : (1 + ‖ξ‖) ^ N * ‖mFourierCoeff f ξ‖ ≤ (2 : ℝ) ^ (N + 1) * D := by
          simpa only [SchwartzBruhat.SmoothTorus.mFourierCoeffCLM_apply] using
            SchwartzBruhat.SmoothTorus.one_add_norm_pow_mul_norm_mFourierCoeffCLM_le N f ξ
        have hdec_sq : (1 + ‖ξ‖) ^ (2 * N) * ‖mFourierCoeff f ξ‖ ^ 2 ≤
            ((2 : ℝ) ^ (N + 1) * D) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hdec 2
          rwa [mul_pow, ← pow_mul, mul_comm N 2] at h1
        have hpos1 : (0 : ℝ) < (1 + ‖ξ‖) ^ (2 * k) := by positivity
        have hsplit : (1 + ‖ξ‖) ^ (2 * s) =
            ((1 + ‖ξ‖) ^ (2 * k))⁻¹ * (1 + ‖ξ‖) ^ (2 * N) := by
          have h2N : 2 * N = 2 * k + 2 * s := by omega
          rw [h2N, pow_add, inv_mul_cancel_left₀ hpos1.ne']
        calc (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s * ‖mFourierCoeff f ξ‖ ^ 2
            ≤ ((1 + (Fintype.card d : ℝ)) ^ s * (1 + ‖ξ‖) ^ (2 * s)) *
                ‖mFourierCoeff f ξ‖ ^ 2 := by gcongr
          _ = (1 + (Fintype.card d : ℝ)) ^ s * ((1 + ‖ξ‖) ^ (2 * k))⁻¹ *
                ((1 + ‖ξ‖) ^ (2 * N) * ‖mFourierCoeff f ξ‖ ^ 2) := by
                rw [hsplit]; ring
          _ ≤ (1 + (Fintype.card d : ℝ)) ^ s * ((1 + ‖ξ‖) ^ (2 * k))⁻¹ *
                ((2 : ℝ) ^ (N + 1) * D) ^ 2 := by gcongr
          _ = ((1 + (Fintype.card d : ℝ)) ^ s * ((2 : ℝ) ^ (N + 1) * D) ^ 2) *
                ((1 + ‖ξ‖) ^ (2 * k))⁻¹ := by ring
      have hts := (summable_sobolevSeminorm_term d s f).tsum_le_tsum hterm
        (hinv.mul_left _)
      rw [tsum_mul_left] at hts
      refine hts.trans_eq ?_
      change (1 + (Fintype.card d : ℝ)) ^ s * ((2 : ℝ) ^ (N + 1) * D) ^ 2 * S = (C * D) ^ 2
      have hC_sq : C ^ 2 = (1 + (Fintype.card d : ℝ)) ^ s * S * ((2 : ℝ) ^ (N + 1)) ^ 2 := by
        dsimp only [C]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hS)]
      rw [mul_pow, mul_pow, hC_sq]
      ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  · intro N
    set k : ℕ := Fintype.card d + 1
    set s : ℕ := N + k
    have hinv : Summable fun ξ : d → ℤ ↦ ((1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ k)⁻¹ :=
      summable_inv_one_add_sum_sq_pow (by omega : Fintype.card d < 2 * k)
    set S : ℝ := ∑' ξ : d → ℤ, ((1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ k)⁻¹
    have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
    set A : ℝ := max 1 (2 * π * (Fintype.card d : ℝ))
    have hA_one : 1 ≤ A := le_max_left _ _
    have hA_pi : 2 * π * (Fintype.card d : ℝ) ≤ A := le_max_right _ _
    set C : ℝ := (2 * A) ^ N * Real.sqrt S
    refine ⟨{s}, ⟨C, by positivity⟩, fun f ↦ ?_⟩
    change SchwartzBruhat.SmoothTorus.derivSeminorm N f ≤
      C * ({s} : Finset ℕ).sup (sobolevSeminorm d) f
    rw [Finset.sup_singleton]
    have hsum : Filter.Tendsto
        (fun t : Finset (d → ℤ) ↦
          ∑ ξ ∈ t, SchwartzBruhat.SmoothTorus.mFourierCoeffCLM ξ f •
            SchwartzBruhat.SmoothTorus.mFourier ξ)
        Filter.atTop (𝓝 f) := by
      have h := SchwartzBruhat.SmoothTorus.hasSum_mFourier f
      unfold HasSum at h
      rwa [SummationFilter.unconditional_filter] at h
    have htend : Filter.Tendsto
        (fun t : Finset (d → ℤ) ↦
          SchwartzBruhat.SmoothTorus.derivSeminorm N
            (∑ ξ ∈ t, SchwartzBruhat.SmoothTorus.mFourierCoeffCLM ξ f •
              SchwartzBruhat.SmoothTorus.mFourier ξ))
        Filter.atTop (𝓝 (SchwartzBruhat.SmoothTorus.derivSeminorm N f)) :=
      ((SchwartzBruhat.SmoothTorus.withSeminorms (d := d)).continuous_seminorm N
        ).continuousAt.tendsto.comp hsum
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun t ↦ ?_)
    have hstep1 :
        SchwartzBruhat.SmoothTorus.derivSeminorm N
          (∑ ξ ∈ t, SchwartzBruhat.SmoothTorus.mFourierCoeffCLM ξ f •
            SchwartzBruhat.SmoothTorus.mFourier ξ) ≤
          (2 * A) ^ N * ∑ ξ ∈ t,
            (sobolevWeight d k ξ)⁻¹ * (sobolevWeight d s ξ * ‖mFourierCoeff f ξ‖) := by
      have htri : SchwartzBruhat.SmoothTorus.derivSeminorm N
            (∑ ξ ∈ t, SchwartzBruhat.SmoothTorus.mFourierCoeffCLM ξ f •
              SchwartzBruhat.SmoothTorus.mFourier ξ) ≤
          ∑ ξ ∈ t, SchwartzBruhat.SmoothTorus.derivSeminorm N
            (SchwartzBruhat.SmoothTorus.mFourierCoeffCLM ξ f •
              SchwartzBruhat.SmoothTorus.mFourier ξ) := by
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)
      calc SchwartzBruhat.SmoothTorus.derivSeminorm N
            (∑ ξ ∈ t, SchwartzBruhat.SmoothTorus.mFourierCoeffCLM ξ f •
              SchwartzBruhat.SmoothTorus.mFourier ξ)
          ≤ ∑ ξ ∈ t, SchwartzBruhat.SmoothTorus.derivSeminorm N
              (SchwartzBruhat.SmoothTorus.mFourierCoeffCLM ξ f •
                SchwartzBruhat.SmoothTorus.mFourier ξ) := htri
        _ = ∑ ξ ∈ t, ‖mFourierCoeff f ξ‖ *
              SchwartzBruhat.SmoothTorus.derivSeminorm N
                (SchwartzBruhat.SmoothTorus.mFourier ξ) := by
            refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            rw [map_smul_eq_mul, SchwartzBruhat.SmoothTorus.mFourierCoeffCLM_apply]
        _ ≤ ∑ ξ ∈ t, ‖mFourierCoeff f ξ‖ *
              (1 + 2 * π * (Fintype.card d : ℝ) * ‖ξ‖) ^ N := by
            refine Finset.sum_le_sum fun ξ _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (SchwartzBruhat.SmoothTorus.derivSeminorm_mFourier_le N ξ) (norm_nonneg _)
        _ ≤ ∑ ξ ∈ t, (2 * A) ^ N *
              ((sobolevWeight d k ξ)⁻¹ * (sobolevWeight d s ξ * ‖mFourierCoeff f ξ‖)) := by
            refine Finset.sum_le_sum fun ξ _ ↦ ?_
            have hlin : 1 + 2 * π * (Fintype.card d : ℝ) * ‖ξ‖ ≤
                (2 * A) * sobolevWeight d 1 ξ := by
              calc 1 + 2 * π * (Fintype.card d : ℝ) * ‖ξ‖
                  ≤ A * (1 + ‖ξ‖) := by nlinarith [norm_nonneg ξ]
                _ ≤ A * (2 * sobolevWeight d 1 ξ) :=
                    mul_le_mul_of_nonneg_left (one_add_norm_le_two_sobolevWeight_one ξ)
                      (by linarith)
                _ = (2 * A) * sobolevWeight d 1 ξ := by ring
            have hpow : (1 + 2 * π * (Fintype.card d : ℝ) * ‖ξ‖) ^ N ≤
                (2 * A) ^ N * sobolevWeight d N ξ := by
              rw [← sobolevWeight_pow N ξ, ← mul_pow]
              exact pow_le_pow_left₀ (by positivity) hlin N
            have hwt : sobolevWeight d N ξ =
                (sobolevWeight d k ξ)⁻¹ * sobolevWeight d s ξ := by
              rw [show s = N + k from rfl, ← sobolevWeight_add N k ξ]
              field_simp [(sobolevWeight_pos d k ξ).ne']
            calc ‖mFourierCoeff f ξ‖ * (1 + 2 * π * (Fintype.card d : ℝ) * ‖ξ‖) ^ N
                ≤ ‖mFourierCoeff f ξ‖ * ((2 * A) ^ N * sobolevWeight d N ξ) := by gcongr
              _ = (2 * A) ^ N *
                    ((sobolevWeight d k ξ)⁻¹ * (sobolevWeight d s ξ * ‖mFourierCoeff f ξ‖)) := by
                    rw [hwt]; ring
        _ = (2 * A) ^ N * ∑ ξ ∈ t,
              (sobolevWeight d k ξ)⁻¹ * (sobolevWeight d s ξ * ‖mFourierCoeff f ξ‖) := by
            rw [Finset.mul_sum]
    have hcs : ∑ ξ ∈ t,
        (sobolevWeight d k ξ)⁻¹ * (sobolevWeight d s ξ * ‖mFourierCoeff f ξ‖) ≤
          Real.sqrt S * sobolevSeminorm d s f := by
      have hsq : (∑ ξ ∈ t,
          (sobolevWeight d k ξ)⁻¹ * (sobolevWeight d s ξ * ‖mFourierCoeff f ξ‖)) ^ 2 ≤
            (Real.sqrt S * sobolevSeminorm d s f) ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq t
          (fun ξ : d → ℤ ↦ (sobolevWeight d k ξ)⁻¹)
          (fun ξ : d → ℤ ↦ sobolevWeight d s ξ * ‖mFourierCoeff f ξ‖)
        have h2 : ∑ ξ ∈ t, ((sobolevWeight d k ξ)⁻¹) ^ 2 ≤ S := by
          have hcongr : ∑ ξ ∈ t, ((sobolevWeight d k ξ)⁻¹) ^ 2 =
              ∑ ξ ∈ t, ((1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ k)⁻¹ :=
            Finset.sum_congr rfl fun ξ _ ↦ by rw [inv_pow, sobolevWeight_sq]
          rw [hcongr]
          exact hinv.sum_le_tsum t fun _ _ ↦ by positivity
        have h3 : ∑ ξ ∈ t, (sobolevWeight d s ξ * ‖mFourierCoeff f ξ‖) ^ 2 ≤
            (sobolevSeminorm d s f) ^ 2 := by
          rw [sobolevSeminorm_sq]
          have hcongr : ∑ ξ ∈ t, (sobolevWeight d s ξ * ‖mFourierCoeff f ξ‖) ^ 2 =
              ∑ ξ ∈ t, (1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ s * ‖mFourierCoeff f ξ‖ ^ 2 :=
            Finset.sum_congr rfl fun ξ _ ↦ by rw [mul_pow, sobolevWeight_sq]
          rw [hcongr]
          exact (summable_sobolevSeminorm_term d s f).sum_le_tsum t fun _ _ ↦ by positivity
        rw [mul_pow, Real.sq_sqrt hS]
        exact h1.trans (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS)
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (Real.sqrt_nonneg S) (apply_nonneg _ _)) hsq
    calc SchwartzBruhat.SmoothTorus.derivSeminorm N
          (∑ ξ ∈ t, SchwartzBruhat.SmoothTorus.mFourierCoeffCLM ξ f •
            SchwartzBruhat.SmoothTorus.mFourier ξ)
        ≤ (2 * A) ^ N * ∑ ξ ∈ t,
            (sobolevWeight d k ξ)⁻¹ * (sobolevWeight d s ξ * ‖mFourierCoeff f ξ‖) := hstep1
      _ ≤ (2 * A) ^ N * (Real.sqrt S * sobolevSeminorm d s f) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = C * sobolevSeminorm d s f := by simp only [C]; ring

/-- The canonical Fréchet topology of `SmoothTorus d` (`SchwartzBruhat.SmoothTorus d`) is
generated by the `C^∞` supremum derivative seminorms `supDerivSeminorm d`. -/
theorem withSeminorms_supDerivSeminorm : WithSeminorms (supDerivSeminorm d) := by
  classical
  refine (withSeminorms_sobolevSeminorm d).congr ?_ ?_
  · intro β
    set s : ℕ := Fintype.card d + 1
    obtain ⟨C, hC, hsob⟩ :=
      exists_supDerivSeminorm_le_sobolevSeminorm (d := d) β (by omega : Fintype.card d < 2 * s)
    refine ⟨{s + ∑ i : d, β i}, ⟨C, hC.le⟩, fun f ↦ ?_⟩
    change supDerivSeminorm d β f ≤ C * ({s + ∑ i : d, β i} : Finset ℕ).sup (sobolevSeminorm d) f
    rw [Finset.sup_singleton]
    exact hsob f
  · intro s
    obtain ⟨C, hC, hrev⟩ := exists_sobolevSeminorm_le_lpDerivSeminorm_one (d := d) s
    set N : ℕ := s + Fintype.card d + 1
    set S : Finset (d → ℕ) := insert 0 (Finset.univ.image fun j : d ↦ Pi.single j N)
    set C' : ℝ := C * (1 + (Fintype.card d : ℝ))
    refine ⟨S, ⟨C', by positivity⟩, fun f ↦ ?_⟩
    change sobolevSeminorm d s f ≤ C' * S.sup (supDerivSeminorm d) f
    calc sobolevSeminorm d s f
        ≤ C * (lpDerivSeminorm d 1 0 f +
            ∑ j : d, lpDerivSeminorm d 1 (Pi.single j N) f) := hrev f
      _ ≤ C * ((1 + (Fintype.card d : ℝ)) * S.sup (supDerivSeminorm d) f) := by
          gcongr
          exact sum_lpDerivSeminorm_one_le_sup (supDerivSeminorm d)
            (fun γ g ↦ lpDerivSeminorm_le_supDerivSeminorm 1 γ g) N f
      _ = C' * S.sup (supDerivSeminorm d) f := by ring

/-- **Equivalence with `L^p`-derivative seminorms**: for every `1 ≤ p ≤ ∞` (in particular
`1 ≤ p < ∞`), the `L^p`-derivative seminorms `lpDerivSeminorm d p` induce the exact same Fréchet
topology on `SmoothTorus d` as `supDerivSeminorm d`. -/
theorem withSeminorms_lpDerivSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    WithSeminorms (lpDerivSeminorm d p) := by
  refine (withSeminorms_supDerivSeminorm d).congr ?_ ?_
  · intro β
    refine ⟨{β}, 1, fun f ↦ ?_⟩
    simpa [Seminorm.comp_apply, Finset.sup_singleton, one_smul] using
      lpDerivSeminorm_le_supDerivSeminorm p β f
  · intro β
    obtain ⟨S, C, hC⟩ := exists_supDerivSeminorm_le_lpDerivSeminorm (d := d) p β
    exact ⟨S, C, hC⟩

/-- Characterization of von Neumann bounded subsets of `SmoothTorus d` via the `L^p`-derivative
seminorms (`1 ≤ p ≤ ∞`). -/
theorem isVonNBounded_iff_lpDerivSeminorm_bddAbove (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (B : Set (SmoothTorus d)) :
    Bornology.IsVonNBounded ℂ B ↔ ∀ β : d → ℕ, BddAbove (lpDerivSeminorm d p β '' B) :=
  (withSeminorms_lpDerivSeminorm d p).isVonNBounded_iff_seminorm_bddAbove

/-- Characterization of von Neumann bounded subsets of `SmoothTorus d` via the `L^2`-Sobolev
seminorms. -/
theorem isVonNBounded_iff_sobolevSeminorm_bddAbove (B : Set (SmoothTorus d)) :
    Bornology.IsVonNBounded ℂ B ↔ ∀ s : ℕ, BddAbove (sobolevSeminorm d s '' B) :=
  (withSeminorms_sobolevSeminorm d).isVonNBounded_iff_seminorm_bddAbove

end Topology

/-! ### Non-vacuity witness on the 1-torus -/

section Witness

/-- The first Fourier mode `e(θ) = exp(2πi θ)` as a nonzero element of `SmoothTorus (Fin 1)` whose
`C^∞`, `L^p`, and `L^2`-Sobolev seminorms are all strictly positive. -/
theorem exists_smoothTorus_pos_seminorms (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : Fin 1 → ℕ) (s : ℕ) :
    ∃ f : SmoothTorus (Fin 1), f ≠ 0 ∧ 0 < supDerivSeminorm (Fin 1) β f ∧
      0 < lpDerivSeminorm (Fin 1) p β f ∧ 0 < sobolevSeminorm (Fin 1) s f := by
  let ξ₁ : Fin 1 → ℤ := fun _ ↦ 1
  let f : SmoothTorus (Fin 1) := SmoothTorus.mFourierSmoothTorus ξ₁
  have hcoeff1 : mFourierCoeff (f : UnitAddTorus (Fin 1) → ℂ) ξ₁ = 1 := by
    simp [f, mFourierCoeff_mFourier]
  have hf_ne : f ≠ 0 := fun h ↦ by
    have hc : mFourierCoeff (f : UnitAddTorus (Fin 1) → ℂ) ξ₁ = 0 := by
      rw [h]; simp [mFourierCoeff_eq_integral_volume]
    exact one_ne_zero (hcoeff1 ▸ hc)
  have hcoeff_deriv : 0 < ‖mFourierCoeff ((partialDeriv β f : SmoothTorus (Fin 1)) :
      UnitAddTorus (Fin 1) → ℂ) ξ₁‖ := by
    rw [mFourierCoeff_partialDeriv, hcoeff1, mul_one, norm_prod, Fin.prod_univ_one, norm_pow]
    exact pow_pos (by simp [ξ₁, Real.pi_pos]) (β 0)
  have hlp1 : 0 < lpDerivSeminorm (Fin 1) 1 β f := by
    have hle := norm_mFourierCoeff_le_lpDerivSeminorm_one (partialDeriv β f) ξ₁
    simp only [lpDerivSeminorm_eq_eLpNorm, partialDeriv_zero] at hle
    exact hcoeff_deriv.trans_le (by simpa [lpDerivSeminorm_eq_eLpNorm] using hle)
  have hlpp : 0 < lpDerivSeminorm (Fin 1) p β f := hlp1.trans_le (lpDerivSeminorm_one_le p β f)
  have hsup : 0 < supDerivSeminorm (Fin 1) β f :=
    hlpp.trans_le (lpDerivSeminorm_le_supDerivSeminorm p β f)
  have hsob : 0 < sobolevSeminorm (Fin 1) s f := by
    have hsq : 0 < (sobolevSeminorm (Fin 1) s f) ^ 2 := by
      rw [sobolevSeminorm_sq]
      have hterm : 0 < (1 + ∑ i : Fin 1, (ξ₁ i : ℝ) ^ 2) ^ s * ‖mFourierCoeff f ξ₁‖ ^ 2 := by
        rw [hcoeff1, norm_one, one_pow, mul_one]; positivity
      exact hterm.trans_le
        ((summable_sobolevSeminorm_term (Fin 1) s f).le_tsum ξ₁ fun _ _ ↦ by positivity)
    exact lt_of_le_of_ne (apply_nonneg _ _) fun h ↦ by
      rw [← h, zero_pow two_ne_zero] at hsq; exact lt_irrefl 0 hsq
  exact ⟨f, hf_ne, hsup, hlpp, hsob⟩

end Witness

end UnitAddTorus
