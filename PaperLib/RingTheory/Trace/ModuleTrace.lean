module

public import PaperLib.LinearAlgebra.Projective.TraceIdeal
public import PaperLib.RingTheory.Ideal.FractionalIdeal.Canonical
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.Conductor

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Trace Ideals of Modules, Fractional Ideal Colons, Conductors, and Rank-One Torsion

Building on `Module.traceIdeal` (`PaperLib.LinearAlgebra.Projective.TraceIdeal`),
`PaperLib.FractionalIdeal.colon` (`PaperLib.RingTheory.Ideal.FractionalIdeal.Canonical`), and
`TauCeti.Algebra.conductor` (`TauCeti.RingTheory.Conductor`), this module develops the commutative
algebra of trace ideals of ideals, endomorphism colons, normalization conductors, and rank-one
torsion submodules:

1. **Module trace ideal complements**: monotonicity along surjections
   (`Module.traceIdeal_le_of_surjective`), surjectivity onto `R`
   (`Module.traceIdeal_of_surjective_to_ring`), and the `M ⊗[R] (M →ₗ[R] R) →ₗ[R] R`
   evaluation-map characterization (`Module.traceIdeal_eq_range_eval`).
2. **Trace ideals of ideals and fractional-ideal colons**: for any ideal `I : Ideal R`,
   `I ≤ Module.traceIdeal R I` (`Ideal.le_traceIdeal`); when `I` is regular in `Q = FractionRing R`,
   `((Module.traceIdeal R I : Ideal R) : FractionalIdeal R⁰ Q)` equals
   `(I : FractionalIdeal R⁰ Q) * (1 :_Q I)` (`Ideal.traceIdeal_coe_eq_mul_colon`), yielding the
   Kobayashi–Takahashi / Lindo criterion `Module.traceIdeal R I = I ↔ (1 :_Q I) = (I :_Q I)`
   (`Ideal.traceIdeal_eq_self_iff_colon_eq`) and integral-closure containment
   `Ideal.traceIdeal_le_integralClosureIdeal_of_colon_le`.
3. **Determinant trick and normalization conductors**: for any regular finitely generated
   fractional ideal `I` in `Q`, `(I :_Q I) ⊆ integralClosure R Q`
   (`FractionalIdeal.colon_self_le_integralClosure`). When `Rbar` is module-finite over a domain
   `R`, `integralClosureFractionalIdeal R` views `Rbar` as a regular fractional ideal whose
   conductor `𝔠 = TauCeti.Algebra.conductor R Rbar` is nonzero
   (`TauCeti.Algebra.conductor_integralClosure_ne_bot`), coincides with `(1 :_Q Rbar)`
   (`TauCeti.Algebra.coeIdeal_conductor_integralClosure_eq_colon`), satisfies
   `(𝔠 : FractionalIdeal R⁰ Q) * Rbar = 𝔠`
   (`TauCeti.Algebra.conductor_integralClosure_mul_integralClosure`), and obeys `(1 :_Q 𝔠) = Rbar`
   (`TauCeti.Algebra.one_colon_conductor_eq_integralClosure`). Whenever a regular ideal `I` admits
   a principal reduction `x ∈ I` with `I * Rbar = x * Rbar`, the conductor lies in its trace ideal
   (`TauCeti.Algebra.conductor_le_traceIdeal_of_mul_integralClosure_eq_spanSingleton`).
4. **Rank-one torsion over an integral domain**: `Submodule.torsion R M` equals the kernel of
   `M → FractionRing R ⊗[R] M` (`Submodule.torsion_eq_ker_baseChange_fractionRing`), and for any
   rank-one module `M` over a domain `R` with
   `Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) = 1`, every nonzero functional
   `f : M →ₗ[R] R` has kernel equal to `Submodule.torsion R M`
   (`LinearMap.ker_eq_torsion_of_finrank_eq_one`), inducing an `R`-linear equivalence
   `M ⧸ Submodule.torsion R M ≃ₗ[R] range f` (`LinearMap.quotTorsionEquivRangeOfFinrankEqOne`).
5. **Concrete `[Nontrivial]` witnesses**: over `ℤ` (`traceIdeal ℤ ℤ = ⊤`,
   `traceIdeal ℤ (ZMod 2) = ⊥`, `traceIdeal ℤ (Ideal.span {(2 : ℤ)}) = ⊤`) and over
   `PowerSeries ℚ` (conductor of the normalization is `⊤`).

## Main declarations

- `Module.traceIdeal_le_of_surjective`, `Module.traceIdeal_of_surjective_to_ring`,
  `Module.traceIdeal_eq_range_eval`
- `Ideal.le_traceIdeal`, `Ideal.traceIdeal_coe_eq_mul_colon`,
  `Ideal.traceIdeal_eq_self_iff_colon_eq`, `Ideal.isRegular_coeIdeal_of_ne_bot`,
  `Ideal.isRegular_traceIdeal`, `Ideal.traceIdeal_traceIdeal`,
  `Ideal.traceIdeal_le_integralClosureIdeal_of_colon_le`
- `FractionalIdeal.colon_self_le_integralClosure`,
  `FractionalIdeal.colon_self_le_integralClosure_of_isNoetherianRing`,
  `FractionalIdeal.integralClosureFractionalIdeal`,
  `FractionalIdeal.integralClosureFractionalIdeal_def`,
  `FractionalIdeal.mem_integralClosureFractionalIdeal_iff`,
  `FractionalIdeal.isRegular_integralClosureFractionalIdeal`,
  `FractionalIdeal.one_le_integralClosureFractionalIdeal`,
  `FractionalIdeal.integralClosureFractionalIdeal_mul_self`
- `TauCeti.Algebra.coeIdeal_conductor_integralClosure_eq_colon`,
  `TauCeti.Algebra.isRegular_coeIdeal_conductor_integralClosure`,
  `TauCeti.Algebra.conductor_integralClosure_ne_bot`,
  `TauCeti.Algebra.conductor_integralClosure_mul_integralClosure`,
  `TauCeti.Algebra.one_colon_conductor_eq_integralClosure`,
  `TauCeti.Algebra.conductor_le_traceIdeal_of_mul_integralClosure_eq_spanSingleton`
- `Submodule.torsion_eq_ker_baseChange_fractionRing`,
  `LinearMap.ker_eq_torsion_of_finrank_eq_one`,
  `LinearMap.quotTorsionEquivRangeOfFinrankEqOne`,
  `LinearMap.quotTorsionEquivRangeOfFinrankEqOne_apply_mk`
- `Module.traceIdeal_int_self`, `Module.traceIdeal_int_zmod_two`,
  `Module.traceIdeal_int_span_two`,
  `TauCeti.Algebra.conductor_integralClosure_powerSeries_rat`

## Source correspondence

Layer 3 library module supporting commutative-algebraic trace ideal and conductor calculations.
-/

@[expose] public section

open scoped nonZeroDivisors TensorProduct

/-! ### 1. Module Trace Ideal Complements -/

namespace Module

section SurjectionAndEval

variable {R M N : Type*}

/-- Contravariance of `Module.traceIdeal` along surjections: if `f : M →ₗ[R] N` is surjective,
then `traceIdeal R N ≤ traceIdeal R M`. -/
theorem traceIdeal_le_of_surjective [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    traceIdeal R N ≤ traceIdeal R M := by
  rw [traceIdeal_le_iff]
  intro φ n
  obtain ⟨m, rfl⟩ := hf n
  exact apply_mem_traceIdeal (φ.comp f) m

/-- If there exists a surjective `R`-linear functional `M →ₗ[R] R`, then `traceIdeal R M = ⊤`. -/
theorem traceIdeal_of_surjective_to_ring [Semiring R] [AddCommMonoid M] [Module R M]
    (h : ∃ f : M →ₗ[R] R, Function.Surjective f) :
    traceIdeal R M = ⊤ := by
  obtain ⟨f, hf⟩ := h
  exact eq_top_iff.mpr <| by
    simpa only [traceIdeal_self] using traceIdeal_le_of_surjective f hf

/-- Over a commutative ring `R`, `Module.traceIdeal R M` equals the range of the canonical
evaluation map `M ⊗[R] (M →ₗ[R] R) →ₗ[R] R` sending `m ⊗ₜ φ ↦ φ m`. -/
theorem traceIdeal_eq_range_eval (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    traceIdeal R M =
      LinearMap.range
        (TensorProduct.lift (LinearMap.flip (LinearMap.id : Module.Dual R M →ₗ[R] M →ₗ[R] R))) := by
  refine le_antisymm ?_ ?_
  · rw [traceIdeal_le_iff]
    intro φ m
    exact ⟨m ⊗ₜ[R] φ, rfl⟩
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul m φ => exact apply_mem_traceIdeal φ m
    | add x y ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy

end SurjectionAndEval

end Module

/-! ### 2. Trace Ideals of Regular Ideals and Fractional-Ideal Colons -/

namespace Ideal

section IdealTrace

variable {R : Type*} [CommRing R]

/-- Every ideal `I` of a commutative ring `R` lies in its trace ideal `Module.traceIdeal R I`
via the canonical inclusion `I.subtype : I →ₗ[R] R`. -/
theorem le_traceIdeal (I : Ideal R) : I ≤ Module.traceIdeal R I := fun r hr ↦
  Module.apply_mem_traceIdeal I.subtype ⟨r, hr⟩

end IdealTrace

section RegularIdealTrace

variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] [IsFractionRing R Q]

/-- Auxiliary `R`-linear equivalence identifying an ideal `I : Ideal R` with its fractional ideal
image `(I : FractionalIdeal R⁰ Q)` inside `Q`. -/
private noncomputable def idealEquivCoeFractional (I : Ideal R) :
    I ≃ₗ[R] (I : FractionalIdeal R⁰ Q) :=
  LinearEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨algebraMap R Q x.1, FractionalIdeal.mem_coeIdeal_of_mem R⁰ x.2⟩
       map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
       map_smul' := fun r x ↦ Subtype.ext (by
         change algebraMap R Q (r * x.1) = r • algebraMap R Q x.1
         rw [map_mul, Algebra.smul_def]) } : I →ₗ[R] (I : FractionalIdeal R⁰ Q))
    ⟨fun _ _ h ↦ Subtype.ext (IsFractionRing.injective R Q (congrArg Subtype.val h)),
     fun y ↦ by
       obtain ⟨r, hr, hry⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp y.2
       exact ⟨⟨r, hr⟩, Subtype.ext hry⟩⟩

/-- Auxiliary `R`-linear equivalence identifying `R` with `(1 : FractionalIdeal R⁰ Q)` in `Q`. -/
private noncomputable def ringEquivOneFractional :
    R ≃ₗ[R] (1 : FractionalIdeal R⁰ Q) :=
  LinearEquiv.ofBijective
    ({ toFun := fun r ↦ ⟨algebraMap R Q r, (FractionalIdeal.mem_one_iff R⁰).mpr ⟨r, rfl⟩⟩
       map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
       map_smul' := fun r x ↦ Subtype.ext (by
         change algebraMap R Q (r * x) = r • algebraMap R Q x
         rw [map_mul, Algebra.smul_def]) } : R →ₗ[R] (1 : FractionalIdeal R⁰ Q))
    ⟨fun _ _ h ↦ IsFractionRing.injective R Q (congrArg Subtype.val h),
     fun y ↦ by
       obtain ⟨r, hry⟩ := (FractionalIdeal.mem_one_iff R⁰).mp y.2
       exact ⟨r, Subtype.ext hry⟩⟩

/-- **Kobayashi–Takahashi / Lindo formula**: for any regular ideal `I : Ideal R` in a commutative
ring `R` with total ring of fractions `Q`, the trace ideal `Module.traceIdeal R I` regarded as a
fractional ideal equals
`(I : FractionalIdeal R⁰ Q) * (PaperLib.FractionalIdeal.colon 1 I hI)`. -/
theorem traceIdeal_coe_eq_mul_colon (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ Q)) :
    ((Module.traceIdeal R I : Ideal R) : FractionalIdeal R⁰ Q) =
      (I : FractionalIdeal R⁰ Q) *
        PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q)
          (I : FractionalIdeal R⁰ Q) hI := by
  let IF : FractionalIdeal R⁰ Q := (I : FractionalIdeal R⁰ Q)
  let eI : I ≃ₗ[R] IF := idealEquivCoeFractional (Q := Q) I
  let e1 : R ≃ₗ[R] (1 : FractionalIdeal R⁰ Q) := ringEquivOneFractional (R := R) (Q := Q)
  let eHom := PaperLib.FractionalIdeal.colonLinearEquivHom (1 : FractionalIdeal R⁰ Q) IF hI
  refine le_antisymm ?_ ?_
  · rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule]
    intro z hz
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hz
    obtain ⟨n, φ, m, rfl⟩ := Module.mem_traceIdeal_iff.mp hr
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let ψ : IF →ₗ[R] (1 : FractionalIdeal R⁰ Q) :=
      (e1.toLinearMap.comp (φ i)).comp eI.symm.toLinearMap
    let q := eHom.symm ψ
    have hmul : (q : Q) * algebraMap R Q (m i).1 = algebraMap R Q (φ i (m i)) := by
      have h1 := PaperLib.FractionalIdeal.colonLinearEquivHom_symm_mul
        (1 : FractionalIdeal R⁰ Q) IF hI ψ (eI (m i))
      have heI : (eI (m i) : Q) = algebraMap R Q (m i).1 := rfl
      have hψ : (ψ (eI (m i)) : Q) = algebraMap R Q (φ i (m i)) := by
        change (e1 (φ i (eI.symm (eI (m i)))) : Q) = algebraMap R Q (φ i (m i))
        rw [eI.symm_apply_apply]
        rfl
      rwa [heI, hψ] at h1
    rw [← hmul]
    rw [mul_comm (I : FractionalIdeal R⁰ Q)]
    exact FractionalIdeal.mul_mem_mul q.2 (FractionalIdeal.mem_coeIdeal_of_mem R⁰ (m i).2)
  · rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
    Submodule.mul_le]
    intro y hy x hx
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    let ψ : IF →ₗ[R] (1 : FractionalIdeal R⁰ Q) := eHom ⟨x, hx⟩
    let φ : I →ₗ[R] R := (e1.symm.toLinearMap.comp ψ).comp eI.toLinearMap
    have hval : algebraMap R Q (φ ⟨a, ha⟩) = algebraMap R Q a * x := by
      have h1 : (e1 (φ ⟨a, ha⟩) : Q) = (ψ (eI ⟨a, ha⟩) : Q) := by
        simp [φ]
      have h2 : (ψ (eI ⟨a, ha⟩) : Q) = x * algebraMap R Q a := rfl
      rw [mul_comm]
      exact h1.trans h2
    rw [← hval]
    exact FractionalIdeal.mem_coeIdeal_of_mem R⁰ (Module.apply_mem_traceIdeal φ ⟨a, ha⟩)

/-- **Kobayashi–Takahashi / Lindo trace-ideal criterion**: a regular ideal `I : Ideal R` equals its
own trace ideal if and only if `(1 :_Q I) = (I :_Q I)`. -/
theorem traceIdeal_eq_self_iff_colon_eq (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ Q)) :
    Module.traceIdeal R I = I ↔
      PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) (I : FractionalIdeal R⁰ Q) hI =
        PaperLib.FractionalIdeal.colon
          (I : FractionalIdeal R⁰ Q) (I : FractionalIdeal R⁰ Q) hI := by
  let IF : FractionalIdeal R⁰ Q := (I : FractionalIdeal R⁰ Q)
  refine ⟨fun htr ↦ ?_, fun hcol ↦ ?_⟩
  · refine le_antisymm ?_ (PaperLib.FractionalIdeal.colon_mono_left
      (FractionalIdeal.coeIdeal_le_one (I := I)) IF hI)
    rw [PaperLib.FractionalIdeal.le_colon_iff hI, mul_comm,
      ← traceIdeal_coe_eq_mul_colon (Q := Q) I hI, htr]
  · refine le_antisymm ?_ (le_traceIdeal I)
    rw [← FractionalIdeal.coeIdeal_le_coeIdeal Q, traceIdeal_coe_eq_mul_colon (Q := Q) I hI, hcol,
      mul_comm]
    exact PaperLib.FractionalIdeal.mul_colon_le IF IF hI

/-- Over an integral domain `R`, every nonzero ideal `I` is regular in `Q = FractionRing R`. -/
theorem isRegular_coeIdeal_of_ne_bot [IsDomain R] {I : Ideal R} (hI : I ≠ ⊥) :
    PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ Q) := by
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  exact (PaperLib.FractionalIdeal.isRegular_coeIdeal_iff (Q := Q) I).mpr
    ⟨a, mem_nonZeroDivisors_of_ne_zero ha0, haI⟩

/-- For any regular ideal `I`, its trace ideal `Module.traceIdeal R I` is again regular. -/
theorem isRegular_traceIdeal (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ Q)) :
    PaperLib.FractionalIdeal.IsRegular
      ((Module.traceIdeal R I : Ideal R) : FractionalIdeal R⁰ Q) :=
  PaperLib.FractionalIdeal.IsRegular.mono hI
    ((FractionalIdeal.coeIdeal_le_coeIdeal Q).mpr (le_traceIdeal I))

/-- **Trace-ideal idempotence for regular ideals**: for any regular ideal `I : Ideal R`,
`(1 :_Q tr(I)) = (tr(I) :_Q tr(I)) = ((1 :_Q I) :_Q (1 :_Q I))`, and consequently
`Module.traceIdeal R (Module.traceIdeal R I) = Module.traceIdeal R I`. -/
theorem traceIdeal_traceIdeal (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ Q)) :
    Module.traceIdeal R (Module.traceIdeal R I) = Module.traceIdeal R I := by
  let IF : FractionalIdeal R⁰ Q := (I : FractionalIdeal R⁰ Q)
  let trI : Ideal R := Module.traceIdeal R I
  let trIF : FractionalIdeal R⁰ Q := (trI : FractionalIdeal R⁰ Q)
  have htrI : PaperLib.FractionalIdeal.IsRegular trIF := isRegular_traceIdeal (Q := Q) I hI
  rw [traceIdeal_eq_self_iff_colon_eq (Q := Q) trI htrI]
  refine le_antisymm ?_ (PaperLib.FractionalIdeal.colon_mono_left
    (FractionalIdeal.coeIdeal_le_one (I := trI)) trIF htrI)
  rw [PaperLib.FractionalIdeal.le_colon_iff htrI]
  have htr_eq : trIF = IF * PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) IF hI :=
    traceIdeal_coe_eq_mul_colon (Q := Q) I hI
  have hle_col : (PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) trIF htrI) *
      (PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) IF hI) ≤
      PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) IF hI := by
    rw [PaperLib.FractionalIdeal.le_colon_iff hI, mul_assoc,
      mul_comm (PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) IF hI), ← htr_eq]
    exact PaperLib.FractionalIdeal.mul_colon_le 1 trIF htrI
  calc (PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) trIF htrI) * trIF
      = (PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) trIF htrI) *
          (IF * PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) IF hI) :=
        congrArg ((PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) trIF htrI) * ·)
          htr_eq
    _ = IF * ((PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) trIF htrI) *
          PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) IF hI) := by ring
    _ ≤ IF * PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) IF hI :=
        mul_le_mul_of_nonneg_left hle_col bot_le
    _ = trIF := htr_eq.symm

end RegularIdealTrace

section IntegralClosureTrace

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R` with `Rbar = integralClosure R (FractionRing R)`, if a regular
ideal `I` satisfies `(1 :_Q I) ⊆ Rbar`, then `Module.traceIdeal R I` is contained in the
contraction `(I.map (algebraMap R Rbar)).comap (algebraMap R Rbar)`. -/
theorem traceIdeal_le_integralClosureIdeal_of_colon_le (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R)))
    (hcol : ∀ q ∈ PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ (FractionRing R))
      (I : FractionalIdeal R⁰ (FractionRing R)) hI,
      q ∈ integralClosure R (FractionRing R)) :
    Module.traceIdeal R I ≤
      (I.map (algebraMap R ↥(integralClosure R (FractionRing R)))).comap
        (algebraMap R ↥(integralClosure R (FractionRing R))) := by
  let K := FractionRing R
  let Rbar := integralClosure R K
  intro r hr
  rw [Ideal.mem_comap]
  have hrF : algebraMap R K r ∈
      (I : FractionalIdeal R⁰ K) *
        PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K)
          (I : FractionalIdeal R⁰ K) hI := by
    rw [← traceIdeal_coe_eq_mul_colon (Q := K) I hI]
    exact FractionalIdeal.mem_coeIdeal_of_mem R⁰ hr
  have hsub : ((I : FractionalIdeal R⁰ K) : Submodule R K) *
      ((PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K)
        (I : FractionalIdeal R⁰ K) hI : FractionalIdeal R⁰ K) :
        Submodule R K) ≤
      ((I.map (algebraMap R ↥Rbar)).restrictScalars R).map Rbar.val.toLinearMap := by
    rw [Submodule.mul_le]
    intro y hy x hx
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    refine ⟨⟨x, hcol x hx⟩ * algebraMap R ↥Rbar a,
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha), ?_⟩
    simp [mul_comm]
  have hrMem : algebraMap R K r ∈
      ((I.map (algebraMap R ↥Rbar)).restrictScalars R).map Rbar.val.toLinearMap :=
    hsub (by rwa [← FractionalIdeal.coeToSubmodule_mul])
  obtain ⟨z, hz, hzr⟩ := Submodule.mem_map.mp hrMem
  have heq : algebraMap R ↥Rbar r = z :=
    Subtype.ext (by simpa [Subalgebra.coe_algebraMap] using hzr.symm)
  rwa [heq]

end IntegralClosureTrace

end Ideal

/-! ### 3. Determinant Trick for Endomorphism Colons and Normalization Conductors -/

namespace FractionalIdeal

section DeterminantTrick

variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] [IsFractionRing R Q]

/-- **Determinant trick for endomorphism colons**: for any regular finitely generated fractional
ideal `I` in `Q = FractionRing R`, every element of `(I :_Q I)` is integral over `R`, i.e.,
`(I :_Q I) ⊆ integralClosure R Q`. -/
theorem colon_self_le_integralClosure {I : FractionalIdeal R⁰ Q}
    (hI : PaperLib.FractionalIdeal.IsRegular I) (hfg : (I : Submodule R Q).FG) :
    ((PaperLib.FractionalIdeal.colon I I hI : FractionalIdeal R⁰ Q) : Set Q) ⊆
      (integralClosure R Q : Set Q) := by
  intro x hx
  rw [SetLike.mem_coe, mem_integralClosure_iff]
  let A' : Subalgebra R Q :=
    { carrier := (PaperLib.FractionalIdeal.colon I I hI : Set Q)
      mul_mem' := fun {a b} ha hb y hy ↦ by rw [mul_assoc]; exact ha _ (hb _ hy)
      one_mem' := fun y hy ↦ by simpa using hy
      add_mem' := fun {a b} ha hb ↦
        (PaperLib.FractionalIdeal.colon I I hI : Submodule R Q).add_mem ha hb
      zero_mem' := (PaperLib.FractionalIdeal.colon I I hI : Submodule R Q).zero_mem
      algebraMap_mem' := fun r y hy ↦ by
        rw [← Algebra.smul_def]; exact (I : Submodule R Q).smul_mem r hy }
  let f : A' →ₐ[R] Module.End R ↥(I : Submodule R Q) :=
    AlgHom.ofLinearMap
      { toFun := fun a ↦
          { toFun := fun y ↦ ⟨(a : Q) * (y : Q), a.2 y.1 y.2⟩
            map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
            map_smul' := fun r y ↦ Subtype.ext (by
              change (a : Q) * (r • (y : Q)) = r • ((a : Q) * (y : Q))
              rw [mul_smul_comm]) }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (add_mul _ _ _)
        map_smul' := fun r a ↦ LinearMap.ext fun y ↦ Subtype.ext (by
          change (r • (a : Q)) * (y : Q) = r • ((a : Q) * (y : Q))
          rw [smul_mul_assoc]) }
      (LinearMap.ext fun y ↦ Subtype.ext (one_mul (y : Q)))
      (fun a b ↦ LinearMap.ext fun y ↦ Subtype.ext (mul_assoc (a : Q) (b : Q) (y : Q)))
  have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext <| by
    obtain ⟨u, huI, hu⟩ := PaperLib.FractionalIdeal.isRegular_iff_exists_isUnit.mp hI
    have hval := congrArg (fun g : Module.End R ↥(I : Submodule R Q) ↦ (g ⟨u, huI⟩ : Q)) hab
    exact hu.mul_right_cancel hval
  have : Module.Finite R ↥(I : Submodule R Q) := Module.Finite.iff_fg.mpr hfg
  change IsIntegral R (A'.val ⟨x, hx⟩)
  rw [isIntegral_algHom_iff A'.val Subtype.val_injective, ← isIntegral_algHom_iff f hf_inj]
  exact Algebra.IsIntegral.isIntegral (R := R) (f ⟨x, hx⟩)

/-- Over a Noetherian commutative ring `R` with total ring of fractions `Q`, every regular
fractional ideal `I` is finitely generated, hence `(I :_Q I) ⊆ integralClosure R Q`. -/
theorem colon_self_le_integralClosure_of_isNoetherianRing [IsNoetherianRing R]
    {I : FractionalIdeal R⁰ Q} (hI : PaperLib.FractionalIdeal.IsRegular I) :
    ((PaperLib.FractionalIdeal.colon I I hI : FractionalIdeal R⁰ Q) : Set Q) ⊆
      (integralClosure R Q : Set Q) := by
  have : FaithfulSMul R Q :=
    ⟨fun h ↦ IsFractionRing.injective R Q (by simpa [Algebra.smul_def] using h 1)⟩
  have hnum : Module.Finite R I.num := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I.num)
  have hfin : Module.Finite R (I : Submodule R Q) :=
    Module.Finite.equiv (FractionalIdeal.equivNumOfIsLocalization I).symm
  exact colon_self_le_integralClosure hI (Module.Finite.iff_fg.mp hfin)

end DeterminantTrick

section IntegralClosureFractional

variable (R : Type*) [CommRing R]

/-- When `integralClosure R (FractionRing R)` is a finite `R`-module, it forms a fractional ideal
of `R` in `FractionRing R`. -/
noncomputable def integralClosureFractionalIdeal
    [Module.Finite R ↥(integralClosure R (FractionRing R))] :
    FractionalIdeal R⁰ (FractionRing R) :=
  ⟨(integralClosure R (FractionRing R)).toSubmodule,
    FractionalIdeal.isFractional_of_fg (Module.Finite.iff_fg.mp inferInstance)⟩

/-- Definitional unfolding of `FractionalIdeal.integralClosureFractionalIdeal`. -/
theorem integralClosureFractionalIdeal_def
    [Module.Finite R ↥(integralClosure R (FractionRing R))] :
    (integralClosureFractionalIdeal R : Submodule R (FractionRing R)) =
      (integralClosure R (FractionRing R)).toSubmodule :=
  rfl

/-- Membership characterization of `FractionalIdeal.integralClosureFractionalIdeal`. -/
@[simp, grind =]
theorem mem_integralClosureFractionalIdeal_iff
    [Module.Finite R ↥(integralClosure R (FractionRing R))] {x : FractionRing R} :
    x ∈ integralClosureFractionalIdeal R ↔ x ∈ integralClosure R (FractionRing R) :=
  Iff.rfl

/-- `integralClosureFractionalIdeal R` contains `1`, hence is regular. -/
theorem isRegular_integralClosureFractionalIdeal
    [Module.Finite R ↥(integralClosure R (FractionRing R))] :
    PaperLib.FractionalIdeal.IsRegular (integralClosureFractionalIdeal R) :=
  PaperLib.FractionalIdeal.isRegular_iff_exists_isUnit.mpr
    ⟨1, (integralClosure R (FractionRing R)).one_mem, isUnit_one⟩

/-- `1 ≤ integralClosureFractionalIdeal R`. -/
theorem one_le_integralClosureFractionalIdeal
    [Module.Finite R ↥(integralClosure R (FractionRing R))] :
    1 ≤ integralClosureFractionalIdeal R := fun x hx ↦ by
  obtain ⟨r, rfl⟩ := (mem_one_iff R⁰).mp hx
  exact (integralClosure R (FractionRing R)).algebraMap_mem r

/-- `integralClosureFractionalIdeal R` is idempotent under fractional ideal multiplication. -/
@[simp]
theorem integralClosureFractionalIdeal_mul_self
    [Module.Finite R ↥(integralClosure R (FractionRing R))] :
    integralClosureFractionalIdeal R * integralClosureFractionalIdeal R =
      integralClosureFractionalIdeal R := by
  refine le_antisymm ?_ ?_
  · rw [← coeToSubmodule_le_coeToSubmodule, coeToSubmodule_mul, Submodule.mul_le]
    intro x hx y hy
    exact (integralClosure R (FractionRing R)).mul_mem hx hy
  · simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_integralClosureFractionalIdeal R) bot_le

end IntegralClosureFractional

end FractionalIdeal

namespace TauCeti.Algebra

section NormalizationConductor

variable (R : Type*) [CommRing R]

/-- For a commutative ring `R` whose normalization `Rbar = integralClosure R (FractionRing R)` is
module-finite over `R`, the fractional ideal of the conductor `TauCeti.Algebra.conductor R Rbar`
coincides with `(1 :_Q Rbar)`. -/
theorem coeIdeal_conductor_integralClosure_eq_colon
    [Module.Finite R ↥(integralClosure R (FractionRing R))] :
    ((conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
        FractionalIdeal R⁰ (FractionRing R)) =
      PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ (FractionRing R))
        (FractionalIdeal.integralClosureFractionalIdeal R)
        (FractionalIdeal.isRegular_integralClosureFractionalIdeal R) := by
  let K := FractionRing R
  let Rbar := integralClosure R K
  ext x
  rw [FractionalIdeal.mem_coeIdeal, PaperLib.FractionalIdeal.mem_colon_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩ y hy
    obtain ⟨c, hc⟩ := (mem_conductor_iff.mp ha) ⟨y, hy⟩
    refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨c, ?_⟩
    simpa [Subalgebra.coe_algebraMap] using congrArg Subtype.val hc
  · intro hx
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff R⁰).mp (hx 1 Rbar.one_mem)
    have hax : algebraMap R K a = x := by simpa using ha
    refine ⟨a, mem_conductor_iff.mpr fun y ↦ ?_, hax⟩
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff R⁰).mp (hx y.1 y.2)
    refine ⟨c, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, hax]
    exact hc

/-- The conductor of a module-finite normalization `integralClosure R (FractionRing R)` is a
regular ideal in `FractionRing R`. -/
theorem isRegular_coeIdeal_conductor_integralClosure
    [Module.Finite R ↥(integralClosure R (FractionRing R))] :
    PaperLib.FractionalIdeal.IsRegular
      ((conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
        FractionalIdeal R⁰ (FractionRing R)) := by
  rw [coeIdeal_conductor_integralClosure_eq_colon R]
  exact PaperLib.FractionalIdeal.IsRegular.colon PaperLib.FractionalIdeal.isRegular_one
    (FractionalIdeal.isRegular_integralClosureFractionalIdeal R)

/-- Over an integral domain `R` with module-finite normalization
`Rbar = integralClosure R (FractionRing R)`, the conductor `TauCeti.Algebra.conductor R Rbar` is
nonzero. -/
theorem conductor_integralClosure_ne_bot [IsDomain R]
    [Module.Finite R ↥(integralClosure R (FractionRing R))] :
    conductor R ↥(integralClosure R (FractionRing R)) ≠ ⊥ := by
  obtain ⟨r, hr0, hrc⟩ := (PaperLib.FractionalIdeal.isRegular_coeIdeal_iff
    (Q := FractionRing R) (conductor R ↥(integralClosure R (FractionRing R)))).mp
    (isRegular_coeIdeal_conductor_integralClosure R)
  intro hbot
  rw [hbot, Ideal.mem_bot] at hrc
  exact nonZeroDivisors.coe_ne_zero ⟨r, hr0⟩ hrc

/-- The conductor of a module-finite normalization `Rbar = integralClosure R (FractionRing R)` is
closed under multiplication by `Rbar` as fractional ideals: `𝔠 * Rbar = 𝔠`. -/
theorem conductor_integralClosure_mul_integralClosure
    [Module.Finite R ↥(integralClosure R (FractionRing R))] :
    ((conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
        FractionalIdeal R⁰ (FractionRing R)) *
      FractionalIdeal.integralClosureFractionalIdeal R =
      ((conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
        FractionalIdeal R⁰ (FractionRing R)) := by
  let S := FractionalIdeal.integralClosureFractionalIdeal R
  have hS : PaperLib.FractionalIdeal.IsRegular S :=
    FractionalIdeal.isRegular_integralClosureFractionalIdeal R
  rw [coeIdeal_conductor_integralClosure_eq_colon R]
  refine le_antisymm ?_ ?_
  · rw [PaperLib.FractionalIdeal.le_colon_iff hS, mul_assoc,
      FractionalIdeal.integralClosureFractionalIdeal_mul_self R]
    exact PaperLib.FractionalIdeal.mul_colon_le 1 S hS
  · simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (FractionalIdeal.one_le_integralClosureFractionalIdeal R) bot_le

/-- Over a Noetherian ring `R` with module-finite normalization
`Rbar = integralClosure R (FractionRing R)`, the fractional colon `(1 :_Q 𝔠)` of the conductor
equals `Rbar`. -/
theorem one_colon_conductor_eq_integralClosure [IsNoetherianRing R]
    [Module.Finite R ↥(integralClosure R (FractionRing R))] :
    PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ (FractionRing R))
        ((conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
          FractionalIdeal R⁰ (FractionRing R))
        (isRegular_coeIdeal_conductor_integralClosure R) =
      FractionalIdeal.integralClosureFractionalIdeal R := by
  let K := FractionRing R
  let S := FractionalIdeal.integralClosureFractionalIdeal R
  let cF : FractionalIdeal R⁰ K :=
    ((conductor R ↥(integralClosure R K) : Ideal R) : FractionalIdeal R⁰ K)
  have hS : PaperLib.FractionalIdeal.IsRegular S :=
    FractionalIdeal.isRegular_integralClosureFractionalIdeal R
  have hcF : PaperLib.FractionalIdeal.IsRegular cF :=
    isRegular_coeIdeal_conductor_integralClosure R
  refine le_antisymm ?_ ?_
  · have hcc : PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K) cF hcF =
        PaperLib.FractionalIdeal.colon cF cF hcF := by
      have hmul : cF * S = cF := conductor_integralClosure_mul_integralClosure R
      have h2 : PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K) S hS = cF :=
        (coeIdeal_conductor_integralClosure_eq_colon R).symm
      ext x
      rw [PaperLib.FractionalIdeal.mem_colon_iff, PaperLib.FractionalIdeal.mem_colon_iff]
      exact ⟨fun hx y hy ↦ by
          rw [← h2, PaperLib.FractionalIdeal.mem_colon_iff]
          intro z hz
          rw [mul_assoc]
          exact hx (y * z) (hmul ▸ FractionalIdeal.mul_mem_mul hy hz),
        fun hx y hy ↦ FractionalIdeal.coeIdeal_le_one (hx y hy)⟩
    intro x hx
    rw [hcc] at hx
    exact FractionalIdeal.colon_self_le_integralClosure_of_isNoetherianRing hcF hx
  · rw [PaperLib.FractionalIdeal.le_colon_iff hcF, mul_comm,
      conductor_integralClosure_mul_integralClosure R]
    exact FractionalIdeal.coeIdeal_le_one

/-- Whenever a regular ideal `I` of `R` admits a principal reduction `x ∈ I` over a module-finite
normalization `Rbar = integralClosure R (FractionRing R)` (meaning `I * Rbar = (x) * Rbar`), the
conductor `TauCeti.Algebra.conductor R Rbar` is contained in `Module.traceIdeal R I`. -/
theorem conductor_le_traceIdeal_of_mul_integralClosure_eq_spanSingleton
    [Module.Finite R ↥(integralClosure R (FractionRing R))]
    {I : Ideal R}
      (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R)))
    {x : R} (hxI : x ∈ I) (hx0 : x ∈ R⁰)
    (hred : (I : FractionalIdeal R⁰ (FractionRing R)) *
        FractionalIdeal.integralClosureFractionalIdeal R =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R (FractionRing R) x) *
        FractionalIdeal.integralClosureFractionalIdeal R) :
    conductor R ↥(integralClosure R (FractionRing R)) ≤ Module.traceIdeal R I := by
  let K := FractionRing R
  let S := FractionalIdeal.integralClosureFractionalIdeal R
  let IF : FractionalIdeal R⁰ K := (I : FractionalIdeal R⁰ K)
  let cF : FractionalIdeal R⁰ K :=
    ((conductor R ↥(integralClosure R K) : Ideal R) : FractionalIdeal R⁰ K)
  let ux : Kˣ := (IsLocalization.map_units K ⟨x, hx0⟩).unit
  let I0 : FractionalIdeal R⁰ K := FractionalIdeal.spanSingleton R⁰ (↑ux⁻¹ : K) * IF
  have hS : PaperLib.FractionalIdeal.IsRegular S :=
    FractionalIdeal.isRegular_integralClosureFractionalIdeal R
  have hI0_reg : PaperLib.FractionalIdeal.IsRegular I0 :=
    PaperLib.FractionalIdeal.IsRegular.spanSingleton_mul hI ux⁻¹
  have hone_le_I0 : 1 ≤ I0 := by
    rw [FractionalIdeal.one_le]
    have hmul : (↑ux⁻¹ : K) * algebraMap R K x = 1 := by
      change (↑ux⁻¹ : K) * (ux : K) = 1; exact Units.inv_mul ux
    exact hmul ▸ FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self R⁰ (↑ux⁻¹ : K))
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hxI)
  have hI0_le_S : I0 ≤ S := by
    have h1 : I0 ≤ I0 * S := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (FractionalIdeal.one_le_integralClosureFractionalIdeal R) bot_le
    have h2 : I0 * S = S := by
      dsimp only [I0]
      rw [mul_assoc, hred, ← mul_assoc, ← map_mul]
      have hinv : (↑ux⁻¹ : K) * algebraMap R K x = 1 := by
        change (↑ux⁻¹ : K) * (ux : K) = 1; exact Units.inv_mul ux
      rw [hinv, map_one, one_mul]
    exact h2 ▸ h1
  have hcF_le_col : cF ≤ PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K) I0 hI0_reg := by
    rw [show cF = PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K) S hS from
      coeIdeal_conductor_integralClosure_eq_colon R]
    exact PaperLib.FractionalIdeal.colon_antitone_right 1 hI0_reg hS hI0_le_S
  have hcol_I0 : PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K) I0 hI0_reg =
      FractionalIdeal.spanSingleton R⁰ (ux : K) *
        PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K) IF hI := by
    simpa only [inv_inv] using
      PaperLib.FractionalIdeal.colon_spanSingleton_mul 1 IF hI ux⁻¹
  rw [← FractionalIdeal.coeIdeal_le_coeIdeal K, Ideal.traceIdeal_coe_eq_mul_colon (Q := K) I hI]
  calc cF = 1 * cF := (one_mul cF).symm
    _ ≤ I0 * PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K) I0 hI0_reg :=
        mul_le_mul hone_le_I0 hcF_le_col bot_le bot_le
    _ = (FractionalIdeal.spanSingleton R⁰ (↑ux⁻¹ : K) * IF) *
          (FractionalIdeal.spanSingleton R⁰ (ux : K) *
            PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K) IF hI) := by
        rw [hcol_I0]
    _ = (FractionalIdeal.spanSingleton R⁰ (↑ux⁻¹ : K) *
          FractionalIdeal.spanSingleton R⁰ (ux : K)) *
          (IF * PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K) IF hI) := by ring
    _ = IF * PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ K) IF hI := by
        rw [← map_mul, Units.inv_mul, map_one, one_mul]

end NormalizationConductor

end TauCeti.Algebra

/-! ### 4. Torsion Submodule and Rank-One Functionals over an Integral Domain -/

section TorsionBaseChange

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, the torsion submodule `Submodule.torsion R M` coincides with the
kernel of the canonical base-change map `m ↦ 1 ⊗ₜ m : M →ₗ[R] FractionRing R ⊗[R] M`. -/
theorem Submodule.torsion_eq_ker_baseChange_fractionRing :
    Submodule.torsion R M =
      LinearMap.ker (TensorProduct.mk R (FractionRing R) M 1) := by
  ext m
  rw [IsLocalizedModule.mem_ker_iff (S := R⁰)]
  simp only [Submodule.mem_torsion_iff]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.1, s.2, hs⟩, fun ⟨r, hr, hrm⟩ ↦ ⟨⟨r, hr⟩, hrm⟩⟩

end TorsionBaseChange

section RankOneTorsion

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

/-- **Rank-one kernel-torsion theorem**: if `R` is an integral domain, `M` is an `R`-module of
generic rank `1` (`Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) = 1`), and
`f : M →ₗ[R] R` is nonzero, then `LinearMap.ker f = Submodule.torsion R M`. -/
theorem LinearMap.ker_eq_torsion_of_finrank_eq_one
    (hrank : Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) = 1)
    {f : M →ₗ[R] R} (hf : f ≠ 0) :
    LinearMap.ker f = Submodule.torsion R M := by
  let K := FractionRing R
  let g : K ⊗[R] M →ₗ[K] K := (TensorProduct.AlgebraTensorModule.rid R K K).toLinearMap.comp
    (f.baseChange K)
  have hg_tmul (c : K) (m : M) : g (c ⊗ₜ[R] m) = c * algebraMap R K (f m) := by
    change TensorProduct.AlgebraTensorModule.rid R K K (c ⊗ₜ[R] f m) = _
    simp [Algebra.smul_def, mul_comm]
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hf
    ext m
    have h0 : g ((1 : K) ⊗ₜ[R] m) = 0 := by rw [hg0]; rfl
    rw [hg_tmul, one_mul] at h0
    exact IsFractionRing.injective R K (h0.trans (map_zero _).symm)
  have hg_inj : Function.Injective g := by
    obtain ⟨v, hv0, hvspan⟩ := (finrank_eq_one_iff' (K := K) (V := K ⊗[R] M)).mp hrank
    have hgv_ne : g v ≠ 0 := by
      intro hgv
      apply hg_ne
      refine LinearMap.ext fun w ↦ ?_
      obtain ⟨c, rfl⟩ := hvspan w
      rw [map_smul, hgv, smul_zero, LinearMap.zero_apply]
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    obtain ⟨c, rfl⟩ := hvspan w
    rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at hw
    rw [(mul_eq_zero.mp hw).resolve_right hgv_ne, zero_smul]
    exact Submodule.zero_mem _
  rw [Submodule.torsion_eq_ker_baseChange_fractionRing]
  ext m
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  refine ⟨fun hfm ↦ ?_, fun hm0 ↦ ?_⟩
  · apply hg_inj
    rw [map_zero, TensorProduct.mk_apply, hg_tmul, hfm, map_zero, mul_zero]
  · have hgm : g ((1 : K) ⊗ₜ[R] m) = 0 := by
      change g (TensorProduct.mk R K M 1 m) = 0
      rw [hm0, map_zero]
    rw [hg_tmul, one_mul] at hgm
    exact IsFractionRing.injective R K (hgm.trans (map_zero _).symm)

/-- For a rank-one module `M` over an integral domain `R` and any nonzero `f : M →ₗ[R] R`, the
torsion-free quotient `M ⧸ Submodule.torsion R M` is canonically `R`-linearly isomorphic to the
ideal `LinearMap.range f`. -/
noncomputable def LinearMap.quotTorsionEquivRangeOfFinrankEqOne
    (hrank : Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) = 1)
    {f : M →ₗ[R] R} (hf : f ≠ 0) :
    (M ⧸ Submodule.torsion R M) ≃ₗ[R] LinearMap.range f :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.ker_eq_torsion_of_finrank_eq_one hrank hf).symm).trans
    f.quotKerEquivRange

/-- Evaluating `LinearMap.quotTorsionEquivRangeOfFinrankEqOne` on `mk m` yields `⟨f m, _⟩`. -/
@[simp, grind =]
theorem LinearMap.quotTorsionEquivRangeOfFinrankEqOne_apply_mk
    (hrank : Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) = 1)
    {f : M →ₗ[R] R} (hf : f ≠ 0) (m : M) :
    (LinearMap.quotTorsionEquivRangeOfFinrankEqOne hrank hf (Submodule.Quotient.mk m) : R) = f m :=
  rfl

end RankOneTorsion

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete witness over `ℤ`: `Module.traceIdeal ℤ ℤ = ⊤`. -/
theorem Module.traceIdeal_int_self : Module.traceIdeal ℤ ℤ = ⊤ :=
  Module.traceIdeal_self

/-- Concrete torsion witness over `ℤ`: `Module.traceIdeal ℤ (ZMod 2) = ⊥`. -/
theorem Module.traceIdeal_int_zmod_two : Module.traceIdeal ℤ (ZMod 2) = ⊥ := by
  rw [eq_bot_iff, Module.traceIdeal_le_iff]
  intro φ x
  have h2 : (2 : ℤ) * φ x = 0 := by
    have hx : (2 : ℤ) • x = 0 := by
      have : ((2 : ℕ) : ZMod 2) = 0 := by decide
      simpa [zsmul_eq_mul] using congrArg (· * x) this
    have hmap : (2 : ℤ) • φ x = 0 := by rw [← map_smul, hx, map_zero]
    simpa only [smul_eq_mul] using hmap
  exact Ideal.mem_bot.mpr ((mul_eq_zero.mp h2).resolve_left (by decide))

/-- Concrete principal-ideal witness over `ℤ`: `Module.traceIdeal ℤ (Ideal.span {(2 : ℤ)}) = ⊤`. -/
theorem Module.traceIdeal_int_span_two :
    Module.traceIdeal ℤ (Ideal.span {(2 : ℤ)}) = ⊤ := by
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let e : ℤ ≃ₗ[ℤ] I :=
    LinearEquiv.ofBijective
      ({ toFun := fun n ↦ ⟨2 * n, Ideal.mem_span_singleton.mpr ⟨n, rfl⟩⟩
         map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
         map_smul' := fun r n ↦ Subtype.ext (by
           change 2 * (r * n) = r * (2 * n); ring) } : ℤ →ₗ[ℤ] I)
      ⟨fun a b h ↦ by
         have hval : (2 : ℤ) * a = 2 * b := congrArg Subtype.val h
         omega,
       fun ⟨y, hy⟩ ↦ by
         obtain ⟨n, hn⟩ := Ideal.mem_span_singleton.mp hy
         exact ⟨n, Subtype.ext hn.symm⟩⟩
  exact (Module.traceIdeal_congr e).symm.trans Module.traceIdeal_self

/-- Concrete DVR witness over `PowerSeries ℚ`: since `PowerSeries ℚ` is integrally closed, the
conductor of its normalization is `⊤`. -/
theorem TauCeti.Algebra.conductor_integralClosure_powerSeries_rat :
    TauCeti.Algebra.conductor (PowerSeries ℚ)
      ↥(integralClosure (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))) = ⊤ := by
  rw [TauCeti.Algebra.conductor_eq_top_iff]
  intro ⟨x, hx⟩
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing (PowerSeries ℚ))).mp inferInstance
    ((mem_integralClosure_iff (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))).mp hx)
  exact ⟨r, Subtype.ext hr⟩

end Witnesses
