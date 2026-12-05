module

public import PaperLib.Algebra.KoszulTateResolutions.DividedPowerShift
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.Data.Finsupp.Multiset
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.DividedPowerAlgebra.TensorPower

/-!
# The Divided-Power Koszul–de Rham Complex and Characteristic-Free Poincaré Lemma

In prime characteristic `p`, polynomial de Rham cohomology fails the Poincaré lemma because
`d(x_i^p) = p x_i^{p-1} dx_i = 0` obstructs integrating `x_i^{p-1} dx_i`. Replacing polynomials by
divided powers restores `d_DP(γ_{n+1}(e_i)) = γ_n(e_i) ⊗ e_i` with unit coefficient `1`, making the
divided-power Koszul–de Rham complex acyclic in all positive degrees over every commutative ring.

1. **Intrinsic calculus**: `kaehlerDP R M` extends via `dpDeRhamWedge` to `dpDeRhamDiff R M`
   (`d_DP`), anticommuting with `dpExteriorParityInvolution`, obeying graded Leibniz rules and
   `d_DP² = 0`, and inducing `dpDeRhamDegreeDiff`, `dpDeRhamCohomology`, and `dpDeRhamCohomologyMk`.
2. **Coordinate Poincaré homotopy**: on `M = (Fin r → R)`, `piBasis`, `dpKoszulBasis` (`ω_{ν, S}`),
   `dpFirstActiveIndex`, `dpAugmentationProj` (`π₀`), and `dpPoincareHomotopy` (`h_DP`) satisfy
   `d_DP ∘ h_DP + h_DP ∘ d_DP = id - π₀`, yielding `H⁰ ≃ₗ[R] R` and `H^{q+1} = 0`.

## Main declarations

- `DividedPowerAlgebra.dpExteriorParityInvolution`, `DividedPowerAlgebra.dpDeRhamWedge`,
  `DividedPowerAlgebra.dpDeRhamDiff`, `DividedPowerAlgebra.dpDeRhamDegreeDiff`,
  `DividedPowerAlgebra.dpDeRhamExactSubmodule`, `DividedPowerAlgebra.dpDeRhamCohomologySubmodule`,
  `DividedPowerAlgebra.dpDeRhamCohomology`, `DividedPowerAlgebra.dpDeRhamCohomologyMk`.
- `DividedPowerAlgebra.piBasis`, `DividedPowerAlgebra.dpKoszulBasis`,
  `DividedPowerAlgebra.dpKoszulDegreeBasis`, `DividedPowerAlgebra.dpFirstActiveIndex`,
  `DividedPowerAlgebra.dpAugmentationProj`, `DividedPowerAlgebra.dpPoincareHomotopy`,
  `DividedPowerAlgebra.dpPoincareDegreeHomotopy`, `DividedPowerAlgebra.dpDeRhamCohomologyZeroEquiv`,
  `DividedPowerAlgebra.instSubsingletonDPDeRhamCohomologySucc`.
-/

public section

open Module TauCeti.ExteriorAlgebra
open scoped TensorProduct

section PrivateHelpers
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma zunits_neg_one_pow_smul (n : ℕ) (x : M) : ((-1 : ℤˣ) ^ n) • x = (-1 : R) ^ n • x := by
  rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
end PrivateHelpers

namespace DividedPowerAlgebra

/-- Commutative ring structure on `DividedPowerAlgebra R M` over a commutative ring `R`. -/
noncomputable scoped instance instCommRing {R M : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] : CommRing (DividedPowerAlgebra R M) :=
  inferInstanceAs (CommRing (DividedPowerAlgebra.ringCon R M).Quotient)

section IntrinsicCalculus
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The exterior parity involution `id ⊗ involute` on `Γ_R(M) ⊗[R] ExteriorAlgebra R M`. -/
@[expose] noncomputable def dpExteriorParityInvolution :
    (DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M) ≃ₐ[R]
      (DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M) :=
  Algebra.TensorProduct.congr
    (AlgEquiv.refl : DividedPowerAlgebra R M ≃ₐ[R] DividedPowerAlgebra R M)
    (CliffordAlgebra.involuteEquiv (Q := (0 : QuadraticForm R M)))

/-- The `R`-linear wedge map sending `(f ⊗ₜ m) ⊗ₜ η` to `f ⊗ₜ (ExteriorAlgebra.ι R m * η)`. -/
@[expose] noncomputable def dpDeRhamWedge :
    ((DividedPowerAlgebra R M ⊗[R] M) ⊗[R] ExteriorAlgebra R M) →ₗ[R]
      (DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M) :=
  TensorProduct.map LinearMap.id
    (TensorProduct.lift (LinearMap.mul R (ExteriorAlgebra R M) ∘ₗ ExteriorAlgebra.ι R)) ∘ₗ
    (TensorProduct.assoc R (DividedPowerAlgebra R M) M (ExteriorAlgebra R M)).toLinearMap

/-- Universal divided-power Koszul–de Rham differential `d_DP(f ⊗ₜ η) = kaehlerDP R M f ∧ η`. -/
@[expose] noncomputable def dpDeRhamDiff :
    (DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M) →ₗ[R]
      (DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M) :=
  dpDeRhamWedge R M ∘ₗ TensorProduct.map (kaehlerDP R M).toLinearMap LinearMap.id

variable {R M}

/-- Definitional equation for `dpExteriorParityInvolution R M` as `id ⊗ involute`. -/
theorem dpExteriorParityInvolution_def : dpExteriorParityInvolution R M =
    Algebra.TensorProduct.congr
      (AlgEquiv.refl : DividedPowerAlgebra R M ≃ₐ[R] DividedPowerAlgebra R M)
      (CliffordAlgebra.involuteEquiv (Q := (0 : QuadraticForm R M))) := rfl

/-- Definitional formula for `dpDeRhamWedge R M`. -/
theorem dpDeRhamWedge_def : dpDeRhamWedge R M =
    TensorProduct.map LinearMap.id
      (TensorProduct.lift (LinearMap.mul R (ExteriorAlgebra R M) ∘ₗ ExteriorAlgebra.ι R)) ∘ₗ
      (TensorProduct.assoc R (DividedPowerAlgebra R M) M (ExteriorAlgebra R M)).toLinearMap := rfl

/-- Definitional composition formula for `dpDeRhamDiff R M`. -/
theorem dpDeRhamDiff_def : dpDeRhamDiff R M =
    dpDeRhamWedge R M ∘ₗ TensorProduct.map (kaehlerDP R M).toLinearMap LinearMap.id := rfl

/-- Action of `dpExteriorParityInvolution R M` on a pure tensor `f ⊗ₜ[R] η`. -/
@[simp, grind =] theorem dpExteriorParityInvolution_tmul (f : DividedPowerAlgebra R M)
    (η : ExteriorAlgebra R M) : dpExteriorParityInvolution R M (f ⊗ₜ[R] η) =
      f ⊗ₜ[R] CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) η := rfl

/-- `dpExteriorParityInvolution R M` is self-inverse as an `R`-algebra equivalence. -/
@[simp, grind =] theorem dpExteriorParityInvolution_symm :
    (dpExteriorParityInvolution R M).symm = dpExteriorParityInvolution R M := by
  ext z; induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- Applying `dpExteriorParityInvolution R M` twice returns the original element. -/
@[simp, grind =] theorem dpExteriorParityInvolution_apply_apply
    (z : DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    dpExteriorParityInvolution R M (dpExteriorParityInvolution R M z) = z := by
  conv_lhs => rw [← dpExteriorParityInvolution_symm]
  exact (dpExteriorParityInvolution R M).symm_apply_apply z

/-- Action of `dpDeRhamWedge R M` on a pure tensor `(f ⊗ₜ[R] m) ⊗ₜ[R] η`. -/
@[simp, grind =] theorem dpDeRhamWedge_tmul_tmul (f : DividedPowerAlgebra R M) (m : M)
    (η : ExteriorAlgebra R M) :
    dpDeRhamWedge R M ((f ⊗ₜ[R] m) ⊗ₜ[R] η) = f ⊗ₜ[R] (ExteriorAlgebra.ι R m * η) := rfl

/-- Action of `dpDeRhamDiff R M` on a pure tensor `f ⊗ₜ[R] η` via `kaehlerDP`. -/
theorem dpDeRhamDiff_tmul (f : DividedPowerAlgebra R M) (η : ExteriorAlgebra R M) :
    dpDeRhamDiff R M (f ⊗ₜ[R] η) = dpDeRhamWedge R M (kaehlerDP R M f ⊗ₜ[R] η) := rfl

/-- `dpDeRhamDiff R M` annihilates `1 ⊗ₜ[R] η`. -/
@[simp, grind =] theorem dpDeRhamDiff_one_tmul (η : ExteriorAlgebra R M) :
    dpDeRhamDiff R M (1 ⊗ₜ[R] η) = 0 := by
  rw [dpDeRhamDiff_tmul, Derivation.map_one_eq_zero, TensorProduct.zero_tmul, map_zero]

/-- `dpDeRhamDiff R M` annihilates scalar tensors `algebraMap R _ r ⊗ₜ[R] η`. -/
@[simp, grind =] theorem dpDeRhamDiff_algebraMap_tmul (r : R) (η : ExteriorAlgebra R M) :
    dpDeRhamDiff R M (algebraMap R (DividedPowerAlgebra R M) r ⊗ₜ[R] η) = 0 := by
  rw [dpDeRhamDiff_tmul, Derivation.map_algebraMap, TensorProduct.zero_tmul, map_zero]

/-- Divided-power derivative `d_DP(γ_{k+1}(m) ⊗ₜ η) = γ_k(m) ⊗ₜ (ι(m) * η)`. -/
@[simp, grind =] theorem dpDeRhamDiff_dp_succ_tmul (k : ℕ) (m : M) (η : ExteriorAlgebra R M) :
    dpDeRhamDiff R M (dp R (k + 1) m ⊗ₜ[R] η) = dp R k m ⊗ₜ[R] (ExteriorAlgebra.ι R m * η) := by
  rw [dpDeRhamDiff_tmul, kaehlerDP_dp_succ, dpDeRhamWedge_tmul_tmul]

/-- `dpDeRhamDiff` anticommutes with `dpExteriorParityInvolution`. -/
theorem dpExteriorParityInvolution_dpDeRhamDiff
    (z : DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    dpExteriorParityInvolution R M (dpDeRhamDiff R M z) =
      -dpDeRhamDiff R M (dpExteriorParityInvolution R M z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]; abel
  | tmul f η =>
    have hw (u : DividedPowerAlgebra R M ⊗[R] M) :
        dpExteriorParityInvolution R M (dpDeRhamWedge R M (u ⊗ₜ[R] η)) =
          -dpDeRhamWedge R M
            (u ⊗ₜ[R] CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) η) := by
      induction u using TensorProduct.inductionOn with
      | add _ _ hx hy =>
        rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, TensorProduct.add_tmul, map_add]; abel
      | tmul g m =>
        rw [dpDeRhamWedge_tmul_tmul, dpExteriorParityInvolution_tmul, map_mul]
        change g ⊗ₜ[R] (CliffordAlgebra.involute (CliffordAlgebra.ι 0 m) *
          CliffordAlgebra.involute η) = _
        rw [CliffordAlgebra.involute_ι, neg_mul, TensorProduct.tmul_neg, dpDeRhamWedge_tmul_tmul]
    exact hw (kaehlerDP R M f)

/-- Odd graded Leibniz rule for `dpDeRhamDiff` with respect to `dpExteriorParityInvolution`. -/
theorem dpDeRhamDiff_mul (α β : DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    dpDeRhamDiff R M (α * β) =
      dpDeRhamDiff R M α * β + dpExteriorParityInvolution R M α * dpDeRhamDiff R M β := by
  have hpure (f g : DividedPowerAlgebra R M) (ω η : ExteriorAlgebra R M) :
      dpDeRhamDiff R M ((f ⊗ₜ[R] ω) * (g ⊗ₜ[R] η)) =
        dpDeRhamDiff R M (f ⊗ₜ[R] ω) * (g ⊗ₜ[R] η) +
          dpExteriorParityInvolution R M (f ⊗ₜ[R] ω) * dpDeRhamDiff R M (g ⊗ₜ[R] η) := by
    have hw1 (u : DividedPowerAlgebra R M ⊗[R] M) :
        dpDeRhamWedge R M ((g • u) ⊗ₜ[R] (ω * η)) =
          dpDeRhamWedge R M (u ⊗ₜ[R] ω) * (g ⊗ₜ[R] η) := by
      induction u using TensorProduct.inductionOn with
      | add _ _ hx hy =>
        rw [smul_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add, add_mul,
          hx, hy]
      | tmul a m =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, dpDeRhamWedge_tmul_tmul, dpDeRhamWedge_tmul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm g a, mul_assoc]
    have hw2 (v : DividedPowerAlgebra R M ⊗[R] M) :
        dpDeRhamWedge R M ((f • v) ⊗ₜ[R] (ω * η)) =
          dpExteriorParityInvolution R M (f ⊗ₜ[R] ω) * dpDeRhamWedge R M (v ⊗ₜ[R] η) := by
      induction v using TensorProduct.inductionOn with
      | add _ _ hx hy =>
        rw [smul_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add, mul_add,
          hx, hy]
      | tmul b m =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, dpDeRhamWedge_tmul_tmul, dpDeRhamWedge_tmul_tmul,
          dpExteriorParityInvolution_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc,
          ExteriorAlgebra.ι_mul_eq_involute_mul, mul_assoc]
    rw [Algebra.TensorProduct.tmul_mul_tmul, dpDeRhamDiff_tmul, dpDeRhamDiff_tmul,
      dpDeRhamDiff_tmul, Derivation.leibniz, TensorProduct.add_tmul, map_add, hw1, hw2, add_comm]
  induction α using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [add_mul, map_add, hx, hy]; abel
  | tmul f ω =>
    induction β using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [mul_add, map_add, hx, hy]; abel
    | tmul g η => exact hpure f g ω η

/-- Graded Leibniz rule for `dpDeRhamDiff` when the first factor has exterior degree `q`. -/
theorem dpDeRhamDiff_mul_of_mem_exteriorPower {q : ℕ}
    {α : DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hα : α ∈ (⋀[R]^q M).baseChange (DividedPowerAlgebra R M))
    (β : DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    dpDeRhamDiff R M (α * β) =
      dpDeRhamDiff R M α * β + (-1 : R) ^ q • (α * dpDeRhamDiff R M β) := by
  rw [dpDeRhamDiff_mul, dpExteriorParityInvolution_def, involute_mem_baseChange hα, smul_mul_assoc]

/-- The divided-power Koszul–de Rham differential squares to zero over every commutative ring. -/
@[simp, grind =] theorem dpDeRhamDiff_dpDeRhamDiff
    (z : DividedPowerAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    dpDeRhamDiff R M (dpDeRhamDiff R M z) = 0 := by
  have htmul (f : DividedPowerAlgebra R M) :
      ∀ η : ExteriorAlgebra R M, dpDeRhamDiff R M (dpDeRhamDiff R M (f ⊗ₜ[R] η)) = 0 := by
    induction f using DividedPowerAlgebra.induction_on with
    | C _ => intro _; simp
    | add _ _ ha hb => intro _; rw [TensorProduct.add_tmul, map_add, map_add, ha, hb, add_zero]
    | dp a n m ha =>
      intro η
      have hprod : (a * dp R n m) ⊗ₜ[R] η =
          (a ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * (dp R n m ⊗ₜ[R] η) := by simp
      have hσa : dpExteriorParityInvolution R M (a ⊗ₜ[R] (1 : ExteriorAlgebra R M)) =
          a ⊗ₜ[R] (1 : ExteriorAlgebra R M) := by simp
      have hσda : dpExteriorParityInvolution R M
          (dpDeRhamDiff R M (a ⊗ₜ[R] (1 : ExteriorAlgebra R M))) =
          -dpDeRhamDiff R M (a ⊗ₜ[R] (1 : ExteriorAlgebra R M)) := by
        rw [dpExteriorParityInvolution_dpDeRhamDiff, hσa]
      have hdp : dpDeRhamDiff R M (dpDeRhamDiff R M (dp R n m ⊗ₜ[R] η)) = 0 := by
        rcases n with _ | _ | l
        · simp [dp_zero]
        · simp [dp_zero]
        · rw [dpDeRhamDiff_dp_succ_tmul, dpDeRhamDiff_dp_succ_tmul, ← mul_assoc,
            ExteriorAlgebra.ι_sq_zero, zero_mul, TensorProduct.tmul_zero]
      have hc : (-dpDeRhamDiff R M (a ⊗ₜ[R] (1 : ExteriorAlgebra R M)) +
          dpDeRhamDiff R M (a ⊗ₜ[R] (1 : ExteriorAlgebra R M))) = 0 := by abel
      rw [hprod, dpDeRhamDiff_mul, hσa, map_add, dpDeRhamDiff_mul, dpDeRhamDiff_mul, ha 1, hdp,
        hσda, hσa, zero_mul, zero_add, mul_zero, add_zero, ← add_mul, hc, zero_mul]
  induction z using TensorProduct.inductionOn with
  | tmul f η => exact htmul f η
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

private lemma dpDeRhamDiff_mem_baseChange_succ (q : ℕ) (f : DividedPowerAlgebra R M)
    (ω : ExteriorAlgebra R M) (hω : ω ∈ ⋀[R]^q M) :
    dpDeRhamDiff R M (f ⊗ₜ[R] ω) ∈ (⋀[R]^(q + 1) M).baseChange (DividedPowerAlgebra R M) := by
  rw [dpDeRhamDiff_tmul]
  have hw (u : DividedPowerAlgebra R M ⊗[R] M) :
      dpDeRhamWedge R M (u ⊗ₜ[R] ω) ∈ (⋀[R]^(q + 1) M).baseChange (DividedPowerAlgebra R M) := by
    induction u using TensorProduct.inductionOn with
    | tmul g m =>
      rw [dpDeRhamWedge_tmul_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem g (ι_mul_mem_exteriorPower m hω)
    | add _ _ hx hy => rw [TensorProduct.add_tmul, map_add]; exact add_mem hx hy
  exact hw (kaehlerDP R M f)

variable (R M) in
/-- Degree-`q` divided-power Koszul–de Rham differential `Ω^q_DP(M) →ₗ[R] Ω^{q+1}_DP(M)`. -/
noncomputable def dpDeRhamDegreeDiff (q : ℕ) :
    (DividedPowerAlgebra R M ⊗[R] ⋀[R]^q M) →ₗ[R] (DividedPowerAlgebra R M ⊗[R] ⋀[R]^(q + 1) M) :=
  liftExtDegree (dpDeRhamDiff R M) (dpDeRhamDiff_mem_baseChange_succ q)

/-- Compatibility of `dpDeRhamDegreeDiff` with the exterior-power subtype inclusion. -/
@[simp, grind =] theorem baseChange_subtype_dpDeRhamDegreeDiff (q : ℕ)
    (z : DividedPowerAlgebra R M ⊗[R] ⋀[R]^q M) :
    LinearMap.baseChange (DividedPowerAlgebra R M) (⋀[R]^(q + 1) M).subtype
        (dpDeRhamDegreeDiff R M q z) =
      dpDeRhamDiff R M (LinearMap.baseChange (DividedPowerAlgebra R M) (⋀[R]^q M).subtype z) :=
  baseChange_subtype_liftExtDegree (dpDeRhamDiff R M) (dpDeRhamDiff_mem_baseChange_succ q) z

/-- The degree-graded divided-power Koszul–de Rham differentials satisfy `d^{q+1} ∘ d^q = 0`. -/
@[simp, grind =] theorem dpDeRhamDegreeDiff_comp_self (q : ℕ) :
    dpDeRhamDegreeDiff R M (q + 1) ∘ₗ dpDeRhamDegreeDiff R M q = 0 := by
  refine LinearMap.ext fun z ↦ TauCeti.exteriorPower.baseChange_subtype_injective _ (q + 2) ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
    baseChange_subtype_dpDeRhamDegreeDiff, baseChange_subtype_dpDeRhamDegreeDiff,
    dpDeRhamDiff_dpDeRhamDiff]

variable (R M) in
/-- Coboundary submodule `B^q_DP(M)` (`⊥` at `0`, `range (dpDeRhamDegreeDiff R M q')` at
`q' + 1`). -/
@[expose] noncomputable def dpDeRhamExactSubmodule :
    ∀ q : ℕ, Submodule R (DividedPowerAlgebra R M ⊗[R] ⋀[R]^q M)
  | 0 => ⊥
  | q' + 1 => LinearMap.range (dpDeRhamDegreeDiff R M q')

/-- The degree-`0` coboundary submodule `dpDeRhamExactSubmodule R M 0` is `⊥`. -/
@[simp, grind =] theorem dpDeRhamExactSubmodule_zero : dpDeRhamExactSubmodule R M 0 = ⊥ := rfl

/-- The degree-`q + 1` coboundary submodule is `range (dpDeRhamDegreeDiff R M q)`. -/
@[simp, grind =] theorem dpDeRhamExactSubmodule_succ (q : ℕ) :
    dpDeRhamExactSubmodule R M (q + 1) = LinearMap.range (dpDeRhamDegreeDiff R M q) := rfl

variable (R M) in
/-- Cohomology submodule `Z^q_DP(M) / B^q_DP(M)` inside `(Γ_R(M) ⊗[R] ⋀[R]^q M) ⧸ B^q_DP(M)`. -/
@[expose] noncomputable def dpDeRhamCohomologySubmodule (q : ℕ) :
    Submodule R ((DividedPowerAlgebra R M ⊗[R] ⋀[R]^q M) ⧸ dpDeRhamExactSubmodule R M q) :=
  (LinearMap.ker (dpDeRhamDegreeDiff R M q)).map (dpDeRhamExactSubmodule R M q).mkQ

/-- Definitional formula for `dpDeRhamCohomologySubmodule R M q`. -/
theorem dpDeRhamCohomologySubmodule_def (q : ℕ) : dpDeRhamCohomologySubmodule R M q =
    (LinearMap.ker (dpDeRhamDegreeDiff R M q)).map (dpDeRhamExactSubmodule R M q).mkQ := rfl

variable (R M) in
/-- The `q`-th cohomology module `H^q(Ω^•_DP(M), d_DP)` of an `R`-module `M`. -/
noncomputable abbrev dpDeRhamCohomology (q : ℕ) : Type _ :=
  ↥(dpDeRhamCohomologySubmodule R M q)

/-- Cohomology class constructor `[z] ∈ H^q(Ω^•_DP(M), d_DP)` of a `d_DP`-cocycle `z`. -/
@[expose] noncomputable def dpDeRhamCohomologyMk {q : ℕ}
    (z : DividedPowerAlgebra R M ⊗[R] ⋀[R]^q M) (hz : dpDeRhamDegreeDiff R M q z = 0) :
    dpDeRhamCohomology R M q :=
  ⟨(dpDeRhamExactSubmodule R M q).mkQ z, z, hz, rfl⟩

/-- Underlying quotient element of `dpDeRhamCohomologyMk z hz`. -/
@[simp, grind =] theorem coe_dpDeRhamCohomologyMk {q : ℕ}
    (z : DividedPowerAlgebra R M ⊗[R] ⋀[R]^q M) (hz : dpDeRhamDegreeDiff R M q z = 0) :
    (dpDeRhamCohomologyMk z hz :
      (DividedPowerAlgebra R M ⊗[R] ⋀[R]^q M) ⧸ dpDeRhamExactSubmodule R M q) =
      (dpDeRhamExactSubmodule R M q).mkQ z := rfl

/-- Vanishing criterion for `dpDeRhamCohomologyMk z hz` as membership in
`dpDeRhamExactSubmodule R M q`. -/
@[simp, grind =] theorem dpDeRhamCohomologyMk_eq_zero_iff {q : ℕ}
    (z : DividedPowerAlgebra R M ⊗[R] ⋀[R]^q M) (hz : dpDeRhamDegreeDiff R M q z = 0) :
    dpDeRhamCohomologyMk z hz = 0 ↔ z ∈ dpDeRhamExactSubmodule R M q := by
  rw [← Subtype.coe_inj, coe_dpDeRhamCohomologyMk, ZeroMemClass.coe_zero, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
end IntrinsicCalculus

section FreeModulePoincare
variable {R : Type*} [CommRing R] {r : ℕ}

private noncomputable def dpBasisOfBasis {M κ : Type*} [AddCommGroup M] [Module R M]
    (b : Basis κ R M) : Basis (κ →₀ ℕ) R (DividedPowerAlgebra R M) := by
  classical
  refine Basis.mk (v := fun l : κ →₀ ℕ ↦ l.prod fun i k ↦ dp R k (b i)) ?_
    (le_of_eq (submodule_span_prod_dp_eq_top b.span_eq).symm)
  rw [LinearIndependent]; intro x y hxy; ext l
  let dl : ℕ := l.sum fun _ k ↦ k
  obtain ⟨w, hw⟩ := (Finsupp.exists_sum_single_eq_iff (n := dl) l).2 rfl
  let φ : DividedPowerAlgebra R M →ₗ[R] R :=
    Finsupp.lapply w ∘ₗ (Basis.piTensorProduct fun _ : Fin dl ↦ b).repr.toLinearMap ∘ₗ
      toTensorPower dl ∘ₗ homogeneousProj R M dl
  have hφ (m : κ →₀ ℕ) : φ (m.prod fun i k ↦ dp R k (b i)) = if m = l then 1 else 0 := by
    let dm : ℕ := m.sum fun _ k ↦ k
    have hprod : (m.prod fun i k ↦ dp R k (b i)) = ∏ j ∈ m.support, dp R (m j) (b j) := rfl
    by_cases hmd : dm = dl
    · have hmem := prod_dp_mem_homogeneousSubmodule_of_sum_finset_eq (R := R) m.support b m hmd
      have hproj : homogeneousProj R M dl (m.prod fun i k ↦ dp R k (b i)) =
          ⟨∏ j ∈ m.support, dp R (m j) (b j), hmem⟩ := by
        rw [homogeneousProj_apply, hprod, DirectSum.decompose_of_mem _ hmem, DirectSum.of_eq_same]
      change (Basis.piTensorProduct fun _ : Fin dl ↦ b).repr
        (toTensorPower dl (homogeneousProj R M dl (m.prod fun i k ↦ dp R k (b i)))) w = _
      rw [hproj, toTensorPower_prod_dp_eq_sum_tprod dl m.support b m le_rfl hmd,
        map_sum, Finsupp.finsetSum_apply]
      have hrepr (v : Fin dl → κ) : (Basis.piTensorProduct fun _ : Fin dl ↦ b).repr
          (PiTensorProduct.tprod R fun t ↦ b (v t)) w = if v = w then 1 else 0 := by
        rw [← Basis.piTensorProduct_apply, Basis.repr_self, Finsupp.single_apply]
      simp_rw [hrepr, Finset.sum_ite_eq', Finset.mem_filter, Fintype.mem_piFinset, hw]
      by_cases hml : m = l
      · subst hml; rw [ite_eq_left, ite_eq_left rfl]
        exact ⟨fun t ↦ Finsupp.mem_support_iff.mpr
          (hw ▸ Finsupp.sum_single_one_apply_ne_zero_iff.mpr ⟨t, rfl⟩), rfl⟩
      · rw [ite_eq_right hml, ite_eq_right]; exact fun ⟨_, hwm⟩ ↦ hml hwm.symm
    · have hdeg : ∑ j ∈ m.support, m j = dm := rfl
      have hmem := prod_dp_mem_homogeneousSubmodule_of_sum_finset_eq (R := R) m.support b m hdeg
      have hproj : homogeneousProj R M dl (m.prod fun i k ↦ dp R k (b i)) = 0 := by
        rw [homogeneousProj_apply, hprod, DirectSum.decompose_of_mem _ hmem,
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmd)]
      have hml : m ≠ l := fun h ↦ hmd (by subst h; rfl)
      change (Basis.piTensorProduct fun _ : Fin dl ↦ b).repr
        (toTensorPower dl (homogeneousProj R M dl (m.prod fun i k ↦ dp R k (b i)))) w = _
      rw [hproj, map_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply, ite_eq_right hml]
  have h0 := congrArg φ hxy
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hφ, smul_eq_mul,
    mul_boole, Finset.sum_ite_eq'] at h0
  rw [ite_eq_left_iff.mpr fun hd ↦ (Finsupp.notMem_support_iff.mp hd).symm,
    ite_eq_left_iff.mpr fun hd ↦ (Finsupp.notMem_support_iff.mp hd).symm] at h0
  exact h0

variable (R r) in
/-- The divided-power monomial basis `ν ↦ ∏ i, γ_{ν i}(e_i)` of `Γ_R(Fin r → R)`. -/
noncomputable def piBasis : Basis (Fin r → ℕ) R (DividedPowerAlgebra R (Fin r → R)) :=
  (dpBasisOfBasis (Pi.basisFun R (Fin r))).reindex Finsupp.equivFunOnFinite

/-- Evaluating `piBasis R r` at `ν` yields the monomial product
`∏ i, dp R (ν i) (Pi.single i 1)`. -/
@[grind =] theorem piBasis_apply (ν : Fin r → ℕ) :
    piBasis R r ν = ∏ i : Fin r, dp R (ν i) (Pi.single i 1) := by
  classical
  simp only [piBasis, Basis.reindex_apply, dpBasisOfBasis, Basis.coe_mk, Pi.basisFun_apply]
  rw [Finsupp.prod_fintype _ _ (fun i ↦ dp_zero (R := R) (m := Pi.single i 1))]; rfl

/-- The `0`-indexed basis element `piBasis R r 0` is `1`. -/
@[simp, grind =] theorem piBasis_zero : piBasis R r 0 = 1 := by simp [piBasis_apply, dp_zero]

variable (R r) in
/-- The free `R`-module basis `ω_{ν, S} = (∏ i, γ_{ν i}(e_i)) ⊗ₜ e_S` of `Ω^•_DP(R, r)`. -/
@[expose] noncomputable def dpKoszulBasis :
    Basis ((Fin r → ℕ) × Finset (Fin r)) R
      (DividedPowerAlgebra R (Fin r → R) ⊗[R] ExteriorAlgebra R (Fin r → R)) :=
  (piBasis R r).tensorProduct (Pi.basisFun R (Fin r)).ExteriorAlgebra

/-- Definitional tensor-product formula for `dpKoszulBasis R r`. -/
theorem dpKoszulBasis_def :
    dpKoszulBasis R r = (piBasis R r).tensorProduct (Pi.basisFun R (Fin r)).ExteriorAlgebra := rfl

/-- Evaluating `dpKoszulBasis R r` on `(ν, S)`. -/
@[grind =] theorem dpKoszulBasis_apply (p : (Fin r → ℕ) × Finset (Fin r)) :
    dpKoszulBasis R r p = (∏ i : Fin r, dp R (p.1 i) (Pi.single i 1)) ⊗ₜ[R]
      (Pi.basisFun R (Fin r)).ExteriorAlgebra p.2 := by
  rw [dpKoszulBasis_def, Basis.tensorProduct_apply', piBasis_apply]

variable (R r) in
/-- The free `R`-module basis of `DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^q (Fin r → R)`. -/
@[expose] noncomputable def dpKoszulDegreeBasis (q : ℕ) :
    Basis ((Fin r → ℕ) × Set.powersetCard (Fin r) q) R
      (DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^q (Fin r → R)) :=
  (piBasis R r).tensorProduct ((Pi.basisFun R (Fin r)).exteriorPower q)

/-- Definitional tensor-product formula for `dpKoszulDegreeBasis R r q`. -/
theorem dpKoszulDegreeBasis_def (q : ℕ) : dpKoszulDegreeBasis R r q =
    (piBasis R r).tensorProduct ((Pi.basisFun R (Fin r)).exteriorPower q) := rfl

/-- Evaluating `dpKoszulDegreeBasis R r q` on `(ν, S)`. -/
@[grind =] theorem dpKoszulDegreeBasis_apply (q : ℕ)
    (p : (Fin r → ℕ) × Set.powersetCard (Fin r) q) : dpKoszulDegreeBasis R r q p =
      (∏ i : Fin r, dp R (p.1 i) (Pi.single i 1)) ⊗ₜ[R]
        (Pi.basisFun R (Fin r)).exteriorPower q p.2 := by
  rw [dpKoszulDegreeBasis_def, Basis.tensorProduct_apply', piBasis_apply]

/-- Compatibility of `dpKoszulDegreeBasis` with the exterior-power subtype inclusion. -/
@[simp, grind =] theorem baseChange_subtype_dpKoszulDegreeBasis (q : ℕ) (ν : Fin r → ℕ)
    (S : Set.powersetCard (Fin r) q) :
    LinearMap.baseChange (DividedPowerAlgebra R (Fin r → R)) (⋀[R]^q (Fin r → R)).subtype
        (dpKoszulDegreeBasis R r q (ν, S)) = dpKoszulBasis R r (ν, S.1) := by
  rw [dpKoszulDegreeBasis_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype,
    ← ExteriorAlgebra.basis_eq_coe_basis, dpKoszulBasis_apply]

private lemma kaehlerDP_prod_dp (ν : Fin r → ℕ) :
    kaehlerDP R (Fin r → R) (∏ i : Fin r, dp R (ν i) (Pi.single i 1)) =
      ∑ j : Fin r, if 1 ≤ ν j then
        (∏ i : Fin r, dp R ((ν - (Pi.single j 1 : Fin r → ℕ)) i) (Pi.single i 1)) ⊗ₜ[R]
          (Pi.single j 1 : Fin r → R) else 0 := by
  classical
  have hgen (s : Finset (Fin r)) :
      kaehlerDP R (Fin r → R) (∏ i ∈ s, dp R (ν i) (Pi.single i 1)) =
        ∑ j ∈ s, if 1 ≤ ν j then
          (∏ i ∈ s, dp R ((ν - (Pi.single j 1 : Fin r → ℕ)) i) (Pi.single i 1)) ⊗ₜ[R]
            (Pi.single j 1 : Fin r → R) else 0 := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha, Finset.smul_sum,
        add_comm]
      congr 1
      · cases hνa : ν a with
        | zero => simp
        | succ k =>
          simp only [Nat.le_add_left, ↓reduceIte, kaehlerDP_dp_succ, TensorProduct.smul_tmul',
            smul_eq_mul, Finset.prod_insert ha, Pi.sub_apply, hνa, Pi.single_eq_same,
            Nat.add_sub_cancel, mul_comm]
          congr 2; exact Finset.prod_congr rfl fun i hi ↦ by
            rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi ha), Nat.sub_zero]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        split_ifs
        · rw [TensorProduct.smul_tmul', smul_eq_mul, Finset.prod_insert ha,
            Pi.sub_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj ha).symm, Nat.sub_zero]
        · exact smul_zero _
  exact hgen Finset.univ

/-- Coordinate formula `d_DP(ω_{ν, S}) = ∑_{j ∉ S, 1 ≤ ν j} (-1)^{#{s < j}} ω_{ν-ε_j, S∪{j}}`. -/
theorem dpDeRhamDiff_dpKoszulBasis (ν : Fin r → ℕ) (S : Finset (Fin r)) :
    dpDeRhamDiff R (Fin r → R) (dpKoszulBasis R r (ν, S)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j ∉ S ∧ 1 ≤ ν j),
        (-1 : R) ^ (S.filter (· < j)).card •
          dpKoszulBasis R r (ν - (Pi.single j 1 : Fin r → ℕ), insert j S) := by
  rw [dpKoszulBasis_apply, dpDeRhamDiff_tmul, kaehlerDP_prod_dp, TensorProduct.sum_tmul, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hν : 1 ≤ ν j
  · rw [ite_eq_left hν, dpDeRhamWedge_tmul_tmul, ← Pi.basisFun_apply R (Fin r) j, ι_mul_basis]
    by_cases hj : j ∈ S
    · simp [hj, hν]
    · simp only [hj, hν, not_false_eq_true, and_self, ↓reduceIte,
        basisEraseSign_eq_neg_one_pow_card_filter_lt, Finset.filter_insert, lt_irrefl,
        TensorProduct.tmul_smul]
      rw [← dpKoszulBasis_apply (R := R) (r := r) (ν - (Pi.single j 1 : Fin r → ℕ), insert j S)]
      exact zunits_neg_one_pow_smul (S.filter (· < j)).card
        (dpKoszulBasis R r (ν - (Pi.single j 1 : Fin r → ℕ), insert j S))
  · simp [hν]

/-- `{j : Fin r | 1 ≤ ν j ∨ j ∈ S}` is nonempty whenever `(ν, S) ≠ (0, ∅)`. -/
theorem dpActiveCoordFinset_nonempty {ν : Fin r → ℕ} {S : Finset (Fin r)} (h : (ν, S) ≠ (0, ∅)) :
    (Finset.univ.filter fun j : Fin r ↦ 1 ≤ ν j ∨ j ∈ S).Nonempty := by
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra! hall
  exact h <| (Prod.mk.injEq _ _ _ _).mpr ⟨funext fun j ↦ Nat.lt_one_iff.mp (hall j).1,
    Finset.eq_empty_iff_forall_notMem.mpr fun j ↦ (hall j).2⟩

/-- Minimum active coordinate `j₀(ν, S) = min {j | 1 ≤ ν j ∨ j ∈ S}` for `(ν, S) ≠ (0, ∅)`. -/
@[expose] def dpFirstActiveIndex (ν : Fin r → ℕ) (S : Finset (Fin r))
    (h : (ν, S) ≠ (0, ∅)) : Fin r :=
  (Finset.univ.filter fun j ↦ 1 ≤ ν j ∨ j ∈ S).min' (dpActiveCoordFinset_nonempty h)

/-- Definitional `Finset.min'` formula for `dpFirstActiveIndex ν S h`. -/
theorem dpFirstActiveIndex_def (ν : Fin r → ℕ) (S : Finset (Fin r)) (h : (ν, S) ≠ (0, ∅)) :
    dpFirstActiveIndex ν S h =
      (Finset.univ.filter fun j ↦ 1 ≤ ν j ∨ j ∈ S).min' (dpActiveCoordFinset_nonempty h) := rfl

/-- The minimum active coordinate `dpFirstActiveIndex ν S h` is active (`1 ≤ ν j₀ ∨ j₀ ∈ S`). -/
theorem dpFirstActiveIndex_mem (ν : Fin r → ℕ) (S : Finset (Fin r)) (h : (ν, S) ≠ (0, ∅)) :
    1 ≤ ν (dpFirstActiveIndex ν S h) ∨ dpFirstActiveIndex ν S h ∈ S :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (dpActiveCoordFinset_nonempty h))).2

/-- Every coordinate strictly below `dpFirstActiveIndex ν S h` is inactive (`ν j = 0 ∧ j ∉ S`). -/
theorem dpFirstActiveIndex_minimal (ν : Fin r → ℕ) (S : Finset (Fin r)) (h : (ν, S) ≠ (0, ∅))
    {j : Fin r} (hj : j < dpFirstActiveIndex ν S h) : ν j = 0 ∧ j ∉ S := by
  have hnot : j ∉ Finset.univ.filter (fun i : Fin r ↦ 1 ≤ ν i ∨ i ∈ S) := fun hmem ↦
    not_le_of_gt hj (Finset.min'_le _ j hmem)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot; exact ⟨by omega, hnot.2⟩

/-- Characterization of `dpFirstActiveIndex ν S h` as the least active coordinate. -/
theorem dpFirstActiveIndex_eq_iff (ν : Fin r → ℕ) (S : Finset (Fin r))
    (h : (ν, S) ≠ (0, ∅)) (j₀ : Fin r) :
    dpFirstActiveIndex ν S h = j₀ ↔ (1 ≤ ν j₀ ∨ j₀ ∈ S) ∧ ∀ i < j₀, ν i = 0 ∧ i ∉ S := by
  refine ⟨fun heq ↦ heq ▸ ⟨dpFirstActiveIndex_mem ν S h,
    fun i hi ↦ dpFirstActiveIndex_minimal ν S h hi⟩, fun ⟨hj₀, hmin⟩ ↦ ?_⟩
  refine le_antisymm (Finset.min'_le _ j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩)) ?_
  by_contra! hlt
  exact (dpFirstActiveIndex_mem ν S h).elim (fun _ ↦ by have := (hmin _ hlt).1; omega)
    (hmin _ hlt).2

variable (R r) in
/-- Augmentation projection `π₀` fixing `ω_{0, ∅}` and killing `(ν, S) ≠ (0, ∅)`. -/
@[expose] noncomputable def dpAugmentationProj :
    (DividedPowerAlgebra R (Fin r → R) ⊗[R] ExteriorAlgebra R (Fin r → R)) →ₗ[R]
      (DividedPowerAlgebra R (Fin r → R) ⊗[R] ExteriorAlgebra R (Fin r → R)) :=
  (dpKoszulBasis R r).constr R fun p ↦ if p = (0, ∅) then dpKoszulBasis R r (0, ∅) else 0

/-- Definitional basis-construction formula for `dpAugmentationProj R r`. -/
theorem dpAugmentationProj_def : dpAugmentationProj R r =
    (dpKoszulBasis R r).constr R fun p ↦ if p = (0, ∅) then dpKoszulBasis R r (0, ∅) else 0 := rfl

/-- Action of `dpAugmentationProj R r` on a basis vector `dpKoszulBasis R r p`. -/
@[simp, grind =] theorem dpAugmentationProj_dpKoszulBasis (p : (Fin r → ℕ) × Finset (Fin r)) :
    dpAugmentationProj R r (dpKoszulBasis R r p) =
      if p = (0, ∅) then dpKoszulBasis R r (0, ∅) else 0 := by
  rw [dpAugmentationProj_def, Basis.constr_basis]

variable (R r) in
/-- First-active-coordinate divided-power Poincaré contracting homotopy `h_DP` on `Ω^•_DP(R, r)`. -/
@[expose] noncomputable def dpPoincareHomotopy :
    (DividedPowerAlgebra R (Fin r → R) ⊗[R] ExteriorAlgebra R (Fin r → R)) →ₗ[R]
      (DividedPowerAlgebra R (Fin r → R) ⊗[R] ExteriorAlgebra R (Fin r → R)) :=
  (dpKoszulBasis R r).constr R fun p ↦
    if hp : p = (0, ∅) then 0
    else
      let j₀ := dpFirstActiveIndex p.1 p.2 hp
      if j₀ ∈ p.2 then dpKoszulBasis R r (p.1 + (Pi.single j₀ 1 : Fin r → ℕ), p.2.erase j₀) else 0

/-- Definitional basis-construction formula for `dpPoincareHomotopy R r`. -/
theorem dpPoincareHomotopy_def : dpPoincareHomotopy R r =
    (dpKoszulBasis R r).constr R fun p ↦ if hp : p = (0, ∅) then 0 else
      let j₀ := dpFirstActiveIndex p.1 p.2 hp
      if j₀ ∈ p.2 then dpKoszulBasis R r (p.1 + (Pi.single j₀ 1 : Fin r → ℕ), p.2.erase j₀)
      else 0 := rfl

/-- `dpPoincareHomotopy R r` vanishes on `dpKoszulBasis R r (0, ∅)`. -/
@[simp, grind =] theorem dpPoincareHomotopy_dpKoszulBasis_zero :
    dpPoincareHomotopy R r (dpKoszulBasis R r (0, ∅)) = 0 := by
  rw [dpPoincareHomotopy_def, Basis.constr_basis, dite_eq_left rfl]

/-- Action of `dpPoincareHomotopy R r` on a nonzero basis vector `dpKoszulBasis R r (ν, S)`. -/
@[simp, grind =] theorem dpPoincareHomotopy_dpKoszulBasis_of_ne (ν : Fin r → ℕ) (S : Finset (Fin r))
    (h : (ν, S) ≠ (0, ∅)) : dpPoincareHomotopy R r (dpKoszulBasis R r (ν, S)) =
      if dpFirstActiveIndex ν S h ∈ S then
        dpKoszulBasis R r (ν + (Pi.single (dpFirstActiveIndex ν S h) 1 : Fin r → ℕ),
          S.erase (dpFirstActiveIndex ν S h)) else 0 := by
  rw [dpPoincareHomotopy_def, Basis.constr_basis, dite_eq_right h]

private lemma dpFirstActiveIndex_sub_insert {ν : Fin r → ℕ} {S : Finset (Fin r)} {j₀ j : Fin r}
    (hj₀ : 1 ≤ ν j₀ ∨ j₀ ∈ insert j S) (hmin : ∀ i < j₀, ν i = 0 ∧ i ∉ S) (hlt : j₀ < j)
    (hne : (ν - (Pi.single j 1 : Fin r → ℕ), insert j S) ≠ (0, ∅)) :
    dpFirstActiveIndex (ν - (Pi.single j 1 : Fin r → ℕ)) (insert j S) hne = j₀ := by
  rw [dpFirstActiveIndex_eq_iff]
  refine ⟨hj₀.imp_left fun h ↦ ?_, fun i hi ↦ ?_⟩
  · simpa [Pi.sub_apply, Pi.single_eq_of_ne (ne_of_lt hlt)] using h
  · obtain ⟨hνi, hiS⟩ := hmin i hi
    exact ⟨by simp [Pi.sub_apply, hνi], by simp [ne_of_lt (lt_trans hi hlt), hiS]⟩

private lemma dpPoincare_active_mem_case (ν : Fin r → ℕ) (S : Finset (Fin r))
    (h0 : (ν, S) ≠ (0, ∅)) (hj₀S : dpFirstActiveIndex ν S h0 ∈ S) :
    dpDeRhamDiff R (Fin r → R) (dpPoincareHomotopy R r (dpKoszulBasis R r (ν, S))) +
        dpPoincareHomotopy R r (dpDeRhamDiff R (Fin r → R) (dpKoszulBasis R r (ν, S))) =
      dpKoszulBasis R r (ν, S) := by
  classical
  set j₀ := dpFirstActiveIndex ν S h0 with hj₀_def
  have hj₀_min : ∀ i < j₀, ν i = 0 ∧ i ∉ S := fun i hi ↦ dpFirstActiveIndex_minimal ν S h0 hi
  rw [dpPoincareHomotopy_dpKoszulBasis_of_ne ν S h0, ← hj₀_def, ite_eq_left hj₀S,
    dpDeRhamDiff_dpKoszulBasis, dpDeRhamDiff_dpKoszulBasis, map_sum]
  let e₀ : Fin r → ℕ := Pi.single j₀ 1
  let F₁ := Finset.univ.filter fun j : Fin r ↦ j ∉ S.erase j₀ ∧ 1 ≤ (ν + e₀) j
  rw [← Finset.add_sum_erase F₁ _ (by simp [F₁, e₀] : j₀ ∈ F₁)]
  have hterm_j₀ : (-1 : R) ^ ((S.erase j₀).filter (· < j₀)).card •
      dpKoszulBasis R r (ν + e₀ - e₀, insert j₀ (S.erase j₀)) = dpKoszulBasis R r (ν, S) := by
    have hfilt : (S.erase j₀).filter (· < j₀) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun s hs ↦ (hj₀_min s (Finset.mem_filter.mp hs).2).2
        (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).2
    rw [hfilt, Finset.card_empty, pow_zero, one_smul, show ν + e₀ - e₀ = ν by ext; simp,
      Finset.insert_erase hj₀S]
  have herase_eq : F₁.erase j₀ = Finset.univ.filter fun j : Fin r ↦ j ∉ S ∧ 1 ≤ ν j := by
    ext j; by_cases hjj₀ : j = j₀ <;> simp [F₁, e₀, hjj₀, hj₀S]
  rw [hterm_j₀, herase_eq, add_assoc, ← Finset.sum_add_distrib]
  suffices h0sum : ∀ j ∈ Finset.univ.filter (fun j ↦ j ∉ S ∧ 1 ≤ ν j),
      (-1 : R) ^ ((S.erase j₀).filter (· < j)).card •
        dpKoszulBasis R r (ν + e₀ - (Pi.single j 1 : Fin r → ℕ), insert j (S.erase j₀)) +
      dpPoincareHomotopy R r ((-1 : R) ^ (S.filter (· < j)).card •
        dpKoszulBasis R r (ν - (Pi.single j 1 : Fin r → ℕ), insert j S)) = 0 by
    rw [Finset.sum_eq_zero h0sum, add_zero]
  intro j hj
  obtain ⟨-, hjS, hνj⟩ := Finset.mem_filter.mp hj
  have hlt : j₀ < j := lt_of_le_of_ne (not_lt.mp fun h ↦ by have := (hj₀_min j h).1; omega)
    (fun h ↦ hjS (h ▸ hj₀S))
  have hne : (ν - (Pi.single j 1 : Fin r → ℕ), insert j S) ≠ (0, ∅) :=
    fun heq ↦ Finset.insert_ne_empty j S (Prod.mk.inj heq).2
  rw [map_smul, dpPoincareHomotopy_dpKoszulBasis_of_ne _ _ hne,
    dpFirstActiveIndex_sub_insert (Or.inr (Finset.mem_insert_of_mem hj₀S)) hj₀_min hlt hne,
    ite_eq_left (Finset.mem_insert_of_mem hj₀S)]
  have hexp : ν - (Pi.single j 1 : Fin r → ℕ) + e₀ = ν + e₀ - (Pi.single j 1 : Fin r → ℕ) := by
    ext i; by_cases hij : i = j
    · subst hij; simp only [e₀, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (ne_of_gt hlt)]; omega
    · simp only [e₀, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij]; omega
  have hcard : S.filter (· < j) = insert j₀ ((S.erase j₀).filter (· < j)) := by
    ext s; by_cases hs : s = j₀ <;> simp [hs, hj₀S, hlt]
  rw [hexp, Finset.erase_insert_of_ne (ne_of_gt hlt), hcard,
    Finset.card_insert_of_notMem (by simp), pow_succ, mul_neg, mul_one, ← add_smul,
    add_neg_cancel, zero_smul]

private lemma dpPoincare_active_notMem_case (ν : Fin r → ℕ) (S : Finset (Fin r))
    (h0 : (ν, S) ≠ (0, ∅)) (hj₀S : dpFirstActiveIndex ν S h0 ∉ S) :
    dpDeRhamDiff R (Fin r → R) (dpPoincareHomotopy R r (dpKoszulBasis R r (ν, S))) +
        dpPoincareHomotopy R r (dpDeRhamDiff R (Fin r → R) (dpKoszulBasis R r (ν, S))) =
      dpKoszulBasis R r (ν, S) := by
  classical
  set j₀ := dpFirstActiveIndex ν S h0 with hj₀_def
  have hνj₀ : 1 ≤ ν j₀ := (dpFirstActiveIndex_mem ν S h0).resolve_right hj₀S
  have hj₀_min : ∀ i < j₀, ν i = 0 ∧ i ∉ S := fun i hi ↦ dpFirstActiveIndex_minimal ν S h0 hi
  rw [dpPoincareHomotopy_dpKoszulBasis_of_ne ν S h0, ← hj₀_def, ite_eq_right hj₀S, map_zero,
    zero_add, dpDeRhamDiff_dpKoszulBasis, map_sum, Finset.sum_eq_single j₀]
  · let e₀ : Fin r → ℕ := Pi.single j₀ 1
    have hfilt : S.filter (· < j₀) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦
      (hj₀_min s (Finset.mem_filter.mp hs).2).2 (Finset.mem_filter.mp hs).1
    have hne : (ν - e₀, insert j₀ S) ≠ (0, ∅) :=
      fun heq ↦ Finset.insert_ne_empty j₀ S (Prod.mk.inj heq).2
    have hj₀_shift : dpFirstActiveIndex (ν - e₀) (insert j₀ S) hne = j₀ := by
      rw [dpFirstActiveIndex_eq_iff]; refine ⟨Or.inr (Finset.mem_insert_self j₀ S), fun i hi ↦ ?_⟩
      obtain ⟨hνi, hiS⟩ := hj₀_min i hi
      exact ⟨by simp [Pi.sub_apply, hνi], by simp [ne_of_lt hi, hiS]⟩
    change dpPoincareHomotopy R r
      ((-1 : R) ^ (S.filter (· < j₀)).card • dpKoszulBasis R r (ν - e₀, insert j₀ S)) = _
    rw [hfilt, Finset.card_empty, pow_zero, one_smul,
      dpPoincareHomotopy_dpKoszulBasis_of_ne _ _ hne, hj₀_shift,
      ite_eq_left (Finset.mem_insert_self j₀ S), Finset.erase_insert hj₀S]
    congr 1; refine Prod.ext (funext fun i ↦ ?_) rfl
    by_cases hi : i = j₀
    · subst hi; simp only [e₀, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [e₀, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hi]
  · intro j hj hjj₀
    obtain ⟨-, _, hνj⟩ := Finset.mem_filter.mp hj
    have hlt : j₀ < j := lt_of_le_of_ne (not_lt.mp fun h ↦ by have := (hj₀_min j h).1; omega)
      hjj₀.symm
    have hne : (ν - (Pi.single j 1 : Fin r → ℕ), insert j S) ≠ (0, ∅) :=
      fun heq ↦ Finset.insert_ne_empty j S (Prod.mk.inj heq).2
    change dpPoincareHomotopy R r ((-1 : R) ^ (S.filter (· < j)).card •
      dpKoszulBasis R r (ν - (Pi.single j 1 : Fin r → ℕ), insert j S)) = 0
    rw [map_smul, dpPoincareHomotopy_dpKoszulBasis_of_ne _ _ hne,
      dpFirstActiveIndex_sub_insert (Or.inl hνj₀) hj₀_min hlt hne,
      ite_eq_right (by simp [ne_of_lt hlt, hj₀S]), smul_zero]
  · intro hj₀_not; exact (hj₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀S, hνj₀⟩)).elim

/-- Global divided-power Poincaré homotopy identity `d_DP ∘ h_DP + h_DP ∘ d_DP = id - π₀`. -/
theorem dpDeRhamDiff_dpPoincareHomotopy_add
    (z : DividedPowerAlgebra R (Fin r → R) ⊗[R] ExteriorAlgebra R (Fin r → R)) :
    dpDeRhamDiff R (Fin r → R) (dpPoincareHomotopy R r z) +
        dpPoincareHomotopy R r (dpDeRhamDiff R (Fin r → R) z) =
      z - dpAugmentationProj R r z := by
  let lhs := dpDeRhamDiff R (Fin r → R) ∘ₗ dpPoincareHomotopy R r +
    dpPoincareHomotopy R r ∘ₗ dpDeRhamDiff R (Fin r → R) + dpAugmentationProj R r
  refine eq_sub_of_add_eq <| LinearMap.congr_fun ((dpKoszulBasis R r).ext (f₁ := lhs)
    (f₂ := LinearMap.id) fun ⟨ν, S⟩ ↦ ?_) z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, lhs]
  by_cases h0 : (ν, S) = (0, ∅)
  · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
    rw [dpAugmentationProj_dpKoszulBasis, ite_eq_left rfl,
      dpPoincareHomotopy_dpKoszulBasis_zero, map_zero, zero_add, dpDeRhamDiff_dpKoszulBasis]
    have hempty : (Finset.univ.filter fun j : Fin r ↦
        j ∉ (∅ : Finset (Fin r)) ∧ 1 ≤ (0 : Fin r → ℕ) j) = ∅ := by ext j; simp
    rw [hempty, Finset.sum_empty, map_zero, zero_add]
  · rw [dpAugmentationProj_dpKoszulBasis, ite_eq_right h0, add_zero]
    by_cases hj₀S : dpFirstActiveIndex ν S h0 ∈ S
    · exact dpPoincare_active_mem_case ν S h0 hj₀S
    · exact dpPoincare_active_notMem_case ν S h0 hj₀S

private lemma dpPoincareHomotopy_eq_zero_of_mem_zero (f : DividedPowerAlgebra R (Fin r → R))
    (ω : ExteriorAlgebra R (Fin r → R)) (hω : ω ∈ ⋀[R]^0 (Fin r → R)) :
    dpPoincareHomotopy R r (f ⊗ₜ[R] ω) = 0 := by
  obtain ⟨c, rfl⟩ := mem_exteriorPower_zero_algebraMap hω
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, map_smul]
  have hone : (1 : ExteriorAlgebra R (Fin r → R)) = (Pi.basisFun R (Fin r)).ExteriorAlgebra ∅ := by
    simp [(Pi.basisFun R (Fin r)).exteriorAlgebra_eq_prod_map_sort]
  suffices hf_zero : dpPoincareHomotopy R r (f ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin r → R))) = 0 by
    rw [hf_zero, smul_zero]
  refine LinearMap.congr_fun ((piBasis R r).ext
    (f₁ := dpPoincareHomotopy R r ∘ₗ (TensorProduct.mk R _ _).flip 1) (f₂ := 0) fun ν ↦ ?_) f
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearMap.zero_apply]
  rw [show piBasis R r ν ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin r → R)) = dpKoszulBasis R r (ν, ∅) by
    rw [hone, dpKoszulBasis_apply, piBasis_apply]]
  by_cases hν : ν = 0
  · subst hν; exact dpPoincareHomotopy_dpKoszulBasis_zero
  · rw [dpPoincareHomotopy_dpKoszulBasis_of_ne ν ∅ fun h ↦ hν (Prod.mk.inj h).1]; simp

private lemma dpKoszul_tmul_sum_basis (n : ℕ) (f : DividedPowerAlgebra R (Fin r → R))
    (ω : ExteriorAlgebra R (Fin r → R)) (hω : ω ∈ ⋀[R]^n (Fin r → R)) :
    f ⊗ₜ[R] ω = ∑ ν ∈ ((piBasis R r).repr f).support, ∑ S : Set.powersetCard (Fin r) n,
      ((piBasis R r).repr f ν * ((Pi.basisFun R (Fin r)).exteriorPower n).repr ⟨ω, hω⟩ S) •
        dpKoszulBasis R r (ν, S.1) := by
  let bq := (Pi.basisFun R (Fin r)).exteriorPower n
  have hω_eq : ω = ∑ S : Set.powersetCard (Fin r) n,
      bq.repr ⟨ω, hω⟩ S • (Pi.basisFun R (Fin r)).ExteriorAlgebra S.1 := by
    have hs : ω = ∑ S : Set.powersetCard (Fin r) n,
        ((bq.repr ⟨ω, hω⟩ S • bq S : ⋀[R]^n (Fin r → R)) : ExteriorAlgebra R (Fin r → R)) := by
      simpa only [Submodule.coe_sum] using (congrArg Subtype.val (bq.sum_repr ⟨ω, hω⟩)).symm
    refine hs.trans (Finset.sum_congr rfl fun S _ ↦ ?_)
    rw [Submodule.coe_smul, ← ExteriorAlgebra.basis_eq_coe_basis]
  conv_lhs => rw [← (piBasis R r).linearCombination_repr f, hω_eq]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [TensorProduct.tmul_smul, smul_smul, dpKoszulBasis_apply, piBasis_apply]

private lemma dpPoincareHomotopy_mem_baseChange (q : ℕ) (f : DividedPowerAlgebra R (Fin r → R))
    (ω : ExteriorAlgebra R (Fin r → R)) (hω : ω ∈ ⋀[R]^(q + 1) (Fin r → R)) :
    dpPoincareHomotopy R r (f ⊗ₜ[R] ω) ∈
      (⋀[R]^q (Fin r → R)).baseChange (DividedPowerAlgebra R (Fin r → R)) := by
  rw [dpKoszul_tmul_sum_basis (q + 1) f ω hω, map_sum]
  refine sum_mem fun ν _ ↦ ?_
  rw [map_sum]; refine sum_mem fun S _ ↦ ?_
  rw [map_smul]; refine Submodule.smul_of_tower_mem _ _ ?_
  have hne : (ν, S.1) ≠ (0, ∅) := fun heq ↦ by
    have hc : S.1.card = q + 1 := S.2; rw [(Prod.mk.inj heq).2, Finset.card_empty] at hc; omega
  rw [dpPoincareHomotopy_dpKoszulBasis_of_ne ν S.1 hne]
  split_ifs with hj₀
  · rw [dpKoszulBasis_apply]
    have hcard : (S.1.erase (dpFirstActiveIndex ν S.1 hne)).card = q := by
      have hc : S.1.card = q + 1 := S.2; have her := Finset.card_erase_add_one hj₀; omega
    let T : Set.powersetCard (Fin r) q := ⟨_, hcard⟩
    have hext : (Pi.basisFun R (Fin r)).ExteriorAlgebra T.1 ∈ ⋀[R]^q (Fin r → R) := by
      rw [ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun R (Fin r)) T]
      exact ((Pi.basisFun R (Fin r)).exteriorPower q T).2
    exact Submodule.tmul_mem_baseChange_of_mem _ hext
  · exact zero_mem _

private lemma dpAugmentationProj_eq_zero_of_mem_succ (q : ℕ)
    (f : DividedPowerAlgebra R (Fin r → R)) (ω : ExteriorAlgebra R (Fin r → R))
    (hω : ω ∈ ⋀[R]^(q + 1) (Fin r → R)) : dpAugmentationProj R r (f ⊗ₜ[R] ω) = 0 := by
  rw [dpKoszul_tmul_sum_basis (q + 1) f ω hω, map_sum]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [map_sum]; refine Finset.sum_eq_zero fun S _ ↦ ?_
  have hne : (ν, S.1) ≠ (0, ∅) := fun heq ↦ by
    have hc : S.1.card = q + 1 := S.2; rw [(Prod.mk.inj heq).2, Finset.card_empty] at hc; omega
  rw [map_smul, dpAugmentationProj_dpKoszulBasis, ite_eq_right hne, smul_zero]

variable (R r) in
/-- Degree-lowering divided-power Poincaré homotopy `Ω^{q+1}_DP(R, r) →ₗ[R] Ω^q_DP(R, r)`. -/
noncomputable def dpPoincareDegreeHomotopy (q : ℕ) :
    (DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^(q + 1) (Fin r → R)) →ₗ[R]
      (DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^q (Fin r → R)) :=
  liftExtDegree (dpPoincareHomotopy R r) (dpPoincareHomotopy_mem_baseChange q)

/-- Compatibility of `dpPoincareDegreeHomotopy` with the exterior-power subtype inclusion. -/
@[simp, grind =] theorem baseChange_subtype_dpPoincareDegreeHomotopy (q : ℕ)
    (z : DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^(q + 1) (Fin r → R)) :
    LinearMap.baseChange (DividedPowerAlgebra R (Fin r → R)) (⋀[R]^q (Fin r → R)).subtype
        (dpPoincareDegreeHomotopy R r q z) =
      dpPoincareHomotopy R r
        (LinearMap.baseChange (DividedPowerAlgebra R (Fin r → R))
          (⋀[R]^(q + 1) (Fin r → R)).subtype z) :=
  baseChange_subtype_liftExtDegree (dpPoincareHomotopy R r) (dpPoincareHomotopy_mem_baseChange q) z

private lemma dpAugmentation_piBasis (ν : Fin r → ℕ) :
    augmentation R (Fin r → R) (piBasis R r ν) = if ν = 0 then 1 else 0 := by
  by_cases hν : ν = 0
  · subst hν; rw [piBasis_zero, map_one, ite_eq_left rfl]
  · rw [ite_eq_right hν, piBasis_apply, map_prod]
    have hex : ∃ i : Fin r, ν i ≠ 0 := by by_contra! hall; exact hν (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (augmentation_dp_of_ne_zero hi _)

private noncomputable def dpDegreeZeroAugLinearMap :
    (DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^0 (Fin r → R)) →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap ∘ₗ
    TensorProduct.map (augmentation R (Fin r → R)).toLinearMap
      (exteriorPower.zeroEquiv R (Fin r → R)).toLinearMap

private noncomputable def dpDegreeZeroInclLinearMap :
    R →ₗ[R] (DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^0 (Fin r → R)) :=
  LinearMap.toSpanSingleton R _ (1 ⊗ₜ[R] (exteriorPower.zeroEquiv R (Fin r → R)).symm 1)

private lemma dpDegreeZeroInclLinearMap_apply (c : R) :
    dpDegreeZeroInclLinearMap (R := R) (r := r) c =
      1 ⊗ₜ[R] (exteriorPower.zeroEquiv R (Fin r → R)).symm c := by
  rw [dpDegreeZeroInclLinearMap, LinearMap.toSpanSingleton_apply, ← TensorProduct.tmul_smul,
    ← LinearEquiv.map_smul, smul_eq_mul, mul_one]

private lemma dpAugmentationProj_degree_zero
    (z : DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^0 (Fin r → R)) :
    dpAugmentationProj R r
        (LinearMap.baseChange (DividedPowerAlgebra R (Fin r → R))
          (⋀[R]^0 (Fin r → R)).subtype z) =
      LinearMap.baseChange (DividedPowerAlgebra R (Fin r → R)) (⋀[R]^0 (Fin r → R)).subtype
        (dpDegreeZeroInclLinearMap (R := R) (r := r)
          (dpDegreeZeroAugLinearMap (R := R) (r := r) z)) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul f ω =>
    rw [dpDegreeZeroInclLinearMap_apply, dpDegreeZeroAugLinearMap, LinearMap.comp_apply]
    obtain ⟨c, rfl⟩ := (exteriorPower.zeroEquiv R (Fin r → R)).symm.surjective ω
    have hcoe (a : R) : (((exteriorPower.zeroEquiv R (Fin r → R)).symm a : ⋀[R]^0 (Fin r → R)) :
        ExteriorAlgebra R (Fin r → R)) = a • (1 : ExteriorAlgebra R (Fin r → R)) := by
      rw [exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul, exteriorPower.ιMulti_apply_coe,
        ExteriorAlgebra.ιMulti_zero_apply]
    have hone : (1 : ExteriorAlgebra R (Fin r → R)) =
        (Pi.basisFun R (Fin r)).ExteriorAlgebra ∅ := by
      simp [(Pi.basisFun R (Fin r)).exteriorAlgebra_eq_prod_map_sort]
    have hfc : augmentation R (Fin r → R) f • c = c * augmentation R (Fin r → R) f := mul_comm _ _
    simp only [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, LinearMap.baseChange_tmul, Submodule.coe_subtype]
    rw [hcoe, hfc, hcoe, mul_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, map_smul]
    refine congrArg (c • ·) <| LinearMap.congr_fun ((piBasis R r).ext
      (f₁ := dpAugmentationProj R r ∘ₗ (TensorProduct.mk R _ _).flip 1)
      (f₂ := LinearMap.toSpanSingleton R _ (1 ⊗ₜ[R] 1) ∘ₗ
        (augmentation R (Fin r → R)).toLinearMap) fun ν ↦ ?_) f
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      AlgHom.toLinearMap_apply, LinearMap.toSpanSingleton_apply, dpAugmentation_piBasis, hone]
    rw [show piBasis R r ν ⊗ₜ[R] (Pi.basisFun R (Fin r)).ExteriorAlgebra ∅ =
      dpKoszulBasis R r (ν, ∅) by rw [dpKoszulBasis_apply, piBasis_apply],
      dpAugmentationProj_dpKoszulBasis]
    by_cases hν : ν = 0
    · subst hν; simp [dpKoszulBasis_apply, dp_zero]
    · rw [ite_eq_right fun h ↦ hν (Prod.mk.inj h).1, ite_eq_right hν, zero_smul]

/-- Degree-`0` divided-power Poincaré homotopy identity `h_DP ∘ d_DP = id - π₀`. -/
theorem dpPoincareDegreeHomotopy_comp_dpDeRhamDegreeDiff_zero
    (z : DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^0 (Fin r → R)) :
    dpPoincareDegreeHomotopy R r 0 (dpDeRhamDegreeDiff R (Fin r → R) 0 z) =
      z - 1 ⊗ₜ[R] (exteriorPower.zeroEquiv R (Fin r → R)).symm
        (TensorProduct.lid R R
          (TensorProduct.map (augmentation R (Fin r → R)).toLinearMap
            (exteriorPower.zeroEquiv R (Fin r → R)).toLinearMap z)) := by
  apply TauCeti.exteriorPower.baseChange_subtype_injective _ 0
  have hhz0 : dpPoincareHomotopy R r
      (LinearMap.baseChange (DividedPowerAlgebra R (Fin r → R))
        (⋀[R]^0 (Fin r → R)).subtype z) = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul f ω => exact dpPoincareHomotopy_eq_zero_of_mem_zero f ω.1 ω.2
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have hhtpy := dpDeRhamDiff_dpPoincareHomotopy_add
    (LinearMap.baseChange (DividedPowerAlgebra R (Fin r → R)) (⋀[R]^0 (Fin r → R)).subtype z)
  rw [hhz0, map_zero, zero_add, dpAugmentationProj_degree_zero, dpDegreeZeroInclLinearMap_apply]
    at hhtpy
  rw [map_sub, baseChange_subtype_dpPoincareDegreeHomotopy, baseChange_subtype_dpDeRhamDegreeDiff]
  exact hhtpy

/-- Positive-degree `(q + 1)` divided-power Poincaré homotopy `d_DP ∘ h_DP + h_DP ∘ d_DP = id`. -/
theorem dpDeRhamDegreeDiff_dpPoincareDegreeHomotopy_add (q : ℕ)
    (z : DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^(q + 1) (Fin r → R)) :
    dpDeRhamDegreeDiff R (Fin r → R) q (dpPoincareDegreeHomotopy R r q z) +
        dpPoincareDegreeHomotopy R r (q + 1) (dpDeRhamDegreeDiff R (Fin r → R) (q + 1) z) = z := by
  apply TauCeti.exteriorPower.baseChange_subtype_injective _ (q + 1)
  have haug0 : dpAugmentationProj R r
      (LinearMap.baseChange (DividedPowerAlgebra R (Fin r → R))
        (⋀[R]^(q + 1) (Fin r → R)).subtype z) = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul f ω => exact dpAugmentationProj_eq_zero_of_mem_succ q f ω.1 ω.2
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have hhtpy := dpDeRhamDiff_dpPoincareHomotopy_add
    (LinearMap.baseChange (DividedPowerAlgebra R (Fin r → R))
      (⋀[R]^(q + 1) (Fin r → R)).subtype z)
  rw [map_add, baseChange_subtype_dpDeRhamDegreeDiff, baseChange_subtype_dpPoincareDegreeHomotopy,
    baseChange_subtype_dpPoincareDegreeHomotopy, baseChange_subtype_dpDeRhamDegreeDiff, hhtpy,
    haug0]
  exact sub_zero _

private lemma dpDegreeZero_diff_incl (c : R) :
    dpDeRhamDegreeDiff R (Fin r → R) 0 (dpDegreeZeroInclLinearMap (R := R) (r := r) c) = 0 := by
  apply TauCeti.exteriorPower.baseChange_subtype_injective _ 1
  rw [dpDegreeZeroInclLinearMap, LinearMap.toSpanSingleton_apply, map_smul,
    LinearMap.map_smul_of_tower, baseChange_subtype_dpDeRhamDegreeDiff,
    LinearMap.baseChange_tmul, dpDeRhamDiff_one_tmul, smul_zero, map_zero]

private lemma dpDegreeZero_aug_incl (c : R) :
    dpDegreeZeroAugLinearMap (R := R) (r := r)
      (dpDegreeZeroInclLinearMap (R := R) (r := r) c) = c := by
  simp [dpDegreeZeroInclLinearMap, dpDegreeZeroAugLinearMap]

private lemma dpDegreeZero_cocycle_eq_incl
    (z : DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^0 (Fin r → R))
    (hz : dpDeRhamDegreeDiff R (Fin r → R) 0 z = 0) :
    dpDegreeZeroInclLinearMap (R := R) (r := r)
      (dpDegreeZeroAugLinearMap (R := R) (r := r) z) = z := by
  rw [dpDegreeZeroInclLinearMap_apply, dpDegreeZeroAugLinearMap, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  have h := dpPoincareDegreeHomotopy_comp_dpDeRhamDegreeDiff_zero z
  rw [hz, map_zero, eq_comm, sub_eq_zero] at h; exact h.symm

private lemma dpDegreeZero_exact_le_ker :
    dpDeRhamExactSubmodule R (Fin r → R) 0 ≤
      LinearMap.ker (dpDegreeZeroAugLinearMap (R := R) (r := r)) := by
  rw [dpDeRhamExactSubmodule_zero]; exact bot_le

private noncomputable def dpCohomZeroFwd : dpDeRhamCohomology R (Fin r → R) 0 →ₗ[R] R :=
  (dpDeRhamExactSubmodule R (Fin r → R) 0).liftQ (dpDegreeZeroAugLinearMap (R := R) (r := r))
      dpDegreeZero_exact_le_ker ∘ₗ
    (dpDeRhamCohomologySubmodule R (Fin r → R) 0).subtype

private noncomputable def dpCohomZeroInv : R →ₗ[R] dpDeRhamCohomology R (Fin r → R) 0 :=
  ((dpDeRhamExactSubmodule R (Fin r → R) 0).mkQ ∘ₗ
    dpDegreeZeroInclLinearMap (R := R) (r := r)).codRestrict
    (dpDeRhamCohomologySubmodule R (Fin r → R) 0)
    fun c ↦ ⟨dpDegreeZeroInclLinearMap (R := R) (r := r) c, dpDegreeZero_diff_incl c, rfl⟩

private lemma dpCohomZeroFwd_mk
    (z : DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^0 (Fin r → R))
    (hz : dpDeRhamDegreeDiff R (Fin r → R) 0 z = 0) :
    dpCohomZeroFwd (R := R) (r := r) (dpDeRhamCohomologyMk z hz) =
      dpDegreeZeroAugLinearMap (R := R) (r := r) z := by
  change ((dpDeRhamExactSubmodule R (Fin r → R) 0).liftQ
      (dpDegreeZeroAugLinearMap (R := R) (r := r)) dpDegreeZero_exact_le_ker)
      ((dpDeRhamExactSubmodule R (Fin r → R) 0).mkQ z) = _
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]

variable (R r) in
/-- Canonical augmentation isomorphism `H^0(Ω^•_DP(R, r), d_DP) ≃ₗ[R] R`. -/
noncomputable def dpDeRhamCohomologyZeroEquiv :
    dpDeRhamCohomology R (Fin r → R) 0 ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (dpCohomZeroFwd (R := R) (r := r)) (dpCohomZeroInv (R := R) (r := r))
    (LinearMap.ext fun c ↦ by
      change dpCohomZeroFwd (dpDeRhamCohomologyMk _ (dpDegreeZero_diff_incl c)) = c
      rw [dpCohomZeroFwd_mk, dpDegreeZero_aug_incl])
    (LinearMap.ext fun qz ↦ by
      obtain ⟨z, hz, hqz⟩ := qz.2
      have hz0 : dpDeRhamDegreeDiff R (Fin r → R) 0 z = 0 := LinearMap.mem_ker.mp hz
      rw [show qz = dpDeRhamCohomologyMk z hz0 from Subtype.ext hqz.symm]; apply Subtype.ext
      change (dpDeRhamExactSubmodule R (Fin r → R) 0).mkQ
          (dpDegreeZeroInclLinearMap (R := R) (r := r)
            (dpCohomZeroFwd (dpDeRhamCohomologyMk z hz0))) =
        (dpDeRhamExactSubmodule R (Fin r → R) 0).mkQ z
      rw [dpCohomZeroFwd_mk, dpDegreeZero_cocycle_eq_incl z hz0])

/-- Action of `dpDeRhamCohomologyZeroEquiv R r` on a cocycle class `dpDeRhamCohomologyMk z hz`. -/
@[simp, grind =] theorem dpDeRhamCohomologyZeroEquiv_mk
    (z : DividedPowerAlgebra R (Fin r → R) ⊗[R] ⋀[R]^0 (Fin r → R))
    (hz : dpDeRhamDegreeDiff R (Fin r → R) 0 z = 0) :
    dpDeRhamCohomologyZeroEquiv R r (dpDeRhamCohomologyMk z hz) =
      TensorProduct.lid R R (TensorProduct.map (augmentation R (Fin r → R)).toLinearMap
        (exteriorPower.zeroEquiv R (Fin r → R)).toLinearMap z) :=
  dpCohomZeroFwd_mk z hz

/-- Action of `(dpDeRhamCohomologyZeroEquiv R r).symm` on a scalar `c : R`. -/
@[simp, grind =] theorem dpDeRhamCohomologyZeroEquiv_symm_apply (c : R) :
    (dpDeRhamCohomologyZeroEquiv R r).symm c =
      dpDeRhamCohomologyMk (1 ⊗ₜ[R] (exteriorPower.zeroEquiv R (Fin r → R)).symm c)
        (by rw [← dpDegreeZeroInclLinearMap_apply]; exact dpDegreeZero_diff_incl c) := by
  apply (dpDeRhamCohomologyZeroEquiv R r).injective
  rw [LinearEquiv.apply_symm_apply, dpDeRhamCohomologyZeroEquiv_mk]; simp [TensorProduct.map_tmul]

/-- Positive-degree divided-power Poincaré exactness: `ker (d^{q+1}) = range (d^q)`. -/
theorem ker_dpDeRhamDegreeDiff_succ_eq_range (q : ℕ) :
    LinearMap.ker (dpDeRhamDegreeDiff R (Fin r → R) (q + 1)) =
      LinearMap.range (dpDeRhamDegreeDiff R (Fin r → R) q) := by
  refine le_antisymm (fun z hz ↦ ⟨dpPoincareDegreeHomotopy R r q z, ?_⟩)
    (LinearMap.range_le_ker_iff.mpr (dpDeRhamDegreeDiff_comp_self q))
  have h := dpDeRhamDegreeDiff_dpPoincareDegreeHomotopy_add q z
  rw [LinearMap.mem_ker.mp hz, map_zero, add_zero] at h; exact h

/-- Vanishing of positive-degree divided-power cohomology `H^{q+1}(Ω^•_DP(R, r), d_DP) = 0`. -/
instance instSubsingletonDPDeRhamCohomologySucc (q : ℕ) :
    Subsingleton (dpDeRhamCohomology R (Fin r → R) (q + 1)) := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  obtain ⟨zx, hzx, hqx⟩ := x.2; obtain ⟨zy, hzy, hqy⟩ := y.2
  rw [ker_dpDeRhamDegreeDiff_succ_eq_range q] at hzx hzy
  have hx0 : (dpDeRhamExactSubmodule R (Fin r → R) (q + 1)).mkQ zx = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hzx
  have hy0 : (dpDeRhamExactSubmodule R (Fin r → R) (q + 1)).mkQ zy = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hzy
  rw [← hqx, ← hqy, hx0, hy0]
end FreeModulePoincare

section NonVacuity
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Nontriviality of `H^0(Ω^•_DP(R, r), d_DP)` over any nontrivial commutative ring `R`. -/
theorem nontrivial_dpDeRhamCohomology_zero (r : ℕ) :
    Nontrivial (dpDeRhamCohomology R (Fin r → R) 0) :=
  (dpDeRhamCohomologyZeroEquiv R r).toEquiv.nontrivial

/-- Active `1`-coboundary witness `d_DP(γ_{n+1}(e_0) ⊗ 1) = γ_n(e_0) ⊗ e_0 ≠ 0` (`1 ≤ r`). -/
theorem dpDeRhamDiff_dp_succ_single_ne_zero {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    let e₀ : Fin r → R := Pi.single ⟨0, hr⟩ 1
    dpDeRhamDiff R (Fin r → R) (dp R (n + 1) e₀ ⊗ₜ[R] 1) =
      dp R n e₀ ⊗ₜ[R] ExteriorAlgebra.ι R e₀ ∧
      dp R n e₀ ⊗ₜ[R] ExteriorAlgebra.ι R e₀ ≠ 0 := by
  intro e₀; refine ⟨by rw [dpDeRhamDiff_dp_succ_tmul, mul_one], ?_⟩
  let i₀ : Fin r := ⟨0, hr⟩
  have hbas : dp R n e₀ ⊗ₜ[R] ExteriorAlgebra.ι R e₀ =
      dpKoszulBasis R r (Pi.single i₀ n, {i₀}) := by
    rw [dpKoszulBasis_apply]; congr 1
    · rw [Finset.prod_eq_single i₀]
      · simp [e₀, i₀]
      · intro j _ hji; simp [i₀, Pi.single_eq_of_ne hji, dp_zero]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    · rw [(Pi.basisFun R (Fin r)).exteriorAlgebra_eq_prod_map_sort]; simp [e₀, i₀]
  rw [hbas]; exact (dpKoszulBasis R r).ne_zero (Pi.single i₀ n, {i₀})

/-- Prime-characteristic integration witness `d_DP(γ_p(e_0) ⊗ 1) = γ_{p-1}(e_0) ⊗ e_0 ≠ 0`
over `ZMod p` (`1 ≤ r`), contrasting with `d(x_0^p) = 0` in polynomial de Rham cohomology. -/
theorem dpDeRhamDiff_dp_prime_zmod_ne_zero (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    let e₀ : Fin r → ZMod p := Pi.single ⟨0, hr⟩ 1
    dpDeRhamDiff (ZMod p) (Fin r → ZMod p) (dp (ZMod p) p e₀ ⊗ₜ[ZMod p] 1) =
      dp (ZMod p) (p - 1) e₀ ⊗ₜ[ZMod p] ExteriorAlgebra.ι (ZMod p) e₀ ∧
      dp (ZMod p) (p - 1) e₀ ⊗ₜ[ZMod p] ExteriorAlgebra.ι (ZMod p) e₀ ≠ 0 := by
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
  simpa only [hp] using dpDeRhamDiff_dp_succ_single_ne_zero (ZMod p) hr (p - 1)

end NonVacuity
end DividedPowerAlgebra
end
