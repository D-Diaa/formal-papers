module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.CartierIsomorphism.Complex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Characteristic-Zero Weight Contraction and Kato's Logarithmic Cartier Isomorphism

Characteristic-zero weight contraction and Kato's logarithmic Cartier isomorphism in prime
characteristic `p` for the coordinate logarithmic de Rham complex `Ω^•_log(k, r)`:

1. **Characteristic-zero cohomology**: over `[Algebra ℚ k]`, `ratLogHomotopy k r` contracts nonzero
   weights `m ≠ 0`, yielding `ratLogDeRhamCohomologyEquiv : ⋀[k]^q (Fin r → k) ≃ₗ[k]
   logDeRhamCohomology k r q` and finite freeness in every degree.
2. **Kato's logarithmic Cartier isomorphism**: over `[CommRing k] [Fact p.Prime]` with
   `[Algebra (ZMod p) k]`, `d_log ∘ ι_p = 0`, `Π_p ∘ d_log = 0`, `Π_p ∘ ι_p = id`, and
   `d_log ∘ K_p + K_p ∘ d_log = id - ι_p ∘ Π_p`, giving mutually inverse `k`-linear isomorphisms
   `inverseCartierEquiv` (`C_log⁻¹`) and `directCartierMap` (`C_log`) compatible with wedge/cup
   products, `Φ_p`-semilinearity, and `ι_p(dx_i) = x_i^{p-1} dx_i`, with infinite free `k`-bases on
   `H⁰` and `H¹` for `[Nontrivial k]` and `1 ≤ r`.

## Main declarations

- `AddMonoidAlgebra.ratLogHomotopy`, `AddMonoidAlgebra.logDeRhamDiff_ratLogHomotopy_add`,
  `AddMonoidAlgebra.ratLogDeRhamCohomologyEquiv`,
  `AddMonoidAlgebra.free_and_finite_ratLogDeRhamCohomology`
- `AddMonoidAlgebra.logFrobeniusEndo`, `AddMonoidAlgebra.cartierIncl`,
  `AddMonoidAlgebra.cartierDegreeIncl`, `AddMonoidAlgebra.cartierProj`,
  `AddMonoidAlgebra.cartierDegreeProj`, `AddMonoidAlgebra.cartierFirstActiveIndex`,
  `AddMonoidAlgebra.cartierWeightInv`, `AddMonoidAlgebra.cartierHomotopy`,
  `AddMonoidAlgebra.cartierDegreeHomotopy`, `AddMonoidAlgebra.inverseCartierEquiv`,
  `AddMonoidAlgebra.inverseCartierMap`, `AddMonoidAlgebra.directCartierMap`,
  `AddMonoidAlgebra.inverseCartierMap_wedge`,
  `AddMonoidAlgebra.cartierIncl_classical_dx`,
  `AddMonoidAlgebra.cartierIncl_polyDiffToLogDeRham_D_X`,
  `AddMonoidAlgebra.logDeRhamCohomologyZeroBasis`, `AddMonoidAlgebra.logDeRhamCohomologyOneBasis`,
  `AddMonoidAlgebra.free_and_infinite_logDeRhamCohomology_zero_and_one`,
  `AddMonoidAlgebra.inverseCartierMap_x0_dlog_ne_zero`
-/
public section

open Module TauCeti.ExteriorAlgebra
open scoped TensorProduct
section PrivateHelpers
section CohomRetract
variable {k C₀ C₁ N : Type*} [CommRing k] [AddCommGroup C₀] [Module k C₀]
  [AddCommGroup C₁] [Module k C₁] [AddCommGroup N] [Module k N]
  (d : C₀ →ₗ[k] C₁) (B : Submodule k C₀) (H : Submodule k (C₀ ⧸ B))
  (hH : ∀ c : C₀ ⧸ B, c ∈ H ↔ ∃ z : C₀, d z = 0 ∧ B.mkQ z = c)
  (ι : N →ₗ[k] C₀) (π : C₀ →ₗ[k] N)
  (hdι : ∀ n : N, d (ι n) = 0) (hπB : B ≤ LinearMap.ker π) (hπι : ∀ n : N, π (ι n) = n)
  (hret : ∀ z : C₀, d z = 0 → z - ι (π z) ∈ B)
private noncomputable def cohomEquivOfRetract : N ≃ₗ[k] ↥H :=
  LinearEquiv.ofLinearMap
    ((B.mkQ ∘ₗ ι).codRestrict H fun n ↦ (hH _).mpr ⟨ι n, hdι n, rfl⟩)
    (B.liftQ π hπB ∘ₗ H.subtype)
    (LinearMap.ext fun qz ↦ by
      obtain ⟨z, hz, hqz⟩ := (hH qz.1).mp qz.2; apply Subtype.ext
      have h1 : (B.liftQ π hπB) qz.1 = π z := by
        rw [← hqz, Submodule.mkQ_apply, Submodule.liftQ_apply]
      change B.mkQ (ι ((B.liftQ π hπB) qz.1)) = qz.1
      rw [h1, ← hqz, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      simpa only [neg_sub] using neg_mem (hret z hz))
    (LinearMap.ext fun n ↦ by
      change (B.liftQ π hπB) (B.mkQ (ι n)) = n
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hπι])

private lemma cohomEquivOfRetract_coe_apply (n : N) :
    (cohomEquivOfRetract d B H hH ι π hdι hπB hπι hret n : C₀ ⧸ B) = B.mkQ (ι n) := rfl

private lemma cohomEquivOfRetract_symm_apply (x : ↥H) (z : C₀) (hx : (x : C₀ ⧸ B) = B.mkQ z) :
    (cohomEquivOfRetract d B H hH ι π hdι hπB hπι hret).symm x = π z := by
  change (B.liftQ π hπB) x.1 = π z; rw [hx, Submodule.mkQ_apply, Submodule.liftQ_apply]
end CohomRetract
private lemma infinite_of_basis {k I M : Type*} [CommRing k] [Nontrivial k]
    [AddCommGroup M] [Module k M] [Infinite I] (b : Basis I k M) :
    Module.Free k M ∧ ¬ Module.Finite k M ∧ Nontrivial M := by
  refine ⟨Module.Free.of_basis b, fun _ ↦ ?_, ?_⟩
  · have := Module.Finite.finite_basis b; exact not_finite I
  · obtain ⟨i⟩ := (inferInstance : Nonempty I); exact ⟨⟨0, b i, (b.ne_zero i).symm⟩⟩
end PrivateHelpers

namespace AddMonoidAlgebra
local notation "Alog[" k ", " r "]" => AddMonoidAlgebra k (Fin r → ℕ)
local notation "Ωlog[" k ", " r "]" =>
  AddMonoidAlgebra k (Fin r → ℕ) ⊗[k] ExteriorAlgebra k (Fin r → k)
local notation "Ωlog[" k ", " r "; " q "]" =>
  AddMonoidAlgebra k (Fin r → ℕ) ⊗[k] ⋀[k]^q (Fin r → k)

section PrivateHomotopyHelpers
variable {k : Type*} [CommRing k] {r : ℕ}
private lemma smul_tmul_single_eq (m : Fin r → ℕ) (c a : k) (η : ExteriorAlgebra k (Fin r → k)) :
    c • (single m a ⊗ₜ[k] η) = single m (c * a) ⊗ₜ[k] η := by
  rw [TensorProduct.smul_tmul', smul_single, smul_eq_mul]

private lemma single_tmul_smul_eq (m : Fin r → ℕ) (a c : k) (η : ExteriorAlgebra k (Fin r → k)) :
    single m a ⊗ₜ[k] (c • η) = single m (c * a) ⊗ₜ[k] η := by
  rw [TensorProduct.tmul_smul, smul_tmul_single_eq]

private lemma lift_constr_single_tmul {N : Type*} [AddCommGroup N] [Module k N]
    (F : (Fin r → ℕ) → ExteriorAlgebra k (Fin r → k) →ₗ[k] N)
    (m : Fin r → ℕ) (a : k) (η : ExteriorAlgebra k (Fin r → k)) :
    TensorProduct.lift ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k F) (single m a ⊗ₜ[k] η) =
      a • F m η := by
  have hs : (single m a : Alog[k, r]) = a • AddMonoidAlgebra.basis (Fin r → ℕ) k m := by
    simp [smul_single]
  rw [hs, TensorProduct.smul_tmul, TensorProduct.lift.tmul, Basis.constr_basis, map_smul]

private lemma map_constr_single_tmul {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (F : (Fin r → ℕ) → N₁) (m : Fin r → ℕ) (a : k) (ω : N₂) :
    TensorProduct.map ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k F) LinearMap.id
        (single m a ⊗ₜ[k] ω) = (a • F m) ⊗ₜ[k] ω := by
  have hs : (single m a : Alog[k, r]) = a • AddMonoidAlgebra.basis (Fin r → ℕ) k m := by
    simp [smul_single]
  rw [hs, TensorProduct.smul_tmul, TensorProduct.map_tmul, Basis.constr_basis,
    LinearMap.id_apply, ← TensorProduct.smul_tmul]

private lemma mem_baseChange_of_single_tmul (s : ℕ) (F : Ωlog[k, r] →ₗ[k] Ωlog[k, r])
    (f : Alog[k, r]) (ω : ExteriorAlgebra k (Fin r → k))
    (hF : ∀ (m : Fin r → ℕ) (a : k),
      F (single m a ⊗ₜ[k] ω) ∈ (⋀[k]^s (Fin r → k)).baseChange Alog[k, r]) :
    F (f ⊗ₜ[k] ω) ∈ (⋀[k]^s (Fin r → k)).baseChange Alog[k, r] := by
  rw [← (AddMonoidAlgebra.basis (Fin r → ℕ) k).linearCombination_repr f,
    Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul, map_sum]
  refine sum_mem fun m _ ↦ ?_
  rw [AddMonoidAlgebra.basis_apply, smul_single, smul_eq_mul, mul_one]; exact hF m _

private lemma clifford_contract_comm {ξ : Module.Dual k (Fin r → k)} {v : Fin r → k}
    {η : ExteriorAlgebra k (Fin r → k)} :
    ExteriorAlgebra.ι k v *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Fin r → k))) ξ η +
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Fin r → k))) ξ
        (ExteriorAlgebra.ι k v * η) = ξ v • η := by
  have hc := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm k (Fin r → k))) ξ v η
  change CliffordAlgebra.ι 0 v * CliffordAlgebra.contractLeft ξ η +
    CliffordAlgebra.contractLeft ξ (CliffordAlgebra.ι 0 v * η) = _
  rw [hc, add_sub_cancel]

private lemma vanish_zero_deg_of_kill_one (K : Ωlog[k, r] →ₗ[k] Ωlog[k, r])
    (h1 : ∀ (m : Fin r → ℕ) (a : k), K (single m a ⊗ₜ[k] 1) = 0) (z : Ωlog[k, r; 0]) :
    K (LinearMap.baseChange Alog[k, r] (⋀[k]^0 (Fin r → k)).subtype z) = 0 := by
  refine TensorProduct.inductionOn z (fun f ω ↦ ?_) fun _ _ hx hy ↦ by
    rw [map_add, map_add, hx, hy, add_zero]
  obtain ⟨c, hc⟩ := mem_exteriorPower_zero_algebraMap ω.2; change K (f ⊗ₜ[k] ω.1) = 0
  rw [hc, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, map_smul,
    ← (AddMonoidAlgebra.basis (Fin r → ℕ) k).linearCombination_repr f,
    Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul, map_sum,
    Finset.sum_eq_zero, smul_zero]
  intro m _; rw [AddMonoidAlgebra.basis_apply, smul_single, smul_eq_mul, mul_one, h1]

private lemma diff_contract_single_tmul (m : Fin r → ℕ) (i₀ : Fin r) (u : k)
    (hu : u * (m i₀ : k) = 1) (η : ExteriorAlgebra k (Fin r → k)) :
    single m u ⊗ₜ[k] (ExteriorAlgebra.ι k (logWeightVector k r m) *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Fin r → k)))
          (LinearMap.proj i₀) η) +
      single m u ⊗ₜ[k] CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Fin r → k)))
        (LinearMap.proj i₀) (ExteriorAlgebra.ι k (logWeightVector k r m) * η) =
      single m 1 ⊗ₜ[k] η := by
  rw [← TensorProduct.tmul_add, clifford_contract_comm]
  change single m u ⊗ₜ[k] (((LinearMap.proj i₀ : (Fin r → k) →ₗ[k] k) (logWeightVector k r m)) •
    η) = _
  rw [LinearMap.proj_apply, logWeightVector_apply, single_tmul_smul_eq, mul_comm, hu]

private lemma degree_homotopy_eq (K P : Ωlog[k, r] →ₗ[k] Ωlog[k, r])
    (Pdeg : ∀ q : ℕ, Ωlog[k, r; q] →ₗ[k] Ωlog[k, r; q])
    (hK1 : ∀ (m : Fin r → ℕ) (a : k), K (single m a ⊗ₜ[k] 1) = 0)
    (hKdeg : ∀ (q : ℕ) (f : Alog[k, r]) (ω : ExteriorAlgebra k (Fin r → k)),
      ω ∈ ⋀[k]^(q + 1) (Fin r → k) → K (f ⊗ₜ[k] ω) ∈ (⋀[k]^q (Fin r → k)).baseChange Alog[k, r])
    (hPdeg : ∀ (q : ℕ) (z : Ωlog[k, r; q]),
      LinearMap.baseChange Alog[k, r] (⋀[k]^q (Fin r → k)).subtype (Pdeg q z) =
        P (LinearMap.baseChange Alog[k, r] (⋀[k]^q (Fin r → k)).subtype z))
    (hhtpy : ∀ w, logDeRhamDiff k r (K w) + K (logDeRhamDiff k r w) = w - P w) :
    (∀ z, liftExtDegree K (hKdeg 0) (logDeRhamDegreeDiff k r 0 z) = z - Pdeg 0 z) ∧
    (∀ q z, logDeRhamDegreeDiff k r q (liftExtDegree K (hKdeg q) z) +
        liftExtDegree K (hKdeg (q + 1)) (logDeRhamDegreeDiff k r (q + 1) z) =
      z - Pdeg (q + 1) z) := by
  refine ⟨fun z ↦ TauCeti.exteriorPower.baseChange_subtype_injective _ 0 ?_,
    fun q z ↦ TauCeti.exteriorPower.baseChange_subtype_injective _ (q + 1) ?_⟩
  · have h := hhtpy (LinearMap.baseChange _ (⋀[k]^0 (Fin r → k)).subtype z)
    rw [vanish_zero_deg_of_kill_one K hK1 z, map_zero, zero_add] at h
    rw [map_sub, baseChange_subtype_liftExtDegree, baseChange_subtype_logDeRhamDegreeDiff,
      hPdeg 0, h]
  · rw [map_add, map_sub, baseChange_subtype_logDeRhamDegreeDiff,
      baseChange_subtype_liftExtDegree, baseChange_subtype_liftExtDegree,
      baseChange_subtype_logDeRhamDegreeDiff, hPdeg (q + 1), hhtpy]

private lemma cocycle_sub_mem_exact_of_homotopy
    (Kdeg : ∀ q : ℕ, Ωlog[k, r; q + 1] →ₗ[k] Ωlog[k, r; q])
    (Pdeg : ∀ q : ℕ, Ωlog[k, r; q] →ₗ[k] Ωlog[k, r; q])
    (hhtpy : (∀ z, Kdeg 0 (logDeRhamDegreeDiff k r 0 z) = z - Pdeg 0 z) ∧
      (∀ q z, logDeRhamDegreeDiff k r q (Kdeg q z) +
        Kdeg (q + 1) (logDeRhamDegreeDiff k r (q + 1) z)
        = z - Pdeg (q + 1) z))
    (q : ℕ) (z : Ωlog[k, r; q]) (hz : logDeRhamDegreeDiff k r q z = 0) :
    z - Pdeg q z ∈ logDeRhamExactSubmodule k r q := by
  cases q with
  | zero =>
    rw [logDeRhamExactSubmodule_zero, Submodule.mem_bot]
    have h := hhtpy.1 z; rw [hz, map_zero, eq_comm] at h; exact h
  | succ q' =>
    rw [logDeRhamExactSubmodule_succ]
    refine ⟨Kdeg q' z, ?_⟩; have h := hhtpy.2 q' z; rw [hz, map_zero, add_zero] at h; exact h

private noncomputable def weightZeroDegreeProj (q : ℕ) : Ωlog[k, r; q] →ₗ[k] ⋀[k]^q (Fin r → k) :=
  (TensorProduct.lid k _).toLinearMap ∘ₗ
    TensorProduct.map ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m : Fin r → ℕ ↦
      if m = 0 then (1 : k) else 0) LinearMap.id

private lemma weightZeroDegreeProj_single_tmul (q : ℕ) (m : Fin r → ℕ) (a : k)
    (ω : ⋀[k]^q (Fin r → k)) :
    weightZeroDegreeProj q (single m a ⊗ₜ[k] ω) = if m = 0 then a • ω else 0 := by
  rw [weightZeroDegreeProj, LinearMap.comp_apply, map_constr_single_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]
  split_ifs <;> simp

private lemma baseChange_subtype_single_zero_weightZeroDegreeProj (q : ℕ) (z : Ωlog[k, r; q]) :
    LinearMap.baseChange Alog[k, r] (⋀[k]^q (Fin r → k)).subtype
        (single 0 1 ⊗ₜ[k] weightZeroDegreeProj q z) =
      logWeightZeroProj k r (LinearMap.baseChange Alog[k, r] (⋀[k]^q (Fin r → k)).subtype z) := by
  refine TensorProduct.inductionOn z (fun f ω ↦ ?_) fun _ _ hx hy ↦ by
    rw [map_add, TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy]
  conv_lhs => rw [← (AddMonoidAlgebra.basis (Fin r → ℕ) k).linearCombination_repr f]
  conv_rhs => rw [← (AddMonoidAlgebra.basis (Fin r → ℕ) k).linearCombination_repr f]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul, map_sum,
    TensorProduct.tmul_sum, AddMonoidAlgebra.basis_apply, smul_single, smul_eq_mul, mul_one,
    weightZeroDegreeProj_single_tmul, LinearMap.baseChange_tmul, Submodule.coe_subtype,
    logWeightZeroProj_single_tmul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · subst hm; rw [Submodule.coe_smul, single_tmul_smul_eq, mul_one]
  · simp

private lemma weightZeroDegreeProj_exact_le_ker (q : ℕ) :
    logDeRhamExactSubmodule k r q ≤ LinearMap.ker (weightZeroDegreeProj q) := by
  cases q with
  | zero => rw [logDeRhamExactSubmodule_zero]; exact bot_le
  | succ q' =>
    rw [logDeRhamExactSubmodule_succ]
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]
    have h0 : LinearMap.baseChange Alog[k, r] (⋀[k]^(q' + 1) (Fin r → k)).subtype
        (single 0 1 ⊗ₜ[k] weightZeroDegreeProj (q' + 1) (logDeRhamDegreeDiff k r q' u)) = 0 := by
      rw [baseChange_subtype_single_zero_weightZeroDegreeProj,
        baseChange_subtype_logDeRhamDegreeDiff]
      exact LinearMap.congr_fun (((AddMonoidAlgebra.basis (Fin r → ℕ) k).tensorProduct
        (Pi.basisFun k (Fin r)).ExteriorAlgebra).ext
        (f₁ := logWeightZeroProj k r ∘ₗ logDeRhamDiff k r) (f₂ := 0) fun ⟨m, S⟩ ↦ by
          simp only [Basis.tensorProduct_apply', AddMonoidAlgebra.basis_apply,
            LinearMap.comp_apply, LinearMap.zero_apply, logDeRhamDiff_single_tmul,
            logWeightZeroProj_single_tmul]
          split_ifs with hm
          · subst hm; simp
          · rfl) _
    simpa [weightZeroDegreeProj_single_tmul] using congrArg
      (weightZeroDegreeProj (k := k) (r := r) (q' + 1))
      (TauCeti.exteriorPower.baseChange_subtype_injective _ (q' + 1) (h0.trans (map_zero _).symm))
end PrivateHomotopyHelpers

/-! ### Characteristic-Zero Weight Contraction and Cohomology Isomorphism -/

section CharZero
variable {k : Type*} [CommRing k] [Algebra ℚ k] {r : ℕ}
variable (k r) in
/-- Characteristic-zero weight contracting homotopy `(m_{i₀})⁻¹ • (id ⊗ ι_{e_{i₀}^*})` on nonzero
weights `m ≠ 0`. -/
noncomputable def ratLogHomotopy : Ωlog[k, r] →ₗ[k] Ωlog[k, r] :=
  TensorProduct.lift <| (AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m ↦
    if hm : m = 0 then 0
    else
      let i₀ := logFirstActiveIndex m hm
      algebraMap ℚ k ((m i₀ : ℚ)⁻¹) • (TensorProduct.mk k _ _ (single m 1) ∘ₗ
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Fin r → k))) (LinearMap.proj i₀))

/-- Definitional unfolding of `ratLogHomotopy k r`. -/
theorem ratLogHomotopy_def : ratLogHomotopy k r =
    TensorProduct.lift ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m ↦
      if hm : m = 0 then 0
      else
        let i₀ := logFirstActiveIndex m hm
        algebraMap ℚ k ((m i₀ : ℚ)⁻¹) • (TensorProduct.mk k _ _ (single m 1) ∘ₗ
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Fin r → k)))
            (LinearMap.proj i₀))) := by rfl

/-- `ratLogHomotopy` vanishes on weight-`0` pure tensors `single 0 a ⊗ₜ η`. -/
@[simp, grind =] theorem ratLogHomotopy_zero_tmul (a : k) (η : ExteriorAlgebra k (Fin r → k)) :
    ratLogHomotopy k r (single 0 a ⊗ₜ[k] η) = 0 := by
  rw [ratLogHomotopy, lift_constr_single_tmul, dite_eq_left rfl, LinearMap.zero_apply, smul_zero]

/-- Action of `ratLogHomotopy` on a pure tensor of nonzero weight `m ≠ 0`. -/
@[simp, grind =] theorem ratLogHomotopy_single_tmul_of_ne (m : Fin r → ℕ) (hm : m ≠ 0) (a : k)
    (η : ExteriorAlgebra k (Fin r → k)) : ratLogHomotopy k r (single m a ⊗ₜ[k] η) =
      single m (a * algebraMap ℚ k ((m (logFirstActiveIndex m hm) : ℚ)⁻¹)) ⊗ₜ[k]
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Fin r → k)))
          (LinearMap.proj (logFirstActiveIndex m hm)) η := by
  rw [ratLogHomotopy, lift_constr_single_tmul, dite_eq_right hm, LinearMap.smul_apply,
    LinearMap.comp_apply, TensorProduct.mk_apply, smul_tmul_single_eq, smul_tmul_single_eq, mul_one]

/-- Over any `ℚ`-algebra `k`, `d_log ∘ ratLogHomotopy + ratLogHomotopy ∘ d_log = id - π_{m=0}`,
contracting every nonzero monoid weight `m ≠ 0`. -/
theorem logDeRhamDiff_ratLogHomotopy_add (z : Ωlog[k, r]) :
    logDeRhamDiff k r (ratLogHomotopy k r z) +
        ratLogHomotopy k r (logDeRhamDiff k r z) = z - logWeightZeroProj k r z := by
  let b := (AddMonoidAlgebra.basis (Fin r → ℕ) k).tensorProduct
    (Pi.basisFun k (Fin r)).ExteriorAlgebra
  refine LinearMap.congr_fun (b.ext
    (f₁ := logDeRhamDiff k r ∘ₗ ratLogHomotopy k r + ratLogHomotopy k r ∘ₗ logDeRhamDiff k r)
    (f₂ := LinearMap.id - logWeightZeroProj k r) fun ⟨m, S⟩ ↦ ?_) z
  simp only [b, Basis.tensorProduct_apply', AddMonoidAlgebra.basis_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [logWeightZeroProj_single_tmul, ite_eq_right hm, sub_zero,
      ratLogHomotopy_single_tmul_of_ne m hm, logDeRhamDiff_single_tmul, logDeRhamDiff_single_tmul,
      ratLogHomotopy_single_tmul_of_ne m hm, one_mul]
    refine diff_contract_single_tmul m (logFirstActiveIndex m hm) _ ?_ _
    have hne : (m (logFirstActiveIndex m hm) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (logFirstActiveIndex_ne_zero m hm)
    rw [← map_natCast (algebraMap ℚ k), ← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma ratLogHomotopy_mem_baseChange (q : ℕ) (f : Alog[k, r])
    (ω : ExteriorAlgebra k (Fin r → k)) (hω : ω ∈ ⋀[k]^(q + 1) (Fin r → k)) :
    ratLogHomotopy k r (f ⊗ₜ[k] ω) ∈ (⋀[k]^q (Fin r → k)).baseChange Alog[k, r] :=
  mem_baseChange_of_single_tmul q (ratLogHomotopy k r) f ω fun m _ ↦ by
    by_cases hm : m = 0
    · subst hm; rw [ratLogHomotopy_zero_tmul]; exact zero_mem _
    · rw [ratLogHomotopy_single_tmul_of_ne m hm]
      exact Submodule.tmul_mem_baseChange_of_mem _ (contractLeft_mem_exteriorPower _ hω)

private lemma rat_cocycle_sub_mem_exact (q : ℕ) (z : Ωlog[k, r; q])
    (hz : logDeRhamDegreeDiff k r q z = 0) :
    z - single 0 1 ⊗ₜ[k] weightZeroDegreeProj q z ∈ logDeRhamExactSubmodule k r q :=
  cocycle_sub_mem_exact_of_homotopy
    (fun n ↦ liftExtDegree (ratLogHomotopy k r) (ratLogHomotopy_mem_baseChange n))
    (fun n ↦ TensorProduct.mk k Alog[k, r] _ (single 0 1) ∘ₗ weightZeroDegreeProj n)
    (degree_homotopy_eq (ratLogHomotopy k r) (logWeightZeroProj k r)
      (fun n ↦ TensorProduct.mk k Alog[k, r] _ (single 0 1) ∘ₗ weightZeroDegreeProj n)
      (fun m a ↦ by
        by_cases hm : m = 0
        · subst hm; exact ratLogHomotopy_zero_tmul a 1
        · rw [ratLogHomotopy_single_tmul_of_ne m hm, CliffordAlgebra.contractLeft_one,
            TensorProduct.tmul_zero])
      ratLogHomotopy_mem_baseChange
      (fun n w ↦ baseChange_subtype_single_zero_weightZeroDegreeProj n w)
      logDeRhamDiff_ratLogHomotopy_add) q z hz

variable (k r) in
/-- Over any `ℚ`-algebra `k`, weight-`0` inclusion `ω ↦ single 0 1 ⊗ₜ ω` induces a canonical
`k`-linear isomorphism `⋀[k]^q (Fin r → k) ≃ₗ[k] logDeRhamCohomology k r q` in every degree `q`. -/
noncomputable def ratLogDeRhamCohomologyEquiv (q : ℕ) :
    ⋀[k]^q (Fin r → k) ≃ₗ[k] logDeRhamCohomology k r q :=
  cohomEquivOfRetract (logDeRhamDegreeDiff k r q) (logDeRhamExactSubmodule k r q)
    (logDeRhamCohomologySubmodule k r q) (mem_logDeRhamCohomologySubmodule_iff q)
    (TensorProduct.mk k Alog[k, r] _ (single 0 1)) (weightZeroDegreeProj q)
    (logDeRhamDegreeDiff_single_zero_tmul q 1) (weightZeroDegreeProj_exact_le_ker q)
    (fun ω ↦ by simp [weightZeroDegreeProj_single_tmul]) (rat_cocycle_sub_mem_exact q)

/-- `ratLogDeRhamCohomologyEquiv k r q` sends `ω` to the cohomology class `[single 0 1 ⊗ₜ ω]`. -/
@[simp, grind =] theorem ratLogDeRhamCohomologyEquiv_apply (q : ℕ) (ω : ⋀[k]^q (Fin r → k)) :
    ratLogDeRhamCohomologyEquiv k r q ω =
      logDeRhamCohomologyMk (single 0 1 ⊗ₜ[k] ω) (logDeRhamDegreeDiff_single_zero_tmul q 1 ω) :=
  Subtype.ext <| (cohomEquivOfRetract_coe_apply _ _ _ _ _ _ _ _ _ _ ω).trans
    (coe_logDeRhamCohomologyMk _ _).symm

/-- Action of `(ratLogDeRhamCohomologyEquiv k r q).symm` on the class `[single 0 a ⊗ₜ ω]`. -/
@[simp, grind =] theorem ratLogDeRhamCohomologyEquiv_symm_mk_single_zero (q : ℕ) (a : k)
    (ω : ⋀[k]^q (Fin r → k)) :
    (ratLogDeRhamCohomologyEquiv k r q).symm
        (logDeRhamCohomologyMk (single 0 a ⊗ₜ[k] ω)
          (logDeRhamDegreeDiff_single_zero_tmul q a ω)) = a • ω := by
  apply (ratLogDeRhamCohomologyEquiv k r q).injective
  rw [LinearEquiv.apply_symm_apply, ratLogDeRhamCohomologyEquiv_apply]
  apply Subtype.ext; simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_single]

variable (k r) in
/-- Over any `ℚ`-algebra `k`, `H^q(Ω^•_log(k, r), d_log)` is a finite free `k`-module in every
degree `q : ℕ`. -/
theorem free_and_finite_ratLogDeRhamCohomology (q : ℕ) :
    Module.Free k (logDeRhamCohomology k r q) ∧ Module.Finite k (logDeRhamCohomology k r q) := by
  let b := ((Pi.basisFun k (Fin r)).exteriorPower q).map (ratLogDeRhamCohomologyEquiv k r q)
  exact ⟨Module.Free.of_basis b, Module.Finite.of_basis b⟩
end CharZero

/-! ### Kato's Logarithmic Cartier Homotopy and Isomorphism in Prime Characteristic `p` -/

section Cartier
section Operators
variable {k : Type*} [CommRing k] {r p : ℕ}
variable (k r p) in
/-- Relative Frobenius `k`-algebra endomorphism `Φ_p : x^n ↦ x^{p • n}` on `k[ℕ^r]`. -/
noncomputable def logFrobeniusEndo : Alog[k, r] →ₐ[k] Alog[k, r] :=
  mapDomainAlgHom k k (nsmulAddMonoidHom p)

/-- Definitional unfolding of `logFrobeniusEndo k r p`. -/
theorem logFrobeniusEndo_def :
    logFrobeniusEndo k r p = mapDomainAlgHom k k (nsmulAddMonoidHom p) := by rfl

/-- Action of `logFrobeniusEndo` on a monoid-algebra generator `single n a`. -/
@[simp, grind =] theorem logFrobeniusEndo_single (n : Fin r → ℕ) (a : k) :
    logFrobeniusEndo k r p (single n a) = single (p • n) a := mapDomain_single

/-- On monoid basis elements `x^n`, `Φ_p(x^n) = (x^n)^p`. -/
theorem logFrobeniusEndo_single_one_eq_pow (n : Fin r → ℕ) :
    logFrobeniusEndo k r p (single n 1) = single n 1 ^ p := by
  rw [logFrobeniusEndo_single, single_pow, one_pow]

variable (k r p) in
/-- Cochain-level inverse Cartier inclusion `ι_p = Φ_p ⊗ id` on `Ω^•_log(k, r)`. -/
noncomputable def cartierIncl : Ωlog[k, r] →ₐ[k] Ωlog[k, r] :=
  Algebra.TensorProduct.map (logFrobeniusEndo k r p) (AlgHom.id k _)

/-- Definitional unfolding of `cartierIncl k r p`. -/
theorem cartierIncl_def :
    cartierIncl k r p = Algebra.TensorProduct.map (logFrobeniusEndo k r p) (AlgHom.id k _) := by rfl

/-- Action of `cartierIncl` on a pure monomial tensor `single n a ⊗ₜ η`. -/
@[simp, grind =] theorem cartierIncl_single_tmul (n : Fin r → ℕ) (a : k)
    (η : ExteriorAlgebra k (Fin r → k)) :
    cartierIncl k r p (single n a ⊗ₜ[k] η) = single (p • n) a ⊗ₜ[k] η := by simp [cartierIncl]

/-- `ι_p` is a homomorphism of graded `k`-algebras (`ι_p(α ∧ β) = ι_p(α) ∧ ι_p(β)`). -/
theorem cartierIncl_mul (α β : Ωlog[k, r]) :
    cartierIncl k r p (α * β) = cartierIncl k r p α * cartierIncl k r p β := map_mul _ α β

/-- `Φ_p`-semilinearity of `ι_p` with respect to multiplication by `k[ℕ^r]`. -/
theorem cartierIncl_smul_algebra (f : Alog[k, r]) (ω : Ωlog[k, r]) :
    cartierIncl k r p ((f ⊗ₜ[k] 1) * ω) =
      (logFrobeniusEndo k r p f ⊗ₜ[k] 1) * cartierIncl k r p ω := by
  rw [map_mul, cartierIncl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

variable (k r p) in
/-- Degree-`q` inverse Cartier inclusion `Ω^q_log(k, r) →ₗ[k] Ω^q_log(k, r)`. -/
noncomputable def cartierDegreeIncl (q : ℕ) : Ωlog[k, r; q] →ₗ[k] Ωlog[k, r; q] :=
  TensorProduct.map (logFrobeniusEndo k r p).toLinearMap LinearMap.id

/-- Action of `cartierDegreeIncl k r p q` on a pure tensor `f ⊗ₜ ω`. -/
@[simp, grind =] theorem cartierDegreeIncl_tmul (q : ℕ) (f : Alog[k, r])
    (ω : ⋀[k]^q (Fin r → k)) :
    cartierDegreeIncl k r p q (f ⊗ₜ[k] ω) = logFrobeniusEndo k r p f ⊗ₜ[k] ω := by rfl

/-- Embedding `cartierDegreeIncl k r p q` into `Ωlog[k, r]` recovers `cartierIncl k r p`. -/
@[simp, grind =] theorem baseChange_subtype_cartierDegreeIncl (q : ℕ) (z : Ωlog[k, r; q]) :
    LinearMap.baseChange Alog[k, r] (⋀[k]^q (Fin r → k)).subtype (cartierDegreeIncl k r p q z) =
      cartierIncl k r p (LinearMap.baseChange Alog[k, r] (⋀[k]^q (Fin r → k)).subtype z) :=
  TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

variable (k r p) in
/-- Cochain-level direct Cartier projection `Π_p` on `Ω^•_log(k, r)`. -/
noncomputable def cartierProj : Ωlog[k, r] →ₗ[k] Ωlog[k, r] :=
  TensorProduct.map ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m ↦
    if ∀ i : Fin r, p ∣ m i then single (fun i ↦ m i / p) 1 else 0) LinearMap.id

/-- Definitional unfolding of `cartierProj k r p`. -/
theorem cartierProj_def : cartierProj k r p =
    TensorProduct.map ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m ↦
      if ∀ i : Fin r, p ∣ m i then single (fun i ↦ m i / p) 1 else 0) LinearMap.id := by rfl

/-- Action of `cartierProj` on a pure monomial tensor `single m a ⊗ₜ η`. -/
@[simp, grind =] theorem cartierProj_single_tmul (m : Fin r → ℕ) (a : k)
    (η : ExteriorAlgebra k (Fin r → k)) : cartierProj k r p (single m a ⊗ₜ[k] η) =
      if ∀ i : Fin r, p ∣ m i then single (fun i ↦ m i / p) a ⊗ₜ[k] η else 0 := by
  rw [cartierProj, map_constr_single_tmul]
  split_ifs
  · rw [smul_single, smul_eq_mul, mul_one]
  · simp

variable (k r p) in
/-- Degree-`q` direct Cartier projection `Ω^q_log(k, r) →ₗ[k] Ω^q_log(k, r)`. -/
noncomputable def cartierDegreeProj (q : ℕ) : Ωlog[k, r; q] →ₗ[k] Ωlog[k, r; q] :=
  TensorProduct.map ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m ↦
    if ∀ i : Fin r, p ∣ m i then single (fun i ↦ m i / p) 1 else 0) LinearMap.id

/-- Action of `cartierDegreeProj k r p q` on a pure monomial tensor `single m a ⊗ₜ ω`. -/
@[simp, grind =] theorem cartierDegreeProj_single_tmul (q : ℕ) (m : Fin r → ℕ) (a : k)
    (ω : ⋀[k]^q (Fin r → k)) : cartierDegreeProj k r p q (single m a ⊗ₜ[k] ω) =
      if ∀ i : Fin r, p ∣ m i then single (fun i ↦ m i / p) a ⊗ₜ[k] ω else 0 := by
  rw [cartierDegreeProj, map_constr_single_tmul]
  split_ifs
  · rw [smul_single, smul_eq_mul, mul_one]
  · simp

/-- Embedding `cartierDegreeProj k r p q` into `Ωlog[k, r]` recovers `cartierProj k r p`. -/
@[simp, grind =] theorem baseChange_subtype_cartierDegreeProj (q : ℕ) (z : Ωlog[k, r; q]) :
    LinearMap.baseChange Alog[k, r] (⋀[k]^q (Fin r → k)).subtype (cartierDegreeProj k r p q z) =
      cartierProj k r p (LinearMap.baseChange Alog[k, r] (⋀[k]^q (Fin r → k)).subtype z) :=
  TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

private lemma cartier_nondiv_nonempty {m : Fin r → ℕ} (hm : ¬ ∀ i : Fin r, p ∣ m i) :
    (Finset.univ.filter fun i : Fin r ↦ ¬ p ∣ m i).Nonempty := by
  rw [Finset.filter_nonempty_iff]; by_contra! hall; exact hm fun i ↦ hall i (Finset.mem_univ i)

variable (p) in
/-- Minimum non-`p`-divisible coordinate `i₀(m) = min {i : Fin r | ¬ p ∣ m i}`. -/
def cartierFirstActiveIndex (m : Fin r → ℕ) (hm : ¬ ∀ i : Fin r, p ∣ m i) : Fin r :=
  (Finset.univ.filter fun i : Fin r ↦ ¬ p ∣ m i).min' (cartier_nondiv_nonempty hm)

/-- The coordinate `m (cartierFirstActiveIndex p m hm)` is not divisible by `p`. -/
theorem cartierFirstActiveIndex_not_dvd (m : Fin r → ℕ) (hm : ¬ ∀ i : Fin r, p ∣ m i) :
    ¬ p ∣ m (cartierFirstActiveIndex p m hm) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (cartier_nondiv_nonempty hm))).2

/-- Every coordinate strictly preceding `cartierFirstActiveIndex p m hm` is divisible by `p`. -/
theorem dvd_of_lt_cartierFirstActiveIndex {m : Fin r → ℕ} (hm : ¬ ∀ i : Fin r, p ∣ m i)
    {i : Fin r} (hi : i < cartierFirstActiveIndex p m hm) : p ∣ m i := by
  by_contra hnd
  exact not_le_of_gt hi (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩))
end Operators
private lemma natCast_eq_zero_of_dvd {k : Type*} [CommRing k] {p : ℕ} [Algebra (ZMod p) k]
    {n : ℕ} (hn : p ∣ n) : (n : k) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) k), (ZMod.natCast_eq_zero_iff n p).mpr hn, map_zero]
section CharPOnly
variable {k : Type*} [CommRing k] {r p : ℕ} [Algebra (ZMod p) k]
variable (k p) in
/-- Unit inverse `u(m) ∈ k` of `(m (i₀(m)) : k)` in characteristic `p`, lifted from `ZMod p`. -/
def cartierWeightInv (m : Fin r → ℕ) (hm : ¬ ∀ i : Fin r, p ∣ m i) : k :=
  algebraMap (ZMod p) k ((m (cartierFirstActiveIndex p m hm) : ZMod p)⁻¹)

/-- Definitional unfolding of `cartierWeightInv k p m hm`. -/
theorem cartierWeightInv_def (m : Fin r → ℕ) (hm : ¬ ∀ i : Fin r, p ∣ m i) :
    cartierWeightInv k p m hm =
      algebraMap (ZMod p) k ((m (cartierFirstActiveIndex p m hm) : ZMod p)⁻¹) := by rfl

variable (k r p) in
/-- Kato's logarithmic Cartier contracting homotopy `K_p` on `Ω^•_log(k, r)`. -/
noncomputable def cartierHomotopy : Ωlog[k, r] →ₗ[k] Ωlog[k, r] :=
  TensorProduct.lift <| (AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m ↦
    if hm : ∀ i : Fin r, p ∣ m i then 0
    else
      cartierWeightInv k p m hm • (TensorProduct.mk k _ _ (single m 1) ∘ₗ
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Fin r → k)))
          (LinearMap.proj (cartierFirstActiveIndex p m hm)))

/-- Definitional unfolding of `cartierHomotopy k r p`. -/
theorem cartierHomotopy_def : cartierHomotopy k r p =
    TensorProduct.lift ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m ↦
      if hm : ∀ i : Fin r, p ∣ m i then 0
      else
        cartierWeightInv k p m hm • (TensorProduct.mk k _ _ (single m 1) ∘ₗ
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Fin r → k)))
            (LinearMap.proj (cartierFirstActiveIndex p m hm)))) := by rfl

/-- `cartierHomotopy` vanishes on pure tensors whose exponent vector `m` is `p`-divisible. -/
@[simp, grind =] theorem cartierHomotopy_single_tmul_of_dvd (m : Fin r → ℕ)
    (hm : ∀ i : Fin r, p ∣ m i) (a : k) (η : ExteriorAlgebra k (Fin r → k)) :
    cartierHomotopy k r p (single m a ⊗ₜ[k] η) = 0 := by
  rw [cartierHomotopy, lift_constr_single_tmul, dite_eq_left hm, LinearMap.zero_apply, smul_zero]

/-- Action of `cartierHomotopy` on a pure tensor whose exponent vector `m` is not `p`-divisible. -/
@[simp, grind =] theorem cartierHomotopy_single_tmul_of_not_dvd (m : Fin r → ℕ)
    (hm : ¬ ∀ i : Fin r, p ∣ m i) (a : k) (η : ExteriorAlgebra k (Fin r → k)) :
    cartierHomotopy k r p (single m a ⊗ₜ[k] η) =
      single m (a * cartierWeightInv k p m hm) ⊗ₜ[k]
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Fin r → k)))
          (LinearMap.proj (cartierFirstActiveIndex p m hm)) η := by
  rw [cartierHomotopy, lift_constr_single_tmul, dite_eq_right hm, LinearMap.smul_apply,
    LinearMap.comp_apply, TensorProduct.mk_apply, smul_tmul_single_eq, smul_tmul_single_eq, mul_one]

/-- `d_log ∘ ι_p = 0`: every `p`-power logarithmic form has vanishing differential in char `p`. -/
theorem logDeRhamDiff_comp_cartierIncl :
    logDeRhamDiff k r ∘ₗ (cartierIncl k r p).toLinearMap = 0 := by
  refine ((AddMonoidAlgebra.basis (Fin r → ℕ) k).tensorProduct
    (Pi.basisFun k (Fin r)).ExteriorAlgebra).ext fun ⟨n, S⟩ ↦ ?_
  have hv0 : logWeightVector k r (p • n) = 0 := by
    ext i; rw [logWeightVector_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact natCast_eq_zero_of_dvd (dvd_mul_right p (n i))
  simp only [Basis.tensorProduct_apply', AddMonoidAlgebra.basis_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.zero_apply, cartierIncl_single_tmul,
    logDeRhamDiff_single_tmul, hv0, map_zero, zero_mul, TensorProduct.tmul_zero]

/-- `Π_p ∘ d_log = 0`: `Π_p` annihilates all logarithmic coboundaries in characteristic `p`. -/
theorem cartierProj_comp_logDeRhamDiff : cartierProj k r p ∘ₗ logDeRhamDiff k r = 0 := by
  refine ((AddMonoidAlgebra.basis (Fin r → ℕ) k).tensorProduct
    (Pi.basisFun k (Fin r)).ExteriorAlgebra).ext fun ⟨m, S⟩ ↦ ?_
  simp only [Basis.tensorProduct_apply', AddMonoidAlgebra.basis_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, logDeRhamDiff_single_tmul, cartierProj_single_tmul]
  split_ifs with hm
  · have hv0 : logWeightVector k r m = 0 := by
      ext i; rw [logWeightVector_apply, Pi.zero_apply]; exact natCast_eq_zero_of_dvd (hm i)
    simp [hv0]
  · rfl

private lemma cartierHomotopy_mem_baseChange (q : ℕ) (f : Alog[k, r])
    (ω : ExteriorAlgebra k (Fin r → k)) (hω : ω ∈ ⋀[k]^(q + 1) (Fin r → k)) :
    cartierHomotopy k r p (f ⊗ₜ[k] ω) ∈ (⋀[k]^q (Fin r → k)).baseChange Alog[k, r] :=
  mem_baseChange_of_single_tmul q (cartierHomotopy k r p) f ω fun m _ ↦ by
    by_cases hm : ∀ i : Fin r, p ∣ m i
    · rw [cartierHomotopy_single_tmul_of_dvd m hm]; exact zero_mem _
    · rw [cartierHomotopy_single_tmul_of_not_dvd m hm]
      exact Submodule.tmul_mem_baseChange_of_mem _ (contractLeft_mem_exteriorPower _ hω)

variable (k r p) in
/-- Degree-lowering logarithmic Cartier homotopy `Ω^{q+1}_log(k, r) →ₗ[k] Ω^q_log(k, r)`. -/
noncomputable def cartierDegreeHomotopy (q : ℕ) : Ωlog[k, r; q + 1] →ₗ[k] Ωlog[k, r; q] :=
  liftExtDegree (cartierHomotopy k r p) (cartierHomotopy_mem_baseChange (p := p) q)

/-- Embedding `cartierDegreeHomotopy k r p q` into `Ωlog[k, r]` recovers `cartierHomotopy k r p`. -/
@[simp, grind =] theorem baseChange_subtype_cartierDegreeHomotopy (q : ℕ)
    (z : Ωlog[k, r; q + 1]) :
    LinearMap.baseChange Alog[k, r] (⋀[k]^q (Fin r → k)).subtype (cartierDegreeHomotopy k r p q z)
      = cartierHomotopy k r p
          (LinearMap.baseChange Alog[k, r] (⋀[k]^(q + 1) (Fin r → k)).subtype z) :=
  baseChange_subtype_liftExtDegree (cartierHomotopy k r p)
    (cartierHomotopy_mem_baseChange (p := p) q) z

/-- Every form in the image of `cartierDegreeIncl k r p q` is a `d_log`-cocycle. -/
@[simp, grind =] theorem logDeRhamDegreeDiff_cartierDegreeIncl (q : ℕ) (ω : Ωlog[k, r; q]) :
    logDeRhamDegreeDiff k r q (cartierDegreeIncl k r p q ω) = 0 := by
  apply TauCeti.exteriorPower.baseChange_subtype_injective _ (q + 1)
  rw [map_zero, baseChange_subtype_logDeRhamDegreeDiff, baseChange_subtype_cartierDegreeIncl]
  exact LinearMap.congr_fun (logDeRhamDiff_comp_cartierIncl (k := k) (r := r) (p := p)) _

private lemma cartierDegreeProj_exact_le_ker (q : ℕ) :
    logDeRhamExactSubmodule k r q ≤ LinearMap.ker (cartierDegreeProj k r p q) := by
  cases q with
  | zero => rw [logDeRhamExactSubmodule_zero]; exact bot_le
  | succ q' =>
    rw [logDeRhamExactSubmodule_succ]
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]
    apply TauCeti.exteriorPower.baseChange_subtype_injective _ (q' + 1)
    rw [map_zero, baseChange_subtype_cartierDegreeProj, baseChange_subtype_logDeRhamDegreeDiff]
    exact LinearMap.congr_fun (cartierProj_comp_logDeRhamDiff (k := k) (r := r) (p := p)) _
end CharPOnly
section PrimeOnly
variable {k : Type*} [CommRing k] {r p : ℕ} [Fact p.Prime]
/-- `Π_p ∘ ι_p = id` on `Ω^•_log(k, r)`. -/
theorem cartierProj_comp_cartierIncl :
    cartierProj k r p ∘ₗ (cartierIncl k r p).toLinearMap = LinearMap.id := by
  refine ((AddMonoidAlgebra.basis (Fin r → ℕ) k).tensorProduct
    (Pi.basisFun k (Fin r)).ExteriorAlgebra).ext fun ⟨n, S⟩ ↦ ?_
  have hdvd : ∀ i : Fin r, p ∣ (p • n) i := fun i ↦ ⟨n i, rfl⟩
  have hdiv : (fun i : Fin r ↦ (p • n) i / p) = n :=
    funext fun i ↦ Nat.mul_div_right (n i) (Fact.out : p.Prime).pos
  simp only [Basis.tensorProduct_apply', AddMonoidAlgebra.basis_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.id_apply, cartierIncl_single_tmul, cartierProj_single_tmul,
    ite_eq_left hdvd, hdiv]

private lemma cartierDegreeProj_cartierDegreeIncl (q : ℕ) (ω : Ωlog[k, r; q]) :
    cartierDegreeProj k r p q (cartierDegreeIncl k r p q ω) = ω := by
  apply TauCeti.exteriorPower.baseChange_subtype_injective _ q
  rw [baseChange_subtype_cartierDegreeProj, baseChange_subtype_cartierDegreeIncl]
  exact LinearMap.congr_fun (cartierProj_comp_cartierIncl (k := k) (r := r) (p := p)) _

/-- Classical Cartier twist on coordinate logarithmic differentials:
`ι_p(x_i ⊗ₜ e_i) = (x_i^{p-1} ⊗ₜ 1) * (x_i ⊗ₜ e_i)`. -/
theorem cartierIncl_classical_dx (i : Fin r) :
    cartierIncl k r p (single (Pi.single i 1) 1 ⊗ₜ[k] ExteriorAlgebra.ι k (Pi.single i 1)) =
      (single ((p - 1) • (Pi.single i 1 : Fin r → ℕ)) 1 ⊗ₜ[k] 1) *
        (single (Pi.single i 1) 1 ⊗ₜ[k] ExteriorAlgebra.ι k (Pi.single i 1)) := by
  rw [cartierIncl_single_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, single_mul_single,
    one_mul]
  congr 2; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  by_cases hj : j = i
  · subst hj; simp only [Pi.single_eq_same, mul_one]; omega
  · simp [Pi.single_eq_of_ne hj]

/-- Under `polyDiffToLogDeRham`, `ι_p` maps `D(X_i)` to `X_i^{p-1} • D(X_i)`. -/
theorem cartierIncl_polyDiffToLogDeRham_D_X (i : Fin r) :
    cartierIncl k r p (polyDiffToLogDeRham k r
        (KaehlerDifferential.D k (MvPolynomial (Fin r) k) (MvPolynomial.X i))) =
      polyDiffToLogDeRham k r ((MvPolynomial.X i : MvPolynomial (Fin r) k) ^ (p - 1) •
        KaehlerDifferential.D k (MvPolynomial (Fin r) k) (MvPolynomial.X i)) := by
  rw [polyDiffToLogDeRham_smul, polyDiffToLogDeRham_D_X, map_pow, mvPolyAlgEquiv_X,
    single_pow, one_pow, cartierIncl_classical_dx]
end PrimeOnly
section PrimeChar
variable {k : Type*} [CommRing k] {r p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
/-- `cartierWeightInv k p m hm` is the multiplicative inverse of `(m (i₀(m)) : k)`. -/
theorem cartierWeightInv_mul_cast (m : Fin r → ℕ) (hm : ¬ ∀ i : Fin r, p ∣ m i) :
    cartierWeightInv k p m hm * (m (cartierFirstActiveIndex p m hm) : k) = 1 := by
  let a : ZMod p := m (cartierFirstActiveIndex p m hm)
  have ha : a ≠ 0 := fun h0 ↦
    cartierFirstActiveIndex_not_dvd (p := p) m hm ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hcast : (m (cartierFirstActiveIndex p m hm) : k) = algebraMap (ZMod p) k a :=
    (map_natCast (algebraMap (ZMod p) k) _).symm
  rw [cartierWeightInv, hcast, ← map_mul, inv_mul_cancel₀ ha, map_one]

/-- `cartierWeightInv k p m hm` is a unit in `k`. -/
theorem isUnit_cartierWeightInv (m : Fin r → ℕ) (hm : ¬ ∀ i : Fin r, p ∣ m i) :
    IsUnit (cartierWeightInv k p m hm) :=
  IsUnit.of_mul_eq_one _ (cartierWeightInv_mul_cast (k := k) m hm)

/-- Global logarithmic Cartier cochain homotopy identity in characteristic `p`:
`d_log ∘ K_p + K_p ∘ d_log = id - ι_p ∘ Π_p`. -/
theorem logDeRhamDiff_cartierHomotopy_add (z : Ωlog[k, r]) :
    logDeRhamDiff k r (cartierHomotopy k r p z) +
        cartierHomotopy k r p (logDeRhamDiff k r z) =
      z - cartierIncl k r p (cartierProj k r p z) := by
  let b := (AddMonoidAlgebra.basis (Fin r → ℕ) k).tensorProduct
    (Pi.basisFun k (Fin r)).ExteriorAlgebra
  refine LinearMap.congr_fun (b.ext
    (f₁ := logDeRhamDiff k r ∘ₗ cartierHomotopy k r p + cartierHomotopy k r p ∘ₗ logDeRhamDiff k r)
    (f₂ := LinearMap.id - (cartierIncl k r p).toLinearMap ∘ₗ cartierProj k r p) fun ⟨m, S⟩ ↦ ?_) z
  simp only [b, Basis.tensorProduct_apply', AddMonoidAlgebra.basis_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply]
  by_cases hm : ∀ i : Fin r, p ∣ m i
  · have hv0 : logWeightVector k r m = 0 := by
      ext i; rw [logWeightVector_apply, Pi.zero_apply]; exact natCast_eq_zero_of_dvd (hm i)
    have hmul : p • (fun i : Fin r ↦ m i / p) = m := funext fun i ↦ Nat.mul_div_cancel' (hm i)
    simp [hm, hv0, hmul]
  · rw [cartierProj_single_tmul, ite_eq_right hm, map_zero, sub_zero,
      cartierHomotopy_single_tmul_of_not_dvd m hm, logDeRhamDiff_single_tmul,
      logDeRhamDiff_single_tmul, cartierHomotopy_single_tmul_of_not_dvd m hm, one_mul]
    exact diff_contract_single_tmul m (cartierFirstActiveIndex p m hm) _
      (cartierWeightInv_mul_cast m hm) _

/-- Degree-wise Cartier homotopy identity (`q = 0` and `q + 1`). -/
theorem logDeRhamDegreeDiff_cartierDegreeHomotopy_add :
    (∀ z : Ωlog[k, r; 0], cartierDegreeHomotopy k r p 0 (logDeRhamDegreeDiff k r 0 z) =
        z - cartierDegreeIncl k r p 0 (cartierDegreeProj k r p 0 z)) ∧
    (∀ (q : ℕ) (z : Ωlog[k, r; q + 1]),
      logDeRhamDegreeDiff k r q (cartierDegreeHomotopy k r p q z) +
          cartierDegreeHomotopy k r p (q + 1) (logDeRhamDegreeDiff k r (q + 1) z) =
        z - cartierDegreeIncl k r p (q + 1) (cartierDegreeProj k r p (q + 1) z)) :=
  degree_homotopy_eq (cartierHomotopy k r p) ((cartierIncl k r p).toLinearMap ∘ₗ cartierProj k r p)
    (fun q ↦ cartierDegreeIncl k r p q ∘ₗ cartierDegreeProj k r p q)
    (fun m a ↦ by
      by_cases hm : ∀ i : Fin r, p ∣ m i
      · exact cartierHomotopy_single_tmul_of_dvd m hm a 1
      · rw [cartierHomotopy_single_tmul_of_not_dvd m hm, CliffordAlgebra.contractLeft_one,
          TensorProduct.tmul_zero])
    (cartierHomotopy_mem_baseChange (p := p))
    (fun q z ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        baseChange_subtype_cartierDegreeIncl, baseChange_subtype_cartierDegreeProj])
    (logDeRhamDiff_cartierHomotopy_add (p := p))

private lemma cartier_cocycle_sub_mem_exact (q : ℕ) (z : Ωlog[k, r; q])
    (hz : logDeRhamDegreeDiff k r q z = 0) :
    z - cartierDegreeIncl k r p q (cartierDegreeProj k r p q z) ∈ logDeRhamExactSubmodule k r q :=
  cocycle_sub_mem_exact_of_homotopy (cartierDegreeHomotopy k r p)
    (fun n ↦ cartierDegreeIncl k r p n ∘ₗ cartierDegreeProj k r p n)
    (logDeRhamDegreeDiff_cartierDegreeHomotopy_add (k := k) (r := r) (p := p)) q z hz

variable (k r p) in
/-- Kato's `k`-linear logarithmic Cartier equivalence
`C_log⁻¹ : Ω^q_log(k, r) ≃ₗ[k] H^q(Ω^•_log(k, r), d_log)` in prime characteristic `p`. -/
noncomputable def inverseCartierEquiv (q : ℕ) : Ωlog[k, r; q] ≃ₗ[k] logDeRhamCohomology k r q :=
  cohomEquivOfRetract (logDeRhamDegreeDiff k r q) (logDeRhamExactSubmodule k r q)
    (logDeRhamCohomologySubmodule k r q) (mem_logDeRhamCohomologySubmodule_iff q)
    (cartierDegreeIncl k r p q) (cartierDegreeProj k r p q)
    (logDeRhamDegreeDiff_cartierDegreeIncl (p := p) q)
    (cartierDegreeProj_exact_le_ker q) (cartierDegreeProj_cartierDegreeIncl q)
    (cartier_cocycle_sub_mem_exact q)

/-- `inverseCartierEquiv k r p q` maps `ω` to the cohomology class `[ι_p(ω)]`. -/
@[simp, grind =] theorem inverseCartierEquiv_apply (q : ℕ) (ω : Ωlog[k, r; q]) :
    inverseCartierEquiv k r p q ω = logDeRhamCohomologyMk (cartierDegreeIncl k r p q ω)
      (logDeRhamDegreeDiff_cartierDegreeIncl (p := p) q ω) :=
  Subtype.ext <| (cohomEquivOfRetract_coe_apply _ _ _ _ _ _ _ _ _ _ ω).trans
    (coe_logDeRhamCohomologyMk (cartierDegreeIncl k r p q ω)
      (logDeRhamDegreeDiff_cartierDegreeIncl (p := p) q ω)).symm

/-- `(inverseCartierEquiv k r p q).symm` evaluates on a cocycle class `[z]` via `Π_p(z)`. -/
@[simp, grind =] theorem inverseCartierEquiv_symm_mk (q : ℕ) (z : Ωlog[k, r; q])
    (hz : logDeRhamDegreeDiff k r q z = 0) :
    (inverseCartierEquiv k r p q).symm (logDeRhamCohomologyMk z hz) =
      cartierDegreeProj k r p q z :=
  cohomEquivOfRetract_symm_apply _ _ _ _ _ _ _ _ _ _ (logDeRhamCohomologyMk z hz) z
    (coe_logDeRhamCohomologyMk z hz)

variable (k r p) in
/-- Kato's inverse logarithmic Cartier map `C_log⁻¹ : Ω^q_log(k, r) →ₗ[k] H^q(Ω^•_log(k, r))`. -/
noncomputable def inverseCartierMap (q : ℕ) : Ωlog[k, r; q] →ₗ[k] logDeRhamCohomology k r q :=
  (inverseCartierEquiv k r p q).toLinearMap

/-- Definitional unfolding of `inverseCartierMap k r p q`. -/
theorem inverseCartierMap_def (q : ℕ) :
    inverseCartierMap k r p q = (inverseCartierEquiv k r p q).toLinearMap := by rfl

variable (k r p) in
/-- Kato's direct logarithmic Cartier map `C_log : H^q(Ω^•_log(k, r)) →ₗ[k] Ω^q_log(k, r)`. -/
noncomputable def directCartierMap (q : ℕ) : logDeRhamCohomology k r q →ₗ[k] Ωlog[k, r; q] :=
  (inverseCartierEquiv k r p q).symm.toLinearMap

/-- Definitional unfolding of `directCartierMap k r p q`. -/
theorem directCartierMap_def (q : ℕ) :
    directCartierMap k r p q = (inverseCartierEquiv k r p q).symm.toLinearMap := by rfl

/-- `inverseCartierMap k r p q` maps `ω` to the cohomology class `[ι_p(ω)]`. -/
@[simp, grind =] theorem inverseCartierMap_apply (q : ℕ) (ω : Ωlog[k, r; q]) :
    inverseCartierMap k r p q ω = logDeRhamCohomologyMk (cartierDegreeIncl k r p q ω)
      (logDeRhamDegreeDiff_cartierDegreeIncl (p := p) q ω) := inverseCartierEquiv_apply q ω

/-- `directCartierMap k r p q` evaluates on a cocycle class `[z]` via `Π_p(z)`. -/
@[simp, grind =] theorem directCartierMap_mk (q : ℕ) (z : Ωlog[k, r; q])
    (hz : logDeRhamDegreeDiff k r q z = 0) :
    directCartierMap k r p q (logDeRhamCohomologyMk z hz) = cartierDegreeProj k r p q z :=
  inverseCartierEquiv_symm_mk q z hz

/-- `C_log ∘ C_log⁻¹ = id` in every degree `q : ℕ`. -/
@[simp, grind =] theorem directCartierMap_comp_inverseCartierMap (q : ℕ) :
    directCartierMap k r p q ∘ₗ inverseCartierMap k r p q = LinearMap.id :=
  (inverseCartierEquiv k r p q).symm_comp

/-- `C_log⁻¹ ∘ C_log = id` in every degree `q : ℕ`. -/
@[simp, grind =] theorem inverseCartierMap_comp_directCartierMap (q : ℕ) :
    inverseCartierMap k r p q ∘ₗ directCartierMap k r p q = LinearMap.id :=
  (inverseCartierEquiv k r p q).comp_symm

/-- `C_log⁻¹` intertwines the wedge product on `Ω^•_log(k, r)` with the cup product on cohomology:
`C_log⁻¹(α ∧ β) = C_log⁻¹(α) ⌣ C_log⁻¹(β)`. -/
theorem inverseCartierMap_wedge (q₁ q₂ : ℕ) (α : Ωlog[k, r; q₁]) (β : Ωlog[k, r; q₂]) :
    inverseCartierMap k r p (q₁ + q₂) (logDeRhamWedge k r q₁ q₂ α β) =
      logDeRhamCupProduct k r q₁ q₂ (inverseCartierMap k r p q₁ α)
        (inverseCartierMap k r p q₂ β) := by
  rw [inverseCartierMap_apply, inverseCartierMap_apply, inverseCartierMap_apply,
    logDeRhamCupProduct_mk]
  refine Subtype.ext <| (coe_logDeRhamCohomologyMk _ _).trans <|
    (congrArg ((logDeRhamExactSubmodule k r (q₁ + q₂)).mkQ) ?_).trans
      (coe_logDeRhamCohomologyMk _ _).symm
  apply TauCeti.exteriorPower.baseChange_subtype_injective _ (q₁ + q₂)
  rw [baseChange_subtype_cartierDegreeIncl, baseChange_subtype_logDeRhamWedge,
    baseChange_subtype_logDeRhamWedge, baseChange_subtype_cartierDegreeIncl,
    baseChange_subtype_cartierDegreeIncl, map_mul]

variable (k r p) in
/-- Explicit `k`-basis of `H^0(Ω^•_log(k, r), d_log)` in characteristic `p`, indexed by `ℕ^r`. -/
noncomputable def logDeRhamCohomologyZeroBasis :
    Basis (Fin r → ℕ) k (logDeRhamCohomology k r 0) :=
  let e0 : Ωlog[k, r; 0] ≃ₗ[k] Alog[k, r] :=
    TensorProduct.congr (LinearEquiv.refl k _) (exteriorPower.zeroEquiv k (Fin r → k)) ≪≫ₗ
      TensorProduct.rid k _
  (AddMonoidAlgebra.basis (Fin r → ℕ) k).map (e0.symm ≪≫ₗ inverseCartierEquiv k r p 0)

/-- Evaluation of `logDeRhamCohomologyZeroBasis` at an exponent `n : Fin r → ℕ`. -/
@[simp, grind =] theorem logDeRhamCohomologyZeroBasis_apply (n : Fin r → ℕ) :
    logDeRhamCohomologyZeroBasis k r p n =
      inverseCartierEquiv k r p 0
        (single n 1 ⊗ₜ[k] (exteriorPower.zeroEquiv k (Fin r → k)).symm 1) := by
  simp [logDeRhamCohomologyZeroBasis]

variable (k r p) in
/-- Explicit `k`-basis of `H^1(Ω^•_log(k, r), d_log)` in characteristic `p`, indexed by
`(Fin r → ℕ) × Set.powersetCard (Fin r) 1`. -/
noncomputable def logDeRhamCohomologyOneBasis :
    Basis ((Fin r → ℕ) × Set.powersetCard (Fin r) 1) k (logDeRhamCohomology k r 1) :=
  ((AddMonoidAlgebra.basis (Fin r → ℕ) k).tensorProduct
    ((Pi.basisFun k (Fin r)).exteriorPower 1)).map (inverseCartierEquiv k r p 1)

/-- Evaluation of `logDeRhamCohomologyOneBasis` at `(n, S)`. -/
@[simp, grind =] theorem logDeRhamCohomologyOneBasis_apply (n : Fin r → ℕ)
    (S : Set.powersetCard (Fin r) 1) : logDeRhamCohomologyOneBasis k r p (n, S) =
      inverseCartierEquiv k r p 1 (single n 1 ⊗ₜ[k] (Pi.basisFun k (Fin r)).exteriorPower 1 S) := by
  simp [logDeRhamCohomologyOneBasis, Basis.tensorProduct_apply']
end PrimeChar
section PrimeCharNontrivial
/-- For any nontrivial `ZMod p`-algebra `k` (`p` prime) and `1 ≤ r`, both `H^0` and `H^1` of
`Ω^•_log(k, r)` are free, infinitely generated (`¬ Module.Finite`), and `Nontrivial`. -/
theorem free_and_infinite_logDeRhamCohomology_zero_and_one (k : Type*) [CommRing k] [Nontrivial k]
    {r : ℕ} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (hr : 1 ≤ r) :
    (Module.Free k (logDeRhamCohomology k r 0) ∧
      ¬ Module.Finite k (logDeRhamCohomology k r 0) ∧
      Nontrivial (logDeRhamCohomology k r 0)) ∧
    (Module.Free k (logDeRhamCohomology k r 1) ∧
      ¬ Module.Finite k (logDeRhamCohomology k r 1) ∧
      Nontrivial (logDeRhamCohomology k r 1)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty ↥(Set.powersetCard (Fin r) 1) := ⟨⟨{⟨0, hr⟩}, Finset.card_singleton _⟩⟩
  exact ⟨infinite_of_basis (logDeRhamCohomologyZeroBasis k r p),
    infinite_of_basis (logDeRhamCohomologyOneBasis k r p)⟩

/-- Explicit non-vanishing witness `[x_0^p ⊗ e_0] = C_log⁻¹(x_0 ⊗ e_0) ≠ 0` in `H^1(Ω^•_log(k, r))`
for a nontrivial `ZMod p`-algebra `k` (`p` prime) and `1 ≤ r`. -/
theorem inverseCartierMap_x0_dlog_ne_zero (k : Type*) [CommRing k] [Nontrivial k]
    {r : ℕ} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (hr : 1 ≤ r) :
    let i₀ : Fin r := ⟨0, hr⟩
    let S₀ : Set.powersetCard (Fin r) 1 := ⟨{i₀}, Finset.card_singleton i₀⟩
    let ω₀ : Ωlog[k, r; 1] :=
      single (Pi.single i₀ 1) 1 ⊗ₜ[k] (Pi.basisFun k (Fin r)).exteriorPower 1 S₀
    inverseCartierMap k r p 1 ω₀ ≠ 0 := by
  intro i₀ S₀ ω₀ h0
  have hb : inverseCartierMap k r p 1 ω₀ =
      logDeRhamCohomologyOneBasis k r p (Pi.single i₀ 1, S₀) := by
    rw [logDeRhamCohomologyOneBasis_apply, inverseCartierMap_def, LinearEquiv.coe_coe]
  exact (logDeRhamCohomologyOneBasis k r p).ne_zero (Pi.single i₀ 1, S₀) (hb ▸ h0)
end PrimeCharNontrivial
end Cartier
end AddMonoidAlgebra
end
