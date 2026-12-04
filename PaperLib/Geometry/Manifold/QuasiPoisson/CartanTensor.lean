module

public import TauCeti.Algebra.Lie.Killing.DualBasis
public import TauCeti.Algebra.Lie.Killing.Duality
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
public import TauCeti.Algebra.Lie.Weights.Borel

import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Sl2.Killing

/-!
# Cartan Three-Form, Casimir Wedge Contractions, and Quasi-Poisson Double Bivectors

Over a field `K` and a Lie algebra `L`, `killingForm K L` induces the alternating Cartan three-form
`η(x, y, z) = (1 / 12) κ(x, ⁅y, z⁆)` (`QuasiPoisson.CartanTensor.cartanThreeForm`). When `L` is
finite-dimensional with nondegenerate Killing form (`[LieAlgebra.IsKilling K L]`), contraction
against a basis and `TauCeti.killingDualBasis` defines a basis-independent Casimir contraction
`QuasiPoisson.CartanTensor.casimirContract` and a sharp wedge map
`QuasiPoisson.CartanTensor.casimirWedgeSharp` producing the left-trivialized bivector sharp maps on
`G`, the internal fusion double `D(G) = G × G`, the reparametrized double `(a, b) = (u, v u)`, and
the logarithmic-double ambient triple `G × G × G`, together with exact differential pushforward
identities and the quasi-Hamiltonian two-form on `D(G)`.

## Main declarations

- `QuasiPoisson.CartanTensor.cartanThreeForm`, `QuasiPoisson.CartanTensor.cartanThreeForm_cyclic`,
  `QuasiPoisson.CartanTensor.cartanThreeForm_map_lieEquiv`,
  `QuasiPoisson.CartanTensor.cartanThreeForm_eq_zero_of_killingForm_lie_eq_zero`,
  `QuasiPoisson.CartanTensor.cartanThreeForm_eq_zero_of_isLieAbelian_subalgebra`,
  `QuasiPoisson.CartanTensor.cartanThreeForm_eq_zero_of_derived_orthogonal`,
  `QuasiPoisson.CartanTensor.cartanThreeForm_borelSubalgebra_eq_zero`,
  `QuasiPoisson.CartanTensor.cartanThreeForm_ne_zero`.
- `QuasiPoisson.CartanTensor.IsKillingIsometry`, `QuasiPoisson.CartanTensor.casimirContract`,
  `QuasiPoisson.CartanTensor.casimirContract_eq_sum_basis`,
  `QuasiPoisson.CartanTensor.casimirContract_compl₁₂_of_isKillingIsometry`,
  `QuasiPoisson.CartanTensor.casimirContract_ad_add_eq_zero`.
- `QuasiPoisson.CartanTensor.casimirWedgeSharp`,
  `QuasiPoisson.CartanTensor.casimirWedgeSharp_eq_sum_basis`,
  `QuasiPoisson.CartanTensor.casimirWedgeSharp_apply_eq_killingDuality`,
  `QuasiPoisson.CartanTensor.casimirWedgeSharp_skew`,
  `QuasiPoisson.CartanTensor.casimirWedgeSharp_swap`,
  `QuasiPoisson.CartanTensor.map_casimirWedgeSharp`,
  `QuasiPoisson.CartanTensor.casimirWedgeSharp_comp_isKillingIsometry`.
- `QuasiPoisson.CartanTensor.reparamDifferential`, `QuasiPoisson.CartanTensor.extendedDifferential`,
  `QuasiPoisson.CartanTensor.tripleDifferential`, `QuasiPoisson.CartanTensor.groupBivectorSharp`,
  `QuasiPoisson.CartanTensor.doubleBivectorSharp`,
  `QuasiPoisson.CartanTensor.reparamDoubleBivectorSharp`,
  `QuasiPoisson.CartanTensor.pushforward_doubleBivectorSharp_eq_reparam`,
  `QuasiPoisson.CartanTensor.extendedDoubleBivectorSharp`,
  `QuasiPoisson.CartanTensor.pushforward_reparamDoubleBivectorSharp_eq_extended`,
  `QuasiPoisson.CartanTensor.pushforward_doubleBivectorSharp_eq_extended`,
  `QuasiPoisson.CartanTensor.doubleTwoForm`.
- `QuasiPoisson.CartanTensor.isKilling_slFinTwo_rat`,
  `QuasiPoisson.CartanTensor.cartanThreeForm_slFinTwo_rat_ne_zero`,
  `QuasiPoisson.CartanTensor.slFinTwoBorelSubalgebra`,
  `QuasiPoisson.CartanTensor.cartanThreeForm_slFinTwoBorelSubalgebra_rat_eq_zero`.
-/

public section

open LieAlgebra LieModule Module

namespace QuasiPoisson.CartanTensor

/-! ### The Cartan three-form and isotropic subalgebra vanishing -/

section CartanThreeForm

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- Multilinear underlying map `(v₀, v₁, v₂) ↦ (12 : K)⁻¹ * κ(v₀, ⁅v₁, v₂⁆)` of the Cartan
three-form on a Lie algebra `L` over `K`. -/
private noncomputable def cartanMultilinear :
    MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ L) K where
  toFun v := (12 : K)⁻¹ * killingForm K L (v 0) ⁅v 1, v 2⁆
  map_update_add' v i x y := by
    have ⟨h01, h02, h12⟩ : (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 :=
      ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> try omega
    · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl]
      simp only [Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02,
        map_add, LinearMap.add_apply, mul_add]
    · rw [show (⟨0 + 1, hi⟩ : Fin 3) = 1 from rfl]
      simp only [Function.update_self, Function.update_of_ne h01.symm, Function.update_of_ne h12,
        add_lie, map_add, mul_add]
    · rw [show (⟨0 + 1 + 1, hi⟩ : Fin 3) = 2 from rfl]
      simp only [Function.update_self, Function.update_of_ne h02.symm,
        Function.update_of_ne h12.symm, lie_add, map_add, mul_add]
  map_update_smul' v i c x := by
    have ⟨h01, h02, h12⟩ : (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 :=
      ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> try omega
    · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl]
      simp only [Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02,
        map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]
    · rw [show (⟨0 + 1, hi⟩ : Fin 3) = 1 from rfl]
      simp only [Function.update_self, Function.update_of_ne h01.symm, Function.update_of_ne h12,
        smul_lie, map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm]
    · rw [show (⟨0 + 1 + 1, hi⟩ : Fin 3) = 2 from rfl]
      simp only [Function.update_self, Function.update_of_ne h02.symm,
        Function.update_of_ne h12.symm, lie_smul, map_smul, smul_eq_mul, RingHom.id_apply,
        mul_left_comm]

/-- The **Cartan three-form** `η ∈ ⋀³ L*` on a Lie algebra `L` over a field `K`, sending
`(v₀, v₁, v₂)` to `(12 : K)⁻¹ * killingForm K L (v₀) ⁅v₁, v₂⁆`. Alternatingness holds over every
field by the `ad`-invariance of the trace form `κ(x, ⁅x, z⁆) = κ(⁅x, x⁆, z) = 0`. -/
noncomputable def cartanThreeForm : AlternatingMap K L K (Fin 3) where
  __ := cartanMultilinear K L
  map_eq_zero_of_eq' v i j hv hij := by
    have h01 (x z : L) : killingForm K L x ⁅x, z⁆ = 0 := by
      rw [← LieModule.traceForm_apply_lie_apply K L L x x z, lie_self, map_zero,
        LinearMap.zero_apply]
    have h02 (x y : L) : killingForm K L x ⁅y, x⁆ = 0 := by
      rw [← lie_skew y x, map_neg, h01, neg_zero]
    change (12 : K)⁻¹ * killingForm K L (v 0) ⁅v 1, v 2⁆ = 0
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;> try omega
    · rw [show v 0 = v 1 from hv, h01, mul_zero]
    · rw [show v 0 = v 2 from hv, h02, mul_zero]
    · rw [← show v 1 = v 0 from hv, h01, mul_zero]
    · rw [show v 1 = v 2 from hv, lie_self, map_zero, mul_zero]
    · rw [← show v 2 = v 0 from hv, h02, mul_zero]
    · rw [← show v 2 = v 1 from hv, lie_self, map_zero, mul_zero]

/-- Defining formula for `cartanThreeForm`. -/
theorem cartanThreeForm_def (v : Fin 3 → L) :
    cartanThreeForm K L v = (12 : K)⁻¹ * killingForm K L (v 0) ⁅v 1, v 2⁆ := by rfl

variable {K L}

@[simp, grind =]
theorem cartanThreeForm_apply (v : Fin 3 → L) :
    cartanThreeForm K L v = (12 : K)⁻¹ * killingForm K L (v 0) ⁅v 1, v 2⁆ := by rfl

/-- **Cyclic invariance of the Cartan three-form**: `η(x, y, z) = η(y, z, x)`. -/
theorem cartanThreeForm_cyclic (x y z : L) :
    cartanThreeForm K L ![x, y, z] = cartanThreeForm K L ![y, z, x] := by
  simp only [cartanThreeForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  congr 1
  rw [← LieModule.traceForm_apply_lie_apply K L L x y z, LieModule.traceForm_comm K L L ⁅x, y⁆ z,
    ← LieModule.traceForm_apply_lie_apply K L L z x y, LieModule.traceForm_comm K L L ⁅z, x⁆ y]

/-- Pullback of `cartanThreeForm` along any Lie algebra equivalence `φ : L ≃ₗ⁅K⁆ L'` is
`cartanThreeForm K L`. -/
theorem cartanThreeForm_compLinearMap_lieEquiv {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (φ : L ≃ₗ⁅K⁆ L') :
    (cartanThreeForm K L').compLinearMap φ.toLinearMap = cartanThreeForm K L := by
  ext v
  change (12 : K)⁻¹ * killingForm K L' (φ (v 0)) ⁅φ (v 1), φ (v 2)⁆ =
    (12 : K)⁻¹ * killingForm K L (v 0) ⁅v 1, v 2⁆
  rw [← φ.map_lie, LieAlgebra.killingForm_of_equiv_apply]

/-- **Automorphism invariance of the Cartan three-form**: `cartanThreeForm` is preserved under any
Lie algebra equivalence `φ : L ≃ₗ⁅K⁆ L'` (in particular any automorphism `φ : L ≃ₗ⁅K⁆ L`). -/
theorem cartanThreeForm_map_lieEquiv {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (φ : L ≃ₗ⁅K⁆ L') (v : Fin 3 → L) :
    cartanThreeForm K L' (φ ∘ v) = cartanThreeForm K L v := by
  simpa [Function.comp_def] using
    AlternatingMap.congr_fun (cartanThreeForm_compLinearMap_lieEquiv φ) v

/-- **Submodule vanishing criterion for the Cartan three-form**: if `κ(x, ⁅y, z⁆) = 0` for all
`x, y, z ∈ B`, then the restriction of `cartanThreeForm K L` to `B` vanishes identically. -/
theorem cartanThreeForm_eq_zero_of_killingForm_lie_eq_zero {B : Submodule K L}
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, killingForm K L x ⁅y, z⁆ = 0) :
    (cartanThreeForm K L).compLinearMap B.subtype = 0 := by
  ext v; simp [hB (v 0).1 (v 0).2 (v 1).1 (v 1).2 (v 2).1 (v 2).2]

/-- **Abelian subalgebra vanishing**: `cartanThreeForm K L` vanishes on every abelian Lie
subalgebra `B` of `L`. -/
theorem cartanThreeForm_eq_zero_of_isLieAbelian_subalgebra (B : LieSubalgebra K L)
    [IsLieAbelian B] :
    (cartanThreeForm K L).compLinearMap B.toSubmodule.subtype = 0 :=
  cartanThreeForm_eq_zero_of_killingForm_lie_eq_zero fun x _ _ hy _ hz ↦ by
    rw [LieSubalgebra.lie_eq_zero_of_mem hy hz, map_zero]

/-- **Derived-orthogonal subalgebra vanishing**: if every bracket `⁅y, z⁆` of elements of a Lie
subalgebra `B` lies in the Killing orthogonal complement `B^⊥`, then `cartanThreeForm K L`
vanishes on `B`. -/
theorem cartanThreeForm_eq_zero_of_derived_orthogonal {B : LieSubalgebra K L}
    (hB : ∀ y ∈ B, ∀ z ∈ B, ⁅y, z⁆ ∈ (killingForm K L).orthogonal B.toSubmodule) :
    (cartanThreeForm K L).compLinearMap B.toSubmodule.subtype = 0 :=
  cartanThreeForm_eq_zero_of_killingForm_lie_eq_zero fun x hx y hy z hz ↦
    LinearMap.BilinForm.mem_orthogonal_iff.mp (hB y hy z hz) x hx

/-- On any nontrivial Killing Lie algebra over a field where `12 ≠ 0`, `cartanThreeForm K L` is
nonzero. -/
theorem cartanThreeForm_ne_zero [NeZero (12 : K)] [Nontrivial L] [LieAlgebra.IsKilling K L] :
    cartanThreeForm K L ≠ 0 := by
  obtain ⟨x, y, z, hxyz⟩ := TauCeti.exists_killingForm_lie_ne_zero (K := K) (L := L)
  intro hzero
  have happ := AlternatingMap.congr_fun hzero ![z, x, y]
  simp only [cartanThreeForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_apply,
    mul_eq_zero, inv_eq_zero] at happ
  exact happ.elim (NeZero.ne (12 : K)) fun h ↦ hxyz (by rwa [LieModule.traceForm_comm K L L])

/-- **Borel subalgebra vanishing**: in characteristic zero, `cartanThreeForm K L` vanishes
identically on every Borel subalgebra `TauCeti.borelSubalgebra H b = H ⊕ n⁺` attached to a
splitting Cartan subalgebra `H` and base `b`, because `⁅𝔟, 𝔟⁆ ≤ n⁺ ≤ 𝔟^⊥`. -/
theorem cartanThreeForm_borelSubalgebra_eq_zero [CharZero K] [FiniteDimensional K L]
    [LieAlgebra.IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable K H L] (b : (LieAlgebra.IsKilling.rootSystem H).Base) :
    (cartanThreeForm K L).compLinearMap (TauCeti.borelSubalgebra H b).toSubmodule.subtype = 0 := by
  refine cartanThreeForm_eq_zero_of_derived_orthogonal fun y hy z hz ↦ ?_
  have hw : ⁅y, z⁆ ∈ TauCeti.positiveNilradical H b :=
    TauCeti.lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra H b hy hz
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro x hx
  rw [TauCeti.borelSubalgebra_toSubmodule, Submodule.mem_sup] at hx
  obtain ⟨u, hu, m, hm, rfl⟩ := hx
  change m ∈ TauCeti.positiveNilradical H b at hm
  rw [TauCeti.mem_positiveNilradical, TauCeti.rootSpaceSpan_eq_iSup] at hw hm
  have huw : killingForm K L u ⁅y, z⁆ = 0 := by
    have hu0 : u ∈ rootSpace H (0 : H → K) := by rw [LieAlgebra.rootSpace_zero_eq K L H]; exact hu
    refine LieSubmodule.iSup_induction (motive := fun w ↦ killingForm K L u w = 0) _ hw
      (fun α w hwα ↦ LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H
        hu0 hwα (by simp [(Finset.mem_filter.mp α.1.2).2]))
      (by simp) (fun _ _ hw₁ hw₂ ↦ by simp [hw₁, hw₂])
  have hmw : killingForm K L m ⁅y, z⁆ = 0 := by
    refine LieSubmodule.iSup_induction (motive := fun v ↦ killingForm K L v ⁅y, z⁆ = 0) _ hm
      (fun β v hvβ ↦ LieSubmodule.iSup_induction (motive := fun w ↦ killingForm K L v w = 0) _ hw
        (fun α w hwα ↦ TauCeti.killingForm_eq_zero_of_mem_posRoots β.2 α.2 hvβ hwα) (by simp)
        (fun _ _ hw₁ hw₂ ↦ by simp [hw₁, hw₂]))
      (by simp) (fun _ _ hv₁ hv₂ ↦ by simp [hv₁, hv₂])
  rw [map_add, LinearMap.add_apply, huw, hmw, add_zero]

end CartanThreeForm

/-! ### Killing isometries and basis-independent Casimir contractions -/

section KillingIsometry

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A linear automorphism `g : L ≃ₗ[K] L` is a **Killing isometry** if it preserves the Killing
form `killingForm K L` in both arguments. Every Lie algebra automorphism (such as `Ad_g`) is a
Killing isometry (`isKillingIsometry_of_lieEquiv`). -/
def IsKillingIsometry (g : L ≃ₗ[K] L) : Prop :=
  ∀ x y : L, killingForm K L (g x) (g y) = killingForm K L x y

/-- Defining characterization of `IsKillingIsometry`. -/
theorem isKillingIsometry_def (g : L ≃ₗ[K] L) :
    IsKillingIsometry g ↔ ∀ x y : L, killingForm K L (g x) (g y) = killingForm K L x y := Iff.rfl

@[simp, grind =]
theorem isKillingIsometry_iff (g : L ≃ₗ[K] L) :
    IsKillingIsometry g ↔ ∀ x y : L, killingForm K L (g x) (g y) = killingForm K L x y := Iff.rfl

/-- The identity linear equivalence is a Killing isometry. -/
theorem isKillingIsometry_refl : IsKillingIsometry (LinearEquiv.refl K L) := fun _ _ ↦ rfl

/-- The inverse of a Killing isometry is a Killing isometry. -/
theorem IsKillingIsometry.symm {g : L ≃ₗ[K] L} (hg : IsKillingIsometry g) :
    IsKillingIsometry g.symm := fun x y ↦ by simpa using (hg (g.symm x) (g.symm y)).symm

/-- The composition of two Killing isometries is a Killing isometry. -/
theorem IsKillingIsometry.trans {g₁ g₂ : L ≃ₗ[K] L} (hg₁ : IsKillingIsometry g₁)
    (hg₂ : IsKillingIsometry g₂) : IsKillingIsometry (g₁.trans g₂) :=
  fun x y ↦ (hg₂ (g₁ x) (g₁ y)).trans (hg₁ x y)

/-- Every Lie algebra automorphism `φ : L ≃ₗ⁅K⁆ L` is a Killing isometry. -/
theorem isKillingIsometry_of_lieEquiv (φ : L ≃ₗ⁅K⁆ L) : IsKillingIsometry φ.toLinearEquiv :=
  fun x y ↦ LieAlgebra.killingForm_of_equiv_apply φ x y

end KillingIsometry

section CasimirContract

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- **Basis-independent Casimir contraction** of a bilinear map `F : L →ₗ[K] L →ₗ[K] W` along the
canonical Casimir two-tensor `∑ i, b_i ⊗ b_i^*` of a finite-dimensional Killing Lie algebra `L`. -/
noncomputable def casimirContract (F : L →ₗ[K] L →ₗ[K] W) : W :=
  ∑ i, F (Module.finBasis K L i) (TauCeti.killingDualBasis (Module.finBasis K L) i)

/-- Defining formula for `casimirContract`. -/
theorem casimirContract_def (F : L →ₗ[K] L →ₗ[K] W) :
    casimirContract K L F =
      ∑ i, F (Module.finBasis K L i) (TauCeti.killingDualBasis (Module.finBasis K L) i) := by rfl

/-- **Basis independence of `casimirContract`**: for every finite basis `b` of `L`,
`casimirContract K L F` equals `∑ i, F (b i) (TauCeti.killingDualBasis b i)`. -/
theorem casimirContract_eq_sum_basis (F : L →ₗ[K] L →ₗ[K] W) {ι : Type*} [DecidableEq ι]
    [Fintype ι] (b : Module.Basis ι K L) :
    casimirContract K L F = ∑ i, F (b i) (TauCeti.killingDualBasis b i) :=
  F.sum_apply_dualBasis_eq (IsKilling.killingForm_nondegenerate K L) (Module.finBasis K L) b

@[simp, grind =]
theorem casimirContract_zero : casimirContract K L (0 : L →ₗ[K] L →ₗ[K] W) = 0 := by
  simp [casimirContract_def]

@[simp, grind =]
theorem casimirContract_add (F G : L →ₗ[K] L →ₗ[K] W) :
    casimirContract K L (F + G) = casimirContract K L F + casimirContract K L G := by
  simp [casimirContract_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem casimirContract_smul (c : K) (F : L →ₗ[K] L →ₗ[K] W) :
    casimirContract K L (c • F) = c • casimirContract K L F := by
  simp [casimirContract_def, Finset.smul_sum]

/-- **Symmetry of `casimirContract`**: because the Killing form is symmetric, flipping the two
arguments of `F` leaves `casimirContract K L F` unchanged. -/
@[simp]
theorem casimirContract_flip (F : L →ₗ[K] L →ₗ[K] W) :
    casimirContract K L F.flip = casimirContract K L F := by
  let b := Module.finBasis K L
  have hdual : TauCeti.killingDualBasis (TauCeti.killingDualBasis b) = b :=
    (killingForm K L).dualBasis_dualBasis (IsKilling.killingForm_nondegenerate K L)
      ⟨LieModule.traceForm_comm K L L⟩ b
  rw [casimirContract_def, casimirContract_eq_sum_basis K L F (TauCeti.killingDualBasis b)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.flip_apply, hdual]

/-- **Orthogonal invariance of `casimirContract`**: precomposing both arguments of `F` with a
Killing isometry `g` leaves `casimirContract K L F` invariant. -/
theorem casimirContract_compl₁₂_of_isKillingIsometry (F : L →ₗ[K] L →ₗ[K] W) {g : L ≃ₗ[K] L}
    (hg : IsKillingIsometry g) :
    casimirContract K L (F.compl₁₂ g.toLinearMap g.toLinearMap) = casimirContract K L F := by
  let b := Module.finBasis K L
  let F' : L →ₗ[K] L →ₗ[K] W := F.compl₁₂ LinearMap.id g.toLinearMap
  have hadj : LinearMap.IsAdjointPair (killingForm K L) (killingForm K L)
      g.symm.toLinearMap g.toLinearMap := fun x y ↦ by simpa using hg.symm x (g y)
  calc casimirContract K L (F.compl₁₂ g.toLinearMap g.toLinearMap)
      = ∑ i, F' (g (b i)) (TauCeti.killingDualBasis b i) := rfl
    _ = ∑ i, F' (b i) (g.symm (TauCeti.killingDualBasis b i)) :=
        F'.sum_apply_dualBasis_of_isAdjointPair (IsKilling.killingForm_nondegenerate K L) b hadj
    _ = casimirContract K L F := by
        rw [casimirContract_def]; exact Finset.sum_congr rfl fun i _ ↦ by simp [F', b]

/-- **Infinitesimal `ad`-invariance of `casimirContract`**: the Leibniz sum of `ad K L z` across
the two slots of `casimirContract K L F` vanishes. -/
theorem casimirContract_ad_add_eq_zero (F : L →ₗ[K] L →ₗ[K] W) (z : L) :
    casimirContract K L (F.compl₁₂ (LieAlgebra.ad K L z) LinearMap.id) +
      casimirContract K L (F.compl₁₂ LinearMap.id (LieAlgebra.ad K L z)) = 0 :=
  TauCeti.sum_apply_lie_killingDualBasis_add_eq_zero F (Module.finBasis K L) z

end CasimirContract

/-! ### Left-trivialized differentials of the double reparametrization and triple embeddings -/

section Differentials

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Left-trivialized differential `(X, Y) ↦ (X, Ad_{u⁻¹}(Y) + X)` of the reparametrization
`(u, v) ↦ (u, v u)` on `G × G`. -/
def reparamDifferential (ad_u : L ≃ₗ[K] L) : (L × L) →ₗ[K] (L × L) :=
  (LinearMap.fst K L L).prod
    (ad_u.symm.toLinearMap.comp (LinearMap.snd K L L) + LinearMap.fst K L L)

/-- Defining formula for `reparamDifferential`. -/
theorem reparamDifferential_def (ad_u : L ≃ₗ[K] L) (p : L × L) :
    reparamDifferential ad_u p = (p.1, ad_u.symm p.2 + p.1) := by rfl

@[simp, grind =]
theorem reparamDifferential_apply (ad_u : L ≃ₗ[K] L) (p : L × L) :
    reparamDifferential ad_u p = (p.1, ad_u.symm p.2 + p.1) := by rfl

/-- Left-trivialized differential `(X, Y) ↦ (X, Ad_a(Ad_{b⁻¹} X) + Ad_a Y - Ad_a X, Y)` of the
logarithmic-double open embedding `(a, b) ↦ (a, a b a⁻¹, b)` from `G × G` into `G × G × G`. -/
def extendedDifferential (ad_a ad_b : L ≃ₗ[K] L) : (L × L) →ₗ[K] (L × L × L) :=
  (LinearMap.fst K L L).prod
    (((ad_a.toLinearMap.comp ad_b.symm.toLinearMap).comp (LinearMap.fst K L L) +
        ad_a.toLinearMap.comp (LinearMap.snd K L L) -
        ad_a.toLinearMap.comp (LinearMap.fst K L L)).prod
      (LinearMap.snd K L L))

/-- Defining formula for `extendedDifferential`. -/
theorem extendedDifferential_def (ad_a ad_b : L ≃ₗ[K] L) (p : L × L) :
    extendedDifferential ad_a ad_b p = (p.1, ad_a (ad_b.symm p.1) + ad_a p.2 - ad_a p.1, p.2) := by
  rfl

@[simp, grind =]
theorem extendedDifferential_apply (ad_a ad_b : L ≃ₗ[K] L) (p : L × L) :
    extendedDifferential ad_a ad_b p = (p.1, ad_a (ad_b.symm p.1) + ad_a p.2 - ad_a p.1, p.2) := by
  rfl

/-- Left-trivialized differential `(X, Y) ↦ (X, Ad_{v⁻¹} X + Y, Ad_{u⁻¹} Y + X)` of the direct
embedding `(u, v) ↦ (u, u v, v u)` from `D(G)` into `G × G × G`. -/
def tripleDifferential (ad_u ad_v : L ≃ₗ[K] L) : (L × L) →ₗ[K] (L × L × L) :=
  (LinearMap.fst K L L).prod
    ((ad_v.symm.toLinearMap.comp (LinearMap.fst K L L) + LinearMap.snd K L L).prod
      (ad_u.symm.toLinearMap.comp (LinearMap.snd K L L) + LinearMap.fst K L L))

/-- Defining formula for `tripleDifferential`. -/
theorem tripleDifferential_def (ad_u ad_v : L ≃ₗ[K] L) (p : L × L) :
    tripleDifferential ad_u ad_v p = (p.1, ad_v.symm p.1 + p.2, ad_u.symm p.2 + p.1) := by rfl

@[simp, grind =]
theorem tripleDifferential_apply (ad_u ad_v : L ≃ₗ[K] L) (p : L × L) :
    tripleDifferential ad_u ad_v p = (p.1, ad_v.symm p.1 + p.2, ad_u.symm p.2 + p.1) := by rfl

/-- `tripleDifferential` factors as `extendedDifferential` composed with `reparamDifferential`. -/
theorem extendedDifferential_comp_reparamDifferential (ad_u ad_v : L ≃ₗ[K] L) :
    extendedDifferential ad_u (ad_u.trans ad_v) ∘ₗ reparamDifferential ad_u =
      tripleDifferential ad_u ad_v := by ext p <;> simp

end Differentials

/-! ### Casimir wedge sharp maps and quasi-Poisson bivector pushforwards -/

section CasimirWedge

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- Bilinear integrand `(x, y) ↦ α (A x) • B y - α (B y) • A x` used to form the sharp map of the
Casimir wedge `∑ i, A b_i ∧ B b_i^*`. -/
private def wedgeIntegrand {V : Type*} [AddCommGroup V] [Module K V] (A B : L →ₗ[K] V)
    (α : Module.Dual K V) : L →ₗ[K] L →ₗ[K] V :=
  (LinearMap.id.smulRight B).comp (α.comp A) - ((LinearMap.id.smulRight A).comp (α.comp B)).flip

@[simp]
private theorem wedgeIntegrand_apply {V : Type*} [AddCommGroup V] [Module K V] (A B : L →ₗ[K] V)
    (α : Module.Dual K V) (x y : L) :
    wedgeIntegrand K L A B α x y = α (A x) • B y - α (B y) • A x := rfl

variable [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

/-- **Sharp map of a Casimir wedge `∑ i, A e_i ∧ B e_i^*`**: for linear maps `A, B : L →ₗ[K] V`,
`casimirWedgeSharp K L A B : V* →ₗ[K] V` sends `α` to
`casimirContract K L (fun x y ↦ α (A x) • B y - α (B y) • A x)`, so that pairing with `β : V*`
computes `∑ i, (α (A e_i) β (B e_i^*) - α (B e_i^*) β (A e_i))`. -/
noncomputable def casimirWedgeSharp {V : Type*} [AddCommGroup V] [Module K V]
    (A B : L →ₗ[K] V) : Module.Dual K V →ₗ[K] V where
  toFun α := casimirContract K L (wedgeIntegrand K L A B α)
  map_add' α β := by
    rw [show wedgeIntegrand K L A B (α + β) =
      wedgeIntegrand K L A B α + wedgeIntegrand K L A B β by ext; simp [add_smul, sub_add_sub_comm],
      casimirContract_add]
  map_smul' c α := by
    rw [show wedgeIntegrand K L A B (c • α) = c • wedgeIntegrand K L A B α by
      ext; simp [mul_smul, smul_sub], casimirContract_smul, RingHom.id_apply]

/-- Defining formula for `casimirWedgeSharp` via `casimirContract`. -/
theorem casimirWedgeSharp_def {V : Type*} [AddCommGroup V] [Module K V]
    (A B : L →ₗ[K] V) (α : Module.Dual K V) :
    casimirWedgeSharp K L A B α =
      casimirContract K L
        ((LinearMap.id.smulRight B).comp (α.comp A) -
          ((LinearMap.id.smulRight A).comp (α.comp B)).flip) := by rfl

/-- Expansion of `casimirWedgeSharp K L A B α` along any finite basis `b` of `L` and its Killing
dual basis `TauCeti.killingDualBasis b`. -/
theorem casimirWedgeSharp_eq_sum_basis {V : Type*} [AddCommGroup V] [Module K V]
    (A B : L →ₗ[K] V) {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L)
    (α : Module.Dual K V) :
    casimirWedgeSharp K L A B α =
      ∑ i, (α (A (b i)) • B (TauCeti.killingDualBasis b i) -
        α (B (TauCeti.killingDualBasis b i)) • A (b i)) := by
  change casimirContract K L (wedgeIntegrand K L A B α) = _
  rw [casimirContract_eq_sum_basis K L _ b]; rfl

/-- **Basis-free Killing-duality formula for `casimirWedgeSharp`**:
`(A ∧ B)^#(α) = B (κ⁻¹ (A* α)) - A (κ⁻¹ (B* α))`. -/
@[simp, grind =]
theorem casimirWedgeSharp_apply_eq_killingDuality {V : Type*} [AddCommGroup V] [Module K V]
    (A B : L →ₗ[K] V) (α : Module.Dual K V) :
    casimirWedgeSharp K L A B α =
      B ((TauCeti.killingDuality K L).symm (A.dualMap α)) -
        A ((TauCeti.killingDuality K L).symm (B.dualMap α)) := by
  let b := Module.finBasis K L
  rw [casimirWedgeSharp_eq_sum_basis K L A B b α, Finset.sum_sub_distrib]
  simp_rw [← map_smul B, ← map_smul A, ← map_sum B, ← map_sum A]
  have h₁ : ∑ i, α (A (b i)) • TauCeti.killingDualBasis b i =
      (TauCeti.killingDuality K L).symm (A.dualMap α) := by
    simpa only [TauCeti.killingForm_killingDuality_symm_apply, LinearMap.dualMap_apply] using
      LinearMap.BilinForm.sum_apply_smul_dualBasis (IsKilling.killingForm_nondegenerate K L) b
        ((TauCeti.killingDuality K L).symm (A.dualMap α))
  have h₂ : ∑ i, α (B (TauCeti.killingDualBasis b i)) • b i =
      (TauCeti.killingDuality K L).symm (B.dualMap α) := by
    have hsymm (i) : killingForm K L (TauCeti.killingDualBasis b i)
        ((TauCeti.killingDuality K L).symm (B.dualMap α)) =
        α (B (TauCeti.killingDualBasis b i)) := by
      rw [LieModule.traceForm_comm K L L, TauCeti.killingForm_killingDuality_symm_apply,
        LinearMap.dualMap_apply]
    simpa only [hsymm] using
      LinearMap.BilinForm.sum_apply_dualBasis_smul (IsKilling.killingForm_nondegenerate K L) b
        ((TauCeti.killingDuality K L).symm (B.dualMap α))
  rw [h₁, h₂]

variable {K L}

/-- **Skew-symmetry of `casimirWedgeSharp`**: `α ((A ∧ B)^# β) + β ((A ∧ B)^# α) = 0`. -/
theorem casimirWedgeSharp_skew {V : Type*} [AddCommGroup V] [Module K V]
    (A B : L →ₗ[K] V) (α β : Module.Dual K V) :
    α (casimirWedgeSharp K L A B β) + β (casimirWedgeSharp K L A B α) = 0 := by
  rw [casimirWedgeSharp_eq_sum_basis K L A B (Module.finBasis K L) β,
    casimirWedgeSharp_eq_sum_basis K L A B (Module.finBasis K L) α, map_sum, map_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ by simp only [map_sub, map_smul, smul_eq_mul]; ring

@[simp]
theorem casimirWedgeSharp_self {V : Type*} [AddCommGroup V] [Module K V] (A : L →ₗ[K] V) :
    casimirWedgeSharp K L A A = 0 := by ext; simp

/-- **Antisymmetry of `casimirWedgeSharp` in `(A, B)`**: swapping `A` and `B` negates the sharp
map. -/
theorem casimirWedgeSharp_swap {V : Type*} [AddCommGroup V] [Module K V] (A B : L →ₗ[K] V) :
    casimirWedgeSharp K L B A = -casimirWedgeSharp K L A B := by ext; simp [neg_sub]

/-- Left additivity of `casimirWedgeSharp`. -/
theorem casimirWedgeSharp_add_left {V : Type*} [AddCommGroup V] [Module K V]
    (A₁ A₂ B : L →ₗ[K] V) :
    casimirWedgeSharp K L (A₁ + A₂) B =
      casimirWedgeSharp K L A₁ B + casimirWedgeSharp K L A₂ B := by
  ext α
  simp only [casimirWedgeSharp_apply_eq_killingDuality,
    show (A₁ + A₂).dualMap α = A₁.dualMap α + A₂.dualMap α by ext; simp, map_add,
    LinearMap.add_apply]; abel

/-- Right additivity of `casimirWedgeSharp`. -/
theorem casimirWedgeSharp_add_right {V : Type*} [AddCommGroup V] [Module K V]
    (A B₁ B₂ : L →ₗ[K] V) :
    casimirWedgeSharp K L A (B₁ + B₂) =
      casimirWedgeSharp K L A B₁ + casimirWedgeSharp K L A B₂ := by
  ext α
  simp only [casimirWedgeSharp_apply_eq_killingDuality,
    show (B₁ + B₂).dualMap α = B₁.dualMap α + B₂.dualMap α by ext; simp, map_add,
    LinearMap.add_apply]; abel

/-- Left subtraction rule for `casimirWedgeSharp`. -/
theorem casimirWedgeSharp_sub_left {V : Type*} [AddCommGroup V] [Module K V]
    (A₁ A₂ B : L →ₗ[K] V) :
    casimirWedgeSharp K L (A₁ - A₂) B =
      casimirWedgeSharp K L A₁ B - casimirWedgeSharp K L A₂ B := by
  ext α
  simp only [casimirWedgeSharp_apply_eq_killingDuality,
    show (A₁ - A₂).dualMap α = A₁.dualMap α - A₂.dualMap α by ext; simp, map_sub,
    LinearMap.sub_apply]; abel

/-- **Functorial pushforward of `casimirWedgeSharp`**: for any linear map `T : V →ₗ[K] V'`,
`T ∘ₗ casimirWedgeSharp K L A B ∘ₗ T.dualMap = casimirWedgeSharp K L (T.comp A) (T.comp B)`. -/
theorem map_casimirWedgeSharp {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] (T : V →ₗ[K] V') (A B : L →ₗ[K] V) :
    T ∘ₗ casimirWedgeSharp K L A B ∘ₗ T.dualMap = casimirWedgeSharp K L (T.comp A) (T.comp B) := by
  ext α
  simp [show A.dualMap (T.dualMap α) = (T.comp A).dualMap α by ext; simp,
    show B.dualMap (T.dualMap α) = (T.comp B).dualMap α by ext; simp]

/-- Compatibility of `(TauCeti.killingDuality K L).symm` with a Killing isometry `g`:
`κ⁻¹ (g* γ) = g⁻¹ (κ⁻¹ γ)`. -/
private theorem killingDuality_symm_dualMap_of_isKillingIsometry {g : L ≃ₗ[K] L}
    (hg : IsKillingIsometry g) (γ : Module.Dual K L) :
    (TauCeti.killingDuality K L).symm (g.toLinearMap.dualMap γ) =
      g.symm ((TauCeti.killingDuality K L).symm γ) := by
  rw [← sub_eq_zero]
  refine (IsKilling.killingForm_nondegenerate K L).1 _ fun y ↦ ?_
  rw [map_sub, LinearMap.sub_apply, TauCeti.killingForm_killingDuality_symm_apply,
    LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap,
    ← hg (g.symm ((TauCeti.killingDuality K L).symm γ)) y, g.apply_symm_apply,
    TauCeti.killingForm_killingDuality_symm_apply, sub_self]

/-- **Orthogonal invariance of `casimirWedgeSharp`**: precomposing both `A` and `B` with a Killing
isometry `g` leaves `casimirWedgeSharp K L A B` unchanged. -/
theorem casimirWedgeSharp_comp_isKillingIsometry {V : Type*} [AddCommGroup V] [Module K V]
    (A B : L →ₗ[K] V) {g : L ≃ₗ[K] L} (hg : IsKillingIsometry g) :
    casimirWedgeSharp K L (A.comp g.toLinearMap) (B.comp g.toLinearMap) =
      casimirWedgeSharp K L A B := by
  ext α
  simp [show (A.comp g.toLinearMap).dualMap α = g.toLinearMap.dualMap (A.dualMap α) by ext; simp,
    show (B.comp g.toLinearMap).dualMap α = g.toLinearMap.dualMap (B.dualMap α) by ext; simp,
    killingDuality_symm_dualMap_of_isKillingIsometry hg]

/-- Moving a Killing isometry `g` from the right slot of `casimirWedgeSharp` to `g.symm` on the
left slot. -/
theorem casimirWedgeSharp_comp_right_isKillingIsometry {V : Type*} [AddCommGroup V] [Module K V]
    (A B : L →ₗ[K] V) {g : L ≃ₗ[K] L} (hg : IsKillingIsometry g) :
    casimirWedgeSharp K L A (B.comp g.toLinearMap) =
      casimirWedgeSharp K L (A.comp g.symm.toLinearMap) B := by
  have h := casimirWedgeSharp_comp_isKillingIsometry (A.comp g.symm.toLinearMap) B hg
  rwa [show (A.comp g.symm.toLinearMap).comp g.toLinearMap = A by ext; simp] at h

/-! ### Left-trivialized bivectors on `G`, `D(G)`, reparametrized `D(G)`, and `G × G × G` -/

variable (K L)

/-- **Left-trivialized group quasi-Poisson bivector** `π_G = (1 / 2) e_i^R ∧ e_i^L` at an element
with adjoint action `ad_g : L ≃ₗ[K] L` (where `e^L = id` and `e^R = ad_g⁻¹`). -/
noncomputable def groupBivectorSharp (ad_g : L ≃ₗ[K] L) : Module.Dual K L →ₗ[K] L :=
  (2 : K)⁻¹ • casimirWedgeSharp K L ad_g.symm.toLinearMap LinearMap.id

/-- Defining formula for `groupBivectorSharp`. -/
theorem groupBivectorSharp_def (ad_g : L ≃ₗ[K] L) :
    groupBivectorSharp K L ad_g =
      (2 : K)⁻¹ • casimirWedgeSharp K L ad_g.symm.toLinearMap LinearMap.id := by rfl

@[simp, grind =]
theorem groupBivectorSharp_apply (ad_g : L ≃ₗ[K] L) (α : Module.Dual K L) :
    groupBivectorSharp K L ad_g α =
      (2 : K)⁻¹ • ((TauCeti.killingDuality K L).symm (ad_g.symm.toLinearMap.dualMap α) -
        ad_g.symm ((TauCeti.killingDuality K L).symm α)) := by simp [groupBivectorSharp_def]

/-- When `ad_g` is a Killing isometry, `groupBivectorSharp K L ad_g α` simplifies to the
Alekseev–Kosmann-Schwarzbach–Meinrenken formula `(1 / 2) (Ad_g - Ad_{g⁻¹}) (κ⁻¹ α)`. -/
theorem groupBivectorSharp_apply_of_isKillingIsometry {ad_g : L ≃ₗ[K] L}
    (hg : IsKillingIsometry ad_g) (α : Module.Dual K L) :
    groupBivectorSharp K L ad_g α =
      (2 : K)⁻¹ • (ad_g ((TauCeti.killingDuality K L).symm α) -
        ad_g.symm ((TauCeti.killingDuality K L).symm α)) := by
  rw [groupBivectorSharp_apply, killingDuality_symm_dualMap_of_isKillingIsometry hg.symm,
    LinearEquiv.symm_symm]

/-- Skew-symmetry of `groupBivectorSharp`. -/
theorem groupBivectorSharp_skew (ad_g : L ≃ₗ[K] L) (α β : Module.Dual K L) :
    α (groupBivectorSharp K L ad_g β) + β (groupBivectorSharp K L ad_g α) = 0 := by
  rw [groupBivectorSharp_def, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
    ← smul_add, casimirWedgeSharp_skew, smul_zero]

@[simp]
theorem groupBivectorSharp_refl : groupBivectorSharp K L (LinearEquiv.refl K L) = 0 := by
  simp [groupBivectorSharp_def]

/-- **Internal fusion double bivector** `π_{D(G)} = (1 / 2) (e_i^{1L} ∧ e_i^{2R} + e_i^{1R} ∧
e_i^{2L})` on `D(G) = G × G` in left-trivialization at `(u, v)` with adjoint actions
`(ad_u, ad_v)`. -/
noncomputable def doubleBivectorSharp (ad_u ad_v : L ≃ₗ[K] L) :
    Module.Dual K (L × L) →ₗ[K] (L × L) :=
  (2 : K)⁻¹ •
    (casimirWedgeSharp K L (LinearMap.inl K L L)
        ((LinearMap.inr K L L).comp ad_v.symm.toLinearMap) +
      casimirWedgeSharp K L ((LinearMap.inl K L L).comp ad_u.symm.toLinearMap)
        (LinearMap.inr K L L))

/-- Defining formula for `doubleBivectorSharp`. -/
theorem doubleBivectorSharp_def (ad_u ad_v : L ≃ₗ[K] L) :
    doubleBivectorSharp K L ad_u ad_v =
      (2 : K)⁻¹ •
        (casimirWedgeSharp K L (LinearMap.inl K L L)
            ((LinearMap.inr K L L).comp ad_v.symm.toLinearMap) +
          casimirWedgeSharp K L ((LinearMap.inl K L L).comp ad_u.symm.toLinearMap)
            (LinearMap.inr K L L)) := by rfl

@[simp, grind =]
theorem doubleBivectorSharp_apply (ad_u ad_v : L ≃ₗ[K] L) (α : Module.Dual K (L × L)) :
    doubleBivectorSharp K L ad_u ad_v α =
      (2 : K)⁻¹ •
        (casimirWedgeSharp K L (LinearMap.inl K L L)
            ((LinearMap.inr K L L).comp ad_v.symm.toLinearMap) α +
          casimirWedgeSharp K L ((LinearMap.inl K L L).comp ad_u.symm.toLinearMap)
            (LinearMap.inr K L L) α) := by rfl

/-- Skew-symmetry of `doubleBivectorSharp`. -/
theorem doubleBivectorSharp_skew (ad_u ad_v : L ≃ₗ[K] L) (α β : Module.Dual K (L × L)) :
    α (doubleBivectorSharp K L ad_u ad_v β) + β (doubleBivectorSharp K L ad_u ad_v α) = 0 := by
  simp only [doubleBivectorSharp_apply, map_smul, map_add]
  linear_combination (2 : K)⁻¹ *
    (casimirWedgeSharp_skew (K := K) (L := L) (LinearMap.inl K L L)
        ((LinearMap.inr K L L).comp ad_v.symm.toLinearMap) α β +
      casimirWedgeSharp_skew (K := K) (L := L)
        ((LinearMap.inl K L L).comp ad_u.symm.toLinearMap) (LinearMap.inr K L L) α β)

/-- **Reparametrized double bivector** `(1 / 2) (e_i^{1L} ∧ (e_i^{2L} + e_i^{2R}) +
e_i^{2L} ∧ e_i^{2R})` in left-trivialized coordinates `(a, b) = (u, v u)` on `D(G)` (independent
of `a`, hence descending directly to `G_ad × G`). -/
noncomputable def reparamDoubleBivectorSharp (ad_b : L ≃ₗ[K] L) :
    Module.Dual K (L × L) →ₗ[K] (L × L) :=
  (2 : K)⁻¹ •
    (casimirWedgeSharp K L (LinearMap.inl K L L)
        (LinearMap.inr K L L + (LinearMap.inr K L L).comp ad_b.symm.toLinearMap) +
      casimirWedgeSharp K L (LinearMap.inr K L L)
        ((LinearMap.inr K L L).comp ad_b.symm.toLinearMap))

/-- Defining formula for `reparamDoubleBivectorSharp`. -/
theorem reparamDoubleBivectorSharp_def (ad_b : L ≃ₗ[K] L) :
    reparamDoubleBivectorSharp K L ad_b =
      (2 : K)⁻¹ •
        (casimirWedgeSharp K L (LinearMap.inl K L L)
            (LinearMap.inr K L L + (LinearMap.inr K L L).comp ad_b.symm.toLinearMap) +
          casimirWedgeSharp K L (LinearMap.inr K L L)
            ((LinearMap.inr K L L).comp ad_b.symm.toLinearMap)) := by rfl

@[simp, grind =]
theorem reparamDoubleBivectorSharp_apply (ad_b : L ≃ₗ[K] L) (α : Module.Dual K (L × L)) :
    reparamDoubleBivectorSharp K L ad_b α =
      (2 : K)⁻¹ •
        (casimirWedgeSharp K L (LinearMap.inl K L L)
            (LinearMap.inr K L L + (LinearMap.inr K L L).comp ad_b.symm.toLinearMap) α +
          casimirWedgeSharp K L (LinearMap.inr K L L)
            ((LinearMap.inr K L L).comp ad_b.symm.toLinearMap) α) := by rfl

/-- Skew-symmetry of `reparamDoubleBivectorSharp`. -/
theorem reparamDoubleBivectorSharp_skew (ad_b : L ≃ₗ[K] L) (α β : Module.Dual K (L × L)) :
    α (reparamDoubleBivectorSharp K L ad_b β) +
      β (reparamDoubleBivectorSharp K L ad_b α) = 0 := by
  simp only [reparamDoubleBivectorSharp_apply, map_smul, map_add]
  linear_combination (2 : K)⁻¹ *
    (casimirWedgeSharp_skew (K := K) (L := L) (LinearMap.inl K L L)
        (LinearMap.inr K L L + (LinearMap.inr K L L).comp ad_b.symm.toLinearMap) α β +
      casimirWedgeSharp_skew (K := K) (L := L) (LinearMap.inr K L L)
        ((LinearMap.inr K L L).comp ad_b.symm.toLinearMap) α β)

variable {K L}

/-- **Exact pushforward from `D(G)` to reparametrized coordinates `(a, b) = (u, v u)`**: when
`ad_u` is a Killing isometry, pushing `doubleBivectorSharp K L ad_u ad_v` forward along
`reparamDifferential ad_u` yields `reparamDoubleBivectorSharp K L (ad_u.trans ad_v)` (where
`ad_u.trans ad_v = Ad_v ∘ Ad_u = Ad_{v u}`). -/
theorem pushforward_doubleBivectorSharp_eq_reparam {ad_u : L ≃ₗ[K] L}
    (hu : IsKillingIsometry ad_u) (ad_v : L ≃ₗ[K] L) :
    reparamDifferential ad_u ∘ₗ doubleBivectorSharp K L ad_u ad_v ∘ₗ
        (reparamDifferential ad_u).dualMap =
      reparamDoubleBivectorSharp K L (ad_u.trans ad_v) := by
  let ι₁ := LinearMap.inl K L L
  let ι₂ := LinearMap.inr K L L
  let T := reparamDifferential ad_u
  rw [doubleBivectorSharp_def, reparamDoubleBivectorSharp_def, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.add_comp, LinearMap.comp_add]
  congr 1
  rw [map_casimirWedgeSharp, map_casimirWedgeSharp,
    show T.comp ι₁ = ι₁ + ι₂ by ext x <;> simp [T, ι₁, ι₂],
    show T.comp (ι₂.comp ad_v.symm.toLinearMap) =
      ι₂.comp (ad_u.trans ad_v).symm.toLinearMap by ext y <;> simp [T, ι₂],
    show T.comp (ι₁.comp ad_u.symm.toLinearMap) =
      (ι₁ + ι₂).comp ad_u.symm.toLinearMap by ext x <;> simp [T, ι₁, ι₂],
    show T.comp ι₂ = ι₂.comp ad_u.symm.toLinearMap by ext y <;> simp [T, ι₂],
    casimirWedgeSharp_comp_isKillingIsometry _ _ hu.symm, casimirWedgeSharp_add_left,
    casimirWedgeSharp_add_left, casimirWedgeSharp_self, add_zero, casimirWedgeSharp_add_right]
  abel

variable (K L)

/-- Canonical first-factor inclusion `x ↦ (x, 0, 0)` into `L × L × L`. -/
abbrev tripleInl₁ : L →ₗ[K] L × L × L := LinearMap.inl K L (L × L)

/-- Canonical second-factor inclusion `y ↦ (0, y, 0)` into `L × L × L`. -/
abbrev tripleInl₂ : L →ₗ[K] L × L × L := (LinearMap.inr K L (L × L)).comp (LinearMap.inl K L L)

/-- Canonical third-factor inclusion `z ↦ (0, 0, z)` into `L × L × L`. -/
abbrev tripleInl₃ : L →ₗ[K] L × L × L := (LinearMap.inr K L (L × L)).comp (LinearMap.inr K L L)

/-- **Ambient extended bivector on `G × G × G`** extending the logarithmic double bivector at
`(a, g, h)` in left-trivialization (`e^L = id`, `e^R(x) = ad_x⁻¹`; note that when invariant fields
are indexed by left vs. right group-multiplication generators `(e_{\mathrm{act}}^L,
e_{\mathrm{act}}^R) = (e^R, e^L)`, this is literally `(1 / 2) (e_i^{1L} ∧ (e_i^{2L} + e_i^{2R}) +
e_i^{1R} ∧ (e_i^{3L} + e_i^{3R}) + e_i^{2L} ∧ e_i^{2R} + e_i^{3R} ∧ e_i^{3L})`). -/
noncomputable def extendedDoubleBivectorSharp (ad_a ad_g ad_h : L ≃ₗ[K] L) :
    Module.Dual K (L × L × L) →ₗ[K] (L × L × L) :=
  (2 : K)⁻¹ •
    (casimirWedgeSharp K L ((tripleInl₁ K L).comp ad_a.symm.toLinearMap)
        (tripleInl₂ K L + (tripleInl₂ K L).comp ad_g.symm.toLinearMap) +
      casimirWedgeSharp K L (tripleInl₁ K L)
        (tripleInl₃ K L + (tripleInl₃ K L).comp ad_h.symm.toLinearMap) +
      casimirWedgeSharp K L ((tripleInl₂ K L).comp ad_g.symm.toLinearMap) (tripleInl₂ K L) +
      casimirWedgeSharp K L (tripleInl₃ K L) ((tripleInl₃ K L).comp ad_h.symm.toLinearMap))

/-- Defining formula for `extendedDoubleBivectorSharp`. -/
theorem extendedDoubleBivectorSharp_def (ad_a ad_g ad_h : L ≃ₗ[K] L) :
    extendedDoubleBivectorSharp K L ad_a ad_g ad_h =
      (2 : K)⁻¹ •
        (casimirWedgeSharp K L ((tripleInl₁ K L).comp ad_a.symm.toLinearMap)
            (tripleInl₂ K L + (tripleInl₂ K L).comp ad_g.symm.toLinearMap) +
          casimirWedgeSharp K L (tripleInl₁ K L)
            (tripleInl₃ K L + (tripleInl₃ K L).comp ad_h.symm.toLinearMap) +
          casimirWedgeSharp K L ((tripleInl₂ K L).comp ad_g.symm.toLinearMap) (tripleInl₂ K L) +
          casimirWedgeSharp K L (tripleInl₃ K L)
            ((tripleInl₃ K L).comp ad_h.symm.toLinearMap)) := by rfl

@[simp, grind =]
theorem extendedDoubleBivectorSharp_apply (ad_a ad_g ad_h : L ≃ₗ[K] L)
    (α : Module.Dual K (L × L × L)) :
    extendedDoubleBivectorSharp K L ad_a ad_g ad_h α =
      (2 : K)⁻¹ •
        (casimirWedgeSharp K L ((tripleInl₁ K L).comp ad_a.symm.toLinearMap)
            (tripleInl₂ K L + (tripleInl₂ K L).comp ad_g.symm.toLinearMap) α +
          casimirWedgeSharp K L (tripleInl₁ K L)
            (tripleInl₃ K L + (tripleInl₃ K L).comp ad_h.symm.toLinearMap) α +
          casimirWedgeSharp K L ((tripleInl₂ K L).comp ad_g.symm.toLinearMap) (tripleInl₂ K L) α +
          casimirWedgeSharp K L (tripleInl₃ K L)
            ((tripleInl₃ K L).comp ad_h.symm.toLinearMap) α) := by rfl

/-- Skew-symmetry of `extendedDoubleBivectorSharp`. -/
theorem extendedDoubleBivectorSharp_skew (ad_a ad_g ad_h : L ≃ₗ[K] L)
    (α β : Module.Dual K (L × L × L)) :
    α (extendedDoubleBivectorSharp K L ad_a ad_g ad_h β) +
      β (extendedDoubleBivectorSharp K L ad_a ad_g ad_h α) = 0 := by
  rw [extendedDoubleBivectorSharp_def]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add]
  linear_combination (2 : K)⁻¹ *
    (casimirWedgeSharp_skew (K := K) (L := L) ((tripleInl₁ K L).comp ad_a.symm.toLinearMap)
        (tripleInl₂ K L + (tripleInl₂ K L).comp ad_g.symm.toLinearMap) α β +
      casimirWedgeSharp_skew (K := K) (L := L) (tripleInl₁ K L)
        (tripleInl₃ K L + (tripleInl₃ K L).comp ad_h.symm.toLinearMap) α β +
      casimirWedgeSharp_skew (K := K) (L := L)
        ((tripleInl₂ K L).comp ad_g.symm.toLinearMap) (tripleInl₂ K L) α β +
      casimirWedgeSharp_skew (K := K) (L := L) (tripleInl₃ K L)
        ((tripleInl₃ K L).comp ad_h.symm.toLinearMap) α β)

variable {K L}

/-- **Exact pushforward from reparametrized `D(G)` into `G × G × G`**: for Killing isometries
`ad_a` and `ad_b`, pushing `reparamDoubleBivectorSharp K L ad_b` forward along
`extendedDifferential ad_a ad_b` yields `extendedDoubleBivectorSharp K L ad_a ad_g ad_b`, where
`ad_g = ad_a.symm.trans (ad_b.trans ad_a)` is `Ad_{a b a⁻¹} = Ad_a ∘ Ad_b ∘ Ad_{a⁻¹}`. -/
theorem pushforward_reparamDoubleBivectorSharp_eq_extended {ad_a ad_b : L ≃ₗ[K] L}
    (ha : IsKillingIsometry ad_a) (hb : IsKillingIsometry ad_b) :
    extendedDifferential ad_a ad_b ∘ₗ reparamDoubleBivectorSharp K L ad_b ∘ₗ
        (extendedDifferential ad_a ad_b).dualMap =
      extendedDoubleBivectorSharp K L ad_a (ad_a.symm.trans (ad_b.trans ad_a)) ad_b := by
  let j₁ := tripleInl₁ K L
  let j₂ := tripleInl₂ K L
  let j₃ := tripleInl₃ K L
  let ad_g := ad_a.symm.trans (ad_b.trans ad_a)
  let T := extendedDifferential ad_a ad_b
  let P := j₂.comp ad_a.toLinearMap
  let Q := (j₂.comp ad_g.symm.toLinearMap).comp ad_a.toLinearMap
  have hQ_eq : Q = P.comp ad_b.symm.toLinearMap := by ext x <;> simp [Q, P, j₂, ad_g]
  rw [reparamDoubleBivectorSharp_def, extendedDoubleBivectorSharp_def, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.add_comp, LinearMap.comp_add]
  congr 1
  have hT₂ : T.comp (LinearMap.inr K L L) = P + j₃ := by ext y <;> simp [T, j₂, j₃, P]
  have hT₂b : T.comp ((LinearMap.inr K L L).comp ad_b.symm.toLinearMap) =
      Q + j₃.comp ad_b.symm.toLinearMap := by ext y <;> simp [T, j₂, j₃, Q, ad_g]
  rw [map_casimirWedgeSharp, map_casimirWedgeSharp,
    show T.comp (LinearMap.inl K L L) = j₁ + (Q - P) by ext x <;> simp [T, j₁, j₂, Q, P, ad_g],
    show T.comp (LinearMap.inr K L L + (LinearMap.inr K L L).comp ad_b.symm.toLinearMap) =
      (P + Q) + (j₃ + j₃.comp ad_b.symm.toLinearMap) by rw [LinearMap.comp_add, hT₂, hT₂b]; abel,
    hT₂, hT₂b]
  have hPQ : P + Q = (j₂ + j₂.comp ad_g.symm.toLinearMap).comp ad_a.toLinearMap := by
    ext x <;> simp [P, Q]
  have h1a : casimirWedgeSharp K L j₁ (P + Q) =
      casimirWedgeSharp K L (j₁.comp ad_a.symm.toLinearMap)
        (j₂ + j₂.comp ad_g.symm.toLinearMap) := by
    rw [hPQ, casimirWedgeSharp_comp_right_isKillingIsometry _ _ ha]
  have h1c : casimirWedgeSharp K L (Q - P) (P + Q) =
      casimirWedgeSharp K L (j₂.comp ad_g.symm.toLinearMap) j₂ -
        casimirWedgeSharp K L j₂ (j₂.comp ad_g.symm.toLinearMap) := by
    rw [show Q - P = (j₂.comp ad_g.symm.toLinearMap - j₂).comp ad_a.toLinearMap by
        ext x <;> simp [P, Q],
      hPQ, casimirWedgeSharp_comp_isKillingIsometry _ _ ha, casimirWedgeSharp_sub_left,
      casimirWedgeSharp_add_right, casimirWedgeSharp_add_right, casimirWedgeSharp_self,
      casimirWedgeSharp_self, add_zero, zero_add]
  have hQb : casimirWedgeSharp K L Q (j₃.comp ad_b.symm.toLinearMap) =
      casimirWedgeSharp K L P j₃ := by
    rw [hQ_eq]; exact casimirWedgeSharp_comp_isKillingIsometry P j₃ hb.symm
  rw [casimirWedgeSharp_add_left j₁ (Q - P), casimirWedgeSharp_add_right j₁, h1a,
    casimirWedgeSharp_add_right (Q - P), h1c, casimirWedgeSharp_sub_left Q P,
    casimirWedgeSharp_add_right Q, casimirWedgeSharp_add_right P, hQb,
    casimirWedgeSharp_add_left P j₃, casimirWedgeSharp_add_right P,
    casimirWedgeSharp_add_right j₃,
    casimirWedgeSharp_comp_isKillingIsometry j₂ (j₂.comp ad_g.symm.toLinearMap) ha,
    casimirWedgeSharp_swap Q j₃]
  dsimp only [j₁, j₂, j₃, ad_g]; abel

/-- **Direct pushforward of `doubleBivectorSharp` along `(u, v) ↦ (u, u v, v u)`**: for Killing
isometries `ad_u` and `ad_v`, pushing `doubleBivectorSharp K L ad_u ad_v` forward along
`tripleDifferential ad_u ad_v` produces
`extendedDoubleBivectorSharp K L ad_u (ad_v.trans ad_u) (ad_u.trans ad_v)`. -/
theorem pushforward_doubleBivectorSharp_eq_extended {ad_u ad_v : L ≃ₗ[K] L}
    (hu : IsKillingIsometry ad_u) (hv : IsKillingIsometry ad_v) :
    tripleDifferential ad_u ad_v ∘ₗ doubleBivectorSharp K L ad_u ad_v ∘ₗ
        (tripleDifferential ad_u ad_v).dualMap =
      extendedDoubleBivectorSharp K L ad_u (ad_v.trans ad_u) (ad_u.trans ad_v) := by
  calc tripleDifferential ad_u ad_v ∘ₗ doubleBivectorSharp K L ad_u ad_v ∘ₗ
          (tripleDifferential ad_u ad_v).dualMap
      = extendedDifferential ad_u (ad_u.trans ad_v) ∘ₗ
          (reparamDifferential ad_u ∘ₗ doubleBivectorSharp K L ad_u ad_v ∘ₗ
            (reparamDifferential ad_u).dualMap) ∘ₗ
          (extendedDifferential ad_u (ad_u.trans ad_v)).dualMap := by
        rw [← extendedDifferential_comp_reparamDifferential ad_u ad_v]; ext α <;> rfl
    _ = extendedDifferential ad_u (ad_u.trans ad_v) ∘ₗ
          reparamDoubleBivectorSharp K L (ad_u.trans ad_v) ∘ₗ
          (extendedDifferential ad_u (ad_u.trans ad_v)).dualMap := by
        rw [pushforward_doubleBivectorSharp_eq_reparam hu ad_v]
    _ = extendedDoubleBivectorSharp K L ad_u (ad_v.trans ad_u) (ad_u.trans ad_v) := by
        rw [pushforward_reparamDoubleBivectorSharp_eq_extended hu (hu.trans hv),
          show ad_u.symm.trans ((ad_u.trans ad_v).trans ad_u) = ad_v.trans ad_u by ext; simp]

end CasimirWedge

/-! ### The quasi-Hamiltonian two-form on the internal fusion double -/

section DoubleTwoForm

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- **Quasi-Hamiltonian two-form on the double `D(G) = G × G`** (`ω = -(1 / 2) (θ_i^{1L} ∧
θ_i^{2R} + θ_i^{1R} ∧ θ_i^{2L})`) in left-trivialization at `(a, b)` with adjoint operators
`(ad_a, ad_b)`. -/
noncomputable def doubleTwoForm (ad_a ad_b : L ≃ₗ[K] L) : LinearMap.BilinForm K (L × L) where
  toFun v :=
    { toFun := fun w ↦ -(2 : K)⁻¹ *
        (killingForm K L v.1 (ad_b w.2) - killingForm K L w.1 (ad_b v.2) +
          killingForm K L (ad_a v.1) w.2 - killingForm K L (ad_a w.1) v.2)
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      map_add]; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
      Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring

/-- Defining formula for `doubleTwoForm`. -/
theorem doubleTwoForm_def (ad_a ad_b : L ≃ₗ[K] L) (v w : L × L) :
    doubleTwoForm K L ad_a ad_b v w = -(2 : K)⁻¹ *
      (killingForm K L v.1 (ad_b w.2) - killingForm K L w.1 (ad_b v.2) +
        killingForm K L (ad_a v.1) w.2 - killingForm K L (ad_a w.1) v.2) := by rfl

variable {K L}

@[simp, grind =]
theorem doubleTwoForm_apply (ad_a ad_b : L ≃ₗ[K] L) (v w : L × L) :
    doubleTwoForm K L ad_a ad_b v w = -(2 : K)⁻¹ *
      (killingForm K L v.1 (ad_b w.2) - killingForm K L w.1 (ad_b v.2) +
        killingForm K L (ad_a v.1) w.2 - killingForm K L (ad_a w.1) v.2) := by rfl

/-- Diagonal vanishing of `doubleTwoForm`. -/
theorem doubleTwoForm_apply_self (ad_a ad_b : L ≃ₗ[K] L) (v : L × L) :
    doubleTwoForm K L ad_a ad_b v v = 0 := by simp only [doubleTwoForm_apply]; ring

/-- **Skew-symmetry of `doubleTwoForm`**: `ω(v, w) + ω(w, v) = 0`. -/
theorem doubleTwoForm_skew (ad_a ad_b : L ≃ₗ[K] L) (v w : L × L) :
    doubleTwoForm K L ad_a ad_b v w + doubleTwoForm K L ad_a ad_b w v = 0 := by
  simp only [doubleTwoForm_apply]; ring

/-- Expansion of `doubleTwoForm` along any finite basis `b` of `L` and its Killing dual basis,
matching `-(1 / 2) ∑ i, ((θ_i^{1L} ∧ θ_i^{2R}) + (θ_i^{1R} ∧ θ_i^{2L}))`. -/
theorem doubleTwoForm_eq_sum_basis [LieAlgebra.IsKilling K L]
    (ad_a ad_b : L ≃ₗ[K] L) {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L)
    (v w : L × L) :
    doubleTwoForm K L ad_a ad_b v w =
      -(2 : K)⁻¹ * ∑ i,
        ((killingForm K L (TauCeti.killingDualBasis b i) v.1 *
            killingForm K L (b i) (ad_b w.2) -
          killingForm K L (TauCeti.killingDualBasis b i) w.1 *
            killingForm K L (b i) (ad_b v.2)) +
        (killingForm K L (TauCeti.killingDualBasis b i) (ad_a v.1) *
            killingForm K L (b i) w.2 -
          killingForm K L (TauCeti.killingDualBasis b i) (ad_a w.1) *
            killingForm K L (b i) v.2)) := by
  have hpair (x y : L) :
      ∑ i, killingForm K L (TauCeti.killingDualBasis b i) x * killingForm K L (b i) y =
        killingForm K L x y := by
    rw [← LinearMap.BilinForm.sum_apply_dualBasis_smul
      (IsKilling.killingForm_nondegenerate K L) b x, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.BilinForm.sum_apply_dualBasis_smul (IsKilling.killingForm_nondegenerate K L) b x]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hpair, doubleTwoForm_apply]
  ring

/-- At the identity `(refl, refl)` over a field of characteristic `≠ 2`, `doubleBivectorSharp` and
`doubleTwoForm` are inverse bundle maps (`π^# ∘ ω^♭ = id`). -/
theorem doubleBivectorSharp_comp_doubleTwoForm_refl [FiniteDimensional K L]
    [LieAlgebra.IsKilling K L] [NeZero (2 : K)] :
    doubleBivectorSharp K L (LinearEquiv.refl K L) (LinearEquiv.refl K L) ∘ₗ
      doubleTwoForm K L (LinearEquiv.refl K L) (LinearEquiv.refl K L) = LinearMap.id := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hrefl : (LinearEquiv.refl K L).symm.toLinearMap = LinearMap.id := rfl
  have hduality (γ : Module.Dual K L) (z : L) (hz : ∀ y, γ y = killingForm K L z y) :
      (TauCeti.killingDuality K L).symm γ = z := by
    rw [← sub_eq_zero]
    refine (IsKilling.killingForm_nondegenerate K L).1 _ fun y ↦ ?_
    rw [map_sub, LinearMap.sub_apply, TauCeti.killingForm_killingDuality_symm_apply, hz y, sub_self]
  refine LinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext ?_ ?_
  · rw [LinearMap.comp_apply, doubleBivectorSharp_apply, hrefl, LinearMap.comp_id,
      LinearMap.comp_id, LinearMap.id_apply]
    simp only [casimirWedgeSharp_apply_eq_killingDuality, LinearMap.inl_apply,
      LinearMap.inr_apply, Prod.smul_fst, Prod.fst_add, Prod.fst_sub, zero_sub]
    rw [hduality _ (-x₁) fun y ↦ by simp [doubleTwoForm_apply]; field_simp [h2]; ring,
      neg_neg, ← two_smul K x₁, smul_smul, inv_mul_cancel₀ h2, one_smul]
  · rw [LinearMap.comp_apply, doubleBivectorSharp_apply, hrefl, LinearMap.comp_id,
      LinearMap.comp_id, LinearMap.id_apply]
    simp only [casimirWedgeSharp_apply_eq_killingDuality, LinearMap.inl_apply,
      LinearMap.inr_apply, Prod.smul_snd, Prod.snd_add, Prod.snd_sub, sub_zero]
    rw [hduality _ x₂ fun y ↦ by
        simp [doubleTwoForm_apply, LieModule.traceForm_comm K L L y x₂]; field_simp [h2]; ring,
      ← two_smul K x₂, smul_smul, inv_mul_cancel₀ h2, one_smul]

end DoubleTwoForm

/-! ### Nontriviality and Borel-vanishing witnesses on `sl (Fin 2) ℚ` -/

section Sl2Witnesses

/-- `sl (Fin 2) ℚ` has nondegenerate Killing form (`LieAlgebra.IsKilling`). -/
theorem isKilling_slFinTwo_rat : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin 2) ℚ) :=
  inferInstance

/-- On the standard triple `(h, e, f)` of `sl (Fin 2) ℚ`, `cartanThreeForm` evaluates to `2 / 3`. -/
theorem cartanThreeForm_slFinTwo_rat_apply :
    cartanThreeForm ℚ (SpecialLinear.sl (Fin 2) ℚ)
      ![TauCeti.slFinTwoBasis ℚ 2, TauCeti.slFinTwoBasis ℚ 0, TauCeti.slFinTwoBasis ℚ 1] =
      2 / 3 := by
  rw [cartanThreeForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, TauCeti.lie_slFinTwoBasis_zero_one, TauCeti.killingForm_slFinTwoBasis]
  norm_num

/-- **Nontriviality witness**: `cartanThreeForm` on `sl (Fin 2) ℚ` is nonzero. -/
theorem cartanThreeForm_slFinTwo_rat_ne_zero :
    cartanThreeForm ℚ (SpecialLinear.sl (Fin 2) ℚ) ≠ 0 := by
  intro hzero
  have h := AlternatingMap.congr_fun hzero
    ![TauCeti.slFinTwoBasis ℚ 2, TauCeti.slFinTwoBasis ℚ 0, TauCeti.slFinTwoBasis ℚ 1]
  rw [cartanThreeForm_slFinTwo_rat_apply, zero_apply] at h
  norm_num at h

/-- The standard upper-triangular Borel subalgebra of `sl (Fin 2) K` over a field of characteristic
zero, constructed via `TauCeti.borelSubalgebra` from `TauCeti.slTwoDiagonalCartan K` and
`TauCeti.slTwoPositiveBase K`. -/
noncomputable def slFinTwoBorelSubalgebra (K : Type*) [Field K] [CharZero K] :
    LieSubalgebra K (SpecialLinear.sl (Fin 2) K) :=
  TauCeti.borelSubalgebra (TauCeti.slTwoDiagonalCartan K) (TauCeti.slTwoPositiveBase K)

/-- Defining formula for `slFinTwoBorelSubalgebra`. -/
theorem slFinTwoBorelSubalgebra_def (K : Type*) [Field K] [CharZero K] :
    slFinTwoBorelSubalgebra K =
      TauCeti.borelSubalgebra (TauCeti.slTwoDiagonalCartan K) (TauCeti.slTwoPositiveBase K) := by
  rfl

@[simp, grind =]
theorem mem_slFinTwoBorelSubalgebra_iff {K : Type*} [Field K] [CharZero K]
    (x : SpecialLinear.sl (Fin 2) K) :
    x ∈ slFinTwoBorelSubalgebra K ↔
      x ∈ TauCeti.slTwoDiagonalCartan K ⊔
        TauCeti.positiveNilradical (TauCeti.slTwoDiagonalCartan K) (TauCeti.slTwoPositiveBase K) :=
  TauCeti.mem_borelSubalgebra _ _ x

/-- The standard Borel subalgebra `slFinTwoBorelSubalgebra K` is the `K`-span of `h` and `e`. -/
theorem slFinTwoBorelSubalgebra_toSubmodule_eq_span (K : Type*) [Field K] [CharZero K] :
    (slFinTwoBorelSubalgebra K).toSubmodule =
      Submodule.span K {TauCeti.slFinTwoBasis K 2, TauCeti.slFinTwoBasis K 0} := by
  refine le_antisymm ?_ ?_
  · rw [slFinTwoBorelSubalgebra_def, TauCeti.borelSubalgebra_toSubmodule, sup_le_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := TauCeti.mem_slTwoDiagonalCartan_iff.mp hx
      rw [← TauCeti.slFinTwoBasis_two]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert _ _))
    · rw [LieSubalgebra.mem_toSubmodule, TauCeti.mem_positiveNilradical,
        TauCeti.rootSpaceSpan_eq_iSup, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.iSup_toSubmodule] at hx
      refine Submodule.iSup_induction (motive := fun y ↦
          y ∈ Submodule.span K {TauCeti.slFinTwoBasis K 2, TauCeti.slFinTwoBasis K 0}) _ hx
        (fun α y hy ↦ ?_) (zero_mem _) (fun _ _ ↦ add_mem)
      have hα : α.1 = TauCeti.slTwoRootIndex K := by
        simpa [TauCeti.posRootsFinset_slTwoPositiveBase] using
          (TauCeti.mem_posRootsFinset _ _ α.1).mpr α.2
      rw [hα, TauCeti.coe_slTwoRootIndex] at hy
      have he_mem : TauCeti.slFinTwoBasis K 0 ∈
          rootSpace (TauCeti.slTwoDiagonalCartan K) (TauCeti.slTwoRoot K) := by
        rw [TauCeti.slFinTwoBasis_zero]; exact TauCeti.single_zero_one_mem_rootSpace_slTwoRoot 1
      have hone : finrank K (rootSpace (TauCeti.slTwoDiagonalCartan K) (TauCeti.slTwoRoot K)) = 1 :=
        IsKilling.finrank_rootSpace_eq_one (TauCeti.slTwoRoot K) TauCeti.slTwoRoot_isNonZero
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨TauCeti.slFinTwoBasis K 0, he_mem⟩
        (by simpa using (TauCeti.slFinTwoBasis K).ne_zero 0)).mp hone ⟨y, hy⟩
      rw [show y = c • TauCeti.slFinTwoBasis K 0 by simpa using congrArg Subtype.val hc.symm]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨TauCeti.le_borelSubalgebra _ _ (by
      rw [TauCeti.slFinTwoBasis_two]; exact TauCeti.singleSubSingle_mem_slTwoDiagonalCartan 1),
      TauCeti.positiveNilradical_le_borelSubalgebra _ _
        (TauCeti.mem_positiveNilradical_of_mem_rootSpace _ _
          (TauCeti.support_subset_posRoots _ _ TauCeti.slTwoRootIndex_mem_support) ?_)⟩
    rw [TauCeti.slFinTwoBasis_zero, TauCeti.coe_slTwoRootIndex]
    exact TauCeti.single_zero_one_mem_rootSpace_slTwoRoot 1

/-- The Borel subalgebra `slFinTwoBorelSubalgebra ℚ` is non-abelian (`⁅h, e⁆ = 2 e ≠ 0`). -/
theorem not_isLieAbelian_slFinTwoBorelSubalgebra_rat :
    ¬ IsLieAbelian (slFinTwoBorelSubalgebra ℚ) := by
  intro hab
  have hh : TauCeti.slFinTwoBasis ℚ 2 ∈ (slFinTwoBorelSubalgebra ℚ).toSubmodule := by
    rw [slFinTwoBorelSubalgebra_toSubmodule_eq_span]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have he : TauCeti.slFinTwoBasis ℚ 0 ∈ (slFinTwoBorelSubalgebra ℚ).toSubmodule := by
    rw [slFinTwoBorelSubalgebra_toSubmodule_eq_span]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hval : ⁅TauCeti.slFinTwoBasis ℚ 2, TauCeti.slFinTwoBasis ℚ 0⁆ = 0 :=
    LieSubalgebra.lie_eq_zero_of_mem hh he
  rw [TauCeti.lie_slFinTwoBasis_two_zero] at hval
  exact (TauCeti.slFinTwoBasis ℚ).ne_zero 0 ((smul_eq_zero.mp hval).resolve_left (by norm_num))

/-- **Borel vanishing witness on `sl (Fin 2) ℚ`**: `cartanThreeForm` vanishes identically on the
upper-triangular Borel subalgebra spanned by `h` and `e`. -/
theorem cartanThreeForm_slFinTwoBorelSubalgebra_rat_eq_zero :
    (cartanThreeForm ℚ (SpecialLinear.sl (Fin 2) ℚ)).compLinearMap
      (slFinTwoBorelSubalgebra ℚ).toSubmodule.subtype = 0 :=
  cartanThreeForm_borelSubalgebra_eq_zero (TauCeti.slTwoDiagonalCartan ℚ)
    (TauCeti.slTwoPositiveBase ℚ)

/-- Non-identity positive witness and negative witness for `IsKillingIsometry` on
`sl (Fin 2) ℚ`. -/
theorem exists_isKillingIsometry_and_not_isKillingIsometry_slFinTwo_rat :
    (∃ g : SpecialLinear.sl (Fin 2) ℚ ≃ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ,
      g ≠ LinearEquiv.refl ℚ _ ∧ IsKillingIsometry g) ∧
    (∃ g : SpecialLinear.sl (Fin 2) ℚ ≃ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ,
      ¬ IsKillingIsometry g) := by
  let gNeg := DistribMulAction.toLinearEquiv ℚ (SpecialLinear.sl (Fin 2) ℚ) (-1 : ℚˣ)
  let gTwo := DistribMulAction.toLinearEquiv ℚ (SpecialLinear.sl (Fin 2) ℚ)
    (Units.mk0 (2 : ℚ) (by norm_num))
  refine ⟨⟨gNeg, ?_, fun x y ↦ by simp [gNeg, Units.smul_def]⟩, ⟨gTwo, ?_⟩⟩
  · intro h
    have happ := LinearEquiv.congr_fun h (TauCeti.slFinTwoBasis ℚ 0)
    simp only [gNeg, DistribMulAction.toLinearEquiv_apply, Units.smul_def, Units.val_neg,
      Units.val_one, neg_smul, one_smul, LinearEquiv.refl_apply] at happ
    have h2 : (2 : ℚ) • TauCeti.slFinTwoBasis ℚ 0 = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr happ
    exact (TauCeti.slFinTwoBasis ℚ).ne_zero 0 ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  · intro hg
    have h := hg (TauCeti.slFinTwoBasis ℚ 2) (TauCeti.slFinTwoBasis ℚ 2)
    simp only [gTwo, DistribMulAction.toLinearEquiv_apply, Units.smul_def, Units.val_mk0,
      map_smul, LinearMap.smul_apply, smul_eq_mul, TauCeti.killingForm_slFinTwoBasis] at h
    norm_num at h

end Sl2Witnesses

end QuasiPoisson.CartanTensor
