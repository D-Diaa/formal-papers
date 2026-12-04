module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.GroupTheory.FixedSubgroup

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Symmetric Spaces, Involution Quotient Lattices, and Unramified Tori

Reusable algebraic infrastructure for involutions on groups, modules, free abelian lattices, and
coordinate rings `R[Λ]` (`AddMonoidAlgebra R Λ`) of split tori:

1. **Symmetric spaces and twisted involutions (`MulAut`, `LinearEquiv`)**: `MulAut.symSpace`,
   `MulAut.twistedConj`, `MulAut.symPoint`, `MulAut.twistedInvolution`, fixed-subgroup conjugation,
   fiber independence of `S ⊓ H.map (MulAut.conj u)`, stability of symmetric pairs under
   conjugation and restriction, and `ker (id + τ) ⊓ (U ⊔ τ U) = (id - τ) U` when `IsUnit (2 : k)`.
2. **Involution quotient lattices (`AddEquiv`)**: `2`-torsion of `AddEquiv.involutionCoinv τ` and
   `AddEquiv.antiInvolutionCoinv τ`, the torsion-free quotient `AddEquiv.antiInvolutionLattice τ`,
   freeness/finiteness, anti-equivariance, vanishing on fixed points, and functoriality.
3. **Coordinate rings `R[Λ]` (`AddMonoidAlgebra`)**: Noetherianity and integrality for finitely
   generated free `ℤ`-modules `Λ`, `AddMonoidAlgebra.universalAddChar`,
   `AddMonoidAlgebra.evalAddCharHom`, `AddMonoidAlgebra.addCharEquivAlgHom`, separator
   nonvanishing, subtorus twisting `AddMonoidAlgebra.twistAlgEquiv`, the subtorus-stable ideal
   weight-component theorem, and injectivity of torus isogenies on coordinate rings and fraction
   fields.
4. **Nontrivial witnesses**: concrete witnesses on `ℤ × ℤ` with the coordinate-swap involution.

## Main declarations

* `MulAut.symSpace`, `MulAut.twistedConj`, `MulAut.symPoint`, `MulAut.twistedInvolution`,
  `MulAut.twistedInvolution_involutive`, `MulAut.twistedInvolution_symPoint`,
  `MulAut.twistedInvolution_symPoint_mul`, `MulAut.fixedSubgroup_twistedInvolution_symPoint`,
  `MulAut.conj_subgroup_eq_of_symPoint_eq`, `MulAut.inf_conj_subgroup_eq_of_symPoint_eq`,
  `MulAut.conj_le_fixedSubgroup_twistedInvolution_symPoint`,
  `MulAut.inf_conj_le_inf_fixedSubgroup_twistedInvolution_symPoint`,
  `LinearEquiv.ker_id_add_inf_sup_map`.
* `AddEquiv.involutionCoinv`, `AddEquiv.antiInvolutionCoinv`,
  `AddEquiv.two_smul_eq_zero_of_mem_torsion_involutionCoinv`,
  `AddEquiv.two_smul_eq_zero_of_mem_torsion_antiInvolutionCoinv`,
  `AddEquiv.antiInvolutionLattice`, `AddEquiv.antiInvolutionLatticeMk`,
  `AddEquiv.antiInvolutionLattice_isTorsionFree`, `AddEquiv.antiInvolutionLattice_free`,
  `AddEquiv.antiInvolutionLattice_finite`, `AddEquiv.antiInvolutionLatticeMk_involution`,
  `AddEquiv.antiInvolutionLatticeMk_of_fixed`, `AddEquiv.antiInvolutionLatticeCongr`.
* `AddMonoidAlgebra.uniqueSums_of_moduleFree_int`, `AddMonoidAlgebra.isDomain_of_moduleFree_int`,
  `AddMonoidAlgebra.isNoetherianRing_of_moduleFree_finite_int`,
  `AddMonoidAlgebra.universalAddChar`, `AddMonoidAlgebra.evalAddCharHom`,
  `AddMonoidAlgebra.addCharEquivAlgHom`, `AddMonoidAlgebra.single_zero_sub_single_ne_zero`,
  `AddMonoidAlgebra.single_sub_single_zero_ne_zero`,
  `AddMonoidAlgebra.map_single_zero_sub_single_ne_zero`,
  `AddMonoidAlgebra.mapRingHom_single_zero_sub_single_ne_zero`,
  `AddMonoidAlgebra.charTwistAlgEquiv`, `AddMonoidAlgebra.twistAlgEquiv`,
  `AddMonoidAlgebra.forall_twistAlgEquiv_eq_self_iff`,
  `AddMonoidAlgebra.exists_mem_ideal_support_subset_of_twistAlgEquiv_stable`,
  `AddMonoidAlgebra.exists_mem_ideal_support_subset_of_twistAlgEquiv_stable_of_finite`,
  `AddMonoidAlgebra.mapDomainAlgHom_injective`, `AddMonoidAlgebra.mapDomainFractionRingAlgHom`,
  `AddMonoidAlgebra.mapDomainFractionRingAlgHom_injective`.
* `AddEquiv.nontrivial_antiInvolutionLattice_prodComm_int`,
  `AddEquiv.antiInvolutionLatticeMk_prodComm_int_diag`,
  `AddMonoidAlgebra.single_zero_sub_single_prodComm_int_ne_zero`,
  `MulAut.exists_mem_and_not_mem_symSpace_prodComm`.
-/

public section

/-! ### 1. Symmetric spaces, twisted conjugation, and twisted involutions -/

namespace MulAut

section SymmetricSpace

variable {G : Type*} [Group G]

/-- The symmetric space attached to `θ : MulAut G`, consisting of `{x : G | θ x = x⁻¹}`. -/
def symSpace (θ : MulAut G) : Set G := {x : G | θ x = x⁻¹}

/-- Definitional unfolding of `MulAut.symSpace`. -/
theorem symSpace_def (θ : MulAut G) : symSpace θ = {x : G | θ x = x⁻¹} := by rfl

@[simp, grind =]
theorem mem_symSpace_iff (θ : MulAut G) {x : G} : x ∈ symSpace θ ↔ θ x = x⁻¹ := by rfl

theorem one_mem_symSpace (θ : MulAut G) : (1 : G) ∈ symSpace θ := by simp [mem_symSpace_iff]

@[grind =]
theorem inv_mem_symSpace_iff (θ : MulAut G) {x : G} : x⁻¹ ∈ symSpace θ ↔ x ∈ symSpace θ := by
  simp only [mem_symSpace_iff, map_inv, inv_inv, inv_eq_iff_eq_inv]

/-- The `θ`-twisted conjugation of `x : G` by `g : G`, defined by `g * x * (θ g)⁻¹`. -/
def twistedConj (θ : MulAut G) (g x : G) : G := g * x * (θ g)⁻¹

/-- Definitional unfolding of `MulAut.twistedConj`. -/
theorem twistedConj_def (θ : MulAut G) (g x : G) : twistedConj θ g x = g * x * (θ g)⁻¹ := by rfl

@[simp, grind =]
theorem twistedConj_one (θ : MulAut G) (x : G) : twistedConj θ 1 x = x := by simp [twistedConj_def]

/-- Multiplicative action law for `θ`-twisted conjugation. -/
theorem twistedConj_mul (θ : MulAut G) (g₁ g₂ x : G) :
    twistedConj θ (g₁ * g₂) x = twistedConj θ g₁ (twistedConj θ g₂ x) := by
  simp only [twistedConj_def, map_mul, mul_inv_rev, mul_assoc]

/-- When `θ` is an involution, `θ`-twisted conjugation preserves `MulAut.symSpace θ`. -/
theorem twistedConj_mem_symSpace (θ : MulAut G) (hθ : ∀ a, θ (θ a) = a) (g : G) {x : G}
    (hx : x ∈ symSpace θ) : twistedConj θ g x ∈ symSpace θ := by
  rw [mem_symSpace_iff, twistedConj_def, map_mul, map_mul, map_inv, hθ,
    (mem_symSpace_iff θ).mp hx, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

/-- The image `g * (θ g)⁻¹` of `1` under `θ`-twisted conjugation by `g`. -/
def symPoint (θ : MulAut G) (g : G) : G := g * (θ g)⁻¹

/-- Definitional unfolding of `MulAut.symPoint`. -/
theorem symPoint_def (θ : MulAut G) (g : G) : symPoint θ g = g * (θ g)⁻¹ := by rfl

@[simp, grind =]
theorem symPoint_one (θ : MulAut G) : symPoint θ 1 = 1 := by simp [symPoint_def]

@[simp, grind =]
theorem twistedConj_one_right (θ : MulAut G) (g : G) : twistedConj θ g 1 = symPoint θ g := by
  simp [twistedConj_def, symPoint_def]

/-- When `θ` is an involution, every orbit point `symPoint θ g` lies in `symSpace θ`. -/
theorem symPoint_mem_symSpace (θ : MulAut G) (hθ : ∀ a, θ (θ a) = a) (g : G) :
    symPoint θ g ∈ symSpace θ := by
  rw [← twistedConj_one_right]; exact twistedConj_mem_symSpace θ hθ g (one_mem_symSpace θ)

/-- Cocycle formula relating `symPoint` of a product to `twistedConj`. -/
theorem symPoint_mul (θ : MulAut G) (g₁ g₂ : G) :
    symPoint θ (g₁ * g₂) = twistedConj θ g₁ (symPoint θ g₂) := by
  simp only [symPoint_def, twistedConj_def, map_mul, mul_inv_rev, mul_assoc]

/-- Right multiplication by a `θ`-fixed element preserves `symPoint θ`. -/
theorem symPoint_mul_of_fixed (θ : MulAut G) (g : G) {h : G} (hh : θ h = h) :
    symPoint θ (g * h) = symPoint θ g := by simp [symPoint_def, map_mul, hh, mul_assoc]

/-- Fiber characterization: `symPoint θ u = symPoint θ u'` iff `u⁻¹ * u'` is fixed by `θ`. -/
theorem symPoint_eq_iff (θ : MulAut G) {u u' : G} :
    symPoint θ u = symPoint θ u' ↔ u⁻¹ * u' ∈ TauCeti.fixedSubgroup (θ : G →* G) := by
  rw [symPoint_def, symPoint_def, TauCeti.mem_fixedSubgroup]
  change u * (θ u)⁻¹ = u' * (θ u')⁻¹ ↔ θ (u⁻¹ * u') = u⁻¹ * u'
  rw [map_mul, map_inv]
  constructor
  · intro h
    calc (θ u)⁻¹ * θ u' = u⁻¹ * (u * (θ u)⁻¹) * θ u' := by group
      _ = u⁻¹ * (u' * (θ u')⁻¹) * θ u' := by rw [h]
      _ = u⁻¹ * u' := by group
  · intro h
    calc u * (θ u)⁻¹ = u * ((θ u)⁻¹ * θ u') * (θ u')⁻¹ := by group
      _ = u * (u⁻¹ * u') * (θ u')⁻¹ := by rw [h]
      _ = u' * (θ u')⁻¹ := by group

/-- The twisted automorphism `θ_x : g ↦ x * θ g * x⁻¹`, defined as `MulAut.conj x * θ`. -/
def twistedInvolution (θ : MulAut G) (x : G) : MulAut G := MulAut.conj x * θ

/-- Definitional unfolding of `MulAut.twistedInvolution`. -/
theorem twistedInvolution_def (θ : MulAut G) (x : G) :
    twistedInvolution θ x = MulAut.conj x * θ := by rfl

@[simp, grind =]
theorem twistedInvolution_apply (θ : MulAut G) (x g : G) :
    twistedInvolution θ x g = x * θ g * x⁻¹ := by rfl

@[simp, grind =]
theorem twistedInvolution_one (θ : MulAut G) : twistedInvolution θ 1 = θ := by ext g; simp

/-- If `θ` is an involution and `x ∈ symSpace θ`, then `twistedInvolution θ x` is an
involution. -/
theorem twistedInvolution_involutive (θ : MulAut G) (hθ : ∀ a, θ (θ a) = a) {x : G}
    (hx : x ∈ symSpace θ) (g : G) :
    twistedInvolution θ x (twistedInvolution θ x g) = g := by
  simp only [twistedInvolution_apply, map_mul, map_inv, hθ, (mem_symSpace_iff θ).mp hx]; group

/-- Multiplicative form of involutivity for `twistedInvolution θ x`. -/
theorem twistedInvolution_mul_self (θ : MulAut G) (hθ : ∀ a, θ (θ a) = a) {x : G}
    (hx : x ∈ symSpace θ) : twistedInvolution θ x * twistedInvolution θ x = 1 := by
  ext g; exact twistedInvolution_involutive θ hθ hx g

/-- Twisting `θ` by an orbit point `symPoint θ g` conjugates `θ` by `MulAut.conj g`. -/
theorem twistedInvolution_symPoint (θ : MulAut G) (g : G) :
    twistedInvolution θ (symPoint θ g) = MulAut.conj g * θ * (MulAut.conj g)⁻¹ := by
  ext a
  simp only [twistedInvolution_apply, symPoint_def, MulAut.mul_apply, MulAut.conj_apply,
    MulAut.inv_apply, MulAut.conj_symm_apply, map_mul, map_inv]
  group

/-- Successive twists along `g` and `g'` satisfy `θ_{g' * g} = (θ_g)_{g'}`. -/
theorem twistedInvolution_symPoint_mul (θ : MulAut G) (g' g : G) :
    twistedInvolution θ (symPoint θ (g' * g)) =
      twistedInvolution (twistedInvolution θ (symPoint θ g))
        (symPoint (twistedInvolution θ (symPoint θ g)) g') := by
  rw [twistedInvolution_symPoint, twistedInvolution_symPoint, twistedInvolution_symPoint]
  ext a
  simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.inv_apply, MulAut.conj_symm_apply,
    mul_inv_rev, mul_assoc]

/-- The fixed subgroup of `θ_g` is the `g`-conjugate of the fixed subgroup of `θ`. -/
theorem fixedSubgroup_twistedInvolution_symPoint (θ : MulAut G) (g : G) :
    TauCeti.fixedSubgroup (twistedInvolution θ (symPoint θ g) : G →* G) =
      (TauCeti.fixedSubgroup (θ : G →* G)).map (MulAut.conj g : G →* G) := by
  symm
  refine TauCeti.map_fixedSubgroup_eq (MulAut.conj g) ?_
  ext a
  change MulAut.conj g (θ a) = (twistedInvolution θ (symPoint θ g)) (MulAut.conj g a)
  rw [twistedInvolution_symPoint]
  simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.inv_apply, MulAut.conj_symm_apply]
  group

private theorem map_conj_eq_of_normal_subgroupOf {F H : Subgroup G} (hH_le : H ≤ F)
    (hH_norm : (H.subgroupOf F).Normal) {h : G} (hh : h ∈ F) :
    H.map (MulAut.conj h : G →* G) = H := by
  ext x; simp only [Subgroup.mem_map]; constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [Subgroup.mem_subgroupOf, MulAut.conj_apply] using
      hH_norm.conj_mem ⟨y, hH_le hy⟩ hy ⟨h, hh⟩
  · intro hx
    refine ⟨h⁻¹ * x * h, ?_, by change h * (h⁻¹ * x * h) * h⁻¹ = x; group⟩
    simpa [Subgroup.mem_subgroupOf] using
      hH_norm.conj_mem ⟨x, hH_le hx⟩ hx ⟨h⁻¹, F.inv_mem hh⟩

/-- If `H` is normal in `fixedSubgroup θ`, then `H.map (MulAut.conj u)` depends only on
`symPoint θ u`. -/
theorem conj_subgroup_eq_of_symPoint_eq (θ : MulAut G) {H : Subgroup G}
    (hH_le : H ≤ TauCeti.fixedSubgroup (θ : G →* G))
    (hH_norm : (H.subgroupOf (TauCeti.fixedSubgroup (θ : G →* G))).Normal)
    {u u' : G} (hu : symPoint θ u = symPoint θ u') :
    H.map (MulAut.conj u : G →* G) = H.map (MulAut.conj u' : G →* G) := by
  have hh : u⁻¹ * u' ∈ TauCeti.fixedSubgroup (θ : G →* G) := (symPoint_eq_iff θ).mp hu
  have hcomp : (MulAut.conj u' : G →* G) =
      (MulAut.conj u : G →* G).comp (MulAut.conj (u⁻¹ * u') : G →* G) := by
    ext a; change u' * a * u'⁻¹ = u * ((u⁻¹ * u') * a * (u⁻¹ * u')⁻¹) * u⁻¹; group
  rw [hcomp, ← Subgroup.map_map, map_conj_eq_of_normal_subgroupOf hH_le hH_norm hh]

/-- For any `S ≤ G` and normal subgroup `H` of `fixedSubgroup θ`, the intersection
`S ⊓ H.map (MulAut.conj u)` depends only on `symPoint θ u`. -/
theorem inf_conj_subgroup_eq_of_symPoint_eq (θ : MulAut G) (S : Subgroup G) {H : Subgroup G}
    (hH_le : H ≤ TauCeti.fixedSubgroup (θ : G →* G))
    (hH_norm : (H.subgroupOf (TauCeti.fixedSubgroup (θ : G →* G))).Normal)
    {u u' : G} (hu : symPoint θ u = symPoint θ u') :
    S ⊓ H.map (MulAut.conj u : G →* G) = S ⊓ H.map (MulAut.conj u' : G →* G) := by
  rw [conj_subgroup_eq_of_symPoint_eq θ hH_le hH_norm hu]

/-- Conjugation stability of symmetric pairs: `H₀ ≤ H ≤ fixedSubgroup θ` implies
`g H₀ g⁻¹ ≤ g H g⁻¹ ≤ fixedSubgroup θ_g`. -/
theorem conj_le_fixedSubgroup_twistedInvolution_symPoint (θ : MulAut G) (g : G)
    {H₀ H : Subgroup G} (h₀ : H₀ ≤ H) (hH : H ≤ TauCeti.fixedSubgroup (θ : G →* G)) :
    H₀.map (MulAut.conj g : G →* G) ≤ H.map (MulAut.conj g : G →* G) ∧
      H.map (MulAut.conj g : G →* G) ≤
        TauCeti.fixedSubgroup (twistedInvolution θ (symPoint θ g) : G →* G) := by
  rw [fixedSubgroup_twistedInvolution_symPoint]
  exact ⟨Subgroup.map_mono h₀, Subgroup.map_mono hH⟩

/-- Levi restriction stability of symmetric pairs: if `H₀ ≤ H ≤ fixedSubgroup θ` and
`L₀ ≤ L ⊓ g H₀ g⁻¹`, then `L₀ ≤ L ⊓ g H g⁻¹ ≤ L ⊓ fixedSubgroup θ_g`. -/
theorem inf_conj_le_inf_fixedSubgroup_twistedInvolution_symPoint (θ : MulAut G) (g : G)
    {H₀ H L₀ L : Subgroup G} (h₀ : H₀ ≤ H) (hH : H ≤ TauCeti.fixedSubgroup (θ : G →* G))
    (hL₀ : L₀ ≤ L ⊓ H₀.map (MulAut.conj g : G →* G)) :
    L₀ ≤ L ⊓ H.map (MulAut.conj g : G →* G) ∧
      L ⊓ H.map (MulAut.conj g : G →* G) ≤
        L ⊓ TauCeti.fixedSubgroup (twistedInvolution θ (symPoint θ g) : G →* G) := by
  obtain ⟨h1, h2⟩ := conj_le_fixedSubgroup_twistedInvolution_symPoint θ g h₀ hH
  exact ⟨hL₀.trans (inf_le_inf_left L h1), inf_le_inf_left L h2⟩

end SymmetricSpace

end MulAut

namespace LinearEquiv

/-- Linear-algebraic involution subspace identity: when `2` is a unit in `k` and `τ` is a
`k`-linear involution of `E`, `ker (id + τ) ⊓ (U ⊔ τ U) = (id - τ) U`. -/
theorem ker_id_add_inf_sup_map {k E : Type*} [CommRing k] [AddCommGroup E] [Module k E]
    (h2 : IsUnit (2 : k)) (τ : E ≃ₗ[k] E) (hτ : ∀ v, τ (τ v) = v) (U : Submodule k E) :
    LinearMap.ker (LinearMap.id + τ.toLinearMap) ⊓ (U ⊔ U.map τ.toLinearMap) =
      U.map (LinearMap.id - τ.toLinearMap) := by
  apply le_antisymm
  · rintro z ⟨hz_ker, hz_sup⟩
    change z ∈ LinearMap.ker (LinearMap.id + τ.toLinearMap) at hz_ker
    change z ∈ U ⊔ U.map τ.toLinearMap at hz_sup
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, coe_coe] at hz_ker
    have hτz : τ z = -z := eq_neg_of_add_eq_zero_right hz_ker
    obtain ⟨v, hv, w', hw', rfl⟩ := Submodule.mem_sup.mp hz_sup
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hw'
    obtain ⟨u, hu⟩ := h2; let inv2 : k := (u⁻¹ : kˣ)
    refine Submodule.mem_map.mpr ⟨inv2 • (v - w), U.smul_mem inv2 (U.sub_mem hv hw), ?_⟩
    have hτvw : τ v + w = -(v + τ w) := by
      change τ (v + τ w) = -(v + τ w) at hτz; rw [map_add, hτ] at hτz; exact hτz
    have hinv2 : inv2 * (2 : k) = 1 := by rw [← hu]; exact u.inv_val
    calc (LinearMap.id (R := k) (M := E) - τ.toLinearMap) (inv2 • (v - w))
        = inv2 • ((v + τ w) - (τ v + w)) := by
          simp only [LinearMap.sub_apply, LinearMap.id_apply, coe_coe, map_smul, map_sub]
          rw [← smul_sub]; congr 1; abel
      _ = inv2 • ((2 : k) • (v + τ w)) := by rw [hτvw, sub_neg_eq_add, two_smul]
      _ = v + τ w := by rw [smul_smul, hinv2, one_smul]
  · refine le_inf (fun _ ⟨u, _, hu⟩ ↦ ?_) (fun _ ⟨u, hu, h⟩ ↦ ?_)
    · rw [← hu]; simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, coe_coe, map_sub, hτ]; abel
    · rw [← h]; simp only [LinearMap.sub_apply, LinearMap.id_apply, coe_coe]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hu)
        (Submodule.mem_sup_right (Submodule.mem_map_of_mem hu))

end LinearEquiv

/-! ### 2. Involution quotient lattices and anti-invariant unramified tori -/

namespace AddEquiv

section InvolutionLattice

variable {Λ Λ' Λ'' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] [AddCommGroup Λ'']

/-- The coinvariant quotient `Λ ⧸ (τ - id) Λ` of an additive involution `τ : Λ ≃+ Λ`. -/
abbrev involutionCoinv (τ : Λ ≃+ Λ) : Type _ :=
  Λ ⧸ LinearMap.range (τ.toIntLinearEquiv.toLinearMap - LinearMap.id)

/-- The anti-coinvariant quotient `Λ ⧸ (τ + id) Λ` of an additive involution `τ : Λ ≃+ Λ`. -/
abbrev antiInvolutionCoinv (τ : Λ ≃+ Λ) : Type _ :=
  Λ ⧸ LinearMap.range (τ.toIntLinearEquiv.toLinearMap + LinearMap.id)

/-- When `Λ` is torsion-free and `τ` is an involution, every torsion element of
`Λ ⧸ (τ - id) Λ` is annihilated by `2`. -/
theorem two_smul_eq_zero_of_mem_torsion_involutionCoinv [Module.IsTorsionFree ℤ Λ]
    (τ : Λ ≃+ Λ) (hτ : ∀ x, τ (τ x) = x) {q : involutionCoinv τ}
    (hq : q ∈ Submodule.torsion ℤ (involutionCoinv τ)) : (2 : ℤ) • q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨⟨n, hn⟩, hnq⟩ := hq
    have hn0 : n ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hn
    change n • Submodule.Quotient.mk (p := LinearMap.range
      (τ.toIntLinearEquiv.toLinearMap - LinearMap.id)) x = 0 at hnq
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hnq
    obtain ⟨y, hy⟩ := hnq
    have hkill : n • (τ x + x) = 0 := by
      calc n • (τ x + x) = τ (n • x) + n • x := by simp [map_zsmul, smul_add]
        _ = τ (τ y - y) + (τ y - y) := by rw [← show τ y - y = n • x from hy]
        _ = 0 := by rw [map_sub, hτ]; abel
    have hanti : τ x + x = 0 := (smul_eq_zero.mp hkill).resolve_left hn0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨-x, ?_⟩; change τ (-x) - (-x) = (2 : ℤ) • x
    rw [map_neg, sub_neg_eq_add, two_zsmul, eq_neg_of_add_eq_zero_left hanti, neg_neg]

/-- When `Λ` is torsion-free and `τ` is an involution, every torsion element of
`Λ ⧸ (τ + id) Λ` is annihilated by `2`. -/
theorem two_smul_eq_zero_of_mem_torsion_antiInvolutionCoinv [Module.IsTorsionFree ℤ Λ]
    (τ : Λ ≃+ Λ) (hτ : ∀ x, τ (τ x) = x) {q : antiInvolutionCoinv τ}
    (hq : q ∈ Submodule.torsion ℤ (antiInvolutionCoinv τ)) : (2 : ℤ) • q = 0 := by
  let σ : Λ ≃+ Λ := τ.trans (AddEquiv.neg Λ)
  have hσ : ∀ x, σ (σ x) = x := fun x ↦ by simp [σ, hτ]
  have hr : LinearMap.range (σ.toIntLinearEquiv.toLinearMap - LinearMap.id) =
      LinearMap.range (τ.toIntLinearEquiv.toLinearMap + LinearMap.id) := by
    ext y; simp only [LinearMap.mem_range, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap, AddEquiv.coe_toIntLinearEquiv]
    have hσ_apply : ∀ x, σ x = -τ x := fun _ ↦ rfl
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [← hx, hσ_apply, map_neg]; abel⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by rw [← hx, hσ_apply, map_neg]; abel⟩⟩
  let e : antiInvolutionCoinv τ ≃ₗ[ℤ] involutionCoinv σ := Submodule.quotEquivOfEq _ _ hr.symm
  have hmem : e q ∈ Submodule.torsion ℤ (involutionCoinv σ) := by
    obtain ⟨n, hn⟩ := hq; refine ⟨n, ?_⟩
    change (n : ℤ) • e q = 0; rw [← map_smul, show (n : ℤ) • q = 0 from hn, map_zero]
  exact e.injective (by rw [map_smul, two_smul_eq_zero_of_mem_torsion_involutionCoinv σ hσ hmem,
    map_zero])

/-- The torsion-free anti-invariant quotient lattice `(Λ ⧸ (τ + id) Λ) ⧸ torsion`. -/
abbrev antiInvolutionLattice (τ : Λ ≃+ Λ) : Type _ :=
  antiInvolutionCoinv τ ⧸ Submodule.torsion ℤ (antiInvolutionCoinv τ)

/-- The canonical quotient homomorphism `Λ →+ antiInvolutionLattice τ`. -/
def antiInvolutionLatticeMk (τ : Λ ≃+ Λ) : Λ →+ antiInvolutionLattice τ :=
  ((Submodule.torsion ℤ (antiInvolutionCoinv τ)).mkQ.comp
    (LinearMap.range (τ.toIntLinearEquiv.toLinearMap + LinearMap.id)).mkQ).toAddMonoidHom

/-- Definitional unfolding of `AddEquiv.antiInvolutionLatticeMk`. -/
theorem antiInvolutionLatticeMk_def (τ : Λ ≃+ Λ) (v : Λ) :
    antiInvolutionLatticeMk τ v =
      Submodule.Quotient.mk (Submodule.Quotient.mk v : antiInvolutionCoinv τ) := by rfl

/-- `antiInvolutionLatticeMk τ` is surjective. -/
theorem antiInvolutionLatticeMk_surjective (τ : Λ ≃+ Λ) :
    Function.Surjective (antiInvolutionLatticeMk τ) :=
  (Submodule.Quotient.mk_surjective _).comp (Submodule.Quotient.mk_surjective _)

/-- `antiInvolutionLattice τ` is a torsion-free `ℤ`-module. -/
theorem antiInvolutionLattice_isTorsionFree (τ : Λ ≃+ Λ) :
    Module.IsTorsionFree ℤ (antiInvolutionLattice τ) := inferInstance

/-- When `Λ` is finitely generated over `ℤ`, so is `antiInvolutionLattice τ`. -/
theorem antiInvolutionLattice_finite [Module.Finite ℤ Λ] (τ : Λ ≃+ Λ) :
    Module.Finite ℤ (antiInvolutionLattice τ) :=
  Module.Finite.of_surjective (antiInvolutionLatticeMk τ).toIntLinearMap
    (antiInvolutionLatticeMk_surjective τ)

/-- When `Λ` is finitely generated over `ℤ`, `antiInvolutionLattice τ` is a free `ℤ`-module. -/
theorem antiInvolutionLattice_free [Module.Finite ℤ Λ] (τ : Λ ≃+ Λ) :
    Module.Free ℤ (antiInvolutionLattice τ) :=
  have : Module.Finite ℤ (antiInvolutionLattice τ) := antiInvolutionLattice_finite τ
  Module.free_of_finite_type_torsion_free'

/-- The quotient projection `antiInvolutionLatticeMk τ` is `τ`-anti-equivariant. -/
@[simp, grind =]
theorem antiInvolutionLatticeMk_involution (τ : Λ ≃+ Λ) (v : Λ) :
    antiInvolutionLatticeMk τ (τ v) = -antiInvolutionLatticeMk τ v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add, antiInvolutionLatticeMk_def]
  have hq : (Submodule.Quotient.mk (τ v + v) : antiInvolutionCoinv τ) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
  rw [hq, Submodule.Quotient.mk_zero]

/-- Every `τ`-fixed element maps to `0` in `antiInvolutionLattice τ`. -/
theorem antiInvolutionLatticeMk_of_fixed (τ : Λ ≃+ Λ) {v : Λ} (hv : τ v = v) :
    antiInvolutionLatticeMk τ v = 0 := by
  have h2 : (2 : ℤ) • antiInvolutionLatticeMk τ v = 0 := by
    rw [two_zsmul]
    calc antiInvolutionLatticeMk τ v + antiInvolutionLatticeMk τ v
        = antiInvolutionLatticeMk τ (τ v) + antiInvolutionLatticeMk τ v := by rw [hv]
      _ = 0 := by rw [antiInvolutionLatticeMk_involution, neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left (by decide)

private lemma map_range_add_id_eq {τ : Λ ≃+ Λ} {τ' : Λ' ≃+ Λ'} (φ : Λ ≃+ Λ')
    (hφ : ∀ x, φ (τ x) = τ' (φ x)) :
    (LinearMap.range (τ.toIntLinearEquiv.toLinearMap + LinearMap.id)).map
        φ.toIntLinearEquiv.toLinearMap =
      LinearMap.range (τ'.toIntLinearEquiv.toLinearMap + LinearMap.id) := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
    LinearMap.add_apply, LinearMap.id_apply, AddEquiv.coe_toIntLinearEquiv]
  exact ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨φ x, by rw [← hy, map_add, hφ]⟩,
    fun ⟨w, hw⟩ ↦ ⟨τ (φ.symm w) + φ.symm w, ⟨φ.symm w, rfl⟩, by
      rw [← hw, map_add, hφ, φ.apply_symm_apply]⟩⟩

private lemma map_torsion_eq {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃ₗ[ℤ] N) :
    (Submodule.torsion ℤ M).map e.toLinearMap = Submodule.torsion ℤ N := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_torsion_iff, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩; refine ⟨n, ?_⟩
    change (n : ℤ) • e x = 0; rw [← map_smul, show (n : ℤ) • x = 0 from hn, map_zero]
  · rintro ⟨n, hn⟩; refine ⟨e.symm y, ⟨n, ?_⟩, e.apply_symm_apply y⟩
    change (n : ℤ) • e.symm y = 0; rw [← map_smul, show (n : ℤ) • y = 0 from hn, map_zero]

/-- Functorial additive equivalence on `antiInvolutionLattice` induced by an intertwining
additive equivalence. -/
def antiInvolutionLatticeCongr {τ : Λ ≃+ Λ} {τ' : Λ' ≃+ Λ'} (φ : Λ ≃+ Λ')
    (hφ : ∀ x, φ (τ x) = τ' (φ x)) :
    antiInvolutionLattice τ ≃+ antiInvolutionLattice τ' :=
  let e₁ : antiInvolutionCoinv τ ≃ₗ[ℤ] antiInvolutionCoinv τ' :=
    Submodule.Quotient.equiv _ _ φ.toIntLinearEquiv (map_range_add_id_eq φ hφ)
  (Submodule.Quotient.equiv _ _ e₁ (map_torsion_eq e₁)).toAddEquiv

@[simp, grind =]
theorem antiInvolutionLatticeCongr_mk {τ : Λ ≃+ Λ} {τ' : Λ' ≃+ Λ'} (φ : Λ ≃+ Λ')
    (hφ : ∀ x, φ (τ x) = τ' (φ x)) (v : Λ) :
    antiInvolutionLatticeCongr φ hφ (antiInvolutionLatticeMk τ v) =
      antiInvolutionLatticeMk τ' (φ v) := by rfl

@[simp, grind =]
theorem antiInvolutionLatticeCongr_symm_mk {τ : Λ ≃+ Λ} {τ' : Λ' ≃+ Λ'} (φ : Λ ≃+ Λ')
    (hφ : ∀ x, φ (τ x) = τ' (φ x)) (w : Λ') :
    (antiInvolutionLatticeCongr φ hφ).symm (antiInvolutionLatticeMk τ' w) =
      antiInvolutionLatticeMk τ (φ.symm w) := by rfl

@[simp]
theorem antiInvolutionLatticeCongr_refl (τ : Λ ≃+ Λ) :
    antiInvolutionLatticeCongr (τ := τ) (τ' := τ) (AddEquiv.refl Λ) (fun _ ↦ rfl) =
      AddEquiv.refl (antiInvolutionLattice τ) := by
  ext x; obtain ⟨v, rfl⟩ := antiInvolutionLatticeMk_surjective τ x; rfl

theorem antiInvolutionLatticeCongr_trans {τ : Λ ≃+ Λ} {τ' : Λ' ≃+ Λ'} {τ'' : Λ'' ≃+ Λ''}
    (φ : Λ ≃+ Λ') (ψ : Λ' ≃+ Λ'') (hφ : ∀ x, φ (τ x) = τ' (φ x))
    (hψ : ∀ y, ψ (τ' y) = τ'' (ψ y)) :
    (antiInvolutionLatticeCongr φ hφ).trans (antiInvolutionLatticeCongr ψ hψ) =
      antiInvolutionLatticeCongr (φ.trans ψ) (fun x ↦ by simp [hφ, hψ]) := by
  ext x; obtain ⟨v, rfl⟩ := antiInvolutionLatticeMk_surjective τ x; rfl

end InvolutionLattice

end AddEquiv

/-! ### 3. Coordinate ring `R[Λ]`, separator nonvanishing, and subtorus weight decomposition -/

namespace AddMonoidAlgebra

section NoetherianAndDomain

/-- Every free `ℤ`-module satisfies `UniqueSums`, via its coordinate embedding into `ι →₀ ℤ`. -/
theorem uniqueSums_of_moduleFree_int (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] :
    UniqueSums Λ :=
  let b := Module.Free.chooseBasis ℤ Λ
  UniqueSums.of_injective_addHom b.repr.toAddEquiv.toAddMonoidHom.toAddHom
    b.repr.injective inferInstance

/-- If `R` is an integral domain and `Λ` is a free `ℤ`-module, then `AddMonoidAlgebra R Λ`
is an integral domain. -/
theorem isDomain_of_moduleFree_int (R Λ : Type*) [Ring R] [IsDomain R]
    [AddCommGroup Λ] [Module.Free ℤ Λ] : IsDomain (AddMonoidAlgebra R Λ) := by
  have : UniqueSums Λ := uniqueSums_of_moduleFree_int Λ
  infer_instance

/-- If `R` is a commutative Noetherian ring and `Λ` is a finitely generated free `ℤ`-module,
then `AddMonoidAlgebra R Λ` is a Noetherian ring. -/
theorem isNoetherianRing_of_moduleFree_finite_int (R Λ : Type*) [CommRing R]
    [IsNoetherianRing R] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    IsNoetherianRing (AddMonoidAlgebra R Λ) := by
  let b := Module.Free.chooseBasis ℤ Λ
  let ι := Module.Free.ChooseBasisIndex ℤ Λ
  let g : ι ⊕ ι → AddMonoidAlgebra R Λ :=
    Sum.elim (fun i ↦ single (b i) (1 : R)) (fun i ↦ single (-b i) (1 : R))
  let φ : MvPolynomial (ι ⊕ ι) R →ₐ[R] AddMonoidAlgebra R Λ := MvPolynomial.aeval g
  have hsingle_zsmul : ∀ (i : ι) (n : ℤ), single (n • b i) (1 : R) ∈ φ.range := fun i n ↦ by
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · refine ⟨MvPolynomial.X (Sum.inl i) ^ k, ?_⟩
      change φ (MvPolynomial.X (Sum.inl i) ^ k) = single ((k : ℤ) • b i) (1 : R)
      rw [map_pow, MvPolynomial.aeval_X]; dsimp only [g]
      rw [Sum.elim_inl, single_pow, one_pow, natCast_zsmul]
    · refine ⟨MvPolynomial.X (Sum.inr i) ^ k, ?_⟩
      change φ (MvPolynomial.X (Sum.inr i) ^ k) = single (-(k : ℤ) • b i) (1 : R)
      rw [map_pow, MvPolynomial.aeval_X]; dsimp only [g]
      rw [Sum.elim_inr, single_pow, one_pow, neg_smul, natCast_zsmul, ← smul_neg]
  have hsingle : ∀ x : Λ, single x (1 : R) ∈ φ.range := fun x ↦ by
    have hsum : ∀ s : Finset ι, single (∑ i ∈ s, (b.repr x) i • b i) (1 : R) ∈ φ.range := by
      intro s; induction s using Finset.induction with
      | empty => rw [Finset.sum_empty, ← one_def]; exact φ.range.one_mem
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, ← mul_one (1 : R), ← single_mul_single]
        exact φ.range.mul_mem (hsingle_zsmul i (b.repr x i)) ih
    simpa [b.sum_repr x] using hsum Finset.univ
  have hsurj : Function.Surjective φ.toRingHom := fun p ↦ by
    have hp : p ∈ φ.range := by
      induction p using AddMonoidAlgebra.induction_on with
      | of x => exact hsingle x
      | add _ _ hf₁ hf₂ => exact φ.range.add_mem hf₁ hf₂
      | smul r _ hf => exact φ.range.smul_mem hf r
    simpa [AlgHom.mem_range] using hp
  exact isNoetherianRing_of_surjective _ _ φ.toRingHom hsurj

end NoetherianAndDomain

section UniversalCharacter

section Semiring

variable (R Λ : Type*) [Semiring R] [AddGroup Λ]

/-- The universal character `Multiplicative Λ →* (AddMonoidAlgebra R Λ)ˣ` sending
`Multiplicative.ofAdd x` to the unit `single x 1`. -/
noncomputable def universalAddChar : Multiplicative Λ →* (AddMonoidAlgebra R Λ)ˣ :=
  MonoidHom.toHomUnits (AddMonoidAlgebra.of R Λ)

/-- Definitional unfolding of `AddMonoidAlgebra.universalAddChar`. -/
theorem universalAddChar_def :
    universalAddChar R Λ = MonoidHom.toHomUnits (AddMonoidAlgebra.of R Λ) := by rfl

variable {R Λ}

@[simp, grind =]
theorem coe_universalAddChar_apply (x : Multiplicative Λ) :
    (universalAddChar R Λ x : AddMonoidAlgebra R Λ) = single x.toAdd (1 : R) := by rfl

@[simp, grind =]
theorem coe_universalAddChar_inv_apply (x : Multiplicative Λ) :
    ((universalAddChar R Λ x)⁻¹ : (AddMonoidAlgebra R Λ)ˣ).val = single (-x.toAdd) (1 : R) := by
  rw [← map_inv]; exact coe_universalAddChar_apply x⁻¹

end Semiring

section CommSemiring

variable {R Λ : Type*} [CommSemiring R] [AddGroup Λ]

/-- Evaluation `R`-algebra homomorphism `AddMonoidAlgebra R Λ →ₐ[R] R` attached to a character
`χ : Multiplicative Λ →* Rˣ`. -/
noncomputable def evalAddCharHom (χ : Multiplicative Λ →* Rˣ) : AddMonoidAlgebra R Λ →ₐ[R] R :=
  AddMonoidAlgebra.lift R R Λ ((Units.coeHom R).comp χ)

/-- Definitional unfolding of `AddMonoidAlgebra.evalAddCharHom`. -/
theorem evalAddCharHom_def (χ : Multiplicative Λ →* Rˣ) :
    evalAddCharHom χ = AddMonoidAlgebra.lift R R Λ ((Units.coeHom R).comp χ) := by rfl

@[simp, grind =]
theorem evalAddCharHom_single (χ : Multiplicative Λ →* Rˣ) (x : Λ) (r : R) :
    evalAddCharHom χ (single x r) = r * (χ (Multiplicative.ofAdd x) : R) := by
  simp [evalAddCharHom_def]

@[grind =]
theorem evalAddCharHom_universalAddChar (χ : Multiplicative Λ →* Rˣ) (x : Multiplicative Λ) :
    evalAddCharHom χ (universalAddChar R Λ x : AddMonoidAlgebra R Λ) = (χ x : R) := by
  simp [evalAddCharHom_single]

variable (R Λ) in
/-- Canonical equivalence `(Multiplicative Λ →* Rˣ) ≃ (AddMonoidAlgebra R Λ →ₐ[R] R)`
identifying characters of `Λ` with `R`-points of the torus `Spec R[Λ]`. -/
noncomputable def addCharEquivAlgHom : (Multiplicative Λ →* Rˣ) ≃ (AddMonoidAlgebra R Λ →ₐ[R] R)
    where
  toFun := evalAddCharHom
  invFun f := MonoidHom.toHomUnits ((f : AddMonoidAlgebra R Λ →* R).comp (of R Λ))
  left_inv χ := by ext x; simp [evalAddCharHom_def]
  right_inv f := by ext x; simp [evalAddCharHom_def]

/-- Definitional unfolding of `AddMonoidAlgebra.addCharEquivAlgHom`. -/
theorem addCharEquivAlgHom_def (χ : Multiplicative Λ →* Rˣ) :
    addCharEquivAlgHom R Λ χ = evalAddCharHom χ := by rfl

@[simp, grind =]
theorem addCharEquivAlgHom_symm_apply (f : AddMonoidAlgebra R Λ →ₐ[R] R) (x : Multiplicative Λ) :
    ((addCharEquivAlgHom R Λ).symm f x : R) = f (single x.toAdd (1 : R)) := by rfl

end CommSemiring

end UniversalCharacter

section SeparatorNonvanishing

/-- Algebraic separator nonvanishing: for `x ≠ 0` and `b ≠ 0`, `single 0 a - single x b ≠ 0`
in `AddMonoidAlgebra R Λ`. -/
theorem single_zero_sub_single_ne_zero {R Λ : Type*} [Ring R] [Zero Λ] {x : Λ} (hx : x ≠ 0)
    (a : R) {b : R} (hb : b ≠ 0) : single (0 : Λ) a - single x b ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : AddMonoidAlgebra R Λ ↦ p.coeff x) h
  simp only [coeff_sub, coeff_single, coeff_zero, Finsupp.sub_apply, Finsupp.zero_apply,
    Finsupp.single_eq_of_ne hx, Finsupp.single_eq_same, zero_sub, neg_eq_zero] at hcoeff
  exact hb hcoeff

/-- Symmetric separator nonvanishing: for `x ≠ 0` and `b ≠ 0`, `single x b - single 0 a ≠ 0`. -/
theorem single_sub_single_zero_ne_zero {R Λ : Type*} [Ring R] [Zero Λ] {x : Λ} (hx : x ≠ 0)
    (a : R) {b : R} (hb : b ≠ 0) : single x b - single (0 : Λ) a ≠ 0 :=
  fun h ↦ single_zero_sub_single_ne_zero hx a hb (by rw [← neg_sub, h, neg_zero])

/-- Coefficient-map separator nonvanishing for `AddMonoidAlgebra.map r` when `r b ≠ 0`. -/
theorem map_single_zero_sub_single_ne_zero {𝒪 R Λ : Type*} [Ring 𝒪] [Ring R] [Zero Λ]
    (r : 𝒪 →+ R) {x : Λ} (hx : x ≠ 0) (a : 𝒪) {b : 𝒪} (hb : r b ≠ 0) :
    AddMonoidAlgebra.map r (single (0 : Λ) a - single x b) ≠ 0 := by
  have hsub : AddMonoidAlgebra.map r (single (0 : Λ) a - single x b) =
      single (0 : Λ) (r a) - single x (r b) := by
    classical
    ext y
    simp only [coeff_map, coeff_sub, coeff_single, Finsupp.mapRange_apply, Finsupp.sub_apply,
      Finsupp.single_apply, map_sub]
    split_ifs <;> simp
  rw [hsub]; exact single_zero_sub_single_ne_zero hx (r a) hb

/-- Ring-homomorphism separator nonvanishing for `AddMonoidAlgebra.mapRingHom Λ r`. -/
theorem mapRingHom_single_zero_sub_single_ne_zero {𝒪 R Λ : Type*} [Ring 𝒪] [Ring R]
    [AddMonoid Λ] (r : 𝒪 →+* R) {x : Λ} (hx : x ≠ 0) (a : 𝒪) {b : 𝒪} (hb : r b ≠ 0) :
    mapRingHom Λ r (single (0 : Λ) a - single x b) ≠ 0 := by
  rw [map_sub, mapRingHom_single, mapRingHom_single]
  exact single_zero_sub_single_ne_zero hx (r a) hb

end SeparatorNonvanishing

section SubtorusWeightDecomposition

section TwistAlgEquiv

variable {R Λ : Type*} [CommSemiring R] [AddCommGroup Λ]

private noncomputable def charTwistAlgHom (χ : Multiplicative Λ →* Rˣ) :
    AddMonoidAlgebra R Λ →ₐ[R] AddMonoidAlgebra R Λ :=
  AddMonoidAlgebra.lift R (AddMonoidAlgebra R Λ) Λ
    { toFun := fun x ↦ single x.toAdd (χ x : R)
      map_one' := by simp [one_def]
      map_mul' := fun x y ↦ by simp [single_mul_single] }

private theorem charTwistAlgHom_single (χ : Multiplicative Λ →* Rˣ) (x : Λ) (r : R) :
    charTwistAlgHom χ (single x r) = single x ((χ (Multiplicative.ofAdd x) : R) * r) := by
  simp [charTwistAlgHom, mul_comm]

/-- The `R`-algebra automorphism of `AddMonoidAlgebra R Λ` induced by a character
`χ : Multiplicative Λ →* Rˣ`, scaling `single x r` by `χ (Multiplicative.ofAdd x)`. -/
noncomputable def charTwistAlgEquiv (χ : Multiplicative Λ →* Rˣ) :
    AddMonoidAlgebra R Λ ≃ₐ[R] AddMonoidAlgebra R Λ :=
  AlgEquiv.ofAlgHom (charTwistAlgHom χ) (charTwistAlgHom χ⁻¹)
    (by ext x; simp [charTwistAlgHom_single]) (by ext x; simp [charTwistAlgHom_single])

@[simp, grind =]
theorem charTwistAlgEquiv_single (χ : Multiplicative Λ →* Rˣ) (x : Λ) (r : R) :
    charTwistAlgEquiv χ (single x r) = single x ((χ (Multiplicative.ofAdd x) : R) * r) :=
  charTwistAlgHom_single χ x r

@[simp, grind =]
theorem coeff_charTwistAlgEquiv (χ : Multiplicative Λ →* Rˣ) (p : AddMonoidAlgebra R Λ) (x : Λ) :
    (charTwistAlgEquiv χ p).coeff x = (χ (Multiplicative.ofAdd x) : R) * p.coeff x := by
  classical
  induction p using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add m r f _ _ ih =>
    simp only [map_add, coeff_add, charTwistAlgEquiv_single, coeff_single, Finsupp.add_apply,
      Finsupp.single_apply, ih, mul_add]
    split_ifs with h
    · subst h; rfl
    · simp

@[simp]
theorem charTwistAlgEquiv_symm (χ : Multiplicative Λ →* Rˣ) :
    (charTwistAlgEquiv χ).symm = charTwistAlgEquiv χ⁻¹ := by rfl

/-- The `R`-algebra automorphism of `AddMonoidAlgebra R Λ` associated to
`s : Multiplicative (Λ ⧸ Λ₀) →* Rˣ`, scaling `single x 1` by
`s (Multiplicative.ofAdd (QuotientAddGroup.mk x))`. -/
noncomputable def twistAlgEquiv (Λ₀ : AddSubgroup Λ) (s : Multiplicative (Λ ⧸ Λ₀) →* Rˣ) :
    AddMonoidAlgebra R Λ ≃ₐ[R] AddMonoidAlgebra R Λ :=
  charTwistAlgEquiv (s.comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' Λ₀)))

/-- Definitional unfolding of `AddMonoidAlgebra.twistAlgEquiv`. -/
theorem twistAlgEquiv_def (Λ₀ : AddSubgroup Λ) (s : Multiplicative (Λ ⧸ Λ₀) →* Rˣ) :
    twistAlgEquiv Λ₀ s =
      charTwistAlgEquiv (s.comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' Λ₀))) := by
  rfl

@[simp, grind =]
theorem twistAlgEquiv_single (Λ₀ : AddSubgroup Λ) (s : Multiplicative (Λ ⧸ Λ₀) →* Rˣ)
    (x : Λ) (r : R) :
    twistAlgEquiv Λ₀ s (single x r) =
      single x ((s (Multiplicative.ofAdd (QuotientAddGroup.mk x)) : R) * r) :=
  charTwistAlgEquiv_single _ x r

@[simp, grind =]
theorem coeff_twistAlgEquiv (Λ₀ : AddSubgroup Λ) (s : Multiplicative (Λ ⧸ Λ₀) →* Rˣ)
    (p : AddMonoidAlgebra R Λ) (x : Λ) :
    (twistAlgEquiv Λ₀ s p).coeff x =
      (s (Multiplicative.ofAdd (QuotientAddGroup.mk x)) : R) * p.coeff x :=
  coeff_charTwistAlgEquiv _ p x

/-- Any element supported on `Λ₀` is fixed by every `twistAlgEquiv Λ₀ s`. -/
theorem twistAlgEquiv_eq_self_of_support_subset {Λ₀ : AddSubgroup Λ}
    (s : Multiplicative (Λ ⧸ Λ₀) →* Rˣ) {p : AddMonoidAlgebra R Λ}
    (hp : ∀ x ∈ p.coeff.support, x ∈ Λ₀) : twistAlgEquiv Λ₀ s p = p := by
  ext x; rw [coeff_twistAlgEquiv]
  by_cases hx : p.coeff x = 0
  · simp [hx]
  · have hmk : (QuotientAddGroup.mk x : Λ ⧸ Λ₀) = 0 :=
      (QuotientAddGroup.eq_zero_iff x).mpr (hp x (Finsupp.mem_support_iff.mpr hx))
    simp [hmk]

end TwistAlgEquiv

section WeightComponent

variable {R Λ : Type*} [Field R] [Infinite R]

private lemma exists_unit_zpow_ne_one {k : ℤ} (hk : k ≠ 0) : ∃ u : Rˣ, u ^ k ≠ 1 := by
  classical
  let P : Polynomial R := Polynomial.X ^ k.natAbs - 1
  have hP_ne : P ≠ 0 := fun hP ↦ by
    have hc := congrArg (fun f : Polynomial R ↦ f.coeff k.natAbs) hP
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, Int.natAbs_ne_zero.mpr hk] at hc
  have hfin : ({(0 : R)} ∪ (P.roots.toFinset : Set R)).Finite :=
    (Set.finite_singleton 0).union P.roots.toFinset.finite_toSet
  obtain ⟨r, hr⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  have hr0 : r ≠ 0 := fun h ↦ hr.2 (Or.inl h)
  have hval : r ^ k.natAbs ≠ 1 := fun h ↦ hr.2 (Or.inr (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hP_ne).mpr (by simp [Polynomial.IsRoot.def, P, h]))))
  refine ⟨Units.mk0 r hr0, fun hu ↦ hval ?_⟩
  have hnat : (Units.mk0 r hr0) ^ k.natAbs = 1 := by
    rcases Int.natAbs_eq k with hpos | hneg
    · simpa [zpow_natCast] using (show (Units.mk0 r hr0) ^ (k.natAbs : ℤ) = 1 by rwa [← hpos])
    · exact by
        simpa [zpow_natCast] using inv_eq_one.mp (show ((Units.mk0 r hr0) ^ (k.natAbs : ℤ))⁻¹ = 1 by
          rw [← zpow_neg, ← hneg]; exact hu)
  simpa using congrArg Units.val hnat

private lemma exists_addChar_ne_of_ne {Q : Type*} [AddCommGroup Q] [Module.Free ℤ Q]
    {q₁ q₂ : Q} (hne : q₁ ≠ q₂) :
    ∃ s : Multiplicative Q →* Rˣ, s (Multiplicative.ofAdd q₁) ≠ s (Multiplicative.ofAdd q₂) := by
  let b := Module.Free.chooseBasis ℤ Q
  have hrepr : b.repr (q₁ - q₂) ≠ 0 :=
    fun h ↦ sub_ne_zero.mpr hne (b.repr.injective (by simpa using h))
  obtain ⟨i, hi⟩ : ∃ i, b.repr (q₁ - q₂) i ≠ 0 := by
    by_contra h; push Not at h; exact hrepr (Finsupp.ext h)
  obtain ⟨u, hu⟩ := exists_unit_zpow_ne_one (R := R) hi
  let s : Multiplicative Q →* Rˣ :=
    { toFun := fun q ↦ u ^ (b.repr q.toAdd i)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change u ^ (b.repr (x.toAdd + y.toAdd) i) = u ^ (b.repr x.toAdd i) * u ^ (b.repr y.toAdd i)
        rw [map_add, Finsupp.add_apply, zpow_add] }
  refine ⟨s, fun heq ↦ hu ?_⟩
  have h1 : u ^ (b.repr q₁ i) * (u ^ (b.repr q₂ i))⁻¹ = 1 := by
    change s (Multiplicative.ofAdd q₁) * (s (Multiplicative.ofAdd q₂))⁻¹ = 1
    rw [heq, mul_inv_cancel]
  rw [map_sub, Finsupp.sub_apply, zpow_sub]; simpa [div_eq_mul_inv] using h1

/-- Over an infinite field `R`, if `Λ ⧸ Λ₀` is a free `ℤ`-module, then an element of
`AddMonoidAlgebra R Λ` is fixed by every `twistAlgEquiv Λ₀ s` iff its support lies in `Λ₀`. -/
theorem forall_twistAlgEquiv_eq_self_iff [AddCommGroup Λ] {Λ₀ : AddSubgroup Λ}
    [Module.Free ℤ (Λ ⧸ Λ₀)] {p : AddMonoidAlgebra R Λ} :
    (∀ s : Multiplicative (Λ ⧸ Λ₀) →* Rˣ, twistAlgEquiv Λ₀ s p = p) ↔
      ∀ x ∈ p.coeff.support, x ∈ Λ₀ := by
  refine ⟨fun hfix x hx ↦ ?_, fun hsupp s ↦ twistAlgEquiv_eq_self_of_support_subset s hsupp⟩
  by_contra hnot
  have hne : (QuotientAddGroup.mk x : Λ ⧸ Λ₀) ≠ 0 :=
    fun h ↦ hnot ((QuotientAddGroup.eq_zero_iff x).mp h)
  obtain ⟨s, hs⟩ := exists_addChar_ne_of_ne (R := R) hne
  have hcoeff := congrArg (fun f : AddMonoidAlgebra R Λ ↦ f.coeff x) (hfix s)
  rw [coeff_twistAlgEquiv] at hcoeff
  have hs1 : (s (Multiplicative.ofAdd (QuotientAddGroup.mk x)) : R) = 1 :=
    mul_right_cancel₀ (Finsupp.mem_support_iff.mp hx) (by simpa using hcoeff)
  exact hs (Units.ext (by simpa using hs1))

/-- Subtorus-stable ideal weight-component theorem: over an infinite field `R`, if `Λ ⧸ Λ₀` is
a free `ℤ`-module and `I` is a nonzero ideal of `AddMonoidAlgebra R Λ` stable under every
`twistAlgEquiv Λ₀ s`, then `I` contains a nonzero element supported inside `Λ₀`. -/
theorem exists_mem_ideal_support_subset_of_twistAlgEquiv_stable [AddCommGroup Λ]
    (Λ₀ : AddSubgroup Λ) [Module.Free ℤ (Λ ⧸ Λ₀)] {I : Ideal (AddMonoidAlgebra R Λ)}
    (hI_ne : I ≠ ⊥)
    (hI_stable : ∀ (s : Multiplicative (Λ ⧸ Λ₀) →* Rˣ) {p : AddMonoidAlgebra R Λ},
      p ∈ I → twistAlgEquiv Λ₀ s p ∈ I) :
    ∃ d ∈ I, d ≠ 0 ∧ ∀ x ∈ d.coeff.support, x ∈ Λ₀ := by
  classical
  let weightCard : AddMonoidAlgebra R Λ → ℕ :=
    fun p ↦ (p.coeff.support.image (QuotientAddGroup.mk (s := Λ₀))).card
  have hex : ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ weightCard p = n := by
    obtain ⟨p, hpI, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
    exact ⟨weightCard p, p, hpI, hp0, rfl⟩
  obtain ⟨p, hpI, hp0, hpcard⟩ := Nat.find_spec hex
  have hsupp_ne : p.coeff.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun hemp ↦ hp0 (coeff_injective (Finsupp.support_eq_empty.mp hemp)))
  have hcard_eq_one : weightCard p = 1 := by
    by_contra hne1
    have hpos : 0 < weightCard p := Finset.card_pos.mpr (hsupp_ne.image _)
    obtain ⟨q₁, hq₁, q₂, hq₂, hqne⟩ := Finset.one_lt_card.mp (by omega : 1 < weightCard p)
    obtain ⟨s, hs⟩ := exists_addChar_ne_of_ne (R := R) hqne
    let c : R := (s (Multiplicative.ofAdd q₁) : R)
    let p' : AddMonoidAlgebra R Λ := twistAlgEquiv Λ₀ s p - c • p
    have hp'I : p' ∈ I := I.sub_mem (hI_stable s hpI) (by
      rw [← algebraMap_smul (AddMonoidAlgebra R Λ) c p]; exact I.smul_mem _ hpI)
    have hcoeff' : ∀ x : Λ,
        p'.coeff x = ((s (Multiplicative.ofAdd (QuotientAddGroup.mk x)) : R) - c) * p.coeff x :=
      fun x ↦ by simp only [p', coeff_sub, coeff_twistAlgEquiv, coeff_smul, Finsupp.sub_apply,
        Finsupp.smul_apply, smul_eq_mul, sub_mul]
    have hsupp_sub : p'.coeff.support ⊆ p.coeff.support := fun x hx ↦ by
      rw [Finsupp.mem_support_iff, hcoeff'] at hx
      exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hx)
    obtain ⟨x₂, hx₂_supp, hx₂_mk⟩ := Finset.mem_image.mp hq₂
    have hp'0 : p' ≠ 0 := fun hzero ↦ by
      have h0 : p'.coeff x₂ = 0 := by rw [hzero, coeff_zero, Finsupp.zero_apply]
      rw [hcoeff', hx₂_mk] at h0
      exact Finsupp.mem_support_iff.mp hx₂_supp
        ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (fun h ↦ hs (Units.ext h).symm)))
    have hq₁_not : q₁ ∉ p'.coeff.support.image (QuotientAddGroup.mk (s := Λ₀)) := by
      intro hmem; obtain ⟨x₁, hx₁_supp, hx₁_mk⟩ := Finset.mem_image.mp hmem
      exact Finsupp.mem_support_iff.mp hx₁_supp (by rw [hcoeff', hx₁_mk, sub_self, zero_mul])
    have hlt : weightCard p' < Nat.find hex := by
      rw [← hpcard]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.image_subset_image hsupp_sub, fun h ↦ hq₁_not (h.symm ▸ hq₁)⟩)
    exact Nat.find_min hex hlt ⟨p', hp'I, hp'0, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hsupp_ne
  have hmk_eq : ∀ x ∈ p.coeff.support,
      (QuotientAddGroup.mk x : Λ ⧸ Λ₀) = QuotientAddGroup.mk x₀ := fun x hx ↦
    Finset.card_le_one.mp hcard_eq_one.le _ (Finset.mem_image_of_mem _ hx) _
      (Finset.mem_image_of_mem _ hx₀)
  let d : AddMonoidAlgebra R Λ := single (-x₀) (1 : R) * p
  refine ⟨d, I.mul_mem_left _ hpI, ?_, ?_⟩
  · intro hd0; apply hp0
    calc p = single x₀ (1 : R) * d := by
          simp only [d, ← mul_assoc, single_mul_single, add_neg_cancel, mul_one, ← one_def, one_mul]
      _ = 0 := by rw [hd0, mul_zero]
  · intro y hy
    have hdy : d.coeff y = p.coeff (x₀ + y) := by
      have h1 : d.coeff y = (1 : R) * p.coeff (x₀ + y) :=
        coeff_single_mul_eq_mul_coeff (x₀ + y) (fun m' _ ↦
          ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩)
      simpa using h1
    have hmk := hmk_eq (x₀ + y) (Finsupp.mem_support_iff.mpr (hdy ▸ Finsupp.mem_support_iff.mp hy))
    rw [QuotientAddGroup.mk_add] at hmk
    have hy0 : (QuotientAddGroup.mk y : Λ ⧸ Λ₀) = 0 := by
      have := congrArg (fun q : Λ ⧸ Λ₀ ↦ -QuotientAddGroup.mk x₀ + q) hmk
      rwa [neg_add_cancel_left, neg_add_cancel] at this
    exact (QuotientAddGroup.eq_zero_iff y).mp hy0

/-- Finitely generated torsion-free quotient specialization of the subtorus-stable ideal
weight-component theorem. -/
theorem exists_mem_ideal_support_subset_of_twistAlgEquiv_stable_of_finite [AddCommGroup Λ]
    [Module.Finite ℤ Λ] (Λ₀ : AddSubgroup Λ) [Module.IsTorsionFree ℤ (Λ ⧸ Λ₀)]
    {I : Ideal (AddMonoidAlgebra R Λ)} (hI_ne : I ≠ ⊥)
    (hI_stable : ∀ (s : Multiplicative (Λ ⧸ Λ₀) →* Rˣ) {p : AddMonoidAlgebra R Λ},
      p ∈ I → twistAlgEquiv Λ₀ s p ∈ I) :
    ∃ d ∈ I, d ≠ 0 ∧ ∀ x ∈ d.coeff.support, x ∈ Λ₀ := by
  have : Module.Finite ℤ (Λ ⧸ Λ₀) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' Λ₀).toIntLinearMap
      (QuotientAddGroup.mk'_surjective Λ₀)
  have : Module.Free ℤ (Λ ⧸ Λ₀) := Module.free_of_finite_type_torsion_free'
  exact exists_mem_ideal_support_subset_of_twistAlgEquiv_stable Λ₀ hI_ne hI_stable

end WeightComponent

end SubtorusWeightDecomposition

section TorusIsogeny

/-- An injective lattice homomorphism induces an injective `R`-algebra homomorphism on
torus coordinate rings `AddMonoidAlgebra R Λ₁ →ₐ[R] AddMonoidAlgebra R Λ₂`. -/
theorem mapDomainAlgHom_injective {R Λ₁ Λ₂ : Type*} [CommSemiring R] [AddMonoid Λ₁]
    [AddMonoid Λ₂] {f : Λ₁ →+ Λ₂} (hf : Function.Injective f) :
    Function.Injective (mapDomainAlgHom R R f) :=
  mapDomain_injective hf

section FractionRingMap

variable {R Λ₁ Λ₂ : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂]

/-- An injective homomorphism between free `ℤ`-modules induces an `R`-algebra homomorphism
between the fraction fields of their torus coordinate rings over any integral domain `R`. -/
noncomputable def mapDomainFractionRingAlgHom {f : Λ₁ →+ Λ₂} (hf : Function.Injective f) :
    FractionRing (AddMonoidAlgebra R Λ₁) →ₐ[R] FractionRing (AddMonoidAlgebra R Λ₂) :=
  have : IsDomain (AddMonoidAlgebra R Λ₁) := isDomain_of_moduleFree_int R Λ₁
  have : IsDomain (AddMonoidAlgebra R Λ₂) := isDomain_of_moduleFree_int R Λ₂
  let g : AddMonoidAlgebra R Λ₁ →ₐ[R] FractionRing (AddMonoidAlgebra R Λ₂) :=
    (IsScalarTower.toAlgHom R (AddMonoidAlgebra R Λ₂)
      (FractionRing (AddMonoidAlgebra R Λ₂))).comp (mapDomainAlgHom R R f)
  have hg : Function.Injective g :=
    (IsFractionRing.injective (AddMonoidAlgebra R Λ₂)
      (FractionRing (AddMonoidAlgebra R Λ₂))).comp (mapDomainAlgHom_injective hf)
  IsFractionRing.liftAlgHom (g := g) hg

@[simp]
theorem mapDomainFractionRingAlgHom_algebraMap {f : Λ₁ →+ Λ₂} (hf : Function.Injective f)
    (p : AddMonoidAlgebra R Λ₁) :
    mapDomainFractionRingAlgHom (R := R) hf
        (algebraMap (AddMonoidAlgebra R Λ₁) (FractionRing (AddMonoidAlgebra R Λ₁)) p) =
      algebraMap (AddMonoidAlgebra R Λ₂) (FractionRing (AddMonoidAlgebra R Λ₂))
        (mapDomainAlgHom R R f p) := by
  have : IsDomain (AddMonoidAlgebra R Λ₁) := isDomain_of_moduleFree_int R Λ₁
  have : IsDomain (AddMonoidAlgebra R Λ₂) := isDomain_of_moduleFree_int R Λ₂
  let g : AddMonoidAlgebra R Λ₁ →ₐ[R] FractionRing (AddMonoidAlgebra R Λ₂) :=
    (IsScalarTower.toAlgHom R (AddMonoidAlgebra R Λ₂)
      (FractionRing (AddMonoidAlgebra R Λ₂))).comp (mapDomainAlgHom R R f)
  have hg : Function.Injective g.toRingHom :=
    (IsFractionRing.injective (AddMonoidAlgebra R Λ₂)
      (FractionRing (AddMonoidAlgebra R Λ₂))).comp (mapDomainAlgHom_injective hf)
  exact IsFractionRing.lift_algebraMap (K := FractionRing (AddMonoidAlgebra R Λ₁)) hg p

/-- The fraction-field homomorphism induced by an injective homomorphism of free `ℤ`-modules
is injective. -/
theorem mapDomainFractionRingAlgHom_injective {f : Λ₁ →+ Λ₂} (hf : Function.Injective f) :
    Function.Injective (mapDomainFractionRingAlgHom (R := R) hf) := by
  have : IsDomain (AddMonoidAlgebra R Λ₁) := isDomain_of_moduleFree_int R Λ₁
  have : IsDomain (AddMonoidAlgebra R Λ₂) := isDomain_of_moduleFree_int R Λ₂
  exact (mapDomainFractionRingAlgHom (R := R) hf).toRingHom.injective

end FractionRingMap

end TorusIsogeny

end AddMonoidAlgebra

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses -/

namespace AddEquiv

private def prodCommDiffHom :
    antiInvolutionLattice (AddEquiv.prodComm (M := ℤ) (N := ℤ)) →+ ℤ :=
  let diff : (ℤ × ℤ) →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ
  let q₁ : antiInvolutionCoinv (AddEquiv.prodComm (M := ℤ) (N := ℤ)) →ₗ[ℤ] ℤ :=
    Submodule.liftQ _ diff (by rintro _ ⟨⟨a, b⟩, rfl⟩; simp [diff]; abel)
  (Submodule.liftQ _ q₁ (by
    rintro x ⟨⟨n, hn⟩, hnx⟩
    have hn0 : n ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hn
    have h0 : n • q₁ x = 0 := by rw [← map_smul, show n • x = 0 from hnx, map_zero]
    exact (smul_eq_zero.mp h0).resolve_left hn0)).toAddMonoidHom

private theorem prodCommDiffHom_mk (a b : ℤ) :
    prodCommDiffHom (antiInvolutionLatticeMk (AddEquiv.prodComm (M := ℤ) (N := ℤ)) (a, b)) =
      a - b := by rfl

/-- Concrete `[Nontrivial]` witness: the anti-invariant quotient lattice of `ℤ × ℤ` under
coordinate swap `(a, b) ↦ (b, a)` is nontrivial, as `(1, 0)` maps to a nonzero element. -/
theorem nontrivial_antiInvolutionLattice_prodComm_int :
    Nontrivial (antiInvolutionLattice (AddEquiv.prodComm (M := ℤ) (N := ℤ))) := by
  refine ⟨⟨antiInvolutionLatticeMk (AddEquiv.prodComm (M := ℤ) (N := ℤ)) (1, 0), 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg prodCommDiffHom h
  simp [prodCommDiffHom_mk] at h1

/-- On `ℤ × ℤ` with coordinate swap, every fixed diagonal element `(a, a)` maps to `0`. -/
theorem antiInvolutionLatticeMk_prodComm_int_diag (a : ℤ) :
    antiInvolutionLatticeMk (AddEquiv.prodComm (M := ℤ) (N := ℤ)) (a, a) = 0 :=
  antiInvolutionLatticeMk_of_fixed (AddEquiv.prodComm (M := ℤ) (N := ℤ)) rfl

end AddEquiv

namespace AddMonoidAlgebra

/-- Concrete separator nonvanishing witness on `antiInvolutionLattice (prodComm ℤ ℤ)`: for
`x = [(1, 0)]`, `single 0 a - single x 1 ≠ 0` over `ℤ`. -/
theorem single_zero_sub_single_prodComm_int_ne_zero (a : ℤ) :
    single (0 : AddEquiv.antiInvolutionLattice (AddEquiv.prodComm (M := ℤ) (N := ℤ))) a -
      single (AddEquiv.antiInvolutionLatticeMk (AddEquiv.prodComm (M := ℤ) (N := ℤ)) (1, 0))
        (1 : ℤ) ≠ 0 := by
  have hx : AddEquiv.antiInvolutionLatticeMk (AddEquiv.prodComm (M := ℤ) (N := ℤ)) (1, 0) ≠ 0 := by
    intro h
    have h1 := congrArg AddEquiv.prodCommDiffHom h
    simp [AddEquiv.prodCommDiffHom_mk] at h1
  exact single_zero_sub_single_ne_zero hx a one_ne_zero

end AddMonoidAlgebra

namespace MulAut

/-- Positive and negative `[Nontrivial]` witness for `MulAut.symSpace` on
`Multiplicative (ℤ × ℤ)` with the coordinate-swap involution. -/
theorem exists_mem_and_not_mem_symSpace_prodComm :
    ∃ (θ : MulAut (Multiplicative (ℤ × ℤ))) (x y : Multiplicative (ℤ × ℤ)),
      (∀ g, θ (θ g) = g) ∧ x ∈ symSpace θ ∧ y ∉ symSpace θ := by
  let θ : MulAut (Multiplicative (ℤ × ℤ)) :=
    (AddEquiv.prodComm (M := ℤ) (N := ℤ)).toMultiplicative
  refine ⟨θ, Multiplicative.ofAdd (1, -1), Multiplicative.ofAdd (1, 1), ?_, ?_, ?_⟩
  · intro g; cases g with | ofAdd p => cases p; rfl
  · rw [mem_symSpace_iff]; rfl
  · rw [mem_symSpace_iff]
    intro h
    have h1 : (1 : ℤ) = -1 := congrArg (fun z : Multiplicative (ℤ × ℤ) ↦ z.toAdd.1) h
    omega

end MulAut
