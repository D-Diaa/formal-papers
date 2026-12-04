module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.DoubleFlag
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.GL2.Subgroups
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Dynamic Levi Conjugacy, Tits Extended Weyl Groups, Refined Bruhat, and Serre Reducibility

This module develops dynamic parabolic and unipotent-conjugated Levi subgroups, Tits's extended
Weyl group $\widetilde{W}$ with its Matsumoto--Tits reduced-word section and rank-one non-splitting,
Kostant parabolic double cosets and refined single-representative Bruhat factorizations, and
Serre's subgroup $G$-complete reducibility (both cocharacter and flag-parabolic) together with the
$\mathrm{GL}_k(V)$ module-semisimplicity theorem and characteristic-$p$ sharpness under standard
Lean axioms.

## Main declarations

- `HopfAlgebra.conjugateLevi`, `HopfAlgebra.unipotent_inf_conjugateLevi`,
  `HopfAlgebra.unipotent_sup_conjugateLevi`,
  `HopfAlgebra.existsUnique_mem_unipotent_mem_conjugateLevi`,
  `HopfAlgebra.conjugateLevi_eq_iff_of_commute_eq_one`,
  `Matrix.GeneralLinearGroup.gl2_conjugateLevi_witness`: unipotent-conjugated dynamic Levi
  complements and injectivity witness on $\mathrm{GL}_2$.
- `RootPairing.TorusTwoTorsion`, `RootPairing.TitsWeylGroup`, `RootPairing.titsCocycle`,
  `RootPairing.titsExtension`, `RootPairing.titsSection`,
  `RootPairing.titsSection_mul_of_length_add`, `RootPairing.typeAOneTitsWeylMulEquiv`,
  `RootPairing.isEmpty_splitting_typeAOneTitsExtension`: Tits's extended Weyl group, short exact
  sequence, Matsumoto--Tits reduced-word section, and rank-one non-splitting.
- `TauCeti.TitsSystem.kostantParabolicDoubleCoset_chain`, `TauCeti.TitsSystem.IsRefinedBruhat`,
  `TauCeti.TitsSystem.IsRefinedBruhat.existsUnique_mul_decomposition`,
  `TauCeti.TitsSystem.IsRefinedBruhat.refinedBruhatEquiv`,
  `Matrix.GeneralLinearGroup.isRefinedBruhat_glTitsSystem`,
  `Matrix.GeneralLinearGroup.glTitsSystemRefinedBruhatEquiv`: Kostant parabolic double cosets and
  refined Bruhat normal form with concrete $\mathrm{GL}_{n+1}(k)$ realization.
- `HopfAlgebra.IsGCompletelyReducible`, `HopfAlgebra.IsGIrreducible`,
  `HopfAlgebra.isGCompletelyReducible_of_parabolic_eq_levi`,
  `LinearMap.GeneralLinearGroup.SubspaceFlag`,
  `LinearMap.GeneralLinearGroup.IsFlagCompletelyReducible`,
  `LinearMap.GeneralLinearGroup.serre_gl_semisimplicity_tfae`,
  `LinearMap.GeneralLinearGroup.isFlagCompletelyReducible_of_finite_neZero_card`,
  `Matrix.GeneralLinearGroup.not_isFlagCompletelyReducible_upperUnitriangular_fin2_zmod`:
  Serre complete reducibility, $\mathrm{GL}_k(V)$ semisimplicity equivalence, Maschke corollary,
  and $U_2(\mathbb{F}_p)$ sharpness witness.
-/

@[expose] public section
open scoped Pointwise
/-! ### 1. Dynamic Parabolic and Unipotent-Conjugated Levi Subgroups -/
namespace HopfAlgebra
section
open TauCeti TauCeti.Cocharacter WithConv
variable {R H : Type*} (A : Type*) [CommSemiring R] [CommSemiring H] [_root_.HopfAlgebra R H]
  [CommSemiring A] [Algebra R A]
/-- The `u`-conjugated Levi subgroup `L(l, u) = u Z_G(l)(A) u⁻¹ ≤ G(A)`. -/
noncomputable def conjugateLevi (l : H →ₐc[R] LaurentPolynomial R)
    (u : WithConv (H →ₐ[R] A)) : Subgroup (WithConv (H →ₐ[R] A)) :=
  (levi A l).map (MulAut.conj u).toMonoidHom
theorem conjugateLevi_def (l : H →ₐc[R] LaurentPolynomial R) (u : WithConv (H →ₐ[R] A)) :
    conjugateLevi A l u = (levi A l).map (MulAut.conj u).toMonoidHom := rfl
variable {A}
@[simp, grind =] theorem mem_conjugateLevi_iff {l : H →ₐc[R] LaurentPolynomial R}
    {u x : WithConv (H →ₐ[R] A)} : x ∈ conjugateLevi A l u ↔ u⁻¹ * x * u ∈ levi A l := by
  rw [conjugateLevi_def, Subgroup.mem_map]
  exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa [MulAut.conj_apply, mul_assoc] using hz,
    fun hx ↦ ⟨u⁻¹ * x * u, hx, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
@[simp, grind =] theorem conjugateLevi_one (l : H →ₐc[R] LaurentPolynomial R) :
    conjugateLevi A l (1 : WithConv (H →ₐ[R] A)) = levi A l := by ext x; simp
theorem conjugateLevi_mul (l : H →ₐc[R] LaurentPolynomial R) (u₁ u₂ : WithConv (H →ₐ[R] A)) :
    conjugateLevi A l (u₁ * u₂) = (conjugateLevi A l u₂).map (MulAut.conj u₁).toMonoidHom := by
  ext x; simp only [mem_conjugateLevi_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  exact ⟨fun hx ↦ ⟨u₁⁻¹ * x * u₁, by simpa [mul_assoc] using hx, by group⟩,
    fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [mul_assoc] using hy⟩
theorem conjugateLevi_le_parabolic {l : H →ₐc[R] LaurentPolynomial R}
    {p : WithConv (H →ₐ[R] A)} (hp : p ∈ parabolic A l) : conjugateLevi A l p ≤ parabolic A l := by
  rintro _ ⟨z, hz, rfl⟩; exact mul_mem (mul_mem hp (levi_le_parabolic hz)) (inv_mem hp)
/-- When `u` is the `A`-image of `g ∈ G(R)`, `L(l, u) = Z_G(g l g⁻¹)(A)`. -/
theorem conjugateLevi_eq_levi_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) : conjugateLevi A l (AlgHom.mapValue (H := H) (Algebra.ofId R A) g) =
      levi A (l.conjCocharacter g) := by
  ext x; rw [mem_conjugateLevi_iff, BialgHom.mem_levi_conjCocharacter_iff]
theorem conjugateLevi_base_eq_levi_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (u : WithConv (H →ₐ[R] R)) : conjugateLevi R l u = levi R (l.conjCocharacter u) := by
  simpa [Algebra.ofId_self, AlgHom.mapValue_id] using
    conjugateLevi_eq_levi_conjCocharacter (A := R) l u
/-- **Semidirect intersection**: for `p ∈ P_G(l)(A)`, `U_G(l)(A) ⊓ L(l, p) = ⊥`. -/
theorem unipotent_inf_conjugateLevi {l : H →ₐc[R] LaurentPolynomial R}
    {p : WithConv (H →ₐ[R] A)} (hp : p ∈ parabolic A l) :
    unipotent A l ⊓ conjugateLevi A l p = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rcases Subgroup.mem_inf.mp hx with ⟨hxu, hxl⟩
  have hc : p⁻¹ * x * (p⁻¹)⁻¹ ∈ unipotent A l := conj_mem_unipotent (inv_mem hp) hxu
  rw [inv_inv] at hc; rw [show x = p * (p⁻¹ * x * p) * p⁻¹ by group,
    eq_one_of_mem_unipotent_of_mem_levi hc (mem_conjugateLevi_iff.mp hxl), mul_one, mul_inv_cancel]
  exact Subgroup.mem_bot.mpr rfl
/-- **Semidirect generation**: for `u ∈ U_G(l)(A)`, `U_G(l)(A) ⊔ L(l, u) = P_G(l)(A)`. -/
theorem unipotent_sup_conjugateLevi {l : H →ₐc[R] LaurentPolynomial R}
    {u : WithConv (H →ₐ[R] A)} (hu : u ∈ unipotent A l) :
    unipotent A l ⊔ conjugateLevi A l u = parabolic A l := by
  refine le_antisymm
    (sup_le unipotent_le_parabolic (conjugateLevi_le_parabolic (unipotent_le_parabolic hu))) ?_
  intro g hg; have hp : u ∈ parabolic A l := unipotent_le_parabolic hu
  obtain ⟨v, hv, z, hz, hvz⟩ := exists_mem_unipotent_mem_levi (mul_mem (mul_mem (inv_mem hp) hg) hp)
  rw [show g = (u * v * u⁻¹) * (u * z * u⁻¹) by
    rw [show g = u * (u⁻¹ * g * u) * u⁻¹ by group, hvz]; group]
  exact mul_mem (Subgroup.mem_sup_left (conj_mem_unipotent hp hv))
    (Subgroup.mem_sup_right (mem_conjugateLevi_iff.mpr
      (by rwa [show u⁻¹ * (u * z * u⁻¹) * u = z by group])))
/-- **Pointwise semidirect factorization**: unique `(v, w) ∈ U_G(l)(A) × L(l, u)`, `g = v * w`. -/
theorem existsUnique_mem_unipotent_mem_conjugateLevi {l : H →ₐc[R] LaurentPolynomial R}
    {u : WithConv (H →ₐ[R] A)} (hu : u ∈ unipotent A l)
    {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) :
    ∃! vw : WithConv (H →ₐ[R] A) × WithConv (H →ₐ[R] A),
      vw.1 ∈ unipotent A l ∧ vw.2 ∈ conjugateLevi A l u ∧ g = vw.1 * vw.2 := by
  have hp : u ∈ parabolic A l := unipotent_le_parabolic hu
  obtain ⟨v₀, hv₀, z₀, hz₀, hvz₀⟩ :=
    exists_mem_unipotent_mem_levi (mul_mem (mul_mem (inv_mem hp) hg) hp)
  refine ⟨(u * v₀ * u⁻¹, u * z₀ * u⁻¹), ⟨conj_mem_unipotent hp hv₀,
    mem_conjugateLevi_iff.mpr (by rwa [show u⁻¹ * (u * z₀ * u⁻¹) * u = z₀ by group]),
    by rw [show g = u * (u⁻¹ * g * u) * u⁻¹ by group, hvz₀]; group⟩,
    fun ⟨v₁, w₁⟩ ⟨hv₁, hw₁, hg₁⟩ ↦ ?_⟩
  have hv₁' : u⁻¹ * v₁ * u ∈ unipotent A l := by simpa using conj_mem_unipotent (inv_mem hp) hv₁
  have hpair := eq_of_unipotent_mul_levi_eq hv₁' hv₀ (mem_conjugateLevi_iff.mp hw₁) hz₀
    (by rw [show (u⁻¹ * v₁ * u) * (u⁻¹ * w₁ * u) = u⁻¹ * (v₁ * w₁) * u by group, ← hg₁, hvz₀])
  exact Prod.ext (by rw [show v₁ = u * (u⁻¹ * v₁ * u) * u⁻¹ by group, hpair.1])
    (by rw [show w₁ = u * (u⁻¹ * w₁ * u) * u⁻¹ by group, hpair.2])
/-- If `u₁, u₂ ∈ U_G(l)(A)` satisfy `L(l, u₁) = L(l, u₂)`, then `u₂⁻¹ * u₁` commutes with `l(t)`. -/
theorem commute_pointsHom_of_conjugateLevi_eq {l : H →ₐc[R] LaurentPolynomial R}
    {u₁ u₂ : WithConv (H →ₐ[R] A)} (hu₁ : u₁ ∈ unipotent A l) (hu₂ : u₂ ∈ unipotent A l)
    (heq : conjugateLevi A l u₁ = conjugateLevi A l u₂) (t : Aˣ) :
    Commute (u₂⁻¹ * u₁) (pointsHom A l t) := by
  set u := u₂⁻¹ * u₁
  have hl_mem : pointsHom A l t ∈ levi A l := by
    rw [mem_levi_iff, conjugate_apply, show constPoint A (pointsHom A l t) =
      pointsHom (LaurentPolynomial A) l (Units.map (IsScalarTower.toAlgHom R A
        (LaurentPolynomial A)).toMonoidHom t) by
      rw [constPoint_apply, ← AlgHom.mapValue_apply, mapValue_pointsHom],
      genericPoint_eq_pointsHom, (pointsHom_commute l _ _).eq, mul_inv_cancel_right]
  have hu₁_mem := mem_conjugateLevi_iff.mpr (by
    rwa [show u₁⁻¹ * (u₁ * pointsHom A l t * u₁⁻¹) * u₁ = pointsHom A l t by group])
  rw [heq, mem_conjugateLevi_iff] at hu₁_mem
  have hu_levi : u * pointsHom A l t * u⁻¹ ∈ levi A l := by
    rwa [← show u₂⁻¹ * (u₁ * pointsHom A l t * u₁⁻¹) * u₂ = u * pointsHom A l t * u⁻¹ by
      simp only [u]; group]
  have h1 := eq_one_of_mem_unipotent_of_mem_levi (by
    have hmul := mul_mem (mul_mem (inv_mem hu₂) hu₁)
      (conj_mem_unipotent (levi_le_parabolic hl_mem) (inv_mem (mul_mem (inv_mem hu₂) hu₁)))
    rwa [show u * (pointsHom A l t * u⁻¹ * (pointsHom A l t)⁻¹) = u * pointsHom A l t * u⁻¹ *
      (pointsHom A l t)⁻¹ by group] at hmul) (mul_mem hu_levi (inv_mem hl_mem))
  rw [Commute, SemiconjBy, show u * pointsHom A l t = (u * pointsHom A l t * u⁻¹ *
    (pointsHom A l t)⁻¹) * (pointsHom A l t * u) by group, h1, one_mul]
/-- Whenever `l(Aˣ)` acts fixed-point-freely on `U_G(l)(A)`, `u ↦ L(l, u)` is injective. -/
theorem conjugateLevi_eq_iff_of_commute_eq_one {l : H →ₐc[R] LaurentPolynomial R}
    (hfree : ∀ v ∈ unipotent A l, (∀ t : Aˣ, Commute v (pointsHom A l t)) → v = 1)
    {u₁ u₂ : WithConv (H →ₐ[R] A)} (hu₁ : u₁ ∈ unipotent A l) (hu₂ : u₂ ∈ unipotent A l) :
    conjugateLevi A l u₁ = conjugateLevi A l u₂ ↔ u₁ = u₂ :=
  ⟨fun heq ↦ (inv_mul_eq_one.mp (hfree (u₂⁻¹ * u₁) (mul_mem (inv_mem hu₂) hu₁)
    (commute_pointsHom_of_conjugateLevi_eq hu₁ hu₂ heq))).symm, fun h ↦ h ▸ rfl⟩
end
end HopfAlgebra
namespace Matrix.GeneralLinearGroup
section GL2DynamicWitness
open TauCeti TauCeti.GeneralLinear TauCeti.GeneralLinear.Dynamic _root_.Matrix _root_.WithConv
/-- **Concrete `GL₂` witness for `conjugateLevi`**: if `∃ t : Rˣ` with `t - 1` regular, then
`u ↦ L(λ, u)` is injective on `U_{GL₂}(λ)(R)` for `λ(t) = diag(t, 1)`. -/
theorem gl2_conjugateLevi_witness {R : Type*} [CommRing R]
    (ht : ∃ t : Rˣ, ∀ x : R, ((t : R) - 1) * x = 0 → x = 0) :
    Set.InjOn (HopfAlgebra.conjugateLevi R (GL2.dynamicCocharacter (R := R)))
      (Cocharacter.unipotent R (GL2.dynamicCocharacter (R := R))) := fun u₁ hu₁ u₂ hu₂ heq ↦
  (HopfAlgebra.conjugateLevi_eq_iff_of_commute_eq_one (l := GL2.dynamicCocharacter (R := R))
    (fun v hv hcomm ↦ by
      obtain ⟨t, ht_reg⟩ := ht; obtain ⟨b, hb⟩ := (mem_dynamicUnipotent_iff v).mp hv
      have hc := congrArg (pointsMulEquiv (R := R) (A := R) 2) (hcomm t)
      rw [map_mul, map_mul, hb, show pointsMulEquiv (R := R) (A := R) 2
          (Cocharacter.pointsHom R (GL2.dynamicCocharacter (R := R)) t) =
          diagGL (weightDiagonalUnits Borel.weights t) by
        rw [GL2.dynamicCocharacter_eq_weightCocharacter, pointsHom_weightCocharacter,
          pointsMulEquiv_weightCocharacterPoints, MulEquiv.apply_symm_apply]] at hc
      have hentry := congrArg (fun g : GL (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R) 0 1) hc
      simp only [Units.val_mul, diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, add_zero, zero_mul, zero_add, Matrix.GeneralLinearGroup.upperRightHom_apply,
        weightDiagonalUnits_apply, show Borel.weights 0 = 1 by simp [Borel.weights],
        show Borel.weights 1 = 0 by simp [Borel.weights], zpow_one, zpow_zero, Units.val_one]
        at hentry
      rw [show (!![(1 : R), b; 0, 1] : Matrix (Fin 2) (Fin 2) R) 0 1 = b from rfl] at hentry
      apply (pointsMulEquiv (R := R) (A := R) 2).injective
      rw [hb, ht_reg b (by linear_combination -hentry), map_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom])
    hu₁ hu₂).mp heq
end GL2DynamicWitness
end Matrix.GeneralLinearGroup
/-! ### 2. Tits's Extended Weyl Group and the Matsumoto–Tits Section -/
namespace RootPairing
/-- The elementary abelian `2`-group `T₂ = Hom_ℤ(M, ZMod 2)` of `2`-torsion torus points. -/
abbrev TorusTwoTorsion (M : Type*) [AddCommGroup M] : Type _ := M →+ ZMod 2
section TitsExtendedWeylGroup
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
/-- Contragredient `W`-action on `T₂ = (M →+ ZMod 2)`: `(w • t)(x) = t(w⁻¹ • x)`. -/
@[instance_reducible] noncomputable def torusTwoTorsionDistribMulAction :
    DistribMulAction P.weylGroup (TorusTwoTorsion M) where
  smul w t := t.comp (DistribSMul.toAddMonoidHom M w⁻¹)
  one_smul t := by ext x; change t ((1 : P.weylGroup)⁻¹ • x) = t x; simp
  mul_smul w₁ w₂ t := by
    ext x; change t ((w₁ * w₂)⁻¹ • x) = t (w₂⁻¹ • (w₁⁻¹ • x)); rw [_root_.mul_inv_rev, mul_smul]
  smul_zero _ := by ext; rfl
  smul_add _ _ _ := by ext; rfl
attribute [local instance] torusTwoTorsionDistribMulAction
@[simp, grind =] theorem torusTwoTorsion_smul_apply (w : P.weylGroup) (t : TorusTwoTorsion M)
    (x : M) : (w • t) x = t (w⁻¹ • x) := rfl
/-- The `2`-torsion coroot involution `α_i^∨(-1) ∈ T₂ = (M →+ ZMod 2)`. -/
def corootTwoTorsion (ε : R →+ ZMod 2) (i : ι) : TorusTwoTorsion M :=
  ε.comp (P.coroot' i).toAddMonoidHom
@[simp, grind =] theorem corootTwoTorsion_apply (ε : R →+ ZMod 2) (i : ι) (x : M) :
    P.corootTwoTorsion ε i x = ε (P.coroot' i x) := rfl
@[simp, grind =] theorem torusTwoTorsion_add_self (t : TorusTwoTorsion M) : t + t = 0 := by
  ext x; exact (by decide : ∀ z : ZMod 2, z + z = 0) _
@[simp, grind =] theorem torusTwoTorsion_neg (t : TorusTwoTorsion M) : -t = t := by
  ext x; exact (by decide : ∀ z : ZMod 2, -z = z) _
theorem corootTwoTorsion_add_self (ε : R →+ ZMod 2) (i : ι) :
    P.corootTwoTorsion ε i + P.corootTwoTorsion ε i = 0 := torusTwoTorsion_add_self _
theorem corootTwoTorsion_neg (ε : R →+ ZMod 2) (i : ι) :
    let _ := P.indexNeg; P.corootTwoTorsion ε (-i) = P.corootTwoTorsion ε i := by
  let _ := P.indexNeg; ext x; rw [corootTwoTorsion_apply, corootTwoTorsion_apply, P.indexNeg_neg,
    P.coroot'_reflectionPerm_self, LinearMap.neg_apply, map_neg]
  exact (by decide : ∀ z : ZMod 2, -z = z) _
@[simp, grind =] theorem smul_corootTwoTorsion (ε : R →+ ZMod 2) (w : P.weylGroup) (i : ι) :
    w • P.corootTwoTorsion ε i = P.corootTwoTorsion ε (P.weylGroupToPerm w i) := by
  ext x; rw [torusTwoTorsion_smul_apply, corootTwoTorsion_apply, corootTwoTorsion_apply]
  have h := P.coroot'_weylGroupToPerm_smul w i (w⁻¹ • x); rw [smul_inv_smul] at h; rw [h]
/-- **Tits's extended Weyl group** `W̃` attached to `(P, b, ε)`. -/
@[ext] structure TitsWeylGroup [Finite ι] [CharZero R] (b : P.Base) (ε : R →+ ZMod 2) where
  /-- Elementary abelian `2`-torsion torus component in `T₂`. -/
  torus : TorusTwoTorsion M
  /-- Underlying Weyl group element in `W`. -/
  weyl : P.weylGroup
section CocycleAndGroup
variable [Finite ι] [CharZero R] (b : P.Base) (ε : R →+ ZMod 2)
private noncomputable def isPosZMod2 (i : ι) : ZMod 2 := by
  classical exact if b.IsPos i then 1 else 0
omit [Finite ι] in private lemma isPosZMod2_neg (i : ι) :
    let _ := P.indexNeg; isPosZMod2 P b (-i) = 1 + isPosZMod2 P b i := by
  classical
  let _ := P.indexNeg; simp only [isPosZMod2]
  by_cases h : b.IsPos i
  · simp only [h, show ¬ b.IsPos (-i) by rwa [Base.IsPos.neg_iff_not, not_not], ↓reduceIte]; decide
  · simp only [h, show b.IsPos (-i) by rwa [Base.IsPos.neg_iff_not], ↓reduceIte]; decide
private lemma val_add_smul_torusTwoTorsion (z₁ z₂ : ZMod 2) (t : TorusTwoTorsion M) :
    (z₁ + z₂).val • t = z₁.val • t + z₂.val • t := by
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) z₁ with rfl | rfl <;>
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) z₂ with rfl | rfl <;>
    simp [show ((1 : ZMod 2) + 1).val = 0 by decide]
include b in omit [Finite ι] in
private lemma sum_univ_corootTwoTorsion_of_symm [Fintype ι] (f : ι → ZMod 2)
    (hf : let _ := P.indexNeg; ∀ β, f (-β) = f β) :
    ∑ β : ι, (f β).val • P.corootTwoTorsion ε β = 0 := by
  let _ := P.indexNeg
  rw [Finset.sum_congr rfl fun β _ ↦ show (f β).val • P.corootTwoTorsion ε β =
      (isPosZMod2 P b β * f β).val • P.corootTwoTorsion ε β +
        (isPosZMod2 P b (-β) * f (-β)).val • P.corootTwoTorsion ε (-β) by
      rw [hf β, P.corootTwoTorsion_neg ε β, ← val_add_smul_torusTwoTorsion, ← add_mul,
        isPosZMod2_neg P b β, (by decide : ∀ p : ZMod 2, p + (1 + p) = 1) _, one_mul],
    Finset.sum_add_distrib, show (∑ x : ι, (isPosZMod2 P b (-x) * f (-x)).val •
      P.corootTwoTorsion ε (-x)) = ∑ x : ι, (isPosZMod2 P b x * f x).val •
      P.corootTwoTorsion ε x from Fintype.sum_equiv (Equiv.neg ι) _ _ fun _ ↦ rfl,
    torusTwoTorsion_add_self]
/-- The **Tits–Demazure positive-root inversion `2`-cocycle** `c : W × W → T₂`. -/
noncomputable def titsCocycle (w₁ w₂ : P.weylGroup) : TorusTwoTorsion M := by
  classical
  exact ∑ β ∈ (TauCeti.posRootsFinset P b).filter (fun β ↦
      ¬ b.IsPos (P.weylGroupToPerm w₁⁻¹ β) ∧ b.IsPos (P.weylGroupToPerm (w₁ * w₂)⁻¹ β)),
    P.corootTwoTorsion ε β
theorem titsCocycle_def [DecidablePred b.IsPos] (w₁ w₂ : P.weylGroup) :
    P.titsCocycle b ε w₁ w₂ = ∑ β ∈ (TauCeti.posRootsFinset P b).filter (fun β ↦
      ¬ b.IsPos (P.weylGroupToPerm w₁⁻¹ β) ∧ b.IsPos (P.weylGroupToPerm (w₁ * w₂)⁻¹ β)),
      P.corootTwoTorsion ε β := by unfold titsCocycle; congr 1; ext; simp
@[simp, grind =] theorem titsCocycle_one_left (w : P.weylGroup) : P.titsCocycle b ε 1 w = 0 := by
  classical
  unfold titsCocycle; refine Finset.sum_eq_zero fun β hβ ↦ ?_
  rw [Finset.mem_filter, TauCeti.mem_posRootsFinset, TauCeti.mem_posRoots] at hβ; simp [hβ.1] at hβ
@[simp, grind =] theorem titsCocycle_one_right (w : P.weylGroup) : P.titsCocycle b ε w 1 = 0 := by
  classical
  unfold titsCocycle; refine Finset.sum_eq_zero fun β hβ ↦ ?_
  rw [Finset.mem_filter, mul_one] at hβ; exact absurd hβ.2.2 hβ.2.1
private theorem titsCocycle_eq_univ_sum (w₁ w₂ : P.weylGroup) :
    let _ : Fintype ι := Fintype.ofFinite ι; P.titsCocycle b ε w₁ w₂ =
      ∑ γ : ι, (isPosZMod2 P b γ * (1 + isPosZMod2 P b (P.weylGroupToPerm w₁⁻¹ γ)) *
        isPosZMod2 P b (P.weylGroupToPerm (w₁ * w₂)⁻¹ γ)).val • P.corootTwoTorsion ε γ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  unfold titsCocycle; rw [TauCeti.posRootsFinset_eq_filter, Finset.filter_filter]
  rw [Finset.sum_congr rfl fun β hβ ↦ ?_]
  · refine Finset.sum_subset (Finset.subset_univ _) fun γ _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    by_cases hγ : b.IsPos γ
    · by_cases hw : b.IsPos (P.weylGroupToPerm w₁⁻¹ γ)
      · simp only [isPosZMod2, hγ, hw, ↓reduceIte,
          (by decide : (1 : ZMod 2) + 1 = 0), mul_zero, zero_mul, ZMod.val_zero, zero_smul]
      · simp only [isPosZMod2, hγ, hw, show ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂)⁻¹ γ) from
          fun h3 ↦ hnot ⟨hγ, hw, h3⟩, ↓reduceIte, mul_zero, ZMod.val_zero, zero_smul]
    · simp [isPosZMod2, hγ]
  · rcases (Finset.mem_filter.mp hβ).2 with ⟨a, b', c⟩
    rw [show isPosZMod2 P b β * (1 + isPosZMod2 P b (P.weylGroupToPerm w₁⁻¹ β)) *
      isPosZMod2 P b (P.weylGroupToPerm (w₁ * w₂)⁻¹ β) = 1 by
        simp only [isPosZMod2, a, b', c, ↓reduceIte]; decide, ZMod.val_one, one_smul]
/-- **The `2`-cocycle identity** for `RootPairing.titsCocycle`. -/
theorem titsCocycle_cocycle (w₁ w₂ w₃ : P.weylGroup) :
    w₁ • P.titsCocycle b ε w₂ w₃ + P.titsCocycle b ε w₁ (w₂ * w₃) =
      P.titsCocycle b ε w₁ w₂ + P.titsCocycle b ε (w₁ * w₂) w₃ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [titsCocycle_eq_univ_sum, titsCocycle_eq_univ_sum, titsCocycle_eq_univ_sum,
    titsCocycle_eq_univ_sum, Finset.smul_sum,
    show ∑ γ : ι, w₁ • ((isPosZMod2 P b γ * (1 + isPosZMod2 P b (P.weylGroupToPerm w₂⁻¹ γ)) *
        isPosZMod2 P b (P.weylGroupToPerm (w₂ * w₃)⁻¹ γ)).val • P.corootTwoTorsion ε γ) =
      ∑ β : ι, (isPosZMod2 P b (P.weylGroupToPerm w₁⁻¹ β) *
        (1 + isPosZMod2 P b (P.weylGroupToPerm (w₁ * w₂)⁻¹ β)) *
        isPosZMod2 P b (P.weylGroupToPerm (w₁ * w₂ * w₃)⁻¹ β)).val • P.corootTwoTorsion ε β by
      refine Fintype.sum_equiv (P.weylGroupToPerm w₁) _ _ fun γ ↦ ?_
      have hsmul_n : ∀ (n : ℕ) (t : TorusTwoTorsion M), w₁ • (n • t) = n • (w₁ • t) := fun n t ↦ by
        induction n with | zero => simp | succ k ih => rw [succ_nsmul, smul_add, ih, succ_nsmul]
      have h1 : P.weylGroupToPerm w₁⁻¹ (P.weylGroupToPerm w₁ γ) = γ := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
      rw [hsmul_n, P.smul_corootTwoTorsion, h1,
        show P.weylGroupToPerm (w₁ * w₂)⁻¹ (P.weylGroupToPerm w₁ γ) = P.weylGroupToPerm w₂⁻¹ γ by
          rw [_root_.mul_inv_rev, map_mul, Equiv.Perm.mul_apply, h1],
        show P.weylGroupToPerm (w₁ * w₂ * w₃)⁻¹ (P.weylGroupToPerm w₁ γ) =
            P.weylGroupToPerm (w₂ * w₃)⁻¹ γ by
          rw [← Equiv.Perm.mul_apply, ← map_mul,
            show (w₁ * w₂ * w₃)⁻¹ * w₁ = (w₂ * w₃)⁻¹ by group]],
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; simp_rw [← val_add_smul_torusTwoTorsion]
  let lhsC : ι → ZMod 2 := fun β ↦ isPosZMod2 P b (P.weylGroupToPerm w₁⁻¹ β) *
      (1 + isPosZMod2 P b (P.weylGroupToPerm (w₁ * w₂)⁻¹ β)) *
      isPosZMod2 P b (P.weylGroupToPerm (w₁ * w₂ * w₃)⁻¹ β) + isPosZMod2 P b β *
      (1 + isPosZMod2 P b (P.weylGroupToPerm w₁⁻¹ β)) *
      isPosZMod2 P b (P.weylGroupToPerm (w₁ * (w₂ * w₃))⁻¹ β)
  let rhsC : ι → ZMod 2 := fun β ↦ isPosZMod2 P b β *
      (1 + isPosZMod2 P b (P.weylGroupToPerm w₁⁻¹ β)) *
      isPosZMod2 P b (P.weylGroupToPerm (w₁ * w₂)⁻¹ β) + isPosZMod2 P b β *
      (1 + isPosZMod2 P b (P.weylGroupToPerm (w₁ * w₂)⁻¹ β)) *
      isPosZMod2 P b (P.weylGroupToPerm (w₁ * w₂ * w₃)⁻¹ β)
  let _ := P.indexNeg
  have hsplit : (∑ β : ι, (lhsC β).val • P.corootTwoTorsion ε β) +
      ∑ β : ι, (rhsC β).val • P.corootTwoTorsion ε β = 0 := by
    rw [← Finset.sum_add_distrib]; simpa only [Pi.add_apply, val_add_smul_torusTwoTorsion] using
      sum_univ_corootTwoTorsion_of_symm P b ε (lhsC + rhsC) fun β ↦ by
        simp only [Pi.add_apply, lhsC, rhsC]; rw [← mul_assoc w₁ w₂ w₃, P.weylGroupToPerm_neg,
          P.weylGroupToPerm_neg, P.weylGroupToPerm_neg, isPosZMod2_neg P b β,
          isPosZMod2_neg P b (P.weylGroupToPerm w₁⁻¹ β),
          isPosZMod2_neg P b (P.weylGroupToPerm (w₁ * w₂)⁻¹ β),
          isPosZMod2_neg P b (P.weylGroupToPerm (w₁ * w₂ * w₃)⁻¹ β)]
        exact (by decide : ∀ p₀ p₁ p₂ p₃ : ZMod 2, (1 + p₁) * (1 + (1 + p₂)) * (1 + p₃) +
          (1 + p₀) * (1 + (1 + p₁)) * (1 + p₃) + ((1 + p₀) * (1 + (1 + p₁)) * (1 + p₂) +
          (1 + p₀) * (1 + (1 + p₂)) * (1 + p₃)) = p₁ * (1 + p₂) * p₃ + p₀ * (1 + p₁) * p₃ +
          (p₀ * (1 + p₁) * p₂ + p₀ * (1 + p₂) * p₃)) _ _ _ _
  change ∑ β : ι, (lhsC β).val • P.corootTwoTorsion ε β =
    ∑ β : ι, (rhsC β).val • P.corootTwoTorsion ε β
  rw [← add_zero (∑ β : ι, (lhsC β).val • P.corootTwoTorsion ε β),
    ← torusTwoTorsion_add_self (∑ β : ι, (rhsC β).val • P.corootTwoTorsion ε β),
    ← add_assoc, hsplit, zero_add]
namespace TitsWeylGroup
noncomputable instance : One (TitsWeylGroup P b ε) := ⟨⟨0, 1⟩⟩
noncomputable instance : Mul (TitsWeylGroup P b ε) :=
  ⟨fun x y ↦ ⟨x.torus + x.weyl • y.torus + P.titsCocycle b ε x.weyl y.weyl, x.weyl * y.weyl⟩⟩
noncomputable instance : Inv (TitsWeylGroup P b ε) :=
  ⟨fun x ↦ ⟨x.weyl⁻¹ • (x.torus + P.titsCocycle b ε x.weyl x.weyl⁻¹), x.weyl⁻¹⟩⟩
@[simp, grind =] theorem one_torus : (1 : TitsWeylGroup P b ε).torus = 0 := rfl
@[simp, grind =] theorem one_weyl : (1 : TitsWeylGroup P b ε).weyl = 1 := rfl
@[simp, grind =] theorem mul_torus (x y : TitsWeylGroup P b ε) :
    (x * y).torus = x.torus + x.weyl • y.torus + P.titsCocycle b ε x.weyl y.weyl := rfl
@[simp, grind =] theorem mul_weyl (x y : TitsWeylGroup P b ε) :
    (x * y).weyl = x.weyl * y.weyl := rfl
@[simp, grind =] theorem inv_torus (x : TitsWeylGroup P b ε) :
    x⁻¹.torus = x.weyl⁻¹ • (x.torus + P.titsCocycle b ε x.weyl x.weyl⁻¹) := rfl
@[simp, grind =] theorem inv_weyl (x : TitsWeylGroup P b ε) : x⁻¹.weyl = x.weyl⁻¹ := rfl
noncomputable instance : Group (TitsWeylGroup P b ε) where
  mul_assoc x y z := by
    ext : 1
    · simp only [mul_torus, mul_weyl, smul_add, mul_smul]
      rw [show x.torus + x.weyl • y.torus + P.titsCocycle b ε x.weyl y.weyl +
          x.weyl • y.weyl • z.torus + P.titsCocycle b ε (x.weyl * y.weyl) z.weyl =
        x.torus + x.weyl • y.torus + x.weyl • y.weyl • z.torus +
          (P.titsCocycle b ε x.weyl y.weyl + P.titsCocycle b ε (x.weyl * y.weyl) z.weyl) by abel,
        ← P.titsCocycle_cocycle b ε x.weyl y.weyl z.weyl]; abel
    · exact mul_assoc x.weyl y.weyl z.weyl
  one_mul x := by ext : 1 <;> simp
  mul_one x := by ext : 1 <;> simp
  inv_mul_cancel x := by
    ext : 1
    · simp only [mul_torus, inv_torus, inv_weyl, one_torus]
      have hc := P.titsCocycle_cocycle b ε x.weyl⁻¹ x.weyl x.weyl⁻¹
      rw [inv_mul_cancel, P.titsCocycle_one_left, mul_inv_cancel, P.titsCocycle_one_right,
        add_zero, add_zero] at hc
      rw [smul_add, hc, show x.weyl⁻¹ • x.torus + P.titsCocycle b ε x.weyl⁻¹ x.weyl +
          x.weyl⁻¹ • x.torus + P.titsCocycle b ε x.weyl⁻¹ x.weyl = (x.weyl⁻¹ • x.torus +
          x.weyl⁻¹ • x.torus) + (P.titsCocycle b ε x.weyl⁻¹ x.weyl + P.titsCocycle b ε
          x.weyl⁻¹ x.weyl) by abel, torusTwoTorsion_add_self, torusTwoTorsion_add_self, add_zero]
    · exact inv_mul_cancel x.weyl
end TitsWeylGroup
end CocycleAndGroup
end TitsExtendedWeylGroup
section TitsExtendedWeylMaps
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R]
  (b : P.Base) (ε : R →+ ZMod 2)
attribute [local instance] torusTwoTorsionDistribMulAction
/-- Canonical normal inclusion `ι : Multiplicative T₂ →* W̃`, `t ↦ (t, 1)`. -/
noncomputable def titsTorusIncl : Multiplicative (TorusTwoTorsion M) →* TitsWeylGroup P b ε where
  toFun t := ⟨Multiplicative.toAdd t, 1⟩; map_one' := rfl; map_mul' _ _ := by ext : 1 <;> simp
/-- Canonical projection `π : W̃ →* W`, `(t, w) ↦ w`. -/
noncomputable def titsProj : TitsWeylGroup P b ε →* P.weylGroup where
  toFun x := x.weyl; map_one' := rfl; map_mul' _ _ := rfl
@[simp, grind =] theorem titsTorusIncl_torus (t : Multiplicative (TorusTwoTorsion M)) :
    (P.titsTorusIncl b ε t).torus = Multiplicative.toAdd t := rfl
@[simp, grind =] theorem titsTorusIncl_weyl (t : Multiplicative (TorusTwoTorsion M)) :
    (P.titsTorusIncl b ε t).weyl = 1 := rfl
@[simp, grind =] theorem titsProj_apply (x : TitsWeylGroup P b ε) : P.titsProj b ε x = x.weyl := rfl
theorem titsTorusIncl_injective : Function.Injective (P.titsTorusIncl b ε) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (congrArg TitsWeylGroup.torus h)
theorem titsProj_surjective : Function.Surjective (P.titsProj b ε) := fun w ↦ ⟨⟨0, w⟩, rfl⟩
theorem range_titsTorusIncl_eq_ker_titsProj :
    (P.titsTorusIncl b ε).range = (P.titsProj b ε).ker := by
  ext x; rw [MonoidHom.mem_range, MonoidHom.mem_ker, titsProj_apply]
  exact ⟨fun ⟨_, ht⟩ ↦ ht ▸ rfl, fun hx ↦ ⟨Multiplicative.ofAdd x.torus, by ext : 1 <;> simp [hx]⟩⟩
/-- Bundled short exact sequence `1 → Multiplicative T₂ → W̃ → W → 1`. -/
noncomputable def titsExtension :
    GroupExtension (Multiplicative (TorusTwoTorsion M)) (TitsWeylGroup P b ε) P.weylGroup :=
  ⟨P.titsTorusIncl b ε, P.titsProj b ε, P.titsTorusIncl_injective b ε,
    P.range_titsTorusIncl_eq_ker_titsProj b ε, P.titsProj_surjective b ε⟩
/-- The **Matsumoto–Tits canonical set-theoretic section** `q : W → W̃`, `w ↦ (0, w)`. -/
def titsSection (w : P.weylGroup) : TitsWeylGroup P b ε := ⟨0, w⟩
/-- The Tits lift `n_i = q(s_i) ∈ W̃` of a simple reflection `i ∈ b.support`. -/
def titsGen (i : b.support) : TitsWeylGroup P b ε := P.titsSection b ε (weylGroup.ofIdx P i.1)
@[simp, grind =] theorem titsSection_torus (w : P.weylGroup) :
    (P.titsSection b ε w).torus = 0 := rfl
@[simp, grind =] theorem titsSection_weyl (w : P.weylGroup) : (P.titsSection b ε w).weyl = w := rfl
@[simp, grind =] theorem titsProj_titsSection (w : P.weylGroup) :
    P.titsProj b ε (P.titsSection b ε w) = w := rfl
@[simp, grind =] theorem titsSection_one : P.titsSection b ε 1 = 1 := rfl
@[simp, grind =] theorem titsSection_conj_titsTorusIncl (w : P.weylGroup)
    (t : Multiplicative (TorusTwoTorsion M)) :
    P.titsSection b ε w * P.titsTorusIncl b ε t * (P.titsSection b ε w)⁻¹ =
      P.titsTorusIncl b ε (Multiplicative.ofAdd (w • Multiplicative.toAdd t)) := by
  ext : 1 <;> [skip; simp]
  simp only [TitsWeylGroup.mul_torus, TitsWeylGroup.mul_weyl, TitsWeylGroup.inv_torus,
    TitsWeylGroup.inv_weyl, titsSection_torus, titsSection_weyl, titsTorusIncl_torus,
    titsTorusIncl_weyl, zero_add, P.titsCocycle_one_right, add_zero, mul_one, smul_inv_smul]
  rw [add_assoc, torusTwoTorsion_add_self, add_zero]; rfl
@[simp, grind =] theorem titsGen_conj_titsTorusIncl (i : b.support)
    (t : Multiplicative (TorusTwoTorsion M)) :
    P.titsGen b ε i * P.titsTorusIncl b ε t * (P.titsGen b ε i)⁻¹ =
      P.titsTorusIncl b ε (Multiplicative.ofAdd (weylGroup.ofIdx P i.1 • Multiplicative.toAdd t)) :=
  P.titsSection_conj_titsTorusIncl b ε _ t
section ReducedCrystallographic
variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
/-- **Square relation for Tits generators**: `n_i ^ 2 = ι(α_i^∨(-1))`. -/
@[simp, grind =] theorem titsGen_sq (i : b.support) : P.titsGen b ε i ^ 2 =
    P.titsTorusIncl b ε (Multiplicative.ofAdd (P.corootTwoTorsion ε i.1)) := by
  classical
  rw [sq]; ext : 1 <;> [skip; simp [titsGen]]
  simp only [titsGen, TitsWeylGroup.mul_torus, titsSection_torus, titsSection_weyl,
    smul_zero, add_zero, titsTorusIncl_torus]; unfold titsCocycle
  rw [show (TauCeti.posRootsFinset P b).filter (fun β ↦
      ¬ b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P i.1)⁻¹ β) ∧
        b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P i.1 * weylGroup.ofIdx P i.1)⁻¹ β)) = {i.1}
    by ext β; rw [Finset.mem_filter, TauCeti.mem_posRootsFinset, TauCeti.mem_posRoots,
         weylGroup.ofIdx_inv_eq, weylGroup.ofIdx_mul_self, inv_one, map_one,
         Equiv.Perm.one_apply, Finset.mem_singleton]
       have hinv : (b.IsPos β ∧ ¬ b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P i.1) β)) ↔
           β = i.1 := by
         rw [← TauCeti.mem_inversions P b, TauCeti.inversions_ofIdx P b i.2, Set.mem_singleton_iff]
       exact ⟨fun ⟨hp, hn, _⟩ ↦ hinv.mp ⟨hp, hn⟩, fun h ↦ by
         subst h; exact ⟨b.isPos_of_mem_support i.2, (hinv.mpr rfl).2,
           b.isPos_of_mem_support i.2⟩⟩,
    Finset.sum_singleton, zero_add]; rfl
/-- Whenever `ℓ(w₁ * w₂) = ℓ(w₁) + ℓ(w₂)`, `titsCocycle P b ε w₁ w₂ = 0`. -/
theorem titsCocycle_eq_zero_of_length_add {w₁ w₂ : P.weylGroup}
    (hlen : (TauCeti.weylCoxeterSystem P b).length (w₁ * w₂) =
      (TauCeti.weylCoxeterSystem P b).length w₁ + (TauCeti.weylCoxeterSystem P b).length w₂) :
    P.titsCocycle b ε w₁ w₂ = 0 := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [TauCeti.length_weylCoxeterSystem_eq, TauCeti.length_weylCoxeterSystem_eq,
    TauCeti.length_weylCoxeterSystem_eq, ← TauCeti.ncard_inversions_inv P b (w₁ * w₂),
    ← TauCeti.ncard_inversions_inv P b w₁, ← TauCeti.ncard_inversions_inv P b w₂,
    ← TauCeti.card_inversionsFinset, ← TauCeti.card_inversionsFinset,
    ← TauCeti.card_inversionsFinset] at hlen
  let S := (TauCeti.posRootsFinset P b).filter (fun β ↦
    ¬ b.IsPos (P.weylGroupToPerm w₁⁻¹ β) ∧ b.IsPos (P.weylGroupToPerm (w₁ * w₂)⁻¹ β))
  let A₁ := (TauCeti.posRootsFinset P b).filter (fun β ↦
    ¬ b.IsPos (P.weylGroupToPerm w₁⁻¹ β) ∧ ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂)⁻¹ β))
  let A₂ := (TauCeti.posRootsFinset P b).filter (fun β ↦
    b.IsPos (P.weylGroupToPerm w₁⁻¹ β) ∧ ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂)⁻¹ β))
  have hc₁ : (TauCeti.inversionsFinset P b w₁⁻¹).card = A₁.card + S.card := by
    rw [show TauCeti.inversionsFinset P b w₁⁻¹ = A₁ ∪ S by
      ext β; simp [A₁, S, TauCeti.mem_inversionsFinset, TauCeti.mem_inversions,
        TauCeti.mem_posRootsFinset, TauCeti.mem_posRoots]; tauto, Finset.card_union_of_disjoint
      (by rw [Finset.disjoint_filter]; intro _ _ h₁ h₂; exact h₁.2 h₂.2)]
  have hc_prod : (TauCeti.inversionsFinset P b (w₁ * w₂)⁻¹).card = A₁.card + A₂.card := by
    rw [show TauCeti.inversionsFinset P b (w₁ * w₂)⁻¹ = A₁ ∪ A₂ by
      ext β; simp [A₁, A₂, TauCeti.mem_inversionsFinset, TauCeti.mem_inversions,
        TauCeti.mem_posRootsFinset, TauCeti.mem_posRoots]; tauto, Finset.card_union_of_disjoint
      (by rw [Finset.disjoint_filter]; intro _ _ h₁ h₂; exact h₁.1 h₂.1)]
  have hcard_A₂ : A₂.card ≤ (TauCeti.inversionsFinset P b w₂⁻¹).card := by
    refine Finset.card_le_card_of_injOn (P.weylGroupToPerm w₁⁻¹) (fun β hβ ↦ ?_)
      (fun _ _ _ _ h ↦ (P.weylGroupToPerm w₁⁻¹).injective h)
    rw [Finset.mem_coe, Finset.mem_filter] at hβ
    rw [Finset.mem_coe, TauCeti.mem_inversionsFinset, TauCeti.mem_inversions]
    exact ⟨hβ.2.1, (by rw [_root_.mul_inv_rev, map_mul, Equiv.Perm.mul_apply] :
      P.weylGroupToPerm w₂⁻¹ (P.weylGroupToPerm w₁⁻¹ β) = P.weylGroupToPerm (w₁ * w₂)⁻¹ β) ▸ hβ.2.2⟩
  have hS0 : S.card = 0 := by omega
  rw [Finset.card_eq_zero] at hS0; unfold titsCocycle
  change ∑ β ∈ S, P.corootTwoTorsion ε β = 0; rw [hS0, Finset.sum_empty]
/-- **Length-additive multiplicativity of `titsSection`**. -/
theorem titsSection_mul_of_length_add {w₁ w₂ : P.weylGroup}
    (hlen : (TauCeti.weylCoxeterSystem P b).length (w₁ * w₂) =
      (TauCeti.weylCoxeterSystem P b).length w₁ + (TauCeti.weylCoxeterSystem P b).length w₂) :
    P.titsSection b ε (w₁ * w₂) = P.titsSection b ε w₁ * P.titsSection b ε w₂ := by
  ext : 1 <;> [simp [P.titsCocycle_eq_zero_of_length_add b ε hlen]; rfl]
/-- On any reduced word `ω`, `titsSection` agrees with the product of `titsGen`. -/
theorem titsSection_wordProd_of_isReduced {ω : List b.support}
    (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω) :
    P.titsSection b ε ((TauCeti.weylCoxeterSystem P b).wordProd ω) =
      (ω.map (P.titsGen b ε)).prod := by
  induction ω with
  | nil => simp [titsSection_one]
  | cons i u ih =>
    have hu : (TauCeti.weylCoxeterSystem P b).IsReduced u := by simpa using hω.drop 1
    rw [CoxeterSystem.wordProd_cons, P.titsSection_mul_of_length_add b ε (by
        rw [← CoxeterSystem.wordProd_cons, hω.eq, hu.eq, CoxeterSystem.length_simple,
          List.length_cons, add_comm]), List.map_cons, List.prod_cons, ← ih hu]
    congr 1; simp [titsGen]
/-- **Coxeter braid relations in `W̃`**: `n_i = q(s_i)` satisfy all braid relations on the nose. -/
theorem prod_map_titsGen_braidWord (i j : b.support) :
    ((CoxeterSystem.braidWord (TauCeti.coxeterMatrixOfBase P b) i j).map (P.titsGen b ε)).prod =
      ((CoxeterSystem.braidWord (TauCeti.coxeterMatrixOfBase P b) j i).map
        (P.titsGen b ε)).prod := by
  let cs := TauCeti.weylCoxeterSystem P b
  rw [← P.titsSection_wordProd_of_isReduced b ε (cs.isReduced_braidWord i j),
    ← P.titsSection_wordProd_of_isReduced b ε (cs.isReduced_braidWord j i),
    cs.wordProd_braidWord_eq]
/-- **Matsumoto uniqueness of `titsSection`**. -/
theorem titsSection_unique {F : P.weylGroup → TitsWeylGroup P b ε}
    (hF : ∀ ω : List b.support, (TauCeti.weylCoxeterSystem P b).IsReduced ω →
      F ((TauCeti.weylCoxeterSystem P b).wordProd ω) = (ω.map (P.titsGen b ε)).prod) :
    F = P.titsSection b ε :=
  (TauCeti.existsUnique_reducedWordLift (TauCeti.weylCoxeterSystem P b) (P.titsGen b ε)
    (P.prod_map_titsGen_braidWord b ε)).unique hF
    (fun _ hω ↦ P.titsSection_wordProd_of_isReduced b ε hω)
end ReducedCrystallographic
end TitsExtendedWeylMaps
end RootPairing
end
public section
namespace RootPairing
section RankOneWitness
private abbrev a1Datum := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
private abbrev a1Base := TauCeti.DynkinType.typeASimplyConnectedBase 1
private abbrev a1Eps : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
private lemma a1_isReduced : a1Datum.IsReduced :=
  TauCeti.DynkinType.isReduced_typeASimplyConnectedRootDatum 1
attribute [local instance] a1_isReduced torusTwoTorsionDistribMulAction
private noncomputable def a1Simple : a1Base.support := ⟨TauCeti.DynkinType.typeASimpleIndex 1 0,
  TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mpr (by simp)⟩
private lemma a1_weylGroup_eq_one_or_ofIdx (w : a1Datum.weylGroup) :
    w = 1 ∨ w = weylGroup.ofIdx a1Datum a1Simple.1 := by
  by_cases hw : w = 1; · exact Or.inl hw
  right
  have hpos : TauCeti.posRoots a1Datum a1Base = {a1Simple.1} := (Set.eq_of_subset_of_ncard_le
    (Set.singleton_subset_iff.mpr (TauCeti.support_subset_posRoots a1Datum a1Base a1Simple.2))
    (by rw [TauCeti.DynkinType.ncard_posRoots_typeASimplyConnectedRootDatum,
      Set.ncard_singleton]; decide)).symm
  have hsub := TauCeti.inversions_subset_posRoots a1Datum a1Base w
  rw [hpos, Set.subset_singleton_iff_eq] at hsub
  rcases hsub with hemp | hsing
  · exact absurd (TauCeti.eq_one_of_inversions_eq_empty hemp) hw
  · have hmul : TauCeti.inversions a1Datum a1Base (w * weylGroup.ofIdx a1Datum a1Simple.1) = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by
        have hdrop := TauCeti.ncard_inversions_mul_ofIdx_of_mem a1Datum w a1Base a1Simple.2
          (hsing ▸ Set.mem_singleton _)
        rw [hsing, Set.ncard_singleton] at hdrop; omega)
    let s₀ := weylGroup.ofIdx a1Datum a1Simple.1
    rw [← mul_one w, ← weylGroup.ofIdx_mul_self a1Datum a1Simple.1, ← mul_assoc,
      TauCeti.eq_one_of_inversions_eq_empty hmul, one_mul s₀]
private lemma a1_torusTwoTorsion_ext {t₁ t₂ : TorusTwoTorsion (Fin 1 → ℤ)}
    (h : t₁ (Pi.single 0 1) = t₂ (Pi.single 0 1)) : t₁ = t₂ := by
  apply AddMonoidHom.ext; intro x
  rw [show x = x 0 • Pi.single (0 : Fin 1) (1 : ℤ) from by funext i; fin_cases i; simp,
    map_zsmul, map_zsmul, h]
private lemma a1_smul_torusTwoTorsion_trivial (w : a1Datum.weylGroup)
    (t : TorusTwoTorsion (Fin 1 → ℤ)) : w • t = t := by
  apply a1_torusTwoTorsion_ext; rw [torusTwoTorsion_smul_apply]
  rcases a1_weylGroup_eq_one_or_ofIdx w with rfl | rfl
  · simp
  · rw [weylGroup.ofIdx_inv_eq, weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply,
      show a1Datum.root a1Simple.1 = (2 : ℤ) • Pi.single (0 : Fin 1) (1 : ℤ) by
        change a1Datum.root (TauCeti.DynkinType.typeASimpleIndex 1 0) = _
        rw [TauCeti.DynkinType.root_typeASimpleIndex]; funext k; fin_cases k; simp [CartanMatrix.A],
      map_sub, map_zsmul, map_zsmul, (by decide : ∀ x : ZMod 2, (2 : ℤ) • x = 0) _,
      zsmul_zero, sub_zero]
private lemma a1_corootTwoTorsion_apply_single :
    a1Datum.corootTwoTorsion a1Eps a1Simple.1 (Pi.single 0 1) = 1 := by
  rw [corootTwoTorsion_apply]; change a1Eps (a1Datum.toLinearMap (Pi.single 0 1)
    (a1Datum.coroot (TauCeti.DynkinType.typeASimpleIndex 1 0))) = 1
  rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
    TauCeti.DynkinType.coroot_typeASimpleIndex]; simp
/-- **Rank-one (`A₁`, `SL₂`) isomorphism `W̃ ≃* Multiplicative (ZMod 4)`**: for `A₁`,
`W̃` is cyclic of order `4`, generated by `n_0` with `n_0 ^ 2 = α_0^∨(-1) ≠ 1`. -/
noncomputable def typeAOneTitsWeylMulEquiv :
    TitsWeylGroup (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
      (TauCeti.DynkinType.typeASimplyConnectedBase 1) (Int.castAddHom (ZMod 2)) ≃*
    Multiplicative (ZMod 4) := by
  classical
  let mapW : a1Datum.weylGroup → ZMod 4 := fun w ↦ if w = 1 then 0 else 1
  let mapT : TorusTwoTorsion (Fin 1 → ℤ) → ZMod 4 := fun t ↦ if t (Pi.single 0 1) = 0 then 0 else 2
  let f : TitsWeylGroup a1Datum a1Base a1Eps → Multiplicative (ZMod 4) :=
    fun x ↦ Multiplicative.ofAdd (mapT x.torus + mapW x.weyl)
  let g : Multiplicative (ZMod 4) → TitsWeylGroup a1Datum a1Base a1Eps :=
    fun z ↦ (a1Datum.titsGen a1Base a1Eps a1Simple) ^ (Multiplicative.toAdd z).val
  have hs_ne : weylGroup.ofIdx a1Datum a1Simple.1 ≠ 1 := weylGroup.ofIdx_ne_one _ _
  have hsq := a1Datum.titsGen_sq a1Base a1Eps a1Simple
  have hv := a1_corootTwoTorsion_apply_single
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, map_mul' := ?_ }
  · intro ⟨t, w⟩
    have ht : t = 0 ∨ t = a1Datum.corootTwoTorsion a1Eps a1Simple.1 := by
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (t (Pi.single 0 1)) with h0 | h1
      · exact Or.inl (a1_torusTwoTorsion_ext (by simpa using h0))
      · exact Or.inr (a1_torusTwoTorsion_ext (h1.trans hv.symm))
    rcases ht with rfl | rfl <;> rcases a1_weylGroup_eq_one_or_ofIdx w with rfl | rfl
    · simp only [f, g, mapT, mapW, AddMonoidHom.zero_apply, ↓reduceIte, add_zero, toAdd_ofAdd]
      rw [show (0 : ZMod 4).val = 0 from rfl, pow_zero]; rfl
    · simp only [f, g, mapT, mapW, AddMonoidHom.zero_apply, ↓reduceIte, hs_ne, zero_add,
        toAdd_ofAdd]; rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]; rfl
    · simp only [f, g, mapT, mapW, hv, one_ne_zero, ↓reduceIte, add_zero, toAdd_ofAdd]
      rw [show (2 : ZMod 4).val = 2 from rfl, hsq]; rfl
    · simp only [f, g, mapT, mapW, hv, one_ne_zero, hs_ne, ↓reduceIte, toAdd_ofAdd]
      rw [show ((2 : ZMod 4) + 1).val = 3 from rfl, pow_succ, hsq]
      ext : 1 <;> simp [titsGen, titsSection]
  · intro z
    rcases (by decide : ∀ u : Multiplicative (ZMod 4), u = Multiplicative.ofAdd 0 ∨
      u = Multiplicative.ofAdd 1 ∨ u = Multiplicative.ofAdd 2 ∨
      u = Multiplicative.ofAdd 3) z with rfl | rfl | rfl | rfl
    · simp [g, f, mapT, mapW, show (0 : ZMod 4).val = 0 from rfl]
    · simp [g, f, mapT, mapW, titsGen, titsSection, hs_ne, show (1 : ZMod 4).val = 1 from rfl]
    · simp [g, f, mapT, mapW, hv, hsq, show (2 : ZMod 4).val = 2 from rfl]
    · simp only [g, toAdd_ofAdd, show (3 : ZMod 4).val = 3 from rfl,
        show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hsq, f]
      rw [show a1Datum.titsTorusIncl a1Base a1Eps
          (Multiplicative.ofAdd (a1Datum.corootTwoTorsion a1Eps a1Simple.1)) *
          a1Datum.titsGen a1Base a1Eps a1Simple =
          ⟨a1Datum.corootTwoTorsion a1Eps a1Simple.1, weylGroup.ofIdx a1Datum a1Simple.1⟩ by
        ext : 1 <;> simp [titsGen, titsSection]]
      simp only [mapT, mapW, hv, one_ne_zero, hs_ne, ↓reduceIte]; rfl
  · intro x y
    have hcoc_ss : a1Datum.titsCocycle a1Base a1Eps (weylGroup.ofIdx a1Datum a1Simple.1)
        (weylGroup.ofIdx a1Datum a1Simple.1) = a1Datum.corootTwoTorsion a1Eps a1Simple.1 := by
      simpa [sq, titsGen, titsSection] using congrArg TitsWeylGroup.torus hsq
    have hmapT_add : ∀ a b : TorusTwoTorsion (Fin 1 → ℤ), mapT (a + b) = mapT a + mapT b :=
      fun _ _ ↦ (by decide : ∀ u v : ZMod 2, (if u + v = 0 then (0 : ZMod 4) else 2) =
        (if u = 0 then 0 else 2) + (if v = 0 then 0 else 2)) _ _
    simp only [f]; rw [← ofAdd_add]; congr 1
    simp only [TitsWeylGroup.mul_torus, TitsWeylGroup.mul_weyl, a1_smul_torusTwoTorsion_trivial]
    rw [hmapT_add, hmapT_add]
    rcases a1_weylGroup_eq_one_or_ofIdx x.weyl with hx | hx <;>
      rcases a1_weylGroup_eq_one_or_ofIdx y.weyl with hy | hy <;> rw [hx, hy]
    · simp [mapT, mapW]
    · simp [mapT, mapW, hs_ne]; abel
    · simp [mapT, mapW, hs_ne]; abel
    · rw [weylGroup.ofIdx_mul_self, hcoc_ss]; simp [mapT, mapW, hv, hs_ne]; ring
private lemma typeAOneTitsWeylMulEquiv_symm_ofAdd2 :
    typeAOneTitsWeylMulEquiv.symm (Multiplicative.ofAdd (2 : ZMod 4)) =
      a1Datum.titsGen a1Base a1Eps a1Simple ^ 2 := rfl
/-- **Non-splitting of Tits's extended Weyl group in rank `1` (`A₁`, `SL₂`)**:
`1 → T₂ → W̃ → W → 1` admits no group-homomorphism splitting `W →* W̃`. -/
theorem isEmpty_splitting_typeAOneTitsExtension :
    IsEmpty ((TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).titsExtension
      (TauCeti.DynkinType.typeASimplyConnectedBase 1) (Int.castAddHom (ZMod 2))).Splitting := by
  refine ⟨fun σ ↦ ?_⟩
  let s₀ := weylGroup.ofIdx a1Datum a1Simple.1; have hs₀_ne : s₀ ≠ 1 := weylGroup.ofIdx_ne_one _ _
  have hsq : σ s₀ * σ s₀ = 1 := by rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  let z : ZMod 4 := Multiplicative.toAdd (typeAOneTitsWeylMulEquiv (σ s₀))
  have hz2 : z + z = 0 := by
    change Multiplicative.toAdd (typeAOneTitsWeylMulEquiv (σ s₀) *
      typeAOneTitsWeylMulEquiv (σ s₀)) = 0; rw [← map_mul, hsq, map_one]; rfl
  have hweyl_z : (typeAOneTitsWeylMulEquiv.symm (Multiplicative.ofAdd z)).weyl = s₀ := by
    rw [show typeAOneTitsWeylMulEquiv.symm (Multiplicative.ofAdd z) = σ s₀ from
      typeAOneTitsWeylMulEquiv.symm_apply_apply (σ s₀)]; exact σ.rightHom_splitting s₀
  rcases (by decide : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) z with h0 | h1 | h2 | h3
  · rw [h0, ofAdd_zero] at hweyl_z; exact hs₀_ne (hweyl_z.symm.trans (by rw [map_one]; rfl))
  · rw [h1] at hz2; exact absurd hz2 (by decide)
  · rw [h2, typeAOneTitsWeylMulEquiv_symm_ofAdd2, a1Datum.titsGen_sq] at hweyl_z
    exact hs₀_ne hweyl_z.symm
  · rw [h3] at hz2; exact absurd hz2 (by decide)
end RankOneWitness
end RootPairing
end
@[expose] public section
/-! ### 3. Parabolic Kostant Double Cosets and Refined Bruhat Factorization -/
namespace TauCeti.TitsSystem
variable {G : Type*} [Group G] (T : TitsSystem G)
/-- **Kostant–Kilmoyer parabolic double-coset equivalence chain**. -/
theorem kostantParabolicDoubleCoset_chain (I J : Set T.simple)
    {d : {w : T.WeylGroup // T.coxeterSystem.IsMinimalDoubleCosetRep I J w}}
    {g : G} (hg : g ∈ T.bruhatCell d.1) :
    T.parabolicDoubleCosetEquiv I J
        ((DoubleCoset.quotientCongr (T.coxeterSystem.parabolic I) (T.coxeterSystem.parabolic J)
          (MulEquiv.refl T.WeylGroup) (by simp) (by simp))
          (T.coxeterSystem.minimalDoubleCosetRepEquiv I J d)) =
      DoubleCoset.mk (T.standardParabolic I) (T.standardParabolic J) g :=
  T.minimalDoubleCosetRepEquivParabolicDoubleCoset_apply_of_mem_bruhatCell I J d hg
/-- **Refined Bruhat subgroup hypotheses** for an inversion subgroup family `(Uw w)_{w ∈ W}` in a
Tits system `(G, B, N, S)`. -/
class IsRefinedBruhat (U : Subgroup G) (Uw : T.WeylGroup → Subgroup G)
    (rep : T.WeylGroup → T.subgroupN) : Prop where
  unipotent_le_subgroupB : U ≤ T.subgroupB
  invSubgroup_le_unipotent : ∀ w : T.WeylGroup, Uw w ≤ U
  mk_rep : ∀ w : T.WeylGroup, (QuotientGroup.mk (rep w) : T.WeylGroup) = w
  exists_mul_mem_subgroupB : ∀ (w : T.WeylGroup) ⦃b : G⦄, b ∈ T.subgroupB →
    ∃ u ∈ Uw w, ∃ h ∈ T.subgroupB, (rep w : G)⁻¹ * h * (rep w : G) ∈ T.subgroupB ∧ b = u * h
  inf_conj_subgroupB_eq_bot : ∀ (w : T.WeylGroup) ⦃u : G⦄, u ∈ Uw w →
    (rep w : G)⁻¹ * u * (rep w : G) ∈ T.subgroupB → u = 1
theorem isRefinedBruhat_iff (U : Subgroup G) (Uw : T.WeylGroup → Subgroup G)
    (rep : T.WeylGroup → T.subgroupN) : T.IsRefinedBruhat U Uw rep ↔
      U ≤ T.subgroupB ∧ (∀ w, Uw w ≤ U) ∧ (∀ w, (QuotientGroup.mk (rep w) : T.WeylGroup) = w) ∧
      (∀ (w : T.WeylGroup) ⦃b : G⦄, b ∈ T.subgroupB → ∃ u ∈ Uw w, ∃ h ∈ T.subgroupB,
        (rep w : G)⁻¹ * h * (rep w : G) ∈ T.subgroupB ∧ b = u * h) ∧
      (∀ (w : T.WeylGroup) ⦃u : G⦄, u ∈ Uw w →
        (rep w : G)⁻¹ * u * (rep w : G) ∈ T.subgroupB → u = 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
namespace IsRefinedBruhat
variable {T} {U : Subgroup G} {Uw : T.WeylGroup → Subgroup G} {rep : T.WeylGroup → T.subgroupN}
private lemma mem_bruhatCell_of_refined (hD : T.IsRefinedBruhat U Uw rep)
    {w : T.WeylGroup} {u b : G} (hu : u ∈ Uw w) (hb : b ∈ T.subgroupB) :
    u * (rep w : G) * b ∈ T.bruhatCell w := by
  rw [show T.bruhatCell w = DoubleCoset.doubleCoset (rep w : G) T.subgroupB T.subgroupB by
    conv_lhs => rw [← hD.mk_rep w]; exact T.bruhatCell_mk (rep w)]
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨u, hD.unipotent_le_subgroupB (hD.invSubgroup_le_unipotent w hu), b, hb, rfl⟩
private lemma eq_of_refined_eq (hD : T.IsRefinedBruhat U Uw rep) {w : T.WeylGroup}
    {u u' b b' : G} (hu : u ∈ Uw w) (hu' : u' ∈ Uw w) (hb : b ∈ T.subgroupB)
    (hb' : b' ∈ T.subgroupB) (heq : u * (rep w : G) * b = u' * (rep w : G) * b') :
    u' = u ∧ b' = b := by
  have hconj : (rep w : G)⁻¹ * (u'⁻¹ * u) * (rep w : G) = b' * b⁻¹ := by
    have h1 := congrArg (fun x ↦ u'⁻¹ * x * b⁻¹) heq
    rw [show (rep w : G)⁻¹ * (u'⁻¹ * u) * (rep w : G) =
      (rep w : G)⁻¹ * (u'⁻¹ * (u * (rep w : G) * b) * b⁻¹) by group, h1]; group
  obtain rfl : u' = u := inv_mul_eq_one.mp (hD.inf_conj_subgroupB_eq_bot w ((Uw w).mul_mem
    ((Uw w).inv_mem hu') hu) (hconj ▸ T.subgroupB.mul_mem hb' (T.subgroupB.inv_mem hb)))
  exact ⟨rfl, (mul_left_cancel heq).symm⟩
/-- **Unique refined single-representative Bruhat factorization**. -/
theorem existsUnique_mul_decomposition (hD : T.IsRefinedBruhat U Uw rep) (g : G) :
    ∃! w : T.WeylGroup, ∃ u ∈ Uw w, ∃ b ∈ T.subgroupB,
      g = u * (rep w : G) * b ∧
        ∀ u' ∈ Uw w, ∀ b' ∈ T.subgroupB, g = u' * (rep w : G) * b' → u' = u ∧ b' = b := by
  obtain ⟨w, hw, hw_uniq⟩ := T.existsUnique_mem_bruhatCell g
  rw [show T.bruhatCell w = DoubleCoset.doubleCoset (rep w : G) T.subgroupB T.subgroupB by
    conv_lhs => rw [← hD.mk_rep w]; exact T.bruhatCell_mk (rep w)] at hw
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hw
  obtain ⟨u, hu, h, _, hh_conj, rfl⟩ := hD.exists_mul_mem_subgroupB w hb₁
  set b := ((rep w : G)⁻¹ * h * (rep w : G)) * b₂
  have hg_eq : u * h * (rep w : G) * b₂ = u * (rep w : G) * b := by simp only [b]; group
  refine ⟨w, ⟨u, hu, b, T.subgroupB.mul_mem hh_conj hb₂, hg_eq, fun u' hu' b' hb' heq ↦
    hD.eq_of_refined_eq hu hu' (T.subgroupB.mul_mem hh_conj hb₂) hb' (hg_eq ▸ heq)⟩,
    fun w' ⟨u', hu', b', hb', heq', _⟩ ↦
      hw_uniq w' (heq'.symm ▸ hD.mem_bruhatCell_of_refined hu' hb')⟩
/-- **Canonical refined Bruhat bijection** `(Σ w : W, U_w × B) ≃ G`. -/
noncomputable def refinedBruhatEquiv (hD : T.IsRefinedBruhat U Uw rep) :
    (Σ w : T.WeylGroup, Uw w × T.subgroupB) ≃ G :=
  Equiv.ofBijective (fun x ↦ (x.2.1 : G) * (rep x.1 : G) * (x.2.2 : G))
    ⟨fun ⟨w₁, ⟨u₁, hu₁⟩, ⟨b₁, hb₁⟩⟩ ⟨w₂, ⟨u₂, hu₂⟩, ⟨b₂, hb₂⟩⟩ heq ↦ by
      dsimp only at heq
      obtain rfl : w₁ = w₂ := T.eq_of_mem_bruhatCell_of_mem
        (hD.mem_bruhatCell_of_refined hu₁ hb₁) (heq ▸ hD.mem_bruhatCell_of_refined hu₂ hb₂)
      obtain ⟨rfl, rfl⟩ := hD.eq_of_refined_eq hu₁ hu₂ hb₁ hb₂ heq; rfl,
    fun g ↦ let ⟨w, u, hu, b, hb, h, _⟩ := (hD.existsUnique_mul_decomposition g).exists
      ⟨⟨w, ⟨u, hu⟩, ⟨b, hb⟩⟩, h.symm⟩⟩
@[simp, grind =] theorem refinedBruhatEquiv_apply (hD : T.IsRefinedBruhat U Uw rep)
    (w : T.WeylGroup) (u : Uw w) (b : T.subgroupB) :
    hD.refinedBruhatEquiv ⟨w, u, b⟩ = (u : G) * (rep w : G) * (b : G) := rfl
end IsRefinedBruhat
end TauCeti.TitsSystem
namespace Matrix.GeneralLinearGroup
section GLRefinedBruhat
open TauCeti _root_.Matrix
/-- Standard permutation-matrix normalizer section `W(GL_{n+1}(k)) → N(T)`. -/
noncomputable def glTitsSystemPermRep (k : Type*) [Field k] [Nontrivial kˣ] (n : ℕ)
    (w : (glTitsSystem k n).WeylGroup) : (glTitsSystem k n).subgroupN :=
  ⟨permutationGL (k := k) (glTitsSystemWeylGroupMulEquivPerm k n w),
    by simpa only [glTitsSystem_subgroupN] using permutationGL_mem_normalizer _⟩
/-- **Concrete `IsRefinedBruhat` instance on `GL_{n+1}(k)`**. -/
theorem isRefinedBruhat_glTitsSystem (k : Type*) [Field k] [Nontrivial kˣ] (n : ℕ) :
    (glTitsSystem k n).IsRefinedBruhat (upperUnitriangularGroup (Fin (n + 1)) k)
      (fun w ↦ unitriangularInversionGroup k (glTitsSystemWeylGroupMulEquivPerm k n w))
      (glTitsSystemPermRep k n) where
  unipotent_le_subgroupB := glTitsSystem_subgroupB (k := k) (n := n) ▸
    TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
  invSubgroup_le_unipotent _ := unitriangularInversionGroup_le_upperUnitriangularGroup _
  mk_rep w := (glTitsSystemWeylGroupMulEquivPerm k n).injective (by simp [glTitsSystemPermRep])
  exists_mul_mem_subgroupB w b hb := by
    rw [glTitsSystem_subgroupB] at hb ⊢
    set σ := glTitsSystemWeylGroupMulEquivPerm k n w; set P := permutationGL (k := k) σ
    obtain ⟨j, hj, b', hb', hjb⟩ := (mem_doubleCoset_permutationGL_iff σ).mp
      (DoubleCoset.mem_doubleCoset.mpr ⟨b, hb, 1, one_mem _, (mul_one _).symm⟩)
    have hjb' : b * P = j * P * b' := hjb
    have hle : upperUnitriangularGroup (Fin (n + 1)) k ≤ upperTriangularGroup (Fin (n + 1)) k :=
      TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
    refine ⟨j, hj, P * b' * P⁻¹, by
      rw [show P * b' * P⁻¹ = j⁻¹ * b by
        rw [show P * b' * P⁻¹ = j⁻¹ * (j * P * b') * P⁻¹ by group, ← hjb']; group]
      exact mul_mem (inv_mem (hle (unitriangularInversionGroup_le_upperUnitriangularGroup σ hj)))
        hb,
      by change P⁻¹ * (P * b' * P⁻¹) * P ∈ upperTriangularGroup (Fin (n + 1)) k
         rwa [show P⁻¹ * (P * b' * P⁻¹) * P = b' by group],
      by rw [show b = (b * P) * P⁻¹ by group, hjb']; group⟩
  inf_conj_subgroupB_eq_bot w u hu hconj := by
    rw [glTitsSystem_subgroupB] at hconj; set σ := glTitsSystemWeylGroupMulEquivPerm k n w
    have hmem : u ∈ unitriangularInversionGroup k σ ⊓ (upperTriangularGroup (Fin (n + 1)) k).comap
        (MulAut.conj (permutationGL (k := k) σ)⁻¹).toMonoidHom := Subgroup.mem_inf.mpr
        ⟨hu, by simpa [MulAut.conj_apply, glTitsSystemPermRep, σ, mul_assoc] using hconj⟩
    rwa [unitriangularInversionGroup_inf_comap_upperTriangularGroup σ, Subgroup.mem_bot] at hmem
/-- **Refined Bruhat normal form for `GL_{n+1}(k)`**. -/
noncomputable def glTitsSystemRefinedBruhatEquiv (k : Type*) [Field k] [Nontrivial kˣ] (n : ℕ) :
    (Σ w : (glTitsSystem k n).WeylGroup,
      unitriangularInversionGroup k (glTitsSystemWeylGroupMulEquivPerm k n w) ×
        (glTitsSystem k n).subgroupB) ≃ GL (Fin (n + 1)) k :=
  (isRefinedBruhat_glTitsSystem k n).refinedBruhatEquiv
end GLRefinedBruhat
end Matrix.GeneralLinearGroup
/-! ### 4. Serre's Subgroup `G`-Complete Reducibility and the `GL(V)` Semisimplicity Theorem -/
namespace HopfAlgebra
section SerreCocharacterCompleteReducibility
open TauCeti TauCeti.Cocharacter _root_.WithConv
variable {k H : Type*} [CommSemiring k] [CommSemiring H] [_root_.HopfAlgebra k H]
/-- **Bate--Martin--Röhrle / Serre cocharacter `G`-complete reducibility over `k`**. -/
def IsGCompletelyReducible (Γ : Subgroup (WithConv (H →ₐ[k] k))) : Prop :=
  ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
    ∃ u ∈ unipotent k l, Γ ≤ conjugateLevi k l u
theorem isGCompletelyReducible_def (Γ : Subgroup (WithConv (H →ₐ[k] k))) :
    IsGCompletelyReducible Γ = (∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      ∃ u ∈ unipotent k l, Γ ≤ conjugateLevi k l u) := rfl
theorem isGCompletelyReducible_iff (Γ : Subgroup (WithConv (H →ₐ[k] k))) :
    IsGCompletelyReducible Γ ↔ (∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      ∃ u ∈ unipotent k l, Γ ≤ conjugateLevi k l u) := Iff.rfl
/-- **Bate--Martin--Röhrle / Serre cocharacter `G`-irreducibility over `k`**. -/
def IsGIrreducible (Γ : Subgroup (WithConv (H →ₐ[k] k))) : Prop :=
  ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l → parabolic k l = ⊤
theorem isGIrreducible_def (Γ : Subgroup (WithConv (H →ₐ[k] k))) :
    IsGIrreducible Γ = (∀ l, Γ ≤ parabolic k l → parabolic k l = ⊤) := rfl
theorem isGIrreducible_iff (Γ : Subgroup (WithConv (H →ₐ[k] k))) :
    IsGIrreducible Γ ↔ (∀ l, Γ ≤ parabolic k l → parabolic k l = ⊤) := Iff.rfl
@[simp] theorem isGCompletelyReducible_bot :
    IsGCompletelyReducible (⊥ : Subgroup (WithConv (H →ₐ[k] k))) := fun _ _ ↦ ⟨1, one_mem _, bot_le⟩
/-- Every subgroup whose containing dynamic parabolics equal their centralizer Levis is
cocharacter `G`-completely reducible. -/
theorem isGCompletelyReducible_of_parabolic_eq_levi {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l → levi k l = parabolic k l) :
    IsGCompletelyReducible Γ :=
  fun l hΓ ↦ ⟨1, one_mem _, by rw [conjugateLevi_one, h l hΓ]; exact hΓ⟩
/-- Any cocharacter `G`-irreducible subgroup is cocharacter `G`-completely reducible whenever full
dynamic parabolics have full centralizer Levis. -/
theorem IsGIrreducible.isGCompletelyReducible_of_top_eq_levi {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hirr : IsGIrreducible Γ)
    (hred : ∀ l : H →ₐc[k] LaurentPolynomial k, parabolic k l = ⊤ → levi k l = ⊤) :
    IsGCompletelyReducible Γ := isGCompletelyReducible_of_parabolic_eq_levi fun l hΓ ↦ by
    have htop := hirr l hΓ; rw [hred l htop, htop]
end SerreCocharacterCompleteReducibility
end HopfAlgebra
namespace LinearMap.GeneralLinearGroup
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
/-- Canonical linear representation of a subgroup `Γ ≤ GL_k(V)` on `V`. -/
def subgroupRepresentation (Γ : Subgroup (GeneralLinearGroup k V)) : Representation k Γ V where
  toFun g := (g.1 : V →ₗ[k] V); map_one' := rfl; map_mul' _ _ := rfl
@[simp, grind =] theorem subgroupRepresentation_apply (Γ : Subgroup (GeneralLinearGroup k V))
    (g : Γ) (v : V) : (subgroupRepresentation Γ) g v = (g.1 : V →ₗ[k] V) v := rfl
/-- A strict partial flag `0 = V_0 ⊊ V_1 ⊊ ⋯ ⊊ V_m = V` of `Γ`-stable subspaces of `V`. -/
structure SubspaceFlag (Γ : Subgroup (GeneralLinearGroup k V)) (m : ℕ) where
  /-- Indexed chain of `k`-subspaces `V_0, …, V_m` of `V`. -/
  subspace : Fin (m + 1) → Submodule k V
  /-- Zero boundary `V_0 = 0`. -/
  bot_eq : subspace 0 = ⊥
  /-- Full boundary `V_m = V`. -/
  top_eq : subspace (Fin.last m) = ⊤
  /-- Strict inclusions `V_j ⊊ V_{j+1}` for `0 ≤ j < m`. -/
  strict_mono : ∀ j : Fin m, subspace j.castSucc < subspace j.succ
  /-- `Γ`-invariance of each flag subspace `V_i`. -/
  stable : ∀ (i : Fin (m + 1)), ∀ g ∈ Γ, ∀ v ∈ subspace i, (g : V →ₗ[k] V) v ∈ subspace i
/-- **Flag-parabolic complete reducibility in `GL_k(V)`**. -/
def IsFlagCompletelyReducible (Γ : Subgroup (GeneralLinearGroup k V)) : Prop :=
  ∀ (m : ℕ) (F : SubspaceFlag Γ m), ∃ W : Fin m → Submodule k V,
    (∀ (j : Fin m), ∀ g ∈ Γ, ∀ w ∈ W j, (g : V →ₗ[k] V) w ∈ W j) ∧
    ∀ j : Fin m, F.subspace j.castSucc ⊔ W j = F.subspace j.succ ∧
      Disjoint (F.subspace j.castSucc) (W j)
theorem isFlagCompletelyReducible_def (Γ : Subgroup (GeneralLinearGroup k V)) :
    IsFlagCompletelyReducible Γ = (∀ (m : ℕ) (F : SubspaceFlag Γ m), ∃ W : Fin m → Submodule k V,
        (∀ (j : Fin m), ∀ g ∈ Γ, ∀ w ∈ W j, (g : V →ₗ[k] V) w ∈ W j) ∧
        ∀ j : Fin m, F.subspace j.castSucc ⊔ W j = F.subspace j.succ ∧
          Disjoint (F.subspace j.castSucc) (W j)) := rfl
/-- Equivalence `(a) ↔ (b)` in Serre's `GL_k(V)` theorem. -/
theorem isFlagCompletelyReducible_iff_forall_exists_isCompl
    (Γ : Subgroup (GeneralLinearGroup k V)) : IsFlagCompletelyReducible Γ ↔
      ∀ U : Submodule k V, (∀ g ∈ Γ, ∀ u ∈ U, (g : V →ₗ[k] V) u ∈ U) →
        ∃ W : Submodule k V, (∀ g ∈ Γ, ∀ w ∈ W, (g : V →ₗ[k] V) w ∈ W) ∧ IsCompl U W := by
  refine ⟨fun hflag U hU ↦ ?_, fun hcompl m F ↦ ?_⟩
  · by_cases hUb : U = ⊥
    · subst hUb; exact ⟨⊤, fun _ _ _ _ ↦ Submodule.mem_top, isCompl_bot_top⟩
    · by_cases hUt : U = ⊤
      · subst hUt; exact ⟨⊥, fun _ _ w hw ↦ by
          rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero], isCompl_top_bot⟩
      · obtain ⟨W, hWs, hWc⟩ := hflag 2 ⟨![⊥, U, ⊤], rfl, rfl,
          fun j ↦ by
            fin_cases j <;> [exact bot_lt_iff_ne_bot.mpr hUb; exact lt_top_iff_ne_top.mpr hUt],
          fun i g hg v hv ↦ by
            fin_cases i
            · dsimp at hv ⊢; rw [Submodule.mem_bot] at hv; rw [hv, map_zero]
              exact Submodule.zero_mem _
            · exact hU g hg v hv
            · exact Submodule.mem_top⟩
        exact ⟨W 1, hWs 1, ⟨(hWc 1).2, codisjoint_iff.mpr (hWc 1).1⟩⟩
  · choose W hW using fun j : Fin m ↦
      let ⟨C, hCs, hCc⟩ := hcompl (F.subspace j.castSucc) (F.stable j.castSucc)
      show ∃ Wj : Submodule k V, (∀ g ∈ Γ, ∀ w ∈ Wj, (g : V →ₗ[k] V) w ∈ Wj) ∧
          F.subspace j.castSucc ⊔ Wj = F.subspace j.succ ∧ Disjoint (F.subspace j.castSucc) Wj from
        ⟨C ⊓ F.subspace j.succ, fun g hg w hw ↦ ⟨hCs g hg w hw.1, F.stable j.succ g hg w hw.2⟩,
          by rw [← sup_inf_assoc_of_le C (F.strict_mono j).le, hCc.sup_eq_top, top_inf_eq],
          hCc.disjoint.mono_right inf_le_left⟩
    exact ⟨W, fun j ↦ (hW j).1, fun j ↦ (hW j).2⟩
/-- Equivalence `(b) ↔ (c)` in Serre's `GL_k(V)` theorem. -/
theorem forall_exists_isCompl_iff_isSemisimpleModule (Γ : Subgroup (GeneralLinearGroup k V)) :
    (∀ U : Submodule k V, (∀ g ∈ Γ, ∀ u ∈ U, (g : V →ₗ[k] V) u ∈ U) →
      ∃ W : Submodule k V, (∀ g ∈ Γ, ∀ w ∈ W, (g : V →ₗ[k] V) w ∈ W) ∧ IsCompl U W) ↔
    IsSemisimpleModule (MonoidAlgebra k Γ) (subgroupRepresentation Γ).asModule := by
  rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  refine ⟨fun h ↦ ⟨fun U ↦ ?_⟩, fun h U hU ↦ ?_⟩
  · obtain ⟨W, hW, hUW⟩ := h U.toSubmodule (fun g hg u hu ↦ U.apply_mem_toSubmodule ⟨g, hg⟩ hu)
    exact ⟨⟨W, fun g w hw ↦ hW g.1 g.2 w hw⟩,
      ⟨disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hUW.disjoint.eq_bot),
       codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hUW.codisjoint.eq_top)⟩⟩
  · obtain ⟨W', hUW'⟩ := h.exists_isCompl ⟨U, fun g u hu ↦ hU g.1 g.2 u hu⟩
    exact ⟨W'.toSubmodule, fun g hg w hw ↦ W'.apply_mem_toSubmodule ⟨g, hg⟩ hw,
      ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hUW'.disjoint.eq_bot),
       codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hUW'.codisjoint.eq_top)⟩⟩
/-- **Serre's `GL_k(V)` Semisimplicity Theorem**: flag-parabolic complete reducibility in
`GL_k(V)` is equivalent to existence of `Γ`-stable complements and to `k[Γ]`-module
semisimplicity. -/
theorem serre_gl_semisimplicity_tfae (Γ : Subgroup (GeneralLinearGroup k V)) :
    List.TFAE [IsFlagCompletelyReducible Γ,
      ∀ U : Submodule k V, (∀ g ∈ Γ, ∀ u ∈ U, (g : V →ₗ[k] V) u ∈ U) →
        ∃ W : Submodule k V, (∀ g ∈ Γ, ∀ w ∈ W, (g : V →ₗ[k] V) w ∈ W) ∧ IsCompl U W,
      IsSemisimpleModule (MonoidAlgebra k Γ) (subgroupRepresentation Γ).asModule] := by
  tfae_have 1 ↔ 2 := isFlagCompletelyReducible_iff_forall_exists_isCompl Γ
  tfae_have 2 ↔ 3 := forall_exists_isCompl_iff_isSemisimpleModule Γ; tfae_finish
/-- **Maschke's corollary for flag-parabolic complete reducibility**. -/
theorem isFlagCompletelyReducible_of_finite_neZero_card
    (Γ : Subgroup (GeneralLinearGroup k V)) [NeZero (Nat.card Γ : k)] :
    IsFlagCompletelyReducible Γ := by
  rw [isFlagCompletelyReducible_iff_forall_exists_isCompl,
    forall_exists_isCompl_iff_isSemisimpleModule]; infer_instance
end LinearMap.GeneralLinearGroup
namespace Matrix.GeneralLinearGroup
section PositiveCharacteristicFailure
open TauCeti _root_.Matrix
/-- The upper-unitriangular subgroup `U₂(R) ≤ GL₂(R)` has cardinality `Nat.card R`. -/
theorem natCard_upperUnitriangular_fin2 (R : Type*) [CommRing R] :
    Nat.card (upperUnitriangularGroup (Fin 2) R) = Nat.card R := by
  refine Nat.card_congr
    { toFun := fun u ↦ ((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1
      invFun := fun a ↦ ⟨Matrix.GeneralLinearGroup.upperRightHom a, by
        rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
        refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩ <;>
          [fin_cases i <;> fin_cases j <;> simp_all [Matrix.GeneralLinearGroup.upperRightHom];
           fin_cases i <;> simp [Matrix.GeneralLinearGroup.upperRightHom]]⟩
      left_inv := fun u ↦ by
        ext i j; have hu := UpperUnitriangularGroup.mem_iff.mp u.2; fin_cases i <;> fin_cases j
        · simp [Matrix.GeneralLinearGroup.upperRightHom]
        · simp [Matrix.GeneralLinearGroup.upperRightHom]
        · exact (hu.isUpperTriangular (by decide : (0 : Fin 2) < 1)).symm
        · simp [Matrix.GeneralLinearGroup.upperRightHom]
      right_inv := fun a ↦ by simp [Matrix.GeneralLinearGroup.upperRightHom] }
/-- **Characteristic-`p` failure of Serre complete reducibility**: `U₂(𝔽_p) ≤ GL₂(𝔽_p)` has
order `p` and is **not** flag-parabolic completely reducible. -/
theorem not_isFlagCompletelyReducible_upperUnitriangular_fin2_zmod (p : ℕ) [Fact p.Prime] :
    let Γ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p)) :=
      (upperUnitriangularGroup (Fin 2) (ZMod p)).map (Matrix.GeneralLinearGroup.toLin :
        GL (Fin 2) (ZMod p) ≃* LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p)).toMonoidHom
    Nat.card Γ = p ∧ ¬ LinearMap.GeneralLinearGroup.IsFlagCompletelyReducible Γ := by
  intro Γ; let φ : GL (Fin 2) (ZMod p) ≃*
    LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p) := Matrix.GeneralLinearGroup.toLin
  refine ⟨by rw [← Nat.card_congr (Equiv.ofBijective
      (fun u : upperUnitriangularGroup (Fin 2) (ZMod p) ↦ (⟨φ u.1, ⟨u.1, u.2, rfl⟩⟩ : Γ))
      ⟨fun _ _ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)),
        fun ⟨_, m, hm, rfl⟩ ↦ ⟨⟨m, hm⟩, rfl⟩⟩),
      natCard_upperUnitriangular_fin2 (ZMod p), Nat.card_zmod p], fun hcr ↦ ?_⟩
  rw [LinearMap.GeneralLinearGroup.isFlagCompletelyReducible_iff_forall_exists_isCompl] at hcr
  let e₀ : Fin 2 → ZMod p := ![1, 0]; let e₁ : Fin 2 → ZMod p := ![0, 1]
  let U : Submodule (ZMod p) (Fin 2 → ZMod p) := Submodule.span (ZMod p) {e₀}
  obtain ⟨W, hW_stab, hUW⟩ := hcr U (by
    rintro _ ⟨m, hm, rfl⟩ u hu; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [Submodule.mem_span_singleton]; refine ⟨c, ?_⟩; rw [map_smul]; congr 1
    have hmu := UpperUnitriangularGroup.mem_iff.mp hm
    ext i; change e₀ i = ((m : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec e₀) i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e₀, hmu.apply_diag 0]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e₀,
        hmu.isUpperTriangular (by decide : (0 : Fin 2) < 1)])
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp
    (hUW.sup_eq_top ▸ Submodule.mem_top : e₁ ∈ U ⊔ W)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hw1 : w 1 = 1 := by simpa [e₀, e₁] using congrFun huw 1
  let m₁ : GL (Fin 2) (ZMod p) := Matrix.GeneralLinearGroup.upperRightHom 1
  have hm₁ : m₁ ∈ upperUnitriangularGroup (Fin 2) (ZMod p) := by
    rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩ <;> [fin_cases i <;> fin_cases j <;> simp_all [m₁];
      fin_cases i <;> simp [m₁]]
  have hdiff_W := W.sub_mem (hW_stab (φ m₁) ⟨m₁, hm₁, rfl⟩ w hw) hw
  rw [show (φ m₁ : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)) w - w = e₀ by
    ext i; change ((m₁ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec w) i - w i = e₀ i
    fin_cases i <;> simp [m₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw1, e₀]] at hdiff_W
  exact one_ne_zero (congrFun ((Submodule.mem_bot (R := ZMod p)).mp
    (hUW.disjoint.le_bot ⟨Submodule.subset_span (Set.mem_singleton e₀), hdiff_W⟩)) 0)
end PositiveCharacteristicFailure
end Matrix.GeneralLinearGroup
end
