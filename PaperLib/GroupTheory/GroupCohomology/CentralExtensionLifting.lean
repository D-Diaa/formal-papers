module

public import PaperLib.GroupTheory.GroupCohomology.AbelianH2Splitting
public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.Topology.Algebra.GroupExtension.Cohomology

import Mathlib.Algebra.Module.ZMod
import TauCeti.GroupTheory.GroupExtension.Splitting

/-!
# Exponent-$p$ Central Extension Splitting, Lifting Criteria, and Alternating Extensions

Building on `PaperLib.GroupTheory.GroupCohomology.AbelianH2Splitting`, we establish the
exponent-$p$ central extension splitting theorem, abstract and continuous/profinite central
extension lifting criteria, and the explicit exponent-$p$ class-$\le 2$ nilpotent central extension
associated to any alternating map over $\mathbb{Z}/p\mathbb{Z}$, illustrated by the discrete
Heisenberg group of order $3^3 = 27$.

## Main declarations

* `TauCeti.GroupExtension.cohomologyClass_factorSet_mem_range_canonicalSplittingH2`.
* `TauCeti.FactorSet.continuous_comap`,
  `TauCeti.GroupExtension.exists_lift_iff_cohomologyClass_comap_eq_zero`,
  `TauCeti.GroupExtension.exists_continuous_lift_iff_exists_continuous_coboundary`,
  `TauCeti.GroupExtension.exists_continuous_lift_iff_contCohomologyClass_comap_eq_zero`.
* `groupCohomology.altHalfFactorSet`, `groupCohomology.centralExtensionOfAlt`,
  `groupCohomology.centralExtensionOfAlt_inl_range_le_center`,
  `groupCohomology.centralExtensionOfAlt_pow_eq_one`,
  `groupCohomology.centralExtensionOfAlt_isNilpotent`,
  `groupCohomology.centralExtensionOfAlt_nilpotencyClass_le_two`,
  `groupCohomology.altZModToInt`, `groupCohomology.centralExtensionOfAlt_commutator`,
  `groupCohomology.centralExtensionOfAlt_cohomologyClass`,
  `groupCohomology.heisenbergAlt3`, `groupCohomology.heisenbergExtension3`,
  `groupCohomology.natCard_heisenbergExtension3`,
  `groupCohomology.heisenbergExtension3_noncomm_and_cohomologyClass_ne_zero`.
-/

public section

open scoped commutatorElement
open TauCeti

section AltHelpers

private lemma alt2_map_add_left {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (x₁ x₂ y : M) :
    γ ![x₁ + x₂, y] = γ ![x₁, y] + γ ![x₂, y] := by
  have hu (z : M) : Function.update ![0, y] (0 : Fin 2) z = ![z, y] := by
    ext i; fin_cases i <;> rfl
  simpa only [hu] using γ.map_update_add ![0, y] (0 : Fin 2) x₁ x₂

private lemma alt2_map_add_right {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (x y₁ y₂ : M) :
    γ ![x, y₁ + y₂] = γ ![x, y₁] + γ ![x, y₂] := by
  have hu (z : M) : Function.update ![x, 0] (1 : Fin 2) z = ![x, z] := by
    ext i; fin_cases i <;> rfl
  simpa only [hu] using γ.map_update_add ![x, 0] (1 : Fin 2) y₁ y₂

private lemma alt2_map_smul_left {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (r : R) (x y : M) :
    γ ![r • x, y] = r • γ ![x, y] := by
  have hu (z : M) : Function.update ![x, y] (0 : Fin 2) z = ![z, y] := by
    ext i; fin_cases i <;> rfl
  simpa only [hu] using γ.map_update_smul ![x, y] (0 : Fin 2) r x

private lemma alt2_map_smul_right {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (r : R) (x y : M) :
    γ ![x, r • y] = r • γ ![x, y] := by
  have hu (z : M) : Function.update ![x, y] (1 : Fin 2) z = ![x, z] := by
    ext i; fin_cases i <;> rfl
  simpa only [hu] using γ.map_update_smul ![x, y] (1 : Fin 2) r y

private lemma alt2_map_swap {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (x y : M) :
    γ ![y, x] = -γ ![x, y] := by
  have hcomp : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by ext i; fin_cases i <;> rfl
  simpa only [hcomp] using γ.map_swap ![x, y] (i := (0 : Fin 2)) (j := (1 : Fin 2)) Fin.zero_ne_one

private lemma alt2_map_self {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (x : M) :
    γ ![x, x] = 0 :=
  γ.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl Fin.zero_ne_one

private def mkAlt2 {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M → M → N)
    (hadd₁ : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hadd₂ : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmul₁ : ∀ (r : R) x y, f (r • x) y = r • f x y)
    (hsmul₂ : ∀ (r : R) x y, f x (r • y) = r • f x y)
    (hdiag : ∀ x, f x x = 0) : AlternatingMap R M N (Fin 2) where
  toFun v := f (v 0) (v 1)
  map_update_add' := by
    intro hdec v i x y
    have : hdec = instDecidableEqFin 2 := Subsingleton.elim _ _; subst this
    fin_cases i
    · change f (Function.update v 0 (x + y) 0) (Function.update v 0 (x + y) 1) =
        f (Function.update v 0 x 0) (Function.update v 0 x 1) +
          f (Function.update v 0 y 0) (Function.update v 0 y 1)
      simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm]
      exact hadd₁ x y (v 1)
    · change f (Function.update v 1 (x + y) 0) (Function.update v 1 (x + y) 1) =
        f (Function.update v 1 x 0) (Function.update v 1 x 1) +
          f (Function.update v 1 y 0) (Function.update v 1 y 1)
      simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one]
      exact hadd₂ (v 0) x y
  map_update_smul' := by
    intro hdec v i r x
    have : hdec = instDecidableEqFin 2 := Subsingleton.elim _ _; subst this
    fin_cases i
    · change f (Function.update v 0 (r • x) 0) (Function.update v 0 (r • x) 1) =
        r • f (Function.update v 0 x 0) (Function.update v 0 x 1)
      simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm]
      exact hsmul₁ r x (v 1)
    · change f (Function.update v 1 (r • x) 0) (Function.update v 1 (r • x) 1) =
        r • f (Function.update v 1 x 0) (Function.update v 1 x 1)
      simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one]
      exact hsmul₂ r (v 0) x
  map_eq_zero_of_eq' v i j hv hij := by
    have hv01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hv
      · exact hv.symm
      · exact (hij rfl).elim
    rw [hv01, hdiag]

end AltHelpers

/-! ### 1. Exponent-$p$ Central Extension Splitting -/

namespace TauCeti.GroupExtension

section ExponentPCentral

private theorem isMulCoboundary₂_of_symmetric_of_axes {p n : ℕ}
    {B : Type} [CommGroup B] [MulDistribMulAction (Multiplicative (Fin n → ZMod p)) B]
    (htriv : ∀ (a : Multiplicative (Fin n → ZMod p)) (b : B), a • b = b)
    (α : FactorSet (Multiplicative (Fin n → ZMod p)) B) (hsymm : α.IsSymmetric)
    (haxes : ∀ i : Fin n, ∃ e : Multiplicative (ZMod p) →* α.Extension,
      ∀ x : Multiplicative (ZMod p),
        α.groupExtension.rightHom (e x) =
          Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd x))) :
    α.cohomologyClass = 0 := by
  have hcomm : ∀ x y : α.Extension, x * y = y * x :=
    (FactorSet.isSymmetric_iff_forall_mul_comm α htriv).mp hsymm
  let _ : CommGroup α.Extension :=
    { (inferInstance : Group α.Extension) with mul_comm := hcomm }
  choose e he using haxes
  let s : Multiplicative (Fin n → ZMod p) →* α.Extension :=
    { toFun a := ∏ i : Fin n, e i (Multiplicative.ofAdd (Multiplicative.toAdd a i))
      map_one' := by simp
      map_mul' a₁ a₂ := by
        simp only [toAdd_mul, Pi.add_apply, ofAdd_add, map_mul, Finset.prod_mul_distrib] }
  have hs : ∀ a, α.groupExtension.rightHom (s a) = a := by
    intro a
    change α.groupExtension.rightHom
      (∏ i : Fin n, e i (Multiplicative.ofAdd (Multiplicative.toAdd a i))) = a
    rw [map_prod]
    apply Multiplicative.toAdd.injective; ext j
    simp only [he, toAdd_prod, Finset.sum_apply, toAdd_ofAdd, Pi.single_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  exact FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero.mp
    ⟨_root_.GroupExtension.Splitting.mk s hs⟩

private theorem cohomologyClass_factorSet_mem_range_of_module {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {A B : Type} [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    [MulDistribMulAction A B]
    (htriv : ∀ (a : A) (b : B), a • b = b)
    [Module (ZMod p) (Additive A)] (hexpB : ∀ b : B, b ^ p = 1)
    {E : Type*} [Group E] (S : GroupExtension B E A) (hact : InducesAction S)
    (hexpE : ∀ e : E, e ^ p = 1) (σ : S.Section) (hσ : σ 1 = 1) :
    (factorSet σ hσ hact).cohomologyClass ∈
      Set.range (groupCohomology.canonicalSplittingH2 htriv
        (groupCohomology.bijective_mul_self_of_odd_natCard
          (groupCohomology.odd_natCard_of_pow_prime_eq_one hp hexpB))) := by
  classical
  have h2B := groupCohomology.bijective_mul_self_of_odd_natCard
    (groupCohomology.odd_natCard_of_pow_prime_eq_one hp hexpB)
  rw [groupCohomology.mem_range_canonicalSplittingH2_iff]
  apply Subtype.ext
  rw [groupCohomology.coe_symmetricPartH2, AddSubgroup.coe_zero]
  set α := factorSet σ hσ hact
  set β := groupCohomology.halfFactorSet htriv h2B (α.commutatorAlt htriv)
  have hsymm : (α / β).IsSymmetric := by
    rw [← FactorSet.commutatorAlt_eq_zero_iff (α / β) htriv]
    have hω := groupCohomology.commutatorMap_cohomologyClass htriv (α / β)
    rw [FactorSet.cohomologyClass_div, map_sub, groupCohomology.commutatorMap_cohomologyClass,
      ← groupCohomology.canonicalSplittingH2_def,
      groupCohomology.commutatorMap_canonicalSplittingH2, sub_self] at hω
    exact hω.symm
  have : Finite (Additive A) := Finite.of_equiv A Additive.ofMul
  let b := Module.finBasis (ZMod p) (Additive A)
  let n := Module.finrank (ZMod p) (Additive A)
  let eLin : (Fin n → ZMod p) ≃ₗ[ZMod p] Additive A := b.equivFun.symm
  let eA : Multiplicative (Fin n → ZMod p) ≃* A :=
    { toFun x := Additive.toMul (eLin (Multiplicative.toAdd x))
      invFun a := Multiplicative.ofAdd (eLin.symm (Additive.ofMul a))
      left_inv x := by simp
      right_inv a := by simp
      map_mul' x y := by simp }
  let _ : MulDistribMulAction (Multiplicative (Fin n → ZMod p)) B :=
    TauCeti.trivialMulDistribMulAction _ _
  have htrivN : ∀ (x : Multiplicative (Fin n → ZMod p)) (m : B), x • m = m :=
    TauCeti.trivialMulDistribMulAction_smul
  let α' : FactorSet (Multiplicative (Fin n → ZMod p)) B :=
    (α / β).comap eA.toMonoidHom fun x m ↦ by rw [htrivN, htriv]
  have hα'_symm : α'.IsSymmetric := by
    rw [FactorSet.isSymmetric_iff] at hsymm ⊢
    intro x y
    simpa only [α', FactorSet.comap_apply, MulEquiv.coe_toMonoidHom] using hsymm (eA x) (eA y)
  have hα'_zero : α'.cohomologyClass = 0 := by
    refine isMulCoboundary₂_of_symmetric_of_axes htrivN α' hα'_symm fun i ↦ ?_
    let ι : Multiplicative (ZMod p) →* Multiplicative (Fin n → ZMod p) :=
      { toFun x := Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd x))
        map_one' := by simp
        map_mul' x y := by simp [Pi.single_add] }
    have hι_eval (x : Multiplicative (ZMod p)) :
        Additive.ofMul (eA (ι x)) = (Multiplicative.toAdd x) • b i := by
      change eLin (Pi.single i (Multiplicative.toAdd x)) = (Multiplicative.toAdd x) • b i
      apply b.equivFun.injective; ext j; simp [eLin, Pi.single_apply]
    have hβ_axis (x y : Multiplicative (ZMod p)) : β (eA (ι x), eA (ι y)) = 1 := by
      simp only [β, groupCohomology.halfFactorSet_apply]
      have h0 : α.commutatorAlt htriv
          ![Additive.ofMul (eA (ι x)), Additive.ofMul (eA (ι y))] = 0 := by
        rw [hι_eval x, hι_eval y]
        have hrx : (Multiplicative.toAdd x) • b i = ((Multiplicative.toAdd x).val : ℤ) • b i := by
          rw [← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_zmod_val]
        have hry : (Multiplicative.toAdd y) • b i = ((Multiplicative.toAdd y).val : ℤ) • b i := by
          rw [← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hrx, hry, alt2_map_smul_left, alt2_map_smul_right, alt2_map_self, smul_zero, smul_zero]
      rw [h0, toMul_zero, map_one]
    let a₀ : A := eA (ι (Multiplicative.ofAdd 1))
    obtain ⟨e₀, he₀⟩ := S.rightHom_surjective a₀
    let eEquiv := factorSetToGroupExtensionEquiv σ hσ hact
    let z₀ : α.Extension := eEquiv.symm e₀
    have hz₀_right : z₀.right = a₀ := by
      simpa [z₀, eEquiv, he₀] using _root_.GroupExtension.Equiv.rightHom_map eEquiv.symm e₀
    have hz₀_pow : z₀ ^ p = 1 := eEquiv.injective (by simp [z₀, hexpE e₀])
    let w₀ : α'.Extension := ⟨z₀.left, ι (Multiplicative.ofAdd 1)⟩
    have hw₀_pow (k : ℕ) : (w₀ ^ k).left = (z₀ ^ k).left ∧
        (w₀ ^ k).right = ι (Multiplicative.ofAdd (k : ZMod p)) := by
      induction k with
      | zero => simp [w₀]
      | succ k ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ, pow_succ, FactorSet.Extension.mul_left, FactorSet.Extension.mul_left,
            htrivN, htriv, ih.1, ih.2, hz₀_right]
          have hzr : (z₀ ^ k).right = eA (ι (Multiplicative.ofAdd (k : ZMod p))) := by
            rw [← FactorSet.rightHom_apply α (z₀ ^ k), map_pow, FactorSet.rightHom_apply,
              hz₀_right]
            dsimp only [a₀]
            rw [← map_pow eA, ← map_pow ι, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
          rw [hzr]
          change (z₀ ^ k).left * z₀.left *
            (α (eA (ι (Multiplicative.ofAdd (k : ZMod p))), a₀) /
              β (eA (ι (Multiplicative.ofAdd (k : ZMod p))), eA (ι (Multiplicative.ofAdd 1)))) = _
          rw [hβ_axis, div_one]
        · rw [pow_succ, FactorSet.Extension.mul_right, ih.2, ← map_mul, ← ofAdd_add, Nat.cast_succ]
    have hw₀_p : w₀ ^ p = 1 := by
      ext
      · rw [(hw₀_pow p).1, hz₀_pow]; rfl
      · rw [(hw₀_pow p).2, ZMod.natCast_self, ofAdd_zero, map_one]; rfl
    let liftHom : Multiplicative (ZMod p) →* α'.Extension :=
      { toFun x := w₀ ^ (Multiplicative.toAdd x).val
        map_one' := by simp
        map_mul' x y := by
          simp only [toAdd_mul, ZMod.val_add]
          rw [← pow_add]
          have hmod := Nat.div_add_mod
            ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) p
          conv_rhs => rw [← hmod, pow_add, pow_mul, hw₀_p, one_pow, one_mul] }
    refine ⟨liftHom, fun x ↦ ?_⟩
    rw [FactorSet.groupExtension_rightHom, FactorSet.rightHom_apply]
    change (w₀ ^ (Multiplicative.toAdd x).val).right = ι x
    rw [(hw₀_pow _).2, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hdiv_zero : (α / β).cohomologyClass = 0 := by
    have hcomp : α'.comap eA.symm.toMonoidHom (fun a m ↦ by rw [htriv, htrivN]) = α / β := by
      ext ⟨a₁, a₂⟩; simp [α']
    rw [← hcomp, FactorSet.cohomologyClass_comap, hα'_zero, map_zero]
  simpa [α, β, groupCohomology.canonicalSplittingH2_def,
    groupCohomology.commutatorMap_cohomologyClass] using hdiv_zero

/-- **Exponent-$p$ central extension theorem**: let $p$ be an odd prime, let $A$ and $B$ be finite
abelian groups of exponent $p$ with trivial $A$-action on $B$, and let
$S : 1 \to B \to E \to A \to 1$ be a central extension whose total group $E$ has exponent $p$.
Then the cohomology class $[S]$ lies in the range of the canonical splitting $s_B$ (equivalently,
its symmetric `Ext¹_ab` component vanishes). -/
theorem cohomologyClass_factorSet_mem_range_canonicalSplittingH2 {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {A B : Type} [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    [MulDistribMulAction A B]
    (htriv : ∀ (a : A) (b : B), a • b = b)
    (hexpA : ∀ a : A, a ^ p = 1) (hexpB : ∀ b : B, b ^ p = 1)
    {E : Type*} [Group E] (S : GroupExtension B E A) (hact : InducesAction S)
    (hexpE : ∀ e : E, e ^ p = 1) (σ : S.Section) (hσ : σ 1 = 1) :
    (factorSet σ hσ hact).cohomologyClass ∈
      Set.range (groupCohomology.canonicalSplittingH2 htriv
        (groupCohomology.bijective_mul_self_of_odd_natCard
          (groupCohomology.odd_natCard_of_pow_prime_eq_one hp hexpB))) := by
  let instMod : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule fun x ↦ by
    apply Additive.toMul.injective
    simpa [toMul_nsmul] using hexpA (Additive.toMul x)
  exact @cohomologyClass_factorSet_mem_range_of_module p _ hp A B _ _ _ _ _ htriv instMod hexpB
    E _ S hact hexpE σ hσ

end ExponentPCentral

end TauCeti.GroupExtension

/-! ### 2. Central Extension Lifting Criterion (Abstract, Topological, and Profinite) -/

namespace TauCeti.FactorSet

/-- Contravariant pullback of a continuous factor set along a continuous group homomorphism is
continuous. -/
theorem continuous_comap {G M G' : Type*} [Group G] [CommGroup M] [Group G']
    [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace G']
    [MulDistribMulAction G M] [MulDistribMulAction G' M]
    {α : FactorSet G M} (hα : Continuous ⇑α) {f : G' →* G} (hf : Continuous f)
    (hsmul : ∀ (g' : G') (m : M), g' • m = f g' • m) :
    Continuous ⇑(α.comap f hsmul) := by
  rw [FactorSet.comap_def]; exact hα.comp (hf.prodMap hf)

end TauCeti.FactorSet

namespace TauCeti.GroupExtension

section AbstractLifting

variable {A B Γ : Type} [Group A] [CommGroup B] [Group Γ]
  [MulDistribMulAction A B] [MulDistribMulAction Γ B]
  {E : Type*} [Group E]

/-- **Abstract central extension lifting criterion**: for a central extension
`S : GroupExtension B E A` (inducing the trivial action of `A` on `B`) and any group `Γ` with
trivial action on `B`, a homomorphism `ξ : Γ →* A` lifts to `ξLift : Γ →* E`
(`S.rightHom.comp ξLift = ξ`) if and only if the pulled-back cohomology class `comap ξ [S]`
vanishes in `H²(Γ, B)`. -/
theorem exists_lift_iff_cohomologyClass_comap_eq_zero
    (htrivA : ∀ (a : A) (b : B), a • b = b) (htrivΓ : ∀ (g : Γ) (b : B), g • b = b)
    (S : GroupExtension B E A) (hact : InducesAction S) (σ : S.Section) (hσ : σ 1 = 1)
    (ξ : Γ →* A) :
    (∃ ξLift : Γ →* E, S.rightHom.comp ξLift = ξ) ↔
      groupCohomology.map ξ (Rep.resOfMulDistribMulActionHom ξ fun g b ↦ by
        rw [htrivΓ, htrivA]) 2 (factorSet σ hσ hact).cohomologyClass = 0 := by
  have hsmul : ∀ (g : Γ) (b : B), g • b = ξ g • b := fun g b ↦ by rw [htrivΓ, htrivA]
  rw [← cohomologyClass_factorSet_pullback σ hσ hact ξ hsmul,
    ← FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero,
    (factorSetToGroupExtensionEquiv (σ.pullback ξ) ((σ.pullback_one_eq_one_iff ξ).mpr hσ)
      (hact.pullback ξ hsmul)).nonempty_splitting_iff]
  constructor
  · rintro ⟨ξLift, hξLift⟩
    refine ⟨_root_.GroupExtension.Splitting.mk
      (S.pullbackLift ξ ξLift (MonoidHom.id Γ) (by simpa using hξLift)) fun _ ↦ rfl⟩
  · rintro ⟨s⟩
    refine ⟨(S.pullbackFst ξ).comp s.toMonoidHom, MonoidHom.ext fun g ↦ ?_⟩
    simpa [MonoidHom.comp_apply] using S.rightHom_pullbackFst ξ (s g)

end AbstractLifting

section ContinuousLifting

variable {A B Γ : Type*} [Group A] [CommGroup B] [Group Γ]
  [TopologicalSpace A] [DiscreteTopology A]
  [TopologicalSpace B] [DiscreteTopology B]
  [TopologicalSpace Γ]
  [MulDistribMulAction A B] [MulDistribMulAction Γ B]
  {E : Type*} [Group E] [TopologicalSpace E] [DiscreteTopology E]

/-- **Continuous lifting criterion for discrete central extensions**: when `A, B, E` carry the
discrete topology and `Γ` is any topological space with group structure, a continuous homomorphism
`ξ : Γ →ₜ* A` lifts to a continuous homomorphism `ξLift : Γ →ₜ* E` if and only if the pulled-back
factor set `(factorSet σ hσ hact).comap ξ` is the coboundary of a continuous `1`-cochain `Γ → B`. -/
theorem exists_continuous_lift_iff_exists_continuous_coboundary
    (htrivA : ∀ (a : A) (b : B), a • b = b) (htrivΓ : ∀ (g : Γ) (b : B), g • b = b)
    (S : GroupExtension B E A) (hact : InducesAction S) (σ : S.Section) (hσ : σ 1 = 1)
    (ξ : Γ →ₜ* A) :
    (∃ ξLift : Γ →ₜ* E, S.rightHom.comp ξLift.toMonoidHom = ξ.toMonoidHom) ↔
      ∃ x : Γ → B, Continuous x ∧
        ∀ g₁ g₂ : Γ, g₁ • x g₂ / x (g₁ * g₂) * x g₁ =
          (factorSet σ hσ hact).comap ξ.toMonoidHom
            (fun g b ↦ by rw [htrivΓ, htrivA]) (g₁, g₂) := by
  have hcomp_cont : Continuous (fun g : Γ ↦ σ (ξ g)) :=
    continuous_of_discreteTopology.comp ξ.continuous
  have hcomm (g : Γ) (b : B) : σ (ξ g) * S.inl b = S.inl b * σ (ξ g) := by
    have hs := inl_smul σ hact (ξ g) b
    rw [htrivA] at hs
    calc σ (ξ g) * S.inl b = (σ (ξ g) * S.inl b * (σ (ξ g))⁻¹) * σ (ξ g) := by group
      _ = S.inl b * σ (ξ g) := by rw [← hs]
  have hfac (g₁ g₂ : Γ) : σ (ξ g₁) * σ (ξ g₂) =
      S.inl (factorSet σ hσ hact (ξ g₁, ξ g₂)) * σ (ξ (g₁ * g₂)) := by
    rw [map_mul, inl_factorSet]; group
  constructor
  · rintro ⟨ξLift, hξLift⟩
    have hmem (g : Γ) : σ (ξ g) * (ξLift g)⁻¹ ∈ S.inl.range := by
      have hξg : S.rightHom (ξLift g) = ξ g := DFunLike.congr_fun hξLift g
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        σ.rightHom_section, hξg, mul_inv_cancel]
    obtain ⟨x, hx_cont, hx_inl⟩ :
        ∃ x : Γ → B, Continuous x ∧ ∀ g : Γ, S.inl (x g) = σ (ξ g) * (ξLift g)⁻¹ := by
      let u : Γ → S.inl.range := fun g ↦ ⟨σ (ξ g) * (ξLift g)⁻¹, hmem g⟩
      have hf_mul : Continuous (fun p : E × E ↦ p.1 * p.2⁻¹) := continuous_of_discreteTopology
      have hu_val : Continuous (fun g : Γ ↦ σ (ξ g) * (ξLift g)⁻¹) :=
        hf_mul.comp (hcomp_cont.prodMk ξLift.continuous)
      exact ⟨fun g ↦ (MonoidHom.ofInjective S.inl_injective).symm (u g),
        continuous_of_discreteTopology.comp (Continuous.subtype_mk hu_val _),
        fun g ↦ MonoidHom.apply_ofInjective_symm S.inl_injective _⟩
    refine ⟨x, hx_cont, fun g₁ g₂ ↦ ?_⟩
    have hξLift_eq (g : Γ) : ξLift g = (S.inl (x g))⁻¹ * σ (ξ g) := by rw [hx_inl]; group
    have hstep : (S.inl (x (g₁ * g₂)))⁻¹ * σ (ξ (g₁ * g₂)) =
        (S.inl (x g₁))⁻¹ * (S.inl (x g₂))⁻¹ *
          S.inl (factorSet σ hσ hact (ξ g₁, ξ g₂)) * σ (ξ (g₁ * g₂)) := by
      calc (S.inl (x (g₁ * g₂)))⁻¹ * σ (ξ (g₁ * g₂))
          = ((S.inl (x g₁))⁻¹ * σ (ξ g₁)) * ((S.inl (x g₂))⁻¹ * σ (ξ g₂)) := by
            rw [← hξLift_eq, ← hξLift_eq, ← hξLift_eq, map_mul]
        _ = (S.inl (x g₁))⁻¹ * (σ (ξ g₁) * S.inl (x g₂)⁻¹) * σ (ξ g₂) := by
            rw [map_inv]; group
        _ = (S.inl (x g₁))⁻¹ * (S.inl (x g₂)⁻¹ * σ (ξ g₁)) * σ (ξ g₂) := by rw [hcomm]
        _ = (S.inl (x g₁))⁻¹ * S.inl (x g₂)⁻¹ * (σ (ξ g₁) * σ (ξ g₂)) := by group
        _ = (S.inl (x g₁))⁻¹ * (S.inl (x g₂))⁻¹ *
              S.inl (factorSet σ hσ hact (ξ g₁, ξ g₂)) * σ (ξ (g₁ * g₂)) := by
            rw [hfac, map_inv]; group
    have hcancel := mul_right_cancel hstep
    rw [← map_inv, ← map_inv, ← map_inv, ← map_mul, ← map_mul] at hcancel
    have hBa := sub_eq_zero.mpr (congrArg Additive.ofMul (S.inl_injective hcancel))
    simp only [FactorSet.comap_apply, htrivΓ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_div] at hBa ⊢
    rw [← @sub_eq_zero (Additive B) _]
    calc Additive.ofMul (x g₂) - Additive.ofMul (x (g₁ * g₂)) + Additive.ofMul (x g₁) -
          Additive.ofMul (factorSet σ hσ hact (ξ g₁, ξ g₂))
        = -Additive.ofMul (x (g₁ * g₂)) -
            (-Additive.ofMul (x g₁) + -Additive.ofMul (x g₂) +
              Additive.ofMul (factorSet σ hσ hact (ξ g₁, ξ g₂))) := by abel
      _ = 0 := hBa
  · rintro ⟨x, hx_cont, hx⟩
    have hx1 : x 1 = 1 := by simpa [htrivΓ] using hx 1 1
    let f : Γ →* E :=
      { toFun g := S.inl (x g)⁻¹ * σ (ξ g)
        map_one' := by simp [hx1, hσ]
        map_mul' g₁ g₂ := by
          have hM : (x (g₁ * g₂))⁻¹ =
              (x g₁)⁻¹ * (x g₂)⁻¹ * factorSet σ hσ hact (ξ g₁, ξ g₂) := by
            have hxg := hx g₁ g₂
            simp only [FactorSet.comap_apply, htrivΓ] at hxg
            apply Additive.ofMul.injective
            have hxga := sub_eq_zero.mpr (congrArg Additive.ofMul hxg)
            simp only [ofMul_mul, ofMul_div, ofMul_inv] at hxga ⊢
            rw [← @sub_eq_zero (Additive B) _]
            calc -Additive.ofMul (x (g₁ * g₂)) -
                  (-Additive.ofMul (x g₁) + -Additive.ofMul (x g₂) +
                    Additive.ofMul (factorSet σ hσ hact (ξ g₁, ξ g₂)))
                = Additive.ofMul (x g₂) - Additive.ofMul (x (g₁ * g₂)) + Additive.ofMul (x g₁) -
                    Additive.ofMul (factorSet σ hσ hact (ξ g₁, ξ g₂)) := by abel
              _ = 0 := hxga
          calc S.inl (x (g₁ * g₂))⁻¹ * σ (ξ (g₁ * g₂))
              = S.inl (x g₁)⁻¹ * S.inl (x g₂)⁻¹ *
                  (S.inl (factorSet σ hσ hact (ξ g₁, ξ g₂)) * σ (ξ (g₁ * g₂))) := by
                rw [hM, map_mul, map_mul]; group
            _ = S.inl (x g₁)⁻¹ * (S.inl (x g₂)⁻¹ * σ (ξ g₁)) * σ (ξ g₂) := by
                rw [← hfac]; group
            _ = S.inl (x g₁)⁻¹ * (σ (ξ g₁) * S.inl (x g₂)⁻¹) * σ (ξ g₂) := by rw [hcomm]
            _ = S.inl (x g₁)⁻¹ * σ (ξ g₁) * (S.inl (x g₂)⁻¹ * σ (ξ g₂)) := by group }
    have hf_mul : Continuous (fun p : E × E ↦ p.1 * p.2) := continuous_of_discreteTopology
    have hf_fst : Continuous (fun g : Γ ↦ S.inl (x g)⁻¹) :=
      (continuous_of_discreteTopology (f := fun b : B ↦ S.inl b⁻¹)).comp hx_cont
    have hf_cont : Continuous f := hf_mul.comp (hf_fst.prodMk hcomp_cont)
    refine ⟨⟨f, hf_cont⟩, MonoidHom.ext fun g ↦ ?_⟩
    simp [f, S.rightHom_inl]

/-- **Profinite / continuous $H^2$ lifting criterion**: when `Γ` is a topological group with
continuous multiplication and `A, B, E` are discrete (with continuous trivial `Γ`-action on `B`),
a continuous homomorphism `ξ : Γ →ₜ* A` lifts continuously to `E` if and only if the continuous
cohomology class of `(factorSet σ hσ hact).comap ξ` vanishes in
`TauCeti.ContCohomology.H2 Γ (Additive B)`. -/
theorem exists_continuous_lift_iff_contCohomologyClass_comap_eq_zero
    [ContinuousMul Γ] [ContinuousSMul Γ B]
    (htrivA : ∀ (a : A) (b : B), a • b = b) (htrivΓ : ∀ (g : Γ) (b : B), g • b = b)
    (S : GroupExtension B E A) (hact : InducesAction S) (σ : S.Section) (hσ : σ 1 = 1)
    (ξ : Γ →ₜ* A) :
    (∃ ξLift : Γ →ₜ* E, S.rightHom.comp ξLift.toMonoidHom = ξ.toMonoidHom) ↔
      ((factorSet σ hσ hact).comap ξ.toMonoidHom
          (fun g b ↦ by rw [htrivΓ, htrivA])).contCohomologyClass
        (FactorSet.continuous_comap continuous_of_discreteTopology ξ.continuous _) = 0 := by
  rw [exists_continuous_lift_iff_exists_continuous_coboundary htrivA htrivΓ S hact σ hσ ξ,
    FactorSet.contCohomologyClass_eq_zero_iff]

end ContinuousLifting

end TauCeti.GroupExtension

/-! ### 3. Explicit Exponent-$p$ Central Extension from an Alternating Map -/

namespace groupCohomology

section CentralExtensionOfAlt

attribute [local instance] TauCeti.trivialMulDistribMulAction

variable {p : ℕ} {A B : Type} [AddCommGroup A] [Module (ZMod p) A]
  [AddCommGroup B] [Module (ZMod p) B]

/-- Given an alternating map `c : AlternatingMap (ZMod p) A B (Fin 2)`, the factor set on
`Multiplicative A` with values in `Multiplicative B` given by
`(a₁, a₂) ↦ (2 : ZMod p)⁻¹ • c ![a₁, a₂]`. -/
def altHalfFactorSet (c : AlternatingMap (ZMod p) A B (Fin 2)) :
    FactorSet (Multiplicative A) (Multiplicative B) where
  toFun q := Multiplicative.ofAdd
    ((2 : ZMod p)⁻¹ • c ![Multiplicative.toAdd q.1, Multiplicative.toAdd q.2])
  isMulCocycle₂' a₁ a₂ a₃ := by
    simp only [TauCeti.trivialMulDistribMulAction_smul, ← ofAdd_add, toAdd_mul]
    congr 1; rw [alt2_map_add_left, alt2_map_add_right, smul_add, smul_add]; abel
  map_one_one' := by rw [toAdd_one, alt2_map_self, smul_zero, ofAdd_zero]

/-- Defining formula for `groupCohomology.altHalfFactorSet`. -/
theorem altHalfFactorSet_def (c : AlternatingMap (ZMod p) A B (Fin 2))
    (q : Multiplicative A × Multiplicative A) :
    altHalfFactorSet c q = Multiplicative.ofAdd
      ((2 : ZMod p)⁻¹ • c ![Multiplicative.toAdd q.1, Multiplicative.toAdd q.2]) := by rfl

@[simp, grind =] theorem altHalfFactorSet_apply (c : AlternatingMap (ZMod p) A B (Fin 2))
    (a₁ a₂ : Multiplicative A) :
    altHalfFactorSet c (a₁, a₂) = Multiplicative.ofAdd
      ((2 : ZMod p)⁻¹ • c ![Multiplicative.toAdd a₁, Multiplicative.toAdd a₂]) := by rfl

/-- The explicit central extension `1 → Multiplicative B → H → Multiplicative A → 1` associated to
an alternating map `c : AlternatingMap (ZMod p) A B (Fin 2)`. -/
def centralExtensionOfAlt (c : AlternatingMap (ZMod p) A B (Fin 2)) :
    GroupExtension (Multiplicative B) (altHalfFactorSet c).Extension (Multiplicative A) :=
  (altHalfFactorSet c).groupExtension

/-- Defining expression for `groupCohomology.centralExtensionOfAlt`. -/
theorem centralExtensionOfAlt_def (c : AlternatingMap (ZMod p) A B (Fin 2)) :
    centralExtensionOfAlt c = (altHalfFactorSet c).groupExtension := by rfl

@[simp] theorem centralExtensionOfAlt_inl (c : AlternatingMap (ZMod p) A B (Fin 2)) :
    (centralExtensionOfAlt c).inl = (altHalfFactorSet c).inl := by
  rw [centralExtensionOfAlt_def, FactorSet.groupExtension_inl]

@[simp] theorem centralExtensionOfAlt_rightHom (c : AlternatingMap (ZMod p) A B (Fin 2)) :
    (centralExtensionOfAlt c).rightHom = (altHalfFactorSet c).rightHom := by
  rw [centralExtensionOfAlt_def, FactorSet.groupExtension_rightHom]

/-- `centralExtensionOfAlt c` is a central extension: the image of `Multiplicative B` lies in the
center of `(altHalfFactorSet c).Extension`. -/
theorem centralExtensionOfAlt_inl_range_le_center (c : AlternatingMap (ZMod p) A B (Fin 2)) :
    (centralExtensionOfAlt c).inl.range ≤ Subgroup.center (altHalfFactorSet c).Extension := by
  rw [centralExtensionOfAlt_inl]
  exact (altHalfFactorSet c).inl_range_le_center TauCeti.trivialMulDistribMulAction_smul

/-- For any `c : AlternatingMap (ZMod p) A B (Fin 2)`, the total group of `centralExtensionOfAlt c`
has exponent `p`. -/
theorem centralExtensionOfAlt_pow_eq_one (c : AlternatingMap (ZMod p) A B (Fin 2))
    (x : (altHalfFactorSet c).Extension) : x ^ p = 1 := by
  have hpow (k : ℕ) : (x ^ k).left = x.left ^ k ∧ (x ^ k).right = x.right ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ, pow_succ, FactorSet.Extension.mul_left,
          TauCeti.trivialMulDistribMulAction_smul, ih.1, ih.2, altHalfFactorSet_apply]
        have h0 : c ![Multiplicative.toAdd (x.right ^ k), Multiplicative.toAdd x.right] = 0 := by
          rw [toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), alt2_map_smul_left, alt2_map_self,
            smul_zero]
        rw [h0, smul_zero, ofAdd_zero, mul_one]
      · rw [pow_succ, pow_succ, FactorSet.Extension.mul_right, ih.2]
  ext
  · rw [(hpow p).1, FactorSet.Extension.one_left]; apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  · rw [(hpow p).2, FactorSet.Extension.one_right]; apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

/-- The total group of `centralExtensionOfAlt c` is nilpotent. -/
theorem centralExtensionOfAlt_isNilpotent (c : AlternatingMap (ZMod p) A B (Fin 2)) :
    Group.IsNilpotent (altHalfFactorSet c).Extension := by
  have hker : (centralExtensionOfAlt c).rightHom.ker ≤
      Subgroup.center (altHalfFactorSet c).Extension := by
    rw [← (centralExtensionOfAlt c).range_inl_eq_ker_rightHom]
    exact centralExtensionOfAlt_inl_range_le_center c
  exact Subgroup.isNilpotent_of_ker_le_center (centralExtensionOfAlt c).rightHom hker

/-- The nilpotency class of `(altHalfFactorSet c).Extension` is at most `2`. -/
theorem centralExtensionOfAlt_nilpotencyClass_le_two (c : AlternatingMap (ZMod p) A B (Fin 2)) :
    Group.nilpotencyClass (altHalfFactorSet c).Extension ≤ 2 := by
  have hker : (centralExtensionOfAlt c).rightHom.ker ≤
      Subgroup.center (altHalfFactorSet c).Extension := by
    rw [← (centralExtensionOfAlt c).range_inl_eq_ker_rightHom]
    exact centralExtensionOfAlt_inl_range_le_center c
  have h1 := Group.nilpotencyClass_le_of_ker_le_center (centralExtensionOfAlt c).rightHom hker
  have h2 : Group.nilpotencyClass (Multiplicative A) ≤ 1 := CommGroup.nilpotencyClass_le_one
  omega

/-- View a `ZMod p`-alternating map `c : AlternatingMap (ZMod p) A B (Fin 2)` as a `ℤ`-alternating
map `AlternatingMap ℤ (Additive (Multiplicative A)) (Additive (Multiplicative B)) (Fin 2)`. -/
def altZModToInt (c : AlternatingMap (ZMod p) A B (Fin 2)) :
    AlternatingMap ℤ (Additive (Multiplicative A)) (Additive (Multiplicative B)) (Fin 2) :=
  mkAlt2
    (fun x y ↦ Additive.ofMul (Multiplicative.ofAdd
      (c ![Multiplicative.toAdd (Additive.toMul x), Multiplicative.toAdd (Additive.toMul y)])))
    (fun x₁ x₂ y ↦ by rw [toMul_add, toAdd_mul, alt2_map_add_left, ofAdd_add, ofMul_mul])
    (fun x y₁ y₂ ↦ by rw [toMul_add, toAdd_mul, alt2_map_add_right, ofAdd_add, ofMul_mul])
    (fun n x y ↦ by
      rw [toMul_zsmul, toAdd_zpow, ← Int.cast_smul_eq_zsmul (ZMod p), alt2_map_smul_left,
        Int.cast_smul_eq_zsmul, ofAdd_zsmul, ofMul_zpow])
    (fun n x y ↦ by
      rw [toMul_zsmul, toAdd_zpow, ← Int.cast_smul_eq_zsmul (ZMod p), alt2_map_smul_right,
        Int.cast_smul_eq_zsmul, ofAdd_zsmul, ofMul_zpow])
    (fun x ↦ by rw [alt2_map_self, ofAdd_zero, ofMul_one])

/-- Defining formula for `groupCohomology.altZModToInt`. -/
theorem altZModToInt_def (c : AlternatingMap (ZMod p) A B (Fin 2))
    (v : Fin 2 → Additive (Multiplicative A)) :
    altZModToInt c v = Additive.ofMul (Multiplicative.ofAdd
      (c ![Multiplicative.toAdd (Additive.toMul (v 0)),
        Multiplicative.toAdd (Additive.toMul (v 1))])) := by rfl

@[simp, grind =] theorem altZModToInt_apply (c : AlternatingMap (ZMod p) A B (Fin 2))
    (v : Fin 2 → Additive (Multiplicative A)) :
    altZModToInt c v = Additive.ofMul (Multiplicative.ofAdd
      (c ![Multiplicative.toAdd (Additive.toMul (v 0)),
        Multiplicative.toAdd (Additive.toMul (v 1))])) := by rfl

/-- For an odd prime `p`, the commutator in `(altHalfFactorSet c).Extension` equals `c`. -/
theorem centralExtensionOfAlt_commutator [Fact p.Prime] (hp : p ≠ 2)
    (c : AlternatingMap (ZMod p) A B (Fin 2)) (x y : (altHalfFactorSet c).Extension) :
    ⁅x, y⁆ = (centralExtensionOfAlt c).inl (Multiplicative.ofAdd
      (c ![Multiplicative.toAdd x.right, Multiplicative.toAdd y.right])) := by
  have h2ne : (2 : ZMod p) ≠ 0 := (isUnit_two_zmod hp).ne_zero
  rw [centralExtensionOfAlt_inl,
    FactorSet.commutatorElement_eq_inl _ TauCeti.trivialMulDistribMulAction_smul]
  congr 1; simp only [altHalfFactorSet_apply, ← ofAdd_sub]; congr 1
  rw [alt2_map_swap c (Multiplicative.toAdd x.right) (Multiplicative.toAdd y.right),
    smul_neg, sub_neg_eq_add, ← add_smul, ← two_mul, mul_inv_cancel₀ h2ne, one_smul]

/-- For an odd prime `p`, the cohomology class of `centralExtensionOfAlt c` equals
`canonicalSplittingH2` applied to `altZModToInt c`. -/
theorem centralExtensionOfAlt_cohomologyClass [Fact p.Prime] (hp : p ≠ 2)
    (c : AlternatingMap (ZMod p) A B (Fin 2)) :
    (altHalfFactorSet c).cohomologyClass =
      canonicalSplittingH2 TauCeti.trivialMulDistribMulAction_smul
        (bijective_mul_self_of_isUnit_two (M := B) (isUnit_two_zmod hp))
        (altZModToInt c) := by
  have h2u : IsUnit (2 : ZMod p) := isUnit_two_zmod hp
  rw [canonicalSplittingH2_def]; congr 1; ext ⟨a₁, a₂⟩
  simp only [altHalfFactorSet_apply, halfFactorSet_apply, altZModToInt_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, toMul_ofMul]
  have hsq : Multiplicative.ofAdd ((2 : ZMod p)⁻¹ •
      c ![Multiplicative.toAdd a₁, Multiplicative.toAdd a₂]) *
      Multiplicative.ofAdd ((2 : ZMod p)⁻¹ •
      c ![Multiplicative.toAdd a₁, Multiplicative.toAdd a₂]) =
      Multiplicative.ofAdd (c ![Multiplicative.toAdd a₁, Multiplicative.toAdd a₂]) := by
    rw [← ofAdd_add, ← add_smul, ← two_mul, mul_inv_cancel₀ h2u.ne_zero, one_smul]
  rw [← hsq, halfMulEquiv_apply_mul_self]

/-! ### 4. Concrete Witness: Discrete Heisenberg Group of Order $3^3 = 27$ -/

/-- The standard symplectic determinant pairing `(x, y) ↦ x 0 * y 1 - y 0 * x 1` on
`Fin 2 → ZMod 3`. -/
def heisenbergAlt3 : AlternatingMap (ZMod 3) (Fin 2 → ZMod 3) (ZMod 3) (Fin 2) :=
  mkAlt2 (fun x y ↦ x 0 * y 1 - y 0 * x 1)
    (fun x₁ x₂ y ↦ by simp only [Pi.add_apply]; ring)
    (fun x y₁ y₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun r x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun r x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x ↦ sub_self _)

/-- Defining formula for `groupCohomology.heisenbergAlt3`. -/
theorem heisenbergAlt3_def (v : Fin 2 → Fin 2 → ZMod 3) :
    heisenbergAlt3 v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by rfl

@[simp, grind =] theorem heisenbergAlt3_apply (v : Fin 2 → Fin 2 → ZMod 3) :
    heisenbergAlt3 v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by rfl

/-- The discrete **Heisenberg central extension of order $3^3 = 27$** and exponent $3$, built from
`heisenbergAlt3` via `centralExtensionOfAlt`. -/
def heisenbergExtension3 :
    GroupExtension (Multiplicative (ZMod 3))
      (altHalfFactorSet heisenbergAlt3).Extension (Multiplicative (Fin 2 → ZMod 3)) :=
  centralExtensionOfAlt heisenbergAlt3

/-- Defining expression for `groupCohomology.heisenbergExtension3`. -/
theorem heisenbergExtension3_def :
    heisenbergExtension3 = centralExtensionOfAlt heisenbergAlt3 := by rfl

/-- The total group of `heisenbergExtension3` has cardinality $3^3 = 27$. -/
theorem natCard_heisenbergExtension3 :
    Nat.card (altHalfFactorSet heisenbergAlt3).Extension = 27 := by
  rw [Nat.card_congr (FactorSet.Extension.equivProd _), Nat.card_prod]
  have hB : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd]; simp
  have hA : Nat.card (Multiplicative (Fin 2 → ZMod 3)) = 9 := by
    rw [Nat.card_congr Multiplicative.toAdd]; simp
  rw [hB, hA]

/-- The discrete Heisenberg group of order $27$ is `[Nontrivial]`. -/
instance instNontrivialHeisenbergExtension3 :
    Nontrivial (altHalfFactorSet heisenbergAlt3).Extension := by
  refine ⟨⟨1, Multiplicative.ofAdd ![0, 0]⟩, ⟨1, Multiplicative.ofAdd ![1, 0]⟩, fun h ↦ ?_⟩
  have hr := congrArg (fun z : (altHalfFactorSet heisenbergAlt3).Extension ↦
    Multiplicative.toAdd z.right 0) h
  simp at hr

/-- **Non-commutativity and non-split cohomology class of the order-$27$ Heisenberg extension**:
`heisenbergExtension3` has exponent $3$, non-abelian total group (`∃ x y, ⁅x, y⁆ ≠ 1`), and
non-zero cohomology class outside `symmetricH2`. -/
theorem heisenbergExtension3_noncomm_and_cohomologyClass_ne_zero :
    (∀ x : (altHalfFactorSet heisenbergAlt3).Extension, x ^ 3 = 1) ∧
    (∃ x y : (altHalfFactorSet heisenbergAlt3).Extension, ⁅x, y⁆ ≠ 1) ∧
    (altHalfFactorSet heisenbergAlt3).cohomologyClass ∉
      symmetricH2 (Multiplicative (Fin 2 → ZMod 3)) (Multiplicative (ZMod 3)) ∧
    (altHalfFactorSet heisenbergAlt3).cohomologyClass ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let x₀ : (altHalfFactorSet heisenbergAlt3).Extension := ⟨1, Multiplicative.ofAdd ![1, 0]⟩
  let y₀ : (altHalfFactorSet heisenbergAlt3).Extension := ⟨1, Multiplicative.ofAdd ![0, 1]⟩
  have hx0 : ⁅x₀, y₀⁆ ≠ 1 := by
    rw [centralExtensionOfAlt_commutator (by decide : (3 : ℕ) ≠ 2) heisenbergAlt3]
    intro h1
    have hl := congrArg (fun z : (altHalfFactorSet heisenbergAlt3).Extension ↦
      Multiplicative.toAdd z.left) h1
    simp [x₀, y₀, centralExtensionOfAlt_inl] at hl
  have hnotSymm : (altHalfFactorSet heisenbergAlt3).cohomologyClass ∉
      symmetricH2 (Multiplicative (Fin 2 → ZMod 3)) (Multiplicative (ZMod 3)) := by
    rw [← ker_commutatorMap TauCeti.trivialMulDistribMulAction_smul, AddMonoidHom.mem_ker,
      centralExtensionOfAlt_cohomologyClass (by decide : (3 : ℕ) ≠ 2),
      commutatorMap_canonicalSplittingH2]
    intro h0
    have hev := congrArg (fun z : Additive (Multiplicative (ZMod 3)) ↦
      Multiplicative.toAdd (Additive.toMul z))
      (DFunLike.congr_fun h0 ![Additive.ofMul (Multiplicative.ofAdd ![1, 0]),
        Additive.ofMul (Multiplicative.ofAdd ![0, 1])])
    simp at hev
  exact ⟨centralExtensionOfAlt_pow_eq_one heisenbergAlt3,
    ⟨x₀, y₀, hx0⟩, hnotSymm, fun hzero ↦ hnotSymm (hzero ▸ zero_mem _)⟩

end CentralExtensionOfAlt

end groupCohomology
