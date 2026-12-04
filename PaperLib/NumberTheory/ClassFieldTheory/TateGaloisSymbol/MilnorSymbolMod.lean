/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import TauCeti.RingTheory.QuotSMulTop
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Functoriality, Mod-$m$ Quotients, and Finite-Field Vanishing for $K_2^{\mathrm{M}}$

For an arbitrary field $F$, this module develops the functorial, Galois-equivariant, mod-$m$
quotient, divisible tensor-twist, and finite-field vanishing theory of Milnor's second $K$-group
$K_2^{\mathrm{M}}(F)$ underlying Tate's Galois symbol on number fields:

1. **Covariant functoriality and Galois module action**: `milnorK2Map`, `milnorK2Map_symbol`,
   `milnorK2Map_id`, `milnorK2Map_comp`, `milnorK2Equiv`, and `galoisMilnorK2Action` with
   fixed-point inclusion `milnorK2Map_algebraMap_mem_fixedPoints`.
2. **Mod-$m$ Milnor $K_2$ quotients and universal $m$-torsion Steinberg property**: `MilnorK2Mod`,
   `mkMod`, `modSymbol`, exactness `exact_nsmul_mkMod`, power vanishing `modSymbol_pow_left` and
   `modSymbol_pow_right`, universal $m$-torsion equivalences `milnorK2ModTorsionLiftEquiv` and
   `milnorK2ModLiftEquiv`, functoriality `milnorK2ModMap`, and surjective reduction maps
   `milnorK2ModReduce`.
3. **Divisible tensor twists and torsion annihilation**: torsion and $p$-power root-of-unity
   annihilation in $K_2^{\mathrm{M}}(F) \otimes_{\mathbb{Z}} D$ (`tmul_eq_zero_of_isOfFinAddOrder`,
   `tmul_eq_zero_of_pow_eq_one`), the tensor comparison `milnorK2TensorZModEquiv`, and the
   diagonal Galois `DistribMulAction` `galoisMilnorK2TensorAction`.
4. **Steinberg's finite-field vanishing and rational sharpness**:
   `exists_nonsquare_one_sub_nonsquare`, `subsingleton_milnorKGroup_two_of_fintype`,
   `subsingleton_milnorK2Mod_of_fintype`, finite-field vanishing over $\mathbb{F}_5$ and
   $\mathbb{F}_7$, and surjective mod-$2$ $p$-adic tame maps `ratPrimeModTwoTameHom` proving
   `Nontrivial (MilnorK2Mod ℚ 2)` and `Infinite (MilnorK2Mod ℚ 2)`.

## Main declarations

- `PaperLib.TateGaloisSymbol.MilnorMod.hom_ext`, `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2Map`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2Map_symbol`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2Map_id`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2Map_comp`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2Equiv`,
  `PaperLib.TateGaloisSymbol.MilnorMod.galoisMilnorK2Action`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2Map_algebraMap_mem_fixedPoints`.
- `PaperLib.TateGaloisSymbol.MilnorMod.MilnorK2Mod`, `PaperLib.TateGaloisSymbol.MilnorMod.mkMod`,
  `PaperLib.TateGaloisSymbol.MilnorMod.modSymbol`,
  `PaperLib.TateGaloisSymbol.MilnorMod.nsmul_eq_zero_milnorK2Mod`,
  `PaperLib.TateGaloisSymbol.MilnorMod.exact_nsmul_mkMod`,
  `PaperLib.TateGaloisSymbol.MilnorMod.modSymbol_pow_left`,
  `PaperLib.TateGaloisSymbol.MilnorMod.modSymbol_pow_right`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2ModTorsionLiftEquiv`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2ModLiftEquiv`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2ModMap`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2ModReduce`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2ModReduce_surjective`.
- `PaperLib.TateGaloisSymbol.MilnorMod.tmul_eq_zero_of_isOfFinAddOrder`,
  `PaperLib.TateGaloisSymbol.MilnorMod.tmul_eq_zero_of_pow_eq_one`,
  `PaperLib.TateGaloisSymbol.MilnorMod.milnorK2TensorZModEquiv`,
  `PaperLib.TateGaloisSymbol.MilnorMod.galoisMilnorK2TensorAction`,
  `PaperLib.TateGaloisSymbol.MilnorMod.galoisMilnorK2Tensor_smul_symbol_tmul`.
- `PaperLib.TateGaloisSymbol.MilnorMod.exists_nonsquare_one_sub_nonsquare`,
  `PaperLib.TateGaloisSymbol.MilnorMod.subsingleton_milnorKGroup_two_of_fintype`,
  `PaperLib.TateGaloisSymbol.MilnorMod.subsingleton_milnorK2Mod_of_fintype`,
  `PaperLib.TateGaloisSymbol.MilnorMod.subsingleton_milnorK2Mod_zmod_five`,
  `PaperLib.TateGaloisSymbol.MilnorMod.subsingleton_milnorKGroup_two_zmod_seven`,
  `PaperLib.TateGaloisSymbol.MilnorMod.ratPrimeModTwoTameHom`,
  `PaperLib.TateGaloisSymbol.MilnorMod.ratPrimeModTwoTameHom_surjective`,
  `PaperLib.TateGaloisSymbol.MilnorMod.nontrivial_milnorK2Mod_rat_two`,
  `PaperLib.TateGaloisSymbol.MilnorMod.infinite_milnorK2Mod_rat_two`.
-/

public section

open scoped TensorProduct Pointwise

namespace PaperLib.TateGaloisSymbol.MilnorMod

open TauCeti

/-! ### Section 1: Covariant Functoriality and Galois Module Action on $K_2^{\mathrm{M}}$ -/

section Functoriality

/-- Two additive homomorphisms out of $K_2^{\mathrm{M}}(F)$ are equal if and only if they agree
on all pure degree-$2$ Milnor symbols $\{a, b\}$. -/
theorem hom_ext {F B : Type*} [Field F] [AddCommGroup B] {f g : MilnorKGroup F 2 →+ B}
    (h : ∀ a b : Fˣ, f (milnorSymbolTwo F a b) = g (milnorSymbolTwo F a b)) : f = g := by
  let e : B →+ Additive (Multiplicative B) :=
    AddMonoidHom.mk' (fun b ↦ Additive.ofMul (Multiplicative.ofAdd b))
      (fun x y ↦ by rw [ofAdd_add, ofMul_mul])
  have he_inj : Function.Injective e := fun x y hxy ↦
    Multiplicative.ofAdd.injective (Additive.ofMul.injective hxy)
  have hcomp : e.comp f = e.comp g := by
    apply (milnorKTwoHomEquiv F (Multiplicative B)).injective
    apply Subtype.ext
    funext a b
    rw [milnorKTwoHomEquiv_apply, milnorKTwoHomEquiv_apply]
    exact congrArg (fun z ↦ Additive.toMul (e z)) (h a b)
  ext x
  exact he_inj (DFunLike.congr_fun hcomp x)

/-- A degree-$2$ Milnor symbol vanishes when its first entry is $1$. -/
@[scoped simp]
theorem milnorSymbolTwo_one_left (F : Type*) [Field F] (b : Fˣ) :
    milnorSymbolTwo F 1 b = 0 :=
  Multiplicative.ofAdd.injective ((isSteinbergSymbol_milnorSymbolTwo F).map_one_left b)

/-- A degree-$2$ Milnor symbol vanishes when its second entry is $1$. -/
@[scoped simp]
theorem milnorSymbolTwo_one_right (F : Type*) [Field F] (a : Fˣ) :
    milnorSymbolTwo F a 1 = 0 :=
  Multiplicative.ofAdd.injective ((isSteinbergSymbol_milnorSymbolTwo F).map_one_right a)

/-- Natural power law in the first coordinate of $\{a, b\} \in K_2^{\mathrm{M}}(F)$. -/
@[scoped simp]
theorem milnorSymbolTwo_pow_left (F : Type*) [Field F] (a b : Fˣ) (n : ℕ) :
    milnorSymbolTwo F (a ^ n) b = n • milnorSymbolTwo F a b := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_nsmul]
  exact (isSteinbergSymbol_milnorSymbolTwo F).map_pow_left a b n

/-- Natural power law in the second coordinate of $\{a, b\} \in K_2^{\mathrm{M}}(F)$. -/
@[scoped simp]
theorem milnorSymbolTwo_pow_right (F : Type*) [Field F] (a b : Fˣ) (n : ℕ) :
    milnorSymbolTwo F a (b ^ n) = n • milnorSymbolTwo F a b := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_nsmul]
  exact (isSteinbergSymbol_milnorSymbolTwo F).map_pow_right a b n

/-- Integer power law in the first coordinate of $\{a, b\} \in K_2^{\mathrm{M}}(F)$. -/
@[scoped simp]
theorem milnorSymbolTwo_zpow_left (F : Type*) [Field F] (a b : Fˣ) (n : ℤ) :
    milnorSymbolTwo F (a ^ n) b = n • milnorSymbolTwo F a b := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_zsmul]
  exact (isSteinbergSymbol_milnorSymbolTwo F).map_zpow_left a b n

/-- Integer power law in the second coordinate of $\{a, b\} \in K_2^{\mathrm{M}}(F)$. -/
@[scoped simp]
theorem milnorSymbolTwo_zpow_right (F : Type*) [Field F] (a b : Fˣ) (n : ℤ) :
    milnorSymbolTwo F a (b ^ n) = n • milnorSymbolTwo F a b := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_zsmul]
  exact (isSteinbergSymbol_milnorSymbolTwo F).map_zpow_right a b n

/-- **Covariant functoriality of $K_2^{\mathrm{M}}$**: any field homomorphism $\varphi : F \to E$
induces an additive group homomorphism $\varphi_* : K_2^{\mathrm{M}}(F) \to K_2^{\mathrm{M}}(E)$
sending $\{a, b\}_F$ to $\{\varphi(a), \varphi(b)\}_E$. -/
@[expose]
noncomputable def milnorK2Map {F E : Type*} [Field F] [Field E] (φ : F →+* E) :
    MilnorKGroup F 2 →+ MilnorKGroup E 2 :=
  (AddMonoidHom.mk' (fun z : Additive (Multiplicative (MilnorKGroup E 2)) ↦
      Multiplicative.toAdd (Additive.toMul z))
    (fun x y ↦ by rw [toMul_add, toAdd_mul])).comp
    ((milnorKTwoHomEquiv F (Multiplicative (MilnorKGroup E 2))).symm
      ⟨fun a b ↦ Multiplicative.ofAdd
        (milnorSymbolTwo E (Units.map φ.toMonoidHom a) (Units.map φ.toMonoidHom b)), by
        rw [isSteinbergSymbol_iff]
        refine ⟨fun a₁ a₂ b ↦ by simp [ofAdd_add], fun a b₁ b₂ ↦ by simp [ofAdd_add], fun a h ↦ ?_⟩
        let u : Eˣ := Units.map φ.toMonoidHom a
        have hu : (1 : E) - u ≠ 0 := by
          change (1 : E) - φ a ≠ 0
          rw [← map_one φ, ← map_sub]
          exact (map_ne_zero_iff φ φ.injective).mpr h
        have hmk : Units.map φ.toMonoidHom (Units.mk0 ((1 : F) - a) h) =
            Units.mk0 ((1 : E) - u) hu := by
          ext
          simp [u]
        rw [hmk]
        change Multiplicative.ofAdd (milnorSymbolTwo E u (Units.mk0 ((1 : E) - u) hu)) = 1
        rw [milnorSymbolTwo_steinberg E u hu, ofAdd_zero]⟩)

/-- `milnorK2Map φ` sends a pure symbol $\{a, b\}_F$ to $\{\varphi(a), \varphi(b)\}_E$. -/
@[simp]
theorem milnorK2Map_symbol {F E : Type*} [Field F] [Field E] (φ : F →+* E) (a b : Fˣ) :
    milnorK2Map φ (milnorSymbolTwo F a b) =
      milnorSymbolTwo E (Units.map φ.toMonoidHom a) (Units.map φ.toMonoidHom b) := by
  simp [milnorK2Map]

/-- Identity functoriality: `milnorK2Map (RingHom.id F)` is the identity homomorphism. -/
@[simp]
theorem milnorK2Map_id (F : Type*) [Field F] :
    milnorK2Map (RingHom.id F) = AddMonoidHom.id (MilnorKGroup F 2) := by
  refine hom_ext fun a b ↦ ?_
  simp

/-- Pointwise evaluation of `milnorK2Map (RingHom.id F)`. -/
theorem milnorK2Map_id_apply {F : Type*} [Field F] (x : MilnorKGroup F 2) :
    milnorK2Map (RingHom.id F) x = x := by
  rw [milnorK2Map_id, AddMonoidHom.id_apply]

/-- Composition law for `milnorK2Map` along composable field homomorphisms. -/
theorem milnorK2Map_comp {F E K : Type*} [Field F] [Field E] [Field K]
    (ψ : E →+* K) (φ : F →+* E) :
    milnorK2Map (ψ.comp φ) = (milnorK2Map ψ).comp (milnorK2Map φ) := by
  refine hom_ext fun a b ↦ ?_
  rw [AddMonoidHom.comp_apply, milnorK2Map_symbol, milnorK2Map_symbol, milnorK2Map_symbol]
  have ha : Units.map (ψ.comp φ).toMonoidHom a =
      Units.map ψ.toMonoidHom (Units.map φ.toMonoidHom a) := Units.ext rfl
  have hb : Units.map (ψ.comp φ).toMonoidHom b =
      Units.map ψ.toMonoidHom (Units.map φ.toMonoidHom b) := Units.ext rfl
  rw [ha, hb]

/-- Pointwise composition law for `milnorK2Map`. -/
@[simp]
theorem milnorK2Map_comp_apply {F E K : Type*} [Field F] [Field E] [Field K]
    (ψ : E →+* K) (φ : F →+* E) (x : MilnorKGroup F 2) :
    milnorK2Map (ψ.comp φ) x = milnorK2Map ψ (milnorK2Map φ x) := by
  rw [milnorK2Map_comp, AddMonoidHom.comp_apply]

/-- Additive equivalence $K_2^{\mathrm{M}}(F) \simeq_+ K_2^{\mathrm{M}}(E)$ induced by a field
isomorphism $e : F \simeq_{+\ast} E$. -/
@[expose]
noncomputable def milnorK2Equiv {F E : Type*} [Field F] [Field E] (e : F ≃+* E) :
    MilnorKGroup F 2 ≃+ MilnorKGroup E 2 where
  toFun := milnorK2Map e.toRingHom
  invFun := milnorK2Map e.symm.toRingHom
  left_inv x := by
    rw [← milnorK2Map_comp_apply, e.symm_toRingHom_comp_toRingHom, milnorK2Map_id_apply]
  right_inv y := by
    rw [← milnorK2Map_comp_apply, e.toRingHom_comp_symm_toRingHom, milnorK2Map_id_apply]
  map_add' := map_add (milnorK2Map e.toRingHom)

/-- Coercion of `milnorK2Equiv e` agrees with `milnorK2Map e.toRingHom`. -/
theorem milnorK2Equiv_apply {F E : Type*} [Field F] [Field E] (e : F ≃+* E)
    (x : MilnorKGroup F 2) :
    milnorK2Equiv e x = milnorK2Map e.toRingHom x := rfl

/-- Evaluation of `milnorK2Equiv` on a pure Milnor symbol $\{a, b\}_F$. -/
@[simp]
theorem milnorK2Equiv_symbol {F E : Type*} [Field F] [Field E] (e : F ≃+* E) (a b : Fˣ) :
    milnorK2Equiv e (milnorSymbolTwo F a b) =
      milnorSymbolTwo E (Units.map e.toRingHom.toMonoidHom a)
        (Units.map e.toRingHom.toMonoidHom b) :=
  milnorK2Map_symbol e.toRingHom a b

/-- Symmetry of `milnorK2Equiv` commutes with `RingEquiv.symm`. -/
@[simp]
theorem milnorK2Equiv_symm {F E : Type*} [Field F] [Field E] (e : F ≃+* E) :
    (milnorK2Equiv e).symm = milnorK2Equiv e.symm := rfl

/-- Reflexive field isomorphism induces the reflexive additive equivalence on $K_2^{\mathrm{M}}$. -/
@[simp]
theorem milnorK2Equiv_refl (F : Type*) [Field F] :
    milnorK2Equiv (RingEquiv.refl F) = AddEquiv.refl (MilnorKGroup F 2) :=
  AddEquiv.ext fun x ↦ milnorK2Map_id_apply x

end Functoriality

section GaloisAction

/-- Canonical `DistribMulAction` of the Galois automorphism group $\mathrm{Aut}_F(L)$ on
$K_2^{\mathrm{M}}(L)$ via $\sigma \cdot x = \sigma_*(x)$. -/
@[instance_reducible, expose]
noncomputable def galoisMilnorK2Action (F L : Type*) [Field F] [Field L]
    [Algebra F L] :
    DistribMulAction (L ≃ₐ[F] L) (MilnorKGroup L 2) where
  smul σ x := milnorK2Map σ.toRingHom x
  one_smul x := milnorK2Map_id_apply x
  mul_smul σ τ x := milnorK2Map_comp_apply σ.toRingHom τ.toRingHom x
  smul_zero σ := map_zero (milnorK2Map σ.toRingHom)
  smul_add σ x y := map_add (milnorK2Map σ.toRingHom) x y

attribute [local instance] galoisMilnorK2Action

/-- Explicit formula for the $\mathrm{Aut}_F(L)$-action on $K_2^{\mathrm{M}}(L)$. -/
theorem galoisMilnorK2_smul_def {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (x : MilnorKGroup L 2) :
    σ • x = milnorK2Map σ.toRingHom x := rfl

/-- Galois automorphisms act componentwise on pure degree-$2$ Milnor symbols:
$\sigma \cdot \{a, b\}_L = \{\sigma(a), \sigma(b)\}_L$. -/
@[scoped simp]
theorem galoisMilnorK2_smul_symbol {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (a b : Lˣ) :
    σ • milnorSymbolTwo L a b =
      milnorSymbolTwo L (Units.map σ.toRingHom.toMonoidHom a)
        (Units.map σ.toRingHom.toMonoidHom b) :=
  milnorK2Map_symbol σ.toRingHom a b

/-- Every element in the image of $K_2^{\mathrm{M}}(F) \to K_2^{\mathrm{M}}(L)$ is fixed by
every $F$-automorphism $\sigma \in \mathrm{Aut}_F(L)$. -/
@[simp]
theorem milnorK2Map_algebraMap_smul {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (x : MilnorKGroup F 2) :
    σ • milnorK2Map (algebraMap F L) x = milnorK2Map (algebraMap F L) x := by
  rw [galoisMilnorK2_smul_def, ← milnorK2Map_comp_apply]
  have hcomm : σ.toRingHom.comp (algebraMap F L) = algebraMap F L := by
    ext r
    exact σ.commutes r
  rw [hcomm]

/-- Fixed-point inclusion: the natural map $K_2^{\mathrm{M}}(F) \to K_2^{\mathrm{M}}(L)$ lands in
the $\mathrm{Aut}_F(L)$-fixed points $K_2^{\mathrm{M}}(L)^{\mathrm{Aut}_F(L)}$. -/
theorem milnorK2Map_algebraMap_mem_fixedPoints {F L : Type*} [Field F] [Field L] [Algebra F L]
    (x : MilnorKGroup F 2) :
    milnorK2Map (algebraMap F L) x ∈ MulAction.fixedPoints (L ≃ₐ[F] L) (MilnorKGroup L 2) :=
  fun σ ↦ milnorK2Map_algebraMap_smul σ x

/-- The zero class of $K_2^{\mathrm{M}}(L)$ lies in the $\mathrm{Aut}_F(L)$-fixed points. -/
theorem zero_mem_fixedPoints_galoisMilnorK2 (F L : Type*) [Field F] [Field L] [Algebra F L] :
    (0 : MilnorKGroup L 2) ∈ MulAction.fixedPoints (L ≃ₐ[F] L) (MilnorKGroup L 2) := by
  simp

end GaloisAction

/-! ### Section 2: Mod-$m$ Milnor $K_2$ Quotient & Universal $m$-Torsion Steinberg Property -/

section ModQuotient

/-- The **mod-$m$ Milnor $K_2$ group** $K_2^{\mathrm{M}}(F) / m K_2^{\mathrm{M}}(F)$, realized as
`QuotSMulTop (m : ℤ) (MilnorKGroup F 2)`. -/
abbrev MilnorK2Mod (F : Type*) [Field F] (m : ℕ) : Type _ :=
  QuotSMulTop (m : ℤ) (MilnorKGroup F 2)

/-- Quotient projection $K_2^{\mathrm{M}}(F) \twoheadrightarrow K_2^{\mathrm{M}}(F)/m$. -/
@[expose]
noncomputable def mkMod (F : Type*) [Field F] (m : ℕ) :
    MilnorKGroup F 2 →+ MilnorK2Mod F m :=
  ((m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2))).mkQ.toAddMonoidHom

/-- The mod-$m$ Milnor symbol $\{a, b\}_m \in K_2^{\mathrm{M}}(F)/m$ of $a, b \in F^\times$. -/
@[expose]
noncomputable def modSymbol (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) : MilnorK2Mod F m :=
  mkMod F m (milnorSymbolTwo F a b)

/-- Unfolding of `modSymbol` as the `mkMod` image of `milnorSymbolTwo`. -/
theorem modSymbol_def (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    modSymbol F m a b = mkMod F m (milnorSymbolTwo F a b) := rfl

/-- `mkMod F m` sends $\{a, b\}$ to `modSymbol F m a b`. -/
@[simp]
theorem mkMod_milnorSymbolTwo (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    mkMod F m (milnorSymbolTwo F a b) = modSymbol F m a b := rfl

/-- Canonical `ZMod m`-module structure on `MilnorK2Mod F m` transported from
$\mathbb{Z} / (m)$ via `Int.quotientSpanNatEquivZMod`. -/
@[instance_reducible, expose]
noncomputable def zmodModuleMilnorK2Mod (F : Type*) [Field F] (m : ℕ) :
    Module (ZMod m) (MilnorK2Mod F m) :=
  Module.compHom (MilnorK2Mod F m) (Int.quotientSpanNatEquivZMod m).symm.toRingHom

attribute [local instance] zmodModuleMilnorK2Mod

/-- Scalar multiplication by $(k : \mathbb{Z}/m\mathbb{Z})$ on `MilnorK2Mod F m` is $k \cdot -$. -/
theorem zmod_intCast_smul_mkMod (F : Type*) [Field F] (m : ℕ) (k : ℤ) (x : MilnorKGroup F 2) :
    (k : ZMod m) • mkMod F m x = mkMod F m (k • x) := by
  have hsymm : (Int.quotientSpanNatEquivZMod m).symm (k : ZMod m) =
      Ideal.Quotient.mk (Ideal.span {(m : ℤ)}) k := by
    apply (Int.quotientSpanNatEquivZMod m).injective
    simp
  change (Int.quotientSpanNatEquivZMod m).symm (k : ZMod m) •
      (Submodule.Quotient.mk x : MilnorK2Mod F m) = Submodule.Quotient.mk (k • x)
  rw [hsymm, QuotSMulTop.mk_smul_mk]

/-- Scalar multiplication by $(n : \mathbb{Z}/m\mathbb{Z})$ on `modSymbol F m a b`. -/
theorem zmod_natCast_smul_modSymbol (F : Type*) [Field F] (m n : ℕ) (a b : Fˣ) :
    (n : ZMod m) • modSymbol F m a b = modSymbol F m (a ^ n) b := by
  have hcast : ((n : ℕ) : ZMod m) = (((n : ℕ) : ℤ) : ZMod m) := by simp
  rw [modSymbol_def, hcast, zmod_intCast_smul_mkMod, natCast_zsmul,
    ← milnorSymbolTwo_pow_left, mkMod_milnorSymbolTwo]

/-- The quotient projection `mkMod F m : MilnorKGroup F 2 →+ MilnorK2Mod F m` is surjective. -/
theorem mkMod_surjective (F : Type*) [Field F] (m : ℕ) :
    Function.Surjective (mkMod F m) :=
  Submodule.mkQ_surjective ((m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2)))

/-- Multiplication by $(m : \mathbb{Z})$ annihilates `MilnorK2Mod F m`. -/
theorem zsmul_natCast_eq_zero_milnorK2Mod (F : Type*) [Field F] (m : ℕ) (x : MilnorK2Mod F m) :
    (m : ℤ) • x = 0 :=
  Module.mem_annihilator.mp (QuotSMulTop.mem_annihilator (MilnorKGroup F 2) (m : ℤ)) x

/-- Multiplication by $m \in \mathbb{N}$ annihilates every element of `MilnorK2Mod F m`. -/
@[scoped simp]
theorem nsmul_eq_zero_milnorK2Mod (F : Type*) [Field F] (m : ℕ) (x : MilnorK2Mod F m) :
    m • x = 0 := by
  rw [← natCast_zsmul, zsmul_natCast_eq_zero_milnorK2Mod]

/-- `mkMod F m x = 0` holds iff $x = m \cdot y$ for some $y \in K_2^{\mathrm{M}}(F)$. -/
theorem mkMod_eq_zero_iff (F : Type*) [Field F] (m : ℕ) (x : MilnorKGroup F 2) :
    mkMod F m x = 0 ↔ ∃ y : MilnorKGroup F 2, m • y = x := by
  change Submodule.Quotient.mk x = (0 : MilnorK2Mod F m) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, _, hy⟩
    exact ⟨y, by rwa [← natCast_zsmul]⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, trivial, by rwa [natCast_zsmul]⟩

/-- **Right-exact presentation of $K_2^{\mathrm{M}}(F)/m$**: multiplication by $m$ followed by
`mkMod F m` is exact at $K_2^{\mathrm{M}}(F)$. -/
theorem exact_nsmul_mkMod (F : Type*) [Field F] (m : ℕ) :
    Function.Exact (nsmulAddMonoidHom m : MilnorKGroup F 2 →+ MilnorKGroup F 2) (mkMod F m) := by
  intro x
  rw [mkMod_eq_zero_iff]
  rfl

/-- Left multiplicativity of the mod-$m$ Milnor symbol. -/
@[simp]
theorem modSymbol_mul_left (F : Type*) [Field F] (m : ℕ) (a₁ a₂ b : Fˣ) :
    modSymbol F m (a₁ * a₂) b = modSymbol F m a₁ b + modSymbol F m a₂ b := by
  rw [← mkMod_milnorSymbolTwo, milnorSymbolTwo_mul_left, map_add,
    mkMod_milnorSymbolTwo, mkMod_milnorSymbolTwo]

/-- Right multiplicativity of the mod-$m$ Milnor symbol. -/
@[simp]
theorem modSymbol_mul_right (F : Type*) [Field F] (m : ℕ) (a b₁ b₂ : Fˣ) :
    modSymbol F m a (b₁ * b₂) = modSymbol F m a b₁ + modSymbol F m a b₂ := by
  rw [← mkMod_milnorSymbolTwo, milnorSymbolTwo_mul_right, map_add,
    mkMod_milnorSymbolTwo, mkMod_milnorSymbolTwo]

/-- Steinberg relation $\{a, 1 - a\}_m = 0$ in `MilnorK2Mod F m`. -/
@[simp]
theorem modSymbol_steinberg (F : Type*) [Field F] (m : ℕ) (a : Fˣ) (h : (1 : F) - a ≠ 0) :
    modSymbol F m a (Units.mk0 ((1 : F) - a) h) = 0 := by
  rw [← mkMod_milnorSymbolTwo, milnorSymbolTwo_steinberg, map_zero]

/-- The mod-$m$ Milnor symbol $(a, b) \mapsto \{a, b\}_m$ is a Steinberg symbol into
`Multiplicative (MilnorK2Mod F m)`. -/
theorem isSteinbergSymbol_modSymbol (F : Type*) [Field F] (m : ℕ) :
    IsSteinbergSymbol (fun a b : Fˣ ↦ Multiplicative.ofAdd (modSymbol F m a b)) :=
  isSteinbergSymbol_iff.mpr
    ⟨fun _ _ _ ↦ by simp [ofAdd_add],
     fun _ _ _ ↦ by simp [ofAdd_add],
     fun _ _ ↦ by simp⟩

/-- Left $m$-th power vanishing: $\{a^m, b\}_m = 0$ in $K_2^{\mathrm{M}}(F)/m$. -/
@[simp]
theorem modSymbol_pow_left (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    modSymbol F m (a ^ m) b = 0 := by
  rw [← mkMod_milnorSymbolTwo, milnorSymbolTwo_pow_left, map_nsmul, nsmul_eq_zero_milnorK2Mod]

/-- Right $m$-th power vanishing: $\{a, b^m\}_m = 0$ in $K_2^{\mathrm{M}}(F)/m$. -/
@[simp]
theorem modSymbol_pow_right (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    modSymbol F m a (b ^ m) = 0 := by
  rw [← mkMod_milnorSymbolTwo, milnorSymbolTwo_pow_right, map_nsmul, nsmul_eq_zero_milnorK2Mod]

/-- Two additive homomorphisms out of `MilnorK2Mod F m` are equal if they agree on all mod-$m$
symbols `modSymbol F m a b`. -/
theorem milnorK2Mod_hom_ext {F B : Type*} [Field F] [AddCommGroup B] {m : ℕ}
    {f g : MilnorK2Mod F m →+ B}
    (h : ∀ a b : Fˣ, f (modSymbol F m a b) = g (modSymbol F m a b)) : f = g := by
  have hcomp : f.comp (mkMod F m) = g.comp (mkMod F m) := hom_ext h
  ext z
  obtain ⟨x, rfl⟩ := mkMod_surjective F m z
  exact DFunLike.congr_fun hcomp x

/-- **General Universal $m$-Torsion Steinberg Property**: additive homomorphisms
`MilnorK2Mod F m →+ B` into an arbitrary abelian group $B$ correspond bijectively to $m$-torsion
Steinberg symbols $F^\times \times F^\times \to \mathrm{Multiplicative}\,B$. -/
@[expose]
noncomputable def milnorK2ModTorsionLiftEquiv (F : Type*) [Field F] (m : ℕ)
    (B : Type*) [AddCommGroup B] :
    (MilnorK2Mod F m →+ B) ≃
      {s : Fˣ → Fˣ → Multiplicative B // IsSteinbergSymbol s ∧ ∀ a b : Fˣ, s a b ^ m = 1} where
  toFun f :=
    ⟨fun a b ↦ Multiplicative.ofAdd (f (modSymbol F m a b)),
      ⟨isSteinbergSymbol_iff.mpr
        ⟨fun _ _ _ ↦ by simp [ofAdd_add],
         fun _ _ _ ↦ by simp [ofAdd_add],
         fun _ _ ↦ by simp⟩,
       fun a b ↦ by
         rw [← ofAdd_nsmul, ← map_nsmul, nsmul_eq_zero_milnorK2Mod, map_zero, ofAdd_zero]⟩⟩
  invFun s :=
    (Submodule.liftQ ((m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2)))
      (((AddMonoidHom.mk' (fun z : Additive (Multiplicative B) ↦
            Multiplicative.toAdd (Additive.toMul z))
          (fun x y ↦ by rw [toMul_add, toAdd_mul])).comp
        ((milnorKTwoHomEquiv F (Multiplicative B)).symm ⟨s.1, s.2.1⟩)).toIntLinearMap)
      (by
        let F₀ : MilnorKGroup F 2 →+ B :=
          (AddMonoidHom.mk' (fun z : Additive (Multiplicative B) ↦
              Multiplicative.toAdd (Additive.toMul z))
            (fun x y ↦ by rw [toMul_add, toAdd_mul])).comp
            ((milnorKTwoHomEquiv F (Multiplicative B)).symm ⟨s.1, s.2.1⟩)
        have hF₀_tor : (nsmulAddMonoidHom m : B →+ B).comp F₀ = 0 := by
          refine hom_ext fun a b ↦ ?_
          change m • F₀ (milnorSymbolTwo F a b) = 0
          have hval : F₀ (milnorSymbolTwo F a b) = Multiplicative.toAdd (s.1 a b) := by
            simp [F₀]
          rw [hval]
          apply Multiplicative.ofAdd.injective
          rw [ofAdd_nsmul, ofAdd_toAdd, ofAdd_zero]
          exact s.2.2 a b
        intro x hx
        rw [Submodule.mem_smul_pointwise_iff_exists] at hx
        obtain ⟨y, _, rfl⟩ := hx
        change F₀ ((m : ℤ) • y) = 0
        rw [natCast_zsmul, map_nsmul]
        exact DFunLike.congr_fun hF₀_tor y)).toAddMonoidHom
  left_inv f := by
    refine milnorK2Mod_hom_ext fun a b ↦ ?_
    simp [modSymbol_def, mkMod]
  right_inv s := by
    apply Subtype.ext
    funext a b
    simp [modSymbol_def, mkMod]

/-- Evaluation of `milnorK2ModTorsionLiftEquiv.symm` on `modSymbol F m a b`. -/
@[simp]
theorem milnorK2ModTorsionLiftEquiv_symm_apply_modSymbol {F B : Type*} [Field F] [AddCommGroup B]
    {m : ℕ}
    (s : {s : Fˣ → Fˣ → Multiplicative B // IsSteinbergSymbol s ∧ ∀ a b : Fˣ, s a b ^ m = 1})
    (a b : Fˣ) :
    (milnorK2ModTorsionLiftEquiv F m B).symm s (modSymbol F m a b) =
      Multiplicative.toAdd (s.1 a b) := by
  simp [milnorK2ModTorsionLiftEquiv, modSymbol_def, mkMod]

/-- **Universal Property of $K_2^{\mathrm{M}}(F)/m$** for $m$-torsion target groups $B$: when
$\forall y \in B,\, m \cdot y = 0$, additive homomorphisms `MilnorK2Mod F m →+ B` correspond
bijectively to Steinberg symbols $F^\times \times F^\times \to \mathrm{Multiplicative}\,B$. -/
@[expose]
noncomputable def milnorK2ModLiftEquiv (F : Type*) [Field F] (m : ℕ)
    (B : Type*) [AddCommGroup B] (hB : ∀ y : B, m • y = 0) :
    (MilnorK2Mod F m →+ B) ≃ {s : Fˣ → Fˣ → Multiplicative B // IsSteinbergSymbol s} :=
  (milnorK2ModTorsionLiftEquiv F m B).trans
    { toFun := fun s ↦ ⟨s.1, s.2.1⟩
      invFun := fun s ↦ ⟨s.1, s.2, fun a b ↦ by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one]
        exact hB (Multiplicative.toAdd (s.1 a b))⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Evaluation of `milnorK2ModLiftEquiv` at a pair of units $(a, b)$. -/
@[simp]
theorem milnorK2ModLiftEquiv_apply {F B : Type*} [Field F] [AddCommGroup B] {m : ℕ}
    (hB : ∀ y : B, m • y = 0) (f : MilnorK2Mod F m →+ B) (a b : Fˣ) :
    (milnorK2ModLiftEquiv F m B hB f).1 a b = Multiplicative.ofAdd (f (modSymbol F m a b)) := rfl

/-- Evaluation of `(milnorK2ModLiftEquiv F m B hB).symm` on a mod-$m$ symbol $\{a, b\}_m$. -/
@[simp]
theorem milnorK2ModLiftEquiv_symm_apply_modSymbol {F B : Type*} [Field F] [AddCommGroup B] {m : ℕ}
    (hB : ∀ y : B, m • y = 0)
    (s : {s : Fˣ → Fˣ → Multiplicative B // IsSteinbergSymbol s}) (a b : Fˣ) :
    (milnorK2ModLiftEquiv F m B hB).symm s (modSymbol F m a b) =
      Multiplicative.toAdd (s.1 a b) :=
  milnorK2ModTorsionLiftEquiv_symm_apply_modSymbol _ a b

/-- Covariant functoriality of `MilnorK2Mod · m` along a field homomorphism $\varphi : F \to E$. -/
@[expose]
noncomputable def milnorK2ModMap {F E : Type*} [Field F] [Field E] (φ : F →+* E) (m : ℕ) :
    MilnorK2Mod F m →+ MilnorK2Mod E m :=
  (QuotSMulTop.map (m : ℤ) (milnorK2Map φ).toIntLinearMap).toAddMonoidHom

/-- `milnorK2ModMap φ m` commutes with `mkMod`. -/
@[simp]
theorem milnorK2ModMap_mkMod {F E : Type*} [Field F] [Field E] (φ : F →+* E) (m : ℕ)
    (x : MilnorKGroup F 2) :
    milnorK2ModMap φ m (mkMod F m x) = mkMod E m (milnorK2Map φ x) := rfl

/-- `milnorK2ModMap φ m` maps $\{a, b\}_m$ to $\{\varphi(a), \varphi(b)\}_m$. -/
@[simp]
theorem milnorK2ModMap_modSymbol {F E : Type*} [Field F] [Field E] (φ : F →+* E) (m : ℕ)
    (a b : Fˣ) :
    milnorK2ModMap φ m (modSymbol F m a b) =
      modSymbol E m (Units.map φ.toMonoidHom a) (Units.map φ.toMonoidHom b) := by
  rw [← mkMod_milnorSymbolTwo, milnorK2ModMap_mkMod, milnorK2Map_symbol, mkMod_milnorSymbolTwo]

/-- Identity functoriality on `MilnorK2Mod F m`. -/
@[simp]
theorem milnorK2ModMap_id (F : Type*) [Field F] (m : ℕ) :
    milnorK2ModMap (RingHom.id F) m = AddMonoidHom.id (MilnorK2Mod F m) := by
  refine milnorK2Mod_hom_ext fun a b ↦ ?_
  simp

/-- Composition law for `milnorK2ModMap`. -/
theorem milnorK2ModMap_comp {F E K : Type*} [Field F] [Field E] [Field K]
    (ψ : E →+* K) (φ : F →+* E) (m : ℕ) :
    milnorK2ModMap (ψ.comp φ) m = (milnorK2ModMap ψ m).comp (milnorK2ModMap φ m) := by
  refine milnorK2Mod_hom_ext fun a b ↦ ?_
  rw [AddMonoidHom.comp_apply, milnorK2ModMap_modSymbol, milnorK2ModMap_modSymbol,
    milnorK2ModMap_modSymbol]
  have ha : Units.map (ψ.comp φ).toMonoidHom a =
      Units.map ψ.toMonoidHom (Units.map φ.toMonoidHom a) := Units.ext rfl
  have hb : Units.map (ψ.comp φ).toMonoidHom b =
      Units.map ψ.toMonoidHom (Units.map φ.toMonoidHom b) := Units.ext rfl
  rw [ha, hb]

/-- Additive equivalence `MilnorK2Mod F m ≃+ MilnorK2Mod E m` from $e : F \simeq_{+\ast} E$. -/
@[expose]
noncomputable def milnorK2ModEquiv {F E : Type*} [Field F] [Field E] (e : F ≃+* E) (m : ℕ) :
    MilnorK2Mod F m ≃+ MilnorK2Mod E m where
  toFun := milnorK2ModMap e.toRingHom m
  invFun := milnorK2ModMap e.symm.toRingHom m
  left_inv z := by
    change (milnorK2ModMap e.symm.toRingHom m).comp (milnorK2ModMap e.toRingHom m) z = z
    rw [← milnorK2ModMap_comp, e.symm_toRingHom_comp_toRingHom, milnorK2ModMap_id,
      AddMonoidHom.id_apply]
  right_inv w := by
    change (milnorK2ModMap e.toRingHom m).comp (milnorK2ModMap e.symm.toRingHom m) w = w
    rw [← milnorK2ModMap_comp, e.toRingHom_comp_symm_toRingHom, milnorK2ModMap_id,
      AddMonoidHom.id_apply]
  map_add' := map_add (milnorK2ModMap e.toRingHom m)

/-- Evaluation of `milnorK2ModEquiv e m` on a mod-$m$ symbol. -/
@[simp]
theorem milnorK2ModEquiv_modSymbol {F E : Type*} [Field F] [Field E] (e : F ≃+* E) (m : ℕ)
    (a b : Fˣ) :
    milnorK2ModEquiv e m (modSymbol F m a b) =
      modSymbol E m (Units.map e.toRingHom.toMonoidHom a)
        (Units.map e.toRingHom.toMonoidHom b) :=
  milnorK2ModMap_modSymbol e.toRingHom m a b

/-- Reflexive field isomorphism induces the reflexive equivalence on `MilnorK2Mod F m`. -/
@[simp]
theorem milnorK2ModEquiv_refl (F : Type*) [Field F] (m : ℕ) :
    milnorK2ModEquiv (RingEquiv.refl F) m = AddEquiv.refl (MilnorK2Mod F m) := by
  ext z
  change milnorK2ModMap (RingHom.id F) m z = z
  rw [milnorK2ModMap_id, AddMonoidHom.id_apply]

/-- Canonical Galois `DistribMulAction` of $\mathrm{Aut}_F(L)$ on `MilnorK2Mod L m`. -/
@[instance_reducible, expose]
noncomputable def galoisMilnorK2ModAction (F L : Type*) [Field F] [Field L]
    [Algebra F L] (m : ℕ) :
    DistribMulAction (L ≃ₐ[F] L) (MilnorK2Mod L m) where
  smul σ z := milnorK2ModMap σ.toRingHom m z
  one_smul z := by
    change milnorK2ModMap (RingHom.id L) m z = z
    rw [milnorK2ModMap_id, AddMonoidHom.id_apply]
  mul_smul σ τ z := by
    change milnorK2ModMap (σ.toRingHom.comp τ.toRingHom) m z = _
    rw [milnorK2ModMap_comp, AddMonoidHom.comp_apply]
    rfl
  smul_zero σ := map_zero (milnorK2ModMap σ.toRingHom m)
  smul_add σ x y := map_add (milnorK2ModMap σ.toRingHom m) x y

attribute [local instance] galoisMilnorK2ModAction

/-- Galois action on mod-$m$ pure symbols sends $\{a, b\}_m$ to $\{\sigma(a), \sigma(b)\}_m$. -/
@[simp]
theorem galoisMilnorK2Mod_smul_modSymbol {F L : Type*} [Field F] [Field L] [Algebra F L]
    (m : ℕ) (σ : L ≃ₐ[F] L) (a b : Lˣ) :
    σ • modSymbol L m a b =
      modSymbol L m (Units.map σ.toRingHom.toMonoidHom a)
        (Units.map σ.toRingHom.toMonoidHom b) :=
  milnorK2ModMap_modSymbol σ.toRingHom m a b

/-- Images of $K_2^{\mathrm{M}}(F)/m$ in $K_2^{\mathrm{M}}(L)/m$ are $\mathrm{Aut}_F(L)$-fixed. -/
theorem milnorK2ModMap_algebraMap_mem_fixedPoints {F L : Type*} [Field F] [Field L] [Algebra F L]
    (m : ℕ) (z : MilnorK2Mod F m) :
    milnorK2ModMap (algebraMap F L) m z ∈
      MulAction.fixedPoints (L ≃ₐ[F] L) (MilnorK2Mod L m) := by
  intro σ
  change (milnorK2ModMap σ.toRingHom m).comp (milnorK2ModMap (algebraMap F L) m) z = _
  rw [← milnorK2ModMap_comp]
  have hcomm : σ.toRingHom.comp (algebraMap F L) = algebraMap F L := by
    ext r
    exact σ.commutes r
  rw [hcomm]

/-- **Divisibility reduction homomorphism** $K_2^{\mathrm{M}}(F)/n \to K_2^{\mathrm{M}}(F)/m$
whenever $m \mid n$. -/
@[expose]
noncomputable def milnorK2ModReduce (F : Type*) [Field F] {m n : ℕ} (hmn : m ∣ n) :
    MilnorK2Mod F n →+ MilnorK2Mod F m :=
  (Submodule.mapQ ((n : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2)))
    ((m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2))) LinearMap.id (by
      obtain ⟨k, rfl⟩ := hmn
      intro x hx
      rw [Submodule.mem_comap, LinearMap.id_apply]
      rw [Submodule.mem_smul_pointwise_iff_exists] at hx ⊢
      obtain ⟨y, _, rfl⟩ := hx
      refine ⟨(k : ℤ) • y, trivial, ?_⟩
      rw [smul_smul, ← Int.natCast_mul])).toAddMonoidHom

/-- `milnorK2ModReduce` commutes with the quotient projections `mkMod`. -/
@[simp]
theorem milnorK2ModReduce_mkMod (F : Type*) [Field F] {m n : ℕ} (hmn : m ∣ n)
    (x : MilnorKGroup F 2) :
    milnorK2ModReduce F hmn (mkMod F n x) = mkMod F m x := rfl

/-- `milnorK2ModReduce` sends $\{a, b\}_n$ to $\{a, b\}_m$. -/
@[simp]
theorem milnorK2ModReduce_modSymbol (F : Type*) [Field F] {m n : ℕ} (hmn : m ∣ n) (a b : Fˣ) :
    milnorK2ModReduce F hmn (modSymbol F n a b) = modSymbol F m a b := rfl

/-- Whenever $m \mid n$, the transition map `milnorK2ModReduce F hmn` is surjective. -/
theorem milnorK2ModReduce_surjective (F : Type*) [Field F] {m n : ℕ} (hmn : m ∣ n) :
    Function.Surjective (milnorK2ModReduce F hmn) := by
  intro z
  obtain ⟨x, rfl⟩ := mkMod_surjective F m z
  exact ⟨mkMod F n x, rfl⟩

/-- Reflexivity of `milnorK2ModReduce` for $m \mid m$. -/
@[simp]
theorem milnorK2ModReduce_refl (F : Type*) [Field F] (m : ℕ) :
    milnorK2ModReduce F (dvd_refl m) = AddMonoidHom.id (MilnorK2Mod F m) := by
  refine milnorK2Mod_hom_ext fun a b ↦ ?_
  rfl

/-- Transitivity of `milnorK2ModReduce` along $l \mid m \mid n$. -/
theorem milnorK2ModReduce_trans (F : Type*) [Field F] {l m n : ℕ} (hlm : l ∣ m) (hmn : m ∣ n) :
    (milnorK2ModReduce F hlm).comp (milnorK2ModReduce F hmn) =
      milnorK2ModReduce F (dvd_trans hlm hmn) := by
  refine milnorK2Mod_hom_ext fun a b ↦ ?_
  rfl

end ModQuotient

/-! ### Section 3: Divisible Tensor Twists and Torsion Annihilation -/

section DivisibleTensor

/-- If $m \cdot x = 0$ in $K_2^{\mathrm{M}}(F)$ and $d = m \cdot d'$ in $D$, then $x \otimes d = 0$
in $K_2^{\mathrm{M}}(F) \otimes_{\mathbb{Z}} D$. -/
theorem tmul_eq_zero_of_nsmul_eq_zero {F D : Type*} [Field F] [AddCommGroup D]
    {m : ℕ} {x : MilnorKGroup F 2} (hx : m • x = 0) {d : D} (hd : ∃ d' : D, m • d' = d) :
    (x ⊗ₜ[ℤ] d : MilnorKGroup F 2 ⊗[ℤ] D) = 0 := by
  obtain ⟨d', rfl⟩ := hd
  calc (x ⊗ₜ[ℤ] (m • d') : MilnorKGroup F 2 ⊗[ℤ] D)
    _ = x ⊗ₜ[ℤ] ((m : ℤ) • d') := by rw [natCast_zsmul]
    _ = ((m : ℤ) • x) ⊗ₜ[ℤ] d' := (TensorProduct.smul_tmul (m : ℤ) x d').symm
    _ = (m • x) ⊗ₜ[ℤ] d' := by rw [natCast_zsmul]
    _ = 0 := by rw [hx, TensorProduct.zero_tmul]

/-- In $K_2^{\mathrm{M}}(F) \otimes_{\mathbb{Z}} D$ with `[DivisibleBy D ℕ]`, any nonzero-$m$
torsion class $x \in K_2^{\mathrm{M}}(F)$ ($m \neq 0$, $m \cdot x = 0$) gives $x \otimes d = 0$. -/
theorem tmul_eq_zero_of_nsmul_eq_zero_of_divisibleBy {F D : Type*} [Field F] [AddCommGroup D]
    [DivisibleBy D ℕ] {m : ℕ} (hm : m ≠ 0) {x : MilnorKGroup F 2} (hx : m • x = 0) (d : D) :
    (x ⊗ₜ[ℤ] d : MilnorKGroup F 2 ⊗[ℤ] D) = 0 :=
  tmul_eq_zero_of_nsmul_eq_zero hx (DivisibleBy.surjective_smul D ℕ hm d)

/-- **Torsion annihilation in divisible twists**: when `[DivisibleBy D ℕ]`, every torsion element
$x \in K_2^{\mathrm{M}}(F)$ (`IsOfFinAddOrder x`) satisfies $x \otimes d = 0$ in
$K_2^{\mathrm{M}}(F) \otimes_{\mathbb{Z}} D$. -/
theorem tmul_eq_zero_of_isOfFinAddOrder {F D : Type*} [Field F] [AddCommGroup D]
    [DivisibleBy D ℕ] {x : MilnorKGroup F 2} (hx : IsOfFinAddOrder x) (d : D) :
    (x ⊗ₜ[ℤ] d : MilnorKGroup F 2 ⊗[ℤ] D) = 0 := by
  obtain ⟨m, hm_pos, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  exact tmul_eq_zero_of_nsmul_eq_zero_of_divisibleBy hm_pos.ne' hmx d

private lemma exists_pow_nsmul_eq_of_divisible {D : Type*} [AddCommGroup D] {p : ℕ}
    (hdiv : ∀ d : D, ∃ d' : D, p • d' = d) (n : ℕ) (d : D) :
    ∃ d' : D, (p ^ n) • d' = d := by
  induction n generalizing d with
  | zero =>
    exact ⟨d, by simp⟩
  | succ n ih =>
    obtain ⟨d₁, rfl⟩ := hdiv d
    obtain ⟨d₂, rfl⟩ := ih d₁
    refine ⟨d₂, ?_⟩
    rw [pow_succ, ← mul_nsmul, mul_comm, mul_nsmul]

/-- **$p$-power root-of-unity symbol annihilation** (right coordinate): if $D$ is $p$-divisible
($\forall d \in D,\, \exists d',\, p \cdot d' = d$) and $\zeta^{p^n} = 1$ in $F^\times$, then
$\{a, \zeta\} \otimes d = 0$ in $K_2^{\mathrm{M}}(F) \otimes_{\mathbb{Z}} D$. -/
theorem tmul_eq_zero_of_pow_eq_one {F D : Type*} [Field F] [AddCommGroup D] {p n : ℕ}
    (hdiv : ∀ d : D, ∃ d' : D, p • d' = d) (a : Fˣ) {ζ : Fˣ} (hζ : ζ ^ (p ^ n) = 1) (d : D) :
    (milnorSymbolTwo F a ζ ⊗ₜ[ℤ] d : MilnorKGroup F 2 ⊗[ℤ] D) = 0 := by
  have htor : (p ^ n) • milnorSymbolTwo F a ζ = 0 := by
    rw [← milnorSymbolTwo_pow_right, hζ, milnorSymbolTwo_one_right]
  exact tmul_eq_zero_of_nsmul_eq_zero htor (exists_pow_nsmul_eq_of_divisible hdiv n d)

/-- **$p$-power root-of-unity symbol annihilation** (left coordinate): if $D$ is $p$-divisible
and $\zeta^{p^n} = 1$ in $F^\times$, then $\{\zeta, b\} \otimes d = 0$ in
$K_2^{\mathrm{M}}(F) \otimes_{\mathbb{Z}} D$. -/
theorem tmul_eq_zero_of_pow_eq_one_left {F D : Type*} [Field F] [AddCommGroup D] {p n : ℕ}
    (hdiv : ∀ d : D, ∃ d' : D, p • d' = d) {ζ : Fˣ} (hζ : ζ ^ (p ^ n) = 1) (b : Fˣ) (d : D) :
    (milnorSymbolTwo F ζ b ⊗ₜ[ℤ] d : MilnorKGroup F 2 ⊗[ℤ] D) = 0 := by
  have htor : (p ^ n) • milnorSymbolTwo F ζ b = 0 := by
    rw [← milnorSymbolTwo_pow_left, hζ, milnorSymbolTwo_one_left]
  exact tmul_eq_zero_of_nsmul_eq_zero htor (exists_pow_nsmul_eq_of_divisible hdiv n d)

/-- **Canonical tensor isomorphism** between
$K_2^{\mathrm{M}}(F) \otimes_{\mathbb{Z}} (\mathbb{Z}/m\mathbb{Z})$ and $K_2^{\mathrm{M}}(F)/m$. -/
@[expose]
noncomputable def milnorK2TensorZModEquiv (F : Type*) [Field F] (m : ℕ) :
    (MilnorKGroup F 2 ⊗[ℤ] ZMod m) ≃+ MilnorK2Mod F m :=
  let eZ : (ℤ ⧸ Ideal.span {(m : ℤ)}) ≃ₗ[ℤ] ZMod m :=
    { (Int.quotientSpanNatEquivZMod m).toAddEquiv with
      map_smul' := fun k x ↦ map_zsmul (Int.quotientSpanNatEquivZMod m).toAddEquiv k x }
  ((QuotSMulTop.equivTensorQuot (m : ℤ) (MilnorKGroup F 2)).trans
    (LinearEquiv.lTensor (MilnorKGroup F 2) eZ)).symm.toAddEquiv

/-- Inverse of `milnorK2TensorZModEquiv` sends `mkMod F m x` to $x \otimes 1$. -/
@[simp]
theorem milnorK2TensorZModEquiv_symm_mkMod (F : Type*) [Field F] (m : ℕ) (x : MilnorKGroup F 2) :
    (milnorK2TensorZModEquiv F m).symm (mkMod F m x) = x ⊗ₜ[ℤ] (1 : ZMod m) := by
  let eZ : (ℤ ⧸ Ideal.span {(m : ℤ)}) ≃ₗ[ℤ] ZMod m :=
    { (Int.quotientSpanNatEquivZMod m).toAddEquiv with
      map_smul' := fun k y ↦ map_zsmul (Int.quotientSpanNatEquivZMod m).toAddEquiv k y }
  have h1 : eZ (1 : ℤ ⧸ Ideal.span {(m : ℤ)}) = (1 : ZMod m) :=
    map_one (Int.quotientSpanNatEquivZMod m)
  change LinearEquiv.lTensor (MilnorKGroup F 2) eZ
    (x ⊗ₜ[ℤ] (1 : ℤ ⧸ Ideal.span {(m : ℤ)})) = x ⊗ₜ[ℤ] (1 : ZMod m)
  rw [LinearEquiv.lTensor_tmul, h1]

/-- `milnorK2TensorZModEquiv F m` maps $x \otimes 1$ to `mkMod F m x`. -/
@[simp]
theorem milnorK2TensorZModEquiv_tmul_one (F : Type*) [Field F] (m : ℕ) (x : MilnorKGroup F 2) :
    milnorK2TensorZModEquiv F m (x ⊗ₜ[ℤ] (1 : ZMod m)) = mkMod F m x := by
  apply (milnorK2TensorZModEquiv F m).symm.injective
  rw [AddEquiv.symm_apply_apply, milnorK2TensorZModEquiv_symm_mkMod]

/-- `milnorK2TensorZModEquiv F m` maps $\{a, b\} \otimes 1$ to $\{a, b\}_m$. -/
theorem milnorK2TensorZModEquiv_symbol_tmul_one (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    milnorK2TensorZModEquiv F m (milnorSymbolTwo F a b ⊗ₜ[ℤ] (1 : ZMod m)) =
      modSymbol F m a b :=
  milnorK2TensorZModEquiv_tmul_one F m (milnorSymbolTwo F a b)

/-- Diagonal Galois `DistribMulAction` of $\mathrm{Aut}_F(L)$ on
$K_2^{\mathrm{M}}(L) \otimes_{\mathbb{Z}} A$ for any $\mathrm{Aut}_F(L)$-module $A$. -/
@[instance_reducible, expose]
noncomputable def galoisMilnorK2TensorAction (F L A : Type*)
    [Field F] [Field L] [Algebra F L] [AddCommGroup A] [DistribMulAction (L ≃ₐ[F] L) A] :
    DistribMulAction (L ≃ₐ[F] L) (MilnorKGroup L 2 ⊗[ℤ] A) where
  smul σ := TensorProduct.map (milnorK2Map σ.toRingHom).toIntLinearMap
    (AddMonoidHom.mk' (fun c : A ↦ σ • c) (smul_add σ)).toIntLinearMap
  one_smul z := by
    have hf : (milnorK2Map (1 : L ≃ₐ[F] L).toRingHom).toIntLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ milnorK2Map_id_apply x
    have hg : (AddMonoidHom.mk' (fun c : A ↦ (1 : L ≃ₐ[F] L) • c)
        (smul_add (1 : L ≃ₐ[F] L))).toIntLinearMap = LinearMap.id :=
      LinearMap.ext fun c ↦ one_smul (L ≃ₐ[F] L) c
    change TensorProduct.map (milnorK2Map (1 : L ≃ₐ[F] L).toRingHom).toIntLinearMap
      (AddMonoidHom.mk' (fun c : A ↦ (1 : L ≃ₐ[F] L) • c) _).toIntLinearMap z = z
    rw [hf, hg, TensorProduct.map_id, LinearMap.id_apply]
  mul_smul σ τ z := by
    have hf : (milnorK2Map (σ * τ).toRingHom).toIntLinearMap =
        (milnorK2Map σ.toRingHom).toIntLinearMap.comp
          (milnorK2Map τ.toRingHom).toIntLinearMap :=
      LinearMap.ext fun x ↦ milnorK2Map_comp_apply σ.toRingHom τ.toRingHom x
    have hg : (AddMonoidHom.mk' (fun c : A ↦ (σ * τ) • c) (smul_add (σ * τ))).toIntLinearMap =
        (AddMonoidHom.mk' (fun c : A ↦ σ • c) (smul_add σ)).toIntLinearMap.comp
          (AddMonoidHom.mk' (fun c : A ↦ τ • c) (smul_add τ)).toIntLinearMap :=
      LinearMap.ext fun c ↦ mul_smul σ τ c
    change TensorProduct.map (milnorK2Map (σ * τ).toRingHom).toIntLinearMap
      (AddMonoidHom.mk' (fun c : A ↦ (σ * τ) • c) _).toIntLinearMap z = _
    rw [hf, hg, TensorProduct.map_comp, LinearMap.comp_apply]
    rfl
  smul_zero σ := map_zero _
  smul_add σ x y := map_add _ x y

attribute [local instance] galoisMilnorK2TensorAction

/-- Diagonal Galois action on pure tensors in $K_2^{\mathrm{M}}(L) \otimes_{\mathbb{Z}} A$. -/
@[scoped simp]
theorem galoisMilnorK2Tensor_smul_tmul {F L A : Type*} [Field F] [Field L] [Algebra F L]
    [AddCommGroup A] [DistribMulAction (L ≃ₐ[F] L) A]
    (σ : L ≃ₐ[F] L) (x : MilnorKGroup L 2) (c : A) :
    σ • (x ⊗ₜ[ℤ] c : MilnorKGroup L 2 ⊗[ℤ] A) =
      milnorK2Map σ.toRingHom x ⊗ₜ[ℤ] (σ • c) := by
  change TensorProduct.map (milnorK2Map σ.toRingHom).toIntLinearMap
    (AddMonoidHom.mk' (fun a : A ↦ σ • a) (smul_add σ)).toIntLinearMap (x ⊗ₜ[ℤ] c) =
      milnorK2Map σ.toRingHom x ⊗ₜ[ℤ] (σ • c)
  rw [TensorProduct.map_tmul]
  rfl

/-- Diagonal Galois equivariance on pure symbol tensors:
$\sigma \cdot (\{a, b\}_L \otimes c) = \{\sigma(a), \sigma(b)\}_L \otimes (\sigma \cdot c)$. -/
theorem galoisMilnorK2Tensor_smul_symbol_tmul {F L A : Type*} [Field F] [Field L] [Algebra F L]
    [AddCommGroup A] [DistribMulAction (L ≃ₐ[F] L) A]
    (σ : L ≃ₐ[F] L) (a b : Lˣ) (c : A) :
    σ • (milnorSymbolTwo L a b ⊗ₜ[ℤ] c : MilnorKGroup L 2 ⊗[ℤ] A) =
      milnorSymbolTwo L (Units.map σ.toRingHom.toMonoidHom a)
        (Units.map σ.toRingHom.toMonoidHom b) ⊗ₜ[ℤ] (σ • c) := by
  rw [galoisMilnorK2Tensor_smul_tmul, milnorK2Map_symbol]

/-- If $c \in A^{\mathrm{Aut}_F(L)}$, then $\iota_*(x) \otimes c$ is fixed by $\mathrm{Aut}_F(L)$
in $K_2^{\mathrm{M}}(L) \otimes_{\mathbb{Z}} A$. -/
theorem milnorK2Map_algebraMap_tmul_mem_fixedPoints {F L A : Type*} [Field F] [Field L]
    [Algebra F L] [AddCommGroup A] [DistribMulAction (L ≃ₐ[F] L) A]
    (x : MilnorKGroup F 2) {c : A} (hc : c ∈ MulAction.fixedPoints (L ≃ₐ[F] L) A) :
    (milnorK2Map (algebraMap F L) x ⊗ₜ[ℤ] c : MilnorKGroup L 2 ⊗[ℤ] A) ∈
      MulAction.fixedPoints (L ≃ₐ[F] L) (MilnorKGroup L 2 ⊗[ℤ] A) := by
  intro σ
  rw [galoisMilnorK2Tensor_smul_tmul, ← milnorK2Map_comp_apply, hc σ]
  have hcomm : σ.toRingHom.comp (algebraMap F L) = algebraMap F L := by
    ext r
    exact σ.commutes r
  rw [hcomm]

end DivisibleTensor

/-! ### Section 4: Steinberg's Finite-Field Vanishing & Classical Rational Sharpness -/

section SteinbergFiniteField

private lemma two_zsmul_milnorSymbolTwo_self (F : Type*) [Field F] (a : Fˣ) :
    (2 : ℤ) • milnorSymbolTwo F a a = 0 := by
  have hsq : (-1 : Fˣ) ^ (2 : ℤ) = 1 := by
    ext
    simp
  rw [milnorSymbolTwo_self F a, ← milnorSymbolTwo_zpow_right, hsq, milnorSymbolTwo_one_right]

private lemma not_isSquare_generator_of_char_ne_two {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) :
    ¬ IsSquare g := by
  rintro ⟨w, hw⟩
  obtain ⟨x, hx_nsq⟩ := FiniteField.exists_nonsquare hchar
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx_nsq ⟨0, (mul_zero 0).symm⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx0))
  have hwk : Units.mk0 x hx0 = w ^ k * w ^ k := by
    rw [← hk, hw, mul_zpow]
  exact hx_nsq ⟨((w ^ k : Fˣ) : F), congrArg Units.val hwk⟩

private lemma isSquare_mul_generator_iff {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) (u : Fˣ) :
    IsSquare (g * u) ↔ ¬ IsSquare u := by
  let _ : Fintype F := Fintype.ofFinite F
  set m : ℕ := Fintype.card F / 2
  have hg_nsq : ¬ IsSquare g := not_isSquare_generator_of_char_ne_two hchar hg
  have hdich : ∀ v : Fˣ, v ^ m = 1 ∨ v ^ m = -1 := by
    intro v
    rcases FiniteField.pow_dichotomy hchar v.ne_zero with hv | hv
    · exact Or.inl (Units.ext hv)
    · exact Or.inr (Units.ext hv)
  have hgm : g ^ m = -1 :=
    (hdich g).resolve_left fun h1 ↦ hg_nsq ((FiniteField.unit_isSquare_iff hchar g).mpr h1)
  have hneg1 : (-1 : Fˣ) ≠ 1 := by
    intro h
    exact Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg Units.val h)
  rw [FiniteField.unit_isSquare_iff hchar (g * u), FiniteField.unit_isSquare_iff hchar u,
    mul_pow, hgm]
  rcases hdich u with hu1 | hu_neg
  · rw [hu1, mul_one]
    exact ⟨fun h ↦ absurd h hneg1, fun h ↦ absurd rfl h⟩
  · have h1 : (-1 : Fˣ) * (-1 : Fˣ) = 1 := by
      ext
      simp
    rw [hu_neg, h1]
    exact ⟨fun _ ↦ hneg1, fun _ ↦ rfl⟩

/-- **Pigeonhole lemma for non-squares in finite fields of odd characteristic**: in every finite
field $F$ with $\mathrm{char}(F) \neq 2$, there exists a non-square $u \in F^\times$ such that
$1 - u \neq 0$ and $1 - u \in F^\times$ is also a non-square. -/
theorem exists_nonsquare_one_sub_nonsquare {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    ∃ (u : Fˣ) (hu : (1 : F) - u ≠ 0),
      ¬ IsSquare u ∧ ¬ IsSquare (Units.mk0 ((1 : F) - u) hu) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let S : Finset Fˣ := Finset.univ.filter (fun u : Fˣ ↦ IsSquare u)
  let N : Finset Fˣ := Finset.univ.filter (fun u : Fˣ ↦ ¬ IsSquare u)
  have hNS_card : N.card = S.card := by
    refine Finset.card_bij (fun u _ ↦ g * u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, (isSquare_mul_generator_iff hchar hg u).mpr hu.2⟩
    · intro u₁ _ u₂ _ hmul
      exact mul_left_cancel hmul
    · intro v hv
      rw [Finset.mem_filter] at hv
      refine ⟨g⁻¹ * v, ?_, mul_inv_cancel_left g v⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hgv : g * (g⁻¹ * v) = v := mul_inv_cancel_left g v
      exact (isSquare_mul_generator_iff hchar hg (g⁻¹ * v)).mp (hgv.symm ▸ hv.2)
  have h1_mem_S : (1 : Fˣ) ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨1, (mul_one 1).symm⟩⟩
  have hu_sub_ne : ∀ u ∈ N, (1 : F) - u ≠ 0 := by
    intro u hu hsub
    rw [Finset.mem_filter] at hu
    have hu1 : u = 1 := Units.ext (sub_eq_zero.mp hsub).symm
    exact hu.2 (hu1 ▸ ⟨1, (mul_one 1).symm⟩)
  by_contra h_all
  push Not at h_all
  let φ : Fˣ → Fˣ := fun u ↦
    if h : (1 : F) - u ≠ 0 then Units.mk0 ((1 : F) - u) h else 1
  have hmaps : Set.MapsTo φ (N : Set Fˣ) ((S.erase 1 : Finset Fˣ) : Set Fˣ) := by
    intro u hu
    have hne : (1 : F) - u ≠ 0 := hu_sub_ne u hu
    have hφ : φ u = Units.mk0 ((1 : F) - u) hne := dite_eq_left hne
    have hu_nsq : ¬ IsSquare u := (Finset.mem_filter.mp hu).2
    have hsq_φ : IsSquare (φ u) := hφ ▸ h_all u hne hu_nsq
    have hφ_ne_one : φ u ≠ 1 := by
      intro h1
      have hval : ((φ u : Fˣ) : F) = 1 := congrArg Units.val h1
      rw [hφ, Units.val_mk0, sub_eq_self] at hval
      exact u.ne_zero hval
    exact Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨hφ_ne_one, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq_φ⟩⟩)
  have hinj : Set.InjOn φ (N : Set Fˣ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : (1 : F) - u₁ ≠ 0 := hu_sub_ne u₁ hu₁
    have h2 : (1 : F) - u₂ ≠ 0 := hu_sub_ne u₂ hu₂
    have hφ₁ : φ u₁ = Units.mk0 ((1 : F) - u₁) h1 := dite_eq_left h1
    have hφ₂ : φ u₂ = Units.mk0 ((1 : F) - u₂) h2 := dite_eq_left h2
    have hval : ((φ u₁ : Fˣ) : F) = ((φ u₂ : Fˣ) : F) := congrArg Units.val heq
    rw [hφ₁, hφ₂, Units.val_mk0, Units.val_mk0, sub_right_inj] at hval
    exact Units.ext hval
  have hle : N.card ≤ (S.erase 1).card := Finset.card_le_card_of_injOn φ hmaps hinj
  have hlt : (S.erase 1).card < S.card := Finset.card_erase_lt_of_mem h1_mem_S
  omega

private lemma odd_exponent_of_not_isSquare {G : Type*} [CommGroup G] {g : G} {i : ℤ}
    (h : ¬ IsSquare (g ^ i)) : Odd i := by
  rcases Int.even_or_odd i with ⟨k, rfl⟩ | hodd
  · exfalso
    exact h ⟨g ^ k, zpow_add g k k⟩
  · exact hodd

/-- In any finite field $F$, every pure degree-$2$ Milnor symbol $\{a, b\} \in K_2^{\mathrm{M}}(F)$
vanishes identically. -/
@[scoped simp]
theorem milnorSymbolTwo_eq_zero_of_fintype {F : Type*} [Field F] [Finite F] (a b : Fˣ) :
    milnorSymbolTwo F a b = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hgg : milnorSymbolTwo F g g = 0 := by
    by_cases hchar : ringChar F = 2
    · have hcharP : CharP F 2 := ringChar.of_eq hchar
      have hneg1_val : (-1 : F) = 1 := by
        apply neg_eq_iff_add_eq_zero.mpr
        have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
        simpa [Nat.cast_two, one_add_one_eq_two] using htwo
      have hneg1 : (-1 : Fˣ) = 1 := Units.ext hneg1_val
      rw [milnorSymbolTwo_self F g, hneg1, milnorSymbolTwo_one_right]
    · obtain ⟨u, hu, hu_nsq, hv_nsq⟩ := exists_nonsquare_one_sub_nonsquare hchar
      set v : Fˣ := Units.mk0 ((1 : F) - u) hu
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg v)
      obtain ⟨k, rfl⟩ := odd_exponent_of_not_isSquare (hi.symm ▸ hu_nsq)
      obtain ⟨l, rfl⟩ := odd_exponent_of_not_isSquare (hj.symm ▸ hv_nsq)
      have hst : milnorSymbolTwo F u v = 0 := milnorSymbolTwo_steinberg F u hu
      rw [← hi, ← hj, milnorSymbolTwo_zpow_left, milnorSymbolTwo_zpow_right, smul_smul] at hst
      have hodd_prod : (2 * k + 1) * (2 * l + 1) = (2 * k * l + k + l) * 2 + 1 := by ring
      rw [hodd_prod, add_smul, mul_smul, two_zsmul_milnorSymbolTwo_self, smul_zero,
        zero_add, one_smul] at hst
      exact hst
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
  rw [milnorSymbolTwo_zpow_left, milnorSymbolTwo_zpow_right, hgg, smul_zero, smul_zero]

/-- **Steinberg's Finite-Field Vanishing Theorem**: for every finite field $F$,
Milnor's group $K_2^{\mathrm{M}}(F)$ is trivial (`Subsingleton (MilnorKGroup F 2)`). -/
theorem subsingleton_milnorKGroup_two_of_fintype (F : Type*) [Field F] [Finite F] :
    Subsingleton (MilnorKGroup F 2) := by
  have hid : AddMonoidHom.id (MilnorKGroup F 2) = 0 :=
    hom_ext fun a b ↦ milnorSymbolTwo_eq_zero_of_fintype a b
  refine Subsingleton.intro fun x y ↦ ?_
  have hx : x = 0 := DFunLike.congr_fun hid x
  have hy : y = 0 := DFunLike.congr_fun hid y
  exact hx.trans hy.symm

/-- For every finite field $F$ and every modulus $m \in \mathbb{N}$, the mod-$m$ Milnor $K_2$
quotient `MilnorK2Mod F m` is trivial. -/
theorem subsingleton_milnorK2Mod_of_fintype (F : Type*) [Field F] [Finite F] (m : ℕ) :
    Subsingleton (MilnorK2Mod F m) := by
  have hsub : Subsingleton (MilnorKGroup F 2) := subsingleton_milnorKGroup_two_of_fintype F
  refine Subsingleton.intro fun x y ↦ ?_
  obtain ⟨x₀, rfl⟩ := mkMod_surjective F m x
  obtain ⟨y₀, rfl⟩ := mkMod_surjective F m y
  exact congrArg (mkMod F m) (Subsingleton.elim x₀ y₀)

/-- Local primality witness for $5$. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Local primality witness for $7$. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete finite-field vanishing witness: $K_2^{\mathrm{M}}(\mathbb{F}_5) / 2 = 0$. -/
theorem subsingleton_milnorK2Mod_zmod_five :
    Subsingleton (MilnorK2Mod (ZMod 5) 2) :=
  subsingleton_milnorK2Mod_of_fintype (ZMod 5) 2

/-- Concrete finite-field vanishing witness: $K_2^{\mathrm{M}}(\mathbb{F}_7) = 0$. -/
theorem subsingleton_milnorKGroup_two_zmod_seven :
    Subsingleton (MilnorKGroup (ZMod 7) 2) :=
  subsingleton_milnorKGroup_two_of_fintype (ZMod 7)

end SteinbergFiniteField

section RatSharpness

private lemma ringChar_zmod_ne_two {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) :
    ringChar (ZMod p) ≠ 2 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  rw [ZMod.ringChar_zmod_n p]
  exact hodd

/-- Mod-$2$ $p$-adic tame homomorphism $K_2^{\mathrm{M}}(\mathbb{Q})/2 \to \mathbb{Z}/2\mathbb{Z}$
for any odd prime $p$, descending `ratPrimeTameHom p hp` modulo squares in $\mathbb{F}_p^\times$. -/
@[expose]
noncomputable def ratPrimeModTwoTameHom (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    MilnorK2Mod ℚ 2 →+ ZMod 2 :=
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let eRing : P.ResidueField ≃+* ZMod p :=
    (RingEquiv.ofBijective (algebraMap (ℤ ⧸ P) P.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField P)).symm.trans
      (Int.quotientSpanNatEquivZMod p)
  let quadHom : Additive (ZMod p)ˣ →+ ZMod 2 :=
    AddMonoidHom.mk'
      (fun x ↦ if (Additive.toMul x) ^ (p / 2) = 1 then (0 : ZMod 2) else 1)
      (fun x y ↦ by
        classical
        set u : (ZMod p)ˣ := Additive.toMul x
        set v : (ZMod p)ˣ := Additive.toMul y
        have hchar : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp hodd
        have hneg1 : (-1 : (ZMod p)ˣ) ≠ 1 := fun h ↦
          Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg Units.val h)
        have hdich : ∀ w : (ZMod p)ˣ, w ^ (p / 2) = 1 ∨ w ^ (p / 2) = -1 := fun w ↦ by
          have hd := FiniteField.pow_dichotomy hchar w.ne_zero
          rw [ZMod.card p] at hd
          rcases hd with hw | hw
          · exact Or.inl (Units.ext hw)
          · exact Or.inr (Units.ext hw)
        change (if (u * v) ^ (p / 2) = 1 then (0 : ZMod 2) else 1) =
          (if u ^ (p / 2) = 1 then 0 else 1) + (if v ^ (p / 2) = 1 then 0 else 1)
        rw [mul_pow]
        rcases hdich u with hu | hu
        · rcases hdich v with hv | hv
          · simp [hu, hv]
          · simp [hu, hv, hneg1]
        · rcases hdich v with hv | hv
          · simp [hu, hv, hneg1]
          · have hsq : (-1 : (ZMod p)ˣ) * (-1 : (ZMod p)ˣ) = 1 := by
              ext
              simp
            simp only [hu, hv, hsq, hneg1, ↓reduceIte]
            decide)
  let liftHom : MilnorKGroup ℚ 2 →+ ZMod 2 :=
    quadHom.comp ((Units.mapEquiv eRing.toMulEquiv).toAdditive.toAddMonoidHom.comp
      (ratPrimeTameHom p hp))
  (milnorK2ModLiftEquiv ℚ 2 (ZMod 2) (fun y ↦ by
      fin_cases y
      · rfl
      · decide)).symm
    ⟨fun a b ↦ Multiplicative.ofAdd (liftHom (milnorSymbolTwo ℚ a b)),
      isSteinbergSymbol_iff.mpr
        ⟨fun _ _ _ ↦ by simp [ofAdd_add],
         fun _ _ _ ↦ by simp [ofAdd_add],
         fun _ _ ↦ by simp⟩⟩

private lemma ratPrimeModTwoTameHom_modSymbol_eq (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2)
    (a b : ℚˣ) :
    ratPrimeModTwoTameHom p hp hodd (modSymbol ℚ 2 a b) =
      (let _ : Fact (Nat.Prime p) := ⟨hp⟩
       let P : Ideal ℤ := Ideal.span {(p : ℤ)}
       let eRing : P.ResidueField ≃+* ZMod p :=
         (RingEquiv.ofBijective (algebraMap (ℤ ⧸ P) P.ResidueField)
           (Ideal.bijective_algebraMap_quotient_residueField P)).symm.trans
           (Int.quotientSpanNatEquivZMod p)
       let v : (ZMod p)ˣ := Units.mapEquiv eRing.toMulEquiv
         (Additive.toMul (ratPrimeTameHom p hp (milnorSymbolTwo ℚ a b)))
       if v ^ (p / 2) = 1 then (0 : ZMod 2) else 1) := by
  classical
  simp [ratPrimeModTwoTameHom]

/-- Nontrivial mod-$2$ rational Milnor class $\{m_p, p\}_2 \in K_2^{\mathrm{M}}(\mathbb{Q})/2$
for an odd prime $p$, where $0 < m_p < p$ lifts a non-square in $\mathbb{F}_p^\times$. -/
@[expose]
noncomputable def ratOddPrimeModSymbol (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    MilnorK2Mod ℚ 2 :=
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hodd
  let a : ZMod p := (FiniteField.exists_nonsquare hchar).choose
  have ha : ¬ IsSquare a := (FiniteField.exists_nonsquare hchar).choose_spec
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ ⟨0, (mul_zero 0).symm⟩)
  let m : ℕ := a.val
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ ha0 ((ZMod.val_eq_zero a).mp h0)
  modSymbol ℚ 2 (Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm_pos.ne'))
    (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))

private lemma nat_unit_atPrime_int {q n : ℕ} [Fact (Nat.Prime q)] (hqn : ¬ q ∣ n) :
    IsUnit (algebraMap ℤ (Localization.AtPrime (Ideal.span {(q : ℤ)})) (n : ℤ)) :=
  IsLocalization.map_units (M := (Ideal.span {(q : ℤ)}).primeCompl)
    (Localization.AtPrime (Ideal.span {(q : ℤ)}))
    ⟨(n : ℤ), fun hmem ↦ hqn (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hmem))⟩

private lemma irreducible_prime_atPrime_int (p : ℕ) [Fact (Nat.Prime p)] :
    Irreducible (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) (p : ℤ)) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let R := Localization.AtPrime P
  have hmax : Ideal.span {algebraMap ℤ R (p : ℤ)} = IsLocalRing.maximalIdeal R := by
    have hmap : Ideal.map (algebraMap ℤ R) P = IsLocalRing.maximalIdeal R :=
      Localization.AtPrime.map_eq_maximalIdeal
    rw [← hmap]
    dsimp only [P]
    rw [Ideal.map_span, Set.image_singleton]
  have hp_ne : algebraMap ℤ R (p : ℤ) ≠ 0 := fun h0 ↦ by
    have hmax_bot : IsLocalRing.maximalIdeal R = ⊥ := by
      rw [← hmax, h0, Ideal.span_singleton_eq_bot]
    exact (TauCeti.instIsDVRAtPrimeInt p).not_a_field' hmax_bot
  exact ((Ideal.span_singleton_prime hp_ne).mp
    (hmax ▸ Ideal.IsMaximal.isPrime inferInstance)).irreducible

/-- At its own odd prime $p$, `ratPrimeModTwoTameHom p hp hodd` evaluates to $1$ on
`ratOddPrimeModSymbol p hp hodd`. -/
@[simp]
theorem ratPrimeModTwoTameHom_ratOddPrimeModSymbol_self (p : ℕ) (hp : Nat.Prime p)
    (hodd : p ≠ 2) :
    ratPrimeModTwoTameHom p hp hodd (ratOddPrimeModSymbol p hp hodd) = 1 := by
  classical
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let R := Localization.AtPrime P
  let _ : Algebra R ℚ := TauCeti.instAlgebraAtPrimeIntRat p
  let _ : IsFractionRing R ℚ := TauCeti.instIsFractionRingAtPrimeIntRat p
  let _ : IsDiscreteValuationRing R := TauCeti.instIsDVRAtPrimeInt p
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hodd
  let a : ZMod p := (FiniteField.exists_nonsquare hchar).choose
  have ha : ¬ IsSquare a := (FiniteField.exists_nonsquare hchar).choose_spec
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ ⟨0, (mul_zero 0).symm⟩)
  let u₀ : (ZMod p)ˣ := Units.mk0 a ha0
  have hu₀_nsq : ¬ IsSquare u₀ := fun ⟨w, hw⟩ ↦ ha ⟨(w : ZMod p), congrArg Units.val hw⟩
  have hu₀_pow : u₀ ^ (p / 2) ≠ 1 := fun h1 ↦
    hu₀_nsq ((FiniteField.unit_isSquare_iff hchar u₀).mpr (by rwa [ZMod.card p]))
  set m : ℕ := a.val
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ ha0 ((ZMod.val_eq_zero a).mp h0)
  have hm_lt : m < p := ZMod.val_lt a
  have hpm : ¬ p ∣ m := fun hdvd ↦ Nat.not_lt.mpr (Nat.le_of_dvd hm_pos hdvd) hm_lt
  have hm_unit : IsUnit (algebraMap ℤ R (m : ℤ)) := nat_unit_atPrime_int hpm
  have hum_rat : Units.map (algebraMap R ℚ : R →* ℚ) hm_unit.unit =
      Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm_pos.ne') := by
    ext
    change algebraMap R ℚ (hm_unit.unit : R) = (m : ℚ)
    rw [hm_unit.unit_spec, map_natCast, map_natCast]
  let ϖ : R := algebraMap ℤ R (p : ℤ)
  have hϖ : Irreducible ϖ := irreducible_prime_atPrime_int p
  have hπ : algebraMap R ℚ ϖ ≠ 0 := by
    change algebraMap R ℚ (algebraMap ℤ R (p : ℤ)) ≠ 0
    rw [map_natCast, map_natCast]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_rat : Units.mk0 (algebraMap R ℚ ϖ) hπ =
      Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) := by
    ext
    change algebraMap R ℚ (algebraMap ℤ R (p : ℤ)) = (p : ℚ)
    rw [map_natCast, map_natCast]
  have htame : ratPrimeTameHom p hp
      (milnorSymbolTwo ℚ (Units.map (algebraMap R ℚ : R →* ℚ) hm_unit.unit)
        (Units.mk0 (algebraMap R ℚ ϖ) hπ)) =
      Additive.ofMul (Units.map (IsLocalRing.residue R : R →* P.ResidueField) hm_unit.unit) := by
    rw [ratPrimeTameHom_milnorSymbolTwo]
    dsimp only
    rw [tameSymbol_unit_irreducible R ℚ hm_unit.unit hϖ hπ]
  rw [ratOddPrimeModSymbol, ratPrimeModTwoTameHom_modSymbol_eq, ← hum_rat, ← hp_rat, htame]
  let eRing : P.ResidueField ≃+* ZMod p :=
    (RingEquiv.ofBijective (algebraMap (ℤ ⧸ P) P.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField P)).symm.trans
      (Int.quotientSpanNatEquivZMod p)
  have hev : Units.mapEquiv eRing.toMulEquiv
      (Units.map (IsLocalRing.residue R : R →* P.ResidueField) hm_unit.unit) = u₀ := by
    ext
    change eRing (IsLocalRing.residue R (hm_unit.unit : R)) = (u₀ : ZMod p)
    rw [hm_unit.unit_spec, map_natCast, map_natCast, map_natCast]
    exact ZMod.natCast_zmod_val a
  dsimp only [toMul_ofMul]
  rw [hev]
  simp [hu₀_pow]

/-- For every odd prime $p$, `ratPrimeModTwoTameHom p hp hodd` is surjective onto
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem ratPrimeModTwoTameHom_surjective (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    Function.Surjective (ratPrimeModTwoTameHom p hp hodd) := by
  intro y
  fin_cases y
  · exact ⟨0, map_zero _⟩
  · exact ⟨ratOddPrimeModSymbol p hp hodd,
      ratPrimeModTwoTameHom_ratOddPrimeModSymbol_self p hp hodd⟩

/-- Triangular vanishing: for any odd primes $p < q$, `ratPrimeModTwoTameHom q hq hq_odd` vanishes
on `ratOddPrimeModSymbol p hp hp_odd` because both $m_p < p < q$ and $p < q$ are $q$-adic units. -/
theorem ratPrimeModTwoTameHom_ratOddPrimeModSymbol_of_lt {p q : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hq : Nat.Prime q) (hq_odd : q ≠ 2) (hpq : p < q) :
    ratPrimeModTwoTameHom q hq hq_odd (ratOddPrimeModSymbol p hp hp_odd) = 0 := by
  classical
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  let Q : Ideal ℤ := Ideal.span {(q : ℤ)}
  let Rq := Localization.AtPrime Q
  let _ : Algebra Rq ℚ := TauCeti.instAlgebraAtPrimeIntRat q
  let _ : IsFractionRing Rq ℚ := TauCeti.instIsFractionRingAtPrimeIntRat q
  let _ : IsDiscreteValuationRing Rq := TauCeti.instIsDVRAtPrimeInt q
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp_odd
  let a : ZMod p := (FiniteField.exists_nonsquare hchar).choose
  have ha : ¬ IsSquare a := (FiniteField.exists_nonsquare hchar).choose_spec
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ ⟨0, (mul_zero 0).symm⟩)
  set m : ℕ := a.val
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ ha0 ((ZMod.val_eq_zero a).mp h0)
  have hm_lt_q : m < q := (ZMod.val_lt a).trans hpq
  have hqm : ¬ q ∣ m := fun hdvd ↦ Nat.not_lt.mpr (Nat.le_of_dvd hm_pos hdvd) hm_lt_q
  have hqp : ¬ q ∣ p := fun hdvd ↦ Nat.not_lt.mpr (Nat.le_of_dvd hp.pos hdvd) hpq
  have hm_unit : IsUnit (algebraMap ℤ Rq (m : ℤ)) := nat_unit_atPrime_int hqm
  have hp_unit : IsUnit (algebraMap ℤ Rq (p : ℤ)) := nat_unit_atPrime_int hqp
  have hum_rat : Units.map (algebraMap Rq ℚ : Rq →* ℚ) hm_unit.unit =
      Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm_pos.ne') := by
    ext
    change algebraMap Rq ℚ (hm_unit.unit : Rq) = (m : ℚ)
    rw [hm_unit.unit_spec, map_natCast, map_natCast]
  have hup_rat : Units.map (algebraMap Rq ℚ : Rq →* ℚ) hp_unit.unit =
      Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) := by
    ext
    change algebraMap Rq ℚ (hp_unit.unit : Rq) = (p : ℚ)
    rw [hp_unit.unit_spec, map_natCast, map_natCast]
  have htame : ratPrimeTameHom q hq
      (milnorSymbolTwo ℚ (Units.map (algebraMap Rq ℚ : Rq →* ℚ) hm_unit.unit)
        (Units.map (algebraMap Rq ℚ : Rq →* ℚ) hp_unit.unit)) = 0 := by
    rw [ratPrimeTameHom_milnorSymbolTwo]
    dsimp only
    rw [tameSymbol_units_map Rq ℚ, ofMul_one]
  rw [ratOddPrimeModSymbol, ratPrimeModTwoTameHom_modSymbol_eq, ← hum_rat, ← hup_rat, htame]
  simp

/-- For every odd prime $p$, the class `ratOddPrimeModSymbol p hp hodd` is nonzero in
$K_2^{\mathrm{M}}(\mathbb{Q})/2$. -/
theorem ratOddPrimeModSymbol_ne_zero (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    ratOddPrimeModSymbol p hp hodd ≠ 0 := by
  intro h0
  have h1 := ratPrimeModTwoTameHom_ratOddPrimeModSymbol_self p hp hodd
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- **Sharpness of finiteness in Steinberg's theorem**: over the infinite field $\mathbb{Q}$,
$K_2^{\mathrm{M}}(\mathbb{Q})/2$ is nontrivial. -/
theorem nontrivial_milnorK2Mod_rat_two : Nontrivial (MilnorK2Mod ℚ 2) :=
  ⟨⟨ratOddPrimeModSymbol 3 (by decide) (by decide), 0,
    ratOddPrimeModSymbol_ne_zero 3 (by decide) (by decide)⟩⟩

private noncomputable def oddPrimeStep : ℕ → {p : ℕ // Nat.Prime p ∧ p ≠ 2}
  | 0 => ⟨3, by decide, by decide⟩
  | k + 1 =>
    let q : ℕ := (oddPrimeStep k).1
    let h := Nat.exists_infinite_primes (q + 1)
    ⟨h.choose, h.choose_spec.2, by
      have hq : 2 < q := lt_of_le_of_ne (oddPrimeStep k).2.1.two_le (oddPrimeStep k).2.2.symm
      exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_of_lt hq) h.choose_spec.1)⟩

private lemma strictMono_oddPrimeStep : StrictMono (fun k ↦ (oddPrimeStep k).1) :=
  strictMono_nat_of_lt_succ fun k ↦
    (Nat.exists_infinite_primes ((oddPrimeStep k).1 + 1)).choose_spec.1

/-- **Infinitude of $K_2^{\mathrm{M}}(\mathbb{Q})/2$**: the classes `ratOddPrimeModSymbol p` as $p$
ranges over odd primes form an infinite family of pairwise distinct elements of
$K_2^{\mathrm{M}}(\mathbb{Q})/2$. -/
theorem infinite_milnorK2Mod_rat_two : Infinite (MilnorK2Mod ℚ 2) := by
  refine Infinite.of_injective
    (fun k : ℕ ↦ ratOddPrimeModSymbol (oddPrimeStep k).1 (oddPrimeStep k).2.1
      (oddPrimeStep k).2.2) ?_
  intro i j hij
  dsimp only at hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hpq : (oddPrimeStep i).1 < (oddPrimeStep j).1 := strictMono_oddPrimeStep hlt
    have h0 := ratPrimeModTwoTameHom_ratOddPrimeModSymbol_of_lt
      (oddPrimeStep i).2.1 (oddPrimeStep i).2.2 (oddPrimeStep j).2.1 (oddPrimeStep j).2.2 hpq
    rw [hij, ratPrimeModTwoTameHom_ratOddPrimeModSymbol_self] at h0
    exact one_ne_zero h0
  · rfl
  · exfalso
    have hqp : (oddPrimeStep j).1 < (oddPrimeStep i).1 := strictMono_oddPrimeStep hgt
    have h0 := ratPrimeModTwoTameHom_ratOddPrimeModSymbol_of_lt
      (oddPrimeStep j).2.1 (oddPrimeStep j).2.2 (oddPrimeStep i).2.1 (oddPrimeStep i).2.2 hqp
    rw [← hij, ratPrimeModTwoTameHom_ratOddPrimeModSymbol_self] at h0
    exact one_ne_zero h0

end RatSharpness

end PaperLib.TateGaloisSymbol.MilnorMod
