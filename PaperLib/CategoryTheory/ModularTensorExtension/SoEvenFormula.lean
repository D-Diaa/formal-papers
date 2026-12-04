/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenCharacter
public import TauCeti.Algebra.Lie.HighestWeight.Weyl.Character
import TauCeti.Algebra.Lie.HighestWeight.Trivial

/-!
# Type-$D_r$ Weyl Group Bijection and Exponential Weyl Character Formula

Constructs the explicit bijection `exists_soEvenWeylEquiv` between the concrete even-signed
permutation group `SoEvenWeyl r` and `(IsKilling.rootSystem (typeDCartan r)).weylGroup` for
$r \ge 4$, matching both the weight action and the sign character, and deduces the concrete
exponential Weyl character evaluation `classical_weyl_char_eval`.
-/

@[expose] public section

open scoped BigOperators

namespace CategoryTheory

/-! ### Concrete Type-D Weyl Group Bijection and Weyl Character Evaluation -/

/-- Action of `g ∈ SoEvenWeyl r` on `SoEvenWt r` preserving common coordinate parity. -/
def soEvenWeylActWt {r : ℕ} (g : SoEvenWeyl r) (w : SoEvenWt r) : SoEvenWt r :=
  ⟨soEvenWeylAct g w.1, fun a b ↦ by
    change (boolSign (g.2.1 a) * w.1 (g.1 a)) % 2 = (boolSign (g.2.1 b) * w.1 (g.1 b)) % 2
    have hpar := w.2 (g.1 a) (g.1 b)
    cases g.2.1 a <;> cases g.2.1 b <;> simp <;> omega⟩

@[simp] lemma soEvenWeylActWt_val {r : ℕ} (g : SoEvenWeyl r) (w : SoEvenWt r) (a : Fin r) :
    (soEvenWeylActWt g w).1 a = boolSign (g.2.1 a) * w.1 (g.1 a) := rfl

/-- Coordinate linear automorphism of `Fin r → ℂ` induced by `g ∈ SoEvenWeyl r`. -/
def soEvenWeylCoordEquiv {r : ℕ} (g : SoEvenWeyl r) : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) where
  toFun v a := (boolSign (g.2.1 a) : ℂ) * v (g.1 a)
  invFun v a := (boolSign (g.2.1 (g.1.symm a)) : ℂ) * v (g.1.symm a)
  left_inv v := by
    funext a
    simp only [Equiv.apply_symm_apply, ← mul_assoc, ← Int.cast_mul, boolSign_sq, Int.cast_one,
      one_mul]
  right_inv v := by
    funext a
    simp only [Equiv.symm_apply_apply, ← mul_assoc, ← Int.cast_mul, boolSign_sq, Int.cast_one,
      one_mul]
  map_add' _ _ := by funext a; simp [mul_add]
  map_smul' _ _ := by funext a; simp [mul_left_comm]

/-- Dual-Cartan linear automorphism induced by `g ∈ SoEvenWeyl r`. -/
noncomputable def soEvenWeylDualEquiv {r : ℕ} (g : SoEvenWeyl r) :
    Module.Dual ℂ (typeDCartan r) ≃ₗ[ℂ] Module.Dual ℂ (typeDCartan r) :=
  TauCeti.typeDWeightEquiv.symm.trans ((soEvenWeylCoordEquiv g).trans TauCeti.typeDWeightEquiv)

lemma soEvenWeylDualEquiv_weightDual {r : ℕ} (g : SoEvenWeyl r) (w : SoEvenWt r) :
    soEvenWeylDualEquiv g (soEvenWeightDual r w) = soEvenWeightDual r (soEvenWeylActWt g w) := by
  simp only [soEvenWeylDualEquiv, soEvenWeightDual_def, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  congr 1; funext a
  simp only [soEvenWeylCoordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    soEvenWeylActWt_val, Int.cast_mul]
  ring

/-- Identity element of `SoEvenWeyl r`. -/
def soEvenWeylOne (r : ℕ) : SoEvenWeyl r :=
  ⟨1, ⟨fun _ ↦ false, by simp⟩⟩

lemma soEvenWeylDualEquiv_one (r : ℕ) :
    soEvenWeylDualEquiv (soEvenWeylOne r) = LinearEquiv.refl ℂ _ := by
  apply LinearEquiv.ext; intro χ
  simp only [soEvenWeylDualEquiv, LinearEquiv.trans_apply, LinearEquiv.refl_apply]
  have hid : soEvenWeylCoordEquiv (soEvenWeylOne r) (TauCeti.typeDWeightEquiv.symm χ) =
      TauCeti.typeDWeightEquiv.symm χ := by
    funext a
    simp [soEvenWeylCoordEquiv, soEvenWeylOne]
  rw [hid, LinearEquiv.apply_symm_apply]

lemma soEvenWeylDualEquiv_mul {r : ℕ} (g₁ g₂ : SoEvenWeyl r) :
    soEvenWeylDualEquiv (soEvenWeylMul g₁ g₂) =
      (soEvenWeylDualEquiv g₂).trans (soEvenWeylDualEquiv g₁) := by
  apply LinearEquiv.ext; intro χ
  simp only [soEvenWeylDualEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  congr 1; funext a
  simp only [soEvenWeylCoordEquiv, soEvenWeylMul_fst, soEvenWeylMul_snd, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Equiv.Perm.mul_apply, boolSign_xor, Int.cast_mul, mul_assoc]

lemma soEvenWeylDualEquiv_injective {r : ℕ} :
    Function.Injective (soEvenWeylDualEquiv (r := r)) := by
  intro g₁ g₂ h
  have hcoord : soEvenWeylCoordEquiv g₁ = soEvenWeylCoordEquiv g₂ := by
    apply LinearEquiv.ext; intro v; funext a
    have hv := congrArg (fun e : Module.Dual ℂ (typeDCartan r) ≃ₗ[ℂ] _ ↦
      TauCeti.typeDWeightEquiv.symm (e (TauCeti.typeDWeightEquiv v)) a) h
    simp only [soEvenWeylDualEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hv
    exact hv
  have hperm : g₁.1 = g₂.1 := by
    ext a
    let e₁ : Fin r → ℂ := Pi.single (g₁.1 a) (1 : ℂ)
    have hv := congrFun (congrArg (fun e : (Fin r → ℂ) ≃ₗ[ℂ] _ ↦ e e₁) hcoord) a
    simp only [soEvenWeylCoordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      e₁, Pi.single_eq_same, mul_one] at hv
    by_contra hne
    have hne' : g₂.1 a ≠ g₁.1 a := fun h' ↦ hne (congrArg Fin.val h'.symm)
    have h0 : Pi.single (M := fun _ : Fin r ↦ ℂ) (g₁.1 a) (1 : ℂ) (g₂.1 a) = 0 :=
      Pi.single_eq_of_ne (M := fun _ : Fin r ↦ ℂ) hne' 1
    rw [h0, mul_zero] at hv
    have hbs : (boolSign (g₁.2.1 a) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (boolSign_ne_zero _)
    exact hbs hv
  have hsign : g₁.2 = g₂.2 := by
    apply Subtype.ext; funext a
    let e₁ : Fin r → ℂ := Pi.single (g₁.1 a) (1 : ℂ)
    have hv := congrFun (congrArg (fun e : (Fin r → ℂ) ≃ₗ[ℂ] _ ↦ e e₁) hcoord) a
    simp only [soEvenWeylCoordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      e₁, hperm, Pi.single_eq_same, mul_one] at hv
    have hi : boolSign (g₁.2.1 a) = boolSign (g₂.2.1 a) := Int.cast_injective hv
    cases hb1 : g₁.2.1 a <;> cases hb2 : g₂.2.1 a <;> simp [hb1, hb2] at hi ⊢
  exact Prod.ext hperm hsign

/-- The `i`-th Bourbaki simple reflection as an element of `SoEvenWeyl r` ($r \ge 4$). -/
def soEvenSimpleWeyl (r : ℕ) (hr : 4 ≤ r) (i : Fin r) : SoEvenWeyl r :=
  if h : i.1 + 1 < r then
    ⟨Equiv.swap i ⟨i.1 + 1, h⟩, ⟨fun _ ↦ false, by simp⟩⟩
  else
    ⟨Equiv.swap ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩,
      ⟨fun a ↦ decide (a.1 = r - 2 ∨ a.1 = r - 1), by
        have hflt : (Finset.univ.filter fun a : Fin r ↦
            decide (a.1 = r - 2 ∨ a.1 = r - 1)) =
            ({⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin r)) := by
          ext a; simp [Fin.ext_iff]
        rw [hflt, Finset.card_pair]
        · exact ⟨1, rfl⟩
        · intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega⟩⟩

lemma soEvenSimpleWeyl_sign (r : ℕ) (hr : 4 ≤ r) (i : Fin r) :
    Equiv.Perm.sign (soEvenSimpleWeyl r hr i).1 = -1 := by
  unfold soEvenSimpleWeyl
  split_ifs with h
  · exact Equiv.Perm.sign_swap (by
      intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega)
  · exact Equiv.Perm.sign_swap (by
      intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega)

/-- The `i`-th simple reflection of `typeDBasis r hr` matches `soEvenWeylDualEquiv`. -/
lemma simpleReflection_weightEquiv_eq {r : ℕ} (hr : 4 ≤ r) (i : Fin r) :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
    (RootPairing.weylGroup.ofIdx P
      ((typeDBasis r hr).baseSupportEquiv i : (typeDCartan r).root)).1.weightEquiv =
      soEvenWeylDualEquiv (soEvenSimpleWeyl r hr i) := by
  dsimp only
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
  apply LinearEquiv.ext; intro χ
  have hsmul : (RootPairing.weylGroup.ofIdx P
      ((typeDBasis r hr).baseSupportEquiv i : (typeDCartan r).root)).1.weightEquiv χ =
      (RootPairing.weylGroup.ofIdx P
        ((typeDBasis r hr).baseSupportEquiv i : (typeDCartan r).root)) • χ := rfl
  rw [hsmul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply, TauCeti.rootSystem_coroot'_apply,
    LieAlgebra.IsKilling.rootSystem_coroot_apply, LieAlgebra.Basis.coroot_eq_h',
    LieAlgebra.IsKilling.rootSystem_root_apply, LieAlgebra.Basis.coe_baseSupportEquiv_apply,
    ← soEvenWeightDual_simpleRoot hr i]
  obtain ⟨v, rfl⟩ := TauCeti.typeDWeightEquiv.surjective χ
  have hcor : TauCeti.typeDWeightEquiv (K := ℂ) v ((typeDBasis r hr).h' i) =
      ∑ a : Fin r, v a * (TauCeti.DynkinType.typeDSimpleRoot r hr i a : ℂ) := by
    have hmat : (((typeDBasis r hr).h' i : typeDCartan r) :
        Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) =
        ((TauCeti.typeDDiagonalEquiv (K := ℂ) (ι := Fin r)
          (fun a ↦ (TauCeti.DynkinType.typeDSimpleRoot r hr i a : ℂ)) :
            typeDCartan r) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) := by
      have h1 : (((typeDBasis r hr).h' i : typeDCartan r) : typeDLie r) =
          TauCeti.TypeDStd.cartanGenerator (K := ℂ) r hr i :=
        TauCeti.TypeDStd.lieBasis_h (K := ℂ) r hr i
      have h2 := TauCeti.TypeDStd.cartanGenerator_eq_typeDDiagonalEquiv (K := ℂ) r hr i
      exact congrArg Subtype.val (h1.trans h2)
    rw [TauCeti.typeDWeightEquiv_apply, hmat]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    have hdiag := TauCeti.typeDDiagonalEquiv_symm_apply (K := ℂ) (ι := Fin r)
      (TauCeti.typeDDiagonalEquiv (K := ℂ) (ι := Fin r)
        (fun j ↦ (TauCeti.DynkinType.typeDSimpleRoot r hr i j : ℂ))) a
    rw [LinearEquiv.symm_apply_apply] at hdiag
    exact hdiag.symm
  have hroot : soEvenWeightDual r (soEvenSimpleRoot r i) =
      TauCeti.typeDWeightEquiv (K := ℂ)
        (fun a ↦ (TauCeti.DynkinType.typeDSimpleRoot r hr i a : ℂ)) := by
    rw [soEvenWeightDual_def]; congr 1; funext a
    simp only [soEvenSimpleRoot_val, soEvenSimpleRootVec_eq_two_mul_typeDSimpleRoot hr]
    push_cast; ring
  rw [hcor, hroot, ← map_smul, ← map_sub]
  simp only [soEvenWeylDualEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  congr 1; funext a
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, soEvenWeylCoordEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, soEvenSimpleWeyl]
  have hsingle : ∀ k : Fin r,
      ∑ b : Fin r, v b * ((Pi.single (M := fun _ : Fin r ↦ ℤ) k 1 b : ℤ) : ℂ) = v k := fun k ↦ by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  by_cases h : i.1 + 1 < r
  · rw [dite_eq_left h, TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt hr h]
    have hsum : ∑ b : Fin r, v b * (((Pi.single (M := fun _ : Fin r ↦ ℤ) i 1 -
        Pi.single (M := fun _ : Fin r ↦ ℤ) (⟨i.1 + 1, h⟩ : Fin r) 1) b : ℤ) : ℂ) =
        v i - v ⟨i.1 + 1, h⟩ := by
      simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, hsingle]
    rw [hsum]
    have hne : i ≠ (⟨i.1 + 1, h⟩ : Fin r) := by
      intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
    by_cases hai : a = i
    · rw [hai]; simp [hne]
    · by_cases ha1 : a = ⟨i.1 + 1, h⟩
      · rw [ha1]; simp [hne.symm]
      · simp [hai, ha1, Equiv.swap_apply_of_ne_of_ne hai ha1]
  · rw [dite_eq_right h, TauCeti.DynkinType.typeDSimpleRoot_of_not_add_one_lt hr h]
    have hsum : ∑ b : Fin r, v b *
        (((Pi.single (M := fun _ : Fin r ↦ ℤ) (⟨r - 2, by omega⟩ : Fin r) 1 +
          Pi.single (M := fun _ : Fin r ↦ ℤ) (⟨r - 1, by omega⟩ : Fin r) 1) b : ℤ) : ℂ) =
        v ⟨r - 2, by omega⟩ + v ⟨r - 1, by omega⟩ := by
      simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, hsingle]
    rw [hsum]
    have hne : (⟨r - 2, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := by
      intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
    by_cases ha2 : a = ⟨r - 2, by omega⟩
    · rw [ha2]; simp [hne]
    · by_cases ha1 : a = ⟨r - 1, by omega⟩
      · rw [ha1]; simp [hne.symm]
      · have hv2 : a.1 ≠ r - 2 := fun h' ↦ ha2 (Fin.ext h')
        have hv1 : a.1 ≠ r - 1 := fun h' ↦ ha1 (Fin.ext h')
        simp [ha2, ha1, hv2, hv1, Equiv.swap_apply_of_ne_of_ne ha2 ha1]

/-- Every element of `SoEvenWeyl r` ($r \ge 4$) is generated under `soEvenWeylMul` by the `r`
Bourbaki simple reflections `soEvenSimpleWeyl r hr i`. -/
private lemma soEvenWeyl_mem_closure {r : ℕ} (hr : 4 ≤ r)
    (P : SoEvenWeyl r → Prop)
    (hone : P (soEvenWeylOne r))
    (hmul : ∀ g₁ g₂, P g₁ → P g₂ → P (soEvenWeylMul g₁ g₂))
    (hgen : ∀ i : Fin r, P (soEvenSimpleWeyl r hr i))
    (g : SoEvenWeyl r) : P g := by
  let embPerm : Equiv.Perm (Fin r) → SoEvenWeyl r := fun σ ↦ ⟨σ, ⟨fun _ ↦ false, by simp⟩⟩
  have hemb_mul : ∀ σ τ, embPerm (τ * σ) = soEvenWeylMul (embPerm σ) (embPerm τ) := fun σ τ ↦ by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; funext a; rfl
  have hadj : ∀ (k : ℕ) (hk : k + 1 < r), P (embPerm (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) := by
    intro k hk
    have h := hgen ⟨k, by omega⟩
    unfold soEvenSimpleWeyl at h
    have hk' : (⟨k, by omega⟩ : Fin r).1 + 1 < r := hk
    simp only [hk', ↓reduceDIte] at h
    exact h
  have hswap_lt : ∀ (d : ℕ) (a b : Fin r), a.1 < b.1 → b.1 - a.1 = d →
      P (embPerm (Equiv.swap a b)) := by
    intro d
    induction d with
    | zero => intro a b hab hd; omega
    | succ d ih =>
      intro a b hab hd
      by_cases hd0 : d = 0
      · subst hd0
        have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hb]; exact hadj a.1 (by omega)
      · let c : Fin r := ⟨a.1 + 1, by omega⟩
        have h1 : P (embPerm (Equiv.swap a c)) := hadj a.1 (by omega)
        have h2 : P (embPerm (Equiv.swap c b)) := ih c b (by simp [c]; omega) (by simp [c]; omega)
        have hconj : Equiv.swap a b = Equiv.swap a c * Equiv.swap c b * Equiv.swap a c := by
          have hab' : a ≠ b := by intro h; have hv := congrArg Fin.val h; omega
          have hac : a ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp only [c] at hv; omega
          have hcb : c ≠ b := by intro h; have hv := congrArg Fin.val h; dsimp only [c] at hv; omega
          ext x
          by_cases hxa : x = a
          · rw [hxa]
            simp [Equiv.swap_apply_of_ne_of_ne hab'.symm hcb.symm]
          · by_cases hxb : x = b
            · rw [hxb]
              simp [Equiv.swap_apply_of_ne_of_ne hab'.symm hcb.symm]
            · by_cases hxc : x = c
              · rw [hxc]
                simp [Equiv.swap_apply_of_ne_of_ne hac.symm hcb,
                  Equiv.swap_apply_of_ne_of_ne hac hab']
              · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb,
                  Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hxc hxb]
        rw [hconj, hemb_mul, hemb_mul]
        exact hmul _ _ h1 (hmul _ _ h2 h1)
  have hperm : ∀ σ : Equiv.Perm (Fin r), P (embPerm σ) := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact hone
    | swap_mul f a b hab ih =>
      rw [hemb_mul]
      refine hmul _ _ ih ?_
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hswap_lt (b.1 - a.1) a b hlt rfl
      · rw [Equiv.swap_comm]; exact hswap_lt (a.1 - b.1) b a hgt rfl
  let pairSign (a b : Fin r) (hab : a ≠ b) : SoEvenWeyl r :=
    ⟨1, ⟨fun x ↦ decide (x = a ∨ x = b), by
      have hflt : (Finset.univ.filter fun x : Fin r ↦ decide (x = a ∨ x = b)) = {a, b} := by
        ext x; simp
      rw [hflt, Finset.card_pair hab]; exact ⟨1, rfl⟩⟩⟩
  have hne_last : (⟨r - 2, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hpair_last : P (pairSign ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ hne_last) := by
    have hfork := hgen ⟨r - 1, by omega⟩
    have hsw := hperm (Equiv.swap ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩)
    have heq : pairSign ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ hne_last =
        soEvenWeylMul (soEvenSimpleWeyl r hr ⟨r - 1, by omega⟩)
          (embPerm (Equiv.swap ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩)) := by
      unfold soEvenSimpleWeyl
      have hnot : ¬ ((⟨r - 1, by omega⟩ : Fin r).1 + 1 < r) := by dsimp only; omega
      simp only [hnot, ↓reduceDIte]
      apply Prod.ext
      · simp [soEvenWeylMul_fst, pairSign, embPerm]
      · apply Subtype.ext; funext x
        simp [soEvenWeylMul_snd, pairSign, embPerm, Fin.ext_iff]
    rw [heq]; exact hmul _ _ hfork hsw
  have hpair : ∀ a b : Fin r, (hab : a ≠ b) → P (pairSign a b hab) := by
    intro a b hab
    let p₂ : Fin r := ⟨r - 2, by omega⟩
    let p₁ : Fin r := ⟨r - 1, by omega⟩
    have hp21 : p₂ ≠ p₁ := hne_last
    obtain ⟨σ, hσa, hσb⟩ : ∃ σ : Equiv.Perm (Fin r), σ a = p₂ ∧ σ b = p₁ := by
      let σ₁ := Equiv.swap a p₂
      let b' := σ₁ b
      have hb'p2 : b' ≠ p₂ := fun h ↦ hab (σ₁.injective (by simp [b', σ₁, h]))
      let σ₂ := Equiv.swap b' p₁
      refine ⟨σ₂ * σ₁, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left, σ₂]
        exact Equiv.swap_apply_of_ne_of_ne hb'p2.symm hp21
      · simp [σ₂, b']
    have heq : pairSign a b hab =
        soEvenWeylMul (embPerm σ) (soEvenWeylMul (pairSign p₂ p₁ hp21) (embPerm σ⁻¹)) := by
      apply Prod.ext
      · simp [soEvenWeylMul_fst, pairSign, embPerm]
      · apply Subtype.ext; funext x
        simp only [soEvenWeylMul_snd, pairSign, embPerm, Bool.false_xor, Bool.xor_false]
        congr 1; apply propext
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl hσa
          · exact Or.inr hσb
        · rintro (h | h)
          · exact Or.inl (σ.injective (h.trans hσa.symm))
          · exact Or.inr (σ.injective (h.trans hσb.symm))
    rw [heq]
    exact hmul _ _ (hperm σ) (hmul _ _ hpair_last (hperm σ⁻¹))
  have hsign : ∀ (k : ℕ) (s : { s : Fin r → Bool // Even (Finset.univ.filter fun a ↦ s a).card }),
      (Finset.univ.filter fun a ↦ s.1 a).card = 2 * k → P ⟨1, s⟩ := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs0 : ∀ a, s.1 a = false := fun a ↦ by
        by_contra h
        have ha : a ∈ Finset.univ.filter fun x ↦ s.1 x := by
          simp [Bool.eq_true_of_not_eq_false h]
        have hpos : 0 < (Finset.univ.filter fun x ↦ s.1 x).card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      have heq : (⟨1, s⟩ : SoEvenWeyl r) = soEvenWeylOne r := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext; funext a; exact hs0 a
      rw [heq]; exact hone
    | succ k ih =>
      intro s hs
      have hgt1 : 1 < (Finset.univ.filter fun x ↦ s.1 x).card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
      have hsa : s.1 a = true := (Finset.mem_filter.mp ha).2
      have hsb : s.1 b = true := (Finset.mem_filter.mp hb).2
      let s' : Fin r → Bool := fun x ↦ xor (decide (x = a ∨ x = b)) (s.1 x)
      have hflt : Finset.univ.filter (fun x ↦ s' x) =
          ((Finset.univ.filter fun x ↦ s.1 x).erase a).erase b := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s']
        by_cases hxa : x = a
        · rw [hxa]; simp [hsa]
        · by_cases hxb : x = b
          · rw [hxb]; simp [hsb]
          · simp [hxa, hxb]
      have hcard' : (Finset.univ.filter fun x ↦ s' x).card = 2 * k := by
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha]
        omega
      have hs'even : Even (Finset.univ.filter fun x ↦ s' x).card := ⟨k, by omega⟩
      have hrec : P ⟨1, ⟨s', hs'even⟩⟩ := ih ⟨s', hs'even⟩ hcard'
      have heq : (⟨1, s⟩ : SoEvenWeyl r) =
          soEvenWeylMul (pairSign a b hab) ⟨1, ⟨s', hs'even⟩⟩ := by
        apply Prod.ext
        · simp [soEvenWeylMul_fst, pairSign]
        · apply Subtype.ext; funext x
          simp only [soEvenWeylMul_snd, pairSign, Equiv.Perm.one_apply, s']
          by_cases hx : x = a ∨ x = b <;> cases s.1 x <;> simp [hx]
      rw [heq]; exact hmul _ _ (hpair a b hab) hrec
  rcases g.2.2 with ⟨k, hk⟩
  have hgs : P ⟨1, g.2⟩ := hsign k g.2 (by omega)
  have heq : g = soEvenWeylMul ⟨1, g.2⟩ (embPerm g.1) := by
    apply Prod.ext
    · simp [soEvenWeylMul_fst, embPerm]
    · apply Subtype.ext; funext a; simp [soEvenWeylMul_snd, embPerm]
  rw [heq]
  exact hmul _ _ hgs (hperm g.1)

private lemma exists_soEvenWeylEquiv_aux {r : ℕ} (hr : 4 ≤ r)
    {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (bsEquiv : Fin r ≃ b.support)
    (wtMap : SoEvenWt r → M)
    (dualEquiv : SoEvenWeyl r → (M ≃ₗ[ℂ] M))
    (hdual_one : dualEquiv (soEvenWeylOne r) = LinearEquiv.refl ℂ M)
    (hdual_mul : ∀ g₁ g₂, dualEquiv (soEvenWeylMul g₁ g₂) = (dualEquiv g₂).trans (dualEquiv g₁))
    (hdual_inj : Function.Injective dualEquiv)
    (hdual_wt : ∀ g w, dualEquiv g (wtMap w) = wtMap (soEvenWeylActWt g w))
    (hgen : ∀ i : Fin r,
      (RootPairing.weylGroup.ofIdx P (bsEquiv i : ι)).1.weightEquiv =
        dualEquiv (soEvenSimpleWeyl r hr i)) :
    ∃ e : SoEvenWeyl r ≃ P.weylGroup,
      (∀ (g : SoEvenWeyl r) (w : SoEvenWt r),
        (e g) • wtMap w = wtMap (soEvenWeylActWt g w)) ∧
      (∀ g : SoEvenWeyl r,
        TauCeti.weylSign P b (e g) = Equiv.Perm.sign g.1) := by
  classical
  have hone_we : ((1 : P.weylGroup).1.weightEquiv) = LinearEquiv.refl ℂ M := by
    apply LinearEquiv.ext; intro χ; rfl
  have hmul_we : ∀ w₁ w₂ : P.weylGroup,
      (w₁ * w₂).1.weightEquiv = w₂.1.weightEquiv.trans w₁.1.weightEquiv := fun w₁ w₂ ↦ by
    apply LinearEquiv.ext; intro χ; rfl
  have hex_mem : ∀ w : P.weylGroup,
      ∃ g : SoEvenWeyl r, w.1.weightEquiv = dualEquiv g := by
    intro w
    obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
    induction l with
    | nil =>
      rw [TauCeti.wordProd_nil]
      exact ⟨soEvenWeylOne r, hone_we.trans hdual_one.symm⟩
    | cons j l ih =>
      rcases ih with ⟨g, hg⟩
      obtain ⟨i, hi⟩ := bsEquiv.surjective j
      have hj : (bsEquiv i : ι) = (j : ι) := congrArg Subtype.val hi
      refine ⟨soEvenWeylMul (soEvenSimpleWeyl r hr i) g, ?_⟩
      rw [TauCeti.wordProd_cons, hmul_we, ← hj, hgen i, hg, hdual_mul]
  choose toG htoG using hex_mem
  have htoG_inj : Function.Injective toG := by
    intro w₁ w₂ h
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    change w₁.1.weightEquiv = w₂.1.weightEquiv
    rw [htoG w₁, htoG w₂, h]
  have htoG_surj : Function.Surjective toG := by
    intro g
    refine soEvenWeyl_mem_closure hr (fun g ↦ ∃ w : P.weylGroup, toG w = g) ?_ ?_ ?_ g
    · refine ⟨1, hdual_inj ?_⟩
      rw [← htoG 1, hdual_one, hone_we]
    · rintro g₁ g₂ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
      refine ⟨w₁ * w₂, hdual_inj ?_⟩
      rw [← htoG (w₁ * w₂), hdual_mul, ← htoG w₁, ← htoG w₂, hmul_we]
    · intro i
      let si : P.weylGroup := RootPairing.weylGroup.ofIdx P (bsEquiv i : ι)
      refine ⟨si, hdual_inj ?_⟩
      rw [← htoG si]
      exact hgen i
  let e : SoEvenWeyl r ≃ P.weylGroup := (Equiv.ofBijective toG ⟨htoG_inj, htoG_surj⟩).symm
  have he_eq : ∀ g : SoEvenWeyl r, (e g).1.weightEquiv = dualEquiv g := fun g ↦ by
    have h1 := htoG (e g)
    have h2 : toG (e g) = g := (Equiv.ofBijective toG ⟨htoG_inj, htoG_surj⟩).apply_symm_apply g
    rwa [h2] at h1
  have htoG_mul : ∀ w₁ w₂ : P.weylGroup, toG (w₁ * w₂) = soEvenWeylMul (toG w₁) (toG w₂) := by
    intro w₁ w₂
    apply hdual_inj
    rw [← htoG (w₁ * w₂), hdual_mul, ← htoG w₁, ← htoG w₂, hmul_we]
  have htoG_one : toG 1 = soEvenWeylOne r := hdual_inj (by
    rw [← htoG 1, hdual_one, hone_we])
  have hsign_hom : ∀ w : P.weylGroup,
      TauCeti.weylSign P b w = Equiv.Perm.sign (toG w).1 := by
    intro w
    obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
    induction l with
    | nil =>
      rw [TauCeti.wordProd_nil, map_one, htoG_one]
      simp [soEvenWeylOne]
    | cons j l ih =>
      obtain ⟨i, hi⟩ := bsEquiv.surjective j
      have hj : (bsEquiv i : ι) = (j : ι) := congrArg Subtype.val hi
      have hti : toG (RootPairing.weylGroup.ofIdx P (j : ι)) =
          soEvenSimpleWeyl r hr i := hdual_inj (by
        rw [← htoG, ← hj]; exact hgen i)
      rw [TauCeti.wordProd_cons, map_mul, htoG_mul, soEvenWeylMul_fst, map_mul, mul_comm,
        TauCeti.weylSign_ofIdx, hti, soEvenSimpleWeyl_sign r hr i, ih]
  refine ⟨e, fun g w ↦ ?_, fun g ↦ ?_⟩
  · change (e g).1.weightEquiv (wtMap w) = _
    rw [he_eq g, hdual_wt]
  · rw [hsign_hom (e g)]
    have h2 : toG (e g) = g := (Equiv.ofBijective toG ⟨htoG_inj, htoG_surj⟩).apply_symm_apply g
    rw [h2]

/-- Explicit bijection `SoEvenWeyl r ≃ P.weylGroup` matching the dual-Cartan action and sign
character for $\mathfrak{so}_{2r}(\mathbb{C})$ ($r \ge 4$). -/
theorem exists_soEvenWeylEquiv (r : ℕ) (hr : 4 ≤ r) :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
    ∃ e : SoEvenWeyl r ≃ P.weylGroup,
      (∀ (g : SoEvenWeyl r) (w : SoEvenWt r),
        (e g) • soEvenWeightDual r w = soEvenWeightDual r (soEvenWeylActWt g w)) ∧
      (∀ g : SoEvenWeyl r,
        TauCeti.weylSign P (typeDBasis r hr).base (e g) = Equiv.Perm.sign g.1) := by
  dsimp only
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  exact exists_soEvenWeylEquiv_aux hr (LieAlgebra.IsKilling.rootSystem (typeDCartan r))
    (typeDBasis r hr).base (typeDBasis r hr).baseSupportEquiv (soEvenWeightDual r)
    soEvenWeylDualEquiv (soEvenWeylDualEquiv_one r) soEvenWeylDualEquiv_mul
    soEvenWeylDualEquiv_injective soEvenWeylDualEquiv_weightDual
    (fun i ↦ simpleReflection_weightEquiv_eq hr i)

private lemma weylDenominator_eq_weylNumerator_zero_of_isKilling
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    [Fintype (LieAlgebra.IsKilling.rootSystem H).weylGroup]
    (h0 : TauCeti.IsDominantIntegral b 0) :
    TauCeti.weylDenominator (LieAlgebra.IsKilling.rootSystem H) b =
      TauCeti.weylNumerator (LieAlgebra.IsKilling.rootSystem H) b 0 := by
  let M0 := TauCeti.irreducibleQuotient b (0 : Module.Dual ℂ H)
  let _ : FiniteDimensional ℂ M0 :=
    TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral h0
  have hv := TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b (0 : Module.Dual ℂ H)
  have hgen := TauCeti.lieSpan_irreducibleQuotientGenerator_eq_top b (0 : Module.Dual ℂ H)
  have htriv : LieModule.IsTrivial L M0 :=
    TauCeti.isTrivial_of_isHighestWeightVector_weight_zero_of_lieSpan_eq_top hv hgen
  have hch1 : TauCeti.formalCharacter ℂ H M0 = 1 := by
    ext χ
    by_cases hχ : χ = 0
    · subst hχ
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      exact TauCeti.formalCharacter_coeff_eq_one_of_isHighestWeightVector_of_lieSpan_eq_top hv hgen
    · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne hχ]
      rw [TauCeti.formalCharacter_coeff]
      have hzero : ∀ m : M0, m ∈ LieModule.genWeightSpace M0 (χ : H → ℂ) → m = 0 := by
        intro m hm
        obtain ⟨x, hx⟩ : ∃ x : H, χ x ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hχ (LinearMap.ext hall)
        obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace M0 (χ : H → ℂ) m).mp hm x
        have hpow : ∀ n : ℕ,
            ((LieModule.toEnd ℂ H M0 x - χ x • (1 : Module.End ℂ M0)) ^ n) m =
              (-χ x) ^ n • m := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.sub_apply, LinearMap.smul_apply,
              one_apply_eq_self]
            have hact : LieModule.toEnd ℂ H M0 x ((-χ x) ^ n • m) = 0 := by
              change ⁅(x : L), (-χ x) ^ n • m⁆ = 0
              exact htriv.trivial _ _
            rw [hact, zero_sub, ← neg_smul, smul_smul, pow_succ']
        rw [hpow k] at hk
        have hne0 : (-χ x) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr hx)
        exact (smul_eq_zero.mp hk).resolve_left hne0
      let _ : Subsingleton ↥(LieModule.genWeightSpace M0 (χ : H → ℂ)) :=
        ⟨fun a b ↦ Subtype.ext (by rw [hzero a.1 a.2, hzero b.1 b.2])⟩
      simp [Module.finrank_zero_of_subsingleton]
  have hwcf := TauCeti.formalCharacter_mul_weylDenominator_eq_weylNumerator hv hgen
  rwa [hch1, one_mul] at hwcf

private lemma classical_weyl_char_eval_aux {r : ℕ}
    {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    [Fintype P.weylGroup] (b : P.Base)
    (wtMap : SoEvenWt r →+ M) (hwt_inj : Function.Injective wtMap)
    (w : SoEvenWt r)
    (hρ : TauCeti.weylVector P b = wtMap (soEvenTwoRho r))
    (e : SoEvenWeyl r ≃ P.weylGroup)
    (he_act : ∀ (g : SoEvenWeyl r) (u : SoEvenWt r),
      (e g) • wtMap u = wtMap (soEvenWeylActWt g u))
    (he_sign : ∀ g : SoEvenWeyl r, TauCeti.weylSign P b (e g) = Equiv.Perm.sign g.1)
    (ch : AddMonoidAlgebra ℤ M)
    (hwcf : ch * TauCeti.weylDenominator P b = TauCeti.weylNumerator P b (wtMap w))
    (hdenom : TauCeti.weylDenominator P b = TauCeti.weylNumerator P b 0)
    (chFn : SoEvenWt r → ℕ)
    (hch_eq_fn : ∀ μ : SoEvenWt r, ch.coeff (wtMap μ) = (chFn μ : ℤ))
    (hch_range : ∀ χ : M, ch.coeff χ ≠ 0 → ∃ μ : SoEvenWt r, χ = wtMap μ)
    (S : Finset (SoEvenWt r)) (hS : ∀ μ, chFn μ ≠ 0 → μ ∈ S)
    (x : Fin r → ℂ)
    (expHom : Multiplicative M →* ℂ)
    (hexp_wt : ∀ μ : SoEvenWt r,
      expHom (Multiplicative.ofAdd (wtMap μ)) = Complex.exp (∑ a : Fin r, (μ.1 a : ℂ) * x a)) :
    (∑ μ ∈ S, (chFn μ : ℂ) * Complex.exp (∑ a : Fin r, (μ.1 a : ℂ) * x a)) *
      (∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
        Complex.exp (∑ a : Fin r, (soEvenWeylAct g (soEvenTwoRho r).1 a : ℂ) * x a)) =
      ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
        Complex.exp (∑ a : Fin r, (soEvenWeylAct g (w + soEvenTwoRho r).1 a : ℂ) * x a) := by
  classical
  let ρ := TauCeti.weylVector P b
  have hshift : ch * (TauCeti.weylDenominator P b * AddMonoidAlgebra.single ρ (1 : ℤ)) =
      TauCeti.weylNumerator P b (wtMap w) * AddMonoidAlgebra.single ρ (1 : ℤ) := by
    rw [← mul_assoc, hwcf]
  let φ : AddMonoidAlgebra ℤ M →ₐ[ℤ] ℂ := AddMonoidAlgebra.lift ℤ ℂ M expHom
  have hφ_single : ∀ (μ : SoEvenWt r) (c : ℤ),
      φ (AddMonoidAlgebra.single (wtMap μ) c) =
        (c : ℂ) * Complex.exp (∑ a : Fin r, (μ.1 a : ℂ) * x a) := fun μ c ↦ by
    dsimp only [φ]
    rw [AddMonoidAlgebra.lift_single, hexp_wt, zsmul_eq_mul]
  have hφ_num : ∀ u : SoEvenWt r,
      φ (TauCeti.weylNumerator P b (wtMap u) * AddMonoidAlgebra.single ρ (1 : ℤ)) =
        ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
          Complex.exp (∑ a : Fin r, (soEvenWeylAct g (u + soEvenTwoRho r).1 a : ℂ) * x a) := by
    intro u
    rw [TauCeti.weylNumerator_def, Finset.sum_mul, map_sum]
    refine Fintype.sum_equiv e.symm _ _ fun y ↦ ?_
    rw [AddMonoidAlgebra.single_mul_single, mul_one, TauCeti.dotAction_add_weylVector]
    have hact : y • (wtMap u + ρ) = wtMap (soEvenWeylActWt (e.symm y) (u + soEvenTwoRho r)) := by
      have h1 := he_act (e.symm y) (u + soEvenTwoRho r)
      rwa [e.apply_symm_apply, map_add, ← hρ] at h1
    have hsg : TauCeti.weylSign P b y = Equiv.Perm.sign (e.symm y).1 := by
      have h1 := he_sign (e.symm y)
      rwa [e.apply_symm_apply] at h1
    rw [hact, hφ_single, hsg]
    rfl
  have hφ_ch : φ ch =
      ∑ μ ∈ S, (chFn μ : ℂ) * Complex.exp (∑ a : Fin r, (μ.1 a : ℂ) * x a) := by
    have hch_supp : ch.coeff.support ⊆ S.image wtMap := by
      intro χ hχ
      have hne : ch.coeff χ ≠ 0 := Finsupp.mem_support_iff.mp hχ
      obtain ⟨μ, rfl⟩ := hch_range χ hne
      have hμne : chFn μ ≠ 0 := by
        rw [hch_eq_fn μ] at hne
        exact Int.natCast_ne_zero.mp hne
      exact Finset.mem_image_of_mem _ (hS μ hμne)
    have hch_eq : ch = ∑ χ ∈ S.image wtMap, AddMonoidAlgebra.single χ (ch.coeff χ) := by
      ext χ
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hmem : χ ∈ S.image wtMap
      · rw [Finset.sum_eq_single χ]
        · simp
        · intro χ' _ hne; simp [hne]
        · intro h; exact (h hmem).elim
      · rw [Finset.sum_eq_zero]
        · exact Finsupp.notMem_support_iff.mp fun hs ↦ hmem (hch_supp hs)
        · intro χ' hχ'
          have hne : χ' ≠ χ := fun h ↦ hmem (h ▸ hχ')
          simp [hne]
    rw [hch_eq, map_sum, Finset.sum_image (fun _ _ _ _ h ↦ hwt_inj h)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hφ_single μ, hch_eq_fn μ, Int.cast_natCast]
  have heval := congrArg φ hshift
  rw [map_mul, hφ_ch, hdenom, ← map_zero wtMap, hφ_num 0, hφ_num w] at heval
  simpa using heval

/-- **Concrete Exponential Weyl Character Formula for $\mathfrak{so}_{2r}$** ($r \ge 4$):
for any dominant weight `w ∈ SoEvenWt r`, any finite superset `S` of the weights of `L(w)`, and any
evaluation vector `x : Fin r → ℂ`,
$$
\left(\sum_{\mu \in S} \mathrm{ch}(L(w))_\mu \, e^{\sum_a \mu_a x_a}\right)
\left(\sum_{g \in W(D_r)} \mathrm{sgn}(g) \, e^{\sum_a (g \cdot 2\rho)_a x_a}\right)
= \sum_{g \in W(D_r)} \mathrm{sgn}(g) \, e^{\sum_a (g \cdot (w + 2\rho))_a x_a}.
$$
-/
theorem classical_weyl_char_eval {r : ℕ} (hr : 4 ≤ r) (w : SoEvenWt r) (hw : soEvenDominant r w)
    (S : Finset (SoEvenWt r)) (hS : ∀ μ, classicalChar r hr w hw μ ≠ 0 → μ ∈ S)
    (x : Fin r → ℂ) :
    (∑ μ ∈ S, (classicalChar r hr w hw μ : ℂ) *
        Complex.exp (∑ a : Fin r, (μ.1 a : ℂ) * x a)) *
      (∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
        Complex.exp (∑ a : Fin r, (soEvenWeylAct g (soEvenTwoRho r).1 a : ℂ) * x a)) =
      ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
        Complex.exp (∑ a : Fin r, (soEvenWeylAct g (w + soEvenTwoRho r).1 a : ℂ) * x a) := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
  have _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  let b := typeDBasis r hr
  have hw' : TauCeti.IsDominantIntegral b.base (soEvenWeightDual r w) :=
    (isDominantIntegral_soEvenWeightDual_iff hr w).mpr hw
  have h0dom : soEvenDominant r 0 := fun i ↦ by rw [soEvenCartanPair_zero]
  have h0' : TauCeti.IsDominantIntegral b.base (0 : Module.Dual ℂ (typeDCartan r)) := by
    rw [← soEvenWeightDual_zero r]
    exact (isDominantIntegral_soEvenWeightDual_iff hr 0).mpr h0dom
  let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hw'
  obtain ⟨e, he_act, he_sign⟩ := exists_soEvenWeylEquiv r hr
  let wtMap : SoEvenWt r →+ Module.Dual ℂ (typeDCartan r) := {
    toFun := soEvenWeightDual r
    map_zero' := soEvenWeightDual_zero r
    map_add' := soEvenWeightDual_add r }
  let expHom : Multiplicative (Module.Dual ℂ (typeDCartan r)) →* ℂ := {
    toFun := fun χ ↦ Complex.exp
      (∑ a : Fin r, 2 * TauCeti.typeDWeightEquiv.symm (Multiplicative.toAdd χ) a * x a)
    map_one' := by simp
    map_mul' := fun χ₁ χ₂ ↦ by
      rw [← Complex.exp_add]; congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [toAdd_mul, map_add, Pi.add_apply]; ring }
  have hexp_wt : ∀ μ : SoEvenWt r,
      expHom (Multiplicative.ofAdd (wtMap μ)) = Complex.exp (∑ a : Fin r, (μ.1 a : ℂ) * x a) :=
    fun μ ↦ by
      simp only [expHom, wtMap, MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, toAdd_ofAdd, soEvenWeightDual_def, LinearEquiv.symm_apply_apply]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hwcf := TauCeti.formalCharacter_mul_weylDenominator_eq_weylNumerator
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b.base (soEvenWeightDual r w))
    (TauCeti.lieSpan_irreducibleQuotientGenerator_eq_top b.base (soEvenWeightDual r w))
  have hdenom := weylDenominator_eq_weylNumerator_zero_of_isKilling b.base h0'
  exact classical_weyl_char_eval_aux P b.base wtMap (soEvenWeightDual_injective r) w
    (soEvenWeightDual_twoRho hr).symm e he_act he_sign
    (TauCeti.formalCharacter ℂ (typeDCartan r)
      (TauCeti.irreducibleQuotient b.base (soEvenWeightDual r w)))
    hwcf hdenom (classicalChar r hr w hw)
    (fun μ ↦ by
      rw [← TauCeti.irreducibleFormalCharacter_def b.base ⟨soEvenWeightDual r w, hw'⟩]
      exact (classicalChar_cast_eq_coeff hr w hw μ).symm)
    (fun χ hχ ↦ by
      rw [← TauCeti.irreducibleFormalCharacter_def b.base ⟨soEvenWeightDual r w, hw'⟩] at hχ
      obtain ⟨μ, hμ, _⟩ := irreducibleFormalCharacter_support_in_range hr w hw χ hχ
      exact ⟨μ, hμ⟩)
    S hS x expHom hexp_wt

end CategoryTheory
