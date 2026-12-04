module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.NormNum.Prime

/-!
# Wreath-Product Order Bounds and `AGL(3, 2)` Recognition

This module establishes the wreath-product order divisibility bound for transitive permutation
groups acting on the translates of a nonempty subset and recognizes subgroups of `Perm (Fin 8)` of
order `1344` containing a regular normal elementary abelian subgroup of order `8` as `AGL(3, 2)`.

## Main declarations

- `Equiv.Perm.card_dvd_wreath_of_nonempty`: wreath-product order bound `|H| ∣ (b!)^k * k!` for a
  transitive permutation group and a nonempty subset of size `b` with `k` translates.
- `Equiv.Perm.mulEquiv_agl32_of_regular_elemAbelian_eight`: any subgroup `K ≤ Perm (Fin 8)` of
  order `1344` containing a regular elementary abelian normal subgroup `V` of order `8` is
  isomorphic to `AGL(3, 2) = ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))`.
-/

@[expose] public section

open scoped Pointwise

namespace Equiv.Perm

section WreathBound

/-- If `H ≤ Perm α` acts transitively on finite `α` and `B : Set α` is a nonempty subset of size
`b` with `k` translates in `orbit H B`, then `Nat.card H ∣ b.factorial ^ k * k.factorial`. -/
theorem card_dvd_wreath_of_nonempty {α : Type*} [Finite α]
    {H : Subgroup (Perm α)} [MulAction.IsPretransitive H α]
    {B : Set α} (hBne : B.Nonempty) :
    Nat.card H ∣ (B.ncard.factorial) ^ ((MulAction.orbit H B).ncard) *
      ((MulAction.orbit H B).ncard).factorial := by
  classical
  cases nonempty_fintype α
  let Orb := MulAction.orbit H B
  have hmem_orb : ∀ (g : H) (C : Orb), g • C.1 ∈ Orb := fun g C ↦ by
    obtain ⟨h, hC⟩ := C.2
    dsimp only at hC
    exact ⟨g * h, by change (g * h) • B = g • C.1; rw [mul_smul, hC]⟩
  let toPermOrb : H →* Perm Orb :=
    { toFun := fun g ↦
        { toFun := fun C ↦ ⟨g • C.1, hmem_orb g C⟩
          invFun := fun C ↦ ⟨g⁻¹ • C.1, hmem_orb g⁻¹ C⟩
          left_inv := fun C ↦ Subtype.ext (inv_smul_smul g C.1)
          right_inv := fun C ↦ Subtype.ext (smul_inv_smul g C.1) }
      map_one' := Equiv.ext fun C ↦ Subtype.ext (one_smul H C.1)
      map_mul' := fun g₁ g₂ ↦ Equiv.ext fun C ↦ Subtype.ext (mul_smul g₁ g₂ C.1) }
  have hOrb_card : Nat.card Orb = Orb.ncard := (Set.ncard_eq_toFinset_card' Orb).symm ▸ by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hrange_dvd : Nat.card toPermOrb.range ∣ Orb.ncard.factorial := by
    have hd := Subgroup.card_subgroup_dvd_card toPermOrb.range
    rwa [Nat.card_perm, hOrb_card] at hd
  have hker_fix : ∀ (g : toPermOrb.ker) (C : Orb), g.1 • C.1 = C.1 := fun g C ↦
    congrArg (fun f : Perm Orb ↦ (f C).1) (MonoidHom.mem_ker.mp g.2)
  let restrictKer : toPermOrb.ker →* (∀ C : Orb, Perm C.1) :=
    { toFun := fun g C ↦
        { toFun := fun x ↦ ⟨g.1.1 x.1, by
            have hx : g.1 • x.1 ∈ g.1 • C.1 := Set.smul_mem_smul_set x.2
            rwa [hker_fix g C] at hx⟩
          invFun := fun x ↦ ⟨g.1.1⁻¹ x.1, by
            have hx : g.1⁻¹ • x.1 ∈ g.1⁻¹ • C.1 := Set.smul_mem_smul_set x.2
            have h1 : g.1⁻¹ • C.1 = C.1 := hker_fix g⁻¹ C
            rwa [h1] at hx⟩
          left_inv := fun x ↦ Subtype.ext (g.1.1.left_inv x.1)
          right_inv := fun x ↦ Subtype.ext (g.1.1.right_inv x.1) }
      map_one' := by ext C x; rfl
      map_mul' := fun g₁ g₂ ↦ by ext C x; rfl }
  have hker_inj : Function.Injective restrictKer := by
    intro g₁ g₂ hEq
    apply Subtype.ext; apply Subtype.ext; ext x
    obtain ⟨b₀, hb₀⟩ := hBne
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H b₀ x
    let C : Orb := ⟨h • B, ⟨h, rfl⟩⟩
    have hxC : x ∈ C.1 := hh ▸ Set.smul_mem_smul_set hb₀
    exact congrArg (fun f : ∀ C : Orb, Perm C.1 ↦ (f C ⟨x, hxC⟩).1) hEq
  have hker_dvd : Nat.card toPermOrb.ker ∣ (B.ncard.factorial) ^ Orb.ncard := by
    have hd := Subgroup.card_dvd_of_injective restrictKer hker_inj
    have hprod : Nat.card (∀ C : Orb, Perm C.1) = (B.ncard.factorial) ^ Orb.ncard := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      have hterm : ∀ C : Orb, Fintype.card (Perm C.1) = B.ncard.factorial := fun C ↦ by
        obtain ⟨h, hC⟩ := C.2
        rw [Fintype.card_perm]
        congr 1
        have hnc : C.1.ncard = B.ncard := by
          have himg : C.1 = h.1 '' B := hC.symm
          rw [himg, Set.ncard_image_of_injective B h.1.injective]
        rw [← hnc, Set.ncard_eq_toFinset_card', Set.toFinset_card]
      simp only [hterm, Finset.prod_const, Finset.card_univ]
      rw [← Nat.card_eq_fintype_card, hOrb_card]
    rwa [hprod] at hd
  have hmul : Nat.card H = Nat.card toPermOrb.ker * Nat.card toPermOrb.range := by
    have h1 := Subgroup.card_mul_index toPermOrb.ker
    have h2 : toPermOrb.ker.index = Nat.card toPermOrb.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange toPermOrb).toEquiv
    rw [← h2, h1]
  rw [hmul]
  exact Nat.mul_dvd_mul hker_dvd hrange_dvd

end WreathBound

section AffineEightRecognition

private lemma card_affineEquiv_fin_three_zmod_two :
    Nat.card ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)) = 1344 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Fin 3 → ZMod 2
  let eAff : (V ≃ᵃ[ZMod 2] V) ≃ (V ≃ₗ[ZMod 2] V) × V :=
    { toFun := fun f ↦ (f.linear, f 0)
      invFun := fun p ↦
        { toEquiv := p.1.toEquiv.trans (Equiv.addRight p.2)
          linear := p.1
          map_vadd' := fun q v ↦ by
            change p.1 (v + q) + p.2 = p.1 v + (p.1 q + p.2)
            rw [p.1.map_add, add_assoc] }
      left_inv := fun f ↦ AffineEquiv.ext fun x ↦ by
        change f.linear x + f 0 = f x
        have h := f.map_vadd (0 : V) x
        change f (x + 0) = f.linear x + f 0 at h
        simpa using h.symm
      right_inv := fun ⟨L, b⟩ ↦ Prod.ext rfl (by simp) }
  rw [Nat.card_congr eAff, Nat.card_prod]
  have hLin : Nat.card (V ≃ₗ[ZMod 2] V) = 168 := by
    let eGL : (V ≃ₗ[ZMod 2] V) ≃* GL (Fin 3) (ZMod 2) :=
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (R := ZMod 2) (M := V)).symm.trans
        Matrix.GeneralLinearGroup.toLin.symm
    rw [Nat.card_congr eGL.toEquiv, Matrix.card_GL_field (𝔽 := ZMod 2) 3, ZMod.card]
    decide
  have hV : Nat.card V = 8 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hLin, hV]

private lemma exists_addEquiv_fin_three_zmod_two_of_card_eight_sq_eq_one {V : Type*} [Group V]
    [Fintype V] (hV : Fintype.card V = 8) (hsq : ∀ v : V, v * v = 1) :
    ∃ φ : V ≃ (Fin 3 → ZMod 2), ∀ u v : V, φ (u * v) = φ u + φ v := by
  classical
  have hinv : ∀ v : V, v⁻¹ = v := fun v ↦ inv_eq_of_mul_eq_one_right (hsq v)
  have hcomm : ∀ u v : V, u * v = v * u := fun u v ↦ by
    calc u * v = (u * v)⁻¹ := (hinv (u * v)).symm
      _ = v⁻¹ * u⁻¹ := mul_inv_rev u v
      _ = v * u := by rw [hinv v, hinv u]
  have hex1 : ∃ e₁ : V, e₁ ≠ 1 := by
    have hlt : ({1} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_singleton, Finset.card_univ, hV]; omega
    obtain ⟨e₁, _, he₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨e₁, Finset.notMem_singleton.mp he₁⟩
  obtain ⟨e₁, he₁⟩ := hex1
  let S₁ : Finset V := {1, e₁}
  have hS₁_le : S₁.card ≤ 2 := Finset.card_insert_le _ _
  have hex2 : ∃ e₂ : V, e₂ ∉ S₁ := by
    have hlt : S₁.card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ, hV]; omega
    obtain ⟨e₂, _, he₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨e₂, he₂⟩
  obtain ⟨e₂, he₂⟩ := hex2
  let S₂ : Finset V := {1, e₁, e₂, e₁ * e₂}
  have hS₂_le : S₂.card ≤ 4 := by
    calc S₂.card ≤ ({e₁, e₂, e₁ * e₂} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({e₂, e₁ * e₂} : Finset V).card + 1 + 1 := by
        have := Finset.card_insert_le e₁ {e₂, e₁ * e₂}; omega
      _ ≤ ({e₁ * e₂} : Finset V).card + 1 + 1 + 1 := by
        have := Finset.card_insert_le e₂ {e₁ * e₂}; omega
      _ = 4 := by simp
  have hex3 : ∃ e₃ : V, e₃ ∉ S₂ := by
    have hlt : S₂.card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ, hV]; omega
    obtain ⟨e₃, _, he₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨e₃, he₃⟩
  obtain ⟨e₃, he₃⟩ := hex3
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hpow_add : ∀ (e : V) (a b : ZMod 2), e ^ (a + b).val = e ^ a.val * e ^ b.val :=
    fun e a b ↦ by
      rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
        simp [hval0, hval1, h11, hsq]
  let f : (Fin 3 → ZMod 2) → V := fun c ↦
    e₁ ^ (c 0).val * e₂ ^ (c 1).val * e₃ ^ (c 2).val
  have hf_add : ∀ a b : Fin 3 → ZMod 2, f (a + b) = f a * f b := fun a b ↦ by
    simp only [f, Pi.add_apply, hpow_add]
    have hc12 : e₁ ^ (b 0).val * e₂ ^ (a 1).val = e₂ ^ (a 1).val * e₁ ^ (b 0).val := hcomm _ _
    have hc13 : e₁ ^ (b 0).val * e₃ ^ (a 2).val = e₃ ^ (a 2).val * e₁ ^ (b 0).val := hcomm _ _
    have hc23 : e₂ ^ (b 1).val * e₃ ^ (a 2).val = e₃ ^ (a 2).val * e₂ ^ (b 1).val := hcomm _ _
    calc e₁ ^ (a 0).val * e₁ ^ (b 0).val * (e₂ ^ (a 1).val * e₂ ^ (b 1).val) *
          (e₃ ^ (a 2).val * e₃ ^ (b 2).val)
        = e₁ ^ (a 0).val * (e₁ ^ (b 0).val * e₂ ^ (a 1).val) * e₂ ^ (b 1).val *
          (e₃ ^ (a 2).val * e₃ ^ (b 2).val) := by group
      _ = e₁ ^ (a 0).val * e₂ ^ (a 1).val * (e₁ ^ (b 0).val * e₂ ^ (b 1).val) *
          (e₃ ^ (a 2).val * e₃ ^ (b 2).val) := by rw [hc12]; group
      _ = e₁ ^ (a 0).val * e₂ ^ (a 1).val * (e₁ ^ (b 0).val * (e₂ ^ (b 1).val * e₃ ^ (a 2).val)) *
          e₃ ^ (b 2).val := by group
      _ = e₁ ^ (a 0).val * e₂ ^ (a 1).val * (e₁ ^ (b 0).val * e₃ ^ (a 2).val) *
          e₂ ^ (b 1).val * e₃ ^ (b 2).val := by rw [hc23]; group
      _ = e₁ ^ (a 0).val * e₂ ^ (a 1).val * e₃ ^ (a 2).val *
          (e₁ ^ (b 0).val * e₂ ^ (b 1).val * e₃ ^ (b 2).val) := by rw [hc13]; group
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hdiff : f (a + b) = 1 := by rw [hf_add, hab, hsq]
    have hzero : ∀ c : Fin 3 → ZMod 2, f c = 1 → c = 0 := fun c hc ↦ by
      have hc2 : c 2 = 0 := by
        rcases hz2 (c 2) with h0 | h1
        · exact h0
        · exfalso
          have h2 : e₁ ^ (c 0).val * e₂ ^ (c 1).val * e₃ = 1 := by
            simpa [f, h1, hval1] using hc
          have heq : e₃ = e₁ ^ (c 0).val * e₂ ^ (c 1).val := by
            calc e₃ = (e₁ ^ (c 0).val * e₂ ^ (c 1).val) *
                  (e₁ ^ (c 0).val * e₂ ^ (c 1).val * e₃) := by
                  rw [← mul_assoc, hsq, one_mul]
              _ = e₁ ^ (c 0).val * e₂ ^ (c 1).val := by rw [h2, mul_one]
          apply he₃
          rw [heq]
          rcases hz2 (c 0) with h0 | h0 <;> rcases hz2 (c 1) with h1' | h1' <;>
            simp [S₂, h0, h1', hval0, hval1]
      have hc1 : c 1 = 0 := by
        rcases hz2 (c 1) with h0 | h1
        · exact h0
        · exfalso
          have h2 : e₁ ^ (c 0).val * e₂ = 1 := by
            simpa [f, hc2, h1, hval0, hval1] using hc
          have heq : e₂ = e₁ ^ (c 0).val := by
            calc e₂ = e₁ ^ (c 0).val * (e₁ ^ (c 0).val * e₂) := by
                  rw [← mul_assoc, hsq, one_mul]
              _ = e₁ ^ (c 0).val := by rw [h2, mul_one]
          apply he₂
          rw [heq]
          rcases hz2 (c 0) with h0 | h0 <;> simp [S₁, h0, hval0, hval1]
      have hc0 : c 0 = 0 := by
        rcases hz2 (c 0) with h0 | h1
        · exact h0
        · exact absurd (by simpa [f, hc2, hc1, h1, hval0, hval1] using hc) he₁
      ext i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    have hab0 : a + b = 0 := hzero (a + b) hdiff
    ext i
    have hi : a i + b i = 0 := congrFun hab0 i
    rcases hz2 (a i) with ha | ha <;> rcases hz2 (b i) with hb | hb <;>
      simp [ha, hb, h11] at hi ⊢
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [hV]; decide⟩
  let e := Equiv.ofBijective f hf_bij
  refine ⟨e.symm, fun u v ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  change u * v = f (e.symm u + e.symm v)
  rw [hf_add]
  exact (congrArg₂ (· * ·) (e.apply_symm_apply u) (e.apply_symm_apply v)).symm

/-- Any subgroup `K ≤ Perm (Fin 8)` of order `1344` containing a regular normal elementary abelian
subgroup `V` of order `8` is isomorphic to `AGL(3, 2)`. -/
theorem mulEquiv_agl32_of_regular_elemAbelian_eight {K : Subgroup (Perm (Fin 8))}
    (hKcard : Nat.card K = 1344) {V : Subgroup K} (hV_norm : V.Normal)
    (hV_reg : MulAction.IsRegular V (Fin 8)) (hV_card : Nat.card V = 8)
    (hV_sq : ∀ v : V, v * v = 1) :
    Nonempty (K ≃* ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))) := by
  classical
  obtain ⟨φV, hφV_mul⟩ := exists_addEquiv_fin_three_zmod_two_of_card_eight_sq_eq_one
    (by rw [← Nat.card_eq_fintype_card, hV_card]) hV_sq
  have hφV_one : φV 1 = 0 := by
    have h := hφV_mul 1 1; rw [mul_one] at h
    simpa using h.symm
  have hOrb_bij : Function.Bijective (fun v : V ↦ v.1.1 0) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro u v huv
      dsimp only at huv
      have hfix : (v⁻¹ * u) • (0 : Fin 8) = 0 := by
        change v.1.1⁻¹ (u.1.1 0) = 0
        rw [huv, Perm.inv_def, Equiv.symm_apply_apply]
      have h1 : v⁻¹ * u = 1 :=
        Subgroup.mem_bot.mp
          ((hV_reg.2.2 (0 : Fin 8)) ▸ (hfix : v⁻¹ * u ∈ MulAction.stabilizer V (0 : Fin 8)))
      exact (inv_mul_eq_one.mp h1).symm
    · rw [← Nat.card_eq_fintype_card, hV_card, Fintype.card_fin]
  let eV : V ≃ Fin 8 := Equiv.ofBijective (fun v : V ↦ v.1.1 0) hOrb_bij
  let e : Fin 8 ≃ (Fin 3 → ZMod 2) := eV.symm.trans φV
  have he_smul : ∀ (v : V), e (v.1.1 0) = φV v := fun v ↦ by
    simp only [e, Equiv.trans_apply]
    have : eV.symm (v.1.1 0) = v := eV.symm_apply_apply v
    rw [this]
  have he_symm : ∀ w : Fin 3 → ZMod 2, e.symm w = (φV.symm w).1.1 0 := fun _ ↦ rfl
  let conjV : K → (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun g w ↦
    φV ⟨g * (φV.symm w).1 * g⁻¹, hV_norm.conj_mem _ (φV.symm w).2 g⟩
  have hconjV_add : ∀ g w₁ w₂, conjV g (w₁ + w₂) = conjV g w₁ + conjV g w₂ := fun g w₁ w₂ ↦ by
    have hmul : φV.symm (w₁ + w₂) = φV.symm w₁ * φV.symm w₂ := by
      apply φV.injective
      rw [hφV_mul, φV.apply_symm_apply, φV.apply_symm_apply, φV.apply_symm_apply]
    have h1 : (⟨g * (φV.symm (w₁ + w₂)).1 * g⁻¹,
          hV_norm.conj_mem _ (φV.symm (w₁ + w₂)).2 g⟩ : V) =
        ⟨g * (φV.symm w₁).1 * g⁻¹, hV_norm.conj_mem _ (φV.symm w₁).2 g⟩ *
        ⟨g * (φV.symm w₂).1 * g⁻¹, hV_norm.conj_mem _ (φV.symm w₂).2 g⟩ := by
      apply Subtype.ext
      change g * (φV.symm (w₁ + w₂)).1 * g⁻¹ =
        (g * (φV.symm w₁).1 * g⁻¹) * (g * (φV.symm w₂).1 * g⁻¹)
      rw [hmul, Subgroup.coe_mul]
      group
    change φV _ = _
    rw [h1, hφV_mul]
  have hconjV_zero : ∀ g, conjV g 0 = 0 := fun g ↦ by
    have h0 : φV.symm 0 = 1 := by apply φV.injective; rw [φV.apply_symm_apply, hφV_one]
    have h1 : (⟨g * (φV.symm 0).1 * g⁻¹, hV_norm.conj_mem _ (φV.symm 0).2 g⟩ : V) = 1 := by
      apply Subtype.ext; rw [h0]; change g * 1 * g⁻¹ = 1; group
    change φV _ = 0
    rw [h1, hφV_one]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
  let linOf : K → ((Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2)) := fun g ↦
    { toFun := conjV g
      invFun := conjV g⁻¹
      left_inv := fun w ↦ by
        simp only [conjV, Equiv.symm_apply_apply]
        have : (⟨g⁻¹ * (g * (φV.symm w).1 * g⁻¹) * (g⁻¹)⁻¹,
            hV_norm.conj_mem _ (hV_norm.conj_mem _ (φV.symm w).2 g) g⁻¹⟩ : V) = φV.symm w :=
          Subtype.ext (by group)
        rw [this, φV.apply_symm_apply]
      right_inv := fun w ↦ by
        simp only [conjV, Equiv.symm_apply_apply]
        have : (⟨g * (g⁻¹ * (φV.symm w).1 * (g⁻¹)⁻¹) * g⁻¹,
            hV_norm.conj_mem _ (hV_norm.conj_mem _ (φV.symm w).2 g⁻¹) g⟩ : V) = φV.symm w :=
          Subtype.ext (by group)
        rw [this, φV.apply_symm_apply]
      map_add' := hconjV_add g
      map_smul' := fun c w ↦ by
        rcases hz2 c with rfl | rfl
        · simp [zero_smul, hconjV_zero g]
        · simp [one_smul] }
  let toAGL : K →* ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)) :=
    { toFun := fun g ↦
        { toEquiv := Equiv.permCongr e g.1
          linear := linOf g
          map_vadd' := fun p v ↦ by
            change e (g.1 (e.symm (v + p))) = conjV g v + e (g.1 (e.symm p))
            let u : V := eV.symm (g.1 (e.symm p))
            have hu : u.1.1 0 = g.1 (e.symm p) := eV.apply_symm_apply _
            have hv : (φV.symm (v + p)) = φV.symm v * φV.symm p := by
              apply φV.injective
              rw [hφV_mul, φV.apply_symm_apply, φV.apply_symm_apply, φV.apply_symm_apply]
            let v' : V := ⟨g * (φV.symm v).1 * g⁻¹, hV_norm.conj_mem _ (φV.symm v).2 g⟩
            have hstep : g.1 (e.symm (v + p)) = (v' * u).1.1 0 := by
              rw [he_symm, hv]
              change g.1 ((φV.symm v).1.1 ((φV.symm p).1.1 0)) = v'.1.1 (u.1.1 0)
              rw [hu, he_symm]
              change g.1 ((φV.symm v).1.1 ((φV.symm p).1.1 0)) =
                (g.1 * (φV.symm v).1.1 * g.1⁻¹) (g.1 ((φV.symm p).1.1 0))
              simp [Perm.mul_apply]
            rw [hstep, he_smul (v' * u), hφV_mul]
            have heu : e (g.1 (e.symm p)) = φV u := by rw [← hu, he_smul u]
            rw [heu] }
      map_one' := AffineEquiv.ext fun x ↦ by simp [Equiv.permCongr_apply]
      map_mul' := fun g₁ g₂ ↦ AffineEquiv.ext fun x ↦ by simp [Equiv.permCongr_apply] }
  have htoAGL_inj : Function.Injective toAGL := fun g₁ g₂ hEq ↦ by
    apply Subtype.ext; apply Equiv.ext; intro a
    have h1 := congrArg (fun f : (Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2) ↦ f (e a)) hEq
    change e (g₁.1 (e.symm (e a))) = e (g₂.1 (e.symm (e a))) at h1
    rw [e.symm_apply_apply] at h1
    exact e.injective h1
  have hAGL_fin : Finite ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)) :=
    Nat.finite_of_card_ne_zero (by rw [card_affineEquiv_fin_three_zmod_two]; decide)
  cases nonempty_fintype ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))
  have htoAGL_bij : Function.Bijective toAGL := by
    have hcard_eq : Fintype.card K =
        Fintype.card ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hKcard,
        card_affineEquiv_fin_three_zmod_two]
    exact (Fintype.bijective_iff_injective_and_card toAGL).mpr ⟨htoAGL_inj, hcard_eq⟩
  exact ⟨MulEquiv.ofBijective toAGL htoAGL_bij⟩

end AffineEightRecognition

end Equiv.Perm
