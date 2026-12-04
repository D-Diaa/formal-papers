module

public import PaperLib.GroupTheory.FiniteSimpleGroup.AffineEightIso
public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeSevenCase
public import PaperLib.GroupTheory.FiniteSimpleGroup.WreathBound

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Degree-8 Case of the Liebeck–Praeger–Saxl Alternating Factorization Theorem

Proves the `n = 8` case of `Equiv.Perm.lps_alternating_factorization` along with reusable degree-5
and degree-8 subgroup bounds.

## Main declarations

- `Equiv.Perm.card_inf_alt_dvd_ten_of_not_three_dvd_five`: on a 5-element set, if `5 ∣ |M|` and
  `3 ∤ |M|`, then `|M ⊓ A_5| ∣ 10` and `|M| ∣ 20`.
- `Equiv.Perm.not_five_dvd_of_isPretransitive_eight`: no transitive proper subgroup of `S_8` not
  containing `A_8` has order divisible by `5`.
- `Equiv.Perm.card_dvd_168_and_le_alt_of_primitive_solvable_eight_seven`: any primitive solvable
  degree-8 group with `7 ∣ |H|` satisfies `|H| ∣ 168` and `H ≤ A_8`.
- `Equiv.Perm.lps_alternating_deg_eight`: every factorization `G = H K` with `A_8 ≤ G ≤ S_8`,
  neither factor containing `A_8`, and `H` solvable satisfies either
  `HasHomogeneousSubfactorPair 8 H K` or `15 ∣ |H| ∧ Nonempty (K ≃* AGL(3, 2))`.
-/

@[expose] public section

open scoped Pointwise

namespace Equiv.Perm

section DegreeEight

private def permCongrMulEquiv8 {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := Equiv.permCongr_mul e σ τ

/-- On a 5-element set `α`, if `M ≤ Perm α` has `5 ∣ |M|` and `¬ 3 ∣ |M|`, then
`|M ⊓ A_α| ∣ 10` and `|M| ∣ 20`. -/
theorem card_inf_alt_dvd_ten_of_not_three_dvd_five {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 5) {M : Subgroup (Perm α)}
    (h5 : 5 ∣ Nat.card M) (h3 : ¬ 3 ∣ Nat.card M) :
    Nat.card ↥(M ⊓ alternatingGroup α) ∣ 10 ∧ Nat.card M ∣ 20 := by
  classical
  let e : α ≃ Fin 5 := Fintype.equivFinOfCardEq hcard
  let φ : Perm α ≃* Perm (Fin 5) := permCongrMulEquiv8 e
  let M' : Subgroup (Perm (Fin 5)) := M.map φ.toMonoidHom
  have hM'_card : Nat.card M' = Nat.card M := by
    let eqv : M ≃ M' := Equiv.ofBijective
      (fun g ↦ ⟨φ g.1, ⟨g.1, g.2, rfl⟩⟩)
      ⟨fun a b h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)),
       fun ⟨y, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    exact (Nat.card_congr eqv).symm
  have hMA'_card : Nat.card ↥(M' ⊓ alternatingGroup (Fin 5)) =
      Nat.card ↥(M ⊓ alternatingGroup α) := by
    let eqv : ↥(M ⊓ alternatingGroup α) ≃ ↥(M' ⊓ alternatingGroup (Fin 5)) :=
      Equiv.ofBijective
        (fun g ↦ ⟨φ g.1, ⟨⟨g.1, g.2.1, rfl⟩, by
          have hsign := mem_alternatingGroup.mp g.2.2
          change φ g.1 ∈ alternatingGroup (Fin 5)
          rw [mem_alternatingGroup]
          change Perm.sign (Equiv.permCongr e g.1) = 1
          rw [Perm.sign_permCongr, hsign]⟩⟩)
        ⟨fun a b h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)),
         fun ⟨y, ⟨x, hxM, hxy⟩, hyA⟩ ↦ by
           have hxA : x ∈ alternatingGroup α := by
             have hsign := mem_alternatingGroup.mp (hxy ▸ hyA)
             rw [mem_alternatingGroup]
             change Perm.sign (Equiv.permCongr e x) = 1 at hsign
             rwa [Perm.sign_permCongr] at hsign
           exact ⟨⟨x, hxM, hxA⟩, Subtype.ext hxy⟩⟩
    exact (Nat.card_congr eqv).symm
  let MA' := M' ⊓ alternatingGroup (Fin 5)
  have hA5_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [card_alternatingGroup_fin (by decide)]; decide
  have hMA'_dvd60 : Nat.card MA' ∣ 60 := by
    rw [← hA5_card]; exact Subgroup.card_dvd_of_le inf_le_right
  have h5_MA' : 5 ∣ Nat.card MA' := by
    rcases card_inf_alternating_eq_or_two_mul M' with ⟨_, h⟩ | ⟨_, h⟩
    · exact h ▸ hM'_card ▸ h5
    · exact (show Nat.Coprime 5 2 by decide).dvd_of_dvd_mul_left (h ▸ hM'_card ▸ h5)
  have h3_nMA' : ¬ 3 ∣ Nat.card MA' := fun h ↦
    h3 (hM'_card ▸ h.trans (Subgroup.card_dvd_of_le inf_le_left))
  have hMA'_dvd20 : Nat.card MA' ∣ 20 := by
    obtain ⟨c, hc⟩ := hMA'_dvd60
    have h3c : 3 ∣ c :=
      (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp ⟨20, by omega⟩ |>.resolve_left h3_nMA'
    obtain ⟨d, hd⟩ := h3c
    exact ⟨d, by nlinarith⟩
  have hMA'_ne20 : Nat.card MA' ≠ 20 := by
    intro h20
    let N : Subgroup (alternatingGroup (Fin 5)) := MA'.subgroupOf (alternatingGroup (Fin 5))
    have hN_card : Nat.card N = 20 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv).trans h20
    have hN_idx : N.index = 3 := by
      have hmul := Subgroup.card_mul_index N
      rw [hN_card, hA5_card] at hmul; omega
    let ψ := MulAction.toPermHom (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5) ⧸ N)
    have hker_ne : ψ.ker ≠ ⊤ := by
      intro htop
      have hN_top : N = ⊤ := by
        rw [eq_top_iff]; intro g _
        have hgker : g ∈ ψ.ker := htop ▸ Subgroup.mem_top g
        let q1 : alternatingGroup (Fin 5) ⧸ N := QuotientGroup.mk 1
        have hact : g • q1 = q1 := Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hgker) q1
        have hq : (QuotientGroup.mk g : alternatingGroup (Fin 5) ⧸ N) = QuotientGroup.mk 1 := by
          simpa [q1] using hact
        rw [QuotientGroup.eq, mul_one] at hq
        exact N.inv_mem_iff.mp hq
      have h1 : N.index = 1 := by rw [hN_top, Subgroup.index_top]
      omega
    have hker_bot : ψ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker).resolve_right hker_ne
    have hd60 : 60 ∣ 6 := by
      have hd := Subgroup.card_dvd_of_injective ψ ((MonoidHom.ker_eq_bot_iff ψ).mp hker_bot)
      rw [hA5_card, Nat.card_perm, ← Subgroup.index_eq_card, hN_idx] at hd
      exact hd
    exact absurd hd60 (by decide)
  have hMA'_dvd10 : Nat.card MA' ∣ 10 := by
    obtain ⟨a, ha⟩ := h5_MA'
    have ha_dvd4 : a ∣ 4 := by
      obtain ⟨b, hb⟩ := hMA'_dvd20
      exact ⟨b, by nlinarith⟩
    have ha_ne4 : a ≠ 4 := fun h ↦ hMA'_ne20 (by omega)
    have ha_cases : a = 1 ∨ a = 2 := by
      have hle4 : a ≤ 4 := Nat.le_of_dvd (by decide) ha_dvd4
      have hpos : 0 < a := by
        have : 0 < Nat.card MA' := Nat.card_pos; omega
      rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd ha_dvd4 (by decide)
      · exact absurd rfl ha_ne4
    rcases ha_cases with rfl | rfl
    · rw [ha]; decide
    · rw [ha]
  refine ⟨hMA'_card ▸ hMA'_dvd10, ?_⟩
  rw [← hM'_card]
  rcases card_inf_alternating_eq_or_two_mul M' with ⟨_, h⟩ | ⟨_, h⟩
  · rw [← h]; exact hMA'_dvd10.trans (by decide)
  · rw [← h]; exact Nat.mul_dvd_mul_left 2 hMA'_dvd10

/-- No transitive subgroup `K ≤ Perm α` (`|α| = 8`) with `¬ alternatingGroup α ≤ K`
has order divisible by `5`. -/
theorem not_five_dvd_of_isPretransitive_eight {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 8) {K : Subgroup (Perm α)}
    (hKtr : MulAction.IsPretransitive K α) (hnoK : ¬ alternatingGroup α ≤ K) :
    ¬ 5 ∣ Nat.card K := by
  classical
  intro h5K
  have : MulAction.IsPretransitive K α := hKtr
  by_cases hprim : MulAction.IsPreprimitive K α
  · exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hprim
      Nat.prime_five (by omega) (by omega) h5K)
  · obtain ⟨B, hB, hnt⟩ :
        ∃ B : Set α, MulAction.IsBlock K B ∧ ¬ MulAction.IsTrivialBlock B := by
      by_contra hall; push Not at hall
      exact hprim ⟨fun hB ↦ hall _ hB⟩
    have hBne : B.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hnt (Or.inl (hempty ▸ Set.subsingleton_empty))
    have hmul8 : B.ncard * (MulAction.orbit K B).ncard = 8 := by
      have h := hB.ncard_block_mul_ncard_orbit_eq hBne
      rwa [Nat.card_eq_fintype_card, hcard] at h
    have hgt1 : 1 < B.ncard := by
      by_contra hle
      have h1 : B.ncard = 1 := by have := (Set.ncard_pos (s := B)).mpr hBne; omega
      obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
      exact hnt (Or.inl Set.subsingleton_singleton)
    have hlt8 : B.ncard < 8 := by
      by_contra hge
      have h8 : B.ncard = 8 := by
        have hle := Set.ncard_le_ncard (Set.subset_univ B)
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard] at hle; omega
      have huniv : B = _root_.Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard]; omega)
      exact hnt (Or.inr huniv)
    have hd := card_dvd_wreath_of_nonempty (H := K) hBne
    have hB_cases : B.ncard = 2 ∨ B.ncard = 4 := by
      rcases (show B.ncard = 2 ∨ B.ncard = 3 ∨ B.ncard = 4 ∨ B.ncard = 5 ∨
          B.ncard = 6 ∨ B.ncard = 7 by omega) with h | h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hmul8; omega
      · exact Or.inr h
      · rw [h] at hmul8; omega
      · rw [h] at hmul8; omega
      · rw [h] at hmul8; omega
    rcases hB_cases with hB2 | hB4
    · have hOrb4 : (MulAction.orbit K B).ncard = 4 := by rw [hB2] at hmul8; omega
      rw [hB2, hOrb4] at hd
      exact absurd (h5K.trans hd) (by decide)
    · have hOrb2 : (MulAction.orbit K B).ncard = 2 := by rw [hB4] at hmul8; omega
      rw [hB4, hOrb2] at hd
      exact absurd (h5K.trans hd) (by decide)

private lemma card_agl_fin_three_zmod_two :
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
  have hV : Nat.card V = 8 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hLin, hV]

/-- Every primitive solvable subgroup `H ≤ Perm α` (`|α| = 8`) with `7 ∣ |H|` satisfies
`Nat.card H ∣ 168` and `H ≤ alternatingGroup α`. -/
theorem card_dvd_168_and_le_alt_of_primitive_solvable_eight_seven
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 8)
    {H : Subgroup (Perm α)} (hprim : MulAction.IsPreprimitive H α)
    (hSolv : Group.IsSolvable H) (h7 : 7 ∣ Nat.card H) :
    Nat.card H ∣ 168 ∧ H ≤ alternatingGroup α := by
  classical
  have : MulAction.IsPreprimitive H α := hprim
  obtain ⟨q, m, hq, hm1, ω, e, h8eq, hH_eq, _, haff⟩ :=
    exists_affine_action_of_isPreprimitive_of_isSolvable (H := H) (by omega) hSolv
  have hqm8 : q ^ m = 8 := h8eq.symm.trans hcard
  have hq2 : q = 2 := by
    have hqdvd : q ∣ 8 := hqm8 ▸ dvd_pow_self q (by omega)
    have hqle8 : q ≤ 8 := Nat.le_of_dvd (by decide) hqdvd
    have hq2le := hq.two_le
    rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hqdvd (by decide)
    · exact absurd hq (by decide)
    · exact absurd hqdvd (by decide)
    · exact absurd hqdvd (by decide)
    · exact absurd hqdvd (by decide)
    · exact absurd hq (by decide)
  subst hq2
  have hm3 : m = 3 := by
    by_cases hge4 : 4 ≤ m
    · have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hge4; omega
    · rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl <;> omega
  subst hm3
  let V := Fin 3 → ZMod 2
  let AGL : Subgroup (Perm α) :=
    { carrier := {g | ∃ A : V ≃ᵃ[ZMod 2] V, ∀ v, e (g (e.symm v)) = A v}
      one_mem' := ⟨AffineEquiv.refl (ZMod 2) V, fun v ↦ by simp⟩
      mul_mem' := fun {g1 g2} ⟨A1, h1⟩ ⟨A2, h2⟩ ↦ ⟨A2.trans A1, fun v ↦ by
        change e (g1 (g2 (e.symm v))) = A1 (A2 v)
        rw [← h2 v, ← h1, e.symm_apply_apply]⟩
      inv_mem' := fun {g} ⟨A, hA⟩ ↦ ⟨A.symm, fun v ↦ by
        have h := hA (A.symm v)
        rw [A.apply_symm_apply] at h
        have h1 : g (e.symm (A.symm v)) = e.symm v := by
          apply e.injective
          rw [e.apply_symm_apply]
          exact h
        have h2 : e.symm (A.symm v) = g⁻¹ (e.symm v) := by
          rw [← h1]
          exact (g.symm_apply_apply _).symm
        rw [← h2, e.apply_symm_apply]⟩ }
  have hH_le_AGL : H ≤ AGL := by
    intro h hh
    obtain ⟨L, b, hLb⟩ := haff h hh
    refine ⟨{ toEquiv := L.toEquiv.trans (Equiv.addRight b)
              linear := L
              map_vadd' := fun q v ↦ by
                change L (v + q) + b = L v + (L q + b)
                rw [L.map_add, add_assoc] }, hLb⟩
  have hAGL_card : Nat.card AGL = 1344 := by
    let eqv : (V ≃ᵃ[ZMod 2] V) ≃ AGL := Equiv.ofBijective
      (fun A ↦ ⟨e.trans (A.toEquiv.trans e.symm), ⟨A, fun v ↦ by simp⟩⟩)
      ⟨fun A1 A2 h ↦ AffineEquiv.ext fun v ↦ by
         have h1 := congrArg (fun g : Perm α ↦ e (g (e.symm v))) (congrArg Subtype.val h)
         simpa using h1,
       fun ⟨g, A, hA⟩ ↦ ⟨A, Subtype.ext (Equiv.ext fun x ↦ by
         have h := hA (e x)
         rw [e.symm_apply_apply] at h
         exact e.injective (by simpa using h.symm))⟩⟩
    rw [← Nat.card_congr eqv]
    exact card_agl_fin_three_zmod_two
  have hAGL_tr : MulAction.IsPretransitive AGL α := by
    constructor; intro x y
    let b : V := e y - e x
    let A : V ≃ᵃ[ZMod 2] V :=
      { toEquiv := Equiv.addRight b
        linear := LinearEquiv.refl (ZMod 2) V
        map_vadd' := fun q v ↦ by change (v + q) + b = v + (q + b); abel }
    let g : Perm α := e.trans (A.toEquiv.trans e.symm)
    have hg : g ∈ AGL := ⟨A, fun v ↦ by simp [g]⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    change e.symm (e x + (e y - e x)) = y
    rw [add_sub_cancel, e.symm_apply_apply]
  have h7_AGL : 7 ∣ Nat.card AGL := by rw [hAGL_card]; decide
  have hnoA_AGL : ¬ alternatingGroup α ≤ AGL := by
    intro hle
    have hA8 : Nat.card (alternatingGroup α) = 20160 := by
      have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hmul := Subgroup.card_mul_index (alternatingGroup α)
      rw [alternatingGroup.index_eq_two, Nat.card_perm,
        Nat.card_eq_fintype_card (α := α), hcard] at hmul
      have h8f : (8 : ℕ).factorial = 40320 := by decide
      rw [h8f] at hmul; omega
    have hle_card : 20160 ≤ 1344 := by
      rw [← hA8, ← hAGL_card]; exact Subgroup.card_le_of_le hle
    omega
  have hAGL_le_A : AGL ≤ alternatingGroup α := by
    rcases card_dvd_336_or_eq_1344_of_transitive_eight hcard hAGL_tr h7_AGL hnoA_AGL with
      ⟨h336, _⟩ | ⟨_, hleA⟩
    · rw [hAGL_card] at h336; exact absurd h336 (by decide)
    · exact hleA
  have hH_le_A : H ≤ alternatingGroup α := hH_le_AGL.trans hAGL_le_A
  refine ⟨?_, hH_le_A⟩
  -- Bound `|H_ω| ∣ 21` via `card_dvd_42_or_eq_168_of_transitive_seven` on `{ω}ᶜ`
  let Hω : Subgroup (Perm α) := (MulAction.stabilizer H ω).map H.subtype
  have hHω_card : Nat.card Hω = Nat.card (MulAction.stabilizer H ω) :=
    (Nat.card_congr (Equiv.ofBijective (fun g : MulAction.stabilizer H ω ↦
      (⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩ : Hω))
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Hω ↦ z.1) h)),
       fun ⟨y, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)).symm
  have hHω_le_H : Hω ≤ H := by rintro _ ⟨g, _, rfl⟩; exact g.2
  have h7_Hω : 7 ∣ Nat.card Hω := by
    rw [hHω_card]
    have hcop : Nat.Coprime 7 8 := by decide
    have h8eq' : Nat.card H = 8 * Nat.card (MulAction.stabilizer H ω) := by
      simpa using hH_eq
    exact hcop.dvd_of_dvd_mul_left (h8eq' ▸ h7)
  let S : Finset α := ({ω} : Finset α)ᶜ
  have hS7 : S.card = 7 := by rw [Finset.card_compl, Finset.card_singleton, hcard]
  have hHω_fix : ∀ g ∈ Hω, g ω = ω := by
    rintro _ ⟨g, hg, rfl⟩; exact hg
  have hHω_stab : ∀ g ∈ Hω, ∀ x : α, x ∈ S ↔ g x ∈ S := fun g hg x ↦ by
    simp only [S, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨fun hne hgx ↦ hne (g.injective (hgx.trans (hHω_fix g hg).symm)),
           fun hne hx ↦ hne (hx ▸ hHω_fix g hg)⟩
  let φ := restrictStabHom S Hω hHω_stab
  have hof : ∀ g : Hω, Perm.ofSubtype (φ g) = g.1 := fun g ↦ by
    ext x
    by_cases hx : x ∈ S
    · rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl
    · have hxω : x = ω := by
        simpa [S] using hx
      subst hxω
      rw [Perm.ofSubtype_apply_of_not_mem _ hx, hHω_fix g.1 g.2]
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (by rw [← hof a, ← hof b, hab])
  have hφ_card : Nat.card φ.range = Nat.card Hω :=
    (Nat.card_congr (Equiv.ofBijective (fun g : Hω ↦ (⟨φ g, ⟨g, rfl⟩⟩ : φ.range))
      ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h),
       fun ⟨y, g, hgy⟩ ↦ ⟨g, Subtype.ext hgy⟩⟩)).symm
  have h7_ran : 7 ∣ Nat.card φ.range := hφ_card ▸ h7_Hω
  obtain ⟨σ7, hσ7, hσ7cyc, hσ7supp⟩ :=
    exists_isCycle_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7)
      (by rw [Fintype.card_coe, hS7]; decide) h7_ran
  have hφ_tr : MulAction.IsPretransitive φ.range S :=
    isPretransitive_of_isCycle_support_card_eq hσ7 hσ7cyc
      (by rw [Fintype.card_coe, hS7]; exact hσ7supp)
  have hHω_solv : Group.IsSolvable Hω := by
    have : Group.IsSolvable H := hSolv
    exact Group.isSolvable_of_surjective
      (f := (Subgroup.subgroupOfEquivOfLe hHω_le_H).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hHω_le_H).surjective
  have hφ_solv : Group.IsSolvable φ.range :=
    Group.isSolvable_of_surjective φ.rangeRestrict_surjective
  have hφ_dvd42 : Nat.card φ.range ∣ 42 := by
    have h := card_dvd_prime_mul_pred_of_isPretransitive_of_isSolvable hφ_tr hφ_solv
      (by decide : Nat.Prime 7) (by rw [Fintype.card_coe, hS7])
    simpa using h
  have hφ_noA7 : ¬ alternatingGroup S ≤ φ.range := by
    intro hle
    have hA7 : Nat.card (alternatingGroup S) = 2520 := by
      have : Nontrivial S :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, hS7]; decide)
      have hmul := Subgroup.card_mul_index (alternatingGroup S)
      rw [alternatingGroup.index_eq_two, Nat.card_perm,
        Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hS7] at hmul
      have h7f : (7 : ℕ).factorial = 5040 := by decide
      rw [h7f] at hmul; omega
    have hle1 : 2520 ≤ Nat.card φ.range := hA7 ▸ Subgroup.card_le_of_le hle
    have hle2 : Nat.card φ.range ≤ 42 := Nat.le_of_dvd (by decide) hφ_dvd42
    omega
  have hφ_le_A : φ.range ≤ alternatingGroup S := by
    rintro _ ⟨g, rfl⟩
    rw [mem_alternatingGroup, ← Perm.sign_ofSubtype, hof g]
    exact mem_alternatingGroup.mp (hH_le_A (hHω_le_H g.2))
  have hφ_dvd21 : Nat.card φ.range ∣ 21 := by
    rcases card_dvd_42_or_eq_168_of_transitive_seven (by rw [Fintype.card_coe, hS7]) hφ_tr
        hφ_noA7 with ⟨_, h21⟩ | ⟨h168, _⟩
    · rwa [inf_eq_left.mpr hφ_le_A] at h21
    · exfalso
      have hle : Nat.card φ.range ≤ 42 := Nat.le_of_dvd (by decide) hφ_dvd42
      omega
  rw [hH_eq, ← hHω_card, ← hφ_card]
  exact Nat.mul_dvd_mul_left 8 hφ_dvd21

private lemma deg_eight_seven_dvd_H_primitive
    {G H K : Subgroup (Perm (Fin 8))} (hAG : alternatingGroup (Fin 8) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoH : ¬ alternatingGroup (Fin 8) ≤ H) (hnoK : ¬ alternatingGroup (Fin 8) ≤ K)
    (hHprim : MulAction.IsPreprimitive H (Fin 8)) (hSolv : Group.IsSolvable H)
    (h7H : 7 ∣ Nat.card H) :
    HasHomogeneousSubfactorPair 8 H K := by
  classical
  obtain ⟨hH_dvd168, hH_le_A⟩ :=
    card_dvd_168_and_le_alt_of_primitive_solvable_eight_seven (by simp) hHprim hSolv h7H
  let KA : Subgroup (Perm (Fin 8)) := K ⊓ alternatingGroup (Fin 8)
  have hFactA : (H.subgroupOf (alternatingGroup (Fin 8))).IsFactorization
      (KA.subgroupOf (alternatingGroup (Fin 8))) := by
    rw [Subgroup.isFactorization_iff_exists_mul_eq]
    intro a
    obtain ⟨h, hh, k, hk, hhk⟩ := hFact.exists_mul_eq ⟨a.1, hAG a.2⟩
    have ha_eq : h.1 * k.1 = a.1 := congrArg Subtype.val hhk
    have hkA : k.1 ∈ alternatingGroup (Fin 8) := by
      have h1 : k.1 = h.1⁻¹ * a.1 := eq_inv_mul_of_mul_eq ha_eq
      rw [h1]
      exact (alternatingGroup (Fin 8)).mul_mem
        ((alternatingGroup (Fin 8)).inv_mem (hH_le_A hh)) a.2
    exact ⟨⟨h.1, hH_le_A hh⟩, hh, ⟨k.1, hkA⟩, ⟨hk, hkA⟩, Subtype.ext ha_eq⟩
  have hA8_card : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
    rw [card_alternatingGroup_fin (by decide)]; decide
  have hmulA : Nat.card H * Nat.card KA = 20160 * Nat.card ↥(H ⊓ KA) := by
    have h := card_mul_card_inf_of_factorization hH_le_A inf_le_right hFactA
    rwa [hA8_card] at h
  have h120_KA : 120 ∣ Nat.card KA := by
    have h20160 : 20160 ∣ Nat.card H * Nat.card KA := ⟨Nat.card ↥(H ⊓ KA), hmulA⟩
    obtain ⟨c, hc⟩ := h20160
    obtain ⟨d, hd⟩ := hH_dvd168
    refine ⟨c * d, ?_⟩
    have h1 : 168 * Nat.card KA = 168 * (120 * (c * d)) := by
      calc 168 * Nat.card KA = Nat.card H * d * Nat.card KA := by rw [← hd]
        _ = Nat.card H * Nat.card KA * d := by ring
        _ = 20160 * c * d := by rw [hc]
        _ = 168 * (120 * (c * d)) := by ring
    omega
  have h5KA : 5 ∣ Nat.card KA := dvd_trans (by decide : 5 ∣ 120) h120_KA
  have h5K : 5 ∣ Nat.card K := h5KA.trans (Subgroup.card_dvd_of_le inf_le_left)
  have hK_ntr : ¬ MulAction.IsPretransitive K (Fin 8) := fun hKtr ↦
    not_five_dvd_of_isPretransitive_eight (by simp) hKtr hnoK h5K
  obtain ⟨Δ, hΔstab, h5le, hΔprim, h5ran⟩ :=
    exists_orbit_primitive_of_prime_dvd_card_gt_half Nat.prime_five (by decide) h5K
  have hΔ_lt8 : Δ.card < 8 := by
    by_contra hge
    have h8 : Δ.card = 8 := by
      have := Finset.card_le_univ Δ; rw [Fintype.card_fin] at this; omega
    have huniv : Δ = Finset.univ := Finset.eq_univ_of_card Δ (by simpa using h8)
    apply hK_ntr; constructor; intro x y
    have : MulAction.IsPretransitive (restrictStabHom Δ K hΔstab).range Δ :=
      hΔprim.toIsPretransitive
    obtain ⟨⟨_, ⟨g, rfl⟩⟩, hgx⟩ :=
      MulAction.exists_smul_eq (restrictStabHom Δ K hΔstab).range
        (⟨x, huniv ▸ Finset.mem_univ x⟩ : Δ) (⟨y, huniv ▸ Finset.mem_univ y⟩ : Δ)
    exact ⟨g, congrArg Subtype.val hgx⟩
  have hΔ_cases : Δ.card = 5 ∨ Δ.card = 6 ∨ Δ.card = 7 := by omega
  rcases hΔ_cases with hΔ5 | hΔ6 | hΔ7
  · -- Subcase `Δ.card = 5`, `Δᶜ.card = 3`
    have hSc3 : Δᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hΔ5]
    let M := (restrictStabHom Δ K hΔstab).range
    have h3M : 3 ∣ Nat.card M := by
      by_contra h3nM
      obtain ⟨hMA10, _⟩ := card_inf_alt_dvd_ten_of_not_three_dvd_five
        (by rw [Fintype.card_coe, hΔ5]) h5ran h3nM
      have hKA_stabC : ∀ g ∈ KA, ∀ x : Fin 8, x ∈ Δᶜ ↔ g x ∈ Δᶜ :=
        fun g hg x ↦ by simp [hΔstab g hg.1 x]
      let φC := restrictStabHom Δᶜ KA hKA_stabC
      have hker_dvd10 : Nat.card φC.ker ∣ 10 := by
        let ψ : φC.ker →* ↥(M ⊓ alternatingGroup Δ) :=
          { toFun := fun g ↦
              ⟨restrictStabHom Δ K hΔstab ⟨g.1.1, g.1.2.1⟩,
                ⟨⟨⟨g.1.1, g.1.2.1⟩, rfl⟩, by
                  have hfixC : ∀ x ∈ Δᶜ, g.1.1 x = x := fun x hx ↦
                    congrArg Subtype.val
                      (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp g.2) ⟨x, hx⟩)
                  have hof : Perm.ofSubtype (restrictStabHom Δ K hΔstab ⟨g.1.1, g.1.2.1⟩) =
                      g.1.1 := by
                    ext x
                    by_cases hx : x ∈ Δ
                    · rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl
                    · rw [Perm.ofSubtype_apply_of_not_mem _ hx, hfixC x (Finset.mem_compl.mpr hx)]
                  change restrictStabHom Δ K hΔstab ⟨g.1.1, g.1.2.1⟩ ∈ alternatingGroup Δ
                  rw [mem_alternatingGroup, ← Perm.sign_ofSubtype, hof]
                  exact mem_alternatingGroup.mp g.1.2.2⟩⟩
            map_one' := Subtype.ext (by ext x; rfl)
            map_mul' := fun a b ↦ Subtype.ext (by ext x; rfl) }
        have hψ_inj : Function.Injective ψ := fun a b hab ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
          by_cases hx : x ∈ Δ
          · exact congrArg Subtype.val
              (Equiv.Perm.congr_fun (congrArg Subtype.val hab) ⟨x, hx⟩)
          · have ha := congrArg Subtype.val
              (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp a.2) ⟨x, Finset.mem_compl.mpr hx⟩)
            have hb := congrArg Subtype.val
              (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp b.2) ⟨x, Finset.mem_compl.mpr hx⟩)
            exact ha.trans hb.symm
        exact (Subgroup.card_dvd_of_injective ψ hψ_inj).trans hMA10
      have hran_dvd6 : Nat.card φC.range ∣ 6 := by
        have h := Subgroup.card_subgroup_dvd_card φC.range
        rw [Nat.card_perm, Nat.card_eq_fintype_card (α := ↥(Δᶜ)), Fintype.card_coe, hSc3] at h
        exact h
      have hKA_eq : Nat.card KA = Nat.card φC.ker * Nat.card φC.range := by
        have h := Subgroup.card_mul_index φC.ker
        rw [Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivRange φC).toEquiv] at h
        exact h.symm
      have hKA_dvd60 : Nat.card KA ∣ 60 := hKA_eq ▸ Nat.mul_dvd_mul hker_dvd10 hran_dvd6
      exact absurd (h120_KA.trans hKA_dvd60) (by decide)
    have hA5 : alternatingGroup Δ ≤ M :=
      alternatingGroup_le_of_fifteen_dvd_card_five (by rw [Fintype.card_coe, hΔ5]) h5ran h3M
    exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact hΔstab
      (by omega) (by omega) (by omega) (by omega) hA5
  · -- Subcase `Δ.card = 6`, `Δᶜ.card = 2`
    have hSc2 : Δᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hΔ6]
    let φ := restrictStabHom Δ K hΔstab
    by_cases hA6 : alternatingGroup Δ ≤ φ.range
    · exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact hΔstab
        (by omega) (by omega) (by omega) (by omega) hA6
    · exfalso
      rcases deg_six_five_dvd_dichotomy (by rw [Fintype.card_coe, hΔ6]) hA6 h5ran with
        ⟨x, hxfix⟩ | ⟨_, _, hM120⟩
      · have : MulAction.IsPretransitive φ.range Δ := hΔprim.toIsPretransitive
        have : Nontrivial Δ :=
          Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, hΔ6]; decide)
        obtain ⟨y, hyx⟩ := exists_ne x
        obtain ⟨⟨g, hg⟩, hgx⟩ := MulAction.exists_smul_eq φ.range x y
        exact hyx (hgx.symm.trans (hxfix g hg))
      · -- `KA → φ.range` is injective since `|Δᶜ| = 2` and `KA ≤ A_8`
        let φA : KA →* φ.range :=
          { toFun := fun g ↦ ⟨φ ⟨g.1, g.2.1⟩, ⟨⟨g.1, g.2.1⟩, rfl⟩⟩
            map_one' := Subtype.ext (map_one φ)
            map_mul' := fun a b ↦ Subtype.ext (map_mul φ ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩) }
        have hφA_inj : Function.Injective φA := by
          rw [injective_iff_map_eq_one]
          intro g hg
          apply Subtype.ext
          have hsupp : g.1.support ⊆ Δᶜ := fun x hx ↦
            Finset.mem_compl.mpr fun hxΔ ↦
              (Perm.mem_support.mp hx)
                (congrArg Subtype.val
                  (Equiv.Perm.congr_fun (congrArg Subtype.val hg) ⟨x, hxΔ⟩))
          exact eq_one_of_mem_alternatingGroup_of_card_support_le_two g.2.2
            ((Finset.card_le_card hsupp).trans (by omega))
        have hKA_dvd120 : Nat.card KA ∣ 120 :=
          (Subgroup.card_dvd_of_injective φA hφA_inj).trans hM120
        have hHle168 : Nat.card H ≤ 168 := Nat.le_of_dvd (by decide) hH_dvd168
        have hKAle120 : Nat.card KA ≤ 120 := Nat.le_of_dvd (by decide) hKA_dvd120
        have hinf_pos : 1 ≤ Nat.card ↥(H ⊓ KA) := Nat.card_pos
        have hH168 : Nat.card H = 168 := by nlinarith
        have hKA120 : Nat.card KA = 120 := by nlinarith
        have hinf1 : Nat.card ↥(H ⊓ KA) = 1 := by nlinarith
        have hinf_bot :
            H.subgroupOf (alternatingGroup (Fin 8)) ⊓ KA.subgroupOf (alternatingGroup (Fin 8)) =
              ⊥ := by
          rw [eq_bot_iff]; rintro ⟨g, hgA⟩ ⟨hgH, hgKA⟩
          have hsub : Subsingleton ↥(H ⊓ KA) := (Nat.card_eq_one_iff_unique.mp hinf1).1
          have h1 : (⟨g, ⟨hgH, hgKA⟩⟩ : ↥(H ⊓ KA)) = 1 := Subsingleton.elim _ _
          exact Subtype.ext (congrArg (fun z : ↥(H ⊓ KA) ↦ z.1) h1)
        have : Fintype H := Fintype.ofFinite H
        have : Fintype KA := Fintype.ofFinite KA
        obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card 3 (G := H)
          (by rw [← Nat.card_eq_fintype_card, hH168]; decide)
        obtain ⟨b, hb_ord⟩ := exists_prime_orderOf_dvd_card 3 (G := KA)
          (by rw [← Nat.card_eq_fintype_card, hKA120]; decide)
        have ha3 : orderOf a.1 = 3 := by rwa [Subgroup.orderOf_coe]
        have hb3 : orderOf b.1 = 3 := by rwa [Subgroup.orderOf_coe]
        have ha_ct : a.1.cycleType = Multiset.replicate 2 3 := by
          obtain ⟨m, hm1, hms, hct⟩ :=
            cycleType_eq_replicate_of_orderOf_eq_prime (by decide : Nat.Prime 3) ha3
          have hle8 : a.1.support.card ≤ 8 := by simpa using Finset.card_le_univ a.1.support
          have hm_cases : m = 1 ∨ m = 2 := by omega
          rcases hm_cases with rfl | rfl
          · exfalso
            have hcyc : a.1.IsCycle := Perm.card_cycleType_eq_one.mp (by rw [hct]; rfl)
            exact hnoH (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hHprim
              (by decide : Nat.Prime 3) (by rw [Nat.card_fin]; decide) hcyc (by omega) a.2)
          · exact hct
        have hb_ct : b.1.cycleType = Multiset.replicate 2 3 := by
          obtain ⟨m, hm1, hms, hct⟩ :=
            cycleType_eq_replicate_of_orderOf_eq_prime (by decide : Nat.Prime 3) hb3
          have hle8 : b.1.support.card ≤ 8 := by simpa using Finset.card_le_univ b.1.support
          have hm_cases : m = 1 ∨ m = 2 := by omega
          rcases hm_cases with rfl | rfl
          · exfalso
            have hfixC : ∀ x ∈ Δᶜ, b.1 x = x := by
              have hKA_stabC : ∀ g ∈ KA, ∀ x : Fin 8, x ∈ Δᶜ ↔ g x ∈ Δᶜ :=
                fun g hg x ↦ by simp [hΔstab g hg.1 x]
              let rC := restrictStabHom Δᶜ KA hKA_stabC b
              have hord_dvd3 : orderOf rC ∣ 3 := by
                have := orderOf_map_dvd (restrictStabHom Δᶜ KA hKA_stabC) b
                rwa [hb_ord] at this
              have hord_dvd2 : orderOf rC ∣ 2 := by
                have h := orderOf_dvd_card (x := rC)
                rw [Fintype.card_perm, Fintype.card_coe, hSc2] at h
                exact h
              have hord1 : orderOf rC = 1 :=
                Nat.eq_one_of_dvd_one ((show Nat.Coprime 3 2 by decide).gcd_eq_one ▸
                  Nat.dvd_gcd hord_dvd3 hord_dvd2)
              have hrC1 : rC = 1 := orderOf_eq_one_iff.mp hord1
              intro x hx
              exact congrArg Subtype.val (Equiv.Perm.congr_fun hrC1 ⟨x, hx⟩)
            have hord_φ : orderOf (φ ⟨b.1, b.2.1⟩) = 3 := by
              have hinj_ord : orderOf (φA b) = orderOf b := orderOf_injective φA hφA_inj b
              rw [hb_ord] at hinj_ord
              have hval : orderOf (φ ⟨b.1, b.2.1⟩) = orderOf (φA b) :=
                Subgroup.orderOf_coe (φA b)
              omega
            obtain ⟨m', hm'1, hm's, hct'⟩ :=
              cycleType_eq_replicate_of_orderOf_eq_prime (by decide : Nat.Prime 3) hord_φ
            have hsupp_eq : (φ ⟨b.1, b.2.1⟩).support.card = b.1.support.card := by
              refine Finset.card_bij (fun (x : Δ) _ ↦ x.1) ?_ ?_ ?_
              · intro x hx
                rw [Perm.mem_support] at hx ⊢
                exact fun h ↦ hx (Subtype.ext h)
              · intro x _ y _ hxy; exact Subtype.ext hxy
              · intro y hy
                have hyΔ : y ∈ Δ := by
                  by_contra hnΔ
                  exact Perm.mem_support.mp hy (hfixC y (Finset.mem_compl.mpr hnΔ))
                refine ⟨⟨y, hyΔ⟩, ?_, rfl⟩
                rw [Perm.mem_support] at hy ⊢
                exact fun h ↦ hy (congrArg Subtype.val h)
            have hm'1_eq : m' = 1 := by omega
            subst hm'1_eq
            have hcyc' : (φ ⟨b.1, b.2.1⟩).IsCycle :=
              Perm.card_cycleType_eq_one.mp (by rw [hct']; rfl)
            exact hA6 (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hΔprim
              (by decide : Nat.Prime 3)
              (by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hΔ6])
              hcyc' (by omega) ⟨⟨b.1, b.2.1⟩, rfl⟩)
          · exact hct
        obtain ⟨τ, hτ_odd, hτ_comm⟩ := exists_odd_comm_of_cycleType_eq_three_three ha_ct
        obtain ⟨c, hcA, hconj⟩ :=
          exists_mem_alternatingGroup_conj_eq_of_cycleType_eq_and_comm_odd
            (ha_ct.trans hb_ct.symm) ⟨τ, hτ_odd, hτ_comm⟩
        have hconjA : IsConj (⟨a.1, hH_le_A a.2⟩ : alternatingGroup (Fin 8))
            ⟨b.1, b.2.2⟩ := by
          rw [isConj_iff]
          exact ⟨⟨c, hcA⟩, Subtype.ext hconj⟩
        have ha_ne1 : (⟨a.1, hH_le_A a.2⟩ : alternatingGroup (Fin 8)) ≠ 1 := by
          intro h
          have h1 : a.1 = 1 := congrArg (fun z : alternatingGroup (Fin 8) ↦ z.1) h
          rw [h1, orderOf_one] at ha3; omega
        exact not_isConj_of_isFactorization_inf_eq_bot hFactA hinf_bot a.2 b.2 ha_ne1 hconjA
  · -- Subcase `Δ.card = 7`, `Δᶜ.card = 1`
    have hSc1 : Δᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hΔ7]
    let M := (restrictStabHom Δ K hΔstab).range
    have hA7 : alternatingGroup Δ ≤ M := by
      by_contra hnoA7
      rcases card_dvd_42_or_eq_168_of_transitive_seven (by rw [Fintype.card_coe, hΔ7])
          hΔprim.toIsPretransitive hnoA7 with ⟨h42, _⟩ | ⟨h168, _⟩
      · exact absurd (h5ran.trans h42) (by decide)
      · exact absurd (h168 ▸ h5ran) (by decide)
    exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact hΔstab
      (by omega) (by omega) (by omega) (by omega) hA7

private lemma deg_eight_seven_dvd_K_dvd336
    {G H K : Subgroup (Perm (Fin 8))} (hAG : alternatingGroup (Fin 8) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin 8) ≤ K) (hSolv : Group.IsSolvable H)
    (hKtr : MulAction.IsPretransitive K (Fin 8)) (h7K : 7 ∣ Nat.card K)
    (hK336 : Nat.card K ∣ 336) (hKA168 : Nat.card ↥(K ⊓ alternatingGroup (Fin 8)) ∣ 168) :
    False := by
  classical
  have h20160 : 20160 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    simpa [Nat.factorial] using h
  have h60H : 60 ∣ Nat.card H := by
    obtain ⟨c, hc⟩ := h20160
    obtain ⟨d, hd⟩ := hK336
    refine ⟨c * d, ?_⟩
    have h1 : 336 * Nat.card H = 336 * (60 * (c * d)) := by
      calc 336 * Nat.card H = Nat.card H * (Nat.card K * d) := by rw [← hd]; ring
        _ = Nat.card H * Nat.card K * d := by ring
        _ = 20160 * c * d := by rw [hc]
        _ = 336 * (60 * (c * d)) := by ring
    omega
  have h5H : 5 ∣ Nat.card H := dvd_trans (by decide : 5 ∣ 60) h60H
  obtain ⟨Δ, hΔstab, _, h5ran, hcases⟩ :=
    solvable_orbit_of_prime_gt_half hSolv Nat.prime_five (by decide) (by decide) h5H
  have ⟨hΔ5, hran20⟩ :
      Δ.card = 5 ∧ Nat.card (restrictStabHom Δ H hΔstab).range ∣ 20 := by
    rcases hcases with ⟨h5, h20⟩ | ⟨m, hm2, _, hm6, _⟩
    · exact ⟨h5, h20⟩
    · exfalso
      by_cases hm3 : 3 ≤ m
      · have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3; omega
      · have : m = 2 := by omega
        subst this; omega
  have hSc3 : Δᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hΔ5]
  let M := (restrictStabHom Δ H hΔstab).range
  have h3nM : ¬ 3 ∣ Nat.card M := fun h3 ↦ absurd (h3.trans hran20) (by decide)
  obtain ⟨hMA10, _⟩ :=
    card_inf_alt_dvd_ten_of_not_three_dvd_five (by rw [Fintype.card_coe, hΔ5]) h5ran h3nM
  have hH_dvd120 : Nat.card H ∣ 120 := by
    have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
    rw [hSc3] at hd
    exact hd.trans (Nat.mul_dvd_mul_right hran20 6)
  have hHA_dvd60 : Nat.card ↥(H ⊓ alternatingGroup (Fin 8)) ∣ 60 := by
    let HA := H ⊓ alternatingGroup (Fin 8)
    have hHA_stabC : ∀ g ∈ HA, ∀ x : Fin 8, x ∈ Δᶜ ↔ g x ∈ Δᶜ := fun g hg x ↦ by
      simp [hΔstab g hg.1 x]
    let φC := restrictStabHom Δᶜ HA hHA_stabC
    have hker_dvd10 : Nat.card φC.ker ∣ 10 := by
      let ψ : φC.ker →* ↥(M ⊓ alternatingGroup Δ) :=
        { toFun := fun g ↦
            ⟨restrictStabHom Δ H hΔstab ⟨g.1.1, g.1.2.1⟩,
              ⟨⟨⟨g.1.1, g.1.2.1⟩, rfl⟩, by
                have hfixC : ∀ x ∈ Δᶜ, g.1.1 x = x := fun x hx ↦
                  congrArg Subtype.val
                    (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp g.2) ⟨x, hx⟩)
                have hof : Perm.ofSubtype (restrictStabHom Δ H hΔstab ⟨g.1.1, g.1.2.1⟩) =
                    g.1.1 := by
                  ext x
                  by_cases hx : x ∈ Δ
                  · rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl
                  · rw [Perm.ofSubtype_apply_of_not_mem _ hx, hfixC x (Finset.mem_compl.mpr hx)]
                change restrictStabHom Δ H hΔstab ⟨g.1.1, g.1.2.1⟩ ∈ alternatingGroup Δ
                rw [mem_alternatingGroup, ← Perm.sign_ofSubtype, hof]
                exact mem_alternatingGroup.mp g.1.2.2⟩⟩
          map_one' := Subtype.ext (by ext x; rfl)
          map_mul' := fun a b ↦ Subtype.ext (by ext x; rfl) }
      have hψ_inj : Function.Injective ψ := fun a b hab ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
        by_cases hx : x ∈ Δ
        · exact congrArg Subtype.val (Equiv.Perm.congr_fun (congrArg Subtype.val hab) ⟨x, hx⟩)
        · have ha := congrArg Subtype.val
            (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp a.2) ⟨x, Finset.mem_compl.mpr hx⟩)
          have hb := congrArg Subtype.val
            (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp b.2) ⟨x, Finset.mem_compl.mpr hx⟩)
          exact ha.trans hb.symm
      exact (Subgroup.card_dvd_of_injective ψ hψ_inj).trans hMA10
    have hran_dvd6 : Nat.card φC.range ∣ 6 := by
      have h := Subgroup.card_subgroup_dvd_card φC.range
      rw [Nat.card_perm, Nat.card_eq_fintype_card (α := ↥(Δᶜ)), Fintype.card_coe, hSc3] at h
      exact h
    have hHA_eq : Nat.card HA = Nat.card φC.ker * Nat.card φC.range := by
      have h := Subgroup.card_mul_index φC.ker
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φC).toEquiv] at h
      exact h.symm
    exact hHA_eq ▸ Nat.mul_dvd_mul hker_dvd10 hran_dvd6
  by_cases hGA : G ≤ alternatingGroup (Fin 8)
  · have hHA_eq : H ⊓ alternatingGroup (Fin 8) = H := inf_eq_left.mpr (hHG.trans hGA)
    have hKA_eq : K ⊓ alternatingGroup (Fin 8) = K := inf_eq_left.mpr (hKG.trans hGA)
    have hHle60 : Nat.card H ≤ 60 := by
      rw [← hHA_eq]; exact Nat.le_of_dvd (by decide) hHA_dvd60
    have hKle168 : Nat.card K ≤ 168 := by
      rw [← hKA_eq]; exact Nat.le_of_dvd (by decide) hKA168
    have hle : 20160 ≤ Nat.card H * Nat.card K :=
      Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos) h20160
    nlinarith
  · have hG_card : Nat.card G = 40320 := by
      rcases card_inf_alternating_eq_or_two_mul G with ⟨hle, _⟩ | ⟨_, h2⟩
      · exact absurd hle hGA
      · have hGA_eq : G ⊓ alternatingGroup (Fin 8) = alternatingGroup (Fin 8) :=
          inf_eq_right.mpr hAG
        have h8f : (8 : ℕ).factorial / 2 = 20160 := by decide
        rw [hGA_eq, card_alternatingGroup_fin (by decide), h8f] at h2
        omega
    have hG_top : G = ⊤ := by
      refine Subgroup.eq_top_of_card_eq G ?_
      rw [hG_card, Nat.card_perm, Nat.card_fin]; decide
    have hmul := card_mul_card_inf_of_factorization hHG hKG hFact
    rw [hG_card] at hmul
    have hHle120 : Nat.card H ≤ 120 := Nat.le_of_dvd (by decide) hH_dvd120
    have hKle336 : Nat.card K ≤ 336 := Nat.le_of_dvd (by decide) hK336
    have hinf_pos : 1 ≤ Nat.card ↥(H ⊓ K) := Nat.card_pos
    have hH120 : Nat.card H = 120 := by nlinarith
    have hK336_eq : Nat.card K = 336 := by nlinarith
    have hHK_card1 : Nat.card ↥(H ⊓ K) = 1 := by nlinarith
    have hHK_bot : H.subgroupOf G ⊓ K.subgroupOf G = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨g, hgG⟩ ⟨hgH, hgK⟩
      have hsub : Subsingleton ↥(H ⊓ K) := (Nat.card_eq_one_iff_unique.mp hHK_card1).1
      have h1 : (⟨g, ⟨hgH, hgK⟩⟩ : ↥(H ⊓ K)) = 1 := Subsingleton.elim _ _
      exact Subtype.ext (congrArg (fun z : ↥(H ⊓ K) ↦ z.1) h1)
    -- Exhibit `a ∈ H` with `a.cycleType = {2, 2, 2}` via `H ≃ M × Perm Δᶜ`
    have hH_stabC : ∀ g ∈ H, ∀ x : Fin 8, x ∈ Δᶜ ↔ g x ∈ Δᶜ := fun g hg x ↦ by
      simp [hΔstab g hg x]
    let φΔ := restrictStabHom Δ H hΔstab
    let φC := restrictStabHom Δᶜ H hH_stabC
    let prodHom : H →* M × φC.range := φΔ.rangeRestrict.prod φC.rangeRestrict
    have hprod_inj : Function.Injective prodHom := fun x y hxy ↦ by
      apply Subtype.ext; apply Equiv.ext; intro z
      by_cases hz : z ∈ Δ
      · exact congrArg Subtype.val
          (congrArg (fun p : M × φC.range ↦ p.1.1 ⟨z, hz⟩) hxy)
      · exact congrArg Subtype.val
          (congrArg (fun p : M × φC.range ↦ p.2.1 ⟨z, Finset.mem_compl.mpr hz⟩) hxy)
    have hM_le20 : Nat.card M ≤ 20 := Nat.le_of_dvd (by decide) hran20
    have hC_le6 : Nat.card φC.range ≤ 6 := by
      have h := Subgroup.card_subgroup_dvd_card φC.range
      rw [Nat.card_perm, Nat.card_eq_fintype_card (α := ↥(Δᶜ)), Fintype.card_coe, hSc3] at h
      exact Nat.le_of_dvd (by decide) h
    have h120_le : 120 ≤ Nat.card M * Nat.card φC.range := by
      have hd := Subgroup.card_dvd_of_injective prodHom hprod_inj
      rw [hH120, Nat.card_prod] at hd
      exact Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos) hd
    have hM20 : Nat.card M = 20 := by nlinarith
    have hC6 : Nat.card φC.range = 6 := by nlinarith
    have hprod_surj : Function.Surjective prodHom := by
      have : Fintype H := Fintype.ofFinite H
      have : Fintype (M × φC.range) := Fintype.ofFinite _
      refine (Fintype.bijective_iff_injective_and_card prodHom).mpr ⟨hprod_inj, ?_⟩ |>.2
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_prod, hH120, hM20, hC6]
    have hMA10_eq : Nat.card ↥(M ⊓ alternatingGroup Δ) = 10 := by
      have hle10 : Nat.card ↥(M ⊓ alternatingGroup Δ) ≤ 10 := Nat.le_of_dvd (by decide) hMA10
      rcases card_inf_alternating_eq_or_two_mul M with ⟨_, h⟩ | ⟨_, h⟩
      · omega
      · omega
    have : Fintype ↥(M ⊓ alternatingGroup Δ) := Fintype.ofFinite _
    obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card 2 (G := ↥(M ⊓ alternatingGroup Δ))
      (by rw [← Nat.card_eq_fintype_card, hMA10_eq]; decide)
    have hu2 : orderOf u.1 = 2 := by rwa [Subgroup.orderOf_coe]
    have hu_supp : u.1.support.card = 4 := by
      obtain ⟨m, hm1, hms, hct⟩ :=
        cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_two hu2
      have hle5 : u.1.support.card ≤ 5 := by
        have := Finset.card_le_univ u.1.support
        rwa [Fintype.card_coe, hΔ5] at this
      have hsign : Perm.sign u.1 = 1 := mem_alternatingGroup.mp u.2.2
      have hsign_ct := Perm.sign_of_cycleType u.1
      rw [hct] at hsign_ct
      have hm_cases : m = 1 ∨ m = 2 := by omega
      rcases hm_cases with rfl | rfl
      · exfalso
        have h1 : u.1 = 1 :=
          eq_one_of_mem_alternatingGroup_of_card_support_le_two u.2.2 (by omega)
        rw [h1, orderOf_one] at hu2; omega
      · omega
    have hC_top : φC.range = ⊤ := by
      refine Subgroup.eq_top_of_card_eq _ ?_
      rw [hC6, Nat.card_perm, Nat.card_eq_fintype_card (α := ↥(Δᶜ)),
        Fintype.card_coe, hSc3]
      decide
    have : Nontrivial ↥(Δᶜ) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, hSc3]; decide)
    obtain ⟨p1, p2, hp12⟩ := exists_pair_ne ↥(Δᶜ)
    let v : Perm ↥(Δᶜ) := swap p1 p2
    have hv_mem : v ∈ φC.range := hC_top ▸ Subgroup.mem_top v
    obtain ⟨a, ha_eq⟩ := hprod_surj (⟨u.1, u.2.1⟩, ⟨v, hv_mem⟩)
    have ha_Δ : φΔ a = u.1 := congrArg (fun p : M × φC.range ↦ p.1.1) ha_eq
    have ha_C : φC a = v := congrArg (fun p : M × φC.range ↦ p.2.1) ha_eq
    have ha_sq : a.1 ^ 2 = 1 := by
      ext x
      by_cases hx : x ∈ Δ
      · have h1 : (φΔ a ^ 2) ⟨x, hx⟩ = ⟨x, hx⟩ := by
          rw [ha_Δ, ← hu2, pow_orderOf_eq_one]; rfl
        have h2 : ((φΔ a ^ 2) ⟨x, hx⟩).1 = (a.1 ^ 2) x := by
          change ((φΔ a) ((φΔ a) ⟨x, hx⟩)).1 = a.1 (a.1 x)
          rfl
        rw [← h2, h1]; rfl
      · have hxC : x ∈ Δᶜ := Finset.mem_compl.mpr hx
        have h1 : (φC a ^ 2) ⟨x, hxC⟩ = ⟨x, hxC⟩ := by
          rw [ha_C, sq]; simp [v]
        have h2 : ((φC a ^ 2) ⟨x, hxC⟩).1 = (a.1 ^ 2) x := rfl
        rw [← h2, h1]; rfl
    have ha_ne1 : a.1 ≠ 1 := by
      intro h1
      have hv1 : v = 1 := by
        have : a = 1 := Subtype.ext h1
        rw [← ha_C, this, map_one]
      have h := Equiv.Perm.congr_fun hv1 p1
      simp only [v, swap_apply_left, Perm.coe_one, id_eq] at h
      exact hp12.symm h
    have ha2 : orderOf a.1 = 2 := by
      have hd : orderOf a.1 ∣ 2 := orderOf_dvd_of_pow_eq_one ha_sq
      have hne1 : orderOf a.1 ≠ 1 := fun h ↦ ha_ne1 (orderOf_eq_one_iff.mp h)
      have hpos : 0 < orderOf a.1 := orderOf_pos a.1
      have hle : orderOf a.1 ≤ 2 := Nat.le_of_dvd (by decide) hd
      omega
    have ha_supp : a.1.support.card = 6 := by
      have hunion : a.1.support =
          u.1.support.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
          v.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext x; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Perm.mem_support]
        constructor
        · intro hx
          by_cases hxΔ : x ∈ Δ
          · left; refine ⟨⟨x, hxΔ⟩, ?_, rfl⟩
            rw [← ha_Δ]; exact fun h ↦ hx (congrArg Subtype.val h)
          · right; refine ⟨⟨x, Finset.mem_compl.mpr hxΔ⟩, ?_, rfl⟩
            rw [← ha_C]; exact fun h ↦ hx (congrArg Subtype.val h)
        · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
          · rw [← ha_Δ] at hy; exact fun h ↦ hy (Subtype.ext h)
          · rw [← ha_C] at hy; exact fun h ↦ hy (Subtype.ext h)
      have hdisj : _root_.Disjoint (u.1.support.map ⟨Subtype.val, Subtype.val_injective⟩)
          (v.support.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        rw [Finset.disjoint_left]
        rintro x hx1 hx2
        obtain ⟨y1, _, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨y2, _, hy2⟩ := Finset.mem_map.mp hx2
        have hy2' : (y2 : Fin 8) = y1 := hy2
        exact (Finset.mem_compl.mp y2.2) (hy2' ▸ y1.2)
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        hu_supp, Perm.card_support_swap hp12]
    have ha_ct : a.1.cycleType = Multiset.replicate 3 2 := by
      obtain ⟨m, _, hms, hct⟩ := cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_two ha2
      have : m = 3 := by omega
      rwa [← this]
    -- Exhibit `b ∈ K` with `b.cycleType = {2, 2, 2}` via `K_0` of order `42`
    have hK0_card : Nat.card (MulAction.stabilizer K (0 : Fin 8)) = 42 := by
      have : MulAction.IsPretransitive K (Fin 8) := hKtr
      have hmul := Subgroup.card_mul_index (MulAction.stabilizer K (0 : Fin 8))
      have hidx : (MulAction.stabilizer K (0 : Fin 8)).index = 8 := by
        rw [Subgroup.index_eq_card,
          ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K (0 : Fin 8)),
          MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
      rw [hidx, hK336_eq] at hmul; omega
    have : Fintype (MulAction.stabilizer K (0 : Fin 8)) := Fintype.ofFinite _
    obtain ⟨b0, hb0_ord⟩ :=
      exists_prime_orderOf_dvd_card 2 (G := MulAction.stabilizer K (0 : Fin 8))
        (by rw [← Nat.card_eq_fintype_card, hK0_card]; decide)
    let b : K := b0.1
    have hb2 : orderOf b.1 = 2 :=
      (Subgroup.orderOf_coe b).trans ((Subgroup.orderOf_coe b0).trans hb0_ord)
    have hb_fix0 : b.1 0 = 0 := b0.2
    have hb_odd : Perm.sign b.1 = -1 := by
      -- `K_0` acts faithfully on `{0}ᶜ` (7 pts), so `|K_0 ⊓ A_8| ∣ 21`, hence `b ∉ A_8`
      let K0 : Subgroup (Perm (Fin 8)) := (MulAction.stabilizer K (0 : Fin 8)).map K.subtype
      have hK0_eq : Nat.card K0 = 42 := by
        let eqv : MulAction.stabilizer K (0 : Fin 8) ≃ K0 := Equiv.ofBijective
          (fun g ↦ ⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩)
          ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : K0 ↦ z.1) h)),
           fun ⟨y, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
        rw [← Nat.card_congr eqv, hK0_card]
      let S7 : Finset (Fin 8) := ({0} : Finset (Fin 8))ᶜ
      have hS7 : S7.card = 7 := by decide
      have hK0_fix : ∀ g ∈ K0, g 0 = 0 := by rintro _ ⟨g, hg, rfl⟩; exact hg
      have hK0_stab : ∀ g ∈ K0, ∀ x : Fin 8, x ∈ S7 ↔ g x ∈ S7 := fun g hg x ↦ by
        simp only [S7, Finset.mem_compl, Finset.mem_singleton]
        exact ⟨fun hne h0 ↦ hne (g.injective (h0.trans (hK0_fix g hg).symm)),
               fun hne hx ↦ hne (hx ▸ hK0_fix g hg)⟩
      let ψ := restrictStabHom S7 K0 hK0_stab
      have hof : ∀ g : K0, Perm.ofSubtype (ψ g) = g.1 := fun g ↦ by
        ext x
        by_cases hx : x ∈ S7
        · rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl
        · have hx0 : x = 0 := by simpa [S7] using hx
          subst hx0; rw [Perm.ofSubtype_apply_of_not_mem _ hx, hK0_fix g.1 g.2]
      have hψ_inj : Function.Injective ψ := fun x y h ↦
        Subtype.ext (by rw [← hof x, ← hof y, h])
      have hψ_card : Nat.card ψ.range = 42 := by
        let eqv : K0 ≃ ψ.range := Equiv.ofBijective (fun g ↦ ⟨ψ g, ⟨g, rfl⟩⟩)
          ⟨fun x y h ↦ hψ_inj (congrArg Subtype.val h),
           fun ⟨y, g, hgy⟩ ↦ ⟨g, Subtype.ext hgy⟩⟩
        rw [← Nat.card_congr eqv, hK0_eq]
      obtain ⟨σ7, hσ7, hσ7cyc, hσ7supp⟩ :=
        exists_isCycle_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7)
          (by rw [Fintype.card_coe (s := S7), hS7]; decide) (by rw [hψ_card]; decide)
      have hψ_tr : MulAction.IsPretransitive ψ.range S7 :=
        isPretransitive_of_isCycle_support_card_eq hσ7 hσ7cyc
          (by rw [Fintype.card_coe, hS7]; exact hσ7supp)
      have hψ_noA7 : ¬ alternatingGroup S7 ≤ ψ.range := by
        intro hle
        have hA7 : Nat.card (alternatingGroup S7) = 2520 := by
          have : Nontrivial S7 :=
            Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, hS7]; decide)
          have hmul := Subgroup.card_mul_index (alternatingGroup S7)
          rw [alternatingGroup.index_eq_two, Nat.card_perm,
            Nat.card_eq_fintype_card (α := ↥S7), Fintype.card_coe, hS7] at hmul
          have h7f : (7 : ℕ).factorial = 5040 := by decide
          rw [h7f] at hmul; omega
        have hle1 : 2520 ≤ 42 := by
          rw [← hA7, ← hψ_card]; exact Subgroup.card_le_of_le hle
        omega
      have hψA_dvd21 : Nat.card ↥(ψ.range ⊓ alternatingGroup S7) ∣ 21 := by
        rcases card_dvd_42_or_eq_168_of_transitive_seven (by rw [Fintype.card_coe, hS7]) hψ_tr
            hψ_noA7 with ⟨_, h21⟩ | ⟨h168, _⟩
        · exact h21
        · omega
      rcases Int.units_eq_one_or (Perm.sign b.1) with h1 | hneg1
      · exfalso
        have hbK0 : b.1 ∈ K0 := ⟨b, b0.2, rfl⟩
        have hψbA : ψ ⟨b.1, hbK0⟩ ∈ ψ.range ⊓ alternatingGroup S7 := by
          refine ⟨⟨⟨b.1, hbK0⟩, rfl⟩, ?_⟩
          change ψ ⟨b.1, hbK0⟩ ∈ alternatingGroup S7
          rw [mem_alternatingGroup, ← Perm.sign_ofSubtype, hof ⟨b.1, hbK0⟩, h1]
        let y : ↥(ψ.range ⊓ alternatingGroup S7) := ⟨ψ ⟨b.1, hbK0⟩, hψbA⟩
        have hord_ψb : orderOf y = 2 := by
          have h1' : orderOf (ψ ⟨b.1, hbK0⟩) = 2 := by
            have hinj := orderOf_injective ψ hψ_inj ⟨b.1, hbK0⟩
            have hK0_ord : orderOf (⟨b.1, hbK0⟩ : K0) = 2 := by
              rw [← Subgroup.orderOf_coe (⟨b.1, hbK0⟩ : K0)]; exact hb2
            omega
          rwa [← Subgroup.orderOf_coe y]
        have h2dvd : 2 ∣ Nat.card ↥(ψ.range ⊓ alternatingGroup S7) :=
          hord_ψb ▸ orderOf_dvd_natCard _
        exact absurd (h2dvd.trans hψA_dvd21) (by decide)
      · exact hneg1
    have hb_ct : b.1.cycleType = Multiset.replicate 3 2 := by
      obtain ⟨m, hm1, hms, hct⟩ := cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_two hb2
      have hle7 : b.1.support.card ≤ 7 := by
        have hsub : b.1.support ⊆ ({0} : Finset (Fin 8))ᶜ := fun x hx ↦
          Finset.mem_compl.mpr fun hx0 ↦
            (Perm.mem_support.mp hx) ((Finset.mem_singleton.mp hx0) ▸ hb_fix0)
        exact (Finset.card_le_card hsub).trans (by decide)
      have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm_cases with rfl | rfl | rfl
      · exfalso
        have hcyc : b.1.IsCycle := Perm.card_cycleType_eq_one.mp (by rw [hct]; rfl)
        have hKprim : MulAction.IsPreprimitive K (Fin 8) := by
          have : MulAction.IsPretransitive K (Fin 8) := hKtr
          exact isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
        exact hnoK (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hKprim
          Nat.prime_two (by rw [Nat.card_fin]; decide) hcyc (by omega) b.2)
      · exfalso
        have hsign := Perm.sign_of_cycleType b.1
        rw [hct, hb_odd] at hsign
        simp only [Multiset.sum_replicate, smul_eq_mul, Multiset.card_replicate] at hsign
        exact absurd hsign (by decide)
      · exact hct
    have hconj_S8 : IsConj a.1 b.1 := Perm.isConj_iff_cycleType_eq.mpr (ha_ct.trans hb_ct.symm)
    rw [isConj_iff] at hconj_S8
    obtain ⟨c, hc⟩ := hconj_S8
    have hconj_G : IsConj (⟨a.1, hHG a.2⟩ : G) ⟨b.1, hKG b.2⟩ := by
      rw [isConj_iff]
      exact ⟨⟨c, hG_top ▸ Subgroup.mem_top c⟩, Subtype.ext hc⟩
    have ha_ne1' : (⟨a.1, hHG a.2⟩ : G) ≠ 1 :=
      fun h ↦ ha_ne1 (congrArg (fun z : G ↦ z.1) h)
    exact not_isConj_of_isFactorization_inf_eq_bot hFact hHK_bot a.2 b.2 ha_ne1' hconj_G

/-- Degree-8 case of the Liebeck–Praeger–Saxl alternating factorization theorem: every
factorization `G = H K` with `A_8 ≤ G ≤ S_8`, neither factor containing `A_8`, and `H` solvable
gives either `HasHomogeneousSubfactorPair 8 H K` or `15 ∣ |H| ∧ Nonempty (K ≃* AGL(3, 2))`. -/
theorem lps_alternating_deg_eight
    {G H K : Subgroup (Perm (Fin 8))} (hAG : alternatingGroup (Fin 8) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoH : ¬ alternatingGroup (Fin 8) ≤ H)
    (hnoK : ¬ alternatingGroup (Fin 8) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair 8 H K ∨
    (15 ∣ Nat.card H ∧
      Nonempty (K ≃* ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)))) := by
  classical
  have h20160 : 20160 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    simpa [Nat.factorial] using h
  have h7_or : 7 ∣ Nat.card H ∨ 7 ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact (by decide) (by decide)
  rcases h7_or with h7H | h7K
  · -- Case 1: `7 ∣ |H|`
    left
    obtain ⟨Δ, hΔstab, hΔprim, _, hcases⟩ :=
      solvable_orbit_of_prime_gt_half hSolv (by decide : Nat.Prime 7) (by decide) (by decide) h7H
    rcases hcases with ⟨hΔ7, hran42⟩ | ⟨m, hm2, hΔ2m, h2m8, _⟩
    · -- `Δ.card = 7`, `|H| ∣ 42`, `K` transitive with `5 ∣ |K|` → impossible
      exfalso
      have hSc1 : Δᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hΔ7]
      have hH42 : Nat.card H ∣ 42 := by
        have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
        rw [hSc1] at hd
        simpa using hd.trans (Nat.mul_dvd_mul_right hran42 1)
      have hH_ntr : ¬ MulAction.IsPretransitive H (Fin 8) := by
        intro htr
        have : MulAction.IsPretransitive H (Fin 8) := htr
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Δ.card)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < Δᶜ.card)
        obtain ⟨⟨g, hg⟩, hgx⟩ := MulAction.exists_smul_eq H x y
        exact (Finset.mem_compl.mp hy) ((hΔstab g hg x).mp hx |> fun h ↦ by
          rwa [show g x = y from hgx] at h)
      have hKtr : MulAction.IsPretransitive K (Fin 8) :=
        isPretransitive_of_not_isPretransitive_of_factorization (by decide) hAG
          (Subgroup.isFactorization_comm.mp hFact) hH_ntr
      have h5K : 5 ∣ Nat.card K := by
        have h5 : 5 ∣ Nat.card H * Nat.card K := dvd_trans (by decide : 5 ∣ 20160) h20160
        exact (Nat.Prime.dvd_mul Nat.prime_five).mp h5 |>.resolve_left
          (fun h ↦ absurd (h.trans hH42) (by decide))
      exact not_five_dvd_of_isPretransitive_eight (by simp) hKtr hnoK h5K
    · -- `Δ.card = 8`, `H` primitive on `Fin 8`
      have hΔ8 : Δ.card = 8 := hΔ2m.trans h2m8
      have huniv : Δ = Finset.univ := Finset.eq_univ_of_card Δ (by simpa using hΔ8)
      have hHprim : MulAction.IsPreprimitive H (Fin 8) := by
        have hHtr : MulAction.IsPretransitive H (Fin 8) := by
          constructor; intro x y
          have : MulAction.IsPretransitive (restrictStabHom Δ H hΔstab).range Δ :=
            hΔprim.toIsPretransitive
          obtain ⟨⟨_, ⟨g, rfl⟩⟩, hgx⟩ :=
            MulAction.exists_smul_eq (restrictStabHom Δ H hΔstab).range
              (⟨x, huniv ▸ Finset.mem_univ x⟩ : Δ)
              (⟨y, huniv ▸ Finset.mem_univ y⟩ : Δ)
          exact ⟨g, congrArg Subtype.val hgx⟩
        have : MulAction.IsPretransitive H (Fin 8) := hHtr
        exact isPreprimitive_of_prime_dvd_card_gt_half
          (by decide : Nat.Prime 7) (by decide) h7H
      exact deg_eight_seven_dvd_H_primitive hAG hFact hnoH hnoK hHprim hSolv h7H
  · -- Case 2: `7 ∣ |K|`
    by_cases hKtr : MulAction.IsPretransitive K (Fin 8)
    · rcases card_dvd_336_or_eq_1344_of_transitive_eight (by simp) hKtr h7K hnoK with
        ⟨hK336, hKA168⟩ | ⟨hK1344, _⟩
      · exact False.elim
          (deg_eight_seven_dvd_K_dvd336 hAG hHG hKG hFact hnoK hSolv hKtr h7K hK336 hKA168)
      · right
        have h15H : 15 ∣ Nat.card H := by
          obtain ⟨c, hc⟩ := h20160
          rw [hK1344] at hc
          exact ⟨c, by omega⟩
        exact ⟨h15H, mulEquiv_agl32_of_card_1344 hKtr hK1344⟩
    · left
      have hHtr : MulAction.IsPretransitive H (Fin 8) :=
        isPretransitive_of_not_isPretransitive_of_factorization (by decide) hAG hFact hKtr
      have h5nH : ¬ 5 ∣ Nat.card H := not_five_dvd_of_isPretransitive_eight (by simp) hHtr hnoH
      have h5K : 5 ∣ Nat.card K :=
        (Nat.Prime.dvd_mul Nat.prime_five).mp (dvd_trans (by decide : 5 ∣ 20160) h20160)
          |>.resolve_left h5nH
      obtain ⟨Δ, hΔstab, h7le, hΔprim, _⟩ :=
        exists_orbit_primitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
      have hΔ_lt8 : Δ.card < 8 := by
        by_contra hge
        have h8 : Δ.card = 8 := by
          have := Finset.card_le_univ Δ; rw [Fintype.card_fin] at this; omega
        have huniv : Δ = Finset.univ := Finset.eq_univ_of_card Δ (by simpa using h8)
        apply hKtr; constructor; intro x y
        have : MulAction.IsPretransitive (restrictStabHom Δ K hΔstab).range Δ :=
          hΔprim.toIsPretransitive
        obtain ⟨⟨_, ⟨g, rfl⟩⟩, hgx⟩ :=
          MulAction.exists_smul_eq (restrictStabHom Δ K hΔstab).range
            (⟨x, huniv ▸ Finset.mem_univ x⟩ : Δ) (⟨y, huniv ▸ Finset.mem_univ y⟩ : Δ)
        exact ⟨g, congrArg Subtype.val hgx⟩
      have hΔ7 : Δ.card = 7 := by omega
      have hSc1 : Δᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hΔ7]
      have h5ran : 5 ∣ Nat.card (restrictStabHom Δ K hΔstab).range := by
        have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
        rw [hSc1] at hd
        simpa using h5K.trans hd
      have hA7 : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range := by
        by_contra hnoA7
        rcases card_dvd_42_or_eq_168_of_transitive_seven (by rw [Fintype.card_coe, hΔ7])
            hΔprim.toIsPretransitive hnoA7 with ⟨h42, _⟩ | ⟨h168, _⟩
        · exact absurd (h5ran.trans h42) (by decide)
        · exact absurd (h168 ▸ h5ran) (by decide)
      exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact hΔstab
        (by omega) (by omega) (by omega) (by omega) hA7

end DegreeEight

end Equiv.Perm
