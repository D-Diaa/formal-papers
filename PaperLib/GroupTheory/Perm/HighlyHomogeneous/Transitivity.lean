module

public import PaperLib.GroupTheory.Perm.HighlyHomogeneous.LowTransitivity

import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Point-Stabilizer Homogeneity Transfer and High-Transitivity Induction

This module proves the stabilizer transfer and high-transitivity induction needed for Cameron's
classification of highly homogeneous infinite permutation groups:

1. **Point-Stabilizer Transfer** (`Equiv.Perm.stabSubgroup`,
   `Equiv.Perm.stabSubgroup_isHighlyHomogeneous`): when the canonical Ramsey subgroups `H_2` and
   `H_3` are transitive, every `H_m` (`m ≥ 2`) is transitive and the induced action of the point
   stabilizer `G_{x₀}` on `{x : S // x ≠ x₀}` is again highly homogeneous.
2. **Stabilizer Ramsey Tower** (`Equiv.Perm.stabilizer_ramsey_card`): links the Ramsey subgroup
   `H_{k+1}` of `G` with the Ramsey subgroup `H'_k` of `stabSubgroup G (y 0)`, giving
   `Nat.card H_{k+1} = (k + 1) * Nat.card H'_k`.
3. **Finite-Degree Obstacles and Induction**
   (`Equiv.Perm.isMultiplyPretransitive_four_of_stab_three`,
   `Equiv.Perm.isMultiplyPretransitive_five_of_four`,
   `Equiv.Perm.isHighlyTransitive_of_four_pretransitive`): rules out `A_4` at degree `4` and
   `M_9`/`D_8`/`A_5` obstacles at degree `5` via `Equiv.Perm.sign_delPerm`, showing every
   `4`-transitive highly homogeneous infinite group is highly transitive (hence dense in
   `Equiv.Perm S`).

## Main declarations

- `Equiv.Perm.stabSubgroup`, `Equiv.Perm.mem_stabSubgroup_iff`,
  `Equiv.Perm.restrictFixingPoint`, `Equiv.Perm.extendFixingPoint_restrictFixingPoint`.
- `Equiv.Perm.stabSubgroup_isMultiplyPretransitive_iff`, `Equiv.Perm.infinite_ne_subtype`,
  `Equiv.Perm.ramsey_all_transitive_of_two_three`, `Equiv.Perm.stabSubgroup_isHighlyHomogeneous`.
- `Equiv.Perm.isMultiplyPretransitive_four_of_stab_three`,
  `Equiv.Perm.isHighlyTransitive_of_four_pretransitive`.
-/

@[expose] public section

open MulAction

namespace Equiv.Perm

section PointStabilizer

/-- The permutation group on `{x : S // x ≠ x₀}` induced by the point stabilizer of `x₀` in `G`. -/
noncomputable def stabSubgroup {S : Type*} (G : Subgroup (Perm S)) (x₀ : S) :
    Subgroup (Perm {x : S // x ≠ x₀}) :=
  (MulAction.toPermHom (MulAction.stabilizer G x₀) (SubMulAction.ofStabilizer G x₀)).range

theorem stabSubgroup_def {S : Type*} (G : Subgroup (Perm S)) (x₀ : S) :
    stabSubgroup G x₀ =
      (MulAction.toPermHom (MulAction.stabilizer G x₀) (SubMulAction.ofStabilizer G x₀)).range :=
  rfl

@[simp, grind =]
theorem mem_stabSubgroup_iff {S : Type*} {G : Subgroup (Perm S)} {x₀ : S}
    {τ : Perm {x : S // x ≠ x₀}} :
    τ ∈ stabSubgroup G x₀ ↔ Order.extendFixingPoint x₀ τ ∈ G := by
  constructor
  · rintro ⟨⟨⟨g, hg⟩, hgx⟩, rfl⟩
    let τ₀ : Perm {x : S // x ≠ x₀} :=
      MulAction.toPermHom (MulAction.stabilizer G x₀)
        (SubMulAction.ofStabilizer G x₀) ⟨⟨g, hg⟩, hgx⟩
    have heq : Order.extendFixingPoint x₀ τ₀ = g := by
      ext x; by_cases hx : x = x₀
      · subst hx; rw [Order.extendFixingPoint_apply_self]; exact hgx.symm
      · exact Order.extendFixingPoint_apply_ne x₀ τ₀ hx
    rw [show Order.extendFixingPoint x₀
        (MulAction.toPermHom (MulAction.stabilizer G x₀) (SubMulAction.ofStabilizer G x₀)
          ⟨⟨g, hg⟩, hgx⟩) = g from heq]
    exact hg
  · intro hext
    refine ⟨⟨⟨Order.extendFixingPoint x₀ τ, hext⟩, Order.extendFixingPoint_apply_self x₀ τ⟩, ?_⟩
    ext ⟨x, hx⟩
    change (MulAction.toPermHom (MulAction.stabilizer G x₀) (SubMulAction.ofStabilizer G x₀)
      ⟨⟨Order.extendFixingPoint x₀ τ, hext⟩, _⟩ ⟨x, hx⟩).1 = (τ ⟨x, hx⟩).1
    exact Order.extendFixingPoint_apply_ne x₀ τ hx

/-- Restrict a permutation `g : Perm S` fixing `x₀` to `{x : S // x ≠ x₀}`. -/
def restrictFixingPoint {S : Type*} (x₀ : S) (g : Perm S) (hg : g x₀ = x₀) :
    Perm {x : S // x ≠ x₀} where
  toFun x := ⟨g x.1, fun h ↦ x.2 (g.injective (h.trans hg.symm))⟩
  invFun x := ⟨g⁻¹ x.1, fun h ↦ x.2 (by simpa [hg] using congrArg g h)⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv x := Subtype.ext (g.apply_symm_apply x.1)

@[simp, grind =]
theorem restrictFixingPoint_apply {S : Type*} (x₀ : S) (g : Perm S) (hg : g x₀ = x₀)
    (x : {x : S // x ≠ x₀}) : (restrictFixingPoint x₀ g hg x).1 = g x.1 := rfl

@[simp]
theorem extendFixingPoint_restrictFixingPoint {S : Type*} (x₀ : S) (g : Perm S) (hg : g x₀ = x₀) :
    Order.extendFixingPoint x₀ (restrictFixingPoint x₀ g hg) = g := by
  ext x; by_cases hx : x = x₀ <;> simp [restrictFixingPoint, hx, hg]

theorem restrictFixingPoint_mem_stabSubgroup {S : Type*} {G : Subgroup (Perm S)} {x₀ : S}
    {g : Perm S} (hgG : g ∈ G) (hg : g x₀ = x₀) :
    restrictFixingPoint x₀ g hg ∈ stabSubgroup G x₀ :=
  mem_stabSubgroup_iff.mpr ((extendFixingPoint_restrictFixingPoint x₀ g hg).symm ▸ hgG)

theorem isMultiplyPretransitive_succ_iff_stabSubgroup {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsPretransitive G S) (x₀ : S) (n : ℕ) :
    IsMultiplyPretransitive G S (n + 1) ↔
      IsMultiplyPretransitive (stabSubgroup G x₀) {x : S // x ≠ x₀} n := by
  constructor
  · intro hn; refine ⟨fun u v ↦ ?_⟩
    let u' : Fin (n + 1) ↪ S :=
      ⟨Fin.cases x₀ (fun i ↦ (u i).1), fun a b hab ↦ by
        cases a using Fin.cases with
        | zero => cases b using Fin.cases with
          | zero => rfl
          | succ j => exact absurd hab (u j).2.symm
        | succ i => cases b using Fin.cases with
          | zero => exact absurd hab.symm (u i).2.symm
          | succ j => exact congrArg Fin.succ (u.injective (Subtype.ext hab))⟩
    let v' : Fin (n + 1) ↪ S :=
      ⟨Fin.cases x₀ (fun i ↦ (v i).1), fun a b hab ↦ by
        cases a using Fin.cases with
        | zero => cases b using Fin.cases with
          | zero => rfl
          | succ j => exact absurd hab (v j).2.symm
        | succ i => cases b using Fin.cases with
          | zero => exact absurd hab.symm (v i).2.symm
          | succ j => exact congrArg Fin.succ (v.injective (Subtype.ext hab))⟩
    obtain ⟨g_sub, hgeq⟩ := hn.exists_smul_eq u' v'
    have hg0 : g_sub.1 x₀ = x₀ := by
      have h0 : (g_sub • u') 0 = v' 0 := congrArg (fun f : Fin (n + 1) ↪ S ↦ f 0) hgeq
      change g_sub.1 (Fin.cases x₀ (fun i ↦ (u i).1) 0) = Fin.cases x₀ (fun i ↦ (v i).1) 0 at h0
      simpa using h0
    refine ⟨⟨restrictFixingPoint x₀ g_sub.1 hg0,
      restrictFixingPoint_mem_stabSubgroup g_sub.2 hg0⟩, ?_⟩
    ext i
    have hi : (g_sub • u') i.succ = v' i.succ :=
      congrArg (fun f : Fin (n + 1) ↪ S ↦ f i.succ) hgeq
    change g_sub.1 (Fin.cases x₀ (fun i ↦ (u i).1) i.succ) =
      Fin.cases x₀ (fun i ↦ (v i).1) i.succ at hi
    change g_sub.1 (u i).1 = (v i).1
    simpa using hi
  · intro hn; refine ⟨fun u v ↦ ?_⟩
    obtain ⟨⟨g₁, hg₁⟩, hg1⟩ := hG.exists_smul_eq (u 0) x₀
    obtain ⟨⟨g₂, hg₂⟩, hg2⟩ := hG.exists_smul_eq (v 0) x₀
    let u' : Fin n ↪ {x : S // x ≠ x₀} :=
      ⟨fun i ↦ ⟨g₁ (u i.succ), fun h ↦ by
        have : u i.succ = u 0 := g₁.injective (h.trans hg1.symm)
        exact Fin.succ_ne_zero i (u.injective this)⟩,
      fun i j h ↦ Fin.succ_injective n (u.injective (g₁.injective (congrArg Subtype.val h)))⟩
    let v' : Fin n ↪ {x : S // x ≠ x₀} :=
      ⟨fun i ↦ ⟨g₂ (v i.succ), fun h ↦ by
        have : v i.succ = v 0 := g₂.injective (h.trans hg2.symm)
        exact Fin.succ_ne_zero i (v.injective this)⟩,
      fun i j h ↦ Fin.succ_injective n (v.injective (g₂.injective (congrArg Subtype.val h)))⟩
    obtain ⟨⟨τ, hτ⟩, hτeq⟩ := hn.exists_smul_eq u' v'
    refine ⟨⟨g₂⁻¹ * Order.extendFixingPoint x₀ τ * g₁,
      G.mul_mem (G.mul_mem (G.inv_mem hg₂) (mem_stabSubgroup_iff.mp hτ)) hg₁⟩, ?_⟩
    ext i; cases i using Fin.cases with
    | zero =>
      change g₂⁻¹ (Order.extendFixingPoint x₀ τ (g₁ (u 0))) = v 0
      rw [show g₁ (u 0) = x₀ from hg1, Order.extendFixingPoint_apply_self]
      rw [← show g₂ (v 0) = x₀ from hg2]; exact g₂.symm_apply_apply (v 0)
    | succ j =>
      change g₂⁻¹ (Order.extendFixingPoint x₀ τ (g₁ (u j.succ))) = v j.succ
      have hj := congrArg (fun f : Fin n ↪ {x : S // x ≠ x₀} ↦ (f j).1) hτeq
      change (τ (u' j)).1 = (v' j).1 at hj
      change g₂⁻¹ (Order.extendFixingPoint x₀ τ (u' j).1) = v j.succ
      rw [Order.extendFixingPoint_apply_ne x₀ τ (u' j).2, hj]
      exact g₂.symm_apply_apply (v j.succ)

theorem infinite_ne_subtype {S : Type*} [Infinite S] (x₀ : S) : Infinite {x : S // x ≠ x₀} := by
  classical
  refine ⟨fun hfin ↦ ?_⟩
  let _inst : Fintype {x : S // x ≠ x₀} := Fintype.ofFinite _
  let f : S → Option {x : S // x ≠ x₀} := fun x ↦ if hx : x = x₀ then none else some ⟨x, hx⟩
  have hf : Function.Injective f := fun a b hab ↦ by
    dsimp [f] at hab
    by_cases ha : a = x₀ <;> by_cases hb : b = x₀
    · exact ha.trans hb.symm
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simp only [ha, hb, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hab
      exact hab
  exact @not_finite S _ (Finite.of_injective f hf)

/-- If `H₂` and `H₃` are transitive on `Fin 2` and `Fin 3`, then every Ramsey subgroup `H_m`
(`m ≥ 2`) on any subsequence of `y` is transitive on `Fin m`. -/
theorem ramsey_all_transitive_of_two_three {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) {y : ℕ ↪ S}
    {H₂ : Subgroup (Perm (Fin 2))} {H₃ : Subgroup (Perm (Fin 3))}
    (hy₂ : IsRamseyCanonical G y 2 H₂) (hy₃ : IsRamseyCanonical G y 3 H₃)
    (ht₂ : IsPretransitive H₂ (Fin 2)) (ht₃ : IsPretransitive H₃ (Fin 3))
    {m : ℕ} (hm : 2 ≤ m) {φ : ℕ ↪o ℕ} {H_m : Subgroup (Perm (Fin m))}
    (hym : IsRamseyCanonical G (φ.toEmbedding.trans y) m H_m) :
    IsPretransitive H_m (Fin m) := by
  have h2t : IsMultiplyPretransitive G S 2 := by
    rw [hy₂.isMultiplyPretransitive_iff hG, Subgroup.eq_top_iff']; intro π
    by_cases h0 : π 0 = 0
    · have h1 : π 1 = 1 := by
        have hlt := (π 1).isLt
        have hne : (π 1).val ≠ 0 := fun e ↦
          (by decide : (1 : Fin 2) ≠ 0) (π.injective (Fin.ext (e.trans (congrArg Fin.val h0).symm)))
        exact Fin.ext (by omega)
      have hπ1 : π = 1 := by ext i; fin_cases i <;> simp [h0, h1]
      exact hπ1 ▸ H₂.one_mem
    · obtain ⟨⟨σ, hσ⟩, hσ0⟩ := ht₂.exists_smul_eq (0 : Fin 2) 1
      have hσ0' : σ 0 = 1 := hσ0
      have hσ1 : σ 1 = 0 := by
        have hlt := (σ 1).isLt
        have hne : (σ 1).val ≠ 1 := fun e ↦ (by decide : (1 : Fin 2) ≠ 0)
          (σ.injective (Fin.ext (e.trans (congrArg Fin.val hσ0').symm)))
        exact Fin.ext (by omega)
      have hπ1 : π = σ := by
        refine Equiv.ext fun i ↦ ?_
        fin_cases i
        · have h' : (π 0).val = 1 := by
            have := (π 0).isLt; have : (π 0).val ≠ 0 := fun e ↦ h0 (Fin.ext e); omega
          exact Fin.ext (h'.trans (congrArg Fin.val hσ0').symm)
        · have h0' : (π 0).val = 1 := by
            have := (π 0).isLt; have : (π 0).val ≠ 0 := fun e ↦ h0 (Fin.ext e); omega
          have h1' : (π 1).val ≠ 1 := fun e ↦
            (by decide : (1 : Fin 2) ≠ 0) (π.injective (Fin.ext (e.trans h0'.symm)))
          have := (π 1).isLt
          have hv : (π 1).val = (σ 1).val := by rw [hσ1]; omega
          exact Fin.ext hv
      exact hπ1 ▸ hσ
  by_contra hnt
  rcases intransitive_ramsey_dichotomy hG hm hym hnt with hn2 | hfix
  · exact hn2 h2t
  · obtain ⟨⟨π, hπ⟩, hπ0⟩ := ht₃.exists_smul_eq (1 : Fin 3) 0
    exact absurd ((hfix (hy₃.comp φ) π hπ).symm.trans hπ0) (by decide)

/-- **Point-Stabilizer Homogeneity Transfer**: if `G` is highly homogeneous and its Ramsey
subgroups `H₂` and `H₃` are transitive, then `stabSubgroup G x₀` is highly homogeneous on
`{x : S // x ≠ x₀}` for every `x₀ : S`. -/
theorem stabSubgroup_isHighlyHomogeneous {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) {y : ℕ ↪ S}
    {H₂ : Subgroup (Perm (Fin 2))} {H₃ : Subgroup (Perm (Fin 3))}
    (hy₂ : IsRamseyCanonical G y 2 H₂) (hy₃ : IsRamseyCanonical G y 3 H₃)
    (ht₂ : IsPretransitive H₂ (Fin 2)) (ht₃ : IsPretransitive H₃ (Fin 3)) (x₀ : S) :
    IsHighlyHomogeneous (stabSubgroup G x₀) {x : S // x ≠ x₀} := by
  classical
  intro A B hAB
  rcases Nat.eq_zero_or_pos A.card with h0 | _
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (hAB.symm.trans h0)
    subst hA0 hB0; exact ⟨1, by simp⟩
  let m := A.card + 1; have hm : 2 ≤ m := by omega
  let emb : {x : S // x ≠ x₀} ↪ S := Function.Embedding.subtype _
  let A' := insert x₀ (A.map emb); let B' := insert x₀ (B.map emb)
  have hcardA' : A'.card = m := by
    rw [Finset.card_insert_of_notMem (by simp [emb]), Finset.card_map]
  have hcardB' : B'.card = m := by
    rw [Finset.card_insert_of_notMem (by simp [emb]), Finset.card_map, ← hAB]
  obtain ⟨φ, hcan⟩ := exists_ramseySubseq_le hG y m; obtain ⟨H_m, hym⟩ := hcan m (le_refl m)
  have htm := ramsey_all_transitive_of_two_three hG hy₂ hy₃ ht₂ ht₃ hm hym
  let y' := φ.toEmbedding.trans y
  let am : Fin m ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  let Ym : Finset S := (Finset.univ.map am.toEmbedding).map y'
  obtain ⟨g₁, hg₁⟩ := hG A' Ym (by simp [Ym, hcardA'])
  obtain ⟨g₂, hg₂⟩ := hG B' Ym (by simp [Ym, hcardB'])
  obtain ⟨n₁, hn₁, hi⟩ := Finset.mem_map.mp
    (hg₁ ▸ Finset.mem_map.mpr ⟨x₀, Finset.mem_insert_self _ _, rfl⟩)
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn₁
  obtain ⟨n₂, hn₂, hj⟩ := Finset.mem_map.mp
    (hg₂ ▸ Finset.mem_map.mpr ⟨x₀, Finset.mem_insert_self _ _, rfl⟩)
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hn₂
  obtain ⟨⟨π, hπH⟩, hπij⟩ := htm.exists_smul_eq i j
  have hπ_coset : π ∈ cosetPerm G y' am am := by rw [hym am am]; exact hπH
  obtain ⟨h, hhG, hhp⟩ := hπ_coset
  let g : Perm S := g₂.1⁻¹ * h * g₁.1
  have hgG : g ∈ G := G.mul_mem (G.mul_mem (G.inv_mem g₂.2) hhG) g₁.2
  have hgx₀ : g x₀ = x₀ := by
    change g₂.1⁻¹ (h (g₁.1 x₀)) = x₀
    have hi' : y' (am i) = g₁.1 x₀ := hi
    have hj' : y' (am j) = g₂.1 x₀ := hj
    rw [← hi', hhp i, show π i = j from hπij, hj']; exact g₂.1.symm_apply_apply x₀
  have hg_img : A'.map g.toEmbedding = B' := by
    have hYm : Ym.map (toPerm (⟨h, hhG⟩ : G)).toEmbedding = Ym := by
      ext z
      simp only [Ym, Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding, toPerm_apply]
      constructor
      · rintro ⟨w, ⟨n, ⟨t, rfl⟩, rfl⟩, rfl⟩
        exact ⟨am (π t), ⟨π t, rfl⟩, (hhp t).symm⟩
      · rintro ⟨n, ⟨t, rfl⟩, rfl⟩
        exact ⟨y' (am (π⁻¹ t)), ⟨am (π⁻¹ t), ⟨π⁻¹ t, rfl⟩, rfl⟩, by simpa using hhp (π⁻¹ t)⟩
    have : A'.map g.toEmbedding =
        (Ym.map (toPerm (⟨h, hhG⟩ : G)).toEmbedding).map g₂.1⁻¹.toEmbedding := by
      rw [← hg₁, Finset.map_map, Finset.map_map]; rfl
    rw [this, hYm, ← hg₂, Finset.map_map]; ext z; simp only [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      change (g₂.1⁻¹ * g₂.1) a ∈ B'
      rw [inv_mul_cancel, one_apply]; exact ha
    · intro hz; exact ⟨z, hz, show (g₂.1⁻¹ * g₂.1) z = z by rw [inv_mul_cancel, one_apply]⟩
  let τ := restrictFixingPoint x₀ g hgx₀
  refine ⟨⟨τ, restrictFixingPoint_mem_stabSubgroup hgG hgx₀⟩, ?_⟩; ext ⟨b, hb⟩
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
  constructor
  · rintro ⟨a, ha, haeq⟩
    have hga : g a.1 ∈ B' := hg_img ▸ Finset.mem_map.mpr
      ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩), rfl⟩
    rw [show g a.1 = b from by
      simpa [τ, restrictFixingPoint_apply] using congrArg Subtype.val haeq] at hga
    rcases Finset.mem_insert.mp hga with hbx | hmem
    · exact False.elim (hb hbx)
    · obtain ⟨a', ha', ha'eq⟩ := Finset.mem_map.mp hmem
      have ha'' : a' = ⟨b, hb⟩ := Subtype.ext ha'eq
      exact ha'' ▸ ha'
  · intro hbB
    have hb' : b ∈ B' := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨b, hb⟩, hbB, rfl⟩)
    rw [← hg_img, Finset.mem_map] at hb'; obtain ⟨a, haA', hga⟩ := hb'
    rcases Finset.mem_insert.mp haA' with hax | hmem
    · exact False.elim (hb (hga.symm.trans (hax ▸ hgx₀)))
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hmem; exact ⟨a', ha', Subtype.ext hga⟩

end PointStabilizer

section FiniteDegreeObstacles

/-- Shift an embedding `y : ℕ ↪ S` past `y 0` into `{x : S // x ≠ y 0}`. -/
def shiftTailEmb {S : Type*} (y : ℕ ↪ S) : ℕ ↪ {x : S // x ≠ y 0} where
  toFun n := ⟨y (n + 1), y.injective.ne (Nat.succ_ne_zero n)⟩
  inj' _ _ h := Nat.succ_inj.mp (y.injective (congrArg Subtype.val h))

@[simp]
theorem shiftTailEmb_apply {S : Type*} (y : ℕ ↪ S) (n : ℕ) :
    (shiftTailEmb y n).1 = y (n + 1) := rfl

private lemma stabilizer_ramsey_mem_iff {S : Type*} {G : Subgroup (Perm S)} {y : ℕ ↪ S} {k : ℕ}
    {H_succ : Subgroup (Perm (Fin (k + 1)))} (hy_succ : IsRamseyCanonical G y (k + 1) H_succ)
    {φ : ℕ ↪o ℕ} {H'_k : Subgroup (Perm (Fin k))}
    (hy' : IsRamseyCanonical (stabSubgroup G (y 0)) (φ.toEmbedding.trans (shiftTailEmb y)) k H'_k)
    (π : Perm (Fin k)) :
    π ∈ H'_k ↔ decomposeFin.symm (0, π) ∈ H_succ := by
  let a₀ : Fin k ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  let a_succ : Fin (k + 1) ↪o ℕ := OrderEmbedding.ofStrictMono
    (Fin.cases 0 (fun j ↦ φ j.val + 1))
    (fun i j hij ↦ by
      cases i using Fin.cases with
      | zero => cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ _ => exact Nat.succ_pos _
      | succ i' => cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j' => exact Nat.succ_lt_succ (φ.strictMono (Fin.succ_lt_succ_iff.mp hij)))
  rw [← SetLike.mem_coe, ← hy' a₀ a₀, ← SetLike.mem_coe, ← hy_succ a_succ a_succ,
    mem_cosetPerm_iff, mem_cosetPerm_iff]
  constructor
  · rintro ⟨τ, hτ, hτp⟩
    refine ⟨Order.extendFixingPoint (y 0) τ, mem_stabSubgroup_iff.mp hτ, fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      have ha0 : a_succ 0 = 0 := rfl
      have hd0 : decomposeFin.symm ((0 : Fin (k + 1)), π) 0 = 0 := by simp
      rw [hd0, ha0, Order.extendFixingPoint_apply_self]
    | succ j =>
      have haj : a_succ j.succ = φ j.val + 1 := rfl
      have hdj : decomposeFin.symm ((0 : Fin (k + 1)), π) j.succ = (π j).succ := by simp
      have hapj : a_succ (π j).succ = φ (π j).val + 1 := rfl
      have hne : y (φ j.val + 1) ≠ y 0 := y.injective.ne (Nat.succ_ne_zero _)
      rw [haj, hdj, hapj, Order.extendFixingPoint_apply_ne (y 0) τ hne]
      exact congrArg Subtype.val (hτp j)
  · rintro ⟨g, hg, hgp⟩
    have hg0 : g (y 0) = y 0 := by
      have h0 := hgp 0
      have ha0 : a_succ 0 = 0 := rfl
      have hd0 : decomposeFin.symm ((0 : Fin (k + 1)), π) 0 = 0 := by simp
      rwa [hd0, ha0] at h0
    refine ⟨restrictFixingPoint (y 0) g hg0, restrictFixingPoint_mem_stabSubgroup hg hg0,
      fun j ↦ Subtype.ext ?_⟩
    have hj := hgp j.succ
    have haj : a_succ j.succ = φ j.val + 1 := rfl
    have hdj : decomposeFin.symm ((0 : Fin (k + 1)), π) j.succ = (π j).succ := by simp
    have hapj : a_succ (π j).succ = φ (π j).val + 1 := rfl
    rw [haj, hdj, hapj] at hj
    exact hj

private lemma stabilizer_ramsey_card {S : Type*} {G : Subgroup (Perm S)} {y : ℕ ↪ S} {k : ℕ}
    {H_succ : Subgroup (Perm (Fin (k + 1)))} (hy_succ : IsRamseyCanonical G y (k + 1) H_succ)
    (ht_succ : IsPretransitive H_succ (Fin (k + 1))) {φ : ℕ ↪o ℕ} {H'_k : Subgroup (Perm (Fin k))}
    (hy' : IsRamseyCanonical (stabSubgroup G (y 0)) (φ.toEmbedding.trans (shiftTailEmb y)) k H'_k) :
    Nat.card H_succ = (k + 1) * Nat.card H'_k := by
  classical
  have hmem := stabilizer_ramsey_mem_iff hy_succ hy'
  have h_fst0 : ∀ σ : Perm (Fin (k + 1)), σ 0 = 0 → (decomposeFin σ).1 = 0 := fun σ hs ↦ by
    have heq := decomposeFin.symm_apply_apply σ
    by_contra hne
    have h0 : decomposeFin.symm ((decomposeFin σ).1, (decomposeFin σ).2) 0 = (decomposeFin σ).1 :=
      decomposeFin_symm_apply_zero _ _
    rw [heq] at h0; exact hne (hs.symm.trans h0).symm
  let e : MulAction.stabilizer H_succ (0 : Fin (k + 1)) ≃ H'_k :=
    { toFun := fun ⟨⟨σ, hσ⟩, hσ0⟩ ↦ ⟨(decomposeFin σ).2, (hmem _).mpr (by
        have h0 := h_fst0 σ hσ0
        have heq : decomposeFin.symm (0, (decomposeFin σ).2) = σ := by
          rw [← h0]; exact decomposeFin.symm_apply_apply σ
        rwa [heq])⟩
      invFun := fun ⟨π, hπ⟩ ↦ ⟨⟨decomposeFin.symm (0, π), (hmem π).mp hπ⟩, by simp⟩
      left_inv := fun ⟨⟨σ, hσ⟩, hσ0⟩ ↦ Subtype.ext (Subtype.ext (by
        have h0 := h_fst0 σ hσ0
        change decomposeFin.symm (0, (decomposeFin σ).2) = σ
        rw [← h0]; exact decomposeFin.symm_apply_apply σ))
      right_inv := fun ⟨π, hπ⟩ ↦ Subtype.ext (by simp) }
  have hcard_eq : Fintype.card (MulAction.stabilizer H_succ (0 : Fin (k + 1))) =
      Fintype.card H'_k := Fintype.card_congr e
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H_succ (0 : Fin (k + 1))
  have hcard_orb : Fintype.card (MulAction.orbit H_succ (0 : Fin (k + 1))) = k + 1 := by
    rw [Fintype.card_congr (Equiv.ofBijective
        (Subtype.val : MulAction.orbit H_succ (0 : Fin (k + 1)) → Fin (k + 1))
        ⟨Subtype.val_injective, fun i ↦
          let ⟨g, hg⟩ := ht_succ.exists_smul_eq (0 : Fin (k + 1)) i; ⟨⟨i, g, hg⟩, rfl⟩⟩),
      Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← horb, hcard_orb, hcard_eq]

private lemma perm_fin_four_card_eight_has_swap (K : Subgroup (Perm (Fin 4)))
    (hK : Nat.card K = 8) :
    ∃ i j : Fin 4, i ≠ j ∧ swap i j ∈ K := by
  classical
  have h_sq_swap : ∀ σ : Perm (Fin 4), sign σ = -1 → σ * σ = 1 →
      ∃ i j : Fin 4, i ≠ j ∧ σ = swap i j := by decide
  have h_alt_inv : ∀ τ : Perm (Fin 4), sign τ = 1 → τ ^ 4 = 1 → τ * τ = 1 := by decide
  have h_v4_card : (Finset.univ.filter (fun τ : Perm (Fin 4) ↦ sign τ = 1 ∧ τ * τ = 1)).card = 4 :=
    by decide
  have h_exists_tau : ∀ σ : Perm (Fin 4), sign σ = -1 →
      ∃ τ : Perm (Fin 4), sign τ = 1 ∧ τ * τ = 1 ∧ (σ * τ) * (σ * τ) = 1 := by decide
  have hnot_alt : ¬ K ≤ alternatingGroup (Fin 4) := fun hle ↦ by
    have hdvd : Nat.card K ∣ Nat.card (alternatingGroup (Fin 4)) :=
      Subgroup.card_dvd_of_le hle
    have halt : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 4))
      have hidx : (alternatingGroup (Fin 4)).index = 2 := by
        rw [alternatingGroup_eq_sign_ker, Subgroup.index_ker]
        have hsurj : Function.Surjective (sign : Perm (Fin 4) →* ℤˣ) := fun u ↦ by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact ⟨1, map_one _⟩
          · exact ⟨swap 0 1, sign_swap (by decide)⟩
        rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, Nat.card_eq_fintype_card]
        decide
      have h24 : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; decide
      rw [hidx, h24] at hmul; omega
    rw [hK, halt] at hdvd; omega
  obtain ⟨σ, hσK, hσnA⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_alt
  have hσ_sign : sign σ = -1 := by
    have hne : sign σ ≠ 1 := fun h ↦ hσnA (mem_alternatingGroup.mpr h)
    rcases Int.units_eq_one_or (sign σ) with h | h
    · exact absurd h hne
    · exact h
  let φ : K →* ℤˣ := sign.comp K.subtype
  have hφ_surj : Function.Surjective φ := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨⟨σ, hσK⟩, hσ_sign⟩
  have hker_idx : φ.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ_surj, Subgroup.card_top,
      Nat.card_eq_fintype_card]
    decide
  have hker_card : Nat.card φ.ker = 4 := by
    have hmul := Subgroup.card_mul_index φ.ker
    rw [hK, hker_idx] at hmul; omega
  let S_ker : Finset (Perm (Fin 4)) := Finset.univ.filter (fun τ ↦ ∃ h : τ ∈ K, ⟨τ, h⟩ ∈ φ.ker)
  let V₄ : Finset (Perm (Fin 4)) := Finset.univ.filter (fun τ ↦ sign τ = 1 ∧ τ * τ = 1)
  have hS_sub : S_ker ⊆ V₄ := fun τ hτ ↦ by
    obtain ⟨hτK, hτker⟩ := (Finset.mem_filter.mp hτ).2
    have hpow : (⟨⟨τ, hτK⟩, hτker⟩ : φ.ker) ^ (Fintype.card φ.ker) = 1 := pow_card_eq_one
    have hc : Fintype.card φ.ker = 4 := by rw [← Nat.card_eq_fintype_card, hker_card]
    rw [hc] at hpow
    have hτ4 : τ ^ 4 = 1 := by simpa using congrArg (fun x : φ.ker ↦ x.1.1) hpow
    have hτs : sign τ = 1 := hτker
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτs, h_alt_inv τ hτs hτ4⟩
  have hS_card : S_ker.card = 4 := by
    have heq : S_ker.card = Fintype.card φ.ker := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun ⟨τ, hτ⟩ ↦ ⟨⟨τ, (Finset.mem_filter.mp hτ).2.1⟩, (Finset.mem_filter.mp hτ).2.2⟩,
          fun ⟨⟨τ, hτK⟩, hτker⟩ ↦ ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτK, hτker⟩⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    rw [heq, ← Nat.card_eq_fintype_card, hker_card]
  have hS_eq : S_ker = V₄ := Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, h_v4_card])
  obtain ⟨τ, hτs, hτ2, hστ2⟩ := h_exists_tau σ hσ_sign
  have hτV : τ ∈ V₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτs, hτ2⟩
  have hτK : τ ∈ K := (Finset.mem_filter.mp (hS_eq ▸ hτV)).2.1
  have hστ_sign : sign (σ * τ) = -1 := by simp [hσ_sign, hτs]
  obtain ⟨i, j, hij, hswap⟩ := h_sq_swap (σ * τ) hστ_sign hστ2
  exact ⟨i, j, hij, hswap ▸ K.mul_mem hσK hτK⟩

private lemma subgroup_eq_top_of_two_pretransitive_of_swap {n : ℕ}
    {K : Subgroup (Perm (Fin n))} (h2t : IsMultiplyPretransitive K (Fin n) 2)
    {i j : Fin n} (hij : i ≠ j) (hswap : swap i j ∈ K) : K = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro σ₀
  have hsub : Subgroup.closure {τ : Perm (Fin n) | τ.IsSwap} ≤ K := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a, b, hab, rfl⟩
    obtain ⟨⟨σ, hσK⟩, hσi, hσj⟩ := is_two_pretransitive_iff.mp h2t hij hab
    have hσi' : σ i = a := hσi
    have hσj' : σ j = b := hσj
    have hconj : σ * swap i j * σ⁻¹ = swap a b := by
      ext x; simp only [mul_apply]
      by_cases hx1 : x = a
      · have hs : σ⁻¹ a = i := by rw [← hσi']; exact σ.symm_apply_apply i
        rw [hx1, hs, swap_apply_left, hσj', swap_apply_left]
      · by_cases hx2 : x = b
        · have hs : σ⁻¹ b = j := by rw [← hσj']; exact σ.symm_apply_apply j
          rw [hx2, hs, swap_apply_right, hσi', swap_apply_right]
        · have h1 : σ⁻¹ x ≠ i := fun h ↦ hx1
            (by rw [← hσi', ← h]; exact (σ.apply_symm_apply x).symm)
          have h2 : σ⁻¹ x ≠ j := fun h ↦ hx2
            (by rw [← hσj', ← h]; exact (σ.apply_symm_apply x).symm)
          rw [swap_apply_of_ne_of_ne h1 h2, ← mul_apply, mul_inv_cancel, one_apply,
            swap_apply_of_ne_of_ne hx1 hx2]
    exact hconj ▸ K.mul_mem (K.mul_mem hσK hswap) (K.inv_mem hσK)
  have hmem : σ₀ ∈ Subgroup.closure {τ : Perm (Fin n) | τ.IsSwap} := by
    rw [closure_isSwap]; exact Subgroup.mem_top σ₀
  exact hsub hmem

private lemma not_alternatingGroup_four_of_ramsey_five {S : Type*} {G : Subgroup (Perm S)}
    {y : ℕ ↪ S} {H₄ : Subgroup (Perm (Fin 4))} {H₅ : Subgroup (Perm (Fin 5))}
    (hy₄ : IsRamseyCanonical G y 4 H₄) (hy₅ : IsRamseyCanonical G y 5 H₅)
    (ht₅ : IsPretransitive H₅ (Fin 5)) (hA₄ : H₄ = alternatingGroup (Fin 4)) : False := by
  have hpar : ∀ σ ∈ H₅, ∀ i : Fin 5, (-1 : ℤˣ) ^ (i.val + (σ i).val) = sign σ := fun σ hσ i ↦ by
    have hdel : delPerm i σ ∈ alternatingGroup (Fin 4) := hA₄ ▸ hy₄.delPerm_mem hy₅ hσ i
    have h1 := sign_delPerm i σ
    rw [mem_alternatingGroup.mp hdel] at h1
    have hsq : sign σ * sign σ = 1 := by rcases Int.units_eq_one_or (sign σ) with h | h <;> simp [h]
    have h2 := congrArg (fun u ↦ sign σ * u) h1
    rw [← mul_assoc, hsq, one_mul, mul_one] at h2
    exact h2.symm
  have hsign1 : ∀ σ ∈ H₅, sign σ = 1 := fun σ hσ ↦ by
    rcases Int.units_eq_one_or (sign σ) with h | h
    · exact h
    · exfalso
      let evens : Finset (Fin 5) := {0, 2, 4}
      let odds : Finset (Fin 5) := {1, 3}
      have hsub : evens.map σ.toEmbedding ⊆ odds := fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        have hp := hpar σ hσ i; rw [h] at hp
        have hi_e : i.val % 2 = 0 := by
          simp only [evens, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> decide
        have hodd : (σ i).val % 2 = 1 := by
          by_contra hnot
          have hev : (i.val + (σ i).val) % 2 = 0 := by omega
          have hpow1 : (-1 : ℤˣ) ^ (i.val + (σ i).val) = 1 := by
            rw [← Nat.div_add_mod (i.val + (σ i).val) 2, hev, add_zero, pow_mul]; norm_num
          rw [hpow1] at hp; exact absurd hp (by decide)
        have hlt : (σ i).val < 5 := (σ i).isLt
        rcases (by omega : (σ i).val = 1 ∨ (σ i).val = 3) with h1 | h3
        · have h1' : σ i = 1 := Fin.ext h1
          change σ i ∈ odds; rw [h1']; simp [odds]
        · have h3' : σ i = 3 := Fin.ext h3
          change σ i ∈ odds; rw [h3']; simp [odds]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map] at hle
      have h1 : evens.card = 3 := by decide
      have h2 : odds.card = 2 := by decide
      omega
  obtain ⟨⟨σ, hσ⟩, hσ01⟩ := ht₅.exists_smul_eq (0 : Fin 5) 1
  have hp := hpar σ hσ 0
  have hσ0' : σ 0 = 1 := hσ01
  rw [hsign1 σ hσ, hσ0'] at hp
  exact absurd hp (by decide)

private lemma card_le_seventyTwo_of_alternatingGroup_five {S : Type*} {G : Subgroup (Perm S)}
    {y : ℕ ↪ S} {H₅ : Subgroup (Perm (Fin 5))} {H₆ : Subgroup (Perm (Fin 6))}
    (hy₅ : IsRamseyCanonical G y 5 H₅) (hy₆ : IsRamseyCanonical G y 6 H₆)
    (hA₅ : H₅ = alternatingGroup (Fin 5)) : Nat.card H₆ ≤ 72 := by
  classical
  have hpar : ∀ σ ∈ H₆, ∀ i : Fin 6, (-1 : ℤˣ) ^ (i.val + (σ i).val) = sign σ := fun σ hσ i ↦ by
    have hdel : delPerm i σ ∈ alternatingGroup (Fin 5) := hA₅ ▸ hy₅.delPerm_mem hy₆ hσ i
    have h1 := sign_delPerm i σ; rw [mem_alternatingGroup.mp hdel] at h1
    have hsq : sign σ * sign σ = 1 := by rcases Int.units_eq_one_or (sign σ) with h | h <;> simp [h]
    have h2 := congrArg (fun u ↦ sign σ * u) h1
    rw [← mul_assoc, hsq, one_mul, mul_one] at h2
    exact h2.symm
  have hmod : ∀ σ ∈ H₆, ∀ i : Fin 6,
      (sign σ = 1 → (σ i).val % 2 = i.val % 2) ∧
      (sign σ = -1 → (σ i).val % 2 = 1 - i.val % 2) := fun σ hσ i ↦ by
    have hp := hpar σ hσ i
    have hpow_iff : ∀ n : ℕ, ((-1 : ℤˣ) ^ n = 1 ↔ n % 2 = 0) ∧ ((-1 : ℤˣ) ^ n = -1 ↔ n % 2 = 1) :=
      fun n ↦ by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · have : (-1 : ℤˣ) ^ n = 1 := by
            rw [← Nat.div_add_mod n 2, h, add_zero, pow_mul]; norm_num
          simp [this, h]
        · have : (-1 : ℤˣ) ^ n = -1 := by
            rw [← Nat.div_add_mod n 2, h, pow_add, pow_mul]; norm_num
          simp [this, h]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · rw [hs] at hp; have := (hpow_iff _).1.mp hp; omega
    · rw [hs] at hp; have := (hpow_iff _).2.mp hp; omega
  let halfEven : H₆ → Perm (Fin 3) := fun ⟨σ, hσ⟩ ↦
    let f : Fin 3 → Fin 3 := fun k ↦ ⟨(σ ⟨2 * k.val, by omega⟩).val / 2, by omega⟩
    have hf : Function.Injective f := fun k₁ k₂ heq ↦ by
      have hdiv : (σ ⟨2 * k₁.val, by omega⟩).val / 2 = (σ ⟨2 * k₂.val, by omega⟩).val / 2 :=
        congrArg Fin.val heq
      have hm : (σ ⟨2 * k₁.val, by omega⟩).val % 2 = (σ ⟨2 * k₂.val, by omega⟩).val % 2 := by
        rcases Int.units_eq_one_or (sign σ) with hs | hs
        · have h1 := (hmod σ hσ ⟨2 * k₁.val, by omega⟩).1 hs
          have h2 := (hmod σ hσ ⟨2 * k₂.val, by omega⟩).1 hs
          dsimp at h1 h2; omega
        · have h1 := (hmod σ hσ ⟨2 * k₁.val, by omega⟩).2 hs
          have h2 := (hmod σ hσ ⟨2 * k₂.val, by omega⟩).2 hs
          dsimp at h1 h2; omega
      have hval : (σ ⟨2 * k₁.val, by omega⟩).val = (σ ⟨2 * k₂.val, by omega⟩).val := by omega
      have hfin := σ.injective (Fin.ext hval); ext; simpa using congrArg Fin.val hfin
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  let halfOdd : H₆ → Perm (Fin 3) := fun ⟨σ, hσ⟩ ↦
    let f : Fin 3 → Fin 3 := fun k ↦ ⟨(σ ⟨2 * k.val + 1, by omega⟩).val / 2, by omega⟩
    have hf : Function.Injective f := fun k₁ k₂ heq ↦ by
      have hdiv : (σ ⟨2 * k₁.val + 1, by omega⟩).val / 2 =
          (σ ⟨2 * k₂.val + 1, by omega⟩).val / 2 := congrArg Fin.val heq
      have hm : (σ ⟨2 * k₁.val + 1, by omega⟩).val % 2 =
          (σ ⟨2 * k₂.val + 1, by omega⟩).val % 2 := by
        rcases Int.units_eq_one_or (sign σ) with hs | hs
        · have h1 := (hmod σ hσ ⟨2 * k₁.val + 1, by omega⟩).1 hs
          have h2 := (hmod σ hσ ⟨2 * k₂.val + 1, by omega⟩).1 hs
          dsimp at h1 h2; omega
        · have h1 := (hmod σ hσ ⟨2 * k₁.val + 1, by omega⟩).2 hs
          have h2 := (hmod σ hσ ⟨2 * k₂.val + 1, by omega⟩).2 hs
          dsimp at h1 h2; omega
      have hval : (σ ⟨2 * k₁.val + 1, by omega⟩).val =
          (σ ⟨2 * k₂.val + 1, by omega⟩).val := by omega
      have hfin := σ.injective (Fin.ext hval); ext; simpa using congrArg Fin.val hfin
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  let enc : H₆ → Bool × Perm (Fin 3) × Perm (Fin 3) := fun x ↦
    (decide (sign x.1 = 1), halfEven x, halfOdd x)
  have henc_inj : Function.Injective enc := fun ⟨σ₁, h1⟩ ⟨σ₂, h2⟩ heq ↦ by
    have hs : sign σ₁ = sign σ₂ := by
      have hdec := congrArg Prod.fst heq
      rcases Int.units_eq_one_or (sign σ₁) with hs1 | hs1 <;>
        rcases Int.units_eq_one_or (sign σ₂) with hs2 | hs2
      · exact hs1.trans hs2.symm
      · simp [enc, hs1, hs2] at hdec
      · simp [enc, hs1, hs2] at hdec
      · exact hs1.trans hs2.symm
    have hev := congrArg (fun p ↦ p.2.1) heq
    have hod := congrArg (fun p ↦ p.2.2) heq
    apply Subtype.ext; ext i
    have hm : (σ₁ i).val % 2 = (σ₂ i).val % 2 := by
      rcases Int.units_eq_one_or (sign σ₁) with hs1 | hs1
      · rw [(hmod σ₁ h1 i).1 hs1, (hmod σ₂ h2 i).1 (hs ▸ hs1)]
      · rw [(hmod σ₁ h1 i).2 hs1, (hmod σ₂ h2 i).2 (hs ▸ hs1)]
    rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
    · let k : Fin 3 := ⟨i.val / 2, by omega⟩
      have hik : (⟨2 * k.val, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp [k]; omega)
      have hdiv := congrArg (fun π : Perm (Fin 3) ↦ (π k).val) hev
      change (σ₁ ⟨2 * k.val, by omega⟩).val / 2 = (σ₂ ⟨2 * k.val, by omega⟩).val / 2 at hdiv
      rw [hik] at hdiv
      have hs1v : (σ₁ i).val = 2 * ((σ₁ i).val / 2) + (σ₁ i).val % 2 :=
        (Nat.div_add_mod _ 2).symm
      have hs2v : (σ₂ i).val = 2 * ((σ₂ i).val / 2) + (σ₂ i).val % 2 :=
        (Nat.div_add_mod _ 2).symm
      have heqv : (σ₁ i).val = (σ₂ i).val := by rw [hs1v, hs2v, hdiv, hm]
      exact congrArg Fin.val (Fin.ext heqv)
    · let k : Fin 3 := ⟨i.val / 2, by omega⟩
      have hik : (⟨2 * k.val + 1, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp [k]; omega)
      have hdiv := congrArg (fun π : Perm (Fin 3) ↦ (π k).val) hod
      change (σ₁ ⟨2 * k.val + 1, by omega⟩).val / 2 = (σ₂ ⟨2 * k.val + 1, by omega⟩).val / 2 at hdiv
      rw [hik] at hdiv
      have hs1v : (σ₁ i).val = 2 * ((σ₁ i).val / 2) + (σ₁ i).val % 2 :=
        (Nat.div_add_mod _ 2).symm
      have hs2v : (σ₂ i).val = 2 * ((σ₂ i).val / 2) + (σ₂ i).val % 2 :=
        (Nat.div_add_mod _ 2).symm
      have heqv : (σ₁ i).val = (σ₂ i).val := by rw [hs1v, hs2v, hdiv, hm]
      exact congrArg Fin.val (Fin.ext heqv)
  have hle := Nat.card_le_card_of_injective enc henc_inj
  have h72 : Nat.card (Bool × Perm (Fin 3) × Perm (Fin 3)) = 72 := by
    rw [Nat.card_eq_fintype_card]; decide
  exact hle.trans_eq h72

/-- If `G` is highly homogeneous on `S`, `H₂, H₃` are transitive, `y` is canonical up
to size `5`, and for `x₀ = y 0` the stabilizer Ramsey subgroup `H'₃` is also transitive, then `G` is
`4`-transitive. -/
theorem isMultiplyPretransitive_four_of_stab_three {S : Type*}
    {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S) {y : ℕ ↪ S}
    {H₂ : Subgroup (Perm (Fin 2))} {H₃ : Subgroup (Perm (Fin 3))}
    {H₄ : Subgroup (Perm (Fin 4))} {H₅ : Subgroup (Perm (Fin 5))}
    (hy₂ : IsRamseyCanonical G y 2 H₂) (hy₃ : IsRamseyCanonical G y 3 H₃)
    (hy₄ : IsRamseyCanonical G y 4 H₄) (hy₅ : IsRamseyCanonical G y 5 H₅)
    (ht₂ : IsPretransitive H₂ (Fin 2)) (ht₃ : IsPretransitive H₃ (Fin 3))
    {φ : ℕ ↪o ℕ} {H'₃ : Subgroup (Perm (Fin 3))}
    (hy'₃ : IsRamseyCanonical (stabSubgroup G (y 0)) (φ.toEmbedding.trans (shiftTailEmb y)) 3 H'₃)
    (ht'₃ : IsPretransitive H'₃ (Fin 3)) :
    IsMultiplyPretransitive G S 4 := by
  classical
  have ht₄ : IsPretransitive H₄ (Fin 4) :=
    ramsey_all_transitive_of_two_three hG hy₂ hy₃ ht₂ ht₃ (by omega)
      (by simpa using hy₄.comp (OrderEmbedding.ofStrictMono id strictMono_id))
  have ht₅ : IsPretransitive H₅ (Fin 5) :=
    ramsey_all_transitive_of_two_three hG hy₂ hy₃ ht₂ ht₃ (by omega)
      (by simpa using hy₅.comp (OrderEmbedding.ofStrictMono id strictMono_id))
  have hcard4 : Nat.card H₄ = 4 * Nat.card H'₃ := stabilizer_ramsey_card hy₄ ht₄ hy'₃
  have h_tr_div3 : 3 ∣ Nat.card H'₃ := by
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H'₃ (0 : Fin 3)
    have hcard_orb : Fintype.card (MulAction.orbit H'₃ (0 : Fin 3)) = 3 := by
      rw [Fintype.card_congr (Equiv.ofBijective
          (Subtype.val : MulAction.orbit H'₃ (0 : Fin 3) → Fin 3)
          ⟨Subtype.val_injective, fun i ↦
            let ⟨g, hg⟩ := ht'₃.exists_smul_eq (0 : Fin 3) i; ⟨⟨i, g, hg⟩, rfl⟩⟩),
        Fintype.card_fin]
    rw [Nat.card_eq_fintype_card, ← horb, hcard_orb]
    exact dvd_mul_right 3 _
  have hdvd6 : Nat.card H'₃ ∣ 6 := by
    have h1 := Subgroup.card_subgroup_dvd_card H'₃
    have h6 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    rwa [h6] at h1
  have h36 : Nat.card H'₃ = 3 ∨ Nat.card H'₃ = 6 := by
    have hle : Nat.card H'₃ ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    obtain ⟨k, hk⟩ := h_tr_div3
    have hk_pos : 0 < k := by
      have : 0 < Nat.card H'₃ := Nat.card_pos; omega
    have hk_le : k ≤ 2 := by omega
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · left; simpa using hk
    · right; simpa using hk
  rw [hy₄.isMultiplyPretransitive_iff hG]
  rcases h36 with h3 | h6
  · exfalso
    have h12 : Nat.card H₄ = 12 := by omega
    have hidx4 : H₄.index = 2 := by
      have hmul := Subgroup.card_mul_index H₄
      have h24 : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; decide
      rw [h12, h24] at hmul; omega
    exact not_alternatingGroup_four_of_ramsey_five hy₄ hy₅ ht₅
      (eq_alternatingGroup_of_index_eq_two hidx4)
  · have h24 : Nat.card H₄ = 24 := by omega
    have hmul := Subgroup.card_mul_index H₄
    have htop : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; decide
    rw [h24, htop] at hmul
    rw [Subgroup.eq_top_iff']; intro σ
    have h1 : H₄ = ⊤ := Subgroup.index_eq_one.mp (by omega)
    exact h1 ▸ Subgroup.mem_top σ

/-- Every `4`-transitive highly homogeneous infinite permutation group is `5`-transitive. -/
theorem isMultiplyPretransitive_five_of_four {S : Type*} [Infinite S]
    {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S)
    (h4 : IsMultiplyPretransitive G S 4) : IsMultiplyPretransitive G S 5 := by
  classical
  have hcardS : (4 : ℕ∞) ≤ ENat.card S := by simp [ENat.card_eq_top_of_infinite]
  obtain ⟨φ₀, hcan₀⟩ := exists_ramseySubseq_le hG (Infinite.natEmbedding S) 6
  let y := φ₀.toEmbedding.trans (Infinite.natEmbedding S)
  obtain ⟨H₂, hy₂⟩ := hcan₀ 2 (by omega); obtain ⟨H₃, hy₃⟩ := hcan₀ 3 (by omega)
  obtain ⟨H₄, hy₄⟩ := hcan₀ 4 (by omega); obtain ⟨H₅, hy₅⟩ := hcan₀ 5 (by omega)
  obtain ⟨H₆, hy₆⟩ := hcan₀ 6 (by omega)
  have h2_top : H₂ = ⊤ := (hy₂.isMultiplyPretransitive_iff hG).mp
    (@isMultiplyPretransitive_of_le' _ _ _ _ _ _ h4 (by omega) hcardS)
  have h3_top : H₃ = ⊤ := (hy₃.isMultiplyPretransitive_iff hG).mp
    (@isMultiplyPretransitive_of_le' _ _ _ _ _ _ h4 (by omega) hcardS)
  have ht₂ : IsPretransitive H₂ (Fin 2) :=
    ⟨fun a b ↦ ⟨⟨swap a b, h2_top ▸ Subgroup.mem_top _⟩, by simp⟩⟩
  have ht₃ : IsPretransitive H₃ (Fin 3) :=
    ⟨fun a b ↦ ⟨⟨swap a b, h3_top ▸ Subgroup.mem_top _⟩, by simp⟩⟩
  have ht₅ : IsPretransitive H₅ (Fin 5) :=
    ramsey_all_transitive_of_two_three hG hy₂ hy₃ ht₂ ht₃ (by omega)
      (by simpa using hy₅.comp (OrderEmbedding.ofStrictMono id strictMono_id))
  have ht₆ : IsPretransitive H₆ (Fin 6) :=
    ramsey_all_transitive_of_two_three hG hy₂ hy₃ ht₂ ht₃ (by omega)
      (by simpa using hy₆.comp (OrderEmbedding.ofStrictMono id strictMono_id))
  let x₀ := y 0; let G₁ := stabSubgroup G x₀
  have hinf₁ : Infinite {x : S // x ≠ x₀} := infinite_ne_subtype x₀
  have hcard₁ : (3 : ℕ∞) ≤ ENat.card {x : S // x ≠ x₀} := by simp [ENat.card_eq_top_of_infinite]
  have hG₁_hh : IsHighlyHomogeneous G₁ {x : S // x ≠ x₀} :=
    stabSubgroup_isHighlyHomogeneous hG hy₂ hy₃ ht₂ ht₃ x₀
  have hG₁_3 : IsMultiplyPretransitive G₁ {x : S // x ≠ x₀} 3 :=
    (isMultiplyPretransitive_succ_iff_stabSubgroup hG.isPretransitive x₀ 3).mp h4
  obtain ⟨φ₁, hcan₁⟩ := exists_ramseySubseq_le hG₁_hh (shiftTailEmb y) 5
  let y₁ := φ₁.toEmbedding.trans (shiftTailEmb y)
  obtain ⟨H'₂, hy'₂⟩ := hcan₁ 2 (by omega); obtain ⟨H'₃, hy'₃⟩ := hcan₁ 3 (by omega)
  obtain ⟨H'₄, hy'₄⟩ := hcan₁ 4 (by omega); obtain ⟨H'₅, hy'₅⟩ := hcan₁ 5 (by omega)
  have h'2_top : H'₂ = ⊤ := (hy'₂.isMultiplyPretransitive_iff hG₁_hh).mp
    (@isMultiplyPretransitive_of_le' _ _ _ _ _ _ hG₁_3 (by omega) hcard₁)
  have h'3_top : H'₃ = ⊤ := (hy'₃.isMultiplyPretransitive_iff hG₁_hh).mp hG₁_3
  have ht'₂ : IsPretransitive H'₂ (Fin 2) :=
    ⟨fun a b ↦ ⟨⟨swap a b, h'2_top ▸ Subgroup.mem_top _⟩, by simp⟩⟩
  have ht'₃ : IsPretransitive H'₃ (Fin 3) :=
    ⟨fun a b ↦ ⟨⟨swap a b, h'3_top ▸ Subgroup.mem_top _⟩, by simp⟩⟩
  have ht'₄ : IsPretransitive H'₄ (Fin 4) :=
    ramsey_all_transitive_of_two_three hG₁_hh hy'₂ hy'₃ ht'₂ ht'₃ (by omega)
      (by simpa using hy'₄.comp (OrderEmbedding.ofStrictMono id strictMono_id))
  have ht'₅ : IsPretransitive H'₅ (Fin 5) :=
    ramsey_all_transitive_of_two_three hG₁_hh hy'₂ hy'₃ ht'₂ ht'₃ (by omega)
      (by simpa using hy'₅.comp (OrderEmbedding.ofStrictMono id strictMono_id))
  let x₁ := y₁ 0; let G₂ := stabSubgroup G₁ x₁
  have hG₂_hh : IsHighlyHomogeneous G₂ _ :=
    stabSubgroup_isHighlyHomogeneous hG₁_hh hy'₂ hy'₃ ht'₂ ht'₃ x₁
  have hG₂_2 : IsMultiplyPretransitive G₂ _ 2 :=
    (isMultiplyPretransitive_succ_iff_stabSubgroup hG₁_hh.isPretransitive x₁ 2).mp hG₁_3
  obtain ⟨φ₂, hcan₂⟩ := exists_ramseySubseq_le hG₂_hh (shiftTailEmb y₁) 4
  obtain ⟨H''₂, hy''₂⟩ := hcan₂ 2 (by omega); obtain ⟨H''₃, hy''₃⟩ := hcan₂ 3 (by omega)
  obtain ⟨H''₄, hy''₄⟩ := hcan₂ 4 (by omega)
  have h''2_top : H''₂ = ⊤ := (hy''₂.isMultiplyPretransitive_iff hG₂_hh).mp hG₂_2
  have hcard5 : Nat.card H₅ = 5 * Nat.card H'₄ := stabilizer_ramsey_card hy₅ ht₅ hy'₄
  have hcard6 : Nat.card H₆ = 6 * Nat.card H'₅ := stabilizer_ramsey_card hy₆ ht₆ hy'₅
  have hcard4' : Nat.card H'₄ = 4 * Nat.card H''₃ := stabilizer_ramsey_card hy'₄ ht'₄ hy''₃
  have hcard5' : Nat.card H'₅ = 5 * Nat.card H''₄ := stabilizer_ramsey_card hy'₅ ht'₅ hy''₄
  have hdvd : Nat.card H''₃ ∣ 6 := by
    have h1 := Subgroup.card_subgroup_dvd_card H''₃
    have h6 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    rwa [h6] at h1
  have hpos : 0 < Nat.card H''₃ := Nat.card_pos
  have hcases : Nat.card H''₃ = 1 ∨ Nat.card H''₃ = 2 ∨ Nat.card H''₃ = 3 ∨ Nat.card H''₃ = 6 := by
    rcases hdvd with ⟨q, hq⟩
    have hq_le : q ≤ 6 := Nat.le_of_dvd (by decide) ⟨Nat.card H''₃, by rw [hq, mul_comm]⟩
    interval_cases q <;> omega
  rw [hy₅.isMultiplyPretransitive_iff hG]
  rcases hcases with h1 | h2 | h3 | h6
  · exfalso
    have hbot : H''₃ = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]; intro π hπ
      have hcard_le : Fintype.card H''₃ = 1 := by rw [← Nat.card_eq_fintype_card, h1]
      have hsub : Subsingleton H''₃ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨π, hπ⟩ 1)
    let A : Finset (Fin 3) := {2}
    have h0A : (⟨0, by decide⟩ : Fin 3) ∉ A := by simp [A]
    have hA_inv : ∀ π ∈ H''₃, ∀ i ∈ A, π i ∈ A := fun π hπ i hi ↦ by
      rw [hbot] at hπ; rw [Subgroup.mem_bot.mp hπ]; simpa using hi
    exact (weightZero_embed_dichotomy hG₂_hh (by omega) hy''₃ ⟨2, Finset.mem_singleton_self _⟩
      h0A hA_inv).1 (by simp) hG₂_2
  · exfalso
    have h8 : Nat.card H'₄ = 8 := by omega
    obtain ⟨i, j, hij, hsw⟩ := perm_fin_four_card_eight_has_swap H'₄ h8
    have hsw5 : swap i.succ j.succ ∈ H₅ := by
      have hmem := (stabilizer_ramsey_mem_iff hy₅ hy'₄ (swap i j)).mp hsw
      have heq : decomposeFin.symm (0, swap i j) = swap i.succ j.succ := by
        ext k; cases k using Fin.cases with
        | zero => simp [swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
        | succ k' => simp [Fin.succ_inj, swap_apply_def]; split_ifs <;> rfl
      rwa [heq] at hmem
    have h5_2t : IsMultiplyPretransitive H₅ (Fin 5) 2 := by
      rw [is_two_pretransitive_iff]; intro a b c d hab hcd
      have h1_4 : ∀ u v : Fin 5, u ≠ v → ∃ σ ∈ H₅, σ 0 = u ∧ σ 1 = v := fun u v huv ↦ by
        obtain ⟨⟨τ₁, hτ₁⟩, hτ1⟩ := ht₅.exists_smul_eq (0 : Fin 5) u
        have hτ1' : τ₁ 0 = u := hτ1
        have hne0 : τ₁⁻¹ v ≠ 0 := fun h ↦ huv (by
          have := congrArg τ₁ h; simpa [hτ1'] using this.symm)
        let w : Fin 4 := (finSuccAboveEquiv (0 : Fin 5)).symm ⟨τ₁⁻¹ v, hne0⟩
        obtain ⟨⟨τ₂, hτ₂⟩, hτ2⟩ := ht'₄.exists_smul_eq (0 : Fin 4) w
        have hτ2'' : τ₂ 0 = w := hτ2
        have hτ2' : decomposeFin.symm (0, τ₂) ∈ H₅ := (stabilizer_ramsey_mem_iff hy₅ hy'₄ τ₂).mp hτ₂
        refine ⟨τ₁ * decomposeFin.symm (0, τ₂), H₅.mul_mem hτ₁ hτ2', ?_, ?_⟩
        · change τ₁ (decomposeFin.symm (0, τ₂) 0) = u; simpa using hτ1'
        · change τ₁ (decomposeFin.symm (0, τ₂) 1) = v
          have h0w : decomposeFin.symm (0, τ₂) (Fin.succ (0 : Fin 4)) = Fin.succ w := by
            simp [hτ2'']
          have h1s : (1 : Fin 5) = Fin.succ (0 : Fin 4) := rfl
          rw [h1s, h0w]
          have hwv : (Fin.succ w : Fin 5) = τ₁⁻¹ v :=
            congrArg Subtype.val ((finSuccAboveEquiv (0 : Fin 5)).apply_symm_apply ⟨τ₁⁻¹ v, hne0⟩)
          rw [hwv]; exact τ₁.apply_symm_apply v
      obtain ⟨σ₁, hσ₁, hσ10, hσ11⟩ := h1_4 a b hab
      obtain ⟨σ₂, hσ₂, hσ20, hσ21⟩ := h1_4 c d hcd
      refine ⟨⟨σ₂ * σ₁⁻¹, H₅.mul_mem hσ₂ (H₅.inv_mem hσ₁)⟩, ?_, ?_⟩
      · change σ₂ (σ₁⁻¹ a) = c
        have h0 : σ₁⁻¹ a = 0 := by rw [← hσ10]; exact σ₁.symm_apply_apply 0
        rw [h0]; exact hσ20
      · change σ₂ (σ₁⁻¹ b) = d
        have h1 : σ₁⁻¹ b = 1 := by rw [← hσ11]; exact σ₁.symm_apply_apply 1
        rw [h1]; exact hσ21
    have h5_top :=
      subgroup_eq_top_of_two_pretransitive_of_swap h5_2t ((Fin.succ_injective 4).ne hij) hsw5
    have h120 : Nat.card H₅ = 120 := by
      rw [h5_top, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      norm_num [Nat.factorial]
    omega
  · exfalso
    have h12 : Nat.card H'₄ = 12 := by omega
    have h60 : Nat.card H₅ = 60 := by omega
    have hidx5 : H₅.index = 2 := by
      have hmul := Subgroup.card_mul_index H₅
      have h120 : Nat.card (Perm (Fin 5)) = 120 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        norm_num [Nat.factorial]
      rw [h60, h120] at hmul; omega
    have hA₅ : H₅ = alternatingGroup (Fin 5) := eq_alternatingGroup_of_index_eq_two hidx5
    have ht''₂ : IsPretransitive H''₂ (Fin 2) :=
      ⟨fun a b ↦ ⟨⟨swap a b, h''2_top ▸ Subgroup.mem_top _⟩, by simp⟩⟩
    have ht''₃ : IsPretransitive H''₃ (Fin 3) := by
      have hidx3 : H''₃.index = 2 := by
        have hmul := Subgroup.card_mul_index H''₃
        have h6 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
        rw [h3, h6] at hmul; omega
      have hA3 : H''₃ = alternatingGroup (Fin 3) := eq_alternatingGroup_of_index_eq_two hidx3
      rw [hA3]; refine ⟨fun a b ↦ ?_⟩
      have h_alt3_tr : ∀ a b : Fin 3, ∃ σ : Perm (Fin 3), sign σ = 1 ∧ σ a = b := by decide
      obtain ⟨σ, hσ1, hσab⟩ := h_alt3_tr a b
      exact ⟨⟨σ, mem_alternatingGroup.mpr hσ1⟩, hσab⟩
    have ht''₄ : IsPretransitive H''₄ (Fin 4) :=
      ramsey_all_transitive_of_two_three hG₂_hh hy''₂ hy''₃ ht''₂ ht''₃ (by omega)
        (by simpa using hy''₄.comp (OrderEmbedding.ofStrictMono id strictMono_id))
    have h4_ge : 4 ≤ Nat.card H''₄ := by
      have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H''₄ (0 : Fin 4)
      have hcard_orb : Fintype.card (MulAction.orbit H''₄ (0 : Fin 4)) = 4 := by
        rw [Fintype.card_congr (Equiv.ofBijective
            (Subtype.val : MulAction.orbit H''₄ (0 : Fin 4) → Fin 4)
            ⟨Subtype.val_injective, fun i ↦
              let ⟨g, hg⟩ := ht''₄.exists_smul_eq (0 : Fin 4) i; ⟨⟨i, g, hg⟩, rfl⟩⟩),
          Fintype.card_fin]
      rw [Nat.card_eq_fintype_card, ← horb, hcard_orb]
      exact Nat.le_mul_of_pos_right 4 Fintype.card_pos
    have hle72 := card_le_seventyTwo_of_alternatingGroup_five hy₅ hy₆ hA₅
    have hmul' : Nat.card H₆ = 6 * (5 * Nat.card H''₄) := by rw [hcard6, hcard5']
    omega
  · have h120 : Nat.card H₅ = 120 := by omega
    have hmul := Subgroup.card_mul_index H₅
    have htop : Nat.card (Perm (Fin 5)) = 120 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      norm_num [Nat.factorial]
    rw [h120, htop] at hmul
    rw [Subgroup.eq_top_iff']; intro σ
    have h1 : H₅ = ⊤ := Subgroup.index_eq_one.mp (by omega)
    exact h1 ▸ Subgroup.mem_top σ

private lemma isMultiplyPretransitive_add_four :
    ∀ k : ℕ, ∀ {T : Type*} [Infinite T] {K : Subgroup (Perm T)},
      IsHighlyHomogeneous K T → IsMultiplyPretransitive K T 4 →
      IsMultiplyPretransitive K T (k + 4)
  | 0, _, _, _, _, hK4 => hK4
  | 1, _, _, _, hK, hK4 => isMultiplyPretransitive_five_of_four hK hK4
  | n + 2, T, _, K, hK, hK4 => by
    have hK5 := isMultiplyPretransitive_five_of_four hK hK4
    obtain ⟨x₀⟩ := (inferInstance : Nonempty T)
    have hinfT : Infinite {x : T // x ≠ x₀} := infinite_ne_subtype x₀
    have hcardT : (4 : ℕ∞) ≤ ENat.card T := by simp [ENat.card_eq_top_of_infinite]
    obtain ⟨φ, hcan⟩ := exists_ramseySubseq_le hK (Infinite.natEmbedding T) 3
    obtain ⟨H₂, hy₂⟩ := hcan 2 (by omega); obtain ⟨H₃, hy₃⟩ := hcan 3 (by omega)
    have h2_top : H₂ = ⊤ := (hy₂.isMultiplyPretransitive_iff hK).mp
      (@isMultiplyPretransitive_of_le' _ _ _ _ _ _ hK4 (by omega) hcardT)
    have h3_top : H₃ = ⊤ := (hy₃.isMultiplyPretransitive_iff hK).mp
      (@isMultiplyPretransitive_of_le' _ _ _ _ _ _ hK4 (by omega) hcardT)
    have ht₂ : IsPretransitive H₂ (Fin 2) :=
      ⟨fun a b ↦ ⟨⟨swap a b, h2_top ▸ Subgroup.mem_top _⟩, by simp⟩⟩
    have ht₃ : IsPretransitive H₃ (Fin 3) :=
      ⟨fun a b ↦ ⟨⟨swap a b, h3_top ▸ Subgroup.mem_top _⟩, by simp⟩⟩
    have hstab_hh := stabSubgroup_isHighlyHomogeneous hK hy₂ hy₃ ht₂ ht₃ x₀
    have hstab_4 : IsMultiplyPretransitive (stabSubgroup K x₀) {x : T // x ≠ x₀} 4 :=
      (isMultiplyPretransitive_succ_iff_stabSubgroup hK.isPretransitive x₀ 4).mp hK5
    have hstab_n5 := isMultiplyPretransitive_add_four (n + 1) hstab_hh hstab_4
    exact (isMultiplyPretransitive_succ_iff_stabSubgroup hK.isPretransitive x₀ (n + 1 + 4)).mpr
      hstab_n5

/-- Every `4`-transitive highly homogeneous infinite permutation group is highly transitive. -/
theorem isHighlyTransitive_of_four_pretransitive {S : Type*} [Infinite S]
    {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S)
    (h4 : IsMultiplyPretransitive G S 4) : PaperLib.MulAction.IsHighlyTransitive G S := by
  refine ⟨fun n ↦ ?_⟩
  have hcardS : (4 : ℕ∞) ≤ ENat.card S := by simp [ENat.card_eq_top_of_infinite]
  by_cases hn : n ≤ 4
  · exact @isMultiplyPretransitive_of_le' _ _ _ _ _ _ h4 hn hcardS
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    rw [add_comm]; exact isMultiplyPretransitive_add_four k hG h4

/-- If `G` is highly homogeneous, `2`-transitive, and preserves `Order.linearBetweenness` of `lo`,
then its orientation-preserving subgroup `G ⊓ Aut(S, lo)` is also highly homogeneous on `S`. -/
theorem orderAut_inf_isHighlyHomogeneous_of_betweennessAut {S : Type*} [Infinite S]
    {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S) (h2t : IsMultiplyPretransitive G S 2)
    (lo : LinearOrder S)
    (hG_le : G ≤ Order.betweennessAutSubgroup (@Order.linearBetweenness S lo)) :
    IsHighlyHomogeneous ↥(G ⊓ @Order.orderAutSubgroup S lo) S := by
  classical
  intro A B hAB
  rcases lt_or_ge A.card 2 with hlt | hm2
  · rcases (by omega : A.card = 0 ∨ A.card = 1) with h0 | h1
    · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (hAB.symm.trans h0)
      subst hA0 hB0; exact ⟨1, by simp⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hAB.symm.trans h1)
      obtain ⟨y₂, _, _, hy₂_mono, _, _⟩ :=
        exists_rev_on_monotone_ramsey hG h2t lo hG_le 3 (by omega)
      have hgt : ∀ x : S, ∃ w : S, lo.lt x w := fun x ↦ by
        obtain ⟨⟨g, hg⟩, hgx⟩ := hG.isPretransitive.exists_smul_eq (y₂ 1) x
        rcases (@Order.mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti S lo g).mp
            (hG_le hg) with hsm | hsa <;> rcases hy₂_mono with hup | hdn
        · exact ⟨g (y₂ 2), (show g (y₂ 1) = x from hgx) ▸ hsm (hup 1 2 (by decide))⟩
        · exact ⟨g (y₂ 0), (show g (y₂ 1) = x from hgx) ▸ hsm (hdn 0 1 (by decide))⟩
        · exact ⟨g (y₂ 0), (show g (y₂ 1) = x from hgx) ▸ hsa (hup 0 1 (by decide))⟩
        · exact ⟨g (y₂ 2), (show g (y₂ 1) = x from hgx) ▸ hsa (hdn 1 2 (by decide))⟩
      obtain ⟨c, hac⟩ := hgt a; obtain ⟨d, hbd⟩ := hgt b
      have hac_ne : a ≠ c := fun h ↦ @lt_irrefl S lo.toPreorder a (by rw [← h] at hac; exact hac)
      have hbd_ne : b ≠ d := fun h ↦ @lt_irrefl S lo.toPreorder b (by rw [← h] at hbd; exact hbd)
      obtain ⟨⟨g, hg⟩, hga, hgc⟩ := is_two_pretransitive_iff.mp h2t hac_ne hbd_ne
      have hsm : @StrictMono S S lo.toPreorder lo.toPreorder g := by
        rcases (@Order.mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti S lo g).mp
            (hG_le hg) with h | h
        · exact h
        · exfalso
          exact @lt_asymm S lo.toPreorder _ _
            (show lo.lt (g a) (g c) by rw [show g a = b from hga, show g c = d from hgc]; exact hbd)
            (h hac)
      refine ⟨⟨g, hg, (@Order.mem_orderAutSubgroup_iff_strictMono S lo g).mpr hsm⟩, ?_⟩
      ext z
      simp only [Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding, toPerm_apply,
        exists_eq_left]
      exact show g a = z ↔ z = b by rw [show g a = b from hga]; exact eq_comm
  · obtain ⟨y₂, H'_m, hy₂, hy₂_mono, hrev_mem, _⟩ :=
      exists_rev_on_monotone_ramsey hG h2t lo hG_le A.card hm2
    let am : Fin A.card ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
    let Ym : Finset S := (Finset.univ.map am.toEmbedding).map y₂
    obtain ⟨⟨g, hg⟩, hge⟩ := hG A B hAB
    rcases (@Order.mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti S lo g).mp
        (hG_le hg) with hsm | hsa
    · exact ⟨⟨g, hg, (@Order.mem_orderAutSubgroup_iff_strictMono S lo g).mpr hsm⟩, hge⟩
    · obtain ⟨⟨g₀, hg₀⟩, hg₀e⟩ := hG A Ym (by simp [Ym])
      have hrev_c : revPermFin A.card ∈ cosetPerm G y₂ am am := by rw [hy₂ am am]; exact hrev_mem
      obtain ⟨k, hkG, hkp⟩ := hrev_c
      have hk_anti : @StrictAnti S S lo.toPreorder lo.toPreorder k := by
        rcases (@Order.mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti S lo k).mp
            (hG_le hkG) with hsmk | hsak
        · exfalso
          have h0 : k (y₂ 0) = y₂ (A.card - 1) := by
            have := hkp ⟨0, by omega⟩
            simpa [am, revPermFin_zero (show 0 < A.card by omega)] using this
          have h1 : k (y₂ (A.card - 1)) = y₂ 0 := by
            have := hkp ⟨A.card - 1, by omega⟩
            simpa [am, revPermFin_last (show 0 < A.card by omega)] using this
          rcases hy₂_mono with hup | hdn
          · have hlt := hup 0 (A.card - 1) (by omega)
            have hlt' := hsmk hlt
            rw [h0, h1] at hlt'
            exact @lt_asymm S lo.toPreorder _ _ hlt hlt'
          · have hlt := hdn 0 (A.card - 1) (by omega)
            have hlt' := hsmk hlt
            rw [h0, h1] at hlt'
            exact @lt_asymm S lo.toPreorder _ _ hlt hlt'
        · exact hsak
      have hk_Ym : Ym.map (toPerm (⟨k, hkG⟩ : G)).toEmbedding = Ym := by
        ext z; simp only [Ym, Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
          toPerm_apply]
        constructor
        · rintro ⟨w, ⟨n, ⟨i, rfl⟩, rfl⟩, rfl⟩
          exact ⟨am (revPermFin A.card i), ⟨revPermFin A.card i, rfl⟩, (hkp i).symm⟩
        · rintro ⟨n, ⟨i, rfl⟩, rfl⟩
          refine ⟨y₂ (am (revPermFin A.card i)),
            ⟨am (revPermFin A.card i), ⟨revPermFin A.card i, rfl⟩, rfl⟩, ?_⟩
          have h := hkp (revPermFin A.card i)
          have heq : revPermFin A.card (revPermFin A.card i) = i := (revPermFin A.card).left_inv i
          simpa [heq] using h
      let ρ := g₀⁻¹ * k * g₀
      have hρG : ρ ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hg₀) hkG) hg₀
      have hρ_anti : @StrictAnti S S lo.toPreorder lo.toPreorder ρ := by
        rcases (@Order.mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti S lo g₀).mp
            (hG_le hg₀) with hsm0 | hsa0
        · have hinv : @StrictMono S S lo.toPreorder lo.toPreorder (g₀⁻¹ : Perm S) :=
            fun u v huv ↦ by
            by_contra hle
            rcases @lt_trichotomy S lo (g₀⁻¹ u) (g₀⁻¹ v) with h | he | h
            · exact hle h
            · have he' : u = v := by simpa using congrArg g₀ he
              exact @lt_irrefl S lo.toPreorder u (he' ▸ huv)
            · exact @lt_asymm S lo.toPreorder _ _ huv (by simpa using hsm0 h)
          intro u v huv; exact hinv (hk_anti (hsm0 huv))
        · have hinv : @StrictAnti S S lo.toPreorder lo.toPreorder (g₀⁻¹ : Perm S) :=
            fun u v huv ↦ by
            by_contra hle
            rcases @lt_trichotomy S lo (g₀⁻¹ v) (g₀⁻¹ u) with h | he | h
            · exact hle h
            · have he' : v = u := by simpa using congrArg g₀ he
              exact @lt_irrefl S lo.toPreorder u (he'.symm ▸ huv)
            · exact @lt_asymm S lo.toPreorder _ _ huv (by simpa using hsa0 h)
          intro u v huv; exact hinv (hk_anti (hsa0 huv))
      have hρ_A : A.map (toPerm (⟨ρ, hρG⟩ : G)).toEmbedding = A := by
        have : A.map (toPerm (⟨ρ, hρG⟩ : G)).toEmbedding =
            (Ym.map (toPerm (⟨k, hkG⟩ : G)).toEmbedding).map g₀⁻¹.toEmbedding := by
          rw [← hg₀e, Finset.map_map, Finset.map_map]; congr 1
        rw [this, hk_Ym, ← hg₀e, Finset.map_map]; ext z; simp only [Finset.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          change (g₀⁻¹ * g₀) a ∈ A
          rw [inv_mul_cancel, one_apply]; exact ha
        · intro hz; exact ⟨z, hz, show (g₀⁻¹ * g₀) z = z by rw [inv_mul_cancel, one_apply]⟩
      have hgρ_sm : @StrictMono S S lo.toPreorder lo.toPreorder (g * ρ) :=
        fun u v huv ↦ hsa (hρ_anti huv)
      refine ⟨⟨g * ρ, G.mul_mem hg hρG,
        (@Order.mem_orderAutSubgroup_iff_strictMono S lo _).mpr hgρ_sm⟩, ?_⟩
      have : A.map (toPerm (⟨g * ρ, G.mul_mem hg hρG,
          (@Order.mem_orderAutSubgroup_iff_strictMono S lo _).mpr hgρ_sm⟩ :
          ↥(G ⊓ @Order.orderAutSubgroup S lo))).toEmbedding =
          (A.map (toPerm (⟨ρ, hρG⟩ : G)).toEmbedding).map
            (toPerm (⟨g, hg⟩ : G)).toEmbedding := by
        rw [Finset.map_map]; congr 1
      rw [this, hρ_A]; exact hge

end FiniteDegreeObstacles

end Equiv.Perm
