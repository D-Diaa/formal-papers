module

public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Basic
public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.ExtendedDihedral
public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.ExtendedDihedralBlocks
public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.ExtendedDihedralThree

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Sylow

/-!
# DCI-Group Classification for Extended Dihedral Groups of Order `4p`

Unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
for every odd prime `p`, `ExtendedDihedralGroup p` of order `4 * p` is a DCI-group
(`ExtendedDihedralGroup.isDCIGroup_of_prime`) and hence a CI-group
(`ExtendedDihedralGroup.isCIGroup_of_prime`), combining `ExtendedDihedralGroup.isDCIGroup_three`
(`p = 3`) with Babai's regular subgroup conjugacy criterion
(`Group.isDCIGroup_of_forall_conj_in_cayleyAutSubgroup`) and Sylow `p`- and `2`-subgroup analysis
for odd primes `p ≥ 5`.

## Main declarations
- `ExtendedDihedralGroup.isDCIGroup_of_prime`, `ExtendedDihedralGroup.isCIGroup_of_prime`
-/

@[expose] public section

namespace ExtendedDihedralGroup

section ExtendedDihedralPrimeGeFive

open scoped Nat Pointwise

private lemma zmod4_par_symm (x y : ZMod 4) (h : (x = 0 ∨ x = 2) ↔ ¬(y = 0 ∨ y = 2)) :
    (y = 0 ∨ y = 2) ↔ ¬(x = 0 ∨ x = 2) := by revert x y; decide

private lemma zmod4_odd_iff_of_not_par (x y : ZMod 4) (h : ¬((x = 0 ∨ x = 2) ↔ ¬(y = 0 ∨ y = 2))) :
    (x = 1 ∨ x = 3) ↔ (y = 1 ∨ y = 3) := by revert x y; decide

private lemma zmod4_sub_even_of_not_par (x y : ZMod 4) (h : ¬((x = 0 ∨ x = 2) ↔ ¬(y = 0 ∨ y = 2))) :
    y - x = 0 ∨ y - x = 2 := by revert x y; decide

private lemma zmod4_sub_eq_two_of_ne_of_not_par (x y : ZMod 4) (hne : x ≠ y)
    (h : ¬((x = 0 ∨ x = 2) ↔ ¬(y = 0 ∨ y = 2))) : x - y = 2 := by revert x y; decide

private lemma signAct_mul {m : ℕ} (j : ZMod 4) (x y : ZMod m) :
    signAct j (x * y) = signAct j x * y := by
  by_cases h : j = 0 ∨ j = 2 <;> simp [signAct_def, h, neg_mul]

private lemma exists_conj_zpowers_a {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : Set (ExtendedDihedralGroup p)} {x₂' y₂' : Equiv.Perm (ExtendedDihedralGroup p)}
    (hx₂'A : x₂' ∈ Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S)
    (hy₂'A : y₂' ∈ Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S)
    {c₂ : ZMod 4 → ZMod p} (hc₂_block : blockHom p (Multiplicative.ofAdd c₂) = x₂')
    (hcj_ne : ∀ j : ZMod 4, c₂ j ≠ 0) {π₂ : Equiv.Perm (ZMod 4)}
    (hπ₂_four : π₂ ^ 4 = 1) (hπ₂_two : π₂ ^ 2 ≠ 1)
    (hπ₂_pow : ∀ (m : ℕ) (j : ZMod 4), ((y₂' ^ m) ⟨0, j⟩).stepExp = (π₂ ^ m) j)
    (hy₂'_affine : ∀ (i : ZMod p) (j : ZMod 4),
      y₂' ⟨i, j⟩ = ⟨(y₂' ⟨0, j⟩).rotExp - c₂ (π₂ j) * (c₂ j)⁻¹ * i, π₂ j⟩) :
    ∃ ψ₁ : Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S,
      ψ₁.1 * x₂' * ψ₁.1⁻¹ ∈ Subgroup.zpowers (Equiv.mulLeft (a p)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  let G := ExtendedDihedralGroup p; let A := Digraph.cayleyAutSubgroup G S
  let x₁ : Equiv.Perm G := Equiv.mulLeft (a p); let y₁ : Equiv.Perm G := Equiv.mulLeft (b p)
  have hy₁A : y₁ ∈ A := Group.leftMulSubgroup_le_cayleyAutSubgroup G S ⟨b p, rfl⟩
  let P₁ : Subgroup (Equiv.Perm G) := Subgroup.zpowers x₁
  let α : ZMod p := c₂ 0; have hα : α ≠ 0 := hcj_ne 0
  choose m_j hm_j using perm_zmod4_surj_zero π₂ hπ₂_four hπ₂_two
  let u_j (j : ZMod 4) : ZMod p := ((-1 : ZMod p) ^ (m_j j).val) * c₂ j * α⁻¹
  have hu_ne (j : ZMod 4) : u_j j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hcj_ne j))
      (inv_ne_zero hα)
  have hsu_ne (j : ZMod 4) : signAct j (u_j j) ≠ 0 := by
    by_cases h : j = 0 ∨ j = 2 <;> simp [signAct_def, h, hu_ne j]
  have hy₂'_pow_aff (m : ℕ) (i : ZMod p) :
      (y₂' ^ m) ⟨i, 0⟩ = ⟨((y₂' ^ m) ⟨0, 0⟩).rotExp +
        ((-1 : ZMod p) ^ m) * c₂ ((π₂ ^ m) 0) * α⁻¹ * i, (π₂ ^ m) 0⟩ := by
    induction m with
    | zero =>
      ext
      · simp [α, mul_inv_cancel₀ hα]
      · rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hy₂'_affine]
      have h0m : (y₂' ^ m) ⟨0, 0⟩ = ⟨((y₂' ^ m) ⟨0, 0⟩).rotExp, (π₂ ^ m) 0⟩ :=
        ExtendedDihedralGroup.ext rfl (hπ₂_pow m 0)
      ext
      · simp only [pow_succ', sub_eq_add_neg]
        have hmain : (y₂' ⟨0, (π₂ ^ m) 0⟩).rotExp +
              -(c₂ (π₂ ((π₂ ^ m) 0)) * (c₂ ((π₂ ^ m) 0))⁻¹ *
                (((y₂' ^ m) ⟨0, 0⟩).rotExp + (-1) ^ m * c₂ ((π₂ ^ m) 0) * α⁻¹ * i)) =
            (y₂' ⟨((y₂' ^ m) ⟨0, 0⟩).rotExp, (π₂ ^ m) 0⟩).rotExp +
              ((-1 : ZMod p) ^ m * -1) * c₂ (π₂ ((π₂ ^ m) 0)) * α⁻¹ * i := by
          conv_rhs => rw [hy₂'_affine]
          simp only [sub_eq_add_neg]
          calc _ = (y₂' ⟨0, (π₂ ^ m) 0⟩).rotExp +
                -(c₂ (π₂ ((π₂ ^ m) 0)) * (c₂ ((π₂ ^ m) 0))⁻¹ * ((y₂' ^ m) ⟨0, 0⟩).rotExp) +
                ((-1 : ZMod p) ^ m * -1) * c₂ (π₂ ((π₂ ^ m) 0)) *
                  ((c₂ ((π₂ ^ m) 0))⁻¹ * c₂ ((π₂ ^ m) 0)) * α⁻¹ * i := by ring
            _ = _ := by rw [inv_mul_cancel₀ (hcj_ne _), mul_one]
        rw [hmain]; simp only [Equiv.Perm.mul_apply]; rw [h0m]; ring
      · simp only [pow_succ', Equiv.Perm.mul_apply]
  have hdiag_inv (j : ZMod 4) (d : ZMod p) :
      (⟨d, 0⟩ : G) ∈ S ↔ ⟨(signAct j (u_j j))⁻¹ * d, 0⟩ ∈ S := by
    suffices hall : ∀ d : ZMod p, (⟨d, 0⟩ : G) ∈ S ↔ ⟨signAct j (u_j j) * d, 0⟩ ∈ S by
      have h := (hall ((signAct j (u_j j))⁻¹ * d)).symm
      rwa [← mul_assoc, mul_inv_cancel₀ (hsu_ne j), one_mul] at h
    intro d; have hadj := (A.pow_mem hy₂'A (m_j j).val) ⟨0, 0⟩ ⟨d, 0⟩
    simp only [Digraph.cayley_adj] at hadj
    have hm0 : ((y₂' ^ (m_j j).val) ⟨0, 0⟩) = ⟨((y₂' ^ (m_j j).val) ⟨0, 0⟩).rotExp, j⟩ :=
      ExtendedDihedralGroup.ext rfl ((hπ₂_pow _ 0).trans (hm_j j))
    have hmd : ((y₂' ^ (m_j j).val) ⟨d, 0⟩) =
        ⟨((y₂' ^ (m_j j).val) ⟨0, 0⟩).rotExp + u_j j * d, j⟩ := by
      rw [hy₂'_pow_aff]; ext <;> simp [hm_j j, u_j]
    have h0d : ((⟨0, 0⟩ : G)⁻¹ * ⟨d, 0⟩) = ⟨d, 0⟩ := by ext <;> simp
    rw [h0d, hm0, hmd] at hadj
    have hprod : (⟨((y₂' ^ (m_j j).val) ⟨0, 0⟩).rotExp, j⟩ : G)⁻¹ *
        ⟨((y₂' ^ (m_j j).val) ⟨0, 0⟩).rotExp + u_j j * d, j⟩ = ⟨signAct j (u_j j) * d, 0⟩ := by
      ext
      · simp only [inv_mk, mk_mul_mk, signAct_neg_left, signAct_add, signAct_mul]; ring
      · simp
    rw [hprod] at hadj; exact hadj.symm
  have hcase3 (hblock : (blockHom p).range ≤ A) : ∃ ψ₁ : A, ψ₁.1 * x₂' * ψ₁.1⁻¹ ∈ P₁ := by
    let scale_j (j : ZMod 4) : Equiv.Perm G :=
      { toFun := fun g ↦ ⟨(signAct j (u_j j))⁻¹ * g.rotExp, g.stepExp⟩
        invFun := fun g ↦ ⟨signAct j (u_j j) * g.rotExp, g.stepExp⟩
        left_inv := fun ⟨i, r⟩ ↦ by
          ext
          · simp [← mul_assoc, mul_inv_cancel₀ (hsu_ne j)]
          · rfl
        right_inv := fun ⟨i, r⟩ ↦ by
          ext
          · simp [← mul_assoc, inv_mul_cancel₀ (hsu_ne j)]
          · rfl }
    let τ_norm : Equiv.Perm G := piecewiseStepPerm scale_j (Equiv.refl _) (fun _ _ h ↦ h)
    have hτ_normA : τ_norm ∈ A := by
      have hdiff (a b : ZMod 4) (hab : a ≠ b) (i₁ i₂ : ZMod p) :
          (Digraph.cayley G S).Adj ⟨i₁, a⟩ ⟨i₂, b⟩ ↔
            (Digraph.cayley G S).Adj ⟨0, a⟩ ⟨0, b⟩ := by
        let σ := blockHom p
          (Multiplicative.ofAdd fun r : ZMod 4 ↦ if r = a then -i₁ else if r = b then -i₂ else 0)
        have hσA : σ ∈ A := hblock ⟨_, rfl⟩
        rw [← show σ ⟨i₁, a⟩ = ⟨0, a⟩ by ext <;> simp [σ],
          ← show σ ⟨i₂, b⟩ = ⟨0, b⟩ by ext <;> simp [σ, hab.symm]]
        exact (hσA ⟨i₁, a⟩ ⟨i₂, b⟩).symm
      intro ⟨x1, x2⟩ ⟨y1, y2⟩
      by_cases hxy : x2 = y2
      · subst hxy
        have h1 : (τ_norm ⟨x1, x2⟩)⁻¹ * τ_norm ⟨y1, x2⟩ =
            ⟨(signAct x2 (u_j x2))⁻¹ * (signAct x2 (y1 - x1)), 0⟩ := by
          have hsx : τ_norm ⟨x1, x2⟩ = ⟨(signAct x2 (u_j x2))⁻¹ * x1, x2⟩ := rfl
          have hsy : τ_norm ⟨y1, x2⟩ = ⟨(signAct x2 (u_j x2))⁻¹ * y1, x2⟩ := rfl
          rw [hsx, hsy, inv_mk, mk_mul_mk]; ext
          · rw [signAct_neg_left]; by_cases hx : x2 = 0 ∨ x2 = 2 <;> simp [signAct_def, hx] <;> ring
          · simp
        simp only [Digraph.cayley_adj]
        rw [h1, show ((⟨x1, x2⟩ : G)⁻¹ * ⟨y1, x2⟩) = ⟨signAct x2 (y1 - x1), 0⟩ by
          ext
          · simp only [inv_mk, mk_mul_mk, signAct_neg_left, sub_eq_add_neg, signAct_add,
              signAct_neg, add_comm]
          · simp]
        exact (hdiag_inv x2 _).symm
      · change (Digraph.cayley G S).Adj (scale_j x2 ⟨x1, x2⟩) (scale_j y2 ⟨y1, y2⟩) ↔
          (Digraph.cayley G S).Adj ⟨x1, x2⟩ ⟨y1, y2⟩
        dsimp only [scale_j, Equiv.coe_fn_mk]
        rw [hdiff x2 y2 hxy, hdiff x2 y2 hxy x1 y1]
    let ε_j (j : ZMod 4) : ZMod p := (if j = 0 ∨ j = 2 then 1 else -1) * (-1 : ZMod p) ^ (m_j j).val
    have hconj_norm : τ_norm * x₂' * τ_norm⁻¹ =
        blockHom p (Multiplicative.ofAdd fun j ↦ ε_j j * α) := by
      have hinv (i : ZMod p) (j : ZMod 4) : τ_norm⁻¹ ⟨i, j⟩ = ⟨signAct j (u_j j) * i, j⟩ := by
        apply τ_norm.injective
        change τ_norm (τ_norm.symm ⟨i, j⟩) = τ_norm ⟨signAct j (u_j j) * i, j⟩
        rw [Equiv.apply_symm_apply]; change ⟨i, j⟩ = scale_j j _
        ext <;> simp [scale_j, ← mul_assoc, inv_mul_cancel₀ (hsu_ne j)]
      ext ⟨i, j⟩
      · have hstep : (x₂' (τ_norm⁻¹ ⟨i, j⟩)).stepExp = j := by rw [hinv, ← hc₂_block]; simp
        change (scale_j (x₂' (τ_norm⁻¹ ⟨i, j⟩)).stepExp (x₂' (τ_norm⁻¹ ⟨i, j⟩))).rotExp =
          i + ε_j j * α
        rw [hstep, hinv, ← hc₂_block]; simp only [scale_j, Equiv.coe_fn_mk, blockHom_apply, mul_add,
          ← mul_assoc, inv_mul_cancel₀ (hsu_ne j), one_mul]; congr 1
        have hsign_u : signAct j (u_j j) = ε_j j * c₂ j * α⁻¹ := by
          by_cases hj : j = 0 ∨ j = 2 <;> simp [signAct_def, hj, u_j, ε_j]
        have hp2_m : ((-1 : ZMod p) ^ (m_j j).val) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hs1 : ε_j j * ε_j j = 1 := by
          by_cases hj : j = 0 ∨ j = 2
          · simp only [ε_j, hj, ↓reduceIte, one_mul, ← sq, hp2_m]
          · simp only [ε_j, hj, ↓reduceIte, neg_one_mul]
            calc (-(-1 : ZMod p) ^ (m_j j).val * -(-1 : ZMod p) ^ (m_j j).val)
                = ((-1 : ZMod p) ^ (m_j j).val) ^ 2 := by ring
              _ = 1 := hp2_m
        rw [hsign_u, mul_inv_rev, mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_left hs1]
        calc α * ((c₂ j)⁻¹ * ε_j j) * c₂ j = ε_j j * α * ((c₂ j)⁻¹ * c₂ j) := by ring
          _ = ε_j j * α := by rw [inv_mul_cancel₀ (hcj_ne j), mul_one]
      · simp only [Equiv.Perm.mul_apply, hinv, ← hc₂_block]; rfl
    by_cases hswap : (π₂ 0 = 1 ∧ π₂ 2 = 3 ∧ π₂ 1 = 2 ∧ π₂ 3 = 0) ∨
        (π₂ 0 = 3 ∧ π₂ 2 = 1 ∧ π₂ 3 = 2 ∧ π₂ 1 = 0)
    · refine ⟨⟨τ_norm, hτ_normA⟩, ⟨α.val, ?_⟩⟩
      dsimp only [x₁]; rw [mulLeft_a_eq_blockHom, blockHom_zsmul, hconj_norm]
      congr 2; apply Multiplicative.toAdd.injective; ext j
      have hm_ev : Even (m_j j).val ↔ (j = 0 ∨ j = 2) := by
        have hev := perm_zmod4_even_of_swap π₂ hswap (m_j j); rw [hm_j j] at hev; exact hev.symm
      by_cases hj : j = 0 ∨ j = 2
      · change ((α.val : ℤ) • (fun _ : ZMod 4 ↦ (1 : ZMod p))) j = ε_j j * α
        simp only [Pi.smul_apply, zsmul_eq_mul, mul_one, Int.cast_natCast,
          ZMod.natCast_zmod_val, ε_j, hj, ↓reduceIte, one_mul, (hm_ev.mpr hj).neg_one_pow]
      · change ((α.val : ℤ) • (fun _ : ZMod 4 ↦ (1 : ZMod p))) j = ε_j j * α
        simp only [Pi.smul_apply, zsmul_eq_mul, mul_one, Int.cast_natCast,
          ZMod.natCast_zmod_val, ε_j, hj, ↓reduceIte, neg_one_mul,
          (Nat.not_even_iff_odd.mp fun h ↦ hj (hm_ev.mp h)).neg_one_pow, neg_neg, one_mul]
    · have hy1k (k : ℕ) (x : G) : ((y₁ ^ k) x).stepExp = x.stepExp + (k : ZMod 4) := by
        have hstep_y1 : ∀ g : G, (y₁ g).stepExp = g.stepExp + 1
          | ⟨i, r⟩ => by dsimp [y₁, b_def]; rw [mk_mul_mk]; simp [add_comm]
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep_y1, ih]; push_cast; ring
      have hy2m (m : ℕ) (x : G) : ((y₂' ^ m) x).stepExp = (π₂ ^ m) x.stepExp := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
          exact congrArg stepExp (hy₂'_affine ((y₂' ^ m) x).rotExp ((y₂' ^ m) x).stepExp)
      have hoff : ∀ a b a' b' : ZMod 4, a ≠ b → a' ≠ b' →
          ((⟨0, a⟩ : G)⁻¹ * ⟨0, b⟩ ∈ S ↔ (⟨0, a'⟩ : G)⁻¹ * ⟨0, b'⟩ ∈ S) := by
        have h01 (a b : ZMod 4) (hab : a ≠ b) :
            ((⟨0, 0⟩ : G)⁻¹ * ⟨0, 1⟩ ∈ S ↔ (⟨0, a⟩ : G)⁻¹ * ⟨0, b⟩ ∈ S) := by
          obtain ⟨k₁, m₁, k₂, m₂, ha, hb⟩ :=
            perm_zmod4_reach_pair π₂ hπ₂_four hπ₂_two hswap a b hab
          let w_reach : Equiv.Perm G := y₂' ^ m₂.val * y₁ ^ k₂.val * y₂' ^ m₁.val * y₁ ^ k₁.val
          have hw_reachA : w_reach ∈ A := A.mul_mem (A.mul_mem (A.mul_mem
            (A.pow_mem hy₂'A _) (A.pow_mem hy₁A _)) (A.pow_mem hy₂'A _)) (A.pow_mem hy₁A _)
          have hw_step (r : ZMod 4) : (w_reach ⟨0, r⟩).stepExp =
              (π₂ ^ m₂.val) ((π₂ ^ m₁.val) (r + (k₁.val : ZMod 4)) + (k₂.val : ZMod 4)) := by
            dsimp only [w_reach]; simp only [Equiv.Perm.mul_apply, hy2m, hy1k]
          have hdiff (u v : ZMod 4) (huv : u ≠ v) (i₁ i₂ : ZMod p) :
              (Digraph.cayley G S).Adj ⟨i₁, u⟩ ⟨i₂, v⟩ ↔
                (Digraph.cayley G S).Adj ⟨0, u⟩ ⟨0, v⟩ := by
            let σ := blockHom p (Multiplicative.ofAdd
              fun r : ZMod 4 ↦ if r = u then -i₁ else if r = v then -i₂ else 0)
            have hσA : σ ∈ A := hblock ⟨_, rfl⟩
            rw [← show σ ⟨i₁, u⟩ = ⟨0, u⟩ by ext <;> simp [σ],
              ← show σ ⟨i₂, v⟩ = ⟨0, v⟩ by ext <;> simp [σ, huv.symm]]
            exact (hσA ⟨i₁, u⟩ ⟨i₂, v⟩).symm
          have hadj := hw_reachA ⟨0, 0⟩ ⟨0, 1⟩
          have hw0 : w_reach ⟨0, 0⟩ = ⟨(w_reach ⟨0, 0⟩).rotExp, a⟩ :=
            ExtendedDihedralGroup.ext rfl ((hw_step 0).trans ha)
          have hw1 : w_reach ⟨0, 1⟩ = ⟨(w_reach ⟨0, 1⟩).rotExp, b⟩ :=
            ExtendedDihedralGroup.ext rfl ((hw_step 1).trans hb)
          rw [hw0, hw1, hdiff a b hab] at hadj; exact hadj.symm
        intro a b a' b' hab hab'; exact (h01 a b hab).symm.trans (h01 a' b' hab')
      have hk_exists : ∃ k : ZMod 4 → Fin 4,
          Function.Bijective (fun j : ZMod 4 ↦ j + ((k j).val : ZMod 4)) ∧
          ∀ j : ZMod 4, (-1 : ZMod p) ^ (k j).val * ε_j j = 1 := by
        have hm_even_iff (j : ZMod 4) (v₀ v₁ : Fin 4)
            (h_ne : ∀ v : Fin 4, v ≠ v₀ → v ≠ v₁ → (π₂ ^ v.val) 0 ≠ j) :
            m_j j = v₀ ∨ m_j j = v₁ := by
          have hj := hm_j j; rcases hmj : m_j j with ⟨v, hv⟩; rw [hmj] at hj
          by_contra hnot
          exact h_ne ⟨v, hv⟩ (fun heq ↦ hnot (.inl heq)) (fun heq ↦ hnot (.inr heq)) hj
        have h0_t : (0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 2 := Or.inl rfl
        have h1_f : ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by
          rintro (h | h) <;> exact absurd (congrArg ZMod.val h) (by decide)
        have h2_t : (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 2 := Or.inr rfl
        have h3_f : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by
          rintro (h | h) <;> exact absurd (congrArg ZMod.val h) (by decide)
        have hm_par (j : ZMod 4) (v₀ v₁ : Fin 4) (hv0 : Even v₀.val) (hv1 : Even v₁.val)
            (hm : m_j j = v₀ ∨ m_j j = v₁) : Even (m_j j).val := by
          rcases hm with h | h <;> rw [h] <;> assumption
        have hm_oppar (j : ZMod 4) (v₀ v₁ : Fin 4) (hv0 : Odd v₀.val) (hv1 : Odd v₁.val)
            (hm : m_j j = v₀ ∨ m_j j = v₁) : Odd (m_j j).val := by
          rcases hm with h | h <;> rw [h] <;> assumption
        rcases perm_zmod4_non_swap_branches π₂ hπ₂_four hπ₂_two hswap with hbr1 | hbr2
        · have hv0 : (π₂ ^ 0) 0 = 0 ∧ (π₂ ^ 2) 0 = 1 ∧
              ((π₂ ^ 1) 0 = 2 ∨ (π₂ ^ 1) 0 = 3) ∧ ((π₂ ^ 3) 0 = 2 ∨ (π₂ ^ 3) 0 = 3) := by
            rcases hbr1 with h | h <;> simp [h, pow_two, pow_three]
          rcases hv0 with ⟨hp0, hp2, hp1, hp3⟩
          have hm0 : Even (m_j 0).val := hm_par 0 0 2 (by decide) (by decide)
            (hm_even_iff 0 0 2 fun v h0 h2 hv ↦ by
              fin_cases v
              · exact absurd rfl h0
              · rcases hp1 with h | h <;> rw [h] at hv <;>
                  exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h2
              · rcases hp3 with h | h <;> rw [h] at hv <;>
                  exact absurd (congrArg ZMod.val hv) (by decide))
          have hm1 : Even (m_j 1).val := hm_par 1 0 2 (by decide) (by decide)
            (hm_even_iff 1 0 2 fun v h0 h2 hv ↦ by
              fin_cases v
              · exact absurd rfl h0
              · rcases hp1 with h | h <;> rw [h] at hv <;>
                  exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h2
              · rcases hp3 with h | h <;> rw [h] at hv <;>
                  exact absurd (congrArg ZMod.val hv) (by decide))
          have hm2 : Odd (m_j 2).val := hm_oppar 2 1 3 (by decide) (by decide)
            (hm_even_iff 2 1 3 fun v h1 h3 hv ↦ by
              fin_cases v
              · rw [hp0] at hv; exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h1
              · rw [hp2] at hv; exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h3)
          have hm3 : Odd (m_j 3).val := hm_oppar 3 1 3 (by decide) (by decide)
            (hm_even_iff 3 1 3 fun v h1 h3 hv ↦ by
              fin_cases v
              · rw [hp0] at hv; exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h1
              · rw [hp2] at hv; exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h3)
          have hbij1 : Function.Bijective
              (fun j : ZMod 4 ↦ j + ((![(0 : Fin 4), 1, 3, 0] j).val : ZMod 4)) := by decide
          refine ⟨![0, 1, 3, 0], hbij1, fun j ↦ ?_⟩
          fin_cases j
          · change (-1 : ZMod p) ^ (0 : Fin 4).val * ε_j 0 = 1
            simp [ε_j, hm0.neg_one_pow]
          · change (-1 : ZMod p) ^ (1 : Fin 4).val * ε_j 1 = 1
            simp [ε_j, h1_f, hm1.neg_one_pow]
          · change (-1 : ZMod p) ^ (3 : Fin 4).val * ε_j 2 = 1
            simp [ε_j, hm2.neg_one_pow]; norm_num
          · change (-1 : ZMod p) ^ (0 : Fin 4).val * ε_j 3 = 1
            simp [ε_j, h3_f, hm3.neg_one_pow]
        · have hv0 : (π₂ ^ 0) 0 = 0 ∧ (π₂ ^ 2) 0 = 3 ∧
              ((π₂ ^ 1) 0 = 1 ∨ (π₂ ^ 1) 0 = 2) ∧ ((π₂ ^ 3) 0 = 1 ∨ (π₂ ^ 3) 0 = 2) := by
            rcases hbr2 with h | h <;> simp [h, pow_two, pow_three]
          rcases hv0 with ⟨hp0, hp2, hp1, hp3⟩
          have hm0 : Even (m_j 0).val := hm_par 0 0 2 (by decide) (by decide)
            (hm_even_iff 0 0 2 fun v h0 h2 hv ↦ by
              fin_cases v
              · exact absurd rfl h0
              · rcases hp1 with h | h <;> rw [h] at hv <;>
                  exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h2
              · rcases hp3 with h | h <;> rw [h] at hv <;>
                  exact absurd (congrArg ZMod.val hv) (by decide))
          have hm1 : Odd (m_j 1).val := hm_oppar 1 1 3 (by decide) (by decide)
            (hm_even_iff 1 1 3 fun v h1 h3 hv ↦ by
              fin_cases v
              · rw [hp0] at hv; exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h1
              · rw [hp2] at hv; exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h3)
          have hm2 : Odd (m_j 2).val := hm_oppar 2 1 3 (by decide) (by decide)
            (hm_even_iff 2 1 3 fun v h1 h3 hv ↦ by
              fin_cases v
              · rw [hp0] at hv; exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h1
              · rw [hp2] at hv; exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h3)
          have hm3 : Even (m_j 3).val := hm_par 3 0 2 (by decide) (by decide)
            (hm_even_iff 3 0 2 fun v h0 h2 hv ↦ by
              fin_cases v
              · exact absurd rfl h0
              · rcases hp1 with h | h <;> rw [h] at hv <;>
                  exact absurd (congrArg ZMod.val hv) (by decide)
              · exact absurd rfl h2
              · rcases hp3 with h | h <;> rw [h] at hv <;>
                  exact absurd (congrArg ZMod.val hv) (by decide))
          have hbij2 : Function.Bijective
              (fun j : ZMod 4 ↦ j + ((![(0 : Fin 4), 2, 3, 3] j).val : ZMod 4)) := by decide
          refine ⟨![0, 2, 3, 3], hbij2, fun j ↦ ?_⟩
          fin_cases j
          · change (-1 : ZMod p) ^ (0 : Fin 4).val * ε_j 0 = 1
            simp [ε_j, hm0.neg_one_pow]
          · change (-1 : ZMod p) ^ (2 : Fin 4).val * ε_j 1 = 1
            simp [ε_j, h1_f, hm1.neg_one_pow]
          · change (-1 : ZMod p) ^ (3 : Fin 4).val * ε_j 2 = 1
            simp [ε_j, hm2.neg_one_pow]; norm_num
          · change (-1 : ZMod p) ^ (3 : Fin 4).val * ε_j 3 = 1
            simp [ε_j, h3_f, hm3.neg_one_pow]; norm_num
      obtain ⟨k_pw, hk_bij, hk_sign⟩ := hk_exists
      let π_pw : Equiv.Perm (ZMod 4) := Equiv.ofBijective _ hk_bij
      let τ_pw : Equiv.Perm G := piecewiseStepPerm (fun j ↦ y₁ ^ (k_pw j).val) π_pw
        (fun j g hg ↦ by rw [hy1k, hg]; rfl)
      have hτ_pwA : τ_pw ∈ A := mem_autSubgroup_of_offDiag_const hoff hblock
        (fun j i₁ i₂ ↦ (A.pow_mem hy₁A (k_pw j).val) ⟨i₁, j⟩ ⟨i₂, j⟩)
        (fun x y hxy hstep ↦ hxy (π_pw.injective (by
          change x.stepExp + ((k_pw x.stepExp).val : ZMod 4) =
            y.stepExp + ((k_pw y.stepExp).val : ZMod 4)
          rw [← hy1k (k_pw x.stepExp).val x, ← hy1k (k_pw y.stepExp).val y]
          exact hstep)))
      refine ⟨⟨τ_pw * τ_norm, A.mul_mem hτ_pwA hτ_normA⟩, ⟨α.val, ?_⟩⟩
      dsimp only [x₁]; rw [mulLeft_a_eq_blockHom, blockHom_zsmul]
      have hconj2 : (τ_pw * τ_norm) * x₂' * (τ_pw * τ_norm)⁻¹ =
          τ_pw * (τ_norm * x₂' * τ_norm⁻¹) * τ_pw⁻¹ := by group
      rw [hconj2, hconj_norm]
      have hg₀_of (g : G) (j : ZMod 4) (hj : π_pw j = g.stepExp) : (τ_pw⁻¹ g).stepExp = j := by
        have h1 : (τ_pw (τ_pw⁻¹ g)).stepExp = g.stepExp :=
          congrArg stepExp (Equiv.apply_symm_apply τ_pw g)
        rw [piecewiseStepPerm_apply, hy1k] at h1
        exact π_pw.injective (h1.trans hj.symm)
      have hτ_pw_conj : τ_pw * blockHom p (Multiplicative.ofAdd fun j ↦ ε_j j * α) * τ_pw⁻¹ =
          blockHom p (Multiplicative.ofAdd ((α.val : ℤ) • fun _ : ZMod 4 ↦ (1 : ZMod p))) := by
        ext g
        · obtain ⟨j, hj⟩ := π_pw.surjective g.stepExp
          have hg₀ : (τ_pw⁻¹ g).stepExp = j := hg₀_of g j hj
          have hpow_y1 (m : ℕ) (x : G) : ((y₁ ^ m) x).rotExp = (-1 : ZMod p) ^ m * x.rotExp := by
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              change ((b p) * ((y₁ ^ m) x)).rotExp = (-1 : ZMod p) ^ (m + 1) * x.rotExp
              rw [b_def, mk_mul_mk, signAct_one, ih, zero_add, pow_succ', mul_assoc]; ring
          have happ_inv (x : G) : (y₁ ^ (k_pw j).val) ((y₁ ^ (k_pw j).val)⁻¹ x) = x := by
            change ((y₁ ^ (k_pw j).val) * (y₁ ^ (k_pw j).val)⁻¹) x = x
            rw [mul_inv_cancel, Equiv.Perm.one_apply]
          have hp2_k : ((-1 : ZMod p) ^ (k_pw j).val) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hpow_y1_inv (x : G) :
              ((y₁ ^ (k_pw j).val)⁻¹ x).rotExp = (-1 : ZMod p) ^ (k_pw j).val * x.rotExp := by
            have h1 := hpow_y1 (k_pw j).val ((y₁ ^ (k_pw j).val)⁻¹ x)
            rw [happ_inv] at h1
            calc _ = (((-1 : ZMod p) ^ (k_pw j).val) ^ 2) * (((y₁ ^ (k_pw j).val)⁻¹) x).rotExp := by
                  rw [hp2_k, one_mul]
              _ = (-1 : ZMod p) ^ (k_pw j).val * x.rotExp := by rw [sq, mul_assoc, ← h1]
          have hg₀_eq : τ_pw⁻¹ g = (y₁ ^ (k_pw j).val)⁻¹ g := by
            apply τ_pw.injective
            change (τ_pw * τ_pw⁻¹) g = τ_pw ((y₁ ^ (k_pw j).val)⁻¹ g)
            rw [mul_inv_cancel, Equiv.Perm.one_apply, piecewiseStepPerm_apply]
            have hst : ((y₁ ^ (k_pw j).val)⁻¹ g).stepExp = j := by
              have h1 := hy1k (k_pw j).val ((y₁ ^ (k_pw j).val)⁻¹ g)
              rw [happ_inv] at h1
              exact add_right_cancel (h1.symm.trans hj.symm)
            rw [hst]
            exact (happ_inv g).symm
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          dsimp only [τ_pw]
          rw [piecewiseStepPerm_apply, blockHom_apply, blockHom_apply, hg₀, hpow_y1, hg₀_eq,
            hpow_y1_inv, mul_add, ← mul_assoc, ← sq, hp2_k, one_mul, ← mul_assoc, hk_sign j,
            one_mul]
          simp only [Pi.smul_apply, zsmul_eq_mul, mul_one, Int.cast_natCast,
            ZMod.natCast_zmod_val]
        · obtain ⟨j, hj⟩ := π_pw.surjective g.stepExp
          have hg₀ : (τ_pw⁻¹ g).stepExp = j := hg₀_of g j hj
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          dsimp only [τ_pw]
          rw [piecewiseStepPerm_apply, hy1k, blockHom_apply, hg₀]; exact hj
      exact hτ_pw_conj.symm
  rcases blockHom_subspace_trichotomy hodd S with hconst | ⟨heven, hspan⟩ | hblock
  · refine ⟨1, ⟨(c₂ 0).val, ?_⟩⟩
    dsimp only [x₁]; simp only [Subgroup.coe_one, one_mul, inv_one, mul_one, ← hc₂_block,
      mulLeft_a_eq_blockHom, blockHom_zsmul]
    congr 2; ext j
    change ((c₂ 0).val : ℤ) • (1 : ZMod p) = c₂ j
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact (hconst c₂ (hc₂_block.symm ▸ hx₂'A) j).symm
  · have hcross_slices (a b : ZMod 4) (hpar : (a = 0 ∨ a = 2) ↔ ¬(b = 0 ∨ b = 2)) :
        sliceSet S a b = ∅ ∨ sliceSet S a b = Set.univ := by
      by_cases ha : a = 0 ∨ a = 2
      · exact sliceSet_eq_empty_or_univ_of_zero (hspan 1 0) (by simp [ha]) (by simp [hpar.mp ha])
      · exact sliceSet_eq_empty_or_univ_of_zero (hspan 0 1) (by simp [ha])
          (by simp [not_not.mp (mt hpar.mpr ha)])
    have hc02 : c₂ 0 = c₂ 2 := (heven c₂ (hc₂_block.symm ▸ hx₂'A)).1
    have hc13 : c₂ 1 = c₂ 3 := (heven c₂ (hc₂_block.symm ▸ hx₂'A)).2
    rcases perm_zmod4_swap_parity_or_cross π₂ hπ₂_four hπ₂_two with hswap | hcross
    · let α := c₂ 0; let β := c₂ 1; have hα : α ≠ 0 := hcj_ne 0; have hβ : β ≠ 0 := hcj_ne 1
      let lam : ZMod p := α * β⁻¹; have hlam : lam ≠ 0 := mul_ne_zero hα (inv_ne_zero hβ)
      let w : Equiv.Perm G := if π₂ 0 = 1 then y₁⁻¹ * y₂' else y₁ * y₂'
      have hwA : w ∈ A := by
        dsimp only [w]; split_ifs
        · exact A.mul_mem (A.inv_mem hy₁A) hy₂'A
        · exact A.mul_mem hy₁A hy₂'A
      have hy1_app (x : ZMod p) (r : ZMod 4) : y₁ ⟨x, r⟩ = ⟨-x, 1 + r⟩ := by
        dsimp only [y₁]; change (b p) * ⟨x, r⟩ = ⟨-x, 1 + r⟩
        rw [b_def, mk_mul_mk, signAct_one]; simp
      have hy1_inv_app (x : ZMod p) (r : ZMod 4) : y₁⁻¹ ⟨x, r⟩ = ⟨-x, -1 + r⟩ := by
        apply y₁.injective
        change (y₁ * y₁⁻¹) ⟨x, r⟩ = y₁ ⟨-x, -1 + r⟩
        rw [mul_inv_cancel, Equiv.Perm.one_apply, hy1_app]; ext <;> simp
      have hw_step : ∀ g : G, (w g).stepExp = g.stepExp
        | ⟨i, r⟩ => by
          dsimp only [w]; split_ifs with h0
          · rcases hswap with ⟨h10, h12, h11, h13⟩ | ⟨h20, _, _, _⟩
            · rw [Equiv.Perm.mul_apply, hy₂'_affine, hy1_inv_app]
              fin_cases r
              · change -1 + π₂ 0 = 0; rw [h10]; decide
              · change -1 + π₂ 1 = 1; rw [h11]; decide
              · change -1 + π₂ 2 = 2; rw [h12]; decide
              · change -1 + π₂ 3 = 3; rw [h13]; decide
            · rw [h20] at h0; exact absurd (congrArg ZMod.val h0) (by decide)
          · rcases hswap with ⟨h10, _, _, _⟩ | ⟨h20, h22, h23, h21⟩
            · exact absurd h10 h0
            · rw [Equiv.Perm.mul_apply, hy₂'_affine, hy1_app]
              fin_cases r
              · change 1 + π₂ 0 = 0; rw [h20]; decide
              · change 1 + π₂ 1 = 1; rw [h21]; decide
              · change 1 + π₂ 2 = 2; rw [h22]; decide
              · change 1 + π₂ 3 = 3; rw [h23]; decide
      have hw_pt (r : ZMod 4) : w ⟨0, r⟩ = ⟨(w ⟨0, r⟩).rotExp, r⟩ :=
        ExtendedDihedralGroup.ext rfl (hw_step ⟨0, r⟩)
      have hw_aff_even {j : ZMod 4} (hj : j = 0 ∨ j = 2) (i : ZMod p) :
          w ⟨i, j⟩ = ⟨(w ⟨0, j⟩).rotExp + lam⁻¹ * i, j⟩ := by
        have hπj : π₂ j = 1 ∨ π₂ j = 3 := by
          rcases hswap with ⟨h0, h2, _, _⟩ | ⟨h0, h2, _, _⟩ <;>
            rcases hj with rfl | rfl <;> simp [h0, h2]
        have hc_j : c₂ j = α := by rcases hj with rfl | rfl <;> simp [α, hc02]
        have hc_πj : c₂ (π₂ j) = β := by rcases hπj with h | h <;> simp [β, h, hc13]
        dsimp only [w]; split_ifs with h0
        · rw [Equiv.Perm.mul_apply, hy₂'_affine, hy1_inv_app, Equiv.Perm.mul_apply,
            hy₂'_affine, hy1_inv_app, hc_j, hc_πj]
          ext
          · dsimp only [lam]; rw [mul_inv_rev, inv_inv]; ring
          · rcases hswap with ⟨_, h2, _, _⟩ | ⟨h20, _, _, _⟩
            · rcases hj with rfl | rfl
              · change -1 + π₂ 0 = 0; rw [h0]; decide
              · change -1 + π₂ 2 = 2; rw [h2]; decide
            · rw [h20] at h0; exact absurd (congrArg ZMod.val h0) (by decide)
        · rw [Equiv.Perm.mul_apply, hy₂'_affine, hy1_app, Equiv.Perm.mul_apply,
            hy₂'_affine, hy1_app, hc_j, hc_πj]
          ext
          · dsimp only [lam]; rw [mul_inv_rev, inv_inv]; ring
          · rcases hswap with ⟨h10, _, _, _⟩ | ⟨h20, h22, _, _⟩
            · exact absurd h10 h0
            · rcases hj with rfl | rfl
              · change 1 + π₂ 0 = 0; rw [h20]; decide
              · change 1 + π₂ 2 = 2; rw [h22]; decide
      have hw_aff_odd {j : ZMod 4} (hj : j = 1 ∨ j = 3) (i : ZMod p) :
          w ⟨i, j⟩ = ⟨(w ⟨0, j⟩).rotExp + lam * i, j⟩ := by
        have hπj : π₂ j = 0 ∨ π₂ j = 2 := by
          rcases hswap with ⟨_, _, h1, h3⟩ | ⟨_, _, h3, h1⟩ <;>
            rcases hj with rfl | rfl <;> simp [h1, h3]
        have hc_j : c₂ j = β := by rcases hj with rfl | rfl <;> simp [β, hc13]
        have hc_πj : c₂ (π₂ j) = α := by rcases hπj with h | h <;> simp [α, h, hc02]
        dsimp only [w]; split_ifs with h0
        · rw [Equiv.Perm.mul_apply, hy₂'_affine, hy1_inv_app, Equiv.Perm.mul_apply,
            hy₂'_affine, hy1_inv_app, hc_j, hc_πj]
          ext
          · dsimp only [lam]; ring
          · rcases hswap with ⟨_, _, h1, h3⟩ | ⟨h20, _, _, _⟩
            · rcases hj with rfl | rfl
              · change -1 + π₂ 1 = 1; rw [h1]; decide
              · change -1 + π₂ 3 = 3; rw [h3]; decide
            · rw [h20] at h0; exact absurd (congrArg ZMod.val h0) (by decide)
        · rw [Equiv.Perm.mul_apply, hy₂'_affine, hy1_app, Equiv.Perm.mul_apply,
            hy₂'_affine, hy1_app, hc_j, hc_πj]
          ext
          · dsimp only [lam]; ring
          · rcases hswap with ⟨h10, _, _, _⟩ | ⟨h20, _, h23, h21⟩
            · exact absurd h10 h0
            · rcases hj with rfl | rfl
              · change 1 + π₂ 1 = 1; rw [h21]; decide
              · change 1 + π₂ 3 = 3; rw [h23]; decide
      let z₂ : Equiv.Perm G := y₁ ^ 2 * y₂' ^ 2
      have hz₂A : z₂ ∈ A := A.mul_mem (A.pow_mem hy₁A 2) (A.pow_mem hy₂'A 2)
      have hz₂_eq : z₂ = blockHom p (Multiplicative.ofAdd fun r ↦ (z₂ ⟨0, r⟩).rotExp) := by
        have hy2_sq (r : ZMod 4) (x : ZMod p) :
            ((y₂' ^ 2) ⟨x, r⟩) = ⟨((y₂' ^ 2) ⟨0, r⟩).rotExp + x, r + 2⟩ := by
          have hπ2r : π₂ (π₂ r) = r + 2 := by
            rcases hswap with ⟨h0, h2, h1, h3⟩ | ⟨h0, h2, h3, h1⟩
            · fin_cases r
              · change π₂ (π₂ 0) = 0 + 2; rw [h0, h1]; decide
              · change π₂ (π₂ 1) = 1 + 2; rw [h1, h2]; decide
              · change π₂ (π₂ 2) = 2 + 2; rw [h2, h3]; decide
              · change π₂ (π₂ 3) = 3 + 2; rw [h3, h0]; decide
            · fin_cases r
              · change π₂ (π₂ 0) = 0 + 2; rw [h0, h3]; decide
              · change π₂ (π₂ 1) = 1 + 2; rw [h1, h0]; decide
              · change π₂ (π₂ 2) = 2 + 2; rw [h2, h1]; decide
              · change π₂ (π₂ 3) = 3 + 2; rw [h3, h2]; decide
          have hc2r : c₂ (π₂ (π₂ r)) = c₂ r := by
            rw [hπ2r]
            fin_cases r
            · change c₂ (0 + 2) = c₂ 0; rw [show (0 : ZMod 4) + 2 = 2 by decide]; exact hc02.symm
            · change c₂ (1 + 2) = c₂ 1; rw [show (1 : ZMod 4) + 2 = 3 by decide]; exact hc13.symm
            · change c₂ (2 + 2) = c₂ 2; rw [show (2 : ZMod 4) + 2 = 0 by decide]; exact hc02
            · change c₂ (3 + 2) = c₂ 3; rw [show (3 : ZMod 4) + 2 = 1 by decide]; exact hc13
          rw [sq, Equiv.Perm.mul_apply, hy₂'_affine x r, hy₂'_affine]; ext
          · simp only [sub_eq_add_neg, hc2r]
            have hinv_r : c₂ r * (c₂ r)⁻¹ = 1 := mul_inv_cancel₀ (hcj_ne r)
            have hinv_πr : c₂ (π₂ r) * (c₂ (π₂ r))⁻¹ = 1 := mul_inv_cancel₀ (hcj_ne (π₂ r))
            calc _ = (y₂' ⟨0, π₂ r⟩).rotExp +
                  -(c₂ r * (c₂ (π₂ r))⁻¹ * (y₂' ⟨0, r⟩).rotExp) +
                  (c₂ (π₂ r) * (c₂ (π₂ r))⁻¹) * (c₂ r * (c₂ r)⁻¹) * x := by ring
              _ = (y₂' ⟨0, π₂ r⟩).rotExp +
                  -(c₂ r * (c₂ (π₂ r))⁻¹ * (y₂' ⟨0, r⟩).rotExp) + x := by
                  rw [hinv_πr, hinv_r, one_mul, one_mul]
              _ = (y₂' ⟨(y₂' ⟨0, r⟩).rotExp, π₂ r⟩).rotExp + x := by
                  rw [hy₂'_affine (y₂' ⟨0, r⟩).rotExp (π₂ r)]; simp only [sub_eq_add_neg, hc2r]
              _ = ((y₂' * y₂') ⟨0, r⟩).rotExp + x := by
                  have h0r : y₂' ⟨0, r⟩ = ⟨(y₂' ⟨0, r⟩).rotExp, π₂ r⟩ := by
                    ext
                    · rfl
                    · change (y₂' ⟨0, r⟩).stepExp = π₂ r
                      rw [← pow_one π₂, ← hπ₂_pow 1 r, pow_one]
                  rw [Equiv.Perm.mul_apply, h0r]
          · exact hπ2r
        have hy1_sq (g : G) : (y₁ ^ 2) g = b p ^ 2 * g := by
          change ((Group.mulLeftPermHom G (b p)) ^ 2) g = _; rw [← map_pow]; rfl
        ext ⟨x, r⟩
        · rw [blockHom_apply]; dsimp only [z₂]
          rw [Equiv.Perm.mul_apply, hy2_sq, hy1_sq, b_sq p, mk_mul_mk, signAct_two]
          rw [Equiv.Perm.mul_apply, hy2_sq r 0, hy1_sq, b_sq p, mk_mul_mk, signAct_two]; ring
        · rw [blockHom_apply]; dsimp only [z₂]
          rw [Equiv.Perm.mul_apply, hy2_sq, hy1_sq, b_sq p, mk_mul_mk]
          have h4 : ∀ r : ZMod 4, (2 : ZMod 4) + (r + 2) = r := by decide
          exact h4 r
      have hb13 : (z₂ ⟨0, 1⟩).rotExp = (z₂ ⟨0, 3⟩).rotExp := (heven _ (hz₂_eq ▸ hz₂A)).2
      have hdiag0 (d : ZMod p) : (⟨d, 0⟩ : G) ∈ S ↔ ⟨lam * d, 0⟩ ∈ S := by
        suffices hinv_d : ∀ d : ZMod p, (⟨d, 0⟩ : G) ∈ S ↔ ⟨lam⁻¹ * d, 0⟩ ∈ S by
          simpa [← mul_assoc, inv_mul_cancel₀ hlam] using (hinv_d (lam * d)).symm
        intro d; have hadj := hwA ⟨0, 0⟩ ⟨d, 0⟩
        simp only [Digraph.cayley_adj, hw_aff_even (.inl rfl) d] at hadj
        have h0d : ((⟨0, 0⟩ : G)⁻¹ * ⟨d, 0⟩) = ⟨d, 0⟩ := by ext <;> simp
        have hwd : ((w ⟨0, 0⟩)⁻¹ * ⟨(w ⟨0, 0⟩).rotExp + lam⁻¹ * d, 0⟩) = ⟨lam⁻¹ * d, 0⟩ := by
          have hw0 : w ⟨0, 0⟩ = (⟨(w ⟨0, 0⟩).rotExp, 0⟩ : ExtendedDihedralGroup p) := hw_pt 0
          rw [hw0]; ext
          · change (-signAct 0 (w ⟨0, 0⟩).rotExp) +
                signAct (-0) ((w ⟨0, 0⟩).rotExp + lam⁻¹ * d) = lam⁻¹ * d
            simp only [neg_zero, signAct_def, true_or, ↓reduceIte]; ring
          · change (-0 : ZMod 4) + 0 = 0; decide
        rw [h0d, hwd] at hadj; exact hadj.symm
      let s0 := (w ⟨0, 0⟩).rotExp; let s1 := (w ⟨0, 1⟩).rotExp
      let s2 := (w ⟨0, 2⟩).rotExp; let s3 := (w ⟨0, 3⟩).rotExp
      have hz2_odd {r r' : ZMod 4} {val : ZMod p}
          (h2 : (y₂' ^ 2) ⟨0, r⟩ = ⟨-val, r'⟩) : (z₂ ⟨0, r⟩).rotExp = -val := by
        dsimp only [z₂]; rw [Equiv.Perm.mul_apply, h2, sq, Equiv.Perm.mul_apply]
        change (b p * (b p * ⟨-val, r'⟩)).rotExp = -val
        rw [← mul_assoc, ← sq, b_sq p, mk_mul_mk]; simp [signAct_two]
      have hshift_s : s3 - s1 = lam * (s2 - s0) ∨ s3 - s1 = -lam * (s2 - s0) := by
        by_cases h0 : π₂ 0 = 1
        · have hy2_w (g : G) : y₂' g = y₁ (w g) := by
            rw [show w = y₁⁻¹ * y₂' from ite_eq_left h0]; simp [Equiv.Perm.mul_apply]
          have hz1 : (z₂ ⟨0, 1⟩).rotExp = -(s2 - lam⁻¹ * s1) := by
            have h1 : y₂' ⟨0, 1⟩ = ⟨-s1, 2⟩ := by
              rw [hy2_w, hw_pt 1, hy1_app]
              exact ExtendedDihedralGroup.ext rfl (by dsimp only; decide)
            apply hz2_odd (r' := 3)
            rw [sq, Equiv.Perm.mul_apply, h1, hy2_w, hw_aff_even (.inr rfl), hy1_app]
            exact ExtendedDihedralGroup.ext (by dsimp only [s2]; ring) (by dsimp only; decide)
          have hz3 : (z₂ ⟨0, 3⟩).rotExp = -(s0 - lam⁻¹ * s3) := by
            have h1 : y₂' ⟨0, 3⟩ = ⟨-s3, 0⟩ := by
              rw [hy2_w, hw_pt 3, hy1_app]
              exact ExtendedDihedralGroup.ext rfl (by dsimp only; decide)
            apply hz2_odd (r' := 1)
            rw [sq, Equiv.Perm.mul_apply, h1, hy2_w, hw_aff_even (.inl rfl), hy1_app]
            exact ExtendedDihedralGroup.ext (by dsimp only [s0]; ring) (by dsimp only; decide)
          right; rw [hz1, hz3] at hb13
          have hlin : s2 - lam⁻¹ * s1 = s0 - lam⁻¹ * s3 := neg_inj.mp hb13
          have hlin2 : lam⁻¹ * s3 - lam⁻¹ * s1 = -(s2 - s0) := by
            calc lam⁻¹ * s3 - lam⁻¹ * s1
                = (s2 - lam⁻¹ * s1) - (s0 - lam⁻¹ * s3) - (s2 - s0) := by ring
              _ = (s0 - lam⁻¹ * s3) - (s0 - lam⁻¹ * s3) - (s2 - s0) := by rw [hlin]
              _ = -(s2 - s0) := by ring
          calc s3 - s1 = lam * (lam⁻¹ * s3 - lam⁻¹ * s1) := by
                rw [mul_sub, ← mul_assoc, ← mul_assoc,
                  mul_inv_cancel₀ hlam, one_mul, one_mul]
            _ = lam * (-(s2 - s0)) := by rw [hlin2]
            _ = -lam * (s2 - s0) := by ring
        · have hy2_w (g : G) : y₂' g = y₁⁻¹ (w g) := by
            rw [show w = y₁ * y₂' from ite_eq_right h0]; simp [Equiv.Perm.mul_apply]
          have hz1 : (z₂ ⟨0, 1⟩).rotExp = -(s0 - lam⁻¹ * s1) := by
            have h1 : y₂' ⟨0, 1⟩ = ⟨-s1, 0⟩ := by
              rw [hy2_w, hw_pt 1, hy1_inv_app]
              exact ExtendedDihedralGroup.ext rfl (by dsimp only; decide)
            apply hz2_odd (r' := 3)
            rw [sq, Equiv.Perm.mul_apply, h1, hy2_w, hw_aff_even (.inl rfl), hy1_inv_app]
            exact ExtendedDihedralGroup.ext (by dsimp only [s0]; ring) (by dsimp only; decide)
          have hz3 : (z₂ ⟨0, 3⟩).rotExp = -(s2 - lam⁻¹ * s3) := by
            have h1 : y₂' ⟨0, 3⟩ = ⟨-s3, 2⟩ := by
              rw [hy2_w, hw_pt 3, hy1_inv_app]
              exact ExtendedDihedralGroup.ext rfl (by dsimp only; decide)
            apply hz2_odd (r' := 1)
            rw [sq, Equiv.Perm.mul_apply, h1, hy2_w, hw_aff_even (.inr rfl), hy1_inv_app]
            exact ExtendedDihedralGroup.ext (by dsimp only [s2]; ring) (by dsimp only; decide)
          left; rw [hz1, hz3] at hb13
          have hlin : s0 - lam⁻¹ * s1 = s2 - lam⁻¹ * s3 := neg_inj.mp hb13
          have hlin2 : lam⁻¹ * s1 - lam⁻¹ * s3 = -(s2 - s0) := by
            calc lam⁻¹ * s1 - lam⁻¹ * s3
                = (s2 - lam⁻¹ * s3) - (s0 - lam⁻¹ * s1) - (s2 - s0) := by ring
              _ = (s2 - lam⁻¹ * s3) - (s2 - lam⁻¹ * s3) - (s2 - s0) := by rw [hlin]
              _ = -(s2 - s0) := by ring
          calc s3 - s1 = (-lam) * (lam⁻¹ * s1 - lam⁻¹ * s3) := by
                rw [neg_mul, mul_sub, ← mul_assoc, ← mul_assoc,
                  mul_inv_cancel₀ hlam, one_mul, one_mul]; ring
            _ = (-lam) * (-(s2 - s0)) := by rw [hlin2]
            _ = lam * (s2 - s0) := by ring
      have hdiag2 (x : ZMod p) : (⟨x, 2⟩ : G) ∈ S ↔ ⟨lam * x, 2⟩ ∈ S := by
        have h02_w_pos (d : ZMod p) : (⟨d, 2⟩ : G) ∈ S ↔ ⟨(s2 - s0) + lam⁻¹ * d, 2⟩ ∈ S := by
          have hadj := hwA ⟨0, 0⟩ ⟨d, 2⟩
          simp only [Digraph.cayley_adj, hw_aff_even (.inr rfl) d] at hadj
          have h0d : ((⟨0, 0⟩ : G)⁻¹ * ⟨d, 2⟩) = ⟨d, 2⟩ := by ext <;> simp
          have hwd : ((w ⟨0, 0⟩)⁻¹ * ⟨(w ⟨0, 2⟩).rotExp + lam⁻¹ * d, 2⟩) =
              ⟨(s2 - s0) + lam⁻¹ * d, 2⟩ := by
            have hw0 : w ⟨0, 0⟩ = (⟨s0, 0⟩ : ExtendedDihedralGroup p) := hw_pt 0
            rw [hw0]; ext
            · change (-signAct 0 s0) + signAct (-0) ((w ⟨0, 2⟩).rotExp + lam⁻¹ * d) =
                (s2 - s0) + lam⁻¹ * d
              simp only [neg_zero, signAct_def, true_or, ↓reduceIte, s2]; ring
            · change (-0 : ZMod 4) + 2 = 2; decide
          rw [h0d, hwd] at hadj; exact hadj.symm
        have h02_w_neg (d : ZMod p) : (⟨d, 2⟩ : G) ∈ S ↔ ⟨-(s2 - s0) + lam⁻¹ * d, 2⟩ ∈ S := by
          have hadj := hwA ⟨0, 2⟩ ⟨d, 0⟩
          simp only [Digraph.cayley_adj, hw_aff_even (.inl rfl) d] at hadj
          have h2d : ((⟨0, 2⟩ : G)⁻¹ * ⟨d, 0⟩) = ⟨d, 2⟩ := by
            ext
            · change -signAct 2 0 + signAct 2 d = d; simp [signAct_def]
            · change (-2 : ZMod 4) + 0 = 2; decide
          have hwd : ((w ⟨0, 2⟩)⁻¹ * ⟨(w ⟨0, 0⟩).rotExp + lam⁻¹ * d, 0⟩) =
              ⟨-(s2 - s0) + lam⁻¹ * d, 2⟩ := by
            have hw2 : w ⟨0, 2⟩ = (⟨s2, 2⟩ : ExtendedDihedralGroup p) := hw_pt 2
            rw [hw2]; ext
            · change -signAct 2 s2 + signAct 2 ((w ⟨0, 0⟩).rotExp + lam⁻¹ * d) =
                -(s2 - s0) + lam⁻¹ * d
              simp only [signAct_def, or_true, ↓reduceIte, s0]; ring
            · change (-2 : ZMod 4) + 0 = 2; decide
          rw [h2d, hwd] at hadj; exact hadj.symm
        by_cases hc : s2 - s0 = 0
        · have h := (h02_w_pos (lam * x)).symm
          rw [hc, zero_add, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul] at h; exact h
        · have hstep2 : ∀ d : ZMod p, (⟨d, 2⟩ : G) ∈ S ↔ ⟨d + 2 * (s2 - s0), 2⟩ ∈ S := fun d ↦ by
            have h1 := (h02_w_neg (lam * (d + (s2 - s0)))).symm
            have h2 := h02_w_pos (lam * (d + (s2 - s0)))
            rw [← mul_assoc, inv_mul_cancel₀ hlam, one_mul] at h1 h2
            rw [show -(s2 - s0) + (d + (s2 - s0)) = d by ring] at h1
            rw [show (s2 - s0) + (d + (s2 - s0)) = d + 2 * (s2 - s0) by ring] at h2
            exact h1.trans h2
          have h2_ne : (2 : ZMod p) ≠ 0 := by
            intro h20; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
            have hle := Nat.le_of_dvd (by decide) hdvd
            have h2le := hp.two_le
            have hp2 : p ≠ 2 := by rintro rfl; exact Nat.not_odd_iff_even.mpr even_two hodd
            omega
          have hδ_ne : 2 * (s2 - s0) ≠ 0 := mul_ne_zero h2_ne hc
          let m : ℕ := ((lam * x - x) * (2 * (s2 - s0))⁻¹).val
          have hm : x + (m : ZMod p) * (2 * (s2 - s0)) = lam * x := by
            rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hδ_ne, mul_one]; ring
          have hiter : ∀ k : ℕ, (⟨x, 2⟩ : G) ∈ S ↔ ⟨x + (k : ZMod p) * (2 * (s2 - s0)), 2⟩ ∈ S := by
            intro k; induction k with
            | zero => simp
            | succ k ih =>
              rw [ih, hstep2]; convert Iff.rfl using 2
              exact ExtendedDihedralGroup.ext (by push_cast; ring) rfl
          simpa only [hm] using hiter m
      let τ_scale : Equiv.Perm G :=
        { toFun := fun g ↦
            ⟨if g.stepExp = 1 ∨ g.stepExp = 3 then lam * g.rotExp else g.rotExp, g.stepExp⟩
          invFun := fun g ↦
            ⟨if g.stepExp = 1 ∨ g.stepExp = 3 then lam⁻¹ * g.rotExp else g.rotExp, g.stepExp⟩
          left_inv := fun ⟨i, r⟩ ↦ ExtendedDihedralGroup.ext
            (by by_cases h : r = 1 ∨ r = 3 <;> simp [h, ← mul_assoc, inv_mul_cancel₀ hlam]) rfl
          right_inv := fun ⟨i, r⟩ ↦ ExtendedDihedralGroup.ext
            (by by_cases h : r = 1 ∨ r = 3 <;> simp [h, ← mul_assoc, mul_inv_cancel₀ hlam]) rfl }
      have hτ_scaleA : τ_scale ∈ A := by
        intro ⟨x1, x2⟩ ⟨y1, y2⟩; simp only [Digraph.cayley_adj]
        by_cases hpar : (x2 = 0 ∨ x2 = 2) ↔ ¬(y2 = 0 ∨ y2 = 2)
        · have h2 (a b : ZMod p) : ((⟨a, x2⟩ : G)⁻¹ * ⟨b, y2⟩) ∈ S ↔
              (-signAct x2 a + signAct x2 b) ∈ sliceSet S y2 x2 := by
            simp only [mem_sliceSet, inv_mk, mk_mul_mk, signAct_neg_left, sub_eq_add_neg]
            rw [add_comm y2 (-x2)]
          let rx := (τ_scale ⟨x1, x2⟩).rotExp
          let ry := (τ_scale ⟨y1, y2⟩).rotExp
          have htx : τ_scale ⟨x1, x2⟩ = (⟨rx, x2⟩ : G) := rfl
          have hty : τ_scale ⟨y1, y2⟩ = (⟨ry, y2⟩ : G) := rfl
          rw [htx, hty, h2 rx ry, h2 x1 y1]
          rcases hcross_slices y2 x2 (zmod4_par_symm x2 y2 hpar) with h | h <;>
            simp [h]
        · have hodd_iff := zmod4_odd_iff_of_not_par x2 y2 hpar
          by_cases hxodd : x2 = 1 ∨ x2 = 3
          · have hyodd : y2 = 1 ∨ y2 = 3 := hodd_iff.mp hxodd
            have hτx : τ_scale ⟨x1, x2⟩ = ⟨lam * x1, x2⟩ := by simp [τ_scale, hxodd]
            have hτy : τ_scale ⟨y1, y2⟩ = ⟨lam * y1, y2⟩ := by simp [τ_scale, hyodd]
            have hprod1 : ((⟨lam * x1, x2⟩ : ExtendedDihedralGroup p)⁻¹ * ⟨lam * y1, y2⟩) =
                ⟨lam * (-signAct x2 x1 + signAct x2 y1), y2 - x2⟩ := by
              ext
              · simp only [inv_mk, mk_mul_mk, signAct_neg_left, mul_comm lam, signAct_mul]; ring
              · simp [sub_eq_add_neg, add_comm]
            have hprod2 : ((⟨x1, x2⟩ : G)⁻¹ * ⟨y1, y2⟩) =
                ⟨-signAct x2 x1 + signAct x2 y1, y2 - x2⟩ := by
              ext
              · simp only [inv_mk, mk_mul_mk, signAct_neg_left]
              · simp [sub_eq_add_neg, add_comm]
            rw [hτx, hτy, hprod1, hprod2]
            rcases zmod4_sub_even_of_not_par x2 y2 hpar with hd0 | hd2
            · rw [hd0]; exact (hdiag0 _).symm
            · rw [hd2]; exact (hdiag2 _).symm
          · have hyodd : ¬(y2 = 1 ∨ y2 = 3) := mt hodd_iff.mpr hxodd
            have heq : (τ_scale ⟨x1, x2⟩)⁻¹ * τ_scale ⟨y1, y2⟩ =
                (⟨x1, x2⟩ : G)⁻¹ * ⟨y1, y2⟩ := by
              simp only [τ_scale, Equiv.coe_fn_mk, hxodd, hyodd, ↓reduceIte]
            rw [heq]
      refine ⟨⟨τ_scale, hτ_scaleA⟩, ⟨α.val, ?_⟩⟩
      dsimp only [x₁]; rw [mulLeft_a_eq_blockHom, blockHom_zsmul]; ext ⟨i, j⟩
      · rw [blockHom_apply, Pi.smul_apply, zsmul_eq_mul, mul_one, Int.cast_natCast,
          ZMod.natCast_zmod_val]
        change i + α = (τ_scale (x₂' (τ_scale⁻¹ ⟨i, j⟩))).rotExp
        rw [← hc₂_block]; symm
        have hinv_ij : τ_scale⁻¹ ⟨i, j⟩ =
            ⟨if j = 1 ∨ j = 3 then lam⁻¹ * i else i, j⟩ := rfl
        rw [hinv_ij, blockHom_apply]
        change (if j = 1 ∨ j = 3 then lam * ((if j = 1 ∨ j = 3 then lam⁻¹ * i else i) + c₂ j)
          else (if j = 1 ∨ j = 3 then lam⁻¹ * i else i) + c₂ j) = i + α
        by_cases hj : j = 1 ∨ j = 3
        · have hc_j : c₂ j = β := by rcases hj with rfl | rfl <;> simp [β, hc13]
          simp only [hj, ↓reduceIte, hc_j, lam]
          calc α * β⁻¹ * (lam⁻¹ * i + β) = (lam * lam⁻¹) * i + α * (β⁻¹ * β) := by
                dsimp only [lam]; ring
            _ = i + α := by rw [mul_inv_cancel₀ hlam, inv_mul_cancel₀ hβ]; ring
        · have hc_j : c₂ j = α := by
            fin_cases j
            · rfl
            · exact absurd (Or.inl rfl) hj
            · exact hc02.symm
            · exact absurd (Or.inr rfl) hj
          simp only [hj, ↓reduceIte, hc_j]
      · rw [blockHom_apply]
        change j = (τ_scale (x₂' (τ_scale⁻¹ ⟨i, j⟩))).stepExp
        rw [← hc₂_block]; rfl
    · have hslice20 : sliceSet S 2 0 = ∅ ∨ sliceSet S 2 0 = Set.univ := by
        have hneg_mem (d : ZMod p) : (⟨-d, 2⟩ : G) ∈ S ↔
            (-signAct (π₂ 0) (y₂' ⟨0, 0⟩).rotExp +
              signAct (π₂ 0) ((y₂' ⟨0, 2⟩).rotExp - c₂ (π₂ 2) * (c₂ 2)⁻¹ * -d)) ∈
              sliceSet S (π₂ 2) (π₂ 0) := by
          have hadj := hy₂'A ⟨0, 0⟩ ⟨-d, 2⟩
          simp only [Digraph.cayley_adj] at hadj
          rw [hy₂'_affine 0 0, hy₂'_affine (-d) 2] at hadj
          rw [show ((⟨0, 0⟩ : G)⁻¹ * ⟨-d, 2⟩) = ⟨-d, 2⟩ by ext <;> simp] at hadj
          simp only [inv_mk, mk_mul_mk, signAct_neg_left, mul_zero, sub_zero] at hadj
          have hstep_sub : -π₂ 0 + π₂ 2 = π₂ 2 - π₂ 0 := by rw [sub_eq_add_neg, add_comm]
          rw [hstep_sub, ← mem_sliceSet] at hadj
          exact hadj.symm
        rcases hcross_slices (π₂ 2) (π₂ 0) (zmod4_par_symm _ _ hcross) with hemp | huniv
        · left; ext d; simp only [Set.mem_empty_iff_false, iff_false]
          intro hd; have h1 := (hneg_mem (-d)).mp (by rwa [neg_neg]); rw [hemp] at h1; exact h1
        · right; ext d; simp only [Set.mem_univ, iff_true]
          have h1 := (hneg_mem (-d)).mpr (by rw [huniv]; trivial); rwa [neg_neg] at h1
      apply hcase3; apply blockHom_range_of_slices; intro a b hab
      by_cases hpar : (a = 0 ∨ a = 2) ↔ ¬(b = 0 ∨ b = 2)
      · exact hcross_slices a b hpar
      · have heq_sl : sliceSet S a b = sliceSet S 2 0 := by
          ext d; simp only [mem_sliceSet, zmod4_sub_eq_two_of_ne_of_not_par a b hab hpar, sub_zero]
        rwa [heq_sl]
  · exact hcase3 hblock

private lemma isDCIGroup_of_prime_ge_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    Group.IsDCIGroup (ExtendedDihedralGroup p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  apply Group.isDCIGroup_of_forall_conj_in_cayleyAutSubgroup
  intro S f_iso hle
  let G := ExtendedDihedralGroup p; let A := Digraph.cayleyAutSubgroup G S
  let R₁ := Group.leftMulSubgroup G
  have hR₁A : R₁ ≤ A := Group.leftMulSubgroup_le_cayleyAutSubgroup G S
  let x₁ : Equiv.Perm G := Equiv.mulLeft (a p); let y₁ : Equiv.Perm G := Equiv.mulLeft (b p)
  have hx₁A : x₁ ∈ A := hR₁A ⟨a p, rfl⟩; have hy₁A : y₁ ∈ A := hR₁A ⟨b p, rfl⟩
  let P₁ : Subgroup (Equiv.Perm G) := Subgroup.zpowers x₁
  have hP₁A : P₁ ≤ A := Subgroup.zpowers_le.mpr hx₁A
  have hx₁_ord : orderOf x₁ = p := by
    change orderOf (Group.mulLeftPermHom G (a p)) = p
    rw [orderOf_injective _ (Group.mulLeftPermHom_injective G), orderOf_a]
  have hy₁_ord : orderOf y₁ = 4 := by
    change orderOf (Group.mulLeftPermHom G (b p)) = 4
    rw [orderOf_injective _ (Group.mulLeftPermHom_injective G), orderOf_b]
  have hconj₁ : y₁⁻¹ * x₁ * y₁ = x₁⁻¹ := by
    have hab_c : (b p)⁻¹ * a p * b p = (a p)⁻¹ := by
      have h1 : (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 := by decide
      have hneg1 : (-1 : ZMod 4) ≠ 0 ∧ (-1 : ZMod 4) ≠ 2 := by decide
      ext
      · simp [a_def, b_def, signAct_def, h1.1, h1.2, hneg1.1, hneg1.2]
      · simp [a_def, b_def]
    have hab_c' : a p * b p = b p * (a p)⁻¹ := by
      rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]; exact hab_c
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    refine Equiv.ext fun g ↦ ?_
    change a p * (b p * g) = b p * ((a p)⁻¹ * g)
    rw [← mul_assoc, ← mul_assoc, hab_c']
  have hP₁_p : IsPGroup p (P₁.subgroupOf A) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP₁A).toEquiv, Nat.card_zpowers, hx₁_ord,
      pow_one])
  obtain ⟨Q₀, hP₁_le_Q₀⟩ := hP₁_p.exists_le_sylow
  have hQ₀_le_block : Q₀.map A.subtype ≤ (blockHom p).range :=
    isPGroup_le_blockRange hp h5 (Q₀.isPGroup.map A.subtype)
      ⟨⟨x₁, hx₁A⟩, hP₁_le_Q₀ (Subgroup.mem_subgroupOf.mpr (Subgroup.mem_zpowers x₁)), rfl⟩
  let x₂ : Equiv.Perm G := f_iso⁻¹ * x₁ * f_iso; let y₂ : Equiv.Perm G := f_iso⁻¹ * y₁ * f_iso
  have hx₂A : x₂ ∈ A := hle ⟨x₁, ⟨a p, rfl⟩, rfl⟩; have hy₂A : y₂ ∈ A := hle ⟨y₁, ⟨b p, rfl⟩, rfl⟩
  let P₂ : Subgroup (Equiv.Perm G) := Subgroup.zpowers x₂
  have hP₂A : P₂ ≤ A := Subgroup.zpowers_le.mpr hx₂A
  have hx₂_ord : orderOf x₂ = p := by
    change orderOf ((MulAut.conj f_iso⁻¹).toMonoidHom x₁) = p
    rw [orderOf_injective (MulAut.conj f_iso⁻¹).toMonoidHom (MulAut.conj f_iso⁻¹).injective,
      hx₁_ord]
  have hP₂_p : IsPGroup p (P₂.subgroupOf A) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP₂A).toEquiv, Nat.card_zpowers, hx₂_ord,
      pow_one])
  obtain ⟨Q₂, hP₂_le_Q₂⟩ := hP₂_p.exists_le_sylow
  have : Finite (Sylow p A) :=
    Finite.of_injective (fun Q : Sylow p A ↦ (Q : Set A)) SetLike.coe_injective
  obtain ⟨ψ₀, hψ₀⟩ := MulAction.exists_smul_eq A Q₂ Q₀
  let τ_conj : Equiv.Perm G := ψ₀.1 * f_iso⁻¹
  let x₂' : Equiv.Perm G := MulAut.conj τ_conj x₁; let y₂' : Equiv.Perm G := MulAut.conj τ_conj y₁
  have hx₂'_eq : x₂' = ψ₀.1 * x₂ * ψ₀.1⁻¹ := by simp [x₂', x₂, τ_conj, MulAut.conj_apply, mul_assoc]
  have hy₂'_eq : y₂' = ψ₀.1 * y₂ * ψ₀.1⁻¹ := by simp [y₂', y₂, τ_conj, MulAut.conj_apply, mul_assoc]
  have hx₂'A : x₂' ∈ A := hx₂'_eq ▸ A.mul_mem (A.mul_mem ψ₀.2 hx₂A) (A.inv_mem ψ₀.2)
  have hy₂'A : y₂' ∈ A := hy₂'_eq ▸ A.mul_mem (A.mul_mem ψ₀.2 hy₂A) (A.inv_mem ψ₀.2)
  have hx₂'_Q₀ : x₂' ∈ Q₀.map A.subtype := by
    have hcoe : ((ψ₀ • Q₂ : Sylow p A) : Set A) = MulAut.conj ψ₀ • (Q₂ : Set A) :=
      Sylow.coe_smul
    have hsmul : MulAut.conj ψ₀ • (⟨x₂, hx₂A⟩ : A) ∈ (ψ₀ • Q₂ : Sylow p A) := by
      change MulAut.conj ψ₀ • (⟨x₂, hx₂A⟩ : A) ∈ ((ψ₀ • Q₂ : Sylow p A) : Set A)
      rw [hcoe]
      exact Set.smul_mem_smul_set
        (hP₂_le_Q₂ (Subgroup.mem_subgroupOf.mpr (Subgroup.mem_zpowers x₂)))
    rw [← hψ₀]
    exact ⟨MulAut.conj ψ₀ • (⟨x₂, hx₂A⟩ : A), hsmul, hx₂'_eq.symm⟩
  obtain ⟨c₂_mul, hc₂_eq⟩ := hQ₀_le_block hx₂'_Q₀
  let c₂ : ZMod 4 → ZMod p := c₂_mul.toAdd
  have hc₂_block : blockHom p (Multiplicative.ofAdd c₂) = x₂' := hc₂_eq
  have hy₂'_ord : orderOf y₂' = 4 := by
    change orderOf ((MulAut.conj τ_conj).toMonoidHom y₁) = 4
    rw [orderOf_injective (MulAut.conj τ_conj).toMonoidHom (MulAut.conj τ_conj).injective, hy₁_ord]
  have hconj₂' : y₂'⁻¹ * x₂' * y₂' = x₂'⁻¹ := by
    dsimp only [x₂', y₂']; rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, hconj₁]
  have hconj₂'_fwd : y₂' * x₂' * y₂'⁻¹ = x₂'⁻¹ := forward_conj_inv_of_backward hconj₂'
  let P₂' : Subgroup (Equiv.Perm G) := Subgroup.zpowers x₂'
  have horb_P₂' (g : G) : MulAction.orbit P₂' g = {x : G | x.stepExp = g.stepExp} := by
    have hsub : MulAction.orbit P₂' g ⊆ {x : G | x.stepExp = g.stepExp} := by
      rintro _ ⟨⟨_, hk_mem⟩, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk_mem
      change ((x₂' ^ k) g).stepExp = g.stepExp
      rw [← hc₂_block, blockHom_zsmul, blockHom_apply]
    have heq : MulAction.orbit P₂' g = τ_conj '' MulAction.orbit P₁ (τ_conj⁻¹ g) := by
      ext x; simp only [MulAction.mem_orbit_iff, Set.mem_image]; constructor
      · rintro ⟨⟨_, hk_mem⟩, rfl⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk_mem
        refine ⟨(x₁ ^ k) (τ_conj⁻¹ g), ⟨⟨x₁ ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, rfl⟩, ?_⟩
        dsimp only [Subgroup.smul_def, Equiv.Perm.smul_def, x₂']
        rw [← map_zpow]; simp [MulAut.conj_apply]
      · rintro ⟨y, ⟨⟨_, hk_mem⟩, rfl⟩, rfl⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk_mem
        refine ⟨⟨x₂' ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
        dsimp only [Subgroup.smul_def, Equiv.Perm.smul_def, x₂']
        rw [← map_zpow]; simp [MulAut.conj_apply]
    have hcard_orb : Nat.card (MulAction.orbit P₂' g) = p := by
      rw [heq, Nat.card_image_of_injective τ_conj.injective, orbit_zpowers_a_eq, natCard_fiber]
    exact Set.eq_of_subset_of_card_le hsub
      (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_orb,
        natCard_fiber])
  have hcj_ne (j : ZMod 4) : c₂ j ≠ 0 := fun hcj0 ↦ by
    have hfix : x₂' ⟨0, j⟩ = ⟨0, j⟩ := by
      rw [← hc₂_block, blockHom_apply]
      exact ExtendedDihedralGroup.ext (by simp [hcj0]) rfl
    have hmem1 : (⟨1, j⟩ : G) ∈ MulAction.orbit P₂' ⟨0, j⟩ := by rw [horb_P₂']; rfl
    obtain ⟨⟨_, hk_mem⟩, hk⟩ := MulAction.mem_orbit_iff.mp hmem1
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk_mem
    have hzpow : ∀ n : ℤ, (x₂' ^ n) ⟨0, j⟩ = ⟨0, j⟩ := fun n ↦ by
      induction n using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
      | pred n ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm, ih]
    change (x₂' ^ k) ⟨0, j⟩ = ⟨1, j⟩ at hk
    rw [hzpow k] at hk; exact one_ne_zero (congrArg rotExp hk).symm
  have hstep_of_inv {z : Equiv.Perm G} (hz : z * x₂' * z⁻¹ = x₂'⁻¹) (i : ZMod p) (j : ZMod 4) :
      (z ⟨i, j⟩).stepExp = (z ⟨0, j⟩).stepExp := by
    have hmem_ij : (⟨i, j⟩ : G) ∈ MulAction.orbit P₂' ⟨0, j⟩ := by rw [horb_P₂']; rfl
    obtain ⟨⟨_, hk_mem⟩, hk⟩ := MulAction.mem_orbit_iff.mp hmem_ij
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk_mem
    change (x₂' ^ k) ⟨0, j⟩ = ⟨i, j⟩ at hk
    have hconj_k : z * x₂' ^ k * z⁻¹ = (x₂'⁻¹) ^ k := by
      have h1 : (z * x₂' * z⁻¹) ^ k = z * x₂' ^ k * z⁻¹ :=
        (map_zpow (MulAut.conj z) x₂' k).symm
      rw [← h1, hz]
    have heq : z ⟨i, j⟩ = ((x₂'⁻¹) ^ k) (z ⟨0, j⟩) := by
      rw [← hk, ← hconj_k]; simp [Equiv.Perm.mul_apply]
    have hinv : (x₂' ^ k) (((x₂'⁻¹) ^ k) (z ⟨0, j⟩)) = z ⟨0, j⟩ := by
      rw [inv_zpow, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have hblk (y : G) : ((x₂' ^ k) y).stepExp = y.stepExp := by
      rw [← hc₂_block, blockHom_zsmul, blockHom_apply]
    rw [heq]
    exact (hblk (((x₂'⁻¹) ^ k) (z ⟨0, j⟩))).symm.trans (congrArg stepExp hinv)
  let π₂ : Equiv.Perm (ZMod 4) := fiberPerm y₂' (hstep_of_inv hconj₂'_fwd) (hstep_of_inv hconj₂')
  have hπ₂_pow (m : ℕ) (j : ZMod 4) : ((y₂' ^ m) ⟨0, j⟩).stepExp = (π₂ ^ m) j := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      have h1 : (y₂' ^ m) ⟨0, j⟩ = ⟨((y₂' ^ m) ⟨0, j⟩).rotExp, (π₂ ^ m) j⟩ :=
        ExtendedDihedralGroup.ext rfl ih
      rw [h1, hstep_of_inv hconj₂'_fwd]; rfl
  have hπ₂_four : π₂ ^ 4 = 1 := by
    ext j; have hp4 : y₂' ^ 4 = 1 := hy₂'_ord ▸ pow_orderOf_eq_one y₂'
    have h4 : ((y₂' ^ 4) ⟨0, j⟩).stepExp = j := by rw [hp4]; rfl
    exact (hπ₂_pow 4 j).symm.trans h4
  have hπ₂_two : π₂ ^ 2 ≠ 1 := fun h2 ↦ by
    have hsurj (j : ZMod 4) : ∃ m : Fin 4, (π₂ ^ m.val) 0 = j := by
      let g : G := (τ_conj⁻¹ ⟨0, j⟩) * (τ_conj⁻¹ ⟨0, 0⟩)⁻¹
      have hrg : Equiv.mulLeft g (τ_conj⁻¹ ⟨0, 0⟩) = τ_conj⁻¹ ⟨0, j⟩ := by
        simp [g]
      have hrg' : MulAut.conj τ_conj (Equiv.mulLeft g) ⟨0, 0⟩ = ⟨0, j⟩ := by
        simpa [MulAut.conj_apply] using congrArg τ_conj hrg
      have hg_decomp : g = a p ^ g.rotExp.val * b p ^ g.stepExp.val := by ext <;> simp
      have hconj_decomp : MulAut.conj τ_conj (Equiv.mulLeft g) =
          x₂' ^ g.rotExp.val * y₂' ^ g.stepExp.val := by
        have hml_mul (u v : G) : Equiv.mulLeft (u * v) = Equiv.mulLeft u * Equiv.mulLeft v :=
          Equiv.ext fun x ↦ mul_assoc u v x
        have hml_pow (u : G) (n : ℕ) : Equiv.mulLeft (u ^ n) = (Equiv.mulLeft u) ^ n := by
          induction n with
          | zero => refine Equiv.ext fun x ↦ ?_; simp
          | succ n ih => rw [pow_succ, hml_mul, ih, pow_succ]
        have hmul : Equiv.mulLeft g = x₁ ^ g.rotExp.val * y₁ ^ g.stepExp.val := by
          rw [congrArg Equiv.mulLeft hg_decomp, hml_mul, hml_pow, hml_pow]
        rw [hmul, map_mul, map_pow, map_pow]
      have hstep := congrArg stepExp hrg'
      rw [hconj_decomp, Equiv.Perm.mul_apply, ← hc₂_block, blockHom_nsmul] at hstep
      change ((y₂' ^ g.stepExp.val) ⟨0, 0⟩).stepExp = j at hstep
      rw [hπ₂_pow] at hstep
      exact ⟨⟨g.stepExp.val, g.stepExp.val_lt⟩, hstep⟩
    obtain ⟨m₂, hm₂⟩ := hsurj 2; obtain ⟨m₃, hm₃⟩ := hsurj 3
    fin_cases m₂ <;> fin_cases m₃ <;>
      simp only [pow_zero, pow_one, Equiv.Perm.coe_one, id_eq, show π₂ ^ 3 = π₂ ^ 2 * π₂ from rfl,
        Equiv.Perm.coe_mul, Function.comp_apply, h2] at hm₂ hm₃ <;>
      (first
        | exact absurd (congrArg ZMod.val hm₂) (by decide)
        | exact absurd (congrArg ZMod.val hm₃) (by decide)
        | (rw [hm₂] at hm₃; exact absurd (congrArg ZMod.val hm₃) (by decide)))
  have hy₂'_affine (i : ZMod p) (j : ZMod 4) :
      y₂' ⟨i, j⟩ = ⟨(y₂' ⟨0, j⟩).rotExp - c₂ (π₂ j) * (c₂ j)⁻¹ * i, π₂ j⟩ := by
    have hyx_pow (n : ℕ) : y₂' * x₂' ^ n = (x₂'⁻¹) ^ n * y₂' := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hyx1 : y₂' * x₂' = x₂'⁻¹ * y₂' := by
          calc y₂' * x₂' = (y₂' * x₂' * y₂'⁻¹) * y₂' := by simp [mul_assoc]
            _ = x₂'⁻¹ * y₂' := by rw [hconj₂'_fwd]
        calc y₂' * x₂' ^ (n + 1) = (y₂' * x₂' ^ n) * x₂' := by rw [pow_succ, mul_assoc]
          _ = (x₂'⁻¹) ^ n * (y₂' * x₂') := by rw [ih, mul_assoc]
          _ = (x₂'⁻¹) ^ (n + 1) * y₂' := by rw [hyx1, pow_succ, mul_assoc]
    let n : ℕ := (i * (c₂ j)⁻¹).val
    have hn : (n : ZMod p) * c₂ j = i := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ (hcj_ne j), mul_one]
    have hxpow : (x₂' ^ n) ⟨0, j⟩ = ⟨i, j⟩ := by
      rw [← hc₂_block, blockHom_nsmul, blockHom_apply]
      exact ExtendedDihedralGroup.ext (by simp [nsmul_eq_mul, hn]) rfl
    have heq := DFunLike.congr_fun (hyx_pow n) ⟨0, j⟩
    simp only [Equiv.Perm.mul_apply, hxpow] at heq
    rw [heq, ← hc₂_block, ← map_inv, ← ofAdd_neg, blockHom_nsmul, blockHom_apply]
    have hst : (y₂' ⟨0, j⟩).stepExp = π₂ j := rfl
    ext
    · simp only [Pi.smul_apply, Pi.neg_apply, nsmul_eq_mul, sub_eq_add_neg]
      have hcancel : c₂ (π₂ j) * (c₂ j)⁻¹ * i = (n : ZMod p) * c₂ (π₂ j) := by
        calc c₂ (π₂ j) * (c₂ j)⁻¹ * i
            = c₂ (π₂ j) * ((c₂ j)⁻¹ * ((n : ZMod p) * c₂ j)) := by rw [hn, mul_assoc]
          _ = c₂ (π₂ j) * ((n : ZMod p) * ((c₂ j)⁻¹ * c₂ j)) := by
              rw [mul_left_comm (c₂ j)⁻¹]
          _ = (n : ZMod p) * c₂ (π₂ j) := by
              rw [inv_mul_cancel₀ (hcj_ne j), mul_one, mul_comm]
      rw [hst, mul_neg, hcancel]
    · rfl
  obtain ⟨ψ₁, hψ₁⟩ := exists_conj_zpowers_a hp hodd hx₂'A hy₂'A hc₂_block hcj_ne
    hπ₂_four hπ₂_two hπ₂_pow hy₂'_affine
  have hψ₁' : (ψ₁ * ψ₀).1 * (f_iso⁻¹ * Equiv.mulLeft (a p) * f_iso) * (ψ₁ * ψ₀).1⁻¹ ∈
      Subgroup.zpowers (Equiv.mulLeft (a p)) := by
    simpa [x₂', x₂, τ_conj, MulAut.conj_apply, mul_assoc] using hψ₁
  exact exists_conj_leftMulSubgroup_of_conj_zpowers_a hp (by omega) hle hψ₁'

end ExtendedDihedralPrimeGeFive

/-- For every odd prime `p`, `ExtendedDihedralGroup p` of order `4 * p` is a DCI-group. -/
theorem isDCIGroup_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Group.IsDCIGroup (ExtendedDihedralGroup p) := by
  have hge3 : 3 ≤ p := by obtain ⟨k, rfl⟩ := hodd; have := hp.two_le; omega
  rcases eq_or_lt_of_le hge3 with rfl | hgt3
  · exact isDCIGroup_three
  · exact isDCIGroup_of_prime_ge_five hp (by obtain ⟨k, rfl⟩ := hodd; omega)

/-- For every odd prime `p`, `ExtendedDihedralGroup p` of order `4 * p` is a CI-group. -/
theorem isCIGroup_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Group.IsCIGroup (ExtendedDihedralGroup p) := (isDCIGroup_of_prime hp hodd).isCIGroup

end ExtendedDihedralGroup
