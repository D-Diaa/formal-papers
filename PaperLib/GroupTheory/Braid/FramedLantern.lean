module

public import PaperLib.GroupTheory.Braid.FramedBraid

import Mathlib.Tactic.Group

/-!
# Framed Prefix Inclusion and Strand-Doubling Cabling on Pure Framed Braids

Framed prefix inclusion `framedPrefixIncl` and the wreath-product strand-doubling cabling
homomorphism for Artin braid groups and pure framed braid groups, establishing the ribbon-twist
sliding identity, pure-braid cabling formulas for prefix full twists, and preservation of positive
Dehn twists and positive Dehn-twist factorizations. Re-exports
`PaperLib.GroupTheory.Braid.FramedBraid` (framed braid groups, lantern and daisy relations, and
framing-sum obstructions).

## Main declarations

- `framedPrefixIncl`, `framedPrefixIncl_bdyTwist`, `framedPrefixIncl_stdTwist`,
  `framedPrefixIncl_mem_pure`, `framedPrefixIncl_preserves_isPositiveDehnTwist`,
  `framedPrefixIncl_preserves_hasPositiveFactorization`
- `permActionBraid`, `CableTarget`, `cableWreathHom`, `cableWreathHom_right`,
  `cableWreath_ribbon_slide`
- `pureCableHom`, `pureCableHom_def`, `pureCableHom_mem_pureSubgroup`,
  `pureCableHom_prefixFullTwist_of_lt`, `pureCableHom_prefixFullTwist_of_le`,
  `pureCableHom_prefixFullTwist`
- `framedCableHom`, `framedCableHom_bdyTwist_eq`, `framedCableHom_bdyTwist_lt`,
  `framedCableHom_bdyTwist_gt`, `framedCableHom_stdTwist_of_lt`, `framedCableHom_stdTwist_of_le`,
  `framedCableHom_preserves_isPositiveDehnTwist`,
  `framedCableHom_preserves_hasPositiveFactorization`
-/

public section

namespace TauCeti.BraidGroup

open Multiplicative (ofAdd toAdd)

private lemma perm_apply_inv {α : Type*} (π : Equiv.Perm α) (x : α) : π (π⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply {α : Type*} (π : Equiv.Perm α) (x : α) : π⁻¹ (π x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-! ### 1. Framed Prefix Inclusion -/

section FramedPrefixInclusion

/-- Prefix inclusion of framed braid groups `FramedBraid m →* FramedBraid n` (`m ≤ n`). -/
def framedPrefixIncl (m n : ℕ) (h : m ≤ n) : FramedBraid m →* FramedBraid n where
  toFun x := ⟨fun i ↦ if hi : i.1 < m then x.left ⟨i.1, hi⟩ else 1, prefixIncl m n h x.right⟩
  map_one' := by
    ext i
    · simp only [SemidirectProduct.one_left, Pi.one_apply]; split_ifs <;> rfl
    · simp
  map_mul' x y := by
    ext i
    · simp only [SemidirectProduct.mul_left, Pi.mul_apply, permAction_apply, toAdd_mul]
      have hinv : (permHom n (prefixIncl m n h x.right))⁻¹ i =
          if hi : i.1 < m then ⟨((permHom m x.right)⁻¹ ⟨i.1, hi⟩).1, by omega⟩ else i := by
        simpa only [← map_inv] using permHom_prefixIncl h x.right⁻¹ i
      rw [hinv]; by_cases hi : i.1 < m <;> simp [hi]
    · simp

/-- `framedPrefixIncl m n h` maps `bdyTwist m j` to `bdyTwist n ⟨j.1, _⟩`. -/
theorem framedPrefixIncl_bdyTwist {m n : ℕ} (h : m ≤ n) (j : Fin m) :
    framedPrefixIncl m n h (bdyTwist m j) = bdyTwist n ⟨j.1, by omega⟩ := by
  ext i
  · simp only [framedPrefixIncl, MonoidHom.coe_mk, OneHom.coe_mk, bdyTwist_left, Fin.ext_iff]
    have hj := j.isLt; split_ifs <;> first | rfl | omega
  · simp [framedPrefixIncl]

/-- `framedPrefixIncl m n h` preserves standard prefix twists. -/
theorem framedPrefixIncl_stdTwist {m n k : ℕ} (h : m ≤ n) (hk : k ≤ m) :
    framedPrefixIncl m n h (stdTwist m k hk) = stdTwist n k (hk.trans h) := by
  ext i
  · simp only [framedPrefixIncl, MonoidHom.coe_mk, OneHom.coe_mk, stdTwist_left]
    split_ifs <;> first | rfl | omega
  · simp [framedPrefixIncl, prefixFullTwist_def, prefixIncl_trans]

/-- `framedPrefixIncl m n h` preserves membership in the pure framed braid subgroup. -/
theorem framedPrefixIncl_mem_pure {m n : ℕ} (h : m ≤ n) {x : FramedBraid m}
    (hx : x ∈ FramedPureBraid m) : framedPrefixIncl m n h x ∈ FramedPureBraid n :=
  mem_framedPureBraid.mpr (prefixIncl_mem_pureSubgroup h (mem_framedPureBraid.mp hx))

/-- `framedPrefixIncl m n h` preserves positive Dehn twists. -/
theorem framedPrefixIncl_preserves_isPositiveDehnTwist {m n : ℕ} (h : m ≤ n) {x : FramedBraid m}
    (hx : IsPositiveDehnTwist x) : IsPositiveDehnTwist (framedPrefixIncl m n h x) := by
  rcases isPositiveDehnTwist_iff.mp hx with ⟨g, k, hk1, hkm, rfl⟩
  exact isPositiveDehnTwist_iff.mpr ⟨framedPrefixIncl m n h g, k, hk1, hkm.trans h,
    by rw [map_mul, map_mul, map_inv, framedPrefixIncl_stdTwist]⟩

/-- `framedPrefixIncl m n h` preserves positive Dehn-twist factorizations and their length. -/
theorem framedPrefixIncl_preserves_hasPositiveFactorization {m n len : ℕ} (h : m ≤ n)
    {x : FramedBraid m} (hx : HasPositiveFactorization x len) :
    HasPositiveFactorization (framedPrefixIncl m n h x) len := by
  rcases hasPositiveFactorization_iff.mp hx with ⟨factors, hlen, hpos, hprod⟩
  refine hasPositiveFactorization_iff.mpr
    ⟨factors.map (framedPrefixIncl m n h), by rw [List.length_map, hlen], ?_,
      by rw [← map_list_prod, hprod]⟩
  intro t ht; rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
  exact framedPrefixIncl_preserves_isPositiveDehnTwist h (hpos s hs)

end FramedPrefixInclusion

/-! ### 2. Strand-Doubling Cabling Homomorphism on Pure Framed Braids -/

section StrandDoublingCabling

/-- Permutation action of `Equiv.Perm (Fin n)` on tuples `Fin n → BraidGroup (n + 1)`. -/
def permActionBraid (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (Fin n → BraidGroup (n + 1)) :=
  permActionOn (BraidGroup (n + 1)) n

/-- Evaluation of `permActionBraid n π` on a braid tuple `f` at index `j`. -/
@[simp, grind =] theorem permActionBraid_apply (n : ℕ) (π : Equiv.Perm (Fin n))
    (f : Fin n → BraidGroup (n + 1)) (j : Fin n) : permActionBraid n π f j = f (π⁻¹ j) :=
  permActionOn_apply (BraidGroup (n + 1)) n π f j

/-- Target wreath product `(Fin n → BraidGroup (n + 1)) ⋊[permActionBraid n] Equiv.Perm (Fin n)`. -/
abbrev CableTarget (n : ℕ) : Type :=
  (Fin n → BraidGroup (n + 1)) ⋊[permActionBraid n] Equiv.Perm (Fin n)

private def cableGenTuple {n : ℕ} (i : Fin (n - 1)) (j : Fin n) : BraidGroup (n + 1) :=
  if j.1 < i.1 then sigma ⟨i.1 + 1, by omega⟩
  else if j.1 = i.1 then sigma ⟨i.1 + 1, by omega⟩ * sigma ⟨i.1, by omega⟩
  else if j.1 = i.1 + 1 then sigma ⟨i.1, by omega⟩ * sigma ⟨i.1 + 1, by omega⟩
  else sigma ⟨i.1, by omega⟩

private lemma cgt_lt {n : ℕ} {i : Fin (n - 1)} {j : Fin n} (h : j.1 < i.1) :
    cableGenTuple i j = sigma ⟨i.1 + 1, by omega⟩ := by simp only [cableGenTuple, h, ↓reduceIte]

private lemma cgt_eq {n : ℕ} {i : Fin (n - 1)} {j : Fin n} (h : j.1 = i.1) :
    cableGenTuple i j = sigma ⟨i.1 + 1, by omega⟩ * sigma ⟨i.1, by omega⟩ := by
  simp only [cableGenTuple, h, lt_irrefl, ↓reduceIte]

private lemma cgt_succ {n : ℕ} {i : Fin (n - 1)} {j : Fin n} (h : j.1 = i.1 + 1) :
    cableGenTuple i j = sigma ⟨i.1, by omega⟩ * sigma ⟨i.1 + 1, by omega⟩ := by
  simp only [cableGenTuple, h, show ¬i.1 + 1 < i.1 by omega, show i.1 + 1 ≠ i.1 by omega,
    ↓reduceIte]

private lemma cgt_gt {n : ℕ} {i : Fin (n - 1)} {j : Fin n} (h : i.1 + 1 < j.1) :
    cableGenTuple i j = sigma ⟨i.1, by omega⟩ := by
  simp only [cableGenTuple, show ¬j.1 < i.1 by omega, show j.1 ≠ i.1 by omega,
    show j.1 ≠ i.1 + 1 by omega, ↓reduceIte]

private def cableGen {n : ℕ} (i : Fin (n - 1)) : CableTarget n :=
  ⟨cableGenTuple i, transposition i⟩

private lemma tvi_eq {n : ℕ} {i : Fin (n - 1)} {j : Fin n} (h : j.1 = i.1) :
    ((transposition i)⁻¹ j : ℕ) = i.1 + 1 := by
  rw [inv_eq_of_mul_eq_one_right (transposition_mul_self i), val_transposition_apply]; simp [h]

private lemma tvi_succ {n : ℕ} {i : Fin (n - 1)} {j : Fin n} (h : j.1 = i.1 + 1) :
    ((transposition i)⁻¹ j : ℕ) = i.1 := by
  rw [inv_eq_of_mul_eq_one_right (transposition_mul_self i), val_transposition_apply]
  split_ifs <;> omega

private lemma tvi_ne {n : ℕ} {i : Fin (n - 1)} {j : Fin n} (h1 : j.1 ≠ i.1) (h2 : j.1 ≠ i.1 + 1) :
    ((transposition i)⁻¹ j : ℕ) = j.1 := by
  rw [inv_eq_of_mul_eq_one_right (transposition_mul_self i), val_transposition_apply]
  split_ifs <;> omega

private lemma cableGen_comm {n : ℕ} {i k : Fin (n - 1)}
    (h : i.1 + 2 ≤ k.1 ∨ k.1 + 2 ≤ i.1) : cableGen i * cableGen k = cableGen k * cableGen i := by
  wlog hik : i.1 + 2 ≤ k.1 generalizing i k
  · exact (this h.symm (by omega)).symm
  refine SemidirectProduct.ext (funext fun j ↦ ?_) (transposition_mul_transposition_comm h)
  simp only [cableGen, SemidirectProduct.mul_left, Pi.mul_apply, permActionBraid_apply]
  have c00 : Commute (sigma (n := n + 1) ⟨i.1, by omega⟩) (sigma ⟨k.1, by omega⟩) :=
    sigma_mul_sigma_comm (Or.inl (by simp; omega))
  have c01 : Commute (sigma (n := n + 1) ⟨i.1, by omega⟩) (sigma ⟨k.1 + 1, by omega⟩) :=
    sigma_mul_sigma_comm (Or.inl (by simp; omega))
  have c11 : Commute (sigma (n := n + 1) ⟨i.1 + 1, by omega⟩) (sigma ⟨k.1 + 1, by omega⟩) :=
    sigma_mul_sigma_comm (Or.inl (by simp; omega))
  rcases (by omega : j.1 < i.1 ∨ j.1 = i.1 ∨ j.1 = i.1 + 1 ∨ (i.1 + 1 < j.1 ∧ j.1 < k.1) ∨
      j.1 = k.1 ∨ j.1 = k.1 + 1 ∨ k.1 + 1 < j.1) with h1 | h2 | h3 | ⟨h4, h5⟩ | h6 | h7 | h8
  · have hi := tvi_ne (i := i) (j := j) (by omega) (by omega)
    have hk := tvi_ne (i := k) (j := j) (by omega) (by omega)
    rw [cgt_lt h1, cgt_lt (by omega), cgt_lt (by omega), cgt_lt (by omega)]; exact c11.eq
  · have hi := tvi_eq (i := i) h2; have hk := tvi_ne (i := k) (j := j) (by omega) (by omega)
    rw [cgt_eq h2, cgt_lt (by omega), cgt_lt (by omega), cgt_eq (by omega)]
    exact (c11.mul_left c01).eq
  · have hi := tvi_succ (i := i) h3; have hk := tvi_ne (i := k) (j := j) (by omega) (by omega)
    rw [cgt_succ h3, cgt_lt (by omega), cgt_lt (by omega), cgt_succ (by omega)]
    exact (c01.mul_left c11).eq
  · have hi := tvi_ne (i := i) (j := j) (by omega) (by omega)
    have hk := tvi_ne (i := k) (j := j) (by omega) (by omega)
    rw [cgt_gt h4, cgt_lt h5, cgt_lt (by omega), cgt_gt (by omega)]; exact c01.eq
  · have hi := tvi_ne (i := i) (j := j) (by omega) (by omega); have hk := tvi_eq (i := k) h6
    rw [cgt_gt (by omega), cgt_eq h6, cgt_eq (by omega), cgt_gt (by omega)]
    exact (c01.mul_right c00).eq
  · have hi := tvi_ne (i := i) (j := j) (by omega) (by omega); have hk := tvi_succ (i := k) h7
    rw [cgt_gt (by omega), cgt_succ h7, cgt_succ (by omega), cgt_gt (by omega)]
    exact (c00.mul_right c01).eq
  · have hi := tvi_ne (i := i) (j := j) (by omega) (by omega)
    have hk := tvi_ne (i := k) (j := j) (by omega) (by omega)
    rw [cgt_gt (by omega), cgt_gt h8, cgt_gt (by omega), cgt_gt (by omega)]; exact c00.eq

private lemma cableGen_braid_aux {n : ℕ} {i k : Fin (n - 1)} (hik : i.1 + 1 = k.1) :
    cableGen i * cableGen k * cableGen i = cableGen k * cableGen i * cableGen k := by
  refine SemidirectProduct.ext (funext fun j ↦ ?_) (transposition_braid (Or.inl hik))
  simp only [cableGen, SemidirectProduct.mul_left, SemidirectProduct.mul_right, Pi.mul_apply,
    permActionBraid_apply, mul_inv_rev, Equiv.Perm.mul_apply]
  set a : BraidGroup (n + 1) := sigma ⟨i.1, by omega⟩
  set b : BraidGroup (n + 1) := sigma ⟨i.1 + 1, by omega⟩
  set c : BraidGroup (n + 1) := sigma ⟨i.1 + 2, by omega⟩
  have hab : a * b * a = b * a * b := sigma_braid (Or.inl (by simp))
  have hbc : b * c * b = c * b * c := sigma_braid (Or.inl (by simp))
  have hac : a * c = c * a := sigma_mul_sigma_comm (Or.inl (by simp))
  have hk0 : sigma (n := n + 1) ⟨k.1, by omega⟩ = b := congrArg sigma (Fin.ext (by simp [hik]))
  have hk1 : sigma (n := n + 1) ⟨k.1 + 1, by omega⟩ = c := congrArg sigma (Fin.ext (by simp [hik]))
  rcases (by omega : j.1 < i.1 ∨ j.1 = i.1 ∨ j.1 = i.1 + 1 ∨ j.1 = i.1 + 2 ∨ i.1 + 2 < j.1)
    with h1 | h2 | h3 | h4 | h5
  · have hi := tvi_ne (i := i) (j := j) (by omega) (by omega)
    have hk := tvi_ne (i := k) (j := j) (by omega) (by omega)
    have hki := tvi_ne (i := k) (j := (transposition i)⁻¹ j) (by omega) (by omega)
    have hik' := tvi_ne (i := i) (j := (transposition k)⁻¹ j) (by omega) (by omega)
    rw [cgt_lt h1, cgt_lt (by omega), cgt_lt (by omega), cgt_lt (by omega), cgt_lt (by omega),
      cgt_lt (by omega), hk1]; exact hbc
  · have hi := tvi_eq (i := i) h2; have hk := tvi_ne (i := k) (j := j) (by omega) (by omega)
    have hki := tvi_eq (i := k) (j := (transposition i)⁻¹ j) (by omega)
    have hik' := tvi_eq (i := i) (j := (transposition k)⁻¹ j) (by omega)
    rw [cgt_eq h2, cgt_eq (by omega), cgt_gt (by omega), cgt_lt (by omega), cgt_eq (by omega),
      cgt_eq (by omega), hk0, hk1]
    calc b * a * (c * b) * a = b * c * (a * b * a) := by
          rw [mul_assoc b, ← mul_assoc a c, hac]; group
      _ = c * b * (c * a) * b := by rw [hab, ← mul_assoc, ← mul_assoc, hbc]; group
      _ = c * (b * a) * (c * b) := by rw [← hac]; group
  · have hi := tvi_succ (i := i) h3; have hk := tvi_eq (i := k) (j := j) (by omega)
    have hki := tvi_ne (i := k) (j := (transposition i)⁻¹ j) (by omega) (by omega)
    have hik' := tvi_ne (i := i) (j := (transposition k)⁻¹ j) (by omega) (by omega)
    rw [cgt_succ h3, cgt_lt (by omega), cgt_eq (by omega), cgt_eq (by omega), cgt_gt (by omega),
      cgt_succ (by omega), hk0, hk1]
    calc a * b * c * (b * a) = (a * c) * b * (c * a) := by
          rw [show a * b * c * (b * a) = a * (b * c * b) * a by group, hbc]; group
      _ = c * (a * b * a) * c := by rw [hac]; nth_rw 2 [← hac]; group
      _ = c * b * a * (b * c) := by rw [hab]; group
  · have hi := tvi_ne (i := i) (j := j) (by omega) (by omega)
    have hk := tvi_succ (i := k) (j := j) (by omega)
    have hki := tvi_succ (i := k) (j := (transposition i)⁻¹ j) (by omega)
    have hik' := tvi_succ (i := i) (j := (transposition k)⁻¹ j) (by omega)
    rw [cgt_gt (by omega), cgt_succ (by omega), cgt_succ (by omega), cgt_succ (by omega),
      cgt_succ (by omega), cgt_lt (by omega), hk0, hk1]
    calc a * (b * c) * (a * b) = (a * b * a) * c * b := by
          rw [show a * (b * c) * (a * b) = a * b * (c * a) * b by group, ← hac]; group
      _ = b * (a * c) * b * c := by
          rw [hab, show b * a * b * c * b = b * a * (b * c * b) by group, hbc]; group
      _ = b * c * (a * b) * c := by rw [hac]; group
  · have hi := tvi_ne (i := i) (j := j) (by omega) (by omega)
    have hk := tvi_ne (i := k) (j := j) (by omega) (by omega)
    have hki := tvi_ne (i := k) (j := (transposition i)⁻¹ j) (by omega) (by omega)
    have hik' := tvi_ne (i := i) (j := (transposition k)⁻¹ j) (by omega) (by omega)
    rw [cgt_gt (by omega), cgt_gt (by omega), cgt_gt (by omega), cgt_gt (by omega),
      cgt_gt (by omega), cgt_gt (by omega), hk0]; exact hab

/-- The strand-doubling wreath homomorphism `BraidGroup n →* CableTarget n`. -/
def cableWreathHom (n : ℕ) : BraidGroup n →* CableTarget n :=
  lift cableGen (fun hc ↦ cableGen_comm hc) (fun hb ↦ hb.elim cableGen_braid_aux
    fun h ↦ (cableGen_braid_aux h).symm)

private lemma cw_sigma {n : ℕ} (i : Fin (n - 1)) (j : Fin n) :
    (cableWreathHom n (sigma i)).left j = cableGenTuple i j := by
  rw [cableWreathHom, lift_sigma]; rfl

/-- The permutation component of `cableWreathHom n b` is `permHom n b`. -/
@[simp, grind =] theorem cableWreathHom_right (n : ℕ) (b : BraidGroup n) :
    (cableWreathHom n b).right = permHom n b :=
  DFunLike.congr_fun (show SemidirectProduct.rightHom.comp (cableWreathHom n) = permHom n from
    hom_ext fun i ↦ by rw [MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right,
      cableWreathHom, lift_sigma, permHom_sigma]; rfl) b

private lemma cw_mul {n : ℕ} (b₁ b₂ : BraidGroup n) (j : Fin n) :
    (cableWreathHom n (b₁ * b₂)).left j =
      (cableWreathHom n b₁).left j * (cableWreathHom n b₂).left ((permHom n b₁)⁻¹ j) := by
  simp [SemidirectProduct.mul_left]

private lemma cw_inv {n : ℕ} (b : BraidGroup n) (j : Fin n) :
    (cableWreathHom n b⁻¹).left j = ((cableWreathHom n b).left (permHom n b j))⁻¹ := by
  have h1 := congrArg (fun t : CableTarget n ↦ t.left (permHom n b j))
    (mul_inv_cancel (cableWreathHom n b))
  rw [SemidirectProduct.mul_left, Pi.mul_apply, permActionBraid_apply, cableWreathHom_right,
    perm_inv_apply, SemidirectProduct.one_left, Pi.one_apply, ← map_inv] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- **Ribbon-Slide Identity**: `sigma j ^ 2` slides past `(cableWreathHom n b).left j`. -/
theorem cableWreath_ribbon_slide (n : ℕ) (b : BraidGroup n) (j : Fin n) :
    sigma ⟨j.1, by omega⟩ ^ 2 * (cableWreathHom n b).left j =
      (cableWreathHom n b).left j * sigma ⟨((permHom n b)⁻¹ j).1, by omega⟩ ^ 2 := by
  have hbraid : ∀ {x y : BraidGroup (n + 1)}, x * y * x = y * x * y →
      x ^ 2 * (y * x) = y * x * y ^ 2 := fun {x y} h ↦ by
    calc x ^ 2 * (y * x) = x * (x * y * x) := by simp only [sq]; group
      _ = (x * y * x) * y := by nth_rw 1 [h]; group
      _ = y * x * y ^ 2 := by rw [h, sq]; group
  induction b using sigma_induction_on generalizing j with
  | sigma i =>
    simp only [cw_sigma, permHom_sigma]
    rcases (by omega : j.1 < i.1 ∨ j.1 = i.1 ∨ j.1 = i.1 + 1 ∨ i.1 + 1 < j.1)
      with h1 | h2 | h3 | h4
    · have hv := tvi_ne (i := i) (j := j) (by omega) (by omega)
      rw [cgt_lt h1, show (⟨((transposition i)⁻¹ j).1, by omega⟩ : Fin ((n + 1) - 1)) =
        ⟨j.1, by omega⟩ from Fin.ext hv]
      exact (Commute.pow_left (sigma_mul_sigma_comm (n := n + 1) (i := ⟨j.1, by omega⟩)
        (j := ⟨i.1 + 1, by omega⟩) (Or.inl (by simp; omega))) 2).eq
    · have hv := tvi_eq (i := i) h2
      rw [cgt_eq h2, show sigma (n := n + 1) ⟨j.1, by omega⟩ = sigma ⟨i.1, by omega⟩ from
        congrArg sigma (Fin.ext h2), show sigma (n := n + 1) ⟨((transposition i)⁻¹ j).1, by omega⟩
        = sigma ⟨i.1 + 1, by omega⟩ from congrArg sigma (Fin.ext hv)]
      exact hbraid (sigma_braid (Or.inl (by simp)))
    · have hv := tvi_succ (i := i) h3
      rw [cgt_succ h3, show sigma (n := n + 1) ⟨j.1, by omega⟩ = sigma ⟨i.1 + 1, by omega⟩ from
        congrArg sigma (Fin.ext h3), show sigma (n := n + 1) ⟨((transposition i)⁻¹ j).1, by omega⟩
        = sigma ⟨i.1, by omega⟩ from congrArg sigma (Fin.ext hv)]
      exact hbraid (sigma_braid (Or.inl (by simp))).symm
    · have hv := tvi_ne (i := i) (j := j) (by omega) (by omega)
      rw [cgt_gt h4, show (⟨((transposition i)⁻¹ j).1, by omega⟩ : Fin ((n + 1) - 1)) =
        ⟨j.1, by omega⟩ from Fin.ext hv]
      exact (Commute.pow_left (sigma_mul_sigma_comm (n := n + 1) (i := ⟨j.1, by omega⟩)
        (j := ⟨i.1, by omega⟩) (Or.inr (by simp; omega))) 2).eq
  | one => simp
  | mul b₁ b₂ ih₁ ih₂ =>
    rw [cw_mul, ← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
    simp only [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
  | inv b ih =>
    have hb := ih (permHom n b j); simp only [perm_inv_apply] at hb
    rw [cw_inv]; simp only [map_inv, inv_inv]; set c := (cableWreathHom n b).left (permHom n b j)
    calc sigma ⟨j.1, by omega⟩ ^ 2 * c⁻¹ = c⁻¹ * (c * sigma ⟨j.1, by omega⟩ ^ 2) * c⁻¹ := by group
      _ = c⁻¹ * sigma ⟨(permHom n b j).1, by omega⟩ ^ 2 := by rw [← hb]; group

private def collapse {n : ℕ} (j : Fin n) (x : Fin (n + 1)) : Fin n :=
  if h : x.1 ≤ j.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩

private lemma collapse_val {n : ℕ} (j : Fin n) (x : Fin (n + 1)) :
    (collapse j x : ℕ) = if x.1 ≤ j.1 then x.1 else x.1 - 1 := by unfold collapse; split_ifs <;> rfl

private lemma cableWreath_perm_props {n : ℕ} (b : BraidGroup n) (j : Fin n) :
    (∀ x, collapse j (permHom (n + 1) ((cableWreathHom n b).left j) x) =
        permHom n b (collapse ((permHom n b)⁻¹ j) x)) ∧
      permHom (n + 1) ((cableWreathHom n b).left j) ⟨((permHom n b)⁻¹ j).1, by omega⟩ =
        ⟨j.1, by omega⟩ ∧
      permHom (n + 1) ((cableWreathHom n b).left j) ⟨((permHom n b)⁻¹ j).1 + 1, by omega⟩ =
        ⟨j.1 + 1, by omega⟩ := by
  induction b using sigma_induction_on generalizing j with
  | sigma i =>
    simp only [cw_sigma, permHom_sigma]
    rcases (by omega : j.1 < i.1 ∨ j.1 = i.1 ∨ j.1 = i.1 + 1 ∨ i.1 + 1 < j.1)
      with h1 | h2 | h3 | h4
    · have hv := tvi_ne (i := i) (j := j) (by omega) (by omega)
      rw [cgt_lt h1, permHom_sigma]; refine ⟨fun x ↦ Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
      all_goals simp only [collapse_val, val_transposition_apply, hv]; split_ifs <;> omega
    · have hv := tvi_eq (i := i) h2; rw [cgt_eq h2, map_mul, permHom_sigma, permHom_sigma]
      refine ⟨fun x ↦ Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
      all_goals simp only [collapse_val, Equiv.Perm.mul_apply, val_transposition_apply, hv]
      all_goals split_ifs <;> omega
    · have hv := tvi_succ (i := i) h3; rw [cgt_succ h3, map_mul, permHom_sigma, permHom_sigma]
      refine ⟨fun x ↦ Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
      all_goals simp only [collapse_val, Equiv.Perm.mul_apply, val_transposition_apply, hv]
      all_goals split_ifs <;> omega
    · have hv := tvi_ne (i := i) (j := j) (by omega) (by omega)
      rw [cgt_gt h4, permHom_sigma]; refine ⟨fun x ↦ Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
      all_goals simp only [collapse_val, val_transposition_apply, hv]; split_ifs <;> omega
  | one => simp
  | mul b₁ b₂ ih₁ ih₂ =>
    obtain ⟨hc₁, hp₁, hq₁⟩ := ih₁ j; obtain ⟨hc₂, hp₂, hq₂⟩ := ih₂ ((permHom n b₁)⁻¹ j)
    rw [cw_mul]; simp only [map_mul, Equiv.Perm.mul_apply, mul_inv_rev]
    exact ⟨fun x ↦ by rw [hc₁, hc₂], by rw [hp₂, hp₁], by rw [hq₂, hq₁]⟩
  | inv b ih =>
    obtain ⟨hc, hp, hq⟩ := ih (permHom n b j); simp only [perm_inv_apply] at hc hp hq
    rw [cw_inv]; simp only [map_inv, inv_inv]
    refine ⟨fun x ↦ (permHom n b).injective (by rw [perm_apply_inv, ← hc, perm_apply_inv]),
      (permHom (n + 1) _).injective (by rw [perm_apply_inv, hp]),
      (permHom (n + 1) _).injective (by rw [perm_apply_inv, hq])⟩

/-- Pure braid strand-doubling cabling homomorphism `pureSubgroup n →* BraidGroup (n + 1)`. -/
def pureCableHom (n : ℕ) (j : Fin n) : pureSubgroup n →* BraidGroup (n + 1) where
  toFun b := (cableWreathHom n b.1).left j
  map_one' := by simp
  map_mul' b₁ b₂ := by simp only [Subgroup.coe_mul, cw_mul, mem_pureSubgroup.mp b₁.2, inv_one,
    Equiv.Perm.one_apply]

/-- Defining formula for `pureCableHom`. -/
theorem pureCableHom_def (n : ℕ) (j : Fin n) (b : pureSubgroup n) :
    pureCableHom n j b = (cableWreathHom n b.1).left j := (rfl)

/-- Every braid in the image of `pureCableHom n j` is a pure braid in `BraidGroup (n + 1)`. -/
theorem pureCableHom_mem_pureSubgroup (n : ℕ) (j : Fin n) (b : pureSubgroup n) :
    pureCableHom n j b ∈ pureSubgroup (n + 1) := by
  obtain ⟨hc, hp, hq⟩ := cableWreath_perm_props b.1 j
  simp only [mem_pureSubgroup.mp b.2, inv_one, Equiv.Perm.one_apply] at hc hp hq
  rw [mem_pureSubgroup]; ext x; rw [pureCableHom_def, Equiv.Perm.one_apply]
  set π := permHom (n + 1) ((cableWreathHom n b.1).left j)
  by_cases hx1 : x.1 = j.1
  · exact congrArg Fin.val (by rw [show x = ⟨j.1, by omega⟩ from Fin.ext hx1]; exact hp)
  · by_cases hx2 : x.1 = j.1 + 1
    · exact congrArg Fin.val (by rw [show x = ⟨j.1 + 1, by omega⟩ from Fin.ext hx2]; exact hq)
    · have hne1 : (π x).1 ≠ j.1 := fun h ↦ hx1 <|
        congrArg Fin.val (π.injective ((Fin.ext h : π x = ⟨j.1, by omega⟩).trans hp.symm))
      have hne2 : (π x).1 ≠ j.1 + 1 := fun h ↦ hx2 <|
        congrArg Fin.val (π.injective ((Fin.ext h : π x = ⟨j.1 + 1, by omega⟩).trans hq.symm))
      have hcv := congrArg Fin.val (hc x); rw [collapse_val, collapse_val] at hcv
      split_ifs at hcv <;> omega

private lemma cableWreath_prefixIncl_le {m n : ℕ} (h : m ≤ n) (b : BraidGroup m) (j : Fin n)
    (hj : m ≤ j.1) :
    (cableWreathHom n (prefixIncl m n h b)).left j = prefixIncl m (n + 1) (by omega) b := by
  induction b using sigma_induction_on with
  | sigma i => rw [prefixIncl_sigma, cw_sigma, prefixIncl_sigma]
               have hi := i.isLt; exact cgt_gt (by dsimp; omega)
  | one => simp
  | mul b₁ b₂ ih₁ ih₂ =>
    have hfix : (permHom n (prefixIncl m n h b₁))⁻¹ j = j := by
      have h1 := permHom_prefixIncl h b₁⁻¹ j
      simp only [map_inv, show ¬j.1 < m by omega, ↓reduceDIte] at h1; exact h1
    rw [map_mul, cw_mul, hfix, ih₁, ih₂, map_mul]
  | inv b ih =>
    have hfix : permHom n (prefixIncl m n h b) j = j := by
      rw [permHom_prefixIncl]; simp [show ¬j.1 < m by omega]
    rw [map_inv, cw_inv, hfix, ih, map_inv]

private lemma cableWreath_prefixIncl_lt {m n : ℕ} (h : m ≤ n) (b : BraidGroup m) (j : Fin n)
    (hj : j.1 < m) :
    (cableWreathHom n (prefixIncl m n h b)).left j =
      prefixIncl (m + 1) (n + 1) (by omega) ((cableWreathHom m b).left ⟨j.1, hj⟩) := by
  induction b using sigma_induction_on generalizing j with
  | sigma i =>
    rw [prefixIncl_sigma, cw_sigma, cw_sigma]; simp only [cableGenTuple]; split_ifs <;> simp
  | one => simp
  | mul b₁ b₂ ih₁ ih₂ =>
    have hinv : (permHom n (prefixIncl m n h b₁))⁻¹ j =
        ⟨((permHom m b₁)⁻¹ ⟨j.1, hj⟩).1, by omega⟩ := by
      have h1 := permHom_prefixIncl h b₁⁻¹ j; simp only [map_inv, hj, ↓reduceDIte] at h1; exact h1
    rw [map_mul, cw_mul, cw_mul, map_mul, hinv, ih₁ j hj, ih₂ _ ((permHom m b₁)⁻¹ ⟨j.1, hj⟩).isLt]
  | inv b ih =>
    have hperm : permHom n (prefixIncl m n h b) j = ⟨(permHom m b ⟨j.1, hj⟩).1, by omega⟩ := by
      rw [permHom_prefixIncl]; simp [hj]
    rw [map_inv, cw_inv, cw_inv, hperm, ih _ (permHom m b ⟨j.1, hj⟩).isLt, map_inv]

private lemma sigma_mul_cableWreath_descSweep_last {k t : ℕ} (ht : t ≤ k) :
    sigmaNat (k + 2) t * (cableWreathHom (k + 1) (descSweep (k + 1) 0 t)).left ⟨t, by omega⟩ =
      descSweep (k + 2) 0 t * descSweep (k + 2) 0 (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [descSweep_succ, zero_add, sigmaNat_eq_sigma (by omega : t < k + 1 - 1), cw_mul, cw_sigma,
      permHom_sigma, cgt_succ rfl, show (transposition (n := k + 1) ⟨t, by omega⟩)⁻¹ ⟨t + 1,
      by omega⟩ = ⟨t, by omega⟩ from Fin.ext (tvi_succ rfl),
      ← sigmaNat_eq_sigma (n := k + 2) (by omega : t < k + 2 - 1),
      ← sigmaNat_eq_sigma (n := k + 2) (by omega : t + 1 < k + 2 - 1)]
    set cw := (cableWreathHom (k + 1) (descSweep (k + 1) 0 t)).left ⟨t, by omega⟩
    calc sigmaNat (k + 2) (t + 1) * (sigmaNat (k + 2) t * sigmaNat (k + 2) (t + 1) * cw)
        = sigmaNat (k + 2) t * sigmaNat (k + 2) (t + 1) * (sigmaNat (k + 2) t * cw) := by
          rw [show sigmaNat (k + 2) (t + 1) * (sigmaNat (k + 2) t * sigmaNat (k + 2) (t + 1) * cw) =
            (sigmaNat (k + 2) (t + 1) * sigmaNat (k + 2) t * sigmaNat (k + 2) (t + 1)) * cw by
            group, ← sigmaNat_braid (n := k + 2) (by omega)]; group
      _ = (sigmaNat (k + 2) t * descSweep (k + 2) 0 t) *
            (sigmaNat (k + 2) (t + 1) * descSweep (k + 2) 0 (t + 1)) := by
          rw [ih (by omega), show sigmaNat (k + 2) t * sigmaNat (k + 2) (t + 1) *
            (descSweep (k + 2) 0 t * descSweep (k + 2) 0 (t + 1)) = sigmaNat (k + 2) t *
            (sigmaNat (k + 2) (t + 1) * descSweep (k + 2) 0 t) * descSweep (k + 2) 0 (t + 1) by
            group, sigmaNat_comm_descSweep_of_gt (n := k + 2) (i := 0) (j := t + 1) (len := t)
              (by omega)]; group
      _ = descSweep (k + 2) 0 (t + 1) * descSweep (k + 2) 0 (t + 2) := by
          rw [descSweep_succ (k + 2) 0 (t + 1), descSweep_succ (k + 2) 0 t, zero_add, zero_add]

private lemma cableWreath_descSweep_of_gt {k t : ℕ} (ht : t ≤ k) (j : Fin (k + 1)) (hj : t < j.1) :
    (cableWreathHom (k + 1) (descSweep (k + 1) 0 t)).left j = descSweep (k + 2) 0 t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [descSweep_succ, zero_add, sigmaNat_eq_sigma (by omega : t < k + 1 - 1), cw_mul, cw_sigma,
      permHom_sigma, cgt_gt (by dsimp; omega), show (transposition (n := k + 1) ⟨t, by omega⟩)⁻¹ j
      = j from Fin.ext (tvi_ne (by dsimp; omega) (by dsimp; omega)),
      ← sigmaNat_eq_sigma (n := k + 2) (by omega : t < k + 2 - 1),
      ih (by omega) (by omega), descSweep_succ, zero_add]

private lemma cableWreath_descSweep_of_lt {k t : ℕ} (ht : t ≤ k) (j : Fin (k + 1)) (hj : j.1 < t) :
    (cableWreathHom (k + 1) (descSweep (k + 1) 0 t)).left j = descSweep (k + 2) 0 (t + 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [descSweep_succ, zero_add, sigmaNat_eq_sigma (by omega : t < k + 1 - 1), cw_mul, cw_sigma,
      permHom_sigma]
    obtain hlt | heq := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    · rw [cgt_lt hlt, show (transposition (n := k + 1) ⟨t, by omega⟩)⁻¹ j = j from
        Fin.ext (tvi_ne (by dsimp; omega) (by dsimp; omega)),
        ← sigmaNat_eq_sigma (n := k + 2) (by omega : t + 1 < k + 2 - 1),
        ih (by omega) hlt, descSweep_succ (k + 2) 0 (t + 1), zero_add]
    · rw [cgt_eq heq, show (transposition (n := k + 1) ⟨t, by omega⟩)⁻¹ j = ⟨t + 1, by omega⟩ from
        Fin.ext (tvi_eq heq), ← sigmaNat_eq_sigma (n := k + 2) (by omega : t + 1 < k + 2 - 1),
        ← sigmaNat_eq_sigma (n := k + 2) (by omega : t < k + 2 - 1),
        cableWreath_descSweep_of_gt (by omega) ⟨t + 1, by omega⟩ (by simp),
        descSweep_succ (k + 2) 0 (t + 1), descSweep_succ (k + 2) 0 t, zero_add, zero_add, mul_assoc]

private lemma sigma_mul_cableWreath_halfTwist (m : ℕ) (j : Fin m) :
    sigma ⟨j.1, by omega⟩ * (cableWreathHom m (halfTwist m)).left j = halfTwist (m + 1) := by
  induction m with
  | zero => exact j.elim0
  | succ k ih =>
    rw [show halfTwist (k + 1) = prefixIncl k (k + 1) (by omega) (halfTwist k) *
      descSweep (k + 1) 0 k by rw [halfTwist_def, partialHalfTwist_succ, prefixIncl_halfTwist],
      cw_mul]
    by_cases hlt : j.1 < k
    · have hperm : ((permHom (k + 1) (prefixIncl k (k + 1) (by omega) (halfTwist k)))⁻¹ j).1 < k :=
        by have h1 := permHom_prefixIncl (by omega : k ≤ k + 1) (halfTwist k)⁻¹ j
           simp only [map_inv, hlt, ↓reduceDIte] at h1; rw [h1]
           exact ((permHom k (halfTwist k))⁻¹ ⟨j.1, hlt⟩).isLt
      rw [cableWreath_prefixIncl_lt (by omega) (halfTwist k) j hlt,
        cableWreath_descSweep_of_lt le_rfl _ hperm, ← mul_assoc]
      have hih := congrArg (prefixIncl (k + 1) (k + 2) (by omega)) (ih ⟨j.1, hlt⟩)
      rw [map_mul, prefixIncl_sigma, prefixIncl_halfTwist] at hih
      rw [hih, ← partialHalfTwist_succ, ← halfTwist_def]
    · rw [show j = ⟨k, by omega⟩ from Fin.ext (by dsimp only; have := j.isLt; omega)]
      have hfix : (permHom (k + 1) (prefixIncl k (k + 1) (by omega) (halfTwist k)))⁻¹
          ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
        have h1 := permHom_prefixIncl (by omega : k ≤ k + 1) (halfTwist k)⁻¹ ⟨k, by omega⟩
        simp only [map_inv, lt_irrefl, ↓reduceDIte] at h1; exact h1
      rw [hfix, cableWreath_prefixIncl_le (by omega) (halfTwist k) ⟨k, by omega⟩ le_rfl,
        prefixIncl_halfTwist, ← mul_assoc,
        ← sigmaNat_eq_sigma (n := k + 2) (by omega : k < k + 2 - 1),
        sigmaNat_comm_partialHalfTwist_of_le le_rfl, mul_assoc,
        sigma_mul_cableWreath_descSweep_last le_rfl, ← mul_assoc, ← partialHalfTwist_succ,
        ← partialHalfTwist_succ, ← halfTwist_def]

/-- Cabling a prefix full twist on `m` strands along `j < m` times `sigma j ^ 2` gives the
`(m + 1)`-strand prefix full twist. -/
theorem pureCableHom_prefixFullTwist_of_lt {n m : ℕ} (h : m ≤ n) (j : Fin n) (hj : j.1 < m) :
    pureCableHom n j ⟨prefixFullTwist n m h, prefixFullTwist_mem_pureSubgroup h⟩ *
      sigma ⟨j.1, by omega⟩ ^ 2 = prefixFullTwist (n + 1) (m + 1) (by omega) := by
  have hself : (cableWreathHom m (fullTwist m)).left ⟨j.1, hj⟩ * sigma ⟨j.1, by omega⟩ ^ 2 =
      fullTwist (m + 1) := by
    set j0 : Fin m := ⟨j.1, hj⟩; set s1 : BraidGroup (m + 1) := sigma ⟨j0.1, by omega⟩
    set s2 : BraidGroup (m + 1) := sigma ⟨j0.rev.1, by omega⟩
    have hc1 := eq_inv_mul_of_mul_eq (sigma_mul_cableWreath_halfTwist m j0)
    have hc2 := eq_inv_mul_of_mul_eq (sigma_mul_cableWreath_halfTwist m j0.rev)
    have hinv_rev : (permHom m (halfTwist m))⁻¹ j0 = j0.rev :=
      (permHom m (halfTwist m)).injective (by rw [perm_apply_inv, permHom_halfTwist, Fin.rev_rev])
    have hhalf_comm : halfTwist (m + 1) * s2⁻¹ = s1⁻¹ * halfTwist (m + 1) := by
      have hs := halfTwist_mul_sigma (m + 1) ⟨j0.rev.1, by omega⟩
      rw [show (⟨j0.rev.1, by omega⟩ : Fin ((m + 1) - 1)).rev = ⟨j0.1, by omega⟩ from
        Fin.ext (by simp only [Fin.val_rev]; omega)] at hs
      change halfTwist (m + 1) * s2 = s1 * halfTwist (m + 1) at hs
      calc halfTwist (m + 1) * s2⁻¹ = s1⁻¹ * (s1 * halfTwist (m + 1)) * s2⁻¹ := by group
        _ = s1⁻¹ * halfTwist (m + 1) := by rw [← hs]; group
    have hfull : (cableWreathHom m (fullTwist m)).left j0 = (s1 ^ 2)⁻¹ * fullTwist (m + 1) := by
      rw [fullTwist_def, sq, cw_mul, hinv_rev, hc1, hc2, fullTwist_def]
      calc s1⁻¹ * halfTwist (m + 1) * (s2⁻¹ * halfTwist (m + 1))
          = s1⁻¹ * (halfTwist (m + 1) * s2⁻¹) * halfTwist (m + 1) := by group
        _ = (s1 ^ 2)⁻¹ * halfTwist (m + 1) ^ 2 := by rw [hhalf_comm, sq, sq]; group
    rw [hfull, mul_assoc, (commute_fullTwist (m + 1) _).eq, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [pureCableHom_def]
  change (cableWreathHom n (prefixFullTwist n m h)).left j * sigma ⟨j.1, by omega⟩ ^ 2 = _
  rw [prefixFullTwist_def, cableWreath_prefixIncl_lt h (fullTwist m) j hj, prefixFullTwist_def]
  have hm := congrArg (prefixIncl (m + 1) (n + 1) (by omega)) hself
  rwa [map_mul, map_pow, prefixIncl_sigma] at hm

/-- Cabling a prefix full twist on `m` strands along `j ≥ m` yields `prefixFullTwist (n + 1) m`. -/
theorem pureCableHom_prefixFullTwist_of_le {n m : ℕ} (h : m ≤ n) (j : Fin n) (hj : m ≤ j.1) :
    pureCableHom n j ⟨prefixFullTwist n m h, prefixFullTwist_mem_pureSubgroup h⟩ =
      prefixFullTwist (n + 1) m (by omega) := by
  rw [pureCableHom_def]; change (cableWreathHom n (prefixFullTwist n m h)).left j = _
  rw [prefixFullTwist_def, cableWreath_prefixIncl_le h (fullTwist m) j hj, prefixFullTwist_def]

/-- Unified cabling formula for `prefixFullTwist n m h` along strand `j : Fin n`. -/
theorem pureCableHom_prefixFullTwist {n m : ℕ} (h : m ≤ n) (j : Fin n) :
    (if j.1 < m then
        pureCableHom n j ⟨prefixFullTwist n m h, prefixFullTwist_mem_pureSubgroup h⟩ *
          sigma ⟨j.1, by omega⟩ ^ 2
      else pureCableHom n j ⟨prefixFullTwist n m h, prefixFullTwist_mem_pureSubgroup h⟩) =
      if j.1 < m then prefixFullTwist (n + 1) (m + 1) (by omega)
      else prefixFullTwist (n + 1) m (by omega) := by
  split_ifs with hj
  · exact pureCableHom_prefixFullTwist_of_lt h j hj
  · exact pureCableHom_prefixFullTwist_of_le h j (Nat.le_of_not_lt hj)

/-- The strand-doubling cabling homomorphism `FramedPureBraid n →* FramedPureBraid (n + 1)`. -/
def framedCableHom (n : ℕ) (j : Fin n) : FramedPureBraid n →* FramedPureBraid (n + 1) where
  toFun x :=
    ⟨⟨fun i ↦ x.1.left (collapse j i),
      pureCableHom n j ⟨x.1.right, mem_framedPureBraid.mp x.2⟩ *
        (sigma ⟨j.1, by omega⟩ ^ 2) ^ toAdd (x.1.left j)⟩,
      mem_framedPureBraid.mpr <| Subgroup.mul_mem _ (pureCableHom_mem_pureSubgroup n j _)
        (Subgroup.zpow_mem _ (sigma_sq_mem_pureSubgroup ⟨j.1, by omega⟩) _)⟩
  map_one' := Subtype.ext <| by ext i <;> simp [pureCableHom_def]
  map_mul' x y := Subtype.ext <| by
    have hpx : (⟨fun i ↦ x.1.left (collapse j i),
        pureCableHom n j ⟨x.1.right, mem_framedPureBraid.mp x.2⟩ *
          (sigma ⟨j.1, by omega⟩ ^ 2) ^ toAdd (x.1.left j)⟩ : FramedBraid (n + 1)) ∈
        FramedPureBraid (n + 1) :=
      mem_framedPureBraid.mpr <| Subgroup.mul_mem _ (pureCableHom_mem_pureSubgroup n j _)
        (Subgroup.zpow_mem _ (sigma_sq_mem_pureSubgroup _) _)
    ext i
    · simp only [Subgroup.coe_mul, framedPure_mul_left x.2, framedPure_mul_left hpx, Pi.mul_apply]
    · set px := pureCableHom n j ⟨x.1.right, mem_framedPureBraid.mp x.2⟩
      set py := pureCableHom n j ⟨y.1.right, mem_framedPureBraid.mp y.2⟩
      set s : BraidGroup (n + 1) := sigma ⟨j.1, by omega⟩ ^ 2
      have hcomm : Commute s py := by
        have hslide := cableWreath_ribbon_slide n y.1.right j
        simp only [mem_pureSubgroup.mp (mem_framedPureBraid.mp y.2), inv_one,
          Equiv.Perm.one_apply] at hslide
        exact hslide
      have hcz := (hcomm.zpow_left (toAdd (x.1.left j))).eq
      simp only [Subgroup.coe_mul, SemidirectProduct.mul_right, framedPure_mul_left x.2,
        Pi.mul_apply, toAdd_mul, zpow_add]
      rw [show pureCableHom n j ⟨x.1.right * y.1.right, Subgroup.mul_mem _
        (mem_framedPureBraid.mp x.2) (mem_framedPureBraid.mp y.2)⟩ = px * py from
        map_mul (pureCableHom n j) ⟨x.1.right, mem_framedPureBraid.mp x.2⟩
          ⟨y.1.right, mem_framedPureBraid.mp y.2⟩]
      calc px * py * (s ^ toAdd (x.1.left j) * s ^ toAdd (y.1.left j))
          = px * (py * s ^ toAdd (x.1.left j)) * s ^ toAdd (y.1.left j) := by group
        _ = px * s ^ toAdd (x.1.left j) * (py * s ^ toAdd (y.1.left j)) := by rw [← hcz]; group

@[simp] private lemma fch_left {n : ℕ} (j : Fin n) (x : FramedPureBraid n) (i : Fin (n + 1)) :
    (framedCableHom n j x).1.left i = x.1.left (collapse j i) := rfl

@[simp] private lemma fch_right {n : ℕ} (j : Fin n) (x : FramedPureBraid n) :
    (framedCableHom n j x).1.right = pureCableHom n j ⟨x.1.right, mem_framedPureBraid.mp x.2⟩ *
      (sigma ⟨j.1, by omega⟩ ^ 2) ^ toAdd (x.1.left j) := rfl

/-- Doubling strand `j` sends `bdyTwist n j` to `pairTwist (n + 1) j`. -/
theorem framedCableHom_bdyTwist_eq (n : ℕ) (j : Fin n) :
    (framedCableHom n j ⟨bdyTwist n j, bdyTwist_mem_pure n j⟩).1 =
      pairTwist (n + 1) j.1 (by omega) := by
  ext i
  · simp only [fch_left, bdyTwist_left, pairTwist_left, Fin.ext_iff, collapse_val]
    split_ifs <;> first | rfl | omega
  · simp [pureCableHom_def]

/-- Doubling strand `j` sends `bdyTwist n k` (`k < j`) to `bdyTwist (n + 1) ⟨k.1, _⟩`. -/
theorem framedCableHom_bdyTwist_lt {n : ℕ} (j k : Fin n) (hkj : k.1 < j.1) :
    (framedCableHom n j ⟨bdyTwist n k, bdyTwist_mem_pure n k⟩).1 =
      bdyTwist (n + 1) ⟨k.1, by omega⟩ := by
  have hne : j ≠ k := fun h ↦ by subst h; omega
  ext i
  · simp only [fch_left, bdyTwist_left, Fin.ext_iff, collapse_val]
    split_ifs <;> first | rfl | omega
  · simp [pureCableHom_def, hne]

/-- Doubling strand `j` sends `bdyTwist n k` (`j < k`) to `bdyTwist (n + 1) ⟨k.1 + 1, _⟩`. -/
theorem framedCableHom_bdyTwist_gt {n : ℕ} (j k : Fin n) (hjk : j.1 < k.1) :
    (framedCableHom n j ⟨bdyTwist n k, bdyTwist_mem_pure n k⟩).1 =
      bdyTwist (n + 1) ⟨k.1 + 1, by omega⟩ := by
  have hne : j ≠ k := fun h ↦ by subst h; omega
  ext i
  · simp only [fch_left, bdyTwist_left, Fin.ext_iff, collapse_val]
    split_ifs <;> first | rfl | omega
  · simp [pureCableHom_def, hne]

/-- Doubling a strand `j < m` sends `stdTwist n m h` to `stdTwist (n + 1) (m + 1)`. -/
theorem framedCableHom_stdTwist_of_lt {n m : ℕ} (h : m ≤ n) (j : Fin n) (hj : j.1 < m) :
    (framedCableHom n j ⟨stdTwist n m h, stdTwist_mem_pure h⟩).1 =
      stdTwist (n + 1) (m + 1) (by omega) := by
  ext i
  · simp only [fch_left, stdTwist_left, collapse_val]; split_ifs <;> first | rfl | omega
  · simp only [fch_right, stdTwist_left, stdTwist_right, hj, ↓reduceIte, toAdd_ofAdd, zpow_one]
    exact pureCableHom_prefixFullTwist_of_lt h j hj

/-- Doubling a strand `j ≥ m` sends `stdTwist n m h` to `stdTwist (n + 1) m`. -/
theorem framedCableHom_stdTwist_of_le {n m : ℕ} (h : m ≤ n) (j : Fin n) (hj : m ≤ j.1) :
    (framedCableHom n j ⟨stdTwist n m h, stdTwist_mem_pure h⟩).1 =
      stdTwist (n + 1) m (by omega) := by
  have hnot : ¬j.1 < m := by omega
  ext i
  · simp only [fch_left, stdTwist_left, collapse_val]; split_ifs <;> first | rfl | omega
  · simp only [fch_right, stdTwist_left, stdTwist_right, hnot, ↓reduceIte, toAdd_one, zpow_zero,
      mul_one]; exact pureCableHom_prefixFullTwist_of_le h j hj

/-- Strand-doubling cabling `framedCableHom n j` preserves positive Dehn twists. -/
theorem framedCableHom_preserves_isPositiveDehnTwist (n : ℕ) (j : Fin n) {x : FramedPureBraid n}
    (hx : IsPositiveDehnTwist x.1) : IsPositiveDehnTwist (framedCableHom n j x).1 := by
  rcases isPositiveDehnTwist_iff.mp hx with ⟨g, m, hm1, hmn, hxe⟩
  set y : FramedPureBraid n := ⟨stdTwist n m hmn, stdTwist_mem_pure hmn⟩
  set b := g.right; set j' := (permHom n b)⁻¹ j; set c := (cableWreathHom n b).left j
  have hgy : x.1 = ⟨permAction n b y.1.left, b * y.1.right * b⁻¹⟩ := by
    have hg : g = framedBraidOfFraming n g.left * framedBraidOfBraid n b :=
      framedBraid_eq_ofFraming_mul_ofBraid g
    have hp : (⟨permAction n b y.1.left, b * y.1.right * b⁻¹⟩ : FramedBraid n) ∈
        FramedPureBraid n :=
      mem_framedPureBraid.mpr <|
        (inferInstance : (pureSubgroup n).Normal).conj_mem _ (mem_framedPureBraid.mp y.2) b
    have hy1 : y.1 = stdTwist n m hmn := rfl
    calc x.1 = framedBraidOfFraming n g.left *
            (framedBraidOfBraid n b * y.1 * (framedBraidOfBraid n b)⁻¹) *
            (framedBraidOfFraming n g.left)⁻¹ := by rw [hxe, ← hy1]; nth_rw 1 2 [hg]; group
      _ = _ := by rw [framedBraid_conj_of_braid, ← (commute_framedPure_of_framing hp g.left).eq,
          mul_assoc, mul_inv_cancel, mul_one]
  have hconj : (framedCableHom n j x).1 = framedBraidOfBraid (n + 1) c *
      (framedCableHom n j' y).1 * (framedBraidOfBraid (n + 1) c)⁻¹ := by
    rw [framedBraid_conj_of_braid]; ext i
    · simp only [fch_left, hgy, permAction_apply]
      have hcol := (cableWreath_perm_props b j).1 ((permHom (n + 1) c)⁻¹ i)
      rw [perm_apply_inv] at hcol
      have hcol' := congrArg (fun z ↦ (permHom n b)⁻¹ z) hcol
      rw [perm_inv_apply] at hcol'; rw [hcol']
    · simp only [fch_right, hgy, permAction_apply, pureCableHom_def]
      have hcw : (cableWreathHom n (b * y.1.right * b⁻¹)).left j =
          c * (cableWreathHom n y.1.right).left j' * c⁻¹ := by
        rw [cw_mul, cw_mul, cw_inv, map_mul, mem_pureSubgroup.mp (mem_framedPureBraid.mp y.2),
          mul_one, perm_apply_inv]
      have hslide : c * (sigma ⟨j'.1, by omega⟩ ^ 2) ^ toAdd (y.1.left j') * c⁻¹ =
          (sigma ⟨j.1, by omega⟩ ^ 2) ^ toAdd (y.1.left j') := by
        have hs : c * sigma ⟨j'.1, by omega⟩ ^ 2 * c⁻¹ = sigma ⟨j.1, by omega⟩ ^ 2 := by
          rw [← cableWreath_ribbon_slide n b j, mul_inv_cancel_right]
        simpa only [conj_zpow] using congrArg (· ^ toAdd (y.1.left j')) hs
      rw [hcw, ← hslide]; group
  rw [hconj]; refine isPositiveDehnTwist_conj ?_ _
  by_cases hlt : j'.1 < m
  · rw [framedCableHom_stdTwist_of_lt hmn j' hlt]
    exact isPositiveDehnTwist_stdTwist (by omega) (by omega)
  · rw [framedCableHom_stdTwist_of_le hmn j' (Nat.le_of_not_lt hlt)]
    exact isPositiveDehnTwist_stdTwist hm1 (by omega)

/-- Strand-doubling cabling `framedCableHom n j` preserves positive Dehn-twist factorizations. -/
theorem framedCableHom_preserves_hasPositiveFactorization (n : ℕ) (j : Fin n)
    {x : FramedPureBraid n} {len : ℕ} (hx : HasPositiveFactorization x.1 len) :
    HasPositiveFactorization (framedCableHom n j x).1 len := by
  rcases hasPositiveFactorization_iff.mp hx with ⟨factors, hlen, hpos, hprod⟩
  let pf : List (FramedPureBraid n) := factors.attach.map fun ⟨t, ht⟩ ↦ ⟨t, (hpos t ht).mem_pure⟩
  have hpf : pf.prod = x := Subtype.ext <| by
    rw [← hprod, show pf.prod.1 = (pf.map Subtype.val).prod from
      map_list_prod (FramedPureBraid n).subtype pf]; simp [pf, List.map_map, Function.comp_def]
  refine hasPositiveFactorization_iff.mpr
    ⟨pf.map (fun t ↦ (framedCableHom n j t).1), by simp [pf, hlen], fun t ht ↦ ?_, ?_⟩
  · rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    rcases List.mem_map.mp hs with ⟨⟨u, hu⟩, _, rfl⟩
    exact framedCableHom_preserves_isPositiveDehnTwist n j (hpos u hu)
  · rw [← hpf, show (pf.map (fun t ↦ (framedCableHom n j t).1)).prod =
        ((FramedPureBraid (n + 1)).subtype.comp (framedCableHom n j)) pf.prod from
      (map_list_prod ((FramedPureBraid (n + 1)).subtype.comp (framedCableHom n j)) pf).symm]; rfl

end StrandDoublingCabling

end TauCeti.BraidGroup
