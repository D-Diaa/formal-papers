module

public import PaperLib.Combinatorics.SignedPermutation.RootSystem
public import Mathlib.GroupTheory.Coxeter.Length

/-!
# Type-$B_n$ Coxeter System, Word-Length Equivalence, and $B_2$ Benchmarks

This module equips the hyperoctahedral group `SignedPerm n` ($B_n \cong C_2 \wr S_n$) with its
canonical Mathlib `CoxeterSystem` structure of type $B_n$, proves the group isomorphism between the
abstract presented Coxeter group `(coxeterMatrixB n).Group` and `SignedPerm n`, establishes equality
between Coxeter word length `(coxeterSystemB n).length` and Euclidean root-inversion length
`rootLength`, and verifies the complete $B_2$ table of root lengths, flag descents, negative counts,
and Adin–Roichman flag-major indices.

## Main declarations

- `SignedPerm.coxeterMatrixB`, `SignedPerm.coxeterMatrixB_apply`,
  `SignedPerm.coxeterMatrixB_eq_reindex_B`: type-$B_n$ Coxeter matrix indexed by canonical simple
  generators `0 ↦ t_0`, `i + 1 ↦ s_i`, and reindexing bridge via `Fin.revPerm` to
  `CoxeterMatrix.B n`.
- `SignedPerm.isLiftable_simpleGen`, `SignedPerm.orderOf_simpleGen_mul`,
  `SignedPerm.liftSimpleGen`, `SignedPerm.liftSimpleGen_bijective`,
  `SignedPerm.coxeterGroupEquiv`: Coxeter relations, exact pairwise product orders, and canonical
  group isomorphism `(coxeterMatrixB n).Group ≃* SignedPerm n`.
- `SignedPerm.coxeterSystemB`, `SignedPerm.coxeterSystemB_simple`,
  `SignedPerm.coxeterSystemMathlibB`, `SignedPerm.instIsCoxeterGroup`: canonical `CoxeterSystem`
  structures and `IsCoxeterGroup` instance on `SignedPerm n`.
- `SignedPerm.coxeterSystemB_wordProd`, `SignedPerm.coxeterSystemB_length_eq_rootLength`,
  `SignedPerm.coxeterSystemB_isReduced_iff`, `SignedPerm.coxeterSystemB_isRightDescent_iff`,
  `SignedPerm.coxeterSystemB_length_longestElem`,
  `SignedPerm.coxeterSystemB_length_mul_longestElem_add`,
  `SignedPerm.coxeterSystemB_length_le_sq`, `SignedPerm.coxeterSystemB_length_eq_sq_iff`: equality
  $\ell_S(w) = L(w)$, reduced words, right descents, and longest-element Coxeter length laws.
- `SignedPerm.ofFlagExponentsTwo`, `SignedPerm.b2_coxeter_and_flagGen_relations`,
  `SignedPerm.b2_all_elements_table`, `SignedPerm.sum_pow_flagMajorIndex_finTwo`: complete $B_2$
  benchmark verification across all eight elements and the $B_2$ Mahonian polynomial identity.
-/

@[expose] public section

namespace SignedPerm

section CoxeterMatrixAndRelations

/-- Type-$B_n$ Coxeter matrix on `Fin n` matching the canonical generator indexing `0 ↦ t_0` and
`i + 1 ↦ s_i` (`simpleGen`): diagonal entries `1`, entry `4` at `(0, 1)` and `(1, 0)`, entry `3` at
adjacent indices `i, j ≥ 1`, and entry `2` otherwise. -/
def coxeterMatrixB (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n ↦
    if i = j then 1
    else if (i.val = 0 ∧ j.val = 1) ∨ (j.val = 0 ∧ i.val = 1) then 4
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 3
    else 2
  isSymm := Matrix.ext fun i j ↦ by
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : j = i
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]; split_ifs <;> omega
  diagonal i := by simp
  off_diagonal i j hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

/-- Explicit entry formula for `coxeterMatrixB n`. -/
theorem coxeterMatrixB_apply (n : ℕ) (i j : Fin n) :
    coxeterMatrixB n i j =
      if i = j then 1
      else if (i.val = 0 ∧ j.val = 1) ∨ (j.val = 0 ∧ i.val = 1) then 4
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 3
      else 2 := rfl

private lemma coxeterMatrixB_mk {n a b : ℕ} (ha : a < n) (hb : b < n) :
    coxeterMatrixB n ⟨a, ha⟩ ⟨b, hb⟩ =
      if a = b then 1
      else if (a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1) then 4
      else if a + 1 = b ∨ b + 1 = a then 3
      else 2 := by
  simp [coxeterMatrixB_apply, Fin.ext_iff]

/-- `coxeterMatrixB n` is obtained from Mathlib's `CoxeterMatrix.B n` by reversing `Fin n` via
`Fin.revPerm`. -/
theorem coxeterMatrixB_eq_reindex_B (n : ℕ) :
    coxeterMatrixB n = (CoxeterMatrix.B n).reindex Fin.revPerm := by
  ext i j
  rw [coxeterMatrixB_apply, CoxeterMatrix.reindex_apply]
  simp only [CoxeterMatrix.B, Matrix.of_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hrev : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
    have hi := i.isLt; have hj := j.isLt; have hne := Fin.val_ne_of_ne hij
    simp only [hij, hrev, ↓reduceIte, Fin.val_rev]; split_ifs <;> omega

/-- Reindexing `coxeterMatrixB n` by `Fin.revPerm` recovers `CoxeterMatrix.B n`. -/
theorem coxeterMatrixB_reindex_revPerm (n : ℕ) :
    (coxeterMatrixB n).reindex Fin.revPerm = CoxeterMatrix.B n := by
  ext i j
  rw [coxeterMatrixB_eq_reindex_B, CoxeterMatrix.reindex_apply, CoxeterMatrix.reindex_apply]
  simp

private lemma inv_mul_of_mul_self_one {G : Type*} [Group G] {x y : G}
    (hx : x * x = 1) (hy : y * y = 1) : (x * y)⁻¹ = y * x :=
  inv_eq_iff_mul_eq_one.mpr <| by
    calc (x * y) * (y * x) = x * (y * y) * x := by simp only [mul_assoc]
      _ = 1 := by rw [hy, mul_one, hx]

private lemma signFlip_zero_mul_adjTransp_zero_sq {n : ℕ} (hn : 2 ≤ n) :
    (signFlip (⟨0, by omega⟩ : Fin n) * adjTransp ⟨0, by omega⟩) ^ 2 =
      signFlip ⟨0, by omega⟩ * signFlip ⟨1, by omega⟩ := by
  calc (signFlip (⟨0, by omega⟩ : Fin n) * adjTransp ⟨0, by omega⟩) ^ 2
      = signFlip ⟨0, by omega⟩ *
          (adjTransp ⟨0, by omega⟩ * signFlip ⟨0, by omega⟩ * adjTransp ⟨0, by omega⟩) := by
            rw [sq]; simp only [mul_assoc]
    _ = signFlip ⟨0, by omega⟩ * signFlip ⟨1, by omega⟩ := by
          rw [adjTransp_mul_signFlip_mul_adjTransp ⟨0, by omega⟩]

private lemma signFlip_zero_mul_adjTransp_zero_pow_four {n : ℕ} (hn : 2 ≤ n) :
    (signFlip (⟨0, by omega⟩ : Fin n) * adjTransp ⟨0, by omega⟩) ^ 4 = 1 := by
  calc (signFlip (⟨0, by omega⟩ : Fin n) * adjTransp ⟨0, by omega⟩) ^ 4
      = (signFlip ⟨0, by omega⟩ * adjTransp ⟨0, by omega⟩) ^ 2 *
          (signFlip ⟨0, by omega⟩ * adjTransp ⟨0, by omega⟩) ^ 2 := by group
    _ = signFlip ⟨0, by omega⟩ * (signFlip ⟨1, by omega⟩ * signFlip ⟨0, by omega⟩) *
          signFlip ⟨1, by omega⟩ := by
            rw [signFlip_zero_mul_adjTransp_zero_sq hn]; simp only [mul_assoc]
    _ = (signFlip ⟨0, by omega⟩ * signFlip ⟨0, by omega⟩) *
          (signFlip ⟨1, by omega⟩ * signFlip ⟨1, by omega⟩) := by
            rw [signFlip_comm ⟨1, by omega⟩ ⟨0, by omega⟩]; simp only [mul_assoc]
    _ = 1 := by simp

private lemma signFlip_zero_comm_adjTransp {n m : ℕ} (hm : m < n - 1) (hm1 : 1 ≤ m) :
    signFlip (⟨0, by omega⟩ : Fin n) * adjTransp ⟨m, hm⟩ =
      adjTransp ⟨m, hm⟩ * signFlip ⟨0, by omega⟩ := by
  have hswap : Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, by omega⟩ ⟨0, by omega⟩ =
      ⟨0, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega))
  have hconj := permEmbedHom_mul_signFlip_mul_inv
    (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, by omega⟩) ⟨0, by omega⟩
  rw [← adjTransp_def ⟨m, hm⟩, adjTransp_inv, hswap] at hconj
  calc signFlip (⟨0, by omega⟩ : Fin n) * adjTransp ⟨m, hm⟩
      = (adjTransp ⟨m, hm⟩ * signFlip ⟨0, by omega⟩ * adjTransp ⟨m, hm⟩) *
          adjTransp ⟨m, hm⟩ := by rw [hconj]
    _ = adjTransp ⟨m, hm⟩ * signFlip ⟨0, by omega⟩ := by
          rw [mul_assoc, adjTransp_mul_self, mul_one]

private lemma swap_mul_swap_pow_three {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) ^ 3 = 1 := by
  let σ := Equiv.swap a b * Equiv.swap b c
  have ha : σ a = b := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
  have hb : σ b = c := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hc : σ c = a := by simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have ho : ∀ x : α, x ≠ a → x ≠ b → x ≠ c → σ x = x := fun x hxa hxb hxc ↦ by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc,
      Equiv.swap_apply_of_ne_of_ne hxa hxb]
  ext x; change σ (σ (σ x)) = x
  by_cases hxa : x = a
  · rw [hxa, ha, hb, hc]
  · by_cases hxb : x = b
    · rw [hxb, hb, hc, ha]
    · by_cases hxc : x = c
      · rw [hxc, hc, ha, hb]
      · rw [ho x hxa hxb hxc, ho x hxa hxb hxc, ho x hxa hxb hxc]

private lemma swap_comm_of_disjoint {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x; simp only [Equiv.Perm.mul_apply]
  by_cases hxa : x = a
  · rw [hxa, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hbc hbd]
  · by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hac had]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      by_cases hxc : x = c
      · rw [hxc, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
      · by_cases hxd : x = d
        · rw [hxd, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hxc hxd, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma simpleGen_mul_pow_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    (simpleGen i * simpleGen j) ^ coxeterMatrixB n i j = 1 := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  have hlt : iv < jv := hij
  cases iv with
  | zero =>
    cases jv with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        have hm : coxeterMatrixB n ⟨0, hiv⟩ ⟨1, hjv⟩ = 4 := by rw [coxeterMatrixB_mk]; simp
        rw [hm, simpleGen_zero hiv,
          show simpleGen (⟨1, hjv⟩ : Fin n) = adjTransp ⟨0, by omega⟩ from
            simpleGen_succ ⟨0, by omega⟩]
        exact signFlip_zero_mul_adjTransp_zero_pow_four (by omega)
      | succ m' =>
        have hm : coxeterMatrixB n ⟨0, hiv⟩ ⟨m' + 2, hjv⟩ = 2 := by rw [coxeterMatrixB_mk]; simp
        rw [hm, simpleGen_zero hiv,
          show simpleGen (⟨m' + 2, hjv⟩ : Fin n) = adjTransp ⟨m' + 1, by omega⟩ from
            simpleGen_succ ⟨m' + 1, by omega⟩,
          sq, mul_assoc, ← mul_assoc (adjTransp _),
          ← signFlip_zero_comm_adjTransp (by omega) (Nat.le_add_left 1 m'),
          mul_assoc (signFlip _), adjTransp_mul_self, mul_one, signFlip_mul_self]
  | succ a =>
    cases jv with
    | zero => omega
    | succ b =>
      have hsa : simpleGen (⟨a + 1, hiv⟩ : Fin n) = adjTransp ⟨a, by omega⟩ :=
        simpleGen_succ ⟨a, by omega⟩
      have hsb : simpleGen (⟨b + 1, hjv⟩ : Fin n) = adjTransp ⟨b, by omega⟩ :=
        simpleGen_succ ⟨b, by omega⟩
      by_cases hadj : a + 1 = b
      · subst hadj
        have hm : coxeterMatrixB n ⟨a + 1, hiv⟩ ⟨a + 2, hjv⟩ = 3 := by rw [coxeterMatrixB_mk]; simp
        rw [hm, hsa, hsb, adjTransp_def, adjTransp_def, ← map_mul, ← map_pow,
          swap_mul_swap_pow_three (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega)), map_one]
      · have hm : coxeterMatrixB n ⟨a + 1, hiv⟩ ⟨b + 1, hjv⟩ = 2 := by
          rw [coxeterMatrixB_mk]; simp [show a ≠ b by omega, hadj, show b + 1 ≠ a by omega]
        let τa : Equiv.Perm (Fin n) := Equiv.swap ⟨a, by omega⟩ ⟨a + 1, hiv⟩
        let τb : Equiv.Perm (Fin n) := Equiv.swap ⟨b, by omega⟩ ⟨b + 1, hjv⟩
        have hcomm : τa * τb = τb * τa := swap_comm_of_disjoint
          (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
        have hsq : (τa * τb) ^ 2 = 1 := by
          calc (τa * τb) ^ 2 = τa * (τb * τa) * τb := by rw [sq]; simp only [mul_assoc]
            _ = (τa * τa) * (τb * τb) := by rw [← hcomm]; simp only [mul_assoc]
            _ = 1 := by simp [τa, τb]
        rw [hm, hsa, hsb,
          show adjTransp (⟨a, by omega⟩ : Fin (n - 1)) = permEmbedHom n τa from rfl,
          show adjTransp (⟨b, by omega⟩ : Fin (n - 1)) = permEmbedHom n τb from rfl,
          ← map_mul, ← map_pow, hsq, map_one]

/-- The canonical simple generators `simpleGen : Fin n → SignedPerm n` satisfy the Coxeter
relations of `coxeterMatrixB n`. -/
theorem isLiftable_simpleGen (n : ℕ) : (coxeterMatrixB n).IsLiftable (simpleGen (n := n)) := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact simpleGen_mul_pow_of_lt hij
  · simp
  · rw [← inv_mul_of_mul_self_one (simpleGen_mul_self j) (simpleGen_mul_self i), inv_pow,
      (coxeterMatrixB n).symmetric i j, simpleGen_mul_pow_of_lt hji, inv_one]

/-- For all `i j : Fin n`, the group order of `simpleGen i * simpleGen j` in `SignedPerm n` equals
`coxeterMatrixB n i j`. -/
theorem orderOf_simpleGen_mul {n : ℕ} (i j : Fin n) :
    orderOf (simpleGen i * simpleGen j) = coxeterMatrixB n i j := by
  have hne_one : ∀ {a b : Fin n}, a ≠ b → simpleGen a * simpleGen b ≠ 1 := fun {a b} hab hmul ↦
    hab (simpleGen_injective (by
      calc simpleGen a = (simpleGen a * simpleGen b) * simpleGen b := by
            rw [mul_assoc, simpleGen_mul_self, mul_one]
        _ = simpleGen b := by rw [hmul, one_mul]))
  suffices ∀ {a b : Fin n}, a < b →
      orderOf (simpleGen a * simpleGen b) = coxeterMatrixB n a b by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact this hij
    · simp
    · rw [← inv_mul_of_mul_self_one (simpleGen_mul_self j) (simpleGen_mul_self i), orderOf_inv,
        (coxeterMatrixB n).symmetric i j, this hji]
  rintro ⟨av, hav⟩ ⟨bv, hbv⟩ hab
  have hpow := isLiftable_simpleGen n ⟨av, hav⟩ ⟨bv, hbv⟩
  have hlt : av < bv := hab
  have hne : (⟨av, hav⟩ : Fin n) ≠ ⟨bv, hbv⟩ := ne_of_lt hab
  have hm := coxeterMatrixB_apply n ⟨av, hav⟩ ⟨bv, hbv⟩
  simp only [hne, ↓reduceIte] at hm
  rcases (by split_ifs at hm <;> omega :
      coxeterMatrixB n ⟨av, hav⟩ ⟨bv, hbv⟩ = 2 ∨
        coxeterMatrixB n ⟨av, hav⟩ ⟨bv, hbv⟩ = 3 ∨
        coxeterMatrixB n ⟨av, hav⟩ ⟨bv, hbv⟩ = 4) with h2 | h3 | h4
  · rw [h2] at hpow ⊢; exact orderOf_eq_prime hpow (hne_one hne)
  · rw [h3] at hpow ⊢
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime hpow (hne_one hne)
  · rw [h4] at hpow ⊢
    rcases (by split_ifs at hm <;> omega : av = 0 ∧ bv = 1) with ⟨rfl, rfl⟩
    rw [orderOf_eq_iff (by decide)]
    refine ⟨hpow, fun m hm_lt hm_pos hm_pow ↦ ?_⟩
    have hsq_ne : (simpleGen (⟨0, hav⟩ : Fin n) * simpleGen ⟨1, hbv⟩) ^ 2 ≠ 1 := by
      rw [simpleGen_zero,
        show (⟨1, hbv⟩ : Fin n) = ⟨(⟨0, by omega⟩ : Fin (n - 1)).val + 1, hbv⟩ from rfl,
        simpleGen_succ, signFlip_zero_mul_adjTransp_zero_sq (by omega)]
      intro h1; have hs := congrArg (fun w : SignedPerm n ↦ w.sign ⟨0, hav⟩) h1; simp at hs
    interval_cases m
    · exact hne_one hne (by simpa using hm_pow)
    · exact hsq_ne hm_pow
    · apply hne_one hne
      calc simpleGen ⟨0, hav⟩ * simpleGen ⟨1, hbv⟩
          = (simpleGen ⟨0, hav⟩ * simpleGen ⟨1, hbv⟩) ^ 4 *
              ((simpleGen ⟨0, hav⟩ * simpleGen ⟨1, hbv⟩) ^ 3)⁻¹ := by group
        _ = 1 := by rw [hpow, hm_pow]; simp

/-- Canonical group homomorphism from `(coxeterMatrixB n).Group` to `SignedPerm n` induced by
`simpleGen`. -/
def liftSimpleGen (n : ℕ) : (coxeterMatrixB n).Group →* SignedPerm n :=
  (coxeterMatrixB n).toCoxeterSystem.lift ⟨simpleGen, isLiftable_simpleGen n⟩

lemma liftSimpleGen_def (n : ℕ) :
    liftSimpleGen n =
      (coxeterMatrixB n).toCoxeterSystem.lift ⟨simpleGen, isLiftable_simpleGen n⟩ := rfl

@[simp] theorem liftSimpleGen_simple (n : ℕ) (k : Fin n) :
    liftSimpleGen n ((coxeterMatrixB n).simple k) = simpleGen k :=
  (coxeterMatrixB n).toCoxeterSystem.lift_apply_simple (isLiftable_simpleGen n) k

/-- The canonical lift homomorphism `liftSimpleGen n` is surjective. -/
theorem liftSimpleGen_surjective (n : ℕ) : Function.Surjective (liftSimpleGen n) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_simpleGenerators n, Subgroup.closure_le]
  rintro _ ⟨k, rfl⟩
  exact ⟨(coxeterMatrixB n).simple k, liftSimpleGen_simple n k⟩

end CoxeterMatrixAndRelations

section AbstractGroupBound

private def sNat (n j : ℕ) : (coxeterMatrixB n).Group :=
  if hj : j + 1 < n then (coxeterMatrixB n).simple ⟨j + 1, hj⟩ else 1

private def tNat (n : ℕ) : ℕ → (coxeterMatrixB n).Group
  | 0 => if h0 : 0 < n then (coxeterMatrixB n).simple ⟨0, h0⟩ else 1
  | k + 1 => sNat n k * tNat n k * sNat n k

private lemma simple_comm_of_entry_two {n : ℕ} {i j : Fin n} (h : coxeterMatrixB n i j = 2) :
    (coxeterMatrixB n).simple i * (coxeterMatrixB n).simple j =
      (coxeterMatrixB n).simple j * (coxeterMatrixB n).simple i := by
  have hb := (coxeterMatrixB n).toCoxeterSystem.wordProd_braidWord_eq i j
  have hji : coxeterMatrixB n j i = 2 := ((coxeterMatrixB n).symmetric j i).trans h
  simpa [CoxeterSystem.braidWord, h, hji, CoxeterSystem.alternatingWord,
    CoxeterSystem.wordProd] using hb

private lemma simple_braid_of_entry_three {n : ℕ} {i j : Fin n} (h : coxeterMatrixB n i j = 3) :
    (coxeterMatrixB n).simple i * (coxeterMatrixB n).simple j * (coxeterMatrixB n).simple i =
      (coxeterMatrixB n).simple j * (coxeterMatrixB n).simple i * (coxeterMatrixB n).simple j := by
  have hb := (coxeterMatrixB n).toCoxeterSystem.wordProd_braidWord_eq j i
  have hji : coxeterMatrixB n j i = 3 := ((coxeterMatrixB n).symmetric j i).trans h
  simpa [CoxeterSystem.braidWord, h, hji, CoxeterSystem.alternatingWord, CoxeterSystem.wordProd,
    mul_assoc] using hb

private lemma simple_four_braid_of_entry_four {n : ℕ} {i j : Fin n}
    (h : coxeterMatrixB n i j = 4) :
    ((coxeterMatrixB n).simple i * (coxeterMatrixB n).simple j) ^ 2 =
      ((coxeterMatrixB n).simple j * (coxeterMatrixB n).simple i) ^ 2 := by
  have hb := (coxeterMatrixB n).toCoxeterSystem.wordProd_braidWord_eq i j
  have hji : coxeterMatrixB n j i = 4 := ((coxeterMatrixB n).symmetric j i).trans h
  simpa [CoxeterSystem.braidWord, h, hji, CoxeterSystem.alternatingWord, CoxeterSystem.wordProd,
    sq, mul_assoc] using hb

private lemma sNat_mul_self (n j : ℕ) : sNat n j * sNat n j = 1 := by
  unfold sNat; split_ifs with hj
  · exact (coxeterMatrixB n).toCoxeterSystem.simple_mul_simple_self ⟨j + 1, hj⟩
  · exact one_mul 1

private lemma sNat_conj_mul (n k : ℕ) (x y : (coxeterMatrixB n).Group) :
    (sNat n k * x * sNat n k) * (sNat n k * y * sNat n k) =
      sNat n k * (x * y) * sNat n k := by
  calc (sNat n k * x * sNat n k) * (sNat n k * y * sNat n k)
      = sNat n k * x * (sNat n k * sNat n k) * y * sNat n k := by simp only [mul_assoc]
    _ = sNat n k * (x * y) * sNat n k := by rw [sNat_mul_self, mul_one]; simp only [mul_assoc]

private lemma sNat_conj_comm {n j k : ℕ} (hcomm : sNat n j * sNat n k = sNat n k * sNat n j)
    (x : (coxeterMatrixB n).Group) :
    sNat n j * (sNat n k * x * sNat n k) * sNat n j =
      sNat n k * (sNat n j * x * sNat n j) * sNat n k := by
  calc sNat n j * (sNat n k * x * sNat n k) * sNat n j
      = (sNat n j * sNat n k) * x * (sNat n k * sNat n j) := by simp only [mul_assoc]
    _ = (sNat n k * sNat n j) * x * (sNat n j * sNat n k) :=
          congrArg₂ (· * ·) (congrArg (· * x) hcomm) hcomm.symm
    _ = sNat n k * (sNat n j * x * sNat n j) * sNat n k := by simp only [mul_assoc]

private lemma tNat_mul_self (n : ℕ) : ∀ k : ℕ, tNat n k * tNat n k = 1
  | 0 => by
    unfold tNat; split_ifs with h0
    · exact (coxeterMatrixB n).toCoxeterSystem.simple_mul_simple_self ⟨0, h0⟩
    · exact one_mul 1
  | k + 1 => by
    rw [tNat, sNat_conj_mul, tNat_mul_self n k, mul_one, sNat_mul_self]

private lemma sNat_comm {n i j : ℕ} (h : i + 2 ≤ j) :
    sNat n i * sNat n j = sNat n j * sNat n i := by
  unfold sNat; split_ifs with hi hj
  · refine simple_comm_of_entry_two ?_
    rw [coxeterMatrixB_mk]
    simp [show i ≠ j by omega, show i + 1 ≠ j by omega, show j + 1 ≠ i by omega]
  · simp
  · simp
  · rfl

private lemma sNat_braid {n i : ℕ} (hi : i + 2 < n) :
    sNat n i * sNat n (i + 1) * sNat n i = sNat n (i + 1) * sNat n i * sNat n (i + 1) := by
  have hi1 : i + 1 < n := by omega
  simp only [sNat, hi1, hi, ↓reduceDIte]
  exact simple_braid_of_entry_three (by rw [coxeterMatrixB_mk]; simp)

private lemma sNat_comm_tNat_zero {n j : ℕ} (hj : 1 ≤ j) :
    sNat n j * tNat n 0 = tNat n 0 * sNat n j := by
  unfold sNat tNat; split_ifs with hj_lt h0
  · exact simple_comm_of_entry_two (by rw [coxeterMatrixB_mk]; simp [show j ≠ 0 by omega])
  · simp
  · simp
  · rfl

private lemma sNat_mul_tNat_lt {n j k : ℕ} (hk : k < j) :
    sNat n j * tNat n k * sNat n j = tNat n k := by
  induction k with
  | zero => rw [sNat_comm_tNat_zero (by omega), mul_assoc, sNat_mul_self, mul_one]
  | succ k ih =>
    rw [tNat, sNat_conj_comm (sNat_comm (by omega)).symm, ih (by omega)]

private lemma sNat_mul_tNat_succ (n j : ℕ) :
    sNat n j * tNat n (j + 1) * sNat n j = tNat n j := by
  calc sNat n j * (sNat n j * tNat n j * sNat n j) * sNat n j
      = (sNat n j * sNat n j) * tNat n j * (sNat n j * sNat n j) := by simp only [mul_assoc]
    _ = tNat n j := by rw [sNat_mul_self, one_mul, mul_one]

private lemma sNat_mul_tNat_gt {n j : ℕ} (m : ℕ) (hlt : j + 2 + m < n) :
    sNat n j * tNat n (j + 2 + m) * sNat n j = tNat n (j + 2 + m) := by
  induction m with
  | zero =>
    calc sNat n j * tNat n (j + 2) * sNat n j
        = (sNat n j * sNat n (j + 1) * sNat n j) * tNat n j *
            (sNat n j * sNat n (j + 1) * sNat n j) := by simp only [tNat, mul_assoc]
      _ = sNat n (j + 1) * sNat n j * (sNat n (j + 1) * tNat n j * sNat n (j + 1)) *
            sNat n j * sNat n (j + 1) := by rw [sNat_braid hlt]; simp only [mul_assoc]
      _ = tNat n (j + 2) := by
            rw [sNat_mul_tNat_lt (Nat.lt_succ_self j)]; simp only [tNat, mul_assoc]
  | succ m ih =>
    change sNat n j * (sNat n (j + 2 + m) * tNat n (j + 2 + m) * sNat n (j + 2 + m)) * sNat n j = _
    rw [sNat_conj_comm (sNat_comm (by omega)), ih (by omega)]; rfl

private lemma sNat_mul_tNat_fin {n : ℕ} (j : Fin (n - 1)) (k : Fin n) :
    sNat n j.val * tNat n k.val * sNat n j.val =
      tNat n (Equiv.swap (⟨j.val, by omega⟩ : Fin n) ⟨j.val + 1, by omega⟩ k).val := by
  by_cases hkj : k.val = j.val
  · have hkeq : k = ⟨j.val, by omega⟩ := Fin.ext hkj
    rw [hkeq, Equiv.swap_apply_left]; rfl
  · by_cases hkj1 : k.val = j.val + 1
    · have hkeq : k = ⟨j.val + 1, by omega⟩ := Fin.ext hkj1
      rw [hkeq, Equiv.swap_apply_right]; exact sNat_mul_tNat_succ n j.val
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hkj) (Fin.ne_of_val_ne hkj1)]
      by_cases hlt : k.val < j.val
      · exact sNat_mul_tNat_lt hlt
      · rw [show k.val = j.val + 2 + (k.val - (j.val + 2)) by omega]
        exact sNat_mul_tNat_gt (k.val - (j.val + 2)) (by omega)

private lemma tNat_zero_comm_tNat_one {n : ℕ} (hn : 2 ≤ n) :
    tNat n 0 * tNat n 1 = tNat n 1 * tNat n 0 := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have h4 := simple_four_braid_of_entry_four (n := n) (i := ⟨0, h0⟩) (j := ⟨1, h1⟩)
    (by rw [coxeterMatrixB_apply]; simp)
  have ht0 : tNat n 0 = (coxeterMatrixB n).simple ⟨0, h0⟩ := by simp [tNat, h0]
  have hs0 : sNat n 0 = (coxeterMatrixB n).simple ⟨1, h1⟩ := by simp [sNat, h1]
  have hlhs : (tNat n 0 * sNat n 0) ^ 2 = tNat n 0 * tNat n 1 := by
    rw [sq]; simp only [tNat, mul_assoc]
  have hrhs : (sNat n 0 * tNat n 0) ^ 2 = tNat n 1 * tNat n 0 := by
    rw [sq]; simp only [tNat, mul_assoc]
  rw [← hlhs, ← hrhs, ht0, hs0, h4]

private lemma tNat_zero_comm {n : ℕ} :
    ∀ {l : ℕ}, l < n → tNat n 0 * tNat n l = tNat n l * tNat n 0
  | 0, _ => rfl
  | 1, hl => tNat_zero_comm_tNat_one hl
  | m + 2, hl => by
    have hs := (sNat_comm_tNat_zero (n := n) (Nat.le_add_left 1 m)).symm
    have ht := @tNat_zero_comm n (m + 1) (by omega)
    calc tNat n 0 * (sNat n (m + 1) * tNat n (m + 1) * sNat n (m + 1))
        = (tNat n 0 * sNat n (m + 1)) * tNat n (m + 1) * sNat n (m + 1) := by simp only [mul_assoc]
      _ = sNat n (m + 1) * (tNat n 0 * tNat n (m + 1)) * sNat n (m + 1) := by
            rw [hs]; simp only [mul_assoc]
      _ = sNat n (m + 1) * tNat n (m + 1) * (tNat n 0 * sNat n (m + 1)) := by
            rw [ht]; simp only [mul_assoc]
      _ = (sNat n (m + 1) * tNat n (m + 1) * sNat n (m + 1)) * tNat n 0 := by
            rw [hs]; simp only [mul_assoc]

private lemma tNat_comm_of_lt {n : ℕ} :
    ∀ {k l : ℕ}, k < l → l < n → tNat n k * tNat n l = tNat n l * tNat n k
  | 0, _, _, hl => tNat_zero_comm hl
  | k + 1, l, hkl, hl => by
    have hfix : sNat n k * tNat n l * sNat n k = tNat n l := by
      rw [show l = k + 2 + (l - (k + 2)) by omega]
      exact sNat_mul_tNat_gt (l - (k + 2)) (by omega)
    have hih := tNat_comm_of_lt (k := k) (l := l) (by omega) hl
    calc tNat n (k + 1) * tNat n l
        = (sNat n k * tNat n k * sNat n k) * (sNat n k * tNat n l * sNat n k) := by rw [hfix]; rfl
      _ = sNat n k * (tNat n k * tNat n l) * sNat n k := sNat_conj_mul n k _ _
      _ = (sNat n k * tNat n l * sNat n k) * tNat n (k + 1) := by
            rw [hih, ← sNat_conj_mul]; rfl
      _ = tNat n l * tNat n (k + 1) := by rw [hfix]

private lemma tNat_comm {n : ℕ} (k l : Fin n) :
    tNat n k.val * tNat n l.val = tNat n l.val * tNat n k.val := by
  rcases lt_trichotomy k.val l.val with hkl | heq | hlk
  · exact tNat_comm_of_lt hkl l.isLt
  · rw [heq]
  · exact (tNat_comm_of_lt hlk k.isLt).symm

private def tildeSignProd {n : ℕ} (b : Fin n → Bool) : (coxeterMatrixB n).Group :=
  ((List.finRange n).map fun k ↦ if b k then tNat n k.val else 1).prod

private lemma tNat_mul_listProd_ite {n : ℕ} (k : Fin n) (b : Fin n → Bool) :
    ∀ {L : List (Fin n)}, L.Nodup → k ∈ L →
      tNat n k.val * (L.map fun m ↦ if b m then tNat n m.val else 1).prod =
        (L.map fun m ↦ if (if m = k then !b m else b m) then tNat n m.val else 1).prod
  | [], _, hk => nomatch hk
  | m :: tl, hnd, hk => by
    rcases List.nodup_cons.mp hnd with ⟨hm_not, htl⟩
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    by_cases hmk : m = k
    · subst hmk
      have htl_eq : (tl.map fun x ↦
          if (if x = m then !b x else b x) then tNat n x.val else 1) =
          tl.map fun x ↦ if b x then tNat n x.val else 1 :=
        List.map_congr_left fun x hx ↦ by simp [show x ≠ m from fun h ↦ hm_not (h ▸ hx)]
      rw [htl_eq, ← mul_assoc]
      cases b m <;> simp [tNat_mul_self]
    · have hk_tl : k ∈ tl := (List.mem_cons.mp hk).resolve_left (Ne.symm hmk)
      have hcomm : tNat n k.val * (if b m then tNat n m.val else 1) =
          (if b m then tNat n m.val else 1) * tNat n k.val := by cases b m <;> simp [tNat_comm]
      rw [← mul_assoc, hcomm, mul_assoc, tNat_mul_listProd_ite k b htl hk_tl]; simp [hmk]

private lemma tildeSignProd_eq_filter_prod {n : ℕ} (b : Fin n → Bool) :
    tildeSignProd b = (((List.finRange n).filter fun k ↦ b k).map fun k ↦ tNat n k.val).prod := by
  unfold tildeSignProd; generalize List.finRange n = L
  induction L with
  | nil => simp
  | cons m tl ih => rw [List.map_cons, List.prod_cons, ih]; cases hm : b m <;> simp [hm]

private noncomputable def tildeSignSet (n : ℕ) : Finset (coxeterMatrixB n).Group := by
  classical exact Finset.univ.image (tildeSignProd (n := n))

private lemma card_tildeSignSet_le (n : ℕ) : (tildeSignSet n).card ≤ 2 ^ n := by
  classical unfold tildeSignSet; exact Finset.card_image_le.trans_eq (by simp)

private lemma one_mem_tildeSignSet (n : ℕ) : (1 : (coxeterMatrixB n).Group) ∈ tildeSignSet n := by
  classical exact Finset.mem_image.mpr ⟨fun _ ↦ false, Finset.mem_univ _, by simp [tildeSignProd]⟩

private lemma tNat_mul_mem_tildeSignSet {n : ℕ} (k : Fin n) {z : (coxeterMatrixB n).Group}
    (hz : z ∈ tildeSignSet n) : tNat n k.val * z ∈ tildeSignSet n := by
  classical
  unfold tildeSignSet at hz ⊢
  rcases Finset.mem_image.mp hz with ⟨b, _, rfl⟩
  exact Finset.mem_image.mpr ⟨fun m ↦ if m = k then !b m else b m, Finset.mem_univ _,
    (tNat_mul_listProd_ite k b (List.nodup_finRange n) (List.mem_finRange k)).symm⟩

private lemma listProd_tNat_mem_tildeSignSet {n : ℕ} (L : List (Fin n)) :
    (L.map fun k ↦ tNat n k.val).prod ∈ tildeSignSet n := by
  induction L with
  | nil => simpa using one_mem_tildeSignSet n
  | cons k tl ih => rw [List.map_cons, List.prod_cons]; exact tNat_mul_mem_tildeSignSet k ih

private lemma sNat_conj_listProd_tNat {n : ℕ} (j : Fin (n - 1)) (L : List (Fin n)) :
    sNat n j.val * (L.map fun k ↦ tNat n k.val).prod * sNat n j.val =
      ((L.map (Equiv.swap ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩)).map
        fun k ↦ tNat n k.val).prod := by
  induction L with
  | nil => simp [sNat_mul_self]
  | cons k tl ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.map_cons, List.prod_cons,
      ← sNat_conj_mul, sNat_mul_tNat_fin j k, ih]

private lemma sNat_conj_mem_tildeSignSet {n : ℕ} (j : Fin (n - 1)) {z : (coxeterMatrixB n).Group}
    (hz : z ∈ tildeSignSet n) : sNat n j.val * z * sNat n j.val ∈ tildeSignSet n := by
  classical
  unfold tildeSignSet at hz
  rcases Finset.mem_image.mp hz with ⟨b, _, rfl⟩
  rw [tildeSignProd_eq_filter_prod, sNat_conj_listProd_tNat]
  exact listProd_tNat_mem_tildeSignSet _

private def suffixWord (n a : ℕ) : ℕ → (coxeterMatrixB n).Group
  | 0 => 1
  | k + 1 => sNat n a * suffixWord n (a + 1) k

private lemma sNat_comm_suffixWord {n j : ℕ} :
    ∀ {a : ℕ} (k : ℕ), j + 2 ≤ a → sNat n j * suffixWord n a k = suffixWord n a k * sNat n j
  | _, 0, _ => by simp [suffixWord]
  | a, k + 1, hja => by
    calc sNat n j * (sNat n a * suffixWord n (a + 1) k)
        = sNat n a * (sNat n j * suffixWord n (a + 1) k) := by
            rw [← mul_assoc, sNat_comm hja, mul_assoc]
      _ = (sNat n a * suffixWord n (a + 1) k) * sNat n j := by
            rw [sNat_comm_suffixWord k (by omega), mul_assoc]

private lemma sNat_mul_suffixWord_inside {n j : ℕ} :
    ∀ (k : ℕ) {a : ℕ}, a < j → j < a + k → a + k < n →
      sNat n j * suffixWord n a k = suffixWord n a k * sNat n (j - 1)
  | 0, _, _, hjk, _ => absurd hjk (by omega)
  | 1, _, _, hjk, _ => absurd hjk (by omega)
  | k + 2, a, _, hjk, hak => by
    by_cases hj1 : j = a + 1
    · subst hj1
      have hbraid := (sNat_braid (n := n) (i := a) (by omega)).symm
      calc sNat n (a + 1) * (sNat n a * (sNat n (a + 1) * suffixWord n (a + 2) k))
          = (sNat n (a + 1) * sNat n a * sNat n (a + 1)) * suffixWord n (a + 2) k := by
              simp only [mul_assoc]
        _ = sNat n a * sNat n (a + 1) * (sNat n a * suffixWord n (a + 2) k) := by
              rw [hbraid]; simp only [mul_assoc]
        _ = (sNat n a * (sNat n (a + 1) * suffixWord n (a + 2) k)) * sNat n ((a + 1) - 1) := by
              rw [sNat_comm_suffixWord k le_rfl, Nat.add_sub_cancel]; simp only [mul_assoc]
    · have hcomm := (sNat_comm (n := n) (i := a) (j := j) (by omega)).symm
      calc sNat n j * (sNat n a * suffixWord n (a + 1) (k + 1))
          = sNat n a * (sNat n j * suffixWord n (a + 1) (k + 1)) := by
              rw [← mul_assoc, hcomm, mul_assoc]
        _ = (sNat n a * suffixWord n (a + 1) (k + 1)) * sNat n (j - 1) := by
              rw [sNat_mul_suffixWord_inside (k + 1) (by omega) (by omega) (by omega), mul_assoc]

private def cosetWord (n d : ℕ) (r : Fin (d + 1)) : (coxeterMatrixB n).Group :=
  suffixWord n (d - r.val) r.val

private lemma sNat_mul_cosetWord {n d j : ℕ} (hd : d < n) (hj : j < d) (r : Fin (d + 1)) :
    (∃ r' : Fin (d + 1), sNat n j * cosetWord n d r = cosetWord n d r') ∨
      ∃ (r' : Fin (d + 1)) (j' : ℕ), j' + 1 < d ∧
        sNat n j * cosetWord n d r = cosetWord n d r' * sNat n j' := by
  rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
  · have hcos : cosetWord n d r = 1 := by simp [cosetWord, hr0, suffixWord]
    by_cases hjd : j + 1 = d
    · exact Or.inl ⟨⟨1, by omega⟩, by
        rw [hcos, mul_one]; simp [cosetWord, suffixWord, show d - 1 = j by omega]⟩
    · exact Or.inr ⟨r, j, by omega, by rw [hcos, mul_one, one_mul]⟩
  · let a := d - r.val
    have hr_le : r.val ≤ d := Nat.le_of_lt_succ r.isLt
    by_cases hj2 : j + 2 ≤ a
    · exact Or.inr ⟨r, j, by omega, sNat_comm_suffixWord r.val hj2⟩
    · by_cases hj1 : j + 1 = a
      · exact Or.inl ⟨⟨r.val + 1, by omega⟩, by
          simp only [cosetWord, show d - (r.val + 1) = j by omega,
            show d - r.val = j + 1 by omega, suffixWord]⟩
      · by_cases hja : j = a
        · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hrpos)
          refine Or.inl ⟨⟨r', by omega⟩, ?_⟩
          change sNat n j * suffixWord n a r.val = suffixWord n (d - r') r'
          rw [hja, hr', show d - r' = a + 1 by omega, suffixWord, ← mul_assoc, sNat_mul_self,
            one_mul]
        · exact Or.inr ⟨r, j - 1, by omega,
            sNat_mul_suffixWord_inside r.val (by omega) (by omega) (by omega)⟩

private noncomputable def tildePermSet (n : ℕ) : ℕ → Finset (coxeterMatrixB n).Group
  | 0 => {1}
  | d + 1 => by
    classical exact (Finset.univ : Finset (Fin (d + 1))).biUnion fun r ↦
      (tildePermSet n d).image fun h ↦ cosetWord n d r * h

private lemma card_tildePermSet_le (n : ℕ) :
    ∀ m : ℕ, (tildePermSet n m).card ≤ m.factorial
  | 0 => by simp [tildePermSet]
  | d + 1 => by
    classical
    unfold tildePermSet
    calc ((Finset.univ : Finset (Fin (d + 1))).biUnion fun r ↦
            (tildePermSet n d).image fun h ↦ cosetWord n d r * h).card
        ≤ ∑ r : Fin (d + 1), ((tildePermSet n d).image fun h ↦ cosetWord n d r * h).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin (d + 1), d.factorial :=
          Finset.sum_le_sum fun r _ ↦ Finset.card_image_le.trans (card_tildePermSet_le n d)
      _ = (d + 1).factorial := by simp [Nat.factorial_succ]

private lemma one_mem_tildePermSet (n : ℕ) :
    ∀ m : ℕ, (1 : (coxeterMatrixB n).Group) ∈ tildePermSet n m
  | 0 => by simp [tildePermSet]
  | d + 1 => by
    classical exact Finset.mem_biUnion.mpr ⟨⟨0, Nat.zero_lt_succ d⟩, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨1, one_mem_tildePermSet n d, by simp [cosetWord, suffixWord]⟩⟩

private lemma sNat_mul_mem_tildePermSet (n : ℕ) :
    ∀ {m : ℕ}, m ≤ n → ∀ {j : ℕ}, j + 1 < m → ∀ {x : (coxeterMatrixB n).Group},
      x ∈ tildePermSet n m → sNat n j * x ∈ tildePermSet n m
  | 0, _, _, hj, _, _ => nomatch hj
  | d + 1, hmn, j, hj, x, hx => by
    classical
    unfold tildePermSet at hx ⊢
    rcases Finset.mem_biUnion.mp hx with ⟨r, _, hrx⟩
    rcases Finset.mem_image.mp hrx with ⟨h, hh, rfl⟩
    rcases @sNat_mul_cosetWord n d j (by omega) (by omega) r with
      ⟨r', hr'⟩ | ⟨r', j', hj', hr'⟩
    · exact Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ _,
        Finset.mem_image.mpr ⟨h, hh, by rw [← hr', mul_assoc]⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ _,
        Finset.mem_image.mpr ⟨sNat n j' * h,
          sNat_mul_mem_tildePermSet n (by omega) hj' hh, by rw [← mul_assoc, ← hr', mul_assoc]⟩⟩

private noncomputable def tildeFullSet (n : ℕ) : Finset (coxeterMatrixB n).Group := by
  classical exact (tildeSignSet n).biUnion fun z ↦ (tildePermSet n n).image fun h ↦ z * h

private lemma card_tildeFullSet_le (n : ℕ) :
    (tildeFullSet n).card ≤ 2 ^ n * n.factorial := by
  classical
  unfold tildeFullSet
  calc ((tildeSignSet n).biUnion fun z ↦ (tildePermSet n n).image fun h ↦ z * h).card
      ≤ ∑ z ∈ tildeSignSet n, ((tildePermSet n n).image fun h ↦ z * h).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ tildeSignSet n, n.factorial :=
        Finset.sum_le_sum fun z _ ↦ Finset.card_image_le.trans (card_tildePermSet_le n n)
    _ = (tildeSignSet n).card * n.factorial := by simp
    _ ≤ 2 ^ n * n.factorial := Nat.mul_le_mul_right _ (card_tildeSignSet_le n)

private lemma mem_tildeFullSet (n : ℕ) (x : (coxeterMatrixB n).Group) :
    x ∈ tildeFullSet n := by
  classical
  refine (coxeterMatrixB n).toCoxeterSystem.simple_induction_left x ?_ fun w k hw ↦ ?_
  · exact Finset.mem_biUnion.mpr ⟨1, one_mem_tildeSignSet n,
      Finset.mem_image.mpr ⟨1, one_mem_tildePermSet n n, one_mul 1⟩⟩
  · unfold tildeFullSet at hw ⊢
    rcases Finset.mem_biUnion.mp hw with ⟨z, hz, hwz⟩
    rcases Finset.mem_image.mp hwz with ⟨h, hh, rfl⟩
    change (coxeterMatrixB n).simple k * (z * h) ∈ _
    by_cases hk0 : k.val = 0
    · have h0 : 0 < n := Nat.zero_lt_of_lt k.isLt
      have hkeq : k = ⟨0, h0⟩ := Fin.ext hk0
      have hk_eq : (coxeterMatrixB n).simple k = tNat n (⟨0, h0⟩ : Fin n).val := by
        simp [hkeq, tNat, h0]
      rw [hk_eq, ← mul_assoc]
      exact Finset.mem_biUnion.mpr ⟨tNat n (⟨0, h0⟩ : Fin n).val * z,
        tNat_mul_mem_tildeSignSet ⟨0, h0⟩ hz, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩
    · let j : Fin (n - 1) := ⟨k.val - 1, by omega⟩
      have hjlt : j.val + 1 < n := by dsimp only [j]; omega
      have hkeq : k = ⟨j.val + 1, hjlt⟩ := Fin.ext (by dsimp only [j]; omega)
      have hk_eq : (coxeterMatrixB n).simple k = sNat n j.val := by simp [hkeq, sNat, hjlt]
      have hrewrite : sNat n j.val * (z * h) =
          (sNat n j.val * z * sNat n j.val) * (sNat n j.val * h) := by
        calc sNat n j.val * (z * h)
            = sNat n j.val * z * (sNat n j.val * sNat n j.val) * h := by
                rw [sNat_mul_self, mul_one, mul_assoc]
          _ = (sNat n j.val * z * sNat n j.val) * (sNat n j.val * h) := by simp only [mul_assoc]
      rw [hk_eq, hrewrite]
      exact Finset.mem_biUnion.mpr
        ⟨sNat n j.val * z * sNat n j.val, sNat_conj_mem_tildeSignSet j hz,
          Finset.mem_image.mpr ⟨sNat n j.val * h,
            sNat_mul_mem_tildePermSet n le_rfl (by dsimp only [j]; omega) hh, rfl⟩⟩

/-- The canonical lift homomorphism `liftSimpleGen n : (coxeterMatrixB n).Group →* SignedPerm n`
is bijective. -/
theorem liftSimpleGen_bijective (n : ℕ) : Function.Bijective (liftSimpleGen n) := by
  classical
  have hsurj := liftSimpleGen_surjective n
  refine ⟨fun x₁ x₂ h12 ↦ ?_, hsurj⟩
  let ψ : SignedPerm n → (coxeterMatrixB n).Group := Function.surjInv hsurj
  have hright : Function.RightInverse ψ (liftSimpleGen n) := Function.rightInverse_surjInv hsurj
  have hcard_img : (Finset.univ.image ψ).card = 2 ^ n * n.factorial := by
    rw [Finset.card_image_of_injective _ hright.injective, Finset.card_univ, card_eq]
  have heq : Finset.univ.image ψ = tildeFullSet n :=
    Finset.eq_of_subset_of_card_le (fun x _ ↦ mem_tildeFullSet n x)
      ((card_tildeFullSet_le n).trans_eq hcard_img.symm)
  rcases Finset.mem_image.mp (heq.symm ▸ mem_tildeFullSet n x₁) with ⟨w₁, _, rfl⟩
  rcases Finset.mem_image.mp (heq.symm ▸ mem_tildeFullSet n x₂) with ⟨w₂, _, rfl⟩
  have hw : w₁ = w₂ := by simpa [hright w₁, hright w₂] using h12
  rw [hw]

end AbstractGroupBound

section CoxeterSystemAndLength

/-- Canonical group isomorphism `(coxeterMatrixB n).Group ≃* SignedPerm n` between the abstract
type-$B_n$ Coxeter group and the hyperoctahedral group `SignedPerm n`. -/
noncomputable def coxeterGroupEquiv (n : ℕ) : (coxeterMatrixB n).Group ≃* SignedPerm n :=
  MulEquiv.ofBijective (liftSimpleGen n) (liftSimpleGen_bijective n)

/-- `coxeterGroupEquiv n` agrees with `liftSimpleGen n` on every element. -/
theorem coxeterGroupEquiv_apply (n : ℕ) (g : (coxeterMatrixB n).Group) :
    coxeterGroupEquiv n g = liftSimpleGen n g := rfl

@[simp] theorem coxeterGroupEquiv_simple (n : ℕ) (k : Fin n) :
    coxeterGroupEquiv n ((coxeterMatrixB n).simple k) = simpleGen k :=
  liftSimpleGen_simple n k

/-- Canonical type-$B_n$ `CoxeterSystem` on `SignedPerm n` whose simple reflections are
`simpleGen` (`0 ↦ t_0`, `i + 1 ↦ s_i`). -/
noncomputable def coxeterSystemB (n : ℕ) : CoxeterSystem (coxeterMatrixB n) (SignedPerm n) :=
  (coxeterMatrixB n).toCoxeterSystem.map (coxeterGroupEquiv n)

lemma coxeterSystemB_def (n : ℕ) :
    coxeterSystemB n = (coxeterMatrixB n).toCoxeterSystem.map (coxeterGroupEquiv n) := rfl

@[simp] theorem coxeterSystemB_simple (n : ℕ) (k : Fin n) :
    (coxeterSystemB n).simple k = simpleGen k := by
  rw [coxeterSystemB_def, CoxeterSystem.map_simple, CoxeterMatrix.toCoxeterSystem_simple,
    coxeterGroupEquiv_simple]

private lemma cast_coxeterSystem_simple {B W : Type*} [Group W] {M₁ M₂ : CoxeterMatrix B}
    (h : M₁ = M₂) (cs : CoxeterSystem M₁ W) (k : B) :
    (h ▸ cs).simple k = cs.simple k := by
  subst h; rfl

/-- Type-$B_n$ `CoxeterSystem` on `SignedPerm n` indexed by Mathlib's `CoxeterMatrix.B n`,
obtained from `coxeterSystemB n` via `CoxeterSystem.reindex Fin.revPerm`. -/
noncomputable def coxeterSystemMathlibB (n : ℕ) :
    CoxeterSystem (CoxeterMatrix.B n) (SignedPerm n) :=
  coxeterMatrixB_reindex_revPerm n ▸ (coxeterSystemB n).reindex Fin.revPerm

@[simp] theorem coxeterSystemMathlibB_simple (n : ℕ) (k : Fin n) :
    (coxeterSystemMathlibB n).simple k = simpleGen (Fin.revPerm k) := by
  rw [coxeterSystemMathlibB, cast_coxeterSystem_simple, CoxeterSystem.reindex_simple,
    Fin.revPerm_symm, coxeterSystemB_simple]

/-- The hyperoctahedral group `SignedPerm n` is a Coxeter group. -/
instance instIsCoxeterGroup (n : ℕ) : IsCoxeterGroup (SignedPerm n) :=
  ⟨⟨Fin n, coxeterMatrixB n, ⟨coxeterSystemB n⟩⟩⟩

/-- Word product evaluation for `coxeterSystemB n`: `(coxeterSystemB n).wordProd ω` equals
`(ω.map simpleGen).prod`. -/
theorem coxeterSystemB_wordProd (n : ℕ) (ω : List (Fin n)) :
    (coxeterSystemB n).wordProd ω = (ω.map simpleGen).prod := by
  rw [CoxeterSystem.wordProd]
  exact congrArg List.prod (List.map_congr_left fun k _ ↦ coxeterSystemB_simple n k)

/-- **Equality of Coxeter word length and Euclidean root-inversion length**: for every signed
permutation `w : SignedPerm n`, `(coxeterSystemB n).length w = rootLength w`. -/
theorem coxeterSystemB_length_eq_rootLength {n : ℕ} (w : SignedPerm n) :
    (coxeterSystemB n).length w = rootLength w := by
  apply Nat.le_antisymm
  · rcases exists_word_length_eq_rootLength w with ⟨ω, rfl, hlen⟩
    rw [← hlen, ← coxeterSystemB_wordProd]
    exact (coxeterSystemB n).length_wordProd_le ω
  · rcases (coxeterSystemB n).exists_isReduced w with ⟨ω, hred, rfl⟩
    rw [hred.eq, coxeterSystemB_wordProd]
    exact rootLength_listProd_le ω

/-- A word `ω : List (Fin n)` is reduced in `coxeterSystemB n` if and only if the `rootLength` of
`(ω.map simpleGen).prod` equals `ω.length`. -/
theorem coxeterSystemB_isReduced_iff {n : ℕ} (ω : List (Fin n)) :
    (coxeterSystemB n).IsReduced ω ↔ rootLength ((ω.map simpleGen).prod) = ω.length := by
  rw [CoxeterSystem.IsReduced, coxeterSystemB_length_eq_rootLength, coxeterSystemB_wordProd]

/-- Right-descent characterization in `coxeterSystemB n`: `k : Fin n` is a right descent of
`w : SignedPerm n` if and only if $w(\alpha_k) \in \Psi^-$. -/
theorem coxeterSystemB_isRightDescent_iff {n : ℕ} (w : SignedPerm n) (k : Fin n) :
    (coxeterSystemB n).IsRightDescent w k ↔ toEuclideanLin n w (simpleRoot k) ∈ negRoots n := by
  rw [(coxeterSystemB n).isRightDescent_iff, coxeterSystemB_simple,
    coxeterSystemB_length_eq_rootLength, coxeterSystemB_length_eq_rootLength]
  have hall := Finset.mem_union.mp ((toEuclideanLin_mem_allRoots_iff w _).mpr
    (Finset.subset_union_left (simpleRoot_mem_posRoots k)))
  refine ⟨fun hdec ↦ hall.resolve_left fun hp ↦ ?_, rootLength_mul_simpleGen_of_mem_negRoots⟩
  have hinc := rootLength_mul_simpleGen_of_mem_posRoots hp; omega

/-- The central longest element `longestElem n` has Coxeter length `n ^ 2`. -/
@[simp] theorem coxeterSystemB_length_longestElem (n : ℕ) :
    (coxeterSystemB n).length (longestElem n) = n ^ 2 := by
  rw [coxeterSystemB_length_eq_rootLength, rootLength_longestElem]

/-- Right-multiplying `u : SignedPerm n` by `longestElem n` complements its Coxeter length:
`(coxeterSystemB n).length (u * longestElem n) + (coxeterSystemB n).length u =
(coxeterSystemB n).length (longestElem n)`. -/
theorem coxeterSystemB_length_mul_longestElem_add {n : ℕ} (u : SignedPerm n) :
    (coxeterSystemB n).length (u * longestElem n) + (coxeterSystemB n).length u =
      (coxeterSystemB n).length (longestElem n) := by
  rw [coxeterSystemB_length_eq_rootLength, coxeterSystemB_length_eq_rootLength,
    coxeterSystemB_length_longestElem, ← rootLength_longestElem n]
  exact rootLength_mul_longestElem_add u

/-- Every signed permutation `w : SignedPerm n` has Coxeter length at most `n ^ 2`. -/
theorem coxeterSystemB_length_le_sq {n : ℕ} (w : SignedPerm n) :
    (coxeterSystemB n).length w ≤ n ^ 2 := by
  rw [coxeterSystemB_length_eq_rootLength]; exact rootLength_le_sq w

/-- A signed permutation `w : SignedPerm n` has Coxeter length `n ^ 2` if and only if
`w = longestElem n`. -/
theorem coxeterSystemB_length_eq_sq_iff {n : ℕ} {w : SignedPerm n} :
    (coxeterSystemB n).length w = n ^ 2 ↔ w = longestElem n := by
  rw [coxeterSystemB_length_eq_rootLength, rootLength_eq_sq_iff]

end CoxeterSystemAndLength

section B2Benchmarks

/-- Canonical `SignedPerm 2` element $\sigma_1^{k_1} \sigma_0^{k_0}$ built via `ofFlagExponents`
from flag-exponent pair `(k₀, k₁)` (`k₀ : Fin 2`, `k₁ : Fin 4`). -/
def ofFlagExponentsTwo (k₀ : Fin 2) (k₁ : Fin 4) : SignedPerm 2 :=
  ofFlagExponents (Fin.cases k₀ (Fin.cases k₁ fun i ↦ i.elim0))

lemma ofFlagExponentsTwo_def (k₀ : Fin 2) (k₁ : Fin 4) :
    ofFlagExponentsTwo k₀ k₁ =
      ofFlagExponents (Fin.cases k₀ (Fin.cases k₁ fun i ↦ i.elim0)) := rfl

/-- Explicit product formula `ofFlagExponentsTwo k₀ k₁ = flagGen 1 ^ k₁ * flagGen 0 ^ k₀` on
`SignedPerm 2`. -/
theorem ofFlagExponentsTwo_eq_mul (k₀ : Fin 2) (k₁ : Fin 4) :
    ofFlagExponentsTwo k₀ k₁ =
      flagGen (1 : Fin 2) ^ k₁.val * flagGen (0 : Fin 2) ^ k₀.val := by
  rw [ofFlagExponentsTwo_def, ofFlagExponents_eq_listProd]
  have hrange : (List.finRange 2).reverse = [(1 : Fin 2), 0] := by decide
  rw [hrange]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl

/-- Complete $B_2$ generator and flag-generator relations: `(t_0 s_0)^4 = 1`,
`ord(σ_0) = 2`, `ord(σ_1) = 4`, `σ_0 = t_0`, and `σ_1 = s_0 t_0`. -/
theorem b2_coxeter_and_flagGen_relations :
    (signFlip (0 : Fin 2) * adjTransp (0 : Fin 1)) ^ 4 = 1 ∧
      orderOf (flagGen (0 : Fin 2)) = 2 ∧
      orderOf (flagGen (1 : Fin 2)) = 4 ∧
      flagGen (0 : Fin 2) = signFlip (0 : Fin 2) ∧
      flagGen (1 : Fin 2) = adjTransp (0 : Fin 1) * signFlip (0 : Fin 2) :=
  ⟨by decide, by simp, by simp, by decide, by decide⟩

/-- Complete verification of `signedVal`, `rootLength`, `(coxeterSystemB 2).length`,
`flagDescentSet`, `negCount`, `flagPermMajorIndex`, and `flagMajorIndex` across all eight elements
`ofFlagExponentsTwo k₀ k₁` (`k₀ : Fin 2`, `k₁ : Fin 4`) of `SignedPerm 2`. -/
theorem b2_all_elements_table :
    (let w := ofFlagExponentsTwo 0 0; w = 1 ∧ w.signedVal 0 = 1 ∧ w.signedVal 1 = 2 ∧
      (coxeterSystemB 2).length w = 0 ∧ rootLength w = 0 ∧ w.flagDescentSet = ∅ ∧
      w.negCount = 0 ∧ w.flagPermMajorIndex = 0 ∧ w.flagMajorIndex = 0) ∧
    (let w := ofFlagExponentsTwo 1 0; w = signFlip 0 ∧ w.signedVal 0 = -1 ∧ w.signedVal 1 = 2 ∧
      (coxeterSystemB 2).length w = 1 ∧ rootLength w = 1 ∧ w.flagDescentSet = ∅ ∧
      w.negCount = 1 ∧ w.flagPermMajorIndex = 0 ∧ w.flagMajorIndex = 1) ∧
    (let w := ofFlagExponentsTwo 0 1; w = flagGen 1 ∧ w.signedVal 0 = -2 ∧ w.signedVal 1 = 1 ∧
      (coxeterSystemB 2).length w = 2 ∧ rootLength w = 2 ∧ w.flagDescentSet = ∅ ∧
      w.negCount = 1 ∧ w.flagPermMajorIndex = 0 ∧ w.flagMajorIndex = 1) ∧
    (let w := ofFlagExponentsTwo 1 1; w = adjTransp 0 ∧ w.signedVal 0 = 2 ∧ w.signedVal 1 = 1 ∧
      (coxeterSystemB 2).length w = 1 ∧ rootLength w = 1 ∧ w.flagDescentSet = {0} ∧
      w.negCount = 0 ∧ w.flagPermMajorIndex = 1 ∧ w.flagMajorIndex = 2) ∧
    (let w := ofFlagExponentsTwo 0 2; w = longestElem 2 ∧ w.signedVal 0 = -1 ∧ w.signedVal 1 = -2 ∧
      (coxeterSystemB 2).length w = 4 ∧ rootLength w = 4 ∧ w.flagDescentSet = ∅ ∧
      w.negCount = 2 ∧ w.flagPermMajorIndex = 0 ∧ w.flagMajorIndex = 2) ∧
    (let w := ofFlagExponentsTwo 1 2; w = signFlip 1 ∧ w.signedVal 0 = 1 ∧ w.signedVal 1 = -2 ∧
      (coxeterSystemB 2).length w = 3 ∧ rootLength w = 3 ∧ w.flagDescentSet = {0} ∧
      w.negCount = 1 ∧ w.flagPermMajorIndex = 1 ∧ w.flagMajorIndex = 3) ∧
    (let w := ofFlagExponentsTwo 0 3; w.signedVal 0 = 2 ∧ w.signedVal 1 = -1 ∧
      (coxeterSystemB 2).length w = 2 ∧ rootLength w = 2 ∧ w.flagDescentSet = {0} ∧
      w.negCount = 1 ∧ w.flagPermMajorIndex = 1 ∧ w.flagMajorIndex = 3) ∧
    (let w := ofFlagExponentsTwo 1 3; w.signedVal 0 = -2 ∧ w.signedVal 1 = -1 ∧
      (coxeterSystemB 2).length w = 3 ∧ rootLength w = 3 ∧ w.flagDescentSet = {0} ∧
      w.negCount = 2 ∧ w.flagPermMajorIndex = 1 ∧ w.flagMajorIndex = 4) := by
  simp only [coxeterSystemB_length_eq_rootLength, rootLength_eq_combinatorial]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Explicit Mahonian generating polynomial of `flagMajorIndex` on `SignedPerm 2` over any
commutative semiring `R`:
$$\sum_{w \in B_2} x^{\mathrm{fmaj}(w)} = (1 + x)(1 + x + x^2 + x^3).$$ -/
theorem sum_pow_flagMajorIndex_finTwo {R : Type*} [CommSemiring R] (x : R) :
    (∑ w : SignedPerm 2, x ^ flagMajorIndex w) = (1 + x) * (1 + x + x ^ 2 + x ^ 3) := by
  rw [sum_pow_flagMajorIndex x 2]
  have hicc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hicc, Finset.prod_pair (by decide)]
  simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one]

end B2Benchmarks

end SignedPerm
