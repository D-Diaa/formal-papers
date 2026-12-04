module

public import PaperLib.Combinatorics.SignedPermutation.TypeD
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Flag Generators, Unique Flag Factorization, and Flag Major Index

This module develops the flag-generator presentation and flag major index of the hyperoctahedral
group `SignedPerm n` ($B_n \cong C_2 \wr S_n$), following R. M. Adin and Y. Roichman, *The flag
major index and group actions on polynomial rings*, European J. Combin. 22 (2001), no. 4, 431–446.

We construct the Adin–Roichman flag generators $\sigma_0, \dots, \sigma_{n-1} \in B_n$
(`SignedPerm.flagGen`), establish their orders $|\sigma_i| = 2(i + 1)$ and the unique
flag-exponent factorization $w = \sigma_{n-1}^{k_{n-1}} \cdots \sigma_1^{k_1} \sigma_0^{k_0}$ with
$0 \le k_i < 2(i + 1)$ (`SignedPerm.ofFlagExponents`, `SignedPerm.flagExponentsEquiv`), and define
the flag major index $\mathrm{fmaj}(w) = \sum_{i=0}^{n-1} k_i$ (`SignedPerm.flagMajorIndex`). We
then prove Adin and Roichman's combinatorial formula
$\mathrm{fmaj}(w) = 2\,\mathrm{maj}_{\prec}(w) + \mathrm{neg}(w)$ with respect to the linear order
$-1 \prec -2 \prec \cdots \prec -n \prec 1 \prec 2 \prec \cdots \prec n$
(`SignedPerm.flagMajorIndex_eq_two_mul_add_negCount`), derive the $B_n$-Mahonian generating
function $\sum_{w \in B_n} q^{\mathrm{fmaj}(w)} = \prod_{i=1}^n \sum_{j=0}^{2i-1} q^j$
(`SignedPerm.sum_pow_flagMajorIndex`), and verify concrete benchmarks in `SignedPerm 3`.

## Main declarations

- `SignedPerm.flagGenPerm`, `SignedPerm.flagGen`, `SignedPerm.signedVal_flagGen`,
  `SignedPerm.flagGen_fixes_gt`, `SignedPerm.signedVal_flagGen_pow_self_of_le`,
  `SignedPerm.signedVal_flagGen_pow_self_of_gt`, `SignedPerm.flagGen_pow_two_mul_add_one`,
  `SignedPerm.orderOf_flagGen`: flag generators $\sigma_i = s_{i-1} \cdots s_0 t_0$, power action
  on signed values, and element order $2(i + 1)$.
- `SignedPerm.embedCastSucc`, `SignedPerm.embedCastSucc_flagGen`, `SignedPerm.ofFlagExponents`,
  `SignedPerm.ofFlagExponents_eq_listProd`, `SignedPerm.ofFlagExponents_bijective`,
  `SignedPerm.flagExponentsEquiv`, `SignedPerm.closure_range_flagGen`: canonical embedding
  $B_m \hookrightarrow B_{m+1}$, unique flag-exponent factorization, and generation of $B_n$.
- `SignedPerm.flagMajorIndex`, `SignedPerm.adinRoichmanLt`, `SignedPerm.flagDescentSet`,
  `SignedPerm.flagPermMajorIndex`, `SignedPerm.flagMajorIndex_eq_two_mul_add_negCount`,
  `SignedPerm.sum_pow_flagMajorIndex`: flag major index, Adin–Roichman descent combinatorial
  formula, and Mahonian $q$-enumeration.
-/

@[expose] public section

namespace SignedPerm

section FlagGenerators

variable {n : ℕ}

/-- Underlying cycle permutation `(0 i i-1 ... 1)` on `Fin n` of the `i`-th flag generator
$\sigma_i$, mapping `0 ↦ i`, `k ↦ k - 1` for `0 < k ≤ i`, and fixing all `k > i`. -/
def flagGenPerm (i : Fin n) : Equiv.Perm (Fin n) where
  toFun k :=
    if k.val = 0 then i
    else if k.val ≤ i.val then ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
    else k
  invFun m :=
    if hm : m.val < i.val then ⟨m.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hm) i.isLt⟩
    else if m.val = i.val then ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    else m
  left_inv k := by
    dsimp only
    by_cases h0 : k.val = 0
    · ext; simp [h0]
    · by_cases hle : k.val ≤ i.val
      · have hlt : k.val - 1 < i.val := by omega
        ext; simp [h0, hle, hlt]; omega
      · have hnlt : ¬ k.val < i.val := by omega
        have hne : k.val ≠ i.val := by omega
        simp [h0, hle, hnlt, hne]
  right_inv m := by
    dsimp only
    by_cases hm : m.val < i.val
    · have hle : m.val + 1 ≤ i.val := by omega
      ext; simp [hm, hle]
    · by_cases heq : m.val = i.val
      · ext; simp [heq]
      · have hne0 : m.val ≠ 0 := by omega
        have hnle : ¬ m.val ≤ i.val := by omega
        simp [hm, heq, hne0, hnle]

@[simp, grind =] lemma flagGenPerm_apply (i k : Fin n) :
    flagGenPerm i k =
      if k.val = 0 then i
      else if k.val ≤ i.val then ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      else k := rfl

/-- The `i`-th Adin–Roichman flag generator $\sigma_i = s_{i-1} \cdots s_0 t_0 \in B_n$. At
coordinate `0` it maps to `i` with a negative sign (`-(i + 1)`), on `0 < k ≤ i` it shifts `k` to
`k - 1` positively, and on `k > i` it fixes `k` positively. -/
def flagGen (i : Fin n) : SignedPerm n :=
  ⟨flagGenPerm i, fun k ↦ decide (k.val = 0)⟩

lemma flagGen_def (i : Fin n) :
    flagGen i = ⟨flagGenPerm i, fun k ↦ decide (k.val = 0)⟩ := rfl

@[simp, grind =] lemma flagGen_perm (i : Fin n) : (flagGen i).perm = flagGenPerm i := rfl

@[simp, grind =] lemma flagGen_sign (i k : Fin n) :
    (flagGen i).sign k = decide (k.val = 0) := rfl

/-- Evaluation of the signed integer sequence of the flag generator `flagGen i`. -/
@[simp, grind =] theorem signedVal_flagGen (i k : Fin n) :
    (flagGen i).signedVal k =
      if k.val = 0 then -((i.val : ℤ) + 1)
      else if k.val ≤ i.val then (k.val : ℤ)
      else (k.val : ℤ) + 1 := by
  rw [signedVal_def, flagGen_perm, flagGenPerm_apply, flagGen_sign]
  by_cases h0 : k.val = 0
  · simp [h0]
  · by_cases hle : k.val ≤ i.val
    · simp only [h0, hle, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]; omega
    · simp [h0, hle]

/-- The flag generator `flagGen i` fixes every coordinate `k > i` with positive sign. -/
theorem flagGen_fixes_gt {i k : Fin n} (h : i < k) :
    (flagGen i).perm k = k ∧ (flagGen i).sign k = false := by
  have hlt : i.val < k.val := h
  simp only [flagGen_perm, flagGenPerm_apply, flagGen_sign, decide_eq_false_iff_not]
  split_ifs <;> omega

/-- Cyclic action of left multiplication by `flagGen i` (where `M = i.val + 1`) on signed values. -/
private def flagStep (M : ℕ) (x : ℤ) : ℤ :=
  if x = 1 then -(M : ℤ)
  else if x = -1 then (M : ℤ)
  else if 1 < x ∧ x ≤ (M : ℤ) then x - 1
  else if -(M : ℤ) ≤ x ∧ x < -1 then x + 1
  else x

private lemma signedVal_bounds (w : SignedPerm n) (k : Fin n) :
    -((n : ℤ)) ≤ w.signedVal k ∧ w.signedVal k ≤ (n : ℤ) := by
  have h1 := natAbs_signedVal w k
  have h2 := (w.perm k).isLt
  omega

private lemma signedVal_flagGen_mul (i : Fin n) (v : SignedPerm n) (j : Fin n) :
    (flagGen i * v).signedVal j = flagStep (i.val + 1) (v.signedVal j) := by
  rw [signedVal_mul, signedVal_flagGen]
  have hv := signedVal_def v j
  unfold flagStep
  by_cases hs : v.sign j = true <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at hv ⊢ <;>
    split_ifs <;> omega

/-- Parameterization of the `2 * M`-cycle `(M, M - 1, ..., 1, -M, -(M - 1), ..., -1)` of
`flagStep M`. -/
private def flagCycleVal (M r : ℕ) : ℤ :=
  if r < M then (M : ℤ) - (r : ℤ) else -((2 * M - r : ℕ) : ℤ)

private lemma flagStep_flagCycleVal {M : ℕ} (hM : 0 < M) (r : ℕ) :
    flagStep M (flagCycleVal M (r % (2 * M))) = flagCycleVal M ((r + 1) % (2 * M)) := by
  have hmod : r % (2 * M) < 2 * M := Nat.mod_lt r (by omega)
  by_cases hlast : r % (2 * M) + 1 = 2 * M
  · have hr1 : (r + 1) % (2 * M) = 0 := by
      rw [← Nat.mod_add_mod, hlast, Nat.mod_self]
    rw [hr1]
    unfold flagStep flagCycleVal
    split_ifs <;> omega
  · have hr1 : (r + 1) % (2 * M) = r % (2 * M) + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hr1]
    unfold flagStep flagCycleVal
    split_ifs <;> omega

private lemma signedVal_flagGen_pow_le (i : Fin n) {k : Fin n} (hk : k.val ≤ i.val) (m : ℕ) :
    (flagGen i ^ m).signedVal k =
      flagCycleVal (i.val + 1) ((i.val - k.val + m) % (2 * (i.val + 1))) := by
  induction m with
  | zero =>
    have hlt : i.val - k.val < 2 * (i.val + 1) := by omega
    simp only [pow_zero, signedVal_one, Nat.add_zero, Nat.mod_eq_of_lt hlt, flagCycleVal]
    split_ifs <;> omega
  | succ m ih =>
    rw [pow_succ', signedVal_flagGen_mul, ih, flagStep_flagCycleVal (Nat.succ_pos _),
      Nat.add_assoc]

/-- Any power of `flagGen i` fixes the signed value at every coordinate `k > i`. -/
theorem signedVal_flagGen_pow_of_gt {i k : Fin n} (h : i < k) (m : ℕ) :
    (flagGen i ^ m).signedVal k = (k.val : ℤ) + 1 := by
  have hlt : i.val < k.val := h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', signedVal_flagGen_mul, ih]
    unfold flagStep
    split_ifs <;> omega

/-- Power formula for `flagGen i` at coordinate `i` in the positive range `0 ≤ m ≤ i`. -/
theorem signedVal_flagGen_pow_self_of_le {i : Fin n} {m : ℕ} (hm : m ≤ i.val) :
    (flagGen i ^ m).signedVal i = (i.val + 1 - m : ℤ) := by
  rw [signedVal_flagGen_pow_le i le_rfl m]
  have hlt : m < 2 * (i.val + 1) := by omega
  simp only [Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt hlt, flagCycleVal]
  split_ifs <;> omega

/-- Power formula for `flagGen i` at coordinate `i` in the negative range
`i < m < 2 * (i + 1)`. -/
theorem signedVal_flagGen_pow_self_of_gt {i : Fin n} {m : ℕ} (hgt : i.val < m)
    (hlt : m < 2 * (i.val + 1)) :
    (flagGen i ^ m).signedVal i = -((2 * i.val + 2 - m : ℕ) : ℤ) := by
  rw [signedVal_flagGen_pow_le i le_rfl m]
  simp only [Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt hlt, flagCycleVal]
  split_ifs <;> omega

/-- The flag generator `flagGen i` satisfies `(flagGen i) ^ (2 * (i + 1)) = 1`. -/
@[simp, grind =] theorem flagGen_pow_two_mul_add_one (i : Fin n) :
    flagGen i ^ (2 * (i.val + 1)) = 1 := by
  refine eq_one_of_forall_signedVal fun k ↦ ?_
  by_cases hk : k.val ≤ i.val
  · rw [signedVal_flagGen_pow_le i hk (2 * (i.val + 1))]
    have hlt : i.val - k.val < 2 * (i.val + 1) := by omega
    simp only [Nat.add_mod_right, Nat.mod_eq_of_lt hlt, flagCycleVal]
    split_ifs <;> omega
  · exact signedVal_flagGen_pow_of_gt (lt_of_not_ge hk) (2 * (i.val + 1))

/-- The group order of the flag generator `flagGen i` in `SignedPerm n` is `2 * (i + 1)`. -/
@[simp] theorem orderOf_flagGen (i : Fin n) : orderOf (flagGen i) = 2 * (i.val + 1) := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨flagGen_pow_two_mul_add_one i, fun m hlt hpos hpow ↦ ?_⟩
  have hval : (flagGen i ^ m).signedVal i = (1 : SignedPerm n).signedVal i := by rw [hpow]
  rw [signedVal_one] at hval
  by_cases hm : m ≤ i.val
  · rw [signedVal_flagGen_pow_self_of_le hm] at hval; omega
  · rw [signedVal_flagGen_pow_self_of_gt (lt_of_not_ge hm) hlt] at hval; omega

end FlagGenerators

section FlagFactorization

/-- Canonical injective group homomorphism `SignedPerm m →* SignedPerm (m + 1)` extending a signed
permutation on `Fin m` by fixing `Fin.last m` with a positive sign. -/
def embedCastSucc {m : ℕ} : SignedPerm m →* SignedPerm (m + 1) where
  toFun w :=
    { perm :=
        { toFun := Fin.lastCases (Fin.last m) (fun k ↦ (w.perm k).castSucc)
          invFun := Fin.lastCases (Fin.last m) (fun k ↦ (w.perm.symm k).castSucc)
          left_inv := Fin.lastCases (by simp) (fun k ↦ by simp)
          right_inv := Fin.lastCases (by simp) (fun k ↦ by simp) }
      sign := Fin.lastCases false w.sign }
  map_one' := SignedPerm.ext
    (Equiv.Perm.ext (Fin.lastCases (by simp) (fun _ ↦ by simp)))
    (funext (Fin.lastCases (by simp) (fun _ ↦ by simp)))
  map_mul' a b := SignedPerm.ext
    (Equiv.Perm.ext (Fin.lastCases (by simp) (fun _ ↦ by simp)))
    (funext (Fin.lastCases (by simp) (fun _ ↦ by simp)))

@[simp, grind =] lemma embedCastSucc_perm_castSucc {m : ℕ} (w : SignedPerm m) (k : Fin m) :
    (embedCastSucc w).perm k.castSucc = (w.perm k).castSucc := by simp [embedCastSucc]

@[simp, grind =] lemma embedCastSucc_perm_last {m : ℕ} (w : SignedPerm m) :
    (embedCastSucc w).perm (Fin.last m) = Fin.last m := by simp [embedCastSucc]

@[simp, grind =] lemma embedCastSucc_sign_castSucc {m : ℕ} (w : SignedPerm m) (k : Fin m) :
    (embedCastSucc w).sign k.castSucc = w.sign k := by simp [embedCastSucc]

@[simp, grind =] lemma embedCastSucc_sign_last {m : ℕ} (w : SignedPerm m) :
    (embedCastSucc w).sign (Fin.last m) = false := by simp [embedCastSucc]

@[simp, grind =] lemma signedVal_embedCastSucc_castSucc {m : ℕ} (w : SignedPerm m) (k : Fin m) :
    (embedCastSucc w).signedVal k.castSucc = w.signedVal k := by simp [signedVal_def]

@[simp, grind =] lemma signedVal_embedCastSucc_last {m : ℕ} (w : SignedPerm m) :
    (embedCastSucc w).signedVal (Fin.last m) = (m : ℤ) + 1 := by simp [signedVal_def]

/-- `embedCastSucc` is injective. -/
theorem embedCastSucc_injective {m : ℕ} : Function.Injective (embedCastSucc (m := m)) := by
  intro a b hab
  refine eq_of_forall_signedVal fun k ↦ ?_
  simpa only [signedVal_embedCastSucc_castSucc] using
    congrArg (fun x : SignedPerm (m + 1) ↦ x.signedVal k.castSucc) hab

/-- `embedCastSucc` intertwines the `i`-th flag generator on `Fin m` with the `i.castSucc`-th flag
generator on `Fin (m + 1)`. -/
@[simp, grind =] theorem embedCastSucc_flagGen {m : ℕ} (i : Fin m) :
    embedCastSucc (flagGen i) = flagGen i.castSucc := by
  refine eq_of_forall_signedVal (Fin.lastCases ?_ fun k ↦ ?_)
  · have hi : i.val < m := i.isLt
    simp only [signedVal_embedCastSucc_last, signedVal_flagGen, Fin.val_last, Fin.val_castSucc]
    split_ifs <;> omega
  · simp [signedVal_flagGen]

/-- Left multiplication in `SignedPerm n` reflects equality of signed values at any pair of
coordinates. -/
private lemma signedVal_eq_of_mul_left {n : ℕ} {a b₁ b₂ : SignedPerm n} {k₁ k₂ : Fin n}
    (h : (a * b₁).signedVal k₁ = (a * b₂).signedVal k₂) :
    b₁.perm k₁ = b₂.perm k₂ ∧ b₁.sign k₁ = b₂.sign k₂ := by
  rw [signedVal_mul, signedVal_mul] at h
  have hnat := congrArg Int.natAbs h
  have habs₁ : ((if b₁.sign k₁ then (-1 : ℤ) else 1) * a.signedVal (b₁.perm k₁)).natAbs =
      (a.perm (b₁.perm k₁)).val + 1 := by
    split_ifs <;> simp [natAbs_signedVal]
  have habs₂ : ((if b₂.sign k₂ then (-1 : ℤ) else 1) * a.signedVal (b₂.perm k₂)).natAbs =
      (a.perm (b₂.perm k₂)).val + 1 := by
    split_ifs <;> simp [natAbs_signedVal]
  rw [habs₁, habs₂] at hnat
  have hp : b₁.perm k₁ = b₂.perm k₂ := a.perm.injective (Fin.ext (Nat.succ.inj hnat))
  refine ⟨hp, ?_⟩
  rw [hp] at h
  have hsign := mul_right_cancel₀ (signedVal_ne_zero a (b₂.perm k₂)) h
  by_cases s₁ : b₁.sign k₁ = true <;> by_cases s₂ : b₂.sign k₂ = true <;>
    simp [s₁, s₂] at hsign ⊢

/-- Product of flag generators $\sigma_{n-1}^{k_{n-1}} \cdots \sigma_1^{k_1} \sigma_0^{k_0}$
associated to an exponent tuple `k : (i : Fin n) → Fin (2 * i.val + 2)`. -/
def ofFlagExponents : ∀ {n : ℕ}, ((i : Fin n) → Fin (2 * i.val + 2)) → SignedPerm n
  | 0, _ => 1
  | m + 1, k =>
    flagGen (Fin.last m) ^ (k (Fin.last m)).val *
      embedCastSucc (ofFlagExponents fun i : Fin m ↦ ⟨(k i.castSucc).val, (k i.castSucc).isLt⟩)

@[simp, grind =] lemma ofFlagExponents_zero (k : (i : Fin 0) → Fin (2 * i.val + 2)) :
    ofFlagExponents k = 1 := rfl

@[simp, grind =] lemma ofFlagExponents_succ {m : ℕ}
    (k : (i : Fin (m + 1)) → Fin (2 * i.val + 2)) :
    ofFlagExponents k =
      flagGen (Fin.last m) ^ (k (Fin.last m)).val *
        embedCastSucc
          (ofFlagExponents fun i : Fin m ↦ ⟨(k i.castSucc).val, (k i.castSucc).isLt⟩) := rfl

/-- Explicit descending list-product expansion
`ofFlagExponents k = σ_{n-1}^{k_{n-1}} ⋯ σ_1^{k_1} σ_0^{k_0}`. -/
theorem ofFlagExponents_eq_listProd {n : ℕ} (k : (i : Fin n) → Fin (2 * i.val + 2)) :
    ofFlagExponents k =
      (((List.finRange n).reverse).map fun i ↦ flagGen i ^ (k i).val).prod := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hrev : (List.finRange (m + 1)).reverse =
        Fin.last m :: ((List.finRange m).reverse).map Fin.castSucc := by
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_reverse]
    rw [ofFlagExponents_succ, ih, hrev, List.map_cons, List.prod_cons, List.map_map,
      map_list_prod, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    simp

private lemma signedVal_ofFlagExponents_last {m : ℕ}
    (k : (i : Fin (m + 1)) → Fin (2 * i.val + 2)) :
    (ofFlagExponents k).signedVal (Fin.last m) =
      (flagGen (Fin.last m) ^ (k (Fin.last m)).val).signedVal (Fin.last m) := by
  rw [ofFlagExponents_succ, signedVal_mul, embedCastSucc_sign_last, embedCastSucc_perm_last]
  simp

private lemma flagGen_last_pow_signedVal_inj {m : ℕ} {r₁ r₂ : Fin (2 * m + 2)}
    (h : (flagGen (Fin.last m) ^ r₁.val).signedVal (Fin.last m) =
      (flagGen (Fin.last m) ^ r₂.val).signedVal (Fin.last m)) : r₁ = r₂ := by
  ext
  have hr₁ : r₁.val < 2 * (m + 1) := by omega
  have hr₂ : r₂.val < 2 * (m + 1) := by omega
  rw [signedVal_flagGen_pow_le (Fin.last m) le_rfl, signedVal_flagGen_pow_le (Fin.last m) le_rfl]
    at h
  simp only [Nat.sub_self, Nat.zero_add, Fin.val_last, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂,
    flagCycleVal] at h
  split_ifs at h <;> omega

private lemma ofFlagExponents_injective :
    ∀ {n : ℕ}, Function.Injective (ofFlagExponents (n := n))
  | 0, _, _, _ => funext fun i ↦ i.elim0
  | m + 1, k₁, k₂, h => by
    have hlast_val : (ofFlagExponents k₁).signedVal (Fin.last m) =
        (ofFlagExponents k₂).signedVal (Fin.last m) := congrArg (·.signedVal (Fin.last m)) h
    rw [signedVal_ofFlagExponents_last, signedVal_ofFlagExponents_last] at hlast_val
    have hlast : k₁ (Fin.last m) = k₂ (Fin.last m) := flagGen_last_pow_signedVal_inj hlast_val
    rw [ofFlagExponents_succ, ofFlagExponents_succ, hlast] at h
    have hrest := ofFlagExponents_injective (embedCastSucc_injective (mul_left_cancel h))
    refine funext (Fin.lastCases hlast fun i ↦ ?_)
    exact Fin.ext (congrArg Fin.val (congrFun hrest i))

/-- Restriction of a signed permutation `w : SignedPerm (m + 1)` fixing `Fin.last m` to
`SignedPerm m`. -/
def restrictCastSucc {m : ℕ} (w : SignedPerm (m + 1))
    (hp : w.perm (Fin.last m) = Fin.last m) : SignedPerm m where
  perm :=
    { toFun := fun k ↦
        ⟨(w.perm k.castSucc).val, by
          have hne : w.perm k.castSucc ≠ Fin.last m := fun h ↦
            Fin.castSucc_ne_last k (w.perm.injective (h.trans hp.symm))
          exact lt_of_le_of_ne (Fin.le_last _) (Fin.val_ne_of_ne hne)⟩
      invFun := fun k ↦
        ⟨(w.perm.symm k.castSucc).val, by
          have hsymm : w.perm.symm (Fin.last m) = Fin.last m :=
            w.perm.injective (by simp [hp])
          have hne : w.perm.symm k.castSucc ≠ Fin.last m := fun h ↦
            Fin.castSucc_ne_last k (w.perm.symm.injective (h.trans hsymm.symm))
          exact lt_of_le_of_ne (Fin.le_last _) (Fin.val_ne_of_ne hne)⟩
      left_inv := fun k ↦ by ext; simp
      right_inv := fun k ↦ by ext; simp }
  sign := fun k ↦ w.sign k.castSucc

/-- Embedding `restrictCastSucc w hp` back into `SignedPerm (m + 1)` recovers `w` whenever `w`
fixes `Fin.last m` positively. -/
theorem embedCastSucc_restrictCastSucc {m : ℕ} (w : SignedPerm (m + 1))
    (hp : w.perm (Fin.last m) = Fin.last m) (hs : w.sign (Fin.last m) = false) :
    embedCastSucc (restrictCastSucc w hp) = w := by
  refine SignedPerm.ext (Equiv.Perm.ext (Fin.lastCases ?_ fun k ↦ ?_))
    (funext (Fin.lastCases ?_ fun k ↦ ?_))
  · simp [hp]
  · ext; simp [restrictCastSucc]
  · simp [hs]
  · simp [restrictCastSucc]

/-- Top flag exponent $k_m \in \{0, \dots, 2m + 1\}$ recovered from `w.signedVal (Fin.last m)`. -/
def lastFlagExponent {m : ℕ} (w : SignedPerm (m + 1)) : Fin (2 * (Fin.last m).val + 2) :=
  if w.sign (Fin.last m) then
    ⟨2 * m + 1 - (w.perm (Fin.last m)).val, by simp only [Fin.val_last]; omega⟩
  else
    ⟨m - (w.perm (Fin.last m)).val, by simp only [Fin.val_last]; omega⟩

private lemma signedVal_flagGen_pow_lastFlagExponent {m : ℕ} (w : SignedPerm (m + 1)) :
    (flagGen (Fin.last m) ^ (lastFlagExponent w).val).signedVal (Fin.last m) =
      w.signedVal (Fin.last m) := by
  have hc : (w.perm (Fin.last m)).val < m + 1 := (w.perm (Fin.last m)).isLt
  rw [signedVal_def w]
  unfold lastFlagExponent
  by_cases hs : w.sign (Fin.last m) = true
  · simp only [hs, ↓reduceIte]
    rw [signedVal_flagGen_pow_self_of_gt (by simp only [Fin.val_last]; omega)
      (by simp only [Fin.val_last]; omega)]
    simp only [Fin.val_last]; omega
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rw [signedVal_flagGen_pow_self_of_le (by simp only [Fin.val_last]; omega)]
    simp only [Fin.val_last]; omega

/-- Stripping `flagGen (Fin.last m) ^ (lastFlagExponent w)` on the left yields an element fixing
`Fin.last m` positively. -/
theorem inv_pow_lastFlagExponent_fixes_last {m : ℕ} (w : SignedPerm (m + 1)) :
    ((flagGen (Fin.last m) ^ (lastFlagExponent w).val)⁻¹ * w).perm (Fin.last m) = Fin.last m ∧
      ((flagGen (Fin.last m) ^ (lastFlagExponent w).val)⁻¹ * w).sign (Fin.last m) = false := by
  let g := flagGen (Fin.last m) ^ (lastFlagExponent w).val
  let w' := g⁻¹ * w
  have heq : (g * w').signedVal (Fin.last m) = (g * 1).signedVal (Fin.last m) := by
    rw [mul_inv_cancel_left, mul_one, ← signedVal_flagGen_pow_lastFlagExponent]
  simpa only [one_perm, Equiv.Perm.one_apply, one_sign] using signedVal_eq_of_mul_left heq

/-- Computable extraction of the unique flag-exponent tuple of `w : SignedPerm n`. -/
def flagExponents : ∀ {n : ℕ}, SignedPerm n → ((i : Fin n) → Fin (2 * i.val + 2))
  | 0, _ => fun i ↦ i.elim0
  | m + 1, w =>
    let r := lastFlagExponent w
    let w' := (flagGen (Fin.last m) ^ r.val)⁻¹ * w
    let rest := flagExponents (restrictCastSucc w' (inv_pow_lastFlagExponent_fixes_last w).1)
    Fin.lastCases r (fun i ↦ ⟨(rest i).val, (rest i).isLt⟩)

/-- Reconstructing a signed permutation from `flagExponents w` recovers `w`. -/
theorem ofFlagExponents_flagExponents :
    ∀ {n : ℕ} (w : SignedPerm n), ofFlagExponents (flagExponents w) = w
  | 0, w => eq_of_forall_signedVal fun k ↦ k.elim0
  | m + 1, w => by
    unfold flagExponents
    dsimp only
    rw [ofFlagExponents_succ]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.eta]
    rw [ofFlagExponents_flagExponents,
      embedCastSucc_restrictCastSucc _ (inv_pow_lastFlagExponent_fixes_last w).1
        (inv_pow_lastFlagExponent_fixes_last w).2,
      mul_inv_cancel_left]

/-- Extracting flag exponents of `ofFlagExponents k` recovers `k`. -/
theorem flagExponents_ofFlagExponents {n : ℕ}
    (k : (i : Fin n) → Fin (2 * i.val + 2)) : flagExponents (ofFlagExponents k) = k :=
  ofFlagExponents_injective (ofFlagExponents_flagExponents (ofFlagExponents k))

/-- Equivalence between `SignedPerm n` and flag-exponent tuples
`(i : Fin n) → Fin (2 * i.val + 2)` induced by unique flag factorization
$w = \sigma_{n-1}^{k_{n-1}} \cdots \sigma_0^{k_0}$. -/
def flagExponentsEquiv (n : ℕ) : SignedPerm n ≃ ((i : Fin n) → Fin (2 * i.val + 2)) where
  toFun := flagExponents
  invFun := ofFlagExponents
  left_inv := ofFlagExponents_flagExponents
  right_inv := flagExponents_ofFlagExponents

@[simp, grind =] lemma flagExponentsEquiv_symm_apply {n : ℕ}
    (k : (i : Fin n) → Fin (2 * i.val + 2)) :
    (flagExponentsEquiv n).symm k = ofFlagExponents k := rfl

/-- Reconstructing a signed permutation from its `flagExponentsEquiv` tuple yields the original
element. -/
@[simp, grind =] theorem ofFlagExponents_flagExponentsEquiv {n : ℕ} (w : SignedPerm n) :
    ofFlagExponents (flagExponentsEquiv n w) = w :=
  (flagExponentsEquiv n).left_inv w

@[simp, grind =] lemma flagExponentsEquiv_ofFlagExponents {n : ℕ}
    (k : (i : Fin n) → Fin (2 * i.val + 2)) :
    flagExponentsEquiv n (ofFlagExponents k) = k :=
  (flagExponentsEquiv n).right_inv k

/-- Every element of `SignedPerm n` admits a unique factorization `ofFlagExponents k` with
`0 ≤ k i < 2 * i + 2`. -/
theorem ofFlagExponents_bijective (n : ℕ) : Function.Bijective (ofFlagExponents (n := n)) :=
  (flagExponentsEquiv n).symm.bijective

/-- The Adin–Roichman flag generators `flagGen 0, ..., flagGen (n - 1)` generate the entire
hyperoctahedral group `SignedPerm n`. -/
theorem closure_range_flagGen (n : ℕ) : Subgroup.closure (Set.range (flagGen (n := n))) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [← ofFlagExponents_flagExponentsEquiv w, ofFlagExponents_eq_listProd]
  refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

/-- The Adin–Roichman flag major index $\mathrm{fmaj}(w) = \sum_{i=0}^{n-1} k_i$, defined as the
sum of the exponents in the unique flag factorization
$w = \sigma_{n-1}^{k_{n-1}} \cdots \sigma_0^{k_0}$. -/
def flagMajorIndex {n : ℕ} (w : SignedPerm n) : ℕ :=
  ∑ i : Fin n, (flagExponentsEquiv n w i).val

lemma flagMajorIndex_def {n : ℕ} (w : SignedPerm n) :
    w.flagMajorIndex = ∑ i : Fin n, (flagExponentsEquiv n w i).val := rfl

@[simp, grind =] theorem flagMajorIndex_ofFlagExponents {n : ℕ}
    (k : (i : Fin n) → Fin (2 * i.val + 2)) :
    (ofFlagExponents k).flagMajorIndex = ∑ i : Fin n, (k i).val := by
  rw [flagMajorIndex_def, flagExponentsEquiv_ofFlagExponents]

/-- The identity signed permutation has flag major index `0`. -/
@[simp] theorem flagMajorIndex_one (n : ℕ) : (1 : SignedPerm n).flagMajorIndex = 0 := by
  let k₀ : (i : Fin n) → Fin (2 * i.val + 2) := fun i ↦ ⟨0, by omega⟩
  have hk₀ : ofFlagExponents k₀ = 1 := by simp [ofFlagExponents_eq_listProd, k₀]
  rw [← hk₀, flagMajorIndex_ofFlagExponents]
  simp [k₀]

/-- Sharp upper bound `w.flagMajorIndex ≤ n ^ 2` on `SignedPerm n`. -/
theorem flagMajorIndex_le_sq {n : ℕ} (w : SignedPerm n) : w.flagMajorIndex ≤ n ^ 2 := by
  rw [flagMajorIndex_def]
  have hsum : ∀ m : ℕ, (∑ i : Fin m, (2 * i.val + 1)) = m ^ 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]; ring
  calc ∑ i : Fin n, (flagExponentsEquiv n w i).val
      ≤ ∑ i : Fin n, (2 * i.val + 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (flagExponentsEquiv n w i).isLt
    _ = n ^ 2 := hsum n

end FlagFactorization

section AdinRoichman

variable {n : ℕ}

/-- The Adin–Roichman strict linear order $\prec$ on $\mathbb{Z}$, ordering negative integers by
decreasing absolute value before non-negative integers:
$-1 \prec -2 \prec \cdots \prec -n \prec 0 \prec 1 \prec 2 \prec \cdots \prec n$. -/
def adinRoichmanLt (x y : ℤ) : Prop :=
  (x < 0 ∧ y < 0 ∧ y < x) ∨ (x < 0 ∧ 0 ≤ y) ∨ (0 ≤ x ∧ 0 ≤ y ∧ x < y)

lemma adinRoichmanLt_def (x y : ℤ) :
    adinRoichmanLt x y =
      ((x < 0 ∧ y < 0 ∧ y < x) ∨ (x < 0 ∧ 0 ≤ y) ∨ (0 ≤ x ∧ 0 ≤ y ∧ x < y)) := rfl

/-- Decidability of the Adin–Roichman strict order `adinRoichmanLt`. -/
instance instDecidableRelAdinRoichmanLt : DecidableRel adinRoichmanLt :=
  fun x y ↦ inferInstanceAs
    (Decidable ((x < 0 ∧ y < 0 ∧ y < x) ∨ (x < 0 ∧ 0 ≤ y) ∨ (0 ≤ x ∧ 0 ≤ y ∧ x < y)))

/-- Irreflexivity of `adinRoichmanLt`. -/
theorem adinRoichmanLt_irrefl (x : ℤ) : ¬ adinRoichmanLt x x := by
  unfold adinRoichmanLt; omega

/-- Transitivity of `adinRoichmanLt`. -/
theorem adinRoichmanLt_trans {x y z : ℤ} (hxy : adinRoichmanLt x y)
    (hyz : adinRoichmanLt y z) : adinRoichmanLt x z := by
  unfold adinRoichmanLt at *; omega

/-- Trichotomy of `adinRoichmanLt` on `ℤ`. -/
theorem adinRoichmanLt_trichotomy (x y : ℤ) :
    adinRoichmanLt x y ∨ x = y ∨ adinRoichmanLt y x := by
  unfold adinRoichmanLt; omega

/-- Descent set $\mathrm{Des}_{\prec}(w) \subseteq \{0, \dots, n - 2\}$ of `w : SignedPerm n` with
respect to `adinRoichmanLt`, consisting of indices `i : Fin (n - 1)` where
`w(i + 1) ≺ w(i)`. -/
def flagDescentSet (w : SignedPerm n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i : Fin (n - 1) ↦
    adinRoichmanLt (w.signedVal ⟨i.val + 1, by omega⟩) (w.signedVal ⟨i.val, by omega⟩)

lemma flagDescentSet_def (w : SignedPerm n) :
    w.flagDescentSet =
      Finset.univ.filter fun i : Fin (n - 1) ↦
        adinRoichmanLt (w.signedVal ⟨i.val + 1, by omega⟩) (w.signedVal ⟨i.val, by omega⟩) := rfl

@[simp, grind =] lemma mem_flagDescentSet_iff {w : SignedPerm n} {i : Fin (n - 1)} :
    i ∈ w.flagDescentSet ↔
      adinRoichmanLt (w.signedVal ⟨i.val + 1, by omega⟩) (w.signedVal ⟨i.val, by omega⟩) := by
  simp [flagDescentSet_def]

/-- Major index $\mathrm{maj}_{\prec}(w) = \sum_{i \in \mathrm{Des}_{\prec}(w)} (i + 1)$ of
`w : SignedPerm n` with respect to the Adin–Roichman linear order `adinRoichmanLt`. -/
def flagPermMajorIndex (w : SignedPerm n) : ℕ :=
  ∑ i ∈ w.flagDescentSet, (i.val + 1)

lemma flagPermMajorIndex_def (w : SignedPerm n) :
    w.flagPermMajorIndex = ∑ i ∈ w.flagDescentSet, (i.val + 1) := rfl

@[simp] theorem flagPermMajorIndex_one (n : ℕ) : (1 : SignedPerm n).flagPermMajorIndex = 0 := by
  rw [flagPermMajorIndex_def, Finset.sum_eq_zero]
  intro i hi
  rw [mem_flagDescentSet_iff, signedVal_one, signedVal_one] at hi
  unfold adinRoichmanLt at hi
  dsimp only at hi
  omega

private lemma negCount_embedCastSucc {m : ℕ} (u : SignedPerm m) :
    (embedCastSucc u).negCount = u.negCount := by
  simp only [negCount_def, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp [isNegative_iff]

private lemma flagPermMajorIndex_embedCastSucc {m : ℕ} (u : SignedPerm m) :
    (embedCastSucc u).flagPermMajorIndex = u.flagPermMajorIndex := by
  cases m with
  | zero => rfl
  | succ d =>
    simp only [flagPermMajorIndex_def, flagDescentSet_def, Finset.sum_filter]
    change (∑ a : Fin (d + 1),
        if adinRoichmanLt ((embedCastSucc u).signedVal ⟨a.val + 1, by omega⟩)
          ((embedCastSucc u).signedVal ⟨a.val, by omega⟩)
        then a.val + 1 else 0) = _
    rw [Fin.sum_univ_castSucc]
    have hpre : ∀ i : Fin d,
        (if adinRoichmanLt ((embedCastSucc u).signedVal ⟨(i.castSucc).val + 1, by omega⟩)
            ((embedCastSucc u).signedVal ⟨(i.castSucc).val, by omega⟩)
          then (i.castSucc).val + 1 else 0) =
        if adinRoichmanLt (u.signedVal ⟨i.val + 1, by omega⟩) (u.signedVal ⟨i.val, by omega⟩)
          then i.val + 1 else 0 := fun i ↦ by
      rw [show (⟨(i.castSucc).val + 1, by omega⟩ : Fin (d + 2)) =
          (⟨i.val + 1, by omega⟩ : Fin (d + 1)).castSucc from rfl,
        show (⟨(i.castSucc).val, by omega⟩ : Fin (d + 2)) =
          (⟨i.val, by omega⟩ : Fin (d + 1)).castSucc from rfl,
        signedVal_embedCastSucc_castSucc, signedVal_embedCastSucc_castSucc, Fin.val_castSucc]
    have hlast : ¬ adinRoichmanLt ((embedCastSucc u).signedVal ⟨(Fin.last d).val + 1, by omega⟩)
        ((embedCastSucc u).signedVal ⟨(Fin.last d).val, by omega⟩) := by
      rw [show (⟨(Fin.last d).val + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) by ext; simp,
        show (⟨(Fin.last d).val, by omega⟩ : Fin (d + 2)) = (Fin.last d).castSucc by ext; simp,
        signedVal_embedCastSucc_last, signedVal_embedCastSucc_castSucc]
      have hb := signedVal_bounds u (Fin.last d)
      have hnz := signedVal_ne_zero u (Fin.last d)
      unfold adinRoichmanLt; omega
    rw [Finset.sum_congr rfl fun i _ ↦ hpre i]
    simp only [hlast, ↓reduceIte, add_zero]
    rfl

private lemma flagStep_adinRoichmanLt_iff {M : ℕ} {x y : ℤ}
    (hx0 : x ≠ 0) (hx1 : -(M : ℤ) ≤ x) (hx2 : x ≤ (M : ℤ)) (hxm1 : x ≠ -1)
    (hy0 : y ≠ 0) (hy1 : -(M : ℤ) ≤ y) (hy2 : y ≤ (M : ℤ)) (hym1 : y ≠ -1) :
    adinRoichmanLt (flagStep M x) (flagStep M y) ↔ adinRoichmanLt x y := by
  unfold flagStep adinRoichmanLt
  split_ifs <;> omega

private lemma flagStep_neg_iff_of_abs_gt_one {M : ℕ} {x : ℤ}
    (hxp : x ≠ 1) (hxm : x ≠ -1) :
    flagStep M x < 0 ↔ x < 0 := by
  unfold flagStep
  split_ifs <;> omega

private lemma adinRoichman_step_pos {m : ℕ} (v : SignedPerm (m + 1)) (p : Fin (m + 1))
    (hvp : v.signedVal p = 1)
    (hne_p_abs : ∀ {j : Fin (m + 1)}, j ≠ p → v.signedVal j ≠ 1 ∧ v.signedVal j ≠ -1) :
    2 * (flagGen (Fin.last m) * v).flagPermMajorIndex + (flagGen (Fin.last m) * v).negCount =
      2 * v.flagPermMajorIndex + v.negCount + 1 := by
  let v' := flagGen (Fin.last m) * v
  have hval_v' : ∀ j : Fin (m + 1), v'.signedVal j = flagStep (m + 1) (v.signedVal j) := fun j ↦ by
    simpa [v'] using signedVal_flagGen_mul (Fin.last m) v j
  have hv'p : v'.signedVal p = -((m : ℤ) + 1) := by rw [hval_v' p, hvp]; unfold flagStep; simp
  have hno_m1 : ∀ j : Fin (m + 1), v.signedVal j ≠ -1 := fun j ↦ by
    by_cases hj : j = p
    · rw [hj, hvp]; decide
    · exact (hne_p_abs hj).2
  have hdesc : v'.flagDescentSet = v.flagDescentSet := by
    ext i
    rw [mem_flagDescentSet_iff, mem_flagDescentSet_iff, hval_v', hval_v']
    have hb1 := signedVal_bounds v ⟨i.val + 1, by omega⟩
    have hb0 := signedVal_bounds v ⟨i.val, by omega⟩
    exact flagStep_adinRoichmanLt_iff
      (signedVal_ne_zero v _) (by omega) (by omega) (hno_m1 _)
      (signedVal_ne_zero v _) (by omega) (by omega) (hno_m1 _)
  have hmaj : v'.flagPermMajorIndex = v.flagPermMajorIndex := by
    rw [flagPermMajorIndex_def, flagPermMajorIndex_def, hdesc]
  have hneg_set : Finset.univ.filter (fun j : Fin (m + 1) ↦ v'.signedVal j < 0) =
      insert p (Finset.univ.filter fun j : Fin (m + 1) ↦ v.signedVal j < 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = p
    · subst hj; rw [hvp, hv'p]; omega
    · rw [hval_v' j]
      have hiff := flagStep_neg_iff_of_abs_gt_one (M := m + 1) (hne_p_abs hj).1 (hne_p_abs hj).2
      exact ⟨fun h ↦ Or.inr (hiff.mp h), fun h ↦ hiff.mpr (h.resolve_left hj)⟩
  have hp_not_neg : p ∉ Finset.univ.filter (fun j : Fin (m + 1) ↦ v.signedVal j < 0) := by
    simp [hvp]
  have hneg : v'.negCount = v.negCount + 1 := by
    rw [negCount_eq_card_signedVal_lt_zero, negCount_eq_card_signedVal_lt_zero, hneg_set,
      Finset.card_insert_of_notMem hp_not_neg]
  change 2 * v'.flagPermMajorIndex + v'.negCount = 2 * v.flagPermMajorIndex + v.negCount + 1
  omega

private lemma adinRoichman_step_neg {m : ℕ} (v : SignedPerm (m + 1)) (p : Fin (m + 1))
    (hp_lt_m : p.val < m) (hvp : v.signedVal p = -1)
    (hne_p_abs : ∀ {j : Fin (m + 1)}, j ≠ p → v.signedVal j ≠ 1 ∧ v.signedVal j ≠ -1) :
    2 * (flagGen (Fin.last m) * v).flagPermMajorIndex + (flagGen (Fin.last m) * v).negCount =
      2 * v.flagPermMajorIndex + v.negCount + 1 := by
  let v' := flagGen (Fin.last m) * v
  have hval_v' : ∀ j : Fin (m + 1), v'.signedVal j = flagStep (m + 1) (v.signedVal j) := fun j ↦ by
    simpa [v'] using signedVal_flagGen_mul (Fin.last m) v j
  have hv'p : v'.signedVal p = (m : ℤ) + 1 := by rw [hval_v' p, hvp]; simp [flagStep]
  have hneg_set : Finset.univ.filter (fun j : Fin (m + 1) ↦ v.signedVal j < 0) =
      insert p (Finset.univ.filter fun j : Fin (m + 1) ↦ v'.signedVal j < 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = p
    · subst hj; rw [hvp, hv'p]; omega
    · rw [hval_v' j]
      have hiff := flagStep_neg_iff_of_abs_gt_one (M := m + 1) (hne_p_abs hj).1 (hne_p_abs hj).2
      exact ⟨fun h ↦ Or.inr (hiff.mpr h), fun h ↦ hiff.mp (h.resolve_left hj)⟩
  have hp_not_neg' : p ∉ Finset.univ.filter (fun j : Fin (m + 1) ↦ v'.signedVal j < 0) := by
    simp [hv'p]; omega
  have hneg : v.negCount = v'.negCount + 1 := by
    rw [negCount_eq_card_signedVal_lt_zero, negCount_eq_card_signedVal_lt_zero, hneg_set,
      Finset.card_insert_of_notMem hp_not_neg']
  have hmin : ∀ {q : Fin (m + 1)}, q ≠ p → adinRoichmanLt (-1) (v.signedVal q) ∧
      ¬ adinRoichmanLt (v.signedVal q) (-1) := fun {q} hq ↦ by
    have hnz := signedVal_ne_zero v q
    have hm1 := (hne_p_abs hq).2
    unfold adinRoichmanLt; omega
  have hmax : ∀ {q : Fin (m + 1)}, q ≠ p → adinRoichmanLt (v'.signedVal q) ((m : ℤ) + 1) ∧
      ¬ adinRoichmanLt ((m : ℤ) + 1) (v'.signedVal q) := fun {q} hq ↦ by
    have hb := signedVal_bounds v q
    have hnz := signedVal_ne_zero v q
    have hm1 := (hne_p_abs hq).2
    rw [hval_v' q]; unfold flagStep adinRoichmanLt; split_ifs <;> omega
  let ip : Fin ((m + 1) - 1) := ⟨p.val, by omega⟩
  have hip_ne1 : (⟨ip.val + 1, by omega⟩ : Fin (m + 1)) ≠ p := fun h ↦ by
    have := congrArg Fin.val h; simp [ip] at this
  have hip_not_v : ip ∉ v.flagDescentSet := by
    rw [mem_flagDescentSet_iff]; convert (hmin hip_ne1).2 using 2
  have hip_mem_v' : ip ∈ v'.flagDescentSet := by
    rw [mem_flagDescentSet_iff]; convert (hmax hip_ne1).1 using 2
  have hother : ∀ i : Fin ((m + 1) - 1), i.val ≠ p.val → i.val + 1 ≠ p.val →
      (i ∈ v'.flagDescentSet ↔ i ∈ v.flagDescentSet) := fun i hi0 hi1 ↦ by
    rw [mem_flagDescentSet_iff, mem_flagDescentSet_iff, hval_v', hval_v']
    have hne0 : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ p := fun h ↦ hi0 (congrArg Fin.val h)
    have hne1 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ p := fun h ↦ hi1 (congrArg Fin.val h)
    have hb1 := signedVal_bounds v ⟨i.val + 1, by omega⟩
    have hb0 := signedVal_bounds v ⟨i.val, by omega⟩
    exact flagStep_adinRoichmanLt_iff
      (signedVal_ne_zero v _) (by omega) (by omega) (hne_p_abs hne1).2
      (signedVal_ne_zero v _) (by omega) (by omega) (hne_p_abs hne0).2
  have hmaj : v'.flagPermMajorIndex = v.flagPermMajorIndex + 1 := by
    by_cases hp0 : p.val = 0
    · have hset : v'.flagDescentSet = insert ip v.flagDescentSet := by
        ext i; rw [Finset.mem_insert]
        by_cases hip : i = ip
        · subst hip; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hip_mem_v'⟩
        · have hi0 : i.val ≠ p.val := fun h ↦ hip (Fin.ext h)
          exact ⟨fun h ↦ Or.inr ((hother i hi0 (by omega)).mp h),
            fun h ↦ (hother i hi0 (by omega)).mpr (h.resolve_left hip)⟩
      rw [flagPermMajorIndex_def, flagPermMajorIndex_def, hset, Finset.sum_insert hip_not_v]
      simp only [ip, hp0]; omega
    · let iq : Fin ((m + 1) - 1) := ⟨p.val - 1, by omega⟩
      have hiq_eq1 : (⟨iq.val + 1, by omega⟩ : Fin (m + 1)) = p := by ext; simp [iq]; omega
      have hiq_ne0 : (⟨iq.val, by omega⟩ : Fin (m + 1)) ≠ p := fun h ↦ by
        have := congrArg Fin.val h; simp [iq] at this; omega
      have hiq_mem_v : iq ∈ v.flagDescentSet := by
        rw [mem_flagDescentSet_iff, hiq_eq1, hvp]; exact (hmin hiq_ne0).1
      have hiq_not_v' : iq ∉ v'.flagDescentSet := by
        rw [mem_flagDescentSet_iff, hiq_eq1, hv'p]; exact (hmax hiq_ne0).2
      let S := v.flagDescentSet.erase iq
      have hv_eq : v.flagDescentSet = insert iq S := (Finset.insert_erase hiq_mem_v).symm
      have hv'_eq : v'.flagDescentSet = insert ip S := by
        ext i; simp only [S, Finset.mem_insert, Finset.mem_erase]
        by_cases hip : i = ip
        · subst hip; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hip_mem_v'⟩
        · by_cases hiq : i = iq
          · subst hiq; exact ⟨fun h ↦ absurd h hiq_not_v',
              fun h ↦ absurd (h.resolve_left hip).1 (not_not.mpr rfl)⟩
          · have hi0 : i.val ≠ p.val := fun h ↦ hip (Fin.ext h)
            have hi1 : i.val + 1 ≠ p.val := fun h ↦ hiq (Fin.ext (by simp [iq]; omega))
            exact ⟨fun h ↦ Or.inr ⟨hiq, (hother i hi0 hi1).mp h⟩,
              fun h ↦ (hother i hi0 hi1).mpr (h.resolve_left hip).2⟩
      rw [flagPermMajorIndex_def, flagPermMajorIndex_def, hv_eq, hv'_eq,
        Finset.sum_insert (Finset.notMem_erase iq _),
        Finset.sum_insert (fun h ↦ hip_not_v (Finset.mem_of_mem_erase h))]
      simp only [ip, iq]; omega
  change 2 * v'.flagPermMajorIndex + v'.negCount = 2 * v.flagPermMajorIndex + v.negCount + 1
  omega

/-- Single-step Adin–Roichman increment: left multiplication by the top flag generator
`flagGen (Fin.last m)` increases `2 * flagPermMajorIndex + negCount` by `1` whenever
`v.signedVal (Fin.last m) ≠ -1`. -/
private theorem adinRoichman_step {m : ℕ} (v : SignedPerm (m + 1))
    (hv : v.signedVal (Fin.last m) ≠ -1) :
    2 * (flagGen (Fin.last m) * v).flagPermMajorIndex + (flagGen (Fin.last m) * v).negCount =
      2 * v.flagPermMajorIndex + v.negCount + 1 := by
  let p : Fin (m + 1) := v.perm.symm ⟨0, Nat.zero_lt_succ m⟩
  have hp_perm : v.perm p = ⟨0, Nat.zero_lt_succ m⟩ := v.perm.apply_symm_apply _
  have hne_p_abs : ∀ {j : Fin (m + 1)}, j ≠ p → v.signedVal j ≠ 1 ∧ v.signedVal j ≠ -1 := by
    intro j hj
    have hperm_ne : v.perm j ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h ↦
      hj (v.perm.injective (h.trans hp_perm.symm))
    have hval_ne : (v.perm j).val ≠ 0 := Fin.val_ne_of_ne hperm_ne
    have habs := natAbs_signedVal v j
    omega
  by_cases hsp : v.sign p = false
  · exact adinRoichman_step_pos v p (by simp [signedVal_def, hp_perm, hsp]) hne_p_abs
  · have hsp_true : v.sign p = true := Bool.eq_true_of_not_eq_false hsp
    have hvp : v.signedVal p = -1 := by simp [signedVal_def, hp_perm, hsp_true]
    have hp_lt_m : p.val < m :=
      lt_of_le_of_ne (Fin.le_last p) (Fin.val_ne_of_ne fun h : p = Fin.last m ↦ hv (h ▸ hvp))
    exact adinRoichman_step_neg v p hp_lt_m hvp hne_p_abs

private lemma adinRoichman_pow_mul_embedCastSucc {m : ℕ} (u : SignedPerm m) {r : ℕ}
    (hr : r ≤ 2 * m + 1) :
    2 * (flagGen (Fin.last m) ^ r * embedCastSucc u).flagPermMajorIndex +
        (flagGen (Fin.last m) ^ r * embedCastSucc u).negCount =
      2 * u.flagPermMajorIndex + u.negCount + r := by
  induction r with
  | zero => simp [flagPermMajorIndex_embedCastSucc, negCount_embedCastSucc]
  | succ r ih =>
    have hr_lt : r < 2 * m + 1 := Nat.lt_of_succ_le hr
    have hnot_m1 : (flagGen (Fin.last m) ^ r * embedCastSucc u).signedVal (Fin.last m) ≠ -1 := by
      rw [signedVal_mul, embedCastSucc_sign_last, embedCastSucc_perm_last]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      by_cases hle : r ≤ m
      · rw [signedVal_flagGen_pow_self_of_le (by simpa using hle)]
        simp only [Fin.val_last]; omega
      · rw [signedVal_flagGen_pow_self_of_gt (by simpa using lt_of_not_ge hle)
          (by simp only [Fin.val_last]; omega)]
        simp only [Fin.val_last]; omega
    rw [pow_succ', mul_assoc, adinRoichman_step _ hnot_m1, ih (Nat.le_of_lt hr_lt), Nat.add_assoc]

/-- **Adin–Roichman Theorem**: for every signed permutation `w : SignedPerm n`, the algebraic flag
major index equals `2 * w.flagPermMajorIndex + w.negCount`. -/
theorem flagMajorIndex_eq_two_mul_add_negCount (w : SignedPerm n) :
    w.flagMajorIndex = 2 * w.flagPermMajorIndex + w.negCount := by
  suffices ∀ {m : ℕ} (k : (i : Fin m) → Fin (2 * i.val + 2)),
      (ofFlagExponents k).flagMajorIndex =
        2 * (ofFlagExponents k).flagPermMajorIndex + (ofFlagExponents k).negCount by
    simpa only [ofFlagExponents_flagExponentsEquiv] using this (flagExponentsEquiv n w)
  intro m
  induction m with
  | zero =>
    intro k
    rw [ofFlagExponents_zero, flagMajorIndex_one, flagPermMajorIndex_one, negCount_one]
  | succ m ih =>
    intro k
    let k' : (i : Fin m) → Fin (2 * i.val + 2) := fun i ↦ ⟨(k i.castSucc).val, (k i.castSucc).isLt⟩
    have hlhs : (ofFlagExponents k).flagMajorIndex =
        (ofFlagExponents k').flagMajorIndex + (k (Fin.last m)).val := by
      rw [flagMajorIndex_ofFlagExponents, flagMajorIndex_ofFlagExponents, Fin.sum_univ_castSucc]
    have hrhs : 2 * (ofFlagExponents k).flagPermMajorIndex + (ofFlagExponents k).negCount =
        2 * (ofFlagExponents k').flagPermMajorIndex + (ofFlagExponents k').negCount +
          (k (Fin.last m)).val := by
      rw [ofFlagExponents_succ]
      exact adinRoichman_pow_mul_embedCastSucc (ofFlagExponents k')
        (Nat.le_of_lt_succ (k (Fin.last m)).isLt)
    rw [hlhs, hrhs, ih k']

end AdinRoichman

section MahonianAndWitnesses

private def flagTupleSplit (m : ℕ) :
    ((i : Fin m) → Fin (2 * i.val + 2)) × Fin (2 * m + 2) ≃
      ((i : Fin (m + 1)) → Fin (2 * i.val + 2)) where
  toFun p := Fin.lastCases (motive := fun i : Fin (m + 1) ↦ Fin (2 * i.val + 2))
    ⟨p.2.val, by simp only [Fin.val_last]; exact p.2.isLt⟩
    (fun i ↦ ⟨(p.1 i).val, (p.1 i).isLt⟩)
  invFun k :=
    (fun i ↦ ⟨(k i.castSucc).val, (k i.castSucc).isLt⟩,
     ⟨(k (Fin.last m)).val, by
       have h := (k (Fin.last m)).isLt; simp only [Fin.val_last] at h; exact h⟩)
  left_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) ?_ <;> (ext; simp)
  right_inv k := funext (Fin.lastCases (by ext; simp) (fun i ↦ by ext; simp))

/-- **Mahonian generating function of `flagMajorIndex`** on the hyperoctahedral group
`SignedPerm n`:
$$\sum_{w \in B_n} q^{\mathrm{fmaj}(w)} = \prod_{i=1}^n \sum_{j=0}^{2i - 1} q^j.$$ -/
theorem sum_pow_flagMajorIndex {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ w : SignedPerm n, q ^ w.flagMajorIndex) =
      ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (2 * i), q ^ j := by
  rw [← Equiv.sum_comp (flagExponentsEquiv n).symm]
  simp only [flagExponentsEquiv_symm_apply, flagMajorIndex_ofFlagExponents]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [← Equiv.sum_comp (flagTupleSplit m)]
    have hstep : (∑ p : ((i : Fin m) → Fin (2 * i.val + 2)) × Fin (2 * m + 2),
          q ^ ∑ i : Fin (m + 1), (flagTupleSplit m p i).val) =
        (∑ k' : (i : Fin m) → Fin (2 * i.val + 2), q ^ ∑ i : Fin m, (k' i).val) *
          ∑ j ∈ Finset.range (2 * (m + 1)), q ^ j := by
      calc (∑ p : ((i : Fin m) → Fin (2 * i.val + 2)) × Fin (2 * m + 2),
              q ^ ∑ i : Fin (m + 1), (flagTupleSplit m p i).val)
          = ∑ p : ((i : Fin m) → Fin (2 * i.val + 2)) × Fin (2 * m + 2),
              q ^ (∑ i : Fin m, (p.1 i).val) * q ^ p.2.val := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Fin.sum_univ_castSucc]
            simp only [flagTupleSplit, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.lastCases_last,
              pow_add]
        _ = (∑ k' : (i : Fin m) → Fin (2 * i.val + 2), q ^ ∑ i : Fin m, (k' i).val) *
              ∑ r : Fin (2 * m + 2), q ^ r.val := by
            rw [Fintype.sum_prod_type]
            dsimp only
            rw [← Finset.sum_mul_sum]
        _ = (∑ k' : (i : Fin m) → Fin (2 * i.val + 2), q ^ ∑ i : Fin m, (k' i).val) *
              ∑ j ∈ Finset.range (2 * (m + 1)), q ^ j := by
            have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
            rw [Fin.sum_univ_eq_sum_range (fun j ↦ q ^ j) (2 * m + 2), h2]
    rw [hstep, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 m)]

/-- Concrete `SignedPerm 3` witness: the full signed reversal `(-3, -2, -1)` has `negCount = 3`,
`flagPermMajorIndex = 3`, and attains the maximal flag major index `3 ^ 2 = 9`. -/
theorem flagMajorIndex_signedRevRange_finThree :
    (signedRevRange (0 : Fin 3) 2).negCount = 3 ∧
      (signedRevRange (0 : Fin 3) 2).flagPermMajorIndex = 3 ∧
      (signedRevRange (0 : Fin 3) 2).flagMajorIndex = 9 := by
  decide

/-- Concrete `SignedPerm 3` witness: the unsigned reversal `(+3, +2, +1)` has `negCount = 0`,
`flagPermMajorIndex = 3`, flag exponents `(1, 3, 2)`, and `flagMajorIndex = 6`. -/
theorem flagMajorIndex_swap_zero_two_finThree :
    let w : SignedPerm 3 := ⟨Equiv.swap 0 2, fun _ ↦ false⟩
    w.negCount = 0 ∧ w.flagPermMajorIndex = 3 ∧ w.flagMajorIndex = 6 ∧
      (flagExponentsEquiv 3 w 0).val = 1 ∧ (flagExponentsEquiv 3 w 1).val = 3 ∧
      (flagExponentsEquiv 3 w 2).val = 2 := by
  decide

/-- Concrete `SignedPerm 3` witness with mixed signs `(+2, -3, -1)`, verifying
`negCount = 2`, `flagPermMajorIndex = 3`, and `flagMajorIndex = 8`. -/
theorem flagMajorIndex_mixed_finThree :
    let w : SignedPerm 3 :=
      ofFlagExponents fun i : Fin 3 ↦
        if h0 : i.val = 0 then ⟨1, by omega⟩
        else if h1 : i.val = 1 then ⟨2, by omega⟩
        else ⟨5, by have := i.isLt; omega⟩
    w.signedVal 0 = 2 ∧ w.signedVal 1 = -3 ∧ w.signedVal 2 = -1 ∧
      w.negCount = 2 ∧ w.flagPermMajorIndex = 3 ∧ w.flagMajorIndex = 8 := by
  decide

end MahonianAndWitnesses

end SignedPerm
