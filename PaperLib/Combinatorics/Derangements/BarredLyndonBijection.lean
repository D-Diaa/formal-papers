module

public import PaperLib.Combinatorics.Derangements.BarredLyndon

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Multiset.Sort

/-!
# The Bijective Barred-Lyndon Correspondence and Multiset Factorization

This module establishes (under standard Lean axioms) the inverse Barred-Lyndon map, the full
bijection between permutation–word pairs and admissible barred words, its bivariate generating
function identity, and the Chen–Fox–Lyndon multiset bijection onto multisets of admissible barred
Lyndon words:

1. **Inverse map (`Equiv.Perm.invPermWordPair`)**:
   - Given `w : AdmBarredWords n M` with Chen–Fox–Lyndon factorization
     `L := w.1.lyndonFactorization`, positions `FactorPos L := Σ r : Fin L.length, Fin L[r].length`
     are embedded into `(List (BarredLetter M)) ×ₗ Fin L.length` via
     `((L[r].rotate k).periodicPrefix (2 * n + 1), r)`, producing an order isomorphism
     `Fin n ≃ FactorPos L`.
   - Conjugating the cyclic shift on `FactorPos L` yields `σ_inv : Perm (Fin n)` and
     `word_inv : Fin n → Fin M` satisfying `IsWeakDexWord σ_inv word_inv`.
2. **Bijection and generating function identity (`Equiv.Perm.permWordPairEquivAdmBarredWords`,
   `Equiv.Perm.sum_permWordPair_eq_sum_admBarredWords`)**:
   - `invPermWordPair` and `forwardAdmWord` are two-sided inverses, establishing
     `PermWordPair n M ≃ AdmBarredWords n M` preserving excedance count and letter-value
     multiplicities.
   - Over any `[CommSemiring R]`,
     $$\sum_{(\sigma, a) \in \mathcal{P}_{n, M}} t^{\mathrm{exc}(\sigma)} \prod_{i} x_{a(i)}
       = \sum_{w \in \mathcal{W}_{n, M}} \prod_{c \in w} x_{c.\mathrm{val}}\,
         \bigl(\text{if } c.\mathrm{unbarred} \text{ then } 1 \text{ else } t\bigr).$$
3. **Admissible Lyndon multiset bijection (`Equiv.Perm.AdmLyndon`,
   `Equiv.Perm.admBarredWordsEquivMultiset`)**:
   - `AdmLyndon M := { l : List (BarredLetter M) // IsAdmissibleLyndon l }` carries `DecidableEq`
     and `LinearOrder` lifted from `Subtype.val`.
   - The Chen–Fox–Lyndon factorization gives an equivalence between `AdmBarredWords n M` and
     multisets `μ : Multiset (AdmLyndon M)` of total length `n`, preserving arbitrary
     `CommMonoid`-valued letter products.
-/

public section

namespace Equiv.Perm

open scoped List

attribute [local instance] instDecidablePredIsExcedanceAt

/-! ### 1. Factor positions, inverse permutation–word pair, and admissibility -/

section InverseMap

private abbrev FactorPos {M : ℕ} (L : List (List (BarredLetter M))) : Type :=
  Σ r : Fin L.length, Fin L[r].length

private lemma length_getElem_le_flatten {α : Type*} :
    ∀ (L : List (List α)) (r : ℕ) (hr : r < L.length), L[r].length ≤ L.flatten.length
  | _ :: _, 0, _ => by simp
  | _ :: t, r + 1, hr => by
    simp only [List.flatten_cons, List.length_append, List.getElem_cons_succ]
    exact le_trans (length_getElem_le_flatten t r (Nat.lt_of_succ_lt_succ hr))
      (Nat.le_add_left _ _)

private lemma card_factorPos {M : ℕ} :
    ∀ (L : List (List (BarredLetter M))), Fintype.card (FactorPos L) = L.flatten.length
  | [] => by simp [FactorPos]
  | a :: t => by
    rw [Fintype.card_sigma]
    simp only [List.length_cons, Fintype.card_fin]
    rw [Fin.sum_univ_succ]
    have ih := card_factorPos t
    rw [Fintype.card_sigma] at ih
    simp only [Fintype.card_fin] at ih
    simp only [List.flatten_cons, List.length_append] at ih ⊢
    exact congrArg (a.length + ·) ih

private lemma rotate_inj_of_isPrimitive {α : Type*} {w : List α} (hw : w.IsPrimitive)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (h : w.rotate i = w.rotate j) :
    i = j := by
  have hidx := (List.nodup_iff_injective_getElem.mp hw.nodup_map_range_rotate)
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩)
    (by simpa [List.getElem_map, List.getElem_range] using h)
  exact congrArg Fin.val hidx

private lemma periodicPrefix_succ {α : Type*} {u : List α} (hu : u ≠ []) (m : ℕ) :
    u.periodicPrefix (m + 1) =
      u[0]'(List.length_pos_of_ne_nil hu) :: (u.rotate 1).periodicPrefix m := by
  have hrot : u.rotate 1 ≠ [] := by simpa [List.rotate_eq_nil_iff] using hu
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp [List.length_periodicPrefix hu, List.length_periodicPrefix hrot]
  · cases i with
    | zero =>
      rw [List.getElem_periodicPrefix hu hi₁,
        List.periodicWord_of_lt u hu (List.length_pos_of_ne_nil hu)]
      rfl
    | succ i =>
      rw [List.getElem_periodicPrefix hu hi₁, List.getElem_cons_succ,
        List.getElem_periodicPrefix hrot (by simpa using hi₂), List.periodicWord_rotate u hu 1 i]

private lemma periodicPrefix_le_of_succ_le {α : Type*} [LinearOrder α] {u v : List α}
    {m : ℕ} (hu : u ≠ []) (hv : v ≠ [])
    (h : u.periodicPrefix (m + 1) ≤ v.periodicPrefix (m + 1)) :
    u.periodicPrefix m ≤ v.periodicPrefix m := by
  by_contra hlt
  have hgt : v.periodicPrefix m < u.periodicPrefix m := lt_of_not_ge hlt
  have hpref_v : v.periodicPrefix m <+: v.periodicPrefix (m + 1) :=
    List.periodicPrefix_isPrefix_of_le v (Nat.le_succ m)
  have hpref_u : u.periodicPrefix m <+: u.periodicPrefix (m + 1) :=
    List.periodicPrefix_isPrefix_of_le u (Nat.le_succ m)
  rcases hpref_v with ⟨tv, htv⟩
  rcases hpref_u with ⟨tu, htu⟩
  have hnot : ¬ v.periodicPrefix m <+: u.periodicPrefix m := fun hp ↦ by
    have hlen_eq : (v.periodicPrefix m).length = (u.periodicPrefix m).length := by
      simp [List.length_periodicPrefix hu, List.length_periodicPrefix hv]
    have heq := List.prefix_iff_eq_take.mp hp
    rw [hlen_eq, List.take_length] at heq
    exact hgt.ne heq
  have hgt' : v.periodicPrefix (m + 1) < u.periodicPrefix (m + 1) := by
    rw [← htv, ← htu]
    exact List.append_lt_append_of_not_isPrefix hgt hnot tv tu
  exact not_le_of_gt hgt' h

private lemma head_le_head_of_le {α : Type*} [LinearOrder α] {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) (h : u ≤ v) :
    u[0]'(List.length_pos_of_ne_nil hu) ≤ v[0]'(List.length_pos_of_ne_nil hv) := by
  rcases List.exists_cons_of_ne_nil hu with ⟨a, ta, rfl⟩
  rcases List.exists_cons_of_ne_nil hv with ⟨b, tb, rfl⟩
  rcases eq_or_lt_of_le h with heq | hlt
  · obtain ⟨rfl, _⟩ := List.cons.inj heq
    exact le_rfl
  · change List.Lex (· < ·) (a :: ta) (b :: tb) at hlt
    cases hlt with
    | rel hab => exact hab.le
    | cons _ => exact le_rfl

private lemma list_lt_barred_iff_head_val {M : ℕ} {u v : List (BarredLetter M)}
    (hu : u ≠ []) (hv : v ≠ []) :
    u < v ↔
      (u[0]'(List.length_pos_of_ne_nil hu)).val < (v[0]'(List.length_pos_of_ne_nil hv)).val ∨
        ((u[0]'(List.length_pos_of_ne_nil hu)).val =
          (v[0]'(List.length_pos_of_ne_nil hv)).val ∧ u < v) := by
  rcases List.exists_cons_of_ne_nil hu with ⟨a, ta, rfl⟩
  rcases List.exists_cons_of_ne_nil hv with ⟨b, tb, rfl⟩
  simp only [List.getElem_cons_zero]
  constructor
  · intro h
    have hle : a ≤ b := head_le_head_of_le (List.cons_ne_nil a ta) (List.cons_ne_nil b tb) h.le
    rcases lt_or_eq_of_le (BarredLetter.val_le_of_le hle) with hval | hval
    · exact Or.inl hval
    · exact Or.inr ⟨hval, h⟩
  · rintro (hval | ⟨_, h⟩)
    · change List.Lex (· < ·) (a :: ta) (b :: tb)
      exact List.Lex.rel ((barredLetter_lt_iff a b).mpr (Or.inl hval))
    · exact h

private lemma isLyndon_of_isAdmissibleLyndon {M : ℕ} {l : List (BarredLetter M)}
    (h : IsAdmissibleLyndon l) : l.IsLyndon :=
  (isAdmissibleLyndon_iff.mp h).1

private def factorPosKey {M : ℕ} (n : ℕ) (L : List (List (BarredLetter M)))
    (x : FactorPos L) : List (BarredLetter M) ×ₗ Fin L.length :=
  toLex ((L[x.1].rotate x.2.val).periodicPrefix (2 * n + 1), x.1)

private lemma factorPosKey_injective {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) :
    Function.Injective (factorPosKey n L) := by
  rintro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ heq
  have hr : r₁ = r₂ := congrArg (fun z ↦ (ofLex z).2) heq
  subst hr
  have hpref : (L[r₁].rotate k₁.val).periodicPrefix (2 * n + 1) =
      (L[r₁].rotate k₂.val).periodicPrefix (2 * n + 1) :=
    congrArg (fun z ↦ (ofLex z).1) heq
  have hu_ly : L[r₁].IsLyndon := hLy L[r₁] (List.getElem_mem r₁.isLt)
  have hle_n : L[r₁].length ≤ 2 * n + 1 :=
    (length_getElem_le_flatten L r₁.val r₁.isLt).trans (by omega)
  have hrot := List.periodicPrefix_injOn_isRotated (List.IsRotated.symm ⟨k₁.val, rfl⟩)
    (List.IsRotated.symm ⟨k₂.val, rfl⟩) hle_n hpref
  have hk := rotate_inj_of_isPrimitive hu_ly.isPrimitive k₁.isLt k₂.isLt hrot
  exact congrArg (Sigma.mk r₁) (Fin.ext hk)

private noncomputable def factorKeyFinset {M : ℕ} (n : ℕ) (L : List (List (BarredLetter M))) :
    Finset (List (BarredLetter M) ×ₗ Fin L.length) :=
  Finset.univ.image (factorPosKey n L)

private lemma card_factorKeyFinset {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) :
    (factorKeyFinset n L).card = n := by
  rw [factorKeyFinset, Finset.card_image_of_injective _ (factorPosKey_injective L hLen hLy),
    Finset.card_univ, card_factorPos L, hLen]

private noncomputable def factorPosEquivKeyFinset {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) :
    FactorPos L ≃ factorKeyFinset n L :=
  Equiv.ofBijective
    (fun x ↦ ⟨factorPosKey n L x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    ⟨fun _ _ h ↦ factorPosKey_injective L hLen hLy (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩⟩

private noncomputable def posEquiv {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) : Fin n ≃ FactorPos L :=
  ((factorKeyFinset n L).orderIsoOfFin (card_factorKeyFinset L hLen hLy)).toEquiv.trans
    (factorPosEquivKeyFinset L hLen hLy).symm

private lemma factorPosKey_posEquiv {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) (i : Fin n) :
    factorPosKey n L (posEquiv L hLen hLy i) =
      ((factorKeyFinset n L).orderIsoOfFin (card_factorKeyFinset L hLen hLy) i).1 := by
  change (factorPosEquivKeyFinset L hLen hLy
    ((factorPosEquivKeyFinset L hLen hLy).symm
      ((factorKeyFinset n L).orderIsoOfFin (card_factorKeyFinset L hLen hLy) i))).1 = _
  rw [Equiv.apply_symm_apply]

private lemma posEquiv_lt_iff {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) (i j : Fin n) :
    i < j ↔
      factorPosKey n L (posEquiv L hLen hLy i) <
        factorPosKey n L (posEquiv L hLen hLy j) := by
  rw [factorPosKey_posEquiv, factorPosKey_posEquiv]
  exact ((factorKeyFinset n L).orderIsoOfFin (card_factorKeyFinset L hLen hLy)).lt_iff_lt.symm

private def shiftFactorPos {M : ℕ} (L : List (List (BarredLetter M)))
    (hLy : ∀ l ∈ L, l.IsLyndon) : Perm (FactorPos L) where
  toFun x :=
    ⟨x.1, ⟨(x.2.val + 1) % L[x.1].length,
      Nat.mod_lt _ (hLy _ (List.getElem_mem x.1.isLt)).isPrimitive.length_pos⟩⟩
  invFun x :=
    ⟨x.1, ⟨(x.2.val + L[x.1].length - 1) % L[x.1].length,
      Nat.mod_lt _ (hLy _ (List.getElem_mem x.1.isLt)).isPrimitive.length_pos⟩⟩
  left_inv := by
    rintro ⟨r, ⟨k, hk⟩⟩
    have hpos : 0 < L[r].length := (hLy _ (List.getElem_mem r.isLt)).isPrimitive.length_pos
    dsimp only
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    change ((k + 1) % L[r].length + L[r].length - 1) % L[r].length = k
    rcases Nat.lt_or_ge (k + 1) L[r].length with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
      have hsum : k + 1 + L[r].length - 1 = k + 1 * L[r].length := by omega
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    · have hEq : k + 1 = L[r].length := by omega
      rw [hEq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv := by
    rintro ⟨r, ⟨k, hk⟩⟩
    have hpos : 0 < L[r].length := (hLy _ (List.getElem_mem r.isLt)).isPrimitive.length_pos
    dsimp only
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    change ((k + L[r].length - 1) % L[r].length + 1) % L[r].length = k
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Nat.zero_add, Nat.mod_eq_of_lt (a := L[r].length - 1) (by omega),
        Nat.sub_add_cancel hpos, Nat.mod_self]
    · have hsum : k + L[r].length - 1 = (k - 1) + 1 * L[r].length := by omega
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (a := k - 1) (by omega),
        Nat.sub_add_cancel hk0, Nat.mod_eq_of_lt hk]

private lemma pow_shiftFactorPos {M : ℕ} (L : List (List (BarredLetter M)))
    (hLy : ∀ l ∈ L, l.IsLyndon) (s : ℕ) (r : Fin L.length) (k : Fin L[r].length) :
    ((shiftFactorPos L hLy ^ s) ⟨r, k⟩) =
      ⟨r, ⟨(k.val + s) % L[r].length,
        Nat.mod_lt _ (hLy _ (List.getElem_mem r.isLt)).isPrimitive.length_pos⟩⟩ := by
  induction s with
  | zero =>
    simp only [pow_zero, Perm.coe_one, id_eq, Nat.add_zero, Nat.mod_eq_of_lt k.isLt, Fin.eta]
  | succ s ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    dsimp only [shiftFactorPos, Equiv.coe_fn_mk]
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    change ((k.val + s) % L[r].length + 1) % L[r].length = (k.val + (s + 1)) % L[r].length
    rw [Nat.add_mod ((k.val + s) % L[r].length) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private noncomputable def sigmaOfFactors {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) : Perm (Fin n) :=
  (posEquiv L hLen hLy).symm.permCongr (shiftFactorPos L hLy)

private noncomputable def letterAt {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) (i : Fin n) :
    BarredLetter M :=
  L[(posEquiv L hLen hLy i).1][(posEquiv L hLen hLy i).2]

private noncomputable def wordOfFactors {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) (i : Fin n) : Fin M :=
  (letterAt L hLen hLy i).val

private lemma posEquiv_sigmaOfFactors {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) (i : Fin n) :
    posEquiv L hLen hLy (sigmaOfFactors L hLen hLy i) =
      shiftFactorPos L hLy (posEquiv L hLen hLy i) := by
  simp [sigmaOfFactors]

private lemma pow_sigmaOfFactors {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) (s : ℕ) (i : Fin n) :
    posEquiv L hLen hLy ((sigmaOfFactors L hLen hLy ^ s) i) =
      (shiftFactorPos L hLy ^ s) (posEquiv L hLen hLy i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply,
      posEquiv_sigmaOfFactors L hLen hLy, ih]

private lemma isExcedanceAt_sigmaOfFactors_iff {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hAdm : ∀ l ∈ L, IsAdmissibleLyndon l) (i : Fin n) :
    (sigmaOfFactors L hLen (fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl))).IsExcedanceAt
        i ↔
      (letterAt L hLen (fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl)) i).unbarred =
        false := by
  let hLy : ∀ l ∈ L, l.IsLyndon := fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl)
  let e := posEquiv L hLen hLy
  rcases h_ei : e i with ⟨r, k⟩
  have hσ_ei : e (sigmaOfFactors L hLen hLy i) = shiftFactorPos L hLy ⟨r, k⟩ := by
    rw [← h_ei]; exact posEquiv_sigmaOfFactors L hLen hLy i
  have hadm_r : IsAdmissibleLyndon L[r] := hAdm L[r] (List.getElem_mem r.isLt)
  obtain ⟨hly_r, hlen1, hlen2⟩ := (isAdmissibleLyndon_iff.mp hadm_r)
  have hpos : 0 < L[r].length := hly_r.isPrimitive.length_pos
  have hle_n : L[r].length ≤ 2 * n + 1 :=
    (length_getElem_le_flatten L r.val r.isLt).trans (by omega)
  rw [isExcedanceAt_iff, posEquiv_lt_iff L hLen hLy]
  have hlet : (letterAt L hLen hLy i).unbarred = (L[r][k.val]).unbarred :=
    congrArg (fun x : FactorPos L ↦ (L[x.1][x.2]).unbarred) h_ei
  change factorPosKey n L (e i) < factorPosKey n L (e (sigmaOfFactors L hLen hLy i)) ↔
    (letterAt L hLen hLy i).unbarred = false
  rw [h_ei, hσ_ei, hlet]
  dsimp only [shiftFactorPos, Equiv.coe_fn_mk, factorPosKey]
  let k' : Fin L[r].length := ⟨(k.val + 1) % L[r].length, Nat.mod_lt _ hpos⟩
  change toLex ((L[r].rotate k.val).periodicPrefix (2 * n + 1), r) <
      toLex ((L[r].rotate k'.val).periodicPrefix (2 * n + 1), r) ↔
    (L[r][k.val]).unbarred = false
  rw [Prod.Lex.toLex_lt_toLex, or_iff_left (by rintro ⟨_, hlt⟩; exact lt_irrefl r hlt)]
  have hlen_eq : (L[r].rotate k.val).length = (L[r].rotate k'.val).length := by simp
  have hlex_pp : (L[r].rotate k.val).periodicPrefix (2 * n + 1) <
      (L[r].rotate k'.val).periodicPrefix (2 * n + 1) ↔
      L[r].rotate k.val < L[r].rotate k'.val := by
    change List.Lex (· < ·) _ _ ↔ List.Lex (· < ·) _ _
    exact List.lex_periodicPrefix_iff hlen_eq (by simpa using hle_n)
  rw [hlex_pp]
  by_cases h1 : L[r].length = 1
  · have h1' : L[r.val].length = 1 := h1
    have hk_eq : k = k' := by
      refine Fin.ext ?_
      change k.val = (k.val + 1) % L[r.val].length
      rw [h1']
      omega
    have hc : (L[r][k.val]).unbarred = true :=
      hlen1 h1 _ (List.getElem_mem k.isLt)
    rw [hc, hk_eq]
    simp
  · have hge2 : 2 ≤ L[r].length := by omega
    have hadm_k := hlen2 hge2 k
    dsimp only at hadm_k
    change (L[r][k.val]).unbarred = false ↔
      (L[r][k.val]).val < (L[r][k'.val]).val ∨
        ((L[r][k.val]).val = (L[r][k'.val]).val ∧ L[r].rotate k.val < L[r].rotate k'.val)
      at hadm_k
    have hne₁ : L[r].rotate k.val ≠ [] := by
      simpa [List.rotate_eq_nil_iff] using hly_r.ne_nil
    have hne₂ : L[r].rotate k'.val ≠ [] := by
      simpa [List.rotate_eq_nil_iff] using hly_r.ne_nil
    have h0₁ : (L[r].rotate k.val)[0]'(List.length_pos_of_ne_nil hne₁) = L[r][k.val] := by
      simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt k.isLt]
    have h0₂ : (L[r].rotate k'.val)[0]'(List.length_pos_of_ne_nil hne₂) = L[r][k'.val] := by
      simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt k'.isLt]
    rw [hadm_k, ← h0₁, ← h0₂]
    exact list_lt_barred_iff_head_val hne₁ hne₂

private lemma not_decide_eq_of_iff_eq_false {P : Prop} [Decidable P] {b : Bool}
    (h : P ↔ b = false) : (!decide P) = b := by
  cases hb : b
  · rw [decide_eq_true (h.mpr hb)]; rfl
  · have hn : ¬P := fun hp ↦ Bool.noConfusion (hb.symm.trans (h.mp hp))
    rw [decide_eq_false hn]; rfl

private lemma isWeakDexWord_ofFactors {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hAdm : ∀ l ∈ L, IsAdmissibleLyndon l) :
    IsWeakDexWord (sigmaOfFactors L hLen (fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl)))
      (wordOfFactors L hLen (fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl))) := by
  let hLy : ∀ l ∈ L, l.IsLyndon := fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl)
  let e := posEquiv L hLen hLy
  let σ := sigmaOfFactors L hLen hLy
  let a := wordOfFactors L hLen hLy
  rw [isWeakDexWord_iff]
  intro j hj
  let j' : Fin n := ⟨j.val + 1, hj⟩
  have hjj' : j < j' := Nat.lt_succ_self j.val
  have hkey_lt : factorPosKey n L (e j) < factorPosKey n L (e j') :=
    (posEquiv_lt_iff L hLen hLy j j').mp hjj'
  rcases h_ej : e j with ⟨r₁, k₁⟩
  rcases h_ej' : e j' with ⟨r₂, k₂⟩
  let u₁ := L[r₁].rotate k₁.val
  let u₂ := L[r₂].rotate k₂.val
  have hly₁ : L[r₁].IsLyndon := hLy L[r₁] (List.getElem_mem r₁.isLt)
  have hly₂ : L[r₂].IsLyndon := hLy L[r₂] (List.getElem_mem r₂.isLt)
  have hu₁_ne : u₁ ≠ [] := by simpa [u₁, List.rotate_eq_nil_iff] using hly₁.ne_nil
  have hu₂_ne : u₂ ≠ [] := by simpa [u₂, List.rotate_eq_nil_iff] using hly₂.ne_nil
  have hu₁_prim : u₁.IsPrimitive := hly₁.isPrimitive.rotate k₁.val
  have hu₂_prim : u₂.IsPrimitive := hly₂.isPrimitive.rotate k₂.val
  have hu₁_0 : u₁[0]'(List.length_pos_of_ne_nil hu₁_ne) = L[r₁][k₁.val] := by
    simp only [u₁, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt k₁.isLt]
  have hu₂_0 : u₂[0]'(List.length_pos_of_ne_nil hu₂_ne) = L[r₂][k₂.val] := by
    simp only [u₂, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt k₂.isLt]
  have hpp_le : u₁.periodicPrefix (2 * n + 1) ≤ u₂.periodicPrefix (2 * n + 1) := by
    have hlt := hkey_lt
    rw [h_ej, h_ej'] at hlt
    rcases Prod.Lex.toLex_lt_toLex.mp hlt with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  have hpp₁_ne : u₁.periodicPrefix (2 * n + 1) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_periodicPrefix hu₁_ne]; omega
  have hpp₂_ne : u₂.periodicPrefix (2 * n + 1) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_periodicPrefix hu₂_ne]; omega
  have hc_le : L[r₁][k₁.val] ≤ L[r₂][k₂.val] := by
    have h0 := head_le_head_of_le hpp₁_ne hpp₂_ne hpp_le
    rw [List.getElem_periodicPrefix hu₁_ne, List.getElem_periodicPrefix hu₂_ne,
      List.periodicWord_of_lt u₁ hu₁_ne (List.length_pos_of_ne_nil hu₁_ne),
      List.periodicWord_of_lt u₂ hu₂_ne (List.length_pos_of_ne_nil hu₂_ne),
      hu₁_0, hu₂_0] at h0
    exact h0
  have hlet_j : letterAt L hLen hLy j = L[r₁][k₁.val] :=
    congrArg (fun x : FactorPos L ↦ L[x.1][x.2]) h_ej
  have hlet_j' : letterAt L hLen hLy j' = L[r₂][k₂.val] :=
    congrArg (fun x : FactorPos L ↦ L[x.1][x.2]) h_ej'
  have ha_j : a j = L[r₁][k₁.val].val := congrArg BarredLetter.val hlet_j
  have ha_j' : a j' = L[r₂][k₂.val].val := congrArg BarredLetter.val hlet_j'
  have ha_le : a j ≤ a j' := by
    rw [ha_j, ha_j']
    exact BarredLetter.val_le_of_le hc_le
  refine ⟨ha_le, fun hjdex ↦ ?_⟩
  change a j < a j'
  by_contra hnlt
  have hval_eq : L[r₁][k₁.val].val = L[r₂][k₂.val].val := by
    have hge : a j' ≤ a j := le_of_not_gt hnlt
    have ha_eq : a j = a j' := le_antisymm ha_le hge
    rwa [ha_j, ha_j'] at ha_eq
  have hex₁ : (!decide (σ.IsExcedanceAt j)) = L[r₁][k₁.val].unbarred := by
    have h := isExcedanceAt_sigmaOfFactors_iff L hLen hAdm j
    have hb_eq : (letterAt L hLen hLy j).unbarred = L[r₁][k₁.val].unbarred :=
      congrArg BarredLetter.unbarred hlet_j
    change σ.IsExcedanceAt j ↔ (letterAt L hLen hLy j).unbarred = false at h
    rw [hb_eq] at h
    exact not_decide_eq_of_iff_eq_false h
  have hex₂ : (!decide (σ.IsExcedanceAt j')) = L[r₂][k₂.val].unbarred := by
    have h := isExcedanceAt_sigmaOfFactors_iff L hLen hAdm j'
    have hb_eq : (letterAt L hLen hLy j').unbarred = L[r₂][k₂.val].unbarred :=
      congrArg BarredLetter.unbarred hlet_j'
    change σ.IsExcedanceAt j' ↔ (letterAt L hLen hLy j').unbarred = false at h
    rw [hb_eq] at h
    exact not_decide_eq_of_iff_eq_false h
  have hdex : σ.dexKey j' < σ.dexKey j := (mem_dexSet_iff σ j).mp hjdex |>.2
  rw [dexKey_lt_dexKey_iff, hex₁, hex₂] at hdex
  have hbun_le : L[r₁][k₁.val].unbarred ≤ L[r₂][k₂.val].unbarred := by
    rcases (barredLetter_le_iff L[r₁][k₁.val] L[r₂][k₂.val]).mp hc_le with hlt | ⟨_, hb⟩
    · exact absurd hval_eq (ne_of_lt hlt)
    · exact hb
  have hbun_eq : L[r₁][k₁.val].unbarred = L[r₂][k₂.val].unbarred := by
    rcases hdex with hbad | ⟨heq_b, _⟩
    · exact absurd hbad (not_lt_of_ge hbun_le)
    · exact heq_b.symm
  have hσ_lt : σ j' < σ j := by
    rcases hdex with hbad | ⟨_, hσ⟩
    · exact absurd hbad (not_lt_of_ge hbun_le)
    · exact hσ
  have hc_eq : L[r₁][k₁.val] = L[r₂][k₂.val] := BarredLetter.ext hval_eq hbun_eq
  have htail_le₁ : (u₁.rotate 1).periodicPrefix (2 * n) ≤
      (u₂.rotate 1).periodicPrefix (2 * n) := by
    have hpp_le' := hpp_le
    rw [periodicPrefix_succ hu₁_ne (2 * n), periodicPrefix_succ hu₂_ne (2 * n),
      hu₁_0, hu₂_0, hc_eq] at hpp_le'
    rcases eq_or_lt_of_le hpp_le' with heq_cons | hlt_cons
    · exact (List.cons.inj heq_cons).2.le
    · change List.Lex (· < ·) (_ :: _) (_ :: _) at hlt_cons
      cases hlt_cons with
      | rel hbad => exact absurd hbad (lt_irrefl _)
      | cons htl => exact le_of_lt htl
  have hσ_key : factorPosKey n L (e (σ j')) < factorPosKey n L (e (σ j)) :=
    (posEquiv_lt_iff L hLen hLy (σ j') (σ j)).mp hσ_lt
  have hσ_ej : e (σ j) = ⟨r₁, ⟨(k₁.val + 1) % L[r₁].length,
      Nat.mod_lt _ hly₁.isPrimitive.length_pos⟩⟩ := by
    have h := posEquiv_sigmaOfFactors L hLen hLy j
    change e (σ j) = shiftFactorPos L hLy (e j) at h
    rw [h, h_ej]
    rfl
  have hσ_ej' : e (σ j') = ⟨r₂, ⟨(k₂.val + 1) % L[r₂].length,
      Nat.mod_lt _ hly₂.isPrimitive.length_pos⟩⟩ := by
    have h := posEquiv_sigmaOfFactors L hLen hLy j'
    change e (σ j') = shiftFactorPos L hLy (e j') at h
    rw [h, h_ej']
    rfl
  have hrot₁_eq : L[r₁].rotate ((k₁.val + 1) % L[r₁].length) = u₁.rotate 1 := by
    dsimp only [u₁]
    rw [List.rotate_rotate, List.rotate_mod]
  have hrot₂_eq : L[r₂].rotate ((k₂.val + 1) % L[r₂].length) = u₂.rotate 1 := by
    dsimp only [u₂]
    rw [List.rotate_rotate, List.rotate_mod]
  rw [hσ_ej', hσ_ej] at hσ_key
  dsimp only [factorPosKey] at hσ_key
  rw [hrot₁_eq, hrot₂_eq] at hσ_key
  have hpp_le₂ : (u₂.rotate 1).periodicPrefix (2 * n + 1) ≤
      (u₁.rotate 1).periodicPrefix (2 * n + 1) := by
    rcases Prod.Lex.toLex_lt_toLex.mp hσ_key with h1 | ⟨h1, _⟩ <;> exact h1.le
  have htail_le₂ : (u₂.rotate 1).periodicPrefix (2 * n) ≤
      (u₁.rotate 1).periodicPrefix (2 * n) :=
    periodicPrefix_le_of_succ_le (by simpa [List.rotate_eq_nil_iff] using hu₂_ne)
      (by simpa [List.rotate_eq_nil_iff] using hu₁_ne) hpp_le₂
  have htail_eq : (u₁.rotate 1).periodicPrefix (2 * n) =
      (u₂.rotate 1).periodicPrefix (2 * n) := le_antisymm htail_le₁ htail_le₂
  have hu₁_len : (u₁.rotate 1).length ≤ n := by
    rw [List.length_rotate, show u₁.length = L[r₁.val].length from List.length_rotate _ _]
    exact (length_getElem_le_flatten L r₁.val r₁.isLt).trans hLen.le
  have hu₂_len : (u₂.rotate 1).length ≤ n := by
    rw [List.length_rotate, show u₂.length = L[r₂.val].length from List.length_rotate _ _]
    exact (length_getElem_le_flatten L r₂.val r₂.isLt).trans hLen.le
  have hm_bound : (u₁.rotate 1).length + (u₂.rotate 1).length -
      Nat.gcd (u₁.rotate 1).length (u₂.rotate 1).length ≤ 2 * n := by
    have hg : 1 ≤ Nat.gcd (u₁.rotate 1).length (u₂.rotate 1).length :=
      Nat.gcd_pos_of_pos_left _ (hu₁_prim.rotate 1).length_pos
    omega
  have hrot_eq : u₁.rotate 1 = u₂.rotate 1 :=
    List.eq_of_periodicPrefix_eq (hu₁_prim.rotate 1) (hu₂_prim.rotate 1) hm_bound htail_eq
  have hr₂₁ : r₂ < r₁ := by
    rcases Prod.Lex.toLex_lt_toLex.mp hσ_key with h1 | ⟨_, h2⟩
    · exact absurd hrot_eq (by rw [hrot_eq] at h1; exact fun _ ↦ lt_irrefl _ h1)
    · exact h2
  have hpp_eq : u₁.periodicPrefix (2 * n + 1) = u₂.periodicPrefix (2 * n + 1) := by
    rw [periodicPrefix_succ hu₁_ne (2 * n), periodicPrefix_succ hu₂_ne (2 * n),
      hu₁_0, hu₂_0, hc_eq, hrot_eq]
  have hr₁₂ : r₁ < r₂ := by
    rw [h_ej, h_ej'] at hkey_lt
    rcases Prod.Lex.toLex_lt_toLex.mp hkey_lt with h1 | ⟨_, h2⟩
    · exact absurd hpp_eq (by rw [hpp_eq] at h1; exact fun _ ↦ lt_irrefl _ h1)
    · exact h2
  exact lt_asymm hr₁₂ hr₂₁

private noncomputable def invPermWordPairOfFactors {n M : ℕ}
    (L : List (List (BarredLetter M))) (hLen : L.flatten.length = n)
    (hAdm : ∀ l ∈ L, IsAdmissibleLyndon l) : PermWordPair n M where
  σ := sigmaOfFactors L hLen (fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl))
  word := wordOfFactors L hLen (fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl))
  valid := isWeakDexWord_ofFactors L hLen hAdm

/-- Inverse Barred-Lyndon map sending an admissible barred word `w : AdmBarredWords n M` to a
`PermWordPair n M` via its Chen–Fox–Lyndon factorization. -/
noncomputable def invPermWordPair {n M : ℕ} (w : AdmBarredWords n M) : PermWordPair n M :=
  invPermWordPairOfFactors w.1.lyndonFactorization
    (by rw [(List.isLyndonFactorization_lyndonFactorization w.1).flatten_eq, w.2.1]) w.2.2

end InverseMap

/-! ### 2. Two-sided inverses and the Barred-Lyndon bijection -/

section BijectionProofs

private lemma orderIso_fin_ext {n : ℕ} {α : Type*} [LinearOrder α] [DecidableEq α]
    {S : Finset α} (hcard : S.card = n) (f : Fin n → α) (hf_mono : StrictMono f)
    (hf_img : Finset.univ.image f = S) (i : Fin n) :
    f i = (S.orderIsoOfFin hcard i).1 := by
  have hmem : (List.finRange n).map f ~ S.sort (· ≤ ·) := by
    refine List.perm_of_nodup_nodup_toFinset_eq ?_ (S.sort_nodup _) ?_
    · exact (List.nodup_finRange n).map hf_mono.injective
    · ext x
      simp [← hf_img]
  have hpw₁ : ((List.finRange n).map f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange n).imp fun h ↦ (hf_mono h).le
  have hpw₂ : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort _
  have heq : (List.finRange n).map f = S.sort (· ≤ ·) :=
    hmem.eq_of_pairwise' hpw₁ hpw₂
  have hget := congrArg (fun l : List α ↦ l[i.val]?) heq
  rw [List.getElem?_eq_getElem (by simp),
    List.getElem?_eq_getElem (by rw [S.length_sort, hcard]; exact i.isLt),
    Option.some.injEq, List.getElem_map, List.getElem_finRange] at hget
  simpa [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply] using hget

private lemma getElem_lyndonFactors {n M : ℕ} (p : PermWordPair n M)
    {i : ℕ} (hi : i < (lyndonFactors p).length) :
    (lyndonFactors p)[i] =
      cycleWord p ((sortedStarts p)[i]'(by simpa [lyndonFactors_def] using hi)) := by
  simp only [lyndonFactors_def, List.getElem_map]

private lemma lyndonFactors_isLyndon {n M : ℕ} (p : PermWordPair n M) :
    ∀ l ∈ lyndonFactors p, l.IsLyndon := fun l hl ↦ by
  rw [lyndonFactors_def] at hl
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
  exact (mem_starts_iff p y).mp ((mem_sortedStarts p).mp hy)

private lemma lyndonFactors_isAdmissibleLyndon {n M : ℕ} (p : PermWordPair n M) :
    ∀ l ∈ lyndonFactors p, IsAdmissibleLyndon l := fun l hl ↦ by
  rw [lyndonFactors_def] at hl
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
  exact cycleWord_isAdmissibleLyndon p ((mem_starts_iff p y).mp ((mem_sortedStarts p).mp hy))

private lemma idxOf_sortedStarts_lt {n M : ℕ} (p : PermWordPair n M) (y : starts p) :
    (sortedStarts p).idxOf y.1 < (sortedStarts p).length :=
  List.idxOf_lt_length_iff.mpr ((mem_sortedStarts p).mpr y.2)

private lemma lyndonFactors_idxOf_eq {n M : ℕ} (p : PermWordPair n M) (y : starts p) :
    (lyndonFactors p)[(sortedStarts p).idxOf y.1]'(by
        simpa [lyndonFactors_def] using idxOf_sortedStarts_lt p y) =
      cycleWord p y.1 := by
  rw [getElem_lyndonFactors p (by simpa [lyndonFactors_def] using idxOf_sortedStarts_lt p y),
    List.getElem_idxOf]

private lemma orbitEquiv_symm_pow {n M : ℕ} (p : PermWordPair n M) (a : Fin n) :
    let x := (orbitEquiv p).symm a
    (p.σ ^ x.2.val) x.1.1 = a := by
  have h := (orbitEquiv p).apply_symm_apply a
  rw [orbitEquiv_apply] at h
  exact h

private noncomputable def factorPosOfOrbit {n M : ℕ} (p : PermWordPair n M)
    (x : Σ y : starts p, Fin (orbitList p.σ y.1).length) : FactorPos (lyndonFactors p) :=
  ⟨⟨(sortedStarts p).idxOf x.1.1, by simpa [lyndonFactors_def] using idxOf_sortedStarts_lt p x.1⟩,
    ⟨x.2.val, by
      change x.2.val < ((lyndonFactors p)[(sortedStarts p).idxOf x.1.1]'
        (by simpa [lyndonFactors_def] using idxOf_sortedStarts_lt p x.1)).length
      rw [lyndonFactors_idxOf_eq p x.1, cycleWord_length_eq]
      exact x.2.isLt⟩⟩

private noncomputable def forwardFactorPos {n M : ℕ} (p : PermWordPair n M) (a : Fin n) :
    FactorPos (lyndonFactors p) :=
  factorPosOfOrbit p ((orbitEquiv p).symm a)

private lemma forwardFactorPos_key {n M : ℕ} (p : PermWordPair n M) (a : Fin n) :
    factorPosKey n (lyndonFactors p) (forwardFactorPos p a) =
      toLex ((cycleWord p a).periodicPrefix (2 * n + 1),
        (forwardFactorPos p a).1) := by
  dsimp only [forwardFactorPos, factorPosOfOrbit, factorPosKey]
  set x := (orbitEquiv p).symm a
  have ha_eq : (p.σ ^ x.2.val) x.1.1 = a := orbitEquiv_symm_pow p a
  have hL_r := lyndonFactors_idxOf_eq p x.1
  refine congrArg toLex (Prod.ext ?_ rfl)
  change (((lyndonFactors p)[(sortedStarts p).idxOf x.1.1]'
      (by simpa [lyndonFactors_def] using idxOf_sortedStarts_lt p x.1)).rotate
        x.2.val).periodicPrefix (2 * n + 1) =
    (cycleWord p a).periodicPrefix (2 * n + 1)
  rw [hL_r, ← cycleWord_pow_apply_eq_rotate, ha_eq]

private lemma strictMono_forwardFactorPos_key {n M : ℕ} (p : PermWordPair n M) :
    StrictMono (fun a : Fin n ↦ factorPosKey n (lyndonFactors p) (forwardFactorPos p a)) := by
  intro a b hab
  dsimp only
  rw [forwardFactorPos_key p a, forwardFactorPos_key p b]
  set xa := (orbitEquiv p).symm a
  set xb := (orbitEquiv p).symm b
  have ha_cyc : p.σ.SameCycle xa.1.1 a := ⟨xa.2.val, orbitEquiv_symm_pow p a⟩
  have hb_cyc : p.σ.SameCycle xb.1.1 b := ⟨xb.2.val, orbitEquiv_symm_pow p b⟩
  have hlt := (lt_iff_periodicPrefix_lex p xa.1 xb.1 ha_cyc hb_cyc).mp hab
  rcases Prod.Lex.toLex_lt_toLex.mp hlt with h1 | ⟨h1, h2⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h1)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h1, Fin.lt_def.mpr h2⟩)

private lemma posEquiv_lyndonFactors_eq {n M : ℕ} (p : PermWordPair n M) (a : Fin n) :
    posEquiv (lyndonFactors p) (lyndonFactors_flatten_length p) (lyndonFactors_isLyndon p) a =
      forwardFactorPos p a := by
  have hLen := lyndonFactors_flatten_length p
  have hLy := lyndonFactors_isLyndon p
  have hmono := strictMono_forwardFactorPos_key p
  have hinj : Function.Injective (forwardFactorPos p) := fun u v h ↦ by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact absurd (congrArg (factorPosKey n (lyndonFactors p)) h) (ne_of_lt (hmono huv))
    · rfl
    · exact absurd (congrArg (factorPosKey n (lyndonFactors p)) h).symm (ne_of_lt (hmono hvu))
  have hbij : Function.Bijective (forwardFactorPos p) :=
    (Fintype.bijective_iff_injective_and_card (forwardFactorPos p)).mpr
      ⟨hinj, by rw [Fintype.card_fin, card_factorPos (lyndonFactors p), hLen]⟩
  have himg : Finset.univ.image (fun u ↦ factorPosKey n (lyndonFactors p) (forwardFactorPos p u)) =
      factorKeyFinset n (lyndonFactors p) := by
    ext z
    simp only [factorKeyFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨forwardFactorPos p u, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨u, rfl⟩ := hbij.2 x
      exact ⟨u, rfl⟩
  apply factorPosKey_injective (lyndonFactors p) hLen hLy
  rw [factorPosKey_posEquiv (lyndonFactors p) hLen hLy a]
  exact (orderIso_fin_ext (card_factorKeyFinset (lyndonFactors p) hLen hLy)
    (fun u ↦ factorPosKey n (lyndonFactors p) (forwardFactorPos p u)) hmono himg a).symm

private lemma forwardFactorPos_sigma {n M : ℕ} (p : PermWordPair n M) (a : Fin n) :
    forwardFactorPos p (p.σ a) =
      shiftFactorPos (lyndonFactors p) (lyndonFactors_isLyndon p) (forwardFactorPos p a) := by
  set x := (orbitEquiv p).symm a
  have ha_eq : (p.σ ^ x.2.val) x.1.1 = a := orbitEquiv_symm_pow p a
  have hσa_eq : (p.σ ^ ((x.2.val + 1) % (orbitList p.σ x.1.1).length)) x.1.1 = p.σ a := by
    rw [pow_mod_length_orbitList, pow_succ', Perm.mul_apply, ha_eq]
  let x' : Σ y : starts p, Fin (orbitList p.σ y.1).length :=
    ⟨x.1, ⟨(x.2.val + 1) % (orbitList p.σ x.1.1).length,
      Nat.mod_lt _ (orbitList_length_pos p.σ x.1.1)⟩⟩
  have hx' : (orbitEquiv p).symm (p.σ a) = x' := by
    apply (orbitEquiv p).injective
    rw [(orbitEquiv p).apply_symm_apply, orbitEquiv_apply]
    exact hσa_eq.symm
  change factorPosOfOrbit p ((orbitEquiv p).symm (p.σ a)) =
    shiftFactorPos (lyndonFactors p) (lyndonFactors_isLyndon p) (factorPosOfOrbit p x)
  rw [hx']
  dsimp only [factorPosOfOrbit, shiftFactorPos, Equiv.coe_fn_mk, x']
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  dsimp only
  have hL_r := lyndonFactors_idxOf_eq p x.1
  change (x.2.val + 1) % (orbitList p.σ x.1.1).length =
    (x.2.val + 1) % ((lyndonFactors p)[(sortedStarts p).idxOf x.1.1]'
      (by simpa [lyndonFactors_def] using idxOf_sortedStarts_lt p x.1)).length
  rw [hL_r, cycleWord_length_eq]

private lemma forwardFactorPos_val {n M : ℕ} (p : PermWordPair n M) (a : Fin n) :
    ((lyndonFactors p)[(forwardFactorPos p a).1][(forwardFactorPos p a).2]).val = p.word a := by
  set x := (orbitEquiv p).symm a
  have ha_eq : (p.σ ^ x.2.val) x.1.1 = a := orbitEquiv_symm_pow p a
  have hL_r := lyndonFactors_idxOf_eq p x.1
  dsimp only [forwardFactorPos, factorPosOfOrbit]
  have hget : ((lyndonFactors p)[(sortedStarts p).idxOf x.1.1]'(by
        simpa [lyndonFactors_def] using idxOf_sortedStarts_lt p x.1))[x.2.val]'(by
          rw [hL_r, cycleWord_length_eq]; exact x.2.isLt) =
      (cycleWord p x.1.1)[x.2.val]'(by rw [cycleWord_length_eq]; exact x.2.isLt) := by
    simp only [hL_r]
  change ((((lyndonFactors p)[(sortedStarts p).idxOf x.1.1]'(by
      simpa [lyndonFactors_def] using idxOf_sortedStarts_lt p x.1))[x.2.val]'(by
        rw [hL_r, cycleWord_length_eq]; exact x.2.isLt))).val = p.word a
  rw [hget, getElem_cycleWord p x.1.1 (by rw [cycleWord_length_eq]; exact x.2.isLt),
    ha_eq, barredLetter_val]

/-- `invPermWordPair` is a left inverse to `forwardAdmWord`. -/
theorem invPermWordPair_forwardAdmWord {n M : ℕ} (p : PermWordPair n M) :
    invPermWordPair (forwardAdmWord p) = p := by
  have hinv_eq : invPermWordPair (forwardAdmWord p) =
      invPermWordPairOfFactors (lyndonFactors p) (lyndonFactors_flatten_length p)
        (lyndonFactors_isAdmissibleLyndon p) := by
    dsimp only [invPermWordPair]
    generalize_proofs hp1 hp2
    revert hp1 hp2
    rw [lyndonFactorization_forwardAdmWord p]
    intro _ _
    rfl
  rw [hinv_eq]
  let L := lyndonFactors p
  let hLen := lyndonFactors_flatten_length p
  let hLy := lyndonFactors_isLyndon p
  let e := posEquiv L hLen hLy
  refine PermWordPair.ext (Perm.ext fun a ↦ ?_) (funext fun a ↦ ?_)
  · apply e.injective
    change e (sigmaOfFactors L hLen hLy a) = e (p.σ a)
    rw [posEquiv_sigmaOfFactors L hLen hLy a, posEquiv_lyndonFactors_eq p a,
      posEquiv_lyndonFactors_eq p (p.σ a), forwardFactorPos_sigma p a]
  · change wordOfFactors L hLen hLy a = p.word a
    have hval := congrArg (fun z : FactorPos L ↦ (L[z.1][z.2]).val) (posEquiv_lyndonFactors_eq p a)
    exact hval.trans (forwardFactorPos_val p a)

private noncomputable def factorStart {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) (r : Fin L.length) : Fin n :=
  (posEquiv L hLen hLy).symm
    ⟨r, ⟨0, (hLy L[r] (List.getElem_mem r.isLt)).isPrimitive.length_pos⟩⟩

private lemma posEquiv_factorStart {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) (r : Fin L.length) :
    posEquiv L hLen hLy (factorStart L hLen hLy r) =
      ⟨r, ⟨0, (hLy L[r] (List.getElem_mem r.isLt)).isPrimitive.length_pos⟩⟩ :=
  (posEquiv L hLen hLy).apply_symm_apply _

private lemma pow_sigmaOfFactors_factorStart {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hLy : ∀ l ∈ L, l.IsLyndon) (r : Fin L.length) (s : ℕ) :
    posEquiv L hLen hLy ((sigmaOfFactors L hLen hLy ^ s) (factorStart L hLen hLy r)) =
      ⟨r, ⟨s % L[r].length,
        Nat.mod_lt _ (hLy L[r] (List.getElem_mem r.isLt)).isPrimitive.length_pos⟩⟩ := by
  rw [pow_sigmaOfFactors L hLen hLy s (factorStart L hLen hLy r),
    posEquiv_factorStart L hLen hLy r, pow_shiftFactorPos]
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  exact congrArg (· % L[r].length) (Nat.zero_add s)

private lemma orbitList_length_factorStart {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hAdm : ∀ l ∈ L, IsAdmissibleLyndon l) (r : Fin L.length) :
    let hLy : ∀ l ∈ L, l.IsLyndon := fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl)
    (orbitList (invPermWordPairOfFactors L hLen hAdm).σ (factorStart L hLen hLy r)).length =
      L[r].length := by
  let hLy : ∀ l ∈ L, l.IsLyndon := fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl)
  let p := invPermWordPairOfFactors L hLen hAdm
  let y := factorStart L hLen hLy r
  let e := posEquiv L hLen hLy
  set m := (orbitList p.σ y).length
  have hm_pos : 0 < m := orbitList_length_pos p.σ y
  have hm_dvd : L[r].length ∣ m := by
    have hpow_m : (p.σ ^ m) y = y := by
      simpa [m] using (pow_mod_length_orbitList p.σ y m).symm
    have he_m := congrArg e hpow_m
    change e ((sigmaOfFactors L hLen hLy ^ m) y) = e y at he_m
    rw [pow_sigmaOfFactors_factorStart L hLen hLy r m, posEquiv_factorStart L hLen hLy r] at he_m
    have hval := congrArg (fun x : Fin L[r].length ↦ x.val) (eq_of_heq (Sigma.ext_iff.mp he_m).2)
    exact Nat.dvd_of_mod_eq_zero (by simpa using hval)
  refine le_antisymm ?_ (Nat.le_of_dvd hm_pos hm_dvd)
  by_contra hlt
  have hLt_m : L[r].length < m := Nat.lt_of_not_ge hlt
  have hpow_L : (p.σ ^ L[r].length) y = y := by
    apply e.injective
    change e ((sigmaOfFactors L hLen hLy ^ L[r].length) y) = e y
    refine (pow_sigmaOfFactors_factorStart L hLen hLy r L[r].length).trans ?_
    rw [posEquiv_factorStart L hLen hLy r]
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    exact Nat.mod_self _
  have hget : (orbitList p.σ y)[L[r].length]'hLt_m = (orbitList p.σ y)[0]'hm_pos := by
    rw [getElem_orbitList p.σ y hLt_m, getElem_orbitList p.σ y hm_pos]
    simp only [pow_zero, Perm.coe_one, id_eq, hpow_L]
  have hidx : (⟨L[r].length, hLt_m⟩ : Fin m) = ⟨0, hm_pos⟩ :=
    (List.nodup_iff_injective_getElem.mp (nodup_orbitList p.σ y)) hget
  have hzero : L[r].length = 0 := congrArg Fin.val hidx
  exact (hLy L[r] (List.getElem_mem r.isLt)).isPrimitive.length_pos.ne' hzero

private lemma cycleWord_factorStart {n M : ℕ} (L : List (List (BarredLetter M)))
    (hLen : L.flatten.length = n) (hAdm : ∀ l ∈ L, IsAdmissibleLyndon l) (r : Fin L.length) :
    let hLy : ∀ l ∈ L, l.IsLyndon := fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl)
    cycleWord (invPermWordPairOfFactors L hLen hAdm) (factorStart L hLen hLy r) = L[r] := by
  let hLy : ∀ l ∈ L, l.IsLyndon := fun l hl ↦ isLyndon_of_isAdmissibleLyndon (hAdm l hl)
  let p := invPermWordPairOfFactors L hLen hAdm
  let y := factorStart L hLen hLy r
  let e := posEquiv L hLen hLy
  refine List.ext_getElem
    (by rw [cycleWord_length_eq, orbitList_length_factorStart L hLen hAdm r]) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_cycleWord p y hk₁]
  have hbar_eq : ∀ i : Fin n, barredLetter p i = letterAt L hLen hLy i := fun i ↦ by
    refine BarredLetter.ext (barredLetter_val p i) ?_
    rw [barredLetter_unbarred]
    have hex := isExcedanceAt_sigmaOfFactors_iff L hLen hAdm i
    change p.σ.IsExcedanceAt i ↔ (letterAt L hLen hLy i).unbarred = false at hex
    exact not_decide_eq_of_iff_eq_false hex
  have h_idx : e ((p.σ ^ k) y) = ⟨r, ⟨k, hk₂⟩⟩ := by
    change e ((sigmaOfFactors L hLen hLy ^ k) y) = _
    rw [pow_sigmaOfFactors_factorStart L hLen hLy r k]
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    exact Nat.mod_eq_of_lt hk₂
  rw [hbar_eq]
  exact congrArg (fun x : FactorPos L ↦ L[x.1][x.2]) h_idx

/-- `invPermWordPair` is a right inverse to `forwardAdmWord`. -/
theorem forwardAdmWord_invPermWordPair {n M : ℕ} (w : AdmBarredWords n M) :
    forwardAdmWord (invPermWordPair w) = w := by
  let L := w.1.lyndonFactorization
  have hfac := List.isLyndonFactorization_lyndonFactorization w.1
  have hLy : ∀ l ∈ L, l.IsLyndon := fun l hl ↦ hfac.isLyndon hl
  have hLen : L.flatten.length = n := by rw [hfac.flatten_eq, w.2.1]
  let p := invPermWordPair w
  have hp_eq : p = invPermWordPairOfFactors L hLen w.2.2 := rfl
  let e := posEquiv L hLen hLy
  let y_of : Fin L.length → Fin n := factorStart L hLen hLy
  have hcw_eq : ∀ r : Fin L.length, cycleWord p (y_of r) = L[r] :=
    fun r ↦ cycleWord_factorStart L hLen w.2.2 r
  have hy_mem : ∀ r : Fin L.length, y_of r ∈ starts p := fun r ↦ by
    rw [mem_starts_iff, hcw_eq r]
    exact hLy L[r] (List.getElem_mem r.isLt)
  have hstarts_eq : starts p = Finset.univ.image y_of := by
    ext y
    constructor
    · intro hy
      rcases he : e y with ⟨r, ⟨k, hk⟩⟩
      have hcy : p.σ.SameCycle (y_of r) y := by
        refine ⟨k, e.injective ?_⟩
        change e ((sigmaOfFactors L hLen hLy ^ k) (y_of r)) = e y
        rw [pow_sigmaOfFactors_factorStart L hLen hLy r k, he]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        exact Nat.mod_eq_of_lt hk
      obtain ⟨_, _, huniq⟩ := existsUnique_lyndonStart_of_orbit p (y_of r)
      have hy_eq : y = y_of r :=
        (huniq y ⟨hcy, (mem_starts_iff p y).mp hy⟩).trans
          (huniq (y_of r) ⟨SameCycle.rfl, (mem_starts_iff p (y_of r)).mp (hy_mem r)⟩).symm
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hy_eq.symm⟩
    · rintro hy
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
      exact hy_mem r
  have hy_inj : Function.Injective y_of := fun r₁ r₂ h ↦ by
    have h1 := congrArg e h
    rw [posEquiv_factorStart, posEquiv_factorStart] at h1
    exact (Sigma.ext_iff.mp h1).1
  have hchain : L.Pairwise (· ≥ ·) := List.isChain_iff_pairwise.mp hfac.isChain
  let κ : Fin n → OrderDual (List (BarredLetter M)) ×ₗ Fin n := fun y ↦
    toLex (OrderDual.toDual (cycleWord p y), y)
  have hκ_inj : Function.Injective κ := fun y₁ y₂ h ↦
    congrArg (fun z : OrderDual (List (BarredLetter M)) ×ₗ Fin n ↦ (ofLex z).2) h
  have hκ_mono : StrictMono (fun r : Fin L.length ↦ κ (y_of r)) := by
    intro r₁ r₂ hr
    dsimp only [κ]
    rw [Prod.Lex.toLex_lt_toLex]
    have hge : L[r₁] ≥ L[r₂] := List.pairwise_iff_getElem.mp hchain r₁.val r₂.val r₁.isLt r₂.isLt hr
    rw [← hcw_eq r₁, ← hcw_eq r₂] at hge
    rcases eq_or_lt_of_le hge with heq_cw | hgt_cw
    · right
      refine ⟨congrArg OrderDual.toDual heq_cw.symm, ?_⟩
      rw [posEquiv_lt_iff L hLen hLy (y_of r₁) (y_of r₂),
        posEquiv_factorStart, posEquiv_factorStart]
      dsimp only [factorPosKey]
      have hL_eq : L[r₁] = L[r₂] := by rw [← hcw_eq r₁, ← hcw_eq r₂, heq_cw]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp [hL_eq], hr⟩)
    · left
      exact hgt_cw
  have hperm_starts : sortedStarts p ~ List.ofFn y_of := by
    refine List.perm_of_nodup_nodup_toFinset_eq (nodup_sortedStarts p)
      (List.nodup_ofFn.mpr hy_inj) ?_
    ext y
    simp only [List.mem_toFinset, mem_sortedStarts, hstarts_eq, Finset.mem_image, Finset.mem_univ,
      true_and, List.mem_ofFn]
  have hpw_sorted : ((sortedStarts p).map κ).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    let fi : Fin (lyndonFactors p).length := ⟨i, by simpa [lyndonFactors_def] using hi⟩
    let fj : Fin (lyndonFactors p).length := ⟨j, by simpa [lyndonFactors_def] using hj⟩
    have hcw_ge : cycleWord p ((sortedStarts p)[i]'hi) ≥ cycleWord p ((sortedStarts p)[j]'hj) := by
      have hpw_f := List.isChain_iff_pairwise.mp (lyndonFactors_isChain p)
      have hle := List.pairwise_iff_getElem.mp hpw_f i j
        (by simpa [lyndonFactors_def] using hi) (by simpa [lyndonFactors_def] using hj) hij
      simpa only [getElem_lyndonFactors] using hle
    dsimp only [κ]
    rcases eq_or_lt_of_le hcw_ge with heq_cw | hgt_cw
    · refine le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨congrArg OrderDual.toDual heq_cw.symm,
        lyndonFactors_tieBreak p (Fin.lt_def.mpr hij) (by
          change (lyndonFactors p)[fi.val] = (lyndonFactors p)[fj.val]
          simp only [getElem_lyndonFactors]
          exact heq_cw.symm)⟩))
    · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hgt_cw))
  have hpw_ofFn : ((List.ofFn y_of).map κ).Pairwise (· ≤ ·) := by
    rw [List.map_ofFn, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn, Function.comp_apply]
    exact (hκ_mono (Fin.lt_def.mpr hij)).le
  have hsorted_eq : sortedStarts p = List.ofFn y_of :=
    List.map_injective_iff.mpr hκ_inj ((hperm_starts.map κ).eq_of_pairwise' hpw_sorted hpw_ofFn)
  have hlyf_eq : lyndonFactors p = L := by
    rw [lyndonFactors_def, hsorted_eq, List.map_ofFn]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn, Function.comp_apply]
    exact hcw_eq ⟨i, hi₂⟩
  apply Subtype.ext
  rw [forwardAdmWord_val, hlyf_eq, hfac.flatten_eq]

/-- Bijection between `PermWordPair n M` and `AdmBarredWords n M` via the forward and inverse
Barred-Lyndon maps. -/
noncomputable def permWordPairEquivAdmBarredWords (n M : ℕ) :
    PermWordPair n M ≃ AdmBarredWords n M where
  toFun := forwardAdmWord
  invFun := invPermWordPair
  left_inv := invPermWordPair_forwardAdmWord
  right_inv := forwardAdmWord_invPermWordPair

/-- Forward evaluation of `permWordPairEquivAdmBarredWords` equals `forwardAdmWord`. -/
@[simp, grind =] theorem permWordPairEquivAdmBarredWords_apply {n M : ℕ} (p : PermWordPair n M) :
    permWordPairEquivAdmBarredWords n M p = forwardAdmWord p := by rfl

/-- Inverse evaluation of `permWordPairEquivAdmBarredWords` equals `invPermWordPair`. -/
@[simp, grind =] theorem permWordPairEquivAdmBarredWords_symm_apply {n M : ℕ}
    (w : AdmBarredWords n M) :
    (permWordPairEquivAdmBarredWords n M).symm w = invPermWordPair w := by rfl

/-- The Barred-Lyndon bijection sends excedance count to the number of barred letters. -/
theorem permWordPairEquivAdmBarredWords_excedanceCount {n M : ℕ} (p : PermWordPair n M) :
    ((permWordPairEquivAdmBarredWords n M p).1.countP fun c ↦ !c.unbarred) =
      p.σ.excedanceCount :=
  forwardAdmWord_countP_barred p

/-- The Barred-Lyndon bijection preserves the multiset of `Fin M`-values. -/
theorem permWordPairEquivAdmBarredWords_map_val_perm {n M : ℕ} (p : PermWordPair n M) :
    (permWordPairEquivAdmBarredWords n M p).1.map BarredLetter.val ~
      (List.finRange n).map p.word :=
  forwardAdmWord_map_val_perm p

private lemma prod_map_ite_unbarred {M : ℕ} {R : Type*} [CommSemiring R] (t : R) :
    ∀ u : List (BarredLetter M),
      (u.map fun c ↦ if c.unbarred then (1 : R) else t).prod =
        t ^ (u.countP fun c ↦ !c.unbarred)
  | [] => by simp
  | c :: u => by
    rw [List.map_cons, List.prod_cons, prod_map_ite_unbarred t u, List.countP_cons]
    cases hb : c.unbarred
    · simp [pow_succ']
    · simp

/-- Bivariate generating-function identity between `PermWordPair n M` and `AdmBarredWords n M`
over any `CommSemiring R`. -/
theorem sum_permWordPair_eq_sum_admBarredWords {n M : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin M → R) (t : R) :
    (∑ p : PermWordPair n M, t ^ p.σ.excedanceCount * ∏ i : Fin n, x (p.word i)) =
      ∑ w : AdmBarredWords n M,
        ((w.1.map fun c ↦ x c.val * if c.unbarred then 1 else t).prod) := by
  refine Fintype.sum_equiv (permWordPairEquivAdmBarredWords n M) _ _ fun p ↦ ?_
  rw [permWordPairEquivAdmBarredWords_apply]
  let u := (forwardAdmWord p).1
  change t ^ p.σ.excedanceCount * ∏ i : Fin n, x (p.word i) =
    (u.map fun c ↦ x c.val * if c.unbarred = true then (1 : R) else t).prod
  rw [List.prod_map_mul (l := u) (f := fun c ↦ x c.val)
      (g := fun c ↦ if c.unbarred = true then (1 : R) else t),
    mul_comm ((u.map fun c ↦ x c.val).prod)]
  congr 1
  · rw [prod_map_ite_unbarred t u, forwardAdmWord_countP_barred p]
  · have hperm : u.map (fun c ↦ x c.val) ~ (List.finRange n).map (fun i ↦ x (p.word i)) := by
      have h := (forwardAdmWord_map_val_perm p).map x
      simpa only [List.map_map, Function.comp_def] using h
    rw [hperm.prod_eq]
    have hofFn : (List.finRange n).map (fun i ↦ x (p.word i)) =
        List.ofFn (fun i ↦ x (p.word i)) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hofFn, List.prod_ofFn]

end BijectionProofs

/-! ### 3. Admissible Lyndon words and the Chen–Fox–Lyndon multiset bijection -/

section MultisetFactorization

/-- The subtype of admissible barred Lyndon words over `Fin M`, inheriting `DecidableEq` and
`LinearOrder` from `List (BarredLetter M)`. -/
abbrev AdmLyndon (M : ℕ) : Type :=
  { l : List (BarredLetter M) // IsAdmissibleLyndon l }

private lemma list_sum_map_length_lyndonFactorization {M : ℕ} (w : List (BarredLetter M)) :
    (w.lyndonFactorization.map List.length).sum = w.length := by
  rw [← List.length_flatten, (List.isLyndonFactorization_lyndonFactorization w).flatten_eq]

private lemma isChain_ge_map_val {M : ℕ} (L' : List (AdmLyndon M))
    (h : L'.Pairwise (· ≥ ·)) : (L'.map Subtype.val).IsChain (· ≥ ·) := by
  rw [List.isChain_iff_pairwise, List.pairwise_map]
  exact h.imp fun hge ↦ hge

private lemma map_val_attach_adm {M : ℕ} (L : List (List (BarredLetter M)))
    (h : ∀ l ∈ L, IsAdmissibleLyndon l) :
    (L.attach.map fun x ↦ (⟨x.1, h x.1 x.2⟩ : AdmLyndon M)).map Subtype.val = L := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

/-- Chen–Fox–Lyndon factorization bijection between `AdmBarredWords n M` and multisets of
admissible barred Lyndon words of total length `n`. -/
noncomputable def admBarredWordsEquivMultiset (n M : ℕ) :
    AdmBarredWords n M ≃
      { μ : Multiset (AdmLyndon M) // (μ.map (fun l ↦ l.1.length)).sum = n } where
  toFun w :=
    let L' : List (AdmLyndon M) :=
      w.1.lyndonFactorization.attach.map fun x ↦ ⟨x.1, w.2.2 x.1 x.2⟩
    have hmap : L'.map Subtype.val = w.1.lyndonFactorization :=
      map_val_attach_adm w.1.lyndonFactorization w.2.2
    ⟨↑L', by
      rw [Multiset.map_coe, Multiset.sum_coe,
        show L'.map (fun l : AdmLyndon M ↦ l.1.length) = (L'.map Subtype.val).map List.length
          from by simp,
        hmap, list_sum_map_length_lyndonFactorization, w.2.1]⟩
  invFun μ :=
    let L' : List (AdmLyndon M) := μ.1.sort (· ≥ ·)
    let L : List (List (BarredLetter M)) := L'.map Subtype.val
    let w := L.flatten
    have hlyf : w.lyndonFactorization = L := by
      symm
      rw [List.lyndonFactorization_eq_iff, List.isLyndonFactorization_iff]
      refine ⟨fun l hl ↦ ?_, isChain_ge_map_val L' (Multiset.pairwise_sort μ.1 (· ≥ ·)), rfl⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
      exact isLyndon_of_isAdmissibleLyndon a.2
    have hlen : w.length = n := by
      have hsort_eq : (↑L' : Multiset (AdmLyndon M)) = μ.1 := Multiset.sort_eq μ.1 (· ≥ ·)
      calc w.length = (L.map List.length).sum := List.length_flatten
        _ = (L'.map (fun l : AdmLyndon M ↦ l.1.length)).sum := by simp [L]
        _ = ((↑L' : Multiset (AdmLyndon M)).map (fun l : AdmLyndon M ↦ l.1.length)).sum := by
            rw [Multiset.map_coe, Multiset.sum_coe]
        _ = (μ.1.map (fun l : AdmLyndon M ↦ l.1.length)).sum := by rw [hsort_eq]
        _ = n := μ.2
    ⟨w, hlen, fun l hl ↦ by
      rw [hlyf] at hl
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
      exact a.2⟩
  left_inv w := by
    apply Subtype.ext
    dsimp only
    let L' : List (AdmLyndon M) :=
      w.1.lyndonFactorization.attach.map fun x ↦ ⟨x.1, w.2.2 x.1 x.2⟩
    have hmap : L'.map Subtype.val = w.1.lyndonFactorization :=
      map_val_attach_adm w.1.lyndonFactorization w.2.2
    let Ls := ((↑L' : Multiset (AdmLyndon M)).sort (· ≥ ·)).map Subtype.val
    have hperm : Ls ~ w.1.lyndonFactorization := by
      rw [← hmap]
      refine List.Perm.map _ ?_
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    have hpw_s : Ls.Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]
      exact (Multiset.pairwise_sort (L' : Multiset (AdmLyndon M)) (· ≥ ·)).imp fun h ↦ h
    have hpw_w : w.1.lyndonFactorization.Pairwise (· ≥ ·) :=
      List.isChain_iff_pairwise.mp (List.isLyndonFactorization_lyndonFactorization w.1).isChain
    have hLs : Ls = w.1.lyndonFactorization := hperm.eq_of_pairwise' hpw_s hpw_w
    dsimp only [Ls] at hLs
    rw [hLs, (List.isLyndonFactorization_lyndonFactorization w.1).flatten_eq]
  right_inv μ := by
    apply Subtype.ext
    dsimp only
    let L' : List (AdmLyndon M) := μ.1.sort (· ≥ ·)
    let L : List (List (BarredLetter M)) := L'.map Subtype.val
    let w := L.flatten
    have hlyf : w.lyndonFactorization = L := by
      symm
      rw [List.lyndonFactorization_eq_iff, List.isLyndonFactorization_iff]
      refine ⟨fun l hl ↦ ?_, isChain_ge_map_val L' (Multiset.pairwise_sort μ.1 (· ≥ ·)), rfl⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
      exact isLyndon_of_isAdmissibleLyndon a.2
    have hAdm_w : ∀ l ∈ w.lyndonFactorization, IsAdmissibleLyndon l := fun l hl ↦ by
      have hl' : l ∈ L := hlyf ▸ hl
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl'
      exact a.2
    let L'' : List (AdmLyndon M) :=
      w.lyndonFactorization.attach.map fun x ↦ ⟨x.1, hAdm_w x.1 x.2⟩
    change (↑L'' : Multiset (AdmLyndon M)) = μ.1
    have hmap : L''.map Subtype.val = L'.map Subtype.val := by
      rw [map_val_attach_adm w.lyndonFactorization hAdm_w, hlyf]
    have hL'' : L'' = L' := List.map_injective_iff.mpr Subtype.val_injective hmap
    rw [hL'']
    exact Multiset.sort_eq μ.1 (· ≥ ·)

/-- Weight preservation across `admBarredWordsEquivMultiset` for any `CommMonoid`-valued product
on `BarredLetter M`. -/
theorem admBarredWordsEquivMultiset_prod {n M : ℕ} {α : Type*} [CommMonoid α]
    (f : BarredLetter M → α) (w : AdmBarredWords n M) :
    (w.1.map f).prod =
      ((admBarredWordsEquivMultiset n M w).1.map fun l ↦ (l.1.map f).prod).prod := by
  let L' : List (AdmLyndon M) :=
    w.1.lyndonFactorization.attach.map fun x ↦ ⟨x.1, w.2.2 x.1 x.2⟩
  have hmap : L'.map Subtype.val = w.1.lyndonFactorization :=
    map_val_attach_adm w.1.lyndonFactorization w.2.2
  have hw_eq : w.1 = w.1.lyndonFactorization.flatten :=
    (List.isLyndonFactorization_lyndonFactorization w.1).flatten_eq.symm
  calc (w.1.map f).prod
      = ((w.1.lyndonFactorization.flatten).map f).prod := by rw [← hw_eq]
    _ = ((w.1.lyndonFactorization.map (List.map f)).flatten).prod := by rw [List.map_flatten]
    _ = (w.1.lyndonFactorization.map fun l ↦ (l.map f).prod).prod := by
        rw [List.prod_flatten, List.map_map, Function.comp_def]
    _ = (L'.map fun l : AdmLyndon M ↦ (l.1.map f).prod).prod := by
        rw [← hmap, List.map_map, Function.comp_def]
    _ = ((admBarredWordsEquivMultiset n M w).1.map fun l ↦ (l.1.map f).prod).prod := by
        dsimp only [admBarredWordsEquivMultiset, Equiv.coe_fn_mk]
        rw [Multiset.map_coe, Multiset.prod_coe]

/-- Symmetric weight preservation across `(admBarredWordsEquivMultiset n M).symm`. -/
theorem admBarredWordsEquivMultiset_symm_prod {n M : ℕ} {α : Type*} [CommMonoid α]
    (f : BarredLetter M → α)
    (μ : { μ : Multiset (AdmLyndon M) // (μ.map (fun l ↦ l.1.length)).sum = n }) :
    (((admBarredWordsEquivMultiset n M).symm μ).1.map f).prod =
      (μ.1.map fun l ↦ (l.1.map f).prod).prod := by
  have h := admBarredWordsEquivMultiset_prod f ((admBarredWordsEquivMultiset n M).symm μ)
  rwa [(admBarredWordsEquivMultiset n M).apply_symm_apply μ] at h

end MultisetFactorization

end Equiv.Perm
