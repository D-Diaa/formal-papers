module

public import PaperLib.ModelTheory.SequentialTheory.IDelta0Exp

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import TauCeti.ModelTheory.Semantics

/-!
# Bit-Vectors, Base-$2^m$ Sequence Coding, and Separation Witnesses

Develops internal bit extraction `bitVal`, finite $\Delta_0$ bit-vector comprehension
(`exists_bitVector_of_isOrderDelta0`), polynomial pairing `polyPairFormula`, Cantor unpairing in
$\mathrm{I}\Delta_0$ (`existsUnique_unpair_of_models_iDelta0`), base-$2^m$ sequence coding
(`digitAtFormula`, `base2mSeqFormula`, `exists_base2mSeqFormula_extend`), and nontrivial model
separation witnesses (`ℕ` and `NonnegIntPoly`).

## Main declarations

- `bitVal`, `bitVal_lt_two`, `bitVal_eq_zero_or_one`, `bitVal_of_lt`, `bitVal_add_pow2_of_lt`,
  `bitVal_add_pow2_self`, `digitAtFormula`, `realize_digitAtFormula_iff`,
  `exists_bitVector_of_isOrderDelta0`.
- `polyPairFormula`, `polyPairFormula_le`, `polyPairFormula_injective`,
  `existsUnique_unpair_of_models_iDelta0`, `base2mSeqFormula`, `realize_base2mSeqFormula_iff`,
  `base2mSeqFormula_unique`, `exists_base2mSeqFormula_extend`.
- `realize_paritySentence_of_models_iDelta0Theory`, `NonnegIntPoly.not_models_iDelta0Theory`,
  `NonnegIntPoly.not_models_iDelta0ExpTheory`, `iDelta0Theory_ne_paMinusTheory`,
  `not_entails_iDelta0Theory_paMinusTheory`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

private lemma realize_bvar_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

private lemma fin_snoc_0 {α : Type*} (x : α) : Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_1 {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_2 {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_3 {α : Type*} (a b c d : α) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_4 {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_5 {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_6 {α : Type*} (a b c d e f g : α) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by ext i; fin_cases i <;> rfl

private lemma realize_subst2_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

private lemma realize_subst3_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

private lemma realize_subst4_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

private lemma isOrderDelta0_bdEqual_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁ =' t₂).IsOrderDelta0 := (BoundedFormula.IsAtomic.equal t₁ t₂).isOrderDelta0

private lemma isOrderDelta0_term_le_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.le t₂).IsOrderDelta0 := (BoundedFormula.IsAtomic.rel leSymb ![t₁, t₂]).isOrderDelta0

private lemma isOrderDelta0_term_lt_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.lt t₂).IsOrderDelta0 :=
  (isOrderDelta0_term_le_M t₁ t₂).inf (isOrderDelta0_term_le_M t₂ t₁).not

section IDelta0ExpCoding

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ iDelta0ExpTheory]

private lemma one_le_of_pos_M {x : M} (hx : 0 < x) : (1 : M) ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [zero_add] using Order.add_one_le_iff.mpr hx

private lemma pos_of_ne_zero_M {x : M} (hx : x ≠ 0) : (0 : M) < x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact lt_of_le_of_ne zero_le hx.symm

/-- Bit extraction `bitVal w i = (w / 2^i) % 2` in any model of `iDelta0ExpTheory`. -/
noncomputable def bitVal (w i : M) : M := modM (divM w (pow2 i)) 2

theorem bitVal_def (w i : M) : bitVal w i = modM (divM w (pow2 i)) 2 := rfl

private lemma two_pos_M : (0 : M) < 2 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [← one_add_one_eq_two]; exact add_pos zero_lt_one zero_lt_one

theorem bitVal_lt_two (w i : M) : bitVal w i < 2 :=
  (divMod_spec (a := divM w (pow2 i)) two_pos_M).1

theorem bitVal_eq_zero_or_one (w i : M) : bitVal w i = 0 ∨ bitVal w i = 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hlt := bitVal_lt_two w i; rw [← one_add_one_eq_two] at hlt
  rcases eq_or_ne (bitVal w i) 0 with h0 | hne
  · exact Or.inl h0
  · exact Or.inr
      (le_antisymm (Order.lt_add_one_iff.mp hlt) (one_le_of_pos_M (pos_of_ne_zero_M hne)))

theorem bitVal_of_lt {w i : M} (hw : w < pow2 i) : bitVal w i = 0 := by
  rw [bitVal_def, divM_of_lt hw, modM_of_lt two_pos_M]

theorem bitVal_add_pow2_of_lt {w i j : M} (hij : i < j) : bitVal (w + pow2 j) i = bitVal w i := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨d, hd⟩ := exists_add_of_le (Order.add_one_le_iff.mpr hij)
  have hpow : pow2 j = pow2 i * (2 * pow2 d) := by
    rw [hd, add_assoc, add_comm 1 d, pow2_add, pow2_succ_eq_two_mul]
  rw [bitVal_def, bitVal_def, hpow, divM_add_mul (pow2_pos i), modM_add_mul two_pos_M]

theorem bitVal_add_pow2_self {w j : M} (hw : w < pow2 j) : bitVal (w + pow2 j) j = 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have h12 : (1 : M) < 2 := by rw [← one_add_one_eq_two]; exact lt_add_of_pos_right 1 zero_lt_one
  rw [bitVal_def, divM_eq hw (by rw [mul_one, add_comm]), modM_of_lt h12]

/-- $\Delta_0$-formula `digitAtFormula` (`&0 = code, &1 = p, &2 = B, &3 = y`) expressing
`(code / p) % B = y` via bounded division witnesses. -/
def digitAtFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  bdExLe (&0) (bdExLe (&0) (Term.lt (L := Language.arithmetic) (&5) (&1) ⊓
    Term.lt (L := Language.arithmetic) (&3) (&2) ⊓ (&0 =' (&1 * (&2 * &4 + &3) + &5))))

theorem digitAtFormula_def :
    digitAtFormula = bdExLe (&0) (bdExLe (&0) (Term.lt (L := Language.arithmetic) (&5) (&1) ⊓
      Term.lt (L := Language.arithmetic) (&3) (&2) ⊓ (&0 =' (&1 * (&2 * &4 + &3) + &5)))) := rfl

theorem isOrderDelta0_digitAtFormula : digitAtFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (((isOrderDelta0_term_lt_M _ _).inf (isOrderDelta0_term_lt_M _ _)).inf
    (isOrderDelta0_bdEqual_M _ _)))

/-- Realization of `digitAtFormula` for positive `p` and `B`: equals `modM (divM code p) B = y`. -/
theorem realize_digitAtFormula_iff {code p B y : M} (hp : 0 < p) (hB : 0 < B) :
    digitAtFormula.Realize Empty.elim ![code, p, B, y] ↔ modM (divM code p) B = y := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [digitAtFormula_def]; simp only [realize_bdExLe, BoundedFormula.realize_inf, Term.realize_lt,
    BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_bvar_M, fin_snoc_4,
    fin_snoc_5]
  change (∃ q ≤ code, ∃ r ≤ code, (r < p ∧ y < B) ∧ code = p * (B * q + y) + r) ↔ _
  refine ⟨fun ⟨q, _, r, _, ⟨hrp, hyB⟩, hcode⟩ ↦ by rw [divM_eq hrp hcode, modM_eq hyB rfl], ?_⟩
  rintro rfl; obtain ⟨hr, hcode⟩ := divMod_spec (a := code) hp
  obtain ⟨hy, hQ⟩ := divMod_spec (a := divM code p) hB
  have h1 : divM (divM code p) B ≤ B * divM (divM code p) B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_of_pos_M hB) zero_le
  have h2 : divM code p ≤ p * divM code p := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_of_pos_M hp) zero_le
  exact ⟨_, (h1.trans (le_self_add.trans hQ.ge)).trans (h2.trans (le_self_add.trans hcode.ge)),
    _, le_add_self.trans hcode.ge, ⟨hr, hy⟩, by rw [hQ] at hcode; exact hcode⟩

/-- **Finite $\Delta_0$ Bit-Vector Comprehension in $\mathrm{I}\Delta_0 + \mathsf{Exp}$**: for any
ordered $\Delta_0$-formula `φ` with parameters `xs` and any bound `L : M`, there exists `T < pow2 L`
encoding the truth values of `φ(xs, i)` for all `i < L` in its binary digits `bitVal T i`. -/
theorem exists_bitVector_of_isOrderDelta0 {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty (k + 1)} (hφ : φ.IsOrderDelta0)
    (xs : Fin k → M) (L : M) :
    ∃ T : M, T < pow2 L ∧ ∀ i < L, bitVal T i = 1 ↔ φ.Realize Empty.elim (Fin.snoc xs i) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c, d, hw⟩ := (realize_expGraphFormula_iff L (pow2 L)).mp (pow2_spec L)
  let n := 4 + k; let params : Fin n → M := Fin.append ![L, c, d, pow2 L] xs
  let v {m : ℕ} (r : ℕ) (hr : r < m) : Language.arithmetic.Term (Empty ⊕ Fin m) := &(⟨r, hr⟩)
  let φSub : Language.arithmetic.BoundedFormula Empty (n + 4) :=
    φ.substBound (Fin.snoc (fun r : Fin k ↦ v (4 + r.val) (by omega)) (v (n + 2) (by omega)))
  let ψ : Language.arithmetic.BoundedFormula Empty (n + 1) :=
    Term.le (L := Language.arithmetic) (v n (by omega)) (v 0 (by omega)) ⟹ bdExLe (v 3 (by omega))
      (bdExLe (v 1 (by omega)) (betaRemFormula.substBound ![v 1 (by omega), v 2 (by omega),
          v n (by omega), v (n + 2) (by omega)] ⊓
          Term.lt (L := Language.arithmetic) (v (n + 1) (by omega)) (v (n + 2) (by omega))) ⊓
        bdAllLe (v n (by omega)) (Term.lt (L := Language.arithmetic) (v (n + 2) (by omega))
          (v n (by omega)) ⟹ bdExLe (v 1 (by omega))
            (betaRemFormula.substBound ![v 1 (by omega), v 2 (by omega), v (n + 2) (by omega),
              v (n + 3) (by omega)] ⊓ (digitAtFormula.substBound
                ![v (n + 1) (by omega), v (n + 3) (by omega), 1 + 1, 1] ⇔ φSub))))
  have hψ_d0 : ψ.IsOrderDelta0 := (isOrderDelta0_term_le_M _ _).imp (.bdExLe _
    ((IsOrderDelta0.bdExLe _ ((isOrderDelta0_betaRemFormula.substBound _).inf
      (isOrderDelta0_term_lt_M _ _))).inf (.bdAllLe _ ((isOrderDelta0_term_lt_M _ _).imp
        (.bdExLe _ ((isOrderDelta0_betaRemFormula.substBound _).inf
          ((isOrderDelta0_digitAtFormula.substBound _).iff (hφ.substBound _))))))))
  have hpark : ∀ r : Fin k, params ⟨4 + r.val, by dsimp [n]; omega⟩ = xs r := fun r ↦ by
    simp [params, Fin.append, Fin.addCases]
  have hψ : ∀ j : M, ψ.Realize Empty.elim (Fin.snoc params j) ↔ j ≤ L → ∃ T ≤ pow2 L,
      (∃ p ≤ c, betaRemFormula.Realize Empty.elim ![c, d, j, p] ∧ T < p) ∧
      ∀ i ≤ j, i < j → ∃ p ≤ c, betaRemFormula.Realize Empty.elim ![c, d, i, p] ∧
        (digitAtFormula.Realize Empty.elim ![T, p, 1 + 1, 1] ↔
          φ.Realize Empty.elim (Fin.snoc xs i)) := fun j ↦ by
    have hsn : ∀ {m : ℕ} (f : Fin m → M) (a : M) (i : Fin (m + 1)),
        (Fin.snoc f a : Fin (m + 1) → M) i = if h : i.val < m then f ⟨i.val, h⟩ else a :=
      fun _ _ i ↦ Fin.lastCases (by simp) (fun j ↦ by simp [j.isLt]) i
    have hφSub : ∀ T i p : M,
        φSub.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params j) T) i) p) =
          φ.Realize Empty.elim (Fin.snoc xs i) := fun T i p ↦ by
      dsimp only [φSub]; rw [realize_substBound]; congr 1; ext r
      refine Fin.lastCases (by simp [v, hsn, show n + 2 < n + 3 by omega])
        (fun r' ↦ by simp [v, hsn, show 4 + r'.val < n + 3 by omega,
          show 4 + r'.val < n + 2 by omega, show 4 + r'.val < n + 1 by omega,
          show 4 + r'.val < n by omega, hpark r']) r
    simp only [ψ, v, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
      BoundedFormula.realize_inf, realize_bdAllLe, Term.realize_lt, BoundedFormula.realize_iff,
      realize_subst4_M, realize_add, realize_one, realize_bvar_M, hφSub, hsn,
      show 0 < n by omega, show 1 < n by omega, show 2 < n by omega, show 3 < n by omega,
      show 1 < n + 1 by omega, show 2 < n + 1 by omega, show 1 < n + 2 by omega,
      show 2 < n + 2 by omega, show 1 < n + 3 by omega, show 2 < n + 3 by omega,
      show ¬ (n < n) by omega, show n < n + 1 by omega, show ¬ (n + 1 < n + 1) by omega,
      show n < n + 2 by omega, show n + 1 < n + 2 by omega, show ¬ (n + 2 < n + 2) by omega,
      show n + 1 < n + 3 by omega, show n + 2 < n + 3 by omega, show ¬ (n + 3 < n + 3) by omega,
      ↓reduceDIte]; rfl
  have hbase : ψ.Realize Empty.elim (Fin.snoc params 0) := (hψ 0).mpr fun _ ↦ by
    obtain ⟨hc0, hbr0⟩ := pow2_le_of_expWitness hw zero_le
    exact ⟨0, zero_le, ⟨pow2 0, hc0, hbr0, pow2_pos 0⟩,
      fun _ _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hstep : ∀ j : M, ψ.Realize Empty.elim (Fin.snoc params j) →
      ψ.Realize Empty.elim (Fin.snoc params (j + 1)) := fun j hj ↦ (hψ (j + 1)).mpr fun hj1 ↦ by
    have hjL : j < L := Order.add_one_le_iff.mp hj1
    obtain ⟨T, _, ⟨pj, _, hbr_pj, hTpj⟩, hbits⟩ := (hψ j).mp hj hjL.le
    rw [betaRemFormula_unique hbr_pj (betaRem_of_expWitness_le hw hjL.le)] at hTpj
    have hT_bits : ∀ i < j, bitVal T i = 1 ↔ φ.Realize Empty.elim (Fin.snoc xs i) := fun i hi ↦ by
      obtain ⟨pi, _, hbr_pi, hiff⟩ := hbits i hi.le hi
      rwa [betaRemFormula_unique hbr_pi (betaRem_of_expWitness_le hw (hi.le.trans hjL.le)),
        one_add_one_eq_two, realize_digitAtFormula_iff (pow2_pos i) two_pos_M] at hiff
    obtain ⟨hcj1, hbrj1⟩ := pow2_le_of_expWitness hw hj1
    have hmk : ∀ T' : M, T' < pow2 (j + 1) →
        (∀ i ≤ j, bitVal T' i = 1 ↔ φ.Realize Empty.elim (Fin.snoc xs i)) →
        ∃ T ≤ pow2 L, (∃ p ≤ c, betaRemFormula.Realize Empty.elim ![c, d, j + 1, p] ∧ T < p) ∧
          ∀ i ≤ j + 1, i < j + 1 → ∃ p ≤ c, betaRemFormula.Realize Empty.elim ![c, d, i, p] ∧
            (digitAtFormula.Realize Empty.elim ![T, p, 1 + 1, 1] ↔
              φ.Realize Empty.elim (Fin.snoc xs i)) := fun T' hT' hbit' ↦
      ⟨T', hT'.le.trans (pow2_mono hj1), ⟨pow2 (j + 1), hcj1, hbrj1, hT'⟩, fun i _ hi ↦
        ⟨pow2 i, (pow2_le_of_expWitness hw (hi.le.trans hj1)).1,
          (pow2_le_of_expWitness hw (hi.le.trans hj1)).2, by
          rw [one_add_one_eq_two, realize_digitAtFormula_iff (pow2_pos i) two_pos_M]
          exact hbit' i (Order.lt_add_one_iff.mp hi)⟩⟩
    by_cases hφj : φ.Realize Empty.elim (Fin.snoc xs j)
    · refine hmk (T + pow2 j) (by rw [pow2_succ]; exact add_lt_add_of_lt_of_le hTpj le_rfl)
        fun i hi ↦ ?_
      rcases lt_or_eq_of_le hi with hlt | rfl
      · rw [bitVal_add_pow2_of_lt hlt]; exact hT_bits i hlt
      · rw [bitVal_add_pow2_self hTpj]; simp [hφj]
    · refine hmk T (hTpj.trans (pow2_strictMono (lt_add_of_pos_right j zero_lt_one))) fun i hi ↦ ?_
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact hT_bits i hlt
      · rw [bitVal_of_lt hTpj]; simp [hφj, zero_ne_one]
  obtain ⟨T, _, ⟨pL, _, hbrL, hTL⟩, hbits⟩ :=
    (hψ L).mp (realize_delta0_induction hψ_d0 params hbase hstep L) le_rfl
  rw [betaRemFormula_unique hbrL (betaRem_of_expWitness_le hw le_rfl)] at hTL
  refine ⟨T, hTL, fun i hi ↦ ?_⟩
  obtain ⟨pi, _, hbr_pi, hiff⟩ := hbits i hi.le hi
  rwa [betaRemFormula_unique hbr_pi (betaRem_of_expWitness_le hw hi.le), one_add_one_eq_two,
    realize_digitAtFormula_iff (pow2_pos i) two_pos_M] at hiff

end IDelta0ExpCoding


/-! ### 4. Pairing and Base-$2^m$ Sequence Coding in $\mathrm{I}\Delta_0 + \mathsf{Exp}$ -/

/-- Polynomial pairing formula `polyPairFormula` (`&0 = a, &1 = b, &2 = p`) asserting
`(a + b) * (a + b) + a = p`. -/
def polyPairFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ((&0 + &1) * (&0 + &1) + &0) =' &2

theorem polyPairFormula_def :
    polyPairFormula = (((&0 + &1) * (&0 + &1) + &0) =' &2) := rfl

theorem isOrderDelta0_polyPairFormula : polyPairFormula.IsOrderDelta0 := isOrderDelta0_bdEqual_M _ _

@[simp, grind =] theorem realize_polyPairFormula_iff {M : Type*} [CommSemiring M] [LE M]
    [CompatibleArithmetic M] (a b p : M) :
    polyPairFormula.Realize Empty.elim ![a, b, p] ↔ (a + b) * (a + b) + a = p := by
  rw [polyPairFormula_def]
  simp only [BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_bvar_M]; rfl

/-- Both coordinates of `polyPairFormula` are bounded by `p` in any model of `paMinusTheory`. -/
theorem polyPairFormula_le {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] {a b p : M} (h : polyPairFormula.Realize Empty.elim ![a, b, p]) :
    a ≤ p ∧ b ≤ p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_polyPairFormula_iff] at h
  rcases eq_or_ne (a + b) 0 with h0 | hne
  · exact ⟨(le_antisymm (h0 ▸ le_self_add) zero_le).symm ▸ zero_le,
      (le_antisymm (h0 ▸ le_add_self) zero_le).symm ▸ zero_le⟩
  · have h1 : (1 : M) ≤ a + b := by
      simpa only [zero_add] using Order.add_one_le_iff.mpr (lt_of_le_of_ne zero_le hne.symm)
    have hmul : a + b ≤ (a + b) * (a + b) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 zero_le
    have hle : a + b ≤ p := hmul.trans (h ▸ le_self_add)
    exact ⟨le_self_add.trans hle, le_add_self.trans hle⟩

/-- `polyPairFormula` is injective in every model of `paMinusTheory`. -/
theorem polyPairFormula_injective {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {a₁ b₁ a₂ b₂ p : M}
    (h₁ : polyPairFormula.Realize Empty.elim ![a₁, b₁, p])
    (h₂ : polyPairFormula.Realize Empty.elim ![a₂, b₂, p]) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_polyPairFormula_iff] at h₁ h₂
  have hbd : ∀ {a b : M}, (a + b) * (a + b) + a = p →
      (a + b) * (a + b) ≤ p ∧ p < (a + b + 1) * (a + b + 1) := fun {a b} hp ↦ ⟨hp ▸ le_self_add, by
    rw [← hp, show (a + b + 1) * (a + b + 1) = (a + b) * (a + b) + (a + b + (a + b) + 1) by ring]
    exact add_lt_add_of_le_of_lt le_rfl
      ((le_self_add.trans le_self_add).trans_lt (lt_add_of_pos_right _ zero_lt_one))⟩
  have hlt_abs : ∀ {u v : M}, u * u ≤ p → p < (u + 1) * (u + 1) → v * v ≤ p → u < v → False :=
    fun _ hu hv huv ↦ lt_irrefl p (hu.trans_le ((mul_le_mul (Order.add_one_le_iff.mpr huv)
      (Order.add_one_le_iff.mpr huv) zero_le zero_le).trans hv))
  have hs_eq : a₁ + b₁ = a₂ + b₂ := (lt_trichotomy (a₁ + b₁) (a₂ + b₂)).elim
    (fun h ↦ (hlt_abs (hbd h₁).1 (hbd h₁).2 (hbd h₂).1 h).elim)
    (fun h ↦ h.elim id fun h' ↦ (hlt_abs (hbd h₂).1 (hbd h₂).2 (hbd h₁).1 h').elim)
  have ha_eq : a₁ = a₂ := add_left_cancel (a := (a₁ + b₁) * (a₁ + b₁)) (by rw [h₁, ← h₂, hs_eq])
  exact ⟨ha_eq, add_left_cancel (a := a₁) (ha_eq ▸ hs_eq)⟩

private lemma pairFormula_le_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {a b p : M}
    (h : pairFormula.Realize Empty.elim ![a, b, p]) : a ≤ p ∧ b ≤ p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases (realize_pairFormula_iff_of_models_peanoTheory a b p).mp h with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
  · have hb1 : (1 : M) ≤ b := by
      simpa only [zero_add] using Order.add_one_le_iff.mpr (lt_of_le_of_lt zero_le hlt)
    exact ⟨le_add_self, (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hb1 zero_le : b ≤ b * b).trans le_self_add⟩
  · exact ⟨le_add_self.trans le_self_add, le_add_self⟩

/-- Cantor pairing `pairFormula` is bijective in every model `M ⊨ iDelta0Theory`, with both
coordinates bounded by `p`. -/
theorem existsUnique_unpair_of_models_iDelta0 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0Theory] (p : M) :
    ∃! ab : M × M, pairFormula.Realize Empty.elim ![ab.1, ab.2, p] ∧ ab.1 ≤ p ∧ ab.2 ≤ p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 1 := bdExLe (&0)
    (Term.le (L := Language.arithmetic) (&1 * &1) (&0) ⊓
      Term.lt (L := Language.arithmetic) (&0) ((&1 + 1) * (&1 + 1)))
  have hφ_d0 : φ.IsOrderDelta0 :=
    .bdExLe _ ((isOrderDelta0_term_le_M _ _).inf (isOrderDelta0_term_lt_M _ _))
  have hφ : ∀ x : M, φ.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) x) ↔
      ∃ s ≤ x, s * s ≤ x ∧ x < (s + 1) * (s + 1) := fun x ↦ by
    simp only [φ, realize_bdExLe, BoundedFormula.realize_inf, Term.realize_le, Term.realize_lt,
      realize_add, realize_mul, realize_one, realize_bvar_M, fin_snoc_0, fin_snoc_1]; rfl
  obtain ⟨s, _, hs_le, _⟩ := (hφ p).mp <| realize_delta0_induction hφ_d0 default
    ((hφ 0).mpr ⟨0, le_rfl, by simp, by simp⟩) (fun x hx ↦ by
      obtain ⟨s, hsx, hle, hlt⟩ := (hφ x).mp hx
      rcases lt_or_eq_of_le (Order.add_one_le_iff.mpr hlt) with hlt' | heq
      · exact (hφ (x + 1)).mpr ⟨s, hsx.trans le_self_add, hle.trans le_self_add, hlt'⟩
      · exact (hφ (x + 1)).mpr ⟨s + 1, add_le_add hsx le_rfl, heq.ge, by
          rw [heq, show (s + 1 + 1) * (s + 1 + 1) = (s + 1) * (s + 1) + (s + 1 + (s + 1) + 1) by
            ring]
          exact lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos zero_le zero_lt_one)⟩) p
  obtain ⟨d, hd⟩ := exists_add_of_le hs_le
  have hex : ∃ ab : M × M, pairFormula.Realize Empty.elim ![ab.1, ab.2, p] := by
    rcases lt_or_ge d s with hds | hsd
    · exact ⟨(d, s), (realize_pairFormula_iff_of_models_peanoTheory d s p).mpr (Or.inl ⟨hds, hd⟩)⟩
    · obtain ⟨b, hb⟩ := exists_add_of_le hsd
      have h1 : s * s + s + b < s * s + s + (s + 1) := by
        rwa [← (show p = s * s + s + b by rw [hd, hb]; ring),
          ← (show (s + 1) * (s + 1) = s * s + s + (s + 1) by ring)]
      exact ⟨(s, b), (realize_pairFormula_iff_of_models_peanoTheory s b p).mpr
        (Or.inr ⟨Order.lt_add_one_iff.mp (lt_of_add_lt_add_left h1), by rw [hd, hb]; ring⟩)⟩
  obtain ⟨ab, hab⟩ := hex; have hle := pairFormula_le_of_paMinus hab
  refine ⟨ab, ⟨hab, hle.1, hle.2⟩, fun ⟨a', b'⟩ ⟨hab', _, _⟩ ↦ ?_⟩
  have hbounds : ∀ {a b : M}, pairFormula.Realize Empty.elim ![a, b, p] →
      (max a b) * (max a b) ≤ p ∧ p < (max a b + 1) * (max a b + 1) := fun {a b} hp ↦ by
    rcases (realize_pairFormula_iff_of_models_peanoTheory a b p).mp hp with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [max_eq_right h.le, show (b + 1) * (b + 1) = b * b + (b + (b + 1)) by ring]
      exact ⟨le_self_add, add_lt_add_of_le_of_lt le_rfl
        (h.trans (lt_add_of_pos_right b (add_pos_of_nonneg_of_pos zero_le zero_lt_one)))⟩
    · rw [max_eq_left h, show (a + 1) * (a + 1) = a * a + a + (a + 1) by ring]
      exact ⟨le_self_add.trans le_self_add, add_lt_add_of_le_of_lt le_rfl
        (Order.lt_add_one_iff.mpr h)⟩
  have hm_eq : max a' b' = max ab.1 ab.2 := by
    have hlt_abs : ∀ {u v : M}, u * u ≤ p → p < (u + 1) * (u + 1) → v * v ≤ p → u < v → False :=
      fun _ hu hv huv ↦ lt_irrefl p (hu.trans_le ((mul_le_mul (Order.add_one_le_iff.mpr huv)
        (Order.add_one_le_iff.mpr huv) zero_le zero_le).trans hv))
    exact (lt_trichotomy (max a' b') (max ab.1 ab.2)).elim
      (fun h ↦ (hlt_abs (hbounds hab').1 (hbounds hab').2 (hbounds hab).1 h).elim)
      (fun h ↦ h.elim id fun h' ↦
        (hlt_abs (hbounds hab).1 (hbounds hab).2 (hbounds hab').1 h').elim)
  rcases (realize_pairFormula_iff_of_models_peanoTheory ab.1 ab.2 p).mp hab with
    ⟨h1, hp1⟩ | ⟨h1, hp1⟩ <;> rcases (realize_pairFormula_iff_of_models_peanoTheory a' b' p).mp hab'
    with ⟨h2, hp2⟩ | ⟨h2, hp2⟩
  · rw [max_eq_right h1.le, max_eq_right h2.le] at hm_eq; subst hm_eq
    exact Prod.ext (add_left_cancel (hp2.symm.trans hp1)) rfl
  · rw [max_eq_right h1.le, max_eq_left h2] at hm_eq
    have hle' : a' * a' + a' ≤ ab.2 * ab.2 + ab.1 := le_self_add.trans (hp2.symm.trans hp1).le
    rw [hm_eq] at hle'; exact absurd (le_of_add_le_add_left hle') (not_le_of_gt h1)
  · rw [max_eq_left h1, max_eq_right h2.le] at hm_eq
    have hle' : ab.1 * ab.1 + ab.1 ≤ b' * b' + a' := le_self_add.trans (hp1.symm.trans hp2).le
    rw [← hm_eq] at hle'; exact absurd (le_of_add_le_add_left hle') (not_le_of_gt h2)
  · rw [max_eq_left h1, max_eq_left h2] at hm_eq
    exact Prod.ext hm_eq (add_left_cancel ((by rwa [hm_eq] at hp2 : p = _).symm.trans hp1))

/-- Base-$2^m$ sequence-coding formula `base2mSeqFormula` (`&0 = y, &1 = i, &2 = w`) decoding the
`i`-th base-`2^m` digit of `code` where `(m, code)` is Cantor-paired into `w`. -/
def base2mSeqFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&2) (bdExLe (&2) (pairFormula.substBound ![&3, &4, &2] ⊓
    ∃' (expGraphFormula.substBound ![&3 * &1, &5] ⊓
      ∃' (expGraphFormula.substBound ![&3, &6] ⊓ digitAtFormula.substBound ![&4, &5, &6, &0]))))

theorem base2mSeqFormula_def :
    base2mSeqFormula = bdExLe (&2) (bdExLe (&2) (pairFormula.substBound ![&3, &4, &2] ⊓
      ∃' (expGraphFormula.substBound ![&3 * &1, &5] ⊓ ∃' (expGraphFormula.substBound ![&3, &6] ⊓
        digitAtFormula.substBound ![&4, &5, &6, &0])))) := rfl

theorem isOrderSigma1_base2mSeqFormula : base2mSeqFormula.IsOrderSigma1 :=
  .bdExLe _ (.bdExLe _ ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
    ((isOrderSigma1_expGraphFormula.substBound _).inf
      ((isOrderSigma1_expGraphFormula.substBound _).inf
        (isOrderDelta0_digitAtFormula.substBound _).isOrderSigma1).ex).ex))

section Base2mSeqCoding

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ iDelta0ExpTheory]

/-- Realization of `base2mSeqFormula` in any compatible model of `iDelta0ExpTheory`. -/
theorem realize_base2mSeqFormula_iff (y i w : M) :
    base2mSeqFormula.Realize Empty.elim ![y, i, w] ↔
      ∃ m code : M, pairFormula.Realize Empty.elim ![m, code, w] ∧
        modM (divM code (pow2 (m * i))) (pow2 m) = y := by
  rw [base2mSeqFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_subst3_M, realize_subst2_M, realize_subst4_M, realize_mul, realize_bvar_M,
    fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6]
  change (∃ m ≤ w, ∃ code ≤ w, pairFormula.Realize Empty.elim ![m, code, w] ∧
    ∃ p, expGraphFormula.Realize Empty.elim ![m * i, p] ∧
      ∃ B, expGraphFormula.Realize Empty.elim ![m, B] ∧
        digitAtFormula.Realize Empty.elim ![code, p, B, y]) ↔ _
  constructor
  · rintro ⟨m, _, code, _, hpair, p, hp, B, hB, hdig⟩
    rw [(expGraphFormula_iff_eq_pow2 (m * i) p).mp hp, (expGraphFormula_iff_eq_pow2 m B).mp hB,
      realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)] at hdig
    exact ⟨m, code, hpair, hdig⟩
  · rintro ⟨m, code, hpair, hdig⟩; have hle := pairFormula_le_of_paMinus hpair
    exact ⟨m, hle.1, code, hle.2, hpair, pow2 (m * i), pow2_spec _, pow2 m, pow2_spec _,
      (realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)).mpr hdig⟩

/-- `base2mSeqFormula` is functional: each code `w` and index `i` determine a unique value `y`. -/
theorem base2mSeqFormula_unique {y₁ y₂ i w : M}
    (h₁ : base2mSeqFormula.Realize Empty.elim ![y₁, i, w])
    (h₂ : base2mSeqFormula.Realize Empty.elim ![y₂, i, w]) : y₁ = y₂ := by
  obtain ⟨m₁, c₁, hp₁, hd₁⟩ := (realize_base2mSeqFormula_iff y₁ i w).mp h₁
  obtain ⟨m₂, c₂, hp₂, hd₂⟩ := (realize_base2mSeqFormula_iff y₂ i w).mp h₂
  have hle₁ := pairFormula_le_of_paMinus hp₁; have hle₂ := pairFormula_le_of_paMinus hp₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((existsUnique_unpair_of_models_iDelta0 w).unique
    ⟨hp₁, hle₁.1, hle₁.2⟩ ⟨hp₂, hle₂.1, hle₂.2⟩)
  exact hd₁.symm.trans hd₂

private lemma digit_add_pow2_of_lt {acc m y i j : M} (hij : i < j) :
    modM (divM (acc + y * pow2 (m * j)) (pow2 (m * i))) (pow2 m) =
      modM (divM acc (pow2 (m * i))) (pow2 m) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨d, hd⟩ := exists_add_of_le (Order.add_one_le_iff.mpr hij)
  have hpow : y * pow2 (m * j) = pow2 (m * i) * (pow2 m * (y * pow2 (m * d))) := by
    rw [show m * j = m * i + (m + m * d) by rw [hd]; ring, pow2_add, pow2_add]; ring
  rw [hpow, divM_add_mul (pow2_pos _), modM_add_mul (pow2_pos _)]

private lemma digit_add_pow2_self {acc m y j : M} (hacc : acc < pow2 (m * j)) (hy : y < pow2 m) :
    modM (divM (acc + y * pow2 (m * j)) (pow2 (m * j))) (pow2 m) = y := by
  rw [divM_eq hacc (by rw [mul_comm y, add_comm]), modM_of_lt hy]

/-- **Base-$2^m$ Sequence Extension in $\mathrm{I}\Delta_0 + \mathsf{Exp}$**: for any code `w`,
new entry `x`, and index `k`, there exists `w' : M` agreeing with `w` on all `i < k` and taking
value `x` at `i = k`. -/
theorem exists_base2mSeqFormula_extend (w x k : M) :
    ∃ w' : M, ∀ i ≤ k, ∀ y : M,
      base2mSeqFormula.Realize Empty.elim ![y, i, w'] ↔
        (i < k ∧ base2mSeqFormula.Realize Empty.elim ![y, i, w]) ∨ (i = k ∧ y = x) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨⟨m, code⟩, ⟨hpair_w, _, _⟩, _⟩ := existsUnique_unpair_of_models_iDelta0 w
  let m' : M := max m (x + 1)
  have hxm' : x < pow2 m' :=
    (lt_add_of_pos_right x zero_lt_one).trans_le ((le_max_right m (x + 1)).trans (lt_pow2 m').le)
  have hBB' : pow2 m ≤ pow2 m' := pow2_mono (le_max_left m (x + 1))
  obtain ⟨c₁, d₁, hw₁⟩ := (realize_expGraphFormula_iff (m * k) (pow2 (m * k))).mp (pow2_spec _)
  obtain ⟨c₂, d₂, hw₂⟩ := (realize_expGraphFormula_iff (m' * k) (pow2 (m' * k))).mp (pow2_spec _)
  let B : M := pow2 m; let B' : M := pow2 m'; let P : M := pow2 (m' * k)
  let u : Fin 11 → M := ![m, code, m', k, c₁, d₁, c₂, d₂, B, B', P]
  let ψ : Language.arithmetic.BoundedFormula Empty 12 :=
    Term.le (L := Language.arithmetic) (&11) (&3) ⟹ bdExLe (&10)
      (bdExLe (&6) (betaRemFormula.substBound ![&6, &7, &2 * &11, &13] ⊓
          Term.lt (L := Language.arithmetic) (&12) (&13)) ⊓
      bdAllLe (&11) (Term.lt (L := Language.arithmetic) (&13) (&11) ⟹
        bdExLe (&4) (bdExLe (&6) (bdExLe (&8)
          (betaRemFormula.substBound ![&4, &5, &0 * &13, &14] ⊓
            betaRemFormula.substBound ![&6, &7, &2 * &13, &15] ⊓
            digitAtFormula.substBound ![&1, &14, &8, &16] ⊓
            digitAtFormula.substBound ![&12, &15, &9, &16])))))
  have hψ_d0 : ψ.IsOrderDelta0 := (isOrderDelta0_term_le_M _ _).imp (.bdExLe _
    ((IsOrderDelta0.bdExLe _ ((isOrderDelta0_betaRemFormula.substBound _).inf
      (isOrderDelta0_term_lt_M _ _))).inf (.bdAllLe _ ((isOrderDelta0_term_lt_M _ _).imp
        (.bdExLe _ (.bdExLe _ (.bdExLe _ ((((isOrderDelta0_betaRemFormula.substBound _).inf
          (isOrderDelta0_betaRemFormula.substBound _)).inf
          (isOrderDelta0_digitAtFormula.substBound _)).inf
          (isOrderDelta0_digitAtFormula.substBound _)))))))))
  have hψ : ∀ j : M, ψ.Realize Empty.elim (Fin.snoc u j) ↔
      j ≤ k → ∃ acc ≤ P,
        (∃ pj ≤ c₂, betaRemFormula.Realize Empty.elim ![c₂, d₂, m' * j, pj] ∧ acc < pj) ∧
        ∀ i ≤ j, i < j → ∃ p ≤ c₁, ∃ p' ≤ c₂, ∃ y ≤ B,
          betaRemFormula.Realize Empty.elim ![c₁, d₁, m * i, p] ∧
          betaRemFormula.Realize Empty.elim ![c₂, d₂, m' * i, p'] ∧
          digitAtFormula.Realize Empty.elim ![code, p, B, y] ∧
          digitAtFormula.Realize Empty.elim ![acc, p', B', y] := fun j ↦ by
    simp only [ψ, u, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
      BoundedFormula.realize_inf, realize_bdAllLe, Term.realize_lt, realize_subst4_M,
      realize_mul, realize_bvar_M]
    refine imp_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr Iff.rfl (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
          exists_congr fun _ ↦ and_congr_right fun _ ↦
            ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
             fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩)
  have hbr₁ : ∀ i ≤ k, pow2 (m * i) ≤ c₁ ∧
      betaRemFormula.Realize Empty.elim ![c₁, d₁, m * i, pow2 (m * i)] := fun i hi ↦
    pow2_le_of_expWitness hw₁ (mul_le_mul_of_nonneg_left hi zero_le)
  have hbr₂ : ∀ i ≤ k, pow2 (m' * i) ≤ c₂ ∧
      betaRemFormula.Realize Empty.elim ![c₂, d₂, m' * i, pow2 (m' * i)] := fun i hi ↦
    pow2_le_of_expWitness hw₂ (mul_le_mul_of_nonneg_left hi zero_le)
  have hbase : ψ.Realize Empty.elim (Fin.snoc u 0) := (hψ 0).mpr fun _ ↦ by
    obtain ⟨hc0, hbr0⟩ := hbr₂ 0 zero_le
    exact ⟨0, zero_le, ⟨pow2 (m' * 0), hc0, hbr0, pow2_pos _⟩,
      fun _ _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hstep : ∀ j : M, ψ.Realize Empty.elim (Fin.snoc u j) →
      ψ.Realize Empty.elim (Fin.snoc u (j + 1)) := fun j hj ↦ (hψ (j + 1)).mpr fun hj1 ↦ by
    have hjk : j < k := Order.add_one_le_iff.mp hj1
    obtain ⟨acc, _, ⟨pj, _, hbr_pj, hacc_pj⟩, hagree⟩ := (hψ j).mp hj hjk.le
    rw [betaRemFormula_unique hbr_pj (hbr₂ j hjk.le).2] at hacc_pj
    let yj : M := modM (divM code (pow2 (m * j))) B
    have hyj_lt : yj < B' :=
      (divMod_spec (a := divM code (pow2 (m * j))) (pow2_pos m)).1.trans_le hBB'
    let acc' : M := acc + yj * pow2 (m' * j)
    have hacc'_lt : acc' < pow2 (m' * (j + 1)) := calc
      acc' < pow2 (m' * j) + yj * pow2 (m' * j) := add_lt_add_of_lt_of_le hacc_pj le_rfl
      _ = (yj + 1) * pow2 (m' * j) := by ring
      _ ≤ B' * pow2 (m' * j) :=
          mul_le_mul_of_nonneg_right (Order.add_one_le_iff.mpr hyj_lt) (pow2_pos _).le
      _ = pow2 (m' * (j + 1)) := by rw [← pow2_add, mul_add, mul_one, add_comm m']
    obtain ⟨hcj1, hbrj1⟩ := hbr₂ (j + 1) hj1
    refine ⟨acc', hacc'_lt.le.trans (pow2_mono (mul_le_mul_of_nonneg_left hj1 zero_le)),
      ⟨pow2 (m' * (j + 1)), hcj1, hbrj1, hacc'_lt⟩, fun i _ hi ↦ ?_⟩
    obtain ⟨hc₁i, hbr₁i⟩ := hbr₁ i (hi.le.trans hj1)
    obtain ⟨hc₂i, hbr₂i⟩ := hbr₂ i (hi.le.trans hj1)
    refine ⟨pow2 (m * i), hc₁i, pow2 (m' * i), hc₂i, modM (divM code (pow2 (m * i))) B,
      (divMod_spec (a := divM code (pow2 (m * i))) (pow2_pos m)).1.le, hbr₁i, hbr₂i,
      (realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)).mpr rfl, ?_⟩
    rw [realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)]
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hi) with hlt | rfl
    · obtain ⟨p, _, p', _, y, _, hp, hp', hdc, hda⟩ := hagree i hlt.le hlt
      rw [betaRemFormula_unique hp hbr₁i,
        realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)] at hdc
      rw [betaRemFormula_unique hp' hbr₂i,
        realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)] at hda
      rw [digit_add_pow2_of_lt hlt, hda, ← hdc]
    · exact digit_add_pow2_self hacc_pj hyj_lt
  obtain ⟨acc, _, ⟨pk, _, hbr_pk, hacc_lt⟩, hagree⟩ :=
    (hψ k).mp (realize_delta0_induction hψ_d0 u hbase hstep k) le_rfl
  rw [betaRemFormula_unique hbr_pk (hbr₂ k le_rfl).2] at hacc_lt
  obtain ⟨w', hpair_w', _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory m' (acc + x * pow2 (m' * k))
  have hdec : ∀ (m₀ c₀ w₀ i y : M), pairFormula.Realize Empty.elim ![m₀, c₀, w₀] →
      (base2mSeqFormula.Realize Empty.elim ![y, i, w₀] ↔
        modM (divM c₀ (pow2 (m₀ * i))) (pow2 m₀) = y) := fun m₀ c₀ w₀ i y hp ↦
    ⟨fun h ↦ (base2mSeqFormula_unique h
        ((realize_base2mSeqFormula_iff _ i w₀).mpr ⟨m₀, c₀, hp, rfl⟩)).symm,
      fun h ↦ (realize_base2mSeqFormula_iff y i w₀).mpr ⟨m₀, c₀, hp, h⟩⟩
  refine ⟨w', fun i hik y ↦ ?_⟩
  rw [hdec m' (acc + x * pow2 (m' * k)) w' i y hpair_w', hdec m code w i y hpair_w]
  rcases lt_or_eq_of_le hik with hlt | rfl
  · obtain ⟨p, _, p', _, y₀, _, hp, hp', hdc, hda⟩ := hagree i hlt.le hlt
    rw [betaRemFormula_unique hp (hbr₁ i hlt.le).2,
      realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)] at hdc
    rw [betaRemFormula_unique hp' (hbr₂ i hlt.le).2,
      realize_digitAtFormula_iff (pow2_pos _) (pow2_pos _)] at hda
    rw [digit_add_pow2_of_lt hlt, hda, ← hdc]
    exact ⟨fun h ↦ Or.inl ⟨hlt, h⟩, fun h ↦ h.elim And.right fun ⟨heq, _⟩ ↦ absurd heq hlt.ne⟩
  · rw [digit_add_pow2_self hacc_lt hxm']
    exact ⟨fun h ↦ Or.inr ⟨rfl, h.symm⟩,
      fun h ↦ h.elim (fun ⟨hlt, _⟩ ↦ absurd hlt (lt_irrefl _)) (fun ⟨_, hxy⟩ ↦ hxy.symm)⟩

end Base2mSeqCoding

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

/-- Every model of `iDelta0Theory` satisfies `paritySentence`. -/
theorem realize_paritySentence_of_models_iDelta0Theory (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ iDelta0Theory] : M ⊨ paritySentence := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_paritySentence]; intro x
  obtain ⟨hr, hdiv⟩ := divMod_spec (a := x) (add_pos zero_lt_one zero_lt_one : (0 : M) < 1 + 1)
  rcases eq_or_ne (modM x (1 + 1)) 0 with h0 | hne
  · exact ⟨divM x (1 + 1), Or.inl (by rw [h0, add_zero] at hdiv; exact hdiv)⟩
  · have h1 : modM x (1 + 1) = 1 := le_antisymm (Order.lt_add_one_iff.mp hr) (by
      simpa only [zero_add] using Order.add_one_le_iff.mpr (lt_of_le_of_ne zero_le hne.symm))
    exact ⟨divM x (1 + 1), Or.inr (by rw [h1] at hdiv; exact hdiv)⟩

/-- Kaye's polynomial semiring `NonnegIntPoly` does not model `iDelta0Theory`. -/
theorem NonnegIntPoly.not_models_iDelta0Theory : ¬ (NonnegIntPoly ⊨ iDelta0Theory) := fun h ↦
  NonnegIntPoly.not_realize_paritySentence_nonnegIntPoly
    (@realize_paritySentence_of_models_iDelta0Theory NonnegIntPoly _ h)

/-- Kaye's polynomial semiring `NonnegIntPoly` does not model `iDelta0ExpTheory`. -/
theorem NonnegIntPoly.not_models_iDelta0ExpTheory : ¬ (NonnegIntPoly ⊨ iDelta0ExpTheory) :=
  fun h ↦ NonnegIntPoly.not_models_iDelta0Theory (@instModelsIDelta0OfIDelta0Exp NonnegIntPoly _ h)

/-- `iDelta0Theory` is strictly stronger than `paMinusTheory`. -/
theorem iDelta0Theory_ne_paMinusTheory : iDelta0Theory ≠ paMinusTheory := fun heq ↦
  NonnegIntPoly.not_models_iDelta0Theory (heq ▸ NonnegIntPoly.models_paMinusTheory)

/-- Semantic separation witness: `ℕ` models `iDelta0ExpTheory`, while `NonnegIntPoly` is a
nontrivial model of `paMinusTheory` refuting `iDelta0Theory`. -/
theorem not_entails_iDelta0Theory_paMinusTheory :
    ℕ ⊨ iDelta0ExpTheory ∧
      (Nontrivial NonnegIntPoly ∧ NonnegIntPoly ⊨ paMinusTheory ∧
        ¬ (NonnegIntPoly ⊨ iDelta0Theory)) :=
  ⟨inferInstance, inferInstance, inferInstance, NonnegIntPoly.not_models_iDelta0Theory⟩

end FirstOrder.Arithmetic
