module

public import PaperLib.NumberTheory.LSeries.SubringZeta.CompositionCount

import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leading Irreducible Composition Families, Low-Rank Counts, and Separating Example

This module establishes closed-form formulas for the leading irreducible composition families
$g_{[e]}(p)$, $g_{(\beta, 1, \dots, 1)}(p)$, and $g_{[\alpha_0, \alpha_1]}(p)$, derives the exact
low-dimensional irreducible subring counts $g_2(p^e) = 1$, $g_3(p^2) = 1$, and $g_3(p^3) = p + 1$,
and gives an explicit $3 \times 3$ matrix example separating irreducible and reducible index-$4$
subrings of $\mathbb{Z}^3$.

## Main declarations

* `NumberTheory.irredCompCount_singleton`: $g_{[e]}(p) = 1$ for $e \ge 1$.
* `NumberTheory.ofIrredOffDiag_mem_two_row_iff`, `NumberTheory.prime_pow_dvd_mul_sub_one_iff`,
  `NumberTheory.equivModZeroOrOneTuples`, `NumberTheory.card_irredTailCore`:
  two-row lattice membership criterion and $p$-adic idempotent-tuple counting infrastructure.
* `NumberTheory.irredCompCount_head_replicate_one`: hook composition formula for
  $(\beta, 1, \dots, 1)$ with $\beta \ge 2$.
* `NumberTheory.irredCompCount_pair`: general two-part composition formula $g_{[\alpha_0,
  \alpha_1]}(p)$.
* `NumberTheory.irredSubringCount_two_dim`, `NumberTheory.irredSubringCount_three_two`,
  `NumberTheory.irredSubringCount_three_three`,
  `NumberTheory.irred_vs_reducible_finThree_example`.
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory

open Matrix (ofIrredOffDiag intLatticeSubgroup ofIrredOffDiag_diag ofIrredOffDiag_of_lt
  ofIrredOffDiag_isUpperTriangular col_mem_intLatticeSubgroup)

section IrredFamilies

private lemma dvd_congr_eq {a b c : ℤ} (h : b = c) : a ∣ b ↔ a ∣ c := h ▸ Iff.rfl

/-- For prime `p` and `1 ≤ e`, the singleton composition `[e]` has `irredCompCount p [e] = 1`. -/
theorem irredCompCount_singleton {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    irredCompCount p [e] = 1 := by
  rw [irredCompCount_def]
  have hα : ∀ k ∈ [e], 1 ≤ k := fun k hk ↦ by simp only [List.mem_singleton] at hk; omega
  rw [Nat.card_congr (irredCompEquivOffDiag hp hα)]
  have : Unique (IrredOffDiag p [e]) :=
    { default :=
        ⟨fun i j hij ↦ absurd hij (by rw [Fin.eq_zero i, Fin.eq_zero j]; exact lt_irrefl 0),
         fun i j hij ↦ absurd hij (by rw [Fin.eq_zero i, Fin.eq_zero j]; exact lt_irrefl 0),
         fun i _ hi ↦ by simp at hi⟩
      uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦
        absurd hij (by rw [Fin.eq_zero i, Fin.eq_zero j]; exact lt_irrefl 0)) }
  exact Nat.card_unique

/-- Two-row lattice membership criterion for `Matrix.ofIrredOffDiag` when all coordinates outside
rows `0` and `k` vanish. -/
lemma ofIrredOffDiag_mem_two_row_iff {p : ℕ} (hp : 0 < p)
    {α : List ℕ} (hα_pos : 0 < α.length) (a : ∀ i j : Fin α.length, i < j → ℕ)
    (k : Fin α.length)
    (hcol_k : ∀ r : Fin α.length, 0 < r.val → r < k →
      ofIrredOffDiag p α a r.castSucc k.castSucc = 0)
    {w : Fin (α.length + 1) → ℤ} (hw_ab : ∀ r : Fin (α.length + 1), k.castSucc < r → w r = 0)
    (hw_mid : ∀ r : Fin α.length, 0 < r.val → r < k → w r.castSucc = 0) :
    w ∈ intLatticeSubgroup (ofIrredOffDiag p α a) ↔
      (p : ℤ) ^ α[k] ∣ w k.castSucc ∧
        (p : ℤ) ^ α[0] ∣
          (w 0 - (w k.castSucc / (p : ℤ) ^ α[k]) * ofIrredOffDiag p α a 0 k.castSucc) := by
  let A := ofIrredOffDiag p α a; have hU := ofIrredOffDiag_isUpperTriangular p α a
  have hdiag := ofIrredOffDiag_diag_vec_ne_zero hp a
  have hk_diag : A k.castSucc k.castSucc = (p : ℤ) ^ α[k] := ofIrredOffDiag_diag p α a k
  have h0_diag : A 0 0 = (p : ℤ) ^ α[0] := by
    rw [show (0 : Fin (α.length + 1)) = (⟨0, hα_pos⟩ : Fin α.length).castSucc from rfl]
    exact ofIrredOffDiag_diag p α a ⟨0, hα_pos⟩
  change w ∈ intLatticeSubgroup A ↔ _
  rw [hU.mem_intLatticeSubgroup_iff_of_trailing_zero hdiag hw_ab]
  dsimp only [A] at hk_diag h0_diag ⊢; rw [hk_diag]
  have htail : ∀ hdvd_k : (p : ℤ) ^ α[k] ∣ w k.castSucc, ∀ r : Fin (α.length + 1), 0 < r →
      (w - (w k.castSucc / (p : ℤ) ^ α[k]) • A.col k.castSucc) r = 0 := fun hdvd_k r hr ↦ by
    by_cases hkr : k.castSucc ≤ r
    · simpa [A, hk_diag] using hU.sub_div_smul_col_eq_zero hw_ab (hk_diag ▸ hdvd_k) hkr
    · have hr_lt : r < k.castSucc := lt_of_not_ge hkr
      let r' : Fin α.length := ⟨r.val, lt_trans hr_lt k.isLt⟩
      rw [show r = r'.castSucc from rfl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
      have hr'_lt : r' < k :=
        Fin.castSucc_lt_castSucc_iff.mp (show r'.castSucc < k.castSucc from hr_lt)
      dsimp only [A]; rw [hw_mid r' hr hr'_lt, hcol_k r' hr hr'_lt, mul_zero, sub_zero]
  constructor
  · rintro ⟨hdvd_k, hsub⟩; refine ⟨hdvd_k, ?_⟩
    have hdvd_0 := (hU.mem_intLatticeSubgroup_iff_of_pos_eq_zero hdiag (htail hdvd_k)).mp hsub
    rwa [h0_diag, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hdvd_0
  · rintro ⟨hdvd_k, hdvd_0⟩; refine ⟨hdvd_k, ?_⟩
    rw [hU.mem_intLatticeSubgroup_iff_of_pos_eq_zero hdiag (htail hdvd_k), h0_diag]
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using hdvd_0

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ a : ℕ, a ≠ 0 → ∃ v b : ℕ, ¬ p ∣ b ∧ a = p ^ v * b
  | a, ha => by
    by_cases hpa : p ∣ a
    · have ha_ne : a / p ≠ 0 := by
        obtain ⟨q, hq⟩ := hpa; have hq0 : q ≠ 0 := fun h ↦ ha (by simp [hq, h])
        rw [hq, Nat.mul_div_cancel_left _ hp.pos]; exact hq0
      have : a / p < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) hp.one_lt
      obtain ⟨v, b, hpb, hab⟩ := exists_pow_mul_not_dvd hp (a / p) ha_ne
      exact ⟨v + 1, b, hpb, by calc a = p * (a / p) := (Nat.mul_div_cancel' hpa).symm
        _ = p ^ (v + 1) * b := by rw [hab, pow_succ', mul_assoc]⟩
    · exact ⟨0, a, hpa, by simp⟩
termination_by a => a

/-- Modulo `p ^ k`, an integer `a` satisfies `p ^ k ∣ a * (a - 1)` iff `a % p ^ k ∈ {0, 1}`. -/
lemma prime_pow_dvd_mul_sub_one_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (a : ℕ) :
    (p : ℤ) ^ k ∣ (a : ℤ) * ((a : ℤ) - 1) ↔ a % p ^ k = 0 ∨ a % p ^ k = 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hM1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  constructor
  · intro hdvd; by_cases hpa : (p : ℤ) ∣ (a : ℤ)
    · have hp_not : ¬ (p : ℤ) ∣ ((a : ℤ) - 1) := fun hsub ↦
        hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hpa hsub))
      have hcop := (hpZ.irreducible.coprime_iff_not_dvd.mpr hp_not).pow_left (m := k)
      exact Or.inl (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp
        (by simpa using hcop.dvd_of_dvd_mul_right hdvd)))
    · have hcop := (hpZ.irreducible.coprime_iff_not_dvd.mpr hpa).pow_left (m := k)
      have hsub_dvd := hcop.dvd_of_dvd_mul_left hdvd
      rcases eq_or_ne a 0 with rfl | ha0
      · exact Or.inl (by simp)
      obtain ⟨q, hq⟩ : p ^ k ∣ a - 1 := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Nat.cast_sub (Nat.pos_of_ne_zero ha0)]
        simpa using hsub_dvd
      exact Or.inr (by rw [show a = p ^ k * q + 1 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hM1])
  · rintro (h0 | h1)
    · exact dvd_mul_of_dvd_left (by exact_mod_cast Nat.dvd_of_mod_eq_zero h0) _
    · have ha_eq : a = p ^ k * (a / p ^ k) + 1 := by have := Nat.div_add_mod a (p ^ k); omega
      exact dvd_mul_of_dvd_right ⟨((a / p ^ k : ℕ) : ℤ), by
        have : (a : ℤ) = (p : ℤ) ^ k * ((a / p ^ k : ℕ) : ℤ) + 1 := by exact_mod_cast ha_eq
        linarith⟩ _

private lemma prime_pow_dvd_mul_iff {M a b : ℕ} (hM : 2 ≤ M)
    (ha : a % M = 0 ∨ a % M = 1) (hb : b % M = 0 ∨ b % M = 1) :
    M ∣ a * b ↔ a % M = 0 ∨ b % M = 0 := by
  constructor
  · intro hdvd; rcases ha with ha0 | ha1; · exact Or.inl ha0
    rcases hb with hb0 | hb1; · exact Or.inr hb0
    exfalso; have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
    rw [Nat.mul_mod, ha1, hb1, one_mul, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rintro (ha0 | hb0); · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero ha0) b
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hb0) a

private lemma pow_dvd_of_prime_pow_dvd_mul_sub_pow {p k t u a : ℕ} (hp : p.Prime) (hu : u ≤ t)
    (hk : ∀ v : ℕ, v < u → 2 * v < k) (hdvd : (p : ℤ) ^ k ∣ (a : ℤ) * ((a : ℤ) - (p : ℤ) ^ t)) :
    p ^ u ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha0; · exact dvd_zero _
  obtain ⟨v, b, hpb, rfl⟩ := exists_pow_mul_not_dvd hp a ha0
  by_cases hvu : u ≤ v; · exact dvd_mul_of_dvd_left (pow_dvd_pow p hvu) b
  exfalso; have h2vk : 2 * v < k := hk v (lt_of_not_ge hvu)
  have hfac : ((p ^ v * b : ℕ) : ℤ) * (((p ^ v * b : ℕ) : ℤ) - (p : ℤ) ^ t) =
      (p : ℤ) ^ (2 * v) * ((b : ℤ) * ((b : ℤ) - (p : ℤ) ^ (t - v))) := by
    conv_lhs => rhs; rw [show t = v + (t - v) by omega, pow_add]
    push_cast; ring
  rw [hfac, show k = 2 * v + (k - 2 * v) by omega, pow_add] at hdvd
  have hdvd' : (p : ℤ) ^ (k - 2 * v) ∣ (b : ℤ) * ((b : ℤ) - (p : ℤ) ^ (t - v)) :=
    (mul_dvd_mul_iff_left (pow_ne_zero (2 * v) (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hdvd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
      (dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hdvd') with h1 | h2
  · exact hpb (Int.natCast_dvd_natCast.mp h1)
  · exact hpb (Int.natCast_dvd_natCast.mp (by
      simpa using dvd_add h2 (dvd_pow_self (p : ℤ) (by omega : t - v ≠ 0))))

private lemma prime_pow_dvd_mul_sub_pow_iff {p k t : ℕ} (hp : p.Prime)
    (_hk : 1 ≤ k) (hkt : k ≤ 2 * t) (a : ℕ) :
    (p : ℤ) ^ k ∣ (a : ℤ) * ((a : ℤ) - (p : ℤ) ^ t) ↔ p ^ ((k + 1) / 2) ∣ a := by
  have hut : (k + 1) / 2 ≤ t := by omega
  have hku : k ≤ 2 * ((k + 1) / 2) := by omega
  refine ⟨pow_dvd_of_prime_pow_dvd_mul_sub_pow hp hut (fun v hv ↦ by omega), fun hdvd ↦ ?_⟩
  have hdvd1 : (p : ℤ) ^ ((k + 1) / 2) ∣ (a : ℤ) := by exact_mod_cast hdvd
  have hdvd2 : (p : ℤ) ^ ((k + 1) / 2) ∣ ((a : ℤ) - (p : ℤ) ^ t) :=
    dvd_sub hdvd1 (pow_dvd_pow (p : ℤ) hut)
  exact dvd_trans (pow_dvd_pow (p : ℤ) hku) (by
    rw [two_mul, pow_add]; exact mul_dvd_mul hdvd1 hdvd2)

/-- Cardinality of `Option α` for a finite type `α`. -/
lemma natCard_option (α : Type*) [Finite α] : Nat.card (Option α) = Nat.card α + 1 := by
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

/-- Equivalence between `r`-tuples below `M * p` with residues in `{0, 1}` modulo `M` that are
pairwise orthogonal modulo `M` and `Option (Fin r) × (Fin r → Fin p)`. -/
noncomputable def equivModZeroOrOneTuples {p r M : ℕ} (_hp : 0 < p) (hM : 2 ≤ M) :
    {v : Fin r → ℕ // (∀ i, v i < M * p) ∧ (∀ i, v i % M = 0 ∨ v i % M = 1) ∧
        (∀ i j : Fin r, i < j → M ∣ v i * v j)} ≃ Option (Fin r) × (Fin r → Fin p) where
  toFun v := (if h : ∃ i : Fin r, v.1 i % M = 1 then some h.choose else none,
    fun i ↦ ⟨v.1 i / M, (Nat.div_lt_iff_lt_mul (by omega)).mpr (mul_comm M p ▸ v.2.1 i)⟩)
  invFun := fun ⟨c, q⟩ ↦ ⟨fun i ↦ match c with
      | none => (q i).val * M | some i₀ => if i = i₀ then (q i).val * M + 1 else (q i).val * M,
    fun i ↦ by cases c with
      | none => dsimp only; simpa [mul_comm M] using
          Nat.mul_lt_mul_of_pos_right (q i).isLt (by omega : 0 < M)
      | some i₀ => dsimp only; split_ifs
                   · have := (q i).isLt; nlinarith
                   · simpa [mul_comm M] using
                       Nat.mul_lt_mul_of_pos_right (q i).isLt (by omega : 0 < M),
    fun i ↦ by cases c with
      | none => exact Or.inl (Nat.mul_mod_left _ M)
      | some i₀ => dsimp only; split_ifs
                   · exact Or.inr (by
                       rw [mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
                   · exact Or.inl (Nat.mul_mod_left _ M),
    fun i j hij ↦ by cases c with
      | none => exact dvd_mul_of_dvd_left (dvd_mul_left M _) _
      | some i₀ => dsimp only; by_cases hi : i = i₀
                   · have hj : j ≠ i₀ := hi ▸ hij.ne'; simp only [hi, ↓reduceIte, hj]
                     exact dvd_mul_of_dvd_right (dvd_mul_left M _) _
                   · simp only [hi, ↓reduceIte]; exact dvd_mul_of_dvd_left (dvd_mul_left M _) _⟩
  left_inv v := Subtype.ext (funext fun i ↦ by
    dsimp only
    have huniq : ∀ j₁ j₂ : Fin r, v.1 j₁ % M = 1 → v.1 j₂ % M = 1 → j₁ = j₂ :=
      fun j₁ j₂ hj₁ hj₂ ↦ by
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exfalso; rcases (prime_pow_dvd_mul_iff hM (v.2.2.1 j₁) (v.2.2.1 j₂)).mp
            (v.2.2.2 j₁ j₂ hlt) with h0 | h0 <;> omega
        · rfl
        · exfalso; rcases (prime_pow_dvd_mul_iff hM (v.2.2.1 j₂) (v.2.2.1 j₁)).mp
            (v.2.2.2 j₂ j₁ hgt) with h0 | h0 <;> omega
    have hdiv := Nat.div_add_mod (v.1 i) M; rw [mul_comm M] at hdiv; split_ifs with h
    · dsimp only; by_cases hi : i = h.choose
      · subst hi; simp only [↓reduceIte]; have h1 := h.choose_spec; omega
      · simp only [hi, ↓reduceIte]
        have hi0 := (v.2.2.1 i).resolve_right fun h1 ↦ hi (huniq i h.choose h1 h.choose_spec)
        omega
    · dsimp only; have hi0 := (v.2.2.1 i).resolve_right fun h1 ↦ h ⟨i, h1⟩; omega)
  right_inv := fun ⟨c, q⟩ ↦ by
    dsimp only; cases c with
    | none =>
      have hne : ¬ ∃ i : Fin r, ((q i).val * M) % M = 1 := by
        rintro ⟨i, hi⟩; rw [Nat.mul_mod_left] at hi; omega
      ext; · simp
      · simp [Nat.mul_div_cancel _ (by omega : 0 < M)]
    | some i₀ =>
      have hex : ∃ i : Fin r, (if i = i₀ then (q i).val * M + 1 else (q i).val * M) % M = 1 :=
        ⟨i₀, by simp [Nat.mod_eq_of_lt (by omega : 1 < M)]⟩
      have hch : hex.choose = i₀ := by
        by_contra hne; have hs := hex.choose_spec
        rw [ite_eq_right (fun h ↦ hne h), Nat.mul_mod_left] at hs; omega
      ext; · simp [hex, hch]
      · simp only [Fin.ext_iff]; split_ifs
        · rw [mul_comm _ M, Nat.mul_add_div (by omega : 0 < M),
            Nat.div_eq_of_lt (by omega : 1 < M), add_zero]
        · exact Nat.mul_div_cancel _ (by omega : 0 < M)

/-- Cardinality of valid `r`-tuples of top-row entries for a hook tail of head exponent `β ≥ 2`. -/
lemma card_irredTailCore {p r β : ℕ} (hp : p.Prime) (hβ : 2 ≤ β) :
    Nat.card {u : Fin r → ℕ // (∀ t, u t < p ^ (β - 1)) ∧
        (∀ t : Fin r, (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (u t : ℤ) * ((u t : ℤ) - 1)) ∧
        (∀ t₁ t₂ : Fin r, t₁ < t₂ → (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (u t₁ : ℤ) * (u t₂ : ℤ))} =
      if β = 2 then p ^ r else (r + 1) * p ^ r := by
  have hpZ2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)
  split_ifs with hβ2
  · subst hβ2
    let e : {u : Fin r → ℕ // (∀ t, u t < p ^ (2 - 1)) ∧
        (∀ t : Fin r, (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * (u t : ℤ) * ((u t : ℤ) - 1)) ∧
        (∀ t₁ t₂ : Fin r, t₁ < t₂ → (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * (u t₁ : ℤ) * (u t₂ : ℤ))} ≃
        (Fin r → Fin p) :=
      { toFun := fun u t ↦ ⟨u.1 t, by simpa using u.2.1 t⟩
        invFun := fun q ↦ ⟨fun t ↦ (q t).val, fun t ↦ by simp [(q t).isLt],
          fun _ ↦ by rw [mul_assoc]; exact dvd_mul_right _ _,
          fun _ _ _ ↦ by rw [mul_assoc]; exact dvd_mul_right _ _⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  · let d := β - 2; have hd1 : 1 ≤ d := by omega
    let M := p ^ d; have hM2 : 2 ≤ M := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hβ_eq : β = 2 + d := by omega
    have hpow_eq : p ^ (β - 1) = M * p := by rw [show β - 1 = d + 1 by omega, pow_succ]
    let e : {u : Fin r → ℕ // (∀ t, u t < p ^ (β - 1)) ∧
        (∀ t : Fin r, (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (u t : ℤ) * ((u t : ℤ) - 1)) ∧
        (∀ t₁ t₂ : Fin r, t₁ < t₂ → (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (u t₁ : ℤ) * (u t₂ : ℤ))} ≃
        {v : Fin r → ℕ // (∀ i, v i < M * p) ∧
          (∀ i, v i % M = 0 ∨ v i % M = 1) ∧ (∀ i j : Fin r, i < j → M ∣ v i * v j)} :=
      Equiv.subtypeEquivRight fun v ↦ by
        refine and_congr (by simp_rw [hpow_eq]) (and_congr ?_ ?_)
        · refine forall_congr' fun t ↦ ?_
          rw [hβ_eq, pow_add, mul_assoc, mul_dvd_mul_iff_left hpZ2]
          exact prime_pow_dvd_mul_sub_one_iff hp hd1 (v t)
        · refine forall₂_congr fun t₁ t₂ ↦ forall_congr' fun _ ↦ ?_
          rw [hβ_eq, pow_add, mul_assoc, mul_dvd_mul_iff_left hpZ2]; exact_mod_cast Iff.rfl
    rw [Nat.card_congr (e.trans (equivModZeroOrOneTuples hp.pos hM2)),
      Nat.card_prod, natCard_option, Nat.card_fun, Nat.card_fin, Nat.card_fin]

private lemma getElem_head_replicate_one {β m i : ℕ} (hi0 : 0 < i)
    (hi : i < (β :: List.replicate m 1).length) : (β :: List.replicate m 1)[i] = 1 := by
  cases i with | zero => omega | succ _ => simp

private lemma hook_col_mul_mem_iff {p m β : ℕ} (hp : p.Prime)
    (a : ∀ i j : Fin (β :: List.replicate m 1).length, i < j → ℕ)
    (ha : ∀ (i j : Fin (β :: List.replicate m 1).length) (hij : i < j),
      a i j hij < p ^ ((β :: List.replicate m 1)[i.val] - 1)) :
    let α := β :: List.replicate m 1
    let u : Fin m → ℕ := fun t ↦ a ⟨0, by simp⟩ ⟨t.val + 1, by simp⟩ (Fin.lt_def.mpr (by simp))
    (∀ i j : Fin α.length, 0 < i.val → i ≤ j →
      (ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc ∈
        intLatticeSubgroup (ofIrredOffDiag p α a)) ↔
      (∀ t : Fin m, (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (u t : ℤ) * ((u t : ℤ) - 1)) ∧
        (∀ t₁ t₂ : Fin m, t₁ < t₂ → (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (u t₁ : ℤ) * (u t₂ : ℤ)) := by
  intro α u; have hlen : α.length = m + 1 := by simp [α]
  have ha1 : ∀ {i j : Fin α.length} (hij : i < j), 0 < i.val → a i j hij = 0 := fun hij hi ↦ by
    have hlt := ha _ _ hij; rw [getElem_head_replicate_one hi _] at hlt; simpa using hlt
  have hdiag1 : ∀ {i : Fin α.length}, 0 < i.val →
      ofIrredOffDiag p α a i.castSucc i.castSucc = p := fun hi ↦ by
    rw [ofIrredOffDiag_diag, Fin.getElem_fin, getElem_head_replicate_one hi]; simp
  have hpair_iff : ∀ {i j : Fin α.length} (hi : 0 < i.val) (hij : i ≤ j),
      (ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc ∈
        intLatticeSubgroup (ofIrredOffDiag p α a) ↔
      (p : ℤ) ^ β ∣ ((p : ℤ) ^ 2 * (a ⟨0, by rw [hlen]; omega⟩ i (Fin.lt_def.mpr hi) : ℤ) *
        ((a ⟨0, by rw [hlen]; omega⟩ j (Fin.lt_def.mpr (lt_of_lt_of_le hi hij)) : ℤ) -
          if i = j then 1 else 0)) := by
    intro i j hi hij
    have hw : ∀ r : Fin (α.length + 1), 0 < r →
        ((ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc -
          (if i = j then ofIrredOffDiag p α a i.castSucc i.castSucc else 0) •
            (ofIrredOffDiag p α a).col i.castSucc) r = 0 := fun r hr ↦
      ofIrredOffDiag_col_mul_sub_eq_zero a hij ⟨0, by rw [hlen]; omega⟩ (fun h h0 _ ↦ ha1 h h0) _
        (by
          by_cases heq : i = j
          · subst heq; simp only [↓reduceIte]; rfl
          · simp [heq, Fin.ne_of_gt (show (0 : Fin α.length) < i from Fin.lt_def.mpr hi)])
        hr (Or.inl (Fin.ne_of_gt hr))
    rw [ofIrredOffDiag_col_mul_mem_pos_zero_iff hp.pos (by rw [hlen]; omega) a i j hw]
    have h0i : (⟨0, by rw [hlen]; omega⟩ : Fin α.length) < i := Fin.lt_def.mpr hi
    have h0j : (⟨0, by rw [hlen]; omega⟩ : Fin α.length) < j :=
      Fin.lt_def.mpr (lt_of_lt_of_le hi hij)
    rw [show (0 : Fin (α.length + 1)) = (⟨0, by rw [hlen]; omega⟩ : Fin α.length).castSucc from rfl,
      ofIrredOffDiag_of_lt p α a h0i, ofIrredOffDiag_of_lt p α a h0j]
    split_ifs with heq
    · subst heq; rw [hdiag1 hi]; exact dvd_congr_eq (by ring)
    · exact dvd_congr_eq (by ring)
  constructor
  · intro hcol; refine ⟨fun t ↦ ?_, fun t₁ t₂ ht ↦ ?_⟩
    · simpa [u] using (hpair_iff (i := ⟨t.val + 1, by rw [hlen]; omega⟩)
        (j := ⟨t.val + 1, by rw [hlen]; omega⟩) (by simp) le_rfl).mp
        (hcol ⟨t.val + 1, by rw [hlen]; omega⟩ _ (by simp) le_rfl)
    · have hij : (⟨t₁.val + 1, by rw [hlen]; omega⟩ : Fin α.length) ≤
          ⟨t₂.val + 1, by rw [hlen]; omega⟩ := Fin.le_def.mpr (by simp; omega)
      have hne : (⟨t₁.val + 1, by rw [hlen]; omega⟩ : Fin α.length) ≠
          ⟨t₂.val + 1, by rw [hlen]; omega⟩ := Fin.ne_of_lt (Fin.lt_def.mpr (by simp; omega))
      simpa [u, hne] using (hpair_iff (by simp) hij).mp (hcol _ _ (by simp) hij)
  · rintro ⟨h1, h2⟩ i j hi_pos hij; rcases Nat.exists_eq_add_of_le' hi_pos with ⟨t₁, ht₁⟩
    have ht₁_lt : t₁ < m := by have : i.val < m + 1 := hlen ▸ i.isLt; omega
    have h0_eq : (⟨0, by simp [α]⟩ : Fin α.length) = ⟨0, by rw [hlen]; omega⟩ := rfl
    by_cases heq : i = j
    · subst heq; rw [hpair_iff hi_pos le_rfl]
      rw [← congr_irredOffDiag a h0_eq (Fin.ext (by dsimp; omega) :
          (⟨t₁ + 1, by rw [hlen]; omega⟩ : Fin α.length) = i)
        (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr hi_pos)]
      simpa [u, ite_eq_left] using h1 ⟨t₁, ht₁_lt⟩
    · have hij' : i < j := lt_of_le_of_ne hij heq
      rcases Nat.exists_eq_add_of_le' (lt_trans hi_pos hij') with ⟨t₂, ht₂⟩
      have ht₂_lt : t₂ < m := by have : j.val < m + 1 := hlen ▸ j.isLt; omega
      rw [hpair_iff hi_pos hij,
        ← congr_irredOffDiag a h0_eq (Fin.ext (by dsimp; omega) :
            (⟨t₁ + 1, by rw [hlen]; omega⟩ : Fin α.length) = i)
          (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr hi_pos),
        ← congr_irredOffDiag a h0_eq (Fin.ext (by dsimp; omega) :
            (⟨t₂ + 1, by rw [hlen]; omega⟩ : Fin α.length) = j)
          (Fin.lt_def.mpr (by simp)) (lt_of_lt_of_le (Fin.lt_def.mpr hi_pos) hij)]
      simpa [u, ite_eq_right, heq] using h2 ⟨t₁, ht₁_lt⟩ ⟨t₂, ht₂_lt⟩
        (Fin.lt_def.mpr (by have : i.val < j.val := Fin.lt_def.mp hij'; dsimp; omega))

/-- Hook composition formula with first part `β ≥ 2` and remaining `n - 2` parts equal to `1`. -/
theorem irredCompCount_head_replicate_one {p : ℕ} (hp : p.Prime) {n β : ℕ} (hn : 2 ≤ n)
    (hβ : 2 ≤ β) :
    irredCompCount p (β :: List.replicate (n - 2) 1) =
      if β = 2 then p ^ (n - 2) else (n - 1) * p ^ (n - 2) := by
  let m := n - 2; let α := β :: List.replicate m 1
  have hα_pos : ∀ k ∈ α, 1 ≤ k := fun k hk ↦ by
    rcases List.mem_cons.mp hk with rfl | hk; · omega
    simp only [List.mem_replicate] at hk; omega
  have hlen : α.length = m + 1 := by simp [α]
  rw [irredCompCount_def, Nat.card_congr (irredCompEquivOffDiag hp hα_pos)]
  let idx0 : Fin α.length := ⟨0, by rw [hlen]; omega⟩
  let idxT (t : Fin m) : Fin α.length := ⟨t.val + 1, by rw [hlen]; omega⟩
  let equivVec : IrredOffDiag p α ≃
      {u : Fin m → ℕ // (∀ t, u t < p ^ (β - 1)) ∧
        (∀ t : Fin m, (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (u t : ℤ) * ((u t : ℤ) - 1)) ∧
        (∀ t₁ t₂ : Fin m, t₁ < t₂ → (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (u t₁ : ℤ) * (u t₂ : ℤ))} :=
    { toFun := fun a ↦
        let hiff := (hook_col_mul_mem_iff hp a.1 a.2.1).mp a.2.2
        ⟨fun t ↦ a.1 idx0 (idxT t) (Fin.lt_def.mpr (by simp [idx0, idxT])),
          fun t ↦ a.2.1 idx0 (idxT t) _, hiff.1, hiff.2⟩
      invFun := fun u ↦
        let a : ∀ i j : Fin α.length, i < j → ℕ := fun i j hij ↦
          if hi : i.val = 0 then u.1 ⟨j.val - 1, by
            have : j.val < m + 1 := hlen ▸ j.isLt; have := Fin.lt_def.mp hij; omega⟩ else 0
        have ha_bound : ∀ (i j : Fin α.length) (hij : i < j),
            a i j hij < p ^ (α[i.val] - 1) := fun i j hij ↦ by
          dsimp only [a]; split_ifs with hi
          · simpa [α, hi] using u.2.1 ⟨j.val - 1, by
              have : j.val < m + 1 := hlen ▸ j.isLt; have := Fin.lt_def.mp hij; omega⟩
          · rw [getElem_head_replicate_one (Nat.pos_of_ne_zero hi) i.isLt]; simp
        ⟨a, ha_bound, (hook_col_mul_mem_iff hp a ha_bound).mpr
          ⟨fun t ↦ by simpa [a] using u.2.2.1 t,
            fun t₁ t₂ ht ↦ by simpa [a] using u.2.2.2 t₁ t₂ ht⟩⟩
      left_inv := fun ⟨a, ha, _⟩ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦ by
        dsimp only; split_ifs with hi
        · have hj_len : j.val < m + 1 := hlen ▸ j.isLt
          have hij_v : i.val < j.val := Fin.lt_def.mp hij
          exact congr_irredOffDiag a (Fin.ext hi.symm) (Fin.ext (by dsimp; omega) :
            (⟨j.val - 1 + 1, Nat.lt_of_lt_of_eq (by omega) hlen.symm⟩ : Fin α.length) = j)
            (Fin.lt_def.mpr (by simp [idx0])) hij
        · have hlt := ha i j hij
          rw [getElem_head_replicate_one (Nat.pos_of_ne_zero hi) i.isLt] at hlt
          exact (by simpa using hlt : a i j hij = 0).symm)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (funext fun t ↦ by simp [idx0, idxT]) }
  rw [Nat.card_congr equivVec, card_irredTailCore hp hβ, show m + 1 = n - 1 by omega]

/-- General two-part composition formula `g_{[α₀, α₁]}(p)` for `1 ≤ α₀, α₁`. -/
theorem irredCompCount_pair {p : ℕ} (hp : p.Prime) {α₀ α₁ : ℕ} (h₀ : 1 ≤ α₀) (h₁ : 1 ≤ α₁) :
    irredCompCount p [α₀, α₁] =
      if α₀ ≤ 2 then p ^ (α₀ - 1) else if α₀ ≤ 2 * α₁ then p ^ (α₀ / 2) else 2 * p ^ α₁ := by
  have hα : ∀ k ∈ [α₀, α₁], 1 ≤ k := fun k hk ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption
  rw [irredCompCount_def, Nat.card_congr (irredCompEquivOffDiag hp hα)]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' h₁; have h01 : (0 : Fin [α₀, α₁].length) < 1 := by simp
  have hcol_iff : ∀ a : ∀ i j : Fin [α₀, α₁].length, i < j → ℕ,
      (∀ i j : Fin [α₀, α₁].length, 0 < i.val → i ≤ j →
        (ofIrredOffDiag p [α₀, α₁] a).col i.castSucc *
            (ofIrredOffDiag p [α₀, α₁] a).col j.castSucc ∈
          intLatticeSubgroup (ofIrredOffDiag p [α₀, α₁] a)) ↔
        (p : ℤ) ^ α₀ ∣ (p : ℤ) ^ 2 * (a 0 1 h01 : ℤ) * ((a 0 1 h01 : ℤ) - (p : ℤ) ^ t) := fun a ↦ by
    have h11 : (ofIrredOffDiag p [α₀, α₁] a).col (1 : Fin 2).castSucc *
          (ofIrredOffDiag p [α₀, α₁] a).col (1 : Fin 2).castSucc ∈
          intLatticeSubgroup (ofIrredOffDiag p [α₀, α₁] a) ↔
        (p : ℤ) ^ α₀ ∣ (p : ℤ) ^ 2 * (a 0 1 h01 : ℤ) * ((a 0 1 h01 : ℤ) - (p : ℤ) ^ t) := by
      have hw : ∀ r : Fin ([α₀, α₁].length + 1), 0 < r →
          ((ofIrredOffDiag p [α₀, α₁] a).col (1 : Fin 2).castSucc *
              (ofIrredOffDiag p [α₀, α₁] a).col (1 : Fin 2).castSucc -
            (if (1 : Fin 2) = 1 then
              ofIrredOffDiag p [α₀, α₁] a (1 : Fin 2).castSucc (1 : Fin 2).castSucc else 0) •
              (ofIrredOffDiag p [α₀, α₁] a).col (1 : Fin 2).castSucc) r = 0 := fun r hr ↦ by
        induction r using Fin.lastCases with
        | last =>
          simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
            ite_true, show (1 : Fin 2).castSucc = 1 from rfl]
          rw [show (1 : Fin ([α₀, α₁].length + 1)) = (1 : Fin [α₀, α₁].length).castSucc from rfl,
            Matrix.ofIrredOffDiag_last_row]; ring
        | cast j => fin_cases j <;> simp at hr ⊢
      rw [ofIrredOffDiag_col_mul_mem_pos_zero_iff hp.pos (by simp) a 1 1 hw]
      simp only [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        ofIrredOffDiag_of_lt p [α₀, α₁] a h01, ofIrredOffDiag_diag, List.getElem_cons_zero,
        ite_true]
      have hα1 : [α₀, α₁][(1 : Fin 2)] = t + 1 := by simp [ht]
      rw [hα1, pow_succ]; exact dvd_congr_eq (by ring)
    refine ⟨fun hcol ↦ h11.mp (hcol 1 1 (by simp) le_rfl), fun hdvd i j hi hij ↦ ?_⟩
    have hi2 : i.val < 2 := by simpa using i.isLt
    have hj2 : j.val < 2 := by simpa using j.isLt
    have hij_v : i.val ≤ j.val := hij
    have hi1 : i = 1 := Fin.ext (by dsimp; omega); have hj1 : j = 1 := Fin.ext (by dsimp; omega)
    subst hi1 hj1; exact h11.mpr hdvd
  let equivX : IrredOffDiag p [α₀, α₁] ≃
      {x : ℕ // x < p ^ (α₀ - 1) ∧
        (p : ℤ) ^ α₀ ∣ (p : ℤ) ^ 2 * (x : ℤ) * ((x : ℤ) - (p : ℤ) ^ t)} :=
    { toFun := fun a ↦ ⟨a.1 0 1 h01, by simpa using a.2.1 0 1 h01, (hcol_iff a.1).mp a.2.2⟩
      invFun := fun x ↦ let a : ∀ i j : Fin [α₀, α₁].length, i < j → ℕ := fun _ _ _ ↦ x.1
        ⟨a, fun i j hij ↦ by
          have hj : j.val < 2 := by simpa using j.isLt
          have hij_v : i.val < j.val := Fin.lt_def.mp hij
          have hi0 : i = 0 := Fin.ext (by dsimp; omega)
          subst hi0; simpa [a] using x.2.1, (hcol_iff a).mpr x.2.2⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦ by
        have hj : j.val < 2 := by simpa using j.isLt
        have hij_v : i.val < j.val := Fin.lt_def.mp hij
        have hi0 : i = 0 := Fin.ext (by dsimp; omega)
        have hj1 : j = 1 := Fin.ext (by dsimp; omega); subst hi0 hj1; rfl)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hpZ2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)
  rw [Nat.card_congr equivX]; split_ifs with hle2 hle2a
  · let equivFin : {x : ℕ // x < p ^ (α₀ - 1) ∧
        (p : ℤ) ^ α₀ ∣ (p : ℤ) ^ 2 * (x : ℤ) * ((x : ℤ) - (p : ℤ) ^ t)} ≃ Fin (p ^ (α₀ - 1)) :=
      { toFun := fun x ↦ ⟨x.1, x.2.1⟩
        invFun := fun y ↦ ⟨y.val, y.isLt,
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hle2) _) _⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr equivFin, Nat.card_fin]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ α₀ by omega)
    have hkt : k + 1 ≤ 2 * t := by omega
    let u := (k + 2) / 2
    have hpow_split : p ^ (k + 3 - 1) = p ^ u * p ^ ((k + 3) / 2) := by
      rw [← pow_add]; congr 1; omega
    let equivFin : {x : ℕ // x < p ^ (k + 3 - 1) ∧
        (p : ℤ) ^ (k + 3) ∣ (p : ℤ) ^ 2 * (x : ℤ) * ((x : ℤ) - (p : ℤ) ^ t)} ≃
        Fin (p ^ ((k + 3) / 2)) :=
      { toFun := fun x ↦ ⟨x.1 / p ^ u, Nat.div_lt_of_lt_mul (hpow_split ▸ x.2.1)⟩
        invFun := fun q ↦
          ⟨p ^ u * q.val, hpow_split ▸ Nat.mul_lt_mul_of_pos_left q.isLt (pow_pos hp.pos u), by
            conv_lhs => rw [show k + 3 = 2 + (k + 1) by omega, pow_add]
            rw [mul_assoc, mul_dvd_mul_iff_left hpZ2]
            exact (prime_pow_dvd_mul_sub_pow_iff hp (by omega) hkt _).mpr (dvd_mul_right _ _)⟩
        left_inv := fun ⟨x, hx1, hx2⟩ ↦ Subtype.ext <| by
          conv at hx2 => lhs; rw [show k + 3 = 2 + (k + 1) by omega, pow_add]
          rw [mul_assoc, mul_dvd_mul_iff_left hpZ2] at hx2
          exact Nat.mul_div_cancel' ((prime_pow_dvd_mul_sub_pow_iff hp (by omega) hkt x).mp hx2)
        right_inv := fun ⟨q, _⟩ ↦ Fin.ext (Nat.mul_div_cancel_left _ (pow_pos hp.pos u)) }
    rw [Nat.card_congr equivFin, Nat.card_fin]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ α₀ by omega)
    have htk : 2 * t < k + 1 := by omega
    let m := k + 1 - 2 * t
    have hm1 : 1 ≤ m := by omega
    have hM1 : 1 < p ^ m := one_lt_pow₀ hp.one_lt (by omega)
    have hpZ2t : (p : ℤ) ^ (2 * t) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hpow_split : p ^ (k + 3 - 1) = p ^ t * (p ^ α₁ * p ^ m) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hfac_fn : ∀ b : ℕ, ((p ^ t * b : ℕ) : ℤ) * (((p ^ t * b : ℕ) : ℤ) - (p : ℤ) ^ t) =
        (p : ℤ) ^ (2 * t) * ((b : ℤ) * ((b : ℤ) - 1)) := fun b ↦ by
      push_cast; rw [two_mul, pow_add]; ring
    let equivBool : {x : ℕ // x < p ^ (k + 3 - 1) ∧
        (p : ℤ) ^ (k + 3) ∣ (p : ℤ) ^ 2 * (x : ℤ) * ((x : ℤ) - (p : ℤ) ^ t)} ≃
        Bool × Fin (p ^ α₁) :=
      { toFun := fun x ↦ let b := x.1 / p ^ t
          ⟨decide (b % p ^ m = 1), ⟨b / p ^ m, Nat.div_lt_of_lt_mul
            (by rw [mul_comm]; exact Nat.div_lt_of_lt_mul (hpow_split ▸ x.2.1))⟩⟩
        invFun := fun ⟨isOne, q⟩ ↦
          let b := if isOne then q.val * p ^ m + 1 else q.val * p ^ m
          have hb_lt : b < p ^ α₁ * p ^ m := by
            dsimp only [b]; split_ifs
            · have hq : q.val + 1 ≤ p ^ α₁ := q.isLt; nlinarith
            · exact Nat.mul_lt_mul_of_pos_right q.isLt (pow_pos hp.pos m)
          ⟨p ^ t * b, hpow_split ▸ Nat.mul_lt_mul_of_pos_left hb_lt (pow_pos hp.pos t), by
            conv_lhs => rw [show k + 3 = 2 + (k + 1) by omega, pow_add]
            rw [mul_assoc, mul_dvd_mul_iff_left hpZ2, hfac_fn b,
              show k + 1 = 2 * t + m by omega, pow_add, mul_dvd_mul_iff_left hpZ2t]
            refine (prime_pow_dvd_mul_sub_one_iff hp hm1 b).mpr ?_; dsimp only [b]; split_ifs
            · exact Or.inr (by
                rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hM1])
            · exact Or.inl (Nat.mul_mod_left _ _)⟩
        left_inv := fun ⟨x, hx1, hx2⟩ ↦ Subtype.ext <| by
          dsimp only; conv at hx2 => lhs; rw [show k + 3 = 2 + (k + 1) by omega, pow_add]
          rw [mul_assoc, mul_dvd_mul_iff_left hpZ2] at hx2
          have hpt : p ^ t ∣ x :=
            pow_dvd_of_prime_pow_dvd_mul_sub_pow hp le_rfl (fun _ _ ↦ by omega) hx2
          let b := x / p ^ t; have hxb : x = p ^ t * b := (Nat.mul_div_cancel' hpt).symm
          rw [hxb, hfac_fn b, show k + 1 = 2 * t + m by omega, pow_add,
            mul_dvd_mul_iff_left hpZ2t] at hx2
          have hmod := (prime_pow_dvd_mul_sub_one_iff hp hm1 b).mp hx2
          have hdiv := Nat.div_add_mod b (p ^ m); rw [mul_comm (p ^ m)] at hdiv; split_ifs with h1
          · have h1' : b % p ^ m = 1 := decide_eq_true_iff.mp h1
            rw [show b / p ^ m * p ^ m + 1 = b by omega, ← hxb]
          · have h1' : b % p ^ m ≠ 1 := fun hc ↦ h1 (decide_eq_true hc)
            have h0 : b % p ^ m = 0 := hmod.resolve_right h1'
            rw [show b / p ^ m * p ^ m = b by omega, ← hxb]
        right_inv := fun ⟨isOne, q⟩ ↦ by
          dsimp only; cases isOne
          · simp only [Bool.false_eq_true, ↓reduceIte,
              Nat.mul_div_cancel_left _ (pow_pos hp.pos t)]
            ext; · simp
            · simp [Nat.mul_div_cancel _ (pow_pos hp.pos m)]
          · simp only [↓reduceIte, Nat.mul_div_cancel_left _ (pow_pos hp.pos t)]; ext
            · simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hM1]
            · simp [mul_comm _ (p ^ m), Nat.mul_add_div (pow_pos hp.pos m), Nat.div_eq_of_lt hM1] }
    rw [Nat.card_congr equivBool, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool,
      Nat.card_fin]

/-- For prime `p` and `1 ≤ e`, there is a unique irreducible subring of `ℤ^2` of index `p^e`. -/
theorem irredSubringCount_two_dim {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    irredSubringCount p 2 e = 1 := by
  rw [irredSubringCount_eq_sum_posCompositionsOfLength hp (by omega) e, show 2 - 1 = 1 from rfl,
    Combinatorics.posCompositionsOfLength_one_left, ite_eq_right (by omega), Finset.sum_singleton]
  exact irredCompCount_singleton hp he

/-- For prime `p`, there is a unique irreducible subring of `ℤ^3` of index `p^2`. -/
theorem irredSubringCount_three_two {p : ℕ} (hp : p.Prime) : irredSubringCount p 3 2 = 1 :=
  irredSubringCount_diag_one_eq_one hp 1

/-- For prime `p`, there are exactly `p + 1` irreducible subrings of `ℤ^3` of index `p^3`. -/
theorem irredSubringCount_three_three {p : ℕ} (hp : p.Prime) :
    irredSubringCount p 3 3 = p + 1 := by
  rw [irredSubringCount_first_gt_one_rec hp (by omega : 1 + 1 ≤ 3),
    irredSubringCount_two_dim hp (by omega)]
  have hfilt :
      (Combinatorics.posCompositionsOfLength 2 3).filter (fun α ↦ 1 < α.head!) = {[2, 1]} := by
    ext α
    rw [Finset.mem_filter, Combinatorics.mem_posCompositionsOfLength_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlen, hpos, hsum⟩, hhead⟩; rcases List.length_eq_two.mp hlen with ⟨a, b, rfl⟩
      have ha : 1 ≤ a := hpos a (by simp); have hb : 1 ≤ b := hpos b (by simp)
      simp only [List.head!_cons] at hhead
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      rw [show a = 2 by omega, show b = 1 by omega]
    · rintro rfl; refine ⟨⟨rfl, fun k hk ↦ ?_, by decide⟩, by decide⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> omega
  rw [hfilt, Finset.sum_singleton, irredCompCount_pair hp (by omega) (by omega)]; simp [add_comm]

/-- Concrete `Fin 3` example separating irreducible and reducible index-`4` subrings. -/
theorem irred_vs_reducible_finThree_example :
    let A_irred : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 1
      | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1
    let A_red : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 4 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1
    (A_irred.IsIrreducibleSubringMatrix 2 ∧ A_irred.det = 4) ∧
      (A_red.IsSubringMatrix ∧ A_red.det = 4 ∧ ¬ A_red.IsIrreducibleSubringMatrix 2) ∧
      1 < subringCount 3 4 ∧ irredSubringCount 2 3 2 = 1 := by
  intro A_irred A_red; obtain ⟨hsub_i, hdet_i⟩ := Matrix.isSubringMatrix_finThree_example
  have hIrr_i : A_irred.IsIrreducibleSubringMatrix 2 := ⟨hsub_i,
    fun i hi ↦ by fin_cases i <;> simp at hi ⊢ <;> simp [A_irred],
    fun i j hij hj ↦ by fin_cases i <;> fin_cases j <;> simp at hij hj ⊢; simp [A_irred],
    fun i j hj ↦ by fin_cases i <;> fin_cases j <;> simp at hj ⊢ <;> simp [A_irred]⟩
  have hHNF_r : A_red.IsColHermiteNormalForm :=
    ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      all_goals first | exact absurd (Fin.lt_def.mp hij) (by decide) | simp [A_red],
     fun i ↦ by fin_cases i <;> simp [A_red],
     fun i j hij ↦ by
       fin_cases i <;> fin_cases j
       all_goals first | exact absurd (Fin.lt_def.mp hij) (by decide) | simp [A_red]⟩
  have h1_r : (1 : Fin 3 → ℤ) ∈ intLatticeSubgroup A_red :=
    Matrix.mem_intLatticeSubgroup_iff.mpr ⟨![0, 1, 1], funext fun i ↦ by
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A_red]⟩
  have hcol_r : ∀ i j : Fin 3, A_red.col i * A_red.col j ∈ intLatticeSubgroup A_red := by
    have h11 : A_red.col 1 * A_red.col 1 = A_red.col 1 := by ext r; fin_cases r <;> rfl
    have h12 : A_red.col 1 * A_red.col 2 = 0 := by ext r; fin_cases r <;> rfl
    have h21 : A_red.col 2 * A_red.col 1 = 0 := by ext r; fin_cases r <;> rfl
    have h22 : A_red.col 2 * A_red.col 2 = A_red.col 2 := by ext r; fin_cases r <;> rfl
    intro i j; fin_cases i <;> fin_cases j
    · exact hHNF_r.zero_col_mul_mem 0
    · exact hHNF_r.zero_col_mul_mem 1
    · exact hHNF_r.zero_col_mul_mem 2
    · rw [mul_comm]; exact hHNF_r.zero_col_mul_mem 1
    · change A_red.col 1 * A_red.col 1 ∈ _; rw [h11]; exact col_mem_intLatticeSubgroup A_red 1
    · change A_red.col 1 * A_red.col 2 ∈ _; rw [h12]; exact (intLatticeSubgroup A_red).zero_mem
    · rw [mul_comm]; exact hHNF_r.zero_col_mul_mem 2
    · change A_red.col 2 * A_red.col 1 ∈ _; rw [h21]; exact (intLatticeSubgroup A_red).zero_mem
    · change A_red.col 2 * A_red.col 2 ∈ _; rw [h22]; exact col_mem_intLatticeSubgroup A_red 2
  have hsub_r : A_red.IsSubringMatrix := ⟨hHNF_r, h1_r, hcol_r⟩
  have hdet_r : A_red.det = 4 := by rw [hHNF_r.det_eq_prod, Fin.prod_univ_three]; simp [A_red]
  have hnot_r : ¬ A_red.IsIrreducibleSubringMatrix 2 := fun h ↦ by
    have := h.last_col_eq_one 0 (j := 2) rfl; simp [A_red] at this
  have hne : (⟨A_irred, hsub_i, hdet_i⟩ :
      {A : Matrix (Fin 3) (Fin 3) ℤ // A.IsSubringMatrix ∧ A.det = 4}) ≠
      ⟨A_red, hsub_r, hdet_r⟩ := fun h ↦ by
    have h00 := congrArg (fun M ↦ M.1 0 0) h; simp [A_irred, A_red] at h00
  have hlt_card : 1 < subringCount 3 4 := by
    rw [subringCount_eq_natCard_subringMatrix (by decide : 0 < 4)]
    have : Finite {A : Matrix (Fin 3) (Fin 3) ℤ // A.IsSubringMatrix ∧ A.det = ((4 : ℕ) : ℤ)} :=
      finite_subringMatrix_det_eq 3 (by decide)
    have hfin : Fintype {A : Matrix (Fin 3) (Fin 3) ℤ // A.IsSubringMatrix ∧ A.det = 4} :=
      Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨⟨A_irred, hsub_i, hdet_i⟩, ⟨A_red, hsub_r, hdet_r⟩, hne⟩
  exact ⟨⟨hIrr_i, hdet_i⟩, ⟨hsub_r, hdet_r, hnot_r⟩, hlt_card,
    irredSubringCount_three_two Nat.prime_two⟩

end IrredFamilies

end NumberTheory
