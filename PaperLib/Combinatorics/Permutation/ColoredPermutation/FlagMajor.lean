module

public import PaperLib.Combinatorics.Permutation.ColoredPermutation.Length
public import PaperLib.Combinatorics.SignedPermutation.FlagMajor

/-!
# Flag-Major Index, Adin–Roichman Formula, and Biagioli–Caselli Identities

This module develops the Adin–Roichman flag-major index theory and the Biagioli–Caselli signed
generating-polynomial identities on the group of `c`-colored permutations
`PaperLib.ColoredPerm c n` ($G_{c,n} \cong C_c \wr \mathfrak{S}_n$) under standard Lean axioms:

1. **Adin–Roichman generators and normal form**: defines the generator family
   $\gamma_i \in G_{c,n}$ (`PaperLib.ColoredPerm.gammaGen`), proves the cyclic rank-shift law and
   exact order identity $\gamma_i^{c(i+1)} = 1$ (`PaperLib.ColoredPerm.gammaGen_pow_order`),
   constructs the sub-factorial normal-form product `PaperLib.ColoredPerm.gammaWordProd` and
   bijection `PaperLib.ColoredPerm.gammaFactEquiv`, and defines `PaperLib.ColoredPerm.flagMajor`.
2. **Colored descents, major index, and the Adin–Roichman theorem**: defines the colored descent
   set `PaperLib.ColoredPerm.descentSet` and major index `PaperLib.ColoredPerm.majorIndex` with
   respect to the colored-letter linear order `(Fin c)ᵒᵈ ×ₗ Fin n`, proves the combinatorial
   formula $\mathrm{fmaj}(\pi) = c \cdot \mathrm{maj}(\pi) + \mathrm{col}(\pi)$
   (`PaperLib.ColoredPerm.flagMajor_eq_mul_majorIndex_add_colorSum`), and establishes compatibility
   with `Equiv.Perm.majorIndex` at $c = 1$ and `SignedPerm.flagMajor` at $c = 2$.
3. **Mahonian and Biagioli–Caselli enumeration identities**: proves the Mahonian product identity
   $\sum_{\pi \in G_{c,n}} q^{\mathrm{fmaj}(\pi)} = \prod_{i=1}^n [ci]_q$ and equidistribution with
   `PaperLib.ColoredPerm.length` and `PaperLib.ColoredPerm.tildeInv`, together with the
   Biagioli–Caselli underlying-sign formula
   $$\sum_{\pi \in G_{c,n}} (-1)^{\mathrm{inv}(\lvert\pi\rvert)} q^{\mathrm{fmaj}(\pi)}
     = \prod_{i=1}^n [ci]_{(-1)^{i-1} q}$$
   and bivariate signed formula for $(\mathrm{maj}, \mathrm{col})$.
4. **Joint symmetry conjecture and witnesses**: formulates the open joint-symmetry statement
   `PaperLib.ColoredPerm.TildeInvFlagMajorSymmetryConjecture` for
   $(\widetilde{\mathrm{inv}}, \mathrm{fmaj})$, proves its equivalence with universal bivariate
   generating-polynomial symmetry and its base cases $n = 0, 1$, and provides concrete evaluation
   witnesses on $G_{4,5}$ and $G_{3,2}$.

## Main definitions

- `PaperLib.ColoredPerm.gammaGen`: Adin–Roichman generator $\gamma_i \in G_{c,n}$.
- `PaperLib.ColoredPerm.gammaWordProd`, `PaperLib.ColoredPerm.gammaFactEquiv`: sub-factorial
  normal-form product and canonical bijection with `PaperLib.ColoredPerm c n`.
- `PaperLib.ColoredPerm.flagMajor`: Adin–Roichman flag-major index on `PaperLib.ColoredPerm c n`.
- `PaperLib.ColoredPerm.descentSet`, `PaperLib.ColoredPerm.majorIndex`: colored descent set and
  colored major index with respect to `(Fin c)ᵒᵈ ×ₗ Fin n`.
- `PaperLib.ColoredPerm.TildeInvFlagMajorSymmetryConjecture`: open joint-symmetry conjecture for
  $(\widetilde{\mathrm{inv}}, \mathrm{fmaj})$ on `PaperLib.ColoredPerm c n`.

## Main results

- `PaperLib.ColoredPerm.embedSucc_gammaGen`, `PaperLib.ColoredPerm.gammaGen_pow_order`,
  `PaperLib.ColoredPerm.gammaWordProd_injective`, `PaperLib.ColoredPerm.flagMajor_zero`,
  `PaperLib.ColoredPerm.flagMajor_one`, `PaperLib.ColoredPerm.flagMajor_gammaWordProd`,
  `PaperLib.ColoredPerm.flagMajor_eq_zero_iff`, `PaperLib.ColoredPerm.flagMajor_embedSucc`:
  generator compatibility, order law, normal-form injectivity, and flag-major properties.
- `PaperLib.ColoredPerm.flagMajor_eq_mul_majorIndex_add_colorSum`,
  `PaperLib.ColoredPerm.majorIndex_le_choose_two`, `PaperLib.ColoredPerm.flagMajor_le`,
  `PaperLib.ColoredPerm.majorIndex_of_c_one`, `PaperLib.ColoredPerm.flagMajor_of_c_one`,
  `PaperLib.ColoredPerm.equivSignedPerm_flagMajor`: Adin–Roichman combinatorial formula, sharp
  upper bounds, and $c = 1, 2$ specializations.
- `PaperLib.ColoredPerm.sum_pow_flagMajor`,
  `PaperLib.ColoredPerm.sum_pow_flagMajor_eq_sum_pow_length`,
  `PaperLib.ColoredPerm.sum_pow_flagMajor_eq_sum_pow_tildeInv`,
  `PaperLib.ColoredPerm.sum_neg_one_pow_perm_invCount_mul_pow_flagMajor`,
  `PaperLib.ColoredPerm.sum_neg_one_pow_perm_invCount_mul_pow_majorIndex_mul_pow_colorSum`:
  Mahonian and Biagioli–Caselli generating-polynomial factorizations.
- `PaperLib.ColoredPerm.TildeInvFlagMajorSymmetryConjecture.sum_eq`,
  `PaperLib.ColoredPerm.tildeInvFlagMajorSymmetryConjecture_of_sum_eq`,
  `PaperLib.ColoredPerm.tildeInvFlagMajorSymmetryConjecture_zero`,
  `PaperLib.ColoredPerm.tildeInvFlagMajorSymmetryConjecture_one`: bivariate generating-polynomial
  equivalence and $n = 0, 1$ base cases for $(\widetilde{\mathrm{inv}}, \mathrm{fmaj})$ symmetry.

## References

- Ron M. Adin and Yuval Roichman, *The Flag Major Index and Group Actions on Polynomial Rings*,
  European Journal of Combinatorics (2001), doi:`10.1006/eujc.2000.0469`.
- Riccardo Biagioli and Fabrizio Caselli, *Invariant algebras and major indices for classical Weyl
  groups*, Proceedings of the London Mathematical Society (2004),
  doi:`10.1112/s0024611503014552`.
- Anders Björner and Francesco Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in
  Mathematics 231, Springer (2005), ISBN `3-540-44238-3`.
- James Haglund, Nicholas Loehr, and Jeffrey B. Remmel, *Statistics on wreath products, perfect
  matchings, and signed words*, European Journal of Combinatorics (2005),
  doi:`10.1016/j.ejc.2004.06.004`.
- Richard P. Stanley, *Enumerative Combinatorics*, Cambridge Studies in Advanced Mathematics 49,
  Cambridge University Press (1997), doi:`10.1017/cbo9780511805967`.
-/

public section

namespace PaperLib.ColoredPerm

section GeneratorsAndNormalForm

/-- The Adin–Roichman generator $\gamma_i \in G_{c,n}$ in 0-based coordinates on `Fin n`: its
underlying permutation is `SignedPerm.gammaGenPerm i` (`0 ↦ i`, `k ↦ k - 1` for `0 < k ≤ i`,
fixing `k > i`) and its color vector assigns `1 % c` to coordinate `0` and `0` elsewhere. -/
def gammaGen (c : ℕ) {n : ℕ} [NeZero c] (i : Fin n) : ColoredPerm c n :=
  ⟨SignedPerm.gammaGenPerm i,
    fun k ↦ if k.val = 0 then ⟨1 % c, Nat.mod_lt 1 (NeZero.pos c)⟩ else 0⟩

lemma gammaGen_def (c : ℕ) {n : ℕ} [NeZero c] (i : Fin n) :
    gammaGen c i =
      ⟨SignedPerm.gammaGenPerm i,
        fun k ↦ if k.val = 0 then ⟨1 % c, Nat.mod_lt 1 (NeZero.pos c)⟩ else 0⟩ := by
  rfl

@[simp, grind =] lemma gammaGen_perm (c : ℕ) {n : ℕ} [NeZero c] (i : Fin n) :
    (gammaGen c i).perm = SignedPerm.gammaGenPerm i := by
  rw [gammaGen_def]

@[simp, grind =] lemma gammaGen_color (c : ℕ) {n : ℕ} [NeZero c] (i k : Fin n) :
    (gammaGen c i).color k =
      if k.val = 0 then ⟨1 % c, Nat.mod_lt 1 (NeZero.pos c)⟩ else 0 := by
  rw [gammaGen_def]

private def letterRank {c n : ℕ} (x : (Fin c)ᵒᵈ ×ₗ Fin n) : ℕ :=
  (c - 1 - (OrderDual.ofDual (ofLex x).1).val) * n + (ofLex x).2.val

private lemma letterRank_letter {c n : ℕ} (π : ColoredPerm c n) (j : Fin n) :
    letterRank (π.letter j) = (c - 1 - (π.color j).val) * n + (π.perm j).val := by
  rw [letter_def]; rfl

private lemma letterRank_lt {c n : ℕ} (x : (Fin c)ᵒᵈ ×ₗ Fin n) :
    letterRank x < c * n := by
  let t : Fin c := OrderDual.ofDual (ofLex x).1
  let p : Fin n := (ofLex x).2
  have ht : t.val < c := t.isLt
  have hp : p.val < n := p.isLt
  have h1 : (c - 1 - t.val) * n ≤ (c - 1) * n := Nat.mul_le_mul_right n (by omega)
  have h2 : (c - 1) * n + n = c * n := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ c)]
  change (c - 1 - t.val) * n + p.val < c * n
  omega

private lemma strictMono_letterRank (c n : ℕ) : StrictMono (@letterRank c n) := by
  intro x y hxy
  let t₁ : Fin c := OrderDual.ofDual (ofLex x).1
  let p₁ : Fin n := (ofLex x).2
  let t₂ : Fin c := OrderDual.ofDual (ofLex y).1
  let p₂ : Fin n := (ofLex y).2
  have hx : x = toLex (OrderDual.toDual t₁, p₁) := rfl
  have hy : y = toLex (OrderDual.toDual t₂, p₂) := rfl
  rw [hx, hy, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj] at hxy
  change (c - 1 - t₁.val) * n + p₁.val < (c - 1 - t₂.val) * n + p₂.val
  have ht₁ := t₁.isLt; have ht₂ := t₂.isLt; have hp₁ := p₁.isLt
  rcases hxy with hlt | ⟨heq, hplt⟩
  · change t₂.val < t₁.val at hlt
    have hmul : (c - 1 - t₁.val + 1) * n ≤ (c - 1 - t₂.val) * n :=
      Nat.mul_le_mul_right n (by omega)
    rw [add_one_mul] at hmul; omega
  · rw [heq]; exact Nat.add_lt_add_left hplt _

private lemma letterRank_eq_zero_iff {c n : ℕ}
    (τ : ColoredPerm c (n + 1)) (j : Fin (n + 1)) :
    letterRank (τ.letter j) = 0 ↔ (τ.color j).val = c - 1 ∧ (τ.perm j).val = 0 := by
  rw [letterRank_letter]
  have hc := (τ.color j).isLt
  constructor
  · intro h
    rw [Nat.add_eq_zero_iff, mul_eq_zero] at h
    rcases h with ⟨hcol | hn, hp⟩ <;> omega
  · rintro ⟨hc_eq, hp_eq⟩; simp [hc_eq, hp_eq]

private lemma letterRank_gammaGen_last_mul {c n : ℕ} [NeZero c]
    (τ : ColoredPerm c (n + 1)) (j : Fin (n + 1)) :
    letterRank ((gammaGen c (Fin.last n) * τ).letter j) =
      if letterRank (τ.letter j) = 0 then c * (n + 1) - 1
      else letterRank (τ.letter j) - 1 := by
  have hc_pos : 0 < c := NeZero.pos c
  have ht_lt := (τ.color j).isLt
  rw [letterRank_letter, mul_perm, Equiv.Perm.mul_apply, gammaGen_perm,
    SignedPerm.val_gammaGenPerm, mul_color, gammaGen_color]
  by_cases hp0 : (τ.perm j).val = 0
  · rw [ite_eq_left hp0, ite_eq_left hp0, Fin.val_last]
    by_cases htc : (τ.color j).val = c - 1
    · have hr0 : letterRank (τ.letter j) = 0 := (letterRank_eq_zero_iff τ j).mpr ⟨htc, hp0⟩
      have hval : ((⟨1 % c, Nat.mod_lt 1 hc_pos⟩ : Fin c) + τ.color j).val = 0 := by
        rw [Fin.val_add]; dsimp; rw [htc]
        rcases (by omega : c = 1 ∨ 2 ≤ c) with rfl | hc2
        · simp
        · rw [Nat.mod_eq_of_lt hc2, show 1 + (c - 1) = c by omega, Nat.mod_self]
      have hmul : (c - 1) * (n + 1) + (n + 1) = c * (n + 1) := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ c)]
      rw [ite_eq_left hr0, hval, Nat.sub_zero]; omega
    · have hr_ne : letterRank (τ.letter j) ≠ 0 := fun h0 ↦
        htc ((letterRank_eq_zero_iff τ j).mp h0).1
      have hc2 : 2 ≤ c := by omega
      have hval :
          ((⟨1 % c, Nat.mod_lt 1 hc_pos⟩ : Fin c) + τ.color j).val = (τ.color j).val + 1 := by
        rw [Fin.val_add]; dsimp
        rw [Nat.mod_eq_of_lt hc2, add_comm, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right hr_ne, hval, letterRank_letter, hp0, add_zero]
      set d := c - 1 - ((τ.color j).val + 1)
      have hd : c - 1 - (τ.color j).val = d + 1 := by omega
      rw [hd, add_one_mul]; omega
  · have hr_ne : letterRank (τ.letter j) ≠ 0 := fun h0 ↦
      hp0 ((letterRank_eq_zero_iff τ j).mp h0).2
    rw [ite_eq_right hp0, ite_eq_right hp0, ite_eq_left (Fin.le_last _), zero_add,
      ite_eq_right hr_ne, letterRank_letter]
    omega

private lemma letterRank_gammaGen_last_mul_mod {c n : ℕ} [NeZero c]
    (τ : ColoredPerm c (n + 1)) (j : Fin (n + 1)) :
    letterRank ((gammaGen c (Fin.last n) * τ).letter j) =
      (letterRank (τ.letter j) + (c * (n + 1) - 1)) % (c * (n + 1)) := by
  rw [letterRank_gammaGen_last_mul]
  have hM : 0 < c * (n + 1) := Nat.mul_pos (NeZero.pos c) (Nat.succ_pos n)
  have hlt := letterRank_lt (τ.letter j)
  split_ifs with h0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show letterRank (τ.letter j) + (c * (n + 1) - 1) =
        (letterRank (τ.letter j) - 1) + c * (n + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma letterRank_gammaGen_last_pow_mul_mod {c n : ℕ} [NeZero c]
    (r : ℕ) (τ : ColoredPerm c (n + 1)) (j : Fin (n + 1)) :
    letterRank (((gammaGen c (Fin.last n)) ^ r * τ).letter j) =
      (letterRank (τ.letter j) + r * (c * (n + 1) - 1)) % (c * (n + 1)) := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul, zero_mul, add_zero]
    exact (Nat.mod_eq_of_lt (letterRank_lt (τ.letter j))).symm
  | succ r ih =>
    rw [pow_succ', mul_assoc, letterRank_gammaGen_last_mul_mod, ih, Nat.mod_add_mod,
      add_assoc, ← add_one_mul]

private lemma letterRank_gammaGen_last_pow_mul_of_max {c n : ℕ} [NeZero c]
    {τ : ColoredPerm c (n + 1)} {j : Fin (n + 1)}
    (hj : letterRank (τ.letter j) = c * (n + 1) - 1) {r : ℕ} (hr : r < c * (n + 1)) :
    letterRank (((gammaGen c (Fin.last n)) ^ r * τ).letter j) = c * (n + 1) - 1 - r := by
  induction r with
  | zero => simp [hj]
  | succ r ih =>
    have hr' : r < c * (n + 1) := Nat.lt_of_succ_lt hr
    rw [pow_succ', mul_assoc, letterRank_gammaGen_last_mul, ih hr',
      ite_eq_right (by omega : c * (n + 1) - 1 - r ≠ 0)]
    omega

/-- Embedding `gammaGen c i` into `ColoredPerm c (n + 1)` yields `gammaGen c i.castSucc`. -/
@[simp, grind =] theorem embedSucc_gammaGen (c : ℕ) {n : ℕ} [NeZero c] (i : Fin n) :
    embedSucc (gammaGen c i) = gammaGen c i.castSucc := by
  refine ColoredPerm.ext (Equiv.Perm.ext (Fin.lastCases ?_ fun k ↦ ?_))
    (funext (Fin.lastCases ?_ fun k ↦ ?_))
  · rw [embedSucc_perm_last, gammaGen_perm,
      SignedPerm.gammaGenPerm_of_gt (Fin.castSucc_lt_last i)]
  · have hsp := congrArg (fun w : SignedPerm (n + 1) ↦ w.perm k.castSucc)
      (SignedPerm.embedSucc_gammaGen i)
    simpa only [embedSucc_perm_castSucc, gammaGen_perm, SignedPerm.embedSucc_perm,
      SignedPerm.gammaGen_def] using hsp
  · rw [embedSucc_color_last, gammaGen_color, Fin.val_last, ite_eq_right (Nat.ne_of_gt i.pos)]
  · rw [embedSucc_color_castSucc, gammaGen_color, gammaGen_color, Fin.val_castSucc]

private lemma gammaGen_last_pow_order (c n : ℕ) [NeZero c] :
    (gammaGen c (Fin.last n)) ^ (c * (n + 1)) = 1 := by
  suffices h : ∀ j : Fin (n + 1),
      ((gammaGen c (Fin.last n)) ^ (c * (n + 1))).letter j =
        (1 : ColoredPerm c (n + 1)).letter j by
    refine ColoredPerm.ext (Equiv.Perm.ext fun j ↦ ((letter_eq_iff _ _ j j).mp (h j)).2)
      (funext fun j ↦ ((letter_eq_iff _ _ j j).mp (h j)).1)
  intro j
  apply (strictMono_letterRank c (n + 1)).injective
  have hm := letterRank_gammaGen_last_pow_mul_mod (c := c) (n := n) (c * (n + 1)) 1 j
  rw [mul_one] at hm
  rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (letterRank_lt _)]

/-- Each Adin–Roichman generator $\gamma_i \in G_{c,n}$ satisfies
`(gammaGen c i) ^ (c * (i.val + 1)) = 1`. -/
@[simp, grind =] theorem gammaGen_pow_order (c : ℕ) {n : ℕ} [NeZero c] (i : Fin n) :
    (gammaGen c i) ^ (c * (i.val + 1)) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.val_last] using gammaGen_last_pow_order c n
    · rw [← embedSucc_gammaGen, Fin.val_castSucc, ← map_pow, ih j, map_one]

/-- Recursive normal-form product $\gamma_{n-1}^{k_{n-1}} \cdots \gamma_0^{k_0} \in G_{c,n}$
associated to a sub-factorial exponent tuple `k : ∀ i : Fin n, Fin (c * (i.val + 1))`. -/
@[expose] def gammaWordProd (c : ℕ) [NeZero c] :
    (n : ℕ) → (∀ i : Fin n, Fin (c * (i.val + 1))) → ColoredPerm c n
  | 0, _ => 1
  | n + 1, k =>
    gammaGen c (Fin.last n) ^ (k (Fin.last n)).val *
      embedSucc (gammaWordProd c n (fun i ↦ k i.castSucc))

@[simp, grind =] lemma gammaWordProd_zero (c : ℕ) [NeZero c]
    (k : ∀ i : Fin 0, Fin (c * (i.val + 1))) :
    gammaWordProd c 0 k = 1 := by rfl

lemma gammaWordProd_succ (c n : ℕ) [NeZero c]
    (k : ∀ i : Fin (n + 1), Fin (c * (i.val + 1))) :
    gammaWordProd c (n + 1) k =
      gammaGen c (Fin.last n) ^ (k (Fin.last n)).val *
        embedSucc (gammaWordProd c n (fun i ↦ k i.castSucc)) := by rfl

/-- Evaluating `gammaWordProd c n` on the all-zero tuple yields the identity `1`. -/
@[simp, grind =] theorem gammaWordProd_zero_tuple (c n : ℕ) [NeZero c] :
    gammaWordProd c n (fun _ ↦ 0) = 1 := by
  induction n with
  | zero => exact gammaWordProd_zero c _
  | succ n ih => rw [gammaWordProd_succ, Fin.val_zero, pow_zero, one_mul, ih, map_one]

private lemma letterRank_embedSucc_last {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    letterRank ((embedSucc π).letter (Fin.last n)) = c * (n + 1) - 1 := by
  rw [letterRank_letter, embedSucc_color_last, embedSucc_perm_last, Fin.val_zero, Nat.sub_zero,
    Fin.val_last]
  have hmul : (c - 1) * (n + 1) + (n + 1) = c * (n + 1) := by
    have := NeZero.pos c
    rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ c)]
  omega

/-- Injectivity of `gammaWordProd c n`: every `c`-colored permutation admits at most one
Adin–Roichman sub-factorial normal form. -/
theorem gammaWordProd_injective (c n : ℕ) [NeZero c] :
    Function.Injective (gammaWordProd c n) := by
  induction n with
  | zero => intro k₁ k₂ _; exact Subsingleton.elim k₁ k₂
  | succ n ih =>
    intro k₁ k₂ h
    have hk₁_lt : (k₁ (Fin.last n)).val < c * (n + 1) := by simp [Fin.val_last]
    have hk₂_lt : (k₂ (Fin.last n)).val < c * (n + 1) := by simp [Fin.val_last]
    have hr := congrArg (fun π : ColoredPerm c (n + 1) ↦ letterRank (π.letter (Fin.last n))) h
    rw [gammaWordProd_succ, gammaWordProd_succ,
      letterRank_gammaGen_last_pow_mul_of_max (letterRank_embedSucc_last _) hk₁_lt,
      letterRank_gammaGen_last_pow_mul_of_max (letterRank_embedSucc_last _) hk₂_lt] at hr
    have hk_last : k₁ (Fin.last n) = k₂ (Fin.last n) := Fin.ext (by omega)
    rw [gammaWordProd_succ, gammaWordProd_succ, hk_last] at h
    have hcast := ih (embedSucc_injective (mul_left_cancel h))
    funext j; exact Fin.lastCases hk_last (fun i ↦ congrFun hcast i) j

private lemma card_gammaDomain_eq (c n : ℕ) :
    Fintype.card (∀ i : Fin n, Fin (c * (i.val + 1))) = c ^ n * n.factorial := by
  rw [Fintype.card_pi]; simp only [Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, pow_succ]; ring

/-- The canonical Adin–Roichman normal-form bijection between sub-factorial exponent tuples
`∀ i : Fin n, Fin (c * (i.val + 1))` and `ColoredPerm c n`. -/
noncomputable def gammaFactEquiv (c n : ℕ) [NeZero c] :
    (∀ i : Fin n, Fin (c * (i.val + 1))) ≃ ColoredPerm c n :=
  Equiv.ofBijective (gammaWordProd c n)
    ((Fintype.bijective_iff_injective_and_card (gammaWordProd c n)).mpr
      ⟨gammaWordProd_injective c n, by rw [card_gammaDomain_eq, ColoredPerm.card_eq]⟩)

@[simp, grind =] lemma gammaFactEquiv_apply (c n : ℕ) [NeZero c]
    (k : ∀ i : Fin n, Fin (c * (i.val + 1))) :
    gammaFactEquiv c n k = gammaWordProd c n k := by rfl

@[simp, grind =] lemma gammaFactEquiv_symm_gammaWordProd (c n : ℕ) [NeZero c]
    (k : ∀ i : Fin n, Fin (c * (i.val + 1))) :
    (gammaFactEquiv c n).symm (gammaWordProd c n k) = k :=
  (gammaFactEquiv c n).symm_apply_apply k

@[simp, grind =] lemma gammaFactEquiv_symm_one (c n : ℕ) [NeZero c] :
    (gammaFactEquiv c n).symm 1 = fun _ ↦ 0 := by
  rw [← gammaWordProd_zero_tuple c n, gammaFactEquiv_symm_gammaWordProd]

/-- The Adin–Roichman flag-major index $\mathrm{fmaj}(\pi) = \sum_{i=0}^{n-1} k_i$ of a colored
permutation $\pi = \gamma_{n-1}^{k_{n-1}} \cdots \gamma_0^{k_0} \in G_{c,n}$. -/
noncomputable def flagMajor {c n : ℕ} [NeZero c] (π : ColoredPerm c n) : ℕ :=
  ∑ i : Fin n, ((gammaFactEquiv c n).symm π i).val

lemma flagMajor_def {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    π.flagMajor = ∑ i : Fin n, ((gammaFactEquiv c n).symm π i).val := by rfl

/-- Every colored permutation on `Fin 0` has flag-major index `0`. -/
@[simp, grind =] theorem flagMajor_zero {c : ℕ} [NeZero c] (π : ColoredPerm c 0) :
    π.flagMajor = 0 := by simp [flagMajor_def]

/-- The identity colored permutation `1` has flag-major index `0`. -/
@[simp, grind =] theorem flagMajor_one (c n : ℕ) [NeZero c] :
    (1 : ColoredPerm c n).flagMajor = 0 := by simp [flagMajor_def]

/-- The flag-major index of `gammaWordProd c n k` equals the sum of its exponents. -/
@[simp, grind =] theorem flagMajor_gammaWordProd {c n : ℕ} [NeZero c]
    (k : ∀ i : Fin n, Fin (c * (i.val + 1))) :
    (gammaWordProd c n k).flagMajor = ∑ i : Fin n, (k i).val := by
  rw [flagMajor_def, gammaFactEquiv_symm_gammaWordProd]

/-- A colored permutation has flag-major index `0` if and only if it is the identity `1`. -/
@[simp, grind =] theorem flagMajor_eq_zero_iff {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    π.flagMajor = 0 ↔ π = 1 := by
  constructor
  · intro h
    rw [flagMajor_def, Finset.sum_eq_zero_iff] at h
    have hsymm : (gammaFactEquiv c n).symm π = fun _ ↦ 0 :=
      funext fun i ↦ Fin.ext (h i (Finset.mem_univ i))
    simpa only [Equiv.apply_symm_apply, gammaFactEquiv_apply, gammaWordProd_zero_tuple] using
      congrArg (gammaFactEquiv c n) hsymm
  · rintro rfl; exact flagMajor_one c n

/-- Embedding via `embedSucc` preserves the flag-major index. -/
@[simp, grind =] theorem flagMajor_embedSucc {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    (embedSucc π).flagMajor = π.flagMajor := by
  obtain ⟨k, rfl⟩ := (gammaFactEquiv c n).surjective π
  let k' : ∀ i : Fin (n + 1), Fin (c * (i.val + 1)) :=
    Fin.lastCases 0 fun i ↦ ⟨(k i).val, by simp only [Fin.val_castSucc]; exact (k i).isLt⟩
  have hword : embedSucc (gammaFactEquiv c n k) = gammaWordProd c (n + 1) k' := by
    rw [gammaFactEquiv_apply, gammaWordProd_succ]
    have hlast : k' (Fin.last n) = 0 := Fin.lastCases_last
    have hcast : (fun i : Fin n ↦ k' i.castSucc) = k := by
      funext i; ext; simp only [k', Fin.lastCases_castSucc]
    rw [hlast, hcast, Fin.val_zero, pow_zero, one_mul]
  rw [hword, flagMajor_gammaWordProd, gammaFactEquiv_apply, flagMajor_gammaWordProd,
    Fin.sum_univ_castSucc]
  simp [k']

end GeneratorsAndNormalForm

section DescentsAndAdinRoichman

/-- The colored descent set $\mathrm{Des}(\pi) = \{i \in \mathrm{Fin}\ n \mid i + 1 < n \text{ and }
\ell_\pi(i + 1) < \ell_\pi(i)\}$ of `π : ColoredPerm c n` with respect to the colored-letter linear
order `(Fin c)ᵒᵈ ×ₗ Fin n`. -/
def descentSet {c n : ℕ} (π : ColoredPerm c n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    ∃ h : (i : ℕ) + 1 < n, π.letter ⟨(i : ℕ) + 1, h⟩ < π.letter i

lemma descentSet_def {c n : ℕ} (π : ColoredPerm c n) :
    π.descentSet =
      Finset.univ.filter fun i : Fin n ↦
        ∃ h : (i : ℕ) + 1 < n, π.letter ⟨(i : ℕ) + 1, h⟩ < π.letter i := by rfl

@[grind =] lemma mem_descentSet_iff {c n : ℕ} (π : ColoredPerm c n) (i : Fin n) :
    i ∈ π.descentSet ↔ ∃ h : (i : ℕ) + 1 < n, π.letter ⟨(i : ℕ) + 1, h⟩ < π.letter i := by
  simp [descentSet_def]

/-- Every colored permutation on `Fin 0` has empty descent set. -/
@[simp, grind =] theorem descentSet_zero {c : ℕ} (π : ColoredPerm c 0) :
    π.descentSet = ∅ := Finset.eq_empty_of_isEmpty _

/-- The identity colored permutation `1` has empty descent set. -/
@[simp, grind =] theorem descentSet_one (c n : ℕ) [NeZero c] :
    (1 : ColoredPerm c n).descentSet = ∅ := by
  ext i
  simp only [mem_descentSet_iff, letter_one, Finset.notMem_empty, iff_false, not_exists]
  intro h hlt
  rw [uncoloredLetter_def, uncoloredLetter_def, Prod.Lex.toLex_lt_toLex] at hlt
  simp [Fin.lt_def] at hlt

/-- The colored major index $\mathrm{maj}(\pi) = \sum_{i \in \mathrm{Des}(\pi)} (i + 1)$ of
`π : ColoredPerm c n`. -/
def majorIndex {c n : ℕ} (π : ColoredPerm c n) : ℕ :=
  ∑ i ∈ π.descentSet, ((i : ℕ) + 1)

lemma majorIndex_def {c n : ℕ} (π : ColoredPerm c n) :
    π.majorIndex = ∑ i ∈ π.descentSet, ((i : ℕ) + 1) := by rfl

/-- Every colored permutation on `Fin 0` has colored major index `0`. -/
@[simp, grind =] theorem majorIndex_zero {c : ℕ} (π : ColoredPerm c 0) :
    π.majorIndex = 0 := by simp [majorIndex_def]

/-- The identity colored permutation `1` has colored major index `0`. -/
@[simp, grind =] theorem majorIndex_one (c n : ℕ) [NeZero c] :
    (1 : ColoredPerm c n).majorIndex = 0 := by simp [majorIndex_def]

private lemma descentSet_embedSucc {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    (embedSucc π).descentSet = π.descentSet.map Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [mem_descentSet_iff, Fin.val_last]
  · simp only [mem_descentSet_iff, Fin.val_castSucc, Finset.mem_map, Fin.castSuccEmb_apply,
      Fin.castSucc_inj, exists_eq_right]
    by_cases hj : (j : ℕ) + 1 < n
    · have hsucc : (⟨(j : ℕ) + 1, Nat.lt_succ_of_lt hj⟩ : Fin (n + 1)) =
          (⟨(j : ℕ) + 1, hj⟩ : Fin n).castSucc := rfl
      constructor
      · rintro ⟨_, hlt⟩
        rw [hsucc, letter_lt_letter_iff] at hlt
        simp only [embedSucc_color_castSucc, embedSucc_perm_castSucc,
          Fin.castSucc_lt_castSucc_iff] at hlt
        exact ⟨hj, (letter_lt_letter_iff _ _ _ _).mpr hlt⟩
      · rintro ⟨_, hlt⟩
        refine ⟨Nat.lt_succ_of_lt hj, ?_⟩
        rw [hsucc, letter_lt_letter_iff]
        simp only [embedSucc_color_castSucc, embedSucc_perm_castSucc, Fin.castSucc_lt_castSucc_iff]
        exact (letter_lt_letter_iff _ _ _ _).mp hlt
    · have hj_eq : (j : ℕ) + 1 = n := by have := j.isLt; omega
      refine ⟨fun ⟨h1, hlt⟩ ↦ ?_, fun ⟨h, _⟩ ↦ absurd h hj⟩
      have hlast : (⟨(j : ℕ) + 1, h1⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hj_eq
      rw [hlast, letter_lt_letter_iff, embedSucc_color_last, embedSucc_perm_last,
        embedSucc_color_castSucc, embedSucc_perm_castSucc] at hlt
      rcases hlt with hcol | ⟨_, hperm⟩
      · exact absurd hcol (Fin.not_lt_zero _)
      · exact absurd hperm (not_lt_of_ge (Fin.le_last _))

private lemma majorIndex_embedSucc {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    (embedSucc π).majorIndex = π.majorIndex := by
  rw [majorIndex_def, majorIndex_def, descentSet_embedSucc, Finset.sum_map]; rfl

private lemma step_gammaGen_last_no_wrap {c n : ℕ} [NeZero c] (τ : ColoredPerm c (n + 1))
    (hcol_lt : (τ.color (τ.perm.symm 0)).val < c - 1) :
    c * (gammaGen c (Fin.last n) * τ).majorIndex + (gammaGen c (Fin.last n) * τ).colorSum =
      c * τ.majorIndex + τ.colorSum + 1 := by
  set j₀ : Fin (n + 1) := τ.perm.symm 0
  have hj₀_perm : τ.perm j₀ = 0 := τ.perm.apply_symm_apply 0
  have hpos_all : ∀ j : Fin (n + 1), 0 < letterRank (τ.letter j) := fun j ↦ by
    by_cases h0 : letterRank (τ.letter j) = 0
    · obtain ⟨hcol, hp⟩ := (letterRank_eq_zero_iff τ j).mp h0
      have hj_eq : j = j₀ := τ.perm.injective (Fin.ext (by simpa [hj₀_perm] using hp))
      rw [hj_eq] at hcol; omega
    · omega
  have hdes : (gammaGen c (Fin.last n) * τ).descentSet = τ.descentSet := by
    ext i; simp only [mem_descentSet_iff]; refine exists_congr fun hi ↦ ?_
    rw [← (strictMono_letterRank c (n + 1)).lt_iff_lt,
      ← (strictMono_letterRank c (n + 1)).lt_iff_lt,
      letterRank_gammaGen_last_mul, letterRank_gammaGen_last_mul,
      ite_eq_right (Nat.ne_of_gt (hpos_all _)), ite_eq_right (Nat.ne_of_gt (hpos_all _))]
    have h1 := hpos_all ⟨(i : ℕ) + 1, hi⟩; have h2 := hpos_all i; omega
  have hmaj : (gammaGen c (Fin.last n) * τ).majorIndex = τ.majorIndex := by
    rw [majorIndex_def, majorIndex_def, hdes]
  have hc2 : 2 ≤ c := by omega
  have hcol_pt : ∀ j : Fin (n + 1),
      ((gammaGen c (Fin.last n) * τ).color j).val =
        (τ.color j).val + if j = j₀ then 1 else 0 := fun j ↦ by
    rw [mul_color, gammaGen_color]
    by_cases hj : j = j₀
    · subst hj
      have hp0 : (τ.perm j₀).val = 0 := by simp [hj₀_perm]
      simp only [hp0, ↓reduceIte, Fin.val_add]
      rw [Nat.mod_eq_of_lt hc2, add_comm, Nat.mod_eq_of_lt (by omega)]
    · have hp_ne : (τ.perm j).val ≠ 0 := fun h0 ↦
        hj (τ.perm.injective (Fin.ext (by simpa [hj₀_perm] using h0)))
      simp [hj, hp_ne]
  have hcol_sum : (gammaGen c (Fin.last n) * τ).colorSum = τ.colorSum + 1 := by
    rw [colorSum_def, colorSum_def]; simp_rw [hcol_pt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀]; simp
  rw [hmaj, hcol_sum, add_assoc]

private lemma step_gammaGen_last_wrap {c n : ℕ} [NeZero c] (τ : ColoredPerm c (n + 1))
    (hlast_pos : 0 < letterRank (τ.letter (Fin.last n)))
    (hcol_eq : (τ.color (τ.perm.symm 0)).val = c - 1) :
    c * (gammaGen c (Fin.last n) * τ).majorIndex + (gammaGen c (Fin.last n) * τ).colorSum =
      c * τ.majorIndex + τ.colorSum + 1 := by
  have hc_pos : 0 < c := NeZero.pos c
  set j₀ : Fin (n + 1) := τ.perm.symm 0
  have hj₀_perm : τ.perm j₀ = 0 := τ.perm.apply_symm_apply 0
  have hj₀_rank : letterRank (τ.letter j₀) = 0 :=
    (letterRank_eq_zero_iff τ j₀).mpr ⟨hcol_eq, by simp [hj₀_perm]⟩
  have hj₀_ne_last : j₀ ≠ Fin.last n := fun heq ↦ by rw [heq] at hj₀_rank; omega
  have hj₀_lt : (j₀ : ℕ) + 1 < n + 1 := by
    have := j₀.isLt
    have hne : (j₀ : ℕ) ≠ n := fun hv ↦ hj₀_ne_last (Fin.ext hv)
    omega
  have hrank_pos_of_ne : ∀ {j : Fin (n + 1)}, j ≠ j₀ → 0 < letterRank (τ.letter j) := by
    intro j hj
    by_cases h0 : letterRank (τ.letter j) = 0
    · obtain ⟨_, hp⟩ := (letterRank_eq_zero_iff τ j).mp h0
      exact absurd (τ.perm.injective (Fin.ext (by simpa [hj₀_perm] using hp))) hj
    · omega
  have hnew_j₀ :
      letterRank ((gammaGen c (Fin.last n) * τ).letter j₀) = c * (n + 1) - 1 := by
    rw [letterRank_gammaGen_last_mul, ite_eq_left hj₀_rank]
  have hnew_ne : ∀ {j : Fin (n + 1)}, j ≠ j₀ →
      letterRank ((gammaGen c (Fin.last n) * τ).letter j) = letterRank (τ.letter j) - 1 := by
    intro j hj
    rw [letterRank_gammaGen_last_mul, ite_eq_right (Nat.ne_of_gt (hrank_pos_of_ne hj))]
  have hnew_lt_max : ∀ {j : Fin (n + 1)}, j ≠ j₀ →
      letterRank ((gammaGen c (Fin.last n) * τ).letter j) < c * (n + 1) - 1 := by
    intro j hj
    rw [hnew_ne hj]; have := letterRank_lt (τ.letter j); have := hrank_pos_of_ne hj; omega
  have hj₀_not_mem : j₀ ∉ τ.descentSet := by
    rw [mem_descentSet_iff]; rintro ⟨_, hlt⟩
    rw [← (strictMono_letterRank c (n + 1)).lt_iff_lt, hj₀_rank] at hlt
    exact Nat.not_lt_zero _ hlt
  have hj₀_mem_new : j₀ ∈ (gammaGen c (Fin.last n) * τ).descentSet := by
    rw [mem_descentSet_iff]
    refine ⟨hj₀_lt, (strictMono_letterRank c (n + 1)).lt_iff_lt.mp ?_⟩
    rw [hnew_j₀]; exact hnew_lt_max (Fin.ne_of_gt (Fin.lt_def.mpr (Nat.lt_succ_self _)))
  have hcol_sum : τ.colorSum = (gammaGen c (Fin.last n) * τ).colorSum + (c - 1) := by
    have hpt_ne : ∀ j ∈ Finset.univ.erase j₀,
        ((gammaGen c (Fin.last n) * τ).color j).val = (τ.color j).val := fun j hj ↦ by
      have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      have hp_ne : (τ.perm j).val ≠ 0 := fun h0 ↦
        hj_ne (τ.perm.injective (Fin.ext (by simpa [hj₀_perm] using h0)))
      rw [mul_color, gammaGen_color, ite_eq_right hp_ne, zero_add]
    have hpt_j₀ : ((gammaGen c (Fin.last n) * τ).color j₀).val = 0 := by
      have hp0 : (τ.perm j₀).val = 0 := by simp [hj₀_perm]
      rw [mul_color, gammaGen_color, ite_eq_left hp0, Fin.val_add]; dsimp; rw [hcol_eq]
      rcases (by omega : c = 1 ∨ 2 ≤ c) with rfl | hc2
      · simp
      · rw [Nat.mod_eq_of_lt hc2, show 1 + (c - 1) = c by omega, Nat.mod_self]
    rw [colorSum_def, colorSum_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      hcol_eq, hpt_j₀, zero_add, Finset.sum_congr rfl hpt_ne, add_comm]
  have hmaj : (gammaGen c (Fin.last n) * τ).majorIndex = τ.majorIndex + 1 := by
    by_cases hj₀_zero : (j₀ : ℕ) = 0
    · have hdes : (gammaGen c (Fin.last n) * τ).descentSet = insert j₀ τ.descentSet := by
        ext i; by_cases hi_eq : i = j₀
        · subst hi_eq; simp [hj₀_mem_new]
        · simp only [Finset.mem_insert, hi_eq, false_or, mem_descentSet_iff]
          refine exists_congr fun hi ↦ ?_
          have hsucc_ne : (⟨(i : ℕ) + 1, hi⟩ : Fin (n + 1)) ≠ j₀ := fun hs ↦ by
            have hv := congrArg Fin.val hs; dsimp at hv; omega
          rw [← (strictMono_letterRank c (n + 1)).lt_iff_lt,
            ← (strictMono_letterRank c (n + 1)).lt_iff_lt, hnew_ne hsucc_ne, hnew_ne hi_eq]
          have := hrank_pos_of_ne hsucc_ne; have := hrank_pos_of_ne hi_eq; omega
      rw [majorIndex_def, majorIndex_def, hdes, Finset.sum_insert hj₀_not_mem, hj₀_zero]; omega
    · let iprev : Fin (n + 1) := ⟨(j₀ : ℕ) - 1, by omega⟩
      have hiprev_ne : iprev ≠ j₀ := fun he ↦ by
        have hv := congrArg Fin.val he; dsimp [iprev] at hv; omega
      have hiprev_lt : (iprev : ℕ) + 1 < n + 1 := by dsimp [iprev]; omega
      have hiprev_succ : (⟨(iprev : ℕ) + 1, hiprev_lt⟩ : Fin (n + 1)) = j₀ :=
        Fin.ext (by dsimp [iprev]; omega)
      have hiprev_mem : iprev ∈ τ.descentSet := by
        rw [mem_descentSet_iff]
        refine ⟨hiprev_lt, (strictMono_letterRank c (n + 1)).lt_iff_lt.mp ?_⟩
        rw [hiprev_succ, hj₀_rank]; exact hrank_pos_of_ne hiprev_ne
      have hiprev_not_new : iprev ∉ (gammaGen c (Fin.last n) * τ).descentSet := by
        rw [mem_descentSet_iff]; rintro ⟨hi, hlt⟩
        have hs : (⟨(iprev : ℕ) + 1, hi⟩ : Fin (n + 1)) = j₀ := Fin.ext (by dsimp [iprev]; omega)
        rw [← (strictMono_letterRank c (n + 1)).lt_iff_lt, hs, hnew_j₀] at hlt
        exact not_lt_of_ge (Nat.le_of_lt (hnew_lt_max hiprev_ne)) hlt
      have hdes : (gammaGen c (Fin.last n) * τ).descentSet =
          insert j₀ (τ.descentSet.erase iprev) := by
        ext i; by_cases hi_j₀ : i = j₀
        · subst hi_j₀; simp [hj₀_mem_new]
        · by_cases hi_prev : i = iprev
          · subst hi_prev; simp [hiprev_not_new, hiprev_ne]
          · rw [Finset.mem_insert, Finset.mem_erase, or_iff_right hi_j₀, and_iff_right hi_prev,
              mem_descentSet_iff, mem_descentSet_iff]
            refine exists_congr fun hi ↦ ?_
            have hsucc_ne : (⟨(i : ℕ) + 1, hi⟩ : Fin (n + 1)) ≠ j₀ := fun hs ↦
              hi_prev (Fin.ext (by have hv := congrArg Fin.val hs; dsimp [iprev] at hv ⊢; omega))
            rw [← (strictMono_letterRank c (n + 1)).lt_iff_lt,
              ← (strictMono_letterRank c (n + 1)).lt_iff_lt, hnew_ne hsucc_ne, hnew_ne hi_j₀]
            have := hrank_pos_of_ne hsucc_ne; have := hrank_pos_of_ne hi_j₀; omega
      have hj₀_not_erase : j₀ ∉ τ.descentSet.erase iprev := fun hm ↦
        hj₀_not_mem (Finset.mem_of_mem_erase hm)
      have herase_sum := Finset.add_sum_erase τ.descentSet (fun i : Fin (n + 1) ↦ (i : ℕ) + 1)
        hiprev_mem
      have hiprev_val : (iprev : ℕ) + 1 = (j₀ : ℕ) := by dsimp [iprev]; omega
      rw [majorIndex_def, majorIndex_def] at *
      rw [hdes, Finset.sum_insert hj₀_not_erase]; omega
  rw [hmaj, hcol_sum, mul_add, mul_one]; omega

private lemma pow_gammaGen_last_majorIndex_colorSum {c n : ℕ} [NeZero c]
    (π : ColoredPerm c n) {r : ℕ} (hr : r < c * (n + 1)) :
    c * ((gammaGen c (Fin.last n)) ^ r * embedSucc π).majorIndex +
        ((gammaGen c (Fin.last n)) ^ r * embedSucc π).colorSum =
      c * π.majorIndex + π.colorSum + r := by
  induction r with
  | zero => simp [majorIndex_embedSucc, embedSucc_colorSum]
  | succ r ih =>
    have hr' : r < c * (n + 1) := Nat.lt_of_succ_lt hr
    let τ : ColoredPerm c (n + 1) := (gammaGen c (Fin.last n)) ^ r * embedSucc π
    have hlast_rank : letterRank (τ.letter (Fin.last n)) = c * (n + 1) - 1 - r :=
      letterRank_gammaGen_last_pow_mul_of_max (letterRank_embedSucc_last π) hr'
    have hstep :
        c * (gammaGen c (Fin.last n) * τ).majorIndex +
            (gammaGen c (Fin.last n) * τ).colorSum =
          c * τ.majorIndex + τ.colorSum + 1 := by
      have := (τ.color (τ.perm.symm 0)).isLt
      by_cases hcol : (τ.color (τ.perm.symm 0)).val < c - 1
      · exact step_gammaGen_last_no_wrap τ hcol
      · exact step_gammaGen_last_wrap τ (by omega) (by omega)
    rw [pow_succ', mul_assoc, hstep, ih hr', add_assoc]

/-- **Adin–Roichman flag-major index formula**: for every `π : ColoredPerm c n` (`c ≠ 0`),
$\mathrm{fmaj}(\pi) = c \cdot \mathrm{maj}(\pi) + \mathrm{col}(\pi)$. -/
theorem flagMajor_eq_mul_majorIndex_add_colorSum {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    π.flagMajor = c * π.majorIndex + π.colorSum := by
  obtain ⟨k, rfl⟩ := (gammaFactEquiv c n).surjective π
  rw [gammaFactEquiv_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    have hr : (k (Fin.last n)).val < c * (n + 1) := by
      simpa only [Fin.val_last] using (k (Fin.last n)).isLt
    rw [gammaWordProd_succ, pow_gammaGen_last_majorIndex_colorSum _ hr, ← ih,
      ← gammaWordProd_succ, flagMajor_gammaWordProd, flagMajor_gammaWordProd,
      Fin.sum_univ_castSucc]

/-- Upper bound on the colored major index: `π.majorIndex ≤ n.choose 2`. -/
theorem majorIndex_le_choose_two {c n : ℕ} (π : ColoredPerm c n) :
    π.majorIndex ≤ n.choose 2 := by
  rcases n with _ | m
  · simp
  · have hsub : π.descentSet ⊆ Finset.univ.map Fin.castSuccEmb := fun i hi ↦ by
      rw [mem_descentSet_iff] at hi; obtain ⟨h, _⟩ := hi
      have hne : i ≠ Fin.last m := fun he ↦ by rw [he, Fin.val_last] at h; omega
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne; simp
    calc π.majorIndex ≤ ∑ i ∈ Finset.univ.map Fin.castSuccEmb, ((i : ℕ) + 1) := by
            rw [majorIndex_def]; exact Finset.sum_le_sum_of_subset hsub
      _ = ∑ j : Fin m, ((j : ℕ) + 1) := by rw [Finset.sum_map]; rfl
      _ = (m + 1).choose 2 := by
          clear π hsub
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.choose_succ_succ (m + 1) 1,
              Nat.choose_one_right]
            simp only [Fin.val_castSucc]; rw [ih, add_comm]

/-- Sharp upper bound on the flag-major index: `π.flagMajor ≤ c * n.choose 2 + n * (c - 1)`. -/
theorem flagMajor_le {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    π.flagMajor ≤ c * n.choose 2 + n * (c - 1) := by
  rw [flagMajor_eq_mul_majorIndex_add_colorSum]
  exact Nat.add_le_add (Nat.mul_le_mul_left c π.majorIndex_le_choose_two) π.colorSum_le

/-- At `c = 1`, the colored major index coincides with `π.perm.majorIndex`. -/
@[simp, grind =] theorem majorIndex_of_c_one {n : ℕ} (π : ColoredPerm 1 n) :
    π.majorIndex = π.perm.majorIndex := by
  have hdes : π.descentSet = π.perm.descentSet := by
    ext i; rw [mem_descentSet_iff, Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
    refine exists_congr fun h ↦ ?_
    rw [letter_lt_letter_iff]
    simp [Subsingleton.elim (π.color i) 0, Subsingleton.elim (π.color ⟨(i : ℕ) + 1, h⟩) 0]
  rw [majorIndex_def, Equiv.Perm.majorIndex_def, hdes]

/-- At `c = 1`, the flag-major index coincides with `π.perm.majorIndex`. -/
@[simp, grind =] theorem flagMajor_of_c_one {n : ℕ} (π : ColoredPerm 1 n) :
    π.flagMajor = π.perm.majorIndex := by
  rw [flagMajor_eq_mul_majorIndex_add_colorSum, one_mul, colorSum_of_c_one, add_zero,
    majorIndex_of_c_one]

/-- Under `equivSignedPerm`, `gammaGen 2 i` maps to `SignedPerm.gammaGen i`. -/
@[simp, grind =] theorem equivSignedPerm_gammaGen {n : ℕ} (i : Fin n) :
    equivSignedPerm n (gammaGen 2 i) = SignedPerm.gammaGen i := by
  refine SignedPerm.ext rfl (funext fun k ↦ ?_)
  rw [equivSignedPerm_sign, SignedPerm.gammaGen_sign, gammaGen_color]
  by_cases hk : k.val = 0 <;> simp [hk]

private lemma equivSignedPerm_embedSucc {n : ℕ} (π : ColoredPerm 2 n) :
    equivSignedPerm (n + 1) (embedSucc π) = SignedPerm.embedSucc (equivSignedPerm n π) := by
  refine SignedPerm.ext (Equiv.Perm.ext (Fin.lastCases ?_ fun k ↦ ?_))
    (funext (Fin.lastCases ?_ fun k ↦ ?_)) <;> simp

private lemma equivSignedPerm_gammaWordProd (n : ℕ)
    (k : ∀ i : Fin n, Fin (2 * (i.val + 1))) :
    equivSignedPerm n (gammaWordProd 2 n k) =
      SignedPerm.gammaWordProd n (fun i ↦ finCongr (by omega) (k i)) := by
  induction n with
  | zero => rw [gammaWordProd_zero, SignedPerm.gammaWordProd_zero, map_one]
  | succ n ih =>
    rw [gammaWordProd_succ, SignedPerm.gammaWordProd_succ, map_mul, map_pow,
      equivSignedPerm_gammaGen, equivSignedPerm_embedSucc, ih]; rfl

/-- At `c = 2`, `ColoredPerm.flagMajor` agrees with `SignedPerm.flagMajor` under the canonical
group isomorphism `equivSignedPerm n : ColoredPerm 2 n ≃* SignedPerm n`. -/
theorem equivSignedPerm_flagMajor {n : ℕ} (π : ColoredPerm 2 n) :
    (equivSignedPerm n π).flagMajor = π.flagMajor := by
  obtain ⟨k, rfl⟩ := (gammaFactEquiv 2 n).surjective π
  rw [gammaFactEquiv_apply, equivSignedPerm_gammaWordProd, SignedPerm.flagMajor_gammaWordProd,
    flagMajor_gammaWordProd]; rfl

end DescentsAndAdinRoichman

section MahonianAndBiagioliCaselli

private lemma prod_fin_eq_prod_Icc {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∏ i : Fin n, f (i.val + 1) = ∏ i ∈ Finset.Icc 1 n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Mahonian generating polynomial for `ColoredPerm.flagMajor` over any commutative semiring `R`:
$\sum_{\pi \in G_{c,n}} q^{\mathrm{fmaj}(\pi)} = \prod_{i=1}^n [ci]_q$. -/
theorem sum_pow_flagMajor {R : Type*} [CommSemiring R] (q : R) (c n : ℕ) [NeZero c] :
    (∑ π : ColoredPerm c n, q ^ π.flagMajor) =
      ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (c * i) := by
  calc
    (∑ π : ColoredPerm c n, q ^ π.flagMajor)
        = ∑ k : ∀ i : Fin n, Fin (c * (i.val + 1)), ∏ i : Fin n, q ^ (k i).val := by
      rw [← (gammaFactEquiv c n).sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gammaFactEquiv_apply, flagMajor_gammaWordProd,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ (k i).val) q]
    _ = ∏ i : Fin n, QAnalogue.qInt q (c * (i.val + 1)) := by
      rw [← Fintype.prod_sum fun (i : Fin n) (x : Fin (c * (i.val + 1))) ↦ q ^ x.val]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range, QAnalogue.qInt_def]
    _ = ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (c * i) :=
      prod_fin_eq_prod_Icc (fun i ↦ QAnalogue.qInt q (c * i)) n

/-- Generating-polynomial equidistribution of `flagMajor` and Bremke–Malle `length`. -/
theorem sum_pow_flagMajor_eq_sum_pow_length {R : Type*} [CommSemiring R] (q : R) (c n : ℕ)
    [NeZero c] :
    (∑ π : ColoredPerm c n, q ^ π.flagMajor) = ∑ π : ColoredPerm c n, q ^ π.length := by
  rw [sum_pow_flagMajor, sum_pow_length]

/-- Generating-polynomial equidistribution of `flagMajor` and `tildeInv`. -/
theorem sum_pow_flagMajor_eq_sum_pow_tildeInv {R : Type*} [CommSemiring R] (q : R) (c n : ℕ)
    [NeZero c] :
    (∑ π : ColoredPerm c n, q ^ π.flagMajor) = ∑ π : ColoredPerm c n, q ^ π.tildeInv := by
  rw [sum_pow_flagMajor, sum_pow_tildeInv]

private lemma neg_one_pow_invCount_eq_sign {R : Type*} [Ring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (-1 : R) ^ PaperLib.Equiv.Perm.invCount σ = ((Equiv.Perm.sign σ : ℤ) : R) := by
  rw [PaperLib.Equiv.Perm.invCount_def]
  have hs := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R))
    (TauCeti.sign_eq_neg_one_pow_card_inversion σ)
  simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one] using hs.symm

private lemma neg_one_pow_invCount_mul {R : Type*} [Ring R] {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) :
    (-1 : R) ^ PaperLib.Equiv.Perm.invCount (σ * τ) =
      (-1 : R) ^ PaperLib.Equiv.Perm.invCount σ * (-1 : R) ^ PaperLib.Equiv.Perm.invCount τ := by
  rw [neg_one_pow_invCount_eq_sign, neg_one_pow_invCount_eq_sign, neg_one_pow_invCount_eq_sign,
    map_mul, Units.val_mul, Int.cast_mul]

private lemma neg_one_pow_invCount_pow {R : Type*} [Ring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    (-1 : R) ^ PaperLib.Equiv.Perm.invCount (σ ^ r) =
      ((-1 : R) ^ PaperLib.Equiv.Perm.invCount σ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, neg_one_pow_invCount_mul, ih, pow_succ]

private lemma neg_one_pow_invCount_gammaGenPerm {R : Type*} [Ring R] {n : ℕ} (i : Fin n) :
    (-1 : R) ^ PaperLib.Equiv.Perm.invCount (SignedPerm.gammaGenPerm i) = (-1 : R) ^ i.val := by
  rw [neg_one_pow_invCount_eq_sign, SignedPerm.gammaGenPerm_eq_cycleRange_inv, map_inv,
    Fin.sign_cycleRange, ← inv_pow, inv_neg, inv_one, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma neg_one_pow_perm_invCount_gammaWordProd {R : Type*} [CommRing R] (c n : ℕ)
    [NeZero c] (k : ∀ i : Fin n, Fin (c * (i.val + 1))) :
    (-1 : R) ^ PaperLib.Equiv.Perm.invCount (gammaWordProd c n k).perm =
      ∏ i : Fin n, ((-1 : R) ^ i.val) ^ (k i).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow_perm :
        ((gammaGen c (Fin.last n)) ^ (k (Fin.last n)).val).perm =
          (SignedPerm.gammaGenPerm (Fin.last n)) ^ (k (Fin.last n)).val := by
      rw [← permHom_apply, map_pow, permHom_apply, gammaGen_perm]
    have hemb_inv : ∀ π : ColoredPerm c n,
        PaperLib.Equiv.Perm.invCount (embedSucc π).perm =
          PaperLib.Equiv.Perm.invCount π.perm := by
      intro π; rw [embedSucc_eq_insertLast, perm_invCount_insertLast, Fin.val_last, Nat.sub_self,
        add_zero]
    rw [gammaWordProd_succ, mul_perm, neg_one_pow_invCount_mul, hpow_perm,
      neg_one_pow_invCount_pow, neg_one_pow_invCount_gammaGenPerm, hemb_inv, ih,
      Fin.prod_univ_castSucc, mul_comm]
    simp only [Fin.val_castSucc]

/-- **Biagioli–Caselli underlying-sign generating polynomial**: over any commutative ring `R`,
$$\sum_{\pi \in G_{c,n}} (-1)^{\mathrm{inv}(\lvert\pi\rvert)} q^{\mathrm{fmaj}(\pi)}
  = \prod_{i=1}^n [ci]_{(-1)^{i-1} q}.$$ -/
theorem sum_neg_one_pow_perm_invCount_mul_pow_flagMajor {R : Type*} [CommRing R] (q : R)
    (c n : ℕ) [NeZero c] :
    (∑ π : ColoredPerm c n,
      (-1 : R) ^ PaperLib.Equiv.Perm.invCount π.perm * q ^ π.flagMajor) =
      ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((-1 : R) ^ (i - 1) * q) (c * i) := by
  calc
    (∑ π : ColoredPerm c n,
      (-1 : R) ^ PaperLib.Equiv.Perm.invCount π.perm * q ^ π.flagMajor)
        = ∑ k : ∀ i : Fin n, Fin (c * (i.val + 1)),
            ∏ i : Fin n, ((-1 : R) ^ i.val * q) ^ (k i).val := by
      rw [← (gammaFactEquiv c n).sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gammaFactEquiv_apply, neg_one_pow_perm_invCount_gammaWordProd, flagMajor_gammaWordProd,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ (k i).val) q,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (mul_pow _ _ _).symm
    _ = ∏ i : Fin n, QAnalogue.qInt ((-1 : R) ^ ((i.val + 1) - 1) * q) (c * (i.val + 1)) := by
      rw [← Fintype.prod_sum fun (i : Fin n) (x : Fin (c * (i.val + 1))) ↦
        ((-1 : R) ^ i.val * q) ^ x.val]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.add_sub_cancel, Fin.sum_univ_eq_sum_range, QAnalogue.qInt_def]
    _ = ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((-1 : R) ^ (i - 1) * q) (c * i) :=
      prod_fin_eq_prod_Icc (fun i ↦ QAnalogue.qInt ((-1 : R) ^ (i - 1) * q) (c * i)) n

private def valueColorEquiv (c n : ℕ) :
    ((Fin n → Fin c) × Equiv.Perm (Fin n)) ≃ ColoredPerm c n where
  toFun p := ⟨p.2, fun i ↦ p.1 (p.2 i)⟩
  invFun π := (fun a ↦ π.color (π.perm.symm a), π.perm)
  left_inv p := Prod.ext (funext fun a ↦ by simp) rfl
  right_inv π := ColoredPerm.ext rfl (funext fun i ↦ by simp)

private def colorAscCount {c n : ℕ} (u : Fin n → Fin c) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.1 < u p.2).card

private def finConsEquiv (c d : ℕ) : Fin c × (Fin d → Fin c) ≃ (Fin (d + 1) → Fin c) where
  toFun p := Fin.cons p.1 p.2
  invFun u := (u 0, Fin.tail u)
  left_inv := by rintro ⟨t, v⟩; simp
  right_inv u := Fin.cons_self_tail u

private lemma colorAscCount_cons {c d : ℕ} (t : Fin c) (v : Fin d → Fin c) :
    colorAscCount (Fin.cons t v) =
      (Finset.univ.filter fun j : Fin d ↦ t < v j).card + colorAscCount v := by
  let w : Fin (d + 1) → Fin c := Fin.cons t v
  change colorAscCount w = (Finset.univ.filter fun j : Fin d ↦ t < v j).card + colorAscCount v
  simp only [colorAscCount, Finset.card_filter]
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h00 : (if (0 : Fin (d + 1)) < 0 ∧ w 0 < w 0 then 1 else 0) = 0 := by simp
  have h0s : (∑ j : Fin d, if (0 : Fin (d + 1)) < j.succ ∧ w 0 < w j.succ then 1 else 0) =
      ∑ j : Fin d, if t < v j then 1 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [w, Fin.succ_pos]
  have hss : (∑ i : Fin d, ∑ b : Fin (d + 1), if i.succ < b ∧ w i.succ < w b then 1 else 0) =
      ∑ p : Fin d × Fin d, if p.1 < p.2 ∧ v p.1 < v p.2 then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]
    have hi0 : (if i.succ < (0 : Fin (d + 1)) ∧ w i.succ < w 0 then 1 else 0) = 0 := by simp
    rw [hi0, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [w]
  rw [h00, zero_add, h0s, hss]

private lemma sum_prod_fin_signed_pair {R : Type*} [CommRing R] (z : R) (c : ℕ)
    (N : Fin c → ℕ) :
    (∑ p : Fin c × Fin c,
      (-1 : R) ^ ((if p.1 < p.2 then 1 else 0) + N p.1 + N p.2) *
        z ^ (p.1.val + p.2.val)) =
      QAnalogue.qInt (z ^ 2) c := by
  let f : Fin c × Fin c → R := fun p ↦
    (-1 : R) ^ ((if p.1 < p.2 then 1 else 0) + N p.1 + N p.2) * z ^ (p.1.val + p.2.val)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin c × Fin c))
    (fun p : Fin c × Fin c ↦ p.1 = p.2) f).symm
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : Fin c × Fin c ↦ p.1 = p.2), f p) =
      QAnalogue.qInt (z ^ 2) c := by
    have hbij : (∑ p ∈ Finset.univ.filter (fun p : Fin c × Fin c ↦ p.1 = p.2), f p) =
        ∑ t : Fin c, (z ^ 2) ^ t.val :=
      (Finset.sum_bij (fun (t : Fin c) _ ↦ (t, t))
        (fun t _ ↦ by simp) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
        (fun p hp ↦ ⟨p.1, Finset.mem_univ _,
          Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)
        (fun t _ ↦ by
          dsimp [f]
          rw [show (if t < t then 1 else 0) + N t + N t = 2 * N t by simp [two_mul],
            pow_mul, neg_one_sq, one_pow, one_mul, ← two_mul, pow_mul])).symm
    rw [hbij, Fin.sum_univ_eq_sum_range, QAnalogue.qInt_def]
  have hoff : (∑ p ∈ Finset.univ.filter (fun p : Fin c × Fin c ↦ ¬ p.1 = p.2), f p) = 0 := by
    let s := Finset.univ.filter (fun p : Fin c × Fin c ↦ ¬ p.1 = p.2)
    have h2 := (Finset.sum_filter_add_sum_filter_not s (fun p : Fin c × Fin c ↦ p.1 < p.2) f).symm
    have hlt_set : s.filter (fun p : Fin c × Fin c ↦ p.1 < p.2) =
        Finset.univ.filter (fun p : Fin c × Fin c ↦ p.1 < p.2) := by
      ext p; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
    have hgt_set : s.filter (fun p : Fin c × Fin c ↦ ¬ p.1 < p.2) =
        Finset.univ.filter (fun p : Fin c × Fin c ↦ p.2 < p.1) := by
      ext p; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle (Ne.symm hne), fun h ↦ ⟨ne_of_gt h, h.le⟩⟩
    have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin c × Fin c ↦ p.2 < p.1), f p) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin c × Fin c ↦ q.1 < q.2), (- f q) :=
      Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa using hp)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun q hq ↦ ⟨q.swap, by simpa using hq, Prod.swap_swap q⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          dsimp [f]
          rw [ite_eq_right (not_lt_of_gt hp), ite_eq_left hp, zero_add,
            add_comm (N p.1) (N p.2), add_comm p.1.val p.2.val,
            show 1 + N p.2 + N p.1 = (N p.2 + N p.1) + 1 by omega, pow_succ]
          ring)
    rw [h2, hlt_set, hgt_set, hswap, Finset.sum_neg_distrib, add_neg_cancel]
  change ∑ p ∈ Finset.univ, f p = QAnalogue.qInt (z ^ 2) c
  rw [hsplit, hdiag, hoff, add_zero]

private def colorSignedSum {R : Type*} [CommRing R] (z : R) (c n : ℕ) : R :=
  ∑ u : Fin n → Fin c, (-1 : R) ^ colorAscCount u * z ^ (∑ a : Fin n, (u a).val)

private lemma colorSignedSum_eq {R : Type*} [CommRing R] (z : R) (c n : ℕ) :
    colorSignedSum z c n =
      if Even n then (QAnalogue.qInt (z ^ 2) c) ^ (n / 2)
      else QAnalogue.qInt z c * (QAnalogue.qInt (z ^ 2) c) ^ (n / 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [colorSignedSum, Even.zero, ↓reduceIte, Nat.zero_div, pow_zero]
    rw [Finset.univ_unique]
    have hasc : colorAscCount (default : Fin 0 → Fin c) = 0 := by simp [colorAscCount]
    simp [hasc]
  | one =>
    have hnot : ¬ Even 1 := Nat.not_even_one
    simp only [colorSignedSum, hnot, ↓reduceIte, show 1 / 2 = 0 from rfl, pow_zero, mul_one]
    rw [← (finConsEquiv c 0).sum_comp, Fintype.sum_prod_type]
    have hpt : ∀ t : Fin c,
        (∑ v : Fin 0 → Fin c,
          (-1 : R) ^ colorAscCount (finConsEquiv c 0 (t, v)) *
            z ^ (∑ a : Fin 1, (finConsEquiv c 0 (t, v) a).val)) = z ^ t.val := fun t ↦ by
      rw [Finset.univ_unique, Finset.sum_singleton]
      have hasc : colorAscCount (finConsEquiv c 0 (t, default)) = 0 := by
        dsimp [finConsEquiv]; rw [colorAscCount_cons]; simp [colorAscCount]
      rw [hasc, pow_zero, one_mul, Fin.sum_univ_one]
      dsimp [finConsEquiv]; simp
    simp_rw [hpt, Fin.sum_univ_eq_sum_range, QAnalogue.qInt_def]
  | more m ih0 _ =>
    have hstep : colorSignedSum z c (m + 2) = QAnalogue.qInt (z ^ 2) c * colorSignedSum z c m := by
      unfold colorSignedSum
      rw [← (finConsEquiv c (m + 1)).sum_comp, Fintype.sum_prod_type]
      simp_rw [← (finConsEquiv c m).sum_comp, Fintype.sum_prod_type]
      calc
        (∑ t₀ : Fin c, ∑ t₁ : Fin c, ∑ v : Fin m → Fin c,
            (-1 : R) ^ colorAscCount (finConsEquiv c (m + 1) (t₀, finConsEquiv c m (t₁, v))) *
              z ^ (∑ a : Fin (m + 2),
                (finConsEquiv c (m + 1) (t₀, finConsEquiv c m (t₁, v)) a).val))
        _ = ∑ v : Fin m → Fin c,
              (∑ p : Fin c × Fin c,
                (-1 : R) ^
                  ((if p.1 < p.2 then 1 else 0) +
                    (Finset.univ.filter fun k : Fin m ↦ p.1 < v k).card +
                    (Finset.univ.filter fun k : Fin m ↦ p.2 < v k).card) *
                  z ^ (p.1.val + p.2.val)) *
              ((-1 : R) ^ colorAscCount v * z ^ (∑ k : Fin m, (v k).val)) := by
            conv_lhs => arg 2; ext t₀; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
            dsimp [finConsEquiv]
            let u₁ : Fin (m + 1) → Fin c := Fin.cons t₁ v
            let u₂ : Fin (m + 2) → Fin c := Fin.cons t₀ u₁
            change (-1 : R) ^ colorAscCount u₂ * z ^ (∑ a : Fin (m + 2), (u₂ a).val) = _
            have hasc₂ : colorAscCount u₂ =
                (Finset.univ.filter fun j : Fin (m + 1) ↦ t₀ < u₁ j).card +
                  ((Finset.univ.filter fun k : Fin m ↦ t₁ < v k).card + colorAscCount v) := by
              dsimp [u₂, u₁]; rw [colorAscCount_cons, colorAscCount_cons]
            have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ t₀ < u₁ j).card =
                (if t₀ < t₁ then 1 else 0) +
                  (Finset.univ.filter fun k : Fin m ↦ t₀ < v k).card := by
              simp only [Finset.card_filter]; rw [Fin.sum_univ_succ]; simp [u₁]
            have hsum : (∑ a : Fin (m + 2), (u₂ a).val) =
                (t₀.val + t₁.val) + ∑ k : Fin m, (v k).val := by
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
              simp [u₂, u₁, add_assoc]
            rw [hasc₂, hfilt, hsum]
            have hexp : ((if t₀ < t₁ then 1 else 0) +
                (Finset.univ.filter fun k : Fin m ↦ t₀ < v k).card) +
                ((Finset.univ.filter fun k : Fin m ↦ t₁ < v k).card + colorAscCount v) =
              ((if t₀ < t₁ then 1 else 0) +
                (Finset.univ.filter fun k : Fin m ↦ t₀ < v k).card +
                (Finset.univ.filter fun k : Fin m ↦ t₁ < v k).card) + colorAscCount v := by omega
            rw [hexp, pow_add, pow_add]; ring
        _ = QAnalogue.qInt (z ^ 2) c *
              ∑ v : Fin m → Fin c, (-1 : R) ^ colorAscCount v * z ^ (∑ k : Fin m, (v k).val) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [sum_prod_fin_signed_pair z c (fun t ↦
              (Finset.univ.filter fun k : Fin m ↦ t < v k).card)]
    have heven : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
    have hdiv : (m + 2) / 2 = m / 2 + 1 := Nat.add_div_right m (by decide : 0 < 2)
    rw [hstep, ih0, hdiv]
    by_cases hm : Even m
    · have hm2 : Even (m + 2) := heven.mpr hm
      rw [ite_eq_left hm, ite_eq_left hm2]; ring
    · have hm2 : ¬ Even (m + 2) := mt heven.mp hm
      rw [ite_eq_right hm, ite_eq_right hm2]; ring

private lemma exists_stdPerm_for_color (c n : ℕ) (u : Fin n → Fin c) :
    ∃ α : Equiv.Perm (Fin n),
      (∀ a b : Fin n, α a < α b ↔
        toLex (OrderDual.toDual (u a), a) < toLex (OrderDual.toDual (u b), b)) ∧
      PaperLib.Equiv.Perm.invCount α = colorAscCount u := by
  let f : Fin n → (Fin c)ᵒᵈ ×ₗ Fin n := fun a ↦ toLex (OrderDual.toDual (u a), a)
  have hf_inj : Function.Injective f := fun a b h ↦ congrArg (Prod.snd ∘ ofLex) h
  let S : Finset ((Fin c)ᵒᵈ ×ₗ Fin n) := Finset.univ.image f
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃o S := S.orderIsoOfFin hcard
  let g : Fin n → Fin n := fun a ↦ e.symm ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
  have hg_inj : Function.Injective g := fun a b h ↦
    hf_inj (congrArg Subtype.val (e.symm.injective h))
  let α : Equiv.Perm (Fin n) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  have hα_lt : ∀ a b : Fin n, α a < α b ↔ f a < f b := fun a b ↦ e.symm.lt_iff_lt
  refine ⟨α, hα_lt, ?_⟩
  rw [PaperLib.Equiv.Perm.invCount_eq_card_filter, colorAscCount]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun hp ↦ ?_
  rw [hα_lt p.2 p.1]
  simp only [f, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj]
  exact ⟨fun h ↦ h.resolve_right fun ⟨_, hba⟩ ↦ absurd hba (not_lt_of_gt hp), Or.inl⟩

/-- **Biagioli–Caselli bivariate signed generating polynomial**: over any commutative ring `R`,
$$\sum_{\pi \in G_{c,n}} (-1)^{\mathrm{inv}(\lvert\pi\rvert)} x^{\mathrm{maj}(\pi)}
  z^{\mathrm{col}(\pi)}
  = \Biggl(\prod_{i=1}^n [i]_{(-1)^{i-1} x}\Biggr) \cdot
    \begin{cases}
      ([c]_{z^2})^{n/2}, & \text{if } n \text{ is even}, \\
      [c]_z ([c]_{z^2})^{\lfloor n/2 \rfloor}, & \text{if } n \text{ is odd}.
    \end{cases}$$ -/
theorem sum_neg_one_pow_perm_invCount_mul_pow_majorIndex_mul_pow_colorSum
    {R : Type*} [CommRing R] (x z : R) (c n : ℕ) :
    (∑ π : ColoredPerm c n,
      (-1 : R) ^ PaperLib.Equiv.Perm.invCount π.perm * x ^ π.majorIndex * z ^ π.colorSum) =
      (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((-1 : R) ^ (i - 1) * x) i) *
        (if Even n then (QAnalogue.qInt (z ^ 2) c) ^ (n / 2)
         else QAnalogue.qInt z c * (QAnalogue.qInt (z ^ 2) c) ^ (n / 2)) := by
  have hsym_perm :
      (∑ w : Equiv.Perm (Fin n), (-1 : R) ^ PaperLib.Equiv.Perm.invCount w * x ^ w.majorIndex) =
        ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((-1 : R) ^ (i - 1) * x) i := by
    calc
      (∑ w : Equiv.Perm (Fin n), (-1 : R) ^ PaperLib.Equiv.Perm.invCount w * x ^ w.majorIndex)
          = ∑ π : ColoredPerm 1 n,
              (-1 : R) ^ PaperLib.Equiv.Perm.invCount π.perm * x ^ π.flagMajor :=
        Fintype.sum_equiv (equivPerm n).symm.toEquiv _ _ fun w ↦ by
          rw [flagMajor_of_c_one]; rfl
      _ = ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((-1 : R) ^ (i - 1) * x) (1 * i) :=
        sum_neg_one_pow_perm_invCount_mul_pow_flagMajor x 1 n
      _ = ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((-1 : R) ^ (i - 1) * x) i := by
        simp only [one_mul]
  have hinner : ∀ u : Fin n → Fin c,
      (∑ σ : Equiv.Perm (Fin n),
        (-1 : R) ^ PaperLib.Equiv.Perm.invCount σ *
          x ^ (valueColorEquiv c n (u, σ)).majorIndex) =
      (-1 : R) ^ colorAscCount u *
        ∑ w : Equiv.Perm (Fin n),
          (-1 : R) ^ PaperLib.Equiv.Perm.invCount w * x ^ w.majorIndex := by
    intro u
    obtain ⟨α, hα_lt, hα_inv⟩ := exists_stdPerm_for_color c n u
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft α) _ _ fun σ ↦ ?_
    have hdes : (valueColorEquiv c n (u, σ)).descentSet = (α * σ).descentSet := by
      ext i; rw [mem_descentSet_iff, Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
      refine exists_congr fun hi ↦ ?_
      dsimp [valueColorEquiv]; rw [letter_def, letter_def, ← hα_lt]
    have hmaj : (valueColorEquiv c n (u, σ)).majorIndex = (α * σ).majorIndex := by
      rw [majorIndex_def, Equiv.Perm.majorIndex_def, hdes]
    have hsign : (-1 : R) ^ PaperLib.Equiv.Perm.invCount σ =
        (-1 : R) ^ colorAscCount u * (-1 : R) ^ PaperLib.Equiv.Perm.invCount (α * σ) := by
      rw [neg_one_pow_invCount_mul, hα_inv, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
        neg_one_sq, one_pow, one_mul]
    change (-1 : R) ^ PaperLib.Equiv.Perm.invCount σ *
        x ^ (valueColorEquiv c n (u, σ)).majorIndex =
      (-1 : R) ^ colorAscCount u *
        ((-1 : R) ^ PaperLib.Equiv.Perm.invCount (α * σ) * x ^ (α * σ).majorIndex)
    rw [hmaj, hsign, mul_assoc]
  calc
    (∑ π : ColoredPerm c n,
      (-1 : R) ^ PaperLib.Equiv.Perm.invCount π.perm * x ^ π.majorIndex * z ^ π.colorSum)
        = ∑ u : Fin n → Fin c, ∑ σ : Equiv.Perm (Fin n),
            (-1 : R) ^ PaperLib.Equiv.Perm.invCount (valueColorEquiv c n (u, σ)).perm *
              x ^ (valueColorEquiv c n (u, σ)).majorIndex *
              z ^ (valueColorEquiv c n (u, σ)).colorSum := by
          rw [← (valueColorEquiv c n).sum_comp, Fintype.sum_prod_type]
    _ = ∑ u : Fin n → Fin c,
          (∑ σ : Equiv.Perm (Fin n),
            (-1 : R) ^ PaperLib.Equiv.Perm.invCount σ *
              x ^ (valueColorEquiv c n (u, σ)).majorIndex) *
          z ^ (∑ a : Fin n, (u a).val) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hcol : (valueColorEquiv c n (u, σ)).colorSum = ∑ a : Fin n, (u a).val := by
          rw [colorSum_def]; exact Equiv.sum_comp σ fun a ↦ (u a).val
        rw [hcol]; rfl
    _ = (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((-1 : R) ^ (i - 1) * x) i) *
          colorSignedSum z c n := by
        simp_rw [hinner, hsym_perm]; unfold colorSignedSum; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ = (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((-1 : R) ^ (i - 1) * x) i) *
          (if Even n then (QAnalogue.qInt (z ^ 2) c) ^ (n / 2)
           else QAnalogue.qInt z c * (QAnalogue.qInt (z ^ 2) c) ^ (n / 2)) := by
        rw [colorSignedSum_eq]

end MahonianAndBiagioliCaselli

section JointSymmetryAndWitnesses

/-- Open joint-symmetry conjecture for $(\widetilde{\mathrm{inv}}, \mathrm{fmaj})$ on
`ColoredPerm c n`: for all `a b : ℕ`, the number of `c`-colored permutations on `n` letters with
`(tildeInv, flagMajor) = (a, b)` equals the number with `(tildeInv, flagMajor) = (b, a)`. -/
def TildeInvFlagMajorSymmetryConjecture (c n : ℕ) [NeZero c] : Prop :=
  ∀ a b : ℕ,
    (Finset.univ.filter fun π : ColoredPerm c n ↦ π.tildeInv = a ∧ π.flagMajor = b).card =
      (Finset.univ.filter fun π : ColoredPerm c n ↦ π.tildeInv = b ∧ π.flagMajor = a).card

lemma tildeInvFlagMajorSymmetryConjecture_def (c n : ℕ) [NeZero c] :
    TildeInvFlagMajorSymmetryConjecture c n =
      ∀ a b : ℕ,
        (Finset.univ.filter fun π : ColoredPerm c n ↦ π.tildeInv = a ∧ π.flagMajor = b).card =
          (Finset.univ.filter fun π : ColoredPerm c n ↦ π.tildeInv = b ∧ π.flagMajor = a).card := by
  rfl

@[grind =] lemma tildeInvFlagMajorSymmetryConjecture_iff (c n : ℕ) [NeZero c] :
    TildeInvFlagMajorSymmetryConjecture c n ↔
      ∀ a b : ℕ,
        (Finset.univ.filter fun π : ColoredPerm c n ↦ π.tildeInv = a ∧ π.flagMajor = b).card =
          (Finset.univ.filter fun π : ColoredPerm c n ↦ π.tildeInv = b ∧ π.flagMajor = a).card := by
  rfl

/-- Under `TildeInvFlagMajorSymmetryConjecture c n`, the bivariate generating polynomial of
`(tildeInv, flagMajor)` is symmetric in `(t, q)` over every commutative semiring `R`. -/
theorem TildeInvFlagMajorSymmetryConjecture.sum_eq {R : Type*} [CommSemiring R] {c n : ℕ}
    [NeZero c] (h : TildeInvFlagMajorSymmetryConjecture c n) (t q : R) :
    (∑ π : ColoredPerm c n, t ^ π.tildeInv * q ^ π.flagMajor) =
      ∑ π : ColoredPerm c n, q ^ π.tildeInv * t ^ π.flagMajor := by
  rw [tildeInvFlagMajorSymmetryConjecture_iff] at h
  let S : Finset (ℕ × ℕ) :=
    Finset.univ.image (fun π : ColoredPerm c n ↦ (π.tildeInv, π.flagMajor)) ∪
      Finset.univ.image (fun π : ColoredPerm c n ↦ (π.flagMajor, π.tildeInv))
  have h1 := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
    (g := fun π : ColoredPerm c n ↦ (π.tildeInv, π.flagMajor))
    (fun π _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ π)))
    (fun π : ColoredPerm c n ↦ t ^ π.tildeInv * q ^ π.flagMajor)).symm
  have h2 := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
    (g := fun π : ColoredPerm c n ↦ (π.flagMajor, π.tildeInv))
    (fun π _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ π)))
    (fun π : ColoredPerm c n ↦ q ^ π.tildeInv * t ^ π.flagMajor)).symm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hf1 : (∑ π ∈ Finset.univ.filter (fun π : ColoredPerm c n ↦
        (π.tildeInv, π.flagMajor) = p), t ^ π.tildeInv * q ^ π.flagMajor) =
      ((Finset.univ.filter fun π : ColoredPerm c n ↦
        π.tildeInv = p.1 ∧ π.flagMajor = p.2).card : R) * (t ^ p.1 * q ^ p.2) := by
    have heq : Finset.univ.filter (fun π : ColoredPerm c n ↦ (π.tildeInv, π.flagMajor) = p) =
        Finset.univ.filter (fun π : ColoredPerm c n ↦ π.tildeInv = p.1 ∧ π.flagMajor = p.2) := by
      ext π; simp [Prod.ext_iff]
    rw [heq]
    calc
      (∑ π ∈ Finset.univ.filter (fun π : ColoredPerm c n ↦
          π.tildeInv = p.1 ∧ π.flagMajor = p.2), t ^ π.tildeInv * q ^ π.flagMajor)
          = ∑ _π ∈ Finset.univ.filter (fun π : ColoredPerm c n ↦
              π.tildeInv = p.1 ∧ π.flagMajor = p.2), (t ^ p.1 * q ^ p.2) :=
        Finset.sum_congr rfl fun π hπ ↦ by
          obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hπ).2; rw [ha, hb]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hf2 : (∑ π ∈ Finset.univ.filter (fun π : ColoredPerm c n ↦
        (π.flagMajor, π.tildeInv) = p), q ^ π.tildeInv * t ^ π.flagMajor) =
      ((Finset.univ.filter fun π : ColoredPerm c n ↦
        π.tildeInv = p.2 ∧ π.flagMajor = p.1).card : R) * (t ^ p.1 * q ^ p.2) := by
    have heq : Finset.univ.filter (fun π : ColoredPerm c n ↦ (π.flagMajor, π.tildeInv) = p) =
        Finset.univ.filter (fun π : ColoredPerm c n ↦ π.tildeInv = p.2 ∧ π.flagMajor = p.1) := by
      ext π; simp [Prod.ext_iff, and_comm]
    rw [heq]
    calc
      (∑ π ∈ Finset.univ.filter (fun π : ColoredPerm c n ↦
          π.tildeInv = p.2 ∧ π.flagMajor = p.1), q ^ π.tildeInv * t ^ π.flagMajor)
          = ∑ _π ∈ Finset.univ.filter (fun π : ColoredPerm c n ↦
              π.tildeInv = p.2 ∧ π.flagMajor = p.1), (t ^ p.1 * q ^ p.2) :=
        Finset.sum_congr rfl fun π hπ ↦ by
          obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hπ).2; rw [ha, hb, mul_comm]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hf1, hf2, h p.1 p.2]

/-- Conversely, universal bivariate generating-polynomial symmetry implies
`TildeInvFlagMajorSymmetryConjecture c n`. -/
theorem tildeInvFlagMajorSymmetryConjecture_of_sum_eq {c n : ℕ} [NeZero c]
    (h : ∀ (R : Type) [CommSemiring R] (t q : R),
      (∑ π : ColoredPerm c n, t ^ π.tildeInv * q ^ π.flagMajor) =
        ∑ π : ColoredPerm c n, q ^ π.tildeInv * t ^ π.flagMajor) :
    TildeInvFlagMajorSymmetryConjecture c n := by
  rw [tildeInvFlagMajorSymmetryConjecture_iff]
  intro a b
  have hpoly := h (Polynomial (Polynomial ℕ)) (Polynomial.C Polynomial.X) Polynomial.X
  have hc := congrArg (fun P : Polynomial (Polynomial ℕ) ↦ (P.coeff b).coeff a) hpoly
  have hterm : ∀ u v : ℕ,
      (((Polynomial.C (Polynomial.X : Polynomial ℕ)) ^ u *
          (Polynomial.X : Polynomial (Polynomial ℕ)) ^ v).coeff b).coeff a =
        if u = a ∧ v = b then 1 else 0 := by
    intro u v
    rw [← map_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hvb : b = v
    · subst hvb
      rw [ite_eq_left rfl, Polynomial.coeff_X_pow]
      by_cases hua : a = u
      · subst hua; simp
      · simp [hua, Ne.symm hua]
    · rw [ite_eq_right hvb, Polynomial.coeff_zero]
      simp [Ne.symm hvb]
  have hlhs :
      (((∑ π : ColoredPerm c n,
          (Polynomial.C (Polynomial.X : Polynomial ℕ)) ^ π.tildeInv *
            (Polynomial.X : Polynomial (Polynomial ℕ)) ^ π.flagMajor).coeff b).coeff a) =
        (Finset.univ.filter fun π : ColoredPerm c n ↦ π.tildeInv = a ∧ π.flagMajor = b).card := by
    simp only [Polynomial.finsetSum_coeff, hterm, Finset.card_filter]
  have hrhs :
      (((∑ π : ColoredPerm c n,
          (Polynomial.X : Polynomial (Polynomial ℕ)) ^ π.tildeInv *
            (Polynomial.C (Polynomial.X : Polynomial ℕ)) ^ π.flagMajor).coeff b).coeff a) =
        (Finset.univ.filter fun π : ColoredPerm c n ↦ π.tildeInv = b ∧ π.flagMajor = a).card := by
    have hcomm : ∀ π : ColoredPerm c n,
        (Polynomial.X : Polynomial (Polynomial ℕ)) ^ π.tildeInv *
          (Polynomial.C (Polynomial.X : Polynomial ℕ)) ^ π.flagMajor =
        (Polynomial.C (Polynomial.X : Polynomial ℕ)) ^ π.flagMajor *
          (Polynomial.X : Polynomial (Polynomial ℕ)) ^ π.tildeInv := fun π ↦
      mul_comm ((Polynomial.X : Polynomial (Polynomial ℕ)) ^ π.tildeInv)
        ((Polynomial.C (Polynomial.X : Polynomial ℕ)) ^ π.flagMajor)
    simp_rw [hcomm]
    simp only [Polynomial.finsetSum_coeff, hterm, Finset.card_filter]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    by_cases h1 : π.flagMajor = a <;> by_cases h2 : π.tildeInv = b <;> simp [h1, h2]
  rwa [hlhs, hrhs] at hc

/-- Base case `n = 0`: `TildeInvFlagMajorSymmetryConjecture c 0` holds unconditionally. -/
theorem tildeInvFlagMajorSymmetryConjecture_zero (c : ℕ) [NeZero c] :
    TildeInvFlagMajorSymmetryConjecture c 0 := by
  rw [tildeInvFlagMajorSymmetryConjecture_iff]
  intro a b; congr 1; ext π
  simp [tildeInv_zero, flagMajor_zero, and_comm]

/-- Base case `n = 1`: `TildeInvFlagMajorSymmetryConjecture c 1` holds unconditionally since
`π.tildeInv = π.flagMajor = π.colorSum` on `ColoredPerm c 1`. -/
theorem tildeInvFlagMajorSymmetryConjecture_one (c : ℕ) [NeZero c] :
    TildeInvFlagMajorSymmetryConjecture c 1 := by
  have heq : ∀ π : ColoredPerm c 1, π.tildeInv = π.flagMajor := fun π ↦ by
    have hdes : π.descentSet = ∅ := by
      ext i; simp only [mem_descentSet_iff, Finset.notMem_empty, iff_false, not_exists]
      intro h; have := i.isLt; omega
    have hmaj : π.majorIndex = 0 := by simp [majorIndex_def, hdes]
    rw [tildeInv_def, PaperLib.Equiv.Perm.invCount_fin_one,
      flagMajor_eq_mul_majorIndex_add_colorSum, hmaj]
  rw [tildeInvFlagMajorSymmetryConjecture_iff]
  intro a b
  congr 1; ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq π]
  exact and_comm

/-- Concrete `ColoredPerm 4 5` witness: $\pi = 2^{[3]} 1^{[1]} 3 4^{[2]} 5 \in G_{4,5}$ has
`descentSet = {2}`, `majorIndex = 3`, `colorSum = 6`, and `flagMajor = 18`. -/
private theorem flagMajor_witness_finFourFive :
    let π : ColoredPerm 4 5 :=
      ⟨Equiv.swap 0 1, fun i ↦ if i = 0 then 3 else if i = 1 then 1 else if i = 3 then 2 else 0⟩
    π.descentSet = {2} ∧ π.majorIndex = 3 ∧ π.colorSum = 6 ∧ π.flagMajor = 18 := by
  intro π
  have hdes : π.descentSet = {2} := by rw [descentSet_def]; decide
  have hmaj : π.majorIndex = 3 := by rw [majorIndex_def, hdes]; decide
  have hcol : π.colorSum = 6 := by rw [colorSum_def]; decide
  have hfmaj : π.flagMajor = 18 := by rw [flagMajor_eq_mul_majorIndex_add_colorSum, hmaj, hcol]
  exact ⟨hdes, hmaj, hcol, hfmaj⟩

/-- Concrete `ColoredPerm 3 2` witness: $\pi = 2^{[2]} 1^{[1]} \in G_{3,2}$ has `majorIndex = 0`,
`colorSum = 3`, and `flagMajor = 3`, while $\tau = 2^{[1]} 1^{[2]} \in G_{3,2}$ has
`majorIndex = 1`, `colorSum = 3`, and `flagMajor = 6`. -/
private theorem flagMajor_witness_finThreeTwo :
    let π : ColoredPerm 3 2 := ⟨Equiv.swap 0 1, fun i ↦ if i = 0 then 2 else 1⟩
    let τ : ColoredPerm 3 2 := ⟨Equiv.swap 0 1, fun i ↦ if i = 0 then 1 else 2⟩
    π.majorIndex = 0 ∧ π.flagMajor = 3 ∧ τ.majorIndex = 1 ∧ τ.flagMajor = 6 := by
  intro π τ
  have hπ_maj : π.majorIndex = 0 := by rw [majorIndex_def, descentSet_def]; decide
  have hπ_col : π.colorSum = 3 := by rw [colorSum_def]; decide
  have hτ_maj : τ.majorIndex = 1 := by rw [majorIndex_def, descentSet_def]; decide
  have hτ_col : τ.colorSum = 3 := by rw [colorSum_def]; decide
  refine ⟨hπ_maj, ?_, hτ_maj, ?_⟩
  · rw [flagMajor_eq_mul_majorIndex_add_colorSum, hπ_maj, hπ_col]
  · rw [flagMajor_eq_mul_majorIndex_add_colorSum, hτ_maj, hτ_col]

end JointSymmetryAndWitnesses

end PaperLib.ColoredPerm
