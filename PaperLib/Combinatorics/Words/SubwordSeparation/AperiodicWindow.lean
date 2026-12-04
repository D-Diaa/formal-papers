module

public import PaperLib.Combinatorics.Words.SubwordSeparation.Defs
public import Mathlib.Data.List.PeriodicityLemma

/-!
# Tuple Word Periodicity, Robson's Aperiodic Extension, and Sparse Subword Polynomials

This module develops periodicity on tuple words `w : Fin k → α`, proves Robson's Fine–Wilf
aperiodic one-letter extension dichotomy, deduces occurrence separation for short-period-free
factors, and establishes the first-disagreement reduction of
`PaperLib.Tuple.subwordIndicatorPoly` differences to monic constant-term polynomials whose
low-degree coefficients reduce to at most a single monomial `-X ^ d`:

1. **Tuple word periodicity and Fine–Wilf theorem**:
   `PaperLib.Tuple.HasPeriod`, equivalence with `List.HasPeriod` on `List.ofFn w`, modular index
   invariance `PaperLib.Tuple.HasPeriod.eq_of_mod_eq`, restriction to prefixes and `Fin.snoc`, and
   the Fine–Wilf periodicity lemma `PaperLib.Tuple.HasPeriod.gcd`.
2. **Robson's aperiodic extension dichotomy and sharpness**:
   for any `m : ℕ`, word `u : Fin m → α`, and distinct letters `a₀ ≠ a₁ : α`, at least one of
   `Fin.snoc u a₀` and `Fin.snoc u a₁` avoids every period `p` with `1 ≤ p ≤ (m + 1) / 2`
   (`PaperLib.Tuple.exists_snoc_not_hasPeriod_le_half`, Boolean form
   `PaperLib.Tuple.exists_bool_snoc_not_hasPeriod_le_half`), together with the concrete `k = 4`
   witness `u = ![true, false, true]` showing sharpness at period threshold `k / 2 + 1 = 3`
   (`PaperLib.Tuple.exists_fin_three_snoc_both_hasPeriod_le_three`).
3. **Occurrence separation and sparse polynomial factorization**:
   short-period avoidance of `w : Fin k → α` up to `L` forces distinct occurrences in
   `Tuple.subwordOccurrences x w` to be separated by at least `L + 1`
   (`PaperLib.Tuple.add_one_le_sub_of_mem_subwordOccurrences`), and for `2 ≤ k ≤ n` and distinct
   Boolean words `x ≠ y : Fin n → Bool` agreeing on indices `i` with `i.val + 1 < k`, choosing
   the short-period-free extension of the common `(k - 1)`-window before the first disagreement
   factors `P_{x, w}^ℂ - P_{y, w}^ℂ` on the unit circle into a polynomial `Q` of degree `≤ n`
   with `Q(0) = 1`, unit-bounded coefficients, and low-degree truncation `1 - σ X ^ d`
   (`σ ∈ {0, 1}`, `1 ≤ d < k / 2 + 1`) on degrees `< k / 2 + 1`
   (`PaperLib.Tuple.exists_subword_sparse_poly_of_prefix_eq`).

## Main declarations

* `PaperLib.Tuple.HasPeriod`, `PaperLib.Tuple.hasPeriod_def`, `PaperLib.Tuple.hasPeriod_ofFn_iff`,
  `PaperLib.Tuple.hasPeriod_zero`, `PaperLib.Tuple.hasPeriod_of_le`,
  `PaperLib.Tuple.HasPeriod.eq_of_mod_eq`, `PaperLib.Tuple.HasPeriod.of_snoc`,
  `PaperLib.Tuple.HasPeriod.comp_cast`, `PaperLib.Tuple.HasPeriod.gcd`:
  periodicity on `Fin k → α`, bridge to `List.HasPeriod`, modular constancy, and Fine–Wilf theorem.
* `PaperLib.Tuple.not_both_snoc_hasPeriod`, `PaperLib.Tuple.exists_snoc_not_hasPeriod_le_half`,
  `PaperLib.Tuple.exists_bool_snoc_not_hasPeriod_le_half`,
  `PaperLib.Tuple.exists_extension_not_hasPeriod_le_half`,
  `PaperLib.Tuple.exists_fin_three_snoc_both_hasPeriod_le_three`:
  Robson's Fine–Wilf aperiodic extension dichotomy and its sharpness at `(m + 1) / 2 + 1`.
* `PaperLib.Tuple.add_one_le_sub_of_mem_subwordOccurrences`,
  `PaperLib.Tuple.exists_subword_sparse_poly_of_prefix_eq`:
  occurrence separation from short-period avoidance and unit-circle reduction of
  `PaperLib.Tuple.subwordIndicatorPoly` differences to `(1 - σ X ^ d)`-headed polynomials.

## References

* N. J. Fine and H. S. Wilf, *Uniqueness theorems for periodic functions*,
  Proc. Amer. Math. Soc. (1965), doi:10.1090/s0002-9939-1965-0174934-9.
* J. M. Robson, *Separating strings with small automata*, Inform. Process. Lett. (1989),
  doi:10.1016/0020-0190(89)90215-9.
* J. Berstel and L. Boasson, *Partial words and a theorem of Fine and Wilf*,
  Theoret. Comput. Sci. (1999), doi:10.1016/s0304-3975(98)00255-2.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  doi:10.1017/cbo9781107326019.
* R. Tijdeman and L. Zamboni, *Fine and Wilf words for any periods*,
  Indag. Math. (2003), doi:10.1016/s0019-3577(03)90076-0.
* Z. Chase, *Separating words and trace reconstruction*, in *Proc. 53rd Annual ACM SIGACT
  Symposium on Theory of Computing (STOC 2021)*, ACM, 2021, doi:10.1145/3406325.3451118.
-/

public section

open scoped Polynomial

namespace PaperLib.Tuple

open _root_.Tuple

/-! ### Periodicity of Tuple Words and the Fine–Wilf Theorem -/

/-- A tuple word `w : Fin k → α` has period `p : ℕ` if `w i = w j` whenever `i.val + p = j.val`. -/
def HasPeriod {α : Type*} {k : ℕ} (w : Fin k → α) (p : ℕ) : Prop :=
  ∀ i j : Fin k, i.val + p = j.val → w i = w j

/-- Definitional unfolding of `PaperLib.Tuple.HasPeriod`. -/
theorem hasPeriod_def {α : Type*} {k : ℕ} (w : Fin k → α) (p : ℕ) :
    HasPeriod w p ↔ ∀ i j : Fin k, i.val + p = j.val → w i = w j :=
  Iff.rfl

/-- `List.ofFn w` has list period `p` if and only if `w` satisfies
`PaperLib.Tuple.HasPeriod w p`. -/
@[simp, grind =]
theorem hasPeriod_ofFn_iff {α : Type*} {k : ℕ} (w : Fin k → α) (p : ℕ) :
    (List.ofFn w).HasPeriod p ↔ HasPeriod w p := by
  rw [List.hasPeriod_iff_getElem?, List.length_ofFn, hasPeriod_def]
  constructor
  · intro h i j hij
    have hi : i.val < k - p := by omega
    have heq := h i.val hi
    have hi' : i.val < (List.ofFn w).length := by simp
    have hj' : i.val + p < (List.ofFn w).length := by simp [hij]
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.some.injEq,
      List.getElem_ofFn, List.getElem_ofFn] at heq
    have hj_eq : (⟨i.val + p, by omega⟩ : Fin k) = j := by
      ext
      exact hij
    simpa [hj_eq] using heq
  · intro h i hi
    have hi' : i < (List.ofFn w).length := by simp; omega
    have hj' : i + p < (List.ofFn w).length := by simp; omega
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.some.injEq,
      List.getElem_ofFn, List.getElem_ofFn]
    exact h ⟨i, by omega⟩ ⟨i + p, by omega⟩ rfl

/-- Every tuple word has period `0`. -/
@[simp]
theorem hasPeriod_zero {α : Type*} {k : ℕ} (w : Fin k → α) : HasPeriod w 0 := by
  rw [← hasPeriod_ofFn_iff]
  exact List.hasPeriod_zero _

/-- Every tuple word of length `k` has period `p` whenever `k ≤ p`. -/
theorem hasPeriod_of_le {α : Type*} {k p : ℕ} (w : Fin k → α) (hkp : k ≤ p) : HasPeriod w p := by
  intro i j hij
  omega

/-- If `w : Fin k → α` has period `p`, any two positions congruent modulo `p` carry equal letters.
-/
theorem HasPeriod.eq_of_mod_eq {α : Type*} {k p : ℕ} {w : Fin k → α} (hp : HasPeriod w p)
    {i j : Fin k} (hmod : i.val % p = j.val % p) :
    w i = w j := by
  have hper : (List.ofFn w).HasPeriod p := (hasPeriod_ofFn_iff w p).mpr hp
  have hmod_fn := List.hasPeriod_iff_forall_getElem?_mod.mp hper
  have hi := hmod_fn i.val (by simp)
  have hj := hmod_fn j.val (by simp)
  rw [hmod] at hi
  have hsome : (List.ofFn w)[i.val]? = (List.ofFn w)[j.val]? := hi.trans hj.symm
  have hi' : i.val < (List.ofFn w).length := by simp
  have hj' : j.val < (List.ofFn w).length := by simp
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.some.injEq,
    List.getElem_ofFn, List.getElem_ofFn] at hsome
  exact hsome

/-- Periodicity is preserved upon restricting `Fin.snoc u a` to its initial prefix `u`. -/
theorem HasPeriod.of_snoc {α : Type*} {m p : ℕ} {u : Fin m → α} {a : α}
    (hp : HasPeriod (Fin.snoc u a) p) :
    HasPeriod u p := by
  intro i j hij
  have h := hp i.castSucc j.castSucc (by simpa using hij)
  simpa using h

/-- Reindexing a tuple word along `Fin.cast hk` preserves `PaperLib.Tuple.HasPeriod`. -/
theorem HasPeriod.comp_cast {α : Type*} {k₁ k₂ p : ℕ} (hk : k₁ = k₂) {w : Fin k₂ → α}
    (hp : HasPeriod w p) :
    HasPeriod (w ∘ Fin.cast hk) p := by
  subst hk
  exact hp

/-- **Fine–Wilf periodicity theorem** for tuple words: if `w : Fin k → α` has periods `p` and `q`
with `p + q - Nat.gcd p q ≤ k`, then `w` also has period `Nat.gcd p q`. -/
theorem HasPeriod.gcd {α : Type*} {k p q : ℕ} {w : Fin k → α}
    (hp : HasPeriod w p) (hq : HasPeriod w q) (hlen : p + q - p.gcd q ≤ k) :
    HasPeriod w (p.gcd q) := by
  rw [← hasPeriod_ofFn_iff] at hp hq ⊢
  exact hp.gcd hq (by simpa using hlen)

/-! ### Robson's Aperiodic Extension Dichotomy and Sharpness -/

private lemma sub_mod_eq_mod_of_dvd {m p g : ℕ} (hp : p ≤ m) (hdvd : g ∣ p) :
    (m - p) % g = m % g := by
  obtain ⟨c, rfl⟩ := hdvd
  conv_rhs => rw [← Nat.sub_add_cancel hp]
  rw [Nat.add_mul_mod_self_left]

/-- Two one-letter right extensions `Fin.snoc u a₀` and `Fin.snoc u a₁` with `a₀ ≠ a₁` of a word
`u : Fin m → α` cannot simultaneously have positive periods `p₀, p₁ ≤ m` satisfying
`p₀ + p₁ ≤ m + 1`. -/
theorem not_both_snoc_hasPeriod {α : Type*} {m p₀ p₁ : ℕ} {u : Fin m → α} {a₀ a₁ : α}
    (hne : a₀ ≠ a₁) (hp₀_pos : 1 ≤ p₀) (hp₁_pos : 1 ≤ p₁)
    (hp₀_le : p₀ ≤ m) (hp₁_le : p₁ ≤ m) (hsum : p₀ + p₁ ≤ m + 1)
    (hper₀ : HasPeriod (Fin.snoc u a₀) p₀) (hper₁ : HasPeriod (Fin.snoc u a₁) p₁) :
    False := by
  let g : ℕ := p₀.gcd p₁
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left p₁ hp₀_pos
  have hu_g : HasPeriod u g :=
    (hper₀.of_snoc).gcd hper₁.of_snoc (by omega)
  let i₀ : Fin m := ⟨m - p₀, by omega⟩
  let i₁ : Fin m := ⟨m - p₁, by omega⟩
  have hmod₀ : i₀.val % g = m % g := sub_mod_eq_mod_of_dvd hp₀_le (Nat.gcd_dvd_left p₀ p₁)
  have hmod₁ : i₁.val % g = m % g := sub_mod_eq_mod_of_dvd hp₁_le (Nat.gcd_dvd_right p₀ p₁)
  have hui : u i₀ = u i₁ := hu_g.eq_of_mod_eq (hmod₀.trans hmod₁.symm)
  have ha₀ : u i₀ = a₀ := by
    have h := hper₀ i₀.castSucc (Fin.last m) (by simp [i₀]; omega)
    simpa using h
  have ha₁ : u i₁ = a₁ := by
    have h := hper₁ i₁.castSucc (Fin.last m) (by simp [i₁]; omega)
    simpa using h
  exact hne (ha₀.symm.trans (hui.trans ha₁))

/-- **Robson's aperiodic extension lemma** (two-letter form): for every `m : ℕ`, word
`u : Fin m → α`, and distinct letters `a₀ ≠ a₁ : α`, either `Fin.snoc u a₀` or `Fin.snoc u a₁`
avoids every period `p` in `1 ≤ p ≤ (m + 1) / 2`. -/
theorem exists_snoc_not_hasPeriod_le_half {α : Type*} {m : ℕ} (u : Fin m → α)
    {a₀ a₁ : α} (hne : a₀ ≠ a₁) :
    (∀ p : ℕ, 1 ≤ p → p ≤ (m + 1) / 2 → ¬ HasPeriod (Fin.snoc u a₀) p) ∨
      (∀ p : ℕ, 1 ≤ p → p ≤ (m + 1) / 2 → ¬ HasPeriod (Fin.snoc u a₁) p) := by
  by_contra! hboth
  obtain ⟨⟨p₀, hp₀_lo, hp₀_hi, hper₀⟩, ⟨p₁, hp₁_lo, hp₁_hi, hper₁⟩⟩ := hboth
  exact not_both_snoc_hasPeriod hne hp₀_lo hp₁_lo (by omega) (by omega) (by omega) hper₀ hper₁

/-- Boolean specialization of `PaperLib.Tuple.exists_snoc_not_hasPeriod_le_half`: for every
`m : ℕ` and `u : Fin m → Bool`, there exists `b : Bool` such that `Fin.snoc u b` has no period `p`
satisfying `1 ≤ p ≤ (m + 1) / 2`. -/
theorem exists_bool_snoc_not_hasPeriod_le_half {m : ℕ} (u : Fin m → Bool) :
    ∃ b : Bool, ∀ p : ℕ, 1 ≤ p → p ≤ (m + 1) / 2 → ¬ HasPeriod (Fin.snoc u b) p := by
  rcases exists_snoc_not_hasPeriod_le_half u Bool.false_ne_true with h0 | h1
  · exact ⟨false, h0⟩
  · exact ⟨true, h1⟩

/-- Length-`k` version of `PaperLib.Tuple.exists_bool_snoc_not_hasPeriod_le_half`: for `1 ≤ k`
and `u : Fin (k - 1) → Bool`, there exists `b : Bool` such that `Fin.snoc u b ∘ Fin.cast _` on
`Fin k` avoids all periods `1 ≤ p ≤ k / 2`. -/
theorem exists_extension_not_hasPeriod_le_half {k : ℕ} (hk : 1 ≤ k) (u : Fin (k - 1) → Bool) :
    ∃ b : Bool,
      ∀ p : ℕ, 1 ≤ p → p ≤ k / 2 →
        ¬ HasPeriod (Fin.snoc u b ∘ Fin.cast (by omega : k = (k - 1) + 1)) p := by
  obtain ⟨b, hb⟩ := exists_bool_snoc_not_hasPeriod_le_half u
  refine ⟨b, fun p hp₁ hp₂ hper ↦ hb p hp₁ (by omega) ?_⟩
  have hcast := hper.comp_cast (by omega : (k - 1) + 1 = k)
  simpa [Function.comp_def] using hcast

/-- Sharpness of the period bound `(m + 1) / 2` in
`PaperLib.Tuple.exists_bool_snoc_not_hasPeriod_le_half`: at `m = 3` (`k = 4`,
`(m + 1) / 2 = 2`), the word `u = ![true, false, true]` satisfies `HasPeriod (Fin.snoc u false) 2`
and `HasPeriod (Fin.snoc u true) 3`, so relaxing `(m + 1) / 2 = 2` to `3 < 4` fails. -/
theorem exists_fin_three_snoc_both_hasPeriod_le_three :
    ∃ u : Fin 3 → Bool,
      HasPeriod (Fin.snoc u false) 2 ∧ HasPeriod (Fin.snoc u true) 3 := by
  refine ⟨![true, false, true], ?_, ?_⟩
  · rw [hasPeriod_def]
    decide
  · rw [hasPeriod_def]
    decide

/-! ### Occurrence Separation and First-Disagreement Sparse Polynomial Reduction -/

/-- If `w : Fin k → α` has no period `p` in `1 ≤ p ≤ L`, then any two occurrences `i, j` of `w` in
`x : Fin n → α` with `i.val < j.val` satisfy `L + 1 ≤ j.val - i.val`. -/
theorem add_one_le_sub_of_mem_subwordOccurrences {α : Type*} [DecidableEq α] {n k L : ℕ}
    {x : Fin n → α} {w : Fin k → α}
    (haper : ∀ p : ℕ, 1 ≤ p → p ≤ L → ¬ HasPeriod w p)
    {i j : Fin (n + 1 - k)} (hi : i ∈ subwordOccurrences x w)
    (hj : j ∈ subwordOccurrences x w) (hlt : i.val < j.val) :
    L + 1 ≤ j.val - i.val := by
  by_contra! hle
  let p : ℕ := j.val - i.val
  have hp₁ : 1 ≤ p := by omega
  have hp₂ : p ≤ L := by omega
  apply haper p hp₁ hp₂
  rw [mem_subwordOccurrences] at hi hj
  intro a b hab
  have ha := congr_fun hi b
  have hb := congr_fun hj a
  simp only [subwordAt_apply] at ha hb
  have hidx : (⟨i.val + b.val, by omega⟩ : Fin n) = ⟨j.val + a.val, by omega⟩ := by
    ext
    dsimp
    omega
  rw [← ha, ← hb, hidx]

private lemma exists_shifted_sparse_poly_of_match_first {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {x₀ y₀ : Fin n → Bool} {w : Fin k → Bool}
    (haper : ∀ p : ℕ, 1 ≤ p → p ≤ k / 2 → ¬ HasPeriod w p)
    {j₀ : ℕ} (hj₀ : j₀ < n + 1 - k)
    (hpre : ∀ j : ℕ, (hj : j < j₀) →
      subwordAt x₀ k ⟨j, by omega⟩ = subwordAt y₀ k ⟨j, by omega⟩)
    (hx₀ : subwordAt x₀ k ⟨j₀, hj₀⟩ = w)
    (hy₀ : subwordAt y₀ k ⟨j₀, hj₀⟩ ≠ w) :
    ∃ (Q : ℂ[X]) (σ : ℂ) (d : ℕ),
      (σ = 0 ∨ σ = 1) ∧
      1 ≤ d ∧ d < k / 2 + 1 ∧
      Q.natDegree ≤ n ∧
      Q.coeff 0 = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < k / 2 + 1 → Q.coeff j = if j = d then -σ else 0) ∧
      (∀ j : ℕ, ‖Q.coeff j‖ ≤ 1) ∧
      (∀ θ : ℝ,
        ‖(subwordIndicatorPoly ℂ x₀ w - subwordIndicatorPoly ℂ y₀ w).eval
            (Complex.exp ((θ : ℂ) * Complex.I))‖ =
          ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖) := by
  classical
  let P : ℂ[X] := subwordIndicatorPoly ℂ x₀ w - subwordIndicatorPoly ℂ y₀ w
  let Q : ℂ[X] := ∑ r ∈ Finset.range (n + 1), Polynomial.monomial r (P.coeff (j₀ + r))
  have hP_deg : ∀ m : ℕ, n + 1 - k ≤ m → P.coeff m = 0 := by
    intro m hm
    have hnot : ¬ m < n + 1 - k := by omega
    simp [P, coeff_subwordIndicatorPoly, hnot]
  have hQ_coeff : ∀ r : ℕ, Q.coeff r = P.coeff (j₀ + r) := by
    intro r
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hr : r < n + 1
    · rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr
        simp [hbr]
      · intro hnotMem
        exact absurd (Finset.mem_range.mpr hr) hnotMem
    · rw [Finset.sum_eq_zero]
      · symm
        exact hP_deg (j₀ + r) (by omega)
      · intro b hb
        have hbr : b ≠ r := by
          have := Finset.mem_range.mp hb
          omega
        simp [hbr]
  have hP_eq : P = Polynomial.X ^ j₀ * Q := by
    ext m
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hmj : j₀ ≤ m
    · simp only [hmj, ↓reduceIte, hQ_coeff, Nat.add_sub_cancel' hmj]
    · simp only [hmj, ↓reduceIte]
      have hlt : m < j₀ := by omega
      have hm_lt : m < n + 1 - k := by omega
      simp only [P, Polynomial.coeff_sub, coeff_subwordIndicatorPoly, hm_lt, ↓reduceDIte]
      rw [hpre m hlt, sub_self]
  have hQ_deg : Q.natDegree ≤ n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
    rw [hQ_coeff]
    exact hP_deg (j₀ + r) (by omega)
  have hQ0 : Q.coeff 0 = 1 := by
    rw [hQ_coeff, add_zero]
    simp only [P, Polynomial.coeff_sub, coeff_subwordIndicatorPoly, hj₀, ↓reduceDIte, hx₀,
      ↓reduceIte, hy₀, sub_zero]
  have hQ_norm : ∀ r : ℕ, ‖Q.coeff r‖ ≤ 1 := fun r ↦ by
    rw [hQ_coeff]
    exact norm_coeff_subwordIndicatorPoly_sub_le_one x₀ y₀ w (j₀ + r)
  have hx₀_occ : (⟨j₀, hj₀⟩ : Fin (n + 1 - k)) ∈ subwordOccurrences x₀ w :=
    (mem_subwordOccurrences x₀ w ⟨j₀, hj₀⟩).mpr hx₀
  have hx₀_gap : ∀ r : ℕ, 1 ≤ r → r < k / 2 + 1 → (hr : j₀ + r < n + 1 - k) →
      subwordAt x₀ k ⟨j₀ + r, hr⟩ ≠ w := by
    intro r hr₁ hr₂ hr heq
    have hocc : (⟨j₀ + r, hr⟩ : Fin (n + 1 - k)) ∈ subwordOccurrences x₀ w :=
      (mem_subwordOccurrences x₀ w ⟨j₀ + r, hr⟩).mpr heq
    have hsep := add_one_le_sub_of_mem_subwordOccurrences haper hx₀_occ hocc (by dsimp; omega)
    dsimp at hsep
    omega
  have heval_arc : ∀ θ : ℝ,
      ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ =
        ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
    intro θ
    rw [hP_eq, Polynomial.eval_mul, ← Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.eval_monomial, one_mul, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul]
  by_cases hex_y : ∃ r : ℕ, 1 ≤ r ∧ r < k / 2 + 1 ∧ ∃ hr : j₀ + r < n + 1 - k,
      subwordAt y₀ k ⟨j₀ + r, hr⟩ = w
  · obtain ⟨d, hd₁, hd₂, hd_lt, hyd⟩ := hex_y
    have hyd_occ : (⟨j₀ + d, hd_lt⟩ : Fin (n + 1 - k)) ∈ subwordOccurrences y₀ w :=
      (mem_subwordOccurrences y₀ w ⟨j₀ + d, hd_lt⟩).mpr hyd
    refine ⟨Q, 1, d, Or.inr rfl, hd₁, hd₂, hQ_deg, hQ0, ?_, hQ_norm, heval_arc⟩
    intro r hr₁ hr₂
    rw [hQ_coeff]
    simp only [P, Polynomial.coeff_sub, coeff_subwordIndicatorPoly]
    by_cases hrd : r = d
    · subst hrd
      have hnx := hx₀_gap r hr₁ hr₂ hd_lt
      simp [hd_lt, hnx, hyd]
    · simp only [hrd, ↓reduceIte]
      by_cases hr_lt : j₀ + r < n + 1 - k
      · have hnx := hx₀_gap r hr₁ hr₂ hr_lt
        have hny : subwordAt y₀ k ⟨j₀ + r, hr_lt⟩ ≠ w := by
          intro heq
          have hocc : (⟨j₀ + r, hr_lt⟩ : Fin (n + 1 - k)) ∈ subwordOccurrences y₀ w :=
            (mem_subwordOccurrences y₀ w ⟨j₀ + r, hr_lt⟩).mpr heq
          rcases lt_or_gt_of_ne hrd with hlt | hgt
          · have hsep := add_one_le_sub_of_mem_subwordOccurrences haper hocc hyd_occ
              (by dsimp; omega)
            dsimp at hsep
            omega
          · have hsep := add_one_le_sub_of_mem_subwordOccurrences haper hyd_occ hocc
              (by dsimp; omega)
            dsimp at hsep
            omega
        simp [hr_lt, hnx, hny]
      · simp [hr_lt]
  · push Not at hex_y
    refine ⟨Q, 0, 1, Or.inl rfl, le_rfl, by omega, hQ_deg, hQ0, ?_, hQ_norm, heval_arc⟩
    intro r hr₁ hr₂
    rw [hQ_coeff]
    simp only [P, Polynomial.coeff_sub, coeff_subwordIndicatorPoly, neg_zero, ite_self]
    by_cases hr_lt : j₀ + r < n + 1 - k
    · have hnx := hx₀_gap r hr₁ hr₂ hr_lt
      have hny := hex_y r hr₁ hr₂ hr_lt
      simp [hr_lt, hnx, hny]
    · simp [hr_lt]

/-- **First-disagreement sparse polynomial reduction**: for `2 ≤ k ≤ n` and distinct Boolean words
`x ≠ y : Fin n → Bool` agreeing on all indices `i` with `i.val + 1 < k`, there exist a factor
`w : Fin k → Bool`, a polynomial `Q : ℂ[X]`, `σ : ℂ`, and `d : ℕ` such that `σ ∈ {0, 1}`,
`1 ≤ d < k / 2 + 1`, `Q.natDegree ≤ n`, `Q.coeff 0 = 1`, `Q.coeff j = if j = d then -σ else 0` for
`1 ≤ j < k / 2 + 1`, `‖Q.coeff j‖ ≤ 1` for all `j`, and
`‖(P_{x, w}^ℂ - P_{y, w}^ℂ)(exp (θ * I))‖ = ‖Q(exp (θ * I))‖` for all `θ : ℝ`. -/
theorem exists_subword_sparse_poly_of_prefix_eq {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {x y : Fin n → Bool} (hxy : x ≠ y)
    (hpref : ∀ i : Fin n, i.val + 1 < k → x i = y i) :
    ∃ (w : Fin k → Bool) (Q : ℂ[X]) (σ : ℂ) (d : ℕ),
      (σ = 0 ∨ σ = 1) ∧
      1 ≤ d ∧ d < k / 2 + 1 ∧
      Q.natDegree ≤ n ∧
      Q.coeff 0 = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < k / 2 + 1 → Q.coeff j = if j = d then -σ else 0) ∧
      (∀ j : ℕ, ‖Q.coeff j‖ ≤ 1) ∧
      (∀ θ : ℝ,
        ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval
            (Complex.exp ((θ : ℂ) * Complex.I))‖ =
          ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖) := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩ := by
    by_contra! hall
    exact hxy (funext fun i ↦ hall i.val i.isLt)
  let m₀ : ℕ := Nat.find hex
  obtain ⟨hm₀, hne_m₀⟩ := Nat.find_spec hex
  have hmin : ∀ i : ℕ, (hi : i < m₀) → x ⟨i, by omega⟩ = y ⟨i, by omega⟩ := by
    intro i hi
    have hnot := Nat.find_min hex hi
    push Not at hnot
    exact hnot (by omega)
  have hm₀_ge : k - 1 ≤ m₀ := by
    by_contra! hlt
    exact hne_m₀ (hpref ⟨m₀, hm₀⟩ (by dsimp; omega))
  let j₀ : ℕ := m₀ - (k - 1)
  have hj₀ : j₀ < n + 1 - k := by omega
  let u : Fin (k - 1) → Bool := fun r ↦ x ⟨j₀ + r.val, by omega⟩
  obtain ⟨b, hb⟩ := exists_extension_not_hasPeriod_le_half (by omega : 1 ≤ k) u
  let hk_eq : k = (k - 1) + 1 := by omega
  let w : Fin k → Bool := Fin.snoc u b ∘ Fin.cast hk_eq
  have hpre_xy : ∀ j : ℕ, (hj : j < j₀) →
      subwordAt x k ⟨j, by omega⟩ = subwordAt y k ⟨j, by omega⟩ := by
    intro j hj
    ext r
    simp only [subwordAt_apply]
    exact hmin (j + r.val) (by omega)
  have hsub_last : ∀ (z : Fin n → Bool),
      (∀ r : Fin (k - 1), z ⟨j₀ + r.val, by omega⟩ = u r) →
      (subwordAt z k ⟨j₀, hj₀⟩ = w ↔ z ⟨m₀, hm₀⟩ = b) := by
    intro z hz
    constructor
    · intro heq
      have hlast := congr_fun heq ⟨k - 1, by omega⟩
      simp only [subwordAt_apply, w, Function.comp_apply] at hlast
      have hidx : (⟨j₀ + (k - 1), by omega⟩ : Fin n) = ⟨m₀, hm₀⟩ := by
        ext
        dsimp [j₀]
        omega
      have hcast : Fin.cast hk_eq ⟨k - 1, by omega⟩ = Fin.last (k - 1) := by
        ext
        simp
      rw [hidx, hcast, Fin.snoc_last] at hlast
      exact hlast
    · intro hzb
      ext r
      simp only [subwordAt_apply, w, Function.comp_apply]
      by_cases hr : r.val < k - 1
      · have hcast : Fin.cast hk_eq r = (⟨r.val, hr⟩ : Fin (k - 1)).castSucc := by
          ext
          simp
        rw [hcast, Fin.snoc_castSucc]
        exact hz ⟨r.val, hr⟩
      · have hr_eq : r.val = k - 1 := by omega
        have hidx : (⟨j₀ + r.val, by omega⟩ : Fin n) = ⟨m₀, hm₀⟩ := by
          ext
          dsimp [j₀]
          omega
        have hcast : Fin.cast hk_eq r = Fin.last (k - 1) := by
          ext
          simp [hr_eq]
        rw [hidx, hcast, Fin.snoc_last]
        exact hzb
  have hux : ∀ r : Fin (k - 1), x ⟨j₀ + r.val, by omega⟩ = u r := fun _ ↦ rfl
  have huy : ∀ r : Fin (k - 1), y ⟨j₀ + r.val, by omega⟩ = u r := fun r ↦
    (hmin (j₀ + r.val) (by omega)).symm
  by_cases hbx : x ⟨m₀, hm₀⟩ = b
  · have hx_eq : subwordAt x k ⟨j₀, hj₀⟩ = w := (hsub_last x hux).mpr hbx
    have hy_ne : subwordAt y k ⟨j₀, hj₀⟩ ≠ w := fun heq ↦
      hne_m₀ (hbx.trans ((hsub_last y huy).mp heq).symm)
    obtain ⟨Q, σ, d, hσ, hd₁, hd₂, hdeg, hQ0, hlow, hnorm, harc⟩ :=
      exists_shifted_sparse_poly_of_match_first hk hkn hb hj₀ hpre_xy hx_eq hy_ne
    exact ⟨w, Q, σ, d, hσ, hd₁, hd₂, hdeg, hQ0, hlow, hnorm, harc⟩
  · have hby : y ⟨m₀, hm₀⟩ = b := by
      revert hne_m₀ hbx
      cases x ⟨m₀, hm₀⟩ <;> cases y ⟨m₀, hm₀⟩ <;> cases b <;> decide
    have hy_eq : subwordAt y k ⟨j₀, hj₀⟩ = w := (hsub_last y huy).mpr hby
    have hx_ne : subwordAt x k ⟨j₀, hj₀⟩ ≠ w := fun heq ↦ hbx ((hsub_last x hux).mp heq)
    have hpre_yx : ∀ j : ℕ, (hj : j < j₀) →
        subwordAt y k ⟨j, by omega⟩ = subwordAt x k ⟨j, by omega⟩ :=
      fun j hj ↦ (hpre_xy j hj).symm
    obtain ⟨Q, σ, d, hσ, hd₁, hd₂, hdeg, hQ0, hlow, hnorm, harc⟩ :=
      exists_shifted_sparse_poly_of_match_first hk hkn hb hj₀ hpre_yx hy_eq hx_ne
    refine ⟨w, Q, σ, d, hσ, hd₁, hd₂, hdeg, hQ0, hlow, hnorm, fun θ ↦ ?_⟩
    rw [← neg_sub (subwordIndicatorPoly ℂ y w), Polynomial.eval_neg, norm_neg]
    exact harc θ

end PaperLib.Tuple
