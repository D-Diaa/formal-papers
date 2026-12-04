module

public import PaperLib.NumberTheory.Harmonic.LinearEulerSum

import PaperLib.NumberTheory.MultipleZeta.EulerSum

/-!
# Multiple $t$-Values, Multiple Mixed Values, and Kaneko--Tsumura Multiple $T$-Values

This module develops foundational theory for Hoffman's multiple $t$-values (MtVs), multiple $t$-star
values, multiple mixed values $\mu$, and Kaneko--Tsumura multiple $T$-values, following:
* admissibility predicate `PaperLib.MultipleTValue.IsAdmissible` for positive weight lists with
  leading entry at least $2$, together with structural characterizations and canonical index
  families $(2, \dots, 2, 1)$ and $(3, 2, \dots, 2)$;
* Hoffman's multiple $t$-values $t(s_1, \dots, s_r)$ (`PaperLib.MultipleTValue.multipleTValue`)
  and multiple $t$-star values $t^\ast(s_1, \dots, s_r)$
  (`PaperLib.MultipleTValue.multipleTValueStar`), depth-$0$ and depth-$1$ evaluations (agreeing
  with `Harmonic.oddZeta` and `riemannZeta`), unconditional summability and positivity for
  admissible indices, depth-$2$ stuffle decomposition
  $t^\ast(s_1, s_2) = t(s_1, s_2) + t(s_1 + s_2)$, bridge to `Harmonic.oddEulerSum`, and
  head-indexed series decompositions over strictly antitone bounded odd sums
  (`PaperLib.MultipleTValue.oddStrictFinSum`, `PaperLib.MultipleTValue.oddStrictSum`);
* multiple mixed values $\mu(i_k, \dots, i_1)$ (`PaperLib.MultipleTValue.multipleMixedValue`)
  and Kaneko--Tsumura multiple $T$-values $T(s) = 2^{\mathrm{len}(s)} \mu(s)$
  (`PaperLib.MultipleTValue.kanekoTsumuraT`), the canonical parity-shift equivalence
  `PaperLib.MultipleTValue.mixedIndexEquiv` onto antitone tuples, unconditional summability and
  positivity for admissible indices by comparison with `MultipleZeta.multipleZeta`, and
  head-indexed decomposition of $\mu(2, \{1\}^{N-1})$ via the Guo--Lim--Qi nested
  inverse-hyperbolic-tangent coefficients `PaperLib.MultipleTValue.artanhNestedCoeff`.

## Main declarations

- `PaperLib.MultipleTValue.IsAdmissible`, `PaperLib.MultipleTValue.isAdmissible_def`,
  `PaperLib.MultipleTValue.isAdmissible_iff`,
  `PaperLib.MultipleTValue.isAdmissible_replicate_two_append_one`,
  `PaperLib.MultipleTValue.isAdmissible_three_replicate_two`: admissible multi-indices
- `PaperLib.MultipleTValue.multipleTValue`, `PaperLib.MultipleTValue.multipleTValueStar`,
  `PaperLib.MultipleTValue.multipleTValue_singleton_eq_oddZeta`,
  `PaperLib.MultipleTValue.multipleTValue_singleton_eq_riemannZeta`,
  `PaperLib.MultipleTValue.summable_multipleTValue`,
  `PaperLib.MultipleTValue.multipleTValue_pos`,
  `PaperLib.MultipleTValue.multipleTValueStar_pair`,
  `PaperLib.MultipleTValue.oddEulerSum_eq_multipleTValue_add`:
  multiple $t$-values, multiple $t$-star values, convergence, positivity, depth-$2$ stuffle, and
  odd Euler sum identity
- `PaperLib.MultipleTValue.BoundedStrictAnti`,
  `PaperLib.MultipleTValue.boundedStrictAntiSuccEquiv`,
  `PaperLib.MultipleTValue.strictAntiSuccEquiv`, `PaperLib.MultipleTValue.oddStrictFinSum`,
  `PaperLib.MultipleTValue.oddStrictSum`, `PaperLib.MultipleTValue.multipleTValue_cons_eq_tsum`,
  `PaperLib.MultipleTValue.multipleTValue_three_replicate_two_eq_tsum`: bounded strictly antitone
  odd sums and series decomposition of $t(3, \{2\}^N)$
- `PaperLib.MultipleTValue.multipleMixedValue`, `PaperLib.MultipleTValue.kanekoTsumuraT`,
  `PaperLib.MultipleTValue.mixedIndexEquiv`,
  `PaperLib.MultipleTValue.multipleMixedValue_eq_tsum_antitone`,
  `PaperLib.MultipleTValue.summable_multipleMixedValue`,
  `PaperLib.MultipleTValue.multipleMixedValue_pos`,
  `PaperLib.MultipleTValue.artanhNestedCoeff`,
  `PaperLib.MultipleTValue.multipleMixedValue_cons_replicate_one_eq_tsum`:
  multiple mixed values, Kaneko--Tsumura $T$-values, parity-shift equivalence, and Guo--Lim--Qi
  nested decomposition

## References

- M. E. Hoffman, *An odd variant of multiple zeta values*, Commun. Number Theory Phys. **13**
  (2019), no. 3, 529--567, doi:10.4310/cntp.2019.v13.n3.a2.
- M. Kaneko and H. Tsumura, *On multiple zeta values of level two*, Tsukuba J. Math. **44**
  (2020), no. 2, 213--234, doi:10.21099/tkbjm/20204402213.
- M. E. Hoffman, *The algebra of multiple harmonic series*, J. Algebra **194** (1997), no. 2,
  477--495, doi:10.1006/jabr.1997.7127.
- J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, World
  Scientific, 2015, doi:10.1142/9634.
-/

public section

namespace PaperLib.MultipleTValue

/-! ### Admissible Multi-Indices -/

section Admissible

/-- A multi-index `s : List ℕ` is admissible if all entries satisfy `1 ≤ i` and, whenever `s` is
nonempty, its leading entry satisfies `2 ≤ s.head h`. -/
@[expose]
def IsAdmissible (s : List ℕ) : Prop :=
  (∀ i ∈ s, 1 ≤ i) ∧ ∀ h : s ≠ [], 2 ≤ s.head h

/-- Definitional equality for `PaperLib.MultipleTValue.IsAdmissible`. -/
theorem isAdmissible_def (s : List ℕ) :
    IsAdmissible s = ((∀ i ∈ s, 1 ≤ i) ∧ ∀ h : s ≠ [], 2 ≤ s.head h) :=
  rfl

/-- Characterization of `PaperLib.MultipleTValue.IsAdmissible`. -/
theorem isAdmissible_iff (s : List ℕ) :
    IsAdmissible s ↔ (∀ i ∈ s, 1 ≤ i) ∧ ∀ h : s ≠ [], 2 ≤ s.head h :=
  Iff.rfl

/-- The empty multi-index `[]` is admissible. -/
@[simp]
theorem isAdmissible_nil : IsAdmissible [] :=
  ⟨fun _ h ↦ (List.not_mem_nil h).elim, fun h ↦ (h rfl).elim⟩

/-- A singleton multi-index `[a]` is admissible if and only if `2 ≤ a`. -/
theorem isAdmissible_singleton (a : ℕ) : IsAdmissible [a] ↔ 2 ≤ a := by
  constructor
  · intro h; exact h.2 (List.cons_ne_nil a [])
  · intro ha; refine ⟨fun i hi ↦ ?_, fun _ ↦ ha⟩; rw [List.mem_singleton] at hi; omega

/-- A nonempty multi-index `a :: rest` is admissible if and only if `2 ≤ a` and every entry of
`rest` is at least `1`. -/
@[simp, grind =]
theorem isAdmissible_cons (a : ℕ) (rest : List ℕ) :
    IsAdmissible (a :: rest) ↔ 2 ≤ a ∧ ∀ i ∈ rest, 1 ≤ i := by
  constructor
  · intro h
    exact ⟨h.2 (List.cons_ne_nil a rest), fun i hi ↦ h.1 i (List.mem_cons_of_mem a hi)⟩
  · rintro ⟨ha, hrest⟩
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ha⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact hrest i hi

/-- Every entry of an admissible multi-index is at least `1`. -/
theorem isAdmissible_pos_of_mem {s : List ℕ} (hs : IsAdmissible s) {i : ℕ} (hi : i ∈ s) :
    1 ≤ i :=
  hs.1 i hi

/-- For `1 ≤ N`, the index `(2, ..., 2, 1)` with `N` copies of `2` is admissible. -/
theorem isAdmissible_replicate_two_append_one {N : ℕ} (hN : 1 ≤ N) :
    IsAdmissible (List.replicate N 2 ++ [1]) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [List.replicate_succ, List.cons_append, isAdmissible_cons]
  refine ⟨le_rfl, fun i hi ↦ ?_⟩
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hi
  rcases hi with ⟨_, rfl⟩ | rfl <;> omega

/-- For every `N : ℕ`, the index `(3, 2, ..., 2)` with `N` copies of `2` is admissible. -/
theorem isAdmissible_three_replicate_two (N : ℕ) :
    IsAdmissible (3 :: List.replicate N 2) := by
  rw [isAdmissible_cons]
  refine ⟨by decide, fun i hi ↦ ?_⟩
  rw [List.eq_of_mem_replicate hi]
  omega

/-- For every `r : ℕ`, the index `(2, 1, ..., 1)` with `r` copies of `1` is admissible. -/
theorem isAdmissible_two_cons_replicate_one (r : ℕ) :
    IsAdmissible (2 :: List.replicate r 1) := by
  rw [isAdmissible_cons]
  refine ⟨le_rfl, fun i hi ↦ ?_⟩
  rw [List.eq_of_mem_replicate hi]

end Admissible

/-! ### Hoffman's Multiple $t$-Values and Multiple $t$-Star Values -/

section HoffmanMultipleTValues

open Finset

/-- Hoffman's multiple $t$-value (MtV)
$t(s_1, \dots, s_r) = \sum_{n_1 > \cdots > n_r \ge 0}
\prod_{i=1}^r \frac{1}{(2n_i + 1)^{s_i}}.$ -/
noncomputable def multipleTValue (s : List ℕ) : ℝ :=
  ∑' n : {n : Fin s.length → ℕ // StrictAnti n},
    ∏ i : Fin s.length, 1 / ((2 * n.1 i + 1 : ℝ) ^ s[i])

/-- Explicit series definition of Hoffman's multiple $t$-value
`PaperLib.MultipleTValue.multipleTValue`. -/
theorem multipleTValue_def (s : List ℕ) :
    multipleTValue s =
      ∑' n : {n : Fin s.length → ℕ // StrictAnti n},
        ∏ i : Fin s.length, 1 / ((2 * n.1 i + 1 : ℝ) ^ s[i]) :=
  by rfl

/-- Hoffman's multiple $t$-star value (MtSV)
$t^\ast(s_1, \dots, s_r) = \sum_{n_1 \ge \cdots \ge n_r \ge 0}
\prod_{i=1}^r \frac{1}{(2n_i + 1)^{s_i}}.$ -/
noncomputable def multipleTValueStar (s : List ℕ) : ℝ :=
  ∑' n : {n : Fin s.length → ℕ // Antitone n},
    ∏ i : Fin s.length, 1 / ((2 * n.1 i + 1 : ℝ) ^ s[i])

/-- Explicit series definition of `PaperLib.MultipleTValue.multipleTValueStar`. -/
theorem multipleTValueStar_def (s : List ℕ) :
    multipleTValueStar s =
      ∑' n : {n : Fin s.length → ℕ // Antitone n},
        ∏ i : Fin s.length, 1 / ((2 * n.1 i + 1 : ℝ) ^ s[i]) :=
  by rfl

/-- The empty-depth multiple $t$-value is $t(\varnothing) = 1$. -/
@[simp, grind =]
theorem multipleTValue_nil : multipleTValue [] = 1 := by
  rw [multipleTValue_def]; dsimp only [List.length_nil]
  rw [← MultipleZeta.strictAntiFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_const, Finset.card_singleton, one_smul]

/-- The empty-depth multiple $t$-star value is $t^\ast(\varnothing) = 1$. -/
@[simp, grind =]
theorem multipleTValueStar_nil : multipleTValueStar [] = 1 := by
  rw [multipleTValueStar_def]; dsimp only [List.length_nil]
  rw [← MultipleZeta.antitoneFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_const, Finset.card_singleton, one_smul]

/-- In depth $1$, $t(s) = \sum_{n=0}^\infty \frac{1}{(2n + 1)^s}$. -/
@[simp, grind =]
theorem multipleTValue_singleton (s : ℕ) :
    multipleTValue [s] = ∑' n : ℕ, 1 / ((2 * n + 1 : ℝ) ^ s) := by
  rw [multipleTValue_def]; dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← MultipleZeta.strictAntiFinOneEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_; rw [Fin.prod_univ_one]; rfl

/-- In depth $1$, $t^\ast(s) = \sum_{n=0}^\infty \frac{1}{(2n + 1)^s}$. -/
@[simp, grind =]
theorem multipleTValueStar_singleton (s : ℕ) :
    multipleTValueStar [s] = ∑' n : ℕ, 1 / ((2 * n + 1 : ℝ) ^ s) := by
  rw [multipleTValueStar_def]; dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← MultipleZeta.antitoneFinOneEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_; rw [Fin.prod_univ_one]; rfl

/-- In depth $1$, `multipleTValueStar [s]` coincides with `multipleTValue [s]`. -/
theorem multipleTValueStar_singleton_eq_multipleTValue_singleton (s : ℕ) :
    multipleTValueStar [s] = multipleTValue [s] := by
  rw [multipleTValueStar_singleton, multipleTValue_singleton]

/-- For $s \ge 2$, the depth-$1$ multiple $t$-value $t(s)$ agrees with `Harmonic.oddZeta s`. -/
theorem multipleTValue_singleton_eq_oddZeta {s : ℕ} (hs : 2 ≤ s) :
    multipleTValue [s] = Harmonic.oddZeta s := by
  rw [multipleTValue_singleton, Harmonic.tsum_one_div_two_mul_add_one_pow_eq_oddZeta hs]

/-- For $s \ge 2$, $t(s) = (1 - 2^{-s})\,\mathrm{Re}\,\zeta(s)$. -/
theorem multipleTValue_singleton_eq_riemannZeta_re {s : ℕ} (hs : 2 ≤ s) :
    multipleTValue [s] = (1 - 1 / (2 : ℝ) ^ s) * (riemannZeta (s : ℂ)).re := by
  rw [multipleTValue_singleton_eq_oddZeta hs, Harmonic.oddZeta_def]

/-- For $s \ge 2$, $(t(s) : \mathbb{C}) = (1 - 2^{-s})\,\zeta(s)$. -/
theorem multipleTValue_singleton_eq_riemannZeta {s : ℕ} (hs : 2 ≤ s) :
    (multipleTValue [s] : ℂ) = (1 - 1 / (2 : ℂ) ^ s) * riemannZeta s := by
  rw [multipleTValue_singleton_eq_riemannZeta_re hs, Complex.ofReal_mul,
    Harmonic.coe_re_riemannZeta_nat hs]
  congr 1; push_cast; rfl

/-- For $s \ge 2$, the depth-$1$ multiple $t$-value $t(s)$ is strictly positive. -/
theorem multipleTValue_singleton_pos {s : ℕ} (hs : 2 ≤ s) : 0 < multipleTValue [s] := by
  rw [multipleTValue_singleton_eq_oddZeta hs]
  exact Harmonic.oddZeta_pos hs

/-- Every multiple $t$-value is nonnegative. -/
theorem multipleTValue_nonneg (s : List ℕ) : 0 ≤ multipleTValue s := by
  rw [multipleTValue_def]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Every multiple $t$-star value is nonnegative. -/
theorem multipleTValueStar_nonneg (s : List ℕ) : 0 ≤ multipleTValueStar s := by
  rw [multipleTValueStar_def]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- For every admissible weight list $s$, the series defining
`PaperLib.MultipleTValue.multipleTValueStar` is summable. -/
theorem summable_multipleTValueStar {s : List ℕ} (hs : IsAdmissible s) :
    Summable (fun n : {n : Fin s.length → ℕ // Antitone n} ↦
      ∏ i : Fin s.length, 1 / ((2 * n.1 i + 1 : ℝ) ^ s[i])) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (fun n ↦ ?_) (MultipleZeta.summable_multipleZetaStar hs.1 hs.2)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  have hle : (n.1 i + 1 : ℝ) ≤ 2 * n.1 i + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (n.1 i)]
  have hpos : (0 : ℝ) < (n.1 i + 1 : ℝ) ^ s[i] := by positivity
  exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by positivity) hle s[i])

/-- For every admissible weight list $s$, the series defining
`PaperLib.MultipleTValue.multipleTValue` is summable. -/
theorem summable_multipleTValue {s : List ℕ} (hs : IsAdmissible s) :
    Summable (fun n : {n : Fin s.length → ℕ // StrictAnti n} ↦
      ∏ i : Fin s.length, 1 / ((2 * n.1 i + 1 : ℝ) ^ s[i])) := by
  let g : {n : Fin s.length → ℕ // StrictAnti n} → {n : Fin s.length → ℕ // Antitone n} :=
    fun n ↦ ⟨n.1, n.2.antitone⟩
  have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact ((summable_multipleTValueStar hs).comp_injective hg).congr fun _ ↦ rfl

/-- For every admissible weight list $s$, the multiple $t$-value $t(s)$ is strictly positive. -/
theorem multipleTValue_pos {s : List ℕ} (hs : IsAdmissible s) : 0 < multipleTValue s := by
  rw [multipleTValue_def]
  let n₀ : {n : Fin s.length → ℕ // StrictAnti n} :=
    ⟨fun i ↦ s.length - 1 - i.1, fun i j hij ↦ by
      have _hi := i.isLt; have _hj := j.isLt
      change s.length - 1 - j.1 < s.length - 1 - i.1; omega⟩
  have hpos : 0 < ∏ i : Fin s.length, 1 / ((2 * n₀.1 i + 1 : ℝ) ^ s[i]) :=
    Finset.prod_pos fun i _ ↦ by positivity
  exact lt_of_lt_of_le hpos ((summable_multipleTValue hs).le_tsum n₀ fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- For every admissible weight list $s$, $t^\ast(s)$ is strictly positive. -/
theorem multipleTValueStar_pos {s : List ℕ} (hs : IsAdmissible s) :
    0 < multipleTValueStar s := by
  rw [multipleTValueStar_def]
  let n₀ : {n : Fin s.length → ℕ // Antitone n} := ⟨fun _ ↦ 0, antitone_const⟩
  have hpos : 0 < ∏ i : Fin s.length, 1 / ((2 * n₀.1 i + 1 : ℝ) ^ s[i]) :=
    Finset.prod_pos fun i _ ↦ by positivity
  exact lt_of_lt_of_le hpos ((summable_multipleTValueStar hs).le_tsum n₀ fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- For integers $s_1 \ge 2$ and $s_2 \ge 1$, the series defining the depth-$2$ multiple $t$-star
value $t^\ast(s_1, s_2)$ is summable. -/
theorem summable_multipleTValueStar_pair {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    Summable (fun n : {n : Fin 2 → ℕ // Antitone n} ↦
      ∏ i : Fin 2, 1 / ((2 * n.1 i + 1 : ℝ) ^ ([s₁, s₂] : List ℕ)[i])) :=
  summable_multipleTValueStar ((isAdmissible_cons s₁ [s₂]).mpr ⟨hs₁, by simpa using hs₂⟩)

/-- For integers $s_1 \ge 2$ and $s_2 \ge 1$, the depth-$2$ multiple $t$-star value satisfies the
harmonic stuffle relation $t^\ast(s_1, s_2) = t(s_1, s_2) + t(s_1 + s_2)$. -/
theorem multipleTValueStar_pair {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    multipleTValueStar [s₁, s₂] =
      multipleTValue [s₁, s₂] + multipleTValue [s₁ + s₂] := by
  let f : {n : Fin 2 → ℕ // Antitone n} → ℝ :=
    fun m ↦ ∏ i : Fin 2, 1 / ((2 * m.1 i + 1 : ℝ) ^ ([s₁, s₂] : List ℕ)[i])
  have hsum : Summable (fun c ↦ f (MultipleZeta.antitoneFinTwoEquiv.symm c)) :=
    MultipleZeta.antitoneFinTwoEquiv.symm.summable_iff.mpr
      (summable_multipleTValueStar_pair hs₁ hs₂)
  rw [multipleTValueStar_def]
  change (∑' m : {n : Fin 2 → ℕ // Antitone n}, f m) = _
  rw [← MultipleZeta.antitoneFinTwoEquiv.symm.tsum_eq,
    Summable.tsum_sum (f := fun c ↦ f (MultipleZeta.antitoneFinTwoEquiv.symm c))
      (hsum.comp_injective Sum.inl_injective) (hsum.comp_injective Sum.inr_injective)]
  congr 1
  rw [multipleTValue_singleton]
  refine tsum_congr fun n ↦ ?_
  dsimp only [f]
  rw [Fin.prod_univ_two]
  simp only [Fin.isValue, MultipleZeta.antitoneFinTwoEquiv_symm_inr_apply, Fin.getElem_fin,
    Fin.val_zero, List.getElem_cons_zero, one_div, Fin.val_one, List.getElem_cons_succ, pow_add,
    mul_inv_rev, mul_comm]

/-- For integers $s_1 \ge 2$ and $s_2 \ge 1$, $t^\ast(s_1, s_2) \ne t(s_1, s_2)$. -/
theorem multipleTValueStar_pair_ne_multipleTValue_pair {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    multipleTValueStar [s₁, s₂] ≠ multipleTValue [s₁, s₂] := by
  rw [multipleTValueStar_pair hs₁ hs₂]
  have hpos : 0 < multipleTValue [s₁ + s₂] := multipleTValue_singleton_pos (by omega)
  linarith

/-- For $p \ge 1$ and $q \ge 2$, the pure odd linear Euler sum `Harmonic.oddEulerSum p q` equals
`multipleTValueStar [q, p]`. -/
theorem oddEulerSum_eq_multipleTValueStar {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    Harmonic.oddEulerSum p q = multipleTValueStar [q, p] := by
  have hsum : Summable (fun z : Σ k : ℕ, MultipleZeta.BoundedAntitone 1 k ↦
      (1 / ((2 * ((((MultipleZeta.antitoneSuccEquiv 1).symm z).1 0 : ℕ) : ℝ) + 1) ^ q)) *
        (1 / ((2 * ((((MultipleZeta.antitoneSuccEquiv 1).symm z).1 1 : ℕ) : ℝ) + 1) ^ p))) := by
    refine ((MultipleZeta.antitoneSuccEquiv 1).symm.summable_iff.mpr
      (summable_multipleTValueStar_pair hq hp)).congr fun z ↦ ?_
    rw [Function.comp_apply, Fin.prod_univ_two]; dsimp
  rw [Harmonic.oddEulerSum_def, multipleTValueStar_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  have heq : (fun m : {n : Fin 2 → ℕ // Antitone n} ↦
      ∏ i : Fin 2, 1 / ((2 * m.1 i + 1 : ℝ) ^ ([q, p] : List ℕ)[i])) =
      fun m : {n : Fin 2 → ℕ // Antitone n} ↦
        (1 / ((2 * m.1 0 + 1 : ℝ) ^ q)) * (1 / ((2 * m.1 1 + 1 : ℝ) ^ p)) := by
    ext m; rw [Fin.prod_univ_two]; simp
  rw [heq, ← (MultipleZeta.antitoneSuccEquiv 1).symm.tsum_eq,
    hsum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype, ← (MultipleZeta.boundedAntitoneSuccEquiv 0 k).symm.sum_comp,
    Fintype.sum_sigma, Harmonic.oddHarmonic_natCast_eq_sum_range (k + 1) p,
    ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← (MultipleZeta.boundedAntitoneZeroEquiv j.val).symm.sum_comp]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    MultipleZeta.antitoneSuccEquiv_symm_apply_zero]
  have h1 : (((MultipleZeta.antitoneSuccEquiv 1).symm
      ⟨k, (MultipleZeta.boundedAntitoneSuccEquiv 0 k).symm
        ⟨j, (MultipleZeta.boundedAntitoneZeroEquiv j.val).symm ()⟩⟩).1 1) = j.val := by
    simpa using MultipleZeta.antitoneSuccEquiv_symm_apply_succ 1
      ⟨k, (MultipleZeta.boundedAntitoneSuccEquiv 0 k).symm
        ⟨j, (MultipleZeta.boundedAntitoneZeroEquiv j.val).symm ()⟩⟩ 0
  rw [h1, div_eq_mul_inv, one_div, one_div, mul_comm]

/-- For $p \ge 1$ and $q \ge 2$, the pure odd linear Euler sum decomposes into multiple $t$-values
as `Harmonic.oddEulerSum p q = multipleTValue [q, p] + multipleTValue [p + q]`. -/
theorem oddEulerSum_eq_multipleTValue_add {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    Harmonic.oddEulerSum p q = multipleTValue [q, p] + multipleTValue [p + q] := by
  rw [oddEulerSum_eq_multipleTValueStar hp hq, multipleTValueStar_pair hq hp, add_comm q p]

end HoffmanMultipleTValues

/-! ### Bounded Strictly Antitone Odd Sums and Head-Indexed Decompositions -/

section BoundedStrictAntiSums

open Finset

/-- Strictly antitone tuples of length `r` with entries in `Fin k`, representing strictly
decreasing tail indices `k > m_0 > ... > m_{r-1} ≥ 0`. -/
abbrev BoundedStrictAnti (r k : ℕ) : Type :=
  {m : Fin r → Fin k // StrictAnti m}

/-- Definitional equality for `PaperLib.MultipleTValue.BoundedStrictAnti`. -/
theorem boundedStrictAnti_def (r k : ℕ) :
    BoundedStrictAnti r k = {m : Fin r → Fin k // StrictAnti m} :=
  rfl

/-- `BoundedStrictAnti (r + 1) (r + 2)` has at least two distinct tuples, given by
`i ↦ r + 1 - i` and `i ↦ r - i`. -/
instance instNontrivialBoundedStrictAnti (r : ℕ) :
    Nontrivial (BoundedStrictAnti (r + 1) (r + 2)) := by
  refine ⟨⟨fun i ↦ ⟨r + 1 - i.1, by omega⟩, fun i j hij ↦ by
      have _hi := i.isLt; have _hj := j.isLt; change r + 1 - j.1 < r + 1 - i.1; omega⟩,
    ⟨fun i ↦ ⟨r - i.1, by omega⟩, fun i j hij ↦ by
      have _hi := i.isLt; have _hj := j.isLt; change r - j.1 < r - i.1; omega⟩, ?_⟩
  intro h
  have h0 := congr_arg (fun m ↦ (m.1 0).val) h
  dsimp only [Fin.val_zero, Nat.sub_zero] at h0
  omega

/-- Equivalence between `PaperLib.MultipleTValue.BoundedStrictAnti 0 k` and `Unit`. -/
@[expose]
def boundedStrictAntiZeroEquiv (k : ℕ) : BoundedStrictAnti 0 k ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

/-- Applying `PaperLib.MultipleTValue.boundedStrictAntiZeroEquiv` yields `()`. -/
@[simp, grind =]
theorem boundedStrictAntiZeroEquiv_apply (k : ℕ) (m : BoundedStrictAnti 0 k) :
    boundedStrictAntiZeroEquiv k m = () :=
  rfl

/-- Applying the inverse of `PaperLib.MultipleTValue.boundedStrictAntiZeroEquiv` at `i : Fin 0`
is `Fin.elim0`. -/
@[simp]
theorem boundedStrictAntiZeroEquiv_symm_apply (k : ℕ) (u : Unit) (i : Fin 0) :
    ((boundedStrictAntiZeroEquiv k).symm u).1 i = i.elim0 :=
  rfl

private lemma strictAnti_fin_cons {α : Type*} [Preorder α] {r : ℕ} {head : α}
    {tail : Fin r → α} (hhead : ∀ i : Fin r, tail i < head) (htail : StrictAnti tail) :
    StrictAnti (Fin.cons head tail) := by
  intro i₁ i₂
  refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
    refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact (lt_irrefl _ hi).elim
  · simp only [Fin.cons_zero, Fin.cons_succ]
    exact hhead i₂'
  · exact (not_lt_of_ge (Fin.zero_le i₁'.succ) hi).elim
  · simp only [Fin.cons_succ]
    exact htail (Fin.succ_lt_succ_iff.mp hi)

/-- Equivalence splitting a strictly antitone tuple of length `r + 1` in `Fin k` into its head
`j : Fin k` and a tail in `BoundedStrictAnti r j.val`. -/
@[expose]
def boundedStrictAntiSuccEquiv (r k : ℕ) :
    BoundedStrictAnti (r + 1) k ≃ Σ j : Fin k, BoundedStrictAnti r j.val where
  toFun m :=
    ⟨m.1 0, ⟨fun i ↦ ⟨(m.1 i.succ).val, m.2 (Fin.succ_pos i)⟩,
      fun _ _ hi ↦ m.2 (Fin.succ_lt_succ_iff.mpr hi)⟩⟩
  invFun p :=
    ⟨Fin.cons p.1 (fun i ↦ ⟨(p.2.1 i).val, Nat.lt_trans (p.2.1 i).isLt p.1.isLt⟩),
      by exact strictAnti_fin_cons (fun i ↦ (p.2.1 i).isLt) fun _ _ hi ↦ p.2.2 hi⟩
  left_inv m := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv _ := rfl

/-- The head component of `PaperLib.MultipleTValue.boundedStrictAntiSuccEquiv` at `m` is
`m.1 0`. -/
@[simp, grind =]
theorem boundedStrictAntiSuccEquiv_apply_fst (r k : ℕ) (m : BoundedStrictAnti (r + 1) k) :
    (boundedStrictAntiSuccEquiv r k m).1 = m.1 0 :=
  rfl

/-- The `i`-th tail entry of `PaperLib.MultipleTValue.boundedStrictAntiSuccEquiv` at `m` is
`m.1 i.succ`. -/
@[simp, grind =]
theorem boundedStrictAntiSuccEquiv_apply_snd_coe (r k : ℕ) (m : BoundedStrictAnti (r + 1) k)
    (i : Fin r) :
    (((boundedStrictAntiSuccEquiv r k m).2).1 i : ℕ) = (m.1 i.succ : ℕ) :=
  rfl

/-- Evaluating the inverse of `PaperLib.MultipleTValue.boundedStrictAntiSuccEquiv` at `0` yields
`p.1`. -/
@[simp, grind =]
theorem boundedStrictAntiSuccEquiv_symm_apply_zero (r k : ℕ)
    (p : Σ j : Fin k, BoundedStrictAnti r j.val) :
    ((boundedStrictAntiSuccEquiv r k).symm p).1 0 = p.1 :=
  rfl

/-- Evaluating the inverse of `PaperLib.MultipleTValue.boundedStrictAntiSuccEquiv` at `i.succ`
yields `p.2.1 i`. -/
@[simp, grind =]
theorem boundedStrictAntiSuccEquiv_symm_apply_succ (r k : ℕ)
    (p : Σ j : Fin k, BoundedStrictAnti r j.val) (i : Fin r) :
    (((boundedStrictAntiSuccEquiv r k).symm p).1 i.succ : ℕ) = (p.2.1 i : ℕ) :=
  rfl

/-- Equivalence splitting a strictly antitone sequence of length `r + 1` in `ℕ` into its head
`k : ℕ` and a tail in `BoundedStrictAnti r k`. -/
@[expose]
def strictAntiSuccEquiv (r : ℕ) :
    {n : Fin (r + 1) → ℕ // StrictAnti n} ≃ Σ k : ℕ, BoundedStrictAnti r k where
  toFun n :=
    ⟨n.1 0, ⟨fun i ↦ ⟨n.1 i.succ, n.2 (Fin.succ_pos i)⟩,
      fun _ _ hi ↦ n.2 (Fin.succ_lt_succ_iff.mpr hi)⟩⟩
  invFun p :=
    ⟨Fin.cons p.1 (fun i ↦ (p.2.1 i).val),
      by exact strictAnti_fin_cons (fun i ↦ (p.2.1 i).isLt) fun _ _ hi ↦ p.2.2 hi⟩
  left_inv n := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv _ := rfl

/-- The head component of `PaperLib.MultipleTValue.strictAntiSuccEquiv` at `n` is `n.1 0`. -/
@[simp, grind =]
theorem strictAntiSuccEquiv_apply_fst (r : ℕ) (n : {n : Fin (r + 1) → ℕ // StrictAnti n}) :
    (strictAntiSuccEquiv r n).1 = n.1 0 :=
  rfl

/-- The `i`-th tail entry of `PaperLib.MultipleTValue.strictAntiSuccEquiv` at `n` is
`n.1 i.succ`. -/
@[simp, grind =]
theorem strictAntiSuccEquiv_apply_snd_coe (r : ℕ) (n : {n : Fin (r + 1) → ℕ // StrictAnti n})
    (i : Fin r) :
    (((strictAntiSuccEquiv r n).2).1 i : ℕ) = n.1 i.succ :=
  rfl

/-- Evaluating the inverse of `PaperLib.MultipleTValue.strictAntiSuccEquiv` at `0` yields `p.1`. -/
@[simp, grind =]
theorem strictAntiSuccEquiv_symm_apply_zero (r : ℕ) (p : Σ k : ℕ, BoundedStrictAnti r k) :
    ((strictAntiSuccEquiv r).symm p).1 0 = p.1 :=
  rfl

/-- Evaluating the inverse of `PaperLib.MultipleTValue.strictAntiSuccEquiv` at `i.succ` yields
`p.2.1 i`. -/
@[simp, grind =]
theorem strictAntiSuccEquiv_symm_apply_succ (r : ℕ) (p : Σ k : ℕ, BoundedStrictAnti r k)
    (i : Fin r) :
    ((strictAntiSuccEquiv r).symm p).1 i.succ = (p.2.1 i : ℕ) :=
  rfl

/-- Nested finite odd reciprocal sum over strictly antitone tuples bounded strictly below `k`:
$\sum_{k > m_0 > \cdots > m_{r-1} \ge 0} \prod_{i=0}^{r-1} (2m_i + 1)^{-s_i}$. -/
noncomputable def oddStrictFinSum (s : List ℕ) (k : ℕ) : ℝ :=
  ∑ m : BoundedStrictAnti s.length k,
    ∏ i : Fin s.length, 1 / ((2 * (m.1 i : ℕ) + 1 : ℝ) ^ s[i])

/-- Definitional equality for `PaperLib.MultipleTValue.oddStrictFinSum`. -/
theorem oddStrictFinSum_def (s : List ℕ) (k : ℕ) :
    oddStrictFinSum s k =
      ∑ m : BoundedStrictAnti s.length k,
        ∏ i : Fin s.length, 1 / ((2 * (m.1 i : ℕ) + 1 : ℝ) ^ s[i]) :=
  by rfl

/-- For every `k : ℕ`, `oddStrictFinSum [] k = 1`. -/
@[simp, grind =]
theorem oddStrictFinSum_nil (k : ℕ) : oddStrictFinSum [] k = 1 := by
  rw [oddStrictFinSum_def]
  dsimp only [List.length_nil]
  rw [← (boundedStrictAntiZeroEquiv k).symm.sum_comp]
  simp

/-- Recursive decomposition of `PaperLib.MultipleTValue.oddStrictFinSum` on `a :: rest`:
$\sum_{j=0}^{k-1} \frac{\mathrm{oddStrictFinSum}(\mathrm{rest}, j)}{(2j + 1)^a}$. -/
theorem oddStrictFinSum_cons (a : ℕ) (rest : List ℕ) (k : ℕ) :
    oddStrictFinSum (a :: rest) k =
      ∑ j ∈ Finset.range k, oddStrictFinSum rest j / ((2 * j + 1 : ℝ) ^ a) := by
  rw [oddStrictFinSum_def]
  dsimp only [List.length_cons]
  rw [← (boundedStrictAntiSuccEquiv rest.length k).symm.sum_comp, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [oddStrictFinSum_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.prod_univ_succ, mul_comm, mul_one_div]
  refine congrArg₂ (· / ·) (Finset.prod_congr rfl fun i _ ↦ ?_) rfl
  simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
    boundedStrictAntiSuccEquiv_symm_apply_succ]

/-- `PaperLib.MultipleTValue.oddStrictFinSum` is nonnegative. -/
theorem oddStrictFinSum_nonneg (s : List ℕ) (k : ℕ) : 0 ≤ oddStrictFinSum s k := by
  rw [oddStrictFinSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Nested strictly antitone odd-square sum $G_N(k)$ from Borwein--Chamberland:
$G_0(k) = 1$ and $G_{N+1}(k) = \sum_{j=0}^{k-1} \frac{G_N(j)}{(2j + 1)^2}$. -/
noncomputable def oddStrictSum : ℕ → ℕ → ℝ
  | 0, _ => 1
  | N + 1, k => ∑ j ∈ Finset.range k, oddStrictSum N j / ((2 * j + 1 : ℝ) ^ 2)

/-- Definitional equality for `PaperLib.MultipleTValue.oddStrictSum`. -/
theorem oddStrictSum_def (N k : ℕ) :
    oddStrictSum N k =
      match N with
      | 0 => 1
      | M + 1 => ∑ j ∈ Finset.range k, oddStrictSum M j / ((2 * j + 1 : ℝ) ^ 2) := by
  cases N <;> rfl

/-- At depth $N = 0$, `oddStrictSum 0 k = 1`. -/
@[simp, grind =]
theorem oddStrictSum_zero (k : ℕ) : oddStrictSum 0 k = 1 := by rfl

/-- Recursive step for `oddStrictSum` at $N + 1$. -/
@[simp, grind =]
theorem oddStrictSum_succ (N k : ℕ) :
    oddStrictSum (N + 1) k = ∑ j ∈ Finset.range k, oddStrictSum N j / ((2 * j + 1 : ℝ) ^ 2) :=
  by rfl

/-- At `k = 0` and positive depth `N + 1`, `oddStrictSum (N + 1) 0 = 0`. -/
theorem oddStrictSum_succ_zero (N : ℕ) : oddStrictSum (N + 1) 0 = 0 := by
  simp [oddStrictSum_succ]

/-- `PaperLib.MultipleTValue.oddStrictSum` is nonnegative. -/
theorem oddStrictSum_nonneg (N k : ℕ) : 0 ≤ oddStrictSum N k := by
  induction N generalizing k with
  | zero => simp
  | succ N ih =>
    rw [oddStrictSum_succ]; exact Finset.sum_nonneg fun j _ ↦ div_nonneg (ih j) (by positivity)

/-- `oddStrictSum N k` agrees with `oddStrictFinSum (List.replicate N 2) k`. -/
theorem oddStrictSum_eq_oddStrictFinSum (N k : ℕ) :
    oddStrictSum N k = oddStrictFinSum (List.replicate N 2) k := by
  induction N generalizing k with
  | zero => simp
  | succ N ih =>
    rw [oddStrictSum_succ, List.replicate_succ, oddStrictFinSum_cons]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ih j]

private lemma tsum_sigma_of_nonneg {α : Type*} {β : α → Type*} {f : (Σ x, β x) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hβ : ∀ x, Summable (fun y ↦ f ⟨x, y⟩)) :
    (∑' z : Σ x, β x, f z) = ∑' x : α, ∑' y : β x, f ⟨x, y⟩ := by
  by_cases h : Summable f
  · exact h.tsum_sigma' hβ
  · have h' : ¬ Summable (fun x ↦ ∑' y, f ⟨x, y⟩) :=
      fun h₂ ↦ h ((summable_sigma_of_nonneg hf).mpr ⟨hβ, h₂⟩)
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

/-- Head-indexed series decomposition of `PaperLib.MultipleTValue.multipleTValue` on `a :: rest`:
$t(a, s_1, \dots, s_r) = \sum_{k=0}^\infty \frac{\mathrm{oddStrictFinSum}(s, k)}{(2k + 1)^a}$. -/
theorem multipleTValue_cons_eq_tsum (a : ℕ) (rest : List ℕ) :
    multipleTValue (a :: rest) =
      ∑' k : ℕ, oddStrictFinSum rest k / ((2 * k + 1 : ℝ) ^ a) := by
  rw [multipleTValue_def]
  dsimp only [List.length_cons]
  rw [← (strictAntiSuccEquiv rest.length).symm.tsum_eq,
    tsum_sigma_of_nonneg
      (fun z ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype, oddStrictFinSum_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.prod_univ_succ, mul_comm, mul_one_div]
  refine congrArg₂ (· / ·) (Finset.prod_congr rfl fun i _ ↦ ?_) rfl
  simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
    strictAntiSuccEquiv_symm_apply_succ]

/-- Head-indexed series decomposition of $t(3, \{2\}^N)$ via
`PaperLib.MultipleTValue.oddStrictSum`:
$t(3, \{2\}^N) = \sum_{k=0}^\infty \frac{G_N(k)}{(2k + 1)^3}$. -/
theorem multipleTValue_three_replicate_two_eq_tsum (N : ℕ) :
    multipleTValue (3 :: List.replicate N 2) =
      ∑' k : ℕ, oddStrictSum N k / ((2 * k + 1 : ℝ) ^ 3) := by
  rw [multipleTValue_cons_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [oddStrictSum_eq_oddStrictFinSum]

end BoundedStrictAntiSums

/-! ### Multiple Mixed Values and Kaneko--Tsumura Multiple $T$-Values -/

section MultipleMixedValues

open Finset

/-- Multiple mixed value
$\mu(i_k, i_{k-1}, \dots, i_1) = \sum_{n_k > \cdots > n_1 \ge 1,\; n_j \equiv j \pmod 2}
\frac{1}{n_k^{i_k} \cdots n_1^{i_1}},$
indexed by strictly antitone tuples $n : \mathrm{Fin}\,r \to \mathbb{N}$ satisfying $0 < n_i$ and
$n_i \equiv r - i \pmod 2$. -/
noncomputable def multipleMixedValue (s : List ℕ) : ℝ :=
  ∑' n : {n : Fin s.length → ℕ //
      StrictAnti n ∧ ∀ i : Fin s.length, 0 < n i ∧ n i % 2 = (s.length - i.1) % 2},
    ∏ i : Fin s.length, 1 / ((n.1 i : ℝ) ^ s[i])

/-- Explicit series definition of `PaperLib.MultipleTValue.multipleMixedValue`. -/
theorem multipleMixedValue_def (s : List ℕ) :
    multipleMixedValue s =
      ∑' n : {n : Fin s.length → ℕ //
          StrictAnti n ∧ ∀ i : Fin s.length, 0 < n i ∧ n i % 2 = (s.length - i.1) % 2},
        ∏ i : Fin s.length, 1 / ((n.1 i : ℝ) ^ s[i]) :=
  by rfl

/-- Kaneko--Tsumura multiple $T$-value
$T(i_k, i_{k-1}, \dots, i_1) = 2^k\,\mu(i_k, i_{k-1}, \dots, i_1)$. -/
noncomputable def kanekoTsumuraT (s : List ℕ) : ℝ :=
  (2 : ℝ) ^ s.length * multipleMixedValue s

/-- Explicit definition of `PaperLib.MultipleTValue.kanekoTsumuraT`. -/
theorem kanekoTsumuraT_def (s : List ℕ) :
    kanekoTsumuraT s = (2 : ℝ) ^ s.length * multipleMixedValue s :=
  by rfl

private lemma strictAnti_fin_add_le {r : ℕ} {n : Fin r → ℕ} (hn : StrictAnti n) :
    ∀ d (i j : Fin r), i.1 + d = j.1 → n j + d ≤ n i
  | 0, i, j, h => by have : i = j := Fin.ext (by omega); subst this; simp
  | d + 1, i, j, h => by
    have hj : j.1 - 1 < r := by omega
    have hprev := strictAnti_fin_add_le hn d i ⟨j.1 - 1, hj⟩ (by dsimp; omega)
    have hstep : n j + 1 ≤ n ⟨j.1 - 1, hj⟩ := hn (Fin.mk_lt_mk.mpr (by omega))
    omega

private lemma mixed_pos_le {r : ℕ} {n : Fin r → ℕ}
    (hn : StrictAnti n) (hpos : ∀ i : Fin r, 0 < n i) (i : Fin r) :
    r - i.1 ≤ n i := by
  have hr : r - 1 < r := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt) Nat.one_pos
  have h1 := strictAnti_fin_add_le hn (r - 1 - i.1) i ⟨r - 1, hr⟩ (by dsimp; omega)
  have h2 := hpos ⟨r - 1, hr⟩
  omega

/-- Canonical parity-shift equivalence between alternating-parity strictly antitone positive tuples
$n_k > \cdots > n_1 \ge 1$ ($n_j \equiv j \pmod 2$) and antitone tuples $m : \mathrm{Fin}\,r \to
\mathbb{N}$, sending $m$ to $i \mapsto 2\,m(i) + (r - i)$. -/
@[expose]
def mixedIndexEquiv (r : ℕ) :
    {n : Fin r → ℕ // StrictAnti n ∧ ∀ i : Fin r, 0 < n i ∧ n i % 2 = (r - i.1) % 2} ≃
      {m : Fin r → ℕ // Antitone m} where
  toFun n :=
    ⟨fun i ↦ (n.1 i - (r - i.1)) / 2, by
      intro i j hij
      have _hi := i.isLt; have _hj := j.isLt
      have hdiff := strictAnti_fin_add_le n.2.1 (j.1 - i.1) i j (by omega)
      have h1 := mixed_pos_le n.2.1 (fun k ↦ (n.2.2 k).1) j
      have h2 := mixed_pos_le n.2.1 (fun k ↦ (n.2.2 k).1) i
      exact Nat.div_le_div_right (by omega)⟩
  invFun m :=
    ⟨fun i ↦ 2 * m.1 i + (r - i.1), by
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · have _hi := i.isLt; have _hj := j.isLt
        have hm : m.1 j ≤ m.1 i := m.2 hij.le
        have _hij' : i.1 < j.1 := hij
        dsimp only; omega
      · have hi : i.1 < r := i.isLt
        dsimp only; exact ⟨by omega, by omega⟩⟩
  left_inv n := by
    ext i; dsimp only
    have hge := mixed_pos_le n.2.1 (fun k ↦ (n.2.2 k).1) i
    have hmod := (n.2.2 i).2
    omega
  right_inv m := by ext i; dsimp only; omega

/-- Forward action of `PaperLib.MultipleTValue.mixedIndexEquiv` on coordinate `i`. -/
@[simp, grind =]
theorem mixedIndexEquiv_apply (r : ℕ)
    (n : {n : Fin r → ℕ // StrictAnti n ∧ ∀ i : Fin r, 0 < n i ∧ n i % 2 = (r - i.1) % 2})
    (i : Fin r) :
    (mixedIndexEquiv r n).1 i = (n.1 i - (r - i.1)) / 2 :=
  rfl

/-- Inverse action of `PaperLib.MultipleTValue.mixedIndexEquiv` on coordinate `i`:
$m(i) \mapsto 2\,m(i) + (r - i)$. -/
@[simp, grind =]
theorem mixedIndexEquiv_symm_apply (r : ℕ) (m : {m : Fin r → ℕ // Antitone m}) (i : Fin r) :
    ((mixedIndexEquiv r).symm m).1 i = 2 * m.1 i + (r - i.1) :=
  rfl

/-- At empty index list, `multipleMixedValue [] = 1`. -/
@[simp, grind =]
theorem multipleMixedValue_nil : multipleMixedValue [] = 1 := by
  rw [multipleMixedValue_def]; dsimp only [List.length_nil]
  rw [← (mixedIndexEquiv 0).symm.tsum_eq,
    ← MultipleZeta.antitoneFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_const, Finset.card_singleton, one_smul]

/-- Antitone series representation of `PaperLib.MultipleTValue.multipleMixedValue`:
$\mu(s_0, \dots, s_{r-1}) = \sum_{m_0 \ge \cdots \ge m_{r-1} \ge 0}
\prod_{i=0}^{r-1} \frac{1}{(2m_i + r - i)^{s_i}}$. -/
theorem multipleMixedValue_eq_tsum_antitone (s : List ℕ) :
    multipleMixedValue s =
      ∑' m : {m : Fin s.length → ℕ // Antitone m},
        ∏ i : Fin s.length, 1 / ((2 * (m.1 i : ℝ) + ((s.length - i.1 : ℕ) : ℝ)) ^ s[i]) := by
  rw [multipleMixedValue_def, ← (mixedIndexEquiv s.length).symm.tsum_eq]
  refine tsum_congr fun m ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mixedIndexEquiv_symm_apply]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private def mixedShiftInj (r : ℕ) :
    {n : Fin r → ℕ // StrictAnti n ∧ ∀ i : Fin r, 0 < n i ∧ n i % 2 = (r - i.1) % 2} →
      {k : Fin r → ℕ // StrictAnti k} :=
  fun n ↦ ⟨fun i ↦ n.1 i - 1, fun i j hij ↦ by
    have hi : 0 < n.1 i := (n.2.2 i).1; have hj : 0 < n.1 j := (n.2.2 j).1
    have hlt : n.1 j < n.1 i := n.2.1 hij
    change n.1 j - 1 < n.1 i - 1; omega⟩

private lemma mixedShiftInj_injective (r : ℕ) : Function.Injective (mixedShiftInj r) := by
  intro n₁ n₂ h; ext i
  have hi1 : 0 < n₁.1 i := (n₁.2.2 i).1; have hi2 : 0 < n₂.1 i := (n₂.2.2 i).1
  have heq : (mixedShiftInj r n₁).1 i = (mixedShiftInj r n₂).1 i := congrArg (fun k ↦ k.1 i) h
  change n₁.1 i - 1 = n₂.1 i - 1 at heq; omega

private lemma mixedShiftInj_prod_eq (s : List ℕ)
    (n : {n : Fin s.length → ℕ //
      StrictAnti n ∧ ∀ i : Fin s.length, 0 < n i ∧ n i % 2 = (s.length - i.1) % 2}) :
    (∏ i : Fin s.length, 1 / ((n.1 i : ℝ) ^ s[i])) =
      ∏ i : Fin s.length, 1 / (((mixedShiftInj s.length n).1 i + 1 : ℝ) ^ s[i]) := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : 0 < n.1 i := (n.2.2 i).1
  have hcast : ((n.1 i - 1 : ℕ) : ℝ) + 1 = (n.1 i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi
  change 1 / ((n.1 i : ℝ) ^ s[i]) = 1 / ((((n.1 i - 1 : ℕ) : ℝ) + 1) ^ s[i])
  rw [hcast]

/-- For every admissible weight list $s$, the series defining
`PaperLib.MultipleTValue.multipleMixedValue` is summable, by injective embedding into the series
defining `MultipleZeta.multipleZeta`. -/
theorem summable_multipleMixedValue {s : List ℕ} (hs : IsAdmissible s) :
    Summable (fun n : {n : Fin s.length → ℕ //
        StrictAnti n ∧ ∀ i : Fin s.length, 0 < n i ∧ n i % 2 = (s.length - i.1) % 2} ↦
      ∏ i : Fin s.length, 1 / ((n.1 i : ℝ) ^ s[i])) := by
  refine ((MultipleZeta.summable_multipleZeta hs.1 hs.2).comp_injective
    (mixedShiftInj_injective s.length)).congr fun n ↦ (mixedShiftInj_prod_eq s n).symm

/-- Every multiple mixed value is nonnegative. -/
theorem multipleMixedValue_nonneg (s : List ℕ) : 0 ≤ multipleMixedValue s := by
  rw [multipleMixedValue_def]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- For every admissible weight list $s$, $\mu(s) \le \zeta(s)$. -/
theorem multipleMixedValue_le_multipleZeta {s : List ℕ} (hs : IsAdmissible s) :
    multipleMixedValue s ≤ MultipleZeta.multipleZeta s := by
  rw [multipleMixedValue_def, MultipleZeta.multipleZeta_def]
  simp_rw [mixedShiftInj_prod_eq s]
  have hsub := (MultipleZeta.summable_multipleZeta hs.1 hs.2).comp_injective
    (mixedShiftInj_injective s.length)
  exact hsub.tsum_le_tsum_of_inj (mixedShiftInj s.length) (mixedShiftInj_injective s.length)
    (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) (fun _ ↦ le_rfl)
    (MultipleZeta.summable_multipleZeta hs.1 hs.2)

/-- For every admissible weight list $s$, the multiple mixed value $\mu(s)$ is strictly
positive. -/
theorem multipleMixedValue_pos {s : List ℕ} (hs : IsAdmissible s) :
    0 < multipleMixedValue s := by
  rw [multipleMixedValue_def]
  let n₀ := (mixedIndexEquiv s.length).symm ⟨fun _ ↦ 0, antitone_const⟩
  have hpos : 0 < ∏ i : Fin s.length, 1 / ((n₀.1 i : ℝ) ^ s[i]) :=
    Finset.prod_pos fun i _ ↦ by have hi : 0 < n₀.1 i := (n₀.2.2 i).1; positivity
  exact lt_of_lt_of_le hpos ((summable_multipleMixedValue hs).le_tsum n₀ fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- At empty index list, `kanekoTsumuraT [] = 1`. -/
@[simp, grind =]
theorem kanekoTsumuraT_nil : kanekoTsumuraT [] = 1 := by
  rw [kanekoTsumuraT_def]; simp

/-- In depth $1$, the Kaneko--Tsumura multiple $T$-value satisfies $T(s) = 2\,\mu(s)$. -/
@[simp, grind =]
theorem kanekoTsumuraT_singleton (s : ℕ) :
    kanekoTsumuraT [s] = 2 * multipleMixedValue [s] := by
  rw [kanekoTsumuraT_def]; simp

/-- In depth $1$, `multipleMixedValue [s]` agrees with `multipleTValue [s]`. -/
theorem multipleMixedValue_singleton (s : ℕ) :
    multipleMixedValue [s] = multipleTValue [s] := by
  rw [multipleMixedValue_eq_tsum_antitone, multipleTValue_singleton]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← MultipleZeta.antitoneFinOneEquiv.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [Fin.prod_univ_one]; simp

/-- Every Kaneko--Tsumura multiple $T$-value is nonnegative. -/
theorem kanekoTsumuraT_nonneg (s : List ℕ) : 0 ≤ kanekoTsumuraT s := by
  rw [kanekoTsumuraT_def]
  exact mul_nonneg (by positivity) (multipleMixedValue_nonneg s)

/-- For every admissible weight list $s$, the Kaneko--Tsumura multiple $T$-value $T(s)$ is strictly
positive. -/
theorem kanekoTsumuraT_pos {s : List ℕ} (hs : IsAdmissible s) : 0 < kanekoTsumuraT s := by
  rw [kanekoTsumuraT_def]
  exact mul_pos (by positivity) (multipleMixedValue_pos hs)

/-- Nested coefficient appearing in the Guo--Lim--Qi Maclaurin expansion of
$\frac{\mathrm{arctanh}^N(z)}{N!}$ for $N \ge 1$: $c(0, k) = 0$, $c(1, k) = 1$, and
$c(N + 1, k) = \sum_{j=0}^k \frac{c(N, j)}{2j + N}$ for $N \ge 1$. -/
noncomputable def artanhNestedCoeff : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, k =>
    ∑ j ∈ Finset.range (k + 1), artanhNestedCoeff (n + 1) j / (2 * (j : ℝ) + (n : ℝ) + 1)

/-- Definitional equality for `PaperLib.MultipleTValue.artanhNestedCoeff`. -/
theorem artanhNestedCoeff_def (N k : ℕ) :
    artanhNestedCoeff N k =
      match N with
      | 0 => 0
      | 1 => 1
      | n + 2 =>
        ∑ j ∈ Finset.range (k + 1),
          artanhNestedCoeff (n + 1) j / (2 * (j : ℝ) + (n : ℝ) + 1) := by
  rcases N with _ | _ | n <;> rfl

/-- At $N = 0$, `artanhNestedCoeff 0 k = 0`. -/
@[simp, grind =]
theorem artanhNestedCoeff_zero (k : ℕ) : artanhNestedCoeff 0 k = 0 := by rfl

/-- At $N = 1$, `artanhNestedCoeff 1 k = 1`. -/
@[simp, grind =]
theorem artanhNestedCoeff_one (k : ℕ) : artanhNestedCoeff 1 k = 1 := by rfl

/-- Step recurrence for `artanhNestedCoeff` at $n + 2$. -/
@[simp, grind =]
theorem artanhNestedCoeff_add_two (n k : ℕ) :
    artanhNestedCoeff (n + 2) k =
      ∑ j ∈ Finset.range (k + 1), artanhNestedCoeff (n + 1) j / (2 * (j : ℝ) + (n : ℝ) + 1) :=
  by rfl

/-- For `1 ≤ N`, `artanhNestedCoeff (N + 1) k` sums `artanhNestedCoeff N j / (2 * j + N)` over
`j ≤ k`. -/
theorem artanhNestedCoeff_succ {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    artanhNestedCoeff (N + 1) k =
      ∑ j ∈ Finset.range (k + 1), artanhNestedCoeff N j / (2 * (j : ℝ) + (N : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [artanhNestedCoeff_add_two]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast; ring

/-- `PaperLib.MultipleTValue.artanhNestedCoeff` is nonnegative. -/
theorem artanhNestedCoeff_nonneg (N k : ℕ) : 0 ≤ artanhNestedCoeff N k := by
  induction N generalizing k with
  | zero => simp
  | succ N ih =>
    rcases N with _ | n
    · simp
    · rw [artanhNestedCoeff_add_two]
      exact Finset.sum_nonneg fun j _ ↦ div_nonneg (ih j) (by positivity)

/-- Closed `MultipleZeta.BoundedAntitone` sum formula for
`PaperLib.MultipleTValue.artanhNestedCoeff`: for all $r, k \in \mathbb{N}$,
$c(r + 1, k) = \sum_{k \ge m_0 \ge \cdots \ge m_{r-1} \ge 0}
\prod_{i=0}^{r-1} \frac{1}{2m_i + r - i}$. -/
theorem artanhNestedCoeff_eq_sum_boundedAntitone (r k : ℕ) :
    artanhNestedCoeff (r + 1) k =
      ∑ m : MultipleZeta.BoundedAntitone r k,
        ∏ i : Fin r, 1 / (2 * ((m.1 i : ℕ) : ℝ) + ((r - i.1 : ℕ) : ℝ)) := by
  induction r generalizing k with
  | zero =>
    rw [artanhNestedCoeff_one, ← (MultipleZeta.boundedAntitoneZeroEquiv k).symm.sum_comp]
    simp
  | succ r ih =>
    rw [artanhNestedCoeff_add_two, ← (MultipleZeta.boundedAntitoneSuccEquiv r k).symm.sum_comp,
      Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j.1, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fin.prod_univ_succ, mul_comm (1 / _), mul_one_div]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [MultipleZeta.boundedAntitoneSuccEquiv_symm_apply_succ, Fin.val_succ,
        Nat.succ_sub_succ_eq_sub]
    · simp only [MultipleZeta.boundedAntitoneSuccEquiv_symm_apply_zero, Fin.val_zero,
        Nat.sub_zero, Nat.cast_add, Nat.cast_one]
      ring

/-- Head-indexed series decomposition of `multipleMixedValue (a :: List.replicate (N - 1) 1)`
for `1 ≤ N` via `PaperLib.MultipleTValue.artanhNestedCoeff`:
$\mu(a, \{1\}^{N-1}) = \sum_{k=0}^\infty \frac{c(N, k)}{(2k + N)^a}$. -/
theorem multipleMixedValue_cons_replicate_one (a : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    multipleMixedValue (a :: List.replicate (N - 1) 1) =
      ∑' k : ℕ, artanhNestedCoeff N k / (2 * (k : ℝ) + (N : ℝ)) ^ a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel, multipleMixedValue_eq_tsum_antitone]
  let G : ℕ → ℝ := fun r' ↦
    ∑' m : {m : Fin (r' + 1) → ℕ // Antitone m},
      (1 / (2 * (m.1 0 : ℝ) + ((r' + 1 : ℕ) : ℝ)) ^ a) *
        ∏ i : Fin r', 1 / (2 * (m.1 i.succ : ℝ) + ((r' - i.1 : ℕ) : ℝ))
  have hG :
      (∑' m : {m : Fin (a :: List.replicate r 1).length → ℕ // Antitone m},
        ∏ i : Fin (a :: List.replicate r 1).length,
          1 / (2 * (m.1 i : ℝ) + (((a :: List.replicate r 1).length - i.1 : ℕ) : ℝ)) ^
            (a :: List.replicate r 1)[i]) = G (List.replicate r 1).length := by
    refine tsum_congr fun m ↦ ?_
    dsimp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.getElem_replicate,
      pow_one, Nat.succ_sub_succ_eq_sub]
  rw [hG, List.length_replicate]
  dsimp only [G]
  rw [← (MultipleZeta.antitoneSuccEquiv r).symm.tsum_eq,
    tsum_sigma_of_nonneg
      (fun z ↦ mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype, artanhNestedCoeff_eq_sum_boundedAntitone, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm, mul_one_div]
  refine congrArg₂ (· / ·) rfl ?_
  simp only [MultipleZeta.antitoneSuccEquiv_symm_apply_zero]

/-- Head-indexed series decomposition of `multipleMixedValue (2 :: List.replicate (N - 1) 1)`
matching Guo--Lim--Qi: for $N \ge 1$,
$\mu(2, \{1\}^{N-1}) = \sum_{k=0}^\infty \frac{c(N, k)}{(2k + N)^2}$. -/
theorem multipleMixedValue_cons_replicate_one_eq_tsum {N : ℕ} (hN : 1 ≤ N) :
    multipleMixedValue (2 :: List.replicate (N - 1) 1) =
      ∑' k : ℕ, artanhNestedCoeff N k / (2 * (k : ℝ) + (N : ℝ)) ^ 2 :=
  multipleMixedValue_cons_replicate_one 2 hN

end MultipleMixedValues

end PaperLib.MultipleTValue
