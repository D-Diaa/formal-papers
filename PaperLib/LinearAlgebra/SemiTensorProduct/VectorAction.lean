module

public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding
public import Mathlib.Order.PiLex

/-!
# Semi-Tensor Vector Actions, Cross-Dimensional Vector Space, and Matrix Stacking

This module develops the vector-level calculus of the left semi-tensor product (STP), the
cross-dimensional real pseudometric vector space `⋃_{m ≥ 1} ℝ^m`, and row/column matrix stacking
and hypermatrix unfolding conversions inside `namespace Matrix`:

1. **General `d`-mode lexicographic order isomorphism** (`Matrix.lexMultiIndexOrderIso`): upgrades
   `Matrix.lexMultiIndexEquiv` to an `OrderIso` from `Lex ((s : Fin d) → Fin (n s))` onto
   `Fin (∏ s, n s)`, specializing at `d = 2` to `Matrix.doubleIndexOrderIso`.
2. **Matrix-vector and vector-vector STP** (`Matrix.allOnesVec`, `Matrix.semiTensorVec`,
   `Matrix.semiTensorDot`): left semi-tensor action of matrices on vectors of arbitrary dimension,
   cross-dimensional dot product, bilinearity, classical reductions, commutativity, and
   unconditional mixed associativity `(A ⋉ B) ⋉ᵥ x = A ⋉ᵥ (B ⋉ᵥ x)`.
3. **Cross-dimensional vector space and pseudometric geometry** (`Matrix.SemiTensorVecSpace`,
   `Matrix.semiTensorInflate`, `Matrix.semiTensorAdd`, `Matrix.semiTensorSub`,
   `Matrix.semiTensorInner`, `Matrix.semiTensorNorm`, `Matrix.semiTensorDist`): cross-dimensional
   addition, subtraction, normalized inner product, inflation invariance, and the canonical
   `PseudoMetricSpace (Matrix.SemiTensorVecSpace ℝ)` instance.
4. **Matrix stacking and hypermatrix expression conversions** (`Matrix.deltaIdVec`,
   `Matrix.lexRowSplitEquiv`, `Matrix.lexColSplitEquiv`, `Matrix.splitPerm`): stacked identity
   vector `δ_n^I`, row/column splitting equivalences, STP factorization of `V_r(A * X)`,
   `V_c(Y * A)`, `V_r(A)`, and `V_c(A)`, and conversion formulas between `Matrix.lexRowStackEquiv`
   and arbitrary bipartition unfoldings `Matrix.lexMatricizeEquiv` via `Matrix.kroneckerPermMatrix`.
5. **Concrete `Fin 2` / `Fin 3` witnesses and sharpness checks**: coprime mixed associativity,
   nontrivial zero-distance inflation vs positive cross-dimensional distance in
   `Matrix.SemiTensorVecSpace ℝ`, `0`-dimension sharpness, and `3`-mode unfolding conversion.

## Main declarations

* `Matrix.lexMultiIndexOrderIso`, `Matrix.lexMultiIndexOrderIso_fin_two`: `d`-mode lexicographic
  order isomorphism `Lex ((s : Fin d) → Fin (n s)) ≃o Fin (∏ s, n s)`.
* `Matrix.allOnesVec`, `Matrix.semiTensorVec`, `Matrix.semiTensorDot`,
  `Matrix.semiTensorVec_eq_mulVec`, `Matrix.semiTensorDot_eq_dotProduct`,
  `Matrix.semiTensorDot_comm`, `Matrix.semiTensorVec_semiTensor`: matrix-vector STP, vector dot
  STP, reductions, symmetry, and unconditional mixed associativity.
* `Matrix.SemiTensorVecSpace`, `Matrix.semiTensorInflate`, `Matrix.semiTensorAdd`,
  `Matrix.semiTensorSub`, `Matrix.semiTensorInner`, `Matrix.semiTensorInner_inflate`,
  `Matrix.semiTensorInner_inflate_left`, `Matrix.semiTensorNorm`, `Matrix.semiTensorDist`,
  `Matrix.instPseudoMetricSpaceSemiTensorVecSpace`: cross-dimensional operations, scale-invariance
  laws, and `PseudoMetricSpace` structure on `Matrix.SemiTensorVecSpace ℝ`.
* `Matrix.deltaIdVec`, `Matrix.lexRowSplitEquiv`, `Matrix.lexColSplitEquiv`,
  `Matrix.stpColMat_lexRowMatrixEquiv_mul`, `Matrix.stpColMat_lexColMatrixEquiv_mul`,
  `Matrix.stpColMat_lexRowMatrixEquiv_eq_semiTensor`,
  `Matrix.stpColMat_lexColMatrixEquiv_eq_semiTensor`: matrix row/column stacking via `δ_n^I`.
* `Matrix.splitPerm`, `Matrix.lexMultiIndexEquiv_add`, `Matrix.lexRowStackEquiv_permuteModes`,
  `Matrix.lexMatricizeEquiv_eq_lexRowSplitEquiv_mul_kroneckerPermMatrix`,
  `Matrix.lexRowStackEquiv_eq_semiTensor_deltaIdVec_mul_kroneckerPermMatrix`,
  `Matrix.lexMatricizeEquiv_convert`: mode-bipartition permutations and hypermatrix expression
  conversions.
* `Matrix.semiTensorVec_coprime_assoc_witness`, `Matrix.semiTensorVecSpace_pseudometric_witness`,
  `Matrix.semiTensorVec_zero_dim_sharpness_witness`,
  `Matrix.lexMatricizeEquiv_convert_fin_three_witness`: non-vacuity and hypothesis-sharpness
  witnesses under standard Lean axioms.
-/

@[expose] public section

namespace Matrix

open PaperLib.Matrix (kroneckerReindex kroneckerReindex_apply
  kroneckerReindex_apply_finProdFinEquiv kroneckerReindex_zero_left kroneckerReindex_one_one
  kroneckerReindex_add_left smul_kroneckerReindex)

open scoped Kronecker InnerProductSpace

/-! ### 1. General `d`-mode lexicographic order isomorphism -/

section LexMultiIndexOrderIso

private lemma lexMultiIndexEquiv_strictMono :
    ∀ {d : ℕ} (n : Fin d → ℕ),
      StrictMono (fun x : Lex ((s : Fin d) → Fin (n s)) ↦ lexMultiIndexEquiv n (ofLex x))
  | 0, _, _, _, hxy => by
    obtain ⟨s, _, _⟩ : ∃ s : Fin 0, _ := hxy
    exact Fin.elim0 s
  | d + 1, n, x, y, hxy => by
    obtain ⟨s, h_eq, h_lt⟩ :
        ∃ s : Fin (d + 1), (∀ j, j < s → ofLex x j = ofLex y j) ∧ ofLex x s < ofLex y s := hxy
    dsimp only
    rw [lexMultiIndexEquiv_succ, lexMultiIndexEquiv_succ, Fin.lt_def, finCongr_apply,
      finCongr_apply, Fin.val_cast, Fin.val_cast, ← Fin.lt_def]
    have hmono : doubleIndexOrderIso (n 0) (∏ t : Fin d, n t.succ)
        (toLex (ofLex x 0, lexMultiIndexEquiv (fun t ↦ n t.succ) fun t ↦ ofLex x t.succ)) <
      doubleIndexOrderIso (n 0) (∏ t : Fin d, n t.succ)
        (toLex (ofLex y 0, lexMultiIndexEquiv (fun t ↦ n t.succ) fun t ↦ ofLex y t.succ)) := by
      refine (doubleIndexOrderIso (n 0) (∏ t : Fin d, n t.succ)).strictMono ?_
      rw [Prod.Lex.lt_iff]
      refine Fin.cases (fun _ h0 ↦ Or.inl h0)
        (fun u (h_eq : ∀ j, j < u.succ → _) h_lt ↦ Or.inr ?_) s h_eq h_lt
      refine ⟨h_eq 0 (Fin.succ_pos u),
        lexMultiIndexEquiv_strictMono (fun t ↦ n t.succ) (a := toLex fun t ↦ ofLex x t.succ)
          (b := toLex fun t ↦ ofLex y t.succ) ?_⟩
      change Pi.Lex (· < ·) (· < ·) (fun t : Fin d ↦ ofLex x t.succ)
        (fun t : Fin d ↦ ofLex y t.succ)
      exact ⟨u, fun j hj ↦ h_eq j.succ (Fin.succ_lt_succ_iff.mpr hj), h_lt⟩
    simpa only [doubleIndexOrderIso_apply, ofLex_toLex] using hmono

/-- Row-major `d`-mode lexicographic order isomorphism
`Lex ((s : Fin d) → Fin (n s)) ≃o Fin (∏ s, n s)` backed by `Matrix.lexMultiIndexEquiv`. -/
def lexMultiIndexOrderIso {d : ℕ} (n : Fin d → ℕ) :
    Lex ((s : Fin d) → Fin (n s)) ≃o Fin (∏ s, n s) where
  toEquiv := ofLex.trans (lexMultiIndexEquiv n)
  map_rel_iff' {x y} := by
    change lexMultiIndexEquiv n (ofLex x) ≤ lexMultiIndexEquiv n (ofLex y) ↔ x ≤ y
    refine ⟨fun hle ↦ ?_, fun hxy ↦ ?_⟩
    · by_contra hnot
      have htri := (Pi.trichotomous_lex (r := (· < ·))
        (s := fun {s : Fin d} (a b : Fin (n s)) ↦ a < b)).trichotomous (ofLex x) (ofLex y)
      have hne : x ≠ y := fun h ↦ hnot h.le
      have hnlt : ¬ x < y := fun h ↦ hnot h.le
      have hyx : y < x := by
        by_cases h1 : Pi.Lex (· < ·) (· < ·) (ofLex x) (ofLex y)
        · exact False.elim (hnlt h1)
        · by_cases h2 : Pi.Lex (· < ·) (· < ·) (ofLex y) (ofLex x)
          · exact h2
          · exact False.elim (hne (ofLex.injective (htri h1 h2)))
      exact not_lt_of_ge hle (lexMultiIndexEquiv_strictMono n hyx)
    · rcases lt_or_eq_of_le hxy with hlt | rfl
      · exact (lexMultiIndexEquiv_strictMono n hlt).le
      · exact le_rfl

/-- Definitional underlying equivalence of `Matrix.lexMultiIndexOrderIso`. -/
theorem lexMultiIndexOrderIso_def {d : ℕ} (n : Fin d → ℕ) :
    (lexMultiIndexOrderIso n).toEquiv = ofLex.trans (lexMultiIndexEquiv n) := by rfl

/-- Forward evaluation of `Matrix.lexMultiIndexOrderIso` via `Matrix.lexMultiIndexEquiv`. -/
@[simp, grind =]
theorem lexMultiIndexOrderIso_apply {d : ℕ} (n : Fin d → ℕ)
    (x : Lex ((s : Fin d) → Fin (n s))) :
    lexMultiIndexOrderIso n x = lexMultiIndexEquiv n (ofLex x) := by rfl

/-- Inverse evaluation of `Matrix.lexMultiIndexOrderIso` via
`(Matrix.lexMultiIndexEquiv n).symm`. -/
@[simp, grind =]
theorem lexMultiIndexOrderIso_symm_apply {d : ℕ} (n : Fin d → ℕ) (k : Fin (∏ s, n s)) :
    (lexMultiIndexOrderIso n).symm k = toLex ((lexMultiIndexEquiv n).symm k) := by rfl

/-- Two-mode specialization of `Matrix.lexMultiIndexOrderIso` matching
`Matrix.doubleIndexOrderIso`. -/
theorem lexMultiIndexOrderIso_fin_two (n : Fin 2 → ℕ) (x : Lex ((s : Fin 2) → Fin (n s))) :
    lexMultiIndexOrderIso n x = finCongr (Fin.prod_univ_two n).symm
      (doubleIndexOrderIso (n 0) (n 1) (toLex (ofLex x 0, ofLex x 1))) := by
  rw [lexMultiIndexOrderIso_apply, doubleIndexOrderIso_apply, ofLex_toLex,
    lexMultiIndexEquiv_fin_two]

end LexMultiIndexOrderIso

/-! ### 2. Matrix-vector STP (`semiTensorVec`) and vector-vector dot STP (`semiTensorDot`) -/

section AllOnesVec

/-- Constant all-ones vector `1_n : Fin n → R` with every entry equal to `1`. -/
def allOnesVec (n : ℕ) (R : Type*) [One R] : Fin n → R := fun _ ↦ 1

/-- Definitional expansion of `Matrix.allOnesVec`. -/
theorem allOnesVec_def (n : ℕ) (R : Type*) [One R] : allOnesVec n R = fun _ ↦ 1 := by rfl

/-- Coordinate evaluation of `Matrix.allOnesVec`. -/
@[simp, grind =]
theorem allOnesVec_apply (n : ℕ) (R : Type*) [One R] (i : Fin n) : allOnesVec n R i = 1 := by rfl

end AllOnesVec

section VecInflateHelpers

private lemma finProdFinEquiv_assoc (m n p : ℕ) (i : Fin m) (j : Fin n) (k : Fin p) :
    finCongr (Nat.mul_assoc m n p) (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
  ext; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv]; dsimp; ring

private lemma reindex_finCongr_mul {a a' b b' c c' : ℕ} {R : Type*} [Semiring R]
    (ha : a = a') (hb : b = b') (hc : c = c')
    (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin b) (Fin c) R) :
    reindex (finCongr ha) (finCongr hc) (M * N) =
      reindex (finCongr ha) (finCongr hb) M * reindex (finCongr hb) (finCongr hc) N := by
  subst ha hb hc; rfl

private lemma reindex_finCongr_comp {a a' a'' b b' b'' : ℕ} {R : Type*}
    (ha1 : a = a') (ha2 : a' = a'') (hb1 : b = b') (hb2 : b' = b'')
    (M : Matrix (Fin a) (Fin b) R) :
    reindex (finCongr ha2) (finCongr hb2) (reindex (finCongr ha1) (finCongr hb1) M) =
      reindex (finCongr (ha1.trans ha2)) (finCongr (hb1.trans hb2)) M := by
  subst ha1 ha2 hb1 hb2; rfl

private lemma reindex_finCongr_transpose {a a' b b' : ℕ} {R : Type*}
    (ha : a = a') (hb : b = b') (M : Matrix (Fin a) (Fin b) R) :
    (reindex (finCongr ha) (finCongr hb) M)ᵀ = reindex (finCongr hb) (finCongr ha) Mᵀ := by
  subst ha hb; rfl

private lemma reindex_finCongr_mulVec {a a' b b' : ℕ} {R : Type*} [Semiring R]
    (ha : a = a') (hb : b = b') (M : Matrix (Fin a) (Fin b) R) (v : Fin b → R) :
    (M *ᵥ v) ∘ (finCongr ha).symm =
      reindex (finCongr ha) (finCongr hb) M *ᵥ (v ∘ (finCongr hb).symm) := by
  subst ha hb; rfl

private lemma comp_finCongr_symm_comp {a b c : ℕ} {R : Type*}
    (h1 : a = b) (h2 : b = c) (v : Fin a → R) :
    (v ∘ (finCongr h1).symm) ∘ (finCongr h2).symm = v ∘ (finCongr (h1.trans h2)).symm := by
  subst h1 h2; rfl

private lemma reindex_kroneckerReindex_one_congr {m m' n n' a b : ℕ} {R : Type*} [Semiring R]
    (h : a = b) (hm : m * a = m') (hn : n * a = n') (hm' : m * b = m') (hn' : n * b = n')
    (A : Matrix (Fin m) (Fin n) R) :
    reindex (finCongr hm) (finCongr hn) (kroneckerReindex A (1 : Matrix (Fin a) _ R)) =
      reindex (finCongr hm') (finCongr hn') (kroneckerReindex A (1 : Matrix (Fin b) _ R)) := by
  subst h; rfl

private lemma reindex_kroneckerReindex_one_left {m m' n n' k : ℕ} {R : Type*} [Semiring R]
    (hm : m = m') (hn : n = n') (A : Matrix (Fin m) (Fin n) R) :
    kroneckerReindex (reindex (finCongr hm) (finCongr hn) A) (1 : Matrix (Fin k) (Fin k) R) =
      reindex (finCongr (by rw [hm])) (finCongr (by rw [hn]))
        (kroneckerReindex A (1 : Matrix (Fin k) _ R)) := by
  subst hm hn; rfl

private lemma reindex_kroneckerReindex_one_nested {m m' n n' a b : ℕ} {R : Type*} [Semiring R]
    (hm : m * a * b = m') (hn : n * a * b = n') (A : Matrix (Fin m) (Fin n) R) :
    reindex (finCongr hm) (finCongr hn)
      (kroneckerReindex (kroneckerReindex A (1 : Matrix (Fin a) _ R)) (1 : Matrix (Fin b) _ R)) =
      reindex (finCongr (by rw [← mul_assoc, hm])) (finCongr (by rw [← mul_assoc, hn]))
        (kroneckerReindex A (1 : Matrix (Fin (a * b)) _ R)) := by
  rw [← kroneckerReindex_one_one (m := a) (n := b), ← kroneckerReindex_assoc, reindex_finCongr_comp]

private lemma reindex_kroneckerReindex_one_unit {m m' n n' k : ℕ} {R : Type*} [Semiring R]
    (hk : k = 1) (hm : m * k = m') (hn : n * k = n') (hm' : m = m') (hn' : n = n')
    (A : Matrix (Fin m) (Fin n) R) :
    reindex (finCongr hm) (finCongr hn) (kroneckerReindex A (1 : Matrix (Fin k) _ R)) =
      reindex (finCongr hm') (finCongr hn') A := by
  subst hk hm' hn'; ext i j
  have h1 {c} (h : c * 1 = c) (u) : finProdFinEquiv.symm ((finCongr h).symm u) = (u, 0) := by
    rw [Equiv.symm_apply_eq]; ext; simp [finProdFinEquiv]
  rw [reindex_apply, submatrix_apply, kroneckerReindex_eq_submatrix_kronecker, submatrix_apply,
    kronecker_apply, h1 hm, h1 hn]; simp

private lemma vecKronecker_allOnesVec_congr {m a b k : ℕ} {R : Type*} [Mul R] [One R]
    (h : a = b) (ha : m * a = k) (hb : m * b = k) (x : Fin m → R) :
    vecKronecker x (allOnesVec a R) ∘ (finCongr ha).symm =
      vecKronecker x (allOnesVec b R) ∘ (finCongr hb).symm := by
  subst h; rfl

private lemma vecKronecker_allOnesVec_unit {m m' k : ℕ} {R : Type*} [MulOneClass R]
    (hk : k = 1) (hm : m * k = m') (hm' : m = m') (x : Fin m → R) :
    vecKronecker x (allOnesVec k R) ∘ (finCongr hm).symm = x ∘ (finCongr hm').symm := by
  subst hk hm'
  ext u
  have h1 : (finCongr hm).symm u = finProdFinEquiv (u, 0) := by
    ext; simp [finProdFinEquiv]
  dsimp only [Function.comp_apply]
  rw [h1, vecKronecker_finProdFinEquiv, allOnesVec_apply, mul_one]
  rfl

private lemma vecKronecker_allOnesVec_nested {m a b : ℕ} {R : Type*} [MulOneClass R]
    (x : Fin m → R) :
    vecKronecker (vecKronecker x (allOnesVec a R)) (allOnesVec b R) ∘
      (finCongr (Nat.mul_assoc m a b)).symm = vecKronecker x (allOnesVec (a * b) R) := by
  ext idx
  obtain ⟨⟨i, jk⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective jk
  rw [Function.comp_apply, (Equiv.symm_apply_eq _).mpr (finProdFinEquiv_assoc m a b i j l).symm,
    vecKronecker_finProdFinEquiv, vecKronecker_finProdFinEquiv, vecKronecker_finProdFinEquiv,
    allOnesVec_apply, allOnesVec_apply, allOnesVec_apply, mul_one, mul_one]

private lemma dotProduct_allOnesVec_self {k : ℕ} {R : Type*} [Semiring R] :
    allOnesVec k R ⬝ᵥ allOnesVec k R = (k : R) := by
  simp [dotProduct]

private lemma stp_vec_assoc_factors (n p q r : ℕ) :
    (Nat.lcm n p / n) * (Nat.lcm (q * (Nat.lcm n p / p)) r / (q * (Nat.lcm n p / p))) =
      Nat.lcm n (p * (Nat.lcm q r / q)) / n ∧
    (Nat.lcm n p / p) * (Nat.lcm (q * (Nat.lcm n p / p)) r / (q * (Nat.lcm n p / p))) =
      (Nat.lcm q r / q) * (Nat.lcm n (p * (Nat.lcm q r / q)) / (p * (Nat.lcm q r / q))) ∧
    Nat.lcm (q * (Nat.lcm n p / p)) r / r =
      (Nat.lcm q r / r) * (Nat.lcm n (p * (Nat.lcm q r / q)) / (p * (Nat.lcm q r / q))) := by
  have h1 : (Nat.lcm n p / n) * (Nat.lcm (q * (Nat.lcm n p / p)) r / (q * (Nat.lcm n p / p))) =
      Nat.lcm n (p * (Nat.lcm q r / q)) / n := by
    simpa only [one_mul] using semiTensor_assoc_row_eq 1 n p q r
  have h3 : Nat.lcm (q * (Nat.lcm n p / p)) r / r =
      (Nat.lcm q r / r) * (Nat.lcm n (p * (Nat.lcm q r / q)) / (p * (Nat.lcm q r / q))) := by
    simpa only [one_mul] using semiTensor_assoc_col_eq n p q r 1
  refine ⟨h1, ?_, h3⟩
  by_cases hp : p = 0; · subst hp; simp
  by_cases hq : q = 0; · subst hq; simp
  set a₁ := Nat.lcm n p / n; set b₁ := Nat.lcm n p / p
  set kL := Nat.lcm (q * b₁) r / (q * b₁)
  set c₁ := Nat.lcm q r / q; set p₁ := p * c₁
  set aR := Nat.lcm n p₁ / n; set kR := Nat.lcm n p₁ / p₁
  refine Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)) ?_
  calc
    p * q * (b₁ * kL) = q * (p * b₁) * kL := by ring
    _ = q * (n * a₁) * kL := by
      rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right n p),
        Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)]
    _ = q * (n * (a₁ * kL)) := by ring
    _ = q * (n * aR) := by rw [h1]
    _ = q * (p₁ * kR) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left n p₁),
        Nat.mul_div_cancel' (Nat.dvd_lcm_right n p₁)]
    _ = p * q * (c₁ * kR) := by dsimp [p₁]; ring

end VecInflateHelpers

section SemiTensorVecAndDot
variable {m n p q r : ℕ} {S R : Type*} [CommSemiring R]

/-- Left matrix-vector semi-tensor product `A ⋉ᵥ x := (A ⊗ₗ I_{t/n}) *ᵥ (x ⊗ₗ 1_{t/p})` where
`t = Nat.lcm n p`. -/
def semiTensorVec (A : Matrix (Fin m) (Fin n) R) (x : Fin p → R) :
    Fin (m * (Nat.lcm n p / n)) → R :=
  kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) *ᵥ
    (vecKronecker x (allOnesVec (Nat.lcm n p / p) R) ∘
      (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)).trans
        (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).symm)).symm)

/-- Scoped infix notation `A ⋉ᵥ x` for `Matrix.semiTensorVec A x`. -/
scoped infixl:70 " ⋉ᵥ " => semiTensorVec

/-- Definitional expansion of `Matrix.semiTensorVec`. -/
theorem semiTensorVec_def (A : Matrix (Fin m) (Fin n) R) (x : Fin p → R) :
    semiTensorVec A x =
      kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) *ᵥ
        (vecKronecker x (allOnesVec (Nat.lcm n p / p) R) ∘
          (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)).trans
            (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).symm)).symm) := by rfl

/-- Cross-dimensional semi-tensor dot product `(x ⊗ₗ 1_{t/m}) ⬝ᵥ (y ⊗ₗ 1_{t/n})` where
`t = Nat.lcm m n`. -/
def semiTensorDot (x : Fin m → R) (y : Fin n → R) : R :=
  vecKronecker x (allOnesVec (Nat.lcm m n / m) R) ⬝ᵥ
    (vecKronecker y (allOnesVec (Nat.lcm m n / n) R) ∘
      (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right m n)).trans
        (Nat.mul_div_cancel' (Nat.dvd_lcm_left m n)).symm)).symm)

/-- Definitional expansion of `Matrix.semiTensorDot`. -/
theorem semiTensorDot_def (x : Fin m → R) (y : Fin n → R) :
    semiTensorDot x y =
      vecKronecker x (allOnesVec (Nat.lcm m n / m) R) ⬝ᵥ
        (vecKronecker y (allOnesVec (Nat.lcm m n / n) R) ∘
          (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right m n)).trans
            (Nat.mul_div_cancel' (Nat.dvd_lcm_left m n)).symm)).symm) := by rfl

/-- Symmetric `Fin (Nat.lcm m n)` dot-product representation of `Matrix.semiTensorDot`. -/
theorem semiTensorDot_eq_dotProduct_lcm (x : Fin m → R) (y : Fin n → R) :
    semiTensorDot x y =
      (vecKronecker x (allOnesVec (Nat.lcm m n / m) R) ∘
        (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left m n))).symm) ⬝ᵥ
      (vecKronecker y (allOnesVec (Nat.lcm m n / n) R) ∘
        (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right m n))).symm) := by
  rw [semiTensorDot_def, dotProduct, dotProduct,
    ← (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left m n))).sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Function.comp_apply]

/-- Left zero annihilation of `Matrix.semiTensorVec`. -/
@[simp, grind =] theorem semiTensorVec_zero_left (x : Fin p → R) :
    semiTensorVec (0 : Matrix (Fin m) (Fin n) R) x = 0 := by
  rw [semiTensorVec_def, kroneckerReindex_zero_left, zero_mulVec]

/-- Right zero annihilation of `Matrix.semiTensorVec`. -/
@[simp, grind =] theorem semiTensorVec_zero_right (A : Matrix (Fin m) (Fin n) R) :
    semiTensorVec A (0 : Fin p → R) = 0 := by
  rw [semiTensorVec_def, vecKronecker_zero_left]; exact mulVec_zero _

/-- Left zero annihilation of `Matrix.semiTensorDot`. -/
@[simp, grind =] theorem semiTensorDot_zero_left (y : Fin n → R) :
    semiTensorDot (0 : Fin m → R) y = 0 := by
  rw [semiTensorDot_def, vecKronecker_zero_left, zero_dotProduct]

/-- Right zero annihilation of `Matrix.semiTensorDot`. -/
@[simp, grind =] theorem semiTensorDot_zero_right (x : Fin m → R) :
    semiTensorDot x (0 : Fin n → R) = 0 := by
  rw [semiTensorDot_def, vecKronecker_zero_left]; exact dotProduct_zero _

/-- Left additivity of `Matrix.semiTensorVec`. -/
theorem semiTensorVec_add_left (A₁ A₂ : Matrix (Fin m) (Fin n) R) (x : Fin p → R) :
    semiTensorVec (A₁ + A₂) x = semiTensorVec A₁ x + semiTensorVec A₂ x := by
  rw [semiTensorVec_def, semiTensorVec_def, semiTensorVec_def, kroneckerReindex_add_left,
    add_mulVec]

/-- Right additivity of `Matrix.semiTensorVec`. -/
theorem semiTensorVec_add_right (A : Matrix (Fin m) (Fin n) R) (x₁ x₂ : Fin p → R) :
    semiTensorVec A (x₁ + x₂) = semiTensorVec A x₁ + semiTensorVec A x₂ := by
  rw [semiTensorVec_def, semiTensorVec_def, semiTensorVec_def, vecKronecker_add_left]
  exact mulVec_add _ _ _

/-- Left additivity of `Matrix.semiTensorDot`. -/
theorem semiTensorDot_add_left (x₁ x₂ : Fin m → R) (y : Fin n → R) :
    semiTensorDot (x₁ + x₂) y = semiTensorDot x₁ y + semiTensorDot x₂ y := by
  rw [semiTensorDot_def, semiTensorDot_def, semiTensorDot_def, vecKronecker_add_left,
    add_dotProduct]

/-- Right additivity of `Matrix.semiTensorDot`. -/
theorem semiTensorDot_add_right (x : Fin m → R) (y₁ y₂ : Fin n → R) :
    semiTensorDot x (y₁ + y₂) = semiTensorDot x y₁ + semiTensorDot x y₂ := by
  rw [semiTensorDot_def, semiTensorDot_def, semiTensorDot_def, vecKronecker_add_left]
  exact dotProduct_add _ _ _

/-- Left scalar homogeneity of `Matrix.semiTensorVec`. -/
theorem smul_semiTensorVec [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (c : S) (A : Matrix (Fin m) (Fin n) R) (x : Fin p → R) :
    semiTensorVec (c • A) x = c • semiTensorVec A x := by
  rw [semiTensorVec_def, semiTensorVec_def, smul_kroneckerReindex, smul_mulVec]

/-- Right scalar homogeneity of `Matrix.semiTensorVec`. -/
theorem semiTensorVec_smul [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    [SMulCommClass S R R] (c : S) (A : Matrix (Fin m) (Fin n) R) (x : Fin p → R) :
    semiTensorVec A (c • x) = c • semiTensorVec A x := by
  rw [semiTensorVec_def, semiTensorVec_def, vecKronecker_smul_left]; exact mulVec_smul _ _ _

/-- Left scalar homogeneity of `Matrix.semiTensorDot`. -/
theorem semiTensorDot_smul_left [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (c : S) (x : Fin m → R) (y : Fin n → R) :
    semiTensorDot (c • x) y = c • semiTensorDot x y := by
  rw [semiTensorDot_def, semiTensorDot_def, vecKronecker_smul_left, smul_dotProduct]

/-- Right scalar homogeneity of `Matrix.semiTensorDot`. -/
theorem semiTensorDot_smul_right [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    [SMulCommClass S R R] (c : S) (x : Fin m → R) (y : Fin n → R) :
    semiTensorDot x (c • y) = c • semiTensorDot x y := by
  rw [semiTensorDot_def, semiTensorDot_def, vecKronecker_smul_left]; exact dotProduct_smul _ _ _

/-- Reduction of `Matrix.semiTensorVec` to classical `Matrix.mulVec` when `n = p ≠ 0`. -/
theorem semiTensorVec_eq_mulVec (hn : n ≠ 0) (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    semiTensorVec A x ∘
      (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hn), mul_one])).symm =
      A *ᵥ x := by
  have hk : Nat.lcm n n / n = 1 := by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hn)]
  have hn1 : n * (Nat.lcm n n / n) = n := by rw [hk, mul_one]
  rw [semiTensorVec_def,
    reindex_finCongr_mulVec
      (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hn), mul_one]) hn1,
    comp_finCongr_symm_comp,
    reindex_kroneckerReindex_one_unit hk _ _ rfl rfl A,
    vecKronecker_allOnesVec_unit hk _ rfl x]
  rfl

/-- Reduction of `Matrix.semiTensorDot` on equal dimensions `Fin n` to classical `dotProduct`. -/
@[simp, grind =]
theorem semiTensorDot_eq_dotProduct (x y : Fin n → R) : semiTensorDot x y = x ⬝ᵥ y := by
  by_cases hn : n = 0
  · subst hn; simp [semiTensorDot_def, dotProduct]
  · have hk : Nat.lcm n n / n = 1 := by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hn)]
    rw [semiTensorDot_def,
      show ((Nat.mul_div_cancel' (Nat.dvd_lcm_right n n)).trans
        (Nat.mul_div_cancel' (Nat.dvd_lcm_left n n)).symm) = rfl from rfl,
      show (vecKronecker y (allOnesVec (Nat.lcm n n / n) R) ∘ (finCongr rfl).symm) =
        vecKronecker y (allOnesVec (Nat.lcm n n / n) R) from rfl,
      dotProduct_vecKronecker, dotProduct_allOnesVec_self, hk, Nat.cast_one, mul_one]

/-- Commutativity of `Matrix.semiTensorDot` over any commutative semiring `R`. -/
theorem semiTensorDot_comm (x : Fin m → R) (y : Fin n → R) :
    semiTensorDot x y = semiTensorDot y x := by
  rw [semiTensorDot_eq_dotProduct_lcm, semiTensorDot_eq_dotProduct_lcm, dotProduct_comm,
    dotProduct, dotProduct, ← (finCongr (Nat.lcm_comm n m)).sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hy := congrFun (vecKronecker_allOnesVec_congr
    (by rw [Nat.lcm_comm] : Nat.lcm m n / n = Nat.lcm n m / n)
    ((Nat.mul_div_cancel' (Nat.dvd_lcm_right m n)).trans (Nat.lcm_comm m n))
    (Nat.mul_div_cancel' (Nat.dvd_lcm_left n m)) y) k
  have hx := congrFun (vecKronecker_allOnesVec_congr
    (by rw [Nat.lcm_comm] : Nat.lcm m n / m = Nat.lcm n m / m)
    ((Nat.mul_div_cancel' (Nat.dvd_lcm_left m n)).trans (Nat.lcm_comm m n))
    (Nat.mul_div_cancel' (Nat.dvd_lcm_right n m)) x) k
  simp only [Function.comp_apply] at hx hy ⊢
  rw [← hy, ← hx]; rfl

private lemma reindex_semiTensorVec_inflate {u v w k m' t : ℕ}
    (B : Matrix (Fin u) (Fin v) R) (x : Fin w → R)
    (hm : u * (Nat.lcm v w / v) * k = m') (ht : Nat.lcm v w * k = t) :
    vecKronecker (semiTensorVec B x) (allOnesVec k R) ∘ (finCongr hm).symm =
      reindex (finCongr (by rw [← mul_assoc, hm]))
        (finCongr (by rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_left v w), ht]))
        (kroneckerReindex B (1 : Matrix (Fin (Nat.lcm v w / v * k)) _ R)) *ᵥ
      (vecKronecker x (allOnesVec (Nat.lcm v w / w * k) R) ∘
        (finCongr (by
          rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_right v w), ht])).symm) := by
  have h1 : vecKronecker (semiTensorVec B x) (allOnesVec k R) =
      kroneckerReindex (kroneckerReindex B (1 : Matrix (Fin (Nat.lcm v w / v)) _ R))
        (1 : Matrix (Fin k) _ R) *ᵥ
      vecKronecker (vecKronecker x (allOnesVec (Nat.lcm v w / w) R) ∘
        (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right v w)).trans
          (Nat.mul_div_cancel' (Nat.dvd_lcm_left v w)).symm)).symm) (allOnesVec k R) := by
    rw [semiTensorVec_def, kroneckerReindex_mulVec_vecKronecker, one_mulVec]
  have hv : ∀ {a b : ℕ} (hab : a = b) (z : Fin a → R),
      vecKronecker (z ∘ (finCongr hab).symm) (allOnesVec k R) =
        vecKronecker z (allOnesVec k R) ∘ (finCongr (congrArg (· * k) hab)).symm := by
    intro a b hab z; subst hab; rfl
  rw [h1, hv, reindex_finCongr_mulVec hm
      ((congrArg (· * k) (Nat.mul_div_cancel' (Nat.dvd_lcm_left v w))).trans ht),
    reindex_kroneckerReindex_one_nested, comp_finCongr_symm_comp,
    ← vecKronecker_allOnesVec_nested x, comp_finCongr_symm_comp]

/-- Unconditional mixed associativity `(A ⋉ B) ⋉ᵥ x = A ⋉ᵥ (B ⋉ᵥ x)` up to
`finCongr (Matrix.semiTensor_assoc_row_eq m n p q r)` for all dimensions `m, n, p, q, r : ℕ`. -/
theorem semiTensorVec_semiTensor (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (x : Fin r → R) :
    semiTensorVec (semiTensor A B) x ∘ (finCongr (semiTensor_assoc_row_eq m n p q r)).symm =
      semiTensorVec A (semiTensorVec B x) := by
  obtain ⟨hA_fac, hB_fac, hC_fac⟩ := stp_vec_assoc_factors n p q r
  set q₁ := q * (Nat.lcm n p / p); set p₁ := p * (Nat.lcm q r / q)
  set kL := Nat.lcm q₁ r / q₁; set kR := Nat.lcm n p₁ / p₁
  have ht1 : Nat.lcm n p * kL = Nat.lcm n p₁ := by
    rw [← Nat.mul_div_cancel' (Nat.dvd_lcm_left n p), mul_assoc, hA_fac,
      Nat.mul_div_cancel' (Nat.dvd_lcm_left n p₁)]
  have ht2 : Nat.lcm q r * kR = Nat.lcm q₁ r := by
    rw [← Nat.mul_div_cancel' (Nat.dvd_lcm_left q r), mul_assoc, ← hB_fac, ← mul_assoc,
      Nat.mul_div_cancel' (Nat.dvd_lcm_left q₁ r)]
  have hAB_mul : semiTensor A B =
      reindex (finCongr rfl) (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)))
        (kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n)) _ R)) *
      reindex (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p))) (finCongr rfl)
        (kroneckerReindex B (1 : Matrix (Fin (Nat.lcm n p / p)) _ R)) := by
    change reindex (finCongr rfl) (finCongr rfl) (semiTensor A B) = _
    rw [semiTensor_def, reindex_finCongr_mul rfl (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)) rfl]
    rfl
  have hAB_one : reindex (finCongr (semiTensor_assoc_row_eq m n p q r))
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left q₁ r)))
      (kroneckerReindex (semiTensor A B) (1 : Matrix (Fin kL) _ R)) =
      reindex (finCongr (by rw [← mul_assoc, semiTensor_assoc_row_eq]))
        (finCongr (by rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_left n p), ht1]))
        (kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n * kL)) _ R)) *
      reindex (finCongr (by rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_right n p), ht1]))
        (finCongr (by rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_left q₁ r)]))
        (kroneckerReindex B (1 : Matrix (Fin (Nat.lcm n p / p * kL)) _ R)) := by
    rw [show kroneckerReindex (semiTensor A B) (1 : Matrix (Fin kL) _ R) = _ * _ by
        rw [hAB_mul, ← kroneckerReindex_one_mul],
      reindex_finCongr_mul (semiTensor_assoc_row_eq m n p q r) ht1
        (Nat.mul_div_cancel' (Nat.dvd_lcm_left q₁ r)),
      reindex_kroneckerReindex_one_left, reindex_kroneckerReindex_one_left,
      reindex_finCongr_comp, reindex_finCongr_comp,
      reindex_kroneckerReindex_one_nested, reindex_kroneckerReindex_one_nested]
  have hR_def : semiTensorVec A (semiTensorVec B x) =
      reindex (finCongr rfl) (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p₁)))
        (kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p₁ / n)) _ R)) *ᵥ
      (vecKronecker (semiTensorVec B x) (allOnesVec kR R) ∘
        (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p₁))).symm) := by
    have h0 := reindex_finCongr_mulVec (rfl : m * (Nat.lcm n p₁ / n) = m * (Nat.lcm n p₁ / n))
      (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p₁))
      (kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p₁ / n)) _ R))
      (vecKronecker (semiTensorVec B x) (allOnesVec kR R) ∘
        (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right n p₁)).trans
          (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p₁)).symm)).symm)
    rw [comp_finCongr_symm_comp] at h0
    exact h0
  rw [semiTensorVec_def,
    reindex_finCongr_mulVec (semiTensor_assoc_row_eq m n p q r)
      (Nat.mul_div_cancel' (Nat.dvd_lcm_left q₁ r)),
    comp_finCongr_symm_comp, hAB_one, ← mulVec_mulVec, hR_def,
    reindex_semiTensorVec_inflate B x (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p₁)) ht2]
  exact congrArg₂ (· *ᵥ ·) (reindex_kroneckerReindex_one_congr hA_fac _ _ rfl _ A)
    (congrArg₂ (· *ᵥ ·) (reindex_kroneckerReindex_one_congr hB_fac _ _ _ _ B)
      (vecKronecker_allOnesVec_congr hC_fac _ _ x))

end SemiTensorVecAndDot

section SemiTensorDotRing
variable {m n : ℕ} {R : Type*} [CommRing R]

/-- Left negation linearity of `Matrix.semiTensorDot`. -/
@[simp, grind =] theorem semiTensorDot_neg_left (x : Fin m → R) (y : Fin n → R) :
    semiTensorDot (-x) y = -semiTensorDot x y := by simpa using semiTensorDot_smul_left (-1 : R) x y

/-- Right negation linearity of `Matrix.semiTensorDot`. -/
@[simp, grind =] theorem semiTensorDot_neg_right (x : Fin m → R) (y : Fin n → R) :
    semiTensorDot x (-y) = -semiTensorDot x y := by
  simpa using semiTensorDot_smul_right (-1 : R) x y

/-- Left subtraction linearity of `Matrix.semiTensorDot`. -/
theorem semiTensorDot_sub_left (x₁ x₂ : Fin m → R) (y : Fin n → R) :
    semiTensorDot (x₁ - x₂) y = semiTensorDot x₁ y - semiTensorDot x₂ y := by
  rw [sub_eq_add_neg, semiTensorDot_add_left, semiTensorDot_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `Matrix.semiTensorDot`. -/
theorem semiTensorDot_sub_right (x : Fin m → R) (y₁ y₂ : Fin n → R) :
    semiTensorDot x (y₁ - y₂) = semiTensorDot x y₁ - semiTensorDot x y₂ := by
  rw [sub_eq_add_neg, semiTensorDot_add_right, semiTensorDot_neg_right, sub_eq_add_neg]

end SemiTensorDotRing

/-! ### 3. Cross-dimensional real vector space and pseudometric geometry -/

section SemiTensorVecSpace

/-- Cross-dimensional finite-vector carrier `⋃_{m ≥ 1} R^m`, pairing a positive dimension `dim > 0`
with a coordinate vector `vec : Fin dim → R`. -/
@[ext]
structure SemiTensorVecSpace (R : Type*) where
  /-- Underlying positive dimension `m ≥ 1`. -/
  dim : ℕ
  /-- Strict positivity `0 < dim` ensuring `0 < Nat.lcm x.dim y.dim`. -/
  dim_pos : 0 < dim
  /-- Coordinate vector in `Fin dim → R`. -/
  vec : Fin dim → R

/-- Inflation of `x : SemiTensorVecSpace R` by a positive factor `k > 0` via
`vecKronecker x.vec (allOnesVec k R) : Fin (x.dim * k) → R`. -/
def semiTensorInflate {R : Type*} [Mul R] [One R] (x : SemiTensorVecSpace R) (k : ℕ)
    (hk : 0 < k) : SemiTensorVecSpace R where
  dim := x.dim * k
  dim_pos := by exact Nat.mul_pos x.dim_pos hk
  vec := vecKronecker x.vec (allOnesVec k R)

/-- Definitional expansion of `Matrix.semiTensorInflate`. -/
theorem semiTensorInflate_def {R : Type*} [Mul R] [One R] (x : SemiTensorVecSpace R) (k : ℕ)
    (hk : 0 < k) :
    semiTensorInflate x k hk =
      ⟨x.dim * k, Nat.mul_pos x.dim_pos hk, vecKronecker x.vec (allOnesVec k R)⟩ := by rfl

/-- Dimension of `Matrix.semiTensorInflate x k hk`. -/
@[simp, grind =] theorem semiTensorInflate_dim {R : Type*} [Mul R] [One R]
    (x : SemiTensorVecSpace R) (k : ℕ) (hk : 0 < k) :
    (semiTensorInflate x k hk).dim = x.dim * k := by rfl

/-- Underlying vector of `Matrix.semiTensorInflate x k hk`. -/
@[simp, grind =] theorem semiTensorInflate_vec {R : Type*} [Mul R] [One R]
    (x : SemiTensorVecSpace R) (k : ℕ) (hk : 0 < k) :
    (semiTensorInflate x k hk).vec = vecKronecker x.vec (allOnesVec k R) := by rfl

/-- Cross-dimensional addition `x ≍+ y` on `Matrix.SemiTensorVecSpace R`, inflating both vectors to
`Fin (Nat.lcm x.dim y.dim)`. -/
def semiTensorAdd {R : Type*} [Add R] [Mul R] [One R]
    (x y : SemiTensorVecSpace R) : SemiTensorVecSpace R where
  dim := Nat.lcm x.dim y.dim
  dim_pos := by exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero x.dim_pos.ne' y.dim_pos.ne')
  vec := (vecKronecker x.vec (allOnesVec (Nat.lcm x.dim y.dim / x.dim) R) ∘
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim))).symm) +
    (vecKronecker y.vec (allOnesVec (Nat.lcm x.dim y.dim / y.dim) R) ∘
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim))).symm)

/-- Scoped infix notation `x ≍+ y` for `Matrix.semiTensorAdd x y`. -/
scoped infixl:65 " ≍+ " => semiTensorAdd

/-- Definitional expansion of `Matrix.semiTensorAdd`. -/
theorem semiTensorAdd_def {R : Type*} [Add R] [Mul R] [One R] (x y : SemiTensorVecSpace R) :
    semiTensorAdd x y =
      ⟨Nat.lcm x.dim y.dim, Nat.pos_of_ne_zero (Nat.lcm_ne_zero x.dim_pos.ne' y.dim_pos.ne'),
        (vecKronecker x.vec (allOnesVec (Nat.lcm x.dim y.dim / x.dim) R) ∘
            (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim))).symm) +
          (vecKronecker y.vec (allOnesVec (Nat.lcm x.dim y.dim / y.dim) R) ∘
            (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim))).symm)⟩ := by rfl

/-- Dimension of `Matrix.semiTensorAdd x y`. -/
@[simp, grind =] theorem semiTensorAdd_dim {R : Type*} [Add R] [Mul R] [One R]
    (x y : SemiTensorVecSpace R) : (semiTensorAdd x y).dim = Nat.lcm x.dim y.dim := by rfl

/-- Coordinate evaluation of `(Matrix.semiTensorAdd x y).vec`. -/
@[simp, grind =] theorem semiTensorAdd_vec_apply {R : Type*} [Add R] [Mul R] [One R]
    (x y : SemiTensorVecSpace R) (k : Fin (Nat.lcm x.dim y.dim)) :
    (semiTensorAdd x y).vec k =
      vecKronecker x.vec (allOnesVec (Nat.lcm x.dim y.dim / x.dim) R)
        ((finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim))).symm k) +
      vecKronecker y.vec (allOnesVec (Nat.lcm x.dim y.dim / y.dim) R)
        ((finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim))).symm k) := by rfl

/-- Cross-dimensional subtraction `x ≍- y` on `Matrix.SemiTensorVecSpace R`, inflating both vectors
to `Fin (Nat.lcm x.dim y.dim)`. -/
def semiTensorSub {R : Type*} [Sub R] [Mul R] [One R]
    (x y : SemiTensorVecSpace R) : SemiTensorVecSpace R where
  dim := Nat.lcm x.dim y.dim
  dim_pos := by exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero x.dim_pos.ne' y.dim_pos.ne')
  vec := (vecKronecker x.vec (allOnesVec (Nat.lcm x.dim y.dim / x.dim) R) ∘
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim))).symm) -
    (vecKronecker y.vec (allOnesVec (Nat.lcm x.dim y.dim / y.dim) R) ∘
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim))).symm)

/-- Scoped infix notation `x ≍- y` for `Matrix.semiTensorSub x y`. -/
scoped infixl:65 " ≍- " => semiTensorSub

/-- Definitional expansion of `Matrix.semiTensorSub`. -/
theorem semiTensorSub_def {R : Type*} [Sub R] [Mul R] [One R] (x y : SemiTensorVecSpace R) :
    semiTensorSub x y =
      ⟨Nat.lcm x.dim y.dim, Nat.pos_of_ne_zero (Nat.lcm_ne_zero x.dim_pos.ne' y.dim_pos.ne'),
        (vecKronecker x.vec (allOnesVec (Nat.lcm x.dim y.dim / x.dim) R) ∘
            (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim))).symm) -
          (vecKronecker y.vec (allOnesVec (Nat.lcm x.dim y.dim / y.dim) R) ∘
            (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim))).symm)⟩ := by rfl

/-- Dimension of `Matrix.semiTensorSub x y`. -/
@[simp, grind =] theorem semiTensorSub_dim {R : Type*} [Sub R] [Mul R] [One R]
    (x y : SemiTensorVecSpace R) : (semiTensorSub x y).dim = Nat.lcm x.dim y.dim := by rfl

/-- Coordinate evaluation of `(Matrix.semiTensorSub x y).vec`. -/
@[simp, grind =] theorem semiTensorSub_vec_apply {R : Type*} [Sub R] [Mul R] [One R]
    (x y : SemiTensorVecSpace R) (k : Fin (Nat.lcm x.dim y.dim)) :
    (semiTensorSub x y).vec k =
      vecKronecker x.vec (allOnesVec (Nat.lcm x.dim y.dim / x.dim) R)
        ((finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim))).symm k) -
      vecKronecker y.vec (allOnesVec (Nat.lcm x.dim y.dim / y.dim) R)
        ((finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim))).symm k) := by rfl

/-- Normalized cross-dimensional real inner product
`(1 / Nat.lcm x.dim y.dim) * semiTensorDot x.vec y.vec`. -/
noncomputable def semiTensorInner (x y : SemiTensorVecSpace ℝ) : ℝ :=
  (1 / (Nat.lcm x.dim y.dim : ℝ)) * semiTensorDot x.vec y.vec

/-- Definitional expansion of `Matrix.semiTensorInner`. -/
theorem semiTensorInner_def (x y : SemiTensorVecSpace ℝ) :
    semiTensorInner x y = (1 / (Nat.lcm x.dim y.dim : ℝ)) * semiTensorDot x.vec y.vec := by rfl

/-- Symmetry of `Matrix.semiTensorInner`. -/
theorem semiTensorInner_comm (x y : SemiTensorVecSpace ℝ) :
    semiTensorInner x y = semiTensorInner y x := by
  rw [semiTensorInner_def, semiTensorInner_def, Nat.lcm_comm, semiTensorDot_comm]

/-- Self inner product of `x : SemiTensorVecSpace ℝ` equals `(1 / x.dim) * (x.vec ⬝ᵥ x.vec)`. -/
@[simp, grind =] theorem semiTensorInner_self (x : SemiTensorVecSpace ℝ) :
    semiTensorInner x x = (1 / (x.dim : ℝ)) * (x.vec ⬝ᵥ x.vec) := by
  rw [semiTensorInner_def, Nat.lcm_self, semiTensorDot_eq_dotProduct]

/-- Nonnegativity of `Matrix.semiTensorInner x x`. -/
theorem semiTensorInner_self_nonneg (x : SemiTensorVecSpace ℝ) : 0 ≤ semiTensorInner x x := by
  rw [semiTensorInner_self]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x.vec i))

/-- Cross-dimensional seminorm `√(semiTensorInner x x)` on `Matrix.SemiTensorVecSpace ℝ`. -/
noncomputable def semiTensorNorm (x : SemiTensorVecSpace ℝ) : ℝ :=
  Real.sqrt (semiTensorInner x x)

/-- Definitional expansion of `Matrix.semiTensorNorm`. -/
theorem semiTensorNorm_def (x : SemiTensorVecSpace ℝ) :
    semiTensorNorm x = Real.sqrt (semiTensorInner x x) := by rfl

/-- Nonnegativity of `Matrix.semiTensorNorm`. -/
theorem semiTensorNorm_nonneg (x : SemiTensorVecSpace ℝ) : 0 ≤ semiTensorNorm x :=
  Real.sqrt_nonneg _

/-- Squared `Matrix.semiTensorNorm` equals `Matrix.semiTensorInner x x`. -/
@[simp, grind =] theorem sq_semiTensorNorm (x : SemiTensorVecSpace ℝ) :
    semiTensorNorm x ^ 2 = semiTensorInner x x :=
  Real.sq_sqrt (semiTensorInner_self_nonneg x)

/-- Cross-dimensional pseudometric distance `semiTensorNorm (x ≍- y)` on
`Matrix.SemiTensorVecSpace ℝ`. -/
noncomputable def semiTensorDist (x y : SemiTensorVecSpace ℝ) : ℝ :=
  semiTensorNorm (semiTensorSub x y)

/-- Definitional expansion of `Matrix.semiTensorDist`. -/
theorem semiTensorDist_def (x y : SemiTensorVecSpace ℝ) :
    semiTensorDist x y = semiTensorNorm (semiTensorSub x y) := by rfl

private def embedCommon {R : Type*} [Mul R] [One R] {a L : ℕ} (ha : a ∣ L) (u : Fin a → R) :
    Fin L → R :=
  vecKronecker u (allOnesVec (L / a) R) ∘ (finCongr (Nat.mul_div_cancel' ha)).symm

private lemma embedCommon_step {R : Type*} [MulOneClass R] {a t L : ℕ}
    (ha_pos : 0 < a) (hat : a ∣ t) (htL : t ∣ L) (u : Fin a → R) :
    embedCommon (dvd_trans hat htL) u =
      vecKronecker (embedCommon hat u) (allOnesVec (L / t) R) ∘
        (finCongr (Nat.mul_div_cancel' htL)).symm := by
  have hdiv : (t / a) * (L / t) = L / a :=
    Nat.eq_of_mul_eq_mul_left ha_pos <| calc
      a * ((t / a) * (L / t)) = (a * (t / a)) * (L / t) := (mul_assoc _ _ _).symm
      _ = L := by rw [Nat.mul_div_cancel' hat, Nat.mul_div_cancel' htL]
      _ = a * (L / a) := (Nat.mul_div_cancel' (dvd_trans hat htL)).symm
  have hv : ∀ {b c : ℕ} (hbc : b = c) (z : Fin b → R),
      vecKronecker (z ∘ (finCongr hbc).symm) (allOnesVec (L / t) R) =
        vecKronecker z (allOnesVec (L / t) R) ∘
          (finCongr (congrArg (· * (L / t)) hbc)).symm := by
    intro b c hbc z; subst hbc; rfl
  dsimp only [embedCommon]
  rw [hv, comp_finCongr_symm_comp, ← vecKronecker_allOnesVec_congr hdiv
    ((Nat.mul_assoc a (t / a) (L / t)).symm.trans
      ((congrArg (· * (L / t)) (Nat.mul_div_cancel' hat)).trans (Nat.mul_div_cancel' htL)))
    (Nat.mul_div_cancel' (dvd_trans hat htL)) u,
    ← vecKronecker_allOnesVec_nested u, comp_finCongr_symm_comp]

private lemma one_div_mul_dotProduct_embedCommon {a b L : ℕ} (hL : 0 < L)
    (ha : a ∣ L) (hb : b ∣ L) (u : Fin a → ℝ) (v : Fin b → ℝ) :
    (1 / (L : ℝ)) * (embedCommon ha u ⬝ᵥ embedCommon hb v) =
      (1 / (Nat.lcm a b : ℝ)) * semiTensorDot u v := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at ha; omega
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hb; omega
  set t := Nat.lcm a b
  have htL : t ∣ L := Nat.lcm_dvd ha hb
  have hk_pos : 0 < L / t := Nat.pos_of_ne_zero fun h0 ↦ by
    have := Nat.mul_div_cancel' htL; rw [h0, mul_zero] at this; omega
  have hkR : ((L / t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hL_eq : (L : ℝ) = (t : ℝ) * ((L / t : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' htL).symm
  have hsum : embedCommon ha u ⬝ᵥ embedCommon hb v =
      vecKronecker (embedCommon (Nat.dvd_lcm_left a b) u) (allOnesVec (L / t) ℝ) ⬝ᵥ
        vecKronecker (embedCommon (Nat.dvd_lcm_right a b) v) (allOnesVec (L / t) ℝ) := by
    rw [embedCommon_step ha_pos (Nat.dvd_lcm_left a b) htL u,
      embedCommon_step hb_pos (Nat.dvd_lcm_right a b) htL v, dotProduct, dotProduct]
    exact (finCongr (Nat.mul_div_cancel' htL)).symm.sum_comp
      (fun j ↦ vecKronecker (embedCommon (Nat.dvd_lcm_left a b) u) (allOnesVec (L / t) ℝ) j *
        vecKronecker (embedCommon (Nat.dvd_lcm_right a b) v) (allOnesVec (L / t) ℝ) j)
  have hdot_t : embedCommon (Nat.dvd_lcm_left a b) u ⬝ᵥ embedCommon (Nat.dvd_lcm_right a b) v =
      semiTensorDot u v := (semiTensorDot_eq_dotProduct_lcm u v).symm
  rw [hsum, dotProduct_vecKronecker, dotProduct_allOnesVec_self, hdot_t, hL_eq]
  field_simp [hkR]

private lemma embedCommon_inflate {a k L : ℕ} (ha : 0 < a) (hak : a * k ∣ L)
    (u : Fin a → ℝ) :
    embedCommon hak (vecKronecker u (allOnesVec k ℝ)) =
      embedCommon (dvd_trans (dvd_mul_right a k) hak) u := by
  have hdiv : k * (L / (a * k)) = L / a :=
    Nat.eq_of_mul_eq_mul_left ha <| calc
      a * (k * (L / (a * k))) = (a * k) * (L / (a * k)) := (mul_assoc _ _ _).symm
      _ = L := Nat.mul_div_cancel' hak
      _ = a * (L / a) := (Nat.mul_div_cancel' (dvd_trans (dvd_mul_right a k) hak)).symm
  dsimp only [embedCommon]
  rw [← vecKronecker_allOnesVec_congr hdiv
    ((Nat.mul_assoc a k (L / (a * k))).symm.trans (Nat.mul_div_cancel' hak))
    (Nat.mul_div_cancel' (dvd_trans (dvd_mul_right a k) hak)) u,
    ← vecKronecker_allOnesVec_nested u, comp_finCongr_symm_comp]

/-- Cross-dimensional left inflation invariance of the normalized `semiTensorDot` pairing. -/
theorem one_div_lcm_mul_semiTensorDot_inflate_left {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (u : Fin a → ℝ) (v : Fin b → ℝ) :
    (1 / (Nat.lcm (a * k) b : ℝ)) * semiTensorDot (vecKronecker u (allOnesVec k ℝ)) v =
      (1 / (Nat.lcm a b : ℝ)) * semiTensorDot u v := by
  set L := Nat.lcm (a * k) b
  have hL : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.mul_pos ha hk).ne' hb.ne')
  have h1 := one_div_mul_dotProduct_embedCommon hL (Nat.dvd_lcm_left (a * k) b)
    (Nat.dvd_lcm_right (a * k) b) (vecKronecker u (allOnesVec k ℝ)) v
  have h2 := one_div_mul_dotProduct_embedCommon hL
    (dvd_trans (dvd_mul_right a k) (Nat.dvd_lcm_left (a * k) b))
    (Nat.dvd_lcm_right (a * k) b) u v
  rw [embedCommon_inflate ha] at h1
  exact h1.symm.trans h2

/-- Simultaneous inflation scale-invariance: inflating `u, v : Fin a → ℝ` (`0 < a`) by `1_k`
(`0 < k`) preserves `(1 / dim) * semiTensorDot`. -/
theorem semiTensorInner_inflate {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (u v : Fin a → ℝ) :
    (1 / ((a * k : ℕ) : ℝ)) *
        semiTensorDot (vecKronecker u (allOnesVec k ℝ)) (vecKronecker v (allOnesVec k ℝ)) =
      (1 / (a : ℝ)) * semiTensorDot u v := by
  have h1 := one_div_lcm_mul_semiTensorDot_inflate_left ha (Nat.mul_pos ha hk) hk u
    (vecKronecker v (allOnesVec k ℝ))
  have h2 := one_div_lcm_mul_semiTensorDot_inflate_left ha ha hk v u
  rw [Nat.lcm_self] at h1 h2
  rw [h1, Nat.lcm_comm, semiTensorDot_comm u _, h2, semiTensorDot_comm v u]

/-- Left inflation invariance of `Matrix.semiTensorInner` on `Matrix.SemiTensorVecSpace ℝ`. -/
@[simp, grind =]
theorem semiTensorInner_inflate_left (x y : SemiTensorVecSpace ℝ) (k : ℕ) (hk : 0 < k) :
    semiTensorInner (semiTensorInflate x k hk) y = semiTensorInner x y :=
  one_div_lcm_mul_semiTensorDot_inflate_left x.dim_pos y.dim_pos hk x.vec y.vec

/-- Right inflation invariance of `Matrix.semiTensorInner` on `Matrix.SemiTensorVecSpace ℝ`. -/
@[simp, grind =]
theorem semiTensorInner_inflate_right (x y : SemiTensorVecSpace ℝ) (k : ℕ) (hk : 0 < k) :
    semiTensorInner x (semiTensorInflate y k hk) = semiTensorInner x y := by
  rw [semiTensorInner_comm, semiTensorInner_inflate_left, semiTensorInner_comm]

/-- Norm invariance under `Matrix.semiTensorInflate`. -/
@[simp, grind =]
theorem semiTensorNorm_inflate (x : SemiTensorVecSpace ℝ) (k : ℕ) (hk : 0 < k) :
    semiTensorNorm (semiTensorInflate x k hk) = semiTensorNorm x := by
  rw [semiTensorNorm_def, semiTensorInner_inflate_left, semiTensorInner_inflate_right,
    ← semiTensorNorm_def]

private lemma embedCommon_semiTensorSub {L : ℕ} (x y : SemiTensorVecSpace ℝ)
    (hx : x.dim ∣ L) (hy : y.dim ∣ L) :
    embedCommon (Nat.lcm_dvd hx hy)
        (embedCommon (Nat.dvd_lcm_left x.dim y.dim) x.vec -
          embedCommon (Nat.dvd_lcm_right x.dim y.dim) y.vec) =
      embedCommon hx x.vec - embedCommon hy y.vec := by
  have htL : Nat.lcm x.dim y.dim ∣ L := Nat.lcm_dvd hx hy
  rw [embedCommon_step x.dim_pos (Nat.dvd_lcm_left x.dim y.dim) htL x.vec,
    embedCommon_step y.dim_pos (Nat.dvd_lcm_right x.dim y.dim) htL y.vec]
  ext idx
  simp only [embedCommon, Function.comp_apply, Pi.sub_apply, vecKronecker_apply, sub_mul]

private lemma semiTensorDist_eq_norm_embedCommon {L : ℕ} (hL : 0 < L)
    (x y : SemiTensorVecSpace ℝ) (hx : x.dim ∣ L) (hy : y.dim ∣ L) :
    semiTensorDist x y = Real.sqrt (1 / (L : ℝ)) *
      ‖(WithLp.linearEquiv 2 ℝ (Fin L → ℝ)).symm (embedCommon hx x.vec) -
        (WithLp.linearEquiv 2 ℝ (Fin L → ℝ)).symm (embedCommon hy y.vec)‖ := by
  let subVec : Fin (Nat.lcm x.dim y.dim) → ℝ :=
    embedCommon (Nat.dvd_lcm_left x.dim y.dim) x.vec -
      embedCommon (Nat.dvd_lcm_right x.dim y.dim) y.vec
  have hinner := one_div_mul_dotProduct_embedCommon hL
    (Nat.lcm_dvd hx hy) (Nat.lcm_dvd hx hy) subVec subVec
  have hsub_self : (1 / (Nat.lcm (Nat.lcm x.dim y.dim) (Nat.lcm x.dim y.dim) : ℝ)) *
      semiTensorDot subVec subVec = semiTensorInner (semiTensorSub x y) (semiTensorSub x y) := by
    rw [Nat.lcm_self, semiTensorDot_eq_dotProduct, semiTensorInner_self]
    rfl
  rw [hsub_self, embedCommon_semiTensorSub x y hx hy] at hinner
  set e := (WithLp.linearEquiv 2 ℝ (Fin L → ℝ)).symm
  set w := embedCommon hx x.vec - embedCommon hy y.vec
  have hnorm : w ⬝ᵥ w = ‖e w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [semiTensorDist_def, semiTensorNorm_def, ← hinner, hnorm,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ)), Real.sqrt_sq (norm_nonneg _), map_sub]

/-- Reflexivity `semiTensorDist x x = 0`. -/
@[simp, grind =]
theorem semiTensorDist_self (x : SemiTensorVecSpace ℝ) : semiTensorDist x x = 0 := by
  rw [semiTensorDist_eq_norm_embedCommon x.dim_pos x x dvd_rfl dvd_rfl, sub_self, norm_zero,
    mul_zero]

/-- Symmetry `semiTensorDist x y = semiTensorDist y x`. -/
theorem semiTensorDist_comm (x y : SemiTensorVecSpace ℝ) :
    semiTensorDist x y = semiTensorDist y x := by
  set L := Nat.lcm x.dim y.dim
  have hL : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero x.dim_pos.ne' y.dim_pos.ne')
  rw [semiTensorDist_eq_norm_embedCommon hL x y (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _),
    semiTensorDist_eq_norm_embedCommon hL y x (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _),
    norm_sub_rev]

/-- Triangle inequality for `Matrix.semiTensorDist` via joint embedding into
`EuclideanSpace ℝ (Fin (Nat.lcm (Nat.lcm x.dim y.dim) z.dim))`. -/
theorem semiTensorDist_triangle (x y z : SemiTensorVecSpace ℝ) :
    semiTensorDist x z ≤ semiTensorDist x y + semiTensorDist y z := by
  set t₁ := Nat.lcm x.dim y.dim
  have ht₁ : 0 < t₁ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero x.dim_pos.ne' y.dim_pos.ne')
  set L := Nat.lcm t₁ z.dim
  have hL : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero ht₁.ne' z.dim_pos.ne')
  have hx : x.dim ∣ L := dvd_trans (Nat.dvd_lcm_left x.dim y.dim) (Nat.dvd_lcm_left t₁ z.dim)
  have hy : y.dim ∣ L := dvd_trans (Nat.dvd_lcm_right x.dim y.dim) (Nat.dvd_lcm_left t₁ z.dim)
  have hz : z.dim ∣ L := Nat.dvd_lcm_right t₁ z.dim
  rw [semiTensorDist_eq_norm_embedCommon hL x z hx hz,
    semiTensorDist_eq_norm_embedCommon hL x y hx hy,
    semiTensorDist_eq_norm_embedCommon hL y z hy hz, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.sqrt_nonneg _)

/-- Every vector `x` has zero pseudometric distance to any inflation `semiTensorInflate x k hk`. -/
@[simp, grind =]
theorem semiTensorDist_inflate_right (x : SemiTensorVecSpace ℝ) (k : ℕ) (hk : 0 < k) :
    semiTensorDist x (semiTensorInflate x k hk) = 0 := by
  have hL : 0 < x.dim * k := Nat.mul_pos x.dim_pos hk
  have hdvd : (semiTensorInflate x k hk).dim ∣ x.dim * k := dvd_rfl
  have hemb : embedCommon hdvd (semiTensorInflate x k hk).vec =
      embedCommon (dvd_mul_right x.dim k) x.vec :=
    embedCommon_inflate x.dim_pos (dvd_rfl : x.dim * k ∣ x.dim * k) x.vec
  rw [semiTensorDist_eq_norm_embedCommon hL x (semiTensorInflate x k hk)
      (dvd_mul_right x.dim k) hdvd,
    hemb, sub_self, norm_zero, mul_zero]

/-- Canonical `PseudoMetricSpace` structure on `Matrix.SemiTensorVecSpace ℝ` with distance
`Matrix.semiTensorDist`. -/
noncomputable instance instPseudoMetricSpaceSemiTensorVecSpace :
    PseudoMetricSpace (SemiTensorVecSpace ℝ) where
  dist := semiTensorDist
  dist_self := semiTensorDist_self
  dist_comm := semiTensorDist_comm
  dist_triangle := semiTensorDist_triangle

/-- In `Matrix.SemiTensorVecSpace ℝ`, `dist x y` is definitionally `Matrix.semiTensorDist x y`. -/
@[simp, grind =]
theorem dist_semiTensorVecSpace_eq (x y : SemiTensorVecSpace ℝ) :
    dist x y = semiTensorDist x y := by rfl

end SemiTensorVecSpace

/-! ### 4. Matrix stacking (`δ_n^I`, `V_r^s`, `V_c^s`) and hypermatrix expression conversions -/

section MatrixStacking

/-- Flattened `n × n` identity indicator vector `δ_n^I : Fin (n * n) → R`. -/
def deltaIdVec (n : ℕ) (R : Type*) [Zero R] [One R] : Fin (n * n) → R :=
  fun k ↦ if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then 1 else 0

/-- Definitional expansion of `Matrix.deltaIdVec`. -/
theorem deltaIdVec_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    deltaIdVec n R =
      fun k ↦ if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then 1 else 0 := by rfl

/-- Coordinate evaluation of `Matrix.deltaIdVec`. -/
@[simp, grind =] theorem deltaIdVec_apply (n : ℕ) (R : Type*) [Zero R] [One R] (k : Fin (n * n)) :
    deltaIdVec n R k =
      if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then 1 else 0 := by rfl

/-- Evaluation of `Matrix.deltaIdVec` at an encoded index pair `finProdFinEquiv (i, j)`. -/
@[grind =] theorem deltaIdVec_finProdFinEquiv (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    deltaIdVec n R (finProdFinEquiv (i, j)) = if i = j then 1 else 0 := by simp

/-- `Matrix.deltaIdVec n R` equals the row-stacking `lexRowMatrixEquiv n n R 1` of `I_n`. -/
theorem deltaIdVec_eq_lexRowMatrixEquiv_one (n : ℕ) (R : Type*) [Semiring R] :
    deltaIdVec n R = lexRowMatrixEquiv n n R 1 := by ext k; simp [Matrix.one_apply]

/-- `Matrix.deltaIdVec n R` equals the column-stacking `lexColMatrixEquiv n n R 1` of `I_n`. -/
theorem deltaIdVec_eq_lexColMatrixEquiv_one (n : ℕ) (R : Type*) [Semiring R] :
    deltaIdVec n R = lexColMatrixEquiv n n R 1 := by ext k; simp [Matrix.one_apply, eq_comm]

/-- Row-splitting `R`-linear equivalence `V_r^s : (Fin (t * s) → R) ≃ₗ[R] Matrix (Fin t) (Fin s) R`
inverse to `Matrix.lexRowMatrixEquiv t s R`. -/
def lexRowSplitEquiv (s t : ℕ) (R : Type*) [Semiring R] :
    (Fin (t * s) → R) ≃ₗ[R] Matrix (Fin t) (Fin s) R :=
  (lexRowMatrixEquiv t s R).symm

/-- Definitional expansion of `Matrix.lexRowSplitEquiv`. -/
theorem lexRowSplitEquiv_def (s t : ℕ) (R : Type*) [Semiring R] :
    lexRowSplitEquiv s t R = (lexRowMatrixEquiv t s R).symm := by rfl

/-- Entrywise evaluation of `Matrix.lexRowSplitEquiv`. -/
@[simp, grind =] theorem lexRowSplitEquiv_apply {s t : ℕ} {R : Type*} [Semiring R]
    (v : Fin (t * s) → R) (i : Fin t) (j : Fin s) :
    lexRowSplitEquiv s t R v i j = v (finProdFinEquiv (i, j)) := by
  rw [lexRowSplitEquiv_def, lexRowMatrixEquiv_symm_apply]

/-- Inverse of `Matrix.lexRowSplitEquiv s t R` is `Matrix.lexRowMatrixEquiv t s R`. -/
@[simp, grind =] theorem lexRowSplitEquiv_symm (s t : ℕ) (R : Type*) [Semiring R] :
    (lexRowSplitEquiv s t R).symm = lexRowMatrixEquiv t s R := by rfl

/-- Column-splitting `R`-linear equivalence
`V_c^s : (Fin (t * s) → R) ≃ₗ[R] Matrix (Fin s) (Fin t) R` inverse to
`Matrix.lexColMatrixEquiv s t R`. -/
def lexColSplitEquiv (s t : ℕ) (R : Type*) [Semiring R] :
    (Fin (t * s) → R) ≃ₗ[R] Matrix (Fin s) (Fin t) R :=
  (lexColMatrixEquiv s t R).symm

/-- Definitional expansion of `Matrix.lexColSplitEquiv`. -/
theorem lexColSplitEquiv_def (s t : ℕ) (R : Type*) [Semiring R] :
    lexColSplitEquiv s t R = (lexColMatrixEquiv s t R).symm := by rfl

/-- Entrywise evaluation of `Matrix.lexColSplitEquiv`. -/
@[simp, grind =] theorem lexColSplitEquiv_apply {s t : ℕ} {R : Type*} [Semiring R]
    (v : Fin (t * s) → R) (i : Fin s) (j : Fin t) :
    lexColSplitEquiv s t R v i j = v (finProdFinEquiv (j, i)) := by
  rw [lexColSplitEquiv_def, lexColMatrixEquiv_symm_apply]

/-- Inverse of `Matrix.lexColSplitEquiv s t R` is `Matrix.lexColMatrixEquiv s t R`. -/
@[simp, grind =] theorem lexColSplitEquiv_symm (s t : ℕ) (R : Type*) [Semiring R] :
    (lexColSplitEquiv s t R).symm = lexColMatrixEquiv s t R := by rfl

/-- Over any semiring `R`, for `n ≠ 0` and `q ≠ 0`, row-stacking of `A * X` factors as the left
semi-tensor product `A ⋉ V_r(X)`. -/
theorem stpColMat_lexRowMatrixEquiv_mul {m n q : ℕ} {R : Type*} [Semiring R]
    (hn : n ≠ 0) (hq : q ≠ 0) (A : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin q) R) :
    stpColMat (lexRowMatrixEquiv m q R (A * X)) =
      reindex
        (finCongr (by rw [Nat.lcm_eq_right (dvd_mul_right n q),
          Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hn)]))
        (finCongr (by rw [Nat.lcm_eq_right (dvd_mul_right n q),
          Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hn hq)), mul_one]))
        (semiTensor A (stpColMat (lexRowMatrixEquiv n q R X))) := by
  have hk1 : Nat.lcm n (n * q) / n = q := by
    rw [Nat.lcm_eq_right (dvd_mul_right n q), Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hn)]
  have hk2 : Nat.lcm n (n * q) / (n * q) = 1 := by
    rw [Nat.lcm_eq_right (dvd_mul_right n q), Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hn hq))]
  have hc1 : 1 * (Nat.lcm n (n * q) / (n * q)) = 1 := by
    rw [Nat.lcm_eq_right (dvd_mul_right n q),
      Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hn hq)), mul_one]
  rw [semiTensor_def, reindex_finCongr_mul _
      ((Nat.mul_div_cancel' (Nat.dvd_lcm_left n (n * q))).trans
        (Nat.lcm_eq_right (dvd_mul_right n q))) hc1,
    reindex_kroneckerReindex_one_congr hk1 _ _ rfl rfl A]
  have hsub : reindex
      (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_left n (n * q))).trans
        (Nat.lcm_eq_right (dvd_mul_right n q))))
      (finCongr hc1)
      ((kroneckerReindex (stpColMat (lexRowMatrixEquiv n q R X))
        (1 : Matrix (Fin (Nat.lcm n (n * q) / (n * q))) _ R)).submatrix
        (Fin.cast ((Nat.mul_div_cancel' (Nat.dvd_lcm_left n (n * q))).trans
          (Nat.mul_div_cancel' (Nat.dvd_lcm_right n (n * q))).symm)) id) =
      reindex (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right n (n * q))).trans
          (Nat.lcm_eq_right (dvd_mul_right n q))))
        (finCongr hc1)
        (kroneckerReindex (stpColMat (lexRowMatrixEquiv n q R X))
          (1 : Matrix (Fin (Nat.lcm n (n * q) / (n * q))) _ R)) := by rfl
  rw [hsub, reindex_kroneckerReindex_one_unit hk2 _ _ rfl rfl]
  ext r c
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  have hc : c = 0 := Subsingleton.elim _ _; subst hc
  rw [stpColMat_apply, lexRowMatrixEquiv_finProdFinEquiv, Matrix.mul_apply, Matrix.mul_apply,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_refl, id_eq,
    kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply, stpColMat_apply,
    lexRowMatrixEquiv_finProdFinEquiv, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Over any commutative semiring `R`, for `m ≠ 0` and `p ≠ 0`, column-stacking of `Y * A` factors
as `Aᵀ ⋉ V_c(Y)`. -/
theorem stpColMat_lexColMatrixEquiv_mul {p m n : ℕ} {R : Type*} [CommSemiring R]
    (hm : m ≠ 0) (hp : p ≠ 0) (Y : Matrix (Fin p) (Fin m) R) (A : Matrix (Fin m) (Fin n) R) :
    stpColMat (lexColMatrixEquiv p n R (Y * A)) =
      reindex
        (finCongr (by rw [Nat.lcm_eq_right (dvd_mul_right m p),
          Nat.mul_div_cancel_left p (Nat.pos_of_ne_zero hm)]))
        (finCongr (by rw [Nat.lcm_eq_right (dvd_mul_right m p),
          Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hm hp)), mul_one]))
        (semiTensor Aᵀ (stpColMat (lexColMatrixEquiv p m R Y))) := by
  rw [lexColMatrixEquiv_eq_lexRowMatrixEquiv_transpose, transpose_mul,
    lexColMatrixEquiv_eq_lexRowMatrixEquiv_transpose]
  exact stpColMat_lexRowMatrixEquiv_mul hm hp Aᵀ Yᵀ

/-- Over any semiring `R`, for `n ≠ 0`, row-stacking of `A` equals `A ⋉ δ_n^I`. -/
theorem stpColMat_lexRowMatrixEquiv_eq_semiTensor {m n : ℕ} {R : Type*} [Semiring R]
    (hn : n ≠ 0) (A : Matrix (Fin m) (Fin n) R) :
    stpColMat (lexRowMatrixEquiv m n R A) =
      reindex
        (finCongr (by rw [Nat.lcm_eq_right (dvd_mul_right n n),
          Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hn)]))
        (finCongr (by rw [Nat.lcm_eq_right (dvd_mul_right n n),
          Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hn hn)), mul_one]))
        (semiTensor A (stpColMat (deltaIdVec n R))) := by
  rw [deltaIdVec_eq_lexRowMatrixEquiv_one, ← stpColMat_lexRowMatrixEquiv_mul hn hn A 1,
    Matrix.mul_one]

/-- Over any semiring `R`, for `m ≠ 0`, column-stacking of `A` equals `Aᵀ ⋉ δ_m^I`. -/
theorem stpColMat_lexColMatrixEquiv_eq_semiTensor {m n : ℕ} {R : Type*} [Semiring R]
    (hm : m ≠ 0) (A : Matrix (Fin m) (Fin n) R) :
    stpColMat (lexColMatrixEquiv m n R A) =
      reindex
        (finCongr (by rw [Nat.lcm_eq_right (dvd_mul_right m m),
          Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hm)]))
        (finCongr (by rw [Nat.lcm_eq_right (dvd_mul_right m m),
          Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hm hm)), mul_one]))
        (semiTensor Aᵀ (stpColMat (deltaIdVec m R))) := by
  rw [lexColMatrixEquiv_eq_lexRowMatrixEquiv_transpose]
  exact stpColMat_lexRowMatrixEquiv_eq_semiTensor hm Aᵀ

end MatrixStacking

section ExpressionConversion

/-- Mode permutation on `Fin d` induced by a bipartition `e : Fin a ⊕ Fin b ≃ Fin d` and
`hd : a + b = d`. -/
def splitPerm {a b d : ℕ} (e : Fin a ⊕ Fin b ≃ Fin d) (hd : a + b = d) : Equiv.Perm (Fin d) :=
  (finSumFinEquiv.trans (finCongr hd)).symm.trans e

/-- Definitional expansion of `Matrix.splitPerm`. -/
theorem splitPerm_def {a b d : ℕ} (e : Fin a ⊕ Fin b ≃ Fin d) (hd : a + b = d) :
    splitPerm e hd = (finSumFinEquiv.trans (finCongr hd)).symm.trans e := by rfl

/-- Evaluation of `Matrix.splitPerm e hd` on a left mode `i : Fin a`. -/
@[simp, grind =]
theorem splitPerm_finCongr_inl {a b d : ℕ} (e : Fin a ⊕ Fin b ≃ Fin d) (hd : a + b = d)
    (i : Fin a) : splitPerm e hd (Fin.cast hd (Fin.castAdd b i)) = e (.inl i) := by
  simp [splitPerm]

/-- Evaluation of `Matrix.splitPerm e hd` on a right mode `j : Fin b`. -/
@[simp, grind =]
theorem splitPerm_finCongr_inr {a b d : ℕ} (e : Fin a ⊕ Fin b ≃ Fin d) (hd : a + b = d)
    (j : Fin b) : splitPerm e hd (Fin.cast hd (Fin.natAdd a j)) = e (.inr j) := by
  simp [splitPerm]

/-- Product of permuted mode dimensions along `Matrix.splitPerm e hd` factors into row and column
products `(∏ i, n (e (.inl i))) * (∏ j, n (e (.inr j)))`. -/
theorem splitPerm_prod_eq {a b d : ℕ} (n : Fin d → ℕ) (e : Fin a ⊕ Fin b ≃ Fin d)
    (hd : a + b = d) :
    (∏ s : Fin d, n (splitPerm e hd s)) =
      (∏ i : Fin a, n (e (.inl i))) * (∏ j : Fin b, n (e (.inr j))) := by
  rw [← Fintype.prod_equiv (finSumFinEquiv.trans (finCongr hd))
    (fun x ↦ n (splitPerm e hd ((finSumFinEquiv.trans (finCongr hd)) x)))
    (fun s ↦ n (splitPerm e hd s)) fun _ ↦ rfl, Fintype.prod_sum_type]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by
      simp [finSumFinEquiv]
  · exact Finset.prod_congr rfl fun j _ ↦ by
      simp [finSumFinEquiv]

/-- Block-concatenation splitting of `Matrix.lexMultiIndexEquiv` on `Fin (a + b)` into head `Fin a`
and tail `Fin b` encodings via `finProdFinEquiv`. -/
theorem lexMultiIndexEquiv_add {a b : ℕ} (m : Fin (a + b) → ℕ)
    (idx : (s : Fin (a + b)) → Fin (m s)) :
    lexMultiIndexEquiv m idx =
      finCongr (Fin.prod_univ_add m).symm (finProdFinEquiv
        (lexMultiIndexEquiv (fun i : Fin a ↦ m (Fin.castAdd b i))
          (fun i : Fin a ↦ idx (Fin.castAdd b i)),
         lexMultiIndexEquiv (fun j : Fin b ↦ m (Fin.natAdd a j))
          (fun j : Fin b ↦ idx (Fin.natAdd a j)))) := by
  have hL : ∀ i : Fin a, lexStride m (Fin.castAdd b i) =
      lexStride (fun i' : Fin a ↦ m (Fin.castAdd b i')) i * ∏ j : Fin b, m (Fin.natAdd a j) := by
    intro i
    rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_add]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i' _ ↦ ?_)
      (Finset.prod_congr rfl fun j _ ↦ ?_)
    · have hiff : Fin.castAdd b i < Fin.castAdd b i' ↔ i < i' := Iff.rfl
      simp only [hiff]
    · have hlt : Fin.castAdd b i < Fin.natAdd a j := by
        have := i.isLt; rw [Fin.lt_def]; dsimp; omega
      simp only [hlt, ↓reduceIte]
  have hR : ∀ j : Fin b, lexStride m (Fin.natAdd a j) =
      lexStride (fun j' : Fin b ↦ m (Fin.natAdd a j')) j := by
    intro j
    rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_add]
    have h1 :
        (∏ i' : Fin a, if Fin.natAdd a j < Fin.castAdd b i' then m (Fin.castAdd b i') else 1) =
          1 := Finset.prod_eq_one fun i' _ ↦ by
      have hnlt : ¬ Fin.natAdd a j < Fin.castAdd b i' := by
        have := i'.isLt; rw [Fin.lt_def]; dsimp; omega
      simp only [hnlt, ↓reduceIte]
    rw [h1, one_mul]
    refine Finset.prod_congr rfl fun j' _ ↦ ?_
    have hiff : Fin.natAdd a j < Fin.natAdd a j' ↔ j < j' := by
      rw [Fin.lt_def, Fin.lt_def]; dsimp; omega
    simp only [hiff]
  ext
  simp only [lexMultiIndexEquiv_val, Fin.sum_univ_add, hL, hR, finCongr_apply, Fin.val_cast,
    finProdFinEquiv_apply_val, ← mul_assoc]
  rw [← Finset.sum_mul]
  ring

private lemma lexMultiIndexEquiv_splitPerm {a b d : ℕ} (n : Fin d → ℕ)
    (e : Fin a ⊕ Fin b ≃ Fin d) (hd : a + b = d) (idx : (s : Fin d) → Fin (n s)) :
    finCongr (splitPerm_prod_eq n e hd)
      (lexMultiIndexEquiv (fun s ↦ n (splitPerm e hd s)) (fun s ↦ idx (splitPerm e hd s))) =
      finProdFinEquiv
        (lexMultiIndexEquiv (fun i : Fin a ↦ n (e (.inl i))) (fun i ↦ idx (e (.inl i))),
         lexMultiIndexEquiv (fun j : Fin b ↦ n (e (.inr j))) (fun j ↦ idx (e (.inr j)))) := by
  subst hd
  have hinl : ∀ i : Fin a, splitPerm e rfl (Fin.castAdd b i) = e (.inl i) := fun i ↦ by
    simpa [finSumFinEquiv] using splitPerm_finCongr_inl e rfl i
  have hinr : ∀ j : Fin b, splitPerm e rfl (Fin.natAdd a j) = e (.inr j) := fun j ↦ by
    simpa [finSumFinEquiv] using splitPerm_finCongr_inr e rfl j
  ext
  rw [finCongr_apply, Fin.val_cast, lexMultiIndexEquiv_add, finCongr_apply, Fin.val_cast,
    finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  have h1 : (lexMultiIndexEquiv (fun i : Fin a ↦ n (splitPerm e rfl (Fin.castAdd b i)))
      (fun i ↦ idx (splitPerm e rfl (Fin.castAdd b i)))).val =
      (lexMultiIndexEquiv (fun i : Fin a ↦ n (e (.inl i))) (fun i ↦ idx (e (.inl i)))).val := by
    simp only [lexMultiIndexEquiv_val, lexStride_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (idx (splitPerm e rfl (Fin.castAdd b i))).val = (idx (e (.inl i))).val := by
      rw [hinl i]
    rw [hi, Finset.prod_congr rfl fun t _ ↦ by rw [hinl t]]
  have h2 : (lexMultiIndexEquiv (fun j : Fin b ↦ n (splitPerm e rfl (Fin.natAdd a j)))
      (fun j ↦ idx (splitPerm e rfl (Fin.natAdd a j)))).val =
      (lexMultiIndexEquiv (fun j : Fin b ↦ n (e (.inr j))) (fun j ↦ idx (e (.inr j)))).val := by
    simp only [lexMultiIndexEquiv_val, lexStride_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (idx (splitPerm e rfl (Fin.natAdd a j))).val = (idx (e (.inr j))).val := by
      rw [hinr j]
    rw [hj, Finset.prod_congr rfl fun t _ ↦ by rw [hinr t]]
  have hp : (∏ j : Fin b, n (splitPerm e rfl (Fin.natAdd a j))) =
      ∏ j : Fin b, n (e (.inr j)) := Finset.prod_congr rfl fun j _ ↦ by rw [hinr j]
  rw [h1, h2, hp]

/-- Row-vector matricization of a mode-permuted hypermatrix satisfies
`V_{A^σ} = V_A * (kroneckerPermMatrix n σ R)ᵀ` over any semiring `R`. -/
theorem lexRowStackEquiv_permuteModes {d : ℕ} (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    {R : Type*} [Semiring R] (A : ((s : Fin d) → Fin (n s)) → R) :
    lexRowStackEquiv (fun s ↦ n (σ s)) R (permuteModes R σ A) =
      lexRowStackEquiv n R A * (kroneckerPermMatrix n σ R)ᵀ := by
  ext r c
  rw [lexRowStackEquiv_apply, ← kroneckerPermMatrix_mulVec, kroneckerPermMatrix_mulVec_apply,
    Matrix.mul_apply]
  simp [lexRowStackEquiv_apply]

/-- Expresses any bipartition matricization `M_A^e = Matrix.lexMatricizeEquiv n e R A` via
`Matrix.lexRowSplitEquiv` applied to `V_A * (W^{σ_e}_{[n]})ᵀ`. -/
theorem lexMatricizeEquiv_eq_lexRowSplitEquiv_mul_kroneckerPermMatrix {a b d : ℕ}
    (n : Fin d → ℕ) (e : Fin a ⊕ Fin b ≃ Fin d) (hd : a + b = d)
    {R : Type*} [Semiring R] (A : ((s : Fin d) → Fin (n s)) → R) :
    lexMatricizeEquiv n e R A =
      lexRowSplitEquiv (∏ j : Fin b, n (e (.inr j))) (∏ i : Fin a, n (e (.inl i))) R
        (fun k ↦ (lexRowStackEquiv n R A * (kroneckerPermMatrix n (splitPerm e hd) R)ᵀ) 0
          ((finCongr (splitPerm_prod_eq n e hd)).symm k)) := by
  ext r c
  let iL := (lexMultiIndexEquiv (fun i : Fin a ↦ n (e (.inl i)))).symm r
  let iR := (lexMultiIndexEquiv (fun j : Fin b ↦ n (e (.inr j)))).symm c
  let idxSum : (ab : Fin a ⊕ Fin b) → Fin (n (e ab)) :=
    (Equiv.sumPiEquivProdPi fun ab ↦ Fin (n (e ab))).symm (iL, iR)
  let idx : (s : Fin d) → Fin (n s) :=
    Equiv.piCongrLeft (fun s ↦ Fin (n s)) e idxSum
  have hr : lexMultiIndexEquiv (fun i : Fin a ↦ n (e (.inl i))) (fun i ↦ idx (e (.inl i))) = r := by
    have hfun : (fun i : Fin a ↦ idx (e (.inl i))) = iL :=
      funext fun i ↦ Equiv.piCongrLeft_apply_apply (fun s ↦ Fin (n s)) e idxSum (.inl i)
    rw [hfun]; exact (lexMultiIndexEquiv _).apply_symm_apply r
  have hc : lexMultiIndexEquiv (fun j : Fin b ↦ n (e (.inr j))) (fun j ↦ idx (e (.inr j))) = c := by
    have hfun : (fun j : Fin b ↦ idx (e (.inr j))) = iR :=
      funext fun j ↦ Equiv.piCongrLeft_apply_apply (fun s ↦ Fin (n s)) e idxSum (.inr j)
    rw [hfun]; exact (lexMultiIndexEquiv _).apply_symm_apply c
  rw [lexRowSplitEquiv_apply, ← lexRowStackEquiv_permuteModes, ← hr, ← hc,
    lexMatricizeEquiv_apply_split, ← lexMultiIndexEquiv_splitPerm n e hd idx,
    Equiv.symm_apply_apply, lexRowStackEquiv_apply, lexVecEquiv_lexMultiIndexEquiv,
    permuteModes_apply]
  exact congrArg A
    ((Equiv.piCongrLeft (fun s ↦ Fin (n s)) (splitPerm e hd)).apply_symm_apply idx).symm

/-- Column-dimension equality `1 * (lcm N_R (N_R * N_R) / (N_R * N_R)) = 1` for
`Matrix.lexMatricizeEquiv` stacked with `Matrix.deltaIdVec`. -/
theorem matricize_semiTensor_delta_col_eq {a b d : ℕ} (n : Fin d → ℕ)
    (e : Fin a ⊕ Fin b ≃ Fin d) (hnR : (∏ j : Fin b, n (e (.inr j))) ≠ 0) :
    1 * (Nat.lcm (∏ j : Fin b, n (e (.inr j)))
      ((∏ j : Fin b, n (e (.inr j))) * ∏ j : Fin b, n (e (.inr j))) /
      ((∏ j : Fin b, n (e (.inr j))) * ∏ j : Fin b, n (e (.inr j)))) = 1 := by
  set nr := ∏ j : Fin b, n (e (.inr j))
  rw [Nat.lcm_eq_right (dvd_mul_right nr nr),
    Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hnR hnR)), mul_one]

/-- Row-dimension equality `N_L * (lcm N_R (N_R * N_R) / N_R) = ∏ s, n (splitPerm e hd s)` for
`Matrix.lexMatricizeEquiv` stacked with `Matrix.deltaIdVec`. -/
theorem matricize_semiTensor_delta_row_eq {a b d : ℕ} (n : Fin d → ℕ)
    (e : Fin a ⊕ Fin b ≃ Fin d) (hd : a + b = d)
    (hnR : (∏ j : Fin b, n (e (.inr j))) ≠ 0) :
    (∏ i : Fin a, n (e (.inl i))) * (Nat.lcm (∏ j : Fin b, n (e (.inr j)))
      ((∏ j : Fin b, n (e (.inr j))) * ∏ j : Fin b, n (e (.inr j))) /
      (∏ j : Fin b, n (e (.inr j)))) = ∏ s : Fin d, n (splitPerm e hd s) := by
  set nr := ∏ j : Fin b, n (e (.inr j))
  rw [Nat.lcm_eq_right (dvd_mul_right nr nr),
    Nat.mul_div_cancel_left nr (Nat.pos_of_ne_zero hnR), ← splitPerm_prod_eq n e hd]

/-- Reconstructs `V_A = Matrix.lexRowStackEquiv n R A` from `M_A^e` via
`(M_A^e ⋉ δ_{N_R}^I)ᵀ * W^{σ_e}_{[n]}` whenever `N_R = ∏ j, n (e (.inr j)) ≠ 0`. -/
theorem lexRowStackEquiv_eq_semiTensor_deltaIdVec_mul_kroneckerPermMatrix {a b d : ℕ}
    (n : Fin d → ℕ) (e : Fin a ⊕ Fin b ≃ Fin d) (hd : a + b = d)
    (hnR : (∏ j : Fin b, n (e (.inr j))) ≠ 0) {R : Type*} [Semiring R]
    (A : ((s : Fin d) → Fin (n s)) → R) :
    lexRowStackEquiv n R A =
      reindex
        (finCongr (matricize_semiTensor_delta_col_eq n e hnR))
        (finCongr (matricize_semiTensor_delta_row_eq n e hd hnR))
        (semiTensor (lexMatricizeEquiv n e R A)
          (stpColMat (deltaIdVec (∏ j : Fin b, n (e (.inr j))) R)))ᵀ *
      kroneckerPermMatrix n (splitPerm e hd) R := by
  have hst := congrArg Matrix.transpose
    (stpColMat_lexRowMatrixEquiv_eq_semiTensor hnR (lexMatricizeEquiv n e R A))
  rw [transpose_stpColMat, reindex_finCongr_transpose] at hst
  have hst' := congrArg (reindex (finCongr rfl) (finCongr (splitPerm_prod_eq n e hd).symm)) hst
  rw [reindex_finCongr_comp] at hst'
  rw [← hst']
  have hrow : reindex (finCongr rfl) (finCongr (splitPerm_prod_eq n e hd).symm)
      (stpRowMat (lexRowMatrixEquiv _ _ R (lexMatricizeEquiv n e R A))) =
      lexRowStackEquiv n R A * (kroneckerPermMatrix n (splitPerm e hd) R)ᵀ := by
    rw [lexMatricizeEquiv_eq_lexRowSplitEquiv_mul_kroneckerPermMatrix n e hd A,
      lexRowSplitEquiv_def, LinearEquiv.apply_symm_apply]
    ext r c
    have hr : r = 0 := Subsingleton.elim r 0; subst hr
    simp [stpRowMat_apply]
  rw [hrow, Matrix.mul_assoc, transpose_mul_kroneckerPermMatrix, Matrix.mul_one]

/-- Direct expression conversion from `M_A^{e₁}` to `M_A^{e₂}` across any two mode bipartitions
whenever `∏ j, n (e₁ (.inr j)) ≠ 0`. -/
theorem lexMatricizeEquiv_convert {a₁ b₁ a₂ b₂ d : ℕ} (n : Fin d → ℕ)
    (e₁ : Fin a₁ ⊕ Fin b₁ ≃ Fin d) (hd₁ : a₁ + b₁ = d)
    (e₂ : Fin a₂ ⊕ Fin b₂ ≃ Fin d) (hd₂ : a₂ + b₂ = d)
    (hnR₁ : (∏ j : Fin b₁, n (e₁ (.inr j))) ≠ 0) {R : Type*} [Semiring R]
    (A : ((s : Fin d) → Fin (n s)) → R) :
    lexMatricizeEquiv n e₂ R A =
      lexRowSplitEquiv (∏ j : Fin b₂, n (e₂ (.inr j))) (∏ i : Fin a₂, n (e₂ (.inl i))) R
        (fun k ↦
          (reindex
            (finCongr (matricize_semiTensor_delta_col_eq n e₁ hnR₁))
            (finCongr (matricize_semiTensor_delta_row_eq n e₁ hd₁ hnR₁))
            (semiTensor (lexMatricizeEquiv n e₁ R A)
              (stpColMat (deltaIdVec (∏ j : Fin b₁, n (e₁ (.inr j))) R)))ᵀ *
          (kroneckerPermMatrix n (splitPerm e₁ hd₁) R *
            (kroneckerPermMatrix n (splitPerm e₂ hd₂) R)ᵀ)) 0
          ((finCongr (splitPerm_prod_eq n e₂ hd₂)).symm k)) := by
  rw [lexMatricizeEquiv_eq_lexRowSplitEquiv_mul_kroneckerPermMatrix n e₂ hd₂ A,
    lexRowStackEquiv_eq_semiTensor_deltaIdVec_mul_kroneckerPermMatrix n e₁ hd₁ hnR₁ A]
  simp only [Matrix.mul_assoc]

end ExpressionConversion

/-! ### 5. Concrete `Fin 2` / `Fin 3` non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for mixed associativity `(A ⋉ B) ⋉ᵥ x = A ⋉ᵥ (B ⋉ᵥ x)` over `ℤ` on coprime
inner dimensions `(2, 3)` and `(2, 3)`. -/
theorem semiTensorVec_coprime_assoc_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 3], ![2, 4]]
    let B : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 2], ![2, 3], ![3, 4]]
    let x : Fin 3 → ℤ := ![1, 1, 1]
    semiTensorVec A (semiTensorVec B x) ≠ 0 ∧
      semiTensorVec (semiTensor A B) x ∘ (finCongr (semiTensor_assoc_row_eq 2 2 3 2 3)).symm =
        semiTensorVec A (semiTensorVec B x) := by
  intro A B x
  refine ⟨fun h0 ↦ ?_, semiTensorVec_semiTensor A B x⟩
  have hpos : 0 < semiTensorVec A (semiTensorVec B x) ⟨0, by decide⟩ := by
    simp only [semiTensorVec_def, mulVec, dotProduct, kroneckerReindex_apply, vecKronecker_apply,
      allOnesVec_apply, Function.comp_apply]
    decide
  rw [h0] at hpos
  simp at hpos

/-- Witness in `Matrix.SemiTensorVecSpace ℝ` exhibiting two distinct vectors `x ≠ y` (`x.dim = 2`,
`y.dim = 4`) at pseudometric distance `dist x y = 0`, together with a `3`-dimensional vector `z`
at positive distance `dist x z = 1 > 0`. -/
theorem semiTensorVecSpace_pseudometric_witness :
    ∃ x y z : SemiTensorVecSpace ℝ,
      x.dim ≠ y.dim ∧ x ≠ y ∧ dist x y = 0 ∧ dist x z = 1 ∧ 0 < dist x z := by
  let x : SemiTensorVecSpace ℝ := ⟨2, by decide, ![1, 3]⟩
  let y : SemiTensorVecSpace ℝ := semiTensorInflate x 2 (by decide)
  let z : SemiTensorVecSpace ℝ := ⟨3, by decide, ![2, 2, 2]⟩
  have hdim : x.dim ≠ y.dim := by decide
  have hne : x ≠ y := fun h ↦ hdim (congrArg SemiTensorVecSpace.dim h)
  have hdxy : dist x y = 0 := by
    rw [dist_semiTensorVecSpace_eq]
    exact semiTensorDist_inflate_right x 2 (by decide)
  have hdxz : dist x z = 1 := by
    have hL : 0 < 6 := by decide
    have hx6 : x.dim ∣ 6 := by decide
    have hz6 : z.dim ∣ 6 := by decide
    rw [dist_semiTensorVecSpace_eq, semiTensorDist_eq_norm_embedCommon hL x z hx6 hz6]
    set e := (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm
    have hemb : embedCommon hx6 x.vec - embedCommon hz6 z.vec = ![-1, -1, -1, 1, 1, 1] := by
      ext k
      fin_cases k <;>
        simp only [embedCommon, x, z, Pi.sub_apply, Function.comp_apply, vecKronecker_apply,
          allOnesVec_apply, mul_one, finProdFinEquiv, Equiv.coe_fn_symm_mk, Fin.divNat,
          finCongr_symm, finCongr_apply, Fin.val_cast] <;>
        norm_num
    have hsq : ‖e ![-1, -1, -1, 1, 1, 1]‖ ^ 2 = 6 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_six]
      simp [e]
      norm_num
    have hnorm : ‖e (embedCommon hx6 x.vec) - e (embedCommon hz6 z.vec)‖ = Real.sqrt 6 := by
      rw [← map_sub, hemb, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / ((6 : ℕ) : ℝ))]
    norm_num
  exact ⟨x, y, z, hdim, hne, hdxy, hdxz, by linarith⟩

/-- Sharpness witness for the `n ≠ 0` hypothesis in `Matrix.semiTensorVec_eq_mulVec` and
`Matrix.stpColMat_lexRowMatrixEquiv_mul` at `m = 1, n = 0, q = 1`: `1 * (Nat.lcm 0 0 / 0) = 0 ≠ 1`,
so the STP output index type is empty while `(A *ᵥ x)` and `V_r(A * X)` have length `1`. -/
theorem semiTensorVec_zero_dim_sharpness_witness :
    1 * (Nat.lcm 0 0 / 0) = 0 ∧
      ¬ Nonempty (Fin (1 * (Nat.lcm 0 0 / 0)) ≃ Fin 1) := by
  refine ⟨by decide, fun ⟨e⟩ ↦ ?_⟩
  have hc := Fintype.card_congr e
  simp at hc

/-- Concrete `3`-mode hypermatrix witness over `ℤ` (`n s = 2`) verifying nontriviality and
expression conversion between `2 × 4` and `4 × 2` bipartition unfoldings. -/
theorem lexMatricizeEquiv_convert_fin_three_witness :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    let e₁ : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
    let e₂ : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
    let i₀ : Fin 3 → Fin 2 := ![0, 1, 0]
    let A : ((s : Fin 3) → Fin (n s)) → ℤ := fun i ↦ if i = i₀ then 5 else 0
    lexMatricizeEquiv n e₁ ℤ A ≠ 0 ∧ lexMatricizeEquiv n e₂ ℤ A ≠ 0 ∧
      lexMatricizeEquiv n e₂ ℤ A =
        lexRowSplitEquiv (∏ j : Fin 1, n (e₂ (.inr j))) (∏ i : Fin 2, n (e₂ (.inl i))) ℤ
          (fun k ↦
            (reindex
              (finCongr (matricize_semiTensor_delta_col_eq n e₁ (by decide)))
              (finCongr (matricize_semiTensor_delta_row_eq n e₁ rfl (by decide)))
              (semiTensor (lexMatricizeEquiv n e₁ ℤ A)
                (stpColMat (deltaIdVec (∏ j : Fin 2, n (e₁ (.inr j))) ℤ)))ᵀ *
            (kroneckerPermMatrix n (splitPerm e₁ rfl) ℤ *
              (kroneckerPermMatrix n (splitPerm e₂ rfl) ℤ)ᵀ)) 0
            ((finCongr (splitPerm_prod_eq n e₂ rfl)).symm k)) := by
  intro n e₁ e₂ i₀ A
  have hA : A i₀ = 5 := by simp [A]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_,
    lexMatricizeEquiv_convert n e₁ rfl e₂ rfl (by decide) A⟩
  · have hv := lexMatricizeEquiv_apply_split n e₁ (R := ℤ) A i₀
    rw [h1, hA] at hv; simp at hv
  · have hv := lexMatricizeEquiv_apply_split n e₂ (R := ℤ) A i₀
    rw [h2, hA] at hv; simp at hv

end Matrix
