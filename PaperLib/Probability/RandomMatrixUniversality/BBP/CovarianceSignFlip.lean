module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SignFlipExpectation

/-!
# Multi-Row Parity Cancellation and Off-Diagonal Resolvent Monomial Bounds

Pure-proof under standard Lean axioms of the multi-row parity cancellation bound for off-diagonal
resolvent monomials on
product entry measures `Measure.pi (entryRowMeasure ν)`, via exact multi-row telescoping into
`ℓ`-fold entry sign-flip differences and the multi-entry sign-flip expectation bound of
`SignFlipExpectation.lean`.

## Main declarations

* `ProbabilityTheory.flipRow`, `ProbabilityTheory.flipRows`, `ProbabilityTheory.flipEntry`,
  `ProbabilityTheory.prefixFlip`, `ProbabilityTheory.occCount`, `ProbabilityTheory.rowColRep`:
  row-sign-flip, single-entry-flip, prefix-flip, endpoint occurrence count, and row-column
  equivalence-class representative map.
* `ProbabilityTheory.linearizedResolvent_flipRow_apply`,
  `ProbabilityTheory.evalMonomial_flipRow_eq`,
  `ProbabilityTheory.evalMonomial_flipRows_of_odd_occ`:
  row-sign-flip parity covariance for `linearizedResolvent` and `evalMonomial`.
* `ProbabilityTheory.sum_signFlip_flipRows_eq_telescope`:
  exact algebraic telescoping identity expressing the `ℓ`-fold row-sign-flip alternating sum as
  a sum over `μ : Fin ℓ → Fin n` of `ℓ`-fold entry-sign-flip alternating sums.
* `ProbabilityTheory.crossCount_rowColRep_ge`:
  fiber-minimum lower bound on `crossCount (rowColRep rows μ) M` when every `rows s` occurs at
  most once across endpoints of an off-diagonal top-left monomial `M`.
* `ProbabilityTheory.product_entry_offDiag_monomial_integral_le`:
  expectation bound `‖∫ evalMonomial (of X) w M ∂P‖ ≤ n^ε * (n^(-1/2))^ℓ * Ψ^k` when `ℓ`
  distinct rows each occur exactly once across the endpoints of `M`.
-/

public section
noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Row-Flip, Prefix-Flip, and Parity Covariance -/

/-- Negate all entries in row `i₀` of `X`. -/
def flipRow {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) :
    Matrix (Fin p) (Fin n) ℂ :=
  Matrix.of fun i μ ↦ if i = i₀ then -X i μ else X i μ

/-- Definitional expansion of `flipRow`. -/
theorem flipRow_def {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) :
    flipRow X i₀ = Matrix.of fun i μ ↦ if i = i₀ then -X i μ else X i μ := by rfl

/-- Negate all entries in rows `{rows s | s ∈ S}` of `X`. -/
def flipRows {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p)
    (S : Finset (Fin ℓ)) : Matrix (Fin p) (Fin n) ℂ :=
  Matrix.of fun i μ ↦ if ∃ s ∈ S, rows s = i then -X i μ else X i μ

/-- Definitional expansion of `flipRows`. -/
theorem flipRows_def {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p)
    (S : Finset (Fin ℓ)) :
    flipRows X rows S =
      Matrix.of fun i μ ↦ if ∃ s ∈ S, rows s = i then -X i μ else X i μ := by rfl

/-- Flipping the empty set of rows leaves `X` unchanged. -/
@[simp] theorem flipRows_empty {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p) :
    flipRows X rows ∅ = X := by
  ext i μ; simp [flipRows_def]

/-- Negate the single entry `(i₀, μ₀)` of `X`. -/
def flipEntry {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) :
    Matrix (Fin p) (Fin n) ℂ :=
  Matrix.of fun i μ ↦ if i = i₀ ∧ μ = μ₀ then -X i μ else X i μ

/-- Definitional expansion of `flipEntry`. -/
theorem flipEntry_def {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) :
    flipEntry X i₀ μ₀ =
      Matrix.of fun i μ ↦ if i = i₀ ∧ μ = μ₀ then -X i μ else X i μ := by rfl

/-- Negate all prefix entries `(rows s, ν)` with `ν < μ s`. -/
def prefixFlip {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p)
    (μ : Fin ℓ → Fin n) : Matrix (Fin p) (Fin n) ℂ :=
  Matrix.of fun i ν ↦ if ∃ s : Fin ℓ, rows s = i ∧ ν < μ s then -X i ν else X i ν

/-- Definitional expansion of `prefixFlip`. -/
theorem prefixFlip_def {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p)
    (μ : Fin ℓ → Fin n) :
    prefixFlip X rows μ =
      Matrix.of fun i ν ↦
        if ∃ s : Fin ℓ, rows s = i ∧ ν < μ s then -X i ν else X i ν := by rfl

/-- Total number of endpoint occurrences of vertex `v : Fin p ⊕ Fin n` in a resolvent monomial
`M`. -/
def occCount {p n : ℕ} (v : Fin p ⊕ Fin n) (M : ResMonomial p n) : ℕ :=
  (M.map fun f ↦ (if f.2.1 = v then 1 else 0) + (if f.2.2 = v then 1 else 0)).sum

/-- Definitional expansion of `occCount`. -/
theorem occCount_def {p n : ℕ} (v : Fin p ⊕ Fin n) (M : ResMonomial p n) :
    occCount v M =
      (M.map fun f ↦
        (if f.2.1 = v then 1 else 0) + (if f.2.2 = v then 1 else 0)).sum := by rfl

/-- The empty monomial has zero occurrences of any vertex. -/
@[simp] theorem occCount_nil {p n : ℕ} (v : Fin p ⊕ Fin n) : occCount v [] = 0 := by
  simp [occCount_def]

/-- Equivalence-class representative map identifying each `Sum.inl (rows s)` with
`Sum.inr (μ s)`. -/
def rowColRep {p n ℓ : ℕ} (rows : Fin ℓ → Fin p) (μ : Fin ℓ → Fin n)
    (v : Fin p ⊕ Fin n) : Fin p ⊕ Fin n :=
  match v with
  | Sum.inl i =>
      if h : ∃ s : Fin ℓ, rows s = i then Sum.inr (μ (Classical.choose h)) else Sum.inl i
  | Sum.inr ν => Sum.inr ν

/-- Definitional expansion of `rowColRep`. -/
theorem rowColRep_def {p n ℓ : ℕ} (rows : Fin ℓ → Fin p) (μ : Fin ℓ → Fin n)
    (v : Fin p ⊕ Fin n) :
    rowColRep rows μ v =
      match v with
      | Sum.inl i =>
          if h : ∃ s : Fin ℓ, rows s = i then Sum.inr (μ (Classical.choose h))
          else Sum.inl i
      | Sum.inr ν => Sum.inr ν := by rfl

/-- `rowColRep` fixes every right-block vertex `Sum.inr ν`. -/
@[simp] theorem rowColRep_inr {p n ℓ : ℕ} (rows : Fin ℓ → Fin p) (μ : Fin ℓ → Fin n) (ν : Fin n) :
    rowColRep rows μ (Sum.inr ν) = Sum.inr ν := by rfl

/-- When `rows` is injective, `rowColRep rows μ` identifies `Sum.inl (rows s)` with
`Sum.inr (μ s)` for every `s : Fin ℓ`. -/
theorem rowColRep_inl_rows {p n ℓ : ℕ} {rows : Fin ℓ → Fin p}
    (hinj : Function.Injective rows) (μ : Fin ℓ → Fin n) (s : Fin ℓ) :
    rowColRep rows μ (Sum.inl (rows s)) = rowColRep rows μ (Sum.inr (μ s)) := by
  rw [rowColRep_def, rowColRep_def]
  have hex : ∃ t : Fin ℓ, rows t = rows s := ⟨s, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : Classical.choose hex = s := hinj (Classical.choose_spec hex)
  rw [hch]

/-- Negating row `i₀` conjugates `linearizedResolvent X w` by the diagonal sign matrix
`diag (if a = Sum.inl i₀ then -1 else 1)`. -/
theorem linearizedResolvent_flipRow_apply {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) {w : ℂ} (hw : w.im ≠ 0) (a b : Fin p ⊕ Fin n) :
    linearizedResolvent (flipRow X i₀) w a b =
      (if a = Sum.inl i₀ then (-1 : ℂ) else 1) *
        (if b = Sum.inl i₀ then (-1 : ℂ) else 1) *
        linearizedResolvent X w a b := by
  let sgn : Fin p ⊕ Fin n → ℂ := fun x ↦ if x = Sum.inl i₀ then (-1 : ℂ) else 1
  let D : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ := Matrix.diagonal sgn
  have hD2 : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun x ↦ sgn x * sgn x) = fun _ ↦ (1 : ℂ) := funext fun x ↦ by
      dsimp only [sgn]; split_ifs <;> ring
    rw [h1, Matrix.diagonal_one]
  have hM : linearizedMatrix (flipRow X i₀) w = D * linearizedMatrix X w * D := by
    ext x y
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [linearizedMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, sgn, Sum.inl.injEq]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, mul_one]; split_ifs <;> ring
        · simp [hij]
      | inr μ =>
        simp only [linearizedMatrix_def, Matrix.fromBlocks_apply₁₂, flipRow_def,
          Matrix.of_apply, sgn, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, mul_one]
        split_ifs <;> ring
    | inr μ =>
      cases y with
      | inl i =>
        simp only [linearizedMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
          flipRow_def, Matrix.of_apply, sgn, reduceCtorEq, ↓reduceIte, Sum.inl.injEq, one_mul]
        split_ifs <;> simp
      | inr ν =>
        simp only [linearizedMatrix_def, Matrix.fromBlocks_apply₂₂, sgn, reduceCtorEq,
          ↓reduceIte, one_mul, mul_one]
  have hinv : D * linearizedResolvent X w * D = linearizedResolvent (flipRow X i₀) w := by
    have hmul : (D * linearizedResolvent X w * D) * linearizedMatrix (flipRow X i₀) w = 1 := by
      rw [hM]
      calc D * linearizedResolvent X w * D * (D * linearizedMatrix X w * D)
          = D * linearizedResolvent X w * (D * D) * linearizedMatrix X w * D := by
              simp only [Matrix.mul_assoc]
        _ = D * (linearizedResolvent X w * linearizedMatrix X w) * D := by
              rw [hD2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = D * D := by rw [linearizedResolvent_mul_linearizedMatrix X hw, Matrix.mul_one]
        _ = 1 := hD2
    calc D * linearizedResolvent X w * D
        = D * linearizedResolvent X w * D *
            (linearizedMatrix (flipRow X i₀) w * linearizedResolvent (flipRow X i₀) w) := by
            rw [linearizedMatrix_mul_linearizedResolvent (flipRow X i₀) hw, Matrix.mul_one]
      _ = ((D * linearizedResolvent X w * D) * linearizedMatrix (flipRow X i₀) w) *
            linearizedResolvent (flipRow X i₀) w := by simp only [Matrix.mul_assoc]
      _ = linearizedResolvent (flipRow X i₀) w := by rw [hmul, Matrix.one_mul]
  rw [← hinv, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  dsimp only [sgn]; ring

/-- Row-flip parity identity for a single monomial: negating row `i₀` multiplies
`evalMonomial X w M` by `(-1) ^ occCount (Sum.inl i₀) M`. -/
theorem evalMonomial_flipRow_eq {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p)
    {w : ℂ} (hw : w.im ≠ 0) :
    ∀ M : ResMonomial p n,
      evalMonomial (flipRow X i₀) w M =
        ((-1 : ℂ) ^ occCount (Sum.inl i₀) M) * evalMonomial X w M
  | [] => by simp [evalMonomial_def, occCount_def]
  | f :: tl => by
    have hfac : bbpEvFac (flipRow X i₀) w f =
        ((-1 : ℂ) ^ ((if f.2.1 = Sum.inl i₀ then 1 else 0) +
          (if f.2.2 = Sum.inl i₀ then 1 else 0))) * bbpEvFac X w f := by
      rcases f with ⟨b, a, c⟩
      have hG := linearizedResolvent_flipRow_apply X i₀ hw a c
      have hsgn : ∀ x : Fin p ⊕ Fin n,
          (if x = Sum.inl i₀ then (-1 : ℂ) else 1) =
            (-1 : ℂ) ^ (if x = Sum.inl i₀ then 1 else 0) := fun x ↦ by split_ifs <;> simp
      have hreal : ∀ x : Fin p ⊕ Fin n,
          star (if x = Sum.inl i₀ then (-1 : ℂ) else 1) =
            (if x = Sum.inl i₀ then (-1 : ℂ) else 1) := fun x ↦ by split_ifs <;> simp
      cases b
      · simp only [bbp_evFac_def, Bool.false_eq_true, ↓reduceIte, hG]
        rw [hsgn a, hsgn c, ← pow_add]
      · simp only [bbp_evFac_def, ↓reduceIte, hG, star_mul, hreal a, hreal c]
        rw [hsgn a, hsgn c, ← pow_add]; ring
    have ih := evalMonomial_flipRow_eq X i₀ hw tl
    simp only [evalMonomial_def, occCount_def, List.map_cons, List.prod_cons,
      List.sum_cons] at ih ⊢
    rw [hfac, ih, pow_add]; ring

/-- If `rows` is injective and every `Sum.inl (rows s)` occurs an odd number of times in `M`, then
`evalMonomial (flipRows X rows S) w M = (-1)^|S| * evalMonomial X w M`. -/
theorem evalMonomial_flipRows_of_odd_occ {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (rows : Fin ℓ → Fin p) (hinj : Function.Injective rows) {w : ℂ} (hw : w.im ≠ 0)
    (M : ResMonomial p n) (hodd : ∀ s : Fin ℓ, Odd (occCount (Sum.inl (rows s)) M))
    (S : Finset (Fin ℓ)) :
    evalMonomial (flipRows X rows S) w M = ((-1 : ℂ) ^ S.card) * evalMonomial X w M := by
  induction S using Finset.induction_on with
  | empty =>
    have heq : flipRows X rows ∅ = X := by ext i μ; simp [flipRows_def]
    simp [heq]
  | @insert s₀ S hs₀ ih =>
    have hstep : flipRows X rows (insert s₀ S) = flipRow (flipRows X rows S) (rows s₀) := by
      ext i μ
      simp only [flipRows_def, flipRow_def, Matrix.of_apply, Finset.mem_insert]
      by_cases hi : i = rows s₀
      · subst hi
        have hnot : ¬∃ s ∈ S, rows s = rows s₀ :=
          fun ⟨s, hs, hEq⟩ ↦ hs₀ (hinj hEq ▸ hs)
        have hex :
            ∃ s, (s = s₀ ∨ s ∈ S) ∧ rows s = rows s₀ := ⟨s₀, Or.inl rfl, rfl⟩
        simp [hnot, hex]
      · simp only [hi, ↓reduceIte]
        have hiff :
            (∃ s, (s = s₀ ∨ s ∈ S) ∧ rows s = i) ↔ ∃ s ∈ S, rows s = i := by
          constructor
          · rintro ⟨s, rfl | hs, hEq⟩
            · exact (hi hEq.symm).elim
            · exact ⟨s, hs, hEq⟩
          · rintro ⟨s, hs, hEq⟩; exact ⟨s, Or.inr hs, hEq⟩
        simp [hiff]
    rw [hstep, evalMonomial_flipRow_eq _ _ hw M, ih, Finset.card_insert_of_notMem hs₀,
      (hodd s₀).neg_one_pow, pow_succ']; ring

/-! ### Section 2: Exact Multi-Row Telescoping and Prefix-Flip Pushforward -/

private def prefixRow {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) :
    Matrix (Fin p) (Fin n) ℂ :=
  Matrix.of fun i ν ↦ if i = i₀ ∧ ν < μ₀ then -X i ν else X i ν

private lemma sum_finset_fin_succ' {m : ℕ} (g : Finset (Fin (m + 1)) → ℂ) :
    ∑ S : Finset (Fin (m + 1)), g S =
      ∑ S₀ : Finset (Fin m),
        (g (S₀.map Fin.castSuccEmb) + g (insert (Fin.last m) (S₀.map Fin.castSuccEmb))) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Finset (Fin (m + 1)) ↦ Fin.last m ∉ S) g, Finset.sum_add_distrib]
  have hnot_last (S₀ : Finset (Fin m)) : Fin.last m ∉ S₀.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro j _; exact Fin.castSucc_ne_last j
  congr 1
  · symm
    refine Finset.sum_bij (fun S₀ _ ↦ S₀.map Fin.castSuccEmb)
      (fun S₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_last S₀⟩) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro S₁ _ S₂ _ h; exact Finset.map_injective Fin.castSuccEmb h
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨S.preimage Fin.castSucc (fun a _ b _ h ↦ Fin.castSucc_injective m h),
        Finset.mem_univ _, ?_⟩
      ext x
      refine Fin.lastCases ?_ (fun j ↦ ?_) x
      · simp [hnot_last, hS]
      · simp only [Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
        exact Finset.mem_preimage
  · symm
    refine Finset.sum_bij (fun S₀ _ ↦ insert (Fin.last m) (S₀.map Fin.castSuccEmb))
      (fun S₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro S₁ _ S₂ _ h
      have her := congrArg (fun T ↦ T.erase (Fin.last m)) h
      rw [Finset.erase_insert (hnot_last S₁), Finset.erase_insert (hnot_last S₂)] at her
      exact Finset.map_injective Fin.castSuccEmb her
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
      refine ⟨S.preimage Fin.castSucc (fun a _ b _ h ↦ Fin.castSucc_injective m h),
        Finset.mem_univ _, ?_⟩
      ext x
      refine Fin.lastCases ?_ (fun j ↦ ?_) x
      · simp [hS]
      · simp only [Finset.mem_insert, Fin.castSucc_ne_last, Finset.mem_map, Fin.coe_castSuccEmb,
          Fin.castSucc_inj, exists_eq_right, false_or]
        exact Finset.mem_preimage

private lemma row_telescope_one {p n : ℕ} (f : Matrix (Fin p) (Fin n) ℂ → ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) :
    f X - f (flipRow X i₀) =
      ∑ μ₀ : Fin n,
        (f (prefixRow X i₀ μ₀) - f (flipEntry (prefixRow X i₀ μ₀) i₀ μ₀)) := by
  let rowPref (k : ℕ) : Matrix (Fin p) (Fin n) ℂ :=
    Matrix.of fun i ν ↦ if i = i₀ ∧ ν.val < k then -X i ν else X i ν
  have h0 : rowPref 0 = X := by ext i ν; simp [rowPref]
  have hn : rowPref n = flipRow X i₀ := by
    ext i ν; simp [rowPref, flipRow_def, ν.isLt]
  have hstep (μ₀ : Fin n) :
      rowPref (μ₀.val + 1) = flipEntry (rowPref μ₀.val) i₀ μ₀ := by
    ext i ν
    simp only [rowPref, flipEntry_def, Matrix.of_apply]
    by_cases hi : i = i₀
    · subst hi
      by_cases hlt : ν.val < μ₀.val
      · have hne : ν ≠ μ₀ := fun h ↦ by omega
        have hlt1 : ν.val < μ₀.val + 1 := by omega
        simp [hlt, hlt1, hne]
      · by_cases heq : ν = μ₀
        · subst heq; simp
        · have hnot1 : ¬(ν.val < μ₀.val + 1) := by
            have : ν.val ≠ μ₀.val := fun h ↦ heq (Fin.ext h)
            omega
          simp [hlt, hnot1, heq]
    · simp [hi]
  have htel := Finset.sum_range_sub' (fun k ↦ f (rowPref k)) n
  rw [h0, hn] at htel
  rw [← htel, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun μ₀ _ ↦ ?_
  rw [hstep μ₀]
  have hpref_eq : rowPref μ₀.val = prefixRow X i₀ μ₀ := by ext i ν; rfl
  rw [hpref_eq]

/-- Exact multi-row telescoping identity: for any injective `rows : Fin ℓ → Fin p` and any
`f : Matrix (Fin p) (Fin n) ℂ → ℂ`,
`∑ S, (-1)^|S| * f (flipRows X rows S) =`
`∑ μ, ∑ S, (-1)^|S| * f (flipEntries (prefixFlip X rows μ) rows μ S)`. -/
theorem sum_signFlip_flipRows_eq_telescope {p n : ℕ} (f : Matrix (Fin p) (Fin n) ℂ → ℂ) :
    ∀ {ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p),
      Function.Injective rows →
      ∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) * f (flipRows X rows S) =
        ∑ μ : Fin ℓ → Fin n, ∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
          f (flipEntries (prefixFlip X rows μ) rows μ S)
  | 0, X, rows, _ => by
    have hS : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    have hμ : (Finset.univ : Finset (Fin 0 → Fin n)) = {Fin.elim0} := by
      ext μ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim μ Fin.elim0
    have h1 : flipRows X rows ∅ = X := by ext i ν; simp [flipRows_def]
    have h2 : flipEntries (prefixFlip X rows Fin.elim0) rows Fin.elim0 ∅ = X := by
      rw [flipEntries_def, multiEntryUpdate_zero]; ext i ν; simp [prefixFlip_def]
    rw [hS, hμ, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, h1, h2]
  | m + 1, X, rows, hinj => by
    let rows' : Fin m → Fin p := rows ∘ Fin.castSucc
    let i_l : Fin p := rows (Fin.last m)
    have hinj' : Function.Injective rows' := fun a b h ↦ Fin.castSucc_injective m (hinj h)
    have hne_last (s : Fin m) : rows' s ≠ i_l := fun h ↦ Fin.castSucc_ne_last s (hinj h)
    rw [sum_finset_fin_succ']
    have hcard_not (S₀ : Finset (Fin m)) : (S₀.map Fin.castSuccEmb).card = S₀.card :=
      Finset.card_map _
    have hcard_in (S₀ : Finset (Fin m)) :
        (insert (Fin.last m) (S₀.map Fin.castSuccEmb)).card = S₀.card + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_map]
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro j _; exact Fin.castSucc_ne_last j
    have hflip_not (S₀ : Finset (Fin m)) :
        flipRows X rows (S₀.map Fin.castSuccEmb) = flipRows X rows' S₀ := by
      ext i ν; simp only [flipRows_def, Matrix.of_apply, Finset.mem_map, Fin.castSuccEmb_apply]
      refine if_congr ?_ rfl rfl
      exact ⟨fun ⟨s, ⟨j, hj, hjs⟩, hEq⟩ ↦
          ⟨j, hj, by dsimp only [rows', Function.comp_apply]; rwa [hjs]⟩,
        fun ⟨j, hj, hEq⟩ ↦ ⟨j.castSucc, ⟨j, hj, rfl⟩, hEq⟩⟩
    have hflip_in (S₀ : Finset (Fin m)) :
        flipRows X rows (insert (Fin.last m) (S₀.map Fin.castSuccEmb)) =
          flipRow (flipRows X rows' S₀) i_l := by
      ext i ν
      simp only [flipRows_def, flipRow_def, Matrix.of_apply, Finset.mem_insert, Finset.mem_map,
        Fin.castSuccEmb_apply]
      by_cases hi : i = i_l
      · subst hi
        have hnot : ¬∃ s ∈ S₀, rows' s = i_l := fun ⟨s, _, hEq⟩ ↦ hne_last s hEq
        have hex : ∃ s, (s = Fin.last m ∨ ∃ a ∈ S₀, a.castSucc = s) ∧ rows s = i_l :=
          ⟨Fin.last m, Or.inl rfl, rfl⟩
        simp [hnot, hex]
      · simp only [hi, ↓reduceIte]
        have hiff : (∃ s, (s = Fin.last m ∨ ∃ a ∈ S₀, a.castSucc = s) ∧ rows s = i) ↔
            ∃ s ∈ S₀, rows' s = i := by
          constructor
          · rintro ⟨s, rfl | ⟨a, ha, rfl⟩, hEq⟩
            · exact (hi hEq.symm).elim
            · exact ⟨a, ha, hEq⟩
          · rintro ⟨a, ha, hEq⟩; exact ⟨a.castSucc, Or.inr ⟨a, ha, rfl⟩, hEq⟩
        simp [hiff]
    have hcomm1 (S₀ : Finset (Fin m)) (μ_l : Fin n) :
        prefixRow (flipRows X rows' S₀) i_l μ_l =
          flipRows (prefixRow X i_l μ_l) rows' S₀ := by
      ext i ν; simp only [prefixRow, flipRows_def, Matrix.of_apply]
      by_cases hi : i = i_l
      · subst hi
        have hnot : ¬∃ s ∈ S₀, rows' s = i_l := fun ⟨s, _, hEq⟩ ↦ hne_last s hEq
        simp [hnot]
      · simp [hi]
    have hcomm2 (S₀ : Finset (Fin m)) (μ_l : Fin n) :
        flipEntry (prefixRow (flipRows X rows' S₀) i_l μ_l) i_l μ_l =
          flipRows (flipEntry (prefixRow X i_l μ_l) i_l μ_l) rows' S₀ := by
      ext i ν; simp only [flipEntry_def, prefixRow, flipRows_def, Matrix.of_apply]
      by_cases hi : i = i_l
      · subst hi
        have hnot : ¬∃ s ∈ S₀, rows' s = i_l := fun ⟨s, _, hEq⟩ ↦ hne_last s hEq
        simp [hnot]
      · simp [hi]
    have hlhs_step :
        ∑ S₀ : Finset (Fin m),
          (((-1 : ℂ) ^ (S₀.map Fin.castSuccEmb).card) *
              f (flipRows X rows (S₀.map Fin.castSuccEmb)) +
            ((-1 : ℂ) ^ (insert (Fin.last m) (S₀.map Fin.castSuccEmb)).card) *
              f (flipRows X rows (insert (Fin.last m) (S₀.map Fin.castSuccEmb)))) =
        ∑ μ_l : Fin n,
          ((∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
              f (flipRows (prefixRow X i_l μ_l) rows' S₀)) -
            (∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
              f (flipRows (flipEntry (prefixRow X i_l μ_l) i_l μ_l) rows' S₀))) := by
      calc ∑ S₀ : Finset (Fin m), _
          = ∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
              (f (flipRows X rows' S₀) - f (flipRow (flipRows X rows' S₀) i_l)) := by
            refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
            rw [hcard_not, hcard_in, hflip_not, hflip_in, pow_succ]; ring
        _ = ∑ S₀ : Finset (Fin m), ∑ μ_l : Fin n, ((-1 : ℂ) ^ S₀.card) *
              (f (flipRows (prefixRow X i_l μ_l) rows' S₀) -
                f (flipRows (flipEntry (prefixRow X i_l μ_l) i_l μ_l) rows' S₀)) := by
            refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
            rw [row_telescope_one f (flipRows X rows' S₀) i_l, Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ_l _ ↦ ?_
            rw [hcomm2 S₀ μ_l, hcomm1 S₀ μ_l]
        _ = ∑ μ_l : Fin n, ∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
              (f (flipRows (prefixRow X i_l μ_l) rows' S₀) -
                f (flipRows (flipEntry (prefixRow X i_l μ_l) i_l μ_l) rows' S₀)) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun μ_l _ ↦ ?_
            simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
    rw [hlhs_step]
    let eμ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin n) (Fin.last m)).toEquiv
    have hIH_step (μ_l : Fin n) :
        (∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
            f (flipRows (prefixRow X i_l μ_l) rows' S₀)) -
          (∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
            f (flipRows (flipEntry (prefixRow X i_l μ_l) i_l μ_l) rows' S₀)) =
        ∑ μ' : Fin m → Fin n, ∑ S : Finset (Fin (m + 1)), ((-1 : ℂ) ^ S.card) *
          f (flipEntries (prefixFlip X rows (eμ.symm (μ_l, μ')))
            rows (eμ.symm (μ_l, μ')) S) := by
      rw [sum_signFlip_flipRows_eq_telescope f _ rows' hinj',
        sum_signFlip_flipRows_eq_telescope f _ rows' hinj', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ' _ ↦ ?_
      let μ : Fin (m + 1) → Fin n := eμ.symm (μ_l, μ')
      have hμ_last : μ (Fin.last m) = μ_l := by
        change Fin.insertNth (α := fun _ ↦ Fin n) (Fin.last m) μ_l μ' (Fin.last m) = μ_l
        exact Fin.insertNth_apply_same (α := fun _ ↦ Fin n) (Fin.last m) μ_l μ'
      have hμ_cast (s : Fin m) : μ s.castSucc = μ' s := by
        change Fin.insertNth (α := fun _ ↦ Fin n) (Fin.last m) μ_l μ' s.castSucc = μ' s
        rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
      have hinj_rc : Function.Injective (fun s : Fin (m + 1) ↦ (rows s, μ s)) :=
        fun a b h ↦ hinj (congrArg Prod.fst h)
      have hinj_rc' : Function.Injective (fun s : Fin m ↦ (rows' s, μ' s)) :=
        fun a b h ↦ hinj' (congrArg Prod.fst h)
      have hmat0 (S₀ : Finset (Fin m)) :
          flipEntries (prefixFlip (prefixRow X i_l μ_l) rows' μ') rows' μ' S₀ =
            flipEntries (prefixFlip X rows μ) rows μ (S₀.map Fin.castSuccEmb) := by
        ext i ν
        rw [flipEntries_def, flipEntries_def, multiEntryUpdate_apply_of_inj _ rows' μ' hinj_rc',
          multiEntryUpdate_apply_of_inj _ rows μ hinj_rc, Fin.sum_univ_castSucc]
        simp only [prefixFlip_def, prefixRow, Matrix.of_apply, Finset.mem_map,
          Fin.castSuccEmb_apply]
        have hnot_last : ¬(∃ a ∈ S₀, a.castSucc = Fin.last m) :=
          fun ⟨a, _, h⟩ ↦ Fin.castSucc_ne_last a h
        simp only [hnot_last, ↓reduceIte, ite_self, add_zero]
        have hbase : (if ∃ s : Fin m, rows' s = i ∧ ν < μ' s then
              -(if i = i_l ∧ ν < μ_l then -X i ν else X i ν)
            else if i = i_l ∧ ν < μ_l then -X i ν else X i ν) =
            if ∃ s : Fin (m + 1), rows s = i ∧ ν < μ s then -X i ν else X i ν := by
          by_cases hi : i = i_l
          · subst hi
            have h1 : ¬∃ s : Fin m, rows' s = i_l ∧ ν < μ' s :=
              fun ⟨s, h, _⟩ ↦ hne_last s h
            have h2 : (∃ s : Fin (m + 1), rows s = i_l ∧ ν < μ s) ↔ ν < μ_l := by
              constructor
              · rintro ⟨s, hs, hlt⟩
                have hs' : s = Fin.last m := hinj hs
                subst hs'; rwa [hμ_last] at hlt
              · intro hlt; exact ⟨Fin.last m, rfl, hμ_last.symm ▸ hlt⟩
            simp [h1, h2]
          · have h2 : (∃ s : Fin (m + 1), rows s = i ∧ ν < μ s) ↔
                ∃ s : Fin m, rows' s = i ∧ ν < μ' s := by
              constructor
              · rintro ⟨s, hs, hlt⟩
                refine Fin.lastCases (fun hs' _ ↦ (hi hs'.symm).elim)
                  (fun j hs' hlt' ↦ ⟨j, hs', hμ_cast j ▸ hlt'⟩) s hs hlt
              · rintro ⟨j, hj, hlt⟩; exact ⟨j.castSucc, hj, (hμ_cast j).symm ▸ hlt⟩
            simp [hi, h2]
        rw [hbase]; congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hne_s : rows' s ≠ i_l := hne_last s
        have hnot_lt_s : ¬(∃ t : Fin m, rows' t = rows' s ∧ μ' s < μ' t) := by
          rintro ⟨t, hEq, hlt⟩; have := hinj' hEq; subst this; exact lt_irrefl _ hlt
        have hnot_lt_full :
            ¬(∃ t : Fin (m + 1), rows t = rows s.castSucc ∧ μ' s < μ t) := by
          rintro ⟨t, hEq, hlt⟩
          have ht : t = s.castSucc := hinj hEq
          subst ht; rw [hμ_cast s] at hlt; exact lt_irrefl _ hlt
        have hmem_iff : (∃ a ∈ S₀, a.castSucc = s.castSucc) ↔ s ∈ S₀ :=
          ⟨fun ⟨a, ha, h⟩ ↦ Fin.castSucc_injective m h ▸ ha, fun hs ↦ ⟨s, hs, rfl⟩⟩
        simp only [hmem_iff, hnot_lt_s, hμ_cast s, hnot_lt_full, hne_s, false_and, ↓reduceIte]
        rfl
      have hmat1 (S₀ : Finset (Fin m)) :
          flipEntries (prefixFlip (flipEntry (prefixRow X i_l μ_l) i_l μ_l) rows' μ')
              rows' μ' S₀ =
            flipEntries (prefixFlip X rows μ) rows μ
              (insert (Fin.last m) (S₀.map Fin.castSuccEmb)) := by
        ext i ν
        rw [flipEntries_def, flipEntries_def, multiEntryUpdate_apply_of_inj _ rows' μ' hinj_rc',
          multiEntryUpdate_apply_of_inj _ rows μ hinj_rc, Fin.sum_univ_castSucc]
        simp only [prefixFlip_def, flipEntry_def, prefixRow, Matrix.of_apply, Finset.mem_insert,
          Finset.mem_map, Fin.castSuccEmb_apply, true_or, ↓reduceIte]
        have hnot_lt_last : ¬(∃ t : Fin (m + 1), rows t = i_l ∧ μ_l < μ t) := by
          rintro ⟨t, hEq, hlt⟩
          have ht : t = Fin.last m := hinj hEq
          subst ht; rw [hμ_last] at hlt; exact lt_irrefl _ hlt
        have hsum_eq :
            (∑ x : Fin m, if i = rows' x ∧ ν = μ' x then
              if x ∈ S₀ then
                (-2 : ℂ) * (if ∃ s : Fin m, rows' s = rows' x ∧ μ' x < μ' s then
                  -(if rows' x = i_l ∧ μ' x = μ_l then
                      -(if rows' x = i_l ∧ μ' x < μ_l then -X (rows' x) (μ' x)
                        else X (rows' x) (μ' x))
                    else if rows' x = i_l ∧ μ' x < μ_l then -X (rows' x) (μ' x)
                      else X (rows' x) (μ' x))
                  else if rows' x = i_l ∧ μ' x = μ_l then
                      -(if rows' x = i_l ∧ μ' x < μ_l then -X (rows' x) (μ' x)
                        else X (rows' x) (μ' x))
                    else if rows' x = i_l ∧ μ' x < μ_l then -X (rows' x) (μ' x)
                      else X (rows' x) (μ' x))
              else 0 else 0) =
            ∑ x : Fin m, if i = rows x.castSucc ∧ ν = μ x.castSucc then
              if x.castSucc = Fin.last m ∨ ∃ a ∈ S₀, a.castSucc = x.castSucc then
                (-2 : ℂ) * (if ∃ s : Fin (m + 1),
                      rows s = rows x.castSucc ∧ μ x.castSucc < μ s
                  then -X (rows x.castSucc) (μ x.castSucc)
                  else X (rows x.castSucc) (μ x.castSucc))
              else 0 else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hne_s : rows' s ≠ i_l := hne_last s
          have hnot_lt_s : ¬(∃ t : Fin m, rows' t = rows' s ∧ μ' s < μ' t) := by
            rintro ⟨t, hEq, hlt⟩; have := hinj' hEq; subst this; exact lt_irrefl _ hlt
          have hnot_lt_full :
              ¬(∃ t : Fin (m + 1), rows t = rows s.castSucc ∧ μ' s < μ t) := by
            rintro ⟨t, hEq, hlt⟩
            have ht : t = s.castSucc := hinj hEq
            subst ht; rw [hμ_cast s] at hlt; exact lt_irrefl _ hlt
          have hmem_iff :
              (s.castSucc = Fin.last m ∨ ∃ a ∈ S₀, a.castSucc = s.castSucc) ↔ s ∈ S₀ :=
            ⟨fun h ↦ h.elim (fun h1 ↦ (Fin.castSucc_ne_last s h1).elim)
                (fun ⟨a, ha, h2⟩ ↦ Fin.castSucc_injective m h2 ▸ ha),
              fun hs ↦ Or.inr ⟨s, hs, rfl⟩⟩
          simp only [hmem_iff, hnot_lt_s, hμ_cast s, hnot_lt_full, hne_s, false_and, ↓reduceIte]
          rfl
        rw [hsum_eq, ← add_assoc]
        have hbase : (if ∃ s : Fin m, rows' s = i ∧ ν < μ' s then
              -(if i = i_l ∧ ν = μ_l then -(if i = i_l ∧ ν < μ_l then -X i ν else X i ν)
                else if i = i_l ∧ ν < μ_l then -X i ν else X i ν)
            else if i = i_l ∧ ν = μ_l then -(if i = i_l ∧ ν < μ_l then -X i ν else X i ν)
              else if i = i_l ∧ ν < μ_l then -X i ν else X i ν) =
            (if ∃ s : Fin (m + 1), rows s = i ∧ ν < μ s then -X i ν else X i ν) +
              (if i = i_l ∧ ν = μ_l then (-2 : ℂ) * X i_l μ_l else 0) := by
          by_cases hi : i = i_l
          · subst hi
            have h1 : ¬∃ s : Fin m, rows' s = i_l ∧ ν < μ' s :=
              fun ⟨s, h, _⟩ ↦ hne_last s h
            have h2 : (∃ s : Fin (m + 1), rows s = i_l ∧ ν < μ s) ↔ ν < μ_l := by
              constructor
              · rintro ⟨s, hs, hlt⟩
                have hs' : s = Fin.last m := hinj hs
                subst hs'; rwa [hμ_last] at hlt
              · intro hlt; exact ⟨Fin.last m, rfl, hμ_last.symm ▸ hlt⟩
            simp only [h1, h2, true_and, ↓reduceIte]
            by_cases hν : ν = μ_l
            · subst hν; simp; ring
            · simp [hν]
          · have h2 : (∃ s : Fin (m + 1), rows s = i ∧ ν < μ s) ↔
                ∃ s : Fin m, rows' s = i ∧ ν < μ' s := by
              constructor
              · rintro ⟨s, hs, hlt⟩
                refine Fin.lastCases (fun hs' _ ↦ (hi hs'.symm).elim)
                  (fun j hs' hlt' ↦ ⟨j, hs', hμ_cast j ▸ hlt'⟩) s hs hlt
              · rintro ⟨j, hj, hlt⟩; exact ⟨j.castSucc, hj, (hμ_cast j).symm ▸ hlt⟩
            simp [hi, h2]
        have hlast_term : (if i = rows (Fin.last m) ∧ ν = μ (Fin.last m) then
              (-2 : ℂ) * (if ∃ s : Fin (m + 1),
                    rows s = rows (Fin.last m) ∧ μ (Fin.last m) < μ s
                then -X (rows (Fin.last m)) (μ (Fin.last m))
                else X (rows (Fin.last m)) (μ (Fin.last m)))
              else 0) = if i = i_l ∧ ν = μ_l then (-2 : ℂ) * X i_l μ_l else 0 := by
          simp only [i_l, hμ_last, hnot_lt_last, ↓reduceIte]
        rw [hlast_term, hbase]; ring
      rw [sum_finset_fin_succ', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
      rw [hcard_not, hcard_in, hmat0, hmat1, pow_succ]; ring
    simp_rw [hIH_step]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun q _ ↦ eμ.symm q) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ eμ.symm.injective h)
      (fun μ _ ↦ ⟨eμ μ, Finset.mem_univ _, eμ.symm_apply_apply μ⟩)
      (fun _ _ ↦ rfl)

/-- Prefix-flipped entry measure family `ν_μ` obtained by pushing forward `ν i ν'` under
`Neg.neg` whenever `∃ s, rows s = i ∧ ν' < μ s`. -/
def signedEntryMeasure {p n ℓ : ℕ} (ν : Fin p → Fin n → Measure ℂ) (rows : Fin ℓ → Fin p)
    (μ : Fin ℓ → Fin n) (i : Fin p) (ν' : Fin n) : Measure ℂ :=
  if ∃ s : Fin ℓ, rows s = i ∧ ν' < μ s then (ν i ν').map Neg.neg else ν i ν'

/-- Definitional expansion of `signedEntryMeasure`. -/
theorem signedEntryMeasure_def {p n ℓ : ℕ} (ν : Fin p → Fin n → Measure ℂ)
    (rows : Fin ℓ → Fin p) (μ : Fin ℓ → Fin n) (i : Fin p) (ν' : Fin n) :
    signedEntryMeasure ν rows μ i ν' =
      if ∃ s : Fin ℓ, rows s = i ∧ ν' < μ s then
        (ν i ν').map Neg.neg
      else ν i ν' := by rfl

/-- Each `signedEntryMeasure ν rows μ i ν'` is a probability measure whenever `ν i ν'` is. -/
theorem isProbabilityMeasure_signedEntryMeasure {p n ℓ : ℕ}
    (ν : Fin p → Fin n → Measure ℂ) [∀ i ν', IsProbabilityMeasure (ν i ν')]
    (rows : Fin ℓ → Fin p) (μ : Fin ℓ → Fin n) (i : Fin p) (ν' : Fin n) :
    IsProbabilityMeasure (signedEntryMeasure ν rows μ i ν') := by
  rw [signedEntryMeasure_def]
  split_ifs
  · exact ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ]; simp⟩
  · infer_instance

private lemma measurePreserving_prefixFlip_aux {p n ℓ : ℕ}
    (ν ν' : Fin p → Fin n → Measure ℂ) [∀ i ν₁, IsProbabilityMeasure (ν' i ν₁)]
    (rows : Fin ℓ → Fin p) (μ : Fin ℓ → Fin n)
    (h : ∀ i ν₁, ν' i ν₁ = signedEntryMeasure ν rows μ i ν₁) :
    MeasurePreserving
      (fun (X : Fin p → Fin n → ℂ) i ν₁ ↦
        if ∃ s : Fin ℓ, rows s = i ∧ ν₁ < μ s then -X i ν₁ else X i ν₁)
      (Measure.pi (entryRowMeasure ν)) (Measure.pi (entryRowMeasure ν')) := by
  refine measurePreserving_pi (entryRowMeasure ν) (entryRowMeasure ν')
    (f := fun i row ν₁ ↦ if ∃ s : Fin ℓ, rows s = i ∧ ν₁ < μ s then -row ν₁ else row ν₁)
    fun i ↦ ?_
  rw [entryRowMeasure_def, entryRowMeasure_def]
  refine measurePreserving_pi (ν i) (ν' i)
    (f := fun ν₁ z ↦ if ∃ s : Fin ℓ, rows s = i ∧ ν₁ < μ s then -z else z) fun ν₁ ↦ ?_
  rw [h i ν₁, signedEntryMeasure_def]
  by_cases hcond : ∃ s : Fin ℓ, rows s = i ∧ ν₁ < μ s
  · simp only [hcond, ↓reduceIte]; exact ⟨measurable_neg, rfl⟩
  · simp only [hcond, ↓reduceIte]; exact MeasurePreserving.id _

/-- Curried prefix-flip map pushes `Measure.pi (entryRowMeasure ν)` forward to
`Measure.pi (entryRowMeasure (signedEntryMeasure ν rows μ))`. -/
theorem measurePreserving_prefixFlipCurried {p n ℓ : ℕ} (ν : Fin p → Fin n → Measure ℂ)
    [∀ i ν', IsProbabilityMeasure (ν i ν')] (rows : Fin ℓ → Fin p) (μ : Fin ℓ → Fin n) :
    MeasurePreserving
      (fun (X : Fin p → Fin n → ℂ) i ν' ↦
        if ∃ s : Fin ℓ, rows s = i ∧ ν' < μ s then -X i ν' else X i ν')
      (Measure.pi (entryRowMeasure ν))
      (Measure.pi (entryRowMeasure (signedEntryMeasure ν rows μ))) :=
  @measurePreserving_prefixFlip_aux p n ℓ ν (signedEntryMeasure ν rows μ)
    (isProbabilityMeasure_signedEntryMeasure ν rows μ) rows μ (fun _ _ ↦ rfl)

/-! ### Section 3: Cross-Class Edge Lower Bound and Image-Cardinality Counting -/

/-- Fiber-minimum lower bound on cross-class edges: if `M` consists of off-diagonal top-left
factors `(b, Sum.inl x, Sum.inl y)` with `x ≠ y` and every `Sum.inl (rows s)` occurs at most
once across endpoints of `M`, then
`M.length - (ℓ - (Finset.univ.image μ).card) ≤ crossCount (rowColRep rows μ) M`. -/
theorem crossCount_rowColRep_ge {p n ℓ : ℕ} (rows : Fin ℓ → Fin p)
    (μ : Fin ℓ → Fin n) (M : ResMonomial p n)
    (hoff : ∀ f ∈ M, ∃ x y : Fin p, x ≠ y ∧ f.2.1 = Sum.inl x ∧ f.2.2 = Sum.inl y)
    (hocc : ∀ s : Fin ℓ, occCount (Sum.inl (rows s)) M ≤ 1) :
    M.length - (ℓ - (Finset.univ.image μ).card) ≤ crossCount (rowColRep rows μ) M := by
  have hcross_eq : crossCount (rowColRep rows μ) M =
      (Finset.univ.filter fun idx : Fin M.length ↦
        rowColRep rows μ (M[idx.val].2.1) ≠ rowColRep rows μ (M[idx.val].2.2)).card := by
    clear hoff hocc
    rw [crossCount_def]
    induction M with
    | nil => simp
    | cons f tl ih =>
      simp only [List.length_cons]
      have hcard_split :
          (Finset.univ.filter fun idx : Fin (tl.length + 1) ↦
              rowColRep rows μ ((f :: tl)[idx.val].2.1) ≠
                rowColRep rows μ ((f :: tl)[idx.val].2.2)).card =
          (if rowColRep rows μ f.2.1 ≠ rowColRep rows μ f.2.2 then 1 else 0) +
            (Finset.univ.filter fun idx : Fin tl.length ↦
              rowColRep rows μ (tl[idx.val].2.1) ≠
                rowColRep rows μ (tl[idx.val].2.2)).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
        rfl
      rw [hcard_split, ← ih]
      by_cases hne : rowColRep rows μ f.2.1 ≠ rowColRep rows μ f.2.2
      · simp [hne, add_comm]
      · simp [hne]
  have hocc_uniq (s : Fin ℓ) (idx₁ idx₂ : Fin M.length)
      (h₁ : M[idx₁.val].2.1 = Sum.inl (rows s) ∨ M[idx₁.val].2.2 = Sum.inl (rows s))
      (h₂ : M[idx₂.val].2.1 = Sum.inl (rows s) ∨ M[idx₂.val].2.2 = Sum.inl (rows s)) :
      idx₁ = idx₂ := by
    by_contra hne
    have hsum_eq : occCount (Sum.inl (rows s)) M =
        ∑ idx : Fin M.length,
          ((if M[idx.val].2.1 = Sum.inl (rows s) then 1 else 0) +
            (if M[idx.val].2.2 = Sum.inl (rows s) then 1 else 0)) := by
      rw [occCount_def, ← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
    have hge1 (idx : Fin M.length)
        (h : M[idx.val].2.1 = Sum.inl (rows s) ∨ M[idx.val].2.2 = Sum.inl (rows s)) :
        1 ≤ (if M[idx.val].2.1 = Sum.inl (rows s) then 1 else 0) +
          (if M[idx.val].2.2 = Sum.inl (rows s) then 1 else 0) := by
      rcases h with h | h <;> simp [h]
    have hpair : 2 ≤ ∑ idx : Fin M.length,
        ((if M[idx.val].2.1 = Sum.inl (rows s) then 1 else 0) +
          (if M[idx.val].2.2 = Sum.inl (rows s) then 1 else 0)) := by
      have hsub : ({idx₁, idx₂} : Finset (Fin M.length)) ⊆ Finset.univ := Finset.subset_univ _
      calc 2 = 1 + 1 := rfl
        _ ≤ ((if M[idx₁.val].2.1 = Sum.inl (rows s) then 1 else 0) +
              (if M[idx₁.val].2.2 = Sum.inl (rows s) then 1 else 0)) +
            ((if M[idx₂.val].2.1 = Sum.inl (rows s) then 1 else 0) +
              (if M[idx₂.val].2.2 = Sum.inl (rows s) then 1 else 0)) :=
            Nat.add_le_add (hge1 idx₁ h₁) (hge1 idx₂ h₂)
        _ = ∑ idx ∈ ({idx₁, idx₂} : Finset (Fin M.length)),
              ((if M[idx.val].2.1 = Sum.inl (rows s) then 1 else 0) +
                (if M[idx.val].2.2 = Sum.inl (rows s) then 1 else 0)) := by
            rw [Finset.sum_pair hne]
        _ ≤ _ := Finset.sum_le_sum_of_subset hsub
    have := hocc s
    omega
  let nonCross : Finset (Fin M.length) := Finset.univ.filter fun idx ↦
    rowColRep rows μ (M[idx.val].2.1) = rowColRep rows μ (M[idx.val].2.2)
  let nonMin : Finset (Fin ℓ) :=
    Finset.univ.filter fun s ↦ ∃ t : Fin ℓ, t < s ∧ μ t = μ s
  have hnonMin_card : nonMin.card = ℓ - (Finset.univ.image μ).card := by
    let mins : Finset (Fin ℓ) :=
      Finset.univ.filter fun s ↦ ∀ t : Fin ℓ, μ t = μ s → s ≤ t
    have hdisj : nonMin.card + mins.card = ℓ := by
      have hcompl :
          mins = Finset.univ.filter fun s ↦ ¬(∃ t : Fin ℓ, t < s ∧ μ t = μ s) := by
        ext s
        simp only [mins, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        exact ⟨fun h t hlt hEq ↦ not_lt.mpr (h t hEq) hlt,
          fun h t hEq ↦ le_of_not_gt fun hlt ↦ h t hlt hEq⟩
      rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hmins_card : mins.card = (Finset.univ.image μ).card := by
      refine Finset.card_bij (fun s _ ↦ μ s)
        (fun s _ ↦ Finset.mem_image_of_mem μ (Finset.mem_univ s)) ?_ ?_
      · intro s₁ h₁ s₂ h₂ hEq
        simp only [mins, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact le_antisymm (h₁ s₂ hEq.symm) (h₂ s₁ hEq)
      · intro b hb
        have hne : (Finset.univ.filter fun t : Fin ℓ ↦ μ t = b).Nonempty := by
          rcases Finset.mem_image.mp hb with ⟨t, _, rfl⟩
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
        let s := (Finset.univ.filter fun t : Fin ℓ ↦ μ t = b).min' hne
        have hs_mem := Finset.min'_mem _ hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs_mem
        refine ⟨s, ?_, hs_mem⟩
        simp only [mins, Finset.mem_filter, Finset.mem_univ, true_and]
        intro t ht
        exact Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.trans hs_mem⟩)
    omega
  have hex_pair (idx : Fin M.length) (hidx : idx ∈ nonCross) :
      ∃ s₁ s₂ : Fin ℓ, s₁ < s₂ ∧ μ s₁ = μ s₂ ∧
        (M[idx.val].2.1 = Sum.inl (rows s₂) ∨ M[idx.val].2.2 = Sum.inl (rows s₂)) := by
    simp only [nonCross, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    obtain ⟨x, y, hxy, hx, hy⟩ := hoff M[idx.val] (List.getElem_mem idx.isLt)
    rw [hx, hy, rowColRep_def, rowColRep_def] at hidx
    by_cases h1 : ∃ s : Fin ℓ, rows s = x
    · by_cases h2 : ∃ s : Fin ℓ, rows s = y
      · simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq] at hidx
        let a := Classical.choose h1
        let b := Classical.choose h2
        have ha : rows a = x := Classical.choose_spec h1
        have hb : rows b = y := Classical.choose_spec h2
        have hab : a ≠ b := fun h ↦ hxy (ha.symm.trans (h ▸ hb))
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · exact ⟨a, b, hlt, hidx, Or.inr (hy.trans (congrArg Sum.inl hb.symm))⟩
        · exact ⟨b, a, hlt, hidx.symm, Or.inl (hx.trans (congrArg Sum.inl ha.symm))⟩
      · simp [h1, h2] at hidx
    · by_cases h2 : ∃ s : Fin ℓ, rows s = y
      · simp [h1, h2] at hidx
      · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq] at hidx
        exact (hxy hidx).elim
  have hnonCross_le : nonCross.card ≤ nonMin.card := by
    by_cases hℓ : ℓ = 0
    · subst hℓ
      have hempty : nonCross = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro idx hidx
        obtain ⟨s₁, _⟩ := hex_pair idx hidx
        exact s₁.elim0
      simp [hempty]
    · have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
      let ψ : Fin M.length → Fin ℓ := fun idx ↦
        if h : idx ∈ nonCross then Classical.choose (Classical.choose_spec (hex_pair idx h))
        else ⟨0, hℓpos⟩
      refine Finset.card_le_card_of_injOn ψ ?_ ?_
      · intro idx hidx
        rw [Finset.mem_coe] at hidx
        have hψ : ψ idx = Classical.choose (Classical.choose_spec (hex_pair idx hidx)) := by
          dsimp only [ψ]; simp only [hidx, ↓reduceDIte]
        rw [Finset.mem_coe, hψ]
        simp only [nonMin, Finset.mem_filter, Finset.mem_univ, true_and]
        have hspec := Classical.choose_spec (Classical.choose_spec (hex_pair idx hidx))
        exact ⟨Classical.choose (hex_pair idx hidx), hspec.1, hspec.2.1⟩
      · intro idx₁ h₁ idx₂ h₂ hEq
        rw [Finset.mem_coe] at h₁ h₂
        have hψ₁ : ψ idx₁ =
            Classical.choose (Classical.choose_spec (hex_pair idx₁ h₁)) := by
          dsimp only [ψ]; simp only [h₁, ↓reduceDIte]
        have hψ₂ : ψ idx₂ =
            Classical.choose (Classical.choose_spec (hex_pair idx₂ h₂)) := by
          dsimp only [ψ]; simp only [h₂, ↓reduceDIte]
        rw [hψ₁, hψ₂] at hEq
        have hs₁ := (Classical.choose_spec (Classical.choose_spec (hex_pair idx₁ h₁))).2.2
        have hs₂ := (Classical.choose_spec (Classical.choose_spec (hex_pair idx₂ h₂))).2.2
        rw [hEq] at hs₁
        exact hocc_uniq _ idx₁ idx₂ hs₁ hs₂
  have hsum_card : nonCross.card + crossCount (rowColRep rows μ) M = M.length := by
    rw [hcross_eq]
    dsimp only [nonCross]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M.length)))
      (p := fun idx : Fin M.length ↦
        rowColRep rows μ (M[idx.val].2.1) = rowColRep rows μ (M[idx.val].2.2))
    simpa [Fintype.card_fin] using this
  omega

/-- Counting functions `μ : Fin ℓ → Fin n` whose image has cardinality `c`: there are at most
`c ^ ℓ * n ^ c` such functions. -/
theorem card_fun_image_card_eq_le (ℓ n c : ℕ) :
    (Finset.univ.filter fun μ : Fin ℓ → Fin n ↦ (Finset.univ.image μ).card = c).card ≤
      c ^ ℓ * n ^ c := by
  let S_c : Finset (Fin ℓ → Fin n) :=
    Finset.univ.filter fun μ : Fin ℓ → Fin n ↦ (Finset.univ.image μ).card = c
  let sets_c : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard c
  have hbiUnion : S_c ⊆ sets_c.biUnion fun T ↦
      Finset.univ.filter fun μ : Fin ℓ → Fin n ↦ ∀ s : Fin ℓ, μ s ∈ T := by
    intro μ hμ
    simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    refine Finset.mem_biUnion.mpr ⟨Finset.univ.image μ, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hμ⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun s ↦ Finset.mem_image_of_mem μ (Finset.mem_univ s)⟩
  have hcard_T (T : Finset (Fin n)) (hT : T ∈ sets_c) :
      (Finset.univ.filter fun μ : Fin ℓ → Fin n ↦ ∀ s : Fin ℓ, μ s ∈ T).card ≤ c ^ ℓ := by
    have hTc : T.card = c := (Finset.mem_powersetCard.mp hT).2
    have hbij :
        (Finset.univ.filter fun μ : Fin ℓ → Fin n ↦ ∀ s : Fin ℓ, μ s ∈ T).card =
          Fintype.card (Fin ℓ → T) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun μ hμ s ↦ ⟨μ s, (Finset.mem_filter.mp hμ).2 s⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro μ₁ _ μ₂ _ hEq; funext s; exact congrArg Subtype.val (congrFun hEq s)
      · intro g _
        refine ⟨fun s ↦ (g s).val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s ↦ (g s).2⟩, ?_⟩
        funext s; rfl
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hTc]
  calc S_c.card
      ≤ (sets_c.biUnion fun T ↦
          Finset.univ.filter fun μ : Fin ℓ → Fin n ↦ ∀ s : Fin ℓ, μ s ∈ T).card :=
        Finset.card_le_card hbiUnion
    _ ≤ ∑ T ∈ sets_c,
          (Finset.univ.filter fun μ : Fin ℓ → Fin n ↦ ∀ s : Fin ℓ, μ s ∈ T).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ sets_c, c ^ ℓ := Finset.sum_le_sum hcard_T
    _ = sets_c.card * c ^ ℓ := by simp
    _ = n.choose c * c ^ ℓ := by simp [sets_c, Finset.card_powersetCard]
    _ ≤ n ^ c * c ^ ℓ := Nat.mul_le_mul_right _ (Nat.choose_le_pow n c)
    _ = c ^ ℓ * n ^ c := Nat.mul_comm _ _

/-! ### Section 4: Main Multi-Row Off-Diagonal Monomial Expectation Bound -/

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Off-Diagonal Resolvent Monomial Expectation Bound via Multi-Row Sign-Flip Cancellation.**
Let `M : ResMonomial p n` be a monomial of length `k` consisting of off-diagonal top-left factors
`(b, Sum.inl x, Sum.inl y)` with `x ≠ y`, and let `rows : Fin ℓ → Fin p` be `ℓ` distinct rows
each occurring **exactly once** across the `2 * k` endpoints of `M`
(`occCount (Sum.inl (rows s)) M = 1`).
Then for `X ~ Measure.pi (entryRowMeasure ν)` with independent centered entries of variance
`n⁻¹` and uniform rescaled moment bounds `μ`,
`‖∫ evalMonomial (Matrix.of X) w M ∂P‖ ≤ n^ε * (n^(-1/2))^ℓ * Ψ^k`
uniformly over `w ∈ mpSpectralDomain n τ` for all `n ≥ N₀(γMin, γMax, μ, τ, ε, k, ℓ)`. -/
theorem product_entry_offDiag_monomial_integral_le {γMin γMax τ ε : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (μ : ℕ → ℝ) (k ℓ : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ (rows : Fin ℓ → Fin p), Function.Injective rows →
      ∀ (M : ResMonomial p n), M.length = k →
      (∀ f ∈ M, ∃ x y : Fin p, x ≠ y ∧ f.2.1 = Sum.inl x ∧ f.2.2 = Sum.inl y) →
      (∀ s : Fin ℓ, occCount (Sum.inl (rows s)) M = 1) →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let P := Measure.pi (entryRowMeasure ν)
      let Ψ := mpControl 1 ((p : ℝ) / n) n w
      ‖∫ X : Fin p → Fin n → ℂ, evalMonomial (Matrix.of X) w M ∂P‖ ≤
        (n : ℝ) ^ ε * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ * Ψ ^ k := by
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  set c_ψ : ℝ := τ⁻¹ + 1 + Real.sqrt γMax
  have hc_ψ_ge1 : 1 ≤ c_ψ := by
    have : 0 < τ⁻¹ := inv_pos.mpr hτ.1
    have : 0 ≤ Real.sqrt γMax := Real.sqrt_nonneg _
    dsimp only [c_ψ]; linarith
  have hspec : ∀ d : Fin (ℓ + 1), ∃ N_d : ℕ, 1 ≤ N_d ∧
      ∀ (n p : ℕ), N_d ≤ n → 1 ≤ p → γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
        ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
        (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
        (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
        (∀ i μ' (r : ℕ), 1 ≤ r →
          Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
          ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
        ∀ (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n),
        Function.Injective (fun s ↦ (rows s, cols s)) →
        ∀ (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n),
        (∀ s : Fin ℓ, rep (Sum.inl (rows s)) = rep (Sum.inr (cols s))) →
        ∀ (M : ResMonomial p n), M.length = k → k - d.val ≤ crossCount rep M →
        ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
        ‖∫ X : Fin p → Fin n → ℂ,
            (∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
              evalMonomial (flipEntries (Matrix.of X) rows cols S) w M)
            ∂(Measure.pi (entryRowMeasure ν))‖ ≤
          (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
            (mpControl 1 ((p : ℝ) / n) n w) ^ (k - d.val) := fun d ↦
    product_entry_signFlip_monomial_integral_le hγMin hγ_le hτ
      (by positivity : 0 < ε / 2) μ k ℓ (k - d.val) (Nat.sub_le k d.val)
  choose N_d hN_d1 hN_d using hspec
  set N_sup : ℕ := max 1 (Finset.univ.sup N_d)
  obtain ⟨N_abs, _, hN_abs⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := (2 : ℝ)⁻¹ ^ ℓ * ((ℓ + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ)
    (α := ε / 2) (by positivity)
  refine ⟨max N_sup N_abs, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom rows hinj M hM hoff hocc w hw
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hsq_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn_ge1
  have hw_unp := (mpSpectralDomain_def n τ w).mp hw
  have hw_im : 0 < w.im := hw_unp.1
  have hγ_pos : 0 < (p : ℝ) / n := hγMin.trans_le hγ_lo
  set P := Measure.pi (entryRowMeasure ν)
  set Ψ := mpControl 1 ((p : ℝ) / n) n w
  have hΨ_nn : 0 ≤ Ψ := mpControl_nonneg 1 ((p : ℝ) / n) n hw_im.le
  have hΨ_ge : (c_ψ * Real.sqrt n)⁻¹ ≤ Ψ :=
    inv_sqrt_mul_le_mpControl hγ_pos hγ_hi hτ hn1 hw
  let G_μ (μ_v : Fin ℓ → Fin n) (X : Fin p → Fin n → ℂ) : ℂ :=
    ∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
      evalMonomial (flipEntries (prefixFlip (Matrix.of X) rows μ_v) rows μ_v S) w M
  have hpointwise (X : Fin p → Fin n → ℂ) :
      evalMonomial (Matrix.of X) w M =
        ((2 : ℂ)⁻¹ ^ ℓ) * ∑ μ_v : Fin ℓ → Fin n, G_μ μ_v X := by
    have hpar : ∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
        evalMonomial (flipRows (Matrix.of X) rows S) w M =
        ((2 : ℂ) ^ ℓ) * evalMonomial (Matrix.of X) w M := by
      have hterm (S : Finset (Fin ℓ)) :
          ((-1 : ℂ) ^ S.card) * evalMonomial (flipRows (Matrix.of X) rows S) w M =
            evalMonomial (Matrix.of X) w M := by
        rw [evalMonomial_flipRows_of_odd_occ (Matrix.of X) rows hinj hw_im.ne' M
          (fun s ↦ by rw [hocc s]; exact odd_one) S, ← mul_assoc, ← pow_add, ← two_mul,
          pow_mul]
        norm_num
      simp_rw [hterm]
      simp [Finset.sum_const, Fintype.card_finset, Fintype.card_fin]
    have htel := sum_signFlip_flipRows_eq_telescope (fun Y ↦ evalMonomial Y w M)
      (Matrix.of X) rows hinj
    rw [hpar] at htel
    calc evalMonomial (Matrix.of X) w M
        = ((2 : ℂ)⁻¹ ^ ℓ) * (((2 : ℂ) ^ ℓ) * evalMonomial (Matrix.of X) w M) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      _ = ((2 : ℂ)⁻¹ ^ ℓ) * ∑ μ_v : Fin ℓ → Fin n, G_μ μ_v X := by rw [htel]
  have hG_cont (μ_v : Fin ℓ → Fin n) : Continuous (G_μ μ_v) := by
    refine continuous_finset_sum_complex Finset.univ fun S _ ↦ continuous_const.mul ?_
    have hpref_cont (a : Fin p) (b : Fin n) :
        Continuous (fun X : Fin p → Fin n → ℂ ↦
          flipEntries (prefixFlip (Matrix.of X) rows μ_v) rows μ_v S a b) := by
      have hbase (i : Fin p) (ν' : Fin n) :
          Continuous (fun X : Fin p → Fin n → ℂ ↦
            if ∃ s : Fin ℓ, rows s = i ∧ ν' < μ_v s then -X i ν' else X i ν') := by
        by_cases h : ∃ s : Fin ℓ, rows s = i ∧ ν' < μ_v s
        · simp only [h, ↓reduceIte]
          exact Continuous.neg ((continuous_apply ν').comp (continuous_apply i))
        · simp only [h, ↓reduceIte]
          exact (continuous_apply ν').comp (continuous_apply i)
      exact (continuous_flipEntries_entry rows μ_v S a b).comp
        (continuous_pi fun i ↦ continuous_pi fun ν' ↦ hbase i ν')
    have hlin := continuous_evalLinComb_of_isContLinComb hw_im hpref_cont
      (isContLinComb_const [(1, M)])
    simpa only [evalLinComb_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, one_mul] using hlin
  have hG_int (μ_v : Fin ℓ → Fin n) : Integrable (G_μ μ_v) P := by
    set B := max 1 (max 1 ‖w‖ / w.im)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB_le (Y : Matrix (Fin p) (Fin n) ℂ) (a b : Fin p ⊕ Fin n) :
        ‖linearizedResolvent Y w a b‖ ≤ B :=
      (norm_linearizedResolvent_apply_le Y hw_im a b).trans (le_max_right _ _)
    refine (integrable_const ((2 : ℝ) ^ ℓ * B ^ k)).mono' (hG_cont μ_v).aestronglyMeasurable
      (ae_of_all _ fun X ↦ (norm_sum_le _ _).trans ?_)
    have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin ℓ))),
        ‖((-1 : ℂ) ^ S.card) *
          evalMonomial (flipEntries (prefixFlip (Matrix.of X) rows μ_v) rows μ_v S) w M‖ ≤
          B ^ k := fun S _ ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hlin := norm_evalLinComb_le
        (flipEntries (prefixFlip (Matrix.of X) rows μ_v) rows μ_v S) w id [(1, M)]
        zero_le_one (zero_le_one.trans hB1) le_rfl hB1 (Nat.zero_le k)
        (fun t ht ↦ by
          simp only [List.mem_singleton] at ht; subst ht
          exact ⟨by simp, hM, Nat.zero_le _⟩)
        (hB_le _) (fun a b _ ↦ hB_le _ a b)
      simpa only [evalLinComb_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, one_mul, List.length_singleton, Nat.cast_one, mul_one, Nat.sub_zero,
        pow_zero] using hlin
    exact (Finset.sum_le_sum hterm).trans (by simp [Fintype.card_finset, Fintype.card_fin])
  have hG_bound (μ_v : Fin ℓ → Fin n) :
      ‖∫ X : Fin p → Fin n → ℂ, G_μ μ_v X ∂P‖ ≤
        (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
          Ψ ^ (k - (ℓ - (Finset.univ.image μ_v).card)) := by
    let ν' := signedEntryMeasure ν rows μ_v
    have hprob' : ∀ i ν₁, IsProbabilityMeasure (ν' i ν₁) :=
      isProbabilityMeasure_signedEntryMeasure ν rows μ_v
    have hmean' (i : Fin p) (ν₁ : Fin n) : ∫ z : ℂ, z ∂(ν' i ν₁) = 0 := by
      dsimp only [ν']; rw [signedEntryMeasure_def]
      split_ifs
      · rw [integral_map (f := fun z : ℂ ↦ z) measurable_neg.aemeasurable
          aestronglyMeasurable_id, integral_neg, hmean i ν₁, neg_zero]
      · exact hmean i ν₁
    have hvar' (i : Fin p) (ν₁ : Fin n) :
        ∫ z : ℂ, ‖z‖ ^ 2 ∂(ν' i ν₁) = (n : ℝ)⁻¹ := by
      dsimp only [ν']; rw [signedEntryMeasure_def]
      split_ifs
      · rw [integral_map (f := fun z : ℂ ↦ ‖z‖ ^ 2) measurable_neg.aemeasurable
          (continuous_norm.pow 2).aestronglyMeasurable]
        simp_rw [norm_neg]; exact hvar i ν₁
      · exact hvar i ν₁
    have hmom' (i : Fin p) (ν₁ : Fin n) (r : ℕ) (hr : 1 ≤ r) :
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν' i ν₁) ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν' i ν₁) ≤ μ r := by
      dsimp only [ν']; rw [signedEntryMeasure_def]
      split_ifs
      · have hcont_r : Continuous (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) :=
          ((continuous_const.mul continuous_id).norm).pow r
        refine ⟨(integrable_map_measure hcont_r.aestronglyMeasurable
            measurable_neg.aemeasurable).mpr ?_, ?_⟩
        · simpa only [Function.comp_def, mul_neg, norm_neg] using (hmom i ν₁ r hr).1
        · rw [integral_map (f := fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r)
            measurable_neg.aemeasurable hcont_r.aestronglyMeasurable]
          simpa only [mul_neg, norm_neg] using (hmom i ν₁ r hr).2
      · exact hmom i ν₁ r hr
    let φ : (Fin p → Fin n → ℂ) → (Fin p → Fin n → ℂ) :=
      fun X i ν₁ ↦
        if ∃ s : Fin ℓ, rows s = i ∧ ν₁ < μ_v s then -X i ν₁ else X i ν₁
    have hmp := measurePreserving_prefixFlipCurried ν rows μ_v
    let F_sf (Y : Fin p → Fin n → ℂ) : ℂ :=
      ∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
        evalMonomial (flipEntries (Matrix.of Y) rows μ_v S) w M
    have hF_sf_cont : Continuous F_sf :=
      continuous_finset_sum_complex Finset.univ fun S _ ↦ continuous_const.mul (by
        have hlin := continuous_evalLinComb_of_isContLinComb hw_im
          (continuous_flipEntries_entry rows μ_v S) (isContLinComb_const [(1, M)])
        simpa only [evalLinComb_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, one_mul] using hlin)
    have hG_eq : G_μ μ_v = F_sf ∘ φ := funext fun X ↦ by
      dsimp only [G_μ, F_sf, φ, Function.comp_apply]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      congr 2
    have hint_eq : ∫ X : Fin p → Fin n → ℂ, G_μ μ_v X ∂P =
        ∫ Y : Fin p → Fin n → ℂ, F_sf Y ∂(Measure.pi (entryRowMeasure ν')) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF_sf_cont.aestronglyMeasurable,
        hG_eq]
      rfl
    rw [hint_eq]
    have hd_lt : ℓ - (Finset.univ.image μ_v).card < ℓ + 1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
    let d : Fin (ℓ + 1) := ⟨ℓ - (Finset.univ.image μ_v).card, hd_lt⟩
    have hn_d : N_d d ≤ n :=
      le_trans (Finset.le_sup (f := N_d) (Finset.mem_univ d))
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
    have hcc : k - d.val ≤ crossCount (rowColRep rows μ_v) M := by
      have h := crossCount_rowColRep_ge rows μ_v M hoff (fun s ↦ (hocc s).le)
      rwa [hM] at h
    exact @hN_d d n p hn_d hp hγ_lo hγ_hi ν' hprob' hmean' hvar' hmom' rows μ_v
      (fun a b h ↦ hinj (congrArg Prod.fst h)) (rowColRep rows μ_v)
      (rowColRep_inl_rows hinj μ_v) M hM hcc w hw
  have hstep_sum :
      ‖∫ X : Fin p → Fin n → ℂ, evalMonomial (Matrix.of X) w M ∂P‖ ≤
        (2 : ℝ)⁻¹ ^ ℓ * ∑ μ_v : Fin ℓ → Fin n,
          (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
            Ψ ^ (k - (ℓ - (Finset.univ.image μ_v).card)) := by
    simp_rw [hpointwise]
    rw [integral_const_mul, integral_finset_sum' Finset.univ (fun μ_v _ ↦ hG_int μ_v),
      norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun μ_v _ ↦ hG_bound μ_v)) (by positivity)
  have hgroup :
      ∑ μ_v : Fin ℓ → Fin n,
          (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
            Ψ ^ (k - (ℓ - (Finset.univ.image μ_v).card)) ≤
        ((ℓ + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ *
          (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ * Ψ ^ k := by
    have hfiber :
        ∑ μ_v : Fin ℓ → Fin n,
            (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
              Ψ ^ (k - (ℓ - (Finset.univ.image μ_v).card)) =
          ∑ c : Fin (ℓ + 1),
            ∑ _ ∈ Finset.univ.filter (fun μ_v : Fin ℓ → Fin n ↦
                (Finset.univ.image μ_v).card = c.val),
              (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
                Ψ ^ (k - (ℓ - c.val)) := by
      have hcard_le (μ_v : Fin ℓ → Fin n) : (Finset.univ.image μ_v).card < ℓ + 1 :=
        Nat.lt_succ_of_le (Finset.card_image_le.trans (by simp))
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun μ_v : Fin ℓ → Fin n ↦
          (⟨(Finset.univ.image μ_v).card, hcard_le μ_v⟩ : Fin (ℓ + 1)))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hfilt : (Finset.univ.filter fun μ_v : Fin ℓ → Fin n ↦
            (⟨(Finset.univ.image μ_v).card, hcard_le μ_v⟩ : Fin (ℓ + 1)) = c) =
          Finset.univ.filter fun μ_v : Fin ℓ → Fin n ↦
            (Finset.univ.image μ_v).card = c.val := by
        ext μ_v; simp [Fin.ext_iff]
      rw [hfilt]
      refine Finset.sum_congr rfl fun μ_v hμ_v ↦ ?_
      have hc := (Finset.mem_filter.mp hμ_v).2
      rw [hc]
    rw [hfiber]
    have hterm_c (c : Fin (ℓ + 1)) :
        ∑ _ ∈ Finset.univ.filter (fun μ_v : Fin ℓ → Fin n ↦
            (Finset.univ.image μ_v).card = c.val),
          (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ * Ψ ^ (k - (ℓ - c.val)) ≤
        (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ * (n : ℝ) ^ (ε / 2) *
          ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ * Ψ ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_c :
          ((Finset.univ.filter fun μ_v : Fin ℓ → Fin n ↦
            (Finset.univ.image μ_v).card = c.val).card : ℝ) ≤
            (ℓ : ℝ) ^ ℓ * (n : ℝ) ^ c.val := by
        have h1 : (Finset.univ.filter fun μ_v : Fin ℓ → Fin n ↦
            (Finset.univ.image μ_v).card = c.val).card ≤ c.val ^ ℓ * n ^ c.val :=
          card_fun_image_card_eq_le ℓ n c.val
        have h2 : c.val ^ ℓ * n ^ c.val ≤ ℓ ^ ℓ * n ^ c.val :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp c.isLt) ℓ)
        exact_mod_cast h1.trans h2
      have hψ_step :
          Ψ ^ (k - (ℓ - c.val)) ≤ (c_ψ * Real.sqrt n) ^ (ℓ - c.val) * Ψ ^ k := by
        set d := ℓ - c.val
        have hk_split : k = (k - d) + (k - (k - d)) := by omega
        have hkd_le : k - (k - d) ≤ d := by omega
        have h1le : 1 ≤ c_ψ * Real.sqrt n * Ψ := by
          have := mul_le_mul_of_nonneg_left hΨ_ge (by positivity : 0 ≤ c_ψ * Real.sqrt n)
          rw [mul_inv_cancel₀ (by positivity)] at this; exact this
        have h1pow : 1 ≤ (c_ψ * Real.sqrt n) ^ (k - (k - d)) * Ψ ^ (k - (k - d)) := by
          rw [← mul_pow]; exact one_le_pow₀ h1le
        have hbase_ge1 : 1 ≤ c_ψ * Real.sqrt n :=
          one_le_mul_of_one_le_of_one_le hc_ψ_ge1 hsq_ge1
        have hpow_mono : (c_ψ * Real.sqrt n) ^ (k - (k - d)) ≤ (c_ψ * Real.sqrt n) ^ d :=
          pow_le_pow_right₀ hbase_ge1 hkd_le
        calc Ψ ^ (k - d)
            = Ψ ^ (k - d) * 1 := (mul_one _).symm
          _ ≤ Ψ ^ (k - d) * ((c_ψ * Real.sqrt n) ^ (k - (k - d)) * Ψ ^ (k - (k - d))) :=
              mul_le_mul_of_nonneg_left h1pow (by positivity)
          _ = (c_ψ * Real.sqrt n) ^ (k - (k - d)) *
                (Ψ ^ (k - d) * Ψ ^ (k - (k - d))) := by ring
          _ = (c_ψ * Real.sqrt n) ^ (k - (k - d)) * Ψ ^ k := by rw [← pow_add, ← hk_split]
          _ ≤ (c_ψ * Real.sqrt n) ^ d * Ψ ^ k :=
              mul_le_mul_of_nonneg_right hpow_mono (by positivity)
      have hcψ_pow : c_ψ ^ (ℓ - c.val) ≤ c_ψ ^ ℓ :=
        pow_le_pow_right₀ hc_ψ_ge1 (Nat.sub_le _ _)
      have hn_pow : (n : ℝ) ^ c.val * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
          (Real.sqrt n) ^ (ℓ - c.val) ≤ ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ := by
        have hc_le_ℓ : c.val ≤ ℓ := Nat.lt_succ_iff.mp c.isLt
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) c.val,
          ← Real.rpow_natCast ((n : ℝ) ^ (-(3 : ℝ) / 2)) ℓ,
          ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) (ℓ - c.val),
          ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 2)) ℓ,
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        rw [Nat.cast_sub hc_le_ℓ]
        have hcleR : (c.val : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hc_le_ℓ
        linarith
      calc ((Finset.univ.filter fun μ_v : Fin ℓ → Fin n ↦
              (Finset.univ.image μ_v).card = c.val).card : ℝ) *
            ((n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ * Ψ ^ (k - (ℓ - c.val)))
          ≤ ((ℓ : ℝ) ^ ℓ * (n : ℝ) ^ c.val) *
              ((n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
                ((c_ψ * Real.sqrt n) ^ (ℓ - c.val) * Ψ ^ k)) :=
            mul_le_mul hcard_c
              (mul_le_mul_of_nonneg_left hψ_step (by positivity)) (by positivity) (by positivity)
        _ = (ℓ : ℝ) ^ ℓ * c_ψ ^ (ℓ - c.val) * (n : ℝ) ^ (ε / 2) *
              ((n : ℝ) ^ c.val * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
                (Real.sqrt n) ^ (ℓ - c.val)) * Ψ ^ k := by rw [mul_pow]; ring
        _ ≤ (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ * (n : ℝ) ^ (ε / 2) *
              ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ * Ψ ^ k := by
            have h1 : (ℓ : ℝ) ^ ℓ * c_ψ ^ (ℓ - c.val) ≤ (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ :=
              mul_le_mul_of_nonneg_left hcψ_pow (by positivity)
            have h2 : (ℓ : ℝ) ^ ℓ * c_ψ ^ (ℓ - c.val) * (n : ℝ) ^ (ε / 2) ≤
                (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ * (n : ℝ) ^ (ε / 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul h2 hn_pow (by positivity) (by positivity)) (by positivity)
    refine (Finset.sum_le_sum fun c _ ↦ hterm_c c).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hNabs := hN_abs n (le_trans (le_max_right _ _) hn)
  have habs_le :
      (2 : ℝ)⁻¹ ^ ℓ * ((ℓ + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ ≤
        (n : ℝ) ^ (ε / 2) := by
    have h1 := hNabs
    rw [Real.rpow_neg hn_pos.le] at h1
    calc (2 : ℝ)⁻¹ ^ ℓ * ((ℓ + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ
        = (((2 : ℝ)⁻¹ ^ ℓ * ((ℓ + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ) *
            ((n : ℝ) ^ (ε / 2))⁻¹) * (n : ℝ) ^ (ε / 2) := by
          field_simp [(Real.rpow_pos_of_pos hn_pos (ε / 2)).ne']
      _ ≤ 1 * (n : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (n : ℝ) ^ (ε / 2) := one_mul _
  have hadd : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc ‖∫ X : Fin p → Fin n → ℂ, evalMonomial (Matrix.of X) w M ∂P‖
      ≤ (2 : ℝ)⁻¹ ^ ℓ * (((ℓ + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ *
          (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ * Ψ ^ k) :=
        hstep_sum.trans (mul_le_mul_of_nonneg_left hgroup (by positivity))
    _ = ((2 : ℝ)⁻¹ ^ ℓ * ((ℓ + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ ℓ * c_ψ ^ ℓ) *
          ((n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ * Ψ ^ k) := by ring
    _ ≤ (n : ℝ) ^ (ε / 2) *
          ((n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ * Ψ ^ k) :=
        mul_le_mul_of_nonneg_right habs_le (by positivity)
    _ = ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) *
          (((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ * Ψ ^ k) := by ring
    _ = (n : ℝ) ^ ε * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ * Ψ ^ k := by rw [hadd]; ring

end ProbabilityTheory
