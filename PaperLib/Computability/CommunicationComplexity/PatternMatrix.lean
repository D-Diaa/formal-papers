module

public import PaperLib.Computability.CommunicationComplexity.ApproximateRank
public import PaperLib.Computability.CommunicationComplexity.BlockSelector
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import PaperLib.Computability.CommunicationComplexity.InteractiveProtocol

/-!
# Sherstov Pattern Matrices, Spectral Bounds, and Communication Lower Bounds

This module formalizes Sherstov's Pattern Matrix Method, establishing quantitative lower bounds on
the $\gamma$-approximate rank and interactive communication complexity of pattern matrices in terms
of the $\alpha$-approximate polynomial degree $\widetilde{\deg}_\alpha(f)$ of a Boolean sign
function $f : \Omega_k \to \{-1, 1\}$:

1. **Canonical pattern matrices, lifted duals, and block-selector reindexing**: pattern input and
   selector domains (`PatternInput`, `PatternSelector`) with cardinalities `card_patternInput` and
   `card_selectorFun`, coordinate restrictions (`restrictVec`, `restrictToSelector`), Sherstov's
   canonical pattern matrix `patternMatrix`, lifted pattern dual `patternDual` (preserving unit
   $\ell_1$ norm and correlation inner products), the block-indexed pattern matrix
   `blockPatternMatrix`, and explicit row and column equivalences (`blockInputEquiv`,
   `blockColumnEquiv`) identifying `blockPatternMatrix` as a submatrix reindexing of
   `patternMatrix` with identical $\gamma$-approximate rank (`blockPatternMatrix_approxRank_eq`).
2. **Lifted Walsh–Fourier character expansions and spectral $\ell_2$ bounds**: multiplicative
   character lifting along block selectors (`walshChar_restrictToSelector`,
   `walshChar_xorVec_restrictToSelector`), high-degree selector-fiber Parseval bounds
   (`sum_selector_sum_high_deg_ite_le`, `sum_selector_walshCoeff_lift_sq_le`), and the spectral
   operator norm bound `sum_blockPatternMatrix_psi_mul_u_sq_le` for pure high-degree dual
   witnesses.
3. **Sherstov's approximate rank and interactive communication lower bounds**: combining strong LP
   duality (`exists_dual_witness_of_le_approxDegree`), the Frobenius Cauchy–Schwarz rank inequality
   (`Matrix.frobenius_inner_sq_le_of_rank`), and the Mehlhorn–Schmidt rank bound
   (`InteractiveProtocol.rank_run_le_two_pow`) to establish `blockPatternMatrix_approxRank_ge`,
   `patternMatrix_approxRank_ge_of_dvd`, `patternMatrix_approxRank_ge`, the approximate protocol
   rank bridge `InteractiveProtocol.approxRank_le_two_pow_of_isEpsApproxMatrix`, and the
   exponential communication lower bound `InteractiveProtocol.two_pow_ge_of_approx_patternMatrix`.

## Main declarations

- `CommunicationComplexity.PatternInput`, `CommunicationComplexity.PatternSelector`,
  `CommunicationComplexity.restrictVec`, `CommunicationComplexity.patternMatrix`,
  `CommunicationComplexity.patternDual`: canonical pattern domains, restriction map, primal pattern
  matrix $F_\phi$, and lifted pattern dual $\Psi$.
- `CommunicationComplexity.restrictToSelector`, `CommunicationComplexity.blockPatternMatrix`,
  `CommunicationComplexity.blockInputEquiv`, `CommunicationComplexity.blockColumnEquiv`,
  `CommunicationComplexity.blockPatternMatrix_eq_submatrix`,
  `CommunicationComplexity.blockPatternMatrix_approxRank_eq`: block-indexed $(N, k, f)$-pattern
  matrix and canonical submatrix equivalence with `patternMatrix`.
- `CommunicationComplexity.walshChar_restrictToSelector`,
  `CommunicationComplexity.sum_selector_walshCoeff_lift_sq_le`,
  `CommunicationComplexity.sum_blockPatternMatrix_psi_mul_u_sq_le`: lifted character factorization
  and spectral $\ell_2$ bound for high-degree dual witnesses.
- `CommunicationComplexity.blockPatternMatrix_approxRank_ge`,
  `CommunicationComplexity.patternMatrix_approxRank_ge_of_dvd`,
  `CommunicationComplexity.patternMatrix_approxRank_ge`,
  `CommunicationComplexity.InteractiveProtocol.approxRank_le_two_pow_of_isEpsApproxMatrix`,
  `CommunicationComplexity.InteractiveProtocol.two_pow_ge_of_approx_patternMatrix`: Sherstov's
  pattern matrix approximate rank and interactive communication lower bounds.
-/

@[expose] public section

open scoped Matrix

namespace CommunicationComplexity

/-! ### Canonical Pattern Matrices, Lifted Duals, and Block-Indexed Reindexing -/

section CanonicalAndBlockPatternMatrices

/-- Pattern matrix row index domain $\mathcal{X}_{n, b} := (\{0, 1\}^b)^n$, modeled as functions
$\mathrm{Fin}\,n \to \mathrm{Fin}\,b \to \mathrm{Bool}$. -/
abbrev PatternInput (n b : ℕ) : Type := Fin n → Fin b → Bool

/-- Pattern matrix column index domain $\mathcal{Y}_{n, b} := [b]^n \times \Omega_n$, modeled as
$(\mathrm{Fin}\,n \to \mathrm{Fin}\,b) \times \mathrm{Hypercube}\,n$. -/
abbrev PatternSelector (n b : ℕ) : Type := (Fin n → Fin b) × Hypercube n

section PatternDefs

variable {n b : ℕ}

/-- The pattern row index space `PatternInput n b` has cardinality $2^{nb}$. -/
lemma card_patternInput : Fintype.card (PatternInput n b) = 2 ^ (n * b) := by
  change Fintype.card (Fin n → Fin b → Bool) = 2 ^ (n * b)
  simp [pow_mul']

/-- The block-offset tuple space $\mathrm{Fin}\,n \to \mathrm{Fin}\,b$ has cardinality $b^n$. -/
lemma card_selectorFun : Fintype.card (Fin n → Fin b) = b ^ n := by simp

/-- Coordinatewise block restriction $x|_s \in \Omega_n$ of a pattern input
$x \in \mathcal{X}_{n, b}$ along a selector tuple $s : \mathrm{Fin}\,n \to \mathrm{Fin}\,b$,
defined by $(x|_s)(i) := x(i)(s(i))$. -/
def restrictVec (x : PatternInput n b) (s : Fin n → Fin b) : Hypercube n := fun i ↦ x i (s i)

/-- Definitional equality unfolding `restrictVec`. -/
lemma restrictVec_def (x : PatternInput n b) (s : Fin n → Fin b) :
    restrictVec x s = fun i ↦ x i (s i) := rfl

/-- Coordinatewise evaluation of `restrictVec`. -/
@[simp, grind =]
lemma restrictVec_apply (x : PatternInput n b) (s : Fin n → Fin b) (i : Fin n) :
    restrictVec x s i = x i (s i) := rfl

/-- Sherstov's canonical pattern matrix
$F_\varphi : \mathcal{X}_{n, b} \times \mathcal{Y}_{n, b} \to \mathbb{R}$, defined at
$p = (x, (s, w))$ by $F_\varphi(p) := \varphi(x|_s \oplus w)$. -/
def patternMatrix (φ : Hypercube n → ℝ) (p : PatternInput n b × PatternSelector n b) : ℝ :=
  φ (xorVec (restrictVec p.1 p.2.1) p.2.2)

/-- Function-level definitional equality unfolding `patternMatrix`. -/
lemma patternMatrix_def (φ : Hypercube n → ℝ) :
    patternMatrix (b := b) φ =
      fun p : PatternInput n b × PatternSelector n b ↦ φ (xorVec (restrictVec p.1 p.2.1) p.2.2) :=
  rfl

/-- Pointwise evaluation of `patternMatrix`. -/
@[simp, grind =]
lemma patternMatrix_apply (φ : Hypercube n → ℝ)
    (p : PatternInput n b × PatternSelector n b) :
    patternMatrix φ p = φ (xorVec (restrictVec p.1 p.2.1) p.2.2) := rfl

/-- Sherstov's lifted pattern dual
$\Psi : \mathcal{X}_{n, b} \times \mathcal{Y}_{n, b} \to \mathbb{R}$, defined at $p = (x, (s, w))$
by $\Psi(p) := 2^{-nb}\,b^{-n}\,\psi(x|_s \oplus w)$. -/
noncomputable def patternDual (ψ : Hypercube n → ℝ)
    (p : PatternInput n b × PatternSelector n b) : ℝ :=
  ((2 : ℝ) ^ (n * b))⁻¹ * ((b : ℝ) ^ n)⁻¹ * ψ (xorVec (restrictVec p.1 p.2.1) p.2.2)

/-- Function-level definitional equality unfolding `patternDual`. -/
lemma patternDual_def (ψ : Hypercube n → ℝ) :
    patternDual (b := b) ψ = fun p : PatternInput n b × PatternSelector n b ↦
      ((2 : ℝ) ^ (n * b))⁻¹ * ((b : ℝ) ^ n)⁻¹ * ψ (xorVec (restrictVec p.1 p.2.1) p.2.2) :=
  rfl

/-- Pointwise evaluation of `patternDual`. -/
@[simp, grind =]
lemma patternDual_apply (ψ : Hypercube n → ℝ)
    (p : PatternInput n b × PatternSelector n b) :
    patternDual ψ p =
      ((2 : ℝ) ^ (n * b))⁻¹ * ((b : ℝ) ^ n)⁻¹ * ψ (xorVec (restrictVec p.1 p.2.1) p.2.2) := rfl

/-- Summing $F_g(p)$ over all $p \in \mathcal{X}_{n, b} \times \mathcal{Y}_{n, b}$ yields
$2^{nb}\,b^n \sum_{z \in \Omega_n} g(z)$. -/
lemma sum_patternMatrix_entries (g : Hypercube n → ℝ) :
    (∑ p : PatternInput n b × PatternSelector n b, patternMatrix g p) =
      (2 : ℝ) ^ (n * b) * (b : ℝ) ^ n * ∑ z : Hypercube n, g z := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, patternMatrix_apply, ← xorEquiv_apply]
  have hshift : ∀ (x : PatternInput n b) (s : Fin n → Fin b),
      (∑ w : Hypercube n, g (xorEquiv (restrictVec x s) w)) = ∑ z : Hypercube n, g z :=
    fun x s ↦ (xorEquiv (restrictVec x s)).sum_comp g
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, card_patternInput, card_selectorFun]
  simp [mul_assoc]

/-- When $b \ge 1$ and $\sum_{z \in \Omega_n} |\psi(z)| = 1$, the lifted pattern dual
`patternDual ψ` has unit $\ell_1$ norm over $\mathcal{X}_{n, b} \times \mathcal{Y}_{n, b}$. -/
lemma sum_abs_patternDual (hb : 1 ≤ b) {ψ : Hypercube n → ℝ}
    (hψ : ∑ z : Hypercube n, |ψ z| = 1) :
    (∑ p : PatternInput n b × PatternSelector n b, |patternDual (b := b) ψ p|) = 1 := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb)
  have hterm : ∀ p : PatternInput n b × PatternSelector n b,
      |patternDual (b := b) ψ p| =
        ((2 : ℝ) ^ (n * b))⁻¹ * ((b : ℝ) ^ n)⁻¹ * patternMatrix (fun z ↦ |ψ z|) p := fun p ↦ by
    rw [patternDual_apply, patternMatrix_apply, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ (n * b))⁻¹ * ((b : ℝ) ^ n)⁻¹)]
  simp_rw [hterm, ← Finset.mul_sum, sum_patternMatrix_entries, hψ, mul_one]
  have h2 : (2 : ℝ) ^ (n * b) ≠ 0 := by positivity
  have hbn : (b : ℝ) ^ n ≠ 0 := pow_ne_zero n hb0
  field_simp

/-- When $b \ge 1$, the inner product of `patternDual ψ` and `patternMatrix φ` over
$\mathcal{X}_{n, b} \times \mathcal{Y}_{n, b}$ equals
$\sum_{z \in \Omega_n} \psi(z)\,\varphi(z)$. -/
lemma sum_patternDual_mul_patternMatrix (hb : 1 ≤ b) (ψ φ : Hypercube n → ℝ) :
    (∑ p : PatternInput n b × PatternSelector n b,
      patternDual (b := b) ψ p * patternMatrix (b := b) φ p) =
      ∑ z : Hypercube n, ψ z * φ z := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb)
  have hterm : ∀ p : PatternInput n b × PatternSelector n b,
      patternDual (b := b) ψ p * patternMatrix (b := b) φ p =
        ((2 : ℝ) ^ (n * b))⁻¹ * ((b : ℝ) ^ n)⁻¹ *
          patternMatrix (b := b) (fun z ↦ ψ z * φ z) p := fun p ↦ by
    rw [patternDual_apply, patternMatrix_apply, patternMatrix_apply, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum, sum_patternMatrix_entries]
  have h2 : (2 : ℝ) ^ (n * b) ≠ 0 := by positivity
  have hbn : (b : ℝ) ^ n ≠ 0 := pow_ne_zero n hb0
  field_simp

end PatternDefs

section BlockPatternMatrix

variable {N k : ℕ}

/-- Restriction $y|_V := (y(v_0), \dots, y(v_{k - 1})) \in \Omega_k$ of $y \in \Omega_N$ to the
ordered coordinates of a block selector $V \in \mathcal{V}(N, k)$. -/
def restrictToSelector (V : blockSelectorFamily N k) (y : Hypercube N) : Hypercube k :=
  fun i ↦ y (selectorCoord V i)

/-- Definitional equality unfolding `restrictToSelector`. -/
lemma restrictToSelector_def (V : blockSelectorFamily N k) (y : Hypercube N) :
    restrictToSelector V y = fun i ↦ y (selectorCoord V i) := rfl

/-- Coordinatewise evaluation of `restrictToSelector`. -/
@[simp, grind =]
lemma restrictToSelector_apply (V : blockSelectorFamily N k) (y : Hypercube N) (i : Fin k) :
    restrictToSelector V y i = y (selectorCoord V i) := rfl

/-- Evaluating $y|_V$ on the selector associated with an offset tuple
$s : \mathrm{Fin}\,k \to \mathrm{Fin}(N / k)$ selects `y (blockElem N k i (s i))`. -/
lemma restrictToSelector_blockSelectorEquiv (hkN : k ∣ N) (s : Fin k → Fin (N / k))
    (y : Hypercube N) (i : Fin k) :
    restrictToSelector (blockSelectorEquiv hkN s) y i = y (blockElem N k i (s i)) := by
  rw [restrictToSelector_apply, selectorCoord_blockSelectorEquiv]

variable (N k) in
/-- The block-indexed $(N, k, f)$-pattern matrix
$F^{\mathrm{blk}}_f \in \mathbb{R}^{\Omega_N \times (\mathcal{V}(N, k) \times \Omega_k)}$ with
entries $F^{\mathrm{blk}}_f(y, (V, w)) := f(w \oplus y|_V)$. -/
def blockPatternMatrix (f : Hypercube k → ℝ) :
    Matrix (Hypercube N) (blockSelectorFamily N k × Hypercube k) ℝ :=
  fun y Vw ↦ f (xorVec Vw.2 (restrictToSelector Vw.1 y))

variable (N k) in
/-- Matrix-level definitional equality unfolding `blockPatternMatrix`. -/
lemma blockPatternMatrix_def (f : Hypercube k → ℝ) :
    blockPatternMatrix N k f =
      fun y (Vw : blockSelectorFamily N k × Hypercube k) ↦
        f (xorVec Vw.2 (restrictToSelector Vw.1 y)) := rfl

variable (N k) in
/-- Entrywise evaluation of `blockPatternMatrix`. -/
@[simp, grind =]
lemma blockPatternMatrix_apply (f : Hypercube k → ℝ) (y : Hypercube N)
    (Vw : blockSelectorFamily N k × Hypercube k) :
    blockPatternMatrix N k f y Vw = f (xorVec Vw.2 (restrictToSelector Vw.1 y)) := rfl

variable (N k) in
/-- Transposition preserves the $\gamma$-approximate rank of `blockPatternMatrix N k f`. -/
lemma approxRank_blockPatternMatrix_transpose (γ : ℝ) (f : Hypercube k → ℝ) :
    (blockPatternMatrix N k f)ᵀ.approxRank γ = (blockPatternMatrix N k f).approxRank γ :=
  Matrix.approxRank_transpose γ (blockPatternMatrix N k f)

/-- Canonical bijection between $\Omega_N$ and `PatternInput k (N / k)` when $k \mid N$, reshaping
flat $N$-bit strings into $k$ blocks of length $N / k$. -/
def blockInputEquiv (hkN : k ∣ N) : Hypercube N ≃ PatternInput k (N / k) where
  toFun y i b := y (blockElem N k i b)
  invFun x u := x (blockIndex hkN u) (blockOffset hkN u)
  left_inv y := by ext u; simp
  right_inv x := by ext i b; simp

/-- Definitional equality unfolding `blockInputEquiv`. -/
lemma blockInputEquiv_def (hkN : k ∣ N) (y : Hypercube N) :
    blockInputEquiv hkN y = fun i b ↦ y (blockElem N k i b) := rfl

/-- Forward application of `blockInputEquiv` at block $i$ and offset $b$. -/
@[simp, grind =]
lemma blockInputEquiv_apply (hkN : k ∣ N) (y : Hypercube N) (i : Fin k) (b : Fin (N / k)) :
    blockInputEquiv hkN y i b = y (blockElem N k i b) := rfl

/-- Inverse application of `blockInputEquiv` at flat index $u : \mathrm{Fin}\,N$. -/
@[simp, grind =]
lemma blockInputEquiv_symm_apply (hkN : k ∣ N) (x : PatternInput k (N / k)) (u : Fin N) :
    (blockInputEquiv hkN).symm x u = x (blockIndex hkN u) (blockOffset hkN u) := rfl

/-- Canonical bijection between $\mathcal{V}(N, k) \times \Omega_k$ and
`PatternSelector k (N / k)` when $k \mid N$. -/
def blockColumnEquiv (hkN : k ∣ N) :
    blockSelectorFamily N k × Hypercube k ≃ PatternSelector k (N / k) :=
  Equiv.prodCongr (blockSelectorEquiv hkN).symm (Equiv.refl (Hypercube k))

/-- Definitional equality unfolding `blockColumnEquiv`. -/
lemma blockColumnEquiv_def (hkN : k ∣ N) :
    blockColumnEquiv hkN =
      Equiv.prodCongr (blockSelectorEquiv hkN).symm (Equiv.refl (Hypercube k)) := rfl

/-- Forward application of `blockColumnEquiv`. -/
@[simp, grind =]
lemma blockColumnEquiv_apply (hkN : k ∣ N) (Vw : blockSelectorFamily N k × Hypercube k) :
    blockColumnEquiv hkN Vw = (funOfSelector Vw.1, Vw.2) := rfl

/-- Inverse application of `blockColumnEquiv`. -/
@[simp, grind =]
lemma blockColumnEquiv_symm_apply (hkN : k ∣ N) (sw : PatternSelector k (N / k)) :
    (blockColumnEquiv hkN).symm sw = (blockSelectorEquiv hkN sw.1, sw.2) := rfl

/-- Restricting the reshaped input `blockInputEquiv hkN y` along `funOfSelector V` via
`restrictVec` recovers `restrictToSelector V y`. -/
@[simp, grind =]
lemma restrictVec_blockInputEquiv_funOfSelector (hkN : k ∣ N) (y : Hypercube N)
    (V : blockSelectorFamily N k) :
    restrictVec (blockInputEquiv hkN y) (funOfSelector V) = restrictToSelector V y := by
  ext i; simp

/-- When $k \mid N$, `blockPatternMatrix N k f` is the submatrix reindexing of canonical
`patternMatrix` along `blockInputEquiv hkN` and `blockColumnEquiv hkN`. -/
theorem blockPatternMatrix_eq_submatrix (hkN : k ∣ N) (f : Hypercube k → ℝ) :
    blockPatternMatrix N k f =
      (Matrix.of (Function.curry (patternMatrix (b := N / k) f))).submatrix
        (blockInputEquiv hkN) (blockColumnEquiv hkN) := by
  ext y ⟨V, w⟩
  simp [xorVec_comm]

/-- When $k \mid N$, `blockPatternMatrix N k f` and canonical `patternMatrix` at block size
$b = N / k$ have identical $\gamma$-approximate rank for all $\gamma \in \mathbb{R}$. -/
theorem blockPatternMatrix_approxRank_eq (hkN : k ∣ N) (γ : ℝ) (f : Hypercube k → ℝ) :
    (blockPatternMatrix N k f).approxRank γ =
      (Matrix.of (Function.curry (patternMatrix (b := N / k) f))).approxRank γ := by
  rw [blockPatternMatrix_eq_submatrix hkN f, Matrix.approxRank_submatrix_equiv]

end BlockPatternMatrix

end CanonicalAndBlockPatternMatrices

/-! ### Lifted Walsh–Fourier Character Expansions and Spectral $\ell_2$ Bounds -/

section PatternSpectralBounds

variable {N k : ℕ}

private lemma cast_div_of_dvd (hkN : k ∣ N) : ((N / k : ℕ) : ℝ) = (N : ℝ) / (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact Nat.cast_div hkN (Nat.cast_ne_zero.mpr hk0)

private lemma zpow_natCast_sub_eq_pow {d : ℕ} (hd : d ≤ k) (x : ℝ) :
    x ^ ((k : ℤ) - (d : ℤ)) = x ^ (k - d) := by
  have hsub : (k : ℤ) - (d : ℤ) = ((k - d : ℕ) : ℤ) := by omega
  rw [hsub, zpow_natCast]

/-- Evaluating $\chi_T$ on the block restriction $y|_V$ equals $\chi_{V(T)}(y)$ on $\Omega_N$. -/
lemma walshChar_restrictToSelector (V : blockSelectorFamily N k) (T : Finset (Fin k))
    (y : Hypercube N) :
    walshChar T (restrictToSelector V y) = walshChar (liftSelectorSubset V T) y := by
  rw [walshChar_eq_prod_boolSign, walshChar_eq_prod_boolSign, liftSelectorSubset_def,
    Finset.prod_image (fun _ _ _ _ h ↦ (selectorCoord_strictMono V).injective h)]
  rfl

/-- Evaluating $\chi_T$ on $w \oplus y|_V$ factors as $\chi_T(w)\,\chi_{V(T)}(y)$. -/
lemma walshChar_xorVec_restrictToSelector (V : blockSelectorFamily N k) (T : Finset (Fin k))
    (w : Hypercube k) (y : Hypercube N) :
    walshChar T (xorVec w (restrictToSelector V y)) =
      walshChar T w * walshChar (liftSelectorSubset V T) y := by
  rw [walshChar_xorVec, walshChar_restrictToSelector]

/-- For fixed $S \subseteq \mathrm{Fin}\,N$ and $d \in \mathbb{N}$, the number of pairs
$(V, T) \in \mathcal{V}(N, k) \times \{T \subseteq \mathrm{Fin}\,k : |T| \ge d\}$ satisfying
$V(T) = S$ is at most $(N / k)^{(k : \mathbb{Z}) - (d : \mathbb{Z})}$. -/
lemma sum_selector_sum_high_deg_ite_le (hN : 1 ≤ N) (hkN : k ∣ N) (d : ℕ) (S : Finset (Fin N)) :
    (∑ V : blockSelectorFamily N k,
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) ↦ d ≤ T.card),
        if liftSelectorSubset V T = S then (1 : ℝ) else 0) ≤
      ((N / k : ℝ)) ^ ((k : ℤ) - (d : ℤ)) := by
  have hinner : ∀ V : blockSelectorFamily N k,
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) ↦ d ≤ T.card),
        if liftSelectorSubset V T = S then (1 : ℝ) else 0) =
      if d ≤ (activeBlocks N k S).card then
        (if liftSelectorSubset V (activeBlocks N k S) = S then 1 else 0) else 0 := fun V ↦ by
    by_cases hd : d ≤ (activeBlocks N k S).card
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_single (activeBlocks N k S) ?_ ?_
      · intro T _ hne
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        exact fun hEq ↦ hne (eq_activeBlocks_of_liftSubset_eq hEq)
      · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)).elim
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun hEq ↦ hd ((eq_activeBlocks_of_liftSubset_eq hEq) ▸ (Finset.mem_filter.mp hT).2)
  simp_rw [hinner]
  by_cases hd : d ≤ (activeBlocks N k S).card
  · simp only [hd, ↓reduceIte]
    have hdk : d ≤ k :=
      hd.trans ((activeBlocks N k S).card_le_univ.trans_eq (Fintype.card_fin k))
    have hsum_card : (∑ V : blockSelectorFamily N k,
        if liftSelectorSubset V (activeBlocks N k S) = S then (1 : ℝ) else 0) =
        (selectorFiber N k (activeBlocks N k S) S).card := by
      simp only [← mem_selectorFiber_iff, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [hsum_card, zpow_natCast_sub_eq_pow hdk, ← cast_div_of_dvd hkN, ← Nat.cast_pow]
    exact Nat.cast_le.mpr (card_selectorFiber_le hN hkN hd S)
  · simp only [hd, ↓reduceIte, Finset.sum_const_zero]
    exact zpow_nonneg (by positivity) _

/-- Summing $\tilde{u}(V(T))^2$ over all $V \in \mathcal{V}(N, k)$ and all $|T| \ge d$ is bounded
above by $(N / k)^{(k : \mathbb{Z}) - (d : \mathbb{Z})} 2^N \sum_{y \in \Omega_N} u(y)^2$. -/
lemma sum_selector_walshCoeff_lift_sq_le (hN : 1 ≤ N) (hkN : k ∣ N) (d : ℕ)
    (u : Hypercube N → ℝ) :
    (∑ V : blockSelectorFamily N k,
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) ↦ d ≤ T.card),
        (walshCoeff u (liftSelectorSubset V T)) ^ 2) ≤
      ((N / k : ℝ)) ^ ((k : ℤ) - (d : ℤ)) * (2 : ℝ) ^ N * ∑ y : Hypercube N, (u y) ^ 2 := by
  have hsplit : ∀ (V : blockSelectorFamily N k) (T : Finset (Fin k)),
      (walshCoeff u (liftSelectorSubset V T)) ^ 2 =
        ∑ S : Finset (Fin N),
          (if liftSelectorSubset V T = S then (1 : ℝ) else 0) * (walshCoeff u S) ^ 2 :=
    fun _ _ ↦ by simp
  simp_rw [hsplit]
  conv_lhs => arg 2; ext V; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  calc
    (∑ S : Finset (Fin N),
        (∑ V : blockSelectorFamily N k,
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) ↦ d ≤ T.card),
            if liftSelectorSubset V T = S then (1 : ℝ) else 0) * (walshCoeff u S) ^ 2) ≤
        ∑ S : Finset (Fin N), ((N / k : ℝ)) ^ ((k : ℤ) - (d : ℤ)) * (walshCoeff u S) ^ 2 :=
      Finset.sum_le_sum fun S _ ↦
        mul_le_mul_of_nonneg_right (sum_selector_sum_high_deg_ite_le hN hkN d S) (sq_nonneg _)
    _ = ((N / k : ℝ)) ^ ((k : ℤ) - (d : ℤ)) * ∑ S : Finset (Fin N), (walshCoeff u S) ^ 2 := by
      rw [← Finset.mul_sum]
    _ = ((N / k : ℝ)) ^ ((k : ℤ) - (d : ℤ)) * (2 : ℝ) ^ N * ∑ y : Hypercube N, (u y) ^ 2 := by
      rw [walsh_parseval u, mul_assoc]

/-- For a fixed selector $V \in \mathcal{V}(N, k)$, if $\tilde{\psi}(T) = 0$ for all $|T| < d$,
then $\sum_{y \in \Omega_N} \psi(w \oplus y|_V)\,u(y) =
  2^{-k} \sum_{|T| \ge d} \tilde{\psi}(T)\,\tilde{u}(V(T))\,\chi_T(w)$. -/
lemma sum_y_blockPatternMatrix_psi_mul_u {d : ℕ} {ψ : Hypercube k → ℝ}
    (hψ_deg : ∀ T : Finset (Fin k), T.card < d → walshCoeff ψ T = 0)
    (u : Hypercube N → ℝ) (V : blockSelectorFamily N k) (w : Hypercube k) :
    (∑ y : Hypercube N, blockPatternMatrix N k ψ y (V, w) * u y) =
      ((2 : ℝ) ^ k)⁻¹ *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) ↦ d ≤ T.card),
          (walshCoeff ψ T * walshCoeff u (liftSelectorSubset V T)) * walshChar T w := by
  have hexp : ∀ y : Hypercube N, blockPatternMatrix N k ψ y (V, w) * u y =
      ((2 : ℝ) ^ k)⁻¹ * ∑ T : Finset (Fin k),
        walshCoeff ψ T * walshChar T w * (u y * walshChar (liftSelectorSubset V T) y) := by
    intro y
    rw [blockPatternMatrix_apply, walsh_inversion ψ, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun T _ ↦ by
      rw [walshChar_xorVec_restrictToSelector]; ring
  simp_rw [hexp, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  · exact Finset.sum_congr rfl fun T _ ↦ by rw [walshCoeff_def u]; ring
  · intro T _ hnot
    have hlt : T.card < d := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    rw [hψ_deg T hlt]
    simp

/-- For $\psi : \Omega_k \to \mathbb{R}$ with $\sum_{z \in \Omega_k} |\psi(z)| = 1$ and
$\tilde{\psi}(T) = 0$ for all $|T| < d$, summing
$(\sum_{y \in \Omega_N} \psi(w \oplus y|_V)\,u(y))^2$ over $w \in \Omega_k$ is at most
$2^{-k} \sum_{|T| \ge d} \tilde{u}(V(T))^2$. -/
lemma sum_w_blockPatternMatrix_psi_mul_u_sq_le {d : ℕ} {ψ : Hypercube k → ℝ}
    (hψ_l1 : ∑ z : Hypercube k, |ψ z| = 1)
    (hψ_deg : ∀ T : Finset (Fin k), T.card < d → walshCoeff ψ T = 0)
    (u : Hypercube N → ℝ) (V : blockSelectorFamily N k) :
    (∑ w : Hypercube k, (∑ y : Hypercube N, blockPatternMatrix N k ψ y (V, w) * u y) ^ 2) ≤
      ((2 : ℝ) ^ k)⁻¹ *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) ↦ d ≤ T.card),
          (walshCoeff u (liftSelectorSubset V T)) ^ 2 := by
  let S_high : Finset (Finset (Fin k)) := Finset.univ.filter (fun T : Finset (Fin k) ↦ d ≤ T.card)
  let c : Finset (Fin k) → ℝ := fun T ↦ walshCoeff ψ T * walshCoeff u (liftSelectorSubset V T)
  have hsq : ∀ w : Hypercube k,
      (∑ y : Hypercube N, blockPatternMatrix N k ψ y (V, w) * u y) ^ 2 =
        (((2 : ℝ) ^ k)⁻¹) ^ 2 *
          ∑ T₁ ∈ S_high, ∑ T₂ ∈ S_high, c T₁ * c T₂ * (walshChar T₁ w * walshChar T₂ w) := by
    intro w
    rw [sum_y_blockPatternMatrix_psi_mul_u hψ_deg u V w, mul_pow, sq (∑ T ∈ S_high, _),
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T₂ _ ↦ by ring
  simp_rw [hsq, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; arg 2; ext T₁; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_univ_walshChar_mul_walshChar]
  have horth : (∑ T₁ ∈ S_high, ∑ T₂ ∈ S_high,
      c T₁ * c T₂ * if T₁ = T₂ then (2 : ℝ) ^ k else 0) =
      (2 : ℝ) ^ k * ∑ T ∈ S_high, (c T) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₁ hT₁ ↦ ?_
    rw [Finset.sum_eq_single T₁]
    · simp [sq, mul_comm]
    · exact fun T₂ _ hne ↦ by simp [hne.symm]
    · exact fun hnot ↦ (hnot hT₁).elim
  rw [horth, sq (((2 : ℝ) ^ k)⁻¹), mul_assoc, inv_mul_cancel_left₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ ↦ ?_) (by positivity)
  dsimp only [c]
  rw [mul_pow]
  have hcoeff : (walshCoeff ψ T) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have habs : |walshCoeff ψ T| ≤ 1 := (abs_walshCoeff_le_sum_abs ψ T).trans_eq hψ_l1
    nlinarith [abs_nonneg (walshCoeff ψ T)]
  exact mul_le_of_le_one_left (sq_nonneg _) hcoeff

/-- Spectral $\ell_2$ bound for block-indexed pattern matrices of high-degree dual witnesses: when
$1 \le N$, $k \mid N$, $\sum_{z \in \Omega_k} |\psi(z)| = 1$, and $\tilde{\psi}(T) = 0$ for all
$|T| < d$, every $u : \Omega_N \to \mathbb{R}$ satisfies
$\sum_{V, w} (\sum_{y \in \Omega_N} F^{\mathrm{blk}}_\psi(y, (V, w))\,u(y))^2 \le
  2^{-k} (N / k)^{(k : \mathbb{Z}) - (d : \mathbb{Z})} 2^N \sum_{y \in \Omega_N} u(y)^2$. -/
lemma sum_blockPatternMatrix_psi_mul_u_sq_le {d : ℕ} (hN : 1 ≤ N) (hkN : k ∣ N)
    {ψ : Hypercube k → ℝ} (hψ_l1 : ∑ z : Hypercube k, |ψ z| = 1)
    (hψ_deg : ∀ T : Finset (Fin k), T.card < d → walshCoeff ψ T = 0)
    (u : Hypercube N → ℝ) :
    (∑ Vw : blockSelectorFamily N k × Hypercube k,
      (∑ y : Hypercube N, blockPatternMatrix N k ψ y Vw * u y) ^ 2) ≤
      ((2 : ℝ) ^ k)⁻¹ * ((N / k : ℝ)) ^ ((k : ℤ) - (d : ℤ)) * (2 : ℝ) ^ N *
        ∑ y : Hypercube N, (u y) ^ 2 := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ V : blockSelectorFamily N k,
        ∑ w : Hypercube k, (∑ y : Hypercube N, blockPatternMatrix N k ψ y (V, w) * u y) ^ 2) ≤
        ∑ V : blockSelectorFamily N k, ((2 : ℝ) ^ k)⁻¹ *
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) ↦ d ≤ T.card),
            (walshCoeff u (liftSelectorSubset V T)) ^ 2 :=
      Finset.sum_le_sum fun V _ ↦ sum_w_blockPatternMatrix_psi_mul_u_sq_le hψ_l1 hψ_deg u V
    _ = ((2 : ℝ) ^ k)⁻¹ * ∑ V : blockSelectorFamily N k,
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) ↦ d ≤ T.card),
            (walshCoeff u (liftSelectorSubset V T)) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ k)⁻¹ *
        (((N / k : ℝ)) ^ ((k : ℤ) - (d : ℤ)) * (2 : ℝ) ^ N * ∑ y : Hypercube N, (u y) ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_selector_walshCoeff_lift_sq_le hN hkN d u) (by positivity)
    _ = ((2 : ℝ) ^ k)⁻¹ * ((N / k : ℝ)) ^ ((k : ℤ) - (d : ℤ)) * (2 : ℝ) ^ N *
          ∑ y : Hypercube N, (u y) ^ 2 := by ring

end PatternSpectralBounds

/-! ### Sherstov's Pattern Matrix Approximate Rank and Communication Lower Bounds -/

section PatternRankAndCommunicationBounds

variable {N k : ℕ}

private lemma mul_pow_cancel_identity {d : ℕ} (hd : d ≤ k) (B γ r : ℝ) :
    ((2 : ℝ) ^ N * B ^ k * (2 : ℝ) ^ k * (1 + γ) ^ 2 *
        (r * (((2 : ℝ) ^ k)⁻¹ * B ^ ((k : ℤ) - (d : ℤ)) * (2 : ℝ) ^ N))) * B ^ d =
      ((2 : ℝ) ^ N * B ^ k) ^ 2 * ((1 + γ) ^ 2 * r) := by
  have hBk : B ^ ((k : ℤ) - (d : ℤ)) * B ^ d = B ^ k := by
    rw [zpow_natCast_sub_eq_pow hd, ← pow_add, Nat.sub_add_cancel hd]
  calc
    ((2 : ℝ) ^ N * B ^ k * (2 : ℝ) ^ k * (1 + γ) ^ 2 *
        (r * (((2 : ℝ) ^ k)⁻¹ * B ^ ((k : ℤ) - (d : ℤ)) * (2 : ℝ) ^ N))) * B ^ d =
        ((2 : ℝ) ^ N) ^ 2 * B ^ k * (B ^ ((k : ℤ) - (d : ℤ)) * B ^ d) *
          ((2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹) * ((1 + γ) ^ 2 * r) := by ring
    _ = ((2 : ℝ) ^ N * B ^ k) ^ 2 * ((1 + γ) ^ 2 * r) := by
      rw [hBk, mul_inv_cancel₀ (by positivity)]; ring

private lemma abs_blockPatternMatrix_eq_one {f : Hypercube k → ℝ}
    (hf : ∀ z : Hypercube k, f z = 1 ∨ f z = -1) (y : Hypercube N)
    (Vw : blockSelectorFamily N k × Hypercube k) :
    |blockPatternMatrix N k f y Vw| = 1 := by
  rw [blockPatternMatrix_apply]
  rcases hf (xorVec Vw.2 (restrictToSelector Vw.1 y)) with h1 | hm1
  · rw [h1, abs_one]
  · rw [hm1, abs_neg, abs_one]

/-- For fixed $y \in \Omega_N$ and $V \in \mathcal{V}(N, k)$, summing $g(w \oplus y|_V)$ over
$w \in \Omega_k$ equals $\sum_{z \in \Omega_k} g(z)$. -/
lemma sum_w_xorVec_restrictToSelector (g : Hypercube k → ℝ) (V : blockSelectorFamily N k)
    (y : Hypercube N) :
    (∑ w : Hypercube k, g (xorVec w (restrictToSelector V y))) = ∑ z : Hypercube k, g z := by
  simp_rw [xorVec_comm _ (restrictToSelector V y), ← xorEquiv_apply]
  exact (xorEquiv (restrictToSelector V y)).sum_comp g

/-- When $k \mid N$, summing $F^{\mathrm{blk}}_g(y, (V, w))$ over all $y \in \Omega_N$ and
$(V, w) \in \mathcal{V}(N, k) \times \Omega_k$ yields
$2^N (N / k)^k \sum_{z \in \Omega_k} g(z)$. -/
lemma sum_blockPatternMatrix_entries (hkN : k ∣ N) (g : Hypercube k → ℝ) :
    (∑ y : Hypercube N, ∑ Vw : blockSelectorFamily N k × Hypercube k,
      blockPatternMatrix N k g y Vw) =
      (2 : ℝ) ^ N * ((N / k : ℝ)) ^ k * ∑ z : Hypercube k, g z := by
  simp_rw [Fintype.sum_prod_type, blockPatternMatrix_apply, sum_w_xorVec_restrictToSelector]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_blockSelectorFamily hkN,
    card_hypercube N, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, cast_div_of_dvd hkN]
  ring

/-- If $\|A - F^{\mathrm{blk}}_f\|_\infty \le \gamma$, $\sum_{z \in \Omega_k} |\psi(z)| = 1$, and
$\sum_{z \in \Omega_k} \psi(z)\,f(z) \ge \alpha$, then the Frobenius inner product of $A$ with
$F^{\mathrm{blk}}_\psi$ is at least $2^N (N / k)^k (\alpha - \gamma)$. -/
lemma sum_mul_blockPatternMatrix_psi_ge (hkN : k ∣ N) {α γ : ℝ}
    {f ψ : Hypercube k → ℝ} (hψ_l1 : ∑ z : Hypercube k, |ψ z| = 1)
    (hψ_corr : α ≤ ∑ z : Hypercube k, ψ z * f z)
    {A : Matrix (Hypercube N) (blockSelectorFamily N k × Hypercube k) ℝ}
    (hA : (A - blockPatternMatrix N k f).linfNorm ≤ γ) :
    (2 : ℝ) ^ N * ((N / k : ℝ)) ^ k * (α - γ) ≤
      ∑ y : Hypercube N, ∑ Vw : blockSelectorFamily N k × Hypercube k,
        A y Vw * blockPatternMatrix N k ψ y Vw := by
  have hγ : 0 ≤ γ := Matrix.nonneg_of_linfNorm_le hA
  have hFΨ : (∑ y : Hypercube N, ∑ Vw : blockSelectorFamily N k × Hypercube k,
      blockPatternMatrix N k f y Vw * blockPatternMatrix N k ψ y Vw) =
      (2 : ℝ) ^ N * ((N / k : ℝ)) ^ k * ∑ z : Hypercube k, ψ z * f z := by
    have hEq : ∀ (y : Hypercube N) (Vw : blockSelectorFamily N k × Hypercube k),
        blockPatternMatrix N k f y Vw * blockPatternMatrix N k ψ y Vw =
          blockPatternMatrix N k (fun z ↦ ψ z * f z) y Vw :=
      fun y Vw ↦ by simp [mul_comm]
    simp_rw [hEq, sum_blockPatternMatrix_entries hkN]
  have hΨ_abs : (∑ y : Hypercube N, ∑ Vw : blockSelectorFamily N k × Hypercube k,
      |blockPatternMatrix N k ψ y Vw|) = (2 : ℝ) ^ N * ((N / k : ℝ)) ^ k := by
    have hEq : ∀ (y : Hypercube N) (Vw : blockSelectorFamily N k × Hypercube k),
        |blockPatternMatrix N k ψ y Vw| = blockPatternMatrix N k (fun z ↦ |ψ z|) y Vw :=
      fun _ _ ↦ rfl
    simp_rw [hEq, sum_blockPatternMatrix_entries hkN, hψ_l1, mul_one]
  have hdiff : ∀ (y : Hypercube N) (Vw : blockSelectorFamily N k × Hypercube k),
      blockPatternMatrix N k f y Vw * blockPatternMatrix N k ψ y Vw -
        γ * |blockPatternMatrix N k ψ y Vw| ≤
      A y Vw * blockPatternMatrix N k ψ y Vw := by
    intro y Vw
    have hij := (Matrix.linfNorm_le_iff hγ (A - blockPatternMatrix N k f)).mp hA y Vw
    have h1 : |(blockPatternMatrix N k f y Vw - A y Vw) * blockPatternMatrix N k ψ y Vw| ≤
        γ * |blockPatternMatrix N k ψ y Vw| := by
      rw [Matrix.sub_apply] at hij
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hij (abs_nonneg _)
    linarith [le_abs_self ((blockPatternMatrix N k f y Vw - A y Vw) *
      blockPatternMatrix N k ψ y Vw)]
  calc
    (2 : ℝ) ^ N * ((N / k : ℝ)) ^ k * (α - γ) ≤
        (2 : ℝ) ^ N * ((N / k : ℝ)) ^ k * (∑ z : Hypercube k, ψ z * f z) -
          γ * ((2 : ℝ) ^ N * ((N / k : ℝ)) ^ k) := by
      have hpos : 0 ≤ (2 : ℝ) ^ N * ((N / k : ℝ)) ^ k := by positivity
      nlinarith
    _ = ∑ y : Hypercube N, ∑ Vw : blockSelectorFamily N k × Hypercube k,
          (blockPatternMatrix N k f y Vw * blockPatternMatrix N k ψ y Vw -
            γ * |blockPatternMatrix N k ψ y Vw|) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hFΨ, hΨ_abs]
    _ ≤ ∑ y : Hypercube N, ∑ Vw : blockSelectorFamily N k × Hypercube k,
          A y Vw * blockPatternMatrix N k ψ y Vw :=
      Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun Vw _ ↦ hdiff y Vw

/-- If $f : \Omega_k \to \{-1, 1\}$ and $\|A - F^{\mathrm{blk}}_f\|_\infty \le \gamma$, then
$\sum_{y, V, w} A(y, (V, w))^2 \le 2^N (N / k)^k 2^k (1 + \gamma)^2$. -/
lemma sum_sq_le_of_linfNorm_sub_le (hkN : k ∣ N) {γ : ℝ}
    {f : Hypercube k → ℝ} (hf : ∀ z : Hypercube k, f z = 1 ∨ f z = -1)
    {A : Matrix (Hypercube N) (blockSelectorFamily N k × Hypercube k) ℝ}
    (hA : (A - blockPatternMatrix N k f).linfNorm ≤ γ) :
    (∑ y : Hypercube N, ∑ Vw : blockSelectorFamily N k × Hypercube k, (A y Vw) ^ 2) ≤
      (2 : ℝ) ^ N * ((N / k : ℝ)) ^ k * (2 : ℝ) ^ k * (1 + γ) ^ 2 := by
  have hγ : 0 ≤ γ := Matrix.nonneg_of_linfNorm_le hA
  have hentry : ∀ (y : Hypercube N) (Vw : blockSelectorFamily N k × Hypercube k),
      (A y Vw) ^ 2 ≤ (1 + γ) ^ 2 := by
    intro y Vw
    have hij := (Matrix.linfNorm_le_iff hγ (A - blockPatternMatrix N k f)).mp hA y Vw
    rw [Matrix.sub_apply] at hij
    have hF : |blockPatternMatrix N k f y Vw| = 1 := abs_blockPatternMatrix_eq_one hf y Vw
    have habs : |A y Vw| ≤ 1 + γ := by
      calc
        |A y Vw| = |(A y Vw - blockPatternMatrix N k f y Vw) + blockPatternMatrix N k f y Vw| := by
          ring_nf
        _ ≤ |A y Vw - blockPatternMatrix N k f y Vw| + |blockPatternMatrix N k f y Vw| :=
          abs_add_le _ _
        _ ≤ 1 + γ := by linarith
    rw [← sq_abs (A y Vw)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc
    (∑ y : Hypercube N, ∑ Vw : blockSelectorFamily N k × Hypercube k, (A y Vw) ^ 2) ≤
        ∑ _ : Hypercube N, ∑ _ : blockSelectorFamily N k × Hypercube k, (1 + γ) ^ 2 :=
      Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun Vw _ ↦ hentry y Vw
    _ = (2 : ℝ) ^ N * ((N / k : ℝ)) ^ k * (2 : ℝ) ^ k * (1 + γ) ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        card_blockSelectorFamily hkN, card_hypercube N, card_hypercube k, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, cast_div_of_dvd hkN]
      ring

/-- Matrix rank lower bound for any $A$ satisfying $\|A - F^{\mathrm{blk}}_f\|_\infty \le \gamma$
when $\widetilde{\deg}_\alpha(f) \ge 1$. -/
lemma rank_ge_of_linfNorm_sub_le_of_pos (hN : 1 ≤ N) (hkN : k ∣ N)
    {f : Hypercube k → ℝ} (hf : ∀ z : Hypercube k, f z = 1 ∨ f z = -1)
    {α γ : ℝ} (hγα : γ ≤ α) (hd1 : 1 ≤ approxDegree α f)
    {A : Matrix (Hypercube N) (blockSelectorFamily N k × Hypercube k) ℝ}
    (hA : (A - blockPatternMatrix N k f).linfNorm ≤ γ) :
    ((α - γ) / (1 + γ)) ^ 2 * ((N / k : ℝ)) ^ (approxDegree α f) ≤ (A.rank : ℝ) := by
  have hγ0 : 0 ≤ γ := Matrix.nonneg_of_linfNorm_le hA
  have hα0 : 0 ≤ α := hγ0.trans hγα
  set d := approxDegree α f
  obtain ⟨ψ, hψ_l1, hψ_corr, hψ_deg⟩ := exists_dual_witness_of_le_approxDegree hα0 hd1 le_rfl
  let C : ℝ := ((2 : ℝ) ^ k)⁻¹ * ((N / k : ℝ)) ^ ((k : ℤ) - (d : ℤ)) * (2 : ℝ) ^ N
  have hCS := Matrix.frobenius_inner_sq_le_of_rank A (blockPatternMatrix N k ψ) (C := C)
    fun u hu ↦ by simpa [hu] using sum_blockPatternMatrix_psi_mul_u_sq_le hN hkN hψ_l1 hψ_deg u
  have hlow_sq : ((2 : ℝ) ^ N * ((N / k : ℝ)) ^ k * (α - γ)) ^ 2 ≤
      (∑ y : Hypercube N, ∑ Vw : blockSelectorFamily N k × Hypercube k,
        A y Vw * blockPatternMatrix N k ψ y Vw) ^ 2 :=
    pow_le_pow_left₀
      (by have : 0 ≤ α - γ := sub_nonneg.mpr hγα; positivity)
      (sum_mul_blockPatternMatrix_psi_ge hkN hψ_l1 hψ_corr hA) 2
  have hzpow : 0 ≤ ((N / k : ℝ)) ^ ((k : ℤ) - (d : ℤ)) := zpow_nonneg (by positivity) _
  have hup := mul_le_mul_of_nonneg_right (sum_sq_le_of_linfNorm_sub_le hkN hf hA)
    (by dsimp only [C]; positivity : 0 ≤ (A.rank : ℝ) * C)
  have hcomb := mul_le_mul_of_nonneg_right (hlow_sq.trans (hCS.trans hup))
    (by positivity : 0 ≤ ((N / k : ℝ)) ^ d)
  have hlhs : ((2 : ℝ) ^ N * ((N / k : ℝ)) ^ k * (α - γ)) ^ 2 * ((N / k : ℝ)) ^ d =
      ((2 : ℝ) ^ N * ((N / k : ℝ)) ^ k) ^ 2 * ((α - γ) ^ 2 * ((N / k : ℝ)) ^ d) := by ring
  rw [hlhs, mul_pow_cancel_identity (approxDegree_le_card hα0 f) (N / k : ℝ) γ (A.rank : ℝ)]
    at hcomb
  have hB_pos : 0 < (N / k : ℝ) := by
    rw [← cast_div_of_dvd hkN]
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hN hkN) (Nat.pos_of_dvd_of_pos hkN hN)
  have hcancel := le_of_mul_le_mul_left hcomb
    (by positivity : 0 < ((2 : ℝ) ^ N * ((N / k : ℝ)) ^ k) ^ 2)
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- Matrix rank lower bound for any $A$ satisfying $\|A - F^{\mathrm{blk}}_f\|_\infty \le \gamma$
when $\widetilde{\deg}_\alpha(f) = 0$. -/
lemma rank_ge_of_linfNorm_sub_le_of_zero (hN : 1 ≤ N) (hkN : k ∣ N)
    {f : Hypercube k → ℝ} (hf : ∀ z : Hypercube k, f z = 1 ∨ f z = -1)
    {α γ : ℝ} (hα1 : α < 1) (hγα : γ ≤ α) (hd0 : approxDegree α f = 0)
    {A : Matrix (Hypercube N) (blockSelectorFamily N k × Hypercube k) ℝ}
    (hA : (A - blockPatternMatrix N k f).linfNorm ≤ γ) :
    ((α - γ) / (1 + γ)) ^ 2 * ((N / k : ℝ)) ^ (approxDegree α f) ≤ (A.rank : ℝ) := by
  have hγ0 : 0 ≤ γ := Matrix.nonneg_of_linfNorm_le hA
  rw [hd0, pow_zero, mul_one]
  rcases eq_or_lt_of_le hγα with rfl | hlt
  · simp
  · have hrank_pos : 1 ≤ A.rank := by
      by_contra! h0
      have hrank0 : A.rank = 0 := Nat.lt_one_iff.mp h0
      obtain ⟨V₀, hV₀⟩ := nonempty_blockSelectorFamily hN hkN
      let y₀ : Hypercube N := fun _ ↦ false
      let Vw₀ : blockSelectorFamily N k × Hypercube k := (⟨V₀, hV₀⟩, fun _ ↦ false)
      have hA0 : A y₀ Vw₀ = 0 := by
        obtain ⟨u, v, hdecomp, -, -⟩ := A.exists_orthonormal_rank_decomposition
        rw [hdecomp y₀ Vw₀]
        exact Finset.sum_eq_zero fun l _ ↦ (Nat.not_lt_zero l.1 (hrank0 ▸ l.2)).elim
      have hij := (Matrix.linfNorm_le_iff hγ0 (A - blockPatternMatrix N k f)).mp hA y₀ Vw₀
      have hF : |blockPatternMatrix N k f y₀ Vw₀| = 1 := abs_blockPatternMatrix_eq_one hf y₀ Vw₀
      rw [Matrix.sub_apply, hA0, zero_sub, abs_neg, hF] at hij
      linarith
    have hfrac : ((α - γ) / (1 + γ)) ^ 2 ≤ 1 := by
      have hle : (α - γ) / (1 + γ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hnonneg : 0 ≤ (α - γ) / (1 + γ) := div_nonneg (sub_nonneg.mpr hγα) (by positivity)
      nlinarith
    exact hfrac.trans (by exact_mod_cast hrank_pos)

/-- **Sherstov's Pattern Matrix Approximate Rank Bound (block-indexed form)**: when $1 \le N$ and
$k \mid N$, for every Boolean sign function $f : \Omega_k \to \{-1, 1\}$, $\alpha < 1$, and
$\gamma \in [0, \alpha]$, the block-indexed pattern matrix $F^{\mathrm{blk}}_f$ satisfies
$\mathrm{rk}_\gamma(F^{\mathrm{blk}}_f) \ge
  \bigl(\frac{\alpha - \gamma}{1 + \gamma}\bigr)^2 (N / k)^{\widetilde{\deg}_\alpha(f)}$. -/
theorem blockPatternMatrix_approxRank_ge (hN : 1 ≤ N) (hkN : k ∣ N)
    {f : Hypercube k → ℝ} (hf : ∀ z : Hypercube k, f z = 1 ∨ f z = -1)
    {α γ : ℝ} (hα1 : α < 1) (hγ0 : 0 ≤ γ) (hγα : γ ≤ α) :
    ((α - γ) / (1 + γ)) ^ 2 * ((N / k : ℝ)) ^ (approxDegree α f) ≤
      ((blockPatternMatrix N k f).approxRank γ : ℝ) := by
  obtain ⟨A, hA, hrank⟩ := Matrix.exists_linfNorm_sub_le_and_rank_eq hγ0 (blockPatternMatrix N k f)
  rw [← hrank]
  rcases Nat.eq_zero_or_pos (approxDegree α f) with hd0 | hd1
  · exact rank_ge_of_linfNorm_sub_le_of_zero hN hkN hf hα1 hγα hd0 hA
  · exact rank_ge_of_linfNorm_sub_le_of_pos hN hkN hf hγα hd1 hA

/-- **Sherstov's Pattern Matrix Approximate Rank Bound (divisibility form)**: when $1 \le N$ and
$k \mid N$, for every Boolean sign function $f : \Omega_k \to \{-1, 1\}$, $\alpha < 1$, and
$\gamma \in [0, \alpha]$, the canonical pattern matrix $F_f$ with block size $b = N / k$ satisfies
$\mathrm{rk}_\gamma(F_f) \ge
  \bigl(\frac{\alpha - \gamma}{1 + \gamma}\bigr)^2 (N / k)^{\widetilde{\deg}_\alpha(f)}$. -/
theorem patternMatrix_approxRank_ge_of_dvd (hN : 1 ≤ N) (hkN : k ∣ N)
    {f : Hypercube k → ℝ} (hf : ∀ z : Hypercube k, f z = 1 ∨ f z = -1)
    {α γ : ℝ} (hα1 : α < 1) (hγ0 : 0 ≤ γ) (hγα : γ ≤ α) :
    ((α - γ) / (1 + γ)) ^ 2 * ((N / k : ℝ)) ^ (approxDegree α f) ≤
      ((Matrix.of (Function.curry (patternMatrix (b := N / k) f))).approxRank γ : ℝ) := by
  rw [← blockPatternMatrix_approxRank_eq hkN γ f]
  exact blockPatternMatrix_approxRank_ge hN hkN hf hα1 hγ0 hγα

/-- **Sherstov's Pattern Matrix Method**: for block count $k \ge 1$, block size $b \ge 1$, Boolean
sign function $f : \Omega_k \to \{-1, 1\}$, $\alpha < 1$, and $\gamma \in [0, \alpha]$, the
canonical pattern matrix $F_f$ on $\mathcal{X}_{k, b} \times \mathcal{Y}_{k, b}$ satisfies
$\mathrm{rk}_\gamma(F_f) \ge
  \bigl(\frac{\alpha - \gamma}{1 + \gamma}\bigr)^2 b^{\widetilde{\deg}_\alpha(f)}$. -/
theorem patternMatrix_approxRank_ge {b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b)
    {f : Hypercube k → ℝ} (hf : ∀ z : Hypercube k, f z = 1 ∨ f z = -1)
    {α γ : ℝ} (hα1 : α < 1) (hγ0 : 0 ≤ γ) (hγα : γ ≤ α) :
    ((α - γ) / (1 + γ)) ^ 2 * (b : ℝ) ^ (approxDegree α f) ≤
      ((Matrix.of (Function.curry (patternMatrix (n := k) (b := b) f))).approxRank γ : ℝ) := by
  have hk0 : 0 < k := hk
  have hN : 1 ≤ k * b := Nat.mul_pos hk hb
  have hkN : k ∣ k * b := dvd_mul_right k b
  have hdiv : (k * b) / k = b := Nat.mul_div_right b hk0
  have hbound := patternMatrix_approxRank_ge_of_dvd hN hkN hf hα1 hγ0 hγα
  rw [Nat.cast_mul, mul_div_cancel_left₀ (b : ℝ) (by positivity)] at hbound
  generalize hb' : k * b / k = b' at hbound
  obtain rfl : b' = b := hb'.symm.trans hdiv
  exact hbound

/-- **Approximate Deterministic Protocol Rank Bound**: if a $c$-bit deterministic interactive
protocol $P$ entrywise $\gamma$-approximates a real communication matrix $M : X \times Y \to
\mathbb{R}$ on finite domains $X, Y$ with $\gamma \ge 0$, then $\mathrm{rk}_\gamma(M) \le 2^c$. -/
theorem InteractiveProtocol.approxRank_le_two_pow_of_isEpsApproxMatrix {X Y : Type*}
    [Fintype X] [Fintype Y] {c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {M : X × Y → ℝ}
    {P : InteractiveProtocol X Y ℝ c}
    (happrox : IsEpsApproxMatrix M (fun p ↦ P.run p.1 p.2) γ) :
    (Matrix.of (Function.curry M)).approxRank γ ≤ 2 ^ c := by
  have hlinf :
      (Matrix.of (Function.curry (fun p : X × Y ↦ P.run p.1 p.2)) -
        Matrix.of (Function.curry M)).linfNorm ≤ γ :=
    (isEpsApproxMatrix_iff_linfNorm_sub_le M (fun p ↦ P.run p.1 p.2) hγ).mp happrox
  exact (Matrix.approxRank_le_of_linfNorm_sub_le hlinf).trans P.rank_run_le_two_pow

/-- **Sherstov's Exponential Communication Lower Bound**: if a $c$-bit deterministic interactive
protocol $P$ entrywise $\gamma$-approximates the canonical pattern matrix $F_f$ of a Boolean sign
function $f : \Omega_k \to \{-1, 1\}$ ($k \ge 1$, $b \ge 1$) with $0 \le \gamma \le \alpha < 1$,
then $\bigl(\frac{\alpha - \gamma}{1 + \gamma}\bigr)^2 b^{\widetilde{\deg}_\alpha(f)} \le 2^c$. -/
theorem InteractiveProtocol.two_pow_ge_of_approx_patternMatrix {b c : ℕ}
    (hk : 1 ≤ k) (hb : 1 ≤ b) {f : Hypercube k → ℝ}
    (hf : ∀ z : Hypercube k, f z = 1 ∨ f z = -1) {α γ : ℝ}
    (hα1 : α < 1) (hγ0 : 0 ≤ γ) (hγα : γ ≤ α)
    {P : InteractiveProtocol (PatternInput k b) (PatternSelector k b) ℝ c}
    (happrox : IsEpsApproxMatrix (patternMatrix (n := k) (b := b) f)
      (fun p ↦ P.run p.1 p.2) γ) :
    ((α - γ) / (1 + γ)) ^ 2 * (b : ℝ) ^ (approxDegree α f) ≤ (2 : ℝ) ^ c :=
  (patternMatrix_approxRank_ge hk hb hf hα1 hγ0 hγα).trans
    (by exact_mod_cast InteractiveProtocol.approxRank_le_two_pow_of_isEpsApproxMatrix hγ0 happrox)

end PatternRankAndCommunicationBounds

end CommunicationComplexity
