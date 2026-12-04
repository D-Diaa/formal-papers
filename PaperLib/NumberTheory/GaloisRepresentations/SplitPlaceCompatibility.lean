module

public import
  PaperLib.NumberTheory.GaloisRepresentations.SplitPlaceCompatibility.WeilDeligneMonodromy
public import
  PaperLib.NumberTheory.GaloisRepresentations.SplitPlaceCompatibility.SatakeReciprocity
public import
  PaperLib.NumberTheory.GaloisRepresentations.SplitPlaceCompatibility.IgusaFiberTrace
public import
  PaperLib.NumberTheory.GaloisRepresentations.SplitPlaceCompatibility.SplitPrimeDescent
public import
  PaperLib.NumberTheory.GaloisRepresentations.SplitPlaceCompatibility.HarrisTaylorBridge

/-!
# Kottwitz–Harris–Taylor–Shin–Caraiani Local-Global Compatibility at Split Finite Places

Unifies the five pillars of local-global Galois compatibility at split finite places
$v = w \overline{w}$ ($q > 1$), grounded in Harris–Taylor (2001), Shin (2011, Theorem 1.2), and
Caraiani (2012) under standard Lean axioms: unramified diagonal Weil–Deligne reciprocity, polarized
`(w, w̄)` similitude duality, ramified Bernstein–Zelevinsky Steinberg blocks and Newton–Igusa
stratum cutoffs, and rank-$2$/rank-$3$ witnesses with hypothesis-sharpness counterexamples.

## Main declarations

* `htUnramifiedWD`, `weylPermIso`, `isWeylEquivalent_iff_isIsomorphic_htUnramifiedWD`,
  `htUnramifiedWD_spectral_reciprocity`: unramified matrix Weil–Deligne reciprocity.
* `contragredientSatakeData`, `htPolarizedFrobenius`, `isPolarizedFrobenius_htFrobeniusEigenvalues`,
  `htUnramifiedWD_contragredient_eq_twist_dual`, `htPolarizedFrobenius_euler_reciprocity`:
  polarized `(w, w̄)` descent and $q^{n-1}$-twisted contragredient Weil–Deligne duality.
* `zelevinskyBlockWD`, `zelevinskyBlockWD_comm_nilpotency_and_trace`,
  `zelevinskyBlockWD_kerN_action_and_invEuler`,
  `zelevinskyDecompWD_trace_and_unramified_iff`, `monodromyIgusaFiltration`,
  `monodromyIgusaFiltration_cutoff_and_excision`,
  `unramifiedSatakeBlocks_igusa_euler_compatibility`: ramified Steinberg blocks and Igusa excision.
* `SplitPlaceIgusaFiber`, `IsTemperedSplitFiber`, `IsHeightBoundedIgusaFiber`,
  `splitFiber_tempered_purity_and_nonvanishing`, `unitaryRank2_and_picardRank3_witnesses`,
  `not_polarized_or_critical_euler_without_ht_shift`,
  `not_isIsomorphic_tateSteinberg_and_omitted_igusa_ne`: classical witnesses and sharpness.
-/

@[expose] public section

namespace GaloisRepresentations.SplitPlaceCompatibility

open scoped BigOperators Polynomial Matrix

/-! ### 1. Unramified Split-Place Reciprocity and Diagonal Matrix Weil–Deligne Realization -/
/-- Every Harris–Taylor shifted Frobenius eigenvalue of an `UnramifiedSatakeRoot` tuple is nonzero
when $q > 0$. -/
theorem htFrobeniusEigenvalues_ne_zero {n : ℕ} {q : ℝ} (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) (i : Fin n) :
    SatakeReciprocity.htFrobeniusEigenvalues q S.α i ≠ 0 := by
  have hrpos : 0 < q ^ (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hq _
  rw [SatakeReciprocity.htFrobeniusEigenvalues_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne') (S.ne_zero i)
/-- Right-inverse identity for the diagonal Harris–Taylor Frobenius matrix ($q > 0$). -/
theorem diagonal_htFrobenius_mul_inv {n : ℕ} {q : ℝ} (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    Matrix.diagonal (SatakeReciprocity.htFrobeniusEigenvalues q S.α) *
      Matrix.diagonal (fun i ↦ (SatakeReciprocity.htFrobeniusEigenvalues q S.α i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congr_arg Matrix.diagonal
    (funext fun i ↦ mul_inv_cancel₀ (htFrobeniusEigenvalues_ne_zero hq S i))
/-- Left-inverse identity for the diagonal Harris–Taylor Frobenius matrix ($q > 0$). -/
theorem diagonal_inv_mul_htFrobenius {n : ℕ} {q : ℝ} (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    Matrix.diagonal (fun i ↦ (SatakeReciprocity.htFrobeniusEigenvalues q S.α i)⁻¹) *
      Matrix.diagonal (SatakeReciprocity.htFrobeniusEigenvalues q S.α) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congr_arg Matrix.diagonal
    (funext fun i ↦ inv_mul_cancel₀ (htFrobeniusEigenvalues_ne_zero hq S i))
/-- Canonical Harris–Taylor unramified matrix Weil–Deligne representation $(\mathrm{diag}(\beta_0,
\dots, \beta_{n-1}),\, 0)$ over $\mathbb{C}$ of scale $q$ attached to an unramified Satake datum `S`
for $q > 0$, where $\beta_i = q^{(n-1)/2} \alpha_i$. -/
noncomputable def htUnramifiedWD {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    WeilDeligneMonodromy.WeilDeligneRep ℂ n (q : ℂ) :=
  WeilDeligneMonodromy.unramifiedWD ℂ n (q : ℂ)
    (Matrix.diagonal (SatakeReciprocity.htFrobeniusEigenvalues q S.α))
    (Matrix.diagonal (fun i ↦ (SatakeReciprocity.htFrobeniusEigenvalues q S.α i)⁻¹))
    (diagonal_htFrobenius_mul_inv hq S)
    (diagonal_inv_mul_htFrobenius hq S)
/-- Definitional characterization of `htUnramifiedWD`. -/
theorem htUnramifiedWD_def {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (htUnramifiedWD q hq S).Φ = Matrix.diagonal (SatakeReciprocity.htFrobeniusEigenvalues q S.α) ∧
      (htUnramifiedWD q hq S).N = 0 := ⟨rfl, rfl⟩
/-- Frobenius matrix of `htUnramifiedWD`. -/
@[simp] theorem htUnramifiedWD_frob {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (htUnramifiedWD q hq S).Φ =
      Matrix.diagonal (SatakeReciprocity.htFrobeniusEigenvalues q S.α) := rfl
/-- Explicit inverse Frobenius matrix of `htUnramifiedWD`. -/
@[simp] theorem htUnramifiedWD_frobInv {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (htUnramifiedWD q hq S).ΦInv =
      Matrix.diagonal (fun i ↦ (SatakeReciprocity.htFrobeniusEigenvalues q S.α i)⁻¹) := rfl
/-- Monodromy matrix of `htUnramifiedWD` vanishes identically. -/
@[simp] theorem htUnramifiedWD_monodromy {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (htUnramifiedWD q hq S).N = 0 := rfl
/-- Permutation matrix $P_\sigma \in \mathrm{Mat}_n(\mathbb{C})$ with entries $(P_\sigma)_{i,j} = 1$
if $\sigma(i) = j$ and $0$ otherwise. -/
def weylPermMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j ↦ if σ i = j then (1 : ℂ) else 0)
/-- Definitional unfolding of `weylPermMatrix`. -/
theorem weylPermMatrix_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    weylPermMatrix σ = Matrix.of (fun i j ↦ if σ i = j then (1 : ℂ) else 0) := rfl
/-- Entrywise evaluation of `weylPermMatrix`. -/
@[simp] theorem weylPermMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    weylPermMatrix σ i j = if σ i = j then (1 : ℂ) else 0 := rfl
/-- Right-inverse identity $P_\sigma P_{\sigma^{-1}} = I_n$ for Weyl permutation matrices. -/
theorem weylPermMatrix_mul_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    weylPermMatrix σ * weylPermMatrix σ.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ i)]
  · simp only [weylPermMatrix_apply, ↓reduceIte, one_mul, Equiv.symm_apply_apply]
  · intro k _ hk
    have hne : σ i ≠ k := hk.symm
    simp only [weylPermMatrix_apply, hne, ↓reduceIte, zero_mul]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ (σ i)))
/-- Left-inverse identity $P_{\sigma^{-1}} P_\sigma = I_n$ for Weyl permutation matrices. -/
theorem weylPermMatrix_symm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    weylPermMatrix σ.symm * weylPermMatrix σ = 1 := by
  simpa using weylPermMatrix_mul_symm σ.symm
/-- Explicit matrix Weil–Deligne isomorphism from `htUnramifiedWD q hq S₁` to `htUnramifiedWD q hq
S₂` induced by $\sigma \in S_n$ with $S_1.\alpha \circ \sigma = S_2.\alpha$. -/
noncomputable def weylPermIso {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S₁ S₂ : SatakeReciprocity.UnramifiedSatakeRoot n) (σ : Equiv.Perm (Fin n))
    (hσ : S₁.α ∘ σ = S₂.α) :
    WeilDeligneMonodromy.WeilDeligneIso (htUnramifiedWD q hq S₁) (htUnramifiedWD q hq S₂) where
  P := weylPermMatrix σ
  PInv := weylPermMatrix σ.symm
  mul_inv := weylPermMatrix_mul_symm σ
  inv_mul := weylPermMatrix_symm_mul σ
  intertwines := by
    rw [WeilDeligneMonodromy.intertwines_def]
    refine ⟨?_, ?_⟩
    · ext i j
      rw [htUnramifiedWD_frob, htUnramifiedWD_frob, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : σ i = j
      · subst hij
        have hα : S₁.α (σ i) = S₂.α i := congr_fun hσ i
        simp only [weylPermMatrix_apply, ↓reduceIte, one_mul, mul_one,
          SatakeReciprocity.htFrobeniusEigenvalues_apply, hα]
      · simp only [weylPermMatrix_apply, hij, ↓reduceIte, zero_mul, mul_zero]
    · rw [htUnramifiedWD_monodromy, htUnramifiedWD_monodromy, Matrix.mul_zero, Matrix.zero_mul]
/-- Definitional forward and inverse matrices of `weylPermIso`. -/
theorem weylPermIso_def {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S₁ S₂ : SatakeReciprocity.UnramifiedSatakeRoot n) (σ : Equiv.Perm (Fin n))
    (hσ : S₁.α ∘ σ = S₂.α) :
    (weylPermIso q hq S₁ S₂ σ hσ).P = weylPermMatrix σ ∧
      (weylPermIso q hq S₁ S₂ σ hσ).PInv = weylPermMatrix σ.symm := ⟨rfl, rfl⟩
/-- Characteristic polynomial of the Frobenius operator on `htUnramifiedWD`. -/
theorem charpoly_frob_htUnramifiedWD {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (htUnramifiedWD q hq S).Φ.charpoly = SatakeReciprocity.frobeniusCharPoly
        (SatakeReciprocity.htFrobeniusEigenvalues q S.α) := by
  rw [htUnramifiedWD_frob, Matrix.charpoly_diagonal, SatakeReciprocity.frobeniusCharPoly_def]
/-- Exact equivalence between Weyl-orbit equivalence of unramified Satake parameters and matrix
Weil–Deligne isomorphism of their Harris–Taylor unramified representations ($q > 0$). -/
theorem isWeylEquivalent_iff_isIsomorphic_htUnramifiedWD {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S₁ S₂ : SatakeReciprocity.UnramifiedSatakeRoot n) :
    SatakeReciprocity.IsWeylEquivalent S₁.α S₂.α ↔
      WeilDeligneMonodromy.IsIsomorphic (htUnramifiedWD q hq S₁) (htUnramifiedWD q hq S₂) := by
  constructor
  · intro hweyl
    rcases (SatakeReciprocity.IsWeylEquivalent_def S₁.α S₂.α).mp hweyl with ⟨σ, hσ⟩
    rw [WeilDeligneMonodromy.isIsomorphic_def]
    exact ⟨weylPermIso q hq S₁ S₂ σ hσ⟩
  · intro hiso
    have hroots := congr_arg Polynomial.roots hiso.charpoly_frob_eq
    rw [charpoly_frob_htUnramifiedWD, charpoly_frob_htUnramifiedWD,
      SatakeReciprocity.roots_frobeniusCharPoly, SatakeReciprocity.roots_frobeniusCharPoly,
      SatakeReciprocity.multiset_map_eq_iff_isWeylEquivalent,
      SatakeReciprocity.IsWeylEquivalent_def] at hroots
    rcases hroots with ⟨σ, hβ⟩
    rw [SatakeReciprocity.IsWeylEquivalent_def]
    refine ⟨σ, funext fun i ↦ ?_⟩
    have hi := congr_fun hβ i
    simp only [Function.comp_apply, SatakeReciprocity.htFrobeniusEigenvalues_apply] at hi
    have hs_pos : 0 < q ^ (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hq _
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne') hi
private lemma exists_even_mul_pred (n : ℕ) : ∃ k : ℕ, n * (n - 1) = 2 * k := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    rcases m with _ | d
    · exact ⟨0, rfl⟩
    · rcases ih with ⟨k, hk⟩
      refine ⟨k + (d + 1), ?_⟩
      change (d + 1 + 1) * (d + 1) = 2 * (k + (d + 1))
      have hk' : (d + 1) * d = 2 * k := hk
      have hexp : (d + 1 + 1) * (d + 1) = (d + 1) * d + 2 * (d + 1) := by ring
      omega
private lemma rpow_half_mul_pred_eq_pow {q : ℝ} (hq : 0 < q) (n : ℕ) :
    ((q ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℝ) : ℂ) = (q : ℂ) ^ (n * (n - 1) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · norm_num
  · rcases exists_even_mul_pred n with ⟨k, hk⟩
    have hdiv : n * (n - 1) / 2 = k := by omega
    have hexp : (n : ℝ) * ((n : ℝ) - 1) / 2 = (k : ℝ) := by
      have hn1 : 1 ≤ n := hn_pos
      have hcast : (n : ℝ) * ((n : ℝ) - 1) = ((n * (n - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
      rw [hcast, hk]
      push_cast
      ring
    have hq_pos : 0 < q := hq
    have _ := hq_pos.ne'
    rw [hdiv, hexp, Real.rpow_natCast, Complex.ofReal_pow]
/-- Frobenius power trace on `htUnramifiedWD` equals the Adams/Newton power sum of the Harris–Taylor
Frobenius eigenvalues. -/
theorem trace_frob_pow_htUnramifiedWD {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) (r : ℕ) :
    ((htUnramifiedWD q hq S).Φ ^ r).trace = SatakeReciprocity.powerSumTrace r
        (SatakeReciprocity.htFrobeniusEigenvalues q S.α) := by
  rw [htUnramifiedWD_frob, Matrix.diagonal_pow, Matrix.trace_diagonal,
    SatakeReciprocity.powerSumTrace_def]
  rfl
/-- Frobenius determinant on `htUnramifiedWD` equals $q^{n(n-1)/2} \prod_i \alpha_i$ with exact
natural-number exponent $n(n-1)/2$. -/
theorem det_frob_htUnramifiedWD {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (htUnramifiedWD q hq S).Φ.det =
      (q : ℂ) ^ (n * (n - 1) / 2) * SatakeReciprocity.centralParam S.α := by
  rw [htUnramifiedWD_frob, Matrix.det_diagonal,
    SatakeReciprocity.prod_htFrobeniusEigenvalues q hq.le S.α,
    rpow_half_mul_pred_eq_pow hq n, ← SatakeReciprocity.centralParam_def]
/-- Matrix inverse Euler polynomial identity $\det(I_n - q^{-s} \Phi_S) = E(S.\alpha, q, s - (n -
1)/2)$ for `htUnramifiedWD` ($q > 0$). -/
theorem det_one_sub_cpow_frob_htUnramifiedWD {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) (s : ℂ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) - ((q : ℂ) ^ (-s)) • (htUnramifiedWD q hq S).Φ).det =
      SatakeReciprocity.invEulerFactor S.α q (s - ((n : ℂ) - 1) / 2) := by
  have hdiag : (1 : Matrix (Fin n) (Fin n) ℂ) - ((q : ℂ) ^ (-s)) • (htUnramifiedWD q hq S).Φ =
        Matrix.diagonal (fun i ↦
          1 - SatakeReciprocity.htFrobeniusEigenvalues q S.α i * (q : ℂ) ^ (-s)) := by
    ext i j
    rw [htUnramifiedWD_frob]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      ring
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply,
        Matrix.diagonal_apply_ne _ hij, smul_zero, sub_zero]
  rw [hdiag, Matrix.det_diagonal, ← SatakeReciprocity.invEulerFactor_def,
    SatakeReciprocity.invEulerFactor_htFrobeniusEigenvalues q hq S.α s]
/-- Unified spectral, trace, determinant, characteristic-polynomial, and local $L$-factor
reciprocity theorem for `htUnramifiedWD` ($q > 0$). -/
theorem htUnramifiedWD_spectral_reciprocity {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) (r : ℕ) (s : ℂ) :
    ((htUnramifiedWD q hq S).Φ ^ r).trace = ((q ^ ((r : ℝ) * ((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
          SatakeReciprocity.powerSumTrace r S.α ∧
      (htUnramifiedWD q hq S).Φ.det =
        (q : ℂ) ^ (n * (n - 1) / 2) * SatakeReciprocity.centralParam S.α ∧
      (htUnramifiedWD q hq S).Φ.charpoly = SatakeReciprocity.frobeniusCharPoly
          (SatakeReciprocity.htFrobeniusEigenvalues q S.α) ∧
      ((1 : Matrix (Fin n) (Fin n) ℂ) - ((q : ℂ) ^ (-s)) • (htUnramifiedWD q hq S).Φ).det =
        SatakeReciprocity.invEulerFactor S.α q (s - ((n : ℂ) - 1) / 2) ∧
      (((1 : Matrix (Fin n) (Fin n) ℂ) -
          ((q : ℂ) ^ (-s)) • (htUnramifiedWD q hq S).Φ).det)⁻¹ =
        SatakeReciprocity.localLFactor S.α q (s - ((n : ℂ) - 1) / 2) := by
  refine ⟨?_, det_frob_htUnramifiedWD q hq S, charpoly_frob_htUnramifiedWD q hq S,
    det_one_sub_cpow_frob_htUnramifiedWD q hq S s, ?_⟩
  · rw [trace_frob_pow_htUnramifiedWD,
      SatakeReciprocity.powerSumTrace_htFrobeniusEigenvalues q hq.le r S.α]
  · rw [det_one_sub_cpow_frob_htUnramifiedWD, SatakeReciprocity.localLFactor_def]

/-! ### 2. Polarized `(w, w̄)` Conjugate Split-Prime Descent and Similitude Duality -/
/-- Contragredient Satake datum $S^\vee = (\alpha_0^{-1}, \dots, \alpha_{n-1}^{-1}) \in
(\mathbb{C}^\times)^n$ representing the conjugate split place $\overline{w}$. -/
noncomputable def contragredientSatakeData {n : ℕ}
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    SatakeReciprocity.UnramifiedSatakeRoot n where
  α := SatakeReciprocity.contragredientSatake S.α
  ne_zero i := by
    rw [SatakeReciprocity.contragredientSatake_apply]
    exact inv_ne_zero (S.ne_zero i)
/-- Definitional unfolding of `contragredientSatakeData`. -/
theorem contragredientSatakeData_def {n : ℕ}
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (contragredientSatakeData S).α = SatakeReciprocity.contragredientSatake S.α := rfl
/-- Underlying tuple of `contragredientSatakeData`. -/
@[simp] theorem contragredientSatakeData_α {n : ℕ}
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (contragredientSatakeData S).α = SatakeReciprocity.contragredientSatake S.α := rfl
/-- Contragredient duality on `UnramifiedSatakeRoot n` is strictly involutive. -/
@[simp] theorem contragredientSatakeData_contragredientSatakeData {n : ℕ}
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    contragredientSatakeData (contragredientSatakeData S) = S := by
  ext i
  simp only [contragredientSatakeData_α, SatakeReciprocity.contragredientSatake_apply, inv_inv]
/-- Exact alignment between `SatakeReciprocity.htFrobeniusEigenvalues` and
`SplitPrimeDescent.harrisTaylorTwist`. -/
theorem htFrobeniusEigenvalues_eq_harrisTaylorTwist {n : ℕ} (q : ℝ) (α : Fin n → ℂ) :
    SatakeReciprocity.htFrobeniusEigenvalues q α = SplitPrimeDescent.harrisTaylorTwist q n α := by
  ext i
  rw [SatakeReciprocity.htFrobeniusEigenvalues_apply, SplitPrimeDescent.harrisTaylorTwist_apply,
    SplitPrimeDescent.harrisTaylorScale_def]
/-- `(S.α, (contragredientSatakeData S).α)` satisfies `SplitPrimeDescent.IsConjugateDualSatake`. -/
theorem isConjugateDualSatake_contragredientSatakeData {n : ℕ}
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    SplitPrimeDescent.IsConjugateDualSatake S.α (contragredientSatakeData S).α := by
  rw [SplitPrimeDescent.isConjugateDualSatake_def]
  intro i
  rw [contragredientSatakeData_α, SatakeReciprocity.contragredientSatake_apply]
  exact ⟨S.ne_zero i, rfl⟩
/-- Polarized Frobenius eigenvalue reciprocity at conjugate split places `(w, w̄)` ($q > 0$):
`contragredientSatakeData` satisfies `SplitPrimeDescent.IsPolarizedFrobenius` under the
Harris–Taylor shift, so $\beta_{w,i} \beta_{\overline{w},i} = q^{n-1}$ (Shin 2011, Theorem 1.2(i)).
-/
theorem isPolarizedFrobenius_htFrobeniusEigenvalues {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    SplitPrimeDescent.IsConjugateDualSatake S.α (contragredientSatakeData S).α ∧
      SplitPrimeDescent.IsPolarizedFrobenius q
        (SatakeReciprocity.htFrobeniusEigenvalues q S.α)
        (SatakeReciprocity.htFrobeniusEigenvalues q (contragredientSatakeData S).α) ∧
      (∀ i : Fin n, SatakeReciprocity.htFrobeniusEigenvalues q S.α i *
          SatakeReciprocity.htFrobeniusEigenvalues q (contragredientSatakeData S).α i =
            (q : ℂ) ^ (n - 1)) := by
  have hdual := isConjugateDualSatake_contragredientSatakeData S
  have hpol : SplitPrimeDescent.IsPolarizedFrobenius q
      (SatakeReciprocity.htFrobeniusEigenvalues q S.α)
      (SatakeReciprocity.htFrobeniusEigenvalues q (contragredientSatakeData S).α) := by
    rw [htFrobeniusEigenvalues_eq_harrisTaylorTwist, htFrobeniusEigenvalues_eq_harrisTaylorTwist]
    exact (SplitPrimeDescent.isConjugateDualSatake_iff_isPolarizedFrobenius hq _ _).mp hdual
  exact ⟨hdual, hpol, fun i ↦ hpol.mul_eq_pow i⟩
/-- Matrix-level polarized split Frobenius operator datum `htPolarizedFrobenius q hq S` over `ℂ`
pairing $\Phi_w = \Phi_S$ and $\Phi_{\overline{w}} = \Phi_{S^\vee}$ with $J = I_n$ and unit $q$. -/
noncomputable def htPolarizedFrobenius {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    SplitPrimeDescent.SplitPolarizedFrobenius ℂ n where
  phiW :=
    { val := (htUnramifiedWD q hq S).Φ
      inv := (htUnramifiedWD q hq S).ΦInv
      val_inv := (htUnramifiedWD q hq S).mul_inv
      inv_val := (htUnramifiedWD q hq S).inv_mul }
  phiWBar :=
    { val := (htUnramifiedWD q hq (contragredientSatakeData S)).Φ
      inv := (htUnramifiedWD q hq (contragredientSatakeData S)).ΦInv
      val_inv := (htUnramifiedWD q hq (contragredientSatakeData S)).mul_inv
      inv_val := (htUnramifiedWD q hq (contragredientSatakeData S)).inv_mul }
  polForm := 1
  qUnit := Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne')
  intertwining := by
    change (htUnramifiedWD q hq S).Φ.transpose * (1 : Matrix (Fin n) (Fin n) ℂ) *
        (htUnramifiedWD q hq (contragredientSatakeData S)).Φ =
      (((Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne') ^ ((n : ℤ) - 1) : ℂˣ) : ℂ)) •
        (1 : Matrix (Fin n) (Fin n) ℂ)
    rw [Matrix.mul_one, htUnramifiedWD_frob, htUnramifiedWD_frob, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    have hsq : ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) =
        ((Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne') ^ ((n : ℤ) - 1) : ℂˣ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← SplitPrimeDescent.harrisTaylorScale_def,
        SplitPrimeDescent.harrisTaylorScale_mul_self hq n, Complex.ofReal_zpow,
        Units.val_zpow_eq_zpow_val, Units.val_mk0]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, SatakeReciprocity.htFrobeniusEigenvalues_apply,
        contragredientSatakeData_α, SatakeReciprocity.contragredientSatake_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      calc
        ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * S.α i *
            (((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (S.α i)⁻¹) =
          (((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) *
            (S.α i * (S.α i)⁻¹) := by ring
        _ = ((Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne') ^
              ((n : ℤ) - 1) : ℂˣ) : ℂ) := by
          rw [hsq, mul_inv_cancel₀ (S.ne_zero i), mul_one]
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, Matrix.one_apply_ne hij,
        smul_zero]
/-- Definitional projections of `htPolarizedFrobenius`. -/
theorem htPolarizedFrobenius_def {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (htPolarizedFrobenius q hq S).phiW.val = (htUnramifiedWD q hq S).Φ ∧
      (htPolarizedFrobenius q hq S).phiWBar.val =
        (htUnramifiedWD q hq (contragredientSatakeData S)).Φ ∧
      (htPolarizedFrobenius q hq S).polForm = 1 ∧
      ((htPolarizedFrobenius q hq S).qUnit : ℂ) = (q : ℂ) := ⟨rfl, rfl, rfl, rfl⟩
/-- First Frobenius operator of `htPolarizedFrobenius`. -/
theorem htPolarizedFrobenius_phiW {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (htPolarizedFrobenius q hq S).phiW.val = (htUnramifiedWD q hq S).Φ := rfl
/-- Conjugate-place Frobenius operator of `htPolarizedFrobenius`. -/
theorem htPolarizedFrobenius_phiWBar {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    (htPolarizedFrobenius q hq S).phiWBar.val =
      (htUnramifiedWD q hq (contragredientSatakeData S)).Φ := rfl
/-- Invertibility witness $q^m (q^{-1})^m = 1$ in $\mathbb{C}$ for $q > 0$. -/
theorem q_pow_mul_inv_pow {q : ℝ} (hq : 0 < q) (m : ℕ) : ((q : ℂ) ^ m) * (((q : ℂ)⁻¹) ^ m) = 1 := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [← mul_pow, mul_inv_cancel₀ hq_ne, one_pow]
/-- Exact Weil–Deligne identity at conjugate split places `(w, w̄)`: `htUnramifiedWD q hq
(contragredientSatakeData S)` equals the $q^{n-1}$-twist of the contragredient dual `dualWD
(htUnramifiedWD q hq S)`, and hence is isomorphic to it. -/
theorem htUnramifiedWD_contragredient_eq_twist_dual {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    htUnramifiedWD q hq (contragredientSatakeData S) = WeilDeligneMonodromy.twistBy
          (WeilDeligneMonodromy.dualWD (htUnramifiedWD q hq S))
          ((q : ℂ) ^ (n - 1)) (((q : ℂ)⁻¹) ^ (n - 1)) (q_pow_mul_inv_pow hq (n - 1)) ∧
      WeilDeligneMonodromy.IsIsomorphic
        (htUnramifiedWD q hq (contragredientSatakeData S))
        (WeilDeligneMonodromy.twistBy
          (WeilDeligneMonodromy.dualWD (htUnramifiedWD q hq S))
          ((q : ℂ) ^ (n - 1)) (((q : ℂ)⁻¹) ^ (n - 1)) (q_pow_mul_inv_pow hq (n - 1))) := by
  have heq : htUnramifiedWD q hq (contragredientSatakeData S) = WeilDeligneMonodromy.twistBy
          (WeilDeligneMonodromy.dualWD (htUnramifiedWD q hq S))
          ((q : ℂ) ^ (n - 1)) (((q : ℂ)⁻¹) ^ (n - 1)) (q_pow_mul_inv_pow hq (n - 1)) := by
    apply WeilDeligneMonodromy.WeilDeligneRep.ext
    · ext i j
      rw [WeilDeligneMonodromy.twistBy_frob, WeilDeligneMonodromy.dualWD_frob,
        htUnramifiedWD_frob, htUnramifiedWD_frobInv, Matrix.diagonal_transpose]
      by_cases hij : i = j
      · subst hij
        have hpol := (isPolarizedFrobenius_htFrobeniusEigenvalues q hq S).2.1
        have hnat := (SplitPrimeDescent.isPolarizedFrobenius_iff_natPow q _ _).mp hpol i
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        exact hnat.2
      · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, smul_zero]
    · rw [htUnramifiedWD_monodromy, WeilDeligneMonodromy.twistBy_monodromy,
        WeilDeligneMonodromy.dualWD_monodromy, htUnramifiedWD_monodromy,
        Matrix.transpose_zero, neg_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact WeilDeligneMonodromy.IsIsomorphic.refl _
/-- Shin (2011, Theorem 1.2(i)–(ii)) split-similitude projection, determinant pairing,
characteristic polynomial duality, and local Euler polynomial functional equation on
`htPolarizedFrobenius q hq S` ($q > 0$, $n \ge 1$, $X \neq 0$). -/
theorem htPolarizedFrobenius_euler_reciprocity {n : ℕ} (hn : 1 ≤ n) (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) {X : ℂ} (hX : X ≠ 0) :
    (((SplitPrimeDescent.SplitUnitarySimilitude.equivGLProdUnits
          (htPolarizedFrobenius q hq S).toSplitUnitarySimilitude).1 :
        Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        (htUnramifiedWD q hq S).Φ ∧
      (((SplitPrimeDescent.SplitUnitarySimilitude.equivGLProdUnits
          (htPolarizedFrobenius q hq S).toSplitUnitarySimilitude).2 : ℂˣ) : ℂ) =
        (q : ℂ) ^ (n - 1) ∧
      (htUnramifiedWD q hq S).Φ.det * (htUnramifiedWD q hq (contragredientSatakeData S)).Φ.det =
        (q : ℂ) ^ (n * (n - 1)) ∧
      Polynomial.C (htUnramifiedWD q hq S).Φ.det *
          (htUnramifiedWD q hq (contragredientSatakeData S)).Φ.charpolyRev =
        (-1 : ℂ[X]) ^ n * (htUnramifiedWD q hq S).Φ.charpoly.comp
            (Polynomial.C ((q : ℂ) ^ (n - 1)) * Polynomial.X) ∧
      ((1 : Matrix (Fin n) (Fin n) ℂ) -
          X • (htUnramifiedWD q hq (contragredientSatakeData S)).Φ).det =
        ((-((q : ℂ) ^ (n - 1) * X)) ^ n / (htUnramifiedWD q hq S).Φ.det) *
          ((1 : Matrix (Fin n) (Fin n) ℂ) -
            (((q : ℂ) ^ (n - 1))⁻¹ * X⁻¹) • (htUnramifiedWD q hq S).Φ).det := by
  have hexp : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  have hunit : (((htPolarizedFrobenius q hq S).qUnit ^ ((n : ℤ) - 1) : ℂˣ) : ℂ) =
      (q : ℂ) ^ (n - 1) := by
    rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  have hdet := (htPolarizedFrobenius q hq S).det_phiW_mul_det_phiWBar
  have hpoly := (htPolarizedFrobenius q hq S).det_mul_charpolyRev_phiWBar_eq_charpoly_comp
  rw [hunit] at hpoly
  have hrec := SplitPrimeDescent.det_one_sub_smul_polarized_reciprocity
    (htPolarizedFrobenius q hq S) hn hX
  refine ⟨rfl, ?_, hdet, hpoly, hrec.1.trans hrec.2.2⟩
  rw [SplitPrimeDescent.SplitUnitarySimilitude.equivGLProdUnits_apply_snd,
    (htPolarizedFrobenius q hq S).toSplitUnitarySimilitude_def.2.2, hunit]

/-! ### 3. Ramified Monodromy-Steinberg Realization and Igusa Stratum Trace Compatibility -/
/-- Genuine matrix Weil–Deligne representation $\mathrm{WD}_{\mathrm{BZ}}(q, n, b)$ of rank `b.len`
and scale $q$ over $\mathbb{C}$ attached to a Bernstein–Zelevinsky segment block $b$ at residue
cardinality $q > 1$ in ambient rank $n$. -/
noncomputable def zelevinskyBlockWD (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock) :
    WeilDeligneMonodromy.WeilDeligneRep ℂ b.len (q : ℂ) :=
  WeilDeligneMonodromy.steinbergWD ℂ b.len (q : ℂ) (HarrisTaylorBridge.kerNEigenvalue q n b)
    (Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one hq).ne')
    (HarrisTaylorBridge.kerNEigenvalue_ne_zero (lt_trans zero_lt_one hq) n b)
/-- Definitional characterization of `zelevinskyBlockWD`. -/
theorem zelevinskyBlockWD_def (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock) :
    (zelevinskyBlockWD q hq n b).Φ = WeilDeligneMonodromy.steinbergFrob ℂ b.len (q : ℂ)
          (HarrisTaylorBridge.kerNEigenvalue q n b) ∧
      (zelevinskyBlockWD q hq n b).N = WeilDeligneMonodromy.steinbergMonodromy ℂ b.len := ⟨rfl, rfl⟩
/-- Exact matrix identification: the Frobenius matrix of `zelevinskyBlockWD q hq n b` coincides with
`HarrisTaylorBridge.frobMatrix q n b`. -/
@[simp] theorem zelevinskyBlockWD_frob_eq_frobMatrix (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock) :
    (zelevinskyBlockWD q hq n b).Φ = HarrisTaylorBridge.frobMatrix q n b := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  rw [(zelevinskyBlockWD_def q hq n b).1, WeilDeligneMonodromy.steinbergFrob_def,
    HarrisTaylorBridge.frobMatrix_def]
  refine congr_arg Matrix.diagonal (funext fun j ↦ ?_)
  rw [HarrisTaylorBridge.arithEigenvalue_eq_q_pow_mul_kerNEigenvalue hqpos n b j, mul_comm]
/-- Exact matrix identification: the monodromy matrix of `zelevinskyBlockWD q hq n b` coincides on
the nose with `HarrisTaylorBridge.monodromyMatrix b.len`. -/
@[simp] theorem zelevinskyBlockWD_monodromy_eq_monodromyMatrix (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock) :
    (zelevinskyBlockWD q hq n b).N = HarrisTaylorBridge.monodromyMatrix b.len := rfl
/-- Canonical $\mathbb{C}$-linear coordinate equivalence $(\mathrm{Fin}\, 1 \to \mathbb{C})
\simeq_{\mathbb{C}} \ker N$ identifying `Fin 1 → ℂ` with the monodromy kernel $\mathbb{C} e_0$ of
`steinbergMonodromy ℂ m` ($m \ge 1$) via $u \mapsto u(0)\, e_0$. -/
noncomputable def kerSteinbergSpanEquiv {m : ℕ} (hm : 1 ≤ m) :
    (Fin 1 → ℂ) ≃ₗ[ℂ]
      LinearMap.ker (WeilDeligneMonodromy.steinbergMonodromy ℂ m).mulVecLin where
  toFun u := ⟨u 0 • Pi.single ⟨0, hm⟩ (1 : ℂ), by
      rw [WeilDeligneMonodromy.ker_steinbergMonodromy_of_pos hm]
      exact Submodule.smul_mem _ (u 0) (Submodule.subset_span rfl)⟩
  invFun w := fun _ ↦ w.1 ⟨0, hm⟩
  map_add' u₁ u₂ := Subtype.ext (add_smul (u₁ 0) (u₂ 0) _)
  map_smul' c u := Subtype.ext (mul_smul c (u 0) _)
  left_inv u := by
    ext i
    rw [Fin.eq_zero i]
    dsimp only
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  right_inv w := by
    apply Subtype.ext
    ext j
    dsimp only
    have hw := (WeilDeligneMonodromy.mem_ker_steinbergMonodromy_iff w.1).mp w.2
    by_cases hj0 : (j : ℕ) = 0
    · have hj : j = ⟨0, hm⟩ := Fin.ext hj0
      subst hj
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · have hjne : j ≠ ⟨0, hm⟩ := fun heq ↦ hj0 (congr_arg Fin.val heq)
      rw [Pi.smul_apply, Pi.single_eq_of_ne hjne, smul_zero, hw j hj0]
/-- Definitional evaluation of `kerSteinbergSpanEquiv` on the generator `Pi.single 0 1` and on
arbitrary coordinate vectors. -/
theorem kerSteinbergSpanEquiv_def {m : ℕ} (hm : 1 ≤ m) (u : Fin 1 → ℂ) :
    (kerSteinbergSpanEquiv hm (Pi.single 0 (1 : ℂ))).1 =
        (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℂ) : Fin m → ℂ) ∧
      (kerSteinbergSpanEquiv hm u).1 =
        u 0 • (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℂ) : Fin m → ℂ) := by
  refine ⟨?_, rfl⟩
  change (Pi.single (0 : Fin 1) (1 : ℂ) : Fin 1 → ℂ) 0 •
    (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℂ) : Fin m → ℂ) = _
  rw [Pi.single_eq_same, one_smul]
/-- Exact Weil–Deligne commutation, sharp nilpotency index ($N^m = 0$, $N^{m-1} \neq 0$),
one-dimensional monodromy kernel ($\dim_{\mathbb{C}} \ker N = 1$), and Frobenius segment trace
identity for `zelevinskyBlockWD q hq n b`. -/
theorem zelevinskyBlockWD_comm_nilpotency_and_trace (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock) (r : ℕ) :
    (zelevinskyBlockWD q hq n b).N * (zelevinskyBlockWD q hq n b).Φ =
        (q : ℂ) • ((zelevinskyBlockWD q hq n b).Φ * (zelevinskyBlockWD q hq n b).N) ∧
      (zelevinskyBlockWD q hq n b).N ^ b.len = 0 ∧
      (zelevinskyBlockWD q hq n b).N ^ (b.len - 1) ≠ 0 ∧
      Module.rank ℂ (LinearMap.ker (zelevinskyBlockWD q hq n b).N.mulVecLin) = 1 ∧
      ((zelevinskyBlockWD q hq n b).Φ ^ r).trace = HarrisTaylorBridge.segmentTrace q n b r := by
  refine ⟨(zelevinskyBlockWD q hq n b).comm_rel, ?_, ?_, ?_, ?_⟩
  · rw [(zelevinskyBlockWD_def q hq n b).2]
    exact WeilDeligneMonodromy.steinbergMonodromy_pow_self b.len
  · rw [(zelevinskyBlockWD_def q hq n b).2]
    exact WeilDeligneMonodromy.steinbergMonodromy_pow_pred_ne_zero
      (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp b.len_pos))
  · rw [(zelevinskyBlockWD_def q hq n b).2, ← (kerSteinbergSpanEquiv b.len_pos).rank_eq,
      (LinearEquiv.funUnique (Fin 1) ℂ ℂ).rank_eq]
    exact CommSemiring.rank_self ℂ
  · rw [zelevinskyBlockWD_frob_eq_frobMatrix,
      HarrisTaylorBridge.segmentTrace_eq_trace_frobMatrix]
/-- Restricted geometric Frobenius endomorphism $\Phi_b|_{\ker N_b}$ on the monodromy-invariant
subspace `LinearMap.ker (zelevinskyBlockWD q hq n b).N.mulVecLin`. -/
noncomputable def zelevinskyBlockFrobKerN (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock) :
    Module.End ℂ (LinearMap.ker (zelevinskyBlockWD q hq n b).N.mulVecLin) :=
  (zelevinskyBlockWD q hq n b).Φ.mulVecLin.restrict fun v hv ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (zelevinskyBlockWD q hq n b).comm_rel,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]
/-- Definitional action of `zelevinskyBlockFrobKerN` on any kernel vector. -/
theorem zelevinskyBlockFrobKerN_def (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock)
    (v : LinearMap.ker (zelevinskyBlockWD q hq n b).N.mulVecLin) :
    (zelevinskyBlockFrobKerN q hq n b v).1 = (zelevinskyBlockWD q hq n b).Φ *ᵥ v.1 := rfl
/-- The $1 \times 1$ matrix representing $\Phi_b|_{\ker N_b}$ on `Fin 1 → ℂ` via
`kerSteinbergSpanEquiv b.len_pos`. -/
noncomputable def zelevinskyBlockKerNMatrix (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock) : Matrix (Fin 1) (Fin 1) ℂ :=
  LinearMap.toMatrix'
    (((kerSteinbergSpanEquiv b.len_pos).symm.toLinearMap.comp
        (zelevinskyBlockFrobKerN q hq n b)).comp
      (kerSteinbergSpanEquiv b.len_pos).toLinearMap)
/-- Definitional unfolding of `zelevinskyBlockKerNMatrix`. -/
theorem zelevinskyBlockKerNMatrix_def (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock) :
    zelevinskyBlockKerNMatrix q hq n b =
      LinearMap.toMatrix'
        (((kerSteinbergSpanEquiv b.len_pos).symm.toLinearMap.comp
            (zelevinskyBlockFrobKerN q hq n b)).comp
          (kerSteinbergSpanEquiv b.len_pos).toLinearMap) := rfl
/-- Explicit $\ker N_b = \mathbb{C} e_0$ identification, Deligne weight-$(n - m)$ Frobenius
eigenvalue $q^{(n-m)/2}\gamma$ on $e_0$, and $1 \times 1$ inverse Euler polynomial / Dirichlet
factor alignment on `zelevinskyBlockWD q hq n b` via `kerSteinbergSpanEquiv`. -/
theorem zelevinskyBlockWD_kerN_action_and_invEuler (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock) (X s : ℂ) :
    LinearMap.ker (zelevinskyBlockWD q hq n b).N.mulVecLin =
        Submodule.span ℂ {Pi.single ⟨0, b.len_pos⟩ (1 : ℂ)} ∧
      (zelevinskyBlockWD q hq n b).Φ *ᵥ Pi.single ⟨0, b.len_pos⟩ (1 : ℂ) =
        HarrisTaylorBridge.kerNEigenvalue q n b • Pi.single ⟨0, b.len_pos⟩ (1 : ℂ) ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℂ[X]) -
          (Polynomial.X : ℂ[X]) • (zelevinskyBlockKerNMatrix q hq n b).map Polynomial.C).det =
        HarrisTaylorBridge.invEulerKerNPoly q n [b] ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) - X • zelevinskyBlockKerNMatrix q hq n b).det =
        (HarrisTaylorBridge.invEulerKerNPoly q n [b]).eval X ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) -
          ((q : ℂ) ^ (-s)) • zelevinskyBlockKerNMatrix q hq n b).det =
        HarrisTaylorBridge.invEulerKerN q n [b] s := by
  have heig : (zelevinskyBlockWD q hq n b).Φ *ᵥ Pi.single ⟨0, b.len_pos⟩ (1 : ℂ) =
      HarrisTaylorBridge.kerNEigenvalue q n b • Pi.single ⟨0, b.len_pos⟩ (1 : ℂ) := by
    rw [(zelevinskyBlockWD_def q hq n b).1]
    exact WeilDeligneMonodromy.steinbergFrob_mulVec_zero_of_pos b.len_pos (q : ℂ)
      (HarrisTaylorBridge.kerNEigenvalue q n b)
  have hmat00 : zelevinskyBlockKerNMatrix q hq n b 0 0 =
      HarrisTaylorBridge.kerNEigenvalue q n b := by
    rw [zelevinskyBlockKerNMatrix_def, LinearMap.toMatrix'_apply]
    let e1 : Fin 1 → ℂ := Pi.single 0 (1 : ℂ)
    have hval : ((zelevinskyBlockWD q hq n b).Φ *ᵥ (kerSteinbergSpanEquiv b.len_pos e1).1) =
          HarrisTaylorBridge.kerNEigenvalue q n b • Pi.single ⟨0, b.len_pos⟩ (1 : ℂ) := by
      rw [(kerSteinbergSpanEquiv_def b.len_pos 0).1, heig]
    change ((zelevinskyBlockWD q hq n b).Φ *ᵥ (kerSteinbergSpanEquiv b.len_pos e1).1)
      ⟨0, b.len_pos⟩ = _
    rw [hval, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  refine ⟨WeilDeligneMonodromy.ker_steinbergMonodromy_of_pos b.len_pos, heig, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.map_apply, hmat00, HarrisTaylorBridge.invEulerKerNPoly_cons,
      HarrisTaylorBridge.invEulerKerNPoly_nil, mul_one, smul_eq_mul, mul_comm]
  · rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, hmat00,
      HarrisTaylorBridge.invEulerKerNPoly_cons, HarrisTaylorBridge.invEulerKerNPoly_nil, mul_one,
      smul_eq_mul, mul_comm]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  · rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, hmat00,
      HarrisTaylorBridge.invEulerKerN_cons, HarrisTaylorBridge.invEulerKerN_nil, mul_one,
      smul_eq_mul, mul_comm]
/-- Iterated block-diagonal matrix Weil–Deligne representation attached to a multi-segment list
`segs` at residue cardinality $q > 1$ in ambient rank $n$. -/
noncomputable def zelevinskyListWD (q : ℝ) (hq : 1 < q) (n : ℕ) :
    (segs : List HarrisTaylorBridge.ZelevinskyBlock) →
      WeilDeligneMonodromy.WeilDeligneRep ℂ (HarrisTaylorBridge.totalRank segs) (q : ℂ)
  | [] =>
      WeilDeligneMonodromy.unramifiedWD ℂ 0 (q : ℂ) 1 1 (Matrix.mul_one 1) (Matrix.mul_one 1)
  | b :: tail =>
      WeilDeligneMonodromy.directSumWD
        (zelevinskyBlockWD q hq n b) (zelevinskyListWD q hq n tail)
/-- Definitional base and step equations for `zelevinskyListWD`. -/
theorem zelevinskyListWD_def (q : ℝ) (hq : 1 < q) (n : ℕ)
    (b : HarrisTaylorBridge.ZelevinskyBlock) (tail : List HarrisTaylorBridge.ZelevinskyBlock) :
    (zelevinskyListWD q hq n []).N = 0 ∧ zelevinskyListWD q hq n (b :: tail) =
        WeilDeligneMonodromy.directSumWD
          (zelevinskyBlockWD q hq n b) (zelevinskyListWD q hq n tail) := ⟨rfl, rfl⟩
/-- Reindexing transport of a complex matrix Weil–Deligne representation along a bijection `e : Fin
n₁ ≃ Fin n₂`. -/
def reindexWD {n₁ n₂ : ℕ} {q : ℂ} (e : Fin n₁ ≃ Fin n₂)
    (R : WeilDeligneMonodromy.WeilDeligneRep ℂ n₁ q) :
    WeilDeligneMonodromy.WeilDeligneRep ℂ n₂ q where
  Φ := Matrix.reindex e e R.Φ
  ΦInv := Matrix.reindex e e R.ΦInv
  N := Matrix.reindex e e R.N
  mul_inv := by
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm, R.mul_inv, Matrix.submatrix_one_equiv]
  inv_mul := by
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm, R.inv_mul, Matrix.submatrix_one_equiv]
  comm_rel := by
    ext i j
    have hij := congr_fun (congr_fun R.comm_rel (e.symm i)) (e.symm j)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.smul_apply] at hij ⊢
    rw [← e.symm.sum_comp (fun k ↦ R.Φ (e.symm i) k * R.N k (e.symm j)),
      ← e.symm.sum_comp (fun k ↦ R.N (e.symm i) k * R.Φ k (e.symm j))] at hij
    exact hij
  exists_nilpotent := by
    rcases R.exists_nilpotent with ⟨m, hm⟩
    have hpow : ∀ k : ℕ, (Matrix.reindex e e R.N) ^ k = Matrix.reindex e e (R.N ^ k) := by
      intro k
      induction k with
      | zero => simp only [pow_zero, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
      | succ k ih =>
        rw [pow_succ, ih]
        simp only [Matrix.reindex_apply]
        rw [Matrix.submatrix_mul_equiv _ _ _ e.symm, ← pow_succ]
    refine ⟨m, ?_⟩
    rw [hpow m, hm]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
/-- Definitional unfolding of `reindexWD`. -/
theorem reindexWD_def {n₁ n₂ : ℕ} {q : ℂ} (e : Fin n₁ ≃ Fin n₂)
    (R : WeilDeligneMonodromy.WeilDeligneRep ℂ n₁ q) :
    (reindexWD e R).Φ = Matrix.reindex e e R.Φ ∧
      (reindexWD e R).N = Matrix.reindex e e R.N := ⟨rfl, rfl⟩
/-- Rank-$n$ matrix Weil–Deligne representation $\mathrm{WD}_{\mathrm{BZ}}(D)$ attached to a
Bernstein–Zelevinsky decomposition `D : HarrisTaylorBridge.ZelevinskyDecomposition n`. -/
noncomputable def zelevinskyDecompWD {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    WeilDeligneMonodromy.WeilDeligneRep ℂ n (D.q : ℂ) :=
  reindexWD (finCongr D.totalRank_eq) (zelevinskyListWD D.q D.one_lt_q n D.segs)
/-- Definitional unfolding of `zelevinskyDecompWD`. -/
theorem zelevinskyDecompWD_def {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    zelevinskyDecompWD D =
      reindexWD (finCongr D.totalRank_eq) (zelevinskyListWD D.q D.one_lt_q n D.segs) := rfl
private lemma trace_zelevinskyListWD_frob_pow (q : ℝ) (hq : 1 < q) (n : ℕ)
    (segs : List HarrisTaylorBridge.ZelevinskyBlock) (r : ℕ) :
    ((zelevinskyListWD q hq n segs).Φ ^ r).trace =
      HarrisTaylorBridge.semisimplifiedTrace q n segs r := by
  induction segs with
  | nil =>
    rw [HarrisTaylorBridge.semisimplifiedTrace_nil, Matrix.trace]
    exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
  | cons b tail ih =>
    change ((WeilDeligneMonodromy.directSumWD
        (zelevinskyBlockWD q hq n b) (zelevinskyListWD q hq n tail)).Φ ^ r).trace =
      HarrisTaylorBridge.semisimplifiedTrace q n (b :: tail) r
    rw [WeilDeligneMonodromy.directSumWD_trace_frob_pow,
      (zelevinskyBlockWD_comm_nilpotency_and_trace q hq n b r).2.2.2.2, ih,
      HarrisTaylorBridge.semisimplifiedTrace_cons]
private lemma blockDiagFin_eq_zero_iff {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₂) (Fin n₂) ℂ) :
    WeilDeligneMonodromy.blockDiagFin A B = 0 ↔ A = 0 ∧ B = 0 := by
  rw [WeilDeligneMonodromy.blockDiagFin_def]
  constructor
  · intro h0
    refine ⟨Matrix.ext fun i₁ j₁ ↦ ?_, Matrix.ext fun i₂ j₂ ↦ ?_⟩
    · have h := congr_fun (congr_fun h0 (finSumFinEquiv (Sum.inl i₁)))
        (finSumFinEquiv (Sum.inl j₁))
      simpa [Matrix.reindex_apply] using h
    · have h := congr_fun (congr_fun h0 (finSumFinEquiv (Sum.inr i₂)))
        (finSumFinEquiv (Sum.inr j₂))
      simpa [Matrix.reindex_apply] using h
  · rintro ⟨rfl, rfl⟩
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
    rcases finSumFinEquiv.symm i with i₁ | i₂
    · rcases finSumFinEquiv.symm j with j₁ | j₂
      · rfl
      · rfl
    · rcases finSumFinEquiv.symm j with j₁ | j₂
      · rfl
      · rfl
private lemma zelevinskyListWD_monodromy_eq_zero_iff (q : ℝ) (hq : 1 < q) (n : ℕ)
    (segs : List HarrisTaylorBridge.ZelevinskyBlock) :
    (zelevinskyListWD q hq n segs).N = 0 ↔ ∀ b ∈ segs, b.len = 1 := by
  induction segs with
  | nil =>
    exact ⟨fun _ _ hb ↦ False.elim (List.not_mem_nil hb), fun _ ↦ rfl⟩
  | cons b tail ih =>
    change (WeilDeligneMonodromy.directSumWD
        (zelevinskyBlockWD q hq n b) (zelevinskyListWD q hq n tail)).N = 0 ↔
      ∀ u ∈ b :: tail, u.len = 1
    rw [WeilDeligneMonodromy.directSumWD_monodromy, blockDiagFin_eq_zero_iff, ih,
      List.forall_mem_cons]
    refine and_congr_left' ?_
    rw [zelevinskyBlockWD_monodromy_eq_monodromyMatrix,
      HarrisTaylorBridge.monodromyMatrix_eq_zero_iff b.len_pos]
/-- Multi-segment Weil–Deligne trace, unramified shattering invariance, and unramified criterion: on
`zelevinskyDecompWD D`, $\mathrm{Tr}(\Phi_D^r)$ equals `HarrisTaylorBridge.semisimplifiedTrace` (and
agrees with `shatterDecomposition`), while $N_D = 0$ holds iff every block has length $1$
(equivalently $\deg P_{\ker N}(T) = n$). -/
theorem zelevinskyDecompWD_trace_and_unramified_iff {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) (r : ℕ) :
    ((zelevinskyDecompWD D).Φ ^ r).trace = HarrisTaylorBridge.semisimplifiedTrace D.q n D.segs r ∧
      HarrisTaylorBridge.semisimplifiedTrace D.q n
          (HarrisTaylorBridge.shatterDecomposition D.q D.q_pos D.segs) r =
        ((zelevinskyDecompWD D).Φ ^ r).trace ∧
      ((zelevinskyDecompWD D).N = 0 ↔ ∀ b ∈ D.segs, b.len = 1) ∧
      ((zelevinskyDecompWD D).N = 0 ↔
        (HarrisTaylorBridge.invEulerKerNPoly D.q n D.segs).degree = (n : WithBot ℕ)) := by
  let e := finCongr D.totalRank_eq
  have hpow : ∀ k : ℕ, ((zelevinskyDecompWD D).Φ ^ k) =
      Matrix.reindex e e ((zelevinskyListWD D.q D.one_lt_q n D.segs).Φ ^ k) := by
    intro k
    rw [zelevinskyDecompWD_def, (reindexWD_def e _).1]
    induction k with
    | zero => simp only [pow_zero, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv _ _ _ e.symm, ← pow_succ]
  have htr : ((zelevinskyDecompWD D).Φ ^ r).trace =
      HarrisTaylorBridge.semisimplifiedTrace D.q n D.segs r := by
    rw [hpow r, ← trace_zelevinskyListWD_frob_pow D.q D.one_lt_q n D.segs r]
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun i ↦ ((zelevinskyListWD D.q D.one_lt_q n D.segs).Φ ^ r) i i)
  have hshat : HarrisTaylorBridge.semisimplifiedTrace D.q n
      (HarrisTaylorBridge.shatterDecomposition D.q D.q_pos D.segs) r =
        ((zelevinskyDecompWD D).Φ ^ r).trace :=
    (HarrisTaylorBridge.semisimplifiedTrace_shatterDecomposition D.q_pos n D.segs r).trans htr.symm
  have hN : (zelevinskyDecompWD D).N = 0 ↔ ∀ b ∈ D.segs, b.len = 1 := by
    rw [zelevinskyDecompWD_def, (reindexWD_def e _).2,
      ← zelevinskyListWD_monodromy_eq_zero_iff D.q D.one_lt_q n D.segs]
    constructor
    · intro h0
      ext i j
      have hij := congr_fun (congr_fun h0 (e i)) (e j)
      simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.zero_apply] using hij
    · intro h0
      rw [h0]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
  refine ⟨htr, hshat, hN, hN.trans ?_⟩
  exact (HarrisTaylorBridge.degree_invEulerKerNPoly_eq_rank_iff D.q_pos D.totalRank_eq).symm
/-- Closed Newton–Igusa stratum filtration over $\mathbb{C}$ attached to a monodromy block partition
`P`, Frobenius power `r`, and eigenvalue tuple `β : Fin n → ℂ`. -/
def monodromyIgusaFiltration {n : ℕ} (P : IgusaFiberTrace.MonodromyBlockDecomposition n)
    (r : ℕ) (β : Fin n → ℂ) : IgusaFiberTrace.NewtonStratumFiltration ℂ n :=
  IgusaFiberTrace.filtrationOfOpenTraces n
    (fun h ↦ IgusaFiberTrace.intraBlockStratumTrace P h r β)
/-- Definitional unfolding of `monodromyIgusaFiltration`. -/
theorem monodromyIgusaFiltration_def {n : ℕ} (P : IgusaFiberTrace.MonodromyBlockDecomposition n)
    (r : ℕ) (β : Fin n → ℂ) :
    monodromyIgusaFiltration P r β = IgusaFiberTrace.filtrationOfOpenTraces n
        (fun h ↦ IgusaFiberTrace.intraBlockStratumTrace P h r β) := rfl
/-- Closed height-$a$ trace of `monodromyIgusaFiltration`. -/
@[simp] theorem monodromyIgusaFiltration_closedTrace {n : ℕ}
    (P : IgusaFiberTrace.MonodromyBlockDecomposition n) (r : ℕ) (β : Fin n → ℂ) (a : ℕ) :
    (monodromyIgusaFiltration P r β).closedTrace a =
      ∑ h ∈ Finset.Icc a n, IgusaFiberTrace.intraBlockStratumTrace P h r β := rfl
/-- Open height-$h$ stratum trace of `monodromyIgusaFiltration` for $h \le n$. -/
@[simp] theorem openStratumTrace_monodromyIgusaFiltration {n : ℕ}
    (P : IgusaFiberTrace.MonodromyBlockDecomposition n) (r : ℕ) (β : Fin n → ℂ) {h : ℕ}
    (hh : h ≤ n) :
    IgusaFiberTrace.openStratumTrace (monodromyIgusaFiltration P r β) h =
      IgusaFiberTrace.intraBlockStratumTrace P h r β := by
  rw [monodromyIgusaFiltration_def, IgusaFiberTrace.openStratumTrace_filtrationOfOpenTraces _ _ hh]
/-- Kottwitz–Harris–Taylor–Caraiani Igusa stratum-cutoff and special-fiber excision law: if every
monodromy block in `P` has cardinality $\le M$, then all strata of height $h > M$ ($h \ge 1$) carry
zero intra-block and closed Newton traces, and the special-fiber trace truncates to heights $1 \le h
\le \min(M, n)$. -/
theorem monodromyIgusaFiltration_cutoff_and_excision {n M : ℕ}
    (P : IgusaFiberTrace.MonodromyBlockDecomposition n)
    (hM : ∀ B ∈ P.blocks, B.card ≤ M) (r : ℕ) (β : Fin n → ℂ) :
    (∀ s : IgusaFiberTrace.IgusaStratumIndex n, IgusaFiberTrace.isKottwitzAdmissibleSlope
          (IgusaFiberTrace.igusaSlopeTuple n s.height)) ∧
      (∀ h : ℕ, 1 ≤ h → M < h → IgusaFiberTrace.intraBlockStratumTrace P h r β = 0) ∧
      (∀ h : ℕ, 1 ≤ h → M < h → (monodromyIgusaFiltration P r β).closedTrace h = 0) ∧
      IgusaFiberTrace.specialFiberTrace (monodromyIgusaFiltration P r β) =
        ∑ h ∈ Finset.Icc 1 (min M n), IgusaFiberTrace.intraBlockStratumTrace P h r β := by
  have hcut : ∀ h : ℕ, 1 ≤ h → M < h →
      IgusaFiberTrace.intraBlockStratumTrace P h r β = 0 := fun h hh1 hgt ↦
    IgusaFiberTrace.intraBlockStratumTrace_eq_zero_of_forall_card_lt P hh1
      (fun B hB ↦ lt_of_le_of_lt (hM B hB) hgt) r β
  have hclosed : ∀ h : ℕ, 1 ≤ h → M < h →
      (monodromyIgusaFiltration P r β).closedTrace h = 0 := fun h hh1 hgt ↦ by
    rw [monodromyIgusaFiltration_closedTrace]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_ge : h ≤ k := (Finset.mem_Icc.mp hk).1
    exact hcut k (le_trans hh1 hk_ge) (lt_of_lt_of_le hgt hk_ge)
  refine ⟨fun s ↦ IgusaFiberTrace.isKottwitzAdmissibleSlope_igusaSlopeTuple
    s.one_le_height s.height_le_rank, hcut, hclosed, ?_⟩
  rw [monodromyIgusaFiltration_def, IgusaFiberTrace.specialFiberTrace_filtrationOfOpenTraces]
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (min M n) ∪ Finset.Icc (min M n + 1) n := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (min M n)) (Finset.Icc (min M n + 1) n) := by
    rw [Finset.disjoint_left]
    intro h hh1 hh2
    have h1 := Finset.mem_Icc.mp hh1
    have h2 := Finset.mem_Icc.mp hh2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ h ∈ Finset.Icc (min M n + 1) n,
      IgusaFiberTrace.intraBlockStratumTrace P h r β = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    rcases Finset.mem_Icc.mp hh with ⟨hlo, hhi⟩
    have hM_lt : M < h := by omega
    exact hcut h (by omega) hM_lt
  rw [htail, add_zero]
/-- Canonical list of $n$ length-$1$ unramified Bernstein–Zelevinsky blocks $[(1, \alpha_0), \dots,
(1, \alpha_{n-1})]$ attached to an unramified Satake datum `S`. -/
def unramifiedSatakeBlocks {n : ℕ} (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    List HarrisTaylorBridge.ZelevinskyBlock :=
  List.ofFn (fun i : Fin n ↦ HarrisTaylorBridge.unramifiedBlock (S.α i) (S.ne_zero i))
/-- Definitional unfolding of `unramifiedSatakeBlocks`. -/
theorem unramifiedSatakeBlocks_def {n : ℕ} (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    unramifiedSatakeBlocks S =
      List.ofFn (fun i : Fin n ↦ HarrisTaylorBridge.unramifiedBlock (S.α i) (S.ne_zero i)) := rfl
/-- Total rank of `unramifiedSatakeBlocks S` equals $n$. -/
@[simp] theorem totalRank_unramifiedSatakeBlocks {n : ℕ}
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    HarrisTaylorBridge.totalRank (unramifiedSatakeBlocks S) = n := by
  rw [HarrisTaylorBridge.totalRank_def, unramifiedSatakeBlocks_def, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, HarrisTaylorBridge.unramifiedBlock_len, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
/-- Unramified shattering, principal-series Igusa special-fiber trace, matrix Weil–Deligne trace,
and full degree-$n$ Euler-factor compatibility for `unramifiedSatakeBlocks S` ($q > 0$). -/
theorem unramifiedSatakeBlocks_igusa_euler_compatibility {n : ℕ} (q : ℝ) (hq : 0 < q)
    (S : SatakeReciprocity.UnramifiedSatakeRoot n) (r : ℕ) (s : ℂ) :
    IgusaFiberTrace.specialFiberTrace
        (monodromyIgusaFiltration (IgusaFiberTrace.principalSeriesBlocks n) r
          (SatakeReciprocity.htFrobeniusEigenvalues q S.α)) =
        SatakeReciprocity.powerSumTrace r
          (SatakeReciprocity.htFrobeniusEigenvalues q S.α) ∧
      SatakeReciprocity.powerSumTrace r
          (SatakeReciprocity.htFrobeniusEigenvalues q S.α) =
        ((htUnramifiedWD q hq S).Φ ^ r).trace ∧
      HarrisTaylorBridge.semisimplifiedTrace q n (unramifiedSatakeBlocks S) r =
        SatakeReciprocity.powerSumTrace r
          (SatakeReciprocity.htFrobeniusEigenvalues q S.α) ∧
      HarrisTaylorBridge.invEulerKerN q n (unramifiedSatakeBlocks S) s =
        SatakeReciprocity.invEulerFactor S.α q (s - ((n : ℂ) - 1) / 2) ∧
      (HarrisTaylorBridge.invEulerKerNPoly q n (unramifiedSatakeBlocks S)).degree =
        (n : WithBot ℕ) := by
  have hker_eq : ∀ i : Fin n, HarrisTaylorBridge.kerNEigenvalue q n
          (HarrisTaylorBridge.unramifiedBlock (S.α i) (S.ne_zero i)) =
        SatakeReciprocity.htFrobeniusEigenvalues q S.α i := fun i ↦ by
    rw [HarrisTaylorBridge.kerNEigenvalue_def, HarrisTaylorBridge.unramifiedBlock_len,
      HarrisTaylorBridge.unramifiedBlock_γ, Nat.cast_one,
      SatakeReciprocity.htFrobeniusEigenvalues_apply]
  refine ⟨?_, (trace_frob_pow_htUnramifiedWD q hq S r).symm, ?_, ?_, ?_⟩
  · rw [monodromyIgusaFiltration_def, IgusaFiberTrace.specialFiberTrace_filtrationOfOpenTraces,
      IgusaFiberTrace.sum_principalSeriesBlocks_trace_eq_satakePowerSum,
      IgusaFiberTrace.satakePowerSum_def, SatakeReciprocity.powerSumTrace_def]
  · rw [HarrisTaylorBridge.semisimplifiedTrace_def, unramifiedSatakeBlocks_def, List.map_ofFn,
      List.sum_ofFn, SatakeReciprocity.powerSumTrace_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let u := HarrisTaylorBridge.unramifiedBlock (S.α i) (S.ne_zero i)
    change HarrisTaylorBridge.segmentTrace q n u r = _
    rw [HarrisTaylorBridge.segmentTrace_def]
    have heig := HarrisTaylorBridge.arithEigenvalue_zero_eq_kerNEigenvalue q n u
    have hsum1 : (∑ j : Fin u.len, (HarrisTaylorBridge.arithEigenvalue q n u j) ^ r) =
        (HarrisTaylorBridge.arithEigenvalue q n u ⟨0, u.len_pos⟩) ^ r := by
      change (∑ j : Fin 1, (HarrisTaylorBridge.arithEigenvalue q n u j) ^ r) = _
      exact Fin.sum_univ_one _
    rw [hsum1, heig, hker_eq i]
  · rw [HarrisTaylorBridge.invEulerKerN_def, unramifiedSatakeBlocks_def, List.map_ofFn,
      List.prod_ofFn, ← SatakeReciprocity.invEulerFactor_htFrobeniusEigenvalues q hq S.α s,
      SatakeReciprocity.invEulerFactor_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply]
    rw [hker_eq i]
  · rw [HarrisTaylorBridge.degree_invEulerKerNPoly hq n (unramifiedSatakeBlocks S),
      unramifiedSatakeBlocks_def, List.length_ofFn]

/-! ### 4. Classical Split-Place Fibers and Hypothesis-Sharpness Counterexamples -/
/-- Unified rank-$n$ split-place Igusa special fiber assembling an unramified Satake datum at $w$,
a ramified Bernstein–Zelevinsky decomposition at residue cardinality $q > 1$, a Newton–Igusa
monodromy block partition of $\mathrm{Fin}\, n$, and an integral closed Newton filtration. -/
@[ext]
structure SplitPlaceIgusaFiber (n : ℕ) where
  /-- Common residue field cardinality $q > 1$. -/
  q : ℝ
  /-- Residue cardinality strictly exceeds $1$. -/
  one_lt_q : 1 < q
  /-- Unramified Satake datum at a split place $w$. -/
  satakeW : SatakeReciprocity.UnramifiedSatakeRoot n
  /-- Rank-$n$ Bernstein–Zelevinsky multi-segment decomposition. -/
  ramifiedDecomp : HarrisTaylorBridge.ZelevinskyDecomposition n
  /-- Shared residue cardinality witness between `ramifiedDecomp` and `q`. -/
  q_eq : ramifiedDecomp.q = q
  /-- Monodromy block partition of $\mathrm{Fin}\, n$ on the Newton–Igusa tower. -/
  monodromyBlocks : IgusaFiberTrace.MonodromyBlockDecomposition n
  /-- Integral closed Newton stratum filtration on the modulo-$p$ special fiber. -/
  filtration : IgusaFiberTrace.NewtonStratumFiltration ℤ n
/-- Strict positivity $q > 0$ for any `SplitPlaceIgusaFiber`. -/
theorem SplitPlaceIgusaFiber.q_pos {n : ℕ} (B : SplitPlaceIgusaFiber n) : 0 < B.q :=
  lt_trans zero_lt_one B.one_lt_q
/-- Temperedness predicate on `SplitPlaceIgusaFiber n`: both `satakeW` and `ramifiedDecomp` have
unit-circle base parameters. -/
def IsTemperedSplitFiber {n : ℕ} (B : SplitPlaceIgusaFiber n) : Prop :=
  SatakeReciprocity.IsRamanujanTempered B.satakeW.α ∧
    HarrisTaylorBridge.isTemperedDecomposition B.ramifiedDecomp.segs
/-- Definitional unfolding of `IsTemperedSplitFiber`. -/
theorem isTemperedSplitFiber_def {n : ℕ} (B : SplitPlaceIgusaFiber n) : IsTemperedSplitFiber B =
      (SatakeReciprocity.IsRamanujanTempered B.satakeW.α ∧
        HarrisTaylorBridge.isTemperedDecomposition B.ramifiedDecomp.segs) := rfl
/-- Monodromy block height-bound predicate $|S| \le M$ on `SplitPlaceIgusaFiber n`. -/
def IsHeightBoundedIgusaFiber {n : ℕ} (M : ℕ) (B : SplitPlaceIgusaFiber n) : Prop :=
  ∀ S ∈ B.monodromyBlocks.blocks, S.card ≤ M
/-- Definitional unfolding of `IsHeightBoundedIgusaFiber`. -/
theorem isHeightBoundedIgusaFiber_def {n : ℕ} (M : ℕ) (B : SplitPlaceIgusaFiber n) :
    IsHeightBoundedIgusaFiber M B = (∀ S ∈ B.monodromyBlocks.blocks, S.card ≤ M) := rfl
/-- On any tempered `SplitPlaceIgusaFiber n`, the unramified Frobenius eigenvalues are Weil-pure of
weight $n - 1$, `ramifiedDecomp` satisfies Caraiani's monodromy-weight purity, and both local Euler
factors are nonzero throughout $\mathrm{Re}(s) > (n - 1)/2$. -/
theorem splitFiber_tempered_purity_and_nonvanishing {n : ℕ} (B : SplitPlaceIgusaFiber n)
    (hTemp : IsTemperedSplitFiber B) :
    SatakeReciprocity.IsWeilPureOfWeight B.q ((n : ℝ) - 1)
        (SatakeReciprocity.htFrobeniusEigenvalues B.q B.satakeW.α) ∧
      HarrisTaylorBridge.monodromyWeightPure B.q n B.ramifiedDecomp.segs ∧
      (∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re →
        ((1 : Matrix (Fin n) (Fin n) ℂ) -
            ((B.q : ℂ) ^ (-s)) • (htUnramifiedWD B.q B.q_pos B.satakeW).Φ).det ≠ 0) ∧
      (∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re →
        HarrisTaylorBridge.invEulerKerN B.q n B.ramifiedDecomp.segs s ≠ 0) := by
  rcases (isTemperedSplitFiber_def B ▸ hTemp) with ⟨ht_unr, ht_ram⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (SatakeReciprocity.isWeilPureOfWeight_htFrobeniusEigenvalues_iff
      B.q B.q_pos B.satakeW.α).mpr ht_unr
  · exact (HarrisTaylorBridge.monodromyWeightPure_iff_tempered B.one_lt_q n
      B.ramifiedDecomp.segs).mpr ht_ram
  · intro s hs
    rw [det_one_sub_cpow_frob_htUnramifiedWD B.q B.q_pos B.satakeW s,
      ← SatakeReciprocity.invEulerFactor_htFrobeniusEigenvalues B.q B.q_pos B.satakeW.α s]
    exact SatakeReciprocity.invEulerFactor_ht_ne_zero_of_re_gt B.q B.one_lt_q ht_unr hs
  · intro s hs
    exact HarrisTaylorBridge.invEulerKerN_ne_zero_of_tempered B.one_lt_q ht_ram hs
/-- First concrete unconditional producer for `SplitPlaceIgusaFiber`: rank-$2$ unitary split fiber
at $q = 2$. -/
def unitaryRank2SplitFiber : SplitPlaceIgusaFiber 2 where
  q := 2
  one_lt_q := by norm_num
  satakeW := SatakeReciprocity.unitaryGL2Satake
  ramifiedDecomp := HarrisTaylorBridge.tateSteinbergDecomp 2 (by norm_num)
  q_eq := rfl
  monodromyBlocks := IgusaFiberTrace.steinbergBlocks (by decide : 1 ≤ 2)
  filtration := IgusaFiberTrace.unitaryRankTwoFiltration
/-- Definitional characterization of `unitaryRank2SplitFiber`. -/
theorem unitaryRank2SplitFiber_def : unitaryRank2SplitFiber.q = 2 ∧
      unitaryRank2SplitFiber.satakeW = SatakeReciprocity.unitaryGL2Satake ∧
      unitaryRank2SplitFiber.filtration = IgusaFiberTrace.unitaryRankTwoFiltration :=
  ⟨rfl, rfl, rfl⟩
/-- Residue cardinality of `unitaryRank2SplitFiber` is $2$. -/
@[simp] theorem unitaryRank2SplitFiber_q : unitaryRank2SplitFiber.q = 2 := rfl
/-- Nonvanishing of `SatakeReciprocity.cubeRootOmega`. -/
theorem cubeRootOmega_ne_zero : SatakeReciprocity.cubeRootOmega ≠ 0 := by
  intro hz
  have hn := SatakeReciprocity.norm_cubeRootOmega
  rw [hz, norm_zero] at hn
  norm_num at hn
/-- Second concrete unconditional producer for `SplitPlaceIgusaFiber`: rank-$3$ Picard unitary
split fiber at $q = 3$. -/
noncomputable def picardRank3SplitFiber : SplitPlaceIgusaFiber 3 where
  q := 3
  one_lt_q := by norm_num
  satakeW := SatakeReciprocity.cyclotomicGL3Satake
  ramifiedDecomp := HarrisTaylorBridge.mixedRank3Decomp 3 (by norm_num) 1
      SatakeReciprocity.cubeRootOmega one_ne_zero cubeRootOmega_ne_zero
  q_eq := rfl
  monodromyBlocks := IgusaFiberTrace.picardSubregularBlocks
  filtration := IgusaFiberTrace.picardNonzeroIntermediateFiltration
/-- Definitional characterization of `picardRank3SplitFiber`. -/
theorem picardRank3SplitFiber_def : picardRank3SplitFiber.q = 3 ∧
      picardRank3SplitFiber.satakeW = SatakeReciprocity.cyclotomicGL3Satake ∧
      picardRank3SplitFiber.monodromyBlocks = IgusaFiberTrace.picardSubregularBlocks ∧
      picardRank3SplitFiber.filtration = IgusaFiberTrace.picardNonzeroIntermediateFiltration :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Residue cardinality of `picardRank3SplitFiber` is $3$. -/
@[simp] theorem picardRank3SplitFiber_q : picardRank3SplitFiber.q = 3 := rfl
/-- First concrete producer for `IsTemperedSplitFiber` (`unitaryRank2SplitFiber`). -/
theorem isTemperedSplitFiber_unitaryRank2 : IsTemperedSplitFiber unitaryRank2SplitFiber := by
  rw [isTemperedSplitFiber_def]
  refine ⟨SatakeReciprocity.isRamanujanTempered_unitaryGL2Satake, ?_⟩
  change HarrisTaylorBridge.isTemperedDecomposition HarrisTaylorBridge.tateSteinbergGL2
  rw [HarrisTaylorBridge.tateSteinbergGL2_def, HarrisTaylorBridge.isTemperedDecomposition_cons,
    HarrisTaylorBridge.steinbergBlock_γ, norm_one]
  exact ⟨rfl, HarrisTaylorBridge.isTemperedDecomposition_nil⟩
/-- Second concrete producer for `IsTemperedSplitFiber` (`picardRank3SplitFiber`). -/
theorem isTemperedSplitFiber_picardRank3 : IsTemperedSplitFiber picardRank3SplitFiber := by
  rw [isTemperedSplitFiber_def]
  refine ⟨SatakeReciprocity.isRamanujanTempered_cyclotomicGL3Satake, ?_⟩
  change HarrisTaylorBridge.isTemperedDecomposition
    (HarrisTaylorBridge.mixedRank3Blocks 1
      SatakeReciprocity.cubeRootOmega one_ne_zero cubeRootOmega_ne_zero)
  rw [HarrisTaylorBridge.mixedRank3Blocks_def, HarrisTaylorBridge.isTemperedDecomposition_cons,
    HarrisTaylorBridge.isTemperedDecomposition_cons,
    HarrisTaylorBridge.steinbergBlock_γ, HarrisTaylorBridge.unramifiedBlock_γ, norm_one]
  exact ⟨rfl, SatakeReciprocity.norm_cubeRootOmega, HarrisTaylorBridge.isTemperedDecomposition_nil⟩
/-- First concrete producer for `IsHeightBoundedIgusaFiber` ($M = 2$ on `unitaryRank2SplitFiber`).
-/
theorem isHeightBoundedIgusaFiber_unitaryRank2 :
    IsHeightBoundedIgusaFiber 2 unitaryRank2SplitFiber := by
  rw [isHeightBoundedIgusaFiber_def]
  intro S hS
  change S ∈ (IgusaFiberTrace.steinbergBlocks (by decide : 1 ≤ 2)).blocks at hS
  rw [IgusaFiberTrace.steinbergBlocks_def, Finset.mem_singleton] at hS
  rw [hS, Finset.card_fin]
/-- Second concrete producer for `IsHeightBoundedIgusaFiber` ($M = 2$ on `picardRank3SplitFiber`).
-/
theorem isHeightBoundedIgusaFiber_picardRank3 :
    IsHeightBoundedIgusaFiber 2 picardRank3SplitFiber := by
  rw [isHeightBoundedIgusaFiber_def, picardRank3SplitFiber_def.2.2.1,
    IgusaFiberTrace.picardSubregularBlocks_def]
  intro S hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl
  · decide
  · decide
/-- Concrete non-tempered rank-$2$ fiber witness at $q = 3$ with Satake parameters $(2, 3)$. -/
def nonTemperedRank2SplitFiber : SplitPlaceIgusaFiber 2 where
  q := 3
  one_lt_q := by norm_num
  satakeW :=
    { α := ![2, 3]
      ne_zero := fun i ↦ by
        fin_cases i
        · norm_num
        · norm_num }
  ramifiedDecomp := HarrisTaylorBridge.tateSteinbergDecomp 3 (by norm_num)
  q_eq := rfl
  monodromyBlocks := IgusaFiberTrace.principalSeriesBlocks 2
  filtration := IgusaFiberTrace.unitaryRankTwoFiltration
/-- Definitional characterization of `nonTemperedRank2SplitFiber`. -/
theorem nonTemperedRank2SplitFiber_def :
    nonTemperedRank2SplitFiber.q = 3 ∧ nonTemperedRank2SplitFiber.satakeW.α 0 = 2 := ⟨rfl, rfl⟩
/-- Non-triviality witness: `nonTemperedRank2SplitFiber` fails `IsTemperedSplitFiber`, and
`picardRank3SplitFiber` fails $1$-height-boundedness. -/
theorem not_isTempered_and_not_one_height_bounded :
    ¬ IsTemperedSplitFiber nonTemperedRank2SplitFiber ∧
      ¬ IsHeightBoundedIgusaFiber 1 picardRank3SplitFiber := by
  refine ⟨fun hT ↦ ?_, fun hH ↦ ?_⟩
  · rw [isTemperedSplitFiber_def, SatakeReciprocity.IsRamanujanTempered_def] at hT
    have h0 := hT.1 0
    rw [nonTemperedRank2SplitFiber_def.2] at h0
    norm_num at h0
  · rw [isHeightBoundedIgusaFiber_def, picardRank3SplitFiber_def.2.2.1,
      IgusaFiberTrace.picardSubregularBlocks_def] at hH
    have h01 : ({0, 1} : Finset (Fin 3)).card ≤ 1 := hH {0, 1} (by simp)
    revert h01
    decide
/-- Combined unconditional witness verification for the rank-$2$ unitary ($q = 2$) and rank-$3$
Picard ($q = 3$) split-place fibers. -/
theorem unitaryRank2_and_picardRank3_witnesses : IsTemperedSplitFiber unitaryRank2SplitFiber ∧
      IsHeightBoundedIgusaFiber 2 unitaryRank2SplitFiber ∧
      (htUnramifiedWD 2 (by norm_num) unitaryRank2SplitFiber.satakeW).Φ.det *
          (htUnramifiedWD 2 (by norm_num)
            (contragredientSatakeData unitaryRank2SplitFiber.satakeW)).Φ.det = 4 ∧
      IgusaFiberTrace.specialFiberTrace unitaryRank2SplitFiber.filtration = 3 ∧
      IsTemperedSplitFiber picardRank3SplitFiber ∧
      IsHeightBoundedIgusaFiber 2 picardRank3SplitFiber ∧
      (∀ r : ℕ, ∀ β : Fin 3 → ℂ,
        IgusaFiberTrace.intraBlockStratumTrace picardRank3SplitFiber.monodromyBlocks 3 r β =
          0) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hdet2 := (htPolarizedFrobenius 2 htwo
    unitaryRank2SplitFiber.satakeW).det_phiW_mul_det_phiWBar
  rw [htPolarizedFrobenius_phiW, htPolarizedFrobenius_phiWBar,
    (htPolarizedFrobenius_def 2 htwo unitaryRank2SplitFiber.satakeW).2.2.2] at hdet2
  have hpow4 : (((2 : ℝ) : ℂ) ^ (2 * (2 - 1))) = 4 := by norm_num
  rw [hpow4] at hdet2
  have hspec2 : IgusaFiberTrace.specialFiberTrace unitaryRank2SplitFiber.filtration = 3 := by
    rw [unitaryRank2SplitFiber_def.2.2, IgusaFiberTrace.unitaryRankTwoFiltration_def,
      IgusaFiberTrace.specialFiberTrace_filtrationOfOpenTraces]
    decide
  refine ⟨isTemperedSplitFiber_unitaryRank2, isHeightBoundedIgusaFiber_unitaryRank2, hdet2,
    hspec2, isTemperedSplitFiber_picardRank3, isHeightBoundedIgusaFiber_picardRank3, ?_⟩
  intro r β
  rw [picardRank3SplitFiber_def.2.2.1]
  exact (IgusaFiberTrace.picardSubregularBlocks_trace_summary r β).2.2.1
/-- **Sharpness Theorem 1 (Necessity of the $(1 - n)/2$ Harris–Taylor Shift)**: For $n \ge 2$ and $q
> 1$, omitting $q^{(n-1)/2}$ breaks polarized `(w, w̄)` Frobenius reciprocity, the unshifted $q^n$
exponent fails, and on `trivialSatakeData n` at $s = (n - 1)/2$ the untwisted Euler factor disagrees
with $\det(I_n - q^{-s} \Phi)$. -/
theorem not_polarized_or_critical_euler_without_ht_shift {n : ℕ} (hn : 2 ≤ n) (q : ℝ)
    (hq : 1 < q) (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    ¬ SplitPrimeDescent.IsPolarizedFrobenius q S.α (contragredientSatakeData S).α ∧ ¬ (∀ i : Fin n,
          SatakeReciprocity.htFrobeniusEigenvalues q (contragredientSatakeData S).α i =
            (q : ℂ) ^ n * (SatakeReciprocity.htFrobeniusEigenvalues q S.α i)⁻¹) ∧
      SatakeReciprocity.invEulerFactor (SatakeReciprocity.trivialSatakeData n).α q
          (((n : ℂ) - 1) / 2) ≠
        ((1 : Matrix (Fin n) (Fin n) ℂ) -
          ((q : ℂ) ^ (-(((n : ℂ) - 1) / 2))) •
            (htUnramifiedWD q (lt_trans zero_lt_one hq)
              (SatakeReciprocity.trivialSatakeData n)).Φ).det := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  refine ⟨fun hpol ↦ ?_, ?_, ?_⟩
  · let i₀ : Fin n := ⟨0, by omega⟩
    have hmul := hpol.mul_eq_pow i₀
    rw [contragredientSatakeData_α, SatakeReciprocity.contragredientSatake_apply,
      mul_inv_cancel₀ (S.ne_zero i₀), ← Complex.ofReal_pow] at hmul
    have hreal : (1 : ℝ) = q ^ (n - 1) := Complex.ofReal_injective hmul
    have hgt : (1 : ℝ) < q ^ (n - 1) := one_lt_pow₀ hq (by omega)
    linarith
  · rw [htFrobeniusEigenvalues_eq_harrisTaylorTwist, htFrobeniusEigenvalues_eq_harrisTaylorTwist]
    exact SplitPrimeDescent.harrisTaylor_not_unshifted_exponent (by omega) hq
      (isConjugateDualSatake_contragredientSatakeData S)
  · rw [det_one_sub_cpow_frob_htUnramifiedWD q hqpos (SatakeReciprocity.trivialSatakeData n)
      (((n : ℂ) - 1) / 2),
      ← SatakeReciprocity.invEulerFactor_htFrobeniusEigenvalues q hqpos
        (SatakeReciprocity.trivialSatakeData n).α (((n : ℂ) - 1) / 2)]
    exact (SatakeReciprocity.untwisted_counterexample_on_trivialSatake q hq hn).2.2
/-- Unramified Satake datum $(q^{-1/2}, q^{1/2}) \in (\mathbb{C}^\times)^2$ matching the Frobenius
semisimplification of the Tate-curve Steinberg block $(2, 1)$. -/
noncomputable def tateShatteredSatakeData (q : ℝ) (hq : 1 < q) :
    SatakeReciprocity.UnramifiedSatakeRoot 2 where
  α := ![((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)]
  ne_zero i := by
    have hqpos : 0 < q := lt_trans zero_lt_one hq
    fin_cases i
    · exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hqpos _).ne'
    · exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hqpos _).ne'
/-- Definitional entries of `tateShatteredSatakeData`. -/
theorem tateShatteredSatakeData_def (q : ℝ) (hq : 1 < q) :
    (tateShatteredSatakeData q hq).α 0 = ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ∧
      (tateShatteredSatakeData q hq).α 1 = ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) := ⟨rfl, rfl⟩
/-- **Sharpness Theorem 2 (Monodromy Non-Isomorphism & Omitted Intermediate Igusa Stratum)**: For $q
> 1$, `htUnramifiedWD` on `tateShatteredSatakeData q hq` and `zelevinskyBlockWD` on $(2, 1)$ share
the Frobenius matrix $\mathrm{diag}(1, q)$ and all traces yet are not Weil–Deligne isomorphic; and
in Picard rank $3$, omitting the $h = 2$ Igusa stratum breaks excision. -/
theorem not_isIsomorphic_tateSteinberg_and_omitted_igusa_ne (q : ℝ) (hq : 1 < q) :
    let hqpos : 0 < q := lt_trans zero_lt_one hq
    let bSt := HarrisTaylorBridge.steinbergBlock 1 one_ne_zero
    (htUnramifiedWD q hqpos (tateShatteredSatakeData q hq)).Φ = (zelevinskyBlockWD q hq 2 bSt).Φ ∧
      (∀ r : ℕ, ((htUnramifiedWD q hqpos (tateShatteredSatakeData q hq)).Φ ^ r).trace =
          ((zelevinskyBlockWD q hq 2 bSt).Φ ^ r).trace) ∧
      ¬ WeilDeligneMonodromy.IsIsomorphic
          (htUnramifiedWD q hqpos (tateShatteredSatakeData q hq))
          (zelevinskyBlockWD q hq 2 bSt) ∧
      ¬ (IgusaFiberTrace.openStratumTrace picardRank3SplitFiber.filtration 1 +
            IgusaFiberTrace.openStratumTrace picardRank3SplitFiber.filtration 3 =
          IgusaFiberTrace.specialFiberTrace picardRank3SplitFiber.filtration) := by
  intro hqpos bSt
  have hker : HarrisTaylorBridge.kerNEigenvalue q 2 bSt = 1 := by
    dsimp only [bSt]
    rw [HarrisTaylorBridge.kerNEigenvalue_def, HarrisTaylorBridge.steinbergBlock_len,
      HarrisTaylorBridge.steinbergBlock_γ]
    norm_num
  have hfrob : (htUnramifiedWD q hqpos (tateShatteredSatakeData q hq)).Φ =
        (zelevinskyBlockWD q hq 2 bSt).Φ := by
    rw [htUnramifiedWD_frob, (zelevinskyBlockWD_def q hq 2 bSt).1,
      WeilDeligneMonodromy.steinbergFrob_def, hker]
    refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
    rw [SatakeReciprocity.htFrobeniusEigenvalues_apply, one_mul]
    fin_cases i
    · rw [Fin.zero_eta, (tateShatteredSatakeData_def q hq).1, Fin.val_zero, pow_zero,
        ← Complex.ofReal_mul, ← Real.rpow_add hqpos]
      norm_num
    · rw [Fin.mk_one, (tateShatteredSatakeData_def q hq).2, Fin.val_one, pow_one,
        ← Complex.ofReal_mul, ← Real.rpow_add hqpos]
      norm_num
  have hnot_iso : ¬ WeilDeligneMonodromy.IsIsomorphic
          (htUnramifiedWD q hqpos (tateShatteredSatakeData q hq))
          (zelevinskyBlockWD q hq 2 bSt) := by
    intro hiso
    have hpow := hiso.monodromy_pow_eq_zero_iff 1
    rw [pow_one, pow_one, htUnramifiedWD_monodromy] at hpow
    have hN0 : (zelevinskyBlockWD q hq 2 bSt).N = 0 := hpow.mp rfl
    have hNne : (zelevinskyBlockWD q hq 2 bSt).N ^ (bSt.len - 1) ≠ 0 :=
      (zelevinskyBlockWD_comm_nilpotency_and_trace q hq 2 bSt 1).2.2.1
    have hlen : bSt.len - 1 = 1 := by
      dsimp only [bSt]
      rw [HarrisTaylorBridge.steinbergBlock_len]
    rw [hlen, pow_one] at hNne
    exact hNne hN0
  refine ⟨hfrob, fun r ↦ congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M ^ r).trace) hfrob,
    hnot_iso, ?_⟩
  rw [picardRank3SplitFiber_def.2.2.2]
  exact IgusaFiberTrace.picardNonzeroIntermediateFiltration_omitted_ne

end GaloisRepresentations.SplitPlaceCompatibility
