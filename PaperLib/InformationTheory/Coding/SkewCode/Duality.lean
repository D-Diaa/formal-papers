module

public import PaperLib.InformationTheory.Coding.SkewCode.TimeVarying

/-!
# Euclidean Sequence Duality, Left Orthogonal Codes, and Syndrome Formers

This module develops duality theory for skew convolutional codes over $(F, \theta)$:

* Any causal finite-weight rational word $v \in F(D; \theta)^n$ is represented by a tuple of skew
  polynomials $v(D) \in F[D; \theta]^n$.
* The Euclidean sequence inner product $(v, v') = \sum_{t = 0}^\infty \sum_{j = 1}^n v_t^{(j)}
  {v'_t}^{(j)}$ (defined whenever at least one sequence has finite support) defines Euclidean dual
  codes $\mathcal{C}^\perp$ of dimension $n - k$ to an $[n, k]$ code $\mathcal{C}$, alongside the
  left orthogonal skew code
  $$\mathcal{C}^\perp_{\mathrm{left}} = \left\{ w \in \mathcal{Q}^n \;\middle|\;
    \forall v \in \mathcal{C},\; \sum_{j = 1}^n w_j v_j = 0 \right\}.$$
* For a polynomial generator matrix $G(D) \in F[D; \theta]^{k \times n}$ and polynomial syndrome
  former $H^T(D) = \sum_{j = 0}^{\mu^\perp} H_j^T D^j \in F[D; \theta]^{n \times r}$ with
  semi-infinite scalar block matrix $H^T$ having $(t, q)$-block $\theta^t(H_{q - t}^T)$ for
  $0 \le q - t \le \mu^\perp$, we prove $G(D) H^T(D) = 0 \iff G H^T = 0$.
* When $r = n - k$, $G(D) H^T(D) = 0$, and $H_0$ has full row rank $n - k$, the time-reversed
  skew polynomial matrix
  $$G^\perp(D) = \sum_{j = 0}^{\mu^\perp} \theta^j(H_{\mu^\perp - j}) D^j$$
  generates an $[n, n - k]$ Euclidean dual code $\mathcal{C}^\perp$ to $\mathcal{C}$.

## Main definitions

* `PaperLib.SkewConvCode.seqInnerProd`, `PaperLib.SkewConvCode.wordInnerProd`,
  `PaperLib.SkewConvCode.IsDualSkewCode`, `PaperLib.SkewConvCode.leftOrthSkewCode`: Euclidean
  sequence inner product, dual codes, and left orthogonal skew codes.
* `PaperLib.SkewConvCode.syndromeFormerBlockMatrix`,
  `PaperLib.SkewConvCode.parityCheckBlockMatrix`, `PaperLib.SkewConvCode.semiInfMulBlock`:
  semi-infinite syndrome former $H^T$, parity-check matrix $H$, and semi-infinite block product
  $G H^T$.
* `PaperLib.SkewConvCode.polyMapRingHom`, `PaperLib.SkewConvCode.revPoly`,
  `PaperLib.SkewConvCode.dualPolyGenMatrix`: coefficientwise automorphism on skew polynomials,
  time-reversal of skew polynomials, and reciprocal dual generator matrix $G^\perp(D)$.

## Main results

* `PaperLib.SkewConvCode.exists_ofPoly_of_isCausal_of_hammingWeight_lt_top`,
  `PaperLib.SkewConvCode.exists_ofPoly_vec_of_isCausal_of_wordWeight_lt_top`: polynomial
  representation of causal finite-weight words in $F(D; \theta)$ and $F(D; \theta)^n$.
* `PaperLib.SkewConvCode.parityCheckBlockMatrix_eq_transpose_syndromeFormerBlockMatrix`,
  `PaperLib.SkewConvCode.mul_eq_zero_iff_semiInfMulBlock_eq_zero`: transpose duality and
  syndrome-former orthogonality criterion $G(D) H^T(D) = 0 \iff G H^T = 0$.
* `PaperLib.SkewConvCode.finrank_leftRowSpan_dualPolyGenMatrix`,
  `PaperLib.SkewConvCode.wordInnerProd_eq_zero_of_mul_eq_zero`,
  `PaperLib.SkewConvCode.isDualSkewCode_leftRowSpan_dualPolyGenMatrix`: explicit $[n, n - k]$
  Euclidean dual code construction via time-reversal of $H^T(D)$.

## References

* D. Boucher and F. Ulmer, *Coding with skew polynomial rings* (2008), Journal of Symbolic
  Computation, doi:10.1016/j.jsc.2007.11.008.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes* (2003), Cambridge University
  Press, ISBN 978-0-521-78280-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes* (1977),
  North-Holland Mathematical Library **16**, North-Holland, Amsterdam,
  doi:10.1016/s0924-6509(08)x7030-8, ISBN 0-444-85193-3.
* V. Sidorenko, W. Li, O. Günlü, and G. Kramer, *On Skew Convolutional and Trellis Codes* (2021),
  IEEE Information Theory Workshop (ITW), doi:10.1109/itw46852.2021.9457682.
-/

public section

namespace PaperLib.SkewConvCode

private lemma ringEquiv_pow_add_apply {R : Type*} [Ring R] (α : R ≃+* R) (a b : ℕ) (x : R) :
    (α ^ (a + b)) x = (α ^ a) ((α ^ b) x) := by
  rw [pow_add]
  rfl

private lemma coeff_finset_sum {R : Type*} [Ring R] {α : R ≃+* R} {ι : Type*}
    (s : Finset ι) (f : ι → SkewPolynomialRing R α) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  change TauCeti.OreExtension.coeff (∑ i ∈ s, f i) k = _
  rw [TauCeti.OreExtension.finsetSum_coeff]
  rfl

/-! ### Polynomial representation of causal finite-weight words -/

section CausalFiniteWeight

variable {F : Type*} [DivisionRing F] {θ : F ≃+* F}

/-- Every causal skew fraction $q \in F(D; \theta)$ of finite Hamming weight
($\mathrm{hammingWeight}(q) < \top$) is the image `SkewFractionField.ofPoly p` of a skew
polynomial $p \in F[D; \theta]$. -/
theorem exists_ofPoly_of_isCausal_of_hammingWeight_lt_top
    {q : SkewFractionField F θ} (hc : q.IsCausal) (hw : q.hammingWeight < ⊤) :
    ∃ p : SkewPolynomialRing F θ, q = SkewFractionField.ofPoly p := by
  classical
  rw [SkewFractionField.hammingWeight_def, SkewLaurentSeries.hammingWeight_def,
    ENat.card_lt_top, Set.finite_coe_iff] at hw
  let S : Finset (Multiplicative ℤ) := hw.toFinset
  let N : ℕ := S.sup fun s ↦ Int.toNat (Multiplicative.toAdd s) + 1
  let p : SkewPolynomialRing F θ :=
    ∑ t ∈ Finset.range N, SkewPolynomialRing.monomial t (q.seqCoeff t)
  refine ⟨p, SkewFractionField.eq_of_isCausal_of_seqCoeff_eq hc
    (SkewFractionField.isCausal_ofPoly p) fun t ↦ ?_⟩
  rw [SkewFractionField.seqCoeff_ofPoly]
  have hp_coeff : p.coeff t = if t < N then q.seqCoeff t else 0 := by
    rw [coeff_finset_sum]
    by_cases ht : t < N
    · simp only [ht, ↓reduceIte]
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        simp [hst]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr ht)).elim
    · simp only [ht, ↓reduceIte]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsN : s < N := Finset.mem_range.mp hs
      simp [show s ≠ t by omega]
  rw [hp_coeff]
  split_ifs with ht
  · rfl
  · by_contra hq0
    have hmem : Multiplicative.ofAdd (t : ℤ) ∈ q.toLaurentSeries.support := hq0
    have hmemS : Multiplicative.ofAdd (t : ℤ) ∈ S := hw.mem_toFinset.mpr hmem
    have hle : Int.toNat (Multiplicative.toAdd (Multiplicative.ofAdd (t : ℤ))) + 1 ≤ N :=
      Finset.le_sup (f := fun s ↦ Int.toNat (Multiplicative.toAdd s) + 1) hmemS
    rw [toAdd_ofAdd, Int.toNat_natCast] at hle
    omega

/-- Every causal word $v \in F(D; \theta)^n$ of finite word Hamming weight (`wordWeight v < ⊤`)
is represented coordinatewise by a tuple of skew polynomials $v_p \in F[D; \theta]^n$. -/
theorem exists_ofPoly_vec_of_isCausal_of_wordWeight_lt_top {n : ℕ}
    {v : Fin n → SkewFractionField F θ} (hc : ∀ j, (v j).IsCausal) (hw : wordWeight v < ⊤) :
    ∃ vp : Fin n → SkewPolynomialRing F θ,
      v = fun j ↦ SkewFractionField.ofPoly (vp j) := by
  have hcoord :
      ∀ j : Fin n, ∃ p : SkewPolynomialRing F θ, v j = SkewFractionField.ofPoly p := by
    intro j
    have hj_le : (v j).hammingWeight ≤ wordWeight v :=
      Finset.single_le_sum (f := fun j : Fin n ↦ (v j).hammingWeight)
        (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    exact exists_ofPoly_of_isCausal_of_hammingWeight_lt_top (hc j) (lt_of_le_of_lt hj_le hw)
  choose vp hvp using hcoord
  exact ⟨vp, funext hvp⟩

end CausalFiniteWeight

/-! ### Euclidean sequence inner product, dual codes, and left orthogonal codes -/

section InnerProductAndDuality

/-- Euclidean scalar product $(v, v') = \sum_{t = 0}^\infty \sum_{j = 1}^n v_t^{(j)} {v'_t}^{(j)}$
of two $\mathbb{N}$-indexed block sequences over $F^n$ (computed as a finite sum over the active
support when finite, and defaulting to `0` otherwise). -/
@[expose] noncomputable def seqInnerProd {F : Type*} [Semiring F] {n : ℕ}
    (v v' : ℕ → Fin n → F) : F := by
  classical
  exact if h : ({ t : ℕ | ∃ j : Fin n, v t j * v' t j ≠ 0 }).Finite then
    ∑ t ∈ h.toFinset, ∑ j : Fin n, v t j * v' t j
  else 0

/-- Definitional unfolding of `PaperLib.SkewConvCode.seqInnerProd`. -/
theorem seqInnerProd_def {F : Type*} [Semiring F] {n : ℕ} (v v' : ℕ → Fin n → F) :
    seqInnerProd v v' =
      let _ : Decidable ({ t : ℕ | ∃ j : Fin n, v t j * v' t j ≠ 0 }).Finite :=
        Classical.propDecidable _
      if h : ({ t : ℕ | ∃ j : Fin n, v t j * v' t j ≠ 0 }).Finite then
        ∑ t ∈ h.toFinset, ∑ j : Fin n, v t j * v' t j
      else 0 :=
  rfl

private lemma seqInnerProd_eq_sum_of_support_subset_range {F : Type*} [Semiring F] {n : ℕ}
    (v v' : ℕ → Fin n → F) {N : ℕ}
    (hsub : { t : ℕ | ∃ j : Fin n, v t j * v' t j ≠ 0 } ⊆ Finset.range N) :
    seqInnerProd v v' = ∑ t ∈ Finset.range N, ∑ j : Fin n, v t j * v' t j := by
  classical
  have hfin : ({ t : ℕ | ∃ j : Fin n, v t j * v' t j ≠ 0 }).Finite :=
    (Finset.range N).finite_toSet.subset hsub
  have hsub_fin : hfin.toFinset ⊆ Finset.range N := fun t ht ↦ hsub (hfin.mem_toFinset.mp ht)
  change (if h : ({ t : ℕ | ∃ j : Fin n, v t j * v' t j ≠ 0 }).Finite then
      ∑ t ∈ h.toFinset, ∑ j : Fin n, v t j * v' t j else 0) = _
  split_ifs
  refine Finset.sum_subset hsub_fin fun t _ ht_not ↦ ?_
  have hnot_mem : t ∉ { t : ℕ | ∃ j : Fin n, v t j * v' t j ≠ 0 } :=
    fun hmem ↦ ht_not (hfin.mem_toFinset.mpr hmem)
  simp only [Set.mem_ofPred_eq, not_exists, not_not] at hnot_mem
  exact Finset.sum_eq_zero fun j _ ↦ hnot_mem j

/-- Reduction of `seqInnerProd` to a finite sum over `Finset.range N` when $v_t = 0$ for
$t \ge N$. -/
theorem seqInnerProd_eq_sum_of_support_left {F : Type*} [Semiring F] {n : ℕ}
    {v v' : ℕ → Fin n → F} {N : ℕ} (hN : ∀ t, N ≤ t → v t = 0) :
    seqInnerProd v v' = ∑ t ∈ Finset.range N, ∑ j : Fin n, v t j * v' t j := by
  refine seqInnerProd_eq_sum_of_support_subset_range v v' fun t ⟨j, hj⟩ ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hle
  apply hj
  rw [hN t (not_lt.mp hle), Pi.zero_apply, zero_mul]

/-- Reduction of `seqInnerProd` to a finite sum over `Finset.range N` when $v'_t = 0$ for
$t \ge N$. -/
theorem seqInnerProd_eq_sum_of_support_right {F : Type*} [Semiring F] {n : ℕ}
    {v v' : ℕ → Fin n → F} {N : ℕ} (hN : ∀ t, N ≤ t → v' t = 0) :
    seqInnerProd v v' = ∑ t ∈ Finset.range N, ∑ j : Fin n, v t j * v' t j := by
  refine seqInnerProd_eq_sum_of_support_subset_range v v' fun t ⟨j, hj⟩ ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hle
  apply hj
  rw [hN t (not_lt.mp hle), Pi.zero_apply, mul_zero]

/-- Symmetry of `seqInnerProd` over a commutative semiring. -/
theorem seqInnerProd_comm {F : Type*} [CommSemiring F] {n : ℕ} (v v' : ℕ → Fin n → F) :
    seqInnerProd v v' = seqInnerProd v' v := by
  classical
  have hset : { t : ℕ | ∃ j : Fin n, v t j * v' t j ≠ 0 } =
      { t : ℕ | ∃ j : Fin n, v' t j * v t j ≠ 0 } := by
    ext t
    simp only [Set.mem_ofPred_eq, mul_comm]
  change (if h : ({ t : ℕ | ∃ j : Fin n, v t j * v' t j ≠ 0 }).Finite then
      ∑ t ∈ h.toFinset, ∑ j : Fin n, v t j * v' t j else 0) =
    (if h : ({ t : ℕ | ∃ j : Fin n, v' t j * v t j ≠ 0 }).Finite then
      ∑ t ∈ h.toFinset, ∑ j : Fin n, v' t j * v t j else 0)
  split_ifs with h1 h2 h2
  · refine Finset.sum_congr (by ext t; simp [hset]) fun t _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · exact (h2 (hset ▸ h1)).elim
  · exact (h1 (hset.symm ▸ h2)).elim
  · rfl

/-- Euclidean scalar product of two rational words $v, v' \in F(D; \theta)^n$ via their causal
time-domain coefficient sequences. -/
@[expose] noncomputable def wordInnerProd {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}
    (v v' : Fin n → SkewFractionField F θ) : F :=
  seqInnerProd (fun t j ↦ (v j).seqCoeff t) (fun t j ↦ (v' j).seqCoeff t)

/-- Definitional unfolding of `PaperLib.SkewConvCode.wordInnerProd`. -/
theorem wordInnerProd_def {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}
    (v v' : Fin n → SkewFractionField F θ) :
    wordInnerProd v v' =
      seqInnerProd (fun t j ↦ (v j).seqCoeff t) (fun t j ↦ (v' j).seqCoeff t) :=
  rfl

/-- Exact finite-sum formula for `wordInnerProd` on skew-polynomial words
`fun c ↦ SkewFractionField.ofPoly (vp c)` and `fun c ↦ SkewFractionField.ofPoly (wp c)` when
every `vp c` has degree strictly less than $N$. -/
theorem wordInnerProd_ofPoly {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}
    (vp wp : Fin n → SkewPolynomialRing F θ) {N : ℕ} (hN : ∀ c, (vp c).natDegree < N) :
    wordInnerProd (fun c ↦ SkewFractionField.ofPoly (vp c))
        (fun c ↦ SkewFractionField.ofPoly (wp c)) =
      ∑ t ∈ Finset.range N, ∑ c : Fin n, (vp c).coeff t * (wp c).coeff t := by
  rw [wordInnerProd_def, seqInnerProd_eq_sum_of_support_left (N := N)]
  · simp only [SkewFractionField.seqCoeff_ofPoly]
  · intro t ht
    ext c
    simp only [SkewFractionField.seqCoeff_ofPoly, Pi.zero_apply]
    exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN c) ht)

/-- A skew convolutional code $\mathcal{C}^\perp \subseteq F(D; \theta)^n$ is a *dual code* to an
$[n, k]$ code $\mathcal{C}$ if $\dim \mathcal{C} + \dim \mathcal{C}^\perp = n$ and
$(v, v^\perp) = 0$ for all causal finite-weight words $v \in \mathcal{C}$ and
$v^\perp \in \mathcal{C}^\perp$. -/
@[expose] def IsDualSkewCode {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}
    (C Cperp : SkewConvCode F θ n) : Prop :=
  Module.finrank (SkewFractionField F θ) C + Module.finrank (SkewFractionField F θ) Cperp = n ∧
  ∀ v ∈ C, ∀ v' ∈ Cperp,
    (∀ j, (v j).IsCausal) → (∀ j, (v' j).IsCausal) →
    wordWeight v < ⊤ → wordWeight v' < ⊤ → wordInnerProd v v' = 0

/-- Definitional unfolding of `PaperLib.SkewConvCode.IsDualSkewCode`. -/
theorem isDualSkewCode_def {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}
    (C Cperp : SkewConvCode F θ n) :
    IsDualSkewCode C Cperp =
      (Module.finrank (SkewFractionField F θ) C +
          Module.finrank (SkewFractionField F θ) Cperp = n ∧
        ∀ v ∈ C, ∀ v' ∈ Cperp,
          (∀ j, (v j).IsCausal) → (∀ j, (v' j).IsCausal) →
          wordWeight v < ⊤ → wordWeight v' < ⊤ → wordInnerProd v v' = 0) :=
  rfl

/-- The *left orthogonal code*
$$\mathcal{C}^\perp_{\mathrm{left}} = \left\{ w \in \mathcal{Q}^n \;\middle|\;
  \forall v \in \mathcal{C},\; \sum_{j = 1}^n w_j v_j = 0 \right\}$$
to a skew convolutional code $\mathcal{C}$, realized as a left $\mathcal{Q}$-submodule of
$\mathcal{Q}^n$. -/
@[expose] def leftOrthSkewCode {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}
    (C : SkewConvCode F θ n) : SkewConvCode F θ n where
  carrier := { w : Fin n → SkewFractionField F θ | ∀ v ∈ C, ∑ j : Fin n, w j * v j = 0 }
  zero_mem' _ _ := by simp
  add_mem' {w₁ w₂} hw₁ hw₂ v hv := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hw₁ v hv, hw₂ v hv, add_zero]
  smul_mem' c {w} hw v hv := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hw v hv, mul_zero]

/-- Membership in `leftOrthSkewCode C` holds iff $w$ is left-orthogonal to every codeword of
$C$. -/
@[grind =]
theorem mem_leftOrthSkewCode_iff {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}
    (C : SkewConvCode F θ n) (w : Fin n → SkewFractionField F θ) :
    w ∈ leftOrthSkewCode C ↔ ∀ v ∈ C, ∑ j : Fin n, w j * v j = 0 :=
  Iff.rfl

end InnerProductAndDuality

/-! ### Syndrome formers, parity-check matrices, and semi-infinite orthogonality -/

section SyndromeFormer

variable {F : Type*} [Ring F] {θ : F ≃+* F} {k n r : ℕ}

/-- Semi-infinite scalar block matrix $H^T$ of a skew polynomial syndrome former
$H^T(D) = \sum_{j = 0}^{\mu^\perp} H_j^T D^j \in F[D; \theta]^{n \times r}$: its $(t, q)$-block
($t, q \in \mathbb{N}$) is $\theta^t(H_{q - t}^T)$ when $0 \le q - t \le \mathrm{memory}(H^T)$
and $0$ otherwise. -/
@[expose] noncomputable def syndromeFormerBlockMatrix
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (t q : ℕ) :
    Matrix (Fin n) (Fin r) F :=
  if t ≤ q ∧ q - t ≤ memory HT then mapMatrix (θ ^ t) (coeffMatrix HT (q - t)) else 0

/-- Definitional unfolding of `PaperLib.SkewConvCode.syndromeFormerBlockMatrix`. -/
theorem syndromeFormerBlockMatrix_def
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (t q : ℕ) :
    syndromeFormerBlockMatrix HT t q =
      if t ≤ q ∧ q - t ≤ memory HT then mapMatrix (θ ^ t) (coeffMatrix HT (q - t)) else 0 :=
  rfl

/-- For `t ≤ q`, the `(t, q)`-block of `syndromeFormerBlockMatrix HT` equals
$\theta^t(H^T_{q - t})$ unconditionally in $q - t$. -/
theorem syndromeFormerBlockMatrix_eq
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) {t q : ℕ} (htq : t ≤ q) :
    syndromeFormerBlockMatrix HT t q = mapMatrix (θ ^ t) (coeffMatrix HT (q - t)) := by
  rw [syndromeFormerBlockMatrix_def]
  split_ifs with h
  · rfl
  · have hlt : memory HT < q - t := by omega
    rw [coeffMatrix_eq_zero_of_memory_lt hlt, mapMatrix_zero]

/-- Semi-infinite scalar parity-check block matrix $H$ associated to
$H(D) = \sum_{j = 0}^{\mu^\perp} H_j D^j \in F[D; \theta]^{r \times n}$: its $(s, t)$-block
($s, t \in \mathbb{N}$) is $\theta^t(H_{s - t})$ when $0 \le s - t \le \mathrm{memory}(H)$ and
$0$ otherwise. -/
@[expose] noncomputable def parityCheckBlockMatrix
    (H : Matrix (Fin r) (Fin n) (SkewPolynomialRing F θ)) (s t : ℕ) :
    Matrix (Fin r) (Fin n) F :=
  if t ≤ s ∧ s - t ≤ memory H then mapMatrix (θ ^ t) (coeffMatrix H (s - t)) else 0

/-- Definitional unfolding of `PaperLib.SkewConvCode.parityCheckBlockMatrix`. -/
theorem parityCheckBlockMatrix_def
    (H : Matrix (Fin r) (Fin n) (SkewPolynomialRing F θ)) (s t : ℕ) :
    parityCheckBlockMatrix H s t =
      if t ≤ s ∧ s - t ≤ memory H then mapMatrix (θ ^ t) (coeffMatrix H (s - t)) else 0 :=
  rfl

/-- The $(s, t)$-block of the parity-check matrix $H$ is the matrix transpose of the
$(t, s)$-block of the syndrome former $H^T$. -/
theorem parityCheckBlockMatrix_eq_transpose_syndromeFormerBlockMatrix
    (H : Matrix (Fin r) (Fin n) (SkewPolynomialRing F θ)) (s t : ℕ) :
    parityCheckBlockMatrix H s t = (syndromeFormerBlockMatrix H.transpose t s).transpose := by
  have hmem : memory H.transpose = memory H := by
    rw [memory_def, memory_def]
    refine le_antisymm (Finset.sup_le fun p _ ↦ ?_) (Finset.sup_le fun p _ ↦ ?_)
    · exact Finset.le_sup (f := fun q : Fin r × Fin n ↦ (H q.1 q.2).natDegree)
        (Finset.mem_univ (p.2, p.1))
    · exact Finset.le_sup (f := fun q : Fin n × Fin r ↦ (H.transpose q.1 q.2).natDegree)
        (Finset.mem_univ (p.2, p.1))
  rw [parityCheckBlockMatrix_def, syndromeFormerBlockMatrix_def, hmem]
  split_ifs <;> ext i j <;> simp

/-- The $(s, q)$-block ($s, q \in \mathbb{N}$) of the semi-infinite block matrix product
$G H^T$:
$$(G H^T)_{s, q} = \sum_{t = s}^q G_{s, t} \, (H^T)_{t, q}.$$ -/
@[expose] noncomputable def semiInfMulBlock
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (s q : ℕ) :
    Matrix (Fin k) (Fin r) F :=
  ∑ t ∈ Finset.Icc s q, scalarBlockGenMatrix G s t * syndromeFormerBlockMatrix HT t q

/-- Definitional unfolding of `PaperLib.SkewConvCode.semiInfMulBlock`. -/
theorem semiInfMulBlock_def
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (s q : ℕ) :
    semiInfMulBlock G HT s q =
      ∑ t ∈ Finset.Icc s q, scalarBlockGenMatrix G s t * syndromeFormerBlockMatrix HT t q :=
  rfl

private lemma sum_mapMatrix {R S : Type*} [Ring R] [Ring S] {k m : ℕ}
    (σ : R ≃+* S) {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin k) (Fin m) R) :
    mapMatrix σ (∑ i ∈ s, f i) = ∑ i ∈ s, mapMatrix σ (f i) := by
  ext r c
  rw [mapMatrix_apply, Matrix.sum_apply, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ rfl

/-- Exact block formula for the semi-infinite matrix product $G H^T$: for $s \le q$,
$$(G H^T)_{s, q} = \theta^s\!\left(\mathrm{coeff}_{q - s}(G(D) H^T(D))\right),$$
and $(G H^T)_{s, q} = 0$ for $q < s$. -/
theorem semiInfMulBlock_eq
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (s q : ℕ) :
    semiInfMulBlock G HT s q =
      if s ≤ q then mapMatrix (θ ^ s) (coeffMatrix (G * HT) (q - s)) else 0 := by
  rw [semiInfMulBlock_def]
  by_cases hsq : s ≤ q
  · simp only [hsq, ↓reduceIte]
    have hsum :
        (∑ t ∈ Finset.Icc s q, scalarBlockGenMatrix G s t * syndromeFormerBlockMatrix HT t q) =
          ∑ a ∈ Finset.range (q - s + 1),
            mapMatrix (θ ^ s)
              (coeffMatrix G a * mapMatrix (θ ^ a) (coeffMatrix HT (q - s - a))) := by
      refine Finset.sum_nbij' (fun t ↦ t - s) (fun a ↦ s + a) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Icc] at ht
        rw [Finset.mem_range]
        omega
      · intro a ha
        rw [Finset.mem_range] at ha
        rw [Finset.mem_Icc]
        omega
      · intro t ht
        rw [Finset.mem_Icc] at ht
        omega
      · intro a _
        omega
      · intro t ht
        rw [Finset.mem_Icc] at ht
        rcases ht with ⟨hst, htq⟩
        rw [scalarBlockGenMatrix_eq G hst, syndromeFormerBlockMatrix_eq HT htq, mapMatrix_mul]
        congr 1
        ext i j
        have hqt : q - t = q - s - (t - s) := by omega
        have ht_eq : s + (t - s) = t := Nat.add_sub_cancel' hst
        simp only [mapMatrix_apply, coeffMatrix_apply]
        rw [hqt]
        nth_rw 1 [← ht_eq]
        rw [ringEquiv_pow_add_apply]
    rw [hsum, ← sum_mapMatrix]
    congr 1
    ext i l
    rw [Matrix.sum_apply, coeffMatrix_apply, Matrix.mul_apply, coeff_finset_sum]
    simp only [Matrix.mul_apply, coeffMatrix_apply, mapMatrix_apply,
      SkewPolynomialRing.coeff_mul]
    exact Finset.sum_comm
  · simp only [hsq, ↓reduceIte]
    have hemp : Finset.Icc s q = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]

/-- Syndrome former orthogonality criterion: $G(D) H^T(D) = 0$ in
$F[D; \theta]^{k \times r}$ if and only if the semi-infinite scalar product $G H^T = 0$ vanishes
in every $(s, q)$-block ($s, q \in \mathbb{N}$). -/
theorem mul_eq_zero_iff_semiInfMulBlock_eq_zero
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) :
    G * HT = 0 ↔ ∀ s q : ℕ, semiInfMulBlock G HT s q = 0 := by
  refine ⟨fun h s q ↦ ?_, fun h ↦ ?_⟩
  · rw [semiInfMulBlock_eq, h, coeffMatrix_zero, mapMatrix_zero]
    split_ifs <;> rfl
  · ext i l m
    have h0 := h 0 m
    rw [semiInfMulBlock_eq] at h0
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero] at h0
    have hij := congrArg (fun M : Matrix (Fin k) (Fin r) F ↦ M i l) h0
    simpa using hij

end SyndromeFormer

/-! ### Time-reversed dual generator matrix $G^\perp(D)$ -/

section DualConstruction

private lemma theta_pow_comm {F : Type*} [Ring F] (θ : F ≃+* F) (k : ℕ) (a : F) :
    (θ ^ k) (θ a) = θ ((θ ^ k) a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [RingEquiv.pow_succ_apply, ih]

/-- Coefficientwise ring automorphism on `SkewPolynomialRing F θ` induced by a ring automorphism
$\sigma : F \simeq+* F$ commuting with $\theta$ ($\sigma \circ \theta = \theta \circ \sigma$). -/
@[expose] noncomputable def polyMapRingHom {F : Type*} [Ring F] {θ : F ≃+* F}
    (σ : F ≃+* F) (hcomm : ∀ a : F, σ (θ a) = θ (σ a)) :
    SkewPolynomialRing F θ →+* SkewPolynomialRing F θ :=
  TauCeti.OreExtension.lift
    (SkewPolynomialRing.C.comp σ.toRingHom)
    SkewPolynomialRing.X
    fun a ↦ by
      simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
        RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingEquiv.toIntAlgHom_apply]
      change SkewPolynomialRing.X * SkewPolynomialRing.C (σ a) =
        SkewPolynomialRing.C (σ (θ a)) * SkewPolynomialRing.X
      rw [SkewPolynomialRing.X_mul_C, hcomm a]

/-- Evaluation of `polyMapRingHom σ hcomm` on a constant skew polynomial `C a`. -/
@[simp, grind =]
theorem polyMapRingHom_C {F : Type*} [Ring F] {θ : F ≃+* F}
    (σ : F ≃+* F) (hcomm : ∀ a : F, σ (θ a) = θ (σ a)) (a : F) :
    polyMapRingHom σ hcomm (SkewPolynomialRing.C a) =
      SkewPolynomialRing.C (σ a) := by
  change TauCeti.OreExtension.lift (SkewPolynomialRing.C.comp σ.toRingHom)
    SkewPolynomialRing.X _ (TauCeti.OreExtension.CRingHom a) = _
  rw [TauCeti.OreExtension.CRingHom_eq_C, TauCeti.OreExtension.lift_C]
  rfl

/-- `polyMapRingHom σ hcomm` fixes the skew indeterminate `X`. -/
@[simp, grind =]
theorem polyMapRingHom_X {F : Type*} [Ring F] {θ : F ≃+* F}
    (σ : F ≃+* F) (hcomm : ∀ a : F, σ (θ a) = θ (σ a)) :
    polyMapRingHom σ hcomm SkewPolynomialRing.X = SkewPolynomialRing.X := by
  change TauCeti.OreExtension.lift (SkewPolynomialRing.C.comp σ.toRingHom)
    SkewPolynomialRing.X _ TauCeti.OreExtension.X = _
  rw [TauCeti.OreExtension.lift_X]

/-- The `k`-th coefficient of `polyMapRingHom σ hcomm p` equals `σ (p.coeff k)`. -/
@[simp, grind =]
theorem coeff_polyMapRingHom {F : Type*} [Ring F] {θ : F ≃+* F}
    (σ : F ≃+* F) (hcomm : ∀ a : F, σ (θ a) = θ (σ a))
    (p : SkewPolynomialRing F θ) (k : ℕ) :
    (polyMapRingHom σ hcomm p).coeff k = σ (p.coeff k) := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    change (polyMapRingHom σ hcomm (SkewPolynomialRing.monomial m a + p)).coeff k =
      σ ((SkewPolynomialRing.monomial m a + p).coeff k)
    rw [map_add, SkewPolynomialRing.coeff_add, ih, SkewPolynomialRing.coeff_add,
      map_add, ← SkewPolynomialRing.C_mul_X_pow, map_mul, map_pow, polyMapRingHom_C,
      polyMapRingHom_X, SkewPolynomialRing.C_mul_X_pow,
      SkewPolynomialRing.coeff_monomial, SkewPolynomialRing.C_mul_X_pow,
      SkewPolynomialRing.coeff_monomial]
    split_ifs <;> simp

/-- Time-reversal of a skew polynomial $p \in F[D; \theta]$ at degree bound $M \in \mathbb{N}$:
$$\mathrm{revPoly}\, M\, p = \sum_{j = 0}^M \theta^j(p_{M - j}) D^j.$$ -/
@[expose] noncomputable def revPoly {F : Type*} [Ring F] {θ : F ≃+* F}
    (M : ℕ) (p : SkewPolynomialRing F θ) : SkewPolynomialRing F θ :=
  ∑ t ∈ Finset.range (M + 1),
    SkewPolynomialRing.monomial (M - t) ((θ ^ (M - t)) (p.coeff t))

/-- Definitional unfolding of `PaperLib.SkewConvCode.revPoly`. -/
theorem revPoly_def {F : Type*} [Ring F] {θ : F ≃+* F}
    (M : ℕ) (p : SkewPolynomialRing F θ) :
    revPoly M p = ∑ t ∈ Finset.range (M + 1),
      SkewPolynomialRing.monomial (M - t) ((θ ^ (M - t)) (p.coeff t)) :=
  rfl

/-- The `j`-th coefficient of `revPoly M p` is $\theta^j(p_{M - j})$ for `j ≤ M` and `0`
otherwise. -/
@[simp, grind =]
theorem coeff_revPoly {F : Type*} [Ring F] {θ : F ≃+* F}
    (M : ℕ) (p : SkewPolynomialRing F θ) (j : ℕ) :
    (revPoly M p).coeff j = if j ≤ M then (θ ^ j) (p.coeff (M - j)) else 0 := by
  rw [revPoly_def, coeff_finset_sum]
  by_cases hj : j ≤ M
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single (M - j)]
    · have hMj : M - (M - j) = j := Nat.sub_sub_self hj
      rw [hMj, SkewPolynomialRing.coeff_monomial]
      simp
    · intro t ht hne
      rw [Finset.mem_range] at ht
      rw [SkewPolynomialRing.coeff_monomial, ite_eq_right]
      intro hMt
      exact hne (by omega)
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    rw [SkewPolynomialRing.coeff_monomial, ite_eq_right]
    intro hMt
    omega

/-- The time-reversed skew polynomial `revPoly M p` has degree at most `M`. -/
theorem natDegree_revPoly_le {F : Type*} [Ring F] {θ : F ≃+* F}
    (M : ℕ) (p : SkewPolynomialRing F θ) :
    (revPoly M p).natDegree ≤ M :=
  TauCeti.OreExtension.natDegree_le_iff.mpr fun m hm ↦ by
    change (revPoly M p).coeff m = 0
    simp [coeff_revPoly, show ¬ (m ≤ M) by omega]

/-- Additivity of time-reversal `revPoly M` on skew polynomials. -/
@[simp]
theorem revPoly_add {F : Type*} [Ring F] {θ : F ≃+* F}
    (M : ℕ) (p q : SkewPolynomialRing F θ) :
    revPoly M (p + q) = revPoly M p + revPoly M q := by
  ext j
  simp [coeff_revPoly]
  split_ifs <;> simp

private lemma revPoly_mul {F : Type*} [CommRing F] {θ : F ≃+* F} {A B : ℕ}
    {a b : SkewPolynomialRing F θ} (ha : a.natDegree ≤ A) (hb : b.natDegree ≤ B) :
    revPoly (A + B) (a * b) =
      polyMapRingHom (θ ^ A) (theta_pow_comm θ A) (revPoly B b) * revPoly A a := by
  ext k
  rw [coeff_revPoly]
  by_cases hk : k ≤ A + B
  · simp only [hk, ↓reduceIte]
    let m := A + B - k
    change (θ ^ k) ((a * b).coeff m) = _
    rw [SkewPolynomialRing.coeff_mul, map_sum]
    have hL :
        (∑ i ∈ Finset.range (m + 1), (θ ^ k) (a.coeff i * (θ ^ i) (b.coeff (m - i)))) =
          ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ i ≤ A ∧ A ≤ k + i),
            (θ ^ k) (a.coeff i) * (θ ^ (k + i)) (b.coeff (m - i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
        (fun i ↦ i ≤ A ∧ A ≤ k + i)]
      have hzero :
          (∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ ¬ (i ≤ A ∧ A ≤ k + i)),
            (θ ^ k) (a.coeff i * (θ ^ i) (b.coeff (m - i)))) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi
        by_cases hiA : i ≤ A
        · have hki : k + i < A := by omega
          have hdeg : b.natDegree < m - i := by omega
          have hb0 : b.coeff (m - i) = 0 :=
            TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hdeg
          rw [hb0, map_zero, mul_zero, map_zero]
        · have hdeg : a.natDegree < i := by omega
          have ha0 : a.coeff i = 0 :=
            TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hdeg
          rw [ha0, zero_mul, map_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, ← ringEquiv_pow_add_apply]
    have hR :
        ((polyMapRingHom (θ ^ A) (theta_pow_comm θ A) (revPoly B b) * revPoly A a)).coeff k =
          ∑ u ∈ (Finset.range (k + 1)).filter (fun u ↦ u ≤ B ∧ k - u ≤ A),
            (θ ^ A) ((revPoly B b).coeff u) * (θ ^ u) ((revPoly A a).coeff (k - u)) := by
      rw [SkewPolynomialRing.coeff_mul]
      simp_rw [coeff_polyMapRingHom]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1))
        (fun u ↦ u ≤ B ∧ k - u ≤ A)]
      have hzero :
          (∑ u ∈ (Finset.range (k + 1)).filter (fun u ↦ ¬ (u ≤ B ∧ k - u ≤ A)),
            (θ ^ A) ((revPoly B b).coeff u) * (θ ^ u) ((revPoly A a).coeff (k - u))) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [Finset.mem_filter] at hu
        by_cases huB : u ≤ B
        · have hku : ¬ (k - u ≤ A) := fun h ↦ hu.2 ⟨huB, h⟩
          rw [coeff_revPoly, coeff_revPoly]
          simp only [huB, ↓reduceIte, hku, map_zero, mul_zero]
        · rw [coeff_revPoly, coeff_revPoly]
          simp only [huB, ↓reduceIte, map_zero, zero_mul]
      rw [hzero, add_zero]
    rw [hL, hR]
    refine Finset.sum_nbij' (fun i ↦ k + i - A) (fun u ↦ u + A - k) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨by omega, by omega, by omega⟩
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_range] at hu ⊢
      refine ⟨by omega, by omega, by omega⟩
    · intro i hi
      rw [Finset.mem_filter] at hi
      omega
    · intro u hu
      rw [Finset.mem_filter] at hu
      omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have huB : k + i - A ≤ B := by omega
      have hkuA : k - (k + i - A) ≤ A := by omega
      rw [coeff_revPoly, coeff_revPoly]
      simp only [huB, ↓reduceIte, hkuA]
      have hBu : B - (k + i - A) = m - i := by omega
      have hkui : A - (k - (k + i - A)) = i := by omega
      rw [hBu, hkui, ← ringEquiv_pow_add_apply, ← ringEquiv_pow_add_apply]
      have hexp1 : A + (k + i - A) = k + i := by omega
      have hexp2 : k + i - A + (k - (k + i - A)) = k := by omega
      rw [hexp1, hexp2, mul_comm]
  · simp only [hk, ↓reduceIte]
    change (0 : F) = ((polyMapRingHom (θ ^ A) (theta_pow_comm θ A) (revPoly B b) *
      revPoly A a)).coeff k
    rw [SkewPolynomialRing.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    rw [coeff_polyMapRingHom, coeff_revPoly, coeff_revPoly]
    by_cases huB : u ≤ B
    · have hkuA : ¬ (k - u ≤ A) := by omega
      simp [huB, hkuA]
    · simp [huB]

private lemma coeff_polyMap_mul_revPoly {F : Type*} [CommRing F] {θ : F ≃+* F}
    (A : ℕ) (q p : SkewPolynomialRing F θ) :
    (polyMapRingHom (θ ^ A) (theta_pow_comm θ A) q * revPoly A p).coeff A =
      (θ ^ A) (∑ t ∈ Finset.range (A + 1), p.coeff t * q.coeff t) := by
  rw [SkewPolynomialRing.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htA : t ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hAt : A - t ≤ A := Nat.sub_le A t
  rw [coeff_polyMapRingHom, coeff_revPoly]
  simp only [hAt, ↓reduceIte]
  rw [Nat.sub_sub_self htA, ← ringEquiv_pow_add_apply, Nat.add_sub_cancel' htA, map_mul, mul_comm]

/-- Time-reversed skew polynomial dual generator matrix
$$G^\perp(D) = \sum_{j = 0}^{\mu^\perp} \theta^j(H_{\mu^\perp - j}) D^j
\in F[D; \theta]^{r \times n}$$
associated to a polynomial syndrome former $H^T(D) \in F[D; \theta]^{n \times r}$ at degree
bound $\mu^\perp \in \mathbb{N}$. -/
@[expose] noncomputable def dualPolyGenMatrix {F : Type*} [Ring F] {θ : F ≃+* F} {n r : ℕ}
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (μperp : ℕ) :
    Matrix (Fin r) (Fin n) (SkewPolynomialRing F θ) :=
  Matrix.of fun i c ↦ revPoly μperp (HT c i)

/-- Definitional unfolding of `PaperLib.SkewConvCode.dualPolyGenMatrix`. -/
theorem dualPolyGenMatrix_def {F : Type*} [Ring F] {θ : F ≃+* F} {n r : ℕ}
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (μperp : ℕ) :
    dualPolyGenMatrix HT μperp = Matrix.of fun i c ↦ revPoly μperp (HT c i) :=
  rfl

/-- Entrywise evaluation of `dualPolyGenMatrix HT μperp` at `(i, c)`. -/
@[simp, grind =]
theorem dualPolyGenMatrix_apply {F : Type*} [Ring F] {θ : F ≃+* F} {n r : ℕ}
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (μperp : ℕ) (i : Fin r) (c : Fin n) :
    dualPolyGenMatrix HT μperp i c = revPoly μperp (HT c i) :=
  rfl

/-- The leading $D^{\mu^\perp}$ coefficient matrix of `dualPolyGenMatrix HT μperp` is
$\theta^{\mu^\perp}(H_0)$. -/
theorem coeffMatrix_dualPolyGenMatrix_top {F : Type*} [Ring F] {θ : F ≃+* F} {n r : ℕ}
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (μperp : ℕ) :
    coeffMatrix (dualPolyGenMatrix HT μperp) μperp =
      mapMatrix (θ ^ μperp) (coeffMatrix HT 0).transpose := by
  ext i c
  simp [coeff_revPoly]

/-- When $H_0$ has full row rank $r$, the $r$ rows of `ofPolyMatrix (dualPolyGenMatrix HT μperp)`
are left $\mathcal{Q}$-linearly independent. -/
theorem linearIndependent_rows_dualPolyGenMatrix {F : Type*} [Field F] {θ : F ≃+* F} {n r : ℕ}
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (μperp : ℕ)
    (hH0 : LinearIndependent F (fun i : Fin r ↦ (coeffMatrix HT 0).transpose i)) :
    LinearIndependent (SkewFractionField F θ)
      (fun i : Fin r ↦ ofPolyMatrix (dualPolyGenMatrix HT μperp) i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro u hu
  obtain ⟨s, up, hs_ne, hsu⟩ := SkewFractionField.exists_common_left_denom u
  have hs0 : (SkewFractionField.ofPoly s : SkewFractionField F θ) ≠ 0 := by
    intro h0
    exact hs_ne (SkewFractionField.ofPoly_injective (h0.trans (map_zero _).symm))
  have hpoly : ∀ c : Fin n,
      (∑ i : Fin r, up i * dualPolyGenMatrix HT μperp i c) = 0 := by
    intro c
    apply SkewFractionField.ofPoly_injective
    rw [map_zero, map_sum]
    have hsum_eq :
        (∑ i : Fin r,
            SkewFractionField.ofPoly (up i * dualPolyGenMatrix HT μperp i c)) =
          SkewFractionField.ofPoly s *
            (∑ i : Fin r, u i * ofPolyMatrix (dualPolyGenMatrix HT μperp) i c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, ← mul_assoc, hsu i, ofPolyMatrix_apply]
    have hc0 := congrArg (fun x : Fin n → SkewFractionField F θ ↦ x c) hu
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0
    rw [hsum_eq, hc0, mul_zero]
  have hup0 : ∀ i : Fin r, up i = 0 := by
    by_contra hne
    push Not at hne
    let d : ℕ := Finset.univ.sup fun i : Fin r ↦ (up i).natDegree
    have hcoeff_top : ∀ c : Fin n,
        (∑ i : Fin r, (up i).coeff d *
          (θ ^ d) ((dualPolyGenMatrix HT μperp i c).coeff μperp)) = 0 := by
      intro c
      have hdeg :
          (∑ i : Fin r, up i * dualPolyGenMatrix HT μperp i c).coeff (d + μperp) =
            (0 : SkewPolynomialRing F θ).coeff (d + μperp) :=
        congrArg (fun p : SkewPolynomialRing F θ ↦ p.coeff (d + μperp)) (hpoly c)
      rw [coeff_finset_sum, SkewPolynomialRing.coeff_zero] at hdeg
      rw [← hdeg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [SkewPolynomialRing.coeff_mul, Finset.sum_eq_single d]
      · rw [Nat.add_sub_cancel_left]
      · intro a ha had
        rw [Finset.mem_range] at ha
        by_cases had_lt : a < d
        · have hgt : μperp < d + μperp - a := by omega
          have hdeg_rev : (dualPolyGenMatrix HT μperp i c).natDegree ≤ μperp :=
            natDegree_revPoly_le μperp (HT c i)
          have hrev0 : (dualPolyGenMatrix HT μperp i c).coeff (d + μperp - a) = 0 :=
            TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_rev hgt)
          rw [hrev0, map_zero, mul_zero]
        · have hgt : d < a := by omega
          have hdeg_up : (up i).natDegree ≤ d :=
            Finset.le_sup (f := fun j : Fin r ↦ (up j).natDegree) (Finset.mem_univ i)
          have hup_a0 : (up i).coeff a = 0 :=
            TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_up hgt)
          rw [hup_a0, zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    have hli_shift : LinearIndependent F
        (fun i : Fin r ↦ (mapMatrix (θ ^ (d + μperp)) (coeffMatrix HT 0).transpose) i) :=
      (linearIndependent_rows_map_iff (coeffMatrix HT 0).transpose (θ ^ (d + μperp))).mpr hH0
    have hcomb : (∑ i : Fin r, (up i).coeff d •
        (mapMatrix (θ ^ (d + μperp)) (coeffMatrix HT 0).transpose) i) = 0 := by
      ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mapMatrix_apply,
        Matrix.transpose_apply, coeffMatrix_apply, Pi.zero_apply]
      convert hcoeff_top c using 2
      rw [dualPolyGenMatrix_apply, coeff_revPoly]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, ← ringEquiv_pow_add_apply]
    have hcd0 : ∀ i : Fin r, (up i).coeff d = 0 :=
      Fintype.linearIndependent_iff.mp hli_shift (fun i ↦ (up i).coeff d) hcomb
    rcases hne with ⟨i₀, hi₀⟩
    obtain ⟨i₁, _, hi₁_max⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
        (fun i : Fin r ↦ (up i).natDegree)
    have hd_eq : d = (up i₁).natDegree := hi₁_max
    have hup_i₁ : up i₁ ≠ 0 := by
      intro h0
      have hdeg0 : (up i₀).natDegree ≤ d :=
        Finset.le_sup (f := fun i : Fin r ↦ (up i).natDegree) (Finset.mem_univ i₀)
      have hd0 : d = 0 := by
        rw [hd_eq, h0]
        exact TauCeti.OreExtension.natDegree_zero
      rw [hd0] at hdeg0
      have hcoeff0 : (up i₀).coeff 0 = 0 := by
        have h := hcd0 i₀
        rwa [hd0] at h
      apply hi₀
      ext m
      rcases eq_or_ne m 0 with rfl | hm
      · exact hcoeff0.trans (SkewPolynomialRing.coeff_zero 0).symm
      · have hlt : (up i₀).natDegree < m := by omega
        exact (TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hlt).trans
          (SkewPolynomialRing.coeff_zero m).symm
    have hlead : (up i₁).leadingCoeff = 0 := by
      rw [SkewPolynomialRing.leadingCoeff_def, TauCeti.OreExtension.leadingCoeff_def]
      change (up i₁).coeff (up i₁).natDegree = 0
      have h := hcd0 i₁
      rwa [hd_eq] at h
    exact hup_i₁ (TauCeti.OreExtension.leadingCoeff_eq_zero.mp hlead)
  intro i
  have hmul0 : (SkewFractionField.ofPoly s : SkewFractionField F θ) * u i = 0 := by
    rw [hsu i, hup0 i, map_zero]
  exact (mul_eq_zero.mp hmul0).resolve_left hs0

/-- When $H_0 \in M_{r \times n}(F)$ has full row rank $r$, the left row span of
`dualPolyGenMatrix HT μperp` is a skew convolutional $[n, r]$ code. -/
theorem finrank_leftRowSpan_dualPolyGenMatrix {F : Type*} [Field F] {θ : F ≃+* F} {n r : ℕ}
    (HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)) (μperp : ℕ)
    (hH0 : LinearIndependent F (fun i : Fin r ↦ (coeffMatrix HT 0).transpose i)) :
    Module.finrank (SkewFractionField F θ)
        (leftRowSpan (ofPolyMatrix (dualPolyGenMatrix HT μperp))) = r :=
  IsGeneratorMatrix.finrank_eq
    ⟨rfl, linearIndependent_rows_dualPolyGenMatrix HT μperp hH0⟩

/-- Orthogonality of finite-weight causal words generated by $G(D)$ and the time-reversed
dual generator matrix $G^\perp(D)$ whenever $G(D) H^T(D) = 0$. -/
theorem wordInnerProd_eq_zero_of_mul_eq_zero {F : Type*} [Field F] {θ : F ≃+* F} {k n r : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)}
    {HT : Matrix (Fin n) (Fin r) (SkewPolynomialRing F θ)} {μperp : ℕ}
    (hGH : G * HT = 0) (hmem : memory HT ≤ μperp)
    {u : Fin k → SkewFractionField F θ} {w : Fin r → SkewFractionField F θ}
    (hvc : ∀ c, (Matrix.vecMul u (ofPolyMatrix G) c).IsCausal)
    (hvw : wordWeight (Matrix.vecMul u (ofPolyMatrix G)) < ⊤)
    (hwc : ∀ c, (Matrix.vecMul w (ofPolyMatrix (dualPolyGenMatrix HT μperp)) c).IsCausal)
    (hww : wordWeight (Matrix.vecMul w (ofPolyMatrix (dualPolyGenMatrix HT μperp))) < ⊤) :
    wordInnerProd (Matrix.vecMul u (ofPolyMatrix G))
      (Matrix.vecMul w (ofPolyMatrix (dualPolyGenMatrix HT μperp))) = 0 := by
  classical
  obtain ⟨vp, hvp⟩ := exists_ofPoly_vec_of_isCausal_of_wordWeight_lt_top hvc hvw
  obtain ⟨wperp, hwperp⟩ := exists_ofPoly_vec_of_isCausal_of_wordWeight_lt_top hwc hww
  have hvHT : ∀ i : Fin r, (∑ c : Fin n, vp c * HT c i) = 0 := by
    intro i
    apply SkewFractionField.ofPoly_injective
    rw [map_zero, map_sum]
    have hsum_eq :
        (∑ c : Fin n, SkewFractionField.ofPoly (vp c * HT c i)) =
          Matrix.vecMul u (ofPolyMatrix G * ofPolyMatrix HT) i := by
      rw [← Matrix.vecMul_vecMul]
      simp only [Matrix.vecMul, dotProduct, ofPolyMatrix_apply, map_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hvc_eq := congrArg (fun x : Fin n → SkewFractionField F θ ↦ x c) hvp
      simp only [Matrix.vecMul, dotProduct, ofPolyMatrix_apply] at hvc_eq
      rw [hvc_eq]
    have hGH_frac : ofPolyMatrix G * ofPolyMatrix HT = 0 := by
      ext a b
      simp only [Matrix.mul_apply, ofPolyMatrix_apply, Matrix.zero_apply, ← map_mul, ← map_sum]
      have hab := congrArg (fun M : Matrix (Fin k) (Fin r) (SkewPolynomialRing F θ) ↦ M a b) hGH
      simp only [Matrix.mul_apply, Matrix.zero_apply] at hab
      rw [hab, map_zero]
    rw [hsum_eq, hGH_frac, Matrix.vecMul_zero, Pi.zero_apply]
  obtain ⟨s, wp, hs_ne, hsw⟩ := SkewFractionField.exists_common_left_denom w
  have hs_wperp : ∀ c : Fin n,
      s * wperp c = ∑ i : Fin r, wp i * dualPolyGenMatrix HT μperp i c := by
    intro c
    apply SkewFractionField.ofPoly_injective
    rw [map_mul, map_sum]
    have hc_eq := congrArg (fun x : Fin n → SkewFractionField F θ ↦ x c) hwperp
    simp only [Matrix.vecMul, dotProduct, ofPolyMatrix_apply] at hc_eq
    rw [← hc_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, ← mul_assoc, hsw i]
  let A : ℕ := Finset.univ.sup fun c : Fin n ↦ (vp c).natDegree
  have hvp_le : ∀ c : Fin n, (vp c).natDegree ≤ A :=
    fun c ↦ Finset.le_sup (f := fun c : Fin n ↦ (vp c).natDegree) (Finset.mem_univ c)
  have hHT_le : ∀ c i, (HT c i).natDegree ≤ μperp :=
    fun c i ↦ le_trans (natDegree_le_memory HT c i) hmem
  let φ : SkewPolynomialRing F θ →+* SkewPolynomialRing F θ :=
    polyMapRingHom (θ ^ A) (theta_pow_comm θ A)
  have hrev_sum : ∀ i : Fin r,
      (∑ c : Fin n, φ (dualPolyGenMatrix HT μperp i c) * revPoly A (vp c)) = 0 := by
    intro i
    have h0 : revPoly (A + μperp) (∑ c : Fin n, vp c * HT c i) = 0 := by
      rw [hvHT i]
      ext j
      simp [coeff_revPoly]
    have hsum_rev :
        revPoly (A + μperp) (∑ c : Fin n, vp c * HT c i) =
          ∑ c : Fin n, revPoly (A + μperp) (vp c * HT c i) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty =>
        ext j
        simp [coeff_revPoly]
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, revPoly_add, ih, Finset.sum_insert ha]
    rw [hsum_rev] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact (revPoly_mul (hvp_le c) (hHT_le c i)).symm
  have hs_mul_sum :
      φ s * (∑ c : Fin n, φ (wperp c) * revPoly A (vp c)) = 0 := by
    rw [Finset.mul_sum]
    have hterm :
        (∑ c : Fin n, φ s * (φ (wperp c) * revPoly A (vp c))) =
          ∑ c : Fin n, ∑ i : Fin r,
            φ (wp i) * (φ (dualPolyGenMatrix HT μperp i c) * revPoly A (vp c)) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← mul_assoc, ← map_mul, hs_wperp c, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, mul_assoc]
    rw [hterm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum, hrev_sum i, mul_zero]
  have hφs_ne : φ s ≠ 0 := by
    intro h0
    apply hs_ne
    ext m
    have hm := congrArg (fun p : SkewPolynomialRing F θ ↦ p.coeff m) h0
    rw [coeff_polyMapRingHom, SkewPolynomialRing.coeff_zero] at hm
    simpa using (θ ^ A).injective (hm.trans (map_zero (θ ^ A)).symm)
  have hsum0 : (∑ c : Fin n, φ (wperp c) * revPoly A (vp c)) = 0 :=
    (mul_eq_zero.mp hs_mul_sum).resolve_left hφs_ne
  have hcoeffA :
      (∑ c : Fin n, φ (wperp c) * revPoly A (vp c)).coeff A =
        (0 : SkewPolynomialRing F θ).coeff A :=
    congrArg (fun p : SkewPolynomialRing F θ ↦ p.coeff A) hsum0
  rw [coeff_finset_sum, SkewPolynomialRing.coeff_zero] at hcoeffA
  have hinner :
      (θ ^ A) (∑ t ∈ Finset.range (A + 1),
        ∑ c : Fin n, (vp c).coeff t * (wperp c).coeff t) = 0 := by
    rw [Finset.sum_comm, map_sum]
    rw [← hcoeffA]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact (coeff_polyMap_mul_revPoly A (wperp c) (vp c)).symm
  have hsum_inner :
      (∑ t ∈ Finset.range (A + 1), ∑ c : Fin n, (vp c).coeff t * (wperp c).coeff t) = 0 :=
    (θ ^ A).injective (hinner.trans (map_zero (θ ^ A)).symm)
  rw [hvp, hwperp, wordInnerProd_ofPoly vp wperp (N := A + 1)
    (fun c ↦ Nat.lt_succ_of_le (hvp_le c))]
  exact hsum_inner

/-- Whenever $G(D) \in F[D; \theta]^{k \times n}$ generates an $[n, k]$ code $\mathcal{C}$ and
$H^T(D) \in F[D; \theta]^{n \times (n - k)}$ satisfies $G(D) H^T(D) = 0$ with $H_0$ of full row
rank $n - k$, the left row span of the time-reversed matrix
`dualPolyGenMatrix HT μperp` ($\mu^\perp \ge \mathrm{memory}(H^T)$) is a Euclidean dual code
$\mathcal{C}^\perp$ to $\mathcal{C}$. -/
theorem isDualSkewCode_leftRowSpan_dualPolyGenMatrix {F : Type*} [Field F] {θ : F ≃+* F}
    {k n : ℕ} (hk : k ≤ n) {C : SkewConvCode F θ n}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)}
    (hG : C.IsGeneratorMatrix (ofPolyMatrix G))
    {HT : Matrix (Fin n) (Fin (n - k)) (SkewPolynomialRing F θ)} {μperp : ℕ}
    (hGH : G * HT = 0) (hmem : memory HT ≤ μperp)
    (hH0 : LinearIndependent F (fun i : Fin (n - k) ↦ (coeffMatrix HT 0).transpose i)) :
    IsDualSkewCode C (leftRowSpan (ofPolyMatrix (dualPolyGenMatrix HT μperp))) := by
  refine ⟨?_, ?_⟩
  · rw [hG.finrank_eq, finrank_leftRowSpan_dualPolyGenMatrix HT μperp hH0]
    omega
  · intro v hv v' hv' hvc hwc hvw hww
    rw [← hG.1, mem_leftRowSpan_iff] at hv
    rw [mem_leftRowSpan_iff] at hv'
    rcases hv with ⟨u, rfl⟩
    rcases hv' with ⟨w, rfl⟩
    exact wordInnerProd_eq_zero_of_mul_eq_zero hGH hmem hvc hvw hwc hww

end DualConstruction

end PaperLib.SkewConvCode
