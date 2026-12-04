module

public import PaperLib.NumberTheory.ModularForms.DeligneRamanujan.KugaSatoCohomology
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.NumberTheory.ModularForms.DeligneRamanujan.FrobeniusWeights

open scoped BigOperators
open PaperLib.NumberTheory.ModularForms.DeligneRamanujan.KugaSatoCohomology

/-!
# Frobenius Eigenvalues, Lefschetz Pencil Weights, and Deligne Purity

This module formalizes the core spectral and cohomological mechanisms of Deligne's Weil-I purity
argument for smooth projective varieties over finite fields and its application to Kuga-Sato
varieties and modular forms:

1. **Frobenius Spectra & Cohomological Operations**: Finite eigenvalue multisets
(`FrobeniusSpectrum`)
   modeling geometric Frobenius actions on $\ell$-adic cohomology, equipped with tensor products
   (Künneth), tensor powers, complex conjugation (Rankin-Selberg), direct sums, and symmetric
   powers linked to `KugaSatoCohomology.symPowerMatrix`.
2. **Even-Power Trace Positivity & Spectral Radius Extraction**: Positivity of $2m$-th tensor-power
   traces over a Lefschetz pencil fiber family, an algebraic annihilating-polynomial extraction
   of individual Frobenius eigenvalue bounds from power-sum growth, and the tensor-power limit
   yielding sharp Weil upper weight bounds.
3. **Deligne Weil-I & Rankin-Selberg Purity**: Combining upper weight bounds with Poincaré duality
   to obtain exact purity of weight $w$.
4. **Application to Kuga-Sato Varieties $W_{k-2}$**: Weight-$(k-2)$ purity on symmetric power
   fiber cohomology, weight-$(k-1)$ purity on middle $\ell$-adic cohomology $H^{k-1}(W_{k-2})$,
   the Ramanujan-Petersson and symmetric-power Hecke bounds on modular eigencomponents, and the
   symmetric-power growth converse criterion.
-/

/-! ### 1. Frobenius Spectra and Cohomological Operations -/

/-- The spectrum of geometric Frobenius acting on a finite-dimensional $\ell$-adic cohomology group
after choosing an embedding $\overline{\mathbb{Q}}_\ell \hookrightarrow \mathbb{C}$. -/
structure FrobeniusSpectrum where
  /-- The Betti number (dimension of the cohomology group). -/
  dim : ℕ
  /-- The tuple of Frobenius eigenvalues in $\mathbb{C}$. -/
  eigs : Fin dim → ℂ

namespace FrobeniusSpectrum

/-- The trace of the $n$-th iterate of geometric Frobenius:
$\operatorname{Tr}(F^n \mid S) = \sum_{i} \alpha_i^n$. -/
def frobTrace (S : FrobeniusSpectrum) (n : ℕ) : ℂ :=
  ∑ i : Fin S.dim, S.eigs i ^ n

/-- Purity of weight $w$ relative to base field size $q$: every Frobenius eigenvalue satisfies
$\|\alpha_i\| = \sqrt{q^w} = q^{w/2}$. -/
def IsPure (S : FrobeniusSpectrum) (q : ℝ) (w : ℕ) : Prop :=
  ∀ i : Fin S.dim, ‖S.eigs i‖ = Real.sqrt (q ^ w)

/-- Upper weight bound of weight $w$ relative to $q$: every Frobenius eigenvalue satisfies
$\|\alpha_i\| \le \sqrt{q^w} = q^{w/2}$. -/
def HasWeightBound (S : FrobeniusSpectrum) (q : ℝ) (w : ℕ) : Prop :=
  ∀ i : Fin S.dim, ‖S.eigs i‖ ≤ Real.sqrt (q ^ w)

/-- Poincaré duality of weight $w$ relative to $q$ (allowing a unitary central character):
there is a permutation $\sigma$ pairing eigenvalues so that $\|\alpha_i \alpha_{\sigma(i)}\|
    = q^w$. -/
def HasPoincareDuality (S : FrobeniusSpectrum) (q : ℝ) (w : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin S.dim), ∀ i : Fin S.dim, ‖S.eigs i * S.eigs (σ i)‖ = q ^ w

/-- A 2-dimensional Frobenius spectrum with eigenvalues $\alpha, \beta$ (e.g. $H^1(E)$ of an
elliptic curve or a 2-dimensional modular eigencomponent). -/
def ofPair (α β : ℂ) : FrobeniusSpectrum :=
  ⟨2, ![α, β]⟩

/-- The $r$-th symmetric power Frobenius spectrum associated to a 2-dimensional spectrum with
eigenvalues $\alpha, \beta$, having eigenvalues $\alpha^{r-j}\beta^j$ for $0 \le j \le r$. -/
def symPower (α β : ℂ) (r : ℕ) : FrobeniusSpectrum :=
  ⟨r + 1, fun i => α ^ (r - i.1) * β ^ i.1⟩

/-- The complex-conjugate Frobenius spectrum $\overline{S}$ (used in the Rankin-Selberg
construction $S \otimes \overline{S}$). -/
def conj (S : FrobeniusSpectrum) : FrobeniusSpectrum :=
  ⟨S.dim, fun i => starRingEnd ℂ (S.eigs i)⟩

/-- The Künneth tensor product $S \otimes T$ of two Frobenius spectra. -/
def tensorProd (S T : FrobeniusSpectrum) : FrobeniusSpectrum :=
  ⟨S.dim * T.dim, fun k =>
    S.eigs (finProdFinEquiv.symm k).1 * T.eigs (finProdFinEquiv.symm k).2⟩

/-- The $m$-fold tensor power $S^{\otimes m}$ of a Frobenius spectrum. -/
def tensorPow (S : FrobeniusSpectrum) : ℕ → FrobeniusSpectrum
  | 0 => ⟨1, fun _ => 1⟩
  | m + 1 => (S.tensorPow m).tensorProd S

/-- The direct sum $S \oplus T$ of two Frobenius spectra. -/
def directSum (S T : FrobeniusSpectrum) : FrobeniusSpectrum :=
  ⟨S.dim + T.dim, fun k => (finSumFinEquiv.symm k).elim S.eigs T.eigs⟩

end FrobeniusSpectrum

/-- The trace of $F^n$ on a tensor product spectrum $S \otimes T$ is the product of traces. -/
lemma frobTrace_tensorProd (S T : FrobeniusSpectrum) (n : ℕ) :
    (S.tensorProd T).frobTrace n = S.frobTrace n * T.frobTrace n := by
  unfold FrobeniusSpectrum.frobTrace FrobeniusSpectrum.tensorProd
  dsimp only
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, mul_pow]
  rw [← Finset.sum_mul_sum]

/-- The trace of $F^n$ on the $m$-th tensor power $S^{\otimes m}$ is the $m$-th power
of the trace. -/
lemma frobTrace_tensorPow (S : FrobeniusSpectrum) (m n : ℕ) :
    (S.tensorPow m).frobTrace n = S.frobTrace n ^ m := by
  induction m with
  | zero =>
    simp [FrobeniusSpectrum.tensorPow, FrobeniusSpectrum.frobTrace]
    rfl
  | succ m ih =>
    rw [FrobeniusSpectrum.tensorPow, frobTrace_tensorProd, ih, pow_succ]

/-- Rankin-Selberg trace positivity: the trace of $F^n$ on $(S \otimes \overline{S})^{\otimes k}$
equals $\|\operatorname{Tr}(F^n \mid S)\|^{2k} \ge 0$. -/
lemma frobTrace_rankinSelberg_pow (S : FrobeniusSpectrum) (k n : ℕ) :
    ((S.tensorProd S.conj).tensorPow k).frobTrace n =
      ((‖S.frobTrace n‖ ^ (2 * k) : ℝ) : ℂ) := by
  rw [frobTrace_tensorPow, frobTrace_tensorProd]
  have hconj : S.conj.frobTrace n = starRingEnd ℂ (S.frobTrace n) := by
    dsimp only [FrobeniusSpectrum.frobTrace, FrobeniusSpectrum.conj]
    simp only [map_sum, map_pow]
  rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rw [← pow_mul]

/-- The trace of $F^n$ on a direct sum spectrum $S \oplus T$ is the sum of traces. -/
lemma frobTrace_directSum (S T : FrobeniusSpectrum) (n : ℕ) :
    (S.directSum T).frobTrace n = S.frobTrace n + T.frobTrace n := by
  dsimp only [FrobeniusSpectrum.frobTrace, FrobeniusSpectrum.directSum]
  rw [← finSumFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-! ### 2. Lefschetz-Pencil Even-Power Positivity & Spectral Radius Extraction -/

/-- Even-power trace positivity on a Lefschetz pencil fiber family: when every fiber $F(x)$ has
real Frobenius trace at level $n$, the $2k$-th power of the trace norm at any distinguished fiber
$x_0$ is bounded above by the total $2k$-th tensor-power trace summed over all fibers. -/
lemma lefschetz_even_power_positivity {ι : Type*} [Fintype ι]
    (F : ι → FrobeniusSpectrum) (x₀ : ι) (k n : ℕ)
    (hreal : ∀ x : ι, ∃ r : ℝ, (F x).frobTrace n = (r : ℂ)) :
    ‖(F x₀).frobTrace n‖ ^ (2 * k) ≤
      (∑ x : ι, ((F x).tensorPow (2 * k)).frobTrace n).re := by
  have hterm : ∀ x : ι, (((F x).tensorPow (2 * k)).frobTrace n).re =
      ‖(F x).frobTrace n‖ ^ (2 * k) := by
    intro x
    obtain ⟨r, hr⟩ := hreal x
    rw [frobTrace_tensorPow, hr, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]
  rw [Complex.re_sum]
  simp_rw [hterm]
  exact Finset.single_le_sum (f := fun x => ‖(F x).frobTrace n‖ ^ (2 * k))
    (fun x _ => by positivity) (Finset.mem_univ x₀)

private lemma exists_eig_tensorPow_diag (S : FrobeniusSpectrum) (m : ℕ) (i : Fin S.dim) :
    ∃ j : Fin (S.tensorPow m).dim, (S.tensorPow m).eigs j = S.eigs i ^ m := by
  induction m with
  | zero =>
    exact ⟨(0 : Fin 1), by simp [FrobeniusSpectrum.tensorPow]⟩
  | succ m ih =>
    rcases ih with ⟨j, hj⟩
    refine ⟨finProdFinEquiv (j, i), ?_⟩
    simp [FrobeniusSpectrum.tensorPow, FrobeniusSpectrum.tensorProd, hj, pow_succ]

private lemma frobTrace_eq_sum_image (S : FrobeniusSpectrum) (n : ℕ) :
    S.frobTrace n =
      ∑ lam ∈ Finset.univ.image S.eigs,
        ((Finset.univ.filter (fun i : Fin S.dim => S.eigs i = lam)).card : ℂ) * lam ^ n := by
  rw [FrobeniusSpectrum.frobTrace,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image S.eigs) (g := S.eigs)
      (fun i hi => Finset.mem_image_of_mem S.eigs hi)]
  refine Finset.sum_congr rfl fun lam _ => ?_
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin S.dim => S.eigs i = lam), S.eigs i ^ n
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin S.dim => S.eigs i = lam), lam ^ n :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = ((Finset.univ.filter (fun i : Fin S.dim => S.eigs i = lam)).card : ℂ) * lam ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma annihilating_poly_extracts_eig (S : FrobeniusSpectrum) (i₀ : Fin S.dim) :
    ∃ (Q : Polynomial ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ n : ℕ,
        ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * S.frobTrace (n + j) =
          c * (S.eigs i₀) ^ n := by
  set lam₀ := S.eigs i₀
  set im := Finset.univ.image S.eigs
  set Q : Polynomial ℂ := ∏ lam ∈ im.erase lam₀, (Polynomial.X - Polynomial.C lam)
  set m₀ := (Finset.univ.filter (fun i : Fin S.dim => S.eigs i = lam₀)).card
  refine ⟨Q, (m₀ : ℂ) * Q.eval lam₀, ?_, ?_⟩
  · have hm₀ : 0 < m₀ :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hQ₀ : Q.eval lam₀ ≠ 0 := by
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun lam hlam =>
        sub_ne_zero.mpr (Finset.ne_of_mem_erase hlam).symm
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm₀.ne') hQ₀
  · intro n
    simp_rw [frobTrace_eq_sum_image, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ lam ∈ im,
        ∑ j ∈ Finset.range (Q.natDegree + 1),
          Q.coeff j *
            (((Finset.univ.filter (fun i : Fin S.dim => S.eigs i = lam)).card : ℂ) *
              lam ^ (n + j)) =
        ((Finset.univ.filter (fun i : Fin S.dim => S.eigs i = lam)).card : ℂ) *
          Q.eval lam * lam ^ n := by
      intro lam _
      have hpow : ∀ j,
          Q.coeff j *
            (((Finset.univ.filter (fun i : Fin S.dim => S.eigs i = lam)).card : ℂ) *
              lam ^ (n + j)) =
          ((Finset.univ.filter (fun i : Fin S.dim => S.eigs i = lam)).card : ℂ) *
            lam ^ n * (Q.coeff j * lam ^ j) := by
        intro j
        rw [pow_add]
        ring
      simp_rw [hpow, ← Finset.mul_sum, ← Polynomial.eval_eq_sum_range]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hlam₀_mem : lam₀ ∈ im := Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
    rw [← Finset.add_sum_erase _ _ hlam₀_mem]
    have hzero : ∀ lam ∈ im.erase lam₀,
        ((Finset.univ.filter (fun i : Fin S.dim => S.eigs i = lam)).card : ℂ) *
          Q.eval lam * lam ^ n = 0 := by
      intro lam hlam
      have hQlam : Q.eval lam = 0 := by
        simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
        exact Finset.prod_eq_zero hlam (sub_self lam)
      rw [hQlam, mul_zero, zero_mul]
    rw [Finset.sum_eq_zero hzero, add_zero]

private lemma norm_le_of_mul_pow_le {A K x R : ℝ}
    (hA : 0 < A) (_hK : 0 ≤ K) (_hx : 0 ≤ x) (hR : 0 ≤ R)
    (h : ∀ n : ℕ, 1 ≤ n → A * x ^ n ≤ K * R ^ n) :
    x ≤ R := by
  by_contra hlt
  push Not at hlt
  rcases hR.eq_or_lt with rfl | hRpos
  · have h1 := h 1 le_rfl
    simp only [pow_one, mul_zero] at h1
    nlinarith
  · set d := (x - R) / R
    have hd : 0 < d := div_pos (sub_pos.mpr hlt) hRpos
    obtain ⟨n, hn⟩ := exists_nat_gt ((K / A) / d)
    have hbound := h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have hpow : (1 + d) ^ (n + 1) ≤ K / A := by
      have h1d : 1 + d = x / R := by
        simp only [d]
        field_simp [hRpos.ne']
        ring
      rw [h1d, div_pow, div_le_div_iff₀ (pow_pos hRpos _) hA, mul_comm]
      exact hbound
    have hbern : 1 + ((n + 1 : ℕ) : ℝ) * d ≤ (1 + d) ^ (n + 1) :=
      one_add_mul_le_pow (by linarith) (n + 1)
    have hgt : K / A < ((n + 1 : ℕ) : ℝ) * d := by
      have hn' : (K / A) / d < ((n + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact (div_lt_iff₀ hd).mp hn'
    linarith

/-- Power-sum spectral radius theorem: if the Frobenius traces of $S$ satisfy
$\|\operatorname{Tr}(F^n \mid S)\| \le C R^n$ for all $n \ge 1$, then every individual Frobenius
eigenvalue satisfies $\|\alpha_i\| \le R$. -/
theorem eigenvalue_bound_of_frobTrace_growth (S : FrobeniusSpectrum) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖S.frobTrace n‖ ≤ C * R ^ n) :
    ∀ i : Fin S.dim, ‖S.eigs i‖ ≤ R := by
  intro i
  obtain ⟨Q, c, hc, hQ⟩ := annihilating_poly_extracts_eig S i
  set K : ℝ := ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * C * R ^ j
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => by positivity
  refine norm_le_of_mul_pow_le (norm_pos_iff.mpr hc) hK (norm_nonneg _) hR fun n hn => ?_
  calc ‖c‖ * ‖S.eigs i‖ ^ n
      = ‖c * (S.eigs i) ^ n‖ := by rw [norm_mul, norm_pow]
    _ = ‖∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * S.frobTrace (n + j)‖ := by rw [← hQ n]
    _ ≤ ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j * S.frobTrace (n + j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (C * R ^ (n + j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound (n + j) (by omega)) (norm_nonneg _)
    _ = K * R ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]
        ring

private lemma le_sqrt_of_even_pow_le {x q B : ℝ} {w : ℕ}
    (_hx : 0 ≤ x) (hq : 0 < q) (hB : 0 ≤ B)
    (h : ∀ k : ℕ, 1 ≤ k → x ^ (2 * k) ≤ B * (q ^ w) ^ k) :
    x ≤ Real.sqrt (q ^ w) := by
  apply Real.le_sqrt_of_sq_le
  exact norm_le_of_mul_pow_le one_pos hB (sq_nonneg x) (pow_nonneg hq.le w) fun k hk => by
    rw [one_mul, ← pow_mul]
    exact h k hk

/-- Deligne's tensor-power weight bound: if for every $k \ge 1$ the $2k$-th power of the Frobenius
trace grows at most like $C_k (B (q^w)^k)^n$ (for a fixed shift constant $B \ge 0$ independent of
$k$ and $n$), then $S$ satisfies the sharp Weil upper weight bound $\|\alpha_i\| \le \sqrt{q^w}$. -/
theorem weight_bound_of_even_power_trace_growth (S : FrobeniusSpectrum) {q B : ℝ} {w : ℕ}
    (hq : 0 < q) (hB : 0 ≤ B)
    (hbound : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n → ‖S.frobTrace n‖ ^ (2 * k) ≤ C * (B * (q ^ w) ^ k) ^ n) :
    S.HasWeightBound q w := by
  intro i
  apply le_sqrt_of_even_pow_le (norm_nonneg _) hq hB
  intro k hk
  obtain ⟨C, hC, hCn⟩ := hbound k hk
  have hR : 0 ≤ B * (q ^ w) ^ k := by positivity
  have htrace : ∀ n : ℕ, 1 ≤ n →
      ‖(S.tensorPow (2 * k)).frobTrace n‖ ≤ C * (B * (q ^ w) ^ k) ^ n := by
    intro n hn
    rw [frobTrace_tensorPow, norm_pow]
    exact hCn n hn
  obtain ⟨j, hj⟩ := exists_eig_tensorPow_diag S (2 * k) i
  have heig := eigenvalue_bound_of_frobTrace_growth (S.tensorPow (2 * k)) hC hR htrace j
  rw [hj, norm_pow] at heig
  exact heig

/-! ### 3. Deligne's Weil-I Purity and Rankin-Selberg Purity -/

/-- Upper weight bound plus Poincaré duality implies exact purity of weight $w$. -/
theorem weight_purity_of_weightBound_and_poincare (S : FrobeniusSpectrum) {q : ℝ} {w : ℕ}
    (hq : 0 < q) (hbound : S.HasWeightBound q w) (hpd : S.HasPoincareDuality q w) :
    S.IsPure q w := by
  obtain ⟨σ, hσ⟩ := hpd
  intro i
  have h1 : ‖S.eigs i‖ ≤ Real.sqrt (q ^ w) := hbound i
  have h2 : ‖S.eigs (σ i)‖ ≤ Real.sqrt (q ^ w) := hbound (σ i)
  have hprod : ‖S.eigs i‖ * ‖S.eigs (σ i)‖ = q ^ w := by
    simpa [norm_mul] using hσ i
  have hsq : Real.sqrt (q ^ w) * Real.sqrt (q ^ w) = q ^ w :=
    Real.mul_self_sqrt (pow_nonneg hq.le w)
  have hsqrt_pos : 0 < Real.sqrt (q ^ w) := Real.sqrt_pos.mpr (pow_pos hq w)
  have hnn1 : 0 ≤ ‖S.eigs i‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖S.eigs (σ i)‖ := norm_nonneg _
  nlinarith

/-- Deligne's Weil-I purity theorem via Lefschetz pencil even-power positivity:
if $S$ satisfies Poincaré duality of weight $w$ and embeds for every tensor power $2k$ and level $n$
into a Lefschetz pencil fiber family with real fiber traces whose total $2k$-th tensor-power trace
grows at most like $C_k (B (q^w)^k)^n$, then $S$ is pure of weight $w$. -/
theorem deligne_weil_purity_of_lefschetz_pencil (S : FrobeniusSpectrum) {q B : ℝ} {w : ℕ}
    (hq : 0 < q) (hB : 0 ≤ B)
    (hpd : S.HasPoincareDuality q w)
    (hpencil : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (d : ℕ) (F : Fin d → FrobeniusSpectrum) (x₀ : Fin d),
        F x₀ = S ∧
        (∀ x : Fin d, ∃ r : ℝ, (F x).frobTrace n = (r : ℂ)) ∧
        (∑ x : Fin d, ((F x).tensorPow (2 * k)).frobTrace n).re ≤ C * (B * (q ^ w) ^ k) ^ n) :
    S.IsPure q w := by
  refine weight_purity_of_weightBound_and_poincare S hq ?_ hpd
  refine weight_bound_of_even_power_trace_growth S hq hB fun k hk => ?_
  obtain ⟨C, hC, hCn⟩ := hpencil k hk
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨d, F, x₀, hx₀, hreal, hsum⟩ := hCn n hn
  have hpos := lefschetz_even_power_positivity F x₀ k n hreal
  rw [hx₀] at hpos
  exact hpos.trans hsum

/-- Rankin-Selberg purity theorem: if $S$ satisfies Poincaré duality of weight $w$ and the
Rankin-Selberg tensor powers $(S \otimes \overline{S})^{\otimes k}$ obey the trace growth bound
$\|\operatorname{Tr}(F^n \mid (S \otimes \overline{S})^{\otimes k})\| \le C_k (B (q^w)^k)^n$ for
all $k \ge 1$, then $S$ is pure of weight $w$. -/
theorem rankin_selberg_purity (S : FrobeniusSpectrum) {q B : ℝ} {w : ℕ}
    (hq : 0 < q) (hB : 0 ≤ B)
    (hpd : S.HasPoincareDuality q w)
    (hrs : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖((S.tensorProd S.conj).tensorPow k).frobTrace n‖ ≤ C * (B * (q ^ w) ^ k) ^ n) :
    S.IsPure q w := by
  refine weight_purity_of_weightBound_and_poincare S hq ?_ hpd
  refine weight_bound_of_even_power_trace_growth S hq hB fun k hk => ?_
  obtain ⟨C, hC, h⟩ := hrs k hk
  refine ⟨C, hC, fun n hn => ?_⟩
  have h1 := h n hn
  rw [frobTrace_rankinSelberg_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at h1
  exact h1

/-! ### 4. Application to Kuga-Sato Varieties $W_{k-2}$ and Modular Forms -/

/-- The Frobenius trace of $F^n$ on the $r$-th symmetric power spectrum agrees with the matrix
trace of `KugaSatoCohomology.symPowerMatrix r` on $\operatorname{diag}(\alpha^n, \beta^n)$. -/
lemma frobTrace_symPower_pow_eq_matrix_trace (α β : ℂ) (r n : ℕ) :
    (FrobeniusSpectrum.symPower α β r).frobTrace n =
      Matrix.trace (symPowerMatrix r (Matrix.diagonal ![α ^ n, β ^ n])) := by
  rw [trace_symPowerMatrix_diagonal]
  dsimp only [FrobeniusSpectrum.frobTrace, FrobeniusSpectrum.symPower]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, pow_right_comm α, pow_right_comm β]

/-- Purity and Poincaré duality on the Kuga-Sato fiber cohomology $\operatorname{Sym}^{k-2} H^1(E)$:
if an elliptic fiber $E/\mathbb{F}_p$ has Hasse-Weil pure weight-$1$ Frobenius eigenvalues
$\alpha, \beta$ with $\alpha \beta = p$, then $\operatorname{Sym}^{k-2} H^1(E)$ is pure of weight
$k - 2$, satisfies Poincaré duality of weight $k - 2$, and has determinant $p^{(k-2)(k-1)/2}$. -/
theorem kugaSato_fiber_symPower_purity (p k : ℕ) (α β : ℂ) (hk : 2 ≤ k)
    (hpure : (FrobeniusSpectrum.ofPair α β).IsPure p 1) (hprod : α * β = (p : ℂ)) :
    (FrobeniusSpectrum.symPower α β (k - 2)).IsPure p (k - 2) ∧
      (FrobeniusSpectrum.symPower α β (k - 2)).HasPoincareDuality p (k - 2) ∧
      Matrix.det (symPowerMatrix (k - 2) (Matrix.diagonal ![α, β])) =
        (p : ℂ) ^ ((k - 2) * (k - 1) / 2) := by
  have hα : ‖α‖ = Real.sqrt (p : ℝ) := by
    simpa [FrobeniusSpectrum.ofPair, FrobeniusSpectrum.IsPure] using hpure (0 : Fin 2)
  have hβ : ‖β‖ = Real.sqrt (p : ℝ) := by
    simpa [FrobeniusSpectrum.ofPair, FrobeniusSpectrum.IsPure] using hpure (1 : Fin 2)
  have hp : (FrobeniusSpectrum.symPower α β (k - 2)).IsPure (p : ℝ) (k - 2) := by
    intro i
    dsimp only [FrobeniusSpectrum.symPower]
    rw [norm_mul, norm_pow, norm_pow, hα, hβ, ← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt (p : ℝ) ^ (k - 2))]
    congr 1
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
  refine ⟨hp, ⟨⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩, fun i => ?_⟩, ?_⟩
  · rw [norm_mul, hp i, hp _, Real.mul_self_sqrt (by positivity)]
  · rw [det_symPowerMatrix_diagonal, hprod]
    have hsub : k - 2 + 1 = k - 1 := by omega
    rw [hsub]

/-- Purity of weight $k - 1$ on the middle $\ell$-adic cohomology $H^{k-1}(W_{k-2})$ of a
Kuga-Sato variety over $\mathbb{F}_p$: Poincaré duality of weight $k - 1$ together with the
Deligne even-power trace bound yields exact weight-$(k-1)$ purity and the Weil trace estimate. -/
theorem kugaSato_middle_cohomology_purity {p k : ℕ} {B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (S : FrobeniusSpectrum)
    (hpd : S.HasPoincareDuality p (k - 1))
    (htrace : ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖S.frobTrace n‖ ^ (2 * m) ≤ C * (B * ((p : ℝ) ^ (k - 1)) ^ m) ^ n) :
    S.IsPure p (k - 1) ∧
      ∀ n : ℕ, ‖S.frobTrace n‖ ≤ (S.dim : ℝ) * (Real.sqrt ((p : ℝ) ^ (k - 1))) ^ n := by
  have hp' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hwb : S.HasWeightBound (p : ℝ) (k - 1) :=
    weight_bound_of_even_power_trace_growth S hp' hB htrace
  have hpure : S.IsPure (p : ℝ) (k - 1) :=
    weight_purity_of_weightBound_and_poincare S hp' hwb hpd
  refine ⟨hpure, fun n => ?_⟩
  calc ‖S.frobTrace n‖
      = ‖∑ i : Fin S.dim, S.eigs i ^ n‖ := rfl
    _ ≤ ∑ i : Fin S.dim, ‖S.eigs i ^ n‖ := norm_sum_le _ _
    _ = ∑ i : Fin S.dim, ‖S.eigs i‖ ^ n := by simp only [norm_pow]
    _ = ∑ _i : Fin S.dim, (Real.sqrt ((p : ℝ) ^ (k - 1))) ^ n := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hpure i]
    _ = (S.dim : ℝ) * (Real.sqrt ((p : ℝ) ^ (k - 1))) ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Consequences of weight-$(k-1)$ purity on a 2-dimensional modular eigencomponent
$V_f \hookrightarrow H^{k-1}(W_{k-2})$: exact purity of the Frobenius eigenvalues $\alpha, \beta$,
the Ramanujan-Petersson bound $\|a_p\| \le 2 p^{(k-1)/2}$, and symmetric-power purity with Hecke
trace bounds $\|\operatorname{Tr}(\operatorname{Sym}^r(F_p))\| \le (r + 1) p^{r(k-1)/2}$. -/
theorem modular_eigencomponent_purity_and_ramanujan (p k : ℕ) (α β a : ℂ)
    {S : FrobeniusSpectrum} (hsum : α + β = a) (hS : S.IsPure p (k - 1))
    (hα : ∃ i : Fin S.dim, S.eigs i = α) (hβ : ∃ j : Fin S.dim, S.eigs j = β) :
    (FrobeniusSpectrum.ofPair α β).IsPure p (k - 1) ∧
      ‖a‖ ≤ 2 * Real.sqrt ((p : ℝ) ^ (k - 1)) ∧
      ∀ r : ℕ,
        (FrobeniusSpectrum.symPower α β r).IsPure p (r * (k - 1)) ∧
          ‖Matrix.trace (symPowerMatrix r (Matrix.diagonal ![α, β]))‖ ≤
            ((r + 1 : ℕ) : ℝ) * Real.sqrt ((p : ℝ) ^ (r * (k - 1))) := by
  obtain ⟨i, hi⟩ := hα
  obtain ⟨j, hj⟩ := hβ
  have hαn : ‖α‖ = Real.sqrt ((p : ℝ) ^ (k - 1)) := by
    rw [← hi]
    exact hS i
  have hβn : ‖β‖ = Real.sqrt ((p : ℝ) ^ (k - 1)) := by
    rw [← hj]
    exact hS j
  refine ⟨?_, ?_, ?_⟩
  · intro idx
    fin_cases idx
    · simpa [FrobeniusSpectrum.ofPair] using hαn
    · simpa [FrobeniusSpectrum.ofPair] using hβn
  · rw [← hsum]
    calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le α β
      _ = 2 * Real.sqrt ((p : ℝ) ^ (k - 1)) := by rw [hαn, hβn]; ring
  · intro r
    have hsym : (FrobeniusSpectrum.symPower α β r).IsPure p (r * (k - 1)) := by
      intro idx
      dsimp only [FrobeniusSpectrum.symPower]
      rw [norm_mul, norm_pow, norm_pow, hαn, hβn, ← pow_add,
        Nat.sub_add_cancel (Nat.le_of_lt_succ idx.2),
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt ((p : ℝ) ^ (k - 1)) ^ r)]
      congr 1
      rw [pow_right_comm, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm]
    refine ⟨hsym, ?_⟩
    have htr : Matrix.trace (symPowerMatrix r (Matrix.diagonal ![α, β])) =
        (FrobeniusSpectrum.symPower α β r).frobTrace 1 := by
      simpa only [pow_one] using (frobTrace_symPower_pow_eq_matrix_trace α β r 1).symm
    rw [htr]
    dsimp only [FrobeniusSpectrum.frobTrace]
    calc ‖∑ idx : Fin (r + 1), (FrobeniusSpectrum.symPower α β r).eigs idx ^ 1‖
        ≤ ∑ idx : Fin (r + 1), ‖(FrobeniusSpectrum.symPower α β r).eigs idx ^ 1‖ :=
          norm_sum_le _ _
      _ = ∑ _idx : Fin (r + 1), Real.sqrt ((p : ℝ) ^ (r * (k - 1))) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [pow_one]
          exact hsym idx
      _ = ((r + 1 : ℕ) : ℝ) * Real.sqrt ((p : ℝ) ^ (r * (k - 1))) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- Symmetric-power growth criterion for weight-$(k-1)$ purity: if $\alpha \beta = u p^{k-1}$ with
$\|u\| = 1$ and for every radius $R > p^{(k-1)/2}$ the symmetric-power traces satisfy
$\|\operatorname{Tr}(\operatorname{Sym}^r(\operatorname{diag}(\alpha, \beta)))\| \le C R^r$,
then $(\alpha, \beta)$ is pure of weight $k - 1$. -/
theorem purity_of_symPower_trace_growth (p k : ℕ) (α β : ℂ) {u : ℂ}
    (hp : 0 < p) (hu : ‖u‖ = 1) (hprod : α * β = u * ((p : ℝ) ^ (k - 1) : ℂ))
    (hgrowth : ∀ R : ℝ, Real.sqrt ((p : ℝ) ^ (k - 1)) < R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
        ‖Matrix.trace (symPowerMatrix r (Matrix.diagonal ![α, β]))‖ ≤ C * R ^ r) :
    (FrobeniusSpectrum.ofPair α β).IsPure p (k - 1) := by
  have hp' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hnorm_prod : ‖α‖ * ‖β‖ = (p : ℝ) ^ (k - 1) := by
    rw [← norm_mul, hprod, norm_mul, hu, one_mul]
    simp
  have hgeom : ∀ r : ℕ,
      (α - β) * Matrix.trace (symPowerMatrix r (Matrix.diagonal ![α, β])) =
        α ^ (r + 1) - β ^ (r + 1) := by
    have hsum : ∀ r : ℕ,
        (α - β) * ∑ i : Fin (r + 1), α ^ (r - i.1) * β ^ i.1 =
          α ^ (r + 1) - β ^ (r + 1) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
        have hsplit : ∑ i : Fin (r + 1), α ^ (r + 1 - i.1) * β ^ i.1 =
            α * ∑ i : Fin (r + 1), α ^ (r - i.1) * β ^ i.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : r + 1 - i.1 = (r - i.1) + 1 := by omega
          rw [hi, pow_succ]
          ring
        rw [hsplit]
        calc (α - β) * (α * (∑ i : Fin (r + 1), α ^ (r - i.1) * β ^ i.1) + β ^ (r + 1))
            = α * ((α - β) * ∑ i : Fin (r + 1), α ^ (r - i.1) * β ^ i.1) +
                (α - β) * β ^ (r + 1) := by ring
          _ = α * (α ^ (r + 1) - β ^ (r + 1)) + (α - β) * β ^ (r + 1) := by rw [ih]
          _ = α ^ (r + 2) - β ^ (r + 2) := by ring
    intro r
    have htr : Matrix.trace (symPowerMatrix r (Matrix.diagonal ![α, β])) =
        ∑ i : Fin (r + 1), α ^ (r - i.1) * β ^ i.1 := by
      have h := frobTrace_symPower_pow_eq_matrix_trace α β r 1
      simp only [pow_one, FrobeniusSpectrum.frobTrace, FrobeniusSpectrum.symPower] at h
      exact h.symm
    rw [htr]
    exact hsum r
  have hdiff : ∀ R : ℝ, Real.sqrt ((p : ℝ) ^ (k - 1)) < R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ‖α ^ (r + 1) - β ^ (r + 1)‖ ≤ C * R ^ r := by
    intro R hR
    obtain ⟨C, hC, hCr⟩ := hgrowth R hR
    refine ⟨‖α - β‖ * C, by positivity, fun r => ?_⟩
    rw [← hgeom r, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCr r) (norm_nonneg _)
  have hle : ∀ (x y : ℂ), ‖x‖ * ‖y‖ = (p : ℝ) ^ (k - 1) →
      (∀ R : ℝ, Real.sqrt ((p : ℝ) ^ (k - 1)) < R →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ‖x ^ (r + 1) - y ^ (r + 1)‖ ≤ C * R ^ r) →
      ‖x‖ ≤ Real.sqrt ((p : ℝ) ^ (k - 1)) := by
    intro x y hxy hxy_diff
    set s := Real.sqrt ((p : ℝ) ^ (k - 1))
    by_contra hlt
    push Not at hlt
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (pow_pos hp' _)
    have hs_sq : s * s = (p : ℝ) ^ (k - 1) := Real.mul_self_sqrt (by positivity)
    have hy_lt : ‖y‖ < s := by nlinarith [norm_nonneg y]
    set R := (s + ‖x‖) / 2 with hR_def
    have hs_lt_R : s < R := by linarith
    have hR_lt_x : R < ‖x‖ := by linarith
    have hR_pos : 0 < R := by linarith
    obtain ⟨C, hC, hCr⟩ := hxy_diff R hs_lt_R
    have hx_le_R : ‖x‖ ≤ R :=
      norm_le_of_mul_pow_le (A := R) (K := C + R) hR_pos (by linarith) (norm_nonneg x)
        (le_of_lt hR_pos) fun n hn => by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have htri : ‖x‖ ^ (r + 1) ≤ ‖x ^ (r + 1) - y ^ (r + 1)‖ + ‖y‖ ^ (r + 1) := by
            simpa only [norm_pow] using norm_le_norm_sub_add (x ^ (r + 1)) (y ^ (r + 1))
          have hy_pow : ‖y‖ ^ (r + 1) ≤ R ^ (r + 1) :=
            pow_le_pow_left₀ (norm_nonneg y) (by linarith) (r + 1)
          have hstep : ‖x‖ ^ (r + 1) ≤ C * R ^ r + R ^ (r + 1) := by linarith [hCr r]
          calc R * ‖x‖ ^ (r + 1)
              ≤ R * (C * R ^ r + R ^ (r + 1)) := mul_le_mul_of_nonneg_left hstep (le_of_lt hR_pos)
            _ = (C + R) * R ^ (r + 1) := by rw [pow_succ]; ring
    linarith
  have hα_le : ‖α‖ ≤ Real.sqrt ((p : ℝ) ^ (k - 1)) := hle α β hnorm_prod hdiff
  have hβ_le : ‖β‖ ≤ Real.sqrt ((p : ℝ) ^ (k - 1)) := by
    refine hle β α (by linarith) fun R hR => ?_
    obtain ⟨C, hC, hCr⟩ := hdiff R hR
    exact ⟨C, hC, fun r => by rw [norm_sub_rev]; exact hCr r⟩
  have hs_sq : Real.sqrt ((p : ℝ) ^ (k - 1)) * Real.sqrt ((p : ℝ) ^ (k - 1)) = (p : ℝ) ^ (k - 1) :=
    Real.mul_self_sqrt (by positivity)
  have hs_pos : 0 < Real.sqrt ((p : ℝ) ^ (k - 1)) := Real.sqrt_pos.mpr (pow_pos hp' _)
  have hα_eq : ‖α‖ = Real.sqrt ((p : ℝ) ^ (k - 1)) := by nlinarith [norm_nonneg α, norm_nonneg β]
  have hβ_eq : ‖β‖ = Real.sqrt ((p : ℝ) ^ (k - 1)) := by nlinarith [norm_nonneg α, norm_nonneg β]
  intro i
  fin_cases i <;> simp [FrobeniusSpectrum.ofPair, hα_eq, hβ_eq]

/-- For trivial nebentypus ($\alpha + \beta = a \in \mathbb{R}$, $\alpha \beta = p^{k-1}$),
weight-$(k-1)$ purity of the 2-dimensional eigencomponent is equivalent to the Ramanujan-Petersson
bound $|a| \le 2 \sqrt{p^{k-1}}$. -/
theorem ramanujan_iff_kugaSato_eigencomponent_purity (p k : ℕ) (α β : ℂ) (a : ℝ)
    (hp : 0 < p) (hsum : α + β = (a : ℂ))
    (hprod : α * β = ((p : ℝ) ^ (k - 1) : ℂ)) :
    (FrobeniusSpectrum.ofPair α β).IsPure p (k - 1) ↔
      |a| ≤ 2 * Real.sqrt ((p : ℝ) ^ (k - 1)) := by
  simpa [FrobeniusSpectrum.IsPure, FrobeniusSpectrum.ofPair, Fin.forall_fin_two] using
    ramanujan_bound_iff_weight_purity hp hsum hprod

end PaperLib.NumberTheory.ModularForms.DeligneRamanujan.FrobeniusWeights
