module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceSignFlip

/-!
# Isotropic Local Marchenko–Pastur Law for Sample Covariance Matrices

Pure-proof under standard Lean axioms of the isotropic local Marchenko–Pastur law
(Bloemendal–Erdős–Knowles–Yau–Yin 2014) for sample covariance data ensembles with aspect ratio
`pDim n / n ∈ [γMin, γMax]`, combining the entrywise diagonal local law from
`CovarianceBlockLaw.lean` with the multi-row parity cancellation bound from
`CovarianceSignFlip.lean` via high even moments of the off-diagonal bilinear form.

## Main declarations

* `ProbabilityTheory.product_entry_offDiag_bilinear_moment_le`:
  even-moment bound `∫ ‖OffDiag X‖^(2m) ∂P ≤ n^ε * Ψ^(2m)` for the off-diagonal bilinear form
  `∑_{i ≠ j} a i * b j * G_{ij}(X)` with `‖a‖₂ ≤ 1`, `‖b‖₂ ≤ 1`.
* `ProbabilityTheory.product_entry_isotropic_local_law`:
  isotropic local Marchenko–Pastur law on product entry measures `Measure.pi (entryRowMeasure ν)`.
* `ProbabilityTheory.sampleCovariance_isotropic_local_law`:
  isotropic local Marchenko–Pastur law for any `IsSampleCovarianceDataEnsemble P pDim X μ`.
-/

public section
noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Finite Cauchy–Schwarz and Canonical Index-Pattern Combinatorics -/

private lemma sum_mul_le_one_of_sq_sum_le_one {p : ℕ} {f g : Fin p → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf : ∑ x : Fin p, f x ^ 2 ≤ 1) (hg : ∑ x : Fin p, g x ^ 2 ≤ 1) :
    ∑ x : Fin p, f x * g x ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hsf : 0 ≤ ∑ x : Fin p, f x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (f x)
  have hsg : 0 ≤ ∑ x : Fin p, g x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (g x)
  have hprod : (∑ x : Fin p, f x ^ 2) * (∑ x : Fin p, g x ^ 2) ≤ 1 := by nlinarith
  have hnn : 0 ≤ ∑ x : Fin p, f x * g x :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf_nn x) (hg_nn x)
  nlinarith

private lemma sum_le_sqrt_of_sq_sum_le_one {p : ℕ} {f : Fin p → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf : ∑ x : Fin p, f x ^ 2 ≤ 1) :
    ∑ x : Fin p, f x ≤ Real.sqrt p := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  have hsq : (∑ x : Fin p, f x) ^ 2 ≤ (Real.sqrt p) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg p)]
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have hnn : 0 ≤ ∑ x : Fin p, f x := Finset.sum_nonneg fun x _ ↦ hf_nn x
  nlinarith [Real.sqrt_nonneg (p : ℝ)]

private lemma le_one_of_sq_sum_le_one {p : ℕ} {f : Fin p → ℝ}
    (hf : ∑ x : Fin p, f x ^ 2 ≤ 1) (x : Fin p) :
    f x ≤ 1 := by
  have hx : f x ^ 2 ≤ ∑ y : Fin p, f y ^ 2 :=
    Finset.single_le_sum (fun y _ ↦ sq_nonneg (f y)) (Finset.mem_univ x)
  nlinarith

private def canonPat {q p : ℕ} (idx : Fin q → Fin p) : Fin q → Fin q :=
  fun a ↦ (Finset.univ.filter fun b : Fin q ↦ idx b = idx a).min'
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩

private lemma canonPat_self {q p : ℕ} (idx : Fin q → Fin p) (a : Fin q) :
    idx (canonPat idx a) = idx a := by
  dsimp only [canonPat]
  have hmem := Finset.min'_mem (Finset.univ.filter fun b : Fin q ↦ idx b = idx a)
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma canonPat_eq_iff {q p : ℕ} (idx : Fin q → Fin p) (a b : Fin q) :
    canonPat idx a = canonPat idx b ↔ idx a = idx b := by
  constructor
  · intro h
    rw [← canonPat_self idx a, ← canonPat_self idx b, h]
  · intro h
    dsimp only [canonPat]
    congr 1
    ext x
    simp [h]

private lemma canonPat_idem {q p : ℕ} (idx : Fin q → Fin p) (a : Fin q) :
    canonPat idx (canonPat idx a) = canonPat idx a :=
  (canonPat_eq_iff idx _ _).mpr (canonPat_self idx a)

private def singletonClasses {q : ℕ} (pat : Fin q → Fin q) : Finset (Fin q) :=
  (Finset.univ.image pat).filter fun c ↦ (Finset.univ.filter fun a : Fin q ↦ pat a = c).card = 1

private lemma sum_prod_weights_of_canonPat_le {q p : ℕ} (wt : Fin q → Fin p → ℝ)
    (hwt_nn : ∀ a x, 0 ≤ wt a x) (hwt_sq : ∀ a, ∑ x : Fin p, wt a x ^ 2 ≤ 1)
    (pat : Fin q → Fin q) :
    ∑ idx ∈ Finset.univ.filter (fun idx : Fin q → Fin p ↦ canonPat idx = pat),
        ∏ a : Fin q, wt a (idx a) ≤
      (Real.sqrt p) ^ (singletonClasses pat).card := by
  let I : Finset (Fin q) := Finset.univ.image pat
  let F : Finset (Fin q → Fin p) := Finset.univ.filter fun idx ↦ canonPat idx = pat
  let fib (c : Fin q) : Finset (Fin q) := Finset.univ.filter fun a : Fin q ↦ pat a = c
  let Φ (idx : Fin q → Fin p) : I → Fin p := fun c ↦ idx c.val
  let G (f : I → Fin p) : ℝ := ∏ c : I, ∏ a ∈ fib c.val, wt a (f c)
  have hG_nn (f : I → Fin p) : 0 ≤ G f :=
    Finset.prod_nonneg fun c _ ↦ Finset.prod_nonneg fun a _ ↦ hwt_nn a (f c)
  have hrew (idx : Fin q → Fin p) (hidx : idx ∈ F) :
      ∏ a : Fin q, wt a (idx a) = G (Φ idx) := by
    have hpat : canonPat idx = pat := (Finset.mem_filter.mp hidx).2
    have hid (a : Fin q) : idx (pat a) = idx a := by
      rw [← hpat]; exact canonPat_self idx a
    dsimp only [G, Φ]
    rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin q))) (t := I)
      (g := pat) (fun a _ ↦ Finset.mem_image_of_mem pat (Finset.mem_univ a)),
      ← Finset.prod_coe_sort I]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hac : pat a = c.val := (Finset.mem_filter.mp ha).2
    rw [← hid a, hac]
  have hinj : Set.InjOn Φ F := by
    intro idx₁ h₁ idx₂ h₂ hEq
    have hpat₁ : canonPat idx₁ = pat := (Finset.mem_filter.mp h₁).2
    have hpat₂ : canonPat idx₂ = pat := (Finset.mem_filter.mp h₂).2
    funext a
    have haI : pat a ∈ I := Finset.mem_image_of_mem pat (Finset.mem_univ a)
    have hval := congrFun hEq ⟨pat a, haI⟩
    dsimp only [Φ] at hval
    have h1 : idx₁ (pat a) = idx₁ a := by rw [← hpat₁]; exact canonPat_self idx₁ a
    have h2 : idx₂ (pat a) = idx₂ a := by rw [← hpat₂]; exact canonPat_self idx₂ a
    rw [← h1, ← h2, hval]
  have hstep1 : ∑ idx ∈ F, ∏ a : Fin q, wt a (idx a) ≤ ∑ f : I → Fin p, G f := by
    calc ∑ idx ∈ F, ∏ a : Fin q, wt a (idx a)
        = ∑ idx ∈ F, G (Φ idx) := Finset.sum_congr rfl hrew
      _ = ∑ f ∈ F.image Φ, G f := (Finset.sum_image hinj).symm
      _ ≤ ∑ f : I → Fin p, G f :=
          Finset.sum_le_univ_sum_of_nonneg hG_nn
  have hprod_sum : ∑ f : I → Fin p, G f =
      ∏ c : I, ∑ x : Fin p, ∏ a ∈ fib c.val, wt a x := by
    dsimp only [G]
    exact (Fintype.prod_sum fun c : I ↦ fun x : Fin p ↦ ∏ a ∈ fib c.val, wt a x).symm
  have hfac_le (c : I) :
      ∑ x : Fin p, ∏ a ∈ fib c.val, wt a x ≤
        if (fib c.val).card = 1 then Real.sqrt p else 1 := by
    have hne : (fib c.val).Nonempty := by
      rcases Finset.mem_image.mp c.2 with ⟨a, _, ha⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    by_cases h1 : (fib c.val).card = 1
    · simp only [h1, ↓reduceIte]
      obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp h1
      simp only [ha₀, Finset.prod_singleton]
      exact sum_le_sqrt_of_sq_sum_le_one (hwt_nn a₀) (hwt_sq a₀)
    · simp only [h1, ↓reduceIte]
      have hgt : 1 < (fib c.val).card := by
        have := hne.card_pos; omega
      obtain ⟨a₁, ha₁, a₂, ha₂, hne12⟩ := Finset.one_lt_card.mp hgt
      have hsub : ({a₁, a₂} : Finset (Fin q)) ⊆ fib c.val :=
        Finset.insert_subset_iff.mpr ⟨ha₁, Finset.singleton_subset_iff.mpr ha₂⟩
      have hpt (x : Fin p) : ∏ a ∈ fib c.val, wt a x ≤ wt a₁ x * wt a₂ x := by
        rw [← Finset.prod_sdiff hsub, Finset.prod_pair hne12]
        have hrest : ∏ a ∈ fib c.val \ {a₁, a₂}, wt a x ≤ 1 := by
          simpa only [Finset.prod_const_one] using
            Finset.prod_le_prod₀ (s := fib c.val \ {a₁, a₂}) (f := fun a ↦ wt a x)
              (g := fun _ ↦ (1 : ℝ)) (fun a _ ↦ hwt_nn a x)
              (fun a _ ↦ le_one_of_sq_sum_le_one (hwt_sq a) x)
        have hpair_nn : 0 ≤ wt a₁ x * wt a₂ x := mul_nonneg (hwt_nn a₁ x) (hwt_nn a₂ x)
        nlinarith
      exact (Finset.sum_le_sum fun x _ ↦ hpt x).trans
        (sum_mul_le_one_of_sq_sum_le_one (hwt_nn a₁) (hwt_nn a₂) (hwt_sq a₁) (hwt_sq a₂))
  have hprod_eval :
      (∏ c : I, if (fib c.val).card = 1 then Real.sqrt p else 1) =
        (Real.sqrt p) ^ (singletonClasses pat).card := by
    rw [Finset.prod_coe_sort I (fun c ↦ if (fib c).card = 1 then Real.sqrt p else 1),
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  calc ∑ idx ∈ F, ∏ a : Fin q, wt a (idx a)
      ≤ ∏ c : I, ∑ x : Fin p, ∏ a ∈ fib c.val, wt a x := hstep1.trans_eq hprod_sum
    _ ≤ ∏ c : I, if (fib c.val).card = 1 then Real.sqrt p else 1 :=
        Finset.prod_le_prod₀
          (fun c _ ↦ Finset.sum_nonneg fun x _ ↦ Finset.prod_nonneg fun a _ ↦ hwt_nn a x)
          (fun c _ ↦ hfac_le c)
    _ = (Real.sqrt p) ^ (singletonClasses pat).card := hprod_eval

/-! ### Section 2: High-Moment Bound for the Off-Diagonal Bilinear Form -/

private lemma integrable_finset_sum_c {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_c {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_c s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma complex_norm_pow_two_mul (z : ℂ) (m : ℕ) :
    ((‖z‖ ^ (2 * m) : ℝ) : ℂ) = z ^ m * (star z) ^ m := by
  have h2 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  calc ((‖z‖ ^ (2 * m) : ℝ) : ℂ)
      = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ m := by rw [pow_mul, Complex.ofReal_pow]
    _ = (z * star z) ^ m := by rw [h2]
    _ = z ^ m * (star z) ^ m := mul_pow _ _ _

private def offDiagBilin {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ)
    (a b : Fin p → ℂ) : ℂ :=
  ∑ i : Fin p, ∑ j : Fin p,
    if i = j then 0 else a i * b j * linearizedResolvent X w (Sum.inl i) (Sum.inl j)

private def idx0 {m : ℕ} (r : Fin (2 * m)) : Fin (4 * m) := ⟨2 * r.val, by omega⟩

private def idx1 {m : ℕ} (r : Fin (2 * m)) : Fin (4 * m) := ⟨2 * r.val + 1, by omega⟩

private def monOfIdx {p n m : ℕ} (idx : Fin (4 * m) → Fin p) : ResMonomial p n :=
  List.ofFn fun r : Fin (2 * m) ↦
    (decide (m ≤ r.val), Sum.inl (idx (idx0 r)), Sum.inl (idx (idx1 r)))

private def coeffOfIdx {p m : ℕ} (a b : Fin p → ℂ) (idx : Fin (4 * m) → Fin p) : ℂ :=
  ∏ r : Fin (2 * m),
    if idx (idx0 r) = idx (idx1 r) then 0
    else if r.val < m then a (idx (idx0 r)) * b (idx (idx1 r))
    else star (a (idx (idx0 r))) * star (b (idx (idx1 r)))

private def sumEquivFinFour (m : ℕ) : Fin (2 * m) ⊕ Fin (2 * m) ≃ Fin (4 * m) where
  toFun
    | Sum.inl r => idx0 r
    | Sum.inr r => idx1 r
  invFun a :=
    if a.val % 2 = 0 then Sum.inl ⟨a.val / 2, by omega⟩
    else Sum.inr ⟨a.val / 2, by omega⟩
  left_inv
    | Sum.inl r => by
      have hmod : (2 * r.val) % 2 = 0 := by omega
      simp only [idx0, hmod, ↓reduceIte, Sum.inl.injEq, Fin.ext_iff]; omega
    | Sum.inr r => by
      have hmod : (2 * r.val + 1) % 2 ≠ 0 := by omega
      simp only [idx1, hmod, ↓reduceIte, Sum.inr.injEq, Fin.ext_iff]; omega
  right_inv a := by
    by_cases h : a.val % 2 = 0
    · simp only [h, ↓reduceIte, idx0, Fin.ext_iff]; omega
    · simp only [h, ↓reduceIte, idx1, Fin.ext_iff]; omega

private def pairFunEquiv (p m : ℕ) : (Fin (2 * m) → Fin p × Fin p) ≃ (Fin (4 * m) → Fin p) where
  toFun σ a :=
    if a.val % 2 = 0 then (σ ⟨a.val / 2, by omega⟩).1 else (σ ⟨a.val / 2, by omega⟩).2
  invFun idx r := (idx (idx0 r), idx (idx1 r))
  left_inv σ := by
    funext r
    have h0 : (2 * r.val) % 2 = 0 := by omega
    have hd1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin (2 * m)) = r :=
      Fin.ext (by dsimp only; omega)
    exact Prod.ext (by simp [idx0, h0]) (by simp [idx1, hd1])
  right_inv idx := by
    funext a
    by_cases h : a.val % 2 = 0
    · have ha : idx0 ⟨a.val / 2, by omega⟩ = a := Fin.ext (by dsimp [idx0]; omega)
      simp [h, ha]
    · have ha : idx1 ⟨a.val / 2, by omega⟩ = a := Fin.ext (by dsimp [idx1]; omega)
      simp [h, ha]

private lemma offDiagBilin_pow_mul_star_eq {p n m : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (w : ℂ) (a b : Fin p → ℂ) :
    (offDiagBilin X w a b) ^ m * (star (offDiagBilin X w a b)) ^ m =
      ∑ idx : Fin (4 * m) → Fin p,
        coeffOfIdx a b idx * evalMonomial X w (monOfIdx idx) := by
  have hS : offDiagBilin X w a b = ∑ q : Fin p × Fin p,
      if q.1 = q.2 then 0
      else a q.1 * b q.2 * bbpEvFac X w (false, Sum.inl q.1, Sum.inl q.2) := by
    rw [offDiagBilin, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [bbp_evFac_def]
  have hS_star : star (offDiagBilin X w a b) = ∑ q : Fin p × Fin p,
      if q.1 = q.2 then 0
      else star (a q.1) * star (b q.2) * bbpEvFac X w (true, Sum.inl q.1, Sum.inl q.2) := by
    rw [hS, star_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : q.1 = q.2
    · simp [h]
    · simp only [h, ↓reduceIte, bbp_evFac_def, Bool.false_eq_true, star_mul]; ring
  have hprod_split :
      (offDiagBilin X w a b) ^ m * (star (offDiagBilin X w a b)) ^ m =
        ∏ r : Fin (2 * m),
          if r.val < m then offDiagBilin X w a b else star (offDiagBilin X w a b) := by
    let e : Fin (m + m) ≃ Fin (2 * m) := finCongr (two_mul m).symm
    rw [← Fintype.prod_equiv e _ _ (fun _ ↦ rfl), Fin.prod_univ_add]
    congr 1
    · have hlt (r : Fin m) : (e (Fin.castAdd m r)).val < m := by simp [e]
      simp [hlt, Finset.prod_const]
    · have hge (r : Fin m) : ¬((e (r.addNat m)).val < m) := by simp [e]
      simp [hge, Finset.prod_const]
  have hfactor (r : Fin (2 * m)) :
      (if r.val < m then offDiagBilin X w a b else star (offDiagBilin X w a b)) =
        ∑ q : Fin p × Fin p,
          (if q.1 = q.2 then 0
            else if r.val < m then a q.1 * b q.2 else star (a q.1) * star (b q.2)) *
          bbpEvFac X w (decide (m ≤ r.val), Sum.inl q.1, Sum.inl q.2) := by
    by_cases hr : r.val < m
    · have hdec : decide (m ≤ r.val) = false := decide_eq_false (by omega)
      simp only [hr, ↓reduceIte]
      rw [hS]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : q.1 = q.2 <;> simp [hq, hdec]
    · have hdec : decide (m ≤ r.val) = true := decide_eq_true (by omega)
      simp only [hr, ↓reduceIte]
      rw [hS_star]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : q.1 = q.2 <;> simp [hq, hdec]
  rw [hprod_split]
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (pairFunEquiv p m) _ _ fun σ ↦ ?_
  rw [Finset.prod_mul_distrib]
  have hL : (∏ r : Fin (2 * m),
      if (σ r).1 = (σ r).2 then 0
      else if r.val < m then a (σ r).1 * b (σ r).2
      else star (a (σ r).1) * star (b (σ r).2)) = coeffOfIdx a b (pairFunEquiv p m σ) := by
    dsimp only [coeffOfIdx]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have h0 : pairFunEquiv p m σ (idx0 r) = (σ r).1 := by
      have := congrFun ((pairFunEquiv p m).left_inv σ) r
      exact congrArg Prod.fst this
    have h1 : pairFunEquiv p m σ (idx1 r) = (σ r).2 := by
      have := congrFun ((pairFunEquiv p m).left_inv σ) r
      exact congrArg Prod.snd this
    rw [h0, h1]
  have hR : (∏ r : Fin (2 * m),
      bbpEvFac X w (decide (m ≤ r.val), Sum.inl (σ r).1, Sum.inl (σ r).2)) =
        evalMonomial X w (monOfIdx (pairFunEquiv p m σ)) := by
    rw [evalMonomial_def, monOfIdx, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have h0 : pairFunEquiv p m σ (idx0 r) = (σ r).1 :=
      congrArg Prod.fst (congrFun ((pairFunEquiv p m).left_inv σ) r)
    have h1 : pairFunEquiv p m σ (idx1 r) = (σ r).2 :=
      congrArg Prod.snd (congrFun ((pairFunEquiv p m).left_inv σ) r)
    simp only [Function.comp_apply]
    rw [h0, h1]
  rw [hL, hR]

private lemma occCount_monOfIdx {p n m : ℕ} (idx : Fin (4 * m) → Fin p) (x : Fin p) :
    occCount (Sum.inl x) (monOfIdx (n := n) idx) =
      (Finset.univ.filter fun a : Fin (4 * m) ↦ idx a = x).card := by
  rw [occCount_def, monOfIdx, List.map_ofFn, List.sum_ofFn, Finset.card_filter]
  simp only [Function.comp_apply, Sum.inl.injEq]
  rw [Finset.sum_add_distrib]
  symm
  rw [← Fintype.sum_equiv (sumEquivFinFour m) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  rfl

private lemma norm_coeffOfIdx_le {p m : ℕ} (a b : Fin p → ℂ) (idx : Fin (4 * m) → Fin p) :
    ‖coeffOfIdx a b idx‖ ≤
      ∏ c : Fin (4 * m), if c.val % 2 = 0 then ‖a (idx c)‖ else ‖b (idx c)‖ := by
  rw [coeffOfIdx, norm_prod]
  have hrhs : (∏ c : Fin (4 * m), if c.val % 2 = 0 then ‖a (idx c)‖ else ‖b (idx c)‖) =
      ∏ r : Fin (2 * m), (‖a (idx (idx0 r))‖ * ‖b (idx (idx1 r))‖) := by
    rw [← Fintype.prod_equiv (sumEquivFinFour m) _ _ (fun _ ↦ rfl), Fintype.prod_sum_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have h0 : (2 * r.val) % 2 = 0 := by omega
    simp [sumEquivFinFour, idx0, idx1, h0]
  rw [hrhs]
  refine Finset.prod_le_prod₀ (fun r _ ↦ norm_nonneg _) fun r _ ↦ ?_
  by_cases h : idx (idx0 r) = idx (idx1 r)
  · simp only [h, ↓reduceIte, norm_zero]; positivity
  · simp only [h, ↓reduceIte]
    split_ifs <;> simp

/-- **High Even-Moment Bound for the Off-Diagonal Resolvent Bilinear Form.**
For any `m : ℕ`, any `a b : Fin p → ℂ` with `‖WithLp.toLp 2 a‖ ≤ 1` and `‖WithLp.toLp 2 b‖ ≤ 1`,
and `X ~ Measure.pi (entryRowMeasure ν)` with independent centered entries of variance `n⁻¹`
and uniform rescaled moment bounds `μ`,
`∫ X, ‖∑_{i ≠ j} a i * b j * G_{ij}(X)‖ ^ (2 * m) ∂P ≤ n ^ ε * Ψ ^ (2 * m)`
uniformly over `w ∈ mpSpectralDomain n τ` for all `n ≥ N₀(γMin, γMax, μ, τ, ε, m)`. -/
theorem product_entry_offDiag_bilinear_moment_le {γMin γMax τ ε : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (μ : ℕ → ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ (a b : Fin p → ℂ),
        ‖WithLp.toLp 2 a‖ ≤ 1 → ‖WithLp.toLp 2 b‖ ≤ 1 →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let P := Measure.pi (entryRowMeasure ν)
      let Ψ := mpControl 1 ((p : ℝ) / n) n w
      ∫ X : Fin p → Fin n → ℂ,
        ‖∑ i : Fin p, ∑ j : Fin p,
          if i = j then 0
          else a i * b j * linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j)‖ ^
            (2 * m) ∂P ≤
        (n : ℝ) ^ ε * Ψ ^ (2 * m) := by
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  set M_γ : ℝ := max 1 γMax
  have hMγ_ge1 : 1 ≤ M_γ := le_max_left _ _
  have hspec : ∀ ℓ : Fin (4 * m + 1), ∃ N_ℓ : ℕ, 1 ≤ N_ℓ ∧
      ∀ (n p : ℕ), N_ℓ ≤ n → 1 ≤ p → γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
        ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
        (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
        (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
        (∀ i μ' (r : ℕ), 1 ≤ r →
          Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
          ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
        ∀ (rows : Fin ℓ.val → Fin p), Function.Injective rows →
        ∀ (M : ResMonomial p n), M.length = 2 * m →
        (∀ f ∈ M, ∃ x y : Fin p, x ≠ y ∧ f.2.1 = Sum.inl x ∧ f.2.2 = Sum.inl y) →
        (∀ s : Fin ℓ.val, occCount (Sum.inl (rows s)) M = 1) →
        ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
        ‖∫ X : Fin p → Fin n → ℂ,
            evalMonomial (Matrix.of X) w M ∂(Measure.pi (entryRowMeasure ν))‖ ≤
          (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ.val *
            (mpControl 1 ((p : ℝ) / n) n w) ^ (2 * m) := fun ℓ ↦
    product_entry_offDiag_monomial_integral_le hγMin hγ_le hτ (by positivity : 0 < ε / 2)
      μ (2 * m) ℓ.val
  choose N_ℓ hN_ℓ1 hN_ℓ using hspec
  set N_sup : ℕ := max 1 (Finset.univ.sup N_ℓ)
  obtain ⟨N_abs, _, hN_abs⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := ((4 * m) ^ (4 * m) : ℝ) * M_γ ^ (2 * m)) (α := ε / 2) (by positivity)
  refine ⟨max N_sup N_abs, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom a b ha hb w hw
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hw_im : 0 < w.im := ((mpSpectralDomain_def n τ w).mp hw).1
  set P := Measure.pi (entryRowMeasure ν)
  set Ψ := mpControl 1 ((p : ℝ) / n) n w
  have hΨ_nn : 0 ≤ Ψ := mpControl_nonneg 1 ((p : ℝ) / n) n hw_im.le
  -- Convert norm bounds on `a`, `b` to `∑ ‖a i‖² ≤ 1` and `∑ ‖b i‖² ≤ 1`
  have ha_sq : ∑ x : Fin p, ‖a x‖ ^ 2 ≤ 1 := by
    have h1 : ‖WithLp.toLp 2 a‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (WithLp.toLp 2 a)]
    simpa only [EuclideanSpace.norm_sq_eq, one_pow] using h1
  have hb_sq : ∑ x : Fin p, ‖b x‖ ^ 2 ≤ 1 := by
    have h1 : ‖WithLp.toLp 2 b‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (WithLp.toLp 2 b)]
    simpa only [EuclideanSpace.norm_sq_eq, one_pow] using h1
  -- Continuity and integrability of each monomial term
  have hcont_entry (u₁ v₁ : Fin p ⊕ Fin n) :
      Continuous (fun X : Fin p → Fin n → ℂ ↦ linearizedResolvent (Matrix.of X) w u₁ v₁) := by
    have hrew : (fun X : Fin p → Fin n → ℂ ↦ linearizedResolvent (Matrix.of X) w u₁ v₁) =
        fun X ↦ linearizedResolvent (zeroRows (Matrix.of X) ∅) w u₁ v₁ := by
      funext X; rw [zeroRows_empty]
    rw [hrew]
    exact continuous_linearizedResolvent_entry hw_im.ne' ∅ u₁ v₁
  set B := max 1 (max 1 ‖w‖ / w.im)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_le (Y : Matrix (Fin p) (Fin n) ℂ) (u₁ v₁ : Fin p ⊕ Fin n) :
      ‖linearizedResolvent Y w u₁ v₁‖ ≤ B :=
    (norm_linearizedResolvent_apply_le Y hw_im u₁ v₁).trans (le_max_right _ _)
  have hmon_int (idx : Fin (4 * m) → Fin p) :
      Integrable (fun X : Fin p → Fin n → ℂ ↦
        coeffOfIdx a b idx * evalMonomial (Matrix.of X) w (monOfIdx idx)) P := by
    have hmat_cont (i : Fin p) (j : Fin n) :
        Continuous (fun X : Fin p → Fin n → ℂ ↦ (Matrix.of X) i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have hmon_cont : Continuous (fun X : Fin p → Fin n → ℂ ↦
        evalMonomial (Matrix.of X) w (monOfIdx idx)) := by
      have hlin := continuous_evalLinComb_of_isContLinComb hw_im hmat_cont
        (isContLinComb_const [(1, monOfIdx idx)])
      simpa only [evalLinComb_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, one_mul] using hlin
    refine (integrable_const (‖coeffOfIdx a b idx‖ * B ^ (2 * m))).mono'
      (continuous_const.mul hmon_cont).aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hlin := norm_evalLinComb_le (Matrix.of X) w id [(1, monOfIdx idx)]
      zero_le_one (zero_le_one.trans hB1) le_rfl hB1 (Nat.zero_le (2 * m))
      (fun t ht ↦ by
        simp only [List.mem_singleton] at ht; subst ht
        exact ⟨by simp, by simp [monOfIdx], Nat.zero_le _⟩)
      (hB_le _) (fun u₁ v₁ _ ↦ hB_le _ u₁ v₁)
    simpa only [evalLinComb_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, one_mul, List.length_singleton, Nat.cast_one, mul_one, Nat.sub_zero,
      pow_zero] using hlin
  have hreal_int : Integrable (fun X : Fin p → Fin n → ℂ ↦
      ‖offDiagBilin (Matrix.of X) w a b‖ ^ (2 * m)) P := by
    have hS_cont : Continuous (fun X : Fin p → Fin n → ℂ ↦ offDiagBilin (Matrix.of X) w a b) := by
      refine continuous_finset_sum_complex Finset.univ fun i _ ↦
        continuous_finset_sum_complex Finset.univ fun j _ ↦ ?_
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; exact continuous_const
      · simp only [hij, ↓reduceIte]
        exact continuous_const.mul (hcont_entry _ _)
    refine (integrable_const (((p : ℝ) * p * B) ^ (2 * m))).mono'
      (hS_cont.norm.pow (2 * m)).aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ (2 * m)
    have hsum_le : ‖offDiagBilin (Matrix.of X) w a b‖ ≤
        ∑ i : Fin p, ∑ j : Fin p, 1 * B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, norm_zero]; positivity
      · simp only [hij, ↓reduceIte, norm_mul]
        have hai : ‖a i‖ ≤ 1 := le_one_of_sq_sum_le_one ha_sq i
        have hbj : ‖b j‖ ≤ 1 := le_one_of_sq_sum_le_one hb_sq j
        have hab : ‖a i‖ * ‖b j‖ ≤ 1 := by nlinarith [norm_nonneg (a i), norm_nonneg (b j)]
        exact mul_le_mul hab (hB_le _ _ _) (norm_nonneg _) zero_le_one
    simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hsum_le
  -- Express real moment as norm of sum of complex monomial integrals
  have hmoment_eq :
      ∫ X : Fin p → Fin n → ℂ, ‖offDiagBilin (Matrix.of X) w a b‖ ^ (2 * m) ∂P =
        ‖∑ idx : Fin (4 * m) → Fin p,
          coeffOfIdx a b idx * ∫ X : Fin p → Fin n → ℂ,
            evalMonomial (Matrix.of X) w (monOfIdx idx) ∂P‖ := by
    have hnn : 0 ≤ ∫ X : Fin p → Fin n → ℂ, ‖offDiagBilin (Matrix.of X) w a b‖ ^ (2 * m) ∂P :=
      integral_nonneg fun X ↦ by positivity
    have hcoe : ((∫ X : Fin p → Fin n → ℂ,
        ‖offDiagBilin (Matrix.of X) w a b‖ ^ (2 * m) ∂P : ℝ) : ℂ) =
        ∫ X : Fin p → Fin n → ℂ,
          ((‖offDiagBilin (Matrix.of X) w a b‖ ^ (2 * m) : ℝ) : ℂ) ∂P :=
      (Complex.ofRealCLM.integral_comp_comm hreal_int).symm
    calc ∫ X : Fin p → Fin n → ℂ, ‖offDiagBilin (Matrix.of X) w a b‖ ^ (2 * m) ∂P
        = ‖((∫ X : Fin p → Fin n → ℂ,
            ‖offDiagBilin (Matrix.of X) w a b‖ ^ (2 * m) ∂P : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∫ X : Fin p → Fin n → ℂ,
            (offDiagBilin (Matrix.of X) w a b) ^ m *
              (star (offDiagBilin (Matrix.of X) w a b)) ^ m ∂P‖ := by
          rw [hcoe]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun X ↦ complex_norm_pow_two_mul _ m)
      _ = ‖∑ idx : Fin (4 * m) → Fin p,
            coeffOfIdx a b idx * ∫ X : Fin p → Fin n → ℂ,
              evalMonomial (Matrix.of X) w (monOfIdx idx) ∂P‖ := by
          simp_rw [offDiagBilin_pow_mul_star_eq]
          rw [integral_finset_sum_c Finset.univ (fun idx _ ↦ hmon_int idx)]
          congr 1
          refine Finset.sum_congr rfl fun idx _ ↦ integral_const_mul _ _
  -- Define weight function `wt : Fin (4 * m) → Fin p → ℝ`
  let wt : Fin (4 * m) → Fin p → ℝ :=
    fun c x ↦ if c.val % 2 = 0 then ‖a x‖ else ‖b x‖
  have hwt_nn (c : Fin (4 * m)) (x : Fin p) : 0 ≤ wt c x := by
    dsimp only [wt]; split_ifs <;> exact norm_nonneg _
  have hwt_sq (c : Fin (4 * m)) : ∑ x : Fin p, wt c x ^ 2 ≤ 1 := by
    dsimp only [wt]; split_ifs <;> assumption
  -- Pointwise bound on each `idx` term using `product_entry_offDiag_monomial_integral_le`
  have hterm_le (idx : Fin (4 * m) → Fin p) :
      ‖coeffOfIdx a b idx * ∫ X : Fin p → Fin n → ℂ,
          evalMonomial (Matrix.of X) w (monOfIdx idx) ∂P‖ ≤
        (∏ c : Fin (4 * m), wt c (idx c)) *
          ((n : ℝ) ^ (ε / 2) *
            ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (singletonClasses (canonPat idx)).card *
            Ψ ^ (2 * m)) := by
    by_cases hdiag : ∃ r : Fin (2 * m), idx (idx0 r) = idx (idx1 r)
    · obtain ⟨r₀, hr₀⟩ := hdiag
      have h0 : coeffOfIdx a b idx = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
      rw [h0, zero_mul, norm_zero]
      exact mul_nonneg (Finset.prod_nonneg fun c _ ↦ hwt_nn c (idx c)) (by positivity)
    · have hoff_r : ∀ r : Fin (2 * m), idx (idx0 r) ≠ idx (idx1 r) :=
        fun r hr ↦ hdiag ⟨r, hr⟩
      have hoff : ∀ f ∈ monOfIdx (n := n) idx,
          ∃ x y : Fin p, x ≠ y ∧ f.2.1 = Sum.inl x ∧ f.2.2 = Sum.inl y := by
        intro f hf
        rw [monOfIdx, List.mem_ofFn] at hf
        rcases hf with ⟨r, rfl⟩
        exact ⟨idx (idx0 r), idx (idx1 r), hoff_r r, rfl, rfl⟩
      let S₁ : Finset (Fin (4 * m)) := singletonClasses (canonPat idx)
      have hS₁_le : S₁.card ≤ 4 * m :=
        (Finset.card_le_univ S₁).trans (by simp)
      let ℓ : Fin (4 * m + 1) := ⟨S₁.card, Nat.lt_succ_of_le hS₁_le⟩
      let eS : Fin S₁.card ≃ S₁ := S₁.equivFin.symm
      let rows : Fin S₁.card → Fin p := fun s ↦ idx (eS s).val
      have hinj_rows : Function.Injective rows := by
        intro s₁ s₂ hEq
        have hc₁ : (eS s₁).val ∈ Finset.univ.image (canonPat idx) :=
          (Finset.mem_filter.mp (eS s₁).2).1
        have hc₂ : (eS s₂).val ∈ Finset.univ.image (canonPat idx) :=
          (Finset.mem_filter.mp (eS s₂).2).1
        rcases Finset.mem_image.mp hc₁ with ⟨a₁, _, ha₁⟩
        rcases Finset.mem_image.mp hc₂ with ⟨a₂, _, ha₂⟩
        have hp₁ : canonPat idx (eS s₁).val = (eS s₁).val := by
          rw [← ha₁]; exact canonPat_idem idx a₁
        have hp₂ : canonPat idx (eS s₂).val = (eS s₂).val := by
          rw [← ha₂]; exact canonPat_idem idx a₂
        have hpat_eq : canonPat idx (eS s₁).val = canonPat idx (eS s₂).val :=
          (canonPat_eq_iff idx _ _).mpr hEq
        rw [hp₁, hp₂] at hpat_eq
        exact eS.injective (Subtype.ext hpat_eq)
      have hocc (s : Fin S₁.card) : occCount (Sum.inl (rows s)) (monOfIdx (n := n) idx) = 1 := by
        rw [occCount_monOfIdx]
        have hcs := (Finset.mem_filter.mp (eS s).2)
        rcases Finset.mem_image.mp hcs.1 with ⟨a₀, _, ha₀⟩
        have hp : canonPat idx (eS s).val = (eS s).val := by
          rw [← ha₀]; exact canonPat_idem idx a₀
        have hfilt : (Finset.univ.filter fun c : Fin (4 * m) ↦ idx c = rows s) =
            Finset.univ.filter fun c : Fin (4 * m) ↦ canonPat idx c = (eS s).val := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, rows]
          rw [← canonPat_eq_iff idx c (eS s).val, hp]
        rw [hfilt]
        exact hcs.2
      have hn_ℓ : N_ℓ ℓ ≤ n :=
        le_trans (Finset.le_sup (f := N_ℓ) (Finset.mem_univ ℓ))
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
      have hint_bd := @hN_ℓ ℓ n p hn_ℓ hp hγ_lo hγ_hi ν _ hmean hvar hmom
        rows hinj_rows (monOfIdx idx) (by simp [monOfIdx]) hoff hocc w hw
      rw [norm_mul]
      exact mul_le_mul (norm_coeffOfIdx_le a b idx) hint_bd (norm_nonneg _)
        (Finset.prod_nonneg fun c _ ↦ hwt_nn c (idx c))
  -- Group sum over `idx` by `pat = canonPat idx`
  have hsum_group :
      ∑ idx : Fin (4 * m) → Fin p,
        (∏ c : Fin (4 * m), wt c (idx c)) *
          ((n : ℝ) ^ (ε / 2) *
            ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (singletonClasses (canonPat idx)).card *
            Ψ ^ (2 * m)) ≤
        ((4 * m) ^ (4 * m) : ℝ) * M_γ ^ (2 * m) * ((n : ℝ) ^ (ε / 2) * Ψ ^ (2 * m)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := canonPat (q := 4 * m) (p := p)) (fun _ _ ↦ Finset.mem_univ _)]
    have hpat_le (pat : Fin (4 * m) → Fin (4 * m)) :
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin (4 * m) → Fin p ↦ canonPat idx = pat),
          (∏ c : Fin (4 * m), wt c (idx c)) *
            ((n : ℝ) ^ (ε / 2) *
              ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (singletonClasses (canonPat idx)).card *
              Ψ ^ (2 * m)) ≤
          M_γ ^ (2 * m) * ((n : ℝ) ^ (ε / 2) * Ψ ^ (2 * m)) := by
      have hrew :
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin (4 * m) → Fin p ↦ canonPat idx = pat),
            (∏ c : Fin (4 * m), wt c (idx c)) *
              ((n : ℝ) ^ (ε / 2) *
                ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (singletonClasses (canonPat idx)).card *
                Ψ ^ (2 * m)) =
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin (4 * m) → Fin p ↦ canonPat idx = pat),
            ∏ c : Fin (4 * m), wt c (idx c)) *
            ((n : ℝ) ^ (ε / 2) *
              ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (singletonClasses pat).card * Ψ ^ (2 * m)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun idx hidx ↦ ?_
        rw [(Finset.mem_filter.mp hidx).2]
      rw [hrew]
      have hwt_sum := sum_prod_weights_of_canonPat_le wt hwt_nn hwt_sq pat
      have hratio :
          (Real.sqrt p) ^ (singletonClasses pat).card *
            ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (singletonClasses pat).card ≤ M_γ ^ (2 * m) := by
        set ℓ := (singletonClasses pat).card
        have hℓ_le : ℓ ≤ 4 * m := (Finset.card_le_univ _).trans (by simp)
        have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        have hbase : Real.sqrt p * (n : ℝ) ^ (-(1 : ℝ) / 2) = Real.sqrt ((p : ℝ) / n) := by
          rw [Real.sqrt_div hp_nn, Real.sqrt_eq_rpow (n : ℝ), neg_div,
            Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
        have hsq_le : Real.sqrt ((p : ℝ) / n) ≤ Real.sqrt M_γ :=
          Real.sqrt_le_sqrt (hγ_hi.trans (le_max_right 1 γMax))
        have hM_sq_ge1 : 1 ≤ Real.sqrt M_γ := Real.one_le_sqrt.mpr hMγ_ge1
        calc (Real.sqrt p) ^ ℓ * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ
            = (Real.sqrt p * (n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ℓ := (mul_pow _ _ _).symm
          _ = (Real.sqrt ((p : ℝ) / n)) ^ ℓ := by rw [hbase]
          _ ≤ (Real.sqrt M_γ) ^ ℓ :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le ℓ
          _ ≤ (Real.sqrt M_γ) ^ (4 * m) := pow_le_pow_right₀ hM_sq_ge1 hℓ_le
          _ = ((Real.sqrt M_γ) ^ 2) ^ (2 * m) := by
              rw [← pow_mul]; congr 1; omega
          _ = M_γ ^ (2 * m) := by rw [Real.sq_sqrt (zero_le_one.trans hMγ_ge1)]
      calc (∑ idx ∈ Finset.univ.filter (fun idx : Fin (4 * m) → Fin p ↦ canonPat idx = pat),
              ∏ c : Fin (4 * m), wt c (idx c)) *
            ((n : ℝ) ^ (ε / 2) *
              ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (singletonClasses pat).card * Ψ ^ (2 * m))
          ≤ (Real.sqrt p) ^ (singletonClasses pat).card *
              ((n : ℝ) ^ (ε / 2) *
                ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (singletonClasses pat).card * Ψ ^ (2 * m)) :=
            mul_le_mul_of_nonneg_right hwt_sum (by positivity)
        _ = ((Real.sqrt p) ^ (singletonClasses pat).card *
              ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (singletonClasses pat).card) *
              ((n : ℝ) ^ (ε / 2) * Ψ ^ (2 * m)) := by ring
        _ ≤ M_γ ^ (2 * m) * ((n : ℝ) ^ (ε / 2) * Ψ ^ (2 * m)) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
    refine (Finset.sum_le_sum fun pat _ ↦ hpat_le pat).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  -- Absorb deterministic prefactor into `n ^ (ε / 2)`
  have hNabs := hN_abs n (le_trans (le_max_right _ _) hn)
  have habs_le : ((4 * m) ^ (4 * m) : ℝ) * M_γ ^ (2 * m) ≤ (n : ℝ) ^ (ε / 2) := by
    have h1 := hNabs
    rw [Real.rpow_neg hn_pos.le] at h1
    calc ((4 * m) ^ (4 * m) : ℝ) * M_γ ^ (2 * m)
        = ((((4 * m) ^ (4 * m) : ℝ) * M_γ ^ (2 * m)) * ((n : ℝ) ^ (ε / 2))⁻¹) *
            (n : ℝ) ^ (ε / 2) := by
          field_simp [(Real.rpow_pos_of_pos hn_pos (ε / 2)).ne']
      _ ≤ 1 * (n : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (n : ℝ) ^ (ε / 2) := one_mul _
  have hadd : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc ∫ X : Fin p → Fin n → ℂ, ‖offDiagBilin (Matrix.of X) w a b‖ ^ (2 * m) ∂P
      = ‖∑ idx : Fin (4 * m) → Fin p,
          coeffOfIdx a b idx * ∫ X : Fin p → Fin n → ℂ,
            evalMonomial (Matrix.of X) w (monOfIdx idx) ∂P‖ := hmoment_eq
    _ ≤ ∑ idx : Fin (4 * m) → Fin p,
          ‖coeffOfIdx a b idx * ∫ X : Fin p → Fin n → ℂ,
            evalMonomial (Matrix.of X) w (monOfIdx idx) ∂P‖ := norm_sum_le _ _
    _ ≤ ∑ idx : Fin (4 * m) → Fin p,
          (∏ c : Fin (4 * m), wt c (idx c)) *
            ((n : ℝ) ^ (ε / 2) *
              ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (singletonClasses (canonPat idx)).card *
              Ψ ^ (2 * m)) := Finset.sum_le_sum fun idx _ ↦ hterm_le idx
    _ ≤ ((4 * m) ^ (4 * m) : ℝ) * M_γ ^ (2 * m) * ((n : ℝ) ^ (ε / 2) * Ψ ^ (2 * m)) :=
        hsum_group
    _ ≤ (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) * Ψ ^ (2 * m)) :=
        mul_le_mul_of_nonneg_right habs_le (by positivity)
    _ = (n : ℝ) ^ ε * Ψ ^ (2 * m) := by rw [← mul_assoc, hadd]

/-! ### Section 3: Product-Measure Isotropic Local Law -/

private lemma inner_sampleCovResolvent_sub_split {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : w.im ≠ 0) (m_val : ℂ) (u v : EuclideanSpace ℂ (Fin p)) :
    ⟪u, Matrix.toEuclideanLin (Matrix.sampleCovResolvent X w - m_val • 1) v⟫_ℂ =
      (∑ i : Fin p, (star (u.ofLp i) * v.ofLp i) *
          (linearizedResolvent X w (Sum.inl i) (Sum.inl i) - m_val)) +
        offDiagBilin X w (fun i ↦ star (u.ofLp i)) (fun j ↦ v.ofLp j) := by
  have hinner :
      ⟪u, Matrix.toEuclideanLin (Matrix.sampleCovResolvent X w - m_val • 1) v⟫_ℂ =
        star u.ofLp ⬝ᵥ ((Matrix.sampleCovResolvent X w - m_val • 1) *ᵥ v.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [hinner, dotProduct, offDiagBilin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Finset.mul_sum]
  have hdiag : (∑ j : Fin p, star (u.ofLp i) *
        ((Matrix.sampleCovResolvent X w i j - m_val * if i = j then 1 else 0) * v.ofLp j)) =
      (star (u.ofLp i) * v.ofLp i) * (linearizedResolvent X w (Sum.inl i) (Sum.inl i) - m_val) +
        ∑ j : Fin p, if i = j then 0
          else star (u.ofLp i) * v.ofLp j * linearizedResolvent X w (Sum.inl i) (Sum.inl j) := by
    have hsplit := (Finset.add_sum_erase (s := Finset.univ)
      (f := fun j : Fin p ↦ star (u.ofLp i) *
        ((Matrix.sampleCovResolvent X w i j - m_val * if i = j then 1 else 0) * v.ofLp j))
      (Finset.mem_univ i)).symm
    rw [hsplit]
    have hsplit2 := (Finset.add_sum_erase (s := Finset.univ)
      (f := fun j : Fin p ↦ if i = j then 0
        else star (u.ofLp i) * v.ofLp j * linearizedResolvent X w (Sum.inl i) (Sum.inl j))
      (Finset.mem_univ i)).symm
    rw [hsplit2]
    simp only [↓reduceIte, zero_add, mul_one, linearizedResolvent_inl_inl X hw]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [hij, ↓reduceIte, mul_zero, sub_zero]
      ring
  exact hdiag

/-- **Isotropic Local Marchenko–Pastur Law on Product Entry Measures.**
For `X ~ Measure.pi (entryRowMeasure ν)` with independent centered entries of variance `n⁻¹`,
uniform rescaled moment bounds `μ`, and aspect ratio `p / n ∈ [γMin, γMax]`, for any deterministic
vectors `u v : EuclideanSpace ℂ (Fin p)` with `‖u‖ ≤ 1` and `‖v‖ ≤ 1`, uniformly over
`w ∈ mpSpectralDomain n τ` and `n ≥ N₀`:
`P.real {X | n^ε * Ψ < ‖⟪u, toEuclideanLin (sampleCovResolvent (Matrix.of X) w - m • 1) v⟫_ℂ‖}`
is at most `n^(-D)`. -/
theorem product_entry_isotropic_local_law {γMin γMax τ ε D : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      ∀ u v : EuclideanSpace ℂ (Fin p), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let P := Measure.pi (entryRowMeasure ν)
      let γ : ℝ := (p : ℝ) / n
      let m := mpStieltjesScaled 1 γ w
      let Ψ := mpControl 1 γ n w
      P.real {X : Fin p → Fin n → ℂ |
        (n : ℝ) ^ ε * Ψ <
          ‖⟪u, Matrix.toEuclideanLin
            (Matrix.sampleCovResolvent (Matrix.of X) w - m • 1) v⟫_ℂ‖} ≤
        (n : ℝ) ^ (-D) := by
  let k_m : ℕ := Nat.ceil ((D + 2) / ε) + 1
  have hkm_ge1 : 1 ≤ k_m := Nat.le_add_left 1 _
  have hkm_exp : D + 2 ≤ ((2 * k_m - 1 : ℕ) : ℝ) * ε := by
    have hceil : (D + 2) / ε ≤ (Nat.ceil ((D + 2) / ε) : ℝ) := Nat.le_ceil _
    have h1 : D + 2 ≤ (Nat.ceil ((D + 2) / ε) : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    have h2 : (Nat.ceil ((D + 2) / ε) : ℝ) ≤ ((2 * k_m - 1 : ℕ) : ℝ) := by
      have : Nat.ceil ((D + 2) / ε) ≤ 2 * k_m - 1 := by omega
      exact_mod_cast this
    nlinarith
  obtain ⟨N₁, hN₁, hdiag_law⟩ := product_entry_linearizedResolvent_local_law
    hγMin hγ_le hτ (by positivity : 0 < ε / 2) (by linarith : 0 < D + 1) μ
  obtain ⟨N₂, _, hmom_law⟩ := product_entry_offDiag_bilinear_moment_le
    hγMin hγ_le hτ hε μ k_m
  obtain ⟨N_d, _, hNd⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := (2 : ℝ)) (α := ε / 2) (by positivity)
  obtain ⟨N_o, _, hNo⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 2 * (2 : ℝ) ^ (2 * k_m)) (α := (1 : ℝ)) (by positivity)
  refine ⟨max (max (max N₁ N₂) (max N_d N_o)) 2,
    le_trans (by omega : 1 ≤ 2) (le_max_right _ _), ?_⟩
  intro n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom w hw u v hu hv
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 2) (le_trans (le_max_right _ _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hw_im : 0 < w.im := ((mpSpectralDomain_def n τ w).mp hw).1
  have hγ_pos : 0 < (p : ℝ) / n := hγMin.trans_le hγ_lo
  set P := Measure.pi (entryRowMeasure ν)
  set γ : ℝ := (p : ℝ) / n
  set m := mpStieltjesScaled 1 γ w
  set Ψ := mpControl 1 γ n w
  have hΨ_pos : 0 < Ψ := by
    have hge := inv_sqrt_mul_le_mpControl hγ_pos hγ_hi hτ hn1 hw
    have hpos_lhs : 0 < ((τ⁻¹ + 1 + Real.sqrt γMax) * Real.sqrt n)⁻¹ := by
      have : 0 < τ⁻¹ := inv_pos.mpr hτ.1
      have : 0 ≤ Real.sqrt γMax := Real.sqrt_nonneg _
      have : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      positivity
    exact hpos_lhs.trans_le hge
  -- Good diagonal event `E_diag`
  let E_diag : Set (Fin p → Fin n → ℂ) := {X |
    (∀ i j : Fin p,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j) -
        (if i = j then m else 0)‖ ≤ (n : ℝ) ^ (ε / 2) * Ψ) ∧
    (∀ μ₁ ν₁ : Fin n,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr ν₁) -
        (if μ₁ = ν₁ then w * mpCompanionStieltjesScaled 1 γ w else 0)‖ ≤
          (n : ℝ) ^ (ε / 2) * Ψ) ∧
    (∀ (i : Fin p) (μ₁ : Fin n),
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inr μ₁)‖ ≤
        (n : ℝ) ^ (ε / 2) * Ψ ∧
      ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inl i)‖ ≤
        (n : ℝ) ^ (ε / 2) * Ψ)}
  have hE_diag_prob : P.real E_diagᶜ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-D) := by
    have hn₁ : N₁ ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    have hbd := @hdiag_law n p hn₁ hp hγ_lo hγ_hi ν _ hmean hvar hmom w hw
    have hhalf : (n : ℝ) ^ (-(D + 1)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-D) := by
      have hsub : -(D + 1) = (-1 : ℝ) + (-D) := by ring
      rw [hsub, Real.rpow_add hn_pos, Real.rpow_neg_one]
      have h2le : (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by exact_mod_cast hn2)
      exact mul_le_mul_of_nonneg_right h2le (by positivity)
    exact hbd.trans hhalf
  -- Off-diagonal Markov bound
  let a : Fin p → ℂ := fun i ↦ star (u.ofLp i)
  let b : Fin p → ℂ := fun j ↦ v.ofLp j
  have ha_norm : ‖WithLp.toLp 2 a‖ ≤ 1 := by
    have heq : ‖WithLp.toLp 2 a‖ ^ 2 = ‖u‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, a, norm_star]
    nlinarith [norm_nonneg (WithLp.toLp 2 a), norm_nonneg u]
  have hb_norm : ‖WithLp.toLp 2 b‖ ≤ 1 := by
    have heq : ‖WithLp.toLp 2 b‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, b]
    nlinarith [norm_nonneg (WithLp.toLp 2 b), norm_nonneg v]
  let t : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ ε * Ψ
  have ht_pos : 0 < t := by positivity
  let E_off : Set (Fin p → Fin n → ℂ) :=
    {X | t ^ (2 * k_m) ≤ ‖offDiagBilin (Matrix.of X) w a b‖ ^ (2 * k_m)}
  have hE_off_prob : P.real E_off ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-D) := by
    have hn₂ : N₂ ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    have hmom_bd := @hmom_law n p hn₂ hp hγ_lo hγ_hi ν _ hmean hvar hmom
      a b ha_norm hb_norm w hw
    -- Integrability of `‖offDiagBilin‖^(2*k_m)`
    have hint_off : Integrable (fun X : Fin p → Fin n → ℂ ↦
        ‖offDiagBilin (Matrix.of X) w a b‖ ^ (2 * k_m)) P := by
      have hcont_entry (u₁ v₁ : Fin p ⊕ Fin n) :
          Continuous (fun X : Fin p → Fin n → ℂ ↦ linearizedResolvent (Matrix.of X) w u₁ v₁) := by
        have hrew : (fun X : Fin p → Fin n → ℂ ↦ linearizedResolvent (Matrix.of X) w u₁ v₁) =
            fun X ↦ linearizedResolvent (zeroRows (Matrix.of X) ∅) w u₁ v₁ := by
          funext X; rw [zeroRows_empty]
        rw [hrew]; exact continuous_linearizedResolvent_entry hw_im.ne' ∅ u₁ v₁
      have hS_cont : Continuous (fun X : Fin p → Fin n → ℂ ↦
          offDiagBilin (Matrix.of X) w a b) := by
        refine continuous_finset_sum_complex Finset.univ fun i _ ↦
          continuous_finset_sum_complex Finset.univ fun j _ ↦ ?_
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]; exact continuous_const
        · simp only [hij, ↓reduceIte]; exact continuous_const.mul (hcont_entry _ _)
      set B := max 1 (max 1 ‖w‖ / w.im)
      have hB_le (Y : Matrix (Fin p) (Fin n) ℂ) (u₁ v₁ : Fin p ⊕ Fin n) :
          ‖linearizedResolvent Y w u₁ v₁‖ ≤ B :=
        (norm_linearizedResolvent_apply_le Y hw_im u₁ v₁).trans (le_max_right _ _)
      have ha_sq : ∑ x : Fin p, ‖a x‖ ^ 2 ≤ 1 := by
        have h1 : ‖WithLp.toLp 2 a‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (WithLp.toLp 2 a)]
        simpa only [EuclideanSpace.norm_sq_eq, one_pow] using h1
      have hb_sq : ∑ x : Fin p, ‖b x‖ ^ 2 ≤ 1 := by
        have h1 : ‖WithLp.toLp 2 b‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (WithLp.toLp 2 b)]
        simpa only [EuclideanSpace.norm_sq_eq, one_pow] using h1
      refine (integrable_const (((p : ℝ) * p * B) ^ (2 * k_m))).mono'
        (hS_cont.norm.pow (2 * k_m)).aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ (2 * k_m)
      have hsum_le : ‖offDiagBilin (Matrix.of X) w a b‖ ≤
          ∑ i : Fin p, ∑ j : Fin p, 1 * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, norm_zero]; positivity
        · simp only [hij, ↓reduceIte, norm_mul]
          have hai : ‖a i‖ ≤ 1 := le_one_of_sq_sum_le_one ha_sq i
          have hbj : ‖b j‖ ≤ 1 := le_one_of_sq_sum_le_one hb_sq j
          have hab : ‖a i‖ * ‖b j‖ ≤ 1 := by nlinarith [norm_nonneg (a i), norm_nonneg (b j)]
          exact mul_le_mul hab (hB_le _ _ _) (norm_nonneg _) zero_le_one
      simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hsum_le
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all _ fun X ↦ by positivity) hint_off (t ^ (2 * k_m))
    have hdiv : P.real E_off ≤ ((n : ℝ) ^ ε * Ψ ^ (2 * k_m)) / (t ^ (2 * k_m)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [mul_comm]
      exact hmarkov.trans hmom_bd
    have hsimp : ((n : ℝ) ^ ε * Ψ ^ (2 * k_m)) / (t ^ (2 * k_m)) =
        (2 : ℝ) ^ (2 * k_m) * (n : ℝ) ^ (-(((2 * k_m - 1 : ℕ) : ℝ) * ε)) := by
      have ht_pow : t ^ (2 * k_m) =
          ((2 : ℝ) ^ (2 * k_m))⁻¹ * (n : ℝ) ^ (((2 * k_m : ℕ) : ℝ) * ε) * Ψ ^ (2 * k_m) := by
        dsimp only [t]
        rw [mul_pow, mul_pow, one_div, inv_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε) (2 * k_m),
          ← Real.rpow_mul hn_pos.le, mul_comm ε]
      rw [ht_pow]
      have hψ_ne : Ψ ^ (2 * k_m) ≠ 0 := (pow_pos hΨ_pos (2 * k_m)).ne'
      have h2_ne : (2 : ℝ) ^ (2 * k_m) ≠ 0 := by positivity
      have hn_exp_eq :
          (n : ℝ) ^ ε * ((n : ℝ) ^ (((2 * k_m : ℕ) : ℝ) * ε))⁻¹ =
            (n : ℝ) ^ (-(((2 * k_m - 1 : ℕ) : ℝ) * ε)) := by
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
        congr 1
        have hsub : ((2 * k_m - 1 : ℕ) : ℝ) = ((2 * k_m : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hsub]; ring
      calc ((n : ℝ) ^ ε * Ψ ^ (2 * k_m)) /
              (((2 : ℝ) ^ (2 * k_m))⁻¹ * (n : ℝ) ^ (((2 * k_m : ℕ) : ℝ) * ε) * Ψ ^ (2 * k_m))
          = (2 : ℝ) ^ (2 * k_m) * ((n : ℝ) ^ ε * ((n : ℝ) ^ (((2 * k_m : ℕ) : ℝ) * ε))⁻¹) := by
            field_simp [hψ_ne, h2_ne]
        _ = (2 : ℝ) ^ (2 * k_m) * (n : ℝ) ^ (-(((2 * k_m - 1 : ℕ) : ℝ) * ε)) := by
            rw [hn_exp_eq]
    have hno : N_o ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
    have hconst : (2 : ℝ) ^ (2 * k_m) * (n : ℝ) ^ (-(((2 * k_m - 1 : ℕ) : ℝ) * ε)) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (-D) := by
      have hle_exp : (n : ℝ) ^ (-(((2 * k_m - 1 : ℕ) : ℝ) * ε)) ≤ (n : ℝ) ^ (-(D + 2)) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have hsplit : (n : ℝ) ^ (-(D + 2)) ≤ (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D) := by
        have h1 : (n : ℝ) ^ (-(D + 2)) ≤ (n : ℝ) ^ (-(D + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        have h2 : -(D + 1) = -(1 : ℝ) + (-D) := by ring
        rw [h2, Real.rpow_add hn_pos] at h1
        exact h1
      have hNo_bd := hNo n hno
      calc (2 : ℝ) ^ (2 * k_m) * (n : ℝ) ^ (-(((2 * k_m - 1 : ℕ) : ℝ) * ε))
          ≤ (2 : ℝ) ^ (2 * k_m) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D)) :=
            mul_le_mul_of_nonneg_left (hle_exp.trans hsplit) (by positivity)
        _ = (1 / 2 : ℝ) * (2 * (2 : ℝ) ^ (2 * k_m) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D) := by
            ring
        _ ≤ (1 / 2 : ℝ) * 1 * (n : ℝ) ^ (-D) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hNo_bd (by positivity)) (by positivity)
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-D) := by ring
    exact hdiv.trans (hsimp ▸ hconst)
  -- Deterministic subset inclusion: bad isotropic event ⊆ E_diagᶜ ∪ E_off
  have hnd : N_d ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hhalf_eps : (n : ℝ) ^ (ε / 2) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ε := by
    have h1 := hNd n hnd
    have hadd : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (-(ε / 2)) = 1 := by
      rw [← Real.rpow_add hn_pos]; simp
    have hadd2 : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hmul : 2 * (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε := by
      calc 2 * (n : ℝ) ^ (ε / 2)
          = (2 * (n : ℝ) ^ (-(ε / 2))) * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by
            rw [mul_assoc, ← mul_assoc ((n : ℝ) ^ (-(ε / 2))),
              mul_comm ((n : ℝ) ^ (-(ε / 2))), hadd, one_mul]
        _ ≤ 1 * (n : ℝ) ^ ε := by
            rw [hadd2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (n : ℝ) ^ ε := one_mul _
    linarith
  have hsub : {X : Fin p → Fin n → ℂ |
      (n : ℝ) ^ ε * Ψ <
        ‖⟪u, Matrix.toEuclideanLin
          (Matrix.sampleCovResolvent (Matrix.of X) w - m • 1) v⟫_ℂ‖} ⊆
      E_diagᶜ ∪ E_off := by
    intro X hX
    by_cases hD_in : X ∈ E_diag
    · right
      have hsplit := inner_sampleCovResolvent_sub_split (Matrix.of X) hw_im.ne' m u v
      have hdiag_le :
          ‖∑ i : Fin p, (star (u.ofLp i) * v.ofLp i) *
              (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m)‖ ≤
            (1 / 2 : ℝ) * (n : ℝ) ^ ε * Ψ := by
        have hu_sq : ∑ i : Fin p, ‖u.ofLp i‖ ^ 2 ≤ 1 := by
          have h1 : ‖u‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg u]
          simpa only [EuclideanSpace.norm_sq_eq, one_pow] using h1
        have hv_sq : ∑ i : Fin p, ‖v.ofLp i‖ ^ 2 ≤ 1 := by
          have h1 : ‖v‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg v]
          simpa only [EuclideanSpace.norm_sq_eq, one_pow] using h1
        have hcs := sum_mul_le_one_of_sq_sum_le_one
          (fun i ↦ norm_nonneg (u.ofLp i)) (fun i ↦ norm_nonneg (v.ofLp i)) hu_sq hv_sq
        calc ‖∑ i : Fin p, (star (u.ofLp i) * v.ofLp i) *
                (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m)‖
            ≤ ∑ i : Fin p, ‖(star (u.ofLp i) * v.ofLp i) *
                (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i : Fin p, (‖u.ofLp i‖ * ‖v.ofLp i‖) * ((n : ℝ) ^ (ε / 2) * Ψ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_mul, norm_mul, norm_star]
              have hgi := hD_in.1 i i
              simp only [↓reduceIte] at hgi
              exact mul_le_mul_of_nonneg_left hgi (by positivity)
          _ = (∑ i : Fin p, ‖u.ofLp i‖ * ‖v.ofLp i‖) * ((n : ℝ) ^ (ε / 2) * Ψ) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ((n : ℝ) ^ (ε / 2) * Ψ) :=
              mul_le_mul_of_nonneg_right hcs (by positivity)
          _ = (n : ℝ) ^ (ε / 2) * Ψ := one_mul _
          _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ ε) * Ψ :=
              mul_le_mul_of_nonneg_right hhalf_eps hΨ_pos.le
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ ε * Ψ := rfl
      have htri : ‖⟪u, Matrix.toEuclideanLin
            (Matrix.sampleCovResolvent (Matrix.of X) w - m • 1) v⟫_ℂ‖ ≤
          ‖∑ i : Fin p, (star (u.ofLp i) * v.ofLp i) *
            (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m)‖ +
          ‖offDiagBilin (Matrix.of X) w a b‖ := by
        rw [hsplit]; exact norm_add_le _ _
      have hoff_ge : t ≤ ‖offDiagBilin (Matrix.of X) w a b‖ := by
        change (n : ℝ) ^ ε * Ψ < _ at hX
        dsimp only [t]
        linarith
      exact pow_le_pow_left₀ ht_pos.le hoff_ge (2 * k_m)
    · exact Or.inl hD_in
  calc P.real {X : Fin p → Fin n → ℂ |
        (n : ℝ) ^ ε * Ψ <
          ‖⟪u, Matrix.toEuclideanLin
            (Matrix.sampleCovResolvent (Matrix.of X) w - m • 1) v⟫_ℂ‖}
      ≤ P.real (E_diagᶜ ∪ E_off) := measureReal_mono hsub
    _ ≤ P.real E_diagᶜ + P.real E_off := measureReal_union_le _ _
    _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-D) + (1 / 2 : ℝ) * (n : ℝ) ^ (-D) :=
        add_le_add hE_diag_prob hE_off_prob
    _ = (n : ℝ) ^ (-D) := by ring

/-! ### Section 4: Isotropic Local Law for General Sample Covariance Data Ensembles -/

/-- **Isotropic Local Marchenko–Pastur Law** (Bloemendal–Erdős–Knowles–Yau–Yin 2014):
for any `IsSampleCovarianceDataEnsemble P pDim X μ` with aspect ratio `pDim n / n ∈ [γMin, γMax]`,
and any deterministic vectors `u v : EuclideanSpace ℂ (Fin (pDim n))` with `‖u‖ ≤ 1` and `‖v‖ ≤ 1`,
uniformly over `w ∈ mpSpectralDomain n τ` and `n ≥ N₀`,
`(P n).real {ω | n^ε * mpControl 1 (pDim n / n) n w <`
`‖⟪u, Matrix.toEuclideanLin (Matrix.sampleCovResolvent (X n ω) w -`
`mpStieltjesScaled 1 (pDim n / n) w • 1) v⟫_ℂ‖} ≤ n^(-D)`. -/
theorem sampleCovariance_isotropic_local_law
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γMin γMax τ ε D : ℝ} {μ : ℕ → ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hdata : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      ∀ u v : EuclideanSpace ℂ (Fin (pDim n)), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        (P n).real {ω : Ω n |
          (n : ℝ) ^ ε * mpControl 1 ((pDim n : ℝ) / n) n w <
            ‖⟪u, Matrix.toEuclideanLin
              (Matrix.sampleCovResolvent (X n ω) w -
                mpStieltjesScaled 1 ((pDim n : ℝ) / n) w • 1) v⟫_ℂ‖} ≤
          (n : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀, hprod⟩ :=
    product_entry_isotropic_local_law hγMin hγ_le hτ hε hD μ
  refine ⟨N₀, hN₀, fun n hn w hw u v hu hv ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans hN₀ hn
  obtain ⟨hp, haem, hind, hmean, hvar, hmom⟩ :=
    (isSampleCovarianceDataEnsemble_def P pDim X μ).mp hdata n hn1
  obtain ⟨hγ_lo, hγ_hi⟩ := hγ_bounds n hn1
  let ν : Fin (pDim n) → Fin n → Measure ℂ := fun i j ↦ (P n).map (fun ω ↦ X n ω i j)
  have hmean_ν (i : Fin (pDim n)) (j : Fin n) : ∫ z, z ∂(ν i j) = 0 := by
    change ∫ z, id z ∂((P n).map (fun ω ↦ X n ω i j)) = 0
    rw [integral_map (haem i j) aestronglyMeasurable_id]; exact hmean i j
  have hvar_ν (i : Fin (pDim n)) (j : Fin n) : ∫ z, ‖z‖ ^ 2 ∂(ν i j) = (n : ℝ)⁻¹ := by
    dsimp only [ν]
    have hc : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
    rw [integral_map (haem i j) hc.aestronglyMeasurable]; exact hvar i j
  have hmom_ν (i : Fin (pDim n)) (j : Fin n) (r : ℕ) (hr : 1 ≤ r) :
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i j) ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i j) ≤ μ r := by
    obtain ⟨_, hmem_r⟩ := hmom r hr
    have hcont : Continuous (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) :=
      ((continuous_const.mul continuous_id).norm).pow r
    have hint_P : Integrable (fun ω ↦ ‖((Real.sqrt n : ℝ) : ℂ) * X n ω i j‖ ^ r) (P n) :=
      (hmem_r i j).1.integrable_norm_pow (Nat.cast_ne_zero.mpr (by omega))
    refine ⟨(integrable_map_measure hcont.aestronglyMeasurable (haem i j)).mpr hint_P, ?_⟩
    dsimp only [ν]; rw [integral_map (haem i j) hcont.aestronglyMeasurable]
    exact (hmem_r i j).2
  have hlaw := @hprod n (pDim n) hn hp hγ_lo hγ_hi ν
    (fun i j ↦ (Measure.isProbabilityMeasure_map_iff (haem i j)).mpr inferInstance)
    hmean_ν hvar_ν hmom_ν w hw u v hu hv
  let Φ : Ω n → Fin (pDim n) → Fin n → ℂ := fun ω i j ↦ X n ω i j
  have hΦ_aem : AEMeasurable Φ (P n) :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ haem i j
  have hmap_eq : (P n).map Φ = Measure.pi (entryRowMeasure ν) := by
    refine @eq_pi_entryRowMeasure_of_map_uncurry (pDim n) n _ ν
      (fun i j ↦ (Measure.isProbabilityMeasure_map_iff (haem i j)).mpr inferInstance) ?_
    let g : (Fin (pDim n) → Fin n → ℂ) → (Fin (pDim n) × Fin n → ℂ) :=
      fun Y idx ↦ Y idx.1 idx.2
    have hg : Measurable g :=
      measurable_pi_iff.mpr fun idx ↦
        (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hΦ_aem]
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun idx : Fin (pDim n) × Fin n ↦
      haem idx.1 idx.2)).mp hind
  let S : Set (Fin (pDim n) → Fin n → ℂ) := {Y |
    (n : ℝ) ^ ε * mpControl 1 ((pDim n : ℝ) / n) n w <
      ‖⟪u, Matrix.toEuclideanLin
        (Matrix.sampleCovResolvent (Matrix.of Y) w -
          mpStieltjesScaled 1 ((pDim n : ℝ) / n) w • 1) v⟫_ℂ‖}
  have hS_meas : MeasurableSet S := by
    have hw_im : 0 < w.im := ((mpSpectralDomain_def n τ w).mp hw).1
    have hcont_entry (a b : Fin (pDim n) ⊕ Fin n) :
        Continuous (fun Y : Fin (pDim n) → Fin n → ℂ ↦
          linearizedResolvent (Matrix.of Y) w a b) := by
      have hrew : (fun Y : Fin (pDim n) → Fin n → ℂ ↦
            linearizedResolvent (Matrix.of Y) w a b) =
          fun Y ↦ linearizedResolvent (zeroRows (Matrix.of Y) ∅) w a b := by
        funext Y; rw [zeroRows_empty]
      rw [hrew]
      exact continuous_linearizedResolvent_entry hw_im.ne' ∅ a b
    have hcont_inner : Continuous (fun Y : Fin (pDim n) → Fin n → ℂ ↦
        ⟪u, Matrix.toEuclideanLin
          (Matrix.sampleCovResolvent (Matrix.of Y) w -
            mpStieltjesScaled 1 ((pDim n : ℝ) / n) w • 1) v⟫_ℂ) := by
      have heq : (fun Y : Fin (pDim n) → Fin n → ℂ ↦
            ⟪u, Matrix.toEuclideanLin
              (Matrix.sampleCovResolvent (Matrix.of Y) w -
                mpStieltjesScaled 1 ((pDim n : ℝ) / n) w • 1) v⟫_ℂ) =
          fun Y ↦
            (∑ i : Fin (pDim n), (star (u.ofLp i) * v.ofLp i) *
              (linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl i) -
                mpStieltjesScaled 1 ((pDim n : ℝ) / n) w)) +
            offDiagBilin (Matrix.of Y) w (fun i ↦ star (u.ofLp i)) (fun j ↦ v.ofLp j) := by
        funext Y
        exact inner_sampleCovResolvent_sub_split (Matrix.of Y) hw_im.ne' _ u v
      rw [heq]
      refine (continuous_finset_sum_complex Finset.univ fun i _ ↦
        continuous_const.mul ((hcont_entry _ _).sub continuous_const)).add ?_
      refine continuous_finset_sum_complex Finset.univ fun i _ ↦
        continuous_finset_sum_complex Finset.univ fun j _ ↦ ?_
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; exact continuous_const
      · simp only [hij, ↓reduceIte]; exact continuous_const.mul (hcont_entry _ _)
    exact (isOpen_lt continuous_const hcont_inner.norm).measurableSet
  have hpre : {ω : Ω n |
      (n : ℝ) ^ ε * mpControl 1 ((pDim n : ℝ) / n) n w <
        ‖⟪u, Matrix.toEuclideanLin
          (Matrix.sampleCovResolvent (X n ω) w -
            mpStieltjesScaled 1 ((pDim n : ℝ) / n) w • 1) v⟫_ℂ‖} = Φ ⁻¹' S := by
    ext ω; rfl
  rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable hΦ_aem hS_meas, hmap_eq]
  exact hlaw

end ProbabilityTheory
