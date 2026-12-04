/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.ApproximationDomain
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.SuccessiveMinima
public import TauCeti.RingTheory.MvPolynomial.FormIndex.Dehomogenize
public import TauCeti.RingTheory.MvPolynomial.FormIndex.Hyperplane
public import TauCeti.RingTheory.MvPolynomial.FormIndex.Specialization
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.BlockSubst
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.ChainRule
public import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous
public import PaperLib.NumberTheory.DiophantineApproximation.SchmidtMinima

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Subspace

/-!
# Evaluation step for Schmidt's Subspace Theorem

This module provides the two key ingredients linking the auxiliary multihomogeneous polynomial to
`formIndex` along the cofactor hyperplanes:

* `NumberField.SchmidtEval.exists_hasseDeriv_aeval_blockLinearForm_ne_zero_of_formIndex_lt`:
  if `formIndex d M P < t`, then some Hasse derivative `∂^I P` of weighted block order `< t`
  remains nonzero when restricted via `blockLinearForm` to the hyperplanes `ker (M h)`.
* `NumberField.SchmidtEval.formIndex_ge_of_eval_step`:
  combining Evertse's subspace-grid nonvanishing lemma with archimedean `ℓ¹`-norm bounds,
  nonarchimedean Gauss-norm bounds, and the product formula yields the lower bound
  `m * ε₀ ≤ formIndex d M P`.
-/

public section

open Finset Module MvPolynomial NumberField NumberField.mixedEmbedding
open TauCeti.NumberField NumberField.SchmidtMinima
open scoped ENNReal Matrix Pointwise

namespace NumberField.SchmidtEval

/-! ### Section 1: From `formIndex < t` to a nonzero restricted Hasse derivative -/

section FormIndexBridge

/-- Restricting a polynomial by setting variables outside `S` to `0` preserves coefficients
supported inside `S`. -/
private lemma coeff_aeval_ite_zero {K σ : Type*} [CommSemiring K]
    (p : σ → Prop) [DecidablePred p] (F : MvPolynomial σ K) (ν : σ →₀ ℕ)
    (hν : ∀ s ∈ ν.support, p s) :
    (aeval (fun s ↦ if p s then X s else (0 : MvPolynomial σ K)) F).coeff ν = F.coeff ν := by
  classical
  let φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    aeval fun s ↦ if p s then X s else (0 : MvPolynomial σ K)
  have hmon (α : σ →₀ ℕ) : (φ (monomial α (1 : K))).coeff ν = if α = ν then 1 else 0 := by
    by_cases hα : ∀ s ∈ α.support, p s
    · have hfix : φ (monomial α (1 : K)) = monomial α (1 : K) := by
        rw [monomial_eq, C_1, one_mul, map_finsuppProd]
        refine Finsupp.prod_congr fun s hs ↦ ?_
        simp [φ, hα s hs]
      rw [hfix, coeff_monomial]
    · push Not at hα
      obtain ⟨s, hs, hns⟩ := hα
      have hzero : φ (monomial α (1 : K)) = 0 := by
        rw [monomial_eq, C_1, one_mul, map_finsuppProd, Finsupp.prod]
        refine Finset.prod_eq_zero hs ?_
        simp [φ, hns, zero_pow (Finsupp.mem_support_iff.mp hs)]
      have hne : α ≠ ν := fun h ↦ hns (hν s (h ▸ hs))
      simp [hzero, hne]
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  calc ∑ α ∈ F.support, (φ (monomial α (F.coeff α))).coeff ν
      = ∑ α ∈ F.support, F.coeff α * (φ (monomial α (1 : K))).coeff ν := by
        refine sum_congr rfl fun α _ ↦ ?_
        have hsm : monomial α (F.coeff α) = C (F.coeff α) * monomial α (1 : K) := by
          rw [monomial_eq, monomial_eq, C_1, one_mul]
        rw [hsm, map_mul, algHom_C, algebraMap_eq, coeff_C_mul]
    _ = ∑ α ∈ F.support, if α = ν then F.coeff α else 0 := by
        refine sum_congr rfl fun α _ ↦ by rw [hmon α]; split_ifs <;> simp
    _ = F.coeff ν := by
        by_cases hmem : ν ∈ F.support
        · rw [sum_ite_eq' F.support ν (fun α ↦ F.coeff α)]
          simp [hmem]
        · rw [sum_ite_eq' F.support ν (fun α ↦ F.coeff α)]
          simp [hmem, (notMem_support_iff.mp hmem).symm]

/-- If `formIndex d M P < ENNReal.ofReal t` along nonzero forms `M h` with hyperplane bases `b h`,
then there is a derivative order `I` of weighted block order `< t` whose Hasse derivative
`hasseDeriv I P` restricts nontrivially along `blockLinearForm` to the hyperplanes `ker (M h)`. -/
theorem exists_hasseDeriv_aeval_blockLinearForm_ne_zero_of_formIndex_lt
    {K : Type*} [Field K] [CharZero K] {m n : ℕ} (_hn : 2 ≤ n)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    {M : Fin m → Fin n → K} (hM : ∀ h, M h ≠ 0)
    {b : Fin m → Fin (n - 1) → Fin n → K}
    (hb_li : ∀ h, LinearIndependent K (b h))
    (hb_ker : ∀ h a, M h ⬝ᵥ b h a = 0)
    {P : MvPolynomial (Fin m × Fin n) K} {t : ℝ} (ht : 0 < t)
    (hidx : MvPolynomial.formIndex d M P < ENNReal.ofReal t) :
    ∃ I : Fin m × Fin n →₀ ℕ,
      ∑ h : Fin m, (∑ l : Fin n, (I (h, l) : ℝ)) / d h < t ∧
      aeval (blockLinearForm (fun h l a ↦ b h a l)) (hasseDeriv I P) ≠ 0 := by
  classical
  choose i₀ hi₀ using fun h ↦ Function.ne_iff.mp (hM h)
  let Q : MvPolynomial (Fin m × Fin n) K := substFormInv M i₀ P
  let g : Fin m × Fin n → MvPolynomial (Fin m × Fin n) K :=
    fun p ↦ if p.2 = i₀ p.1 then ∑ l, C (M p.1 l) * X (p.1, l) else X p
  have hsubst : substForm M i₀ = aeval g := by
    ext ⟨h, l⟩
    dsimp only [g]
    by_cases hl : l = i₀ h
    · subst hl
      simp [substForm_X_self]
    · simp [hl, substForm_X_of_ne]
  have hP_eq : P = aeval g Q := by
    rw [← hsubst, substForm_substFormInv hi₀ P]
  have hg_hom : ∀ s, (g s).IsHomogeneous 1 := fun s ↦ by
    dsimp only [g]
    split_ifs
    · exact IsHomogeneous.sum _ _ _ fun l _ ↦ isHomogeneous_C_mul_X _ _
    · exact isHomogeneous_X K s
  -- Extract a monomial `μ ∈ Q.support` achieving weighted order `< t`.
  rw [formIndex_eq_iInf hi₀ P] at hidx
  obtain ⟨μ, hμ_supp, hμ_lt_enn⟩ := by
    simpa only [iInf_lt_iff] using hidx
  have hμ_lt : ∑ h : Fin m, (μ (h, i₀ h) : ℝ) / d h < t := by
    have hconv : ∑ h : Fin m, (μ (h, i₀ h) : ℝ≥0∞) / (d h : ℝ≥0∞) =
        ENNReal.ofReal (∑ h : Fin m, (μ (h, i₀ h) : ℝ) / d h) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun h _ ↦ by positivity]
      refine sum_congr rfl fun h _ ↦ ?_
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hd h)), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    rw [hconv, ENNReal.ofReal_lt_ofReal_iff ht] at hμ_lt_enn
    exact hμ_lt_enn
  -- Choose derivative order `I` supported on `{(h, i₀ h)}` with `I (h, i₀ h) = μ (h, i₀ h)`.
  let k : Fin m → ℕ := fun h ↦ μ (h, i₀ h)
  let I : Fin m × Fin n →₀ ℕ := ∑ h : Fin m, Finsupp.single (h, i₀ h) (k h)
  have hI_apply (h : Fin m) (l : Fin n) : I (h, l) = if l = i₀ h then k h else 0 := by
    have hsum_apply (s : Finset (Fin m)) (p : Fin m × Fin n) :
        (∑ h' ∈ s, Finsupp.single (h', i₀ h') (k h')) p =
          ∑ h' ∈ s, Finsupp.single (h', i₀ h') (k h') p := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [sum_insert ha]
    change (∑ h' ∈ univ, Finsupp.single (h', i₀ h') (k h')) (h, l) = _
    rw [hsum_apply]
    by_cases hl : l = i₀ h
    · subst hl
      simp only [↓reduceIte]
      rw [sum_eq_single h]
      · simp
      · intro h' _ hne
        simp [hne]
      · intro hm; exact (hm (mem_univ h)).elim
    · simp only [hl, ↓reduceIte]
      refine sum_eq_zero fun h' _ ↦ ?_
      rw [Finsupp.single_apply]
      split_ifs with heq
      · cases heq; exact (hl rfl).elim
      · rfl
  have hI_sum (h : Fin m) : ∑ l : Fin n, (I (h, l) : ℝ) = (k h : ℝ) := by
    rw [sum_eq_single (i₀ h)]
    · simp [hI_apply]
    · intro l _ hl; simp [hI_apply, hl]
    · intro hm; exact (hm (mem_univ _)).elim
  have hI_ord : ∑ h : Fin m, (∑ l : Fin n, (I (h, l) : ℝ)) / d h < t := by
    simpa only [hI_sum] using hμ_lt
  -- Compute `hasseDeriv I P = (∏ h, M h (i₀ h) ^ k h) • substForm M i₀ (hasseDeriv I Q)`.
  have hderiv_eq : hasseDeriv I P =
      (∏ h : Fin m, M h (i₀ h) ^ k h) • aeval g (hasseDeriv I Q) := by
    rw [hP_eq, hasseDeriv_aeval hg_hom I Q]
    have hI_mem : I ∈ (univ : Finset (Fin m × Fin n)).finsuppAntidiag I.degree := by
      rw [mem_finsuppAntidiag]
      exact ⟨by rw [Finsupp.degree_eq_sum], subset_univ _⟩
    rw [sum_eq_single I]
    · congr 1
      -- Extract `[X^I] aeval g (monomial I 1)` by killing variables off `(h, i₀ h)`.
      let π₀ : MvPolynomial (Fin m × Fin n) K →ₐ[K] MvPolynomial (Fin m × Fin n) K :=
        aeval fun p ↦ if p.2 = i₀ p.1 then X p else (0 : MvPolynomial (Fin m × Fin n) K)
      have hI_supp : ∀ p ∈ I.support, p.2 = i₀ p.1 := by
        intro ⟨h, l⟩ hp
        rw [Finsupp.mem_support_iff, hI_apply] at hp
        by_contra hne
        simp [hne] at hp
      rw [← coeff_aeval_ite_zero (fun p : Fin m × Fin n ↦ p.2 = i₀ p.1)
        (aeval g (monomial I (1 : K))) I hI_supp]
      have hmonI : monomial I (1 : K) = ∏ h : Fin m, X (h, i₀ h) ^ k h := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fintype.prod_prod_type]
        refine prod_congr rfl fun h _ ↦ ?_
        rw [prod_eq_single (i₀ h)]
        · simp [hI_apply]
        · intro l _ hl; simp [hI_apply, hl]
        · intro hm; exact (hm (mem_univ _)).elim
      have hπg : π₀ (aeval g (monomial I (1 : K))) =
          C (∏ h : Fin m, M h (i₀ h) ^ k h) * monomial I (1 : K) := by
        rw [hmonI, map_prod, map_prod]
        have hfac (h : Fin m) :
            π₀ (aeval g ((X (h, i₀ h) : MvPolynomial (Fin m × Fin n) K) ^ k h)) =
              C (M h (i₀ h) ^ k h) * X (h, i₀ h) ^ k h := by
          rw [map_pow, map_pow, aeval_X]
          dsimp only [g]
          rw [ite_eq_left_iff.mpr (fun h' ↦ (h' rfl).elim), map_sum, sum_eq_single (i₀ h)]
          · rw [map_mul, algHom_C, algebraMap_eq]
            simp only [π₀, aeval_X, ↓reduceIte, mul_pow, map_pow]
          · intro l _ hl
            rw [map_mul, algHom_C, algebraMap_eq]
            simp [π₀, hl]
          · intro hm; exact (hm (mem_univ _)).elim
        simp_rw [hfac, prod_mul_distrib, ← map_prod]
      change (π₀ (aeval g (monomial I (1 : K)))).coeff I = _
      rw [hπg, coeff_C_mul, coeff_monomial]
      simp
    · intro e _ heI
      have hcoeff0 : (aeval g (monomial e (1 : K))).coeff I = 0 := by
        by_contra hne
        -- First show `e (h, l) = 0` for all `l ≠ i₀ h`.
        have hoff : ∀ h l, l ≠ i₀ h → e (h, l) = 0 := by
          intro h l hl
          by_contra he0
          have hle : Finsupp.single (h, l) 1 ≤ e := by
            intro p
            by_cases hp : p = (h, l)
            · subst hp; simp; omega
            · simp [Ne.symm hp]
          have hsplit : monomial e (1 : K) =
              X (h, l) * monomial (e - Finsupp.single (h, l) 1) 1 := by
            rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
          have hdiv : aeval g (monomial e (1 : K)) =
              X (h, l) * aeval g (monomial (e - Finsupp.single (h, l) 1) (1 : K)) := by
            rw [hsplit, map_mul, aeval_X]
            simp [g, hl]
          have hcoeff_div0 :
              (X (h, l) * aeval g (monomial (e - Finsupp.single (h, l) 1) (1 : K))).coeff I =
                0 := by
            rw [MvPolynomial.coeff_mul]
            refine sum_eq_zero fun p hp ↦ ?_
            have hsum := mem_antidiagonal.mp hp
            have hp1 : p.1 (h, l) = 0 := by
              have h0 : p.1 (h, l) + p.2 (h, l) = 0 := by
                rw [← Finsupp.add_apply, hsum, hI_apply]
                simp [hl]
              omega
            have hne1 : Finsupp.single (h, l) 1 ≠ p.1 := fun h1 ↦ by
              have := congrArg (fun f : Fin m × Fin n →₀ ℕ ↦ f (h, l)) h1
              simp [hp1] at this
            rw [MvPolynomial.coeff_X]
            simp [hne1]
          exact hne (hdiv ▸ hcoeff_div0)
        -- Next show `e (h, i₀ h) = k h` by block weighted homogeneity of `g`.
        have hon : ∀ h, e (h, i₀ h) = k h := by
          intro h
          let wh : Fin m × Fin n → ℕ := fun p ↦ if p.1 = h then 1 else 0
          have hg_wh : ∀ p, (g p).IsWeightedHomogeneous wh (wh p) := fun p ↦ by
            dsimp only [g]
            split_ifs
            · exact IsWeightedHomogeneous.sum _ _ _ fun l _ ↦
                (isWeightedHomogeneous_X K wh (p.1, l)).C_mul (M p.1 l)
            · exact isWeightedHomogeneous_X K wh p
          have hwh := IsWeightedHomogeneous.aeval
            (isWeightedHomogeneous_monomial wh e (1 : K) rfl) hg_wh
          have hwt : Finsupp.weight wh I = Finsupp.weight wh e := hwh hne
          rw [Finsupp.weight_ite_fst_eq_sum, Finsupp.weight_ite_fst_eq_sum] at hwt
          have hlhs : ∑ l : Fin n, I (h, l) = k h := by
            rw [sum_eq_single (i₀ h)]
            · simp [hI_apply]
            · intro l _ hl; simp [hI_apply, hl]
            · intro hm; exact (hm (mem_univ _)).elim
          have hrhs : ∑ l : Fin n, e (h, l) = e (h, i₀ h) := by
            rw [sum_eq_single (i₀ h)]
            · intro l _ hl; exact hoff h l hl
            · intro hm; exact (hm (mem_univ _)).elim
          omega
        apply heI
        ext ⟨h, l⟩
        rw [hI_apply]
        split_ifs with hl
        · subst hl; exact hon h
        · exact hoff h l hl
      rw [hcoeff0, zero_smul]
    · intro hnot; exact (hnot hI_mem).elim
  -- Restrict `hasseDeriv I Q` to `X (h, i₀ h) = 0`; its coefficient at `μ - I` is `Q.coeff μ ≠ 0`.
  let R : MvPolynomial (Fin m × Fin n) K :=
    aeval (fun p ↦ if p.2 ≠ i₀ p.1 then X p else (0 : MvPolynomial (Fin m × Fin n) K))
      (hasseDeriv I Q)
  have hI_le_μ : I ≤ μ := fun ⟨h, l⟩ ↦ by
    rw [hI_apply]
    split_ifs with hl
    · subst hl; exact le_rfl
    · exact Nat.zero_le _
  let ν : Fin m × Fin n →₀ ℕ := μ - I
  have hν_supp : ∀ p ∈ ν.support, p.2 ≠ i₀ p.1 := by
    intro ⟨h, l⟩ hp heq
    dsimp only at heq
    subst heq
    simp [ν, k, hI_apply] at hp
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hcoeff := coeff_aeval_ite_zero (fun p : Fin m × Fin n ↦ p.2 ≠ i₀ p.1)
      (hasseDeriv I Q) ν hν_supp
    change R.coeff ν = (hasseDeriv I Q).coeff ν at hcoeff
    have hzero : (0 : MvPolynomial (Fin m × Fin n) K).coeff ν = 0 := by simp
    rw [hR0, hzero, hasseDeriv_coeff] at hcoeff
    have hadd : ν + I = μ := tsub_add_cancel_of_le hI_le_μ
    have hprod1 : I.prod (fun p r ↦ (ν p + r).choose r) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun ⟨h, l⟩ hp ↦ ?_
      have hp_eq : l = i₀ h := by
        rw [Finsupp.mem_support_iff] at hp
        by_contra hne
        exact hp (by rw [hI_apply]; simp [hne])
      have hνp : ν (h, l) = 0 := by
        rw [Finsupp.tsub_apply, hI_apply]
        simp [k, hp_eq]
      simp [hνp]
    rw [hprod1, hadd, Nat.cast_one, one_mul] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hμ_supp) hcoeff.symm
  -- Find an evaluation point `z` with `eval z R ≠ 0` (since `K` is infinite).
  obtain ⟨z, hz⟩ : ∃ z : Fin m × Fin n → K, eval z R ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hR_ne (MvPolynomial.funext fun z ↦ by simpa using hall z)
  let z' : Fin m × Fin n → K := fun p ↦ if p.2 ≠ i₀ p.1 then z p else 0
  have hz'_ne : eval z' (hasseDeriv I Q) ≠ 0 := by
    have heq : eval z R = eval z' (hasseDeriv I Q) := by
      dsimp only [R]
      rw [← aeval_eq_eval, ← aeval_eq_eval, comp_aeval_apply]
      have hfn : (fun p : Fin m × Fin n ↦
          aeval z (if p.2 ≠ i₀ p.1 then X p else (0 : MvPolynomial (Fin m × Fin n) K))) = z' := by
        ext p
        simp only [z', aeval_eq_eval]
        split_ifs <;> simp
      rw [hfn]
    exact heq ▸ hz
  -- Realize `z'` on the hyperplanes `ker (M h)` via the linear map `u ↦ ∑ a, u a • b h a`.
  have hsurj (h : Fin m) : ∃ u : Fin (n - 1) → K,
      ∀ l : Fin n, l ≠ i₀ h → ∑ a, u a * b h a l = z (h, l) := by
    let Φ : (Fin (n - 1) → K) →ₗ[K] ({l : Fin n // l ≠ i₀ h} → K) :=
      { toFun := fun u l ↦ ∑ a, u a * b h a l.1
        map_add' := fun u₁ u₂ ↦ by ext l; simp [add_mul, sum_add_distrib]
        map_smul' := fun r u ↦ by ext l; simp [mul_assoc, mul_sum] }
    have hinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      let v : Fin n → K := ∑ a, u a • b h a
      have hv_off : ∀ l ≠ i₀ h, v l = 0 := fun l hl ↦ by
        have := congrFun hu ⟨l, hl⟩
        simpa [Φ, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have hv_dot : M h ⬝ᵥ v = 0 := by
        simp only [v, dotProduct_sum, dotProduct_smul, hb_ker, smul_zero, sum_const_zero]
      have hv_on : v (i₀ h) = 0 := by
        rw [dotProduct, ← add_sum_erase univ (fun l ↦ M h l * v l) (mem_univ (i₀ h))] at hv_dot
        have hrest : ∑ l ∈ univ.erase (i₀ h), M h l * v l = 0 :=
          sum_eq_zero fun l hl ↦ by rw [hv_off l (mem_erase.mp hl).1, mul_zero]
        rw [hrest, add_zero] at hv_dot
        exact (mul_eq_zero.mp hv_dot).resolve_left (hi₀ h)
      have hv0 : v = 0 := funext fun l ↦ by
        by_cases hl : l = i₀ h
        · exact hl ▸ hv_on
        · exact hv_off l hl
      have hli := Fintype.linearIndependent_iff.mp (hb_li h) u hv0
      exact funext hli
    have hcard_sub : Fintype.card {l : Fin n // l ≠ i₀ h} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hfr : finrank K (Fin (n - 1) → K) = finrank K ({l : Fin n // l ≠ i₀ h} → K) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, hcard_sub]
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj
    obtain ⟨u, hu⟩ := hsur (fun l ↦ z (h, l.1))
    exact ⟨u, fun l hl ↦ congrFun hu ⟨l, hl⟩⟩
  choose u hu using hsurj
  -- Evaluate the restricted derivative at `t₀ (h, a) := u h a` and obtain a nonzero value.
  refine ⟨I, hI_ord, fun hzero ↦ ?_⟩
  let t₀ : Fin m × Fin (n - 1) → K := fun p ↦ u p.1 p.2
  have hev0 : eval t₀ (aeval (blockLinearForm (fun h l a ↦ b h a l)) (hasseDeriv I P)) = 0 := by
    rw [hzero, map_zero]
  rw [eval_aeval_blockLinearForm, hderiv_eq, ← aeval_eq_eval, map_smul, smul_eq_mul,
    aeval_eq_eval] at hev0
  let y : Fin m × Fin n → K := fun p ↦ ∑ a, b p.1 a p.2 * t₀ (p.1, a)
  have hevg : eval y (aeval g (hasseDeriv I Q)) = eval z' (hasseDeriv I Q) := by
    rw [← aeval_eq_eval, ← aeval_eq_eval, comp_aeval_apply]
    have hfn : (fun p : Fin m × Fin n ↦ aeval y (g p)) = z' := by
      ext ⟨h, l⟩
      simp only [aeval_eq_eval, g, z']
      by_cases hl : l = i₀ h
      · subst hl
        simp only [↓reduceIte, ne_eq, not_true_eq_false, map_sum]
        calc ∑ j : Fin n, eval y (C (M h j) * X (h, j))
            = ∑ j : Fin n, M h j * ∑ a : Fin (n - 1), u h a * b h a j := by
              refine sum_congr rfl fun j _ ↦ ?_
              simp only [map_mul, eval_C, eval_X, y, t₀, mul_comm]
          _ = ∑ a : Fin (n - 1), u h a * (M h ⬝ᵥ b h a) := by
              simp_rw [mul_sum, dotProduct]
              rw [sum_comm]
              refine sum_congr rfl fun a _ ↦ ?_
              rw [mul_sum]
              refine sum_congr rfl fun j _ ↦ by ring
          _ = 0 := sum_eq_zero fun a _ ↦ by rw [hb_ker h a, mul_zero]
      · simp only [hl, ↓reduceIte, ne_eq, not_false_eq_true, eval_X]
        simpa only [y, t₀, mul_comm] using hu h l hl
    rw [hfn]
  have hev0' : (∏ h : Fin m, M h (i₀ h) ^ k h) * eval z' (hasseDeriv I Q) = 0 := by
    simpa only [y, hevg] using hev0
  have hprod_ne : ∏ h : Fin m, M h (i₀ h) ^ k h ≠ 0 :=
    prod_ne_zero_iff.mpr fun h _ ↦ pow_ne_zero _ (hi₀ h)
  exact hz'_ne ((mul_eq_zero.mp hev0').resolve_left hprod_ne)

end FormIndexBridge

/-! ### Section 2: Polynomial norm bounds and the evaluation step -/

section L1NormBounds

variable {K : Type*} [Field K]

/-- The `ℓ¹` norm of the coefficients of a multivariate polynomial at an absolute value `v`. -/
private noncomputable def L1Norm {σ : Type*} (v : AbsoluteValue K ℝ) (F : MvPolynomial σ K) : ℝ :=
  ∑ μ ∈ F.support, v (F.coeff μ)

private lemma L1Norm_nonneg {σ : Type*} (v : AbsoluteValue K ℝ) (F : MvPolynomial σ K) :
    0 ≤ L1Norm v F :=
  sum_nonneg fun _ _ ↦ v.nonneg _

private lemma L1Norm_add {σ : Type*} (v : AbsoluteValue K ℝ) (F G : MvPolynomial σ K) :
    L1Norm v (F + G) ≤ L1Norm v F + L1Norm v G := by
  classical
  let S := F.support ∪ G.support
  have hsub : (F + G).support ⊆ S := support_add
  calc L1Norm v (F + G)
      = ∑ μ ∈ S, v ((F + G).coeff μ) :=
        sum_subset hsub fun μ _ hμ ↦ by rw [notMem_support_iff.mp hμ, map_zero]
    _ ≤ ∑ μ ∈ S, (v (F.coeff μ) + v (G.coeff μ)) :=
        sum_le_sum fun μ _ ↦ by
          rw [← lcoeff_apply (R := K), map_add, lcoeff_apply, lcoeff_apply]
          exact v.add_le _ _
    _ = (∑ μ ∈ S, v (F.coeff μ)) + ∑ μ ∈ S, v (G.coeff μ) := sum_add_distrib
    _ = L1Norm v F + L1Norm v G := by
        congr 1
        · exact (sum_subset subset_union_left fun μ _ hμ ↦ by
            rw [notMem_support_iff.mp hμ, map_zero]).symm
        · exact (sum_subset subset_union_right fun μ _ hμ ↦ by
            rw [notMem_support_iff.mp hμ, map_zero]).symm

private lemma L1Norm_sum {σ ι : Type*} (v : AbsoluteValue K ℝ) (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    L1Norm v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, L1Norm v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L1Norm]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (L1Norm_add v _ _).trans (add_le_add le_rfl ih)

private lemma L1Norm_C_mul {σ : Type*} (v : AbsoluteValue K ℝ) (a : K) (F : MvPolynomial σ K) :
    L1Norm v (C a * F) ≤ v a * L1Norm v F := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [L1Norm]
  · have hsub : (C a * F).support ⊆ F.support := by
      intro μ hμ
      rw [MvPolynomial.mem_support_iff, coeff_C_mul] at hμ
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hμ)
    refine le_of_eq ?_
    calc L1Norm v (C a * F)
        = ∑ μ ∈ F.support, v ((C a * F).coeff μ) := by
          rw [L1Norm]
          exact sum_subset hsub fun μ _ hμ ↦ by rw [notMem_support_iff.mp hμ, map_zero]
      _ = ∑ μ ∈ F.support, v a * v (F.coeff μ) :=
          sum_congr rfl fun μ _ ↦ by rw [coeff_C_mul, map_mul]
      _ = v a * L1Norm v F := (mul_sum _ _ _).symm

private lemma L1Norm_X {σ : Type*} (v : AbsoluteValue K ℝ) (s : σ) :
    L1Norm v (X s : MvPolynomial σ K) = 1 := by
  simp [L1Norm, support_X]

private lemma L1Norm_mul {σ : Type*} (v : AbsoluteValue K ℝ) (F G : MvPolynomial σ K) :
    L1Norm v (F * G) ≤ L1Norm v F * L1Norm v G := by
  classical
  calc L1Norm v (F * G)
      ≤ ∑ μ ∈ (F * G).support, ∑ p ∈ antidiagonal μ, v (F.coeff p.1) * v (G.coeff p.2) := by
        refine sum_le_sum fun μ _ ↦ ?_
        rw [coeff_mul]
        refine (v.sum_le _ _).trans_eq ?_
        exact sum_congr rfl fun p _ ↦ map_mul v _ _
    _ ≤ ∑ μ ∈ (F * G).support,
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1 ∈ F.support ∧ p.2 ∈ G.support),
            v (F.coeff p.1) * v (G.coeff p.2) := by
        refine sum_le_sum fun μ _ ↦ ?_
        rw [sum_filter]
        refine sum_le_sum fun p _ ↦ ?_
        split_ifs with hp
        · exact le_rfl
        · have h0 : F.coeff p.1 = 0 ∨ G.coeff p.2 = 0 := by
            by_contra h
            push Not at h
            exact hp ⟨MvPolynomial.mem_support_iff.mpr h.1, MvPolynomial.mem_support_iff.mpr h.2⟩
          rcases h0 with h0 | h0 <;> simp [h0]
    _ = ∑ p ∈ (F * G).support.biUnion
          (fun μ ↦ (antidiagonal μ).filter (fun p ↦ p.1 ∈ F.support ∧ p.2 ∈ G.support)),
          v (F.coeff p.1) * v (G.coeff p.2) := by
        rw [sum_biUnion]
        intro μ₁ _ μ₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        exact hne ((mem_antidiagonal.mp (mem_filter.mp hp1).1).symm.trans
          (mem_antidiagonal.mp (mem_filter.mp hp2).1))
    _ ≤ ∑ p ∈ F.support ×ˢ G.support, v (F.coeff p.1) * v (G.coeff p.2) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ mul_nonneg (v.nonneg _) (v.nonneg _)
        intro p hp
        obtain ⟨_, _, hp'⟩ := mem_biUnion.mp hp
        exact mem_product.mpr (mem_filter.mp hp').2
    _ = L1Norm v F * L1Norm v G := by
        rw [sum_product, L1Norm, L1Norm, sum_mul]
        simp only [← mul_sum]

private lemma L1Norm_pow {σ : Type*} (v : AbsoluteValue K ℝ) (F : MvPolynomial σ K) (k : ℕ) :
    L1Norm v (F ^ k) ≤ L1Norm v F ^ k := by
  induction k with
  | zero => simp [L1Norm]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (L1Norm_mul v _ _).trans (mul_le_mul_of_nonneg_right ih (L1Norm_nonneg v F))

private lemma L1Norm_prod {σ ι : Type*} (v : AbsoluteValue K ℝ) (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    L1Norm v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, L1Norm v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L1Norm]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (L1Norm_mul v _ _).trans (mul_le_mul_of_nonneg_left ih (L1Norm_nonneg v (f a)))

/-- Bound on `L1Norm` under `blockSubst B` for a multihomogeneous polynomial. -/
private lemma L1Norm_blockSubst_le {m n : ℕ} (v : AbsoluteValue K ℝ)
    (B : Matrix (Fin n) (Fin n) K) {d' d : Fin m → ℕ} (hd' : ∀ h, d' h ≤ d h)
    {F : MvPolynomial (Fin m × Fin n) K} (hF : F.IsMultiHomogeneous d') :
    let M_B : ℝ := max 1 (∑ j : Fin n, ∑ i : Fin n, v (B j i))
    L1Norm v (blockSubst B F) ≤ L1Norm v F * M_B ^ (∑ h : Fin m, d h) := by
  classical
  intro M_B
  have hMB1 : 1 ≤ M_B := le_max_left _ _
  have hX (p : Fin m × Fin n) : L1Norm v (blockSubst B (X p : MvPolynomial (Fin m × Fin n) K)) ≤
      M_B := by
    rw [blockSubst_X]
    refine (L1Norm_sum v _ _).trans ?_
    refine (sum_le_sum fun i _ ↦ (L1Norm_C_mul v _ _).trans_eq (by rw [L1Norm_X, mul_one])).trans ?_
    exact (single_le_sum (f := fun j ↦ ∑ i : Fin n, v (B j i))
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ v.nonneg _) (mem_univ p.2)).trans (le_max_right _ _)
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine (L1Norm_sum v _ _).trans ?_
  rw [L1Norm, sum_mul]
  refine sum_le_sum fun μ hμ ↦ ?_
  rw [monomial_eq, map_mul, algHom_C, algebraMap_eq, map_finsuppProd]
  refine (L1Norm_C_mul v _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
  rw [Finsupp.prod]
  refine (L1Norm_prod v _ _).trans ?_
  simp_rw [map_pow]
  calc ∏ p ∈ μ.support, L1Norm v (blockSubst B (X p) ^ μ p)
      ≤ ∏ p ∈ μ.support, M_B ^ μ p :=
        prod_le_prod₀ (fun _ _ ↦ L1Norm_nonneg v _) fun p _ ↦
          (L1Norm_pow v _ _).trans (pow_le_pow_left₀ (L1Norm_nonneg v _) (hX p) _)
    _ = M_B ^ μ.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    _ ≤ M_B ^ (∑ h : Fin m, d h) := by
        refine pow_le_pow_right₀ hMB1 ?_
        have hdeg : μ.degree = ∑ h : Fin m, d' h := by
          rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
          exact sum_congr rfl fun h _ ↦
            isMultiHomogeneous_iff.mp hF μ (MvPolynomial.mem_support_iff.mp hμ) h
        rw [hdeg]
        exact sum_le_sum fun h _ ↦ hd' h

end L1NormBounds

section EvalStep

variable {K : Type*} [Field K] [NumberField K]

/-- Nonarchimedean coefficient bound under multiplication. -/
private lemma coeff_mul_le_of_isNonarchimedean {σ : Type*} (v : FinitePlace K)
    {F G : MvPolynomial σ K} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hF : ∀ μ, v (F.coeff μ) ≤ R₁) (hG : ∀ μ, v (G.coeff μ) ≤ R₂) (μ : σ →₀ ℕ) :
    v ((F * G).coeff μ) ≤ R₁ * R₂ := by
  classical
  rw [coeff_mul]
  by_cases hne : (antidiagonal μ).Nonempty
  · obtain ⟨p, _, hp⟩ := IsNonarchimedean.finset_image_add_of_nonempty
      (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ F.coeff p.1 * G.coeff p.2) v.add_le hne
    refine hp.trans ?_
    rw [map_mul]
    exact mul_le_mul (hF p.1) (hG p.2) (apply_nonneg _ _) hR₁
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty, map_zero]
    exact mul_nonneg hR₁ hR₂

private lemma coeff_pow_le_of_isNonarchimedean {σ : Type*} (v : FinitePlace K)
    {F : MvPolynomial σ K} {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ μ, v (F.coeff μ) ≤ R) (k : ℕ) (μ : σ →₀ ℕ) :
    v ((F ^ k).coeff μ) ≤ R ^ k := by
  classical
  induction k generalizing μ with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_le_of_isNonarchimedean v (pow_nonneg hR k) hR ih hF μ

private lemma coeff_prod_le_of_isNonarchimedean {σ ι : Type*} (v : FinitePlace K)
    (s : Finset ι) (f : ι → MvPolynomial σ K) (R : ι → ℝ)
    (hR : ∀ i ∈ s, 0 ≤ R i) (hf : ∀ i ∈ s, ∀ μ, v ((f i).coeff μ) ≤ R i) (μ : σ →₀ ℕ) :
    v ((∏ i ∈ s, f i).coeff μ) ≤ ∏ i ∈ s, R i := by
  classical
  induction s using Finset.induction_on generalizing μ with
  | empty =>
    rw [prod_empty, prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact coeff_mul_le_of_isNonarchimedean v (hR a (mem_insert_self a s))
      (prod_nonneg fun i hi ↦ hR i (mem_insert_of_mem hi))
      (hf a (mem_insert_self a s))
      (ih (fun i hi ↦ hR i (mem_insert_of_mem hi)) (fun i hi ↦ hf i (mem_insert_of_mem hi))) μ

/-- Nonarchimedean Gauss-norm bound under `blockSubst B` for an integer-coefficient polynomial. -/
private lemma coeff_blockSubst_le_of_isNonarchimedean {m n : ℕ} (v : FinitePlace K)
    (B : Matrix (Fin n) (Fin n) K) {d' d : Fin m → ℕ} (hd' : ∀ h, d' h ≤ d h)
    {F : MvPolynomial (Fin m × Fin n) K} (hF : F.IsMultiHomogeneous d')
    (hF1 : ∀ μ, v (F.coeff μ) ≤ 1) (N : Fin m × Fin n →₀ ℕ) :
    let M_B : ℝ := max 1 (∑ j : Fin n, ∑ i : Fin n, v (B j i))
    v ((blockSubst B F).coeff N) ≤ M_B ^ (∑ h : Fin m, d h) := by
  classical
  intro M_B
  have hMB1 : 1 ≤ M_B := le_max_left _ _
  have hMB0 : 0 ≤ M_B := zero_le_one.trans hMB1
  have hX (p : Fin m × Fin n) (α : Fin m × Fin n →₀ ℕ) :
      v ((blockSubst B (X p : MvPolynomial (Fin m × Fin n) K)).coeff α) ≤ M_B := by
    rw [blockSubst_X, coeff_sum]
    by_cases hne : (univ : Finset (Fin n)).Nonempty
    · obtain ⟨i, _, hi⟩ := IsNonarchimedean.finset_image_add_of_nonempty
        (fun i : Fin n ↦ (C (B p.2 i) * X (p.1, i) : MvPolynomial (Fin m × Fin n) K).coeff α)
        v.add_le hne
      refine hi.trans ?_
      rw [coeff_C_mul, coeff_X]
      split_ifs
      · rw [mul_one]
        refine (single_le_sum (f := fun i' ↦ v (B p.2 i'))
          (fun _ _ ↦ apply_nonneg _ _) (mem_univ i)).trans ?_
        exact (single_le_sum (f := fun j ↦ ∑ i' : Fin n, v (B j i'))
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ apply_nonneg _ _) (mem_univ p.2)).trans
          (le_max_right _ _)
      · rw [mul_zero, map_zero]; exact hMB0
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty, map_zero]; exact hMB0
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  by_cases hne : F.support.Nonempty
  · obtain ⟨μ, hμ, hμ_max⟩ := IsNonarchimedean.finset_image_add_of_nonempty
      (fun μ : Fin m × Fin n →₀ ℕ ↦ (blockSubst B (monomial μ (F.coeff μ))).coeff N) v.add_le hne
    refine hμ_max.trans ?_
    rw [monomial_eq, map_mul, algHom_C, algebraMap_eq, coeff_C_mul, map_mul, map_finsuppProd]
    have hprod := coeff_prod_le_of_isNonarchimedean v μ.support
      (fun p ↦ blockSubst B (X p) ^ μ p) (fun p ↦ M_B ^ μ p)
      (fun _ _ ↦ pow_nonneg hMB0 _)
      (fun p _ α ↦ coeff_pow_le_of_isNonarchimedean v hMB0 (hX p) (μ p) α) N
    have hpow : ∏ p ∈ μ.support, M_B ^ μ p ≤ M_B ^ (∑ h : Fin m, d h) := by
      rw [Finset.prod_pow_eq_pow_sum μ.support, ← Finsupp.degree_apply]
      refine pow_le_pow_right₀ hMB1 ?_
      have hdeg : μ.degree = ∑ h : Fin m, d' h := by
        rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
        exact sum_congr rfl fun h _ ↦
          isMultiHomogeneous_iff.mp hF μ (MvPolynomial.mem_support_iff.mp hμ) h
      rw [hdeg]
      exact sum_le_sum fun h _ ↦ hd' h
    simp only [Finsupp.prod, map_pow]
    exact (mul_le_mul (hF1 μ) (hprod.trans hpow) (apply_nonneg _ _) zero_le_one).trans_eq
      (one_mul _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty, map_zero]
    exact pow_nonneg hMB0 _

/-- At a finite place `v`, evaluating an integer-coefficient polynomial at `v`-integral points
gives a `v`-integral value. -/
private lemma finitePlace_eval_map_intCast_le_one {σ : Type*} (v : FinitePlace K)
    (F : MvPolynomial σ ℤ) {y : σ → K} (hy : ∀ s, v (y s) ≤ 1) :
    v (eval y (F.map (Int.castRingHom K))) ≤ 1 := by
  classical
  rw [eval_eq]
  by_cases hne : (F.map (Int.castRingHom K)).support.Nonempty
  · obtain ⟨μ, _, hμ⟩ := IsNonarchimedean.finset_image_add_of_nonempty
      (fun μ : σ →₀ ℕ ↦ (F.map (Int.castRingHom K)).coeff μ * ∏ s ∈ μ.support, y s ^ μ s)
      v.add_le hne
    refine hμ.trans ?_
    rw [map_mul, coeff_map, Int.coe_castRingHom, map_prod]
    have hc : v (F.coeff μ : K) ≤ 1 := v.apply_le_one ⟨(F.coeff μ : K), isIntegral_intCast _⟩
    have hp : ∏ s ∈ μ.support, v (y s ^ μ s) ≤ 1 :=
      (prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun s _ ↦ by
        rw [map_pow]
        exact (pow_le_pow_left₀ (apply_nonneg _ _) (hy s) _).trans_eq (one_pow _)).trans_eq
        prod_const_one
    exact (mul_le_mul hc hp (prod_nonneg fun _ _ ↦ apply_nonneg _ _) zero_le_one).trans_eq
      (one_mul 1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty, map_zero]
    exact zero_le_one

omit [NumberField K] in
private lemma infinitePlace_intCast (v : InfinitePlace K) (r : ℤ) :
    v (r : K) = (r.natAbs : ℝ) := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast]

private lemma finitePlace_intCast_le_one (v : FinitePlace K) (r : ℤ) :
    v (r : K) ≤ 1 :=
  v.apply_le_one ⟨(r : K), isIntegral_intCast _⟩

/-- Shared exponent estimate for a surviving monomial `N` in the evaluation step. -/
private lemma eval_step_exp_bound {m n : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {ε₀ γ η L₀ : ℝ} (hε₀ : 0 < ε₀) (hγ : 0 < γ) (hγ_le : γ ≤ 1 / 4) (hη : 0 ≤ η) (hL₀ : 1 ≤ L₀)
    {d d' : Fin m → ℕ} (hd : ∀ h, 0 < d h) (hd'_le : ∀ h, d' h ≤ d h)
    {Q : Fin m → ℝ} (hdQ_lo : ∀ h, (1 - γ) * L₀ ≤ d h * Real.log (Q h))
    (hdQ_hi : ∀ h, d h * Real.log (Q h) ≤ L₀)
    (cv : Fin n → ℝ) (N : Fin m × Fin n →₀ ℕ)
    (hN_mh : ∀ h : Fin m, ∑ i : Fin n, N (h, i) = d' h)
    (hN_van : ∀ i : Fin n, ((1 : ℝ) / n - η - 2 * ε₀) * m ≤
      ∑ h : Fin m, (N (h, i) : ℝ) / d h) :
    ∑ i : Fin n, cv i * (∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h)) ≤
      ((m : ℝ) * L₀ / n) * (∑ i : Fin n, cv i) +
        (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |cv i|) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := by positivity
  let α : Fin n → ℝ := fun i ↦ ∑ h : Fin m, (N (h, i) : ℝ) / d h
  let β : Fin n → ℝ := fun i ↦ ∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h)
  have hα_sum : ∑ i : Fin n, α i ≤ (m : ℝ) := by
    calc ∑ i : Fin n, α i
        = ∑ h : Fin m, (∑ i : Fin n, (N (h, i) : ℝ)) / d h := by
          simp only [α, sum_div]; rw [sum_comm]
      _ = ∑ h : Fin m, (d' h : ℝ) / d h := by
          refine sum_congr rfl fun h _ ↦ by rw [← Nat.cast_sum, hN_mh h]
      _ ≤ ∑ _ : Fin m, (1 : ℝ) := sum_le_sum fun h _ ↦
          (div_le_one (Nat.cast_pos.mpr (hd h))).mpr (Nat.cast_le.mpr (hd'_le h))
      _ = (m : ℝ) := by simp
  have hβ_abs (i : Fin n) : |β i - (m : ℝ) * L₀ / n| ≤
      (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ := by
    have hα_hi : α i ≤ ((1 : ℝ) / n + n * (η + 2 * ε₀)) * m := by
      have hrest : ((n - 1 : ℕ) : ℝ) * (((1 : ℝ) / n - η - 2 * ε₀) * m) ≤
          ∑ i' ∈ univ.erase i, α i' := by
        calc ((n - 1 : ℕ) : ℝ) * (((1 : ℝ) / n - η - 2 * ε₀) * m)
            = ∑ _ ∈ univ.erase i, (((1 : ℝ) / n - η - 2 * ε₀) * m) := by
              rw [sum_const, card_erase_of_mem (mem_univ i), card_fin, nsmul_eq_mul]
          _ ≤ ∑ i' ∈ univ.erase i, α i' := sum_le_sum fun i' _ ↦ hN_van i'
      have hsplit : α i + ∑ i' ∈ univ.erase i, α i' = ∑ i' : Fin n, α i' :=
        add_sum_erase univ α (mem_univ i)
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hn1] at hrest
      have h1_eq : (n : ℝ) * ((1 : ℝ) / n) = 1 := mul_one_div_cancel hn_pos.ne'
      have hident : (m : ℝ) - ((n : ℝ) - 1) * (((1 : ℝ) / n - η - 2 * ε₀) * m) =
          ((1 : ℝ) / n + ((n : ℝ) - 1) * (η + 2 * ε₀)) * m := by
        have hmul : ((n : ℝ) - 1) * ((1 : ℝ) / n) = 1 - (1 : ℝ) / n := by
          calc ((n : ℝ) - 1) * ((1 : ℝ) / n) = (n : ℝ) * ((1 : ℝ) / n) - (1 : ℝ) / n := by ring
            _ = 1 - (1 : ℝ) / n := by rw [h1_eq]
        calc (m : ℝ) - ((n : ℝ) - 1) * (((1 : ℝ) / n - η - 2 * ε₀) * m)
            = (1 - ((n : ℝ) - 1) * ((1 : ℝ) / n) + ((n : ℝ) - 1) * (η + 2 * ε₀)) * m := by ring
          _ = (1 - (1 - (1 : ℝ) / n) + ((n : ℝ) - 1) * (η + 2 * ε₀)) * m := by rw [hmul]
          _ = ((1 : ℝ) / n + ((n : ℝ) - 1) * (η + 2 * ε₀)) * m := by ring
      have hstep1 : α i ≤ ((1 : ℝ) / n + ((n : ℝ) - 1) * (η + 2 * ε₀)) * m := by linarith
      have hstep2 : ((n : ℝ) - 1) * (η + 2 * ε₀) ≤ (n : ℝ) * (η + 2 * ε₀) := by linarith
      exact hstep1.trans (mul_le_mul_of_nonneg_right (by linarith) hm_pos.le)
    have hβ_hi : β i ≤ L₀ * α i := by
      rw [mul_sum]
      refine sum_le_sum fun h _ ↦ ?_
      have hdh : (0 : ℝ) < d h := Nat.cast_pos.mpr (hd h)
      have hle : Real.log (Q h) ≤ L₀ / d h := (le_div_iff₀ hdh).mpr (by linarith [hdQ_hi h])
      calc (N (h, i) : ℝ) * Real.log (Q h)
          ≤ (N (h, i) : ℝ) * (L₀ / d h) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        _ = L₀ * ((N (h, i) : ℝ) / d h) := by ring
    have hβ_lo : (1 - γ) * L₀ * α i ≤ β i := by
      rw [mul_sum]
      refine sum_le_sum fun h _ ↦ ?_
      have hdh : (0 : ℝ) < d h := Nat.cast_pos.mpr (hd h)
      have hge : (1 - γ) * L₀ / d h ≤ Real.log (Q h) :=
        (div_le_iff₀ hdh).mpr (by linarith [hdQ_lo h])
      calc (1 - γ) * L₀ * ((N (h, i) : ℝ) / d h)
          = (N (h, i) : ℝ) * ((1 - γ) * L₀ / d h) := by ring
        _ ≤ (N (h, i) : ℝ) * Real.log (Q h) :=
            mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg _)
    rw [abs_le]
    have hmL_nn : 0 ≤ (m : ℝ) * L₀ := by positivity
    have h1 : β i - (m : ℝ) * L₀ / n ≤ (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ := by
      have hup : β i ≤ ((1 : ℝ) / n + n * (η + 2 * ε₀)) * m * L₀ := by
        calc β i ≤ L₀ * α i := hβ_hi
          _ ≤ L₀ * (((1 : ℝ) / n + n * (η + 2 * ε₀)) * m) :=
              mul_le_mul_of_nonneg_left hα_hi (by positivity)
          _ = _ := by ring
      have hdiv : ((1 : ℝ) / n) * m * L₀ = (m : ℝ) * L₀ / n := by ring
      have hγmL : 0 ≤ γ * (m : ℝ) * L₀ := by positivity
      linarith
    have h2 : -((n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀) ≤ β i - (m : ℝ) * L₀ / n := by
      have hlow : (1 - γ) * ((1 : ℝ) / n - η - 2 * ε₀) * ((m : ℝ) * L₀) ≤ β i := by
        calc (1 - γ) * ((1 : ℝ) / n - η - 2 * ε₀) * ((m : ℝ) * L₀)
            = (1 - γ) * L₀ * (((1 : ℝ) / n - η - 2 * ε₀) * m) := by ring
          _ ≤ (1 - γ) * L₀ * α i :=
              mul_le_mul_of_nonneg_left (hN_van i) (by nlinarith)
          _ ≤ β i := hβ_lo
      have h1n : (1 : ℝ) / n ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
      have hn1_le : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hcoef : (1 : ℝ) / n - (n * (η + 2 * ε₀) + γ) ≤
          (1 - γ) * ((1 : ℝ) / n - η - 2 * ε₀) := by
        have hγ_inv : γ * ((1 : ℝ) / n) ≤ γ := by nlinarith
        have hη_n : (1 - γ) * (η + 2 * ε₀) ≤ (n : ℝ) * (η + 2 * ε₀) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have hscaled := mul_le_mul_of_nonneg_right hcoef hmL_nn
      have hlhs_eq : ((1 : ℝ) / n - (n * (η + 2 * ε₀) + γ)) * ((m : ℝ) * L₀) =
          (m : ℝ) * L₀ / n - (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ := by ring
      linarith
    exact ⟨h2, h1⟩
  calc ∑ i : Fin n, cv i * β i
      = ∑ i : Fin n, (cv i * ((m : ℝ) * L₀ / n) + cv i * (β i - (m : ℝ) * L₀ / n)) :=
        sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin n, (cv i * ((m : ℝ) * L₀ / n) +
          |cv i| * ((n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀)) := by
        refine sum_le_sum fun i _ ↦ add_le_add le_rfl ?_
        calc cv i * (β i - (m : ℝ) * L₀ / n)
            ≤ |cv i * (β i - (m : ℝ) * L₀ / n)| := le_abs_self _
          _ = |cv i| * |β i - (m : ℝ) * L₀ / n| := abs_mul _ _
          _ ≤ |cv i| * ((n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀) :=
              mul_le_mul_of_nonneg_left (hβ_abs i) (abs_nonneg _)
    _ = ((m : ℝ) * L₀ / n) * (∑ i : Fin n, cv i) +
          (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |cv i|) := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul]; ring

/-- **The evaluation step**: if `P ∈ ℤ[X_{h,i}]` is multihomogeneous of multidegree `d` with small
coefficients and small-weighted-degree vanishing at every place in `Inf ∪ S₀`, and `Q_h ≥ Q_min`
satisfy `(1 - γ) L₀ ≤ d h log Q_h ≤ L₀` with `μ_h(n - 2) ≤ Q_h^(-δ)`, then the index of `P` along
the cofactor forms `M h = cofactorVec (Y h)` is at least `m * ε₀`. -/
theorem formIndex_ge_of_eval_step
    {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (S₀ : Finset (FinitePlace K))
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.1))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.1))
    {c : AbsoluteValue K ℝ → Fin n → ℝ} (hc0 : approxWeight S₀ c = 0)
    {δ C_P ε₀ γ η L₀ Q_min : ℝ} (hδ : 0 < δ) (hCP : 2 ≤ C_P)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 8) (hγ : 0 < γ) (hγ_le : γ ≤ 1 / 4)
    (hη : 0 ≤ η) (hL₀ : 1 ≤ L₀) (hQmin1 : 1 < Q_min)
    (hsmall : (n * (η + 2 * ε₀) + γ) * approxAbsWeight S₀ c ≤ (3 / 16) * (finrank ℚ K : ℝ) * δ)
    (hCeval :
      let A : AbsoluteValue K ℝ → Matrix (Fin n) (Fin n) K :=
        fun v ↦ Matrix.of fun a b ↦ L v a (Pi.single b 1)
      let C_inf (v : InfinitePlace K) : ℝ :=
        (4 : ℝ) ^ n * C_P * max 1 (∑ j : Fin n, ∑ i : Fin n, v ((A v.1)⁻¹ j i)) *
          ((n : ℝ) ^ 2 / ε₀)
      let M_fin (v : FinitePlace K) : ℝ :=
        max 1 (∑ j : Fin n, ∑ i : Fin n, v ((A v.1)⁻¹ j i))
      let C_eval : ℝ := (∏ v : InfinitePlace K, C_inf v ^ v.mult) * ∏ v ∈ S₀, M_fin v
      Real.log C_eval / Real.log Q_min ≤ (1 / 16) * (finrank ℚ K : ℝ) * δ)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    {P : MvPolynomial (Fin m × Fin n) ℤ} (hP_mh : P.IsMultiHomogeneous d)
    (hP_coeff : ∀ μ, |(P.coeff μ : ℝ)| ≤ C_P ^ (∑ h : Fin m, d h))
    (hP_van_inf : ∀ (v : InfinitePlace K) (N : Fin m × Fin n →₀ ℕ) (i : Fin n),
      ∑ h : Fin m, (N (h, i) : ℝ) / d h < ((1 : ℝ) / n - η) * m →
      (blockSubst (Matrix.of fun a b ↦ L v.1 a (Pi.single b 1))⁻¹
        (P.map (Int.castRingHom K))).coeff N = 0)
    (hP_van_fin : ∀ v ∈ S₀, ∀ (N : Fin m × Fin n →₀ ℕ) (i : Fin n),
      ∑ h : Fin m, (N (h, i) : ℝ) / d h < ((1 : ℝ) / n - η) * m →
      (blockSubst (Matrix.of fun a b ↦ L v.1 a (Pi.single b 1))⁻¹
        (P.map (Int.castRingHom K))).coeff N = 0)
    {Q : Fin m → ℝ} (hQ_ge : ∀ h, Q_min ≤ Q h)
    (hdQ_lo : ∀ h, (1 - γ) * L₀ ≤ (d h : ℝ) * Real.log (Q h))
    (hdQ_hi : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ L₀)
    {x : Fin m → Fin n → Fin n → K}
    (hx_li : ∀ h, LinearIndependent K (x h))
    (hx_mod : ∀ h l, x h l ∈ approxModule S₀ L c (Q h))
    (hx_body : ∀ h (l : Fin n), (fun j ↦ mixedEmbedding K (x h l j)) ∈
      (approxModule S₀ L c (Q h)).successiveMinimum (approxBody L c (Q h)) l •
        approxBody L c (Q h))
    (hμ_le : ∀ h, (approxModule S₀ L c (Q h)).successiveMinimum (approxBody L c (Q h)) (n - 2) ≤
      Q h ^ (-δ)) :
    ENNReal.ofReal ((m : ℝ) * ε₀) ≤
      MvPolynomial.formIndex d (fun h ↦ cofactorVec (fun a : Fin (n - 1) ↦ x h ⟨a.1, by omega⟩))
        (P.map (Int.castRingHom K)) := by
  classical
  by_contra hlt
  push Not at hlt
  let D : ℕ := finrank ℚ K
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := by positivity
  have hQmin_pos : 0 < Q_min := zero_lt_one.trans hQmin1
  have hlogQmin_pos : 0 < Real.log Q_min := Real.log_pos hQmin1
  have hQ_gt1 (h : Fin m) : 1 < Q h := hQmin1.trans_le (hQ_ge h)
  have hQ_pos (h : Fin m) : 0 < Q h := zero_lt_one.trans (hQ_gt1 h)
  have hlogQ_pos (h : Fin m) : 0 < Real.log (Q h) := Real.log_pos (hQ_gt1 h)
  let A : AbsoluteValue K ℝ → Matrix (Fin n) (Fin n) K :=
    fun v ↦ Matrix.of fun a b ↦ L v a (Pi.single b 1)
  have hA_inf (v : InfinitePlace K) : IsUnit (A v.1).det := isUnit_det_formMatrix (hLinf v)
  have hA_fin (v : FinitePlace K) (hv : v ∈ S₀) : IsUnit (A v.1).det :=
    isUnit_det_formMatrix (hLfin v hv)
  let P_K : MvPolynomial (Fin m × Fin n) K := P.map (Int.castRingHom K)
  have hPK_mh : P_K.IsMultiHomogeneous d := by
    rw [isMultiHomogeneous_iff]
    intro μ hμ h
    have hμZ : P.coeff μ ≠ 0 := fun h0 ↦ hμ (by simp [P_K, coeff_map, h0])
    exact isMultiHomogeneous_iff.mp hP_mh μ hμZ h
  let Y : Fin m → Fin (n - 1) → Fin n → K := fun h a ↦ x h ⟨a.1, by omega⟩
  let M : Fin m → Fin n → K := fun h ↦ cofactorVec (Y h)
  have hY_li (h : Fin m) : LinearIndependent K (Y h) :=
    (hx_li h).comp (fun a : Fin (n - 1) ↦ ⟨a.1, by omega⟩)
      (fun a₁ a₂ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
  have hM_ne (h : Fin m) : M h ≠ 0 := cofactorVec_ne_zero (by omega) (hx_li h)
  have hM_ker (h : Fin m) (a : Fin (n - 1)) : M h ⬝ᵥ Y h a = 0 :=
    cofactorVec_dotProduct_row (by omega) (Y h) a
  -- Step 1: Extract a derivative `I` of order `< m * ε₀` nonvanishing on the hyperplanes `Y h`.
  obtain ⟨I, hI_ord, hI_ne⟩ := exists_hasseDeriv_aeval_blockLinearForm_ne_zero_of_formIndex_lt
    hn hd hM_ne hY_li hM_ker (mul_pos hm_pos hε₀) hlt
  -- Step 2: Apply Evertse's subspace-grid nonvanishing lemma.
  have hcard_eq : Fintype.card (Fin (n - 1)) + 1 = Fintype.card (Fin n) := by
    simp; omega
  have hεN : ε₀ ≤ (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hY_nz (h : Fin m) : ∃ a : Fin (n - 1), Y h a ≠ 0 :=
    ⟨⟨0, by omega⟩, (hY_li h).ne_zero _⟩
  obtain ⟨z, j, hz, _, hj_ord, hval_ne⟩ :=
    hPK_mh.exists_int_eval_hasseDeriv_ne_zero_of_codim_one (S := ℝ) hcard_eq hd hε₀ hεN hY_nz
      (by simpa [Fintype.card_fin] using hI_ord) hI_ne
  simp only [Fintype.card_fin] at hz hj_ord
  have hj_lt2 : ∑ h : Fin m, (∑ l : Fin n, (j (h, l) : ℝ)) / d h < 2 * (m : ℝ) * ε₀ := by
    refine hj_ord.trans ?_
    have h1 : (2 - 1 / (n : ℝ)) < 2 := by linarith [one_div_pos.mpr hn_pos]
    have h2 : (2 - 1 / (n : ℝ)) * ((m : ℝ) * ε₀) < 2 * ((m : ℝ) * ε₀) :=
      mul_lt_mul_of_pos_right h1 (mul_pos hm_pos hε₀)
    linarith
  let y : Fin m → Fin n → K := fun h l ↦ ∑ a : Fin (n - 1), (z h a : K) * Y h a l
  let val : K := eval (fun p : Fin m × Fin n ↦ y p.1 p.2) (hasseDeriv j P_K)
  have hval : val ≠ 0 := hval_ne
  -- Step 3: Multidegree `d' h = d h - ∑ l, j (h, l)` and residual weighted degree bounds.
  have hderiv_ne : hasseDeriv j P_K ≠ 0 := fun h0 ↦ hval (by simp [val, h0])
  have hj_le_d (h : Fin m) : ∑ l : Fin n, j (h, l) ≤ d h :=
    hPK_mh.sum_le_of_hasseDeriv_ne_zero hderiv_ne h
  let d' : Fin m → ℕ := fun h ↦ d h - ∑ l : Fin n, j (h, l)
  have hd'_le (h : Fin m) : d' h ≤ d h := Nat.sub_le _ _
  have hd'_mh : (hasseDeriv j P_K).IsMultiHomogeneous d' := hPK_mh.hasseDeriv j
  have hsum_d_le : (∑ h : Fin m, (d h : ℝ)) ≤ (m : ℝ) * L₀ / Real.log Q_min := by
    have h1 : ∀ h : Fin m, (d h : ℝ) ≤ L₀ / Real.log Q_min := fun h ↦ by
      rw [le_div_iff₀ hlogQmin_pos]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hQmin_pos (hQ_ge h))
        (Nat.cast_nonneg _)).trans (hdQ_hi h)
    calc ∑ h : Fin m, (d h : ℝ)
        ≤ ∑ _ : Fin m, L₀ / Real.log Q_min := sum_le_sum fun h _ ↦ h1 h
      _ = (m : ℝ) * L₀ / Real.log Q_min := by rw [sum_const, card_fin, nsmul_eq_mul, mul_div_assoc]
  have hsum_d'log_ge : (1 / 2 : ℝ) * (m : ℝ) * L₀ ≤ ∑ h : Fin m, (d' h : ℝ) * Real.log (Q h) := by
    have hd'_cast (h : Fin m) : (d' h : ℝ) = (d h : ℝ) - ∑ l : Fin n, (j (h, l) : ℝ) := by
      rw [Nat.cast_sub (hj_le_d h), Nat.cast_sum]
    have hj_term (h : Fin m) : (∑ l : Fin n, (j (h, l) : ℝ)) * Real.log (Q h) ≤
        ((∑ l : Fin n, (j (h, l) : ℝ)) / d h) * L₀ := by
      have hdh : (0 : ℝ) < d h := Nat.cast_pos.mpr (hd h)
      have hle : Real.log (Q h) ≤ L₀ / d h := (le_div_iff₀ hdh).mpr (by linarith [hdQ_hi h])
      calc (∑ l : Fin n, (j (h, l) : ℝ)) * Real.log (Q h)
          ≤ (∑ l : Fin n, (j (h, l) : ℝ)) * (L₀ / d h) :=
            mul_le_mul_of_nonneg_left hle (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        _ = ((∑ l : Fin n, (j (h, l) : ℝ)) / d h) * L₀ := by ring
    calc ∑ h : Fin m, (d' h : ℝ) * Real.log (Q h)
        = (∑ h : Fin m, (d h : ℝ) * Real.log (Q h)) -
            ∑ h : Fin m, (∑ l : Fin n, (j (h, l) : ℝ)) * Real.log (Q h) := by
          simp_rw [hd'_cast, sub_mul, sum_sub_distrib]
      _ ≥ (∑ _ : Fin m, (1 - γ) * L₀) -
            ∑ h : Fin m, ((∑ l : Fin n, (j (h, l) : ℝ)) / d h) * L₀ := by
          refine sub_le_sub (sum_le_sum fun h _ ↦ hdQ_lo h) (sum_le_sum fun h _ ↦ hj_term h)
      _ = (m : ℝ) * (1 - γ) * L₀ - (∑ h : Fin m, (∑ l : Fin n, (j (h, l) : ℝ)) / d h) * L₀ := by
          rw [sum_const, card_fin, nsmul_eq_mul, ← sum_mul]; ring
      _ ≥ (1 - γ - 2 * ε₀) * (m : ℝ) * L₀ := by
          have : (∑ h : Fin m, (∑ l : Fin n, (j (h, l) : ℝ)) / d h) * L₀ ≤
              2 * (m : ℝ) * ε₀ * L₀ :=
            mul_le_mul_of_nonneg_right hj_lt2.le (by positivity)
          linarith
      _ ≥ (1 / 2 : ℝ) * (m : ℝ) * L₀ := by
          have h1 : (1 / 2 : ℝ) * ((m : ℝ) * L₀) ≤ (1 - γ - 2 * ε₀) * ((m : ℝ) * L₀) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
  -- Step 4: Integrality outside `S₀` gives `1 ≤ (∏_inf v val ^ mult) * (∏_{S₀} v val)`.
  have hout (v : FinitePlace K) (hv : v ∉ S₀) : v val ≤ 1 := by
    have hmap : hasseDeriv j P_K = (hasseDeriv j P).map (Int.castRingHom K) :=
      hasseDeriv_map (Int.castRingHom K) j P
    change v (eval (fun p : Fin m × Fin n ↦ y p.1 p.2) (hasseDeriv j P_K)) ≤ 1
    rw [hmap]
    refine finitePlace_eval_map_intCast_le_one v (hasseDeriv j P) fun ⟨h, l⟩ ↦ ?_
    obtain ⟨a, _, ha⟩ := IsNonarchimedean.finset_image_add_of_nonempty
      (fun a : Fin (n - 1) ↦ (z h a : K) * Y h a l) v.add_le ⟨⟨0, by omega⟩, mem_univ _⟩
    refine ha.trans ?_
    rw [map_mul]
    exact (mul_le_mul (finitePlace_intCast_le_one v (z h a))
      ((mem_approxModule.mp (hx_mod h ⟨a.1, by omega⟩)).2 v hv l)
      (apply_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
  have hone := NumberField.one_le_prod_apply_of_forall_le_one S₀ hval hout
  -- Step 5: Shared exponent estimate for any surviving monomial `N` in `blockSubst (A v)⁻¹ ...`.
  have hexp_bound (v : AbsoluteValue K ℝ) (N : Fin m × Fin n →₀ ℕ)
      (hN_mh : ∀ h : Fin m, ∑ i : Fin n, N (h, i) = d' h)
      (hN_van : ∀ i : Fin n, ((1 : ℝ) / n - η - 2 * ε₀) * m ≤
        ∑ h : Fin m, (N (h, i) : ℝ) / d h) :
      ∑ i : Fin n, c v i * (∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h)) ≤
        ((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v i) +
          (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v i|) :=
    eval_step_exp_bound hn hm hε₀ hγ hγ_le hη hL₀ hd hd'_le hdQ_lo hdQ_hi (c v) N hN_mh hN_van
  -- Helper: evaluate `hasseDeriv j P_K` in `A v`-coordinates.
  have hval_Qv (v : AbsoluteValue K ℝ) (hAv : IsUnit (A v).det) :
      val = eval (fun p : Fin m × Fin n ↦ L v p.2 (y p.1))
        (blockSubst (A v)⁻¹ (hasseDeriv j P_K)) := by
    have hback := blockSubst_blockSubst_inv hAv (hasseDeriv j P_K)
    dsimp only [val]
    conv_lhs => rw [← hback]
    rw [eval_blockSubst]
    refine congrArg (fun f ↦ eval f (blockSubst (A v)⁻¹ (hasseDeriv j P_K)))
      (funext fun ⟨h, i⟩ ↦ ?_)
    have hlin : ∑ b : Fin n, A v i b * y h b = L v i (y h) := by
      conv_rhs => rw [← (Pi.basisFun K (Fin n)).sum_repr (y h)]
      simp [A, map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, mul_comm]
    exact hlin
  -- Step 6: Local archimedean bound at each `v : InfinitePlace K`.
  have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / ε₀ := by
    rw [one_le_div hε₀]
    have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ (n : ℝ) * n := mul_le_mul h2n h2n (by norm_num) (by linarith)
        _ = (n : ℝ) ^ 2 := (sq _).symm
    linarith
  let C_inf (v : InfinitePlace K) : ℝ :=
    (4 : ℝ) ^ n * C_P * max 1 (∑ j : Fin n, ∑ i : Fin n, v ((A v.1)⁻¹ j i)) * ((n : ℝ) ^ 2 / ε₀)
  have hC_inf_ge1 (v : InfinitePlace K) : 1 ≤ C_inf v := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hm1 : (1 : ℝ) ≤ max 1 (∑ j : Fin n, ∑ i : Fin n, v ((A v.1)⁻¹ j i)) := le_max_left _ _
    have h1 : 1 * 1 * 1 * 1 ≤ C_inf v := by
      dsimp only [C_inf]
      gcongr; linarith
    linarith
  have hinf_val (v : InfinitePlace K) :
      v val ≤ C_inf v ^ (∑ h : Fin m, d h) *
        Real.exp (-(δ / 2) * (m : ℝ) * L₀ + ((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
          (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|)) := by
    let Qv := blockSubst (A v.1)⁻¹ (hasseDeriv j P_K)
    have hQv_mh : Qv.IsMultiHomogeneous d' := hd'_mh.blockSubst (A v.1)⁻¹
    -- Bound `v (L v.1 i (y h))`.
    have hLy (h : Fin m) (i : Fin n) :
        v (L v.1 i (y h)) ≤ ((n : ℝ) ^ 2 / ε₀) * Q h ^ (-δ) * Q h ^ c v.1 i := by
      have hsum : L v.1 i (y h) = ∑ a : Fin (n - 1), (z h a : K) * L v.1 i (Y h a) := by
        have hy_eq : y h = ∑ a : Fin (n - 1), (z h a : K) • Y h a := by
          ext l; simp [y, Finset.sum_apply]
        rw [hy_eq, map_sum]
        refine sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hsum]
      refine (v.1.sum_le _ _).trans ?_
      have hterm (a : Fin (n - 1)) :
          v ((z h a : K) * L v.1 i (Y h a)) ≤ ((n : ℝ) / ε₀) * (Q h ^ (-δ) * Q h ^ c v.1 i) := by
        rw [map_mul, infinitePlace_intCast]
        refine mul_le_mul (hz h a) ?_ (apply_nonneg _ _) (by positivity)
        have hμa_pos := successiveMinimum_approx_pos hLinf hLfin c (hQ_pos h) (by omega : a.1 < n)
        have hμa_le := (successiveMinimum_approx_mono hLinf hLfin c (hQ_pos h)
          (by omega : a.1 ≤ n - 2) (by omega : n - 2 < n)).trans (hμ_le h)
        have hbd := (SchmidtMinima.mixedEmbedding_mem_smul_approxBody_iff hμa_pos).mp
          (hx_body h ⟨a.1, by omega⟩) v i
        exact hbd.trans (mul_le_mul_of_nonneg_right hμa_le (Real.rpow_pos_of_pos (hQ_pos h) _).le)
      have hfac_nn : 0 ≤ ((n : ℝ) / ε₀) * (Q h ^ (-δ) * Q h ^ c v.1 i) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg n) hε₀.le)
          (mul_nonneg (Real.rpow_pos_of_pos (hQ_pos h) _).le
            (Real.rpow_pos_of_pos (hQ_pos h) _).le)
      calc ∑ a : Fin (n - 1), v ((z h a : K) * L v.1 i (Y h a))
          ≤ ∑ _ : Fin (n - 1), ((n : ℝ) / ε₀) * (Q h ^ (-δ) * Q h ^ c v.1 i) :=
            sum_le_sum fun a _ ↦ hterm a
        _ = ((n - 1 : ℕ) : ℝ) * (((n : ℝ) / ε₀) * (Q h ^ (-δ) * Q h ^ c v.1 i)) := by
            rw [sum_const, card_fin, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (((n : ℝ) / ε₀) * (Q h ^ (-δ) * Q h ^ c v.1 i)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) hfac_nn
        _ = ((n : ℝ) ^ 2 / ε₀) * Q h ^ (-δ) * Q h ^ c v.1 i := by ring
    -- Bound `L1Norm v.1 Qv`.
    have hL1_deriv : L1Norm v.1 (hasseDeriv j P_K) ≤ ((4 : ℝ) ^ n * C_P) ^ (∑ h : Fin m, d h) := by
      have hcard_le : (#(hasseDeriv j P_K).support : ℝ) ≤ ((2 : ℝ) ^ n) ^ (∑ h : Fin m, d h) := by
        have hsub : (hasseDeriv j P_K).support ⊆ multiMons (Fin n) d' :=
          isMultiHomogeneous_iff_support_subset.mp hd'_mh
        have hnat : #(hasseDeriv j P_K).support ≤ (2 ^ n) ^ (∑ h : Fin m, d h) := by
          calc #(hasseDeriv j P_K).support
              ≤ #(multiMons (Fin n) d') := card_le_card hsub
            _ = ∏ h : Fin m, (n + d' h - 1).choose (d' h) := by
                rw [card_multiMons, Fintype.card_fin]
            _ ≤ ∏ h : Fin m, (2 ^ n) ^ d h := by
                refine Finset.prod_le_prod fun h _ ↦ ?_
                have hle1 : (n + d' h - 1).choose (d' h) ≤ 2 ^ (n + d' h - 1) :=
                  Nat.choose_le_two_pow _ _
                have hexp : n + d' h - 1 ≤ n * d h := by
                  have h1 : n - 1 ≤ (n - 1) * d h := Nat.le_mul_of_pos_right (n - 1) (hd h)
                  have h2 : (n - 1) * d h + d h = n * d h := by
                    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ n)]
                  have h3 : d' h ≤ d h := hd'_le h
                  omega
                calc (n + d' h - 1).choose (d' h)
                    ≤ 2 ^ (n + d' h - 1) := hle1
                  _ ≤ 2 ^ (n * d h) := Nat.pow_le_pow_right (by norm_num) hexp
                  _ = (2 ^ n) ^ d h := by rw [pow_mul]
            _ = (2 ^ n) ^ (∑ h : Fin m, d h) := by rw [prod_pow_eq_pow_sum]
        exact_mod_cast hnat
      have hcoeff_le (μ : Fin m × Fin n →₀ ℕ) :
          v ((hasseDeriv j P_K).coeff μ) ≤ ((2 : ℝ) ^ n * C_P) ^ (∑ h : Fin m, d h) := by
        have hdeg : ∀ p : Fin m × Fin n, P_K.degreeOf p ≤ d p.1 :=
          fun p ↦ hPK_mh.degreeOf_le p.1 p.2
        have hB : ∀ α, v.1 (P_K.coeff α) ≤ C_P ^ (∑ h : Fin m, d h) := fun α ↦ by
          change v (P_K.coeff α) ≤ _
          rw [coeff_map, Int.coe_castRingHom, infinitePlace_intCast]
          have hPα := hP_coeff α
          rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hPα
        have h1 := abv_coeff_hasseDeriv_le_two_pow_mul v.1 hdeg hB j μ
        have hsum_p : ∑ p : Fin m × Fin n, d p.1 = n * ∑ h : Fin m, d h := by
          rw [Fintype.sum_prod_type]
          simp only [sum_const, card_fin, smul_eq_mul, mul_sum]
        rw [hsum_p, pow_mul, ← mul_pow] at h1
        exact h1
      calc L1Norm v.1 (hasseDeriv j P_K)
          ≤ ∑ _ ∈ (hasseDeriv j P_K).support, ((2 : ℝ) ^ n * C_P) ^ (∑ h : Fin m, d h) :=
            sum_le_sum fun μ _ ↦ hcoeff_le μ
        _ = (#(hasseDeriv j P_K).support : ℝ) * ((2 : ℝ) ^ n * C_P) ^ (∑ h : Fin m, d h) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ n) ^ (∑ h : Fin m, d h) * ((2 : ℝ) ^ n * C_P) ^ (∑ h : Fin m, d h) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = ((4 : ℝ) ^ n * C_P) ^ (∑ h : Fin m, d h) := by
            rw [← mul_pow, ← mul_assoc, ← mul_pow]; norm_num
    have hL1_Qv : L1Norm v.1 Qv ≤
        ((4 : ℝ) ^ n * C_P * max 1 (∑ j : Fin n, ∑ i : Fin n, v ((A v.1)⁻¹ j i))) ^
          (∑ h : Fin m, d h) := by
      have h1 := L1Norm_blockSubst_le v.1 (A v.1)⁻¹ hd'_le hd'_mh
      dsimp only at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right hL1_deriv (by positivity)).trans_eq
        (mul_pow _ _ _).symm)
    -- Evaluate `v val` by triangle inequality over `N ∈ Qv.support`.
    rw [hval_Qv v.1 (hA_inf v), eval_eq']
    refine (v.1.sum_le _ _).trans ?_
    have hmon_bd (N : Fin m × Fin n →₀ ℕ) (hN : N ∈ Qv.support) :
        v (Qv.coeff N * ∏ p : Fin m × Fin n, L v.1 p.2 (y p.1) ^ N p) ≤
          v (Qv.coeff N) * (((n : ℝ) ^ 2 / ε₀) ^ (∑ h : Fin m, d h) *
            Real.exp (-(δ / 2) * (m : ℝ) * L₀ + ((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
              (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|))) := by
      rw [map_mul]
      refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
      have hN_mh : ∀ h : Fin m, ∑ i : Fin n, N (h, i) = d' h :=
        isMultiHomogeneous_iff.mp hQv_mh N (MvPolynomial.mem_support_iff.mp hN)
      have hN_van : ∀ i : Fin n, ((1 : ℝ) / n - η - 2 * ε₀) * m ≤
          ∑ h : Fin m, (N (h, i) : ℝ) / d h := by
        intro i
        by_contra hlt_i
        push Not at hlt_i
        have hlt' : ∑ h : Fin m, (N (h, i) : ℝ) / d h <
            ((1 : ℝ) / n - η) * m - ∑ h : Fin m, ((∑ l : Fin n, j (h, l) : ℕ) : ℝ) / d h := by
          have : ∑ h : Fin m, ((∑ l : Fin n, j (h, l) : ℕ) : ℝ) / d h < 2 * (m : ℝ) * ε₀ := by
            simpa only [Nat.cast_sum] using hj_lt2
          linarith
        exact (MvPolynomial.mem_support_iff.mp hN)
          (coeff_blockSubst_hasseDeriv_eq_zero (hA_inf v) (hP_van_inf v · i) hlt')
      rw [map_prod, Fintype.prod_prod_type]
      calc ∏ h : Fin m, ∏ i : Fin n, v (L v.1 i (y h) ^ N (h, i))
          ≤ ∏ h : Fin m, ∏ i : Fin n,
              (((n : ℝ) ^ 2 / ε₀) * Q h ^ (-δ) * Q h ^ c v.1 i) ^ N (h, i) := by
            refine prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ apply_nonneg _ _) fun h _ ↦
              prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun i _ ↦ ?_
            rw [map_pow]
            exact pow_le_pow_left₀ (apply_nonneg _ _) (hLy h i) _
        _ = (((n : ℝ) ^ 2 / ε₀) ^ (∑ h : Fin m, d' h)) *
              Real.exp (-δ * (∑ h : Fin m, (d' h : ℝ) * Real.log (Q h)) +
                ∑ i : Fin n, c v.1 i * (∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h))) := by
            simp_rw [mul_pow, prod_mul_distrib]
            have h0 : ∏ h : Fin m, ∏ i : Fin n, ((n : ℝ) ^ 2 / ε₀) ^ N (h, i) =
                ((n : ℝ) ^ 2 / ε₀) ^ (∑ h : Fin m, d' h) := by
              simp_rw [prod_pow_eq_pow_sum, hN_mh]
            have h1 : ∏ h : Fin m, ∏ i : Fin n, (Q h ^ (-δ)) ^ N (h, i) =
                Real.exp (-δ * ∑ h : Fin m, (d' h : ℝ) * Real.log (Q h)) := by
              simp_rw [prod_pow_eq_pow_sum, hN_mh]
              rw [mul_sum, Real.exp_sum]
              refine prod_congr rfl fun h _ ↦ ?_
              rw [← Real.rpow_natCast, ← Real.rpow_mul (hQ_pos h).le,
                Real.rpow_def_of_pos (hQ_pos h)]
              congr 1; ring
            have h2 : ∏ h : Fin m, ∏ i : Fin n, (Q h ^ c v.1 i) ^ N (h, i) =
                Real.exp (∑ i : Fin n, c v.1 i *
                  ∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h)) := by
              rw [Finset.prod_comm, Real.exp_sum]
              refine prod_congr rfl fun i _ ↦ ?_
              rw [mul_sum, Real.exp_sum]
              refine prod_congr rfl fun h _ ↦ ?_
              rw [← Real.rpow_natCast, ← Real.rpow_mul (hQ_pos h).le,
                Real.rpow_def_of_pos (hQ_pos h)]
              congr 1; ring
            rw [h0, h1, h2, mul_assoc, ← Real.exp_add]
        _ ≤ (((n : ℝ) ^ 2 / ε₀) ^ (∑ h : Fin m, d h)) *
              Real.exp (-(δ / 2) * (m : ℝ) * L₀ + ((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
                (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|)) := by
            refine mul_le_mul (pow_le_pow_right₀ hn2_ge1 (sum_le_sum fun h _ ↦ hd'_le h)) ?_
              (Real.exp_pos _).le (by positivity)
            refine Real.exp_le_exp.mpr ?_
            have hEb := hexp_bound v.1 N hN_mh hN_van
            have hδ_term : -δ * (∑ h : Fin m, (d' h : ℝ) * Real.log (Q h)) ≤
                -(δ / 2) * (m : ℝ) * L₀ := by
              have hsc := mul_le_mul_of_nonneg_left hsum_d'log_ge hδ.le
              linarith
            linarith
    calc ∑ N ∈ Qv.support, v (Qv.coeff N * ∏ p : Fin m × Fin n, L v.1 p.2 (y p.1) ^ N p)
        ≤ ∑ N ∈ Qv.support, v (Qv.coeff N) * (((n : ℝ) ^ 2 / ε₀) ^ (∑ h : Fin m, d h) *
            Real.exp (-(δ / 2) * (m : ℝ) * L₀ + ((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
              (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|))) :=
          sum_le_sum hmon_bd
      _ = L1Norm v.1 Qv * (((n : ℝ) ^ 2 / ε₀) ^ (∑ h : Fin m, d h) *
            Real.exp (-(δ / 2) * (m : ℝ) * L₀ + ((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
              (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|))) := by
          rw [← sum_mul]; rfl
      _ ≤ C_inf v ^ (∑ h : Fin m, d h) *
            Real.exp (-(δ / 2) * (m : ℝ) * L₀ + ((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
              (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|)) := by
          have := mul_le_mul_of_nonneg_right hL1_Qv (by positivity :
            0 ≤ ((n : ℝ) ^ 2 / ε₀) ^ (∑ h : Fin m, d h) *
              Real.exp (-(δ / 2) * (m : ℝ) * L₀ + ((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
                (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|)))
          refine this.trans_eq ?_
          dsimp only [C_inf]
          rw [← mul_assoc, ← mul_pow]
  -- Step 7: Local nonarchimedean bound at each `v ∈ S₀`.
  let M_fin (v : FinitePlace K) : ℝ := max 1 (∑ j : Fin n, ∑ i : Fin n, v ((A v.1)⁻¹ j i))
  have hM_fin_ge1 (v : FinitePlace K) : 1 ≤ M_fin v := le_max_left _ _
  have hfin_val (v : FinitePlace K) (hv : v ∈ S₀) :
      v val ≤ M_fin v ^ (∑ h : Fin m, d h) *
        Real.exp (((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
          (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|)) := by
    let Qv := blockSubst (A v.1)⁻¹ (hasseDeriv j P_K)
    have hQv_mh : Qv.IsMultiHomogeneous d' := hd'_mh.blockSubst (A v.1)⁻¹
    have hLy (h : Fin m) (i : Fin n) : v (L v.1 i (y h)) ≤ Q h ^ c v.1 i := by
      have hsum : L v.1 i (y h) = ∑ a : Fin (n - 1), (z h a : K) * L v.1 i (Y h a) := by
        have hy_eq : y h = ∑ a : Fin (n - 1), (z h a : K) • Y h a := by
          ext l; simp [y, Finset.sum_apply]
        rw [hy_eq, map_sum]
        refine sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hsum]
      obtain ⟨a, _, ha⟩ := IsNonarchimedean.finset_image_add_of_nonempty
        (fun a : Fin (n - 1) ↦ (z h a : K) * L v.1 i (Y h a)) v.add_le ⟨⟨0, by omega⟩, mem_univ _⟩
      refine ha.trans ?_
      rw [map_mul]
      have hmod := (mem_approxModule.mp (hx_mod h ⟨a.1, by omega⟩)).1 v hv i
      rw [abs_of_pos (hQ_pos h)] at hmod
      exact (mul_le_mul (finitePlace_intCast_le_one v (z h a)) hmod
        (apply_nonneg _ _) zero_le_one).trans_eq (one_mul _)
    have hderiv_le1 (μ : Fin m × Fin n →₀ ℕ) : v ((hasseDeriv j P_K).coeff μ) ≤ 1 := by
      dsimp only [P_K]
      rw [hasseDeriv_map (Int.castRingHom K) j P, coeff_map, Int.coe_castRingHom]
      exact finitePlace_intCast_le_one v _
    have hQv_coeff (N : Fin m × Fin n →₀ ℕ) : v (Qv.coeff N) ≤ M_fin v ^ (∑ h : Fin m, d h) :=
      coeff_blockSubst_le_of_isNonarchimedean v (A v.1)⁻¹ hd'_le hd'_mh hderiv_le1 N
    rw [hval_Qv v.1 (hA_fin v hv), eval_eq']
    by_cases hne : Qv.support.Nonempty
    · obtain ⟨N, hN, hN_max⟩ := IsNonarchimedean.finset_image_add_of_nonempty
        (fun N : Fin m × Fin n →₀ ℕ ↦ Qv.coeff N * ∏ p : Fin m × Fin n, L v.1 p.2 (y p.1) ^ N p)
        v.add_le hne
      refine hN_max.trans ?_
      rw [map_mul]
      refine mul_le_mul (hQv_coeff N) ?_ (apply_nonneg _ _) (by positivity)
      have hN_mh : ∀ h : Fin m, ∑ i : Fin n, N (h, i) = d' h :=
        isMultiHomogeneous_iff.mp hQv_mh N (MvPolynomial.mem_support_iff.mp hN)
      have hN_van : ∀ i : Fin n, ((1 : ℝ) / n - η - 2 * ε₀) * m ≤
          ∑ h : Fin m, (N (h, i) : ℝ) / d h := by
        intro i
        by_contra hlt_i
        push Not at hlt_i
        have hlt' : ∑ h : Fin m, (N (h, i) : ℝ) / d h <
            ((1 : ℝ) / n - η) * m - ∑ h : Fin m, ((∑ l : Fin n, j (h, l) : ℕ) : ℝ) / d h := by
          have : ∑ h : Fin m, ((∑ l : Fin n, j (h, l) : ℕ) : ℝ) / d h < 2 * (m : ℝ) * ε₀ := by
            simpa only [Nat.cast_sum] using hj_lt2
          linarith
        exact (MvPolynomial.mem_support_iff.mp hN)
          (coeff_blockSubst_hasseDeriv_eq_zero (hA_fin v hv) (hP_van_fin v hv · i) hlt')
      rw [map_prod, Fintype.prod_prod_type]
      calc ∏ h : Fin m, ∏ i : Fin n, v (L v.1 i (y h) ^ N (h, i))
          ≤ ∏ h : Fin m, ∏ i : Fin n, (Q h ^ c v.1 i) ^ N (h, i) := by
            refine prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ apply_nonneg _ _) fun h _ ↦
              prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun i _ ↦ ?_
            rw [map_pow]
            exact pow_le_pow_left₀ (apply_nonneg _ _) (hLy h i) _
        _ = Real.exp (∑ i : Fin n, c v.1 i * (∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h))) := by
            rw [Finset.prod_comm, Real.exp_sum]
            refine prod_congr rfl fun i _ ↦ ?_
            rw [mul_sum, Real.exp_sum]
            refine prod_congr rfl fun h _ ↦ ?_
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hQ_pos h).le,
              Real.rpow_def_of_pos (hQ_pos h)]
            congr 1; ring
        _ ≤ Real.exp (((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
              (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|)) :=
            Real.exp_le_exp.mpr (hexp_bound v.1 N hN_mh hN_van)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty, map_zero]
      exact mul_nonneg (pow_nonneg (zero_le_one.trans (hM_fin_ge1 v)) _) (Real.exp_pos _).le
  -- Step 8: Multiply over all places and contradict `1 ≤ ∏_v v(val)`.
  let C_eval : ℝ := (∏ v : InfinitePlace K, C_inf v ^ v.mult) * ∏ v ∈ S₀, M_fin v
  have hCeval_ge1 : 1 ≤ C_eval := by
    have h1 : (1 : ℝ) ≤ ∏ v : InfinitePlace K, C_inf v ^ v.mult := by
      calc (1 : ℝ) = ∏ _ : InfinitePlace K, (1 : ℝ) := prod_const_one.symm
        _ ≤ ∏ v : InfinitePlace K, C_inf v ^ v.mult :=
          prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun v _ ↦ one_le_pow₀ (hC_inf_ge1 v)
    have h2 : (1 : ℝ) ≤ ∏ v ∈ S₀, M_fin v := by
      calc (1 : ℝ) = ∏ _ ∈ S₀, (1 : ℝ) := prod_const_one.symm
        _ ≤ ∏ v ∈ S₀, M_fin v :=
          prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun v _ ↦ hM_fin_ge1 v
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)
  have hCeval_pos : 0 < C_eval := zero_lt_one.trans_le hCeval_ge1
  have hprod_inf :
      ∏ v : InfinitePlace K, v val ^ v.mult ≤
        (∏ v : InfinitePlace K, C_inf v ^ v.mult) ^ (∑ h : Fin m, d h) *
          Real.exp (-(D : ℝ) * (δ / 2) * (m : ℝ) * L₀ +
            ((m : ℝ) * L₀ / n) * (∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, c v.1 i) +
            (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ *
              (∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, |c v.1 i|)) := by
    calc ∏ v : InfinitePlace K, v val ^ v.mult
        ≤ ∏ v : InfinitePlace K, (C_inf v ^ (∑ h : Fin m, d h) *
            Real.exp (-(δ / 2) * (m : ℝ) * L₀ + ((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
              (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|))) ^ v.mult :=
          prod_le_prod₀ (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _) fun v _ ↦
            pow_le_pow_left₀ (apply_nonneg _ _) (hinf_val v) _
      _ = _ := by
          simp_rw [mul_pow, prod_mul_distrib, ← Real.exp_nat_mul, ← Real.exp_sum]
          congr 1
          · simp_rw [← pow_mul, mul_comm (∑ h : Fin m, d h), pow_mul, prod_pow]
          · congr 1
            have hDsum : (∑ v : InfinitePlace K, (v.mult : ℝ)) = (D : ℝ) := by
              rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
            simp_rw [mul_add, sum_add_distrib]
            have h1 : ∑ v : InfinitePlace K, (v.mult : ℝ) * (-(δ / 2) * (m : ℝ) * L₀) =
                -(D : ℝ) * (δ / 2) * (m : ℝ) * L₀ := by
              rw [← sum_mul, hDsum]; ring
            have h2 : ∑ v : InfinitePlace K,
                (v.mult : ℝ) * (((m : ℝ) * L₀ / n) * ∑ i : Fin n, c v.1 i) =
                ((m : ℝ) * L₀ / n) *
                  ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, c v.1 i := by
              rw [mul_sum]; refine sum_congr rfl fun v _ ↦ by ring
            rw [h1, h2]
            congr 1
            rw [mul_sum]
            refine sum_congr rfl fun v _ ↦ by ring
  have hprod_fin :
      ∏ v ∈ S₀, v val ≤
        (∏ v ∈ S₀, M_fin v) ^ (∑ h : Fin m, d h) *
          Real.exp (((m : ℝ) * L₀ / n) * (∑ v ∈ S₀, ∑ i : Fin n, c v.1 i) +
            (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ v ∈ S₀, ∑ i : Fin n, |c v.1 i|)) := by
    calc ∏ v ∈ S₀, v val
        ≤ ∏ v ∈ S₀, (M_fin v ^ (∑ h : Fin m, d h) *
            Real.exp (((m : ℝ) * L₀ / n) * (∑ i : Fin n, c v.1 i) +
              (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ i : Fin n, |c v.1 i|))) :=
          prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun v hv ↦ hfin_val v hv
      _ = _ := by
          rw [prod_mul_distrib, prod_pow, ← Real.exp_sum]
          congr 2
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hglobal :
      (1 : ℝ) ≤ C_eval ^ (∑ h : Fin m, d h) *
        Real.exp (-(D : ℝ) * (δ / 2) * (m : ℝ) * L₀ +
          (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * approxAbsWeight S₀ c) := by
    refine hone.trans ((mul_le_mul hprod_inf hprod_fin
      (prod_nonneg fun _ _ ↦ apply_nonneg _ _) (by positivity)).trans_eq ?_)
    have hmul_c : (∏ v : InfinitePlace K, C_inf v ^ v.mult) ^ (∑ h : Fin m, d h) *
        (∏ v ∈ S₀, M_fin v) ^ (∑ h : Fin m, d h) = C_eval ^ (∑ h : Fin m, d h) := by
      rw [← mul_pow]
    have hexp_eq :
        (-(D : ℝ) * (δ / 2) * (m : ℝ) * L₀ +
          ((m : ℝ) * L₀ / n) * (∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, c v.1 i) +
          (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ *
            (∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, |c v.1 i|)) +
        (((m : ℝ) * L₀ / n) * (∑ v ∈ S₀, ∑ i : Fin n, c v.1 i) +
          (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * (∑ v ∈ S₀, ∑ i : Fin n, |c v.1 i|)) =
        -(D : ℝ) * (δ / 2) * (m : ℝ) * L₀ +
          (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * approxAbsWeight S₀ c := by
      have hw : (∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, c v.1 i) +
          ∑ v ∈ S₀, ∑ i : Fin n, c v.1 i = 0 := by
        simpa only [approxWeight_def] using hc0
      have habs : (∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, |c v.1 i|) +
          ∑ v ∈ S₀, ∑ i : Fin n, |c v.1 i| = approxAbsWeight S₀ c :=
        (approxAbsWeight_def S₀ c).symm
      calc _ = -(D : ℝ) * (δ / 2) * (m : ℝ) * L₀ +
              ((m : ℝ) * L₀ / n) * ((∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, c v.1 i) +
                ∑ v ∈ S₀, ∑ i : Fin n, c v.1 i) +
              (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ *
                ((∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, |c v.1 i|) +
                  ∑ v ∈ S₀, ∑ i : Fin n, |c v.1 i|) := by ring
        _ = _ := by rw [hw, habs, mul_zero, add_zero]
    rw [mul_mul_mul_comm, hmul_c, ← Real.exp_add, hexp_eq]
  -- Bound `C_eval ^ (∑ h, d h)` by `exp ((1 / 16) * D * δ * m * L₀)` and conclude `< 1`.
  have hCeval_pow : C_eval ^ (∑ h : Fin m, d h) ≤
      Real.exp ((1 / 16 : ℝ) * (D : ℝ) * δ * (m : ℝ) * L₀) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hCeval_pos, Nat.cast_sum]
    refine Real.exp_le_exp.mpr ?_
    have hlog_nn : 0 ≤ Real.log C_eval := Real.log_nonneg hCeval_ge1
    calc Real.log C_eval * (∑ h : Fin m, (d h : ℝ))
        ≤ Real.log C_eval * ((m : ℝ) * L₀ / Real.log Q_min) :=
          mul_le_mul_of_nonneg_left hsum_d_le hlog_nn
      _ = (Real.log C_eval / Real.log Q_min) * ((m : ℝ) * L₀) := by ring
      _ ≤ ((1 / 16 : ℝ) * (D : ℝ) * δ) * ((m : ℝ) * L₀) :=
          mul_le_mul_of_nonneg_right hCeval (by positivity)
      _ = (1 / 16 : ℝ) * (D : ℝ) * δ * (m : ℝ) * L₀ := by ring
  have hlt1 : C_eval ^ (∑ h : Fin m, d h) *
      Real.exp (-(D : ℝ) * (δ / 2) * (m : ℝ) * L₀ +
        (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * approxAbsWeight S₀ c) < 1 := by
    calc _ ≤ Real.exp ((1 / 16 : ℝ) * (D : ℝ) * δ * (m : ℝ) * L₀) *
            Real.exp (-(D : ℝ) * (δ / 2) * (m : ℝ) * L₀ +
              (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * approxAbsWeight S₀ c) :=
          mul_le_mul_of_nonneg_right hCeval_pow (Real.exp_pos _).le
      _ = Real.exp ((1 / 16 : ℝ) * (D : ℝ) * δ * (m : ℝ) * L₀ +
            (-(D : ℝ) * (δ / 2) * (m : ℝ) * L₀ +
              (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * approxAbsWeight S₀ c)) :=
          (Real.exp_add _ _).symm
      _ < Real.exp 0 := by
          refine Real.exp_lt_exp.mpr ?_
          have hmL : 0 < (m : ℝ) * L₀ := mul_pos hm_pos (zero_lt_one.trans_le hL₀)
          have h3 : (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * approxAbsWeight S₀ c ≤
              (3 / 16 : ℝ) * (D : ℝ) * δ * (m : ℝ) * L₀ := by
            calc (n * (η + 2 * ε₀) + γ) * (m : ℝ) * L₀ * approxAbsWeight S₀ c
                = ((n * (η + 2 * ε₀) + γ) * approxAbsWeight S₀ c) * ((m : ℝ) * L₀) := by ring
              _ ≤ ((3 / 16 : ℝ) * (D : ℝ) * δ) * ((m : ℝ) * L₀) :=
                  mul_le_mul_of_nonneg_right hsmall hmL.le
              _ = _ := by ring
          have hpos_prod : 0 < (D : ℝ) * δ * (m : ℝ) * L₀ := by positivity
          linarith
      _ = 1 := Real.exp_zero
  linarith

end EvalStep

end NumberField.SchmidtEval
