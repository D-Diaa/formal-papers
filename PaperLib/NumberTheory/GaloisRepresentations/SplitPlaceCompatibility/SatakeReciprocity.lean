module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Unramified $\mathrm{GL}_n$ Satake Parameters and Harris--Taylor Arithmetic Reciprocity

This module develops the algebraic and analytic theory of unramified Satake parameters for
$\mathrm{GL}_n$ over a non-Archimedean local field of residue cardinality $q > 1$, spherical Hecke
polynomials, Newton--Girard trace recurrences, and the half-integral determinant twist appearing in
the arithmetic local-global compatibility theorems of Harris--Taylor (2001), Shin (2011), and
Caraiani (2012) under standard Lean axioms.

## Main declarations

* `UnramifiedSatakeRoot`, `permuteSatake`, `IsWeylEquivalent`: invertible Satake parameter tuples
  in $(\mathbb{C}^\times)^n$, Weyl-group permutations, and multiset orbit equivalence.
* `satakePoly`, `heckeElemSymm`, `centralParam`, `contragredientSatake`, `frobeniusCharPoly`:
  reciprocal spherical Hecke polynomial $\prod_{i=1}^n (1 - \alpha_i X)$, elementary symmetric
  Hecke eigenvalues, central character parameter, contragredient inversion, and monic Frobenius
  characteristic polynomial, together with complete Weyl-equivalence spectral uniqueness.
* `powerSumTrace`: Adams/Newton power-sum traces $\sum_{i=1}^n \alpha_i^r$, the general
  Newton--Girard recurrence, small-rank specializations, and the formal logarithmic-derivative
  identity for `satakePoly`.
* `htShiftFactor`, `htFrobeniusEigenvalues`, `htReciprocityTwist`, `IsRamanujanTempered`,
  `IsWeilPureOfWeight`: the arithmetic normalization $\beta_i = q^{(n-1)/2} \alpha_i$ matching
  $\mathrm{rec}_{\mathrm{HT}}(\Pi_w \otimes |\det|_w^{(1-n)/2})$, determinant and trace scaling,
  and equivalence between Ramanujan temperedness and Weil purity of weight $n - 1$.
* `invEulerFactor`, `localLFactor`: inverse and direct local Euler factors and the exact analytic
  shift identity $L(s, \beta) = L(s - (n - 1)/2, \alpha)$ for $q > 0$, together with half-plane
  nonvanishing for $q > 1$ and concrete counterexamples showing strict failure of the untwisted
  correspondence for $n \ge 2$.

## Source correspondence

* Companion exposition: `source/.../SplitPlaceCompatibility/SatakeReciprocity.tex`
  (`\label{sec:ag05-sr-main}` through `\label{thm:ag05-sr-untwisted-fn-ne}`).
* Literature: I. Satake, Publ. Math. IHES 18 (1963), 5--69. M. Harris and R. Taylor, Ann. of Math.
  Studies 151 (2001), Ch. I and VII. S. W. Shin, Ann. of Math. 173 (2011), 1645--1741.
  A. Caraiani, Duke Math. J. 161 (2012), 2311--2413.
-/

@[expose] public section

namespace GaloisRepresentations.SplitPlaceCompatibility.SatakeReciprocity

open scoped Polynomial

/-! ### Unramified Satake Tuples and Weyl-Group Equivalence -/

/-- Unramified Satake parameter data for $\mathrm{GL}_n$, consisting of an $n$-tuple of nonzero
complex numbers representing a point of the dual torus $(\mathbb{C}^\times)^n$. -/
@[ext]
structure UnramifiedSatakeRoot (n : ℕ) where
  /-- The ordered tuple of unramified Satake parameters in $\mathbb{C}$. -/
  α : Fin n → ℂ
  /-- Every Satake parameter is nonzero, defining an element of $(\mathbb{C}^\times)^n$. -/
  ne_zero : ∀ i : Fin n, α i ≠ 0

/-- Action of a Weyl-group permutation $\sigma \in S_n$ on `UnramifiedSatakeRoot n`. -/
def permuteSatake {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : UnramifiedSatakeRoot n) :
    UnramifiedSatakeRoot n where
  α := S.α ∘ σ
  ne_zero i := S.ne_zero (σ i)

/-- Definitional unfolding of `permuteSatake`. -/
theorem permuteSatake_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : UnramifiedSatakeRoot n) :
    permuteSatake σ S = ⟨S.α ∘ σ, fun i ↦ S.ne_zero (σ i)⟩ := rfl

/-- Underlying tuple of `permuteSatake σ S`. -/
@[simp] theorem permuteSatake_α {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : UnramifiedSatakeRoot n) :
    (permuteSatake σ S).α = S.α ∘ σ := rfl

/-- Permuting by the identity Weyl element acts trivially on `UnramifiedSatakeRoot n`. -/
@[simp] theorem permuteSatake_refl {n : ℕ} (S : UnramifiedSatakeRoot n) :
    permuteSatake (Equiv.refl (Fin n)) S = S := UnramifiedSatakeRoot.ext rfl

/-- Compatibility of `permuteSatake` with composition in the Weyl group $S_n$. -/
theorem permuteSatake_trans {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (S : UnramifiedSatakeRoot n) :
    permuteSatake σ (permuteSatake τ S) = permuteSatake (σ.trans τ) S :=
  UnramifiedSatakeRoot.ext rfl

/-- Two ordered complex $n$-tuples are Weyl-equivalent if they lie in the same $S_n$-orbit. -/
def IsWeylEquivalent {n : ℕ} (α₁ α₂ : Fin n → ℂ) : Prop := ∃ σ : Equiv.Perm (Fin n), α₁ ∘ σ = α₂

/-- Definitional unfolding of `IsWeylEquivalent`. -/
theorem IsWeylEquivalent_def {n : ℕ} (α₁ α₂ : Fin n → ℂ) :
    IsWeylEquivalent α₁ α₂ ↔ ∃ σ : Equiv.Perm (Fin n), α₁ ∘ σ = α₂ := Iff.rfl

/-- Weyl equivalence is reflexive. -/
theorem IsWeylEquivalent.refl {n : ℕ} (α : Fin n → ℂ) : IsWeylEquivalent α α :=
  ⟨Equiv.refl (Fin n), rfl⟩

/-- Weyl equivalence is symmetric. -/
theorem IsWeylEquivalent.symm {n : ℕ} {α₁ α₂ : Fin n → ℂ} :
    IsWeylEquivalent α₁ α₂ → IsWeylEquivalent α₂ α₁ :=
  fun ⟨σ, h⟩ ↦ ⟨σ.symm, funext fun i ↦ by simp [← h]⟩

/-- Weyl equivalence is transitive. -/
theorem IsWeylEquivalent.trans {n : ℕ} {α₁ α₂ α₃ : Fin n → ℂ} :
    IsWeylEquivalent α₁ α₂ → IsWeylEquivalent α₂ α₃ → IsWeylEquivalent α₁ α₃ :=
  fun ⟨σ, h₁₂⟩ ⟨τ, h₂₃⟩ ↦ ⟨τ.trans σ, h₂₃ ▸ h₁₂ ▸ rfl⟩

/-- Reindexing a tuple by $\sigma \in S_n$ preserves its underlying multiset of values. -/
theorem multiset_map_comp_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    Multiset.map (α ∘ σ) Finset.univ.val = Multiset.map α Finset.univ.val := by
  have huniv : (Finset.univ : Finset (Fin n)).map σ.toEmbedding = Finset.univ :=
    Finset.ext fun _ ↦ by simp
  have hval : Multiset.map σ Finset.univ.val = Finset.univ.val := congr_arg Finset.val huniv
  rw [← Multiset.map_map, hval]

/-- Two complex $n$-tuples determine the same multiset of eigenvalues if and only if they lie in
the same orbit of the Weyl group $S_n$. -/
theorem multiset_map_eq_iff_isWeylEquivalent {n : ℕ} (α₁ α₂ : Fin n → ℂ) :
    Multiset.map α₁ Finset.univ.val = Multiset.map α₂ Finset.univ.val ↔
      IsWeylEquivalent α₁ α₂ := by
  constructor
  · induction n with
    | zero =>
      exact fun _ ↦ ⟨Equiv.refl (Fin 0), funext fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      intro hmap
      have hmem : α₂ 0 ∈ Multiset.map α₁ Finset.univ.val := by
        rw [hmap]
        exact Multiset.mem_map_of_mem α₂ (Finset.mem_val.mpr (Finset.mem_univ (0 : Fin (n + 1))))
      rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
      let α₁' : Fin (n + 1) → ℂ := α₁ ∘ Equiv.swap 0 j
      have hmap' : Multiset.map α₁' Finset.univ.val = Multiset.map α₂ Finset.univ.val :=
        (multiset_map_comp_perm α₁ (Equiv.swap 0 j)).trans hmap
      have h0 : α₁' 0 = α₂ 0 := by simpa [α₁'] using hj
      have hsucc_val : ∀ β : Fin (n + 1) → ℂ,
          Multiset.map β Finset.univ.val =
            β 0 ::ₘ Multiset.map (β ∘ Fin.succ) Finset.univ.val := by
        intro β
        rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
        rfl
      rw [hsucc_val α₁', hsucc_val α₂, h0] at hmap'
      have htail := Multiset.cons_inj_right (α₂ 0) |>.mp hmap'
      rcases ih (α₁' ∘ Fin.succ) (α₂ ∘ Fin.succ) htail with ⟨τ, hτ⟩
      let τLift : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, τ)
      refine ⟨τLift.trans (Equiv.swap 0 j), ?_⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · change α₁' (τLift 0) = α₂ 0
        have hτ0 : τLift 0 = 0 := by simp [τLift]
        exact hτ0.symm ▸ h0
      · intro k
        change α₁' (τLift k.succ) = α₂ k.succ
        have hτs : τLift k.succ = (τ k).succ := by
          simp [τLift, Equiv.Perm.decomposeFin_symm_apply_succ]
        exact hτs.symm ▸ congr_fun hτ k
  · rintro ⟨σ, rfl⟩
    exact (multiset_map_comp_perm α₁ σ).symm

/-! ### Spherical Hecke Polynomial, Symmetric Eigenvalues, and Spectral Uniqueness -/

/-- Reciprocal spherical Hecke polynomial $P_\alpha(X) = \prod_{i=1}^n (1 - \alpha_i X)$. -/
noncomputable def satakePoly {n : ℕ} (α : Fin n → ℂ) : ℂ[X] :=
  ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)

/-- Definitional unfolding of `satakePoly`. -/
theorem satakePoly_def {n : ℕ} (α : Fin n → ℂ) :
    satakePoly α = ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X) := rfl

/-- Elementary symmetric eigenvalue $e_k(\alpha) = \sum_{|S| = k} \prod_{i \in S} \alpha_i$. -/
noncomputable def heckeElemSymm {n : ℕ} (k : ℕ) (α : Fin n → ℂ) : ℂ :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ i ∈ s, α i

/-- Definitional unfolding of `heckeElemSymm`. -/
theorem heckeElemSymm_def {n : ℕ} (k : ℕ) (α : Fin n → ℂ) :
    heckeElemSymm k α =
      ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ i ∈ s, α i := rfl

/-- Central character Satake parameter $\prod_{i=1}^n \alpha_i$. -/
noncomputable def centralParam {n : ℕ} (α : Fin n → ℂ) : ℂ := ∏ i : Fin n, α i

/-- Definitional unfolding of `centralParam`. -/
theorem centralParam_def {n : ℕ} (α : Fin n → ℂ) : centralParam α = ∏ i : Fin n, α i := rfl

/-- Contragredient Satake parameter tuple $\alpha^\vee_i = \alpha_i^{-1}$. -/
noncomputable def contragredientSatake {n : ℕ} (α : Fin n → ℂ) : Fin n → ℂ := fun i ↦ (α i)⁻¹

/-- Definitional unfolding of `contragredientSatake`. -/
theorem contragredientSatake_def {n : ℕ} (α : Fin n → ℂ) :
    contragredientSatake α = fun i ↦ (α i)⁻¹ := rfl

/-- In rank zero, `satakePoly` is the constant polynomial $1$. -/
@[simp] theorem satakePoly_zero_dim (α : Fin 0 → ℂ) : satakePoly α = 1 := by simp [satakePoly]

/-- The $0$-th elementary symmetric Hecke eigenvalue is identically $1$. -/
@[simp] theorem heckeElemSymm_zero {n : ℕ} (α : Fin n → ℂ) : heckeElemSymm 0 α = 1 := by
  simp [heckeElemSymm]

/-- In rank zero, `centralParam` is $1$. -/
@[simp] theorem centralParam_zero_dim (α : Fin 0 → ℂ) : centralParam α = 1 := by simp [centralParam]

/-- Coordinate evaluation of `contragredientSatake`. -/
@[simp] theorem contragredientSatake_apply {n : ℕ} (α : Fin n → ℂ) (i : Fin n) :
    contragredientSatake α i = (α i)⁻¹ := rfl

/-- Contragredient inversion is an involution on complex $n$-tuples. -/
@[simp] theorem contragredientSatake_contragredientSatake {n : ℕ} (α : Fin n → ℂ) :
    contragredientSatake (contragredientSatake α) = α := funext fun i ↦ inv_inv (α i)

/-- Pointwise evaluation of `satakePoly α` at any $z \in \mathbb{C}$. -/
theorem eval_satakePoly {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    (satakePoly α).eval z = ∏ i : Fin n, (1 - α i * z) := by simp [satakePoly, Polynomial.eval_prod]

/-- Evaluating `satakePoly α` at $0$ always yields $1$. -/
theorem eval_zero_satakePoly {n : ℕ} (α : Fin n → ℂ) : (satakePoly α).eval 0 = 1 := by
  simp [eval_satakePoly]

/-- Every reciprocal parameter $\alpha_i^{-1}$ of `S : UnramifiedSatakeRoot n` is a root of
`satakePoly S.α`. -/
theorem eval_inv_satakePoly_eq_zero {n : ℕ} (S : UnramifiedSatakeRoot n) (i : Fin n) :
    (satakePoly S.α).eval (S.α i)⁻¹ = 0 := by
  rw [eval_satakePoly]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [mul_inv_cancel₀ (S.ne_zero i), sub_self])

/-- For invertible Satake data, the central character parameter $\prod_i \alpha_i$ is nonzero. -/
theorem centralParam_ne_zero {n : ℕ} (S : UnramifiedSatakeRoot n) : centralParam S.α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ S.ne_zero i

/-- First elementary symmetric Hecke eigenvalue $e_1(\alpha) = \sum_{i=1}^n \alpha_i$. -/
theorem heckeElemSymm_one {n : ℕ} (α : Fin n → ℂ) : heckeElemSymm 1 α = ∑ i : Fin n, α i := by
  simp [heckeElemSymm_def, Finset.powersetCard_one, Finset.sum_map]

/-- Top elementary symmetric Hecke eigenvalue $e_n(\alpha) = \prod_{i=1}^n \alpha_i$. -/
theorem heckeElemSymm_top {n : ℕ} (α : Fin n → ℂ) : heckeElemSymm n α = centralParam α := by
  have hps : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  simp [heckeElemSymm_def, centralParam_def, hps]

/-- Elementary symmetric Hecke eigenvalues vanish in degrees strictly exceeding the rank $n$. -/
theorem heckeElemSymm_of_gt {n k : ℕ} (α : Fin n → ℂ) (hk : n < k) : heckeElemSymm k α = 0 := by
  have hlt : (Finset.univ : Finset (Fin n)).card < k := by simpa using hk
  simp [heckeElemSymm_def, Finset.powersetCard_eq_empty.mpr hlt]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, Finset.sum_insert ha, ih]

private lemma prod_neg_C_mul_X {n : ℕ} (α : Fin n → ℂ) (s : Finset (Fin n)) :
    (∏ i ∈ s, (-Polynomial.C (α i) * Polynomial.X)) =
      Polynomial.C ((-1) ^ s.card * ∏ i ∈ s, α i) * Polynomial.X ^ s.card := by
  have hneg : (∏ i ∈ s, -α i) = (-1) ^ s.card * ∏ i ∈ s, α i := by
    calc
      (∏ i ∈ s, -α i) = ∏ i ∈ s, ((-1 : ℂ) * α i) :=
        Finset.prod_congr rfl fun i _ ↦ by ring
      _ = (-1) ^ s.card * ∏ i ∈ s, α i := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  calc
    (∏ i ∈ s, (-Polynomial.C (α i) * Polynomial.X)) =
        ∏ i ∈ s, (Polynomial.C (-α i) * Polynomial.X) :=
      Finset.prod_congr rfl fun i _ ↦ by simp
    _ = Polynomial.C (∏ i ∈ s, -α i) * Polynomial.X ^ s.card := by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
    _ = Polynomial.C ((-1) ^ s.card * ∏ i ∈ s, α i) * Polynomial.X ^ s.card := by rw [hneg]

/-- Exact coefficient formula for the spherical Hecke polynomial: for every $k \in \mathbb{N}$,
the $X^k$-coefficient of `satakePoly α` equals $(-1)^k e_k(\alpha)$. -/
theorem coeff_satakePoly {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    (satakePoly α).coeff k = (-1) ^ k * heckeElemSymm k α := by
  have hexpand :
      satakePoly α =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          Polynomial.C ((-1) ^ s.card * ∏ i ∈ s, α i) * Polynomial.X ^ s.card := by
    rw [satakePoly_def]
    have hsub :
        (∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)) =
          ∏ i ∈ (Finset.univ : Finset (Fin n)), (-Polynomial.C (α i) * Polynomial.X + 1) :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hsub, Finset.prod_add_one]
    exact Finset.sum_congr rfl fun s _ ↦ prod_neg_C_mul_X α s
  rw [hexpand, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  have hfilter :
      ((Finset.univ : Finset (Fin n)).powerset.filter fun s ↦ k = s.card) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    rw [Finset.powersetCard_eq_filter]
    ext s
    simp [eq_comm]
  rw [hfilter, heckeElemSymm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]

/-- Constant coefficient of `satakePoly α` is $1$. -/
theorem coeff_zero_satakePoly {n : ℕ} (α : Fin n → ℂ) : (satakePoly α).coeff 0 = 1 := by
  simp [coeff_satakePoly]

/-- Degree-$n$ coefficient of `satakePoly α` equals $(-1)^n \prod_{i=1}^n \alpha_i$. -/
theorem coeff_top_satakePoly {n : ℕ} (α : Fin n → ℂ) :
    (satakePoly α).coeff n = (-1) ^ n * centralParam α := by
  rw [coeff_satakePoly, heckeElemSymm_top]

/-- Coefficients of `satakePoly α` vanish in all degrees strictly above $n$. -/
theorem coeff_satakePoly_of_gt {n k : ℕ} (α : Fin n → ℂ) (hk : n < k) :
    (satakePoly α).coeff k = 0 := by rw [coeff_satakePoly, heckeElemSymm_of_gt α hk, mul_zero]

/-- Recovery of the $k$-th elementary symmetric Hecke eigenvalue from `(satakePoly α).coeff k`. -/
theorem heckeElemSymm_eq_neg_one_pow_mul_coeff {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    heckeElemSymm k α = (-1) ^ k * (satakePoly α).coeff k := by
  rw [coeff_satakePoly, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Polynomial expansion of `satakePoly α` in terms of $e_0(\alpha), \dots, e_n(\alpha)$. -/
theorem satakePoly_eq_sum_heckeElemSymm {n : ℕ} (α : Fin n → ℂ) :
    satakePoly α =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1) ^ k * heckeElemSymm k α) * Polynomial.X ^ k := by
  ext m
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ n
  · have hlt : m < n + 1 := Nat.lt_succ_of_le hm
    simp [hlt, coeff_satakePoly]
  · have hlt : ¬ m < n + 1 := by omega
    simp [hlt, coeff_satakePoly_of_gt α (Nat.lt_of_not_ge hm)]

/-- For invertible Satake parameters `S : UnramifiedSatakeRoot n`, `satakePoly S.α` has exact
degree $n$. -/
theorem degree_satakePoly {n : ℕ} (S : UnramifiedSatakeRoot n) :
    (satakePoly S.α).degree = (n : WithBot ℕ) := by
  refine Polynomial.degree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.degree_le_iff_coeff_zero]
    intro k hk
    exact coeff_satakePoly_of_gt S.α (WithBot.coe_lt_coe.mp hk)
  · rw [coeff_top_satakePoly]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (centralParam_ne_zero S)

/-- Central character parameter of the contragredient tuple equals the inverse of `centralParam`. -/
theorem centralParam_contragredientSatake {n : ℕ} (α : Fin n → ℂ) :
    centralParam (contragredientSatake α) = (centralParam α)⁻¹ := by
  simp [centralParam_def, contragredientSatake_def, Finset.prod_inv_distrib]

/-- Contragredient duality for spherical Hecke eigenvalues ($0 \le k \le n$):
$e_k(\alpha^\vee) = (\prod_i \alpha_i)^{-1} e_{n - k}(\alpha)$. -/
theorem heckeElemSymm_contragredientSatake {n : ℕ} (S : UnramifiedSatakeRoot n) {k : ℕ}
    (hk : k ≤ n) :
    heckeElemSymm k (contragredientSatake S.α) =
      (centralParam S.α)⁻¹ * heckeElemSymm (n - k) S.α := by
  have hc : centralParam S.α ≠ 0 := centralParam_ne_zero S
  suffices hmul :
      centralParam S.α * heckeElemSymm k (contragredientSatake S.α) =
        heckeElemSymm (n - k) S.α by
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [heckeElemSymm_def, heckeElemSymm_def, Finset.mul_sum]
  refine Finset.sum_bij (fun s _ ↦ sᶜ) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    refine ⟨Finset.subset_univ sᶜ, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hs.2]
  · intro s₁ _ s₂ _ hcomp
    exact compl_inj_iff.mp hcomp
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨tᶜ, ?_, compl_compl t⟩
    rw [Finset.mem_powersetCard, Finset.card_compl, Fintype.card_fin, ht.2]
    exact ⟨Finset.subset_univ tᶜ, by omega⟩
  · intro s _
    rw [centralParam_def, ← Finset.prod_compl_mul_prod s S.α]
    have hps : (∏ i ∈ s, S.α i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ S.ne_zero i
    calc
      ((∏ i ∈ sᶜ, S.α i) * ∏ i ∈ s, S.α i) * ∏ i ∈ s, contragredientSatake S.α i =
          (∏ i ∈ sᶜ, S.α i) * ((∏ i ∈ s, S.α i) * (∏ i ∈ s, S.α i)⁻¹) := by
        simp [Finset.prod_inv_distrib, mul_assoc]
      _ = ∏ i ∈ sᶜ, S.α i := by rw [mul_inv_cancel₀ hps, mul_one]

/-- Weyl-invariance of the spherical Hecke polynomial `satakePoly`. -/
theorem satakePoly_comp_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    satakePoly (α ∘ σ) = satakePoly α := Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- Weyl-invariance of every elementary symmetric Hecke eigenvalue `heckeElemSymm k`. -/
theorem heckeElemSymm_comp_perm {n : ℕ} (k : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    heckeElemSymm k (α ∘ σ) = heckeElemSymm k α := by
  rw [heckeElemSymm_eq_neg_one_pow_mul_coeff, heckeElemSymm_eq_neg_one_pow_mul_coeff,
    satakePoly_comp_perm]

/-- Weyl-invariance of the central character parameter `centralParam`. -/
theorem centralParam_comp_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    centralParam (α ∘ σ) = centralParam α := Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- Monic Frobenius characteristic polynomial $\chi_\alpha(X) = \prod_{i=1}^n (X - \alpha_i)$. -/
noncomputable def frobeniusCharPoly {n : ℕ} (α : Fin n → ℂ) : ℂ[X] :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))

/-- Definitional unfolding of `frobeniusCharPoly`. -/
theorem frobeniusCharPoly_def {n : ℕ} (α : Fin n → ℂ) :
    frobeniusCharPoly α = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) := rfl

/-- Expansion of `frobeniusCharPoly α` in terms of the elementary symmetric Hecke eigenvalues. -/
theorem frobeniusCharPoly_eq_sum_heckeElemSymm {n : ℕ} (α : Fin n → ℂ) :
    frobeniusCharPoly α =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1) ^ k * heckeElemSymm k α) * Polynomial.X ^ (n - k) := by
  have hadd : (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) =
      ∏ i ∈ (Finset.univ : Finset (Fin n)), (Polynomial.C (-α i) + Polynomial.X) :=
    Finset.prod_congr rfl fun i _ ↦ by simp [sub_eq_add_neg, add_comm]
  rw [frobeniusCharPoly_def, hadd, Finset.prod_add]
  have hterm : ∀ s : Finset (Fin n),
      (∏ i ∈ s, Polynomial.C (-α i)) *
          (∏ _i ∈ (Finset.univ : Finset (Fin n)) \ s, (Polynomial.X : ℂ[X])) =
        Polynomial.C ((-1) ^ s.card * ∏ i ∈ s, α i) * Polynomial.X ^ (n - s.card) := fun s ↦ by
    have hsdiff : ((Finset.univ : Finset (Fin n)) \ s).card = n - s.card := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    rw [← map_prod, Finset.prod_const, hsdiff]
    congr 2
    calc
      (∏ i ∈ s, -α i) = ∏ i ∈ s, ((-1 : ℂ) * α i) := Finset.prod_congr rfl fun i _ ↦ by ring
      _ = (-1) ^ s.card * ∏ i ∈ s, α i := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hpowerset : (Finset.univ : Finset (Fin n)).powerset =
      (Finset.range (n + 1)).biUnion fun k ↦
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext s
    simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, true_and]
    have hle := Finset.card_le_card (Finset.subset_univ s)
    rw [Finset.card_fin] at hle
    exact ⟨s.card, Nat.lt_succ_of_le hle, rfl⟩
  calc
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ i ∈ s, Polynomial.C (-α i)) *
          ∏ _i ∈ (Finset.univ : Finset (Fin n)) \ s, (Polynomial.X : ℂ[X])) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        Polynomial.C ((-1) ^ s.card * ∏ i ∈ s, α i) * Polynomial.X ^ (n - s.card) :=
      Finset.sum_congr rfl fun s _ ↦ hterm s
    _ = ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          Polynomial.C ((-1) ^ s.card * ∏ i ∈ s, α i) * Polynomial.X ^ (n - s.card) := by
      rw [hpowerset, Finset.sum_biUnion]
      exact fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
        hne (((Finset.mem_powersetCard.mp hs₁).2).symm.trans (Finset.mem_powersetCard.mp hs₂).2)
    _ = ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((-1) ^ k * heckeElemSymm k α) * Polynomial.X ^ (n - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [heckeElemSymm_def, Finset.mul_sum, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]

/-- The multiset of roots of `frobeniusCharPoly α` is `Multiset.map α Finset.univ.val`. -/
theorem roots_frobeniusCharPoly {n : ℕ} (α : Fin n → ℂ) :
    (frobeniusCharPoly α).roots = Multiset.map α Finset.univ.val := by
  have hprod :
      frobeniusCharPoly α =
        ((Multiset.map α Finset.univ.val).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [frobeniusCharPoly_def, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod]
  exact Polynomial.roots_multiset_prod_X_sub_C (Multiset.map α Finset.univ.val)

/-- Two tuples have the same spherical Hecke polynomial if and only if they have the same
elementary symmetric Hecke eigenvalues $e_k(\alpha)$ for all $1 \le k \le n$. -/
theorem satakePoly_eq_iff_heckeElemSymm_eq {n : ℕ} (α₁ α₂ : Fin n → ℂ) :
    satakePoly α₁ = satakePoly α₂ ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → heckeElemSymm k α₁ = heckeElemSymm k α₂ := by
  refine ⟨fun hp k _ _ ↦ ?_, fun he ↦ ?_⟩
  · rw [heckeElemSymm_eq_neg_one_pow_mul_coeff, heckeElemSymm_eq_neg_one_pow_mul_coeff, hp]
  · rw [satakePoly_eq_sum_heckeElemSymm, satakePoly_eq_sum_heckeElemSymm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rw [he k hkpos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Two tuples have the same spherical Hecke polynomial if and only if they determine the same
multiset of Satake parameters. -/
theorem satakePoly_eq_iff_multiset_eq {n : ℕ} (α₁ α₂ : Fin n → ℂ) :
    satakePoly α₁ = satakePoly α₂ ↔
      Multiset.map α₁ Finset.univ.val = Multiset.map α₂ Finset.univ.val := by
  refine ⟨fun hp ↦ ?_, fun hm ↦ ?_⟩
  · have he := (satakePoly_eq_iff_heckeElemSymm_eq α₁ α₂).mp hp
    have hchar : frobeniusCharPoly α₁ = frobeniusCharPoly α₂ := by
      rw [frobeniusCharPoly_eq_sum_heckeElemSymm, frobeniusCharPoly_eq_sum_heckeElemSymm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · rw [he k hkpos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [← roots_frobeniusCharPoly α₁, ← roots_frobeniusCharPoly α₂, hchar]
  · rcases (multiset_map_eq_iff_isWeylEquivalent α₁ α₂).mp hm with ⟨σ, rfl⟩
    exact (satakePoly_comp_perm α₁ σ).symm

/-- Spectral uniqueness for the Satake isomorphism: `satakePoly α₁ = satakePoly α₂` holds if and
only if $\alpha_1$ and $\alpha_2$ lie in the same Weyl-group orbit under $S_n$. -/
theorem satakePoly_eq_iff_isWeylEquivalent {n : ℕ} (α₁ α₂ : Fin n → ℂ) :
    satakePoly α₁ = satakePoly α₂ ↔ IsWeylEquivalent α₁ α₂ :=
  (satakePoly_eq_iff_multiset_eq α₁ α₂).trans (multiset_map_eq_iff_isWeylEquivalent α₁ α₂)

/-! ### Adams / Newton Power-Sum Traces and Newton--Girard Recurrences -/

/-- Adams / Newton power-sum trace $p_r(\alpha) = \sum_{i=1}^n \alpha_i^r$. -/
noncomputable def powerSumTrace {n : ℕ} (r : ℕ) (α : Fin n → ℂ) : ℂ := ∑ i : Fin n, (α i) ^ r

/-- Definitional unfolding of `powerSumTrace`. -/
theorem powerSumTrace_def {n : ℕ} (r : ℕ) (α : Fin n → ℂ) :
    powerSumTrace r α = ∑ i : Fin n, (α i) ^ r := rfl

/-- At exponent $r = 0$, `powerSumTrace 0 α` equals the rank $n$. -/
@[simp] theorem powerSumTrace_zero {n : ℕ} (α : Fin n → ℂ) : powerSumTrace 0 α = (n : ℂ) := by
  simp [powerSumTrace]

/-- At exponent $r = 1$, `powerSumTrace 1 α` is the trace $\sum_{i=1}^n \alpha_i$. -/
@[simp] theorem powerSumTrace_one {n : ℕ} (α : Fin n → ℂ) :
    powerSumTrace 1 α = ∑ i : Fin n, α i := by simp [powerSumTrace]

/-- Agreement of the first power-sum trace with `heckeElemSymm 1 α`. -/
theorem powerSumTrace_one_eq_heckeElemSymm_one {n : ℕ} (α : Fin n → ℂ) :
    powerSumTrace 1 α = heckeElemSymm 1 α := by rw [powerSumTrace_one, heckeElemSymm_one]

/-- Weyl-invariance of all Adams / Newton power-sum traces. -/
theorem powerSumTrace_comp_perm {n : ℕ} (r : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    powerSumTrace r (α ∘ σ) = powerSumTrace r α := by
  rw [powerSumTrace_def, powerSumTrace_def]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private noncomputable def newtonAux {n : ℕ} (k d : ℕ) (α : Fin n → ℂ) : ℂ :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∑ i ∈ s, (∏ j ∈ s, α j) * (α i) ^ d

private lemma newtonAux_zero_left {n : ℕ} (d : ℕ) (α : Fin n → ℂ) : newtonAux 0 d α = 0 := by
  simp [newtonAux]

private lemma newtonAux_zero_right {n : ℕ} (m : ℕ) (α : Fin n → ℂ) :
    newtonAux m 0 α = (m : ℂ) * heckeElemSymm m α := by
  rw [newtonAux, heckeElemSymm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_powersetCard.mp hs).2, mul_comm]

private lemma heckeElemSymm_mul_powerSumTrace_succ {n : ℕ} (k d : ℕ) (α : Fin n → ℂ) :
    heckeElemSymm k α * powerSumTrace (d + 1) α =
      newtonAux k (d + 1) α + newtonAux (k + 1) d α := by
  rw [heckeElemSymm_def, powerSumTrace_def, Finset.sum_mul]
  have hsplit :
      (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (∏ j ∈ s, α j) * ∑ i : Fin n, (α i) ^ (d + 1)) =
        newtonAux k (d + 1) α +
          ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ∑ i ∈ sᶜ, (∏ j ∈ s, α j) * (α i) ^ (d + 1) := by
    rw [newtonAux, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_sum_compl s]
  rw [hsplit]
  congr 1
  have hsig₁ := Finset.sum_sigma' (Finset.powersetCard k (Finset.univ : Finset (Fin n)))
    (fun s ↦ sᶜ) (fun s i ↦ (∏ j ∈ s, α j) * (α i) ^ (d + 1))
  have hsig₂ := Finset.sum_sigma' (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n)))
    (fun t ↦ t) (fun t i ↦ (∏ j ∈ t, α j) * (α i) ^ d)
  rw [newtonAux, hsig₁, hsig₂]
  refine Finset.sum_bij (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨s, i⟩ hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl] at hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.card_insert_of_notMem hp.2, hp.1.2]
    exact ⟨⟨Finset.subset_univ _, rfl⟩, Finset.mem_insert_self i s⟩
  · rintro ⟨s₁, i₁⟩ hp₁ ⟨s₂, i₂⟩ hp₂ heq
    rw [Finset.mem_sigma, Finset.mem_compl] at hp₁ hp₂
    have hi : i₁ = i₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    subst hi
    have herase := congr_arg (fun t : Finset (Fin n) ↦ t.erase i₁) (Sigma.mk.inj_iff.mp heq).1
    rw [Finset.erase_insert hp₁.2, Finset.erase_insert hp₂.2] at herase
    exact Sigma.ext herase HEq.rfl
  · rintro ⟨t, i⟩ hq
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hq
    refine ⟨⟨t.erase i, i⟩, ?_, Sigma.ext (Finset.insert_erase hq.2) HEq.rfl⟩
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl]
    have hpos : 0 < t.card := Finset.card_pos.mpr ⟨i, hq.2⟩
    rw [Finset.card_erase_of_mem hq.2, hq.1.2]
    exact ⟨⟨Finset.subset_univ _, by omega⟩, Finset.notMem_erase i t⟩
  · rintro ⟨s, i⟩ hp
    rw [Finset.mem_sigma, Finset.mem_compl] at hp
    rw [Finset.prod_insert hp.2, pow_succ']
    ring

/-- General homogeneous Newton--Girard identity for all ranks $n$ and degrees $m \in \mathbb{N}$:
$\sum_{k=0}^{m-1} (-1)^k e_k(\alpha) p_{m-k}(\alpha) + (-1)^m m e_m(\alpha) = 0$. -/
theorem newton_girard_sum_eq_zero {n : ℕ} (m : ℕ) (α : Fin n → ℂ) :
    (∑ k ∈ Finset.range m, (-1) ^ k * heckeElemSymm k α * powerSumTrace (m - k) α) +
      (-1) ^ m * (m : ℂ) * heckeElemSymm m α = 0 := by
  let f : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * newtonAux k (m - k) α
  have htele : ∀ k ∈ Finset.range m,
      (-1) ^ k * heckeElemSymm k α * powerSumTrace (m - k) α = f k - f (k + 1) := by
    intro k hk
    have hlt : k < m := Finset.mem_range.mp hk
    have hmk : m - k = (m - (k + 1)) + 1 := by omega
    rw [hmk, mul_assoc, heckeElemSymm_mul_powerSumTrace_succ]
    simp only [f, hmk, pow_succ]
    ring
  rw [Finset.sum_congr rfl htele, Finset.sum_range_sub' f m]
  simp only [f, pow_zero, one_mul, newtonAux_zero_left, Nat.sub_zero, Nat.sub_self,
    newtonAux_zero_right]
  ring

/-- Isolated Newton--Girard recurrence expressing $p_m(\alpha)$ for $m \ge 1$ in terms of lower
power-sum traces and the elementary symmetric eigenvalues $e_1(\alpha), \dots, e_m(\alpha)$. -/
theorem powerSumTrace_eq_newton_recurrence {n m : ℕ} (hm : 1 ≤ m) (α : Fin n → ℂ) :
    powerSumTrace m α =
      (∑ k ∈ Finset.Icc 1 (m - 1),
          (-1) ^ (k + 1) * heckeElemSymm k α * powerSumTrace (m - k) α) +
        (-1) ^ (m + 1) * (m : ℂ) * heckeElemSymm m α := by
  have hzero := newton_girard_sum_eq_zero m α
  have hrange : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at hzero
  simp only [pow_zero, heckeElemSymm_zero, mul_one, Nat.sub_zero] at hzero
  have hsum_sign :
      ∑ k ∈ Finset.Icc 1 (m - 1), (-1) ^ (k + 1) * heckeElemSymm k α * powerSumTrace (m - k) α =
        - ∑ k ∈ Finset.Icc 1 (m - 1), (-1) ^ k * heckeElemSymm k α * powerSumTrace (m - k) α := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hsum_sign, pow_succ]
  linear_combination hzero

/-- Quadratic Newton identity $p_2(\alpha) = e_1(\alpha)^2 - 2 e_2(\alpha)$. -/
theorem powerSumTrace_two {n : ℕ} (α : Fin n → ℂ) :
    powerSumTrace 2 α = heckeElemSymm 1 α ^ 2 - 2 * heckeElemSymm 2 α := by
  have h2 := newton_girard_sum_eq_zero 2 α
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  simp only [zero_add, pow_zero, heckeElemSymm_zero, mul_one, Nat.sub_zero, pow_one,
    Nat.reduceSub, powerSumTrace_one_eq_heckeElemSymm_one, Nat.cast_ofNat] at h2
  linear_combination h2

/-- Cubic Newton identity $p_3 = e_1^3 - 3 e_1 e_2 + 3 e_3$ for `powerSumTrace 3 α`. -/
theorem powerSumTrace_three {n : ℕ} (α : Fin n → ℂ) :
    powerSumTrace 3 α =
      heckeElemSymm 1 α ^ 3 - 3 * heckeElemSymm 1 α * heckeElemSymm 2 α +
        3 * heckeElemSymm 3 α := by
  have h3 := newton_girard_sum_eq_zero 3 α
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h3
  simp only [zero_add, pow_zero, heckeElemSymm_zero, mul_one, Nat.sub_zero, pow_one,
    Nat.reduceSub, powerSumTrace_two, powerSumTrace_one_eq_heckeElemSymm_one,
    Nat.cast_ofNat] at h3
  linear_combination h3

/-- Rank-$1$ Newton trace specialization: for $\mathrm{GL}_1$, $p_r(\alpha) = \alpha_0^r$. -/
theorem newton_dim_one (α : Fin 1 → ℂ) (r : ℕ) :
    powerSumTrace r α = centralParam α ^ r := by simp [powerSumTrace_def, centralParam_def]

/-- Rank-$2$ quadratic Newton specialization $p_2(\alpha) = e_1(\alpha)^2 - 2 \det(\alpha)$. -/
theorem newton_dim_two_sq (α : Fin 2 → ℂ) :
    powerSumTrace 2 α = heckeElemSymm 1 α ^ 2 - 2 * centralParam α := by
  rw [powerSumTrace_two, heckeElemSymm_top]

/-- Rank-$2$ cubic Newton formula $p_3(\alpha) = e_1(\alpha)^3 - 3 e_1(\alpha) \det(\alpha)$. -/
theorem newton_dim_two_cube (α : Fin 2 → ℂ) :
    powerSumTrace 3 α = heckeElemSymm 1 α ^ 3 - 3 * heckeElemSymm 1 α * centralParam α := by
  rw [powerSumTrace_three, heckeElemSymm_top, heckeElemSymm_of_gt (k := 3) α (by omega)]
  ring

/-- Rank-$3$ cubic Newton specialization on $\mathrm{GL}_3$. -/
theorem newton_dim_three_cube (α : Fin 3 → ℂ) :
    powerSumTrace 3 α =
      heckeElemSymm 1 α ^ 3 - 3 * heckeElemSymm 1 α * heckeElemSymm 2 α + 3 * centralParam α := by
  rw [powerSumTrace_three, heckeElemSymm_top]

/-- Formal derivative of the spherical Hecke polynomial `satakePoly α`. -/
theorem derivative_satakePoly {n : ℕ} (α : Fin n → ℂ) :
    Polynomial.derivative (satakePoly α) =
      - ∑ i : Fin n, Polynomial.C (α i) *
          ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (α j) * Polynomial.X) := by
  rw [satakePoly_def, Polynomial.derivative_prod_finset, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hderiv : Polynomial.derivative (1 - Polynomial.C (α i) * Polynomial.X) =
      -Polynomial.C (α i) := by simp
  rw [hderiv]
  ring

/-- Polynomial logarithmic-derivative identity: up to degree $M$, the coefficients of
$-X P_\alpha'(X)$ match those of $P_\alpha(X) \sum_{d=1}^M p_d(\alpha) X^d$. -/
theorem coeff_neg_X_mul_derivative_satakePoly {n M r : ℕ} (α : Fin n → ℂ) (hr : r ≤ M) :
    (-Polynomial.X * Polynomial.derivative (satakePoly α)).coeff r =
      (satakePoly α *
          ∑ d ∈ Finset.Icc 1 M, Polynomial.C (powerSumTrace d α) * Polynomial.X ^ d).coeff r := by
  have hlhs : (-Polynomial.X * Polynomial.derivative (satakePoly α)).coeff r =
      -(r : ℂ) * (satakePoly α).coeff r := by
    rcases r with _ | r'
    · simp
    · simp only [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  rw [hlhs, Finset.mul_sum, coeff_finset_sum]
  rcases r with _ | r'
  · simp
  · set m := r' + 1
    have hterm : ∀ d ∈ Finset.Icc 1 M,
        (satakePoly α * (Polynomial.C (powerSumTrace d α) * Polynomial.X ^ d)).coeff m =
          if d ≤ m then (satakePoly α).coeff (m - d) * powerSumTrace d α else 0 := fun d _ ↦ by
      rw [← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 M).filter (fun d ↦ d ≤ m) = Finset.Icc 1 m := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt]
    have hbij : (∑ d ∈ Finset.Icc 1 m, (satakePoly α).coeff (m - d) * powerSumTrace d α) =
        ∑ k ∈ Finset.range m, (-1) ^ k * heckeElemSymm k α * powerSumTrace (m - k) α := by
      refine Finset.sum_bij (fun d _ ↦ m - d) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_Icc] at hd
        exact Finset.mem_range.mpr (by omega)
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [Finset.mem_Icc] at hd₁ hd₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨m - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d hd
        rw [Finset.mem_Icc] at hd
        have hsub : m - (m - d) = d := by omega
        rw [coeff_satakePoly, hsub]
    rw [hbij, coeff_satakePoly]
    linear_combination -(newton_girard_sum_eq_zero m α)

/-! ### Harris--Taylor Half-Integral Determinant Twist and Weil Purity -/

/-- Real half-integral Tate / purity shift factor $q^{(n-1)/2}$ normalizing unramified
$\mathrm{GL}_n$ Satake parameters to arithmetic Frobenius eigenvalues of weight $n - 1$. -/
noncomputable def htShiftFactor (q : ℝ) (n : ℕ) : ℝ := q ^ (((n : ℝ) - 1) / 2)

/-- Definitional unfolding of `htShiftFactor`. -/
theorem htShiftFactor_def (q : ℝ) (n : ℕ) : htShiftFactor q n = q ^ (((n : ℝ) - 1) / 2) := rfl

/-- Arithmetic Frobenius eigenvalues $\beta_i = q^{(n-1)/2} \alpha_i$ associated via
$\mathrm{rec}_{\mathrm{HT}}(\Pi_w \otimes |\det|_w^{(1-n)/2})$ to $\alpha$ at residue size $q$. -/
noncomputable def htFrobeniusEigenvalues {n : ℕ} (q : ℝ) (α : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * α i

/-- Definitional unfolding of `htFrobeniusEigenvalues`. -/
theorem htFrobeniusEigenvalues_def {n : ℕ} (q : ℝ) (α : Fin n → ℂ) :
    htFrobeniusEigenvalues q α = fun i ↦ ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * α i := rfl

/-- Pointwise evaluation of `htFrobeniusEigenvalues`. -/
@[simp] theorem htFrobeniusEigenvalues_apply {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (i : Fin n) :
    htFrobeniusEigenvalues q α i = ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * α i := rfl

/-- Compatibility between `htFrobeniusEigenvalues` and `htShiftFactor`. -/
theorem htFrobeniusEigenvalues_eq_htShiftFactor_mul {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (i : Fin n) :
    htFrobeniusEigenvalues q α i = (htShiftFactor q n : ℂ) * α i := rfl

/-- Harris--Taylor arithmetic reciprocity twist lifted to `UnramifiedSatakeRoot n` for $q > 0$. -/
noncomputable def htReciprocityTwist (q : ℝ) (n : ℕ) (hq : 0 < q)
    (S : UnramifiedSatakeRoot n) : UnramifiedSatakeRoot n where
  α := htFrobeniusEigenvalues q S.α
  ne_zero i := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hq _))) (S.ne_zero i)

/-- Definitional unfolding of `htReciprocityTwist`. -/
theorem htReciprocityTwist_def (q : ℝ) (n : ℕ) (hq : 0 < q) (S : UnramifiedSatakeRoot n) :
    htReciprocityTwist q n hq S =
      ⟨htFrobeniusEigenvalues q S.α, (htReciprocityTwist q n hq S).ne_zero⟩ := rfl

/-- Underlying Frobenius eigenvalue tuple of `htReciprocityTwist`. -/
@[simp] theorem htReciprocityTwist_α (q : ℝ) (n : ℕ) (hq : 0 < q) (S : UnramifiedSatakeRoot n) :
    (htReciprocityTwist q n hq S).α = htFrobeniusEigenvalues q S.α := rfl

/-- For $\mathrm{GL}_1$ ($n = 1$), `htShiftFactor q 1 = 1` (class field theory weight $0$). -/
@[simp] theorem htShiftFactor_one (q : ℝ) : htShiftFactor q 1 = 1 := by simp [htShiftFactor]

/-- For $\mathrm{GL}_1$, `htFrobeniusEigenvalues q α` coincides identically with `α`. -/
theorem htFrobeniusEigenvalues_dim_one (q : ℝ) (α : Fin 1 → ℂ) :
    htFrobeniusEigenvalues q α = α := funext fun i ↦ by simp [htFrobeniusEigenvalues]

/-- For $\mathrm{GL}_2$ ($n = 2$), `htShiftFactor q 2 = √q` (weight $1$). -/
theorem htShiftFactor_two (q : ℝ) : htShiftFactor q 2 = Real.sqrt q := by
  rw [htShiftFactor_def, Real.sqrt_eq_rpow]
  norm_num

/-- Pointwise $\mathrm{GL}_2$ formula $\beta_i = \sqrt{q} \, \alpha_i$. -/
theorem htFrobeniusEigenvalues_dim_two (q : ℝ) (α : Fin 2 → ℂ) (i : Fin 2) :
    htFrobeniusEigenvalues q α i = (Real.sqrt q : ℂ) * α i := by
  rw [htFrobeniusEigenvalues_eq_htShiftFactor_mul, htShiftFactor_two]

/-- Determinant formula for $\mathrm{GL}_2$ ($q \ge 0$):
$\beta_0 \beta_1 = q (\alpha_0 \alpha_1)$. -/
theorem det_htFrobeniusEigenvalues_dim_two (q : ℝ) (hq : 0 ≤ q) (α : Fin 2 → ℂ) :
    htFrobeniusEigenvalues q α 0 * htFrobeniusEigenvalues q α 1 = (q : ℂ) * (α 0 * α 1) := by
  rw [htFrobeniusEigenvalues_dim_two, htFrobeniusEigenvalues_dim_two]
  have hsq : ((Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)) = (q : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt hq
  linear_combination (α 0 * α 1) * hsq

/-- For $\mathrm{GL}_3$ ($n = 3$), `htShiftFactor q 3 = q` (weight $2$). -/
theorem htShiftFactor_three (q : ℝ) : htShiftFactor q 3 = q := by
  rw [htShiftFactor_def]
  have hexp : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hexp, Real.rpow_one]

/-- Pointwise $\mathrm{GL}_3$ formula $\beta_i = q \, \alpha_i$. -/
theorem htFrobeniusEigenvalues_dim_three (q : ℝ) (α : Fin 3 → ℂ) (i : Fin 3) :
    htFrobeniusEigenvalues q α i = (q : ℂ) * α i := by
  rw [htFrobeniusEigenvalues_eq_htShiftFactor_mul, htShiftFactor_three]

/-- Determinant formula $\beta_0 \beta_1 \beta_2 = q^3 (\alpha_0 \alpha_1 \alpha_2)$ ($n = 3$). -/
theorem det_htFrobeniusEigenvalues_dim_three (q : ℝ) (α : Fin 3 → ℂ) :
    htFrobeniusEigenvalues q α 0 * htFrobeniusEigenvalues q α 1 * htFrobeniusEigenvalues q α 2 =
      (q : ℂ) ^ 3 * (α 0 * α 1 * α 2) := by
  simp only [htFrobeniusEigenvalues_dim_three]
  ring

/-- Weyl-equivariance of `htFrobeniusEigenvalues`. -/
theorem htFrobeniusEigenvalues_comp_perm {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    htFrobeniusEigenvalues q (α ∘ σ) = htFrobeniusEigenvalues q α ∘ σ := rfl

private lemma htShift_pow_eq_rpow (q : ℝ) (hq : 0 ≤ q) (n m : ℕ) :
    (((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) ^ m) =
      ((q ^ ((m : ℝ) * ((n : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq]
  congr 2
  ring

/-- Determinant scaling $\prod_i \beta_i = q^{n(n-1)/2} \prod_i \alpha_i$ for $q \ge 0$. -/
theorem prod_htFrobeniusEigenvalues {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (α : Fin n → ℂ) :
    (∏ i : Fin n, htFrobeniusEigenvalues q α i) =
      ((q ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℝ) : ℂ) * ∏ i : Fin n, α i := by
  simp only [htFrobeniusEigenvalues_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, htShift_pow_eq_rpow q hq n n]

/-- Central character scaling of `centralParam` under `htFrobeniusEigenvalues`. -/
theorem centralParam_htFrobeniusEigenvalues {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (α : Fin n → ℂ) :
    centralParam (htFrobeniusEigenvalues q α) =
      ((q ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℝ) : ℂ) * centralParam α :=
  prod_htFrobeniusEigenvalues q hq α

/-- General-rank Newton trace scaling $p_r(\beta) = q^{r(n-1)/2} p_r(\alpha)$ ($q \ge 0$). -/
theorem powerSumTrace_htFrobeniusEigenvalues {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (r : ℕ) (α : Fin n → ℂ) :
    powerSumTrace r (htFrobeniusEigenvalues q α) =
      ((q ^ ((r : ℝ) * ((n : ℝ) - 1) / 2) : ℝ) : ℂ) * powerSumTrace r α := by
  rw [powerSumTrace_def, powerSumTrace_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [htFrobeniusEigenvalues_apply, mul_pow, htShift_pow_eq_rpow q hq n r]

/-- Elementary symmetric Hecke scaling $e_k(\beta) = q^{k(n-1)/2} e_k(\alpha)$ ($q \ge 0$). -/
theorem heckeElemSymm_htFrobeniusEigenvalues {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (k : ℕ) (α : Fin n → ℂ) :
    heckeElemSymm k (htFrobeniusEigenvalues q α) =
      ((q ^ ((k : ℝ) * ((n : ℝ) - 1) / 2) : ℝ) : ℂ) * heckeElemSymm k α := by
  rw [heckeElemSymm_def, heckeElemSymm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [htFrobeniusEigenvalues_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2,
    htShift_pow_eq_rpow q hq n k]

/-- Variable-rescaling identity for `satakePoly` under `htFrobeniusEigenvalues`. -/
theorem eval_satakePoly_htFrobeniusEigenvalues {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (z : ℂ) :
    (satakePoly (htFrobeniusEigenvalues q α)).eval z =
      (satakePoly α).eval ((htShiftFactor q n : ℂ) * z) := by
  rw [eval_satakePoly, eval_satakePoly]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [htFrobeniusEigenvalues_eq_htShiftFactor_mul]
  ring

/-- A Satake tuple $\alpha$ is Ramanujan-tempered if $\|\alpha_i\| = 1$ for all $i$. -/
def IsRamanujanTempered {n : ℕ} (α : Fin n → ℂ) : Prop := ∀ i : Fin n, ‖α i‖ = 1

/-- Definitional unfolding of `IsRamanujanTempered`. -/
theorem IsRamanujanTempered_def {n : ℕ} (α : Fin n → ℂ) :
    IsRamanujanTempered α ↔ ∀ i : Fin n, ‖α i‖ = 1 := Iff.rfl

/-- An eigenvalue tuple $\beta$ is Weil-pure of weight $w$ at $q$ if $\|\beta_i\| = q^{w/2}$. -/
def IsWeilPureOfWeight {n : ℕ} (q : ℝ) (w : ℝ) (β : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, ‖β i‖ = q ^ (w / 2)

/-- Definitional unfolding of `IsWeilPureOfWeight`. -/
theorem IsWeilPureOfWeight_def {n : ℕ} (q : ℝ) (w : ℝ) (β : Fin n → ℂ) :
    IsWeilPureOfWeight q w β ↔ ∀ i : Fin n, ‖β i‖ = q ^ (w / 2) := Iff.rfl

/-- Equivalence between Ramanujan temperedness of $\alpha$ and weight-$(n-1)$ Weil purity of
$\beta_i = q^{(n-1)/2} \alpha_i$ for $q > 0$. -/
theorem isWeilPureOfWeight_htFrobeniusEigenvalues_iff {n : ℕ} (q : ℝ) (hq : 0 < q)
    (α : Fin n → ℂ) :
    IsWeilPureOfWeight q ((n : ℝ) - 1) (htFrobeniusEigenvalues q α) ↔ IsRamanujanTempered α := by
  have hpos : 0 < q ^ (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hq _
  have hnorm : ‖((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)‖ = q ^ (((n : ℝ) - 1) / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  refine ⟨fun hp i ↦ ?_, fun ht i ↦ ?_⟩
  · have hi := hp i
    rw [htFrobeniusEigenvalues_apply, norm_mul, hnorm] at hi
    exact mul_left_cancel₀ (ne_of_gt hpos) (hi.trans (mul_one _).symm)
  · rw [htFrobeniusEigenvalues_apply, norm_mul, hnorm, ht i, mul_one]

/-! ### Local Euler Factors and Exact Analytic Shift Compatibility -/

/-- Inverse local Euler factor $\prod_{i=1}^n (1 - \gamma_i q^{-s})$. -/
noncomputable def invEulerFactor {n : ℕ} (γ : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, (1 - γ i * (q : ℂ) ^ (-s))

/-- Definitional unfolding of `invEulerFactor`. -/
theorem invEulerFactor_def {n : ℕ} (γ : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    invEulerFactor γ q s = ∏ i : Fin n, (1 - γ i * (q : ℂ) ^ (-s)) := rfl

/-- Unramified local $L$-factor $L(s, \gamma) = \prod_{i=1}^n (1 - \gamma_i q^{-s})^{-1}$. -/
noncomputable def localLFactor {n : ℕ} (γ : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (invEulerFactor γ q s)⁻¹

/-- Definitional unfolding of `localLFactor`. -/
theorem localLFactor_def {n : ℕ} (γ : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    localLFactor γ q s = (invEulerFactor γ q s)⁻¹ := rfl

/-- In rank zero, `invEulerFactor` is identically $1$. -/
@[simp] theorem invEulerFactor_zero_dim (γ : Fin 0 → ℂ) (q : ℝ) (s : ℂ) :
    invEulerFactor γ q s = 1 := by simp [invEulerFactor]

/-- In rank zero, `localLFactor` is identically $1$. -/
@[simp] theorem localLFactor_zero_dim (γ : Fin 0 → ℂ) (q : ℝ) (s : ℂ) :
    localLFactor γ q s = 1 := by simp [localLFactor]

/-- Identification of `invEulerFactor γ q s` with `(satakePoly γ).eval (q ^ (-s))`. -/
theorem invEulerFactor_eq_eval_satakePoly {n : ℕ} (γ : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    invEulerFactor γ q s = (satakePoly γ).eval ((q : ℂ) ^ (-s)) := by
  rw [eval_satakePoly, invEulerFactor_def]

/-- Weyl-invariance of `invEulerFactor`. -/
theorem invEulerFactor_comp_perm {n : ℕ} (γ : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (q : ℝ)
    (s : ℂ) : invEulerFactor (γ ∘ σ) q s = invEulerFactor γ q s := by
  rw [invEulerFactor_eq_eval_satakePoly, invEulerFactor_eq_eval_satakePoly, satakePoly_comp_perm]

/-- Weyl-invariance of `localLFactor`. -/
theorem localLFactor_comp_perm {n : ℕ} (γ : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (q : ℝ)
    (s : ℂ) : localLFactor (γ ∘ σ) q s = localLFactor γ q s := by
  rw [localLFactor_def, localLFactor_def, invEulerFactor_comp_perm]

/-- Branch-cut-safe equality `(htShiftFactor q n : ℂ) = (q : ℂ) ^ (((n : ℂ) - 1) / 2)` ($q > 0$). -/
theorem ofReal_htShiftFactor_eq_cpow (q : ℝ) (hq : 0 < q) (n : ℕ) :
    (htShiftFactor q n : ℂ) = (q : ℂ) ^ (((n : ℂ) - 1) / 2) := by
  rw [htShiftFactor_def, Complex.ofReal_cpow (le_of_lt hq)]
  congr 1
  push_cast
  ring

/-- Pointwise Dirichlet-monomial identity $\beta_i q^{-s} = \alpha_i q^{-(s - (n-1)/2)}$
for $q > 0$. -/
theorem htFrobeniusEigenvalues_mul_cpow_neg {n : ℕ} (q : ℝ) (hq : 0 < q) (α : Fin n → ℂ)
    (s : ℂ) (i : Fin n) :
    htFrobeniusEigenvalues q α i * (q : ℂ) ^ (-s) =
      α i * (q : ℂ) ^ (-(s - ((n : ℂ) - 1) / 2)) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq)
  rw [htFrobeniusEigenvalues_eq_htShiftFactor_mul, ofReal_htShiftFactor_eq_cpow q hq n]
  calc
    (q : ℂ) ^ (((n : ℂ) - 1) / 2) * α i * (q : ℂ) ^ (-s) =
        α i * ((q : ℂ) ^ (((n : ℂ) - 1) / 2) * (q : ℂ) ^ (-s)) := by ring
    _ = α i * (q : ℂ) ^ (((n : ℂ) - 1) / 2 + -s) := by rw [← Complex.cpow_add _ _ hq_ne]
    _ = α i * (q : ℂ) ^ (-(s - ((n : ℂ) - 1) / 2)) := by
      congr 2
      ring

/-- Exact local inverse Euler factor matching for the Harris--Taylor twist ($q > 0$). -/
theorem invEulerFactor_htFrobeniusEigenvalues {n : ℕ} (q : ℝ) (hq : 0 < q) (α : Fin n → ℂ) (s : ℂ) :
    invEulerFactor (htFrobeniusEigenvalues q α) q s =
      invEulerFactor α q (s - ((n : ℂ) - 1) / 2) :=
  Finset.prod_congr rfl fun i _ ↦ by rw [htFrobeniusEigenvalues_mul_cpow_neg q hq α s i]

/-- Shifted inverse Euler factor matching at $s + (n - 1)/2$. -/
theorem invEulerFactor_htFrobeniusEigenvalues_add {n : ℕ} (q : ℝ) (hq : 0 < q) (α : Fin n → ℂ)
    (s : ℂ) :
    invEulerFactor (htFrobeniusEigenvalues q α) q (s + ((n : ℂ) - 1) / 2) =
      invEulerFactor α q s := by
  rw [invEulerFactor_htFrobeniusEigenvalues q hq α (s + ((n : ℂ) - 1) / 2), add_sub_cancel_right]

/-- Exact local $L$-factor matching $L_{\mathrm{gal}}(s) = L_{\mathrm{aut}}(s - (n - 1)/2)$
for $q > 0$. -/
theorem localLFactor_htFrobeniusEigenvalues {n : ℕ} (q : ℝ) (hq : 0 < q) (α : Fin n → ℂ) (s : ℂ) :
    localLFactor (htFrobeniusEigenvalues q α) q s = localLFactor α q (s - ((n : ℂ) - 1) / 2) := by
  rw [localLFactor_def, localLFactor_def, invEulerFactor_htFrobeniusEigenvalues q hq α s]

/-- Half-integral determinant-twist form $L_{\mathrm{gal}}(s) = L_{\mathrm{aut}}(s + (1 - n)/2)$. -/
theorem localLFactor_htFrobeniusEigenvalues_eq_add_one_sub {n : ℕ} (q : ℝ) (hq : 0 < q)
    (α : Fin n → ℂ) (s : ℂ) :
    localLFactor (htFrobeniusEigenvalues q α) q s = localLFactor α q (s + (1 - (n : ℂ)) / 2) := by
  rw [localLFactor_htFrobeniusEigenvalues q hq α s]
  congr 1
  ring

/-- Automorphic-centered local $L$-factor matching
$L_{\mathrm{gal}}(s + (n - 1)/2) = L_{\mathrm{aut}}(s)$ for $q > 0$. -/
theorem localLFactor_htFrobeniusEigenvalues_add {n : ℕ} (q : ℝ) (hq : 0 < q) (α : Fin n → ℂ)
    (s : ℂ) :
    localLFactor (htFrobeniusEigenvalues q α) q (s + ((n : ℂ) - 1) / 2) = localLFactor α q s := by
  rw [localLFactor_def, localLFactor_def, invEulerFactor_htFrobeniusEigenvalues_add q hq α s]

/-- Nonvanishing of `invEulerFactor α q s` on $\mathrm{Re}(s) > 0$ for tempered $\alpha$
($q > 1$). -/
theorem invEulerFactor_ne_zero_of_tempered {n : ℕ} (q : ℝ) (hq : 1 < q) {α : Fin n → ℂ}
    (hα : IsRamanujanTempered α) {s : ℂ} (hs : 0 < s.re) : invEulerFactor α q s ≠ 0 := by
  rw [invEulerFactor_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ fun hsub ↦ ?_
  have heq : α i * (q : ℂ) ^ (-s) = 1 := by linear_combination -hsub
  have hnorm : ‖α i * (q : ℂ) ^ (-s)‖ = 1 := by rw [heq, norm_one]
  rw [norm_mul, hα i, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hq) (-s),
    Complex.neg_re] at hnorm
  linarith [Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)]

/-- Nonvanishing of `localLFactor α q s` on $\mathrm{Re}(s) > 0$ for tempered $\alpha$ ($q > 1$). -/
theorem localLFactor_ne_zero_of_tempered {n : ℕ} (q : ℝ) (hq : 1 < q) {α : Fin n → ℂ}
    (hα : IsRamanujanTempered α) {s : ℂ} (hs : 0 < s.re) :
    localLFactor α q s ≠ 0 :=
  inv_ne_zero (invEulerFactor_ne_zero_of_tempered q hq hα hs)

/-- Nonvanishing of the Galois inverse Euler factor on $\mathrm{Re}(s) > (n - 1)/2$ ($q > 1$). -/
theorem invEulerFactor_ht_ne_zero_of_re_gt {n : ℕ} (q : ℝ) (hq : 1 < q) {α : Fin n → ℂ}
    (hα : IsRamanujanTempered α) {s : ℂ} (hs : ((n : ℝ) - 1) / 2 < s.re) :
    invEulerFactor (htFrobeniusEigenvalues q α) q s ≠ 0 := by
  rw [invEulerFactor_htFrobeniusEigenvalues q (lt_trans zero_lt_one hq) α s]
  refine invEulerFactor_ne_zero_of_tempered q hq hα ?_
  have hre : (s - ((n : ℂ) - 1) / 2).re = s.re - ((n : ℝ) - 1) / 2 := by simp [sub_div]
  linarith

/-! ### Concrete Unconditional Producers and Sharpness Counterexamples -/

/-- Concrete $\mathrm{GL}_2$ unramified Satake datum $(1, -1) \in (\mathbb{C}^\times)^2$. -/
def unitaryGL2Satake : UnramifiedSatakeRoot 2 where
  α := ![1, -1]
  ne_zero i := by
    fin_cases i
    · norm_num
    · norm_num

/-- Definitional unfolding of `unitaryGL2Satake`. -/
theorem unitaryGL2Satake_def : unitaryGL2Satake = ⟨![1, -1], unitaryGL2Satake.ne_zero⟩ := rfl

/-- `unitaryGL2Satake` is Ramanujan-tempered ($\|\alpha_i\| = 1$). -/
theorem isRamanujanTempered_unitaryGL2Satake : IsRamanujanTempered unitaryGL2Satake.α := fun i ↦ by
  fin_cases i
  · simp [unitaryGL2Satake]
  · simp [unitaryGL2Satake]

/-- Spherical Hecke polynomial of `unitaryGL2Satake` is $1 - X^2$. -/
theorem satakePoly_unitaryGL2Satake : satakePoly unitaryGL2Satake.α = 1 - Polynomial.X ^ 2 := by
  rw [satakePoly_def, Fin.prod_univ_two]
  simp only [unitaryGL2Satake, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg]
  ring

/-- At $q = 2$, the Harris--Taylor eigenvalues of `unitaryGL2Satake` are Weil-pure of weight $1$. -/
theorem isWeilPureOfWeight_unitaryGL2_at_two :
    IsWeilPureOfWeight 2 1 (htFrobeniusEigenvalues 2 unitaryGL2Satake.α) := by
  have hiff := isWeilPureOfWeight_htFrobeniusEigenvalues_iff 2 (by norm_num) unitaryGL2Satake.α
  have hw : (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
  exact hw ▸ hiff.mpr isRamanujanTempered_unitaryGL2Satake

/-- Non-identity Weyl equivalence witness on $\mathrm{GL}_2$: $(1, -1)$ vs $(-1, 1)$. -/
theorem isWeylEquivalent_unitaryGL2_swap :
    IsWeylEquivalent (permuteSatake (Equiv.swap 0 1) unitaryGL2Satake).α unitaryGL2Satake.α ∧
      (permuteSatake (Equiv.swap 0 1) unitaryGL2Satake).α ≠ unitaryGL2Satake.α := by
  refine ⟨⟨Equiv.swap 0 1, funext fun i ↦ by simp⟩, fun h ↦ ?_⟩
  have h0 := congr_fun h 0
  norm_num [unitaryGL2Satake, permuteSatake] at h0

/-- Primitive complex cube root of unity $\omega = (-1 + i \sqrt{3})/2$. -/
noncomputable def cubeRootOmega : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Definitional unfolding of `cubeRootOmega`. -/
theorem cubeRootOmega_def : cubeRootOmega = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := rfl

/-- Algebraic relation $\omega^3 = 1$ for `cubeRootOmega`. -/
theorem cubeRootOmega_pow_three : cubeRootOmega ^ 3 = 1 := by
  rw [cubeRootOmega_def]
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 3 =
        (-1 + 3 * Complex.I * (Real.sqrt 3 : ℂ) - 3 * Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 +
          Complex.I * Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 * (Real.sqrt 3 : ℂ)) / 8 := by ring
    _ = 1 := by
      rw [Complex.I_sq, hsq3]
      ring

/-- `cubeRootOmega` lies on the complex unit circle $\|\omega\| = 1$. -/
theorem norm_cubeRootOmega : ‖cubeRootOmega‖ = 1 := by
  have hp : ‖cubeRootOmega‖ ^ 3 = 1 := by rw [← norm_pow, cubeRootOmega_pow_three, norm_one]
  nlinarith [norm_nonneg cubeRootOmega, sq_nonneg (‖cubeRootOmega‖ - 1)]

/-- Concrete $\mathrm{GL}_3$ cyclotomic unramified Satake datum $(1, \omega, \omega^2)$. -/
noncomputable def cyclotomicGL3Satake : UnramifiedSatakeRoot 3 where
  α := ![1, cubeRootOmega, cubeRootOmega ^ 2]
  ne_zero i := by
    have hω : cubeRootOmega ≠ 0 := fun hz ↦ by
      have hn := norm_cubeRootOmega
      rw [hz, norm_zero] at hn
      norm_num at hn
    fin_cases i
    · norm_num
    · exact hω
    · exact pow_ne_zero 2 hω

/-- Definitional unfolding of `cyclotomicGL3Satake`. -/
theorem cyclotomicGL3Satake_def :
    cyclotomicGL3Satake =
      ⟨![1, cubeRootOmega, cubeRootOmega ^ 2], cyclotomicGL3Satake.ne_zero⟩ := rfl

/-- `cyclotomicGL3Satake` is Ramanujan-tempered ($\|\alpha_i\| = 1$). -/
theorem isRamanujanTempered_cyclotomicGL3Satake :
    IsRamanujanTempered cyclotomicGL3Satake.α := fun i ↦ by
  fin_cases i
  · simp [cyclotomicGL3Satake]
  · simpa [cyclotomicGL3Satake] using norm_cubeRootOmega
  · simp [cyclotomicGL3Satake, norm_pow, norm_cubeRootOmega]

/-- Spherical Hecke polynomial of `cyclotomicGL3Satake` is $1 - X^3$. -/
theorem satakePoly_cyclotomicGL3Satake :
    satakePoly cyclotomicGL3Satake.α = 1 - Polynomial.X ^ 3 := by
  have hsum : 1 + cubeRootOmega + cubeRootOmega ^ 2 = 0 := by
    rw [cubeRootOmega_def]
    have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    calc
      1 + (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 +
          ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2 =
        (3 + Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
      _ = 0 := by
        rw [Complex.I_sq, hsq3]
        ring
  rw [satakePoly_def, Fin.prod_univ_three]
  simp only [cyclotomicGL3Satake, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, one_mul]
  calc
    (1 - Polynomial.X) * (1 - Polynomial.C cubeRootOmega * Polynomial.X) *
        (1 - Polynomial.C (cubeRootOmega ^ 2) * Polynomial.X) =
      1 - (Polynomial.C 1 + Polynomial.C cubeRootOmega + Polynomial.C (cubeRootOmega ^ 2)) *
          Polynomial.X + Polynomial.C cubeRootOmega *
          (Polynomial.C 1 + Polynomial.C cubeRootOmega + Polynomial.C (cubeRootOmega ^ 2)) *
          Polynomial.X ^ 2 - Polynomial.C (cubeRootOmega ^ 3) * Polynomial.X ^ 3 := by
      simp only [map_one, map_pow]
      ring
    _ = 1 - Polynomial.X ^ 3 := by
      rw [← map_add, ← map_add, hsum, cubeRootOmega_pow_three, map_zero, map_one]
      ring

/-- At $q = 3$, the Harris--Taylor eigenvalues of `cyclotomicGL3Satake` are pure of weight $2$. -/
theorem isWeilPureOfWeight_cyclotomicGL3_at_three :
    IsWeilPureOfWeight 3 2 (htFrobeniusEigenvalues 3 cyclotomicGL3Satake.α) := by
  have hiff := isWeilPureOfWeight_htFrobeniusEigenvalues_iff 3 (by norm_num) cyclotomicGL3Satake.α
  have hw : (((3 : ℕ) : ℝ) - 1) = 2 := by norm_num
  exact hw ▸ hiff.mpr isRamanujanTempered_cyclotomicGL3Satake

/-- Non-identity cyclic Weyl equivalence witness on $\mathrm{GL}_3$. -/
theorem isWeylEquivalent_cyclotomicGL3_cycle :
    IsWeylEquivalent cyclotomicGL3Satake.α ![cubeRootOmega, cubeRootOmega ^ 2, 1] ∧
      cyclotomicGL3Satake.α ≠ ![cubeRootOmega, cubeRootOmega ^ 2, 1] := by
  refine ⟨⟨Equiv.swap 0 2 * Equiv.swap 0 1, ?_⟩, fun h ↦ ?_⟩
  · ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  · have hre : (1 : ℂ).re = cubeRootOmega.re :=
      congr_arg Complex.re (by simpa [cyclotomicGL3Satake] using congr_fun h 0)
    simp only [Complex.one_re, cubeRootOmega, Complex.div_ofNat_re, Complex.add_re,
      Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero] at hre
    norm_num at hre

/-- Trivial rank-$n$ Satake tuple $(1, \dots, 1) \in (\mathbb{C}^\times)^n$. -/
def trivialSatakeData (n : ℕ) : UnramifiedSatakeRoot n := ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero⟩

/-- Definitional unfolding of `trivialSatakeData`. -/
theorem trivialSatakeData_def (n : ℕ) :
    trivialSatakeData n = ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero⟩ := rfl

/-- `trivialSatakeData n` is Ramanujan-tempered for every rank $n$. -/
theorem isRamanujanTempered_trivialSatakeData (n : ℕ) :
    IsRamanujanTempered (trivialSatakeData n).α := fun _ ↦ by simp [trivialSatakeData]

/-- For $n \ge 2$ and $q > 1$, every coordinate of a Ramanujan-tempered tuple $\alpha$ has norm
$1 \ne q^{(n-1)/2}$, violating weight-$(n-1)$ Weil purity. -/
theorem untwisted_norm_ne_htShiftFactor {n : ℕ} (q : ℝ) (hq : 1 < q) (hn : 2 ≤ n)
    {α : Fin n → ℂ} (hα : IsRamanujanTempered α) (i : Fin n) :
    ‖α i‖ ≠ htShiftFactor q n := by
  rw [hα i, htShiftFactor_def]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact ne_of_lt (Real.one_lt_rpow hq (by linarith))

/-- For $n \ge 2$ and $q > 1$, no Ramanujan-tempered Satake tuple $\alpha$ is Weil-pure of weight
$n - 1$ without the Harris--Taylor twist. -/
theorem not_isWeilPureOfWeight_untwisted {n : ℕ} (q : ℝ) (hq : 1 < q) (hn : 2 ≤ n)
    {α : Fin n → ℂ} (hα : IsRamanujanTempered α) : ¬ IsWeilPureOfWeight q ((n : ℝ) - 1) α :=
  fun hpure ↦ untwisted_norm_ne_htShiftFactor q hq hn hα ⟨0, by omega⟩ (hpure ⟨0, by omega⟩)

/-- At $s = (n - 1)/2$ ($n \ge 2$, $q > 1$), any Ramanujan-tempered tuple $\alpha$ admitting
eigenvalue $1$ has nonzero untwisted inverse Euler factor while the twisted factor vanishes. -/
theorem untwisted_invEulerFactor_ne_ht_at_critical {n : ℕ} (q : ℝ) (hq : 1 < q) (hn : 2 ≤ n)
    {α : Fin n → ℂ} (hα : IsRamanujanTempered α) (h1 : ∃ i : Fin n, α i = 1) :
    invEulerFactor α q (((n : ℂ) - 1) / 2) ≠
      invEulerFactor (htFrobeniusEigenvalues q α) q (((n : ℂ) - 1) / 2) := by
  have hre : 0 < ((((n : ℂ) - 1) / 2 : ℂ)).re := by
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hcalc : ((((n : ℂ) - 1) / 2 : ℂ)).re = ((n : ℝ) - 1) / 2 := by simp [sub_div]
    linarith
  have htwisted_zero :
      invEulerFactor (htFrobeniusEigenvalues q α) q (((n : ℂ) - 1) / 2) = 0 := by
    rw [invEulerFactor_htFrobeniusEigenvalues q (lt_trans zero_lt_one hq) α (((n : ℂ) - 1) / 2),
      sub_self, invEulerFactor_def]
    rcases h1 with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  exact htwisted_zero ▸ invEulerFactor_ne_zero_of_tempered q hq hα hre

/-- Combined sharpness counterexample on `trivialSatakeData n` for all $n \ge 2$ and $q > 1$. -/
theorem untwisted_counterexample_on_trivialSatake {n : ℕ} (q : ℝ) (hq : 1 < q) (hn : 2 ≤ n) :
    IsRamanujanTempered (trivialSatakeData n).α ∧
      (∀ i : Fin n,
        ‖(trivialSatakeData n).α i‖ = 1 ∧ ‖(trivialSatakeData n).α i‖ ≠ htShiftFactor q n) ∧
      invEulerFactor (trivialSatakeData n).α q (((n : ℂ) - 1) / 2) ≠
        invEulerFactor (htFrobeniusEigenvalues q (trivialSatakeData n).α) q (((n : ℂ) - 1) / 2) :=
  let htemp := isRamanujanTempered_trivialSatakeData n
  ⟨htemp, fun i ↦ ⟨htemp i, untwisted_norm_ne_htShiftFactor q hq hn htemp i⟩,
    untwisted_invEulerFactor_ne_ht_at_critical q hq hn htemp ⟨⟨0, by omega⟩, rfl⟩⟩

/-- Global Euler-factor sharpness: for $n \ge 2$, $q > 1$, and any invertible Satake datum
`S : UnramifiedSatakeRoot n`, the untwisted inverse Euler-factor function disagrees with that of
`htReciprocityTwist q n _ S`. -/
theorem untwisted_invEulerFactor_fn_ne_ht {n : ℕ} (q : ℝ) (hq : 1 < q) (hn : 2 ≤ n)
    (S : UnramifiedSatakeRoot n) :
    (fun s : ℂ ↦ invEulerFactor S.α q s) ≠
      (fun s : ℂ ↦ invEulerFactor (htReciprocityTwist q n (lt_trans zero_lt_one hq) S).α q s) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hpne : satakePoly S.α ≠ satakePoly (htReciprocityTwist q n hqpos S).α := by
    intro hpeq
    have hcoeff := congr_arg (fun p : ℂ[X] ↦ p.coeff n) hpeq
    rw [coeff_top_satakePoly, coeff_top_satakePoly, htReciprocityTwist_α,
      centralParam_htFrobeniusEigenvalues q (le_of_lt hqpos) S.α] at hcoeff
    have hc := mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)) hcoeff
    have hscale : (((q ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℝ) : ℂ)) = 1 :=
      mul_right_cancel₀ (centralParam_ne_zero S) (by simpa using hc.symm)
    have hreal : q ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) = 1 := Complex.ofReal_injective hscale
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hexp : 0 < (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith
    linarith [Real.one_lt_rpow hq hexp]
  intro hfn
  apply hpne
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun m : ℕ ↦ ((q ^ m : ℝ) : ℂ)) := fun m₁ m₂ hm ↦
    StrictMono.injective (pow_right_strictMono₀ hq) (Complex.ofReal_injective hm)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro z ⟨m, rfl⟩
  have hm := congr_fun hfn (-(m : ℂ))
  rw [invEulerFactor_eq_eval_satakePoly, invEulerFactor_eq_eval_satakePoly, neg_neg,
    Complex.cpow_natCast, ← Complex.ofReal_pow] at hm
  exact hm

end GaloisRepresentations.SplitPlaceCompatibility.SatakeReciprocity
