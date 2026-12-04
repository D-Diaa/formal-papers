module

public import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.SupportedSubcode
public import Mathlib.FieldTheory.Finite.Extension
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Extension Weight Distributions and Extended Weight Enumerators

This module develops degree-invariant extension weight distributions and Jurrius and Pellikaan's
three-variable extended weight enumerator $W_{\mathcal{C}}(X, Y, U) \in \mathbb{Z}[X, Y, U]$ on top
of the supported-subcode and extension-code theory in
`PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.SupportedSubcode`:

1. **Canonical degree-$m$ extension codes and extension weight distributions**:
   - `InformationTheory.instFactPrimeRingChar`: scoped `Fact (ringChar F).Prime` instance for finite
     fields `F`.
   - `TauCeti.LinearCode.fieldExtensionCode` and `TauCeti.LinearCode.extensionWeightDistribution`:
     canonical degree-$m$ extension code over `FiniteField.Extension F (ringChar F) m`, extension
     weight distribution $A_w^{(m)}(\mathcal{C})$ for all $m \in \mathbb{N}$, invariance across all
     degree-$m$ extensions (`TauCeti.LinearCode.weightDistribution_extensionCode_eq`), and
     row-codeword matrix column-support count
     (`TauCeti.LinearCode.extensionWeightDistribution_eq_natCard_rowCodewordSubmodule`).
2. **Extended weight enumerator and Jurrius--Pellikaan specialization**:
   - `TauCeti.LinearCode.supportWeightPoly`, `TauCeti.LinearCode.supportShellPoly`, and
     `TauCeti.LinearCode.extendedWeightEnumerator`: the univariate support polynomials $B_J(U)$,
     $B_t(U) \in \mathbb{Z}[U]$ and three-variable extended weight enumerator
     $W_{\mathcal{C}}(X, Y, U) \in \mathbb{Z}[X, Y, U]$, together with evaluations at $U = 1$,
     $X = Y = 1$, and closed forms on `⊥` and `⊤`.
   - `TauCeti.LinearCode.aeval_card_extendedWeightEnumerator` and
     `TauCeti.LinearCode.aeval_pow_card_extendedWeightEnumerator`: the Jurrius--Pellikaan
     extension-specialization identities specializing $U \mapsto |E|$ and $U \mapsto q^m$.

## Main declarations

* `InformationTheory.instFactPrimeRingChar`, `TauCeti.LinearCode.fieldExtensionCode`,
  `TauCeti.LinearCode.extensionWeightDistribution`,
  `TauCeti.LinearCode.extensionWeightDistribution_def`,
  `TauCeti.LinearCode.extensionWeightDistribution_zero`,
  `TauCeti.LinearCode.extensionWeightDistribution_of_ne_zero`,
  `TauCeti.LinearCode.weightDistribution_extensionCode_eq`,
  `TauCeti.LinearCode.extensionWeightDistribution_eq_natCard_rowCodewordSubmodule`.
* `TauCeti.LinearCode.supportWeightPoly`, `TauCeti.LinearCode.supportShellPoly`,
  `TauCeti.LinearCode.extendedWeightEnumerator`,
  `TauCeti.LinearCode.aeval_one_right_extendedWeightEnumerator`,
  `TauCeti.LinearCode.aeval_one_one_extendedWeightEnumerator`,
  `TauCeti.LinearCode.extendedWeightEnumerator_bot`,
  `TauCeti.LinearCode.extendedWeightEnumerator_top`,
  `TauCeti.LinearCode.aeval_card_extendedWeightEnumerator`,
  `TauCeti.LinearCode.aeval_pow_card_extendedWeightEnumerator`.

## Verification status

All declarations in this module are proved without `sorry` under standard Lean axioms.
-/

public section

open Finset MvPolynomial Submodule
open scoped BigOperators

/-! ### 1. Canonical degree-`m` finite-field extension code and weight distribution -/

namespace InformationTheory

/-- For any finite field `F`, its characteristic `ringChar F` is prime (`Fact` instance). -/
scoped instance instFactPrimeRingChar (F : Type*) [Field F] [Finite F] :
    Fact (ringChar F).Prime :=
  ⟨CharP.char_is_prime F _⟩

end InformationTheory

namespace TauCeti.LinearCode

open TauCeti InformationTheory

section FieldExtensionCode

variable {F ι : Type*} [Field F] [Fintype F]

/-- The canonical degree-`m` finite-field extension code of `C : LinearCode F ι` over
`FiniteField.Extension F (ringChar F) m` (`m ≥ 1`). -/
noncomputable def fieldExtensionCode (C : LinearCode F ι) (m : ℕ) [NeZero m] :
    LinearCode (FiniteField.Extension F (ringChar F) m) ι :=
  C.extensionCode (FiniteField.Extension F (ringChar F) m)

/-- Definitional formula for `TauCeti.LinearCode.fieldExtensionCode`. -/
theorem fieldExtensionCode_def (C : LinearCode F ι) (m : ℕ) [NeZero m] :
    C.fieldExtensionCode m = C.extensionCode (FiniteField.Extension F (ringChar F) m) := (rfl)

end FieldExtensionCode

section ExtensionWeightDistribution

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

private lemma weightDistribution_congr_decidable {α : Type*} [Zero α]
    (d₁ d₂ : DecidableEq α) (S : Set (ι → α)) (w : ℕ) :
    (let _ : DecidableEq α := d₁; S.weightDistribution w) =
      (let _ : DecidableEq α := d₂; S.weightDistribution w) := by
  dsimp only
  rw [let _ : DecidableEq α := d₁; Set.weightDistribution_def S w,
    let _ : DecidableEq α := d₂; Set.weightDistribution_def S w]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ and_congr_right' ?_)
  have hnorm : (let _ : DecidableEq α := d₁; hammingNorm x) =
      (let _ : DecidableEq α := d₂; hammingNorm x) := by
    dsimp only; simp only [hammingNorm]
  rw [hnorm]

/-- The degree-`m` extension weight distribution $A_w^{(m)}(\mathcal{C})$ of `C : LinearCode F ι`
for all `m, w : ℕ`: at `m = 0` it is the weight distribution of the zero code `⊥`, and for `m ≠ 0`
it is the weight distribution of `C.fieldExtensionCode m`. -/
noncomputable def extensionWeightDistribution (C : LinearCode F ι) (m w : ℕ) : ℕ :=
  if hm : m = 0 then
    let _ : DecidableEq F := Classical.decEq F
    ((⊥ : LinearCode F ι) : Set (ι → F)).weightDistribution w
  else
    let _ : NeZero m := ⟨hm⟩
    let _ : DecidableEq (FiniteField.Extension F (ringChar F) m) :=
      Classical.decEq (FiniteField.Extension F (ringChar F) m)
    (C.fieldExtensionCode m :
      Set (ι → FiniteField.Extension F (ringChar F) m)).weightDistribution w

/-- Definitional formula for `TauCeti.LinearCode.extensionWeightDistribution`. -/
theorem extensionWeightDistribution_def (C : LinearCode F ι) (m w : ℕ) :
    C.extensionWeightDistribution m w =
      if hm : m = 0 then
        let _ : DecidableEq F := Classical.decEq F
        ((⊥ : LinearCode F ι) : Set (ι → F)).weightDistribution w
      else
        let _ : NeZero m := ⟨hm⟩
        let _ : DecidableEq (FiniteField.Extension F (ringChar F) m) :=
          Classical.decEq (FiniteField.Extension F (ringChar F) m)
        (C.fieldExtensionCode m :
          Set (ι → FiniteField.Extension F (ringChar F) m)).weightDistribution w := (rfl)

/-- At `m = 0`, `C.extensionWeightDistribution 0 w` equals `1` if `w = 0` and `0` otherwise. -/
@[simp, grind =]
theorem extensionWeightDistribution_zero (C : LinearCode F ι) (w : ℕ) :
    C.extensionWeightDistribution 0 w = if w = 0 then 1 else 0 := by
  rw [extensionWeightDistribution_def, dite_eq_left_of_eq_true (eq_true rfl)]
  dsimp only
  let _ : DecidableEq F := Classical.decEq F
  have hfin : ((⊥ : LinearCode F ι) : Set (ι → F)).Finite := Set.toFinite _
  rw [weightDistribution_eq_of_constant_weight (d := 0) hfin (Submodule.zero_mem ⊥)
    (fun x hx hx0 ↦ absurd ((Submodule.mem_bot (R := F)).mp hx) hx0)]
  split_ifs <;> rfl

/-- For `m ≠ 0` (`[NeZero m]`), `C.extensionWeightDistribution m w` equals the weight distribution
of `C.fieldExtensionCode m`. -/
theorem extensionWeightDistribution_of_ne_zero (C : LinearCode F ι) (m : ℕ) [NeZero m]
    [inst : DecidableEq (FiniteField.Extension F (ringChar F) m)] (w : ℕ) :
    C.extensionWeightDistribution m w =
      (C.fieldExtensionCode m :
        Set (ι → FiniteField.Extension F (ringChar F) m)).weightDistribution w := by
  rw [extensionWeightDistribution_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne m))]
  exact weightDistribution_congr_decidable (Classical.decEq _) inst _ w

omit [Fintype F] [Fintype ι] in
private lemma image_algEquiv_extensionCode_subset {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] (τ : K₁ ≃ₐ[F] K₂) (C : LinearCode F ι) :
    (fun (y : ι → K₁) i ↦ τ (y i)) '' (C.extensionCode K₁ : Set (ι → K₁)) ⊆
      (C.extensionCode K₂ : Set (ι → K₂)) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, extensionCode_def] at hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x, hxC, rfl⟩
    change (fun i ↦ τ (algebraMap F K₁ (x i))) ∈ C.extensionCode K₂
    have hEq : (fun i ↦ τ (algebraMap F K₁ (x i))) = fun i ↦ algebraMap F K₂ (x i) :=
      funext fun i ↦ τ.commutes (x i)
    rw [hEq]; exact algebraMap_comp_mem_extensionCode K₂ hxC
  · change (fun _ : ι ↦ τ 0) ∈ C.extensionCode K₂
    have hEq : (fun _ : ι ↦ τ 0) = 0 := by ext i; simp
    rw [hEq]; exact (C.extensionCode K₂).zero_mem
  · intro y₁ y₂ _ _ ih₁ ih₂
    change (fun i ↦ τ ((y₁ + y₂) i)) ∈ C.extensionCode K₂
    have hEq : (fun i ↦ τ ((y₁ + y₂) i)) = (fun i ↦ τ (y₁ i)) + fun i ↦ τ (y₂ i) := by ext i; simp
    rw [hEq]; exact (C.extensionCode K₂).add_mem ih₁ ih₂
  · intro c z _ ih
    change (fun i ↦ τ ((c • z) i)) ∈ C.extensionCode K₂
    have hEq : (fun i ↦ τ ((c • z) i)) = τ c • fun i ↦ τ (z i) := by ext i; simp
    rw [hEq]; exact (C.extensionCode K₂).smul_mem (τ c) ih

omit [Fintype F] [Fintype ι] in
private lemma map_algEquiv_extensionCode {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] (σ : E₁ ≃ₐ[F] E₂) (C : LinearCode F ι) :
    (fun (y : ι → E₁) i ↦ σ (y i)) '' (C.extensionCode E₁ : Set (ι → E₁)) =
      (C.extensionCode E₂ : Set (ι → E₂)) := by
  refine Set.Subset.antisymm (image_algEquiv_extensionCode_subset σ C) fun z hz ↦ ?_
  exact ⟨fun i ↦ σ.symm (z i), image_algEquiv_extensionCode_subset σ.symm C ⟨z, hz, rfl⟩,
    funext fun i ↦ σ.apply_symm_apply (z i)⟩

/-- **Extension-Field Degree Invariance**: for any finite field extension $E / F$ of degree
`Module.finrank F E = m`, the weight distribution of `C.extensionCode E` equals
`C.extensionWeightDistribution m`. -/
theorem weightDistribution_extensionCode_eq {E : Type*} [Field E] [Finite E] [DecidableEq E]
    [Algebra F E] (C : LinearCode F ι) {m : ℕ} (hm : Module.finrank F E = m) (w : ℕ) :
    (C.extensionCode E : Set (ι → E)).weightDistribution w =
      C.extensionWeightDistribution m w := by
  classical
  cases nonempty_fintype E
  have hm_pos : 0 < m := hm ▸ Module.finrank_pos (R := F) (M := E)
  let _ : NeZero m := ⟨hm_pos.ne'⟩
  let σ : E ≃ₐ[F] FiniteField.Extension F (ringChar F) m :=
    FiniteField.algEquivExtension F (ringChar F) m E hm
  let Φ : (ι → E) ≃ (ι → FiniteField.Extension F (ringChar F) m) :=
    Equiv.piCongrRight fun _ ↦ σ.toEquiv
  have hwt : ∀ x : ι → E, hammingNorm (Φ x) = hammingNorm x := fun x ↦ by
    simp only [hammingNorm, Φ, Equiv.piCongrRight_apply]; congr 1; ext i; simp
  rw [extensionWeightDistribution_of_ne_zero C m w, fieldExtensionCode_def,
    ← map_algEquiv_extensionCode σ C]
  exact (weightDistribution_image (C.extensionCode E : Set (ι → E)) Φ hwt w).symm

/-- **Matrix-Space Formula for `extensionWeightDistribution`**: for all `m, w : ℕ` (including
`m = 0`), `C.extensionWeightDistribution m w` equals the number of `m × ι` row-codeword matrices
over `F` having exactly `w` nonzero columns. -/
theorem extensionWeightDistribution_eq_natCard_rowCodewordSubmodule [DecidableEq F]
    (C : LinearCode F ι) (m w : ℕ) :
    C.extensionWeightDistribution m w =
      Nat.card {M : C.rowCodewordSubmodule (Fin m) //
        #{i : ι | ∃ r : Fin m, M.1 r i ≠ 0} = w} := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [extensionWeightDistribution_zero]
    have hzero : ∀ M : C.rowCodewordSubmodule (Fin 0),
        #{i : ι | ∃ r : Fin 0, M.1 r i ≠ 0} = 0 := fun _ ↦ by simp
    have _ : Unique (C.rowCodewordSubmodule (Fin 0)) :=
      { default := 0, uniq := fun M ↦ by ext r; exact r.elim0 }
    split_ifs with hw
    · subst hw; symm; rw [Nat.card_eq_one_iff_exists]
      exact ⟨⟨0, hzero 0⟩, fun x ↦ Subtype.ext (Subsingleton.elim x.1 0)⟩
    · symm; rw [Nat.card_eq_zero]
      exact .inl ⟨fun x ↦ hw (hzero x.1 ▸ x.2).symm⟩
  · classical
    let _ : NeZero m := ⟨hm⟩
    let E := FiniteField.Extension F (ringChar F) m
    have hdim : Module.finrank F E = m := FiniteField.finrank_extension F (ringChar F) m
    let b : Module.Basis (Fin m) F E := (Module.finBasis F E).reindex (finCongr hdim)
    rw [extensionWeightDistribution_of_ne_zero C m w, Set.weightDistribution_def]
    let eSub : {x : ι → E // x ∈ C.fieldExtensionCode m ∧ hammingNorm x = w} ≃
        {y : C.extensionCode E // hammingNorm y.1 = w} :=
      { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine (Nat.card_congr eSub).trans (Nat.card_congr ?_)
    refine Equiv.subtypeEquiv (C.extensionCodeMatrixEquiv b).toEquiv fun y ↦ ?_
    have hcol : ∀ i : ι, y.1 i ≠ 0 ↔
        ∃ r : Fin m, (C.extensionCodeMatrixEquiv b y).1 r i ≠ 0 := fun i ↦ by
      rw [Ne, apply_eq_zero_iff_extensionCodeMatrixEquiv b y i, not_forall]
    have hcard : hammingNorm y.1 =
        #{i : ι | ∃ r : Fin m, (C.extensionCodeMatrixEquiv b y).1 r i ≠ 0} := by
      simp only [hammingNorm]; congr 1; ext i; simpa using hcol i
    rw [hcard]; rfl

end ExtensionWeightDistribution

/-! ### 2. The extended weight enumerator and Jurrius--Pellikaan specialization -/

section SupportWeightPoly

variable {F ι : Type*} [Field F]

/-- The univariate support weight polynomial
$B_J(U) = U^{\dim_F (\mathrm{shorten}\,\mathcal{C}\,J^{\mathsf{c}})} - 1 \in \mathbb{Z}[U]$ for a
coordinate subset `J : Finset ι`. -/
noncomputable def supportWeightPoly (C : LinearCode F ι) (J : Finset ι) : Polynomial ℤ :=
  Polynomial.X ^ Module.finrank F (TauCeti.shorten C (J : Set ι)ᶜ) - 1

/-- Definitional formula for `TauCeti.LinearCode.supportWeightPoly`. -/
theorem supportWeightPoly_def (C : LinearCode F ι) (J : Finset ι) :
    C.supportWeightPoly J =
      Polynomial.X ^ Module.finrank F (TauCeti.shorten C (J : Set ι)ᶜ) - 1 := (rfl)

end SupportWeightPoly

section ExtendedWeightEnumerator

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The $t$-th univariate support shell polynomial
$B_t(U) = \sum_{J \in \binom{\iota}{t}} B_J(U) \in \mathbb{Z}[U]$. -/
noncomputable def supportShellPoly (C : LinearCode F ι) (t : ℕ) : Polynomial ℤ :=
  ∑ J ∈ (Finset.univ : Finset ι).powersetCard t, C.supportWeightPoly J

/-- Definitional formula for `TauCeti.LinearCode.supportShellPoly`. -/
theorem supportShellPoly_def (C : LinearCode F ι) (t : ℕ) :
    C.supportShellPoly t =
      ∑ J ∈ (Finset.univ : Finset ι).powersetCard t, C.supportWeightPoly J := (rfl)

/-- **Jurrius--Pellikaan Extended Weight Enumerator**
$W_{\mathcal{C}}(X, Y, U) \in \mathbb{Z}[X, Y, U]$, represented in `MvPolynomial (Fin 3) ℤ` with
`X 0` $= X$, `X 1` $= Y$, and `X 2` $= U$:
$$W_{\mathcal{C}}(X, Y, U) = X^n + \sum_{t=0}^n B_t(U) (X - Y)^t Y^{n - t}.$$ -/
noncomputable def extendedWeightEnumerator (C : LinearCode F ι) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X 0 ^ Fintype.card ι +
    ∑ t ∈ Finset.range (Fintype.card ι + 1),
      Polynomial.aeval (MvPolynomial.X 2) (C.supportShellPoly t) *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ t *
        MvPolynomial.X 1 ^ (Fintype.card ι - t)

/-- Definitional formula for `TauCeti.LinearCode.extendedWeightEnumerator`. -/
theorem extendedWeightEnumerator_def (C : LinearCode F ι) :
    C.extendedWeightEnumerator =
      MvPolynomial.X 0 ^ Fintype.card ι +
        ∑ t ∈ Finset.range (Fintype.card ι + 1),
          Polynomial.aeval (MvPolynomial.X 2) (C.supportShellPoly t) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ t *
            MvPolynomial.X 1 ^ (Fintype.card ι - t) := (rfl)

private lemma aeval_comp_poly_X2 {R : Type*} [CommSemiring R] [Algebra ℤ R] (x y u : R)
    (P : Polynomial ℤ) :
    MvPolynomial.aeval ![x, y, u]
      (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) P) =
      Polynomial.aeval u P := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y, u])
    (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) P
  simpa using h.symm

/-- Evaluating `X 2` ($U$) at `1` in `C.extendedWeightEnumerator` collapses to `X 0 ^ |ι|`. -/
@[simp]
theorem aeval_one_right_extendedWeightEnumerator {R : Type*} [CommRing R] (x y : R)
    (C : LinearCode F ι) :
    MvPolynomial.aeval ![x, y, 1] C.extendedWeightEnumerator = x ^ Fintype.card ι := by
  rw [extendedWeightEnumerator_def, map_add, map_pow, map_sum, aeval_X, Matrix.cons_val_zero]
  have hzero : ∑ t ∈ Finset.range (Fintype.card ι + 1),
      MvPolynomial.aeval ![x, y, (1 : R)]
        (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) (C.supportShellPoly t) *
          (MvPolynomial.X 0 - MvPolynomial.X 1) ^ t *
          MvPolynomial.X 1 ^ (Fintype.card ι - t)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [map_mul, map_mul, aeval_comp_poly_X2, supportShellPoly_def, map_sum]
    have h0 : ∑ J ∈ (Finset.univ : Finset ι).powersetCard t,
        Polynomial.aeval (1 : R) (C.supportWeightPoly J) = 0 :=
      Finset.sum_eq_zero fun J _ ↦ by
        rw [supportWeightPoly_def, map_sub, map_pow, Polynomial.aeval_X, map_one, one_pow, sub_self]
    rw [h0, zero_mul, zero_mul]
  rw [hzero, add_zero]

/-- Evaluating `X 0 = X 1 = 1` in `C.extendedWeightEnumerator` yields `u ^ (dim C)`. -/
@[simp]
theorem aeval_one_one_extendedWeightEnumerator {R : Type*} [CommRing R] (u : R)
    (C : LinearCode F ι) :
    MvPolynomial.aeval ![1, 1, u] C.extendedWeightEnumerator = u ^ Module.finrank F C := by
  rw [extendedWeightEnumerator_def, map_add, map_pow, map_sum, aeval_X, Matrix.cons_val_zero,
    one_pow, Finset.sum_eq_single 0]
  · simp only [map_mul, map_pow, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      aeval_comp_poly_X2, pow_zero, one_pow, mul_one, supportShellPoly_def,
      Finset.powersetCard_zero, Finset.sum_singleton, supportWeightPoly_def]
    have hdim : Module.finrank F (TauCeti.shorten C ((∅ : Finset ι) : Set ι)ᶜ) =
        Module.finrank F C := by
      rw [Finset.coe_empty, Set.compl_empty, ← finrank_supportedSubcode_eq_finrank_shorten,
        supportedSubcode_univ]
    rw [hdim, Polynomial.aeval_X, map_one]
    ring
  · intro t _ ht0
    simp only [map_mul, map_pow, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, zero_pow ht0, mul_zero, zero_mul]
  · simp

/-- The extended weight enumerator of the zero code `⊥` is `X 0 ^ |ι|`. -/
@[simp]
theorem extendedWeightEnumerator_bot :
    (⊥ : LinearCode F ι).extendedWeightEnumerator = MvPolynomial.X 0 ^ Fintype.card ι := by
  have hdim : ∀ J : Finset ι,
      Module.finrank F (TauCeti.shorten (⊥ : LinearCode F ι) (J : Set ι)ᶜ) = 0 := fun J ↦ by
    rw [shorten_bot, finrank_bot]
  simp [extendedWeightEnumerator_def, supportShellPoly_def, supportWeightPoly_def, hdim]

/-- The extended weight enumerator of the full ambient word space `⊤` is
`(X 0 + (X 2 - 1) * X 1) ^ |ι|`. -/
@[simp]
theorem extendedWeightEnumerator_top :
    (⊤ : LinearCode F ι).extendedWeightEnumerator =
      (MvPolynomial.X 0 + (MvPolynomial.X 2 - 1) * MvPolynomial.X 1) ^ Fintype.card ι := by
  rw [extendedWeightEnumerator_def]
  have hshell : ∀ t ∈ Finset.range (Fintype.card ι + 1),
      Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)
          ((⊤ : LinearCode F ι).supportShellPoly t) =
        ((Fintype.card ι).choose t : MvPolynomial (Fin 3) ℤ) *
          (MvPolynomial.X 2 ^ (Fintype.card ι - t) - 1) := by
    intro t _
    rw [supportShellPoly_def, map_sum]
    have hterm : ∀ J ∈ (Finset.univ : Finset ι).powersetCard t,
        Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)
            ((⊤ : LinearCode F ι).supportWeightPoly J) =
          MvPolynomial.X 2 ^ (Fintype.card ι - t) - 1 := by
      intro J hJ
      have hJcard : J.card = t := (Finset.mem_powersetCard.mp hJ).2
      have hdim : Module.finrank F (TauCeti.shorten (⊤ : LinearCode F ι) (J : Set ι)ᶜ) =
          Fintype.card ι - t := by
        classical
        rw [shorten_top, finrank_top, Module.finrank_fintype_fun_eq_card,
          Fintype.card_eq_nat_card, ← Finset.coe_compl, Nat.card_coe_set_eq,
          Set.ncard_coe_finset, Finset.card_compl, hJcard]
      simp [supportWeightPoly_def, hdim]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      nsmul_eq_mul]
  have hsum :
      ∑ t ∈ Finset.range (Fintype.card ι + 1),
          Polynomial.aeval (MvPolynomial.X 2) ((⊤ : LinearCode F ι).supportShellPoly t) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ t *
            MvPolynomial.X 1 ^ (Fintype.card ι - t) =
        ∑ t ∈ Finset.range (Fintype.card ι + 1),
            (MvPolynomial.X (0 : Fin 3) - MvPolynomial.X 1) ^ t *
              (MvPolynomial.X 2 * MvPolynomial.X 1) ^ (Fintype.card ι - t) *
              ((Fintype.card ι).choose t : MvPolynomial (Fin 3) ℤ) -
          ∑ t ∈ Finset.range (Fintype.card ι + 1),
            (MvPolynomial.X (0 : Fin 3) - MvPolynomial.X 1) ^ t *
              MvPolynomial.X 1 ^ (Fintype.card ι - t) *
              ((Fintype.card ι).choose t : MvPolynomial (Fin 3) ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hshell t ht, mul_pow]; ring
  rw [hsum, ← add_pow, ← add_pow]
  ring

/-- **Jurrius--Pellikaan extension-specialization identity** (extension-code form): for any finite
field extension $E / F$, specializing `X 2` ($U$) to `|E|` in `C.extendedWeightEnumerator`
recovers the homogeneous weight enumerator of `C.extensionCode E`. -/
theorem aeval_card_extendedWeightEnumerator {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra F E] (C : LinearCode F ι) :
    MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C (Fintype.card E : ℤ)]
        C.extendedWeightEnumerator =
      ((C.extensionCode E : Set (ι → E)).weightEnumerator) := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  cases nonempty_fintype F
  let D : LinearCode E ι := C.extensionCode E
  have hDfin : (D : Set (ι → E)).Finite := Set.toFinite _
  let Dpos : Finset (ι → E) := hDfin.toFinset.erase 0
  have hcomp : ∀ P : Polynomial ℤ,
      MvPolynomial.aeval
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, MvPolynomial.C (Fintype.card E : ℤ)]
        (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) P) =
      MvPolynomial.C (Polynomial.eval (Fintype.card E : ℤ) P) := fun P ↦ by
    rw [aeval_comp_poly_X2]
    refine Polynomial.induction_on' P
      (fun p q hp hq ↦ by rw [map_add, hp, hq, Polynomial.eval_add, map_add])
      (fun n a ↦ by simp [Polynomial.eval_monomial, Polynomial.aeval_monomial])
  have hBJ : ∀ J : Finset ι,
      Polynomial.eval (Fintype.card E : ℤ) (C.supportWeightPoly J) =
        (#{y ∈ Dpos | ∀ i ∈ J, y i = 0} : ℤ) := by
    intro J
    rw [supportWeightPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    have hcardE : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
      let bE := Module.Basis.ofVectorSpace F E
      have _ : Finite (Module.Basis.ofVectorSpaceIndex F E) := Finite.of_injective bE bE.injective
      let _ : Fintype (Module.Basis.ofVectorSpaceIndex F E) := Fintype.ofFinite _
      have : Module.Finite F E := Module.Finite.of_basis bE
      exact Module.card_eq_pow_finrank (K := F) (V := E)
    have hcardD : Nat.card (D.supportedSubcode (J : Set ι)ᶜ) =
        Fintype.card E ^ Module.finrank F (TauCeti.shorten C (J : Set ι)ᶜ) := by
      rw [natCard_supportedSubcode_extensionCode C (J : Set ι)ᶜ,
        ← finrank_supportedSubcode_eq_finrank_shorten,
        Module.natCard_eq_pow_finrank (K := F) (V := C.supportedSubcode (J : Set ι)ᶜ),
        Nat.card_eq_fintype_card, ← pow_mul, mul_comm, pow_mul, ← hcardE]
    let subFinset : Finset (ι → E) :=
      (Finset.univ : Finset (D.supportedSubcode (J : Set ι)ᶜ)).map
        ⟨Subtype.val, Subtype.val_injective⟩
    have hfilter_eq : {y ∈ Dpos | ∀ i ∈ J, y i = 0} = subFinset.erase 0 := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, Set.Finite.mem_toFinset, SetLike.mem_coe,
        Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, Subtype.exists,
        mem_supportedSubcode, Set.mem_compl_iff, not_not, Dpos, subFinset]
      exact ⟨fun ⟨⟨hy0, hyD⟩, hyJ⟩ ↦ ⟨hy0, y, ⟨hyD, hyJ⟩, rfl⟩,
        fun ⟨hy0, _, ⟨hyD, hyJ⟩, hyEq⟩ ↦ ⟨⟨hy0, hyEq ▸ hyD⟩, hyEq ▸ hyJ⟩⟩
    have h0mem : (0 : ι → E) ∈ subFinset := by
      simp only [subFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and, Subtype.exists]
      exact ⟨0, Submodule.zero_mem _, rfl⟩
    have hpos_card : #{y ∈ Dpos | ∀ i ∈ J, y i = 0} + 1 =
        Fintype.card E ^ Module.finrank F (TauCeti.shorten C (J : Set ι)ᶜ) := by
      rw [hfilter_eq, Finset.card_erase_add_one h0mem, Finset.card_map, Finset.card_univ,
        Fintype.card_eq_nat_card, hcardD]
    have hpos_int : (#{y ∈ Dpos | ∀ i ∈ J, y i = 0} : ℤ) + 1 =
        (Fintype.card E : ℤ) ^ Module.finrank F (TauCeti.shorten C (J : Set ι)ᶜ) := by
      exact_mod_cast hpos_card
    omega
  rw [extendedWeightEnumerator_def, map_add, map_pow, map_sum, aeval_X, Matrix.cons_val_zero]
  have hsum_powerset :
      ∑ t ∈ Finset.range (Fintype.card ι + 1),
          MvPolynomial.aeval
            ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, MvPolynomial.C (Fintype.card E : ℤ)]
            (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)
                (C.supportShellPoly t) *
              (MvPolynomial.X 0 - MvPolynomial.X 1) ^ t *
              MvPolynomial.X 1 ^ (Fintype.card ι - t)) =
        ∑ J ∈ (Finset.univ : Finset ι).powerset,
          MvPolynomial.C (#{y ∈ Dpos | ∀ i ∈ J, y i = 0} : ℤ) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ J.card *
            MvPolynomial.X 1 ^ (Fintype.card ι - J.card) := by
    rw [Finset.sum_powerset, Finset.card_univ]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [map_mul, map_pow, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hcomp, supportShellPoly_def, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J hJ ↦ by rw [hBJ J, (Finset.mem_powersetCard.mp hJ).2]
  rw [hsum_powerset]
  let X₀ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let X₁ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have hswap :
      ∑ J ∈ (Finset.univ : Finset ι).powerset,
          MvPolynomial.C (#{y ∈ Dpos | ∀ i ∈ J, y i = 0} : ℤ) *
            (X₀ - X₁) ^ J.card * X₁ ^ (Fintype.card ι - J.card) =
        ∑ y ∈ Dpos, X₀ ^ (Fintype.card ι - hammingNorm y) * X₁ ^ hammingNorm y := by
    have hcast_filter : ∀ J : Finset ι,
        MvPolynomial.C (#{y ∈ Dpos | ∀ i ∈ J, y i = 0} : ℤ) *
            (X₀ - X₁) ^ J.card * X₁ ^ (Fintype.card ι - J.card) =
          ∑ y ∈ Dpos, if ∀ i ∈ J, y i = 0 then
            (X₀ - X₁) ^ J.card * X₁ ^ (Fintype.card ι - J.card) else 0 := fun J ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, map_natCast, mul_assoc]
    simp_rw [hcast_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    let Z : Finset ι := Finset.univ.filter fun i ↦ y i = 0
    have hZcard : Z.card = Fintype.card ι - hammingNorm y := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (p := fun i ↦ y i = 0)
      change Z.card + hammingNorm y = #(Finset.univ : Finset ι) at hadd
      rw [Finset.card_univ] at hadd; omega
    have hZpow :
        ∑ J ∈ (Finset.univ : Finset ι).powerset,
            (if ∀ i ∈ J, y i = 0 then
              (X₀ - X₁) ^ J.card * X₁ ^ (Fintype.card ι - J.card) else 0) =
          ∑ J ∈ Z.powerset,
            (X₀ - X₁) ^ J.card * X₁ ^ (Z.card - J.card) * X₁ ^ hammingNorm y := by
      rw [← Finset.sum_filter]
      have hpow_eq :
          {J ∈ (Finset.univ : Finset ι).powerset | ∀ i ∈ J, y i = 0} = Z.powerset := by
        ext J; simp [Z, Finset.subset_iff]
      rw [hpow_eq]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hJle : J.card ≤ Z.card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
      have hy_le : hammingNorm y ≤ Fintype.card ι := hammingNorm_le_card_fintype
      have hexp : Fintype.card ι - J.card = Z.card - J.card + hammingNorm y := by omega
      rw [hexp, pow_add, mul_assoc]
    rw [hZpow, ← Finset.sum_mul, Finset.sum_powerset]
    have hbinom :
        ∑ t ∈ Finset.range (Z.card + 1),
            ∑ J ∈ Z.powersetCard t, (X₀ - X₁) ^ J.card * X₁ ^ (Z.card - J.card) =
          X₀ ^ Z.card := by
      have hinner : ∀ t ∈ Finset.range (Z.card + 1),
          ∑ J ∈ Z.powersetCard t, (X₀ - X₁) ^ J.card * X₁ ^ (Z.card - J.card) =
            (X₀ - X₁) ^ t * X₁ ^ (Z.card - t) *
              (Z.card.choose t : MvPolynomial (Fin 2) ℤ) := fun t _ ↦ by
        have hterm : ∀ J ∈ Z.powersetCard t,
            (X₀ - X₁) ^ J.card * X₁ ^ (Z.card - J.card) =
              (X₀ - X₁) ^ t * X₁ ^ (Z.card - t) :=
          fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
          mul_comm]
      rw [Finset.sum_congr rfl hinner, ← add_pow, sub_add_cancel]
    rw [hbinom, hZcard]
  rw [hswap, Set.weightEnumerator_eq_sum hDfin]
  have h0D : (0 : ι → E) ∈ hDfin.toFinset := by simp [D]
  rw [← Finset.add_sum_erase _ _ h0D]
  simp [Dpos, X₀, X₁]

/-- **Jurrius--Pellikaan extension-specialization identity** (degree-`m` form): for all `m : ℕ`,
specializing `X 2` ($U$) to `(|F| : ℤ) ^ m` in `C.extendedWeightEnumerator` yields the homogeneous
generating polynomial of `C.extensionWeightDistribution m` in `MvPolynomial (Fin 2) ℤ`. -/
theorem aeval_pow_card_extendedWeightEnumerator [Fintype F] (C : LinearCode F ι) (m : ℕ) :
    (MvPolynomial.aeval
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
          MvPolynomial.C ((Fintype.card F : ℤ) ^ m)]
        C.extendedWeightEnumerator : MvPolynomial (Fin 2) ℤ) =
      ∑ w ∈ Finset.range (Fintype.card ι + 1),
        MvPolynomial.C (C.extensionWeightDistribution m w : ℤ) *
          MvPolynomial.X 0 ^ (Fintype.card ι - w) * MvPolynomial.X 1 ^ w := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [pow_zero, MvPolynomial.C_1]
    have hLHS : (MvPolynomial.aeval
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℤ)]
        C.extendedWeightEnumerator : MvPolynomial (Fin 2) ℤ) =
        MvPolynomial.X 0 ^ Fintype.card ι := by
      convert aeval_one_right_extendedWeightEnumerator
        (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) C <;> exact Subsingleton.elim _ _
    rw [hLHS, Finset.sum_eq_single 0]
    · simp
    · intro w _ hw0; simp [hw0]
    · simp
  · classical
    let _ : NeZero m := ⟨hm⟩
    let E := FiniteField.Extension F (ringChar F) m
    let _ : Fintype E := Fintype.ofFinite E
    have hcardE : (Fintype.card E : ℤ) = (Fintype.card F : ℤ) ^ m := by
      rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card,
        Nat.cast_pow]
    have hdim : Module.finrank F E = m := FiniteField.finrank_extension F (ringChar F) m
    rw [← hcardE, aeval_card_extendedWeightEnumerator (E := E) C, Set.weightEnumerator_def]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [weightDistribution_extensionCode_eq C hdim w]

end ExtendedWeightEnumerator

end TauCeti.LinearCode
