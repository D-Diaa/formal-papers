module

public import PaperLib.Combinatorics.FlaggedWeyl.Diagram
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Generic Upper-Triangular Minors, Laplace Dependence, and Disjoint-Column Independence

Combinatorial and algebraic theory of column-minor products of the generic $n \times n$
upper-triangular matrix $Y = (y_{i,j})_{i \le j}$ over an arbitrary commutative ring $R$.

## Main declarations

- **Generic matrix & minors**: `FlaggedWeyl.upperTriangularGenericMatrix`,
  `FlaggedWeyl.upperTriangularMinorDet`, `FlaggedWeyl.diagramMinorProd`.
- **Gale nonvanishing**: `FlaggedWeyl.diagMonomial`,
  `FlaggedWeyl.coeff_diagMonomial_upperTriangularMinorDet`,
  `FlaggedWeyl.upperTriangularMinorDet_eq_zero_of_not_galeLe`,
  `FlaggedWeyl.upperTriangularMinorDet_ne_zero_iff`, `FlaggedWeyl.diagramMinorProd_ne_zero_iff`.
- **Block-triangular factorizations**: `FlaggedWeyl.upperTriangularMinorDet_self`,
  `FlaggedWeyl.galeLe_insert_erase`, `FlaggedWeyl.upperTriangularMinorDet_erase_insert`,
  `FlaggedWeyl.galeLe_interval_compl`, `FlaggedWeyl.upperTriangularMinorDet_interval_compl`,
  `FlaggedWeyl.upperTriangularMinorDet_sdiff_of_isLowerSet`,
  `FlaggedWeyl.diagramMinorProd_sdiff_of_isLowerSet`.
- **Laplace linear dependence**: `FlaggedWeyl.intervalMinorTerm`,
  `FlaggedWeyl.alternatingSum_intervalMinorTerm_eq_zero`, `FlaggedWeyl.patternModifiedDiagram`,
  `FlaggedWeyl.galeLe_patternModifiedDiagram`,
  `FlaggedWeyl.diagramRowWeight_patternModifiedDiagram_eq`,
  `FlaggedWeyl.patternModifiedDiagram_injective_on_Icc`,
  `FlaggedWeyl.diagramMinorProd_patternModifiedDiagram`,
  `FlaggedWeyl.alternatingSum_diagramMinorProd_patternModifiedDiagram_eq_zero`,
  `FlaggedWeyl.not_linearIndependent_diagramMinorProd_of_patternConfig`.
- **Disjoint-column independence**: `FlaggedWeyl.mem_of_mem_support_upperTriangularMinorDet`,
  `FlaggedWeyl.sum_col_of_mem_support_upperTriangularMinorDet`,
  `FlaggedWeyl.sum_row_of_mem_support_upperTriangularMinorDet`,
  `FlaggedWeyl.column_eq_filter_of_mem_support_diagramMinorProd`,
  `FlaggedWeyl.disjoint_support_diagramMinorProd_of_pairwise_disjoint`,
  `FlaggedWeyl.linearIndependent_diagramMinorProd_of_pairwise_disjoint`,
  `FlaggedWeyl.linearIndependent_diagramMinorProd_of_pairwise_disjoint_sdiff`,
  `FlaggedWeyl.linearIndependent_diagramMinorProd_of_pairwise_disjoint_reducedColumn`.
-/

@[expose] public section

namespace FlaggedWeyl

/-! ### Section 1: Generic Upper-Triangular Matrix and Minor Products -/

section BasicDefs

/-- The generic $n \times n$ upper-triangular matrix over `R`: entry `(i, j)` is `X (i, j)` when
`i ≤ j` and `0` otherwise. -/
noncomputable def upperTriangularGenericMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  Matrix.of fun i j ↦ if i ≤ j then MvPolynomial.X (i, j) else 0

theorem upperTriangularGenericMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    upperTriangularGenericMatrix R n =
      Matrix.of fun i j ↦ if i ≤ j then MvPolynomial.X (i, j) else 0 := rfl

@[simp, grind =]
theorem upperTriangularGenericMatrix_apply (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) :
    upperTriangularGenericMatrix R n i j = if i ≤ j then MvPolynomial.X (i, j) else 0 := rfl

/-- The minor $\det(Y^C_D)$ of `upperTriangularGenericMatrix R n` with row subset `C` and column
subset `D` (ordered increasingly); returns `0` when `C.card ≠ D.card`. -/
noncomputable def upperTriangularMinorDet (R : Type*) [CommRing R] {n : ℕ}
    (C D : Finset (Fin n)) : MvPolynomial (Fin n × Fin n) R :=
  if h : C.card = D.card then
    ((upperTriangularGenericMatrix R n).submatrix
      (C.orderEmbOfFin rfl) (D.orderEmbOfFin h.symm)).det
  else 0

theorem upperTriangularMinorDet_of_card_eq (R : Type*) [CommRing R] {n : ℕ}
    {C D : Finset (Fin n)} (h : C.card = D.card) :
    upperTriangularMinorDet R C D =
      ((upperTriangularGenericMatrix R n).submatrix
        (C.orderEmbOfFin rfl) (D.orderEmbOfFin h.symm)).det := dite_eq_left h

theorem upperTriangularMinorDet_of_card_ne (R : Type*) [CommRing R] {n : ℕ}
    {C D : Finset (Fin n)} (h : C.card ≠ D.card) :
    upperTriangularMinorDet R C D = 0 := dite_eq_right h

@[simp]
theorem upperTriangularMinorDet_empty (R : Type*) [CommRing R] {n : ℕ} :
    upperTriangularMinorDet R (∅ : Finset (Fin n)) ∅ = 1 := by
  rw [upperTriangularMinorDet_of_card_eq R rfl]
  have : IsEmpty (Fin (∅ : Finset (Fin n)).card) := ⟨fun i ↦ by have := i.isLt; simp at this⟩
  exact Matrix.det_isEmpty

/-- Column-minor product $\prod_{j} \det(Y^{C_j}_{D_j})$ associated to diagrams `D` and `C`. -/
noncomputable def diagramMinorProd (R : Type*) [CommRing R] {n : ℕ}
    (D C : GridDiagram n) : MvPolynomial (Fin n × Fin n) R :=
  ∏ j : Fin n, upperTriangularMinorDet R (C j) (D j)

theorem diagramMinorProd_def (R : Type*) [CommRing R] {n : ℕ} (D C : GridDiagram n) :
    diagramMinorProd R D C = ∏ j : Fin n, upperTriangularMinorDet R (C j) (D j) := rfl

@[simp]
theorem diagramMinorProd_apply (R : Type*) [CommRing R] {n : ℕ} (D C : GridDiagram n) :
    diagramMinorProd R D C = ∏ j : Fin n, upperTriangularMinorDet R (C j) (D j) := rfl

end BasicDefs

/-! ### Section 2: Gale Nonvanishing Characterization -/

section GaleNonvanishing

private lemma prod_X_eq_monomial_sum_single {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → σ) :
    (∏ k ∈ s, (MvPolynomial.X (f k) : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ k ∈ s, Finsupp.single (f k) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma finset_sum_finsupp_apply {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.lapply a : (α →₀ ℕ) →ₗ[ℕ] ℕ) f s

private lemma coeff_zero_mv {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff m = 0 := map_zero (MvPolynomial.lcoeff R m)

private lemma coeff_units_smul_monomial_eq_zero {σ R : Type*} [CommRing R] (u : ℤˣ)
    {m n : σ →₀ ℕ} (hne : m ≠ n) :
    (u • MvPolynomial.monomial m (1 : R)).coeff n = 0 := by
  classical
  change (MvPolynomial.lcoeff R n) ((u : ℤ) • MvPolynomial.monomial m (1 : R)) = 0
  rw [map_zsmul]
  change (u : ℤ) • (MvPolynomial.monomial m (1 : R)).coeff n = 0
  rw [MvPolynomial.coeff_monomial, ite_eq_right hne, smul_zero]

/-- The main-diagonal exponent vector $\sum_k e_{(c_k, d_k)}$ of $Y^C_D$ for equicardinal `C, D`. -/
noncomputable def diagMonomial {n : ℕ} (C D : Finset (Fin n)) (h : C.card = D.card) :
    (Fin n × Fin n) →₀ ℕ :=
  ∑ k : Fin C.card, Finsupp.single (C.orderEmbOfFin rfl k, D.orderEmbOfFin h.symm k) 1

theorem diagMonomial_def {n : ℕ} (C D : Finset (Fin n)) (h : C.card = D.card) :
    diagMonomial C D h =
      ∑ k : Fin C.card, Finsupp.single (C.orderEmbOfFin rfl k, D.orderEmbOfFin h.symm k) 1 := rfl

private lemma eval_sum_single_pair {n k : ℕ} {f g : Fin k → Fin n} (hf : Function.Injective f)
    (a b : Fin n) :
    (∑ i : Fin k, Finsupp.single (f i, g i) (1 : ℕ)) (a, b) =
      if ∃ i : Fin k, f i = a ∧ g i = b then 1 else 0 := by
  classical
  rw [finset_sum_finsupp_apply]; simp_rw [Finsupp.single_apply, Prod.mk.injEq]
  by_cases hex : ∃ i : Fin k, f i = a ∧ g i = b
  · obtain ⟨i₀, rfl, rfl⟩ := hex
    rw [ite_eq_left ⟨i₀, rfl, rfl⟩, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji; exact ite_eq_right fun ⟨hjf, _⟩ ↦ hji (hf hjf)
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · rw [ite_eq_right hex]; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hj ↦ hex ⟨j, hj⟩

/-- For `C.GaleLe D`, the coefficient of `diagMonomial C D hCD.card_eq` in
`upperTriangularMinorDet R C D` equals `1`. -/
theorem coeff_diagMonomial_upperTriangularMinorDet (R : Type*) [CommRing R] {n : ℕ}
    {C D : Finset (Fin n)} (hCD : C.GaleLe D) :
    (upperTriangularMinorDet R C D).coeff (diagMonomial C D hCD.card_eq) = 1 := by
  classical
  let eC := C.orderEmbOfFin rfl; let eD := D.orderEmbOfFin hCD.card_eq.symm
  rw [upperTriangularMinorDet_of_card_eq R hCD.card_eq, Matrix.det_apply, MvPolynomial.coeff_sum,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin C.card))]
  · simp only [Equiv.Perm.sign_one, one_smul, Matrix.submatrix_apply, Equiv.Perm.coe_one, id_eq,
      upperTriangularGenericMatrix_apply]
    rw [Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hCD.orderEmbOfFin_le i),
      prod_X_eq_monomial_sum_single Finset.univ fun i ↦ (eC i, eD i),
      MvPolynomial.coeff_monomial, diagMonomial_def, ite_eq_left rfl]
  · intro σ _ hσ; simp only [Matrix.submatrix_apply, upperTriangularGenericMatrix_apply]
    by_cases hall : ∀ i : Fin C.card, eC (σ i) ≤ eD i
    · rw [Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i),
        prod_X_eq_monomial_sum_single Finset.univ fun i ↦ (eC (σ i), eD i)]
      refine coeff_units_smul_monomial_eq_zero _ fun heq ↦ hσ ?_; ext i
      have hval := congrArg (fun f : (Fin n × Fin n) →₀ ℕ ↦ f (eC (σ i), eD i)) heq
      rw [diagMonomial_def,
        eval_sum_single_pair (f := fun k ↦ eC (σ k)) (eC.injective.comp σ.injective),
        eval_sum_single_pair eC.injective, ite_eq_left ⟨i, rfl, rfl⟩] at hval
      obtain ⟨j, hjC, hjD⟩ : ∃ j : Fin C.card, eC j = eC (σ i) ∧ eD j = eD i := by
        by_contra h; rw [ite_eq_right h] at hval; exact one_ne_zero hval
      exact congrArg Fin.val (eC.injective (hjC.symm.trans (congrArg eC (eD.injective hjD))))
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (not_le_of_gt hi₀)), smul_zero,
        coeff_zero_mv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- If `¬ C.GaleLe D`, then `upperTriangularMinorDet R C D = 0`. -/
theorem upperTriangularMinorDet_eq_zero_of_not_galeLe (R : Type*) [CommRing R] {n : ℕ}
    {C D : Finset (Fin n)} (hnot : ¬ C.GaleLe D) :
    upperTriangularMinorDet R C D = 0 := by
  by_cases hcard : C.card = D.card
  · rw [upperTriangularMinorDet_of_card_eq R hcard, Matrix.det_apply]
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin C.card, D.orderEmbOfFin hcard.symm k₀ < C.orderEmbOfFin rfl k₀ :=
      by_contra fun hall ↦ hnot ⟨hcard, fun k ↦ not_lt.mp fun h ↦ hall ⟨k, h⟩⟩
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨i, hik, hkσ⟩ : ∃ i : Fin C.card, i ≤ k₀ ∧ k₀ ≤ σ i := by
      by_contra hno; push Not at hno
      have hle : (Finset.univ.filter (· ≤ k₀)).card ≤ (Finset.univ.filter (· < k₀)).card :=
        Finset.card_image_of_injective _ σ.injective ▸ Finset.card_le_card fun y hy ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno i (Finset.mem_filter.mp hi).2⟩
      exact not_lt_of_ge hle (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.le⟩).mpr
        ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
          fun h ↦ lt_irrefl k₀ (Finset.mem_filter.mp h).2⟩))
    have hlt := ((D.orderEmbOfFin hcard.symm).monotone hik).trans_lt
      (hk₀.trans_le ((C.orderEmbOfFin rfl).monotone hkσ))
    rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
    simp [Matrix.submatrix_apply, upperTriangularGenericMatrix_apply, not_le_of_gt hlt]
  · exact upperTriangularMinorDet_of_card_ne R hcard

/-- Nonvanishing of a single minor over a nontrivial commutative ring characterizes Gale order:
`upperTriangularMinorDet R C D ≠ 0 ↔ C.GaleLe D`. -/
theorem upperTriangularMinorDet_ne_zero_iff (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (C D : Finset (Fin n)) :
    upperTriangularMinorDet R C D ≠ 0 ↔ C.GaleLe D :=
  ⟨fun hne ↦ by_contra fun hnot ↦ hne (upperTriangularMinorDet_eq_zero_of_not_galeLe R hnot),
    fun hCD h0 ↦ zero_ne_one <| by
      have hc := coeff_diagMonomial_upperTriangularMinorDet R hCD; rwa [h0, coeff_zero_mv] at hc⟩

/-- Nonvanishing of a column-minor product over an integral domain characterizes componentwise
Gale order: `diagramMinorProd R D C ≠ 0 ↔ C.Le D`. -/
theorem diagramMinorProd_ne_zero_iff (R : Type*) [CommRing R] [Nontrivial R] [NoZeroDivisors R]
    {n : ℕ} (D C : GridDiagram n) :
    diagramMinorProd R D C ≠ 0 ↔ C.Le D := by
  rw [diagramMinorProd_def, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, upperTriangularMinorDet_ne_zero_iff, GridDiagram.le_iff]

end GaleNonvanishing

/-! ### Section 3: Block-Triangular Factorizations -/

section BlockTriangular

private lemma upperTriangularMinorDet_eq_det_reindex (R : Type*) [CommRing R] {n k : ℕ}
    {C D : Finset (Fin n)} (hC : C.card = k) (hD : D.card = k) :
    upperTriangularMinorDet R C D =
      ((upperTriangularGenericMatrix R n).submatrix
        (C.orderEmbOfFin hC) (D.orderEmbOfFin hD)).det := by
  have hCD : C.card = D.card := hC.trans hD.symm
  rw [upperTriangularMinorDet_of_card_eq R hCD, ← Matrix.det_submatrix_equiv_self (finCongr hC)]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.submatrix_apply, finCongr_apply]
  rw [(Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (h := hC) (h' := rfl)).mpr rfl,
    (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (h := hD) (h' := hCD.symm)).mpr rfl]

private lemma orderEmbOfFin_union_of_lt {n k₁ k₂ : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = k₁) (hB : B.card = k₂) (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hAB : (A ∪ B).card = k₁ + k₂) (x : Fin k₁ ⊕ Fin k₂) :
    (A ∪ B).orderEmbOfFin hAB (finSumFinEquiv x) =
      Sum.elim (A.orderEmbOfFin hA) (B.orderEmbOfFin hB) x := by
  let f : Fin (k₁ + k₂) → Fin n := fun i ↦
    Sum.elim (A.orderEmbOfFin hA) (B.orderEmbOfFin hB) (finSumFinEquiv.symm i)
  have hf_mem : ∀ i, f i ∈ A ∪ B := fun i ↦ by
    dsimp only [f]; cases finSumFinEquiv.symm i with
    | inl p => exact Finset.mem_union_left B (Finset.orderEmbOfFin_mem A hA p)
    | inr q => exact Finset.mem_union_right A (Finset.orderEmbOfFin_mem B hB q)
  have hf_mono : StrictMono f := fun i j hij ↦ by
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i; obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
    dsimp only [f]; simp only [Equiv.symm_apply_apply]
    rcases u with p | p <;> rcases v with q | q
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, Fin.lt_def,
        Fin.val_castAdd, Fin.val_castAdd] at hij
      exact (A.orderEmbOfFin hA).strictMono (Fin.lt_def.mpr hij)
    · exact hlt _ (Finset.orderEmbOfFin_mem A hA p) _ (Finset.orderEmbOfFin_mem B hB q)
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.lt_def,
        Fin.val_natAdd, Fin.val_castAdd] at hij; omega
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_natAdd, Fin.val_natAdd] at hij
      exact (B.orderEmbOfFin hB).strictMono (Fin.lt_def.mpr (by omega))
  simpa only [f, Equiv.symm_apply_apply] using
    congrFun (Finset.orderEmbOfFin_unique hAB hf_mem hf_mono).symm (finSumFinEquiv x)

private lemma upperTriangularMinorDet_union_of_lt (R : Type*) [CommRing R] {n : ℕ}
    {C₁ C₂ D₁ D₂ : Finset (Fin n)} (h1 : C₁.card = D₁.card) (h2 : C₂.card = D₂.card)
    (hC : ∀ a ∈ C₁, ∀ b ∈ C₂, a < b) (hD : ∀ a ∈ D₁, ∀ b ∈ D₂, a < b)
    (hsep : ∀ d ∈ D₁, ∀ c ∈ C₂, d < c) :
    upperTriangularMinorDet R (C₁ ∪ C₂) (D₁ ∪ D₂) =
      upperTriangularMinorDet R C₁ D₁ * upperTriangularMinorDet R C₂ D₂ := by
  have hCcard : (C₁ ∪ C₂).card = C₁.card + C₂.card := Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun x h₁ h₂ ↦ lt_irrefl x (hC x h₁ x h₂))
  have hDcard : (D₁ ∪ D₂).card = C₁.card + C₂.card := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun x h₁ h₂ ↦ lt_irrefl x (hD x h₁ x h₂)), h1, h2]
  rw [upperTriangularMinorDet_eq_det_reindex R hCcard hDcard,
    upperTriangularMinorDet_of_card_eq R h1, upperTriangularMinorDet_of_card_eq R h2,
    ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have hblk : ((upperTriangularGenericMatrix R n).submatrix
      ((C₁ ∪ C₂).orderEmbOfFin hCcard) ((D₁ ∪ D₂).orderEmbOfFin hDcard)).submatrix
      finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks
        ((upperTriangularGenericMatrix R n).submatrix (C₁.orderEmbOfFin rfl)
          (D₁.orderEmbOfFin h1.symm))
        ((upperTriangularGenericMatrix R n).submatrix (C₁.orderEmbOfFin rfl)
          (D₂.orderEmbOfFin h2.symm)) 0
        ((upperTriangularGenericMatrix R n).submatrix (C₂.orderEmbOfFin rfl)
          (D₂.orderEmbOfFin h2.symm)) := Matrix.ext fun x y ↦ by
    simp only [Matrix.submatrix_apply, orderEmbOfFin_union_of_lt rfl rfl hC hCcard,
      orderEmbOfFin_union_of_lt h1.symm h2.symm hD hDcard]
    rcases x with i | i <;> rcases y with j | j <;> try rfl
    simp only [Sum.elim_inr, Sum.elim_inl, upperTriangularGenericMatrix_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact ite_eq_right (not_le_of_gt (hsep _ (Finset.orderEmbOfFin_mem D₁ h1.symm j) _
      (Finset.orderEmbOfFin_mem C₂ rfl i)))
  rw [hblk, Matrix.det_fromBlocks_zero₂₁]

private lemma galeLe_union_of_lt {n : ℕ} {C₁ C₂ D₁ D₂ : Finset (Fin n)}
    (h1 : C₁.GaleLe D₁) (h2 : C₂.GaleLe D₂)
    (hC : ∀ a ∈ C₁, ∀ b ∈ C₂, a < b) (hD : ∀ a ∈ D₁, ∀ b ∈ D₂, a < b) :
    (C₁ ∪ C₂).GaleLe (D₁ ∪ D₂) := by
  have hCcard : (C₁ ∪ C₂).card = C₁.card + C₂.card := Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun x h₁ h₂ ↦ lt_irrefl x (hC x h₁ x h₂))
  have hDcard : (D₁ ∪ D₂).card = C₁.card + C₂.card := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun x h₁ h₂ ↦ lt_irrefl x (hD x h₁ x h₂)), h1.card_eq, h2.card_eq]
  rw [Finset.galeLe_iff_orderEmbOfFin hCcard hDcard]; intro i
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  rw [orderEmbOfFin_union_of_lt rfl rfl hC hCcard,
    orderEmbOfFin_union_of_lt h1.card_eq.symm h2.card_eq.symm hD hDcard]
  exact x.casesOn h1.orderEmbOfFin_le h2.orderEmbOfFin_le

/-- A principal minor `upperTriangularMinorDet R D D` equals $\prod_{i \in D} y_{i,i}$. -/
theorem upperTriangularMinorDet_self (R : Type*) [CommRing R] {n : ℕ} (D : Finset (Fin n)) :
    upperTriangularMinorDet R D D = ∏ i ∈ D, MvPolynomial.X (i, i) := by
  rw [upperTriangularMinorDet_of_card_eq R rfl, Matrix.det_of_isUpperTriangular fun _ _ hij ↦ by
    simp only [Matrix.submatrix_apply, upperTriangularGenericMatrix_apply]
    exact ite_eq_right (not_le_of_gt ((D.orderEmbOfFin rfl).strictMono hij))]
  simp only [Matrix.submatrix_apply, upperTriangularGenericMatrix_apply, le_rfl, ↓reduceIte]
  rw [← Finset.prod_image (f := fun x : Fin n ↦ (MvPolynomial.X (x, x) :
      MvPolynomial (Fin n × Fin n) R)) (g := D.orderEmbOfFin rfl)
      (fun _ _ _ _ h ↦ (D.orderEmbOfFin rfl).injective h), Finset.image_orderEmbOfFin_univ]

private lemma upperTriangularMinorDet_singleton (R : Type*) [CommRing R] {n : ℕ} {a b : Fin n}
    (hab : a ≤ b) :
    upperTriangularMinorDet R ({a} : Finset (Fin n)) {b} = MvPolynomial.X (a, b) := by
  rw [upperTriangularMinorDet_eq_det_reindex R (Finset.card_singleton a) (Finset.card_singleton b),
    Matrix.det_fin_one, Matrix.submatrix_apply,
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ 0),
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ 0),
    upperTriangularGenericMatrix_apply, ite_eq_left hab]

private lemma filter_three_block_det (R : Type*) [CommRing R] {n : ℕ} (D MC MD : Finset (Fin n))
    {i₀ k₀ : Fin n} (hik : i₀ ≤ k₀) (hcard : MC.card = MD.card)
    (hMC : ∀ y ∈ MC, i₀ ≤ y ∧ y ≤ k₀) (hMD : ∀ y ∈ MD, i₀ ≤ y ∧ y ≤ k₀) :
    upperTriangularMinorDet R
        (D.filter (· < i₀) ∪ (MC ∪ D.filter (k₀ < ·)))
        (D.filter (· < i₀) ∪ (MD ∪ D.filter (k₀ < ·))) =
      upperTriangularMinorDet R MC MD *
        ∏ i ∈ D.filter (· < i₀) ∪ D.filter (k₀ < ·), MvPolynomial.X (i, i) := by
  let L := D.filter (· < i₀); let U := D.filter (k₀ < ·)
  have hLU : Disjoint L U := Finset.disjoint_left.mpr fun x hL hU ↦
    not_lt_of_ge hik ((Finset.mem_filter.mp hU).2.trans (Finset.mem_filter.mp hL).2)
  have hMC_U : ∀ x ∈ MC, ∀ y ∈ U, x < y := fun _ hx _ hy ↦
    (hMC _ hx).2.trans_lt (Finset.mem_filter.mp hy).2
  have hMD_U : ∀ x ∈ MD, ∀ y ∈ U, x < y := fun _ hx _ hy ↦
    (hMD _ hx).2.trans_lt (Finset.mem_filter.mp hy).2
  have hcmid : (MC ∪ U).card = (MD ∪ U).card := by
    rw [Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun x h₁ h₂ ↦ lt_irrefl x (hMC_U x h₁ x h₂)),
      Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun x h₁ h₂ ↦ lt_irrefl x (hMD_U x h₁ x h₂)), hcard]
  have hL_M : ∀ {M : Finset (Fin n)}, (∀ y ∈ M, i₀ ≤ y ∧ y ≤ k₀) → ∀ x ∈ L, ∀ y ∈ M ∪ U, x < y :=
    fun hM _ hx _ hy ↦ (Finset.mem_union.mp hy).elim
      (fun hm ↦ (Finset.mem_filter.mp hx).2.trans_le (hM _ hm).1)
      fun hu ↦ (Finset.mem_filter.mp hx).2.trans (hik.trans_lt (Finset.mem_filter.mp hu).2)
  rw [upperTriangularMinorDet_union_of_lt R rfl hcmid (hL_M hMC) (hL_M hMD) (hL_M hMC),
    upperTriangularMinorDet_union_of_lt R hcard rfl hMC_U hMD_U hMD_U,
    upperTriangularMinorDet_self, upperTriangularMinorDet_self, Finset.prod_union hLU]; ring

private lemma filter_three_block_galeLe {n : ℕ} (D : Finset (Fin n)) {MC MD : Finset (Fin n)}
    {i₀ k₀ : Fin n} (hik : i₀ ≤ k₀) (hM : MC.GaleLe MD)
    (hMC : ∀ y ∈ MC, i₀ ≤ y ∧ y ≤ k₀) (hMD : ∀ y ∈ MD, i₀ ≤ y ∧ y ≤ k₀) :
    (D.filter (· < i₀) ∪ (MC ∪ D.filter (k₀ < ·))).GaleLe
      (D.filter (· < i₀) ∪ (MD ∪ D.filter (k₀ < ·))) := by
  have hL_M : ∀ {M : Finset (Fin n)}, (∀ y ∈ M, i₀ ≤ y ∧ y ≤ k₀) →
      ∀ x ∈ D.filter (· < i₀), ∀ y ∈ M ∪ D.filter (k₀ < ·), x < y :=
    fun hM _ hx _ hy ↦ (Finset.mem_union.mp hy).elim
      (fun hm ↦ (Finset.mem_filter.mp hx).2.trans_le (hM _ hm).1)
      fun hu ↦ (Finset.mem_filter.mp hx).2.trans (hik.trans_lt (Finset.mem_filter.mp hu).2)
  exact galeLe_union_of_lt (Finset.GaleLe.refl _)
    (galeLe_union_of_lt hM (Finset.GaleLe.refl _)
      (fun _ hx _ hy ↦ (hMC _ hx).2.trans_lt (Finset.mem_filter.mp hy).2)
      (fun _ hx _ hy ↦ (hMD _ hx).2.trans_lt (Finset.mem_filter.mp hy).2))
    (hL_M hMC) (hL_M hMD)

private lemma insert_erase_three_block {n : ℕ} {D : Finset (Fin n)} {i₀ k₀ a : Fin n}
    (hk₀ : k₀ ∈ D) (hik : i₀ ≤ k₀) (hiso : ∀ x ∈ D, i₀ ≤ x → x ≤ k₀ → x = k₀) :
    let L := D.filter (· < i₀); let U := D.filter (k₀ < ·)
    D.erase k₀ = L ∪ U ∧ D = L ∪ ({k₀} ∪ U) ∧ insert a (D.erase k₀) = L ∪ ({a} ∪ U) := by
  let L := D.filter (· < i₀); let U := D.filter (k₀ < ·)
  have hsplit : D.erase k₀ = L ∪ U := by
    ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, L, U]
    exact ⟨fun ⟨hne, hxD⟩ ↦ if hlt : x < i₀ then Or.inl ⟨hxD, hlt⟩
        else Or.inr ⟨hxD, lt_of_not_ge fun hle ↦ hne (hiso x hxD (not_lt.mp hlt) hle)⟩,
      fun h ↦ h.elim (fun ⟨hxD, hlt⟩ ↦ ⟨ne_of_lt (hlt.trans_le hik), hxD⟩)
        fun ⟨hxD, hgt⟩ ↦ ⟨ne_of_gt hgt, hxD⟩⟩
  refine ⟨hsplit, ?_, by rw [hsplit, Finset.insert_eq]; ext x
                         simp only [Finset.mem_union, Finset.mem_singleton]; tauto⟩
  ext x; have hx := Finset.ext_iff.mp hsplit x
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hx ⊢
  by_cases hxk : x = k₀; · subst hxk; exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hk₀⟩
  · exact ⟨fun hD ↦ (hx.mp ⟨hxk, hD⟩).elim Or.inl (Or.inr ∘ Or.inr),
      fun h ↦ (hx.mpr (h.elim Or.inl fun h' ↦ h'.elim (fun e ↦ absurd e hxk) Or.inr)).2⟩

/-- Lowering an isolated entry `k₀ ∈ D` to `a ∈ [i₀, k₀]` produces a Gale-smaller subset. -/
theorem galeLe_insert_erase {n : ℕ} {D : Finset (Fin n)} {i₀ k₀ a : Fin n}
    (hk₀ : k₀ ∈ D) (hia : i₀ ≤ a) (hak : a ≤ k₀)
    (hiso : ∀ x ∈ D, i₀ ≤ x → x ≤ k₀ → x = k₀) :
    (insert a (D.erase k₀)).GaleLe D := by
  obtain ⟨_, hD, hC⟩ := insert_erase_three_block (a := a) hk₀ (hia.trans hak) hiso
  have hg := filter_three_block_galeLe D (hia.trans hak) (Finset.galeLe_singleton_iff.mpr hak)
    (fun _ hy ↦ (Finset.mem_singleton.mp hy).symm ▸ ⟨hia, hak⟩)
    (fun _ hy ↦ (Finset.mem_singleton.mp hy).symm ▸ ⟨hia.trans hak, le_rfl⟩)
  rwa [← hC, ← hD] at hg

/-- Block-triangular factorization of a single-entry lowered minor. -/
theorem upperTriangularMinorDet_erase_insert (R : Type*) [CommRing R] {n : ℕ}
    {D : Finset (Fin n)} {i₀ k₀ a : Fin n} (hk₀ : k₀ ∈ D) (hia : i₀ ≤ a) (hak : a ≤ k₀)
    (hiso : ∀ x ∈ D, i₀ ≤ x → x ≤ k₀ → x = k₀) :
    upperTriangularMinorDet R (insert a (D.erase k₀)) D =
      MvPolynomial.X (a, k₀) * ∏ i ∈ D.erase k₀, MvPolynomial.X (i, i) := by
  obtain ⟨hsplit, hD, hC⟩ := insert_erase_three_block (a := a) hk₀ (hia.trans hak) hiso
  have heq := filter_three_block_det R D {a} {k₀} (hia.trans hak) (by simp)
    (fun _ hy ↦ (Finset.mem_singleton.mp hy).symm ▸ ⟨hia, hak⟩)
    (fun _ hy ↦ (Finset.mem_singleton.mp hy).symm ▸ ⟨hia.trans hak, le_rfl⟩)
  rwa [← hC, ← hD, ← hsplit, upperTriangularMinorDet_singleton R hak] at heq

private lemma Icc_eq_insert_Ioc {n : ℕ} {i₀ k₀ : Fin n} (hik : i₀ ≤ k₀) :
    Finset.Icc i₀ k₀ = insert i₀ (Finset.Ioc i₀ k₀) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
  exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp Eq.symm fun h ↦ ⟨h, h2⟩,
    fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ le_rfl, heq ▸ hik⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩

private lemma card_erase_Icc_eq_card_Ioc {n : ℕ} {i₀ k₀ a : Fin n} (ha : a ∈ Finset.Icc i₀ k₀) :
    ((Finset.Icc i₀ k₀).erase a).card = (Finset.Ioc i₀ k₀).card := by
  rw [Finset.card_erase_of_mem ha,
    Icc_eq_insert_Ioc ((Finset.mem_Icc.mp ha).1.trans (Finset.mem_Icc.mp ha).2),
    Finset.card_insert_of_notMem (by simp [Finset.mem_Ioc]), Nat.add_sub_cancel]

private lemma galeLe_erase_Icc_Ioc {n : ℕ} {i₀ k₀ a : Fin n} (ha : a ∈ Finset.Icc i₀ k₀) :
    ((Finset.Icc i₀ k₀).erase a).GaleLe (Finset.Ioc i₀ k₀) := by
  rw [Finset.galeLe_iff_card_filter_le_mem]
  refine ⟨card_erase_Icc_eq_card_Ioc ha, fun x hx ↦ ?_⟩
  obtain ⟨hix, hxk⟩ := Finset.mem_Ioc.mp hx
  have hIoc_flt : (Finset.Ioc i₀ k₀).filter (· ≤ x) = Finset.Ioc i₀ x := by
    ext y; simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hxk⟩, h2⟩⟩
  have hIcc_flt : ((Finset.Icc i₀ k₀).erase a).filter (· ≤ x) =
      (insert i₀ (Finset.Ioc i₀ x)).erase a := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_Ioc]
    exact ⟨fun ⟨⟨hne, h1, _⟩, h3⟩ ↦ ⟨hne, (eq_or_lt_of_le h1).imp Eq.symm fun h ↦ ⟨h, h3⟩⟩,
      fun ⟨hne, h⟩ ↦ h.elim (fun h0 ↦ ⟨⟨hne, h0 ▸ le_rfl, h0 ▸ hix.le.trans hxk⟩, h0 ▸ hix.le⟩)
        fun ⟨h1, h2⟩ ↦ ⟨⟨hne, h1.le, h2.trans hxk⟩, h2⟩⟩
  rw [hIoc_flt, hIcc_flt]
  have hc : (insert i₀ (Finset.Ioc i₀ x)).card = (Finset.Ioc i₀ x).card + 1 :=
    Finset.card_insert_of_notMem (by simp [Finset.mem_Ioc])
  by_cases ham : a ∈ insert i₀ (Finset.Ioc i₀ x)
  · rw [Finset.card_erase_of_mem ham, hc, Nat.add_sub_cancel]
  · rw [Finset.erase_eq_of_notMem ham, hc]; omega

private lemma sdiff_Ioc_three_block {n : ℕ} {D : Finset (Fin n)} {i₀ k₀ a : Fin n}
    (hi₀ : i₀ ∉ D) (hIoc : Finset.Ioc i₀ k₀ ⊆ D) :
    let L := D.filter (· < i₀); let U := D.filter (k₀ < ·)
    D \ Finset.Ioc i₀ k₀ = L ∪ U ∧ D = L ∪ (Finset.Ioc i₀ k₀ ∪ U) ∧
      ((Finset.Icc i₀ k₀).erase a) ∪ (D \ Finset.Ioc i₀ k₀) =
        L ∪ (((Finset.Icc i₀ k₀).erase a) ∪ U) := by
  let L := D.filter (· < i₀); let U := D.filter (k₀ < ·)
  have hsplit : D \ Finset.Ioc i₀ k₀ = L ∪ U := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc,
      not_and, not_le, L, U]
    exact ⟨fun ⟨hxD, hnot⟩ ↦ if hlt : x < i₀ then Or.inl ⟨hxD, hlt⟩
        else Or.inr ⟨hxD, hnot (lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ hi₀ (heq ▸ hxD))⟩,
      fun h ↦ h.elim (fun ⟨hxD, hlt⟩ ↦ ⟨hxD, fun h ↦ absurd h (not_lt_of_gt hlt)⟩)
        fun ⟨hxD, hgt⟩ ↦ ⟨hxD, fun _ ↦ hgt⟩⟩
  refine ⟨hsplit, ?_, by rw [hsplit]; ext x; simp only [Finset.mem_union]; tauto⟩
  ext x; have hsub := Finset.ext_iff.mp (Finset.sdiff_union_of_subset hIoc) x
  have hs := Finset.ext_iff.mp hsplit x
  rw [Finset.mem_union] at hsub hs; rw [Finset.mem_union, Finset.mem_union]
  exact ⟨fun hD ↦ (hsub.mpr hD).elim (fun h1 ↦ (hs.mp h1).imp id Or.inr) (Or.inr ∘ Or.inl),
    fun h ↦ hsub.mp (h.elim (fun hL ↦ Or.inl (hs.mpr (Or.inl hL)))
      fun h2 ↦ h2.elim Or.inr fun hU ↦ Or.inl (hs.mpr (Or.inr hU)))⟩

/-- Replacing an occupied half-open interval `(i₀, k₀] ⊆ D` (with `i₀ ∉ D`) by `[i₀, k₀] \ {a}`
produces a Gale-smaller subset. -/
theorem galeLe_interval_compl {n : ℕ} {D : Finset (Fin n)} {i₀ k₀ a : Fin n}
    (hi₀ : i₀ ∉ D) (hIoc : Finset.Ioc i₀ k₀ ⊆ D) (ha : a ∈ Finset.Icc i₀ k₀) :
    (((Finset.Icc i₀ k₀).erase a) ∪ (D \ Finset.Ioc i₀ k₀)).GaleLe D := by
  obtain ⟨_, hD, hC⟩ := sdiff_Ioc_three_block (a := a) hi₀ hIoc
  have hg := filter_three_block_galeLe D ((Finset.mem_Icc.mp ha).1.trans (Finset.mem_Icc.mp ha).2)
    (galeLe_erase_Icc_Ioc ha) (fun _ hy ↦ Finset.mem_Icc.mp (Finset.mem_of_mem_erase hy))
    (fun _ hy ↦ ⟨(Finset.mem_Ioc.mp hy).1.le, (Finset.mem_Ioc.mp hy).2⟩)
  rwa [← hC, ← hD] at hg

/-- Block-triangular factorization for an interval-complement row replacement. -/
theorem upperTriangularMinorDet_interval_compl (R : Type*) [CommRing R] {n : ℕ}
    {D : Finset (Fin n)} {i₀ k₀ a : Fin n}
    (hi₀ : i₀ ∉ D) (hIoc : Finset.Ioc i₀ k₀ ⊆ D) (ha : a ∈ Finset.Icc i₀ k₀) :
    upperTriangularMinorDet R (((Finset.Icc i₀ k₀).erase a) ∪ (D \ Finset.Ioc i₀ k₀)) D =
      upperTriangularMinorDet R ((Finset.Icc i₀ k₀).erase a) (Finset.Ioc i₀ k₀) *
        ∏ i ∈ D \ Finset.Ioc i₀ k₀, MvPolynomial.X (i, i) := by
  obtain ⟨hsplit, hD, hC⟩ := sdiff_Ioc_three_block (a := a) hi₀ hIoc
  have heq := filter_three_block_det R D ((Finset.Icc i₀ k₀).erase a) (Finset.Ioc i₀ k₀)
    ((Finset.mem_Icc.mp ha).1.trans (Finset.mem_Icc.mp ha).2) (card_erase_Icc_eq_card_Ioc ha)
    (fun _ hy ↦ Finset.mem_Icc.mp (Finset.mem_of_mem_erase hy))
    (fun _ hy ↦ ⟨(Finset.mem_Ioc.mp hy).1.le, (Finset.mem_Ioc.mp hy).2⟩)
  rwa [← hC, ← hD, ← hsplit] at heq

/-- Lower-set prefix factorization of a single minor: if `P ⊆ D` is downward-closed and
`C.GaleLe D`, then `upperTriangularMinorDet R C D` factors out `∏ i ∈ P, X (i, i)`. -/
theorem upperTriangularMinorDet_sdiff_of_isLowerSet (R : Type*) [CommRing R] {n : ℕ}
    {P C D : Finset (Fin n)} (hPD : P ⊆ D) (hP : ∀ i ∈ P, ∀ k ≤ i, k ∈ P) (hCD : C.GaleLe D) :
    upperTriangularMinorDet R C D =
      (∏ i ∈ P, MvPolynomial.X (i, i)) * upperTriangularMinorDet R (C \ P) (D \ P) := by
  have hP_low : IsLowerSet (P : Set (Fin n)) := fun a b hab ha ↦
    Finset.mem_coe.mpr (hP a (Finset.mem_coe.mp ha) b hab)
  have hPC : P ⊆ C := Finset.subset_of_isLowerSet_of_galeLe hP_low hPD hCD
  have hcard := (Finset.galeLe_sdiff_of_isLowerSet_of_galeLe hP_low hPD hCD).card_eq
  have hlt : ∀ {S : Finset (Fin n)}, ∀ a ∈ P, ∀ b ∈ S \ P, a < b := fun a ha b hb ↦
    lt_of_not_ge fun hba ↦ (Finset.mem_sdiff.mp hb).2 (hP a ha b hba)
  conv_lhs => rw [← Finset.union_sdiff_of_subset hPC, ← Finset.union_sdiff_of_subset hPD]
  rw [upperTriangularMinorDet_union_of_lt R rfl hcard hlt hlt hlt, upperTriangularMinorDet_self]

/-- Lower-set prefix factorization of `diagramMinorProd R D C` for columnwise downward-closed
subsets `P j ⊆ D j`. -/
theorem diagramMinorProd_sdiff_of_isLowerSet (R : Type*) [CommRing R] {n : ℕ}
    (P D C : GridDiagram n) (hPD : ∀ j : Fin n, P j ⊆ D j)
    (hP : ∀ j : Fin n, ∀ i ∈ P j, ∀ k ≤ i, k ∈ P j) (hCD : C.Le D) :
    diagramMinorProd R D C =
      (∏ j : Fin n, ∏ i ∈ P j, MvPolynomial.X (i, i)) *
        diagramMinorProd R (fun j ↦ D j \ P j) (fun j ↦ C j \ P j) := by
  rw [diagramMinorProd_def, diagramMinorProd_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦
    upperTriangularMinorDet_sdiff_of_isLowerSet R (hPD j) (hP j) (hCD j)

end BlockTriangular

/-! ### Section 4: Laplace Alternating Linear Dependence -/

section LaplaceDependence

/-- The interval minor term $y_{a, k_0} \det(Y^{[i_0, k_0] \setminus \{a\}}_{(i_0, k_0]})$
appearing in the alternating Laplace relation on `[i₀, k₀]`. -/
noncomputable def intervalMinorTerm (R : Type*) [CommRing R] {n : ℕ} (i₀ k₀ a : Fin n) :
    MvPolynomial (Fin n × Fin n) R :=
  MvPolynomial.X (a, k₀) *
    upperTriangularMinorDet R ((Finset.Icc i₀ k₀).erase a) (Finset.Ioc i₀ k₀)

theorem intervalMinorTerm_def (R : Type*) [CommRing R] {n : ℕ} (i₀ k₀ a : Fin n) :
    intervalMinorTerm R i₀ k₀ a =
      MvPolynomial.X (a, k₀) *
        upperTriangularMinorDet R ((Finset.Icc i₀ k₀).erase a) (Finset.Ioc i₀ k₀) := rfl

/-- Alternating Laplace relation on `[i₀, k₀]` for `i₀ < k₀`:
$\sum_m (-1)^m y_{E(m), k_0} \det(Y^{[i_0, k_0] \setminus \{E(m)\}}_{(i_0, k_0]}) = 0$. -/
theorem alternatingSum_intervalMinorTerm_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    {i₀ k₀ : Fin n} (hi : i₀ < k₀) :
    ∑ m : Fin (Finset.Icc i₀ k₀).card,
      (-1 : R) ^ (m : ℕ) • intervalMinorTerm R i₀ k₀ ((Finset.Icc i₀ k₀).orderEmbOfFin rfl m) =
      0 := by
  let I := Finset.Icc i₀ k₀; let J := Finset.Ioc i₀ k₀; let d := J.card
  have hI_card : I.card = d + 1 := by
    change (Finset.Icc i₀ k₀).card = (Finset.Ioc i₀ k₀).card + 1
    rw [Icc_eq_insert_Ioc hi.le, Finset.card_insert_of_notMem (by simp [Finset.mem_Ioc])]
  let eI := I.orderEmbOfFin hI_card; let eJ := J.orderEmbOfFin rfl
  let M := (upperTriangularGenericMatrix R n).submatrix eI (Fin.cases k₀ eJ)
  have hdet_zero : M.det = 0 := by
    have hk₀J : k₀ ∈ J := Finset.mem_Ioc.mpr ⟨hi, le_rfl⟩
    rw [← Finset.image_orderEmbOfFin_univ J rfl] at hk₀J
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hk₀J
    refine Matrix.det_zero_of_column_eq (Fin.succ_ne_zero r).symm fun m ↦ ?_
    simp only [M, Matrix.submatrix_apply, Fin.cases_zero, Fin.cases_succ, eJ, hr]
  have hlap := Matrix.det_succ_column_zero M; rw [hdet_zero] at hlap
  have hterm : ∀ m : Fin (d + 1),
      (-1 : MvPolynomial (Fin n × Fin n) R) ^ (m : ℕ) * M m 0 *
        (M.submatrix m.succAbove Fin.succ).det =
      (-1 : R) ^ (m : ℕ) • intervalMinorTerm R i₀ k₀ (eI m) := fun m ↦ by
    have hm_mem : eI m ∈ I := Finset.orderEmbOfFin_mem I hI_card m
    have hM0 : M m 0 = MvPolynomial.X (eI m, k₀) := by
      simp only [M, Matrix.submatrix_apply, Fin.cases_zero, upperTriangularGenericMatrix_apply]
      exact ite_eq_left (Finset.mem_Icc.mp hm_mem).2
    have hsc : (I.erase (eI m)).card = d := card_erase_Icc_eq_card_Ioc hm_mem
    have hsub_emb : (fun p : Fin d ↦ eI (m.succAbove p)) = (I.erase (eI m)).orderEmbOfFin hsc :=
      Finset.orderEmbOfFin_unique hsc
        (fun p ↦ Finset.mem_erase.mpr ⟨fun heq ↦ Fin.succAbove_ne m p (eI.injective heq),
          Finset.orderEmbOfFin_mem I hI_card _⟩) (eI.strictMono.comp (Fin.strictMono_succAbove m))
    have hsub_det : (M.submatrix m.succAbove Fin.succ).det =
        upperTriangularMinorDet R (I.erase (eI m)) J := by
      rw [upperTriangularMinorDet_eq_det_reindex R hsc rfl]
      refine congrArg Matrix.det (Matrix.ext fun p q ↦ ?_)
      simp only [M, Matrix.submatrix_apply, Fin.cases_succ, eJ]; rw [congrFun hsub_emb p]
    rw [hM0, hsub_det, intervalMinorTerm_def, mul_assoc, MvPolynomial.smul_eq_C_mul,
      map_pow, map_neg, map_one]
  simp_rw [hterm] at hlap
  let e : Fin I.card ≃ Fin (d + 1) := finCongr hI_card
  refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans ((Equiv.sum_comp e fun x : Fin (d + 1) ↦
    (-1 : R) ^ (x : ℕ) • intervalMinorTerm R i₀ k₀ (eI x)).trans hlap.symm)
  rw [(Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (h := hI_card) (h' := rfl)).mpr rfl]; rfl

/-- Diagram obtained from `D` by replacing column `j₀` with `([i₀, k₀] \ {a}) ∪ (D j₀ \ (i₀, k₀])`
and column `l₀` with `insert a ((D l₀).erase k₀)`, leaving all other columns unchanged. -/
def patternModifiedDiagram {n : ℕ} (D : GridDiagram n) (i₀ k₀ j₀ l₀ a : Fin n) : GridDiagram n :=
  fun j ↦ if j = j₀ then ((Finset.Icc i₀ k₀).erase a) ∪ (D j₀ \ Finset.Ioc i₀ k₀)
    else if j = l₀ then insert a ((D l₀).erase k₀) else D j

theorem patternModifiedDiagram_def {n : ℕ} (D : GridDiagram n) (i₀ k₀ j₀ l₀ a : Fin n) :
    patternModifiedDiagram D i₀ k₀ j₀ l₀ a =
      fun j ↦ if j = j₀ then ((Finset.Icc i₀ k₀).erase a) ∪ (D j₀ \ Finset.Ioc i₀ k₀)
        else if j = l₀ then insert a ((D l₀).erase k₀) else D j := rfl

@[simp, grind =]
theorem patternModifiedDiagram_apply {n : ℕ} (D : GridDiagram n) (i₀ k₀ j₀ l₀ a j : Fin n) :
    patternModifiedDiagram D i₀ k₀ j₀ l₀ a j =
      if j = j₀ then ((Finset.Icc i₀ k₀).erase a) ∪ (D j₀ \ Finset.Ioc i₀ k₀)
      else if j = l₀ then insert a ((D l₀).erase k₀) else D j := rfl

/-- Under a pattern configuration, every `patternModifiedDiagram` lies weakly below `D` in
componentwise Gale order. -/
theorem galeLe_patternModifiedDiagram {n : ℕ} {D : GridDiagram n} {i₀ k₀ j₀ l₀ a : Fin n}
    (hj : j₀ ≠ l₀) (hi₀ : i₀ ∉ D j₀) (hIoc : Finset.Ioc i₀ k₀ ⊆ D j₀)
    (hk₀ : k₀ ∈ D l₀) (hl₀ : ∀ x ∈ D l₀, i₀ ≤ x → x ≤ k₀ → x = k₀)
    (ha : a ∈ Finset.Icc i₀ k₀) :
    (patternModifiedDiagram D i₀ k₀ j₀ l₀ a).Le D := fun j ↦ by
  rw [patternModifiedDiagram_apply]; split_ifs with h1 h2
  · subst h1; exact galeLe_interval_compl hi₀ hIoc ha
  · subst h2; exact galeLe_insert_erase hk₀ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2 hl₀
  · exact Finset.GaleLe.refl (D j)

private lemma interval_compl_eq_erase_insert {n : ℕ} {S : Finset (Fin n)} {i₀ k₀ a : Fin n}
    (hi₀ : i₀ ∉ S) (hIoc : Finset.Ioc i₀ k₀ ⊆ S) (ha : a ∈ Finset.Icc i₀ k₀) :
    ((Finset.Icc i₀ k₀).erase a) ∪ (S \ Finset.Ioc i₀ k₀) = (insert i₀ S).erase a := by
  have hik : i₀ ≤ k₀ := (Finset.mem_Icc.mp ha).1.trans (Finset.mem_Icc.mp ha).2
  ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Icc, Finset.mem_sdiff,
    Finset.mem_Ioc, Finset.mem_insert]
  by_cases hxa : x = a
  · subst hxa
    exact ⟨fun h ↦ h.elim (fun ⟨hne, _⟩ ↦ absurd rfl hne) fun ⟨hxS, hnot⟩ ↦
      absurd ⟨lt_of_le_of_ne (Finset.mem_Icc.mp ha).1 fun heq ↦ hi₀ (heq ▸ hxS),
        (Finset.mem_Icc.mp ha).2⟩ hnot, fun h ↦ absurd rfl h.1⟩
  · simp only [hxa, ne_eq, not_false_eq_true, true_and]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h0 ↦ Or.inl h0.symm)
        fun hlt ↦ Or.inr (hIoc (Finset.mem_Ioc.mpr ⟨hlt, h2⟩))) fun ⟨hxS, _⟩ ↦ Or.inr hxS,
      fun h ↦ h.elim (fun h0 ↦ Or.inl ⟨h0 ▸ le_rfl, h0 ▸ hik⟩) fun hxS ↦
        if hmem : i₀ < x ∧ x ≤ k₀ then Or.inl ⟨hmem.1.le, hmem.2⟩ else Or.inr ⟨hxS, hmem⟩⟩

/-- All `patternModifiedDiagram`s for `a ∈ [i₀, k₀]` share the same row weight. -/
theorem diagramRowWeight_patternModifiedDiagram_eq {n : ℕ} {D : GridDiagram n}
    {i₀ k₀ j₀ l₀ a b : Fin n}
    (hj : j₀ ≠ l₀) (hi₀ : i₀ ∉ D j₀) (hIoc : Finset.Ioc i₀ k₀ ⊆ D j₀)
    (hk₀ : k₀ ∈ D l₀) (hl₀ : ∀ x ∈ D l₀, i₀ ≤ x → x ≤ k₀ → x = k₀)
    (ha : a ∈ Finset.Icc i₀ k₀) (hb : b ∈ Finset.Icc i₀ k₀) :
    diagramRowWeight (patternModifiedDiagram D i₀ k₀ j₀ l₀ a) =
      diagramRowWeight (patternModifiedDiagram D i₀ k₀ j₀ l₀ b) := by
  have hwt : ∀ {c : Fin n}, c ∈ Finset.Icc i₀ k₀ → ∀ r : Fin n,
      diagramRowWeight (patternModifiedDiagram D i₀ k₀ j₀ l₀ c) r + (if r = k₀ then 1 else 0) =
        diagramRowWeight D r + (if r = i₀ then 1 else 0) := fun {c} hc r ↦ by
    have hcard : ∀ (E : GridDiagram n), diagramRowWeight E r =
        (if r ∈ E j₀ then 1 else 0) + (if r ∈ E l₀ then 1 else 0) +
          ∑ j ∈ (Finset.univ.erase j₀).erase l₀, if r ∈ E j then 1 else 0 := fun E ↦ by
      rw [diagramRowWeight_apply, Finset.card_filter,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ l₀⟩),
        ← add_assoc]
    rw [hcard, hcard]
    have hrest : (∑ j ∈ (Finset.univ.erase j₀).erase l₀,
          if r ∈ patternModifiedDiagram D i₀ k₀ j₀ l₀ c j then 1 else 0) =
        ∑ j ∈ (Finset.univ.erase j₀).erase l₀, if r ∈ D j then 1 else 0 :=
      Finset.sum_congr rfl fun j hjmem ↦ by
        rw [patternModifiedDiagram_apply,
          ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hjmem).2).1,
          ite_eq_right (Finset.mem_erase.mp hjmem).1]
    have hc_ins : c ∈ insert i₀ (D j₀) :=
      (eq_or_lt_of_le (Finset.mem_Icc.mp hc).1).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
        fun hlt ↦
          Finset.mem_insert_of_mem (hIoc (Finset.mem_Ioc.mpr ⟨hlt, (Finset.mem_Icc.mp hc).2⟩))
    have hj₁ : (if r ∈ (insert i₀ (D j₀)).erase c then 1 else 0) + (if r = c then 1 else 0) =
        (if r = i₀ then 1 else 0) + (if r ∈ D j₀ then 1 else 0) := by
      by_cases hrc : r = c
      · subst hrc; rw [ite_eq_right (Finset.notMem_erase _ _), ite_eq_left rfl, zero_add]
        rcases Finset.mem_insert.mp hc_ins with rfl | hD
        · rw [ite_eq_left rfl, ite_eq_right hi₀, add_zero]
        · rw [ite_eq_right (by rintro rfl; exact hi₀ hD), ite_eq_left hD, zero_add]
      · rw [ite_eq_right hrc, add_zero]
        by_cases hri : r = i₀
        · subst hri; rw [ite_eq_left (Finset.mem_erase.mpr ⟨hrc, Finset.mem_insert_self _ _⟩),
            ite_eq_left rfl, ite_eq_right hi₀, add_zero]
        · simp [Finset.mem_erase, Finset.mem_insert, hrc, hri]
    have hl₁ : (if r ∈ insert c ((D l₀).erase k₀) then 1 else 0) + (if r = k₀ then 1 else 0) =
        (if r = c then 1 else 0) + (if r ∈ D l₀ then 1 else 0) := by
      by_cases hrc : r = c
      · subst hrc; rw [ite_eq_left (Finset.mem_insert_self _ _), ite_eq_left rfl]
        by_cases hck : r = k₀
        · subst hck; rw [ite_eq_left rfl, ite_eq_left hk₀]
        · rw [ite_eq_right hck, ite_eq_right fun h ↦ hck (hl₀ r h
            (Finset.mem_Icc.mp hc).1 (Finset.mem_Icc.mp hc).2)]
      · rw [ite_eq_right hrc, zero_add]
        by_cases hrk : r = k₀
        · subst hrk; simp [Finset.mem_insert, Finset.mem_erase, hrc, hk₀]
        · simp [Finset.mem_insert, Finset.mem_erase, hrc, hrk]
    rw [hrest, patternModifiedDiagram_apply, ite_eq_left rfl,
      interval_compl_eq_erase_insert hi₀ hIoc hc, patternModifiedDiagram_apply,
      ite_eq_right hj.symm, ite_eq_left rfl]; omega
  ext r; exact Nat.add_right_cancel ((hwt ha r).trans (hwt hb r).symm)

/-- Distinct choices of `a ∈ [i₀, k₀]` yield distinct modified diagrams. -/
theorem patternModifiedDiagram_injective_on_Icc {n : ℕ} {D : GridDiagram n}
    {i₀ k₀ j₀ l₀ a b : Fin n} (hj : j₀ ≠ l₀)
    (hl₀ : ∀ x ∈ D l₀, i₀ ≤ x → x ≤ k₀ → x = k₀) (ha : a ∈ Finset.Icc i₀ k₀)
    (heq : patternModifiedDiagram D i₀ k₀ j₀ l₀ a = patternModifiedDiagram D i₀ k₀ j₀ l₀ b) :
    a = b := by
  have hcol := congrFun heq l₀
  rw [patternModifiedDiagram_apply, patternModifiedDiagram_apply,
    ite_eq_right hj.symm, ite_eq_left rfl, ite_eq_right hj.symm, ite_eq_left rfl] at hcol
  rcases Finset.mem_insert.mp (hcol ▸ Finset.mem_insert_self a _) with rfl | hmem
  · rfl
  · exact absurd (hl₀ a (Finset.mem_erase.mp hmem).2
      (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2) (Finset.mem_erase.mp hmem).1

/-- Factorization of `diagramMinorProd R D (patternModifiedDiagram D i₀ k₀ j₀ l₀ a)` into an
`a`-independent diagonal product times `intervalMinorTerm R i₀ k₀ a`. -/
theorem diagramMinorProd_patternModifiedDiagram (R : Type*) [CommRing R] {n : ℕ}
    {D : GridDiagram n} {i₀ k₀ j₀ l₀ a : Fin n}
    (hj : j₀ ≠ l₀) (hi₀ : i₀ ∉ D j₀) (hIoc : Finset.Ioc i₀ k₀ ⊆ D j₀)
    (hk₀ : k₀ ∈ D l₀) (hl₀ : ∀ x ∈ D l₀, i₀ ≤ x → x ≤ k₀ → x = k₀)
    (ha : a ∈ Finset.Icc i₀ k₀) :
    diagramMinorProd R D (patternModifiedDiagram D i₀ k₀ j₀ l₀ a) =
      ((∏ i ∈ D j₀ \ Finset.Ioc i₀ k₀, MvPolynomial.X (i, i)) *
        (∏ i ∈ (D l₀).erase k₀, MvPolynomial.X (i, i)) *
        ∏ j ∈ (Finset.univ.erase j₀).erase l₀, ∏ i ∈ D j, MvPolynomial.X (i, i)) *
      intervalMinorTerm R i₀ k₀ a := by
  rw [diagramMinorProd_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ l₀⟩)]
  have h1 : upperTriangularMinorDet R (patternModifiedDiagram D i₀ k₀ j₀ l₀ a j₀) (D j₀) =
      upperTriangularMinorDet R ((Finset.Icc i₀ k₀).erase a) (Finset.Ioc i₀ k₀) *
        ∏ i ∈ D j₀ \ Finset.Ioc i₀ k₀, MvPolynomial.X (i, i) := by
    rw [patternModifiedDiagram_apply, ite_eq_left rfl]
    exact upperTriangularMinorDet_interval_compl R hi₀ hIoc ha
  have h2 : upperTriangularMinorDet R (patternModifiedDiagram D i₀ k₀ j₀ l₀ a l₀) (D l₀) =
      MvPolynomial.X (a, k₀) * ∏ i ∈ (D l₀).erase k₀, MvPolynomial.X (i, i) := by
    rw [patternModifiedDiagram_apply, ite_eq_right hj.symm, ite_eq_left rfl]
    exact upperTriangularMinorDet_erase_insert R hk₀ (Finset.mem_Icc.mp ha).1
      (Finset.mem_Icc.mp ha).2 hl₀
  have h3 : ∏ j ∈ (Finset.univ.erase j₀).erase l₀,
        upperTriangularMinorDet R (patternModifiedDiagram D i₀ k₀ j₀ l₀ a j) (D j) =
      ∏ j ∈ (Finset.univ.erase j₀).erase l₀, ∏ i ∈ D j, MvPolynomial.X (i, i) :=
    Finset.prod_congr rfl fun j hjmem ↦ by
      rw [patternModifiedDiagram_apply,
        ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hjmem).2).1,
        ite_eq_right (Finset.mem_erase.mp hjmem).1, upperTriangularMinorDet_self]
  rw [h1, h2, h3, intervalMinorTerm_def]; ring

/-- Alternating linear relation among the column-minor products of the modified diagrams associated
to a pattern configuration. -/
theorem alternatingSum_diagramMinorProd_patternModifiedDiagram_eq_zero (R : Type*) [CommRing R]
    {n : ℕ} {D : GridDiagram n} {i₀ k₀ j₀ l₀ : Fin n}
    (hi : i₀ < k₀) (hj : j₀ ≠ l₀) (hi₀ : i₀ ∉ D j₀) (hIoc : Finset.Ioc i₀ k₀ ⊆ D j₀)
    (hk₀ : k₀ ∈ D l₀) (hl₀ : ∀ x ∈ D l₀, i₀ ≤ x → x ≤ k₀ → x = k₀) :
    ∑ m : Fin (Finset.Icc i₀ k₀).card,
      (-1 : R) ^ (m : ℕ) •
        diagramMinorProd R D
          (patternModifiedDiagram D i₀ k₀ j₀ l₀ ((Finset.Icc i₀ k₀).orderEmbOfFin rfl m)) =
      0 := by
  let F : MvPolynomial (Fin n × Fin n) R :=
    (∏ i ∈ D j₀ \ Finset.Ioc i₀ k₀, MvPolynomial.X (i, i)) *
      (∏ i ∈ (D l₀).erase k₀, MvPolynomial.X (i, i)) *
      ∏ j ∈ (Finset.univ.erase j₀).erase l₀, ∏ i ∈ D j, MvPolynomial.X (i, i)
  have hterm : ∀ m : Fin (Finset.Icc i₀ k₀).card,
      (-1 : R) ^ (m : ℕ) •
        diagramMinorProd R D
          (patternModifiedDiagram D i₀ k₀ j₀ l₀ ((Finset.Icc i₀ k₀).orderEmbOfFin rfl m)) =
      F * ((-1 : R) ^ (m : ℕ) •
        intervalMinorTerm R i₀ k₀ ((Finset.Icc i₀ k₀).orderEmbOfFin rfl m)) := fun m ↦ by
    rw [diagramMinorProd_patternModifiedDiagram R hj hi₀ hIoc hk₀ hl₀
        (Finset.orderEmbOfFin_mem (Finset.Icc i₀ k₀) rfl m), mul_smul_comm]
  simp_rw [hterm, ← Finset.mul_sum, alternatingSum_intervalMinorTerm_eq_zero R hi, mul_zero]

/-- Presence of a pattern configuration forces linear dependence of
`{diagramMinorProd R D C | C ≤ D}` over any nontrivial commutative ring `R`. -/
theorem not_linearIndependent_diagramMinorProd_of_patternConfig (R : Type*) [CommRing R]
    [Nontrivial R] {n : ℕ} {D : GridDiagram n} {i₀ k₀ j₀ l₀ : Fin n}
    (hi : i₀ < k₀) (hj : j₀ ≠ l₀) (hi₀ : i₀ ∉ D j₀) (hIoc : Finset.Ioc i₀ k₀ ⊆ D j₀)
    (hk₀ : k₀ ∈ D l₀) (hl₀ : ∀ x ∈ D l₀, i₀ ≤ x → x ≤ k₀ → x = k₀) :
    ¬ LinearIndependent R
        (fun C : {C : GridDiagram n // C.Le D} ↦ diagramMinorProd R D C.1) := by
  intro hli
  let E := (Finset.Icc i₀ k₀).orderEmbOfFin rfl
  let φ : Fin (Finset.Icc i₀ k₀).card → {C : GridDiagram n // C.Le D} := fun m ↦
    ⟨patternModifiedDiagram D i₀ k₀ j₀ l₀ (E m),
      galeLe_patternModifiedDiagram hj hi₀ hIoc hk₀ hl₀ (Finset.orderEmbOfFin_mem _ rfl m)⟩
  have hφ_inj : Function.Injective φ := fun m₁ _ heq ↦
    E.injective (patternModifiedDiagram_injective_on_Icc hj hl₀
      (Finset.orderEmbOfFin_mem _ rfl m₁) (congrArg Subtype.val heq))
  have hcoeff := Fintype.linearIndependent_iff.mp (hli.comp φ hφ_inj) (fun m ↦ (-1 : R) ^ (m : ℕ))
    (alternatingSum_diagramMinorProd_patternModifiedDiagram_eq_zero R hi hj hi₀ hIoc hk₀ hl₀)
  have h0 := hcoeff ⟨0, Finset.card_pos.mpr ⟨i₀, Finset.mem_Icc.mpr ⟨le_rfl, hi.le⟩⟩⟩
  simp only [pow_zero] at h0; exact one_ne_zero h0

end LaplaceDependence

/-! ### Section 5: Disjoint-Column Monomial Support and Linear Independence -/

section DisjointColumnIndependence

private lemma exists_perm_of_mem_support_upperTriangularMinorDet {R : Type*} [CommRing R] {n : ℕ}
    {C D : Finset (Fin n)} {m : (Fin n × Fin n) →₀ ℕ}
    (hm : m ∈ (upperTriangularMinorDet R C D).support) :
    ∃ (hcard : C.card = D.card) (σ : Equiv.Perm (Fin C.card)),
      m = ∑ k : Fin C.card,
        Finsupp.single (C.orderEmbOfFin rfl (σ k), D.orderEmbOfFin hcard.symm k) 1 := by
  classical
  have hcard : C.card = D.card := by_contra fun hne ↦ by
    rw [upperTriangularMinorDet_of_card_ne R hne, MvPolynomial.support_zero] at hm
    exact Finset.notMem_empty m hm
  rw [upperTriangularMinorDet_of_card_eq R hcard, Matrix.det_apply, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_sum] at hm
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  refine ⟨hcard, σ, ?_⟩
  let eC := C.orderEmbOfFin rfl; let eD := D.orderEmbOfFin hcard.symm
  have hall : ∀ k : Fin C.card, eC (σ k) ≤ eD k := fun k ↦ by_contra fun hlt ↦ by
    have hz : (∏ i : Fin C.card,
        ((upperTriangularGenericMatrix R n).submatrix eC eD) (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by
        simp only [Matrix.submatrix_apply, upperTriangularGenericMatrix_apply, ite_eq_right hlt])
    rw [hz, smul_zero, coeff_zero_mv] at hσ; exact hσ rfl
  have hc : ∀ k ∈ (Finset.univ : Finset (Fin C.card)),
      ((upperTriangularGenericMatrix R n).submatrix eC eD) (σ k) k =
        MvPolynomial.X (eC (σ k), eD k) := fun k _ ↦ by
    simp only [Matrix.submatrix_apply, upperTriangularGenericMatrix_apply, ite_eq_left (hall k)]
  rw [Finset.prod_congr rfl hc, prod_X_eq_monomial_sum_single Finset.univ fun k ↦ (eC (σ k), eD k)]
    at hσ
  by_contra hne; exact hσ (coeff_units_smul_monomial_eq_zero _ (Ne.symm hne))

/-- Every nonzero entry `(i, j)` of a monomial in the support of `upperTriangularMinorDet R C D`
satisfies `i ∈ C` and `j ∈ D`. -/
theorem mem_of_mem_support_upperTriangularMinorDet {R : Type*} [CommRing R] {n : ℕ}
    {C D : Finset (Fin n)} {m : (Fin n × Fin n) →₀ ℕ}
    (hm : m ∈ (upperTriangularMinorDet R C D).support) {i j : Fin n} (hij : m (i, j) ≠ 0) :
    i ∈ C ∧ j ∈ D := by
  obtain ⟨hcard, σ, rfl⟩ := exists_perm_of_mem_support_upperTriangularMinorDet hm
  rw [eval_sum_single_pair (f := fun k ↦ C.orderEmbOfFin rfl (σ k))
    ((C.orderEmbOfFin rfl).injective.comp σ.injective)] at hij
  obtain ⟨k, rfl, rfl⟩ := of_not_not fun h ↦ hij (ite_eq_right h)
  exact ⟨Finset.orderEmbOfFin_mem C rfl (σ k), Finset.orderEmbOfFin_mem D hcard.symm k⟩

private lemma sum_ite_eq_of_inj {n r : ℕ} {g : Fin r → Fin n} {S : Finset (Fin n)}
    (hg_inj : Function.Injective g) (hg_surj : ∀ x, x ∈ S ↔ ∃ k, g k = x) (x : Fin n) :
    ∑ i : Fin r, (if g i = x then 1 else 0) = if x ∈ S then 1 else 0 := by
  classical
  by_cases hx : x ∈ S
  · obtain ⟨k₀, hk₀⟩ := (hg_surj x).mp hx
    rw [ite_eq_left hx, Finset.sum_eq_single k₀]
    · exact ite_eq_left hk₀
    · intro k _ hne; exact ite_eq_right fun hk ↦ hne (hg_inj (hk.trans hk₀.symm))
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ hx ((hg_surj x).mpr ⟨k, hk⟩)

/-- Every monomial in the support of `upperTriangularMinorDet R C D` has column-sum `1` at each
`j ∈ D` and `0` elsewhere. -/
theorem sum_col_of_mem_support_upperTriangularMinorDet {R : Type*} [CommRing R] {n : ℕ}
    {C D : Finset (Fin n)} {m : (Fin n × Fin n) →₀ ℕ}
    (hm : m ∈ (upperTriangularMinorDet R C D).support) (j : Fin n) :
    ∑ i : Fin n, m (i, j) = if j ∈ D then 1 else 0 := by
  classical
  obtain ⟨hcard, σ, rfl⟩ := exists_perm_of_mem_support_upperTriangularMinorDet hm
  simp_rw [finset_sum_finsupp_apply]; rw [Finset.sum_comm]
  have hinner : ∀ k : Fin C.card,
      ∑ i : Fin n,
        Finsupp.single (C.orderEmbOfFin rfl (σ k), D.orderEmbOfFin hcard.symm k) (1 : ℕ) (i, j) =
      if D.orderEmbOfFin hcard.symm k = j then 1 else 0 := fun k ↦ by
    rw [Finset.sum_eq_single (C.orderEmbOfFin rfl (σ k))]
    · simp [Finsupp.single_apply, Prod.mk.injEq]
    · intro i _ hi; simp [Prod.mk.injEq, hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  refine sum_ite_eq_of_inj (D.orderEmbOfFin hcard.symm).injective (fun x ↦ ⟨fun hx ↦ ?_,
    fun ⟨k, hk⟩ ↦ hk ▸ Finset.orderEmbOfFin_mem D hcard.symm k⟩) j
  rw [← Finset.image_orderEmbOfFin_univ D hcard.symm] at hx
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx; exact ⟨k, hk⟩

/-- Every monomial in the support of `upperTriangularMinorDet R C D` has row-sum `1` at each
`i ∈ C` and `0` elsewhere. -/
theorem sum_row_of_mem_support_upperTriangularMinorDet {R : Type*} [CommRing R] {n : ℕ}
    {C D : Finset (Fin n)} {m : (Fin n × Fin n) →₀ ℕ}
    (hm : m ∈ (upperTriangularMinorDet R C D).support) (i : Fin n) :
    ∑ j : Fin n, m (i, j) = if i ∈ C then 1 else 0 := by
  classical
  obtain ⟨hcard, σ, rfl⟩ := exists_perm_of_mem_support_upperTriangularMinorDet hm
  simp_rw [finset_sum_finsupp_apply]; rw [Finset.sum_comm]
  have hinner : ∀ k : Fin C.card,
      ∑ j : Fin n,
        Finsupp.single (C.orderEmbOfFin rfl (σ k), D.orderEmbOfFin hcard.symm k) (1 : ℕ) (i, j) =
      if C.orderEmbOfFin rfl (σ k) = i then 1 else 0 := fun k ↦ by
    rw [Finset.sum_eq_single (D.orderEmbOfFin hcard.symm k)]
    · simp [Finsupp.single_apply, Prod.mk.injEq]
    · intro j _ hj; simp [Prod.mk.injEq, hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  exact sum_ite_eq_of_inj ((C.orderEmbOfFin rfl).injective.comp σ.injective)
    (fun x ↦ ⟨fun hx ↦ by
      rw [← Finset.image_orderEmbOfFin_univ C rfl] at hx
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx; exact ⟨σ.symm k, by simp [hk]⟩,
      fun ⟨k, hk⟩ ↦ hk ▸ Finset.orderEmbOfFin_mem C rfl (σ k)⟩) i

private lemma exists_decomp_of_mem_support_prod {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) {m : σ →₀ ℕ}
    (hm : m ∈ (∏ j ∈ s, f j).support) :
    ∃ g : ι → σ →₀ ℕ, (∀ j ∈ s, g j ∈ (f j).support) ∧ m = ∑ j ∈ s, g j := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _),
      by rw [Finset.sum_empty, of_not_not fun hne ↦ hm (ite_eq_right (Ne.symm hne))]⟩
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hm
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul (f a) _ hm)
    obtain ⟨g, hgsupp, rfl⟩ := ih hq
    refine ⟨Function.update g a p, fun j hj ↦ (Finset.mem_insert.mp hj).elim
      (fun h ↦ by simp [h, hp]) fun hjt ↦ by
        rw [Function.update_of_ne fun h : j = a ↦ hat (h ▸ hjt)]; exact hgsupp j hjt, ?_⟩
    rw [Finset.sum_insert hat, Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun j hjt ↦
      (Function.update_of_ne (fun h : j = a ↦ hat (h ▸ hjt)) p g).symm

/-- Support reconstruction for pairwise-disjoint columns: any monomial `m` in the support of
`diagramMinorProd R D' C` uniquely recovers every column `C j`. -/
theorem column_eq_filter_of_mem_support_diagramMinorProd {R : Type*} [CommRing R] {n : ℕ}
    {D' C : GridDiagram n} (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (D' j₁) (D' j₂))
    {m : (Fin n × Fin n) →₀ ℕ} (hm : m ∈ (diagramMinorProd R D' C).support) (j : Fin n) :
    C j = Finset.univ.filter fun i ↦ ∃ c ∈ D' j, 0 < m (i, c) := by
  classical
  rw [diagramMinorProd_def] at hm
  obtain ⟨g, hgsupp, rfl⟩ := exists_decomp_of_mem_support_prod Finset.univ _ hm
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcol_eq : ∀ c ∈ D' j, (∑ j' : Fin n, g j') (i, c) = g j (i, c) := fun c hc ↦ by
    rw [finset_sum_finsupp_apply, Finset.sum_eq_single j]
    · intro j' _ hne; by_contra hnz
      exact Finset.disjoint_left.mp (hdisj hne.symm) hc
        (mem_of_mem_support_upperTriangularMinorDet (hgsupp j' (Finset.mem_univ j')) hnz).2
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsum : ∑ c ∈ D' j, (∑ j' : Fin n, g j') (i, c) = if i ∈ C j then 1 else 0 :=
    (Finset.sum_congr rfl hcol_eq).trans <|
      (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by
        by_contra hnz
        exact hc (mem_of_mem_support_upperTriangularMinorDet
          (hgsupp j (Finset.mem_univ j)) hnz).2).trans
      (sum_row_of_mem_support_upperTriangularMinorDet (hgsupp j (Finset.mem_univ j)) i)
  refine ⟨fun hiC ↦ ?_, fun ⟨c, hcD, hcm⟩ ↦ ?_⟩
  · rw [ite_eq_left hiC] at hsum
    obtain ⟨c, hcD, hcm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
      ∑ c ∈ D' j, (∑ j' : Fin n, g j') (i, c) ≠ 0)
    exact ⟨c, hcD, Nat.pos_of_ne_zero hcm⟩
  · by_contra hiC; rw [ite_eq_right hiC] at hsum
    have h0 := Finset.sum_eq_zero_iff.mp hsum c hcD; omega

/-- Distinct diagrams `C₁ ≠ C₂` have disjoint monomial supports in `diagramMinorProd R D' _`
whenever the columns of `D'` are pairwise disjoint. -/
theorem disjoint_support_diagramMinorProd_of_pairwise_disjoint {R : Type*} [CommRing R] {n : ℕ}
    {D' C₁ C₂ : GridDiagram n} (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (D' j₁) (D' j₂))
    (hne : C₁ ≠ C₂) :
    Disjoint (diagramMinorProd R D' C₁).support (diagramMinorProd R D' C₂).support := by
  refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne (funext fun j ↦ ?_)
  rw [column_eq_filter_of_mem_support_diagramMinorProd hdisj hm₁ j,
    column_eq_filter_of_mem_support_diagramMinorProd hdisj hm₂ j]

private lemma coeff_prod_of_disjoint_col_support {R : Type*} [CommRing R] {n : ℕ}
    {D' : GridDiagram n} (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (D' j₁) (D' j₂))
    (f : Fin n → MvPolynomial (Fin n × Fin n) R) (m : Fin n → (Fin n × Fin n) →₀ ℕ)
    (hf : ∀ j : Fin n, ∀ p ∈ (f j).support, ∀ i c, p (i, c) ≠ 0 → c ∈ D' j)
    (hm : ∀ j : Fin n, ∀ i c, m j (i, c) ≠ 0 → c ∈ D' j) (s : Finset (Fin n)) :
    (∏ j ∈ s, f j).coeff (∑ j ∈ s, m j) = ∏ j ∈ s, (f j).coeff (m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Finset.prod_insert hat]
    let d₀ : (Fin n × Fin n) →₀ ℕ := m a + ∑ j ∈ t, m j
    change ((f a) * ∏ j ∈ t, f j).coeff d₀ = (f a).coeff (m a) * ∏ j ∈ t, (f j).coeff (m j)
    rw [MvPolynomial.coeff_mul]
    have hmem₀ : (m a, ∑ j ∈ t, m j) ∈ Finset.antidiagonal d₀ := Finset.mem_antidiagonal.mpr rfl
    rw [Finset.sum_eq_single (m a, ∑ j ∈ t, m j)]
    · rw [ih]
    · rintro ⟨p, q⟩ hpq hne
      by_cases hfp : (f a).coeff p = 0; · rw [hfp, zero_mul]
      · by_cases hfq : (∏ j ∈ t, f j).coeff q = 0; · rw [hfq, mul_zero]
        · exfalso; apply hne
          have hp_mem : p ∈ (f a).support := MvPolynomial.mem_support_iff.mpr hfp
          obtain ⟨g, hgsupp, rfl⟩ := exists_decomp_of_mem_support_prod t f
            (MvPolynomial.mem_support_iff.mpr hfq)
          have hsum_eq : p + ∑ j ∈ t, g j = m a + ∑ j ∈ t, m j := Finset.mem_antidiagonal.mp hpq
          have hp_eq : p = m a := by
            ext ⟨i, c⟩
            have heval := congrArg (fun u : (Fin n × Fin n) →₀ ℕ ↦ u (i, c)) hsum_eq
            simp only [Finsupp.add_apply] at heval
            by_cases hc : c ∈ D' a
            · have hzero : ∀ (h : Fin n → (Fin n × Fin n) →₀ ℕ),
                  (∀ j ∈ t, ∀ r, h j (i, r) ≠ 0 → r ∈ D' j) → (∑ j ∈ t, h j) (i, c) = 0 :=
                fun h hh ↦ by
                  rw [finset_sum_finsupp_apply]; refine Finset.sum_eq_zero fun j hjt ↦ ?_
                  have hja : a ≠ j := fun e ↦ hat (e ▸ hjt)
                  by_contra hnz; exact Finset.disjoint_left.mp (hdisj hja) hc (hh j hjt c hnz)
              have hq0 := hzero g fun j hjt r hnz ↦ hf j (g j) (hgsupp j hjt) i r hnz
              have hmt0 := hzero m fun j _ r hnz ↦ hm j i r hnz; omega
            · have hp0 : p (i, c) = 0 := by by_contra hnz; exact hc (hf a p hp_mem i c hnz)
              have hma0 : m a (i, c) = 0 := by by_contra hnz; exact hc (hm a i c hnz)
              rw [hp0, hma0]
          have hq_eq : ∑ j ∈ t, g j = ∑ j ∈ t, m j := by
            rw [hp_eq] at hsum_eq; exact add_left_cancel hsum_eq
          exact Prod.ext hp_eq hq_eq
    · intro h; exact absurd hmem₀ h

/-- When `D'` has pairwise disjoint columns, `{diagramMinorProd R D' C | C ≤ D'}` is linearly
independent over any commutative ring `R`. -/
theorem linearIndependent_diagramMinorProd_of_pairwise_disjoint (R : Type*) [CommRing R] {n : ℕ}
    {D' : GridDiagram n} (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (D' j₁) (D' j₂)) :
    LinearIndependent R
      (fun C : {C : GridDiagram n // C.Le D'} ↦ diagramMinorProd R D' C.1) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hsum C₀
  by_cases htriv : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one htriv.symm; exact Subsingleton.elim _ _
  · let m₀ : (Fin n × Fin n) →₀ ℕ :=
      ∑ j : Fin n, diagMonomial (C₀.1 j) (D' j) (C₀.2 j).card_eq
    have hcoeff_C₀ : (diagramMinorProd R D' C₀.1).coeff m₀ = 1 := by
      rw [diagramMinorProd_def, coeff_prod_of_disjoint_col_support hdisj
        (fun j ↦ upperTriangularMinorDet R (C₀.1 j) (D' j))
        (fun j ↦ diagMonomial (C₀.1 j) (D' j) (C₀.2 j).card_eq)
        (fun j p hp i r hpr ↦ (mem_of_mem_support_upperTriangularMinorDet hp hpr).2)
        (fun j i r hmr ↦ by
          rw [diagMonomial_def,
            eval_sum_single_pair (C₀.1 j |>.orderEmbOfFin rfl).injective] at hmr
          obtain ⟨k, _, rfl⟩ := of_not_not fun h ↦ hmr (ite_eq_right h)
          exact Finset.orderEmbOfFin_mem (D' j) (C₀.2 j).card_eq.symm k) Finset.univ]
      exact Finset.prod_eq_one fun j _ ↦ coeff_diagMonomial_upperTriangularMinorDet R (C₀.2 j)
    have hm₀_supp : m₀ ∈ (diagramMinorProd R D' C₀.1).support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff_C₀.symm ▸ htriv)
    have h0 := congrArg (fun p : MvPolynomial (Fin n × Fin n) R ↦ p.coeff m₀) hsum
    rw [coeff_zero_mv, MvPolynomial.coeff_sum, Finset.sum_eq_single C₀] at h0
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, hcoeff_C₀, mul_one] at h0; exact h0
    · intro C _ hne; rw [MvPolynomial.coeff_smul, smul_eq_mul]
      have hnot := Finset.disjoint_left.mp
        (disjoint_support_diagramMinorProd_of_pairwise_disjoint hdisj
          fun h ↦ hne (Subtype.ext h.symm)) hm₀_supp
      rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
    · intro h; exact absurd (Finset.mem_univ C₀) h

/-- Removing columnwise downward-closed prefixes `P j ⊆ D j` whose complements `D j \ P j` are
pairwise disjoint establishes linear independence of `{diagramMinorProd R D C | C ≤ D}` over any
commutative ring `R`. -/
theorem linearIndependent_diagramMinorProd_of_pairwise_disjoint_sdiff (R : Type*) [CommRing R]
    {n : ℕ} {P D : GridDiagram n} (hPD : ∀ j : Fin n, P j ⊆ D j)
    (hP : ∀ j : Fin n, ∀ i ∈ P j, ∀ k ≤ i, k ∈ P j)
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (D j₁ \ P j₁) (D j₂ \ P j₂)) :
    LinearIndependent R
      (fun C : {C : GridDiagram n // C.Le D} ↦ diagramMinorProd R D C.1) := by
  have hP_low : ∀ j : Fin n, IsLowerSet (P j : Set (Fin n)) := fun j a b hab ha ↦
    Finset.mem_coe.mpr (hP j a (Finset.mem_coe.mp ha) b hab)
  let ψ : {C : GridDiagram n // C.Le D} → {C' : GridDiagram n // C'.Le fun j ↦ D j \ P j} :=
    fun C ↦ ⟨fun j ↦ C.1 j \ P j, fun j ↦
      Finset.galeLe_sdiff_of_isLowerSet_of_galeLe (hP_low j) (hPD j) (C.2 j)⟩
  have hψ_inj : Function.Injective ψ := fun C₁ C₂ heq ↦ Subtype.ext <| funext fun j ↦ by
    have hcol : C₁.1 j \ P j = C₂.1 j \ P j := congrFun (congrArg Subtype.val heq) j
    rw [← Finset.union_sdiff_of_subset
        (Finset.subset_of_isLowerSet_of_galeLe (hP_low j) (hPD j) (C₁.2 j)),
      ← Finset.union_sdiff_of_subset
        (Finset.subset_of_isLowerSet_of_galeLe (hP_low j) (hPD j) (C₂.2 j)), hcol]
  have hli_base := (linearIndependent_diagramMinorProd_of_pairwise_disjoint R hdisj).comp ψ hψ_inj
  let S := Finset.univ.sigma P
  let M : (Fin n × Fin n) →₀ ℕ := ∑ x ∈ S, Finsupp.single (x.2, x.2) 1
  have hpref : (∏ j : Fin n, ∏ i ∈ P j,
      (MvPolynomial.X (i, i) : MvPolynomial (Fin n × Fin n) R)) = MvPolynomial.monomial M 1 := by
    rw [← Finset.prod_sigma Finset.univ P fun x ↦ MvPolynomial.X (x.2, x.2)]
    exact prod_X_eq_monomial_sum_single S fun x ↦ (x.2, x.2)
  let mulMap := LinearMap.mulLeft R (MvPolynomial.monomial M (1 : R))
  have hmul_inj : Function.Injective mulMap := fun p q hpq ↦ by
    ext m; have h := congrArg (fun f : MvPolynomial (Fin n × Fin n) R ↦ f.coeff (M + m)) hpq
    simpa only [mulMap, LinearMap.mulLeft_apply, MvPolynomial.coeff_monomial_mul, one_mul] using h
  convert hli_base.map' mulMap (LinearMap.ker_eq_bot.mpr hmul_inj) using 1
  funext C; rw [diagramMinorProd_sdiff_of_isLowerSet R P D C.1 hPD hP C.2, hpref]; rfl

/-- Specialized disjoint-reduced-column criterion: if the reduced columns `reducedColumn (D j)`
are pairwise disjoint, then `{diagramMinorProd R D C | C ≤ D}` is linearly independent over any
commutative ring `R`. -/
theorem linearIndependent_diagramMinorProd_of_pairwise_disjoint_reducedColumn
    (R : Type*) [CommRing R] {n : ℕ} {D : GridDiagram n}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (reducedColumn (D j₁)) (reducedColumn (D j₂))) :
    LinearIndependent R
      (fun C : {C : GridDiagram n // C.Le D} ↦ diagramMinorProd R D C.1) :=
  linearIndependent_diagramMinorProd_of_pairwise_disjoint_sdiff R
    (P := fun j ↦ initialPrefixFinset (D j)) (fun j ↦ initialPrefixFinset_subset (D j))
    (fun j _ hi _ hki ↦ isLowerSet_initialPrefixFinset (D j) hki hi) fun _ _ hne ↦ by
      simpa only [← reducedColumn_eq_sdiff_initialPrefixFinset] using hdisj hne

end DisjointColumnIndependence

end FlaggedWeyl
