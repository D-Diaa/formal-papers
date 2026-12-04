module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.DescentSet
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Quasisymmetric Power-Sum Bases and Symmetric Power-Sum Refinement

Type 1 and Type 2 quasisymmetric power-sum bases $\{\Psi_\alpha\}$ and $\{\Phi_\alpha\}$ of
`NSym.QSym R` over any commutative $\mathbb{Q}$-algebra $R$
(Ballantine–Daugherty–Hicks–Mason–Niese), the power-sum refinement theorem for
`NSym.symWeightToQSym` / `NSym.symToQSym`, symmetric power-sum coordinate extraction via
`NSym.coeffQSymPsi` and `NSym.coeffQSymPhi`, and concrete weight-2 and weight-3 separation
witnesses.

## Main declarations

- **Power-sum transition matrices and bases**: `NSym.coarsenOrderKey`,
  `NSym.psiTransitionMatrix`, `NSym.phiTransitionMatrix`, `NSym.qsymPsi`, `NSym.basisQSymPsi`,
  `NSym.coeffQSymPsi`, `NSym.qsymPhi`, `NSym.basisQSymPhi`, `NSym.coeffQSymPhi`.
- **Refinement and coordinate extraction**: `NSym.symWeightToQSym_stableMsymm_eq_sum_qsymPsi`,
  `NSym.symWeightToQSym_stableMsymm_eq_sum_qsymPhi`,
  `NSym.symWeightToQSym_stablePsumPart_eq_sum_qsymPsi`,
  `NSym.symWeightToQSym_stablePsumPart_eq_sum_qsymPhi`, `NSym.coeffQSymPsi_symWeightToQSym`,
  `NSym.coeffQSymPhi_symWeightToQSym`, `NSym.coeffQSymPsi_symToQSym`, `NSym.coeffQSymPhi_symToQSym`.
- **Weight-2 and weight-3 witnesses**: `NSym.qsymPsi_two`, `NSym.qsymPhi_two`,
  `NSym.qsymPsi_one_one`, `NSym.qsymPhi_one_one`, `NSym.qsymPsi_two_one`, `NSym.qsymPhi_two_one`,
  `NSym.qsymPsi_two_one_ne_qsymPhi_two_one`, `NSym.qsymPsi_two_one_add_one_two_eq_qsymPhi`.
-/

public section

namespace NSym

open Finset

/-! ### Transition Matrices and Type 1 & Type 2 Quasisymmetric Power Sums -/

section PowerSumBases

/-- Total linear order key on strong compositions compatible with coarsening. -/
def coarsenOrderKey (α : List ℕ+) : (ℕ ×ₗ List ℕ+)ᵒᵈ :=
  OrderDual.toDual (toLex (α.length, α))

/-- Definitional expansion of `NSym.coarsenOrderKey`. -/
theorem coarsenOrderKey_def (α : List ℕ+) :
    coarsenOrderKey α = OrderDual.toDual (toLex (α.length, α)) := by
  unfold coarsenOrderKey; rfl

/-- `NSym.coarsenOrderKey` is injective on strong compositions. -/
theorem coarsenOrderKey_injective : Function.Injective coarsenOrderKey := fun _ _ h ↦ by
  rw [coarsenOrderKey_def, coarsenOrderKey_def] at h
  exact congrArg Prod.snd (congrArg ofLex (OrderDual.ofDual.injective h))

/-- Monotonicity of `NSym.coarsenOrderKey` along composition coarsening. -/
theorem coarsenOrderKey_le_of_coarsens {β α : List ℕ+} (h : Coarsens β α) :
    coarsenOrderKey β ≤ coarsenOrderKey α := by
  rw [coarsenOrderKey_def, coarsenOrderKey_def, OrderDual.toDual_le_toDual]
  rcases lt_or_eq_of_le (length_le_of_coarsens h) with hlt | hEq
  · exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)).le
  · rcases h with ⟨S, rfl⟩; have hl := length_coarsenComp β S
    have hle : S.card ≤ β.length := (Finset.card_le_univ S).trans
      ((Fintype.card_fin _).le.trans (Nat.sub_le _ _))
    rw [Finset.card_eq_zero.mp (by omega : S.card = 0), coarsenComp_empty]

/-- Strict reverse key inequality rules out coarsening. -/
theorem not_coarsens_of_coarsenOrderKey_lt {α β : List ℕ+}
    (h : coarsenOrderKey α < coarsenOrderKey β) : ¬ Coarsens β α :=
  fun hc ↦ not_le_of_gt h (coarsenOrderKey_le_of_coarsens hc)

section GenericCoarsenTransition

private noncomputable def coarsenTransitionMatrix {R : Type*} [CommRing R]
    (c : List ℕ+ → List ℕ+ → R) (n : ℕ) :
    Matrix {α : List ℕ+ // α ∈ compsOfWeight n} {α : List ℕ+ // α ∈ compsOfWeight n} R :=
  Matrix.of fun β α ↦ if Coarsens β.1 α.1 then c β.1 α.1 else 0

private lemma blockTriangular_coarsenTransition {R : Type*} [CommRing R]
    (c : List ℕ+ → List ℕ+ → R) (n : ℕ) :
    (coarsenTransitionMatrix c n).BlockTriangular fun α ↦ coarsenOrderKey α.1 :=
  fun _ _ hlt ↦ by rw [coarsenTransitionMatrix, Matrix.of_apply,
    ite_eq_right (not_coarsens_of_coarsenOrderKey_lt hlt)]

private lemma det_coarsenTransition_eq_prod_diag {R : Type*} [CommRing R] [Algebra ℚ R]
    (c : List ℕ+ → List ℕ+ → R) (n : ℕ)
    (hdiag : ∀ α : List ℕ+, c α α =
      algebraMap ℚ R (((α.map PNat.val).prod : ℚ) / (zComp α : ℚ))) :
    (coarsenTransitionMatrix c n).det = ∏ α : {γ : List ℕ+ // γ ∈ compsOfWeight n},
      algebraMap ℚ R (((α.1.map PNat.val).prod : ℚ) / (zComp α.1 : ℚ)) := by
  rw [(blockTriangular_coarsenTransition c n).det,
    Finset.prod_image fun _ _ _ _ hxy ↦ Subtype.ext (coarsenOrderKey_injective hxy)]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  let _ : Unique {γ : {δ : List ℕ+ // δ ∈ compsOfWeight n} //
      coarsenOrderKey γ.1 = coarsenOrderKey α.1} :=
    ⟨⟨⟨α, rfl⟩⟩, fun γ ↦ Subtype.ext (Subtype.ext (coarsenOrderKey_injective γ.2))⟩
  exact (Matrix.det_unique _).trans <| by
    change (if Coarsens α.1 α.1 then c α.1 α.1 else 0) = _
    rw [ite_eq_left (coarsens_refl α.1), hdiag α.1]

private lemma isUnit_det_of_pnatProd_div_zComp {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (M : Matrix {α : List ℕ+ // α ∈ compsOfWeight n} {α : List ℕ+ // α ∈ compsOfWeight n} R)
    (hdet : M.det = ∏ α : {γ : List ℕ+ // γ ∈ compsOfWeight n},
      algebraMap ℚ R (((α.1.map PNat.val).prod : ℚ) / (zComp α.1 : ℚ))) : IsUnit M.det := by
  rw [hdet]; refine Finset.prod_induction _ (fun x : R ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb)
    isUnit_one fun α _ ↦ ?_
  have hnum : (0 : ℚ) < ((α.1.map PNat.val).prod : ℚ) := by
    exact_mod_cast List.prod_pos fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.pos
  have hden : (0 : ℚ) < (zComp α.1 : ℚ) := by exact_mod_cast zComp_pos α.1
  exact (IsUnit.mk0 _ (div_ne_zero hnum.ne' hden.ne')).map (algebraMap ℚ R)

private noncomputable def qsymOfInvTransition {R : Type*} [CommRing R]
    (T : ∀ n : ℕ, Matrix {α : List ℕ+ // α ∈ compsOfWeight n}
      {α : List ℕ+ // α ∈ compsOfWeight n} R) (α : List ℕ+) : QSym R :=
  ∑ γ : {δ : List ℕ+ // δ ∈ compsOfWeight (compWeight α)},
    (T (compWeight α))⁻¹ ⟨α, mem_compsOfWeight_iff.mpr rfl⟩ γ • monomialQSym γ.1

private lemma qsymOfInvTransition_eq_of_weight {R : Type*} [CommRing R]
    (T : ∀ n : ℕ, Matrix {α : List ℕ+ // α ∈ compsOfWeight n}
      {α : List ℕ+ // α ∈ compsOfWeight n} R) {n : ℕ}
    (α : {δ : List ℕ+ // δ ∈ compsOfWeight n}) :
    qsymOfInvTransition T α.1 =
      ∑ γ : {δ : List ℕ+ // δ ∈ compsOfWeight n}, (T n)⁻¹ α γ • monomialQSym γ.1 := by
  rcases α with ⟨α, hα⟩; have hw := mem_compsOfWeight_iff.mp hα; subst hw; rfl

private lemma coeffM_qsymOfInvTransition_eq_zero_of_weight_ne {R : Type*} [CommRing R]
    (T : ∀ n : ℕ, Matrix {α : List ℕ+ // α ∈ compsOfWeight n}
      {α : List ℕ+ // α ∈ compsOfWeight n} R)
    {α β : List ℕ+} (hne : compWeight α ≠ compWeight β) :
    coeffM α (qsymOfInvTransition T β) = 0 := by
  rw [qsymOfInvTransition, map_sum]; refine Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [map_smul, smul_eq_mul, coeffM_monomialQSym]; split_ifs with hEq
  · subst hEq; exact absurd (mem_compsOfWeight_iff.mp γ.2) hne
  · rw [mul_zero]

private lemma monomialQSym_eq_sum_qsymOfInvTransition {R : Type*} [CommRing R]
    (T : ∀ n : ℕ, Matrix {α : List ℕ+ // α ∈ compsOfWeight n}
      {α : List ℕ+ // α ∈ compsOfWeight n} R)
    (hdet : ∀ n, IsUnit (T n).det) (β : List ℕ+) :
    (monomialQSym β : QSym R) =
      ∑ α : {δ : List ℕ+ // δ ∈ compsOfWeight (compWeight β)},
        T (compWeight β) ⟨β, mem_compsOfWeight_iff.mpr rfl⟩ α • qsymOfInvTransition T α.1 := by
  let n := compWeight β
  let β' : {δ : List ℕ+ // δ ∈ compsOfWeight n} := ⟨β, mem_compsOfWeight_iff.mpr rfl⟩
  have hRHS : (∑ α : {δ : List ℕ+ // δ ∈ compsOfWeight n}, T n β' α • qsymOfInvTransition T α.1) =
      ∑ γ : {δ : List ℕ+ // δ ∈ compsOfWeight n},
        (T n * (T n)⁻¹) β' γ • (monomialQSym γ.1 : QSym R) := by
    simp_rw [qsymOfInvTransition_eq_of_weight, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply]
  change (monomialQSym β : QSym R) = _
  rw [hRHS, Matrix.mul_nonsing_inv _ (hdet n)]; symm; rw [Finset.sum_eq_single β']
  · simp [β']
  · intro γ _ hne; rw [Matrix.one_apply_ne hne.symm, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ β') h

private lemma linearIndependent_qsymOfInvTransition {R : Type*} [CommRing R]
    (T : ∀ n : ℕ, Matrix {α : List ℕ+ // α ∈ compsOfWeight n}
      {α : List ℕ+ // α ∈ compsOfWeight n} R)
    (hdet : ∀ n, IsUnit (T n).det) : LinearIndependent R (qsymOfInvTransition T) := by
  rw [linearIndependent_iff]; intro c hc; ext α
  let n := compWeight α; let v : {γ : List ℕ+ // γ ∈ compsOfWeight n} → R := fun γ ↦ c γ.1
  have hvec : Matrix.vecMul v (T n)⁻¹ = 0 := by
    ext γ; rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hcoeff : coeffM γ.1 (Finsupp.linearCombination R (qsymOfInvTransition T) c) = 0 := by
      rw [hc, map_zero]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hcoeff
    simp_rw [map_smul, smul_eq_mul] at hcoeff
    have hcoeffM (β : List ℕ+) (hw : compWeight β = n) :
        coeffM γ.1 (qsymOfInvTransition T β) = (T n)⁻¹ ⟨β, mem_compsOfWeight_iff.mpr hw⟩ γ := by
      rw [qsymOfInvTransition_eq_of_weight T ⟨β, mem_compsOfWeight_iff.mpr hw⟩, map_sum]
      simp_rw [map_smul, smul_eq_mul, coeffM_monomialQSym, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single γ (fun _ _ hne ↦ ite_eq_right (mt Subtype.ext hne))
        (fun h ↦ absurd (Finset.mem_univ γ) h), ite_eq_left rfl]
    have h1 := Finset.sum_subset (f := fun β ↦ c β * coeffM γ.1 (qsymOfInvTransition T β))
      (Finset.subset_union_left (s₂ := compsOfWeight n))
      fun β _ h ↦ by rw [Finsupp.notMem_support_iff.mp h, zero_mul]
    have h2 := Finset.sum_subset (f := fun β ↦ c β * coeffM γ.1 (qsymOfInvTransition T β))
      (Finset.subset_union_right (s₁ := c.support)) fun β _ hnot ↦ by
        have hne : compWeight γ.1 ≠ compWeight β := by
          rw [mem_compsOfWeight_iff.mp γ.2]
          exact fun hw ↦ hnot (mem_compsOfWeight_iff.mpr hw.symm)
        rw [coeffM_qsymOfInvTransition_eq_zero_of_weight_ne T hne, mul_zero]
    rw [← hcoeff, h1, ← h2, ← Finset.sum_attach (compsOfWeight n)
      (fun β ↦ c β * coeffM γ.1 (qsymOfInvTransition T β))]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [hcoeffM β.1 (mem_compsOfWeight_iff.mp β.2)]
  have hmul := congrArg (fun w ↦ Matrix.vecMul w (T n)) hvec
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hdet n), Matrix.vecMul_one,
    Matrix.zero_vecMul] at hmul
  exact congrFun hmul ⟨α, mem_compsOfWeight_iff.mpr rfl⟩

private lemma span_qsymOfInvTransition {R : Type*} [CommRing R]
    (T : ∀ n : ℕ, Matrix {α : List ℕ+ // α ∈ compsOfWeight n}
      {α : List ℕ+ // α ∈ compsOfWeight n} R) (hdet : ∀ n, IsUnit (T n).det) :
    Submodule.span R (Set.range (qsymOfInvTransition T)) = ⊤ := by
  rw [eq_top_iff, ← span_monomialQSym (R := R), Submodule.span_le]; rintro _ ⟨β, rfl⟩
  rw [SetLike.mem_coe, monomialQSym_eq_sum_qsymOfInvTransition T hdet β]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α.1, rfl⟩)

private lemma coord_basis_monomialQSym_coarsen {R : Type*} [CommRing R]
    (c : List ℕ+ → List ℕ+ → R) (hdet : ∀ n, IsUnit (coarsenTransitionMatrix c n).det)
    (b : Module.Basis (List ℕ+) R (QSym R))
    (hb : ∀ α, b α = qsymOfInvTransition (coarsenTransitionMatrix c) α) (α β : List ℕ+) :
    b.coord α (monomialQSym β : QSym R) = if Coarsens β α then c β α else 0 := by
  rw [monomialQSym_eq_sum_qsymOfInvTransition (coarsenTransitionMatrix c) hdet β, map_sum]
  simp_rw [map_smul, smul_eq_mul, ← hb, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases h : compWeight α = compWeight β
  · let α' : {δ : List ℕ+ // δ ∈ compsOfWeight (compWeight β)} := ⟨α, mem_compsOfWeight_iff.mpr h⟩
    rw [Finset.sum_eq_single α' (fun _ _ hne ↦ ite_eq_right (fun hEq ↦ hne (Subtype.ext hEq)) ▸
      mul_zero _) (fun hm ↦ absurd (Finset.mem_univ α') hm)]; simp [α', coarsenTransitionMatrix]
  · rw [ite_eq_right (fun hc ↦ h (compWeight_eq_of_coarsens hc))]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_; split_ifs with hEq
    · exact absurd (hEq ▸ mem_compsOfWeight_iff.mp γ.2) h
    · rw [mul_zero]

private lemma coord_basis_eq_zero_of_coarsen {R : Type*} [CommRing R]
    (b : Module.Basis (List ℕ+) R (QSym R)) (c : List ℕ+ → List ℕ+ → R)
    (hM : ∀ α β : List ℕ+, b.coord α (monomialQSym β : QSym R) =
      if Coarsens β α then c β α else 0)
    {n : ℕ} {g : QSym R} (hg : g ∈ qsymWeightSubmodule R n) {α : List ℕ+}
    (hne : compWeight α ≠ n) : b.coord α g = 0 := by
  rw [eq_sum_coeffM_smul_monomialQSym g, map_sum]; refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [map_smul, smul_eq_mul]; by_cases hw : compWeight β = n
  · rw [hM, ite_eq_right (fun hc ↦ (hw ▸ hne) (compWeight_eq_of_coarsens hc)), mul_zero]
  · rw [hg β hw, zero_mul]

private lemma eq_sum_compsOfWeight_coord_of_coarsen {R : Type*} [CommRing R]
    (b : Module.Basis (List ℕ+) R (QSym R)) (c : List ℕ+ → List ℕ+ → R)
    (hM : ∀ α β : List ℕ+, b.coord α (monomialQSym β : QSym R) =
      if Coarsens β α then c β α else 0)
    {n : ℕ} {g : QSym R} (hg : g ∈ qsymWeightSubmodule R n) :
    g = ∑ α ∈ compsOfWeight n, b.coord α g • b α := by
  conv_lhs => rw [← b.linearCombination_repr g, Finsupp.linearCombination_apply, Finsupp.sum]
  simp_rw [← Module.Basis.coord_apply]
  refine Finset.sum_subset (fun α hα ↦ ?_) fun α _ hnot ↦ ?_
  · rw [Finsupp.mem_support_iff] at hα; rw [mem_compsOfWeight_iff]
    by_contra hne; exact hα (coord_basis_eq_zero_of_coarsen b c hM hg hne)
  · rw [Module.Basis.coord_apply, Finsupp.notMem_support_iff.mp hnot, zero_smul]

private lemma monomialQSym_eq_sum_coarsen_of_transition {R : Type*} [CommRing R]
    (c : List ℕ+ → List ℕ+ → R) (hdet : ∀ n, IsUnit (coarsenTransitionMatrix c n).det)
    (Q : List ℕ+ → QSym R) (hQ : Q = qsymOfInvTransition (coarsenTransitionMatrix c))
    (β : List ℕ+) : (monomialQSym β : QSym R) =
      ∑ α ∈ (compsOfWeight (compWeight β)).filter (fun α ↦ Coarsens β α), c β α • Q α := by
  rw [monomialQSym_eq_sum_qsymOfInvTransition (coarsenTransitionMatrix c) hdet β,
    Finset.sum_filter, ← Finset.sum_attach (compsOfWeight (compWeight β))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [coarsenTransitionMatrix, Matrix.of_apply, ← hQ]; split_ifs with hc <;> [rfl; rw [zero_smul]]

end GenericCoarsenTransition

variable {R : Type*} [CommRing R] [Algebra ℚ R]

variable (R) in
private def psiCoeff (β α : List ℕ+) : R :=
  (-1 : R) ^ (β.length - α.length) *
    algebraMap ℚ R ((coarsenLastPartsProd β α : ℚ) / (zComp α : ℚ))

variable (R) in
private def phiCoeff (β α : List ℕ+) : R :=
  (-1 : R) ^ (β.length - α.length) * algebraMap ℚ R (((α.map PNat.val).prod : ℚ) /
    ((zComp α : ℚ) * (coarsenBlockLengthsProd β α : ℚ)))

variable (R) in
/-- The weight-$n$ Type 1 power-sum transition matrix $M_\beta \mapsto \Psi_\alpha$. -/
noncomputable def psiTransitionMatrix (n : ℕ) :
    Matrix {α : List ℕ+ // α ∈ compsOfWeight n} {α : List ℕ+ // α ∈ compsOfWeight n} R :=
  coarsenTransitionMatrix (psiCoeff R) n

private lemma psiTransitionMatrix_eq_coarsen :
    psiTransitionMatrix R = coarsenTransitionMatrix (psiCoeff R) := rfl

/-- Entry formula for `NSym.psiTransitionMatrix`. -/
theorem psiTransitionMatrix_apply (n : ℕ) (β α : {γ : List ℕ+ // γ ∈ compsOfWeight n}) :
    psiTransitionMatrix R n β α =
      if Coarsens β.1 α.1 then (-1 : R) ^ (β.1.length - α.1.length) *
        algebraMap ℚ R ((coarsenLastPartsProd β.1 α.1 : ℚ) / (zComp α.1 : ℚ)) else 0 := by
  unfold psiTransitionMatrix coarsenTransitionMatrix psiCoeff; rfl

/-- Under `NSym.coarsenOrderKey`, `NSym.psiTransitionMatrix R n` is block upper triangular. -/
theorem blockTriangular_psiTransitionMatrix (n : ℕ) :
    (psiTransitionMatrix R n).BlockTriangular fun α ↦ coarsenOrderKey α.1 :=
  blockTriangular_coarsenTransition (psiCoeff R) n

/-- Determinant of `NSym.psiTransitionMatrix R n`. -/
theorem det_psiTransitionMatrix (n : ℕ) :
    (psiTransitionMatrix R n).det = ∏ α : {γ : List ℕ+ // γ ∈ compsOfWeight n},
      algebraMap ℚ R (((α.1.map PNat.val).prod : ℚ) / (zComp α.1 : ℚ)) :=
  det_coarsenTransition_eq_prod_diag (psiCoeff R) n fun α ↦ by simp [psiCoeff]

/-- `NSym.psiTransitionMatrix R n` has unit determinant. -/
theorem isUnit_det_psiTransitionMatrix (n : ℕ) : IsUnit (psiTransitionMatrix R n).det :=
  isUnit_det_of_pnatProd_div_zComp _ (det_psiTransitionMatrix n)

variable (R) in
/-- The weight-$n$ Type 2 power-sum transition matrix $M_\beta \mapsto \Phi_\alpha$. -/
noncomputable def phiTransitionMatrix (n : ℕ) :
    Matrix {α : List ℕ+ // α ∈ compsOfWeight n} {α : List ℕ+ // α ∈ compsOfWeight n} R :=
  coarsenTransitionMatrix (phiCoeff R) n

private lemma phiTransitionMatrix_eq_coarsen :
    phiTransitionMatrix R = coarsenTransitionMatrix (phiCoeff R) := rfl

/-- Entry formula for `NSym.phiTransitionMatrix`. -/
theorem phiTransitionMatrix_apply (n : ℕ) (β α : {γ : List ℕ+ // γ ∈ compsOfWeight n}) :
    phiTransitionMatrix R n β α =
      if Coarsens β.1 α.1 then (-1 : R) ^ (β.1.length - α.1.length) *
        algebraMap ℚ R (((α.1.map PNat.val).prod : ℚ) /
          ((zComp α.1 : ℚ) * (coarsenBlockLengthsProd β.1 α.1 : ℚ))) else 0 := by
  unfold phiTransitionMatrix coarsenTransitionMatrix phiCoeff; rfl

/-- Under `NSym.coarsenOrderKey`, `NSym.phiTransitionMatrix R n` is block upper triangular. -/
theorem blockTriangular_phiTransitionMatrix (n : ℕ) :
    (phiTransitionMatrix R n).BlockTriangular fun α ↦ coarsenOrderKey α.1 :=
  blockTriangular_coarsenTransition (phiCoeff R) n

/-- Determinant of `NSym.phiTransitionMatrix R n`. -/
theorem det_phiTransitionMatrix (n : ℕ) :
    (phiTransitionMatrix R n).det = ∏ α : {γ : List ℕ+ // γ ∈ compsOfWeight n},
      algebraMap ℚ R (((α.1.map PNat.val).prod : ℚ) / (zComp α.1 : ℚ)) :=
  det_coarsenTransition_eq_prod_diag (phiCoeff R) n fun α ↦ by simp [phiCoeff]

/-- `NSym.phiTransitionMatrix R n` has unit determinant. -/
theorem isUnit_det_phiTransitionMatrix (n : ℕ) : IsUnit (phiTransitionMatrix R n).det :=
  isUnit_det_of_pnatProd_div_zComp _ (det_phiTransitionMatrix n)

/-- The Type 1 quasisymmetric power sum $\Psi_\alpha \in \mathrm{QSym}(R)$. -/
noncomputable def qsymPsi (α : List ℕ+) : QSym R := qsymOfInvTransition (psiTransitionMatrix R) α

/-- Definitional expansion of `NSym.qsymPsi`. -/
theorem qsymPsi_def (α : List ℕ+) :
    (qsymPsi α : QSym R) = ∑ γ : {δ : List ℕ+ // δ ∈ compsOfWeight (compWeight α)},
      (psiTransitionMatrix R (compWeight α))⁻¹ ⟨α, mem_compsOfWeight_iff.mpr rfl⟩ γ •
        monomialQSym γ.1 := by unfold qsymPsi qsymOfInvTransition; rfl

private lemma qsymPsi_eq : (qsymPsi (R := R)) = qsymOfInvTransition (psiTransitionMatrix R) :=
  funext fun _ ↦ by unfold qsymPsi; rfl

/-- `NSym.qsymPsi α` belongs to `NSym.qsymWeightSubmodule R (compWeight α)`. -/
theorem qsymPsi_mem_qsymWeightSubmodule (α : List ℕ+) :
    (qsymPsi α : QSym R) ∈ qsymWeightSubmodule R (compWeight α) := fun _ hne ↦ by
  rw [qsymPsi_eq]; exact coeffM_qsymOfInvTransition_eq_zero_of_weight_ne _ hne

/-- **BDHMN monomial-to-Type-1-power-sum expansion**. -/
theorem monomialQSym_eq_sum_qsymPsi (β : List ℕ+) :
    (monomialQSym β : QSym R) =
      ∑ α ∈ (compsOfWeight (compWeight β)).filter (fun α ↦ Coarsens β α),
        ((-1 : R) ^ (β.length - α.length) *
          algebraMap ℚ R ((coarsenLastPartsProd β α : ℚ) / (zComp α : ℚ))) •
          (qsymPsi α : QSym R) :=
  monomialQSym_eq_sum_coarsen_of_transition (psiCoeff R)
    (isUnit_det_psiTransitionMatrix (R := R)) qsymPsi qsymPsi_eq β

/-- The Type 1 power sums $\{\Psi_\alpha\}$ are $R$-linearly independent in `QSym R`. -/
theorem linearIndependent_qsymPsi : LinearIndependent R (qsymPsi (R := R)) := by
  rw [qsymPsi_eq]
  exact linearIndependent_qsymOfInvTransition _ (isUnit_det_psiTransitionMatrix (R := R))

/-- The Type 1 power sums $\{\Psi_\alpha\}$ span `QSym R`. -/
theorem span_qsymPsi : Submodule.span R (Set.range (qsymPsi (R := R))) = ⊤ := by
  rw [qsymPsi_eq]; exact span_qsymOfInvTransition _ (isUnit_det_psiTransitionMatrix (R := R))

variable (R) in
/-- The Type 1 quasisymmetric power-sum $R$-module basis $\{\Psi_\alpha\}$ of `QSym R`. -/
noncomputable def basisQSymPsi : Module.Basis (List ℕ+) R (QSym R) :=
  Module.Basis.mk (linearIndependent_qsymPsi (R := R)) (le_of_eq (span_qsymPsi (R := R)).symm)

@[simp] theorem basisQSymPsi_apply (α : List ℕ+) : basisQSymPsi R α = qsymPsi α := by
  unfold basisQSymPsi; rw [Module.Basis.coe_mk]

/-- The $R$-linear coordinate functional of $\Psi_\alpha$ in `QSym R`. -/
noncomputable def coeffQSymPsi (α : List ℕ+) : QSym R →ₗ[R] R := (basisQSymPsi R).coord α

/-- Definitional expansion of `NSym.coeffQSymPsi`. -/
theorem coeffQSymPsi_def (α : List ℕ+) : coeffQSymPsi (R := R) α = (basisQSymPsi R).coord α := by
  unfold coeffQSymPsi; rfl

@[simp] theorem coeffQSymPsi_qsymPsi (α β : List ℕ+) :
    coeffQSymPsi α (qsymPsi β : QSym R) = if β = α then 1 else 0 := by
  rw [coeffQSymPsi_def, ← basisQSymPsi_apply (R := R) β, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

/-- Extracting the `Ψ_α`-coordinate of `monomialQSym β`. -/
theorem coeffQSymPsi_monomialQSym (α β : List ℕ+) :
    coeffQSymPsi α (monomialQSym β : QSym R) =
      if Coarsens β α then (-1 : R) ^ (β.length - α.length) *
        algebraMap ℚ R ((coarsenLastPartsProd β α : ℚ) / (zComp α : ℚ)) else 0 := by
  rw [coeffQSymPsi_def]; exact coord_basis_monomialQSym_coarsen (psiCoeff R)
    (isUnit_det_psiTransitionMatrix (R := R)) (basisQSymPsi R)
    (fun γ ↦ by rw [basisQSymPsi_apply, qsymPsi_eq, psiTransitionMatrix_eq_coarsen]) α β

/-- `NSym.coeffQSymPsi α g` vanishes for weight-$n$ elements `g` whenever `compWeight α ≠ n`. -/
theorem coeffQSymPsi_eq_zero_of_weight_ne {n : ℕ} {g : QSym R} (hg : g ∈ qsymWeightSubmodule R n)
    {α : List ℕ+} (hne : compWeight α ≠ n) : coeffQSymPsi α g = 0 := by
  rw [coeffQSymPsi_def]; exact coord_basis_eq_zero_of_coarsen (basisQSymPsi R) (psiCoeff R)
    (fun γ δ ↦ by
      simpa only [coeffQSymPsi_def, psiCoeff] using coeffQSymPsi_monomialQSym γ δ) hg hne

/-- Weight-$n$ expansion of any `g ∈ qsymWeightSubmodule R n` in the `qsymPsi` basis. -/
theorem eq_sum_compsOfWeight_coeffQSymPsi_smul_qsymPsi {n : ℕ} {g : QSym R}
    (hg : g ∈ qsymWeightSubmodule R n) :
    g = ∑ α ∈ compsOfWeight n, coeffQSymPsi α g • qsymPsi α := by
  simp_rw [coeffQSymPsi_def, ← basisQSymPsi_apply (R := R)]
  exact eq_sum_compsOfWeight_coord_of_coarsen (basisQSymPsi R) (psiCoeff R)
    (fun γ δ ↦ by simpa only [coeffQSymPsi_def, psiCoeff] using coeffQSymPsi_monomialQSym γ δ) hg

/-- The Type 2 quasisymmetric power sum $\Phi_\alpha \in \mathrm{QSym}(R)$. -/
noncomputable def qsymPhi (α : List ℕ+) : QSym R := qsymOfInvTransition (phiTransitionMatrix R) α

/-- Definitional expansion of `NSym.qsymPhi`. -/
theorem qsymPhi_def (α : List ℕ+) :
    (qsymPhi α : QSym R) = ∑ γ : {δ : List ℕ+ // δ ∈ compsOfWeight (compWeight α)},
      (phiTransitionMatrix R (compWeight α))⁻¹ ⟨α, mem_compsOfWeight_iff.mpr rfl⟩ γ •
        monomialQSym γ.1 := by unfold qsymPhi qsymOfInvTransition; rfl

private lemma qsymPhi_eq : (qsymPhi (R := R)) = qsymOfInvTransition (phiTransitionMatrix R) :=
  funext fun _ ↦ by unfold qsymPhi; rfl

/-- `NSym.qsymPhi α` belongs to `NSym.qsymWeightSubmodule R (compWeight α)`. -/
theorem qsymPhi_mem_qsymWeightSubmodule (α : List ℕ+) :
    (qsymPhi α : QSym R) ∈ qsymWeightSubmodule R (compWeight α) := fun _ hne ↦ by
  rw [qsymPhi_eq]; exact coeffM_qsymOfInvTransition_eq_zero_of_weight_ne _ hne

/-- **BDHMN monomial-to-Type-2-power-sum expansion**. -/
theorem monomialQSym_eq_sum_qsymPhi (β : List ℕ+) :
    (monomialQSym β : QSym R) =
      ∑ α ∈ (compsOfWeight (compWeight β)).filter (fun α ↦ Coarsens β α),
        ((-1 : R) ^ (β.length - α.length) * algebraMap ℚ R (((α.map PNat.val).prod : ℚ) /
          ((zComp α : ℚ) * (coarsenBlockLengthsProd β α : ℚ)))) • (qsymPhi α : QSym R) :=
  monomialQSym_eq_sum_coarsen_of_transition (phiCoeff R)
    (isUnit_det_phiTransitionMatrix (R := R)) qsymPhi qsymPhi_eq β

/-- The Type 2 power sums $\{\Phi_\alpha\}$ are $R$-linearly independent in `QSym R`. -/
theorem linearIndependent_qsymPhi : LinearIndependent R (qsymPhi (R := R)) := by
  rw [qsymPhi_eq]
  exact linearIndependent_qsymOfInvTransition _ (isUnit_det_phiTransitionMatrix (R := R))

/-- The Type 2 power sums $\{\Phi_\alpha\}$ span `QSym R`. -/
theorem span_qsymPhi : Submodule.span R (Set.range (qsymPhi (R := R))) = ⊤ := by
  rw [qsymPhi_eq]; exact span_qsymOfInvTransition _ (isUnit_det_phiTransitionMatrix (R := R))

variable (R) in
/-- The Type 2 quasisymmetric power-sum $R$-module basis $\{\Phi_\alpha\}$ of `QSym R`. -/
noncomputable def basisQSymPhi : Module.Basis (List ℕ+) R (QSym R) :=
  Module.Basis.mk (linearIndependent_qsymPhi (R := R)) (le_of_eq (span_qsymPhi (R := R)).symm)

@[simp] theorem basisQSymPhi_apply (α : List ℕ+) : basisQSymPhi R α = qsymPhi α := by
  unfold basisQSymPhi; rw [Module.Basis.coe_mk]

/-- The $R$-linear coordinate functional of $\Phi_\alpha$ in `QSym R`. -/
noncomputable def coeffQSymPhi (α : List ℕ+) : QSym R →ₗ[R] R := (basisQSymPhi R).coord α

/-- Definitional expansion of `NSym.coeffQSymPhi`. -/
theorem coeffQSymPhi_def (α : List ℕ+) : coeffQSymPhi (R := R) α = (basisQSymPhi R).coord α := by
  unfold coeffQSymPhi; rfl

@[simp] theorem coeffQSymPhi_qsymPhi (α β : List ℕ+) :
    coeffQSymPhi α (qsymPhi β : QSym R) = if β = α then 1 else 0 := by
  rw [coeffQSymPhi_def, ← basisQSymPhi_apply (R := R) β, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

/-- Extracting the `Φ_α`-coordinate of `monomialQSym β`. -/
theorem coeffQSymPhi_monomialQSym (α β : List ℕ+) :
    coeffQSymPhi α (monomialQSym β : QSym R) =
      if Coarsens β α then (-1 : R) ^ (β.length - α.length) *
        algebraMap ℚ R (((α.map PNat.val).prod : ℚ) /
          ((zComp α : ℚ) * (coarsenBlockLengthsProd β α : ℚ))) else 0 := by
  rw [coeffQSymPhi_def]; exact coord_basis_monomialQSym_coarsen (phiCoeff R)
    (isUnit_det_phiTransitionMatrix (R := R)) (basisQSymPhi R)
    (fun γ ↦ by rw [basisQSymPhi_apply, qsymPhi_eq, phiTransitionMatrix_eq_coarsen]) α β

/-- `NSym.coeffQSymPhi α g` vanishes for weight-$n$ elements `g` whenever `compWeight α ≠ n`. -/
theorem coeffQSymPhi_eq_zero_of_weight_ne {n : ℕ} {g : QSym R} (hg : g ∈ qsymWeightSubmodule R n)
    {α : List ℕ+} (hne : compWeight α ≠ n) : coeffQSymPhi α g = 0 := by
  rw [coeffQSymPhi_def]; exact coord_basis_eq_zero_of_coarsen (basisQSymPhi R) (phiCoeff R)
    (fun γ δ ↦ by
      simpa only [coeffQSymPhi_def, phiCoeff] using coeffQSymPhi_monomialQSym γ δ) hg hne

/-- Weight-$n$ expansion of any `g ∈ qsymWeightSubmodule R n` in the `qsymPhi` basis. -/
theorem eq_sum_compsOfWeight_coeffQSymPhi_smul_qsymPhi {n : ℕ} {g : QSym R}
    (hg : g ∈ qsymWeightSubmodule R n) :
    g = ∑ α ∈ compsOfWeight n, coeffQSymPhi α g • qsymPhi α := by
  simp_rw [coeffQSymPhi_def, ← basisQSymPhi_apply (R := R)]
  exact eq_sum_compsOfWeight_coord_of_coarsen (basisQSymPhi R) (phiCoeff R)
    (fun γ δ ↦ by simpa only [coeffQSymPhi_def, phiCoeff] using coeffQSymPhi_monomialQSym γ δ) hg

end PowerSumBases

/-! ### Power-Sum Refinement Theorem and Symmetric Coordinate Extraction -/

section PowerSumRefinement

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma list_prod_ofFn_local {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    (List.ofFn f).prod = ∏ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private lemma hallInner_sortComp_eq {n : ℕ} {α : List ℕ+} (hw : compWeight α = n)
    (μ : n.Partition) (S : Type*) [CommRing S] :
    TauCeti.SymmetricFunction.hallInner S
      (DirectSum.of _ (compWeight α) (TauCeti.stablePsumPartBases S (sortComp α)))
      (DirectSum.of _ n (TauCeti.stableMsymm S μ)) =
    TauCeti.stableHallInner S n
      (TauCeti.stablePsumPartBases S (Equiv.cast (congrArg Nat.Partition hw) (sortComp α)))
      (TauCeti.stableMsymm S μ) := by
  have hc : ∀ (m : ℕ) (hm : m = n) (lam : m.Partition),
      TauCeti.SymmetricFunction.hallInner S (DirectSum.of _ m (TauCeti.stablePsumPartBases S lam))
        (DirectSum.of _ n (TauCeti.stableMsymm S μ)) = TauCeti.stableHallInner S n
        (TauCeti.stablePsumPartBases S (Equiv.cast (congrArg Nat.Partition hm) lam))
        (TauCeti.stableMsymm S μ) := by
    rintro _ rfl _; exact TauCeti.SymmetricFunction.hallInner_of_same _ _ _
  exact hc (compWeight α) hw (sortComp α)

private lemma hallInner_stablePsumPart_stableMsymm_baseChange {n : ℕ} (ρ μ : n.Partition) :
    algebraMap ℚ R (TauCeti.stableHallInner ℚ n
        (TauCeti.stablePsumPartBases ℚ ρ) (TauCeti.stableMsymm ℚ μ)) =
      TauCeti.stableHallInner R n (TauCeti.stablePsumPartBases R ρ) (TauCeti.stableMsymm R μ) := by
  rw [stableHallInner_stablePsumPart_stableMsymm_getLast (R := ℚ)
      (sortComp_partitionToComp_parts ρ),
    stableHallInner_stablePsumPart_stableMsymm_getLast (R := R)
      (sortComp_partitionToComp_parts ρ), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp

private lemma pow_sum_eq_prod_pow {M : Type*} [CommMonoid M] {ι : Type*}
    (a : M) (s : Finset ι) (f : ι → ℕ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]

private lemma coarsen_length_sub {α : List ℕ+} (Γ : ∀ _i : Fin α.length, List ℕ+)
    (hΓ : ∀ i, compWeight (Γ i) = (α[i]).val) :
    (List.ofFn Γ).flatten.length - α.length = ∑ i : Fin α.length, ((Γ i).length - 1) := by
  have hlen : (List.ofFn Γ).flatten.length = ∑ i : Fin α.length, (Γ i).length := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; rfl
  have hsum : (∑ i : Fin α.length, ((Γ i).length - 1)) + α.length =
      ∑ i : Fin α.length, (Γ i).length := by
    calc (∑ i : Fin α.length, ((Γ i).length - 1)) + α.length
        = (∑ i : Fin α.length, ((Γ i).length - 1)) + ∑ _i : Fin α.length, 1 := by simp
      _ = ∑ i : Fin α.length, (((Γ i).length - 1) + 1) := by rw [Finset.sum_add_distrib]
      _ = ∑ i : Fin α.length, (Γ i).length :=
        Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel <| List.length_pos_iff.mpr fun h0 ↦ by
          have hw := hΓ i; rw [h0, compWeight_nil] at hw; exact (α[i]).pos.ne' hw.symm
  omega

omit [Algebra ℚ R] in
private lemma sum_coarsen_filter_eq_piFinset {n : ℕ} {α : List ℕ+} (hα : α ∈ compsOfWeight n)
    (μ : n.Partition) (f : List ℕ+ → R) :
    (∑ β ∈ (compsOfWeight n).filter (fun β ↦ Coarsens β α ∧ (sortComp β).parts = μ.parts), f β) =
      ∑ Γ ∈ (Fintype.piFinset fun i : Fin α.length ↦ compsOfWeight (α[i]).val).filter
        (fun Γ ↦ Multiset.ofList (((List.ofFn Γ).flatten).map PNat.val) = μ.parts),
        f (List.ofFn Γ).flatten := by
  have hw := mem_compsOfWeight_iff.mp hα; symm
  refine Finset.sum_bij (fun Γ _ ↦ (List.ofFn Γ).flatten) (fun Γ hΓ ↦ ?_)
    (fun Γ₁ hΓ₁ Γ₂ hΓ₂ hEq ↦ ?_) (fun β hβ ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter] at hΓ ⊢
    have h1 := mem_compsOfWeight_iff.mp (coarsenBlocksEquiv α ⟨Γ, hΓ.1⟩).2.1
    have h2 := (coarsenBlocksEquiv α ⟨Γ, hΓ.1⟩).2.2
    rw [coarsenBlocksEquiv_apply] at h1 h2
    exact ⟨mem_compsOfWeight_iff.mpr (hw ▸ h1), h2, by rw [sortComp_parts]; exact hΓ.2⟩
  · rw [Finset.mem_filter] at hΓ₁ hΓ₂
    exact congrArg Subtype.val ((coarsenBlocksEquiv α).injective
      (Subtype.ext (by simpa only [coarsenBlocksEquiv_apply] using hEq) :
        coarsenBlocksEquiv α ⟨Γ₁, hΓ₁.1⟩ = coarsenBlocksEquiv α ⟨Γ₂, hΓ₂.1⟩))
  · rw [Finset.mem_filter] at hβ; let Γ₀ := (coarsenBlocksEquiv α).symm ⟨β, hw ▸ hβ.1, hβ.2.1⟩
    have hflat : (List.ofFn Γ₀.1).flatten = β := by
      simpa only [coarsenBlocksEquiv_apply] using
        congrArg Subtype.val ((coarsenBlocksEquiv α).apply_symm_apply ⟨β, hw ▸ hβ.1, hβ.2.1⟩)
    exact ⟨Γ₀.1, Finset.mem_filter.mpr
      ⟨Γ₀.2, by rw [hflat, ← sortComp_parts]; exact hβ.2.2⟩, hflat⟩

private lemma psi_block_sum_eq_hallInner {n : ℕ} {α : List ℕ+} (hα : α ∈ compsOfWeight n)
    (μ : n.Partition) :
    (∑ β ∈ (compsOfWeight n).filter (fun β ↦ Coarsens β α ∧ (sortComp β).parts = μ.parts),
      psiCoeff R β α) = algebraMap ℚ R (1 / (zComp α : ℚ)) * TauCeti.stableHallInner R n
        (TauCeti.stablePsumPartBases R (Equiv.cast (congrArg Nat.Partition
          (mem_compsOfWeight_iff.mp hα)) (sortComp α))) (TauCeti.stableMsymm R μ) := by
  have hw := mem_compsOfWeight_iff.mp hα; rw [sum_coarsen_filter_eq_piFinset hα μ]
  have hterm :
      ∀ Γ ∈ (Fintype.piFinset fun i : Fin α.length ↦ compsOfWeight (α[i]).val).filter
        (fun Γ ↦ Multiset.ofList (((List.ofFn Γ).flatten).map PNat.val) = μ.parts),
        psiCoeff R (List.ofFn Γ).flatten α = algebraMap ℚ R (1 / (zComp α : ℚ)) *
          ∏ i : Fin α.length, (-1 : R) ^ ((Γ i).length - 1) *
            ((if h : Γ i = [] then 0 else ((Γ i).getLast h).val : ℕ) : R) := fun Γ hΓ ↦ by
    have hΓw : ∀ i, compWeight (Γ i) = (α[i]).val := fun i ↦
      mem_compsOfWeight_iff.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hΓ).1 i)
    unfold psiCoeff
    rw [coarsenLastPartsProd_of_flatten Γ hΓw, coarsen_length_sub Γ hΓw, pow_sum_eq_prod_pow,
      Finset.prod_mul_distrib, div_eq_mul_inv, one_div, map_mul, Nat.cast_prod, map_prod]
    simp only [map_natCast]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← stableHallInner_stablePsumPart_stableMsymm_getLast
      (TauCeti.parts_equivCast hw (sortComp α)).symm]

private lemma phi_block_sum_eq_hallInner {n : ℕ} {α : List ℕ+} (hα : α ∈ compsOfWeight n)
    (μ : n.Partition) :
    (∑ β ∈ (compsOfWeight n).filter (fun β ↦ Coarsens β α ∧ (sortComp β).parts = μ.parts),
      phiCoeff R β α) = algebraMap ℚ R (1 / (zComp α : ℚ)) * TauCeti.stableHallInner R n
        (TauCeti.stablePsumPartBases R (Equiv.cast (congrArg Nat.Partition
          (mem_compsOfWeight_iff.mp hα)) (sortComp α))) (TauCeti.stableMsymm R μ) := by
  have hw := mem_compsOfWeight_iff.mp hα; rw [sum_coarsen_filter_eq_piFinset hα μ]
  have hα_prod : (α.map PNat.val).prod = ∏ i : Fin α.length, (α[i]).val := by
    rw [← list_prod_ofFn_local (fun i : Fin α.length ↦ (α[i]).val)]
    exact congrArg List.prod (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)
  have hterm :
      ∀ Γ ∈ (Fintype.piFinset fun i : Fin α.length ↦ compsOfWeight (α[i]).val).filter
        (fun Γ ↦ Multiset.ofList (((List.ofFn Γ).flatten).map PNat.val) = μ.parts),
        phiCoeff R (List.ofFn Γ).flatten α = algebraMap ℚ R (1 / (zComp α : ℚ)) *
          ∏ i : Fin α.length, algebraMap ℚ R ((-1 : ℚ) ^ ((Γ i).length - 1) * ((α[i]).val : ℚ) /
            ((Γ i).length : ℚ)) := fun Γ hΓ ↦ by
    have hΓw : ∀ i, compWeight (Γ i) = (α[i]).val := fun i ↦
      mem_compsOfWeight_iff.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hΓ).1 i)
    unfold phiCoeff
    rw [coarsenBlockLengthsProd_of_flatten Γ hΓw, coarsen_length_sub Γ hΓw, hα_prod,
      ← map_prod (algebraMap ℚ R), Nat.cast_prod, Nat.cast_prod,
      show (-1 : R) ^ (∑ i : Fin α.length, ((Γ i).length - 1)) =
        algebraMap ℚ R ((-1 : ℚ) ^ (∑ i : Fin α.length, ((Γ i).length - 1))) by simp,
      ← map_mul, ← map_mul]; congr 1
    rw [pow_sum_eq_prod_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← stableHallInner_stablePsumPart_stableMsymm (R := R)
      (TauCeti.parts_equivCast hw (sortComp α)).symm]

private lemma symWeightToQSym_stableMsymm_of_expansion (Q : List ℕ+ → QSym R)
    (c : List ℕ+ → List ℕ+ → R)
    (hM : ∀ β : List ℕ+, (monomialQSym β : QSym R) =
      ∑ α ∈ (compsOfWeight (compWeight β)).filter (fun α ↦ Coarsens β α), c β α • Q α)
    {n : ℕ} (μ : n.Partition)
    (hsum : ∀ {α : List ℕ+} (hα : α ∈ compsOfWeight n),
      (∑ β ∈ (compsOfWeight n).filter (fun β ↦ Coarsens β α ∧ (sortComp β).parts = μ.parts),
        c β α) = algebraMap ℚ R (1 / (zComp α : ℚ)) * TauCeti.stableHallInner R n
          (TauCeti.stablePsumPartBases R (Equiv.cast (congrArg Nat.Partition
            (mem_compsOfWeight_iff.mp hα)) (sortComp α))) (TauCeti.stableMsymm R μ)) :
    symWeightToQSym R n (TauCeti.stableMsymm R μ) =
      ∑ α ∈ compsOfWeight n, algebraMap ℚ R (TauCeti.SymmetricFunction.hallInner ℚ
        (DirectSum.of _ (compWeight α) (TauCeti.stablePsumPartBases ℚ (sortComp α)))
        (DirectSum.of _ n (TauCeti.stableMsymm ℚ μ)) / (zComp α : ℚ)) • Q α := by
  rw [symWeightToQSym_stableMsymm]; simp_rw [hM]
  have hrew :
      (∑ β ∈ (compsOfWeight n).filter (fun β ↦ Multiset.ofList (β.map PNat.val) = μ.parts),
        ∑ α ∈ (compsOfWeight (compWeight β)).filter (fun α ↦ Coarsens β α), c β α • Q α) =
      ∑ β ∈ compsOfWeight n, ∑ α ∈ compsOfWeight n,
        (if (sortComp β).parts = μ.parts ∧ Coarsens β α then c β α • Q α else 0) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [Finset.sum_filter, sortComp_parts, mem_compsOfWeight_iff.mp hβ]
    by_cases hμ : Multiset.ofList (β.map PNat.val) = μ.parts <;> simp [hμ]
  rw [hrew, Finset.sum_comm, ← Finset.sum_attach (compsOfWeight n)]
  symm; rw [← Finset.sum_attach (compsOfWeight n)]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hw := mem_compsOfWeight_iff.mp α.2
  have hinner :
      (∑ β ∈ compsOfWeight n,
        if (sortComp β).parts = μ.parts ∧ Coarsens β α.1 then c β α.1 • Q α.1 else 0) =
      (∑ β ∈ (compsOfWeight n).filter (fun β ↦ Coarsens β α.1 ∧ (sortComp β).parts = μ.parts),
        c β α.1) • Q α.1 := by
    rw [Finset.sum_smul, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [and_comm]
  rw [hinner, hsum α.2, hallInner_sortComp_eq hw, div_eq_mul_one_div, mul_comm, map_mul,
    hallInner_stablePsumPart_stableMsymm_baseChange]

private lemma symWeightToQSym_stablePsumPart_of_msymm_expansion {n : ℕ} (Q : List ℕ+ → QSym R)
    (hmsymm : ∀ μ : n.Partition, symWeightToQSym R n (TauCeti.stableMsymm R μ) =
      ∑ α ∈ compsOfWeight n, algebraMap ℚ R (TauCeti.SymmetricFunction.hallInner ℚ
        (DirectSum.of _ (compWeight α) (TauCeti.stablePsumPartBases ℚ (sortComp α)))
        (DirectSum.of _ n (TauCeti.stableMsymm ℚ μ)) / (zComp α : ℚ)) • Q α)
    (lam : n.Partition) :
    symWeightToQSym R n (TauCeti.stablePsumPartBases R lam) =
      ∑ α ∈ (compsOfWeight n).filter (fun α ↦ (sortComp α).parts = lam.parts), Q α := by
  conv_lhs => rw [← (TauCeti.stableMsymmBasis R n).sum_repr (TauCeti.stablePsumPartBases R lam)]
  simp only [TauCeti.stableMsymmBasis_apply, map_sum, map_smul, hmsymm, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_attach (compsOfWeight n), Finset.sum_filter,
    ← Finset.sum_attach (compsOfWeight n)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hw := mem_compsOfWeight_iff.mp α.2
  let ρ : n.Partition := Equiv.cast (congrArg Nat.Partition hw) (sortComp α.1)
  have hterm : (∑ μ : n.Partition,
      (TauCeti.stableMsymmBasis R n).repr (TauCeti.stablePsumPartBases R lam) μ *
        algebraMap ℚ R (TauCeti.SymmetricFunction.hallInner ℚ
          (DirectSum.of _ (compWeight α.1) (TauCeti.stablePsumPartBases ℚ (sortComp α.1)))
          (DirectSum.of _ n (TauCeti.stableMsymm ℚ μ)) / (zComp α.1 : ℚ))) =
      algebraMap ℚ R (1 / (zComp α.1 : ℚ)) * TauCeti.stableHallInner R n
        (TauCeti.stablePsumPartBases R ρ) (TauCeti.stablePsumPartBases R lam) := by
    have hinner (μ : n.Partition) : algebraMap ℚ R (TauCeti.SymmetricFunction.hallInner ℚ
        (DirectSum.of _ (compWeight α.1) (TauCeti.stablePsumPartBases ℚ (sortComp α.1)))
        (DirectSum.of _ n (TauCeti.stableMsymm ℚ μ)) / (zComp α.1 : ℚ)) =
        algebraMap ℚ R (1 / (zComp α.1 : ℚ)) * TauCeti.stableHallInner R n
          (TauCeti.stablePsumPartBases R ρ) (TauCeti.stableMsymm R μ) := by
      rw [hallInner_sortComp_eq hw, div_eq_mul_one_div, mul_comm, map_mul,
        hallInner_stablePsumPart_stableMsymm_baseChange]
    simp_rw [hinner, mul_left_comm, ← Finset.mul_sum]; congr 1
    conv_rhs => rw [← (TauCeti.stableMsymmBasis R n).sum_repr (TauCeti.stablePsumPartBases R lam)]
    simp only [TauCeti.stableMsymmBasis_apply, map_sum, LinearMap.map_smul_of_tower, smul_eq_mul]
  rw [← Finset.sum_smul, hterm, TauCeti.stableHallInner_stablePsumPart]
  have hpart : (sortComp α.1).parts = lam.parts ↔ ρ = lam := by
    rw [← TauCeti.parts_equivCast hw]; exact ⟨Nat.Partition.ext, congrArg Nat.Partition.parts⟩
  have hz : (TauCeti.zPart ρ : ℚ) = (zComp α.1 : ℚ) := by
    rw [zComp_def]; exact congrArg Nat.cast (TauCeti.zPart_congr (TauCeti.parts_equivCast hw _))
  by_cases hp : (sortComp α.1).parts = lam.parts
  · rw [ite_eq_left hp, ite_eq_left (hpart.mp hp), ← map_natCast (algebraMap ℚ R), hz, ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (zComp_pos α.1).ne'), map_one, one_smul]
  · rw [ite_eq_right hp, ite_eq_right (mt hpart.mpr hp), mul_zero, zero_smul]

private lemma coord_symWeightToQSym_of_psum_expansion {n : ℕ}
    (b : Module.Basis (List ℕ+) R (QSym R))
    (hpsum : ∀ lam : n.Partition, symWeightToQSym R n (TauCeti.stablePsumPartBases R lam) =
      ∑ α ∈ (compsOfWeight n).filter (fun α ↦ (sortComp α).parts = lam.parts), b α)
    (f : TauCeti.stableSymmetricSubmodule R n) {α : List ℕ+} (hα : compWeight α = n) :
    b.coord α (symWeightToQSym R n f) = (TauCeti.stablePsumBasis R n).repr f
      (Equiv.cast (congrArg Nat.Partition hα) (sortComp α)) := by
  let ρ : n.Partition := Equiv.cast (congrArg Nat.Partition hα) (sortComp α)
  conv_lhs => rw [← (TauCeti.stablePsumBasis R n).sum_repr f]
  simp only [TauCeti.stablePsumBasis_apply, map_sum, map_smul, smul_eq_mul, hpsum,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hsum_lam (lam : n.Partition) :
      (∑ β ∈ (compsOfWeight n).filter (fun β ↦ (sortComp β).parts = lam.parts),
        (if β = α then (1 : R) else 0)) = if ρ = lam then 1 else 0 := by
    have heqv : ρ = lam ↔ (sortComp α).parts = lam.parts := by
      rw [← TauCeti.parts_equivCast hα]; exact ⟨congrArg Nat.Partition.parts, Nat.Partition.ext⟩
    by_cases hρ : ρ = lam
    · rw [ite_eq_left hρ, Finset.sum_eq_single α (fun _ _ hne ↦ ite_eq_right hne)
        (fun h ↦ absurd (Finset.mem_filter.mpr ⟨mem_compsOfWeight_iff.mpr hα, heqv.mp hρ⟩) h),
        ite_eq_left rfl]
    · rw [ite_eq_right hρ]; refine Finset.sum_eq_zero fun β hβ ↦ ?_; split_ifs with hEq
      · subst hEq; exact absurd (heqv.mpr (Finset.mem_filter.mp hβ).2) hρ
      · rfl
  simp_rw [hsum_lam, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ρ (fun _ _ hne ↦ ite_eq_right hne.symm)
    (fun h ↦ absurd (Finset.mem_univ ρ) h), ite_eq_left rfl]

private lemma coord_symToQSym_of (b : Module.Basis (List ℕ+) R (QSym R))
    (h1 : ∀ (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n) (α : List ℕ+)
      (hα : compWeight α = n), b.coord α (symWeightToQSym R n f) =
        (TauCeti.stablePsumBasis R n).repr f
          (Equiv.cast (congrArg Nat.Partition hα) (sortComp α)))
    (h2 : ∀ (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n) (α : List ℕ+),
      compWeight α ≠ n → b.coord α (symWeightToQSym R n f) = 0)
    (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n) (α : List ℕ+) :
    b.coord α (symToQSym R (DirectSum.of _ n f)) =
      if hα : compWeight α = n then (TauCeti.stablePsumBasis R n).repr f
        (Equiv.cast (congrArg Nat.Partition hα) (sortComp α)) else 0 := by
  rw [symToQSym_of]; by_cases hα : compWeight α = n
  · rw [dite_eq_left hα]; exact h1 n f α hα
  · rw [dite_eq_right hα]; exact h2 n f α hα

private lemma coord_symToQSym (b : Module.Basis (List ℕ+) R (QSym R))
    (hof : ∀ (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n) (α : List ℕ+),
      b.coord α (symToQSym R (DirectSum.of _ n f)) =
        if hα : compWeight α = n then (TauCeti.stablePsumBasis R n).repr f
          (Equiv.cast (congrArg Nat.Partition hα) (sortComp α)) else 0)
    (x : TauCeti.SymmetricFunction R) (α : List ℕ+) :
    b.coord α (symToQSym R x) =
      (TauCeti.stablePsumBasis R (compWeight α)).repr (x (compWeight α)) (sortComp α) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f =>
    rw [hof]; by_cases hw : compWeight α = m
    · subst hw; rw [dite_eq_left rfl, DirectSum.of_eq_same]; rfl
    · rw [dite_eq_right hw, DirectSum.of_eq_of_ne _ _ _ hw, map_zero, Finsupp.zero_apply]
  | add x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy, Finsupp.add_apply]

/-- Expansion of `symWeightToQSym R n (TauCeti.stableMsymm R μ)` in `qsymPsi`. -/
theorem symWeightToQSym_stableMsymm_eq_sum_qsymPsi {n : ℕ} (μ : n.Partition) :
    symWeightToQSym R n (TauCeti.stableMsymm R μ) =
      ∑ α ∈ compsOfWeight n, algebraMap ℚ R (TauCeti.SymmetricFunction.hallInner ℚ
        (DirectSum.of _ (compWeight α) (TauCeti.stablePsumPartBases ℚ (sortComp α)))
        (DirectSum.of _ n (TauCeti.stableMsymm ℚ μ)) / (zComp α : ℚ)) • qsymPsi α :=
  symWeightToQSym_stableMsymm_of_expansion qsymPsi (psiCoeff R)
    (fun β ↦ monomialQSym_eq_sum_qsymPsi β) μ (fun hα ↦ psi_block_sum_eq_hallInner hα μ)

/-- Expansion of `symWeightToQSym R n (TauCeti.stableMsymm R μ)` in `qsymPhi`. -/
theorem symWeightToQSym_stableMsymm_eq_sum_qsymPhi {n : ℕ} (μ : n.Partition) :
    symWeightToQSym R n (TauCeti.stableMsymm R μ) =
      ∑ α ∈ compsOfWeight n, algebraMap ℚ R (TauCeti.SymmetricFunction.hallInner ℚ
        (DirectSum.of _ (compWeight α) (TauCeti.stablePsumPartBases ℚ (sortComp α)))
        (DirectSum.of _ n (TauCeti.stableMsymm ℚ μ)) / (zComp α : ℚ)) • qsymPhi α :=
  symWeightToQSym_stableMsymm_of_expansion qsymPhi (phiCoeff R)
    (fun β ↦ monomialQSym_eq_sum_qsymPhi β) μ (fun hα ↦ phi_block_sum_eq_hallInner hα μ)

/-- **Power-sum refinement theorem (Type 1)**: `p_λ ↦ ∑_{sort(α)=λ} Ψ_α`. -/
theorem symWeightToQSym_stablePsumPart_eq_sum_qsymPsi {n : ℕ} (lam : n.Partition) :
    symWeightToQSym R n (TauCeti.stablePsumPartBases R lam) =
      ∑ α ∈ (compsOfWeight n).filter (fun α ↦ (sortComp α).parts = lam.parts),
        (qsymPsi α : QSym R) :=
  symWeightToQSym_stablePsumPart_of_msymm_expansion qsymPsi
    (fun μ ↦ symWeightToQSym_stableMsymm_eq_sum_qsymPsi μ) lam

/-- **Power-sum refinement theorem (Type 2)**: `p_λ ↦ ∑_{sort(α)=λ} Φ_α`. -/
theorem symWeightToQSym_stablePsumPart_eq_sum_qsymPhi {n : ℕ} (lam : n.Partition) :
    symWeightToQSym R n (TauCeti.stablePsumPartBases R lam) =
      ∑ α ∈ (compsOfWeight n).filter (fun α ↦ (sortComp α).parts = lam.parts),
        (qsymPhi α : QSym R) :=
  symWeightToQSym_stablePsumPart_of_msymm_expansion qsymPhi
    (fun μ ↦ symWeightToQSym_stableMsymm_eq_sum_qsymPhi μ) lam

/-- Graded `symToQSym` form of the Type 1 power-sum refinement theorem. -/
theorem symToQSym_of_stablePsumPart_eq_sum_qsymPsi {n : ℕ} (lam : n.Partition) :
    symToQSym R (DirectSum.of _ n (TauCeti.stablePsumPartBases R lam)) =
      ∑ α ∈ (compsOfWeight n).filter (fun α ↦ (sortComp α).parts = lam.parts),
        (qsymPsi α : QSym R) := by
  rw [symToQSym_of, symWeightToQSym_stablePsumPart_eq_sum_qsymPsi]

/-- Graded `symToQSym` form of the Type 2 power-sum refinement theorem. -/
theorem symToQSym_of_stablePsumPart_eq_sum_qsymPhi {n : ℕ} (lam : n.Partition) :
    symToQSym R (DirectSum.of _ n (TauCeti.stablePsumPartBases R lam)) =
      ∑ α ∈ (compsOfWeight n).filter (fun α ↦ (sortComp α).parts = lam.parts),
        (qsymPhi α : QSym R) := by
  rw [symToQSym_of, symWeightToQSym_stablePsumPart_eq_sum_qsymPhi]

/-- **Symmetric coordinate extraction (`Ψ` basis)**. -/
theorem coeffQSymPsi_symWeightToQSym (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n)
    (α : List ℕ+) (hα : compWeight α = n) :
    coeffQSymPsi α (symWeightToQSym R n f) = (TauCeti.stablePsumBasis R n).repr f
      (Equiv.cast (congrArg Nat.Partition hα) (sortComp α)) := by
  rw [coeffQSymPsi_def]
  exact coord_symWeightToQSym_of_psum_expansion (basisQSymPsi R) (fun lam ↦ by
    simp_rw [basisQSymPsi_apply]
    exact symWeightToQSym_stablePsumPart_eq_sum_qsymPsi (R := R) lam) f hα

/-- **Symmetric coordinate extraction (`Φ` basis)**. -/
theorem coeffQSymPhi_symWeightToQSym (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n)
    (α : List ℕ+) (hα : compWeight α = n) :
    coeffQSymPhi α (symWeightToQSym R n f) = (TauCeti.stablePsumBasis R n).repr f
      (Equiv.cast (congrArg Nat.Partition hα) (sortComp α)) := by
  rw [coeffQSymPhi_def]
  exact coord_symWeightToQSym_of_psum_expansion (basisQSymPhi R) (fun lam ↦ by
    simp_rw [basisQSymPhi_apply]
    exact symWeightToQSym_stablePsumPart_eq_sum_qsymPhi (R := R) lam) f hα

/-- Outside weight `n`, `coeffQSymPsi α (symWeightToQSym R n f)` vanishes. -/
theorem coeffQSymPsi_symWeightToQSym_eq_zero_of_weight_ne (n : ℕ)
    (f : TauCeti.stableSymmetricSubmodule R n) {α : List ℕ+} (hne : compWeight α ≠ n) :
    coeffQSymPsi α (symWeightToQSym R n f) = 0 :=
  coeffQSymPsi_eq_zero_of_weight_ne (symWeightToQSym_mem_qsymWeightSubmodule f) hne

/-- Outside weight `n`, `coeffQSymPhi α (symWeightToQSym R n f)` vanishes. -/
theorem coeffQSymPhi_symWeightToQSym_eq_zero_of_weight_ne (n : ℕ)
    (f : TauCeti.stableSymmetricSubmodule R n) {α : List ℕ+} (hne : compWeight α ≠ n) :
    coeffQSymPhi α (symWeightToQSym R n f) = 0 :=
  coeffQSymPhi_eq_zero_of_weight_ne (symWeightToQSym_mem_qsymWeightSubmodule f) hne

/-- Homogeneous-summand `symToQSym` coordinate extraction in the `Ψ` basis. -/
theorem coeffQSymPsi_symToQSym_of (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n) (α : List ℕ+) :
    coeffQSymPsi α (symToQSym R (DirectSum.of _ n f)) =
      if hα : compWeight α = n then (TauCeti.stablePsumBasis R n).repr f
        (Equiv.cast (congrArg Nat.Partition hα) (sortComp α)) else 0 := by
  rw [coeffQSymPsi_def]; exact coord_symToQSym_of (basisQSymPsi R)
    (fun m g γ hγ ↦ by simpa only [coeffQSymPsi_def] using coeffQSymPsi_symWeightToQSym m g γ hγ)
    (fun m g γ hγ ↦ by
      simpa only [coeffQSymPsi_def] using coeffQSymPsi_symWeightToQSym_eq_zero_of_weight_ne m g hγ)
    n f α

/-- Homogeneous-summand `symToQSym` coordinate extraction in the `Φ` basis. -/
theorem coeffQSymPhi_symToQSym_of (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n) (α : List ℕ+) :
    coeffQSymPhi α (symToQSym R (DirectSum.of _ n f)) =
      if hα : compWeight α = n then (TauCeti.stablePsumBasis R n).repr f
        (Equiv.cast (congrArg Nat.Partition hα) (sortComp α)) else 0 := by
  rw [coeffQSymPhi_def]; exact coord_symToQSym_of (basisQSymPhi R)
    (fun m g γ hγ ↦ by simpa only [coeffQSymPhi_def] using coeffQSymPhi_symWeightToQSym m g γ hγ)
    (fun m g γ hγ ↦ by
      simpa only [coeffQSymPhi_def] using coeffQSymPhi_symWeightToQSym_eq_zero_of_weight_ne m g hγ)
    n f α

/-- Graded `symToQSym` coordinate extraction in the `Ψ` basis. -/
theorem coeffQSymPsi_symToQSym (x : TauCeti.SymmetricFunction R) (α : List ℕ+) :
    coeffQSymPsi α (symToQSym R x) =
      (TauCeti.stablePsumBasis R (compWeight α)).repr (x (compWeight α)) (sortComp α) := by
  rw [coeffQSymPsi_def]; exact coord_symToQSym (basisQSymPsi R)
    (fun m f γ ↦ by simpa only [coeffQSymPsi_def] using coeffQSymPsi_symToQSym_of m f γ) x α

/-- Graded `symToQSym` coordinate extraction in the `Φ` basis. -/
theorem coeffQSymPhi_symToQSym (x : TauCeti.SymmetricFunction R) (α : List ℕ+) :
    coeffQSymPhi α (symToQSym R x) =
      (TauCeti.stablePsumBasis R (compWeight α)).repr (x (compWeight α)) (sortComp α) := by
  rw [coeffQSymPhi_def]; exact coord_symToQSym (basisQSymPhi R)
    (fun m f γ ↦ by simpa only [coeffQSymPhi_def] using coeffQSymPhi_symToQSym_of m f γ) x α

end PowerSumRefinement

/-! ### Concrete Weight-2 and Weight-3 Witnesses -/

section Witnesses

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma zComp_singleton (a : ℕ+) : zComp [a] = a.val := by
  rw [zComp_def]
  exact (TauCeti.zPart_congr
    (by rw [sortComp_parts, Nat.Partition.indiscrete_parts a.pos.ne']; simp)).trans
    (TauCeti.zPart_indiscrete a.pos.ne')

private lemma filter_coarsens_singleton (a : ℕ+) :
    (compsOfWeight a.val).filter (fun α ↦ Coarsens [a] α) = {[a]} := by
  ext α; rw [Finset.mem_filter, mem_compsOfWeight_iff, Finset.mem_singleton]; constructor
  · rintro ⟨hw, hc⟩; have hlen := length_le_of_coarsens hc; rcases α with _ | ⟨b, t⟩
    · simp at hw; exact absurd hw.symm a.pos.ne'
    · simp only [List.length_cons, List.length_nil] at hlen
      obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
      rw [compWeight_singleton] at hw; exact congrArg (· :: []) (Subtype.ext hw)
  · intro h; subst h; exact ⟨compWeight_singleton _, coarsens_refl _⟩

private lemma qsymPsi_singleton (a : ℕ+) : (qsymPsi [a] : QSym R) = monomialQSym [a] := by
  have hm := monomialQSym_eq_sum_qsymPsi (R := R) [a]
  rw [compWeight_singleton, filter_coarsens_singleton, Finset.sum_singleton] at hm
  simpa [zComp_singleton] using hm.symm

private lemma qsymPhi_singleton (a : ℕ+) : (qsymPhi [a] : QSym R) = monomialQSym [a] := by
  have hm := monomialQSym_eq_sum_qsymPhi (R := R) [a]
  rw [compWeight_singleton, filter_coarsens_singleton, Finset.sum_singleton] at hm
  simpa [zComp_singleton] using hm.symm

/-- Weight-2 singleton witness: `Ψ_{[2]} = M_{[2]}`. -/
theorem qsymPsi_two : (qsymPsi [(2 : ℕ+)] : QSym R) = monomialQSym [(2 : ℕ+)] :=
  qsymPsi_singleton 2

/-- Weight-2 singleton witness: `Φ_{[2]} = M_{[2]}`. -/
theorem qsymPhi_two : (qsymPhi [(2 : ℕ+)] : QSym R) = monomialQSym [(2 : ℕ+)] :=
  qsymPhi_singleton 2

private lemma filter_coarsens_one_one :
    (compsOfWeight 2).filter (fun α ↦ Coarsens [(1 : ℕ+), 1] α) =
      {[(1 : ℕ+), 1], [(2 : ℕ+)]} := by
  have hc2 : compsOfWeight 2 = {[(1 : ℕ+), 1], [(2 : ℕ+)]} := by
    ext α; rw [mem_compsOfWeight_iff, Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hw; rcases α with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · simp at hw
      · right; rw [compWeight_singleton] at hw; exact congrArg (· :: []) (Subtype.ext hw)
      · left; rw [compWeight_cons, compWeight_singleton] at hw; have := a.pos; have := b.pos
        exact congrArg₂ (· :: [·]) (Subtype.ext (show a.val = 1 by omega))
          (Subtype.ext (show b.val = 1 by omega))
      · rw [compWeight_cons, compWeight_cons, compWeight_cons] at hw
        have := a.pos; have := b.pos; have := c.pos; omega
    · rintro (rfl | rfl) <;> simp
  rw [show ([(1 : ℕ+), 1] : List ℕ+) = List.replicate 2 (1 : ℕ+) from rfl,
    Finset.filter_true_of_mem fun α hα ↦
      (coarsens_replicate_one 2 α).mpr (mem_compsOfWeight_iff.mp hα), hc2]; rfl

private lemma qsym_one_one_of_eq (Q : List ℕ+ → QSym R)
    (h2 : Q [(2 : ℕ+)] = monomialQSym [(2 : ℕ+)])
    (hM : (monomialQSym [(1 : ℕ+), 1] : QSym R) =
      algebraMap ℚ R (1 / 2) • Q [(1 : ℕ+), 1] - algebraMap ℚ R (1 / 2) • Q [(2 : ℕ+)]) :
    Q [(1 : ℕ+), 1] = (2 : R) • monomialQSym [(1 : ℕ+), 1] + monomialQSym [(2 : ℕ+)] := by
  rw [h2] at hM; have hm' := congrArg ((2 : R) • ·) hM; rw [smul_sub] at hm'
  have hmul : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  simp_rw [smul_smul, hmul, one_smul] at hm'; exact eq_add_of_sub_eq hm'.symm

/-- Weight-2 all-ones witness: `Ψ_{[1, 1]} = 2 • M_{[1, 1]} + M_{[2]}`. -/
theorem qsymPsi_one_one :
    (qsymPsi [(1 : ℕ+), 1] : QSym R) =
      (2 : R) • monomialQSym [(1 : ℕ+), 1] + monomialQSym [(2 : ℕ+)] := by
  refine qsym_one_one_of_eq qsymPsi qsymPsi_two ?_
  have hm := monomialQSym_eq_sum_qsymPsi (R := R) [(1 : ℕ+), 1]
  have h1 : ([(1 : ℕ+), 1] : List ℕ+) = List.replicate 2 (1 : ℕ+) := rfl
  rw [show compWeight [(1 : ℕ+), 1] = 2 by simp, filter_coarsens_one_one,
    Finset.sum_pair (by decide : ([(1 : ℕ+), 1] : List ℕ+) ≠ [(2 : ℕ+)])] at hm
  have hz11 : zComp [(1 : ℕ+), 1] = 2 := by simpa [h1] using zComp_replicate_one 2
  have hlp12 : coarsenLastPartsProd [(1 : ℕ+), 1] [(2 : ℕ+)] = 1 :=
    h1 ▸ coarsenLastPartsProd_replicate_one (mem_compsOfWeight_iff.mpr rfl)
  rw [coarsenLastPartsProd_self, hlp12, hz11, zComp_singleton] at hm
  simpa [neg_smul, sub_eq_add_neg] using hm

/-- Weight-2 all-ones witness: `Φ_{[1, 1]} = 2 • M_{[1, 1]} + M_{[2]}`. -/
theorem qsymPhi_one_one :
    (qsymPhi [(1 : ℕ+), 1] : QSym R) =
      (2 : R) • monomialQSym [(1 : ℕ+), 1] + monomialQSym [(2 : ℕ+)] := by
  refine qsym_one_one_of_eq qsymPhi qsymPhi_two ?_
  have hm := monomialQSym_eq_sum_qsymPhi (R := R) [(1 : ℕ+), 1]
  have h1 : ([(1 : ℕ+), 1] : List ℕ+) = List.replicate 2 (1 : ℕ+) := rfl
  rw [show compWeight [(1 : ℕ+), 1] = 2 by simp, filter_coarsens_one_one,
    Finset.sum_pair (by decide : ([(1 : ℕ+), 1] : List ℕ+) ≠ [(2 : ℕ+)])] at hm
  have hz11 : zComp [(1 : ℕ+), 1] = 2 := by simpa [h1] using zComp_replicate_one 2
  have hl12 : coarsenBlockLengthsProd [(1 : ℕ+), 1] [(2 : ℕ+)] = 2 :=
    coarsenBlockLengthsProd_of_flatten (α := [(2 : ℕ+)]) (fun _ ↦ [(1 : ℕ+), 1])
      fun i ↦ by fin_cases i; rfl
  rw [coarsenBlockLengthsProd_self, hl12, hz11, zComp_singleton] at hm
  simpa [neg_smul, sub_eq_add_neg, show (2 : ℚ) / (2 * 2) = 1 / 2 by norm_num] using hm

private lemma filter_coarsens_two_one :
    (compsOfWeight 3).filter (fun α ↦ Coarsens [(2 : ℕ+), 1] α) =
      {[(2 : ℕ+), 1], [(3 : ℕ+)]} := by
  ext α; rw [Finset.mem_filter, mem_compsOfWeight_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, hc⟩; have hlen := length_le_of_coarsens hc
    rcases α with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hw
    · right; rw [compWeight_singleton] at hw; exact congrArg (· :: []) (Subtype.ext hw)
    · left; have ha2 := (coarsens_two_cons_replicate_one_iff 1
        (mem_compsOfWeight_iff.mpr hw)).mp hc
      rw [compWeight_cons, compWeight_singleton] at hw; have := b.pos
      exact congrArg₂ (· :: [·]) (Subtype.ext (show a.val = 2 by omega))
        (Subtype.ext (show b.val = 1 by omega))
    · simp only [List.length_cons, List.length_nil] at hlen; omega
  · rintro (rfl | rfl)
    · exact ⟨by simp, coarsens_refl _⟩
    · exact ⟨by simp, (coarsens_two_cons_replicate_one_iff 1 (a := (3 : ℕ+)) (α' := [])
        (mem_compsOfWeight_iff.mpr rfl)).mpr (by decide)⟩

private lemma zComp_two_one : zComp [(2 : ℕ+), 1] = 2 := by
  rw [zComp_def]
  have hsub : (sortComp [(2 : ℕ+), 1]).parts.toFinset ⊆ {1, 2} := fun x hx ↦ by
    rw [Multiset.mem_toFinset, sortComp_parts, Multiset.mem_coe, List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rcases (by simpa using ha : a = 2 ∨ a = 1) with rfl | rfl <;> simp
  rw [TauCeti.zPart_eq_prod_of_subset _ hsub, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
    sortComp_parts]
  have hc1 : Multiset.count 1 (Multiset.ofList ([(2 : ℕ+), 1].map PNat.val)) = 1 := by decide
  have hc2 : Multiset.count 2 (Multiset.ofList ([(2 : ℕ+), 1].map PNat.val)) = 1 := by decide
  rw [hc1, hc2]; norm_num

/-- Weight-3 Type 1 witness: `Ψ_{[2, 1]} = M_{[2, 1]} + (1 / 3) • M_{[3]}`. -/
theorem qsymPsi_two_one :
    (qsymPsi [(2 : ℕ+), 1] : QSym R) =
      monomialQSym [(2 : ℕ+), 1] + algebraMap ℚ R (1 / 3) • monomialQSym [(3 : ℕ+)] := by
  have hm := monomialQSym_eq_sum_qsymPsi (R := R) [(2 : ℕ+), 1]
  rw [show compWeight [(2 : ℕ+), 1] = 3 by simp, filter_coarsens_two_one,
    Finset.sum_pair (by decide : ([(2 : ℕ+), 1] : List ℕ+) ≠ [(3 : ℕ+)])] at hm
  have hlp3 : coarsenLastPartsProd [(2 : ℕ+), 1] [(3 : ℕ+)] = 1 :=
    coarsenLastPartsProd_two_cons_replicate_one 1
      (mem_compsOfWeight_iff.mpr rfl : [(3 : ℕ+)] ∈ compsOfWeight 3) (by decide)
  rw [coarsenLastPartsProd_self, hlp3, zComp_two_one, zComp_singleton, qsymPsi_singleton] at hm
  exact eq_add_of_sub_eq (by
    simpa [neg_smul, sub_eq_add_neg, show (2 : ℚ) / 2 = 1 by norm_num] using hm.symm)

/-- Weight-3 Type 2 witness: `Φ_{[2, 1]} = M_{[2, 1]} + (1 / 2) • M_{[3]}`. -/
theorem qsymPhi_two_one :
    (qsymPhi [(2 : ℕ+), 1] : QSym R) =
      monomialQSym [(2 : ℕ+), 1] + algebraMap ℚ R (1 / 2) • monomialQSym [(3 : ℕ+)] := by
  have hm := monomialQSym_eq_sum_qsymPhi (R := R) [(2 : ℕ+), 1]
  rw [show compWeight [(2 : ℕ+), 1] = 3 by simp, filter_coarsens_two_one,
    Finset.sum_pair (by decide : ([(2 : ℕ+), 1] : List ℕ+) ≠ [(3 : ℕ+)])] at hm
  have hl3 : coarsenBlockLengthsProd [(2 : ℕ+), 1] [(3 : ℕ+)] = 2 :=
    coarsenBlockLengthsProd_of_flatten (α := [(3 : ℕ+)]) (fun _ ↦ [(2 : ℕ+), 1])
      fun i ↦ by fin_cases i; rfl
  rw [coarsenBlockLengthsProd_self, hl3, zComp_two_one, zComp_singleton, qsymPhi_singleton] at hm
  exact eq_add_of_sub_eq (by
    simpa [neg_smul, sub_eq_add_neg, show (2 : ℚ) / 2 = 1 by norm_num,
      show (3 : ℚ) / (3 * 2) = 1 / 2 by norm_num] using hm.symm)

/-- Non-triviality separation witness: `Ψ_{[2, 1]} ≠ Φ_{[2, 1]}` over any nontrivial `R`. -/
theorem qsymPsi_two_one_ne_qsymPhi_two_one [Nontrivial R] :
    (qsymPsi [(2 : ℕ+), 1] : QSym R) ≠ qsymPhi [(2 : ℕ+), 1] := by
  intro heq; have hcoeff := congrArg (coeffM [(3 : ℕ+)]) heq
  rw [qsymPsi_two_one, qsymPhi_two_one, map_add, map_add, map_smul, map_smul,
    coeffM_monomialQSym, coeffM_monomialQSym,
    ite_eq_right (by decide : ([(2 : ℕ+), 1] : List ℕ+) ≠ [(3 : ℕ+)]),
    ite_eq_left rfl, zero_add, zero_add, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hcoeff
  have hq : (1 / 3 : ℚ) = 1 / 2 := RingHom.injective (algebraMap ℚ R) hcoeff
  norm_num at hq

/-- Both Type 1 and Type 2 refinements of `p_{(2, 1)}` coincide:
`Ψ_{[2, 1]} + Ψ_{[1, 2]} = Φ_{[2, 1]} + Φ_{[1, 2]}`. -/
theorem qsymPsi_two_one_add_one_two_eq_qsymPhi :
    (qsymPsi [(2 : ℕ+), 1] : QSym R) + qsymPsi [(1 : ℕ+), 2] =
      qsymPhi [(2 : ℕ+), 1] + qsymPhi [(1 : ℕ+), 2] := by
  let lam : (3 : ℕ).Partition := (TauCeti.Nat.Partition.singletonSecondRow 1).conjugate
  have hf : (compsOfWeight 3).filter (fun α ↦ (sortComp α).parts = lam.parts) =
      {[(2 : ℕ+), 1], [(1 : ℕ+), 2]} := by
    ext α; rw [Finset.mem_filter, mem_compsOfWeight_iff, Finset.mem_insert, Finset.mem_singleton,
      sortComp_parts]
    have hlam : lam.parts = Multiset.ofList [2, 1] := by
      have h := sortComp_two_cons_replicate_one_parts 1; rw [sortComp_parts] at h; exact h.symm
    rw [hlam]; constructor
    · rintro ⟨_, hp⟩; have hperm : (α.map PNat.val).Perm [2, 1] := Multiset.coe_eq_coe.mp hp
      rcases α with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · exact absurd (List.Perm.length_eq hperm) (by decide)
      · have hlen := List.Perm.length_eq hperm; simp at hlen
      · rcases List.perm_pair.mp hperm with h | h <;> rcases List.cons.inj h with ⟨ha, hb⟩ <;>
          [left; right] <;>
          exact congrArg₂ (· :: [·]) (Subtype.ext ha) (Subtype.ext (List.cons.inj hb).1)
      · have hlen := List.Perm.length_eq hperm; simp at hlen
    · rintro (rfl | rfl) <;> [exact ⟨by simp, rfl⟩;
        exact ⟨by simp, Multiset.coe_eq_coe.mpr (List.Perm.swap 2 1 [])⟩]
  have h1 := symWeightToQSym_stablePsumPart_eq_sum_qsymPsi (R := R) lam
  have h2 := symWeightToQSym_stablePsumPart_eq_sum_qsymPhi (R := R) lam
  rw [hf, Finset.sum_pair (by decide : ([(2 : ℕ+), 1] : List ℕ+) ≠ [(1 : ℕ+), 2])] at h1 h2
  exact h1.symm.trans h2

end Witnesses

end NSym
