module

public import PaperLib.Geometry.RealAlgebraic.SignStrata
public import PaperLib.Optimization.LinearProgramming.CramerExtreme

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Polyhedral Sensitivity Sign Strata and Piecewise Closed-Form LP Optima

This module develops (under standard Lean axioms) the semialgebraic sign-stratum decomposition
of linear-cut sensitivity for bounded polyhedral linear programs:

1. **Polyhedra with linear cuts**: `Optimization.polyhedronWithCuts`,
   `Optimization.augConstraintsMatrix`, `Optimization.augConstraintsRhs`,
   `Optimization.polyhedronWithCuts_eq_halfspacePolyhedron`, convexity, closedness, and boundedness.
2. **Cut-feasibility polynomials**: `Optimization.cutFeasPoly`, `Optimization.eval_cutFeasPoly`,
   `Optimization.totalDegree_cutFeasPoly_le`, `Optimization.totalDegree_cutFeasPoly_le_of_notMem`.
3. **Extreme-point Cramer representation**:
   `Optimization.exists_cramer_of_mem_extremePoints_polyhedronWithCuts`,
   `Optimization.exists_k_one_cramer_of_cut_active`,
   `Optimization.cramer_eq_polytopeLexOpt_of_cuts`,
   `Optimization.cramer_k_one_eq_polytopeLexOpt_of_separated`.
4. **Sensitivity arrangement and piecewise closed-form LP optima**: `Optimization.LPCand`,
   `Optimization.LPSensIdx`, `Optimization.lpSensitivityPolys`,
   `Optimization.card_lpcand_eq_choose`, `Optimization.card_lpsensIdx_le`,
   `Optimization.lpSensitivityPolys_totalDegree_le`,
   `Optimization.totalDegree_lpSensitivityPolys_lowDeg_singleCut_le`,
   `Optimization.finite_signCells_lpSensitivityPolys`,
   `Optimization.card_ternarySignPatterns_lpSensitivityPolys_le`,
   `Optimization.lpSensitivity_piecewise_closed_form`,
   `Optimization.lpSensitivity_signCell_piecewise_closed_form`,
   `Optimization.lpSensitivity_singleCut_piecewise_closed_form`,
   `Optimization.lpSensitivity_singleCut_signCell_piecewise_closed_form`.
-/

@[expose] public section

open scoped Matrix

namespace Optimization

/-! ### Section 1: Polyhedra with Linear Cuts -/

section PolyhedronWithCuts

/-- The polyhedron obtained by intersecting `A.halfspacePolyhedron b` with `K` linear cuts. -/
def polyhedronWithCuts {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (cuts : Fin K → (Fin n → ℝ) × ℝ) : Set (Fin n → ℝ) :=
  A.halfspacePolyhedron b ∩ {x | ∀ j : Fin K, (cuts j).1 ⬝ᵥ x ≤ (cuts j).2}

lemma polyhedronWithCuts_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (cuts : Fin K → (Fin n → ℝ) × ℝ) : polyhedronWithCuts A b cuts =
      A.halfspacePolyhedron b ∩ {x | ∀ j : Fin K, (cuts j).1 ⬝ᵥ x ≤ (cuts j).2} := rfl

@[simp, grind =]
lemma mem_polyhedronWithCuts_iff {m n K : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {cuts : Fin K → (Fin n → ℝ) × ℝ} {x : Fin n → ℝ} : x ∈ polyhedronWithCuts A b cuts ↔
      A *ᵥ x ≤ b ∧ ∀ j : Fin K, (cuts j).1 ⬝ᵥ x ≤ (cuts j).2 := by simp [polyhedronWithCuts_def]

/-- A polyhedron with cuts is contained in the underlying half-space polyhedron. -/
theorem polyhedronWithCuts_subset_halfspacePolyhedron {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (cuts : Fin K → (Fin n → ℝ) × ℝ) :
    polyhedronWithCuts A b cuts ⊆ A.halfspacePolyhedron b := Set.inter_subset_left

/-- The stacked constraint matrix obtained by appending the K cut normal rows below A. -/
def augConstraintsMatrix {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (cuts : Fin K → (Fin n → ℝ) × ℝ) : Matrix (Fin (m + K)) (Fin n) ℝ :=
  Fin.append (fun i ↦ A i) (fun j ↦ (cuts j).1)

lemma augConstraintsMatrix_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (cuts : Fin K → (Fin n → ℝ) × ℝ) :
    augConstraintsMatrix A cuts = Fin.append (fun i ↦ A i) (fun j ↦ (cuts j).1) := rfl

/-- The stacked right-hand side vector obtained by appending the K cut bounds below b. -/
def augConstraintsRhs {m n K : ℕ} (b : Fin m → ℝ) (cuts : Fin K → (Fin n → ℝ) × ℝ) :
    Fin (m + K) → ℝ := Fin.append b (fun j ↦ (cuts j).2)

lemma augConstraintsRhs_def {m n K : ℕ} (b : Fin m → ℝ) (cuts : Fin K → (Fin n → ℝ) × ℝ) :
    augConstraintsRhs b cuts = Fin.append b (fun j ↦ (cuts j).2) := rfl

@[simp] lemma augConstraintsMatrix_castAdd {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (cuts : Fin K → (Fin n → ℝ) × ℝ) (i : Fin m) :
    augConstraintsMatrix A cuts (Fin.castAdd K i) = A i := by simp [augConstraintsMatrix_def]

@[simp] lemma augConstraintsMatrix_natAdd {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (cuts : Fin K → (Fin n → ℝ) × ℝ) (j : Fin K) :
    augConstraintsMatrix A cuts (Fin.natAdd m j) = (cuts j).1 := by simp [augConstraintsMatrix_def]

@[simp] lemma augConstraintsRhs_castAdd {m n K : ℕ} (b : Fin m → ℝ)
    (cuts : Fin K → (Fin n → ℝ) × ℝ) (i : Fin m) :
    augConstraintsRhs b cuts (Fin.castAdd K i) = b i := by simp [augConstraintsRhs_def]

@[simp] lemma augConstraintsRhs_natAdd {m n K : ℕ} (b : Fin m → ℝ)
    (cuts : Fin K → (Fin n → ℝ) × ℝ) (j : Fin K) :
    augConstraintsRhs b cuts (Fin.natAdd m j) = (cuts j).2 := by simp [augConstraintsRhs_def]

/-- Equivalence between polyhedronWithCuts and the stacked halfspacePolyhedron. -/
theorem polyhedronWithCuts_eq_halfspacePolyhedron {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (cuts : Fin K → (Fin n → ℝ) × ℝ) : polyhedronWithCuts A b cuts =
      (augConstraintsMatrix A cuts).halfspacePolyhedron (augConstraintsRhs b cuts) := by
  ext x; simp only [mem_polyhedronWithCuts_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  exact ⟨fun ⟨hAx, hcuts⟩ q ↦ Fin.addCases (fun i ↦ by simpa [Matrix.mulVec] using hAx i)
      (fun j ↦ by simpa [Matrix.mulVec] using hcuts j) q,
    fun hq ↦ ⟨fun i ↦ by simpa [Matrix.mulVec] using hq (Fin.castAdd K i),
      fun j ↦ by simpa [Matrix.mulVec] using hq (Fin.natAdd m j)⟩⟩

/-- A polyhedron with linear cuts is convex. -/
theorem convex_polyhedronWithCuts {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (cuts : Fin K → (Fin n → ℝ) × ℝ) : Convex ℝ (polyhedronWithCuts A b cuts) := by
  rw [polyhedronWithCuts_eq_halfspacePolyhedron]; exact Matrix.convex_halfspacePolyhedron _ _

/-- A polyhedron with linear cuts is closed in the Euclidean product topology. -/
theorem isClosed_polyhedronWithCuts {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (cuts : Fin K → (Fin n → ℝ) × ℝ) : IsClosed (polyhedronWithCuts A b cuts) := by
  rw [polyhedronWithCuts_eq_halfspacePolyhedron]; exact Matrix.isClosed_halfspacePolyhedron _ _

/-- Boundedness of the base polyhedron transfers to any cut restriction. -/
theorem isBounded_polyhedronWithCuts {m n K : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (cuts : Fin K → (Fin n → ℝ) × ℝ) (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    Bornology.IsBounded (polyhedronWithCuts A b cuts) :=
  hbdd.subset (polyhedronWithCuts_subset_halfspacePolyhedron A b cuts)

end PolyhedronWithCuts

/-! ### Section 2: Cut-Feasibility Polynomial -/

section CutFeasPoly

private lemma totalDegree_sub_le' {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg, ← neg_one_smul R q]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le_max le_rfl (MvPolynomial.totalDegree_smul_le _ _))

private lemma succ_le_of_orderEmbedding_notMem {k K : ℕ} (ℓ : Fin k ↪o Fin K) {j' : Fin K}
    (hj' : j' ∉ Set.range ℓ) : k + 1 ≤ K := by
  let S : Finset (Fin K) := Finset.univ.image ℓ
  have hj'S : j' ∉ S := fun hmem ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem; exact hj' ⟨j, hj⟩
  have hle : (insert j' S).card ≤ Fintype.card (Fin K) := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hj'S, Finset.card_image_of_injective _ ℓ.injective,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hle; exact hle

/-- Cleared-denominator cut-feasibility polynomial evaluating to
det * (alpha_j' dot x_{f, ell} - beta_j') at packed cut coordinates. -/
noncomputable def cutFeasPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (j' : Fin K) :
    MvPolynomial (Fin (K * (n + 1))) ℝ :=
  (∑ r : Fin n, MvPolynomial.X (cutAlphaVar j' r) * augCramerPoly hk A b f ℓ r) -
    MvPolynomial.X (cutBetaVar j') * augDetPoly hk A f ℓ

lemma cutFeasPoly_def {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (j' : Fin K) :
    cutFeasPoly hk A b f ℓ j' =
      (∑ r : Fin n, MvPolynomial.X (cutAlphaVar j' r) * augCramerPoly hk A b f ℓ r) -
        MvPolynomial.X (cutBetaVar j') * augDetPoly hk A f ℓ := rfl

/-- Evaluation formula for cutFeasPoly at packed cut parameters. -/
@[simp] theorem eval_cutFeasPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (j' : Fin K)
    (y : Fin (K * (n + 1)) → ℝ) : MvPolynomial.eval y (cutFeasPoly hk A b f ℓ j') =
      (unpackCuts y j').1 ⬝ᵥ (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).cramer
          (augRhs hk b f (fun j ↦ (unpackCuts y (ℓ j)).2)) -
        (unpackCuts y j').2 * (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).det := by
  simp [cutFeasPoly_def, dotProduct]

/-- Total degree upper bound k + 1 for cutFeasPoly. -/
theorem totalDegree_cutFeasPoly_le {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (j' : Fin K) :
    (cutFeasPoly hk A b f ℓ j').totalDegree ≤ k + 1 := by
  rw [cutFeasPoly_def]; refine (totalDegree_sub_le' _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hX : (MvPolynomial.X (cutAlphaVar j' r) :
        MvPolynomial (Fin (K * (n + 1))) ℝ).totalDegree ≤ 1 := by simp [MvPolynomial.totalDegree_X]
    have hC := totalDegree_augCramerPoly_le hk A b f ℓ r; omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hX : (MvPolynomial.X (cutBetaVar j') :
        MvPolynomial (Fin (K * (n + 1))) ℝ).totalDegree ≤ 1 := by simp [MvPolynomial.totalDegree_X]
    have hD := totalDegree_augDetPoly_le hk A f ℓ; omega

/-- When j' is not among the k active cut indices selected by ell, totalDegree ≤ K. -/
theorem totalDegree_cutFeasPoly_le_of_notMem {m n K k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m)
    (ℓ : Fin k ↪o Fin K) {j' : Fin K} (hj' : j' ∉ Set.range ℓ) :
    (cutFeasPoly hk A b f ℓ j').totalDegree ≤ K :=
  (totalDegree_cutFeasPoly_le hk A b f ℓ j').trans (succ_le_of_orderEmbedding_notMem ℓ hj')

end CutFeasPoly

/-! ### Section 3: Extreme-Point Cramer Representation under Cuts -/

section ExtremeCramerCuts

private lemma castAdd_natAdd_disjoint {m K : ℕ} (sA : Finset (Fin m)) (sC : Finset (Fin K)) :
    Disjoint (sA.map ⟨Fin.castAdd K, Fin.castAdd_injective m K⟩)
      (sC.map ⟨Fin.natAdd m, Fin.natAdd_injective K m⟩) := by
  rw [Finset.disjoint_left]; intro q hqA hqC
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hqA; obtain ⟨j, _, hEq⟩ := Finset.mem_map.mp hqC
  have h1 := congrArg Fin.val hEq
  simp only [Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at h1; omega

private lemma castAdd_natAdd_union_eq {m K : ℕ} (S : Finset (Fin (m + K))) :
    (Finset.univ.filter fun i : Fin m ↦ Fin.castAdd K i ∈ S).map
        ⟨Fin.castAdd K, Fin.castAdd_injective m K⟩ ∪
      (Finset.univ.filter fun j : Fin K ↦ Fin.natAdd m j ∈ S).map
        ⟨Fin.natAdd m, Fin.natAdd_injective K m⟩ = S := by
  ext q; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk]
  refine Fin.addCases (fun i ↦ ⟨?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩)
      (fun j ↦ ⟨?_, fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩) q
  · rintro (⟨_, hi', hEq⟩ | ⟨_, _, hEq⟩)
    · exact hEq ▸ hi'
    · have h1 := congrArg Fin.val hEq; simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega
  · rintro (⟨_, _, hEq⟩ | ⟨_, hj', hEq⟩)
    · have h1 := congrArg Fin.val hEq; simp only [Fin.val_castAdd, Fin.val_natAdd] at h1; omega
    · exact hEq ▸ hj'

private lemma mulVec_det_inv_smul_cramer {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {rhs : Fin n → ℝ} (hdet : M.det ≠ 0) : M *ᵥ (M.det⁻¹ • M.cramer rhs) = rhs := by
  rw [Matrix.mulVec_smul, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
    inv_mul_cancel₀ hdet, one_smul]

private lemma cramer_eq_det_smul_of_mulVec_eq' {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {rhs x : Fin n → ℝ} (hdet : M.det ≠ 0) (hmul : M *ᵥ x = rhs) :
    x = M.det⁻¹ • M.cramer rhs := by
  have hc : M.adjugate *ᵥ rhs = M.det • x := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Matrix.cramer_eq_adjugate_mulVec] at hc
  ext r; have hr := congrFun hc r; simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢
  rw [hr, inv_mul_cancel_left₀ hdet]

private lemma det_ne_zero_of_linearIndependent_rows' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hli : LinearIndependent ℝ (fun i : Fin n ↦ M i)) : M.det ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k ↦ b.repr (Pi.single r 1) k
  have hCM : C * M = 1 := by
    refine Matrix.ext fun r j ↦ ?_
    have hsum := congrFun (b.sum_repr (Pi.single r 1)) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      show ∀ k, b k = M k from fun k ↦ by simp [b], Pi.single_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]; simpa only [C, Matrix.of_apply, eq_comm] using hsum
  intro hdet0
  have h1 : (1 : ℝ) = C.det * M.det := by rw [← Matrix.det_one (n := Fin n), ← hCM, Matrix.det_mul]
  rw [hdet0, mul_zero] at h1; exact one_ne_zero h1

private lemma linearIndependent_rows_of_det_ne_zero' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : M.det ≠ 0) : LinearIndependent ℝ (fun i : Fin n ↦ M i) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hMc : Mᵀ *ᵥ c = 0 := by
    ext j; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using congrFun hc j
  have hadj := congrArg (Mᵀ.adjugate *ᵥ ·) hMc
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
  intro i; exact (mul_eq_zero.mp (congrFun hadj i)).resolve_left hdet

/-- Every extreme point of a polyhedron with K cuts is determined by Cramer's rule on an invertible
augmented system combining n - k rows of A and k active cuts for some k ≤ min n K. -/
theorem exists_cramer_of_mem_extremePoints_polyhedronWithCuts {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {cuts : Fin K → (Fin n → ℝ) × ℝ} {x : Fin n → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (polyhedronWithCuts A b cuts)) :
    ∃ (k : ℕ) (hk : k ≤ n) (_hkK : k ≤ K) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K),
      (augMatrix hk A f (fun j ↦ (cuts (ℓ j)).1)).det ≠ 0 ∧
      x = (augMatrix hk A f (fun j ↦ (cuts (ℓ j)).1)).det⁻¹ •
        (augMatrix hk A f (fun j ↦ (cuts (ℓ j)).1)).cramer
          (augRhs hk b f (fun j ↦ (cuts (ℓ j)).2)) := by
  classical
  rw [polyhedronWithCuts_eq_halfspacePolyhedron] at hx
  obtain ⟨g, hdet_g, hx_g⟩ := exists_emb_cramer_of_mem_extremePoints_halfspacePolyhedron hx
  let M_g := (augConstraintsMatrix A cuts).submatrix g id
  let rhs_g := augConstraintsRhs b cuts ∘ g
  have hmul_g : M_g *ᵥ x = rhs_g := hx_g ▸ mulVec_det_inv_smul_cramer hdet_g
  let g_img := Finset.univ.image g
  let sA := Finset.univ.filter fun i : Fin m ↦ Fin.castAdd K i ∈ g_img
  let sC := Finset.univ.filter fun j : Fin K ↦ Fin.natAdd m j ∈ g_img
  have hcard_sum : sA.card + sC.card = n := by
    have h := congrArg Finset.card (castAdd_natAdd_union_eq g_img)
    rw [Finset.card_union_of_disjoint (castAdd_natAdd_disjoint sA sC), Finset.card_map,
      Finset.card_map, Finset.card_image_of_injective _ g.injective, Finset.card_univ,
      Fintype.card_fin] at h; exact h
  let k := sC.card; have hk : k ≤ n := by omega
  have hkK : k ≤ K := by simpa [k] using (Finset.card_le_univ sC).trans_eq (Fintype.card_fin K)
  have hsA : sA.card = n - k := by omega
  let f := sA.orderEmbOfFin hsA; let ℓ := sC.orderEmbOfFin rfl
  let rowIdx' : Fin ((n - k) + k) → Fin (m + K) :=
    Fin.append (fun a ↦ Fin.castAdd K (f a)) (fun j ↦ Fin.natAdd m (ℓ j))
  have hrow'_mem (q : Fin ((n - k) + k)) : rowIdx' q ∈ Set.range g := by
    induction q using Fin.addCases with
    | left a =>
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (sA.orderEmbOfFin_mem hsA a)).2
      exact ⟨r, by simpa [rowIdx'] using hr⟩
    | right j =>
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (sC.orderEmbOfFin_mem rfl j)).2
      exact ⟨r, by simpa [rowIdx'] using hr⟩
  have hrow'_inj : Function.Injective rowIdx' := by
    intro q₁ q₂ hEq; induction q₁ using Fin.addCases with
    | left a₁ => induction q₂ using Fin.addCases with
      | left a₂ => simp only [rowIdx', Fin.append_left] at hEq
                   rw [f.injective (Fin.castAdd_injective m K hEq)]
      | right j₂ => simp only [rowIdx', Fin.append_left, Fin.append_right] at hEq
                    have h1 := congrArg Fin.val hEq
                    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1; omega
    | right j₁ => induction q₂ using Fin.addCases with
      | left a₂ => simp only [rowIdx', Fin.append_right, Fin.append_left] at hEq
                   have h1 := congrArg Fin.val hEq
                   simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega
      | right j₂ => simp only [rowIdx', Fin.append_right] at hEq
                    rw [ℓ.injective (Fin.natAdd_injective K m hEq)]
  let rowIdx : Fin n → Fin (m + K) := fun i ↦ rowIdx' (i.cast (Nat.sub_add_cancel hk).symm)
  choose σ hσ using fun i : Fin n ↦ hrow'_mem (i.cast (Nat.sub_add_cancel hk).symm)
  have hσ_inj : Function.Injective σ := fun i₁ i₂ hEq ↦ by
    have hrow : rowIdx i₁ = rowIdx i₂ := by
      dsimp only [rowIdx]; rw [← hσ i₁, ← hσ i₂, hEq]
    exact Fin.ext (by simpa using congrArg Fin.val (hrow'_inj hrow))
  let e : Equiv.Perm (Fin n) :=
    Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩)
  let M := augMatrix hk A f (fun j ↦ (cuts (ℓ j)).1)
  let rhs := augRhs hk b f (fun j ↦ (cuts (ℓ j)).2)
  have hcast_eq (q : Fin ((n - k) + k)) : g (e (q.cast (Nat.sub_add_cancel hk))) = rowIdx' q := by
    change g (σ (q.cast (Nat.sub_add_cancel hk))) = rowIdx' q
    rw [hσ]; exact congrArg rowIdx' (Fin.ext rfl)
  have hM_eq : M = M_g.submatrix e id := by
    ext i s; obtain ⟨q, rfl⟩ : ∃ q : Fin ((n - k) + k), q.cast (Nat.sub_add_cancel hk) = i :=
      ⟨i.cast (Nat.sub_add_cancel hk).symm, by ext; simp⟩
    induction q using Fin.addCases with
    | left a => simp [M, M_g, rowIdx', hcast_eq (Fin.castAdd k a)]
    | right j => simp [M, M_g, rowIdx', hcast_eq (Fin.natAdd (n - k) j)]
  have hrhs_eq : rhs = rhs_g ∘ e := by
    ext i; obtain ⟨q, rfl⟩ : ∃ q : Fin ((n - k) + k), q.cast (Nat.sub_add_cancel hk) = i :=
      ⟨i.cast (Nat.sub_add_cancel hk).symm, by ext; simp⟩
    induction q using Fin.addCases with
    | left a => simp [rhs, rhs_g, rowIdx', hcast_eq (Fin.castAdd k a)]
    | right j => simp [rhs, rhs_g, rowIdx', hcast_eq (Fin.natAdd (n - k) j)]
  have hdet : M.det ≠ 0 := by
    rw [hM_eq, Matrix.det_permute]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hdet_g
  have hmul : M *ᵥ x = rhs := by
    ext i; simpa [hM_eq, hrhs_eq, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using
      congrFun hmul_g (e i)
  exact ⟨k, hk, hkK, f, ℓ, hdet, cramer_eq_det_smul_of_mulVec_eq' hdet hmul⟩

/-- Steinitz basis-exchange theorem for a single active linear cut (K = 1). -/
theorem exists_k_one_cramer_of_cut_active {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {cuts : Fin 1 → (Fin n → ℝ) × ℝ} {x : Fin n → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (polyhedronWithCuts A b cuts))
    (hactive : (cuts 0).1 ⬝ᵥ x = (cuts 0).2) (hne0 : (cuts 0).1 ≠ 0) :
    ∃ f : Fin (n - 1) ↪o Fin m,
      (augMatrix hn A f (fun _ : Fin 1 ↦ (cuts 0).1)).det ≠ 0 ∧
      x = (augMatrix hn A f (fun _ : Fin 1 ↦ (cuts 0).1)).det⁻¹ •
        (augMatrix hn A f (fun _ : Fin 1 ↦ (cuts 0).1)).cramer
          (augRhs hn b f (fun _ : Fin 1 ↦ (cuts 0).2)) := by
  classical
  obtain ⟨k, hk, _hkK, f₀, ℓ₀, hdet₀, hx₀⟩ :=
    exists_cramer_of_mem_extremePoints_polyhedronWithCuts hx
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have hmul₀ : augMatrix hk A f₀ (fun j ↦ (cuts (ℓ₀ j)).1) *ᵥ x =
        augRhs hk b f₀ (fun j ↦ (cuts (ℓ₀ j)).2) := hx₀ ▸ mulVec_det_inv_smul_cramer hdet₀
    have hA_eq : ∀ r : Fin (n - 0), A (f₀ r) ⬝ᵥ x = b (f₀ r) :=
      ((augMatrix_mulVec_eq_augRhs_iff hk A b f₀ _ _ x).mp hmul₀).1
    have hli₀ : LinearIndependent ℝ (fun r : Fin (n - 0) ↦ A (f₀ r)) := by
      let e₀ : Fin (n - 0) ≃ Fin n := finCongr (Nat.sub_zero n)
      have heq : (fun r : Fin (n - 0) ↦ A (f₀ r)) =
          (fun i : Fin n ↦ augMatrix hk A f₀ (fun j ↦ (cuts (ℓ₀ j)).1) i) ∘ e₀ := by
        ext r s; have hcast : e₀ r = (Fin.castAdd 0 r).cast (Nat.sub_add_cancel hk) := by
          ext; simp [e₀]
        rw [Function.comp_apply, hcast, augMatrix_castAdd]
      rw [heq]; exact (linearIndependent_rows_of_det_ne_zero' _ hdet₀).comp e₀ e₀.injective
    have : Nonempty (Fin (n - 0)) := ⟨⟨0, by omega⟩⟩
    let bas := basisOfLinearIndependentOfCardEqFinrank hli₀ (by simp)
    have hbas_apply (r : Fin (n - 0)) : bas r = A (f₀ r) := by simp [bas]
    have hrepr_ne : bas.repr (cuts 0).1 ≠ 0 := fun h0 ↦
      hne0 (by simpa [h0] using (bas.sum_repr (cuts 0).1).symm)
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (n - 0), bas.coord r₀ (cuts 0).1 ≠ 0 := by
      by_contra hall; push Not at hall; exact hrepr_ne (Finsupp.ext hall)
    let s : Finset (Fin m) := (Finset.univ.erase r₀).image f₀
    have hs_card : s.card = n - 1 := by
      rw [Finset.card_image_of_injective _ f₀.injective,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.sub_zero]
    let f : Fin (n - 1) ↪o Fin m := s.orderEmbOfFin hs_card
    have hf_spec : ∀ a : Fin (n - 1), ∃ r : Fin (n - 0), r ≠ r₀ ∧ f₀ r = f a := fun a ↦ by
      obtain ⟨r, hr_erase, hr_eq⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs_card a)
      exact ⟨r, (Finset.mem_erase.mp hr_erase).1, hr_eq⟩
    let M := augMatrix hn A f (fun _ : Fin 1 ↦ (cuts 0).1)
    let rhs := augRhs hn b f (fun _ : Fin 1 ↦ (cuts 0).2)
    have hli_M : LinearIndependent ℝ (fun i : Fin n ↦ M i) := by
      rw [Fintype.linearIndependent_iff]; intro w hw
      let e₁ : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
      have hsum : (∑ a : Fin (n - 1), w (e₁ (Fin.castAdd 1 a)) • A (f a)) +
          w (e₁ (Fin.natAdd (n - 1) 0)) • (cuts 0).1 = 0 := by
        rw [← Equiv.sum_comp e₁ (fun i ↦ w i • M i), Fin.sum_univ_add, Fin.sum_univ_one] at hw
        have hleft (a : Fin (n - 1)) : M (e₁ (Fin.castAdd 1 a)) = A (f a) :=
          augMatrix_castAdd hn A f _ a
        have hright : M (e₁ (Fin.natAdd (n - 1) 0)) = (cuts 0).1 := augMatrix_natAdd hn A f _ 0
        simpa [hleft, hright] using hw
      have hcoord := congrArg (bas.coord r₀) hsum
      simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul] at hcoord
      have hvanish (a : Fin (n - 1)) : bas.coord r₀ (A (f a)) = 0 := by
        obtain ⟨r, hr_ne, hr_eq⟩ := hf_spec a
        rw [← hr_eq, ← hbas_apply r, bas.coord_apply, bas.repr_self,
          Finsupp.single_eq_of_ne hr_ne.symm]
      simp only [hvanish, mul_zero, Finset.sum_const_zero, zero_add] at hcoord
      have ht0 : w (e₁ (Fin.natAdd (n - 1) 0)) = 0 := (mul_eq_zero.mp hcoord).resolve_right hr₀
      rw [ht0, zero_smul, add_zero] at hsum
      have hf_li : LinearIndependent ℝ (fun a : Fin (n - 1) ↦ A (f a)) := by
        choose φ hφ using hf_spec
        have hφ_inj : Function.Injective φ := fun a₁ a₂ hEq ↦
          f.injective (by rw [← (hφ a₁).2, ← (hφ a₂).2, hEq])
        have heq_f : (fun a : Fin (n - 1) ↦ A (f a)) = (fun r : Fin (n - 0) ↦ A (f₀ r)) ∘ φ := by
          ext a s; rw [Function.comp_apply, (hφ a).2]
        rw [heq_f]; exact hli₀.comp φ hφ_inj
      have hw_left := (Fintype.linearIndependent_iff.mp hf_li) _ hsum
      intro i; obtain ⟨q, rfl⟩ := e₁.surjective i
      refine Fin.addCases (fun a ↦ hw_left a) (fun j ↦ ?_) q; fin_cases j; exact ht0
    have hdet : M.det ≠ 0 := det_ne_zero_of_linearIndependent_rows' M hli_M
    have hmul : M *ᵥ x = rhs := by
      rw [augMatrix_mulVec_eq_augRhs_iff]; refine ⟨fun a ↦ ?_, fun _ ↦ hactive⟩
      obtain ⟨r, _, hr_eq⟩ := hf_spec a; exact hr_eq ▸ hA_eq r
    exact ⟨f, hdet, cramer_eq_det_smul_of_mulVec_eq' hdet hmul⟩
  · have hcut₁ : (fun j : Fin 1 ↦ (cuts (ℓ₀ j)).1) = fun _ ↦ (cuts 0).1 :=
      funext fun j ↦ by rw [Subsingleton.elim (ℓ₀ j) 0]
    have hcut₂ : (fun j : Fin 1 ↦ (cuts (ℓ₀ j)).2) = fun _ ↦ (cuts 0).2 :=
      funext fun j ↦ by rw [Subsingleton.elim (ℓ₀ j) 0]
    rw [hcut₁] at hdet₀ hx₀; rw [hcut₂] at hx₀; exact ⟨f₀, hdet₀, hx₀⟩

private lemma polyhedronWithCuts_extremePoints_facts {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {cuts : Fin K → (Fin n → ℝ) × ℝ}
    (hne : (polyhedronWithCuts A b cuts).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    (Set.extremePoints ℝ (polyhedronWithCuts A b cuts)).Finite ∧
      (Set.extremePoints ℝ (polyhedronWithCuts A b cuts)).Nonempty := by
  have hne' : ((augConstraintsMatrix A cuts).halfspacePolyhedron
      (augConstraintsRhs b cuts)).Nonempty := by rwa [← polyhedronWithCuts_eq_halfspacePolyhedron]
  have hbdd' : Bornology.IsBounded
      ((augConstraintsMatrix A cuts).halfspacePolyhedron (augConstraintsRhs b cuts)) := by
    rw [← polyhedronWithCuts_eq_halfspacePolyhedron]; exact isBounded_polyhedronWithCuts cuts hbdd
  have hcomp' : IsCompact ((augConstraintsMatrix A cuts).halfspacePolyhedron
      (augConstraintsRhs b cuts)) :=
    Metric.isCompact_of_isClosed_isBounded
      ((augConstraintsMatrix A cuts).isClosed_halfspacePolyhedron _) hbdd'
  rw [polyhedronWithCuts_eq_halfspacePolyhedron]
  exact ⟨Matrix.finite_extremePoints_halfspacePolyhedron _ _, hcomp'.extremePoints_nonempty hne'⟩

/-- Whenever polyhedronWithCuts is nonempty and A.halfspacePolyhedron b is bounded, the
lexicographic optimal vertex equals the Cramer point of an invertible augmented system. -/
theorem cramer_eq_polytopeLexOpt_of_cuts {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} (c : Fin n → ℝ)
    {cuts : Fin K → (Fin n → ℝ) × ℝ}
    (hne : (polyhedronWithCuts A b cuts).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    ∃ (k : ℕ) (hk : k ≤ n) (_hkK : k ≤ K) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K),
      (augMatrix hk A f (fun j ↦ (cuts (ℓ j)).1)).det ≠ 0 ∧
      polytopeLexOpt (polyhedronWithCuts A b cuts) c =
        (augMatrix hk A f (fun j ↦ (cuts (ℓ j)).1)).det⁻¹ •
          (augMatrix hk A f (fun j ↦ (cuts (ℓ j)).1)).cramer
            (augRhs hk b f (fun j ↦ (cuts (ℓ j)).2)) := by
  obtain ⟨hext_fin, hext_ne⟩ := polyhedronWithCuts_extremePoints_facts hne hbdd
  exact exists_cramer_of_mem_extremePoints_polyhedronWithCuts
    (polytopeLexOpt_mem_extremePoints c hext_fin hext_ne)

private lemma polytopeLexKey_lt_convex_comb' {n : ℕ} {c w xStar : Fin n → ℝ}
    {t : ℝ} (ht0 : 0 < t) (hne : w ≠ xStar)
    (hle : polytopeLexKey c w ≤ polytopeLexKey c xStar) :
    polytopeLexKey c w < polytopeLexKey c ((1 - t) • w + t • xStar) := by
  rw [polytopeLexKey_le_iff] at hle; rw [polytopeLexKey_lt_iff]
  rcases hle with hobj | ⟨hobj, hlex⟩
  · left; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; nlinarith
  · right
    refine ⟨by rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hobj]; ring, ?_⟩
    obtain ⟨r₀, hr₀_pref, hr₀_lt⟩ := lt_of_le_of_ne hlex fun heq ↦ hne (congrArg ofLex heq)
    refine ⟨r₀, fun j hj ↦ ?_, ?_⟩
    · simp only [Pi.toLex_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hj' : w j = xStar j := hr₀_pref j hj; rw [hj']; ring
    · simp only [Pi.toLex_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hr₀_lt' : w r₀ < xStar r₀ := hr₀_lt; nlinarith

/-- For a single cut (K = 1) in dimension n ≥ 1, whenever the cut separates the uncut optimum
while leaving the cut polyhedron nonempty, the new optimum uses a k = 1 Cramer basis. -/
theorem cramer_k_one_eq_polytopeLexOpt_of_separated {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} (c : Fin n → ℝ)
    {cuts : Fin 1 → (Fin n → ℝ) × ℝ}
    (hne : (polyhedronWithCuts A b cuts).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (hsep : polytopeLexOpt (A.halfspacePolyhedron b) c ∉ polyhedronWithCuts A b cuts) :
    ∃ f : Fin (n - 1) ↪o Fin m,
      (augMatrix hn A f (fun _ : Fin 1 ↦ (cuts 0).1)).det ≠ 0 ∧
      polytopeLexOpt (polyhedronWithCuts A b cuts) c =
        (augMatrix hn A f (fun _ : Fin 1 ↦ (cuts 0).1)).det⁻¹ •
          (augMatrix hn A f (fun _ : Fin 1 ↦ (cuts 0).1)).cramer
            (augRhs hn b f (fun _ : Fin 1 ↦ (cuts 0).2)) := by
  let xStar := polytopeLexOpt (A.halfspacePolyhedron b) c
  let xOpt := polytopeLexOpt (polyhedronWithCuts A b cuts) c
  have hne_base : (A.halfspacePolyhedron b).Nonempty :=
    hne.mono (polyhedronWithCuts_subset_halfspacePolyhedron A b cuts)
  have hcomp_base : IsCompact (A.halfspacePolyhedron b) :=
    Metric.isCompact_of_isClosed_isBounded (A.isClosed_halfspacePolyhedron b) hbdd
  have hxStar_mem : xStar ∈ A.halfspacePolyhedron b :=
    polytopeLexOpt_mem c (Matrix.finite_extremePoints_halfspacePolyhedron A b)
      (hcomp_base.extremePoints_nonempty hne_base)
  have hsep_lt : (cuts 0).2 < (cuts 0).1 ⬝ᵥ xStar := by
    by_contra hle; push Not at hle
    exact hsep (mem_polyhedronWithCuts_iff.mpr
      ⟨Matrix.mem_halfspacePolyhedron_iff.mp hxStar_mem, fun j ↦ (Subsingleton.elim j 0) ▸ hle⟩)
  obtain ⟨hext_fin, hext_ne⟩ := polyhedronWithCuts_extremePoints_facts hne hbdd
  have hxOpt_ext := polytopeLexOpt_mem_extremePoints c hext_fin hext_ne
  have hxOpt_mem : xOpt ∈ polyhedronWithCuts A b cuts := extremePoints_subset hxOpt_ext
  have hxOpt_le : (cuts 0).1 ⬝ᵥ xOpt ≤ (cuts 0).2 := (mem_polyhedronWithCuts_iff.mp hxOpt_mem).2 0
  have hne0 : (cuts 0).1 ≠ 0 := fun h0 ↦ by
    have h1 : (cuts 0).1 ⬝ᵥ xOpt = 0 := by simp [h0]
    have h2 : (cuts 0).1 ⬝ᵥ xStar = 0 := by simp [h0]
    linarith
  have hactive : (cuts 0).1 ⬝ᵥ xOpt = (cuts 0).2 := by
    by_contra hne_act
    have hlt_cut : (cuts 0).1 ⬝ᵥ xOpt < (cuts 0).2 := lt_of_le_of_ne hxOpt_le hne_act
    let denom : ℝ := (cuts 0).1 ⬝ᵥ xStar - (cuts 0).1 ⬝ᵥ xOpt
    have hdenom_pos : 0 < denom := by dsimp [denom]; linarith
    let t : ℝ := ((cuts 0).2 - (cuts 0).1 ⬝ᵥ xOpt) / denom
    have ht0 : 0 < t := div_pos (by linarith) hdenom_pos
    have ht1 : t < 1 := (div_lt_one hdenom_pos).mpr (by dsimp [denom]; linarith)
    let x_t : Fin n → ℝ := (1 - t) • xOpt + t • xStar
    have hxt_base : x_t ∈ A.halfspacePolyhedron b := (A.convex_halfspacePolyhedron b)
      (polyhedronWithCuts_subset_halfspacePolyhedron A b cuts hxOpt_mem)
      hxStar_mem (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    have hxt_cut : (cuts 0).1 ⬝ᵥ x_t = (cuts 0).2 := by
      dsimp [x_t]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have ht_mul := div_mul_cancel₀ ((cuts 0).2 - (cuts 0).1 ⬝ᵥ xOpt) hdenom_pos.ne'
      dsimp [denom] at ht_mul; linarith
    have hxt_mem : x_t ∈ polyhedronWithCuts A b cuts := mem_polyhedronWithCuts_iff.mpr
      ⟨Matrix.mem_halfspacePolyhedron_iff.mp hxt_base, fun j ↦ (Subsingleton.elim j 0) ▸ hxt_cut.le⟩
    have hx_ne : xOpt ≠ xStar := fun hEq ↦
      hsep (by dsimp only [xOpt, xStar] at hEq; exact hEq ▸ hxOpt_mem)
    have hlex_lt : polytopeLexKey c xOpt < polytopeLexKey c x_t :=
      polytopeLexKey_lt_convex_comb' ht0 hx_ne (polytopeLexOpt_isMaxOn_lex c hne_base hbdd
        (polyhedronWithCuts_subset_halfspacePolyhedron A b cuts hxOpt_mem))
    have hmax_aug : IsMaxOn (polytopeLexKey c) (polyhedronWithCuts A b cuts) xOpt := by
      dsimp only [xOpt]; rw [polyhedronWithCuts_eq_halfspacePolyhedron]
      refine polytopeLexOpt_isMaxOn_lex c (by rwa [← polyhedronWithCuts_eq_halfspacePolyhedron]) ?_
      rw [← polyhedronWithCuts_eq_halfspacePolyhedron]; exact isBounded_polyhedronWithCuts cuts hbdd
    exact hlex_lt.not_ge (hmax_aug hxt_mem)
  exact exists_k_one_cramer_of_cut_active hn hxOpt_ext hactive hne0

end ExtremeCramerCuts

/-! ### Section 4: Sensitivity Polynomial Arrangement and Piecewise Closed-Form Optima -/

section SensitivityStrata

/-- Canonical candidate Cramer basis for m base constraints, n ambient variables, and K cuts. -/
structure LPCand (m n K : ℕ) where
  /-- Number of active cuts `k ≤ min n K`. -/
  k : Fin (min n K + 1)
  /-- Subset of active base constraint rows of size `n - k`. -/
  rowSet : Finset (Fin m)
  rowCard : rowSet.card = n - k.1
  /-- Subset of active cut indices of size `k`. -/
  cutSet : Finset (Fin K)
  cutCard : cutSet.card = k.1
  deriving DecidableEq

lemma LPCand.hk_le_n {m n K : ℕ} (cand : LPCand m n K) : cand.k.1 ≤ n :=
  le_trans (Nat.lt_succ_iff.mp cand.k.2) (min_le_left _ _)

lemma LPCand.hk_le_K {m n K : ℕ} (cand : LPCand m n K) : cand.k.1 ≤ K :=
  le_trans (Nat.lt_succ_iff.mp cand.k.2) (min_le_right _ _)

/-- Ordered embedding of the n - k active base constraint rows of a candidate. -/
def LPCand.rowEmb {m n K : ℕ} (cand : LPCand m n K) : Fin (n - cand.k.1) ↪o Fin m :=
  cand.rowSet.orderEmbOfFin cand.rowCard

/-- Ordered embedding of the k active cut rows of a candidate. -/
def LPCand.cutEmb {m n K : ℕ} (cand : LPCand m n K) : Fin cand.k.1 ↪o Fin K :=
  cand.cutSet.orderEmbOfFin cand.cutCard

/-- Construct an LPCand from explicit order embeddings f and ell. -/
def LPCand.ofEmb {m n K k : ℕ} (hk : k ≤ n) (hkK : k ≤ K)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) : LPCand m n K where
  k := ⟨k, Nat.lt_succ_of_le (le_min hk hkK)⟩
  rowSet := Finset.univ.image f
  rowCard := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  cutSet := Finset.univ.image ℓ
  cutCard := by
    rw [Finset.card_image_of_injective _ ℓ.injective, Finset.card_univ, Fintype.card_fin]

private lemma LPCand.rowEmb_ofEmb {m n K k : ℕ} (hk : k ≤ n) (hkK : k ≤ K)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) :
    (LPCand.ofEmb hk hkK f ℓ).rowEmb = f :=
  (Finset.orderEmbOfFin_unique' _ fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)).symm

private lemma LPCand.cutEmb_ofEmb {m n K k : ℕ} (hk : k ≤ n) (hkK : k ≤ K)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) :
    (LPCand.ofEmb hk hkK f ℓ).cutEmb = ℓ :=
  (Finset.orderEmbOfFin_unique' _ fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)).symm

instance (m n K : ℕ) : Fintype (LPCand m n K) :=
  Fintype.ofEquiv
    ((k : Fin (min n K + 1)) ×
      {s : Finset (Fin m) // s.card = n - k.1} × {t : Finset (Fin K) // t.card = k.1})
    { toFun := fun ⟨k, ⟨s, hs⟩, ⟨t, ht⟩⟩ ↦ ⟨k, s, hs, t, ht⟩
      invFun := fun cand ↦ ⟨cand.k, ⟨cand.rowSet, cand.rowCard⟩, ⟨cand.cutSet, cand.cutCard⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Exact binomial count of candidate bases LPCand m n K. -/
theorem card_lpcand_eq_choose (m n K : ℕ) :
    Fintype.card (LPCand m n K) = Nat.choose (m + K) n := by
  let e : LPCand m n K ≃ {S : Finset (Fin (m + K)) // S.card = n} :=
    { toFun := fun cand ↦
        ⟨cand.rowSet.map ⟨Fin.castAdd K, Fin.castAdd_injective m K⟩ ∪
          cand.cutSet.map ⟨Fin.natAdd m, Fin.natAdd_injective K m⟩, by
          rw [Finset.card_union_of_disjoint (castAdd_natAdd_disjoint cand.rowSet cand.cutSet),
            Finset.card_map, Finset.card_map, cand.rowCard, cand.cutCard]
          exact Nat.sub_add_cancel cand.hk_le_n⟩
      invFun := fun S ↦
        let sA := Finset.univ.filter fun i : Fin m ↦ Fin.castAdd K i ∈ S.1
        let sC := Finset.univ.filter fun j : Fin K ↦ Fin.natAdd m j ∈ S.1
        have hsum : sA.card + sC.card = n := by
          rw [← Finset.card_map ⟨Fin.castAdd K, Fin.castAdd_injective m K⟩,
            ← Finset.card_map ⟨Fin.natAdd m, Fin.natAdd_injective K m⟩,
            ← Finset.card_union_of_disjoint (castAdd_natAdd_disjoint sA sC),
            castAdd_natAdd_union_eq S.1, S.2]
        have hk_le_K : sC.card ≤ K := by
          simpa using (Finset.card_le_univ sC).trans_eq (Fintype.card_fin K)
        { k := ⟨sC.card, Nat.lt_succ_of_le (le_min (by omega) hk_le_K)⟩
          rowSet := sA, rowCard := by simp; omega, cutSet := sC, cutCard := rfl }
      left_inv := fun cand ↦ by
        let S := cand.rowSet.map ⟨Fin.castAdd K, Fin.castAdd_injective m K⟩ ∪
          cand.cutSet.map ⟨Fin.natAdd m, Fin.natAdd_injective K m⟩
        have hcut : (Finset.univ.filter fun j : Fin K ↦ Fin.natAdd m j ∈ S) = cand.cutSet := by
          ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨by rintro (⟨_, _, hEq⟩ | ⟨_, hj', hEq⟩)
                    · have h1 := congrArg Fin.val hEq
                      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1; omega
                    · exact (Fin.natAdd_injective K m hEq) ▸ hj',
            fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
        have hrow : (Finset.univ.filter fun i : Fin m ↦ Fin.castAdd K i ∈ S) = cand.rowSet := by
          ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨by rintro (⟨_, hi', hEq⟩ | ⟨_, _, hEq⟩)
                    · exact (Fin.castAdd_injective m K hEq) ▸ hi'
                    · have h1 := congrArg Fin.val hEq
                      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega,
            fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
        rcases cand with ⟨k, rowSet, rowCard, cutSet, cutCard⟩
        have hkcard : (Finset.univ.filter fun j : Fin K ↦ Fin.natAdd m j ∈ S).card = k.1 := by
          rw [hcut, cutCard]
        simp only [LPCand.mk.injEq]; exact ⟨Fin.ext hkcard, hrow, hcut⟩
      right_inv := fun S ↦ Subtype.ext (castAdd_natAdd_union_eq S.1) }
  rw [Fintype.card_congr e]
  have heq : Fintype.card {S : Finset (Fin (m + K)) // S.card = n} =
      (Finset.powersetCard n (Finset.univ : Finset (Fin (m + K)))).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Index type for the polynomial arrangement governing LP sensitivity under K linear cuts. -/
inductive LPSensIdx (m n K : ℕ)
  | cutSep (j : Fin K)
  | augDet (cand : LPCand m n K)
  | edgeFeas (cand : LPCand m n K) (i : Fin m) (hi : i ∉ cand.rowSet)
  | cutFeas (cand : LPCand m n K) (j' : Fin K) (hj' : j' ∉ cand.cutSet)
  | objDiff (cand₁ cand₂ : LPCand m n K)
  | coordDiff (cand₁ cand₂ : LPCand m n K) (r : Fin n)
  deriving DecidableEq

/-- Predicate selecting the low-degree constructors (cutSep, augDet, edgeFeas, cutFeas). -/
def LPSensIdx.isLowDeg {m n K : ℕ} : LPSensIdx m n K → Bool
  | .cutSep _ => true | .augDet _ => true | .edgeFeas _ _ _ => true
  | .cutFeas _ _ _ => true | .objDiff _ _ => false | .coordDiff _ _ _ => false

@[simp] lemma LPSensIdx.isLowDeg_cutSep {m n K : ℕ} (j : Fin K) :
    (LPSensIdx.cutSep (m := m) (n := n) j).isLowDeg = true := rfl

@[simp] lemma LPSensIdx.isLowDeg_augDet {m n K : ℕ} (cand : LPCand m n K) :
    (LPSensIdx.augDet cand).isLowDeg = true := rfl

@[simp] lemma LPSensIdx.isLowDeg_edgeFeas {m n K : ℕ} (cand : LPCand m n K) (i : Fin m)
    (hi : i ∉ cand.rowSet) : (LPSensIdx.edgeFeas cand i hi).isLowDeg = true := rfl

@[simp] lemma LPSensIdx.isLowDeg_cutFeas {m n K : ℕ} (cand : LPCand m n K) (j' : Fin K)
    (hj' : j' ∉ cand.cutSet) : (LPSensIdx.cutFeas cand j' hj').isLowDeg = true := rfl

@[simp] lemma LPSensIdx.isLowDeg_objDiff {m n K : ℕ} (cand₁ cand₂ : LPCand m n K) :
    (LPSensIdx.objDiff cand₁ cand₂).isLowDeg = false := rfl

@[simp] lemma LPSensIdx.isLowDeg_coordDiff {m n K : ℕ} (cand₁ cand₂ : LPCand m n K) (r : Fin n) :
    (LPSensIdx.coordDiff cand₁ cand₂ r).isLowDeg = false := rfl

/-- Disjoint-sum equivalence decomposing LPSensIdx m n K into its six constructor families. -/
def lpsensIdxEquivSum (m n K : ℕ) :
    LPSensIdx m n K ≃
      Fin K ⊕ LPCand m n K ⊕ {p : LPCand m n K × Fin m // p.2 ∉ p.1.rowSet} ⊕
        {p : LPCand m n K × Fin K // p.2 ∉ p.1.cutSet} ⊕
        (LPCand m n K × LPCand m n K) ⊕ (LPCand m n K × LPCand m n K × Fin n) where
  toFun
    | .cutSep j => Sum.inl j
    | .augDet cand => Sum.inr (Sum.inl cand)
    | .edgeFeas cand i hi => Sum.inr (Sum.inr (Sum.inl ⟨(cand, i), hi⟩))
    | .cutFeas cand j' hj' => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(cand, j'), hj'⟩)))
    | .objDiff c₁ c₂ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c₁, c₂)))))
    | .coordDiff c₁ c₂ r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c₁, c₂, r)))))
  invFun
    | Sum.inl j => .cutSep j
    | Sum.inr (Sum.inl cand) => .augDet cand
    | Sum.inr (Sum.inr (Sum.inl ⟨(cand, i), hi⟩)) => .edgeFeas cand i hi
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(cand, j'), hj'⟩))) => .cutFeas cand j' hj'
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c₁, c₂))))) => .objDiff c₁ c₂
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c₁, c₂, r))))) => .coordDiff c₁ c₂ r
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with j | cand | ⟨⟨cand, i⟩, hi⟩ | ⟨⟨cand, j'⟩, hj'⟩ | ⟨c₁, c₂⟩ | ⟨c₁, c₂, r⟩ <;> rfl

instance (m n K : ℕ) : Fintype (LPSensIdx m n K) :=
  Fintype.ofEquiv _ (lpsensIdxEquivSum m n K).symm

/-- Polynomial family indexed by LPSensIdx m n K governing LP sensitivity sign strata. -/
noncomputable def lpSensitivityPolys {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (K : ℕ) :
    LPSensIdx m n K → MvPolynomial (Fin (K * (n + 1))) ℝ
  | .cutSep j => cutSepPoly (polytopeLexOpt (A.halfspacePolyhedron b) c) j
  | .augDet cand => augDetPoly cand.hk_le_n A cand.rowEmb cand.cutEmb
  | .edgeFeas cand i _ => edgeFeasPoly cand.hk_le_n A b cand.rowEmb cand.cutEmb i
  | .cutFeas cand j' _ => cutFeasPoly cand.hk_le_n A b cand.rowEmb cand.cutEmb j'
  | .objDiff c₁ c₂ =>
    objDiffPoly c₁.hk_le_n c₂.hk_le_n A b c c₁.rowEmb c₁.cutEmb c₂.rowEmb c₂.cutEmb
  | .coordDiff c₁ c₂ r =>
    coordDiffPoly c₁.hk_le_n c₂.hk_le_n A b c₁.rowEmb c₁.cutEmb c₂.rowEmb c₂.cutEmb r

@[simp] lemma lpSensitivityPolys_cutSep {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (j : Fin K) : lpSensitivityPolys A b c K (.cutSep j) =
      cutSepPoly (polytopeLexOpt (A.halfspacePolyhedron b) c) j := rfl

@[simp] lemma lpSensitivityPolys_augDet {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (cand : LPCand m n K) : lpSensitivityPolys A b c K (.augDet cand) =
      augDetPoly cand.hk_le_n A cand.rowEmb cand.cutEmb := rfl

@[simp] lemma lpSensitivityPolys_edgeFeas {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (cand : LPCand m n K) (i : Fin m) (hi : i ∉ cand.rowSet) :
    lpSensitivityPolys A b c K (.edgeFeas cand i hi) =
      edgeFeasPoly cand.hk_le_n A b cand.rowEmb cand.cutEmb i := rfl

@[simp] lemma lpSensitivityPolys_cutFeas {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (cand : LPCand m n K) (j' : Fin K)
    (hj' : j' ∉ cand.cutSet) : lpSensitivityPolys A b c K (.cutFeas cand j' hj') =
      cutFeasPoly cand.hk_le_n A b cand.rowEmb cand.cutEmb j' := rfl

@[simp] lemma lpSensitivityPolys_objDiff {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (cand₁ cand₂ : LPCand m n K) :
    lpSensitivityPolys A b c K (.objDiff cand₁ cand₂) = objDiffPoly cand₁.hk_le_n cand₂.hk_le_n
      A b c cand₁.rowEmb cand₁.cutEmb cand₂.rowEmb cand₂.cutEmb := rfl

@[simp] lemma lpSensitivityPolys_coordDiff {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (cand₁ cand₂ : LPCand m n K) (r : Fin n) :
    lpSensitivityPolys A b c K (.coordDiff cand₁ cand₂ r) = coordDiffPoly cand₁.hk_le_n
      cand₂.hk_le_n A b cand₁.rowEmb cand₁.cutEmb cand₂.rowEmb cand₂.cutEmb r := rfl

theorem totalDegree_lpSensitivityPolys_cutSep_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (j : Fin K) :
    (lpSensitivityPolys A b c K (.cutSep j)).totalDegree ≤ 1 := totalDegree_cutSepPoly_le _ j

theorem totalDegree_lpSensitivityPolys_augDet_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (cand : LPCand m n K) :
    (lpSensitivityPolys A b c K (.augDet cand)).totalDegree ≤ cand.k.1 :=
  totalDegree_augDetPoly_le cand.hk_le_n A cand.rowEmb cand.cutEmb

theorem totalDegree_lpSensitivityPolys_edgeFeas_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (cand : LPCand m n K) (i : Fin m) (hi : i ∉ cand.rowSet) :
    (lpSensitivityPolys A b c K (.edgeFeas cand i hi)).totalDegree ≤ cand.k.1 :=
  totalDegree_edgeFeasPoly_le cand.hk_le_n A b cand.rowEmb cand.cutEmb i

theorem totalDegree_lpSensitivityPolys_cutFeas_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (cand : LPCand m n K) (j' : Fin K)
    (hj' : j' ∉ cand.cutSet) :
    (lpSensitivityPolys A b c K (.cutFeas cand j' hj')).totalDegree ≤ K :=
  totalDegree_cutFeasPoly_le_of_notMem cand.hk_le_n A b cand.rowEmb cand.cutEmb (by
    rwa [LPCand.cutEmb, Finset.range_orderEmbOfFin, Finset.mem_coe])

theorem totalDegree_lpSensitivityPolys_objDiff_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (cand₁ cand₂ : LPCand m n K) :
    (lpSensitivityPolys A b c K (.objDiff cand₁ cand₂)).totalDegree ≤ cand₁.k.1 + cand₂.k.1 :=
  totalDegree_objDiffPoly_le cand₁.hk_le_n cand₂.hk_le_n A b c
    cand₁.rowEmb cand₁.cutEmb cand₂.rowEmb cand₂.cutEmb

theorem totalDegree_lpSensitivityPolys_coordDiff_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (cand₁ cand₂ : LPCand m n K) (r : Fin n) :
    (lpSensitivityPolys A b c K (.coordDiff cand₁ cand₂ r)).totalDegree ≤ cand₁.k.1 + cand₂.k.1 :=
  totalDegree_coordDiffPoly_le cand₁.hk_le_n cand₂.hk_le_n A b
    cand₁.rowEmb cand₁.cutEmb cand₂.rowEmb cand₂.cutEmb r

/-- Low-degree indices in lpSensitivityPolys have total degree at most max 1 K. -/
theorem totalDegree_lpSensitivityPolys_lowDeg_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {idx : LPSensIdx m n K} (hlow : idx.isLowDeg = true) :
    (lpSensitivityPolys A b c K idx).totalDegree ≤ max 1 K := by
  cases idx with
  | cutSep j => exact (totalDegree_lpSensitivityPolys_cutSep_le A b c j).trans (le_max_left 1 K)
  | augDet cand =>
    exact (totalDegree_lpSensitivityPolys_augDet_le A b c cand).trans
      (cand.hk_le_K.trans (le_max_right 1 K))
  | edgeFeas cand i hi =>
    exact (totalDegree_lpSensitivityPolys_edgeFeas_le A b c cand i hi).trans
      (cand.hk_le_K.trans (le_max_right 1 K))
  | cutFeas cand j' hj' =>
    exact (totalDegree_lpSensitivityPolys_cutFeas_le A b c cand j' hj').trans (le_max_right 1 K)
  | objDiff _ _ => simp at hlow
  | coordDiff _ _ _ => simp at hlow

/-- For K = 1, every low-degree polynomial in lpSensitivityPolys has total degree at most 1. -/
theorem totalDegree_lpSensitivityPolys_lowDeg_singleCut_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {idx : LPSensIdx m n 1} (hlow : idx.isLowDeg = true) :
    (lpSensitivityPolys A b c 1 idx).totalDegree ≤ 1 := by
  simpa using totalDegree_lpSensitivityPolys_lowDeg_le A b c hlow

/-- Uniform total-degree bound max 1 (2 * min n K) across lpSensitivityPolys. -/
theorem lpSensitivityPolys_totalDegree_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (idx : LPSensIdx m n K) :
    (lpSensitivityPolys A b c K idx).totalDegree ≤ max 1 (2 * min n K) := by
  cases idx with
  | cutSep j => exact (totalDegree_lpSensitivityPolys_cutSep_le A b c j).trans (le_max_left _ _)
  | augDet cand =>
    have hk : cand.k.1 ≤ min n K := Nat.lt_succ_iff.mp cand.k.2
    exact (totalDegree_lpSensitivityPolys_augDet_le A b c cand).trans
      (le_trans (by omega) (le_max_right _ _))
  | edgeFeas cand i hi =>
    have hk : cand.k.1 ≤ min n K := Nat.lt_succ_iff.mp cand.k.2
    exact (totalDegree_lpSensitivityPolys_edgeFeas_le A b c cand i hi).trans
      (le_trans (by omega) (le_max_right _ _))
  | cutFeas cand j' hj' =>
    have hk_succ : cand.k.1 + 1 ≤ K := succ_le_of_orderEmbedding_notMem cand.cutEmb (by
      rwa [LPCand.cutEmb, Finset.range_orderEmbOfFin, Finset.mem_coe])
    have hk_n : cand.k.1 ≤ n := cand.hk_le_n
    refine (totalDegree_cutFeasPoly_le cand.hk_le_n A b cand.rowEmb cand.cutEmb j').trans ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have hk0 : cand.k.1 = 0 := by omega
      rw [hk0, zero_add]; exact le_max_left _ _
    · have hmin1 : 1 ≤ min n K := le_min (Nat.pos_of_ne_zero hn) (by omega)
      have hmin2 : cand.k.1 ≤ min n K := Nat.lt_succ_iff.mp cand.k.2
      exact le_trans (by omega) (le_max_right _ _)
  | objDiff c₁ c₂ =>
    exact (totalDegree_lpSensitivityPolys_objDiff_le A b c c₁ c₂).trans
      (le_trans (by have := c₁.k.2; have := c₂.k.2; omega) (le_max_right _ _))
  | coordDiff c₁ c₂ r =>
    exact (totalDegree_lpSensitivityPolys_coordDiff_le A b c c₁ c₂ r).trans
      (le_trans (by have := c₁.k.2; have := c₂.k.2; omega) (le_max_right _ _))

/-- Uniform total-degree bound max 1 (2 * K) across lpSensitivityPolys. -/
theorem lpSensitivityPolys_totalDegree_le' {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (idx : LPSensIdx m n K) :
    (lpSensitivityPolys A b c K idx).totalDegree ≤ max 1 (2 * K) :=
  (lpSensitivityPolys_totalDegree_le A b c idx).trans
    (max_le_max_left 1 (Nat.mul_le_mul_left 2 (min_le_right n K)))

/-- Cardinality upper bound for the polynomial index set LPSensIdx m n K. -/
theorem card_lpsensIdx_le (m n K : ℕ) :
    Fintype.card (LPSensIdx m n K) ≤
      K + Nat.choose (m + K) n * (1 + m + K) + (Nat.choose (m + K) n) ^ 2 * (1 + n) := by
  classical
  rw [Fintype.card_congr (lpsensIdxEquivSum m n K)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  have h1 : Fintype.card {p : LPCand m n K × Fin m // p.2 ∉ p.1.rowSet} ≤
      Nat.choose (m + K) n * m :=
    (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, card_lpcand_eq_choose])
  have h2 : Fintype.card {p : LPCand m n K × Fin K // p.2 ∉ p.1.cutSet} ≤
      Nat.choose (m + K) n * K :=
    (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, card_lpcand_eq_choose])
  rw [card_lpcand_eq_choose]
  have hlin : K + (Nat.choose (m + K) n + (Nat.choose (m + K) n * m + (Nat.choose (m + K) n * K +
      (Nat.choose (m + K) n * Nat.choose (m + K) n +
        Nat.choose (m + K) n * (Nat.choose (m + K) n * n))))) =
      K + Nat.choose (m + K) n * (1 + m + K) + (Nat.choose (m + K) n) ^ 2 * (1 + n) := by ring
  omega

/-- Cardinality bound for the low-degree part of LPSensIdx m n K (hyperplanes when K = 1). -/
theorem card_lpsensIdx_lowDeg_le (m n K : ℕ) :
    Fintype.card {idx : LPSensIdx m n K // idx.isLowDeg = true} ≤
      K + Nat.choose (m + K) n * (1 + m + K) := by
  classical
  let f : {idx : LPSensIdx m n K // idx.isLowDeg = true} →
      Fin K ⊕ LPCand m n K ⊕ (LPCand m n K × Fin m) ⊕ (LPCand m n K × Fin K)
    | ⟨.cutSep j, _⟩ => Sum.inl j
    | ⟨.augDet cand, _⟩ => Sum.inr (Sum.inl cand)
    | ⟨.edgeFeas cand i _, _⟩ => Sum.inr (Sum.inr (Sum.inl (cand, i)))
    | ⟨.cutFeas cand j' _, _⟩ => Sum.inr (Sum.inr (Sum.inr (cand, j')))
  have hf_inj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    rcases x with j₁ | c₁ | ⟨c₁, i₁, hi₁⟩ | ⟨c₁, j₁, hj₁⟩ | ⟨c₁, c₂⟩ | ⟨c₁, c₂, r⟩ <;>
      (try (exfalso; simp at hx; done)) <;>
      rcases y with j₂ | d₂ | ⟨d₂, i₂, hi₂⟩ | ⟨d₂, j₂, hj₂⟩ | ⟨d₁, d₂⟩ | ⟨d₁, d₂, r'⟩ <;>
      (try (exfalso; simp at hy; done)) <;> simp [f] at h <;> simp_all
  refine (Fintype.card_le_of_injective f hf_inj).trans_eq ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_lpcand_eq_choose]; ring

/-- Exact count of the quadratic comparison part of LPSensIdx m n K. -/
theorem card_lpsensIdx_highDeg_eq (m n K : ℕ) :
    Fintype.card {idx : LPSensIdx m n K // idx.isLowDeg = false} =
      (Nat.choose (m + K) n) ^ 2 * (1 + n) := by
  classical
  let e : {idx : LPSensIdx m n K // idx.isLowDeg = false} ≃
      (LPCand m n K × LPCand m n K) ⊕ (LPCand m n K × LPCand m n K × Fin n) :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .objDiff c₁ c₂ => Sum.inl (c₁, c₂)
        | .coordDiff c₁ c₂ r => Sum.inr (c₁, c₂, r)
        | .cutSep _ | .augDet _ | .edgeFeas _ _ _ | .cutFeas _ _ _ => False.elim (by simp at hx)
      invFun := fun
        | Sum.inl (c₁, c₂) => ⟨.objDiff c₁ c₂, rfl⟩
        | Sum.inr (c₁, c₂, r) => ⟨.coordDiff c₁ c₂ r, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> first | (exfalso; simp at hx; done) | rfl
      right_inv := fun y ↦ by rcases y with ⟨c₁, c₂⟩ | ⟨c₁, c₂, r⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_lpcand_eq_choose]; ring

/-- The polynomial family lpSensitivityPolys has only finitely many sign cells. -/
theorem finite_signCells_lpSensitivityPolys {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) :
    (MvPolynomial.signCells (lpSensitivityPolys A b c K)).Finite :=
  MvPolynomial.finite_signCells (lpSensitivityPolys A b c K)

/-- Real ternary sign-pattern upper bound for lpSensitivityPolys reindexed onto Fin M. -/
theorem card_ternarySignPatterns_lpSensitivityPolys_le {m n K : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    (MvPolynomial.ternarySignPatterns
      (lpSensitivityPolys A b c K ∘ (Fintype.equivFin (LPSensIdx m n K)).symm)).card ≤
      (4 * Fintype.card (LPSensIdx m n K) * max 1 (2 * min n K) + 3) ^ (K * (n + 1)) :=
  MvPolynomial.card_ternarySignPatterns_le _ fun i ↦
    lpSensitivityPolys_totalDegree_le A b c ((Fintype.equivFin (LPSensIdx m n K)).symm i)

private noncomputable abbrev candMatrix {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (cand : LPCand m n K) (y : Fin (K * (n + 1)) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  augMatrix cand.hk_le_n A cand.rowEmb (fun j ↦ (unpackCuts y (cand.cutEmb j)).1)

private noncomputable abbrev candRhs {m n K : ℕ} (b : Fin m → ℝ)
    (cand : LPCand m n K) (y : Fin (K * (n + 1)) → ℝ) : Fin n → ℝ :=
  augRhs cand.hk_le_n b cand.rowEmb (fun j ↦ (unpackCuts y (cand.cutEmb j)).2)

private noncomputable def candPoint {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (cand : LPCand m n K) (y : Fin (K * (n + 1)) → ℝ) : Fin n → ℝ :=
  (candMatrix A cand y).det⁻¹ • (candMatrix A cand y).cramer (candRhs b cand y)

private lemma candMatrix_ofEmb {m n K k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hk : k ≤ n)
    (hkK : k ≤ K) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K)
    (y : Fin (K * (n + 1)) → ℝ) :
    candMatrix A (LPCand.ofEmb hk hkK f ℓ) y =
      augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1) := by
  dsimp only [candMatrix]; rw [LPCand.rowEmb_ofEmb, LPCand.cutEmb_ofEmb]; rfl

private lemma candPoint_ofEmb {m n K k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hk : k ≤ n) (hkK : k ≤ K) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K)
    (y : Fin (K * (n + 1)) → ℝ) :
    candPoint A b (LPCand.ofEmb hk hkK f ℓ) y =
      (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).det⁻¹ •
        (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).cramer
          (augRhs hk b f (fun j ↦ (unpackCuts y (ℓ j)).2)) := by
  dsimp only [candPoint, candMatrix, candRhs]; rw [LPCand.rowEmb_ofEmb, LPCand.cutEmb_ofEmb]; rfl

private lemma cramer_eq_det_smul_candPoint {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (cand : LPCand m n K) (y : Fin (K * (n + 1)) → ℝ)
    (hdet : (candMatrix A cand y).det ≠ 0) :
    (candMatrix A cand y).cramer (candRhs b cand y) =
      (candMatrix A cand y).det • candPoint A b cand y := by
  dsimp [candPoint]; rw [smul_smul, mul_inv_cancel₀ hdet, one_smul]

private lemma sign_eq_of_sign_mul_eq {d₁ d₂ u₁ u₂ : ℝ}
    (hd₁ : d₁ ≠ 0) (hd : SignType.sign d₁ = SignType.sign d₂)
    (hmul : SignType.sign (d₁ * u₁) = SignType.sign (d₂ * u₂)) :
    SignType.sign u₁ = SignType.sign u₂ := by
  rw [sign_mul, sign_mul, ← hd] at hmul
  rcases lt_or_gt_of_ne hd₁ with hlt | hgt
  · rw [sign_eq_neg_one_iff.mpr hlt] at hmul
    cases h₁ : SignType.sign u₁ <;> cases h₂ : SignType.sign u₂ <;> rw [h₁, h₂] at hmul <;>
      simp at hmul ⊢
  · rw [sign_eq_one_iff.mpr hgt] at hmul
    cases h₁ : SignType.sign u₁ <;> cases h₂ : SignType.sign u₂ <;> rw [h₁, h₂] at hmul <;>
      simp at hmul ⊢

private lemma sign_dot_sub_of_cramer_eq {n : ℕ} {M M₀ : Matrix (Fin n) (Fin n) ℝ}
    {rhs rhs₀ v v₀ x x₀ : Fin n → ℝ} {β β₀ : ℝ}
    (hdet : M.det ≠ 0) (hd : SignType.sign M.det = SignType.sign M₀.det)
    (hc : M.cramer rhs = M.det • x) (hc₀ : M₀.cramer rhs₀ = M₀.det • x₀)
    (hsign : SignType.sign (v ⬝ᵥ M.cramer rhs - β * M.det) =
      SignType.sign (v₀ ⬝ᵥ M₀.cramer rhs₀ - β₀ * M₀.det)) :
    SignType.sign (v ⬝ᵥ x - β) = SignType.sign (v₀ ⬝ᵥ x₀ - β₀) := by
  rw [hc, hc₀, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsign
  have h1 : M.det * (v ⬝ᵥ x) - β * M.det = M.det * (v ⬝ᵥ x - β) := by ring
  have h2 : M₀.det * (v₀ ⬝ᵥ x₀) - β₀ * M₀.det = M₀.det * (v₀ ⬝ᵥ x₀ - β₀) := by ring
  rw [h1, h2] at hsign; exact sign_eq_of_sign_mul_eq hdet hd hsign

private lemma sign_sub_of_cross_cramer_eq {d₁ d₂ d₁₀ d₂₀ u₁ u₂ u₁₀ u₂₀ : ℝ}
    (hne : d₁ * d₂ ≠ 0) (hd : SignType.sign (d₁ * d₂) = SignType.sign (d₁₀ * d₂₀))
    (hsign : SignType.sign (d₂ * (d₁ * u₁) - d₁ * (d₂ * u₂)) =
      SignType.sign (d₂₀ * (d₁₀ * u₁₀) - d₁₀ * (d₂₀ * u₂₀))) :
    SignType.sign (u₁ - u₂) = SignType.sign (u₁₀ - u₂₀) := by
  have h1 : d₂ * (d₁ * u₁) - d₁ * (d₂ * u₂) = (d₁ * d₂) * (u₁ - u₂) := by ring
  have h2 : d₂₀ * (d₁₀ * u₁₀) - d₁₀ * (d₂₀ * u₂₀) = (d₁₀ * d₂₀) * (u₁₀ - u₂₀) := by ring
  rw [h1, h2] at hsign; exact sign_eq_of_sign_mul_eq hne hd hsign

private lemma stratum_eval_sign_eq {m n K : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {s : LPSensIdx m n K → SignType} {y₀ y : Fin (K * (n + 1)) → ℝ}
    (hy₀ : y₀ ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (hy : y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (idx : LPSensIdx m n K) :
    SignType.sign (MvPolynomial.eval y (lpSensitivityPolys A b c K idx)) =
      SignType.sign (MvPolynomial.eval y₀ (lpSensitivityPolys A b c K idx)) :=
  ((MvPolynomial.mem_signStratum_iff _ _ _).mp hy idx).trans
    ((MvPolynomial.mem_signStratum_iff _ _ _).mp hy₀ idx).symm

private lemma same_sign_stratum_cand_det_ne_zero {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {s : LPSensIdx m n K → SignType}
    {y₀ y : Fin (K * (n + 1)) → ℝ}
    (hy₀ : y₀ ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (hy : y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (cand : LPCand m n K) (hdet₀ : (candMatrix A cand y₀).det ≠ 0) :
    (candMatrix A cand y).det ≠ 0 ∧
      SignType.sign (candMatrix A cand y).det = SignType.sign (candMatrix A cand y₀).det := by
  have hsign := stratum_eval_sign_eq hy₀ hy (.augDet cand)
  simp only [lpSensitivityPolys_augDet, eval_augDetPoly] at hsign
  exact ⟨fun h0 ↦ hdet₀ (sign_eq_zero_iff.mp (hsign.symm.trans (sign_eq_zero_iff.mpr h0))), hsign⟩

private lemma same_sign_stratum_cand_mem {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {s : LPSensIdx m n K → SignType}
    {y₀ y : Fin (K * (n + 1)) → ℝ}
    (hy₀ : y₀ ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (hy : y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (cand : LPCand m n K) (hdet₀ : (candMatrix A cand y₀).det ≠ 0)
    (hmem₀ : candPoint A b cand y₀ ∈ polyhedronWithCuts A b (unpackCuts y₀)) :
    (candMatrix A cand y).det ≠ 0 ∧
      candPoint A b cand y ∈ polyhedronWithCuts A b (unpackCuts y) := by
  obtain ⟨hdet, hsign_det⟩ := same_sign_stratum_cand_det_ne_zero A b c hy₀ hy cand hdet₀
  refine ⟨hdet, ?_⟩
  obtain ⟨hrows_eq, hcuts_eq⟩ := (augMatrix_mulVec_eq_augRhs_iff cand.hk_le_n A b cand.rowEmb
      (fun j ↦ (unpackCuts y (cand.cutEmb j)).1)
      (fun j ↦ (unpackCuts y (cand.cutEmb j)).2) _).mp (mulVec_det_inv_smul_cramer hdet)
  have hc := cramer_eq_det_smul_candPoint A b cand y hdet
  have hc₀ := cramer_eq_det_smul_candPoint A b cand y₀ hdet₀
  rw [mem_polyhedronWithCuts_iff]; refine ⟨fun i ↦ ?_, fun j' ↦ ?_⟩
  · by_cases hi : i ∈ cand.rowSet
    · obtain ⟨a, rfl⟩ : i ∈ Set.range cand.rowEmb := by
        rwa [LPCand.rowEmb, Finset.range_orderEmbOfFin]
      exact (hrows_eq a).le
    · have hsign_e := stratum_eval_sign_eq hy₀ hy (.edgeFeas cand i hi)
      simp only [lpSensitivityPolys_edgeFeas, eval_edgeFeasPoly] at hsign_e
      have hu := sign_dot_sub_of_cramer_eq hdet hsign_det hc hc₀ hsign_e
      have hle₀ : A i ⬝ᵥ candPoint A b cand y₀ - b i ≤ 0 := by
        have hi0 : A i ⬝ᵥ candPoint A b cand y₀ ≤ b i := (mem_polyhedronWithCuts_iff.mp hmem₀).1 i
        linarith
      change (A *ᵥ candPoint A b cand y) i ≤ b i
      simpa [Matrix.mulVec] using sign_nonpos_iff.mp (hu.trans_le (sign_nonpos_iff.mpr hle₀))
  · by_cases hj' : j' ∈ cand.cutSet
    · obtain ⟨j, rfl⟩ : j' ∈ Set.range cand.cutEmb := by
        rwa [LPCand.cutEmb, Finset.range_orderEmbOfFin]
      exact (hcuts_eq j).le
    · have hsign_c := stratum_eval_sign_eq hy₀ hy (.cutFeas cand j' hj')
      simp only [lpSensitivityPolys_cutFeas, eval_cutFeasPoly] at hsign_c
      have hu := sign_dot_sub_of_cramer_eq hdet hsign_det hc hc₀ hsign_c
      have hle₀ : (unpackCuts y₀ j').1 ⬝ᵥ candPoint A b cand y₀ - (unpackCuts y₀ j').2 ≤ 0 := by
        have hj0 := (mem_polyhedronWithCuts_iff.mp hmem₀).2 j'; linarith
      have hle : (unpackCuts y j').1 ⬝ᵥ candPoint A b cand y - (unpackCuts y j').2 ≤ 0 :=
        sign_nonpos_iff.mp (hu.trans_le (sign_nonpos_iff.mpr hle₀))
      linarith

private lemma same_sign_stratum_lex_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {s : LPSensIdx m n K → SignType}
    {y₀ y : Fin (K * (n + 1)) → ℝ}
    (hy₀ : y₀ ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (hy : y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (cand₁ cand₂ : LPCand m n K)
    (hdet₁₀ : (candMatrix A cand₁ y₀).det ≠ 0) (hdet₂₀ : (candMatrix A cand₂ y₀).det ≠ 0)
    (hlex₀ : polytopeLexKey c (candPoint A b cand₁ y₀) ≤
      polytopeLexKey c (candPoint A b cand₂ y₀)) :
    polytopeLexKey c (candPoint A b cand₁ y) ≤ polytopeLexKey c (candPoint A b cand₂ y) := by
  obtain ⟨hdet₁, hsign₁⟩ := same_sign_stratum_cand_det_ne_zero A b c hy₀ hy cand₁ hdet₁₀
  obtain ⟨hdet₂, hsign₂⟩ := same_sign_stratum_cand_det_ne_zero A b c hy₀ hy cand₂ hdet₂₀
  have hprod_ne := mul_ne_zero hdet₁ hdet₂
  have hprod_sign : SignType.sign ((candMatrix A cand₁ y).det * (candMatrix A cand₂ y).det) =
      SignType.sign ((candMatrix A cand₁ y₀).det * (candMatrix A cand₂ y₀).det) := by
    rw [sign_mul, sign_mul, hsign₁, hsign₂]
  have hc₁ := cramer_eq_det_smul_candPoint A b cand₁ y hdet₁
  have hc₂ := cramer_eq_det_smul_candPoint A b cand₂ y hdet₂
  have hc₁₀ := cramer_eq_det_smul_candPoint A b cand₁ y₀ hdet₁₀
  have hc₂₀ := cramer_eq_det_smul_candPoint A b cand₂ y₀ hdet₂₀
  have hobj_sign :
      SignType.sign (c ⬝ᵥ candPoint A b cand₁ y - c ⬝ᵥ candPoint A b cand₂ y) =
      SignType.sign (c ⬝ᵥ candPoint A b cand₁ y₀ - c ⬝ᵥ candPoint A b cand₂ y₀) := by
    have h := stratum_eval_sign_eq hy₀ hy (.objDiff cand₁ cand₂)
    simp only [lpSensitivityPolys_objDiff, eval_objDiffPoly, hc₁, hc₂, hc₁₀, hc₂₀,
      dotProduct_smul, smul_eq_mul] at h
    exact sign_sub_of_cross_cramer_eq hprod_ne hprod_sign h
  have hcoord_sign (r : Fin n) : SignType.sign (candPoint A b cand₁ y r - candPoint A b cand₂ y r) =
      SignType.sign (candPoint A b cand₁ y₀ r - candPoint A b cand₂ y₀ r) := by
    have h := stratum_eval_sign_eq hy₀ hy (.coordDiff cand₁ cand₂ r)
    simp only [lpSensitivityPolys_coordDiff, eval_coordDiffPoly, hc₁, hc₂, hc₁₀, hc₂₀,
      Pi.smul_apply, smul_eq_mul] at h
    exact sign_sub_of_cross_cramer_eq hprod_ne hprod_sign h
  rw [polytopeLexKey_le_iff] at hlex₀ ⊢
  rcases hlex₀ with hobj_lt₀ | ⟨hobj_eq₀, hlex_tail₀⟩
  · exact Or.inl (sub_neg.mp (sign_eq_neg_one_iff.mp
      (hobj_sign.trans (sign_eq_neg_one_iff.mpr (sub_neg.mpr hobj_lt₀)))))
  · refine Or.inr ⟨sub_eq_zero.mp (sign_eq_zero_iff.mp
        (hobj_sign.trans (sign_eq_zero_iff.mpr (sub_eq_zero.mpr hobj_eq₀)))), ?_⟩
    rcases eq_or_lt_of_le hlex_tail₀ with hEq | ⟨r₀, hpref₀, hr₀_lt⟩
    · have hEq' : candPoint A b cand₁ y₀ = candPoint A b cand₂ y₀ := congrArg ofLex hEq
      have hsame : candPoint A b cand₁ y = candPoint A b cand₂ y := by
        ext r; exact sub_eq_zero.mp (sign_eq_zero_iff.mp ((hcoord_sign r).trans
          (by rw [congrFun hEq' r, sub_self, sign_zero])))
      rw [hsame]
    · refine le_of_lt ⟨r₀, fun j hj ↦ sub_eq_zero.mp (sign_eq_zero_iff.mp ((hcoord_sign j).trans
          (by rw [show candPoint A b cand₁ y₀ j = candPoint A b cand₂ y₀ j from hpref₀ j hj,
            sub_self, sign_zero]))),
        sub_neg.mp (sign_eq_neg_one_iff.mp
          ((hcoord_sign r₀).trans (sign_eq_neg_one_iff.mpr (sub_neg.mpr hr₀_lt))))⟩

private lemma polytopeLexOpt_polyhedronWithCuts_mem {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} (c : Fin n → ℝ)
    {cuts : Fin K → (Fin n → ℝ) × ℝ} (hne : (polyhedronWithCuts A b cuts).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    polytopeLexOpt (polyhedronWithCuts A b cuts) c ∈ polyhedronWithCuts A b cuts :=
  let ⟨hf, hn⟩ := polyhedronWithCuts_extremePoints_facts hne hbdd; polytopeLexOpt_mem c hf hn

private lemma isMaxOn_polyhedronWithCuts {m n K : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (c : Fin n → ℝ) {cuts : Fin K → (Fin n → ℝ) × ℝ}
    (hne : (polyhedronWithCuts A b cuts).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    IsMaxOn (polytopeLexKey c) (polyhedronWithCuts A b cuts)
      (polytopeLexOpt (polyhedronWithCuts A b cuts) c) := by
  rw [polyhedronWithCuts_eq_halfspacePolyhedron]
  refine polytopeLexOpt_isMaxOn_lex c (by rwa [← polyhedronWithCuts_eq_halfspacePolyhedron]) ?_
  rw [← polyhedronWithCuts_eq_halfspacePolyhedron]; exact isBounded_polyhedronWithCuts _ hbdd

private lemma same_sign_stratum_candStar_optimal {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} (c : Fin n → ℝ)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    {s : LPSensIdx m n K → SignType} {y₀ : Fin (K * (n + 1)) → ℝ}
    (hy₀ : y₀ ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (candStar : LPCand m n K) (hdet₀ : (candMatrix A candStar y₀).det ≠ 0)
    (hopt₀ : polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y₀)) c =
      candPoint A b candStar y₀) (hne₀ : (polyhedronWithCuts A b (unpackCuts y₀)).Nonempty) :
    ∀ y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s,
      (polyhedronWithCuts A b (unpackCuts y)).Nonempty ∧ (candMatrix A candStar y).det ≠ 0 ∧
      polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c = candPoint A b candStar y := by
  have hmem₀ : candPoint A b candStar y₀ ∈ polyhedronWithCuts A b (unpackCuts y₀) :=
    hopt₀ ▸ polytopeLexOpt_polyhedronWithCuts_mem c hne₀ hbdd
  intro y hy
  obtain ⟨hdet_y, hmem_y⟩ := same_sign_stratum_cand_mem A b c hy₀ hy candStar hdet₀ hmem₀
  have hne_y : (polyhedronWithCuts A b (unpackCuts y)).Nonempty := ⟨_, hmem_y⟩
  refine ⟨hne_y, hdet_y, ?_⟩
  obtain ⟨k, hk, hkK, f, ℓ, hdet_c, hopt_y⟩ := cramer_eq_polytopeLexOpt_of_cuts c hne_y hbdd
  let cand := LPCand.ofEmb hk hkK f ℓ
  have hopt_y' : polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c = candPoint A b cand y :=
    by rw [hopt_y, ← candPoint_ofEmb]
  obtain ⟨hdet_c₀, hmem_c₀⟩ := same_sign_stratum_cand_mem A b c hy hy₀ cand
    (by rwa [candMatrix_ofEmb]) (hopt_y' ▸ polytopeLexOpt_polyhedronWithCuts_mem c hne_y hbdd)
  have hlex_y := same_sign_stratum_lex_le A b c hy₀ hy cand candStar hdet_c₀ hdet₀
    (hopt₀ ▸ isMaxOn_polyhedronWithCuts c hne₀ hbdd hmem_c₀)
  have hlex_y_rev := hopt_y' ▸ isMaxOn_polyhedronWithCuts c hne_y hbdd hmem_y
  rw [hopt_y']; exact polytopeLexKey_injective c (le_antisymm hlex_y hlex_y_rev)

private lemma same_sign_stratum_xStar_optimal {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} (c : Fin n → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    {s : LPSensIdx m n K → SignType} {y₀ : Fin (K * (n + 1)) → ℝ}
    (hy₀ : y₀ ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (hxStar₀ : polytopeLexOpt (A.halfspacePolyhedron b) c ∈
      polyhedronWithCuts A b (unpackCuts y₀)) :
    ∀ y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s,
      (polyhedronWithCuts A b (unpackCuts y)).Nonempty ∧
      polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c =
        polytopeLexOpt (A.halfspacePolyhedron b) c := by
  let xStar := polytopeLexOpt (A.halfspacePolyhedron b) c
  have hcomp_base : IsCompact (A.halfspacePolyhedron b) :=
    Metric.isCompact_of_isClosed_isBounded (A.isClosed_halfspacePolyhedron b) hbdd
  have hxStar_base := polytopeLexOpt_mem c (Matrix.finite_extremePoints_halfspacePolyhedron A b)
    (hcomp_base.extremePoints_nonempty hne)
  intro y hy
  have hxStar_mem_y : xStar ∈ polyhedronWithCuts A b (unpackCuts y) := by
    rw [mem_polyhedronWithCuts_iff]
    refine ⟨Matrix.mem_halfspacePolyhedron_iff.mp hxStar_base, fun j ↦ ?_⟩
    have hsign_j := stratum_eval_sign_eq hy₀ hy (.cutSep j)
    simp only [lpSensitivityPolys_cutSep, eval_cutSepPoly] at hsign_j
    have hle₀ : (unpackCuts y₀ j).1 ⬝ᵥ xStar - (unpackCuts y₀ j).2 ≤ 0 := by
      have hj0 := (mem_polyhedronWithCuts_iff.mp hxStar₀).2 j; linarith
    linarith [sign_nonpos_iff.mp (hsign_j.trans_le (sign_nonpos_iff.mpr hle₀))]
  refine ⟨⟨xStar, hxStar_mem_y⟩, ?_⟩
  rw [polyhedronWithCuts_eq_halfspacePolyhedron]
  exact (eq_polytopeLexOpt_of_isMaxOn_lex
    ⟨xStar, by rwa [← polyhedronWithCuts_eq_halfspacePolyhedron]⟩
    (by rw [← polyhedronWithCuts_eq_halfspacePolyhedron]; exact isBounded_polyhedronWithCuts _ hbdd)
    (by rwa [← polyhedronWithCuts_eq_halfspacePolyhedron]) fun z hz ↦ by
      rw [← polyhedronWithCuts_eq_halfspacePolyhedron] at hz
      exact polytopeLexOpt_isMaxOn_lex c hne hbdd
        (polyhedronWithCuts_subset_halfspacePolyhedron A b (unpackCuts y) hz)).symm

private lemma same_sign_stratum_infeasible {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} (c : Fin n → ℝ)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    {s : LPSensIdx m n K → SignType} {y₀ : Fin (K * (n + 1)) → ℝ}
    (hy₀ : y₀ ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s)
    (hinf₀ : ¬ (polyhedronWithCuts A b (unpackCuts y₀)).Nonempty) :
    ∀ y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s,
      ¬ (polyhedronWithCuts A b (unpackCuts y)).Nonempty := by
  intro y hy hfeas_y
  obtain ⟨k, hk, hkK, f, ℓ, hdet_y, hopt_y⟩ := cramer_eq_polytopeLexOpt_of_cuts c hfeas_y hbdd
  let cand := LPCand.ofEmb hk hkK f ℓ
  have hopt_y' : polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c = candPoint A b cand y :=
    by rw [hopt_y, ← candPoint_ofEmb]
  obtain ⟨_, hmem₀⟩ := same_sign_stratum_cand_mem A b c hy hy₀ cand
    (by rwa [candMatrix_ofEmb]) (hopt_y' ▸ polytopeLexOpt_polyhedronWithCuts_mem c hfeas_y hbdd)
  exact hinf₀ ⟨candPoint A b cand y₀, hmem₀⟩

/-- Main piecewise closed-form LP sensitivity theorem: on every sign stratum of
lpSensitivityPolys A b c K, either all points produce infeasible cut polyhedra, or all points
preserve the uncut optimum, or a single fixed Cramer formula gives polytopeLexOpt. -/
theorem lpSensitivity_piecewise_closed_form {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (K : ℕ)
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (s : LPSensIdx m n K → SignType) :
    (∀ y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s,
      ¬ (polyhedronWithCuts A b (unpackCuts y)).Nonempty) ∨
    (∀ y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s,
      (polyhedronWithCuts A b (unpackCuts y)).Nonempty ∧
      polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c =
        polytopeLexOpt (A.halfspacePolyhedron b) c) ∨
    (∃ (k : ℕ) (hk : k ≤ n) (_hkK : k ≤ K) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K),
      ∀ y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c K) s,
        (polyhedronWithCuts A b (unpackCuts y)).Nonempty ∧
        (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).det ≠ 0 ∧
        polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c =
          (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).det⁻¹ •
            (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).cramer
              (augRhs hk b f (fun j ↦ (unpackCuts y (ℓ j)).2))) := by
  by_cases hstr_ne : (MvPolynomial.signStratum (lpSensitivityPolys A b c K) s).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hstr_ne
    by_cases hfeas₀ : (polyhedronWithCuts A b (unpackCuts y₀)).Nonempty
    · by_cases hxStar₀ :
          polytopeLexOpt (A.halfspacePolyhedron b) c ∈ polyhedronWithCuts A b (unpackCuts y₀)
      · exact Or.inr (Or.inl (same_sign_stratum_xStar_optimal c hne hbdd hy₀ hxStar₀))
      · right; right
        obtain ⟨k, hk, hkK, f, ℓ, hdet₀, hopt₀⟩ := cramer_eq_polytopeLexOpt_of_cuts c hfeas₀ hbdd
        let candStar := LPCand.ofEmb hk hkK f ℓ
        have hres := same_sign_stratum_candStar_optimal c hbdd hy₀ candStar
          (by rwa [candMatrix_ofEmb]) (by rw [hopt₀, ← candPoint_ofEmb]) hfeas₀
        exact ⟨k, hk, hkK, f, ℓ, fun y hy ↦ by
          have hy' := hres y hy; dsimp only [candStar] at hy'
          rwa [candMatrix_ofEmb, candPoint_ofEmb] at hy'⟩
    · exact Or.inl (same_sign_stratum_infeasible c hbdd hy₀ hfeas₀)
  · exact Or.inl fun y hy ↦ absurd ⟨y, hy⟩ hstr_ne

/-- Sign-cell corollary of lpSensitivity_piecewise_closed_form. -/
theorem lpSensitivity_signCell_piecewise_closed_form {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (K : ℕ)
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (y₀ : Fin (K * (n + 1)) → ℝ) :
    (∀ y ∈ MvPolynomial.signCell (lpSensitivityPolys A b c K) y₀,
      ¬ (polyhedronWithCuts A b (unpackCuts y)).Nonempty) ∨
    (∀ y ∈ MvPolynomial.signCell (lpSensitivityPolys A b c K) y₀,
      (polyhedronWithCuts A b (unpackCuts y)).Nonempty ∧
      polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c =
        polytopeLexOpt (A.halfspacePolyhedron b) c) ∨
    (∃ (k : ℕ) (hk : k ≤ n) (_hkK : k ≤ K) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K),
      ∀ y ∈ MvPolynomial.signCell (lpSensitivityPolys A b c K) y₀,
        (polyhedronWithCuts A b (unpackCuts y)).Nonempty ∧
        (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).det ≠ 0 ∧
        polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c =
          (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).det⁻¹ •
            (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).cramer
              (augRhs hk b f (fun j ↦ (unpackCuts y (ℓ j)).2))) := by
  have hsub := MvPolynomial.signCell_subset_signStratum (lpSensitivityPolys A b c K) y₀
  rcases lpSensitivity_piecewise_closed_form A b c K hne hbdd
      (MvPolynomial.signVector (lpSensitivityPolys A b c K) y₀) with
      h1 | h2 | ⟨k, hk, hkK, f, ℓ, h⟩
  · exact Or.inl fun y hy ↦ h1 y (hsub hy)
  · exact Or.inr (Or.inl fun y hy ↦ h2 y (hsub hy))
  · exact Or.inr (Or.inr ⟨k, hk, hkK, f, ℓ, fun y hy ↦ h y (hsub hy)⟩)

/-- Single-cut (K = 1) piecewise closed-form LP sensitivity theorem in dimension n ≥ 1. -/
theorem lpSensitivity_singleCut_piecewise_closed_form {m n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (s : LPSensIdx m n 1 → SignType) :
    (∀ y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c 1) s,
      ¬ (polyhedronWithCuts A b (unpackCuts y)).Nonempty) ∨
    (∀ y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c 1) s,
      (polyhedronWithCuts A b (unpackCuts y)).Nonempty ∧
      polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c =
        polytopeLexOpt (A.halfspacePolyhedron b) c) ∨
    (∃ f : Fin (n - 1) ↪o Fin m,
      ∀ y ∈ MvPolynomial.signStratum (lpSensitivityPolys A b c 1) s,
        (polyhedronWithCuts A b (unpackCuts y)).Nonempty ∧
        (augMatrix hn A f (fun _ : Fin 1 ↦ (unpackCuts y 0).1)).det ≠ 0 ∧
        polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c =
          (augMatrix hn A f (fun _ : Fin 1 ↦ (unpackCuts y 0).1)).det⁻¹ •
            (augMatrix hn A f (fun _ : Fin 1 ↦ (unpackCuts y 0).1)).cramer
              (augRhs hn b f (fun _ : Fin 1 ↦ (unpackCuts y 0).2))) := by
  by_cases hstr_ne : (MvPolynomial.signStratum (lpSensitivityPolys A b c 1) s).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hstr_ne
    by_cases hfeas₀ : (polyhedronWithCuts A b (unpackCuts y₀)).Nonempty
    · by_cases hxStar₀ :
          polytopeLexOpt (A.halfspacePolyhedron b) c ∈ polyhedronWithCuts A b (unpackCuts y₀)
      · exact Or.inr (Or.inl (same_sign_stratum_xStar_optimal c hne hbdd hy₀ hxStar₀))
      · right; right
        obtain ⟨f, hdet₀, hopt₀⟩ :=
          cramer_k_one_eq_polytopeLexOpt_of_separated hn c hfeas₀ hbdd hxStar₀
        let ℓ₁ : Fin 1 ↪o Fin 1 := RelEmbedding.refl (· ≤ ·)
        let candStar := LPCand.ofEmb hn (le_refl 1) f ℓ₁
        have hcut₁ (z : Fin (1 * (n + 1)) → ℝ) :
            (fun j : Fin 1 ↦ (unpackCuts z (ℓ₁ j)).1) = fun _ ↦ (unpackCuts z 0).1 :=
          funext fun j ↦ by rw [Subsingleton.elim (ℓ₁ j) 0]
        have hcut₂ (z : Fin (1 * (n + 1)) → ℝ) :
            (fun j : Fin 1 ↦ (unpackCuts z (ℓ₁ j)).2) = fun _ ↦ (unpackCuts z 0).2 :=
          funext fun j ↦ by rw [Subsingleton.elim (ℓ₁ j) 0]
        have hres := same_sign_stratum_candStar_optimal c hbdd hy₀ candStar
          (by rw [candMatrix_ofEmb, hcut₁]; exact hdet₀)
          (by rw [candPoint_ofEmb, hcut₁, hcut₂]; exact hopt₀) hfeas₀
        exact ⟨f, fun y hy ↦ by
          have hy' := hres y hy; dsimp only [candStar] at hy'
          rwa [candMatrix_ofEmb, candPoint_ofEmb, hcut₁, hcut₂] at hy'⟩
    · exact Or.inl (same_sign_stratum_infeasible c hbdd hy₀ hfeas₀)
  · exact Or.inl fun y hy ↦ absurd ⟨y, hy⟩ hstr_ne

/-- Sign-cell corollary of lpSensitivity_singleCut_piecewise_closed_form. -/
theorem lpSensitivity_singleCut_signCell_piecewise_closed_form {m n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (y₀ : Fin (1 * (n + 1)) → ℝ) :
    (∀ y ∈ MvPolynomial.signCell (lpSensitivityPolys A b c 1) y₀,
      ¬ (polyhedronWithCuts A b (unpackCuts y)).Nonempty) ∨
    (∀ y ∈ MvPolynomial.signCell (lpSensitivityPolys A b c 1) y₀,
      (polyhedronWithCuts A b (unpackCuts y)).Nonempty ∧
      polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c =
        polytopeLexOpt (A.halfspacePolyhedron b) c) ∨
    (∃ f : Fin (n - 1) ↪o Fin m,
      ∀ y ∈ MvPolynomial.signCell (lpSensitivityPolys A b c 1) y₀,
        (polyhedronWithCuts A b (unpackCuts y)).Nonempty ∧
        (augMatrix hn A f (fun _ : Fin 1 ↦ (unpackCuts y 0).1)).det ≠ 0 ∧
        polytopeLexOpt (polyhedronWithCuts A b (unpackCuts y)) c =
          (augMatrix hn A f (fun _ : Fin 1 ↦ (unpackCuts y 0).1)).det⁻¹ •
            (augMatrix hn A f (fun _ : Fin 1 ↦ (unpackCuts y 0).1)).cramer
              (augRhs hn b f (fun _ : Fin 1 ↦ (unpackCuts y 0).2))) := by
  have hsub := MvPolynomial.signCell_subset_signStratum (lpSensitivityPolys A b c 1) y₀
  rcases lpSensitivity_singleCut_piecewise_closed_form hn A b c hne hbdd
      (MvPolynomial.signVector (lpSensitivityPolys A b c 1) y₀) with h1 | h2 | ⟨f, h⟩
  · exact Or.inl fun y hy ↦ h1 y (hsub hy)
  · exact Or.inr (Or.inl fun y hy ↦ h2 y (hsub hy))
  · exact Or.inr (Or.inr ⟨f, fun y hy ↦ h y (hsub hy)⟩)

end SensitivityStrata

end Optimization
