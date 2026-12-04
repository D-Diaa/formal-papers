module

public import PaperLib.RepresentationTheory.Lie.IndefiniteSymplectic.Cartan
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Weights.Cartan
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Algebra.Lie.Symplectic.Coordinates

/-!
# Compact Diagonal Cartan Subalgebra and Root Spaces of $\mathfrak{sp}(p + q, \mathbb{C})$

This module constructs the compact diagonal Cartan subalgebra $\mathfrak{h}_{\mathbb{C}} \le
\mathfrak{k}_{\mathbb{C}} \le \mathfrak{sp}(p + q, \mathbb{C})$, proves its Cartan and
rank-$(p + q)$ properties in both $\mathfrak{sp}(p + q, \mathbb{C})$ and
$\mathfrak{k}_{\mathbb{C}}$, identifies every Mathlib `LieAlgebra.rootSpace` with the span of
the corresponding `TauCeti.LieAlgebra.Symplectic.rootEntryBasis` vector, and classifies roots into
compact and noncompact types under `cartanInvolution`.

## Main declarations

- `PaperLib.LieAlgebra.IndefiniteSymplectic.diagonalCartan`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.compactDiagonalCartan`: abelian Cartan subalgebras of
  rank $p + q$ (`isCartanSubalgebra_diagonalCartan`, `finrank_diagonalCartan`,
  `isCartanSubalgebra_compactDiagonalCartan`, `finrank_compactDiagonalCartan`).
- `PaperLib.LieAlgebra.IndefiniteSymplectic.coordFunctional`, `longPosRoot`, `longNegRoot`,
  `diffRoot`, `sumPosRoot`, `sumNegRoot`, `rootEntryWeight`: explicit root functionals on
  `diagonalCartan`.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.lie_diagonalCartan_rootEntryBasis`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.rootSpace_rootEntryWeight`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.rootSpace_longPosRoot_ne_bot`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.rootSpace_diffRoot_ne_bot`: root-space compatibility
  with `TauCeti.LieAlgebra.Symplectic.rootEntryBasis`.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.cartanInvolution_rootEntryBasis_inl`,
  `cartanInvolution_rootEntryBasis_inr_inl`, `cartanInvolution_rootEntryBasis_inr_inr`,
  `longRoot_mem_compactSubalgebra`: compact/noncompact root classification under
  `cartanInvolution`.
-/

public section

namespace PaperLib.LieAlgebra.IndefiniteSymplectic

open Matrix LieAlgebra.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev spMatrix {p q : ℕ} (X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
    Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
      ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ :=
  X.val

private lemma isDiag_commute {n R : Type*} [Fintype n] [CommSemiring R]
    {A B : Matrix n n R} (hA : A.IsDiag) (hB : B.IsDiag) : Commute A B := by
  classical
  rw [commute_iff_eq, ← hA.diagonal_diag, ← hB.diagonal_diag,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _

/-! ### 1. Diagonal Cartan subalgebras -/

section DiagonalCartan

/-- The compact diagonal Cartan subalgebra of `sp (Fin p ⊕ Fin q) ℂ`, consisting of diagonal
symplectic matrices. -/
def diagonalCartan (p q : ℕ) :
    LieSubalgebra ℂ (LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) where
  carrier := {X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ | (spMatrix X).IsDiag}
  zero_mem' := Matrix.isDiag_zero
  add_mem' {X Y} hX hY := Matrix.IsDiag.add hX hY
  smul_mem' c {X} hX := Matrix.IsDiag.smul c hX
  lie_mem' {X Y} hX hY := by
    change (spMatrix ⁅X, Y⁆).IsDiag
    rw [show spMatrix ⁅X, Y⁆ = spMatrix X * spMatrix Y - spMatrix Y * spMatrix X from rfl,
      (isDiag_commute hX hY).eq, sub_self]
    exact Matrix.isDiag_zero

/-- Definitional carrier characterization of `diagonalCartan`. -/
theorem diagonalCartan_def (p q : ℕ) :
    (diagonalCartan p q : Set (LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ)) =
      {X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ |
        (X : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
          ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ).IsDiag} := by
  rfl

@[simp, grind =]
theorem mem_diagonalCartan_iff (p q : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
    X ∈ diagonalCartan p q ↔
      (X : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
        ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ).IsDiag := by
  rfl

/-- `diagonalCartan p q` is an abelian Lie algebra. -/
instance isLieAbelian_diagonalCartan (p q : ℕ) : IsLieAbelian (diagonalCartan p q) where
  trivial X Y := by
    apply Subtype.ext; apply Subtype.ext
    change spMatrix X.1 * spMatrix Y.1 - spMatrix Y.1 * spMatrix X.1 = 0
    rw [(isDiag_commute ((mem_diagonalCartan_iff p q X.1).mp X.2)
      ((mem_diagonalCartan_iff p q Y.1).mp Y.2)).eq, sub_self]

/-- Every diagonal symplectic matrix commutes with `signatureMatrix p q`, hence lies in
`compactSubalgebra p q`. -/
theorem diagonalCartan_le_compactSubalgebra (p q : ℕ) :
    diagonalCartan p q ≤ compactSubalgebra p q := by
  intro X hX
  rw [mem_compactSubalgebra_iff_commute]
  have hsig : (signatureMatrix p q).IsDiag := by
    rw [signatureMatrix_def]
    exact Matrix.isDiag_diagonal _
  exact isDiag_commute ((mem_diagonalCartan_iff p q X).mp hX) hsig

/-- Standard diagonal Cartan basis vector $H_i = E_{i,i} - E_{n+i,n+i}$ of
`sp (Fin p ⊕ Fin q) ℂ`. -/
noncomputable def cartanBasisVec (p q : ℕ) (i : Fin p ⊕ Fin q) :
    LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ :=
  TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ (.inl (i, i))

@[simp]
theorem coe_cartanBasisVec (p q : ℕ) (i : Fin p ⊕ Fin q) :
    (cartanBasisVec p q i : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
      ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) =
      Matrix.single (.inl i) (.inl i) 1 - Matrix.single (.inr i) (.inr i) 1 :=
  TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl (Fin p ⊕ Fin q) ℂ i i

/-- Each standard diagonal basis vector `cartanBasisVec p q i` belongs to `diagonalCartan p q`. -/
theorem cartanBasisVec_mem_diagonalCartan (p q : ℕ) (i : Fin p ⊕ Fin q) :
    cartanBasisVec p q i ∈ diagonalCartan p q := by
  rw [mem_diagonalCartan_iff, coe_cartanBasisVec]
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · have hab' : a ≠ b := fun h ↦ hab (congrArg Sum.inl h)
    by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [ha, hb, hab', hab'.symm]
  · simp
  · simp
  · have hab' : a ≠ b := fun h ↦ hab (congrArg Sum.inr h)
    by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [ha, hb, hab', hab'.symm]

/-- `diagonalCartan p q` is a Cartan subalgebra of `sp (Fin p ⊕ Fin q) ℂ`. -/
instance isCartanSubalgebra_diagonalCartan (p q : ℕ) :
    (diagonalCartan p q).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm ?_ (LieSubalgebra.le_normalizer _)
    intro X hX
    rw [LieSubalgebra.mem_normalizer_iff] at hX
    rw [mem_diagonalCartan_iff]
    intro a b hab
    let d : (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q) → ℂ := fun k x ↦
      match x with
      | .inl j => if j = k then 1 else 0
      | .inr j => if j = k then -1 else 0
    have hbracket (k : Fin p ⊕ Fin q) :
        spMatrix X a b * (d k b - d k a) = 0 := by
      have hk := hX (cartanBasisVec p q k) (cartanBasisVec_mem_diagonalCartan p q k)
      have hdiag := (mem_diagonalCartan_iff p q _).mp hk hab
      have hcomm : spMatrix ⁅X, cartanBasisVec p q k⁆ a b =
          spMatrix X a b * (d k b - d k a) := by
        rw [show spMatrix ⁅X, cartanBasisVec p q k⁆ =
            spMatrix X * spMatrix (cartanBasisVec p q k) -
              spMatrix (cartanBasisVec p q k) * spMatrix X from rfl,
          Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
          show spMatrix (cartanBasisVec p q k) =
            Matrix.single (.inl k) (.inl k) 1 - Matrix.single (.inr k) (.inr k) 1 from
              coe_cartanBasisVec p q k]
        have hd_diag : ∀ u v : (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q),
            ((Matrix.single (Sum.inl k) (Sum.inl k) (1 : ℂ) -
              Matrix.single (Sum.inr k) (Sum.inr k) (1 : ℂ)) :
              Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
                ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) u v =
              if u = v then d k u else 0 := by
          intro u v
          rcases u with u | u <;> rcases v with v | v <;>
            simp [Matrix.single_apply, d, eq_comm]
          · by_cases hu : u = v
            · subst hu; simp
            · by_cases hku : k = u
              · subst hku; simp [hu]
              · simp [hu, hku]
          · by_cases hu : u = v
            · subst hu; by_cases hku : k = u <;> simp [hku]
            · by_cases hku : k = u
              · subst hku; simp [hu]
              · simp [hu, hku]
        simp_rw [hd_diag]
        rw [Finset.sum_eq_single b _ (fun hb ↦ (hb (Finset.mem_univ _)).elim)]
        · rw [Finset.sum_eq_single a _ (fun ha ↦ (ha (Finset.mem_univ _)).elim)]
          · simp [mul_comm, mul_sub]
          · intro c _ hca; simp [hca.symm]
        · intro c _ hcb; simp [hcb]
      rw [← hcomm]; exact hdiag
    rcases a with i | i <;> rcases b with j | j
    · have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inl h)
      simpa [d, hij.symm] using hbracket i
    · have hb := hbracket i
      by_cases hij : j = i
      · subst hij
        have hz : spMatrix X (.inl j) (.inr j) * (-2 : ℂ) = 0 := by
          simpa [d, show (-1 : ℂ) - 1 = -2 by norm_num] using hb
        exact (mul_eq_zero.mp hz).resolve_right (by norm_num)
      · simpa [d, hij] using hb
    · have hb := hbracket i
      by_cases hij : j = i
      · subst hij
        have hz : spMatrix X (.inr j) (.inl j) * (2 : ℂ) = 0 := by
          simpa [d, show (1 : ℂ) - -1 = 2 by norm_num] using hb
        exact (mul_eq_zero.mp hz).resolve_right (by norm_num)
      · simpa [d, hij] using hb
    · have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inr h)
      simpa [d, hij.symm] using hbracket i

/-- Explicit linear equivalence identifying `diagonalCartan p q` with `Fin p ⊕ Fin q → ℂ`. -/
def diagonalCartanEquivFun (p q : ℕ) :
    diagonalCartan p q ≃ₗ[ℂ] ((Fin p ⊕ Fin q) → ℂ) where
  toFun H i := spMatrix H.1 (.inl i) (.inl i)
  invFun c :=
    ⟨⟨fromBlocks (Matrix.diagonal c) 0 0 (-Matrix.diagonal c), by
      rw [mem_symplecticLieAlgebra_iff]
      refine ⟨fun i j ↦ rfl, fun i j ↦ rfl, fun i j ↦ ?_⟩
      by_cases hij : i = j <;> simp [hij, eq_comm]⟩, by
      rw [mem_diagonalCartan_iff]
      intro a b hab
      rcases a with i | i <;> rcases b with j | j <;> simp_all⟩
  map_add' H₁ H₂ := by ext i; rfl
  map_smul' c H := by ext i; rfl
  left_inv H := by
    apply Subtype.ext; apply Subtype.ext
    have hdiag := (mem_diagonalCartan_iff p q H.1).mp H.2
    have hsp := (mem_symplecticLieAlgebra_iff (spMatrix H.1)).mp H.1.2
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · by_cases hij : i = j
      · subst hij; simp [spMatrix]
      · simp only [spMatrix, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, hij, ↓reduceIte]
        exact (hdiag (fun h ↦ hij (Sum.inl.inj h))).symm
    · simp only [spMatrix, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact (hdiag Sum.inl_ne_inr).symm
    · simp only [spMatrix, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact (hdiag Sum.inr_ne_inl).symm
    · by_cases hij : i = j
      · subst hij; simp [spMatrix, hsp.2.2 i i]
      · simp only [spMatrix, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.diagonal_apply,
          hij, ↓reduceIte, neg_zero]
        exact (hdiag (fun h ↦ hij (Sum.inr.inj h))).symm
  right_inv c := by ext i; simp [spMatrix]

@[simp]
theorem diagonalCartanEquivFun_apply (p q : ℕ) (H : diagonalCartan p q) (i : Fin p ⊕ Fin q) :
    diagonalCartanEquivFun p q H i =
      ((H : sp (Fin p ⊕ Fin q) ℂ) :
        Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
          ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) (.inl i) (.inl i) := by
  rfl

/-- The complex rank (Cartan dimension) of `diagonalCartan p q` is `p + q`. -/
theorem finrank_diagonalCartan (p q : ℕ) :
    Module.finrank ℂ (diagonalCartan p q) = p + q := by
  rw [(diagonalCartanEquivFun p q).finrank_eq, Module.finrank_pi,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- The compact diagonal Cartan subalgebra inside `compactSubalgebra p q`. -/
def compactDiagonalCartan (p q : ℕ) :
    LieSubalgebra ℂ (compactSubalgebra p q) :=
  (diagonalCartan p q).comap (compactSubalgebra p q).incl

/-- Definitional expansion of `compactDiagonalCartan`. -/
theorem compactDiagonalCartan_def (p q : ℕ) :
    compactDiagonalCartan p q = (diagonalCartan p q).comap (compactSubalgebra p q).incl := by
  rfl

@[simp, grind =]
theorem mem_compactDiagonalCartan_iff (p q : ℕ) (X : compactSubalgebra p q) :
    X ∈ compactDiagonalCartan p q ↔ (X : sp (Fin p ⊕ Fin q) ℂ) ∈ diagonalCartan p q := by
  rfl

/-- `compactDiagonalCartan p q` is Lie-equivalent to `diagonalCartan p q`. -/
noncomputable def compactDiagonalCartanEquiv (p q : ℕ) :
    compactDiagonalCartan p q ≃ₗ⁅ℂ⁆ diagonalCartan p q :=
  (LieEquiv.ofEq (compactDiagonalCartan p q)
    (LieSubalgebra.ofLe (diagonalCartan_le_compactSubalgebra p q))
    (by rw [LieSubalgebra.ofLe_eq_comap_incl, compactDiagonalCartan_def])).trans
      (LieSubalgebra.equivOfLe (diagonalCartan_le_compactSubalgebra p q)).symm

/-- `compactDiagonalCartan p q` is abelian. -/
instance isLieAbelian_compactDiagonalCartan (p q : ℕ) :
    IsLieAbelian (compactDiagonalCartan p q) :=
  (compactDiagonalCartanEquiv p q).injective.isLieAbelian inferInstance

/-- `compactDiagonalCartan p q` is a Cartan subalgebra of `compactSubalgebra p q`. -/
instance isCartanSubalgebra_compactDiagonalCartan (p q : ℕ) :
    (compactDiagonalCartan p q).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm ?_ (LieSubalgebra.le_normalizer _)
    intro X hX
    rw [LieSubalgebra.mem_normalizer_iff] at hX
    rw [mem_compactDiagonalCartan_iff]
    have hnorm : (X : sp (Fin p ⊕ Fin q) ℂ) ∈ (diagonalCartan p q).normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]
      intro Y hY
      let Y' : compactSubalgebra p q := ⟨Y, diagonalCartan_le_compactSubalgebra p q hY⟩
      exact (mem_compactDiagonalCartan_iff p q _).mp
        (hX Y' ((mem_compactDiagonalCartan_iff p q Y').mpr hY))
    rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hnorm

/-- The complex rank of `compactDiagonalCartan p q` is `p + q`. -/
theorem finrank_compactDiagonalCartan (p q : ℕ) :
    Module.finrank ℂ (compactDiagonalCartan p q) = p + q := by
  rw [(compactDiagonalCartanEquiv p q).toLinearEquiv.finrank_eq, finrank_diagonalCartan]

end DiagonalCartan

/-! ### 2. Root functionals and root space compatibility -/

section RootSpaces

/-- The `i`-th diagonal coordinate linear functional `ε_i` on `diagonalCartan p q`. -/
def coordFunctional (p q : ℕ) (i : Fin p ⊕ Fin q) : diagonalCartan p q →ₗ[ℂ] ℂ where
  toFun H := spMatrix H.1 (.inl i) (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := by simp [spMatrix]

@[simp, grind =]
theorem coordFunctional_apply (p q : ℕ) (i : Fin p ⊕ Fin q) (H : diagonalCartan p q) :
    coordFunctional p q i H =
      ((H : sp (Fin p ⊕ Fin q) ℂ) :
        Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
          ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) (.inl i) (.inl i) := by
  rfl

/-- Evaluating `coordFunctional p q i` on the Cartan basis vector `cartanBasisVec p q k`. -/
theorem coordFunctional_cartanBasisVec (p q : ℕ) (i k : Fin p ⊕ Fin q) :
    coordFunctional p q i ⟨cartanBasisVec p q k, cartanBasisVec_mem_diagonalCartan p q k⟩ =
      if i = k then 1 else 0 := by
  rw [coordFunctional_apply, coe_cartanBasisVec]
  simp [Matrix.single_apply, eq_comm]

/-- The positive long root functional `2 ε_i`. -/
def longPosRoot (p q : ℕ) (i : Fin p ⊕ Fin q) : diagonalCartan p q →ₗ[ℂ] ℂ :=
  (2 : ℂ) • coordFunctional p q i

/-- The negative long root functional `-2 ε_i`. -/
def longNegRoot (p q : ℕ) (i : Fin p ⊕ Fin q) : diagonalCartan p q →ₗ[ℂ] ℂ :=
  -((2 : ℂ) • coordFunctional p q i)

/-- The difference root functional `ε_i - ε_j`. -/
def diffRoot (p q : ℕ) (i j : Fin p ⊕ Fin q) : diagonalCartan p q →ₗ[ℂ] ℂ :=
  coordFunctional p q i - coordFunctional p q j

/-- The positive sum root functional `ε_i + ε_j` (equals `2 ε_i` when `i = j`). -/
def sumPosRoot (p q : ℕ) (i j : Fin p ⊕ Fin q) : diagonalCartan p q →ₗ[ℂ] ℂ :=
  coordFunctional p q i + coordFunctional p q j

/-- The negative sum root functional `-(ε_i + ε_j)` (equals `-2 ε_i` when `i = j`). -/
def sumNegRoot (p q : ℕ) (i j : Fin p ⊕ Fin q) : diagonalCartan p q →ₗ[ℂ] ℂ :=
  -(coordFunctional p q i + coordFunctional p q j)

@[simp, grind =]
theorem longPosRoot_apply (p q : ℕ) (i : Fin p ⊕ Fin q) (H : diagonalCartan p q) :
    longPosRoot p q i H = 2 * coordFunctional p q i H := by
  rfl

@[simp, grind =]
theorem longNegRoot_apply (p q : ℕ) (i : Fin p ⊕ Fin q) (H : diagonalCartan p q) :
    longNegRoot p q i H = -(2 * coordFunctional p q i H) := by
  rfl

@[simp, grind =]
theorem diffRoot_apply (p q : ℕ) (i j : Fin p ⊕ Fin q) (H : diagonalCartan p q) :
    diffRoot p q i j H = coordFunctional p q i H - coordFunctional p q j H := by
  rfl

@[simp, grind =]
theorem sumPosRoot_apply (p q : ℕ) (i j : Fin p ⊕ Fin q) (H : diagonalCartan p q) :
    sumPosRoot p q i j H = coordFunctional p q i H + coordFunctional p q j H := by
  rfl

@[simp, grind =]
theorem sumNegRoot_apply (p q : ℕ) (i j : Fin p ⊕ Fin q) (H : diagonalCartan p q) :
    sumNegRoot p q i j H = -(coordFunctional p q i H + coordFunctional p q j H) := by
  rfl

/-- Diagonal sum root `ε_i + ε_i` equals the positive long root `2 ε_i`. -/
theorem sumPosRoot_self (p q : ℕ) (i : Fin p ⊕ Fin q) :
    sumPosRoot p q i i = longPosRoot p q i := by
  ext H; simp [two_mul]

/-- Diagonal negative sum root `-(ε_i + ε_i)` equals the negative long root `-2 ε_i`. -/
theorem sumNegRoot_self (p q : ℕ) (i : Fin p ⊕ Fin q) :
    sumNegRoot p q i i = longNegRoot p q i := by
  ext H; simp [two_mul]

/-- The root weight functional on `diagonalCartan p q` attached to an index of
`TauCeti.LieAlgebra.Symplectic.rootEntryBasis`. -/
def rootEntryWeight (p q : ℕ) :
    TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin p ⊕ Fin q) →
      (diagonalCartan p q →ₗ[ℂ] ℂ)
  | .inl (i, j) => diffRoot p q i j
  | .inr (.inl s) =>
      Sym2.lift ⟨fun i j ↦ sumPosRoot p q i j, fun i j ↦ by
        ext H; simp [add_comm]⟩ s
  | .inr (.inr s) =>
      Sym2.lift ⟨fun i j ↦ sumNegRoot p q i j, fun i j ↦ by
        ext H; simp [add_comm]⟩ s

@[simp]
theorem rootEntryWeight_inl (p q : ℕ) (i j : Fin p ⊕ Fin q) :
    rootEntryWeight p q (.inl (i, j)) = diffRoot p q i j := by
  rfl

@[simp]
theorem rootEntryWeight_inr_inl (p q : ℕ) (i j : Fin p ⊕ Fin q) :
    rootEntryWeight p q (.inr (.inl s(i, j))) = sumPosRoot p q i j := by
  rfl

@[simp]
theorem rootEntryWeight_inr_inr (p q : ℕ) (i j : Fin p ⊕ Fin q) :
    rootEntryWeight p q (.inr (.inr s(i, j))) = sumNegRoot p q i j := by
  rfl

private lemma mul_diag_sub_diag_mul {l : Type*} [Fintype l] [DecidableEq l]
    {D X : Matrix (l ⊕ l) (l ⊕ l) ℂ} (hD : D.IsDiag) (hDsp : D ∈ sp l ℂ) :
    D * X - X * D = Matrix.of fun a b ↦
      let ε : l ⊕ l → ℂ := fun u ↦
        match u with
        | .inl i => D (.inl i) (.inl i)
        | .inr i => -D (.inl i) (.inl i)
      (ε a - ε b) * X a b := by
  have hsp := (mem_symplecticLieAlgebra_iff D).mp hDsp
  have hD_diag : ∀ u, D u u =
      (match u with | .inl i => D (.inl i) (.inl i) | .inr i => -D (.inl i) (.inl i)) := by
    intro u; rcases u with i | i <;> [rfl; exact hsp.2.2 i i]
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.of_apply]
  rcases a with i | i <;> rcases b with j | j
  · rw [Finset.sum_eq_single (.inl i) (fun c _ hca ↦ by rw [hD hca.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (.inl j) (fun c _ hcb ↦ by rw [hD hcb, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    ring
  · rw [Finset.sum_eq_single (.inl i) (fun c _ hca ↦ by rw [hD hca.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (.inr j) (fun c _ hcb ↦ by rw [hD hcb, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [hD_diag (.inr j)]; ring
  · rw [Finset.sum_eq_single (.inr i) (fun c _ hca ↦ by rw [hD hca.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (.inl j) (fun c _ hcb ↦ by rw [hD hcb, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [hD_diag (.inr i)]; ring
  · rw [Finset.sum_eq_single (.inr i) (fun c _ hca ↦ by rw [hD hca.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (.inr j) (fun c _ hcb ↦ by rw [hD hcb, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [hD_diag (.inr i), hD_diag (.inr j)]; ring

/-- Every `TauCeti.LieAlgebra.Symplectic.rootEntryBasis` vector is a simultaneous eigenvector
for the adjoint action of `diagonalCartan p q` with eigenvalue `rootEntryWeight p q idx`. -/
theorem lie_diagonalCartan_rootEntryBasis (p q : ℕ) (H : diagonalCartan p q)
    (idx : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin p ⊕ Fin q)) :
    ⁅(H : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ),
        TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ idx⁆ =
      rootEntryWeight p q idx H •
        TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ idx := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, SetLike.val_smul, LieRing.of_associative_ring_bracket,
    mul_diag_sub_diag_mul ((mem_diagonalCartan_iff p q H.1).mp H.2) H.1.2]
  rcases idx with ⟨i, j⟩ | (s | s)
  · rw [rootEntryWeight_inl, diffRoot_apply, coordFunctional_apply,
      TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl]
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · by_cases h₁ : i = a <;> by_cases h₂ : j = b <;>
        simp [Matrix.single_apply, coordFunctional_apply, h₁, h₂]
    · simp [Matrix.single_apply]
    · simp [Matrix.single_apply]
    · by_cases h₁ : j = a <;> by_cases h₂ : i = b <;>
        simp [Matrix.single_apply, coordFunctional_apply, h₁, h₂]; ring
  · induction s using Sym2.inductionOn with
    | _ i j =>
      rw [rootEntryWeight_inr_inl, sumPosRoot_apply, coordFunctional_apply,
        TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inr_inl]
      ext a b
      rcases a with a | a <;> rcases b with b | b
      · simp
      · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul,
          coordFunctional_apply]
        split_ifs with h
        · have hs : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := Sym2.eq_iff.mp h
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
        · simp
      · simp
      · simp
  · induction s using Sym2.inductionOn with
    | _ i j =>
      rw [rootEntryWeight_inr_inr, sumNegRoot_apply, coordFunctional_apply,
        TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inr_inr]
      ext a b
      rcases a with a | a <;> rcases b with b | b
      · simp
      · simp
      · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul,
          coordFunctional_apply]
        split_ifs with h
        · have hs : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := Sym2.eq_iff.mp h
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
        · simp
      · simp

/-- `rootEntryBasis` vectors lie in their corresponding Mathlib `LieAlgebra.rootSpace`. -/
theorem rootEntryBasis_mem_rootSpace (p q : ℕ)
    (idx : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin p ⊕ Fin q)) :
    TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ idx ∈
      LieAlgebra.rootSpace (diagonalCartan p q) (rootEntryWeight p q idx) := by
  rw [LieModule.mem_genWeightSpace]
  intro H
  refine ⟨1, ?_⟩
  simp only [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
    LieSubalgebra.coe_bracket_of_module, LinearMap.smul_apply, one_apply_eq_self]
  rw [lie_diagonalCartan_rootEntryBasis, sub_self]

/-- A `rootEntryWeight p q idx` functional vanishes identically if and only if `idx` is a
diagonal Cartan label `.inl (i, i)`. -/
theorem rootEntryWeight_eq_zero_iff (p q : ℕ)
    (idx : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin p ⊕ Fin q)) :
    rootEntryWeight p q idx = 0 ↔ ∃ i, idx = .inl (i, i) := by
  constructor
  · intro h
    rcases idx with ⟨i, j⟩ | (s | s)
    · have hi := congrArg (fun f : diagonalCartan p q →ₗ[ℂ] ℂ ↦
          f ⟨cartanBasisVec p q i, cartanBasisVec_mem_diagonalCartan p q i⟩) h
      simp only [rootEntryWeight_inl, diffRoot_apply, coordFunctional_cartanBasisVec,
        ↓reduceIte, LinearMap.zero_apply] at hi
      by_cases hij : i = j
      · exact ⟨i, by rw [hij]⟩
      · simp [Ne.symm hij] at hi
    · induction s using Sym2.inductionOn with
      | _ i j =>
        have hi := congrArg (fun f : diagonalCartan p q →ₗ[ℂ] ℂ ↦
            f ⟨cartanBasisVec p q i, cartanBasisVec_mem_diagonalCartan p q i⟩) h
        simp only [rootEntryWeight_inr_inl, sumPosRoot_apply, coordFunctional_cartanBasisVec,
          ↓reduceIte, LinearMap.zero_apply] at hi
        split_ifs at hi <;> norm_num at hi
    · induction s using Sym2.inductionOn with
      | _ i j =>
        have hi := congrArg (fun f : diagonalCartan p q →ₗ[ℂ] ℂ ↦
            f ⟨cartanBasisVec p q i, cartanBasisVec_mem_diagonalCartan p q i⟩) h
        simp only [rootEntryWeight_inr_inr, sumNegRoot_apply, coordFunctional_cartanBasisVec,
          ↓reduceIte, LinearMap.zero_apply] at hi
        split_ifs at hi <;> norm_num at hi
  · rintro ⟨i, rfl⟩
    ext H
    simp

/-- Distinct non-Cartan `RootEntryIndex` labels define distinct root functionals on
`diagonalCartan p q`. -/
theorem rootEntryWeight_injOn (p q : ℕ) :
    Set.InjOn (fun idx ↦ (rootEntryWeight p q idx : diagonalCartan p q → ℂ))
      {idx | ∀ i, idx ≠ .inl (i, i)} := by
  intro idx₁ h₁ idx₂ h₂ heq
  have eval_eq (k : Fin p ⊕ Fin q) :
      rootEntryWeight p q idx₁
        ⟨cartanBasisVec p q k, cartanBasisVec_mem_diagonalCartan p q k⟩ =
      rootEntryWeight p q idx₂
        ⟨cartanBasisVec p q k, cartanBasisVec_mem_diagonalCartan p q k⟩ :=
    congrFun heq _
  rcases idx₁ with ⟨i₁, j₁⟩ | (s₁ | s₁) <;> rcases idx₂ with ⟨i₂, j₂⟩ | (s₂ | s₂)
  · have hij₁ : i₁ ≠ j₁ := fun h ↦ h₁ i₁ (by rw [h])
    have hij₂ : i₂ ≠ j₂ := fun h ↦ h₂ i₂ (by rw [h])
    have ei := eval_eq i₁
    have ej := eval_eq j₁
    simp only [rootEntryWeight_inl, diffRoot_apply, coordFunctional_cartanBasisVec,
      ↓reduceIte, hij₁.symm, hij₁] at ei ej
    have hi : i₁ = i₂ := by
      by_contra h1
      have h1' : i₂ ≠ i₁ := fun h ↦ h1 h.symm
      by_cases h2 : j₂ = i₁
      · simp [h1', h2] at ei; norm_num at ei
      · simp [h1', h2] at ei
    have hj : j₁ = j₂ := by
      by_contra h2
      have h2' : j₂ ≠ j₁ := fun h ↦ h2 h.symm
      by_cases h1 : i₂ = j₁
      · simp [h1, h2'] at ej; norm_num at ej
      · simp [h1, h2'] at ej
    rw [hi, hj]
  · induction s₂ using Sym2.inductionOn with
    | _ a b =>
      have hij₁ : i₁ ≠ j₁ := fun h ↦ h₁ i₁ (by rw [h])
      have ej := eval_eq j₁
      simp only [rootEntryWeight_inl, diffRoot_apply, rootEntryWeight_inr_inl, sumPosRoot_apply,
        coordFunctional_cartanBasisVec, ↓reduceIte, hij₁] at ej
      split_ifs at ej <;> norm_num at ej
  · induction s₂ using Sym2.inductionOn with
    | _ a b =>
      have hij₁ : i₁ ≠ j₁ := fun h ↦ h₁ i₁ (by rw [h])
      have ei := eval_eq i₁
      simp only [rootEntryWeight_inl, diffRoot_apply, rootEntryWeight_inr_inr, sumNegRoot_apply,
        coordFunctional_cartanBasisVec, ↓reduceIte, hij₁.symm] at ei
      split_ifs at ei <;> norm_num at ei
  · induction s₁ using Sym2.inductionOn with
    | _ a b =>
      have hij₂ : i₂ ≠ j₂ := fun h ↦ h₂ i₂ (by rw [h])
      have ej := eval_eq j₂
      simp only [rootEntryWeight_inr_inl, sumPosRoot_apply, rootEntryWeight_inl, diffRoot_apply,
        coordFunctional_cartanBasisVec, ↓reduceIte, hij₂] at ej
      split_ifs at ej <;> norm_num at ej
  · induction s₁ using Sym2.inductionOn with
    | _ a₁ b₁ =>
      induction s₂ using Sym2.inductionOn with
      | _ a₂ b₂ =>
        have ea := eval_eq a₁
        have eb := eval_eq b₁
        simp only [rootEntryWeight_inr_inl, sumPosRoot_apply,
          coordFunctional_cartanBasisVec, ↓reduceIte] at ea eb
        by_cases hab₁ : a₁ = b₁
        · subst hab₁
          have ha : a₁ = a₂ := by
            by_contra h
            have h' : a₂ ≠ a₁ := fun hm ↦ h hm.symm
            by_cases hb : b₂ = a₁ <;> simp [h', hb] at ea
          have hb : a₁ = b₂ := by
            by_contra h
            have h' : b₂ ≠ a₁ := fun hm ↦ h hm.symm
            simp [ha.symm, h'] at ea
          rw [← ha, ← hb]
        · have hb1 : b₁ ≠ a₁ := fun h ↦ hab₁ h.symm
          simp only [hab₁, hb1, ↓reduceIte, add_zero, zero_add] at ea eb
          have ha2 : a₁ = a₂ ∨ a₁ = b₂ := by
            by_cases ha : a₂ = a₁
            · exact Or.inl ha.symm
            · by_cases hb : b₂ = a₁
              · exact Or.inr hb.symm
              · simp [ha, hb] at ea
          have hb2 : b₁ = a₂ ∨ b₁ = b₂ := by
            by_cases ha : a₂ = b₁
            · exact Or.inl ha.symm
            · by_cases hb : b₂ = b₁
              · exact Or.inr hb.symm
              · simp [ha, hb] at eb
          rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
          · exact (hab₁ rfl).elim
          · rfl
          · exact congrArg (Sum.inr ∘ Sum.inl) Sym2.eq_swap
          · exact (hab₁ rfl).elim
  · induction s₁ using Sym2.inductionOn with
    | _ a₁ b₁ =>
      induction s₂ using Sym2.inductionOn with
      | _ a₂ b₂ =>
        have ea := eval_eq a₁
        simp only [rootEntryWeight_inr_inl, sumPosRoot_apply, rootEntryWeight_inr_inr,
          sumNegRoot_apply, coordFunctional_cartanBasisVec, ↓reduceIte] at ea
        split_ifs at ea <;> norm_num at ea
  · induction s₁ using Sym2.inductionOn with
    | _ a b =>
      have hij₂ : i₂ ≠ j₂ := fun h ↦ h₂ i₂ (by rw [h])
      have ei := eval_eq i₂
      simp only [rootEntryWeight_inr_inr, sumNegRoot_apply, rootEntryWeight_inl, diffRoot_apply,
        coordFunctional_cartanBasisVec, ↓reduceIte, hij₂.symm] at ei
      split_ifs at ei <;> norm_num at ei
  · induction s₁ using Sym2.inductionOn with
    | _ a₁ b₁ =>
      induction s₂ using Sym2.inductionOn with
      | _ a₂ b₂ =>
        have ea := eval_eq a₁
        simp only [rootEntryWeight_inr_inr, sumNegRoot_apply, rootEntryWeight_inr_inl,
          sumPosRoot_apply, coordFunctional_cartanBasisVec, ↓reduceIte] at ea
        split_ifs at ea <;> norm_num at ea
  · induction s₁ using Sym2.inductionOn with
    | _ a₁ b₁ =>
      induction s₂ using Sym2.inductionOn with
      | _ a₂ b₂ =>
        have ea := eval_eq a₁
        have eb := eval_eq b₁
        simp only [rootEntryWeight_inr_inr, sumNegRoot_apply,
          coordFunctional_cartanBasisVec, ↓reduceIte] at ea eb
        by_cases hab₁ : a₁ = b₁
        · subst hab₁
          have ha : a₁ = a₂ := by
            by_contra h
            have h' : a₂ ≠ a₁ := fun hm ↦ h hm.symm
            by_cases hb : b₂ = a₁ <;> simp [h', hb] at ea
          have hb : a₁ = b₂ := by
            by_contra h
            have h' : b₂ ≠ a₁ := fun hm ↦ h hm.symm
            simp [ha.symm, h'] at ea
          rw [← ha, ← hb]
        · have hb1 : b₁ ≠ a₁ := fun h ↦ hab₁ h.symm
          simp only [hab₁, hb1, ↓reduceIte, add_zero, zero_add] at ea eb
          have ha2 : a₁ = a₂ ∨ a₁ = b₂ := by
            by_cases ha : a₂ = a₁
            · exact Or.inl ha.symm
            · by_cases hb : b₂ = a₁
              · exact Or.inr hb.symm
              · simp [ha, hb] at ea
          have hb2 : b₁ = a₂ ∨ b₁ = b₂ := by
            by_cases ha : a₂ = b₁
            · exact Or.inl ha.symm
            · by_cases hb : b₂ = b₁
              · exact Or.inr hb.symm
              · simp [ha, hb] at eb
          rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
          · exact (hab₁ rfl).elim
          · rfl
          · exact congrArg (Sum.inr ∘ Sum.inr) Sym2.eq_swap
          · exact (hab₁ rfl).elim

private lemma pow_sub_smul_of_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) {v : V} {μ c₀ : ℂ} (hv : T v = μ • v) (k : ℕ) :
    ((T - c₀ • (1 : Module.End ℂ V)) ^ k) v = (μ - c₀) ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, hv,
      LinearMap.smul_apply, one_apply_eq_self, ← sub_smul, smul_smul, pow_succ]

private lemma repr_eq_zero_of_mem_rootSpace {p q : ℕ} {χ : diagonalCartan p q → ℂ}
    {X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ}
    (hX : X ∈ LieAlgebra.rootSpace (diagonalCartan p q) χ)
    {idx : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin p ⊕ Fin q)}
    (hne : (rootEntryWeight p q idx : diagonalCartan p q → ℂ) ≠ χ) :
    (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ).repr X idx = 0 := by
  obtain ⟨H, hH⟩ := Function.ne_iff.mp hne
  rw [LieModule.mem_genWeightSpace] at hX
  obtain ⟨k, hk⟩ := hX H
  let b := TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ
  have hsum := b.sum_repr X
  let T : Module.End ℂ (sp (Fin p ⊕ Fin q) ℂ) :=
    LieModule.toEnd ℂ (diagonalCartan p q) (sp (Fin p ⊕ Fin q) ℂ) H
  have hT : ∀ j, ((T - χ H • (1 : Module.End ℂ (sp (Fin p ⊕ Fin q) ℂ))) ^ k) (b j) =
      (rootEntryWeight p q j H - χ H) ^ k • b j := by
    intro j
    refine pow_sub_smul_of_eigenvector T ?_ k
    simpa [T, LieModule.toEnd_apply_apply] using lie_diagonalCartan_rootEntryBasis p q H j
  have hpow : ((T - χ H • (1 : Module.End ℂ (sp (Fin p ⊕ Fin q) ℂ))) ^ k) X =
      ∑ j, (b.repr X j * (rootEntryWeight p q j H - χ H) ^ k) • b j := by
    conv_lhs => rw [← hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hT j, smul_smul]
  have hcoeff := congrArg (b.coord idx) ((hk : ((T - χ H • 1) ^ k) X = 0).symm.trans hpow)
  rw [map_zero, map_sum] at hcoeff
  rw [Finset.sum_eq_single idx] at hcoeff
  · simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one] at hcoeff
    exact (mul_eq_zero.mp hcoeff.symm).resolve_right (pow_ne_zero k (sub_ne_zero.mpr hH))
  · intro j _ hj
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Each non-Cartan `rootEntryWeight p q idx` has a 1-dimensional root space spanned by
`rootEntryBasis (Fin p ⊕ Fin q) ℂ idx`. -/
theorem rootSpace_rootEntryWeight (p q : ℕ)
    {idx : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin p ⊕ Fin q)}
    (hidx : ∀ i, idx ≠ .inl (i, i)) :
    (LieAlgebra.rootSpace (diagonalCartan p q) (rootEntryWeight p q idx) :
      Submodule ℂ (LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ)) =
      Submodule.span ℂ
        {TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ idx} := by
  let b := TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ
  apply le_antisymm
  · intro X hX
    have hXsum : X = b.repr X idx • b idx := by
      calc
        X = ∑ j, b.repr X j • b j := (b.sum_repr X).symm
        _ = b.repr X idx • b idx := by
            refine Finset.sum_eq_single idx (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
            by_cases hCartan : ∃ i, j = .inl (i, i)
            · obtain ⟨i, rfl⟩ := hCartan
              have hne : (rootEntryWeight p q (.inl (i, i)) : diagonalCartan p q → ℂ) ≠
                  rootEntryWeight p q idx := by
                intro heq
                have h0 : rootEntryWeight p q idx = 0 := by
                  ext H
                  have heq' := congrFun heq H
                  simp only [rootEntryWeight_inl, diffRoot_apply, sub_self] at heq'
                  exact heq'.symm
                obtain ⟨i', hi'⟩ := (rootEntryWeight_eq_zero_iff p q idx).mp h0
                exact hidx i' hi'
              rw [repr_eq_zero_of_mem_rootSpace hX hne, zero_smul]
            · have hj' : ∀ i, j ≠ .inl (i, i) := fun i hi ↦ hCartan ⟨i, hi⟩
              have hne : (rootEntryWeight p q j : diagonalCartan p q → ℂ) ≠
                  rootEntryWeight p q idx :=
                fun heq ↦ hj (rootEntryWeight_injOn p q hj' hidx heq)
              rw [repr_eq_zero_of_mem_rootSpace hX hne, zero_smul]
    rw [hXsum]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact rootEntryBasis_mem_rootSpace p q idx

/-- Every `rootEntryWeight p q idx` has a nontrivial root space. -/
theorem rootSpace_rootEntryWeight_ne_bot (p q : ℕ)
    (idx : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin p ⊕ Fin q)) :
    LieAlgebra.rootSpace (diagonalCartan p q) (rootEntryWeight p q idx) ≠ ⊥ := by
  intro hbot
  have hmem := rootEntryBasis_mem_rootSpace p q idx
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ).ne_zero idx hmem

/-- Every positive long root `2 ε_i` has a nontrivial root space. -/
theorem rootSpace_longPosRoot_ne_bot (p q : ℕ) (i : Fin p ⊕ Fin q) :
    LieAlgebra.rootSpace (diagonalCartan p q) (longPosRoot p q i) ≠ ⊥ := by
  rw [← sumPosRoot_self, ← rootEntryWeight_inr_inl]
  exact rootSpace_rootEntryWeight_ne_bot p q (.inr (.inl s(i, i)))

/-- Every negative long root `-2 ε_i` has a nontrivial root space. -/
theorem rootSpace_longNegRoot_ne_bot (p q : ℕ) (i : Fin p ⊕ Fin q) :
    LieAlgebra.rootSpace (diagonalCartan p q) (longNegRoot p q i) ≠ ⊥ := by
  rw [← sumNegRoot_self, ← rootEntryWeight_inr_inr]
  exact rootSpace_rootEntryWeight_ne_bot p q (.inr (.inr s(i, i)))

/-- Every difference root `ε_i - ε_j` has a nontrivial root space. -/
theorem rootSpace_diffRoot_ne_bot (p q : ℕ) (i j : Fin p ⊕ Fin q) :
    LieAlgebra.rootSpace (diagonalCartan p q) (diffRoot p q i j) ≠ ⊥ := by
  rw [← rootEntryWeight_inl]
  exact rootSpace_rootEntryWeight_ne_bot p q (.inl (i, j))

/-- Every positive sum root `ε_i + ε_j` has a nontrivial root space. -/
theorem rootSpace_sumPosRoot_ne_bot (p q : ℕ) (i j : Fin p ⊕ Fin q) :
    LieAlgebra.rootSpace (diagonalCartan p q) (sumPosRoot p q i j) ≠ ⊥ := by
  rw [← rootEntryWeight_inr_inl]
  exact rootSpace_rootEntryWeight_ne_bot p q (.inr (.inl s(i, j)))

/-- Every negative sum root `-(ε_i + ε_j)` has a nontrivial root space. -/
theorem rootSpace_sumNegRoot_ne_bot (p q : ℕ) (i j : Fin p ⊕ Fin q) :
    LieAlgebra.rootSpace (diagonalCartan p q) (sumNegRoot p q i j) ≠ ⊥ := by
  rw [← rootEntryWeight_inr_inr]
  exact rootSpace_rootEntryWeight_ne_bot p q (.inr (.inr s(i, j)))

/-- Every `TauCeti.LieAlgebra.Symplectic.rootEntryBasis` vector is an eigenvector of
`cartanInvolution p q` with eigenvalue `± 1`, classifying roots into compact (`+1`) and
noncompact (`-1`). -/
theorem cartanInvolution_rootEntryBasis_inl (p q : ℕ) (i j : Fin p ⊕ Fin q) :
    cartanInvolution p q
        (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ (.inl (i, j))) =
      (blockSign p q i * blockSign p q j) •
        TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ (.inl (i, j)) := by
  apply Subtype.ext
  rw [coe_cartanInvolution, SetLike.val_smul,
    TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl]
  ext a b
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  rcases a with a | a <;> rcases b with b | b <;>
    simp [Matrix.single_apply, signatureMatrix_apply, Finset.sum_ite_eq, Finset.sum_ite_eq'] <;>
    split_ifs <;> simp_all [mul_comm]

/-- Positive-sum root vectors `rootEntryBasis _ _ (.inr (.inl s(i, j)))` are eigenvectors of
`cartanInvolution p q` with eigenvalue `blockSign p q i * blockSign p q j`. -/
theorem cartanInvolution_rootEntryBasis_inr_inl (p q : ℕ) (i j : Fin p ⊕ Fin q) :
    cartanInvolution p q
        (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ
          (.inr (.inl s(i, j)))) =
      (blockSign p q i * blockSign p q j) •
        TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ
          (.inr (.inl s(i, j))) := by
  apply Subtype.ext
  rw [coe_cartanInvolution, SetLike.val_smul,
    TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inr_inl]
  ext a b
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  rcases a with a | a <;> rcases b with b | b
  · simp [signatureMatrix_apply]
  · simp only [signatureMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Sum.elim_inl, mul_ite, mul_zero, Finset.sum_ite_eq', Sum.elim_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · have hs : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := Sym2.eq_iff.mp h
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    · simp
  · simp [signatureMatrix_apply]
  · simp [signatureMatrix_apply]

/-- Negative-sum root vectors `rootEntryBasis _ _ (.inr (.inr s(i, j)))` are eigenvectors of
`cartanInvolution p q` with eigenvalue `blockSign p q i * blockSign p q j`. -/
theorem cartanInvolution_rootEntryBasis_inr_inr (p q : ℕ) (i j : Fin p ⊕ Fin q) :
    cartanInvolution p q
        (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ
          (.inr (.inr s(i, j)))) =
      (blockSign p q i * blockSign p q j) •
        TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ
          (.inr (.inr s(i, j))) := by
  apply Subtype.ext
  rw [coe_cartanInvolution, SetLike.val_smul,
    TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inr_inr]
  ext a b
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  rcases a with a | a <;> rcases b with b | b
  · simp [signatureMatrix_apply]
  · simp [signatureMatrix_apply]
  · simp only [signatureMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Sum.elim_inr, mul_ite, mul_zero, Finset.sum_ite_eq', Sum.elim_inl,
      Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · have hs : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := Sym2.eq_iff.mp h
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    · simp
  · simp [signatureMatrix_apply]

/-- All long root vectors (`± 2 ε_i`) are compact roots (lie in `compactSubalgebra p q`). -/
theorem longRoot_mem_compactSubalgebra (p q : ℕ) (i : Fin p ⊕ Fin q) :
    TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ (.inr (.inl s(i, i))) ∈
        compactSubalgebra p q ∧
      TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin p ⊕ Fin q) ℂ (.inr (.inr s(i, i))) ∈
        compactSubalgebra p q := by
  rw [mem_compactSubalgebra_iff, mem_compactSubalgebra_iff,
    cartanInvolution_rootEntryBasis_inr_inl, cartanInvolution_rootEntryBasis_inr_inr,
    blockSign_mul_self, one_smul, one_smul]
  exact ⟨rfl, rfl⟩

end RootSpaces

end PaperLib.LieAlgebra.IndefiniteSymplectic
