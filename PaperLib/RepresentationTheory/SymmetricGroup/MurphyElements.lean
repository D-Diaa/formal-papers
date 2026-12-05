module

public import PaperLib.Algebra.MonoidAlgebra.EulerianIdempotent
public import PaperLib.Combinatorics.Young.BitableauOrder
public import TauCeti.Combinatorics.Young.Dominance
public import TauCeti.Combinatorics.Young.Tableau
public import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer
public import TauCeti.RepresentationTheory.Symmetric.Vanishing

import Mathlib.Data.Fintype.Perm

/-!
# Murphy Row-to-Row Sums, Column-to-Column Signed Sums, and Integral Zero-Sandwich Lemmas

This module develops the algebraic building blocks of Murphy's cellular basis for
`MonoidAlgebra R (Equiv.Perm (Fin n))` over an arbitrary commutative ring `R` (including char `2`):
column-tabloids `ColTabloid μ` and row/column entry sets `rowEntries`/`colEntries`; row-to-row sums
`rowToRowSum` and signed column-to-column sums `colToColSignedSum` with their relabeling,
factorization, antipode, sign-twist, and product identities; integral zero-sandwich lemmas, the
tableau alternative, and last-letter zero-sandwich; and transport to `Fin n` (`permAlgCongr`,
`murphyRow`, `murphyCol`, `murphyRowSymm`, `murphyColSymm`) with dominance and combined
zero-sandwich lemmas on `StdTableau n`. All results are proved under standard Lean axioms.
-/

public section
namespace RepresentationTheory.SymmetricGroup

open TauCeti TauCeti.YoungTableau
open Equiv (Perm)
open MonoidAlgebra (single invLinearEquiv)
open YoungDiagram (ofPartition card_ofPartition)

/-! ### Part 1: Column-Tabloids and Row/Column Entry Sets -/
section ColTabloidAndEntries
variable {μ : YoungDiagram}

/-- Column-equivalence setoid on Young tableaux of shape `μ`. -/
def colEquivSetoid (μ : YoungDiagram) : Setoid (YoungTableau μ) where
  r P Q := colIndex P = colIndex Q
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Definitional unfolding of the relation of `colEquivSetoid`. -/
theorem colEquivSetoid_def (μ : YoungDiagram) :
    (colEquivSetoid μ).r = fun P Q => colIndex P = colIndex Q := by rw [colEquivSetoid]; rfl

/-- Characterization of the equivalence relation `colEquivSetoid`. -/
@[simp] theorem colEquivSetoid_r_iff {P Q : YoungTableau μ} :
    (colEquivSetoid μ).r P Q ↔ colIndex P = colIndex Q := by rw [colEquivSetoid_def]

/-- Column-tabloids of shape `μ`: Young tableaux modulo column-equivalence. -/
@[expose] def ColTabloid (μ : YoungDiagram) : Type := Quotient (colEquivSetoid μ)

/-- The column-tabloid represented by a Young tableau `t`. -/
def colTabloid (t : YoungTableau μ) : ColTabloid μ := Quotient.mk (colEquivSetoid μ) t

/-- Definitional unfolding of `colTabloid`. -/
theorem colTabloid_def (t : YoungTableau μ) :
    colTabloid t = Quotient.mk (colEquivSetoid μ) t := by rw [colTabloid]

/-- Two tableaux represent the same column-tabloid iff they have the same column-index function. -/
theorem colTabloid_eq_iff_colIndex_eq {t u : YoungTableau μ} :
    colTabloid t = colTabloid u ↔ colIndex t = colIndex u := by
  change Quotient.mk (colEquivSetoid μ) t = Quotient.mk (colEquivSetoid μ) u ↔ _
  rw [Quotient.eq, colEquivSetoid_r_iff]

/-- Every column-tabloid is represented by some Young tableau. -/
theorem colTabloid_surjective (μ : YoungDiagram) : Function.Surjective (colTabloid (μ := μ)) :=
  fun q => by rcases Quotient.exists_rep q with ⟨t, rfl⟩; exact ⟨t, rfl⟩

instance (μ : YoungDiagram) : DecidableEq (ColTabloid μ) := fun x y =>
  Quotient.recOnSubsingleton₂ x y fun t u => decidable_of_iff (colIndex t = colIndex u)
    (by rw [← colTabloid_eq_iff_colIndex_eq, colTabloid_def, colTabloid_def])

instance (μ : YoungDiagram) : MulAction (Perm (Fin μ.card)) (ColTabloid μ) where
  smul σ := Quotient.lift (fun t => colTabloid (relabel σ t)) fun _ _ h => by
    rw [colTabloid_eq_iff_colIndex_eq]; funext k
    rw [colIndex_relabel, colIndex_relabel, congrFun (colEquivSetoid_r_iff.mp h) (σ⁻¹ k)]
  one_smul x := Quotient.inductionOn x fun t => by
    change colTabloid (relabel 1 t) = colTabloid t; rw [relabel_one]
  mul_smul σ τ x := Quotient.inductionOn x fun t => by
    change colTabloid (relabel (σ * τ) t) = colTabloid (relabel σ (relabel τ t))
    rw [relabel_relabel]

/-- Left action of permutations on column-tabloids agrees with tableau relabeling. -/
@[simp] theorem smul_colTabloid (σ : Perm (Fin μ.card)) (t : YoungTableau μ) :
    σ • colTabloid t = colTabloid (relabel σ t) := by rw [colTabloid_def]; rfl

/-- The stabilizer of `colTabloid t` is the column subgroup `colSubgroup t`. -/
theorem smul_colTabloid_eq_self_iff {t : YoungTableau μ} {σ : Perm (Fin μ.card)} :
    σ • colTabloid t = colTabloid t ↔ σ ∈ colSubgroup t := by
  rw [smul_colTabloid, colTabloid_eq_iff_colIndex_eq, funext_iff]
  refine ⟨fun h => ?_, fun h k => by
    rw [colIndex_relabel]; exact mem_colSubgroup.mp (Subgroup.inv_mem _ h) k⟩
  have hinv : σ⁻¹ ∈ colSubgroup t :=
    mem_colSubgroup.mpr fun k => by simpa [colIndex_relabel] using h k
  simpa using Subgroup.inv_mem _ hinv

/-- The finset of entries in row `i` of a Young tableau `t`. -/
def rowEntries (t : YoungTableau μ) (i : ℕ) : Finset (Fin μ.card) :=
  Finset.univ.filter fun k => rowIndex t k = i

/-- Definitional unfolding of `rowEntries`. -/
theorem rowEntries_def (t : YoungTableau μ) (i : ℕ) :
    rowEntries t i = Finset.univ.filter fun k => rowIndex t k = i := by rw [rowEntries]

/-- Membership in `rowEntries t i`. -/
@[simp] theorem mem_rowEntries_iff {t : YoungTableau μ} {i : ℕ} {k : Fin μ.card} :
    k ∈ rowEntries t i ↔ rowIndex t k = i := by simp [rowEntries_def]

/-- The finset of entries in column `j` of a Young tableau `t`. -/
def colEntries (t : YoungTableau μ) (j : ℕ) : Finset (Fin μ.card) :=
  Finset.univ.filter fun k => colIndex t k = j

/-- Definitional unfolding of `colEntries`. -/
theorem colEntries_def (t : YoungTableau μ) (j : ℕ) :
    colEntries t j = Finset.univ.filter fun k => colIndex t k = j := by rw [colEntries]

/-- Membership in `colEntries t j`. -/
@[simp] theorem mem_colEntries_iff {t : YoungTableau μ} {j : ℕ} {k : Fin μ.card} :
    k ∈ colEntries t j ↔ colIndex t k = j := by simp [colEntries_def]

/-- Equivariance of `rowEntries` under tableau relabeling. -/
theorem rowEntries_relabel (σ : Perm (Fin μ.card)) (t : YoungTableau μ) (i : ℕ) :
    rowEntries (relabel σ t) i = (rowEntries t i).map σ.toEmbedding := by
  ext k; simp only [mem_rowEntries_iff, rowIndex_relabel, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h => ⟨σ⁻¹ k, h, σ.apply_symm_apply k⟩, fun ⟨_, h, e⟩ => by subst e; simpa using h⟩

/-- Equivariance of `colEntries` under tableau relabeling. -/
theorem colEntries_relabel (σ : Perm (Fin μ.card)) (t : YoungTableau μ) (j : ℕ) :
    colEntries (relabel σ t) j = (colEntries t j).map σ.toEmbedding := by
  ext k; simp only [mem_colEntries_iff, colIndex_relabel, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h => ⟨σ⁻¹ k, h, σ.apply_symm_apply k⟩, fun ⟨_, h, e⟩ => by subst e; simpa using h⟩

/-- Two tableaux determine the same tabloid iff all their row entry sets coincide. -/
theorem tabloid_eq_iff_forall_rowEntries_eq {P Q : YoungTableau μ} :
    tabloid P = tabloid Q ↔ ∀ i, rowEntries P i = rowEntries Q i := by
  rw [tabloid_eq_iff_rowIndex_eq]
  exact ⟨fun h i => by ext k; simp [h], fun h => funext fun k =>
    (mem_rowEntries_iff.mp (by rw [← h]; simp)).symm⟩

/-- Two tableaux determine the same column-tabloid iff all their column entry sets coincide. -/
theorem colTabloid_eq_iff_forall_colEntries_eq {P Q : YoungTableau μ} :
    colTabloid P = colTabloid Q ↔ ∀ j, colEntries P j = colEntries Q j := by
  rw [colTabloid_eq_iff_colIndex_eq]
  exact ⟨fun h j => by ext k; simp [h], fun h => funext fun k =>
    (mem_colEntries_iff.mp (by rw [← h]; simp)).symm⟩
end ColTabloidAndEntries

/-! ### Part 2: Row-to-Row Sums and Column-to-Column Signed Sums -/
section RowColSums
variable (R : Type*) [CommRing R] {μ : YoungDiagram}

private theorem coeff_sum_filter_single {G : Type*} [Fintype G]
    (p : G → Prop) [DecidablePred p] (f : G → R) (u : G) :
    (∑ v ∈ Finset.univ.filter p, single v (f v)).coeff u = if p u then f u else 0 := by
  classical
  rw [MonoidAlgebra.coeff_sum, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply]
  by_cases h : p u
  · rw [ite_eq_left_iff.mpr fun hn => absurd h hn,
      Finset.sum_eq_single u (fun _ _ hvu => by simp [hvu])
        (fun hu => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩) hu)]; simp
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp h]
    exact Finset.sum_eq_zero fun v hv => by
      simp [show v ≠ u from fun e => h (e ▸ (Finset.mem_filter.mp hv).2)]

/-- The row-to-row sum `∇_{P, Q}`: sum of permutations sending `tabloid Q` to `tabloid P`. -/
noncomputable def rowToRowSum (P Q : YoungTableau μ) : MonoidAlgebra R (Perm (Fin μ.card)) :=
  let _ := Classical.decEq (Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))
  ∑ u ∈ Finset.univ.filter (fun u : Perm (Fin μ.card) => u • tabloid Q = tabloid P),
    single u (1 : R)

/-- Definitional unfolding of `rowToRowSum`. -/
theorem rowToRowSum_def (P Q : YoungTableau μ)
    [DecidablePred fun u : Perm (Fin μ.card) => u • tabloid Q = tabloid P] :
    rowToRowSum R P Q =
      ∑ u ∈ Finset.univ.filter (fun u : Perm (Fin μ.card) => u • tabloid Q = tabloid P),
        single u (1 : R) := by rw [rowToRowSum]; congr 1; ext u; simp

/-- Coefficient extraction for `rowToRowSum`. -/
@[simp] theorem coeff_rowToRowSum (P Q : YoungTableau μ) (u : Perm (Fin μ.card))
    [Decidable (u • tabloid Q = tabloid P)] :
    (rowToRowSum R P Q).coeff u = if u • tabloid Q = tabloid P then (1 : R) else 0 := by
  classical
  rw [rowToRowSum_def]; convert coeff_sum_filter_single R _ _ u

/-- The signed sum `∇⁻_{P, Q}` of permutations sending `colTabloid Q` to `colTabloid P`. -/
noncomputable def colToColSignedSum (P Q : YoungTableau μ) : MonoidAlgebra R (Perm (Fin μ.card)) :=
  ∑ u ∈ Finset.univ.filter (fun u : Perm (Fin μ.card) => u • colTabloid Q = colTabloid P),
    single u ((Perm.sign u : ℤ) : R)

/-- Definitional unfolding of `colToColSignedSum`. -/
theorem colToColSignedSum_def (P Q : YoungTableau μ) :
    colToColSignedSum R P Q =
      ∑ u ∈ Finset.univ.filter (fun u : Perm (Fin μ.card) => u • colTabloid Q = colTabloid P),
        single u ((Perm.sign u : ℤ) : R) := by rw [colToColSignedSum]

/-- Coefficient extraction for `colToColSignedSum`. -/
@[simp] theorem coeff_colToColSignedSum (P Q : YoungTableau μ) (u : Perm (Fin μ.card)) :
    (colToColSignedSum R P Q).coeff u =
      if u • colTabloid Q = colTabloid P then ((Perm.sign u : ℤ) : R) else 0 := by
  rw [colToColSignedSum_def]; exact coeff_sum_filter_single R _ _ u

/-- `rowToRowSum` depends only on the tabloids of `P` and `Q`. -/
theorem rowToRowSum_congr_tabloid {P P' Q Q' : YoungTableau μ}
    (hP : tabloid P = tabloid P') (hQ : tabloid Q = tabloid Q') :
    rowToRowSum R P Q = rowToRowSum R P' Q' := by
  classical
  rw [rowToRowSum_def, rowToRowSum_def]; congr 1; ext u; simp [hP, hQ]

/-- `colToColSignedSum` depends only on the column-tabloids of `P` and `Q`. -/
theorem colToColSignedSum_congr_colTabloid {P P' Q Q' : YoungTableau μ}
    (hP : colTabloid P = colTabloid P') (hQ : colTabloid Q = colTabloid Q') :
    colToColSignedSum R P Q = colToColSignedSum R P' Q' := by
  rw [colToColSignedSum_def, colToColSignedSum_def, hP, hQ]

/-- Row-entry-set description of `rowToRowSum`. -/
theorem rowToRowSum_eq_sum_rowEntries (P Q : YoungTableau μ)
    [DecidablePred fun u : Perm (Fin μ.card) =>
      ∀ i, (rowEntries Q i).map u.toEmbedding = rowEntries P i] :
    rowToRowSum R P Q = ∑ u ∈ Finset.univ.filter (fun u : Perm (Fin μ.card) =>
        ∀ i, (rowEntries Q i).map u.toEmbedding = rowEntries P i), single u (1 : R) := by
  classical
  rw [rowToRowSum_def]; congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← tabloid_relabel,
    tabloid_eq_iff_forall_rowEntries_eq, rowEntries_relabel]

/-- Column-entry-set description of `colToColSignedSum`. -/
theorem colToColSignedSum_eq_sum_colEntries (P Q : YoungTableau μ)
    [DecidablePred fun u : Perm (Fin μ.card) =>
      ∀ j, (colEntries Q j).map u.toEmbedding = colEntries P j] :
    colToColSignedSum R P Q = ∑ u ∈ Finset.univ.filter (fun u : Perm (Fin μ.card) =>
        ∀ j, (colEntries Q j).map u.toEmbedding = colEntries P j),
      single u ((Perm.sign u : ℤ) : R) := by
  rw [colToColSignedSum_def]; congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, smul_colTabloid,
    colTabloid_eq_iff_forall_colEntries_eq, colEntries_relabel]

/-- Diagonal `rowToRowSum` is the row symmetrizer. -/
@[simp] theorem rowToRowSum_self (T : YoungTableau μ) :
    rowToRowSum R T T = rowSymmetrizer (R := R) T := by
  classical
  ext u; rw [coeff_rowToRowSum, rowSymmetrizer_coeff]
  exact if_congr smul_tabloid_eq_self_iff rfl rfl

/-- Diagonal `colToColSignedSum` is the column antisymmetrizer. -/
@[simp] theorem colToColSignedSum_self (T : YoungTableau μ) :
    colToColSignedSum R T T = columnAntisymmetrizer (R := R) T := by
  classical
  ext u; rw [coeff_colToColSignedSum, columnAntisymmetrizer_coeff]
  exact if_congr smul_colTabloid_eq_self_iff rfl rfl

private theorem coeff_single_mul_mul_single {G : Type*} [Group G] (g h u : G)
    (x : MonoidAlgebra R G) : (single g (1 : R) * x * single h (1 : R)).coeff u =
      x.coeff (g⁻¹ * u * h⁻¹) := by
  classical
  induction x using MonoidAlgebra.induction with
  | zero => simp
  | single_add a r y _ _ ih =>
    rw [mul_add, add_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, ih, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      one_mul, mul_one, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    exact congrArg (· + _) (if_congr ⟨by rintro rfl; group, by rintro rfl; group⟩ rfl rfl)

private theorem cast_sign_mul_cast_sign {α : Type*} [DecidableEq α] [Fintype α] (g : Perm α) :
    ((Perm.sign g : ℤ) : R) * ((Perm.sign g : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or (Perm.sign g) with h | h <;> simp [h]

/-- Equivariance of `rowToRowSum` under relabeling of both tableaux. -/
theorem rowToRowSum_relabel (g h : Perm (Fin μ.card)) (P Q : YoungTableau μ) :
    rowToRowSum R (relabel g P) (relabel h Q) = single g 1 * rowToRowSum R P Q * single h⁻¹ 1 := by
  classical
  ext u; rw [coeff_rowToRowSum, coeff_single_mul_mul_single, inv_inv, coeff_rowToRowSum,
    tabloid_relabel, tabloid_relabel]
  exact if_congr (by simp only [mul_smul, inv_smul_eq_iff]) rfl rfl

/-- Equivariance of `colToColSignedSum` under relabeling of both tableaux. -/
theorem colToColSignedSum_relabel (g h : Perm (Fin μ.card)) (P Q : YoungTableau μ) :
    colToColSignedSum R (relabel g P) (relabel h Q) = ((Perm.sign g : ℤ) : R) •
      ((Perm.sign h : ℤ) : R) • (single g 1 * colToColSignedSum R P Q * single h⁻¹ 1) := by
  ext u
  rw [coeff_colToColSignedSum, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, coeff_single_mul_mul_single, inv_inv,
    coeff_colToColSignedSum, smul_eq_mul, smul_eq_mul, ← smul_colTabloid, ← smul_colTabloid,
    mul_ite, mul_ite, mul_zero, mul_zero]
  have hsign : ((Perm.sign g : ℤ) : R) *
      (((Perm.sign h : ℤ) : R) * ((Perm.sign (g⁻¹ * u * h) : ℤ) : R)) =
        ((Perm.sign u : ℤ) : R) := by
    rcases Int.units_eq_one_or (Perm.sign g) with hg | hg <;>
      rcases Int.units_eq_one_or (Perm.sign h) with hh | hh <;> simp [map_mul, hg, hh]
  rw [hsign]; exact if_congr (by simp only [mul_smul, inv_smul_eq_iff]) rfl rfl

/-- Factorization of `rowToRowSum` as row symmetrizer on the left times a permutation. -/
theorem rowToRowSum_eq_rowSymmetrizer_mul {P Q : YoungTableau μ} {u : Perm (Fin μ.card)}
    (h : P = relabel u Q) : rowToRowSum R P Q = rowSymmetrizer (R := R) P * single u 1 := by
  have hQ : Q = relabel u⁻¹ P := by rw [h, relabel_relabel, inv_mul_cancel, relabel_one]
  simpa [hQ, ← MonoidAlgebra.one_def] using rowToRowSum_relabel R 1 u⁻¹ P P

/-- Factorization of `rowToRowSum` as a permutation times row symmetrizer on the right. -/
theorem rowToRowSum_eq_mul_rowSymmetrizer {P Q : YoungTableau μ} {u : Perm (Fin μ.card)}
    (h : P = relabel u Q) : rowToRowSum R P Q = single u 1 * rowSymmetrizer (R := R) Q := by
  simpa [← h, ← MonoidAlgebra.one_def] using rowToRowSum_relabel R u 1 Q Q

/-- Left symmetrizer factorization of `colToColSignedSum`. -/
theorem colToColSignedSum_eq_columnAntisymmetrizer_mul {P Q : YoungTableau μ}
    {u : Perm (Fin μ.card)} (h : P = relabel u Q) :
    colToColSignedSum R P Q = ((Perm.sign u : ℤ) : R) •
      (columnAntisymmetrizer (R := R) P * single u 1) := by
  have hQ : Q = relabel u⁻¹ P := by rw [h, relabel_relabel, inv_mul_cancel, relabel_one]
  simpa [hQ, Perm.sign_inv, ← MonoidAlgebra.one_def] using colToColSignedSum_relabel R 1 u⁻¹ P P

/-- Right symmetrizer factorization of `colToColSignedSum`. -/
theorem colToColSignedSum_eq_mul_columnAntisymmetrizer {P Q : YoungTableau μ}
    {u : Perm (Fin μ.card)} (h : P = relabel u Q) :
    colToColSignedSum R P Q = ((Perm.sign u : ℤ) : R) •
      (single u 1 * columnAntisymmetrizer (R := R) Q) := by
  simpa [← h, ← MonoidAlgebra.one_def] using colToColSignedSum_relabel R u 1 Q Q

/-- Group inversion transposes the indices of `rowToRowSum`. -/
@[simp] theorem invLinearEquiv_rowToRowSum (P Q : YoungTableau μ) :
    invLinearEquiv R _ (rowToRowSum R P Q) = rowToRowSum R Q P := by
  classical
  ext u; rw [MonoidAlgebra.coeff_invLinearEquiv, coeff_rowToRowSum, coeff_rowToRowSum]
  exact if_congr (by rw [inv_smul_eq_iff, eq_comm]) rfl rfl

/-- Group inversion transposes the indices of `colToColSignedSum`. -/
@[simp] theorem invLinearEquiv_colToColSignedSum (P Q : YoungTableau μ) :
    invLinearEquiv R _ (colToColSignedSum R P Q) = colToColSignedSum R Q P := by
  ext u
  rw [MonoidAlgebra.coeff_invLinearEquiv, coeff_colToColSignedSum, coeff_colToColSignedSum,
    Perm.sign_inv]
  exact if_congr (by rw [inv_smul_eq_iff, eq_comm]) rfl rfl

/-- Group inversion fixes `rowSymmetrizer`. -/
@[simp] theorem invLinearEquiv_rowSymmetrizer (T : YoungTableau μ) :
    invLinearEquiv R _ (rowSymmetrizer (R := R) T) = rowSymmetrizer (R := R) T := by
  rw [← rowToRowSum_self, invLinearEquiv_rowToRowSum]

/-- Group inversion fixes `columnAntisymmetrizer`. -/
@[simp] theorem invLinearEquiv_columnAntisymmetrizer (T : YoungTableau μ) :
    invLinearEquiv R _ (columnAntisymmetrizer (R := R) T) = columnAntisymmetrizer (R := R) T := by
  rw [← colToColSignedSum_self, invLinearEquiv_colToColSignedSum]

private theorem forall_cast_iff {m n : ℕ} (h : m = n) (p : Fin n → Prop) :
    (∀ k : Fin m, p (Fin.cast h k)) ↔ ∀ i : Fin n, p i :=
  ⟨fun hp i => by simpa using hp ((finCongr h).symm i), fun hp k => hp (Fin.cast h k)⟩

private theorem cast_permCongr_symm_inv {m n : ℕ} (h : m = n) (σ : Perm (Fin n)) (k : Fin m) :
    Fin.cast h (((finCongr h).symm.permCongr σ)⁻¹ k) = σ⁻¹ (Fin.cast h k) := by
  change (finCongr h) ((finCongr h).symm (σ⁻¹ ((finCongr h) k))) = σ⁻¹ (Fin.cast h k); simp

/-- Sign-twist sends `rowToRowSum R P Q` to the transposed `colToColSignedSum`. -/
theorem signTwist_rowToRowSum (P Q : YoungTableau μ) :
    TauCeti.signTwist R _ (rowToRowSum R P Q) =
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_transpose μ)).permCongrHom
        (colToColSignedSum R P.transpose Q.transpose) := by
  classical
  ext σ
  rw [TauCeti.coeff_signTwist, coeff_rowToRowSum, MonoidAlgebra.coeff_domCongr,
    coeff_colToColSignedSum]
  change _ = if ((finCongr (YoungDiagram.card_transpose μ)).symm.permCongr σ) •
      colTabloid Q.transpose = colTabloid P.transpose then
    ((Perm.sign ((finCongr (YoungDiagram.card_transpose μ)).symm.permCongr σ) : ℤ) : R) else 0
  rw [Perm.sign_permCongr, mul_ite, mul_one, mul_zero]; refine if_congr ?_ rfl rfl
  rw [smul_colTabloid, colTabloid_eq_iff_colIndex_eq, ← tabloid_relabel,
    tabloid_eq_iff_rowIndex_eq, funext_iff, funext_iff,
    ← forall_cast_iff (YoungDiagram.card_transpose μ)]
  simp only [rowIndex_relabel, colIndex_relabel, colIndex_transpose,
    cast_permCongr_symm_inv (YoungDiagram.card_transpose μ) σ]

/-- Sign-twist sends `colToColSignedSum R P Q` to the transposed `rowToRowSum`. -/
theorem signTwist_colToColSignedSum (P Q : YoungTableau μ) :
    TauCeti.signTwist R _ (colToColSignedSum R P Q) =
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_transpose μ)).permCongrHom
        (rowToRowSum R P.transpose Q.transpose) := by
  classical
  ext σ
  rw [TauCeti.coeff_signTwist, coeff_colToColSignedSum, MonoidAlgebra.coeff_domCongr,
    coeff_rowToRowSum]
  change _ = if ((finCongr (YoungDiagram.card_transpose μ)).symm.permCongr σ) •
      tabloid Q.transpose = tabloid P.transpose then 1 else 0
  rw [mul_ite, cast_sign_mul_cast_sign, mul_zero]; refine if_congr ?_ rfl rfl
  rw [← tabloid_relabel, tabloid_eq_iff_rowIndex_eq, smul_colTabloid,
    colTabloid_eq_iff_colIndex_eq, funext_iff, funext_iff,
    ← forall_cast_iff (YoungDiagram.card_transpose μ)]
  simp only [colIndex_relabel, rowIndex_relabel, rowIndex_transpose,
    cast_permCongr_symm_inv (YoungDiagram.card_transpose μ) σ]

/-- Product identity `∇⁻_{P, Q} * ∇_{Q, P} = sign(relabelPerm Q P) • (b_P * a_P)`. -/
theorem colToColSignedSum_mul_rowToRowSum (P Q : YoungTableau μ) :
    colToColSignedSum R P Q * rowToRowSum R Q P = ((Perm.sign (relabelPerm Q P) : ℤ) : R) •
      (columnAntisymmetrizer (R := R) P * rowSymmetrizer (R := R) P) := by
  let u := relabelPerm Q P
  have hP : P = relabel u Q := (relabel_relabelPerm Q P).symm
  have hQ : Q = relabel u⁻¹ P := by rw [hP, relabel_relabel, inv_mul_cancel, relabel_one]
  rw [colToColSignedSum_eq_columnAntisymmetrizer_mul R hP,
    rowToRowSum_eq_mul_rowSymmetrizer R hQ, smul_mul_assoc, mul_assoc,
    ← mul_assoc (single u (1 : R)), MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
    ← MonoidAlgebra.one_def, one_mul]

/-- Existential sign form of `colToColSignedSum_mul_rowToRowSum`. -/
theorem exists_sign_colToColSignedSum_mul_rowToRowSum (P Q : YoungTableau μ) :
    ∃ s : ℤˣ, colToColSignedSum R P Q * rowToRowSum R Q P =
      ((s : ℤ) : R) • (columnAntisymmetrizer (R := R) P * rowSymmetrizer (R := R) P) :=
  ⟨Perm.sign (relabelPerm Q P), colToColSignedSum_mul_rowToRowSum R P Q⟩

end RowColSums

/-! ### Part 3: Integral Zero-Sandwich Lemmas -/

section IntegralZeroSandwich

variable {R : Type*} [CommRing R]

private theorem one_sub_single_mul_subgroupSum {G : Type*} [Group G]
    (H : Subgroup G) [Fintype H] {t : G} (ht : t ∈ H) :
    (1 - single t (1 : R)) * (∑ r : H, single r.1 (1 : R)) = 0 := by
  rw [sub_mul, one_mul, Finset.mul_sum, show (∑ r : H, single t (1 : R) * single r.1 (1 : R)) =
      ∑ r : H, single r.1 (1 : R) from by
    simp_rw [MonoidAlgebra.single_mul_single, one_mul]
    exact Equiv.sum_comp (Equiv.mulLeft (⟨t, ht⟩ : H)) fun r : H => single r.1 (1 : R), sub_self]

private theorem subgroupAltSum_eq_evenSum_mul_one_sub {α : Type*} [DecidableEq α] [Fintype α]
    (H : Subgroup (Perm α)) [Fintype H] {t : Perm α} (ht : t ∈ H) (hs : Perm.sign t = -1) :
    (∑ c : H, single c.1 ((Perm.sign c.1 : ℤ) : R)) =
      (∑ c ∈ (Finset.univ : Finset H).filter (fun c : H => Perm.sign c.1 = 1), single c.1 (1 : R)) *
        (1 - single t (1 : R)) := by
  let E : Finset H := Finset.univ.filter fun c : H => Perm.sign c.1 = 1
  let O : Finset H := Finset.univ.filter fun c : H => Perm.sign c.1 = -1
  let tH : H := ⟨t, ht⟩
  have hdisj : Disjoint E O := Finset.disjoint_left.mpr fun c hE hO =>
    absurd ((Finset.mem_filter.mp hE).2.symm.trans (Finset.mem_filter.mp hO).2) (by decide)
  have hunion : E ∪ O = Finset.univ := by
    ext c; simpa [E, O] using Int.units_eq_one_or (Perm.sign c.1)
  have hsplit : (∑ c : H, single c.1 ((Perm.sign c.1 : ℤ) : R)) =
      (∑ c ∈ E, single c.1 (1 : R)) - (∑ c ∈ O, single c.1 (1 : R)) := by
    rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]; simp)
      (Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]; simp)
  have hO : ∑ c ∈ O, single c.1 (1 : R) = (∑ c ∈ E, single c.1 (1 : R)) * single t (1 : R) := by
    rw [Finset.sum_mul]; symm
    refine Finset.sum_nbij (· * tH)
      (fun c hc => Finset.mem_coe.mpr <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Subgroup.coe_mul, map_mul, (Finset.mem_filter.mp hc).2, hs, one_mul]⟩)
      (fun _ _ _ _ h => mul_right_cancel h)
      (fun d hd => ⟨d * tH⁻¹, Finset.mem_coe.mpr <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, Perm.sign_inv,
          (Finset.mem_filter.mp hd).2, hs]; rfl⟩, by simp⟩)
      (fun _ _ => by rw [MonoidAlgebra.single_mul_single, one_mul]; rfl)
  rw [hsplit, hO, mul_sub, mul_one]

/-- **Integral subgroup zero-sandwich (alternating sum on the left)**: over any `CommRing R`
(including char `2`), if `H₁` and `H₂` share an odd permutation, their alternating-sum/sum product
vanishes. -/
theorem subgroupAltSum_mul_subgroupSum_eq_zero {α : Type*} [DecidableEq α] [Fintype α]
    (H₁ H₂ : Subgroup (Perm α)) [Fintype H₁] [Fintype H₂] {t : Perm α}
    (ht₁ : t ∈ H₁) (ht₂ : t ∈ H₂) (hs : Perm.sign t = -1) :
    (∑ c : H₁, single c.1 ((Perm.sign c.1 : ℤ) : R)) * (∑ r : H₂, single r.1 (1 : R)) = 0 := by
  rw [subgroupAltSum_eq_evenSum_mul_one_sub H₁ ht₁ hs, mul_assoc,
    one_sub_single_mul_subgroupSum H₂ ht₂, mul_zero]

/-- **Integral subgroup zero-sandwich (sum on the left)**: over any `CommRing R`, if `H₁` and `H₂`
share an odd permutation, the sum over `H₂` times the alternating sum over `H₁` vanishes. -/
theorem subgroupSum_mul_subgroupAltSum_eq_zero {α : Type*} [DecidableEq α] [Fintype α]
    (H₁ H₂ : Subgroup (Perm α)) [Fintype H₁] [Fintype H₂] {t : Perm α}
    (ht₁ : t ∈ H₁) (ht₂ : t ∈ H₂) (hs : Perm.sign t = -1) :
    (∑ r : H₂, single r.1 (1 : R)) * (∑ c : H₁, single c.1 ((Perm.sign c.1 : ℤ) : R)) = 0 := by
  apply (invLinearEquiv R (Perm α)).injective
  rw [map_zero, MonoidAlgebra.invLinearEquiv_mul, map_sum, map_sum]
  simp_rw [MonoidAlgebra.invLinearEquiv_single, ← Subgroup.coe_inv]
  have h1 : (∑ c : H₁, single (c⁻¹ : H₁).1 ((Perm.sign c.1 : ℤ) : R)) =
      ∑ c : H₁, single c.1 ((Perm.sign c.1 : ℤ) : R) :=
    (Finset.sum_congr rfl fun c _ => by simp [Perm.sign_inv]).trans
      (Equiv.sum_comp (Equiv.inv H₁) fun c : H₁ => single c.1 ((Perm.sign c.1 : ℤ) : R))
  have h2 : (∑ r : H₂, single (r⁻¹ : H₂).1 (1 : R)) = ∑ r : H₂, single r.1 (1 : R) :=
    Equiv.sum_comp (Equiv.inv H₂) fun r : H₂ => single r.1 (1 : R)
  rw [h1, h2]; exact subgroupAltSum_mul_subgroupSum_eq_zero H₁ H₂ ht₁ ht₂ hs

/-- If a row of `Q` meets a column of `P` in two distinct entries, `b_P * a_Q = 0`. -/
theorem columnAntisymmetrizer_mul_rowSymmetrizer_eq_zero_of_exists_same_row_col
    {μ : YoungDiagram} {P Q : YoungTableau μ} (h : RowMeetsColumnTwice Q P) :
    columnAntisymmetrizer (R := R) P * rowSymmetrizer (R := R) Q = 0 := by
  classical
  rcases (rowMeetsColumnTwice_def Q P).mp h with ⟨x, y, hxy, hrow, hcol⟩
  rw [columnAntisymmetrizer_def, rowSymmetrizer_def]
  convert subgroupAltSum_mul_subgroupSum_eq_zero (R := R) (colSubgroup P) (rowSubgroup Q)
    (swap_mem_colSubgroup hcol) (swap_mem_rowSubgroup hrow) (Perm.sign_swap hxy) using 2
  · exact Fintype.sum_congr _ _ fun _ => by simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
  · exact Fintype.sum_congr _ _ fun _ => rfl

/-- If a row of `Q` meets a column of `P` in two distinct entries, `a_Q * b_P = 0`. -/
theorem rowSymmetrizer_mul_columnAntisymmetrizer_eq_zero_of_exists_same_row_col
    {μ : YoungDiagram} {P Q : YoungTableau μ} (h : RowMeetsColumnTwice Q P) :
    rowSymmetrizer (R := R) Q * columnAntisymmetrizer (R := R) P = 0 := by
  apply (invLinearEquiv R (Perm (Fin μ.card))).injective
  rw [map_zero, MonoidAlgebra.invLinearEquiv_mul, invLinearEquiv_columnAntisymmetrizer,
    invLinearEquiv_rowSymmetrizer]
  exact columnAntisymmetrizer_mul_rowSymmetrizer_eq_zero_of_exists_same_row_col h

/-- **Tableau alternative**: if no row of `S` meets any column of `T` in two distinct entries, then
`relabel r S = relabel c T` for some `r ∈ rowSubgroup S` and `c ∈ colSubgroup T`. -/
theorem exists_rowSubgroup_colSubgroup_eq_of_not_rowMeetsColumnTwice
    {μ : YoungDiagram} {S T : YoungTableau μ} (h : ¬ RowMeetsColumnTwice S T) :
    ∃ r ∈ rowSubgroup S, ∃ c ∈ colSubgroup T, relabel r S = relabel c T := by
  have hinj : Function.Injective fun x : Fin μ.card => (rowIndex S x, colIndex T x) :=
    fun x y hxy => by_contra fun hne => h ((rowMeetsColumnTwice_def S T).mpr
      ⟨x, y, hne, congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩)
  let u : Perm (Fin μ.card) := (relabelPerm S T)⁻¹
  have hcolu : ∀ x : Fin μ.card, colIndex S (u x) = colIndex T x := fun x => by
    simpa [u, relabel_relabelPerm S T] using (colIndex_relabel (relabelPerm S T) S x).symm
  let f : Fin μ.card → μ.cells := fun x => ⟨(rowIndex S x, colIndex T x), by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, ← hcolu x]
    exact colIndex_lt_rowLen_of_injective S u (by simpa [hcolu] using hinj) x⟩
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ hxy => hinj (congrArg Subtype.val hxy), by rw [Fintype.card_fin, Fintype.card_coe]⟩
  let U : YoungTableau μ := (Equiv.ofBijective f hfbij).symm
  refine ⟨relabelPerm S U, ?_, relabelPerm T U, ?_, ?_⟩
  · rw [← smul_tabloid_eq_self_iff, ← tabloid_relabel, relabel_relabelPerm,
      tabloid_eq_iff_rowIndex_eq]; exact funext fun x => by rw [rowIndex_def]; rfl
  · rw [← smul_colTabloid_eq_self_iff, smul_colTabloid, relabel_relabelPerm,
      colTabloid_eq_iff_colIndex_eq]; exact funext fun x => by rw [colIndex_def]; rfl
  · rw [relabel_relabelPerm, relabel_relabelPerm]

/-- If `T` is standard and `lastLetterLT T.toTableau S`, some row of `S` meets some column of `T`
twice. -/
theorem rowMeetsColumnTwice_of_lastLetterLT {μ : YoungDiagram}
    {T : StandardYoungTableau μ} {S : YoungTableau μ} (h : lastLetterLT T.toTableau S) :
    RowMeetsColumnTwice S T.toTableau := by_contra fun hnot =>
  not_exists_rowSubgroup_eq_colSubgroup_of_lastLetterLT T h
    (exists_rowSubgroup_colSubgroup_eq_of_not_rowMeetsColumnTwice hnot)

/-- Last-letter zero-sandwich (`b_T * a_S = 0`) over any commutative ring `R`. -/
theorem columnAntisymmetrizer_mul_rowSymmetrizer_eq_zero_of_lastLetterLT {μ : YoungDiagram}
    {T : StandardYoungTableau μ} {S : YoungTableau μ} (h : lastLetterLT T.toTableau S) :
    columnAntisymmetrizer (R := R) T.toTableau * rowSymmetrizer (R := R) S = 0 :=
  columnAntisymmetrizer_mul_rowSymmetrizer_eq_zero_of_exists_same_row_col
    (rowMeetsColumnTwice_of_lastLetterLT h)

/-- Last-letter zero-sandwich (`a_S * b_T = 0`) over any commutative ring `R`. -/
theorem rowSymmetrizer_mul_columnAntisymmetrizer_eq_zero_of_lastLetterLT {μ : YoungDiagram}
    {T : StandardYoungTableau μ} {S : YoungTableau μ} (h : lastLetterLT T.toTableau S) :
    rowSymmetrizer (R := R) S * columnAntisymmetrizer (R := R) T.toTableau = 0 :=
  rowSymmetrizer_mul_columnAntisymmetrizer_eq_zero_of_exists_same_row_col
    (rowMeetsColumnTwice_of_lastLetterLT h)

end IntegralZeroSandwich

/-! ### Part 4: `Fin n` Transport and Combined Zero-Sandwich Lemmas -/

section FinNTransport

variable (R : Type*) [CommRing R]

/-- Transport `R`-algebra equivalence between symmetric-group algebras induced by `m = n`. -/
noncomputable def permAlgCongr {m n : ℕ} (h : m = n) :
    MonoidAlgebra R (Perm (Fin m)) ≃ₐ[R] MonoidAlgebra R (Perm (Fin n)) :=
  MonoidAlgebra.domCongr R R (finCongr h).permCongrHom

/-- Definitional unfolding of `permAlgCongr`. -/
theorem permAlgCongr_def {m n : ℕ} (h : m = n) :
    permAlgCongr R h = MonoidAlgebra.domCongr R R (finCongr h).permCongrHom := by rw [permAlgCongr]

/-- Action of `permAlgCongr` on a basis element `MonoidAlgebra.single σ r`. -/
@[simp] theorem permAlgCongr_single {m n : ℕ} (h : m = n) (σ : Perm (Fin m)) (r : R) :
    permAlgCongr R h (single σ r) = single ((finCongr h).permCongr σ) r := by
  rw [permAlgCongr_def, MonoidAlgebra.domCongr_single]; rfl

/-- Coefficient extraction after `permAlgCongr`. -/
@[simp] theorem coeff_permAlgCongr {m n : ℕ} (h : m = n) (x : MonoidAlgebra R (Perm (Fin m)))
    (σ : Perm (Fin n)) :
    (permAlgCongr R h x).coeff σ = x.coeff ((finCongr h.symm).permCongr σ) := by
  rw [permAlgCongr_def, MonoidAlgebra.coeff_domCongr]; rfl

/-- `permAlgCongr` along `rfl` is the identity. -/
@[simp] theorem permAlgCongr_rfl {n : ℕ} (x : MonoidAlgebra R (Perm (Fin n))) :
    permAlgCongr R (rfl : n = n) x = x := by ext σ; rw [coeff_permAlgCongr]; congr 1

/-- Composition of `permAlgCongr` along transitive equalities. -/
theorem permAlgCongr_trans {l m n : ℕ} (h₁ : l = m) (h₂ : m = n)
    (x : MonoidAlgebra R (Perm (Fin l))) :
    permAlgCongr R h₂ (permAlgCongr R h₁ x) = permAlgCongr R (h₁.trans h₂) x := by
  subst h₁; subst h₂; simp

/-- The inverse of `permAlgCongr R h` is `permAlgCongr R h.symm`. -/
@[simp] theorem permAlgCongr_symm {m n : ℕ} (h : m = n) :
    (permAlgCongr R h).symm = permAlgCongr R h.symm :=
  AlgEquiv.ext fun x => (permAlgCongr R h).injective <| by
    rw [AlgEquiv.apply_symm_apply, permAlgCongr_trans, permAlgCongr_rfl]

/-- `MonoidAlgebra.invLinearEquiv` commutes with `permAlgCongr`. -/
theorem invLinearEquiv_permAlgCongr {m n : ℕ} (h : m = n) (x : MonoidAlgebra R (Perm (Fin m))) :
    invLinearEquiv R _ (permAlgCongr R h x) = permAlgCongr R h (invLinearEquiv R _ x) := by
  ext σ; simp only [MonoidAlgebra.coeff_invLinearEquiv, coeff_permAlgCongr]; rfl

/-- `TauCeti.signTwist` commutes with `permAlgCongr`. -/
theorem signTwist_permAlgCongr {m n : ℕ} (h : m = n) (x : MonoidAlgebra R (Perm (Fin m))) :
    TauCeti.signTwist R _ (permAlgCongr R h x) = permAlgCongr R h (TauCeti.signTwist R _ x) := by
  ext σ; simp only [TauCeti.coeff_signTwist, coeff_permAlgCongr, Perm.sign_permCongr]

section MurphyElements
variable {n : ℕ} {lam : n.Partition}

/-- Row-to-row sum transported to `MonoidAlgebra R (Perm (Fin n))`. -/
noncomputable def murphyRow (P Q : YoungTableau (ofPartition lam)) :
    MonoidAlgebra R (Perm (Fin n)) := permAlgCongr R (card_ofPartition lam) (rowToRowSum R P Q)

/-- Definitional unfolding of `murphyRow`. -/
theorem murphyRow_def (P Q : YoungTableau (ofPartition lam)) :
    murphyRow R P Q = permAlgCongr R (card_ofPartition lam) (rowToRowSum R P Q) := by rw [murphyRow]

/-- Column-to-column signed sum transported to `MonoidAlgebra R (Perm (Fin n))`. -/
noncomputable def murphyCol (P Q : YoungTableau (ofPartition lam)) :
    MonoidAlgebra R (Perm (Fin n)) :=
  permAlgCongr R (card_ofPartition lam) (colToColSignedSum R P Q)

/-- Definitional unfolding of `murphyCol`. -/
theorem murphyCol_def (P Q : YoungTableau (ofPartition lam)) :
    murphyCol R P Q = permAlgCongr R (card_ofPartition lam) (colToColSignedSum R P Q) := by
  rw [murphyCol]

/-- Row symmetrizer transported to `MonoidAlgebra R (Perm (Fin n))`. -/
noncomputable def murphyRowSymm (T : YoungTableau (ofPartition lam)) :
    MonoidAlgebra R (Perm (Fin n)) :=
  permAlgCongr R (card_ofPartition lam) (rowSymmetrizer (R := R) T)

/-- Definitional unfolding of `murphyRowSymm`. -/
theorem murphyRowSymm_def (T : YoungTableau (ofPartition lam)) :
    murphyRowSymm R T = permAlgCongr R (card_ofPartition lam) (rowSymmetrizer (R := R) T) := by
  rw [murphyRowSymm]

/-- Column antisymmetrizer transported to `MonoidAlgebra R (Perm (Fin n))`. -/
noncomputable def murphyColSymm (T : YoungTableau (ofPartition lam)) :
    MonoidAlgebra R (Perm (Fin n)) :=
  permAlgCongr R (card_ofPartition lam) (columnAntisymmetrizer (R := R) T)

/-- Definitional unfolding of `murphyColSymm`. -/
theorem murphyColSymm_def (T : YoungTableau (ofPartition lam)) :
    murphyColSymm R T =
      permAlgCongr R (card_ofPartition lam) (columnAntisymmetrizer (R := R) T) := by
  rw [murphyColSymm]

/-- Diagonal `murphyRow` equals `murphyRowSymm`. -/
@[simp] theorem murphyRow_self (T : YoungTableau (ofPartition lam)) :
    murphyRow R T T = murphyRowSymm R T := by
  rw [murphyRow_def, murphyRowSymm_def, rowToRowSum_self]

/-- Diagonal `murphyCol` equals `murphyColSymm`. -/
@[simp] theorem murphyCol_self (T : YoungTableau (ofPartition lam)) :
    murphyCol R T T = murphyColSymm R T := by
  rw [murphyCol_def, murphyColSymm_def, colToColSignedSum_self]

/-- `murphyRow` depends only on the tabloids of `P` and `Q`. -/
theorem murphyRow_congr_tabloid {P P' Q Q' : YoungTableau (ofPartition lam)}
    (hP : tabloid P = tabloid P') (hQ : tabloid Q = tabloid Q') :
    murphyRow R P Q = murphyRow R P' Q' := by
  rw [murphyRow_def, murphyRow_def, rowToRowSum_congr_tabloid R hP hQ]

/-- `murphyCol` depends only on the column-tabloids of `P` and `Q`. -/
theorem murphyCol_congr_colTabloid {P P' Q Q' : YoungTableau (ofPartition lam)}
    (hP : colTabloid P = colTabloid P') (hQ : colTabloid Q = colTabloid Q') :
    murphyCol R P Q = murphyCol R P' Q' := by
  rw [murphyCol_def, murphyCol_def, colToColSignedSum_congr_colTabloid R hP hQ]

/-- Group inversion transposes the indices of `murphyRow`. -/
@[simp] theorem invLinearEquiv_murphyRow (P Q : YoungTableau (ofPartition lam)) :
    invLinearEquiv R _ (murphyRow R P Q) = murphyRow R Q P := by
  rw [murphyRow_def, murphyRow_def, invLinearEquiv_permAlgCongr, invLinearEquiv_rowToRowSum]

/-- Group inversion transposes the indices of `murphyCol`. -/
@[simp] theorem invLinearEquiv_murphyCol (P Q : YoungTableau (ofPartition lam)) :
    invLinearEquiv R _ (murphyCol R P Q) = murphyCol R Q P := by
  rw [murphyCol_def, murphyCol_def, invLinearEquiv_permAlgCongr, invLinearEquiv_colToColSignedSum]

/-- Group inversion fixes `murphyRowSymm`. -/
@[simp] theorem invLinearEquiv_murphyRowSymm (T : YoungTableau (ofPartition lam)) :
    invLinearEquiv R _ (murphyRowSymm R T) = murphyRowSymm R T := by
  rw [← murphyRow_self, invLinearEquiv_murphyRow]

/-- Group inversion fixes `murphyColSymm`. -/
@[simp] theorem invLinearEquiv_murphyColSymm (T : YoungTableau (ofPartition lam)) :
    invLinearEquiv R _ (murphyColSymm R T) = murphyColSymm R T := by
  rw [← murphyCol_self, invLinearEquiv_murphyCol]

private theorem permCongr_finCongr_cancel {m k : ℕ} (h : m = k) (g : Perm (Fin k)) :
    (finCongr h).permCongr ((finCongr h.symm).permCongr g) = g := by ext i; simp

private theorem permCongr_inv {m k : ℕ} (h : m = k) (g : Perm (Fin m)) :
    (finCongr h).permCongr g⁻¹ = ((finCongr h).permCongr g)⁻¹ := map_inv (finCongr h).permCongrHom g

private theorem single_eq_permAlgCongr_single {m k : ℕ} (h : m = k) (g : Perm (Fin k)) :
    single g (1 : R) = permAlgCongr R h (single ((finCongr h.symm).permCongr g) 1) := by
  rw [permAlgCongr_single, permCongr_finCongr_cancel]

/-- Left multiplication of `murphyRow` by a permutation relabels the left tableau. -/
theorem single_mul_murphyRow (g : Perm (Fin n)) (P Q : YoungTableau (ofPartition lam)) :
    single g 1 * murphyRow R P Q =
      murphyRow R (relabel ((finCongr (card_ofPartition lam).symm).permCongr g) P) Q := by
  rw [murphyRow_def, murphyRow_def, single_eq_permAlgCongr_single R (card_ofPartition lam) g,
    ← map_mul]; congr 1
  simpa [← MonoidAlgebra.one_def] using
    (rowToRowSum_relabel R ((finCongr (card_ofPartition lam).symm).permCongr g) 1 P Q).symm

/-- Right multiplication of `murphyRow` by a permutation relabels the right tableau. -/
theorem murphyRow_mul_single (g : Perm (Fin n)) (P Q : YoungTableau (ofPartition lam)) :
    murphyRow R P Q * single g 1 =
      murphyRow R P (relabel ((finCongr (card_ofPartition lam).symm).permCongr g)⁻¹ Q) := by
  apply (invLinearEquiv R _).injective
  rw [MonoidAlgebra.invLinearEquiv_mul, MonoidAlgebra.invLinearEquiv_single,
    invLinearEquiv_murphyRow, invLinearEquiv_murphyRow, single_mul_murphyRow, permCongr_inv]

/-- Left multiplication of `murphyCol` by a permutation relabels the left tableau with sign. -/
theorem single_mul_murphyCol (g : Perm (Fin n)) (P Q : YoungTableau (ofPartition lam)) :
    single g 1 * murphyCol R P Q = ((Perm.sign g : ℤ) : R) •
      murphyCol R (relabel ((finCongr (card_ofPartition lam).symm).permCongr g) P) Q := by
  let g' := (finCongr (card_ofPartition lam).symm).permCongr g
  rw [murphyCol_def, murphyCol_def, single_eq_permAlgCongr_single R (card_ofPartition lam) g,
    ← map_mul, ← map_smul]; congr 1
  have h := congrArg (((Perm.sign g' : ℤ) : R) • ·) (colToColSignedSum_relabel R g' 1 P Q)
  simp only [relabel_one, inv_one, map_one, Units.val_one, Int.cast_one, one_smul, smul_smul,
    cast_sign_mul_cast_sign, ← MonoidAlgebra.one_def, mul_one] at h
  rw [show Perm.sign g' = Perm.sign g from Perm.sign_permCongr _ _] at h; exact h.symm

/-- Right multiplication of `murphyCol` by a permutation relabels the right tableau with sign. -/
theorem murphyCol_mul_single (g : Perm (Fin n)) (P Q : YoungTableau (ofPartition lam)) :
    murphyCol R P Q * single g 1 = ((Perm.sign g : ℤ) : R) •
      murphyCol R P (relabel ((finCongr (card_ofPartition lam).symm).permCongr g)⁻¹ Q) := by
  apply (invLinearEquiv R _).injective
  rw [MonoidAlgebra.invLinearEquiv_mul, MonoidAlgebra.invLinearEquiv_single,
    invLinearEquiv_murphyCol, map_smul, invLinearEquiv_murphyCol, single_mul_murphyCol,
    Perm.sign_inv, permCongr_inv]

/-- Factorization of `murphyRow` via `murphyRowSymm` on the left. -/
theorem murphyRow_eq_symm_mul {P Q : YoungTableau (ofPartition lam)}
    {u : Perm (Fin (ofPartition lam).card)} (h : P = relabel u Q) :
    murphyRow R P Q =
      murphyRowSymm R P * single ((finCongr (card_ofPartition lam)).permCongr u) 1 := by
  rw [murphyRow_def, murphyRowSymm_def, rowToRowSum_eq_rowSymmetrizer_mul R h, map_mul,
    permAlgCongr_single]

/-- Factorization of `murphyRow` via `murphyRowSymm` on the right. -/
theorem murphyRow_eq_mul_symm {P Q : YoungTableau (ofPartition lam)}
    {u : Perm (Fin (ofPartition lam).card)} (h : P = relabel u Q) :
    murphyRow R P Q =
      single ((finCongr (card_ofPartition lam)).permCongr u) 1 * murphyRowSymm R Q := by
  rw [murphyRow_def, murphyRowSymm_def, rowToRowSum_eq_mul_rowSymmetrizer R h, map_mul,
    permAlgCongr_single]

/-- Factorization of `murphyCol` via `murphyColSymm` on the left. -/
theorem murphyCol_eq_symm_mul {P Q : YoungTableau (ofPartition lam)}
    {u : Perm (Fin (ofPartition lam).card)} (h : P = relabel u Q) :
    murphyCol R P Q = ((Perm.sign u : ℤ) : R) •
      (murphyColSymm R P * single ((finCongr (card_ofPartition lam)).permCongr u) 1) := by
  rw [murphyCol_def, murphyColSymm_def, colToColSignedSum_eq_columnAntisymmetrizer_mul R h,
    map_smul, map_mul, permAlgCongr_single]

/-- Factorization of `murphyCol` via `murphyColSymm` on the right. -/
theorem murphyCol_eq_mul_symm {P Q : YoungTableau (ofPartition lam)}
    {u : Perm (Fin (ofPartition lam).card)} (h : P = relabel u Q) :
    murphyCol R P Q = ((Perm.sign u : ℤ) : R) •
      (single ((finCongr (card_ofPartition lam)).permCongr u) 1 * murphyColSymm R Q) := by
  rw [murphyCol_def, murphyColSymm_def, colToColSignedSum_eq_mul_columnAntisymmetrizer R h,
    map_smul, map_mul, permAlgCongr_single]

/-- Product identity for transported Murphy elements `murphyCol R P Q * murphyRow R Q P`. -/
theorem murphyCol_mul_murphyRow (P Q : YoungTableau (ofPartition lam)) :
    murphyCol R P Q * murphyRow R Q P =
      ((Perm.sign (relabelPerm Q P) : ℤ) : R) • (murphyColSymm R P * murphyRowSymm R P) := by
  rw [murphyCol_def, murphyRow_def, murphyColSymm_def, murphyRowSymm_def, ← map_mul,
    colToColSignedSum_mul_rowToRowSum, map_smul, map_mul]
end MurphyElements

private theorem permCongr_swap_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b : α) : e.permCongr (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext k; simp only [Equiv.permCongr_apply, Equiv.swap_apply_def, e.symm_apply_eq]
  split_ifs <;> simp

private noncomputable def subgroupMapEquiv {G H : Type*} [Group G] [Group H]
    (φ : G ≃* H) (K : Subgroup G) : K ≃ K.map φ.toMonoidHom :=
  Equiv.ofBijective (fun c => ⟨φ c.1, Subgroup.mem_map_of_mem φ.toMonoidHom c.2⟩)
    ⟨fun _ _ h => Subtype.ext (φ.injective (congrArg Subtype.val h)),
     fun ⟨_, a, ha, hay⟩ => ⟨⟨a, ha⟩, Subtype.ext hay⟩⟩

private theorem murphyColSymm_mul_murphyRowSymm_eq_zero_of_not_dominates {n : ℕ}
    {lam μ : n.Partition} (h : ¬ lam.Dominates μ)
    (P : YoungTableau (ofPartition lam)) (Q : YoungTableau (ofPartition μ)) :
    murphyColSymm R P * murphyRowSymm R Q = 0 := by
  classical
  let eLam := finCongr (card_ofPartition lam); let eMu := finCongr (card_ofPartition μ)
  rcases TauCeti.exists_ne_rowIndex_eq_colIndex_eq_of_not_dominates P Q (eMu.trans eLam.symm) h with
    ⟨x, y, hxy, hrow, hcol⟩
  let H₁ := (colSubgroup P).map eLam.permCongrHom.toMonoidHom
  let H₂ := (rowSubgroup Q).map eMu.permCongrHom.toMonoidHom
  have hcolS : murphyColSymm R P = ∑ c : H₁, single c.1 ((Perm.sign c.1 : ℤ) : R) := by
    rw [murphyColSymm_def, columnAntisymmetrizer_def, map_sum]
    refine (Fintype.sum_congr _ _ fun c => ?_).trans
      (Equiv.sum_comp (subgroupMapEquiv eLam.permCongrHom (colSubgroup P)) fun c : H₁ =>
        single c.1 ((Perm.sign c.1 : ℤ) : R))
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      permAlgCongr_single]
    change single (eLam.permCongr c.1) _ =
      single (eLam.permCongr c.1) ((Perm.sign (eLam.permCongr c.1) : ℤ) : R)
    rw [Perm.sign_permCongr]
  have hrowS : murphyRowSymm R Q = ∑ r : H₂, single r.1 (1 : R) := by
    rw [murphyRowSymm_def, rowSymmetrizer_def, map_sum]
    exact (Fintype.sum_congr _ _ fun _ => by simp [MonoidAlgebra.of_apply]; rfl).trans
      (Equiv.sum_comp (subgroupMapEquiv eMu.permCongrHom (rowSubgroup Q)) fun r : H₂ =>
        single r.1 (1 : R))
  have ht₁ : Equiv.swap (eMu x) (eMu y) ∈ H₁ := ⟨Equiv.swap _ _, swap_mem_colSubgroup hcol, by
    change eLam.permCongr (Equiv.swap (eLam.symm (eMu x)) (eLam.symm (eMu y))) = _
    rw [permCongr_swap_eq, eLam.apply_symm_apply, eLam.apply_symm_apply]⟩
  have ht₂ : Equiv.swap (eMu x) (eMu y) ∈ H₂ :=
    ⟨Equiv.swap x y, swap_mem_rowSubgroup hrow, permCongr_swap_eq eMu x y⟩
  rw [hcolS, hrowS]
  exact subgroupAltSum_mul_subgroupSum_eq_zero H₁ H₂ ht₁ ht₂
    (Perm.sign_swap fun heq => hxy (eMu.injective heq))

/-- **Dominance zero-sandwich (`b_P * a * a_Q = 0`)**: if `¬ lam.Dominates μ`, then
`b_P * a * a_Q = 0` over any `CommRing R`. -/
theorem murphyColSymm_mul_mul_murphyRowSymm_eq_zero_of_not_dominates {n : ℕ}
    {lam μ : n.Partition} (h : ¬ lam.Dominates μ)
    (P : YoungTableau (ofPartition lam)) (Q : YoungTableau (ofPartition μ))
    (a : MonoidAlgebra R (Perm (Fin n))) : murphyColSymm R P * a * murphyRowSymm R Q = 0 := by
  induction a using MonoidAlgebra.induction with
  | zero => simp
  | single_add g r b _ _ ih =>
    let g' := (finCongr (card_ofPartition μ).symm).permCongr g
    have hconj : single g (1 : R) * murphyRowSymm R Q =
        murphyRowSymm R (relabel g' Q) * single g (1 : R) := by
      rw [← murphyRow_self, single_mul_murphyRow, murphyRow_eq_symm_mul R rfl,
        permCongr_finCongr_cancel]
    rw [mul_add, add_mul, ih, add_zero,
      show single g r = r • single g (1 : R) by simp [MonoidAlgebra.smul_single],
      mul_smul_comm, smul_mul_assoc, mul_assoc, hconj, ← mul_assoc,
      murphyColSymm_mul_murphyRowSymm_eq_zero_of_not_dominates R h P (relabel g' Q),
      zero_mul, smul_zero]

/-- **Dominance zero-sandwich (`a_Q * a * b_P = 0`)**: if `¬ lam.Dominates μ`, then
`a_Q * a * b_P = 0` over any `CommRing R`. -/
theorem murphyRowSymm_mul_mul_murphyColSymm_eq_zero_of_not_dominates {n : ℕ}
    {lam μ : n.Partition} (h : ¬ lam.Dominates μ)
    (P : YoungTableau (ofPartition lam)) (Q : YoungTableau (ofPartition μ))
    (a : MonoidAlgebra R (Perm (Fin n))) : murphyRowSymm R Q * a * murphyColSymm R P = 0 := by
  apply (invLinearEquiv R (Perm (Fin n))).injective
  rw [map_zero, MonoidAlgebra.invLinearEquiv_mul, MonoidAlgebra.invLinearEquiv_mul,
    invLinearEquiv_murphyColSymm, invLinearEquiv_murphyRowSymm, ← mul_assoc]
  exact murphyColSymm_mul_mul_murphyRowSymm_eq_zero_of_not_dominates R h P Q (invLinearEquiv R _ a)

/-- **Combined zero-sandwich (`b_P * a_Q = 0`)**: for `P < Q` in `StdTableau n`, `b_P * a_Q = 0`. -/
theorem murphyColSymm_mul_murphyRowSymm_eq_zero_of_lt {n : ℕ} {P Q : StdTableau n} (h : P < Q) :
    murphyColSymm R P.tab.toTableau * murphyRowSymm R Q.tab.toTableau = 0 := by
  rcases StdTableau.lt_iff.mp h with hlex | ⟨hsh, _⟩
  · simpa using murphyColSymm_mul_mul_murphyRowSymm_eq_zero_of_not_dominates R
      (Nat.Partition.not_dominates_of_lexLT hlex) P.tab.toTableau Q.tab.toTableau 1
  · rcases P with ⟨lam, T⟩; rcases Q with ⟨μ, U⟩; dsimp at hsh; subst hsh
    rw [murphyColSymm_def, murphyRowSymm_def, ← map_mul,
      columnAntisymmetrizer_mul_rowSymmetrizer_eq_zero_of_lastLetterLT
        ((StdTableau.mk_lt_mk_iff T U).mp h), map_zero]

/-- **Combined zero-sandwich (`a_Q * b_P = 0`)**: for `P < Q` in `StdTableau n`, `a_Q * b_P = 0`. -/
theorem murphyRowSymm_mul_murphyColSymm_eq_zero_of_lt {n : ℕ} {P Q : StdTableau n} (h : P < Q) :
    murphyRowSymm R Q.tab.toTableau * murphyColSymm R P.tab.toTableau = 0 := by
  apply (invLinearEquiv R (Perm (Fin n))).injective
  rw [map_zero, MonoidAlgebra.invLinearEquiv_mul, invLinearEquiv_murphyColSymm,
    invLinearEquiv_murphyRowSymm]
  exact murphyColSymm_mul_murphyRowSymm_eq_zero_of_lt R h

end FinNTransport
end RepresentationTheory.SymmetricGroup
end
