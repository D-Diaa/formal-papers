module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Bilinear

import PaperLib.LinearAlgebra.Matrix.IntegerLattice
import PaperLib.LinearAlgebra.Matrix.SmithNormalForm

/-!
# Finite-Index Subgroup Character Sums and Rational Lattice Diagonalization

This module develops finite-index abelian subgroup summation identities and rational matrix
commensurability results used in Siegel--Jacobi theta product formulas:

1. **Unit-valued complex characters (`PaperLib.AddChar.unitsEquivComplex`)**: equivalence between
   `ℂˣ`-valued and `ℂ`-valued additive characters on any `AddCommGroup`, induced `Fintype` and
   cardinality theorems on finite abelian groups, and orthogonality
   (`PaperLib.AddChar.sum_units_apply_eq_ite`).
2. **Coset summation and Igusa's lemma (`PaperLib.AddSubgroup.tsum_cosets`,
   `PaperLib.AddSubgroup.igusa_sum_eq`)**: decomposition of convergent series over cosets of a
   subgroup and Igusa's finite-index subgroup character-sum identity in both explicit-section and
   representative-free `Quotient.liftOn` forms.
3. **Rational matrix diagonalization and commensurable lattice generators
   (`PaperLib.Matrix.exists_unimodular_mul_eq_diagonal`,
   `PaperLib.Matrix.commensurable_matrix_of_diagonal`)**: integer-matrix lattice subgroup
   `PaperLib.Matrix.intMatrixSubgroup`, two-sided `GL_m(ℤ)` diagonalization of nonsingular
   `ℚ`-matrices with reduced positive fractions `qᵢ / pᵢ`, construction of the commensurable
   lattice generator `PaperLib.Matrix.commensurableMatrix p B₁`, and determinant-power index and
   cardinality formulas for `m × n` rational matrix lattices.
4. **Concrete non-vacuity checks**: explicit verification on `ℤ` with subgroups `2ℤ`, `3ℤ` and
   geometric decay `(1 / 2) ^ |k|`, and on a non-diagonal `2 × 2` rational matrix of determinant
   `1 / 2` and commensurable index `12 ^ n`
   (`PaperLib.Matrix.commensurable_matrix_witness_two_by_two`).

## Main declarations

* `PaperLib.AddChar.unitsEquivComplex`, `PaperLib.AddChar.unitsEquivComplex_apply`,
  `PaperLib.AddChar.unitsEquivComplex_symm_apply`, `PaperLib.AddChar.instFintypeUnits`,
  `PaperLib.AddChar.card_units_eq`, `PaperLib.AddChar.sum_units_apply_eq_ite`,
  `PaperLib.AddChar.norm_units_apply`: additive equivalence between `ℂˣ`-valued and `ℂ`-valued
  characters, finiteness, cardinality, unit norm, and orthogonality.
* `PaperLib.AddSubgroup.tsum_coset_eq_of_mk_eq`, `PaperLib.AddSubgroup.tsum_cosets`,
  `PaperLib.AddSubgroup.tsum_cosets_fintype`: coset decomposition of convergent `tsum`s over
  subgroups.
* `PaperLib.AddSubgroup.igusa_sum_eq`, `PaperLib.AddSubgroup.igusa_sum_eq_lift`: Igusa's
  finite-index character-sum identity for `L¹` functions on an abelian group, with explicit coset
  representatives and via `Quotient.liftOn`.
* `PaperLib.Matrix.intMatrixSubgroup`, `PaperLib.Matrix.intMatrixSubgroup_def`,
  `PaperLib.Matrix.mem_intMatrixSubgroup_iff`, `PaperLib.Matrix.mem_intMatrixSubgroup_iff_forall`:
  subgroup of `m × n` rational matrices with integer entries.
* `PaperLib.Matrix.exists_unimodular_mul_eq_diagonal`: two-sided `GL_m(ℤ)` diagonalization of a
  nonsingular `m × m` rational matrix into positive coprime ratios `q i / p i`.
* `PaperLib.Matrix.commensurableMatrix`, `PaperLib.Matrix.commensurableMatrix_def`,
  `PaperLib.Matrix.commensurableMatrix_apply`, `PaperLib.Matrix.commensurableMatrix_det_natAbs`,
  `PaperLib.Matrix.isUnit_det_map_commensurableMatrix`,
  `PaperLib.Matrix.commensurable_matrix_of_diagonal`: explicit integral generator `diag(p) * B₁⁻¹`
  for `ℤ^{m,n} + A ℤ^{m,n}` and its determinant.
* `PaperLib.Matrix.intMatrixSubgroup_le_map_mulLeft_inv`,
  `PaperLib.Matrix.index_intMatrixSubgroup_subgroupOf_map_inv`,
  `PaperLib.Matrix.finite_quotient_intMatrixSubgroup_map_inv`,
  `PaperLib.Matrix.natCard_quotient_intMatrixSubgroup_map_inv`: index, quotient finiteness, and
  cardinality `|det R| ^ n` for `(R⁻¹ ℤ^{m,n}) ⧸ ℤ^{m,n}`.
* `PaperLib.Matrix.commensurable_matrix_witness_two_by_two`: concrete `2 × 2` commensurable
  lattice generation verification.
-/

public section

/-! ### Unit-valued complex additive characters -/

namespace PaperLib.AddChar

open _root_.AddChar

section UnitsComplex

/-- Additive equivalence between `ℂˣ`-valued additive characters and `ℂ`-valued additive
characters on any additive commutative group `G`. Every `ψ : AddChar G ℂ` takes invertible values
with inverse `ψ (-a)` at `a : G`. -/
def unitsEquivComplex (G : Type*) [AddCommGroup G] : AddChar G ℂˣ ≃+ AddChar G ℂ where
  toFun χ := (Units.coeHom ℂ).compAddChar χ
  invFun ψ :=
    { toFun := fun a ↦
        ⟨ψ a, ψ (-a),
          by rw [← map_add_eq_mul, add_neg_cancel, map_zero_eq_one],
          by rw [← map_add_eq_mul, neg_add_cancel, map_zero_eq_one]⟩
      map_zero_eq_one' := Units.ext (by simp)
      map_add_eq_mul' := fun a b ↦ Units.ext (by simp [map_add_eq_mul]) }
  left_inv χ := by ext a : 1; exact Units.ext rfl
  right_inv ψ := by ext a; rfl
  map_add' χ₁ χ₂ := by ext a; rfl

/-- Evaluation of `AddChar.unitsEquivComplex` on a `ℂˣ`-valued character. -/
@[simp, grind =]
theorem unitsEquivComplex_apply {G : Type*} [AddCommGroup G] (χ : AddChar G ℂˣ) (a : G) :
    unitsEquivComplex G χ a = (χ a : ℂ) := by
  rfl

/-- Evaluation of the inverse of `AddChar.unitsEquivComplex`, coerced to `ℂ`. -/
@[simp, grind =]
theorem unitsEquivComplex_symm_apply {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) (a : G) :
    ((unitsEquivComplex G).symm ψ a : ℂ) = ψ a := by
  rfl

/-- Fintype instance on `AddChar G ℂˣ` for finite abelian groups `G`, transferred along
`AddChar.unitsEquivComplex`. -/
noncomputable scoped instance instFintypeUnits {G : Type*} [AddCommGroup G] [Finite G] :
    Fintype (AddChar G ℂˣ) :=
  Fintype.ofEquiv (AddChar G ℂ) (unitsEquivComplex G).symm

/-- The group of `ℂˣ`-valued characters of a finite abelian group `G` has cardinality equal to
`Fintype.card G`. -/
theorem card_units_eq {G : Type*} [AddCommGroup G] [Fintype G] :
    Fintype.card (AddChar G ℂˣ) = Fintype.card G := by
  rw [Fintype.card_congr (unitsEquivComplex G).toEquiv, AddChar.card_eq]

/-- Every value of a `ℂˣ`-valued character on a finite abelian group has complex norm `1`. -/
theorem norm_units_apply {G : Type*} [AddCommGroup G] [Finite G] (χ : AddChar G ℂˣ) (a : G) :
    ‖(χ a : ℂ)‖ = 1 :=
  (unitsEquivComplex G χ).norm_apply a

/-- Character orthogonality for `ℂˣ`-valued characters of a finite abelian group `G`. -/
theorem sum_units_apply_eq_ite {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a : G) :
    ∑ χ : AddChar G ℂˣ, (χ a : ℂ) = if a = 0 then (Fintype.card G : ℂ) else 0 := by
  rw [Fintype.sum_equiv (unitsEquivComplex G).toEquiv
      (fun χ : AddChar G ℂˣ ↦ (χ a : ℂ)) (fun ψ : AddChar G ℂ ↦ ψ a)
      (fun χ ↦ (unitsEquivComplex_apply χ a).symm),
    AddChar.sum_apply_eq_ite]

end UnitsComplex

end PaperLib.AddChar

open scoped PaperLib.AddChar

/-! ### Coset summation and Igusa's lemma -/

namespace PaperLib.AddSubgroup

section CosetTsum

private def cosetEquiv {L : Type*} [AddGroup L] (K : AddSubgroup L) (rep : L ⧸ K → L)
    (hrep : ∀ q : L ⧸ K, QuotientAddGroup.mk (rep q) = q) :
    (L ⧸ K) × K ≃ L where
  toFun p := rep p.1 + (p.2 : L)
  invFun x :=
    (QuotientAddGroup.mk x,
      ⟨-rep (QuotientAddGroup.mk x) + x,
        QuotientAddGroup.eq.mp (hrep (QuotientAddGroup.mk x))⟩)
  left_inv p := by
    rcases p with ⟨q, h⟩
    have hmk : QuotientAddGroup.mk (rep q + (h : L)) = q :=
      (QuotientAddGroup.mk_add_of_mem (rep q) h.2).trans (hrep q)
    ext
    · exact hmk
    · simp [hmk]
  right_inv x := add_neg_cancel_left _ _

/-- Summing `f (g + h)` over `h : K` depends only on the coset of `g` modulo `K`. -/
theorem tsum_coset_eq_of_mk_eq {L E : Type*} [AddGroup L] [AddCommMonoid E]
    [TopologicalSpace E] (K : AddSubgroup L) (f : L → E) {g₁ g₂ : L}
    (hmk : (QuotientAddGroup.mk g₁ : L ⧸ K) = QuotientAddGroup.mk g₂) :
    ∑' h : K, f (g₁ + h) = ∑' h : K, f (g₂ + h) := by
  let k : K := ⟨-g₁ + g₂, QuotientAddGroup.eq.mp hmk⟩
  rw [← (Equiv.addLeft k).tsum_eq (fun h : K ↦ f (g₁ + h))]
  refine tsum_congr fun h ↦ congrArg f ?_
  change g₁ + ((-g₁ + g₂) + (h : L)) = g₂ + (h : L)
  rw [← add_assoc, add_neg_cancel_left]

/-- Coset decomposition of a convergent `tsum` over an additive group `L` relative to an
additive subgroup `K` and a chosen section `rep : L ⧸ K → L`. -/
theorem tsum_cosets {L E : Type*} [AddGroup L] [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] (K : AddSubgroup L) (f : L → E)
    (hf : Summable f) (rep : L ⧸ K → L)
    (hrep : ∀ q : L ⧸ K, QuotientAddGroup.mk (rep q) = q) :
    ∑' x : L, f x = ∑' q : L ⧸ K, ∑' h : K, f (rep q + h) := by
  let e : (L ⧸ K) × K ≃ L := cosetEquiv K rep hrep
  have hsum : Summable (fun p : (L ⧸ K) × K ↦ f (e p)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, hsum.tsum_prod]
  rfl

/-- Finite-quotient coset decomposition of a convergent `tsum` over `L` as a finite sum over
`L ⧸ K` of inner `tsum`s over `K`. -/
theorem tsum_cosets_fintype {L E : Type*} [AddGroup L] [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] (K : AddSubgroup L) [Fintype (L ⧸ K)]
    (f : L → E) (hf : Summable f) (rep : L ⧸ K → L)
    (hrep : ∀ q : L ⧸ K, QuotientAddGroup.mk (rep q) = q) :
    ∑' x : L, f x = ∑ q : L ⧸ K, ∑' h : K, f (rep q + h) := by
  rw [tsum_cosets K f hf rep hrep, tsum_fintype]

end CosetTsum

section IgusaSum

/-- **Igusa's finite-index subgroup summation lemma.** Given finite-index additive subgroups
`L₁, L₂ ≤ L` of an abelian group `L`, an `L¹` function `Φ : L → ℂ`, and a section
`rep : L ⧸ L₂ → L`, summing `Φ` over `L₁` scaled by `[L : L₁]` equals the double sum over
characters `χ` of `L ⧸ L₁` and cosets `q` of `L ⧸ L₂` of `∑' h : L₂, χ (rep q + h) * Φ (rep q + h)`.
-/
theorem igusa_sum_eq {L : Type*} [AddCommGroup L] (L₁ L₂ : AddSubgroup L)
    [Finite (L ⧸ L₁)] [Fintype (L ⧸ L₂)] (Φ : L → ℂ)
    (hΦ : Summable (fun g : L ↦ ‖Φ g‖)) (rep : L ⧸ L₂ → L)
    (hrep : ∀ q : L ⧸ L₂, QuotientAddGroup.mk (rep q) = q) :
    (L₁.index : ℂ) * ∑' g : L₁, Φ g =
      ∑ χ : AddChar (L ⧸ L₁) ℂˣ, ∑ q : L ⧸ L₂, ∑' h : L₂,
        (χ (QuotientAddGroup.mk (rep q + h)) : ℂ) * Φ (rep q + h) := by
  classical
  cases nonempty_fintype (L ⧸ L₁)
  let f : AddChar (L ⧸ L₁) ℂˣ → L → ℂ :=
    fun χ x ↦ (χ (QuotientAddGroup.mk x) : ℂ) * Φ x
  have hf_sum : ∀ χ : AddChar (L ⧸ L₁) ℂˣ, Summable (f χ) := fun χ ↦ by
    refine Summable.of_norm_bounded hΦ fun x ↦ ?_
    simp [f, AddChar.norm_units_apply]
  have hcoset : ∀ χ : AddChar (L ⧸ L₁) ℂˣ,
      (∑ q : L ⧸ L₂, ∑' h : L₂, f χ (rep q + h)) = ∑' x : L, f χ x :=
    fun χ ↦ (tsum_cosets_fintype L₂ (f χ) (hf_sum χ) rep hrep).symm
  simp_rw [show ∀ χ q h,
      (χ (QuotientAddGroup.mk (rep q + h)) : ℂ) * Φ (rep q + h) = f χ (rep q + h)
      from fun _ _ _ ↦ rfl]
  simp_rw [hcoset]
  rw [← Summable.tsum_finsetSum (fun χ _ ↦ hf_sum χ)]
  have hpoint : ∀ x : L,
      (∑ χ : AddChar (L ⧸ L₁) ℂˣ, f χ x) =
        if x ∈ L₁ then (L₁.index : ℂ) * Φ x else 0 := fun x ↦ by
    calc ∑ χ : AddChar (L ⧸ L₁) ℂˣ, f χ x
        = (∑ χ : AddChar (L ⧸ L₁) ℂˣ, (χ (QuotientAddGroup.mk x) : ℂ)) * Φ x := by
          simp only [f, Finset.sum_mul]
      _ = (if (QuotientAddGroup.mk x : L ⧸ L₁) = 0 then
            (Fintype.card (L ⧸ L₁) : ℂ) else 0) * Φ x := by
          rw [AddChar.sum_units_apply_eq_ite]
      _ = if x ∈ L₁ then (L₁.index : ℂ) * Φ x else 0 := by
          by_cases hx : x ∈ L₁
          · have hmk : (QuotientAddGroup.mk x : L ⧸ L₁) = 0 :=
              (QuotientAddGroup.eq_zero_iff x).mpr hx
            rw [ite_eq_left hmk, ite_eq_left hx, AddSubgroup.index_eq_card,
              Nat.card_eq_fintype_card]
          · have hmk : (QuotientAddGroup.mk x : L ⧸ L₁) ≠ 0 :=
              mt (QuotientAddGroup.eq_zero_iff x).mp hx
            rw [ite_eq_right hmk, ite_eq_right hx, zero_mul]
  simp_rw [hpoint]
  calc (L₁.index : ℂ) * ∑' g : L₁, Φ g = ∑' g : L₁, (L₁.index : ℂ) * Φ g := (tsum_mul_left).symm
    _ = ∑' x : L, Set.indicator (L₁ : Set L) (fun y ↦ (L₁.index : ℂ) * Φ y) x :=
        tsum_subtype (L₁ : Set L) (fun y ↦ (L₁.index : ℂ) * Φ y)
    _ = ∑' x : L, (if x ∈ L₁ then (L₁.index : ℂ) * Φ x else 0) :=
        tsum_congr fun x ↦ by simp [Set.indicator]

/-- Representative-free `Quotient.liftOn` form of Igusa's finite-index subgroup summation
lemma (`AddSubgroup.igusa_sum_eq`). -/
theorem igusa_sum_eq_lift {L : Type*} [AddCommGroup L] (L₁ L₂ : AddSubgroup L)
    [Finite (L ⧸ L₁)] [Fintype (L ⧸ L₂)] (Φ : L → ℂ)
    (hΦ : Summable (fun g : L ↦ ‖Φ g‖)) :
    (L₁.index : ℂ) * ∑' g : L₁, Φ g =
      ∑ χ : AddChar (L ⧸ L₁) ℂˣ, ∑ q : L ⧸ L₂,
        Quotient.liftOn q
          (fun g ↦ ∑' h : L₂, (χ (QuotientAddGroup.mk (g + h)) : ℂ) * Φ (g + h))
          (fun _ _ h ↦ tsum_coset_eq_of_mk_eq L₂
            (fun x ↦ (χ (QuotientAddGroup.mk x) : ℂ) * Φ x) (Quotient.sound h)) := by
  have h := igusa_sum_eq L₁ L₂ Φ hΦ Quotient.out Quotient.out_eq'
  refine h.trans (Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_)
  conv_rhs => rw [← Quotient.out_eq' q]
  rfl

end IgusaSum

end PaperLib.AddSubgroup

/-! ### Rational matrix diagonalization and commensurable lattice generators -/

namespace PaperLib.Matrix

open _root_.Matrix

section IntMatrixSubgroup

/-- The additive subgroup of `m × n` rational matrices whose entries are integers. -/
def intMatrixSubgroup (m n : ℕ) : AddSubgroup (Matrix (Fin m) (Fin n) ℚ) :=
  ((Int.castAddHom ℚ).mapMatrix).range

/-- Definitional equation for `PaperLib.Matrix.intMatrixSubgroup`. -/
theorem intMatrixSubgroup_def (m n : ℕ) :
    intMatrixSubgroup m n = ((Int.castAddHom ℚ).mapMatrix (m := Fin m) (n := Fin n)).range :=
  (rfl)

/-- A rational matrix belongs to `PaperLib.Matrix.intMatrixSubgroup m n` if and only if it is the
cast of an integer matrix `Z : Matrix (Fin m) (Fin n) ℤ`. -/
@[grind =]
theorem mem_intMatrixSubgroup_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ} :
    M ∈ intMatrixSubgroup m n ↔ ∃ Z : Matrix (Fin m) (Fin n) ℤ, Z.map (Int.cast : ℤ → ℚ) = M :=
  (Iff.rfl)

/-- A rational matrix belongs to `Matrix.intMatrixSubgroup m n` if and only if every entry lies
in the range of `Int.cast : ℤ → ℚ`. -/
theorem mem_intMatrixSubgroup_iff_forall {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ} :
    M ∈ intMatrixSubgroup m n ↔ ∀ i j, ∃ z : ℤ, (z : ℚ) = M i j := by
  rw [mem_intMatrixSubgroup_iff]
  constructor
  · rintro ⟨Z, rfl⟩ i j
    exact ⟨Z i j, rfl⟩
  · intro h
    choose Z hZ using h
    exact ⟨Matrix.of Z, by ext i j; exact hZ i j⟩

private lemma map_intCast_mem_intMatrixSubgroup {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℤ) :
    Z.map (Int.cast : ℤ → ℚ) ∈ intMatrixSubgroup m n :=
  ⟨Z, rfl⟩

private lemma map_intCast_mul {k m n : ℕ} (M : Matrix (Fin k) (Fin m) ℤ)
    (N : Matrix (Fin m) (Fin n) ℤ) :
    (M * N).map (Int.cast : ℤ → ℚ) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma map_intCast_diagonal {m : ℕ} (d : Fin m → ℤ) :
    (Matrix.diagonal d).map (Int.cast : ℤ → ℚ) = Matrix.diagonal (fun i ↦ (d i : ℚ)) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

end IntMatrixSubgroup

section RationalDiagonalization

/-- **Two-sided `GL_m(ℤ)` diagonalization of nonsingular rational matrices.** Every
invertible `m × m` rational matrix `A` satisfies `B₁⁻¹ * A * B₂ = diag(q₁ / p₁, ..., qₘ / pₘ)`
for unimodular integer matrices `B₁, B₂ : GL (Fin m) ℤ` and positive coprime naturals `qᵢ, pᵢ`.
-/
theorem exists_unimodular_mul_eq_diagonal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (hA : IsUnit A.det) :
    ∃ (B₁ B₂ : GL (Fin m) ℤ) (q p : Fin m → ℕ),
      (∀ i, 0 < q i) ∧ (∀ i, 0 < p i) ∧ (∀ i, Nat.Coprime (q i) (p i)) ∧
      ((B₁⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ).map Int.cast * A *
        ((B₂ : Matrix (Fin m) (Fin m) ℤ).map Int.cast) =
        Matrix.diagonal (fun i ↦ (q i : ℚ) / (p i : ℚ)) := by
  let d : ℕ := ∏ i : Fin m, ∏ j : Fin m, (A i j).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (A i j).pos
  have hd_ne_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hdvd : ∀ i j : Fin m, (A i j).den ∣ d := fun i j ↦
    (Finset.dvd_prod_of_mem (fun j ↦ (A i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i ↦ ∏ j : Fin m, (A i j).den) (Finset.mem_univ i))
  let A_int : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i j ↦ (A i j).num * ↑(d / (A i j).den)
  have hA_int_map : A_int.map (Int.cast : ℤ → ℚ) = (d : ℚ) • A := by
    ext i j
    have hmul_den : ((d / (A i j).den : ℕ) : ℚ) * ((A i j).den : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd i j)
    have hden : ((A i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A i j).den_nz
    apply mul_right_cancel₀ hden
    calc (A_int.map (Int.cast : ℤ → ℚ)) i j * ((A i j).den : ℚ)
        = ((A i j).num : ℚ) * (((d / (A i j).den : ℕ) : ℚ) * ((A i j).den : ℚ)) := by
          dsimp only [A_int]
          simp only [Matrix.map_apply, Matrix.of_apply, Int.cast_mul, Int.cast_natCast, mul_assoc]
      _ = ((A i j).num : ℚ) * (d : ℚ) := by rw [hmul_den]
      _ = (d : ℚ) * (((A i j).num : ℚ) / ((A i j).den : ℚ) * ((A i j).den : ℚ)) := by
          rw [div_mul_cancel₀ _ hden, mul_comm]
      _ = ((d : ℚ) • A) i j * ((A i j).den : ℚ) := by
          rw [Rat.num_div_den, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have hA_int_det : A_int.det ≠ 0 := by
    intro hzero
    have hmap_det : (A_int.map (Int.cast : ℤ → ℚ)).det = 0 := by
      have h : (A_int.map (Int.cast : ℤ → ℚ)).det = (A_int.det : ℚ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℚ) A_int).symm
      rw [h, hzero, Int.cast_zero]
    rw [hA_int_map, Matrix.det_smul, Fintype.card_fin] at hmap_det
    exact mul_ne_zero (pow_ne_zero m hd_ne_q) hA.ne_zero hmap_det
  obtain ⟨r, hrk, _, U, V, a, ha_pos, _, hSNF⟩ := exists_rect_smith_normal_form A_int
  have hr_eq : r = m := by
    by_contra hne
    have hlt : r < m := lt_of_le_of_ne hrk hne
    have hdet_snf : (rectDiagonal m m a).det = 0 :=
      det_eq_zero_of_row_eq_zero ⟨r, hlt⟩ fun j ↦ rectDiagonal_apply_of_ge m m a le_rfl
    rw [← hSNF, det_mul, det_mul] at hdet_snf
    exact mul_ne_zero (mul_ne_zero U.det_ne_zero hA_int_det) V.det_ne_zero hdet_snf
  let a_sq : Fin m → ℤ := fun i ↦ a ⟨i, hr_eq.symm ▸ i.isLt⟩
  have hrect_eq : rectDiagonal m m a = Matrix.diagonal a_sq := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [rectDiagonal_apply_same m m a i i rfl (hr_eq.symm ▸ i.isLt), diagonal_apply_eq]
    · rw [rectDiagonal_apply_ne m m a (Fin.val_ne_of_ne hij), diagonal_apply_ne _ hij]
  rw [hrect_eq] at hSNF
  let B₁ : GL (Fin m) ℤ := U⁻¹
  let B₂ : GL (Fin m) ℤ := V
  have hSNF_q :
      ((B₁⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ).map Int.cast *
          ((d : ℚ) • A) * ((B₂ : Matrix (Fin m) (Fin m) ℤ).map Int.cast) =
        Matrix.diagonal (fun i ↦ (a_sq i : ℚ)) := by
    have h := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) hSNF
    simp only [B₁, B₂, inv_inv]
    rwa [map_intCast_mul, map_intCast_mul, hA_int_map, map_intCast_diagonal] at h
  have hdiag_a :
      ((B₁⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ).map Int.cast * A *
          ((B₂ : Matrix (Fin m) (Fin m) ℤ).map Int.cast) =
        Matrix.diagonal (fun i ↦ (a_sq i : ℚ) / (d : ℚ)) := by
    have hmul := congrArg ((d : ℚ)⁻¹ • ·) hSNF_q
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hd_ne_q,
      one_smul] at hmul
    rw [hmul]
    ext i j
    by_cases hij : i = j <;> simp [hij, div_eq_inv_mul]
  let r_rat : Fin m → ℚ := fun i ↦ (a_sq i : ℚ) / (d : ℚ)
  have hr_pos : ∀ i, 0 < r_rat i := fun i ↦
    div_pos (Int.cast_pos.mpr (ha_pos ⟨i, hr_eq.symm ▸ i.isLt⟩)) (Nat.cast_pos.mpr hd_pos)
  let q : Fin m → ℕ := fun i ↦ (r_rat i).num.natAbs
  let p : Fin m → ℕ := fun i ↦ (r_rat i).den
  refine ⟨B₁, B₂, q, p, fun i ↦ Int.natAbs_pos.mpr (Rat.num_pos.mpr (hr_pos i)).ne',
    fun i ↦ (r_rat i).pos, fun i ↦ (r_rat i).reduced, ?_⟩
  rw [hdiag_a]
  congr 1
  ext i
  have hnum_pos : 0 < (r_rat i).num := Rat.num_pos.mpr (hr_pos i)
  have hq_cast : ((q i : ℕ) : ℚ) = ((r_rat i).num : ℚ) := by
    dsimp only [q]
    rw [← Int.cast_natCast (r_rat i).num.natAbs, Int.natAbs_of_nonneg hnum_pos.le]
  rw [hq_cast]
  exact (Rat.num_div_den (r_rat i)).symm

/-- Integral commensurable-lattice generator `diag(p) * B₁⁻¹` associated to denominators `p` and
a unimodular left factor `B₁ : GL (Fin m) ℤ`. -/
def commensurableMatrix {m : ℕ} (p : Fin m → ℕ) (B₁ : GL (Fin m) ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.diagonal (fun i ↦ (p i : ℤ)) * ((B₁⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ)

/-- Definitional equation for `Matrix.commensurableMatrix`. -/
theorem commensurableMatrix_def {m : ℕ} (p : Fin m → ℕ) (B₁ : GL (Fin m) ℤ) :
    commensurableMatrix p B₁ =
      Matrix.diagonal (fun i ↦ (p i : ℤ)) * ((B₁⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) :=
  (rfl)

/-- Entrywise evaluation of `Matrix.commensurableMatrix`. -/
@[simp, grind =]
theorem commensurableMatrix_apply {m : ℕ} (p : Fin m → ℕ) (B₁ : GL (Fin m) ℤ) (i j : Fin m) :
    commensurableMatrix p B₁ i j =
      (p i : ℤ) * ((B₁⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) i j := by
  rw [commensurableMatrix_def, Matrix.diagonal_mul]

/-- The absolute value of the determinant of `Matrix.commensurableMatrix p B₁` is `∏ i, p i`. -/
theorem commensurableMatrix_det_natAbs {m : ℕ} (p : Fin m → ℕ) (B₁ : GL (Fin m) ℤ) :
    (commensurableMatrix p B₁).det.natAbs = ∏ i : Fin m, p i := by
  rw [commensurableMatrix_def, Matrix.det_mul, Matrix.det_diagonal, Int.natAbs_mul]
  have hB₁_det : IsUnit (((B₁⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ).det) :=
    (GeneralLinearGroup.det B₁⁻¹).isUnit
  have hunit_abs : (((B₁⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ).det).natAbs = 1 := by
    rcases Int.isUnit_iff.mp hB₁_det with h | h
    · rw [h]
      decide
    · rw [h]
      decide
  rw [hunit_abs, mul_one, ← Nat.cast_prod, Int.natAbs_natCast]

/-- When all denominators `p i` are positive, the rational determinant of
`Matrix.commensurableMatrix p B₁` is a unit. -/
theorem isUnit_det_map_commensurableMatrix {m : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    (B₁ : GL (Fin m) ℤ) :
    IsUnit ((commensurableMatrix p B₁).map (Int.cast : ℤ → ℚ)).det := by
  have hprod_ne : (∏ i : Fin m, p i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp i).ne'
  have hdet_ne : (commensurableMatrix p B₁).det ≠ 0 := fun h0 ↦
    hprod_ne (by simpa [h0] using (commensurableMatrix_det_natAbs p B₁).symm)
  have hmap_det : ((commensurableMatrix p B₁).map (Int.cast : ℤ → ℚ)).det =
      ((commensurableMatrix p B₁).det : ℚ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℚ) (commensurableMatrix p B₁)).symm
  rw [hmap_det]
  exact Ne.isUnit (Int.cast_ne_zero.mpr hdet_ne)

/-- **Commensurable lattice generator from diagonalization.** Given
`B₁⁻¹ * A * B₂ = diag(q₁ / p₁, ..., qₘ / pₘ)` with `B₁, B₂ ∈ GL_m(ℤ)`, `0 < pᵢ`, and
`gcd(qᵢ, pᵢ) = 1`, the integral matrix `R = commensurableMatrix p B₁` satisfies:
1. `R` is nonsingular over `ℚ` with `|det R| = ∏ i, p i`;
2. for every `n : ℕ`, `ℤ^{m,n} ⊔ A * ℤ^{m,n} = R⁻¹ * ℤ^{m,n}`. -/
theorem commensurable_matrix_of_diagonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ}
    {B₁ B₂ : GL (Fin m) ℤ} {q p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    (hcop : ∀ i, Nat.Coprime (q i) (p i))
    (hdiag : ((B₁⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ).map Int.cast * A *
      ((B₂ : Matrix (Fin m) (Fin m) ℤ).map Int.cast) =
      Matrix.diagonal (fun i ↦ (q i : ℚ) / (p i : ℚ))) :
    IsUnit ((commensurableMatrix p B₁).map (Int.cast : ℤ → ℚ)).det ∧
      (commensurableMatrix p B₁).det.natAbs = ∏ i : Fin m, p i ∧
      ∀ n : ℕ,
        intMatrixSubgroup m n ⊔
          (intMatrixSubgroup m n).map (_root_.mulLeftLinearMap (Fin n) ℚ A).toAddMonoidHom =
          (intMatrixSubgroup m n).map
            (_root_.mulLeftLinearMap (Fin n) ℚ
              ((commensurableMatrix p B₁).map (Int.cast : ℤ → ℚ))⁻¹).toAddMonoidHom := by
  have hunit : IsUnit ((commensurableMatrix p B₁).map (Int.cast : ℤ → ℚ)).det :=
    isUnit_det_map_commensurableMatrix hp B₁
  have hdet : (commensurableMatrix p B₁).det.natAbs = ∏ i : Fin m, p i :=
    commensurableMatrix_det_natAbs p B₁
  refine ⟨hunit, hdet, fun n ↦ ?_⟩
  let B₁ℚ : Matrix (Fin m) (Fin m) ℚ := (B₁ : Matrix (Fin m) (Fin m) ℤ).map Int.cast
  let B₁invℚ : Matrix (Fin m) (Fin m) ℤ := (B₁⁻¹ : GL (Fin m) ℤ)
  let B₁invℚ' : Matrix (Fin m) (Fin m) ℚ := B₁invℚ.map Int.cast
  let B₂ℚ : Matrix (Fin m) (Fin m) ℚ := (B₂ : Matrix (Fin m) (Fin m) ℤ).map Int.cast
  let B₂invℚ : Matrix (Fin m) (Fin m) ℚ :=
    ((B₂⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ).map Int.cast
  have hB₁_mul : B₁ℚ * B₁invℚ' = 1 := by
    simpa [B₁ℚ, B₁invℚ, B₁invℚ'] using
      GeneralLinearGroup.coe_map_mul_map_inv (Int.castRingHom ℚ) B₁
  have hB₁_inv_mul : B₁invℚ' * B₁ℚ = 1 := by
    simpa [B₁ℚ, B₁invℚ, B₁invℚ'] using
      GeneralLinearGroup.coe_map_inv_mul_map (Int.castRingHom ℚ) B₁
  have hB₂_mul : B₂ℚ * B₂invℚ = 1 := by
    simpa [B₂ℚ, B₂invℚ] using GeneralLinearGroup.coe_map_mul_map_inv (Int.castRingHom ℚ) B₂
  have hB₂_inv_mul : B₂invℚ * B₂ℚ = 1 := by
    simpa [B₂ℚ, B₂invℚ] using GeneralLinearGroup.coe_map_inv_mul_map (Int.castRingHom ℚ) B₂
  let P : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal (fun i ↦ (p i : ℚ))
  let Pinv : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal (fun i ↦ ((p i : ℚ))⁻¹)
  let Q : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal (fun i ↦ (q i : ℚ))
  let D : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal (fun i ↦ (q i : ℚ) / (p i : ℚ))
  let Rℚ : Matrix (Fin m) (Fin m) ℚ := (commensurableMatrix p B₁).map Int.cast
  have hP_mul : P * Pinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    ext i; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hp i).ne')
  have hPinv_mul : Pinv * P = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    ext i; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hp i).ne')
  have hD_eq : D = Pinv * Q := by
    ext i j; by_cases hij : i = j <;> simp [D, Pinv, Q, hij, div_eq_inv_mul]
  have hRℚ_eq : Rℚ = P * B₁invℚ' := by
    change ((Matrix.diagonal (fun i ↦ (p i : ℤ)) * B₁invℚ).map (Int.cast : ℤ → ℚ)) = P * B₁invℚ'
    rw [map_intCast_mul, map_intCast_diagonal]; rfl
  have hRℚ_inv : Rℚ⁻¹ = B₁ℚ * Pinv := Matrix.inv_eq_right_inv (by
    calc Rℚ * (B₁ℚ * Pinv) = P * (B₁invℚ' * B₁ℚ) * Pinv := by simp only [hRℚ_eq, Matrix.mul_assoc]
      _ = 1 := by rw [hB₁_inv_mul, Matrix.mul_one, hP_mul])
  have hRℚ_inv_mul : Rℚ⁻¹ * Rℚ = 1 := Matrix.nonsing_inv_mul Rℚ hunit
  have hA_eq : A = B₁ℚ * D * B₂invℚ := by
    calc A = (B₁ℚ * B₁invℚ') * A * (B₂ℚ * B₂invℚ) := by
          rw [hB₁_mul, hB₂_mul, Matrix.one_mul, Matrix.mul_one]
      _ = B₁ℚ * (B₁invℚ' * A * B₂ℚ) * B₂invℚ := by simp only [Matrix.mul_assoc]
      _ = B₁ℚ * D * B₂invℚ := by rw [hdiag]
  apply le_antisymm
  · rw [sup_le_iff]
    constructor
    · intro M hM
      obtain ⟨Z, rfl⟩ := mem_intMatrixSubgroup_iff.mp hM
      refine ⟨Rℚ * Z.map Int.cast, ?_, ?_⟩
      · have hmem : (commensurableMatrix p B₁ * Z).map (Int.cast : ℤ → ℚ) ∈
            intMatrixSubgroup m n :=
          map_intCast_mem_intMatrixSubgroup _
        rwa [map_intCast_mul] at hmem
      · simp only [LinearMap.toAddMonoidHom_coe, _root_.mulLeftLinearMap_apply]
        rw [← Matrix.mul_assoc, hRℚ_inv_mul, Matrix.one_mul]
    · rintro _ ⟨M, hM, rfl⟩
      obtain ⟨Z, rfl⟩ := mem_intMatrixSubgroup_iff.mp hM
      let W : Matrix (Fin m) (Fin n) ℤ :=
        Matrix.diagonal (fun i ↦ (q i : ℤ)) * (↑B₂⁻¹ : Matrix (Fin m) (Fin m) ℤ) * Z
      refine ⟨W.map Int.cast, map_intCast_mem_intMatrixSubgroup W, ?_⟩
      change Rℚ⁻¹ * W.map (Int.cast : ℤ → ℚ) = A * Z.map (Int.cast : ℤ → ℚ)
      have hW_q : W.map (Int.cast : ℤ → ℚ) = Q * B₂invℚ * Z.map Int.cast := by
        dsimp only [W]
        rw [map_intCast_mul, map_intCast_mul, map_intCast_diagonal]
        rfl
      rw [hW_q, hA_eq, hD_eq, hRℚ_inv]
      simp only [Matrix.mul_assoc]
  · rintro _ ⟨M, hM, rfl⟩
    obtain ⟨Z, rfl⟩ := mem_intMatrixSubgroup_iff.mp hM
    simp only [LinearMap.toAddMonoidHom_coe, _root_.mulLeftLinearMap_apply]
    let u : Fin m → ℤ := fun i ↦ Nat.gcdA (q i) (p i)
    let v : Fin m → ℤ := fun i ↦ Nat.gcdB (q i) (p i)
    have hbez : ∀ i : Fin m, u i * (q i : ℤ) + v i * (p i : ℤ) = 1 := fun i ↦ by
      have h := Nat.gcd_eq_gcd_ab (q i) (p i)
      rw [hcop i] at h
      dsimp only [u, v]
      norm_num at h ⊢
      linarith
    let U : Matrix (Fin m) (Fin m) ℤ := Matrix.diagonal u
    let V : Matrix (Fin m) (Fin m) ℤ := Matrix.diagonal v
    let Uℚ : Matrix (Fin m) (Fin m) ℚ := U.map Int.cast
    let Vℚ : Matrix (Fin m) (Fin m) ℚ := V.map Int.cast
    have hUV : Uℚ * Q + Vℚ * P = 1 := by
      have hU : Uℚ = Matrix.diagonal (fun i ↦ (u i : ℚ)) := map_intCast_diagonal u
      have hV : Vℚ = Matrix.diagonal (fun i ↦ (v i : ℚ)) := map_intCast_diagonal v
      rw [hU, hV, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add,
        Matrix.diagonal_eq_one]
      ext i
      simp only [Pi.one_apply]
      exact_mod_cast hbez i
    have hPinv_decomp : Pinv = Vℚ + D * Uℚ := by
      have hU : Uℚ = Matrix.diagonal (fun i ↦ (u i : ℚ)) := map_intCast_diagonal u
      have hV : Vℚ = Matrix.diagonal (fun i ↦ (v i : ℚ)) := map_intCast_diagonal v
      have hcomm₁ : Pinv * (Uℚ * Q) = (Pinv * Q) * Uℚ := by
        rw [hU]; ext i j; by_cases hij : i = j <;> simp [Pinv, Q, hij]; ring
      have hcomm₂ : Pinv * (Vℚ * P) = Vℚ * (Pinv * P) := by
        rw [hV]; ext i j; by_cases hij : i = j <;> simp [Pinv, P, hij]; ring
      calc Pinv = Pinv * (Uℚ * Q + Vℚ * P) := by rw [hUV, Matrix.mul_one]
        _ = Pinv * (Vℚ * P) + Pinv * (Uℚ * Q) := by rw [Matrix.mul_add, add_comm]
        _ = Vℚ * (Pinv * P) + (Pinv * Q) * Uℚ := by rw [hcomm₁, hcomm₂]
        _ = Vℚ + D * Uℚ := by rw [hPinv_mul, Matrix.mul_one, hD_eq]
    have hB₁D : B₁ℚ * D = A * B₂ℚ := by
      rw [hA_eq]; simp only [Matrix.mul_assoc, hB₂_inv_mul, Matrix.mul_one]
    have hdecomp : Rℚ⁻¹ * Z.map (Int.cast : ℤ → ℚ) =
        (B₁ℚ * Vℚ * Z.map (Int.cast : ℤ → ℚ)) + A * (B₂ℚ * Uℚ * Z.map (Int.cast : ℤ → ℚ)) := by
      calc Rℚ⁻¹ * Z.map (Int.cast : ℤ → ℚ) = B₁ℚ * (Vℚ + D * Uℚ) * Z.map (Int.cast : ℤ → ℚ) := by
            rw [hRℚ_inv, hPinv_decomp]
        _ = (B₁ℚ * Vℚ * Z.map (Int.cast : ℤ → ℚ)) +
              (B₁ℚ * D) * Uℚ * Z.map (Int.cast : ℤ → ℚ) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc B₁ℚ D Uℚ]
        _ = (B₁ℚ * Vℚ * Z.map (Int.cast : ℤ → ℚ)) + A * (B₂ℚ * Uℚ * Z.map (Int.cast : ℤ → ℚ)) := by
            rw [hB₁D]; simp only [Matrix.mul_assoc]
    rw [hdecomp]
    refine AddSubgroup.add_mem _ ?_ ?_
    · refine AddSubgroup.mem_sup_left ?_
      let X : Matrix (Fin m) (Fin n) ℤ := (B₁ : Matrix (Fin m) (Fin m) ℤ) * V * Z
      have hX : X.map (Int.cast : ℤ → ℚ) = B₁ℚ * Vℚ * Z.map (Int.cast : ℤ → ℚ) := by
        dsimp only [X]; rw [map_intCast_mul, map_intCast_mul]
      exact hX ▸ map_intCast_mem_intMatrixSubgroup X
    · refine AddSubgroup.mem_sup_right ?_
      let Y : Matrix (Fin m) (Fin n) ℤ := (B₂ : Matrix (Fin m) (Fin m) ℤ) * U * Z
      have hY : Y.map (Int.cast : ℤ → ℚ) = B₂ℚ * Uℚ * Z.map (Int.cast : ℤ → ℚ) := by
        dsimp only [Y]; rw [map_intCast_mul, map_intCast_mul]
      exact ⟨Y.map Int.cast, map_intCast_mem_intMatrixSubgroup Y,
        by simp only [LinearMap.toAddMonoidHom_coe, _root_.mulLeftLinearMap_apply, hY]⟩

end RationalDiagonalization

section LatticeIndex

private lemma det_ne_zero_of_isUnit_det_map_intCast {m : ℕ} {R : Matrix (Fin m) (Fin m) ℤ}
    (hR : IsUnit (R.map (Int.cast : ℤ → ℚ)).det) : R.det ≠ 0 := by
  intro h0
  have hmap : (R.map (Int.cast : ℤ → ℚ)).det = (R.det : ℚ) := by
    have h := (RingHom.map_det (Int.castRingHom ℚ) R).symm
    rw [RingHom.mapMatrix_apply] at h
    exact h
  rw [h0, Int.cast_zero] at hmap
  exact hR.ne_zero hmap

/-- The integer matrix subgroup `Matrix.intMatrixSubgroup m n` is contained in
`(R.map Int.cast)⁻¹ * Matrix.intMatrixSubgroup m n` whenever `(R.map Int.cast).det` is a unit. -/
theorem intMatrixSubgroup_le_map_mulLeft_inv {m n : ℕ} {R : Matrix (Fin m) (Fin m) ℤ}
    (hR : IsUnit (R.map (Int.cast : ℤ → ℚ)).det) :
    intMatrixSubgroup m n ≤
      (intMatrixSubgroup m n).map
        (_root_.mulLeftLinearMap (Fin n) ℚ (R.map (Int.cast : ℤ → ℚ))⁻¹).toAddMonoidHom := by
  intro M hM
  obtain ⟨Z, rfl⟩ := mem_intMatrixSubgroup_iff.mp hM
  refine ⟨(R * Z).map Int.cast, map_intCast_mem_intMatrixSubgroup (R * Z), ?_⟩
  simp only [LinearMap.toAddMonoidHom_coe, _root_.mulLeftLinearMap_apply]
  have hmul : (R * Z).map (Int.cast : ℤ → ℚ) = R.map Int.cast * Z.map Int.cast :=
    Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul]

/-- The index of `Matrix.intMatrixSubgroup m n` inside
`(R.map Int.cast)⁻¹ * Matrix.intMatrixSubgroup m n` equals `|det R| ^ n`. -/
theorem index_intMatrixSubgroup_subgroupOf_map_inv {m n : ℕ} {R : Matrix (Fin m) (Fin m) ℤ}
    (hR : IsUnit (R.map (Int.cast : ℤ → ℚ)).det) :
    ((intMatrixSubgroup m n).addSubgroupOf
      ((intMatrixSubgroup m n).map
        (_root_.mulLeftLinearMap (Fin n) ℚ
          (R.map (Int.cast : ℤ → ℚ))⁻¹).toAddMonoidHom)).index =
      R.det.natAbs ^ n := by
  let Rℚ : Matrix (Fin m) (Fin m) ℚ := R.map (Int.cast : ℤ → ℚ)
  let T : AddSubgroup (Matrix (Fin m) (Fin n) ℚ) :=
    (intMatrixSubgroup m n).map (_root_.mulLeftLinearMap (Fin n) ℚ Rℚ⁻¹).toAddMonoidHom
  have hmul_inv : Rℚ⁻¹ * Rℚ = 1 := Matrix.nonsing_inv_mul Rℚ hR
  have hinv_mul : Rℚ * Rℚ⁻¹ = 1 := Matrix.mul_nonsing_inv Rℚ hR
  let toT : (Fin n → (Fin m → ℤ)) →+ T :=
    { toFun := fun v ↦
        ⟨Rℚ⁻¹ * (Matrix.of fun i j ↦ v j i).map (Int.cast : ℤ → ℚ),
          ⟨(Matrix.of fun i j ↦ v j i).map Int.cast, map_intCast_mem_intMatrixSubgroup _, rfl⟩⟩
      map_zero' := Subtype.ext (by
        have hz : ((Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (0 : ℤ)).map
            (Int.cast : ℤ → ℚ)) = 0 := by ext i j; simp
        simp [hz])
      map_add' := fun u v ↦ Subtype.ext (by
        have hadd : (Matrix.of fun i j ↦ (u + v) j i).map (Int.cast : ℤ → ℚ) =
            (Matrix.of fun i j ↦ u j i).map Int.cast +
              (Matrix.of fun i j ↦ v j i).map Int.cast := by ext i j; simp
        change Rℚ⁻¹ * (Matrix.of fun i j ↦ (u + v) j i).map (Int.cast : ℤ → ℚ) =
          Rℚ⁻¹ * (Matrix.of fun i j ↦ u j i).map (Int.cast : ℤ → ℚ) +
            Rℚ⁻¹ * (Matrix.of fun i j ↦ v j i).map (Int.cast : ℤ → ℚ)
        rw [hadd, Matrix.mul_add]) }
  have hsurj : Function.Surjective toT := by
    rintro ⟨_, ⟨_, ⟨Z, rfl⟩, rfl⟩⟩
    exact ⟨fun j i ↦ Z i j, Subtype.ext rfl⟩
  have hcomap :
      ((intMatrixSubgroup m n).addSubgroupOf T).comap toT =
        AddSubgroup.pi Set.univ (fun _ : Fin n ↦ Matrix.intLatticeSubgroup R) := by
    ext v
    simp only [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, toT, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, mem_intMatrixSubgroup_iff, AddSubgroup.mem_pi, Set.mem_univ,
      forall_const, Matrix.mem_intLatticeSubgroup_iff]
    constructor
    · rintro ⟨W, hW⟩ j
      have hmul : (Matrix.of fun i k ↦ v k i).map (Int.cast : ℤ → ℚ) =
          (R * W).map (Int.cast : ℤ → ℚ) := by
        calc (Matrix.of fun i k ↦ v k i).map (Int.cast : ℤ → ℚ)
            = Rℚ * (Rℚ⁻¹ * (Matrix.of fun i k ↦ v k i).map Int.cast) := by
              rw [← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]
          _ = (R * W).map Int.cast := by rw [← hW, ← map_intCast_mul]
      refine ⟨fun i ↦ W i j, funext fun i ↦ ?_⟩
      have hij_q : ((R * W) i j : ℚ) = (v j i : ℚ) := by
        simpa using (congr_fun₂ hmul i j).symm
      have hij : (R * W) i j = v j i := Int.cast_injective hij_q
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hij
    · intro h
      choose w hw using h
      let W : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j ↦ w j i
      have hZW : (Matrix.of fun i j ↦ v j i) = R * W := by
        ext i j
        simpa [W, Matrix.mulVec, dotProduct, Matrix.mul_apply] using (congrFun (hw j) i).symm
      refine ⟨W, ?_⟩
      calc W.map (Int.cast : ℤ → ℚ) = Rℚ⁻¹ * (R * W).map Int.cast := by
            rw [map_intCast_mul, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul]
        _ = Rℚ⁻¹ * (Matrix.of fun i j ↦ v j i).map Int.cast := by rw [hZW]
  rw [← AddSubgroup.index_comap_of_surjective _ hsurj, hcomap, AddSubgroup.index_pi,
    Matrix.index_intLatticeSubgroup (det_ne_zero_of_isUnit_det_map_intCast hR),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Finiteness of the quotient
`((R.map Int.cast)⁻¹ * Matrix.intMatrixSubgroup m n) ⧸ Matrix.intMatrixSubgroup m n`. -/
theorem finite_quotient_intMatrixSubgroup_map_inv {m n : ℕ} {R : Matrix (Fin m) (Fin m) ℤ}
    (hR : IsUnit (R.map (Int.cast : ℤ → ℚ)).det) :
    Finite
      (((intMatrixSubgroup m n).map
        (_root_.mulLeftLinearMap (Fin n) ℚ (R.map (Int.cast : ℤ → ℚ))⁻¹).toAddMonoidHom) ⧸
        (intMatrixSubgroup m n).addSubgroupOf
          ((intMatrixSubgroup m n).map
            (_root_.mulLeftLinearMap (Fin n) ℚ
              (R.map (Int.cast : ℤ → ℚ))⁻¹).toAddMonoidHom)) := by
  have hne :
      ((intMatrixSubgroup m n).addSubgroupOf
        ((intMatrixSubgroup m n).map
          (_root_.mulLeftLinearMap (Fin n) ℚ
            (R.map (Int.cast : ℤ → ℚ))⁻¹).toAddMonoidHom)).index ≠ 0 := by
    rw [index_intMatrixSubgroup_subgroupOf_map_inv hR]
    exact pow_ne_zero n (Int.natAbs_ne_zero.mpr (det_ne_zero_of_isUnit_det_map_intCast hR))
  exact @AddSubgroup.finite_quotient_of_finiteIndex _ _ _ (AddSubgroup.finiteIndex_iff.mpr hne)

/-- Cardinality of the quotient
`((R.map Int.cast)⁻¹ * Matrix.intMatrixSubgroup m n) ⧸ Matrix.intMatrixSubgroup m n`
equals `|det R| ^ n`. -/
theorem natCard_quotient_intMatrixSubgroup_map_inv {m n : ℕ} {R : Matrix (Fin m) (Fin m) ℤ}
    (hR : IsUnit (R.map (Int.cast : ℤ → ℚ)).det) :
    Nat.card
      (((intMatrixSubgroup m n).map
        (_root_.mulLeftLinearMap (Fin n) ℚ (R.map (Int.cast : ℤ → ℚ))⁻¹).toAddMonoidHom) ⧸
        (intMatrixSubgroup m n).addSubgroupOf
          ((intMatrixSubgroup m n).map
            (_root_.mulLeftLinearMap (Fin n) ℚ
              (R.map (Int.cast : ℤ → ℚ))⁻¹).toAddMonoidHom)) =
      R.det.natAbs ^ n := by
  rw [← AddSubgroup.index_eq_card, index_intMatrixSubgroup_subgroupOf_map_inv hR]

end LatticeIndex

end PaperLib.Matrix

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

namespace PaperLib.AddSubgroup

private lemma summable_half_pow_natAbs :
    Summable (fun k : ℤ ↦ ‖(1 / 2 : ℂ) ^ k.natAbs‖) := by
  have hr : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hpos : Summable (fun n : ℕ ↦ ‖(1 / 2 : ℂ) ^ n‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hr
  have hneg : Summable (fun n : ℕ ↦ ‖(1 / 2 : ℂ) ^ (n + 1)‖) := by
    have h0 : Summable (fun n : ℕ ↦ ‖(1 / 2 : ℂ)‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg _) hr
    simpa only [Function.comp_def, norm_pow] using h0.comp_injective Nat.succ_injective
  have hsum : Summable (fun p : ℕ ⊕ ℕ ↦ ‖(1 / 2 : ℂ) ^ (Sum.elim id Nat.succ p)‖) :=
    hpos.sum _ hneg
  exact (Equiv.intEquivNatSumNat.symm.summable_iff).mp (hsum.congr fun p ↦ by
    cases p <;> simp [Equiv.intEquivNatSumNat])

private lemma tsum_quarter_pow_natAbs :
    ∑' m : ℤ, (1 / 4 : ℂ) ^ m.natAbs = 5 / 3 := by
  have hr : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hpos : Summable (fun n : ℕ ↦ (1 / 4 : ℂ) ^ n) := summable_geometric_of_norm_lt_one hr
  have hneg : Summable (fun n : ℕ ↦ (1 / 4 : ℂ) ^ (n + 1)) :=
    hpos.comp_injective Nat.succ_injective
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq (fun m : ℤ ↦ (1 / 4 : ℂ) ^ m.natAbs)]
  have hcongr : (fun p : ℕ ⊕ ℕ ↦ (1 / 4 : ℂ) ^ (Equiv.intEquivNatSumNat.symm p).natAbs) =
      Sum.elim (fun n ↦ (1 / 4 : ℂ) ^ n) (fun n ↦ (1 / 4 : ℂ) ^ (n + 1)) := by
    funext p; cases p <;> simp [Equiv.intEquivNatSumNat]
  rw [hcongr, Summable.tsum_sum hpos hneg]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 : ∑' n : ℕ, (1 / 4 : ℂ) ^ n = (1 - (1 / 4 : ℂ))⁻¹ := tsum_geometric_of_norm_lt_one hr
  have h2 : ∑' n : ℕ, (1 / 4 : ℂ) ^ (n + 1) = (1 / 4 : ℂ) * ∑' n : ℕ, (1 / 4 : ℂ) ^ n := by
    simp_rw [pow_succ']; exact tsum_mul_left
  rw [h2, h1]; norm_num

/-- Concrete non-vacuity witness for `PaperLib.AddSubgroup.igusa_sum_eq` on `ℤ` with
`L₁ = AddSubgroup.zmultiples 2`, `L₂ = AddSubgroup.zmultiples 3`, and
`Φ k = (1 / 2 : ℂ) ^ k.natAbs`, showing both sides equal `10 / 3` and witnessing nontrivial finite
quotients of orders `2` and `3`. -/
private theorem igusa_sum_witness :
    let L₁ : AddSubgroup ℤ := AddSubgroup.zmultiples 2
    let L₂ : AddSubgroup ℤ := AddSubgroup.zmultiples (3 : ℕ)
    let Φ : ℤ → ℂ := fun k ↦ (1 / 2 : ℂ) ^ k.natAbs
    let _ : Finite (ℤ ⧸ L₁) :=
      Finite.of_equiv (ZMod 2) (Int.quotientZMultiplesNatEquivZMod 2).symm
    let _ : Fintype (ℤ ⧸ L₂) :=
      Fintype.ofEquiv (ZMod 3) (Int.quotientZMultiplesNatEquivZMod 3).symm
    let rep : ℤ ⧸ L₂ → ℤ := fun q ↦ ((Int.quotientZMultiplesNatEquivZMod 3 q).val : ℤ)
    Summable (fun k : ℤ ↦ ‖Φ k‖) ∧ L₁.index = 2 ∧ Fintype.card (ℤ ⧸ L₂) = 3 ∧
      (∀ q : ℤ ⧸ L₂, QuotientAddGroup.mk (rep q) = q) ∧
      (L₁.index : ℂ) * ∑' g : L₁, Φ g = 10 / 3 ∧
      ∑ χ : AddChar (ℤ ⧸ L₁) ℂˣ, ∑ q : ℤ ⧸ L₂, ∑' h : L₂,
        (χ (QuotientAddGroup.mk (rep q + h)) : ℂ) * Φ (rep q + h) = 10 / 3 := by
  intro L₁ L₂ Φ _ _ rep
  have hΦ : Summable (fun k : ℤ ↦ ‖Φ k‖) := summable_half_pow_natAbs
  have hidx : L₁.index = 2 := by simp [L₁, Int.index_zmultiples]
  have hcard : Fintype.card (ℤ ⧸ L₂) = 3 := by
    rw [Fintype.card_congr (Int.quotientZMultiplesNatEquivZMod 3).toEquiv, ZMod.card]
  have hrep : ∀ q : ℤ ⧸ L₂, QuotientAddGroup.mk (rep q) = q := by
    intro q
    apply (Int.quotientZMultiplesNatEquivZMod 3).injective
    induction q using QuotientAddGroup.induction_on with | _ x =>
    have heqv : Int.quotientZMultiplesNatEquivZMod 3 (QuotientAddGroup.mk x) = (x : ZMod 3) := rfl
    change ((rep (QuotientAddGroup.mk x) : ℤ) : ZMod 3) =
      Int.quotientZMultiplesNatEquivZMod 3 (QuotientAddGroup.mk x)
    rw [heqv]; dsimp only [rep]; rw [heqv]; exact ZMod.intCast_zmod_cast (x : ZMod 3)
  let eL₁ : ℤ ≃ L₁ :=
    { toFun := fun m ↦ ⟨2 * m, AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by ring⟩⟩
      invFun := fun g ↦ g.1 / 2
      left_inv := fun m ↦ Int.mul_ediv_cancel_left m (by decide)
      right_inv := fun g ↦ Subtype.ext (by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
        simp only [zsmul_eq_mul] at hk; dsimp only; omega) }
  have hlhs : (L₁.index : ℂ) * ∑' g : L₁, Φ g = 10 / 3 := by
    rw [hidx, ← eL₁.tsum_eq (fun g : L₁ ↦ Φ g)]
    have hpow : (fun m : ℤ ↦ Φ (eL₁ m)) = fun m : ℤ ↦ (1 / 4 : ℂ) ^ m.natAbs := by
      funext m
      have hnat : (2 * m).natAbs = 2 * m.natAbs := by omega
      simp only [Φ, eL₁, Equiv.coe_fn_mk, hnat, pow_mul]; norm_num
    rw [hpow, tsum_quarter_pow_natAbs]; norm_num
  exact ⟨hΦ, hidx, hcard, hrep, hlhs, (igusa_sum_eq L₁ L₂ Φ hΦ rep hrep).symm.trans hlhs⟩

end PaperLib.AddSubgroup

namespace PaperLib.Matrix

/-- Concrete non-vacuity witness for `PaperLib.Matrix.exists_unimodular_mul_eq_diagonal` and
`PaperLib.Matrix.commensurable_matrix_of_diagonal` on `Fin 2`, using the non-diagonal rational
matrix `A = [[-1/12, 3/4], [-3/4, 3/4]]` with `det A = 1/2`, `B₁ = [[1, 1], [0, 1]]`,
`B₂ = [[1, 0], [1, 1]]`, diagonal ratios `2/3` and `3/4`, and commensurable index `12 ^ n`. -/
theorem commensurable_matrix_witness_two_by_two :
    let A : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of ![![(-1 / 12 : ℚ), 3 / 4], ![-3 / 4, 3 / 4]]
    let B₁ : GL (Fin 2) ℤ :=
      ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
        by ext i j; fin_cases i <;> fin_cases j <;> decide,
        by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
    let B₂ : GL (Fin 2) ℤ :=
      ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
        by ext i j; fin_cases i <;> fin_cases j <;> decide,
        by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
    let q : Fin 2 → ℕ := ![2, 3]
    let p : Fin 2 → ℕ := ![3, 4]
    IsUnit A.det ∧
      ((B₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast * A *
        ((B₂ : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast) =
        Matrix.diagonal (fun i ↦ (q i : ℚ) / (p i : ℚ)) ∧
      (commensurableMatrix p B₁).det.natAbs = 12 ∧
      ∀ n : ℕ,
        intMatrixSubgroup 2 n ⊔
          (intMatrixSubgroup 2 n).map (_root_.mulLeftLinearMap (Fin n) ℚ A).toAddMonoidHom =
          (intMatrixSubgroup 2 n).map
            (_root_.mulLeftLinearMap (Fin n) ℚ
              ((commensurableMatrix p B₁).map (Int.cast : ℤ → ℚ))⁻¹).toAddMonoidHom ∧
        Nat.card
          (((intMatrixSubgroup 2 n).map
            (_root_.mulLeftLinearMap (Fin n) ℚ
              ((commensurableMatrix p B₁).map (Int.cast : ℤ → ℚ))⁻¹).toAddMonoidHom) ⧸
            (intMatrixSubgroup 2 n).addSubgroupOf _) = 12 ^ n := by
  intro A B₁ B₂ q p
  have hdetA : IsUnit A.det := by rw [Matrix.det_fin_two]; exact Ne.isUnit (by norm_num [A])
  have hp : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> decide
  have hcop : ∀ i : Fin 2, Nat.Coprime (q i) (p i) := fun i ↦ by fin_cases i <;> decide
  have hdiag :
      ((B₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast * A *
        ((B₂ : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast) =
        Matrix.diagonal (fun i ↦ (q i : ℚ) / (p i : ℚ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B₁, B₂, q, p, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hunit, hdet_nat, hsup⟩ := commensurable_matrix_of_diagonal hp hcop hdiag
  have hdet12 : (commensurableMatrix p B₁).det.natAbs = 12 := by
    rw [hdet_nat, Fin.prod_univ_two]; decide
  refine ⟨hdetA, hdiag, hdet12, fun n ↦ ⟨hsup n, ?_⟩⟩
  rw [natCard_quotient_intMatrixSubgroup_map_inv hunit, hdet12]

end PaperLib.Matrix

end Witnesses
