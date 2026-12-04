module

public import PaperLib.FieldTheory.Finite.FrobeniusOrbitPairing
public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.NormSystem
public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.FieldTheory.Finite.OrderCount
public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import PaperLib.FieldTheory.Finite.PowerWaring
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import TauCeti.FieldTheory.Finite.Card
public import TauCeti.FieldTheory.Finite.EulerCriterion
public import TauCeti.FieldTheory.Finite.FactorizationPattern
public import TauCeti.FieldTheory.Finite.Four
public import TauCeti.FieldTheory.Finite.MinpolyOrbit
public import TauCeti.FieldTheory.Finite.PowAddSelf
public import TauCeti.FieldTheory.Finite.PowNeOne
public import TauCeti.FieldTheory.Finite.PowerSums
public import TauCeti.FieldTheory.Finite.RootsOfUnity
public import TauCeti.FieldTheory.Finite.SepClosedSubfield
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.EntanglementAssistedCode.EntanglementAssisted
public import PaperLib.InformationTheory.EntanglementAssistedCode.LinearCodeHull
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Characteristic-Free Finite-Field Stabilizer Codes on Entanglement-Assisted Spaces

This module constructs characteristic-free finite-field Heisenberg–Weyl operators `fieldWeylMat`,
commuting stabilizer group representations over any finite quadratic field extension `(E, σ)` with
fixed subfield `K₀` (`|E| = q^2`, `|K₀| = q`, valid in every characteristic including `char E = 2`),
and the orthogonal stabilizer code projector realizing `[[n, n + c - 2 * dim_E M, d; c]]_q`
Entanglement-Assisted Quantum Error-Correcting Codes from `σ`-Hermitian self-orthogonal codes `M`.

## Main declarations

* `EntanglementAssisted.fieldWeylMat`: finite-field shift-and-phase Heisenberg–Weyl unitary matrices
  on `(Ω → K₀)`.
* `EntanglementAssisted.channelMatrixUnitOp_eq_sum_fieldWeylMat`: Fourier expansion of local channel
  matrix units in the `fieldWeylMat` operator basis.
* `EntanglementAssisted.finrank_range_eaMatOp_of_idempotent_hermitian`: trace-equals-rank formula
  for Hermitian idempotent operators on `EAQuditSpace`.
* `EntanglementAssisted.exists_eaqecc_of_isGaloisSelfOrthogonal`: construction of an
  `[[|ι|, |ι| + c - 2 * dim_E M, d; c]]_q` EAQECC over `K₀` from any `σ`-Hermitian self-orthogonal
  code `M ≤ (ι ⊕ Fin c) → E` whose `σ`-Galois dual meets the pure channel slice `(x, 0)` only in
  words of Hamming weight `≥ d`.
-/

public section

noncomputable section

namespace EntanglementAssisted

open scoped ComplexOrder Matrix

section HermitianStabilizer

private lemma addChar_map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Multi-qudit Heisenberg–Weyl matrix `W(a, b)` over a finite field `K₀`:
`(W(a, b))_{x, y} = δ_{x, y + a} * stdAddChar K₀ (∑ j, b j * y j)`. -/
def fieldWeylMat (K₀ : Type*) [Field K₀] [Fintype K₀] [DecidableEq K₀]
    {Ω : Type*} [Fintype Ω] (a b : Ω → K₀) :
    Matrix (Ω → K₀) (Ω → K₀) ℂ :=
  Matrix.of fun x y ↦
    if x = y + a then AddChar.FiniteField.stdAddChar K₀ (∑ j : Ω, b j * y j) else 0

/-- `fieldWeylMat K₀ 0 0 = 1`. -/
theorem fieldWeylMat_zero (K₀ : Type*) [Field K₀] [Fintype K₀] [DecidableEq K₀]
    {Ω : Type*} [Fintype Ω] :
    fieldWeylMat K₀ (0 : Ω → K₀) (0 : Ω → K₀) = 1 := by
  ext x y
  simp [fieldWeylMat, Matrix.one_apply]

/-- Twisted group multiplication law of `fieldWeylMat`:
`W(a₁, b₁) * W(a₂, b₂) = stdAddChar K₀ (∑ j, b₁ j * a₂ j) • W(a₁ + a₂, b₁ + b₂)`. -/
theorem fieldWeylMat_mul (K₀ : Type*) [Field K₀] [Fintype K₀] [DecidableEq K₀]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (a₁ b₁ a₂ b₂ : Ω → K₀) :
    fieldWeylMat K₀ a₁ b₁ * fieldWeylMat K₀ a₂ b₂ =
      AddChar.FiniteField.stdAddChar K₀ (∑ j : Ω, b₁ j * a₂ j) •
        fieldWeylMat K₀ (a₁ + a₂) (b₁ + b₂) := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (z + a₂)]
  · simp only [fieldWeylMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hcond : (x = z + a₂ + a₁) ↔ (x = z + (a₁ + a₂)) := by
      constructor <;> (intro h; subst h; abel)
    by_cases hxz : x = z + (a₁ + a₂)
    · simp only [↓reduceIte]
      rw [ite_eq_left (hcond.mpr hxz), ite_eq_left hxz,
        ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.add_apply]; ring
    · rw [ite_eq_right (mt hcond.mp hxz), zero_mul, ite_eq_right hxz, mul_zero]
  · intro y _ hy
    simp [fieldWeylMat, hy]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Unitarity of `fieldWeylMat`: `W(a, b) * W(a, b)ᴴ = 1`. -/
theorem fieldWeylMat_mul_conjTranspose (K₀ : Type*) [Field K₀] [Fintype K₀] [DecidableEq K₀]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (a b : Ω → K₀) :
    fieldWeylMat K₀ a b * (fieldWeylMat K₀ a b)ᴴ = 1 := by
  have hchar : 0 < ringChar K₀ := (CharP.char_is_prime K₀ (ringChar K₀)).pos
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (x - a)]
  · simp only [Matrix.conjTranspose_apply, fieldWeylMat, Matrix.of_apply]
    have hx : x = x - a + a := by abel
    rw [ite_eq_left hx]
    by_cases hzx : x = z
    · subst hzx
      rw [ite_eq_left hx, Matrix.one_apply_eq, RCLike.star_def, AddChar.starComp_apply hchar,
        AddChar.inv_apply, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    · have hz : z ≠ x - a + a := fun hc ↦ hzx (hx.trans hc.symm)
      rw [ite_eq_right hz, star_zero, mul_zero, Matrix.one_apply_ne hzx]
  · intro y _ hy
    have hxy : x ≠ y + a := fun hc ↦ hy (by subst hc; abel)
    simp [fieldWeylMat, hxy]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma fieldWeylMat_pow (K₀ : Type*) [Field K₀] [Fintype K₀] [DecidableEq K₀]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (a b : Ω → K₀) :
    ∀ m : ℕ, fieldWeylMat K₀ a b ^ m =
      AddChar.FiniteField.stdAddChar K₀ ((m.choose 2 : K₀) * ∑ j : Ω, b j * a j) •
        fieldWeylMat K₀ (m • a) (m • b)
  | 0 => by simp [fieldWeylMat_zero]
  | m + 1 => by
    rw [pow_succ, fieldWeylMat_pow K₀ a b m, smul_mul_assoc, fieldWeylMat_mul, smul_smul,
      ← AddChar.map_add_eq_mul]
    have hsum : (∑ j : Ω, (m • b) j * a j) = (m : K₀) * ∑ j : Ω, b j * a j := by
      simp only [Pi.smul_apply, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have hchoose : ((m + 1).choose 2 : K₀) = (m.choose 2 : K₀) + (m : K₀) := by
      have hnat : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]
      rw [hnat, Nat.cast_add]
    have ha : m • a + a = (m + 1) • a := by rw [add_nsmul, one_nsmul]
    have hb : m • b + b = (m + 1) • b := by rw [add_nsmul, one_nsmul]
    rw [hsum, hchoose, add_mul, ha, hb]

/-- Trace of `fieldWeylMat`: `∑ x, W(a, b)_{x, x} = |K₀| ^ |Ω|` if `a = 0 ∧ b = 0`, else `0`. -/
theorem trace_fieldWeylMat (K₀ : Type*) [Field K₀] [Fintype K₀] [DecidableEq K₀]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (a b : Ω → K₀) :
    (∑ x : Ω → K₀, fieldWeylMat K₀ a b x x) =
      if a = 0 ∧ b = 0 then (Fintype.card K₀ : ℂ) ^ Fintype.card Ω else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [true_and, fieldWeylMat, Matrix.of_apply, add_zero, ↓reduceIte]
    have hprod (x : Ω → K₀) :
        AddChar.FiniteField.stdAddChar K₀ (∑ j : Ω, b j * x j) =
          ∏ j : Ω, AddChar.FiniteField.stdAddChar K₀ (b j * x j) :=
      addChar_map_sum _ _ _
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (j : Ω) (t : K₀) ↦ AddChar.FiniteField.stdAddChar K₀ (b j * t))]
    by_cases hb : b = 0
    · subst hb; simp
    · rw [ite_eq_right hb]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hne1 := (AddChar.FiniteField.isPrimitive_stdAddChar K₀) hj₀
      have h0 := AddChar.sum_eq_zero_of_ne_one hne1
      simpa only [AddChar.mulShift_apply] using h0
  · have hnot : ¬ (a = 0 ∧ b = 0) := fun hc ↦ ha hc.1
    rw [ite_eq_right hnot]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hxa : x ≠ x + a := fun hc ↦ ha (by linear_combination -hc)
    simp [fieldWeylMat, hxa]

/-- Every `channelMatrixUnitOp S x₀ y₀` on `EAQuditSpace K₀ ι c` expands as an explicit Fourier
combination of channel-supported `fieldWeylMat` operators on `S`. -/
theorem channelMatrixUnitOp_eq_sum_fieldWeylMat (K₀ : Type*) [Field K₀] [Fintype K₀]
    [DecidableEq K₀] {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (S : Finset ι) (x₀ y₀ : S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ → K₀) :
    let T : Finset (ι ⊕ Fin c) := S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩
    let a_shift : (ι ⊕ Fin c) → K₀ := fun j ↦
      if hj : j ∈ T then x₀ ⟨j, hj⟩ - y₀ ⟨j, hj⟩ else 0
    let liftT : (T → K₀) → ((ι ⊕ Fin c) → K₀) := fun b₀ j ↦
      if hj : j ∈ T then b₀ ⟨j, hj⟩ else 0
    channelMatrixUnitOp (c := c) S x₀ y₀ =
      ((Fintype.card K₀ : ℂ) ^ T.card)⁻¹ •
        ∑ b₀ : T → K₀,
          AddChar.FiniteField.stdAddChar K₀ (-∑ j : T, b₀ j * y₀ j) •
            eaMatOp (fieldWeylMat K₀ a_shift (liftT b₀)) := by
  intro T a_shift liftT
  apply Function.LeftInverse.injective eaMatOp_eaOpMat
  ext x y
  have hrhs : eaOpMat (((Fintype.card K₀ : ℂ) ^ T.card)⁻¹ •
      ∑ b₀ : T → K₀,
        AddChar.FiniteField.stdAddChar K₀ (-∑ j : T, b₀ j * y₀ j) •
          eaMatOp (fieldWeylMat K₀ a_shift (liftT b₀))) x y =
      ((Fintype.card K₀ : ℂ) ^ T.card)⁻¹ *
        ∑ b₀ : T → K₀,
          AddChar.FiniteField.stdAddChar K₀ (-∑ j : T, b₀ j * y₀ j) *
            fieldWeylMat K₀ a_shift (liftT b₀) x y := by
    simp only [eaOpMat_apply, LinearMap.smul_apply, LinearMap.sum_apply, WithLp.ofLp_smul,
      WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun b₀ _ ↦ by
      rw [← eaOpMat_apply (eaMatOp _) x y, eaOpMat_eaMatOp]
  rw [hrhs, channelMatrixUnitOp_def, eaOpMat_eaMatOp, Matrix.of_apply]
  by_cases hshift : x = y + a_shift
  · have hterm (b₀ : T → K₀) :
        AddChar.FiniteField.stdAddChar K₀ (-∑ j : T, b₀ j * y₀ j) *
          fieldWeylMat K₀ a_shift (liftT b₀) x y =
        ∏ j : T, AddChar.FiniteField.stdAddChar K₀ (b₀ j * (y j.1 - y₀ j)) := by
      simp only [fieldWeylMat, Matrix.of_apply, ite_eq_left hshift, ← AddChar.map_add_eq_mul]
      have hsum_lift : (∑ j : ι ⊕ Fin c, liftT b₀ j * y j) = ∑ j : T, b₀ j * y j.1 := by
        rw [← Finset.sum_subset T.subset_univ fun j _ hj ↦ by simp [liftT, hj]]
        symm
        refine Finset.sum_bij (fun (j : T) _ ↦ j.1) (fun j _ ↦ j.2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) fun ⟨j, hj⟩ _ ↦ ?_
        simp [liftT, hj]
      rw [hsum_lift, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← addChar_map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (j : T) (t : K₀) ↦
      AddChar.FiniteField.stdAddChar K₀ (t * (y j.1 - y₀ j)))]
    have hout : ∀ j, j ∉ T → x j = y j := fun j hj ↦ by
      simpa [a_shift, hj] using congrFun hshift j
    by_cases hy₀ : (fun j : T ↦ y j.1) = y₀
    · have hx₀ : (fun j : T ↦ x j.1) = x₀ := by
        ext ⟨j, hj⟩
        have h1 := congrFun hshift j
        have h2 := congrFun hy₀ ⟨j, hj⟩
        dsimp only [Pi.add_apply, a_shift] at h1 h2
        rw [dite_eq_left hj] at h1
        linear_combination h1 + h2
      rw [ite_eq_left ⟨hout, hx₀, hy₀⟩]
      have hprod_eq : (∏ j : T, ∑ t : K₀,
          AddChar.FiniteField.stdAddChar K₀ (t * (y j.1 - y₀ j))) =
          (Fintype.card K₀ : ℂ) ^ T.card := by
        have hfactor (j : T) : (∑ t : K₀,
            AddChar.FiniteField.stdAddChar K₀ (t * (y j.1 - y₀ j))) = Fintype.card K₀ := by
          have hj_eq : y j.1 = y₀ j := congrFun hy₀ j
          simp [hj_eq]
        simp_rw [hfactor]; simp
      have hq_ne : ((Fintype.card K₀ : ℂ) ^ T.card) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      rw [hprod_eq, inv_mul_cancel₀ hq_ne]
    · have hnot : ¬ ((∀ j, j ∉ T → x j = y j) ∧
          (fun j : T ↦ x j.1) = x₀ ∧ (fun j : T ↦ y j.1) = y₀) := fun hc ↦ hy₀ hc.2.2
      rw [ite_eq_right hnot]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy₀
      have hsub_ne : y j₀.1 - y₀ j₀ ≠ 0 := sub_ne_zero.mpr hj₀
      have hprod_zero : (∏ j : T, ∑ t : K₀,
          AddChar.FiniteField.stdAddChar K₀ (t * (y j.1 - y₀ j))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hne1 := (AddChar.FiniteField.isPrimitive_stdAddChar K₀) hsub_ne
        have h0 := AddChar.sum_eq_zero_of_ne_one hne1
        simpa only [AddChar.mulShift_apply, mul_comm (y j₀.1 - y₀ j₀)] using h0
      rw [hprod_zero, mul_zero]
  · have hnot : ¬ ((∀ j, j ∉ T → x j = y j) ∧
        (fun j : T ↦ x j.1) = x₀ ∧ (fun j : T ↦ y j.1) = y₀) := by
      rintro ⟨hout, hx₀, hy₀⟩; apply hshift; ext j
      by_cases hj : j ∈ T
      · have h1 := congrFun hx₀ ⟨j, hj⟩
        have h2 := congrFun hy₀ ⟨j, hj⟩
        dsimp only [Pi.add_apply, a_shift] at h1 h2 ⊢
        rw [dite_eq_left hj]; linear_combination h1 - h2
      · simpa [a_shift, hj] using hout j hj
    rw [ite_eq_right hnot]
    have hsum0 : (∑ b₀ : T → K₀,
        AddChar.FiniteField.stdAddChar K₀ (-∑ j : T, b₀ j * y₀ j) *
          fieldWeylMat K₀ a_shift (liftT b₀) x y) = 0 :=
      Finset.sum_eq_zero fun b₀ _ ↦ by simp [fieldWeylMat, hshift]
    rw [hsum0, mul_zero]

/-- For any Hermitian idempotent matrix `P` (`P * P = P`, `Pᴴ = P`), the `ℂ`-dimension of the range
`LinearMap.range (eaMatOp P)` equals the matrix trace `∑ x, P x x`. -/
theorem finrank_range_eaMatOp_of_idempotent_hermitian {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {c : ℕ} {P : Matrix ((ι ⊕ Fin c) → Q) ((ι ⊕ Fin c) → Q) ℂ}
    (hidem : P * P = P) (hherm : Pᴴ = P) :
    (Module.finrank ℂ (LinearMap.range (eaMatOp P)) : ℂ) =
      ∑ x : (ι ⊕ Fin c) → Q, P x x := by
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  let C := LinearMap.range (eaMatOp P)
  let K := Module.finrank ℂ C
  let b : OrthonormalBasis (Fin K) ℂ C := stdOrthonormalBasis ℂ C
  have hfix {u : EAQuditSpace Q ι c} (hu : u ∈ C) : eaMatOp P u = u := by
    rcases hu with ⟨w, rfl⟩
    rw [← LinearMap.comp_apply, ← eaMatOp_mul, hidem]
  have hP_diag (x : (ι ⊕ Fin c) → Q) :
      P x x = ∑ m : Fin K,
        star ((b m : EAQuditSpace Q ι c).ofLp x) * (b m : EAQuditSpace Q ι c).ofLp x := by
    rw [← eaOpMat_eaMatOp P, eaOpMat_apply]
    let v : EAQuditSpace Q ι c := EuclideanSpace.single x 1
    let pv : C := ⟨eaMatOp P v, LinearMap.mem_range_self _ v⟩
    have h1 := congrArg (fun w : C ↦ (w : EAQuditSpace Q ι c).ofLp x) (b.sum_repr pv).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, b.repr_apply_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hin : inner ℂ (b m) pv = star ((b m : EAQuditSpace Q ι c).ofLp x) := by
      change inner ℂ (b m : EAQuditSpace Q ι c) (eaMatOp P v) = _
      rw [← Matrix.conjTranspose_conjTranspose P, ← inner_eaMatOp_left Pᴴ, hherm, hfix (b m).2,
        PiLp.inner_apply, Finset.sum_eq_single x]
      · simp [v, RCLike.inner_apply]
      · intro z _ hzx; simp [v, hzx]
      · intro hnot; exact absurd (Finset.mem_univ x) hnot
    rw [hin]
  simp_rw [hP_diag]
  rw [Finset.sum_comm]
  have hm (m : Fin K) :
      (∑ x : (ι ⊕ Fin c) → Q,
        star ((b m : EAQuditSpace Q ι c).ofLp x) * (b m : EAQuditSpace Q ι c).ofLp x) = 1 := by
    have hnorm := b.inner_eq_one m
    rw [Submodule.coe_inner, PiLp.inner_apply] at hnorm
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hnorm
    rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
  simp_rw [hm]
  simp [K, C]

private lemma fin_list_commute_prod {R : Type*} [Ring R] :
    ∀ (r : ℕ) (f : Fin r → R) (y : R), (∀ i, Commute (f i) y) →
      Commute (List.ofFn f).prod y
  | 0, _, _, _ => by simp
  | r + 1, f, y, hc => by
    rw [List.ofFn_succ, List.prod_cons]
    exact (hc 0).mul_left (fin_list_commute_prod r (fun i ↦ f i.succ) y fun i ↦ hc i.succ)

private lemma fin_list_prod_mul_of_commute {R : Type*} [Ring R] :
    ∀ (r : ℕ) (f g : Fin r → R), (∀ i j, Commute (f i) (g j)) →
      (List.ofFn f).prod * (List.ofFn g).prod = (List.ofFn fun i ↦ f i * g i).prod
  | 0, _, _, _ => by simp
  | r + 1, f, g, hc => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
      List.prod_cons, List.prod_cons, List.prod_cons]
    have hc_prod : Commute (List.ofFn fun i : Fin r ↦ f i.succ).prod (g 0) :=
      fin_list_commute_prod r (fun i ↦ f i.succ) (g 0) fun i ↦ hc i.succ 0
    calc (f 0 * (List.ofFn fun i ↦ f i.succ).prod) * (g 0 * (List.ofFn fun i ↦ g i.succ).prod)
        = f 0 * ((List.ofFn fun i ↦ f i.succ).prod * g 0) *
            (List.ofFn fun i ↦ g i.succ).prod := by simp only [mul_assoc]
      _ = f 0 * (g 0 * (List.ofFn fun i ↦ f i.succ).prod) *
            (List.ofFn fun i ↦ g i.succ).prod := by rw [hc_prod.eq]
      _ = (f 0 * g 0) *
            ((List.ofFn fun i ↦ f i.succ).prod * (List.ofFn fun i ↦ g i.succ).prod) := by
          simp only [mul_assoc]
      _ = (f 0 * g 0) * (List.ofFn fun i ↦ f i.succ * g i.succ).prod := by
          rw [fin_list_prod_mul_of_commute r (fun i ↦ f i.succ) (fun i ↦ g i.succ)
            (fun i j ↦ hc i.succ j.succ)]

private lemma fin_list_prod_weyl_scalar {K₀ : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    ∀ (r : ℕ) (ζ : Fin r → ℂ) (a b : Fin r → Ω → K₀) (k : Fin r → ℕ),
      (∀ s, ‖ζ s‖ = 1) →
      ∃ η : ℂ, ‖η‖ = 1 ∧
        (List.ofFn fun s : Fin r ↦ (ζ s • fieldWeylMat K₀ (a s) (b s)) ^ (k s)).prod =
          η • fieldWeylMat K₀ (∑ s : Fin r, k s • a s) (∑ s : Fin r, k s • b s)
  | 0, _, _, _, _, _ => ⟨1, norm_one, by simp [fieldWeylMat_zero]⟩
  | r + 1, ζ, a, b, k, hζ => by
    obtain ⟨η', hη'_norm, hη'_eq⟩ := fin_list_prod_weyl_scalar r (fun i ↦ ζ i.succ)
      (fun i ↦ a i.succ) (fun i ↦ b i.succ) (fun i ↦ k i.succ) (fun i ↦ hζ i.succ)
    let c₀ : ℂ := ζ 0 ^ k 0 *
      AddChar.FiniteField.stdAddChar K₀ (((k 0).choose 2 : K₀) * ∑ j : Ω, b 0 j * a 0 j)
    let c₁ : ℂ := AddChar.FiniteField.stdAddChar K₀
      (∑ j : Ω, (k 0 • b 0) j * (∑ i : Fin r, k i.succ • a i.succ) j)
    have hnorm_char (z : K₀) : ‖AddChar.FiniteField.stdAddChar K₀ z‖ = 1 :=
      AddChar.norm_apply (AddChar.FiniteField.stdAddChar K₀) z
    have hc₀_norm : ‖c₀‖ = 1 := by
      dsimp only [c₀]
      rw [norm_mul, norm_pow, hζ 0, one_pow, one_mul, hnorm_char]
    refine ⟨c₀ * η' * c₁, ?_, ?_⟩
    · rw [norm_mul, norm_mul, hc₀_norm, hη'_norm, hnorm_char, mul_one, mul_one]
    · rw [List.ofFn_succ, List.prod_cons, hη'_eq, smul_pow, fieldWeylMat_pow,
        smul_smul, smul_mul_assoc, mul_smul_comm, fieldWeylMat_mul, smul_smul, smul_smul,
        Fin.sum_univ_succ, Fin.sum_univ_succ]

private lemma exists_quadratic_symplectic_coords {E Ω : Type*} [Field E] [Finite E] [Fintype Ω]
    {σ : E ≃+* E} (hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E))
    (M : Submodule E (Ω → E)) :
    let K₀ := (σ : E →+* E).eqLocusField (RingHom.id E)
    ∃ (θ : E) (cA cB : E →ₗ[K₀] K₀),
      (∀ z : E, z = (cA z : E) + (cB z : E) * θ) ∧
      (∀ z : E, z = 0 ↔ cA z = 0 ∧ cB z = 0) ∧
      (∀ a b : K₀, cA ((a : E) + (b : E) * θ) = a ∧ cB ((a : E) + (b : E) * θ) = b) ∧
      ∀ w : Ω → E,
        (∀ u ∈ M, (∑ j : Ω, cB (u j) * cA (w j)) = ∑ j : Ω, cA (u j) * cB (w j)) ↔
          w ∈ σ.galoisDual M := by
  intro K₀
  have hσ2 (x : E) : σ (σ x) = x := hσ.involutive x
  have hfix (a : K₀) : σ (a : E) = (a : E) := a.2
  obtain ⟨θ, hθ_notMem⟩ := RingHom.exists_notMem_eqLocusField hσ.ne_id
  have hθ_ne : σ θ ≠ θ := fun heq ↦ hθ_notMem heq
  let δ : E := θ - σ θ
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hθ_ne.symm
  have hσ_δ : σ δ = -δ := by
    dsimp [δ]; rw [map_sub, hσ2 θ]; ring
  have hcoordB_mem (z : E) : (z - σ z) * δ⁻¹ ∈ K₀ := by
    change σ ((z - σ z) * δ⁻¹) = (z - σ z) * δ⁻¹
    rw [map_mul, map_sub, hσ2 z, map_inv₀, hσ_δ, inv_neg]; ring
  let cB : E →ₗ[K₀] K₀ :=
    { toFun := fun z ↦ ⟨(z - σ z) * δ⁻¹, hcoordB_mem z⟩
      map_add' := fun x y ↦ by
        apply Subtype.ext
        change ((x + y - σ (x + y)) * δ⁻¹) = (x - σ x) * δ⁻¹ + (y - σ y) * δ⁻¹
        rw [map_add]; ring
      map_smul' := fun r x ↦ by
        ext; change (((r : E) * x - σ ((r : E) * x)) * δ⁻¹) = (r : E) * ((x - σ x) * δ⁻¹)
        rw [map_mul, hfix r]; ring }
  have hcoordA_mem (z : E) : z - (cB z : E) * θ ∈ K₀ := by
    change σ (z - (cB z : E) * θ) = z - (cB z : E) * θ
    rw [map_sub, map_mul, hfix (cB z)]
    have h1 : (cB z : E) * δ = z - σ z := inv_mul_cancel_right₀ hδ_ne (z - σ z)
    dsimp [δ] at h1; linear_combination h1
  let cA : E →ₗ[K₀] K₀ :=
    { toFun := fun z ↦ ⟨z - (cB z : E) * θ, hcoordA_mem z⟩
      map_add' := fun x y ↦ by
        apply Subtype.ext
        change x + y - (cB (x + y) : E) * θ = (x - (cB x : E) * θ) + (y - (cB y : E) * θ)
        rw [cB.map_add, AddMemClass.coe_add]; ring
      map_smul' := fun r x ↦ by
        apply Subtype.ext
        change (r : E) * x - (cB (r • x) : E) * θ = (r : E) * (x - (cB x : E) * θ)
        rw [cB.map_smul, smul_eq_mul, MulMemClass.coe_mul]; ring }
  have hz_decomp (z : E) : z = (cA z : E) + (cB z : E) * θ := by
    change z = (z - (cB z : E) * θ) + (cB z : E) * θ; ring
  have hz_zero_iff (z : E) : z = 0 ↔ cA z = 0 ∧ cB z = 0 := by
    refine ⟨fun h ↦ by subst h; exact ⟨map_zero cA, map_zero cB⟩, fun ⟨ha0, hb0⟩ ↦ ?_⟩
    rw [hz_decomp z, ha0, hb0]; simp
  have hab_inv (a b : K₀) : cA ((a : E) + (b : E) * θ) = a ∧ cB ((a : E) + (b : E) * θ) = b := by
    have hb_eq : cB ((a : E) + (b : E) * θ) = b := by
      ext
      change (((a : E) + (b : E) * θ - σ ((a : E) + (b : E) * θ)) * δ⁻¹) = (b : E)
      rw [map_add, map_mul, hfix a, hfix b]
      have h1 : (b : E) * δ * δ⁻¹ = (b : E) := mul_inv_cancel_right₀ hδ_ne (b : E)
      dsimp [δ] at h1; linear_combination h1
    refine ⟨?_, hb_eq⟩
    ext
    change (a : E) + (b : E) * θ - (cB ((a : E) + (b : E) * θ) : E) * θ = (a : E)
    rw [hb_eq]; ring
  have hsymp_id (z w : E) :
      σ z * w - z * σ w = -δ * (((cB z * cA w - cA z * cB w : K₀) : E)) := by
    have hσz : σ z = (cA z : E) + (cB z : E) * σ θ := by
      conv_lhs => rw [hz_decomp z]
      rw [map_add, map_mul, hfix (cA z), hfix (cB z)]
    have hσw : σ w = (cA w : E) + (cB w : E) * σ θ := by
      conv_lhs => rw [hz_decomp w]
      rw [map_add, map_mul, hfix (cA w), hfix (cB w)]
    calc σ z * w - z * σ w
        = ((cA z : E) + (cB z : E) * σ θ) * ((cA w : E) + (cB w : E) * θ) -
            ((cA z : E) + (cB z : E) * θ) * ((cA w : E) + (cB w : E) * σ θ) := by
          rw [← hσz, ← hσw, ← hz_decomp z, ← hz_decomp w]
      _ = -δ * (((cB z * cA w - cA z * cB w : K₀) : E)) := by
          simp only [Subfield.coe_sub, Subfield.coe_mul, δ]; ring
  refine ⟨θ, cA, cB, hz_decomp, hz_zero_iff, hab_inv, fun w ↦ ?_⟩
  rw [RingEquiv.mem_galoisDual]
  constructor
  · intro hsymp u hu
    let S : E := ∑ j : Ω, u j * σ (w j)
    have hS_fix : σ S = S := by
      have hdiff : σ S - S = ∑ j : Ω, (σ (u j) * w j - u j * σ (w j)) := by
        simp only [S, map_sum, map_mul, hσ2, Finset.sum_sub_distrib]
      have h0 : (∑ j : Ω, (cB (u j) * cA (w j) - cA (u j) * cB (w j))) = 0 := by
        rw [Finset.sum_sub_distrib, hsymp u hu, sub_self]
      have h0E : ∑ j : Ω, -δ * (((cB (u j) * cA (w j) - cA (u j) * cB (w j) : K₀) : E)) = 0 := by
        have hsumK : (∑ j : Ω, ((cB (u j) * cA (w j) - cA (u j) * cB (w j) : K₀) : E)) = 0 := by
          simpa only [map_sum, map_zero, Subfield.coe_subtype] using congrArg K₀.subtype h0
        rw [← Finset.mul_sum, hsumK, mul_zero]
      exact sub_eq_zero.mp (hdiff.trans ((Finset.sum_congr rfl fun _ _ ↦ hsymp_id _ _).trans h0E))
    have hθu : θ • u ∈ M := M.smul_mem θ hu
    have hθS_fix : σ (θ * S) = θ * S := by
      have hEq : (∑ j : Ω, (θ • u) j * σ (w j)) = θ * S := by
        simp only [S, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      have hdiff : σ (θ * S) - θ * S =
          ∑ j : Ω, (σ ((θ • u) j) * w j - (θ • u) j * σ (w j)) := by
        rw [← hEq]; simp only [map_sum, map_mul, hσ2, Finset.sum_sub_distrib]
      have h0 : (∑ j : Ω, (cB ((θ • u) j) * cA (w j) - cA ((θ • u) j) * cB (w j))) = 0 := by
        rw [Finset.sum_sub_distrib, hsymp (θ • u) hθu, sub_self]
      have h0E : ∑ j : Ω, -δ *
          (((cB ((θ • u) j) * cA (w j) - cA ((θ • u) j) * cB (w j) : K₀) : E)) = 0 := by
        have hsumK : (∑ j : Ω,
            (((cB ((θ • u) j) * cA (w j) - cA ((θ • u) j) * cB (w j) : K₀) : E))) = 0 := by
          simpa only [map_sum, map_zero, Subfield.coe_subtype] using congrArg K₀.subtype h0
        rw [← Finset.mul_sum, hsumK, mul_zero]
      exact sub_eq_zero.mp (hdiff.trans ((Finset.sum_congr rfl fun _ _ ↦ hsymp_id _ _).trans h0E))
    rw [map_mul, hS_fix] at hθS_fix
    have hδS : δ * S = 0 := by dsimp [δ]; linear_combination -hθS_fix
    exact (mul_eq_zero.mp hδS).resolve_left hδ_ne
  · intro hmem u hu
    have hS0 : (∑ j : Ω, u j * σ (w j)) = 0 := hmem u hu
    have hdiff0 : (∑ j : Ω, (σ (u j) * w j - u j * σ (w j))) = 0 := by
      rw [Finset.sum_sub_distrib, hS0, sub_zero]
      have hcon := congrArg σ hS0
      simpa only [map_sum, map_mul, hσ2, map_zero] using hcon
    have hsumE : -δ * (((∑ j : Ω, (cB (u j) * cA (w j) - cA (u j) * cB (w j)) : K₀) : E)) = 0 := by
      rw [← K₀.subtype_apply, map_sum K₀.subtype, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun _ _ ↦ (hsymp_id _ _).symm).trans hdiff0
    have h0K : (∑ j : Ω, (cB (u j) * cA (w j) - cA (u j) * cB (w j))) = 0 :=
      Subtype.ext ((mul_eq_zero.mp hsumE).resolve_left (neg_ne_zero.mpr hδ_ne))
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at h0K

private lemma exists_isotropic_stabilizer_rep {E K₀ Ω : Type*} [Field E] [Finite E]
    [Field K₀] [Fintype K₀] [DecidableEq K₀] [Algebra K₀ E]
    [Fintype Ω] [DecidableEq Ω]
    (M : Submodule E (Ω → E)) [DecidableEq M] (cA cB : E →ₗ[K₀] K₀)
    (hz_zero_iff : ∀ z : E, z = 0 ↔ cA z = 0 ∧ cB z = 0)
    (hsymp_M : ∀ u v : M,
      (∑ j : Ω, cB (u.1 j) * cA (v.1 j)) = ∑ j : Ω, cA (u.1 j) * cB (v.1 j)) :
    ∃ stabRep : M → Matrix (Ω → K₀) (Ω → K₀) ℂ,
      stabRep 0 = 1 ∧
      (∀ u v : M, stabRep u * stabRep v = stabRep (u + v)) ∧
      (∀ u : M, (stabRep u)ᴴ = stabRep (-u)) ∧
      (∀ u : M, ∃ η : ℂ, ‖η‖ = 1 ∧
        stabRep u = η • fieldWeylMat K₀ (fun j ↦ cA (u.1 j)) (fun j ↦ cB (u.1 j))) ∧
      (∀ u : M, (∑ x : Ω → K₀, stabRep u x x) =
        if u = 0 then (Fintype.card K₀ : ℂ) ^ Fintype.card Ω else 0) := by
  let _ : Fintype E := Fintype.ofFinite E
  let p := ringChar K₀
  have hp_prime : p.Prime := CharP.char_is_prime K₀ p
  let _ : Fact p.Prime := ⟨hp_prime⟩
  let _ : NeZero p := ⟨hp_prime.ne_zero⟩
  let _ : CharP K₀ p := ringChar.charP K₀
  have hcharE : CharP E p :=
    (RingHom.charP_iff_charP (algebraMap K₀ E) p).mp (ringChar.charP K₀)
  let _ : CharP E p := hcharE
  let zmodMod : Module (ZMod p) M := Module.compHom M (ZMod.castHom dvd_rfl E)
  let bM := @Module.finBasis (ZMod p) M _ _ zmodMod _ _
  let r := @Module.finrank (ZMod p) M _ _ zmodMod
  let vecA (u : M) : Ω → K₀ := fun j ↦ cA (u.1 j)
  let vecB (u : M) : Ω → K₀ := fun j ↦ cB (u.1 j)
  let ω_phase (s : Fin r) : ℂ :=
    AddChar.FiniteField.stdAddChar K₀
      ((p.choose 2 : K₀) * ∑ j : Ω, vecB (bM s) j * vecA (bM s) j)
  let ζ (s : Fin r) : ℂ := if p = 2 ∧ ω_phase s = -1 then Complex.I else 1
  have hζ_norm (s : Fin r) : ‖ζ s‖ = 1 := by
    dsimp only [ζ]; split_ifs <;> simp
  let U (s : Fin r) : Matrix (Ω → K₀) (Ω → K₀) ℂ :=
    ζ s • fieldWeylMat K₀ (vecA (bM s)) (vecB (bM s))
  have hU_comm (s t : Fin r) : Commute (U s) (U t) := by
    change U s * U t = U t * U s
    dsimp only [U]
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      fieldWeylMat_mul, fieldWeylMat_mul, smul_smul, smul_smul, smul_smul, smul_smul]
    have hdot : (∑ j : Ω, vecB (bM s) j * vecA (bM t) j) =
        ∑ j : Ω, vecB (bM t) j * vecA (bM s) j := by
      rw [hsymp_M (bM s) (bM t)]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hdot, add_comm (vecA (bM s)), add_comm (vecB (bM s))]
    congr 1; ring
  have hU_pow_p (s : Fin r) : U s ^ p = 1 := by
    dsimp only [U]
    rw [smul_pow, fieldWeylMat_pow]
    have hpA : p • vecA (bM s) = 0 := by ext j; simp [CharP.cast_eq_zero]
    have hpB : p • vecB (bM s) = 0 := by ext j; simp [CharP.cast_eq_zero]
    rw [hpA, hpB, fieldWeylMat_zero, smul_smul]
    have hscalar : ζ s ^ p * ω_phase s = 1 := by
      rcases hp_prime.eq_two_or_odd' with hp2 | hodd
      · have hsq : ω_phase s ^ 2 = 1 := by
          dsimp only [ω_phase]
          have h20 : ((2 : ℕ) : K₀) = 0 := by rw [← hp2, CharP.cast_eq_zero]
          rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, h20, zero_mul,
            AddChar.map_zero_eq_one]
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · have hnot : ¬ (p = 2 ∧ ω_phase s = -1) := by
            rintro ⟨_, heq⟩; rw [h1] at heq; norm_num at heq
          dsimp only [ζ]; rw [ite_eq_right hnot, one_pow, one_mul, h1]
        · dsimp only [ζ]; rw [ite_eq_left ⟨hp2, hm1⟩, hp2, Complex.I_sq, hm1]; ring
      · have hnot : ¬ (p = 2 ∧ ω_phase s = -1) := by
          rintro ⟨hp2, _⟩; exact Nat.not_odd_iff.mpr (by omega) hodd
        rcases hodd with ⟨m, hm⟩
        have hdiv : p ∣ p.choose 2 := ⟨m, by
          rw [Nat.choose_two_right, hm, Nat.add_sub_cancel]
          have hmul : (2 * m + 1) * (2 * m) = ((2 * m + 1) * m) * 2 := by ring
          rw [hmul, Nat.mul_div_cancel _ (by norm_num)]⟩
        have hchoose0 : (p.choose 2 : K₀) = 0 := (CharP.cast_eq_zero_iff K₀ p _).mpr hdiv
        dsimp only [ζ, ω_phase]
        rw [ite_eq_right hnot, one_pow, one_mul, hchoose0, zero_mul, AddChar.map_zero_eq_one]
    rw [hscalar, one_smul]
  have hU_pow_mod (s : Fin r) (m : ℕ) : U s ^ (m % p) = U s ^ m := by
    conv_rhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hU_pow_p s, one_pow, one_mul]
  let stabRep (u : M) : Matrix (Ω → K₀) (Ω → K₀) ℂ :=
    (List.ofFn fun s : Fin r ↦ U s ^ ((bM.repr u s).val)).prod
  have hstab_zero : stabRep 0 = 1 := by dsimp [stabRep]; simp
  have hstab_mul (u v : M) : stabRep u * stabRep v = stabRep (u + v) := by
    dsimp only [stabRep]
    rw [fin_list_prod_mul_of_commute r _ _ (fun i j ↦ (hU_comm i j).pow_pow _ _)]
    refine congrArg List.prod (congrArg List.ofFn (funext fun s ↦ ?_))
    rw [← pow_add, ← hU_pow_mod s, ← ZMod.val_add, map_add, Finsupp.add_apply]
  have hstab_scalar (u : M) :
      ∃ η : ℂ, ‖η‖ = 1 ∧ stabRep u = η • fieldWeylMat K₀ (vecA u) (vecB u) := by
    obtain ⟨η, hη_norm, hη_eq⟩ := fin_list_prod_weyl_scalar r ζ (fun s ↦ vecA (bM s))
      (fun s ↦ vecB (bM s)) (fun s ↦ (bM.repr u s).val) hζ_norm
    have hu_sum : (∑ s : Fin r, ((bM.repr u s).val) • bM s) = u := by
      refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (bM.sum_repr u)
      let z : ZMod p := bM.repr u s
      apply Subtype.ext
      change z.val • (bM s).1 = (ZMod.castHom dvd_rfl E z) • (bM s).1
      have hz : ZMod.castHom dvd_rfl E z = (z.val : E) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
      rw [hz, Nat.cast_smul_eq_nsmul]
    let evHom (j : Ω) : M →+ E :=
      { toFun := fun v ↦ v.1 j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hval (j : Ω) : (∑ s : Fin r, ((bM.repr u s).val) • (bM s).1 j) = u.1 j := by
      simpa only [map_sum, map_nsmul, evHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        using congrArg (evHom j) hu_sum
    have hA_eq : (∑ s : Fin r, ((bM.repr u s).val) • vecA (bM s)) = vecA u := by
      funext j; simp only [Finset.sum_apply, Pi.smul_apply, vecA, ← hval j, map_sum, map_nsmul]
    have hB_eq : (∑ s : Fin r, ((bM.repr u s).val) • vecB (bM s)) = vecB u := by
      funext j; simp only [Finset.sum_apply, Pi.smul_apply, vecB, ← hval j, map_sum, map_nsmul]
    exact ⟨η, hη_norm, hη_eq.trans (by rw [hA_eq, hB_eq])⟩
  have hstab_unitary (u : M) : stabRep u * (stabRep u)ᴴ = 1 := by
    obtain ⟨η, hη_norm, hη_eq⟩ := hstab_scalar u
    rw [hη_eq, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
      fieldWeylMat_mul_conjTranspose, smul_smul]
    have hη1 : η * star η = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη_norm, one_pow,
        Complex.ofReal_one]
    rw [hη1, one_smul]
  have hstab_conj (u : M) : (stabRep u)ᴴ = stabRep (-u) := by
    calc (stabRep u)ᴴ = (stabRep (-u) * stabRep u) * (stabRep u)ᴴ := by
          rw [hstab_mul, neg_add_cancel, hstab_zero, one_mul]
      _ = stabRep (-u) * (stabRep u * (stabRep u)ᴴ) := by rw [mul_assoc]
      _ = stabRep (-u) := by rw [hstab_unitary u, mul_one]
  refine ⟨stabRep, hstab_zero, hstab_mul, hstab_conj, hstab_scalar, fun u ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; rw [hstab_zero, ite_eq_left rfl]; simp
  · rw [ite_eq_right hu0]
    obtain ⟨η, _, hη_eq⟩ := hstab_scalar u
    have hnot_ab : ¬ (vecA u = 0 ∧ vecB u = 0) := by
      rintro ⟨ha0, hb0⟩
      apply hu0; apply Subtype.ext; ext j
      exact (hz_zero_iff (u.1 j)).mpr ⟨congrFun ha0 j, congrFun hb0 j⟩
    simp only [hη_eq, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      trace_fieldWeylMat, ite_eq_right hnot_ab, mul_zero]

private lemma exists_isotropic_stabilizer_projector {E ι : Type*} [Field E] [Finite E]
    [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Submodule E ((ι ⊕ Fin c) → E)) [DecidableEq M]
    (h2dim : 2 * Module.finrank E M ≤ Fintype.card ι + c)
    (K₀ : Type*) [Field K₀] [Fintype K₀] [DecidableEq K₀] [Algebra K₀ E]
    (hcardE : Nat.card E = (Nat.card K₀) ^ 2)
    (cA cB : E →ₗ[K₀] K₀)
    (stabRep : M → Matrix ((ι ⊕ Fin c) → K₀) ((ι ⊕ Fin c) → K₀) ℂ)
    (hstab_mul : ∀ u v : M, stabRep u * stabRep v = stabRep (u + v))
    (hstab_conj : ∀ u : M, (stabRep u)ᴴ = stabRep (-u))
    (hstab_scalar : ∀ u : M, ∃ η : ℂ, ‖η‖ = 1 ∧
      stabRep u = η • fieldWeylMat K₀ (fun j ↦ cA (u.1 j)) (fun j ↦ cB (u.1 j)))
    (hstab_trace : ∀ u : M, (∑ x : (ι ⊕ Fin c) → K₀, stabRep u x x) =
      if u = 0 then (Fintype.card K₀ : ℂ) ^ Fintype.card (ι ⊕ Fin c) else 0) :
    ∃ P_M : Matrix ((ι ⊕ Fin c) → K₀) ((ι ⊕ Fin c) → K₀) ℂ,
      P_M * P_M = P_M ∧ P_Mᴴ = P_M ∧
      Module.finrank ℂ (LinearMap.range (eaMatOp P_M)) =
        (Fintype.card K₀) ^ (Fintype.card ι + c - 2 * Module.finrank E M) ∧
      ∀ a₀ b₀ : (ι ⊕ Fin c) → K₀,
        ¬ (∀ u : M, ∑ j : ι ⊕ Fin c, cB (u.1 j) * a₀ j = ∑ j : ι ⊕ Fin c, cA (u.1 j) * b₀ j) →
          P_M * fieldWeylMat K₀ a₀ b₀ * P_M = 0 := by
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype M := Fintype.ofFinite M
  let Ω := ι ⊕ Fin c
  let vecA (u : M) : Ω → K₀ := fun j ↦ cA (u.1 j)
  let vecB (u : M) : Ω → K₀ := fun j ↦ cB (u.1 j)
  let P_M : Matrix (Ω → K₀) (Ω → K₀) ℂ := ((Fintype.card M : ℂ)⁻¹) • ∑ u : M, stabRep u
  have hcardM_ne : (Fintype.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hP_absorb (u₀ : M) : P_M * stabRep u₀ = P_M := by
    dsimp only [P_M]
    rw [smul_mul_assoc, Finset.sum_mul]; congr 1
    simp_rw [hstab_mul]
    exact Equiv.sum_comp (Equiv.addRight u₀) stabRep
  have hP_idem : P_M * P_M = P_M := by
    conv_lhs => arg 2; dsimp only [P_M]
    rw [mul_smul_comm, Finset.mul_sum]; simp_rw [hP_absorb]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcardM_ne, one_smul]
  have hP_herm : P_Mᴴ = P_M := by
    dsimp only [P_M]
    rw [Matrix.conjTranspose_smul, RCLike.star_def, map_inv₀, Complex.conj_natCast,
      Matrix.conjTranspose_sum]; congr 1
    simp_rw [hstab_conj]
    exact Equiv.sum_comp (Equiv.neg M) stabRep
  have hQ_dim : Module.finrank ℂ (LinearMap.range (eaMatOp P_M)) =
      (Fintype.card K₀) ^ (Fintype.card ι + c - 2 * Module.finrank E M) := by
    have htr_eq := finrank_range_eaMatOp_of_idempotent_hermitian hP_idem hP_herm
    have hP_tr : (∑ x : Ω → K₀, P_M x x) =
        ((Fintype.card K₀ : ℂ) ^ (Fintype.card ι + c)) * ((Fintype.card M : ℂ)⁻¹) := by
      change Matrix.trace P_M = _
      dsimp only [P_M]
      rw [Matrix.trace_smul, Matrix.trace_sum]
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_congr rfl fun u _ ↦ hstab_trace u]
      simp [Fintype.card_sum, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hM_card : Fintype.card M = (Fintype.card K₀) ^ (2 * Module.finrank E M) := by
      have h1 : Nat.card M = (Nat.card E) ^ Module.finrank E M :=
        Module.natCard_eq_pow_finrank (K := E) (V := M)
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h1, hcardE, ← pow_mul]
    have hsplit : Fintype.card ι + c =
        (Fintype.card ι + c - 2 * Module.finrank E M) + 2 * Module.finrank E M := by omega
    rw [hP_tr, hM_card, Nat.cast_pow, hsplit, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)), mul_one]
      at htr_eq
    exact_mod_cast htr_eq
  refine ⟨P_M, hP_idem, hP_herm, hQ_dim, fun a₀ b₀ hall ↦ ?_⟩
  have hcomm_u (u : M) :
      fieldWeylMat K₀ a₀ b₀ * stabRep u =
        AddChar.FiniteField.stdAddChar K₀
          (∑ j : Ω, (b₀ j * vecA u j - vecB u j * a₀ j)) •
          (stabRep u * fieldWeylMat K₀ a₀ b₀) := by
    obtain ⟨η, _, hη_eq⟩ := hstab_scalar u
    rw [hη_eq, mul_smul_comm, smul_mul_assoc, fieldWeylMat_mul, fieldWeylMat_mul,
      smul_smul, smul_smul, smul_smul, add_comm a₀, add_comm b₀]
    have hphase : AddChar.FiniteField.stdAddChar K₀ (∑ j : Ω, b₀ j * vecA u j) =
        AddChar.FiniteField.stdAddChar K₀ (∑ j : Ω, (b₀ j * vecA u j - vecB u j * a₀ j)) *
          AddChar.FiniteField.stdAddChar K₀ (∑ j : Ω, vecB u j * a₀ j) := by
      rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hphase]; congr 1; ring
  let χ : AddChar M ℂ :=
    { toFun := fun u ↦ AddChar.FiniteField.stdAddChar K₀
        (∑ j : Ω, (b₀ j * vecA u j - vecB u j * a₀ j))
      map_zero_eq_one' := by simp [vecA, vecB]
      map_add_eq_mul' := fun u v ↦ by
        rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [vecA, vecB, Submodule.coe_add, Pi.add_apply, map_add]; ring }
  have hprod_eq : P_M * fieldWeylMat K₀ a₀ b₀ * P_M =
      (((Fintype.card M : ℂ)⁻¹) * ∑ u : M, χ u) • (P_M * fieldWeylMat K₀ a₀ b₀) := by
    conv_lhs => arg 2; dsimp only [P_M]
    rw [mul_smul_comm, Finset.mul_sum]
    have hterm (u : M) : P_M * fieldWeylMat K₀ a₀ b₀ * stabRep u =
        χ u • (P_M * fieldWeylMat K₀ a₀ b₀) := by
      rw [mul_assoc, hcomm_u u, mul_smul_comm, ← mul_assoc, hP_absorb u]; rfl
    simp_rw [hterm]
    rw [← Finset.sum_smul, smul_smul]
  rw [hprod_eq]
  have hχ_ne : χ ≠ 1 := by
    intro h1; apply hall; intro u
    have h_u (c₀ : K₀) : AddChar.FiniteField.stdAddChar K₀
        (c₀ * ∑ j : Ω, (b₀ j * vecA u j - vecB u j * a₀ j)) = 1 := by
      let cu : M := ⟨algebraMap K₀ E c₀ • u.1, M.smul_mem (algebraMap K₀ E c₀) u.2⟩
      have hcu_eq (j : Ω) : cu.1 j = c₀ • u.1 j := (Algebra.smul_def c₀ (u.1 j)).symm
      have hcu_A (j : Ω) : vecA cu j = c₀ * vecA u j := by
        dsimp only [vecA]; rw [hcu_eq j, cA.map_smul, smul_eq_mul]
      have hcu_B (j : Ω) : vecB cu j = c₀ * vecB u j := by
        dsimp only [vecB]; rw [hcu_eq j, cB.map_smul, smul_eq_mul]
      have h1_cu : AddChar.FiniteField.stdAddChar K₀
          (∑ j : Ω, (b₀ j * vecA cu j - vecB cu j * a₀ j)) = 1 := by
        simpa [χ] using DFunLike.congr_fun h1 cu
      simp_rw [hcu_A, hcu_B] at h1_cu
      have hpull : (∑ j : Ω, (b₀ j * (c₀ * vecA u j) - c₀ * vecB u j * a₀ j)) =
          c₀ * ∑ j : Ω, (b₀ j * vecA u j - vecB u j * a₀ j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rwa [hpull] at h1_cu
    have hdiff0 : (∑ j : Ω, (b₀ j * vecA u j - vecB u j * a₀ j)) = 0 := by
      by_contra hnz
      have hprim := (AddChar.FiniteField.isPrimitive_stdAddChar K₀) hnz
      apply hprim; ext c₀; rw [AddChar.mulShift_apply, mul_comm]; exact h_u c₀
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff0
    exact hdiff0.symm.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [AddChar.sum_eq_zero_of_ne_one hχ_ne, mul_zero, zero_smul]

/-- **Hermitian Self-Orthogonal Stabilizer Construction on `EAQuditSpace`**: let `(E, σ)` be a
finite field with quadratic involution `σ : E ≃+* E` and fixed subfield
`K₀ = (σ : E →+* E).eqLocusField (RingHom.id E)`. Let `M : Submodule E ((ι ⊕ Fin c) → E)` be a
`σ`-Hermitian self-orthogonal linear code satisfying `2 * dim_E M ≤ |ι| + c`, and suppose every
nonzero channel vector `x : ι → E` with `Sum.elim x 0 ∈ σ.galoisDual M` has Hamming weight `≥ d`
(`1 ≤ d`). Then there exists an `[[|ι|, |ι| + c - 2 * dim_E M, d; c]]_{|K₀|}` EAQECC over `K₀`. -/
theorem exists_eaqecc_of_isGaloisSelfOrthogonal {E ι : Type*} [Field E] [Finite E]
    [DecidableEq E] [Fintype ι] [DecidableEq ι] {c d : ℕ} (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    {M : Submodule E ((ι ⊕ Fin c) → E)}
    (hM_iso : PaperLib.LinearCode.IsGaloisSelfOrthogonal σ M)
    (h2dim : 2 * Module.finrank E M ≤ Fintype.card ι + c)
    (hd : 1 ≤ d)
    (hdist : ∀ x : ι → E, x ≠ 0 → Sum.elim x 0 ∈ σ.galoisDual M → d ≤ hammingNorm x) :
    let K₀ := (σ : E →+* E).eqLocusField (RingHom.id E)
    let _ : Fintype K₀ := Fintype.ofFinite K₀
    ∃ Q_code : Submodule ℂ (EAQuditSpace K₀ ι c),
      IsEAQECC (Fintype.card ι) (Fintype.card ι + c - 2 * Module.finrank E M) d c Q_code := by
  let _ : Fintype E := Fintype.ofFinite E
  intro K₀ _
  let _ : DecidableEq K₀ := Classical.typeDecidableEq K₀
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.typeDecidableEq M
  let Ω := ι ⊕ Fin c
  obtain ⟨θ, cA, cB, _, hz_zero_iff, hab_inv, hdual_iff⟩ :=
    exists_quadratic_symplectic_coords hσ M
  have hsymp_M (u v : M) :
      (∑ j : Ω, cB (u.1 j) * cA (v.1 j)) = ∑ j : Ω, cA (u.1 j) * cB (v.1 j) :=
    (hdual_iff v.1).mpr ((PaperLib.LinearCode.isGaloisSelfOrthogonal_def σ M).mp hM_iso v.2) u.1 u.2
  obtain ⟨stabRep, _, hstab_mul, hstab_conj, hstab_scalar, hstab_trace⟩ :=
    exists_isotropic_stabilizer_rep M cA cB hz_zero_iff hsymp_M
  have hcardE : Nat.card E = (Nat.card K₀) ^ 2 :=
    FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := (σ : E →+* E))
  obtain ⟨P_M, hP_idem, hP_herm, hQ_dim, hP_kill⟩ :=
    exists_isotropic_stabilizer_projector M h2dim K₀ hcardE cA cB stabRep
      hstab_mul hstab_conj hstab_scalar hstab_trace
  let Q_code : Submodule ℂ (EAQuditSpace K₀ ι c) := LinearMap.range (eaMatOp P_M)
  refine ⟨Q_code, (isEAQECC_def _ _ _ _ _).mpr ⟨?_, rfl, hd, hQ_dim, ?_⟩⟩
  · rw [← Nat.card_eq_fintype_card]
    exact FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := (σ : E →+* E))
  rw [detectsChannelErrors_def]
  intro S hS E_op hE_op
  let T : Finset Ω := S.map ⟨(Sum.inl : ι → Ω), Sum.inl_injective⟩
  have hweyl_det (a₀ b₀ : Ω → K₀) (ha_supp : ∀ j, j ∉ T → a₀ j = 0)
      (hb_supp : ∀ j, j ∉ T → b₀ j = 0) :
      ∃ μ : ℂ, ∀ u ∈ Q_code, ∀ v ∈ Q_code,
        inner ℂ u (eaMatOp (fieldWeylMat K₀ a₀ b₀) v) = μ * inner ℂ u v := by
    by_cases hab0 : a₀ = 0 ∧ b₀ = 0
    · refine ⟨1, fun u _ v _ ↦ ?_⟩
      rw [hab0.1, hab0.2, fieldWeylMat_zero, one_mul]
      have hid : eaMatOp (1 : Matrix (Ω → K₀) (Ω → K₀) ℂ) = LinearMap.id := by
        apply Function.LeftInverse.injective eaMatOp_eaOpMat
        ext x y; rw [eaOpMat_eaMatOp, eaOpMat_apply]; simp [Matrix.one_apply]
      rw [hid, LinearMap.id_apply]
    · refine ⟨0, fun u hu v hv ↦ ?_⟩
      rw [zero_mul]
      have hu_fix : eaMatOp P_M u = u := by
        rcases hu with ⟨w, rfl⟩; rw [← LinearMap.comp_apply, ← eaMatOp_mul, hP_idem]
      have hv_fix : eaMatOp P_M v = v := by
        rcases hv with ⟨w, rfl⟩; rw [← LinearMap.comp_apply, ← eaMatOp_mul, hP_idem]
      let x_ch : ι → E := fun i ↦ (a₀ (Sum.inl i) : E) + (b₀ (Sum.inl i) : E) * θ
      have hx_ne : x_ch ≠ 0 := by
        intro hx0; apply hab0
        refine ⟨?_, ?_⟩
        · funext j; cases j with
          | inl i =>
            exact (hab_inv (a₀ (Sum.inl i)) (b₀ (Sum.inl i))).1.symm.trans
              ((hz_zero_iff (x_ch i)).mp (congrFun hx0 i)).1
          | inr r => exact ha_supp (Sum.inr r) (by simp [T])
        · funext j; cases j with
          | inl i =>
            exact (hab_inv (a₀ (Sum.inl i)) (b₀ (Sum.inl i))).2.symm.trans
              ((hz_zero_iff (x_ch i)).mp (congrFun hx0 i)).2
          | inr r => exact hb_supp (Sum.inr r) (by simp [T])
      have hx_wt : hammingNorm x_ch ≤ S.card := by
        refine Finset.card_le_card fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        by_contra hiS
        have hiT : (Sum.inl i : Ω) ∉ T := by simp [T, hiS]
        exact hi.2 (by simp [x_ch, ha_supp _ hiT, hb_supp _ hiT])
      have hw_not_dual : Sum.elim x_ch 0 ∉ σ.galoisDual M := fun hmem ↦ by
        have hd_le := hdist x_ch hx_ne hmem; omega
      have hnot_symp : ¬ (∀ u : M, ∑ j : Ω, cB (u.1 j) * a₀ j = ∑ j : Ω, cA (u.1 j) * b₀ j) := by
        intro hall; apply hw_not_dual; rw [← hdual_iff]; intro u hu
        have h1 := hall ⟨u, hu⟩
        have hw_cAB (j : Ω) :
            cA (Sum.elim x_ch 0 j) = a₀ j ∧ cB (Sum.elim x_ch 0 j) = b₀ j := by
          cases j with
          | inl i => exact hab_inv (a₀ (Sum.inl i)) (b₀ (Sum.inl i))
          | inr r =>
            have hr : Sum.inr r ∉ T := by simp [T]
            simp [ha_supp _ hr, hb_supp _ hr]
        simpa only [(hw_cAB _).1, (hw_cAB _).2] using h1
      have hPWP : P_M * fieldWeylMat K₀ a₀ b₀ * P_M = 0 := hP_kill a₀ b₀ hnot_symp
      have h0op : eaMatOp (0 : Matrix (Ω → K₀) (Ω → K₀) ℂ) v = 0 := by
        ext x; simp [eaMatOp_ofLp_apply]
      conv_lhs => rw [← hu_fix, ← hv_fix]
      rw [inner_eaMatOp_left P_M u, hP_herm, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← eaMatOp_mul, ← eaMatOp_mul, hPWP, h0op, inner_zero_right]
  have hunit_det (x₀ y₀ : T → K₀) :
      ∃ μ : ℂ, ∀ u ∈ Q_code, ∀ v ∈ Q_code,
        inner ℂ u (channelMatrixUnitOp (c := c) S x₀ y₀ v) = μ * inner ℂ u v := by
    let a_shift : Ω → K₀ := fun j ↦ if hj : j ∈ T then x₀ ⟨j, hj⟩ - y₀ ⟨j, hj⟩ else 0
    let liftT : (T → K₀) → (Ω → K₀) := fun b₀ j ↦ if hj : j ∈ T then b₀ ⟨j, hj⟩ else 0
    have ha_s : ∀ j, j ∉ T → a_shift j = 0 := fun j hj ↦ by simp [a_shift, hj]
    have hb_s (b₀ : T → K₀) : ∀ j, j ∉ T → liftT b₀ j = 0 := fun j hj ↦ by simp [liftT, hj]
    choose μ_b hμ_b using fun b₀ ↦ hweyl_det a_shift (liftT b₀) ha_s (hb_s b₀)
    refine ⟨((Fintype.card K₀ : ℂ) ^ T.card)⁻¹ *
      ∑ b₀ : T → K₀, AddChar.FiniteField.stdAddChar K₀ (-∑ j : T, b₀ j * y₀ j) * μ_b b₀,
      fun u hu v hv ↦ ?_⟩
    rw [channelMatrixUnitOp_eq_sum_fieldWeylMat K₀ S x₀ y₀]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum]
    rw [mul_assoc, Finset.sum_mul]
    apply congrArg (((Fintype.card K₀ : ℂ) ^ T.card)⁻¹ * ·)
    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    change AddChar.FiniteField.stdAddChar K₀ (-∑ j : T, b₀ j * y₀ j) *
        inner ℂ u (eaMatOp (fieldWeylMat K₀ a_shift (liftT b₀)) v) =
      (AddChar.FiniteField.stdAddChar K₀ (-∑ j : T, b₀ j * y₀ j) * μ_b b₀) * inner ℂ u v
    rw [hμ_b b₀ u hu v hv, ← mul_assoc]
  obtain ⟨coeff, rfl⟩ := eq_sum_channelMatrixUnitOp hE_op
  choose μ_xy hμ_xy using hunit_det
  refine ⟨∑ x₀ : T → K₀, ∑ y₀ : T → K₀, coeff x₀ y₀ * μ_xy x₀ y₀, fun u hu v hv ↦ ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ by
    rw [hμ_xy x₀ y₀ u hu v hv, ← mul_assoc]

end HermitianStabilizer

end EntanglementAssisted

end
