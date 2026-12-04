module

public import PaperLib.InformationTheory.IndexCoding.Pliable
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Linear Pliable and Very-Pliable Index Coding

This module develops the theory of additive and linear pliable / very-pliable (VP) index coding
and proves that linear VP index codes achieve no rate advantage over linear pliable index codes:

1. **Additive and linear VP-to-pliable equivalence**
   (`InformationTheory.isVPEncoding_addMonoidHom_iff_isPliableEncoding`,
   `InformationTheory.isVPEncoding_linearMap_iff_isPliableEncoding`,
   `InformationTheory.isVPEncoding_mulVec_iff_isPliableEncoding`):
   for every additive group homomorphism `(Fin m → α) →+ β` (in particular every linear map and
   every matrix multiplication map `x ↦ E *ᵥ x` over a ring), VP validity coincides with
   pliable validity by reducing arbitrary pairs `(x, y)` to the difference `x - y`.
2. **Constraint row-span and explicit linear pliable decoders**
   (`InformationTheory.receiverConstraintSpan`,
   `InformationTheory.euclideanDual_receiverConstraintSpan_iff`,
   `InformationTheory.exists_linear_decoder_tfae`,
   `InformationTheory.exists_linear_decoder_of_isVPEncoding_mulVec`):
   over any field `F`, receiver `H` recovers coordinate `i` from `E *ᵥ x` and `x|_H` if and only
   if `Pi.single i 1` lies in the span of the rows of `E` and `{Pi.single j 1 | j ∈ H}`, if and
   only if an explicit `F`-linear decoder recovers `x i`.
3. **Linear broadcast dimensions and rates over finite fields**
   (`InformationTheory.linearVPMinDim`, `InformationTheory.linearPliableMinDim`,
   `InformationTheory.linearVPMinDim_eq_linearPliableMinDim`,
   `InformationTheory.linearFieldVPMinDim`, `InformationTheory.linearFieldPliableMinDim`,
   `InformationTheory.linearFieldVPRate`, `InformationTheory.linearFieldPliableRate`,
   `InformationTheory.linearFieldVPOptRate`, `InformationTheory.linearFieldPliableOptRate`,
   `InformationTheory.linearFieldVPAsympRate`, `InformationTheory.linearFieldPliableAsympRate`):
   equivalence `α_q^linear = β_q^linear` for all prime powers `q`, `α_*^linear = β_*^linear`,
   `α_∞^linear = β_∞^linear`, comparisons against nonlinear VP/pliable rates, and exact
   computations on `singletonReceivers 2` and `singletonReceivers m` (`m ≥ 3`).

## Main declarations

- `InformationTheory.isVPEncoding_addMonoidHom_iff_isPliableEncoding`,
  `InformationTheory.isVPEncoding_linearMap_iff_isPliableEncoding`,
  `InformationTheory.isVPEncoding_mulVec_iff_isPliableEncoding`
- `InformationTheory.receiverConstraintSpan`, `InformationTheory.receiverConstraintSpan_def`,
  `InformationTheory.row_mem_receiverConstraintSpan`,
  `InformationTheory.single_mem_receiverConstraintSpan`,
  `InformationTheory.euclideanDual_receiverConstraintSpan_iff`,
  `InformationTheory.exists_linear_decoder_tfae`,
  `InformationTheory.exists_linear_decoder_of_isVPEncoding_mulVec`
- `InformationTheory.linearVPMinDim`, `InformationTheory.linearVPMinDim_def`,
  `InformationTheory.linearPliableMinDim`, `InformationTheory.linearPliableMinDim_def`,
  `InformationTheory.linearVPMinDim_eq_linearPliableMinDim`,
  `InformationTheory.linearVPMinDim_eq_of_ringEquiv`,
  `InformationTheory.linearVPMinDim_le_of_isProperReceiverSet`
- `InformationTheory.linearFieldVPMinDim`, `InformationTheory.linearFieldPliableMinDim`,
  `InformationTheory.linearFieldVPMinDim_eq_linearVPMinDim`,
  `InformationTheory.linearFieldVPRate`, `InformationTheory.linearFieldPliableRate`,
  `InformationTheory.linearFieldVPOptRate`, `InformationTheory.linearFieldPliableOptRate`,
  `InformationTheory.linearFieldVPAsympRate`, `InformationTheory.linearFieldPliableAsympRate`,
  `InformationTheory.linearFieldVPRate_eq_linearFieldPliableRate`,
  `InformationTheory.linearFieldVPOptRate_eq_linearFieldPliableOptRate`,
  `InformationTheory.linearFieldVPAsympRate_eq_linearFieldPliableAsympRate`,
  `InformationTheory.vpRate_le_linearFieldVPRate`,
  `InformationTheory.pliableRate_le_linearFieldPliableRate`,
  `InformationTheory.linearFieldVPRate_singletonReceivers_two`,
  `InformationTheory.linearFieldVPRate_singletonReceivers_eq`
-/

@[expose] public section

open Filter Finset Function Matrix
open scoped Topology

namespace InformationTheory

/-! ### 1. Additive and linear VP-to-pliable equivalence -/

section AdditiveAndLinearEquiv

/-- For any additive group homomorphism `enc : (Fin m → α) →+ β`, VP validity is equivalent to
pliable validity: every receiver `H ∈ U` can fix the target coordinate `idx (0, 0) ∉ H`. -/
theorem isVPEncoding_addMonoidHom_iff_isPliableEncoding {m : ℕ}
    {U : Finset (Finset (Fin m))} {α β : Type*} [AddGroup α] [AddGroup β]
    (enc : (Fin m → α) →+ β) :
    IsVPEncoding U enc ↔ IsPliableEncoding U enc := by
  refine ⟨fun h ↦ isPliableEncoding_iff_forall_eq_of_eq_sideInfo.mpr fun H hH ↦ ?_,
    IsPliableEncoding.isVPEncoding⟩
  obtain ⟨idx, dec, hidx, hdec⟩ := h H hH
  refine ⟨idx (0, 0), hidx 0 0, fun x y henc hside ↦ ?_⟩
  let z : Fin m → α := x - y
  have hz_enc : enc z = 0 := by simp [z, henc]
  have hz_side : (fun j : H ↦ z j.1) = 0 := by
    ext j
    simp [z, hside j.1 j.2]
  have hdz := hdec z
  have hd0 := hdec 0
  rw [hz_enc, hz_side] at hdz
  have h0_enc : enc 0 = 0 := map_zero enc
  have h0_side : (fun j : H ↦ (0 : Fin m → α) j.1) = 0 := rfl
  rw [h0_enc, h0_side, Pi.zero_apply] at hd0
  have hzi : z (idx (0, 0)) = 0 := hdz.symm.trans hd0
  exact sub_eq_zero.mp hzi

/-- For any `R`-linear map `enc : (Fin m → R) →ₗ[R] M` over a ring `R`, VP validity is
equivalent to pliable validity. -/
theorem isVPEncoding_linearMap_iff_isPliableEncoding {m : ℕ}
    {U : Finset (Finset (Fin m))} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (enc : (Fin m → R) →ₗ[R] M) :
    IsVPEncoding U enc ↔ IsPliableEncoding U enc :=
  isVPEncoding_addMonoidHom_iff_isPliableEncoding enc.toAddMonoidHom

/-- For any matrix `E : Matrix (Fin T) (Fin m) R` over a ring `R`, `x ↦ E *ᵥ x` is a VP
encoding if and only if it is a pliable encoding. -/
theorem isVPEncoding_mulVec_iff_isPliableEncoding {m T : ℕ}
    {U : Finset (Finset (Fin m))} {R : Type*} [Ring R] (E : Matrix (Fin T) (Fin m) R) :
    IsVPEncoding U (fun x : Fin m → R ↦ E *ᵥ x) ↔
      IsPliableEncoding U (fun x : Fin m → R ↦ E *ᵥ x) :=
  let f : (Fin m → R) →+ (Fin T → R) :=
    { toFun := fun x ↦ E *ᵥ x
      map_zero' := Matrix.mulVec_zero E
      map_add' := Matrix.mulVec_add E }
  isVPEncoding_addMonoidHom_iff_isPliableEncoding f

end AdditiveAndLinearEquiv

/-! ### 2. Constraint row-span and explicit linear decoders -/

section LinearDecoder

/-- The **constraint row-span** `receiverConstraintSpan E H ≤ Fin m → F` spanned by the rows of
the encoding matrix `E` together with the side-information indicator vectors `Pi.single j 1` for
`j ∈ H`. -/
def receiverConstraintSpan {m T : ℕ} {F : Type*} [Field F]
    (E : Matrix (Fin T) (Fin m) F) (H : Finset (Fin m)) : Submodule F (Fin m → F) :=
  Submodule.span F (Set.range E.row ∪ Set.range (fun j : H ↦ Pi.single j.1 (1 : F)))

/-- Definitional unfolding of `InformationTheory.receiverConstraintSpan`. -/
lemma receiverConstraintSpan_def {m T : ℕ} {F : Type*} [Field F]
    (E : Matrix (Fin T) (Fin m) F) (H : Finset (Fin m)) :
    receiverConstraintSpan E H =
      Submodule.span F (Set.range E.row ∪ Set.range (fun j : H ↦ Pi.single j.1 (1 : F))) := rfl

/-- Every row of `E` belongs to `receiverConstraintSpan E H`. -/
@[simp] theorem row_mem_receiverConstraintSpan {m T : ℕ} {F : Type*} [Field F]
    (E : Matrix (Fin T) (Fin m) F) (H : Finset (Fin m)) (r : Fin T) :
    E.row r ∈ receiverConstraintSpan E H :=
  Submodule.subset_span (Or.inl ⟨r, rfl⟩)

/-- Every side-information basis vector `Pi.single j 1` (`j ∈ H`) belongs to
`receiverConstraintSpan E H`. -/
@[simp] theorem single_mem_receiverConstraintSpan {m T : ℕ} {F : Type*} [Field F]
    (E : Matrix (Fin T) (Fin m) F) (H : Finset (Fin m)) {j : Fin m} (hj : j ∈ H) :
    Pi.single j (1 : F) ∈ receiverConstraintSpan E H :=
  Submodule.subset_span (Or.inr ⟨⟨j, hj⟩, rfl⟩)

/-- The Euclidean dual of `receiverConstraintSpan E H` consists precisely of the vectors `x`
with zero syndrome `E *ᵥ x = 0` and vanishing side information `∀ j ∈ H, x j = 0`. -/
theorem euclideanDual_receiverConstraintSpan_iff {m T : ℕ} {F : Type*} [Field F]
    (E : Matrix (Fin T) (Fin m) F) (H : Finset (Fin m)) (x : Fin m → F) :
    x ∈ Submodule.euclideanDual (receiverConstraintSpan E H) ↔
      E *ᵥ x = 0 ∧ ∀ j ∈ H, x j = 0 := by
  classical
  rw [receiverConstraintSpan_def, Submodule.mem_euclideanDual_span]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext r
      simpa [Matrix.mulVec_apply, dotProduct, Matrix.row_apply] using
        h (Or.inl ⟨r, rfl⟩)
    · intro j hj
      simpa using h (Or.inr ⟨⟨j, hj⟩, rfl⟩)
  · rintro ⟨hEx, hxH⟩ w (⟨r, rfl⟩ | ⟨j, rfl⟩)
    · have hr := congrFun hEx r
      simpa [Matrix.mulVec_apply, dotProduct, Matrix.row_apply] using hr
    · simpa using hxH j.1 j.2

private lemma mem_receiverConstraintSpan_iff_exists_linear_combination {m T : ℕ} {F : Type*}
    [Field F] (E : Matrix (Fin T) (Fin m) F) (H : Finset (Fin m)) (i : Fin m) :
    Pi.single i (1 : F) ∈ receiverConstraintSpan E H ↔
      ∃ (u : Fin T → F) (v : H → F),
        ∀ x : Fin m → F, u ⬝ᵥ (E *ᵥ x) + ∑ j : H, v j * x j.1 = x i := by
  classical
  rw [receiverConstraintSpan_def, Submodule.span_union, Submodule.mem_sup]
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hsum⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hw₁ hw₂
    obtain ⟨u, rfl⟩ := hw₁
    obtain ⟨v, rfl⟩ := hw₂
    refine ⟨u, v, fun x ↦ ?_⟩
    have hdot : (∑ r : Fin T, u r • E.row r +
        ∑ j : H, v j • Pi.single j.1 (1 : F)) ⬝ᵥ x = (Pi.single i (1 : F)) ⬝ᵥ x :=
      congrArg (· ⬝ᵥ x) hsum
    have hlhs : (∑ r : Fin T, u r • E.row r +
        ∑ j : H, v j • Pi.single j.1 (1 : F)) ⬝ᵥ x =
        u ⬝ᵥ (E *ᵥ x) + ∑ j : H, v j * x j.1 := by
      rw [add_dotProduct, sum_dotProduct, sum_dotProduct]
      congr 1
      · simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.mulVec_apply,
          Finset.mul_sum, mul_assoc]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [smul_dotProduct, smul_eq_mul]
    have hrhs : (Pi.single i (1 : F)) ⬝ᵥ x = x i := by simp
    exact hlhs.symm.trans (hdot.trans hrhs)
  · rintro ⟨u, v, hdec⟩
    refine ⟨∑ r : Fin T, u r • E.row r, ?_, ∑ j : H, v j • Pi.single j.1 (1 : F), ?_, ?_⟩
    · exact (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨u, rfl⟩
    · exact (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨v, rfl⟩
    · ext k
      have hk := hdec (Pi.single k 1)
      have hlhs : ((∑ r : Fin T, u r • E.row r) +
          ∑ j : H, v j • (Pi.single j.1 (1 : F) : Fin m → F)) k =
          u ⬝ᵥ (E *ᵥ Pi.single k 1) +
            ∑ j : H, v j * (Pi.single k (1 : F) : Fin m → F) j.1 := by
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
          dotProduct, Matrix.mulVec_apply]
        congr 1
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hk1 : (∑ l : Fin m, E r l * (Pi.single k (1 : F) : Fin m → F) l) = E r k := by
            simp [Pi.single_apply]
          rw [hk1]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Pi.single_apply, eq_comm]
      rw [hlhs, hk]
      by_cases hik : i = k
      · subst hik; simp
      · simp [Ne.symm hik]

/-- **Equivalence of solvability, row-span membership, and linear decoding (`List.TFAE`)**: for a
matrix `E` over a field `F`, receiver `H`, and target coordinate `i`, the existence of any decoder,
an explicit `F`-linear decoder, uniqueness of `x i` in the homogeneous system, and membership
`Pi.single i 1 ∈ receiverConstraintSpan E H` are all equivalent. -/
theorem exists_linear_decoder_tfae {m T : ℕ} {F : Type*} [Field F]
    (E : Matrix (Fin T) (Fin m) F) (H : Finset (Fin m)) (i : Fin m) :
    [ ∃ dec : (Fin T → F) × (H → F) → F,
        ∀ x : Fin m → F, dec (E *ᵥ x, fun j : H ↦ x j.1) = x i,
      ∃ (u : Fin T → F) (v : H → F),
        ∀ x : Fin m → F, u ⬝ᵥ (E *ᵥ x) + ∑ j : H, v j * x j.1 = x i,
      ∀ x : Fin m → F, E *ᵥ x = 0 → (∀ j ∈ H, x j = 0) → x i = 0,
      Pi.single i (1 : F) ∈ receiverConstraintSpan E H ].TFAE := by
  classical
  tfae_have 1 → 3 := by
    rintro ⟨dec, hdec⟩ x hEx hxH
    have hres : (fun j : H ↦ x j.1) = (fun _ : H ↦ 0) := by
      ext j
      exact hxH j.1 j.2
    have hx := hdec x
    have h0 := hdec 0
    rw [hEx, hres] at hx
    rw [Matrix.mulVec_zero, Pi.zero_apply] at h0
    exact hx.symm.trans h0
  tfae_have 3 → 4 := by
    intro huniq
    rw [← Submodule.euclideanDual_euclideanDual (receiverConstraintSpan E H),
      Submodule.mem_euclideanDual]
    intro x hx
    rw [euclideanDual_receiverConstraintSpan_iff] at hx
    have hxi : x i = 0 := huniq x hx.1 hx.2
    simpa [dotProduct, Pi.single_apply] using hxi
  tfae_have 4 → 2 :=
    (mem_receiverConstraintSpan_iff_exists_linear_combination E H i).mp
  tfae_have 2 → 1 := by
    rintro ⟨u, v, hdec⟩
    exact ⟨fun p ↦ u ⬝ᵥ p.1 + ∑ j : H, v j * p.2 j, hdec⟩
  tfae_finish

/-- Every linear VP encoding `x ↦ E *ᵥ x` over a field `F` admits, for each receiver `H ∈ U`, a
fixed target coordinate `i ∉ H` together with an `F`-linear decoder recovering `x i`. -/
theorem exists_linear_decoder_of_isVPEncoding_mulVec {m T : ℕ}
    {U : Finset (Finset (Fin m))} {F : Type*} [Field F] {E : Matrix (Fin T) (Fin m) F}
    (h : IsVPEncoding U (fun x : Fin m → F ↦ E *ᵥ x)) :
    ∀ H ∈ U, ∃ (i : Fin m) (u : Fin T → F) (v : H → F),
      i ∉ H ∧ ∀ x : Fin m → F, u ⬝ᵥ (E *ᵥ x) + ∑ j : H, v j * x j.1 = x i := by
  intro H hH
  obtain ⟨i, dec, hi, hdec⟩ := (isVPEncoding_mulVec_iff_isPliableEncoding E).mp h H hH
  have h12 : (∃ dec : (Fin T → F) × (H → F) → F,
        ∀ x : Fin m → F, dec (E *ᵥ x, fun j : H ↦ x j.1) = x i) ↔
      (∃ (u : Fin T → F) (v : H → F),
        ∀ x : Fin m → F, u ⬝ᵥ (E *ᵥ x) + ∑ j : H, v j * x j.1 = x i) :=
    (exists_linear_decoder_tfae E H i).out 1 2
  obtain ⟨u, v, huv⟩ := h12.mp ⟨dec, hdec⟩
  exact ⟨i, u, v, hi, huv⟩

end LinearDecoder

/-! ### 3. Linear broadcast dimensions and rates -/

section LinearDimensionsAndRates

/-- The minimum number of rows `T` of a linear VP encoding matrix `E : Matrix (Fin T) (Fin m) R`
for `U` over `R`. -/
noncomputable def linearVPMinDim {m : ℕ} (U : Finset (Finset (Fin m)))
    (R : Type*) [Semiring R] : ℕ :=
  sInf {T : ℕ | ∃ E : Matrix (Fin T) (Fin m) R, IsVPEncoding U (fun x ↦ E *ᵥ x)}

/-- Definitional unfolding of `InformationTheory.linearVPMinDim`. -/
lemma linearVPMinDim_def {m : ℕ} (U : Finset (Finset (Fin m))) (R : Type*) [Semiring R] :
    linearVPMinDim U R =
      sInf {T : ℕ | ∃ E : Matrix (Fin T) (Fin m) R, IsVPEncoding U (fun x ↦ E *ᵥ x)} := rfl

/-- The minimum number of rows `T` of a linear pliable encoding matrix
`E : Matrix (Fin T) (Fin m) R` for `U` over `R`. -/
noncomputable def linearPliableMinDim {m : ℕ} (U : Finset (Finset (Fin m)))
    (R : Type*) [Semiring R] : ℕ :=
  sInf {T : ℕ | ∃ E : Matrix (Fin T) (Fin m) R, IsPliableEncoding U (fun x ↦ E *ᵥ x)}

/-- Definitional unfolding of `InformationTheory.linearPliableMinDim`. -/
lemma linearPliableMinDim_def {m : ℕ} (U : Finset (Finset (Fin m))) (R : Type*) [Semiring R] :
    linearPliableMinDim U R =
      sInf {T : ℕ | ∃ E : Matrix (Fin T) (Fin m) R, IsPliableEncoding U (fun x ↦ E *ᵥ x)} := rfl

/-- Over any ring `R`, the minimum linear VP and pliable broadcast dimensions coincide:
`linearVPMinDim U R = linearPliableMinDim U R`. -/
theorem linearVPMinDim_eq_linearPliableMinDim {m : ℕ} (U : Finset (Finset (Fin m)))
    (R : Type*) [Ring R] :
    linearVPMinDim U R = linearPliableMinDim U R := by
  rw [linearVPMinDim_def, linearPliableMinDim_def]
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq, isVPEncoding_mulVec_iff_isPliableEncoding]

private lemma isVPEncoding_mulVec_map_ringEquiv {m T : ℕ} {U : Finset (Finset (Fin m))}
    {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂)
    (E : Matrix (Fin T) (Fin m) R₁) :
    IsVPEncoding U (fun y : Fin m → R₂ ↦ E.map e *ᵥ y) ↔
      IsVPEncoding U (fun x : Fin m → R₁ ↦ E *ᵥ x) := by
  let e₂ : (Fin T → R₁) ≃ (Fin T → R₂) :=
    { toFun := fun v r ↦ e (v r)
      invFun := fun w r ↦ e.symm (w r)
      left_inv := fun v ↦ funext fun r ↦ e.symm_apply_apply (v r)
      right_inv := fun w ↦ funext fun r ↦ e.apply_symm_apply (w r) }
  have heq : (fun y : Fin m → R₂ ↦ E.map e *ᵥ y) =
      (fun y : Fin m → R₂ ↦ e₂ ((fun x : Fin m → R₁ ↦ E *ᵥ x) (e.toEquiv.symm ∘ y))) := by
    ext y r
    have h1 : (E.map e *ᵥ y) r = ∑ i, e (E r i) * y i := by
      simp [Matrix.mulVec_apply, dotProduct]
    have h2 : e₂ ((fun x : Fin m → R₁ ↦ E *ᵥ x) (e.toEquiv.symm ∘ y)) r =
        e (∑ i, E r i * e.symm (y i)) := by
      simp [e₂, Matrix.mulVec_apply, dotProduct]
    rw [h1, h2, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, e.apply_symm_apply]
  rw [heq]
  exact isVPEncoding_comp_equiv e.toEquiv e₂

/-- Ring isomorphisms preserve `linearVPMinDim U R`. -/
theorem linearVPMinDim_eq_of_ringEquiv {m : ℕ} (U : Finset (Finset (Fin m)))
    {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) :
    linearVPMinDim U R₁ = linearVPMinDim U R₂ := by
  rw [linearVPMinDim_def, linearVPMinDim_def]
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨E, hE⟩ ↦ ⟨E.map e, (isVPEncoding_mulVec_map_ringEquiv e E).mpr hE⟩,
    fun ⟨E, hE⟩ ↦ ⟨E.map e.symm, (isVPEncoding_mulVec_map_ringEquiv e.symm E).mpr hE⟩⟩

/-- For any proper receiver set `U` and any semiring `R`, the identity matrix witnesses
`linearVPMinDim U R ≤ m` and `linearPliableMinDim U R ≤ m`. -/
theorem linearVPMinDim_le_of_isProperReceiverSet {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) (R : Type*) [Semiring R] :
    linearVPMinDim U R ≤ m := by
  rw [linearVPMinDim_def]
  exact Nat.sInf_le ⟨(1 : Matrix (Fin m) (Fin m) R),
    (funext Matrix.one_mulVec : (fun x : Fin m → R ↦ (1 : Matrix _ _ R) *ᵥ x) = id) ▸
      isVPEncoding_id hU R⟩

/-- The minimum number of rows `T` of a linear VP encoding over a finite field of size `q`. -/
noncomputable def linearFieldVPMinDim {m : ℕ} (U : Finset (Finset (Fin m))) (q : ℕ) : ℕ :=
  sInf {T : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧
    ∃ E : Matrix (Fin T) (Fin m) F, IsVPEncoding U (fun x ↦ E *ᵥ x)}

/-- Definitional unfolding of `InformationTheory.linearFieldVPMinDim`. -/
lemma linearFieldVPMinDim_def {m : ℕ} (U : Finset (Finset (Fin m))) (q : ℕ) :
    linearFieldVPMinDim U q =
      sInf {T : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧
        ∃ E : Matrix (Fin T) (Fin m) F, IsVPEncoding U (fun x ↦ E *ᵥ x)} := rfl

/-- The minimum number of rows `T` of a linear pliable encoding over a finite field of size `q`. -/
noncomputable def linearFieldPliableMinDim {m : ℕ} (U : Finset (Finset (Fin m))) (q : ℕ) : ℕ :=
  sInf {T : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧
    ∃ E : Matrix (Fin T) (Fin m) F, IsPliableEncoding U (fun x ↦ E *ᵥ x)}

/-- Definitional unfolding of `InformationTheory.linearFieldPliableMinDim`. -/
lemma linearFieldPliableMinDim_def {m : ℕ} (U : Finset (Finset (Fin m))) (q : ℕ) :
    linearFieldPliableMinDim U q =
      sInf {T : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧
        ∃ E : Matrix (Fin T) (Fin m) F, IsPliableEncoding U (fun x ↦ E *ᵥ x)} := rfl

private lemma exists_finiteField_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q := by
  rw [isPrimePow_def] at hq
  obtain ⟨p, n, hp, hn, hpn⟩ := hq
  let _ : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  refine ⟨GaloisField p n, inferInstance, inferInstance, ?_⟩
  rw [Fintype.card_eq_nat_card, GaloisField.card p n hn.ne', hpn]

/-- For any finite field `F` of cardinality `q`, `linearFieldVPMinDim U q = linearVPMinDim U F`. -/
theorem linearFieldVPMinDim_eq_linearVPMinDim {m : ℕ} (U : Finset (Finset (Fin m)))
    {F : Type*} [Field F] [Fintype F] :
    linearFieldVPMinDim U (Fintype.card F) = linearVPMinDim U F := by
  obtain ⟨K, _, _, hK⟩ := exists_finiteField_of_isPrimePow (FiniteField.isPrimePow_card F)
  have hFK : linearVPMinDim U F = linearVPMinDim U K :=
    linearVPMinDim_eq_of_ringEquiv U (FiniteField.ringEquivOfCardEq hK.symm)
  rw [hFK, linearFieldVPMinDim_def, linearVPMinDim_def]
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨K', _, _, hK', E, hE⟩
    have e := FiniteField.ringEquivOfCardEq (hK'.trans hK.symm)
    exact ⟨E.map e, (isVPEncoding_mulVec_map_ringEquiv e E).mpr hE⟩
  · rintro ⟨E, hE⟩
    exact ⟨K, inferInstance, inferInstance, hK, E, hE⟩

/-- For any finite field `F` of cardinality `q`,
`linearFieldPliableMinDim U q = linearPliableMinDim U F`. -/
theorem linearFieldPliableMinDim_eq_linearPliableMinDim {m : ℕ} (U : Finset (Finset (Fin m)))
    {F : Type*} [Field F] [Fintype F] :
    linearFieldPliableMinDim U (Fintype.card F) = linearPliableMinDim U F := by
  have h1 :
      linearFieldPliableMinDim U (Fintype.card F) = linearFieldVPMinDim U (Fintype.card F) := by
    rw [linearFieldPliableMinDim_def, linearFieldVPMinDim_def]
    congr 1
    ext T
    simp only [Set.mem_ofPred_eq, isVPEncoding_mulVec_iff_isPliableEncoding]
  rw [h1, linearFieldVPMinDim_eq_linearVPMinDim, linearVPMinDim_eq_linearPliableMinDim]

/-- The optimal linear VP rate `α_q^linear(U)` over `𝔽_q`. -/
noncomputable def linearFieldVPRate {m : ℕ} (U : Finset (Finset (Fin m))) (q : ℕ) : ℝ :=
  (linearFieldVPMinDim U q : ℝ)

/-- Definitional unfolding of `InformationTheory.linearFieldVPRate`. -/
lemma linearFieldVPRate_def {m : ℕ} (U : Finset (Finset (Fin m))) (q : ℕ) :
    linearFieldVPRate U q = (linearFieldVPMinDim U q : ℝ) := rfl

/-- The optimal linear pliable rate `β_q^linear(U)` over `𝔽_q`. -/
noncomputable def linearFieldPliableRate {m : ℕ} (U : Finset (Finset (Fin m))) (q : ℕ) : ℝ :=
  (linearFieldPliableMinDim U q : ℝ)

/-- Definitional unfolding of `InformationTheory.linearFieldPliableRate`. -/
lemma linearFieldPliableRate_def {m : ℕ} (U : Finset (Finset (Fin m))) (q : ℕ) :
    linearFieldPliableRate U q = (linearFieldPliableMinDim U q : ℝ) := rfl

/-- The infimal linear VP rate `α_*^linear(U)` over all prime-power finite fields `𝔽_q`. -/
noncomputable def linearFieldVPOptRate {m : ℕ} (U : Finset (Finset (Fin m))) : ℝ :=
  sInf (linearFieldVPRate U '' {q : ℕ | IsPrimePow q})

/-- Definitional unfolding of `InformationTheory.linearFieldVPOptRate`. -/
lemma linearFieldVPOptRate_def {m : ℕ} (U : Finset (Finset (Fin m))) :
    linearFieldVPOptRate U = sInf (linearFieldVPRate U '' {q : ℕ | IsPrimePow q}) := rfl

/-- The infimal linear pliable rate `β_*^linear(U)` over all prime-power finite fields `𝔽_q`. -/
noncomputable def linearFieldPliableOptRate {m : ℕ} (U : Finset (Finset (Fin m))) : ℝ :=
  sInf (linearFieldPliableRate U '' {q : ℕ | IsPrimePow q})

/-- Definitional unfolding of `InformationTheory.linearFieldPliableOptRate`. -/
lemma linearFieldPliableOptRate_def {m : ℕ} (U : Finset (Finset (Fin m))) :
    linearFieldPliableOptRate U = sInf (linearFieldPliableRate U '' {q : ℕ | IsPrimePow q}) := rfl

/-- The asymptotic linear VP rate `α_∞^linear(U) = liminf_{q → ∞, q prime power} α_q^linear(U)`.
-/
noncomputable def linearFieldVPAsympRate {m : ℕ} (U : Finset (Finset (Fin m))) : ℝ :=
  Filter.liminf (linearFieldVPRate U) (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q})

/-- Definitional unfolding of `InformationTheory.linearFieldVPAsympRate`. -/
lemma linearFieldVPAsympRate_def {m : ℕ} (U : Finset (Finset (Fin m))) :
    linearFieldVPAsympRate U =
      Filter.liminf (linearFieldVPRate U)
        (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q}) := rfl

/-- The asymptotic linear pliable rate
`β_∞^linear(U) = liminf_{q → ∞, q prime power} β_q^linear(U)`. -/
noncomputable def linearFieldPliableAsympRate {m : ℕ} (U : Finset (Finset (Fin m))) : ℝ :=
  Filter.liminf (linearFieldPliableRate U)
    (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q})

/-- Definitional unfolding of `InformationTheory.linearFieldPliableAsympRate`. -/
lemma linearFieldPliableAsympRate_def {m : ℕ} (U : Finset (Finset (Fin m))) :
    linearFieldPliableAsympRate U =
      Filter.liminf (linearFieldPliableRate U)
        (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q}) := rfl

/-- Logarithmic normalization identity: for `2 ≤ q`, a linear broadcast dimension `T` corresponds to
a broadcast rate `log (q ^ T) / log q = T`. -/
theorem linearFieldVPRate_eq_log_pow_div {m : ℕ} (U : Finset (Finset (Fin m)))
    {q : ℕ} (hq : 2 ≤ q) :
    Real.log ((q ^ linearFieldVPMinDim U q : ℕ) : ℝ) / Real.log (q : ℝ) =
      linearFieldVPRate U q := by
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [linearFieldVPRate_def, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ hlog_pos.ne']

/-- **Theorem (finite-field linear equivalence)**: `α_q^linear(U) = β_q^linear(U)` for all `q`. -/
theorem linearFieldVPRate_eq_linearFieldPliableRate {m : ℕ} (U : Finset (Finset (Fin m))) (q : ℕ) :
    linearFieldVPRate U q = linearFieldPliableRate U q := by
  rw [linearFieldVPRate_def, linearFieldPliableRate_def, linearFieldVPMinDim_def,
    linearFieldPliableMinDim_def]
  congr 3
  ext T
  simp only [isVPEncoding_mulVec_iff_isPliableEncoding]

/-- **Theorem (optimal linear equivalence)**: `α_*^linear(U) = β_*^linear(U)`. -/
theorem linearFieldVPOptRate_eq_linearFieldPliableOptRate {m : ℕ}
    (U : Finset (Finset (Fin m))) :
    linearFieldVPOptRate U = linearFieldPliableOptRate U := by
  rw [linearFieldVPOptRate_def, linearFieldPliableOptRate_def]
  congr 1
  ext y
  simp [linearFieldVPRate_eq_linearFieldPliableRate]

/-- **Theorem (asymptotic linear equivalence)**: `α_∞^linear(U) = β_∞^linear(U)`. -/
theorem linearFieldVPAsympRate_eq_linearFieldPliableAsympRate {m : ℕ}
    (U : Finset (Finset (Fin m))) :
    linearFieldVPAsympRate U = linearFieldPliableAsympRate U := by
  have heq : linearFieldVPRate U = linearFieldPliableRate U :=
    funext (linearFieldVPRate_eq_linearFieldPliableRate U)
  rw [linearFieldVPAsympRate_def, linearFieldPliableAsympRate_def, heq]

/-- Every linear VP code over `𝔽_q` induces a general VP code over `Fin q`, hence
`α_q(U) ≤ α_q^linear(U)`. -/
theorem vpRate_le_linearFieldVPRate {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) {q : ℕ} (hq : IsPrimePow q) :
    vpRate U q ≤ linearFieldVPRate U q := by
  obtain ⟨F, _, _, hFq⟩ := exists_finiteField_of_isPrimePow hq
  have h2q : 2 ≤ q := hq.two_le
  have hne : {T : ℕ | ∃ E : Matrix (Fin T) (Fin m) F, IsVPEncoding U (fun x ↦ E *ᵥ x)}.Nonempty :=
    ⟨m, 1, (funext Matrix.one_mulVec : (fun x : Fin m → F ↦ (1 : Matrix _ _ F) *ᵥ x) = id) ▸
      isVPEncoding_id hU F⟩
  have hmem := Nat.sInf_mem hne
  rw [← linearVPMinDim_def, ← linearFieldVPMinDim_eq_linearVPMinDim, hFq] at hmem
  obtain ⟨E, hE⟩ := hmem
  let e₁ : F ≃ Fin q := Fintype.equivFinOfCardEq hFq
  let e₂ : (Fin (linearFieldVPMinDim U q) → F) ≃ Fin (q ^ linearFieldVPMinDim U q) :=
    Fintype.equivFinOfCardEq (by simp [hFq])
  have henc : IsVPEncoding U (fun y : Fin m → Fin q ↦ e₂ (E *ᵥ (e₁.symm ∘ y))) :=
    (isVPEncoding_comp_equiv e₁ e₂).mpr hE
  have hmin : vpMinSize U q ≤ q ^ linearFieldVPMinDim U q :=
    (vpMinSize_le_iff_exists_encoding (by omega) hU (Fintype.card_fin _)).mpr ⟨_, henc⟩
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hvp_pos : (0 : ℝ) < (vpMinSize U q : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_vpMinSize (by omega) hU))
  calc vpRate U q
      = Real.log (vpMinSize U q : ℝ) / Real.log (q : ℝ) := vpRate_def U q
    _ ≤ Real.log ((q ^ linearFieldVPMinDim U q : ℕ) : ℝ) / Real.log (q : ℝ) :=
        div_le_div_of_nonneg_right (Real.log_le_log hvp_pos (by exact_mod_cast hmin)) hlog_pos.le
    _ = linearFieldVPRate U q := linearFieldVPRate_eq_log_pow_div U h2q

/-- Every linear pliable code over `𝔽_q` induces a general pliable code over `Fin q`, hence
`β_q(U) ≤ β_q^linear(U)`. -/
theorem pliableRate_le_linearFieldPliableRate {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) {q : ℕ} (hq : IsPrimePow q) :
    pliableRate U q ≤ linearFieldPliableRate U q := by
  obtain ⟨F, _, _, hFq⟩ := exists_finiteField_of_isPrimePow hq
  have h2q : 2 ≤ q := hq.two_le
  have hne :
      {T : ℕ | ∃ E : Matrix (Fin T) (Fin m) F, IsPliableEncoding U (fun x ↦ E *ᵥ x)}.Nonempty :=
    ⟨m, 1, (funext Matrix.one_mulVec : (fun x : Fin m → F ↦ (1 : Matrix _ _ F) *ᵥ x) = id) ▸
      isPliableEncoding_id hU F⟩
  have hmem := Nat.sInf_mem hne
  rw [← linearPliableMinDim_def, ← linearFieldPliableMinDim_eq_linearPliableMinDim, hFq] at hmem
  obtain ⟨E, hE⟩ := hmem
  let e₁ : F ≃ Fin q := Fintype.equivFinOfCardEq hFq
  let e₂ : (Fin (linearFieldPliableMinDim U q) → F) ≃ Fin (q ^ linearFieldPliableMinDim U q) :=
    Fintype.equivFinOfCardEq (by simp [hFq])
  have henc : IsPliableEncoding U (fun y : Fin m → Fin q ↦ e₂ (E *ᵥ (e₁.symm ∘ y))) :=
    (isPliableEncoding_comp_equiv e₁ e₂).mpr hE
  have hmin : pliableMinSize U q ≤ q ^ linearFieldPliableMinDim U q :=
    (pliableMinSize_le_iff_exists_encoding (by omega) hU (Fintype.card_fin _)).mpr ⟨_, henc⟩
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hpl_pos : (0 : ℝ) < (pliableMinSize U q : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_pliableMinSize (by omega) hU))
  calc pliableRate U q
      = Real.log (pliableMinSize U q : ℝ) / Real.log (q : ℝ) := pliableRate_def U q
    _ ≤ Real.log ((q ^ linearFieldPliableMinDim U q : ℕ) : ℝ) / Real.log (q : ℝ) :=
        div_le_div_of_nonneg_right (Real.log_le_log hpl_pos (by exact_mod_cast hmin)) hlog_pos.le
    _ = linearFieldPliableRate U q := by
        rw [linearFieldPliableRate_def, Nat.cast_pow, Real.log_pow,
          mul_div_cancel_right₀ _ hlog_pos.ne']

end LinearDimensionsAndRates

/-! ### 4. Concrete witnesses and singleton-receiver linear rates -/

section Witnesses

/-- Concrete witness: for `singletonReceivers 2` over `𝔽_2` (`ZMod 2`), the optimal linear VP
dimension is `1` and `linearFieldVPRate (singletonReceivers 2) 2 = 1`. -/
theorem linearFieldVPRate_singletonReceivers_two :
    linearFieldVPMinDim (singletonReceivers 2) 2 = 1 ∧
      linearFieldVPRate (singletonReceivers 2) 2 = 1 := by
  let hU : IsProperReceiverSet (singletonReceivers 2) :=
    isProperReceiverSet_singletonReceivers le_rfl
  let E : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  have henc : IsPliableEncoding (singletonReceivers 2) (fun x : Fin 2 → ZMod 2 ↦ E *ᵥ x) := by
    intro H hH
    obtain ⟨r, rfl⟩ := mem_singletonReceivers_iff.mp hH
    fin_cases r
    · refine ⟨1, fun p ↦ p.1 0 - p.2 ⟨0, Finset.mem_singleton_self 0⟩, by decide, fun x ↦ ?_⟩
      simp [E, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
    · refine ⟨0, fun p ↦ p.1 0 - p.2 ⟨1, Finset.mem_singleton_self 1⟩, by decide, fun x ↦ ?_⟩
      simp [E, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
  have hle : linearFieldVPMinDim (singletonReceivers 2) 2 ≤ 1 := by
    have hz : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    rw [← hz, linearFieldVPMinDim_eq_linearVPMinDim, linearVPMinDim_def]
    exact Nat.sInf_le ⟨E, henc.isVPEncoding⟩
  have hge : 1 ≤ linearFieldVPMinDim (singletonReceivers 2) 2 := by
    have hrate := vpRate_le_linearFieldVPRate hU Nat.prime_two.isPrimePow
    have hvp1 : vpRate (singletonReceivers 2) 2 = 1 :=
      vpMinSize_and_pliableMinSize_singletonReceivers_two.2.2.1
    rw [hvp1, linearFieldVPRate_def] at hrate
    exact_mod_cast hrate
  have hdim : linearFieldVPMinDim (singletonReceivers 2) 2 = 1 := by omega
  exact ⟨hdim, by simp [linearFieldVPRate_def, hdim]⟩

/-- For `3 ≤ m` and every prime power `q`, both linear VP and linear pliable rates of
`singletonReceivers m` equal `2`. -/
theorem linearFieldVPRate_singletonReceivers_eq {m q : ℕ} (hm : 3 ≤ m) (hq : IsPrimePow q) :
    linearFieldVPRate (singletonReceivers m) q = 2 ∧
      linearFieldPliableRate (singletonReceivers m) q = 2 := by
  have hU : IsProperReceiverSet (singletonReceivers m) :=
    isProperReceiverSet_singletonReceivers (by omega)
  obtain ⟨F, _, _, hFq⟩ := exists_finiteField_of_isPrimePow hq
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  let E : Matrix (Fin 2) (Fin m) F := Matrix.of fun r j ↦
    if r = 0 then (if j = i₀ then 1 else 0) else (if j = i₁ then 1 else 0)
  have henc : IsPliableEncoding (singletonReceivers m) (fun x : Fin m → F ↦ E *ᵥ x) := by
    intro H hH
    obtain ⟨r, rfl⟩ := mem_singletonReceivers_iff.mp hH
    by_cases hr : r = i₀
    · subst hr
      refine ⟨i₁, fun p ↦ p.1 1, by simpa using hi01.symm, fun x ↦ ?_⟩
      simp [E, Matrix.mulVec_apply, dotProduct]
    · refine ⟨i₀, fun p ↦ p.1 0, by simpa using fun h ↦ hr h.symm, fun x ↦ ?_⟩
      simp [E, Matrix.mulVec_apply, dotProduct]
  have hle : linearFieldPliableMinDim (singletonReceivers m) q ≤ 2 := by
    rw [← hFq, linearFieldPliableMinDim_eq_linearPliableMinDim, linearPliableMinDim_def]
    exact Nat.sInf_le ⟨E, henc⟩
  have hrate_le : linearFieldPliableRate (singletonReceivers m) q ≤ 2 := by
    rw [linearFieldPliableRate_def]
    exact_mod_cast hle
  have hrate_ge : 2 ≤ linearFieldPliableRate (singletonReceivers m) q := by
    calc (2 : ℝ) = pliableRate (singletonReceivers m) q :=
          (pliableRate_singletonReceivers_eq hm hq.two_le).symm
      _ ≤ linearFieldPliableRate (singletonReceivers m) q :=
          pliableRate_le_linearFieldPliableRate hU hq
  have hpl : linearFieldPliableRate (singletonReceivers m) q = 2 := by linarith
  exact ⟨(linearFieldVPRate_eq_linearFieldPliableRate (singletonReceivers m) q).trans hpl, hpl⟩

end Witnesses

end InformationTheory
