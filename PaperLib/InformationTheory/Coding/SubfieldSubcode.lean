module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Subfield Subcodes, Scalar Extensions, Frobenius Images, and Galois Descent

This module formalizes Schur (component-wise) products and squares of linear codes, subfield
subcodes, scalar extensions, Frobenius images over finite field extensions, Randriambololona's
commutation theorems between scalar extension and coding-theoretic operations, and Galois descent
for Frobenius-invariant linear codes.

## Main declarations

* `TauCeti.LinearCode.schurMul`, `TauCeti.LinearCode.schurSquare`,
  `TauCeti.LinearCode.finrank_schurSquare_le`: component-wise Schur product and square of linear
  codes with dimension upper bound `choose (finrank F C + 1) 2`.
* `TauCeti.LinearCode.embedCodeword`, `TauCeti.LinearCode.subfieldSubcode`,
  `TauCeti.LinearCode.extendScalars`, `TauCeti.LinearCode.frobeniusWordMap`,
  `TauCeti.LinearCode.frobeniusImage`: coordinatewise scalar embedding, subfield subcodes, scalar
  extension of linear codes, and Frobenius images over finite base fields.
* `TauCeti.LinearCode.isGeneratorMatrix_extendScalars`, `TauCeti.LinearCode.finrank_extendScalars`,
  `TauCeti.LinearCode.isParityCheckMatrix_extendScalars`,
  `TauCeti.LinearCode.extendScalars_euclideanDual`, `TauCeti.LinearCode.extendScalars_le_iff`,
  `TauCeti.LinearCode.extendScalars_injective`, `TauCeti.LinearCode.extendScalars_sup`,
  `TauCeti.LinearCode.extendScalars_inf`, `TauCeti.LinearCode.extendScalars_schurMul`:
  Randriambololona's commutation theorems for scalar extension of linear codes.
* `TauCeti.LinearCode.extendScalars_subfieldSubcode_eq_of_frobeniusImage_eq`: Galois descent
  identifying Frobenius-invariant codes over finite field extensions with scalar extensions of
  their subfield subcodes.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace TauCeti.LinearCode

open TauCeti

/-! ### Component-wise Schur product and square of linear codes -/

section SchurProduct

variable {F ι : Type*} [Field F]

/-- The **component-wise (Schur) product** `schurMul C D` of two linear codes `C, D ≤ ι → F`,
defined as the `F`-linear span of all coordinatewise products `c * d` with `c ∈ C` and `d ∈ D`. -/
def schurMul (C D : LinearCode F ι) : LinearCode F ι :=
  Submodule.span F {x : ι → F | ∃ c ∈ C, ∃ d ∈ D, x = c * d}

/-- Defining equation for `schurMul`. -/
theorem schurMul_def (C D : LinearCode F ι) :
    schurMul C D = Submodule.span F {x : ι → F | ∃ c ∈ C, ∃ d ∈ D, x = c * d} := (rfl)

/-- Every coordinatewise product `c * d` of codewords `c ∈ C` and `d ∈ D` belongs to
`schurMul C D`. -/
theorem mul_mem_schurMul {C D : LinearCode F ι} {c d : ι → F} (hc : c ∈ C) (hd : d ∈ D) :
    c * d ∈ schurMul C D :=
  Submodule.subset_span ⟨c, hc, d, hd, rfl⟩

/-- The Schur product of linear codes is commutative. -/
theorem schurMul_comm (C D : LinearCode F ι) : schurMul C D = schurMul D C := by
  simp only [schurMul_def]
  congr 1
  ext x
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, mul_comm a b⟩

/-- The Schur product is monotone in both code arguments. -/
theorem schurMul_mono {C C' D D' : LinearCode F ι} (hC : C ≤ C') (hD : D ≤ D') :
    schurMul C D ≤ schurMul C' D' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨c, hc, d, hd, rfl⟩
  exact ⟨c, hC hc, d, hD hd, rfl⟩

/-- Left distributivity of the Schur product over code sums. -/
theorem schurMul_sup_left (C₁ C₂ D : LinearCode F ι) :
    schurMul (C₁ ⊔ C₂) D = schurMul C₁ D ⊔ schurMul C₂ D := by
  refine le_antisymm ?_ (sup_le (schurMul_mono le_sup_left le_rfl)
    (schurMul_mono le_sup_right le_rfl))
  rw [schurMul_def, Submodule.span_le]
  rintro _ ⟨c, hc, d, hd, rfl⟩
  rcases Submodule.mem_sup.1 hc with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
  rw [add_mul]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (mul_mem_schurMul hc₁ hd))
    (Submodule.mem_sup_right (mul_mem_schurMul hc₂ hd))

/-- Right distributivity of the Schur product over code sums. -/
theorem schurMul_sup_right (C D₁ D₂ : LinearCode F ι) :
    schurMul C (D₁ ⊔ D₂) = schurMul C D₁ ⊔ schurMul C D₂ := by
  rw [schurMul_comm, schurMul_sup_left, schurMul_comm D₁ C, schurMul_comm D₂ C]

/-- The Schur product of two spanned submodules is the span of pairwise products of generators. -/
theorem schurMul_span (s t : Set (ι → F)) :
    schurMul (Submodule.span F s) (Submodule.span F t) =
      Submodule.span F {x : ι → F | ∃ a ∈ s, ∃ b ∈ t, x = a * b} := by
  refine le_antisymm ?_ (Submodule.span_mono ?_)
  · rw [schurMul_def, Submodule.span_le]
    rintro _ ⟨c, hc, d, hd, rfl⟩
    induction hc using Submodule.span_induction with
    | mem a ha =>
      induction hd using Submodule.span_induction with
      | mem b hb => exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, Submodule.subset_span ha, b, Submodule.subset_span hb, rfl⟩

/-- The **square code** `schurSquare C = schurMul C C` of a linear code `C`. -/
def schurSquare (C : LinearCode F ι) : LinearCode F ι :=
  schurMul C C

/-- Defining equation for `schurSquare`. -/
theorem schurSquare_def (C : LinearCode F ι) : schurSquare C = schurMul C C := (rfl)

/-- Every coordinatewise square `c * c` of a codeword `c ∈ C` belongs to `schurSquare C`. -/
theorem mul_self_mem_schurSquare {C : LinearCode F ι} {c : ι → F} (hc : c ∈ C) :
    c * c ∈ schurSquare C :=
  mul_mem_schurMul hc hc

/-- The square code operation is monotone. -/
theorem schurSquare_mono {C D : LinearCode F ι} (hCD : C ≤ D) :
    schurSquare C ≤ schurSquare D :=
  schurMul_mono hCD hCD

/-- If `v : Fin k → ι → F` spans `C`, then `schurSquare C` is spanned by the `k * (k + 1) / 2`
pairwise products `v p.1 * v p.2` with `p.1 ≤ p.2`. -/
theorem schurSquare_eq_span_upperTri {C : LinearCode F ι} {k : ℕ} {v : Fin k → ι → F}
    (hv : Submodule.span F (Set.range v) = C) :
    schurSquare C =
      Submodule.span F (Set.range fun p : {p : Fin k × Fin k // p.1 ≤ p.2} ↦
        v p.1.1 * v p.1.2) := by
  rw [← hv, schurSquare_def, schurMul_span]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    rcases le_total i j with hij | hji
    · exact ⟨⟨(i, j), hij⟩, rfl⟩
    · exact ⟨⟨(j, i), hji⟩, mul_comm (v j) (v i)⟩
  · rintro _ ⟨⟨⟨i, j⟩, _⟩, rfl⟩
    exact ⟨v i, ⟨i, rfl⟩, v j, ⟨j, rfl⟩, rfl⟩

/-- The dimension of the square of a `k`-dimensional linear code is at most `choose (k + 1) 2`. -/
theorem finrank_schurSquare_le [Finite ι] (C : LinearCode F ι) :
    Module.finrank F (schurSquare C) ≤ Nat.choose (Module.finrank F C + 1) 2 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let k := Module.finrank F C
  let b := Module.finBasis F C
  let v : Fin k → ι → F := fun i ↦ (b i : ι → F)
  have hv : Submodule.span F (Set.range v) = C := by
    have hrange : Set.range v = (C.subtype : C → ι → F) '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [hrange, Submodule.span_image C.subtype, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  rw [schurSquare_eq_span_upperTri hv]
  have hle := finrank_span_le_card (R := F)
    (Set.range fun p : {p : Fin k × Fin k // p.1 ≤ p.2} ↦ v p.1.1 * v p.1.2)
  refine hle.trans ?_
  have hcard : Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} = Nat.choose (k + 1) 2 := by
    have hbij : Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} =
        Finset.card (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≤ p.2) := by
      rw [Fintype.card_subtype]
    rw [hbij]
    clear hbij
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ, add_comm (Nat.choose (n + 1) 1) (Nat.choose (n + 1) 2),
        ← ih, Nat.choose_one_right]
      let e : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ≃
          {p : Fin n × Fin n // p.1 ≤ p.2} ⊕ Fin (n + 1) :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
            if hj : (j : ℕ) < n then
              Sum.inl ⟨⟨⟨i, lt_of_le_of_lt hij hj⟩, ⟨j, hj⟩⟩, hij⟩
            else
              Sum.inr i
          invFun := Sum.elim
            (fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨⟨i.castSucc, j.castSucc⟩, hij⟩)
            (fun i ↦ ⟨⟨i, Fin.last n⟩, Fin.le_last i⟩)
          left_inv := by
            rintro ⟨⟨i, j⟩, hij⟩
            by_cases hj : (j : ℕ) < n
            · simp [hj]
            · have hjlast : j = Fin.last n := by
                ext
                simp only [Fin.val_last]
                have hjlt : (j : ℕ) < n + 1 := j.isLt
                omega
              subst hjlast
              simp
          right_inv := by
            rintro (⟨⟨i, j⟩, hij⟩ | i)
            · simp [j.isLt]
            · simp }
      have h1 : Finset.card (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≤ p.2) =
          Fintype.card {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} :=
        (Fintype.card_subtype _).symm
      have h2 : Finset.card (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2) =
          Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} :=
        (Fintype.card_subtype _).symm
      rw [h1, h2, Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le _).trans (by rw [hcard])

end SchurProduct

/-! ### Subfield subcodes, scalar extensions, and Randriambololona's lemmas -/

section SubfieldAndExtension

variable (F E : Type*) {ι : Type*} [Field F] [Field E] [Algebra F E]

/-- Coordinatewise `F`-linear embedding `(ι → F) →ₗ[F] (ι → E)` induced by `algebraMap F E`. -/
def embedCodeword (ι : Type*) : (ι → F) →ₗ[F] (ι → E) :=
  (Algebra.linearMap F E).compLeft ι

/-- Defining equation for `embedCodeword`. -/
theorem embedCodeword_apply (x : ι → F) (i : ι) :
    embedCodeword F E ι x i = algebraMap F E (x i) := (rfl)

/-- Coordinatewise `embedCodeword` is injective. -/
theorem injective_embedCodeword : Function.Injective (embedCodeword F E ι) := by
  intro x y hxy
  ext i
  exact (algebraMap F E).injective (congrFun hxy i)

/-- Coordinatewise `embedCodeword` preserves pointwise multiplication. -/
theorem embedCodeword_mul (x y : ι → F) :
    embedCodeword F E ι (x * y) = embedCodeword F E ι x * embedCodeword F E ι y := by
  ext i
  simp [embedCodeword_apply]

/-- Coordinatewise `embedCodeword` preserves dot products when `ι` is finite. -/
theorem embedCodeword_dotProduct [Fintype ι] (x y : ι → F) :
    embedCodeword F E ι x ⬝ᵥ embedCodeword F E ι y = algebraMap F E (x ⬝ᵥ y) := by
  simp [dotProduct, embedCodeword_apply]

variable {E}

/-- The **subfield subcode** `subfieldSubcode F C ≤ ι → F` of a linear code `C ≤ ι → E`, consisting
of all words over `F` whose coordinatewise `algebraMap F E` image lies in `C`. -/
def subfieldSubcode (C : LinearCode E ι) : LinearCode F ι :=
  (C.restrictScalars F).comap (embedCodeword F E ι)

/-- Defining equation for `subfieldSubcode`. -/
theorem subfieldSubcode_def (C : LinearCode E ι) :
    subfieldSubcode F C = (C.restrictScalars F).comap (embedCodeword F E ι) := (rfl)

/-- Membership in `subfieldSubcode F C` means `embedCodeword F E ι x ∈ C`. -/
@[simp, grind =]
theorem mem_subfieldSubcode_iff {C : LinearCode E ι} {x : ι → F} :
    x ∈ subfieldSubcode F C ↔ embedCodeword F E ι x ∈ C :=
  Submodule.mem_comap

/-- Subfield subcodes respect code inclusion. -/
theorem subfieldSubcode_mono {C D : LinearCode E ι} (hCD : C ≤ D) :
    subfieldSubcode F C ≤ subfieldSubcode F D :=
  Submodule.comap_mono (Submodule.restrictScalars_mono F hCD)

/-- Subfield subcode distributes over code intersections. -/
theorem subfieldSubcode_inf (C D : LinearCode E ι) :
    subfieldSubcode F (C ⊓ D) = subfieldSubcode F C ⊓ subfieldSubcode F D := by
  ext x
  simp [mem_subfieldSubcode_iff]

variable {F} (E)

/-- The **scalar extension** `extendScalars E C ≤ ι → E` of a linear code `C ≤ ι → F`, defined
as the `E`-linear span of `embedCodeword F E ι '' C`. -/
def extendScalars (C : LinearCode F ι) : LinearCode E ι :=
  Submodule.span E (embedCodeword F E ι '' (C : Set (ι → F)))

/-- Defining equation for `extendScalars`. -/
theorem extendScalars_def (C : LinearCode F ι) :
    extendScalars E C = Submodule.span E (embedCodeword F E ι '' (C : Set (ι → F))) := (rfl)

/-- The embedded image of every codeword `c ∈ C` belongs to `extendScalars E C`. -/
theorem embedCodeword_mem_extendScalars {C : LinearCode F ι} {c : ι → F} (hc : c ∈ C) :
    embedCodeword F E ι c ∈ extendScalars E C :=
  Submodule.subset_span ⟨c, hc, rfl⟩

/-- Scalar extension of linear codes is monotone. -/
theorem extendScalars_mono {C D : LinearCode F ι} (hCD : C ≤ D) :
    extendScalars E C ≤ extendScalars E D :=
  Submodule.span_mono (Set.image_mono hCD)

/-- **Randriambololona (2015), Lemma 2.22(1)**: If `G` is a generator matrix for `C` over `F`, then
`G.map (algebraMap F E)` is a generator matrix for `extendScalars E C` over `E`. -/
theorem isGeneratorMatrix_extendScalars {ρ : Type*} [Fintype ρ]
    {C : LinearCode F ι} {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) :
    (extendScalars E C).IsGeneratorMatrix (G.map (algebraMap F E)) := by
  rw [isGeneratorMatrix_def] at hG ⊢
  rw [Matrix.generatedBy_eq_span_rows, extendScalars_def, ← hG, Matrix.generatedBy_eq_span_rows]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨r, rfl⟩
    refine Submodule.subset_span ⟨G.row r, Submodule.subset_span ⟨r, rfl⟩, ?_⟩
    ext i
    simp [embedCodeword_apply]
  · rintro _ ⟨c, hc, rfl⟩
    induction hc using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨r, rfl⟩
      refine Submodule.subset_span ⟨r, ?_⟩
      ext i
      simp [embedCodeword_apply]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have hsmul : embedCodeword F E ι (a • x) = algebraMap F E a • embedCodeword F E ι x := by
        ext i
        simp [embedCodeword_apply]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx

/-- Extending scalars preserves code dimension: `finrank E (extendScalars E C) = finrank F C`. -/
theorem finrank_extendScalars [Finite ι] (C : LinearCode F ι) :
    Module.finrank E (extendScalars E C) = Module.finrank F C := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
  have hG_ext := isGeneratorMatrix_extendScalars E hG
  have hli_ext : LinearIndependent E (G.map (algebraMap F E)).row :=
    (Matrix.linearIndependent_map_algebraMap_row_iff (R := F) (S := E)).2 hli
  rw [isGeneratorMatrix_def] at hG hG_ext
  rw [← hG_ext, Matrix.finrank_generatedBy, hli_ext.rank_matrix, Fintype.card_fin,
    ← hG, Matrix.finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]

/-- **Randriambololona (2015), Lemma 2.22(2)**: If `H` is a parity-check matrix for `C` over `F`,
then `H.map (algebraMap F E)` is a parity-check matrix for `extendScalars E C` over `E`. -/
theorem isParityCheckMatrix_extendScalars [Fintype ι] {ρ : Type*} [Finite ρ]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) :
    (extendScalars E C).IsParityCheckMatrix (H.map (algebraMap F E)) := by
  classical
  let _ : Fintype ρ := Fintype.ofFinite ρ
  rw [isParityCheckMatrix_def] at hH ⊢
  have hle : extendScalars E C ≤ (H.map (algebraMap F E)).checkedBy := by
    rw [extendScalars_def, Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    change embedCodeword F E ι c ∈ (H.map (algebraMap F E)).checkedBy
    rw [Matrix.mem_checkedBy_iff]
    ext r
    have hcr : (H *ᵥ c) r = 0 := by
      have hc' : c ∈ H.checkedBy := hH ▸ hc
      exact congrFun (Matrix.mem_checkedBy_iff.1 hc') r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, embedCodeword_apply, Pi.zero_apply]
      at hcr ⊢
    calc ∑ i : ι, algebraMap F E (H r i) * algebraMap F E (c i)
        = ∑ i : ι, algebraMap F E (H r i * c i) :=
          Finset.sum_congr rfl fun i _ ↦ (map_mul (algebraMap F E) (H r i) (c i)).symm
      _ = algebraMap F E (∑ i : ι, H r i * c i) :=
          (map_sum (algebraMap F E) (fun i : ι ↦ H r i * c i) Finset.univ).symm
      _ = 0 := by rw [hcr, map_zero]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_extendScalars, Matrix.finrank_checkedBy, ← hH, Matrix.finrank_checkedBy,
    Matrix.rank_map]

/-- **Randriambololona (2015), Lemma 2.23(1)**: Scalar extension commutes with Euclidean duality:
`extendScalars E C.euclideanDual = (extendScalars E C).euclideanDual`. -/
theorem extendScalars_euclideanDual [Fintype ι] (C : LinearCode F ι) :
    extendScalars E C.euclideanDual = (extendScalars E C).euclideanDual := by
  classical
  obtain ⟨G, hG, _⟩ := LinearCode.exists_isGeneratorMatrix C
  have hH : IsParityCheckMatrix C.euclideanDual G :=
    (LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual).1 hG
  have hG_ext := isGeneratorMatrix_extendScalars E hG
  have hH_ext := isParityCheckMatrix_extendScalars E hH
  rw [isGeneratorMatrix_def] at hG_ext
  rw [isParityCheckMatrix_def] at hH_ext
  rw [← hH_ext, Matrix.checkedBy_eq_euclideanDual_generatedBy, hG_ext]

/-- **Randriambololona (2015), Lemma 2.23(2)**: Scalar extension faithfully reflects code
inclusion: `extendScalars E C ≤ extendScalars E C' ↔ C ≤ C'`. -/
theorem extendScalars_le_iff [Finite ι] {C C' : LinearCode F ι} :
    extendScalars E C ≤ extendScalars E C' ↔ C ≤ C' := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun h c hc ↦ ?_, extendScalars_mono E⟩
  by_contra hc'
  have hdual_not : ¬ (C'.euclideanDual ≤ (Submodule.span F {c}).euclideanDual) := by
    intro hsub
    have hcc : c ∈ (Submodule.span F {c}).euclideanDual.euclideanDual := by
      rw [Submodule.euclideanDual_euclideanDual]
      exact Submodule.subset_span (Set.mem_singleton c)
    have hcc' := Submodule.euclideanDual_antitone hsub hcc
    rw [Submodule.euclideanDual_euclideanDual] at hcc'
    exact hc' hcc'
  rw [IsConcreteLE.not_le_iff_exists] at hdual_not
  obtain ⟨y, hyC', hyc⟩ := hdual_not
  rw [Submodule.mem_euclideanDual_span] at hyc
  push Not at hyc
  obtain ⟨w, rfl, hcy⟩ := hyc
  have hy_ext : embedCodeword F E ι y ∈ (extendScalars E C).euclideanDual := by
    have hy1 : embedCodeword F E ι y ∈ extendScalars E C'.euclideanDual :=
      embedCodeword_mem_extendScalars E hyC'
    rw [extendScalars_euclideanDual] at hy1
    exact Submodule.euclideanDual_antitone h hy1
  have hw_ext : embedCodeword F E ι w ∈ extendScalars E C :=
    embedCodeword_mem_extendScalars E hc
  have hdot : embedCodeword F E ι y ⬝ᵥ embedCodeword F E ι w = 0 := by
    rw [dotProduct_comm]
    exact Submodule.mem_euclideanDual.1 hy_ext _ hw_ext
  rw [embedCodeword_dotProduct, map_eq_zero] at hdot
  exact hcy (by simpa [dotProduct_comm] using hdot)

/-- Scalar extension of linear codes is injective. -/
theorem extendScalars_injective [Finite ι] :
    Function.Injective (extendScalars E (F := F) (ι := ι)) :=
  fun _ _ h ↦ le_antisymm ((extendScalars_le_iff E).1 h.le) ((extendScalars_le_iff E).1 h.ge)

/-- **Randriambololona (2015), Lemma 2.23(3)**: Scalar extension commutes with code sums:
`extendScalars E (C ⊔ C') = extendScalars E C ⊔ extendScalars E C'`. -/
theorem extendScalars_sup (C C' : LinearCode F ι) :
    extendScalars E (C ⊔ C') = extendScalars E C ⊔ extendScalars E C' := by
  refine le_antisymm ?_ (sup_le (extendScalars_mono E le_sup_left)
    (extendScalars_mono E le_sup_right))
  rw [extendScalars_def, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rcases Submodule.mem_sup.1 hx with ⟨c, hc, c', hc', rfl⟩
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (embedCodeword_mem_extendScalars E hc))
    (Submodule.mem_sup_right (embedCodeword_mem_extendScalars E hc'))

/-- **Randriambololona (2015), Lemma 2.23(4)**: Scalar extension commutes with code
intersections: `extendScalars E (C ⊓ C') = extendScalars E C ⊓ extendScalars E C'`. -/
theorem extendScalars_inf [Finite ι] (C C' : LinearCode F ι) :
    extendScalars E (C ⊓ C') = extendScalars E C ⊓ extendScalars E C' := by
  let _ : Fintype ι := Fintype.ofFinite ι
  apply Submodule.euclideanDual_injective
  rw [← extendScalars_euclideanDual, Submodule.euclideanDual_inf, extendScalars_sup,
    extendScalars_euclideanDual, extendScalars_euclideanDual, ← Submodule.euclideanDual_inf]

/-- **Randriambololona (2015), Lemma 2.23(5)**: Scalar extension commutes with the Schur
product: `extendScalars E (schurMul C C') = schurMul (extendScalars E C) (extendScalars E C')`. -/
theorem extendScalars_schurMul (C C' : LinearCode F ι) :
    extendScalars E (schurMul C C') = schurMul (extendScalars E C) (extendScalars E C') := by
  refine le_antisymm ?_ ?_
  · rw [extendScalars_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [schurMul_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨c, hc, c', hc', rfl⟩
      rw [embedCodeword_mul]
      exact mul_mem_schurMul (embedCodeword_mem_extendScalars E hc)
        (embedCodeword_mem_extendScalars E hc')
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have hsmul : embedCodeword F E ι (r • a) = algebraMap F E r • embedCodeword F E ι a := by
        ext i
        simp [embedCodeword_apply]
      rw [hsmul]
      exact Submodule.smul_mem _ _ ha
  · rw [extendScalars_def, extendScalars_def, schurMul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨c', hc', rfl⟩, rfl⟩
    rw [← embedCodeword_mul]
    exact embedCodeword_mem_extendScalars E (mul_mem_schurMul hc hc')

/-- Scalar extension commutes with squaring codes:
`extendScalars E (schurSquare C) = schurSquare (extendScalars E C)`. -/
theorem extendScalars_schurSquare (C : LinearCode F ι) :
    extendScalars E (schurSquare C) = schurSquare (extendScalars E C) :=
  extendScalars_schurMul E C C

end SubfieldAndExtension

/-! ### Frobenius images and Galois descent over finite fields -/

section FrobeniusAndDescent

/-- Coordinatewise `q`-th power map on words `ι → E`. -/
def frobeniusWordMap (q : ℕ) (E ι : Type*) [Monoid E] : (ι → E) → (ι → E) :=
  fun c i ↦ c i ^ q

/-- Evaluation formula for `frobeniusWordMap`. -/
@[simp, grind =]
theorem frobeniusWordMap_apply (q : ℕ) {E ι : Type*} [Monoid E] (c : ι → E) (i : ι) :
    frobeniusWordMap q E ι c i = c i ^ q := (rfl)

/-- The `j`-th **`F`-Frobenius image** `frobeniusImage F j C` of a linear code `C ≤ ι → E`,
defined as the `E`-linear span of `{(c₁^{q^j}, …, cₙ^{q^j}) | c ∈ C}` where `q = Fintype.card F`. -/
def frobeniusImage (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (j : ℕ) (C : LinearCode E ι) : LinearCode E ι :=
  Submodule.span E (frobeniusWordMap (Fintype.card F ^ j) E ι '' (C : Set (ι → E)))

/-- Defining equation for `frobeniusImage`. -/
theorem frobeniusImage_def (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (j : ℕ) (C : LinearCode E ι) :
    frobeniusImage F j C =
      Submodule.span E (frobeniusWordMap (Fintype.card F ^ j) E ι '' (C : Set (ι → E))) := (rfl)

private def qFrobRingHom (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E] (j : ℕ) :
    E →+* E :=
  ((FiniteField.frobeniusAlgHom F E) ^ j).toRingHom

private theorem qFrobRingHom_apply (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (j : ℕ) (x : E) :
    qFrobRingHom F E j x = x ^ Fintype.card F ^ j := by
  change (FiniteField.frobeniusAlgHom F E ^ j) x = x ^ Fintype.card F ^ j
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

private theorem qFrobRingHom_bijective (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (j : ℕ) :
    Function.Bijective (qFrobRingHom F E j) :=
  (Finite.injective_iff_bijective).1 (qFrobRingHom F E j).injective

/-- For a finite field extension `E / F`, a word `y : ι → E` belongs to `frobeniusImage F j C` if
and only if `y = frobeniusWordMap (Fintype.card F ^ j) E ι c` for some `c ∈ C`. -/
@[simp, grind =]
theorem mem_frobeniusImage_iff (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E]
    [Finite E] [Algebra F E] {j : ℕ} {C : LinearCode E ι} {y : ι → E} :
    y ∈ frobeniusImage F j C ↔ ∃ c ∈ C, frobeniusWordMap (Fintype.card F ^ j) E ι c = y := by
  refine ⟨fun hy ↦ ?_, fun ⟨c, hc, hcy⟩ ↦ Submodule.subset_span ⟨c, hc, hcy⟩⟩
  rw [frobeniusImage_def] at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact hz
  | zero =>
    refine ⟨0, C.zero_mem, ?_⟩
    ext i
    simp [← qFrobRingHom_apply F E j]
  | add a b _ _ ha hb =>
    rcases ha with ⟨ca, hca, rfl⟩
    rcases hb with ⟨cb, hcb, rfl⟩
    refine ⟨ca + cb, C.add_mem hca hcb, ?_⟩
    ext i
    simp [← qFrobRingHom_apply F E j]
  | smul r a _ ha =>
    rcases ha with ⟨ca, hca, rfl⟩
    obtain ⟨s, rfl⟩ := (qFrobRingHom_bijective F E j).2 r
    refine ⟨s • ca, C.smul_mem s hca, ?_⟩
    ext i
    simp [← qFrobRingHom_apply F E j]

/-- Taking the `0`-th Frobenius image returns the code unchanged. -/
@[simp]
theorem frobeniusImage_zero (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] [Finite E]
    [Algebra F E] (C : LinearCode E ι) :
    frobeniusImage F 0 C = C := by
  ext y
  rw [mem_frobeniusImage_iff]
  have h1 : ∀ c : ι → E, frobeniusWordMap 1 E ι c = c := fun c ↦ by
    ext i
    simp
  simp [h1]

/-- Iterated Frobenius images compose additively:
`frobeniusImage F j (frobeniusImage F k C) = frobeniusImage F (j + k) C`. -/
theorem frobeniusImage_add (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] [Finite E]
    [Algebra F E] (j k : ℕ) (C : LinearCode E ι) :
    frobeniusImage F j (frobeniusImage F k C) = frobeniusImage F (j + k) C := by
  ext y
  simp only [mem_frobeniusImage_iff]
  constructor
  · rintro ⟨d, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨c, hc, ?_⟩
    ext i
    simp only [frobeniusWordMap_apply]
    rw [← pow_mul, pow_add, mul_comm (Fintype.card F ^ j)]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨frobeniusWordMap (Fintype.card F ^ k) E ι c, ⟨c, hc, rfl⟩, ?_⟩
    ext i
    simp only [frobeniusWordMap_apply]
    rw [← pow_mul, pow_add, mul_comm (Fintype.card F ^ j)]

/-- Frobenius image distributes over code sums. -/
theorem frobeniusImage_sup (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] [Finite E]
    [Algebra F E] (j : ℕ) (C D : LinearCode E ι) :
    frobeniusImage F j (C ⊔ D) = frobeniusImage F j C ⊔ frobeniusImage F j D := by
  ext y
  simp only [mem_frobeniusImage_iff, Submodule.mem_sup]
  constructor
  · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, rfl⟩
    refine ⟨frobeniusWordMap (Fintype.card F ^ j) E ι c₁, ⟨c₁, hc₁, rfl⟩,
      frobeniusWordMap (Fintype.card F ^ j) E ι c₂, ⟨c₂, hc₂, rfl⟩, ?_⟩
    ext i
    simp [← qFrobRingHom_apply F E j]
  · rintro ⟨y₁, ⟨c₁, hc₁, rfl⟩, y₂, ⟨c₂, hc₂, rfl⟩, rfl⟩
    refine ⟨c₁ + c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_⟩
    ext i
    simp [← qFrobRingHom_apply F E j]

/-- Frobenius image distributes over code intersections. -/
theorem frobeniusImage_inf (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] [Finite E]
    [Algebra F E] (j : ℕ) (C D : LinearCode E ι) :
    frobeniusImage F j (C ⊓ D) = frobeniusImage F j C ⊓ frobeniusImage F j D := by
  ext y
  simp only [Submodule.mem_inf, mem_frobeniusImage_iff]
  constructor
  · rintro ⟨c, ⟨hcC, hcD⟩, rfl⟩
    exact ⟨⟨c, hcC, rfl⟩, ⟨c, hcD, rfl⟩⟩
  · rintro ⟨⟨c₁, hc₁, hy₁⟩, ⟨c₂, hc₂, hy₂⟩⟩
    have hcc : c₁ = c₂ := by
      ext i
      exact (qFrobRingHom F E j).injective
        (by simpa [qFrobRingHom_apply] using congrFun (hy₁.trans hy₂.symm) i)
    subst hcc
    exact ⟨c₁, ⟨hc₁, hc₂⟩, hy₁⟩

/-- Frobenius image commutes with Euclidean duality:
`(frobeniusImage F j C).euclideanDual = frobeniusImage F j C.euclideanDual`. -/
theorem euclideanDual_frobeniusImage (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E]
    [Finite E] [Algebra F E] [Fintype ι] (j : ℕ) (C : LinearCode E ι) :
    (frobeniusImage F j C).euclideanDual = frobeniusImage F j C.euclideanDual := by
  ext y
  rw [Submodule.mem_euclideanDual, mem_frobeniusImage_iff]
  obtain ⟨z, rfl⟩ : ∃ z, frobeniusWordMap (Fintype.card F ^ j) E ι z = y := by
    refine ⟨fun i ↦ (qFrobRingHom_bijective F E j).2 (y i) |>.choose, funext fun i ↦ ?_⟩
    simpa [← qFrobRingHom_apply F E j] using ((qFrobRingHom_bijective F E j).2 (y i)).choose_spec
  constructor
  · intro hy
    refine ⟨z, Submodule.mem_euclideanDual.2 fun c hc ↦ ?_, rfl⟩
    have hdot : frobeniusWordMap (Fintype.card F ^ j) E ι c ⬝ᵥ
        frobeniusWordMap (Fintype.card F ^ j) E ι z = 0 :=
      hy _ (Submodule.subset_span ⟨c, hc, rfl⟩)
    have hpow : (qFrobRingHom F E j) (c ⬝ᵥ z) = 0 := by
      simpa only [dotProduct, frobeniusWordMap_apply, ← qFrobRingHom_apply F E j, ← map_mul,
        ← map_sum] using hdot
    exact (map_eq_zero (qFrobRingHom F E j)).1 hpow
  · rintro ⟨w, hw, hwz⟩ x hx
    rw [mem_frobeniusImage_iff] at hx
    rcases hx with ⟨c, hc, rfl⟩
    have hcz : c ⬝ᵥ z = 0 := by
      have hzw : z = w := by
        ext i
        exact (qFrobRingHom F E j).injective
          (by simpa [qFrobRingHom_apply] using (congrFun hwz i).symm)
      exact Submodule.mem_euclideanDual.1 (hzw ▸ hw) c hc
    have hpow : (qFrobRingHom F E j) (c ⬝ᵥ z) = 0 := by rw [hcz, map_zero]
    simpa only [dotProduct, frobeniusWordMap_apply, ← qFrobRingHom_apply F E j, ← map_mul,
      ← map_sum] using hpow

/-- Frobenius image of a Generalized Reed–Solomon code transforms both the support `x` and the
multiplier `y` by the `q^j`-th power map. -/
theorem frobeniusImage_grsCode (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E]
    [Finite E] [Algebra F E] (j k : ℕ) (x : ι → E) (y : ι → Eˣ) :
    frobeniusImage F j (grsCode x y k) =
      grsCode (fun i ↦ x i ^ Fintype.card F ^ j) (fun i ↦ y i ^ Fintype.card F ^ j) k := by
  let φ := qFrobRingHom F E j
  let φEquiv : E ≃+* E := RingEquiv.ofBijective φ (qFrobRingHom_bijective F E j)
  ext w
  rw [mem_frobeniusImage_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨f, hf, hfx⟩ := mem_grsCode.1 hc
    rw [mem_grsCode]
    refine ⟨f.map φ, ?_, fun i ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT] at hf ⊢
      exact (Polynomial.degree_map_le).trans_lt hf
    · simp only [Units.val_pow_eq_pow_val, frobeniusWordMap_apply, ← hfx i,
        ← qFrobRingHom_apply F E j, φ, Polynomial.eval_map, Polynomial.eval₂_at_apply, map_mul]
  · intro hw
    obtain ⟨g, hg, hgx⟩ := mem_grsCode.1 hw
    refine ⟨fun i ↦ (y i : E) * (g.map φEquiv.symm.toRingHom).eval (x i),
      mem_grsCode.2 ⟨g.map φEquiv.symm.toRingHom, ?_, fun _ ↦ rfl⟩, ?_⟩
    · rw [Polynomial.mem_degreeLT] at hg ⊢
      exact (Polynomial.degree_map_le).trans_lt hg
    · ext i
      have hcomp : φ ((g.map φEquiv.symm.toRingHom).eval (x i)) = g.eval (φ (x i)) := by
        rw [Polynomial.eval_map]
        have hring : φ.comp φEquiv.symm.toRingHom = RingHom.id E := by
          ext z
          exact φEquiv.apply_symm_apply z
        have h1 : φ (g.eval₂ φEquiv.symm.toRingHom (x i)) =
            g.eval₂ (φ.comp φEquiv.symm.toRingHom) (φ (x i)) :=
          Polynomial.hom_eval₂ g φEquiv.symm.toRingHom φ (x i)
        rw [h1, hring, Polynomial.eval₂_id]
      simp only [frobeniusWordMap_apply, ← qFrobRingHom_apply F E j]
      change φ ((y i : E) * (g.map φEquiv.symm.toRingHom).eval (x i)) = w i
      rw [map_mul, hcomp, ← hgx i]
      simp [φ, qFrobRingHom_apply]

/-- Coordinatewise `q^j`-power Frobenius map is injective on finite field extensions. -/
theorem injective_frobeniusWordMap (F : Type*) [Field F] [Fintype F] (j : ℕ) (E ι : Type*)
    [Field E] [Algebra F E] :
    Function.Injective (frobeniusWordMap (Fintype.card F ^ j) E ι) := by
  intro x y hxy
  ext i
  exact (qFrobRingHom F E j).injective
    (by simpa [qFrobRingHom_apply] using congrFun hxy i)

/-- Coordinatewise `q^j`-power Frobenius map is surjective on finite field extensions. -/
theorem surjective_frobeniusWordMap (F : Type*) [Field F] [Fintype F] (j : ℕ) (E ι : Type*)
    [Field E] [Finite E] [Algebra F E] :
    Function.Surjective (frobeniusWordMap (Fintype.card F ^ j) E ι) := by
  classical
  intro y
  refine ⟨fun i ↦ ((qFrobRingHom_bijective F E j).2 (y i)).choose, funext fun i ↦ ?_⟩
  simpa [← qFrobRingHom_apply F E j] using ((qFrobRingHom_bijective F E j).2 (y i)).choose_spec

/-- Frobenius image distributes over indexed suprema of linear codes. -/
theorem frobeniusImage_iSup (F : Type*) [Field F] [Fintype F] {E ι κ : Type*}
    [Field E] [Algebra F E] (j : ℕ) (C : κ → LinearCode E ι) :
    frobeniusImage F j (⨆ k, C k) = ⨆ k, frobeniusImage F j (C k) := by
  refine le_antisymm ?_ (iSup_le fun k ↦ Submodule.span_mono (Set.image_mono (le_iSup C k)))
  rw [frobeniusImage_def, Submodule.span_le]
  rintro _ ⟨c, hc, rfl⟩
  rw [Submodule.iSup_eq_span] at hc
  induction hc using Submodule.span_induction with
  | mem x hx =>
    rcases Set.mem_iUnion.1 hx with ⟨k, hxk⟩
    exact le_iSup (fun k ↦ frobeniusImage F j (C k)) k
      (Submodule.subset_span ⟨x, hxk, rfl⟩)
  | zero =>
    have hz : frobeniusWordMap (Fintype.card F ^ j) E ι 0 = 0 := by
      ext i
      simp [← qFrobRingHom_apply F E j]
    rw [hz]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have hadd : frobeniusWordMap (Fintype.card F ^ j) E ι (a + b) =
        frobeniusWordMap (Fintype.card F ^ j) E ι a +
          frobeniusWordMap (Fintype.card F ^ j) E ι b := by
      ext i
      simp [← qFrobRingHom_apply F E j]
    rw [hadd]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have hsmul : frobeniusWordMap (Fintype.card F ^ j) E ι (r • a) =
        (r ^ Fintype.card F ^ j) • frobeniusWordMap (Fintype.card F ^ j) E ι a := by
      ext i
      simp [← qFrobRingHom_apply F E j]
    rw [hsmul]
    exact Submodule.smul_mem _ _ ha

/-- **Galois descent for Frobenius-invariant linear codes**: Over a finite field extension `E / F`,
any linear code `U ≤ ι → E` invariant under the `F`-Frobenius (`frobeniusImage F 1 U = U`) equals
the scalar extension `extendScalars E (subfieldSubcode F U)` of its subfield subcode. -/
theorem extendScalars_subfieldSubcode_eq_of_frobeniusImage_eq
    (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] [Finite E] [Algebra F E]
    {U : LinearCode E ι} (hU : frobeniusImage F 1 U = U) :
    extendScalars E (subfieldSubcode F U) = U := by
  classical
  refine le_antisymm ?_ ?_
  · rw [extendScalars_def, Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    exact (mem_subfieldSubcode_iff F).1 hc
  · let _ : Fintype E := Fintype.ofFinite E
    let m := Module.finrank F E
    have hm : 0 < m := Module.finrank_pos
    have hU_iter : ∀ j : ℕ, frobeniusImage F j U = U := by
      intro j
      induction j with
      | zero => exact frobeniusImage_zero F U
      | succ n ih => rw [Nat.add_comm, ← frobeniusImage_add, ih, hU]
    have htr_mem : ∀ (a : E) (u : ι → E), u ∈ U →
        (fun i ↦ Algebra.trace F E (a * u i)) ∈ subfieldSubcode F U := by
      intro a u hu
      rw [mem_subfieldSubcode_iff]
      have hsum_eq : embedCodeword F E ι (fun i ↦ Algebra.trace F E (a * u i)) =
          ∑ j : Fin m, frobeniusWordMap (Fintype.card F ^ j.1) E ι (a • u) := by
        ext i
        simp only [embedCodeword_apply, Finset.sum_apply, frobeniusWordMap_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [FiniteField.algebraMap_trace_eq_sum_pow F E (a * u i), Finset.sum_range,
          Nat.card_eq_fintype_card]
      rw [hsum_eq]
      refine Submodule.sum_mem U fun j _ ↦ ?_
      rw [← hU_iter j.1, mem_frobeniusImage_iff]
      exact ⟨a • u, U.smul_mem a hu, rfl⟩
    let b : Module.Basis (Fin m) F E := Module.finBasis F E
    let Φ : E →ₗ[F] (Fin m → F) :=
      { toFun := fun a i ↦ Algebra.trace F E (a * b i)
        map_add' := fun x y ↦ by ext i; simp [add_mul]
        map_smul' := fun r x ↦ by
          ext i
          simp [Algebra.smul_mul_assoc] }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have htr0 : ∀ y : E, Algebra.trace F E (a * y) = 0 := by
        intro y
        rw [← b.sum_repr y]
        simp only [Finset.mul_sum, map_sum, Algebra.mul_smul_comm, map_smul, smul_eq_mul]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : Algebra.trace F E (a * b i) = 0 := congrFun ha i
        rw [hi, mul_zero]
      exact (traceForm_nondegenerate F E).1 a fun y ↦
        by simpa [Algebra.traceForm_apply] using htr0 y
    have hΦ_surj : Function.Surjective Φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [m])).1 hΦ_inj
    choose bDual hbDual using fun k : Fin m ↦ hΦ_surj (Pi.single k 1)
    have hdecomp : ∀ x : E, x = ∑ k : Fin m, Algebra.trace F E (bDual k * x) • b k := by
      intro x
      conv_lhs => rw [← b.sum_repr x]
      conv_rhs =>
        arg 2
        ext k
        rw [← b.sum_repr x, Finset.mul_sum, map_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoeff : ∑ k : Fin m, Algebra.trace F E (bDual k * (b.repr x i • b i)) • b k =
          b.repr x i • b i := by
        have hterm : ∀ k : Fin m,
            Algebra.trace F E (bDual k * (b.repr x i • b i)) =
              if k = i then b.repr x i else 0 := by
          intro k
          rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
          have hki : Algebra.trace F E (bDual k * b i) =
              (Pi.single k (1 : F) : Fin m → F) i :=
            congrFun (hbDual k) i
          rw [hki]
          by_cases h : k = i
          · subst h; simp
          · simp [h]
        simp_rw [hterm, ite_smul, zero_smul]
        simp
      exact hcoeff.symm
    intro u hu
    have hu_eq : u = ∑ k : Fin m, (b k) •
        embedCodeword F E ι (fun i ↦ Algebra.trace F E (bDual k * u i)) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, embedCodeword_apply, smul_eq_mul]
      conv_lhs => rw [hdecomp (u i)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.smul_def, mul_comm]
    rw [hu_eq]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (embedCodeword_mem_extendScalars E (htr_mem (bDual k) u hu))

end FrobeniusAndDescent

end TauCeti.LinearCode

