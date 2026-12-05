module

public import PaperLib.InformationTheory.Coding.ProjectiveGRS
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.InformationTheory.Coding.Reindex

/-!
# Roth–Lempel Linear Codes, Subset-Sum-Free Loci, and Non-Reed–Solomon MDS Codes

This module develops the algebraic coding theory of Roth–Lempel linear codes over arbitrary
fields, following Roth and Lempel (*IEEE Trans. Inform. Theory* **35** (1989), 655–657):

1. **Subset-sum-free sets and loci**: for an additive commutative monoid $M$, a finite subset
   $S \subseteq M$ (or an indexed family $\alpha \colon \iota \to M$) is
   $(t, \delta)$-subset-sum-free (`CodingTheory.IsSubsetSumFree`,
   `CodingTheory.IsIndexedSubsetSumFree`) if no $t$-element subset sums to $\delta$. Over a
   field $F$, any locus contained in a subfield $K \le F$ (or in the range of a field
   homomorphism $\varphi \colon L \to F$) is $(t, \delta)$-subset-sum-free for every
   $t \in \mathbb{N}$ and $\delta \in F \setminus K$.
2. **Roth–Lempel generator matrices and polynomial evaluation**:
   `CodingTheory.RothLempel.rothLempelMatrix` adjoins two parity-extension columns on
   $\iota \oplus \mathrm{Fin}\, 2$ to the Vandermonde matrix on $\alpha$. Its row space
   `CodingTheory.RothLempel.rothLempelCode α k δ` agrees for $2 \le k$ with the range of
   `CodingTheory.RothLempel.rothLempelEvalLinearMap α k δ` recording $(f(\alpha_i))_i$,
   $[X^{k-1}]f$, and $[X^{k-2}]f + \delta [X^{k-1}]f$, has dimension $k$ for injective $\alpha$ and
   $k \le \lvert\iota\rvert + 2$, and reindexes via `finSumFinEquiv` to
   `CodingTheory.RothLempel.rothLempelFinCode`.
3. **MDS characterization and non-GRS theorems**: for injective $\alpha$ and
   $2 \le k \le \lvert\iota\rvert + 2$, `CodingTheory.RothLempel.rothLempelCode α k δ` is MDS iff
   $\alpha$ is $(k - 1, \delta)$-subset-sum-free
   (`CodingTheory.RothLempel.isMDS_rothLempelCode_iff`). Whenever $3 \le k$ and
   $k + 1 \le \lvert\iota\rvert$, `CodingTheory.RothLempel.rothLempelCode α k δ` satisfies
   `CodingTheory.IsNonReedSolomonCode`
   (`CodingTheory.RothLempel.isNonReedSolomonCode_rothLempelCode`) and is never monomially
   equivalent to any GRS or Reed–Solomon code.
4. **Sharpness and concrete witnesses**: at $k = 2$, Roth–Lempel codes with nonzero locus
   elements and $\delta \neq 0$ coincide with GRS codes
   (`CodingTheory.RothLempel.rothLempelCode_two_eq_grsCode`, witnessed over $\mathbb{F}_5$). Over
   $\mathbb{F}_7$, $(0, 1, 2, 4)$ at $k = 3$ gives a $[6, 3, 4]_7$ non-Reed–Solomon MDS code
   ($\delta = 0$) and a $[6, 3]_7$ non-MDS code ($\delta = 3$).

## Main declarations

* `CodingTheory.IsSubsetSumFree`, `CodingTheory.IsIndexedSubsetSumFree`,
  `CodingTheory.isSubsetSumFree_map_univ_iff`, `CodingTheory.isSubsetSumFree_image_univ_iff`,
  `CodingTheory.isIndexedSubsetSumFree_of_mem_subfield`,
  `CodingTheory.isIndexedSubsetSumFree_map_of_notMem_range`.
* `CodingTheory.RothLempel.rothLempelMatrix`, `CodingTheory.RothLempel.rothLempelCode`,
  `CodingTheory.RothLempel.rothLempelEvalLinearMap`,
  `CodingTheory.RothLempel.range_rothLempelEvalLinearMap`,
  `CodingTheory.RothLempel.mem_rothLempelCode`, `CodingTheory.RothLempel.rothLempelFinMatrix`,
  `CodingTheory.RothLempel.rothLempelFinCode`,
  `CodingTheory.RothLempel.rothLempelFinCode_eq_reindex`,
  `CodingTheory.RothLempel.finrank_rothLempelCode`,
  `CodingTheory.RothLempel.linearIndependent_row_rothLempelMatrix`.
* `CodingTheory.RothLempel.isMDS_rothLempelCode_iff`,
  `CodingTheory.RothLempel.isMDS_rothLempelFinCode_iff`,
  `CodingTheory.RothLempel.hammingMinDist_rothLempelCode_of_isIndexedSubsetSumFree`,
  `CodingTheory.RothLempel.isMDS_rothLempelCode_of_mem_subfield`,
  `CodingTheory.RothLempel.isMDS_rothLempelCode_map_of_notMem_range`.
* `CodingTheory.RothLempel.not_exists_projectiveVandermonde_eq_rothLempelCode`,
  `CodingTheory.RothLempel.isNonReedSolomonCode_rothLempelCode`,
  `CodingTheory.RothLempel.isNonReedSolomonCode_rothLempelFinCode`,
  `CodingTheory.RothLempel.not_isMonomialEquivalent_rothLempelCode_grsCode`,
  `CodingTheory.RothLempel.not_isMonomialEquivalent_rothLempelCode_reedSolomonCode`,
  `CodingTheory.RothLempel.not_isMonomialEquivalent_rothLempelFinCode_reedSolomonCode`.
* `CodingTheory.RothLempel.rothLempelCode_two_eq_grsCode`,
  `CodingTheory.RothLempel.isMonomialEquivalent_rothLempelCode_two_reedSolomonCode`,
  `CodingTheory.RothLempel.isMDS_rothLempelCode_zmod_seven`,
  `CodingTheory.RothLempel.hammingMinDist_rothLempelCode_zmod_seven`,
  `CodingTheory.RothLempel.isNonReedSolomonCode_rothLempelCode_zmod_seven`,
  `CodingTheory.RothLempel.not_isMonomialEquivalent_rothLempelCode_zmod_seven_reedSolomonCode`,
  `CodingTheory.RothLempel.not_isMDS_rothLempelCode_zmod_seven_three`,
  `CodingTheory.RothLempel.isMonomialEquivalent_rothLempelCode_zmod_five_two`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace CodingTheory

open Matrix Polynomial TauCeti
open scoped Matrix

private lemma fin_two_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

/-! ### Subset-sum-free finite sets and indexed loci -/

section SubsetSumFree

variable {ι κ M : Type*} [AddCommMonoid M]

/-- A finite subset `S` of `M` is **`(t, δ)`-subset-sum-free** if no `t`-element subset `T ⊆ S`
has sum equal to `δ`. -/
def IsSubsetSumFree (S : Finset M) (t : ℕ) (δ : M) : Prop :=
  ∀ T ⊆ S, T.card = t → ∑ x ∈ T, x ≠ δ

theorem isSubsetSumFree_def (S : Finset M) (t : ℕ) (δ : M) :
    IsSubsetSumFree S t δ = (∀ T ⊆ S, T.card = t → ∑ x ∈ T, x ≠ δ) := (rfl)

@[grind =]
theorem isSubsetSumFree_iff {S : Finset M} {t : ℕ} {δ : M} :
    IsSubsetSumFree S t δ ↔ ∀ T ⊆ S, T.card = t → ∑ x ∈ T, x ≠ δ := Iff.rfl

/-- An indexed family `α : ι → M` is **`(t, δ)`-subset-sum-free** if no `t`-element index subset
`T : Finset ι` satisfies `∑ i ∈ T, α i = δ`. -/
def IsIndexedSubsetSumFree (α : ι → M) (t : ℕ) (δ : M) : Prop :=
  ∀ T : Finset ι, T.card = t → ∑ i ∈ T, α i ≠ δ

theorem isIndexedSubsetSumFree_def (α : ι → M) (t : ℕ) (δ : M) :
    IsIndexedSubsetSumFree α t δ = (∀ T : Finset ι, T.card = t → ∑ i ∈ T, α i ≠ δ) := (rfl)

@[grind =]
theorem isIndexedSubsetSumFree_iff {α : ι → M} {t : ℕ} {δ : M} :
    IsIndexedSubsetSumFree α t δ ↔ ∀ T : Finset ι, T.card = t → ∑ i ∈ T, α i ≠ δ := Iff.rfl

/-- Subset-sum-freeness is antitone in the ambient finite set `S`. -/
theorem IsSubsetSumFree.mono {S₁ S₂ : Finset M} {t : ℕ} {δ : M}
    (h : IsSubsetSumFree S₂ t δ) (hsub : S₁ ⊆ S₂) : IsSubsetSumFree S₁ t δ :=
  fun T hTS₁ hcard ↦ h T (hTS₁.trans hsub) hcard

/-- Any finite set `S` with `S.card < t` is vacuously `(t, δ)`-subset-sum-free. -/
theorem isSubsetSumFree_of_card_lt {S : Finset M} {t : ℕ} (ht : S.card < t) (δ : M) :
    IsSubsetSumFree S t δ := fun _ hTS hcard ↦ by
  have hle := Finset.card_le_card hTS; omega

/-- Any family on a finite index type with `Fintype.card ι < t` is `(t, δ)`-subset-sum-free. -/
theorem isIndexedSubsetSumFree_of_card_lt [Fintype ι] (α : ι → M) {t : ℕ}
    (ht : Fintype.card ι < t) (δ : M) : IsIndexedSubsetSumFree α t δ := fun T hcard ↦ by
  have hle : T.card ≤ Fintype.card ι := T.card_le_univ; omega

/-- At subset size `t = 0`, `S` is `(0, δ)`-subset-sum-free if and only if `δ ≠ 0`. -/
@[simp]
theorem isSubsetSumFree_zero_iff {S : Finset M} {δ : M} :
    IsSubsetSumFree S 0 δ ↔ δ ≠ 0 := by
  rw [isSubsetSumFree_iff]
  refine ⟨fun h hδ ↦ h ∅ (Finset.empty_subset S) Finset.card_empty (by simp [hδ]),
    fun hδ T _ hcard ↦ ?_⟩
  rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]; exact hδ.symm

/-- At subset size `t = 0`, `α` is `(0, δ)`-subset-sum-free if and only if `δ ≠ 0`. -/
@[simp]
theorem isIndexedSubsetSumFree_zero_iff {α : ι → M} {δ : M} :
    IsIndexedSubsetSumFree α 0 δ ↔ δ ≠ 0 := by
  rw [isIndexedSubsetSumFree_iff]
  refine ⟨fun h hδ ↦ h ∅ Finset.card_empty (by simp [hδ]), fun hδ T hcard ↦ ?_⟩
  rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]; exact hδ.symm

/-- At subset size `t = 1`, `α` is `(1, δ)`-subset-sum-free if and only if `∀ i, α i ≠ δ`. -/
@[simp]
theorem isIndexedSubsetSumFree_one_iff {α : ι → M} {δ : M} :
    IsIndexedSubsetSumFree α 1 δ ↔ ∀ i : ι, α i ≠ δ := by
  rw [isIndexedSubsetSumFree_iff]
  refine ⟨fun h i ↦ by simpa using h {i} (Finset.card_singleton i), fun h T hcard ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard; simpa using h i

/-- Pulling back along an injection preserves `(t, δ)`-subset-sum-freeness. -/
theorem IsIndexedSubsetSumFree.comp_injective {α : ι → M} {t : ℕ} {δ : M}
    (h : IsIndexedSubsetSumFree α t δ) {f : κ → ι} (hf : Function.Injective f) :
    IsIndexedSubsetSumFree (α ∘ f) t δ := by
  rw [isIndexedSubsetSumFree_iff] at h ⊢
  exact fun T hcard ↦ by simpa using h (T.map ⟨f, hf⟩) (by simp [hcard])

/-- Reindexing along an equivalence preserves `(t, δ)`-subset-sum-freeness. -/
@[simp]
theorem isIndexedSubsetSumFree_comp_equiv {α : ι → M} (e : κ ≃ ι) (t : ℕ) (δ : M) :
    IsIndexedSubsetSumFree (α ∘ e) t δ ↔ IsIndexedSubsetSumFree α t δ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- For injective `α : ι → M` on a finite type, `(t, δ)`-subset-sum-freeness of
`Finset.univ.map ⟨α, hα⟩` is equivalent to `IsIndexedSubsetSumFree α t δ`. -/
theorem isSubsetSumFree_map_univ_iff [Fintype ι] {α : ι → M} (hα : Function.Injective α)
    (t : ℕ) (δ : M) :
    IsSubsetSumFree (Finset.univ.map ⟨α, hα⟩) t δ ↔ IsIndexedSubsetSumFree α t δ := by
  rw [isSubsetSumFree_iff, isIndexedSubsetSumFree_iff]
  refine ⟨fun h T hcard ↦ ?_, fun h U hU hcard ↦ ?_⟩
  · simpa using h (T.map ⟨α, hα⟩)
      (Finset.map_subset_map.mpr (Finset.subset_univ T)) (by simp [hcard])
  · classical
    let T : Finset ι := Finset.univ.filter fun i ↦ α i ∈ U
    have hTU : T.map ⟨α, hα⟩ = U := by
      ext x
      simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (hU hx); exact ⟨i, hx, rfl⟩
    have hc : T.card = t := by
      have h1 := congrArg Finset.card hTU; rw [Finset.card_map, hcard] at h1; exact h1
    rw [← hTU, Finset.sum_map]; exact h T hc

/-- Under `[DecidableEq M]`, `(t, δ)`-subset-sum-freeness of `Finset.univ.image α` for injective
`α` is equivalent to `IsIndexedSubsetSumFree α t δ`. -/
theorem isSubsetSumFree_image_univ_iff [Fintype ι] [DecidableEq M] {α : ι → M}
    (hα : Function.Injective α) (t : ℕ) (δ : M) :
    IsSubsetSumFree (Finset.univ.image α) t δ ↔ IsIndexedSubsetSumFree α t δ := by
  have himg : Finset.univ.image α = Finset.univ.map ⟨α, hα⟩ :=
    (Finset.map_eq_image ⟨α, hα⟩ Finset.univ).symm
  rw [himg, isSubsetSumFree_map_univ_iff hα]

end SubsetSumFree

section SubfieldCriterion

variable {ι L F : Type*} [Field L] [Field F]

/-- **Roth–Lempel subfield criterion (`Finset` form)**: if `S ⊆ K` for `K : Subfield F` and
`δ ∉ K`, then `S` is `(t, δ)`-subset-sum-free for every `t : ℕ`. -/
theorem isSubsetSumFree_of_mem_subfield {S : Finset F} (K : Subfield F)
    (hSK : ∀ x ∈ S, x ∈ K) (t : ℕ) {δ : F} (hδ : δ ∉ K) : IsSubsetSumFree S t δ :=
  fun _ hTS _ hsum ↦ hδ (hsum ▸ K.sum_mem fun x hx ↦ hSK x (hTS hx))

/-- **Roth–Lempel subfield criterion (indexed form)**: if every `α i ∈ K` for `K : Subfield F`
and `δ ∉ K`, then `α` is `(t, δ)`-subset-sum-free for every `t : ℕ`. -/
theorem isIndexedSubsetSumFree_of_mem_subfield {α : ι → F} (K : Subfield F)
    (hαK : ∀ i : ι, α i ∈ K) (t : ℕ) {δ : F} (hδ : δ ∉ K) : IsIndexedSubsetSumFree α t δ :=
  fun _ _ hsum ↦ hδ (hsum ▸ K.sum_mem fun i _ ↦ hαK i)

/-- **Roth–Lempel field-extension criterion**: for any `φ : L →+* F`, `α₀ : ι → L`, `t : ℕ`, and
`δ ∈ F \ Set.range φ`, `fun i ↦ φ (α₀ i)` is `(t, δ)`-subset-sum-free. -/
theorem isIndexedSubsetSumFree_map_of_notMem_range (φ : L →+* F) (α₀ : ι → L) (t : ℕ)
    {δ : F} (hδ : δ ∉ Set.range φ) : IsIndexedSubsetSumFree (fun i ↦ φ (α₀ i)) t δ :=
  isIndexedSubsetSumFree_of_mem_subfield φ.fieldRange (fun i ↦ ⟨α₀ i, rfl⟩) t hδ

end SubfieldCriterion

namespace RothLempel

/-! ### Roth–Lempel generator matrices, polynomial evaluation, and linear codes -/

section Definitions

variable {F ι : Type*} [Field F]

/-- The **Roth–Lempel generator matrix** `rothLempelMatrix α k δ ∈ F^{Fin k × (ι ⊕ Fin 2)}`
associated to evaluation locus `α : ι → F`, dimension parameter `k : ℕ`, and shift `δ : F`. -/
def rothLempelMatrix (α : ι → F) (k : ℕ) (δ : F) : Matrix (Fin k) (ι ⊕ Fin 2) F :=
  Matrix.of fun (r : Fin k) ↦ Sum.elim (fun i ↦ α i ^ (r : ℕ)) fun j ↦
    if j = 0 then (if (r : ℕ) = k - 1 then 1 else 0)
    else (if (r : ℕ) = k - 1 then δ else if (r : ℕ) = k - 2 then 1 else 0)

theorem rothLempelMatrix_def (α : ι → F) (k : ℕ) (δ : F) :
    rothLempelMatrix α k δ = Matrix.of fun (r : Fin k) ↦ Sum.elim (fun i ↦ α i ^ (r : ℕ)) fun j ↦
      if j = 0 then (if (r : ℕ) = k - 1 then 1 else 0)
      else (if (r : ℕ) = k - 1 then δ else if (r : ℕ) = k - 2 then 1 else 0) := (rfl)

@[simp, grind =]
theorem rothLempelMatrix_apply_inl (α : ι → F) (k : ℕ) (δ : F) (r : Fin k) (i : ι) :
    rothLempelMatrix α k δ r (Sum.inl i) = α i ^ (r : ℕ) := (rfl)

@[simp, grind =]
theorem rothLempelMatrix_apply_inr_zero (α : ι → F) (k : ℕ) (δ : F) (r : Fin k) :
    rothLempelMatrix α k δ r (Sum.inr 0) = if (r : ℕ) = k - 1 then 1 else 0 := (rfl)

@[simp, grind =]
theorem rothLempelMatrix_apply_inr_one (α : ι → F) (k : ℕ) (δ : F) (r : Fin k) :
    rothLempelMatrix α k δ r (Sum.inr 1) =
      if (r : ℕ) = k - 1 then δ else if (r : ℕ) = k - 2 then 1 else 0 := by
  simp [rothLempelMatrix_def]

/-- On `Fin n` at `k = n`, restricting `rothLempelMatrix α n δ` to `Sum.inl` yields
`(Matrix.vandermonde α)ᵀ`. -/
theorem submatrix_inl_rothLempelMatrix_eq_transpose_vandermonde {n : ℕ} (α : Fin n → F) (δ : F) :
    (rothLempelMatrix α n δ).submatrix id Sum.inl = (Matrix.vandermonde α)ᵀ := by
  ext r i; simp

/-- The **Roth–Lempel linear code** `rothLempelCode α k δ ≤ (ι ⊕ Fin 2) → F` generated by
`rothLempelMatrix α k δ`. -/
def rothLempelCode (α : ι → F) (k : ℕ) (δ : F) : LinearCode F (ι ⊕ Fin 2) :=
  (rothLempelMatrix α k δ).generatedBy

theorem rothLempelCode_def (α : ι → F) (k : ℕ) (δ : F) :
    rothLempelCode α k δ = (rothLempelMatrix α k δ).generatedBy := (rfl)

/-- `rothLempelMatrix α k δ` is a generator matrix for `rothLempelCode α k δ`. -/
theorem isGeneratorMatrix_rothLempelMatrix (α : ι → F) (k : ℕ) (δ : F) :
    (rothLempelCode α k δ).IsGeneratorMatrix (rothLempelMatrix α k δ) := by
  rw [LinearCode.isGeneratorMatrix_def, rothLempelCode_def]

/-- At `k = 0`, `rothLempelCode α 0 δ` is the zero code `⊥`. -/
@[simp]
theorem rothLempelCode_zero (α : ι → F) (δ : F) : rothLempelCode α 0 δ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_
  rw [rothLempelCode_def, Matrix.mem_generatedBy_iff] at hw
  obtain ⟨a, rfl⟩ := hw; ext c; simp [Matrix.vecMul_apply, dotProduct]

/-- The **Roth–Lempel polynomial evaluation map** `F[X]_{< k} →ₗ[F] (ι ⊕ Fin 2 → F)` sending
`f` to `f(α_i)` on `Sum.inl i`, `f.coeff (k - 1)` on `Sum.inr 0`, and
`f.coeff (k - 2) + δ * f.coeff (k - 1)` on `Sum.inr 1`. -/
def rothLempelEvalLinearMap (α : ι → F) (k : ℕ) (δ : F) :
    Polynomial.degreeLT F k →ₗ[F] (ι ⊕ Fin 2 → F) where
  toFun f := Sum.elim (fun i ↦ f.1.eval (α i)) fun j ↦
    if j = 0 then f.1.coeff (k - 1) else f.1.coeff (k - 2) + δ * f.1.coeff (k - 1)
  map_add' f g := by
    ext (i | j); · simp
    by_cases hj : j = 0 <;> simp [hj]; ring
  map_smul' a f := by
    ext (i | j); · simp
    by_cases hj : j = 0 <;> simp [hj]; ring

theorem coe_rothLempelEvalLinearMap (α : ι → F) (k : ℕ) (δ : F) :
    ⇑(rothLempelEvalLinearMap α k δ) = fun f ↦ Sum.elim (fun i ↦ f.1.eval (α i)) fun j ↦
      if j = 0 then f.1.coeff (k - 1) else f.1.coeff (k - 2) + δ * f.1.coeff (k - 1) := (rfl)

@[simp, grind =]
theorem rothLempelEvalLinearMap_apply_inl (α : ι → F) (k : ℕ) (δ : F)
    (f : Polynomial.degreeLT F k) (i : ι) :
    rothLempelEvalLinearMap α k δ f (Sum.inl i) = f.1.eval (α i) := (rfl)

@[simp, grind =]
theorem rothLempelEvalLinearMap_apply_inr_zero (α : ι → F) (k : ℕ) (δ : F)
    (f : Polynomial.degreeLT F k) :
    rothLempelEvalLinearMap α k δ f (Sum.inr 0) = f.1.coeff (k - 1) := (rfl)

@[simp, grind =]
theorem rothLempelEvalLinearMap_apply_inr_one (α : ι → F) (k : ℕ) (δ : F)
    (f : Polynomial.degreeLT F k) :
    rothLempelEvalLinearMap α k δ f (Sum.inr 1) =
      f.1.coeff (k - 2) + δ * f.1.coeff (k - 1) := by
  simp [coe_rothLempelEvalLinearMap]

/-- For `2 ≤ k`, multiplying `Polynomial.degreeLTEquiv F k f` by `rothLempelMatrix α k δ` yields
`rothLempelEvalLinearMap α k δ f`. -/
theorem vecMul_rothLempelMatrix_eq_evalLinearMap (α : ι → F) {k : ℕ} (hk : 2 ≤ k) (δ : F)
    (f : Polynomial.degreeLT F k) :
    Polynomial.degreeLTEquiv F k f ᵥ* rothLempelMatrix α k δ =
      rothLempelEvalLinearMap α k δ f := by
  let r₁ : Fin k := ⟨k - 1, by omega⟩
  let r₂ : Fin k := ⟨k - 2, by omega⟩
  have hr₁₂ : r₁ ≠ r₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [r₁, r₂] at hv; omega
  ext (i | j)
  · rw [rothLempelEvalLinearMap_apply_inl, Polynomial.eval_eq_sum_degreeLTEquiv f.2,
      Matrix.vecMul_apply, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by simp
  · rcases fin_two_eq_zero_or_one j with rfl | rfl
    · rw [rothLempelEvalLinearMap_apply_inr_zero, Matrix.vecMul_apply, dotProduct]
      have hsum : (∑ r : Fin k, (Polynomial.degreeLTEquiv F k f r) *
          (rothLempelMatrix α k δ).col (Sum.inr 0) r) =
          ∑ r : Fin k, if r = r₁ then f.1.coeff r else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          change f.1.coeff r * rothLempelMatrix α k δ r (Sum.inr 0) = _
          rw [rothLempelMatrix_apply_inr_zero]
          by_cases h : r = r₁
          · subst h; simp [r₁]
          · simp [h, show (r : ℕ) ≠ k - 1 from fun heq ↦ h (Fin.ext heq)]
      rw [hsum]; simp [r₁]
    · rw [rothLempelEvalLinearMap_apply_inr_one, Matrix.vecMul_apply, dotProduct]
      have hsum : (∑ r : Fin k, (Polynomial.degreeLTEquiv F k f r) *
          (rothLempelMatrix α k δ).col (Sum.inr 1) r) =
          (∑ r : Fin k, if r = r₂ then f.1.coeff r else 0) +
            ∑ r : Fin k, if r = r₁ then δ * f.1.coeff r else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change f.1.coeff r * rothLempelMatrix α k δ r (Sum.inr 1) = _
        rw [rothLempelMatrix_apply_inr_one]
        by_cases h1 : r = r₁
        · subst h1; simp [hr₁₂, r₁, mul_comm]
        · have hv1 : (r : ℕ) ≠ k - 1 := fun heq ↦ h1 (Fin.ext heq)
          by_cases h2 : r = r₂
          · subst h2; simp [hr₁₂.symm, hv1, r₂]
          · simp [h1, h2, hv1, show (r : ℕ) ≠ k - 2 from fun heq ↦ h2 (Fin.ext heq)]
      rw [hsum]; simp [r₁, r₂]

/-- For `2 ≤ k`, the range of `rothLempelEvalLinearMap α k δ` equals `rothLempelCode α k δ`. -/
@[simp]
theorem range_rothLempelEvalLinearMap (α : ι → F) {k : ℕ} (hk : 2 ≤ k) (δ : F) :
    LinearMap.range (rothLempelEvalLinearMap α k δ) = rothLempelCode α k δ := by
  ext w
  rw [LinearMap.mem_range, rothLempelCode_def, Matrix.mem_generatedBy_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨Polynomial.degreeLTEquiv F k f,
      (vecMul_rothLempelMatrix_eq_evalLinearMap α hk δ f).trans hf⟩,
    fun ⟨a, ha⟩ ↦ ⟨(Polynomial.degreeLTEquiv F k).symm a, ?_⟩⟩
  rw [← vecMul_rothLempelMatrix_eq_evalLinearMap α hk δ, LinearEquiv.apply_symm_apply, ha]

/-- **Polynomial characterization of Roth–Lempel codewords**: for `2 ≤ k`, `w` belongs to
`rothLempelCode α k δ` iff it arises from a polynomial of degree `< k`. -/
theorem mem_rothLempelCode {α : ι → F} {k : ℕ} (hk : 2 ≤ k) {δ : F} {w : ι ⊕ Fin 2 → F} :
    w ∈ rothLempelCode α k δ ↔
      ∃ f ∈ Polynomial.degreeLT F k,
        (∀ i : ι, w (Sum.inl i) = f.eval (α i)) ∧
          w (Sum.inr 0) = f.coeff (k - 1) ∧
          w (Sum.inr 1) = f.coeff (k - 2) + δ * f.coeff (k - 1) := by
  rw [← range_rothLempelEvalLinearMap α hk δ, LinearMap.mem_range]
  refine ⟨fun ⟨⟨f, hf⟩, hfw⟩ ↦ ⟨f, hf, fun i ↦ (congrFun hfw (Sum.inl i)).symm,
      (congrFun hfw (Sum.inr 0)).symm, ?_⟩, fun ⟨f, hf, hinl, h0, h1⟩ ↦ ⟨⟨f, hf⟩, ?_⟩⟩
  · rw [← hfw, rothLempelEvalLinearMap_apply_inr_one]
  · ext (i | j)
    · exact (hinl i).symm
    · rcases fin_two_eq_zero_or_one j with rfl | rfl
      · exact h0.symm
      · exact (rothLempelEvalLinearMap_apply_inr_one α k δ ⟨f, hf⟩).trans h1.symm

/-- Canonical `Fin (n + 2)`-indexed Roth–Lempel generator matrix associated to `α : Fin n → F`,
obtained from `rothLempelMatrix α k δ` by reindexing columns along `finSumFinEquiv.symm`. -/
def rothLempelFinMatrix {n : ℕ} (α : Fin n → F) (k : ℕ) (δ : F) :
    Matrix (Fin k) (Fin (n + 2)) F :=
  (rothLempelMatrix α k δ).submatrix id finSumFinEquiv.symm

theorem rothLempelFinMatrix_def {n : ℕ} (α : Fin n → F) (k : ℕ) (δ : F) :
    rothLempelFinMatrix α k δ = (rothLempelMatrix α k δ).submatrix id finSumFinEquiv.symm := (rfl)

@[simp, grind =]
theorem rothLempelFinMatrix_apply_castAdd {n : ℕ} (α : Fin n → F) (k : ℕ) (δ : F)
    (r : Fin k) (i : Fin n) :
    rothLempelFinMatrix α k δ r (Fin.castAdd 2 i) = α i ^ (r : ℕ) := by
  simp [rothLempelFinMatrix_def]

@[simp, grind =]
theorem rothLempelFinMatrix_apply_natAdd_zero {n : ℕ} (α : Fin n → F) (k : ℕ) (δ : F)
    (r : Fin k) :
    rothLempelFinMatrix α k δ r (Fin.natAdd n 0) = if (r : ℕ) = k - 1 then 1 else 0 := by
  simp [rothLempelFinMatrix_def]

@[simp, grind =]
theorem rothLempelFinMatrix_apply_natAdd_one {n : ℕ} (α : Fin n → F) (k : ℕ) (δ : F)
    (r : Fin k) :
    rothLempelFinMatrix α k δ r (Fin.natAdd n 1) =
      if (r : ℕ) = k - 1 then δ else if (r : ℕ) = k - 2 then 1 else 0 := by
  simp [rothLempelFinMatrix_def]

/-- Canonical `Fin (n + 2)`-indexed Roth–Lempel linear code generated by
`rothLempelFinMatrix α k δ`. -/
def rothLempelFinCode {n : ℕ} (α : Fin n → F) (k : ℕ) (δ : F) : LinearCode F (Fin (n + 2)) :=
  (rothLempelFinMatrix α k δ).generatedBy

theorem rothLempelFinCode_def {n : ℕ} (α : Fin n → F) (k : ℕ) (δ : F) :
    rothLempelFinCode α k δ = (rothLempelFinMatrix α k δ).generatedBy := (rfl)

/-- `rothLempelFinCode α k δ` is the reindexing of `rothLempelCode α k δ` along
`finSumFinEquiv.symm`. -/
theorem rothLempelFinCode_eq_reindex {n : ℕ} (α : Fin n → F) (k : ℕ) (δ : F) :
    rothLempelFinCode α k δ = reindex (rothLempelCode α k δ) finSumFinEquiv.symm := by
  rw [rothLempelFinCode_def, rothLempelFinMatrix_def, Matrix.generatedBy_submatrix_equiv,
    ← reindex_def, rothLempelCode_def]

/-- `rothLempelFinCode α k δ` is permutation-equivalent to `rothLempelCode α k δ`. -/
theorem isPermutationEquivalent_rothLempelFinCode {n : ℕ} (α : Fin n → F) (k : ℕ) (δ : F) :
    IsPermutationEquivalent (rothLempelFinCode α k δ) (rothLempelCode α k δ) := by
  rw [rothLempelFinCode_eq_reindex]
  exact isPermutationEquivalent_reindex (rothLempelCode α k δ) finSumFinEquiv.symm

end Definitions

/-! ### Injectivity of encoding, exact dimension, and full row rank -/

section Dimension

variable {F ι : Type*} [Field F] [Fintype ι]

/-- When `α` is injective, `2 ≤ k`, and `k ≤ Fintype.card ι + 2`, the Roth–Lempel polynomial
evaluation map `rothLempelEvalLinearMap α k δ` is injective. -/
theorem injective_rothLempelEvalLinearMap {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card ι + 2) (δ : F) :
    Function.Injective (rothLempelEvalLinearMap α k δ) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0; ext1; change f = 0
  by_contra hf_ne
  have hdeg_lt := (Polynomial.natDegree_lt_iff_degree_lt hf_ne).mpr (Polynomial.mem_degreeLT.mp hf)
  have hc1 : f.coeff (k - 1) = 0 := by simpa using congrFun h0 (Sum.inr 0)
  have hc2 : f.coeff (k - 2) = 0 := by
    have h1 : f.coeff (k - 2) + δ * f.coeff (k - 1) = 0 := by simpa using congrFun h0 (Sum.inr 1)
    simpa [hc1] using h1
  have hlead : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hne1 : f.natDegree ≠ k - 1 := fun h ↦ hlead (h ▸ hc1)
  have hne2 : f.natDegree ≠ k - 2 := fun h ↦ hlead (h ▸ hc2)
  have hdeg_card : f.degree < ↑(Finset.univ : Finset ι).card := by
    rw [Finset.card_univ, Polynomial.degree_eq_natDegree hf_ne]; exact Nat.cast_lt.mpr (by omega)
  exact hf_ne (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn
    hdeg_card fun i _ ↦ by simpa using congrFun h0 (Sum.inl i))

/-- Bundled `F`-linear encoding isomorphism `Polynomial.degreeLT F k ≃ₗ[F] rothLempelCode α k δ`
for `2 ≤ k ≤ Fintype.card ι + 2` and injective `α`. -/
def rothLempelEncodingEquiv {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card ι + 2) (δ : F) :
    Polynomial.degreeLT F k ≃ₗ[F] rothLempelCode α k δ :=
  (LinearEquiv.ofInjective (rothLempelEvalLinearMap α k δ)
    (injective_rothLempelEvalLinearMap hα hk2 hk δ)).trans
    (LinearEquiv.ofEq _ _ (range_rothLempelEvalLinearMap α hk2 δ))

@[simp]
theorem coe_rothLempelEncodingEquiv_apply {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card ι + 2) (δ : F)
    (f : Polynomial.degreeLT F k) :
    (rothLempelEncodingEquiv hα hk2 hk δ f : ι ⊕ Fin 2 → F) =
      rothLempelEvalLinearMap α k δ f := (rfl)

/-- For every injective locus `α : ι → F` and every `k ≤ Fintype.card ι + 2`,
`rothLempelCode α k δ` has exact dimension `k`. -/
@[simp]
theorem finrank_rothLempelCode {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 2) (δ : F) :
    Module.finrank F (rothLempelCode α k δ) = k := by
  rcases k with _ | _ | k'
  · simp
  · have hrow_ne : (rothLempelMatrix α 1 δ).row 0 ≠ 0 := fun h0 ↦ by
      have h1 : (rothLempelMatrix α 1 δ).row 0 (Sum.inr 0) = 0 := congrFun h0 (Sum.inr 0)
      simp at h1
    have hli : LinearIndependent F (rothLempelMatrix α 1 δ).row :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        fin_cases i
        rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_zero] at hg
        exact hg.resolve_right hrow_ne
    simpa using (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (isGeneratorMatrix_rothLempelMatrix α 1 δ) hli).symm
  · rw [← (rothLempelEncodingEquiv hα (by omega) hk δ).finrank_eq,
      (Polynomial.degreeLTEquiv F (k' + 2)).finrank_eq, Module.finrank_fin_fun]

/-- Exact dimension `k` of `rothLempelFinCode α k δ` for injective `α` and `k ≤ n + 2`. -/
@[simp]
theorem finrank_rothLempelFinCode {n : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ n + 2) (δ : F) :
    Module.finrank F (rothLempelFinCode α k δ) = k := by
  rw [rothLempelFinCode_eq_reindex, finrank_reindex,
    finrank_rothLempelCode hα (by simpa using hk) δ]

/-- For injective `α : ι → F` and `k ≤ Fintype.card ι + 2`, the rows of `rothLempelMatrix α k δ`
are linearly independent over `F`. -/
theorem linearIndependent_row_rothLempelMatrix {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 2) (δ : F) :
    LinearIndependent F (rothLempelMatrix α k δ).row := by
  have hrk : (rothLempelMatrix α k δ).rank = k := by
    rw [← Matrix.finrank_generatedBy, ← rothLempelCode_def, finrank_rothLempelCode hα hk δ]
  rw [Matrix.rank_eq_finrank_span_row] at hrk
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  exact hrk.symm

/-- For `1 ≤ k ≤ Fintype.card ι + 2` and injective `α`, `rothLempelCode α k δ` is nonzero. -/
theorem rothLempelCode_ne_bot {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 2) (δ : F) :
    rothLempelCode α k δ ≠ ⊥ := fun h ↦ by
  have hdim := finrank_rothLempelCode hα hk δ; rw [h, finrank_bot] at hdim; omega

/-- At full dimension `k = Fintype.card ι + 2` with injective `α`, `rothLempelCode α k δ = ⊤`. -/
theorem rothLempelCode_eq_top {α : ι → F} (hα : Function.Injective α) (δ : F) :
    rothLempelCode α (Fintype.card ι + 2) δ = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_rothLempelCode hα le_rfl δ, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin]

end Dimension

/-! ### Nodal polynomial helpers and the MDS characterization theorem -/

section MDSCharacterization

private lemma monic_prod_X_sub_C {F ι : Type*} [CommRing F] (T : Finset ι) (α : ι → F) :
    (∏ i ∈ T, (X - C (α i))).Monic :=
  Polynomial.monic_prod_of_monic T _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)

private lemma natDegree_prod_X_sub_C {F ι : Type*} [CommRing F] [Nontrivial F]
    (T : Finset ι) (α : ι → F) : (∏ i ∈ T, (X - C (α i))).natDegree = T.card := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha,
      (Polynomial.monic_X_sub_C (α a)).natDegree_mul (monic_prod_X_sub_C S α),
      Polynomial.natDegree_X_sub_C, ih, Finset.card_insert_of_notMem ha, add_comm]

private lemma eval_prod_X_sub_C {F ι : Type*} [CommRing F] (T : Finset ι) (α : ι → F) (x : F) :
    (∏ i ∈ T, (X - C (α i))).eval x = ∏ i ∈ T, (x - α i) := by
  rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp

private lemma prod_X_sub_C_dvd_of_eval_eq_zero {F ι : Type*} [Field F]
    {T : Finset ι} {α : ι → F} (hα : Set.InjOn α T) {f : F[X]}
    (hf : ∀ i ∈ T, f.eval (α i) = 0) : (∏ i ∈ T, (X - C (α i))) ∣ f := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    obtain ⟨q, rfl⟩ := ih (hα.mono (Finset.subset_insert a S))
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha_eval := hf a (Finset.mem_insert_self a S)
    rw [Polynomial.eval_mul, eval_prod_X_sub_C] at ha_eval
    have hprod_ne : (∏ i ∈ S, (α a - α i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr fun heq ↦ ha
        (hα (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hi) heq ▸ hi)
    obtain ⟨r, rfl⟩ :=
      Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp ha_eval).resolve_left hprod_ne)
    rw [Finset.prod_insert ha]; exact ⟨r, by ring⟩

private lemma coeff_prod_X_sub_C_card_sub_one {F ι : Type*} [Field F]
    {T : Finset ι} (hT : 1 ≤ T.card) (α : ι → F) :
    (∏ i ∈ T, (X - C (α i))).coeff (T.card - 1) = - ∑ i ∈ T, α i := by
  classical
  induction T using Finset.induction with
  | empty => simp at hT
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
    · rw [Finset.card_eq_zero.mp hS0]; simp
    · let P := ∏ i ∈ S, (X - C (α i))
      have hP_top : P.coeff S.card = 1 := by
        rw [← natDegree_prod_X_sub_C S α]; exact (monic_prod_X_sub_C S α).coeff_natDegree
      have hX : (X * P).coeff S.card = P.coeff (S.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hSpos, mul_comm, Polynomial.coeff_mul_X]
      rw [sub_mul, Polynomial.coeff_sub, hX, Polynomial.coeff_C_mul, ih hSpos, hP_top]; ring

variable {F ι : Type*} [Field F] [Fintype ι]

/-- **Roth–Lempel MDS characterization theorem**: for any injective locus `α : ι → F`, any
`2 ≤ k ≤ Fintype.card ι + 2`, and any `δ : F`, `rothLempelCode α k δ` is Maximum Distance
Separable if and only if `α` is `(k - 1, δ)`-subset-sum-free. -/
theorem isMDS_rothLempelCode_iff [DecidableEq F] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card ι + 2) (δ : F) :
    IsMDS (rothLempelCode α k δ) ↔ IsIndexedSubsetSumFree α (k - 1) δ := by
  have hne : rothLempelCode α k δ ≠ ⊥ := rothLempelCode_ne_bot hα (by omega) hk δ
  rw [isMDS_iff_forall_ncard_support_gt hne, finrank_rothLempelCode hα hk δ]
  have hcard_amb : Fintype.card (ι ⊕ Fin 2) = Fintype.card ι + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  rw [hcard_amb]
  constructor
  · intro hmds T hT hsum
    classical
    let f : F[X] := ∏ i ∈ T, (X - C (α i))
    have hf_monic : f.Monic := monic_prod_X_sub_C T α
    have hf_deg : f.natDegree = k - 1 := (natDegree_prod_X_sub_C T α).trans hT
    have hf_mem : f ∈ Polynomial.degreeLT F k := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]
      exact Nat.cast_lt.mpr (by omega)
    let w := rothLempelEvalLinearMap α k δ ⟨f, hf_mem⟩
    have hw_mem : w ∈ rothLempelCode α k δ := by
      rw [← range_rothLempelEvalLinearMap α hk2 δ]; exact ⟨⟨f, hf_mem⟩, rfl⟩
    have hc1 : f.coeff (k - 1) = 1 := by rw [← hf_deg]; exact hf_monic.coeff_natDegree
    have hw_ne : w ≠ 0 := fun h ↦ zero_ne_one ((congrFun h (Sum.inr 0)).symm.trans hc1)
    have hw1_coord : w (Sum.inr 1) = 0 := by
      change rothLempelEvalLinearMap α k δ ⟨f, hf_mem⟩ (Sum.inr 1) = 0
      rw [rothLempelEvalLinearMap_apply_inr_one, hc1, show k - 2 = T.card - 1 by omega,
        coeff_prod_X_sub_C_card_sub_one (by omega) α, hsum]; ring
    let Z : Finset (ι ⊕ Fin 2) := insert (Sum.inr 1) (T.map ⟨Sum.inl, Sum.inl_injective⟩)
    have hZ_card : Z.card = k := by
      dsimp [Z]; rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hT]; omega
    have hsupp_sub : Function.support w ⊆ (Z : Set (ι ⊕ Fin 2))ᶜ := fun c hc hz ↦ by
      rw [Function.mem_support] at hc; rw [Finset.mem_coe, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact hc hw1_coord
      · obtain ⟨i, hiT, rfl⟩ := Finset.mem_map.mp hz
        refine hc ?_; change f.eval (α i) = 0; rw [eval_prod_X_sub_C]
        exact Finset.prod_eq_zero hiT (sub_self (α i))
    have hcompl := Set.ncard_add_ncard_compl (Z : Set (ι ⊕ Fin 2))
    rw [Nat.card_eq_fintype_card, hcard_amb, Set.ncard_coe_finset, hZ_card] at hcompl
    have hncard_le := (Set.ncard_le_ncard hsupp_sub).trans (by omega : _ ≤ Fintype.card ι + 2 - k)
    have hgt := hmds w hw_mem hw_ne; omega
  · intro hsf w hw hw_ne
    classical
    rw [← range_rothLempelEvalLinearMap α hk2 δ, LinearMap.mem_range] at hw
    obtain ⟨⟨f, hf⟩, rfl⟩ := hw
    have hf_ne : f ≠ 0 := fun h ↦ hw_ne (by
      have hsub : (⟨f, hf⟩ : Polynomial.degreeLT F k) = 0 := Subtype.ext h
      rw [hsub, map_zero])
    have hf_deg := (Polynomial.natDegree_lt_iff_degree_lt hf_ne).mpr (Polynomial.mem_degreeLT.mp hf)
    let Z_ι : Finset ι := Finset.univ.filter fun i ↦ f.eval (α i) = 0
    have hdvd : (∏ i ∈ Z_ι, (X - C (α i))) ∣ f :=
      prod_X_sub_C_dvd_of_eval_eq_zero hα.injOn (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    have hZ_le_deg : Z_ι.card ≤ f.natDegree := by
      rw [← natDegree_prod_X_sub_C Z_ι α]; exact Polynomial.natDegree_le_of_dvd hdvd hf_ne
    let Z : Finset (ι ⊕ Fin 2) :=
      Finset.univ.filter fun c ↦ rothLempelEvalLinearMap α k δ ⟨f, hf⟩ c = 0
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ι ⊕ Fin 2)))
      (fun c ↦ rothLempelEvalLinearMap α k δ ⟨f, hf⟩ c = 0)
    rw [Finset.card_univ, hcard_amb] at hpart
    have hsupp_eq : (Function.support (rothLempelEvalLinearMap α k δ ⟨f, hf⟩)).ncard =
        (Finset.univ.filter fun c ↦ ¬ rothLempelEvalLinearMap α k δ ⟨f, hf⟩ c = 0).card := by
      rw [← hammingNorm_eq_ncard_support]; rfl
    change Z.card +
      (Finset.univ.filter fun c ↦ ¬ rothLempelEvalLinearMap α k δ ⟨f, hf⟩ c = 0).card =
      Fintype.card ι + 2 at hpart
    rw [← hsupp_eq] at hpart
    have hZ_split : Z.card = Z_ι.card + (if f.coeff (k - 1) = 0 then 1 else 0) +
        (if f.coeff (k - 2) + δ * f.coeff (k - 1) = 0 then 1 else 0) := by
      simp only [Z, Z_ι, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_two,
        rothLempelEvalLinearMap_apply_inl, rothLempelEvalLinearMap_apply_inr_zero,
        rothLempelEvalLinearMap_apply_inr_one, add_assoc]
    by_contra hnot_gt
    have hZ_ge : k ≤ Z.card := by omega
    have hlead : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    by_cases hc1 : f.coeff (k - 1) = 0
    · have hne1 : f.natDegree ≠ k - 1 := fun h ↦ hlead (h ▸ hc1)
      by_cases hc2 : f.coeff (k - 2) + δ * f.coeff (k - 1) = 0
      · have hc2' : f.coeff (k - 2) = 0 := by simpa [hc1] using hc2
        have hne2 : f.natDegree ≠ k - 2 := fun h ↦ hlead (h ▸ hc2')
        have hZ2 : Z.card = Z_ι.card + 2 := by simp [hc1, hc2'] at hZ_split; omega
        omega
      · have hc2_ne : f.coeff (k - 2) ≠ 0 := fun h ↦ hc2 (by simp [h, hc1])
        have hZ1 : Z.card = Z_ι.card + 1 := by simp [hc1, hc2_ne] at hZ_split; omega
        omega
    · by_cases hc2 : f.coeff (k - 2) + δ * f.coeff (k - 1) = 0
      · have hZ1 : Z.card = Z_ι.card + 1 := by simp [hc1, hc2] at hZ_split; omega
        have hZ_eq : Z_ι.card = k - 1 := by omega
        have hdeg_eq : f.natDegree = k - 1 := by omega
        obtain ⟨q, hfq⟩ := hdvd
        have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hfq ▸ hf_ne)
        let P := ∏ i ∈ Z_ι, (X - C (α i))
        have hP_monic : P.Monic := monic_prod_X_sub_C Z_ι α
        have hP_deg : P.natDegree = k - 1 := (natDegree_prod_X_sub_C Z_ι α).trans hZ_eq
        have hq_deg : q.natDegree = 0 := by
          have hmul_deg := Polynomial.natDegree_mul hP_monic.ne_zero hq_ne
          change (P * q).natDegree = P.natDegree + q.natDegree at hmul_deg
          rw [← hfq, hdeg_eq, hP_deg] at hmul_deg; omega
        obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hq_deg
        have hc_ne : c ≠ 0 := fun h ↦ hq_ne (by simp [h])
        have hf_c : f = C c * P := by rw [hfq, mul_comm]
        have hf_c1 : f.coeff (k - 1) = c := by
          rw [hf_c, Polynomial.coeff_C_mul, ← hP_deg, hP_monic.coeff_natDegree, mul_one]
        have hf_c2 : f.coeff (k - 2) = c * (- ∑ i ∈ Z_ι, α i) := by
          rw [hf_c, Polynomial.coeff_C_mul, show k - 2 = Z_ι.card - 1 by omega,
            coeff_prod_X_sub_C_card_sub_one (by omega) α]
        rw [hf_c1, hf_c2] at hc2
        have hmul0 : c * (δ - ∑ i ∈ Z_ι, α i) = 0 :=
          (by ring : c * (δ - ∑ i ∈ Z_ι, α i) = c * -∑ i ∈ Z_ι, α i + δ * c).trans hc2
        exact hsf Z_ι hZ_eq (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hc_ne)).symm
      · have hZ0 : Z.card = Z_ι.card := by rw [hZ_split]; simp [hc1, hc2]
        omega

/-- `Finset`-image version of `isMDS_rothLempelCode_iff`. -/
theorem isMDS_rothLempelCode_iff_subsetSumFree [DecidableEq F] {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card ι + 2) (δ : F) :
    IsMDS (rothLempelCode α k δ) ↔
      IsSubsetSumFree (Finset.univ.image α) (k - 1) δ := by
  rw [isMDS_rothLempelCode_iff hα hk2 hk δ, isSubsetSumFree_image_univ_iff hα]

/-- MDS characterization for the `Fin (n + 2)`-indexed code `rothLempelFinCode`. -/
theorem isMDS_rothLempelFinCode_iff [DecidableEq F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n + 2) (δ : F) :
    IsMDS (rothLempelFinCode α k δ) ↔ IsIndexedSubsetSumFree α (k - 1) δ := by
  rw [rothLempelFinCode_eq_reindex, isMDS_reindex_iff,
    isMDS_rothLempelCode_iff hα hk2 (by simpa using hk) δ]

/-- Exact minimum Hamming distance `Fintype.card ι + 3 - k` of an MDS Roth–Lempel code. -/
theorem hammingMinDist_rothLempelCode_of_isIndexedSubsetSumFree [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk2 : 2 ≤ k)
    (hk : k ≤ Fintype.card ι + 2) {δ : F} (hsf : IsIndexedSubsetSumFree α (k - 1) δ) :
    (rothLempelCode α k δ : Set (ι ⊕ Fin 2 → F)).hammingMinDist = Fintype.card ι + 3 - k := by
  have hmds := (isMDS_rothLempelCode_iff hα hk2 hk δ).mpr hsf
  rw [hmds.hammingMinDist_eq, finrank_rothLempelCode hα hk δ, Fintype.card_sum, Fintype.card_fin]
  omega

/-- **Roth–Lempel subfield MDS construction**: if `α : ι → F` is injective with values in a
subfield `K : Subfield F` and `δ ∉ K`, then `rothLempelCode α k δ` is MDS. -/
theorem isMDS_rothLempelCode_of_mem_subfield [DecidableEq F] {α : ι → F}
    (hα : Function.Injective α) (K : Subfield F) (hαK : ∀ i : ι, α i ∈ K)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card ι + 2) {δ : F} (hδ : δ ∉ K) :
    IsMDS (rothLempelCode α k δ) :=
  (isMDS_rothLempelCode_iff hα hk2 hk δ).mpr
    (isIndexedSubsetSumFree_of_mem_subfield K hαK (k - 1) hδ)

/-- **Roth–Lempel field-extension MDS construction**: for any `φ : L →+* F`, injective
`α₀ : ι → L`, `2 ≤ k ≤ Fintype.card ι + 2`, and `δ ∈ F \ Set.range φ`,
`rothLempelCode (fun i ↦ φ (α₀ i)) k δ` is MDS. -/
theorem isMDS_rothLempelCode_map_of_notMem_range {L : Type*} [Field L] [DecidableEq F]
    (φ : L →+* F) {α₀ : ι → L} (hα₀ : Function.Injective α₀)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card ι + 2) {δ : F} (hδ : δ ∉ Set.range φ) :
    IsMDS (rothLempelCode (fun i ↦ φ (α₀ i)) k δ) :=
  (isMDS_rothLempelCode_iff (φ.injective.comp hα₀) hk2 hk δ).mpr
    (isIndexedSubsetSumFree_map_of_notMem_range φ α₀ (k - 1) hδ)

end MDSCharacterization

/-! ### Non-GRS / Non-Reed–Solomon theorem for Roth–Lempel codes -/

section NonGRS

variable {F ι : Type*} [Field F]

private lemma not_coord_eq_mul_rothLempelMatrix {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk3 : 3 ≤ k) (δ : F) {p₁ p₂ : ι ⊕ Fin 2} (hp : p₁ ≠ p₂) (a : F) :
    ¬ ∀ r : Fin k, rothLempelMatrix α k δ r p₁ = a * rothLempelMatrix α k δ r p₂ := by
  intro hrow
  have hr₀ := hrow ⟨0, by omega⟩; have hr₁ := hrow ⟨1, by omega⟩
  have hr₂ := hrow ⟨k - 2, by omega⟩; have hr₃ := hrow ⟨k - 1, by omega⟩
  have h01 : (0 : ℕ) ≠ k - 1 := by omega
  have h02 : (0 : ℕ) ≠ k - 2 := by omega
  have h21 : k - 2 ≠ k - 1 := by omega
  rcases p₁ with i₁ | j₁
  · rcases p₂ with i₂ | j₂
    · simp only [rothLempelMatrix_apply_inl, pow_zero, pow_one, mul_one] at hr₀ hr₁
      exact hp (congrArg Sum.inl (hα (hr₁.trans (by rw [← hr₀, one_mul]))))
    · rcases fin_two_eq_zero_or_one j₂ with rfl | rfl <;>
        simp [h01, h02] at hr₀
  · rcases fin_two_eq_zero_or_one j₁ with rfl | rfl
    · rcases p₂ with i₂ | j₂
      · simp [h01] at hr₀; simp [← hr₀] at hr₃
      · rcases fin_two_eq_zero_or_one j₂ with rfl | rfl
        · exact hp rfl
        · simp [h21] at hr₂; simp [← hr₂] at hr₃
    · rcases p₂ with i₂ | j₂
      · simp [h01, h02] at hr₀; simp [← hr₀, h21] at hr₂
      · rcases fin_two_eq_zero_or_one j₂ with rfl | rfl
        · simp [h21] at hr₂
        · exact hp rfl

/-- When `3 ≤ k` and `α : ι → F` is injective, no two distinct coordinates of
`rothLempelCode α k δ` satisfy a nontrivial scalar proportionality across all codewords. -/
theorem not_exists_coord_smul_rothLempelCode {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk3 : 3 ≤ k) (δ : F) {p₁ p₂ : ι ⊕ Fin 2} (hp : p₁ ≠ p₂) (c₁ c₂ : F)
    (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ¬ ∀ w ∈ rothLempelCode α k δ, c₁ * w p₁ = c₂ * w p₂ := by
  intro hall
  have hrow : ∀ r : Fin k, c₁ * rothLempelMatrix α k δ r p₁ =
      c₂ * rothLempelMatrix α k δ r p₂ := fun r ↦
    hall _ (by rw [rothLempelCode_def]; exact Matrix.row_mem_generatedBy _ r)
  rcases hc with hc₁ | hc₂
  · exact not_coord_eq_mul_rothLempelMatrix hα hk3 δ hp (c₁⁻¹ * c₂) fun r ↦
      mul_left_cancel₀ hc₁ <| by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc₁, one_mul, hrow r]
  · exact not_coord_eq_mul_rothLempelMatrix hα hk3 δ hp.symm (c₂⁻¹ * c₁) fun r ↦
      mul_left_cancel₀ hc₂ <| by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc₂, one_mul, ← hrow r]

private lemma eval_linear_around {q : F[X]} (hq : q.natDegree ≤ 1) (b y : F) :
    q.eval y = q.coeff 1 * (y - b) + q.eval b := by
  have hq_eq : q = C (q.coeff 1) * X + C (q.coeff 0) := by
    ext m; rcases m with _ | _ | m; · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 2)]
  have hy : q.eval y = q.coeff 1 * y + q.coeff 0 := by conv_lhs => rw [hq_eq]; simp
  have hb : q.eval b = q.coeff 1 * b + q.coeff 0 := by conv_lhs => rw [hq_eq]; simp
  rw [hy, hb]; ring

private lemma exists_quadratic_around {q : F[X]} (hq : q.natDegree ≤ 2) (b : F) :
    ∃ d₂ d₁ d₀ : F, ∀ y : F, q.eval y = d₂ * (y - b) ^ 2 + d₁ * (y - b) + d₀ := by
  have hq_eq : q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    ext m; rcases m with _ | _ | _ | m
    · simp
    · simp
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 3)]
  refine ⟨q.coeff 2, 2 * q.coeff 2 * b + q.coeff 1,
    q.coeff 2 * b ^ 2 + q.coeff 1 * b + q.coeff 0, fun y ↦ ?_⟩
  conv_lhs => rw [hq_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]; ring

private lemma mobius_recip_poly_props {k : ℕ} (hk1 : 1 ≤ k) (g : F[X])
    (hg : g ∈ Polynomial.degreeLT F k) (γ : F) :
    ∃ h ∈ Polynomial.degreeLT F k,
      h.coeff (k - 1) = g.eval γ ∧ h.eval 0 = g.coeff (k - 1) ∧
      ∀ y : F, y ≠ γ → (y - γ) ^ (k - 1) * h.eval ((y - γ)⁻¹) = g.eval y := by
  let g₁ : F[X] := g.comp (X + C γ)
  have hg_lt : g.natDegree < k := by
    by_cases hg0 : g = 0; · simp [hg0]; omega
    exact (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg)
  have hg₁_top : g₁.coeff (k - 1) = g.coeff (k - 1) := by
    have hg₁_eq : g₁ = ∑ r ∈ Finset.range k, C (g.coeff r) * (X + C γ) ^ r := by
      dsimp [g₁]; conv_lhs => rw [Polynomial.as_sum_range' g k hg_lt]
      simp [Polynomial.sum_comp]
    rw [hg₁_eq, Polynomial.finsetSum_coeff]
    have hsum : (∑ r ∈ Finset.range k, (C (g.coeff r) * (X + C γ) ^ r).coeff (k - 1)) =
        ∑ r ∈ Finset.range k, if r = k - 1 then g.coeff (k - 1) else 0 :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Polynomial.coeff_C_mul]
        have hr_lt : r < k := Finset.mem_range.mp hr
        have hdeg : ((X + C γ : F[X]) ^ r).natDegree = r := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        by_cases h : r = k - 1
        · subst h
          have htop : ((X + C γ : F[X]) ^ (k - 1)).coeff (k - 1) = 1 := by
            simpa [hdeg] using ((Polynomial.monic_X_add_C γ).pow (k - 1)).coeff_natDegree
          simp [htop]
        · have hzero : ((X + C γ : F[X]) ^ r).coeff (k - 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)
          simp [h, hzero]
    rw [hsum]; simp [show k - 1 < k by omega]
  have hg₁_deg : g₁ ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT]
    by_cases hg0 : g = 0; · simp [g₁, hg0]
    refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
    have hcomp := Polynomial.natDegree_comp_le (p := g) (q := X + C γ)
    rw [Polynomial.natDegree_X_add_C, mul_one] at hcomp; exact hcomp.trans_lt hg_lt
  let h : F[X] := ∑ r : Fin k, C (g₁.coeff r) * X ^ (k - 1 - (r : ℕ))
  refine ⟨h, Submodule.sum_mem _ fun r _ ↦ Polynomial.mem_degreeLT.mpr
    ((Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr (by omega))), ?_, ?_, ?_⟩
  · dsimp [h]; rw [Polynomial.finsetSum_coeff]
    let r₀ : Fin k := ⟨0, by omega⟩
    have hsum : (∑ r : Fin k, (C (g₁.coeff r) * X ^ (k - 1 - (r : ℕ))).coeff (k - 1)) =
        ∑ r : Fin k, if r = r₀ then g₁.coeff 0 else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hr : r = r₀; · subst hr; simp [r₀]
        have hv : (r : ℕ) ≠ 0 := fun heq ↦ hr (Fin.ext heq)
        simp [hr, show k - 1 ≠ k - 1 - (r : ℕ) by omega]
    rw [hsum]; simp [g₁, Polynomial.coeff_zero_eq_eval_zero]
  · dsimp only [h]; rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    let r₁ : Fin k := ⟨k - 1, by omega⟩
    have hsum : (∑ r : Fin k, (C (g₁.coeff r) * X ^ (k - 1 - (r : ℕ))).eval (0 : F)) =
        ∑ r : Fin k, if r = r₁ then g₁.coeff (k - 1) else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        by_cases hr : r = r₁; · subst hr; simp [r₁]
        have hv : (r : ℕ) ≠ k - 1 := fun heq ↦ hr (Fin.ext heq)
        simp [hr, zero_pow (by omega : k - 1 - (r : ℕ) ≠ 0)]
    rw [hsum]; simp [hg₁_top]
  · intro y hy
    set z : F := y - γ
    have hz : z ≠ 0 := sub_ne_zero.mpr hy
    dsimp only [h]; rw [← Polynomial.coe_evalRingHom z⁻¹, map_sum, Finset.mul_sum]
    simp only [Polynomial.coe_evalRingHom]
    have hsum : (∑ r : Fin k, z ^ (k - 1) *
        (C (g₁.coeff r) * X ^ (k - 1 - (r : ℕ))).eval z⁻¹) =
        ∑ r : Fin k, g₁.coeff r * z ^ (r : ℕ) :=
      Finset.sum_congr rfl fun r _ ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hz_split : z ^ (k - 1) = z ^ (r : ℕ) * z ^ (k - 1 - (r : ℕ)) := by
          rw [← pow_add, show (r : ℕ) + (k - 1 - (r : ℕ)) = k - 1 by omega]
        have hpow : z ^ (k - 1) * (z⁻¹) ^ (k - 1 - (r : ℕ)) = z ^ (r : ℕ) := by
          rw [hz_split, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
        calc z ^ (k - 1) * (g₁.coeff r * (z⁻¹) ^ (k - 1 - (r : ℕ)))
            = g₁.coeff r * (z ^ (k - 1) * (z⁻¹) ^ (k - 1 - (r : ℕ))) := by ring
          _ = g₁.coeff r * z ^ (r : ℕ) := by rw [hpow]
    have hev : g₁.eval z = ∑ r : Fin k, g₁.coeff r * z ^ (r : ℕ) := by
      rw [Polynomial.eval_eq_sum_degreeLTEquiv hg₁_deg]; rfl
    rw [hsum, ← hev]; simp [g₁, z]

private lemma exists_infinity_normalized_grs {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk3 : 3 ≤ k) (δ : F) {β : ι ⊕ Fin 2 → Option F} {v : ι ⊕ Fin 2 → Fˣ}
    (hgen : (Matrix.of fun (r : Fin k) p ↦
        (v p : F) * Option.elim (β p) (if (r : ℕ) = k - 1 then 1 else 0)
          (fun b ↦ b ^ (r : ℕ))).generatedBy = rothLempelCode α k δ) :
    ∃ (b_inl : ι → F) (b₁ : F) (u_inl : ι → Fˣ) (u₀ u₁ : Fˣ),
      Function.Injective b_inl ∧ (∀ i : ι, b_inl i ≠ b₁) ∧
      ∀ f ∈ Polynomial.degreeLT F k, ∃ h ∈ Polynomial.degreeLT F k,
        f.coeff (k - 1) = (u₀ : F) * h.coeff (k - 1) ∧
        f.coeff (k - 2) + δ * f.coeff (k - 1) = (u₁ : F) * h.eval b₁ ∧
        ∀ i : ι, f.eval (α i) = (u_inl i : F) * h.eval (b_inl i) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  let G : Matrix (Fin k) (ι ⊕ Fin 2) F := Matrix.of fun (r : Fin k) p ↦
    (v p : F) * Option.elim (β p) (if (r : ℕ) = k - 1 then 1 else 0) (fun b ↦ b ^ (r : ℕ))
  change G.generatedBy = rothLempelCode α k δ at hgen
  have hβ_inj : Function.Injective β := fun p₁ p₂ hp_eq ↦ by
    by_contra hp_ne
    refine not_exists_coord_smul_rothLempelCode hα hk3 δ hp_ne (v p₂ : F) (v p₁ : F)
      (Or.inl (Units.ne_zero _)) fun w hw ↦ ?_
    rw [← hgen, Matrix.mem_generatedBy_iff] at hw; obtain ⟨a, rfl⟩ := hw
    simp only [Matrix.vecMul_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      change (v p₂ : F) * (a r * G r p₁) = (v p₁ : F) * (a r * G r p₂)
      simp only [G, Matrix.of_apply, hp_eq]; ring
  have hmem_G : ∀ w ∈ rothLempelCode α k δ, ∃ g ∈ Polynomial.degreeLT F k, ∀ p : ι ⊕ Fin 2,
      w p = (v p : F) * Option.elim (β p) (g.coeff (k - 1)) (fun y ↦ g.eval y) := by
    intro w hw; rw [← hgen, Matrix.mem_generatedBy_iff] at hw; obtain ⟨a, rfl⟩ := hw
    let g := (Polynomial.degreeLTEquiv F k).symm a
    have ha_coeff : ∀ r : Fin k, a r = g.1.coeff r := fun r ↦
      (congrFun (LinearEquiv.apply_symm_apply (Polynomial.degreeLTEquiv F k) a) r).symm
    refine ⟨g.1, g.2, fun p ↦ ?_⟩
    rw [Matrix.vecMul_apply, dotProduct]
    cases hβp : β p with
    | none =>
      let r₁ : Fin k := ⟨k - 1, by omega⟩
      have hsum : (∑ r : Fin k, a r * G.col p r) =
          ∑ r : Fin k, if r = r₁ then (v p : F) * g.1.coeff (k - 1) else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          change a r * G r p = _
          simp only [G, Matrix.of_apply, hβp, Option.elim_none, ha_coeff r]
          by_cases hr : r = r₁; · subst hr; simp [r₁, mul_comm]
          simp [hr, show (r : ℕ) ≠ k - 1 from fun heq ↦ hr (Fin.ext heq)]
      rw [hsum]; simp
    | some y =>
      rw [Option.elim_some, Polynomial.eval_eq_sum_degreeLTEquiv g.2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        change a r * G r p = (v p : F) * (g.1.coeff r * y ^ (r : ℕ))
        simp only [G, Matrix.of_apply, hβp, Option.elim_some, ha_coeff r]; ring
  cases hβ0 : β (Sum.inr 0) with
  | none =>
    have h_some : ∀ p : ι ⊕ Fin 2, p ≠ Sum.inr 0 → ∃ y : F, β p = some y := fun p hp ↦ by
      cases hβp : β p with
      | none => exact absurd (hβ_inj (hβp.trans hβ0.symm)) hp
      | some y => exact ⟨y, rfl⟩
    choose b_inl hb_inl using fun i : ι ↦ h_some (Sum.inl i) (by simp)
    obtain ⟨b₁, hb₁⟩ := h_some (Sum.inr 1) (by simp)
    refine ⟨b_inl, b₁, fun i ↦ v (Sum.inl i), v (Sum.inr 0), v (Sum.inr 1),
      fun i₁ i₂ hi ↦ Sum.inl_injective (hβ_inj (by rw [hb_inl, hb_inl, hi])),
      fun i hi ↦ Sum.inl_ne_inr (hβ_inj ((hb_inl i).trans ((congrArg some hi).trans hb₁.symm))),
      fun f hf ↦ ?_⟩
    have hw_mem : rothLempelEvalLinearMap α k δ ⟨f, hf⟩ ∈ rothLempelCode α k δ := by
      rw [← range_rothLempelEvalLinearMap α hk2 δ]; exact ⟨⟨f, hf⟩, rfl⟩
    obtain ⟨g, hg, hgw⟩ := hmem_G _ hw_mem
    exact ⟨g, hg, by simpa [hβ0] using hgw (Sum.inr 0),
      by simpa [hb₁] using hgw (Sum.inr 1), fun i ↦ by simpa [hb_inl i] using hgw (Sum.inl i)⟩
  | some γ =>
    classical
    let toPt : ι ⊕ Fin 2 → F := fun p ↦ Option.elim (β p) 0 fun y ↦ (y - γ)⁻¹
    let toUnit : ι ⊕ Fin 2 → Fˣ := fun p ↦ Option.elim (β p) (v p) fun y ↦
      if hy : y = γ then 1
      else v p * Units.mk0 ((y - γ) ^ (k - 1)) (pow_ne_zero _ (sub_ne_zero.mpr hy))
    have htoPt_inj : ∀ p₁ p₂ : ι ⊕ Fin 2, p₁ ≠ Sum.inr 0 → p₂ ≠ Sum.inr 0 →
        toPt p₁ = toPt p₂ → p₁ = p₂ := fun p₁ p₂ hp₁ hp₂ heq ↦ by
      dsimp [toPt] at heq
      cases h₁ : β p₁ <;> cases h₂ : β p₂
      · exact hβ_inj (h₁.trans h₂.symm)
      · rename_i y₂; rw [h₁, h₂] at heq
        exact absurd heq.symm (inv_ne_zero (sub_ne_zero.mpr fun h ↦
          hp₂ (hβ_inj (by rw [h₂, h, hβ0]))))
      · rename_i y₁; rw [h₁, h₂] at heq
        exact absurd heq (inv_ne_zero (sub_ne_zero.mpr fun h ↦
          hp₁ (hβ_inj (by rw [h₁, h, hβ0]))))
      · rw [h₁, h₂] at heq
        exact hβ_inj (by rw [h₁, h₂, sub_left_inj.mp (inv_injective heq)])
    refine ⟨fun i ↦ toPt (Sum.inl i), toPt (Sum.inr 1),
      fun i ↦ toUnit (Sum.inl i), v (Sum.inr 0), toUnit (Sum.inr 1),
      fun i₁ i₂ hi ↦ Sum.inl_injective (htoPt_inj _ _ (by simp) (by simp) hi),
      fun i hi ↦ absurd (htoPt_inj _ _ (by simp) (by simp) hi) (by simp), fun f hf ↦ ?_⟩
    have hw_mem : rothLempelEvalLinearMap α k δ ⟨f, hf⟩ ∈ rothLempelCode α k δ := by
      rw [← range_rothLempelEvalLinearMap α hk2 δ]; exact ⟨⟨f, hf⟩, rfl⟩
    obtain ⟨g, hg, hgw⟩ := hmem_G _ hw_mem
    obtain ⟨h, hh, hh_top, hh_zero, hh_inv⟩ := mobius_recip_poly_props hk1 g hg γ
    have heval_pt : ∀ p : ι ⊕ Fin 2, p ≠ Sum.inr 0 →
        rothLempelEvalLinearMap α k δ ⟨f, hf⟩ p = (toUnit p : F) * h.eval (toPt p) := by
      intro p hp; have hgp := hgw p; dsimp [toUnit, toPt]
      cases hβp : β p with
      | none => simpa [hβp, hh_zero] using hgp
      | some y =>
        have hy : y ≠ γ := fun heq ↦ hp (hβ_inj (by rw [hβp, heq, hβ0]))
        simp only [Option.elim_some, hy, ↓reduceDIte, Units.val_mul, Units.val_mk0]
        rw [hgp, hβp, Option.elim_some, mul_assoc, hh_inv y hy]
    exact ⟨h, hh, by simpa [hβ0, hh_top] using hgw (Sum.inr 0),
      heval_pt (Sum.inr 1) (by simp), fun i ↦ heval_pt (Sum.inl i) (by simp)⟩

private lemma natDegree_le_sub_two_of_top_zero {k : ℕ} {p : F[X]}
    (hp : p ∈ Polynomial.degreeLT F k) (hp0 : p ≠ 0) (hc : p.coeff (k - 1) = 0) :
    p.natDegree ≤ k - 2 := by
  have hlt := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.mem_degreeLT.mp hp)
  have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hne : p.natDegree ≠ k - 1 := fun h ↦ hlead (h ▸ hc)
  omega

/-- **Roth–Lempel non-GRS / non-projective-Vandermonde theorem**: for any field `F`, finite index
type `ι` with `k + 1 ≤ Fintype.card ι`, dimension `3 ≤ k`, injective locus `α : ι → F`, and any
`δ : F`, `rothLempelCode α k δ` never equals the row space of any weighted projective Vandermonde
matrix over `Option F`. -/
theorem not_exists_projectiveVandermonde_eq_rothLempelCode [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk3 : 3 ≤ k)
    (hcard : k + 1 ≤ Fintype.card ι) (δ : F) :
    ¬ ∃ (β : ι ⊕ Fin 2 → Option F) (v : ι ⊕ Fin 2 → Fˣ),
      (Matrix.of fun (r : Fin k) p ↦
        (v p : F) * Option.elim (β p) (if (r : ℕ) = k - 1 then 1 else 0)
          (fun b ↦ b ^ (r : ℕ))).generatedBy = rothLempelCode α k δ := by
  rintro ⟨β, v, hgen⟩
  classical
  obtain ⟨b_inl, b₁, u_inl, u₀, u₁, hb_inj, hb_ne, hnorm⟩ :=
    exists_infinity_normalized_grs hα hk3 δ hgen
  obtain ⟨T, -, hT_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset ι)) (by rw [Finset.card_univ]; omega : k - 3 ≤ _)
  let P_T : F[X] := ∏ t ∈ T, (X - C (α t))
  let Q_T : F[X] := ∏ t ∈ T, (X - C (b_inl t))
  have hP_monic : P_T.Monic := monic_prod_X_sub_C T α
  have hQ_monic : Q_T.Monic := monic_prod_X_sub_C T b_inl
  have hP_deg : P_T.natDegree = k - 3 := (natDegree_prod_X_sub_C T α).trans hT_card
  have hQ_deg : Q_T.natDegree = k - 3 := (natDegree_prod_X_sub_C T b_inl).trans hT_card
  have hQ_b1_ne : Q_T.eval b₁ ≠ 0 := by
    rw [eval_prod_X_sub_C]
    exact Finset.prod_ne_zero_iff.mpr fun t _ ↦ sub_ne_zero.mpr (hb_ne t).symm
  have h_compl_card : 4 ≤ (Finset.univ \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hT_card]; omega
  obtain ⟨i_wit, hi_wit⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ T).card)
  have hP_ne_outside : ∀ i ∈ Finset.univ \ T, P_T.eval (α i) ≠ 0 := fun i hi ↦ by
    have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
    rw [eval_prod_X_sub_C]
    exact Finset.prod_ne_zero_iff.mpr fun t ht ↦ sub_ne_zero.mpr fun heq ↦ hiT (hα heq ▸ ht)
  have hdvd_Q : ∀ p h : F[X],
      (∀ i : ι, (p * P_T).eval (α i) = (u_inl i : F) * h.eval (b_inl i)) → Q_T ∣ h :=
    fun p h heval ↦ prod_X_sub_C_dvd_of_eval_eq_zero hb_inj.injOn fun t ht ↦ by
      have ht_eq := heval t
      have hP0 : P_T.eval (α t) = 0 := by
        rw [eval_prod_X_sub_C]; exact Finset.prod_eq_zero ht (sub_self _)
      simp only [Polynomial.eval_mul, hP0, mul_zero] at ht_eq
      exact (Units.mul_right_eq_zero (u_inl t)).mp ht_eq.symm
  have hf₀_mem : P_T ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]
    exact Nat.cast_lt.mpr (by omega)
  obtain ⟨h₀, hh₀_mem, hh₀_c1, hh₀_b1, hh₀_inl⟩ := hnorm P_T hf₀_mem
  have hP_c1 : P_T.coeff (k - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hP_c2 : P_T.coeff (k - 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hh₀_ne : h₀ ≠ 0 := fun h0 ↦ hP_ne_outside i_wit hi_wit (by simpa [h0] using hh₀_inl i_wit)
  have hh₀_deg : h₀.natDegree ≤ k - 2 := natDegree_le_sub_two_of_top_zero hh₀_mem hh₀_ne
    ((Units.mul_right_eq_zero u₀).mp (by simpa [hP_c1] using hh₀_c1.symm))
  obtain ⟨q₀, hh₀_eq⟩ := hdvd_Q 1 h₀ (by simpa using hh₀_inl)
  have hq₀_ne : q₀ ≠ 0 := right_ne_zero_of_mul (hh₀_eq ▸ hh₀_ne)
  have hq₀_b1 : q₀.eval b₁ = 0 := by
    have hb1 : h₀.eval b₁ = 0 :=
      (Units.mul_right_eq_zero u₁).mp (by simpa [hP_c1, hP_c2] using hh₀_b1.symm)
    rw [hh₀_eq, Polynomial.eval_mul] at hb1; exact (mul_eq_zero.mp hb1).resolve_left hQ_b1_ne
  obtain ⟨r₀, hq₀_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hq₀_b1
  have hr₀_ne : r₀ ≠ 0 := right_ne_zero_of_mul (hq₀_eq ▸ hq₀_ne)
  have hr₀_deg : r₀.natDegree = 0 := by
    have hd1 := Polynomial.natDegree_mul hQ_monic.ne_zero hq₀_ne
    have hd2 := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C b₁).ne_zero hr₀_ne
    rw [← hh₀_eq, hQ_deg] at hd1; rw [← hq₀_eq, Polynomial.natDegree_X_sub_C] at hd2; omega
  obtain ⟨c₀, rfl⟩ := Polynomial.natDegree_eq_zero.mp hr₀_deg
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ hr₀_ne (by simp [h])
  let f₁ : F[X] := X * P_T
  have hf₁_monic : f₁.Monic := Polynomial.monic_X.mul hP_monic
  have hf₁_deg : f₁.natDegree = k - 2 := by
    rw [Polynomial.monic_X.natDegree_mul hP_monic, Polynomial.natDegree_X, hP_deg]; omega
  have hf₁_mem : f₁ ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf₁_monic.ne_zero, hf₁_deg]
    exact Nat.cast_lt.mpr (by omega)
  obtain ⟨h₁, hh₁_mem, hh₁_c1, hh₁_b1, hh₁_inl⟩ := hnorm f₁ hf₁_mem
  have hf₁_c1 : f₁.coeff (k - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hf₁_c2 : f₁.coeff (k - 2) = 1 := by rw [← hf₁_deg]; exact hf₁_monic.coeff_natDegree
  have hh₁_b1_ne : h₁.eval b₁ ≠ 0 := fun h0 ↦ by simp [hf₁_c1, hf₁_c2, h0] at hh₁_b1
  have hh₁_ne : h₁ ≠ 0 := fun h0 ↦ hh₁_b1_ne (by simp [h0])
  have hh₁_deg : h₁.natDegree ≤ k - 2 := natDegree_le_sub_two_of_top_zero hh₁_mem hh₁_ne
    ((Units.mul_right_eq_zero u₀).mp (by simpa [hf₁_c1] using hh₁_c1.symm))
  obtain ⟨q₁, hh₁_eq⟩ := hdvd_Q X h₁ hh₁_inl
  have hq₁_ne : q₁ ≠ 0 := right_ne_zero_of_mul (hh₁_eq ▸ hh₁_ne)
  have hq₁_deg : q₁.natDegree ≤ 1 := by
    have hd := Polynomial.natDegree_mul hQ_monic.ne_zero hq₁_ne
    rw [← hh₁_eq, hQ_deg] at hd; omega
  let a₁ : F := q₁.coeff 1
  let a₀ : F := q₁.eval b₁
  have ha₀_ne : a₀ ≠ 0 := fun ha0 ↦ hh₁_b1_ne (by
    rw [hh₁_eq, Polynomial.eval_mul]; dsimp [a₀] at ha0; rw [ha0, mul_zero])
  let f₂ : F[X] := X ^ 2 * P_T
  have hf₂_monic : f₂.Monic := (Polynomial.monic_X_pow 2).mul hP_monic
  have hf₂_deg : f₂.natDegree = k - 1 := by
    rw [(Polynomial.monic_X_pow 2).natDegree_mul hP_monic, Polynomial.natDegree_X_pow, hP_deg]
    omega
  have hf₂_mem : f₂ ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf₂_monic.ne_zero, hf₂_deg]
    exact Nat.cast_lt.mpr (by omega)
  obtain ⟨h₂, hh₂_mem, -, -, hh₂_inl⟩ := hnorm f₂ hf₂_mem
  obtain ⟨q₂, hh₂_eq⟩ := hdvd_Q (X ^ 2) h₂ hh₂_inl
  have hq₂_deg : q₂.natDegree ≤ 2 := by
    by_cases hq₂0 : q₂ = 0; · simp [hq₂0]
    have hh₂_ne : h₂ ≠ 0 := hh₂_eq ▸ mul_ne_zero hQ_monic.ne_zero hq₂0
    have hlt :=
      (Polynomial.natDegree_lt_iff_degree_lt hh₂_ne).mpr (Polynomial.mem_degreeLT.mp hh₂_mem)
    have hd := Polynomial.natDegree_mul hQ_monic.ne_zero hq₂0
    rw [← hh₂_eq, hQ_deg] at hd; omega
  obtain ⟨d₂, d₁, d₀, hq₂_eval⟩ := exists_quadratic_around hq₂_deg b₁
  let R : F[X] :=
    C (c₀ ^ 2 * a₀) * X ^ 3 + C (-c₀ * a₀ * a₁ - d₀ * c₀ ^ 2) * X ^ 2 +
    C (2 * d₀ * c₀ * a₁ - d₁ * a₀ * c₀) * X + C (-d₀ * a₁ ^ 2 + d₁ * a₀ * a₁ - d₂ * a₀ ^ 2)
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    have hc3 : R.coeff 3 = c₀ ^ 2 * a₀ := by
      simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; simp
    rw [h0, Polynomial.coeff_zero] at hc3
    exact mul_ne_zero (pow_ne_zero 2 hc₀_ne) ha₀_ne hc3.symm
  have hR_deg : R.natDegree ≤ 3 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp [show ¬ (m = 3) by omega, show ¬ (m = 2) by omega,
        show ¬ (1 = m) by omega, show ¬ (m = 0) by omega]
  have hR_roots : ∀ i ∈ Finset.univ \ T, R.eval (α i) = 0 := fun i hi ↦ by
    set z : F := b_inl i - b₁
    have h0_eq : P_T.eval (α i) = ((u_inl i : F) * Q_T.eval (b_inl i)) * (c₀ * z) := by
      have heq := hh₀_inl i; rw [hh₀_eq, hq₀_eq] at heq
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at heq
      rw [heq]; ring
    have huQ_ne : (u_inl i : F) * Q_T.eval (b_inl i) ≠ 0 := fun h0 ↦
      hP_ne_outside i hi (by rw [h0_eq, h0, zero_mul])
    have h1_eq : (c₀ * α i - a₁) * z = a₀ := by
      have heq := hh₁_inl i; rw [hh₁_eq] at heq
      simp only [f₁, Polynomial.eval_mul, Polynomial.eval_X,
        eval_linear_around hq₁_deg b₁ (b_inl i), h0_eq] at heq
      have hcancel : α i * (c₀ * z) = a₁ * z + a₀ := mul_left_cancel₀ huQ_ne (by
        calc ((u_inl i : F) * Q_T.eval (b_inl i)) * (α i * (c₀ * z))
            = α i * ((u_inl i : F) * Q_T.eval (b_inl i) * (c₀ * z)) := by ring
          _ = (u_inl i : F) * (Q_T.eval (b_inl i) * (a₁ * z + a₀)) := heq
          _ = ((u_inl i : F) * Q_T.eval (b_inl i)) * (a₁ * z + a₀) := by ring)
      calc (c₀ * α i - a₁) * z = α i * (c₀ * z) - a₁ * z := by ring
        _ = (a₁ * z + a₀) - a₁ * z := by rw [hcancel]
        _ = a₀ := by ring
    have h2_eq : α i ^ 2 * (c₀ * z) = d₂ * z ^ 2 + d₁ * z + d₀ := by
      have heq := hh₂_inl i; rw [hh₂_eq] at heq
      simp only [f₂, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        hq₂_eval (b_inl i), h0_eq] at heq
      exact mul_left_cancel₀ huQ_ne (by
        calc ((u_inl i : F) * Q_T.eval (b_inl i)) * (α i ^ 2 * (c₀ * z))
            = α i ^ 2 * ((u_inl i : F) * Q_T.eval (b_inl i) * (c₀ * z)) := by ring
          _ = (u_inl i : F) * (Q_T.eval (b_inl i) * (d₂ * z ^ 2 + d₁ * z + d₀)) := heq
          _ = ((u_inl i : F) * Q_T.eval (b_inl i)) * (d₂ * z ^ 2 + d₁ * z + d₀) := by ring)
    calc R.eval (α i)
        = c₀ * α i ^ 2 * (c₀ * α i - a₁) * a₀ -
            (d₂ * a₀ ^ 2 + d₁ * a₀ * (c₀ * α i - a₁) + d₀ * (c₀ * α i - a₁) ^ 2) := by
          simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]; ring
      _ = (c₀ * α i - a₁) ^ 2 * (α i ^ 2 * (c₀ * z) - (d₂ * z ^ 2 + d₁ * z + d₀)) := by
          rw [← h1_eq]; ring
      _ = 0 := by rw [h2_eq, sub_self, mul_zero]
  have himg_sub : (Finset.univ \ T).image α ⊆ R.roots.toFinset := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    exact hR_roots i hi
  have hcount : 4 ≤ R.natDegree :=
    calc 4 ≤ (Finset.univ \ T).card := h_compl_card
      _ = ((Finset.univ \ T).image α).card := (Finset.card_image_of_injective _ hα).symm
      _ ≤ R.roots.toFinset.card := Finset.card_le_card himg_sub
      _ ≤ Multiset.card R.roots := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
  omega

/-- **Roth–Lempel `IsNonReedSolomonCode` theorem**: whenever `3 ≤ k`, `k + 1 ≤ Fintype.card ι`,
and `α : ι → F` is injective, `rothLempelCode α k δ` is a non-Reed–Solomon code (not equal to any
extended Generalized Reed–Solomon code `extGrsCode β v k'`). -/
theorem isNonReedSolomonCode_rothLempelCode [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk3 : 3 ≤ k)
    (hcard : k + 1 ≤ Fintype.card ι) (δ : F) :
    IsNonReedSolomonCode (rothLempelCode α k δ) := by
  rw [isNonReedSolomonCode_def, isGeneralizedReedSolomonCode_def]
  rintro ⟨β, v, k', hβ, -, hk', hC⟩
  have hk'_eq : k' = k := by
    rw [← finrank_extGrsCode hβ v hk', ← hC, finrank_rothLempelCode hα (by omega) δ]
  subst hk'_eq
  have hmat : (Matrix.of fun (r : Fin k') p ↦
      (v p : F) * Option.elim (β p) (if (r : ℕ) = k' - 1 then 1 else 0)
        (fun b ↦ b ^ (r : ℕ))) = extGrsVandermonde β v k' := by ext r p; simp
  exact not_exists_projectiveVandermonde_eq_rothLempelCode hα hk3 hcard δ
    ⟨β, v, by rw [hmat, generatedBy_extGrsVandermonde, hC]⟩

/-- `Fin (n + 2)` version of `isNonReedSolomonCode_rothLempelCode`. -/
theorem isNonReedSolomonCode_rothLempelFinCode {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) {k : ℕ} (hk3 : 3 ≤ k)
    (hcard : k + 1 ≤ n) (δ : F) :
    IsNonReedSolomonCode (rothLempelFinCode α k δ) :=
  (isPermutationEquivalent_rothLempelFinCode α k δ).isMonomialEquivalent.isNonReedSolomonCode_iff.2
    (isNonReedSolomonCode_rothLempelCode hα hk3 (by simpa using hcard) δ)

/-- **Monomial inequivalence to Generalized Reed–Solomon codes**: whenever `3 ≤ k`,
`k + 1 ≤ Fintype.card ι`, and `α : ι → F` is injective, `rothLempelCode α k δ` is never
monomially equivalent to any Generalized Reed–Solomon code `grsCode β₀ v₀ k'`. -/
theorem not_isMonomialEquivalent_rothLempelCode_grsCode {κ : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk3 : 3 ≤ k)
    (hcard : k + 1 ≤ Fintype.card ι) (δ : F) (β₀ : κ → F) (v₀ : κ → Fˣ) (k' : ℕ) :
    ¬ IsMonomialEquivalent (rothLempelCode α k δ) (grsCode β₀ v₀ k') := by
  intro hmon
  have hk_le : k ≤ Fintype.card ι + 2 := by omega
  obtain ⟨u, e, hmap⟩ := isMonomialEquivalent_iff.mp hmon.symm
  let b : ι ⊕ Fin 2 → F := fun p ↦ β₀ (e.symm p)
  let v : ι ⊕ Fin 2 → Fˣ := fun p ↦ u (e.symm p) * v₀ (e.symm p)
  have hRL_eq_grs : grsCode b v k' = rothLempelCode α k δ := by
    rw [← hmap]; ext w; rw [Submodule.mem_map_equiv, mem_grsCode, mem_grsCode]
    refine exists_congr fun g ↦ and_congr_right fun _ ↦ ⟨fun hg j ↦ ?_, fun hg p ↦ ?_⟩
    · have hj := hg (e j); rw [monomialEquiv_symm_apply]
      calc (v₀ j : F) * g.eval (β₀ j)
          = (↑(u j)⁻¹ : F) * ((v (e j) : F) * g.eval (b (e j))) := by simp [v, b, ← mul_assoc]
        _ = (↑(u j)⁻¹ : F) * w (e j) := by rw [hj]
    · have hp := hg (e.symm p); rw [monomialEquiv_symm_apply, Equiv.apply_symm_apply] at hp
      calc (v p : F) * g.eval (b p)
          = (u (e.symm p) : F) * ((v₀ (e.symm p) : F) * g.eval (β₀ (e.symm p))) := by
              simp [v, b, mul_assoc]
        _ = (u (e.symm p) : F) * ((↑(u (e.symm p))⁻¹ : F) * w p) := by rw [hp]
        _ = w p := by rw [← mul_assoc, Units.mul_inv, one_mul]
  have hb_inj : Function.Injective b := fun p₁ p₂ hbp ↦ by
    by_contra hp_ne
    refine not_exists_coord_smul_rothLempelCode hα hk3 δ hp_ne (v p₂ : F) (v p₁ : F)
      (Or.inl (Units.ne_zero _)) fun w hw ↦ ?_
    rw [← hRL_eq_grs, mem_grsCode] at hw; obtain ⟨g, -, hgw⟩ := hw
    rw [← hgw p₁, ← hgw p₂, hbp]; ring
  have hk'_eq : k' = k := by
    by_cases hk'_le : k' ≤ Fintype.card (ι ⊕ Fin 2)
    · have hdim := finrank_grsCode hb_inj v hk'_le
      rw [hRL_eq_grs, finrank_rothLempelCode hα hk_le δ] at hdim; exact hdim.symm
    · have htop := grsCode_eq_top_of_card_le hb_inj v (Nat.le_of_not_le hk'_le)
      have hdim : Module.finrank F (grsCode b v k') = Fintype.card ι + 2 := by
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card,
          Fintype.card_sum, Fintype.card_fin]
      rw [hRL_eq_grs, finrank_rothLempelCode hα hk_le δ] at hdim; omega
  subst hk'_eq
  have hcard' : k' ≤ Fintype.card (ι ⊕ Fin 2) := by simp; omega
  exact (isNonReedSolomonCode_def _).mp (isNonReedSolomonCode_rothLempelCode hα hk3 hcard δ)
    (hRL_eq_grs ▸ isGeneralizedReedSolomonCode_grsCode hb_inj v (by omega) hcard')

/-- **Roth–Lempel non-Reed–Solomon theorem**: whenever `3 ≤ k`, `k + 1 ≤ Fintype.card ι`, and
`α : ι → F` is injective, `rothLempelCode α k δ` is never monomially equivalent to any
Reed–Solomon code `reedSolomonCode β₀ k'`. -/
theorem not_isMonomialEquivalent_rothLempelCode_reedSolomonCode {κ : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk3 : 3 ≤ k)
    (hcard : k + 1 ≤ Fintype.card ι) (δ : F) (β₀ : κ → F) (k' : ℕ) :
    ¬ IsMonomialEquivalent (rothLempelCode α k δ) (reedSolomonCode β₀ k') := by
  rw [reedSolomonCode_def]
  exact not_isMonomialEquivalent_rothLempelCode_grsCode hα hk3 hcard δ β₀ 1 k'

/-- `Fin (n + 2)` version of `not_isMonomialEquivalent_rothLempelCode_reedSolomonCode`. -/
theorem not_isMonomialEquivalent_rothLempelFinCode_reedSolomonCode {n : ℕ} {κ : Type*}
    {α : Fin n → F} (hα : Function.Injective α) {k : ℕ} (hk3 : 3 ≤ k)
    (hcard : k + 1 ≤ n) (δ : F) (β₀ : κ → F) (k' : ℕ) :
    ¬ IsMonomialEquivalent (rothLempelFinCode α k δ) (reedSolomonCode β₀ k') := fun hmon ↦
  not_isMonomialEquivalent_rothLempelCode_reedSolomonCode hα hk3 (by simpa using hcard) δ β₀ k'
    ((isPermutationEquivalent_rothLempelFinCode α k δ).symm.isMonomialEquivalent.trans hmon)

end NonGRS

/-! ### Sharpness at `k = 2` and concrete witnesses over `ZMod 7` and `ZMod 5` -/

section SharpnessAndWitnesses

variable {F ι : Type*} [Field F]

/-- **Sharpness of `3 ≤ k` (projective Vandermonde identity at `k = 2`)**: `rothLempelMatrix α 2 δ`
coincides entrywise with the unweighted projective Vandermonde matrix at `k = 2`. -/
theorem rothLempelMatrix_two_eq_projectiveVandermonde (α : ι → F) (δ : F) :
    rothLempelMatrix α 2 δ =
      Matrix.of fun (r : Fin 2) p ↦
        Option.elim
          (Sum.elim (fun i ↦ some (α i)) (fun j : Fin 2 ↦ if j = 0 then none else some δ) p)
          (if (r : ℕ) = 1 then 1 else 0) (fun b ↦ b ^ (r : ℕ)) := by
  ext r (i | j); · simp
  rcases fin_two_eq_zero_or_one j with rfl | rfl <;> fin_cases r <;> simp

private lemma swap_linear_mem_degreeLT (a b : F) :
    C a * X + C b ∈ Polynomial.degreeLT F 2 := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : C a * X + C b = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 2
  rw [← Polynomial.natDegree_lt_iff_degree_lt h0]
  refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
  rcases m with _ | _ | m <;> simp at hm ⊢

private lemma eq_linear_of_mem_degreeLT_two {p : F[X]} (hp : p ∈ Polynomial.degreeLT F 2) :
    p = C (p.coeff 1) * X + C (p.coeff 0) := by
  ext m; rcases m with _ | _ | m; · simp
  · simp
  · have hzero : p.coeff (m + 2) = 0 := by
      by_cases hp0 : p = 0; · simp [hp0]
      have hlt := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.mem_degreeLT.mp hp)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hzero]

private lemma inv_linear_eval {x : F} (hx : x ≠ 0) (a b : F) :
    x * ((C a * X + C b).eval x⁻¹) = b * x + a := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  calc x * (a * x⁻¹ + b) = a * (x * x⁻¹) + b * x := by ring
    _ = b * x + a := by rw [mul_inv_cancel₀ hx]; ring

/-- **Sharpness of `3 ≤ k` (GRS identity at `k = 2`)**: when every `α i ≠ 0` and `δ ≠ 0`,
`rothLempelCode α 2 δ` coincides with the Generalized Reed–Solomon code of degree bound `2` at
the inverted affine locus `Sum.inl i ↦ (α i)⁻¹`, `Sum.inr 0 ↦ 0`, `Sum.inr 1 ↦ δ⁻¹`. -/
theorem rothLempelCode_two_eq_grsCode {α : ι → F} (hα0 : ∀ i : ι, α i ≠ 0)
    {δ : F} (hδ0 : δ ≠ 0) :
    rothLempelCode α 2 δ =
      grsCode (Sum.elim (fun i ↦ (α i)⁻¹) fun j : Fin 2 ↦ if j = 0 then (0 : F) else δ⁻¹)
        (Sum.elim (fun i ↦ Units.mk0 (α i) (hα0 i))
          fun j : Fin 2 ↦ if j = 0 then (1 : Fˣ) else Units.mk0 δ hδ0) 2 := by
  ext w; rw [mem_rothLempelCode (by omega), mem_grsCode]
  constructor
  · rintro ⟨f, hf, hinl, h0, h1⟩
    refine ⟨C (f.coeff 0) * X + C (f.coeff 1), swap_linear_mem_degreeLT _ _, fun p ↦ ?_⟩
    have hf_eq := eq_linear_of_mem_degreeLT_two hf
    rcases p with i | j
    · rw [hinl i, Sum.elim_inl, Sum.elim_inl, Units.val_mk0, inv_linear_eval (hα0 i)]
      conv_rhs => rw [hf_eq]; simp
    · rcases fin_two_eq_zero_or_one j with rfl | rfl
      · simpa using h0.symm
      · simp only [Sum.elim_inr, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Units.val_mk0]
        rw [inv_linear_eval hδ0, h1]; ring
  · rintro ⟨g, hg, hgw⟩
    let f : F[X] := C (g.coeff 0) * X + C (g.coeff 1)
    have hg_eq := eq_linear_of_mem_degreeLT_two hg
    refine ⟨f, swap_linear_mem_degreeLT _ _, fun i ↦ ?_, ?_, ?_⟩
    · rw [← hgw (Sum.inl i), Sum.elim_inl, Sum.elim_inl, Units.val_mk0]
      conv_lhs => rw [hg_eq]
      rw [inv_linear_eval (hα0 i)]; simp [f]
    · rw [← hgw (Sum.inr 0)]; conv_lhs => rw [hg_eq]
      simp [f]
    · rw [← hgw (Sum.inr 1)]
      simp only [Sum.elim_inr, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Units.val_mk0]
      rw [hg_eq, inv_linear_eval hδ0]; simp [f]; ring

/-- At `k = 2`, whenever every `α i ≠ 0` and `δ ≠ 0`, `rothLempelCode α 2 δ` is monomially
equivalent to an unweighted Reed–Solomon code of dimension `2`. -/
theorem isMonomialEquivalent_rothLempelCode_two_reedSolomonCode
    {α : ι → F} (hα0 : ∀ i : ι, α i ≠ 0) {δ : F} (hδ0 : δ ≠ 0) :
    IsMonomialEquivalent (rothLempelCode α 2 δ)
      (reedSolomonCode
        (Sum.elim (fun i ↦ (α i)⁻¹) fun j : Fin 2 ↦ if j = 0 then (0 : F) else δ⁻¹) 2) := by
  rw [rothLempelCode_two_eq_grsCode hα0 hδ0]
  exact isMonomialEquivalent_grsCode_reedSolomonCode _ _ 2

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete evaluation locus `![0, 1, 2, 4] : Fin 4 → ZMod 7`, whose pairwise sums over
distinct indices are `{1, 2, 3, 4, 5, 6}` and therefore avoid `0 ∈ ZMod 7`. -/
def rothLempelZModSevenLocus : Fin 4 → ZMod 7 := ![0, 1, 2, 4]

theorem rothLempelZModSevenLocus_def :
    rothLempelZModSevenLocus = (![0, 1, 2, 4] : Fin 4 → ZMod 7) := (rfl)

theorem injective_rothLempelZModSevenLocus :
    Function.Injective rothLempelZModSevenLocus := by decide

theorem isIndexedSubsetSumFree_rothLempelZModSevenLocus_zero :
    IsIndexedSubsetSumFree rothLempelZModSevenLocus 2 (0 : ZMod 7) := by
  rw [isIndexedSubsetSumFree_iff]; decide

/-- **Concrete `[6, 3, 4]_7` MDS Roth–Lempel witness**: `rothLempelCode` on `![0, 1, 2, 4]` over
`ZMod 7` with `k = 3` and `δ = 0` is Maximum Distance Separable. -/
theorem isMDS_rothLempelCode_zmod_seven :
    IsMDS (rothLempelCode rothLempelZModSevenLocus 3 (0 : ZMod 7)) :=
  (isMDS_rothLempelCode_iff injective_rothLempelZModSevenLocus (by omega) (by simp) 0).mpr
    isIndexedSubsetSumFree_rothLempelZModSevenLocus_zero

/-- The concrete `[6, 3, 4]_7` Roth–Lempel witness has dimension `3` over `ZMod 7`. -/
theorem finrank_rothLempelCode_zmod_seven :
    Module.finrank (ZMod 7) (rothLempelCode rothLempelZModSevenLocus 3 (0 : ZMod 7)) = 3 :=
  finrank_rothLempelCode injective_rothLempelZModSevenLocus (by simp) 0

/-- The concrete `[6, 3, 4]_7` Roth–Lempel witness has minimum Hamming distance `4`. -/
theorem hammingMinDist_rothLempelCode_zmod_seven :
    (rothLempelCode rothLempelZModSevenLocus 3 (0 : ZMod 7) :
      Set (Fin 4 ⊕ Fin 2 → ZMod 7)).hammingMinDist = 4 :=
  hammingMinDist_rothLempelCode_of_isIndexedSubsetSumFree
    injective_rothLempelZModSevenLocus (by omega) (by simp)
    isIndexedSubsetSumFree_rothLempelZModSevenLocus_zero

/-- **Concrete `IsNonReedSolomonCode` MDS witness**: the `[6, 3, 4]_7` MDS Roth–Lempel code over
`ZMod 7` satisfies `IsNonReedSolomonCode`. -/
theorem isNonReedSolomonCode_rothLempelCode_zmod_seven :
    IsNonReedSolomonCode (rothLempelCode rothLempelZModSevenLocus 3 (0 : ZMod 7)) :=
  isNonReedSolomonCode_rothLempelCode injective_rothLempelZModSevenLocus (by omega) (by simp) 0

/-- **Concrete non-Reed–Solomon MDS witness**: the `[6, 3, 4]_7` MDS Roth–Lempel code over
`ZMod 7` is not monomially equivalent to any Reed–Solomon code over `ZMod 7`. -/
theorem not_isMonomialEquivalent_rothLempelCode_zmod_seven_reedSolomonCode {κ : Type*}
    (β₀ : κ → ZMod 7) (k' : ℕ) :
    ¬ IsMonomialEquivalent (rothLempelCode rothLempelZModSevenLocus 3 (0 : ZMod 7))
      (reedSolomonCode β₀ k') :=
  not_isMonomialEquivalent_rothLempelCode_reedSolomonCode
    injective_rothLempelZModSevenLocus (by omega) (by simp) 0 β₀ k'

/-- **Negative MDS witness**: for `δ = 3` (`1 + 2 = 3` in `ZMod 7`), the `[6, 3]_7` Roth–Lempel
code on `![0, 1, 2, 4]` is not `(2, 3)`-subset-sum-free and hence is not MDS. -/
theorem not_isMDS_rothLempelCode_zmod_seven_three :
    ¬ IsMDS (rothLempelCode rothLempelZModSevenLocus 3 (3 : ZMod 7)) := by
  rw [isMDS_rothLempelCode_iff injective_rothLempelZModSevenLocus (by omega) (by simp) 3,
    isIndexedSubsetSumFree_iff]
  push Not
  exact ⟨{1, 2}, by decide, by decide⟩

/-- **Concrete sharpness witness for `3 ≤ k`**: at `k = 2` and `n = 3 ≥ k + 1` over `ZMod 5`,
the `[5, 2, 4]_5` MDS Roth–Lempel code on `![1, 2, 3]` with `δ = 4` is monomially equivalent to
the full-length Reed–Solomon code `reedSolomonCode (id : ZMod 5 → ZMod 5) 2`. -/
theorem isMonomialEquivalent_rothLempelCode_zmod_five_two :
    IsMonomialEquivalent (rothLempelCode (![1, 2, 3] : Fin 3 → ZMod 5) 2 (4 : ZMod 5))
      (reedSolomonCode (id : ZMod 5 → ZMod 5) 2) := by
  let α : Fin 3 → ZMod 5 := ![1, 2, 3]
  have hα0 : ∀ i : Fin 3, α i ≠ 0 := by decide
  have hδ0 : (4 : ZMod 5) ≠ 0 := by decide
  let β₀ : Fin 3 ⊕ Fin 2 → ZMod 5 :=
    Sum.elim (fun i ↦ (α i)⁻¹) fun j : Fin 2 ↦ if j = 0 then (0 : ZMod 5) else (4 : ZMod 5)⁻¹
  let β₁ : Fin 3 ⊕ Fin 2 → ZMod 5 := Sum.elim ![1, 3, 2] fun j ↦ if j = 0 then 0 else 4
  have hβ_eq : β₀ = β₁ := by
    ext (i | j)
    · fin_cases i <;> exact inv_eq_of_mul_eq_one_right (by decide)
    · fin_cases j; · rfl
      exact inv_eq_of_mul_eq_one_right (by decide)
  have hbij : Function.Bijective β₀ := hβ_eq ▸ (by decide : Function.Bijective β₁)
  let e : Fin 3 ⊕ Fin 2 ≃ ZMod 5 := Equiv.ofBijective β₀ hbij
  refine (isMonomialEquivalent_rothLempelCode_two_reedSolomonCode hα0 hδ0).trans ?_
  have hre : reedSolomonCode (id : ZMod 5 → ZMod 5) 2 = reindex (reedSolomonCode β₀ 2) e.symm := by
    have hcomp : (Option.some ∘ β₀) ∘ e.symm = Option.some ∘ (id : ZMod 5 → ZMod 5) :=
      funext fun z ↦ congrArg Option.some (e.apply_symm_apply z)
    rw [← extReedSolomonCode_some, ← extReedSolomonCode_some, extReedSolomonCode_reindex, hcomp]
  rw [hre]
  exact (isPermutationEquivalent_reindex (reedSolomonCode β₀ 2) e.symm).symm.isMonomialEquivalent

end SharpnessAndWitnesses

end RothLempel

end CodingTheory
