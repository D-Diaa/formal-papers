module

public import PaperLib.Combinatorics.BooleanFunction.FiniteFieldBent.Basic
public import Mathlib.Data.Nat.Prime.Defs

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Finite-Field Salem Sets, Uniform Salem Families, Graph Carriers, and Witnesses

This module develops paper-independent foundational theory for finite-field `C`-Salem sets,
character-uniform `C`-Salem sets, uniform Salem families across varying finite fields (following
Iosevich–Rudnev), the graph embedding `PaperLib.FiniteField.graphSet`, coordinate hyperplanes, and
concrete positive and negative witnesses:

1. **Pointwise and character-uniform `C`-Salem sets (`PaperLib.FiniteField.IsSalemWith`,
   `PaperLib.FiniteField.IsUniformSalemWith`)**:
   Fourier decay bound `‖vecFourier e (finsetIndicator E) m‖ ≤ C * (|F| ^ d)⁻¹ * √|E|` at
   nonzero frequencies `m ≠ 0`, monotonicity in `C`, unnormalized exponential-sum
   characterization `isSalemWith_iff_norm_sum_le`, empty/singleton/full-space cases, and
   translation invariance.
2. **Uniform Salem families (`PaperLib.FiniteField.IsSalemFamily`)**:
   family-level Salem property requiring a single constant `C > 0` independent of `|F i|` across
   an indexed family `E : ∀ i, Finset (Fin (d i) → F i)` and all nontrivial additive characters
   `χ ≠ 1`, together with positive family lemmas (`of_isUniformSalemWith`, empty, singleton,
   full-space, translation invariance).
3. **Graph carrier (`PaperLib.FiniteField.graphSet`) and coordinate hyperplanes
   (`PaperLib.FiniteField.coordHyperplane`)**:
   graph embedding `x ↦ Fin.snoc x (f x)` in `Fin (d + 1) → F`, coordinate hyperplane
   `{z ∈ F ^ (d + 1) | z (Fin.last d) = 0} = graphSet 0`, exact exponential-sum evaluation along
   the normal frequency `(0, 1)`, quantitative failure of `IsUniformSalemWith C` when
   `C ^ 2 < |F| ^ d`, and the asymptotic negative benchmark
   `not_isSalemFamily_coordHyperplane_primes` proving that coordinate hyperplanes in
   `(ZMod p) ^ (d + 2)` over `p : Nat.Primes` do *not* form a Salem family.
4. **Concrete ternary and binary bent/planar witnesses**:
   `x ↦ x ^ 2` vs `x ↦ x ^ 3` on `ZMod 3`, `quadNormSq` on `Fin 2 → ZMod 3`, and `x ↦ x ^ 2`
   vs `(x₀, x₁) ↦ x₀ * x₁` on `ZMod 2`.

## Main declarations

- `PaperLib.FiniteField.IsSalemWith`, `PaperLib.FiniteField.isSalemWith_iff`,
  `PaperLib.FiniteField.IsSalemWith.apply`, `PaperLib.FiniteField.IsSalemWith.mono`,
  `PaperLib.FiniteField.isSalemWith_iff_norm_sum_le`, `PaperLib.FiniteField.isSalemWith_empty`,
  `PaperLib.FiniteField.isSalemWith_singleton`, `PaperLib.FiniteField.isSalemWith_univ`,
  `PaperLib.FiniteField.isSalemWith_map_addRight_iff`.
- `PaperLib.FiniteField.IsUniformSalemWith`, `PaperLib.FiniteField.isUniformSalemWith_iff`,
  `PaperLib.FiniteField.IsUniformSalemWith.apply`, `PaperLib.FiniteField.IsUniformSalemWith.mono`,
  `PaperLib.FiniteField.isUniformSalemWith_empty`,
  `PaperLib.FiniteField.isUniformSalemWith_singleton`,
  `PaperLib.FiniteField.isUniformSalemWith_univ`,
  `PaperLib.FiniteField.isUniformSalemWith_map_addRight_iff`.
- `PaperLib.FiniteField.IsSalemFamily`, `PaperLib.FiniteField.isSalemFamily_iff`,
  `PaperLib.FiniteField.IsSalemFamily.of_isUniformSalemWith`,
  `PaperLib.FiniteField.isSalemFamily_empty`, `PaperLib.FiniteField.isSalemFamily_singleton`,
  `PaperLib.FiniteField.isSalemFamily_univ`, `PaperLib.FiniteField.isSalemFamily_map_addRight_iff`.
- `PaperLib.FiniteField.snoc_graph_inj`, `PaperLib.FiniteField.graphSet`,
  `PaperLib.FiniteField.mem_graphSet_iff`, `PaperLib.FiniteField.card_graphSet`,
  `PaperLib.FiniteField.sum_graphSet`, `PaperLib.FiniteField.coordHyperplane`,
  `PaperLib.FiniteField.mem_coordHyperplane_iff`, `PaperLib.FiniteField.card_coordHyperplane`,
  `PaperLib.FiniteField.norm_sum_coordHyperplane_last_one`,
  `PaperLib.FiniteField.not_isUniformSalemWith_coordHyperplane_of_lt`,
  `PaperLib.FiniteField.instFactPrimeNatPrimes`,
  `PaperLib.FiniteField.not_isSalemFamily_coordHyperplane_primes`.
- `PaperLib.FiniteField.isPlanar_sq_zmod_three`,
  `PaperLib.FiniteField.isPerfectNonlinear_sq_fin_one_zmod_three`,
  `PaperLib.FiniteField.isBent_sq_fin_one_zmod_three`,
  `PaperLib.FiniteField.isBent_quadNormSq_two_zmod_three`,
  `PaperLib.FiniteField.not_isPlanar_cube_zmod_three`,
  `PaperLib.FiniteField.not_isPerfectNonlinear_cube_fin_one_zmod_three`,
  `PaperLib.FiniteField.not_isBent_cube_fin_one_zmod_three`,
  `PaperLib.FiniteField.not_isPlanar_sq_zmod_two`, `PaperLib.FiniteField.isBent_mul_zmod_two`.

## References

- C. Chen, *Salem sets in vector spaces over finite fields*, Ark. Mat. 56 (2018),
  doi:10.4310/arkiv.2018.v56.n1.a4.
- D. Hart, A. Iosevich, D. Koh, and M. Rudnev, *Averages over hyperplanes, sum-product theory in
  vector spaces over finite fields and the Erdős–Falconer distance conjecture*, Trans. Amer. Math.
  Soc. 363 (2011), doi:10.1090/s0002-9947-2010-05232-8.
- R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press, 1996,
  doi:10.1017/cbo9780511525926.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.
-/

public section

namespace PaperLib.FiniteField

/-! ### 1. Finite-field `C`-Salem sets -/

section SalemWith

variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {d : ℕ}

omit [Fintype F] [DecidableEq F] in
private lemma norm_addChar_neg_apply [Finite F] (e : AddChar F ℂ) (a : F) : ‖e (-a)‖ = 1 := by
  have hsq : (‖e (-a)‖ : ℂ) ^ 2 = 1 := by
    rw [← Complex.mul_conj', ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  have hsqR : ‖e (-a)‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact hsq)
  nlinarith [norm_nonneg (e (-a))]

/-- A finite subset `E : Finset (Fin d → F)` is *`C`-Salem* with respect to an additive character
`e : AddChar F ℂ` if for every nonzero frequency `m : Fin d → F`,
`‖PaperLib.FiniteFieldDistance.vecFourier e (PaperLib.FiniteFieldDistance.finsetIndicator E) m‖ ≤
C * ((Fintype.card F : ℝ) ^ d)⁻¹ * Real.sqrt (E.card : ℝ)`. -/
@[expose]
def IsSalemWith (C : ℝ) (e : AddChar F ℂ) (E : Finset (Fin d → F)) : Prop :=
  ∀ ⦃m : Fin d → F⦄, m ≠ 0 →
    ‖PaperLib.FiniteFieldDistance.vecFourier e (PaperLib.FiniteFieldDistance.finsetIndicator E) m‖ ≤
      C * ((Fintype.card F : ℝ) ^ d)⁻¹ * Real.sqrt (E.card : ℝ)

@[grind =]
theorem isSalemWith_iff {C : ℝ} {e : AddChar F ℂ} {E : Finset (Fin d → F)} :
    IsSalemWith C e E ↔
      ∀ ⦃m : Fin d → F⦄, m ≠ 0 →
        ‖PaperLib.FiniteFieldDistance.vecFourier e
            (PaperLib.FiniteFieldDistance.finsetIndicator E) m‖ ≤
          C * ((Fintype.card F : ℝ) ^ d)⁻¹ * Real.sqrt (E.card : ℝ) :=
  Iff.rfl

/-- Applying `PaperLib.FiniteField.IsSalemWith` at a nonzero frequency `m ≠ 0`. -/
theorem IsSalemWith.apply {C : ℝ} {e : AddChar F ℂ} {E : Finset (Fin d → F)}
    (h : IsSalemWith C e E) {m : Fin d → F} (hm : m ≠ 0) :
    ‖PaperLib.FiniteFieldDistance.vecFourier e (PaperLib.FiniteFieldDistance.finsetIndicator E) m‖ ≤
      C * ((Fintype.card F : ℝ) ^ d)⁻¹ * Real.sqrt (E.card : ℝ) :=
  h hm

/-- Monotonicity of `PaperLib.FiniteField.IsSalemWith` in the constant `C`. -/
theorem IsSalemWith.mono {C₁ C₂ : ℝ} {e : AddChar F ℂ} {E : Finset (Fin d → F)}
    (h : IsSalemWith C₁ e E) (hC : C₁ ≤ C₂) :
    IsSalemWith C₂ e E := by
  intro m hm
  have hnonneg : 0 ≤ ((Fintype.card F : ℝ) ^ d)⁻¹ * Real.sqrt (E.card : ℝ) := by positivity
  calc ‖PaperLib.FiniteFieldDistance.vecFourier e
          (PaperLib.FiniteFieldDistance.finsetIndicator E) m‖
      ≤ C₁ * ((Fintype.card F : ℝ) ^ d)⁻¹ * Real.sqrt (E.card : ℝ) := h hm
    _ = C₁ * (((Fintype.card F : ℝ) ^ d)⁻¹ * Real.sqrt (E.card : ℝ)) := mul_assoc _ _ _
    _ ≤ C₂ * (((Fintype.card F : ℝ) ^ d)⁻¹ * Real.sqrt (E.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hC hnonneg
    _ = C₂ * ((Fintype.card F : ℝ) ^ d)⁻¹ * Real.sqrt (E.card : ℝ) := (mul_assoc _ _ _).symm

/-- Unnormalized exponential-sum characterization of `PaperLib.FiniteField.IsSalemWith`. -/
theorem isSalemWith_iff_norm_sum_le {C : ℝ} {e : AddChar F ℂ} {E : Finset (Fin d → F)} :
    IsSalemWith C e E ↔
      ∀ ⦃m : Fin d → F⦄, m ≠ 0 →
        ‖∑ x ∈ E, e (-(x ⬝ᵥ m))‖ ≤ C * Real.sqrt (E.card : ℝ) := by
  have hq : 0 < ((Fintype.card F : ℝ) ^ d)⁻¹ :=
    inv_pos.mpr (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) d)
  have hvec : ∀ m : Fin d → F,
      PaperLib.FiniteFieldDistance.vecFourier e (PaperLib.FiniteFieldDistance.finsetIndicator E) m =
        ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x ∈ E, e (-(x ⬝ᵥ m)) := by
    intro m
    rw [PaperLib.FiniteFieldDistance.vecFourier_def]
    congr 1
    simp_rw [PaperLib.FiniteFieldDistance.finsetIndicator_apply, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine forall₂_congr fun m _ ↦ ?_
  rw [hvec m, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hrhs : C * ((Fintype.card F : ℝ) ^ d)⁻¹ * Real.sqrt (E.card : ℝ) =
      ((Fintype.card F : ℝ) ^ d)⁻¹ * (C * Real.sqrt (E.card : ℝ)) := by ring
  rw [hrhs]
  exact mul_le_mul_iff_right₀ hq

/-- The empty set is `C`-Salem for any `C : ℝ`. -/
theorem isSalemWith_empty (C : ℝ) (e : AddChar F ℂ) :
    IsSalemWith C e (∅ : Finset (Fin d → F)) := by
  rw [isSalemWith_iff_norm_sum_le]
  intro m _
  simp

/-- Every singleton set `{x₀}` is `C`-Salem for any `1 ≤ C`. -/
theorem isSalemWith_singleton {C : ℝ} (hC : 1 ≤ C) (e : AddChar F ℂ) (x₀ : Fin d → F) :
    IsSalemWith C e ({x₀} : Finset (Fin d → F)) := by
  rw [isSalemWith_iff_norm_sum_le]
  intro m _
  rw [Finset.sum_singleton, norm_addChar_neg_apply, Finset.card_singleton, Nat.cast_one,
    Real.sqrt_one, mul_one]
  exact hC

/-- For a primitive additive character `e`, `Finset.univ` is `C`-Salem for any `0 ≤ C`. -/
theorem isSalemWith_univ {C : ℝ} (hC : 0 ≤ C) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    IsSalemWith C e (Finset.univ : Finset (Fin d → F)) := by
  rw [isSalemWith_iff_norm_sum_le]
  intro m hm
  have hsum : ∑ x : Fin d → F, e (-(x ⬝ᵥ m)) = 0 := by
    simp_rw [← neg_dotProduct]
    simpa [hm] using PaperLib.FiniteFieldDistance.sum_addChar_dotProduct_eq_ite he (-m)
  rw [hsum, norm_zero]
  exact mul_nonneg hC (Real.sqrt_nonneg _)

/-- Translation invariance of `PaperLib.FiniteField.IsSalemWith`. -/
theorem isSalemWith_map_addRight_iff (C : ℝ) (e : AddChar F ℂ) (E : Finset (Fin d → F))
    (a : Fin d → F) :
    IsSalemWith C e (E.map (Equiv.addRight a).toEmbedding) ↔ IsSalemWith C e E := by
  have heq : ∀ m : Fin d → F,
      PaperLib.FiniteFieldDistance.vecFourier e
        (PaperLib.FiniteFieldDistance.finsetIndicator (E.map (Equiv.addRight a).toEmbedding)) m =
        e (-(a ⬝ᵥ m)) * PaperLib.FiniteFieldDistance.vecFourier e
          (PaperLib.FiniteFieldDistance.finsetIndicator E) m := by
    intro m
    rw [← PaperLib.FiniteFieldDistance.vecFourier_translate]
    congr 1
    ext x
    simp [PaperLib.FiniteFieldDistance.finsetIndicator_apply, sub_eq_add_neg]
  refine forall₂_congr fun m _ ↦ ?_
  rw [heq m, norm_mul, norm_addChar_neg_apply, one_mul, Finset.card_map]

end SalemWith

/-! ### 2. Character-uniform `C`-Salem sets and uniform Salem families -/

section UniformSalem

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- A finite subset `E : Finset (Fin d → F)` over a finite field `F` is *character-uniformly
`C`-Salem* (with explicit constant `C : ℝ`) if `E` is `C`-Salem with respect to every nontrivial
additive character `χ : AddChar F ℂ` (`χ ≠ 1`). -/
@[expose]
def IsUniformSalemWith (C : ℝ) (E : Finset (Fin d → F)) : Prop :=
  ∀ ⦃χ : AddChar F ℂ⦄, χ ≠ 1 → IsSalemWith C χ E

@[grind =]
theorem isUniformSalemWith_iff {C : ℝ} {E : Finset (Fin d → F)} :
    IsUniformSalemWith C E ↔ ∀ ⦃χ : AddChar F ℂ⦄, χ ≠ 1 → IsSalemWith C χ E :=
  Iff.rfl

/-- Applying `PaperLib.FiniteField.IsUniformSalemWith` at a nontrivial character `χ ≠ 1`. -/
theorem IsUniformSalemWith.apply {C : ℝ} {E : Finset (Fin d → F)} (h : IsUniformSalemWith C E)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    IsSalemWith C χ E :=
  h hχ

/-- Monotonicity of `PaperLib.FiniteField.IsUniformSalemWith` in the constant `C`. -/
theorem IsUniformSalemWith.mono {C₁ C₂ : ℝ} {E : Finset (Fin d → F)}
    (h : IsUniformSalemWith C₁ E) (hC : C₁ ≤ C₂) :
    IsUniformSalemWith C₂ E :=
  fun _ hχ ↦ (h hχ).mono hC

/-- The empty subset of `Fin d → F` is character-uniformly `C`-Salem for any `C : ℝ`. -/
theorem isUniformSalemWith_empty (C : ℝ) :
    IsUniformSalemWith C (∅ : Finset (Fin d → F)) :=
  fun χ _ ↦ isSalemWith_empty C χ

/-- Every singleton subset `{x₀}` of `Fin d → F` is character-uniformly `C`-Salem for any
`1 ≤ C`. -/
theorem isUniformSalemWith_singleton {C : ℝ} (hC : 1 ≤ C) (x₀ : Fin d → F) :
    IsUniformSalemWith C ({x₀} : Finset (Fin d → F)) :=
  fun χ _ ↦ isSalemWith_singleton hC χ x₀

/-- The full space `Finset.univ` is character-uniformly `C`-Salem for any `0 ≤ C`. -/
theorem isUniformSalemWith_univ {C : ℝ} (hC : 0 ≤ C) :
    IsUniformSalemWith C (Finset.univ : Finset (Fin d → F)) :=
  fun _ hχ ↦ isSalemWith_univ hC (AddChar.IsPrimitive.of_ne_one hχ)

/-- Translation preserves `PaperLib.FiniteField.IsUniformSalemWith`. -/
theorem isUniformSalemWith_map_addRight_iff (C : ℝ) (E : Finset (Fin d → F)) (a : Fin d → F) :
    IsUniformSalemWith C (E.map (Equiv.addRight a).toEmbedding) ↔ IsUniformSalemWith C E :=
  forall₂_congr fun χ _ ↦ isSalemWith_map_addRight_iff C χ E a

end UniformSalem

section SalemFamily

/-- Following Iosevich–Rudnev, an indexed family of subsets
`E : ∀ i : ι, Finset (Fin (d i) → F i)` over finite fields `F i` is a *Salem family* if there
exists a single positive constant `C > 0` **independent of `i` (and hence of `|F i|`)** such that
every `E i` is `C`-Salem with respect to every nontrivial additive character of `F i`. -/
@[expose]
def IsSalemFamily {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] {d : ι → ℕ} (E : ∀ i, Finset (Fin (d i) → F i)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i : ι, IsUniformSalemWith C (E i)

@[grind =]
theorem isSalemFamily_iff {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] {d : ι → ℕ} {E : ∀ i, Finset (Fin (d i) → F i)} :
    IsSalemFamily E ↔ ∃ C : ℝ, 0 < C ∧ ∀ i : ι, IsUniformSalemWith C (E i) :=
  Iff.rfl

/-- Construct `PaperLib.FiniteField.IsSalemFamily` from a uniform positive constant `C > 0` and
`IsUniformSalemWith C (E i)` for every index `i : ι`. -/
theorem IsSalemFamily.of_isUniformSalemWith {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)]
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {d : ι → ℕ} {C : ℝ}
    {E : ∀ i, Finset (Fin (d i) → F i)} (hC : 0 < C)
    (h : ∀ i : ι, IsUniformSalemWith C (E i)) :
    IsSalemFamily E :=
  ⟨C, hC, h⟩

/-- A family of empty sets across arbitrary finite fields is a Salem family (with `C = 1`). -/
theorem isSalemFamily_empty {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] (d : ι → ℕ) :
    IsSalemFamily (fun i : ι ↦ (∅ : Finset (Fin (d i) → F i))) :=
  ⟨1, one_pos, fun _ ↦ isUniformSalemWith_empty 1⟩

/-- Any family of singleton subsets across arbitrary finite fields is a Salem family
(with `C = 1`). -/
theorem isSalemFamily_singleton {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)]
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {d : ι → ℕ}
    (x₀ : ∀ i : ι, Fin (d i) → F i) :
    IsSalemFamily (fun i : ι ↦ ({x₀ i} : Finset (Fin (d i) → F i))) :=
  ⟨1, one_pos, fun i ↦ isUniformSalemWith_singleton le_rfl (x₀ i)⟩

/-- The family of full spaces `Finset.univ` across arbitrary finite fields is a Salem family
(with `C = 1`). -/
theorem isSalemFamily_univ {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] (d : ι → ℕ) :
    IsSalemFamily (fun i : ι ↦ (Finset.univ : Finset (Fin (d i) → F i))) :=
  ⟨1, one_pos, fun _ ↦ isUniformSalemWith_univ zero_le_one⟩

/-- Indexwise translation preserves `PaperLib.FiniteField.IsSalemFamily`. -/
theorem isSalemFamily_map_addRight_iff {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)]
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {d : ι → ℕ}
    (E : ∀ i, Finset (Fin (d i) → F i)) (a : ∀ i, Fin (d i) → F i) :
    IsSalemFamily (fun i ↦ (E i).map (Equiv.addRight (a i)).toEmbedding) ↔ IsSalemFamily E :=
  exists_congr fun C ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
    isUniformSalemWith_map_addRight_iff C (E i) (a i)

end SalemFamily

/-! ### 3. Graph carrier and coordinate-hyperplane Salem-family obstruction -/

section GraphSet

variable {F : Type*} [Fintype F] {d : ℕ}

omit [Fintype F] in
/-- Injectivity of the graph embedding `x ↦ Fin.snoc x (f x)`. -/
theorem snoc_graph_inj (f : (Fin d → F) → F) :
    Function.Injective (fun x : Fin d → F ↦ (Fin.snoc x (f x) : Fin (d + 1) → F)) :=
  fun _x _y h ↦ by
    ext i
    have hi := congrFun h i.castSucc
    simpa [Fin.snoc_castSucc] using hi

/-- The graph `{(x, f x) | x : Fin d → F}` embedded as a finite subset of `Fin (d + 1) → F`. -/
@[expose]
def graphSet (f : (Fin d → F) → F) : Finset (Fin (d + 1) → F) :=
  Finset.univ.map ⟨fun x ↦ Fin.snoc x (f x), snoc_graph_inj f⟩

@[simp, grind =]
theorem mem_graphSet_iff {f : (Fin d → F) → F} {z : Fin (d + 1) → F} :
    z ∈ graphSet f ↔ z (Fin.last d) = f (Fin.init z) := by
  rw [graphSet, Finset.mem_map]
  constructor
  · rintro ⟨x, _, hx⟩
    dsimp only [Function.Embedding.coeFn_mk] at hx
    rw [← hx, Fin.snoc_last, Fin.init_snoc]
  · intro hz
    refine ⟨Fin.init z, Finset.mem_univ _, ?_⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rw [← hz, Fin.snoc_init_self]

@[simp]
theorem card_graphSet (f : (Fin d → F) → F) :
    (graphSet f).card = Fintype.card F ^ d := by
  rw [graphSet, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Summation over `graphSet f` pulls back to `Fin d → F` via `x ↦ Fin.snoc x (f x)`. -/
theorem sum_graphSet {M : Type*} [AddCommMonoid M] (f : (Fin d → F) → F)
    (g : (Fin (d + 1) → F) → M) :
    ∑ z ∈ graphSet f, g z = ∑ x : Fin d → F, g (Fin.snoc x (f x)) := by
  rw [graphSet, Finset.sum_map]
  rfl

end GraphSet

section HyperplaneObstruction

/-- The coordinate hyperplane `{z ∈ F ^ (d + 1) | z (Fin.last d) = 0}`, realized as the graph
`graphSet 0` of the zero function `Fin d → F → F`. -/
@[expose]
def coordHyperplane (F : Type*) [Zero F] [Fintype F] (d : ℕ) : Finset (Fin (d + 1) → F) :=
  graphSet (0 : (Fin d → F) → F)

@[simp, grind =]
theorem mem_coordHyperplane_iff {F : Type*} [Zero F] [Fintype F] {d : ℕ}
    {z : Fin (d + 1) → F} :
    z ∈ coordHyperplane F d ↔ z (Fin.last d) = 0 := by
  simp [coordHyperplane]

@[simp]
theorem card_coordHyperplane (F : Type*) [Zero F] [Fintype F] (d : ℕ) :
    (coordHyperplane F d).card = Fintype.card F ^ d :=
  card_graphSet 0

/-- At the nonzero normal frequency `Fin.snoc 0 1`, the exponential sum over `coordHyperplane F d`
has exact modulus `|F| ^ d` (no square-root cancellation). -/
theorem norm_sum_coordHyperplane_last_one {F : Type*} [CommRing F] [Fintype F] (d : ℕ)
    (e : AddChar F ℂ) :
    ‖∑ z ∈ coordHyperplane F d, e (-(z ⬝ᵥ Fin.snoc (0 : Fin d → F) (1 : F)))‖ =
      (Fintype.card F : ℝ) ^ d := by
  rw [coordHyperplane, sum_graphSet]
  have hzero : ∀ x : Fin d → F,
      -((Fin.snoc x (0 : F) : Fin (d + 1) → F) ⬝ᵥ Fin.snoc (0 : Fin d → F) (1 : F)) = 0 := by
    intro x
    simp [dotProduct, Fin.sum_univ_castSucc]
  simp_rw [Pi.zero_apply, hzero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, norm_pow,
    Complex.norm_natCast]

/-- Quantitative Salem-constant lower bound for a coordinate hyperplane: if
`C ^ 2 < |F| ^ d`, then `coordHyperplane F d` is *not* `IsUniformSalemWith C`. -/
theorem not_isUniformSalemWith_coordHyperplane_of_lt {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ} {C : ℝ} (hlt : C ^ 2 < (Fintype.card F : ℝ) ^ d) :
    ¬ IsUniformSalemWith C (coordHyperplane F d) := by
  intro hsalem
  let χ : AddChar F ℂ := AddChar.FiniteField.stdAddChar F
  have hχ : χ ≠ 1 := by
    intro h1
    refine AddChar.FiniteField.isPrimitive_stdAddChar F (one_ne_zero : (1 : F) ≠ 0) ?_
    ext x
    change χ (1 * x) = (1 : AddChar F ℂ) x
    rw [one_mul, h1]
  let M : Fin (d + 1) → F := Fin.snoc 0 1
  have hM : M ≠ 0 := by
    intro h0
    have hlast : M (Fin.last d) = 0 := by rw [h0]; rfl
    simp [M, Fin.snoc_last] at hlast
  have hbound := (isSalemWith_iff_norm_sum_le.mp (hsalem hχ)) hM
  rw [norm_sum_coordHyperplane_last_one, card_coordHyperplane] at hbound
  have hsq := pow_le_pow_left₀ (by positivity) hbound 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_pow] at hsq
  have hqd_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ d :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) d
  have hqd_le : (Fintype.card F : ℝ) ^ d ≤ C ^ 2 := by
    have hmul : (Fintype.card F : ℝ) ^ d * (Fintype.card F : ℝ) ^ d ≤
        C ^ 2 * (Fintype.card F : ℝ) ^ d := by
      simpa [sq] using hsq
    exact le_of_mul_le_mul_right hmul hqd_pos
  linarith [hqd_le, hlt]

/-- Scoped `Fact (p : ℕ).Prime` instance for `p : Nat.Primes`, enabling prime-field typeclasses
on `ZMod p` when `PaperLib.FiniteField` is open. -/
scoped instance instFactPrimeNatPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- **Asymptotic non-Salem family benchmark**: For any `d : ℕ`, the family of coordinate
hyperplanes `coordHyperplane (ZMod p) (d + 1) ⊆ Fin (d + 2) → ZMod p` indexed by all primes
`p : Nat.Primes` is *not* a Salem family (`¬ IsSalemFamily`), because at the normal frequency
`(0, 1)` the exponential sum equals `p ^ (d + 1)` while `√|E_p| = p ^ ((d + 1) / 2)`. -/
theorem not_isSalemFamily_coordHyperplane_primes (d : ℕ) :
    ¬ IsSalemFamily (fun p : Nat.Primes ↦ coordHyperplane (ZMod p) (d + 1)) := by
  rintro ⟨C, _, hfam⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes n
  let P : Nat.Primes := ⟨p, hp_prime⟩
  have hfact : Fact (P : ℕ).Prime := ⟨hp_prime⟩
  have hlt : C ^ 2 < (Fintype.card (ZMod P) : ℝ) ^ (d + 1) := by
    rw [ZMod.card]
    have hP : (P : ℕ) = p := rfl
    rw [hP]
    have hp_cast : (n : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp_ge
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
    have hpow : (p : ℝ) ≤ (p : ℝ) ^ (d + 1) := le_self_pow₀ hp1 (Nat.succ_ne_zero d)
    exact hn.trans_le (hp_cast.trans hpow)
  have hP_unif : IsUniformSalemWith C (coordHyperplane (ZMod P) (d + 1)) := hfam P
  exact not_isUniformSalemWith_coordHyperplane_of_lt hlt hP_unif

end HyperplaneObstruction

/-! ### 4. Concrete positive and negative bent/planar witnesses on `ZMod 3` and `ZMod 2` -/

section Witnesses

/-- Positive planar witness on `ZMod 3`: `x ↦ x ^ 2` is planar. -/
theorem isPlanar_sq_zmod_three : Function.IsPlanar (fun x : ZMod 3 ↦ x ^ 2) :=
  isPlanar_sq_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; norm_num)

/-- Positive perfect-nonlinear witness on `Fin 1 → ZMod 3`: `x ↦ x 0 ^ 2` is perfect nonlinear. -/
theorem isPerfectNonlinear_sq_fin_one_zmod_three :
    IsPerfectNonlinear (fun x : Fin 1 → ZMod 3 ↦ x 0 ^ 2) :=
  (isPlanar_iff_isPerfectNonlinear (fun x : ZMod 3 ↦ x ^ 2)).mp isPlanar_sq_zmod_three

/-- Positive bent witness on `Fin 1 → ZMod 3`: `x ↦ x 0 ^ 2` is bent. -/
theorem isBent_sq_fin_one_zmod_three :
    IsBent (fun x : Fin 1 → ZMod 3 ↦ x 0 ^ 2) :=
  (isPlanar_iff_isBent (fun x : ZMod 3 ↦ x ^ 2)).mp isPlanar_sq_zmod_three

/-- Positive two-dimensional bent witness on `Fin 2 → ZMod 3`: `quadNormSq` is bent. -/
theorem isBent_quadNormSq_two_zmod_three :
    IsBent (PaperLib.FiniteFieldDistance.quadNormSq (F := ZMod 3) (d := 2)) :=
  isBent_quadNormSq_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; norm_num) 2

/-- Negative planar witness on `ZMod 3`: `x ↦ x ^ 3` is not planar. -/
theorem not_isPlanar_cube_zmod_three : ¬ Function.IsPlanar (fun x : ZMod 3 ↦ x ^ 3) := by
  intro hp
  have hinj := (hp.bijective (one_ne_zero : (1 : ZMod 3) ≠ 0)).injective
  have heq : (0 + 1 : ZMod 3) ^ 3 - 0 ^ 3 = (1 + 1 : ZMod 3) ^ 3 - 1 ^ 3 := by decide
  have h01 : (0 : ZMod 3) = 1 := hinj heq
  exact absurd h01 (by decide)

/-- Negative perfect-nonlinear witness on `Fin 1 → ZMod 3`: `x ↦ x 0 ^ 3` is not perfect
nonlinear. -/
theorem not_isPerfectNonlinear_cube_fin_one_zmod_three :
    ¬ IsPerfectNonlinear (fun x : Fin 1 → ZMod 3 ↦ x 0 ^ 3) := by
  rw [← isPlanar_iff_isPerfectNonlinear (fun x : ZMod 3 ↦ x ^ 3)]
  exact not_isPlanar_cube_zmod_three

/-- Negative bent witness on `Fin 1 → ZMod 3`: `x ↦ x 0 ^ 3` is not bent. -/
theorem not_isBent_cube_fin_one_zmod_three :
    ¬ IsBent (fun x : Fin 1 → ZMod 3 ↦ x 0 ^ 3) := by
  rw [← isPlanar_iff_isBent (fun x : ZMod 3 ↦ x ^ 3)]
  exact not_isPlanar_cube_zmod_three

/-- Characteristic-`2` negative witness: `x ↦ x ^ 2` is not planar over `ZMod 2`. -/
theorem not_isPlanar_sq_zmod_two : ¬ Function.IsPlanar (fun x : ZMod 2 ↦ x ^ 2) :=
  not_isPlanar_of_char_eq_two (ZMod.ringChar_zmod_n 2) _

/-- Characteristic-`2` positive bent witness in dimension `2`: `(x₀, x₁) ↦ x₀ * x₁` on
`Fin 2 → ZMod 2` is bent (and perfect nonlinear). -/
theorem isBent_mul_zmod_two : IsBent (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1) := by
  rw [isBent_iff_isPerfectNonlinear, isPerfectNonlinear_iff_card_filter]
  intro a ha y
  rw [ZMod.card, show (2 : ℕ) ^ (2 - 1) = 2 by norm_num]
  simp only [fwdDiff]
  have hall : ∀ (b : Fin 2 → ZMod 2), b ≠ 0 → ∀ z : ZMod 2,
      (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦
        (x + b) 0 * (x + b) 1 - x 0 * x 1 = z).card = 2 := by
    decide
  exact hall a ha y

end Witnesses

end PaperLib.FiniteField
