module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Homological Reindexing Shift from Cochain Complexes to Chain Complexes

This module formalizes the degree-$n$ homological reindexing shift functor
$\tau_{\le n} : \mathrm{Ch}^{\ge 0}(\mathcal{A}) \to \mathrm{Ch}_{\ge 0}(\mathcal{A})$
sending a nonnegatively graded cochain complex $K^\bullet$ to the nonnegatively graded chain
complex $K_{n-\bullet}$ with $(K_{n-\bullet})_q = K^{n-q}$ for $q \le n$ and
$(K_{n-\bullet})_q = 0$ for $q > n$, together with its short-complex comparisons, higher-degree
vanishing, natural homology isomorphisms $H_q(K_{n-\bullet}) \cong H^{n-q}(K^\bullet)$, and a
concrete non-degenerate witness in `AddCommGrpCat.{0}`.

## Main declarations

- `PaperLib.CategoryTheory.cochainToChainShiftObj`,
  `PaperLib.CategoryTheory.cochainToChainShift`,
  `PaperLib.CategoryTheory.instPreservesZeroMorphismsCochainToChainShift`,
  `PaperLib.CategoryTheory.instAdditiveCochainToChainShift`: degree-$n$ cochain-to-chain shift
  complex and functor $\mathrm{Ch}^{\ge 0}(\mathcal{A}) \to \mathrm{Ch}_{\ge 0}(\mathcal{A})$.
- `PaperLib.CategoryTheory.isZero_cochainToChainShiftObj_X`,
  `PaperLib.CategoryTheory.isZero_cochainToChainShift_obj_X`,
  `PaperLib.CategoryTheory.isZero_cochainToChainShift_homology`: vanishing of $(K_{n-\bullet})_q$
  and $H_q(K_{n-\bullet})$ for $q > n$.
- `PaperLib.CategoryTheory.shortComplex_homologyMap_ext_of_τ₂_eq`,
  `PaperLib.CategoryTheory.shortComplexHomologyIsoOfCompEqId`: middle-component homology
  extensionality and homology isomorphism criterion for short complexes in an abelian category.
- `PaperLib.CategoryTheory.cochainToChainShiftScMidIso`,
  `PaperLib.CategoryTheory.cochainToChainShiftScIso`,
  `PaperLib.CategoryTheory.cochainToChainShiftTopScHom`,
  `PaperLib.CategoryTheory.cochainToChainShiftTopScInv`,
  `PaperLib.CategoryTheory.cochainToChainShiftZeroScHom`,
  `PaperLib.CategoryTheory.cochainToChainShiftZeroScInv`: short-complex comparisons at intermediate
  and boundary degrees.
- `PaperLib.CategoryTheory.cochainToChainShiftHomologyTopIso`,
  `PaperLib.CategoryTheory.cochainToChainShiftHomologyIso`,
  `PaperLib.CategoryTheory.cochainToChainShiftHomologyZeroIso`,
  `PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfTruncated`,
  `PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfIsZeroX`,
  `PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfIsStrictlyLE`: natural homology
  isomorphisms $H_q(K_{n-\bullet}) \cong H^{n-q}(K^\bullet)$ and bounded-above specializations.
- `PaperLib.CategoryTheory.mulTwoCochainComplex`,
  `PaperLib.CategoryTheory.mulTwoCochainComplex_d_zero_one_ne_zero`,
  `PaperLib.CategoryTheory.not_isZero_mulTwoCochainComplex_homology_one`,
  `PaperLib.CategoryTheory.not_isZero_cochainToChainShift_mulTwo_homology_zero`,
  `PaperLib.CategoryTheory.isZero_cochainToChainShift_mulTwo_homology_two`,
  `PaperLib.CategoryTheory.nontrivial_mulTwoCochainComplex_homology_one`,
  `PaperLib.CategoryTheory.nontrivial_cochainToChainShift_mulTwo_homology_zero`: non-degenerate
  witnesses in `AddCommGrpCat.{0}`.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace PaperLib.CategoryTheory

section HasZeroObject

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasZeroObject A]

/-- Underlying chain complex $K_{n-\bullet}$ of a cochain complex $K^\bullet$ shifted by
$n \in \mathbb{N}$: in degree $q \le n$ its object is $K^{n-q}$, while in degree $q > n$ its
object is the zero object $0$, with differential $K^{n-i} \to K^{n-j}$ when $j + 1 = i \le n$ and
$0$ otherwise. -/
@[expose, simps]
noncomputable def cochainToChainShiftObj (n : ℕ) (K : CochainComplex A ℕ) : ChainComplex A ℕ where
  X q := if q ≤ n then K.X (n - q) else 0
  d i j :=
    if h : i ≤ n ∧ j + 1 = i then
      eqToHom (ite_eq_left h.1) ≫ K.d (n - i) (n - j) ≫
        eqToHom (ite_eq_left (by omega : j ≤ n)).symm
    else 0
  shape i j hij := by
    rw [ComplexShape.down_Rel] at hij
    exact dite_eq_right (fun h ↦ hij h.2)
  d_comp_d' i j k hij hjk := by
    rw [ComplexShape.down_Rel] at hij hjk
    by_cases hi : i ≤ n
    · have hj : j ≤ n := by omega
      rw [dite_eq_left ⟨hi, hij⟩, dite_eq_left ⟨hj, hjk⟩]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (K.d _ _), K.d_comp_d, zero_comp, comp_zero]
    · rw [dite_eq_right (fun h ↦ hi h.1), zero_comp]

/-- In degree $q \le n$, the object of `cochainToChainShiftObj n K` is $K^{n - q}$. -/
lemma cochainToChainShiftObj_X_of_le (n : ℕ) (K : CochainComplex A ℕ) {q : ℕ} (hq : q ≤ n) :
    (cochainToChainShiftObj n K).X q = K.X (n - q) := by
  rw [cochainToChainShiftObj_X, ite_eq_left hq]

/-- In degree $q > n$, the object of `cochainToChainShiftObj n K` is the zero object. -/
lemma cochainToChainShiftObj_X_of_gt (n : ℕ) (K : CochainComplex A ℕ) {q : ℕ} (hq : n < q) :
    (cochainToChainShiftObj n K).X q = 0 := by
  rw [cochainToChainShiftObj_X, ite_eq_right (Nat.not_le.mpr hq)]

/-- For $i \le n$ and $j + 1 = i$, the differential of `cochainToChainShiftObj n K` is the
differential $d^{n - i, n - j}$ of $K$ transported along `eqToHom`. -/
lemma cochainToChainShiftObj_d_of_le (n : ℕ) (K : CochainComplex A ℕ) {i j : ℕ}
    (hi : i ≤ n) (hij : j + 1 = i) :
    (cochainToChainShiftObj n K).d i j =
      eqToHom (cochainToChainShiftObj_X_of_le n K hi) ≫ K.d (n - i) (n - j) ≫
        eqToHom (cochainToChainShiftObj_X_of_le n K (by omega : j ≤ n)).symm := by
  rw [cochainToChainShiftObj_d, dite_eq_left ⟨hi, hij⟩]
  rfl

/-- Outside the range $i \le n$ and $j + 1 = i$, the differential of `cochainToChainShiftObj n K`
vanishes. -/
lemma cochainToChainShiftObj_d_of_not (n : ℕ) (K : CochainComplex A ℕ) {i j : ℕ}
    (h : ¬ (i ≤ n ∧ j + 1 = i)) :
    (cochainToChainShiftObj n K).d i j = 0 := by
  rw [cochainToChainShiftObj_d, dite_eq_right h]
  rfl

/-- For $i > n$, every outgoing differential from degree $i$ of `cochainToChainShiftObj n K`
vanishes. -/
lemma cochainToChainShiftObj_d_of_gt (n : ℕ) (K : CochainComplex A ℕ) {i : ℕ} (hi : n < i)
    (j : ℕ) :
    (cochainToChainShiftObj n K).d i j = 0 :=
  cochainToChainShiftObj_d_of_not n K (fun h ↦ Nat.not_le.mpr hi h.1)

/-- Above degree $n$, every object of `PaperLib.CategoryTheory.cochainToChainShiftObj` is a zero
object. -/
theorem isZero_cochainToChainShiftObj_X (n : ℕ) (K : CochainComplex A ℕ) (q : ℕ) (hq : n < q) :
    Limits.IsZero ((cochainToChainShiftObj n K).X q) := by
  rw [cochainToChainShiftObj_X_of_gt n K hq]
  exact Limits.isZero_zero A

/-- **Shift functor from cochain complexes in degrees $\ge 0$ to chain complexes in degrees
$\ge 0$**: sends $K^\bullet \in \mathrm{Ch}^{\ge 0}(\mathcal{A})$ to the chain complex
$K_{n-\bullet} \in \mathrm{Ch}_{\ge 0}(\mathcal{A})$ extended by zero above degree $n$. -/
@[expose]
noncomputable def cochainToChainShift (n : ℕ) : CochainComplex A ℕ ⥤ ChainComplex A ℕ where
  obj := cochainToChainShiftObj n
  map {K L} φ :=
    { f := fun q ↦
        if hq : q ≤ n then
          eqToHom (cochainToChainShiftObj_X_of_le n K hq) ≫ φ.f (n - q) ≫
            eqToHom (cochainToChainShiftObj_X_of_le n L hq).symm
        else 0
      comm' := fun i j hij ↦ by
        rw [ComplexShape.down_Rel] at hij
        by_cases hi : i ≤ n
        · have hj : j ≤ n := by omega
          rw [cochainToChainShiftObj_d_of_le n L hi hij,
            cochainToChainShiftObj_d_of_le n K hi hij,
            dite_eq_left hi, dite_eq_left hj]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            HomologicalComplex.Hom.comm_assoc]
        · rw [cochainToChainShiftObj_d_of_not n L (fun h ↦ hi h.1),
            cochainToChainShiftObj_d_of_not n K (fun h ↦ hi h.1), comp_zero, zero_comp] }
  map_id K := by
    ext q
    simp only [HomologicalComplex.id_f]
    by_cases hq : q ≤ n
    · rw [dite_eq_left hq]
      simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
    · rw [dite_eq_right hq]
      exact (isZero_cochainToChainShiftObj_X n K q (by omega)).eq_of_src _ _
  map_comp {K L M} φ ψ := by
    ext q
    simp only [HomologicalComplex.comp_f]
    by_cases hq : q ≤ n
    · rw [dite_eq_left hq, dite_eq_left hq, dite_eq_left hq]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [dite_eq_right hq, dite_eq_right hq, zero_comp]

/-- On objects, `cochainToChainShift n` sends a cochain complex `K` to
`cochainToChainShiftObj n K`. -/
@[simp, grind =]
theorem cochainToChainShift_obj (n : ℕ) (K : CochainComplex A ℕ) :
    (cochainToChainShift n).obj K = cochainToChainShiftObj n K :=
  rfl

/-- Degree-$q$ component formula for `(cochainToChainShift n).map φ`. -/
@[simp, grind =]
theorem cochainToChainShift_map_f (n : ℕ) {K L : CochainComplex A ℕ} (φ : K ⟶ L) (q : ℕ) :
    ((cochainToChainShift n).map φ).f q =
      if hq : q ≤ n then
        eqToHom (cochainToChainShiftObj_X_of_le n K hq) ≫ φ.f (n - q) ≫
          eqToHom (cochainToChainShiftObj_X_of_le n L hq).symm
      else 0 :=
  rfl

/-- In degree $q \le n$, `(cochainToChainShift n).map φ` acts as $\varphi^{n - q}$ conjugated by
`eqToHom`. -/
theorem cochainToChainShift_map_f_of_le (n : ℕ) {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    {q : ℕ} (hq : q ≤ n) :
    ((cochainToChainShift n).map φ).f q =
      eqToHom (cochainToChainShiftObj_X_of_le n K hq) ≫ φ.f (n - q) ≫
        eqToHom (cochainToChainShiftObj_X_of_le n L hq).symm :=
  dite_eq_left hq

/-- In degree $q > n$, the degree-$q$ component of `(cochainToChainShift n).map φ` vanishes. -/
theorem cochainToChainShift_map_f_of_gt (n : ℕ) {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    {q : ℕ} (hq : n < q) :
    ((cochainToChainShift n).map φ).f q = 0 :=
  dite_eq_right (Nat.not_le.mpr hq)

/-- Above degree $n$, every term of `(cochainToChainShift n).obj K` is a zero object. -/
theorem isZero_cochainToChainShift_obj_X (n : ℕ) (K : CochainComplex A ℕ) (q : ℕ) (hq : n < q) :
    Limits.IsZero (((cochainToChainShift n).obj K).X q) :=
  isZero_cochainToChainShiftObj_X n K q hq

/-- The degree-$n$ cochain-to-chain shift functor preserves zero morphisms. -/
instance instPreservesZeroMorphismsCochainToChainShift (n : ℕ) :
    (cochainToChainShift (A := A) n).PreservesZeroMorphisms where
  map_zero K L := by
    apply HomologicalComplex.Hom.ext
    funext q
    change (if hq : q ≤ n then
        eqToHom (cochainToChainShiftObj_X_of_le n K hq) ≫ (0 : K ⟶ L).f (n - q) ≫
          eqToHom (cochainToChainShiftObj_X_of_le n L hq).symm
      else 0) = 0
    by_cases hq : q ≤ n
    · have h0 : (0 : K ⟶ L).f (n - q) = 0 := rfl
      rw [dite_eq_left hq, h0, zero_comp, comp_zero]
    · exact dite_eq_right hq

/-- Explicit short-complex isomorphism between $((K_{n-\bullet})_{q+1} \to (K_{n-\bullet})_q \to
(K_{n-\bullet})_{q-1})$ and $(K^{n-(q+1)} \to K^{n-q} \to K^{n-(q-1)})$ when $0 < q < n$. -/
@[expose, simps!]
noncomputable def cochainToChainShiftScMidIso (n : ℕ) (K : CochainComplex A ℕ)
    (q : ℕ) (hq0 : 0 < q) (hqlt : q < n) :
    (cochainToChainShiftObj n K).sc' (q + 1) q (q - 1) ≅
      K.sc' (n - (q + 1)) (n - q) (n - (q - 1)) :=
  ShortComplex.isoMk
    (eqToIso (cochainToChainShiftObj_X_of_le n K (by omega : q + 1 ≤ n)))
    (eqToIso (cochainToChainShiftObj_X_of_le n K (by omega : q ≤ n)))
    (eqToIso (cochainToChainShiftObj_X_of_le n K (by omega : q - 1 ≤ n)))
    (by
      dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', eqToIso.hom]
      rw [cochainToChainShiftObj_d_of_le n K (by omega : q + 1 ≤ n) rfl]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
    (by
      dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', eqToIso.hom]
      rw [cochainToChainShiftObj_d_of_le n K (le_of_lt hqlt) (Nat.sub_add_cancel hq0)]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])

/-- Isomorphism of degree-$q$ short complexes between $(K_{n-\bullet})_\bullet$ at $q$ and
$K^\bullet$ at $n - q$ for strictly intermediate degrees $0 < q < n$. -/
@[expose, simps!]
noncomputable def cochainToChainShiftScIso (n : ℕ) (K : CochainComplex A ℕ)
    (q : ℕ) (hq0 : 0 < q) (hqlt : q < n) :
    ((cochainToChainShift n).obj K).sc q ≅ K.sc (n - q) :=
  ((cochainToChainShiftObj n K).isoSc' (q + 1) q (q - 1)
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.down_Rel]; omega))) ≪≫
    cochainToChainShiftScMidIso n K q hq0 hqlt ≪≫
    (K.isoSc' (n - (q + 1)) (n - q) (n - (q - 1))
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.up_Rel]; omega))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).symm

/-- Forward morphism of short complexes at top degree $q = n > 0$, where both incoming
differentials $(K_{n-\bullet})_{n+1} \to (K_{n-\bullet})_n$ and $d_{0,0} : K^0 \to K^0$
vanish. -/
@[expose, simps]
noncomputable def cochainToChainShiftTopScHom (n : ℕ) (K : CochainComplex A ℕ) (hn : 0 < n) :
    (cochainToChainShiftObj n K).sc' (n + 1) n (n - 1) ⟶
      K.sc' (n - n) (n - n) (n - (n - 1)) where
  τ₁ := (0 : (cochainToChainShiftObj n K).X (n + 1) ⟶ K.X (n - n))
  τ₂ := eqToHom (cochainToChainShiftObj_X_of_le n K (le_refl n))
  τ₃ := eqToHom (cochainToChainShiftObj_X_of_le n K (Nat.sub_le n 1))
  comm₁₂ := by
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    rw [cochainToChainShiftObj_d_of_not n K (by omega), zero_comp, zero_comp]
  comm₂₃ := by
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    rw [cochainToChainShiftObj_d_of_le n K (le_refl n) (Nat.sub_add_cancel hn)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Inverse morphism of short complexes at top degree $q = n > 0$. -/
@[expose, simps]
noncomputable def cochainToChainShiftTopScInv (n : ℕ) (K : CochainComplex A ℕ) (hn : 0 < n) :
    K.sc' (n - n) (n - n) (n - (n - 1)) ⟶
      (cochainToChainShiftObj n K).sc' (n + 1) n (n - 1) where
  τ₁ := (0 : K.X (n - n) ⟶ (cochainToChainShiftObj n K).X (n + 1))
  τ₂ := eqToHom (cochainToChainShiftObj_X_of_le n K (le_refl n)).symm
  τ₃ := eqToHom (cochainToChainShiftObj_X_of_le n K (Nat.sub_le n 1)).symm
  comm₁₂ := by
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    rw [zero_comp, K.shape (n - n) (n - n) (by rw [ComplexShape.up_Rel]; omega), zero_comp]
  comm₂₃ := by
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    rw [cochainToChainShiftObj_d_of_le n K (le_refl n) (Nat.sub_add_cancel hn)]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Forward morphism of short complexes at degree $q = 0$ when $d^n : K^n \to K^{n+1}$ vanishes. -/
@[expose, simps]
noncomputable def cochainToChainShiftZeroScHom (n : ℕ) (K : CochainComplex A ℕ)
    (hd : K.d n (n + 1) = 0) :
    (cochainToChainShiftObj n K).sc' 1 0 0 ⟶ K.sc' (n - 1) (n - 0) (n + 1) where
  τ₁ := if hn : 1 ≤ n then
      eqToHom (cochainToChainShiftObj_X_of_le n K hn)
    else (0 : (cochainToChainShiftObj n K).X 1 ⟶ K.X (n - 1))
  τ₂ := eqToHom (cochainToChainShiftObj_X_of_le n K (Nat.zero_le n))
  τ₃ := (0 : (cochainToChainShiftObj n K).X 0 ⟶ K.X (n + 1))
  comm₁₂ := by
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    by_cases hn : 1 ≤ n
    · rw [dite_eq_left hn, cochainToChainShiftObj_d_of_le n K hn rfl,
        Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · rw [dite_eq_right hn, cochainToChainShiftObj_d_of_not n K (by omega),
        zero_comp, zero_comp]
  comm₂₃ := by
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    have hd' : K.d (n - 0) (n + 1) = 0 := hd
    rw [hd', comp_zero, comp_zero]

/-- Inverse morphism of short complexes at degree $q = 0$. -/
@[expose, simps]
noncomputable def cochainToChainShiftZeroScInv (n : ℕ) (K : CochainComplex A ℕ) :
    K.sc' (n - 1) (n - 0) (n + 1) ⟶ (cochainToChainShiftObj n K).sc' 1 0 0 where
  τ₁ := if hn : 1 ≤ n then
      eqToHom (cochainToChainShiftObj_X_of_le n K hn).symm
    else (0 : K.X (n - 1) ⟶ (cochainToChainShiftObj n K).X 1)
  τ₂ := eqToHom (cochainToChainShiftObj_X_of_le n K (Nat.zero_le n)).symm
  τ₃ := (0 : K.X (n + 1) ⟶ (cochainToChainShiftObj n K).X 0)
  comm₁₂ := by
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    by_cases hn : 1 ≤ n
    · rw [dite_eq_left hn, cochainToChainShiftObj_d_of_le n K hn rfl]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [dite_eq_right hn, zero_comp,
        K.shape (n - 1) (n - 0) (by rw [ComplexShape.up_Rel]; omega), zero_comp]
  comm₂₃ := by
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    rw [(cochainToChainShiftObj n K).shape 0 0 (by rw [ComplexShape.down_Rel]; omega),
      comp_zero, comp_zero]

end HasZeroObject

section Preadditive

variable {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A]

/-- When $\mathcal{A}$ is preadditive with a zero object,
`PaperLib.CategoryTheory.cochainToChainShift` is an additive functor. -/
instance instAdditiveCochainToChainShift (n : ℕ) :
    (cochainToChainShift (A := A) n).Additive where
  map_add {K L} φ ψ := by
    apply HomologicalComplex.Hom.ext
    funext q
    change (if hq : q ≤ n then
        eqToHom (cochainToChainShiftObj_X_of_le n K hq) ≫ (φ + ψ).f (n - q) ≫
          eqToHom (cochainToChainShiftObj_X_of_le n L hq).symm
      else 0) =
      (if hq : q ≤ n then
        eqToHom (cochainToChainShiftObj_X_of_le n K hq) ≫ φ.f (n - q) ≫
          eqToHom (cochainToChainShiftObj_X_of_le n L hq).symm
      else 0) +
      (if hq : q ≤ n then
        eqToHom (cochainToChainShiftObj_X_of_le n K hq) ≫ ψ.f (n - q) ≫
          eqToHom (cochainToChainShiftObj_X_of_le n L hq).symm
      else 0)
    by_cases hq : q ≤ n
    · rw [dite_eq_left hq, dite_eq_left hq, dite_eq_left hq, HomologicalComplex.add_f_apply,
        Preadditive.add_comp, Preadditive.comp_add]
    · rw [dite_eq_right hq, dite_eq_right hq, dite_eq_right hq, add_zero]

end Preadditive

section Abelian

variable {A : Type*} [Category* A] [Abelian A]

/-- **Higher-degree homology vanishing of `PaperLib.CategoryTheory.cochainToChainShift`**: for
$q > n$, the degree-$q$ homology $H_q(K_{n-\bullet})$ is a zero object. -/
theorem isZero_cochainToChainShift_homology (n : ℕ) (K : CochainComplex A ℕ)
    (q : ℕ) (hq : n < q) :
    Limits.IsZero (((cochainToChainShift n).obj K).homology q) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_cochainToChainShiftObj_X n K q hq)

/-- Two morphisms of short complexes in an abelian category whose middle components agree induce
the same morphism on homology. -/
theorem shortComplex_homologyMap_ext_of_τ₂_eq {S₁ S₂ : ShortComplex A}
    {φ₁ φ₂ : S₁ ⟶ S₂} (h₂ : φ₁.τ₂ = φ₂.τ₂) :
    ShortComplex.homologyMap φ₁ = ShortComplex.homologyMap φ₂ := by
  rw [← cancel_mono S₂.homologyι, ShortComplex.homologyι_naturality,
    ShortComplex.homologyι_naturality]
  congr 1
  rw [← cancel_epi S₁.pOpcycles, ShortComplex.p_opcyclesMap, ShortComplex.p_opcyclesMap, h₂]

/-- Isomorphism on homology between two short complexes in an abelian category induced by a pair of
short-complex morphisms whose middle components are mutually inverse. -/
@[expose, simps]
noncomputable def shortComplexHomologyIsoOfCompEqId (S₁ S₂ : ShortComplex A)
    (φ : S₁ ⟶ S₂) (ψ : S₂ ⟶ S₁)
    (h12 : φ.τ₂ ≫ ψ.τ₂ = 𝟙 S₁.X₂) (h21 : ψ.τ₂ ≫ φ.τ₂ = 𝟙 S₂.X₂) :
    S₁.homology ≅ S₂.homology where
  hom := ShortComplex.homologyMap φ
  inv := ShortComplex.homologyMap ψ
  hom_inv_id := by
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_id]
    exact shortComplex_homologyMap_ext_of_τ₂_eq h12
  inv_hom_id := by
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_id]
    exact shortComplex_homologyMap_ext_of_τ₂_eq h21

private lemma shift_homologyIsoSc'_naturality (n : ℕ) {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    {i₁ q k₁ i₂ k₂ : ℕ} (hqn : q ≤ n)
    (hp₁ : (ComplexShape.down ℕ).prev q = i₁) (hn₁ : (ComplexShape.down ℕ).next q = k₁)
    (hp₂ : (ComplexShape.up ℕ).prev (n - q) = i₂) (hn₂ : (ComplexShape.up ℕ).next (n - q) = k₂)
    (αK : (cochainToChainShiftObj n K).sc' i₁ q k₁ ⟶ K.sc' i₂ (n - q) k₂)
    (αL : (cochainToChainShiftObj n L).sc' i₁ q k₁ ⟶ L.sc' i₂ (n - q) k₂)
    (hαK : αK.τ₂ = eqToHom (cochainToChainShiftObj_X_of_le n K hqn))
    (hαL : αL.τ₂ = eqToHom (cochainToChainShiftObj_X_of_le n L hqn)) :
    HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) q ≫
        (((cochainToChainShiftObj n L).homologyIsoSc' i₁ q k₁ hp₁ hn₁).hom ≫
          ShortComplex.homologyMap αL ≫
          (L.homologyIsoSc' i₂ (n - q) k₂ hp₂ hn₂).inv) =
      (((cochainToChainShiftObj n K).homologyIsoSc' i₁ q k₁ hp₁ hn₁).hom ≫
        ShortComplex.homologyMap αK ≫
        (K.homologyIsoSc' i₂ (n - q) k₂ hp₂ hn₂).inv) ≫
        HomologicalComplex.homologyMap φ (n - q) := by
  let f₁ : (cochainToChainShiftObj n K).sc q ⟶ (cochainToChainShiftObj n L).sc q :=
    (HomologicalComplex.shortComplexFunctor A (ComplexShape.down ℕ) q).map
      ((cochainToChainShift n).map φ)
  let f₂ : (cochainToChainShiftObj n L).sc q ⟶ L.sc (n - q) :=
    ((cochainToChainShiftObj n L).isoSc' i₁ q k₁ hp₁ hn₁).hom ≫ αL ≫
      (L.isoSc' i₂ (n - q) k₂ hp₂ hn₂).inv
  let g₁ : (cochainToChainShiftObj n K).sc q ⟶ K.sc (n - q) :=
    ((cochainToChainShiftObj n K).isoSc' i₁ q k₁ hp₁ hn₁).hom ≫ αK ≫
      (K.isoSc' i₂ (n - q) k₂ hp₂ hn₂).inv
  let g₂ : K.sc (n - q) ⟶ L.sc (n - q) :=
    (HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℕ) (n - q)).map φ
  have h : ShortComplex.homologyMap (f₁ ≫ f₂) = ShortComplex.homologyMap (g₁ ≫ g₂) := by
    apply shortComplex_homologyMap_ext_of_τ₂_eq
    simp only [f₁, f₂, g₁, g₂, ShortComplex.comp_τ₂, HomologicalComplex.shortComplexFunctor_map_τ₂,
      HomologicalComplex.isoSc', Iso.app_hom, Iso.app_inv,
      HomologicalComplex.natIsoSc'_hom_app_τ₂, HomologicalComplex.natIsoSc'_inv_app_τ₂, hαK, hαL]
    dsimp only [HomologicalComplex.sc, HomologicalComplex.sc',
      HomologicalComplex.shortComplexFunctor', HomologicalComplex.shortComplexFunctor]
    rw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
    have hmap : ((cochainToChainShift n).map φ :
        cochainToChainShiftObj n K ⟶ cochainToChainShiftObj n L).f q =
        eqToHom (cochainToChainShiftObj_X_of_le n K hqn) ≫ φ.f (n - q) ≫
          eqToHom (cochainToChainShiftObj_X_of_le n L hqn).symm :=
      cochainToChainShift_map_f_of_le n φ hqn
    rw [hmap, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  simp only [f₁, f₂, g₁, g₂, ShortComplex.homologyMap_comp] at h
  exact h

private lemma homologyMap_eqToIso_hom {K L : CochainComplex A ℕ} (φ : K ⟶ L) {i j : ℕ}
    (h : i = j) :
    HomologicalComplex.homologyMap φ i ≫ (eqToIso (congrArg (fun m ↦ L.homology m) h)).hom =
      (eqToIso (congrArg (fun m ↦ K.homology m) h)).hom ≫ HomologicalComplex.homologyMap φ j := by
  subst h
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]

/-- Auxiliary top-degree homology isomorphism targeting $H^{n-n}(K^\bullet)$ for $n > 0$. -/
@[expose]
noncomputable def cochainToChainShiftHomologyTopIsoAux (n : ℕ) (K : CochainComplex A ℕ)
    (hn : 0 < n) :
    ((cochainToChainShift n).obj K).homology n ≅ K.homology (n - n) :=
  ((cochainToChainShiftObj n K).homologyIsoSc' (n + 1) n (n - 1)
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.down_Rel]; omega))) ≪≫
    shortComplexHomologyIsoOfCompEqId _ _
      (cochainToChainShiftTopScHom n K hn) (cochainToChainShiftTopScInv n K hn)
      (by
        dsimp only [cochainToChainShiftTopScHom, cochainToChainShiftTopScInv,
          HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        simp only [eqToHom_trans, eqToHom_refl])
      (by
        dsimp only [cochainToChainShiftTopScHom, cochainToChainShiftTopScInv,
          HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        simp only [eqToHom_trans, eqToHom_refl]) ≪≫
    (K.homologyIsoSc' (n - n) (n - n) (n - (n - 1))
      ((ComplexShape.up ℕ).prev_eq_self (n - n)
        (fun hk ↦ by rw [ComplexShape.up_Rel] at hk; omega))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).symm

/-- **Top-degree homology isomorphism $H_n(K_{n-\bullet}) \cong H^0(K^\bullet)$** for $n > 0$. -/
@[expose]
noncomputable def cochainToChainShiftHomologyTopIso (n : ℕ) (K : CochainComplex A ℕ)
    (hn : 0 < n) :
    ((cochainToChainShift n).obj K).homology n ≅ K.homology 0 :=
  cochainToChainShiftHomologyTopIsoAux n K hn ≪≫
    eqToIso (congrArg (fun m ↦ K.homology m) (Nat.sub_self n))

private lemma cochainToChainShiftHomologyTopIsoAux_hom_naturality (n : ℕ)
    {K L : CochainComplex A ℕ} (φ : K ⟶ L) (hn : 0 < n) :
    HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) n ≫
        (cochainToChainShiftHomologyTopIsoAux n L hn).hom =
      (cochainToChainShiftHomologyTopIsoAux n K hn).hom ≫
        HomologicalComplex.homologyMap φ (n - n) := by
  have h := shift_homologyIsoSc'_naturality n φ (le_refl n)
    (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]))
    (ComplexShape.next_eq' _ (by rw [ComplexShape.down_Rel]; omega))
    ((ComplexShape.up ℕ).prev_eq_self (n - n) (fun hk ↦ by rw [ComplexShape.up_Rel] at hk; omega))
    (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))
    (cochainToChainShiftTopScHom n K hn) (cochainToChainShiftTopScHom n L hn) rfl rfl
  dsimp only [cochainToChainShiftHomologyTopIsoAux, cochainToChainShift] at h ⊢
  simpa only [Iso.trans_hom, Iso.symm_hom, shortComplexHomologyIsoOfCompEqId_hom] using h

/-- **Naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyTopIso`**: for $n > 0$,
the top-degree homology isomorphism $H_n(K_{n-\bullet}) \cong H^0(K^\bullet)$ commutes with
`HomologicalComplex.homologyMap`. -/
@[reassoc (attr := simp)]
theorem cochainToChainShiftHomologyTopIso_hom_naturality (n : ℕ) {K L : CochainComplex A ℕ}
    (φ : K ⟶ L) (hn : 0 < n) :
    HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) n ≫
        (cochainToChainShiftHomologyTopIso n L hn).hom =
      (cochainToChainShiftHomologyTopIso n K hn).hom ≫
        HomologicalComplex.homologyMap φ 0 := by
  dsimp only [cochainToChainShiftHomologyTopIso, Iso.trans_hom]
  rw [← Category.assoc, cochainToChainShiftHomologyTopIsoAux_hom_naturality, Category.assoc,
    homologyMap_eqToIso_hom φ (Nat.sub_self n), Category.assoc]

/-- Inverse naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyTopIso`. -/
@[reassoc (attr := simp)]
theorem cochainToChainShiftHomologyTopIso_inv_naturality (n : ℕ) {K L : CochainComplex A ℕ}
    (φ : K ⟶ L) (hn : 0 < n) :
    HomologicalComplex.homologyMap φ 0 ≫
        (cochainToChainShiftHomologyTopIso n L hn).inv =
      (cochainToChainShiftHomologyTopIso n K hn).inv ≫
        HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) n := by
  rw [Iso.comp_inv_eq, Category.assoc, cochainToChainShiftHomologyTopIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- **Homology of `PaperLib.CategoryTheory.cochainToChainShift` in positive degrees**: for
$0 < q \le n$, there is a canonical isomorphism $H_q(K_{n-\bullet}) \cong H^{n-q}(K^\bullet)$. -/
noncomputable def cochainToChainShiftHomologyIso (n : ℕ) (K : CochainComplex A ℕ)
    (q : ℕ) (hq0 : 0 < q) (hqn : q ≤ n) :
    ((cochainToChainShift n).obj K).homology q ≅ K.homology (n - q) :=
  if hqlt : q < n then
    ((cochainToChainShiftObj n K).homologyIsoSc' (q + 1) q (q - 1)
        (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]))
        (ComplexShape.next_eq' _ (by rw [ComplexShape.down_Rel]; omega))) ≪≫
      ShortComplex.homologyMapIso (cochainToChainShiftScMidIso n K q hq0 hqlt) ≪≫
      (K.homologyIsoSc' (n - (q + 1)) (n - q) (n - (q - 1))
        (ComplexShape.prev_eq' _ (by rw [ComplexShape.up_Rel]; omega))
        (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).symm
  else
    eqToIso (congrArg (fun m ↦ ((cochainToChainShift n).obj K).homology m) (by omega : q = n)) ≪≫
      cochainToChainShiftHomologyTopIsoAux n K (by omega) ≪≫
      eqToIso (congrArg (fun m ↦ K.homology m) (by omega : n - n = n - q))

/-- For strictly intermediate degrees $0 < q < n$, `cochainToChainShiftHomologyIso` agrees with the
homology isomorphism induced by `cochainToChainShiftScIso`. -/
theorem cochainToChainShiftHomologyIso_of_lt (n : ℕ) (K : CochainComplex A ℕ)
    {q : ℕ} (hq0 : 0 < q) (hqlt : q < n) :
    cochainToChainShiftHomologyIso n K q hq0 (le_of_lt hqlt) =
      ShortComplex.homologyMapIso (cochainToChainShiftScIso n K q hq0 hqlt) :=
  (dite_eq_left hqlt).trans (Iso.ext
    ((ShortComplex.homologyMap_comp _ _).trans
      (congrArg (_ ≫ ·) (ShortComplex.homologyMap_comp _ _))).symm)

/-- At top degree $q = n > 0$, `cochainToChainShiftHomologyIso` agrees with
`cochainToChainShiftHomologyTopIso` transported along $n - n = 0$. -/
theorem cochainToChainShiftHomologyIso_self (n : ℕ) (K : CochainComplex A ℕ) (hn : 0 < n) :
    cochainToChainShiftHomologyIso n K n hn (le_refl n) =
      cochainToChainShiftHomologyTopIso n K hn ≪≫
        eqToIso (congrArg (fun m ↦ K.homology m) (Nat.sub_self n).symm) := by
  dsimp only [cochainToChainShiftHomologyIso, cochainToChainShiftHomologyTopIso]
  rw [dite_eq_right (lt_irrefl n)]
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl, Iso.trans_assoc, eqToIso_trans]

/-- **Naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyIso`**: for any cochain
morphism $\varphi : K^\bullet \to L^\bullet$ and any $0 < q \le n$, the positive-degree homology
isomorphism commutes with `HomologicalComplex.homologyMap`. -/
@[reassoc (attr := simp)]
theorem cochainToChainShiftHomologyIso_hom_naturality (n : ℕ) {K L : CochainComplex A ℕ}
    (φ : K ⟶ L) (q : ℕ) (hq0 : 0 < q) (hqn : q ≤ n) :
    HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) q ≫
        (cochainToChainShiftHomologyIso n L q hq0 hqn).hom =
      (cochainToChainShiftHomologyIso n K q hq0 hqn).hom ≫
        HomologicalComplex.homologyMap φ (n - q) := by
  rcases lt_or_eq_of_le hqn with hqlt | rfl
  · have h := shift_homologyIsoSc'_naturality n φ hqn
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.down_Rel]; omega))
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.up_Rel]; omega))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))
      (cochainToChainShiftScMidIso n K q hq0 hqlt).hom
      (cochainToChainShiftScMidIso n L q hq0 hqlt).hom rfl rfl
    dsimp only [cochainToChainShiftHomologyIso, cochainToChainShift] at h ⊢
    rw [dite_eq_left hqlt, dite_eq_left hqlt]
    simpa only [Iso.trans_hom, Iso.symm_hom, ShortComplex.homologyMapIso_hom] using h
  · dsimp only [cochainToChainShiftHomologyIso]
    rw [dite_eq_right (lt_irrefl q), dite_eq_right (lt_irrefl q)]
    simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact cochainToChainShiftHomologyTopIsoAux_hom_naturality q φ hq0

/-- Inverse naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyIso`. -/
@[reassoc (attr := simp)]
theorem cochainToChainShiftHomologyIso_inv_naturality (n : ℕ) {K L : CochainComplex A ℕ}
    (φ : K ⟶ L) (q : ℕ) (hq0 : 0 < q) (hqn : q ≤ n) :
    HomologicalComplex.homologyMap φ (n - q) ≫
        (cochainToChainShiftHomologyIso n L q hq0 hqn).inv =
      (cochainToChainShiftHomologyIso n K q hq0 hqn).inv ≫
        HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) q := by
  rw [Iso.comp_inv_eq, Category.assoc, cochainToChainShiftHomologyIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- Auxiliary degree-zero homology isomorphism targeting $H^{n-0}(K^\bullet)$ when $d^n = 0$. -/
noncomputable def cochainToChainShiftHomologyZeroIsoAux (n : ℕ) (K : CochainComplex A ℕ)
    (hd : K.d n (n + 1) = 0) :
    ((cochainToChainShift n).obj K).homology 0 ≅ K.homology (n - 0) :=
  have hprevK : (ComplexShape.up ℕ).prev (n - 0) = n - 1 :=
    if hn : 0 < n then
      ComplexShape.prev_eq' _ (by rw [ComplexShape.up_Rel]; omega)
    else
      (by obtain rfl : n = 0 := by omega
          exact (ComplexShape.up ℕ).prev_eq_self 0
            (fun hk ↦ by rw [ComplexShape.up_Rel] at hk; omega))
  ((cochainToChainShiftObj n K).homologyIsoSc' 1 0 0
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]; rfl))
      ((ComplexShape.down ℕ).next_eq_self 0
        (fun hk ↦ by rw [ComplexShape.down_Rel] at hk; omega))) ≪≫
    shortComplexHomologyIsoOfCompEqId _ _
      (cochainToChainShiftZeroScHom n K hd) (cochainToChainShiftZeroScInv n K)
      (by
        dsimp only [cochainToChainShiftZeroScHom, cochainToChainShiftZeroScInv,
          HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        rw [eqToHom_trans, eqToHom_refl])
      (by
        dsimp only [cochainToChainShiftZeroScHom, cochainToChainShiftZeroScInv,
          HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        rw [eqToHom_trans, eqToHom_refl]) ≪≫
    (K.homologyIsoSc' (n - 1) (n - 0) (n + 1) hprevK
      (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).symm

/-- **Degree-zero homology of `PaperLib.CategoryTheory.cochainToChainShift` for cochain complexes
with $d^n = 0$**: when $d^n : K^n \to K^{n+1}$ vanishes,
$H_0(K_{n-\bullet}) \cong H^n(K^\bullet)$. -/
noncomputable def cochainToChainShiftHomologyZeroIso (n : ℕ) (K : CochainComplex A ℕ)
    (hd : K.d n (n + 1) = 0) :
    ((cochainToChainShift n).obj K).homology 0 ≅ K.homology n :=
  cochainToChainShiftHomologyZeroIsoAux n K hd ≪≫
    eqToIso (congrArg (fun m ↦ K.homology m) (Nat.sub_zero n))

private lemma cochainToChainShiftHomologyZeroIsoAux_hom_naturality (n : ℕ)
    {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    (hdK : K.d n (n + 1) = 0) (hdL : L.d n (n + 1) = 0) :
    HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) 0 ≫
        (cochainToChainShiftHomologyZeroIsoAux n L hdL).hom =
      (cochainToChainShiftHomologyZeroIsoAux n K hdK).hom ≫
        HomologicalComplex.homologyMap φ (n - 0) := by
  have hprevK : (ComplexShape.up ℕ).prev (n - 0) = n - 1 :=
    if hn : 0 < n then
      ComplexShape.prev_eq' _ (by rw [ComplexShape.up_Rel]; omega)
    else
      (by obtain rfl : n = 0 := by omega
          exact (ComplexShape.up ℕ).prev_eq_self 0
            (fun hk ↦ by rw [ComplexShape.up_Rel] at hk; omega))
  have h := shift_homologyIsoSc'_naturality n φ (Nat.zero_le n)
    (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]; rfl))
    ((ComplexShape.down ℕ).next_eq_self 0 (fun hk ↦ by rw [ComplexShape.down_Rel] at hk; omega))
    hprevK
    (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))
    (cochainToChainShiftZeroScHom n K hdK) (cochainToChainShiftZeroScHom n L hdL) rfl rfl
  dsimp only [cochainToChainShiftHomologyZeroIsoAux, cochainToChainShift] at h ⊢
  simpa only [Iso.trans_hom, Iso.symm_hom, shortComplexHomologyIsoOfCompEqId_hom] using h

/-- **Naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyZeroIso`**: for any cochain
morphism $\varphi : K^\bullet \to L^\bullet$ between cochain complexes with $d^n = 0$, the
degree-zero homology isomorphism commutes with `HomologicalComplex.homologyMap`. -/
@[reassoc (attr := simp)]
theorem cochainToChainShiftHomologyZeroIso_hom_naturality (n : ℕ)
    {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    (hdK : K.d n (n + 1) = 0) (hdL : L.d n (n + 1) = 0) :
    HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) 0 ≫
        (cochainToChainShiftHomologyZeroIso n L hdL).hom =
      (cochainToChainShiftHomologyZeroIso n K hdK).hom ≫
        HomologicalComplex.homologyMap φ n := by
  dsimp only [cochainToChainShiftHomologyZeroIso, Iso.trans_hom]
  rw [← Category.assoc, cochainToChainShiftHomologyZeroIsoAux_hom_naturality n φ hdK hdL,
    Category.assoc, homologyMap_eqToIso_hom φ (Nat.sub_zero n), Category.assoc]

/-- Inverse naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyZeroIso`. -/
@[reassoc (attr := simp)]
theorem cochainToChainShiftHomologyZeroIso_inv_naturality (n : ℕ)
    {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    (hdK : K.d n (n + 1) = 0) (hdL : L.d n (n + 1) = 0) :
    HomologicalComplex.homologyMap φ n ≫
        (cochainToChainShiftHomologyZeroIso n L hdL).inv =
      (cochainToChainShiftHomologyZeroIso n K hdK).inv ≫
        HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) 0 := by
  rw [Iso.comp_inv_eq, Category.assoc,
    cochainToChainShiftHomologyZeroIso_hom_naturality n φ hdK hdL, Iso.inv_hom_id_assoc]

/-- **Homology of `PaperLib.CategoryTheory.cochainToChainShift` in all degrees $q \le n$**: for
any cochain complex $K^\bullet$ with $d^n = 0$ (in particular, any cochain complex concentrated in
degrees $\le n$) and any $q \le n$, $H_q(K_{n-\bullet}) \cong H^{n-q}(K^\bullet)$. -/
noncomputable def cochainToChainShiftHomologyIsoOfTruncated (n : ℕ) (K : CochainComplex A ℕ)
    (hd : K.d n (n + 1) = 0) (q : ℕ) (hqn : q ≤ n) :
    ((cochainToChainShift n).obj K).homology q ≅ K.homology (n - q) :=
  if hq0 : 0 < q then
    cochainToChainShiftHomologyIso n K q hq0 hqn
  else
    eqToIso (congrArg (fun m ↦ ((cochainToChainShift n).obj K).homology m) (by omega : q = 0)) ≪≫
      cochainToChainShiftHomologyZeroIso n K hd ≪≫
      eqToIso (congrArg (fun m ↦ K.homology m) (by omega : n = n - q))

/-- In degree $q = 0$, `cochainToChainShiftHomologyIsoOfTruncated` reduces to
`cochainToChainShiftHomologyZeroIso`. -/
@[simp, grind =]
theorem cochainToChainShiftHomologyIsoOfTruncated_zero (n : ℕ) (K : CochainComplex A ℕ)
    (hd : K.d n (n + 1) = 0) :
    cochainToChainShiftHomologyIsoOfTruncated n K hd 0 (Nat.zero_le n) =
      cochainToChainShiftHomologyZeroIso n K hd := by
  dsimp only [cochainToChainShiftHomologyIsoOfTruncated]
  rw [dite_eq_right (lt_irrefl 0)]
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]

/-- In positive degree $0 < q \le n$, `cochainToChainShiftHomologyIsoOfTruncated` reduces to
`cochainToChainShiftHomologyIso`. -/
theorem cochainToChainShiftHomologyIsoOfTruncated_of_pos (n : ℕ) (K : CochainComplex A ℕ)
    (hd : K.d n (n + 1) = 0) {q : ℕ} (hq0 : 0 < q) (hqn : q ≤ n) :
    cochainToChainShiftHomologyIsoOfTruncated n K hd q hqn =
      cochainToChainShiftHomologyIso n K q hq0 hqn :=
  dite_eq_left hq0

/-- In successor degree $q + 1 \le n$, `cochainToChainShiftHomologyIsoOfTruncated` reduces to
`cochainToChainShiftHomologyIso`. -/
@[simp, grind =]
theorem cochainToChainShiftHomologyIsoOfTruncated_succ (n : ℕ) (K : CochainComplex A ℕ)
    (hd : K.d n (n + 1) = 0) (q : ℕ) (hqn : q + 1 ≤ n) :
    cochainToChainShiftHomologyIsoOfTruncated n K hd (q + 1) hqn =
      cochainToChainShiftHomologyIso n K (q + 1) (Nat.succ_pos q) hqn :=
  cochainToChainShiftHomologyIsoOfTruncated_of_pos n K hd (Nat.succ_pos q) hqn

/-- **Naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfTruncated`**: for any
cochain morphism $\varphi : K^\bullet \to L^\bullet$ between cochain complexes with $d^n = 0$ and
any $q \le n$, the homology isomorphism commutes with `HomologicalComplex.homologyMap`. -/
@[reassoc (attr := simp)]
theorem cochainToChainShiftHomologyIsoOfTruncated_hom_naturality (n : ℕ)
    {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    (hdK : K.d n (n + 1) = 0) (hdL : L.d n (n + 1) = 0) (q : ℕ) (hqn : q ≤ n) :
    HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) q ≫
        (cochainToChainShiftHomologyIsoOfTruncated n L hdL q hqn).hom =
      (cochainToChainShiftHomologyIsoOfTruncated n K hdK q hqn).hom ≫
        HomologicalComplex.homologyMap φ (n - q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp only [cochainToChainShiftHomologyIsoOfTruncated_zero, Nat.sub_zero]
    exact cochainToChainShiftHomologyZeroIso_hom_naturality n φ hdK hdL
  · rw [cochainToChainShiftHomologyIsoOfTruncated_of_pos n L hdL hq0 hqn,
      cochainToChainShiftHomologyIsoOfTruncated_of_pos n K hdK hq0 hqn]
    exact cochainToChainShiftHomologyIso_hom_naturality n φ q hq0 hqn

/-- Inverse naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfTruncated`. -/
@[reassoc (attr := simp)]
theorem cochainToChainShiftHomologyIsoOfTruncated_inv_naturality (n : ℕ)
    {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    (hdK : K.d n (n + 1) = 0) (hdL : L.d n (n + 1) = 0) (q : ℕ) (hqn : q ≤ n) :
    HomologicalComplex.homologyMap φ (n - q) ≫
        (cochainToChainShiftHomologyIsoOfTruncated n L hdL q hqn).inv =
      (cochainToChainShiftHomologyIsoOfTruncated n K hdK q hqn).inv ≫
        HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) q := by
  rw [Iso.comp_inv_eq, Category.assoc,
    cochainToChainShiftHomologyIsoOfTruncated_hom_naturality n φ hdK hdL q hqn,
    Iso.inv_hom_id_assoc]

/-- Specialization of `PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfTruncated` when
$K^{n+1}$ is a zero object, giving $H_q(K_{n-\bullet}) \cong H^{n-q}(K^\bullet)$ for all
$q \le n$. -/
@[expose]
noncomputable def cochainToChainShiftHomologyIsoOfIsZeroX (n : ℕ) (K : CochainComplex A ℕ)
    (hK : Limits.IsZero (K.X (n + 1))) (q : ℕ) (hqn : q ≤ n) :
    ((cochainToChainShift n).obj K).homology q ≅ K.homology (n - q) :=
  cochainToChainShiftHomologyIsoOfTruncated n K (hK.eq_of_tgt _ _) q hqn

/-- Definitional expansion of `cochainToChainShiftHomologyIsoOfIsZeroX` in terms of
`cochainToChainShiftHomologyIsoOfTruncated`. -/
@[simp, grind =]
theorem cochainToChainShiftHomologyIsoOfIsZeroX_eq (n : ℕ) (K : CochainComplex A ℕ)
    (hK : Limits.IsZero (K.X (n + 1))) (q : ℕ) (hqn : q ≤ n) :
    cochainToChainShiftHomologyIsoOfIsZeroX n K hK q hqn =
      cochainToChainShiftHomologyIsoOfTruncated n K (hK.eq_of_tgt _ _) q hqn :=
  rfl

/-- Naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfIsZeroX`. -/
@[reassoc]
theorem cochainToChainShiftHomologyIsoOfIsZeroX_hom_naturality (n : ℕ)
    {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    (hK : Limits.IsZero (K.X (n + 1))) (hL : Limits.IsZero (L.X (n + 1)))
    (q : ℕ) (hqn : q ≤ n) :
    HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) q ≫
        (cochainToChainShiftHomologyIsoOfIsZeroX n L hL q hqn).hom =
      (cochainToChainShiftHomologyIsoOfIsZeroX n K hK q hqn).hom ≫
        HomologicalComplex.homologyMap φ (n - q) :=
  cochainToChainShiftHomologyIsoOfTruncated_hom_naturality n φ
    (hK.eq_of_tgt _ _) (hL.eq_of_tgt _ _) q hqn

/-- Inverse naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfIsZeroX`. -/
@[reassoc]
theorem cochainToChainShiftHomologyIsoOfIsZeroX_inv_naturality (n : ℕ)
    {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    (hK : Limits.IsZero (K.X (n + 1))) (hL : Limits.IsZero (L.X (n + 1)))
    (q : ℕ) (hqn : q ≤ n) :
    HomologicalComplex.homologyMap φ (n - q) ≫
        (cochainToChainShiftHomologyIsoOfIsZeroX n L hL q hqn).inv =
      (cochainToChainShiftHomologyIsoOfIsZeroX n K hK q hqn).inv ≫
        HomologicalComplex.homologyMap ((cochainToChainShift n).map φ) q :=
  cochainToChainShiftHomologyIsoOfTruncated_inv_naturality n φ
    (hK.eq_of_tgt _ _) (hL.eq_of_tgt _ _) q hqn

/-- Specialization of `PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfTruncated` to the
restriction to $\mathbb{N}$ of a $\mathbb{Z}$-indexed cochain complex $K^\bullet$ satisfying
`[K.IsStrictlyLE n]`. -/
@[expose]
noncomputable def cochainToChainShiftHomologyIsoOfIsStrictlyLE (n : ℕ)
    (K : CochainComplex A ℤ) [K.IsStrictlyLE n] (q : ℕ) (hqn : q ≤ n) :
    ((cochainToChainShift n).obj (K.restriction ComplexShape.embeddingUpNat)).homology q ≅
      (K.restriction ComplexShape.embeddingUpNat).homology (n - q) :=
  cochainToChainShiftHomologyIsoOfTruncated n (K.restriction ComplexShape.embeddingUpNat)
    ((K.isZero_of_isStrictlyLE n ↑(n + 1) (by omega)).eq_of_tgt _ _) q hqn

/-- Definitional expansion of `cochainToChainShiftHomologyIsoOfIsStrictlyLE` in terms of
`cochainToChainShiftHomologyIsoOfTruncated`. -/
@[simp, grind =]
theorem cochainToChainShiftHomologyIsoOfIsStrictlyLE_eq (n : ℕ)
    (K : CochainComplex A ℤ) [K.IsStrictlyLE n] (q : ℕ) (hqn : q ≤ n) :
    cochainToChainShiftHomologyIsoOfIsStrictlyLE n K q hqn =
      cochainToChainShiftHomologyIsoOfTruncated n (K.restriction ComplexShape.embeddingUpNat)
        ((K.isZero_of_isStrictlyLE n ↑(n + 1) (by omega)).eq_of_tgt _ _) q hqn :=
  rfl

/-- Naturality of `PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfIsStrictlyLE`. -/
@[reassoc]
theorem cochainToChainShiftHomologyIsoOfIsStrictlyLE_hom_naturality (n : ℕ)
    {K L : CochainComplex A ℤ} [CochainComplex.IsStrictlyLE K n]
    [CochainComplex.IsStrictlyLE L n] (φ : K ⟶ L)
    (q : ℕ) (hqn : q ≤ n) :
    HomologicalComplex.homologyMap
        ((cochainToChainShift n).map
          (HomologicalComplex.restrictionMap φ ComplexShape.embeddingUpNat)) q ≫
        (cochainToChainShiftHomologyIsoOfIsStrictlyLE n L q hqn).hom =
      (cochainToChainShiftHomologyIsoOfIsStrictlyLE n K q hqn).hom ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.restrictionMap φ ComplexShape.embeddingUpNat) (n - q) :=
  cochainToChainShiftHomologyIsoOfTruncated_hom_naturality n _ _ _ q hqn

/-- Inverse naturality of
`PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfIsStrictlyLE`. -/
@[reassoc]
theorem cochainToChainShiftHomologyIsoOfIsStrictlyLE_inv_naturality (n : ℕ)
    {K L : CochainComplex A ℤ} [CochainComplex.IsStrictlyLE K n]
    [CochainComplex.IsStrictlyLE L n] (φ : K ⟶ L)
    (q : ℕ) (hqn : q ≤ n) :
    HomologicalComplex.homologyMap
        (HomologicalComplex.restrictionMap φ ComplexShape.embeddingUpNat) (n - q) ≫
        (cochainToChainShiftHomologyIsoOfIsStrictlyLE n L q hqn).inv =
      (cochainToChainShiftHomologyIsoOfIsStrictlyLE n K q hqn).inv ≫
        HomologicalComplex.homologyMap
          ((cochainToChainShift n).map
            (HomologicalComplex.restrictionMap φ ComplexShape.embeddingUpNat)) q :=
  cochainToChainShiftHomologyIsoOfTruncated_inv_naturality n _ _ _ q hqn

end Abelian

section AddCommGrpWitness

/-- Concrete non-degenerate cochain complex in `AddCommGrpCat.{0}` with degree-$i$ term
$\mathbb{Z}$ and multiplication-by-$2$ differential
$\mathbb{Z} \xrightarrow{\times 2} \mathbb{Z}$ from degree $0$ to degree $1$ (and zero
elsewhere). -/
@[expose]
def mulTwoCochainComplex : CochainComplex AddCommGrpCat.{0} ℕ where
  X _ := AddCommGrpCat.of ℤ
  d i j :=
    if i = 0 ∧ j = 1 then
      AddCommGrpCat.ofHom (AddMonoidHom.id ℤ + AddMonoidHom.id ℤ)
    else 0
  shape i j hij := by
    rw [ComplexShape.up_Rel] at hij
    exact ite_eq_right (by omega : ¬ (i = 0 ∧ j = 1))
  d_comp_d' i j k hij hjk := by
    rw [ComplexShape.up_Rel] at hij hjk
    by_cases hi : i = 0
    · rw [ite_eq_right (by omega : ¬ (j = 0 ∧ k = 1)), comp_zero]
    · rw [ite_eq_right (by omega : ¬ (i = 0 ∧ j = 1)), zero_comp]

/-- Every degree-$i$ object of `mulTwoCochainComplex` is $\mathbb{Z}$. -/
@[simp, grind =]
theorem mulTwoCochainComplex_X (i : ℕ) :
    mulTwoCochainComplex.X i = AddCommGrpCat.of ℤ :=
  rfl

/-- Explicit differential formula for `mulTwoCochainComplex`. -/
theorem mulTwoCochainComplex_d (i j : ℕ) :
    mulTwoCochainComplex.d i j =
      if i = 0 ∧ j = 1 then
        AddCommGrpCat.ofHom (AddMonoidHom.id ℤ + AddMonoidHom.id ℤ)
      else 0 :=
  rfl

/-- The differential $d^{0,1}$ of `mulTwoCochainComplex` is multiplication by $2$ on
$\mathbb{Z}$. -/
@[simp, grind =]
theorem mulTwoCochainComplex_d_zero_one :
    mulTwoCochainComplex.d 0 1 = AddCommGrpCat.ofHom (AddMonoidHom.id ℤ + AddMonoidHom.id ℤ) :=
  rfl

/-- All differentials of `mulTwoCochainComplex` other than $d^{0,1}$ vanish. -/
theorem mulTwoCochainComplex_d_of_ne {i j : ℕ} (h : ¬ (i = 0 ∧ j = 1)) :
    mulTwoCochainComplex.d i j = 0 :=
  ite_eq_right h

/-- The differential $d^{1,2}$ of `mulTwoCochainComplex` is zero. -/
@[simp, grind =]
theorem mulTwoCochainComplex_d_one_two :
    mulTwoCochainComplex.d 1 2 = 0 :=
  mulTwoCochainComplex_d_of_ne (by omega)

/-- **Non-zero differential witness**: the differential $d^{0,1} : \mathbb{Z} \to \mathbb{Z}$ of
`PaperLib.CategoryTheory.mulTwoCochainComplex` is non-zero. -/
theorem mulTwoCochainComplex_d_zero_one_ne_zero :
    mulTwoCochainComplex.d 0 1 ≠ 0 := by
  intro h
  have h0 : AddCommGrpCat.ofHom (AddMonoidHom.id ℤ + AddMonoidHom.id ℤ) =
      (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) :=
    mulTwoCochainComplex_d_zero_one.symm.trans h
  have h1 := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ ↦ f.hom (1 : ℤ)) h0
  simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.add_apply, AddMonoidHom.id_apply,
    AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] at h1
  omega

/-- **Non-zero cohomology witness**: $H^1$ of `PaperLib.CategoryTheory.mulTwoCochainComplex`
(isomorphic to $\mathbb{Z}/2\mathbb{Z}$) is not a zero object in `AddCommGrpCat.{0}`. -/
theorem not_isZero_mulTwoCochainComplex_homology_one :
    ¬ Limits.IsZero (mulTwoCochainComplex.homology 1) := by
  intro hz
  have hsc : Limits.IsZero (mulTwoCochainComplex.sc' 0 1 2).homology :=
    hz.of_iso (ShortComplex.homologyMapIso (mulTwoCochainComplex.isoSc' 0 1 2
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.up_Rel]; rfl))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; rfl)))).symm
  have hex : (mulTwoCochainComplex.sc' 0 1 2).Exact :=
    (mulTwoCochainComplex.sc' 0 1 2).exact_iff_isZero_homology.mpr hsc
  have hg : (mulTwoCochainComplex.sc' 0 1 2).g = 0 := mulTwoCochainComplex_d_one_two
  have hepi : Epi (mulTwoCochainComplex.d 0 1) := hex.epi_f hg
  have hepi' : Epi (AddCommGrpCat.ofHom (AddMonoidHom.id ℤ + AddMonoidHom.id ℤ)) := by
    rw [mulTwoCochainComplex_d_zero_one] at hepi
    exact hepi
  rw [AddCommGrpCat.epi_iff_surjective] at hepi'
  obtain ⟨x, hx⟩ := hepi' (1 : ℤ)
  simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.add_apply, AddMonoidHom.id_apply] at hx
  omega

/-- **Non-zero shifted homology witness**: in degree $0$, the shifted chain complex
`(cochainToChainShift 1).obj mulTwoCochainComplex` has non-zero homology
$H_0(K_{1-\bullet}) \cong H^1(K^\bullet) \cong \mathbb{Z}/2\mathbb{Z}$. -/
theorem not_isZero_cochainToChainShift_mulTwo_homology_zero :
    ¬ Limits.IsZero (((cochainToChainShift 1).obj mulTwoCochainComplex).homology 0) :=
  fun hz ↦ not_isZero_mulTwoCochainComplex_homology_one
    (hz.of_iso (cochainToChainShiftHomologyZeroIso 1 mulTwoCochainComplex
      mulTwoCochainComplex_d_one_two).symm)

/-- **Higher-degree shifted homology vanishing witness**: in degree $2 > 1$, the shifted chain
complex `(cochainToChainShift 1).obj mulTwoCochainComplex` has zero homology. -/
theorem isZero_cochainToChainShift_mulTwo_homology_two :
    Limits.IsZero (((cochainToChainShift 1).obj mulTwoCochainComplex).homology 2) :=
  isZero_cochainToChainShift_homology 1 mulTwoCochainComplex 2 (by omega)

/-- **Nontriviality witness for $H^1$ of `PaperLib.CategoryTheory.mulTwoCochainComplex`**: the
underlying type of `mulTwoCochainComplex.homology 1` is nontrivial. -/
theorem nontrivial_mulTwoCochainComplex_homology_one :
    Nontrivial (mulTwoCochainComplex.homology 1) :=
  not_subsingleton_iff_nontrivial.mp fun h ↦
    not_isZero_mulTwoCochainComplex_homology_one (AddCommGrpCat.isZero_iff_subsingleton.mpr h)

/-- **Nontriviality witness for $H_0$ of `(cochainToChainShift 1).obj mulTwoCochainComplex`**:
the underlying type of `((cochainToChainShift 1).obj mulTwoCochainComplex).homology 0` is
nontrivial. -/
theorem nontrivial_cochainToChainShift_mulTwo_homology_zero :
    Nontrivial (((cochainToChainShift 1).obj mulTwoCochainComplex).homology 0) :=
  not_subsingleton_iff_nontrivial.mp fun h ↦
    not_isZero_cochainToChainShift_mulTwo_homology_zero
      (AddCommGrpCat.isZero_iff_subsingleton.mpr h)

end AddCommGrpWitness

end PaperLib.CategoryTheory
