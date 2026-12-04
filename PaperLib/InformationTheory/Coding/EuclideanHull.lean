module

public import PaperLib.FieldTheory.QuadraticForm.FinitePointCount
public import PaperLib.InformationTheory.Coding.Hull
public import TauCeti.InformationTheory.Coding.Equivalence

import TauCeti.InformationTheory.Coding.Duality

/-!
# Euclidean Hulls, LCD Dehulling, Square Classes, and Self-Orthogonal Counts

For a linear code $C \le R^\iota$ on a finite coordinate set $\iota$, its *Euclidean hull*
$\mathrm{Hull}(C) = C \cap C^\perp$ (Assmus and Key, 1990; Sendrier, 1997; formalized in
`PaperLib.InformationTheory.Coding.Hull`) measures the overlap between $C$ and its Euclidean
dual $C^\perp$: it vanishes precisely when $C$ is linear complementary dual (*LCD*, Massey, 1992)
and equals $C$ precisely when $C$ is self-orthogonal.

Over a field $K$, every linear code admits an *LCD complement* (*dehulling*)
$C = \mathrm{Hull}(C) \oplus T$ where $T \le C$ is itself an LCD code. Over a finite field $K$ of
odd characteristic ($2 \in K^\times$), restricting the ambient standard dot-product quadratic form
$Q_{\mathrm{E}}(v) = v \cdot v$ to any LCD complement $T$ yields a regular quadratic space whose
Gram-determinant character $\chi_C \in \{1, -1\}$ is independent of the choice of $T$. Together
with the hull dimension $h = \dim_K \mathrm{Hull}(C)$, the Euclidean square class $\chi_C$ governs
the duality transformation $\chi_{C^\perp} = \chi_C \eta(-1)^h$, the existence criterion for
Euclidean self-dual codes in even length $2 k$, and the count of self-orthogonal codewords outside
the hull (`PaperLib.InformationTheory.Coding.LCDCodeMass` and
`PaperLib.InformationTheory.Coding.HollowCodeMass` build on this module for the
Carlet–Mesnager–Tang–Qi and Li–Shi–Ling mass formulas).

## Main declarations

- `Submodule.euclideanHull_eq_bot_iff_isLCD`,
  `Submodule.euclideanHull_eq_self_iff_isSelfOrthogonal`,
  `Submodule.finrank_euclideanHull_le_finrank`,
  `Submodule.finrank_euclideanHull_le_card_sub_finrank`,
  `Submodule.two_mul_finrank_euclideanHull_le_card`,
  `Matrix.checkedBy_fromRows_of_isGeneratorMatrix_dual`: equivalence, dimension bounds, and
  stacked generator-kernel properties of the Euclidean hull.
- `Submodule.IsLCDComplement`, `Submodule.isLCDComplement_def`, `Submodule.isLCDComplement_iff`,
  `Submodule.IsLCDComplement.le`, `Submodule.IsLCDComplement.disjoint`,
  `Submodule.IsLCDComplement.sup_eq`, `Submodule.IsLCDComplement.isLCD`,
  `Submodule.IsLCDComplement.finrank_eq`, `Submodule.exists_isLCDComplement`,
  `Submodule.isLCDComplement_bot_iff`, `Submodule.isLCDComplement_self_iff`: LCD complement
  dehulling of linear codes over a field.
- `Submodule.euclideanQuadraticForm`, `Submodule.euclideanQuadraticForm_def`,
  `Submodule.euclideanQuadraticForm_apply`, `Submodule.associated_euclideanQuadraticForm_apply`,
  `Submodule.nondegenerate_euclideanQuadraticForm`,
  `Submodule.detSquareClass_euclideanQuadraticForm`,
  `Submodule.nondegenerate_restrict_euclideanQuadraticForm_iff`,
  `Submodule.euclideanSquareClass`, `Submodule.euclideanSquareClass_def`: ambient dot quadratic
  form and definition of the Euclidean square class.
- `Submodule.IsLCDComplement.detSquareClass_eq`,
  `Submodule.IsLCDComplement.quadraticChar_det_mul_transpose_eq`,
  `Submodule.euclideanSquareClass_eq_one_or_neg_one`,
  `Submodule.euclideanSquareClass_of_isSelfOrthogonal`, `Submodule.euclideanSquareClass_of_isLCD`,
  `Submodule.quadraticChar_det_mul_transpose_eq_euclideanSquareClass`,
  `Submodule.euclideanDual_map_signedEquiv`, `Submodule.euclideanHull_map_signedEquiv`,
  `Submodule.euclideanSquareClass_map_signedEquiv`,
  `Submodule.detSquareClass_restrict_sup`,
  `Submodule.euclideanSquareClass_euclideanDual`, `Submodule.exists_isSelfDual_iff`:
  well-definedness and Gram-matrix evaluation of the Euclidean square class, signed-permutation
  invariance, orthogonal splitting, dual square-class transformation, and self-dual existence.
- `Submodule.euclideanHull_sup_span_singleton`, `Submodule.isLCDComplement_sup_span_singleton`,
  `Submodule.euclideanSquareClass_sup_span_singleton`, `Submodule.lcdNonzeroIsotropicCount`,
  `Submodule.lcdNonzeroIsotropicCount_def`, `Submodule.lcdNonzeroIsotropicCount_zero`,
  `Submodule.lcdNonzeroIsotropicCount_of_odd`, `Submodule.lcdNonzeroIsotropicCount_of_even`,
  `Submodule.natCard_selfOrthogonal_diff_euclideanHull`, `Submodule.natCard_selfOrthogonal_eq`:
  one-step hull extension and self-orthogonal codeword enumeration.
- `Submodule.not_exists_isSelfDual_zmod_three_fin_two`,
  `Submodule.exists_isSelfDual_zmod_three_fin_four`,
  `Submodule.exists_isSelfDual_zmod_five_fin_two`: concrete self-dual existence witnesses over
  `ZMod 3` and `ZMod 5`.
-/

public section

noncomputable section

open scoped Matrix

/-! ### Euclidean hull bounds and stacked matrix API -/

namespace Submodule

section HullCommSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- A code has trivial Euclidean hull if and only if it is linear complementary dual (LCD). -/
theorem euclideanHull_eq_bot_iff_isLCD {C : Submodule R (ι → R)} :
    C.euclideanHull = ⊥ ↔ C.IsLCD :=
  C.isLCD_iff_euclideanHull_eq_bot.symm

/-- A code equals its Euclidean hull if and only if it is self-orthogonal. -/
theorem euclideanHull_eq_self_iff_isSelfOrthogonal {C : Submodule R (ι → R)} :
    C.euclideanHull = C ↔ C.IsSelfOrthogonal :=
  C.isSelfOrthogonal_iff_euclideanHull_eq_self.symm

end HullCommSemiring

section HullField

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The dimension of `C.euclideanHull` does not exceed the dimension of `C`. -/
theorem finrank_euclideanHull_le_finrank (C : Submodule K (ι → K)) :
    Module.finrank K C.euclideanHull ≤ Module.finrank K C :=
  Submodule.finrank_mono C.euclideanHull_le_self

/-- The dimension of `C.euclideanHull` does not exceed the codimension `|ι| - dim C`. -/
theorem finrank_euclideanHull_le_card_sub_finrank (C : Submodule K (ι → K)) :
    Module.finrank K C.euclideanHull ≤ Fintype.card ι - Module.finrank K C := by
  have hle := Submodule.finrank_mono C.euclideanHull_le_euclideanDual
  have hsum := C.finrank_add_finrank_euclideanDual
  omega

/-- Twice the dimension of `C.euclideanHull` does not exceed the coordinate length `|ι|`. -/
theorem two_mul_finrank_euclideanHull_le_card (C : Submodule K (ι → K)) :
    2 * Module.finrank K C.euclideanHull ≤ Fintype.card ι :=
  C.isSelfOrthogonal_euclideanHull.two_mul_finrank_le_card

end HullField

end Submodule

namespace Matrix

/-- If `G` generates `C` and `H` generates `C.euclideanDual`, then the right kernel
`(Matrix.fromRows G H).checkedBy` of the row-stacked matrix equals `C.euclideanHull`. -/
theorem checkedBy_fromRows_of_isGeneratorMatrix_dual {F ι κ μ : Type*} [Field F] [Fintype ι]
    [Fintype κ] [Fintype μ] {C : Submodule F (ι → F)} {G : Matrix κ ι F} {H : Matrix μ ι F}
    (hG : G.generatedBy = C) (hH : H.generatedBy = C.euclideanDual) :
    (Matrix.fromRows G H).checkedBy = C.euclideanHull := by
  rw [checkedBy_fromRows, checkedBy_eq_euclideanDual_generatedBy,
    checkedBy_eq_euclideanDual_generatedBy, hG, hH, Submodule.euclideanDual_euclideanDual,
    inf_comm, Submodule.euclideanHull_def]

end Matrix

/-! ### LCD complement dehulling and the Euclidean square class -/

namespace Submodule

section LCDComplement

variable {K ι : Type*} [Field K] [Fintype ι]

/-- A submodule $T \le K^\iota$ is an *LCD complement* (*dehulling*) of $C$ when $T \le C$,
$T$ is disjoint from `C.euclideanHull`, and `C.euclideanHull ⊔ T = C`. -/
def IsLCDComplement (C T : Submodule K (ι → K)) : Prop :=
  T ≤ C ∧ Disjoint C.euclideanHull T ∧ C.euclideanHull ⊔ T = C

/-- Definitional expansion of `Submodule.IsLCDComplement`. -/
theorem isLCDComplement_def {C T : Submodule K (ι → K)} :
    C.IsLCDComplement T ↔ T ≤ C ∧ Disjoint C.euclideanHull T ∧ C.euclideanHull ⊔ T = C := by
  rw [IsLCDComplement.eq_def]

/-- Lattice characterization of `Submodule.IsLCDComplement`. -/
theorem isLCDComplement_iff {C T : Submodule K (ι → K)} :
    C.IsLCDComplement T ↔ C.euclideanHull ⊓ T = ⊥ ∧ C.euclideanHull ⊔ T = C := by
  rw [isLCDComplement_def, disjoint_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ le_sup_right, h1, h2⟩⟩

theorem IsLCDComplement.le {C T : Submodule K (ι → K)} (h : C.IsLCDComplement T) : T ≤ C :=
  (isLCDComplement_def.mp h).1

theorem IsLCDComplement.disjoint {C T : Submodule K (ι → K)} (h : C.IsLCDComplement T) :
    Disjoint C.euclideanHull T := (isLCDComplement_def.mp h).2.1

theorem IsLCDComplement.sup_eq {C T : Submodule K (ι → K)} (h : C.IsLCDComplement T) :
    C.euclideanHull ⊔ T = C := (isLCDComplement_def.mp h).2.2

/-- Every LCD complement $T$ of $C$ is itself an LCD code. -/
theorem IsLCDComplement.isLCD {C T : Submodule K (ι → K)} (h : C.IsLCDComplement T) : T.IsLCD := by
  rw [isLCD_iff_inf_eq_bot, eq_bot_iff]
  rintro x ⟨hxT, hxTd⟩
  have hxCd : x ∈ C.euclideanDual := by
    rw [mem_euclideanDual]; intro y hy
    rw [← h.sup_eq, mem_sup] at hy
    obtain ⟨u, hu, t, ht, rfl⟩ := hy
    rw [add_dotProduct, mem_euclideanDual'.mp (mem_euclideanHull.mp hu).2 x (h.le hxT),
      mem_euclideanDual.mp hxTd t ht, add_zero]
  exact h.disjoint.le_bot ⟨mem_euclideanHull.mpr ⟨h.le hxT, hxCd⟩, hxT⟩

/-- The dimension of any LCD complement $T$ of $C$ equals $\dim_K C - \dim_K \mathrm{Hull}(C)$. -/
theorem IsLCDComplement.finrank_eq {C T : Submodule K (ι → K)} (h : C.IsLCDComplement T) :
    Module.finrank K T = Module.finrank K C - Module.finrank K C.euclideanHull := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq C.euclideanHull T
  rw [h.sup_eq, disjoint_iff.mp h.disjoint, finrank_bot, add_zero] at hsum; omega

/-- Every linear code over a field admits an LCD complement. -/
theorem exists_isLCDComplement (C : Submodule K (ι → K)) :
    ∃ T : Submodule K (ι → K), C.IsLCDComplement T := by
  let H₀ : Submodule K C := C.euclideanHull.comap C.subtype
  obtain ⟨T₀, hCompl⟩ := Submodule.exists_isCompl H₀
  have hH₀ : H₀.map C.subtype = C.euclideanHull :=
    Submodule.map_comap_eq_self (C.range_subtype.symm ▸ C.euclideanHull_le_self)
  refine ⟨T₀.map C.subtype, isLCDComplement_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← hH₀, ← Submodule.map_inf C.subtype C.injective_subtype,
      disjoint_iff.mp hCompl.disjoint, Submodule.map_bot]
  · rw [← hH₀, ← Submodule.map_sup, codisjoint_iff.mp hCompl.codisjoint, Submodule.map_subtype_top]

/-- The zero code is an LCD complement of $C$ if and only if $C$ is self-orthogonal. -/
@[simp]
theorem isLCDComplement_bot_iff {C : Submodule K (ι → K)} :
    C.IsLCDComplement ⊥ ↔ C.IsSelfOrthogonal := by
  rw [isLCDComplement_iff, inf_bot_eq, sup_bot_eq, ← euclideanHull_eq_self_iff_isSelfOrthogonal]
  simp

/-- A code $C$ is an LCD complement of itself if and only if $C$ is LCD. -/
@[simp]
theorem isLCDComplement_self_iff {C : Submodule K (ι → K)} :
    C.IsLCDComplement C ↔ C.IsLCD := by
  rw [isLCDComplement_iff, inf_eq_left.mpr C.euclideanHull_le_self,
    sup_eq_right.mpr C.euclideanHull_le_self, ← euclideanHull_eq_bot_iff_isLCD]
  simp

end LCDComplement

section EuclideanQuadraticForm

/-- The standard ambient Euclidean dot-product quadratic form $v \mapsto v \cdot v$ on $R^\iota$. -/
def euclideanQuadraticForm (R ι : Type*) [CommRing R] [Fintype ι] : QuadraticForm R (ι → R) :=
  QuadraticMap.weightedSumSquares R (1 : ι → R)

/-- Definitional expansion of `Submodule.euclideanQuadraticForm`. -/
theorem euclideanQuadraticForm_def (R ι : Type*) [CommRing R] [Fintype ι] :
    euclideanQuadraticForm R ι = QuadraticMap.weightedSumSquares R (1 : ι → R) :=
  euclideanQuadraticForm.eq_def R ι

@[simp, grind =]
theorem euclideanQuadraticForm_apply {R ι : Type*} [CommRing R] [Fintype ι] (v : ι → R) :
    euclideanQuadraticForm R ι v = v ⬝ᵥ v := by
  rw [euclideanQuadraticForm_def, QuadraticMap.weightedSumSquares_apply, dotProduct]; simp

@[simp]
theorem associated_euclideanQuadraticForm_apply {R ι : Type*} [CommRing R] [Invertible (2 : R)]
    [Fintype ι] (x y : ι → R) :
    QuadraticMap.associated (euclideanQuadraticForm R ι) x y = x ⬝ᵥ y := by
  rw [QuadraticMap.associated_apply]; dsimp [QuadraticMap.polar]
  simp only [euclideanQuadraticForm_apply, add_dotProduct, dotProduct_add, dotProduct_comm y x]
  have h2 : (x ⬝ᵥ x + x ⬝ᵥ y + (x ⬝ᵥ y + y ⬝ᵥ y) - x ⬝ᵥ x - y ⬝ᵥ y : R) = 2 * (x ⬝ᵥ y) := by
    ring
  rw [h2, ← mul_assoc, invOf_mul_self, one_mul]

private lemma associated_restrict_apply {R V : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup V] [Module R V] (Q : QuadraticForm R V) (P : Submodule R V) (x y : P) :
    QuadraticMap.associated (Q.restrict P) x y = QuadraticMap.associated Q x.1 y.1 := by
  rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply]; dsimp [QuadraticMap.polar]
  simp

private lemma polar_eq_two_mul_associated {R V : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup V] [Module R V] (Q : QuadraticForm R V) (x y : V) :
    QuadraticMap.polar Q x y = 2 * QuadraticMap.associated Q x y := by
  rw [QuadraticMap.associated_apply]
  change QuadraticMap.polar Q x y = 2 * (⅟(2 : R) * QuadraticMap.polar Q x y)
  rw [← mul_assoc, mul_invOf_self, one_mul]

/-- Over a field with $2 \in K^\times$, the ambient Euclidean quadratic form on $K^\iota$ is
non-degenerate. -/
theorem nondegenerate_euclideanQuadraticForm (K ι : Type*) [Field K] [Invertible (2 : K)]
    [Fintype ι] : (euclideanQuadraticForm K ι).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_associated,
    eq_bot_iff]
  intro x hx; rw [LinearMap.mem_ker] at hx; ext i; classical
  simpa using LinearMap.congr_fun hx (Pi.single i 1)

/-- Over a finite field with $2 \in K^\times$, the determinant character of the ambient Euclidean
quadratic form on $K^\iota$ equals $1$. -/
@[simp]
theorem detSquareClass_euclideanQuadraticForm (K ι : Type*) [Field K] [Finite K]
    [Invertible (2 : K)] [Fintype ι] : (euclideanQuadraticForm K ι).detSquareClass = 1 := by
  cases nonempty_fintype K; classical
  rw [euclideanQuadraticForm_def, QuadraticForm.detSquareClass_weightedSumSquares]; simp

/-- Over a field with $2 \in K^\times$, the restriction of `euclideanQuadraticForm K ι` to a
submodule $T \le K^\iota$ is non-degenerate if and only if $T$ is LCD. -/
theorem nondegenerate_restrict_euclideanQuadraticForm_iff {K ι : Type*} [Field K]
    [Invertible (2 : K)] [Fintype ι] {T : Submodule K (ι → K)} :
    ((euclideanQuadraticForm K ι).restrict T).Nondegenerate ↔ T.IsLCD := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_associated,
    T.isLCD_iff_forall]
  constructor
  · intro h x hx hdot
    have hmem : (⟨x, hx⟩ : T) ∈
        LinearMap.ker (QuadraticMap.associated ((euclideanQuadraticForm K ι).restrict T)) := by
      rw [LinearMap.mem_ker]; ext y
      rw [LinearMap.zero_apply, associated_restrict_apply, associated_euclideanQuadraticForm_apply,
        dotProduct_comm]
      exact hdot y.1 y.2
    rw [h] at hmem; exact congrArg Subtype.val ((Submodule.mem_bot K).mp hmem)
  · intro h; rw [eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    refine (Submodule.mem_bot K).mpr (Subtype.ext (h x.1 x.2 fun y hy ↦ ?_))
    have hxy := LinearMap.congr_fun hx ⟨y, hy⟩
    rw [LinearMap.zero_apply, associated_restrict_apply, associated_euclideanQuadraticForm_apply,
      dotProduct_comm] at hxy
    exact hxy

private lemma isCompl_comap_of_isLCDComplement {K ι : Type*} [Field K] [Fintype ι]
    {C T : Submodule K (ι → K)} (h : C.IsLCDComplement T) :
    IsCompl (C.euclideanHull.comap C.subtype) (T.comap C.subtype) := by
  have map_eq : ∀ {S : Submodule K (ι → K)}, S ≤ C → (S.comap C.subtype).map C.subtype = S :=
    fun hS ↦ Submodule.map_comap_eq_self (C.range_subtype.symm ▸ hS)
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨Submodule.map_injective_of_injective C.injective_subtype ?_,
    Submodule.map_injective_of_injective C.injective_subtype ?_⟩
  · rw [Submodule.map_inf C.subtype C.injective_subtype, map_eq C.euclideanHull_le_self,
      map_eq h.le, disjoint_iff.mp h.disjoint, Submodule.map_bot]
  · rw [Submodule.map_sup, map_eq C.euclideanHull_le_self, map_eq h.le, h.sup_eq,
      Submodule.map_subtype_top]

private def isometryEquivOfIsLCDComplement {K ι : Type*} [Field K] [Fintype ι]
    {C T₁ T₂ : Submodule K (ι → K)} (h₁ : C.IsLCDComplement T₁) (h₂ : C.IsLCDComplement T₂) :
    ((euclideanQuadraticForm K ι).restrict T₁).IsometryEquiv
      ((euclideanQuadraticForm K ι).restrict T₂) := by
  let H₀ := C.euclideanHull.comap C.subtype
  have hC₁ := isCompl_comap_of_isLCDComplement h₁
  have hC₂ := isCompl_comap_of_isLCDComplement h₂
  let eU₁ := (Submodule.comapSubtypeEquivOfLe h₁.le).symm
  let eU₂ := (Submodule.comapSubtypeEquivOfLe h₂.le).symm
  let eQ₁ := (Submodule.quotientEquivOfIsCompl H₀ _ hC₁).symm
  let eQ₂ := (Submodule.quotientEquivOfIsCompl H₀ _ hC₂).symm
  let f : T₁ ≃ₗ[K] T₂ := ((eU₁.trans eQ₁).trans eQ₂.symm).trans eU₂.symm
  refine ⟨f, fun x ↦ ?_⟩
  have hq : H₀.mkQ (eU₂ (f x)).1 = H₀.mkQ (eU₁ x).1 := by
    have h1 := LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hC₁) (eU₁ x)
    have h2 :=
      LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hC₂) (eU₂ (f x))
    change eQ₁ (eU₁ x) = H₀.mkQ (eU₁ x).1 at h1
    change eQ₂ (eU₂ (f x)) = H₀.mkQ (eU₂ (f x)).1 at h2
    rw [← h2, ← h1]; simp [f]
  have hu : ((f x : T₂) : ι → K) - (x : ι → K) ∈ C.euclideanHull :=
    (Submodule.Quotient.eq H₀).mp hq
  set u : ι → K := ((f x : T₂) : ι → K) - (x : ι → K)
  have hxu : (x : ι → K) ⬝ᵥ u = 0 :=
    mem_euclideanDual.mp (mem_euclideanHull.mp hu).2 x.1 (h₁.le x.2)
  have huu : u ⬝ᵥ u = 0 :=
    mem_euclideanDual.mp (mem_euclideanHull.mp hu).2 u (mem_euclideanHull.mp hu).1
  have hfx : ((f x : T₂) : ι → K) = (x : ι → K) + u := (add_sub_cancel (x : ι → K) _).symm
  change (euclideanQuadraticForm K ι) ((f x : T₂) : ι → K) =
    (euclideanQuadraticForm K ι) (x : ι → K)
  rw [euclideanQuadraticForm_apply, euclideanQuadraticForm_apply, hfx, add_dotProduct,
    dotProduct_add, dotProduct_add, hxu, dotProduct_comm u x.1, hxu, huu, add_zero, add_zero,
    add_zero]

end EuclideanQuadraticForm

section EuclideanSquareClass

/-- The *Euclidean square class* $\chi_C \in \{1, -1\}$ of a linear code $C \le K^\iota$ over a
finite field $K$ with $2 \in K^\times$ is the determinant character of the ambient dot quadratic
form restricted to an LCD complement of $C$. -/
def euclideanSquareClass {K ι : Type*} [Field K] [Finite K] [Invertible (2 : K)] [Fintype ι]
    (C : Submodule K (ι → K)) : ℤ :=
  QuadraticForm.detSquareClass
    ((euclideanQuadraticForm K ι).restrict (exists_isLCDComplement C).choose)

/-- Definitional expansion of `Submodule.euclideanSquareClass`. -/
theorem euclideanSquareClass_def {K ι : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [Fintype ι] (C : Submodule K (ι → K)) :
    C.euclideanSquareClass =
      QuadraticForm.detSquareClass
        ((euclideanQuadraticForm K ι).restrict (exists_isLCDComplement C).choose) :=
  euclideanSquareClass.eq_def C

/-- **Well-definedness of `Submodule.euclideanSquareClass`**: for every LCD complement $T$ of $C$,
the determinant character of `(euclideanQuadraticForm K ι).restrict T` equals
`C.euclideanSquareClass`. -/
theorem IsLCDComplement.detSquareClass_eq {K ι : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [Fintype ι] {C T : Submodule K (ι → K)} (hT : C.IsLCDComplement T) :
    QuadraticForm.detSquareClass ((euclideanQuadraticForm K ι).restrict T) =
      C.euclideanSquareClass := by
  rw [euclideanSquareClass_def]
  exact QuadraticForm.Equivalent.detSquareClass_eq
    ⟨isometryEquivOfIsLCDComplement hT (exists_isLCDComplement C).choose_spec⟩

/-- For any LCD complement $T$ of $C$ and any full-row-rank generator matrix $G$ of $T$,
`quadraticChar K (G * Gᵀ).det = C.euclideanSquareClass`. -/
theorem IsLCDComplement.quadraticChar_det_mul_transpose_eq {K ι κ : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {C T : Submodule K (ι → K)} (hT : C.IsLCDComplement T) {G : Matrix κ ι K}
    (hG : G.generatedBy = T) (hli : LinearIndependent K G.row) :
    quadraticChar K (G * Gᵀ).det = C.euclideanSquareClass := by
  rw [← hT.detSquareClass_eq]
  have hGen : TauCeti.LinearCode.IsGeneratorMatrix T G :=
    (TauCeti.LinearCode.isGeneratorMatrix_def T G).mpr hG
  let b := hGen.basis hli
  rw [QuadraticForm.detSquareClass_eq_of_basis _ b]
  have hM : QuadraticForm.toMatrix b ((euclideanQuadraticForm K ι).restrict T) = G * Gᵀ := by
    ext i j
    rw [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply, associated_restrict_apply,
      associated_euclideanQuadraticForm_apply, hGen.coe_basis_apply hli i,
      hGen.coe_basis_apply hli j, Matrix.mul_apply]; rfl
  rw [hM]

/-- Every linear code over a finite field with $2 \in K^\times$ has Euclidean square class $1$ or
$-1$. -/
theorem euclideanSquareClass_eq_one_or_neg_one {K ι : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [Fintype ι] (C : Submodule K (ι → K)) :
    C.euclideanSquareClass = 1 ∨ C.euclideanSquareClass = -1 := by
  rw [euclideanSquareClass_def]
  exact QuadraticForm.detSquareClass_eq_one_or_neg_one
    (nondegenerate_restrict_euclideanQuadraticForm_iff.mpr
      (exists_isLCDComplement C).choose_spec.isLCD)

/-- Every self-orthogonal code has Euclidean square class $1$. -/
theorem euclideanSquareClass_of_isSelfOrthogonal {K ι : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [Fintype ι] {C : Submodule K (ι → K)} (hC : C.IsSelfOrthogonal) :
    C.euclideanSquareClass = 1 := by
  rw [← (isLCDComplement_bot_iff.mpr hC).detSquareClass_eq]
  exact QuadraticForm.detSquareClass_of_subsingleton
    ((euclideanQuadraticForm K ι).restrict (⊥ : Submodule K (ι → K)))

/-- For an LCD code $C$, `C.euclideanSquareClass` equals the determinant character of the ambient
Euclidean quadratic form restricted directly to $C$. -/
theorem euclideanSquareClass_of_isLCD {K ι : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [Fintype ι] {C : Submodule K (ι → K)} (hC : C.IsLCD) :
    C.euclideanSquareClass =
      QuadraticForm.detSquareClass ((euclideanQuadraticForm K ι).restrict C) :=
  (isLCDComplement_self_iff.mpr hC).detSquareClass_eq.symm

/-- For an LCD code $C$ with full-row-rank generator matrix $G$,
`quadraticChar K (G * Gᵀ).det = C.euclideanSquareClass`. -/
theorem quadraticChar_det_mul_transpose_eq_euclideanSquareClass {K ι κ : Type*} [Field K]
    [Fintype K] [DecidableEq K] [Invertible (2 : K)] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {C : Submodule K (ι → K)} (hC : C.IsLCD) {G : Matrix κ ι K} (hG : G.generatedBy = C)
    (hli : LinearIndependent K G.row) :
    quadraticChar K (G * Gᵀ).det = C.euclideanSquareClass :=
  (isLCDComplement_self_iff.mpr hC).quadraticChar_det_mul_transpose_eq hG hli

/-- Signed coordinate equivalences commute with taking the Euclidean dual. -/
theorem euclideanDual_map_signedEquiv {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (u : ι → ℤˣ) (σ : ι ≃ κ) (C : Submodule R (ι → R)) :
    (C.map (TauCeti.signedEquiv u σ).toLinearMap).euclideanDual =
      C.euclideanDual.map (TauCeti.signedEquiv u σ).toLinearMap := by
  let φ := TauCeti.signedEquiv (R := R) u σ
  ext y; obtain ⟨x₀, rfl⟩ := φ.surjective y
  rw [mem_map_equiv, LinearEquiv.symm_apply_apply, mem_euclideanDual, mem_euclideanDual]
  exact ⟨fun h x hx ↦ by
      rw [← TauCeti.dotProduct_signedEquiv u σ x x₀]; exact h _ (mem_map_of_mem hx),
    fun h _ ⟨x, hx, hfx⟩ ↦ by
      rw [← hfx]; change φ x ⬝ᵥ φ x₀ = 0; rw [TauCeti.dotProduct_signedEquiv]; exact h x hx⟩

/-- Signed coordinate equivalences commute with taking the Euclidean hull. -/
theorem euclideanHull_map_signedEquiv {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (u : ι → ℤˣ) (σ : ι ≃ κ) (C : Submodule R (ι → R)) :
    (C.map (TauCeti.signedEquiv u σ).toLinearMap).euclideanHull =
      C.euclideanHull.map (TauCeti.signedEquiv u σ).toLinearMap := by
  rw [euclideanHull_def, euclideanDual_map_signedEquiv, euclideanHull_def,
    ← Submodule.map_inf _ (TauCeti.signedEquiv u σ).injective]

/-- Signed coordinate equivalences preserve the Euclidean square class. -/
theorem euclideanSquareClass_map_signedEquiv {K ι κ : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [Fintype ι] [Fintype κ] (u : ι → ℤˣ) (σ : ι ≃ κ)
    (C : Submodule K (ι → K)) :
    (C.map (TauCeti.signedEquiv u σ).toLinearMap).euclideanSquareClass =
      C.euclideanSquareClass := by
  let φ := TauCeti.signedEquiv (R := K) u σ
  obtain ⟨T, hT⟩ := exists_isLCDComplement C
  have hT_map : (C.map φ.toLinearMap).IsLCDComplement (T.map φ.toLinearMap) := by
    rw [isLCDComplement_iff, euclideanHull_map_signedEquiv, ← Submodule.map_inf _ φ.injective,
      disjoint_iff.mp hT.disjoint, Submodule.map_bot, ← Submodule.map_sup, hT.sup_eq]
    exact ⟨rfl, rfl⟩
  let iso : ((euclideanQuadraticForm K ι).restrict T).IsometryEquiv
      ((euclideanQuadraticForm K κ).restrict (T.map φ.toLinearMap)) :=
    ⟨φ.submoduleMap T, fun x ↦ by simp [φ, TauCeti.dotProduct_signedEquiv]⟩
  rw [← hT_map.detSquareClass_eq, ← hT.detSquareClass_eq,
    QuadraticForm.Equivalent.detSquareClass_eq ⟨iso.symm⟩]

private def restrictOrthogonalProdEquiv {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    {P P' : Submodule K V} (hdisj : Disjoint P P') (hsup : P ⊔ P' = ⊤)
    (horth : ∀ x ∈ P, ∀ y ∈ P', QuadraticMap.associated Q x y = 0) :
    ((Q.restrict P).prod (Q.restrict P')).IsometryEquiv Q := by
  let f : P × P' →ₗ[K] V := P.subtype.coprod P'.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; rintro ⟨p, q⟩ hpq
    change (p : V) + (q : V) = 0 at hpq
    have hp0 : (p : V) = 0 := hdisj.le_bot ⟨p.2, eq_neg_of_add_eq_zero_left hpq ▸ neg_mem q.2⟩
    exact Prod.ext (Subtype.ext hp0) (Subtype.ext (by simpa [hp0] using hpq))
  have hsurj : Function.Surjective f := fun v ↦ by
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.mp (hsup.symm ▸ Submodule.mem_top : v ∈ P ⊔ P')
    exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun ⟨p, q⟩ ↦ ?_⟩
  change Q ((p : V) + (q : V)) = Q p + Q q
  rw [QuadraticMap.map_add Q, polar_eq_two_mul_associated, horth p.1 p.2 q.1 q.2, mul_zero,
    add_zero]

/-- If $C = P_1 \oplus P_2$ is an orthogonal decomposition under the dot product, then the
determinant square class of `euclideanQuadraticForm K ι` restricted to $C$ equals the product of
its restrictions to $P_1$ and $P_2$. -/
theorem detSquareClass_restrict_sup {K ι : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [Fintype ι] {C P₁ P₂ : Submodule K (ι → K)}
    (h1 : P₁ ≤ C) (h2 : P₂ ≤ C) (hdisj : Disjoint P₁ P₂) (hsup : P₁ ⊔ P₂ = C)
    (horth : ∀ x ∈ P₁, ∀ y ∈ P₂, x ⬝ᵥ y = 0) :
    QuadraticForm.detSquareClass ((euclideanQuadraticForm K ι).restrict C) =
      QuadraticForm.detSquareClass ((euclideanQuadraticForm K ι).restrict P₁) *
        QuadraticForm.detSquareClass ((euclideanQuadraticForm K ι).restrict P₂) := by
  let Q := euclideanQuadraticForm K ι
  have hC_sup : (P₁.comap C.subtype) ⊔ (P₂.comap C.subtype) = ⊤ :=
    Submodule.map_injective_of_injective C.injective_subtype <| by
      rw [Submodule.map_sup, Submodule.map_comap_eq_self (C.range_subtype.symm ▸ h1),
        Submodule.map_comap_eq_self (C.range_subtype.symm ▸ h2), hsup, Submodule.map_subtype_top]
  have hC_disj : Disjoint (P₁.comap C.subtype) (P₂.comap C.subtype) := by
    rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hx1, hx2⟩
    exact (Submodule.mem_bot K).mpr (Subtype.ext ((Submodule.mem_bot K).mp
      (hdisj.le_bot ⟨hx1, hx2⟩)))
  let isoC := restrictOrthogonalProdEquiv (Q.restrict C) hC_disj hC_sup fun x hx y hy ↦ by
    rw [associated_restrict_apply, associated_euclideanQuadraticForm_apply]
    exact horth x.1 hx y.1 hy
  let e1 : ((Q.restrict C).restrict (P₁.comap C.subtype)).IsometryEquiv (Q.restrict P₁) :=
    ⟨Submodule.comapSubtypeEquivOfLe h1, fun _ ↦ rfl⟩
  let e2 : ((Q.restrict C).restrict (P₂.comap C.subtype)).IsometryEquiv (Q.restrict P₂) :=
    ⟨Submodule.comapSubtypeEquivOfLe h2, fun _ ↦ rfl⟩
  have hiso := QuadraticForm.Equivalent.detSquareClass_eq ⟨isoC⟩
  dsimp only [Q] at hiso
  rw [← hiso, QuadraticForm.detSquareClass_prod,
    QuadraticForm.Equivalent.detSquareClass_eq ⟨e1⟩,
    QuadraticForm.Equivalent.detSquareClass_eq ⟨e2⟩]

private lemma detSquareClass_of_lagrangian {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] :
    ∀ (m : ℕ) {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (Q : QuadraticForm K W), Q.Nondegenerate → Module.finrank K W = 2 * m →
      ∀ (L : Submodule K W), Module.finrank K L = m → (∀ x ∈ L, Q x = 0) →
      Q.detSquareClass = quadraticChar K (-1) ^ m
  | 0, _, _, _, _, Q, _, hW, _, _, _ => by
    rw [QuadraticForm.detSquareClass_of_finrank_eq_zero Q hW, pow_zero]
  | m + 1, W, _, _, _, Q, hQ, hW, L, hL, hL0 => by
    let B : LinearMap.BilinForm K W := QuadraticMap.associated Q
    have hB_nondeg : B.Nondegenerate := QuadraticMap.nondegenerate_associated_iff.mpr hQ
    have hB_symm : ∀ x y : W, B x y = B y x := QuadraticMap.associated_isSymm K Q
    have hBL0 : ∀ x ∈ L, ∀ y ∈ L, B x y = 0 := fun x hx y hy ↦ by
      change QuadraticMap.associated Q x y = 0; rw [QuadraticMap.associated_apply]
      dsimp [QuadraticMap.polar]; rw [hL0 (x + y) (add_mem hx hy), hL0 x hx, hL0 y hy]; simp
    have hLne : L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL; omega
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
    obtain ⟨w₁, hw₁_ne⟩ : ∃ w₁ : W, B v w₁ ≠ 0 := by
      by_contra! hall; exact hv0 (hB_nondeg.1 v hall)
    set w₀ : W := (B v w₁)⁻¹ • w₁
    have hBvw₀ : B v w₀ = 1 := by simp [w₀, map_smul, inv_mul_cancel₀ hw₁_ne]
    clear_value w₀
    let c₀ : K := -(⅟(2 : K) * Q w₀); let w : W := w₀ + c₀ • v
    have hQv : Q v = 0 := hL0 v hvL
    have hBvv : B v v = 0 := by
      change QuadraticMap.associated Q v v = 0; rw [QuadraticMap.associated_eq_self_apply, hQv]
    have hBvw : B v w = 1 := by simp [w, map_add, map_smul, hBvw₀, hBvv]
    have hBwv : B w v = 1 := (hB_symm w v).trans hBvw
    have h2K : (⅟(2 : K) : K) * 2 = 1 := invOf_mul_self (2 : K)
    have hQw : Q w = 0 := by
      have hpol : QuadraticMap.polar Q w₀ (c₀ • v) = -Q w₀ := by
        rw [QuadraticMap.polar_smul_right, polar_eq_two_mul_associated]
        change c₀ • (2 * B w₀ v) = -Q w₀
        rw [(hB_symm w₀ v).trans hBvw₀, mul_one, smul_eq_mul]; dsimp [c₀]
        linear_combination -Q w₀ * h2K
      change Q (w₀ + c₀ • v) = 0
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hQv, smul_zero, hpol]; ring
    have hBww : B w w = 0 := by
      change QuadraticMap.associated Q w w = 0; rw [QuadraticMap.associated_eq_self_apply, hQw]
    let e₀ : W := v + ⅟(2 : K) • w; let e₁ : W := v - ⅟(2 : K) • w
    let φ : (Fin 2 → K) →ₗ[K] W :=
      (LinearMap.proj 0).smulRight e₀ + (LinearMap.proj 1).smulRight e₁
    let P : Submodule K W := LinearMap.range φ
    have hQφ : ∀ a : Fin 2 → K, Q (φ a) = TauCeti.hyperbolicPlane K a := fun a ↦ by
      change Q (a 0 • (v + ⅟(2 : K) • w) + a 1 • (v - ⅟(2 : K) • w)) = _
      have hexp : a 0 • (v + ⅟(2 : K) • w) + a 1 • (v - ⅟(2 : K) • w) =
          (a 0 + a 1) • v + ((a 0 - a 1) * ⅟(2 : K)) • w := by module
      rw [hexp, QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, hQv, hQw,
        smul_zero, smul_zero, zero_add, zero_add, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, polar_eq_two_mul_associated]
      change (a 0 + a 1) • (((a 0 - a 1) * ⅟(2 : K)) • (2 * B v w)) = TauCeti.hyperbolicPlane K a
      rw [hBvw, TauCeti.hyperbolicPlane_apply]; simp only [smul_eq_mul, mul_one]
      linear_combination (a 0 + a 1) * (a 0 - a 1) * h2K
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro a ha
      change a 0 • e₀ + a 1 • e₁ = 0 at ha
      have hv_ap : B v (a 0 • e₀ + a 1 • e₁) = (a 0 - a 1) * ⅟(2 : K) := by
        simp only [e₀, e₁, map_add, map_sub, map_smul, hBvv, hBvw]; ring
      have hw_ap : B w (a 0 • e₀ + a 1 • e₁) = a 0 + a 1 := by
        simp only [e₀, e₁, map_add, map_sub, map_smul, hBwv, hBww]; ring
      rw [ha, map_zero] at hv_ap hw_ap
      have hdiff : a 0 - a 1 = 0 := by simpa [mul_assoc] using congrArg (· * (2 : K)) hv_ap.symm
      have h2ne : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
      have ha0 : a 0 = 0 := mul_left_cancel₀ h2ne (by linear_combination -hw_ap + hdiff)
      have ha1 : a 1 = 0 := mul_left_cancel₀ h2ne (by linear_combination -hw_ap - hdiff)
      ext i; fin_cases i <;> assumption
    let isoH : (TauCeti.hyperbolicPlane K).IsometryEquiv (Q.restrict P) :=
      ⟨LinearEquiv.ofInjective φ hφ_inj, hQφ⟩
    have hP_dim : Module.finrank K P = 2 := by
      rw [← isoH.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]
    have hP_nondeg : (Q.restrict P).Nondegenerate :=
      isoH.nondegenerate_iff.mp TauCeti.nondegenerate_hyperbolicPlane
    let P' : Submodule K W := B.orthogonal P
    have hdisj : Disjoint P P' := by
      rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxP, hxP'⟩
      have hx0 := (QuadraticMap.nondegenerate_associated_iff.mpr hP_nondeg).1 ⟨x, hxP⟩ fun y ↦ by
        rw [associated_restrict_apply]; exact hB_symm x y.1 ▸ hxP' y.1 y.2
      exact (Submodule.mem_bot K).mpr (congrArg Subtype.val hx0)
    have hP'_dim : Module.finrank K P' = 2 * m := by
      have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) P
      rw [LinearMap.BilinForm.Nondegenerate.ker_eq_bot hB_nondeg, inf_bot_eq, finrank_bot,
        add_zero, hP_dim, hW] at hsum
      change Module.finrank K (B.orthogonal P) = 2 * m; omega
    have hsup : P ⊔ P' = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq P P'
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hP_dim, hP'_dim] at hsum; omega
    let isoProd := restrictOrthogonalProdEquiv Q hdisj hsup fun x hx y hy ↦ hy x hx
    have hdet_split : Q.detSquareClass =
        quadraticChar K (-1) * QuadraticForm.detSquareClass (Q.restrict P') := by
      rw [← QuadraticForm.Equivalent.detSquareClass_eq ⟨isoProd⟩,
        QuadraticForm.detSquareClass_prod, ← QuadraticForm.Equivalent.detSquareClass_eq ⟨isoH⟩,
        QuadraticForm.detSquareClass_hyperbolicPlane]
    have hP'_nondeg : (Q.restrict P').Nondegenerate := by
      rw [← QuadraticForm.detSquareClass_ne_zero_iff]; intro h0
      exact (QuadraticForm.detSquareClass_ne_zero_iff Q).mpr hQ (by rw [hdet_split, h0, mul_zero])
    have hw_mem_P : w ∈ P := ⟨![1, -1], by
      change (1 : K) • e₀ + (-1 : K) • e₁ = w; simp only [e₀, e₁, one_smul, neg_one_smul]
      rw [show v + ⅟(2 : K) • w + -(v - ⅟(2 : K) • w) = (2 : K) • (⅟(2 : K) • w) by module,
        ← mul_smul, mul_invOf_self, one_smul]⟩
    have hP_le : P ≤ K ∙ v ⊔ K ∙ w := by
      rintro _ ⟨a, rfl⟩
      refine add_mem (smul_mem _ _ (add_mem (mem_sup_left (mem_span_singleton_self v))
        (smul_mem _ _ (mem_sup_right (mem_span_singleton_self w)))))
        (smul_mem _ _ (sub_mem (mem_sup_left (mem_span_singleton_self v))
          (smul_mem _ _ (mem_sup_right (mem_span_singleton_self w)))))
    let μ : L →ₗ[K] K := (B w).comp L.subtype
    have hker_eq : (LinearMap.ker μ).map L.subtype = L ⊓ P' := by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, μ,
        LinearMap.comp_apply, mem_inf]
      refine ⟨?_, fun ⟨hxL, hxP'⟩ ↦ ⟨⟨x, hxL⟩, hxP' w hw_mem_P, rfl⟩⟩
      rintro ⟨⟨x, hxL⟩, hwx, rfl⟩
      refine ⟨hxL, fun p hp ↦ ?_⟩
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_sup.mp (hP_le hp)
      obtain ⟨c₁, rfl⟩ := mem_span_singleton.mp hu₁; obtain ⟨c₂, rfl⟩ := mem_span_singleton.mp hu₂
      simp [map_add, map_smul, hBL0 v hvL x hxL, hwx]
    have hLP'_dim : Module.finrank K ↥(L ⊓ P') = m := by
      have hrn := LinearMap.finrank_range_add_finrank_ker μ
      have hrg : LinearMap.range μ = ⊤ :=
        eq_top_iff.mpr fun c _ ↦ ⟨c • ⟨v, hvL⟩, by simp [μ, hBwv]⟩
      rw [hrg, finrank_top, Module.finrank_self, hL] at hrn
      have hmap := Submodule.finrank_map_subtype_eq L (LinearMap.ker μ)
      rw [hker_eq] at hmap; omega
    let L₀ : Submodule K P' := (L ⊓ P').comap P'.subtype
    rw [hdet_split, detSquareClass_of_lagrangian m (Q.restrict P') hP'_nondeg hP'_dim L₀
      ((Submodule.comapSubtypeEquivOfLe (inf_le_right : L ⊓ P' ≤ P')).finrank_eq.trans hLP'_dim)
      (fun x hx ↦ hL0 x.1 hx.1), pow_succ']

/-- **Dual Euclidean square-class formula** (Li–Shi–Ling, 2025): over a finite field $K$ with
$2 \in K^\times$, the Euclidean square class of `C.euclideanDual` equals
`C.euclideanSquareClass * quadraticChar K (-1) ^ Module.finrank K C.euclideanHull`. -/
theorem euclideanSquareClass_euclideanDual {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] (C : Submodule K (ι → K)) :
    C.euclideanDual.euclideanSquareClass =
      C.euclideanSquareClass * quadraticChar K (-1) ^ Module.finrank K C.euclideanHull := by
  let Q := euclideanQuadraticForm K ι
  set H : Submodule K (ι → K) := C.euclideanHull with hH_def
  obtain ⟨T, hT⟩ := exists_isLCDComplement C
  obtain ⟨T', hT'⟩ := exists_isLCDComplement C.euclideanDual
  have hTT'_orth : ∀ x ∈ T, ∀ y ∈ T', x ⬝ᵥ y = 0 :=
    fun x hx y hy ↦ mem_euclideanDual.mp (hT'.le hy) x (hT.le hx)
  have hTT'_disj : Disjoint T T' := by
    rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxT, hxT'⟩
    exact (Submodule.mem_bot K).mpr (hT.isLCD.eq_zero_of_mem_of_mem_euclideanDual hxT
      (mem_euclideanDual.mpr fun y hy ↦ hTT'_orth y hy x hxT'))
  let S : Submodule K (ι → K) := T ⊔ T'
  have hdet_S : QuadraticForm.detSquareClass (Q.restrict S) =
      C.euclideanSquareClass * C.euclideanDual.euclideanSquareClass := by
    rw [detSquareClass_restrict_sup le_sup_left le_sup_right hTT'_disj rfl hTT'_orth,
      hT.detSquareClass_eq, hT'.detSquareClass_eq]
  have hS_lcd : S.IsLCD := by
    rw [← nondegenerate_restrict_euclideanQuadraticForm_iff,
      ← QuadraticForm.detSquareClass_ne_zero_iff, hdet_S]
    exact mul_ne_zero (by rcases euclideanSquareClass_eq_one_or_neg_one C with h | h <;> omega)
      (by rcases euclideanSquareClass_eq_one_or_neg_one C.euclideanDual with h | h <;> omega)
  let U : Submodule K (ι → K) := S.euclideanDual
  let isoAll := restrictOrthogonalProdEquiv Q hS_lcd.disjoint hS_lcd.sup_euclideanDual_eq_top
    fun x hx y hy ↦ by
      rw [associated_euclideanQuadraticForm_apply]; exact mem_euclideanDual.mp hy x hx
  have hS_dim : Module.finrank K S = Fintype.card ι - 2 * Module.finrank K H := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq T T'
    rw [disjoint_iff.mp hTT'_disj, finrank_bot, add_zero, hT.finrank_eq, hT'.finrank_eq,
      euclideanHull_euclideanDual, ← hH_def] at h1
    have h2 := C.finrank_add_finrank_euclideanDual
    have hle1 : Module.finrank K H ≤ Module.finrank K C :=
      hH_def ▸ C.finrank_euclideanHull_le_finrank
    have hle2 : Module.finrank K H ≤ Module.finrank K C.euclideanDual := by
      rw [hH_def, ← euclideanHull_euclideanDual C]
      exact C.euclideanDual.finrank_euclideanHull_le_finrank
    change Module.finrank K ↥(T ⊔ T') = Fintype.card ι - 2 * Module.finrank K H; omega
  have hU_dim : Module.finrank K U = 2 * Module.finrank K H := by
    have h1 := Submodule.finrank_add_finrank_euclideanDual S
    have h2 : 2 * Module.finrank K H ≤ Fintype.card ι :=
      hH_def ▸ C.two_mul_finrank_euclideanHull_le_card
    change Module.finrank K S.euclideanDual = 2 * Module.finrank K H; omega
  have hHU : H ≤ U := by
    change H ≤ (T ⊔ T').euclideanDual; rw [euclideanDual_sup, le_inf_iff]
    exact ⟨C.euclideanHull_le_euclideanDual.trans (euclideanDual_antitone hT.le),
      C.euclideanHull_le_self.trans
        (C.euclideanDual_euclideanDual.symm.le.trans (euclideanDual_antitone hT'.le))⟩
  have hdet_U : QuadraticForm.detSquareClass (Q.restrict U) =
      quadraticChar K (-1) ^ Module.finrank K H :=
    detSquareClass_of_lagrangian (Module.finrank K H) (Q.restrict U)
      (nondegenerate_restrict_euclideanQuadraticForm_iff.mpr hS_lcd.euclideanDual) hU_dim
      (H.comap U.subtype) (Submodule.comapSubtypeEquivOfLe hHU).finrank_eq fun x hx ↦ by
        rw [QuadraticMap.restrict_apply, euclideanQuadraticForm_apply]
        exact mem_euclideanDual.mp (mem_euclideanHull.mp hx).2 x.1 (mem_euclideanHull.mp hx).1
  have hprod_one : C.euclideanSquareClass * C.euclideanDual.euclideanSquareClass *
      quadraticChar K (-1) ^ Module.finrank K H = 1 := by
    have h := QuadraticForm.Equivalent.detSquareClass_eq ⟨isoAll⟩
    rw [QuadraticForm.detSquareClass_prod, detSquareClass_euclideanQuadraticForm, hdet_S,
      hdet_U] at h; exact h
  have hε_dich : quadraticChar K (-1) ^ Module.finrank K H = 1 ∨
      quadraticChar K (-1) ^ Module.finrank K H = -1 := sq_eq_one_iff.mp <| by
    rw [← pow_mul, mul_comm, pow_mul, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), one_pow]
  rcases euclideanSquareClass_eq_one_or_neg_one C with hC | hC <;>
    rcases hε_dich with hε | hε <;> rw [hC, hε] at hprod_one ⊢ <;> omega

/-- **Existence criterion for Euclidean self-dual codes**: over a finite field $K$ with
$2 \in K^\times$ and coordinate set $\iota$ of even cardinality $2 k$, a Euclidean self-dual code
$C \le K^\iota$ exists if and only if $\eta(-1)^k = 1$. -/
theorem exists_isSelfDual_iff {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] {k : ℕ} (hn : Fintype.card ι = 2 * k) :
    (∃ C : Submodule K (ι → K), C.IsSelfDual) ↔ quadraticChar K (-1) ^ k = 1 := by
  constructor
  · rintro ⟨C, hC⟩
    have hfk : Module.finrank K C = k := by have := hC.two_mul_finrank_eq_card; omega
    have hdual := euclideanSquareClass_euclideanDual C
    rw [hC.euclideanDual_eq, euclideanSquareClass_of_isSelfOrthogonal hC.isSelfOrthogonal,
      euclideanHull_eq_self_iff_isSelfOrthogonal.mpr hC.isSelfOrthogonal, hfk, one_mul] at hdual
    exact hdual.symm
  · intro hε
    let w : Fin k × Fin 2 → K := fun p ↦ if p.2 = 0 then 1 else -1
    let Q₀ : QuadraticForm K (Fin k × Fin 2 → K) := QuadraticMap.weightedSumSquares K w
    have hprod_w : (∏ p : Fin k × Fin 2, w p) = (-1 : K) ^ k := by
      rw [Fintype.prod_prod_type]
      have hrow : ∀ i : Fin k, (∏ x : Fin 2, w (i, x)) = -1 := fun i ↦ by
        rw [Fin.prod_univ_two]; simp [w]
      simp [hrow]
    have hdet_Q₀ : Q₀.detSquareClass = 1 := by
      rw [QuadraticForm.detSquareClass_weightedSumSquares, hprod_w, map_pow, hε]
    have hQ₀_nondeg : Q₀.Nondegenerate :=
      (QuadraticForm.detSquareClass_ne_zero_iff Q₀).mp (by rw [hdet_Q₀]; decide)
    have hdim_eq : Module.finrank K (Fin k × Fin 2 → K) = Module.finrank K (ι → K) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn, mul_comm]
    obtain ⟨iso⟩ := (QuadraticForm.equivalent_iff_finrank_eq_and_detSquareClass_eq Q₀ hQ₀_nondeg
      (euclideanQuadraticForm K ι) (nondegenerate_euclideanQuadraticForm K ι)).mpr
      ⟨hdim_eq, hdet_Q₀.trans (detSquareClass_euclideanQuadraticForm K ι).symm⟩
    let j : (Fin k → K) →ₗ[K] (Fin k × Fin 2 → K) :=
      { toFun := fun a p ↦ a p.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hj_inj : Function.Injective j := fun a b hab ↦ funext fun i ↦ congrFun hab (i, 0)
    let L₀ := LinearMap.range j; let C := L₀.map iso.toLinearEquiv.toLinearMap
    have hC_iso : ∀ x ∈ C, x ⬝ᵥ x = 0 := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; rw [← euclideanQuadraticForm_apply]
      change euclideanQuadraticForm K ι (iso (j a)) = 0
      rw [iso.map_app, show Q₀ = QuadraticMap.weightedSumSquares K w from rfl,
        QuadraticMap.weightedSumSquares_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Fin.sum_univ_two]; simp [w, j]
    have hC_so : C.IsSelfOrthogonal := isSelfOrthogonal_iff.mpr fun x hx y hy ↦ by
      rw [← associated_euclideanQuadraticForm_apply, QuadraticMap.associated_apply]
      dsimp [QuadraticMap.polar]
      rw [euclideanQuadraticForm_apply, euclideanQuadraticForm_apply, euclideanQuadraticForm_apply,
        hC_iso (x + y) (add_mem hx hy), hC_iso x hx, hC_iso y hy]; simp
    have hC_dim : Fintype.card ι ≤ 2 * Module.finrank K C := by
      rw [iso.toLinearEquiv.finrank_map_eq L₀,
        (LinearMap.finrank_range_of_inj hj_inj).trans (Module.finrank_fin_fun K)]; omega
    exact ⟨C, hC_so.isSelfDual_of_card_le_two_mul_finrank hC_dim⟩

end EuclideanSquareClass

/-! ### One-step hull extension and self-orthogonal codeword counting -/

section SelfOrthogonalCount

/-- Adjoining a self-orthogonal vector $y \in C^\perp \setminus \mathrm{Hull}(C)$ to $C$ extends
its Euclidean hull by $K \cdot y$. -/
theorem euclideanHull_sup_span_singleton {K ι : Type*} [Field K] [Fintype ι]
    {C : Submodule K (ι → K)} {y : ι → K} (hyC : y ∈ C.euclideanDual) (hyy : y ⬝ᵥ y = 0) :
    (C ⊔ K ∙ y).euclideanHull = C.euclideanHull ⊔ K ∙ y := by
  have hy_span : y ∈ (C ⊔ K ∙ y).euclideanDual := by
    rw [euclideanDual_sup, mem_inf]; refine ⟨hyC, mem_euclideanDual_span.mpr ?_⟩
    rintro _ rfl; exact hyy
  refine le_antisymm ?_ (sup_le ?_ (span_le.mpr (Set.singleton_subset_iff.mpr
    (mem_euclideanHull.mpr ⟨mem_sup_right (mem_span_singleton_self y), hy_span⟩))))
  · intro x hx
    obtain ⟨hx_sup, hx_dual⟩ := mem_euclideanHull.mp hx
    obtain ⟨c, hc, z, hz, rfl⟩ := mem_sup.mp hx_sup
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
    have hc_dual : c ∈ C.euclideanDual := by
      rw [mem_euclideanDual]; intro u hu
      have h1 : u ⬝ᵥ (c + a • y) = 0 := mem_euclideanDual.mp hx_dual u (mem_sup_left hu)
      have h2 : u ⬝ᵥ y = 0 := mem_euclideanDual.mp hyC u hu
      rw [dotProduct_add, dotProduct_smul, h2, smul_zero, add_zero] at h1; exact h1
    exact add_mem (mem_sup_left (mem_euclideanHull.mpr ⟨hc, hc_dual⟩))
      (mem_sup_right (smul_mem _ a (mem_span_singleton_self y)))
  · intro x hx
    obtain ⟨hxC, hxCd⟩ := mem_euclideanHull.mp hx
    refine mem_euclideanHull.mpr ⟨mem_sup_left hxC, ?_⟩
    rw [euclideanDual_sup, mem_inf]
    refine ⟨hxCd, mem_euclideanDual_span.mpr ?_⟩
    rintro _ rfl; exact mem_euclideanDual'.mp hyC x hxC

/-- Adjoining a self-orthogonal vector $y \in C^\perp \setminus \mathrm{Hull}(C)$ preserves every
LCD complement $T$ of $C$. -/
theorem isLCDComplement_sup_span_singleton {K ι : Type*} [Field K] [Fintype ι]
    {C T : Submodule K (ι → K)} (hT : C.IsLCDComplement T) {y : ι → K}
    (hyC : y ∈ C.euclideanDual) (hyy : y ⬝ᵥ y = 0) (hyH : y ∉ C.euclideanHull) :
    (C ⊔ K ∙ y).IsLCDComplement T := by
  have hy_notC : y ∉ C := fun h ↦ hyH (mem_euclideanHull.mpr ⟨h, hyC⟩)
  rw [isLCDComplement_iff, euclideanHull_sup_span_singleton hyC hyy]
  refine ⟨?_, by rw [sup_right_comm, hT.sup_eq]⟩
  rw [eq_bot_iff]; rintro x ⟨hx_sup, hxT⟩
  obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.mp hx_sup
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
  have ha0 : a = 0 := by
    by_contra ha
    have hay : a • y ∈ C := by
      simpa using sub_mem (hT.le hxT) (C.euclideanHull_le_self hu)
    exact hy_notC (by simpa [smul_smul, inv_mul_cancel₀ ha] using smul_mem C a⁻¹ hay)
  subst ha0; simp only [zero_smul, add_zero] at hxT ⊢
  exact hT.disjoint.le_bot ⟨hu, hxT⟩

/-- Adjoining a self-orthogonal vector $y \in C^\perp \setminus \mathrm{Hull}(C)$ preserves the
Euclidean square class of $C$. -/
theorem euclideanSquareClass_sup_span_singleton {K ι : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [Fintype ι] {C : Submodule K (ι → K)} {y : ι → K}
    (hyC : y ∈ C.euclideanDual) (hyy : y ⬝ᵥ y = 0) (hyH : y ∉ C.euclideanHull) :
    (C ⊔ K ∙ y).euclideanSquareClass = C.euclideanSquareClass := by
  obtain ⟨T, hT⟩ := exists_isLCDComplement C
  rw [← (isLCDComplement_sup_span_singleton hT hyC hyy hyH).detSquareClass_eq, hT.detSquareClass_eq]

/-- Number of nonzero self-orthogonal vectors in a $t$-dimensional LCD code of square class $\chi$
over a finite field of order $q$ with $\varepsilon = \eta(-1)$. -/
def lcdNonzeroIsotropicCount (q : ℕ) (ε χ : ℤ) (t : ℕ) : ℤ :=
  if t = 0 then 0
  else if t % 2 = 1 then (q : ℤ) ^ (t - 1) - 1
  else ((q : ℤ) ^ (t / 2) - χ * ε ^ (t / 2)) * ((q : ℤ) ^ (t / 2 - 1) + χ * ε ^ (t / 2))

/-- Definitional expansion of `Submodule.lcdNonzeroIsotropicCount`. -/
theorem lcdNonzeroIsotropicCount_def (q : ℕ) (ε χ : ℤ) (t : ℕ) :
    lcdNonzeroIsotropicCount q ε χ t =
      if t = 0 then 0
      else if t % 2 = 1 then (q : ℤ) ^ (t - 1) - 1
      else ((q : ℤ) ^ (t / 2) - χ * ε ^ (t / 2)) * ((q : ℤ) ^ (t / 2 - 1) + χ * ε ^ (t / 2)) :=
  lcdNonzeroIsotropicCount.eq_def q ε χ t

@[simp]
theorem lcdNonzeroIsotropicCount_zero (q : ℕ) (ε χ : ℤ) :
    lcdNonzeroIsotropicCount q ε χ 0 = 0 := by
  rw [lcdNonzeroIsotropicCount_def]; simp

theorem lcdNonzeroIsotropicCount_of_odd (q : ℕ) (ε χ : ℤ) {t : ℕ} (ht : Odd t) :
    lcdNonzeroIsotropicCount q ε χ t = (q : ℤ) ^ (t - 1) - 1 := by
  obtain ⟨r, rfl⟩ := ht
  rw [lcdNonzeroIsotropicCount_def]
  simp [show (2 * r + 1) % 2 = 1 by omega]

theorem lcdNonzeroIsotropicCount_of_even (q : ℕ) (ε χ : ℤ) {t : ℕ} (ht : Even t) (ht0 : t ≠ 0) :
    lcdNonzeroIsotropicCount q ε χ t =
      ((q : ℤ) ^ (t / 2) - χ * ε ^ (t / 2)) * ((q : ℤ) ^ (t / 2 - 1) + χ * ε ^ (t / 2)) := by
  obtain ⟨r, rfl⟩ := ht
  rw [lcdNonzeroIsotropicCount_def]; split_ifs <;> first | rfl | omega

/-- **Self-orthogonal codewords outside the hull**: for any linear code $C \le K^\iota$ over a
finite field $K$ with $2 \in K^\times$,
$|\{x \in C \setminus \mathrm{Hull}(C) : x \cdot x = 0\}| = |K|^{\dim \mathrm{Hull}(C)}
\cdot M_{|K|, \eta(-1), \chi_C}(\dim C - \dim \mathrm{Hull}(C))$. -/
theorem natCard_selfOrthogonal_diff_euclideanHull {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] [Fintype ι] (C : Submodule K (ι → K)) :
    (Nat.card {x : ι → K // x ∈ C ∧ x ⬝ᵥ x = 0 ∧ x ∉ C.euclideanHull} : ℤ) =
      (Nat.card K : ℤ) ^ Module.finrank K C.euclideanHull *
        lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1)) C.euclideanSquareClass
          (Module.finrank K C - Module.finrank K C.euclideanHull) := by
  obtain ⟨T, hT⟩ := exists_isLCDComplement C
  let Q := (euclideanQuadraticForm K ι).restrict T
  have hQ : Q.Nondegenerate := nondegenerate_restrict_euclideanQuadraticForm_iff.mpr hT.isLCD
  have hCompl := isCompl_comap_of_isLCDComplement hT
  let eSum :=
    ((Submodule.comapSubtypeEquivOfLe C.euclideanHull_le_self).symm.prodCongr
      (Submodule.comapSubtypeEquivOfLe hT.le).symm).trans
      (Submodule.prodEquivOfIsCompl _ _ hCompl)
  have heSum_add : ∀ (p : C.euclideanHull × T), (eSum p : ι → K) = (p.1 : ι → K) + p.2 :=
    fun _ ↦ rfl
  have hdot_u : ∀ (u : C.euclideanHull) (t : T), (u : ι → K) ⬝ᵥ t.1 = 0 ∧
      (u : ι → K) ⬝ᵥ u.1 = 0 := fun u t ↦
    ⟨mem_euclideanDual'.mp (mem_euclideanHull.mp u.2).2 t.1 (hT.le t.2),
     mem_euclideanDual'.mp (mem_euclideanHull.mp u.2).2 u.1 (mem_euclideanHull.mp u.2).1⟩
  let eqv : C.euclideanHull × {t : T // t ≠ 0 ∧ Q t = 0} ≃
      {x : ι → K // x ∈ C ∧ x ⬝ᵥ x = 0 ∧ x ∉ C.euclideanHull} :=
    { toFun := fun ⟨u, t⟩ ↦ ⟨(u : ι → K) + t.1.1, by
        obtain ⟨hut, huu⟩ := hdot_u u t.1
        refine ⟨add_mem (C.euclideanHull_le_self u.2) (hT.le t.1.2), ?_, fun hmem ↦ ?_⟩
        · rw [add_dotProduct, dotProduct_add, dotProduct_add, huu, hut, dotProduct_comm t.1.1 u.1,
            hut, zero_add, zero_add, zero_add]
          simpa [Q] using t.2.2
        · have htH : t.1.1 ∈ C.euclideanHull := by simpa using sub_mem hmem u.2
          exact t.2.1 (Subtype.ext ((Submodule.mem_bot K).mp
            (hT.disjoint.le_bot ⟨htH, t.1.2⟩)))⟩
      invFun := fun x ↦
        let p := eSum.symm ⟨x.1, x.2.1⟩
        have hpx : (p.1 : ι → K) + (p.2 : ι → K) = x.1 := by
          rw [← heSum_add]; exact congrArg Subtype.val (eSum.apply_symm_apply ⟨x.1, x.2.1⟩)
        (p.1, ⟨p.2,
          fun h0 ↦ x.2.2.2 (by rw [← hpx, h0]; simp [p.1.2]),
          by
            obtain ⟨hut, huu⟩ := hdot_u p.1 p.2
            have hdot := x.2.2.1
            rw [← hpx, add_dotProduct, dotProduct_add, dotProduct_add, huu, hut,
              dotProduct_comm p.2.1 p.1.1, hut, zero_add, zero_add, zero_add] at hdot
            simpa [Q] using hdot⟩)
      left_inv := fun ⟨u, t⟩ ↦ by
        dsimp only
        have h0 :
            (⟨(u : ι → K) + t.1.1, add_mem (C.euclideanHull_le_self u.2) (hT.le t.1.2)⟩ :
              C) = eSum (u, t.1) :=
          Subtype.ext (heSum_add (u, t.1)).symm
        have h :
            eSum.symm ⟨(u : ι → K) + t.1.1,
              add_mem (C.euclideanHull_le_self u.2) (hT.le t.1.2)⟩ = (u, t.1) :=
          (congrArg eSum.symm h0).trans (eSum.symm_apply_apply (u, t.1))
        exact Prod.ext (congrArg (fun p : C.euclideanHull × T ↦ p.1) h)
          (Subtype.ext (congrArg (fun p : C.euclideanHull × T ↦ p.2) h))
      right_inv := fun x ↦ Subtype.ext <| by
        change ((eSum (eSum.symm ⟨x.1, x.2.1⟩) : C) : ι → K) = x.1
        rw [eSum.apply_symm_apply] }
  rw [← Nat.card_congr eqv, Nat.card_prod, Nat.cast_mul, Module.natCard_eq_pow_finrank (K := K),
    Nat.cast_pow, QuadraticForm.natCard_ne_zero_isotropic_eq Q hQ, hT.detSquareClass_eq,
    hT.finrank_eq, lcdNonzeroIsotropicCount_def]

/-- Total number of self-orthogonal codewords in a linear code $C \le K^\iota$ over a finite field
$K$ with $2 \in K^\times$. -/
theorem natCard_selfOrthogonal_eq {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] (C : Submodule K (ι → K)) :
    (Nat.card {x : ι → K // x ∈ C ∧ x ⬝ᵥ x = 0} : ℤ) =
      (Nat.card K : ℤ) ^ Module.finrank K C.euclideanHull *
        (1 + lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1)) C.euclideanSquareClass
          (Module.finrank K C - Module.finrank K C.euclideanHull)) := by
  classical
  let S := {x : ι → K // x ∈ C ∧ x ⬝ᵥ x = 0}
  have hsplit : Nat.card S =
      Nat.card {x : S // x.1 ∈ C.euclideanHull} + Nat.card {x : S // x.1 ∉ C.euclideanHull} := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun x : S ↦ x.1 ∈ C.euclideanHull))).symm
  have heq₁ : {x : S // x.1 ∈ C.euclideanHull} ≃ C.euclideanHull :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun u ↦ ⟨⟨u.1, C.euclideanHull_le_self u.2,
        mem_euclideanDual.mp (mem_euclideanHull.mp u.2).2 u.1 (mem_euclideanHull.mp u.2).1⟩, u.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have heq₂ : {x : S // x.1 ∉ C.euclideanHull} ≃
      {x : ι → K // x ∈ C ∧ x ⬝ᵥ x = 0 ∧ x ∉ C.euclideanHull} :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  change (Nat.card S : ℤ) = _
  rw [hsplit, Nat.cast_add, Nat.card_congr heq₁, Module.natCard_eq_pow_finrank (K := K),
    Nat.cast_pow, Nat.card_congr heq₂, natCard_selfOrthogonal_diff_euclideanHull]
  ring

end SelfOrthogonalCount

/-! ### Concrete witnesses over `ZMod 3` and `ZMod 5` -/

section ConcreteWitnesses

/-- Over $\mathbb{F}_3$, no Euclidean self-dual code of length $2$ exists since
$\eta(-1)^1 = -1 \neq 1$. -/
theorem not_exists_isSelfDual_zmod_three_fin_two :
    ¬ ∃ C : Submodule (ZMod 3) (Fin 2 → ZMod 3), C.IsSelfDual := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  rw [exists_isSelfDual_iff (k := 1) (by decide)]
  decide

/-- Over $\mathbb{F}_3$, a Euclidean self-dual code of length $4$ exists since
$\eta(-1)^2 = 1$. -/
theorem exists_isSelfDual_zmod_three_fin_four :
    ∃ C : Submodule (ZMod 3) (Fin 4 → ZMod 3), C.IsSelfDual := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  rw [exists_isSelfDual_iff (k := 2) (by decide)]
  decide

/-- Over $\mathbb{F}_5$, a Euclidean self-dual code of length $2$ exists since
$\eta(-1)^1 = 1$. -/
theorem exists_isSelfDual_zmod_five_fin_two :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ C : Submodule (ZMod 5) (Fin 2 → ZMod 5), C.IsSelfDual := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  dsimp only
  rw [exists_isSelfDual_iff (k := 1) (by decide)]
  decide

end ConcreteWitnesses

end Submodule

end
