module

public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.ConvolutionEnd
public import PaperLib.CategoryTheory.ModularTensorExtension.DeligneProduct
public import PaperLib.CategoryTheory.ModularTensorExtension.DeligneRealization
public import PaperLib.CategoryTheory.ModularTensorExtension.VerlindeAlgebra

/-!
# Diagonal Frobenius Objects, Convolution Algebras, and Deligne Tensor Realizations

Develops the theory of diagonal Frobenius monoid objects inside braided $\mathbb{C}$-linear
monoidal categories:

1. **Abstract diagonal Frobenius objects and convolution algebra isomorphism**
   (`DiagonalFrobeniusObj`, `diagonalFrobeniusConvEquiv`): given an internal commutative and
   cocommutative Frobenius monoid object $B$ decomposing as a multiplicity-free finite biproduct
   $\bigoplus_{i \in I} X_i$ compatible with a modular fusion ring $M$ up to a nonzero counit
   scale $c \in \mathbb{C}^\times$, the scaled summand projectors $c \cdot p_i$ induce an explicit
   $\mathbb{C}$-algebra isomorphism
   $\mathrm{End}_{\mathrm{conv}}(B) \simeq_{\mathbb{C}} \mathrm{Ver}(M)$, identifying the
   convolution trace $\tau_{\mathrm{conv}}$ with $c^2 \cdot \tau_{\mathrm{Ver}}$ and proving
   that $\tau_{\mathrm{conv}}$ is a symmetric Frobenius functional.
2. **Specialization to external Deligne products**
   (`deligneDiagonalSumObj`, `deligneDiagonalFrobeniusObj`): packages external diagonal sums
   $\bigoplus_{i \in I} G(i, i)$ in $C \boxtimes_{\mathbb{C}} \overline{C}$ realizing a modular
   fusion ring $M$ via `IsModularRealization`.
3. **Concrete axiom-free witnesses**: constructs the rank-$2$ semion diagonal Frobenius object in
   $\mathrm{Rep}_{\mathbb{C}}(C_2)$ (`zmodTwoDiagObj`, `diagonalFrobeniusZModTwoObj`), a
   non-unit-scale rank-$1$ witness in $\mathrm{Rep}_{\mathbb{C}}(C_2)$ (`zmodTwoUnitDoubleObj`,
   `diagonalFrobeniusZModTwoUnitDoubleObj`), and an arbitrary-scale Deligne-product realization
   witness (`exists_deligneDiagonalFrobenius_trivial`) under standard Lean axioms.

## Main declarations

- `CategoryTheory.DiagonalFrobeniusObj`, `CategoryTheory.DiagonalFrobeniusObj.proj`,
  `CategoryTheory.DiagonalFrobeniusObj.one_eq_smul_proj`,
  `CategoryTheory.DiagonalFrobeniusObj.proj_mul`,
  `CategoryTheory.DiagonalFrobeniusObj.convTrace_proj`
- `CategoryTheory.diagonalFrobeniusConvEquiv`,
  `CategoryTheory.diagonalFrobeniusConvEquiv_symm_basis`,
  `CategoryTheory.diagonalFrobeniusConvEquiv_proj`,
  `CategoryTheory.diagonalFrobeniusConvEquiv_smul_proj`,
  `CategoryTheory.convTrace_diagonalFrobeniusConvEquiv`,
  `CategoryTheory.convTrace_diagonalFrobeniusConvEquiv_of_one`,
  `CategoryTheory.isSymmetricFrobeniusFunctional_convTrace_of_diagonal`
- `CategoryTheory.deligneDiagonalSumObj`, `CategoryTheory.deligneDiagonalFrobeniusObj`
- `CategoryTheory.zmodTwoDiagRep`, `CategoryTheory.zmodTwoDiagObj`,
  `CategoryTheory.diagonalFrobeniusZModTwoObj`, `CategoryTheory.diagonalZModTwoUnitEquiv`,
  `CategoryTheory.convTrace_diagonalZModTwo_eq_verlindeTrace`,
  `CategoryTheory.isSymmetricFrobeniusFunctional_convTrace_diagonalZModTwo`,
  `CategoryTheory.nontrivial_frobConvEnd_diagonalZModTwo`
- `CategoryTheory.zmodTwoUnitDoubleObj`,
  `CategoryTheory.diagonalFrobeniusZModTwoUnitDoubleObj`,
  `CategoryTheory.exists_deligneDiagonalFrobenius_trivial`
-/

public section

universe w v u

namespace CategoryTheory

open CategoryTheory.Limits MonoidalCategory BraidedCategory PaperLib.CategoryTheory
open scoped MonObj ComonObj BigOperators

/-! ### 1. Abstract Diagonal Frobenius Objects and Convolution Algebra Isomorphism -/

section AbstractDiagonalFrobenius

/-- Data packaging a commutative and cocommutative internal Frobenius monoid object `obj` in a
$\mathbb{C}$-linear braided monoidal category `C` that decomposes as a multiplicity-free finite
biproduct $\bigoplus_{i \in I} X_i$ with unit summand $X_{\mathbf{1}} \cong \mathbf{1}_C$,
nonzero counit scaling `scale`, and multiplication-comultiplication structure constants matching
`M.fusion`. -/
structure DiagonalFrobeniusObj {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] where
  /-- The underlying Frobenius monoid object in `C`. -/
  obj : C
  /-- Internal monoid structure on `obj`. -/
  [monObj : MonObj obj]
  /-- Internal comonoid structure on `obj`. -/
  [comonObj : ComonObj obj]
  /-- Frobenius monoid compatibility on `obj`. -/
  [frobObj : IsFrobeniusMonObj obj]
  /-- Commutativity of the multiplication on `obj`. -/
  [commMon : IsCommMonObj obj]
  /-- Cocommutativity of the comultiplication on `obj`. -/
  [commComon : IsCommComonObj obj]
  /-- Simple-like biproduct summands indexed by `I`. -/
  summand : I → C
  /-- Biproduct inclusion morphisms `summand i ⟶ obj`. -/
  ι : ∀ i : I, summand i ⟶ obj
  /-- Biproduct projection morphisms `obj ⟶ summand i`. -/
  π : ∀ i : I, obj ⟶ summand i
  /-- Orthogonality idempotence `ι i ≫ π i = 𝟙 (summand i)`. -/
  ι_π_self : ∀ i : I, ι i ≫ π i = 𝟙 (summand i)
  /-- Orthogonality vanishing `ι i ≫ π j = 0` for `i ≠ j`. -/
  ι_π_ne : ∀ i j : I, i ≠ j → ι i ≫ π j = 0
  /-- Biproduct completeness `∑ i, π i ≫ ι i = 𝟙 obj`. -/
  total : ∑ i : I, π i ≫ ι i = 𝟙 obj
  /-- Scalar identification of endomorphisms on each summand `summand i`. -/
  eSummand : ∀ i : I, End (summand i) ≃ₐ[ℂ] ℂ
  /-- Absence of nonzero morphisms between distinct summands. -/
  hom_zero : ∀ i j : I, i ≠ j → Subsingleton (summand i ⟶ summand j)
  /-- Isomorphism between the unit-labeled summand and the monoidal unit. -/
  unitIso : summand M.unit ≅ 𝟙_ C
  /-- Nonzero counit scaling factor. -/
  scale : ℂ
  /-- Nonvanishing of `scale`. -/
  scale_ne_zero : scale ≠ 0
  /-- Compatibility of `η[obj]` with `unitIso.inv` and `ι M.unit`. -/
  one_eq : η[obj] = unitIso.inv ≫ ι M.unit
  /-- Compatibility of `ε[obj]` with `scale`, `π M.unit`, and `unitIso.hom`. -/
  counit_eq : ε[obj] = scale • (π M.unit ≫ unitIso.hom)
  /-- Diagonal multiplication-comultiplication structure constants matching `M.fusion`. -/
  mul_comul_coeff : ∀ i j k : I,
    eSummand k
        (End.of (ι k ≫ Δ[obj] ≫ ((π i ≫ ι i) ⊗ₘ (π j ≫ ι j)) ≫ μ[obj] ≫ π k)) =
      scale⁻¹ * (M.fusion i j k : ℂ)

namespace DiagonalFrobeniusObj

attribute [instance] monObj comonObj frobObj commMon commComon

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- The biproduct summand projector `biproductProj d.ι d.π i` in `FrobConvEnd d.obj`. -/
@[expose]
def proj (d : DiagonalFrobeniusObj M C) (i : I) : FrobConvEnd d.obj :=
  biproductProj d.ι d.π i

/-- Definitional unfolding of `DiagonalFrobeniusObj.proj`. -/
theorem proj_def (d : DiagonalFrobeniusObj M C) (i : I) :
    d.proj i = biproductProj d.ι d.π i := rfl

@[simp, grind =]
theorem proj_hom (d : DiagonalFrobeniusObj M C) (i : I) :
    (d.proj i).hom = d.π i ≫ d.ι i := rfl

/-- The convolution identity `1 : FrobConvEnd d.obj` equals `d.scale • d.proj M.unit`. -/
theorem one_eq_smul_proj (d : DiagonalFrobeniusObj M C) :
    (1 : FrobConvEnd d.obj) = d.scale • d.proj M.unit := by
  ext
  simp only [FrobConvEnd.one_hom, FrobConvEnd.smul_hom, proj_hom, d.counit_eq, d.one_eq,
    Linear.smul_comp, Category.assoc, d.unitIso.hom_inv_id_assoc]

/-- Convolution product of two summand projectors expressed via `M.fusion`. -/
theorem proj_mul (d : DiagonalFrobeniusObj M C) (i j : I) :
    d.proj i * d.proj j = d.scale⁻¹ • ∑ k : I, (M.fusion i j k : ℂ) • d.proj k := by
  rw [proj_def, proj_def, biproductProj_mul d.ι d.π d.total d.eSummand d.hom_zero i j]
  simp_rw [d.mul_comul_coeff, ← smul_smul, ← Finset.smul_sum, proj_def]

/-- Evaluation of `convTrace eUnit` on a summand projector `d.proj i`. -/
theorem convTrace_proj (d : DiagonalFrobeniusObj M C) (eUnit : End (𝟙_ C) ≃ₐ[ℂ] ℂ) (i : I) :
    convTrace eUnit (d.proj i) = if i = M.unit then d.scale else 0 := by
  rw [proj_def, convTrace_biproductProj, d.one_eq, d.counit_eq]
  by_cases hi : i = M.unit
  · subst hi
    simp only [↓reduceIte, Linear.comp_smul, Category.assoc, reassoc_of% d.ι_π_self M.unit,
      d.unitIso.inv_hom_id, End.of_smul, End.of_id, map_smul, map_one, smul_eq_mul, mul_one]
  · simp only [hi, ↓reduceIte, Linear.comp_smul, Category.assoc,
      reassoc_of% d.ι_π_ne M.unit i (Ne.symm hi), Limits.zero_comp, Limits.comp_zero,
      smul_zero, End.of_zero, map_zero]

end DiagonalFrobeniusObj

section ConvEquiv

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

private noncomputable def toVerlinde (d : DiagonalFrobeniusObj M C)
    (f : FrobConvEnd d.obj) : ModularFusionRing.VerlindeAlgebra M :=
  ⟨fun i ↦ d.scale⁻¹ * d.eSummand i (End.of (d.ι i ≫ f.hom ≫ d.π i))⟩

private noncomputable def fromVerlinde (d : DiagonalFrobeniusObj M C)
    (x : ModularFusionRing.VerlindeAlgebra M) : FrobConvEnd d.obj :=
  ∑ i : I, (x.coeff i * d.scale) • d.proj i

private lemma fromVerlinde_one (d : DiagonalFrobeniusObj M C) :
    fromVerlinde d 1 = 1 := by
  dsimp only [fromVerlinde]
  rw [Finset.sum_eq_single M.unit]
  · simp [d.one_eq_smul_proj]
  · intro i _ hi
    simp [ModularFusionRing.VerlindeAlgebra.one_coeff, hi]
  · intro h
    exact absurd (Finset.mem_univ M.unit) h

private lemma fromVerlinde_mul (d : DiagonalFrobeniusObj M C)
    (x y : ModularFusionRing.VerlindeAlgebra M) :
    fromVerlinde d (x * y) = fromVerlinde d x * fromVerlinde d y := by
  dsimp only [fromVerlinde]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, d.proj_mul, Finset.smul_sum, smul_smul]
  conv_rhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc ((x * y).coeff k * d.scale) • d.proj k
      = (∑ i : I, ∑ j : I, x.coeff i * y.coeff j * (M.fusion i j k : ℂ) * d.scale) •
          d.proj k := by
        congr 1
        rw [ModularFusionRing.VerlindeAlgebra.mul_coeff, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul ..
    _ = ∑ i : I, ∑ j : I,
          (x.coeff i * y.coeff j * (M.fusion i j k : ℂ) * d.scale) • d.proj k := by
        simp_rw [Finset.sum_smul]
    _ = ∑ i : I, ∑ j : I,
          ((x.coeff i * d.scale) * (y.coeff j * d.scale) *
            (d.scale⁻¹ * (M.fusion i j k : ℂ))) • d.proj k := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have hs : d.scale * d.scale⁻¹ = 1 := mul_inv_cancel₀ d.scale_ne_zero
        calc x.coeff i * y.coeff j * (M.fusion i j k : ℂ) * d.scale
            = x.coeff i * y.coeff j * (M.fusion i j k : ℂ) *
                ((d.scale * d.scale⁻¹) * d.scale) := by rw [hs, one_mul]
          _ = (x.coeff i * d.scale) * (y.coeff j * d.scale) *
                (d.scale⁻¹ * (M.fusion i j k : ℂ)) := by ring

private lemma fromVerlinde_add (d : DiagonalFrobeniusObj M C)
    (x y : ModularFusionRing.VerlindeAlgebra M) :
    fromVerlinde d (x + y) = fromVerlinde d x + fromVerlinde d y := by
  dsimp only [fromVerlinde]
  simp_rw [ModularFusionRing.VerlindeAlgebra.add_coeff, add_mul, add_smul,
    Finset.sum_add_distrib]

private lemma toVerlinde_fromVerlinde (d : DiagonalFrobeniusObj M C)
    (x : ModularFusionRing.VerlindeAlgebra M) :
    toVerlinde d (fromVerlinde d x) = x := by
  ext j
  dsimp only [toVerlinde, fromVerlinde]
  simp only [FrobConvEnd.sum_hom, FrobConvEnd.smul_hom, DiagonalFrobeniusObj.proj_hom,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  rw [Finset.sum_eq_single j]
  · simp only [← Category.assoc, d.ι_π_self, Category.id_comp, End.of_smul, End.of_id,
      map_smul, map_one, smul_eq_mul, mul_one]
    rw [mul_comm (x.coeff j) d.scale, ← mul_assoc, inv_mul_cancel₀ d.scale_ne_zero, one_mul]
  · intro i _ hij
    simp only [← Category.assoc, d.ι_π_ne j i hij.symm, Limits.zero_comp, smul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma fromVerlinde_toVerlinde (d : DiagonalFrobeniusObj M C)
    (f : FrobConvEnd d.obj) :
    fromVerlinde d (toVerlinde d f) = f := by
  ext
  dsimp only [fromVerlinde, toVerlinde]
  simp only [FrobConvEnd.sum_hom, FrobConvEnd.smul_hom, DiagonalFrobeniusObj.proj_hom]
  have hterm : ∀ i : I,
      (d.scale⁻¹ * d.eSummand i (End.of (d.ι i ≫ f.hom ≫ d.π i)) * d.scale) •
          (d.π i ≫ d.ι i) =
        d.eSummand i (End.of (d.ι i ≫ f.hom ≫ d.π i)) • (d.π i ≫ d.ι i) := fun i ↦ by
    congr 1
    rw [mul_assoc, mul_comm (d.eSummand i _) d.scale, ← mul_assoc,
      inv_mul_cancel₀ d.scale_ne_zero, one_mul]
  simp_rw [hterm]
  exact (hom_eq_sum_biproductProj d.ι d.π d.total d.eSummand d.hom_zero f.hom).symm

/-- Explicit $\mathbb{C}$-algebra isomorphism `FrobConvEnd d.obj ≃ₐ[ℂ] VerlindeAlgebra M`
associated with a diagonal Frobenius object `d : DiagonalFrobeniusObj M C`, sending
`d.scale • d.proj i` to `VerlindeAlgebra.basis M i`. -/
noncomputable def diagonalFrobeniusConvEquiv (d : DiagonalFrobeniusObj M C) :
    FrobConvEnd d.obj ≃ₐ[ℂ] ModularFusionRing.VerlindeAlgebra M where
  toFun := toVerlinde d
  invFun := fromVerlinde d
  left_inv := fromVerlinde_toVerlinde d
  right_inv := toVerlinde_fromVerlinde d
  map_mul' f g := by
    conv_lhs => rw [← fromVerlinde_toVerlinde d f, ← fromVerlinde_toVerlinde d g]
    rw [← fromVerlinde_mul, toVerlinde_fromVerlinde]
  map_add' f g := by
    conv_lhs => rw [← fromVerlinde_toVerlinde d f, ← fromVerlinde_toVerlinde d g]
    rw [← fromVerlinde_add, toVerlinde_fromVerlinde]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hsm : r • (1 : FrobConvEnd d.obj) =
        fromVerlinde d (r • (1 : ModularFusionRing.VerlindeAlgebra M)) := by
      rw [← fromVerlinde_one d]
      dsimp only [fromVerlinde]
      simp only [Finset.smul_sum, smul_smul, ModularFusionRing.VerlindeAlgebra.smul_coeff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring_nf
    rw [hsm, toVerlinde_fromVerlinde]

/-- Inverse evaluation of `diagonalFrobeniusConvEquiv` on canonical basis elements. -/
@[simp]
theorem diagonalFrobeniusConvEquiv_symm_basis (d : DiagonalFrobeniusObj M C) (i : I) :
    (diagonalFrobeniusConvEquiv d).symm (ModularFusionRing.VerlindeAlgebra.basis M i) =
      d.scale • d.proj i := by
  change fromVerlinde d (ModularFusionRing.VerlindeAlgebra.basis M i) = d.scale • d.proj i
  dsimp only [fromVerlinde]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [ModularFusionRing.VerlindeAlgebra.basis_coeff, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Forward evaluation of `diagonalFrobeniusConvEquiv` on an unscaled summand projector. -/
@[simp]
theorem diagonalFrobeniusConvEquiv_proj (d : DiagonalFrobeniusObj M C) (i : I) :
    diagonalFrobeniusConvEquiv d (d.proj i) =
      d.scale⁻¹ • ModularFusionRing.VerlindeAlgebra.basis M i := by
  apply (diagonalFrobeniusConvEquiv d).symm.injective
  simp [smul_smul, inv_mul_cancel₀ d.scale_ne_zero]

/-- Forward evaluation of `diagonalFrobeniusConvEquiv` on a scaled projector `d.scale • d.proj i`.
-/
theorem diagonalFrobeniusConvEquiv_smul_proj (d : DiagonalFrobeniusObj M C) (i : I) :
    diagonalFrobeniusConvEquiv d (d.scale • d.proj i) =
      ModularFusionRing.VerlindeAlgebra.basis M i := by
  rw [map_smul, diagonalFrobeniusConvEquiv_proj, smul_smul, mul_inv_cancel₀ d.scale_ne_zero,
    one_smul]

/-- Identification of the categorical convolution trace on `FrobConvEnd d.obj` with
`d.scale ^ 2` times the Verlinde Frobenius trace on `VerlindeAlgebra M`. -/
theorem convTrace_diagonalFrobeniusConvEquiv (d : DiagonalFrobeniusObj M C)
    (eUnit : End (𝟙_ C) ≃ₐ[ℂ] ℂ) (f : FrobConvEnd d.obj) :
    convTrace eUnit f =
      (d.scale * d.scale) *
        ModularFusionRing.verlindeTrace M (diagonalFrobeniusConvEquiv d f) := by
  let x := diagonalFrobeniusConvEquiv d f
  have hf : f = ∑ i : I, (x.coeff i * d.scale) • d.proj i := by
    calc f = (diagonalFrobeniusConvEquiv d).symm x :=
          ((diagonalFrobeniusConvEquiv d).symm_apply_apply f).symm
      _ = ∑ i : I, (x.coeff i * d.scale) • d.proj i := rfl
  conv_lhs => rw [hf]
  simp only [map_sum, map_smul, smul_eq_mul, d.convTrace_proj eUnit]
  rw [Finset.sum_eq_single M.unit]
  · simp only [↓reduceIte, ModularFusionRing.verlindeTrace_apply]
    change x.coeff M.unit * d.scale * d.scale = (d.scale * d.scale) * x.coeff M.unit
    ring
  · intro i _ hi
    simp [hi]
  · intro hm
    exact absurd (Finset.mem_univ M.unit) hm

/-- Exact match between `convTrace eUnit` and `verlindeTrace M` when `d.scale = 1`. -/
theorem convTrace_diagonalFrobeniusConvEquiv_of_one (d : DiagonalFrobeniusObj M C)
    (hscale : d.scale = 1) (eUnit : End (𝟙_ C) ≃ₐ[ℂ] ℂ) (f : FrobConvEnd d.obj) :
    convTrace eUnit f = ModularFusionRing.verlindeTrace M (diagonalFrobeniusConvEquiv d f) := by
  rw [convTrace_diagonalFrobeniusConvEquiv, hscale, mul_one, one_mul]

/-- The convolution trace `convTrace eUnit` of any diagonal Frobenius object is a symmetric
Frobenius functional on `FrobConvEnd d.obj`. -/
theorem isSymmetricFrobeniusFunctional_convTrace_of_diagonal
    (d : DiagonalFrobeniusObj M C) (eUnit : End (𝟙_ C) ≃ₐ[ℂ] ℂ) :
    (convTrace (B := d.obj) eUnit).IsSymmetricFrobeniusFunctional := by
  let e := diagonalFrobeniusConvEquiv d
  have htr : ∀ f, convTrace eUnit f =
      (d.scale * d.scale) * ModularFusionRing.verlindeTrace M (e f) :=
    convTrace_diagonalFrobeniusConvEquiv d eUnit
  have hcc : d.scale * d.scale ≠ 0 := mul_ne_zero d.scale_ne_zero d.scale_ne_zero
  have hsym := ModularFusionRing.isSymmetricFrobeniusFunctional_verlindeTrace M
  refine ⟨LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun f hf ↦ ?_, fun g hg ↦ ?_⟩, fun f g ↦ ?_⟩
  · refine e.injective <| (map_zero e).symm ▸ hsym.isFrobeniusFunctional.eq_zero_of_forall_left
      fun y ↦ (mul_eq_zero.mp ?_).resolve_left hcc
    simpa only [htr, map_mul e, AlgEquiv.apply_symm_apply] using hf (e.symm y)
  · refine e.injective <| (map_zero e).symm ▸ hsym.isFrobeniusFunctional.eq_zero_of_forall_right
      fun x ↦ (mul_eq_zero.mp ?_).resolve_left hcc
    simpa only [htr, map_mul e, AlgEquiv.apply_symm_apply] using hg (e.symm x)
  · rw [htr, htr, map_mul e, map_mul e, hsym.apply_mul_comm]

end ConvEquiv

end AbstractDiagonalFrobenius

/-! ### 2. Specialization to External Diagonal Objects in `DeligneTensorProd ℂ C (BraidedRev C)` -/

section DeligneSpecialization

/-- The external diagonal biproduct object $\bigoplus_{i \in I} G(i, i)$ in the Deligne tensor
product $C \boxtimes_{\mathbb{C}} \overline{C}$ attached to an enumeration
`e : I ≃ TauCeti.SimpleClasses C`. -/
@[expose]
noncomputable def deligneDiagonalSumObj {I : Type} [Fintype I] {C : Type 1} [Category.{0} C]
    [Abelian C] [Linear ℂ C] [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [Simple (𝟙_ C)]
    [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)] (e : I ≃ TauCeti.SimpleClasses C) :
    DeligneTensorProd ℂ C (BraidedRev C) :=
  let eRev := e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)
  let hGen := isSplitGeneratorFamily_deligneGen e eRev
  let _ : Abelian (DeligneTensorProd ℂ C (BraidedRev C)) := abelianOfSplitGenerators hGen
  ⨁ fun i : I ↦ deligneGen e eRev (i, i)

section DelignePackager

variable {I : Type} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
variable {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C]
variable [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
variable [MonoidalLinear ℂ C] [RigidCategory C] [TauCeti.PivotalCategory C]
variable [TauCeti.SphericalCategory C] [BraidedCategory C] [TauCeti.BalancedCategory C]
variable [TauCeti.RibbonCategory C] [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]

/-- Packages an internal commutative and cocommutative Frobenius monoid structure on
`deligneDiagonalSumObj e` inside `DeligneTensorProd ℂ C (BraidedRev C)` into a
`DiagonalFrobeniusObj M (DeligneTensorProd ℂ C (BraidedRev C))`. -/
noncomputable def deligneDiagonalFrobeniusObj (e : I ≃ TauCeti.SimpleClasses C)
    (hM : IsModularRealization M C e)
    [MonObj (deligneDiagonalSumObj e)] [ComonObj (deligneDiagonalSumObj e)]
    [IsFrobeniusMonObj (deligneDiagonalSumObj e)] [IsCommMonObj (deligneDiagonalSumObj e)]
    [IsCommComonObj (deligneDiagonalSumObj e)]
    (scale : ℂ) (hscale : scale ≠ 0)
    (hη : η[deligneDiagonalSumObj e] =
      (deligneUnitIso (M₂ := M.rev) hM hM.braidedRev).inv ≫
        biproduct.ι (fun i : I ↦
          deligneGen e (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) (i, i))
          M.unit)
    (hε : ε[deligneDiagonalSumObj e] =
      scale •
        (biproduct.π (fun i : I ↦
          deligneGen e (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) (i, i))
          M.unit ≫ (deligneUnitIso (M₂ := M.rev) hM hM.braidedRev).hom))
    (hmul : ∀ i j k : I,
      biproduct.ι (fun r : I ↦
          deligneGen e (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) (r, r))
          k ≫
        Δ[deligneDiagonalSumObj e] ≫
        ((biproduct.π (fun r : I ↦
            deligneGen e (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) (r, r))
            i ≫
          biproduct.ι (fun r : I ↦
            deligneGen e (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) (r, r))
            i) ⊗ₘ
         (biproduct.π (fun r : I ↦
            deligneGen e (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) (r, r))
            j ≫
          biproduct.ι (fun r : I ↦
            deligneGen e (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) (r, r))
            j)) ≫
        μ[deligneDiagonalSumObj e] ≫
        biproduct.π (fun r : I ↦
          deligneGen e (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) (r, r))
          k =
      (scale⁻¹ * (M.fusion i j k : ℂ)) •
        𝟙 (deligneGen e
          (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) (k, k))) :
    DiagonalFrobeniusObj M (DeligneTensorProd ℂ C (BraidedRev C)) :=
  let eRev := e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)
  let summand := fun i : I ↦ deligneGen e eRev (i, i)
  let hGen := isSplitGeneratorFamily_deligneGen e eRev
  let _ : Abelian (DeligneTensorProd ℂ C (BraidedRev C)) := abelianOfSplitGenerators hGen
  let _ : ∀ p, Simple (deligneGen e eRev p) := simple_of_splitGenerators hGen
  have _ : ∀ p, FiniteDimensional ℂ (deligneGen e eRev p ⟶ deligneGen e eRev p) :=
    fun p ↦ hGen.finDim_hom p (deligneGen e eRev p)
  { obj := deligneDiagonalSumObj e
    summand := summand
    ι := biproduct.ι summand
    π := biproduct.π summand
    ι_π_self := biproduct.ι_π_self summand
    ι_π_ne := fun i j hij ↦ biproduct.ι_π_ne summand hij
    total := biproduct.total
    eSummand := fun i ↦ TauCeti.endAlgEquivOfSimple ℂ (summand i)
    hom_zero := fun i j hij ↦ ⟨fun f g ↦ by
      have hp : (i, i) ≠ (j, j) := fun h ↦ hij (Prod.mk.inj h).1
      rw [hGen.hom_zero (i, i) (j, j) hp f, hGen.hom_zero (i, i) (j, j) hp g]⟩
    unitIso := deligneUnitIso (M₂ := M.rev) hM hM.braidedRev
    scale := scale
    scale_ne_zero := hscale
    one_eq := hη
    counit_eq := hε
    mul_comul_coeff := fun i j k ↦ (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).mpr (hmul i j k) }

@[simp]
theorem deligneDiagonalFrobeniusObj_obj (e : I ≃ TauCeti.SimpleClasses C)
    (hM : IsModularRealization M C e)
    [MonObj (deligneDiagonalSumObj e)] [ComonObj (deligneDiagonalSumObj e)]
    [IsFrobeniusMonObj (deligneDiagonalSumObj e)] [IsCommMonObj (deligneDiagonalSumObj e)]
    [IsCommComonObj (deligneDiagonalSumObj e)]
    (scale : ℂ) (hscale : scale ≠ 0) (hη) (hε) (hmul) :
    (deligneDiagonalFrobeniusObj e hM scale hscale hη hε hmul).obj =
      deligneDiagonalSumObj e := by rfl

@[simp]
theorem deligneDiagonalFrobeniusObj_scale (e : I ≃ TauCeti.SimpleClasses C)
    (hM : IsModularRealization M C e)
    [MonObj (deligneDiagonalSumObj e)] [ComonObj (deligneDiagonalSumObj e)]
    [IsFrobeniusMonObj (deligneDiagonalSumObj e)] [IsCommMonObj (deligneDiagonalSumObj e)]
    [IsCommComonObj (deligneDiagonalSumObj e)]
    (scale : ℂ) (hscale : scale ≠ 0) (hη) (hε) (hmul) :
    (deligneDiagonalFrobeniusObj e hM scale hscale hη hε hmul).scale = scale := by rfl

/-- The `i`-th biproduct summand of `deligneDiagonalFrobeniusObj e hM` is the diagonal tensor
generator `(i, i)` in `DeligneTensorProd ℂ C (BraidedRev C)`. -/
theorem deligneDiagonalFrobeniusObj_summand (e : I ≃ TauCeti.SimpleClasses C)
    (hM : IsModularRealization M C e)
    [MonObj (deligneDiagonalSumObj e)] [ComonObj (deligneDiagonalSumObj e)]
    [IsFrobeniusMonObj (deligneDiagonalSumObj e)] [IsCommMonObj (deligneDiagonalSumObj e)]
    [IsCommComonObj (deligneDiagonalSumObj e)]
    (scale : ℂ) (hscale : scale ≠ 0) (hη) (hε) (hmul) (i : I) :
    (deligneDiagonalFrobeniusObj e hM scale hscale hη hε hmul).summand i =
      deligneGen e (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) (i, i) := by
  rfl

end DelignePackager

end DeligneSpecialization

/-! ### 3. Concrete Axiom-Free Witnesses -/

section ConcreteWitnesses

open scoped TensorProduct

private abbrev C2 := Multiplicative (ZMod 2)

private lemma zmodTwo_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private def zmodTwoSignChar (i : ZMod 2) (h : C2) : ℂ :=
  if i = 0 ∨ h.toAdd = 0 then 1 else -1

private lemma zmodTwoSignChar_mul_right (i : ZMod 2) (h₁ h₂ : C2) :
    zmodTwoSignChar i (h₁ * h₂) = zmodTwoSignChar i h₁ * zmodTwoSignChar i h₂ := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [zmodTwoSignChar, toAdd_mul]
  rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases h₁.toAdd with h1 | h1 <;>
    rcases zmodTwo_cases h₂.toAdd with h2 | h2 <;>
    simp only [h1, h2, h11, zero_add, add_zero, one_ne_zero, or_self, or_true, true_or,
      ↓reduceIte] <;> norm_num

private def zmodTwoSignRep (i : ZMod 2) : Representation ℂ C2 ℂ where
  toFun h := zmodTwoSignChar i h • LinearMap.id
  map_one' := LinearMap.ext fun _ ↦ by simp [zmodTwoSignChar]
  map_mul' h₁ h₂ := LinearMap.ext fun _ ↦ by simp [zmodTwoSignChar_mul_right]; ring

/-- The rank-$2$ $C_2$-graded representation $\mathbb{C} \oplus \mathbb{C}_{\mathrm{sgn}}$ of
$C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
@[expose]
def zmodTwoDiagRep : Representation ℂ (Multiplicative (ZMod 2)) (ℂ × ℂ) where
  toFun h :=
    { toFun := fun p ↦ (p.1, (if h.toAdd = 0 then (1 : ℂ) else -1) * p.2)
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
  map_one' := LinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp
  map_mul' h₁ h₂ := LinearMap.ext fun ⟨_, y⟩ ↦ by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    ext
    · rfl
    · change (if (h₁ * h₂).toAdd = 0 then (1 : ℂ) else -1) * y =
        (if h₁.toAdd = 0 then (1 : ℂ) else -1) *
          ((if h₂.toAdd = 0 then (1 : ℂ) else -1) * y)
      rw [toAdd_mul]
      rcases zmodTwo_cases h₁.toAdd with a | a <;> rcases zmodTwo_cases h₂.toAdd with b | b <;>
        simp only [a, b, h11, zero_add, add_zero, one_ne_zero, ↓reduceIte] <;> ring

/-- The rank-$2$ $C_2$-graded commutative Frobenius monoid object
$\mathbb{C} \oplus \mathbb{C}_{\mathrm{sgn}}$ in $\mathrm{Rep}_{\mathbb{C}}(C_2)$. -/
abbrev zmodTwoDiagObj : Rep.{0} ℂ (Multiplicative (ZMod 2)) := Rep.of zmodTwoDiagRep

/-- Internal monoid structure on `zmodTwoDiagObj`. -/
noncomputable instance instMonObjZModTwoDiagObj : MonObj zmodTwoDiagObj where
  one := Rep.ofHom ⟨LinearMap.inl ℂ ℂ ℂ,
    fun _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [zmodTwoDiagRep]⟩
  mul := Rep.ofHom ⟨TensorProduct.lift
      { toFun := fun p : ℂ × ℂ ↦
          { toFun := fun q : ℂ × ℂ ↦ (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1),
            map_add' := fun _ _ ↦ by ext <;> simp <;> ring,
            map_smul' := fun _ _ ↦ by ext <;> simp <;> ring },
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> ring,
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> ring },
    fun g ↦ TensorProduct.ext' fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
      ext <;> dsimp [zmodTwoDiagRep] <;> split_ifs <;> ring⟩
  one_mul := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext' fun r ⟨a, b⟩ ↦ by ext <;> simp
  mul_one := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext' fun ⟨a, b⟩ r ↦ by ext <;> simp <;> ring
  mul_assoc := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext_threefold fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ ↦ by ext <;> simp <;> ring

/-- Internal comonoid structure on `zmodTwoDiagObj`. -/
noncomputable instance instComonObjZModTwoDiagObj : ComonObj zmodTwoDiagObj where
  counit := Rep.ofHom ⟨LinearMap.fst ℂ ℂ ℂ, fun _ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ rfl⟩
  comul := Rep.ofHom ⟨{
      toFun := fun p : ℂ × ℂ ↦
        (p.1, p.2) ⊗ₜ[ℂ] ((1 : ℂ), 0) + (p.2, p.1) ⊗ₜ[ℂ] ((0 : ℂ), 1),
      map_add' := fun p q ↦ by
        change ((p.1, p.2) + (q.1, q.2)) ⊗ₜ[ℂ] _ + ((p.2, p.1) + (q.2, q.1)) ⊗ₜ[ℂ] _ = _
        rw [TensorProduct.add_tmul, TensorProduct.add_tmul]; abel,
      map_smul' := fun r p ↦ by
        change (r • (p.1, p.2)) ⊗ₜ[ℂ] _ + (r • (p.2, p.1)) ⊗ₜ[ℂ] _ = _
        rw [RingHom.id_apply, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul'] },
    fun g ↦ LinearMap.ext fun ⟨a, b⟩ ↦ by
      let s : ℂ := if g.toAdd = 0 then 1 else -1
      have hsq : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
      change (a, s * b) ⊗ₜ[ℂ] ((1 : ℂ), 0) + (s * b, a) ⊗ₜ[ℂ] ((0 : ℂ), 1) =
        (a, s * b) ⊗ₜ[ℂ] ((1 : ℂ), s * 0) + (b, s * a) ⊗ₜ[ℂ] ((0 : ℂ), s * 1)
      simp only [mul_zero, mul_one]; congr 1
      have hs : ((0 : ℂ), s) = s • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      rw [hs, TensorProduct.tmul_smul, TensorProduct.smul_tmul']; congr 1
      ext <;> simp [← mul_assoc, hsq]⟩
  counit_comul := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun ⟨a, b⟩ ↦ by
      change (a : ℂ) ⊗ₜ[ℂ] ((1 : ℂ), 0) + (b : ℂ) ⊗ₜ[ℂ] ((0 : ℂ), 1) = (1 : ℂ) ⊗ₜ[ℂ] (a, b)
      have ha : (a : ℂ) ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ)) = (1 : ℂ) ⊗ₜ[ℂ] (a, (0 : ℂ)) := by
        simpa using TensorProduct.smul_tmul (R := ℂ) a (1 : ℂ) ((1 : ℂ), (0 : ℂ))
      have hb : (b : ℂ) ⊗ₜ[ℂ] ((0 : ℂ), (1 : ℂ)) = (1 : ℂ) ⊗ₜ[ℂ] ((0 : ℂ), b) := by
        simpa using TensorProduct.smul_tmul (R := ℂ) b (1 : ℂ) ((0 : ℂ), (1 : ℂ))
      rw [ha, hb, ← TensorProduct.tmul_add]; congr 1; ext <;> simp
  comul_counit := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun ⟨a, b⟩ ↦ by
      change (a, b) ⊗ₜ[ℂ] (1 : ℂ) + (b, a) ⊗ₜ[ℂ] (0 : ℂ) = (a, b) ⊗ₜ[ℂ] (1 : ℂ); simp
  comul_assoc := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun ⟨a, b⟩ ↦ by
      let e₀ : ℂ × ℂ := (1, 0); let e₁ : ℂ × ℂ := (0, 1)
      simp only [Rep.hom_comp, Rep.hom_whiskerLeft, Rep.hom_whiskerRight, Rep.hom_hom_associator,
        Rep.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap,
        Representation.IntertwiningMap.toLinearMap_lTensor,
        Representation.IntertwiningMap.toLinearMap_rTensor,
        Representation.TensorProduct.toLinearMap_assoc, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.coe_mk, AddHom.coe_mk, map_add]
      change (a, b) ⊗ₜ[ℂ] (e₀ ⊗ₜ[ℂ] e₀ + e₁ ⊗ₜ[ℂ] e₁) +
          (b, a) ⊗ₜ[ℂ] (e₁ ⊗ₜ[ℂ] e₀ + e₀ ⊗ₜ[ℂ] e₁) =
        TensorProduct.assoc ℂ _ _ _ (((a, b) ⊗ₜ[ℂ] e₀ + (b, a) ⊗ₜ[ℂ] e₁) ⊗ₜ[ℂ] e₀) +
        TensorProduct.assoc ℂ _ _ _ (((b, a) ⊗ₜ[ℂ] e₀ + (a, b) ⊗ₜ[ℂ] e₁) ⊗ₜ[ℂ] e₁)
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
        TensorProduct.assoc_tmul]
      abel

/-- `zmodTwoDiagObj` is a Frobenius monoid object. -/
instance instIsFrobeniusMonObjZModTwoDiagObj : IsFrobeniusMonObj zmodTwoDiagObj where
  left_eq_right := by
    rw [FrobeniusMonObj.left_def, FrobeniusMonObj.right_def]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      TensorProduct.ext' fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ ?_
    let e₀ : ℂ × ℂ := (1, 0); let e₁ : ℂ × ℂ := (0, 1)
    have hlin : ∀ x y : ℂ × ℂ, x ⊗ₜ[ℂ] y = (x.1 * y.1) • (e₀ ⊗ₜ[ℂ] e₀) +
        (x.1 * y.2) • (e₀ ⊗ₜ[ℂ] e₁) + (x.2 * y.1) • (e₁ ⊗ₜ[ℂ] e₀) +
        (x.2 * y.2) • (e₁ ⊗ₜ[ℂ] e₁) := fun x y ↦ by
      have hx : x = x.1 • e₀ + x.2 • e₁ := by ext <;> simp [e₀, e₁]
      have hy : y = y.1 • e₀ + y.2 • e₁ := by ext <;> simp [e₀, e₁]
      conv_lhs =>
        rw [hx, hy]; simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul]
      module
    have heq : (a₁, b₁) ⊗ₜ[ℂ] (a₂, b₂) + (b₁, a₁) ⊗ₜ[ℂ] (b₂, a₂) =
        (a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂) ⊗ₜ[ℂ] e₀ +
        (a₁ * b₂ + b₁ * a₂, a₁ * a₂ + b₁ * b₂) ⊗ₜ[ℂ] e₁ := by
      rw [hlin (a₁, b₁) (a₂, b₂), hlin (b₁, a₁) (b₂, a₂),
        hlin (a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂) e₀,
        hlin (a₁ * b₂ + b₁ * a₂, a₁ * a₂ + b₁ * b₂) e₁]
      simp only [e₀, e₁]; module
    simpa [MonObj.mul, ComonObj.comul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      e₀, e₁] using heq

/-- `zmodTwoDiagObj` is a commutative monoid object. -/
instance instIsCommMonObjZModTwoDiagObj : IsCommMonObj zmodTwoDiagObj where
  mul_comm := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext' fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by ext <;> simp [MonObj.mul] <;> ring

/-- Braiding invariance of the Frobenius coevaluation of `zmodTwoDiagObj`. -/
theorem one_comul_braiding_zmodTwoDiag :
    η[zmodTwoDiagObj] ≫ Δ[zmodTwoDiagObj] ≫ (β_ zmodTwoDiagObj zmodTwoDiagObj).hom =
      η[zmodTwoDiagObj] ≫ Δ[zmodTwoDiagObj] :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun (r : ℂ) ↦ by
    have hr1 : ((1 : ℂ), (0 : ℂ)) ⊗ₜ[ℂ] (r, (0 : ℂ)) =
        (r, (0 : ℂ)) ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ)) := by
      simpa using (TensorProduct.smul_tmul (R := ℂ) r ((1 : ℂ), (0 : ℂ))
        ((1 : ℂ), (0 : ℂ))).symm
    have hr2 : ((0 : ℂ), (1 : ℂ)) ⊗ₜ[ℂ] ((0 : ℂ), r) =
        ((0 : ℂ), r) ⊗ₜ[ℂ] ((0 : ℂ), (1 : ℂ)) := by
      simpa using (TensorProduct.smul_tmul (R := ℂ) r ((0 : ℂ), (1 : ℂ))
        ((0 : ℂ), (1 : ℂ))).symm
    simpa [MonObj.one, ComonObj.comul] using congrArg₂ (· + ·) hr1 hr2

/-- Cocommutativity of `zmodTwoDiagObj`, deduced via `isCommComonObj_of_braided_commFrobenius`. -/
instance instIsCommComonObjZModTwoDiagObj : IsCommComonObj zmodTwoDiagObj :=
  isCommComonObj_of_braided_commFrobenius zmodTwoDiagObj one_comul_braiding_zmodTwoDiag

private abbrev zmodTwoSummand (i : ZMod 2) : Rep.{0} ℂ C2 := Rep.of (zmodTwoSignRep i)

private def zmodTwoEndEquivOfRep (ρ : Representation ℂ C2 ℂ) : End (Rep.of ρ) ≃ₐ[ℂ] ℂ where
  toFun f := f.asHom.hom (1 : ℂ)
  invFun r := algebraMap ℂ (End (Rep.of ρ)) r
  left_inv f := End.ext <| Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun r ↦ by
      change (f.asHom.hom 1) * r = f.asHom.hom r
      simpa [mul_comm] using (map_smul f.asHom.hom.toLinearMap r (1 : ℂ)).symm
  right_inv r := by change r • (1 : ℂ) = r; simp
  map_mul' f g := by
    change f.asHom.hom (g.asHom.hom 1) = f.asHom.hom 1 * g.asHom.hom 1
    simpa [mul_comm] using map_smul f.asHom.hom.toLinearMap (g.asHom.hom 1) (1 : ℂ)
  map_add' _ _ := rfl
  commutes' r := by change r • (1 : ℂ) = r; simp

/-- Canonical scalar identification
`End (𝟙_ (Rep.{0} ℂ (Multiplicative (ZMod 2)))) ≃ₐ[ℂ] ℂ`. -/
noncomputable def diagonalZModTwoUnitEquiv :
    End (𝟙_ (Rep.{0} ℂ (Multiplicative (ZMod 2)))) ≃ₐ[ℂ] ℂ :=
  zmodTwoEndEquivOfRep (Representation.trivial ℂ C2 ℂ)

private lemma semion_unit_eq : ModularFusionRing.semion.unit = 0 := rfl

private lemma semion_fusion_eq (a b c : ZMod 2) :
    ModularFusionRing.semion.fusion a b c = if a + b = c then 1 else 0 := rfl

private lemma trivial_unit_eq : ModularFusionRing.trivial.unit = () := rfl

private lemma trivial_fusion_eq (a b c : Unit) :
    ModularFusionRing.trivial.fusion a b c = 1 := rfl

private def zmodTwoDiagι (i : ZMod 2) : zmodTwoSummand i ⟶ zmodTwoDiagObj :=
  Rep.ofHom ⟨if i = 0 then LinearMap.inl ℂ ℂ ℂ else LinearMap.inr ℂ ℂ ℂ,
    fun h ↦ LinearMap.ext fun r ↦ by
      rcases zmodTwo_cases i with rfl | rfl
      · ext <;> simp [zmodTwoDiagRep, zmodTwoSignRep, zmodTwoSignChar]
      · ext <;> simp [zmodTwoDiagRep, zmodTwoSignRep, zmodTwoSignChar]
        split_ifs <;> simp⟩

private def zmodTwoDiagπ (i : ZMod 2) : zmodTwoDiagObj ⟶ zmodTwoSummand i :=
  Rep.ofHom ⟨if i = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ,
    fun h ↦ LinearMap.ext fun ⟨a, b⟩ ↦ by
      rcases zmodTwo_cases i with rfl | rfl
      · simp [zmodTwoDiagRep, zmodTwoSignRep, zmodTwoSignChar]
      · simp [zmodTwoDiagRep, zmodTwoSignRep, zmodTwoSignChar]
        split_ifs <;> simp⟩

private lemma zmodTwoDiag_ι_π_self (i : ZMod 2) :
    zmodTwoDiagι i ≫ zmodTwoDiagπ i = 𝟙 (zmodTwoSummand i) :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun r ↦ by
    rcases zmodTwo_cases i with rfl | rfl <;> simp [zmodTwoDiagι, zmodTwoDiagπ]

private lemma zmodTwoDiag_ι_π_ne (i j : ZMod 2) (hne : i ≠ j) :
    zmodTwoDiagι i ≫ zmodTwoDiagπ j = 0 :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun r ↦ by
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl <;>
      first | exact absurd rfl hne | simp [zmodTwoDiagι, zmodTwoDiagπ]

private lemma zmodTwoDiag_total :
    ∑ i : ZMod 2, zmodTwoDiagπ i ≫ zmodTwoDiagι i = 𝟙 zmodTwoDiagObj := by
  have hsum : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hsum, Finset.sum_pair (by decide)]
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ⟨_, _⟩ ↦ ?_
  ext <;> simp [Rep.add_hom, zmodTwoDiagι, zmodTwoDiagπ]

private lemma zmodTwoDiag_hom_zero (i j : ZMod 2) (hne : i ≠ j) :
    Subsingleton (zmodTwoSummand i ⟶ zmodTwoSummand j) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hzero : ∀ f : zmodTwoSummand i ⟶ zmodTwoSummand j, f = 0 := fun f ↦
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun r ↦ by
      have hi := Rep.hom_comm_apply f (Multiplicative.ofAdd (1 : ZMod 2)) r
      change f.hom (zmodTwoSignChar i (Multiplicative.ofAdd 1) • r) =
        zmodTwoSignChar j (Multiplicative.ofAdd 1) • f.hom r at hi
      rw [map_smul] at hi
      rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
      · exact absurd rfl hne
      · have hi' : (f.hom r : ℂ) = -(f.hom r : ℂ) := by
          simpa [zmodTwoSignChar, h10] using hi
        have h2 : (2 : ℂ) * (f.hom r : ℂ) = 0 := by
          rw [two_mul]; nth_rw 1 [hi']; exact neg_add_cancel _
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      · have hi' : -(f.hom r : ℂ) = (f.hom r : ℂ) := by
          simpa [zmodTwoSignChar, h10] using hi
        have h2 : (2 : ℂ) * (f.hom r : ℂ) = 0 := by
          rw [two_mul]; nth_rw 1 [← hi']; exact neg_add_cancel (f.hom r : ℂ)
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      · exact absurd rfl hne
  exact ⟨fun f₁ f₂ ↦ by rw [hzero f₁, hzero f₂]⟩

private noncomputable def zmodTwoDiagUnitIso : zmodTwoSummand 0 ≅ 𝟙_ (Rep.{0} ℂ C2) :=
  Rep.mkIso
    { toLinearEquiv := LinearEquiv.refl ℂ ℂ
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ by
        simp [zmodTwoSignRep, zmodTwoSignChar] }

private lemma zmodTwoDiag_ι_one (k : ZMod 2) :
    (zmodTwoDiagι k).hom (1 : ℂ) = if k = 0 then ((1 : ℂ), (0 : ℂ)) else ((0 : ℂ), (1 : ℂ)) := by
  rcases zmodTwo_cases k with rfl | rfl <;> rfl

private lemma zmodTwoDiag_π_apply (k : ZMod 2) (p : zmodTwoDiagObj) :
    (zmodTwoDiagπ k).hom p = if k = 0 then p.1 else p.2 := by
  rcases zmodTwo_cases k with rfl | rfl <;> rfl

private lemma zmodTwoDiag_proj_apply (i : ZMod 2) (p : zmodTwoDiagObj) :
    (zmodTwoDiagπ i ≫ zmodTwoDiagι i).hom p =
      if i = 0 then (p.1, (0 : ℂ)) else ((0 : ℂ), p.2) := by
  rcases zmodTwo_cases i with rfl | rfl <;> rfl

private lemma zmodTwoDiag_comul_apply (p : zmodTwoDiagObj) :
    (Δ[zmodTwoDiagObj].hom) p =
      p ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ)) + (p.2, p.1) ⊗ₜ[ℂ] ((0 : ℂ), (1 : ℂ)) := rfl

private lemma zmodTwoDiag_mul_tmul (p q : zmodTwoDiagObj) :
    (μ[zmodTwoDiagObj].hom) (p ⊗ₜ[ℂ] q) = (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1) := rfl

private lemma zmodTwoDiag_mul_comul_coeff (i j k : ZMod 2) :
    zmodTwoEndEquivOfRep (zmodTwoSignRep k)
        (End.of (zmodTwoDiagι k ≫ Δ[zmodTwoDiagObj] ≫
          ((zmodTwoDiagπ i ≫ zmodTwoDiagι i) ⊗ₘ (zmodTwoDiagπ j ≫ zmodTwoDiagι j)) ≫
          μ[zmodTwoDiagObj] ≫ zmodTwoDiagπ k)) =
      (1 : ℂ)⁻¹ * (ModularFusionRing.semion.fusion i j k : ℂ) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [semion_fusion_eq]
  change (zmodTwoDiagπ k).hom
      ((μ[zmodTwoDiagObj].hom)
        (((zmodTwoDiagπ i ≫ zmodTwoDiagι i) ⊗ₘ (zmodTwoDiagπ j ≫ zmodTwoDiagι j)).hom
          ((Δ[zmodTwoDiagObj].hom) ((zmodTwoDiagι k).hom (1 : ℂ))))) =
    (1 : ℂ)⁻¹ * ((if i + j = k then (1 : ℕ) else 0 : ℕ) : ℂ)
  rw [Rep.hom_tensorHom]
  change (zmodTwoDiagπ k).hom
      ((μ[zmodTwoDiagObj].hom)
        (TensorProduct.map
          ((zmodTwoDiagπ i ≫ zmodTwoDiagι i).hom.toLinearMap)
          ((zmodTwoDiagπ j ≫ zmodTwoDiagι j).hom.toLinearMap)
          ((Δ[zmodTwoDiagObj].hom) ((zmodTwoDiagι k).hom (1 : ℂ))))) =
    (1 : ℂ)⁻¹ * ((if i + j = k then (1 : ℕ) else 0 : ℕ) : ℂ)
  rw [zmodTwoDiag_ι_one, zmodTwoDiag_comul_apply, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul]
  change (zmodTwoDiagπ k).hom
      ((μ[zmodTwoDiagObj].hom)
        (((zmodTwoDiagπ i ≫ zmodTwoDiagι i).hom _ ⊗ₜ[ℂ]
            (zmodTwoDiagπ j ≫ zmodTwoDiagι j).hom _) +
          ((zmodTwoDiagπ i ≫ zmodTwoDiagι i).hom _ ⊗ₜ[ℂ]
            (zmodTwoDiagπ j ≫ zmodTwoDiagι j).hom _))) = _
  rw [map_add, zmodTwoDiag_mul_tmul, zmodTwoDiag_mul_tmul, map_add,
    zmodTwoDiag_π_apply, zmodTwoDiag_π_apply,
    zmodTwoDiag_proj_apply i, zmodTwoDiag_proj_apply i,
    zmodTwoDiag_proj_apply j, zmodTwoDiag_proj_apply j]
  rcases zmodTwo_cases k with rfl | rfl <;> rcases zmodTwo_cases i with rfl | rfl <;>
    rcases zmodTwo_cases j with rfl | rfl <;>
    simp only [↓reduceIte, h10, h01, h11, zero_add, add_zero, Nat.cast_one, Nat.cast_zero] <;>
    norm_num

/-- Explicit `DiagonalFrobeniusObj ModularFusionRing.semion` witness in
`Rep.{0} ℂ (Multiplicative (ZMod 2))` with `scale = 1`. -/
noncomputable def diagonalFrobeniusZModTwoObj :
    DiagonalFrobeniusObj ModularFusionRing.semion (Rep.{0} ℂ (Multiplicative (ZMod 2))) where
  obj := zmodTwoDiagObj
  summand := zmodTwoSummand
  ι := zmodTwoDiagι
  π := zmodTwoDiagπ
  ι_π_self := zmodTwoDiag_ι_π_self
  ι_π_ne := zmodTwoDiag_ι_π_ne
  total := zmodTwoDiag_total
  eSummand := fun i ↦ zmodTwoEndEquivOfRep (zmodTwoSignRep i)
  hom_zero := zmodTwoDiag_hom_zero
  unitIso := zmodTwoDiagUnitIso
  scale := 1
  scale_ne_zero := one_ne_zero
  one_eq := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦
    Prod.ext rfl (by simp [MonObj.one, zmodTwoDiagι, zmodTwoDiagUnitIso, semion_unit_eq])
  counit_eq := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ⟨_, _⟩ ↦ by
    simp [ComonObj.counit, zmodTwoDiagπ, zmodTwoDiagUnitIso, semion_unit_eq]
  mul_comul_coeff := zmodTwoDiag_mul_comul_coeff

/-- Exact Frobenius trace match on the concrete rank-$2$ semion diagonal witness. -/
theorem convTrace_diagonalZModTwo_eq_verlindeTrace
    (f : FrobConvEnd diagonalFrobeniusZModTwoObj.obj) :
    convTrace diagonalZModTwoUnitEquiv f =
      ModularFusionRing.verlindeTrace ModularFusionRing.semion
        (diagonalFrobeniusConvEquiv diagonalFrobeniusZModTwoObj f) :=
  convTrace_diagonalFrobeniusConvEquiv_of_one diagonalFrobeniusZModTwoObj (by rfl)
    diagonalZModTwoUnitEquiv f

/-- On `zmodTwoDiagObj`, `convTrace diagonalZModTwoUnitEquiv` is a symmetric Frobenius
functional. -/
theorem isSymmetricFrobeniusFunctional_convTrace_diagonalZModTwo :
    (convTrace (B := diagonalFrobeniusZModTwoObj.obj)
      diagonalZModTwoUnitEquiv).IsSymmetricFrobeniusFunctional :=
  isSymmetricFrobeniusFunctional_convTrace_of_diagonal diagonalFrobeniusZModTwoObj
    diagonalZModTwoUnitEquiv

/-- Nontriviality witness: `FrobConvEnd diagonalFrobeniusZModTwoObj.obj` is nontrivial. -/
theorem nontrivial_frobConvEnd_diagonalZModTwo :
    Nontrivial (FrobConvEnd diagonalFrobeniusZModTwoObj.obj) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg
    (fun f ↦ (diagonalFrobeniusConvEquiv diagonalFrobeniusZModTwoObj f).coeff 0) h
  simp only [map_one, map_zero, ModularFusionRing.VerlindeAlgebra.one_coeff,
    ModularFusionRing.VerlindeAlgebra.zero_coeff, semion_unit_eq, ↓reduceIte] at h1
  exact one_ne_zero h1

/-! #### Scaled Unit-Iso Transport and Additional Concrete Witnesses -/

section UnitIsoTransport

@[instance_reducible]
private noncomputable def unitIsoMonObj {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {B : D} (u : B ≅ 𝟙_ D) : MonObj B where
  one := u.inv
  mul := (u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv
  one_mul := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, u.inv_hom_id,
      Category.id_comp, id_tensorHom, leftUnitor_naturality_assoc, u.hom_inv_id, Category.comp_id]
  mul_one := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, u.inv_hom_id,
      Category.id_comp, tensorHom_id, unitors_equal, rightUnitor_naturality_assoc, u.hom_inv_id,
      Category.comp_id]
  mul_assoc := by
    have huL : u.inv ▷ B ≫ (u.hom ⊗ₘ u.hom) = 𝟙_ D ◁ u.hom := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, u.inv_hom_id, Category.id_comp, id_tensorHom]
    have huR : B ◁ u.inv ≫ (u.hom ⊗ₘ u.hom) = u.hom ▷ 𝟙_ D := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, u.inv_hom_id, Category.id_comp, tensorHom_id]
    have hL : (((u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv) ▷ B) ≫
          (u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv =
        ((u.hom ⊗ₘ u.hom) ⊗ₘ u.hom) ≫
          ((λ_ (𝟙_ D)).hom ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom) ≫ u.inv := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [← Category.assoc (u.inv ▷ B), huL, ← Category.assoc ((λ_ (𝟙_ D)).hom ▷ B),
        ← whisker_exchange (f := (λ_ (𝟙_ D)).hom) (g := u.hom), Category.assoc,
        ← Category.assoc ((u.hom ⊗ₘ u.hom) ▷ B), ← tensorHom_def (u.hom ⊗ₘ u.hom) u.hom]
    have hR : (α_ B B B).hom ≫ (B ◁ ((u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv)) ≫
          (u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv =
        ((u.hom ⊗ₘ u.hom) ⊗ₘ u.hom) ≫
          ((α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom ≫ 𝟙_ D ◁ (λ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom) ≫
          u.inv := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← Category.assoc (B ◁ u.inv), huR, ← Category.assoc (B ◁ (λ_ (𝟙_ D)).hom),
        whisker_exchange (f := u.hom) (g := (λ_ (𝟙_ D)).hom), Category.assoc,
        ← Category.assoc (B ◁ (u.hom ⊗ₘ u.hom)), ← tensorHom_def' u.hom (u.hom ⊗ₘ u.hom),
        ← Category.assoc (α_ B B B).hom, ← associator_naturality, Category.assoc]
    rw [hL, hR]
    congr 2
    monoidal

@[instance_reducible]
private noncomputable def unitIsoComonObj {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [MonoidalPreadditive D] [Linear ℂ D] [MonoidalLinear ℂ D]
    {B : D} (u : B ≅ 𝟙_ D) (c : ℂ) (hc : c ≠ 0) : ComonObj B where
  counit := c • u.hom
  comul := c⁻¹ • (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv))
  counit_comul := by
    simp only [Linear.smul_comp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
      smul_smul, mul_inv_cancel₀ hc, one_smul, Category.assoc]
    have h1 : (u.inv ⊗ₘ u.inv) ≫ u.hom ▷ B = 𝟙_ D ◁ u.inv := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, u.inv_hom_id, Category.comp_id, id_tensorHom]
    rw [h1, ← leftUnitor_inv_naturality, u.hom_inv_id_assoc]
  comul_counit := by
    simp only [Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      smul_smul, mul_inv_cancel₀ hc, one_smul, Category.assoc]
    have h1 : (u.inv ⊗ₘ u.inv) ≫ B ◁ u.hom = u.inv ▷ 𝟙_ D := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, u.inv_hom_id, Category.comp_id, tensorHom_id]
    have hu : (λ_ (𝟙_ D)).inv = (ρ_ (𝟙_ D)).inv := by monoidal
    rw [h1, hu, ← rightUnitor_inv_naturality, u.hom_inv_id_assoc]
  comul_assoc := by
    simp only [Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.comp_smul, smul_smul]
    congr 1
    have huL : (u.inv ⊗ₘ u.inv) ≫ B ◁ u.hom = u.inv ▷ 𝟙_ D := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, u.inv_hom_id, Category.comp_id, tensorHom_id]
    have huR : (u.inv ⊗ₘ u.inv) ≫ u.hom ▷ B = 𝟙_ D ◁ u.inv := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, u.inv_hom_id, Category.comp_id, id_tensorHom]
    have hL : (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv)) ≫
          B ◁ (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv)) =
        u.hom ≫ ((λ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ (λ_ (𝟙_ D)).inv) ≫
          (u.inv ⊗ₘ (u.inv ⊗ₘ u.inv)) := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← Category.assoc (u.inv ⊗ₘ u.inv), huL, ← Category.assoc (u.inv ▷ 𝟙_ D),
        ← whisker_exchange (f := u.inv) (g := (λ_ (𝟙_ D)).inv), Category.assoc,
        ← tensorHom_def u.inv (u.inv ⊗ₘ u.inv)]
    have hR : (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv)) ≫
          (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv)) ▷ B ≫ (α_ B B B).hom =
        u.hom ≫ ((λ_ (𝟙_ D)).inv ≫ (λ_ (𝟙_ D)).inv ▷ 𝟙_ D ≫ (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom) ≫
          (u.inv ⊗ₘ (u.inv ⊗ₘ u.inv)) := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [← Category.assoc (u.inv ⊗ₘ u.inv), huR, ← Category.assoc (𝟙_ D ◁ u.inv),
        whisker_exchange (f := (λ_ (𝟙_ D)).inv) (g := u.inv), Category.assoc,
        ← Category.assoc ((𝟙_ D ⊗ 𝟙_ D) ◁ u.inv),
        ← tensorHom_def' (u.inv ⊗ₘ u.inv) u.inv, associator_naturality]
    rw [hL, hR]
    congr 2
    monoidal

private lemma unitIsoIsFrobeniusMonObj {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [MonoidalPreadditive D] [Linear ℂ D] [MonoidalLinear ℂ D]
    {B : D} (u : B ≅ 𝟙_ D) (c : ℂ) (hc : c ≠ 0) :
    let _ := unitIsoMonObj u
    let _ := unitIsoComonObj u c hc
    IsFrobeniusMonObj B := by
  let _ := unitIsoMonObj u
  let _ := unitIsoComonObj u c hc
  refine ⟨?_⟩
  rw [FrobeniusMonObj.left_def, FrobeniusMonObj.right_def]
  have huL : (u.inv ⊗ₘ u.inv) ≫ u.hom ▷ B = 𝟙_ D ◁ u.inv := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, u.inv_hom_id, Category.comp_id, id_tensorHom]
  have huR : B ◁ u.inv ≫ (u.hom ⊗ₘ u.hom) = u.hom ▷ 𝟙_ D := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, u.inv_hom_id, Category.id_comp, tensorHom_id]
  have huL' : (u.inv ⊗ₘ u.inv) ≫ B ◁ u.hom = u.inv ▷ 𝟙_ D := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, u.inv_hom_id, Category.comp_id, tensorHom_id]
  have huR' : u.inv ▷ B ≫ (u.hom ⊗ₘ u.hom) = 𝟙_ D ◁ u.hom := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, u.inv_hom_id, Category.id_comp, id_tensorHom]
  have hconj :
      (u.inv ⊗ₘ u.inv) ≫ (Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B]) ≫ (u.hom ⊗ₘ u.hom) =
        (u.inv ⊗ₘ u.inv) ≫ (B ◁ Δ[B] ≫ (α_ B B B).inv ≫ μ[B] ▷ B) ≫ (u.hom ⊗ₘ u.hom) := by
    change (u.inv ⊗ₘ u.inv) ≫
        ((c⁻¹ • (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv))) ▷ B ≫ (α_ B B B).hom ≫
          B ◁ ((u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv)) ≫ (u.hom ⊗ₘ u.hom) =
      (u.inv ⊗ₘ u.inv) ≫
        (B ◁ (c⁻¹ • (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv))) ≫ (α_ B B B).inv ≫
          ((u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv) ▷ B) ≫ (u.hom ⊗ₘ u.hom)
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
    congr 1
    have hA : (u.inv ⊗ₘ u.inv) ≫
          ((u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv)) ▷ B ≫ (α_ B B B).hom ≫
            B ◁ ((u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv)) ≫ (u.hom ⊗ₘ u.hom) =
        (λ_ (𝟙_ D)).inv ▷ 𝟙_ D ≫ (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom ≫ 𝟙_ D ◁ (λ_ (𝟙_ D)).hom := by
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← Category.assoc (u.inv ⊗ₘ u.inv), huL, ← Category.assoc (𝟙_ D ◁ u.inv),
        whisker_exchange (f := (λ_ (𝟙_ D)).inv) (g := u.inv), Category.assoc,
        ← Category.assoc ((𝟙_ D ⊗ 𝟙_ D) ◁ u.inv),
        ← tensorHom_def' (u.inv ⊗ₘ u.inv) u.inv]
      have hmidR : B ◁ (u.hom ⊗ₘ u.hom) ≫ B ◁ (λ_ (𝟙_ D)).hom ≫ B ◁ u.inv ≫
            (u.hom ⊗ₘ u.hom) =
          (u.hom ⊗ₘ (u.hom ⊗ₘ u.hom)) ≫ 𝟙_ D ◁ (λ_ (𝟙_ D)).hom := by
        rw [huR, whisker_exchange (f := u.hom) (g := (λ_ (𝟙_ D)).hom),
          ← Category.assoc (B ◁ (u.hom ⊗ₘ u.hom)),
          ← tensorHom_def' u.hom (u.hom ⊗ₘ u.hom)]
      rw [hmidR, ← Category.assoc (α_ B B B).hom, ← associator_naturality]
      simp only [Category.assoc]
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, u.inv_hom_id]
      simp only [tensorHom_id, id_whiskerRight, Category.id_comp]
    have hB : (u.inv ⊗ₘ u.inv) ≫
          (B ◁ (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv)) ≫ (α_ B B B).inv ≫
            ((u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv) ▷ B) ≫ (u.hom ⊗ₘ u.hom) =
        𝟙_ D ◁ (λ_ (𝟙_ D)).inv ≫ (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).inv ≫ (λ_ (𝟙_ D)).hom ▷ 𝟙_ D := by
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← Category.assoc (u.inv ⊗ₘ u.inv), huL', ← Category.assoc (u.inv ▷ 𝟙_ D),
        ← whisker_exchange (f := u.inv) (g := (λ_ (𝟙_ D)).inv), Category.assoc,
        ← Category.assoc (u.inv ▷ (𝟙_ D ⊗ 𝟙_ D)),
        ← tensorHom_def u.inv (u.inv ⊗ₘ u.inv)]
      have hmidR : (u.hom ⊗ₘ u.hom) ▷ B ≫ (λ_ (𝟙_ D)).hom ▷ B ≫ u.inv ▷ B ≫
            (u.hom ⊗ₘ u.hom) =
          ((u.hom ⊗ₘ u.hom) ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ▷ 𝟙_ D := by
        rw [huR', ← whisker_exchange (f := (λ_ (𝟙_ D)).hom) (g := u.hom),
          ← Category.assoc ((u.hom ⊗ₘ u.hom) ▷ B),
          ← tensorHom_def (u.hom ⊗ₘ u.hom) u.hom]
      rw [hmidR, ← Category.assoc (α_ B B B).inv, ← associator_inv_naturality]
      simp only [Category.assoc]
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, u.inv_hom_id]
      simp only [id_tensorHom, whiskerLeft_id, Category.id_comp]
    rw [hA, hB]
    monoidal
  calc Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B]
      = (u.hom ⊗ₘ u.hom) ≫
          ((u.inv ⊗ₘ u.inv) ≫ (Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B]) ≫ (u.hom ⊗ₘ u.hom)) ≫
          (u.inv ⊗ₘ u.inv) := by
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
          u.hom_inv_id, tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    _ = (u.hom ⊗ₘ u.hom) ≫
          ((u.inv ⊗ₘ u.inv) ≫ (B ◁ Δ[B] ≫ (α_ B B B).inv ≫ μ[B] ▷ B) ≫ (u.hom ⊗ₘ u.hom)) ≫
          (u.inv ⊗ₘ u.inv) := by rw [hconj]
    _ = B ◁ Δ[B] ≫ (α_ B B B).inv ≫ μ[B] ▷ B := by
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
          u.hom_inv_id, tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]

private lemma unitIsoIsCommMonObj {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] {B : D} (u : B ≅ 𝟙_ D) :
    let _ := unitIsoMonObj u
    IsCommMonObj B := by
  let _ := unitIsoMonObj u
  refine ⟨?_⟩
  change (β_ B B).hom ≫ (u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv =
    (u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv
  have hb : (β_ (𝟙_ D) (𝟙_ D)).hom = 𝟙 (𝟙_ D ⊗ 𝟙_ D) := by
    rw [braiding_tensorUnit_left]; monoidal
  rw [← Category.assoc, ← braiding_naturality, Category.assoc, hb, Category.id_comp]

private lemma unitIsoIsCommComonObj {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [MonoidalPreadditive D] [Linear ℂ D] [MonoidalLinear ℂ D]
    [BraidedCategory D] {B : D} (u : B ≅ 𝟙_ D) (c : ℂ) (hc : c ≠ 0) :
    let _ := unitIsoComonObj u c hc
    IsCommComonObj B := by
  let _ := unitIsoComonObj u c hc
  refine ⟨?_⟩
  change (c⁻¹ • (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv))) ≫ (β_ B B).hom =
    c⁻¹ • (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv))
  rw [Linear.smul_comp]; congr 1
  simp only [Category.assoc]
  have hb : (β_ (𝟙_ D) (𝟙_ D)).hom = 𝟙 (𝟙_ D ⊗ 𝟙_ D) := by
    rw [braiding_tensorUnit_left]; monoidal
  rw [braiding_naturality, hb, Category.id_comp]

private lemma unitIso_comul_mul {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [MonoidalPreadditive D] [Linear ℂ D] [MonoidalLinear ℂ D]
    {B : D} (u : B ≅ 𝟙_ D) (c : ℂ) (hc : c ≠ 0) :
    let _ := unitIsoMonObj u
    let _ := unitIsoComonObj u c hc
    Δ[B] ≫ μ[B] = c⁻¹ • 𝟙 B := by
  let _ := unitIsoMonObj u
  let _ := unitIsoComonObj u c hc
  change (c⁻¹ • (u.hom ≫ (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv))) ≫
      ((u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv) = c⁻¹ • 𝟙 B
  rw [Linear.smul_comp]; congr 1
  rw [Category.assoc, Category.assoc, ← Category.assoc (u.inv ⊗ₘ u.inv),
    tensorHom_comp_tensorHom, u.inv_hom_id, tensorHom_id, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc, u.hom_inv_id]

end UnitIsoTransport

/-- Trivial rank-$1$ representation on `Unit → ℂ` underlying the scale-`2` witness
`zmodTwoUnitDoubleObj`. -/
@[expose]
def zmodTwoUnitDoubleRep : Representation ℂ (Multiplicative (ZMod 2)) (Unit → ℂ) :=
  Representation.trivial ℂ (Multiplicative (ZMod 2)) (Unit → ℂ)

/-- Rank-$1$ trivial-representation Frobenius object in `Rep.{0} ℂ (Multiplicative (ZMod 2))`
with non-unit counit scale `scale = 2`. -/
abbrev zmodTwoUnitDoubleObj : Rep.{0} ℂ (Multiplicative (ZMod 2)) :=
  Rep.of zmodTwoUnitDoubleRep

/-- Internal monoid structure on `zmodTwoUnitDoubleObj`. -/
noncomputable instance instMonObjZModTwoUnitDoubleObj : MonObj zmodTwoUnitDoubleObj where
  one := Rep.ofHom
    ⟨{ toFun := fun r _ ↦ r
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl },
     fun _ ↦ rfl⟩
  mul := Rep.ofHom
    ⟨TensorProduct.lift
      { toFun := fun p : Unit → ℂ ↦
          { toFun := fun q : Unit → ℂ ↦ fun _ ↦ p () * q ()
            map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..
            map_smul' := fun r q ↦ funext fun _ ↦ by
              change p () * (r * q ()) = r * (p () * q ())
              ring }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ add_mul ..
        map_smul' := fun r p ↦ LinearMap.ext fun q ↦ funext fun _ ↦ by
          change (r * p ()) * q () = r * (p () * q ())
          ring },
     fun _ ↦ TensorProduct.ext' fun _ _ ↦ rfl⟩
  one_mul := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext' fun r p ↦ funext fun _ ↦ by simp
  mul_one := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext' fun p r ↦ funext fun _ ↦ by simp; ring
  mul_assoc := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext_threefold fun p q s ↦ funext fun _ ↦ by simp; ring

/-- Internal comonoid structure on `zmodTwoUnitDoubleObj` with counit scale `2`. -/
noncomputable instance instComonObjZModTwoUnitDoubleObj : ComonObj zmodTwoUnitDoubleObj where
  counit := Rep.ofHom
    ⟨{ toFun := fun p : Unit → ℂ ↦ 2 * p ()
       map_add' := fun _ _ ↦ mul_add ..
       map_smul' := fun r p ↦ by
         change 2 * (r * p ()) = r * (2 * p ())
         ring },
     fun _ ↦ rfl⟩
  comul := Rep.ofHom
    ⟨{ toFun := fun p : Unit → ℂ ↦
         (fun _ : Unit ↦ 2⁻¹ * p ()) ⊗ₜ[ℂ] (fun _ : Unit ↦ (1 : ℂ))
       map_add' := fun p q ↦ by
         have ha : (fun _ : Unit ↦ 2⁻¹ * (p () + q ())) =
             (fun _ : Unit ↦ 2⁻¹ * p ()) + (fun _ : Unit ↦ 2⁻¹ * q ()) :=
           funext fun _ ↦ mul_add ..
         change (fun _ : Unit ↦ 2⁻¹ * (p () + q ())) ⊗ₜ[ℂ] _ = _
         rw [ha, TensorProduct.add_tmul]
       map_smul' := fun r p ↦ by
         have hs : (fun _ : Unit ↦ 2⁻¹ * (r * p ())) =
             r • (fun _ : Unit ↦ 2⁻¹ * p ()) :=
           funext fun _ ↦ by change 2⁻¹ * (r * p ()) = r * (2⁻¹ * p ()); ring
         change (fun _ : Unit ↦ 2⁻¹ * (r * p ())) ⊗ₜ[ℂ] _ = r • _
         rw [hs, TensorProduct.smul_tmul'] },
     fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  counit_comul := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun p ↦ by
      simp only [Rep.hom_comp, Rep.hom_whiskerRight, Rep.hom_inv_leftUnitor, Rep.hom_ofHom,
        Representation.IntertwiningMap.comp_toLinearMap,
        Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      change (2 * (2⁻¹ * p ())) ⊗ₜ[ℂ] (fun _ : Unit ↦ (1 : ℂ)) = (1 : ℂ) ⊗ₜ[ℂ] p
      have hp : p = p () • (fun _ : Unit ↦ (1 : ℂ)) := funext fun _ ↦ by simp
      rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
      conv_lhs => rw [show p () = p () • (1 : ℂ) by simp]
      rw [TensorProduct.smul_tmul]
      conv_rhs => rw [hp]
  comul_counit := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun p ↦ by
      simp only [Rep.hom_comp, Rep.hom_whiskerLeft, Rep.hom_inv_rightUnitor, Rep.hom_ofHom,
        Representation.IntertwiningMap.comp_toLinearMap,
        Representation.IntertwiningMap.toLinearMap_lTensor, LinearMap.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      change (fun _ : Unit ↦ 2⁻¹ * p ()) ⊗ₜ[ℂ] ((2 : ℂ) • (1 : ℂ)) = p ⊗ₜ[ℂ] (1 : ℂ)
      rw [← TensorProduct.smul_tmul]
      congr 1; funext _
      change 2 * (2⁻¹ * p ()) = p ()
      rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  comul_assoc := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun p ↦ by
      simp only [Rep.hom_comp, Rep.hom_whiskerLeft, Rep.hom_whiskerRight, Rep.hom_hom_associator,
        Rep.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap,
        Representation.IntertwiningMap.toLinearMap_lTensor,
        Representation.IntertwiningMap.toLinearMap_rTensor,
        Representation.TensorProduct.toLinearMap_assoc, LinearMap.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      change (fun _ : Unit ↦ 2⁻¹ * p ()) ⊗ₜ[ℂ]
          ((fun _ : Unit ↦ (2⁻¹ : ℂ) * 1) ⊗ₜ[ℂ] (fun _ : Unit ↦ (1 : ℂ))) =
        (fun _ : Unit ↦ 2⁻¹ * (2⁻¹ * p ())) ⊗ₜ[ℂ]
          ((fun _ : Unit ↦ (1 : ℂ)) ⊗ₜ[ℂ] (fun _ : Unit ↦ (1 : ℂ)))
      have hl : (fun _ : Unit ↦ 2⁻¹ * p ()) = (2⁻¹ * p ()) • (fun _ : Unit ↦ (1 : ℂ)) :=
        funext fun _ ↦ by simp
      have hr : (fun _ : Unit ↦ (2⁻¹ : ℂ) * 1) = (2⁻¹ : ℂ) • (fun _ : Unit ↦ (1 : ℂ)) :=
        funext fun _ ↦ by simp
      have hrl : (fun _ : Unit ↦ 2⁻¹ * (2⁻¹ * p ())) =
          (2⁻¹ * (2⁻¹ * p ())) • (fun _ : Unit ↦ (1 : ℂ)) :=
        funext fun _ ↦ by simp
      simp only [hl, hr, hrl, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

/-- `zmodTwoUnitDoubleObj` is a Frobenius monoid object. -/
instance instIsFrobeniusMonObjZModTwoUnitDoubleObj : IsFrobeniusMonObj zmodTwoUnitDoubleObj where
  left_eq_right := by
    rw [FrobeniusMonObj.left_def, FrobeniusMonObj.right_def]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      TensorProduct.ext' fun p q ↦ ?_
    simp only [Rep.hom_comp, Rep.hom_whiskerLeft, Rep.hom_whiskerRight, Rep.hom_hom_associator,
      Rep.hom_inv_associator, Rep.hom_ofHom, MonObj.mul, ComonObj.comul,
      Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_lTensor,
      Representation.IntertwiningMap.toLinearMap_rTensor,
      Representation.TensorProduct.toLinearMap_assoc,
      Representation.TensorProduct.assoc_symm_toLinearMap, LinearMap.comp_apply]
    change (fun _ : Unit ↦ 2⁻¹ * p ()) ⊗ₜ[ℂ] (fun _ : Unit ↦ (1 : ℂ) * q ()) =
      (fun _ : Unit ↦ p () * (2⁻¹ * q ())) ⊗ₜ[ℂ] (fun _ : Unit ↦ (1 : ℂ))
    have hl : (fun _ : Unit ↦ 2⁻¹ * p ()) = (2⁻¹ * p ()) • (fun _ : Unit ↦ (1 : ℂ)) :=
      funext fun _ ↦ by simp
    have hq : (fun _ : Unit ↦ (1 : ℂ) * q ()) = q () • (fun _ : Unit ↦ (1 : ℂ)) :=
      funext fun _ ↦ by simp
    have hp : (fun _ : Unit ↦ p () * (2⁻¹ * q ())) =
        (p () * (2⁻¹ * q ())) • (fun _ : Unit ↦ (1 : ℂ)) := funext fun _ ↦ by simp
    simp only [hl, hq, hp, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    congr 1; ring

/-- `zmodTwoUnitDoubleObj` is a commutative monoid object. -/
instance instIsCommMonObjZModTwoUnitDoubleObj : IsCommMonObj zmodTwoUnitDoubleObj where
  mul_comm := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    TensorProduct.ext' fun p q ↦ funext fun _ ↦ by
      simp only [Rep.hom_comp, Rep.hom_braiding, Rep.hom_ofHom, MonObj.mul,
        Representation.IntertwiningMap.comp_toLinearMap,
        Representation.TensorProduct.toLinearMap_comm, LinearMap.comp_apply]
      change q () * p () = p () * q ()
      exact mul_comm _ _

private theorem one_comul_braiding_zmodTwoUnitDouble :
    η[zmodTwoUnitDoubleObj] ≫ Δ[zmodTwoUnitDoubleObj] ≫
        (β_ zmodTwoUnitDoubleObj zmodTwoUnitDoubleObj).hom =
      η[zmodTwoUnitDoubleObj] ≫ Δ[zmodTwoUnitDoubleObj] :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun (r : ℂ) ↦ by
    simp only [Rep.hom_comp, Rep.hom_braiding, Rep.hom_ofHom, MonObj.one, ComonObj.comul,
      Representation.IntertwiningMap.comp_toLinearMap,
      Representation.TensorProduct.toLinearMap_comm, LinearMap.comp_apply]
    change (fun _ : Unit ↦ (1 : ℂ)) ⊗ₜ[ℂ] (fun _ : Unit ↦ 2⁻¹ * r) =
      (fun _ : Unit ↦ 2⁻¹ * r) ⊗ₜ[ℂ] (fun _ : Unit ↦ (1 : ℂ))
    have h1 : (fun _ : Unit ↦ 2⁻¹ * r) = (2⁻¹ * r) • (fun _ : Unit ↦ (1 : ℂ)) :=
      funext fun _ ↦ by simp
    rw [h1, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']

/-- `zmodTwoUnitDoubleObj` is a cocommutative comonoid object. -/
instance instIsCommComonObjZModTwoUnitDoubleObj : IsCommComonObj zmodTwoUnitDoubleObj :=
  isCommComonObj_of_braided_commFrobenius zmodTwoUnitDoubleObj
    one_comul_braiding_zmodTwoUnitDouble

private noncomputable def zmodTwoUnitDoubleIso :
    zmodTwoUnitDoubleObj ≅ 𝟙_ (Rep.{0} ℂ C2) :=
  Rep.mkIso
    { toLinearEquiv := LinearEquiv.funUnique Unit ℂ ℂ
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }

private noncomputable def zmodTwoUnitDoubleEndEquiv :
    End zmodTwoUnitDoubleObj ≃ₐ[ℂ] ℂ where
  toFun f := f.asHom.hom (fun _ ↦ 1) ()
  invFun r := algebraMap ℂ (End zmodTwoUnitDoubleObj) r
  left_inv f := End.ext <| Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun p ↦ funext fun _ ↦ by
      have hp : p = p () • (fun _ : Unit ↦ (1 : ℂ)) := funext fun _ ↦ by simp
      change (f.asHom.hom (fun _ ↦ 1) ()) * p () = f.asHom.hom p ()
      conv_rhs => rw [hp, map_smul]
      change (f.asHom.hom (fun _ ↦ 1) ()) * p () = p () * f.asHom.hom (fun _ ↦ 1) ()
      ring
  right_inv r := by
    change (r • (fun _ : Unit ↦ (1 : ℂ))) () = r
    simp
  map_mul' f g := by
    have hg : g.asHom.hom (fun _ ↦ (1 : ℂ)) =
        (g.asHom.hom (fun _ ↦ 1) ()) • (fun _ : Unit ↦ (1 : ℂ)) :=
      funext fun _ ↦ by simp
    change f.asHom.hom (g.asHom.hom (fun _ ↦ 1)) () =
      f.asHom.hom (fun _ ↦ 1) () * g.asHom.hom (fun _ ↦ 1) ()
    conv_lhs => rw [hg, map_smul]
    change (g.asHom.hom (fun _ ↦ 1) ()) * f.asHom.hom (fun _ ↦ 1) () = _
    ring
  map_add' _ _ := rfl
  commutes' r := by
    change (r • (fun _ : Unit ↦ (1 : ℂ))) () = r
    simp

/-- Explicit `DiagonalFrobeniusObj ModularFusionRing.trivial` witness in
`Rep.{0} ℂ (Multiplicative (ZMod 2))` with non-unit counit scale `scale = 2`. -/
noncomputable def diagonalFrobeniusZModTwoUnitDoubleObj :
    DiagonalFrobeniusObj ModularFusionRing.trivial (Rep.{0} ℂ (Multiplicative (ZMod 2))) where
  obj := zmodTwoUnitDoubleObj
  summand := fun _ ↦ zmodTwoUnitDoubleObj
  ι := fun _ ↦ 𝟙 zmodTwoUnitDoubleObj
  π := fun _ ↦ 𝟙 zmodTwoUnitDoubleObj
  ι_π_self := fun _ ↦ Category.id_comp _
  ι_π_ne := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  total := by simp
  eSummand := fun _ ↦ zmodTwoUnitDoubleEndEquiv
  hom_zero := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  unitIso := zmodTwoUnitDoubleIso
  scale := 2
  scale_ne_zero := two_ne_zero
  one_eq := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  counit_eq := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by
    simp [ComonObj.counit, Rep.smul_hom, zmodTwoUnitDoubleIso]
  mul_comul_coeff := fun i j k ↦ by
    rw [trivial_fusion_eq]
    simp only [Category.id_comp, Category.comp_id, tensorHom_id, id_whiskerRight]
    have hcm : Δ[zmodTwoUnitDoubleObj] ≫ μ[zmodTwoUnitDoubleObj] =
        (2 : ℂ)⁻¹ • 𝟙 zmodTwoUnitDoubleObj :=
      Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun p ↦ funext fun x ↦ by
        cases x
        simp only [Rep.hom_comp, Rep.smul_hom, Rep.hom_id, MonObj.mul, ComonObj.comul,
          Rep.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply]
        change 2⁻¹ * p () * 1 = 2⁻¹ * p ()
        exact mul_one _
    rw [hcm]
    change zmodTwoUnitDoubleEndEquiv (End.of ((2 : ℂ)⁻¹ • 𝟙 zmodTwoUnitDoubleObj)) =
      (2 : ℂ)⁻¹ * ((1 : ℕ) : ℂ)
    rw [End.of_smul, End.of_id, map_smul, map_one, smul_eq_mul, mul_one, Nat.cast_one, mul_one]

/-- Scaled Frobenius trace match (`convTrace = 4 * verlindeTrace`) on
`diagonalFrobeniusZModTwoUnitDoubleObj`. -/
theorem convTrace_zmodTwoUnitDoubleObj
    (f : FrobConvEnd diagonalFrobeniusZModTwoUnitDoubleObj.obj) :
    convTrace diagonalZModTwoUnitEquiv f =
      4 * ModularFusionRing.verlindeTrace ModularFusionRing.trivial
        (diagonalFrobeniusConvEquiv diagonalFrobeniusZModTwoUnitDoubleObj f) := by
  have h := convTrace_diagonalFrobeniusConvEquiv diagonalFrobeniusZModTwoUnitDoubleObj
    diagonalZModTwoUnitEquiv f
  have hscale : diagonalFrobeniusZModTwoUnitDoubleObj.scale = 2 := by rfl
  rw [hscale] at h
  simpa [show (2 : ℂ) * 2 = 4 by norm_num] using h

/-- On `zmodTwoUnitDoubleObj`, `convTrace diagonalZModTwoUnitEquiv` is a symmetric Frobenius
functional. -/
theorem isSymmetricFrobeniusFunctional_convTrace_zmodTwoUnitDoubleObj :
    (convTrace (B := diagonalFrobeniusZModTwoUnitDoubleObj.obj)
      diagonalZModTwoUnitEquiv).IsSymmetricFrobeniusFunctional :=
  isSymmetricFrobeniusFunctional_convTrace_of_diagonal diagonalFrobeniusZModTwoUnitDoubleObj
    diagonalZModTwoUnitEquiv

/-- Nontriviality witness: `FrobConvEnd diagonalFrobeniusZModTwoUnitDoubleObj.obj` is nontrivial.
-/
theorem nontrivial_frobConvEnd_zmodTwoUnitDoubleObj :
    Nontrivial (FrobConvEnd diagonalFrobeniusZModTwoUnitDoubleObj.obj) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg
    (fun f ↦ (diagonalFrobeniusConvEquiv diagonalFrobeniusZModTwoUnitDoubleObj f).coeff ()) h
  simp only [map_one, map_zero, ModularFusionRing.VerlindeAlgebra.one_coeff,
    ModularFusionRing.VerlindeAlgebra.zero_coeff, trivial_unit_eq, ↓reduceIte] at h1
  exact one_ne_zero h1

/-- Concrete non-vacuity witness for `deligneDiagonalSumObj` and `deligneDiagonalFrobeniusObj`
in `DeligneTensorProd ℂ C (BraidedRev C)` for arbitrary nonzero scale `c ≠ 0` under standard Lean
axioms. -/
theorem exists_deligneDiagonalFrobenius_trivial (c : ℂ) (hc : c ≠ 0) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
      (_ : TauCeti.IsFiniteSemisimpleCategory C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : RigidCategory C) (_ : TauCeti.PivotalCategory C) (_ : TauCeti.SphericalCategory C)
      (_ : TauCeti.BalancedCategory C) (_ : TauCeti.RibbonCategory C)
      (_ : Simple (𝟙_ C)) (_ : FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C))
      (e : Unit ≃ TauCeti.SimpleClasses C)
      (_ : IsModularRealization ModularFusionRing.trivial C e)
      (d : DiagonalFrobeniusObj ModularFusionRing.trivial (DeligneTensorProd ℂ C (BraidedRev C))),
      d.obj = deligneDiagonalSumObj e ∧ d.scale = c ∧
        Nontrivial (FrobConvEnd d.obj) := by
  obtain ⟨C, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, hM⟩ :=
    existsModularRealization_trivial
  let eRev := e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)
  let summand : Unit → DeligneTensorProd ℂ C (BraidedRev C) := fun i ↦ deligneGen e eRev (i, i)
  let huniv : (Finset.univ : Finset Unit) = {()} := rfl
  let u0 : deligneDiagonalSumObj e ≅ summand () :=
    { hom := biproduct.π summand ()
      inv := biproduct.ι summand ()
      hom_inv_id := by
        calc biproduct.π summand () ≫ biproduct.ι summand ()
            = ∑ i ∈ ({()} : Finset Unit),
                biproduct.π summand i ≫ biproduct.ι summand i := by simp
          _ = ∑ i : Unit, biproduct.π summand i ≫ biproduct.ι summand i := by
              rw [← huniv]
          _ = 𝟙 (⨁ summand) := biproduct.total
      inv_hom_id := biproduct.ι_π_self summand () }
  let uUnit : summand () ≅ 𝟙_ (DeligneTensorProd ℂ C (BraidedRev C)) :=
    deligneUnitIso (M₂ := ModularFusionRing.trivial.rev) hM hM.braidedRev
  let u : deligneDiagonalSumObj e ≅ 𝟙_ (DeligneTensorProd ℂ C (BraidedRev C)) := u0 ≪≫ uUnit
  let _ : MonObj (deligneDiagonalSumObj e) := unitIsoMonObj u
  let _ : ComonObj (deligneDiagonalSumObj e) := unitIsoComonObj u c hc
  let _ : IsFrobeniusMonObj (deligneDiagonalSumObj e) := unitIsoIsFrobeniusMonObj u c hc
  let _ : IsCommMonObj (deligneDiagonalSumObj e) := unitIsoIsCommMonObj u
  let _ : IsCommComonObj (deligneDiagonalSumObj e) := unitIsoIsCommComonObj u c hc
  have hη : η[deligneDiagonalSumObj e] =
      (deligneUnitIso (M₂ := ModularFusionRing.trivial.rev) hM hM.braidedRev).inv ≫
        biproduct.ι summand ModularFusionRing.trivial.unit := by
    rw [trivial_unit_eq]; rfl
  have hε : ε[deligneDiagonalSumObj e] =
      c • (biproduct.π summand ModularFusionRing.trivial.unit ≫
        (deligneUnitIso (M₂ := ModularFusionRing.trivial.rev) hM hM.braidedRev).hom) := by
    rw [trivial_unit_eq]; rfl
  have hmul : ∀ i j k : Unit,
      biproduct.ι summand k ≫ Δ[deligneDiagonalSumObj e] ≫
          ((biproduct.π summand i ≫ biproduct.ι summand i) ⊗ₘ
            (biproduct.π summand j ≫ biproduct.ι summand j)) ≫
          μ[deligneDiagonalSumObj e] ≫ biproduct.π summand k =
        (c⁻¹ * (ModularFusionRing.trivial.fusion i j k : ℂ)) • 𝟙 (summand k) := by
    intro i j k
    cases i; cases j; cases k
    rw [trivial_fusion_eq, Nat.cast_one, mul_one]
    have hcm : Δ[deligneDiagonalSumObj e] ≫ μ[deligneDiagonalSumObj e] =
        c⁻¹ • 𝟙 (deligneDiagonalSumObj e) := unitIso_comul_mul u c hc
    change u0.inv ≫ Δ[deligneDiagonalSumObj e] ≫
        ((u0.hom ≫ u0.inv) ⊗ₘ (u0.hom ≫ u0.inv)) ≫
        μ[deligneDiagonalSumObj e] ≫ u0.hom = c⁻¹ • 𝟙 (summand ())
    rw [u0.hom_inv_id, tensorHom_id, id_whiskerRight, Category.id_comp,
      ← Category.assoc (Δ[deligneDiagonalSumObj e]) (μ[deligneDiagonalSumObj e]) u0.hom,
      hcm, Linear.smul_comp, Linear.comp_smul, Category.id_comp, u0.inv_hom_id]
  let d := deligneDiagonalFrobeniusObj e hM c hc hη hε hmul
  have hnontriv : Nontrivial (FrobConvEnd d.obj) := by
    refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
    have h1 := congrArg (fun f ↦ (diagonalFrobeniusConvEquiv d f).coeff ()) h
    simp only [map_one, map_zero, ModularFusionRing.VerlindeAlgebra.one_coeff,
      ModularFusionRing.VerlindeAlgebra.zero_coeff, trivial_unit_eq, ↓reduceIte] at h1
    exact one_ne_zero h1
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, e, hM, d,
    deligneDiagonalFrobeniusObj_obj e hM c hc hη hε hmul,
    deligneDiagonalFrobeniusObj_scale e hM c hc hη hε hmul, hnontriv⟩

end ConcreteWitnesses

end CategoryTheory
