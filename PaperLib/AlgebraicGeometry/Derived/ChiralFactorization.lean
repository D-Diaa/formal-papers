module

public import PaperLib.AlgebraicGeometry.Derived.RanFactorization

/-!
# Vertex Algebra Dictionary, Canonical Unit Chiral Algebra `ω_X`, and Factorization `D`-Algebras

Building on `PaperLib.AlgebraicGeometry.Derived.RanFactorization`, this module establishes:
1. **Translation-equivariant chiral–vertex algebra dictionary on `𝔸¹_k`**:
   `TranslationEquivariantUnitalChiralAlgebra` and `translationEquivariantEquivVertexAlgebra`.
2. **Commutative chiral–differential algebra equivalence and canonical unit `ω_X`**:
   `CommLeftDAlgebra`, `unitCommLeftDAlgebra`, `commutativeChiralEquivDCommAlg`,
   `canonicalBundleUnitChiralAlgebra`, and `canonicalBundle_unitChiralAlgebra`.
3. **Canonical unit factorization `D`-algebra `{O_{X^I}}`, initiality, and Ran chiral homology**:
   `unitFactorizationDAlgebra`, `unitFactorizationDAlgebra_initial`, `chiralHomology`, and
   `exists_nontrivial_diagonalSupported_ker_away`.

## Main declarations
- `AlgebraicGeometry.FactorizationAlgebra.TranslationEquivariantUnitalChiralAlgebra`,
  `AlgebraicGeometry.FactorizationAlgebra.translationEquivariantEquivVertexAlgebra`
- `AlgebraicGeometry.FactorizationAlgebra.CommLeftDAlgebra`,
  `AlgebraicGeometry.FactorizationAlgebra.commutativeChiralEquivDCommAlg`,
  `AlgebraicGeometry.canonicalBundleUnitChiralAlgebra`,
  `AlgebraicGeometry.ChiralAlgebra.canonicalBundle_unitChiralAlgebra`
- `AlgebraicGeometry.FactorizationAlgebra.unitFactorizationDAlgebra`,
  `AlgebraicGeometry.FactorizationAlgebra.unitFactorizationDAlgebra_initial`,
  `AlgebraicGeometry.FactorizationAlgebra.chiralHomology`,
  `AlgebraicGeometry.FactorizationAlgebra.exists_nontrivial_diagonalSupported_ker_away`
-/

@[expose] public section

universe u v

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open scoped VertexOperator
open PaperLib.AlgebraicGeometry

namespace AlgebraicGeometry

namespace FactorizationAlgebra

/-! ### 1. Translation-Equivariant Chiral–Vertex Algebra Dictionary on `𝔸¹_k` -/

/-- A `𝔾_a`-translation-equivariant unital chiral algebra fiber on `𝔸¹_k` modeled on `V`. -/
@[ext] structure TranslationEquivariantUnitalChiralAlgebra (k : Type u) [Field k]
    [CharZero k] (V : Type v) [AddCommGroup V] [Module k V] where
  /-- Fiberwise chiral bracket mode map `a ↦ ∑_{n ∈ ℤ} a_{(n)} z^{-n-1}`. -/
  field : V →ₗ[k] VertexOperator k V
  /-- Vacuum / chiral unit state `|0⟩ = unit(dt)|_0 ∈ V`. -/
  vacuum : V
  /-- Infinitesimal `𝔾_a`-translation generator `T = ∇_{∂_t}` on `V`. -/
  translation : Module.End k V
  /-- Horizontality of the chiral unit `T|0⟩ = 0`. -/
  translation_vacuum : translation vacuum = 0
  /-- Chiral unit residue law `|0⟩_{(n)} = δ_{n, -1} id_V`. -/
  ncoeff_field_vacuum : ∀ n : ℤ, (field vacuum)[[n]] = if n = -1 then 1 else 0
  /-- State-derivative compatibility `Y(T a, z) = ∂_z Y(a, z)`. -/
  field_translation : ∀ a : V, field (translation a) = VertexOperator.derivative (field a)
  /-- Translation covariance `[T, a_{(n)}] = -n a_{(n-1)}`. -/
  lie_translation_ncoeff : ∀ (a : V) (n : ℤ),
    ⁅translation, (field a)[[n]]⁆ = (VertexOperator.derivative (field a))[[n]]
  /-- Chiral antisymmetry `a_{(n)} b = ∑_{j ≥ 0} (-1)^{n+j+1} (j!)⁻¹ T^j (b_{(n+j)} a)`. -/
  chiral_antisymm : ∀ (a b : V) (n : ℤ),
    ((field a)[[n]]) b =
      ∑ᶠ j : ℕ, ((n + j + 1).negOnePow : ℤ) • algebraMap ℚ k (j.factorial : ℚ)⁻¹ •
        ((translation ^ j) (((field b)[[n + j]]) a))
  /-- Three-point chiral Jacobi identity on `(𝔸¹_k)^3`. -/
  chiral_jacobi : ∀ (a b c : V) (m n q : ℤ),
    ∑ᶠ i : ℕ, Ring.choose m i • (((field (((field a)[[q + i]]) b))[[m + n - i]]) c) =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • ((field a)[[m + q - i]]) (((field b)[[n + i]]) c))
      - ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
          ((field b)[[n + q - i]]) (((field a)[[m + i]]) c)

/-- **Translation-Equivariant Chiral–Vertex Algebra Dictionary on `𝔸¹_k`**. -/
noncomputable def translationEquivariantEquivVertexAlgebra (k : Type u) [Field k] [CharZero k]
    (V : Type v) [AddCommGroup V] [Module k V] :
    TranslationEquivariantUnitalChiralAlgebra k V ≃ TauCeti.FormalVertexAxioms k V where
  toFun A :=
    { field := A.field, vacuum := A.vacuum, translation := A.translation
      translation_vacuum := A.translation_vacuum, ncoeff_field_vacuum := A.ncoeff_field_vacuum
      ncoeff_field_apply_vacuum_of_nonneg := fun a n hn ↦ by
        rw [A.chiral_antisymm a A.vacuum n]
        exact finsum_eq_zero_of_forall_eq_zero fun j ↦ by
          have hne : n + (j : ℤ) ≠ -1 := by omega
          simp [A.ncoeff_field_vacuum (n + j), hne]
      ncoeff_neg_one_field_apply_vacuum := fun a ↦ by
        rw [A.chiral_antisymm a A.vacuum (-1), finsum_eq_single _ 0]
        · simp [A.ncoeff_field_vacuum (-1)]
        · intro j hj
          have hne : (-1 : ℤ) + (j : ℤ) ≠ -1 := by omega
          simp [A.ncoeff_field_vacuum (-1 + j), hne]
      field_translation := A.field_translation
      lie_translation_ncoeff := A.lie_translation_ncoeff
      exists_isLocalOfOrder := fun a b ↦ by
        obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
        refine ⟨N, VertexOperator.isLocalOfOrder_iff.mpr fun m n ↦ LinearMap.ext fun c ↦ ?_⟩
        have hjac := A.chiral_jacobi a b c m n (N : ℤ)
        have hlhs : (∑ᶠ i : ℕ, Ring.choose m i •
            (((A.field (((A.field a)[[(N : ℤ) + i]]) b))[[m + n - i]]) c)) = 0 :=
          finsum_eq_zero_of_forall_eq_zero fun i ↦ by
            rw [hN _ (by omega), map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]
        rw [hlhs] at hjac
        have hs1 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (N : ℤ) i •
            ((A.field a)[[m + (N : ℤ) - i]]) (((A.field b)[[n + i]]) c)) =
            ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i • Ring.choose (N : ℤ) i •
              ((A.field a)[[m + (N : ℤ) - i]]) (((A.field b)[[n + i]]) c) :=
          finsum_eq_sum_of_support_subset _ fun i hi ↦ by
            rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge
            exact hi (by dsimp only; rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hge,
              Nat.cast_zero, zero_smul, smul_zero])
        have hs2 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (N : ℤ) i • (((N : ℤ).negOnePow : ℤ)) •
            ((A.field b)[[n + (N : ℤ) - i]]) (((A.field a)[[m + i]]) c)) =
            ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i • Ring.choose (N : ℤ) i •
              (((N : ℤ).negOnePow : ℤ)) •
                ((A.field b)[[n + (N : ℤ) - i]]) (((A.field a)[[m + i]]) c) :=
          finsum_eq_sum_of_support_subset _ fun i hi ↦ by
            rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge
            exact hi (by dsimp only; rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hge,
              Nat.cast_zero, zero_smul, smul_zero])
        rw [hs1, hs2] at hjac
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
          mul_apply_eq_comp, LinearMap.zero_apply, smul_sub, Finset.sum_sub_distrib]
        rw [hjac]
        congr 1
        · rw [← Finset.Nat.sum_antidiagonal_swap]
          simp only [Prod.fst_swap, Prod.snd_swap]
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
            N.choose j • (-1 : ℤ) ^ i • ((A.field a)[[m + j]]) (((A.field b)[[n + i]]) c))]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.choose_symm hiN, Ring.choose_natCast, natCast_zsmul, smul_comm ((-1 : ℤ) ^ i),
            show m + (N : ℤ) - i = m + ↑(N - i) by omega]
        · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
            N.choose i • (-1 : ℤ) ^ j • ((A.field b)[[n + j]]) (((A.field a)[[m + i]]) c))]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : (-1 : ℤ) ^ i * (-1 : ℤ) ^ N = (-1 : ℤ) ^ (N - i) := by
            conv_lhs => rw [show N = N - i + i by omega, pow_add]
            rw [mul_comm ((-1 : ℤ) ^ (N - i)), ← mul_assoc, ← pow_add, ← two_mul,
              (even_two_mul i).neg_one_pow, one_mul]
          rw [← natCast_zsmul (G := V), Ring.choose_natCast, Int.coe_negOnePow_natCast,
            show n + (N : ℤ) - i = n + ↑(N - i) by omega,
            smul_comm ((-1 : ℤ) ^ i) (N.choose i : ℤ),
            smul_smul ((-1 : ℤ) ^ i) ((-1 : ℤ) ^ N), hpow] }
  invFun B :=
    { field := B.field, vacuum := B.vacuum, translation := B.translation
      translation_vacuum := B.translation_vacuum, ncoeff_field_vacuum := B.ncoeff_field_vacuum
      field_translation := B.field_translation, lie_translation_ncoeff := B.lie_translation_ncoeff
      chiral_antisymm := B.ncoeff_apply_eq_finsum_translation_pow
      chiral_jacobi := B.borcherds_identity }
  left_inv A := by ext : 1 <;> rfl
  right_inv B := by ext1; rfl

/-! ### 2. Commutative `D`-Algebras and the Canonical Unit Chiral Algebra `ω_X` -/

/-- Formal vertex algebra induced by a unital chiral algebra `A` on an étale chart `C`. -/
noncomputable def chartFormalVertexAxioms {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (A : ChiralAlgebra.UnitalChiralAlgebra X) (C : X.EtaleCoordChart) :
    TauCeti.FormalVertexAxioms k (((ChiralAlgebra.sideChangeToLeft X).obj A.carrier).sections C) :=
  translationEquivariantEquivVertexAlgebra k _
    { field := A.bracketField C
      vacuum := A.unit.app C (1 : C.Ring)
      translation := ((ChiralAlgebra.sideChangeToLeft X).obj A.carrier).coordAction C
      translation_vacuum := by
        have hcomm :=
          ((ChiralAlgebra.sideChangeToLeft X).map A.unit).comm_coordAction C (1 : C.Ring)
        have h1 : ((ChiralAlgebra.sideChangeToLeft X).obj
            (ChiralAlgebra.canonicalRightDModule X)).coordAction C (1 : C.Ring) = 0 := by
          change -(-C.derivation 1) = 0; rw [neg_neg, Derivation.map_one_eq_zero]
        exact (hcomm.symm.trans
          (congrArg (((ChiralAlgebra.sideChangeToLeft X).map A.unit).app C) h1)).trans
          (map_zero (((ChiralAlgebra.sideChangeToLeft X).map A.unit).app C))
      ncoeff_field_vacuum := A.isUnit C
      field_translation := A.field_coordAction C
      lie_translation_ncoeff := A.lie_coordAction_ncoeff C
      chiral_antisymm := A.chiral_antisymm C
      chiral_jacobi := A.chiral_jacobi C }
@[simp] lemma chartFormalVertexAxioms_field {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (A : ChiralAlgebra.UnitalChiralAlgebra X) (C : X.EtaleCoordChart) :
    (chartFormalVertexAxioms A C).field = A.bracketField C := rfl
@[simp] lemma chartFormalVertexAxioms_translation {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (A : ChiralAlgebra.UnitalChiralAlgebra X) (C : X.EtaleCoordChart) :
    (chartFormalVertexAxioms A C).translation =
      ((ChiralAlgebra.sideChangeToLeft X).obj A.carrier).coordAction C := rfl
/-- Category of commutative unital differential `O_X`-algebras in `(Mod_l(D_X), ⊗_{O_X})`. -/
structure CommLeftDAlgebra {k : Type u} [Field k] [CharZero k] (X : SmoothCurve k) where
  /-- Underlying quasi-coherent left `D_X`-module. -/
  carrier : ChiralAlgebra.LeftDModule X
  /-- Commutative `C.Ring`-bilinear multiplication on `carrier.sections C`. -/
  mulMap : ∀ C : X.EtaleCoordChart,
    carrier.sections C →ₗ[C.Ring] carrier.sections C →ₗ[C.Ring] carrier.sections C
  /-- Unit morphism `O_X ⟶ carrier` in `LeftDModule X`. -/
  unit : ChiralAlgebra.unitLeftDModule X ⟶ carrier
  /-- Commutativity of `mulMap`. -/
  mul_comm : ∀ C x y, mulMap C x y = mulMap C y x
  /-- Associativity of `mulMap`. -/
  mul_assoc : ∀ C x y z, mulMap C (mulMap C x y) z = mulMap C x (mulMap C y z)
  /-- Left unit law `1 * x = x`. -/
  one_mul : ∀ C x, mulMap C (unit.app C (1 : C.Ring)) x = x
  /-- Derivation Leibniz law `∇(x * y) = (∇ x) * y + x * (∇ y)`. -/
  coordAction_mul : ∀ C x y,
    carrier.coordAction C (mulMap C x y) =
      mulMap C (carrier.coordAction C x) y + mulMap C x (carrier.coordAction C y)
  /-- Compatibility of `mulMap` with chart refinements. -/
  res_mul : ∀ {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2) x y,
    carrier.res h (mulMap C2 x y) = mulMap C1 (carrier.res h x) (carrier.res h y)
/-- Morphism of commutative left `D_X`-algebras on `X`. -/
@[ext] structure CommLeftDAlgebra.Hom {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (R1 R2 : CommLeftDAlgebra X) where
  /-- Underlying morphism in `LeftDModule X`. -/
  hom : R1.carrier ⟶ R2.carrier
  /-- Preservation of multiplication. -/
  map_mul : ∀ C x y, hom.app C (R1.mulMap C x y) = R2.mulMap C (hom.app C x) (hom.app C y)
  /-- Preservation of the unit `O_X ⟶ R_i`. -/
  unit_comp : R1.unit ≫ hom = R2.unit
instance instCategoryCommLeftDAlgebra {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) : Category (CommLeftDAlgebra X) where
  Hom R1 R2 := CommLeftDAlgebra.Hom R1 R2
  id R := { hom := 𝟙 R.carrier, map_mul := fun _ _ _ ↦ rfl, unit_comp := Category.comp_id R.unit }
  comp f g :=
    { hom := f.hom ≫ g.hom
      map_mul := fun C x y ↦ by
        simp only [ChiralAlgebra.LeftDModule.comp_app, LinearMap.comp_apply, f.map_mul, g.map_mul]
      unit_comp := by rw [← Category.assoc, f.unit_comp, g.unit_comp] }
@[ext] lemma CommLeftDAlgebra.hom_ext {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} {R1 R2 : CommLeftDAlgebra X} {f g : R1 ⟶ R2}
    (h : CommLeftDAlgebra.Hom.hom (R1 := R1) (R2 := R2) f =
      CommLeftDAlgebra.Hom.hom (R1 := R1) (R2 := R2) g) : f = g :=
  CommLeftDAlgebra.Hom.ext h
/-- Canonical unit commutative left `D_X`-algebra `O_X`. -/
noncomputable def unitCommLeftDAlgebra {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) : CommLeftDAlgebra X where
  carrier := ChiralAlgebra.unitLeftDModule X
  mulMap C := LinearMap.mul C.Ring C.Ring
  unit := 𝟙 (ChiralAlgebra.unitLeftDModule X)
  mul_comm C x y := by let x' : C.Ring := x; let y' : C.Ring := y; exact mul_comm x' y'
  mul_assoc C x y z := by
    let x' : C.Ring := x; let y' : C.Ring := y; let z' : C.Ring := z; exact mul_assoc x' y' z'
  one_mul C x := by let x' : C.Ring := x; exact one_mul x'
  coordAction_mul C x y := (ChiralAlgebra.unitLeftDModule X).coordAction_leibniz C x y
  res_mul {_ C2} h x y := by
    let x' : C2.Ring := x; let y' : C2.Ring := y; exact map_mul h.resAlgHom x' y'

/-- Divided-power jet multiplication operator `(m!)⁻¹ • mulMap((∇^m x), ·)` on `R(C)`. -/
noncomputable def commAlgExpMul {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (R : CommLeftDAlgebra X) (C : X.EtaleCoordChart) (x : R.carrier.sections C) (m : ℤ) :
    Module.End k (R.carrier.sections C) :=
  if 0 ≤ m then
    algebraMap ℚ k (m.toNat.factorial : ℚ)⁻¹ •
      (R.mulMap C ((R.carrier.coordAction C ^ m.toNat) x)).restrictScalars k
  else 0

/-- Holomorphic vertex operator `Y(x, z) = ∑_{m ≥ 0} ((∇^m x) / m!) z^m` on `R(C)`. -/
noncomputable def commAlgField {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (R : CommLeftDAlgebra X) (C : X.EtaleCoordChart) (x : R.carrier.sections C) :
    VertexOperator k (R.carrier.sections C) :=
  VertexOperator.of_coeff (commAlgExpMul R C x) fun _ ↦
    ⟨0, fun m hm ↦ not_lt.mp fun hlt ↦ hm (by simp [commAlgExpMul, hlt.not_ge])⟩

/-- Normalized `n`-th mode of `commAlgField`. -/
lemma ncoeff_commAlgField {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (R : CommLeftDAlgebra X) (C : X.EtaleCoordChart) (x : R.carrier.sections C) (n : ℤ) :
    (commAlgField R C x)[[n]] = commAlgExpMul R C x (-n - 1) :=
  VertexOperator.ncoeff_of_coeff _ _ n

/-- Horizontality `∇(1) = 0` of the unit in a `CommLeftDAlgebra`. -/
lemma commAlg_coordAction_unit_one {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (R : CommLeftDAlgebra X) (C : X.EtaleCoordChart) :
    R.carrier.coordAction C (R.unit.app C (1 : C.Ring)) = 0 := by
  have h0 : (ChiralAlgebra.unitLeftDModule X).coordAction C (1 : C.Ring) = 0 :=
    Derivation.map_one_eq_zero C.derivation
  exact (R.unit.comm_coordAction C (1 : C.Ring)).symm.trans
    ((congrArg (R.unit.app C) h0).trans (map_zero (R.unit.app C)))

/-- Iterated connection on `R.unit.app C a`. -/
lemma commAlg_coordAction_pow_unit {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (R : CommLeftDAlgebra X) (C : X.EtaleCoordChart) (a : C.Ring) (r : ℕ) :
    (R.carrier.coordAction C ^ r) (R.unit.app C a) =
      R.unit.app C (((C.derivation.toLinearMap : Module.End k C.Ring) ^ r) a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    exact (R.unit.comm_coordAction C
      (((C.derivation.toLinearMap : Module.End k C.Ring) ^ r) a)).symm

/-- Iterated connection intertwined with chart refinement restriction. -/
lemma commAlg_res_coordAction_pow {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (R : CommLeftDAlgebra X) {C1 C2 : X.EtaleCoordChart}
    (h : SmoothCurve.CoordChartRefinement C1 C2) (v : R.carrier.sections C2) (r : ℕ) :
    R.carrier.res h ((R.carrier.coordAction C2 ^ r) v) =
      (R.carrier.coordAction C1 ^ r) (R.carrier.res h v) := by
  induction r with
  | zero => rfl
  | succ r ihr =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, R.carrier.res_coordAction, ihr]

/-- State-derivative law `Y(∇ x, z) = ∂_z Y(x, z)` for `commAlgField`. -/
lemma commAlgField_coordAction {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (R : CommLeftDAlgebra X) (C : X.EtaleCoordChart) (x : R.carrier.sections C) :
    commAlgField R C (R.carrier.coordAction C x) =
      VertexOperator.derivative (commAlgField R C x) :=
  VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun z ↦ by
    rw [VertexOperator.ncoeff_derivative, ncoeff_commAlgField, ncoeff_commAlgField]
    rcases lt_or_ge n 0 with hn | hn
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
      have h1 : -(-(m : ℤ) - 1) - 1 = (m : ℤ) := by omega
      have h2 : -((-(m : ℤ) - 1) - 1) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have hneg : -(-(m : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
      dsimp only [commAlgExpMul]
      rw [h1, h2, hneg]
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, LinearMap.smul_apply,
        LinearMap.restrictScalars_apply]
      have hp : (R.carrier.coordAction C ^ m) (R.carrier.coordAction C x) =
          (R.carrier.coordAction C ^ (m + 1)) x := by rw [pow_succ, mul_apply_eq_comp]
      rw [hp, natCast_zsmul, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        ← map_natCast (algebraMap ℚ k) (m + 1), ← map_mul, Nat.factorial_succ]
      congr 2; push_cast; field_simp
    · rcases hn.eq_or_lt with rfl | hpos
      · dsimp only [commAlgExpMul]
        rw [ite_eq_right (by omega), LinearMap.zero_apply, neg_zero, zero_smul,
          LinearMap.zero_apply]
      · dsimp only [commAlgExpMul]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), smul_zero, LinearMap.zero_apply]

/-- Chartwise commutative formal vertex algebra associated to `R : CommLeftDAlgebra X`. -/
noncomputable def commAlgChartVertex {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (R : CommLeftDAlgebra X) (C : X.EtaleCoordChart) :
    TauCeti.FormalVertexAxioms k (R.carrier.sections C) where
  field :=
    { toFun := commAlgField R C
      map_add' := fun x y ↦ VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun z ↦ by
        rw [map_add, Pi.add_apply, LinearMap.add_apply, ncoeff_commAlgField, ncoeff_commAlgField,
          ncoeff_commAlgField]
        dsimp only [commAlgExpMul]
        split_ifs with h
        · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
            LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
            LinearMap.restrictScalars_apply, map_add, map_add, LinearMap.add_apply, smul_add]
        · simp
      map_smul' := fun c x ↦ VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun z ↦ by
        rw [RingHom.id_apply, map_smul, Pi.smul_apply, LinearMap.smul_apply, ncoeff_commAlgField,
          ncoeff_commAlgField]
        dsimp only [commAlgExpMul]
        split_ifs
        · have hpow_smul :
              (R.carrier.coordAction C ^ (-n - 1).toNat) (c • x) =
                c • (R.carrier.coordAction C ^ (-n - 1).toNat) x :=
            LinearMap.map_smul _ c x
          rw [LinearMap.smul_apply, LinearMap.restrictScalars_apply, hpow_smul,
            ← IsScalarTower.algebraMap_smul C.Ring c ((R.carrier.coordAction C ^ (-n - 1).toNat) x),
            LinearMap.map_smul, LinearMap.smul_apply, IsScalarTower.algebraMap_smul C.Ring c,
            LinearMap.smul_apply, LinearMap.restrictScalars_apply,
            smul_comm (algebraMap ℚ k _) c]
        · simp }
  vacuum := R.unit.app C (1 : C.Ring)
  translation := R.carrier.coordAction C
  translation_vacuum := commAlg_coordAction_unit_one R C
  ncoeff_field_vacuum n := LinearMap.ext fun z ↦ by
    change commAlgExpMul R C (R.unit.app C (1 : C.Ring)) (-n - 1) z =
      (if n = -1 then 1 else 0 : Module.End _ _) z
    dsimp only [commAlgExpMul]
    by_cases hn : n = -1
    · subst hn; simp [R.one_mul C z, one_apply_eq_self]
    · simp only [hn, ↓reduceIte, LinearMap.zero_apply]
      split_ifs with h0
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (-n - 1).toNat ≠ 0)
        rw [hj, pow_succ, mul_apply_eq_comp, commAlg_coordAction_unit_one, map_zero, map_zero,
          LinearMap.restrictScalars_zero, smul_zero, LinearMap.zero_apply]
      · rfl
  ncoeff_field_apply_vacuum_of_nonneg x n hn := by
    change commAlgExpMul R C x (-n - 1) (R.unit.app C (1 : C.Ring)) = 0
    dsimp only [commAlgExpMul]
    rw [ite_eq_right (by omega), LinearMap.zero_apply]
  ncoeff_neg_one_field_apply_vacuum x := by
    change commAlgExpMul R C x (-(-1 : ℤ) - 1) (R.unit.app C (1 : C.Ring)) = x
    simp only [commAlgExpMul, show (-(-1 : ℤ) - 1) = 0 by omega, le_refl, ↓reduceIte,
      Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero,
      one_apply_eq_self, one_smul, LinearMap.restrictScalars_apply]
    exact (R.mul_comm C x _).trans (R.one_mul C x)
  field_translation := commAlgField_coordAction R C
  lie_translation_ncoeff x n := LinearMap.ext fun z ↦ by
    change (⁅R.carrier.coordAction C, (commAlgField R C x)[[n]]⁆) z =
      ((VertexOperator.derivative (commAlgField R C x))[[n]]) z
    rw [← commAlgField_coordAction, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, ncoeff_commAlgField, ncoeff_commAlgField]
    dsimp only [commAlgExpMul]
    split_ifs
    · have hcomm_pow :
          R.carrier.coordAction C ((R.carrier.coordAction C ^ (-n - 1).toNat) x) =
            (R.carrier.coordAction C ^ (-n - 1).toNat) (R.carrier.coordAction C x) := by
        rw [← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp]
      simp only [LinearMap.smul_apply, LinearMap.restrictScalars_apply, map_smul,
        R.coordAction_mul]
      rw [smul_add, add_sub_cancel_right, hcomm_pow]
    · simp
  exists_isLocalOfOrder x y := ⟨0, VertexOperator.isLocalOfOrder_iff.mpr fun m n ↦
    LinearMap.ext fun z ↦ by
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        Nat.choose_self, pow_zero, one_smul, Nat.cast_zero, add_zero, LinearMap.sub_apply,
        mul_apply_eq_comp, LinearMap.zero_apply, sub_eq_zero]
      change commAlgExpMul R C x (-m - 1) (commAlgExpMul R C y (-n - 1) z) =
        commAlgExpMul R C y (-n - 1) (commAlgExpMul R C x (-m - 1) z)
      dsimp only [commAlgExpMul]
      split_ifs <;> simp only [LinearMap.smul_apply, LinearMap.restrictScalars_apply,
        LinearMap.zero_apply, map_zero, smul_zero, map_smul]
      rw [smul_comm, ← R.mul_assoc, R.mul_comm C ((R.carrier.coordAction C ^ _) x), R.mul_assoc]⟩

/-- Binomial identity `(-1)^i * choose(-1, i) = 1` in `ℤ`. -/
lemma neg_one_pow_mul_choose_neg_one (i : ℕ) :
    (-1 : ℤ) ^ i * Ring.choose (-1 : ℤ) i = 1 := by
  rw [Ring.choose_neg (1 : ℤ) i, show (1 : ℤ) + (i : ℤ) - 1 = (i : ℤ) by omega,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Units.smul_def, zsmul_eq_mul, mul_one,
    Int.coe_negOnePow_natCast]
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one] at ih ⊢
    linear_combination ih

/-- Right `O_X`-linearity of `commAlgExpMul`. -/
lemma commAlgExpMul_smul_right {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (R : CommLeftDAlgebra X) (C : X.EtaleCoordChart) (a : C.Ring)
    (v w : R.carrier.sections C) (n : ℤ) :
    commAlgExpMul R C v (-n - 1) (a • w) = a • commAlgExpMul R C v (-n - 1) w := by
  dsimp only [commAlgExpMul]
  split_ifs
  · let q : k := algebraMap ℚ k ((-n - 1).toNat.factorial : ℚ)⁻¹
    let y : R.carrier.sections C :=
      (R.mulMap C ((R.carrier.coordAction C ^ (-n - 1).toNat) v)) w
    rw [LinearMap.smul_apply, LinearMap.restrictScalars_apply, LinearMap.map_smul,
      LinearMap.smul_apply, LinearMap.restrictScalars_apply]
    change q • (a • y) = a • (q • y)
    rw [← IsScalarTower.algebraMap_smul C.Ring q (a • y),
      ← IsScalarTower.algebraMap_smul C.Ring q y, smul_smul, mul_comm, ← smul_smul]
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]

/-- Left Taylor sesquilinearity of `commAlgChartVertex`. -/
lemma commAlgChartVertex_ncoeff_smul_left {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (R : CommLeftDAlgebra X) (C : X.EtaleCoordChart) (a : C.Ring)
    (v w : R.carrier.sections C) (n : ℤ) :
    (((commAlgChartVertex R C).field (a • v))[[n]]) w =
      ∑ᶠ j : ℕ, ChiralAlgebra.chartDividedDeriv C a j •
        ((((commAlgChartVertex R C).field v)[[n + j]]) w) := by
  let V_C := commAlgChartVertex R C
  let oneU : (ChiralAlgebra.unitLeftDModule X).sections C := (1 : C.Ring)
  have hua : R.unit.app C (a • oneU) = a • R.unit.app C oneU := R.unit.app C |>.map_smul a oneU
  have ha1 : (a • oneU : C.Ring) = a := mul_one a
  have hav : a • v = ((V_C.field (R.unit.app C (a • oneU)))[[-1]]) v := by
    change a • v = commAlgExpMul R C (R.unit.app C (a • oneU)) (-(-1 : ℤ) - 1) v
    rw [show (-(-1 : ℤ) - 1) = 0 by omega]
    dsimp only [commAlgExpMul]
    rw [ite_eq_left (le_refl 0)]
    simp only [Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero,
      one_apply_eq_self, one_smul, LinearMap.restrictScalars_apply]
    rw [hua, LinearMap.map_smul, LinearMap.smul_apply, R.one_mul]
  change (((V_C.field (a • v))[[n]]) w) =
    ∑ᶠ j : ℕ, ChiralAlgebra.chartDividedDeriv C a j • (((V_C.field v)[[n + j]]) w)
  rw [hav, V_C.borcherds_iterate (R.unit.app C (a • oneU)) v w (-1) n]
  have hzero : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (-1 : ℤ) i •
      (((-1 : ℤ).negOnePow : ℤ)) •
        ((V_C.field v)[[n + (-1 : ℤ) - i]])
          (((V_C.field (R.unit.app C (a • oneU)))[[(i : ℤ)]]) w)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun i ↦ by
      have hi0 : ((V_C.field (R.unit.app C (a • oneU)))[[(i : ℤ)]]) w = 0 := by
        change commAlgExpMul R C (R.unit.app C (a • oneU)) (-(i : ℤ) - 1) w = 0
        dsimp only [commAlgExpMul]
        rw [ite_eq_right (by omega), LinearMap.zero_apply]
      rw [hi0, map_zero, smul_zero, smul_zero, smul_zero]
  rw [hzero, sub_zero]
  refine finsum_congr fun j ↦ ?_
  rw [smul_smul, neg_one_pow_mul_choose_neg_one j, one_smul]
  change commAlgExpMul R C (R.unit.app C (a • oneU)) (-(-1 - (j : ℤ)) - 1)
    (((V_C.field v)[[n + j]]) w) = _
  rw [show -(-1 - (j : ℤ)) - 1 = (j : ℤ) by omega]
  dsimp only [commAlgExpMul]
  rw [ite_eq_left (Nat.cast_nonneg j)]
  simp only [Int.toNat_natCast, LinearMap.smul_apply, LinearMap.restrictScalars_apply]
  have hpow : (R.carrier.coordAction C ^ j) (R.unit.app C (a • oneU)) =
      (((C.derivation.toLinearMap : Module.End k C.Ring) ^ j) a) • R.unit.app C oneU := by
    have hp := commAlg_coordAction_pow_unit R C a j
    have heq : R.unit.app C (a • oneU) = R.unit.app C a := congrArg (R.unit.app C) ha1
    rw [heq, hp]
    let dj : C.Ring := ((C.derivation.toLinearMap : Module.End k C.Ring) ^ j) a
    have hdj : (dj • oneU : C.Ring) = dj := mul_one dj
    exact (congrArg (R.unit.app C) hdj.symm).trans ((R.unit.app C).map_smul dj oneU)
  rw [hpow, LinearMap.map_smul, LinearMap.smul_apply, R.one_mul,
    ChiralAlgebra.chartDividedDeriv_def,
    ← IsScalarTower.algebraMap_smul k ((j.factorial : ℚ)⁻¹)
      (((C.derivation.toLinearMap : Module.End k C.Ring) ^ j) a),
    smul_assoc]

/-- Refinement compatibility of `commAlgExpMul`. -/
lemma commAlg_res_expMul {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (R : CommLeftDAlgebra X) {C1 C2 : X.EtaleCoordChart}
    (h : SmoothCurve.CoordChartRefinement C1 C2) (v w : R.carrier.sections C2) (n : ℤ) :
    R.carrier.res h (commAlgExpMul R C2 v (-n - 1) w) =
      commAlgExpMul R C1 (R.carrier.res h v) (-n - 1) (R.carrier.res h w) := by
  dsimp only [commAlgExpMul]
  split_ifs
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, LinearMap.map_smul, R.res_mul,
      commAlg_res_coordAction_pow]
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Double side-change connection cancellation `--∇ = ∇`. -/
lemma sideChange_coordAction_eq {k : Type u} [Field k] {X : SmoothCurve k}
    (F : ChiralAlgebra.LeftDModule X) (C : X.EtaleCoordChart) :
    ((ChiralAlgebra.sideChangeToLeft X).obj
      ((ChiralAlgebra.sideChangeToRight X).obj F)).coordAction C = F.coordAction C := by
  ext x; exact neg_neg _

/-- Functor `R ↦ R ⊗_{O_X} ω_X` from commutative left `D_X`-algebras to unital commutative chiral
algebras on `X`. -/
noncomputable def dCommAlgToCommutativeChiral {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) : CommLeftDAlgebra X ⥤ UnitalCommutativeChiralAlgebra X where
  obj R :=
    { carrier := (ChiralAlgebra.sideChangeToRight X).obj R.carrier
      bracketField := fun C ↦ (commAlgChartVertex R C).field
      ncoeff_smul_right := fun C a v w n ↦ commAlgExpMul_smul_right R C a v w n
      ncoeff_smul_left := fun C a v w n ↦ commAlgChartVertex_ncoeff_smul_left R C a v w n
      field_coordAction := fun C v ↦ by
        rw [sideChange_coordAction_eq R.carrier C]
        exact (commAlgChartVertex R C).field_translation v
      lie_coordAction_ncoeff := fun C v n ↦ by
        rw [sideChange_coordAction_eq R.carrier C]
        exact (commAlgChartVertex R C).lie_translation_ncoeff v n
      chiral_antisymm := fun C v w n ↦ by
        rw [sideChange_coordAction_eq R.carrier C]
        exact (commAlgChartVertex R C).ncoeff_apply_eq_finsum_translation_pow v w n
      chiral_jacobi := fun C u v w m n q ↦
        (commAlgChartVertex R C).borcherds_identity u v w m n q
      res_ncoeff := fun h v w n ↦ commAlg_res_expMul R h v w n
      unit := (ChiralAlgebra.sideChangeToRight X).map R.unit
      isUnit := fun C n ↦ (commAlgChartVertex R C).ncoeff_field_vacuum n
      isCommutative := fun C v w n hn ↦ by
        let v' : R.carrier.sections C := v; let w' : R.carrier.sections C := w
        change commAlgExpMul R C v' (-n - 1) w' = 0
        dsimp only [commAlgExpMul]; rw [ite_eq_right (by omega), LinearMap.zero_apply] }
  map {R1 R2} f0 :=
    { hom := (ChiralAlgebra.sideChangeToRight X).map
        (CommLeftDAlgebra.Hom.hom (R1 := R1) (R2 := R2) f0)
      map_bracket := fun C v w n ↦ by
        let f : CommLeftDAlgebra.Hom R1 R2 := f0
        let v' : R1.carrier.sections C := v; let w' : R1.carrier.sections C := w
        change f.hom.app C (commAlgExpMul R1 C v' (-n - 1) w') =
          commAlgExpMul R2 C (f.hom.app C v') (-n - 1) (f.hom.app C w')
        dsimp only [commAlgExpMul]
        split_ifs
        · have hpow : ∀ m : ℕ,
              f.hom.app C ((R1.carrier.coordAction C ^ m) v') =
                (R2.carrier.coordAction C ^ m) (f.hom.app C v') := fun m ↦ by
            induction m with
            | zero => rfl
            | succ r ihr =>
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
                f.hom.comm_coordAction, ihr]
          rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
            LinearMap.restrictScalars_apply, LinearMap.map_smul_of_tower, f.map_mul, hpow]
        · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      unit_comp := by
        let f : CommLeftDAlgebra.Hom R1 R2 := f0
        apply ChiralAlgebra.RightDModule.hom_ext; intro C
        exact congrFun (congrArg ChiralAlgebra.LeftDModule.Hom.app f.unit_comp) C }
  map_id R := UnitalCommutativeChiralAlgebra.hom_ext ((ChiralAlgebra.sideChangeToRight X).map_id _)
  map_comp {R1 R2 R3} f g := UnitalCommutativeChiralAlgebra.hom_ext <|
    (ChiralAlgebra.sideChangeToRight X).map_comp
      (CommLeftDAlgebra.Hom.hom (R1 := R1) (R2 := R2) f)
      (CommLeftDAlgebra.Hom.hom (R1 := R2) (R2 := R3) g)

/-- Every section of a unital commutative chiral algebra lies in the chart vertex center. -/
lemma mem_center_chartFormalVertexAxioms {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (A : UnitalCommutativeChiralAlgebra X) (C : X.EtaleCoordChart)
    (v : ((ChiralAlgebra.sideChangeToLeft X).obj A.carrier).sections C) :
    v ∈ PaperLib.Algebra.Vertex.FormalVertexAxioms.center
        (chartFormalVertexAxioms A.toUnitalChiralAlgebra C) := by
  rw [PaperLib.Algebra.Vertex.FormalVertexAxioms.mem_center_iff]
  intro n hn; apply LinearMap.ext; intro w; exact A.isCommutative C v w n hn

/-- Commutativity of the `(-1)`-mode product on a unital commutative chiral algebra `A`. -/
lemma commutativeChiral_ncoeff_neg_one_comm {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (A : UnitalCommutativeChiralAlgebra X) (C : X.EtaleCoordChart)
    (v w : ((ChiralAlgebra.sideChangeToLeft X).obj A.carrier).sections C) :
    ((A.bracketField C v)[[-1]]) w = ((A.bracketField C w)[[-1]]) v :=
  (chartFormalVertexAxioms A.toUnitalChiralAlgebra C).ncoeff_neg_one_comm_of_mem_center
    (mem_center_chartFormalVertexAxioms A C v) w

/-- Functor `A ↦ A ⊗_{O_X} ω_X⁻¹` from unital commutative chiral algebras to commutative left
`D_X`-algebras on `X`. -/
noncomputable def commutativeChiralToDCommAlg {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) : UnitalCommutativeChiralAlgebra X ⥤ CommLeftDAlgebra X where
  obj A :=
    { carrier := (ChiralAlgebra.sideChangeToLeft X).obj A.carrier
      mulMap := fun C ↦
        { toFun := fun v ↦
            { toFun := fun w ↦ ((A.bracketField C v)[[-1]]) w
              map_add' := map_add _
              map_smul' := fun a w ↦ A.ncoeff_smul_right C a v w (-1) }
          map_add' := fun u v ↦ LinearMap.ext fun w ↦ by
            change (((A.bracketField C (u + v))[[-1]]) w) =
              ((A.bracketField C u)[[-1]]) w + ((A.bracketField C v)[[-1]]) w
            rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply]
          map_smul' := fun a v ↦ LinearMap.ext fun w ↦ by
            change (((A.bracketField C (a • v))[[-1]]) w) = a • (((A.bracketField C v)[[-1]]) w)
            rw [commutativeChiral_ncoeff_neg_one_comm A C (a • v) w,
              A.ncoeff_smul_right C a w v (-1), commutativeChiral_ncoeff_neg_one_comm A C w v] }
      unit := ((ChiralAlgebra.sideChangeEquiv X).unitIso.app
        (ChiralAlgebra.unitLeftDModule X)).hom ≫ (ChiralAlgebra.sideChangeToLeft X).map A.unit
      mul_comm := commutativeChiral_ncoeff_neg_one_comm A
      mul_assoc := fun C u v w ↦
        (chartFormalVertexAxioms A.toUnitalChiralAlgebra C).ncoeff_neg_one_assoc_of_mem_center
          (mem_center_chartFormalVertexAxioms A C u) (mem_center_chartFormalVertexAxioms A C v) w
      one_mul := fun C x ↦ by
        change ((A.bracketField C (A.unit.app C (1 : C.Ring)))[[-1]]) x = x
        simp [A.isUnit C (-1), one_apply_eq_self]
      coordAction_mul := fun C x y ↦
        (chartFormalVertexAxioms A.toUnitalChiralAlgebra C).translation_ncoeff_apply x y (-1)
      res_mul := fun h x y ↦ A.res_ncoeff h x y (-1) }
  map {A1 A2} f0 :=
    { hom := (ChiralAlgebra.sideChangeToLeft X).map
        (ChiralAlgebra.UnitalChiralAlgebra.Hom.hom (A := A1.toUnitalChiralAlgebra)
          (B := A2.toUnitalChiralAlgebra) f0)
      map_mul := fun C x y ↦
        (ChiralAlgebra.UnitalChiralAlgebra.Hom.map_bracket (A := A1.toUnitalChiralAlgebra)
          (B := A2.toUnitalChiralAlgebra) f0) C x y (-1)
      unit_comp := by
        let f : ChiralAlgebra.UnitalChiralAlgebra.Hom A1.toUnitalChiralAlgebra
          A2.toUnitalChiralAlgebra := f0
        apply ChiralAlgebra.LeftDModule.hom_ext; intro C
        exact congrFun (congrArg ChiralAlgebra.RightDModule.Hom.app f.unit_comp) C }
  map_id A := CommLeftDAlgebra.hom_ext ((ChiralAlgebra.sideChangeToLeft X).map_id A.carrier)
  map_comp {A1 A2 A3} f g := CommLeftDAlgebra.hom_ext <|
    (ChiralAlgebra.sideChangeToLeft X).map_comp
      (ChiralAlgebra.UnitalChiralAlgebra.Hom.hom (A := A1.toUnitalChiralAlgebra)
        (B := A2.toUnitalChiralAlgebra) f)
      (ChiralAlgebra.UnitalChiralAlgebra.Hom.hom (A := A2.toUnitalChiralAlgebra)
        (B := A3.toUnitalChiralAlgebra) g)

/-- Mode reconstruction identity for a unital commutative chiral algebra `A`. -/
lemma commutativeChiral_bracket_eq_expMul {k : Type u} [Field k] [CharZero k] {X : SmoothCurve k}
    (A : UnitalCommutativeChiralAlgebra X) (C : X.EtaleCoordChart)
    (v w : ((ChiralAlgebra.sideChangeToLeft X).obj A.carrier).sections C) (n : ℤ) :
    (((A.bracketField C v)[[n]]) w) =
      commAlgExpMul ((commutativeChiralToDCommAlg X).obj A) C v (-n - 1) w := by
  let V_C := chartFormalVertexAxioms A.toUnitalChiralAlgebra C
  have hv : v ∈ PaperLib.Algebra.Vertex.FormalVertexAxioms.center V_C :=
    mem_center_chartFormalVertexAxioms A C v
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    have hneg := V_C.ncoeff_neg_succ_apply_of_mem_center hv w m
    change (((A.bracketField C v)[[-(m : ℤ) - 1]]) w) = _ at hneg
    rw [hneg]; dsimp only [commAlgExpMul]
    rw [show -(-(m : ℤ) - 1) - 1 = (m : ℤ) by omega, ite_eq_left (Nat.cast_nonneg m)]; rfl
  · rw [A.isCommutative C v w n hn]
    let R_A := (commutativeChiralToDCommAlg X).obj A
    let v' : R_A.carrier.sections C := v; let w' : R_A.carrier.sections C := w
    change 0 = commAlgExpMul R_A C v' (-n - 1) w'
    dsimp only [commAlgExpMul]; rw [ite_eq_right (by omega), LinearMap.zero_apply]

/-- **Commutative Chiral–Differential Algebra Equivalence**: `A ↦ A ⊗_{O_X} ω_X⁻¹`. -/
noncomputable def commutativeChiralEquivDCommAlg {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) : UnitalCommutativeChiralAlgebra X ≌ CommLeftDAlgebra X where
  functor := commutativeChiralToDCommAlg X
  inverse := dCommAlgToCommutativeChiral X
  unitIso := NatIso.ofComponents
    (fun A ↦
      { hom :=
          { hom :=
              { app := fun C ↦ LinearMap.id (R := C.Ring) (M := A.carrier.sections C)
                comm_rightCoordAction := fun C m ↦ (neg_neg (A.carrier.rightCoordAction C m)).symm
                naturality := fun _ _ ↦ rfl }
            map_bracket := fun C v w n ↦ commutativeChiral_bracket_eq_expMul A C v w n
            unit_comp := by apply ChiralAlgebra.RightDModule.hom_ext; intro _; rfl }
        inv :=
          { hom :=
              { app := fun C ↦ LinearMap.id (R := C.Ring) (M := A.carrier.sections C)
                comm_rightCoordAction := fun C m ↦ neg_neg (A.carrier.rightCoordAction C m)
                naturality := fun _ _ ↦ rfl }
            map_bracket := fun C v w n ↦ (commutativeChiral_bracket_eq_expMul A C v w n).symm
            unit_comp := by apply ChiralAlgebra.RightDModule.hom_ext; intro _; rfl }
        hom_inv_id := by
          apply UnitalCommutativeChiralAlgebra.hom_ext
          apply ChiralAlgebra.RightDModule.hom_ext; intro _; rfl
        inv_hom_id := by
          apply UnitalCommutativeChiralAlgebra.hom_ext
          apply ChiralAlgebra.RightDModule.hom_ext; intro _; rfl })
    (fun _ ↦ by
      apply UnitalCommutativeChiralAlgebra.hom_ext
      apply ChiralAlgebra.RightDModule.hom_ext; intro _; rfl)
  counitIso := NatIso.ofComponents
    (fun R ↦
      { hom :=
          { hom :=
              { app := fun C ↦ LinearMap.id (R := C.Ring) (M := R.carrier.sections C)
                comm_coordAction := fun C m ↦ neg_neg (R.carrier.coordAction C m)
                naturality := fun _ _ ↦ rfl }
            map_mul := fun C x y ↦ by
              let x' : R.carrier.sections C := x; let y' : R.carrier.sections C := y
              change commAlgExpMul R C x' (-(-1 : ℤ) - 1) y' = R.mulMap C x' y'
              simp [commAlgExpMul, one_apply_eq_self]
            unit_comp := by apply ChiralAlgebra.LeftDModule.hom_ext; intro _; rfl }
        inv :=
          { hom :=
              { app := fun C ↦ LinearMap.id (R := C.Ring) (M := R.carrier.sections C)
                comm_coordAction := fun C m ↦ (neg_neg (R.carrier.coordAction C m)).symm
                naturality := fun _ _ ↦ rfl }
            map_mul := fun C x y ↦ by
              let x' : R.carrier.sections C := x; let y' : R.carrier.sections C := y
              change R.mulMap C x' y' = commAlgExpMul R C x' (-(-1 : ℤ) - 1) y'
              simp [commAlgExpMul, one_apply_eq_self]
            unit_comp := by apply ChiralAlgebra.LeftDModule.hom_ext; intro _; rfl }
        hom_inv_id := by
          apply CommLeftDAlgebra.hom_ext; apply ChiralAlgebra.LeftDModule.hom_ext; intro _; rfl
        inv_hom_id := by
          apply CommLeftDAlgebra.hom_ext; apply ChiralAlgebra.LeftDModule.hom_ext; intro _; rfl })
    (fun _ ↦ by
      apply CommLeftDAlgebra.hom_ext; apply ChiralAlgebra.LeftDModule.hom_ext; intro _; rfl)
  functor_unitIso_comp _ := by
    apply CommLeftDAlgebra.hom_ext; apply ChiralAlgebra.LeftDModule.hom_ext; intro _; rfl

end FactorizationAlgebra

/-- The canonical bundle `ω_X` equipped with its canonical unital commutative chiral algebra
structure induced by the Cousin residue morphism `Res_Δ : j_* j*(ω_X ⊠ ω_X) → Δ_! ω_X`. -/
noncomputable def canonicalBundleUnitChiralAlgebra (k : Type u) [Field k] [CharZero k]
    (X : SmoothCurve k) : UnitalCommutativeChiralAlgebra X :=
  (FactorizationAlgebra.commutativeChiralEquivDCommAlg X).inverse.obj
    (FactorizationAlgebra.unitCommLeftDAlgebra X)

namespace ChiralAlgebra

/-- **Canonical Bundle Unit & Initiality Theorem**: `ω_X` is a unital commutative chiral algebra
and is initial in `UnitalChiralAlgebra X`. -/
theorem canonicalBundle_unitChiralAlgebra {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) :
    let om := canonicalBundleUnitChiralAlgebra k X
    IsUnitalChiralAlgebra om.toChiralAlgebraStruct ∧
      IsCommutativeChiralAlgebra om.toChiralAlgebraStruct ∧
      ∀ B : UnitalChiralAlgebra X, Nonempty (Unique (om.toUnitalChiralAlgebra ⟶ B)) := by
  dsimp only
  let om := canonicalBundleUnitChiralAlgebra k X
  refine ⟨⟨om.unit, om.isUnit⟩, om.isCommutative, fun B ↦ ?_⟩
  let homOm : om.carrier ⟶ B.carrier := B.unit
  refine ⟨{
    default :=
      { hom := homOm
        map_bracket := fun C a b n ↦ by
          let a' : C.Ring := a; let b' : C.Ring := b
          let oneOm : (canonicalRightDModule X).sections C := (1 : C.Ring)
          let u1 : ((sideChangeToLeft X).obj B.carrier).sections C := B.unit.app C oneOm
          have hrhs_eq :
              ((B.bracketField C (((sideChangeToLeft X).map homOm).app C a))[[n]])
                (((sideChangeToLeft X).map homOm).app C b) =
                ((B.bracketField C (a' • u1))[[n]]) (b' • u1) := by
            have h1 : (((sideChangeToLeft X).map homOm).app C a :
                ((sideChangeToLeft X).obj B.carrier).sections C) = a' • u1 :=
              (congrArg (B.unit.app C) (mul_one a').symm).trans ((B.unit.app C).map_smul a' oneOm)
            have h2 : (((sideChangeToLeft X).map homOm).app C b :
                ((sideChangeToLeft X).obj B.carrier).sections C) = b' • u1 :=
              (congrArg (B.unit.app C) (mul_one b').symm).trans ((B.unit.app C).map_smul b' oneOm)
            rw [h1, h2]
          rw [hrhs_eq, B.ncoeff_smul_left]
          rcases lt_or_ge n 0 with hn | hn
          · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
            have hsingle : ∑ᶠ j : ℕ, chartDividedDeriv C a' j •
                (((B.bracketField C u1)[[-(m : ℤ) - 1 + j]]) (b' • u1)) =
                chartDividedDeriv C a' m •
                  (((B.bracketField C u1)[[-(m : ℤ) - 1 + m]]) (b' • u1)) := by
              refine finsum_eq_single
                (fun j : ℕ ↦ chartDividedDeriv C a' j •
                  (((B.bracketField C u1)[[-(m : ℤ) - 1 + j]]) (b' • u1)))
                m fun j hj ↦ ?_
              have hne : -(m : ℤ) - 1 + (j : ℤ) ≠ -1 := by omega
              simp [u1, oneOm, B.isUnit C _, hne]
            rw [hsingle, show (-(m : ℤ) - 1 + (m : ℤ)) = -1 by omega]
            have hu1 : (B.bracketField C u1)[[-1]] = 1 := by simp [u1, oneOm, B.isUnit C (-1)]
            rw [hu1, one_apply_eq_self]
            let lhsSec : (canonicalRightDModule X).sections C :=
              ((om.bracketField C a)[[-(m : ℤ) - 1]]) b
            let lhsR : C.Ring := lhsSec
            have hOm : lhsR = chartDividedDeriv C a' m * b' := by
              change FactorizationAlgebra.commAlgExpMul
                (FactorizationAlgebra.unitCommLeftDAlgebra X) C a' (-(-(m : ℤ) - 1) - 1) b' = _
              rw [show -(-(m : ℤ) - 1) - 1 = (m : ℤ) by omega]
              dsimp only [FactorizationAlgebra.commAlgExpMul]
              rw [ite_eq_left (Nat.cast_nonneg m)]; simp only [Int.toNat_natCast]
              change algebraMap ℚ k (m.factorial : ℚ)⁻¹ •
                (((C.derivation.toLinearMap : Module.End k C.Ring) ^ m) a' * b') = _
              rw [chartDividedDeriv_def,
                ← IsScalarTower.algebraMap_smul k ((m.factorial : ℚ)⁻¹)
                  (((C.derivation.toLinearMap : Module.End k C.Ring) ^ m) a'),
                Algebra.smul_def, Algebra.smul_def, mul_assoc]
            have hlhs : lhsSec = (chartDividedDeriv C a' m * b') • oneOm :=
              hOm.trans (mul_one (chartDividedDeriv C a' m * b')).symm
            change B.unit.app C lhsSec = chartDividedDeriv C a' m • (b' • u1)
            rw [hlhs, LinearMap.map_smul, mul_smul]; rfl
          · have hzero : ∑ᶠ j : ℕ, chartDividedDeriv C a' j •
                (((B.bracketField C u1)[[n + j]]) (b' • u1)) = 0 :=
              finsum_eq_zero_of_forall_eq_zero fun j ↦ by
                have hne : n + (j : ℤ) ≠ -1 := by omega
                simp [u1, oneOm, B.isUnit C _, hne]
            rw [hzero]
            have hOm0 : (((om.bracketField C a)[[n]]) b : (canonicalRightDModule X).sections C) =
                0 := om.isCommutative C a b n hn
            exact (congrArg (B.unit.app C) hOm0).trans (map_zero (B.unit.app C))
        unit_comp := by apply RightDModule.hom_ext; intro _; rfl }
    uniq := fun f0 ↦ by
      apply UnitalChiralAlgebra.hom_ext
      let f : UnitalChiralAlgebra.Hom om.toUnitalChiralAlgebra B := f0
      apply RightDModule.hom_ext; intro C
      exact congrFun (congrArg RightDModule.Hom.app f.unit_comp) C }⟩

end ChiralAlgebra

/-! ### 3. Canonical Unit Factorization `D`-Algebra `{O_{X^I}}`, Initiality, and Chiral Homology -/

namespace FactorizationAlgebra

/-- Identification of the external box product of unit stratum rings with `O(V_C^I)`. -/
noncomputable def unitBoxEquiv {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) :
    chartExternalBox C p (fun j ↦ unitAffineLeftDModule k (chartStratumRing C (surjFiber p j)))
      ≃ₗ[chartStratumRing C I] chartStratumRing C I :=
  let _instFin : Fintype J := Fintype.ofFinite J
  (PiTensorProduct.congr fun j ↦ pullbackSelfEquiv (chartFiberProjRingHom C p j)).trans
    (piTensorConstantEquiv (chartStratumRing C I) J)

lemma unitBoxEquiv_tprod {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} [Fintype J] (p : I ⟶ J)
    (v : ∀ j : J, chartStratumRing C (surjFiber p j)) :
    unitBoxEquiv C p (PiTensorProduct.tprod (chartStratumRing C I)
      (fun j ↦ pullbackTmul (chartFiberProjRingHom C p j) 1 (v j))) =
      ∏ j : J, chartFiberProjRingHom C p j (v j) := by
  have hsub : Fintype.ofFinite J = ‹Fintype J› := Subsingleton.elim _ _
  dsimp only [unitBoxEquiv]
  rw [hsub, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod]
  change (PiTensorProduct.lift (MultilinearMap.mkPiRing (chartStratumRing C I) J
    (1 : chartStratumRing C I))) (PiTensorProduct.tprod (chartStratumRing C I) _) = _
  rw [PiTensorProduct.lift.tprod, MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [pullbackSelfEquiv_tmul]

lemma derivation_prod_univ {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {J : Type} [Fintype J] [DecidableEq J] (d : Derivation k A A) (g : J → A) :
    d (∏ j : J, g j) = ∑ j : J, ∏ j' : J, Function.update g j (d (g j)) j' := by
  suffices hs : ∀ s : Finset J,
      d (∏ j ∈ s, g j) = ∑ j ∈ s, ∏ j' ∈ s, Function.update g j (d (g j)) j' from hs Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hhead : ∏ j' ∈ insert a s, Function.update g a (d (g a)) j' =
        (∏ j ∈ s, g j) * d (g a) := by
      rw [Finset.prod_insert ha, Function.update_self, mul_comm]
      congr 1; refine Finset.prod_congr rfl fun j' hj' ↦ ?_
      exact Function.update_of_ne (fun heq ↦ ha (by rwa [heq] at hj')) _ _
    have htail : ∑ j ∈ s, ∏ j' ∈ insert a s, Function.update g j (d (g j)) j' =
        g a * ∑ j ∈ s, ∏ j' ∈ s, Function.update g j (d (g j)) j' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.prod_insert ha, Function.update_of_ne (fun heq ↦ ha (by rwa [← heq] at hj))]
    rw [Finset.prod_insert ha, d.leibniz, smul_eq_mul, smul_eq_mul, ih, Finset.sum_insert ha,
      hhead, htail, add_comm]

/-- Canonical unit factorization `D`-algebra `{O_{X^I}}` on the Ran diagram of `X`. -/
noncomputable def unitFactorizationDAlgebra {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) : FactorizationDAlgebra X where
  curveModule := ChiralAlgebra.unitLeftDModule X
  curveUnit := 𝟙 (ChiralAlgebra.unitLeftDModule X)
  stratum C I := unitAffineLeftDModule k (chartStratumRing C I)
  stratumUnit _ _ := 1
  stratumUnit_conn _ _ d := d.map_one_eq_zero
  stratumResEquiv h I := pullbackSelfEquiv (chartRefinementStratumRingHom h I)
  stratumResEquiv_conn h I d1 d2 hd b m := by
    rw [map_add, pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul]
    change d1 b * chartRefinementStratumRingHom h I m +
      b * chartRefinementStratumRingHom h I (d2 m) =
      d1 (b * chartRefinementStratumRingHom h I m)
    rw [hd m, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm _ (d1 b), add_comm]
  stratumResEquiv_id C h I b m := by
    rw [pullbackSelfEquiv_tmul, chartRefinement_id_apply, smul_eq_mul]
  stratumResEquiv_comp h12 h23 h13 I b m := by
    rw [pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul, one_mul,
      chartRefinement_comp_apply]
  stratumResEquiv_stratumUnit _ _ := by simp
  ptEquiv C := pullbackSelfEquiv (chartPtRingHom C)
  ptEquiv_conn C a m := by
    let m0 : chartStratumRing C CategoryTheory.FinSetSurj.pt := m
    change pullbackSelfEquiv (chartPtRingHom C)
        (pullbackTmul (chartPtRingHom C) (C.derivation a) m0 +
          pullbackTmul (chartPtRingHom C) a (chartPtDerivation C m0)) =
      C.derivation (pullbackSelfEquiv (chartPtRingHom C) (pullbackTmul (chartPtRingHom C) a m0))
    rw [map_add, pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul,
      chartPtRingHom_derivation, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm _ (C.derivation a), add_comm]
  ptEquiv_res {C1 C2} h m := by
    let m0 : chartStratumRing C2 CategoryTheory.FinSetSurj.pt := m
    change h.resAlgHom (pullbackSelfEquiv (chartPtRingHom C2)
        (pullbackTmul (chartPtRingHom C2) 1 m0)) =
      pullbackSelfEquiv (chartPtRingHom C1) (pullbackTmul (chartPtRingHom C1) 1
        (pullbackSelfEquiv (chartRefinementStratumRingHom h CategoryTheory.FinSetSurj.pt)
          (pullbackTmul (chartRefinementStratumRingHom h CategoryTheory.FinSetSurj.pt) 1 m0)))
    simp only [pullbackSelfEquiv_tmul, one_mul]; exact chartRefinement_pt_apply h m0
  ptEquiv_stratumUnit C := by
    change pullbackSelfEquiv (chartPtRingHom C)
      (pullbackTmul (chartPtRingHom C) 1 (1 : chartStratumRing C _)) = (1 : C.Ring)
    simp
  diagEquiv C {_ _} p := pullbackSelfEquiv (chartDiagRingHom C p)
  diagEquiv_conn C {_ _} p dI dJ hd b m := by
    rw [map_add, pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul]
    change dJ b * chartDiagRingHom C p m + b * chartDiagRingHom C p (dI m) =
      dJ (b * chartDiagRingHom C p m)
    rw [hd m, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm _ (dJ b), add_comm]
  diagEquiv_id C I b m := by
    rw [pullbackSelfEquiv_tmul, chartDiagRingHom_id, RingHom.id_apply, smul_eq_mul]
  diagEquiv_comp C {_ _ _} p1 p2 c m := by
    rw [pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul, one_mul,
      chartDiagRingHom_comp_apply]
  diagEquiv_res {_ _} h {_ _} p m := by
    simp only [pullbackSelfEquiv_tmul, one_mul]; exact chartRefinement_diag_apply h p m
  diagEquiv_stratumUnit _ _ := by simp
  ranFactorEquiv C {_ _} p := pullbackCongrRight (chartDisjointRingHom C p) (unitBoxEquiv C p).symm
  ranFactorEquiv_conn C {I J} p dI dU dF hdU hdF v := by
    let _instFin : Fintype J := Fintype.ofFinite J
    let _instDec : DecidableEq J := Classical.decEq J
    let v0 : ∀ j : J, chartStratumRing C (surjFiber p j) := v
    change chartDisjointConn C p dI dU hdU (unitAffineLeftDModule k (chartStratumRing C I))
      (pullbackTmul (chartDisjointRingHom C p) 1 (unitBoxEquiv C p
        (PiTensorProduct.tprod (chartStratumRing C I)
          (fun j ↦ pullbackTmul (chartFiberProjRingHom C p j) 1 (v0 j))))) =
      pullbackTmul (chartDisjointRingHom C p) 1 (unitBoxEquiv C p
        (∑ j : J, PiTensorProduct.tprod (chartStratumRing C I)
          (Function.update (fun j' ↦ pullbackTmul (chartFiberProjRingHom C p j') 1 (v0 j')) j
            (pullbackTmul (chartFiberProjRingHom C p j) 1 (dF j (v0 j))))))
    rw [unitBoxEquiv_tprod, chartDisjointConn_tmul, dU.map_one_eq_zero,
      show pullbackTmul (chartDisjointRingHom C p) 0 _ = 0 from zero_tmul _ _, zero_add, map_sum]
    congr 1; change dI (∏ j : J, chartFiberProjRingHom C p j (v0 j)) = _
    rw [derivation_prod_univ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hup : Function.update (fun j' ↦ pullbackTmul (chartFiberProjRingHom C p j') 1 (v0 j')) j
        (pullbackTmul (chartFiberProjRingHom C p j) 1 (dF j (v0 j))) =
        fun j' ↦ pullbackTmul (chartFiberProjRingHom C p j') 1
          (if h : j' = j then Eq.recOn h.symm (dF j (v0 j)) else v0 j') := by
      ext j'; by_cases hj : j' = j
      · subst hj; simp
      · simp [hj]
    rw [hup, unitBoxEquiv_tprod]
    refine Finset.prod_congr rfl fun j' _ ↦ ?_
    by_cases hj : j' = j
    · subst hj; simp [hdF j' (v0 j')]
    · simp [hj]
  ranFactorEquiv_toPt C I m := by
    let _instFin : Fintype CategoryTheory.FinSetSurj.pt := Fintype.ofFinite _
    change pullbackTmul _ 1 ((unitBoxEquiv C _).symm m) = pullbackTmul _ 1 _
    congr 1; rw [LinearEquiv.symm_apply_eq, unitBoxEquiv_tprod, Fintype.prod_unique]
    have hid : chartFiberProjHom C (CategoryTheory.FinSetSurj.toPt I) default ≫
        relConfigDiag (chartCurveHom C) (surjFiberToPtIso I default).inv = 𝟙 _ :=
      relConfigSpace_hom_ext_of_nonempty fun i ↦ by
        rw [Category.assoc, relConfigDiag_proj, Category.id_comp]
        exact relConfigLift_proj _ _ _ _ _
    have hhom := (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _).symm.trans
      ((congrArg AlgebraicGeometry.Scheme.Hom.appTop hid).trans
        AlgebraicGeometry.Scheme.Hom.id_appTop)
    rw [pullbackSelfEquiv_tmul, one_mul]
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) m).symm
  ranFactorEquiv_comp C {I J K} p1 p2 v := by
    let _instFinJ : Fintype J := Fintype.ofFinite J
    let _instFinK : Fintype K := Fintype.ofFinite K
    let _instDecK : DecidableEq K := Classical.decEq K
    let v0 : ∀ j : J, chartStratumRing C (surjFiber p1 j) := v
    have hsymm1 : (pullbackCongrRight (chartDisjointRingHom C p1) (unitBoxEquiv C p1).symm).symm
        (pullbackTmul (chartDisjointRingHom C p1) 1
          (PiTensorProduct.tprod (chartStratumRing C I)
            (fun j ↦ pullbackTmul (chartFiberProjRingHom C p1 j) 1 (v j)))) =
        pullbackTmul (chartDisjointRingHom C p1) 1
          (∏ j : J, chartFiberProjRingHom C p1 j (v0 j)) := by
      change pullbackTmul _ 1 (unitBoxEquiv C p1 _) = _
      exact congrArg _ (unitBoxEquiv_tprod C p1 v0)
    rw [hsymm1]
    let pk : ∀ k0 : K, chartStratumRing C (surjFiber (p1 ≫ p2) k0) := fun k0 ↦
      let _instFinJk : Fintype (surjFiber p2 k0) := Fintype.ofFinite _
      ∏ j' : surjFiber p2 k0,
        chartFiberProjRingHom C (surjFiberMap p1 p2 k0) j'
          (pullbackSelfEquiv (chartDiagRingHom C (surjFiberIterIso p1 p2 k0 j').inv)
            (pullbackTmul (chartDiagRingHom C (surjFiberIterIso p1 p2 k0 j').inv) 1 (v0 j'.1)))
    have hprod_eq : (∏ j : J, chartFiberProjRingHom C p1 j (v0 j)) =
        ∏ k0 : K, chartFiberProjRingHom C (p1 ≫ p2) k0 (pk k0) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := p2) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun k0 _ ↦ ?_
      let _instFinJk : Fintype (surjFiber p2 k0) := Fintype.ofFinite _
      dsimp only [pk]; rw [map_prod]
      let eSub : surjFiber p2 k0 ≃ { j : J // j ∈ Finset.univ.filter (fun j ↦ p2 j = k0) } :=
        { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Finset.prod_attach (Finset.univ.filter (fun j ↦ p2 j = k0)), ← Finset.univ_eq_attach,
        ← eSub.prod_comp]
      refine Fintype.prod_congr _ _ fun j' ↦ ?_
      rw [pullbackSelfEquiv_tmul, one_mul]
      have hhom : chartFiberProjHom C (p1 ≫ p2) k0 ≫
          chartFiberProjHom C (surjFiberMap p1 p2 k0) j' ≫
            relConfigDiag (chartCurveHom C) (surjFiberIterIso p1 p2 k0 j').inv =
          chartFiberProjHom C p1 j'.1 :=
        relConfigSpace_hom_ext_of_nonempty fun i ↦ by
          rw [Category.assoc, Category.assoc, relConfigDiag_proj, relConfigLift_proj,
            relConfigLift_proj, relConfigLift_proj]; rfl
      have htop : (relConfigDiag (chartCurveHom C) (surjFiberIterIso p1 p2 k0 j').inv).appTop ≫
          (chartFiberProjHom C (surjFiberMap p1 p2 k0) j').appTop ≫
            (chartFiberProjHom C (p1 ≫ p2) k0).appTop =
          (chartFiberProjHom C p1 j'.1).appTop := by
        rw [← Category.assoc, ← AlgebraicGeometry.Scheme.Hom.comp_appTop,
          ← AlgebraicGeometry.Scheme.Hom.comp_appTop, hhom]
      exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom htop) (v0 j'.1)).symm
    have he12 : (pullbackCongrRight (chartDisjointRingHom C (p1 ≫ p2))
          (unitBoxEquiv C (p1 ≫ p2)).symm).toLinearMap
        (pullbackTmul (chartDisjointRingHom C (p1 ≫ p2)) 1
          (∏ j : J, chartFiberProjRingHom C p1 j (v0 j))) =
        pullbackTmul (chartDisjointRingHom C (p1 ≫ p2)) 1
          (PiTensorProduct.tprod (chartStratumRing C I)
            (fun k0 ↦ pullbackTmul (chartFiberProjRingHom C (p1 ≫ p2) k0) 1 (pk k0))) := by
      change pullbackTmul _ 1 ((unitBoxEquiv C (p1 ≫ p2)).symm _) = _
      congr 1; rw [LinearEquiv.symm_apply_eq, unitBoxEquiv_tprod, hprod_eq]
    rw [pullbackCoarsenApply_tmul (chartDisjointCoarsenRingHom_comp C p1 p2) _ 1 _ 1 _ he12,
      map_one, mul_one, baseChangePiTensor_tmul_tprod, one_smul]
    congr 1; funext k0
    let _instFinJk : Fintype (surjFiber p2 k0) := Fintype.ofFinite _
    have hsymmk : (pullbackCongrRight (chartDisjointRingHom C (surjFiberMap p1 p2 k0))
          (unitBoxEquiv C (surjFiberMap p1 p2 k0)).symm).symm
        (pullbackTmul (chartDisjointRingHom C (surjFiberMap p1 p2 k0)) 1
          (PiTensorProduct.tprod _ fun j' : surjFiber p2 k0 ↦
            pullbackTmul (chartFiberProjRingHom C (surjFiberMap p1 p2 k0) j') 1
              (pullbackSelfEquiv (chartDiagRingHom C (surjFiberIterIso p1 p2 k0 j').inv)
                (pullbackTmul (chartDiagRingHom C (surjFiberIterIso p1 p2 k0 j').inv) 1
                  (v j'.1))))) =
        pullbackTmul (chartDisjointRingHom C (surjFiberMap p1 p2 k0)) 1 (pk k0) := by
      change pullbackTmul _ 1 (unitBoxEquiv C (surjFiberMap p1 p2 k0) _) = _
      exact congrArg _ (unitBoxEquiv_tprod C (surjFiberMap p1 p2 k0) _)
    rw [hsymmk, pullbackSquareMap_tmul, map_one]; rfl
  ranFactorEquiv_diag C {I I' J} f p v := by
    let _instFin : Fintype J := Fintype.ofFinite J
    let v0 : ∀ j : J, chartStratumRing C (surjFiber (f ≫ p) j) := v
    change pullbackCongrRight (chartDisjointRingHom C p) (unitBoxEquiv C p).symm
      (pullbackSquareMap _ _ (pullbackTmul _ 1 (unitBoxEquiv C (f ≫ p)
        (PiTensorProduct.tprod _ fun j ↦ pullbackTmul _ 1 (v0 j))))) = _
    rw [unitBoxEquiv_tprod, pullbackSquareMap_tmul, map_one, LinearEquiv.coe_coe,
      pullbackSelfEquiv_tmul, one_mul]
    change pullbackTmul _ 1 ((unitBoxEquiv C p).symm _) =
      pullbackTmul _ 1 (PiTensorProduct.tprod _ fun j ↦
        pullbackTmul _ 1 (pullbackSelfEquiv _ (pullbackTmul _ 1 (v0 j))))
    congr 1; rw [LinearEquiv.symm_apply_eq, unitBoxEquiv_tprod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pullbackSelfEquiv_tmul, one_mul]; exact chartDiag_fiberProj_apply C f p j (v0 j)
  ranFactorEquiv_res {C1 C2} h {I J} p v := by
    let _instFin : Fintype J := Fintype.ofFinite J
    let v0 : ∀ j : J, chartStratumRing C2 (surjFiber p j) := v
    change pullbackCongrRight (chartDisjointRingHom C1 p) (unitBoxEquiv C1 p).symm
      (pullbackSquareMap _ _ (pullbackTmul _ 1 (unitBoxEquiv C2 p
        (PiTensorProduct.tprod _ fun j ↦ pullbackTmul _ 1 (v0 j))))) = _
    rw [unitBoxEquiv_tprod, pullbackSquareMap_tmul, map_one, LinearEquiv.coe_coe,
      pullbackSelfEquiv_tmul, one_mul]
    change pullbackTmul _ 1 ((unitBoxEquiv C1 p).symm _) =
      pullbackTmul _ 1 (PiTensorProduct.tprod _ fun j ↦
        pullbackTmul _ 1 (pullbackSelfEquiv _ (pullbackTmul _ 1 (v0 j))))
    congr 1; rw [LinearEquiv.symm_apply_eq, unitBoxEquiv_tprod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pullbackSelfEquiv_tmul, one_mul]; exact chartRefinement_fiberProj_apply h p j (v0 j)
  ranFactorEquiv_stratumUnit C {I J} p := by
    let _instFin : Fintype J := Fintype.ofFinite J
    change pullbackTmul _ 1 ((unitBoxEquiv C p).symm 1) =
      pullbackTmul _ 1 (PiTensorProduct.tprod _ fun j ↦
        pullbackTmul _ 1 (1 : chartStratumRing C (surjFiber p j)))
    congr 1; rw [LinearEquiv.symm_apply_eq, unitBoxEquiv_tprod]; simp
  unitInsert C I :=
    let R2 := chartStratumRing C (CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt)
    let inlL : chartStratumRing C I →ₗ[k] R2 :=
      ({ chartCoprodInlRingHom C I with
          commutes' := chartCoprodInlRingHom_algebraMap C I } :
          chartStratumRing C I →ₐ[k] R2).toLinearMap
    let inrL : C.Ring →ₗ[k] R2 :=
      ({ chartCoprodInrRingHom C I with
          commutes' := chartCoprodInrRingHom_algebraMap C I } : C.Ring →ₐ[k] R2).toLinearMap
    let subL : LinearMap.range ((𝟙 (ChiralAlgebra.unitLeftDModule X) :
        ChiralAlgebra.unitLeftDModule X ⟶ ChiralAlgebra.unitLeftDModule X).app C) →ₗ[k] C.Ring :=
      { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (((LinearMap.mul k R2).comp inlL).flip).comp (inrL.comp subL)
  unitInsert_diag C I s hs m := by
    let m0 : chartStratumRing C I := m
    change pullbackSelfEquiv (chartDiagRingHom C s) (pullbackTmul (chartDiagRingHom C s) 1
      (chartCoprodInlRingHom C I m0 * chartCoprodInrRingHom C I 1)) = m0
    rw [pullbackSelfEquiv_tmul, one_mul, map_one, mul_one]
    have hcomp : relConfigDiag (chartCurveHom C) s ≫
        relConfigDiag (chartCurveHom C)
          (Sum.inl : I →
            CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt) = 𝟙 _ := by
      rw [relConfigDiag_comp, show (s : _ → _) ∘ Sum.inl = id from funext hs, relConfigDiag_id]
    have hhom := (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _).symm.trans
      ((congrArg AlgebraicGeometry.Scheme.Hom.appTop hcomp).trans
        AlgebraicGeometry.Scheme.Hom.id_appTop)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) m0
  unitInsert_ranFactor C I m := by
    let m0 : chartStratumRing C I := m
    let _instFin : Fintype twoPt := Fintype.ofFinite twoPt
    let vUnit : ∀ t : twoPt, chartStratumRing C (surjFiber (coprodUnitSplit I) t) :=
      Sum.rec
        (fun u ↦ pullbackSelfEquiv (chartDiagRingHom C (coprodUnitInlIso I u).inv)
          (pullbackTmul (chartDiagRingHom C (coprodUnitInlIso I u).inv) 1 m0))
        (fun u ↦ (1 : chartStratumRing C (surjFiber (coprodUnitSplit I) (Sum.inr u))))
    have hrec : Sum.rec
        (fun u ↦ pullbackTmul (chartFiberProjRingHom C (coprodUnitSplit I) (Sum.inl u)) 1
          (vUnit (Sum.inl u)))
        (fun u ↦ pullbackTmul (chartFiberProjRingHom C (coprodUnitSplit I) (Sum.inr u)) 1
          (vUnit (Sum.inr u))) =
        fun t : twoPt ↦
          pullbackTmul (chartFiberProjRingHom C (coprodUnitSplit I) t) 1 (vUnit t) := by
      funext t; cases t <;> rfl
    let jSplit := chartDisjointRingHom C (coprodUnitSplit I)
    change pullbackTmul jSplit 1 ((unitBoxEquiv C (coprodUnitSplit I)).symm
      (chartCoprodInlRingHom C I m0 * chartCoprodInrRingHom C I 1)) =
      pullbackTmul jSplit 1 (PiTensorProduct.tprod
        (chartStratumRing C (CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt))
        (Sum.rec
          (fun u ↦ pullbackTmul (chartFiberProjRingHom C (coprodUnitSplit I) (Sum.inl u)) 1
            (vUnit (Sum.inl u)))
          (fun u ↦ pullbackTmul (chartFiberProjRingHom C (coprodUnitSplit I) (Sum.inr u)) 1
            (vUnit (Sum.inr u)))))
    congr 1; rw [hrec, map_one, mul_one, LinearEquiv.symm_apply_eq, unitBoxEquiv_tprod]
    let tL : twoPt := Sum.inl (default : CategoryTheory.FinSetSurj.pt)
    let tR : twoPt := Sum.inr (default : CategoryTheory.FinSetSurj.pt)
    let eBool : Bool ≃ twoPt :=
      { toFun := fun b ↦ if b then tL else tR
        invFun := fun t : twoPt ↦ Sum.rec (fun _ ↦ true) (fun _ ↦ false) t
        left_inv := fun b ↦ by cases b <;> rfl
        right_inv := fun t ↦ by
          rcases t with u | u
          · exact congrArg Sum.inl (Subsingleton.elim default u)
          · exact congrArg Sum.inr (Subsingleton.elim default u) }
    rw [← eBool.prod_comp, Fintype.prod_bool]
    change chartCoprodInlRingHom C I m0 =
      chartFiberProjRingHom C (coprodUnitSplit I) tL (vUnit tL) *
        chartFiberProjRingHom C (coprodUnitSplit I) tR 1
    rw [map_one, mul_one]; dsimp only [vUnit, tL]; rw [pullbackSelfEquiv_tmul, one_mul]
    have hhom : chartFiberProjHom C (coprodUnitSplit I) (Sum.inl default) ≫
        relConfigDiag (chartCurveHom C) (coprodUnitInlIso I default).inv =
        relConfigDiag (chartCurveHom C)
          (Sum.inl : I → CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt) :=
      relConfigSpace_hom_ext_of_nonempty fun i ↦ by
        rw [Category.assoc, relConfigDiag_proj, relConfigLift_proj, relConfigDiag_proj]; rfl
    have htop := (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _).symm.trans
      (congrArg AlgebraicGeometry.Scheme.Hom.appTop hhom)
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom htop) m0).symm
  torsionFree_disjoint C {_ _} p hinj r1 r2 heq := by
    have hmul := congrArg (pullbackSelfEquiv (chartDisjointRingHom C p)) heq
    dsimp only at hmul
    rw [pullbackSelfEquiv_tmul, pullbackSelfEquiv_tmul, one_mul, one_mul] at hmul
    exact hinj hmul

/-- **Initiality of `{O_{X^I}}`**: `unitFactorizationDAlgebra X` is initial in
`FactorizationDAlgebra X` (matching initiality of `ω_X` in `UnitalChiralAlgebra X`). -/
theorem unitFactorizationDAlgebra_initial {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) (B : FactorizationDAlgebra X) :
    Nonempty (Unique (unitFactorizationDAlgebra X ⟶ B)) := by
  have hsmulTmul : ∀ {A R M : Type u} [CommRing A] [CommRing R] [AddCommGroup M] [Module A M]
      (f : A →+* R) (b : R) (a : A) (x : M),
      pullbackTmul f b (a • x) = (b * f a) • pullbackTmul f 1 x := fun f b a x ↦ by
    change toRingAsModule f b ⊗ₜ[ _ ] (a • x) = toRingAsModule f ((b * f a) * 1) ⊗ₜ[ _ ] x
    rw [← TensorProduct.smul_tmul]; congr 1
    change f a * b = (b * f a) * 1; ring
  let sHom : ∀ C I, ((unitFactorizationDAlgebra X).stratum C I).carrier →ₗ[chartStratumRing C I]
      (B.stratum C I).carrier := fun C I ↦
    LinearMap.smulRight (LinearMap.id : chartStratumRing C I →ₗ[chartStratumRing C I]
      chartStratumRing C I) (B.stratumUnit C I)
  refine ⟨{
    default :=
      { curveHom := B.curveUnit
        stratumHom := sHom
        comm_conn := fun C I d r ↦ by
          let r0 : chartStratumRing C I := r
          change d r0 • B.stratumUnit C I = (B.stratum C I).conn d (r0 • B.stratumUnit C I)
          rw [(B.stratum C I).conn_leibniz, B.stratumUnit_conn, smul_zero, add_zero]
        comm_diag := fun C {I J} p b r ↦ by
          let r0 : chartStratumRing C I := r
          change sHom C J (pullbackSelfEquiv (chartDiagRingHom C p)
            (pullbackTmul (chartDiagRingHom C p) b r0)) =
            B.diagEquiv C p (pullbackTmul (chartDiagRingHom C p) b (r0 • B.stratumUnit C I))
          rw [pullbackSelfEquiv_tmul, hsmulTmul, LinearEquiv.map_smul, B.diagEquiv_stratumUnit]; rfl
        comm_unit := Category.id_comp B.curveUnit
        comm_stratumUnit := fun C I ↦ by
          change (1 : chartStratumRing C I) • B.stratumUnit C I = B.stratumUnit C I
          exact one_smul _ _
        comm_ptEquiv := fun C a r ↦ by
          let r0 : chartStratumRing C CategoryTheory.FinSetSurj.pt := r
          change B.curveUnit.app C (pullbackSelfEquiv (chartPtRingHom C)
            (pullbackTmul (chartPtRingHom C) a r0)) =
            B.ptEquiv C (pullbackTmul (chartPtRingHom C) a
              (r0 • B.stratumUnit C CategoryTheory.FinSetSurj.pt))
          have ha : ((a * chartPtRingHom C r0 : C.Ring) :
              (ChiralAlgebra.unitLeftDModule X).sections C) =
              (a * chartPtRingHom C r0) • unitSectionOne X C := (mul_one _).symm
          rw [pullbackSelfEquiv_tmul, ha, LinearMap.map_smul, hsmulTmul, LinearEquiv.map_smul,
            B.ptEquiv_stratumUnit]
        comm_stratumRes := fun {C1 C2} h I b r ↦ by
          let r0 : chartStratumRing C2 I := r
          change sHom C1 I (pullbackSelfEquiv (chartRefinementStratumRingHom h I)
            (pullbackTmul (chartRefinementStratumRingHom h I) b r0)) =
            B.stratumResEquiv h I
              (pullbackTmul (chartRefinementStratumRingHom h I) b (r0 • B.stratumUnit C2 I))
          rw [pullbackSelfEquiv_tmul, hsmulTmul, LinearEquiv.map_smul,
            B.stratumResEquiv_stratumUnit]; rfl
        comm_ranFactor := fun C {I J} p u r ↦ by
          let r0 : chartStratumRing C I := r
          have hr : r = r0 • (unitFactorizationDAlgebra X).stratumUnit C I := (mul_one r0).symm
          conv_lhs =>
            rw [hr, hsmulTmul, LinearEquiv.map_smul,
              (unitFactorizationDAlgebra X).ranFactorEquiv_stratumUnit, LinearMap.map_smul,
              pullbackMap_tmul]
          change _ = B.ranFactorEquiv C p
            (pullbackTmul (chartDisjointRingHom C p) u (r0 • B.stratumUnit C I))
          rw [hsmulTmul, LinearEquiv.map_smul, B.ranFactorEquiv_stratumUnit]
          congr 2; rw [chartExternalBoxMap_tprod]
          congr 1; funext j; rw [pullbackMap_tmul]
          change pullbackTmul (chartFiberProjRingHom C p j) 1
            ((1 : chartStratumRing C (surjFiber p j)) • B.stratumUnit C (surjFiber p j)) = _
          rw [one_smul] }
    uniq := fun f ↦ by
      apply FactorizationDAlgebra.hom_ext
      · exact (Category.id_comp _).symm.trans f.comm_unit
      · funext C I; apply LinearMap.ext; intro r
        let r0 : chartStratumRing C I := r
        have hr : r = r0 • (unitFactorizationDAlgebra X).stratumUnit C I := (mul_one r0).symm
        conv_lhs => rw [hr]
        exact ((f.stratumHom C I).map_smul r0 _).trans
          (congrArg (r0 • ·) (f.comm_stratumUnit C I)) }⟩

/-- Degree-zero Ran chiral homology `C^{ch}_0(X, B)` over an étale chart `C`. -/
noncomputable def chiralHomology {k : Type u} [Field k] [CharZero k] (X : SmoothCurve k)
    (B : FactorizationDAlgebra X) (C : X.EtaleCoordChart) : ModuleCat.{u} k :=
  let F0 := CategoryTheory.FinSetSurj.Skeleton.incl.{0, 0}
  Limits.colimit <|
    { obj := fun I : CategoryTheory.FinSetSurj.Skeleton.{0} ↦
        ModuleCat.of k (B.stratum C (F0.obj I)).carrier
      map := fun {I J} p ↦
        ModuleCat.ofHom
          { toFun := fun m ↦
              B.diagEquiv C (F0.map p) (pullbackTmul (chartDiagRingHom C (F0.map p)) 1 m)
            map_add' := fun x y ↦ by rw [pullbackTmul_add, map_add]
            map_smul' := fun r m ↦ by
              dsimp; let f := chartDiagRingHom C (F0.map p)
              have hr : pullbackTmul f 1 (r • m) =
                  (algebraMap k (chartStratumRing C (F0.obj J)) r) • pullbackTmul f 1 m := by
                change toRingAsModule f 1 ⊗ₜ[chartStratumRing C (F0.obj I)] (r • m) = _
                rw [← IsScalarTower.algebraMap_smul (chartStratumRing C (F0.obj I)) r m,
                  ← TensorProduct.smul_tmul]
                congr 1; change f (algebraMap k _ r) * 1 = algebraMap k _ r * 1
                rw [show f (algebraMap k _ r) = algebraMap k _ r from
                  chartRelConfigDiag_algebraMap C (F0.map p) r]
              rw [hr, LinearEquiv.map_smul,
                IsScalarTower.algebraMap_smul (chartStratumRing C (F0.obj J))] }
      map_id := fun I ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦ by
        dsimp
        have hdiag : ∀ (p0 : F0.obj I ⟶ F0.obj I), p0 = 𝟙 (F0.obj I) →
            B.diagEquiv C p0 (pullbackTmul (chartDiagRingHom C p0) 1 m) = m := by
          rintro _ rfl; exact (B.diagEquiv_id C (F0.obj I) 1 m).trans (one_smul _ m)
        exact hdiag (F0.map (𝟙 I)) (CategoryTheory.Functor.map_id F0 I)
      map_comp := fun {I J K} p1 p2 ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦ by
        dsimp
        have hcomp : ∀ (p12 : F0.obj I ⟶ F0.obj K), p12 = F0.map p1 ≫ F0.map p2 →
            B.diagEquiv C p12 (pullbackTmul (chartDiagRingHom C p12) 1 m) =
              B.diagEquiv C (F0.map p2) (pullbackTmul (chartDiagRingHom C (F0.map p2)) 1
                (B.diagEquiv C (F0.map p1)
                  (pullbackTmul (chartDiagRingHom C (F0.map p1)) 1 m))) := by
          rintro _ rfl; exact B.diagEquiv_comp C (F0.map p1) (F0.map p2) 1 m
        exact hcomp (F0.map (p1 ≫ p2)) (CategoryTheory.Functor.map_comp F0 p1 p2) }

/-- **Sharpness of Diagonal Torsion-Freeness (`torsionFree_disjoint`)**: on
`(𝔸¹_k)^2 = Spec k[t_0, t_1]` with off-diagonal locus `U = D(t_0 - t_1)`, the diagonal-supported
module `k[t_0, t_1] ⧸ (t_0 - t_1)` is nontrivial yet vanishes identically upon open restriction
`j^*` to `U`, refuting injectivity of `m ↦ 1 ⊗ₜ m` when diagonal-supported sections are allowed. -/
theorem exists_nontrivial_diagonalSupported_ker_away (k : Type u) [Field k] :
    let R := MvPolynomial (Fin 2) k
    let d : R := MvPolynomial.X 0 - MvPolynomial.X 1
    let T := R ⧸ Ideal.span ({d} : Set R)
    let L := Localization.Away d
    ∃ x : T, x ≠ 0 ∧ (1 : L) ⊗ₜ[R] x = (0 : L ⊗[R] T) := by
  intro R d T L
  refine ⟨Ideal.Quotient.mk (Ideal.span ({d} : Set R)) 1, ?_, ?_⟩
  · intro h0
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : k))) hq
    simp [d] at hev
  · obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (R := R) (S := L) d
    have hdx : d • (Ideal.Quotient.mk (Ideal.span ({d} : Set R)) 1) = 0 := by
      change Ideal.Quotient.mk (Ideal.span ({d} : Set R)) (d * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_singleton d)
    calc (1 : L) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span ({d} : Set R)) 1
        = (↑u⁻¹ * algebraMap R L d) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span ({d} : Set R)) 1 := by
            rw [← hu, Units.inv_mul]
      _ = (↑u⁻¹ : L) ⊗ₜ[R] (d • Ideal.Quotient.mk (Ideal.span ({d} : Set R)) 1) := by
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
      _ = 0 := by rw [hdx, tmul_zero]

end FactorizationAlgebra
end AlgebraicGeometry
