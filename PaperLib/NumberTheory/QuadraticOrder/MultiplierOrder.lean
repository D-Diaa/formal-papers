module

public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Lattice
public import TauCeti.FieldTheory.Minpoly.Primitive
public import TauCeti.NumberTheory.NumberField.Global.Orders.IdealClassMonoid

import TauCeti.NumberTheory.NumberField.Global.Orders.Lattice
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Basic
import TauCeti.RingTheory.IntegralOrder.LeftOrder
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Galois Conjugation, Multiplier Orders, and Picard Inversion in Quadratic Orders

Galois conjugation on quadratic number fields and induced involutive automorphisms on orders,
fractional ideals, ideal class monoids, and Picard groups; multiplier overorders and scalar
restriction of fractional ideals; and the primitive quadratic polynomial formula for multiplier
orders, explicit inverses, conjugate ideal products, and inversion on $\mathrm{Pic}(\mathcal{O})$.

## Main declarations

- `TauCeti.GlobalNumberFields.quadraticFieldConj`, `NumberFieldOrder.Hom.mapIdealClassMonoid`,
  `NumberFieldOrder.conjHom`, `NumberFieldOrder.orderConj`, `NumberFieldOrder.fractionalIdealConj`,
  `NumberFieldOrder.picConj`, `IdealClassMonoid.conj`: quadratic conjugation and induced actions.
- `TauCeti.GlobalNumberFields.NumberFieldOrder.multiplierOrder`,
  `NumberFieldOrder.restrictFractionalIdeal`, `IdealClassMonoid.multiplierOrder`: multiplier
  overorders and scalar restriction of fractional ideals.
- `TauCeti.GlobalNumberFields.NumberFieldOrder.exists_zspan_pair_of_finrank_eq_two`,
  `NumberFieldOrder.multiplierOrder_and_mul_conj_of_zspan_pair`,
  `NumberFieldOrder.inv_mapFractionalIdeal_multiplierOrder`,
  `NumberFieldOrder.isUnit_mapFractionalIdeal_multiplierOrder`,
  `NumberFieldOrder.isUnit_iff_multiplierOrder_eq_self`,
  `NumberFieldOrder.exists_rat_pos_mul_fractionalIdealConj_of_isUnit`,
  `NumberFieldOrder.picConj_apply_eq_inv`, `NumberFieldOrder.picConj_apply_eq_self_iff`: primitive
  polynomial formula, explicit inverse over $\mathcal{O}(I)$, Picard inversion, and $2$-torsion.
-/

public section
noncomputable section

open FractionalIdeal
open scoped _root_.NumberField nonZeroDivisors

/-! ### 1. Galois Conjugation on Quadratic Fields, Orders, Fractional Ideals, ICM, and Pic -/

namespace TauCeti.GlobalNumberFields

section FieldConj

variable {K : Type*} [Field K] [NumberField K]

/-- Every $\mathbb{Q}$-automorphism of a quadratic number field has order dividing $2$. -/
theorem algEquiv_apply_self_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    (σ : K ≃ₐ[ℚ] K) (x : K) : σ (σ x) = x :=
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  AlgEquiv.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ K σ) x

/-- Canonical nontrivial $\mathbb{Q}$-automorphism $\sigma(x) = \mathrm{Tr}_{K/\mathbb{Q}}(x) - x$
of a quadratic number field $K$. -/
def quadraticFieldConj (hK : Module.finrank ℚ K = 2) : K ≃ₐ[ℚ] K :=
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hex : ∃ σ : K ≃ₐ[ℚ] K, ∀ x, algebraMap ℚ K (Algebra.trace ℚ K x) - x = σ x :=
    let ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ K
    ⟨σ, fun x ↦ by
      rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add ℚ K hσ x, add_sub_cancel_left]⟩
  have hinv (x : K) : algebraMap ℚ K (Algebra.trace ℚ K
      (algebraMap ℚ K (Algebra.trace ℚ K x) - x)) -
      (algebraMap ℚ K (Algebra.trace ℚ K x) - x) = x := by
    obtain ⟨σ, hσ⟩ := hex; rw [hσ, hσ]; exact algEquiv_apply_self_of_finrank_eq_two hK σ x
  { toFun x := algebraMap ℚ K (Algebra.trace ℚ K x) - x
    invFun x := algebraMap ℚ K (Algebra.trace ℚ K x) - x
    left_inv := hinv, right_inv := hinv
    map_mul' x y := by obtain ⟨σ, hσ⟩ := hex; rw [hσ, hσ, hσ, map_mul]
    map_add' x y := by obtain ⟨σ, hσ⟩ := hex; rw [hσ, hσ, hσ, map_add]
    commutes' q := by obtain ⟨σ, hσ⟩ := hex; rw [hσ, σ.commutes] }

/-- Definitional formula `quadraticFieldConj hK x = Tr_{K/ℚ}(x) - x`. -/
theorem quadraticFieldConj_def (hK : Module.finrank ℚ K = 2) (x : K) :
    quadraticFieldConj hK x = algebraMap ℚ K (Algebra.trace ℚ K x) - x := by rfl

/-- The inverse of `quadraticFieldConj hK` is itself. -/
@[simp] theorem quadraticFieldConj_symm (hK : Module.finrank ℚ K = 2) :
    (quadraticFieldConj hK).symm = quadraticFieldConj hK := by ext x; rfl

/-- Every nontrivial $\mathbb{Q}$-automorphism of a quadratic field equals `quadraticFieldConj`. -/
theorem algEquiv_eq_quadraticFieldConj_of_ne_one (hK : Module.finrank ℚ K = 2)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) : σ = quadraticFieldConj hK := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  ext x; rw [quadraticFieldConj_def,
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add ℚ K hσ x, add_sub_cancel_left]

/-- `quadraticFieldConj` is a nontrivial automorphism ($\sigma \neq \mathrm{id}_K$). -/
theorem quadraticFieldConj_ne_one (hK : Module.finrank ℚ K = 2) : quadraticFieldConj hK ≠ 1 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ K
  rwa [algEquiv_eq_quadraticFieldConj_of_ne_one hK hσ] at hσ

/-- `quadraticFieldConj` is involutive ($\sigma(\sigma(x)) = x$). -/
theorem quadraticFieldConj_involutive (hK : Module.finrank ℚ K = 2) :
    Function.Involutive (quadraticFieldConj hK) :=
  algEquiv_apply_self_of_finrank_eq_two hK (quadraticFieldConj hK)

/-- Applying `quadraticFieldConj hK` twice yields the original element. -/
@[simp] theorem quadraticFieldConj_apply_self (hK : Module.finrank ℚ K = 2) (x : K) :
    quadraticFieldConj hK (quadraticFieldConj hK x) = x := quadraticFieldConj_involutive hK x

/-- Product with `quadraticFieldConj` equals the $\mathbb{Q}$-norm embedded in $K$. -/
theorem mul_quadraticFieldConj (hK : Module.finrank ℚ K = 2) (x : K) :
    x * quadraticFieldConj hK x = algebraMap ℚ K (Algebra.norm ℚ x) :=
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  (Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K (quadraticFieldConj_ne_one hK) x).symm

end FieldConj

namespace NumberFieldOrder

namespace Hom

section FunctorialityICM

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M] {O : NumberFieldOrder K} {O' : NumberFieldOrder L}
  {O'' : NumberFieldOrder M}

/-- Extending a nonzero fractional ideal along an order morphism yields a nonzero ideal. -/
theorem mapFractionalIdeal_ne_zero (f : Hom O O')
    {I : FractionalIdeal O.toSubalgebra⁰ K} (hI : I ≠ 0) : f.mapFractionalIdeal I ≠ 0 := by
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (coeToSubmodule_ne_bot.mpr hI)
  intro h0; have hmem : f x ∈ f.mapFractionalIdeal I := f.map_mem_mapFractionalIdeal hxI
  rw [h0, mem_zero_iff] at hmem; exact hx0 ((map_eq_zero f.fieldHom).mp hmem)

/-- Action of an order morphism on the monoid of nonzero fractional ideals. -/
def mapNonzeroFractionalIdeals (f : Hom O O') :
    O.nonzeroFractionalIdeals →* O'.nonzeroFractionalIdeals where
  toFun I := ⟨f.mapFractionalIdeal I.1, mem_nonZeroDivisors_of_ne_zero
    (f.mapFractionalIdeal_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp I.2))⟩
  map_one' := Subtype.ext (RingHom.map_one f.mapFractionalIdeal)
  map_mul' I J := Subtype.ext (RingHom.map_mul f.mapFractionalIdeal I.1 J.1)

/-- The underlying fractional ideal of `f.mapNonzeroFractionalIdeals I` is `f.mapFractionalIdeal I`.
-/
@[simp] theorem coe_mapNonzeroFractionalIdeals (f : Hom O O') (I : O.nonzeroFractionalIdeals) :
    (f.mapNonzeroFractionalIdeals I : FractionalIdeal O'.toSubalgebra⁰ L) =
      f.mapFractionalIdeal I.1 := by rfl

/-- Functorial monoid homomorphism on ideal class monoids induced by a morphism of orders. -/
def mapIdealClassMonoid (f : Hom O O') : IdealClassMonoid O →* IdealClassMonoid O' :=
  IdealClassMonoid.lift O ((IdealClassMonoid.mk O').comp f.mapNonzeroFractionalIdeals)
    fun I J hIJ ↦ by
      rw [Con.ker_rel, MonoidHom.comp_apply, MonoidHom.comp_apply,
        IdealClassMonoid.mk_eq_mk_iff O']
      obtain ⟨x, hx⟩ := O.homothetyCon_iff.mp hIJ
      refine ⟨Units.map f.fieldHom.toMonoidHom x, ?_⟩
      rw [coe_mapNonzeroFractionalIdeals, coe_mapNonzeroFractionalIdeals, ← hx,
        RingHom.map_mul f.mapFractionalIdeal, f.mapFractionalIdeal_spanSingleton]; rfl

/-- Evaluating `f.mapIdealClassMonoid` on the class of `I` yields the class of
`f.mapNonzeroFractionalIdeals I`. -/
@[simp] theorem mapIdealClassMonoid_mk (f : Hom O O') (I : O.nonzeroFractionalIdeals) :
    f.mapIdealClassMonoid (IdealClassMonoid.mk O I) =
      IdealClassMonoid.mk O' (f.mapNonzeroFractionalIdeals I) := IdealClassMonoid.lift_mk _ _ _ I

/-- The identity order morphism induces the identity homomorphism on `IdealClassMonoid O`. -/
@[simp] theorem mapIdealClassMonoid_id (O : NumberFieldOrder K) :
    (Hom.id O).mapIdealClassMonoid = MonoidHom.id (IdealClassMonoid O) :=
  MonoidHom.ext fun c ↦ IdealClassMonoid.induction_on O c fun I ↦ by
    rw [mapIdealClassMonoid_mk]; exact congrArg (IdealClassMonoid.mk O) (Subtype.ext (by simp))

/-- Extension on ideal class monoids respects composition of order morphisms. -/
theorem mapIdealClassMonoid_comp (g : Hom O' O'') (f : Hom O O') :
    (g.comp f).mapIdealClassMonoid = g.mapIdealClassMonoid.comp f.mapIdealClassMonoid :=
  MonoidHom.ext fun c ↦ IdealClassMonoid.induction_on O c fun I ↦ by
    simp only [mapIdealClassMonoid_mk, MonoidHom.comp_apply]
    exact congrArg (IdealClassMonoid.mk O'') (Subtype.ext (by simp [mapFractionalIdeal_comp]))

end FunctorialityICM

end Hom

section QuadraticConj

variable {K : Type*} [Field K] [NumberField K]

/-- Every $\mathbb{Q}$-automorphism of a quadratic field preserves every order in $K$. -/
@[simp] theorem mem_toSubalgebra_algEquiv_iff (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (σ : K ≃ₐ[ℚ] K) {x : K} :
    σ x ∈ O.toSubalgebra ↔ x ∈ O.toSubalgebra := by
  conv_lhs => rw [eq_intAddMulOrder_index hK O]
  conv_rhs => rw [eq_intAddMulOrder_index hK O]
  exact map_mem_intAddMulOrder_iff σ.toRingEquiv

/-- Galois conjugation on a quadratic order $\mathcal{O}$ packaged as `Hom O O`. -/
def conjHom (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) (σ : K ≃ₐ[ℚ] K) : Hom O O where
  fieldHom := σ.toRingHom
  map_mem' {_} hx := (mem_toSubalgebra_algEquiv_iff hK O σ).mpr hx

/-- Applying `conjHom hK O σ` to `x : K` yields `σ x`. -/
@[simp] theorem conjHom_apply (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) (x : K) : conjHom hK O σ x = σ x := by rfl

/-- Composing `conjHom hK O σ` with itself gives `Hom.id O`. -/
@[simp] theorem conjHom_comp_self (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : (conjHom hK O σ).comp (conjHom hK O σ) = Hom.id O := Hom.ext fun x ↦ by
  rw [Hom.comp_apply, conjHom_apply, conjHom_apply, Hom.id_apply]
  exact algEquiv_apply_self_of_finrank_eq_two hK σ x

/-- The trivial automorphism induces `Hom.id O` under `conjHom`. -/
@[simp] theorem conjHom_one (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) :
    conjHom hK O 1 = Hom.id O :=
  Hom.ext fun x ↦ by rw [conjHom_apply, AlgEquiv.one_apply, Hom.id_apply]

/-- Involutive ring automorphism of $\mathcal{O}$ induced by $\sigma$. -/
def orderConj (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : O.toSubalgebra ≃+* O.toSubalgebra :=
  RingEquiv.ofRingHom (conjHom hK O σ).toOrderHom (conjHom hK O σ).toOrderHom
    (by rw [← Hom.toOrderHom_comp, conjHom_comp_self, Hom.toOrderHom_id])
    (by rw [← Hom.toOrderHom_comp, conjHom_comp_self, Hom.toOrderHom_id])

/-- Coercing `orderConj hK O σ x` to `K` agrees with `σ x`. -/
@[simp] theorem coe_orderConj_apply (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) (x : O.toSubalgebra) : (orderConj hK O σ x : K) = σ x :=
  (conjHom hK O σ).toOrderHom_apply x

/-- The inverse of `orderConj hK O σ` is itself. -/
@[simp] theorem orderConj_symm (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : (orderConj hK O σ).symm = orderConj hK O σ := by
  ext x : 2; exact ((conjHom hK O σ).toOrderHom_apply x).trans (coe_orderConj_apply hK O σ x).symm

/-- `orderConj` is involutive on $\mathcal{O}$. -/
theorem orderConj_involutive (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : Function.Involutive (orderConj hK O σ) := fun x ↦ Subtype.ext <| by
  simp only [coe_orderConj_apply]; exact algEquiv_apply_self_of_finrank_eq_two hK σ x.1

/-- Applying `orderConj hK O σ` twice yields the original element. -/
@[simp] theorem orderConj_apply_self (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) (x : O.toSubalgebra) : orderConj hK O σ (orderConj hK O σ x) = x :=
  orderConj_involutive hK O σ x

/-- The trivial automorphism induces `RingEquiv.refl O.toSubalgebra` under `orderConj`. -/
@[simp] theorem orderConj_one (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) :
    orderConj hK O 1 = RingEquiv.refl O.toSubalgebra := by
  ext x : 2; rw [coe_orderConj_apply, AlgEquiv.one_apply, RingEquiv.refl_apply]

/-- Involutive semiring isomorphism on fractional $\mathcal{O}$-ideals induced by $\sigma$. -/
def fractionalIdealConj (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : FractionalIdeal O.toSubalgebra⁰ K ≃+* FractionalIdeal O.toSubalgebra⁰ K :=
  RingEquiv.ofRingHom (conjHom hK O σ).mapFractionalIdeal (conjHom hK O σ).mapFractionalIdeal
    (by rw [← Hom.mapFractionalIdeal_comp, conjHom_comp_self, Hom.mapFractionalIdeal_id])
    (by rw [← Hom.mapFractionalIdeal_comp, conjHom_comp_self, Hom.mapFractionalIdeal_id])

/-- Definitional unfolding of `fractionalIdealConj hK O σ I`. -/
theorem fractionalIdealConj_def (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) (I : FractionalIdeal O.toSubalgebra⁰ K) :
    fractionalIdealConj hK O σ I = (conjHom hK O σ).mapFractionalIdeal I := by rfl

/-- The inverse of `fractionalIdealConj hK O σ` is itself. -/
@[simp] theorem fractionalIdealConj_symm (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : (fractionalIdealConj hK O σ).symm = fractionalIdealConj hK O σ :=
  by ext I; rfl

/-- `fractionalIdealConj` is involutive on fractional $\mathcal{O}$-ideals. -/
theorem fractionalIdealConj_involutive (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : Function.Involutive (fractionalIdealConj hK O σ) := fun I ↦
  (fractionalIdealConj_symm hK O σ) ▸ (fractionalIdealConj hK O σ).symm_apply_apply I

/-- Applying `fractionalIdealConj hK O σ` twice yields the original fractional ideal. -/
@[simp] theorem fractionalIdealConj_apply_self (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (σ : K ≃ₐ[ℚ] K) (I : FractionalIdeal O.toSubalgebra⁰ K) :
    fractionalIdealConj hK O σ (fractionalIdealConj hK O σ I) = I :=
  fractionalIdealConj_involutive hK O σ I

/-- Membership criterion for `fractionalIdealConj hK O σ I`: `x ∈ σ(I) ↔ σ x ∈ I`. -/
@[simp, grind =] theorem mem_fractionalIdealConj_iff (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (σ : K ≃ₐ[ℚ] K) (I : FractionalIdeal O.toSubalgebra⁰ K) {x : K} :
    x ∈ fractionalIdealConj hK O σ I ↔ σ x ∈ I := by
  rw [fractionalIdealConj_def, Hom.mem_mapFractionalIdeal_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦
    Submodule.subset_span ⟨σ x, hx, algEquiv_apply_self_of_finrank_eq_two hK σ x⟩⟩
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨_, hz, rfl⟩ := hy; rwa [conjHom_apply, algEquiv_apply_self_of_finrank_eq_two hK σ]
  | zero => rw [map_zero]; exact zero_mem I
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact (I : Submodule O.toSubalgebra K).add_mem h₁ h₂
  | smul a _ _ hy =>
    have ha : σ a.1 ∈ O.toSubalgebra := (mem_toSubalgebra_algEquiv_iff hK O σ).mpr a.2
    simpa [Algebra.smul_def] using (I : Submodule O.toSubalgebra K).smul_mem ⟨σ a.1, ha⟩ hy

/-- The underlying set of `fractionalIdealConj hK O σ I` in `K` is the image `σ '' I`. -/
@[simp] theorem coe_fractionalIdealConj (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) (I : FractionalIdeal O.toSubalgebra⁰ K) :
    (fractionalIdealConj hK O σ I : Set K) = σ '' (I : Set K) := by
  ext x; rw [SetLike.mem_coe, mem_fractionalIdealConj_iff, Set.mem_image]
  exact ⟨fun hx ↦ ⟨σ x, hx, algEquiv_apply_self_of_finrank_eq_two hK σ x⟩,
    fun ⟨z, hz, hzx⟩ ↦ hzx ▸ (algEquiv_apply_self_of_finrank_eq_two hK σ z).symm ▸ hz⟩

/-- Conjugating a principal fractional ideal `(x)` yields `(σ x)`. -/
@[simp] theorem fractionalIdealConj_spanSingleton (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (σ : K ≃ₐ[ℚ] K) (x : K) :
    fractionalIdealConj hK O σ (spanSingleton O.toSubalgebra⁰ x) =
      spanSingleton O.toSubalgebra⁰ (σ x) := by
  rw [fractionalIdealConj_def, (conjHom hK O σ).mapFractionalIdeal_spanSingleton, conjHom_apply]

/-- The trivial automorphism induces the identity on fractional ideals under `fractionalIdealConj`.
-/
@[simp] theorem fractionalIdealConj_one_aut (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) :
    fractionalIdealConj hK O 1 = RingEquiv.refl (FractionalIdeal O.toSubalgebra⁰ K) :=
  by ext I x; simp

/-- Involutive group automorphism of $\mathrm{Pic}(\mathcal{O})$ induced by $\sigma$. -/
def picConj (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : Pic O ≃* Pic O :=
  MonoidHom.toMulEquiv (conjHom hK O σ).mapPic (conjHom hK O σ).mapPic
    (by rw [← Hom.mapPic_comp, conjHom_comp_self, Hom.mapPic_id])
    (by rw [← Hom.mapPic_comp, conjHom_comp_self, Hom.mapPic_id])

/-- Definitional unfolding of `picConj hK O σ c`. -/
theorem picConj_def (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) (σ : K ≃ₐ[ℚ] K)
    (c : Pic O) : picConj hK O σ c = (conjHom hK O σ).mapPic c := by rfl

/-- The inverse of `picConj hK O σ` is itself. -/
@[simp] theorem picConj_symm (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : (picConj hK O σ).symm = picConj hK O σ := by ext c; rfl

/-- `picConj` is involutive on $\mathrm{Pic}(\mathcal{O})$. -/
theorem picConj_involutive (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : Function.Involutive (picConj hK O σ) :=
  fun c ↦ (picConj_symm hK O σ) ▸ (picConj hK O σ).symm_apply_apply c

/-- Applying `picConj hK O σ` twice yields the original Picard class. -/
@[simp] theorem picConj_apply_self (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) (c : Pic O) : picConj hK O σ (picConj hK O σ c) = c :=
  picConj_involutive hK O σ c

/-- Evaluating `picConj hK O σ` on `O.mkPic I` yields the Picard class of the conjugate ideal. -/
@[simp] theorem picConj_mkPic (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) (I : O.invertibleProperFractionalIdeals) :
    picConj hK O σ (O.mkPic I) = O.mkPic ((conjHom hK O σ).mapInvertible I) :=
  (picConj_def hK O σ _).trans ((conjHom hK O σ).mapPic_mkPic I)

/-- The trivial automorphism induces `MulEquiv.refl (Pic O)` under `picConj`. -/
@[simp] theorem picConj_one_aut (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) :
    picConj hK O 1 = MulEquiv.refl (Pic O) := by
  ext c : 1; rw [picConj_def, conjHom_one, Hom.mapPic_id, MonoidHom.id_apply, MulEquiv.refl_apply]

end QuadraticConj

end NumberFieldOrder

namespace IdealClassMonoid

variable {K : Type*} [Field K] [NumberField K]

/-- Involutive monoid automorphism of $\mathrm{ICM}(\mathcal{O})$ induced by $\sigma$. -/
def conj (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : IdealClassMonoid O ≃* IdealClassMonoid O :=
  MonoidHom.toMulEquiv (NumberFieldOrder.conjHom hK O σ).mapIdealClassMonoid
    (NumberFieldOrder.conjHom hK O σ).mapIdealClassMonoid
    (by rw [← NumberFieldOrder.Hom.mapIdealClassMonoid_comp,
      NumberFieldOrder.conjHom_comp_self, NumberFieldOrder.Hom.mapIdealClassMonoid_id])
    (by rw [← NumberFieldOrder.Hom.mapIdealClassMonoid_comp,
      NumberFieldOrder.conjHom_comp_self, NumberFieldOrder.Hom.mapIdealClassMonoid_id])

/-- Definitional unfolding of `IdealClassMonoid.conj hK O σ c`. -/
theorem conj_def (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) (σ : K ≃ₐ[ℚ] K)
    (c : IdealClassMonoid O) :
    conj hK O σ c = (NumberFieldOrder.conjHom hK O σ).mapIdealClassMonoid c := by rfl

/-- The inverse of `IdealClassMonoid.conj hK O σ` is itself. -/
@[simp] theorem conj_symm (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : (conj hK O σ).symm = conj hK O σ := by ext c; rfl

/-- `IdealClassMonoid.conj` is involutive on $\mathrm{ICM}(\mathcal{O})$. -/
theorem conj_involutive (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) : Function.Involutive (conj hK O σ) :=
  fun c ↦ (conj_symm hK O σ) ▸ (conj hK O σ).symm_apply_apply c

/-- Applying `IdealClassMonoid.conj hK O σ` twice yields the original ideal class. -/
@[simp] theorem conj_apply_self (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) (c : IdealClassMonoid O) : conj hK O σ (conj hK O σ c) = c :=
  conj_involutive hK O σ c

/-- Evaluating `IdealClassMonoid.conj hK O σ` on `mk O I` yields the class of the conjugate ideal.
-/
@[simp] theorem conj_mk (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    (σ : K ≃ₐ[ℚ] K) (I : O.nonzeroFractionalIdeals) :
    conj hK O σ (mk O I) =
      mk O ((NumberFieldOrder.conjHom hK O σ).mapNonzeroFractionalIdeals I) :=
  (conj_def hK O σ _).trans ((NumberFieldOrder.conjHom hK O σ).mapIdealClassMonoid_mk I)

/-- The trivial automorphism induces `MulEquiv.refl (IdealClassMonoid O)` under `conj`. -/
@[simp] theorem conj_one_aut (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) :
    conj hK O 1 = MulEquiv.refl (IdealClassMonoid O) := by
  ext c : 1; rw [conj_def, NumberFieldOrder.conjHom_one,
    NumberFieldOrder.Hom.mapIdealClassMonoid_id, MonoidHom.id_apply, MulEquiv.refl_apply]

end IdealClassMonoid

/-! ### 2. Multiplier Orders and Scalar Restriction of Fractional Ideals -/

namespace NumberFieldOrder

section MultiplierOrder

variable {K : Type*} [Field K] [NumberField K]

/-- Multiplier ring $\mathcal{O}(I) = \{x \in K \mid x I \subseteq I\}$ of a nonzero fractional
$\mathcal{O}$-ideal $I \subseteq K$, packaged as `NumberFieldOrder K`. -/
def multiplierOrder (O : NumberFieldOrder K)
    (I : FractionalIdeal O.toSubalgebra⁰ K) (hI : I ≠ 0) : NumberFieldOrder K :=
  let M := (I : Submodule O.toSubalgebra K).restrictScalars ℤ
  have hfin : Module.Finite ℤ M := Module.Finite.equiv
    (((I : Submodule O.toSubalgebra K).restrictScalarsEquiv ℤ).restrictScalars ℤ).symm
  have : M.IsLattice ℚ := .of_fg ℚ (Module.Finite.iff_fg.mp hfin)
  have : M.IsFullLattice ℚ := ⟨span_rat_eq_top hI⟩
  have heq : subalgebraOfSubring (O.multiplierRing I) = M.leftOrder := by
    ext x; rw [mem_subalgebraOfSubring, O.mem_multiplierRing_iff, Submodule.mem_leftOrder_iff]; rfl
  { toSubalgebra := subalgebraOfSubring (O.multiplierRing I)
    finite := heq ▸ (Submodule.leftOrder_isOrder (F := ℚ) M).finite
    spans := heq ▸ (Submodule.leftOrder_isOrder (F := ℚ) M).span_eq_top }

/-- The underlying subring of `O.multiplierOrder I hI` is `O.multiplierRing I`. -/
@[simp] theorem toSubring_toSubalgebra_multiplierOrder (O : NumberFieldOrder K)
    (I : FractionalIdeal O.toSubalgebra⁰ K) (hI : I ≠ 0) :
    (O.multiplierOrder I hI).toSubalgebra.toSubring = O.multiplierRing I :=
  SetLike.ext fun _ ↦ mem_subalgebraOfSubring

/-- Membership criterion for `O.multiplierOrder I hI`: `x ∈ O(I) ↔ ∀ y ∈ I, x * y ∈ I`. -/
theorem mem_toSubalgebra_multiplierOrder_iff (O : NumberFieldOrder K)
    (I : FractionalIdeal O.toSubalgebra⁰ K) (hI : I ≠ 0) {x : K} :
    x ∈ (O.multiplierOrder I hI).toSubalgebra ↔ ∀ y ∈ I, x * y ∈ I :=
  mem_subalgebraOfSubring.trans (O.mem_multiplierRing_iff I x)

/-- Two orders in $K$ are equal if and only if their underlying subrings of $K$ coincide. -/
theorem toSubring_toSubalgebra_inj {O₁ O₂ : NumberFieldOrder K} :
    O₁.toSubalgebra.toSubring = O₂.toSubalgebra.toSubring ↔ O₁ = O₂ :=
  ⟨fun h ↦ ext (Subalgebra.ext fun x ↦ SetLike.ext_iff.mp h x), fun h ↦ h ▸ rfl⟩

/-- The multiplier order $\mathcal{O}(I)$ is an overorder of $\mathcal{O}$. -/
theorem le_multiplierOrder (O : NumberFieldOrder K)
    (I : FractionalIdeal O.toSubalgebra⁰ K) (hI : I ≠ 0) : O ≤ O.multiplierOrder I hI :=
  fun _ hx ↦ mem_subalgebraOfSubring.mpr (O.order_le_multiplierRing I hx)

/-- The multiplier order $\mathcal{O}(I)$ equals $\mathcal{O}$ if and only if $I$ is a proper
fractional $\mathcal{O}$-ideal. -/
@[simp] theorem multiplierOrder_eq_self_iff (O : NumberFieldOrder K)
    (I : FractionalIdeal O.toSubalgebra⁰ K) (hI : I ≠ 0) :
    O.multiplierOrder I hI = O ↔ O.IsProperFractionalIdeal I := by
  rw [← toSubring_toSubalgebra_inj, toSubring_toSubalgebra_multiplierOrder,
    O.isProperFractionalIdeal_def]

/-- Scaling a nonzero fractional ideal by $x \neq 0$ leaves its multiplier order unchanged. -/
theorem multiplierOrder_mul_spanSingleton (O : NumberFieldOrder K)
    (I : FractionalIdeal O.toSubalgebra⁰ K) (hI : I ≠ 0) {x : K} (hx : x ≠ 0) :
    O.multiplierOrder (I * spanSingleton O.toSubalgebra⁰ x)
      (mul_ne_zero hI (spanSingleton_ne_zero_iff.mpr hx)) = O.multiplierOrder I hI := by
  rw [← toSubring_toSubalgebra_inj, toSubring_toSubalgebra_multiplierOrder,
    toSubring_toSubalgebra_multiplierOrder, O.multiplierRing_mul_spanSingleton I hx]

/-- The multiplier order of the unit fractional ideal $1 = \mathcal{O}$ is $\mathcal{O}$. -/
@[simp] theorem multiplierOrder_one (O : NumberFieldOrder K) :
    O.multiplierOrder 1 one_ne_zero = O :=
  (O.multiplierOrder_eq_self_iff 1 one_ne_zero).mpr O.isProperFractionalIdeal_one

section Restrict

variable {O O' : NumberFieldOrder K} (h : O.toSubalgebra ≤ O'.toSubalgebra)

private def restrictFractionalIdealAux (J : FractionalIdeal O'.toSubalgebra⁰ K) :
    FractionalIdeal O.toSubalgebra⁰ K :=
  ⟨{ carrier := J, zero_mem' := (J : Submodule O'.toSubalgebra K).zero_mem,
     add_mem' := (J : Submodule O'.toSubalgebra K).add_mem,
     smul_mem' := fun r _ hx ↦ by
       simpa [Algebra.smul_def] using (J : Submodule O'.toSubalgebra K).smul_mem ⟨r.1, h r.2⟩ hx },
    isFractional_of_fg <| by
      obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp (Module.Finite.equiv
        (((J : Submodule O'.toSubalgebra K).restrictScalarsEquiv ℤ).restrictScalars ℤ).symm)
      refine ⟨s, le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) fun x hx ↦
        Submodule.span_subset_span ℤ O.toSubalgebra (s : Set K) (by rw [hs]; exact hx)⟩
      change x ∈ (J : Submodule O'.toSubalgebra K).restrictScalars ℤ
      rw [← hs]; exact Submodule.subset_span hx⟩

private theorem mem_restrictFractionalIdealAux_iff (J : FractionalIdeal O'.toSubalgebra⁰ K)
    {x : K} : x ∈ restrictFractionalIdealAux h J ↔ x ∈ J := Iff.rfl

/-- Scalar-forgetting non-unital semiring homomorphism on fractional ideals along
$\mathcal{O} \subseteq \mathcal{O}'$, preserving underlying subsets of $K$. -/
def restrictFractionalIdeal :
    FractionalIdeal O'.toSubalgebra⁰ K →ₙ+* FractionalIdeal O.toSubalgebra⁰ K where
  toFun := restrictFractionalIdealAux h
  map_zero' := by ext x; rw [mem_restrictFractionalIdealAux_iff, mem_zero_iff, mem_zero_iff]
  map_add' J₁ J₂ := by
    ext x; rw [mem_restrictFractionalIdealAux_iff, ← mem_coeToSubmodule, ← mem_coeToSubmodule,
      coeToSubmodule_add, coeToSubmodule_add,
      Submodule.add_eq_sup, Submodule.add_eq_sup, Submodule.mem_sup, Submodule.mem_sup]
    simp only [mem_coeToSubmodule, mem_restrictFractionalIdealAux_iff]
  map_mul' J₁ J₂ := le_antisymm
    (fun _ hz ↦ FractionalIdeal.mul_induction_on ((mem_restrictFractionalIdealAux_iff h _).mp hz)
      (fun _ hx _ hy ↦ mul_mem_mul hx hy) fun _ _ ha hb ↦
        ((restrictFractionalIdealAux h J₁ * restrictFractionalIdealAux h J₂ :
          FractionalIdeal O.toSubalgebra⁰ K) : Submodule O.toSubalgebra K).add_mem ha hb)
    (FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦ mul_mem_mul hx hy)

/-- Membership in `restrictFractionalIdeal h J` is identical to membership in `J`. -/
@[simp, grind =] theorem mem_restrictFractionalIdeal_iff (J : FractionalIdeal O'.toSubalgebra⁰ K)
    {x : K} : x ∈ restrictFractionalIdeal h J ↔ x ∈ J := by rfl

/-- The underlying set of `restrictFractionalIdeal h J` in `K` equals `(J : Set K)`. -/
@[simp] theorem coe_restrictFractionalIdeal (J : FractionalIdeal O'.toSubalgebra⁰ K) :
    (restrictFractionalIdeal h J : Set K) = (J : Set K) :=
  Set.ext fun _ ↦ mem_restrictFractionalIdeal_iff h J

/-- `restrictFractionalIdeal h` is injective because it preserves underlying subsets of $K$. -/
theorem restrictFractionalIdeal_injective : Function.Injective (restrictFractionalIdeal h) :=
  fun _ _ heq ↦ SetLike.ext fun x ↦ by
    simpa only [mem_restrictFractionalIdeal_iff] using SetLike.ext_iff.mp heq x

/-- `restrictFractionalIdeal h J` vanishes if and only if `J = 0`. -/
@[simp] theorem restrictFractionalIdeal_eq_zero_iff {J : FractionalIdeal O'.toSubalgebra⁰ K} :
    restrictFractionalIdeal h J = 0 ↔ J = 0 :=
  ⟨fun h0 ↦ restrictFractionalIdeal_injective h (h0.trans (map_zero _).symm),
    fun h0 ↦ h0 ▸ map_zero _⟩

/-- `restrictFractionalIdeal h` commutes with scaling by a principal fractional ideal `(x)`. -/
@[simp] theorem restrictFractionalIdeal_spanSingleton_mul (x : K)
    (J : FractionalIdeal O'.toSubalgebra⁰ K) :
    restrictFractionalIdeal h (spanSingleton O'.toSubalgebra⁰ x * J) =
      spanSingleton O.toSubalgebra⁰ x * restrictFractionalIdeal h J := by
  ext y; simp only [mem_restrictFractionalIdeal_iff, mem_singleton_mul]

/-- Scalar restriction along $\mathcal{O} \subseteq \mathcal{O}'$ preserves the multiplier ring. -/
@[simp] theorem multiplierRing_restrictFractionalIdeal (J : FractionalIdeal O'.toSubalgebra⁰ K) :
    O.multiplierRing (restrictFractionalIdeal h J) = O'.multiplierRing J := by
  ext x; simp only [mem_multiplierRing_iff, mem_restrictFractionalIdeal_iff]

/-- Scalar restriction along $\mathcal{O} \subseteq \mathcal{O}'$ preserves the multiplier order.
-/
@[simp] theorem multiplierOrder_restrictFractionalIdeal (J : FractionalIdeal O'.toSubalgebra⁰ K)
    (hJ : J ≠ 0) : O.multiplierOrder (restrictFractionalIdeal h J)
      ((restrictFractionalIdeal_eq_zero_iff h).not.mpr hJ) = O'.multiplierOrder J hJ := by
  rw [← toSubring_toSubalgebra_inj, toSubring_toSubalgebra_multiplierOrder,
    toSubring_toSubalgebra_multiplierOrder, multiplierRing_restrictFractionalIdeal]

/-- Extending the scalar restriction of a fractional $\mathcal{O}'$-ideal $J$ back to
$\mathcal{O}'$ recovers $J$. -/
@[simp] theorem mapFractionalIdeal_ofLE_restrictFractionalIdeal
    (J : FractionalIdeal O'.toSubalgebra⁰ K) :
    (Hom.ofLE h).mapFractionalIdeal (restrictFractionalIdeal h J) = J := by
  rw [← coeToSubmodule_inj, Hom.coe_mapFractionalIdeal, coe_restrictFractionalIdeal]
  simp only [Hom.ofLE_apply, Set.image_id']; exact Submodule.span_eq _

/-- Extending a fractional $\mathcal{O}$-ideal $I$ to an overorder $\mathcal{O}'$ leaves its
carrier set in $K$ unchanged if and only if $\mathcal{O}' \subseteq \mathcal{O}(I)$. -/
theorem coe_mapFractionalIdeal_ofLE_eq_iff (I : FractionalIdeal O.toSubalgebra⁰ K) :
    (((Hom.ofLE h).mapFractionalIdeal I : FractionalIdeal O'.toSubalgebra⁰ K) : Set K) =
      (I : Set K) ↔ O'.toSubalgebra.toSubring ≤ O.multiplierRing I := by
  refine ⟨fun hcoe x hx ↦ O.mem_multiplierRing_iff I x |>.mpr fun y hy ↦ ?_,
    fun hle ↦ Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · have hy' : y ∈ (Hom.ofLE h).mapFractionalIdeal I := by rwa [← SetLike.mem_coe, hcoe]
    rw [← SetLike.mem_coe, ← hcoe]
    simpa [Algebra.smul_def] using
      ((Hom.ofLE h).mapFractionalIdeal I : Submodule O'.toSubalgebra K).smul_mem ⟨x, hx⟩ hy'
  · rw [SetLike.mem_coe, Hom.mem_mapFractionalIdeal_iff] at hx
    induction hx using Submodule.span_induction with
    | mem _ hy => obtain ⟨z, hz, rfl⟩ := hy; simpa using hz
    | zero => exact zero_mem I
    | add _ _ _ _ h₁ h₂ => exact (I : Submodule O.toSubalgebra K).add_mem h₁ h₂
    | smul a y _ hy => exact (O.mem_multiplierRing_iff I a.1).mp (hle a.2) y hy
  · simpa [Hom.ofLE_apply] using (Hom.ofLE h).map_mem_mapFractionalIdeal hx

/-- Restricting the extension of $I$ along $\mathcal{O} \subseteq \mathcal{O}'$ recovers $I$
whenever $\mathcal{O}' \subseteq \mathcal{O}(I)$. -/
theorem restrictFractionalIdeal_mapFractionalIdeal_ofLE {I : FractionalIdeal O.toSubalgebra⁰ K}
    (hO' : O'.toSubalgebra.toSubring ≤ O.multiplierRing I) :
    restrictFractionalIdeal h ((Hom.ofLE h).mapFractionalIdeal I) = I :=
  SetLike.coe_injective <| (coe_restrictFractionalIdeal h _).trans
    ((coe_mapFractionalIdeal_ofLE_eq_iff h I).mpr hO')

end Restrict

/-- Extending any nonzero fractional $\mathcal{O}$-ideal $I$ to its multiplier order
$\mathcal{O}(I)$ produces a proper fractional $\mathcal{O}(I)$-ideal. -/
theorem isProperFractionalIdeal_mapFractionalIdeal_multiplierOrder (O : NumberFieldOrder K)
    (I : FractionalIdeal O.toSubalgebra⁰ K) (hI : I ≠ 0) :
    (O.multiplierOrder I hI).IsProperFractionalIdeal
      ((Hom.ofLE (O.le_multiplierOrder I hI)).mapFractionalIdeal I) := by
  have hmem (z : K) : z ∈ (Hom.ofLE (O.le_multiplierOrder I hI)).mapFractionalIdeal I ↔ z ∈ I := by
    rw [← SetLike.mem_coe, (coe_mapFractionalIdeal_ofLE_eq_iff _ I).mpr
      (O.toSubring_toSubalgebra_multiplierOrder I hI).le, SetLike.mem_coe]
  rw [isProperFractionalIdeal_def, O.toSubring_toSubalgebra_multiplierOrder I hI]
  ext x; simp only [mem_multiplierRing_iff, hmem]

/-- Galois conjugation leaves the multiplier ring of every fractional ideal invariant. -/
@[simp] theorem multiplierRing_fractionalIdealConj (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (σ : K ≃ₐ[ℚ] K) (I : FractionalIdeal O.toSubalgebra⁰ K) :
    O.multiplierRing (fractionalIdealConj hK O σ I) = O.multiplierRing I := by
  rcases eq_or_ne I 0 with rfl | hI; · simp
  ext x
  have hmem : x ∈ O.multiplierRing (fractionalIdealConj hK O σ I) ↔ σ x ∈ O.multiplierRing I := by
    simp only [mem_multiplierRing_iff, mem_fractionalIdealConj_iff]
    refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ by rw [map_mul]; exact hx (σ y) hy⟩
    simpa [map_mul, algEquiv_apply_self_of_finrank_eq_two hK σ] using
      hx (σ y) (by rwa [algEquiv_apply_self_of_finrank_eq_two hK σ])
  rw [hmem, ← toSubring_toSubalgebra_multiplierOrder O I hI, Subalgebra.mem_toSubring,
    Subalgebra.mem_toSubring, mem_toSubalgebra_algEquiv_iff hK]

/-- Galois conjugation leaves the multiplier order of every nonzero fractional ideal invariant. -/
@[simp] theorem multiplierOrder_fractionalIdealConj (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (σ : K ≃ₐ[ℚ] K) (I : FractionalIdeal O.toSubalgebra⁰ K) (hI : I ≠ 0) :
    O.multiplierOrder (fractionalIdealConj hK O σ I)
      ((map_ne_zero_iff (fractionalIdealConj hK O σ)
        (fractionalIdealConj hK O σ).injective).mpr hI) = O.multiplierOrder I hI := by
  rw [← toSubring_toSubalgebra_inj, toSubring_toSubalgebra_multiplierOrder,
    toSubring_toSubalgebra_multiplierOrder, multiplierRing_fractionalIdealConj]

end MultiplierOrder

end NumberFieldOrder

namespace IdealClassMonoid

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}

/-- The multiplier order $\mathcal{O}(c)$ of an ideal class $c \in \mathrm{ICM}(\mathcal{O})$,
well-defined up to $K^\times$-homothety. -/
def multiplierOrder (c : IdealClassMonoid O) : NumberFieldOrder K :=
  have hsub (I : O.nonzeroFractionalIdeals) : subalgebraOfSubring (mk O I).multiplierRing =
      (O.multiplierOrder I.1 (mem_nonZeroDivisors_iff_ne_zero.mp I.2)).toSubalgebra :=
    Subalgebra.ext fun _ ↦ mem_subalgebraOfSubring.trans
      (by rw [multiplierRing_mk, O.mem_multiplierRing_iff, O.mem_toSubalgebra_multiplierOrder_iff])
  { toSubalgebra := subalgebraOfSubring c.multiplierRing
    finite := induction_on O c fun I ↦
      hsub I ▸ (O.multiplierOrder I.1 (mem_nonZeroDivisors_iff_ne_zero.mp I.2)).finite
    spans := induction_on O c fun I ↦ congrArg (fun A : Subalgebra ℤ K ↦ (A : Set K)) (hsub I) ▸
      (O.multiplierOrder I.1 (mem_nonZeroDivisors_iff_ne_zero.mp I.2)).spans }

/-- The underlying subring of `c.multiplierOrder` is `c.multiplierRing`. -/
@[simp] theorem toSubring_toSubalgebra_multiplierOrder (c : IdealClassMonoid O) :
    c.multiplierOrder.toSubalgebra.toSubring = c.multiplierRing :=
  SetLike.ext fun _ ↦ mem_subalgebraOfSubring

/-- Membership in `c.multiplierOrder.toSubalgebra` is identical to membership in
`c.multiplierRing`. -/
@[simp, grind =] theorem mem_toSubalgebra_multiplierOrder_iff (c : IdealClassMonoid O) {x : K} :
    x ∈ c.multiplierOrder.toSubalgebra ↔ x ∈ c.multiplierRing := mem_subalgebraOfSubring

/-- The multiplier order of the class `mk O I` equals `O.multiplierOrder I`. -/
@[simp, grind =] theorem multiplierOrder_mk (I : O.nonzeroFractionalIdeals) :
    (mk O I).multiplierOrder =
      O.multiplierOrder I.1 (mem_nonZeroDivisors_iff_ne_zero.mp I.2) := by
  rw [← NumberFieldOrder.toSubring_toSubalgebra_inj, toSubring_toSubalgebra_multiplierOrder,
    multiplierRing_mk, O.toSubring_toSubalgebra_multiplierOrder]

/-- Two classes have equal multiplier orders if and only if they have equal multiplier rings. -/
theorem multiplierOrder_eq_iff_multiplierRing_eq {c : IdealClassMonoid O}
    {O' : NumberFieldOrder K} :
    c.multiplierOrder = O' ↔ c.multiplierRing = O'.toSubalgebra.toSubring := by
  rw [← NumberFieldOrder.toSubring_toSubalgebra_inj, toSubring_toSubalgebra_multiplierOrder]

/-- The multiplier order of any class in $\mathrm{ICM}(\mathcal{O})$ contains $\mathcal{O}$. -/
theorem le_multiplierOrder (c : IdealClassMonoid O) : O ≤ c.multiplierOrder :=
  induction_on O c fun I ↦ by
    rw [multiplierOrder_mk]; exact O.le_multiplierOrder I.1 (mem_nonZeroDivisors_iff_ne_zero.mp I.2)

/-- The multiplier order of a class $c \in \mathrm{ICM}(\mathcal{O})$ equals $\mathcal{O}$ if and
only if $c$ is proper. -/
@[simp] theorem multiplierOrder_eq_self_iff {c : IdealClassMonoid O} :
    c.multiplierOrder = O ↔ c.IsProper := by
  rw [multiplierOrder_eq_iff_multiplierRing_eq, isProper_def]

variable (O) in
/-- The multiplier order of the identity class in $\mathrm{ICM}(\mathcal{O})$ is $\mathcal{O}$.
-/
@[simp] theorem multiplierOrder_one : (1 : IdealClassMonoid O).multiplierOrder = O := by
  rw [multiplierOrder_eq_iff_multiplierRing_eq, ← map_one (mk O), multiplierRing_mk,
    Submonoid.coe_one, O.multiplierRing_one]

variable (O) in
/-- Galois conjugation leaves the multiplier order of every ideal class in
$\mathrm{ICM}(\mathcal{O})$ invariant. -/
@[simp] theorem multiplierOrder_conj (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K)
    (c : IdealClassMonoid O) : (conj hK O σ c).multiplierOrder = c.multiplierOrder :=
  induction_on O c fun I ↦ by
    rw [conj_mk, multiplierOrder_eq_iff_multiplierRing_eq, multiplierRing_mk,
      NumberFieldOrder.Hom.coe_mapNonzeroFractionalIdeals,
      ← NumberFieldOrder.fractionalIdealConj_def, O.multiplierRing_fractionalIdealConj,
      ← multiplierRing_mk, toSubring_toSubalgebra_multiplierOrder]

end IdealClassMonoid

/-! ### 3. Primitive Polynomial Formula, Conjugate Ideal Product, and Picard Inversion -/

namespace NumberFieldOrder

section PrimitivePolynomialAndConjugation

variable {K : Type*} [Field K] [NumberField K]

private theorem exists_bezout_of_isPrimitive_deg_two {P : Polynomial ℤ} (hprim : P.IsPrimitive)
    (hP_eq : P = Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0)) :
    ∃ u v w : ℤ, u * P.coeff 2 + v * P.coeff 1 + w * P.coeff 0 = 1 := by
  set g : ℤ := ((Int.gcd (P.coeff 2) (Int.gcd (P.coeff 1) (P.coeff 0)) : ℕ) : ℤ)
  obtain ⟨q₂, hq₂⟩ : g ∣ P.coeff 2 := Int.gcd_dvd_left _ _
  obtain ⟨q₁, hq₁⟩ : g ∣ P.coeff 1 := (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
  obtain ⟨q₀, hq₀⟩ : g ∣ P.coeff 0 := (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)
  have hg1 : g = 1 := (Int.isUnit_iff.mp (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim g
    ⟨Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀,
      by rw [hP_eq, hq₂, hq₁, hq₀]; simp only [map_mul]; ring⟩)).resolve_right
      fun hm1 ↦ by have : (0 : ℤ) ≤ g := Int.natCast_nonneg _; omega
  refine ⟨Int.gcdA (P.coeff 2) (Int.gcd (P.coeff 1) (P.coeff 0)),
    Int.gcdB (P.coeff 2) (Int.gcd (P.coeff 1) (P.coeff 0)) * Int.gcdA (P.coeff 1) (P.coeff 0),
    Int.gcdB (P.coeff 2) (Int.gcd (P.coeff 1) (P.coeff 0)) * Int.gcdB (P.coeff 1) (P.coeff 0), ?_⟩
  linear_combination -Int.gcd_eq_gcd_ab (P.coeff 2) (Int.gcd (P.coeff 1) (P.coeff 0)) -
    Int.gcdB (P.coeff 2) (Int.gcd (P.coeff 1) (P.coeff 0)) *
      Int.gcd_eq_gcd_ab (P.coeff 1) (P.coeff 0) + hg1

private theorem primitiveMinpoly_quadratic_relations (hK : Module.finrank ℚ K = 2)
    {τ : K} (hτ : τ ∉ Set.range (algebraMap ℚ K)) {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) :
    let P := TauCeti.primitiveMinpoly τ; let a := P.coeff 2; let b := P.coeff 1; let c := P.coeff 0
    0 < a ∧ P.natDegree = 2 ∧
      P = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c ∧
      (a : K) * τ ^ 2 + (b : K) * τ + (c : K) = 0 ∧
      (a : K) * (τ + σ τ) = -(b : K) ∧ (a : K) * (τ * σ τ) = (c : K) ∧
      (∃ u v w : ℤ, u * a + v * b + w * c = 1) := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hK
  have halg : IsAlgebraic ℚ τ := Algebra.IsAlgebraic.isAlgebraic τ
  set P := TauCeti.primitiveMinpoly τ
  have hdeg : P.natDegree = 2 := (TauCeti.natDegree_primitiveMinpoly τ).trans <| by
    have := hK ▸ minpoly.natDegree_le τ; have := minpoly.natDegree_pos halg.isIntegral
    have : (minpoly ℚ τ).natDegree ≠ 1 := fun h1 ↦ hτ (minpoly.natDegree_eq_one_iff.mp h1); omega
  have ha_pos : 0 < P.coeff 2 := by
    rw [show P.coeff 2 = P.leadingCoeff by rw [← P.coeff_natDegree, hdeg]]
    exact TauCeti.leadingCoeff_primitiveMinpoly_pos τ
  have haK : (P.coeff 2 : K) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
  have hP_eq : P = Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, hdeg]
    simp [Finset.sum_range_succ]; ring
  have haeval : (P.coeff 2 : K) * τ ^ 2 + (P.coeff 1 : K) * τ + (P.coeff 0 : K) = 0 := by
    have h0 : Polynomial.aeval τ P = 0 := TauCeti.aeval_primitiveMinpoly halg
    rw [hP_eq] at h0; simpa [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using h0
  have hrelQ : τ ^ 2 + algebraMap ℚ K ((P.coeff 1 : ℚ) / (P.coeff 2 : ℚ)) * τ +
      algebraMap ℚ K ((P.coeff 0 : ℚ) / (P.coeff 2 : ℚ)) = 0 := by
    apply mul_left_cancel₀ haK; simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast]
    field_simp; linear_combination haeval
  have hsum : (P.coeff 2 : K) * (τ + σ τ) = -(P.coeff 1 : K) := by
    rw [← Algebra.IsQuadraticExtension.algebraMap_trace_eq_add ℚ K hσ τ,
      Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero hτ hrelQ]
    simp only [eq_ratCast, Rat.cast_neg, Rat.cast_div, Rat.cast_intCast]; field_simp
  have hprod : (P.coeff 2 : K) * (τ * σ τ) = (P.coeff 0 : K) := by
    rw [← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K hσ τ,
      Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero hτ hrelQ]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast]; field_simp
  exact ⟨ha_pos, hdeg, hP_eq, haeval, hsum, hprod,
    exists_bezout_of_isPrimitive_deg_two (TauCeti.isPrimitive_primitiveMinpoly τ) hP_eq⟩

private theorem discr_of_zspan_one_generator (hK : Module.finrank ℚ K = 2)
    (M : NumberFieldOrder K) {θ : K} (hθ_notMem : θ ∉ Set.range (algebraMap ℚ K))
    (hspan : Subalgebra.toSubmodule M.toSubalgebra = Submodule.span ℤ {1, θ})
    {a b c : ℤ} (hrel : θ ^ 2 + (b : K) * θ + ((a * c : ℤ) : K) = 0) :
    M.discr = b ^ 2 - 4 * a * c := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hθM : θ ∈ M.toSubalgebra := by
    rw [← Subalgebra.mem_toSubmodule, hspan]; exact Submodule.subset_span (by simp)
  have hli_int : LinearIndependent ℤ ![(1 : M.toSubalgebra), ⟨θ, hθM⟩] := by
    rw [LinearIndependent.pair_iff]; intro m n hmn
    have h0 := (Fintype.linearIndependent_iff.mp
      ((TauCeti.linearIndependent_one_iff_notMem_range_algebraMap ℚ K).mpr hθ_notMem)) ![↑m, ↑n]
      (by simpa [Fin.sum_univ_two, Algebra.smul_def, zsmul_eq_mul] using congrArg Subtype.val hmn)
    exact ⟨Int.cast_injective (α := ℚ) (by simpa using h0 0),
      Int.cast_injective (α := ℚ) (by simpa using h0 1)⟩
  let g0 : M.toSubalgebra := 1; let g1 : M.toSubalgebra := ⟨θ, hθM⟩
  have hspanM : Submodule.span ℤ (Set.range ![g0, g1]) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.mp (by rw [← hspan]; exact z.2 : (z : K) ∈ _)
    have hz_eq : z = m • g0 + n • g1 := Subtype.ext <| by
      change (z : K) = m • 1 + n • θ; exact hmn.symm
    rw [hz_eq]; exact Submodule.add_mem _
      (Submodule.smul_mem _ m (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ n (Submodule.subset_span ⟨1, rfl⟩))
  let bM : Module.Basis (Fin 2) ℤ M.toSubalgebra := Module.Basis.mk hli_int hspanM.ge
  rw [← M.discr_eq_discr bM]; apply Int.cast_injective (α := ℚ)
  rw [← eq_intCast (algebraMap ℤ ℚ), ← Algebra.discr_localizationLocalization ℤ ℤ⁰ K bM]
  have hθ_relQ : θ ^ 2 + algebraMap ℚ K (b : ℚ) * θ + algebraMap ℚ K ((a * c : ℤ) : ℚ) = 0 := by
    simpa [eq_ratCast] using hrel
  have htrθ : Algebra.trace ℚ K θ = -(b : ℚ) :=
    Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero hθ_notMem hθ_relQ
  have hθ2 : θ * θ = algebraMap ℚ K (-(a * c : ℤ) : ℚ) + algebraMap ℚ K (-(b : ℚ)) * θ := by
    simp only [eq_ratCast, Rat.cast_neg, Rat.cast_intCast]; linear_combination hrel
  have htr1 : Algebra.trace ℚ K (1 : K) = 2 := by
    rw [← map_one (algebraMap ℚ K), Algebra.trace_algebraMap, hK]; norm_num
  have hbM0 : (bM.localizationLocalization ℚ ℤ⁰ K) 0 = 1 := by simp [bM, g0]
  have hbM1 : (bM.localizationLocalization ℚ ℤ⁰ K) 1 = θ := by simp [bM, g1]
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hbM0, hbM1, one_mul, mul_one]
  rw [htr1, hθ2, Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul, htrθ]
  push_cast; ring

/-- Every nonzero fractional $\mathcal{O}$-ideal $I$ in a quadratic number field $K$ admits a
$\mathbb{Z}$-basis $(\alpha, \beta)$ with $\alpha \neq 0$ and $\beta / \alpha \notin \mathbb{Q}$. -/
theorem exists_zspan_pair_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) {I : FractionalIdeal O.toSubalgebra⁰ K} (hI : I ≠ 0) :
    ∃ α β : K, α ≠ 0 ∧ β / α ∉ Set.range (algebraMap ℚ K) ∧
      (I : Submodule O.toSubalgebra K).restrictScalars ℤ = Submodule.span ℤ {α, β} := by
  let b := Module.finBasisOfFinrankEq ℤ I ((finrank_int_eq_finrank_rat hI).trans hK)
  have hα : (b 0 : K) ≠ 0 := fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  have hli : LinearIndependent ℚ (fun i : Fin 2 ↦ (b i : K)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' (((I : Submodule O.toSubalgebra K).restrictScalars ℤ).subtype)
        (Submodule.ker_subtype _))
  refine ⟨(b 0 : K), (b 1 : K), hα, fun ⟨q, hq⟩ ↦ ?_, SetLike.coe_injective ?_⟩
  · have hrel : (-q) • (b 0 : K) + (1 : ℚ) • (b 1 : K) = 0 := by
      rw [Algebra.smul_def, one_smul, map_neg, hq, neg_mul, div_mul_cancel₀ _ hα, neg_add_cancel]
    have hzero := (Fintype.linearIndependent_iff.mp hli) ![-q, 1]
      (by simpa [Fin.sum_univ_two] using hrel) 1
    norm_num at hzero
  · rw [Submodule.coe_restrictScalars, coeToSet_coeToSubmodule, ← span_int_range_basis b]
    congr 2; ext x; simp [Fin.exists_fin_two, eq_comm]

/-- Primitive polynomial formula for multiplier orders and conjugate ideal products: if a nonzero
fractional $\mathcal{O}$-ideal $I \subseteq K$ has $\mathbb{Z}$-basis $(\alpha, \beta)$ with
$\alpha \neq 0$, $\tau = \beta / \alpha \notin \mathbb{Q}$, and primitive minimal polynomial
$P = a X^2 + b X + c \in \mathbb{Z}[X]$ (`TauCeti.primitiveMinpoly τ`), then
$\mathcal{O}(I) = \mathbb{Z} + \mathbb{Z}(a \tau)$ of discriminant $b^2 - 4 a c$, and for any
nontrivial $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$, $I \cdot \sigma(I) =
(\mathrm{N}_{K/\mathbb{Q}}(\alpha) / a)\,\mathcal{O}(I)$. -/
theorem multiplierOrder_and_mul_conj_of_zspan_pair (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) {I : FractionalIdeal O.toSubalgebra⁰ K} (hI : I ≠ 0)
    {α β : K} (hα : α ≠ 0) (hτ : β / α ∉ Set.range (algebraMap ℚ K))
    (hspan : (I : Submodule O.toSubalgebra K).restrictScalars ℤ = Submodule.span ℤ {α, β})
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) :
    let P := TauCeti.primitiveMinpoly (β / α); let a := P.coeff 2; let b := P.coeff 1
    let c := P.coeff 0; let M := O.multiplierOrder I hI
    let I_M := (Hom.ofLE (O.le_multiplierOrder I hI)).mapFractionalIdeal I
    Subalgebra.toSubmodule M.toSubalgebra = Submodule.span ℤ {1, (a : K) * (β / α)} ∧
      M.discr = b ^ 2 - 4 * a * c ∧
      I_M * fractionalIdealConj hK M σ I_M =
        spanSingleton M.toSubalgebra⁰ (algebraMap ℚ K (Algebra.norm ℚ α / (a : ℚ))) := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  let τ := β / α; have hβ : β = α * τ := (mul_div_cancel₀ β hα).symm
  obtain ⟨ha, -, -, haeval, hsum, hprod, u, v, w, huvw⟩ :=
    primitiveMinpoly_quadratic_relations hK (τ := τ) hτ hσ
  set P := TauCeti.primitiveMinpoly τ; set a := P.coeff 2; set b := P.coeff 1; set c := P.coeff 0
  set M := O.multiplierOrder I hI; have haK : (a : K) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hmemI (z : K) : z ∈ I ↔ ∃ m n : ℤ, z = (m : K) * α + (n : K) * (α * τ) := by
    rw [← FractionalIdeal.mem_coeToSubmodule, ← Submodule.restrictScalars_mem ℤ, hspan,
      Submodule.mem_span_pair, hβ]; simp only [zsmul_eq_mul, eq_comm]
  have h1τ_li : LinearIndependent ℚ ![(1 : K), τ] :=
    (TauCeti.linearIndependent_one_iff_notMem_range_algebraMap ℚ K).mpr hτ
  have hM_span : Subalgebra.toSubmodule M.toSubalgebra = Submodule.span ℤ {1, (a : K) * τ} := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun x hx ↦ ?_)
    · rw [Subalgebra.mem_toSubmodule, O.mem_toSubalgebra_multiplierOrder_iff I hI] at hx
      obtain ⟨r, s, hrs⟩ := (hmemI (x * α)).mp (hx α ((hmemI α).mpr ⟨1, 0, by ring⟩))
      obtain ⟨m, n, hmn⟩ := (hmemI (x * (α * τ))).mp (hx (α * τ) ((hmemI _).mpr ⟨0, 1, by ring⟩))
      have hx_eq : x = (r : K) + (s : K) * τ := mul_right_cancel₀ hα (by linear_combination hrs)
      have hxτ_eq : x * τ = (m : K) + (n : K) * τ :=
        mul_right_cancel₀ hα (by linear_combination hmn)
      have hlin : (((a * m + c * s : ℤ) : ℚ)) • (1 : K) +
          (((a * n - a * r + b * s : ℤ) : ℚ)) • τ = 0 := by
        simp only [Algebra.smul_def, eq_ratCast, Rat.cast_intCast, mul_one]
        push_cast; linear_combination -(a : K) * hxτ_eq + (a : K) * τ * hx_eq + (s : K) * haeval
      have hli0 := (Fintype.linearIndependent_iff.mp h1τ_li)
        ![((a * m + c * s : ℤ) : ℚ), ((a * n - a * r + b * s : ℤ) : ℚ)]
        (by simpa [Fin.sum_univ_two] using hlin)
      have hcs : c * s = a * (-m) := by
        have h0 : ((a * m + c * s : ℤ) : ℚ) = 0 := hli0 0
        linarith [Int.cast_injective (α := ℚ) (h0.trans Int.cast_zero.symm)]
      have hbs : b * s = a * (r - n) := by
        have h1 : ((a * n - a * r + b * s : ℤ) : ℚ) = 0 := hli0 1
        linarith [Int.cast_injective (α := ℚ) (h1.trans Int.cast_zero.symm)]
      let k : ℤ := u * s + v * (r - n) - w * m
      have hs : s = a * k := by dsimp only [k]; linear_combination -s * huvw + v * hbs + w * hcs
      exact Submodule.mem_span_pair.mpr ⟨r, k, by
        simp only [zsmul_eq_mul, mul_one]; rw [hx_eq, hs]; push_cast; ring⟩
    · rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact M.toSubalgebra.one_mem
      · rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, Subalgebra.mem_toSubmodule,
          O.mem_toSubalgebra_multiplierOrder_iff I hI]
        intro y hy; obtain ⟨m, n, rfl⟩ := (hmemI y).mp hy
        exact (hmemI _).mpr ⟨-n * c, m * a - n * b, by
          push_cast; linear_combination (n : K) * α * haeval⟩
  have hθM : (a : K) * τ ∈ M.toSubalgebra := by
    rw [← Subalgebra.mem_toSubmodule, hM_span]; exact Submodule.subset_span (by simp)
  have hθ_notMem : (a : K) * τ ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, hq⟩; refine hτ ⟨q / (a : ℚ), ?_⟩
    simp only [eq_ratCast] at hq ⊢
    rw [Rat.cast_div, Rat.cast_intCast, hq, mul_div_cancel_left₀ _ haK]
  have hdiscr : M.discr = b ^ 2 - 4 * a * c := discr_of_zspan_one_generator hK M hθ_notMem hM_span
    (by push_cast; linear_combination (a : K) * haeval)
  set I_M := (Hom.ofLE (O.le_multiplierOrder I hI)).mapFractionalIdeal I
  have hmem_IM (z : K) : z ∈ I_M ↔ ∃ m n : ℤ, z = (m : K) * α + (n : K) * (α * τ) := by
    rw [← SetLike.mem_coe, (coe_mapFractionalIdeal_ofLE_eq_iff _ I).mpr
      (O.toSubring_toSubalgebra_multiplierOrder I hI).le, SetLike.mem_coe]; exact hmemI z
  let q : ℚ := Algebra.norm ℚ α / (a : ℚ)
  have hqK : algebraMap ℚ K q * (a : K) = α * σ α := by
    rw [(Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K hσ α).symm]
    simp only [q, eq_ratCast, Rat.cast_div, Rat.cast_intCast]; field_simp
  refine ⟨hM_span, hdiscr, le_antisymm (FractionalIdeal.mul_le.mpr fun x hx y hy ↦ ?_)
    (spanSingleton_le_iff_mem.mpr ?_)⟩
  · rw [mem_fractionalIdealConj_iff] at hy
    obtain ⟨m₁, n₁, rfl⟩ := (hmem_IM x).mp hx; obtain ⟨m₂, n₂, hy_eq⟩ := (hmem_IM (σ y)).mp hy
    have hy_val : y = (m₂ : K) * σ α + (n₂ : K) * (σ α * σ τ) := by
      simpa [algEquiv_apply_self_of_finrank_eq_two hK σ] using congrArg σ hy_eq
    rw [hy_val, mem_spanSingleton]
    let mc : ℤ := m₁ * m₂ * a - m₁ * n₂ * b + n₁ * n₂ * c; let nc : ℤ := n₁ * m₂ - m₁ * n₂
    refine ⟨⟨(mc : K) + (nc : K) * ((a : K) * τ),
      add_mem (M.toSubalgebra.intCast_mem _) (mul_mem (M.toSubalgebra.intCast_mem _) hθM)⟩, ?_⟩
    simp only [Algebra.smul_def]
    change ((mc : K) + (nc : K) * ((a : K) * τ)) * algebraMap ℚ K q = _
    dsimp only [mc, nc]; push_cast
    linear_combination
      ((m₁ : K) * m₂ + (m₁ : K) * n₂ * σ τ + (n₁ : K) * m₂ * τ + (n₁ : K) * n₂ * τ * σ τ) * hqK -
      algebraMap ℚ K q * (m₁ : K) * n₂ * hsum - algebraMap ℚ K q * (n₁ : K) * n₂ * hprod
  · have hα_mem : α ∈ I_M := (hmem_IM α).mpr ⟨1, 0, by ring⟩
    have hβ_mem : α * τ ∈ I_M := (hmem_IM (α * τ)).mpr ⟨0, 1, by ring⟩
    have hσα_mem : σ α ∈ fractionalIdealConj hK M σ I_M := by
      rwa [mem_fractionalIdealConj_iff, algEquiv_apply_self_of_finrank_eq_two hK σ]
    have hσβ_mem : σ α * σ τ ∈ fractionalIdealConj hK M σ I_M := by
      rwa [mem_fractionalIdealConj_iff, map_mul, algEquiv_apply_self_of_finrank_eq_two hK σ,
        algEquiv_apply_self_of_finrank_eq_two hK σ]
    let J_sub : Submodule M.toSubalgebra K := ↑(I_M * fractionalIdealConj hK M σ I_M)
    have hzsmul (n : ℤ) {z : K} (hz : z ∈ J_sub) : (n : K) * z ∈ J_sub := by
      simpa [Algebra.smul_def] using J_sub.smul_mem (n : M.toSubalgebra) hz
    have huvwK : (u : K) * a + v * b + w * c = 1 := by exact_mod_cast huvw
    have hcomb_eq : algebraMap ℚ K q = (u : K) * (α * σ α) +
        ((-v : ℤ) : K) * (α * (σ α * σ τ) + (α * τ) * σ α) +
        (w : K) * ((α * τ) * (σ α * σ τ)) := by
      push_cast; apply mul_right_cancel₀ haK
      linear_combination hqK - (α * σ α) * huvwK + (v : K) * (α * σ α) * hsum -
        (w : K) * (α * σ α) * hprod
    rw [hcomb_eq]; exact J_sub.add_mem (J_sub.add_mem (hzsmul u (mul_mem_mul hα_mem hσα_mem))
      (hzsmul (-v) (J_sub.add_mem (mul_mem_mul hα_mem hσβ_mem) (mul_mem_mul hβ_mem hσα_mem))))
      (hzsmul w (mul_mem_mul hβ_mem hσβ_mem))

/-- Explicit fractional $\mathcal{O}(I)$-ideal inverse $I_{\mathcal{O}(I)}^{-1} =
(a / \mathrm{N}_{K/\mathbb{Q}}(\alpha))\,\sigma(I)$ for $I = \mathbb{Z} \alpha + \mathbb{Z} \beta$
($\alpha \neq 0$, $\tau = \beta / \alpha \notin \mathbb{Q}$). -/
theorem inv_mapFractionalIdeal_multiplierOrder (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) {I : FractionalIdeal O.toSubalgebra⁰ K} (hI : I ≠ 0)
    {α β : K} (hα : α ≠ 0) (hτ : β / α ∉ Set.range (algebraMap ℚ K))
    (hspan : (I : Submodule O.toSubalgebra K).restrictScalars ℤ = Submodule.span ℤ {α, β})
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) :
    let a := (TauCeti.primitiveMinpoly (β / α)).coeff 2; let M := O.multiplierOrder I hI
    let I_M := (Hom.ofLE (O.le_multiplierOrder I hI)).mapFractionalIdeal I
    I_M⁻¹ = spanSingleton M.toSubalgebra⁰ (algebraMap ℚ K ((a : ℚ) / Algebra.norm ℚ α)) *
      fractionalIdealConj hK M σ I_M := by
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hK
  obtain ⟨-, -, hprod⟩ := multiplierOrder_and_mul_conj_of_zspan_pair hK O hI hα hτ hspan hσ
  have ha_pos : 0 < (TauCeti.primitiveMinpoly (β / α)).coeff 2 :=
    (primitiveMinpoly_quadratic_relations hK hτ hσ).1
  set a := (TauCeti.primitiveMinpoly (β / α)).coeff 2; set M := O.multiplierOrder I hI
  set I_M := (Hom.ofLE (O.le_multiplierOrder I hI)).mapFractionalIdeal I
  have hqK : algebraMap ℚ K (Algebra.norm ℚ α / (a : ℚ)) ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr
    (div_ne_zero (Algebra.norm_ne_zero_iff.mpr hα) (Int.cast_ne_zero.mpr ha_pos.ne'))
  refine (FractionalIdeal.right_inverse_eq K I_M _ ?_).symm
  calc I_M * (spanSingleton M.toSubalgebra⁰ (algebraMap ℚ K ((a : ℚ) / Algebra.norm ℚ α)) *
        fractionalIdealConj hK M σ I_M)
      = spanSingleton M.toSubalgebra⁰ (algebraMap ℚ K ((a : ℚ) / Algebra.norm ℚ α)) *
          spanSingleton M.toSubalgebra⁰ (algebraMap ℚ K (Algebra.norm ℚ α / (a : ℚ))) := by
        rw [← hprod]; ring
    _ = spanSingleton M.toSubalgebra⁰ ((algebraMap ℚ K (Algebra.norm ℚ α / (a : ℚ)))⁻¹ *
          algebraMap ℚ K (Algebra.norm ℚ α / (a : ℚ))) := by
        rw [← inv_div (Algebra.norm ℚ α) (a : ℚ), map_inv₀ (algebraMap ℚ K),
          ← map_mul (spanSingleton M.toSubalgebra⁰)]
    _ = 1 := by rw [inv_mul_cancel₀ hqK, map_one]

/-- Every nonzero fractional $\mathcal{O}$-ideal $I$ in a quadratic number field $K$ extends to an
invertible fractional ideal over its multiplier order $\mathcal{O}(I)$. -/
theorem isUnit_mapFractionalIdeal_multiplierOrder (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (I : FractionalIdeal O.toSubalgebra⁰ K) (hI : I ≠ 0) :
    IsUnit ((Hom.ofLE (O.le_multiplierOrder I hI)).mapFractionalIdeal I) :=
  (O.isProperFractionalIdeal_mapFractionalIdeal_multiplierOrder I hI).isUnit_of_finrank_eq_two hK

/-- A nonzero fractional $\mathcal{O}$-ideal $I$ in a quadratic number field $K$ is invertible over
$\mathcal{O}$ if and only if $\mathcal{O}(I) = \mathcal{O}$ ($I$ is proper over $\mathcal{O}$). -/
theorem isUnit_iff_multiplierOrder_eq_self (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) {I : FractionalIdeal O.toSubalgebra⁰ K} (hI : I ≠ 0) :
    IsUnit I ↔ O.multiplierOrder I hI = O := by
  rw [O.multiplierOrder_eq_self_iff I hI, O.isProperFractionalIdeal_iff_isUnit_of_finrank_eq_two hK]

/-- For any nonzero fractional $\mathcal{O}$-ideal $I$ and nontrivial $\sigma \in
\mathrm{Gal}(K/\mathbb{Q})$, $I \cdot \sigma(I) = q\,\mathcal{O}(I)$ over $\mathcal{O}(I)$ for some
$q > 0$. -/
theorem exists_rat_pos_mul_fractionalIdealConj_multiplierOrder (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1)
    {I : FractionalIdeal O.toSubalgebra⁰ K} (hI : I ≠ 0) :
    let M := O.multiplierOrder I hI
    let I_M := (Hom.ofLE (O.le_multiplierOrder I hI)).mapFractionalIdeal I
    ∃ q : ℚ, 0 < q ∧
      I_M * fractionalIdealConj hK M σ I_M = spanSingleton M.toSubalgebra⁰ (algebraMap ℚ K q) := by
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hK
  obtain ⟨α, β, hα, hτ, hspan⟩ := exists_zspan_pair_of_finrank_eq_two hK O hI
  obtain ⟨-, -, hprod⟩ := multiplierOrder_and_mul_conj_of_zspan_pair hK O hI hα hτ hspan hσ
  have ha_pos : 0 < (TauCeti.primitiveMinpoly (β / α)).coeff 2 :=
    (primitiveMinpoly_quadratic_relations hK hτ hσ).1
  let r : ℚ := Algebra.norm ℚ α / ((TauCeti.primitiveMinpoly (β / α)).coeff 2 : ℚ)
  have hr_ne : r ≠ 0 :=
    div_ne_zero (Algebra.norm_ne_zero_iff.mpr hα) (Int.cast_ne_zero.mpr ha_pos.ne')
  refine ⟨|r|, abs_pos.mpr hr_ne, hprod.trans ?_⟩
  rcases abs_choice r with hpos | hneg; · rw [hpos]
  rw [hneg, map_neg]
  have hrK : algebraMap ℚ K r ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hr_ne
  have hval := congrArg (fun z : (O.multiplierOrder I hI).invertibleProperFractionalIdeals ↦
    (z : FractionalIdeal (O.multiplierOrder I hI).toSubalgebra⁰ K))
    (FractionalIdeal.toPrincipalIdeal_neg (R := (O.multiplierOrder I hI).toSubalgebra)
      (Units.mk0 (algebraMap ℚ K r) hrK)).symm
  simpa only [coe_toPrincipalIdeal, Units.val_neg, Units.val_mk0] using hval

/-- For every invertible fractional $\mathcal{O}$-ideal $I$ in a quadratic field $K$ and nontrivial
$\sigma \in \mathrm{Gal}(K/\mathbb{Q})$, $I \cdot \sigma(I) = q \mathcal{O}$ for some $q > 0$. -/
theorem exists_rat_pos_mul_fractionalIdealConj_of_isUnit (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1)
    {I : FractionalIdeal O.toSubalgebra⁰ K} (hI : IsUnit I) :
    ∃ q : ℚ, 0 < q ∧
      I * fractionalIdealConj hK O σ I = spanSingleton O.toSubalgebra⁰ (algebraMap ℚ K q) := by
  have hprop := O.isProperFractionalIdeal_of_isUnit hI; have hI0 := hprop.ne_zero
  have hM : O.multiplierOrder I hI0 = O := (O.multiplierOrder_eq_self_iff I hI0).mpr hprop
  obtain ⟨q, hq, hprod⟩ := exists_rat_pos_mul_fractionalIdealConj_multiplierOrder hK O hσ hI0
  have hle := (O.toSubring_toSubalgebra_multiplierOrder I hI0).le
  have hrest := congrArg (restrictFractionalIdeal (O.le_multiplierOrder I hI0)) hprod
  rw [map_mul, restrictFractionalIdeal_mapFractionalIdeal_ofLE _ hle] at hrest
  have hconj_eq : restrictFractionalIdeal (O.le_multiplierOrder I hI0)
      (fractionalIdealConj hK (O.multiplierOrder I hI0) σ
        ((Hom.ofLE (O.le_multiplierOrder I hI0)).mapFractionalIdeal I)) =
      fractionalIdealConj hK O σ I := SetLike.ext fun x ↦ by
    rw [mem_restrictFractionalIdeal_iff, mem_fractionalIdealConj_iff, mem_fractionalIdealConj_iff,
      ← SetLike.mem_coe, (coe_mapFractionalIdeal_ofLE_eq_iff _ I).mpr hle, SetLike.mem_coe]
  have hspan_eq : restrictFractionalIdeal (O.le_multiplierOrder I hI0)
      (spanSingleton (O.multiplierOrder I hI0).toSubalgebra⁰ (algebraMap ℚ K q)) =
      spanSingleton O.toSubalgebra⁰ (algebraMap ℚ K q) := SetLike.ext fun x ↦ by
    rw [mem_restrictFractionalIdeal_iff, mem_spanSingleton, mem_spanSingleton]
    exact ⟨fun ⟨⟨a, ha⟩, hx⟩ ↦ ⟨⟨a, (congrArg toSubalgebra hM) ▸ ha⟩, hx⟩,
      fun ⟨⟨a, ha⟩, hx⟩ ↦ ⟨⟨a, O.le_multiplierOrder I hI0 ha⟩, hx⟩⟩
  exact ⟨q, hq, by rwa [hconj_eq, hspan_eq] at hrest⟩

/-- For any nontrivial $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$, the induced automorphism on
$\mathrm{Pic}(\mathcal{O})$ acts by group inversion. -/
@[simp] theorem picConj_apply_eq_inv (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) (c : Pic O) : picConj hK O σ c = c⁻¹ := by
  obtain ⟨I, rfl⟩ := O.mkPic_surjective c
  rw [picConj_mkPic, eq_inv_iff_mul_eq_one, mul_comm, ← map_mul]
  obtain ⟨q, hq, hprod⟩ := exists_rat_pos_mul_fractionalIdealConj_of_isUnit hK O hσ I.isUnit
  suffices I * (conjHom hK O σ).mapInvertible I = toPrincipalIdeal O.toSubalgebra K
      (Units.mk0 (algebraMap ℚ K q) ((map_ne_zero (algebraMap ℚ K)).mpr hq.ne')) by
    rw [this]; exact ClassGroup.mk_toPrincipalIdeal _
  ext : 1; rw [Units.val_mul, Hom.coe_mapInvertible, ← fractionalIdealConj_def, hprod,
    coe_toPrincipalIdeal, Units.val_mk0]

/-- Specialization of `picConj_apply_eq_inv` to `quadraticFieldConj hK`. -/
@[simp] theorem picConj_quadraticFieldConj_apply (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (c : Pic O) : picConj hK O (quadraticFieldConj hK) c = c⁻¹ :=
  picConj_apply_eq_inv hK O (quadraticFieldConj_ne_one hK) c

/-- Ambiguous Picard class characterization: a class $c \in \mathrm{Pic}(\mathcal{O})$ is fixed by
$\sigma \neq \mathrm{id}_K$ if and only if $c^2 = 1$. -/
theorem picConj_apply_eq_self_iff (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) (c : Pic O) : picConj hK O σ c = c ↔ c ^ 2 = 1 := by
  rw [picConj_apply_eq_inv hK O hσ c, inv_eq_iff_mul_eq_one, ← sq]

end PrimitivePolynomialAndConjugation

end NumberFieldOrder

section ConcreteWitness

/-- Concrete `[Nontrivial]` witness for Galois conjugation and multiplier orders in
$K = \mathbb{Q}(\sqrt{-4}) \cong \mathbb{Q}(i)$: `quadraticFieldConj` sends
$\langle 0, 1 \rangle \mapsto \langle 0, -1 \rangle \neq \langle 0, 1 \rangle$, the unit ideal of
$\mathcal{O}_2 = \mathbb{Z}[2i]$ has multiplier order $\mathcal{O}_2$, while the restriction of
$\mathcal{O}_1 = \mathbb{Z}[i]$ to $\mathcal{O}_2$ is non-proper with multiplier order
$\mathcal{O}_1 \neq \mathcal{O}_2$. -/
theorem quadraticFieldConj_and_multiplierOrder_gaussian_witness :
    let _ : Fact (¬ IsSquare (-4 : ℤ)) := Int.instFactNotIsSquareNegNatCast 4
    let hK : Module.finrank ℚ (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) = 2 :=
      QuadraticAlgebra.finrank_eq_two _ _
    let hle : (intAddMulOrder (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) 2).toSubalgebra ≤
        (intAddMulOrder (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) 1).toSubalgebra :=
      (NumberFieldOrder.intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (one_dvd 2)
    quadraticFieldConj hK ⟨0, 1⟩ = ⟨0, -1⟩ ∧
      (⟨0, -1⟩ : QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) ≠ ⟨0, 1⟩ ∧
      (intAddMulOrder _ 2).multiplierOrder 1 one_ne_zero =
        intAddMulOrder (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) 2 ∧
      (intAddMulOrder _ 2).multiplierOrder (NumberFieldOrder.restrictFractionalIdeal hle 1)
        ((NumberFieldOrder.restrictFractionalIdeal_eq_zero_iff hle).not.mpr one_ne_zero) =
          intAddMulOrder (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) 1 ∧
      intAddMulOrder (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) 1 ≠ intAddMulOrder _ 2 := by
  let _ : Fact (¬ IsSquare (-4 : ℤ)) := Int.instFactNotIsSquareNegNatCast 4
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  have hle : (intAddMulOrder (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) 2).toSubalgebra ≤
      (intAddMulOrder (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) 1).toSubalgebra :=
    (NumberFieldOrder.intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (one_dvd 2)
  have hω : (⟨0, 1⟩ : QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) ∉
      Set.range (algebraMap ℚ (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0)) := by
    rintro ⟨q, hq⟩; have him := congrArg QuadraticAlgebra.im hq
    rw [QuadraticAlgebra.algebraMap_im] at him; exact zero_ne_one him
  have hsq : (⟨0, 1⟩ : QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) ^ 2 =
      algebraMap ℚ (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) ((-4 : ℤ) : ℚ) := by
    rw [sq]; exact QuadraticAlgebra.ext
      (by rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re]; norm_num)
      (by rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_im]; norm_num)
  have : Algebra.IsQuadraticExtension ℚ (QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0) := ⟨hK⟩
  have htr := Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hω hsq
  refine ⟨?_, fun h ↦ by have := congrArg QuadraticAlgebra.im h; norm_num at this,
    (intAddMulOrder _ 2).multiplierOrder_one, ?_, fun h ↦ ?_⟩
  · rw [quadraticFieldConj_def, htr, map_zero, zero_sub]
    exact QuadraticAlgebra.ext (by norm_num) rfl
  · rw [NumberFieldOrder.multiplierOrder_restrictFractionalIdeal hle 1 one_ne_zero,
      (intAddMulOrder _ 1).multiplierOrder_one]
  · have hidx := congrArg NumberFieldOrder.index h
    rw [NumberFieldOrder.index_intAddMulOrder, NumberFieldOrder.index_intAddMulOrder, hK] at hidx
    omega

end ConcreteWitness

end TauCeti.GlobalNumberFields
