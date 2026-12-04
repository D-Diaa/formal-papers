module

public import PaperLib.InformationTheory.Coding.LinearizedRankMetric.Basic
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Rank-Metric Code Equivalence, Automorphism Twists, and Trace Adjoints

This module develops equivalence of rank-metric codes in $\mathrm{End}_K(L)$ and
$\mathrm{LinearizedPoly}(K, L, \sigma)$ together with automorphism twists and the canonical
trace-pairing adjoint:

1. **Base-preserving automorphisms**: the subgroup `BaseAut K L` of ring automorphisms of $L$
   preserving $K$ setwise, inclusion of $\mathrm{Gal}(L / K)$, automatic surjectivity on $K$ when
   $[L : K] < \infty$, and equality `BaseAut K L = ⊤` when $K$ is finite.
2. **Automorphism conjugation and $\sigma$-polynomial twists**: conjugation `conjAut ρ` and ring
   automorphism `conjAutRingEquiv ρ` on $\mathrm{End}_K(L)$ preserving $K$-rank, coordinatewise
   twist `polyTwist σ ρ` and `polyTwistRingEquiv σ ρ` on `LinearizedPoly K L σ`, commutativity
   `ringEquiv_comm_algEquiv_of_finite`, and evaluation intertwining `eval_polyTwist`.
3. **Trace-pairing adjoint on endomorphisms**: the canonical trace adjoint `endAdjoint K L` and
   linear involution `endAdjointLinearEquiv K L`, anti-multiplicativity, agreement with formal
   polynomial `adjoint` under `eval`, $K$-rank preservation `endRk_endAdjoint`, and commutation
   with `conjAut`.
4. **Code equivalence and invariants**: `AreEquivalentCodes K L` and
   `AreEquivalentLinearizedCodes`, equivalence-relation structure, polynomial characterization
   `areEquivalentLinearizedCodes_same_gen_iff`, injectivity `equiv_map_injective`, rank
   preservation `endRk_equiv_map`, invariance of cardinality, minimum rank distance, and `IsMRD`,
   and compatibility with `endAdjoint`.
5. **Concrete witnesses over $\mathbb{F}_4 / \mathbb{F}_2$**: explicit positive and negative code
   equivalence witnesses on $1$-dimensional $\mathbb{F}_4$-subspaces.

## Main declarations

* `LinearizedRankMetric.BaseAut`, `LinearizedRankMetric.BaseAut.ofAlgEquiv`,
  `LinearizedRankMetric.BaseAut.ofMemRange`, `LinearizedRankMetric.baseAut_eq_top`,
  `LinearizedRankMetric.baseAutEquivRingEquiv`: base-preserving field automorphisms.
* `LinearizedRankMetric.conjAut`, `LinearizedRankMetric.conjAutRingEquiv`,
  `LinearizedRankMetric.endRk_conjAut`, `LinearizedRankMetric.polyTwist`,
  `LinearizedRankMetric.polyTwistRingEquiv`, `LinearizedRankMetric.eval_polyTwist`,
  `LinearizedRankMetric.ringEquiv_comm_algEquiv_of_finite`,
  `LinearizedRankMetric.algEquiv_comm_of_finite`: conjugation and $\sigma$-polynomial twists.
* `LinearizedRankMetric.endAdjoint`, `LinearizedRankMetric.endAdjointLinearEquiv`,
  `LinearizedRankMetric.trace_endAdjoint`, `LinearizedRankMetric.endAdjoint_eval`,
  `LinearizedRankMetric.endRk_endAdjoint`, `LinearizedRankMetric.endAdjoint_conjAut`: canonical
  trace-pairing adjoint on $\mathrm{End}_K(L)$.
* `LinearizedRankMetric.AreEquivalentCodes`, `LinearizedRankMetric.AreEquivalentLinearizedCodes`,
  `LinearizedRankMetric.areEquivalentCodes_equivalence`,
  `LinearizedRankMetric.areEquivalentLinearizedCodes_same_gen_iff`,
  `LinearizedRankMetric.equiv_map_injective`, `LinearizedRankMetric.endRk_equiv_map`,
  `LinearizedRankMetric.areEquivalentCodes_endRk`,
  `LinearizedRankMetric.areEquivalentCodes_endAdjoint`: rank-metric code equivalence and its
  invariants.
* `LinearizedRankMetric.exists_areEquivalentCodes_gf4`,
  `LinearizedRankMetric.exists_not_areEquivalentCodes_gf4`: concrete witnesses over
  $\mathbb{F}_4 / \mathbb{F}_2$.
-/

@[expose] public section

namespace LinearizedRankMetric

/-! ### 1. Base-Preserving Automorphisms -/

section BaseAutomorphisms

/-- The subgroup of ring automorphisms of $L$ that map the image of $K$ onto itself setwise. -/
def BaseAut (K L : Type*) [Field K] [Field L] [Algebra K L] : Subgroup (L ≃+* L) where
  carrier := { ρ : L ≃+* L |
    ∀ x : L, ρ x ∈ Set.range (algebraMap K L) ↔ x ∈ Set.range (algebraMap K L) }
  mul_mem' {ρ₁ ρ₂} h₁ h₂ x := by rw [RingAut.mul_apply, h₁, h₂]
  one_mem' _ := Iff.rfl
  inv_mem' {ρ} h x := by
    have hx := (h (ρ⁻¹ x)).symm
    rwa [RingAut.inv_apply, RingEquiv.apply_symm_apply] at hx

/-- Membership characterization for `LinearizedRankMetric.BaseAut K L`. -/
@[simp, grind =]
theorem mem_baseAut_iff {K L : Type*} [Field K] [Field L] [Algebra K L] (ρ : L ≃+* L) :
    ρ ∈ BaseAut K L ↔
      ∀ x : L, ρ x ∈ Set.range (algebraMap K L) ↔ x ∈ Set.range (algebraMap K L) :=
  Iff.rfl

/-- Every $K$-algebra automorphism of $L$ lies in `BaseAut K L`. -/
def BaseAut.ofAlgEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) : BaseAut K L :=
  ⟨σ.toRingEquiv, fun x ↦
    ⟨fun ⟨r, hr⟩ ↦ ⟨r, σ.injective ((σ.commutes r).trans hr)⟩,
     fun ⟨r, hr⟩ ↦ ⟨r, by change algebraMap K L r = σ x; rw [← hr, σ.commutes]⟩⟩⟩

/-- Underlying ring automorphism of `LinearizedRankMetric.BaseAut.ofAlgEquiv`. -/
@[simp]
theorem BaseAut.coe_ofAlgEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) : (BaseAut.ofAlgEquiv σ : L ≃+* L) = σ.toRingEquiv :=
  rfl

/-- When $L / K$ is finite-dimensional, any ring automorphism of $L$ mapping $K$ into $K$
automatically maps $K$ onto $K$ and hence belongs to `BaseAut K L`. -/
noncomputable def BaseAut.ofMemRange {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (ρ : L ≃+* L)
    (h : ∀ x ∈ Set.range (algebraMap K L), ρ x ∈ Set.range (algebraMap K L)) :
    BaseAut K L := by
  refine ⟨ρ, fun x ↦ ⟨fun hx ↦ ?_, h x⟩⟩
  let K₀ : Subfield L := (algebraMap K L).fieldRange
  let K₁ : Subfield L := K₀.map ρ.toRingHom
  have hle : K₁ ≤ K₀ := by
    rintro _ ⟨y, ⟨r, rfl⟩, rfl⟩
    exact h (algebraMap K L r) ⟨r, rfl⟩
  let E : IntermediateField K₁ L :=
    { K₀ with algebraMap_mem' := fun r ↦ hle r.2 }
  let eK : K ≃+* E :=
    RingEquiv.ofBijective ((algebraMap K L).codRestrict K₀.toSubring fun r ↦ ⟨r, rfl⟩)
      ⟨fun a b hab ↦ (algebraMap K L).injective (Subtype.ext_iff.mp hab),
       fun ⟨y, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩⟩
  have hfin₀ : Module.finrank E L = Module.finrank K L :=
    (Algebra.finrank_eq_of_equiv_equiv eK (RingEquiv.refl L) (by ext; rfl)).symm
  have _ : FiniteDimensional E L :=
    Module.finite_of_finrank_pos (hfin₀ ▸ Module.finrank_pos)
  let e₀₁ : E ≃+* K₁ :=
    { toFun := fun a ↦ ⟨ρ a.1, a.1, a.2, rfl⟩
      invFun := fun b ↦ ⟨ρ.symm b.1, by
        obtain ⟨a, ha, hab⟩ := b.2
        rw [← hab]
        change ρ.symm (ρ a) ∈ K₀
        simpa using ha⟩
      left_inv := fun a ↦ Subtype.ext (ρ.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (ρ.apply_symm_apply b.1)
      map_mul' := fun a₁ a₂ ↦ Subtype.ext (map_mul ρ a₁.1 a₂.1)
      map_add' := fun a₁ a₂ ↦ Subtype.ext (map_add ρ a₁.1 a₂.1) }
  have hfin₁ : Module.finrank K₁ L = Module.finrank E L :=
    (Algebra.finrank_eq_of_equiv_equiv e₀₁ ρ (by ext; rfl)).symm
  have hmul := Module.finrank_mul_finrank K₁ E L
  rw [hfin₁] at hmul
  have hpos : 0 < Module.finrank E L := Module.finrank_pos
  have h1 : Module.finrank K₁ E = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (hmul.trans (one_mul _).symm)
  obtain ⟨y, hy⟩ := hx
  have hyE : algebraMap K L y ∈ E := ⟨y, rfl⟩
  have : FiniteDimensional K₁ E :=
    Module.finite_of_finrank_pos (by rw [h1]; exact Nat.one_pos)
  have htop : Submodule.span K₁ {(1 : E)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton one_ne_zero, h1])
  have hyK₁ : (⟨algebraMap K L y, hyE⟩ : E) ∈ Submodule.span K₁ {(1 : E)} := by
    rw [htop]; trivial
  obtain ⟨⟨_, z, hzK₀, rfl⟩, hzy⟩ := Submodule.mem_span_singleton.mp hyK₁
  have hxy : ρ z = ρ x := by
    rw [Algebra.smul_def, mul_one] at hzy
    exact (congrArg (Subtype.val : E → L) hzy).trans hy
  rcases hzK₀ with ⟨r, rfl⟩
  exact ⟨r, ρ.injective hxy⟩

/-- Over a finite base field $K$, every ring automorphism of $L$ preserves $K$ setwise. -/
theorem baseAut_eq_top (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L] :
    BaseAut K L = ⊤ := by
  rw [eq_top_iff]
  intro ρ _ x
  rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap,
    ← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap,
    ← map_pow, ρ.injective.eq_iff]

/-- Over a finite base field $K$, `BaseAut K L` is canonically isomorphic to `L ≃+* L`. -/
noncomputable def baseAutEquivRingEquiv {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L] :
    BaseAut K L ≃* (L ≃+* L) :=
  (MulEquiv.subgroupCongr (baseAut_eq_top K L)).trans Subgroup.topEquiv

/-- Underlying ring automorphism of `LinearizedRankMetric.baseAutEquivRingEquiv`. -/
@[simp]
theorem baseAutEquivRingEquiv_apply {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    (ρ : BaseAut K L) :
    baseAutEquivRingEquiv ρ = ρ.1 :=
  rfl

/-- Inverse of `LinearizedRankMetric.baseAutEquivRingEquiv`. -/
@[simp]
theorem baseAutEquivRingEquiv_symm_apply {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    (ρ : L ≃+* L) :
    (baseAutEquivRingEquiv (K := K) (L := L).symm ρ).1 = ρ :=
  rfl

end BaseAutomorphisms

/-! ### 2. Automorphism Conjugation and Coefficient Twists -/

section ConjAutAndTwist

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private lemma baseAut_inv_apply (ρ : BaseAut K L) (x : L) : (ρ⁻¹).1 x = ρ.1.symm x :=
  rfl

private noncomputable def preimageBase (ρ : BaseAut K L) (r : K) : K :=
  ((ρ.2 (algebraMap K L r)).mpr ⟨r, rfl⟩).choose

private lemma algebraMap_preimageBase (ρ : BaseAut K L) (r : K) :
    algebraMap K L (preimageBase ρ r) = ρ.1 (algebraMap K L r) :=
  ((ρ.2 (algebraMap K L r)).mpr ⟨r, rfl⟩).choose_spec

private noncomputable def baseRingEquiv (ρ : BaseAut K L) : K ≃+* K where
  toFun := preimageBase ρ
  invFun := preimageBase ρ⁻¹
  left_inv r := (algebraMap K L).injective (by
    rw [algebraMap_preimageBase, baseAut_inv_apply, algebraMap_preimageBase,
      RingEquiv.symm_apply_apply])
  right_inv s := (algebraMap K L).injective (by
    rw [algebraMap_preimageBase, algebraMap_preimageBase, baseAut_inv_apply,
      RingEquiv.apply_symm_apply])
  map_mul' r₁ r₂ := (algebraMap K L).injective (by
    rw [map_mul, algebraMap_preimageBase, algebraMap_preimageBase, algebraMap_preimageBase,
      map_mul, map_mul])
  map_add' r₁ r₂ := (algebraMap K L).injective (by
    rw [map_add, algebraMap_preimageBase, algebraMap_preimageBase, algebraMap_preimageBase,
      map_add, map_add])

private lemma algebraMap_baseRingEquiv (ρ : BaseAut K L) (r : K) :
    algebraMap K L (baseRingEquiv ρ r) = ρ.1 (algebraMap K L r) :=
  algebraMap_preimageBase ρ r

private lemma algebraMap_baseRingEquiv_symm (ρ : BaseAut K L) (s : K) :
    algebraMap K L ((baseRingEquiv ρ).symm s) = ρ.1.symm (algebraMap K L s) :=
  algebraMap_preimageBase ρ⁻¹ s

/-- Conjugation of a $K$-linear endomorphism $T \in \mathrm{End}_K(L)$ by a base-preserving
automorphism $\rho \in \mathrm{BaseAut}(L / K)$, sending $x \mapsto \rho(T(\rho^{-1}(x)))$. -/
noncomputable def conjAut (ρ : BaseAut K L) (T : L →ₗ[K] L) : L →ₗ[K] L where
  toFun x := ρ.1 (T (ρ.1.symm x))
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, map_mul, ← algebraMap_baseRingEquiv_symm, ← Algebra.smul_def,
      map_smul, Algebra.smul_def, map_mul, algebraMap_baseRingEquiv_symm,
      RingEquiv.apply_symm_apply, ← Algebra.smul_def]

/-- Pointwise evaluation formula for `LinearizedRankMetric.conjAut`. -/
@[simp]
theorem conjAut_apply (ρ : BaseAut K L) (T : L →ₗ[K] L) (x : L) :
    conjAut ρ T x = ρ.1 (T (ρ.1.symm x)) :=
  rfl

/-- Conjugating by the identity automorphism fixes every endomorphism. -/
@[simp]
theorem conjAut_one (T : L →ₗ[K] L) : conjAut (1 : BaseAut K L) T = T := by
  ext x; rfl

/-- Conjugation by `BaseAut K L` is a left group action on $\mathrm{End}_K(L)$. -/
theorem conjAut_mul (ρ₁ ρ₂ : BaseAut K L) (T : L →ₗ[K] L) :
    conjAut (ρ₁ * ρ₂) T = conjAut ρ₁ (conjAut ρ₂ T) := by
  ext x; rfl

/-- Conjugating by $\rho^{-1}$ undoes conjugation by $\rho$. -/
@[simp]
theorem conjAut_inv_conjAut (ρ : BaseAut K L) (T : L →ₗ[K] L) :
    conjAut ρ⁻¹ (conjAut ρ T) = T := by
  rw [← conjAut_mul, inv_mul_cancel, conjAut_one]

/-- Conjugating by $\rho$ undoes conjugation by $\rho^{-1}$. -/
@[simp]
theorem conjAut_conjAut_inv (ρ : BaseAut K L) (T : L →ₗ[K] L) :
    conjAut ρ (conjAut ρ⁻¹ T) = T := by
  rw [← conjAut_mul, mul_inv_cancel, conjAut_one]

/-- Conjugation by $\rho$ maps $0$ to $0$. -/
@[simp]
theorem conjAut_zero (ρ : BaseAut K L) : conjAut ρ (0 : L →ₗ[K] L) = 0 := by
  ext x; simp

/-- Conjugation by $\rho$ is additive. -/
@[simp]
theorem conjAut_add (ρ : BaseAut K L) (T₁ T₂ : L →ₗ[K] L) :
    conjAut ρ (T₁ + T₂) = conjAut ρ T₁ + conjAut ρ T₂ := by
  ext x; simp

/-- Conjugation by $\rho$ preserves negation. -/
@[simp]
theorem conjAut_neg (ρ : BaseAut K L) (T : L →ₗ[K] L) :
    conjAut ρ (-T) = -conjAut ρ T := by
  ext x; simp

/-- Conjugation by $\rho$ preserves subtraction. -/
@[simp]
theorem conjAut_sub (ρ : BaseAut K L) (T₁ T₂ : L →ₗ[K] L) :
    conjAut ρ (T₁ - T₂) = conjAut ρ T₁ - conjAut ρ T₂ := by
  ext x; simp

/-- Conjugation by $\rho$ is $\rho$-semilinear with respect to left $L$-multiplication. -/
@[simp]
theorem conjAut_smul (ρ : BaseAut K L) (c : L) (T : L →ₗ[K] L) :
    conjAut ρ (c • T) = ρ.1 c • conjAut ρ T := by
  ext x; simp

/-- Conjugation by $\rho$ preserves composition of $K$-linear endomorphisms. -/
@[simp]
theorem conjAut_comp (ρ : BaseAut K L) (T₁ T₂ : L →ₗ[K] L) :
    conjAut ρ (T₁ ∘ₗ T₂) = conjAut ρ T₁ ∘ₗ conjAut ρ T₂ := by
  ext x; simp

/-- Conjugation by $\rho$ fixes the identity endomorphism. -/
@[simp]
theorem conjAut_id (ρ : BaseAut K L) : conjAut ρ (1 : L →ₗ[K] L) = 1 := by
  ext x; simp

/-- Conjugation by $\rho \in \mathrm{BaseAut}(L / K)$ as a ring automorphism of
$\mathrm{End}_K(L)$. -/
noncomputable def conjAutRingEquiv (ρ : BaseAut K L) : (L →ₗ[K] L) ≃+* (L →ₗ[K] L) where
  toFun := conjAut ρ
  invFun := conjAut ρ⁻¹
  left_inv := conjAut_inv_conjAut ρ
  right_inv := conjAut_conjAut_inv ρ
  map_mul' := conjAut_comp ρ
  map_add' := conjAut_add ρ

/-- Applying `LinearizedRankMetric.conjAutRingEquiv` returns `LinearizedRankMetric.conjAut`. -/
@[simp]
theorem conjAutRingEquiv_apply (ρ : BaseAut K L) (T : L →ₗ[K] L) :
    conjAutRingEquiv ρ T = conjAut ρ T :=
  rfl

/-- Applying the inverse of `LinearizedRankMetric.conjAutRingEquiv` returns `conjAut ρ⁻¹`. -/
@[simp]
theorem conjAutRingEquiv_symm_apply (ρ : BaseAut K L) (T : L →ₗ[K] L) :
    (conjAutRingEquiv ρ).symm T = conjAut ρ⁻¹ T :=
  rfl

/-- Conjugation by $\rho \in \mathrm{BaseAut}(L / K)$ preserves $K$-rank. -/
theorem endRk_conjAut (ρ : BaseAut K L) (T : L →ₗ[K] L) :
    endRk (conjAut ρ T) = endRk T := by
  rw [endRk_def, endRk_def]
  let j : LinearMap.range T ≃+ LinearMap.range (conjAut ρ T) :=
    { toFun := fun y ↦ ⟨ρ.1 y.1, by
        obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.2
        exact LinearMap.mem_range.mpr ⟨ρ.1 x, by simp [hx]⟩⟩
      invFun := fun y ↦ ⟨ρ.1.symm y.1, by
        obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.2
        exact LinearMap.mem_range.mpr ⟨ρ.1.symm x, by simp [← hx]⟩⟩
      left_inv := fun y ↦ Subtype.ext (ρ.1.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (ρ.1.apply_symm_apply y.1)
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add ρ.1 y₁.1 y₂.1) }
  have hc : ∀ (r : K) (m : LinearMap.range T),
      j (r • m) = baseRingEquiv ρ r • j m := by
    intro r ⟨y, hy⟩
    ext
    simp [j, Algebra.smul_def, algebraMap_baseRingEquiv]
  exact congrArg Cardinal.toNat
    (rank_eq_of_equiv_equiv (baseRingEquiv ρ) j (baseRingEquiv ρ).bijective hc).symm

/-- Coordinatewise twist of a $\sigma$-polynomial $f = \sum_i f_i \sigma^i$ by a ring
automorphism $\rho \in \mathrm{Aut}(L)$, sending $f_i \mapsto \rho(f_i)$. -/
def polyTwist (σ : L ≃ₐ[K] L) (ρ : L ≃+* L) (f : LinearizedPoly K L σ) :
    LinearizedPoly K L σ where
  coeff i := ρ (f.coeff i)

/-- Coefficient formula for `LinearizedRankMetric.polyTwist`. -/
@[simp]
theorem coeff_polyTwist (σ : L ≃ₐ[K] L) (ρ : L ≃+* L) (f : LinearizedPoly K L σ)
    (i : Fin (Module.finrank K L)) :
    (polyTwist σ ρ f).coeff i = ρ (f.coeff i) :=
  rfl

/-- Coordinatewise twist of $0$ is $0$. -/
@[simp]
theorem polyTwist_zero (σ : L ≃ₐ[K] L) (ρ : L ≃+* L) :
    polyTwist σ ρ (0 : LinearizedPoly K L σ) = 0 := by
  ext i; simp

/-- Coordinatewise twist is additive. -/
@[simp]
theorem polyTwist_add (σ : L ≃ₐ[K] L) (ρ : L ≃+* L) (f g : LinearizedPoly K L σ) :
    polyTwist σ ρ (f + g) = polyTwist σ ρ f + polyTwist σ ρ g := by
  ext i; simp

/-- Coordinatewise twist preserves negation. -/
@[simp]
theorem polyTwist_neg (σ : L ≃ₐ[K] L) (ρ : L ≃+* L) (f : LinearizedPoly K L σ) :
    polyTwist σ ρ (-f) = -polyTwist σ ρ f := by
  ext i; simp

/-- Coordinatewise twist preserves subtraction. -/
@[simp]
theorem polyTwist_sub (σ : L ≃ₐ[K] L) (ρ : L ≃+* L) (f g : LinearizedPoly K L σ) :
    polyTwist σ ρ (f - g) = polyTwist σ ρ f - polyTwist σ ρ g := by
  ext i; simp

/-- Coordinatewise twist is $\rho$-semilinear with respect to left $L$-multiplication. -/
@[simp]
theorem polyTwist_smul (σ : L ≃ₐ[K] L) (ρ : L ≃+* L) (c : L) (f : LinearizedPoly K L σ) :
    polyTwist σ ρ (c • f) = ρ c • polyTwist σ ρ f := by
  ext i; simp

/-- Coordinatewise twist fixes $1$. -/
@[simp]
theorem polyTwist_one (σ : L ≃ₐ[K] L) (ρ : L ≃+* L) :
    polyTwist σ ρ (1 : LinearizedPoly K L σ) = 1 := by
  ext i; simp only [coeff_polyTwist, one_coeff]; split_ifs <;> simp

private def ringEquivToZModAlgEquiv (p : ℕ) [NeZero p] [Algebra (ZMod p) L]
    (ρ : L ≃+* L) : L ≃ₐ[ZMod p] L where
  __ := ρ
  commutes' r := by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective r
    simp

/-- When $L$ is a finite field, every ring automorphism $\rho \in \mathrm{Aut}(L)$ commutes with
every $K$-algebra automorphism $\sigma \in \mathrm{Gal}(L / K)$, since $\mathrm{Aut}(L)$ is
cyclic. -/
theorem ringEquiv_comm_algEquiv_of_finite [Finite L]
    (ρ : L ≃+* L) (σ : L ≃ₐ[K] L) (x : L) :
    ρ (σ x) = σ (ρ x) := by
  obtain ⟨p, hp⟩ := CharP.exists L
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero L p).resolve_right fun hp0 ↦ by
    subst hp0
    have : CharZero L := CharP.charP_to_charZero L
    have : Finite ℕ := Finite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
    exact not_finite ℕ
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let : Algebra (ZMod p) L := ZMod.algebra L p
  let φ := frobeniusAlgEquiv (ZMod p) L
  have hgen := isGaloisGenerator_frobeniusAlgEquiv (ZMod p) L
  have hmem₁ : ringEquivToZModAlgEquiv p ρ ∈ Subgroup.zpowers φ := by
    rw [(isGaloisGenerator_iff φ).mp hgen]; exact Subgroup.mem_top _
  have hmem₂ : ringEquivToZModAlgEquiv p σ.toRingEquiv ∈ Subgroup.zpowers φ := by
    rw [(isGaloisGenerator_iff φ).mp hgen]; exact Subgroup.mem_top _
  obtain ⟨m₁, hm₁⟩ := Subgroup.mem_zpowers_iff.mp hmem₁
  obtain ⟨m₂, hm₂⟩ := Subgroup.mem_zpowers_iff.mp hmem₂
  have hcomm : ringEquivToZModAlgEquiv p ρ * ringEquivToZModAlgEquiv p σ.toRingEquiv =
      ringEquivToZModAlgEquiv p σ.toRingEquiv * ringEquivToZModAlgEquiv p ρ := by
    rw [← hm₁, ← hm₂, ← zpow_add, add_comm, zpow_add]
  exact DFunLike.congr_fun hcomm x

/-- When $L$ is a finite field, $\mathrm{Gal}(L / K)$ is abelian. -/
theorem algEquiv_comm_of_finite [Finite L] (τ₁ τ₂ : L ≃ₐ[K] L) :
    τ₁ * τ₂ = τ₂ * τ₁ := by
  ext x
  exact ringEquiv_comm_algEquiv_of_finite τ₁.toRingEquiv τ₂ x

private lemma ringEquiv_pow_algEquiv_comm {ρ : L ≃+* L} {σ : L ≃ₐ[K] L}
    (hcomm : ∀ y : L, ρ (σ y) = σ (ρ y)) (n : ℕ) (x : L) :
    ρ ((σ ^ n) x) = (σ ^ n) (ρ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, hcomm, ih, ← AlgEquiv.mul_apply, ← pow_succ']

/-- Coordinatewise twist preserves $\sigma$-polynomial multiplication whenever $\rho$ commutes
with $\sigma$. -/
theorem polyTwist_mul_of_comm {σ : L ≃ₐ[K] L} {ρ : L ≃+* L}
    (hcomm : ∀ y : L, ρ (σ y) = σ (ρ y)) (f g : LinearizedPoly K L σ) :
    polyTwist σ ρ (f * g) = polyTwist σ ρ f * polyTwist σ ρ g := by
  ext k
  simp only [coeff_polyTwist, mul_coeff, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ringEquiv_pow_algEquiv_comm hcomm]

/-- Over a finite field $L$, `polyTwist σ ρ` is a ring automorphism of
`LinearizedPoly K L σ`. -/
def polyTwistRingEquiv [Finite L] (σ : L ≃ₐ[K] L) (ρ : L ≃+* L) :
    LinearizedPoly K L σ ≃+* LinearizedPoly K L σ where
  toFun := polyTwist σ ρ
  invFun := polyTwist σ ρ.symm
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  map_mul' := polyTwist_mul_of_comm (ringEquiv_comm_algEquiv_of_finite ρ σ)
  map_add' := polyTwist_add σ ρ

/-- Applying `LinearizedRankMetric.polyTwistRingEquiv` returns `LinearizedRankMetric.polyTwist`. -/
@[simp]
theorem polyTwistRingEquiv_apply [Finite L] (σ : L ≃ₐ[K] L) (ρ : L ≃+* L)
    (f : LinearizedPoly K L σ) :
    polyTwistRingEquiv σ ρ f = polyTwist σ ρ f :=
  rfl

/-- Applying the inverse of `LinearizedRankMetric.polyTwistRingEquiv` returns
`polyTwist σ ρ.symm`. -/
@[simp]
theorem polyTwistRingEquiv_symm_apply [Finite L] (σ : L ≃ₐ[K] L) (ρ : L ≃+* L)
    (f : LinearizedPoly K L σ) :
    (polyTwistRingEquiv σ ρ).symm f = polyTwist σ ρ.symm f :=
  rfl

/-- Evaluation intertwines `polyTwist σ ρ.1` and `conjAut ρ` whenever $\rho$ commutes with
$\sigma$. -/
theorem eval_polyTwist_of_comm {σ : L ≃ₐ[K] L} {ρ : BaseAut K L}
    (hcomm : ∀ y : L, ρ.1 (σ y) = σ (ρ.1 y)) (f : LinearizedPoly K L σ) :
    eval (polyTwist σ ρ.1 f) = conjAut ρ (eval f) := by
  ext x
  simp only [eval_apply, coeff_polyTwist, conjAut_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ringEquiv_pow_algEquiv_comm hcomm, RingEquiv.apply_symm_apply]

/-- Over a finite field $L$, evaluation intertwines `polyTwist σ ρ.1` and `conjAut ρ`. -/
@[simp]
theorem eval_polyTwist [Finite L] {σ : L ≃ₐ[K] L}
    (ρ : BaseAut K L) (f : LinearizedPoly K L σ) :
    eval (polyTwist σ ρ.1 f) = conjAut ρ (eval f) :=
  eval_polyTwist_of_comm (ringEquiv_comm_algEquiv_of_finite ρ.1 σ) f

end ConjAutAndTwist

/-! ### 3. Canonical Trace-Pairing Adjoint on Endomorphisms -/

section EndAdjoint

/-- The canonical trace-pairing adjoint $T^* \in \mathrm{End}_K(L)$ of a $K$-linear endomorphism
$T \in \mathrm{End}_K(L)$, uniquely determined by
$\mathrm{Tr}_{L/K}(T(x) y) = \mathrm{Tr}_{L/K}(x \, T^*(y))$. -/
noncomputable def endAdjoint (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (T : L →ₗ[K] L) : L →ₗ[K] L :=
  LinearMap.BilinForm.leftAdjointOfNondegenerate
    (Algebra.traceForm K L) (traceForm_nondegenerate K L) T

section EndAdjointAPI

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Unfolding definition of `LinearizedRankMetric.endAdjoint`. -/
theorem endAdjoint_def (T : L →ₗ[K] L) :
    endAdjoint K L T = LinearMap.BilinForm.leftAdjointOfNondegenerate
      (Algebra.traceForm K L) (traceForm_nondegenerate K L) T :=
  rfl

/-- Trace adjointness identity for `LinearizedRankMetric.endAdjoint`:
$\mathrm{Tr}_{L/K}(T(x) y) = \mathrm{Tr}_{L/K}(x \, T^*(y))$ for all $x, y \in L$. -/
theorem trace_endAdjoint (T : L →ₗ[K] L) (x y : L) :
    Algebra.trace K L (T x * y) = Algebra.trace K L (x * endAdjoint K L T y) := by
  have hadj := LinearMap.BilinForm.isAdjointPairLeftAdjointOfNondegenerate
    (Algebra.traceForm K L) (traceForm_nondegenerate K L) T y x
  change Algebra.trace K L (endAdjoint K L T y * x) = Algebra.trace K L (y * T x) at hadj
  rw [mul_comm (endAdjoint K L T y) x, mul_comm y (T x)] at hadj
  exact hadj.symm

/-- Uniqueness characterization of `LinearizedRankMetric.endAdjoint`. -/
theorem eq_endAdjoint_iff (T S : L →ₗ[K] L) :
    S = endAdjoint K L T ↔
      ∀ x y : L, Algebra.trace K L (T x * y) = Algebra.trace K L (x * S y) := by
  refine ⟨fun h ↦ h ▸ trace_endAdjoint T, fun h ↦ ?_⟩
  ext y
  refine sub_eq_zero.mp ((traceForm_nondegenerate K L).1 (S y - endAdjoint K L T y) fun x ↦ ?_)
  rw [Algebra.traceForm_apply, sub_mul, map_sub, mul_comm (S y) x,
    mul_comm (endAdjoint K L T y) x, ← h x y, ← trace_endAdjoint T x y, sub_self]

/-- The trace adjoint is an involution: $(T^*)^* = T$. -/
@[simp]
theorem endAdjoint_adjoint (T : L →ₗ[K] L) :
    endAdjoint K L (endAdjoint K L T) = T := by
  refine ((eq_endAdjoint_iff (endAdjoint K L T) T).mpr fun x y ↦ ?_).symm
  rw [mul_comm (endAdjoint K L T x) y, ← trace_endAdjoint T y x, mul_comm]

/-- The trace adjoint is anti-multiplicative: $(T_1 \circ T_2)^* = T_2^* \circ T_1^*$. -/
theorem endAdjoint_comp (T₁ T₂ : L →ₗ[K] L) :
    endAdjoint K L (T₁ ∘ₗ T₂) = endAdjoint K L T₂ ∘ₗ endAdjoint K L T₁ := by
  refine ((eq_endAdjoint_iff (T₁ ∘ₗ T₂) (endAdjoint K L T₂ ∘ₗ endAdjoint K L T₁)).mpr
    fun x y ↦ ?_).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, trace_endAdjoint T₁, trace_endAdjoint T₂]

/-- The trace adjoint reverses multiplication in $\mathrm{End}_K(L)$. -/
theorem endAdjoint_mul (T₁ T₂ : L →ₗ[K] L) :
    endAdjoint K L (T₁ * T₂) = endAdjoint K L T₂ * endAdjoint K L T₁ :=
  endAdjoint_comp T₁ T₂

/-- The trace adjoint fixes the identity endomorphism. -/
@[simp]
theorem endAdjoint_one : endAdjoint K L (1 : L →ₗ[K] L) = 1 :=
  ((eq_endAdjoint_iff (1 : L →ₗ[K] L) 1).mpr fun _ _ ↦ rfl).symm

/-- The trace adjoint fixes the zero endomorphism. -/
@[simp]
theorem endAdjoint_zero : endAdjoint K L (0 : L →ₗ[K] L) = 0 :=
  ((eq_endAdjoint_iff (0 : L →ₗ[K] L) 0).mpr fun _ _ ↦ by simp).symm

/-- The trace adjoint is additive. -/
@[simp]
theorem endAdjoint_add (T₁ T₂ : L →ₗ[K] L) :
    endAdjoint K L (T₁ + T₂) = endAdjoint K L T₁ + endAdjoint K L T₂ :=
  ((eq_endAdjoint_iff (T₁ + T₂) (endAdjoint K L T₁ + endAdjoint K L T₂)).mpr fun x y ↦ by
    simp only [LinearMap.add_apply, add_mul, mul_add, map_add, trace_endAdjoint]).symm

/-- The trace adjoint preserves negation. -/
@[simp]
theorem endAdjoint_neg (T : L →ₗ[K] L) :
    endAdjoint K L (-T) = -endAdjoint K L T :=
  ((eq_endAdjoint_iff (-T) (-endAdjoint K L T)).mpr fun x y ↦ by
    simp only [LinearMap.neg_apply, neg_mul, mul_neg, map_neg, trace_endAdjoint]).symm

/-- The trace adjoint preserves subtraction. -/
@[simp]
theorem endAdjoint_sub (T₁ T₂ : L →ₗ[K] L) :
    endAdjoint K L (T₁ - T₂) = endAdjoint K L T₁ - endAdjoint K L T₂ :=
  ((eq_endAdjoint_iff (T₁ - T₂) (endAdjoint K L T₁ - endAdjoint K L T₂)).mpr fun x y ↦ by
    simp only [LinearMap.sub_apply, sub_mul, mul_sub, map_sub, trace_endAdjoint]).symm

/-- The trace adjoint is $K$-linear. -/
@[simp]
theorem endAdjoint_smul (r : K) (T : L →ₗ[K] L) :
    endAdjoint K L (r • T) = r • endAdjoint K L T := by
  refine ((eq_endAdjoint_iff (r • T) (r • endAdjoint K L T)).mpr fun x y ↦ ?_).symm
  rw [LinearMap.smul_apply, smul_mul_assoc, map_smul, trace_endAdjoint, ← map_smul,
    ← mul_smul_comm, ← LinearMap.smul_apply]

end EndAdjointAPI

/-- The trace adjoint as a $K$-linear involution on $\mathrm{End}_K(L)$. -/
noncomputable def endAdjointLinearEquiv (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] : (L →ₗ[K] L) ≃ₗ[K] (L →ₗ[K] L) where
  toFun := endAdjoint K L
  invFun := endAdjoint K L
  left_inv := endAdjoint_adjoint
  right_inv := endAdjoint_adjoint
  map_add' := endAdjoint_add
  map_smul' := endAdjoint_smul

section EndAdjointMoreAPI

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Applying `LinearizedRankMetric.endAdjointLinearEquiv` returns
`LinearizedRankMetric.endAdjoint`. -/
@[simp]
theorem endAdjointLinearEquiv_apply (T : L →ₗ[K] L) :
    endAdjointLinearEquiv K L T = endAdjoint K L T :=
  rfl

/-- Under evaluation `eval`, `endAdjoint K L` agrees with the formal polynomial adjoint
`adjoint`. -/
theorem endAdjoint_eval {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) :
    endAdjoint K L (eval f) = eval (adjoint f) :=
  ((eq_endAdjoint_iff (eval f) (eval (adjoint f))).mpr (trace_eval_adjoint hσ f)).symm

/-- Taking the trace adjoint preserves $K$-rank: $\mathrm{rk}_K(T^*) = \mathrm{rk}_K(T)$. -/
theorem endRk_endAdjoint (T : L →ₗ[K] L) : endRk (endAdjoint K L T) = endRk T := by
  rw [endRk_def, endRk_def]
  have hker : LinearMap.ker (endAdjoint K L T) =
      (Algebra.traceForm K L).orthogonal (LinearMap.range T) := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, Algebra.traceForm_apply]
    refine ⟨fun hy x ↦ ?_, fun h ↦ ?_⟩
    · rw [trace_endAdjoint, hy, mul_zero, map_zero]
    · refine (traceForm_nondegenerate K L).1 (endAdjoint K L T y) fun x ↦ ?_
      rw [Algebra.traceForm_apply, mul_comm, ← trace_endAdjoint]; exact h x
  have hrn := LinearMap.finrank_range_add_finrank_ker (endAdjoint K L T)
  have horth := LinearMap.BilinForm.finrank_orthogonal
    (traceForm_nondegenerate K L) (LinearMap.range T)
  have hle : Module.finrank K (LinearMap.range T) ≤ Module.finrank K L := Submodule.finrank_le _
  rw [hker, horth] at hrn
  omega

private def conjGal (ρ : BaseAut K L) : (L ≃ₐ[K] L) ≃ (L ≃ₐ[K] L) where
  toFun τ :=
    { toRingEquiv := (ρ.1.symm : L ≃+* L).trans (τ.toRingEquiv.trans ρ.1)
      commutes' := fun r ↦ by
        change ρ.1 (τ (ρ.1.symm (algebraMap K L r))) = algebraMap K L r
        rw [← algebraMap_baseRingEquiv_symm, AlgEquiv.commutes, algebraMap_baseRingEquiv_symm,
          RingEquiv.apply_symm_apply] }
  invFun τ :=
    { toRingEquiv := (ρ.1 : L ≃+* L).trans (τ.toRingEquiv.trans ρ.1.symm)
      commutes' := fun r ↦ by
        change ρ.1.symm (τ (ρ.1 (algebraMap K L r))) = algebraMap K L r
        rw [← algebraMap_baseRingEquiv, AlgEquiv.commutes, algebraMap_baseRingEquiv,
          RingEquiv.symm_apply_apply] }
  left_inv τ := AlgEquiv.ext fun x ↦ by simp
  right_inv τ := AlgEquiv.ext fun x ↦ by simp

private lemma trace_conjAut_apply (ρ : BaseAut K L) (z : L) :
    algebraMap K L (Algebra.trace K L (ρ.1 z)) = ρ.1 (algebraMap K L (Algebra.trace K L z)) := by
  rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms, map_sum]
  rw [← Fintype.sum_equiv (conjGal ρ)]
  intro τ
  simp [conjGal]

/-- Conjugation by $\rho \in \mathrm{BaseAut}(L / K)$ commutes with `endAdjoint K L`. -/
theorem endAdjoint_conjAut (ρ : BaseAut K L) (T : L →ₗ[K] L) :
    endAdjoint K L (conjAut ρ T) = conjAut ρ (endAdjoint K L T) := by
  refine ((eq_endAdjoint_iff (conjAut ρ T) (conjAut ρ (endAdjoint K L T))).mpr fun x y ↦ ?_).symm
  apply (algebraMap K L).injective
  have h1 : conjAut ρ T x * y = ρ.1 (T (ρ.1.symm x) * ρ.1.symm y) := by
    simp [map_mul, RingEquiv.apply_symm_apply]
  have h2 : x * conjAut ρ (endAdjoint K L T) y =
      ρ.1 (ρ.1.symm x * endAdjoint K L T (ρ.1.symm y)) := by
    simp [map_mul, RingEquiv.apply_symm_apply]
  rw [h1, h2, trace_conjAut_apply, trace_conjAut_apply, trace_endAdjoint]

end EndAdjointMoreAPI

end EndAdjoint

/-! ### 4. Rank-Metric Code Equivalence and Invariants -/

section CodeEquivalence

/-- Two rank-metric codes $C_1, C_2 \subseteq \mathrm{End}_K(L)$ are *code-equivalent* if
$C_1 = \{ f_1 \circ \mathrm{conjAut}(\rho, g) \circ f_2 \mid g \in C_2 \}$ for some
$f_1, f_2 \in \mathrm{GL}_K(L)$ and $\rho \in \mathrm{BaseAut}(L / K)$. -/
def AreEquivalentCodes (K L : Type*) [Field K] [Field L] [Algebra K L]
    (C₁ C₂ : Set (L →ₗ[K] L)) : Prop :=
  ∃ (f₁ f₂ : (L →ₗ[K] L)ˣ) (ρ : BaseAut K L),
    C₁ = (fun g ↦ (f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) '' C₂

section CodeEquivalenceDefs

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Unfolding characterization of `LinearizedRankMetric.AreEquivalentCodes`. -/
@[simp, grind =]
theorem areEquivalentCodes_iff (C₁ C₂ : Set (L →ₗ[K] L)) :
    AreEquivalentCodes K L C₁ C₂ ↔
      ∃ (f₁ f₂ : (L →ₗ[K] L)ˣ) (ρ : BaseAut K L),
        C₁ = (fun g ↦ (f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) '' C₂ :=
  Iff.rfl

/-- Two linearized polynomial codes $C_1 \subseteq \mathrm{LinearizedPoly}(K, L, \sigma_1)$ and
$C_2 \subseteq \mathrm{LinearizedPoly}(K, L, \sigma_2)$ are *code-equivalent* if their evaluation
images in $\mathrm{End}_K(L)$ are code-equivalent. -/
def AreEquivalentLinearizedCodes
    {σ₁ σ₂ : L ≃ₐ[K] L} (C₁ : Set (LinearizedPoly K L σ₁))
    (C₂ : Set (LinearizedPoly K L σ₂)) : Prop :=
  AreEquivalentCodes K L (eval '' C₁) (eval '' C₂)

/-- Unfolding characterization of `LinearizedRankMetric.AreEquivalentLinearizedCodes`. -/
@[simp, grind =]
theorem areEquivalentLinearizedCodes_iff {σ₁ σ₂ : L ≃ₐ[K] L}
    (C₁ : Set (LinearizedPoly K L σ₁)) (C₂ : Set (LinearizedPoly K L σ₂)) :
    AreEquivalentLinearizedCodes C₁ C₂ ↔ AreEquivalentCodes K L (eval '' C₁) (eval '' C₂) :=
  Iff.rfl

private noncomputable def conjAutUnits (ρ : BaseAut K L) :
    (L →ₗ[K] L)ˣ ≃* (L →ₗ[K] L)ˣ :=
  Units.mapEquiv (conjAutRingEquiv ρ).toMulEquiv

@[simp]
private lemma coe_conjAutUnits (ρ : BaseAut K L) (u : (L →ₗ[K] L)ˣ) :
    ((conjAutUnits ρ u : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) = conjAut ρ (u : L →ₗ[K] L) :=
  rfl

private lemma unit_comp_cancel (f₁ f₂ : (L →ₗ[K] L)ˣ) (g : L →ₗ[K] L) :
    ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) ∘ₗ
      ((f₁ : L →ₗ[K] L) ∘ₗ g ∘ₗ (f₂ : L →ₗ[K] L)) ∘ₗ
      ((f₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) = g := by
  simp [← Module.End.mul_eq_comp, mul_assoc]

end CodeEquivalenceDefs

/-- Code equivalence `AreEquivalentCodes K L` is an equivalence relation. -/
theorem areEquivalentCodes_equivalence (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Equivalence (AreEquivalentCodes K L) where
  refl C := ⟨1, 1, 1, by
    ext g
    simp [← Module.End.mul_eq_comp]⟩
  symm {C₁ C₂} := by
    rintro ⟨f₁, f₂, ρ, rfl⟩
    let u₁ : (L →ₗ[K] L)ˣ := conjAutUnits ρ⁻¹ f₁
    let u₂ : (L →ₗ[K] L)ˣ := conjAutUnits ρ⁻¹ f₂
    refine ⟨u₁⁻¹, u₂⁻¹, ρ⁻¹, ?_⟩
    have hcancel : ∀ h : L →ₗ[K] L,
        ((u₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) ∘ₗ
          conjAut ρ⁻¹ ((f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ h ∘ₗ (f₂ : L →ₗ[K] L)) ∘ₗ
          ((u₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) = h := by
      intro h
      have hconj : conjAut ρ⁻¹ ((f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ h ∘ₗ (f₂ : L →ₗ[K] L)) =
          (u₁ : L →ₗ[K] L) ∘ₗ h ∘ₗ (u₂ : L →ₗ[K] L) := by
        simp [u₁, u₂]
      rw [hconj, unit_comp_cancel u₁ u₂ h]
    ext g
    simp only [Set.mem_image]
    refine ⟨fun hg ↦ ⟨_, ⟨g, hg, rfl⟩, hcancel g⟩, ?_⟩
    rintro ⟨_, ⟨h, hh, rfl⟩, heq⟩
    rw [← heq, hcancel h]
    exact hh
  trans {C₁ C₂ C₃} := by
    rintro ⟨f₁, f₂, ρ, rfl⟩ ⟨g₁, g₂, τ, rfl⟩
    refine ⟨f₁ * conjAutUnits ρ g₁, conjAutUnits ρ g₂ * f₂, ρ * τ, ?_⟩
    ext h
    simp only [Set.mem_image, Units.val_mul, coe_conjAutUnits, conjAut_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp only [Module.End.mul_eq_comp, conjAut_comp, LinearMap.comp_assoc]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, by
        simp only [Module.End.mul_eq_comp, conjAut_comp, LinearMap.comp_assoc]⟩

section CodeEquivalenceProps

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Over a finite base field $K$, code equivalence quantifies over arbitrary ring automorphisms
$\rho \in \mathrm{Aut}(L)$. -/
theorem areEquivalentCodes_iff_finite [Finite K] (C₁ C₂ : Set (L →ₗ[K] L)) :
    AreEquivalentCodes K L C₁ C₂ ↔
      ∃ (f₁ f₂ : (L →ₗ[K] L)ˣ) (ρ : L ≃+* L),
        C₁ = (fun g ↦ (f₁ : L →ₗ[K] L) ∘ₗ
          conjAut (baseAutEquivRingEquiv.symm ρ) g ∘ₗ (f₂ : L →ₗ[K] L)) '' C₂ := by
  refine ⟨fun ⟨f₁, f₂, ρ, h⟩ ↦ ⟨f₁, f₂, baseAutEquivRingEquiv ρ, ?_⟩,
    fun ⟨f₁, f₂, ρ, h⟩ ↦ ⟨f₁, f₂, baseAutEquivRingEquiv.symm ρ, h⟩⟩
  simpa only [MulEquiv.symm_apply_apply] using h

/-- Over finite fields $K \subseteq L$, two linearized codes with the same cyclic Galois
generator $\sigma$ are equivalent if and only if
$C_1 = \{ f_1 \cdot g^\rho \cdot f_2 \mid g \in C_2 \}$ for some
$f_1, f_2 \in \mathrm{LinearizedPoly}(K, L, \sigma)^\times$ and $\rho \in \mathrm{Aut}(L)$. -/
theorem areEquivalentLinearizedCodes_same_gen_iff [Finite K] [Finite L]
    {σ : L ≃ₐ[K] L} [hσ : Fact (IsGaloisGenerator K L σ)]
    (C₁ C₂ : Set (LinearizedPoly K L σ)) :
    AreEquivalentLinearizedCodes C₁ C₂ ↔
      ∃ (f₁ f₂ : (LinearizedPoly K L σ)ˣ) (ρ : L ≃+* L),
        C₁ = (fun g ↦ (f₁ : LinearizedPoly K L σ) * polyTwist σ ρ g *
          (f₂ : LinearizedPoly K L σ)) '' C₂ := by
  let e : LinearizedPoly K L σ ≃+* (L →ₗ[K] L) := evalAlgEquiv.toRingEquiv
  let eu : (LinearizedPoly K L σ)ˣ ≃* (L →ₗ[K] L)ˣ := Units.mapEquiv e.toMulEquiv
  have he : ∀ p : LinearizedPoly K L σ, e p = eval p := fun _ ↦ rfl
  have heu : ∀ f : (LinearizedPoly K L σ)ˣ,
      ((eu f : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) = eval (f : LinearizedPoly K L σ) := fun _ ↦ rfl
  have heu_symm : ∀ u : (L →ₗ[K] L)ˣ,
      ((eu.symm u : (LinearizedPoly K L σ)ˣ) : LinearizedPoly K L σ) =
        e.symm (u : L →ₗ[K] L) := fun _ ↦ rfl
  have hmem₁ : ∀ g : LinearizedPoly K L σ, g ∈ C₁ ↔ eval g ∈ eval '' C₁ :=
    fun g ↦ ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨g', hg', heq⟩ ↦ (e.injective heq) ▸ hg'⟩
  rw [areEquivalentLinearizedCodes_iff, areEquivalentCodes_iff_finite]
  refine ⟨fun ⟨u₁, u₂, ρ, h⟩ ↦ ⟨eu.symm u₁, eu.symm u₂, ρ, ?_⟩,
    fun ⟨f₁, f₂, ρ, h⟩ ↦ ⟨eu f₁, eu f₂, ρ, ?_⟩⟩
  · have hmap : ∀ g' : LinearizedPoly K L σ,
        eval ((eu.symm u₁ : LinearizedPoly K L σ) * polyTwist σ ρ g' *
          (eu.symm u₂ : LinearizedPoly K L σ)) =
        (u₁ : L →ₗ[K] L) ∘ₗ conjAut (baseAutEquivRingEquiv.symm ρ) (eval g') ∘ₗ
          (u₂ : L →ₗ[K] L) := by
      intro g'
      rw [eval_mul hσ.out, eval_mul hσ.out, heu_symm, heu_symm, ← he (e.symm _), ← he (e.symm _),
        e.apply_symm_apply, e.apply_symm_apply]
      have htw : eval (polyTwist σ ρ g') = conjAut (baseAutEquivRingEquiv.symm ρ) (eval g') :=
        eval_polyTwist (K := K) (L := L) (σ := σ) (baseAutEquivRingEquiv.symm ρ) g'
      rw [htw, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc]
    ext g
    rw [hmem₁ g, h]
    simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨g', hg', rfl⟩, hg⟩
      exact ⟨g', hg', e.injective ((hmap g').trans hg)⟩
    · rintro ⟨g', hg', rfl⟩
      exact ⟨eval g', ⟨g', hg', rfl⟩, (hmap g').symm⟩
  · have hmap : ∀ g' : LinearizedPoly K L σ,
        eval ((f₁ : LinearizedPoly K L σ) * polyTwist σ ρ g' *
          (f₂ : LinearizedPoly K L σ)) =
        ((eu f₁ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) ∘ₗ
          conjAut (baseAutEquivRingEquiv.symm ρ) (eval g') ∘ₗ
          ((eu f₂ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) := by
      intro g'
      rw [eval_mul hσ.out, eval_mul hσ.out, heu, heu]
      have htw : eval (polyTwist σ ρ g') = conjAut (baseAutEquivRingEquiv.symm ρ) (eval g') :=
        eval_polyTwist (K := K) (L := L) (σ := σ) (baseAutEquivRingEquiv.symm ρ) g'
      rw [htw, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc]
    rw [h]
    ext T
    simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨g', hg', rfl⟩, rfl⟩
      exact ⟨eval g', ⟨g', hg', rfl⟩, (hmap g').symm⟩
    · rintro ⟨_, ⟨g', hg', rfl⟩, rfl⟩
      exact ⟨_, ⟨g', hg', rfl⟩, hmap g'⟩

private lemma endRk_comp_unit_left (f₁ : (L →ₗ[K] L)ˣ) (T : L →ₗ[K] L) :
    endRk ((f₁ : L →ₗ[K] L) ∘ₗ T) = endRk T := by
  let e : L ≃ₗ[K] L :=
    { toFun := (f₁ : L →ₗ[K] L)
      invFun := ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L)
      left_inv := fun x ↦ by
        change ((f₁⁻¹ * f₁ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) x = x
        simp
      right_inv := fun x ↦ by
        change ((f₁ * f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) x = x
        simp
      map_add' := map_add _
      map_smul' := map_smul _ }
  rw [endRk_def, endRk_def, LinearMap.range_comp]
  exact e.finrank_map_eq (LinearMap.range T)

private lemma endRk_comp_unit_right (T : L →ₗ[K] L) (f₂ : (L →ₗ[K] L)ˣ) :
    endRk (T ∘ₗ (f₂ : L →ₗ[K] L)) = endRk T := by
  have hsurj : Function.Surjective (f₂ : L →ₗ[K] L) := fun y ↦ ⟨(f₂⁻¹ : (L →ₗ[K] L)ˣ).1 y, by
    change ((f₂ * f₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) y = y
    simp⟩
  rw [endRk_def, endRk_def, LinearMap.range_comp_of_range_eq_top T
    (LinearMap.range_eq_top.mpr hsurj)]

/-- Left and right composition by units of $\mathrm{End}_K(L)$ together with conjugation by
$\rho \in \mathrm{BaseAut}(L / K)$ preserves $K$-rank. -/
theorem endRk_equiv_map (f₁ f₂ : (L →ₗ[K] L)ˣ) (ρ : BaseAut K L) (T : L →ₗ[K] L) :
    endRk ((f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ T ∘ₗ (f₂ : L →ₗ[K] L)) = endRk T := by
  rw [endRk_comp_unit_left, endRk_comp_unit_right, endRk_conjAut]

/-- For any $f_1, f_2 \in \mathrm{GL}_K(L)$ and $\rho \in \mathrm{BaseAut}(L / K)$, the code
equivalence map $g \mapsto f_1 \circ \mathrm{conjAut}(\rho, g) \circ f_2$ is injective on
$\mathrm{End}_K(L)$. -/
theorem equiv_map_injective (f₁ f₂ : (L →ₗ[K] L)ˣ) (ρ : BaseAut K L) :
    Function.Injective
      (fun g : L →ₗ[K] L ↦ (f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) := by
  intro g₁ g₂ h
  have h1 := congrArg (fun T ↦ ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) ∘ₗ T ∘ₗ
    ((f₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L)) h
  dsimp only at h1
  rw [unit_comp_cancel f₁ f₂ (conjAut ρ g₁), unit_comp_cancel f₁ f₂ (conjAut ρ g₂)] at h1
  exact (conjAutRingEquiv ρ).injective h1

/-- Code-equivalent codes have equal cardinality. -/
theorem card_eq_of_areEquivalentCodes {C₁ C₂ : Set (L →ₗ[K] L)}
    (h : AreEquivalentCodes K L C₁ C₂) :
    Nat.card C₁ = Nat.card C₂ := by
  rcases h with ⟨f₁, f₂, ρ, rfl⟩
  exact Nat.card_image_of_injective (equiv_map_injective f₁ f₂ ρ) C₂

/-- Code-equivalent codes have equal minimum rank distance. -/
theorem minRankDist_eq_of_areEquivalentCodes {C₁ C₂ : Set (L →ₗ[K] L)}
    (h : AreEquivalentCodes K L C₁ C₂) :
    minRankDist C₁ = minRankDist C₂ := by
  rcases h with ⟨f₁, f₂, ρ, rfl⟩
  rw [minRankDist_def, minRankDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, hne, rfl⟩
    refine ⟨g₁, hg₁, g₂, hg₂, fun heq ↦ hne (heq ▸ rfl), ?_⟩
    have hdiff : ((f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g₁ ∘ₗ (f₂ : L →ₗ[K] L)) -
        ((f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g₂ ∘ₗ (f₂ : L →ₗ[K] L)) =
        (f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ (g₁ - g₂) ∘ₗ (f₂ : L →ₗ[K] L) := by
      simp only [conjAut_sub, LinearMap.sub_comp, LinearMap.comp_sub]
    rw [hdiff, endRk_equiv_map]
  · rintro ⟨g₁, hg₁, g₂, hg₂, hne, rfl⟩
    refine ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩,
      fun heq ↦ hne (equiv_map_injective f₁ f₂ ρ heq), ?_⟩
    have hdiff : ((f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g₁ ∘ₗ (f₂ : L →ₗ[K] L)) -
        ((f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g₂ ∘ₗ (f₂ : L →ₗ[K] L)) =
        (f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ (g₁ - g₂) ∘ₗ (f₂ : L →ₗ[K] L) := by
      simp only [conjAut_sub, LinearMap.sub_comp, LinearMap.comp_sub]
    rw [hdiff, endRk_equiv_map]

/-- Code equivalence preserves the Maximum Rank Distance (`IsMRD`) property. -/
theorem isMRD_iff_of_areEquivalentCodes {C₁ C₂ : Set (L →ₗ[K] L)}
    (h : AreEquivalentCodes K L C₁ C₂) :
    IsMRD K L C₁ ↔ IsMRD K L C₂ := by
  simp only [isMRD_iff, card_eq_of_areEquivalentCodes h, minRankDist_eq_of_areEquivalentCodes h]

/-- Code-equivalent codes have equal cardinality, minimum rank distance, and MRD status. -/
theorem areEquivalentCodes_endRk {C₁ C₂ : Set (L →ₗ[K] L)}
    (h : AreEquivalentCodes K L C₁ C₂) :
    Nat.card C₁ = Nat.card C₂ ∧ minRankDist C₁ = minRankDist C₂ ∧
      (IsMRD K L C₁ ↔ IsMRD K L C₂) :=
  ⟨card_eq_of_areEquivalentCodes h, minRankDist_eq_of_areEquivalentCodes h,
    isMRD_iff_of_areEquivalentCodes h⟩

private noncomputable def endAdjointUnit [FiniteDimensional K L] [IsGalois K L]
    (u : (L →ₗ[K] L)ˣ) : (L →ₗ[K] L)ˣ where
  val := endAdjoint K L (u : L →ₗ[K] L)
  inv := endAdjoint K L ((u⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L)
  val_inv := by
    rw [← endAdjoint_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, endAdjoint_one]
  inv_val := by
    rw [← endAdjoint_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, endAdjoint_one]

/-- Taking the trace adjoint `endAdjoint K L` preserves code equivalence. -/
theorem areEquivalentCodes_endAdjoint [FiniteDimensional K L] [IsGalois K L]
    {C₁ C₂ : Set (L →ₗ[K] L)} (h : AreEquivalentCodes K L C₁ C₂) :
    AreEquivalentCodes K L (endAdjoint K L '' C₁) (endAdjoint K L '' C₂) := by
  rcases h with ⟨f₁, f₂, ρ, rfl⟩
  refine ⟨endAdjointUnit f₂, endAdjointUnit f₁, ρ, ?_⟩
  ext T
  simp only [Set.mem_image, endAdjointUnit]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨endAdjoint K L g, ⟨g, hg, rfl⟩, ?_⟩
    rw [endAdjoint_comp, endAdjoint_comp, endAdjoint_conjAut, LinearMap.comp_assoc]
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨_, ⟨g, hg, rfl⟩, ?_⟩
    rw [endAdjoint_comp, endAdjoint_comp, endAdjoint_conjAut, LinearMap.comp_assoc]

end CodeEquivalenceProps

end CodeEquivalence

/-! ### 5. Concrete Witnesses over $\mathbb{F}_4 / \mathbb{F}_2$ -/

section ConcreteWitnesses

open Polynomial

private noncomputable abbrev gf4PolyEq : (ZMod 2)[X] := X ^ 2 + X + 1

private lemma gf4PolyEq_natDegree : gf4PolyEq.natDegree = 2 := by
  dsimp [gf4PolyEq]; rw [add_assoc]; compute_degree!

private lemma gf4PolyEq_monic : gf4PolyEq.Monic := by
  dsimp [gf4PolyEq]; rw [add_assoc]; monicity!

private lemma gf4Eq_char_two {F : Type*} [Field F] [Algebra (ZMod 2) F] : (1 : F) + 1 = 0 := by
  rw [← map_one (algebraMap (ZMod 2) F), ← map_add, show (1 : ZMod 2) + 1 = 0 from rfl, map_zero]

private lemma gf4Eq_self_add {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) : x + x = 0 := by
  calc x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [gf4Eq_char_two, zero_mul]

private lemma exists_root_gf4PolyEq : ∃ α : SplittingField gf4PolyEq, α ^ 2 = α + 1 := by
  let F4 := SplittingField gf4PolyEq
  have hsplits : Splits (gf4PolyEq.map (algebraMap (ZMod 2) F4)) :=
    SplittingField.splits gf4PolyEq
  have hcard : (gf4PolyEq.map (algebraMap (ZMod 2) F4)).roots.card = 2 := by
    rw [← hsplits.natDegree_eq_card_roots, natDegree_map, gf4PolyEq_natDegree]
  have hpos : 0 < (gf4PolyEq.map (algebraMap (ZMod 2) F4)).roots.card := by omega
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpos)
  rw [mem_roots (gf4PolyEq_monic.map _).ne_zero, IsRoot.def] at hα
  have h0 : α ^ 2 + α + 1 = 0 := by simpa using hα
  refine ⟨α, ?_⟩
  calc α ^ 2 = (α ^ 2 + α + 1) + (α + 1) - (α + α) - (1 + 1) := by ring
    _ = α + 1 := by rw [h0, gf4Eq_self_add α, gf4Eq_char_two]; ring

private lemma gf4Eq_frob_root :
    ∃ α : SplittingField gf4PolyEq,
      frobeniusAlgEquiv (ZMod 2) (SplittingField gf4PolyEq) α = α + 1 := by
  obtain ⟨α, hα_sq⟩ := exists_root_gf4PolyEq
  exact ⟨α, by simp [frobeniusAlgEquiv_apply, hα_sq]⟩

private lemma gf4Eq_ne_add_one {F : Type*} [Field F] (x : F) : x + 1 ≠ x := fun h ↦
  one_ne_zero (by
    calc (1 : F) = (x + 1) - x := by ring
      _ = x - x := by rw [h]
      _ = 0 := sub_self x)

/-- Positive code-equivalence witness over $\mathbb{F}_4 / \mathbb{F}_2$: the two distinct
$1$-dimensional $\mathbb{F}_4$-subspaces $\mathrm{span}_{\mathbb{F}_4}\{\mathrm{id}\}$ and
$\mathrm{span}_{\mathbb{F}_4}\{\sigma\}$ are code-equivalent. -/
theorem exists_areEquivalentCodes_gf4 :
    let F4 := SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])
    ∃ C₁ C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4),
      C₁ ≠ C₂ ∧ AreEquivalentCodes (ZMod 2) F4 (C₁ : Set _) (C₂ : Set _) := by
  let F4 := SplittingField gf4PolyEq
  let σ := frobeniusAlgEquiv (ZMod 2) F4
  let C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4) := Submodule.span F4 {(1 : F4 →ₗ[ZMod 2] F4)}
  let C₁ : Submodule F4 (F4 →ₗ[ZMod 2] F4) := Submodule.span F4 {σ.toLinearMap}
  refine ⟨C₁, C₂, ?_, ?_⟩
  · intro heq
    have hmem : σ.toLinearMap ∈ C₁ := Submodule.subset_span (Set.mem_singleton _)
    rw [heq] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := DFunLike.congr_fun hc (1 : F4)
    change c * (1 : F4) = σ 1 at h1
    rw [mul_one, map_one] at h1
    obtain ⟨α, hσα⟩ := gf4Eq_frob_root
    have hα := DFunLike.congr_fun hc α
    change c * α = σ α at hα
    rw [h1, one_mul] at hα
    exact gf4Eq_ne_add_one α (hσα ▸ hα.symm)
  · let uσ : (F4 →ₗ[ZMod 2] F4)ˣ :=
      { val := σ.toLinearMap
        inv := σ.symm.toLinearMap
        val_inv := by ext x; simp
        inv_val := by ext x; simp }
    refine ⟨uσ, 1, 1, ?_⟩
    ext T
    simp only [C₁, C₂, Set.mem_image, SetLike.mem_coe, conjAut_one, Units.val_one,
      Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩
      refine ⟨σ.symm c • (1 : F4 →ₗ[ZMod 2] F4), ⟨σ.symm c, rfl⟩, ?_⟩
      ext x
      simp [uσ, Algebra.smul_def]
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨σ c, ?_⟩
      ext x
      simp [uσ, Algebra.smul_def]

private lemma irreducible_gf4PolyEq : Irreducible gf4PolyEq := by
  have hdeg := gf4PolyEq_natDegree
  rw [gf4PolyEq_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  rw [mem_roots gf4PolyEq_monic.ne_zero, IsRoot.def] at ha
  have h0 : Polynomial.eval a (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := ha
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h0
  fin_cases a <;> revert h0 <;> decide

private lemma gf4Eq_finrank : Module.finrank (ZMod 2) (SplittingField gf4PolyEq) = 2 := by
  let K4 := AdjoinRoot gf4PolyEq
  have : Fact (Irreducible gf4PolyEq) := ⟨irreducible_gf4PolyEq⟩
  let β := AdjoinRoot.root gf4PolyEq
  have hβ0 : β ^ 2 + β + 1 = 0 := by simpa using AdjoinRoot.eval₂_root gf4PolyEq
  have hsplits : Splits (gf4PolyEq.map (algebraMap (ZMod 2) K4)) := by
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr (by rw [IsRoot.def]; simpa using hβ0) :
      (X - C β) ∣ gf4PolyEq.map (algebraMap (ZMod 2) K4))
    have hq_ne : q ≠ 0 := by
      rintro rfl; rw [mul_zero] at hq
      exact (gf4PolyEq_monic.map (algebraMap (ZMod 2) K4)).ne_zero hq
    have hq_deg : q.natDegree = 1 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [natDegree_map, gf4PolyEq_natDegree, natDegree_mul (X_sub_C_ne_zero β) hq_ne,
        natDegree_X_sub_C] at h1
      omega
    rw [hq]; exact Splits.mul (Splits.X_sub_C β) (Splits.of_natDegree_le_one (by omega))
  have hadj : Algebra.adjoin (ZMod 2) (gf4PolyEq.rootSet K4) = ⊤ := by
    rw [eq_top_iff]; intro x hx; clear hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ ?_ n)
      exact Algebra.subset_adjoin ((mem_rootSet_of_ne gf4PolyEq_monic.ne_zero).mpr
        (by simpa [aeval_def] using hβ0))
  have his : IsSplittingField (ZMod 2) K4 gf4PolyEq := ⟨hsplits, hadj⟩
  let e : K4 ≃ₐ[ZMod 2] SplittingField gf4PolyEq := IsSplittingField.algEquiv K4 gf4PolyEq
  rw [← e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis gf4PolyEq_monic.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim gf4PolyEq_monic.ne_zero, gf4PolyEq_natDegree]

private lemma exists_not_areEquivalentCodes_of_finrank_two
    (F4 : Type*) [Field F4] [Finite F4] [Algebra (ZMod 2) F4]
    (hfin : Module.finrank (ZMod 2) F4 = 2)
    (α : F4) (hσα : frobeniusAlgEquiv (ZMod 2) F4 α = α + 1) :
    ∃ C₁ C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4),
      Module.finrank F4 C₁ = 1 ∧ Module.finrank F4 C₂ = 1 ∧
      ¬ AreEquivalentCodes (ZMod 2) F4 (C₁ : Set _) (C₂ : Set _) := by
  let σ := frobeniusAlgEquiv (ZMod 2) F4
  have hgen := isGaloisGenerator_frobeniusAlgEquiv (ZMod 2) F4
  let C₁ : Submodule F4 (F4 →ₗ[ZMod 2] F4) := Submodule.span F4 {(1 : F4 →ₗ[ZMod 2] F4)}
  have hdim₁ : Module.finrank F4 C₁ = 1 := finrank_span_singleton one_ne_zero
  have hmrd₁ : IsMRD (ZMod 2) F4 (C₁ : Set _) := by
    rw [isMRD_submodule_iff C₁ hdim₁ le_rfl (by rw [hfin]; norm_num)]
    intro T hT hT0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hT
    have hc : c ≠ 0 := by rintro rfl; exact hT0 (zero_smul F4 _)
    have hrange : LinearMap.range (c • (1 : F4 →ₗ[ZMod 2] F4)) = ⊤ := by
      rw [eq_top_iff]; intro y _; exact ⟨c⁻¹ * y, by simp [mul_inv_cancel_left₀ hc]⟩
    rw [endRk_def, hrange, finrank_top, hfin]
  let T₀ : F4 →ₗ[ZMod 2] F4 := eval (σ := σ) (frobMonomial 1 1 + frobMonomial 0 1)
  have hT₀_α : T₀ α = 1 := by
    simp only [T₀, eval_add, LinearMap.add_apply, eval_frobMonomial hgen, zpow_one, zpow_zero,
      AlgEquiv.one_apply, one_mul]
    change σ α + α = 1
    rw [hσα, add_assoc, add_comm 1 α, ← add_assoc, gf4Eq_self_add α, zero_add]
  have hT₀_ne : T₀ ≠ 0 := fun h0 ↦
    one_ne_zero (show (1 : F4) = 0 by rw [← hT₀_α, h0, LinearMap.zero_apply])
  let C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4) := Submodule.span F4 {T₀}
  have hdim₂ : Module.finrank F4 C₂ = 1 := finrank_span_singleton hT₀_ne
  have hmrd₂ : ¬ IsMRD (ZMod 2) F4 (C₂ : Set _) := by
    rw [isMRD_submodule_iff C₂ hdim₂ le_rfl (by rw [hfin]; norm_num)]
    push Not
    refine ⟨T₀, Submodule.subset_span (Set.mem_singleton T₀), hT₀_ne, ?_⟩
    have hT₀_1 : T₀ 1 = 0 := by
      simpa [T₀, eval_frobMonomial hgen] using (gf4Eq_char_two (F := F4))
    have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker T₀) := by
      have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {(1 : F4)}) = 1 :=
        finrank_span_singleton one_ne_zero
      exact h1 ▸ Submodule.finrank_mono
        (Submodule.span_le.mpr fun _ h ↦ by rcases h with rfl; exact hT₀_1)
    have hrn : endRk T₀ + Module.finrank (ZMod 2) (LinearMap.ker T₀) = Module.finrank (ZMod 2) F4 :=
      LinearMap.finrank_range_add_finrank_ker T₀
    rw [hfin] at hrn ⊢; omega
  exact ⟨C₁, C₂, hdim₁, hdim₂, fun heq ↦ hmrd₂ ((isMRD_iff_of_areEquivalentCodes heq).mp hmrd₁)⟩

/-- Negative code-equivalence witness over $\mathbb{F}_4 / \mathbb{F}_2$: two $1$-dimensional
$\mathbb{F}_4$-subspaces of $\mathrm{End}_{\mathbb{F}_2}(\mathbb{F}_4)$ — the MRD identity code
and the non-MRD trace code — are not code-equivalent. -/
theorem exists_not_areEquivalentCodes_gf4 :
    let F4 := SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])
    ∃ C₁ C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4),
      Module.finrank F4 C₁ = 1 ∧ Module.finrank F4 C₂ = 1 ∧
      ¬ AreEquivalentCodes (ZMod 2) F4 (C₁ : Set _) (C₂ : Set _) := by
  have : Finite (SplittingField gf4PolyEq) := Module.finite_of_finite (ZMod 2)
  obtain ⟨α, hσα⟩ := gf4Eq_frob_root
  exact exists_not_areEquivalentCodes_of_finrank_two
    (SplittingField gf4PolyEq) gf4Eq_finrank α hσα

end ConcreteWitnesses

end LinearizedRankMetric
