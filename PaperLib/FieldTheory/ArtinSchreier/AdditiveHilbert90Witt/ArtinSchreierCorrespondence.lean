module

public import PaperLib.Algebra.CharP.ArtinSchreier
public import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Algebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.ArtinSchreier.Basic

/-!
# Additive Hilbert's Theorem 90 and the Artin–Schreier Correspondence

Core Artin–Schreier theory in prime characteristic `p` under standard Lean axioms, built directly
on `ExpChar.artinSchreierHom` (`PaperLib.Algebra.CharP.ArtinSchreier`),
`Polynomial.artinSchreierPoly` (`PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Algebra`),
`TauCeti.FieldTheory.ArtinSchreier.Basic`, and `Mathlib`:

1. **Operator kernel, `(ZMod p)`-linearity, and cokernel**: `(ZMod p)`-linear map
   `artinSchreierHomLinearMap` of `ExpChar.artinSchreierHom`, `ker ℘ ≃+ ZMod p`
   (`artinSchreierHomKerEquivZMod`), and the `(ZMod p)`-vector space `ArtinSchreierCoker K p`.
2. **Polynomial dichotomy & cyclic Galois action**: `Polynomial.artinSchreierPoly p a`
   (`X ^ p - X - C a`) is exclusively irreducible (cyclic degree-`p` Galois) or splits completely
   over `K` (`a ∈ (ExpChar.artinSchreierHom K p).range`).
3. **Additive Hilbert's Theorem 90**: `Algebra.trace K L β = 0 ↔ ∃ γ, β = σ γ - γ` for finite
   cyclic Galois `L / K`, and cyclic degree-`p` Artin–Schreier classification.
4. **Perfect pairing & correspondence**: `Gal(L/K) × W → ZMod p`, `Gal ≃* Multiplicative (Dual W)`,
   `[K(℘⁻¹(W)) : K] = p ^ dim W`, `elemAbelianPOrderIso`, and witnesses over `ZMod 2`, `ZMod 3`,
   and degree-`4` cyclic `𝔽₁₆ / 𝔽₂`.
-/

open Polynomial IntermediateField
open scoped IntermediateField
public section

namespace PaperLib.FieldTheory.ArtinSchreierKummerReal
private theorem map_zmodCast {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S]
    (p : ℕ) [CharP R p] [CharP S p] (φ : F) (c : ZMod p) :
    φ (ZMod.cast c : R) = (ZMod.cast c : S) := by
  have h : (RingHomClass.toRingHom φ).comp (ZMod.castHom (dvd_rfl : p ∣ p) R) =
      ZMod.castHom (dvd_rfl : p ∣ p) S := Subsingleton.elim _ _
  simpa using RingHom.congr_fun h c

private theorem mem_fixedField_zpowers_of_fix {K L : Type*} [Field K] [Field L] [Algebra K L]
    {σ : Gal(L/K)} {x : L} (hx : σ x = x) :
    x ∈ IntermediateField.fixedField (Subgroup.zpowers σ) := by
  rintro ⟨τ, hτ⟩; rcases Subgroup.mem_zpowers_iff.mp hτ with ⟨k, rfl⟩
  change (σ ^ k) x = x; clear hτ
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [zpow_add_one, AlgEquiv.mul_apply, hx, ih]
  | pred _ ih =>
    rw [zpow_sub_one, AlgEquiv.mul_apply,
      show σ⁻¹ x = x from σ.injective (by simpa using hx.symm), ih]

private theorem adjoin_eq_top_of_le_map {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {E : IntermediateField K Ω} {S : Set E} (hle : E ≤ (IntermediateField.adjoin K S).map E.val) :
    IntermediateField.adjoin K S = ⊤ := top_unique fun x _ ↦ by
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).mp (hle x.2); exact Subtype.ext hyx ▸ hy

private def dualToMultHom {G : Type*} [CommGroup G] {p : ℕ} [Module (ZMod p) (Additive G)]
    (φ : Module.Dual (ZMod p) (Additive G)) : G →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (φ (Additive.ofMul g))
  map_one' := by simp
  map_mul' _ _ := by simp [map_add]

private theorem natCard_hom_zmod_eq_aux {G : Type*} [CommGroup G] [Finite G] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) (Additive G)] :
    Finite (G →* Multiplicative (ZMod p)) ∧
      Nat.card (G →* Multiplicative (ZMod p)) = Nat.card G := by
  have : Finite (Additive G) := Finite.of_equiv _ Additive.ofMul
  have : FiniteDimensional (ZMod p) (Additive G) := Module.Finite.of_finite
  let e : (G →* Multiplicative (ZMod p)) ≃ Module.Dual (ZMod p) (Additive G) :=
    { toFun := fun χ ↦ ⟨⟨fun g ↦ Multiplicative.toAdd (χ (Additive.toMul g)),
        fun _ _ ↦ by simp [map_mul]⟩, fun r g ↦ by
          have hr : r • g = r.val • g := by
            conv_lhs => rw [← ZMod.natCast_zmod_val r]
            exact Nat.cast_smul_eq_nsmul (ZMod p) r.val g
          change Multiplicative.toAdd (χ (Additive.toMul (r • g))) =
            r * Multiplicative.toAdd (χ (Additive.toMul g))
          rw [hr, show Additive.toMul (r.val • g) = (Additive.toMul g) ^ r.val from rfl,
            map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]⟩
      invFun := dualToMultHom
      left_inv := fun _ ↦ by ext; simp [dualToMultHom]
      right_inv := fun _ ↦ by ext; simp [dualToMultHom] }
  refine ⟨Finite.of_injective (fun f : G →* Multiplicative (ZMod p) ↦ (f : G → _))
    DFunLike.coe_injective, ?_⟩
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod p), Subspace.dual_finrank_eq,
    ← Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_congr Additive.toMul]

private theorem exists_char_ne_one_aux {G : Type*} [CommGroup G] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) (Additive G)] {σ : G} (hσ : σ ≠ 1) :
    ∃ χ : G →* Multiplicative (ZMod p), χ σ ≠ 1 ∧ Function.Surjective χ := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (ZMod p)
    (show Additive.ofMul σ ≠ (0 : Additive G) from fun h ↦ hσ (Additive.ofMul.injective h))
  refine ⟨dualToMultHom φ, fun h ↦ hφ (congrArg Multiplicative.toAdd h), fun y ↦
    ⟨Additive.toMul ((Multiplicative.toAdd y * (φ (Additive.ofMul σ))⁻¹) • Additive.ofMul σ),
      Multiplicative.toAdd.injective (by
        change φ ((Multiplicative.toAdd y * (φ (Additive.ofMul σ))⁻¹) • Additive.ofMul σ) = _
        rw [map_smul, smul_eq_mul, inv_mul_cancel_right₀ hφ])⟩⟩

/-! ### 1. Additive Artin–Schreier Operator Linearity, Kernel, and Cokernel -/

section ArtinSchreierOperator

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Elementwise `(ZMod p)`-linearity of `ExpChar.artinSchreierHom`. -/
theorem artinSchreierHom_zmodCast_mul (c : ZMod p) (x : K) :
    ExpChar.artinSchreierHom K p ((ZMod.cast c : K) * x) =
      (ZMod.cast c : K) * ExpChar.artinSchreierHom K p x := by
  have hc : (ZMod.cast c : K) ^ p = (ZMod.cast c : K) := by
    rw [show (ZMod.cast c : K) ^ p = (ZMod.cast (c ^ p) : K) by
      simpa using (map_pow (ZMod.castHom (dvd_rfl : p ∣ p) K) c p).symm, ZMod.pow_card]
  simp only [ExpChar.artinSchreierHom_apply, mul_pow, hc, mul_sub]

/-- The Artin–Schreier operator `℘(x) = x ^ p - x` as a `(ZMod p)`-linear map `K →ₗ[ZMod p] K`. -/
def artinSchreierHomLinearMap [Algebra (ZMod p) K] : K →ₗ[ZMod p] K where
  toFun := ExpChar.artinSchreierHom K p
  map_add' := (ExpChar.artinSchreierHom K p).map_add
  map_smul' c x := by
    have hsub : algebraMap (ZMod p) K = ZMod.castHom (dvd_rfl : p ∣ p) K := Subsingleton.elim _ _
    simp only [Algebra.smul_def, RingHom.id_apply, hsub, ZMod.castHom_apply]
    exact artinSchreierHom_zmodCast_mul K p c x

/-- Definitional formula for `artinSchreierHomLinearMap`. -/
theorem artinSchreierHomLinearMap_def [Algebra (ZMod p) K] :
    (artinSchreierHomLinearMap K p).toAddMonoidHom = ExpChar.artinSchreierHom K p := by rfl

/-- Pointwise evaluation of `artinSchreierHomLinearMap`. -/
@[simp, grind =]
theorem artinSchreierHomLinearMap_apply [Algebra (ZMod p) K] (x : K) :
    artinSchreierHomLinearMap K p x = x ^ p - x := ExpChar.artinSchreierHom_apply K p x

/-- Exact kernel identification: `ker ℘` is the additive subgroup of the prime subfield `𝔽_p`. -/
theorem artinSchreierHom_ker_eq_primeField :
    (ExpChar.artinSchreierHom K p).ker =
      (ZMod.castHom (dvd_rfl : p ∣ p) K).range.toAddSubgroup := by
  rw [← ExpChar.iterateArtinSchreierHom_one K p,
    ExpChar.ker_iterateArtinSchreierHom K p 1, ExpChar.frobeniusFixedSubring_one_eq_range_castHom]

/-- Membership in `ker ℘` is equivalent to lying in the image of `ZMod.cast : ZMod p → K`. -/
theorem artinSchreierHom_mem_ker_iff (x : K) :
    x ∈ (ExpChar.artinSchreierHom K p).ker ↔ ∃ c : ZMod p, x = (ZMod.cast c : K) := by
  rw [artinSchreierHom_ker_eq_primeField]; change x ∈ (ZMod.castHom (dvd_rfl : p ∣ p) K).range ↔ _
  simp only [RingHom.mem_range, ZMod.castHom_apply, eq_comm]

/-- Two elements have the same image under `℘` iff they differ by a prime-field element. -/
theorem artinSchreierHom_eq_iff (x y : K) :
    ExpChar.artinSchreierHom K p x = ExpChar.artinSchreierHom K p y ↔
      ∃ c : ZMod p, x = y + (ZMod.cast c : K) := by
  rw [show (ExpChar.artinSchreierHom K p x = ExpChar.artinSchreierHom K p y) ↔
      x - y ∈ (ExpChar.artinSchreierHom K p).ker by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero], artinSchreierHom_mem_ker_iff]
  exact exists_congr fun _ ↦ sub_eq_iff_eq_add'

private theorem mem_frobFixed_of_mem_ker {x : K} (hx : x ∈ (ExpChar.artinSchreierHom K p).ker) :
    x ∈ TauCeti.frobeniusFixedSubring K p 1 := by
  rwa [← ExpChar.iterateArtinSchreierHom_one K p,
    ExpChar.ker_iterateArtinSchreierHom K p 1] at hx

/-- Canonical additive isomorphism between `ker ℘` and `ZMod p`. -/
noncomputable def artinSchreierHomKerEquivZMod :
    (ExpChar.artinSchreierHom K p).ker ≃+ ZMod p where
  toFun x :=
    (ExpChar.frobeniusFixedSubringOneEquivZMod K p).symm ⟨x.1, mem_frobFixed_of_mem_ker K p x.2⟩
  invFun c := ⟨(ZMod.cast c : K), (artinSchreierHom_mem_ker_iff K p _).mpr ⟨c, rfl⟩⟩
  left_inv x := Subtype.ext <| by
    have h := ExpChar.coe_frobeniusFixedSubringOneEquivZMod_apply K p
      ((ExpChar.frobeniusFixedSubringOneEquivZMod K p).symm ⟨x.1, mem_frobFixed_of_mem_ker K p x.2⟩)
    simp only [RingEquiv.apply_symm_apply, ZMod.castHom_apply] at h; exact h.symm
  right_inv c := ExpChar.frobeniusFixedSubringOneEquivZMod_symm_cast K p c _
  map_add' x y := by
    simpa using map_add (ExpChar.frobeniusFixedSubringOneEquivZMod K p).symm
      ⟨x.1, mem_frobFixed_of_mem_ker K p x.2⟩ ⟨y.1, mem_frobFixed_of_mem_ker K p y.2⟩

/-- Inverse action of `artinSchreierHomKerEquivZMod`: `c ↦ (ZMod.cast c : K)`. -/
@[simp, grind =]
theorem artinSchreierHomKerEquivZMod_symm_apply (c : ZMod p) :
    ((artinSchreierHomKerEquivZMod K p).symm c : K) = (ZMod.cast c : K) := by rfl

/-- Casting the image of `artinSchreierHomKerEquivZMod` back into `K` recovers the element. -/
@[simp, grind =]
theorem zmodCast_artinSchreierHomKerEquivZMod (x : (ExpChar.artinSchreierHom K p).ker) :
    (ZMod.cast (artinSchreierHomKerEquivZMod K p x) : K) = x.1 := by
  simpa only [artinSchreierHomKerEquivZMod_symm_apply] using
    congrArg Subtype.val ((artinSchreierHomKerEquivZMod K p).symm_apply_apply x)

/-- The kernel of `℘` has cardinality `p`. -/
theorem artinSchreierHom_natCard_ker : Nat.card (ExpChar.artinSchreierHom K p).ker = p := by
  rw [Nat.card_congr (artinSchreierHomKerEquivZMod K p).toEquiv, Nat.card_zmod]

/-- The Artin–Schreier cokernel `K ⧸ (ExpChar.artinSchreierHom K p).range` in prime characteristic
`p`. -/
@[expose] def ArtinSchreierCoker : Type _ := K ⧸ (ExpChar.artinSchreierHom K p).range

/-- Definitional unfolding of `ArtinSchreierCoker K p`. -/
theorem artinSchreierCoker_def :
    ArtinSchreierCoker K p = (K ⧸ (ExpChar.artinSchreierHom K p).range) := rfl

/-- Canonical additive commutative group structure on `ArtinSchreierCoker K p`. -/
instance instAddCommGroupArtinSchreierCoker : AddCommGroup (ArtinSchreierCoker K p) :=
  QuotientAddGroup.Quotient.addCommGroup (ExpChar.artinSchreierHom K p).range

/-- Canonical quotient additive homomorphism `K →+ ArtinSchreierCoker K p`. -/
@[expose] def artinSchreierCokerMk : K →+ ArtinSchreierCoker K p :=
  QuotientAddGroup.mk' (ExpChar.artinSchreierHom K p).range

/-- Definitional unfolding of `artinSchreierCokerMk`. -/
theorem artinSchreierCokerMk_def :
    artinSchreierCokerMk K p = QuotientAddGroup.mk' (ExpChar.artinSchreierHom K p).range := rfl

/-- The canonical projection `artinSchreierCokerMk` is surjective. -/
theorem artinSchreierCokerMk_surjective : Function.Surjective (artinSchreierCokerMk K p) :=
  QuotientAddGroup.mk'_surjective _

/-- Canonical `(ZMod p)`-vector space structure on `ArtinSchreierCoker K p`. -/
instance instModuleZModArtinSchreierCoker : Module (ZMod p) (ArtinSchreierCoker K p) :=
  AddCommGroup.zmodModule fun q ↦ by
    obtain ⟨x, rfl⟩ := artinSchreierCokerMk_surjective K p q
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]

/-- `a : K` vanishes in `ArtinSchreierCoker K p` iff `a = x ^ p - x` for some `x : K`. -/
@[grind =]
theorem artinSchreierCokerMk_eq_zero_iff (a : K) :
    artinSchreierCokerMk K p a = 0 ↔ ∃ x : K, x ^ p - x = a := by
  change QuotientAddGroup.mk' (ExpChar.artinSchreierHom K p).range a = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  simp only [ExpChar.artinSchreierHom_apply]

/-- `a₁, a₂ : K` have equal images in `ArtinSchreierCoker K p` iff `a₁ - a₂ = x ^ p - x`. -/
theorem artinSchreierCokerMk_eq_iff (a₁ a₂ : K) :
    artinSchreierCokerMk K p a₁ = artinSchreierCokerMk K p a₂ ↔ ∃ x : K, x ^ p - x = a₁ - a₂ := by
  rw [← sub_eq_zero, ← map_sub, artinSchreierCokerMk_eq_zero_iff]

/-- Compatibility of `artinSchreierCokerMk` with prime-field scalar multiplication. -/
@[simp, grind =]
theorem artinSchreierCokerMk_zmodCast_mul (c : ZMod p) (a : K) :
    artinSchreierCokerMk K p ((ZMod.cast c : K) * a) = c • artinSchreierCokerMk K p a := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  have hn : (ZMod.cast (n : ZMod p) : K) = (n : K) := by
    rw [← ZMod.castHom_apply (h := dvd_rfl), map_natCast]
  rw [hn, ← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]
end ArtinSchreierOperator

/-! ### 2. Artin–Schreier Polynomial Dichotomy and Cyclic Galois Action -/

section ArtinSchreierDichotomy

variable (K : Type*) [Field K] (p : ℕ) [CharP K p] [Fact p.Prime]
private theorem artinSchreierPoly_eq_prod_roots {a θ : K} (hθ : θ ^ p - θ = a) :
    Polynomial.artinSchreierPoly p a = ∏ c : ZMod p, (X - C (θ + (ZMod.cast c : K))) := by
  set g : K[X] := ∏ c : ZMod p, (X - C (θ + (ZMod.cast c : K)))
  have hg_m : g.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hf_m := Polynomial.monic_artinSchreierPoly (R := K) p a
  have hg_d : g.natDegree = p := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
      mul_one]
  have hdvd : g ∣ Polynomial.artinSchreierPoly p a := Finset.prod_dvd_of_coprime
    (fun c₁ _ c₂ _ hne ↦ isCoprime_X_sub_C_of_isUnit_sub <|
      (sub_ne_zero.mpr fun heq ↦ hne <| (ZMod.castHom (dvd_rfl : p ∣ p) K).injective
        (by simpa using add_left_cancel heq)).isUnit) fun c _ ↦ by
    rw [dvd_iff_isRoot, IsRoot.def, Polynomial.artinSchreierPoly_def]
    have hc : (ZMod.cast c : K) ^ p = (ZMod.cast c : K) := by
      rw [show (ZMod.cast c : K) ^ p = (ZMod.cast (c ^ p) : K) by
        simpa using (map_pow (ZMod.castHom (dvd_rfl : p ∣ p) K) c p).symm, ZMod.pow_card]
    simp only [eval_sub, eval_pow, eval_X, eval_C, add_pow_char, hc]; linear_combination hθ
  exact (eq_of_monic_of_associated hg_m hf_m <| associated_of_dvd_of_natDegree_le hdvd
    hf_m.ne_zero ((Polynomial.natDegree_artinSchreierPoly (R := K) p a).trans hg_d.symm).le).symm

/-- `X ^ p - X - C a` splits over `K` iff `a ∈ (ExpChar.artinSchreierHom K p).range`. -/
theorem artinSchreierPoly_splits_iff (a : K) :
    (Polynomial.artinSchreierPoly p a).Splits ↔ a ∈ (ExpChar.artinSchreierHom K p).range :=
  ⟨fun hs ↦ by
      have hne : (Polynomial.artinSchreierPoly p a).degree ≠ 0 := by
        rw [Polynomial.degree_artinSchreierPoly,
          Nat.cast_ne_zero]; exact (Fact.out : p.Prime).ne_zero
      obtain ⟨θ, hθ⟩ := hs.exists_eval_eq_zero hne
      simp only [Polynomial.artinSchreierPoly_def, eval_sub, eval_pow, eval_X, eval_C] at hθ
      exact ⟨θ, by rw [ExpChar.artinSchreierHom_apply]; exact sub_eq_zero.mp hθ⟩,
    fun ⟨θ, hθ⟩ ↦ by
      rw [ExpChar.artinSchreierHom_apply] at hθ
      simpa [Polynomial.artinSchreierPoly_def] using TauCeti.ArtinSchreier.splits
        (K := K) (L := K) (p := p) (u := a) (y := θ) (by simpa using hθ)⟩

/-- `X ^ p - X - C a` is irreducible over `K` iff `a ∉ (ExpChar.artinSchreierHom K p).range`. -/
theorem artinSchreierPoly_irred_iff (a : K) :
    Irreducible (Polynomial.artinSchreierPoly p a) ↔
      a ∉ (ExpChar.artinSchreierHom K p).range := by
  rw [Polynomial.artinSchreierPoly_def, TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff p]
  simp [ExpChar.artinSchreierHom_apply]

/-- **Artin–Schreier dichotomy**: `Polynomial.artinSchreierPoly p a` is exclusively either
irreducible and separable over `K`, or splits completely over `K` (`a ∈ ℘(K)`) and factors as
`∏ c : ZMod p, (X - C (θ + c))` for any root `θ ∈ K` of `θ ^ p - θ = a`. -/
theorem artinSchreierPoly_irred_or_splits (a : K) :
    Xor (Irreducible (Polynomial.artinSchreierPoly p a) ∧
          (Polynomial.artinSchreierPoly p a).Separable)
      ((Polynomial.artinSchreierPoly p a).Splits ∧
        a ∈ (ExpChar.artinSchreierHom K p).range ∧
        ∀ θ : K, θ ^ p - θ = a → Polynomial.artinSchreierPoly p a =
          ∏ c : ZMod p, (Polynomial.X - Polynomial.C (θ + (ZMod.cast c : K)))) := by
  by_cases ha : a ∈ (ExpChar.artinSchreierHom K p).range
  · exact Or.inr ⟨⟨(artinSchreierPoly_splits_iff K p a).mpr ha, ha,
      fun θ hθ ↦ artinSchreierPoly_eq_prod_roots K p hθ⟩,
      fun ⟨hirr, _⟩ ↦ (artinSchreierPoly_irred_iff K p a).mp hirr ha⟩
  · exact Or.inl ⟨⟨(artinSchreierPoly_irred_iff K p a).mpr ha,
      Polynomial.separable_artinSchreierPoly p a⟩, fun ⟨_, hmem, _⟩ ↦ ha hmem⟩

omit [Fact p.Prime] in
private theorem adjoin_simple_gen_eq_top {L : Type*} [Field L] [Algebra K L] (α : L) :
    K⟮AdjoinSimple.gen K α⟯ = ⊤ :=
  adjoin_eq_top_of_le_map <| IntermediateField.adjoin_le_iff.mpr <| Set.singleton_subset_iff.mpr <|
    (IntermediateField.mem_map _).mpr ⟨AdjoinSimple.gen K α,
      IntermediateField.mem_adjoin_simple_self K _, rfl⟩

private theorem cyclicGalois_of_asRoot {L : Type*} [Field L] [Algebra K L] {a : K} {y : L}
    (hy : y ^ p - y = algebraMap K L a) (hgen : K⟮y⟯ = ⊤)
    (hirr : Irreducible (Polynomial.artinSchreierPoly p a)) :
    IsSplittingField K L (Polynomial.artinSchreierPoly p a) ∧ IsGalois K L ∧ IsCyclic Gal(L/K) ∧
      Module.finrank K L = p :=
  ⟨by rw [Polynomial.artinSchreierPoly_def]; exact TauCeti.ArtinSchreier.isSplittingField hy hgen,
    TauCeti.ArtinSchreier.isGalois hy hgen,
    TauCeti.ArtinSchreier.isCyclic hy hgen, TauCeti.ArtinSchreier.finrank_eq hy hgen
      ((TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff p).mp
        (by simpa [Polynomial.artinSchreierPoly_def] using hirr))⟩

/-- Irreducible Artin–Schreier adjoin field `K(α)` is a cyclic degree-`p` splitting field. -/
theorem artinSchreierPoly_adjoin_cyclicGalois {L : Type*} [Field L] [Algebra K L] {a : K} {α : L}
    (hirr : Irreducible (Polynomial.artinSchreierPoly p a))
    (hα : Polynomial.aeval α (Polynomial.artinSchreierPoly p a) = 0) :
    IsSplittingField K K⟮α⟯ (Polynomial.artinSchreierPoly p a) ∧
      IsGalois K K⟮α⟯ ∧ IsCyclic Gal(K⟮α⟯/K) ∧ Module.finrank K K⟮α⟯ = p :=
  cyclicGalois_of_asRoot K p
    (Subtype.ext (by simpa [sub_eq_zero] using hα))
    (adjoin_simple_gen_eq_top K α) hirr

/-- Explicit Galois isomorphism `Gal(K(α)/K) ≃* Multiplicative (ZMod p)`. -/
noncomputable def artinSchreierPolyAdjoinGalEquiv {L : Type*} [Field L] [Algebra K L] {a : K}
    {α : L} (hirr : Irreducible (Polynomial.artinSchreierPoly p a))
    (hα : Polynomial.aeval α (Polynomial.artinSchreierPoly p a) = 0) :
    Gal(K⟮α⟯/K) ≃* Multiplicative (ZMod p) :=
  TauCeti.ArtinSchreier.autEquivZmod
    (Subtype.ext (by simpa [sub_eq_zero] using hα))
    (adjoin_simple_gen_eq_top K α)
    ((TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff p).mp
      (by simpa [Polynomial.artinSchreierPoly_def] using hirr))

/-- Translation action of `Gal(K(α)/K)` on `α`: `j ↦ (α ↦ α + j)`. -/
theorem artinSchreierPolyAdjoinGalEquiv_symm_apply_gen {L : Type*} [Field L] [Algebra K L] {a : K}
    {α : L} (hirr : Irreducible (Polynomial.artinSchreierPoly p a))
    (hα : Polynomial.aeval α (Polynomial.artinSchreierPoly p a) = 0) (j : ZMod p) :
    (artinSchreierPolyAdjoinGalEquiv K p hirr hα).symm (Multiplicative.ofAdd j)
        (AdjoinSimple.gen K α) = AdjoinSimple.gen K α + (ZMod.cast j : K⟮α⟯) :=
  TauCeti.ArtinSchreier.autEquivZmod_symm_apply _ _ _ (Multiplicative.ofAdd j)

/-- For irreducible `X ^ p - X - C a`, `AdjoinRoot` is a cyclic degree-`p` splitting field. -/
theorem artinSchreierPoly_adjoinRoot_cyclicGalois {a : K}
    (hirr : Irreducible (Polynomial.artinSchreierPoly p a)) :
    let : Fact (Irreducible (Polynomial.artinSchreierPoly p a)) := ⟨hirr⟩
    IsSplittingField K (AdjoinRoot (Polynomial.artinSchreierPoly p a))
        (Polynomial.artinSchreierPoly p a) ∧
      IsGalois K (AdjoinRoot (Polynomial.artinSchreierPoly p a)) ∧
      IsCyclic Gal(AdjoinRoot (Polynomial.artinSchreierPoly p a)/K) ∧
      Module.finrank K (AdjoinRoot (Polynomial.artinSchreierPoly p a)) = p :=
  let : Fact (Irreducible (Polynomial.artinSchreierPoly p a)) := ⟨hirr⟩
  cyclicGalois_of_asRoot K p
    (TauCeti.ArtinSchreier.root_pow_sub_root_of_dvd
      (by rw [← Polynomial.artinSchreierPoly_def]))
    (IntermediateField.adjoin_root_eq_top (Polynomial.artinSchreierPoly p a)) hirr

/-- Explicit isomorphism `Gal(AdjoinRoot (X ^ p - X - C a) / K) ≃* Multiplicative (ZMod p)`. -/
noncomputable def artinSchreierPolyAdjoinRootGalEquiv {a : K}
    (hirr : Irreducible (Polynomial.artinSchreierPoly p a)) :
    let : Fact (Irreducible (Polynomial.artinSchreierPoly p a)) := ⟨hirr⟩
    Gal(AdjoinRoot (Polynomial.artinSchreierPoly p a)/K) ≃* Multiplicative (ZMod p) :=
  let : Fact (Irreducible (Polynomial.artinSchreierPoly p a)) := ⟨hirr⟩
  TauCeti.ArtinSchreier.autEquivZmod
    (TauCeti.ArtinSchreier.root_pow_sub_root_of_dvd
      (by rw [← Polynomial.artinSchreierPoly_def]))
    (IntermediateField.adjoin_root_eq_top (Polynomial.artinSchreierPoly p a))
    ((TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff p).mp
      (by simpa [Polynomial.artinSchreierPoly_def] using hirr))

/-- Translation action of `Gal(AdjoinRoot (X ^ p - X - C a) / K)` on the canonical root. -/
theorem artinSchreierPolyAdjoinRootGalEquiv_symm_apply_root {a : K}
    (hirr : Irreducible (Polynomial.artinSchreierPoly p a)) (j : ZMod p) :
    let : Fact (Irreducible (Polynomial.artinSchreierPoly p a)) := ⟨hirr⟩
    (artinSchreierPolyAdjoinRootGalEquiv K p hirr).symm (Multiplicative.ofAdd j)
        (AdjoinRoot.root (Polynomial.artinSchreierPoly p a)) =
      AdjoinRoot.root (Polynomial.artinSchreierPoly p a) +
        (ZMod.cast j : AdjoinRoot (Polynomial.artinSchreierPoly p a)) :=
  let : Fact (Irreducible (Polynomial.artinSchreierPoly p a)) := ⟨hirr⟩
  TauCeti.ArtinSchreier.autEquivZmod_symm_apply _ _ _ (Multiplicative.ofAdd j)
end ArtinSchreierDichotomy

/-! ### 3. Additive Hilbert's Theorem 90 and Cyclic Degree-`p` Classification -/

section AdditiveHilbert90
private theorem trace_eq_sum_range_pow {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (σ : Gal(L/K)) (hσ : Subgroup.zpowers σ = ⊤) (x : L) :
    algebraMap K L (Algebra.trace K L x) = ∑ i ∈ Finset.range (orderOf σ), (σ ^ i) x := by
  rw [trace_eq_sum_automorphisms x]
  have hfin : Fintype.card Gal(L/K) = orderOf σ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_zpowers, hσ]
    exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
  have hlt : ∀ {a b : Fin (orderOf σ)}, (a : ℕ) < b → σ ^ (a : ℕ) = σ ^ (b : ℕ) → False :=
    fun {a b} h heq ↦ Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt h)
      (orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_sub _ h.le, heq, mul_inv_cancel])))
      (lt_of_le_of_lt (Nat.sub_le _ _) b.2)
  have hbij : Function.Bijective (fun i : Fin (orderOf σ) ↦ σ ^ (i : ℕ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ Fin.ext <| by_contra fun hne ↦
      (lt_or_gt_of_ne hne).elim (fun h ↦ hlt h hij) (fun h ↦ hlt h hij.symm),
      by rw [Fintype.card_fin, hfin]⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective _ hbij) (fun i ↦ (σ ^ (i : ℕ)) x) _ (fun _ ↦ rfl)]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (σ ^ i) x) (orderOf σ)

/-- **Additive Hilbert's Theorem 90**: for finite cyclic Galois `L / K` with generator `σ`,
`Algebra.trace K L β = 0 ↔ ∃ γ : L, β = σ γ - γ`. -/
theorem additiveHilbert90_cyclicTraceZero {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (σ : Gal(L/K)) (hσ : Subgroup.zpowers σ = ⊤) (β : L) :
    Algebra.trace K L β = 0 ↔ ∃ γ : L, β = σ γ - γ := by
  constructor
  · intro hβ
    have ⟨θ, hθ⟩ : ∃ θ : L, Algebra.trace K L θ ≠ 0 := by
      by_contra h; push Not at h
      have hne : Algebra.trace K L ≠ 0 :=
        ((traceForm_nondegenerate_tfae K L).out 1 2).mp IsGalois.to_isSeparable
      exact hne (LinearMap.ext h)
    let α : L := (Algebra.trace K L θ)⁻¹ • θ
    have htr_α : Algebra.trace K L α = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hθ]
    set n : ℕ := orderOf σ; have hn_pos : 0 < n := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
    have hsum_β : ∑ j ∈ Finset.range n, (σ ^ j) β = 0 := by
      rw [← trace_eq_sum_range_pow σ hσ β, hβ, map_zero]
    have hsum_α : ∑ i ∈ Finset.range n, (σ ^ i) α = 1 := by
      rw [← trace_eq_sum_range_pow σ hσ α, htr_α, map_one]
    let S : ℕ → L := fun k ↦ ∑ j ∈ Finset.range k, (σ ^ j) β
    have hpow : ∀ (x : L) (j : ℕ), σ ((σ ^ j) x) = (σ ^ (j + 1)) x := fun x j ↦ by
      rw [pow_succ', AlgEquiv.mul_apply]
    have hS_step : ∀ k : ℕ, σ (S (k + 1)) = S (k + 2) - β := fun k ↦ by
      simp only [S, map_sum, hpow]; rw [Finset.sum_range_succ' (fun j ↦ (σ ^ j) β) (k + 1)]; simp
    let γ : L := -∑ i ∈ Finset.range n, S (i + 1) * (σ ^ i) α
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hσγ : σ γ = -∑ i ∈ Finset.range m, (S (i + 2) - β) * (σ ^ (i + 1)) α := by
      simp only [γ, map_neg, map_sum, map_mul, hpow, hm]
      have hSn : S (m + 1) = 0 := by change S m.succ = 0; rw [← hm]; exact hsum_β
      rw [Finset.sum_range_succ, hSn, map_zero, zero_mul, add_zero]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by rw [hS_step i])
    have hnegγ : -γ = (∑ i ∈ Finset.range m, S (i + 2) * (σ ^ (i + 1)) α) + β * (σ ^ 0) α := by
      simp only [γ, neg_neg, hm]; rw [Finset.sum_range_succ' (fun i ↦ S (i + 1) * (σ ^ i) α) m]
      simp [S]
    refine ⟨γ, ?_⟩
    have hdiff : σ γ - γ = ∑ i ∈ Finset.range n, β * (σ ^ i) α := by
      rw [sub_eq_add_neg, hσγ, hnegγ, hm, Finset.sum_range_succ' (fun i ↦ β * (σ ^ i) α) m,
        ← add_assoc, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [hdiff, ← Finset.mul_sum, hsum_α, mul_one]
  · rintro ⟨γ, rfl⟩; apply (algebraMap K L).injective
    rw [map_zero, trace_eq_sum_automorphisms]; simp only [map_sub, Finset.sum_sub_distrib]
    rw [Fintype.sum_equiv (Equiv.mulRight σ) (fun τ ↦ τ (σ γ)) (fun τ ↦ τ γ) (fun _ ↦ rfl),
      sub_self]

/-- Cyclic degree-`p` Artin–Schreier classification: every Galois extension `L / K` of prime
degree `p = char K` has the form `L = K(α)` with `α ^ p - α = a ∈ K` and `X ^ p - X - C a`
irreducible. -/
theorem additiveHilbert90_cyclicP_artinSchreierClassification {K L : Type*} [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K L] [IsGalois K L]
    (hdeg : Module.finrank K L = p) :
    ∃ (a : K) (α : L),
      α ^ p - α = algebraMap K L a ∧ K⟮α⟯ = ⊤ ∧
        Irreducible (Polynomial.artinSchreierPoly p a) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hcard : Nat.card Gal(L/K) = p := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  obtain ⟨σ, hσ_mem⟩ := isCyclic_of_prime_card hcard
  have hσ : Subgroup.zpowers σ = ⊤ := eq_top_iff.mpr fun τ _ ↦ hσ_mem τ
  have htr1 : Algebra.trace K L (1 : L) = 0 := (algebraMap K L).injective <| by
    rw [map_zero, trace_eq_sum_automorphisms]
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, hcard, CharP.cast_eq_zero]
  obtain ⟨α, hα_diff⟩ := (additiveHilbert90_cyclicTraceZero σ hσ (1 : L)).mp htr1
  have hσα : σ α = α + 1 := by linear_combination hα_diff.symm
  have hmem_fix : α ^ p - α ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) :=
    hσ ▸ mem_fixedField_zpowers_of_fix (by rw [map_sub, map_pow, hσα, add_pow_char, one_pow]; ring)
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem_fix; obtain ⟨a, ha⟩ := hmem_fix
  have hα_nb : α ∉ (⊥ : IntermediateField K L) := fun hmem ↦ by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hmem
    exact one_ne_zero (add_left_cancel ((show (algebraMap K L c : L) + 1 = algebraMap K L c by
      rw [← hσα, AlgEquiv.commutes]).trans (add_zero _).symm))
  have htop : K⟮α⟯ = ⊤ := by
    have hdvd : Module.finrank K K⟮α⟯ ∣ p :=
      hdeg ▸ ⟨Module.finrank K⟮α⟯ L, (Module.finrank_mul_finrank K K⟮α⟯ L).symm⟩
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp
    · exact absurd ((IntermediateField.finrank_eq_one_iff.mp h1) ▸
        IntermediateField.mem_adjoin_simple_self K α) hα_nb
    · have hsub : K⟮α⟯.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (hp.trans hdeg.symm)
      exact top_unique fun x _ ↦ show x ∈ K⟮α⟯.toSubmodule from hsub.symm ▸ Submodule.mem_top
  refine ⟨a, α, ha.symm, htop, (artinSchreierPoly_irred_iff K p a).mpr fun ⟨w, hw⟩ ↦ ?_⟩
  rw [ExpChar.artinSchreierHom_apply] at hw
  obtain ⟨c, hc⟩ := (artinSchreierHom_eq_iff L p α (algebraMap K L w)).mp (by
    rw [ExpChar.artinSchreierHom_apply, ExpChar.artinSchreierHom_apply,
      ← map_pow, ← map_sub, hw, ha])
  exact hα_nb (IntermediateField.mem_bot.mpr
    ⟨w + (ZMod.cast c : K), by rw [map_add, map_zmodCast p, hc]⟩)

/-- Equivalence characterizing cyclic degree-`p` Galois extensions in characteristic `p` as
irreducible Artin–Schreier extensions `L = K(α)`. -/
theorem additiveHilbert90_cyclicP_iff_exists_artinSchreierGen {K L : Type*} [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K L] :
    (IsGalois K L ∧ Module.finrank K L = p) ↔
      ∃ (a : K) (α : L),
        α ^ p - α = algebraMap K L a ∧ K⟮α⟯ = ⊤ ∧
          Irreducible (Polynomial.artinSchreierPoly p a) :=
  ⟨fun ⟨_, hdeg⟩ ↦ additiveHilbert90_cyclicP_artinSchreierClassification p hdeg,
    fun ⟨_, _, hα, htop, hirr⟩ ↦ ⟨TauCeti.ArtinSchreier.isGalois hα htop,
      TauCeti.ArtinSchreier.finrank_eq hα htop
        ((TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff p).mp
          (by simpa [Polynomial.artinSchreierPoly_def] using hirr))⟩⟩
end AdditiveHilbert90

/-! ### 4. Complete Artin–Schreier Perfect Pairing -/

section ArtinSchreierPairing

/-- Every class `w ∈ W` has a representative `a : K` with a root `θ ∈ L` of `θ ^ p - θ = a`. -/
def artinSchreierHasRootsIn (K L : Type*) [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime]
    [CharP K p] (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) : Prop :=
  ∀ w ∈ W, ∃ (a : K) (θ : L), artinSchreierCokerMk K p a = w ∧ θ ^ p - θ = algebraMap K L a

/-- Membership criterion for `artinSchreierHasRootsIn`. -/
theorem artinSchreierHasRootsIn_iff (K L : Type*) [Field K] [Field L] [Algebra K L] (p : ℕ)
    [Fact p.Prime] [CharP K p] (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) :
    artinSchreierHasRootsIn K L p W ↔
      ∀ w ∈ W, ∃ (a : K) (θ : L),
        artinSchreierCokerMk K p a = w ∧ θ ^ p - θ = algebraMap K L a := by rfl

section PairingHelpers

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Every representative `a : K` of a class in `W` admits an Artin–Schreier root in `L`. -/
theorem artinSchreierHasRootsIn_forall_rep {W : Submodule (ZMod p) (ArtinSchreierCoker K p)}
    (hW : artinSchreierHasRootsIn K L p W) {a : K} (ha : artinSchreierCokerMk K p a ∈ W) :
    ∃ θ : L, θ ^ p - θ = algebraMap K L a := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨a₀, θ₀, ha₀, hθ₀⟩ := hW _ ha
  obtain ⟨x, hx⟩ := (artinSchreierCokerMk_eq_iff K p a a₀).mp ha₀.symm
  refine ⟨θ₀ + algebraMap K L x, ?_⟩
  have hadd := (ExpChar.artinSchreierHom L p).map_add θ₀ (algebraMap K L x)
  simp only [ExpChar.artinSchreierHom_apply] at hadd
  rw [hadd, hθ₀, ← map_pow, ← map_sub, hx, ← map_add, add_sub_cancel]

/-- **Choice-independence of the Artin–Schreier cocycle**: `σ θ₁ - θ₁ = σ θ₂ - θ₂` for any two
representatives `(aᵢ, θᵢ)` of the same coset in `ArtinSchreierCoker K p`. -/
theorem artinSchreierPairing_indep (σ : Gal(L/K)) {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hcoset : artinSchreierCokerMk K p a₁ = artinSchreierCokerMk K p a₂)
    (hθ₁ : θ₁ ^ p - θ₁ = algebraMap K L a₁) (hθ₂ : θ₂ ^ p - θ₂ = algebraMap K L a₂) :
    σ θ₁ - θ₁ = σ θ₂ - θ₂ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨x, hx⟩ := (artinSchreierCokerMk_eq_iff K p a₁ a₂).mp hcoset
  obtain ⟨j, hj⟩ := (artinSchreierHom_mem_ker_iff L p (θ₁ - θ₂ - algebraMap K L x)).mp <| by
    change ExpChar.artinSchreierHom L p (θ₁ - θ₂ - algebraMap K L x) = 0
    rw [map_sub, map_sub, ExpChar.artinSchreierHom_apply, ExpChar.artinSchreierHom_apply,
      ExpChar.artinSchreierHom_apply, hθ₁, hθ₂, ← map_pow, ← map_sub, ← map_sub, hx, sub_self]
  have hθ₁_eq : θ₁ = θ₂ + algebraMap K L x + (ZMod.cast j : L) := by linear_combination hj
  rw [hθ₁_eq, map_add, map_add, AlgEquiv.commutes, map_zmodCast p σ j]; ring

private theorem artinSchreier_aut_sub_mem_ker (σ : Gal(L/K)) {a : K} {θ : L}
    (hθ : θ ^ p - θ = algebraMap K L a) :
    let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    σ θ - θ ∈ (ExpChar.artinSchreierHom L p).ker := by
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  change ExpChar.artinSchreierHom L p (σ θ - θ) = 0
  have hmap : σ (ExpChar.artinSchreierHom L p θ) = ExpChar.artinSchreierHom L p (σ θ) :=
    ExpChar.map_artinSchreierHom p σ.toRingHom θ
  rw [map_sub, ← hmap, ExpChar.artinSchreierHom_apply, hθ, AlgEquiv.commutes, sub_self]
end PairingHelpers

/-- The explicit Artin–Schreier Galois pairing `⟨σ, w⟩ : Gal(L/K) × W → ZMod p`. -/
noncomputable def artinSchreierPairing (K L : Type*) [Field K] [Field L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] (W : Submodule (ZMod p) (ArtinSchreierCoker K p))
    (hW : artinSchreierHasRootsIn K L p W) (σ : Gal(L/K)) (w : W) : ZMod p :=
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let h := hW w.1 w.2
  artinSchreierHomKerEquivZMod L p ⟨σ h.choose_spec.choose - h.choose_spec.choose,
    artinSchreier_aut_sub_mem_ker p σ h.choose_spec.choose_spec.2⟩

section PairingLaws

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p]
  {W : Submodule (ZMod p) (ArtinSchreierCoker K p)} (hW : artinSchreierHasRootsIn K L p W)

/-- Characteristic equation of `artinSchreierPairing`: `σ θ = θ + ⟨σ, w⟩`. -/
theorem artinSchreierPairing_spec (σ : Gal(L/K)) (w : W) {a : K} {θ : L}
    (ha : artinSchreierCokerMk K p a = w.1) (hθ : θ ^ p - θ = algebraMap K L a) :
    σ θ = θ + (ZMod.cast (artinSchreierPairing K L p W hW σ w) : L) := by
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hcast : (ZMod.cast (artinSchreierPairing K L p W hW σ w) : L) =
      σ (hW w.1 w.2).choose_spec.choose - (hW w.1 w.2).choose_spec.choose :=
    zmodCast_artinSchreierHomKerEquivZMod L p _
  have hind := artinSchreierPairing_indep p σ
    (ha.trans (hW w.1 w.2).choose_spec.choose_spec.1.symm) hθ (hW w.1 w.2).choose_spec.choose_spec.2
  rw [hcast, ← hind]; ring

/-- Uniqueness characterization of `artinSchreierPairing`. -/
theorem artinSchreierPairing_eq_of_apply (σ : Gal(L/K)) (w : W) {a : K} {θ : L}
    (ha : artinSchreierCokerMk K p a = w.1) (hθ : θ ^ p - θ = algebraMap K L a)
    {c : ZMod p} (hc : σ θ = θ + (ZMod.cast c : L)) :
    artinSchreierPairing K L p W hW σ w = c := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  exact (ZMod.castHom (dvd_rfl : p ∣ p) L).injective (by
    simpa using add_left_cancel ((artinSchreierPairing_spec p hW σ w ha hθ).symm.trans hc))

/-- Left identity law: `⟨1, w⟩ = 0`. -/
@[simp, grind =]
theorem artinSchreierPairing_one (w : W) : artinSchreierPairing K L p W hW 1 w = 0 := by
  obtain ⟨_, _, ha, hθ⟩ := hW w.1 w.2
  exact artinSchreierPairing_eq_of_apply p hW 1 w ha hθ (by simp)

/-- Left multiplicativity: `⟨σ * τ, w⟩ = ⟨σ, w⟩ + ⟨τ, w⟩`. -/
theorem artinSchreierPairing_mul (σ τ : Gal(L/K)) (w : W) :
    artinSchreierPairing K L p W hW (σ * τ) w =
      artinSchreierPairing K L p W hW σ w + artinSchreierPairing K L p W hW τ w := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨_, _, ha, hθ⟩ := hW w.1 w.2
  refine artinSchreierPairing_eq_of_apply p hW (σ * τ) w ha hθ ?_
  change σ (τ _) = _; rw [artinSchreierPairing_spec p hW τ w ha hθ, map_add,
    artinSchreierPairing_spec p hW σ w ha hθ, map_zmodCast p σ, add_assoc]; congr 1; simp

/-- Right zero law: `⟨σ, 0⟩ = 0`. -/
@[simp, grind =]
theorem artinSchreierPairing_zero (σ : Gal(L/K)) : artinSchreierPairing K L p W hW σ 0 = 0 :=
  artinSchreierPairing_eq_of_apply p hW σ 0 (a := 0) (θ := 0)
    (by simp) (by simp [(Fact.out : p.Prime).ne_zero]) (by simp)

/-- Right additivity: `⟨σ, w₁ + w₂⟩ = ⟨σ, w₁⟩ + ⟨σ, w₂⟩`. -/
theorem artinSchreierPairing_add (σ : Gal(L/K)) (w₁ w₂ : W) :
    artinSchreierPairing K L p W hW σ (w₁ + w₂) =
      artinSchreierPairing K L p W hW σ w₁ + artinSchreierPairing K L p W hW σ w₂ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨a₁, θ₁, ha₁, hθ₁⟩ := hW w₁.1 w₁.2; obtain ⟨a₂, θ₂, ha₂, hθ₂⟩ := hW w₂.1 w₂.2
  have hθ12 : (θ₁ + θ₂) ^ p - (θ₁ + θ₂) = algebraMap K L (a₁ + a₂) := by
    have hadd := (ExpChar.artinSchreierHom L p).map_add θ₁ θ₂
    simp only [ExpChar.artinSchreierHom_apply] at hadd; rw [hadd, hθ₁, hθ₂, map_add]
  refine artinSchreierPairing_eq_of_apply p hW σ (w₁ + w₂) (by simp [map_add, ha₁, ha₂]) hθ12 ?_
  rw [map_add, artinSchreierPairing_spec p hW σ w₁ ha₁ hθ₁,
    artinSchreierPairing_spec p hW σ w₂ ha₂ hθ₂, ZMod.cast_add (dvd_rfl : p ∣ p)]; ring

/-- Right `(ZMod p)`-linearity: `⟨σ, r • w⟩ = r * ⟨σ, w⟩`. -/
theorem artinSchreierPairing_smul (σ : Gal(L/K)) (r : ZMod p) (w : W) :
    artinSchreierPairing K L p W hW σ (r • w) = r * artinSchreierPairing K L p W hW σ w := by
  let f : W →+ ZMod p := ⟨⟨artinSchreierPairing K L p W hW σ, artinSchreierPairing_zero p hW σ⟩,
    artinSchreierPairing_add p hW σ⟩
  have hr : r • w = r.val • w := by
    conv_lhs => rw [← ZMod.natCast_zmod_val r]; exact Nat.cast_smul_eq_nsmul (ZMod p) r.val w
  change f (r • w) = r * f w; rw [hr, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
end PairingLaws

/-- The canonical group homomorphism `Gal(L/K) →* Multiplicative (Module.Dual (ZMod p) W)`. -/
noncomputable def artinSchreierPairingHom (K L : Type*) [Field K] [Field L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] (W : Submodule (ZMod p) (ArtinSchreierCoker K p))
    (hW : artinSchreierHasRootsIn K L p W) :
    Gal(L/K) →* Multiplicative (Module.Dual (ZMod p) W) where
  toFun σ := Multiplicative.ofAdd ⟨⟨artinSchreierPairing K L p W hW σ,
    artinSchreierPairing_add p hW σ⟩, fun r w ↦ by simp [artinSchreierPairing_smul p hW σ r w]⟩
  map_one' := Multiplicative.toAdd.injective (by ext w; simp)
  map_mul' σ τ := Multiplicative.toAdd.injective (by ext w; simp [artinSchreierPairing_mul p hW])

section PairingNondegeneracy

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p]
  {W : Submodule (ZMod p) (ArtinSchreierCoker K p)} (hW : artinSchreierHasRootsIn K L p W)

/-- Evaluation of `artinSchreierPairingHom` recovers `artinSchreierPairing`. -/
@[simp, grind =]
theorem artinSchreierPairingHom_apply (σ : Gal(L/K)) (w : W) :
    Multiplicative.toAdd (artinSchreierPairingHom K L p W hW σ) w =
      artinSchreierPairing K L p W hW σ w := by rfl

/-- **Left nondegeneracy**: if `L` is generated over `K` by Artin–Schreier roots of `W`, then
`⟨σ, w⟩ = 0` for all `w : W` forces `σ = 1`. -/
theorem artinSchreierPairing_left_nondegenerate
    (hgen : IntermediateField.adjoin K
      { θ : L | ∃ a : K, artinSchreierCokerMk K p a ∈ W ∧ θ ^ p - θ = algebraMap K L a } = ⊤)
    (σ : Gal(L/K)) (hσ : ∀ w : W, artinSchreierPairing K L p W hW σ w = 0) : σ = 1 := by
  have hsub : IntermediateField.adjoin K
      { θ : L | ∃ a : K, artinSchreierCokerMk K p a ∈ W ∧ θ ^ p - θ = algebraMap K L a } ≤
      IntermediateField.fixedField (Subgroup.zpowers σ) :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, haW, hθ⟩ ↦ mem_fixedField_zpowers_of_fix <| by
      simpa [hσ ⟨artinSchreierCokerMk K p a, haW⟩] using
        artinSchreierPairing_spec p hW σ ⟨artinSchreierCokerMk K p a, haW⟩ rfl hθ
  rw [hgen] at hsub; ext x; exact hsub IntermediateField.mem_top ⟨σ, Subgroup.mem_zpowers σ⟩

/-- Equivalently, `artinSchreierPairingHom` is injective when `L` is generated by roots of `W`. -/
theorem artinSchreierPairingHom_injective
    (hgen : IntermediateField.adjoin K
      { θ : L | ∃ a : K, artinSchreierCokerMk K p a ∈ W ∧ θ ^ p - θ = algebraMap K L a } = ⊤) :
    Function.Injective (artinSchreierPairingHom K L p W hW) :=
  (injective_iff_map_eq_one _).mpr fun σ hσ ↦ artinSchreierPairing_left_nondegenerate p hW hgen σ
    fun w ↦ congrArg (fun (f : Module.Dual (ZMod p) W) ↦ f w)
      (show Multiplicative.toAdd (artinSchreierPairingHom K L p W hW σ) = 0 by rw [hσ]; rfl)

/-- **Right nondegeneracy**: when `L / K` is finite Galois, `⟨σ, w⟩ = 0` for all `σ` forces
`w = 0`. -/
theorem artinSchreierPairing_right_nondegenerate [FiniteDimensional K L] [IsGalois K L] (w : W)
    (hw : ∀ σ : Gal(L/K), artinSchreierPairing K L p W hW σ w = 0) : w = 0 := by
  obtain ⟨a, θ, ha, hθ⟩ := hW w.1 w.2
  have hfix : θ ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) := fun ⟨σ, _⟩ ↦ by
    simpa [hw σ] using artinSchreierPairing_spec p hW σ w ha hθ
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix; rcases hfix with ⟨x, hx⟩
  exact Subtype.ext <| ha ▸ (artinSchreierCokerMk_eq_zero_iff K p a).mpr
    ⟨x, (algebraMap K L).injective (by rw [map_sub, map_pow, hx, hθ])⟩
end PairingNondegeneracy
end ArtinSchreierPairing

/-! ### 5. Elementary Abelian `p`-Extensions, Perfect Duality, and Order Isomorphism -/

section ArtinSchreierCorrespondence

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (p : ℕ)

/-- `E : IntermediateField K Ω` is a finite elementary abelian `p`-extension of `K`. -/
def IsElemAbelianPExt (E : IntermediateField K Ω) : Prop :=
  FiniteDimensional K E ∧ IsGalois K E ∧
    (∀ σ τ : Gal(E/K), σ * τ = τ * σ) ∧ (∀ σ : Gal(E/K), σ ^ p = 1)

/-- Explicit characterization of `IsElemAbelianPExt`. -/
theorem isElemAbelianPExt_iff (E : IntermediateField K Ω) :
    IsElemAbelianPExt K Ω p E ↔
      FiniteDimensional K E ∧ IsGalois K E ∧
        (∀ σ τ : Gal(E/K), σ * τ = τ * σ) ∧ (∀ σ : Gal(E/K), σ ^ p = 1) := by rfl

variable [Fact p.Prime] [CharP K p]

/-- The intermediate field `K(℘⁻¹(W))` inside `Ω` generated by Artin–Schreier roots of `W`. -/
noncomputable def elemAbelianPField
    (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) : IntermediateField K Ω :=
  IntermediateField.adjoin K
    { θ : Ω | ∃ a : K, artinSchreierCokerMk K p a ∈ W ∧ θ ^ p - θ = algebraMap K Ω a }

/-- Definitional description of `elemAbelianPField`. -/
theorem elemAbelianPField_def (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) :
    elemAbelianPField K Ω p W = IntermediateField.adjoin K
      { θ : Ω | ∃ a : K, artinSchreierCokerMk K p a ∈ W ∧ θ ^ p - θ = algebraMap K Ω a } := by rfl

/-- `elemAbelianPField` is monotone with respect to inclusion. -/
theorem elemAbelianPField_mono : Monotone (elemAbelianPField K Ω p) := fun _ _ hW ↦ by
  rw [elemAbelianPField_def, elemAbelianPField_def, IntermediateField.adjoin_le_iff]
  rintro θ ⟨a, ha, hθ⟩; exact IntermediateField.subset_adjoin K _ ⟨a, hW ha, hθ⟩

private theorem mem_of_as_eq_of_mem {E : IntermediateField K Ω} {θ y : Ω} (hy : y ∈ E)
    (heq : θ ^ p - θ = y ^ p - y) : θ ∈ E := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨c, hc⟩ := (artinSchreierHom_eq_iff Ω p θ y).mp
    (by simpa [ExpChar.artinSchreierHom_apply] using heq)
  rw [hc, ← map_zmodCast p (algebraMap K Ω) c]
  exact add_mem hy (IntermediateField.algebraMap_mem E _)

/-- `elemAbelianPField` sends `⊥` to `⊥`. -/
@[simp, grind =]
theorem elemAbelianPField_bot : elemAbelianPField K Ω p ⊥ = ⊥ := by
  refine le_antisymm ?_ bot_le; rw [elemAbelianPField_def, IntermediateField.adjoin_le_iff]
  rintro θ ⟨a, ha, hθ⟩
  obtain ⟨x, hx⟩ := (artinSchreierCokerMk_eq_zero_iff K p a).mp ((Submodule.mem_bot _).mp ha)
  exact mem_of_as_eq_of_mem K Ω p (IntermediateField.algebraMap_mem ⊥ x)
    (by rw [hθ, ← map_pow, ← map_sub, hx])

private theorem exists_artinSchreier_root_of_isSepClosed [IsSepClosed Ω] (a : K) :
    ∃ θ : Ω, θ ^ p - θ = algebraMap K Ω a := by
  have hdeg : (Polynomial.artinSchreierPoly p a).degree ≠ 0 := by
    rw [Polynomial.degree_artinSchreierPoly, Nat.cast_ne_zero]; exact (Fact.out : p.Prime).ne_zero
  obtain ⟨θ, hθ⟩ := IsSepClosed.exists_aeval_eq_zero (K := Ω) (Polynomial.artinSchreierPoly p a)
    hdeg (Polynomial.separable_artinSchreierPoly p a)
  exact ⟨θ, by simpa [sub_eq_zero] using hθ⟩

/-- Compositum compatibility: over separably closed `Ω`, `elemAbelianPField` preserves `⊔`. -/
theorem elemAbelianPField_sup [IsSepClosed Ω]
    (W₁ W₂ : Submodule (ZMod p) (ArtinSchreierCoker K p)) :
    elemAbelianPField K Ω p (W₁ ⊔ W₂) =
      elemAbelianPField K Ω p W₁ ⊔ elemAbelianPField K Ω p W₂ := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  refine le_antisymm ?_ (sup_le (elemAbelianPField_mono K Ω p le_sup_left)
    (elemAbelianPField_mono K Ω p le_sup_right))
  rw [elemAbelianPField_def, IntermediateField.adjoin_le_iff]; rintro θ ⟨a, ha, hθ⟩
  obtain ⟨w₁, hw₁, w₂, hw₂, hadd⟩ := Submodule.mem_sup.mp ha
  obtain ⟨a₁, rfl⟩ := artinSchreierCokerMk_surjective K p w₁
  obtain ⟨a₂, rfl⟩ := artinSchreierCokerMk_surjective K p w₂
  obtain ⟨θ₁, hθ₁⟩ := exists_artinSchreier_root_of_isSepClosed K Ω p a₁
  obtain ⟨θ₂, hθ₂⟩ := exists_artinSchreier_root_of_isSepClosed K Ω p a₂
  obtain ⟨x, hx⟩ := (artinSchreierCokerMk_eq_iff K p a (a₁ + a₂)).mp (by rw [map_add, hadd])
  set E12 := elemAbelianPField K Ω p W₁ ⊔ elemAbelianPField K Ω p W₂
  refine mem_of_as_eq_of_mem K Ω p (y := θ₁ + θ₂ + algebraMap K Ω x)
    (add_mem (add_mem
      ((le_sup_left : elemAbelianPField K Ω p W₁ ≤ E12)
        (IntermediateField.subset_adjoin K _ ⟨a₁, hw₁, hθ₁⟩))
      ((le_sup_right : elemAbelianPField K Ω p W₂ ≤ E12)
        (IntermediateField.subset_adjoin K _ ⟨a₂, hw₂, hθ₂⟩)))
      (IntermediateField.algebraMap_mem E12 x)) ?_
  have h12 := (ExpChar.artinSchreierHom Ω p).map_add (θ₁ + θ₂) (algebraMap K Ω x)
  rw [(ExpChar.artinSchreierHom Ω p).map_add θ₁ θ₂] at h12
  simp only [ExpChar.artinSchreierHom_apply] at h12
  rw [h12, hθ, hθ₁, hθ₂, ← map_pow, ← map_sub, hx, map_sub, map_add]; ring

/-- The Artin–Schreier subspace of `ArtinSchreierCoker K p` of classes splitting in `E`. -/
noncomputable def elemAbelianPSubspace
    (E : IntermediateField K Ω) : Submodule (ZMod p) (ArtinSchreierCoker K p) where
  carrier := { c | ∃ a : K, artinSchreierCokerMk K p a = c ∧ ∃ θ : E, θ ^ p - θ = algebraMap K E a }
  zero_mem' := ⟨0, map_zero _, 0, by simp [(Fact.out : p.Prime).ne_zero]⟩
  add_mem' := by
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    rintro _ _ ⟨a₁, rfl, θ₁, hθ₁⟩ ⟨a₂, rfl, θ₂, hθ₂⟩
    refine ⟨a₁ + a₂, map_add _ _ _, θ₁ + θ₂, ?_⟩
    have hadd := (ExpChar.artinSchreierHom E p).map_add θ₁ θ₂
    simp only [ExpChar.artinSchreierHom_apply] at hadd; rw [hadd, hθ₁, hθ₂, map_add]
  smul_mem' := by
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    rintro r _ ⟨a, rfl, θ, hθ⟩
    refine ⟨(ZMod.cast r : K) * a, artinSchreierCokerMk_zmodCast_mul K p r a,
      (ZMod.cast r : E) * θ, ?_⟩
    have hmul := artinSchreierHom_zmodCast_mul E p r θ
    simp only [ExpChar.artinSchreierHom_apply] at hmul
    rw [hmul, hθ, map_mul, map_zmodCast p (algebraMap K E) r]

/-- Membership criterion for `elemAbelianPSubspace`. -/
theorem mem_elemAbelianPSubspace_iff (E : IntermediateField K Ω) (c : ArtinSchreierCoker K p) :
    c ∈ elemAbelianPSubspace K Ω p E ↔
      ∃ a : K, artinSchreierCokerMk K p a = c ∧ ∃ θ : E, θ ^ p - θ = algebraMap K E a := by rfl

/-- `elemAbelianPSubspace` is monotone with respect to inclusion. -/
theorem elemAbelianPSubspace_mono : Monotone (elemAbelianPSubspace K Ω p) :=
  fun _ _ hE _ ⟨a, ha, θ, hθ⟩ ↦
    ⟨a, ha, ⟨θ.1, hE θ.2⟩, Subtype.ext (by simpa using congrArg Subtype.val hθ)⟩

/-- `elemAbelianPSubspace` sends `⊥` to `⊥`. -/
@[simp, grind =]
theorem elemAbelianPSubspace_bot : elemAbelianPSubspace K Ω p (⊥ : IntermediateField K Ω) = ⊥ := by
  refine le_antisymm ?_ bot_le; rintro c ⟨a, rfl, θ, hθ⟩
  rw [Submodule.mem_bot, artinSchreierCokerMk_eq_zero_iff]
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp θ.2
  exact ⟨x, (algebraMap K Ω).injective
    (by simpa [map_sub, map_pow, hx] using congrArg Subtype.val hθ)⟩

/-- Over separably closed `Ω`, every class in `W` has a root in `elemAbelianPField K Ω p W`. -/
theorem elemAbelianPField_hasRootsIn [IsSepClosed Ω]
    (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) :
    artinSchreierHasRootsIn K (elemAbelianPField K Ω p W) p W := fun w hw ↦ by
  obtain ⟨a, ha⟩ := artinSchreierCokerMk_surjective K p w
  obtain ⟨θ, hθ_eq⟩ := exists_artinSchreier_root_of_isSepClosed K Ω p a
  exact ⟨a, ⟨θ, IntermediateField.subset_adjoin K _ ⟨a, ha.symm ▸ hw, hθ_eq⟩⟩, ha,
    Subtype.ext (by simpa using hθ_eq)⟩

/-- `elemAbelianPField K Ω p W` is generated over `K` by the Artin–Schreier roots of `W` in it. -/
theorem elemAbelianPField_adjoin_roots_eq_top
    (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) :
    IntermediateField.adjoin K
      { θ : elemAbelianPField K Ω p W |
          ∃ a : K, artinSchreierCokerMk K p a ∈ W ∧
            θ ^ p - θ = algebraMap K (elemAbelianPField K Ω p W) a } = ⊤ :=
  adjoin_eq_top_of_le_map <| IntermediateField.adjoin_le_iff.mpr fun θ ⟨a, haW, hθ⟩ ↦
    (IntermediateField.mem_map _).mpr ⟨⟨θ, IntermediateField.subset_adjoin K _ ⟨a, haW, hθ⟩⟩,
      IntermediateField.subset_adjoin K _ ⟨a, haW, Subtype.ext (by simpa using hθ)⟩, rfl⟩

private theorem elemAbelianPField_span_singleton
    (a : K) {θ : Ω} (hθ : θ ^ p - θ = algebraMap K Ω a) :
    elemAbelianPField K Ω p (Submodule.span (ZMod p) {artinSchreierCokerMk K p a}) = K⟮θ⟯ := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr <| Set.singleton_subset_iff.mpr <|
    IntermediateField.subset_adjoin K _ ⟨a, Submodule.subset_span rfl, hθ⟩)
  rw [elemAbelianPField_def, IntermediateField.adjoin_le_iff]; rintro θ' ⟨a', ha', hθ'⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha'
  obtain ⟨x, hx⟩ := (artinSchreierCokerMk_eq_iff K p a' ((ZMod.cast r : K) * a)).mp
    (by rw [artinSchreierCokerMk_zmodCast_mul, hr])
  refine mem_of_as_eq_of_mem K Ω p (y := (ZMod.cast r : Ω) * θ + algebraMap K Ω x)
    (add_mem (mul_mem (by
      rw [← map_zmodCast p (algebraMap K Ω) r]; exact IntermediateField.algebraMap_mem _ _)
    (IntermediateField.mem_adjoin_simple_self K θ)) (IntermediateField.algebraMap_mem _ x)) ?_
  have hlin := (ExpChar.artinSchreierHom Ω p).map_add ((ZMod.cast r : Ω) * θ) (algebraMap K Ω x)
  rw [artinSchreierHom_zmodCast_mul] at hlin; simp only [ExpChar.artinSchreierHom_apply] at hlin
  rw [hlin, hθ', hθ, ← map_pow, ← map_sub, hx, map_sub, map_mul, map_zmodCast p (algebraMap K Ω) r]
  ring

private theorem isElemAbelianPExt_elemAbelianPField [IsSepClosed Ω]
    (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) [FiniteDimensional (ZMod p) W] :
    IsElemAbelianPExt K Ω p (elemAbelianPField K Ω p W) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ZMod p) (M := W)
  let s' : Finset (ArtinSchreierCoker K p) := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hW_span : Submodule.span (ZMod p) (s' : Set (ArtinSchreierCoker K p)) = W := by
    simpa [s', Submodule.map_span] using congrArg (Submodule.map W.subtype) hs
  let aOf : ArtinSchreierCoker K p → K := fun c ↦ (artinSchreierCokerMk_surjective K p c).choose
  let θOf : ArtinSchreierCoker K p → Ω :=
    fun c ↦ (exists_artinSchreier_root_of_isSepClosed K Ω p (aOf c)).choose
  have hθOf : ∀ c, (θOf c) ^ p - θOf c = algebraMap K Ω (aOf c) :=
    fun c ↦ (exists_artinSchreier_root_of_isSepClosed K Ω p (aOf c)).choose_spec
  have hE_eq : elemAbelianPField K Ω p W = IntermediateField.adjoin K (θOf '' (s' : Set _)) := by
    rw [← hW_span]
    induction s' using Finset.induction_on with
    | empty => simp [elemAbelianPField_bot]
    | @insert c t _ ih =>
      have h1 : elemAbelianPField K Ω p (Submodule.span (ZMod p) {c}) = K⟮θOf c⟯ := by
        simpa [aOf, (artinSchreierCokerMk_surjective K p c).choose_spec] using
          elemAbelianPField_span_singleton K Ω p (aOf c) (hθOf c)
      rw [Finset.coe_insert, Submodule.span_insert, elemAbelianPField_sup, ih, h1,
        Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union]
  set E := elemAbelianPField K Ω p W
  have hsep : Algebra.IsSeparable K E := by
    rw [hE_eq, IntermediateField.isSeparable_adjoin_iff_isSeparable]; rintro _ ⟨c, _, rfl⟩
    exact (Polynomial.separable_artinSchreierPoly p (aOf c)).of_dvd
      (minpoly.dvd K (θOf c) (by simpa [sub_eq_zero] using hθOf c))
  let P : K[X] := ∏ c ∈ s', Polynomial.artinSchreierPoly p (aOf c)
  have hP_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦ (Polynomial.monic_artinSchreierPoly p (aOf c)).ne_zero
  let θE : s' → E :=
    fun c ↦ ⟨θOf c.1, hE_eq.symm ▸ IntermediateField.subset_adjoin K _ ⟨c.1, c.2, rfl⟩⟩
  have hθE : ∀ c : s', (θE c) ^ p - θE c = algebraMap K E (aOf c.1) :=
    fun c ↦ Subtype.ext (by simpa using hθOf c.1)
  have hsplit : IsSplittingField K E P := by
    refine ⟨?_, top_unique ?_⟩
    · rw [Polynomial.map_prod]; exact Splits.prod fun c hc ↦ by
        simpa [Polynomial.artinSchreierPoly_def] using TauCeti.ArtinSchreier.splits (hθE ⟨c, hc⟩)
    · have hsub : IntermediateField.adjoin K (Set.range θE) = ⊤ := adjoin_eq_top_of_le_map <| by
        conv_lhs => rw [hE_eq]
        rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨c, hc, rfl⟩
        exact (IntermediateField.mem_map _).mpr
          ⟨θE ⟨c, hc⟩, IntermediateField.subset_adjoin K _ ⟨⟨c, hc⟩, rfl⟩, rfl⟩
      rw [← IntermediateField.top_toSubalgebra, ← hsub,
        IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx ↦ by
          obtain ⟨c, rfl⟩ := hx
          exact ⟨Polynomial.artinSchreierPoly p (aOf c.1),
            (Polynomial.monic_artinSchreierPoly p _).ne_zero,
            by simpa [sub_eq_zero] using hθE c⟩]
      refine Algebra.adjoin_mono fun _ ⟨c, hx⟩ ↦ hx ▸ ?_
      rw [mem_rootSet_of_ne hP_ne, map_prod]
      exact Finset.prod_eq_zero c.2 (by simpa [sub_eq_zero] using hθE c)
  have hfd : FiniteDimensional K E := IsSplittingField.finiteDimensional E P
  have hgal : IsGalois K E := isGalois_iff.mpr ⟨hsep, Normal.of_isSplittingField P⟩
  have hinj := artinSchreierPairingHom_injective p (elemAbelianPField_hasRootsIn K Ω p W)
    (elemAbelianPField_adjoin_roots_eq_top K Ω p W)
  exact ⟨hfd, hgal, fun σ τ ↦ hinj (by rw [map_mul, map_mul, mul_comm]), fun σ ↦ hinj (by
    rw [map_pow, map_one]; apply Multiplicative.toAdd.injective; ext w
    simp [toAdd_pow, nsmul_eq_mul, CharP.cast_eq_zero])⟩

private theorem card_le_gal_of_elemAbelianPExt {E : IntermediateField K Ω}
    (hExt : IsElemAbelianPExt K Ω p E) (V : Submodule (ZMod p) (ArtinSchreierCoker K p))
    (hV : artinSchreierHasRootsIn K E p V) : Finite V ∧ Nat.card V ≤ Nat.card Gal(E/K) := by
  obtain ⟨hfd, hgal, hcomm, hexp⟩ := hExt
  let cg : CommGroup Gal(E/K) := { (inferInstance : Group Gal(E/K)) with mul_comm := hcomm }
  obtain ⟨_, hcard_H⟩ := @natCard_hom_zmod_eq_aux Gal(E/K) cg inferInstance p _
    (@AddCommGroup.zmodModule p (Additive Gal(E/K)) (@Additive.addCommGroup Gal(E/K) cg)
      fun x ↦ by change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1; rw [hexp])
  let Φ : V → (Gal(E/K) →* Multiplicative (ZMod p)) := fun v ↦
    ⟨⟨fun σ ↦ Multiplicative.ofAdd (artinSchreierPairing K E p V hV σ v), by simp⟩,
      fun σ τ ↦ by simp [artinSchreierPairing_mul p hV σ τ v]⟩
  have hΦ_inj : Function.Injective Φ := fun v₁ v₂ hv ↦ sub_eq_zero.mp <|
    artinSchreierPairing_right_nondegenerate p hV (v₁ - v₂) fun σ ↦ by
      have heq : artinSchreierPairing K E p V hV σ v₁ = artinSchreierPairing K E p V hV σ v₂ :=
        congrArg Multiplicative.toAdd (DFunLike.congr_fun hv σ)
      have hsub : artinSchreierPairing K E p V hV σ (v₁ - v₂) +
          artinSchreierPairing K E p V hV σ v₂ = artinSchreierPairing K E p V hV σ v₁ := by
        rw [← artinSchreierPairing_add, sub_add_cancel]
      linear_combination hsub + heq
  exact ⟨Finite.of_injective Φ hΦ_inj, hcard_H ▸ Nat.card_le_card_of_injective Φ hΦ_inj⟩

private theorem natCard_mult_dual (W : Submodule (ZMod p) (ArtinSchreierCoker K p))
    [FiniteDimensional (ZMod p) W] :
    Finite (Multiplicative (Module.Dual (ZMod p) W)) ∧
      Nat.card (Multiplicative (Module.Dual (ZMod p) W)) = p ^ Module.finrank (ZMod p) W := by
  have : Finite (Module.Dual (ZMod p) W) := Module.finite_of_finite (ZMod p)
  exact ⟨Finite.of_equiv _ Multiplicative.ofAdd, by
    rw [Nat.card_congr Multiplicative.toAdd, Module.natCard_eq_pow_finrank (K := ZMod p),
      Subspace.dual_finrank_eq, Nat.card_zmod]⟩

/-- Degree law for `elemAbelianPField K Ω p W`: `[K(℘⁻¹(W)) : K] = p ^ dim_{𝔽_p} W`. -/
theorem elemAbelianPField_finrank [IsSepClosed Ω]
    (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) [FiniteDimensional (ZMod p) W] :
    Module.finrank K (elemAbelianPField K Ω p W) = p ^ Module.finrank (ZMod p) W := by
  have hExt := isElemAbelianPExt_elemAbelianPField K Ω p W
  have ⟨hfd, hgal, _, _⟩ := hExt; have hW := elemAbelianPField_hasRootsIn K Ω p W
  obtain ⟨_, hcard_dual⟩ := natCard_mult_dual K p W
  have hle : Nat.card Gal(↥(elemAbelianPField K Ω p W)/K) ≤ p ^ Module.finrank (ZMod p) W :=
    hcard_dual ▸ Nat.card_le_card_of_injective _
      (artinSchreierPairingHom_injective p hW (elemAbelianPField_adjoin_roots_eq_top K Ω p W))
  have hcard_W : Nat.card W = p ^ Module.finrank (ZMod p) W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [← IsGalois.card_aut_eq_finrank]
  exact le_antisymm hle (hcard_W ▸ (card_le_gal_of_elemAbelianPExt K Ω p hExt W hW).2)

/-- **Canonical Artin–Schreier perfect duality isomorphism**:
`Gal(K(℘⁻¹(W))/K) ≃* Multiplicative (Module.Dual (ZMod p) W)`. -/
noncomputable def artinSchreierPairingEquiv [IsSepClosed Ω]
    (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) [FiniteDimensional (ZMod p) W] :
    Gal(↥(elemAbelianPField K Ω p W)/K) ≃* Multiplicative (Module.Dual (ZMod p) W) := by
  let E := elemAbelianPField K Ω p W
  obtain ⟨hfd, hgal, _, _⟩ := isElemAbelianPExt_elemAbelianPField K Ω p W
  have hW := elemAbelianPField_hasRootsIn K Ω p W
  have hinj := artinSchreierPairingHom_injective p hW
    (elemAbelianPField_adjoin_roots_eq_top K Ω p W)
  obtain ⟨_, hcard_dual⟩ := natCard_mult_dual K p W
  have : Finite Gal(E/K) := Finite.of_injective _ hinj
  let : Fintype Gal(E/K) := Fintype.ofFinite _
  let : Fintype (Multiplicative (Module.Dual (ZMod p) W)) := Fintype.ofFinite _
  refine MulEquiv.ofBijective (artinSchreierPairingHom K E p W hW)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    elemAbelianPField_finrank K Ω p W, hcard_dual]

/-- Pointwise evaluation of `artinSchreierPairingEquiv` agrees with `artinSchreierPairing`. -/
@[simp, grind =]
theorem artinSchreierPairingEquiv_apply [IsSepClosed Ω]
    (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) [FiniteDimensional (ZMod p) W]
    (σ : Gal(↥(elemAbelianPField K Ω p W)/K)) (w : W) :
    Multiplicative.toAdd (artinSchreierPairingEquiv K Ω p W σ) w =
      artinSchreierPairing K (elemAbelianPField K Ω p W) p W
        (elemAbelianPField_hasRootsIn K Ω p W) σ w := by rfl

/-- **Complete Artin–Schreier perfect pairing theorem**: bilinearity, left/right nondegeneracy,
canonical duality isomorphism, and `[L : K] = p ^ dim_{𝔽_p} W`. -/
theorem artinSchreier_abelianP_galoisPairing [IsSepClosed Ω]
    (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) [FiniteDimensional (ZMod p) W] :
    let L := elemAbelianPField K Ω p W
    let hW := elemAbelianPField_hasRootsIn K Ω p W
    (∀ σ τ : Gal(L/K), ∀ w : W,
        artinSchreierPairing K L p W hW (σ * τ) w =
          artinSchreierPairing K L p W hW σ w + artinSchreierPairing K L p W hW τ w) ∧
      (∀ σ : Gal(L/K), ∀ w₁ w₂ : W,
        artinSchreierPairing K L p W hW σ (w₁ + w₂) =
          artinSchreierPairing K L p W hW σ w₁ + artinSchreierPairing K L p W hW σ w₂) ∧
      (∀ σ : Gal(L/K), ∀ (r : ZMod p) (w : W),
        artinSchreierPairing K L p W hW σ (r • w) =
          r * artinSchreierPairing K L p W hW σ w) ∧
      (∀ σ : Gal(L/K), (∀ w : W, artinSchreierPairing K L p W hW σ w = 0) → σ = 1) ∧
      (∀ w : W, (∀ σ : Gal(L/K), artinSchreierPairing K L p W hW σ w = 0) → w = 0) ∧
      (∃ e : Gal(L/K) ≃* Multiplicative (Module.Dual (ZMod p) W),
        ∀ σ w, Multiplicative.toAdd (e σ) w = artinSchreierPairing K L p W hW σ w) ∧
      Module.finrank K L = p ^ Module.finrank (ZMod p) W := by
  obtain ⟨hfd, hgal, _, _⟩ := isElemAbelianPExt_elemAbelianPField K Ω p W
  let hW := elemAbelianPField_hasRootsIn K Ω p W
  exact ⟨artinSchreierPairing_mul p hW, artinSchreierPairing_add p hW,
    artinSchreierPairing_smul p hW,
    artinSchreierPairing_left_nondegenerate p hW (elemAbelianPField_adjoin_roots_eq_top K Ω p W),
    artinSchreierPairing_right_nondegenerate p hW,
    ⟨artinSchreierPairingEquiv K Ω p W, artinSchreierPairingEquiv_apply K Ω p W⟩,
    elemAbelianPField_finrank K Ω p W⟩

private theorem elemAbelianPSubspace_hasRootsIn (E : IntermediateField K Ω) :
    artinSchreierHasRootsIn K E p (elemAbelianPSubspace K Ω p E) :=
  fun _ ⟨a, ha, θ, hθ⟩ ↦ ⟨a, θ, ha, hθ⟩

private theorem elemAbelianPSubspace_elemAbelianPField [IsSepClosed Ω]
    (W : Submodule (ZMod p) (ArtinSchreierCoker K p)) [FiniteDimensional (ZMod p) W] :
    elemAbelianPSubspace K Ω p (elemAbelianPField K Ω p W) = W := by
  set E := elemAbelianPField K Ω p W; set V := elemAbelianPSubspace K Ω p E
  have hExt := isElemAbelianPExt_elemAbelianPField K Ω p W; have ⟨hfd, hgal, _, _⟩ := hExt
  have hle : W ≤ V := fun w hw ↦
    let ⟨a, θ, ha, hθ⟩ := elemAbelianPField_hasRootsIn K Ω p W w hw; ⟨a, ha, θ, hθ⟩
  obtain ⟨hfin_V, hcard_V⟩ :=
    card_le_gal_of_elemAbelianPExt K Ω p hExt V (elemAbelianPSubspace_hasRootsIn K Ω p E)
  have hcard_gal : Nat.card Gal(E/K) = Nat.card W := by
    rw [IsGalois.card_aut_eq_finrank, elemAbelianPField_finrank K Ω p W,
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  let inc : W → V := fun x ↦ ⟨x.1, hle x.2⟩
  have hinc : Function.Injective inc := fun _ _ h ↦ Subtype.ext (congrArg (fun z : V ↦ z.1) h)
  have : Finite W := Module.finite_of_finite (ZMod p)
  let : Fintype W := Fintype.ofFinite W; let : Fintype V := Fintype.ofFinite V
  have hsurj := ((Fintype.bijective_iff_injective_and_card inc).mpr ⟨hinc, by
    simpa only [← Nat.card_eq_fintype_card] using
      le_antisymm (Nat.card_le_card_of_injective inc hinc) (hcard_gal ▸ hcard_V)⟩).2
  refine le_antisymm (fun x hx ↦ ?_) hle
  obtain ⟨⟨y, hy⟩, hyx⟩ := hsurj ⟨x, hx⟩
  have heq : y = x := congrArg (fun z : V ↦ z.1) hyx; rwa [← heq]

private theorem elemAbelianPField_elemAbelianPSubspace_eq {E : IntermediateField K Ω}
    (hExt : IsElemAbelianPExt K Ω p E) :
    elemAbelianPField K Ω p (elemAbelianPSubspace K Ω p E) = E := by
  obtain ⟨hfd, hgal, hcomm, hexp⟩ := hExt
  set V := elemAbelianPSubspace K Ω p E; set F := elemAbelianPField K Ω p V
  have hF_le : F ≤ E := by
    change elemAbelianPField K Ω p V ≤ E
    rw [elemAbelianPField_def, IntermediateField.adjoin_le_iff]; rintro θ ⟨a, haV, hθ⟩
    obtain ⟨θ₀, hθ₀⟩ := artinSchreierHasRootsIn_forall_rep p
      (elemAbelianPSubspace_hasRootsIn K Ω p E) haV
    exact mem_of_as_eq_of_mem K Ω p θ₀.2 (hθ.trans (by simpa using (congrArg Subtype.val hθ₀).symm))
  let F_E : IntermediateField K E := F.comap E.val
  have hfix_bot : F_E.fixingSubgroup = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]; intro σ hσ; by_contra hσ_ne
    let cg : CommGroup Gal(E/K) := { (inferInstance : Group Gal(E/K)) with mul_comm := hcomm }
    obtain ⟨χ, hχ_ne, hχ_surj⟩ := @exists_char_ne_one_aux Gal(E/K) cg p _
      (@AddCommGroup.zmodModule p (Additive Gal(E/K)) (@Additive.addCommGroup Gal(E/K) cg)
        fun x ↦ by change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1; rw [hexp])
      σ hσ_ne
    set H : Subgroup Gal(E/K) := χ.ker
    let L : IntermediateField K E := IntermediateField.fixedField H
    have hdeg_L : Module.finrank K L = p := by
      have hq : Nat.card (Gal(E/K) ⧸ H) = p := by
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ hχ_surj).toEquiv,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have hmul := Module.finrank_mul_finrank K L E
      rw [← IsGalois.card_aut_eq_finrank K E, IntermediateField.finrank_fixedField_eq_card H,
        Subgroup.card_eq_card_quotient_mul_card_subgroup H, hq,
        mul_comm (Module.finrank K L) (Nat.card H), mul_comm p (Nat.card H)] at hmul
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
    have : IsGalois K L :=
      isGalois_iff.mpr ⟨Algebra.isSeparable_tower_bot_of_isSeparable K L E, inferInstance⟩
    obtain ⟨a, α, hα_eq, hα_top, _⟩ :=
      additiveHilbert90_cyclicP_artinSchreierClassification (K := K) (L := L) p hdeg_L
    have hα_E : α.1 ^ p - α.1 = algebraMap K E a := by simpa using congrArg Subtype.val hα_eq
    have hσ_fix_α : σ α.1 = α.1 := hσ ⟨α.1, IntermediateField.subset_adjoin K _
      ⟨a, ⟨a, rfl, α.1, hα_E⟩, by simpa using congrArg Subtype.val hα_E⟩⟩
    have hσ_in_H : σ ∈ H := by
      rw [← IntermediateField.fixingSubgroup_fixedField H]; intro y
      have hle : K⟮α⟯ ≤ (IntermediateField.fixedField (Subgroup.zpowers σ)).comap L.val :=
        IntermediateField.adjoin_le_iff.mpr <|
          Set.singleton_subset_iff.mpr (mem_fixedField_zpowers_of_fix hσ_fix_α)
      exact hle (hα_top.symm ▸ IntermediateField.mem_top) ⟨σ, Subgroup.mem_zpowers σ⟩
    exact hχ_ne hσ_in_H
  have hFE_top : F_E = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup F_E, hfix_bot]; exact IntermediateField.fixedField_bot
  exact le_antisymm hF_le fun x hxE ↦ show (⟨x, hxE⟩ : E) ∈ F_E from hFE_top.symm ▸ trivial

/-- **Order-preserving Artin–Schreier correspondence** between finite-dimensional
`(ZMod p)`-subspaces of `ArtinSchreierCoker K p` and finite elementary abelian `p`-extensions
of `K` inside separably closed `Ω`. -/
noncomputable def elemAbelianPOrderIso [IsSepClosed Ω] :
    { W : Submodule (ZMod p) (ArtinSchreierCoker K p) // FiniteDimensional (ZMod p) W } ≃o
      { E : IntermediateField K Ω // IsElemAbelianPExt K Ω p E } where
  toFun W := ⟨elemAbelianPField K Ω p W.1,
    have : FiniteDimensional (ZMod p) W.1 := W.2; isElemAbelianPExt_elemAbelianPField K Ω p W.1⟩
  invFun E := ⟨elemAbelianPSubspace K Ω p E.1, by
    have := (card_le_gal_of_elemAbelianPExt K Ω p E.2
      (elemAbelianPSubspace K Ω p E.1) (elemAbelianPSubspace_hasRootsIn K Ω p E.1)).1
    exact Module.Finite.of_finite⟩
  left_inv W := Subtype.ext <| have : FiniteDimensional (ZMod p) W.1 := W.2
    elemAbelianPSubspace_elemAbelianPField K Ω p W.1
  right_inv E := Subtype.ext (elemAbelianPField_elemAbelianPSubspace_eq K Ω p E.2)
  map_rel_iff' := fun {W₁ W₂} ↦ by
    have : FiniteDimensional (ZMod p) W₁.1 := W₁.2; have : FiniteDimensional (ZMod p) W₂.1 := W₂.2
    refine ⟨fun h ↦ ?_, fun h ↦ elemAbelianPField_mono K Ω p h⟩
    have hsub := elemAbelianPSubspace_mono K Ω p (show elemAbelianPField K Ω p W₁.1 ≤
      elemAbelianPField K Ω p W₂.1 from h)
    rwa [elemAbelianPSubspace_elemAbelianPField K Ω p W₁.1,
      elemAbelianPSubspace_elemAbelianPField K Ω p W₂.1] at hsub

/-- Forward evaluation of `elemAbelianPOrderIso`. -/
@[simp, grind =]
theorem elemAbelianPOrderIso_apply [IsSepClosed Ω]
    (W : { W : Submodule (ZMod p) (ArtinSchreierCoker K p) // FiniteDimensional (ZMod p) W }) :
    (elemAbelianPOrderIso K Ω p W : IntermediateField K Ω) = elemAbelianPField K Ω p W.1 := by rfl

/-- Inverse evaluation of `elemAbelianPOrderIso`. -/
@[simp, grind =]
theorem elemAbelianPOrderIso_symm_apply [IsSepClosed Ω]
    (E : { E : IntermediateField K Ω // IsElemAbelianPExt K Ω p E }) :
    ((elemAbelianPOrderIso K Ω p).symm E : Submodule (ZMod p) (ArtinSchreierCoker K p)) =
      elemAbelianPSubspace K Ω p E.1 := by rfl

/-- Monotonicity of `elemAbelianPOrderIso`. -/
theorem elemAbelianPOrderIso_mono [IsSepClosed Ω] : Monotone (elemAbelianPOrderIso K Ω p) :=
  (elemAbelianPOrderIso K Ω p).monotone

/-- `sup` / compositum compatibility of `elemAbelianPOrderIso`. -/
theorem elemAbelianPOrderIso_sup [IsSepClosed Ω]
    (W₁ W₂ : { W : Submodule (ZMod p) (ArtinSchreierCoker K p) // FiniteDimensional (ZMod p) W }) :
    have : FiniteDimensional (ZMod p) W₁.1 := W₁.2
    have : FiniteDimensional (ZMod p) W₂.1 := W₂.2
    (elemAbelianPOrderIso K Ω p ⟨W₁.1 ⊔ W₂.1, inferInstance⟩ : IntermediateField K Ω) =
      (elemAbelianPOrderIso K Ω p W₁ : IntermediateField K Ω) ⊔
        (elemAbelianPOrderIso K Ω p W₂ : IntermediateField K Ω) := by
  have : FiniteDimensional (ZMod p) W₁.1 := W₁.2; have : FiniteDimensional (ZMod p) W₂.1 := W₂.2
  exact elemAbelianPField_sup K Ω p W₁.1 W₂.1
end ArtinSchreierCorrespondence

/-! ### 6. Concrete Positive and Negative Non-Vacuity Witnesses -/

section NonVacuityWitnesses
private theorem zmod_not_mem_asRange {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (h : ∀ w : ZMod p, w ^ p - w ≠ a) : a ∉ (ExpChar.artinSchreierHom (ZMod p) p).range :=
  fun ⟨w, hw⟩ ↦ h w (by simpa [ExpChar.artinSchreierHom_apply] using hw)

/-- Irreducible vs. split polynomial witness over `ZMod 2`. -/
private theorem artinSchreierPoly_zmod2_witness :
    (Polynomial.artinSchreierPoly 2 (0 : ZMod 2)).Splits ∧
      ¬ Irreducible (Polynomial.artinSchreierPoly 2 (0 : ZMod 2)) ∧
      Irreducible (Polynomial.artinSchreierPoly 2 (1 : ZMod 2)) ∧
      ¬ (Polynomial.artinSchreierPoly 2 (1 : ZMod 2)).Splits := by
  have h0 : (0 : ZMod 2) ∈ (ExpChar.artinSchreierHom (ZMod 2) 2).range := ⟨0, by simp⟩
  have h1 : (1 : ZMod 2) ∉ (ExpChar.artinSchreierHom (ZMod 2) 2).range :=
    zmod_not_mem_asRange (by decide)
  exact ⟨(artinSchreierPoly_splits_iff _ 2 0).mpr h0,
    (artinSchreierPoly_irred_iff _ 2 0).not.mpr (not_not.mpr h0),
    (artinSchreierPoly_irred_iff _ 2 1).mpr h1, (artinSchreierPoly_splits_iff _ 2 1).not.mpr h1⟩

/-- Irreducible vs. split polynomial witness over `ZMod 3`. -/
private theorem artinSchreierPoly_zmod3_witness :
    (Polynomial.artinSchreierPoly 3 (0 : ZMod 3)).Splits ∧
      ¬ Irreducible (Polynomial.artinSchreierPoly 3 (0 : ZMod 3)) ∧
      Irreducible (Polynomial.artinSchreierPoly 3 (1 : ZMod 3)) ∧
      ¬ (Polynomial.artinSchreierPoly 3 (1 : ZMod 3)).Splits ∧
      Irreducible (Polynomial.artinSchreierPoly 3 (2 : ZMod 3)) ∧
      ¬ (Polynomial.artinSchreierPoly 3 (2 : ZMod 3)).Splits := by
  have h0 : (0 : ZMod 3) ∈ (ExpChar.artinSchreierHom (ZMod 3) 3).range := ⟨0, by simp⟩
  have h1 : (1 : ZMod 3) ∉ (ExpChar.artinSchreierHom (ZMod 3) 3).range :=
    zmod_not_mem_asRange (by decide)
  have h2 : (2 : ZMod 3) ∉ (ExpChar.artinSchreierHom (ZMod 3) 3).range :=
    zmod_not_mem_asRange (by decide)
  exact ⟨(artinSchreierPoly_splits_iff _ 3 0).mpr h0,
    (artinSchreierPoly_irred_iff _ 3 0).not.mpr (not_not.mpr h0),
    (artinSchreierPoly_irred_iff _ 3 1).mpr h1, (artinSchreierPoly_splits_iff _ 3 1).not.mpr h1,
    (artinSchreierPoly_irred_iff _ 3 2).mpr h2, (artinSchreierPoly_splits_iff _ 3 2).not.mpr h2⟩

private theorem additiveHilbert90_zmod_base (p : ℕ) [Fact p.Prime]
    (hirr : Irreducible (Polynomial.artinSchreierPoly p (1 : ZMod p))) :
    let : Fact (Irreducible (Polynomial.artinSchreierPoly p (1 : ZMod p))) := ⟨hirr⟩
    let L := AdjoinRoot (Polynomial.artinSchreierPoly p (1 : ZMod p))
    let σ := (artinSchreierPolyAdjoinRootGalEquiv (ZMod p) p hirr).symm (Multiplicative.ofAdd 1)
    Subgroup.zpowers σ = ⊤ ∧
      σ (AdjoinRoot.root (Polynomial.artinSchreierPoly p (1 : ZMod p))) =
        AdjoinRoot.root (Polynomial.artinSchreierPoly p (1 : ZMod p)) + 1 ∧
      Algebra.trace (ZMod p) L (1 : L) = 0 ∧ ∃ γ : L, (1 : L) = σ γ - γ := by
  let : Fact (Irreducible (Polynomial.artinSchreierPoly p (1 : ZMod p))) := ⟨hirr⟩
  let L := AdjoinRoot (Polynomial.artinSchreierPoly p (1 : ZMod p)); let α : L := AdjoinRoot.root _
  have hcyc := artinSchreierPoly_adjoinRoot_cyclicGalois (ZMod p) p hirr
  have : IsSplittingField (ZMod p) L (Polynomial.artinSchreierPoly p (1 : ZMod p)) := hcyc.1
  have : IsGalois (ZMod p) L := hcyc.2.1
  have : FiniteDimensional (ZMod p) L :=
    IsSplittingField.finiteDimensional L (Polynomial.artinSchreierPoly p (1 : ZMod p))
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  let e := artinSchreierPolyAdjoinRootGalEquiv (ZMod p) p hirr
  let σ : Gal(L / ZMod p) := e.symm (Multiplicative.ofAdd 1)
  have hσ : Subgroup.zpowers σ = ⊤ := eq_top_iff.mpr fun τ _ ↦
    ⟨(Multiplicative.toAdd (e τ)).val, e.injective <| by
      rw [map_zpow, e.apply_symm_apply]; apply Multiplicative.toAdd.injective; simp [toAdd_zpow]⟩
  have hσα : σ α = α + 1 := by
    simpa [ZMod.cast_one] using
      artinSchreierPolyAdjoinRootGalEquiv_symm_apply_root (ZMod p) p hirr 1
  have h1 : (1 : L) = σ α - α := by rw [hσα]; ring
  exact ⟨hσ, hσα, (additiveHilbert90_cyclicTraceZero σ hσ (1 : L)).mpr ⟨α, h1⟩, ⟨α, h1⟩⟩

/-- Concrete Additive Hilbert 90 witness over `ZMod 2`. -/
private theorem additiveHilbert90_zmod2_witness :
    let hirr : Irreducible (Polynomial.artinSchreierPoly 2 (1 : ZMod 2)) :=
      artinSchreierPoly_zmod2_witness.2.2.1
    let : Fact (Irreducible (Polynomial.artinSchreierPoly 2 (1 : ZMod 2))) := ⟨hirr⟩
    let L := AdjoinRoot (Polynomial.artinSchreierPoly 2 (1 : ZMod 2))
    ∃ σ : Gal(L / ZMod 2), Subgroup.zpowers σ = ⊤ ∧
      (Algebra.trace (ZMod 2) L (1 : L) = 0 ∧ ∃ γ : L, (1 : L) = σ γ - γ) ∧
      (Algebra.trace (ZMod 2) L (AdjoinRoot.root (Polynomial.artinSchreierPoly 2 (1 : ZMod 2))) ≠
        0 ∧
        ¬ ∃ γ : L,
          AdjoinRoot.root (Polynomial.artinSchreierPoly 2 (1 : ZMod 2)) = σ γ - γ) := by
  have hirr := artinSchreierPoly_zmod2_witness.2.2.1
  let : Fact (Irreducible (Polynomial.artinSchreierPoly 2 (1 : ZMod 2))) := ⟨hirr⟩
  let L := AdjoinRoot (Polynomial.artinSchreierPoly 2 (1 : ZMod 2)); let α : L := AdjoinRoot.root _
  have hcyc := artinSchreierPoly_adjoinRoot_cyclicGalois (ZMod 2) 2 hirr
  have : IsSplittingField (ZMod 2) L (Polynomial.artinSchreierPoly 2 (1 : ZMod 2)) := hcyc.1
  have : IsGalois (ZMod 2) L := hcyc.2.1
  have : FiniteDimensional (ZMod 2) L :=
    IsSplittingField.finiteDimensional L (Polynomial.artinSchreierPoly 2 (1 : ZMod 2))
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2
  obtain ⟨hσ, hσα, htr1, h1⟩ := additiveHilbert90_zmod_base 2 hirr
  let e := artinSchreierPolyAdjoinRootGalEquiv (ZMod 2) 2 hirr
  have htrα : Algebra.trace (ZMod 2) L α ≠ 0 := fun h0 ↦ by
    have hsum := trace_eq_sum_automorphisms (K := ZMod 2) α
    rw [h0, map_zero, Fintype.sum_equiv (e.toEquiv.trans Multiplicative.toAdd) _
      (fun j : ZMod 2 ↦ e.symm (Multiplicative.ofAdd j) α) (fun τ ↦ by simp),
      show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide),
      show e.symm (Multiplicative.ofAdd (0 : ZMod 2)) α = α by simp [e, α], hσα] at hsum
    exact zero_ne_one <| calc (0 : L) = (α + α) + 1 := by linear_combination hsum
      _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
  exact ⟨_, hσ, ⟨htr1, h1⟩, ⟨htrα, (additiveHilbert90_cyclicTraceZero _ hσ α).not.mp htrα⟩⟩

/-- Concrete Additive Hilbert 90 witness over `ZMod 3`. -/
private theorem additiveHilbert90_zmod3_witness :
    let hirr : Irreducible (Polynomial.artinSchreierPoly 3 (1 : ZMod 3)) :=
      artinSchreierPoly_zmod3_witness.2.2.1
    let : Fact (Irreducible (Polynomial.artinSchreierPoly 3 (1 : ZMod 3))) := ⟨hirr⟩
    let L := AdjoinRoot (Polynomial.artinSchreierPoly 3 (1 : ZMod 3))
    ∃ σ : Gal(L / ZMod 3), Subgroup.zpowers σ = ⊤ ∧
      Algebra.trace (ZMod 3) L (1 : L) = 0 ∧ ∃ γ : L, (1 : L) = σ γ - γ := by
  have hirr := artinSchreierPoly_zmod3_witness.2.2.1
  let : Fact (Irreducible (Polynomial.artinSchreierPoly 3 (1 : ZMod 3))) := ⟨hirr⟩
  obtain ⟨hσ, _, htr1, h1⟩ := additiveHilbert90_zmod_base 3 hirr; exact ⟨_, hσ, htr1, h1⟩

private theorem nontrivial_pairing_witness_zmod (p : ℕ) [Fact p.Prime]
    (h1 : (1 : ZMod p) ∉ (ExpChar.artinSchreierHom (ZMod p) p).range) :
    let W : Submodule (ZMod p) (ArtinSchreierCoker (ZMod p) p) :=
      Submodule.span (ZMod p) {artinSchreierCokerMk (ZMod p) p 1}
    let L := elemAbelianPField (ZMod p) (AlgebraicClosure (ZMod p)) p W
    ∃ (σ : Gal(L / ZMod p)) (w : W),
      artinSchreierPairing (ZMod p) L p W
        (elemAbelianPField_hasRootsIn (ZMod p) (AlgebraicClosure (ZMod p)) p W) σ w ≠ 0 ∧
      Module.finrank (ZMod p) L = p := by
  let c := artinSchreierCokerMk (ZMod p) p 1
  have hc : c ≠ 0 := fun h0 ↦ let ⟨x, hx⟩ := (artinSchreierCokerMk_eq_zero_iff (ZMod p) p 1).mp h0
    h1 ⟨x, by rw [ExpChar.artinSchreierHom_apply]; exact hx⟩
  let W : Submodule (ZMod p) (ArtinSchreierCoker (ZMod p) p) := Submodule.span (ZMod p) {c}
  have : FiniteDimensional (ZMod p) W :=
    Module.Finite.of_fg (Submodule.fg_span (Set.finite_singleton c))
  have hpair := artinSchreier_abelianP_galoisPairing (ZMod p) (AlgebraicClosure (ZMod p)) p W
  let w : W := ⟨c, Submodule.subset_span (Set.mem_singleton c)⟩
  have hne : ¬ ∀ σ, artinSchreierPairing (ZMod p) _ p W
      (elemAbelianPField_hasRootsIn (ZMod p) (AlgebraicClosure (ZMod p)) p W) σ w = 0 :=
    fun hall ↦ hc (congrArg Subtype.val (hpair.2.2.2.2.1 w hall))
  push Not at hne; obtain ⟨σ, hσ⟩ := hne
  exact ⟨σ, w, hσ, by simpa [W, c, finrank_span_singleton hc] using hpair.2.2.2.2.2.2⟩

/-- Nontrivial Artin–Schreier pairing witness over `ZMod 2`. -/
private theorem artinSchreierPairing_zmod2_nontrivial_witness :
    let W : Submodule (ZMod 2) (ArtinSchreierCoker (ZMod 2) 2) :=
      Submodule.span (ZMod 2) {artinSchreierCokerMk (ZMod 2) 2 1}
    let L := elemAbelianPField (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 W
    ∃ (σ : Gal(L / ZMod 2)) (w : W),
      artinSchreierPairing (ZMod 2) L 2 W
        (elemAbelianPField_hasRootsIn (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 W) σ w ≠ 0 ∧
      Module.finrank (ZMod 2) L = 2 :=
  nontrivial_pairing_witness_zmod 2
    ((artinSchreierPoly_irred_iff (ZMod 2) 2 1).mp artinSchreierPoly_zmod2_witness.2.2.1)

/-- Nontrivial Artin–Schreier pairing witness over `ZMod 3`. -/
private theorem artinSchreierPairing_zmod3_nontrivial_witness :
    let W : Submodule (ZMod 3) (ArtinSchreierCoker (ZMod 3) 3) :=
      Submodule.span (ZMod 3) {artinSchreierCokerMk (ZMod 3) 3 1}
    let L := elemAbelianPField (ZMod 3) (AlgebraicClosure (ZMod 3)) 3 W
    ∃ (σ : Gal(L / ZMod 3)) (w : W),
      artinSchreierPairing (ZMod 3) L 3 W
        (elemAbelianPField_hasRootsIn (ZMod 3) (AlgebraicClosure (ZMod 3)) 3 W) σ w ≠ 0 ∧
      Module.finrank (ZMod 3) L = 3 :=
  nontrivial_pairing_witness_zmod 3
    ((artinSchreierPoly_irred_iff (ZMod 3) 3 1).mp artinSchreierPoly_zmod3_witness.2.2.1)

/-- Positive and negative witnesses for `IsElemAbelianPExt`: `⊥` and a degree-`2` extension
over `ZMod 2` are elementary abelian `2`-extensions, whereas the degree-`4` field `𝔽₁₆ / 𝔽₂`
is not. -/
private theorem elemAbelianP_not_galoisField_two_four_witness :
    IsElemAbelianPExt (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 ⊥ ∧
      (∃ E : IntermediateField (ZMod 2) (AlgebraicClosure (ZMod 2)),
        IsElemAbelianPExt (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 E ∧
          Module.finrank (ZMod 2) E = 2) ∧
      ∃ (F : Type) (_ : Field F) (_ : Algebra (ZMod 2) F),
        FiniteDimensional (ZMod 2) F ∧ IsGalois (ZMod 2) F ∧
          Module.finrank (ZMod 2) F = 4 ∧ Nat.card F = 16 ∧
          ¬ IsElemAbelianPExt (ZMod 2) F 2 ⊤ := by
  refine ⟨elemAbelianPField_bot (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 ▸
      isElemAbelianPExt_elemAbelianPField (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 ⊥, ?_, ?_⟩
  · let W : Submodule (ZMod 2) (ArtinSchreierCoker (ZMod 2) 2) :=
      Submodule.span (ZMod 2) {artinSchreierCokerMk (ZMod 2) 2 1}
    have : FiniteDimensional (ZMod 2) W :=
      Module.Finite.of_fg (Submodule.fg_span (Set.finite_singleton _))
    exact ⟨elemAbelianPField (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 W,
      isElemAbelianPExt_elemAbelianPField (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 W,
      artinSchreierPairing_zmod2_nontrivial_witness.choose_spec.choose_spec.2⟩
  · let F := GaloisField 2 4
    have hfd : FiniteDimensional (ZMod 2) F := inferInstance
    have hgal : IsGalois (ZMod 2) F := inferInstance
    have hcard : Nat.card F = 16 := by simpa using GaloisField.card (p := 2) (n := 4) (by norm_num)
    have hfin : Module.finrank (ZMod 2) F = 4 := by
      have hpow : Nat.card F = 2 ^ Module.finrank (ZMod 2) F := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
      rw [hcard, show (16 : ℕ) = 2 ^ 4 by norm_num] at hpow
      exact Nat.pow_right_injective (by decide : 1 < 2) hpow.symm
    refine ⟨F, inferInstance, inferInstance, hfd, hgal, hfin, hcard, ?_⟩
    rintro ⟨_, _, _, hexp⟩
    let : Fintype F := Fintype.ofFinite F
    let frobHom : F →ₐ[ZMod 2] F := ⟨frobenius F 2, fun c ↦ by
      change (algebraMap (ZMod 2) F c) ^ 2 = _; rw [← map_pow, ZMod.pow_card]⟩
    let eTop : (⊤ : IntermediateField (ZMod 2) F) ≃ₐ[ZMod 2] F := IntermediateField.topEquiv
    let σ : Gal(↥(⊤ : IntermediateField (ZMod 2) F) / ZMod 2) :=
      (eTop.trans (AlgEquiv.ofBijective frobHom
        (Finite.injective_iff_bijective.mp frobHom.toRingHom.injective))).trans eTop.symm
    have hpow4 : ∀ x : F, x ^ 4 = x := fun x ↦ by
      have h1 := congrArg (fun g : Gal(↥(⊤ : IntermediateField (ZMod 2) F) / ZMod 2) ↦
        (g ⟨x, trivial⟩).1) (hexp σ)
      rw [show ((σ ^ 2) ⟨x, trivial⟩).1 = (x ^ 2) ^ 2 by
        simp [sq, σ, eTop, frobHom, frobenius_def]] at h1; simpa [← pow_mul] using h1
    have hq_ne : (X ^ 4 - X : F[X]) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun r : F[X] ↦ r.coeff 4) h0; simp [coeff_X] at hc
    have hcard_le : Fintype.card F ≤ 4 :=
      (Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr fun x _ ↦ by
        rw [mem_roots hq_ne, IsRoot.def]; simp [hpow4 x])).trans <|
        (card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
    have h16 : Fintype.card F = 16 := (Nat.card_eq_fintype_card (α := F)).symm.trans hcard
    omega
end NonVacuityWitnesses
end PaperLib.FieldTheory.ArtinSchreierKummerReal

end
