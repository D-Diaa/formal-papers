module

public import PaperLib.LinearAlgebra.GeneralLinearGroup.GeneralElementary
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Bass's Local-to-Global Freeness Principle for Submodules of Free Modules

For an associative ring $R$, write $R_{\mathbb{Q}} = \mathbb{Q} \otimes_{\mathbb{Z}} R$ and
$R_p = (\mathbb{Z}/p\mathbb{Z}) \otimes_{\mathbb{Z}} R$ for its rationalization and mod-$p$
reduction. Building on H. Bass's local-to-global method for projective modules over integral group
rings of free groups, this module establishes a ring-theoretic local-to-global freeness principle
for $n$-generated submodules $M \subseteq \bigoplus_{\iota} R$ of arbitrary free modules whose
ambient quotient $(\bigoplus_{\iota} R) / M$ is torsion-free as an abelian group:

1. **Torsion-free persistence, rationalization, and mod-$n$ reduction of abelian groups**:
   inheritance of `IsAddTorsionFree` and `HasUniqueDiv` along injective additive homomorphisms,
   finitely supported direct sums, submodules, monoid algebras, and short exact sequences; the
   canonical $\mathbb{Z}$-linear isomorphism
   `TensorProduct.zmodTensorEquivQuotSMul : ZMod n ⊗[ℤ] A ≃ₗ[ℤ] A ⧸ ((n : ℤ) • ⊤)` and pure-tensor
   vanishing criteria; injectivity of $A \to \mathbb{Q} \otimes_{\mathbb{Z}} A$ on torsion-free
   abelian groups; and preservation of $\mathbb{Z}$-linear embeddings under
   $\mathbb{Q} \otimes_{\mathbb{Z}} -$ and under $(\mathbb{Z}/n\mathbb{Z}) \otimes_{\mathbb{Z}} -$
   when the cokernel has no $n$-torsion.
2. **Unique-rank finite freeness, ring-isomorphism invariance, and integral monoid algebras**:
   `Module.IsFreeOfUniqueRank S N` ($\exists!\, m : \mathbb{N},\ N \simeq_S S^m$), equivalence with
   finite freeness under `InvariantBasisNumber S`, satisfaction over division rings, invariance of
   `TauCeti.generalElementarySubgroup = ⊤` and $n$-generated submodule freeness along ring
   isomorphisms, surjectivity of $R \to (\mathbb{Z}/n\mathbb{Z}) \otimes_{\mathbb{Z}} R$, and
   `MonoidAlgebra.intScalarTensorAlgEquiv : K ⊗[ℤ] MonoidAlgebra ℤ G ≃ₐ[K] MonoidAlgebra K G`.
3. **Bass's local-to-global freeness theorem and integral group ring specialization**:
   if every $n$-generated submodule of a free module over $R_{\mathbb{Q}}$ and each $R_p$ ($p$
   prime) is free of unique rank and $\mathrm{GE}_m(R_p) = \mathrm{GL}_m(R_p)$ for all primes $p$
   and $m < n$, then every $n$-generated $R$-submodule $M \subseteq \bigoplus_{\iota} R$ with both
   $M$ and $(\bigoplus_{\iota} R) / M$ additively torsion-free satisfies $M \simeq_R R^m$ for some
   $m \le n$; specialized to `MonoidAlgebra ℤ G`.
4. **Saturated integral witnesses and the Laurent polynomial counterexample**:
   freeness of $n$-generated saturated submodules of $\bigoplus_{\iota} \mathbb{Z}$, a concrete
   $2$-generated rank-$1$ diagonal submodule in $\mathbb{Z}^{\oplus 2}$ exercising $m < n$, and the
   non-principal, non-free $2$-generated ideal $(2, t - 1)$ in `LaurentPolynomial ℤ`.

## Main declarations

- `IsAddTorsionFree.of_injective_addMonoidHom`, `Finsupp.isAddTorsionFree`,
  `Submodule.isAddTorsionFree`, `MonoidAlgebra.isAddTorsionFree`,
  `Submodule.isAddTorsionFree_of_quotient`: torsion-free abelian group persistence.
- `TensorProduct.zmodTensorEquivQuotSMul`, `TensorProduct.one_tmul_zmod_eq_zero_iff`,
  `TensorProduct.mk_rat_one_injective`, `LinearMap.lTensor_rat_injective`,
  `LinearMap.baseChange_rat_injective`, `LinearMap.lTensor_zmod_injective_of_torsionFree_quotient`,
  `LinearMap.lTensor_zmod_injective`: mod-$n$ reduction and rationalization exactness.
- `Module.IsFreeOfUniqueRank`, `Module.isFreeOfUniqueRank_iff`,
  `LinearEquiv.isFreeOfUniqueRank_iff`, `Module.isFreeOfUniqueRank_iff_exists_fin_linearEquiv`,
  `Module.isFreeOfUniqueRank_of_divisionRing`: unique-rank finite freeness.
- `RingEquiv.generalElementarySubgroup_eq_top_iff`, `Submodule.mapFinsuppRingEquiv`,
  `RingEquiv.forall_isFreeOfUniqueRank_finsupp_iff`,
  `Algebra.TensorProduct.zmod_includeRight_surjective`, `MonoidAlgebra.intScalarTensorAlgEquiv`,
  `MonoidAlgebra.intScalarTensorRingEquiv`: ring-isomorphism transport and monoid algebra base
  change.
- `Submodule.exists_fin_linearEquiv_of_bass_local_global`, `Submodule.free_of_bass_local_global`,
  `MonoidAlgebra.exists_fin_linearEquiv_of_bass_local_global`,
  `MonoidAlgebra.free_of_bass_local_global`: Bass's local-to-global freeness theorem.
- `Int.exists_fin_linearEquiv_of_isAddTorsionFree_quotient`,
  `LaurentPolynomial.idealSpanTwoSubOne_not_isAddTorsionFree_quotient`,
  `LaurentPolynomial.idealSpanTwoSubOne_not_principal`,
  `LaurentPolynomial.not_free_idealSpanTwoSubOne`: saturated $\mathbb{Z}$-witnesses and the
  $(2, t - 1)$ counterexample in $\mathbb{Z}[t, t^{-1}]$.
-/

public section

namespace PaperLib

open scoped TensorProduct Pointwise

/-! ## 1. Torsion-free persistence, rationalization, and mod-`n` reduction of abelian groups -/

section TorsionFreePersistence

/-- Any additive monoid admitting an injective additive homomorphism into a torsion-free additive
monoid is itself torsion-free. -/
theorem IsAddTorsionFree.of_injective_addMonoidHom {A B : Type*} [AddMonoid A] [AddMonoid B]
    [IsAddTorsionFree B] (f : A →+ B) (hf : Function.Injective f) : IsAddTorsionFree A where
  eq_of_nsmul_eq_nsmul_of_addCommute _ hk _ _ hab hnsmul :=
    hf (eq_of_nsmul_eq_nsmul_of_addCommute hk (hab.map f)
      (by rw [← map_nsmul, ← map_nsmul, hnsmul]))

/-- Every submodule of a module with unique additive divisibility has unique divisibility. -/
scoped instance Submodule.instHasUniqueDiv {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [HasUniqueDiv M] (N : Submodule R M) : HasUniqueDiv N where
  nsmul_right_injective {k} hk x₁ x₂ h :=
    Subtype.ext (nsmul_right_injective hk (show k • x₁.1 = k • x₂.1 from congr_arg Subtype.val h))

/-- Every monoid algebra over a semiring with unique additive divisibility has unique additive
divisibility. -/
scoped instance MonoidAlgebra.instHasUniqueDiv {R G : Type*} [Semiring R] [HasUniqueDiv R] :
    HasUniqueDiv (MonoidAlgebra R G) where
  nsmul_right_injective {k} hk x₁ x₂ h := MonoidAlgebra.coeffAddEquiv.injective <|
    nsmul_right_injective hk
      (by dsimp only; rw [← map_nsmul, ← map_nsmul]; exact congr_arg MonoidAlgebra.coeffAddEquiv h)

/-- Every additive monoid algebra over a semiring with unique additive divisibility has unique
additive divisibility. -/
scoped instance AddMonoidAlgebra.instHasUniqueDiv {R G : Type*} [Semiring R] [HasUniqueDiv R] :
    HasUniqueDiv (AddMonoidAlgebra R G) where
  nsmul_right_injective {k} hk x₁ x₂ h := AddMonoidAlgebra.coeffAddEquiv.injective <|
    nsmul_right_injective hk
      (by
        dsimp only; rw [← map_nsmul, ← map_nsmul]
        exact congr_arg AddMonoidAlgebra.coeffAddEquiv h)

/-- Finitely supported direct sums over a torsion-free additive commutative monoid are
torsion-free. -/
theorem Finsupp.isAddTorsionFree {α M : Type*} [AddCommMonoid M] [IsAddTorsionFree M] :
    IsAddTorsionFree (α →₀ M) := by
  have : HasUniqueDiv M := IsAddTorsionFree.hasUniqueDiv; infer_instance

/-- Every submodule of a torsion-free module is torsion-free as an additive monoid. -/
theorem Submodule.isAddTorsionFree {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [IsAddTorsionFree M] (N : Submodule R M) : IsAddTorsionFree N :=
  IsAddTorsionFree.of_injective_addMonoidHom N.subtype.toAddMonoidHom Subtype.val_injective

/-- Every monoid algebra over an additively torsion-free semiring is additively torsion-free. -/
theorem MonoidAlgebra.isAddTorsionFree {R G : Type*} [Semiring R] [IsAddTorsionFree R] :
    IsAddTorsionFree (MonoidAlgebra R G) := by
  have : HasUniqueDiv R := IsAddTorsionFree.hasUniqueDiv; infer_instance

/-- If both a submodule $N \le M$ and the quotient $M / N$ are torsion-free as abelian groups, then
$M$ is torsion-free as an abelian group. -/
theorem Submodule.isAddTorsionFree_of_quotient {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (N : Submodule R M) [IsAddTorsionFree N] [IsAddTorsionFree (M ⧸ N)] :
    IsAddTorsionFree M where
  eq_of_nsmul_eq_nsmul_of_addCommute k hk x₁ x₂ _ hnsmul := by
    have hdiff : k • (x₁ - x₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact hnsmul
    have hquot : k • (Submodule.Quotient.mk (x₁ - x₂) : M ⧸ N) = 0 := by
      rw [← Submodule.Quotient.mk_smul, hdiff, Submodule.Quotient.mk_zero]
    have hmem : x₁ - x₂ ∈ N := (Submodule.Quotient.mk_eq_zero N).mp <|
      IsAddTorsionFree.hasUniqueDiv.nsmul_right_injective hk (hquot.trans (smul_zero k).symm)
    have hzero : (⟨x₁ - x₂, hmem⟩ : N) = 0 :=
      IsAddTorsionFree.hasUniqueDiv.nsmul_right_injective hk
        (Subtype.ext (hdiff.trans (smul_zero k).symm))
    exact sub_eq_zero.mp (congr_arg Subtype.val hzero)

end TorsionFreePersistence

namespace TensorProduct

section ZModReduction

variable (n : ℕ) (A : Type*) [AddCommGroup A]

/-- Canonical $\mathbb{Z}$-linear isomorphism $(\mathbb{Z}/n\mathbb{Z}) \otimes_{\mathbb{Z}} A
\simeq_{\mathbb{Z}} A / nA$ identifying mod-$n$ tensor reduction with `QuotSMulTop (n : ℤ) A`. -/
noncomputable def zmodTensorEquivQuotSMul :
    ZMod n ⊗[ℤ] A ≃ₗ[ℤ] QuotSMulTop (n : ℤ) A :=
  TensorProduct.congr (Int.quotientSpanNatEquivZMod n).symm.toIntLinearEquiv (.refl ℤ A) ≪≫ₗ
    (QuotSMulTop.equivQuotTensor (n : ℤ) A).symm

/-- Unfolding definition of `TensorProduct.zmodTensorEquivQuotSMul`. -/
theorem zmodTensorEquivQuotSMul_def :
    zmodTensorEquivQuotSMul n A =
      TensorProduct.congr (Int.quotientSpanNatEquivZMod n).symm.toIntLinearEquiv (.refl ℤ A) ≪≫ₗ
        (QuotSMulTop.equivQuotTensor (n : ℤ) A).symm := by
  rfl

variable {n A}

@[simp, grind =]
theorem zmodTensorEquivQuotSMul_symm_mk (a : A) :
    (zmodTensorEquivQuotSMul n A).symm (Submodule.Quotient.mk a) = (1 : ZMod n) ⊗ₜ[ℤ] a := by
  change (Int.quotientSpanNatEquivZMod n 1) ⊗ₜ[ℤ] a = (1 : ZMod n) ⊗ₜ[ℤ] a
  rw [map_one]

@[simp, grind =]
theorem zmodTensorEquivQuotSMul_one_tmul (a : A) :
    zmodTensorEquivQuotSMul n A ((1 : ZMod n) ⊗ₜ[ℤ] a) = Submodule.Quotient.mk a := by
  rw [← zmodTensorEquivQuotSMul_symm_mk a, LinearEquiv.apply_symm_apply]

theorem zmodTensorEquivQuotSMul_intCast_tmul (z : ℤ) (a : A) :
    zmodTensorEquivQuotSMul n A ((z : ZMod n) ⊗ₜ[ℤ] a) = Submodule.Quotient.mk (z • a) := by
  have hz : (z : ZMod n) ⊗ₜ[ℤ] a = (1 : ZMod n) ⊗ₜ[ℤ] (z • a) := by
    rw [← zsmul_one, TensorProduct.smul_tmul]
  rw [hz, zmodTensorEquivQuotSMul_one_tmul]

/-- Naturality of `zmodTensorEquivQuotSMul` with respect to $\mathbb{Z}$-linear maps. -/
theorem zmodTensorEquivQuotSMul_naturality {B : Type*} [AddCommGroup B] (f : A →ₗ[ℤ] B)
    (t : ZMod n ⊗[ℤ] A) :
    zmodTensorEquivQuotSMul n B (f.lTensor (ZMod n) t) =
      QuotSMulTop.map (n : ℤ) f (zmodTensorEquivQuotSMul n A t) := by
  induction t using TensorProduct.inductionOn with
  | tmul z a =>
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    rw [LinearMap.lTensor_tmul, zmodTensorEquivQuotSMul_intCast_tmul,
      zmodTensorEquivQuotSMul_intCast_tmul, QuotSMulTop.map_apply_mk, map_zsmul]
  | add x y hx hy => simp [map_add, hx, hy]

/-- In `ZMod n ⊗[ℤ] A`, the pure tensor `1 ⊗ₜ a` vanishes iff `a ∈ (n : ℤ) • ⊤`. -/
@[simp]
theorem one_tmul_zmod_eq_zero_iff (a : A) :
    (1 : ZMod n) ⊗ₜ[ℤ] a = 0 ↔ a ∈ (n : ℤ) • (⊤ : Submodule ℤ A) := by
  rw [← (zmodTensorEquivQuotSMul n A).map_eq_zero_iff, zmodTensorEquivQuotSMul_one_tmul,
    Submodule.Quotient.mk_eq_zero]

/-- In `ZMod n ⊗[ℤ] A`, the pure tensor `1 ⊗ₜ a` vanishes iff `a` is an `n`-multiple in `A`. -/
theorem one_tmul_zmod_eq_zero_iff_exists_nsmul (a : A) :
    (1 : ZMod n) ⊗ₜ[ℤ] a = 0 ↔ ∃ a₀ : A, n • a₀ = a := by
  rw [one_tmul_zmod_eq_zero_iff, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨a₀, _, ha₀⟩ ↦ ⟨a₀, by simpa [natCast_zsmul] using ha₀⟩,
    fun ⟨a₀, ha₀⟩ ↦ ⟨a₀, trivial, by rw [natCast_zsmul, ha₀]⟩⟩

end ZModReduction

section Rationalization

/-- For any torsion-free abelian group $A$, the canonical rationalization map
$a \mapsto 1 \otimes a : A \to \mathbb{Q} \otimes_{\mathbb{Z}} A$ is injective. -/
theorem mk_rat_one_injective (A : Type*) [AddCommGroup A] [IsAddTorsionFree A] :
    Function.Injective (TensorProduct.mk ℤ ℚ A 1) := by
  intro a₁ a₂ h
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ A 1)).mp h
  have hc0 : (c : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
  have hsub : (c : ℤ) • (a₁ - a₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact hc
  exact sub_eq_zero.mp ((IsAddTorsionFree.zsmul_eq_zero_iff_right hc0).mp hsub)

end Rationalization

end TensorProduct

namespace LinearMap

/-- Rationalization $\mathbb{Q} \otimes_{\mathbb{Z}} -$ preserves injectivity of $\mathbb{Z}$-linear
maps between abelian groups. -/
theorem lTensor_rat_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] {f : A →ₗ[ℤ] B}
    (hf : Function.Injective f) : Function.Injective (f.lTensor ℚ) := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

/-- Scalar extension to $\mathbb{Q}$ preserves injectivity of $\mathbb{Z}$-linear maps between
abelian groups. -/
theorem baseChange_rat_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] {f : A →ₗ[ℤ] B}
    (hf : Function.Injective f) : Function.Injective (f.baseChange ℚ) :=
  lTensor_rat_injective hf

/-- If $f : A \to B$ is an injective $\mathbb{Z}$-linear map and the quotient $B / \mathrm{im}(f)$
has no $n$-torsion, then $\mathrm{id}_{\mathbb{Z}/n\mathbb{Z}} \otimes f$ is injective. -/
theorem lTensor_zmod_injective_of_torsionFree_quotient {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (n : ℕ) {f : A →ₗ[ℤ] B} (hf : Function.Injective f)
    (hquot : ∀ q : B ⧸ LinearMap.range f, n • q = 0 → q = 0) :
    Function.Injective (f.lTensor (ZMod n)) := by
  rw [_root_.injective_iff_map_eq_zero]; intro t ht
  have hnat := TensorProduct.zmodTensorEquivQuotSMul_naturality f t
  rw [ht, map_zero] at hnat
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (TensorProduct.zmodTensorEquivQuotSMul n A t)
  rw [← ha, QuotSMulTop.map_apply_mk] at hnat
  have hfa : f a ∈ (n : ℤ) • (⊤ : Submodule ℤ B) :=
    (Submodule.Quotient.mk_eq_zero _).mp hnat.symm
  rw [Submodule.mem_smul_pointwise_iff_exists] at hfa
  obtain ⟨b, -, hb⟩ := hfa
  rw [natCast_zsmul] at hb
  have hbq : n • (Submodule.Quotient.mk b : B ⧸ LinearMap.range f) = 0 := by
    rw [← Submodule.Quotient.mk_smul, hb]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
  obtain ⟨a₀, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp (hquot _ hbq)
  have ha₀ : n • a₀ = a := hf (by rw [map_nsmul f, hb])
  have ha_mem : a ∈ (n : ℤ) • (⊤ : Submodule ℤ A) := by
    rw [Submodule.mem_smul_pointwise_iff_exists]; exact ⟨a₀, trivial, by rw [natCast_zsmul, ha₀]⟩
  apply (TensorProduct.zmodTensorEquivQuotSMul n A).injective
  rw [map_zero, ← ha]; exact (Submodule.Quotient.mk_eq_zero _).mpr ha_mem

/-- If $f : A \to B$ is an injective $\mathbb{Z}$-linear map, $n \ne 0$, and $B / \mathrm{im}(f)$
is a torsion-free abelian group, then $\mathrm{id}_{\mathbb{Z}/n\mathbb{Z}} \otimes f$ is
injective. -/
theorem lTensor_zmod_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] {n : ℕ}
    (hn : n ≠ 0) {f : A →ₗ[ℤ] B} (hf : Function.Injective f)
    [IsAddTorsionFree (B ⧸ LinearMap.range f)] :
    Function.Injective (f.lTensor (ZMod n)) :=
  lTensor_zmod_injective_of_torsionFree_quotient n hf fun q hq ↦
    IsAddTorsionFree.hasUniqueDiv.nsmul_right_injective hn
      (show n • q = n • (0 : B ⧸ LinearMap.range f) by rw [hq, smul_zero])

/-- Scalar-extension form of `LinearMap.lTensor_zmod_injective`. -/
theorem baseChange_zmod_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] {n : ℕ}
    (hn : n ≠ 0) {f : A →ₗ[ℤ] B} (hf : Function.Injective f)
    [IsAddTorsionFree (B ⧸ LinearMap.range f)] :
    Function.Injective (f.baseChange (ZMod n)) :=
  lTensor_zmod_injective hn hf

end LinearMap

/-! ## 2. Unique-rank finite freeness, ring-isomorphism transport, and integral monoid algebras -/

namespace Module

/-- A left $S$-module $N$ is **free of unique finite rank** if there exists a unique
$m : \mathbb{N}$ such that $N$ is $S$-linearly isomorphic to `Fin m → S`. -/
def IsFreeOfUniqueRank (S : Type*) [Semiring S] (N : Type*) [AddCommMonoid N] [Module S N] :
    Prop :=
  ∃! m : ℕ, Nonempty (N ≃ₗ[S] (Fin m → S))

/-- Unfolding definition of `Module.IsFreeOfUniqueRank`. -/
theorem isFreeOfUniqueRank_def (S : Type*) [Semiring S] (N : Type*) [AddCommMonoid N]
    [Module S N] :
    IsFreeOfUniqueRank S N = (∃! m : ℕ, Nonempty (N ≃ₗ[S] (Fin m → S))) := by
  rfl

@[grind =]
theorem isFreeOfUniqueRank_iff {S N : Type*} [Semiring S] [AddCommMonoid N] [Module S N] :
    IsFreeOfUniqueRank S N ↔
      ∃ m : ℕ, Nonempty (N ≃ₗ[S] (Fin m → S)) ∧
        ∀ k : ℕ, Nonempty (N ≃ₗ[S] (Fin k → S)) → k = m :=
  Iff.rfl

/-- Every module that is free of unique finite rank admits a finite coordinate isomorphism. -/
theorem IsFreeOfUniqueRank.exists_linearEquiv {S N : Type*} [Semiring S] [AddCommMonoid N]
    [Module S N] (h : IsFreeOfUniqueRank S N) :
    ∃ m : ℕ, Nonempty (N ≃ₗ[S] (Fin m → S)) :=
  h.exists

/-- Uniqueness of finite rank for a module satisfying `Module.IsFreeOfUniqueRank`. -/
theorem IsFreeOfUniqueRank.eq_of_linearEquiv {S N : Type*} [Semiring S] [AddCommMonoid N]
    [Module S N] (h : IsFreeOfUniqueRank S N) {m₁ m₂ : ℕ}
    (e₁ : N ≃ₗ[S] (Fin m₁ → S)) (e₂ : N ≃ₗ[S] (Fin m₂ → S)) : m₁ = m₂ :=
  h.unique ⟨e₁⟩ ⟨e₂⟩

/-- Every module that is free of unique finite rank is a free module. -/
theorem IsFreeOfUniqueRank.free {S N : Type*} [Semiring S] [AddCommMonoid N] [Module S N]
    (h : IsFreeOfUniqueRank S N) : Module.Free S N := by
  obtain ⟨_, ⟨e⟩⟩ := h.exists
  exact Module.Free.of_equiv e.symm

/-- Over a semiring with invariant basis number, `IsFreeOfUniqueRank S N` holds iff $N$ is
isomorphic to `Fin m → S` for some $m : \mathbb{N}$. -/
theorem isFreeOfUniqueRank_iff_exists_fin_linearEquiv {S N : Type*} [Semiring S]
    [InvariantBasisNumber S] [AddCommMonoid N] [Module S N] :
    IsFreeOfUniqueRank S N ↔ ∃ m : ℕ, Nonempty (N ≃ₗ[S] (Fin m → S)) :=
  ⟨IsFreeOfUniqueRank.exists_linearEquiv,
    fun ⟨m, ⟨e⟩⟩ ↦ ⟨m, ⟨e⟩, fun _ ⟨ek⟩ ↦ eq_of_fin_equiv S (ek.symm.trans e)⟩⟩

/-- Over any division ring $D$, every $n$-generated submodule $N \le \bigoplus_{\alpha} D$ is free
of unique finite rank over $D$. -/
theorem isFreeOfUniqueRank_of_divisionRing {D α : Type*} [DivisionRing D] {n : ℕ}
    (N : Submodule D (α →₀ D)) (hgen : ∃ g : Fin n → N, Submodule.span D (Set.range g) = ⊤) :
    IsFreeOfUniqueRank D N := by
  classical
  obtain ⟨g, hg⟩ := hgen
  have : Module.Finite D N := ⟨⟨Finset.univ.image g, by simpa using hg⟩⟩
  rw [isFreeOfUniqueRank_iff_exists_fin_linearEquiv]
  exact ⟨Module.finrank D N, ⟨(Module.finBasis D N).equivFun⟩⟩

end Module

/-- Linear equivalences preserve `Module.IsFreeOfUniqueRank`. -/
theorem LinearEquiv.isFreeOfUniqueRank_iff {S M N : Type*} [Semiring S] [AddCommMonoid M]
    [AddCommMonoid N] [Module S M] [Module S N] (e : M ≃ₗ[S] N) :
    Module.IsFreeOfUniqueRank S M ↔ Module.IsFreeOfUniqueRank S N :=
  existsUnique_congr fun _ ↦ ⟨fun ⟨em⟩ ↦ ⟨e.symm.trans em⟩, fun ⟨en⟩ ↦ ⟨e.trans en⟩⟩

section RingEquivTransport

private lemma generalElementarySubgroup_eq_top_of_ringEquiv {κ A B : Type*} [DecidableEq κ]
    [Fintype κ] [Ring A] [Ring B] (φ : A ≃+* B)
    (hB : TauCeti.generalElementarySubgroup κ B = ⊤) :
    TauCeti.generalElementarySubgroup κ A = ⊤ := by
  refine top_unique fun g _ ↦ ?_
  let gB : Matrix.GeneralLinearGroup κ B := Units.map ↑(φ.toRingHom.mapMatrix (m := κ)) g
  have hgB : gB ∈ TauCeti.generalElementarySubgroup κ B := hB ▸ Subgroup.mem_top gB
  have himg := TauCeti.map_generalElementarySubgroup_le (n := κ) φ.symm.toRingHom ⟨gB, hgB, rfl⟩
  have hback : Units.map ↑(φ.symm.toRingHom.mapMatrix (m := κ)) gB = g := by ext i j; simp [gB]
  rwa [hback] at himg

/-- Ring isomorphisms preserve equality of the general elementary subgroup with $\mathrm{GL}_n$. -/
theorem RingEquiv.generalElementarySubgroup_eq_top_iff {κ S T : Type*} [DecidableEq κ] [Fintype κ]
    [Ring S] [Ring T] (σ : S ≃+* T) :
    TauCeti.generalElementarySubgroup κ S = ⊤ ↔
      TauCeti.generalElementarySubgroup κ T = ⊤ :=
  ⟨generalElementarySubgroup_eq_top_of_ringEquiv σ.symm,
    generalElementarySubgroup_eq_top_of_ringEquiv σ⟩

/-- Pushforward of an $S$-submodule of $\alpha \to_0 S$ along a ring isomorphism
$\sigma : S \simeq_{+\ast} T$. -/
def Submodule.mapFinsuppRingEquiv {α S T : Type*} [Semiring S] [Semiring T] (σ : S ≃+* T)
    (N : Submodule S (α →₀ S)) : Submodule T (α →₀ T) where
  carrier := {v | Finsupp.mapRange.addMonoidHom σ.symm.toAddMonoidHom v ∈ N}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change Finsupp.mapRange.addMonoidHom σ.symm.toAddMonoidHom (x + y) ∈ N
    rw [map_add]; exact N.add_mem hx hy
  smul_mem' t x hx := by
    change Finsupp.mapRange.addMonoidHom σ.symm.toAddMonoidHom (t • x) ∈ N
    have hsmul : Finsupp.mapRange.addMonoidHom σ.symm.toAddMonoidHom (t • x) =
        σ.symm t • Finsupp.mapRange.addMonoidHom σ.symm.toAddMonoidHom x := by ext i; simp
    rw [hsmul]; exact N.smul_mem (σ.symm t) hx

@[simp, grind =]
theorem Submodule.mem_mapFinsuppRingEquiv_iff {α S T : Type*} [Semiring S] [Semiring T]
    (σ : S ≃+* T) {N : Submodule S (α →₀ S)} {v : α →₀ T} :
    v ∈ Submodule.mapFinsuppRingEquiv σ N ↔
      Finsupp.mapRange.addMonoidHom σ.symm.toAddMonoidHom v ∈ N :=
  Iff.rfl

private lemma mapRange_symm_mapRange_apply {α A B : Type*} [Semiring A] [Semiring B]
    (φ : A ≃+* B) (v : α →₀ A) :
    Finsupp.mapRange.addMonoidHom φ.symm.toAddMonoidHom
      (Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom v) = v := by
  ext i; simp

private lemma nonempty_fin_linearEquiv_mapFinsuppRingEquiv {α A B : Type*} [Semiring A]
    [Semiring B] (φ : A ≃+* B) (P : Submodule A (α →₀ A)) (m : ℕ)
    (h : Nonempty (P ≃ₗ[A] (Fin m → A))) :
    Nonempty (Submodule.mapFinsuppRingEquiv φ P ≃ₗ[B] (Fin m → B)) := by
  rcases h with ⟨e⟩
  let pull : Submodule.mapFinsuppRingEquiv φ P → P := fun x ↦
    ⟨Finsupp.mapRange.addMonoidHom φ.symm.toAddMonoidHom x.1, x.2⟩
  let push : P → Submodule.mapFinsuppRingEquiv φ P := fun y ↦
    ⟨Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom y.1, by
      rw [Submodule.mem_mapFinsuppRingEquiv_iff, mapRange_symm_mapRange_apply]; exact y.2⟩
  have hpull_push : ∀ y : P, pull (push y) = y := fun y ↦
    Subtype.ext (mapRange_symm_mapRange_apply φ y.1)
  have hpush_pull : ∀ x : Submodule.mapFinsuppRingEquiv φ P, push (pull x) = x := fun x ↦
    Subtype.ext (mapRange_symm_mapRange_apply φ.symm x.1)
  refine ⟨{
    toFun := fun x i ↦ φ (e (pull x) i)
    map_add' := fun x y ↦ by
      ext i
      have hxy : pull (x + y) = pull x + pull y := Subtype.ext (map_add _ x.1 y.1)
      rw [hxy, map_add, Pi.add_apply, map_add, Pi.add_apply]
    map_smul' := fun b x ↦ by
      ext i
      have hbx : pull (b • x) = φ.symm b • pull x := by ext j; simp [pull]
      rw [hbx, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply,
        RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    invFun := fun c ↦ push (e.symm (φ.symm ∘ c))
    left_inv := fun x ↦ by
      dsimp only
      have hcomp : (φ.symm ∘ fun i ↦ φ (e (pull x) i)) = e (pull x) := by ext i; simp
      rw [hcomp, e.symm_apply_apply, hpush_pull]
    right_inv := fun c ↦ by
      ext i; dsimp only; rw [hpull_push, e.apply_symm_apply]; simp }⟩

private lemma forall_isFreeOfUniqueRank_finsupp_of_ringEquiv {α A B : Type*} [Semiring A]
    [Semiring B] (φ : A ≃+* B) (n : ℕ)
    (hB : ∀ N : Submodule B (α →₀ B),
      (∃ g : Fin n → N, Submodule.span B (Set.range g) = ⊤) → Module.IsFreeOfUniqueRank B N)
    (N : Submodule A (α →₀ A))
    (hgen : ∃ g : Fin n → N, Submodule.span A (Set.range g) = ⊤) :
    Module.IsFreeOfUniqueRank A N := by
  rcases hgen with ⟨g, hg⟩
  let N' := Submodule.mapFinsuppRingEquiv φ N
  let push : N → N' := fun y ↦
    ⟨Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom y.1, by
      rw [Submodule.mem_mapFinsuppRingEquiv_iff, mapRange_symm_mapRange_apply]; exact y.2⟩
  let g' : Fin n → N' := fun j ↦ push (g j)
  have hpush_mem : ∀ y ∈ Submodule.span A (Set.range g),
      push y ∈ Submodule.span B (Set.range g') := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hz => rcases hz with ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
    | zero => convert Submodule.zero_mem (Submodule.span B (Set.range g')); ext i; simp [push]
    | add _ _ _ _ ihu ihv => convert Submodule.add_mem _ ihu ihv using 1; ext i; simp [push]
    | smul a _ _ ihu => convert Submodule.smul_mem _ (φ a) ihu using 1; ext i; simp [push]
  have hg' : Submodule.span B (Set.range g') = ⊤ := by
    rw [eq_top_iff]; intro x _
    let xA : N := ⟨Finsupp.mapRange.addMonoidHom φ.symm.toAddMonoidHom x.1, x.2⟩
    have hxEq : push xA = x := Subtype.ext (mapRange_symm_mapRange_apply φ.symm x.1)
    rw [← hxEq]; exact hpush_mem xA (by rw [hg]; trivial)
  have hEq : Submodule.mapFinsuppRingEquiv φ.symm N' = N := by
    ext v
    rw [Submodule.mem_mapFinsuppRingEquiv_iff, Submodule.mem_mapFinsuppRingEquiv_iff]
    change Finsupp.mapRange.addMonoidHom φ.symm.toAddMonoidHom
      (Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom v) ∈ N ↔ v ∈ N
    rw [mapRange_symm_mapRange_apply]
  refine (existsUnique_congr fun m ↦ ⟨nonempty_fin_linearEquiv_mapFinsuppRingEquiv φ N m,
    fun h ↦ ?_⟩).mpr (hB N' ⟨g', hg'⟩)
  have hback := nonempty_fin_linearEquiv_mapFinsuppRingEquiv φ.symm N' m h
  rwa [hEq] at hback

/-- Ring isomorphisms preserve the property that every $n$-generated submodule of a free module
$\alpha \to_0 S$ is free of unique finite rank. -/
theorem RingEquiv.forall_isFreeOfUniqueRank_finsupp_iff {α S T : Type*} [Semiring S] [Semiring T]
    (σ : S ≃+* T) (n : ℕ) :
    (∀ N : Submodule S (α →₀ S),
        (∃ g : Fin n → N, Submodule.span S (Set.range g) = ⊤) → Module.IsFreeOfUniqueRank S N) ↔
      (∀ N : Submodule T (α →₀ T),
        (∃ g : Fin n → N, Submodule.span T (Set.range g) = ⊤) → Module.IsFreeOfUniqueRank T N) :=
  ⟨forall_isFreeOfUniqueRank_finsupp_of_ringEquiv σ.symm n,
    forall_isFreeOfUniqueRank_finsupp_of_ringEquiv σ n⟩

end RingEquivTransport

section MonoidAlgebraScalarExtension

/-- For every $n : \mathbb{N}$ and every ring $R$, the canonical ring homomorphism
$R \to (\mathbb{Z}/n\mathbb{Z}) \otimes_{\mathbb{Z}} R$ sending $r \mapsto 1 \otimes r$ is
surjective. -/
theorem Algebra.TensorProduct.zmod_includeRight_surjective (n : ℕ) (R : Type*) [Ring R] :
    Function.Surjective (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] ZMod n ⊗[ℤ] R) :=
  Algebra.TensorProduct.includeRight_surjective R ZMod.intCast_surjective

namespace MonoidAlgebra

/-- Canonical $K$-algebra isomorphism $K \otimes_{\mathbb{Z}} \mathbb{Z}[G] \simeq_K K[G]$ for any
commutative ring $K$ and arbitrary (not necessarily commutative) monoid $G$. -/
noncomputable def intScalarTensorAlgEquiv (K : Type*) [CommRing K] (G : Type*) [Monoid G] :
    K ⊗[ℤ] MonoidAlgebra ℤ G ≃ₐ[K] MonoidAlgebra K G :=
  AlgEquiv.ofAlgHom
    ((MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ K)).liftEquiv
      ℤ K (MonoidAlgebra ℤ G) (MonoidAlgebra K G))
    (MonoidAlgebra.lift K (K ⊗[ℤ] MonoidAlgebra ℤ G) G
      (Algebra.TensorProduct.includeRight.toMonoidHom.comp (MonoidAlgebra.of ℤ G)))
    (by apply AlgHom.toLinearMap_injective; ext g; simp [MonoidAlgebra.mapAlgHom_single])
    (by ext : 1; apply AlgHom.toLinearMap_injective; ext g; simp [MonoidAlgebra.mapAlgHom_single])

@[simp, grind =]
theorem intScalarTensorAlgEquiv_tmul_single (K : Type*) [CommRing K] (G : Type*) [Monoid G]
    (k : K) (g : G) (z : ℤ) :
    intScalarTensorAlgEquiv K G (k ⊗ₜ[ℤ] MonoidAlgebra.single g z) =
      MonoidAlgebra.single g (k * (z : K)) := by
  simp [intScalarTensorAlgEquiv, MonoidAlgebra.mapAlgHom_single]

@[simp, grind =]
theorem intScalarTensorAlgEquiv_symm_single (K : Type*) [CommRing K] (G : Type*) [Monoid G]
    (g : G) (k : K) :
    (intScalarTensorAlgEquiv K G).symm (MonoidAlgebra.single g k) =
      k ⊗ₜ[ℤ] MonoidAlgebra.single g 1 := by
  simp [intScalarTensorAlgEquiv, TensorProduct.smul_tmul']

/-- Underlying ring isomorphism $K \otimes_{\mathbb{Z}} \mathbb{Z}[G] \simeq_{+\ast} K[G]$ for any
commutative ring $K$ and arbitrary monoid $G$. -/
noncomputable def intScalarTensorRingEquiv (K : Type*) [CommRing K] (G : Type*) [Monoid G] :
    K ⊗[ℤ] MonoidAlgebra ℤ G ≃+* MonoidAlgebra K G :=
  (intScalarTensorAlgEquiv K G).toRingEquiv

@[simp, grind =]
theorem intScalarTensorRingEquiv_tmul_single (K : Type*) [CommRing K] (G : Type*) [Monoid G]
    (k : K) (g : G) (z : ℤ) :
    intScalarTensorRingEquiv K G (k ⊗ₜ[ℤ] MonoidAlgebra.single g z) =
      MonoidAlgebra.single g (k * (z : K)) :=
  intScalarTensorAlgEquiv_tmul_single K G k g z

@[simp, grind =]
theorem intScalarTensorRingEquiv_symm_single (K : Type*) [CommRing K] (G : Type*) [Monoid G]
    (g : G) (k : K) :
    (intScalarTensorRingEquiv K G).symm (MonoidAlgebra.single g k) =
      k ⊗ₜ[ℤ] MonoidAlgebra.single g 1 :=
  intScalarTensorAlgEquiv_symm_single K G g k

end MonoidAlgebra

end MonoidAlgebraScalarExtension

/-! ## 3. Bass's local-to-global freeness theorem and integral group ring specialization -/

section BassHelpers

private def finComb {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] {m : ℕ}
    (y : Fin m → M) : (Fin m → S) →ₗ[S] M where
  toFun c := ∑ i : Fin m, c i • y i
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, mul_smul]

private lemma finComb_apply {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] {m : ℕ}
    (y : Fin m → M) (c : Fin m → S) : finComb y c = ∑ i : Fin m, c i • y i := rfl

private lemma finComb_single {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] {m : ℕ}
    [DecidableEq (Fin m)] (y : Fin m → M) (i : Fin m) (r : S) :
    finComb y (Pi.single i r) = r • y i := by simp [finComb_apply, Pi.single_apply]

private lemma eq_sum_pi_single {S : Type*} [Semiring S] {m : ℕ} (c : Fin m → S) :
    c = ∑ i : Fin m, c i • Pi.single i (1 : S) := by ext j; simp [Finset.sum_apply, Pi.single_apply]

private lemma map_eq_sum_apply_single {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    {m : ℕ} (L : (Fin m → S) →ₗ[S] M) (c : Fin m → S) :
    L c = ∑ i : Fin m, c i • L (Pi.single i 1) := by
  conv_lhs => rw [eq_sum_pi_single c]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ L.map_smul (c i) (Pi.single i 1)

private lemma range_finComb_eq_span {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    {m : ℕ} (y : Fin m → M) :
    LinearMap.range (finComb y) = Submodule.span S (Set.range y) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨c, rfl⟩; rw [finComb_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [finComb_single]⟩

private lemma mem_span_range_iff_exists_finComb {S M : Type*} [Semiring S] [AddCommMonoid M]
    [Module S M] {m : ℕ} (y : Fin m → M) (x : M) :
    x ∈ Submodule.span S (Set.range y) ↔ ∃ c : Fin m → S, ∑ i : Fin m, c i • y i = x := by
  rw [← range_finComb_eq_span]; rfl

private noncomputable def linearEquivFinOfBasisTuple {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {m : ℕ} (y : Fin m → M)
    (hinj : ∀ c : Fin m → R, ∑ i : Fin m, c i • y i = 0 → c = 0)
    (hspan : ∀ x : M, x ∈ Submodule.span R (Set.range y)) :
    M ≃ₗ[R] (Fin m → R) :=
  (LinearEquiv.ofBijective (finComb y)
    ⟨fun c₁ c₂ h ↦ sub_eq_zero.mp <|
      hinj (c₁ - c₂) (by rw [← finComb_apply, map_sub, sub_eq_zero, h]),
     fun x ↦ (mem_span_range_iff_exists_finComb y x).mp (hspan x)⟩).symm

private lemma span_fin_generated_of_le {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    {m n : ℕ} (hm : m ≤ n) {N : Submodule S M}
    (hgen : ∃ g : Fin m → N, Submodule.span S (Set.range g) = ⊤) :
    ∃ g' : Fin n → N, Submodule.span S (Set.range g') = ⊤ := by
  obtain ⟨g, hg⟩ := hgen
  refine ⟨fun j ↦ if hj : j.1 < m then g ⟨j.1, hj⟩ else 0, ?_⟩
  rw [eq_top_iff, ← hg, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩, by simp [i.2]⟩

private lemma exists_pos_nat_smul_eq_includeRight {ι R : Type*} [Finite ι] [Ring R]
    (x : ι → ℚ ⊗[ℤ] R) :
    ∃ D : ℕ, 0 < D ∧ ∃ r : ι → R,
      ∀ i, D • x i = Algebra.TensorProduct.includeRight (r i) := by
  obtain ⟨b, hb⟩ := IsLocalizedModule.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ R 1) x
  have hb0 : (b : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  refine ⟨(b : ℤ).natAbs, Int.natAbs_pos.mpr hb0, ?_⟩
  choose r hr using hb
  rcases Int.natAbs_eq (b : ℤ) with hpos | hneg
  · exact ⟨r, fun i ↦ by rw [← natCast_zsmul, ← hpos, ← hr i]; rfl⟩
  · refine ⟨fun i ↦ -r i, fun i ↦ ?_⟩
    have hb_neg : ((b : ℤ).natAbs : ℤ) = -(b : ℤ) := by lia
    rw [← natCast_zsmul, hb_neg, neg_smul, ← hr i, map_neg]; rfl

end BassHelpers

section BassLocalGlobal

universe u

private noncomputable def finFunEquivULiftFinsupp (S : Type*) [Semiring S] (m : ℕ) :
    (Fin m → S) ≃ₗ[S] (ULift.{u} (Fin m) →₀ S) :=
  (Finsupp.linearEquivFunOnFinite S S (Fin m)).symm ≪≫ₗ Finsupp.domLCongr Equiv.ulift.symm

private lemma isFreeOfUniqueRank_fin_fun_of_finsupp {S : Type*} [Ring S] {n m : ℕ} (hm : m ≤ n)
    (hS : ∀ (α : Type u) (N : Submodule S (α →₀ S)),
      (∃ g : Fin n → N, Submodule.span S (Set.range g) = ⊤) → Module.IsFreeOfUniqueRank S N) :
    Module.IsFreeOfUniqueRank S (Fin m → S) := by
  let e := finFunEquivULiftFinsupp.{u} S m
  let b : Fin m → (⊤ : Submodule S (ULift.{u} (Fin m) →₀ S)) :=
    fun i ↦ ⟨e (Pi.single i 1), trivial⟩
  have hb : Submodule.span S (Set.range b) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨v, -⟩ -
    rw [mem_span_range_iff_exists_finComb]
    refine ⟨e.symm v, Subtype.ext ?_⟩
    rw [Submodule.coe_sum]
    exact (map_eq_sum_apply_single e.toLinearMap (e.symm v)).symm.trans (e.apply_symm_apply v)
  obtain ⟨b', hb'⟩ := span_fin_generated_of_le hm ⟨b, hb⟩
  exact (LinearEquiv.isFreeOfUniqueRank_iff (e ≪≫ₗ Submodule.topEquiv.symm)).mpr
    (hS _ ⊤ ⟨b', hb'⟩)

private lemma split_fin_surjection_of_free {S P : Type*} [Ring S] [AddCommGroup P] [Module S P]
    {k n r₂ : ℕ} (hk : k ≤ n)
    (hS : ∀ (α : Type u) (N : Submodule S (α →₀ S)),
      (∃ g : Fin n → N, Submodule.span S (Set.range g) = ⊤) → Module.IsFreeOfUniqueRank S N)
    (φ : (Fin k → S) →ₗ[S] P) (hφ : Function.Surjective φ) (eP : P ≃ₗ[S] (Fin r₂ → S)) :
    ∃ r₁ : ℕ, r₁ + r₂ = k ∧ ∃ z : Fin k → (Fin k → S),
      (∃ ez : (Fin k → S) ≃ₗ[S] (Fin k → S), ∀ i, ez (Pi.single i 1) = z i) ∧
      (∀ i : Fin k, i.1 < r₁ → φ (z i) = 0) ∧
      (∀ c : Fin k → S, (∀ i : Fin k, i.1 < r₁ → c i = 0) →
        ∑ i : Fin k, c i • φ (z i) = 0 → c = 0) := by
  choose sec hsec using fun j : Fin r₂ ↦ hφ (eP.symm (Pi.single j 1))
  let σ : P →ₗ[S] (Fin k → S) := (finComb sec).comp eP.toLinearMap
  have hφσ : ∀ p : P, φ (σ p) = p := fun p ↦ by
    have hp_eq : p = ∑ j : Fin r₂, eP p j • eP.symm (Pi.single j 1) := by
      simpa using (eP.symm_apply_apply p).symm.trans
        (map_eq_sum_apply_single eP.symm.toLinearMap (eP p))
    dsimp [σ, finComb]; rw [map_sum]; conv_rhs => rw [hp_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [φ.map_smul, hsec j]
  let πker : (Fin k → S) →ₗ[S] LinearMap.ker φ :=
    { toFun := fun v ↦ ⟨v - σ (φ v), by simp [LinearMap.mem_ker, hφσ]⟩
      map_add' := fun u v ↦ by ext; simp [sub_add_sub_comm]
      map_smul' := fun r v ↦ by ext; simp [smul_sub] }
  let eU := finFunEquivULiftFinsupp.{u} S k
  let Ksub : Submodule S (ULift.{u} (Fin k) →₀ S) := (LinearMap.ker φ).map eU.toLinearMap
  let eKer : LinearMap.ker φ ≃ₗ[S] Ksub := eU.submoduleMap (LinearMap.ker φ)
  have hK_gen_k : ∃ g : Fin k → Ksub, Submodule.span S (Set.range g) = ⊤ := by
    refine ⟨fun i ↦ eKer (πker (Pi.single i 1)), eq_top_iff.mpr fun y _ ↦ ?_⟩
    rw [mem_span_range_iff_exists_finComb]
    have hx : πker (eKer.symm y).1 = eKer.symm y := by ext; simp [πker]
    refine ⟨(eKer.symm y).1, ?_⟩
    exact (map_eq_sum_apply_single (eKer.toLinearMap.comp πker) (eKer.symm y).1).symm.trans
      (by rw [LinearMap.comp_apply, hx, LinearEquiv.coe_coe, eKer.apply_symm_apply])
  obtain ⟨gK, hgK⟩ := span_fin_generated_of_le hk hK_gen_k
  obtain ⟨r₁, ⟨eK₀⟩⟩ := (hS _ Ksub ⟨gK, hgK⟩).exists
  let eK : LinearMap.ker φ ≃ₗ[S] (Fin r₁ → S) := eKer.trans eK₀
  let splitEquiv : (Fin k → S) ≃ₗ[S] (LinearMap.ker φ × P) :=
    { toFun := fun v ↦ (πker v, φ v)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      invFun := fun qp ↦ qp.1.1 + σ qp.2
      left_inv := fun _ ↦ by simp [πker]
      right_inv := fun qp ↦ by rcases qp with ⟨q, p⟩; ext <;> simp [πker, hφσ] }
  let sumEquiv : ((Fin r₁ → S) × (Fin r₂ → S)) ≃ₗ[S] (Fin (r₁ + r₂) → S) :=
    { toFun := fun ab ↦ Fin.addCases ab.1 ab.2
      map_add' := fun _ _ ↦ by ext i; cases i using Fin.addCases <;> simp
      map_smul' := fun _ _ ↦ by ext i; cases i using Fin.addCases <;> simp
      invFun := fun f ↦ (fun i ↦ f (Fin.castAdd r₂ i), fun j ↦ f (Fin.natAdd r₁ j))
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext i; cases i using Fin.addCases <;> simp }
  let totalEquiv : (Fin k → S) ≃ₗ[S] (Fin (r₁ + r₂) → S) :=
    splitEquiv ≪≫ₗ LinearEquiv.prodCongr eK eP ≪≫ₗ sumEquiv
  have hr : r₁ + r₂ = k :=
    (isFreeOfUniqueRank_fin_fun_of_finsupp.{u} hk hS).eq_of_linearEquiv totalEquiv (.refl S _)
  let castEquiv : (Fin (r₁ + r₂) → S) ≃ₗ[S] (Fin k → S) :=
    LinearEquiv.piCongrLeft S (fun _ ↦ S) (finCongr hr)
  let ez : (Fin k → S) ≃ₗ[S] (Fin k → S) := (totalEquiv ≪≫ₗ castEquiv).symm
  let z : Fin k → (Fin k → S) := fun i ↦ ez (Pi.single i 1)
  refine ⟨r₁, hr, z, ⟨ez, fun _ ↦ rfl⟩, fun i hi ↦ ?_, fun c hc0 hsum0 ↦ ?_⟩
  · let i₀ : Fin r₁ := ⟨i.1, hi⟩
    have hcast : castEquiv.symm (Pi.single i 1) = Pi.single (Fin.castAdd r₂ i₀) 1 := by
      ext l; simp [castEquiv, LinearEquiv.piCongrLeft, Pi.single_apply, Fin.ext_iff, i₀]
    have hsum : sumEquiv.symm (Pi.single (Fin.castAdd r₂ i₀) 1) = (Pi.single i₀ 1, 0) := by
      ext l
      · simp [sumEquiv, Pi.single_apply, Fin.ext_iff]
      · simp [sumEquiv, Pi.single_apply, Fin.ext_iff]; lia
    have hzi : z i = (eK.symm (Pi.single i₀ 1)).1 := by
      change splitEquiv.symm
        (eKer.symm (eK₀.symm (sumEquiv.symm (castEquiv.symm (Pi.single i 1))).1),
          eP.symm (sumEquiv.symm (castEquiv.symm (Pi.single i 1))).2) =
        (eKer.symm (eK₀.symm (Pi.single i₀ 1))).1
      rw [hcast, hsum]; simp [splitEquiv]
    rw [hzi]; exact (eK.symm (Pi.single i₀ 1)).2
  · have hφz : ∀ (l : Fin k) (hl : ¬ l.1 < r₁),
        eP (φ (z l)) = Pi.single ⟨l.1 - r₁, by lia⟩ 1 := fun l hl ↦ by
      let jl : Fin r₂ := ⟨l.1 - r₁, by lia⟩
      have hcast : castEquiv.symm (Pi.single l 1) = Pi.single (Fin.natAdd r₁ jl) 1 := by
        ext t; simp [castEquiv, LinearEquiv.piCongrLeft, Pi.single_apply, Fin.ext_iff, jl]; lia
      have hsum : sumEquiv.symm (Pi.single (Fin.natAdd r₁ jl) 1) = (0, Pi.single jl 1) := by
        ext t
        · simp [sumEquiv, Pi.single_apply, Fin.ext_iff]; lia
        · simp [sumEquiv, Pi.single_apply, Fin.ext_iff]
      have hzl : z l = σ (eP.symm (Pi.single jl 1)) := by
        change splitEquiv.symm
          (eKer.symm (eK₀.symm (sumEquiv.symm (castEquiv.symm (Pi.single l 1))).1),
            eP.symm (sumEquiv.symm (castEquiv.symm (Pi.single l 1))).2) =
          σ (eP.symm (Pi.single jl 1))
        rw [hcast, hsum]; simp [splitEquiv]
      rw [hzl, hφσ, eP.apply_symm_apply]
    ext i
    by_cases hi : i.1 < r₁
    · exact hc0 i hi
    · let j₀ : Fin r₂ := ⟨i.1 - r₁, by lia⟩
      have heval := congr_arg (fun v ↦ eP v j₀) hsum0
      rw [map_sum, eP.map_zero, Pi.zero_apply, Finset.sum_apply, Finset.sum_eq_single i] at heval
      · rw [eP.map_smul, Pi.smul_apply, hφz i hi] at heval; simpa [j₀] using heval
      · intro l _ hli
        by_cases hl : l.1 < r₁
        · simp [hc0 l hl]
        · have hne : j₀ ≠ ⟨l.1 - r₁, by lia⟩ := fun heq ↦
            hli (Fin.ext (by have := congr_arg Fin.val heq; dsimp [j₀] at this; lia))
          rw [eP.map_smul, Pi.smul_apply, hφz l hl, Pi.single_eq_of_ne hne, smul_zero]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem

private lemma bass_prime_descent_step {R : Type*} [Ring R] {ι : Type u} {n m k : ℕ}
    (hm_lt : m < n) {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ k)
    (hp0 : ∀ (α : Type u) (N : Submodule (ZMod p ⊗[ℤ] R) (α →₀ (ZMod p ⊗[ℤ] R))),
      (∃ g : Fin n → N, Submodule.span (ZMod p ⊗[ℤ] R) (Set.range g) = ⊤) →
        Module.IsFreeOfUniqueRank (ZMod p ⊗[ℤ] R) N)
    (hp1 : TauCeti.generalElementarySubgroup (Fin m) (ZMod p ⊗[ℤ] R) = ⊤)
    (M : Submodule R (ι →₀ R)) [IsAddTorsionFree M] [IsAddTorsionFree ((ι →₀ R) ⧸ M)]
    (y : Fin m → M) (hy_inj : ∀ c : Fin m → R, ∑ i : Fin m, c i • y i = 0 → c = 0)
    (hy_span : ∀ x : M, k • x ∈ Submodule.span R (Set.range y)) :
    ∃ y'' : Fin m → M,
      (∀ c : Fin m → R, ∑ i : Fin m, c i • y'' i = 0 → c = 0) ∧
      (∀ x : M, (k / p) • x ∈ Submodule.span R (Set.range y'')) := by
  classical
  let Rp := ZMod p ⊗[ℤ] R
  let πp : R →+* Rp := (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] Rp).toRingHom
  let ιp : (ι →₀ R) →+ (ι →₀ Rp) := Finsupp.mapRange.addMonoidHom πp.toAddMonoidHom
  have hιp_smul : ∀ (r : R) (u : ι →₀ R), ιp (r • u) = πp r • ιp u := fun r u ↦ by ext j; simp [ιp]
  have hιp_zero_iff : ∀ x : M, ιp x.1 = 0 ↔ ∃ x₀ : M, p • x₀ = x := fun x ↦ by
    let subZ : M →ₗ[ℤ] (ι →₀ R) := M.subtype.restrictScalars ℤ
    have hrange : LinearMap.range subZ = M.restrictScalars ℤ := by ext v; simp [subZ]
    let eqQ : ((ι →₀ R) ⧸ LinearMap.range subZ) ≃ₗ[ℤ] ((ι →₀ R) ⧸ M) :=
      Submodule.quotEquivOfEq _ _ hrange
    have hlT_inj := LinearMap.lTensor_zmod_injective_of_torsionFree_quotient p
      Subtype.val_injective fun q hq ↦ eqQ.injective <|
        IsAddTorsionFree.hasUniqueDiv.nsmul_right_injective hp.ne_zero
          ((by rw [← map_nsmul eqQ, hq, map_zero] : p • eqQ q = 0).trans (smul_zero p).symm)
    let eF := TensorProduct.finsuppRight ℤ (ZMod p) (ZMod p) R ι
    have heF : eF (subZ.lTensor (ZMod p) ((1 : ZMod p) ⊗ₜ[ℤ] x)) = ιp x.1 := by
      ext j; simp [eF, subZ, ιp, πp]; rfl
    rw [← heF, eF.map_eq_zero_iff, map_eq_zero_iff (subZ.lTensor (ZMod p)) hlT_inj,
      TensorProduct.one_tmul_zmod_eq_zero_iff_exists_nsmul]
  let f : (Fin m → Rp) →ₗ[Rp] (ι →₀ Rp) := finComb (fun i ↦ ιp (y i).1)
  have him_gen_m : ∃ g : Fin m → LinearMap.range f, Submodule.span Rp (Set.range g) = ⊤ := by
    refine ⟨fun i ↦ f.rangeRestrict (Pi.single i 1), eq_top_iff.mpr fun x _ ↦ ?_⟩
    rcases x with ⟨_, ⟨c, rfl⟩⟩
    exact (mem_span_range_iff_exists_finComb _ _).mpr
      ⟨c, (map_eq_sum_apply_single f.rangeRestrict c).symm⟩
  obtain ⟨gim, hgim⟩ := span_fin_generated_of_le (Nat.le_of_lt hm_lt) him_gen_m
  obtain ⟨r₂, ⟨eIm⟩⟩ := (hp0 ι (LinearMap.range f) ⟨gim, hgim⟩).exists
  obtain ⟨r₁, _, z, ⟨ez, hez⟩, hz_ker, hz_indep⟩ :=
    split_fin_surjection_of_free (Nat.le_of_lt hm_lt) hp0 f.rangeRestrict
      f.surjective_rangeRestrict eIm
  let Amat : Matrix (Fin m) (Fin m) Rp := Matrix.of fun i j ↦ z i j
  let Bmat : Matrix (Fin m) (Fin m) Rp := Matrix.of fun i j ↦ ez.symm (Pi.single i 1) j
  have hAB : Amat * Bmat = 1 := by
    ext i j
    have hcalc := congr_fun (map_eq_sum_apply_single ez.symm.toLinearMap (z i)) j
    simp only [LinearEquiv.coe_coe] at hcalc
    have hlhs : ez.symm (z i) j = (1 : Matrix (Fin m) (Fin m) Rp) i j := by
      rw [← hez i, ez.symm_apply_apply]; simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hlhs] at hcalc
    simpa [Matrix.mul_apply, Amat, Bmat, Finset.sum_apply, eq_comm] using hcalc
  have hBA : Bmat * Amat = 1 := by
    ext i j
    have hcalc := congr_fun (map_eq_sum_apply_single ez.toLinearMap (ez.symm (Pi.single i 1))) j
    simp only [LinearEquiv.coe_coe, ez.apply_symm_apply, hez] at hcalc
    simpa [Matrix.mul_apply, Amat, Bmat, Finset.sum_apply, Pi.single_apply, Matrix.one_apply,
      eq_comm] using hcalc
  let gA : Matrix.GeneralLinearGroup (Fin m) Rp := ⟨Amat, Bmat, hAB, hBA⟩
  obtain ⟨d, U, hU_mem, hgA_eq⟩ :=
    TauCeti.mem_generalElementarySubgroup_iff_exists_diagGL_mul_elementary.mp
      (hp1 ▸ Subgroup.mem_top gA)
  obtain ⟨Utilde, _, hUtilde_map⟩ := TauCeti.exists_mem_elementarySubgroup_map_eq
    (Algebra.TensorProduct.zmod_includeRight_surjective p R) hU_mem
  let y' : Fin m → M := fun i ↦ ∑ j : Fin m, (Utilde : Matrix (Fin m) (Fin m) R) i j • y j
  let Vtilde : Matrix (Fin m) (Fin m) R := (Utilde⁻¹ : Matrix.GeneralLinearGroup (Fin m) R)
  have hy_recover : ∀ l : Fin m, y l = ∑ i : Fin m, Vtilde l i • y' i := fun l ↦ by
    calc
      y l = ∑ j : Fin m, (Vtilde * (Utilde : Matrix (Fin m) (Fin m) R)) l j • y j := by
        rw [show Vtilde * (Utilde : Matrix (Fin m) (Fin m) R) = 1 from Utilde.inv_mul]
        simp [Matrix.one_apply]
      _ = ∑ i : Fin m, Vtilde l i • y' i := by
        simp only [Matrix.mul_apply, y', Finset.sum_smul, Finset.smul_sum, mul_smul]
        exact Finset.sum_comm
  have hy'_inj : ∀ c : Fin m → R, ∑ i : Fin m, c i • y' i = 0 → c = 0 := fun c hc ↦ by
    have hcU : (fun j ↦ ∑ i : Fin m, c i * (Utilde : Matrix (Fin m) (Fin m) R) i j) = 0 :=
      hy_inj _ (Eq.trans (by simp only [y', Finset.sum_smul, Finset.smul_sum, mul_smul]; exact
        Finset.sum_comm) hc)
    ext l
    calc
      c l = ∑ i : Fin m, c i * ((Utilde : Matrix (Fin m) (Fin m) R) * Vtilde) i l := by
        rw [show (Utilde : Matrix (Fin m) (Fin m) R) * Vtilde = 1 from Utilde.mul_inv]
        simp [Matrix.one_apply]
      _ = ∑ j : Fin m,
            (∑ i : Fin m, c i * (Utilde : Matrix (Fin m) (Fin m) R) i j) * Vtilde j l := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [congr_fun hcU]
  have hy'_span_eq : Submodule.span R (Set.range y') = Submodule.span R (Set.range y) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨l, rfl⟩; rw [hy_recover l]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let u : Fin m → Rpˣ := fun i ↦ (d i)⁻¹
  have hιp_y' : ∀ i : Fin m, ιp (y' i).1 = (u i : Rp) • f (z i) := fun i ↦ by
    have hU_entry : ∀ j : Fin m, πp ((Utilde : Matrix (Fin m) (Fin m) R) i j) =
        (u i : Rp) * z i j := fun j ↦ by
      have hmap_ij : πp ((Utilde : Matrix (Fin m) (Fin m) R) i j) =
          (U : Matrix (Fin m) (Fin m) Rp) i j :=
        congr_arg (fun M : Matrix (Fin m) (Fin m) Rp ↦ M i j) (congr_arg Units.val hUtilde_map)
      have hentry : z i j = (d i : Rp) * (U : Matrix (Fin m) (Fin m) Rp) i j := by
        have hij := congr_arg (fun M : Matrix (Fin m) (Fin m) Rp ↦ M i j)
          (congr_arg Units.val hgA_eq)
        simpa [gA, Amat, TauCeti.diagGL_coe, Matrix.diagonal_mul] using hij
      rw [hmap_ij, show (U : Matrix (Fin m) (Fin m) Rp) i j =
          ((d i)⁻¹ : Rpˣ) * ((d i : Rp) * (U : Matrix (Fin m) (Fin m) Rp) i j) by
            rw [← mul_assoc, Units.inv_mul, one_mul], ← hentry]
    rw [show ((y' i).1 : ι →₀ R) = ∑ j : Fin m, (Utilde : Matrix (Fin m) (Fin m) R) i j • (y j).1
      by simp [y'], map_sum]
    simp only [hιp_smul, hU_entry, f, finComb_apply, Finset.smul_sum, mul_smul]
  have hw_ex : ∀ i : Fin m, i.1 < r₁ → ∃ w : M, p • w = y' i := fun i hi ↦ by
    rw [← hιp_zero_iff, hιp_y', show f (z i) = 0 from congr_arg Subtype.val (hz_ker i hi),
      smul_zero]
  have hdiv_ge : ∀ (b : Fin m → R) (m₀ : M), (∀ i : Fin m, i.1 < r₁ → b i = 0) →
      ∑ i : Fin m, b i • y' i = p • m₀ → ∀ i : Fin m, ¬ i.1 < r₁ → ∃ c : R, p • c = b i := by
    intro b m₀ hb0 hbm₀
    have hRp_char : p • ιp m₀.1 = 0 := by
      ext j; change p • (ιp m₀.1 j) = 0
      have hp1_zero : p • (1 : Rp) = 0 := by
        change p • ((1 : ZMod p) ⊗ₜ[ℤ] (1 : R)) = 0
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
      rw [← smul_one_smul Rp p (ιp m₀.1 j), hp1_zero, zero_smul]
    have hsum_f : ∑ i : Fin m, (πp (b i) * (u i : Rp)) • f.rangeRestrict (z i) = 0 := by
      apply Subtype.ext
      calc
        (∑ i : Fin m, (πp (b i) * (u i : Rp)) • f.rangeRestrict (z i)).1 =
            ∑ i : Fin m, ιp (b i • (y' i).1) := by
          rw [Submodule.coe_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hιp_smul, hιp_y' i, mul_smul]; rfl
        _ = ιp (p • m₀).1 := by
          rw [← map_sum]; simp only [← Submodule.coe_smul, ← Submodule.coe_sum]
          exact congr_arg (fun q : M ↦ ιp q.1) hbm₀
        _ = 0 := by rw [show ((p • m₀ : M).1 : ι →₀ R) = p • m₀.1 from rfl, map_nsmul, hRp_char]
    have hcoeff0 := hz_indep (fun i ↦ πp (b i) * (u i : Rp)) (fun i hi ↦ by simp [hb0 i hi]) hsum_f
    intro i _
    have hbiu : πp (b i) * (u i : Rp) = 0 := congr_fun hcoeff0 i
    have hbi0 : (1 : ZMod p) ⊗ₜ[ℤ] b i = 0 := by
      change πp (b i) = 0
      rw [← mul_one (πp (b i)), ← Units.mul_inv (u i), ← mul_assoc, hbiu, zero_mul]
    exact (TensorProduct.one_tmul_zmod_eq_zero_iff_exists_nsmul (b i)).mp hbi0
  let y'' : Fin m → M := fun i ↦
    if hi : i.1 < r₁ then Classical.choose (hw_ex i hi) else y' i
  have hy''_lt : ∀ i : Fin m, i.1 < r₁ → p • y'' i = y' i := fun i hi ↦ by
    simp [y'', hi, Classical.choose_spec (hw_ex i hi)]
  have hy''_ge : ∀ i : Fin m, ¬ i.1 < r₁ → y'' i = y' i := fun i hi ↦ by simp [y'', hi]
  refine ⟨y'', fun c hc ↦ ?_, fun x ↦ ?_⟩
  · have hp_mul : ∑ i : Fin m, (if i.1 < r₁ then c i else p • c i) • y' i = 0 := by
      have h0 : p • (∑ i : Fin m, c i • y'' i) = 0 := by rw [hc, smul_zero]
      rw [Finset.smul_sum] at h0
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h0
      by_cases hi : i.1 < r₁
      · simp only [hi, ↓reduceIte]; rw [← hy''_lt i hi, smul_comm p (c i) (y'' i)]
      · simp only [hi, ↓reduceIte]; rw [hy''_ge i hi, smul_assoc]
    have hsplit := hy'_inj _ hp_mul
    have hc_lt : ∀ i : Fin m, i.1 < r₁ → c i = 0 := fun i hi ↦ by
      simpa [hi] using congr_fun hsplit i
    have hc_rest : ∑ i : Fin m, (if i.1 < r₁ then 0 else c i) • y' i = 0 :=
      Eq.trans (Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i.1 < r₁ <;> simp [hi, hc_lt, hy''_ge]) hc
    have hrest0 := hy'_inj _ hc_rest
    ext i; by_cases hi : i.1 < r₁
    · exact hc_lt i hi
    · simpa [hi] using congr_fun hrest0 i
  · obtain ⟨b, hb_eq⟩ := (mem_span_range_iff_exists_finComb y' (k • x)).mp
      (hy'_span_eq ▸ hy_span x)
    let a₀ : M := ∑ i : Fin m, (if i.1 < r₁ then b i else 0) • y'' i
    have hpa₀ : p • a₀ = ∑ i : Fin m, (if i.1 < r₁ then b i else 0) • y' i := by
      dsimp [a₀]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i.1 < r₁ <;> simp [hi, smul_comm p (b i) (y'' i), hy''_lt]
    let k' := k / p
    have hpk' : p * k' = k := Nat.mul_div_cancel' hdvd
    have hge_sum : ∑ i : Fin m, (if i.1 < r₁ then 0 else b i) • y' i = p • (k' • x - a₀) := by
      have hsplit_b : ∑ i : Fin m, b i • y' i =
          (∑ i : Fin m, (if i.1 < r₁ then b i else 0) • y' i) +
            ∑ i : Fin m, (if i.1 < r₁ then 0 else b i) • y' i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.1 < r₁ <;> simp [hi]
      rw [smul_sub, ← mul_smul, hpk', ← hb_eq, hsplit_b, hpa₀, add_sub_cancel_left]
    have hdiv := hdiv_ge (fun i ↦ if i.1 < r₁ then 0 else b i) (k' • x - a₀)
      (fun i hi ↦ by simp [hi]) hge_sum
    let c : Fin m → R := fun i ↦ if hi : i.1 < r₁ then b i else Classical.choose (hdiv i hi)
    have hp_eq : p • (k' • x) = p • (∑ i : Fin m, c i • y'' i) := by
      rw [← mul_smul, hpk', ← hb_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 < r₁
      · simp [c, hi, smul_comm p (b i) (y'' i), hy''_lt i hi]
      · have hpc : p • c i = b i := by simpa [c, hi] using Classical.choose_spec (hdiv i hi)
        rw [hy''_ge i hi, ← smul_assoc, hpc]
    rw [IsAddTorsionFree.hasUniqueDiv.nsmul_right_injective hp.ne_zero hp_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Bass's local-to-global freeness theorem**: if every $n$-generated submodule of a free module
over $R_{\mathbb{Q}} = \mathbb{Q} \otimes_{\mathbb{Z}} R$ and over each mod-$p$ ring
$R_p = (\mathbb{Z}/p\mathbb{Z}) \otimes_{\mathbb{Z}} R$ ($p$ prime) is free of unique finite rank,
and $\mathrm{GE}_m(R_p) = \mathrm{GL}_m(R_p)$ for all primes $p$ and all $m < n$, then every
$n$-generated $R$-submodule $M \le (\iota \to_0 R)$ such that both $M$ and $(\iota \to_0 R) / M$
are torsion-free abelian groups is isomorphic to `Fin m → R` for some $m \le n$. -/
theorem Submodule.exists_fin_linearEquiv_of_bass_local_global {R : Type*} [Ring R] {ι : Type u}
    {n : ℕ}
    (hQ : ∀ (α : Type u) (N : Submodule (ℚ ⊗[ℤ] R) (α →₀ (ℚ ⊗[ℤ] R))),
      (∃ g : Fin n → N, Submodule.span (ℚ ⊗[ℤ] R) (Set.range g) = ⊤) →
        Module.IsFreeOfUniqueRank (ℚ ⊗[ℤ] R) N)
    (hp0 : ∀ p : ℕ, Nat.Prime p →
      ∀ (α : Type u) (N : Submodule (ZMod p ⊗[ℤ] R) (α →₀ (ZMod p ⊗[ℤ] R))),
        (∃ g : Fin n → N, Submodule.span (ZMod p ⊗[ℤ] R) (Set.range g) = ⊤) →
          Module.IsFreeOfUniqueRank (ZMod p ⊗[ℤ] R) N)
    (hp1 : ∀ p : ℕ, Nat.Prime p → ∀ m < n,
      TauCeti.generalElementarySubgroup (Fin m) (ZMod p ⊗[ℤ] R) = ⊤)
    (M : Submodule R (ι →₀ R)) (hgen : ∃ g : Fin n → M, Submodule.span R (Set.range g) = ⊤)
    [IsAddTorsionFree M] [IsAddTorsionFree ((ι →₀ R) ⧸ M)] :
    ∃ m ≤ n, Nonempty (M ≃ₗ[R] (Fin m → R)) := by
  classical
  by_cases hM_bot : M = ⊥
  · subst hM_bot; exact ⟨0, Nat.zero_le n, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  obtain ⟨v₀, _, hv₀_ne⟩ : ∃ v₀ : ι →₀ R, v₀ ∈ M ∧ v₀ ≠ 0 := by
    by_contra h; push Not at h; exact hM_bot (eq_bot_iff.mpr h)
  obtain ⟨i₀, _⟩ : ∃ i₀ : ι, v₀ i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv₀_ne (Finsupp.ext h)
  have : IsAddTorsionFree (ι →₀ R) := Submodule.isAddTorsionFree_of_quotient M
  have : IsAddTorsionFree R :=
    IsAddTorsionFree.of_injective_addMonoidHom (Finsupp.singleAddHom i₀)
      (Finsupp.single_injective i₀)
  let RQ := ℚ ⊗[ℤ] R
  let πQ : R →+* RQ := (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] RQ).toRingHom
  have hπQ_inj : Function.Injective πQ := TensorProduct.mk_rat_one_injective R
  let ιQ : (ι →₀ R) →+ (ι →₀ RQ) := Finsupp.mapRange.addMonoidHom πQ.toAddMonoidHom
  have hιQ_inj : Function.Injective ιQ := Finsupp.mapRange_injective πQ (map_zero πQ) hπQ_inj
  have hιQ_smul : ∀ (r : R) (u : ι →₀ R), ιQ (r • u) = πQ r • ιQ u := fun r u ↦ by ext j; simp [ιQ]
  obtain ⟨g, hg⟩ := hgen
  let φQ_raw : (Fin n → RQ) →ₗ[RQ] (ι →₀ RQ) := finComb (fun j ↦ ιQ (g j).1)
  let MQ : Submodule RQ (ι →₀ RQ) := LinearMap.range φQ_raw
  let φQ : (Fin n → RQ) →ₗ[RQ] MQ := φQ_raw.rangeRestrict
  have hφQ_surj : Function.Surjective φQ := φQ_raw.surjective_rangeRestrict
  let gQ : Fin n → MQ := fun j ↦ φQ (Pi.single j 1)
  have hgQ : Submodule.span RQ (Set.range gQ) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨c, rfl⟩ := hφQ_surj x
    exact (mem_span_range_iff_exists_finComb _ _).mpr ⟨c, (map_eq_sum_apply_single φQ c).symm⟩
  obtain ⟨m, ⟨eMQ⟩⟩ := (hQ ι MQ ⟨gQ, hgQ⟩).exists
  obtain ⟨r₁, hr₁m, zQ, ⟨ezQ, hezQ⟩, _, hzQ_indep⟩ :=
    split_fin_surjection_of_free (le_refl n) hQ φQ hφQ_surj eMQ
  have hm_le : m ≤ n := by lia
  by_cases hm_eq : m = n
  · subst hm_eq
    have hg_inj : ∀ c : Fin m → R, ∑ j : Fin m, c j • g j = 0 → c = 0 := fun c hc ↦ by
      have hφc : φQ (πQ ∘ c) = 0 := Subtype.ext <| by
        calc
          (φQ (πQ ∘ c)).1 = ∑ j : Fin m, ιQ (c j • (g j).1) := by
            simp [φQ, φQ_raw, finComb_apply, hιQ_smul]
          _ = ιQ (∑ j : Fin m, c j • g j).1 := by rw [← map_sum]; simp
          _ = 0 := by rw [hc]; simp
      have hcz : (πQ ∘ c) = ∑ i : Fin m, ezQ.symm (πQ ∘ c) i • zQ i := by
        simpa [hezQ] using (ezQ.apply_symm_apply (πQ ∘ c)).symm.trans
          (map_eq_sum_apply_single ezQ.toLinearMap (ezQ.symm (πQ ∘ c)))
      have hsum0 : ∑ i : Fin m, ezQ.symm (πQ ∘ c) i • φQ (zQ i) = 0 := by
        simp only [← φQ.map_smul]; rw [← map_sum, ← hcz, hφc]
      have hd0 := hzQ_indep (ezQ.symm (πQ ∘ c)) (fun _ hi ↦ by lia) hsum0
      have hπc0 : (πQ ∘ c) = 0 := ezQ.symm.injective (hd0.trans ezQ.symm.map_zero.symm)
      ext j; exact hπQ_inj (by simpa [πQ] using congr_fun hπc0 j)
    exact ⟨m, le_refl m, ⟨linearEquivFinOfBasisTuple g hg_inj fun _ ↦ by rw [hg]; trivial⟩⟩
  · have hm_lt : m < n := Nat.lt_of_le_of_ne hm_le hm_eq
    let b : Fin m → MQ := fun i ↦ eMQ.symm (Pi.single i 1)
    choose B hB using fun i : Fin m ↦ hφQ_surj (b i)
    obtain ⟨D, hD_pos, Btilde, hBtilde⟩ :=
      exists_pos_nat_smul_eq_includeRight (fun p : Fin m × Fin n ↦ B p.1 p.2)
    let y₀ : Fin m → M := fun i ↦ ∑ j : Fin n, Btilde (i, j) • g j
    have hy₀_Q : ∀ i : Fin m, ιQ (y₀ i).1 = D • (b i).1 := fun i ↦ by
      have hbi : (b i).1 = ∑ j : Fin n, B i j • ιQ (g j).1 := congr_arg Subtype.val (hB i).symm
      rw [show ((y₀ i).1 : ι →₀ R) = ∑ j : Fin n, Btilde (i, j) • (g j).1 by simp [y₀],
        map_sum, hbi, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hDB : D • B i j = πQ (Btilde (i, j)) := hBtilde (i, j)
      rw [hιQ_smul, ← hDB, smul_assoc]
    have hDQ_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let dElem : RQ := (D : ℚ) ⊗ₜ[ℤ] (1 : R)
    let uD : RQ := (D : ℚ)⁻¹ ⊗ₜ[ℤ] (1 : R)
    have hduD : dElem * uD = 1 := by
      dsimp [dElem, uD]
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hDQ_ne, mul_one]; rfl
    have huDd : uD * dElem = 1 := by
      dsimp [dElem, uD]
      rw [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hDQ_ne, mul_one]; rfl
    have hD_smul_eq : ∀ v : MQ, D • v.1 = dElem • v.1 := fun v ↦ by
      have h1 : D • (1 : RQ) = dElem := by
        change D • ((1 : ℚ) ⊗ₜ[ℤ] (1 : R)) = (D : ℚ) ⊗ₜ[ℤ] (1 : R)
        rw [← Nat.cast_smul_eq_nsmul ℚ, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← smul_one_smul RQ D v.1, h1]
    have hy₀_inj : ∀ c : Fin m → R, ∑ i : Fin m, c i • y₀ i = 0 → c = 0 := fun c hc ↦ by
      have hsumQ : ∑ i : Fin m, (πQ (c i) * dElem) • b i = 0 := Subtype.ext <| by
        calc
          (∑ i : Fin m, (πQ (c i) * dElem) • b i).1 = ∑ i : Fin m, ιQ (c i • (y₀ i).1) := by
            rw [Submodule.coe_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [SetLike.val_smul, hιQ_smul, hy₀_Q i, hD_smul_eq (b i), mul_smul]
          _ = ιQ (∑ i : Fin m, c i • y₀ i).1 := by rw [← map_sum]; simp
          _ = 0 := by rw [hc]; simp
      ext i
      have heval := congr_arg (fun v ↦ eMQ v i) hsumQ
      rw [map_sum, eMQ.map_zero, Pi.zero_apply, Finset.sum_apply, Finset.sum_eq_single i] at heval
      · simp only [b, eMQ.map_smul, eMQ.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one] at heval
        have hπ0 : πQ (c i) = 0 := by
          rw [← mul_one (πQ (c i)), ← hduD, ← mul_assoc, heval, zero_mul]
        exact hπQ_inj (by simpa [πQ] using hπ0)
      · intro l _ hli; simp [b, Pi.single_eq_of_ne (Ne.symm hli)]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    obtain ⟨k₀, hk₀_pos, Atilde, hAtilde⟩ :=
      exists_pos_nat_smul_eq_includeRight (fun p : Fin n × Fin m ↦ eMQ (gQ p.1) p.2 * uD)
    have hk₀_g : ∀ j : Fin n, k₀ • g j ∈ Submodule.span R (Set.range y₀) := fun j ↦ by
      have hgQ_exp : gQ j = ∑ i : Fin m, eMQ (gQ j) i • b i :=
        (eMQ.symm_apply_apply (gQ j)).symm.trans
          (map_eq_sum_apply_single eMQ.symm.toLinearMap (eMQ (gQ j)))
      have hgQ_val : ιQ (k₀ • g j).1 = ιQ (∑ i : Fin m, Atilde (j, i) • y₀ i).1 := by
        rw [show ((k₀ • g j : M).1 : ι →₀ R) = k₀ • (g j).1 from rfl, map_nsmul,
          show ((∑ i : Fin m, Atilde (j, i) • y₀ i : M).1 : ι →₀ R) =
            ∑ i : Fin m, Atilde (j, i) • (y₀ i).1 by simp, map_sum]
        have hgQ_val0 : ιQ (g j).1 = (∑ i : Fin m, eMQ (gQ j) i • b i).1 := by
          simpa [gQ, φQ, φQ_raw, finComb_single] using congr_arg Subtype.val hgQ_exp
        rw [hgQ_val0, Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hC : k₀ • (eMQ (gQ j) i * uD) = πQ (Atilde (j, i)) := hAtilde (j, i)
        have hunit : eMQ (gQ j) i • (b i).1 = (eMQ (gQ j) i * uD) • (D • (b i).1) := by
          rw [hD_smul_eq (b i), ← mul_smul, mul_assoc, huDd, mul_one]
        rw [SetLike.val_smul, hιQ_smul, hy₀_Q i, ← hC, smul_assoc]
        exact congr_arg (fun w ↦ k₀ • w) hunit
      rw [show k₀ • g j = ∑ i : Fin m, Atilde (j, i) • y₀ i from Subtype.ext (hιQ_inj hgQ_val)]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hk₀_span : ∀ x : M, k₀ • x ∈ Submodule.span R (Set.range y₀) := fun x ↦ by
      obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_finComb g x).mp (by rw [hg]; trivial)
      rw [← hc, Finset.smul_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [smul_comm k₀ (c j) (g j)]
      exact Submodule.smul_mem _ (c j) (hk₀_g j)
    have hexP : ∃ k : ℕ, 0 < k ∧ ∃ y : Fin m → M,
        (∀ c : Fin m → R, ∑ i : Fin m, c i • y i = 0 → c = 0) ∧
        (∀ x : M, k • x ∈ Submodule.span R (Set.range y)) :=
      ⟨k₀, hk₀_pos, y₀, hy₀_inj, hk₀_span⟩
    obtain ⟨hk_pos, y, hy_inj, hy_span⟩ := Nat.find_spec hexP
    by_cases hk1 : Nat.find hexP = 1
    · refine ⟨m, hm_le, ⟨linearEquivFinOfBasisTuple y hy_inj fun x ↦ ?_⟩⟩
      have hx := hy_span x; rwa [hk1, one_smul] at hx
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hk1
      obtain ⟨y'', hy''_inj, hy''_span⟩ :=
        bass_prime_descent_step hm_lt hp hdvd (hp0 p hp) (hp1 p hp m hm_lt) M y hy_inj hy_span
      exact absurd ⟨Nat.div_pos (Nat.le_of_dvd hk_pos hdvd) hp.pos, y'', hy''_inj, hy''_span⟩
        (Nat.find_min hexP (Nat.div_lt_self hk_pos hp.one_lt))

/-- `Module.Free` corollary of `Submodule.exists_fin_linearEquiv_of_bass_local_global`. -/
theorem Submodule.free_of_bass_local_global {R : Type*} [Ring R] {ι : Type u} {n : ℕ}
    (hQ : ∀ (α : Type u) (N : Submodule (ℚ ⊗[ℤ] R) (α →₀ (ℚ ⊗[ℤ] R))),
      (∃ g : Fin n → N, Submodule.span (ℚ ⊗[ℤ] R) (Set.range g) = ⊤) →
        Module.IsFreeOfUniqueRank (ℚ ⊗[ℤ] R) N)
    (hp0 : ∀ p : ℕ, Nat.Prime p →
      ∀ (α : Type u) (N : Submodule (ZMod p ⊗[ℤ] R) (α →₀ (ZMod p ⊗[ℤ] R))),
        (∃ g : Fin n → N, Submodule.span (ZMod p ⊗[ℤ] R) (Set.range g) = ⊤) →
          Module.IsFreeOfUniqueRank (ZMod p ⊗[ℤ] R) N)
    (hp1 : ∀ p : ℕ, Nat.Prime p → ∀ m < n,
      TauCeti.generalElementarySubgroup (Fin m) (ZMod p ⊗[ℤ] R) = ⊤)
    (M : Submodule R (ι →₀ R)) (hgen : ∃ g : Fin n → M, Submodule.span R (Set.range g) = ⊤)
    [IsAddTorsionFree M] [IsAddTorsionFree ((ι →₀ R) ⧸ M)] :
    Module.Free R M := by
  obtain ⟨_, _, ⟨e⟩⟩ := Submodule.exists_fin_linearEquiv_of_bass_local_global hQ hp0 hp1 M hgen
  exact Module.Free.of_equiv e.symm

namespace MonoidAlgebra

/-- **Bass local-to-global freeness over integral monoid and group rings $\mathbb{Z}[G]$**:
transports hypotheses directly from `MonoidAlgebra ℚ G` and `MonoidAlgebra (ZMod p) G` and
discharges additive torsion-freeness of $M \le (\iota \to_0 \mathbb{Z}[G])$ automatically. -/
theorem exists_fin_linearEquiv_of_bass_local_global {G : Type*} [Monoid G] {ι : Type u} {n : ℕ}
    (hQ : ∀ (α : Type u) (N : Submodule (MonoidAlgebra ℚ G) (α →₀ MonoidAlgebra ℚ G)),
      (∃ g : Fin n → N, Submodule.span (MonoidAlgebra ℚ G) (Set.range g) = ⊤) →
        Module.IsFreeOfUniqueRank (MonoidAlgebra ℚ G) N)
    (hp0 : ∀ p : ℕ, Nat.Prime p →
      ∀ (α : Type u)
        (N : Submodule (MonoidAlgebra (ZMod p) G) (α →₀ MonoidAlgebra (ZMod p) G)),
        (∃ g : Fin n → N, Submodule.span (MonoidAlgebra (ZMod p) G) (Set.range g) = ⊤) →
          Module.IsFreeOfUniqueRank (MonoidAlgebra (ZMod p) G) N)
    (hp1 : ∀ p : ℕ, Nat.Prime p → ∀ m < n,
      TauCeti.generalElementarySubgroup (Fin m) (MonoidAlgebra (ZMod p) G) = ⊤)
    (M : Submodule (MonoidAlgebra ℤ G) (ι →₀ MonoidAlgebra ℤ G))
    (hgen : ∃ g : Fin n → M, Submodule.span (MonoidAlgebra ℤ G) (Set.range g) = ⊤)
    [IsAddTorsionFree ((ι →₀ MonoidAlgebra ℤ G) ⧸ M)] :
    ∃ m ≤ n, Nonempty (M ≃ₗ[MonoidAlgebra ℤ G] (Fin m → MonoidAlgebra ℤ G)) := by
  have : IsAddTorsionFree (MonoidAlgebra ℤ G) := MonoidAlgebra.isAddTorsionFree
  have : IsAddTorsionFree (ι →₀ MonoidAlgebra ℤ G) := Finsupp.isAddTorsionFree
  have : IsAddTorsionFree M := Submodule.isAddTorsionFree M
  exact Submodule.exists_fin_linearEquiv_of_bass_local_global
    (fun α ↦ (RingEquiv.forall_isFreeOfUniqueRank_finsupp_iff
      (intScalarTensorRingEquiv ℚ G) n).mpr (hQ α))
    (fun p hp α ↦
      (RingEquiv.forall_isFreeOfUniqueRank_finsupp_iff
        (intScalarTensorRingEquiv (ZMod p) G) n).mpr (hp0 p hp α))
    (fun p hp m hm ↦
      (RingEquiv.generalElementarySubgroup_eq_top_iff
        (intScalarTensorRingEquiv (ZMod p) G)).mpr (hp1 p hp m hm))
    M hgen

/-- `Module.Free` corollary of `MonoidAlgebra.exists_fin_linearEquiv_of_bass_local_global`. -/
theorem free_of_bass_local_global {G : Type*} [Monoid G] {ι : Type u} {n : ℕ}
    (hQ : ∀ (α : Type u) (N : Submodule (MonoidAlgebra ℚ G) (α →₀ MonoidAlgebra ℚ G)),
      (∃ g : Fin n → N, Submodule.span (MonoidAlgebra ℚ G) (Set.range g) = ⊤) →
        Module.IsFreeOfUniqueRank (MonoidAlgebra ℚ G) N)
    (hp0 : ∀ p : ℕ, Nat.Prime p →
      ∀ (α : Type u)
        (N : Submodule (MonoidAlgebra (ZMod p) G) (α →₀ MonoidAlgebra (ZMod p) G)),
        (∃ g : Fin n → N, Submodule.span (MonoidAlgebra (ZMod p) G) (Set.range g) = ⊤) →
          Module.IsFreeOfUniqueRank (MonoidAlgebra (ZMod p) G) N)
    (hp1 : ∀ p : ℕ, Nat.Prime p → ∀ m < n,
      TauCeti.generalElementarySubgroup (Fin m) (MonoidAlgebra (ZMod p) G) = ⊤)
    (M : Submodule (MonoidAlgebra ℤ G) (ι →₀ MonoidAlgebra ℤ G))
    (hgen : ∃ g : Fin n → M, Submodule.span (MonoidAlgebra ℤ G) (Set.range g) = ⊤)
    [IsAddTorsionFree ((ι →₀ MonoidAlgebra ℤ G) ⧸ M)] :
    Module.Free (MonoidAlgebra ℤ G) M := by
  obtain ⟨_, _, ⟨e⟩⟩ := exists_fin_linearEquiv_of_bass_local_global hQ hp0 hp1 M hgen
  exact Module.Free.of_equiv e.symm

end MonoidAlgebra

end BassLocalGlobal

/-! ## 4. Saturated integral witnesses and the Laurent polynomial counterexample -/

section Witnesses

/-- Positive witness for `Module.IsFreeOfUniqueRank` on the nontrivial carrier `Fin 2 → ℤ`. -/
theorem Module.isFreeOfUniqueRank_finTwo_int :
    Module.IsFreeOfUniqueRank ℤ (Fin 2 → ℤ) :=
  Module.isFreeOfUniqueRank_iff_exists_fin_linearEquiv.mpr ⟨2, ⟨LinearEquiv.refl ℤ (Fin 2 → ℤ)⟩⟩

/-- Negative witness for `Module.IsFreeOfUniqueRank`: the nontrivial torsion group `ZMod 2` is not
free of unique finite rank over `ℤ`. -/
theorem Module.not_isFreeOfUniqueRank_int_zmodTwo :
    ¬ Module.IsFreeOfUniqueRank ℤ (ZMod 2) := by
  rintro ⟨m, ⟨e⟩, _⟩
  have h1 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  have he1 : (2 : ℤ) • e (1 : ZMod 2) = 0 := by rw [← e.map_smul, h1, map_zero]
  have he0 : e (1 : ZMod 2) = 0 := by
    ext i
    have hi := congr_fun he1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
    rcases hi with h2 | h0
    · norm_num at h2
    · exact h0
  exact one_ne_zero (e.injective (he0.trans e.map_zero.symm))

private noncomputable def tensorIntRightRingEquiv (K : Type*) [CommRing K] :
    (K ⊗[ℤ] ℤ) ≃+* K where
  toFun := TensorProduct.rid ℤ K
  invFun := (TensorProduct.rid ℤ K).symm
  left_inv := (TensorProduct.rid ℤ K).left_inv
  right_inv := (TensorProduct.rid ℤ K).right_inv
  map_add' := map_add (TensorProduct.rid ℤ K)
  map_mul' x y := by
    induction x using TensorProduct.inductionOn with
    | tmul k₁ z₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul k₂ z₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
          TensorProduct.rid_tmul, (smul_mul_smul_comm z₁ k₁ z₂ k₂).symm]
      | add u v ihu ihv => rw [mul_add, map_add, map_add, ihu, ihv, mul_add]
    | add u v ihu ihv => rw [add_mul, map_add, map_add, ihu, ihv, add_mul]

/-- Application of `Submodule.exists_fin_linearEquiv_of_bass_local_global` to $R = \mathbb{Z}$:
every $n$-generated submodule $M \le (\iota \to_0 \mathbb{Z})$ with torsion-free quotient is
isomorphic to `Fin m → ℤ` for some $m \le n$. -/
theorem Int.exists_fin_linearEquiv_of_isAddTorsionFree_quotient {ι : Type*} {n : ℕ}
    (M : Submodule ℤ (ι →₀ ℤ)) (hgen : ∃ g : Fin n → M, Submodule.span ℤ (Set.range g) = ⊤)
    [IsAddTorsionFree ((ι →₀ ℤ) ⧸ M)] :
    ∃ m ≤ n, Nonempty (M ≃ₗ[ℤ] (Fin m → ℤ)) := by
  have : IsAddTorsionFree (ι →₀ ℤ) := Finsupp.isAddTorsionFree
  have : IsAddTorsionFree M := Submodule.isAddTorsionFree M
  exact Submodule.exists_fin_linearEquiv_of_bass_local_global
    (fun α ↦ (RingEquiv.forall_isFreeOfUniqueRank_finsupp_iff
      (tensorIntRightRingEquiv ℚ) n).mpr
      fun N hN ↦ Module.isFreeOfUniqueRank_of_divisionRing N hN)
    (fun p hp α ↦ by
      have : Fact p.Prime := ⟨hp⟩
      exact (RingEquiv.forall_isFreeOfUniqueRank_finsupp_iff
        (tensorIntRightRingEquiv (ZMod p)) n).mpr
        fun N hN ↦ Module.isFreeOfUniqueRank_of_divisionRing N hN)
    (fun p hp m _ ↦ by
      have : Fact p.Prime := ⟨hp⟩
      exact (RingEquiv.generalElementarySubgroup_eq_top_iff
        (tensorIntRightRingEquiv (ZMod p))).mpr
        TauCeti.generalElementarySubgroup_eq_top_of_divisionRing)
    M hgen

/-- The nontrivial diagonal submodule $\mathbb{Z} \cdot (1, 1) \subseteq \mathbb{Z}^{\oplus 2}$ on
`Fin 2 →₀ ℤ`. -/
noncomputable def Int.diagFinTwoSubmodule : Submodule ℤ (Fin 2 →₀ ℤ) :=
  Submodule.span ℤ {Finsupp.single 0 1 + Finsupp.single 1 1}

/-- Active non-vacuity witness for `Submodule.exists_fin_linearEquiv_of_bass_local_global` on the
nontrivial carrier `Fin 2 →₀ ℤ`: `Int.diagFinTwoSubmodule` is nontrivial, $2$-generated by
$(1, 1)$ and $(2, 2)$, has torsion-free quotient, and satisfies Bass's conclusion with rank $\le 2$
(in fact rank $1 < 2$). -/
private theorem Int.diagFinTwoSubmodule_bass_witness :
    Nontrivial Int.diagFinTwoSubmodule ∧
    IsAddTorsionFree ((Fin 2 →₀ ℤ) ⧸ Int.diagFinTwoSubmodule) ∧
    ∃ m ≤ 2, Nonempty (Int.diagFinTwoSubmodule ≃ₗ[ℤ] (Fin m → ℤ)) := by
  let v : Fin 2 →₀ ℤ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hv_mem : v ∈ Int.diagFinTwoSubmodule := Submodule.subset_span rfl
  have hv_ne : (⟨v, hv_mem⟩ : Int.diagFinTwoSubmodule) ≠ 0 := fun h ↦ by
    have h0 := DFunLike.congr_fun (congr_arg Subtype.val h) 0
    simp [v] at h0
  let δ : (Fin 2 →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lapply 0 - Finsupp.lapply 1
  have hker : LinearMap.ker δ = Int.diagFinTwoSubmodule := by
    ext x
    simp only [LinearMap.mem_ker, δ, LinearMap.sub_apply, Finsupp.lapply_apply, sub_eq_zero,
      Int.diagFinTwoSubmodule, Submodule.mem_span_singleton]
    exact ⟨fun hx ↦ ⟨x 0, by ext i; fin_cases i <;> simp [hx]⟩, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
  have hquot_tf : IsAddTorsionFree ((Fin 2 →₀ ℤ) ⧸ Int.diagFinTwoSubmodule) := by
    let emb : ((Fin 2 →₀ ℤ) ⧸ Int.diagFinTwoSubmodule) →ₗ[ℤ] ℤ :=
      Submodule.liftQ Int.diagFinTwoSubmodule δ (by rw [← hker])
    have hemb_inj : Function.Injective emb := by
      rw [_root_.injective_iff_map_eq_zero]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hx_ker : x ∈ LinearMap.ker δ := hq
      rw [hker] at hx_ker
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx_ker
    exact IsAddTorsionFree.of_injective_addMonoidHom emb.toAddMonoidHom hemb_inj
  let g : Fin 2 → Int.diagFinTwoSubmodule := ![⟨v, hv_mem⟩, (2 : ℤ) • ⟨v, hv_mem⟩]
  have hg : Submodule.span ℤ (Set.range g) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ -
    rw [Int.diagFinTwoSubmodule, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    have hcx : (⟨c • v, Int.diagFinTwoSubmodule.smul_mem c hv_mem⟩ : Int.diagFinTwoSubmodule) =
        c • g 0 := by ext i; simp [g, v]
    rw [hcx]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  exact ⟨⟨⟨⟨v, hv_mem⟩, 0, hv_ne⟩⟩, hquot_tf,
    Int.exists_fin_linearEquiv_of_isAddTorsionFree_quotient Int.diagFinTwoSubmodule ⟨g, hg⟩⟩

namespace LaurentPolynomial

/-- The $2$-generated ideal $(2, T(1) - 1)$ in `LaurentPolynomial ℤ`. -/
noncomputable def idealSpanTwoSubOne : Ideal (LaurentPolynomial ℤ) :=
  Ideal.span {(2 : LaurentPolynomial ℤ), LaurentPolynomial.T 1 - 1}

private noncomputable def evalOneRingHom (R : Type*) [CommRing R] : LaurentPolynomial R →+* R :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id R) 1 fun _ _ ↦ Commute.one_right _

private lemma evalOneRingHom_single {R : Type*} [CommRing R] (n : ℤ) (r : R) :
    evalOneRingHom R (AddMonoidAlgebra.single n r) = r := by
  rw [evalOneRingHom, AddMonoidAlgebra.liftNCRingHom_single]; simp

private lemma two_dvd_evalOne_of_mem {x : LaurentPolynomial ℤ} (hx : x ∈ idealSpanTwoSubOne) :
    (2 : ℤ) ∣ evalOneRingHom ℤ x := by
  rw [idealSpanTwoSubOne, Ideal.mem_span_pair] at hx
  rcases hx with ⟨a, b, rfl⟩
  have he2 : evalOneRingHom ℤ 2 = 2 := map_ofNat (evalOneRingHom ℤ) 2
  have heT : evalOneRingHom ℤ (LaurentPolynomial.T 1 - 1) = 0 := by
    rw [map_sub, map_one, LaurentPolynomial.T, evalOneRingHom_single, sub_self]
  simp [map_add, map_mul, he2, heT]

/-- `idealSpanTwoSubOne` is generated by $2$ elements over `LaurentPolynomial ℤ`. -/
theorem idealSpanTwoSubOne_fg_two :
    ∃ g : Fin 2 → idealSpanTwoSubOne,
      Submodule.span (LaurentPolynomial ℤ) (Set.range g) = ⊤ := by
  let u : idealSpanTwoSubOne := ⟨2, Ideal.subset_span (by simp)⟩
  let v : idealSpanTwoSubOne := ⟨LaurentPolynomial.T 1 - 1, Ideal.subset_span (by simp)⟩
  refine ⟨![u, v], eq_top_iff.mpr ?_⟩
  rintro ⟨x, hx⟩ -
  rw [idealSpanTwoSubOne, Ideal.mem_span_pair] at hx
  rcases hx with ⟨a, b, rfl⟩
  have hsum : (⟨a * 2 + b * (LaurentPolynomial.T 1 - 1),
      Ideal.add_mem _ (Ideal.mul_mem_left _ a (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ b (Ideal.subset_span (by simp)))⟩ : idealSpanTwoSubOne) =
      a • u + b • v := by ext n; simp [u, v, smul_eq_mul]
  rw [hsum]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))

/-- The quotient `LaurentPolynomial ℤ ⧸ idealSpanTwoSubOne` has nontrivial $2$-torsion and is
therefore not torsion-free as an abelian group. -/
theorem idealSpanTwoSubOne_not_isAddTorsionFree_quotient :
    ¬ IsAddTorsionFree (LaurentPolynomial ℤ ⧸ idealSpanTwoSubOne) := by
  intro htf
  let q1 : LaurentPolynomial ℤ ⧸ idealSpanTwoSubOne := Submodule.Quotient.mk 1
  have h2q1 : (2 : ℕ) • q1 = 0 := by
    change Submodule.Quotient.mk ((2 : ℕ) • (1 : LaurentPolynomial ℤ)) = 0
    rw [nsmul_one]; exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (by simp))
  have hq1_zero : q1 = 0 :=
    (@IsAddTorsionFree.hasUniqueDiv _ _ htf).nsmul_right_injective (by decide : (2 : ℕ) ≠ 0)
      (h2q1.trans (smul_zero 2).symm)
  have hdvd : (2 : ℤ) ∣ evalOneRingHom ℤ 1 :=
    two_dvd_evalOne_of_mem ((Submodule.Quotient.mk_eq_zero _).mp hq1_zero)
  rw [map_one] at hdvd; norm_num at hdvd

/-- The ideal $(2, T(1) - 1)$ in `LaurentPolynomial ℤ` is not principal. -/
theorem idealSpanTwoSubOne_not_principal (g : LaurentPolynomial ℤ) :
    idealSpanTwoSubOne ≠ Ideal.span {g} := by
  intro hEq
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp
    (show (2 : LaurentPolynomial ℤ) ∈ Ideal.span {g} from hEq ▸ Ideal.subset_span (by simp))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
    (show LaurentPolynomial.T 1 - 1 ∈ Ideal.span {g} from hEq ▸ Ideal.subset_span (by simp))
  let φ₂ : LaurentPolynomial ℤ →+* LaurentPolynomial (ZMod 2) :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod 2))
  have hφ₂_2 : φ₂ 2 = 0 := by
    rw [map_ofNat, ← map_ofNat (LaurentPolynomial.C (R := ZMod 2)) 2,
      show (2 : ZMod 2) = 0 by decide, map_zero]
  have hprod0 : φ₂ g * φ₂ a = 0 := by rw [← map_mul, ← ha, hφ₂_2]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases mul_eq_zero.mp hprod0 with hg0 | ha0
  · have hT0 : φ₂ (LaurentPolynomial.T 1 - 1) = 0 := by rw [hc, map_mul, hg0, zero_mul]
    have hT_map : φ₂ (LaurentPolynomial.T 1 - 1) = LaurentPolynomial.T 1 - 1 := by
      rw [map_sub, map_one, LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]; rfl
    rw [hT_map] at hT0
    have h1 : (1 : LaurentPolynomial (ZMod 2)).coeff 1 = 0 := by
      rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]; simp
    have hcoeff1 := congr_arg (fun f : LaurentPolynomial (ZMod 2) ↦ f.coeff 1) hT0
    simp [h1] at hcoeff1
  · have heval_comp : (Int.castRingHom (ZMod 2)).comp (evalOneRingHom ℤ) =
        (evalOneRingHom (ZMod 2)).comp φ₂ :=
      AddMonoidAlgebra.ringHom_ext
        (fun r ↦ by simp only [RingHom.comp_apply, evalOneRingHom_single, φ₂,
          AddMonoidAlgebra.mapRingHom_single])
        (fun m ↦ by simp only [RingHom.comp_apply, evalOneRingHom_single, φ₂,
          AddMonoidAlgebra.mapRingHom_single, map_one])
    have hea_mod : ((evalOneRingHom ℤ a : ℤ) : ZMod 2) = 0 := by
      simpa [ha0] using RingHom.congr_fun heval_comp a
    have hea_even : (2 : ℤ) ∣ evalOneRingHom ℤ a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (evalOneRingHom ℤ a) 2).mp hea_mod
    have heg_even : (2 : ℤ) ∣ evalOneRingHom ℤ g :=
      two_dvd_evalOne_of_mem (hEq ▸ Ideal.subset_span rfl)
    have h4_dvd : (4 : ℤ) ∣ evalOneRingHom ℤ 2 := by
      rw [ha, map_mul]
      rcases heg_even with ⟨u, hu⟩; rcases hea_even with ⟨v, hv⟩
      exact ⟨u * v, by rw [hu, hv]; ring⟩
    rw [map_ofNat] at h4_dvd; norm_num at h4_dvd

/-- **Sharpness counterexample**: the $2$-generated, additively torsion-free ideal $(2, T(1) - 1)$
in `LaurentPolynomial ℤ` is not a free module over `LaurentPolynomial ℤ`, witnessing the necessity
of the torsion-free quotient hypothesis in
`Submodule.exists_fin_linearEquiv_of_bass_local_global`. -/
theorem not_free_idealSpanTwoSubOne :
    ¬ Module.Free (LaurentPolynomial ℤ) idealSpanTwoSubOne := by
  intro hfree
  let b := Module.Free.chooseBasis (LaurentPolynomial ℤ) idealSpanTwoSubOne
  let κ := Module.Free.ChooseBasisIndex (LaurentPolynomial ℤ) idealSpanTwoSubOne
  have h2_ne : (⟨2, Ideal.subset_span (by simp)⟩ : idealSpanTwoSubOne) ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun f : LaurentPolynomial ℤ ↦ f.coeff 0) (congr_arg Subtype.val h0)
    simp at this
  have hκ_nonempty : Nonempty κ := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact h2_ne (b.repr.injective (Subsingleton.elim _ _))
  obtain ⟨i₀⟩ := hκ_nonempty
  have hκ_sub : Subsingleton κ := ⟨fun i j ↦ by
    by_contra hij
    let x : LaurentPolynomial ℤ := (b i).1
    let y : LaurentPolynomial ℤ := (b j).1
    have hy_ne : y ≠ 0 := Subtype.coe_ne_coe.mpr (b.ne_zero j)
    have hrel : y • b i + (-x) • b j = 0 := Subtype.ext (by change y * x + -x * y = 0; ring)
    let f : κ →₀ LaurentPolynomial ℤ := Finsupp.single i y + Finsupp.single j (-x)
    have hf0 : Finsupp.linearCombination (LaurentPolynomial ℤ) b f =
        Finsupp.linearCombination (LaurentPolynomial ℤ) b 0 := by
      rw [map_zero]; simpa [f, map_add, Finsupp.linearCombination_single] using hrel
    have hy0 : y = 0 := by
      simpa [f, hij] using congr_arg (fun q : κ →₀ LaurentPolynomial ℤ ↦ q i)
        (b.linearIndependent hf0)
    exact hy_ne hy0⟩
  have : Fintype κ := Fintype.ofSubsingleton i₀
  refine idealSpanTwoSubOne_not_principal (b i₀).1 ?_
  ext x; constructor
  · intro hx
    let c := b.repr ⟨x, hx⟩ i₀
    have hrepr : (⟨x, hx⟩ : idealSpanTwoSubOne) = c • b i₀ := by
      have hsum := (b.sum_repr ⟨x, hx⟩).symm
      rwa [Fintype.sum_subsingleton _ i₀] at hsum
    exact Ideal.mem_span_singleton.mpr ⟨c, by simpa [mul_comm] using congr_arg Subtype.val hrepr⟩
  · intro hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact Ideal.mul_mem_right c _ (b i₀).2

end LaurentPolynomial

end Witnesses

end PaperLib
