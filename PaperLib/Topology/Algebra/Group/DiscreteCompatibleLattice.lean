module

public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
public import PaperLib.Topology.Algebra.Group.BohrTopology
public import PaperLib.Topology.Algebra.Group.LocallyQuasiConvex
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.SetTheory.Cardinal.IndependentFamily
import PaperLib.Topology.Algebra.Group.DiscreteReduction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Ultrafilter

/-!
# Compatible Locally Quasi-Convex Topologies on Infinite-Rank Discrete Abelian Groups

This module formalizes the cardinal rank of an abelian group, extracts an independent family of
infinite-order and prime-order cyclic summands establishing `#D ≤ max ℵ₀ (cardinalRank D)`, and
proves the Außenhofer–Dikranjan–Martín-Peinador (2015, Thm. 4.5) embedding theorem using
`TopologicalAddGroup.uniformCharTopology`: for any discrete abelian group `D` of infinite rank
(in particular, any uncountable discrete abelian group), the power set of a set of size `2 ^ #D`
order-embeds into `CompatibleQuasiConvexTopology D`, yielding
`#(CompatibleQuasiConvexTopology D) = 2 ^ (2 ^ #D)` and
`Order.cardinalWidth (CompatibleQuasiConvexTopology D) = 2 ^ (2 ^ #D)`.

## Main declarations

* `AddCommGroup.cardinalRank`, `AddCommGroup.HasInfiniteRank`: cardinal Prüfer/total rank
  $\dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} D) +
  \sum_{p \in \mathbb{P}} \dim_{\mathbb{F}_p}(D[p])$ and infinite-rank predicate.
* `AddCommGroup.ratTensorTorsionQuotientEquiv`, `AddCommGroup.ratTensorEquivLocalizedModule`:
  canonical $\mathbb{Q}$-linear isomorphisms identifying $\mathbb{Q} \otimes_{\mathbb{Z}} D$
  with $\mathbb{Q} \otimes_{\mathbb{Z}} (D / T(D))$ and the localization
  $(\mathbb{Z} \setminus \{0\})^{-1}(D / T(D))$.
* `AddCommGroup.rankBasisSumHom`, `AddCommGroup.rankBasisSumHom_injective`,
  `AddCommGroup.card_le_max_aleph0_cardinalRank`, `AddCommGroup.hasInfiniteRank_of_uncountable`,
  `AddCommGroup.exists_cyclic_directSum_embedding_of_hasInfiniteRank`: injective direct-sum
  embedding of free and prime-cyclic bases, group cardinality bound, uncountable infinite rank,
  and cyclic-order independent generators.
* `TopologicalAddGroup.exists_orderEmbedding_pow_of_hasInfiniteRank`,
  `TopologicalAddGroup.card_compatible_of_hasInfiniteRank`,
  `TopologicalAddGroup.cardinalWidth_compatible_of_hasInfiniteRank`,
  `TopologicalAddGroup.card_compatible_of_uncountable`,
  `TopologicalAddGroup.cardinalWidth_compatible_of_uncountable`: full order-embedding,
  cardinality, and cardinal width theorems for infinite-rank and uncountable discrete groups.
* `AddCommGroup.hasInfiniteRank_finsupp_nat_int`, `AddCommGroup.not_hasInfiniteRank_int`,
  `TopologicalAddGroup.card_compatible_finsupp_nat_int`: positive and negative witnesses.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Cardinal DirectSum TensorProduct

universe u v

/-! ### Cardinal Rank, Rational Localization, and Cyclic Independence -/

namespace AddCommGroup

section CardinalRank

attribute [local instance] instModuleZModPSocle

/-- The **cardinal rank** of an abelian group `D`, defined as
`Module.rank ℚ (ℚ ⊗[ℤ] D) + ∑' p, Module.rank (ZMod p) (pSocle D p)`. -/
@[expose] def cardinalRank (D : Type u) [AddCommGroup D] : Cardinal.{u} :=
  Module.rank ℚ (TensorProduct ℤ ℚ D) +
    Cardinal.sum (fun p : Nat.Primes ↦ Module.rank (ZMod p.1) (pSocle D p.1))

/-- Definitional unfolding of `AddCommGroup.cardinalRank`. -/
theorem cardinalRank_def (D : Type u) [AddCommGroup D] :
    cardinalRank D =
      Module.rank ℚ (TensorProduct ℤ ℚ D) +
        Cardinal.sum (fun p : Nat.Primes ↦ Module.rank (ZMod p.1) (pSocle D p.1)) := rfl

/-- Predicate asserting that an abelian group `D` has infinite cardinal rank. -/
@[expose] def HasInfiniteRank (D : Type u) [AddCommGroup D] : Prop :=
  (ℵ₀ : Cardinal.{u}) ≤ cardinalRank D

/-- Definitional unfolding of `AddCommGroup.HasInfiniteRank`. -/
theorem hasInfiniteRank_def (D : Type u) [AddCommGroup D] :
    HasInfiniteRank D = ((ℵ₀ : Cardinal.{u}) ≤ cardinalRank D) := rfl

/-- Logical equivalence unfolding `AddCommGroup.HasInfiniteRank`. -/
@[simp, grind =]
theorem hasInfiniteRank_iff {D : Type u} [AddCommGroup D] :
    HasInfiniteRank D ↔ (ℵ₀ : Cardinal.{u}) ≤ cardinalRank D := Iff.rfl

private def addMonoidHomToZModLinearMap {n : ℕ} [NeZero n] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module (ZMod n) M] [Module (ZMod n) N]
    (f : M →+ N) : M →ₗ[ZMod n] N where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by
    have hc : ((c.val : ℕ) : ZMod n) = c := ZMod.natCast_zmod_val c
    simp only [RingHom.id_apply]
    rw [← hc, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private def pSocleLinearEquivOfAddEquiv {D E : Type*} [AddCommGroup D] [AddCommGroup E]
    (e : D ≃+ E) (p : Nat.Primes) : pSocle D p.1 ≃ₗ[ZMod p.1] pSocle E p.1 :=
  have _ : Fact p.1.Prime := ⟨p.2⟩
  let f : pSocle D p.1 →+ pSocle E p.1 :=
    { toFun := fun x ↦ ⟨e x.1, by
        have hx : p.1 • x.1 = 0 := x.2
        rw [mem_pSocle_iff, ← map_nsmul, hx, map_zero]⟩
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
  let g : pSocle E p.1 →+ pSocle D p.1 :=
    { toFun := fun y ↦ ⟨e.symm y.1, by
        have hy : p.1 • y.1 = 0 := y.2
        rw [mem_pSocle_iff, ← map_nsmul, hy, map_zero]⟩
      map_zero' := Subtype.ext (map_zero e.symm)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e.symm _ _) }
  LinearEquiv.ofLinearMap (addMonoidHomToZModLinearMap f) (addMonoidHomToZModLinearMap g)
    (LinearMap.ext fun y ↦ Subtype.ext (e.apply_symm_apply y.1))
    (LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x.1))

/-- `AddCommGroup.cardinalRank` is invariant under additive group isomorphisms. -/
theorem cardinalRank_congr {D E : Type u} [AddCommGroup D] [AddCommGroup E] (e : D ≃+ E) :
    cardinalRank D = cardinalRank E := by
  rw [cardinalRank_def, cardinalRank_def]
  have h0 : Module.rank ℚ (TensorProduct ℤ ℚ D) = Module.rank ℚ (TensorProduct ℤ ℚ E) :=
    LinearEquiv.rank_eq
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) e.toIntLinearEquiv)
  have hp : ∀ p : Nat.Primes,
      Module.rank (ZMod p.1) (pSocle D p.1) = Module.rank (ZMod p.1) (pSocle E p.1) :=
    fun p ↦ LinearEquiv.rank_eq (pSocleLinearEquivOfAddEquiv e p)
  simp_rw [h0, hp]

/-- `AddCommGroup.HasInfiniteRank` is invariant under additive group isomorphisms. -/
theorem hasInfiniteRank_congr {D E : Type u} [AddCommGroup D] [AddCommGroup E] (e : D ≃+ E) :
    HasInfiniteRank D ↔ HasInfiniteRank E := by
  simp only [hasInfiniteRank_iff, cardinalRank_congr e]

end CardinalRank

section LocalizedRat

/-- Canonical `ℚ`-module structure on `LocalizedModule (nonZeroDivisors ℤ) M` arising from
`IsFractionRing ℤ ℚ`. -/
@[expose, instance_reducible]
def instModuleRatLocalizedModule (M : Type u) [AddCommGroup M] :
    Module ℚ (LocalizedModule (nonZeroDivisors ℤ) M) :=
  LocalizedModule.moduleOfIsLocalization (R := ℤ) (S := nonZeroDivisors ℤ) (M := M) (T := ℚ)

private lemma instIsScalarTowerIntRatLocalizedModule (M : Type u) [AddCommGroup M] :
    @IsScalarTower ℤ ℚ (LocalizedModule (nonZeroDivisors ℤ) M) _
      (instModuleRatLocalizedModule M).toSMul _ :=
  let _ := instModuleRatLocalizedModule M
  { smul_assoc := fun r q x ↦ by
      change (r • q) • x = r • (q • x)
      rw [zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul] }

attribute [local instance] instModuleRatLocalizedModule instIsScalarTowerIntRatLocalizedModule

private lemma tmul_eq_zero_of_mem_torsion {D : Type u} [AddCommGroup D] {d : D}
    (hd : d ∈ torsion D) (q : ℚ) : q ⊗ₜ[ℤ] d = 0 := by
  obtain ⟨n, hn_pos, hnd⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((mem_torsion d).mp hd)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  calc q ⊗ₜ[ℤ] d = ((q / (n : ℚ)) * (n : ℚ)) ⊗ₜ[ℤ] d := by rw [div_mul_cancel₀ q hn_ne]
    _ = ((n : ℤ) • (q / (n : ℚ))) ⊗ₜ[ℤ] d := by simp [zsmul_eq_mul, mul_comm]
    _ = (q / (n : ℚ)) ⊗ₜ[ℤ] ((n : ℤ) • d) := TensorProduct.smul_tmul (n : ℤ) _ d
    _ = 0 := by rw [natCast_zsmul, hnd, TensorProduct.tmul_zero]

/-- Canonical $\mathbb{Q}$-linear isomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} D \simeq_{\mathbb{Q}}
\mathbb{Q} \otimes_{\mathbb{Z}} (D / T(D))$. -/
def ratTensorTorsionQuotientEquiv (D : Type u) [AddCommGroup D] :
    TensorProduct ℤ ℚ D ≃ₗ[ℚ] TensorProduct ℤ ℚ (D ⧸ torsion D) :=
  let mkZ : D →ₗ[ℤ] (D ⧸ torsion D) := (QuotientAddGroup.mk' (torsion D)).toIntLinearMap
  let toQuot : TensorProduct ℤ ℚ D →ₗ[ℚ] TensorProduct ℤ ℚ (D ⧸ torsion D) :=
    TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ mkZ
  let baseHom : D →+ TensorProduct ℤ ℚ D :=
    { toFun := fun d ↦ (1 : ℚ) ⊗ₜ[ℤ] d
      map_zero' := by simp
      map_add' := fun _ _ ↦ TensorProduct.tmul_add (1 : ℚ) _ _ }
  let qHom : (D ⧸ torsion D) →+ TensorProduct ℤ ℚ D :=
    QuotientAddGroup.lift (torsion D) baseHom fun d hd ↦ tmul_eq_zero_of_mem_torsion hd 1
  let bil : ℚ →ₗ[ℚ] (D ⧸ torsion D) →ₗ[ℤ] TensorProduct ℤ ℚ D :=
    { toFun := fun q ↦
        { toFun := fun x ↦ q • qHom x
          map_add' := fun x y ↦ by rw [map_add, smul_add]
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply, map_zsmul]
            exact (smul_comm r q (qHom x)).symm }
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun x ↦ add_smul q₁ q₂ (qHom x)
      map_smul' := fun r q ↦ LinearMap.ext fun x ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
          LinearMap.smul_apply]
        exact mul_smul r q (qHom x) }
  let fromQuot : TensorProduct ℤ ℚ (D ⧸ torsion D) →ₗ[ℚ] TensorProduct ℤ ℚ D :=
    TensorProduct.AlgebraTensorModule.lift bil
  LinearEquiv.ofLinearMap toQuot fromQuot
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul q x =>
        obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective x
        change toQuot (fromQuot (q ⊗ₜ[ℤ] QuotientAddGroup.mk d)) =
          q ⊗ₜ[ℤ] QuotientAddGroup.mk d
        have h1 : fromQuot (q ⊗ₜ[ℤ] QuotientAddGroup.mk d) = q ⊗ₜ[ℤ] d := by
          change q • ((1 : ℚ) ⊗ₜ[ℤ] d) = q ⊗ₜ[ℤ] d
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1]
        exact TensorProduct.AlgebraTensorModule.lTensor_tmul mkZ q d)
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul q d =>
        change fromQuot (toQuot (q ⊗ₜ[ℤ] d)) = q ⊗ₜ[ℤ] d
        rw [TensorProduct.AlgebraTensorModule.lTensor_tmul]
        change q • ((1 : ℚ) ⊗ₜ[ℤ] d) = q ⊗ₜ[ℤ] d
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])

/-- Canonical $\mathbb{Q}$-linear isomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} (D / T(D)) \simeq_{\mathbb{Q}}
(\mathbb{Z} \setminus \{0\})^{-1}(D / T(D))$. -/
def ratTensorEquivLocalizedModule (D : Type u) [AddCommGroup D] :
    TensorProduct ℤ ℚ (D ⧸ torsion D) ≃ₗ[ℚ]
      LocalizedModule (nonZeroDivisors ℤ) (D ⧸ torsion D) :=
  let M := D ⧸ torsion D
  let toLoc : TensorProduct ℤ ℚ M →ₗ[ℚ] LocalizedModule (nonZeroDivisors ℤ) M :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun q ↦
          { toFun := fun m ↦ q • LocalizedModule.mk m 1
            map_add' := fun m₁ m₂ ↦ by
              have hmk : LocalizedModule.mk (m₁ + m₂) (1 : nonZeroDivisors ℤ) =
                  LocalizedModule.mk m₁ 1 + LocalizedModule.mk m₂ 1 := by
                rw [LocalizedModule.mk_add_mk, one_smul, one_smul, one_mul]
              rw [hmk, smul_add]
            map_smul' := fun r m ↦ by
              change q • LocalizedModule.mk (r • m) (1 : nonZeroDivisors ℤ) =
                r • (q • LocalizedModule.mk m (1 : nonZeroDivisors ℤ))
              have hL : LocalizedModule.mk (r • m) (1 : nonZeroDivisors ℤ) =
                  (r : ℚ) • LocalizedModule.mk m (1 : nonZeroDivisors ℤ) := by
                rw [← eq_intCast (algebraMap ℤ ℚ) r,
                  ← IsLocalization.mk'_one (M := nonZeroDivisors ℤ) ℚ r,
                  LocalizedModule.mk'_smul_mk, one_mul]
              rw [hL, ← Int.cast_smul_eq_zsmul ℚ r, smul_smul, smul_smul, mul_comm] }
        map_add' := fun q₁ q₂ ↦ LinearMap.ext fun m ↦
          add_smul q₁ q₂ (LocalizedModule.mk m (1 : nonZeroDivisors ℤ))
        map_smul' := fun r q ↦ LinearMap.ext fun m ↦
          mul_smul r q (LocalizedModule.mk m (1 : nonZeroDivisors ℤ)) }
  let hdiv : ∀ (k : ℚ), k ≠ 0 → ∀ a b : TensorProduct ℤ ℚ M, k • a = k • b → a = b :=
    fun k hk a b hab ↦ by simpa only [inv_smul_smul₀ hk] using congrArg (k⁻¹ • ·) hab
  let hscale : ∀ (k : ℤ) (m : M), ((k : ℚ) ⊗ₜ[ℤ] m : TensorProduct ℤ ℚ M) =
      (1 : ℚ) ⊗ₜ[ℤ] (k • m) := fun k m ↦ by
    rw [← zsmul_one k, TensorProduct.smul_tmul]
  let nzNe : ∀ s : nonZeroDivisors ℤ, ((s : ℤ) : ℚ) ≠ 0 := fun s ↦
    Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
  let fromLocFun : LocalizedModule (nonZeroDivisors ℤ) M → TensorProduct ℤ ℚ M :=
    fun x ↦ x.liftOn (fun p ↦ (((p.2 : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] p.1) (by
      rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ ⟨c, hc⟩
      dsimp only [Submonoid.smul_def] at hc
      let den : ℚ := ((c : ℤ) : ℚ) * ((s₁ : ℤ) : ℚ) * ((s₂ : ℤ) : ℚ)
      refine hdiv den (mul_ne_zero (mul_ne_zero (nzNe c) (nzNe s₁)) (nzNe s₂)) _ _ ?_
      have hL : den • ((((s₁ : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] m₁) =
          (1 : ℚ) ⊗ₜ[ℤ] ((c : ℤ) • (s₂ : ℤ) • m₁) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul,
          show den * ((s₁ : ℤ) : ℚ)⁻¹ = (((c : ℤ) * (s₂ : ℤ) : ℤ) : ℚ) from by
            dsimp [den]; push_cast; field_simp [nzNe s₁],
          hscale, mul_smul]
      have hR : den • ((((s₂ : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] m₂) =
          (1 : ℚ) ⊗ₜ[ℤ] ((c : ℤ) • (s₁ : ℤ) • m₂) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul,
          show den * ((s₂ : ℤ) : ℚ)⁻¹ = (((c : ℤ) * (s₁ : ℤ) : ℤ) : ℚ) from by
            dsimp [den]; push_cast; field_simp [nzNe s₂],
          hscale, mul_smul]
      exact hL.trans (congrArg ((1 : ℚ) ⊗ₜ[ℤ] ·) hc) |>.trans hR.symm)
  let fromLoc : LocalizedModule (nonZeroDivisors ℤ) M →ₗ[ℚ] TensorProduct ℤ ℚ M :=
    { toFun := fromLocFun
      map_add' := fun x y ↦ by
        induction x using LocalizedModule.induction_on with
        | h m₁ s₁ =>
          induction y using LocalizedModule.induction_on with
          | h m₂ s₂ =>
            rw [LocalizedModule.mk_add_mk]
            change (((((s₁ * s₂ : nonZeroDivisors ℤ) : ℤ) : ℚ))⁻¹) ⊗ₜ[ℤ] (s₂ • m₁ + s₁ • m₂) =
              (((s₁ : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] m₁ + (((s₂ : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] m₂
            let den : ℚ := ((s₁ : ℤ) : ℚ) * ((s₂ : ℤ) : ℚ)
            refine hdiv den (mul_ne_zero (nzNe s₁) (nzNe s₂)) _ _ ?_
            have hL : den • (((((s₁ * s₂ : nonZeroDivisors ℤ) : ℤ) : ℚ))⁻¹ ⊗ₜ[ℤ]
                (s₂ • m₁ + s₁ • m₂)) = (1 : ℚ) ⊗ₜ[ℤ] (s₂ • m₁ + s₁ • m₂) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, Submonoid.coe_mul, Int.cast_mul]
              exact congrArg (· ⊗ₜ[ℤ] _) (mul_inv_cancel₀ (mul_ne_zero (nzNe s₁) (nzNe s₂)))
            have hR : den • ((((s₁ : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] m₁ + (((s₂ : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] m₂) =
                (1 : ℚ) ⊗ₜ[ℤ] (s₂ • m₁ + s₁ • m₂) := by
              rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
                smul_eq_mul, smul_eq_mul,
                show den * ((s₁ : ℤ) : ℚ)⁻¹ = ((s₂ : ℤ) : ℚ) from by
                  dsimp [den]; field_simp [nzNe s₁],
                show den * ((s₂ : ℤ) : ℚ)⁻¹ = ((s₁ : ℤ) : ℚ) from by
                  dsimp [den]; field_simp [nzNe s₂],
                hscale, hscale, ← TensorProduct.tmul_add]
              rfl
            exact hL.trans hR.symm
      map_smul' := fun q x ↦ by
        induction x using LocalizedModule.induction_on with
        | h m s =>
          have hsec := IsLocalization.mk'_sec (M := nonZeroDivisors ℤ) ℚ q
          rcases hpat : IsLocalization.sec (nonZeroDivisors ℤ) q with ⟨a, t⟩
          rw [hpat] at hsec
          change fromLocFun (q • LocalizedModule.mk m s) = q • ((((s : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] m)
          rw [← hsec, LocalizedModule.mk'_smul_mk]
          change (((((t * s : nonZeroDivisors ℤ) : ℤ) : ℚ))⁻¹) ⊗ₜ[ℤ] (a • m) =
            IsLocalization.mk' ℚ a t • ((((s : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] m)
          let den : ℚ := ((t : ℤ) : ℚ) * ((s : ℤ) : ℚ)
          refine hdiv den (mul_ne_zero (nzNe t) (nzNe s)) _ _ ?_
          have hL : den • (((((t * s : nonZeroDivisors ℤ) : ℤ) : ℚ))⁻¹) ⊗ₜ[ℤ] (a • m) =
              (a : ℚ) ⊗ₜ[ℤ] m := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, Submonoid.coe_mul, Int.cast_mul,
              mul_inv_cancel₀ (mul_ne_zero (nzNe t) (nzNe s)), ← hscale]
          have hR : den • (IsLocalization.mk' ℚ a t • ((((s : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] m)) =
              (a : ℚ) ⊗ₜ[ℤ] m := by
            have hq : ((t : ℤ) : ℚ) * IsLocalization.mk' ℚ a t = (a : ℚ) := by
              simpa [eq_intCast] using IsLocalization.mk'_spec' ℚ a t
            rw [smul_smul, TensorProduct.smul_tmul', smul_eq_mul,
              show den * IsLocalization.mk' ℚ a t * ((s : ℤ) : ℚ)⁻¹ = (a : ℚ) from by
                dsimp [den]
                rw [mul_assoc ((t : ℤ) : ℚ) ((s : ℤ) : ℚ), mul_comm ((s : ℤ) : ℚ),
                  ← mul_assoc ((t : ℤ) : ℚ), hq, mul_assoc, mul_inv_cancel₀ (nzNe s), mul_one]]
          exact hL.trans hR.symm }
  LinearEquiv.ofLinearMap toLoc fromLoc
    (LinearMap.ext fun x ↦ by
      induction x using LocalizedModule.induction_on with
      | h m s =>
        change ((s : ℤ) : ℚ)⁻¹ • LocalizedModule.mk m 1 = LocalizedModule.mk m s
        have hmul : ((s : ℤ) : ℚ) • LocalizedModule.mk m s = LocalizedModule.mk m 1 := by
          rw [← eq_intCast (algebraMap ℤ ℚ) (s : ℤ),
            ← IsLocalization.mk'_one (M := nonZeroDivisors ℤ) ℚ (s : ℤ),
            LocalizedModule.mk'_smul_mk, one_mul, ← Submonoid.smul_def, LocalizedModule.mk_cancel]
        rw [← hmul, inv_smul_smul₀ (nzNe s)])
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul q m =>
        change fromLoc (q • LocalizedModule.mk m 1) = q ⊗ₜ[ℤ] m
        rw [map_smul]
        change q • fromLocFun (LocalizedModule.mk m 1) = q ⊗ₜ[ℤ] m
        dsimp only [fromLocFun]
        rw [LocalizedModule.liftOn_mk]
        simp [TensorProduct.smul_tmul'])

/-- The canonical localization map from `D ⧸ torsion D` into
`LocalizedModule (nonZeroDivisors ℤ) (D ⧸ torsion D)` is injective. -/
theorem mkLinearMap_torsionQuotient_injective (D : Type u) [AddCommGroup D] :
    Injective (LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) (D ⧸ torsion D)) := by
  intro a b hab
  change LocalizedModule.mk a 1 = LocalizedModule.mk b 1 at hab
  rw [LocalizedModule.mk_eq] at hab
  obtain ⟨c, hc⟩ := hab
  simp only [one_smul, Submonoid.smul_def] at hc
  exact zsmul_right_injective (mem_nonZeroDivisors_iff_ne_zero.mp c.2) hc

end LocalizedRat

section RankBasis

attribute [local instance] instModuleZModPSocle
attribute [local instance] instModuleRatLocalizedModule instIsScalarTowerIntRatLocalizedModule

/-- Canonical index type of a `ℚ`-basis of
`LocalizedModule (nonZeroDivisors ℤ) (D ⧸ torsion D)`. -/
abbrev FreeRankBasisIndex (D : Type u) [AddCommGroup D] : Type u :=
  Module.Free.ChooseBasisIndex ℚ (LocalizedModule (nonZeroDivisors ℤ) (D ⧸ torsion D))

/-- Canonical index type of a `(ZMod p.1)`-basis of `pSocle D p.1`. -/
abbrev PSocleBasisIndex (D : Type u) [AddCommGroup D] (p : Nat.Primes) : Type u :=
  have : Fact p.1.Prime := ⟨p.2⟩
  Module.Free.ChooseBasisIndex (ZMod p.1) (pSocle D p.1)

/-- Combined index type `FreeRankBasisIndex D ⊕ Σ p : Nat.Primes, PSocleBasisIndex D p` for the
canonical independent family of `D`. -/
abbrev RankBasisIndex (D : Type u) [AddCommGroup D] : Type u :=
  FreeRankBasisIndex D ⊕ (Σ p : Nat.Primes, PSocleBasisIndex D p)

private lemma card_freeRankBasisIndex (D : Type u) [AddCommGroup D] :
    #(FreeRankBasisIndex D) = Module.rank ℚ (TensorProduct ℤ ℚ D) := by
  rw [← Module.Free.rank_eq_card_chooseBasisIndex,
    ← LinearEquiv.rank_eq (ratTensorEquivLocalizedModule D),
    ← LinearEquiv.rank_eq (ratTensorTorsionQuotientEquiv D)]

private lemma card_pSocleBasisIndex (D : Type u) [AddCommGroup D] (p : Nat.Primes) :
    #(PSocleBasisIndex D p) = Module.rank (ZMod p.1) (pSocle D p.1) := by
  have : Fact p.1.Prime := ⟨p.2⟩
  exact (Module.Free.rank_eq_card_chooseBasisIndex (ZMod p.1) (pSocle D p.1)).symm

/-- Cardinality of `RankBasisIndex D` equals `cardinalRank D`. -/
theorem card_rankBasisIndex (D : Type u) [AddCommGroup D] :
    #(RankBasisIndex D) = cardinalRank D := by
  rw [RankBasisIndex, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
    card_freeRankBasisIndex, Cardinal.mk_sigma, cardinalRank_def]
  congr 1
  exact congrArg Cardinal.sum (funext (card_pSocleBasisIndex D))

private lemma exists_mk_eq_localizedModule {M : Type u} [AddCommGroup M]
    (v : LocalizedModule (nonZeroDivisors ℤ) M) :
    ∃ p : M × nonZeroDivisors ℤ, LocalizedModule.mk p.1 p.2 = v := by
  induction v using LocalizedModule.induction_on with
  | h m s => exact ⟨(m, s), rfl⟩

private def freeBasisPair (D : Type u) [AddCommGroup D] (b : FreeRankBasisIndex D) :
    (D ⧸ torsion D) × nonZeroDivisors ℤ :=
  (exists_mk_eq_localizedModule
    (Module.Free.chooseBasis ℚ (LocalizedModule (nonZeroDivisors ℤ) (D ⧸ torsion D)) b)).choose

private def freeBasisQuot (D : Type u) [AddCommGroup D] (b : FreeRankBasisIndex D) :
    D ⧸ torsion D :=
  (freeBasisPair D b).1

private def freeBasisDenom (D : Type u) [AddCommGroup D] (b : FreeRankBasisIndex D) :
    nonZeroDivisors ℤ :=
  (freeBasisPair D b).2

private lemma freeBasisDenom_smul (D : Type u) [AddCommGroup D] (b : FreeRankBasisIndex D) :
    ((freeBasisDenom D b : ℤ) : ℚ) •
        Module.Free.chooseBasis ℚ (LocalizedModule (nonZeroDivisors ℤ) (D ⧸ torsion D)) b =
      LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) (D ⧸ torsion D) (freeBasisQuot D b) := by
  let v := Module.Free.chooseBasis ℚ (LocalizedModule (nonZeroDivisors ℤ) (D ⧸ torsion D)) b
  have hspec : LocalizedModule.mk (freeBasisQuot D b) (freeBasisDenom D b) = v :=
    (exists_mk_eq_localizedModule v).choose_spec
  let s : nonZeroDivisors ℤ := freeBasisDenom D b
  have hs : ((s : ℤ) : ℚ) = IsLocalization.mk' ℚ (s : ℤ) (1 : nonZeroDivisors ℤ) := by
    rw [IsLocalization.mk'_one, eq_intCast]
  change ((s : ℤ) : ℚ) • v = LocalizedModule.mk (freeBasisQuot D b) 1
  rw [← hspec, hs, LocalizedModule.mk'_smul_mk, one_mul, ← Submonoid.smul_def,
    LocalizedModule.mk_cancel]

private def freeBasisLift (D : Type u) [AddCommGroup D] (b : FreeRankBasisIndex D) : D :=
  (QuotientAddGroup.mk_surjective (freeBasisQuot D b)).choose

private lemma mk_freeBasisLift (D : Type u) [AddCommGroup D] (b : FreeRankBasisIndex D) :
    (QuotientAddGroup.mk (freeBasisLift D b) : D ⧸ torsion D) = freeBasisQuot D b :=
  (QuotientAddGroup.mk_surjective (freeBasisQuot D b)).choose_spec

private def pSocleBasisVec (D : Type u) [AddCommGroup D] (p : Nat.Primes)
    (j : PSocleBasisIndex D p) : pSocle D p.1 :=
  have : Fact p.1.Prime := ⟨p.2⟩
  Module.Free.chooseBasis (ZMod p.1) (pSocle D p.1) j

private lemma pSocle_le_primaryComponent (D : Type u) [AddCommGroup D] (p : Nat.Primes) :
    pSocle D p.1 ≤ primaryComponent D p.1 := fun _ hx ↦ ⟨1, by simpa using hx⟩

private def freeSumHom (D : Type u) [AddCommGroup D] : (FreeRankBasisIndex D →₀ ℤ) →+ D :=
  (Finsupp.linearCombination ℤ (freeBasisLift D)).toAddMonoidHom

private def pSocleDirectSumHom (D : Type u) [AddCommGroup D] :
    (⨁ p : Nat.Primes, PSocleBasisIndex D p →₀ ZMod p.1) →+ D :=
  let comp : ∀ p : Nat.Primes, (PSocleBasisIndex D p →₀ ZMod p.1) →+ primaryComponent D p.1 :=
    fun p ↦
      have : Fact p.1.Prime := ⟨p.2⟩
      let b := Module.Free.chooseBasis (ZMod p.1) (pSocle D p.1)
      (AddSubgroup.inclusion (pSocle_le_primaryComponent D p)).comp
        b.repr.symm.toAddEquiv.toAddMonoidHom
  (primaryDirectSumToAddCommGroup D).comp (DirectSum.map comp)

/-- Canonical summation homomorphism from the free and prime-socle direct sum into `D`. -/
def rankBasisSumHom (D : Type u) [AddCommGroup D] :
    (FreeRankBasisIndex D →₀ ℤ) × (⨁ p : Nat.Primes, PSocleBasisIndex D p →₀ ZMod p.1) →+ D :=
  (freeSumHom D).coprod (pSocleDirectSumHom D)

private lemma freeSumHom_eq_zero_of_mk_eq_zero (D : Type u) [AddCommGroup D]
    {f : FreeRankBasisIndex D →₀ ℤ}
    (hf : (QuotientAddGroup.mk (freeSumHom D f) : D ⧸ torsion D) = 0) : f = 0 := by
  let L := LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) (D ⧸ torsion D)
  let b₀ := Module.Free.chooseBasis ℚ (LocalizedModule (nonZeroDivisors ℤ) (D ⧸ torsion D))
  have hmk : L (QuotientAddGroup.mk (freeSumHom D f)) = 0 := by rw [hf, map_zero]
  have hsum :
      L (QuotientAddGroup.mk (freeSumHom D f)) =
        f.sum fun b c ↦ ((c : ℚ) * ((freeBasisDenom D b : ℤ) : ℚ)) • b₀ b := by
    change L (QuotientAddGroup.mk (Finsupp.linearCombination ℤ (freeBasisLift D) f)) = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    change L (QuotientAddGroup.mk' (torsion D) (∑ x ∈ f.support, f x • freeBasisLift D x)) = _
    simp only [map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change f b • L (QuotientAddGroup.mk (freeBasisLift D b)) = _
    rw [mk_freeBasisLift, ← freeBasisDenom_smul D b, ← Int.cast_smul_eq_zsmul ℚ, ← mul_smul]
  rw [hsum] at hmk
  have hlin := linearIndependent_iff'.mp b₀.linearIndependent f.support
    (fun b ↦ (f b : ℚ) * ((freeBasisDenom D b : ℤ) : ℚ)) hmk
  ext b
  by_cases hb : b ∈ f.support
  · have h0 := hlin b hb
    have hd : ((freeBasisDenom D b : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp (freeBasisDenom D b).2)
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hd)
  · exact Finsupp.notMem_support_iff.mp hb

private lemma pSocleDirectSumHom_mem_torsion (D : Type u) [AddCommGroup D]
    (g : ⨁ p : Nat.Primes, PSocleBasisIndex D p →₀ ZMod p.1) :
    pSocleDirectSumHom D g ∈ torsion D := by
  rw [← range_primaryDirectSumToAddCommGroup]
  exact ⟨_, rfl⟩

private lemma pSocleDirectSumHom_injective (D : Type u) [AddCommGroup D] :
    Injective (pSocleDirectSumHom D) := by
  refine (primaryDirectSumToAddCommGroup_injective D).comp ?_
  rw [DirectSum.map_injective]
  intro p
  have : Fact p.1.Prime := ⟨p.2⟩
  exact (AddSubgroup.inclusion_injective (pSocle_le_primaryComponent D p)).comp
    (Module.Free.chooseBasis (ZMod p.1) (pSocle D p.1)).repr.symm.injective

/-- The canonical summation map from the free and prime-socle basis sum into `D` is injective. -/
theorem rankBasisSumHom_injective (D : Type u) [AddCommGroup D] :
    Injective (rankBasisSumHom D) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, g⟩ hfg
  change freeSumHom D f + pSocleDirectSumHom D g = 0 at hfg
  have hq : (QuotientAddGroup.mk (freeSumHom D f) : D ⧸ torsion D) = 0 := by
    have hmem : pSocleDirectSumHom D g ∈ torsion D := pSocleDirectSumHom_mem_torsion D g
    have h1 : QuotientAddGroup.mk' (torsion D) (freeSumHom D f + pSocleDirectSumHom D g) = 0 := by
      rw [hfg, map_zero]
    have h2 : QuotientAddGroup.mk' (torsion D) (pSocleDirectSumHom D g) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hmem
    rw [map_add, h2, add_zero] at h1
    exact h1
  have hf0 : f = 0 := freeSumHom_eq_zero_of_mk_eq_zero D hq
  subst hf0
  rw [map_zero, zero_add] at hfg
  have hg0 : g = 0 := (injective_iff_map_eq_zero (pSocleDirectSumHom D)).mp
    (pSocleDirectSumHom_injective D) g hfg
  exact Prod.ext rfl hg0

end RankBasis

section CardinalBound

attribute [local instance] instModuleZModPSocle
attribute [local instance] instModuleRatLocalizedModule instIsScalarTowerIntRatLocalizedModule

private lemma mk_finset_le_max (α : Type u) : #(Finset α) ≤ max ℵ₀ #α := by
  cases finite_or_infinite α with
  | inl _ => exact (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).le.trans (le_max_left _ _)
  | inr _ => rw [Cardinal.mk_finset_of_infinite]; exact le_max_right _ _

private lemma mk_finsupp_le_max {α : Type u} {β : Type v} [Zero β] :
    #(α →₀ β) ≤ max (ℵ₀ : Cardinal.{max u v}) (Cardinal.lift.{v} #α * Cardinal.lift.{u} #β) := by
  classical
  let graph : (α →₀ β) → Finset (α × β) := fun f ↦ f.support.image fun a ↦ (a, f a)
  have hgraph : Injective graph := fun f g hfg ↦ by
    ext a
    by_cases ha : a ∈ f.support
    · have hmem : (a, f a) ∈ graph g := hfg ▸ Finset.mem_image_of_mem (fun x ↦ (x, f x)) ha
      rcases Finset.mem_image.mp hmem with ⟨a', _, heq⟩
      exact (Prod.mk.inj heq).2.symm ▸ (congrArg g (Prod.mk.inj heq).1)
    · have hna : a ∉ g.support := fun hga ↦ by
        have hmem : (a, g a) ∈ graph f :=
          hfg.symm ▸ Finset.mem_image_of_mem (fun x ↦ (x, g x)) hga
        rcases Finset.mem_image.mp hmem with ⟨a', ha', heq⟩
        exact ha ((Prod.mk.inj heq).1 ▸ ha')
      rw [Finsupp.notMem_support_iff.mp ha, Finsupp.notMem_support_iff.mp hna]
  calc #(α →₀ β) ≤ #(Finset (α × β)) := Cardinal.mk_le_of_injective hgraph
    _ ≤ max (ℵ₀ : Cardinal.{max u v}) #(α × β) := mk_finset_le_max (α × β)
    _ = max (ℵ₀ : Cardinal.{max u v}) (Cardinal.lift.{v} #α * Cardinal.lift.{u} #β) := by
      rw [Cardinal.mk_prod]

private lemma mk_finsupp_le_max_aleph0 {α : Type u} {β : Type 0} [Zero β] (hβ : #β ≤ ℵ₀) :
    #(α →₀ β) ≤ max ℵ₀ #α := by
  calc #(α →₀ β) ≤ max ℵ₀ (Cardinal.lift.{0} #α * Cardinal.lift.{u} #β) := mk_finsupp_le_max
    _ ≤ max ℵ₀ (#α * (ℵ₀ : Cardinal.{u})) := by
      rw [Cardinal.lift_uzero]
      refine max_le_max le_rfl (mul_le_mul' le_rfl ?_)
      simpa using Cardinal.lift_le.{u, 0}.mpr hβ
    _ ≤ max ℵ₀ (max ℵ₀ #α * max ℵ₀ #α) :=
      max_le_max le_rfl (mul_le_mul' (le_max_right _ _) (le_max_left _ _))
    _ = max ℵ₀ #α := by
      rw [Cardinal.mul_eq_self (le_max_left _ _), max_eq_right (le_max_left _ _)]

private lemma mk_directSum_le_max {ι : Type*} (A : ι → Type u)
    [∀ i, AddCommMonoid (A i)] :
    #(⨁ i, A i) ≤ max ℵ₀ #(Σ i, A i) := by
  classical
  let graph : (⨁ i, A i) → Finset (Σ i, A i) := fun x ↦ x.support.image fun i ↦ ⟨i, x i⟩
  have hgraph : Injective graph := fun x y hxy ↦ by
    refine DFinsupp.ext fun i ↦ ?_
    by_cases hi : i ∈ x.support
    · have hmem : (⟨i, x i⟩ : Σ j, A j) ∈ graph y :=
        hxy ▸ Finset.mem_image_of_mem (fun j ↦ (⟨j, x j⟩ : Σ k, A k)) hi
      rcases Finset.mem_image.mp hmem with ⟨j, _, heq⟩
      have hji : j = i := (Sigma.ext_iff.mp heq).1
      subst hji
      exact (eq_of_heq (Sigma.ext_iff.mp heq).2).symm
    · have hni : i ∉ y.support := fun hyi ↦ by
        have hmem : (⟨i, y i⟩ : Σ j, A j) ∈ graph x :=
          hxy.symm ▸ Finset.mem_image_of_mem (fun j ↦ (⟨j, y j⟩ : Σ k, A k)) hyi
        rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
        have hji : j = i := (Sigma.ext_iff.mp heq).1
        subst hji
        exact hi hj
      rw [not_ne_iff.mp (DFinsupp.mem_support_iff.not.mp hi),
        not_ne_iff.mp (DFinsupp.mem_support_iff.not.mp hni)]
  exact (Cardinal.mk_le_of_injective hgraph).trans (mk_finset_le_max (Σ i, A i))

private lemma mk_torsionQuotient_le (D : Type u) [AddCommGroup D] :
    #(D ⧸ torsion D) ≤ max ℵ₀ (cardinalRank D) := by
  let b₀ := Module.Free.chooseBasis ℚ (LocalizedModule (nonZeroDivisors ℤ) (D ⧸ torsion D))
  have hinj : Injective (b₀.repr.toAddEquiv.toAddMonoidHom.comp
      (LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) (D ⧸ torsion D)).toAddMonoidHom) :=
    b₀.repr.injective.comp (mkLinearMap_torsionQuotient_injective D)
  calc #(D ⧸ torsion D) ≤ #(FreeRankBasisIndex D →₀ ℚ) := Cardinal.mk_le_of_injective hinj
    _ ≤ max ℵ₀ #(FreeRankBasisIndex D) := mk_finsupp_le_max_aleph0 Cardinal.mk_le_aleph0
    _ ≤ max ℵ₀ (cardinalRank D) := by
      rw [card_freeRankBasisIndex, cardinalRank_def]
      exact max_le_max le_rfl (le_add_right le_rfl)

private lemma mk_pSocle_le (D : Type u) [AddCommGroup D] (p : Nat.Primes) :
    #(pSocle D p.1) ≤ max ℵ₀ (cardinalRank D) := by
  have : Fact p.1.Prime := ⟨p.2⟩
  let b := Module.Free.chooseBasis (ZMod p.1) (pSocle D p.1)
  have hz : #(ZMod p.1) ≤ ℵ₀ := (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).le
  calc #(pSocle D p.1) = #(PSocleBasisIndex D p →₀ ZMod p.1) := Cardinal.mk_congr b.repr.toEquiv
    _ ≤ max ℵ₀ #(PSocleBasisIndex D p) := mk_finsupp_le_max_aleph0 hz
    _ ≤ max ℵ₀ (cardinalRank D) := by
      rw [card_pSocleBasisIndex, cardinalRank_def]
      exact max_le_max le_rfl (le_trans (Cardinal.le_sum _ p) (le_add_left le_rfl))

private lemma mk_pPowerTorsion_le (D : Type u) [AddCommGroup D] (p : Nat.Primes) :
    ∀ k : ℕ, #{x : D // (p.1 ^ k) • x = 0} ≤ max ℵ₀ (cardinalRank D)
  | 0 => by
    have hsub : Subsingleton {x : D // (p.1 ^ 0) • x = 0} :=
      ⟨fun a b ↦ Subtype.ext (by simpa using a.2.trans b.2.symm)⟩
    exact (Cardinal.le_one_iff_subsingleton.mpr hsub).trans
      (Cardinal.one_lt_aleph0.le.trans (le_max_left _ _))
  | k + 1 => by
    let Tk := {x : D // (p.1 ^ k) • x = 0}
    let Tk1 := {x : D // (p.1 ^ (k + 1)) • x = 0}
    let mulP : Tk1 → Tk := fun x ↦ ⟨p.1 • x.1, by
      have hx : (p.1 ^ k * p.1) • x.1 = 0 := by rw [← pow_succ]; exact x.2
      rw [mul_nsmul'] at hx
      exact hx⟩
    have hsec : ∀ y : Tk, ∃ z : Tk1, (∃ w : Tk1, mulP w = y) → mulP z = y := fun y ↦ by
      by_cases h : ∃ w : Tk1, mulP w = y
      · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
      · exact ⟨⟨0, by simp⟩, fun hw ↦ (h hw).elim⟩
    let emb : Tk1 → Tk × pSocle D p.1 := fun x ↦
      (mulP x, ⟨x.1 - (hsec (mulP x)).choose.1, by
        rw [mem_pSocle_iff, nsmul_sub]
        have h1 : mulP (hsec (mulP x)).choose = mulP x :=
          (hsec (mulP x)).choose_spec ⟨x, rfl⟩
        have h2 : p.1 • (hsec (mulP x)).choose.1 = p.1 • x.1 := congrArg Subtype.val h1
        rw [h2, sub_self]⟩)
    have hemb : Injective emb := fun x₁ x₂ hx ↦ by
      have hfst : mulP x₁ = mulP x₂ := congrArg Prod.fst hx
      have hsnd : x₁.1 - (hsec (mulP x₁)).choose.1 = x₂.1 - (hsec (mulP x₂)).choose.1 :=
        congrArg (fun q ↦ q.2.1) hx
      rw [hfst] at hsnd
      have heq := congrArg (· + (hsec (mulP x₂)).choose.1) hsnd
      exact Subtype.ext (by simp only [sub_add_cancel] at heq; exact heq)
    calc #Tk1 ≤ #(Tk × pSocle D p.1) := Cardinal.mk_le_of_injective hemb
      _ = #Tk * #(pSocle D p.1) := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ max ℵ₀ (cardinalRank D) * max ℵ₀ (cardinalRank D) :=
        mul_le_mul' (mk_pPowerTorsion_le D p k) (mk_pSocle_le D p)
      _ = max ℵ₀ (cardinalRank D) := Cardinal.mul_eq_self (le_max_left _ _)

private lemma mk_primaryComponent_le (D : Type u) [AddCommGroup D] (p : Nat.Primes) :
    #(primaryComponent D p.1) ≤ max ℵ₀ (cardinalRank D) := by
  let f : primaryComponent D p.1 → Σ k : ℕ, {x : D // (p.1 ^ k) • x = 0} :=
    fun x ↦ ⟨x.2.choose, ⟨x.1, x.2.choose_spec⟩⟩
  have hf : Injective f := fun x y hxy ↦
    Subtype.ext (congrArg (fun s : Σ k : ℕ, {z : D // (p.1 ^ k) • z = 0} ↦ s.2.1) hxy)
  calc #(primaryComponent D p.1) ≤ #(Σ k : ℕ, {x : D // (p.1 ^ k) • x = 0}) :=
        Cardinal.mk_le_of_injective hf
    _ = Cardinal.sum (fun k : ℕ ↦ #{x : D // (p.1 ^ k) • x = 0}) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ℕ ↦ max ℵ₀ (cardinalRank D)) :=
      Cardinal.sum_le_sum _ _ (mk_pPowerTorsion_le D p)
    _ = ℵ₀ * max ℵ₀ (cardinalRank D) := by
      rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    _ = max ℵ₀ (cardinalRank D) :=
      Cardinal.mul_eq_right (le_max_left _ _) (le_max_left _ _) Cardinal.aleph0_ne_zero

private lemma mk_torsion_le (D : Type u) [AddCommGroup D] :
    #(torsion D) ≤ max ℵ₀ (cardinalRank D) := by
  classical
  have hsum : #(Σ p : Nat.Primes, primaryComponent D p.1) ≤ max ℵ₀ (cardinalRank D) := by
    calc #(Σ p : Nat.Primes, primaryComponent D p.1)
        = Cardinal.sum (fun p : Nat.Primes ↦ #(primaryComponent D p.1)) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : Nat.Primes ↦ max ℵ₀ (cardinalRank D)) :=
        Cardinal.sum_le_sum _ _ (mk_primaryComponent_le D)
      _ = Cardinal.lift.{u} #(Nat.Primes) * max ℵ₀ (cardinalRank D) := by
        rw [Cardinal.sum_const, Cardinal.lift_uzero]
      _ ≤ (ℵ₀ : Cardinal.{u}) * max ℵ₀ (cardinalRank D) := by
        refine mul_le_mul' ?_ le_rfl
        simp
      _ = max ℵ₀ (cardinalRank D) :=
        Cardinal.mul_eq_right (le_max_left _ _) (le_max_left _ _) Cardinal.aleph0_ne_zero
  calc #(torsion D) = #(⨁ p : Nat.Primes, primaryComponent D p.1) :=
        Cardinal.mk_congr (primaryDirectSumEquivTorsion D).symm.toEquiv
    _ ≤ max ℵ₀ #(Σ p : Nat.Primes, primaryComponent D p.1) :=
      mk_directSum_le_max (fun p : Nat.Primes ↦ primaryComponent D p.1)
    _ ≤ max ℵ₀ (max ℵ₀ (cardinalRank D)) := max_le_max le_rfl hsum
    _ = max ℵ₀ (cardinalRank D) := by rw [← max_assoc, max_self]

/-- **Cardinality bound by cardinal rank**: for every abelian group `D`,
`#D ≤ max ℵ₀ (cardinalRank D)`. -/
theorem card_le_max_aleph0_cardinalRank (D : Type u) [AddCommGroup D] :
    #D ≤ max ℵ₀ (cardinalRank D) := by
  let liftQ : (D ⧸ torsion D) → D := fun q ↦ (QuotientAddGroup.mk_surjective q).choose
  have hliftQ : ∀ q, (QuotientAddGroup.mk (liftQ q) : D ⧸ torsion D) = q :=
    fun q ↦ (QuotientAddGroup.mk_surjective q).choose_spec
  let emb : D → (torsion D) × (D ⧸ torsion D) := fun d ↦
    (⟨d - liftQ (QuotientAddGroup.mk d), (QuotientAddGroup.eq_zero_iff _).mp (by
      change QuotientAddGroup.mk' (torsion D) (d - liftQ (QuotientAddGroup.mk d)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (hliftQ _).symm)⟩, QuotientAddGroup.mk d)
  have hemb : Injective emb := fun d₁ d₂ h ↦ by
    have hq : (QuotientAddGroup.mk d₁ : D ⧸ torsion D) = QuotientAddGroup.mk d₂ :=
      congrArg Prod.snd h
    have ht : d₁ - liftQ (QuotientAddGroup.mk d₁) = d₂ - liftQ (QuotientAddGroup.mk d₂) :=
      congrArg (fun p ↦ p.1.1) h
    rw [hq] at ht
    have heq := congrArg (· + liftQ (QuotientAddGroup.mk d₂)) ht
    simp only [sub_add_cancel] at heq
    exact heq
  calc #D ≤ #((torsion D) × (D ⧸ torsion D)) := Cardinal.mk_le_of_injective hemb
    _ = #(torsion D) * #(D ⧸ torsion D) := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    _ ≤ max ℵ₀ (cardinalRank D) * max ℵ₀ (cardinalRank D) :=
      mul_le_mul' (mk_torsion_le D) (mk_torsionQuotient_le D)
    _ = max ℵ₀ (cardinalRank D) := Cardinal.mul_eq_self (le_max_left _ _)

/-- Every uncountable abelian group has infinite cardinal rank. -/
theorem hasInfiniteRank_of_uncountable (D : Type u) [AddCommGroup D] [Uncountable D] :
    HasInfiniteRank D := by
  by_contra hnot
  have hlt : cardinalRank D < ℵ₀ := lt_of_not_ge hnot
  have hle : #D ≤ (ℵ₀ : Cardinal.{u}) :=
    (card_le_max_aleph0_cardinalRank D).trans_eq (max_eq_left hlt.le)
  exact not_countable_iff.mpr ‹Uncountable D› (Cardinal.mk_le_aleph0_iff.mp hle)

/-- **Infinite-rank independent cyclic extraction**: if `D` has infinite cardinal rank, there
exists an infinite index type `ι : Type u` with `#ι = #D`, a family of orders `ord : ι → ℕ`
that are either `0` or prime, and generators `e : ι → D` satisfying `ord i • e i = 0` whose only
vanishing `ℤ`-linear combinations are coordinatewise multiples of `ord`. -/
theorem exists_cyclic_directSum_embedding_of_hasInfiniteRank {D : Type u} [AddCommGroup D]
    (hD : HasInfiniteRank D) :
    ∃ (ι : Type u) (ord : ι → ℕ) (e : ι → D),
      #ι = #D ∧ Infinite ι ∧
      (∀ i, ord i = 0 ∨ Nat.Prime (ord i)) ∧
      (∀ i, ord i • e i = 0) ∧
      (∀ f : ι →₀ ℤ, (f.sum fun i c ↦ c • e i) = 0 → ∀ i, (ord i : ℤ) ∣ f i) := by
  classical
  let ι := RankBasisIndex D
  let ord : ι → ℕ := Sum.elim (fun _ ↦ 0) (fun q ↦ q.1.1)
  let e : ι → D := Sum.elim (freeBasisLift D) (fun q ↦ (pSocleBasisVec D q.1 q.2).1)
  have hcard_le : #D ≤ #ι :=
    (card_le_max_aleph0_cardinalRank D).trans_eq (max_eq_right hD) |>.trans_eq
      (card_rankBasisIndex D).symm
  let singleEmb : ι →
      (FreeRankBasisIndex D →₀ ℤ) × (⨁ p : Nat.Primes, PSocleBasisIndex D p →₀ ZMod p.1) :=
    Sum.elim
      (fun b ↦ (Finsupp.single b 1, 0))
      (fun q ↦ (0, DirectSum.of (fun p : Nat.Primes ↦ PSocleBasisIndex D p →₀ ZMod p.1) q.1
        (Finsupp.single q.2 1)))
  have hsingleEmb : Injective singleEmb := by
    rintro (b₁ | ⟨p₁, j₁⟩) (b₂ | ⟨p₂, j₂⟩) h
    · have h1 : Finsupp.single b₁ (1 : ℤ) = Finsupp.single b₂ 1 := congrArg Prod.fst h
      exact congrArg Sum.inl ((Finsupp.single_left_inj (by norm_num : (1 : ℤ) ≠ 0)).mp h1)
    · have h1 : Finsupp.single b₁ (1 : ℤ) = 0 := congrArg Prod.fst h
      exact absurd (Finsupp.single_eq_zero.mp h1) one_ne_zero
    · have h1 : (0 : FreeRankBasisIndex D →₀ ℤ) = Finsupp.single b₂ 1 := congrArg Prod.fst h
      exact absurd (Finsupp.single_eq_zero.mp h1.symm) one_ne_zero
    · have h2 := congrArg Prod.snd h
      dsimp only [singleEmb, Sum.elim_inr] at h2
      have hp : p₁ = p₂ := by
        by_contra hne
        have hev := DFinsupp.ext_iff.mp h2 p₁
        rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne] at hev
        have : Fact p₁.1.Prime := ⟨p₁.2⟩
        exact one_ne_zero (Finsupp.single_eq_zero.mp hev)
      subst hp
      have hev := DFinsupp.ext_iff.mp h2 p₁
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same] at hev
      have : Fact p₁.1.Prime := ⟨p₁.2⟩
      exact congrArg Sum.inr (congrArg (Sigma.mk p₁)
        ((Finsupp.single_left_inj (one_ne_zero : (1 : ZMod p₁.1) ≠ 0)).mp hev))
  have hcard_ge : #ι ≤ #D :=
    Cardinal.mk_le_of_injective ((rankBasisSumHom_injective D).comp hsingleEmb)
  have hcard : #ι = #D := le_antisymm hcard_ge hcard_le
  have hinf : Infinite ι := Cardinal.infinite_iff.mpr ((card_rankBasisIndex D).symm ▸ hD)
  refine ⟨ι, ord, e, hcard, hinf, ?_, ?_, ?_⟩
  · rintro (b | ⟨p, j⟩)
    · exact Or.inl rfl
    · exact Or.inr p.2
  · rintro (b | ⟨p, j⟩)
    · simp [ord]
    · exact (pSocleBasisVec D p j).2
  · intro f hf
    let toFree : (ι →₀ ℤ) →+ (FreeRankBasisIndex D →₀ ℤ) :=
      Finsupp.liftAddHom (Sum.elim (fun b ↦ Finsupp.singleAddHom b) (fun _ ↦ 0))
    let toSocle : (ι →₀ ℤ) →+ (⨁ p : Nat.Primes, PSocleBasisIndex D p →₀ ZMod p.1) :=
      Finsupp.liftAddHom (Sum.elim (fun _ ↦ 0) (fun q ↦
        (DirectSum.of (fun p : Nat.Primes ↦ PSocleBasisIndex D p →₀ ZMod p.1) q.1).comp
          ((Finsupp.singleAddHom q.2).comp (Int.castAddHom (ZMod q.1.1)))))
    let evalE : (ι →₀ ℤ) →+ D := (Finsupp.linearCombination ℤ e).toAddMonoidHom
    have hfac : (rankBasisSumHom D).comp (toFree.prod toSocle) = evalE := by
      refine Finsupp.addHom_ext fun i c ↦ ?_
      rcases i with b | ⟨p, j⟩
      · change freeSumHom D (toFree (Finsupp.single (Sum.inl b) c)) +
          pSocleDirectSumHom D (toSocle (Finsupp.single (Sum.inl b) c)) =
          evalE (Finsupp.single (Sum.inl b) c)
        rw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
        simp [freeSumHom, evalE, e]
      · have : Fact p.1.Prime := ⟨p.2⟩
        let b := Module.Free.chooseBasis (ZMod p.1) (pSocle D p.1)
        change freeSumHom D (toFree (Finsupp.single (Sum.inr ⟨p, j⟩) c)) +
          pSocleDirectSumHom D (toSocle (Finsupp.single (Sum.inr ⟨p, j⟩) c)) =
          evalE (Finsupp.single (Sum.inr ⟨p, j⟩) c)
        rw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
        simp only [Sum.elim_inr, AddMonoidHom.zero_apply, map_zero, zero_add,
          AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.singleAddHom_apply]
        have heval : evalE (Finsupp.single (Sum.inr ⟨p, j⟩) c) = c • (b j).1 := by
          simp [evalE, e, pSocleBasisVec, b]
        rw [heval]
        dsimp only [pSocleDirectSumHom]
        rw [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.map_of,
          AddMonoidHom.coe_comp, Function.comp_apply, primaryDirectSumToAddCommGroup_of]
        have hrepr : b.repr.symm (Finsupp.single j ((Int.castAddHom (ZMod p.1)) c)) =
            ((Int.castAddHom (ZMod p.1)) c) • b j :=
          Module.Basis.repr_symm_single b j ((Int.castAddHom (ZMod p.1)) c)
        change ((b.repr.symm (Finsupp.single j ((Int.castAddHom (ZMod p.1)) c)) :
          pSocle D p.1) : D) = c • (b j).1
        rw [hrepr]
        exact congrArg Subtype.val (Int.cast_smul_eq_zsmul (ZMod p.1) c (b j))
    have hpair0 : (toFree f, toSocle f) = 0 :=
      (injective_iff_map_eq_zero (rankBasisSumHom D)).mp (rankBasisSumHom_injective D) _ <| by
        have h1 := DFunLike.congr_fun hfac f
        simpa [evalE, Finsupp.linearCombination_apply] using h1.trans hf
    have hfree0 : toFree f = 0 := congrArg Prod.fst hpair0
    have hsocle0 : toSocle f = 0 := congrArg Prod.snd hpair0
    have htoFree_eq : ∀ b, toFree f b = f (Sum.inl b) := fun b ↦ by
      rw [Finsupp.liftAddHom_apply, Finsupp.sum_apply, Finsupp.sum]
      rw [Finset.sum_eq_single (Sum.inl b)]
      · simp
      · rintro (b' | ⟨p', j'⟩) _ hne
        · simp [show b' ≠ b from fun h ↦ hne (congrArg Sum.inl h)]
        · simp
      · intro hb
        simp [Finsupp.notMem_support_iff.mp hb]
    have htoSocle_eq : ∀ (p : Nat.Primes) (j : PSocleBasisIndex D p),
        (toSocle f p) j = (f (Sum.inr ⟨p, j⟩) : ZMod p.1) := fun p j ↦ by
      rw [Finsupp.liftAddHom_apply, Finsupp.sum, DirectSum.sum_apply, Finset.sum_apply']
      rw [Finset.sum_eq_single (Sum.inr ⟨p, j⟩)]
      · simp
      · rintro (b' | ⟨p', j'⟩) _ hne
        · simp
        · by_cases hp : p' = p
          · subst hp
            have hj : j' ≠ j := fun h ↦ hne (by subst h; rfl)
            simp [hj]
          · simp only [Sum.elim_inr, AddMonoidHom.coe_comp, Function.comp_apply,
              Finsupp.singleAddHom_apply]
            rw [DirectSum.of_eq_of_ne p' p _ (Ne.symm hp), Finsupp.zero_apply]
      · intro hnot
        simp [Finsupp.notMem_support_iff.mp hnot]
    rintro (b | ⟨p, j⟩)
    · have := congrArg (fun u : FreeRankBasisIndex D →₀ ℤ ↦ u b) hfree0
      rw [htoFree_eq b, Finsupp.zero_apply] at this
      simp [ord, this]
    · have := congrArg (fun u : ⨁ q, PSocleBasisIndex D q →₀ ZMod q.1 ↦ u p j) hsocle0
      rw [htoSocle_eq p j, DirectSum.zero_apply, Finsupp.zero_apply] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this

/-- **Character extension from an independent cyclic family**: given generators `e : ι → D`
whose vanishing `ℤ`-linear relations are coordinatewise divisible by `ord : ι → ℕ`, any target
values `g : ι → UnitAddCircle` annihilated by `ord` extend to a character `χ : D →+ UnitAddCircle`
with `χ (e i) = g i` for all `i`. -/
theorem exists_addMonoidHom_unitAddCircle_eq_of_cyclicRel {D : Type u} [AddCommGroup D]
    {ι : Type*} {ord : ι → ℕ} {e : ι → D}
    (hindep : ∀ f : ι →₀ ℤ, (f.sum fun i c ↦ c • e i) = 0 → ∀ i, (ord i : ℤ) ∣ f i)
    (g : ι → UnitAddCircle) (hg : ∀ i, ord i • g i = 0) :
    ∃ χ : D →+ UnitAddCircle, ∀ i, χ (e i) = g i := by
  classical
  let evalE : (ι →₀ ℤ) →+ D := (Finsupp.linearCombination ℤ e).toAddMonoidHom
  let evalG : (ι →₀ ℤ) →+ UnitAddCircle := (Finsupp.linearCombination ℤ g).toAddMonoidHom
  have hker : ∀ f₁ f₂ : ι →₀ ℤ, evalE f₁ = evalE f₂ → evalG f₁ = evalG f₂ := by
    intro f₁ f₂ h12
    rw [← sub_eq_zero, ← map_sub]
    have h0 : ((f₁ - f₂).sum fun i c ↦ c • e i) = 0 := by
      rw [← Finsupp.linearCombination_apply]
      change evalE (f₁ - f₂) = 0
      rw [map_sub, h12, sub_self]
    have hdvd := hindep (f₁ - f₂) h0
    change ((f₁ - f₂).sum fun i c ↦ c • g i) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases hdvd i with ⟨k, hk⟩
    dsimp only
    rw [hk, mul_comm, mul_zsmul, natCast_zsmul, hg i, smul_zero]
  let H : AddSubgroup D := evalE.range
  let χH : H →+ UnitAddCircle :=
    { toFun := fun y ↦ evalG y.2.choose
      map_zero' := hker _ 0 (by simpa using (⟨0, rfl⟩ : (0 : D) ∈ H).choose_spec)
      map_add' := fun y₁ y₂ ↦ by
        have hy := (H.add_mem y₁.2 y₂.2).choose_spec
        have h1 := y₁.2.choose_spec
        have h2 := y₂.2.choose_spec
        rw [← map_add]
        exact hker _ _ (by rw [hy, map_add, h1, h2]) }
  obtain ⟨χ, hχ⟩ := exists_addMonoidHom_unitAddCircle_comp_eq H.subtype_injective χH
  refine ⟨χ, fun i ↦ ?_⟩
  have hmem : e i ∈ H := ⟨Finsupp.single i 1, by simp [evalE]⟩
  have h1 := DFunLike.congr_fun hχ ⟨e i, hmem⟩
  change χ (e i) = evalG hmem.choose at h1
  rw [h1, hker hmem.choose (Finsupp.single i 1) (by simpa [evalE] using hmem.choose_spec)]
  simp [evalG]

end CardinalBound

end AddCommGroup

/-! ### Compatible Topologies on Infinite-Rank Discrete Groups -/

namespace TopologicalAddGroup

section InfiniteRankDiscrete

private def primeOrderUnitCircle (q : ℕ) : UnitAddCircle :=
  if q = 0 ∨ q = 2 then ((1 / 2 : ℝ) : UnitAddCircle)
  else ((((q - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) : ℝ) : UnitAddCircle)

private lemma primeOrderUnitCircle_smul {q : ℕ} (hq : q = 0 ∨ Nat.Prime q) :
    q • primeOrderUnitCircle q = 0 := by
  rw [primeOrderUnitCircle]
  split_ifs with h02
  · rcases h02 with rfl | rfl
    · simp
    · rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; norm_num
  · rcases hq with rfl | hprime
    · exact absurd (Or.inl rfl) h02
    · have hq_ne2 : q ≠ 2 := fun h ↦ h02 (Or.inr h)
      have hodd : q % 2 = 1 := (hprime.eq_two_or_odd).resolve_left hq_ne2
      obtain ⟨k, hk⟩ : 2 ∣ q - 1 := by omega
      have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.pos.ne'
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
        show (q : ℝ) * (((q - 1 : ℕ) : ℝ) / (2 * (q : ℝ))) = (k : ℝ) from by
          rw [show ((q - 1 : ℕ) : ℝ) = 2 * (k : ℝ) by exact_mod_cast hk]; field_simp,
        ← nsmul_one k, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]

private lemma one_third_le_norm_primeOrderUnitCircle {q : ℕ} (hq : q = 0 ∨ Nat.Prime q) :
    (1 / 3 : ℝ) ≤ ‖primeOrderUnitCircle q‖ := by
  rw [primeOrderUnitCircle]
  split_ifs with h02
  · rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num)]; norm_num
  · rcases hq with rfl | hprime
    · exact absurd (Or.inl rfl) h02
    · have hq_ne2 : q ≠ 2 := fun h ↦ h02 (Or.inr h)
      have hq_ge3 : 3 ≤ q := by have := hprime.two_le; omega
      let x : ℝ := ((q - 1 : ℕ) : ℝ) / (2 * (q : ℝ))
      have hqr : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge3
      have hxm : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ q)
      have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
      have hx_lo : 1 / 3 ≤ x := by
        dsimp [x]; rw [hxm, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have hx_hi : x ≤ 1 / 2 := by
        dsimp [x]; rw [hxm, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have habs : |x| ≤ (1 : ℝ) / 2 := by rwa [abs_of_nonneg hx_nonneg]
      rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using habs),
        abs_of_nonneg hx_nonneg]
      exact hx_lo

private lemma exists_nat_prod_equiv_of_infinite (ι : Type u) [Infinite ι] :
    Nonempty (ι ≃ ι × ℕ) := by
  rw [← Cardinal.eq, Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0,
    Cardinal.mul_eq_left (Cardinal.aleph0_le_mk ι) (Cardinal.aleph0_le_mk ι)
      Cardinal.aleph0_ne_zero]

private lemma exists_bohr_charBall_subset {D : Type u} [AddCommGroup D] [TopologicalSpace D]
    {V : Set D} (hV : V ∈ @nhds D (bohrAddGroupTopology D).toTopologicalSpace 0) :
    ∃ (F : Finset (D →ₜ+ UnitAddCircle)) (m : ℕ), 1 ≤ m ∧
      {x : D | ∀ ψ ∈ F, ‖ψ x‖ ≤ 1 / (4 * (m : ℝ))} ⊆ V := by
  classical
  rw [bohrAddGroupTopology_toTopologicalSpace, @nhds_induced] at hV
  rcases Filter.mem_comap.mp hV with ⟨W, hW, hWV⟩
  rw [map_zero, nhds_pi, Filter.mem_pi] at hW
  rcases hW with ⟨I, hI, u, hu, huW⟩
  let F : Finset (D →ₜ+ UnitAddCircle) := hI.toFinset
  choose ε hε_pos hεu using fun ψ : F ↦
    UnitAddCircle.nhds_zero_hasBasis_norm_le.mem_iff.mp (hu ψ.1)
  have hex : ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : F, δ ≤ ε ψ := by
    by_cases hF : F.Nonempty
    · refine ⟨(Finset.univ : Finset F).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨hF.choose,
        hF.choose_spec⟩⟩) ε, ?_, fun ψ ↦ Finset.inf'_le _ (Finset.mem_univ ψ)⟩
      rw [Finset.lt_inf'_iff]; exact fun ψ _ ↦ hε_pos ψ
    · exact ⟨1, zero_lt_one, fun ψ ↦ (hF ⟨ψ.1, ψ.2⟩).elim⟩
  rcases hex with ⟨δ, hδ_pos, hδ_le⟩
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / (4 * δ))
  let m : ℕ := max m0 1
  have hm1 : 1 ≤ m := le_max_right m0 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_le : 1 / (4 * (m : ℝ)) ≤ δ := by
    have h1 : 1 / (4 * δ) < (m : ℝ) :=
      lt_of_lt_of_le hm0 (Nat.cast_le.mpr (le_max_left m0 1))
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨F, m, hm1, fun x hx ↦ hWV (huW fun ψ hψ ↦ ?_)⟩
  have hψF : ψ ∈ F := hI.mem_toFinset.mpr hψ
  exact hεu ⟨ψ, hψF⟩ ((hx ψ hψF).trans (hm_le.trans (hδ_le ⟨ψ, hψF⟩)))

private lemma exists_distinct_bohr_diff {D : Type u} [AddCommGroup D] [TopologicalSpace D]
    (x : ℕ → D) (F : Finset (D →ₜ+ UnitAddCircle)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ n n' : ℕ, n ≠ n' ∧ ∀ ψ ∈ F, ‖ψ (x n - x n')‖ ≤ 1 / (4 * (m : ℝ)) := by
  let Φ : ℕ → (↥F → UnitAddCircle) := fun n ψ ↦ ψ.1 (x n)
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ↥F → UnitAddCircle, Tendsto Φ 𝒰 (𝓝 y₀) := by
    obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace
      ((𝒰.map Φ : Ultrafilter (↥F → UnitAddCircle)) : Filter (↥F → UnitAddCircle))
    exact ⟨y, Ultrafilter.clusterPt_iff.mp hy⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let T : Set ℕ := {n : ℕ | ∀ ψ : ↥F, ‖Φ n ψ - y₀ ψ‖ ≤ 1 / (8 * (m : ℝ))}
  have hT_mem : T ∈ (𝒰 : Filter ℕ) := by
    have hball :
        {y : ↥F → UnitAddCircle | ∀ ψ : ↥F, ‖y ψ - y₀ ψ‖ ≤ 1 / (8 * (m : ℝ))} ∈ 𝓝 y₀ := by
      rw [nhds_pi, Filter.mem_pi]
      refine ⟨Set.univ, Set.finite_univ, fun ψ ↦ Metric.closedBall (y₀ ψ) (1 / (8 * (m : ℝ))),
        fun ψ ↦ Metric.closedBall_mem_nhds _ (by positivity), fun y hy ψ ↦ ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy ψ trivial
    exact hy₀ hball
  have hT_unbdd : ∀ N : ℕ, ∃ n ∈ T, N < n := fun N ↦ by
    have hlt : {n : ℕ | N < n} ∈ (𝒰 : Filter ℕ) :=
      Ultrafilter.of_le (atTop : Filter ℕ) (Filter.eventually_gt_atTop N)
    exact Filter.nonempty_of_mem (Filter.inter_mem hT_mem hlt)
  obtain ⟨n, hnT, _⟩ := hT_unbdd 0
  obtain ⟨n', hn'T, hn_lt⟩ := hT_unbdd n
  refine ⟨n, n', hn_lt.ne, fun ψ hψ ↦ ?_⟩
  have h1 := hnT ⟨ψ, hψ⟩
  have h2 := hn'T ⟨ψ, hψ⟩
  rw [map_sub]
  calc ‖ψ (x n) - ψ (x n')‖
      = ‖(Φ n ⟨ψ, hψ⟩ - y₀ ⟨ψ, hψ⟩) - (Φ n' ⟨ψ, hψ⟩ - y₀ ⟨ψ, hψ⟩)‖ := by congr 1; abel
    _ ≤ ‖Φ n ⟨ψ, hψ⟩ - y₀ ⟨ψ, hψ⟩‖ + ‖Φ n' ⟨ψ, hψ⟩ - y₀ ⟨ψ, hψ⟩‖ := norm_sub_le _ _
    _ ≤ 1 / (8 * (m : ℝ)) + 1 / (8 * (m : ℝ)) := add_le_add h1 h2
    _ = 1 / (4 * (m : ℝ)) := by field_simp; ring

/-- **Außenhofer–Dikranjan–Martín-Peinador Embedding Theorem**: for every discrete abelian group
`D` of infinite cardinal rank, there exists a type `α : Type u` of cardinality `2 ^ #D` and an
order embedding `Set α ↪o CompatibleQuasiConvexTopology D`. -/
theorem exists_orderEmbedding_pow_of_hasInfiniteRank {D : Type u} [AddCommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] (hD : AddCommGroup.HasInfiniteRank D) :
    ∃ α : Type u, #α = (2 : Cardinal.{u}) ^ #D ∧
      Nonempty (Set α ↪o CompatibleQuasiConvexTopology D) := by
  classical
  have : IsLocallyQuasiConvex D := IsLocallyQuasiConvex.of_discreteTopology D
  obtain ⟨ι, ord, e, hι_card, hι_inf, hord, _, hindep⟩ :=
    AddCommGroup.exists_cyclic_directSum_embedding_of_hasInfiniteRank hD
  obtain ⟨p⟩ := exists_nat_prod_equiv_of_infinite ι
  let ord' : ι × ℕ → ℕ := fun j ↦ ord (p.symm j)
  let e' : ι × ℕ → D := fun j ↦ e (p.symm j)
  have hord' : ∀ j, ord' j = 0 ∨ Nat.Prime (ord' j) := fun j ↦ hord (p.symm j)
  have hindep' : ∀ f : ι × ℕ →₀ ℤ,
      (f.sum fun j c ↦ c • e' j) = 0 → ∀ j, (ord' j : ℤ) ∣ f j := by
    intro f hf j
    let f' : ι →₀ ℤ := Finsupp.mapDomain p.symm f
    have hsum : (f'.sum fun i c ↦ c • e i) = 0 := by
      rw [← Finsupp.linearCombination_apply (R := ℤ) (v := e) f',
        Finsupp.linearCombination_mapDomain]
      simpa [e', Function.comp_def, Finsupp.linearCombination_apply] using hf
    simpa [f', Finsupp.mapDomain_apply_of_injective p.symm.injective, ord'] using
      hindep f' hsum (p.symm j)
  obtain ⟨ℱ, hℱ_indep, hℱ_card⟩ := Set.exists_isIndependentFamily_card_two_pow ι
  have hχ : ∀ (A : Set ι) (n : ℕ), ∃ χ : D →+ UnitAddCircle,
      ∀ (i : ι) (k : ℕ), χ (e' (i, k)) =
        if k = n ∧ i ∈ A then primeOrderUnitCircle (ord' (i, n)) else 0 := by
    intro A n
    let g : ι × ℕ → UnitAddCircle := fun ⟨i, k⟩ ↦
      if k = n ∧ i ∈ A then primeOrderUnitCircle (ord' (i, n)) else 0
    have hg : ∀ j : ι × ℕ, ord' j • g j = 0 := by
      rintro ⟨i, k⟩; dsimp only [g]; split_ifs with hk
      · rw [hk.1]; exact primeOrderUnitCircle_smul (hord' (i, n))
      · rw [smul_zero]
    obtain ⟨χ, hχ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_eq_of_cyclicRel hindep' g hg
    exact ⟨χ, fun i k ↦ hχ (i, k)⟩
  let χ : Set ι → ℕ → (D →+ UnitAddCircle) := fun A n ↦ (hχ A n).choose
  have hχ_spec : ∀ (A : Set ι) (n : ℕ) (i : ι) (k : ℕ),
      χ A n (e' (i, k)) = if k = n ∧ i ∈ A then primeOrderUnitCircle (ord' (i, n)) else 0 :=
    fun A n ↦ (hχ A n).choose_spec
  let K : Set ι → Set (D →+ UnitAddCircle) := fun A ↦ Set.range (χ A)
  let topOf : Set ↥ℱ → AddGroupTopology D := fun J ↦
    bohrAddGroupTopology D ⊓ ⨅ A ∈ J, uniformCharTopology (K A.1)
  have htopOf_lqc : ∀ J : Set ↥ℱ, @IsLocallyQuasiConvex D _ (topOf J).toTopologicalSpace :=
    fun J ↦ isLocallyQuasiConvex_inf (isLocallyQuasiConvex_bohrAddGroupTopology D) <|
      isLocallyQuasiConvex_iInf fun A ↦ isLocallyQuasiConvex_iInf fun _ ↦
        isLocallyQuasiConvex_uniformCharTopology (K A.1)
  have htopOf_ge : ∀ J : Set ↥ℱ, origAddGroupTopology D ≤ topOf J := fun J ↦
    le_inf (origAddGroupTopology_le_bohrAddGroupTopology D)
      (le_iInf fun A ↦ le_iInf fun _ ↦ origAddGroupTopology_le_uniformCharTopology (K A.1))
  let compatOf : Set ↥ℱ → CompatibleQuasiConvexTopology D := fun J ↦
    CompatibleQuasiConvexTopology.ofBetween (CompatibleQuasiConvexTopology.bohr D)
      (CompatibleQuasiConvexTopology.orig D) (topOf J) inf_le_left (htopOf_ge J) (htopOf_lqc J)
  have hmem_crit : ∀ (J : Set ↥ℱ) (A₀ : ↥ℱ),
      uniformCharBall (K A₀.1) 1 ∈ @nhds D (topOf J).toTopologicalSpace 0 ↔ A₀ ∈ J := by
    intro J A₀
    refine ⟨fun hmem ↦ ?_, fun hA₀ ↦ ?_⟩
    · by_contra hnot
      have htop_eq : topOf J =
          sInf (insert (bohrAddGroupTopology D)
            ((fun A : ↥ℱ ↦ uniformCharTopology (K A.1)) '' J)) := by
        rw [sInf_insert, sInf_image]
      rw [htop_eq] at hmem
      rcases (mem_nhds_zero_sInf_iff _ _).mp hmem with ⟨S, hS_sub, V, hV_nhds, hV_sub⟩
      let Vbohr : Set D :=
        if h : bohrAddGroupTopology D ∈ S then V (bohrAddGroupTopology D) else Set.univ
      have hVbohr_nhds : Vbohr ∈ @nhds D (bohrAddGroupTopology D).toTopologicalSpace 0 := by
        dsimp only [Vbohr]
        split_ifs with h
        · exact hV_nhds _ h
        · exact Filter.univ_mem
      obtain ⟨F, m, hm1, hF_sub⟩ := exists_bohr_charBall_subset hVbohr_nhds
      let F_J : Finset ↥ℱ := (S.erase (bohrAddGroupTopology D)).subtype
        (fun τ ↦ ∃ A ∈ J, uniformCharTopology (K A.1) = τ) |>.attach.image
          (fun τ ↦ (τ.1.2 : ∃ A ∈ J, uniformCharTopology (K A.1) = τ.1.1).choose)
      have hF_J_sub : (F_J : Set ↥ℱ) ⊆ J := fun A hA ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨τ, _, rfl⟩
        exact (τ.1.2 : ∃ A' ∈ J, uniformCharTopology (K A'.1) = τ.1.1).choose_spec.1
      let A_fin : Finset (Set ι) := {A₀.1}
      let B_fin : Finset (Set ι) := F_J.image Subtype.val
      have hA_sub : (A_fin : Set (Set ι)) ⊆ ℱ := by simp [A_fin, A₀.2]
      have hB_sub : (B_fin : Set (Set ι)) ⊆ ℱ := fun X hX ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hX) with ⟨A, _, rfl⟩; exact A.2
      have hdisj : Disjoint A_fin B_fin := Finset.disjoint_left.mpr fun X hXA hXB ↦ by
        rw [Finset.mem_singleton.mp hXA] at hXB
        rcases Finset.mem_image.mp hXB with ⟨A, hA, hAA₀⟩
        exact hnot (Subtype.ext hAA₀ ▸ hF_J_sub hA)
      obtain ⟨i₀, hi₀A, hi₀B⟩ := hℱ_indep.nonempty_inter_compl hA_sub hB_sub hdisj
      have hi₀_in : i₀ ∈ A₀.1 := by simpa [A_fin] using hi₀A
      have hi₀_out : ∀ A ∈ F_J, i₀ ∉ A.1 := fun A hA ↦ by
        simpa using Set.mem_iInter₂.mp hi₀B A.1 (Finset.mem_image_of_mem _ hA)
      let x : ℕ → D := fun n ↦ e' (i₀, n)
      obtain ⟨n, n', hnn', hbohr_pt⟩ := exists_distinct_bohr_diff x F hm1
      have hmem_bohr : x n - x n' ∈ Vbohr := hF_sub hbohr_pt
      have hmem_S : ∀ τ ∈ S, x n - x n' ∈ V τ := by
        intro τ hτ
        by_cases hτb : τ = bohrAddGroupTopology D
        · subst hτb; simpa [Vbohr, hτ] using hmem_bohr
        · have hex : ∃ A ∈ J, uniformCharTopology (K A.1) = τ := by
            rcases hS_sub hτ with rfl | ⟨A, _, hEq⟩
            · exact absurd rfl hτb
            · exact ⟨A, ‹_›, hEq⟩
          let τsub : {t : AddGroupTopology D // ∃ A ∈ J, uniformCharTopology (K A.1) = t} :=
            ⟨τ, hex⟩
          have hτ_sub : τsub ∈ (S.erase (bohrAddGroupTopology D)).subtype
              (fun t ↦ ∃ A ∈ J, uniformCharTopology (K A.1) = t) :=
            Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hτb, hτ⟩)
          let A : ↥ℱ := hex.choose
          have hA_FJ : A ∈ F_J :=
            Finset.mem_image.mpr ⟨⟨τsub, hτ_sub⟩, Finset.mem_attach _ _, rfl⟩
          have hVA_nhds : V τ ∈ @nhds D (uniformCharTopology (K A.1)).toTopologicalSpace 0 :=
            hex.choose_spec.2 ▸ hV_nhds τ hτ
          obtain ⟨mA, _, hmA_sub⟩ :=
            (mem_nhds_zero_uniformCharTopology_iff (K A.1) (V τ)).mp hVA_nhds
          refine hmA_sub ?_
          rintro _ ⟨k, rfl⟩
          have hzero : χ A.1 k (x n - x n') = 0 := by
            rw [map_sub, hχ_spec A.1 k i₀ n, hχ_spec A.1 k i₀ n']
            simp [hi₀_out A hA_FJ]
          rw [hzero, norm_zero]; positivity
      have hmem_ball : x n - x n' ∈ uniformCharBall (K A₀.1) 1 :=
        hV_sub (Set.mem_iInter₂.mpr hmem_S)
      have hval_le : ‖χ A₀.1 n (x n - x n')‖ ≤ 1 / 4 := by
        have hle := hmem_ball (χ A₀.1 n) ⟨n, rfl⟩
        simp only [Nat.cast_one, mul_one] at hle
        exact hle
      have hval_eq : χ A₀.1 n (x n - x n') = primeOrderUnitCircle (ord' (i₀, n)) := by
        rw [map_sub, hχ_spec A₀.1 n i₀ n, hχ_spec A₀.1 n i₀ n']
        simp [hi₀_in, hnn'.symm]
      have hval_ge : (1 / 3 : ℝ) ≤ ‖χ A₀.1 n (x n - x n')‖ :=
        hval_eq ▸ one_third_le_norm_primeOrderUnitCircle (hord' (i₀, n))
      linarith only [hval_le, hval_ge]
    · have hle : topOf J ≤ uniformCharTopology (K A₀.1) :=
        inf_le_right.trans (iInf₂_le A₀ hA₀)
      exact @nhds_mono D _ _ 0 (AddGroupTopology.toTopologicalSpace_le.mpr hle) _
        ((mem_nhds_zero_uniformCharTopology_iff (K A₀.1) _).mpr ⟨1, le_rfl, Subset.rfl⟩)
  have hord_emb : ∀ J₁ J₂ : Set ↥ℱ, compatOf J₁ ≤ compatOf J₂ ↔ J₁ ⊆ J₂ := fun J₁ J₂ ↦
    ⟨fun hle A₀ hA₀ ↦ (hmem_crit J₂ A₀).mp
      (((CompatibleQuasiConvexTopology.le_iff_nhds_zero).mp hle) ((hmem_crit J₁ A₀).mpr hA₀)),
     fun hsub ↦ (CompatibleQuasiConvexTopology.le_iff_addGroupTopology_ge).mpr
      (inf_le_inf_left _ (iInf_le_iInf_of_subset hsub))⟩
  refine ⟨↥ℱ, hℱ_card.trans (congrArg (2 ^ ·) hι_card),
    ⟨⟨⟨compatOf, fun J₁ J₂ heq ↦
      Subset.antisymm ((hord_emb J₁ J₂).mp heq.le) ((hord_emb J₂ J₁).mp heq.ge)⟩,
      fun {J₁ J₂} ↦ hord_emb J₁ J₂⟩⟩⟩

/-- **Cardinality of compatible topologies for infinite-rank discrete groups**
(Außenhofer–Dikranjan–Martín-Peinador 2015, Thm. 4.5): for any discrete abelian group `D` of
infinite cardinal rank, `#(CompatibleQuasiConvexTopology D) = 2 ^ (2 ^ #D)`. -/
theorem card_compatible_of_hasInfiniteRank {D : Type u} [AddCommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] (hD : AddCommGroup.HasInfiniteRank D) :
    #(CompatibleQuasiConvexTopology D) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #D) := by
  obtain ⟨α, hα, ⟨emb⟩⟩ := exists_orderEmbedding_pow_of_hasInfiniteRank hD
  refine le_antisymm CompatibleQuasiConvexTopology.card_le_two_pow_two_pow ?_
  calc (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #D)
      = (2 : Cardinal.{u}) ^ #α := by rw [hα]
    _ = #(Set α) := (Cardinal.mk_set (α := α)).symm
    _ ≤ #(CompatibleQuasiConvexTopology D) := Cardinal.mk_le_of_injective emb.injective

/-- **Cardinal width of compatible topologies for infinite-rank discrete groups**
(Außenhofer–Dikranjan–Martín-Peinador 2015, Thm. 4.5): for any discrete abelian group `D` of
infinite cardinal rank, `Order.cardinalWidth (CompatibleQuasiConvexTopology D) = 2 ^ (2 ^ #D)`. -/
theorem cardinalWidth_compatible_of_hasInfiniteRank {D : Type u} [AddCommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] (hD : AddCommGroup.HasInfiniteRank D) :
    Order.cardinalWidth (CompatibleQuasiConvexTopology D) =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #D) := by
  obtain ⟨α, hα, ⟨emb⟩⟩ := exists_orderEmbedding_pow_of_hasInfiniteRank hD
  have hD_inf : Infinite D := by
    obtain ⟨ι, _, _, hι_card, _, _⟩ :=
      AddCommGroup.exists_cyclic_directSum_embedding_of_hasInfiniteRank hD
    rw [Cardinal.infinite_iff, ← hι_card]
    exact Cardinal.aleph0_le_mk ι
  have hα_inf : Infinite α := by
    rw [Cardinal.infinite_iff, hα]
    exact (Cardinal.aleph0_le_mk D).trans (Cardinal.cantor #D).le
  have hlow : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #D) ≤
      Order.cardinalWidth (CompatibleQuasiConvexTopology D) := by
    rw [← hα, ← Order.cardinalWidth_set_of_infinite α]
    exact Cardinal.lift_le.mp (Order.cardinalWidth_le_of_orderEmbedding emb)
  exact le_antisymm
    (Order.cardinalWidth_le_card.trans_eq (card_compatible_of_hasInfiniteRank hD)) hlow

/-- **Cardinality of compatible topologies for uncountable discrete groups**: for every
uncountable discrete abelian group `D`, `#(CompatibleQuasiConvexTopology D) = 2 ^ (2 ^ #D)`. -/
theorem card_compatible_of_uncountable {D : Type u} [AddCommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] [Uncountable D] :
    #(CompatibleQuasiConvexTopology D) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #D) :=
  card_compatible_of_hasInfiniteRank (AddCommGroup.hasInfiniteRank_of_uncountable D)

/-- **Cardinal width of compatible topologies for uncountable discrete groups**: for every
uncountable discrete abelian group `D`,
`Order.cardinalWidth (CompatibleQuasiConvexTopology D) = 2 ^ (2 ^ #D)`. -/
theorem cardinalWidth_compatible_of_uncountable {D : Type u} [AddCommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] [Uncountable D] :
    Order.cardinalWidth (CompatibleQuasiConvexTopology D) =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #D) :=
  cardinalWidth_compatible_of_hasInfiniteRank (AddCommGroup.hasInfiniteRank_of_uncountable D)

end InfiniteRankDiscrete

end TopologicalAddGroup

/-! ### Positive and Negative Witnesses -/

namespace AddCommGroup

attribute [local instance] instModuleZModPSocle

/-- The cardinal rank of `ℤ` is `1`. -/
theorem cardinalRank_int : cardinalRank ℤ = 1 := by
  rw [cardinalRank_def]
  have h0 : Module.rank ℚ (TensorProduct ℤ ℚ ℤ) = 1 := by
    rw [LinearEquiv.rank_eq (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ),
      CommSemiring.rank_self]
  have hp : ∀ p : Nat.Primes, Module.rank (ZMod p.1) (pSocle ℤ p.1) = 0 := fun p ↦ by
    have : Nontrivial (ZMod p.1) := ZMod.nontrivial_iff.mpr p.2.ne_one
    have h0 : ∀ x : pSocle ℤ p.1, x.1 = 0 :=
      fun x ↦ (nsmul_eq_zero_iff_right p.2.ne_zero).mp x.2
    have : Subsingleton (pSocle ℤ p.1) :=
      ⟨fun a b ↦ Subtype.ext ((h0 a).trans (h0 b).symm)⟩
    exact rank_subsingleton' _ _
  simp [h0, hp]

/-- Negative witness: `ℤ` does not have infinite cardinal rank. -/
theorem not_hasInfiniteRank_int : ¬ HasInfiniteRank ℤ := by
  rw [hasInfiniteRank_iff, cardinalRank_int, not_le]; exact Cardinal.one_lt_aleph0

/-- Positive witness: `ℕ →₀ ℤ` has infinite cardinal rank. -/
theorem hasInfiniteRank_finsupp_nat_int : HasInfiniteRank (ℕ →₀ ℤ) := by
  rw [hasInfiniteRank_iff, cardinalRank_def]
  refine le_trans ?_ (le_add_right le_rfl)
  let v : ℕ → TensorProduct ℤ ℚ (ℕ →₀ ℤ) := fun n ↦ (1 : ℚ) ⊗ₜ[ℤ] Finsupp.single n (1 : ℤ)
  have hv : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s c hc k hk
    let evalQ : ℕ → TensorProduct ℤ ℚ (ℕ →₀ ℤ) →ₗ[ℚ] ℚ := fun n ↦
      TensorProduct.AlgebraTensorModule.lift
        { toFun := fun q ↦ (LinearMap.toSpanSingleton ℤ ℚ q).comp
            ((Finsupp.lapply n : (ℕ →₀ ℤ) →ₗ[ℤ] ℤ))
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
    have hval := congrArg (evalQ k) hc
    rw [map_sum, map_zero] at hval
    have hterm : ∀ n ∈ s, evalQ k (c n • v n) = if n = k then c k else 0 := fun n _ ↦ by
      rw [map_smul, smul_eq_mul]
      change c n * ((Finsupp.single n (1 : ℤ) k : ℤ) • (1 : ℚ)) = if n = k then c k else 0
      by_cases hnk : n = k
      · subst hnk; simp
      · simp [hnk, Finsupp.single_eq_of_ne (Ne.symm hnk)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hval
    exact hval
  exact hv.aleph0_le_rank

end AddCommGroup

namespace TopologicalAddGroup

/-- Positive witness on `ℕ →₀ ℤ`: with any discrete topology `t`,
`#(CompatibleQuasiConvexTopology (ℕ →₀ ℤ)) = 2 ^ 𝔠`. -/
theorem card_compatible_finsupp_nat_int (t : TopologicalSpace (ℕ →₀ ℤ))
    (ht : @DiscreteTopology (ℕ →₀ ℤ) t) :
    #(@CompatibleQuasiConvexTopology (ℕ →₀ ℤ) _ t) = (2 : Cardinal.{0}) ^ 𝔠 := by
  rw [@card_compatible_of_hasInfiniteRank (ℕ →₀ ℤ) _ t ht
    AddCommGroup.hasInfiniteRank_finsupp_nat_int,
    Cardinal.mk_finsupp_of_infinite', Cardinal.mk_nat, Cardinal.mk_int, max_self,
    Cardinal.two_power_aleph0]

/-- Cardinal width witness on `ℕ →₀ ℤ`: with any discrete topology `t`,
`Order.cardinalWidth (CompatibleQuasiConvexTopology (ℕ →₀ ℤ)) = 2 ^ 𝔠`. -/
theorem cardinalWidth_compatible_finsupp_nat_int (t : TopologicalSpace (ℕ →₀ ℤ))
    (ht : @DiscreteTopology (ℕ →₀ ℤ) t) :
    Order.cardinalWidth (@CompatibleQuasiConvexTopology (ℕ →₀ ℤ) _ t) =
      (2 : Cardinal.{0}) ^ 𝔠 := by
  rw [@cardinalWidth_compatible_of_hasInfiniteRank (ℕ →₀ ℤ) _ t ht
    AddCommGroup.hasInfiniteRank_finsupp_nat_int,
    Cardinal.mk_finsupp_of_infinite', Cardinal.mk_nat, Cardinal.mk_int, max_self,
    Cardinal.two_power_aleph0]

end TopologicalAddGroup

end
end
