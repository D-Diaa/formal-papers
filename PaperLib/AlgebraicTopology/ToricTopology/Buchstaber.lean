module

public import PaperLib.AlgebraicTopology.ToricTopology.DualCharacteristicMap
public import PaperLib.AlgebraicTopology.ToricTopology.Quasitoric
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Subtori, Elementary Abelian $2$-Subgroups, Characteristic Maps, and Buchstaber Numbers

This module classifies continuous group homomorphisms between finite-dimensional circle tori via
integer linear maps, characterizes topological subtori `Subgroup.IsSubtorus` via split lattice
embeddings and elementary abelian $2$-subgroups `Subgroup.IsElemTwoRank` via cardinality and
$\mathbb{Z}/2\mathbb{Z}$-dimension, defines the complex and real Buchstaber numbers $s(K)$ and
$s_{\mathbb{R}}(K)$ on simplicial precomplexes and abstract simplicial complexes, proves the
Fukukawa--Masuda inequalities $s(K) \le s_{\mathbb{R}}(K) \le |\iota| - |\sigma|$, connects
facet-basis characteristic maps `AbstractSimplicialComplex.IsCharMap` over arbitrary commutative
rings to square minor determinants and `IsUnimodularlySplit`, and establishes the extreme-value
characterizations $s(K) = |\iota| - n \iff \mathrm{AdmitsIntegralCharMap}\,K\,n$ and
$s_{\mathbb{R}}(K) = |\iota| - n \iff \mathrm{AdmitsModCharMap}\,K\,2\,n$ on pure
$(n - 1)$-complexes.

## Main declarations

- `MonoidHom.existsUnique_circle_eq_zpow`, `LinearMap.circleTorusHom_injective`,
  `MonoidHom.existsUnique_circleTorusHom_eq`: classification of continuous circle and torus
  homomorphisms.
- `Subgroup.IsSubtorus`, `Subgroup.isSubtorus_bot`, `Subgroup.IsSubtorus.le_card`,
  `Subgroup.IsSubtorus.eq`, `Subgroup.isSubtorus_iff_exists_split_circleTorusHom`: topological
  $r$-subtori of `(ι → Circle)` and split-lattice characterization.
- `Subgroup.IsElemTwoRank`, `Subgroup.toZMod2Submodule`, `Subgroup.isElemTwoRank_bot`,
  `Subgroup.IsElemTwoRank.le_card`, `Subgroup.IsElemTwoRank.eq`,
  `Subgroup.isElemTwoRank_iff_card_eq`, `Subgroup.isElemTwoRank_iff_finrank_eq`: elementary abelian
  $2$-subgroups of `(ι → ℤˣ)`.
- `PreAbstractSimplicialComplex.buchstaberNumber`,
  `PreAbstractSimplicialComplex.realBuchstaberNumber`,
  `AbstractSimplicialComplex.buchstaberNumber`,
  `AbstractSimplicialComplex.realBuchstaberNumber`,
  `PreAbstractSimplicialComplex.buchstaberNumber_le_realBuchstaberNumber`,
  `PreAbstractSimplicialComplex.realBuchstaberNumber_le_card_sub_of_mem`,
  `AbstractSimplicialComplex.buchstaberNumber_le_and_realBuchstaberNumber_le_of_dimension_eq`:
  complex and real Buchstaber numbers, attainment, vertex-bijection invariance, and
  Fukukawa--Masuda bounds.
- `LinearMap.charLinearMap`, `AbstractSimplicialComplex.IsCharMap`,
  `AbstractSimplicialComplex.AdmitsIntegralCharMap`, `AbstractSimplicialComplex.AdmitsModCharMap`,
  `AbstractSimplicialComplex.exists_basis_eq_iff_isUnit_det`,
  `AbstractSimplicialComplex.isCharMap_iff_isUnimodularlySplit`,
  `AbstractSimplicialComplex.IsCharMap.modCast`,
  `AbstractSimplicialComplex.buchstaberNumber_eq_card_sub_iff_admitsIntegralCharMap`,
  `AbstractSimplicialComplex.realBuchstaberNumber_eq_card_sub_iff_admitsModTwoCharMap`,
  `AbstractSimplicialComplex.buchstaberNumber_standardSuccSimplexBoundary`,
  `AbstractSimplicialComplex.realBuchstaberNumber_standardSuccSimplexBoundary`: facet-basis
  characteristic maps, determinant and unimodular-splitting equivalences, mod-$m$ reduction,
  extreme-value theorems, and concrete simplex-boundary benchmarks.
-/

@[expose] public section

open scoped TopologicalSpace

/-! ### 1. Continuous Torus Homomorphisms, Subtori, and Elementary Abelian $2$-Subgroups -/

namespace MonoidHom
/-- Every continuous group endomorphism `f : Circle →* Circle` is uniquely `z ↦ z ^ k` (`k : ℤ`). -/
theorem existsUnique_circle_eq_zpow {f : Circle →* Circle} (hf : Continuous f) :
    ∃! k : ℤ, ∀ z : Circle, f z = z ^ k :=
  ContinuousMonoidHom.existsUnique_circle_eq_zpow ⟨f, hf⟩
end MonoidHom

namespace LinearMap
section CharLinearMap

/-- Canonical $R$-linear map `(ι → R) →ₗ[R] M` sending `u ↦ ∑ i, u i • lam i` over `[Fintype ι]`. -/
def charLinearMap (R : Type*) [Semiring R] {ι M : Type*} [Fintype ι]
    [AddCommMonoid M] [Module R M] (lam : ι → M) : (ι → R) →ₗ[R] M where
  toFun u := ∑ i : ι, u i • lam i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

lemma charLinearMap_def (R : Type*) [Semiring R] {ι M : Type*} [Fintype ι]
    [AddCommMonoid M] [Module R M] (lam : ι → M) (u : ι → R) :
    charLinearMap R lam u = ∑ i : ι, u i • lam i := rfl

@[simp, grind =] lemma charLinearMap_apply (R : Type*) [Semiring R] {ι M : Type*} [Fintype ι]
    [AddCommMonoid M] [Module R M] (lam : ι → M) (u : ι → R) :
    charLinearMap R lam u = ∑ i : ι, u i • lam i := rfl

@[grind =] theorem charLinearMap_classicalSingle (R : Type*) [Semiring R] {ι M : Type*}
    [Fintype ι] [AddCommMonoid M] [Module R M] (lam : ι → M) (i : ι) :
    charLinearMap R lam (Pi.classicalSingle i 1) = lam i := by
  rw [charLinearMap_apply, Finset.sum_eq_single i]
  · rw [Pi.classicalSingle_eq_same, one_smul]
  · intro j _ hji; rw [Pi.classicalSingle_eq_of_ne hji, zero_smul]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- Under `[DecidableEq ι]`, `LinearMap.charLinearMap` coincides with `LinearMap.lsum`. -/
theorem charLinearMap_eq_lsum (R : Type*) [Semiring R] {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module R M] (lam : ι → M) :
    charLinearMap R lam =
      LinearMap.lsum R (fun _ : ι ↦ R) ℕ (fun i ↦ LinearMap.smulRight LinearMap.id (lam i)) := by
  ext i; simp [← Pi.classicalSingle_eq_single]

/-- Every linear map `Λ : (ι → R) →ₗ[R] M` over `[Fintype ι]` is reconstructed from its values on
`Pi.classicalSingle i 1`. -/
theorem eq_charLinearMap_classicalSingle {R ι M : Type*} [Semiring R] [Fintype ι]
    [AddCommMonoid M] [Module R M] (Λ : (ι → R) →ₗ[R] M) :
    Λ = charLinearMap R (fun i ↦ Λ (Pi.classicalSingle i 1)) := by
  refine LinearMap.ext fun u ↦ ?_
  conv_lhs => rw [Pi.eq_sum_classicalSingle u, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul Λ (u i) _

end CharLinearMap

section TorusHomClassification
variable {α β : Type*} [Fintype α]

@[simp] theorem circleTorusHom_zero :
    (0 : (α → ℤ) →ₗ[ℤ] (β → ℤ)).circleTorusHom = 1 :=
  DFunLike.ext _ _ fun _ ↦ funext fun _ ↦ by simp [circleTorusHom_apply]

/-- Pointwise multiplication identity for `circleTorusHom` of a sum of integer linear maps. -/
theorem circleTorusHom_add (M₁ M₂ : (α → ℤ) →ₗ[ℤ] (β → ℤ)) (t : α → Circle) :
    (M₁ + M₂).circleTorusHom t = M₁.circleTorusHom t * M₂.circleTorusHom t :=
  funext fun _ ↦ by
    simp only [circleTorusHom_apply, LinearMap.add_apply, Pi.add_apply, zpow_add,
      Finset.prod_mul_distrib, Pi.mul_apply]

/-- `LinearMap.circleTorusHom` is injective on integer linear maps `(α → ℤ) →ₗ[ℤ] (β → ℤ)`. -/
theorem circleTorusHom_injective :
    Function.Injective
      (circleTorusHom : ((α → ℤ) →ₗ[ℤ] (β → ℤ)) → (α → Circle) →* (β → Circle)) := by
  classical
  intro M₁ M₂ h
  rw [eq_charLinearMap_classicalSingle M₁, eq_charLinearMap_classicalSingle M₂]
  congr 1; funext a b
  have h1 : ∀ z : Circle, z ^ (M₁ (Pi.classicalSingle a 1) b) =
      z ^ (M₂ (Pi.classicalSingle a 1) b) := fun z ↦ by
    have hz := congrFun (DFunLike.congr_fun h (Pi.mulSingle a z)) b
    rw [circleTorusHom_apply, circleTorusHom_apply] at hz
    have hl : (∏ i : α, Pi.mulSingle a z i ^ M₁ (Pi.classicalSingle i 1) b) =
        z ^ M₁ (Pi.classicalSingle a 1) b := by
      rw [Finset.prod_eq_single a]
      · simp
      · intro i _ hia; simp [Pi.mulSingle_eq_of_ne hia]
      · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
    have hr : (∏ i : α, Pi.mulSingle a z i ^ M₂ (Pi.classicalSingle i 1) b) =
        z ^ M₂ (Pi.classicalSingle a 1) b := by
      rw [Finset.prod_eq_single a]
      · simp
      · intro i _ hia; simp [Pi.mulSingle_eq_of_ne hia]
      · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
    rwa [hl, hr] at hz
  obtain ⟨_, -, huniq⟩ := MonoidHom.existsUnique_circle_eq_zpow
    (f := zpowGroupHom (M₁ (Pi.classicalSingle a 1) b))
    (continuous_zpow (M₁ (Pi.classicalSingle a 1) b))
  exact (huniq _ fun z ↦ zpowGroupHom_apply _ z).trans
    (huniq _ fun z ↦ (zpowGroupHom_apply _ z).trans (h1 z)).symm

/-- `M.circleTorusHom` is injective if and only if `M` admits a `ℤ`-linear left inverse. -/
theorem injective_circleTorusHom_iff_exists_leftInverse [Finite β]
    (M : (α → ℤ) →ₗ[ℤ] (β → ℤ)) :
    Function.Injective M.circleTorusHom ↔
      ∃ L : (β → ℤ) →ₗ[ℤ] (α → ℤ), L.comp M = LinearMap.id := by
  have hiff : Function.Injective M.circleTorusHom ↔ Function.Injective M.addTorusHom := by
    rw [injective_iff_map_eq_one, injective_iff_map_eq_zero]
    refine ⟨fun h θ hθ ↦ ?_, fun h t ht ↦ ?_⟩
    · let t : α → Circle := (TauCeti.unitAddTorusEquivPiCircle θ).toMul
      have hsymm : TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul t) = θ := by simp [t]
      have ht1 : M.circleTorusHom t = 1 :=
        MonoidHom.mem_ker.mp ((mem_ker_circleTorusHom_iff M t).mpr (hsymm.symm ▸ hθ))
      simpa [t] using congrArg TauCeti.unitAddTorusEquivPiCircle.symm
        (congrArg Additive.ofMul (h t ht1))
    · have hθ0 : M.addTorusHom (TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul t)) = 0 :=
        (mem_ker_circleTorusHom_iff M t).mp ht
      simpa using congrArg (fun x ↦ (TauCeti.unitAddTorusEquivPiCircle x).toMul) (h _ hθ0)
  exact hiff.trans (injective_addTorusHom_iff_exists_leftInverse M)

end TorusHomClassification
end LinearMap

namespace MonoidHom
/-- Every continuous group homomorphism `φ : (α → Circle) →* (β → Circle)` out of a
finite-dimensional circle torus equals `M.circleTorusHom` for a unique integer linear map
`M : (α → ℤ) →ₗ[ℤ] (β → ℤ)`. -/
theorem existsUnique_circleTorusHom_eq {α β : Type*} [Fintype α]
    {φ : (α → Circle) →* (β → Circle)} (hφ : Continuous φ) :
    ∃! M : (α → ℤ) →ₗ[ℤ] (β → ℤ), M.circleTorusHom = φ := by
  classical
  have hcoord : ∀ (a : α) (b : β),
      ∃ k : ℤ, ∀ z : Circle, φ (Pi.mulSingle a z) b = z ^ k := fun a b ↦ by
    let ψ : Circle →* Circle :=
      (Pi.evalMonoidHom (fun _ : β ↦ Circle) b).comp
        (φ.comp (MonoidHom.mulSingle (fun _ : α ↦ Circle) a))
    have hψ : Continuous ψ :=
      (continuous_apply b).comp (hφ.comp (continuous_pi fun i ↦ by
        by_cases hia : i = a
        · subst hia; simpa using continuous_id'
        · simpa [Pi.mulSingle_eq_of_ne hia] using continuous_const))
    exact (existsUnique_circle_eq_zpow hψ).exists
  choose m hm using hcoord
  let M : (α → ℤ) →ₗ[ℤ] (β → ℤ) := LinearMap.charLinearMap ℤ m
  have hM : M.circleTorusHom = φ := DFunLike.ext _ _ fun t ↦ funext fun b ↦ by
    rw [LinearMap.circleTorusHom_apply]
    have hsingle : ∀ a : α, M (Pi.classicalSingle a 1) b = m a b := fun a ↦
      congrFun (LinearMap.charLinearMap_classicalSingle ℤ m a) b
    simp_rw [hsingle, ← hm _ b]
    calc ∏ a : α, φ (Pi.mulSingle a (t a)) b
        = (∏ a : α, φ (Pi.mulSingle a (t a))) b := (Finset.prod_apply b Finset.univ _).symm
      _ = φ (∏ a : α, Pi.mulSingle a (t a)) b := by rw [← map_prod]
      _ = φ t b := by rw [Finset.univ_prod_mulSingle]
  exact ⟨M, hM, fun M' hM' ↦ LinearMap.circleTorusHom_injective (hM'.trans hM.symm)⟩
end MonoidHom

namespace Subgroup

/-! ### Subtori of `(ι → Circle)` -/

section Subtorus

/-- A subgroup `H ≤ (ι → Circle)` is an `r`-dimensional subtorus if `(Fin r → Circle)` is
isomorphic to `H` as a topological group. -/
def IsSubtorus {ι : Type*} (H : Subgroup (ι → Circle)) (r : ℕ) : Prop :=
  Nonempty ((Fin r → Circle) ≃ₜ* H)

lemma isSubtorus_def {ι : Type*} (H : Subgroup (ι → Circle)) (r : ℕ) :
    H.IsSubtorus r = Nonempty ((Fin r → Circle) ≃ₜ* H) := rfl

theorem isSubtorus_iff {ι : Type*} {H : Subgroup (ι → Circle)} {r : ℕ} :
    H.IsSubtorus r ↔ Nonempty ((Fin r → Circle) ≃ₜ* H) := Iff.rfl

/-- The trivial subgroup `⊥` is a `0`-dimensional subtorus of `(ι → Circle)`. -/
theorem isSubtorus_bot {ι : Type*} : (⊥ : Subgroup (ι → Circle)).IsSubtorus 0 :=
  ⟨{ toFun := fun _ ↦ 1, invFun := fun _ ↦ 1
     left_inv := fun u ↦ Subsingleton.elim _ u, right_inv := fun h ↦ Subsingleton.elim _ h
     map_mul' := fun _ _ ↦ Subsingleton.elim _ _
     continuous_toFun := continuous_const, continuous_invFun := continuous_const }⟩

private lemma circle_sq_eq_one_iff (z : Circle) : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have hc : (z : ℂ) ^ 2 = 1 := by simpa [Circle.coe_pow] using congrArg (fun w : Circle ↦ (w : ℂ)) h
  exact (sq_eq_one_iff.mp hc).imp Circle.ext Circle.ext

private noncomputable def circleTwoTorsionToIntUnits (z : {w : Circle // w ^ 2 = 1}) : ℤˣ :=
  @ite _ (z.1 = 1) (Classical.propDecidable _) 1 (-1)

private lemma circleTwoTorsionToIntUnits_injective :
    Function.Injective circleTwoTorsionToIntUnits := by
  rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ h
  dsimp [circleTwoTorsionToIntUnits] at h
  have hne : (-1 : Circle) ≠ 1 := fun hc ↦ by
    have := congrArg (fun w : Circle ↦ (w : ℂ)) hc; norm_num at this
  rcases (circle_sq_eq_one_iff z₁).mp hz₁ with rfl | rfl <;>
    rcases (circle_sq_eq_one_iff z₂).mp hz₂ with rfl | rfl <;> simp_all

private lemma intUnitsToCircle_sq (u : ℤˣ) : (TopologicalSpace.intUnitsToCircle u) ^ 2 = 1 := by
  rw [← map_pow, Int.units_sq, map_one]

/-- The dimension of any subtorus `H ≤ (ι → Circle)` over `[Fintype ι]` is at most
`Fintype.card ι`. -/
theorem IsSubtorus.le_card {ι : Type*} [Fintype ι] {H : Subgroup (ι → Circle)} {r : ℕ}
    (h : H.IsSubtorus r) : r ≤ Fintype.card ι := by
  classical
  obtain ⟨e⟩ := h
  let f : (Fin r → ℤˣ) → (ι → ℤˣ) := fun ε i ↦
    circleTwoTorsionToIntUnits ⟨(e (fun k ↦ TopologicalSpace.intUnitsToCircle (ε k))).1 i, by
      have hsq : ((e (fun k ↦ TopologicalSpace.intUnitsToCircle (ε k))).1) ^ 2 = 1 := by
        change (H.subtype.comp e.toMonoidHom _) ^ 2 = 1
        rw [← map_pow, show (fun k : Fin r ↦ TopologicalSpace.intUnitsToCircle (ε k)) ^ 2 = 1 from
          funext fun k ↦ intUnitsToCircle_sq (ε k), map_one]
      exact congrFun hsq i⟩
  have hf : Function.Injective f := fun ε₁ ε₂ hfeq ↦ by
    have hval : (e (fun k ↦ TopologicalSpace.intUnitsToCircle (ε₁ k))).1 =
        (e (fun k ↦ TopologicalSpace.intUnitsToCircle (ε₂ k))).1 :=
      funext fun i ↦ congrArg Subtype.val (circleTwoTorsionToIntUnits_injective (congrFun hfeq i))
    have he := e.injective (Subtype.ext hval)
    exact funext fun k ↦ TopologicalSpace.intUnitsToCircle_injective (congrFun he k)
  have hcard := Fintype.card_le_of_injective f hf
  have hc2 : Fintype.card ℤˣ = 2 := by decide
  simp only [Fintype.card_fun, Fintype.card_fin, hc2] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

/-- Uniqueness of dimension for `Subgroup.IsSubtorus`. -/
theorem IsSubtorus.eq {ι : Type*} {H : Subgroup (ι → Circle)} {r₁ r₂ : ℕ}
    (h₁ : H.IsSubtorus r₁) (h₂ : H.IsSubtorus r₂) : r₁ = r₂ := by
  obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂
  have htop {a b : ℕ} (e : (Fin a → Circle) ≃ₜ* (Fin b → Circle)) :
      (⊤ : Subgroup (Fin b → Circle)).IsSubtorus a :=
    ⟨e.trans { toFun := fun x ↦ ⟨x, mem_top x⟩, invFun := Subtype.val, left_inv := fun _ ↦ rfl
               right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
               continuous_toFun := Continuous.subtype_mk continuous_id _
               continuous_invFun := continuous_subtype_val }⟩
  exact le_antisymm (by simpa using (htop (e₁.trans e₂.symm)).le_card)
    (by simpa using (htop (e₂.trans e₁.symm)).le_card)

/-- *Split-lattice characterization of subtori*: over finite `ι`, a subgroup `H ≤ (ι → Circle)` is
an `r`-subtorus if and only if `H = M.circleTorusHom.range` for a split injective `ℤ`-linear map
`M : (Fin r → ℤ) →ₗ[ℤ] (ι → ℤ)`. -/
theorem isSubtorus_iff_exists_split_circleTorusHom {ι : Type*} [Finite ι]
    {H : Subgroup (ι → Circle)} {r : ℕ} :
    H.IsSubtorus r ↔ ∃ M : (Fin r → ℤ) →ₗ[ℤ] (ι → ℤ),
      (∃ L : (ι → ℤ) →ₗ[ℤ] (Fin r → ℤ), L.comp M = LinearMap.id) ∧
      H = M.circleTorusHom.range := by
  cases nonempty_fintype ι
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨M, ⟨L, hLM⟩, hH⟩ ↦ ?_⟩
  · let φ : (Fin r → Circle) →* (ι → Circle) := H.subtype.comp e.toMonoidHom
    have hφ : Continuous φ := continuous_subtype_val.comp e.continuous
    obtain ⟨M, hM, -⟩ := MonoidHom.existsUnique_circleTorusHom_eq hφ
    have hinj : Function.Injective M.circleTorusHom := by
      rw [hM]; exact Subtype.val_injective.comp e.injective
    have hrange : H = M.circleTorusHom.range := by
      rw [hM]; ext t; simp only [MonoidHom.mem_range, φ, MonoidHom.comp_apply, coe_subtype]
      exact ⟨fun ht ↦ ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)⟩,
        fun ⟨u, hu⟩ ↦ hu ▸ (e u).2⟩
    exact ⟨M, (LinearMap.injective_circleTorusHom_iff_exists_leftInverse M).mp hinj, hrange⟩
  · subst hH
    refine ⟨{
      toFun := M.circleTorusHom.rangeRestrict
      invFun := fun x ↦ L.circleTorusHom x.1
      left_inv := fun u ↦ by
        change (L.circleTorusHom.comp M.circleTorusHom) u = u
        rw [← LinearMap.circleTorusHom_comp, hLM, LinearMap.circleTorusHom_id, MonoidHom.id_apply]
      right_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨u, hu⟩ := x.2
        change M.circleTorusHom (L.circleTorusHom x.1) = x.1
        rw [← hu]
        change M.circleTorusHom ((L.circleTorusHom.comp M.circleTorusHom) u) = M.circleTorusHom u
        rw [← LinearMap.circleTorusHom_comp, hLM, LinearMap.circleTorusHom_id, MonoidHom.id_apply]
      map_mul' := M.circleTorusHom.rangeRestrict.map_mul
      continuous_toFun := Continuous.subtype_mk M.continuous_circleTorusHom _
      continuous_invFun := L.continuous_circleTorusHom.comp continuous_subtype_val }⟩

end Subtorus

/-! ### Elementary Abelian $2$-Subgroups of `(ι → ℤˣ)` -/

section ElemTwoRank

/-- A subgroup `H ≤ (ι → ℤˣ)` has elementary abelian $2$-rank `r` if `(Fin r → ℤˣ) ≃* H`. -/
def IsElemTwoRank {ι : Type*} (H : Subgroup (ι → ℤˣ)) (r : ℕ) : Prop :=
  Nonempty ((Fin r → ℤˣ) ≃* H)

lemma isElemTwoRank_def {ι : Type*} (H : Subgroup (ι → ℤˣ)) (r : ℕ) :
    H.IsElemTwoRank r = Nonempty ((Fin r → ℤˣ) ≃* H) := rfl

theorem isElemTwoRank_iff {ι : Type*} {H : Subgroup (ι → ℤˣ)} {r : ℕ} :
    H.IsElemTwoRank r ↔ Nonempty ((Fin r → ℤˣ) ≃* H) := Iff.rfl

/-- The trivial subgroup `⊥ ≤ (ι → ℤˣ)` has elementary $2$-rank `0`. -/
theorem isElemTwoRank_bot {ι : Type*} : (⊥ : Subgroup (ι → ℤˣ)).IsElemTwoRank 0 :=
  ⟨{ toFun := fun _ ↦ 1, invFun := fun _ ↦ 1
     left_inv := fun u ↦ Subsingleton.elim _ u, right_inv := fun h ↦ Subsingleton.elim _ h
     map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩

/-- Over `[Fintype ι]`, `H.IsElemTwoRank r` implies `r ≤ Fintype.card ι`. -/
theorem IsElemTwoRank.le_card {ι : Type*} [Fintype ι] {H : Subgroup (ι → ℤˣ)} {r : ℕ}
    (h : H.IsElemTwoRank r) : r ≤ Fintype.card ι := by
  classical
  obtain ⟨e⟩ := h
  have hcard := Fintype.card_le_of_injective (fun u : Fin r → ℤˣ ↦ (e u).1)
    (Subtype.val_injective.comp e.injective)
  have hc2 : Fintype.card ℤˣ = 2 := by decide
  simp only [Fintype.card_fun, Fintype.card_fin, hc2] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

/-- Uniqueness of rank for `Subgroup.IsElemTwoRank`. -/
theorem IsElemTwoRank.eq {ι : Type*} {H : Subgroup (ι → ℤˣ)} {r₁ r₂ : ℕ}
    (h₁ : H.IsElemTwoRank r₁) (h₂ : H.IsElemTwoRank r₂) : r₁ = r₂ := by
  obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂
  have hcard := Fintype.card_congr (e₁.trans e₂.symm).toEquiv
  have hc2 : Fintype.card ℤˣ = 2 := by decide
  simp only [Fintype.card_fun, Fintype.card_fin, hc2] at hcard
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard

/-- Associated `ZMod 2`-linear subspace of `ι → ZMod 2` corresponding to `H : Subgroup (ι → ℤˣ)`
under coordinatewise `zmod2MulEquivIntUnits`. -/
def toZMod2Submodule {ι : Type*} (H : Subgroup (ι → ℤˣ)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {u : ι → ZMod 2 |
    (fun i ↦ zmod2MulEquivIntUnits (Multiplicative.ofAdd (u i))) ∈ H}
  zero_mem' := H.one_mem
  add_mem' {u v} hu hv := by
    change (fun i : ι ↦ zmod2MulEquivIntUnits (Multiplicative.ofAdd (u i + v i))) ∈ H
    have hmul : (fun i : ι ↦ zmod2MulEquivIntUnits (Multiplicative.ofAdd (u i + v i))) =
        (fun i ↦ zmod2MulEquivIntUnits (Multiplicative.ofAdd (u i))) *
          (fun i ↦ zmod2MulEquivIntUnits (Multiplicative.ofAdd (v i))) := by
      funext i; simp [ofAdd_add, map_mul]
    rw [hmul]; exact H.mul_mem hu hv
  smul_mem' c u hu := by
    rcases (by revert c; decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
    · rw [zero_smul]; exact H.one_mem
    · rwa [one_smul]

lemma mem_toZMod2Submodule_iff {ι : Type*} {H : Subgroup (ι → ℤˣ)} {u : ι → ZMod 2} :
    u ∈ H.toZMod2Submodule ↔
      (fun i ↦ zmod2MulEquivIntUnits (Multiplicative.ofAdd (u i))) ∈ H := Iff.rfl

/-- Canonical multiplicative equivalence `H ≃* Multiplicative H.toZMod2Submodule`. -/
def mulEquivToZMod2Submodule {ι : Type*} (H : Subgroup (ι → ℤˣ)) :
    H ≃* Multiplicative H.toZMod2Submodule where
  toFun g := Multiplicative.ofAdd ⟨fun i ↦ (zmod2MulEquivIntUnits.symm (g.1 i)).toAdd, by
    rw [mem_toZMod2Submodule_iff]; convert g.2 using 1; funext i; simp⟩
  invFun u := ⟨fun i ↦ zmod2MulEquivIntUnits (Multiplicative.ofAdd ((Multiplicative.toAdd u).1 i)),
    (Multiplicative.toAdd u).2⟩
  left_inv g := Subtype.ext <| funext fun i ↦ by simp
  right_inv u := Multiplicative.toAdd.injective <| Subtype.ext <| funext fun i ↦ by simp
  map_mul' _ _ := Multiplicative.toAdd.injective <| Subtype.ext <| funext fun _ ↦ by
    simp [map_mul, toAdd_mul]

/-- For arbitrary `ι`, `H.IsElemTwoRank r` holds if and only if `Nat.card H = 2 ^ r`. -/
theorem isElemTwoRank_iff_card_eq {ι : Type*} {H : Subgroup (ι → ℤˣ)} {r : ℕ} :
    H.IsElemTwoRank r ↔ Nat.card H = 2 ^ r := by
  have hc2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  refine ⟨fun ⟨e⟩ ↦ by rw [← Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, hc2],
    fun hcard ↦ ?_⟩
  have hpos : 0 < Nat.card H := by rw [hcard]; positivity
  have : Finite H := Nat.finite_of_card_ne_zero hpos.ne'
  have : Finite H.toZMod2Submodule :=
    Finite.of_equiv H (H.mulEquivToZMod2Submodule.toEquiv.trans Multiplicative.toAdd)
  let _ : Fintype H.toZMod2Submodule := Fintype.ofFinite _
  have hW_card : Fintype.card H.toZMod2Submodule = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card, ← hcard]
    exact (Nat.card_congr (H.mulEquivToZMod2Submodule.toEquiv.trans Multiplicative.toAdd)).symm
  have hfinrank : Module.finrank (ZMod 2) H.toZMod2Submodule = r := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := H.toZMod2Submodule)
    rw [hW_card, ZMod.card 2] at h1
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1.symm
  let eLin : (Fin r → ZMod 2) ≃ₗ[ZMod 2] H.toZMod2Submodule :=
    LinearEquiv.ofFinrankEq (Fin r → ZMod 2) H.toZMod2Submodule
      (by rw [Module.finrank_fin_fun, hfinrank])
  let eDom : (Fin r → ℤˣ) ≃* Multiplicative (Fin r → ZMod 2) :=
    { toFun := fun ε ↦ Multiplicative.ofAdd fun k ↦ (zmod2MulEquivIntUnits.symm (ε k)).toAdd
      invFun := fun u k ↦ zmod2MulEquivIntUnits (Multiplicative.ofAdd (Multiplicative.toAdd u k))
      left_inv := fun ε ↦ funext fun k ↦ by simp
      right_inv := fun u ↦ Multiplicative.toAdd.injective <| funext fun k ↦ by simp
      map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective <| funext fun _ ↦ by
        simp [map_mul, toAdd_mul] }
  exact ⟨eDom.trans ((AddEquiv.toMultiplicative eLin.toAddEquiv).trans
    H.mulEquivToZMod2Submodule.symm)⟩

/-- Over finite `ι`, `H.IsElemTwoRank r` holds iff
`Module.finrank (ZMod 2) H.toZMod2Submodule = r`. -/
theorem isElemTwoRank_iff_finrank_eq {ι : Type*} [Finite ι] {H : Subgroup (ι → ℤˣ)} {r : ℕ} :
    H.IsElemTwoRank r ↔ Module.finrank (ZMod 2) H.toZMod2Submodule = r := by
  classical
  cases nonempty_fintype ι
  let _ : Fintype H.toZMod2Submodule := Fintype.ofFinite _
  rw [isElemTwoRank_iff_card_eq]
  have hcard : Nat.card H = 2 ^ Module.finrank (ZMod 2) H.toZMod2Submodule := by
    rw [Nat.card_congr (H.mulEquivToZMod2Submodule.toEquiv.trans Multiplicative.toAdd),
      Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := H.toZMod2Submodule), ZMod.card 2]
  rw [hcard]
  exact ⟨fun h ↦ Nat.pow_right_injective (by norm_num : 2 ≤ 2) h, fun h ↦ h ▸ rfl⟩
end ElemTwoRank
end Subgroup

/-! ### 2. Complex and Real Buchstaber Numbers and Fukukawa--Masuda Inequalities -/

namespace PreAbstractSimplicialComplex
section MomentAngleActions
variable {ι : Type*}
/-- Coordinatewise `(ι → Circle)`-action on `PreAbstractSimplicialComplex.momentAngleComplex`. -/
noncomputable instance instMulActionCircleMomentAngleComplex (K : PreAbstractSimplicialComplex ι) :
    MulAction (ι → Circle) K.momentAngleComplex :=
  inferInstanceAs (MulAction (ι → Circle) (TopologicalSpace.momentAngleComplex K.faceIdeal))

/-- Jointly continuous `(ι → Circle)`-action on `K.momentAngleComplex`. -/
instance instContinuousSMulCircleMomentAngleComplex (K : PreAbstractSimplicialComplex ι) :
    ContinuousSMul (ι → Circle) K.momentAngleComplex :=
  inferInstanceAs (ContinuousSMul (ι → Circle) (TopologicalSpace.momentAngleComplex K.faceIdeal))

/-- Coordinatewise `(ι → ℤˣ)`-action on `PreAbstractSimplicialComplex.realMomentAngleComplex`. -/
noncomputable instance instMulActionIntUnitsRealMomentAngleComplex
    (K : PreAbstractSimplicialComplex ι) : MulAction (ι → ℤˣ) K.realMomentAngleComplex :=
  inferInstanceAs (MulAction (ι → ℤˣ) (TopologicalSpace.realMomentAngleComplex K.faceIdeal))

/-- Continuous-translation `(ι → ℤˣ)`-action on `K.realMomentAngleComplex`. -/
instance instContinuousConstSMulIntUnitsRealMomentAngleComplex
    (K : PreAbstractSimplicialComplex ι) : ContinuousConstSMul (ι → ℤˣ) K.realMomentAngleComplex :=
  inferInstanceAs
    (ContinuousConstSMul (ι → ℤˣ) (TopologicalSpace.realMomentAngleComplex K.faceIdeal))
end MomentAngleActions

section BuchstaberDefs
variable {ι : Type*}
/-- Complex Buchstaber number $s(K)$ of a precomplex `K`. -/
noncomputable def buchstaberNumber (K : PreAbstractSimplicialComplex ι) : ℕ :=
  sSup {r : ℕ | ∃ H : Subgroup (ι → Circle), H.IsSubtorus r ∧ IsCancelSMul H K.momentAngleComplex}

lemma buchstaberNumber_def (K : PreAbstractSimplicialComplex ι) :
    K.buchstaberNumber = sSup {r : ℕ |
      ∃ H : Subgroup (ι → Circle), H.IsSubtorus r ∧ IsCancelSMul H K.momentAngleComplex} := rfl

/-- Real Buchstaber number $s_{\mathbb{R}}(K)$ of a precomplex `K`. -/
noncomputable def realBuchstaberNumber (K : PreAbstractSimplicialComplex ι) : ℕ :=
  sSup {r : ℕ |
    ∃ H : Subgroup (ι → ℤˣ), H.IsElemTwoRank r ∧ IsCancelSMul H K.realMomentAngleComplex}

lemma realBuchstaberNumber_def (K : PreAbstractSimplicialComplex ι) :
    K.realBuchstaberNumber = sSup {r : ℕ |
      ∃ H : Subgroup (ι → ℤˣ), H.IsElemTwoRank r ∧ IsCancelSMul H K.realMomentAngleComplex} := rfl

private lemma zero_mem_buchstaberSet (K : PreAbstractSimplicialComplex ι) :
    0 ∈ {r : ℕ | ∃ H : Subgroup (ι → Circle),
      H.IsSubtorus r ∧ IsCancelSMul H K.momentAngleComplex} :=
  ⟨⊥, Subgroup.isSubtorus_bot,
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun k _ _ ↦ Subsingleton.elim k 1⟩

private lemma zero_mem_realBuchstaberSet (K : PreAbstractSimplicialComplex ι) :
    0 ∈ {r : ℕ | ∃ H : Subgroup (ι → ℤˣ),
      H.IsElemTwoRank r ∧ IsCancelSMul H K.realMomentAngleComplex} :=
  ⟨⊥, Subgroup.isElemTwoRank_bot,
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun k _ _ ↦ Subsingleton.elim k 1⟩

end BuchstaberDefs

section BuchstaberFinite
variable {ι : Type*} [Finite ι]

private lemma bddAbove_buchstaberSet (K : PreAbstractSimplicialComplex ι) :
    BddAbove {r : ℕ | ∃ H : Subgroup (ι → Circle),
      H.IsSubtorus r ∧ IsCancelSMul H K.momentAngleComplex} := by
  cases nonempty_fintype ι; exact ⟨Fintype.card ι, fun _ ⟨_, hH, _⟩ ↦ hH.le_card⟩

private lemma bddAbove_realBuchstaberSet (K : PreAbstractSimplicialComplex ι) :
    BddAbove {r : ℕ | ∃ H : Subgroup (ι → ℤˣ),
      H.IsElemTwoRank r ∧ IsCancelSMul H K.realMomentAngleComplex} := by
  cases nonempty_fintype ι; exact ⟨Fintype.card ι, fun _ ⟨_, hH, _⟩ ↦ hH.le_card⟩

/-- Attainment of `K.buchstaberNumber` by a free subtorus of `(ι → Circle)`. -/
theorem exists_isSubtorus_buchstaberNumber (K : PreAbstractSimplicialComplex ι) :
    ∃ H : Subgroup (ι → Circle),
      H.IsSubtorus K.buchstaberNumber ∧ IsCancelSMul H K.momentAngleComplex :=
  Nat.sSup_mem ⟨0, zero_mem_buchstaberSet K⟩ (bddAbove_buchstaberSet K)

/-- Attainment of `K.realBuchstaberNumber` by a free elementary abelian $2$-subgroup. -/
theorem exists_isElemTwoRank_realBuchstaberNumber (K : PreAbstractSimplicialComplex ι) :
    ∃ H : Subgroup (ι → ℤˣ),
      H.IsElemTwoRank K.realBuchstaberNumber ∧ IsCancelSMul H K.realMomentAngleComplex :=
  Nat.sSup_mem ⟨0, zero_mem_realBuchstaberSet K⟩ (bddAbove_realBuchstaberSet K)

/-- Any free `r`-subtorus on `K.momentAngleComplex` bounds `K.buchstaberNumber` from below. -/
theorem le_buchstaberNumber_of_isSubtorus {K : PreAbstractSimplicialComplex ι}
    {H : Subgroup (ι → Circle)} {r : ℕ} (hH : H.IsSubtorus r)
    (hfree : IsCancelSMul H K.momentAngleComplex) : r ≤ K.buchstaberNumber :=
  le_csSup (bddAbove_buchstaberSet K) ⟨H, hH, hfree⟩

/-- Upper-bound characterization for `K.buchstaberNumber`. -/
theorem buchstaberNumber_le_iff {K : PreAbstractSimplicialComplex ι} {m : ℕ} :
    K.buchstaberNumber ≤ m ↔ ∀ (r : ℕ) (H : Subgroup (ι → Circle)),
      H.IsSubtorus r → IsCancelSMul H K.momentAngleComplex → r ≤ m :=
  (csSup_le_iff (bddAbove_buchstaberSet K) ⟨0, zero_mem_buchstaberSet K⟩).trans
    ⟨fun h r H hH hfree ↦ h r ⟨H, hH, hfree⟩, fun h r ⟨H, hH, hfree⟩ ↦ h r H hH hfree⟩

/-- Any free rank-`r` $2$-subgroup bounds `K.realBuchstaberNumber` from below. -/
theorem le_realBuchstaberNumber_of_isElemTwoRank {K : PreAbstractSimplicialComplex ι}
    {H : Subgroup (ι → ℤˣ)} {r : ℕ} (hH : H.IsElemTwoRank r)
    (hfree : IsCancelSMul H K.realMomentAngleComplex) : r ≤ K.realBuchstaberNumber :=
  le_csSup (bddAbove_realBuchstaberSet K) ⟨H, hH, hfree⟩

/-- Upper-bound characterization for `K.realBuchstaberNumber`. -/
theorem realBuchstaberNumber_le_iff {K : PreAbstractSimplicialComplex ι} {m : ℕ} :
    K.realBuchstaberNumber ≤ m ↔ ∀ (r : ℕ) (H : Subgroup (ι → ℤˣ)),
      H.IsElemTwoRank r → IsCancelSMul H K.realMomentAngleComplex → r ≤ m :=
  (csSup_le_iff (bddAbove_realBuchstaberSet K) ⟨0, zero_mem_realBuchstaberSet K⟩).trans
    ⟨fun h r H hH hfree ↦ h r ⟨H, hH, hfree⟩, fun h r ⟨H, hH, hfree⟩ ↦ h r H hH hfree⟩

private lemma circle_two_torsion_eq_intUnitsToCircle {z : Circle} (hz : z ^ 2 = 1) :
    ∃ u : ℤˣ, TopologicalSpace.intUnitsToCircle u = z := by
  have hc : (z : ℂ) ^ 2 = 1 :=
    by simpa [Circle.coe_pow] using congrArg (fun w : Circle ↦ (w : ℂ)) hz
  rcases sq_eq_one_iff.mp hc with h1 | hm1
  · exact ⟨1, Circle.ext (by simp [h1])⟩
  · exact ⟨-1, Circle.ext (by simp [hm1, Units.val_neg])⟩

/-- *Fukukawa--Masuda first inequality*: $s(K) \le s_{\mathbb{R}}(K)$ via restricting a maximal
free subtorus to its $2$-torsion subgroup on the conjugation-fixed real moment-angle locus. -/
theorem buchstaberNumber_le_realBuchstaberNumber (K : PreAbstractSimplicialComplex ι) :
    K.buchstaberNumber ≤ K.realBuchstaberNumber := by
  obtain ⟨H, ⟨e⟩, hfree⟩ := K.exists_isSubtorus_buchstaberNumber
  let r := K.buchstaberNumber
  have hsq : ∀ (ε : Fin r → ℤˣ) (i : ι),
      ((e (fun k ↦ TopologicalSpace.intUnitsToCircle (ε k))).1 i) ^ 2 = 1 := fun ε i ↦ by
    have h1 : ((e (fun k ↦ TopologicalSpace.intUnitsToCircle (ε k))).1) ^ 2 = 1 := by
      change (H.subtype.comp e.toMonoidHom _) ^ 2 = 1
      rw [← map_pow]
      have h2 : (fun k : Fin r ↦ TopologicalSpace.intUnitsToCircle (ε k)) ^ 2 = 1 := by
        funext k; rw [Pi.pow_apply, ← map_pow, Int.units_sq, map_one]; rfl
      rw [h2, map_one]
    exact congrFun h1 i
  choose ψ_fun hψ_fun using fun (ε : Fin r → ℤˣ) (i : ι) ↦
    circle_two_torsion_eq_intUnitsToCircle (hsq ε i)
  let ψ : (Fin r → ℤˣ) →* (ι → ℤˣ) :=
    { toFun := ψ_fun
      map_one' := funext fun i ↦ TopologicalSpace.intUnitsToCircle_injective <| by
        rw [hψ_fun 1 i, Pi.one_apply, map_one]
        have h1 : (fun k : Fin r ↦ TopologicalSpace.intUnitsToCircle ((1 : Fin r → ℤˣ) k)) = 1 :=
          funext fun _ ↦ map_one _
        rw [h1, map_one]; rfl
      map_mul' := fun ε₁ ε₂ ↦ funext fun i ↦ TopologicalSpace.intUnitsToCircle_injective <| by
        rw [Pi.mul_apply, map_mul, hψ_fun, hψ_fun, hψ_fun]
        have hm : (fun k ↦ TopologicalSpace.intUnitsToCircle ((ε₁ * ε₂) k)) =
            (fun k ↦ TopologicalSpace.intUnitsToCircle (ε₁ k)) *
              (fun k ↦ TopologicalSpace.intUnitsToCircle (ε₂ k)) := funext fun k ↦ map_mul _ _ _
        rw [hm, map_mul]; rfl }
  have hψ_inj : Function.Injective ψ := fun ε₁ ε₂ hε ↦ by
    have hval : (e (fun k ↦ TopologicalSpace.intUnitsToCircle (ε₁ k))).1 =
        (e (fun k ↦ TopologicalSpace.intUnitsToCircle (ε₂ k))).1 := funext fun i ↦ by
      rw [← hψ_fun ε₁ i, ← hψ_fun ε₂ i]
      exact congrArg TopologicalSpace.intUnitsToCircle (congrFun hε i)
    have he := e.injective (Subtype.ext hval)
    exact funext fun k ↦ TopologicalSpace.intUnitsToCircle_injective (congrFun he k)
  have hrank : ψ.range.IsElemTwoRank r :=
    ⟨MulEquiv.ofBijective ψ.rangeRestrict
      ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩⟩
  have hfree_real : IsCancelSMul ψ.range K.realMomentAngleComplex := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    rintro ⟨_, ε, rfl⟩ x hx
    let x' : TopologicalSpace.realMomentAngleComplex K.faceIdeal := x
    have hx' : ψ ε • x' = x' := hx
    have hη := congrArg (TopologicalSpace.realToComplexMomentAngle K.faceIdeal) hx'
    rw [TopologicalSpace.realToComplexMomentAngle_smul] at hη
    have hψ_eq : (fun i ↦ TopologicalSpace.intUnitsToCircle (ψ ε i)) =
        (e (fun k ↦ TopologicalSpace.intUnitsToCircle (ε k))).1 := funext (hψ_fun ε)
    let z' : K.momentAngleComplex := TopologicalSpace.realToComplexMomentAngle K.faceIdeal x'
    have hsmulH : e (fun k ↦ TopologicalSpace.intUnitsToCircle (ε k)) • z' = z' :=
      Subtype.ext <| by rw [hψ_eq] at hη; exact congrArg Subtype.val hη
    have he1 := IsCancelSMul.eq_one_of_smul hsmulH
    have hε1 : ε = 1 := by
      have hu := e.injective (he1.trans (map_one e).symm)
      exact funext fun k ↦ TopologicalSpace.intUnitsToCircle_injective
        ((congrFun hu k).trans (map_one _).symm)
    subst hε1; ext1; exact map_one ψ
  exact le_realBuchstaberNumber_of_isElemTwoRank hrank hfree_real

end BuchstaberFinite

section BuchstaberFintype
variable {ι : Type*} [Fintype ι]

/-- `K.buchstaberNumber` never exceeds `Fintype.card ι`. -/
theorem buchstaberNumber_le_card (K : PreAbstractSimplicialComplex ι) :
    K.buchstaberNumber ≤ Fintype.card ι :=
  buchstaberNumber_le_iff.mpr fun _ _ hH _ ↦ hH.le_card

/-- `K.realBuchstaberNumber` never exceeds `Fintype.card ι`. -/
theorem realBuchstaberNumber_le_card (K : PreAbstractSimplicialComplex ι) :
    K.realBuchstaberNumber ≤ Fintype.card ι :=
  realBuchstaberNumber_le_iff.mpr fun _ _ hH _ ↦ hH.le_card

/-- *Fukukawa--Masuda simplex bound*: for every face `σ ∈ K`,
$s_{\mathbb{R}}(K) \le |\iota| - |\sigma|$. -/
theorem realBuchstaberNumber_le_card_sub_of_mem {K : PreAbstractSimplicialComplex ι}
    {σ : Finset ι} (hσ : σ ∈ K) :
    K.realBuchstaberNumber ≤ Fintype.card ι - σ.card := by
  refine realBuchstaberNumber_le_iff.mpr fun r H hH hfree ↦ ?_
  have hσF : (σ : Set ι) ∈ K.faceIdeal := K.coe_mem_faceIdeal_iff.mpr (Or.inr hσ)
  let x : K.realMomentAngleComplex :=
    TopologicalSpace.realMomentAngleFacePoint K.faceIdeal (σ : Set ι) hσF
  have hstab := TopologicalSpace.stabilizer_realMomentAngleFacePoint K.faceIdeal (σ : Set ι) hσF
  let W₁ := H.toZMod2Submodule
  let W₂ := (Subgroup.piCoord (fun _ : ι ↦ ℤˣ) (σ : Set ι)).toZMod2Submodule
  have hdisj : W₁ ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]; intro u ⟨hu₁, hu₂⟩
    let ε : ι → ℤˣ := fun i ↦ zmod2MulEquivIntUnits (Multiplicative.ofAdd (u i))
    have hεH : ε ∈ H := hu₁
    have hεS : (⟨ε, hεH⟩ : H) • x = x := by
      have hmem : ε ∈ Subgroup.piCoord (fun _ : ι ↦ ℤˣ) (σ : Set ι) := hu₂
      rw [← hstab, MulAction.mem_stabilizer_iff] at hmem
      exact hmem
    have hε1 : (⟨ε, hεH⟩ : H) = 1 := IsCancelSMul.eq_one_of_smul hεS
    funext i
    have hi : ε i = 1 := congrFun (congrArg Subtype.val hε1) i
    exact Multiplicative.ofAdd.injective (zmod2MulEquivIntUnits.injective
      (hi.trans zmod2MulEquivIntUnits_one.symm))
  have hr₁ : Module.finrank (ZMod 2) W₁ = r := Subgroup.isElemTwoRank_iff_finrank_eq.mp hH
  have hr₂ : Module.finrank (ZMod 2) W₂ = σ.card := by
    let f : (σ → ZMod 2) →ₗ[ZMod 2] W₂ :=
      (LinearMap.zeroExtend (ZMod 2) (σ : Set ι)).codRestrict W₂ fun v ↦ by
        rw [Subgroup.mem_toZMod2Submodule_iff, Subgroup.mem_piCoord_iff]
        intro i hi; rw [LinearMap.zeroExtend_apply_notMem v hi]; rfl
    have hbij : Function.Bijective f :=
      ⟨fun v₁ v₂ hv ↦ funext fun i ↦ by
          have := congrFun (congrArg Subtype.val hv) i.1
          simpa [f, LinearMap.zeroExtend_apply_mem _ i.2] using this,
       fun ⟨u, hu⟩ ↦ ⟨fun i ↦ u i.1, Subtype.ext <| funext fun i ↦ by
          change LinearMap.zeroExtend (ZMod 2) (σ : Set ι) (fun j : σ ↦ u j.1) i = u i
          by_cases hi : i ∈ (σ : Set ι)
          · exact LinearMap.zeroExtend_apply_mem _ hi
          · rw [LinearMap.zeroExtend_apply_notMem _ hi]
            have h1 := Subgroup.mem_piCoord_iff.mp hu i hi
            exact (Multiplicative.ofAdd.injective (zmod2MulEquivIntUnits.injective
              (h1.trans zmod2MulEquivIntUnits_one.symm))).symm⟩⟩
    rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [hdisj, finrank_bot, add_zero, hr₁, hr₂] at hadd
  have hle : Module.finrank (ZMod 2) (W₁ ⊔ W₂ : Submodule (ZMod 2) (ι → ZMod 2)) ≤
      Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (W₁ ⊔ W₂)
  omega

end BuchstaberFintype

section EquivInvariance

private lemma faceIdeal_eq_comap_of_equiv {α β : Type*} {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (e : α ≃ β)
    (he : ∀ σ : Finset α, σ ∈ K ↔ σ.map e.toEmbedding ∈ L) (S : Set α) :
    S ∈ K.faceIdeal ↔ e '' S ∈ L.faceIdeal := by
  rw [mem_faceIdeal_iff, mem_faceIdeal_iff]
  refine ⟨fun h τ hτne hτS ↦ ?_, fun h σ hσne hσS ↦ ?_⟩
  · let σ := τ.map e.symm.toEmbedding
    have hσ_mem : σ ∈ K := h hτne.map fun a ha ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨a', ha', rfl⟩ := hτS hb
      simpa using ha'
    have hmap : σ.map e.toEmbedding = τ := by ext b; simp [σ]
    exact hmap ▸ (he σ).mp hσ_mem
  · exact (he σ).mpr (h hσne.map fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
      exact ⟨a, hσS ha, rfl⟩)

private lemma buchstaberNumber_le_of_equiv {α β : Type*} [Finite α] [Finite β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} (f : α ≃ β)
    (hf : ∀ σ : Finset α, σ ∈ K ↔ σ.map f.toEmbedding ∈ L) :
    K.buchstaberNumber ≤ L.buchstaberNumber := by
  refine buchstaberNumber_le_iff.mpr fun r H ⟨eH⟩ hfree ↦ ?_
  let gv : (α → Circle) ≃ₜ* (β → Circle) :=
    { toFun := fun t b ↦ t (f.symm b), invFun := fun s a ↦ s (f a)
      left_inv := fun t ↦ funext fun a ↦ by simp
      right_inv := fun s ↦ funext fun b ↦ by simp
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun b ↦ continuous_apply (f.symm b)
      continuous_invFun := continuous_pi fun a ↦ continuous_apply (f a) }
  let H' : Subgroup (β → Circle) := H.map gv.toMonoidHom
  have hinv_mem : ∀ h' : H', gv.symm h'.1 ∈ H := fun h' ↦ by
    obtain ⟨t, ht, hgt⟩ := Subgroup.mem_map.mp h'.2
    have hgt' : gv t = h'.1 := hgt
    rw [← hgt', gv.symm_apply_apply]; exact ht
  have hH' : H'.IsSubtorus r :=
    ⟨eH.trans
      { toFun := fun h ↦ ⟨gv h.1, Subgroup.mem_map_of_mem _ h.2⟩
        invFun := fun h' ↦ ⟨gv.symm h'.1, hinv_mem h'⟩
        left_inv := fun h ↦ Subtype.ext (gv.symm_apply_apply h.1)
        right_inv := fun h' ↦ Subtype.ext (gv.apply_symm_apply h'.1)
        map_mul' := fun h₁ h₂ ↦ Subtype.ext (gv.map_mul h₁.1 h₂.1)
        continuous_toFun := Continuous.subtype_mk (gv.continuous.comp continuous_subtype_val) _
        continuous_invFun :=
          Continuous.subtype_mk (gv.symm.continuous.comp continuous_subtype_val) hinv_mem }⟩
  have hfree' : IsCancelSMul H' L.momentAngleComplex := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    rintro ⟨_, hs⟩ w hw
    obtain ⟨t, ht, rfl⟩ := Subgroup.mem_map.mp hs
    let z : K.momentAngleComplex := ⟨fun a ↦ w.1 (f a), by
      rw [mem_momentAngleComplex_iff, faceIdeal_eq_comap_of_equiv f hf]
      convert mem_momentAngleComplex_iff.mp w.2 using 1
      ext b; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hb; exact ⟨f.symm b, by simpa using hb, f.apply_symm_apply b⟩⟩
    have htz : (⟨t, ht⟩ : H) • z = z := Subtype.ext <| funext fun a ↦ by
      have hwa := congrFun (congrArg Subtype.val hw) (f a)
      change t a • w.1 (f a) = w.1 (f a)
      have hwa' : gv t (f a) • w.1 (f a) = w.1 (f a) := hwa
      simpa [gv] using hwa'
    have ht1 : t = 1 := congrArg Subtype.val (IsCancelSMul.eq_one_of_smul htz)
    exact Subtype.ext (show gv t = 1 by rw [ht1, map_one])
  exact le_buchstaberNumber_of_isSubtorus hH' hfree'

/-- Relabeling vertices of precomplexes along `e : α ≃ β` preserves `buchstaberNumber`. -/
theorem buchstaberNumber_eq_of_equiv {α β : Type*} [Finite α] [Finite β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} (e : α ≃ β)
    (he : ∀ σ : Finset α, σ ∈ K ↔ σ.map e.toEmbedding ∈ L) :
    K.buchstaberNumber = L.buchstaberNumber :=
  le_antisymm (buchstaberNumber_le_of_equiv e he) (buchstaberNumber_le_of_equiv e.symm fun τ ↦ by
    rw [he (τ.map e.symm.toEmbedding)]
    have hmap : (τ.map e.symm.toEmbedding).map e.toEmbedding = τ := by ext; simp
    rw [hmap])

private lemma realBuchstaberNumber_le_of_equiv {α β : Type*} [Finite α] [Finite β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} (f : α ≃ β)
    (hf : ∀ σ : Finset α, σ ∈ K ↔ σ.map f.toEmbedding ∈ L) :
    K.realBuchstaberNumber ≤ L.realBuchstaberNumber := by
  refine realBuchstaberNumber_le_iff.mpr fun r H ⟨eH⟩ hfree ↦ ?_
  let gv : (α → ℤˣ) ≃* (β → ℤˣ) :=
    { toFun := fun ε b ↦ ε (f.symm b), invFun := fun δ a ↦ δ (f a)
      left_inv := fun ε ↦ funext fun a ↦ by simp
      right_inv := fun δ ↦ funext fun b ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  let H' : Subgroup (β → ℤˣ) := H.map gv.toMonoidHom
  have hH' : H'.IsElemTwoRank r := ⟨eH.trans (H.equivMapOfInjective gv.toMonoidHom gv.injective)⟩
  have hfree' : IsCancelSMul H' L.realMomentAngleComplex := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    rintro ⟨_, hδ⟩ w hw
    obtain ⟨ε, hε, rfl⟩ := Subgroup.mem_map.mp hδ
    let x : K.realMomentAngleComplex := ⟨fun a ↦ w.1 (f a), by
      rw [mem_realMomentAngleComplex_iff, faceIdeal_eq_comap_of_equiv f hf]
      convert mem_realMomentAngleComplex_iff.mp w.2 using 1
      ext b; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hb; exact ⟨f.symm b, by simpa using hb, f.apply_symm_apply b⟩⟩
    have hεx : (⟨ε, hε⟩ : H) • x = x := Subtype.ext <| funext fun a ↦ by
      have hwa := congrFun (congrArg Subtype.val hw) (f a)
      change ε a • w.1 (f a) = w.1 (f a)
      have hwa' : gv ε (f a) • w.1 (f a) = w.1 (f a) := hwa
      simpa [gv] using hwa'
    have hε1 : ε = 1 := congrArg Subtype.val (IsCancelSMul.eq_one_of_smul hεx)
    exact Subtype.ext (show gv ε = 1 by rw [hε1, map_one])
  exact le_realBuchstaberNumber_of_isElemTwoRank hH' hfree'

/-- Relabeling vertices of precomplexes along `e : α ≃ β` preserves `realBuchstaberNumber`. -/
theorem realBuchstaberNumber_eq_of_equiv {α β : Type*} [Finite α] [Finite β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} (e : α ≃ β)
    (he : ∀ σ : Finset α, σ ∈ K ↔ σ.map e.toEmbedding ∈ L) :
    K.realBuchstaberNumber = L.realBuchstaberNumber :=
  le_antisymm (realBuchstaberNumber_le_of_equiv e he)
    (realBuchstaberNumber_le_of_equiv e.symm fun τ ↦ by
      rw [he (τ.map e.symm.toEmbedding)]
      have hmap : (τ.map e.symm.toEmbedding).map e.toEmbedding = τ := by ext; simp
      rw [hmap])

/-- Mapping a precomplex along a bijection `e : α ≃ β` preserves `buchstaberNumber`. -/
theorem buchstaberNumber_map_equiv {α β : Type*} [Finite α] [Finite β] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (e : α ≃ β) :
    (K.map e).buchstaberNumber = K.buchstaberNumber :=
  (buchstaberNumber_eq_of_equiv e fun σ ↦ by
    rw [mem_map_iff]
    have himg : σ.image e = σ.map e.toEmbedding := (Finset.map_eq_image e.toEmbedding σ).symm
    refine ⟨fun h ↦ ⟨σ, h, himg⟩, fun ⟨τ, hτ, heq⟩ ↦ ?_⟩
    exact Finset.image_injective e.injective (heq.trans himg.symm) ▸ hτ).symm

/-- Mapping a precomplex along a bijection `e : α ≃ β` preserves `realBuchstaberNumber`. -/
theorem realBuchstaberNumber_map_equiv {α β : Type*} [Finite α] [Finite β] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (e : α ≃ β) :
    (K.map e).realBuchstaberNumber = K.realBuchstaberNumber :=
  (realBuchstaberNumber_eq_of_equiv e fun σ ↦ by
    rw [mem_map_iff]
    have himg : σ.image e = σ.map e.toEmbedding := (Finset.map_eq_image e.toEmbedding σ).symm
    refine ⟨fun h ↦ ⟨σ, h, himg⟩, fun ⟨τ, hτ, heq⟩ ↦ ?_⟩
    exact Finset.image_injective e.injective (heq.trans himg.symm) ▸ hτ).symm
end EquivInvariance
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section MomentAngleActions
variable {ι : Type*}
/-- Coordinatewise `(ι → Circle)`-action on `AbstractSimplicialComplex.momentAngleComplex`. -/
noncomputable instance instMulActionCircleMomentAngleComplex (K : AbstractSimplicialComplex ι) :
    MulAction (ι → Circle) K.momentAngleComplex :=
  inferInstanceAs (MulAction (ι → Circle) (TopologicalSpace.momentAngleComplex K.faceIdeal))

/-- Jointly continuous `(ι → Circle)`-action on `K.momentAngleComplex`. -/
instance instContinuousSMulCircleMomentAngleComplex (K : AbstractSimplicialComplex ι) :
    ContinuousSMul (ι → Circle) K.momentAngleComplex :=
  inferInstanceAs (ContinuousSMul (ι → Circle) (TopologicalSpace.momentAngleComplex K.faceIdeal))

/-- Coordinatewise `(ι → ℤˣ)`-action on `AbstractSimplicialComplex.realMomentAngleComplex`. -/
noncomputable instance instMulActionIntUnitsRealMomentAngleComplex
    (K : AbstractSimplicialComplex ι) : MulAction (ι → ℤˣ) K.realMomentAngleComplex :=
  inferInstanceAs (MulAction (ι → ℤˣ) (TopologicalSpace.realMomentAngleComplex K.faceIdeal))

/-- Continuous-translation `(ι → ℤˣ)`-action on `K.realMomentAngleComplex`. -/
instance instContinuousConstSMulIntUnitsRealMomentAngleComplex
    (K : AbstractSimplicialComplex ι) : ContinuousConstSMul (ι → ℤˣ) K.realMomentAngleComplex :=
  inferInstanceAs
    (ContinuousConstSMul (ι → ℤˣ) (TopologicalSpace.realMomentAngleComplex K.faceIdeal))
end MomentAngleActions

section BuchstaberDefs
variable {ι : Type*}
/-- Complex Buchstaber number $s(K)$ of an abstract simplicial complex `K`. -/
noncomputable def buchstaberNumber (K : AbstractSimplicialComplex ι) : ℕ :=
  sSup {r : ℕ | ∃ H : Subgroup (ι → Circle), H.IsSubtorus r ∧ IsCancelSMul H K.momentAngleComplex}

lemma buchstaberNumber_def (K : AbstractSimplicialComplex ι) :
    K.buchstaberNumber = sSup {r : ℕ |
      ∃ H : Subgroup (ι → Circle), H.IsSubtorus r ∧ IsCancelSMul H K.momentAngleComplex} := rfl

@[simp, grind =] theorem buchstaberNumber_toPreAbstractSimplicialComplex
    (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.buchstaberNumber = K.buchstaberNumber := rfl

/-- Real Buchstaber number $s_{\mathbb{R}}(K)$ of an abstract simplicial complex `K`. -/
noncomputable def realBuchstaberNumber (K : AbstractSimplicialComplex ι) : ℕ :=
  sSup {r : ℕ |
    ∃ H : Subgroup (ι → ℤˣ), H.IsElemTwoRank r ∧ IsCancelSMul H K.realMomentAngleComplex}

lemma realBuchstaberNumber_def (K : AbstractSimplicialComplex ι) :
    K.realBuchstaberNumber = sSup {r : ℕ |
      ∃ H : Subgroup (ι → ℤˣ), H.IsElemTwoRank r ∧ IsCancelSMul H K.realMomentAngleComplex} := rfl

@[simp, grind =] theorem realBuchstaberNumber_toPreAbstractSimplicialComplex
    (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.realBuchstaberNumber = K.realBuchstaberNumber := rfl
end BuchstaberDefs

section BuchstaberFinite
variable {ι : Type*} [Finite ι]
/-- Attainment of `K.buchstaberNumber` by a free subtorus of `(ι → Circle)`. -/
theorem exists_isSubtorus_buchstaberNumber (K : AbstractSimplicialComplex ι) :
    ∃ H : Subgroup (ι → Circle),
      H.IsSubtorus K.buchstaberNumber ∧ IsCancelSMul H K.momentAngleComplex :=
  K.toPreAbstractSimplicialComplex.exists_isSubtorus_buchstaberNumber

/-- Attainment of `K.realBuchstaberNumber` by a free elementary abelian $2$-subgroup. -/
theorem exists_isElemTwoRank_realBuchstaberNumber (K : AbstractSimplicialComplex ι) :
    ∃ H : Subgroup (ι → ℤˣ),
      H.IsElemTwoRank K.realBuchstaberNumber ∧ IsCancelSMul H K.realMomentAngleComplex :=
  K.toPreAbstractSimplicialComplex.exists_isElemTwoRank_realBuchstaberNumber

/-- Lower bound for `K.buchstaberNumber` from any free `r`-subtorus. -/
theorem le_buchstaberNumber_of_isSubtorus {K : AbstractSimplicialComplex ι}
    {H : Subgroup (ι → Circle)} {r : ℕ} (hH : H.IsSubtorus r)
    (hfree : IsCancelSMul H K.momentAngleComplex) : r ≤ K.buchstaberNumber :=
  K.toPreAbstractSimplicialComplex.le_buchstaberNumber_of_isSubtorus hH hfree

/-- Upper-bound characterization for `K.buchstaberNumber`. -/
theorem buchstaberNumber_le_iff {K : AbstractSimplicialComplex ι} {m : ℕ} :
    K.buchstaberNumber ≤ m ↔ ∀ (r : ℕ) (H : Subgroup (ι → Circle)),
      H.IsSubtorus r → IsCancelSMul H K.momentAngleComplex → r ≤ m :=
  K.toPreAbstractSimplicialComplex.buchstaberNumber_le_iff

/-- Lower bound for `K.realBuchstaberNumber` from any free rank-`r` $2$-subgroup. -/
theorem le_realBuchstaberNumber_of_isElemTwoRank {K : AbstractSimplicialComplex ι}
    {H : Subgroup (ι → ℤˣ)} {r : ℕ} (hH : H.IsElemTwoRank r)
    (hfree : IsCancelSMul H K.realMomentAngleComplex) : r ≤ K.realBuchstaberNumber :=
  K.toPreAbstractSimplicialComplex.le_realBuchstaberNumber_of_isElemTwoRank hH hfree

/-- Upper-bound characterization for `K.realBuchstaberNumber`. -/
theorem realBuchstaberNumber_le_iff {K : AbstractSimplicialComplex ι} {m : ℕ} :
    K.realBuchstaberNumber ≤ m ↔ ∀ (r : ℕ) (H : Subgroup (ι → ℤˣ)),
      H.IsElemTwoRank r → IsCancelSMul H K.realMomentAngleComplex → r ≤ m :=
  K.toPreAbstractSimplicialComplex.realBuchstaberNumber_le_iff

/-- *Fukukawa--Masuda first inequality* on abstract simplicial complexes:
$s(K) \le s_{\mathbb{R}}(K)$. -/
theorem buchstaberNumber_le_realBuchstaberNumber (K : AbstractSimplicialComplex ι) :
    K.buchstaberNumber ≤ K.realBuchstaberNumber :=
  K.toPreAbstractSimplicialComplex.buchstaberNumber_le_realBuchstaberNumber
end BuchstaberFinite

section BuchstaberFintype
variable {ι : Type*} [Fintype ι]
/-- `K.buchstaberNumber ≤ Fintype.card ι`. -/
theorem buchstaberNumber_le_card (K : AbstractSimplicialComplex ι) :
    K.buchstaberNumber ≤ Fintype.card ι :=
  K.toPreAbstractSimplicialComplex.buchstaberNumber_le_card

/-- `K.realBuchstaberNumber ≤ Fintype.card ι`. -/
theorem realBuchstaberNumber_le_card (K : AbstractSimplicialComplex ι) :
    K.realBuchstaberNumber ≤ Fintype.card ι :=
  K.toPreAbstractSimplicialComplex.realBuchstaberNumber_le_card

/-- *Fukukawa--Masuda simplex bound* on abstract simplicial complexes: for `σ ∈ K`,
$s_{\mathbb{R}}(K) \le |\iota| - |\sigma|$. -/
theorem realBuchstaberNumber_le_card_sub_of_mem {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} (hσ : σ ∈ K) :
    K.realBuchstaberNumber ≤ Fintype.card ι - σ.card :=
  K.toPreAbstractSimplicialComplex.realBuchstaberNumber_le_card_sub_of_mem hσ

/-- *Fukukawa--Masuda dimension inequality*: if `1 ≤ n` and `K` has dimension `n - 1`, then
$s(K) \le s_{\mathbb{R}}(K) \le |\iota| - n$. -/
theorem buchstaberNumber_le_and_realBuchstaberNumber_le_of_dimension_eq
    {K : AbstractSimplicialComplex ι} {n : ℕ} (hn : 1 ≤ n)
    (hdim : K.dimension = ((n - 1 : ℕ) : WithBot ℕ∞)) :
    K.buchstaberNumber ≤ K.realBuchstaberNumber ∧
      K.realBuchstaberNumber ≤ Fintype.card ι - n := by
  have hdim' : K.toPreAbstractSimplicialComplex.dimension = ((n - 1 : ℕ) : WithBot ℕ∞) := by
    simpa using hdim
  obtain ⟨σ, hσ, hcard⟩ :=
    PreAbstractSimplicialComplex.exists_face_card_eq_of_dimension_eq hdim'
  have hcard' : σ.card = n := by omega
  exact ⟨K.buchstaberNumber_le_realBuchstaberNumber,
    hcard' ▸ K.realBuchstaberNumber_le_card_sub_of_mem (mem_toPreAbstractSimplicialComplex.mp hσ)⟩
end BuchstaberFintype

section EquivInvariance
/-- Any vertex equivalence `e : α ≃ β` intertwining faces of `K` and `L` preserves
`buchstaberNumber`. -/
theorem buchstaberNumber_eq_of_equiv {α β : Type*} [Finite α] [Finite β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} (e : α ≃ β)
    (he : ∀ σ : Finset α, σ ∈ K ↔ σ.map e.toEmbedding ∈ L) :
    K.buchstaberNumber = L.buchstaberNumber :=
  PreAbstractSimplicialComplex.buchstaberNumber_eq_of_equiv e he

/-- Any vertex equivalence `e : α ≃ β` intertwining faces of `K` and `L` preserves
`realBuchstaberNumber`. -/
theorem realBuchstaberNumber_eq_of_equiv {α β : Type*} [Finite α] [Finite β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} (e : α ≃ β)
    (he : ∀ σ : Finset α, σ ∈ K ↔ σ.map e.toEmbedding ∈ L) :
    K.realBuchstaberNumber = L.realBuchstaberNumber :=
  PreAbstractSimplicialComplex.realBuchstaberNumber_eq_of_equiv e he
end EquivInvariance

/-! ### 3. Characteristic Maps, Minor Determinants, Reduction, and Extreme-Value Theorems -/

section CharMaps

/-- A map `lam : ι → (Fin n → R)` is a *characteristic map* of degree `n` over a commutative ring
`R` on an abstract simplicial complex `K` if for every maximal face (facet) `F` of `K`, the vectors
`(lam i)_{i ∈ F}` form an `R`-module basis of `Fin n → R`. -/
def IsCharMap (R : Type*) [CommRing R] {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ)
    (lam : ι → (Fin n → R)) : Prop :=
  ∀ ⦃F : Finset ι⦄, Maximal (· ∈ K) F → ∃ b : Module.Basis F R (Fin n → R), ∀ i : F, b i = lam i.1

lemma isCharMap_def (R : Type*) [CommRing R] {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ)
    (lam : ι → (Fin n → R)) :
    K.IsCharMap R n lam = (∀ ⦃F : Finset ι⦄, Maximal (· ∈ K) F →
      ∃ b : Module.Basis F R (Fin n → R), ∀ i : F, b i = lam i.1) := rfl

@[simp, grind =] theorem isCharMap_iff {R : Type*} [CommRing R] {ι : Type*}
    {K : AbstractSimplicialComplex ι} {n : ℕ} {lam : ι → (Fin n → R)} :
    K.IsCharMap R n lam ↔ ∀ ⦃F : Finset ι⦄, Maximal (· ∈ K) F →
      ∃ b : Module.Basis F R (Fin n → R), ∀ i : F, b i = lam i.1 := Iff.rfl

/-- `K` admits an integral characteristic map into `Fin n → ℤ`. -/
def AdmitsIntegralCharMap {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∃ lam : ι → (Fin n → ℤ), K.IsCharMap ℤ n lam

lemma admitsIntegralCharMap_def {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ) :
    K.AdmitsIntegralCharMap n = ∃ lam : ι → (Fin n → ℤ), K.IsCharMap ℤ n lam := rfl

@[simp, grind =] theorem admitsIntegralCharMap_iff {ι : Type*} {K : AbstractSimplicialComplex ι}
    {n : ℕ} : K.AdmitsIntegralCharMap n ↔ ∃ lam : ι → (Fin n → ℤ), K.IsCharMap ℤ n lam := Iff.rfl

/-- `K` admits a modulo-`p` characteristic map into `Fin n → ZMod p`. -/
def AdmitsModCharMap {ι : Type*} (K : AbstractSimplicialComplex ι) (p n : ℕ) : Prop :=
  ∃ lam : ι → (Fin n → ZMod p), K.IsCharMap (ZMod p) n lam

lemma admitsModCharMap_def {ι : Type*} (K : AbstractSimplicialComplex ι) (p n : ℕ) :
    K.AdmitsModCharMap p n = ∃ lam : ι → (Fin n → ZMod p), K.IsCharMap (ZMod p) n lam := rfl

@[simp, grind =] theorem admitsModCharMap_iff {ι : Type*} {K : AbstractSimplicialComplex ι}
    {p n : ℕ} :
    K.AdmitsModCharMap p n ↔ ∃ lam : ι → (Fin n → ZMod p), K.IsCharMap (ZMod p) n lam := Iff.rfl

private noncomputable def finEquivFinsetOfOrderEmb {ι : Type*} [LinearOrder ι] {n : ℕ}
    (F : Finset ι) (hF : F.card = n) : Fin n ≃ F :=
  Equiv.ofBijective (fun j ↦ ⟨F.orderEmbOfFin hF j, Finset.orderEmbOfFin_mem F hF j⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ (F.orderEmbOfFin hF).injective (congrArg Subtype.val h), by simp [hF]⟩

private lemma exists_fin_basis_eq_iff_isUnit_det {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → (Fin n → R)) :
    (∃ b : Module.Basis (Fin n) R (Fin n → R), ∀ j : Fin n, b j = v j) ↔
      IsUnit (Matrix.of fun k j ↦ v j k).det := by
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun k j ↦ v j k
  let stdB : Module.Basis (Fin n) R (Fin n → R) := Pi.basisFun R (Fin n)
  have hAv : ∀ j : Fin n, Matrix.toLin' A (stdB j) = v j := fun j ↦ by
    ext k; simp [stdB, Matrix.mulVec, dotProduct, A, Pi.single_apply]
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun hu ↦ ?_⟩
  · let e : (Fin n → R) ≃ₗ[R] (Fin n → R) := stdB.equiv b (Equiv.refl (Fin n))
    have heA : e.toLinearMap = Matrix.toLin' A := stdB.ext fun j ↦ by simp [e, hb j, hAv j]
    have hu_map : IsUnit e.toLinearMap :=
      ⟨⟨e.toLinearMap, e.symm.toLinearMap, LinearMap.ext e.right_inv, LinearMap.ext e.left_inv⟩,
        rfl⟩
    have hdet : IsUnit e.toLinearMap.det := (LinearMap.isUnit_iff_isUnit_det _).mp hu_map
    rwa [heA, LinearMap.det_toLin'] at hdet
  · obtain ⟨u, huA⟩ := (LinearMap.isUnit_iff_isUnit_det (Matrix.toLin' A)).mpr
      (by rwa [LinearMap.det_toLin'])
    let e : (Fin n → R) ≃ₗ[R] (Fin n → R) := LinearEquiv.ofLinearMap (Matrix.toLin' A) (↑u⁻¹)
      (huA ▸ Units.mul_inv u) (huA ▸ Units.inv_mul u)
    exact ⟨stdB.map e, fun j ↦ by simpa [e] using hAv j⟩

/-- *Square minor determinant criterion*: for a linearly ordered vertex type (e.g. `Fin m`) and
`F : Finset ι` of cardinality `F.card = n`, `(lam i)_{i ∈ F}` forms a basis of `Fin n → R` if and
only if the `n × n` column matrix along `F.orderEmbOfFin hF` has unit determinant in `R`. -/
theorem exists_basis_eq_iff_isUnit_det {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]
    {n : ℕ} (lam : ι → (Fin n → R)) (F : Finset ι) (hF : F.card = n) :
    (∃ b : Module.Basis F R (Fin n → R), ∀ i : F, b i = lam i.1) ↔
      IsUnit (Matrix.of fun k j ↦ lam (F.orderEmbOfFin hF j) k).det := by
  let e : Fin n ≃ F := finEquivFinsetOfOrderEmb F hF
  rw [← exists_fin_basis_eq_iff_isUnit_det (fun j ↦ lam (F.orderEmbOfFin hF j))]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b.reindex e.symm, fun j ↦ by
      simpa [e, finEquivFinsetOfOrderEmb] using hb (e j)⟩,
    fun ⟨b', hb'⟩ ↦ ⟨b'.reindex e, fun i ↦ ?_⟩⟩
  have hei : (F.orderEmbOfFin hF) (e.symm i) = i.1 :=
    congrArg Subtype.val (e.apply_symm_apply i)
  simpa [hei] using hb' (e.symm i)

/-- Over a nontrivial commutative ring `R`, `(lam i)_{i ∈ F}` forms a basis of `Fin n → R` iff
`F.card = n` and the ordered `n × n` minor has unit determinant. -/
theorem exists_basis_eq_iff_card_eq_and_isUnit_det {R : Type*} [CommRing R] [Nontrivial R]
    {ι : Type*} [LinearOrder ι] {n : ℕ} (lam : ι → (Fin n → R)) (F : Finset ι) :
    (∃ b : Module.Basis F R (Fin n → R), ∀ i : F, b i = lam i.1) ↔
      ∃ hF : F.card = n, IsUnit (Matrix.of fun k j ↦ lam (F.orderEmbOfFin hF j) k).det := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨hF, hu⟩ ↦ (exists_basis_eq_iff_isUnit_det lam F hF).mpr hu⟩
  have hF : F.card = n := by
    have := Fintype.card_congr (b.indexEquiv (Pi.basisFun R (Fin n)))
    simpa [Fintype.card_coe] using this
  exact ⟨hF, (exists_basis_eq_iff_isUnit_det lam F hF).mp ⟨b, hb⟩⟩

/-- Over a field `𝔽`, `(lam i)_{i ∈ F}` (`F.card = n`) forms a basis of `Fin n → 𝔽` iff the
ordered `n × n` minor determinant is nonzero. -/
theorem exists_basis_eq_iff_det_ne_zero {𝔽 : Type*} [Field 𝔽] {ι : Type*} [LinearOrder ι]
    {n : ℕ} (lam : ι → (Fin n → 𝔽)) (F : Finset ι) (hF : F.card = n) :
    (∃ b : Module.Basis F 𝔽 (Fin n → 𝔽), ∀ i : F, b i = lam i.1) ↔
      (Matrix.of fun k j ↦ lam (F.orderEmbOfFin hF j) k).det ≠ 0 :=
  (exists_basis_eq_iff_isUnit_det lam F hF).trans isUnit_iff_ne_zero

/-- *Equivalence between `IsCharMap` and `IsUnimodularlySplit`* on pure `(n - 1)`-dimensional
complexes (`1 ≤ n`). -/
theorem isCharMap_iff_isUnimodularlySplit {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (hn : 1 ≤ n)
    (hK : K.toPreAbstractSimplicialComplex.IsPure (n - 1)) (lam : ι → (Fin n → R)) :
    K.IsCharMap R n lam ↔ K.IsUnimodularlySplit (LinearMap.charLinearMap R lam) := by
  classical
  let Λ := LinearMap.charLinearMap R lam
  rw [isCharMap_iff, isUnimodularlySplit_iff]
  refine ⟨fun hchar σ hσ ↦ ?_, fun hsplit F hmax ↦ ?_⟩
  · obtain ⟨F, hFK, hσF, hFcard⟩ := hK.exists_coface (mem_toPreAbstractSimplicialComplex.mpr hσ)
    have hmax : Maximal (· ∈ K) F := ⟨mem_toPreAbstractSimplicialComplex.mp hFK, fun τ hτ hFτ ↦
      (Finset.eq_of_subset_of_card_le hFτ
        (by have := hK.card_le (mem_toPreAbstractSimplicialComplex.mpr hτ); omega)).symm.le⟩
    obtain ⟨b, hb⟩ := hchar hmax
    let eqv : (Fin n → R) ≃ₗ[R] (F → R) :=
      b.repr.trans (Finsupp.linearEquivFunOnFinite R R F)
    have hrF : eqv.toLinearMap.comp (Λ.faceRestrict F) = LinearMap.id := by
      refine LinearMap.ext fun u ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.faceRestrict_apply_eq_sum, map_sum, LinearMap.id_apply]
      conv_rhs => rw [Pi.eq_sum_classicalSingle u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.charLinearMap_classicalSingle, ← hb i]
      congr 1; funext j
      by_cases hij : j = i
      · subst hij
        simp [eqv, Module.Basis.repr_self, Pi.classicalSingle_eq_same]
      · simp [eqv, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij,
          Pi.classicalSingle_eq_of_ne hij]
    exact LinearMap.exists_leftInverse_faceRestrict_of_subset (Finset.coe_subset.mpr hσF)
      ⟨eqv.toLinearMap, hrF⟩
  · have hmax' : Maximal (· ∈ K.toPreAbstractSimplicialComplex) F := hmax
    have hFcard : F.card = n := by have := hK.card_eq_of_maximal hmax'; omega
    let e : F ≃ Fin n := Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hFcard)
    have hbij := LinearMap.bijective_faceRestrict_of_exists_leftInverse e (hsplit F hmax.prop)
    let eqv : (F → R) ≃ₗ[R] (Fin n → R) := LinearEquiv.ofBijective (Λ.faceRestrict F) hbij
    refine ⟨(Pi.basisFun R F).map eqv, fun i ↦ ?_⟩
    rw [Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.ofBijective_apply,
      ← Pi.classicalSingle_eq_single, LinearMap.faceRestrict_classicalSingle,
      LinearMap.charLinearMap_classicalSingle]

/-- `LinearMap.lsum` form of `isCharMap_iff_isUnimodularlySplit` under `[DecidableEq ι]`. -/
theorem isCharMap_iff_isUnimodularlySplit_lsum {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {K : AbstractSimplicialComplex ι} {n : ℕ} (hn : 1 ≤ n)
    (hK : K.toPreAbstractSimplicialComplex.IsPure (n - 1)) (lam : ι → (Fin n → R)) :
    K.IsCharMap R n lam ↔ K.IsUnimodularlySplit
      (LinearMap.lsum R (fun _ : ι ↦ R) ℕ (fun i ↦ LinearMap.smulRight LinearMap.id (lam i))) := by
  rw [← LinearMap.charLinearMap_eq_lsum R lam]
  exact isCharMap_iff_isUnimodularlySplit hn hK lam

/-- Functoriality of `IsCharMap` along any ring homomorphism `f : S →+* R` out of a nontrivial
commutative ring `S`. -/
theorem IsCharMap.map_ringHom {S R : Type*} [CommRing S] [Nontrivial S] [CommRing R]
    (f : S →+* R) {ι : Type*} {K : AbstractSimplicialComplex ι} {n : ℕ}
    {lam : ι → (Fin n → S)} (h : K.IsCharMap S n lam) :
    K.IsCharMap R n (fun i k ↦ f (lam i k)) := by
  intro F hmax
  obtain ⟨b, hb⟩ := h hmax
  have hcard : Fintype.card F = n := by
    simpa using Fintype.card_congr (b.indexEquiv (Pi.basisFun S (Fin n)))
  let e : Fin n ≃ F := (Fintype.equivFinOfCardEq hcard).symm
  have hS : ∃ b' : Module.Basis (Fin n) S (Fin n → S), ∀ j : Fin n, b' j = lam (e j).1 :=
    ⟨b.reindex e.symm, fun j ↦ by simpa using hb (e j)⟩
  have huS : IsUnit (Matrix.of fun k j ↦ lam (e j).1 k).det :=
    (exists_fin_basis_eq_iff_isUnit_det _).mp hS
  have huR : IsUnit (Matrix.of fun k j ↦ f (lam (e j).1 k)).det := by
    have hdet : (Matrix.of fun k j ↦ f (lam (e j).1 k)).det =
        f (Matrix.of fun k j ↦ lam (e j).1 k).det := (RingHom.map_det f _).symm
    rw [hdet]; exact huS.map f
  obtain ⟨bR, hbR⟩ := (exists_fin_basis_eq_iff_isUnit_det
    (fun j k ↦ f (lam (e j).1 k))).mpr huR
  exact ⟨bR.reindex e, fun i ↦ by simpa using hbR (e.symm i)⟩

/-- Entrywise reduction modulo `m` takes an integral characteristic map `IsCharMap ℤ n lam` to a
modulo-`m` characteristic map `IsCharMap (ZMod m) n`. -/
theorem IsCharMap.modCast {ι : Type*} {K : AbstractSimplicialComplex ι} {n : ℕ}
    {lam : ι → (Fin n → ℤ)} (h : K.IsCharMap ℤ n lam) (m : ℕ) :
    K.IsCharMap (ZMod m) n (fun i k ↦ (lam i k : ZMod m)) :=
  h.map_ringHom (Int.castRingHom (ZMod m))

/-- Every complex admitting an integral characteristic map admits a modulo-`m` characteristic map
for every modulus `m : ℕ` (in particular every prime `p`). -/
theorem AdmitsIntegralCharMap.admitsModCharMap {ι : Type*} {K : AbstractSimplicialComplex ι}
    {n : ℕ} (h : K.AdmitsIntegralCharMap n) (m : ℕ) : K.AdmitsModCharMap m n := by
  rcases h with ⟨_, hlam⟩; exact ⟨_, hlam.modCast m⟩

end CharMaps

section ExtremeValue

private lemma exists_maximal_face_card_eq {ι : Type*} [Nonempty ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (hn : 1 ≤ n)
    (hK : K.toPreAbstractSimplicialComplex.IsPure (n - 1)) :
    ∃ F : Finset ι, Maximal (· ∈ K) F ∧ F.card = n := by
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨F, hFK, -, hFcard⟩ :=
    hK.exists_coface (mem_toPreAbstractSimplicialComplex.mpr (K.singleton_mem i₀))
  refine ⟨F, ⟨mem_toPreAbstractSimplicialComplex.mp hFK, fun τ hτ hFτ ↦
    (Finset.eq_of_subset_of_card_le hFτ
      (by have := hK.card_le (mem_toPreAbstractSimplicialComplex.mpr hτ); omega)).symm.le⟩,
    by omega⟩

private lemma range_circleTorusHom_eq_ker {ι : Type*} [Fintype ι] {r n : ℕ}
    (M : (Fin r → ℤ) →ₗ[ℤ] (ι → ℤ)) (L : (ι → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (Λ : (ι → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (S : (Fin n → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hΛM : Λ.comp M = 0) (hsplit : M.comp L + S.comp Λ = LinearMap.id) :
    M.circleTorusHom.range = Λ.circleTorusHom.ker := by
  ext t; rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ht ↦ ⟨L.circleTorusHom t, ?_⟩⟩
  · rw [← hu, ← MonoidHom.comp_apply, ← LinearMap.circleTorusHom_comp, hΛM,
      LinearMap.circleTorusHom_zero, MonoidHom.one_apply]
  · have h := DFunLike.congr_fun (congrArg LinearMap.circleTorusHom hsplit) t
    rw [LinearMap.circleTorusHom_add, LinearMap.circleTorusHom_id, MonoidHom.id_apply,
      LinearMap.circleTorusHom_comp, LinearMap.circleTorusHom_comp, MonoidHom.comp_apply,
      MonoidHom.comp_apply, ht, map_one, mul_one] at h
    exact h

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- *Extreme-value characterization of the Buchstaber number*: for a pure `(n - 1)`-dimensional
abstract simplicial complex `K` on a nonempty finite vertex set `ι` (`1 ≤ n`),
$s(K) = |\iota| - n$ if and only if `K` admits an integral characteristic map into `ℤ^n`. -/
theorem buchstaberNumber_eq_card_sub_iff_admitsIntegralCharMap
    {K : AbstractSimplicialComplex ι} {n : ℕ} (hn : 1 ≤ n)
    (hK : K.toPreAbstractSimplicialComplex.IsPure (n - 1)) :
    K.buchstaberNumber = Fintype.card ι - n ↔ K.AdmitsIntegralCharMap n := by
  obtain ⟨F₀, hF₀max, hF₀card⟩ := exists_maximal_face_card_eq hn hK
  have hn_le : n ≤ Fintype.card ι := hF₀card ▸ F₀.card_le_univ
  have hub : K.buchstaberNumber ≤ Fintype.card ι - n :=
    K.buchstaberNumber_le_realBuchstaberNumber.trans
      (hF₀card ▸ K.realBuchstaberNumber_le_card_sub_of_mem hF₀max.prop)
  set r := Fintype.card ι - n
  refine ⟨fun heq ↦ ?_, fun ⟨lam, hlam⟩ ↦ le_antisymm hub ?_⟩
  · obtain ⟨H, hH, hfree⟩ := K.exists_isSubtorus_buchstaberNumber
    rw [heq] at hH
    obtain ⟨M, ⟨L, hLM⟩, rfl⟩ := Subgroup.isSubtorus_iff_exists_split_circleTorusHom.mp hH
    let P : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.id - M.comp L
    have hP_idem : ∀ y ∈ LinearMap.range P, P y = y := by
      rintro _ ⟨u, rfl⟩; change (u - M (L u)) - M (L (u - M (L u))) = u - M (L u)
      rw [map_sub, show L (M (L u)) = L u from LinearMap.congr_fun hLM (L u), sub_self, map_zero,
        sub_zero]
    have hL_vanish : ∀ y ∈ LinearMap.range P, L y = 0 := by
      rintro _ ⟨u, rfl⟩; change L (u - M (L u)) = 0
      rw [map_sub, show L (M (L u)) = L u from LinearMap.congr_fun hLM (L u), sub_self]
    let eDir : ((Fin r → ℤ) × LinearMap.range P) ≃ₗ[ℤ] (ι → ℤ) :=
      { toFun := fun p ↦ M p.1 + p.2.1
        invFun := fun u ↦ (L u, ⟨P u, LinearMap.mem_range_self P u⟩)
        left_inv := fun ⟨v, y, hy⟩ ↦ Prod.ext
          (by simp [show L (M v) = v from LinearMap.congr_fun hLM v, hL_vanish y hy])
          (Subtype.ext <| by
            change P (M v + y) = y
            have hPM : P (M v) = 0 := by
              change M v - M (L (M v)) = 0
              rw [show L (M v) = v from LinearMap.congr_fun hLM v, sub_self]
            rw [map_add, hPM, zero_add, hP_idem y hy])
        right_inv := fun u ↦ by change M (L u) + (u - M (L u)) = u; abel
        map_add' := fun _ _ ↦ by simp; abel
        map_smul' := fun c p ↦ by
          change M (c • p.1) + c • p.2.1 = c • (M p.1 + p.2.1); rw [map_smul, smul_add] }
    have : Module.Free ℤ (LinearMap.range P) := Module.free_of_finite_type_torsion_free'
    have hfinrank : Module.finrank ℤ (LinearMap.range P) = n := by
      have h1 := eDir.finrank_eq
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h1
      omega
    let bP := Module.Free.chooseBasis ℤ (LinearMap.range P)
    have hbP : Fintype.card (Module.Free.ChooseBasisIndex ℤ (LinearMap.range P)) = n := by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hfinrank]
    let eRange : LinearMap.range P ≃ₗ[ℤ] (Fin n → ℤ) :=
      bP.repr.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ _).trans
        (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFinOfCardEq hbP).symm))
    let Λ : (ι → ℤ) →ₗ[ℤ] (Fin n → ℤ) := eRange.toLinearMap.comp P.rangeRestrict
    let S : (Fin n → ℤ) →ₗ[ℤ] (ι → ℤ) := (LinearMap.range P).subtype.comp eRange.symm.toLinearMap
    have hΛM : Λ.comp M = 0 := LinearMap.ext fun v ↦ by
      have hPM : P (M v) = 0 := by
        change M v - M (L (M v)) = 0
        rw [show L (M v) = v from LinearMap.congr_fun hLM v, sub_self]
      change eRange ⟨P (M v), _⟩ = 0
      rw [show (⟨P (M v), _⟩ : LinearMap.range P) = 0 from Subtype.ext hPM, map_zero]
    have hsplit : M.comp L + S.comp Λ = LinearMap.id := LinearMap.ext fun u ↦ by
      have hSΛ : S (Λ u) = P u := by
        change (eRange.symm (eRange ⟨P u, _⟩)).1 = P u; rw [eRange.symm_apply_apply]
      change M (L u) + S (Λ u) = u; rw [hSΛ]; change M (L u) + (u - M (L u)) = u; abel
    rw [range_circleTorusHom_eq_ker M L Λ S hΛM hsplit] at hfree
    have hΛ_split : K.IsUnimodularlySplit Λ :=
      (TopologicalSpace.isCancelSMul_ker_circleTorusHom_momentAngleComplex_iff Λ K.faceIdeal).mp
        hfree
    refine ⟨fun i ↦ Λ (Pi.classicalSingle i 1), ?_⟩
    rw [isCharMap_iff_isUnimodularlySplit hn hK, ← LinearMap.eq_charLinearMap_classicalSingle Λ]
    exact hΛ_split
  · let Λ := LinearMap.charLinearMap ℤ lam
    have hΛ_split : K.IsUnimodularlySplit Λ :=
      (isCharMap_iff_isUnimodularlySplit hn hK lam).mp hlam
    let eF₀ : F₀ ≃ Fin n := Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hF₀card)
    have hbij := LinearMap.bijective_faceRestrict_of_exists_leftInverse eF₀
      (isUnimodularlySplit_iff.mp hΛ_split F₀ hF₀max.prop)
    let eqvF₀ : (F₀ → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := LinearEquiv.ofBijective (Λ.faceRestrict F₀) hbij
    let S : (Fin n → ℤ) →ₗ[ℤ] (ι → ℤ) :=
      (LinearMap.zeroExtend ℤ (F₀ : Set ι)).comp eqvF₀.symm.toLinearMap
    have hΛS : Λ.comp S = LinearMap.id := LinearMap.ext fun v ↦ eqvF₀.apply_symm_apply v
    let Q' : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.id - S.comp Λ
    have hQ'_mem : ∀ u : ι → ℤ, Q' u ∈ LinearMap.ker Λ := fun u ↦ by
      rw [LinearMap.mem_ker]; change Λ (u - S (Λ u)) = 0
      rw [map_sub, show Λ (S (Λ u)) = Λ u from LinearMap.congr_fun hΛS (Λ u), sub_self]
    let eDir : (LinearMap.ker Λ × (Fin n → ℤ)) ≃ₗ[ℤ] (ι → ℤ) :=
      { toFun := fun p ↦ p.1.1 + S p.2
        invFun := fun u ↦ (⟨Q' u, hQ'_mem u⟩, Λ u)
        left_inv := fun ⟨⟨y, hy⟩, v⟩ ↦ Prod.ext
          (Subtype.ext <| by
            change (y + S v) - S (Λ (y + S v)) = y
            rw [map_add, LinearMap.mem_ker.mp hy, zero_add,
              show Λ (S v) = v from LinearMap.congr_fun hΛS v, add_sub_cancel_right])
          (by change Λ (y + S v) = v; rw [map_add, LinearMap.mem_ker.mp hy, zero_add]
              exact LinearMap.congr_fun hΛS v)
        right_inv := fun u ↦ by change (u - S (Λ u)) + S (Λ u) = u; abel
        map_add' := fun _ _ ↦ by simp; abel
        map_smul' := fun c p ↦ by
          change c • p.1.1 + S (c • p.2) = c • (p.1.1 + S p.2); rw [map_smul, smul_add] }
    have : Module.Free ℤ (LinearMap.ker Λ) := Module.free_of_finite_type_torsion_free'
    have hfinrank : Module.finrank ℤ (LinearMap.ker Λ) = r := by
      have h1 := eDir.finrank_eq
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h1
      omega
    let bK := Module.Free.chooseBasis ℤ (LinearMap.ker Λ)
    have hbK : Fintype.card (Module.Free.ChooseBasisIndex ℤ (LinearMap.ker Λ)) = r := by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hfinrank]
    let eKer : (Fin r → ℤ) ≃ₗ[ℤ] LinearMap.ker Λ :=
      (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFinOfCardEq hbK)).trans
        ((Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm.trans bK.repr.symm)
    let M : (Fin r → ℤ) →ₗ[ℤ] (ι → ℤ) := (LinearMap.ker Λ).subtype.comp eKer.toLinearMap
    let L : (ι → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
      eKer.symm.toLinearMap.comp (Q'.codRestrict (LinearMap.ker Λ) hQ'_mem)
    have hLM : L.comp M = LinearMap.id := LinearMap.ext fun v ↦ by
      have hQ'k : Q' (M v) = (eKer v).1 := by
        change (eKer v).1 - S (Λ (eKer v).1) = (eKer v).1
        rw [LinearMap.mem_ker.mp (eKer v).2, map_zero, sub_zero]
      have hsub : (⟨Q' (M v), hQ'_mem (M v)⟩ : LinearMap.ker Λ) = eKer v := Subtype.ext hQ'k
      change eKer.symm ⟨Q' (M v), hQ'_mem (M v)⟩ = v
      rw [hsub, eKer.symm_apply_apply]
    have hΛM : Λ.comp M = 0 := LinearMap.ext fun v ↦ (eKer v).2
    have hsplit : M.comp L + S.comp Λ = LinearMap.id := LinearMap.ext fun u ↦ by
      have hML : M (L u) = Q' u := by
        change (eKer (eKer.symm ⟨Q' u, _⟩)).1 = Q' u; rw [eKer.apply_symm_apply]
      change M (L u) + S (Λ u) = u; rw [hML]; change (u - S (Λ u)) + S (Λ u) = u; abel
    have hker : Λ.circleTorusHom.ker = M.circleTorusHom.range :=
      (range_circleTorusHom_eq_ker M L Λ S hΛM hsplit).symm
    have hsub : (Λ.circleTorusHom.ker).IsSubtorus r :=
      Subgroup.isSubtorus_iff_exists_split_circleTorusHom.mpr ⟨M, ⟨L, hLM⟩, hker⟩
    have hfree : IsCancelSMul Λ.circleTorusHom.ker K.momentAngleComplex :=
      (TopologicalSpace.isCancelSMul_ker_circleTorusHom_momentAngleComplex_iff Λ K.faceIdeal).mpr
        hΛ_split
    exact K.le_buchstaberNumber_of_isSubtorus hsub hfree

/-- *Extreme-value characterization of the real Buchstaber number*: for a pure
`(n - 1)`-dimensional abstract simplicial complex `K` on a nonempty finite vertex set `ι`
(`1 ≤ n`), $s_{\mathbb{R}}(K) = |\iota| - n$ if and only if `K` admits a mod-$2$ characteristic map
into `(ZMod 2)^n`. -/
theorem realBuchstaberNumber_eq_card_sub_iff_admitsModTwoCharMap
    {K : AbstractSimplicialComplex ι} {n : ℕ} (hn : 1 ≤ n)
    (hK : K.toPreAbstractSimplicialComplex.IsPure (n - 1)) :
    K.realBuchstaberNumber = Fintype.card ι - n ↔ K.AdmitsModCharMap 2 n := by
  obtain ⟨F₀, hF₀max, hF₀card⟩ := exists_maximal_face_card_eq hn hK
  have hn_le : n ≤ Fintype.card ι := hF₀card ▸ F₀.card_le_univ
  have hub : K.realBuchstaberNumber ≤ Fintype.card ι - n :=
    hF₀card ▸ K.realBuchstaberNumber_le_card_sub_of_mem hF₀max.prop
  set r := Fintype.card ι - n
  refine ⟨fun heq ↦ ?_, fun ⟨lam, hlam⟩ ↦ le_antisymm hub ?_⟩
  · obtain ⟨H, hH, hfree⟩ := K.exists_isElemTwoRank_realBuchstaberNumber
    rw [heq] at hH
    let W := H.toZMod2Submodule
    have hrW : Module.finrank (ZMod 2) W = r := Subgroup.isElemTwoRank_iff_finrank_eq.mp hH
    have hrQ : Module.finrank (ZMod 2) ((ι → ZMod 2) ⧸ W) = n := by
      have hadd := Submodule.finrank_quotient_add_finrank W
      rw [hrW, Module.finrank_fintype_fun_eq_card] at hadd; omega
    let eQ : ((ι → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hrQ, Module.finrank_fin_fun])
    let Λ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := eQ.toLinearMap.comp W.mkQ
    have hker : Λ.intUnitsHom.ker = H := by
      ext ε; rw [LinearMap.mem_ker_intUnitsHom_iff, LinearMap.mem_ker]
      change eQ (W.mkQ _) = 0 ↔ _
      rw [← map_zero eQ, eQ.injective.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Subgroup.mem_toZMod2Submodule_iff]
      convert Iff.rfl using 2; funext i; simp
    rw [← hker] at hfree
    have hΛ_split : K.IsUnimodularlySplit Λ :=
      (TopologicalSpace.isCancelSMul_ker_intUnitsHom_realMomentAngleComplex_iff_isUnimodularlySplit
        Λ K.faceIdeal).mp hfree
    refine ⟨fun i ↦ Λ (Pi.classicalSingle i 1), ?_⟩
    rw [isCharMap_iff_isUnimodularlySplit hn hK, ← LinearMap.eq_charLinearMap_classicalSingle Λ]
    exact hΛ_split
  · let Λ := LinearMap.charLinearMap (ZMod 2) lam
    have hΛ_split : K.IsUnimodularlySplit Λ :=
      (isCharMap_iff_isUnimodularlySplit hn hK lam).mp hlam
    obtain ⟨b, hb⟩ := hlam hF₀max
    have hsurj : Function.Surjective Λ := fun v ↦ by
      refine ⟨LinearMap.zeroExtend (ZMod 2) (F₀ : Set ι)
        ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) F₀) (b.repr v)), ?_⟩
      change Λ.faceRestrict F₀ _ = v
      rw [LinearMap.faceRestrict_apply_eq_sum]
      conv_rhs => rw [← b.sum_repr v]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [LinearMap.charLinearMap_classicalSingle, ← hb i]; rfl
    have hker_rank : Module.finrank (ZMod 2) (LinearMap.ker Λ) = r := by
      have hrk := LinearMap.finrank_range_add_finrank_ker Λ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
        Module.finrank_fintype_fun_eq_card] at hrk
      omega
    have hker_sub : Λ.intUnitsHom.ker.toZMod2Submodule = LinearMap.ker Λ := by
      ext u; rw [Subgroup.mem_toZMod2Submodule_iff, LinearMap.mem_ker_intUnitsHom_iff]
      convert Iff.rfl using 2; funext i; simp
    have hrank : Λ.intUnitsHom.ker.IsElemTwoRank r :=
      Subgroup.isElemTwoRank_iff_finrank_eq.mpr (hker_sub ▸ hker_rank)
    have hfree : IsCancelSMul Λ.intUnitsHom.ker K.realMomentAngleComplex :=
      (TopologicalSpace.isCancelSMul_ker_intUnitsHom_realMomentAngleComplex_iff_isUnimodularlySplit
        Λ K.faceIdeal).mpr hΛ_split
    exact K.le_realBuchstaberNumber_of_isElemTwoRank hrank hfree

end ExtremeValue

/-! ### 4. Concrete Benchmarks on Simplex Boundaries and Full Simplices -/

section Benchmarks
private lemma isPure_standardSuccSimplexBoundary (m : ℕ) :
    (standardSuccSimplexBoundary m).toPreAbstractSimplicialComplex.IsPure m := by
  rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.isPure_simplexBoundary (by simp)

/-- The boundary complex `standardSuccSimplexBoundary m` of the standard `(m + 1)`-simplex admits
an integral characteristic map into `Fin (m + 1) → ℤ`. -/
theorem admitsIntegralCharMap_standardSuccSimplexBoundary (m : ℕ) :
    (standardSuccSimplexBoundary m).AdmitsIntegralCharMap (m + 1) := by
  let Λ := TopologicalSpace.stdSimplexCharMap (m + 1)
  refine ⟨fun i ↦ Λ (Pi.classicalSingle i 1), ?_⟩
  rw [isCharMap_iff_isUnimodularlySplit (Nat.succ_le_succ (Nat.zero_le m))
    (isPure_standardSuccSimplexBoundary m), ← LinearMap.eq_charLinearMap_classicalSingle Λ]
  refine (TopologicalSpace.isUnimodularlySplit_stdSimplexCharMap (m + 1)).mono fun S hS ↦ ?_
  change S < Set.univ; rw [Set.ssubset_univ_iff]
  have hS' : S ∈ (PreAbstractSimplicialComplex.simplexBoundary
      (Finset.univ : Finset (Fin (m + 2)))).faceIdeal := by
    rwa [← standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  rwa [PreAbstractSimplicialComplex.mem_faceIdeal_simplexBoundary_univ_iff] at hS'

/-- For every `m : ℕ`, `(standardSuccSimplexBoundary m).buchstaberNumber = 1`. -/
@[simp] theorem buchstaberNumber_standardSuccSimplexBoundary (m : ℕ) :
    (standardSuccSimplexBoundary m).buchstaberNumber = 1 := by
  simpa using (buchstaberNumber_eq_card_sub_iff_admitsIntegralCharMap
    (n := m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (isPure_standardSuccSimplexBoundary m)).mpr
    (admitsIntegralCharMap_standardSuccSimplexBoundary m)

/-- For every `m : ℕ`, `(standardSuccSimplexBoundary m).realBuchstaberNumber = 1`. -/
@[simp] theorem realBuchstaberNumber_standardSuccSimplexBoundary (m : ℕ) :
    (standardSuccSimplexBoundary m).realBuchstaberNumber = 1 := by
  simpa using (realBuchstaberNumber_eq_card_sub_iff_admitsModTwoCharMap
    (n := m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (isPure_standardSuccSimplexBoundary m)).mpr
    ((admitsIntegralCharMap_standardSuccSimplexBoundary m).admitsModCharMap 2)

/-- On `(⊤ : AbstractSimplicialComplex ι)`, both complex and real Buchstaber numbers vanish. -/
theorem buchstaberNumber_top_eq_zero {ι : Type*} [Finite ι] [Nonempty ι] :
    (⊤ : AbstractSimplicialComplex ι).buchstaberNumber = 0 ∧
      (⊤ : AbstractSimplicialComplex ι).realBuchstaberNumber = 0 := by
  cases nonempty_fintype ι
  have huniv : (Finset.univ : Finset ι) ∈ (⊤ : AbstractSimplicialComplex ι) :=
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty
  have hr : (⊤ : AbstractSimplicialComplex ι).realBuchstaberNumber ≤ 0 := by
    simpa using (⊤ : AbstractSimplicialComplex ι).realBuchstaberNumber_le_card_sub_of_mem huniv
  have hc := (⊤ : AbstractSimplicialComplex ι).buchstaberNumber_le_realBuchstaberNumber.trans hr
  exact ⟨Nat.eq_zero_of_le_zero hc, Nat.eq_zero_of_le_zero hr⟩
end Benchmarks
end AbstractSimplicialComplex
