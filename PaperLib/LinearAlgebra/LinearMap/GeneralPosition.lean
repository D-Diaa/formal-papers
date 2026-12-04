module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Babai–Frankl General-Position Linear Projections of Subspaces

A linear map `φ : V →ₗ[F] W` between vector spaces over a division ring `F` is *in general
position* with respect to an indexed family of subspaces `U : ι → Submodule F V`
(`LinearMap.InGeneralPositionWith φ U`) when every image `(U i).map φ` achieves the maximum
dimension compatible with `U i` and `W`:
`Module.finrank F ↥((U i).map φ) = min (Module.finrank F ↥(U i)) (Module.finrank F W)`.

Combining this property on `A`, `B`, and `A ⊔ B` with Grassmann's dimension identity preserves the
intersection dimension `finrank F ↥(A.map φ ⊓ B.map φ) = finrank F ↥(A ⊓ B)` (and in particular
disjointness `A ⊓ B = ⊥`). Over a field `F`, Babai–Frankl's iterative quotient-avoidance argument
constructs such a linear map `φ : V →ₗ[F] W` whenever `finrank F V ≤ finrank F W` or
`Nat.card ι < ENat.card F`, hence under the product bound
`((finrank F V - finrank F W) * (Nat.card ι + 1) : ℕ) < ENat.card F`, and unconditionally over
infinite fields.

## Main declarations

* `LinearMap.InGeneralPositionWith`, `LinearMap.inGeneralPositionWith_def`,
  `LinearMap.inGeneralPositionWith_iff`, `LinearMap.InGeneralPositionWith.apply`,
  `LinearMap.InGeneralPositionWith.finrank_map_eq_of_le`,
  `LinearMap.InGeneralPositionWith.finrank_map_eq_right`: definition, unfolding API, and
  dimension-preservation consequences.
* `LinearMap.InGeneralPositionWith.comp_index`, `LinearMap.InGeneralPositionWith.comp_injective`,
  `LinearMap.InGeneralPositionWith.comp_injective_left`,
  `LinearMap.InGeneralPositionWith.of_injective`,
  `LinearMap.inGeneralPositionWith_comp_linearEquiv_left`,
  `LinearMap.inGeneralPositionWith_comp_linearEquiv_right`,
  `LinearMap.inGeneralPositionWith_comp_linearEquiv_right_map`,
  `LinearMap.inGeneralPositionWith_of_isEmpty`: reindexing, injective composition, injective-map
  sufficiency, linear-equivalence invariance, and empty-index vacuity.
* `Submodule.finrank_map_inf_eq_finrank_inf`, `Submodule.map_inf_eq_bot_iff_inf_eq_bot`,
  `LinearMap.InGeneralPositionWith.finrank_map_inf_eq`: Grassmann intersection-dimension and
  trivial-intersection preservation helpers.
* `LinearMap.exists_inGeneralPositionWith_of_card_lt`,
  `LinearMap.exists_inGeneralPositionWith_of_mul_lt`,
  `LinearMap.exists_inGeneralPositionWith`: Babai–Frankl subspace general-position projection
  theorems under cardinality, product, and infinite-field hypotheses.
* `LinearMap.not_exists_inGeneralPositionWith_zmod_two`,
  `LinearMap.exists_inGeneralPositionWith_fin_three_rat`: sharpness over `ZMod 2` and positive
  witness from `Fin 3 → ℚ` to `Fin 2 → ℚ`.
-/

public section

section InGeneralPositionWithAPI

namespace LinearMap

section Basic

variable {F V W ι : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A linear map `φ : V →ₗ[F] W` is in general position with respect to an indexed family of
subspaces `U : ι → Submodule F V` if for every `i`, the image `(U i).map φ` has dimension
`min (Module.finrank F ↥(U i)) (Module.finrank F W)`. On infinite-dimensional spaces,
`Module.finrank` takes the default value `0`. -/
def InGeneralPositionWith (φ : V →ₗ[F] W) (U : ι → Submodule F V) : Prop :=
  ∀ i, Module.finrank F ↥((U i).map φ) = min (Module.finrank F ↥(U i)) (Module.finrank F W)

/-- Definitional unfolding of `LinearMap.InGeneralPositionWith`. -/
theorem inGeneralPositionWith_def (φ : V →ₗ[F] W) (U : ι → Submodule F V) :
    φ.InGeneralPositionWith U =
      ∀ i, Module.finrank F ↥((U i).map φ) =
        min (Module.finrank F ↥(U i)) (Module.finrank F W) := by
  rfl

/-- Characterization of `LinearMap.InGeneralPositionWith` as a universal quantifier over indices. -/
@[simp, grind =]
theorem inGeneralPositionWith_iff (φ : V →ₗ[F] W) (U : ι → Submodule F V) :
    φ.InGeneralPositionWith U ↔
      ∀ i, Module.finrank F ↥((U i).map φ) =
        min (Module.finrank F ↥(U i)) (Module.finrank F W) := by
  rfl

namespace InGeneralPositionWith

/-- Evaluating `φ.InGeneralPositionWith U` at index `i` yields the dimension formula for
`(U i).map φ`. -/
theorem apply {φ : V →ₗ[F] W} {U : ι → Submodule F V}
    (h : φ.InGeneralPositionWith U) (i : ι) :
    Module.finrank F ↥((U i).map φ) = min (Module.finrank F ↥(U i)) (Module.finrank F W) := by
  exact h i

/-- When `Module.finrank F ↥(U i) ≤ Module.finrank F W`, a general-position map `φ` preserves the
dimension of `U i`: `Module.finrank F ↥((U i).map φ) = Module.finrank F ↥(U i)`. -/
theorem finrank_map_eq_of_le {φ : V →ₗ[F] W} {U : ι → Submodule F V}
    (h : φ.InGeneralPositionWith U) {i : ι} (hle : Module.finrank F ↥(U i) ≤ Module.finrank F W) :
    Module.finrank F ↥((U i).map φ) = Module.finrank F ↥(U i) := by
  rw [h.apply i, min_eq_left hle]

/-- When `Module.finrank F W ≤ Module.finrank F ↥(U i)`, a general-position map `φ` maps `U i` to
a subspace of dimension `Module.finrank F W`. -/
theorem finrank_map_eq_right {φ : V →ₗ[F] W} {U : ι → Submodule F V}
    (h : φ.InGeneralPositionWith U) {i : ι} (hle : Module.finrank F W ≤ Module.finrank F ↥(U i)) :
    Module.finrank F ↥((U i).map φ) = Module.finrank F W := by
  rw [h.apply i, min_eq_right hle]

/-- Pulling back the index set along any map `f : κ → ι` preserves general position. -/
theorem comp_index {κ : Type*} {φ : V →ₗ[F] W} {U : ι → Submodule F V}
    (h : φ.InGeneralPositionWith U) (f : κ → ι) :
    φ.InGeneralPositionWith (U ∘ f) := by
  exact fun k ↦ h.apply (f k)

/-- Precomposing `φ : V →ₗ[F] W` with an injective linear map `ψ : V' →ₗ[F] V` yields a map in
general position with `U : ι → Submodule F V'` whenever `φ` is in general position with the
pushforward family `fun i ↦ (U i).map ψ`. -/
theorem comp_injective {V' : Type*} [AddCommGroup V'] [Module F V']
    {φ : V →ₗ[F] W} {ψ : V' →ₗ[F] V} {U : ι → Submodule F V'}
    (h : φ.InGeneralPositionWith (fun i ↦ (U i).map ψ)) (hψ : Function.Injective ψ) :
    (φ.comp ψ).InGeneralPositionWith U := by
  intro i
  rw [Submodule.map_comp, h.apply i, (Submodule.equivMapOfInjective ψ hψ (U i)).finrank_eq]

/-- Postcomposing `φ : V →ₗ[F] W` with an injective linear map `ψ : W →ₗ[F] W'` into a space of
equal `Module.finrank` preserves general position. -/
theorem comp_injective_left {W' : Type*} [AddCommGroup W'] [Module F W']
    {φ : V →ₗ[F] W} {U : ι → Submodule F V} (h : φ.InGeneralPositionWith U)
    {ψ : W →ₗ[F] W'} (hψ : Function.Injective ψ) (hdim : Module.finrank F W' = Module.finrank F W) :
    (ψ.comp φ).InGeneralPositionWith U := by
  intro i
  rw [Submodule.map_comp, ← (Submodule.equivMapOfInjective ψ hψ ((U i).map φ)).finrank_eq,
    h.apply i, hdim]

/-- An injective linear map between finite-dimensional spaces is in general position with every
family of subspaces. -/
theorem of_injective [FiniteDimensional F V] [FiniteDimensional F W]
    {φ : V →ₗ[F] W} {U : ι → Submodule F V} (hφ : Function.Injective φ) :
    φ.InGeneralPositionWith U := by
  intro i
  have hmap : Module.finrank F ↥((U i).map φ) = Module.finrank F ↥(U i) :=
    (Submodule.equivMapOfInjective φ hφ (U i)).finrank_eq.symm
  have hle : Module.finrank F ↥(U i) ≤ Module.finrank F W :=
    (Submodule.finrank_le (U i)).trans (LinearMap.finrank_le_finrank_of_injective hφ)
  rw [hmap, min_eq_left hle]

end InGeneralPositionWith

/-- Postcomposing `φ` with a linear equivalence `e : W ≃ₗ[F] W'` preserves and reflects general
position with respect to `U`. -/
theorem inGeneralPositionWith_comp_linearEquiv_left {W' : Type*} [AddCommGroup W'] [Module F W']
    (e : W ≃ₗ[F] W') (φ : V →ₗ[F] W) (U : ι → Submodule F V) :
    (e.toLinearMap.comp φ).InGeneralPositionWith U ↔ φ.InGeneralPositionWith U := by
  simp only [inGeneralPositionWith_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Submodule.map_comp, LinearEquiv.finrank_map_eq, e.finrank_eq]

/-- Precomposing `φ` with a linear equivalence `e : V' ≃ₗ[F] V` preserves and reflects general
position when pulling `U` back along `e`. -/
theorem inGeneralPositionWith_comp_linearEquiv_right {V' : Type*} [AddCommGroup V'] [Module F V']
    (e : V' ≃ₗ[F] V) (φ : V →ₗ[F] W) (U : ι → Submodule F V) :
    (φ.comp e.toLinearMap).InGeneralPositionWith (fun i ↦ (U i).comap e.toLinearMap) ↔
      φ.InGeneralPositionWith U := by
  simp only [inGeneralPositionWith_iff]
  refine forall_congr' fun i ↦ ?_
  have hmap : ((U i).comap e.toLinearMap).map (φ.comp e.toLinearMap) = (U i).map φ := by
    rw [Submodule.map_comp, Submodule.map_comap_eq_of_surjective e.surjective]
  have hfin : Module.finrank F ↥((U i).comap e.toLinearMap) = Module.finrank F ↥(U i) := by
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  rw [hmap, hfin]

/-- Precomposing `φ` with a linear equivalence `e : V' ≃ₗ[F] V` turns general position with `U`
into general position of `φ` with the pushforward family `fun i ↦ (U i).map e.toLinearMap`. -/
theorem inGeneralPositionWith_comp_linearEquiv_right_map {V' : Type*} [AddCommGroup V']
    [Module F V'] (e : V' ≃ₗ[F] V) (φ : V →ₗ[F] W) (U : ι → Submodule F V') :
    (φ.comp e.toLinearMap).InGeneralPositionWith U ↔
      φ.InGeneralPositionWith (fun i ↦ (U i).map e.toLinearMap) := by
  simp only [inGeneralPositionWith_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Submodule.map_comp, LinearEquiv.finrank_map_eq]

/-- Every linear map is vacuously in general position with an empty-indexed family of subspaces. -/
theorem inGeneralPositionWith_of_isEmpty [IsEmpty ι] (φ : V →ₗ[F] W) (U : ι → Submodule F V) :
    φ.InGeneralPositionWith U := by
  exact fun i ↦ isEmptyElim i

end Basic

end LinearMap

namespace Submodule

variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W]

/-- Grassmann intersection-dimension preservation: if `φ : V →ₗ[F] W` from a finite-dimensional
space `V` preserves the dimensions of `A`, `B`, and `A ⊔ B`, then it preserves the dimension of
`A ⊓ B` under `map`. -/
theorem finrank_map_inf_eq_finrank_inf (φ : V →ₗ[F] W) {A B : Submodule F V}
    (hA : Module.finrank F ↥(A.map φ) = Module.finrank F ↥A)
    (hB : Module.finrank F ↥(B.map φ) = Module.finrank F ↥B)
    (hAB : Module.finrank F ↥((A ⊔ B).map φ) = Module.finrank F ↥(A ⊔ B)) :
    Module.finrank F ↥(A.map φ ⊓ B.map φ) = Module.finrank F ↥(A ⊓ B) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (A.map φ) (B.map φ)
  rw [← Submodule.map_sup, hAB, hA, hB] at h2
  omega

/-- If `φ : V →ₗ[F] W` from a finite-dimensional space `V` preserves the dimensions of `A`, `B`,
and `A ⊔ B`, then the images `A.map φ` and `B.map φ` intersect trivially if and only if `A` and
`B` intersect trivially. -/
theorem map_inf_eq_bot_iff_inf_eq_bot (φ : V →ₗ[F] W) {A B : Submodule F V}
    (hA : Module.finrank F ↥(A.map φ) = Module.finrank F ↥A)
    (hB : Module.finrank F ↥(B.map φ) = Module.finrank F ↥B)
    (hAB : Module.finrank F ↥((A ⊔ B).map φ) = Module.finrank F ↥(A ⊔ B)) :
    A.map φ ⊓ B.map φ = ⊥ ↔ A ⊓ B = ⊥ := by
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero,
    finrank_map_inf_eq_finrank_inf φ hA hB hAB]

end Submodule

namespace LinearMap

/-- If `φ : V →ₗ[F] W` from a finite-dimensional space `V` is in general position with `U` and
`A, B, A ⊔ B` all appear in `U` with `Module.finrank F ↥(A ⊔ B) ≤ Module.finrank F W`, then `φ`
preserves the intersection dimension
`Module.finrank F ↥(A.map φ ⊓ B.map φ) = Module.finrank F ↥(A ⊓ B)`. -/
theorem InGeneralPositionWith.finrank_map_inf_eq {F V W ι : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W]
    {φ : V →ₗ[F] W} {U : ι → Submodule F V} (h : φ.InGeneralPositionWith U)
    {i j k : ι} {A B : Submodule F V} (hi : U i = A) (hj : U j = B) (hk : U k = A ⊔ B)
    (hdim : Module.finrank F ↥(A ⊔ B) ≤ Module.finrank F W) :
    Module.finrank F ↥(A.map φ ⊓ B.map φ) = Module.finrank F ↥(A ⊓ B) := by
  have hA_le : Module.finrank F ↥A ≤ Module.finrank F ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_left
  have hB_le : Module.finrank F ↥B ≤ Module.finrank F ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  exact Submodule.finrank_map_inf_eq_finrank_inf φ
    (hi ▸ h.finrank_map_eq_of_le (hi.symm ▸ hA_le.trans hdim))
    (hj ▸ h.finrank_map_eq_of_le (hj.symm ▸ hB_le.trans hdim))
    (hk ▸ h.finrank_map_eq_of_le (hk.symm ▸ hdim))

end LinearMap

end InGeneralPositionWithAPI

section BabaiFrankl

namespace LinearMap

private lemma exists_inGeneralPositionWith_of_finrank_le
    {F V W ι : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (U : ι → Submodule F V) (hle : Module.finrank F V ≤ Module.finrank F W) :
    ∃ φ : V →ₗ[F] W, φ.InGeneralPositionWith U := by
  let bV := Module.finBasis F V
  let bW := Module.finBasis F W
  let emb : Fin (Module.finrank F V) → Fin (Module.finrank F W) := Fin.castLE hle
  have hemb : Function.Injective emb := Fin.castLE_injective hle
  have hli : LinearIndependent F (fun j ↦ bW (emb j)) := bW.linearIndependent.comp emb hemb
  let φ : V →ₗ[F] W :=
    (Finsupp.linearCombination F (fun j ↦ bW (emb j))).comp bV.repr.toLinearMap
  have hφ : Function.Injective φ :=
    hli.finsuppLinearCombination_injective.comp bV.repr.injective
  exact ⟨φ, InGeneralPositionWith.of_injective hφ⟩

private lemma exists_inGeneralPositionWith_of_card_lt_aux
    {F W ι : Type*} [Field F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] [Finite ι]
    (hcard : Nat.card ι < ENat.card F) :
    ∀ (d : ℕ) (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (U : ι → Submodule F V),
      Module.finrank F V - Module.finrank F W = d →
      ∃ φ : V →ₗ[F] W, φ.InGeneralPositionWith U := by
  intro d
  induction d with
  | zero =>
    intro V _ _ _ U hd
    exact exists_inGeneralPositionWith_of_finrank_le U (Nat.sub_eq_zero_iff_le.mp hd)
  | succ d ih =>
    intro V _ _ _ U hd
    by_cases hι : IsEmpty ι
    · exact ⟨0, inGeneralPositionWith_of_isEmpty 0 U⟩
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
      have hV_gt : Module.finrank F W < Module.finrank F V := by omega
      have hV_pos : 0 < Module.finrank F V := Nat.zero_lt_of_lt hV_gt
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) hV_pos
      cases nonempty_fintype ι
      let p : ι → Submodule F V := fun i ↦ if U i = ⊤ then ⊥ else U i
      have hp : ∀ i, p i ≠ ⊤ := fun i ↦ by
        dsimp only [p]
        split_ifs with htop
        · exact bot_ne_top
        · exact htop
      have hcard' : ((Finset.univ : Finset ι).card : ℕ∞) < ENat.card F := by
        simpa [Finset.card_univ, Nat.card_eq_fintype_card] using hcard
      have hss := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p hp hcard'
      obtain ⟨v, hv⟩ : ∃ v : V, ∀ i, v ∉ p i := by
        simpa [Set.ssubset_univ_iff, Set.iUnion_eq_univ_iff] using hss
      have hv0 : v ≠ 0 := fun hv0 ↦ hv i₀ (hv0 ▸ (p i₀).zero_mem)
      let L : Submodule F V := F ∙ v
      let π : V →ₗ[F] (V ⧸ L) := L.mkQ
      have hL_dim : Module.finrank F L = 1 := finrank_span_singleton hv0
      have hquot_add := Submodule.finrank_quotient_add_finrank L
      have hquot_dim : Module.finrank F (V ⧸ L) = Module.finrank F V - 1 := by omega
      have hd' : Module.finrank F (V ⧸ L) - Module.finrank F W = d := by omega
      obtain ⟨ψ, hψ⟩ := ih (V ⧸ L) (fun i ↦ (U i).map π) hd'
      refine ⟨ψ.comp π, ?_⟩
      intro i
      rw [Submodule.map_comp, hψ.apply i]
      have hπ_dim : Module.finrank F ↥((U i).map π) =
          min (Module.finrank F ↥(U i)) (Module.finrank F (V ⧸ L)) := by
        by_cases htop : U i = ⊤
        · have hmap_top : (U i).map π = ⊤ := by
            rw [htop, Submodule.map_top, LinearMap.range_eq_top]
            exact Submodule.mkQ_surjective L
          rw [hmap_top, finrank_top, htop, finrank_top, hquot_dim]
          omega
        · have hvU : v ∉ U i := by
            have hvi := hv i
            simpa [p, htop] using hvi
          have hdisj : Disjoint (U i) (LinearMap.ker π) := by
            rw [Submodule.ker_mkQ]
            exact Submodule.disjoint_span_singleton_of_notMem hvU
          have hinj : Function.Injective (π.domRestrict (U i)) :=
            LinearMap.injective_domRestrict_iff.mpr hdisj
          have hmap_eq : Module.finrank F ↥((U i).map π) = Module.finrank F ↥(U i) := by
            rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]
          have hle_quot : Module.finrank F ↥(U i) ≤ Module.finrank F (V ⧸ L) := by
            have hlt := Submodule.finrank_lt htop
            omega
          rw [hmap_eq, min_eq_left hle_quot]
      rw [hπ_dim]
      omega

/-- **Babai–Frankl general-position linear projection theorem (cardinality threshold)**: over a
field `F`, for any finite family `U : ι → Submodule F V` of subspaces of a finite-dimensional
space `V` and any finite-dimensional target space `W`, if either
`Module.finrank F V ≤ Module.finrank F W` or `Nat.card ι < ENat.card F`, then there exists a
linear map `φ : V →ₗ[F] W` in general position with `U`. -/
theorem exists_inGeneralPositionWith_of_card_lt {F V W ι : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Finite ι] (U : ι → Submodule F V)
    (hcard : Module.finrank F V ≤ Module.finrank F W ∨ Nat.card ι < ENat.card F) :
    ∃ φ : V →ₗ[F] W, φ.InGeneralPositionWith U := by
  rcases hcard with hle | hlt
  · exact exists_inGeneralPositionWith_of_finrank_le U hle
  · exact exists_inGeneralPositionWith_of_card_lt_aux hlt
      (Module.finrank F V - Module.finrank F W) V U rfl

/-- **Babai–Frankl general-position linear projection theorem (product bound)**: if
`((Module.finrank F V - Module.finrank F W) * (Nat.card ι + 1) : ℕ) < ENat.card F`, then there
exists a linear map `φ : V →ₗ[F] W` in general position with `U`. -/
theorem exists_inGeneralPositionWith_of_mul_lt {F V W ι : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Finite ι] (U : ι → Submodule F V)
    (hcard : ((Module.finrank F V - Module.finrank F W) * (Nat.card ι + 1) : ℕ) < ENat.card F) :
    ∃ φ : V →ₗ[F] W, φ.InGeneralPositionWith U := by
  by_cases hle : Module.finrank F V ≤ Module.finrank F W
  · exact exists_inGeneralPositionWith_of_card_lt U (Or.inl hle)
  · have hpos : 1 ≤ Module.finrank F V - Module.finrank F W := by omega
    have hlt_nat : Nat.card ι < (Module.finrank F V - Module.finrank F W) * (Nat.card ι + 1) := by
      calc Nat.card ι < Nat.card ι + 1 := Nat.lt_succ_self _
        _ = 1 * (Nat.card ι + 1) := (one_mul _).symm
        _ ≤ (Module.finrank F V - Module.finrank F W) * (Nat.card ι + 1) :=
          Nat.mul_le_mul_right _ hpos
    have hlt : (Nat.card ι : ℕ∞) < ENat.card F :=
      lt_trans (Nat.cast_lt.mpr hlt_nat) hcard
    exact exists_inGeneralPositionWith_of_card_lt U (Or.inr hlt)

/-- **Babai–Frankl general-position linear projection theorem (infinite field)**: over any infinite
field `F`, every finite family `U : ι → Submodule F V` of subspaces of a finite-dimensional space
`V` admits a linear map `φ : V →ₗ[F] W` in general position with `U`. -/
theorem exists_inGeneralPositionWith {F V W ι : Type*} [Field F] [Infinite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Finite ι] (U : ι → Submodule F V) :
    ∃ φ : V →ₗ[F] W, φ.InGeneralPositionWith U := by
  refine exists_inGeneralPositionWith_of_card_lt U (Or.inr ?_)
  rw [ENat.card_eq_top_of_infinite]
  exact ENat.natCast_lt_top (Nat.card ι)

end LinearMap

end BabaiFrankl

section Witnesses

namespace LinearMap

private lemma zmodTwo_vec_ne_zero (v : Fin 2 → ZMod 2) (h : v 0 = 1 ∨ v 1 = 1) : v ≠ 0 := by
  intro hv
  rcases h with h0 | h1
  · have hv0 := congrFun hv 0; simp [h0] at hv0
  · have hv1 := congrFun hv 1; simp [h1] at hv1

private lemma zmodTwo_apply_eq_one_of_ne_zero {y : Fin 1 → ZMod 2} (hy : y ≠ 0) : y 0 = 1 := by
  have hy0 : y 0 ≠ 0 := fun h ↦ hy (by ext i; fin_cases i; exact h)
  match h : y 0 with
  | 0 => exact absurd h hy0
  | 1 => rfl

/-- Sharpness witness over `ZMod 2`: for the three one-dimensional subspaces `span {![1, 0]}`,
`span {![0, 1]}`, and `span {![1, 1]}` of `Fin 2 → ZMod 2`, no linear map
`φ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2)` satisfies `φ.InGeneralPositionWith U`,
witnessing that the field-cardinality condition cannot be dropped. -/
theorem not_exists_inGeneralPositionWith_zmod_two :
    let U : Fin 3 → Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
      ![Submodule.span (ZMod 2) {![(1 : ZMod 2), 0]},
        Submodule.span (ZMod 2) {![(0 : ZMod 2), 1]},
        Submodule.span (ZMod 2) {![(1 : ZMod 2), 1]}]
    (∀ i, Module.finrank (ZMod 2) ↥(U i) = 1) ∧
      ¬ ∃ φ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2), φ.InGeneralPositionWith U := by
  intro U
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact finrank_span_singleton (zmodTwo_vec_ne_zero _ (Or.inl rfl))
    · exact finrank_span_singleton (zmodTwo_vec_ne_zero _ (Or.inr rfl))
    · exact finrank_span_singleton (zmodTwo_vec_ne_zero _ (Or.inl rfl))
  · rintro ⟨φ, hφ⟩
    have hmap_ne_bot : ∀ i : Fin 3, (U i).map φ ≠ ⊥ := by
      intro i hbot
      have hdim : Module.finrank (ZMod 2) ↥((U i).map φ) = 1 := by
        rw [hφ.apply i, Module.finrank_fin_fun]
        have hUi : Module.finrank (ZMod 2) ↥(U i) = 1 := by
          fin_cases i <;> exact finrank_span_singleton (zmodTwo_vec_ne_zero _ (by simp))
        rw [hUi]
        decide
      rw [hbot, finrank_bot] at hdim
      exact one_ne_zero hdim.symm
    have hne : ∀ v : Fin 2 → ZMod 2, ∀ i : Fin 3, U i = Submodule.span (ZMod 2) {v} → φ v ≠ 0 := by
      intro v i hi hv0
      apply hmap_ne_bot i
      rw [hi, Submodule.map_span, Set.image_singleton, hv0, Submodule.span_zero_singleton]
    have h10 : φ ![1, 0] ≠ 0 := hne ![1, 0] 0 rfl
    have h01 : φ ![0, 1] ≠ 0 := hne ![0, 1] 1 rfl
    have h11 : φ ![1, 1] ≠ 0 := hne ![1, 1] 2 rfl
    have hy0 : (φ ![1, 0]) 0 = 1 := zmodTwo_apply_eq_one_of_ne_zero h10
    have hy1 : (φ ![0, 1]) 0 = 1 := zmodTwo_apply_eq_one_of_ne_zero h01
    have hsum : (![1, 0] : Fin 2 → ZMod 2) + ![0, 1] = ![1, 1] := by
      ext j; fin_cases j <;> decide
    have hzero : (φ ![1, 1]) 0 = 0 := by
      rw [← hsum, map_add, Pi.add_apply, hy0, hy1]
      decide
    exact h11 (by ext j; fin_cases j; exact hzero)

private lemma plane_finrank_eq_two (u v : Fin 3 → ℚ)
    (hli : LinearIndependent ℚ ![u, v]) :
    Module.finrank ℚ ↥(Submodule.span ℚ ({u, v} : Set (Fin 3 → ℚ))) = 2 := by
  have hrange : Set.range ![u, v] = ({u, v} : Set (Fin 3 → ℚ)) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma not_mem_span_pair_coord {u v w : Fin 3 → ℚ} {k : Fin 3}
    (hu : u k = 0) (hv : v k = 0) (hw : w k ≠ 0) :
    w ∉ Submodule.span ℚ ({u, v} : Set (Fin 3 → ℚ)) := by
  intro hm
  rcases Submodule.mem_span_pair.mp hm with ⟨a, b, hab⟩
  have hk := congrFun hab k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu, hv, mul_zero, add_zero] at hk
  exact hw hk.symm

/-- Concrete positive witness from `Fin 3 → ℚ` to `Fin 2 → ℚ` with four pairwise distinct
two-dimensional planes, all projected surjectively onto `Fin 2 → ℚ` by a map in general
position. -/
theorem exists_inGeneralPositionWith_fin_three_rat :
    ∃ (U : Fin 4 → Submodule ℚ (Fin 3 → ℚ)) (φ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
      (∀ i, Module.finrank ℚ ↥(U i) = 2) ∧
      (∀ i j, i ≠ j → U i ≠ U j) ∧
      φ.InGeneralPositionWith U ∧
      ∀ i, (U i).map φ = ⊤ := by
  let e0 : Fin 3 → ℚ := ![1, 0, 0]
  let e1 : Fin 3 → ℚ := ![0, 1, 0]
  let e2 : Fin 3 → ℚ := ![0, 0, 1]
  let w0 : Fin 3 → ℚ := ![1, 0, -1]
  let w1 : Fin 3 → ℚ := ![0, 1, -1]
  let U : Fin 4 → Submodule ℚ (Fin 3 → ℚ) := fun i ↦ match i with
    | 0 => Submodule.span ℚ {e0, e1}
    | 1 => Submodule.span ℚ {e0, e2}
    | 2 => Submodule.span ℚ {e1, e2}
    | 3 => Submodule.span ℚ {w0, w1}
  have hli0 : LinearIndependent ℚ ![e0, e1] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrFun hab 0; have h1 := congrFun hab 1
    exact ⟨by simpa [e0, e1] using h0, by simpa [e0, e1] using h1⟩
  have hli1 : LinearIndependent ℚ ![e0, e2] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrFun hab 0; have h2 := congrFun hab 2
    exact ⟨by simpa [e0, e2] using h0, by simpa [e0, e2] using h2⟩
  have hli2 : LinearIndependent ℚ ![e1, e2] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrFun hab 1; have h2 := congrFun hab 2
    exact ⟨by simpa [e1, e2] using h1, by simpa [e1, e2] using h2⟩
  have hli3 : LinearIndependent ℚ ![w0, w1] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrFun hab 0; have h1 := congrFun hab 1
    exact ⟨by simpa [w0, w1] using h0, by simpa [w0, w1] using h1⟩
  have hdim : ∀ i, Module.finrank ℚ ↥(U i) = 2 := by
    intro i
    fin_cases i
    · exact plane_finrank_eq_two _ _ hli0
    · exact plane_finrank_eq_two _ _ hli1
    · exact plane_finrank_eq_two _ _ hli2
    · exact plane_finrank_eq_two _ _ hli3
  have hne : ∀ i j, i ≠ j → U i ≠ U j := by
    intro i j hij hU
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    all_goals dsimp only [U] at hU
    · exact not_mem_span_pair_coord (k := 1) rfl rfl one_ne_zero
        (hU ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)))
    · exact not_mem_span_pair_coord (k := 0) rfl rfl one_ne_zero
        (hU ▸ Submodule.subset_span (Set.mem_insert _ _))
    · exact not_mem_span_pair_coord (k := 2) rfl rfl (by simp [w0])
        (hU.symm ▸ Submodule.subset_span (Set.mem_insert _ _))
    · exact not_mem_span_pair_coord (k := 2) rfl rfl one_ne_zero
        (hU ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)))
    · exact not_mem_span_pair_coord (k := 0) rfl rfl one_ne_zero
        (hU ▸ Submodule.subset_span (Set.mem_insert _ _))
    · exact not_mem_span_pair_coord (k := 1) rfl rfl (by simp [w1])
        (hU.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)))
    · exact not_mem_span_pair_coord (k := 2) rfl rfl one_ne_zero
        (hU ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)))
    · exact not_mem_span_pair_coord (k := 0) rfl rfl one_ne_zero
        (hU.symm ▸ Submodule.subset_span (Set.mem_insert _ _))
    · exact not_mem_span_pair_coord (k := 0) rfl rfl one_ne_zero
        (hU.symm ▸ Submodule.subset_span (Set.mem_insert _ _))
    · exact not_mem_span_pair_coord (k := 2) rfl rfl (by simp [w0])
        (hU ▸ Submodule.subset_span (Set.mem_insert _ _))
    · exact not_mem_span_pair_coord (k := 1) rfl rfl (by simp [w1])
        (hU ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)))
    · exact not_mem_span_pair_coord (k := 0) rfl rfl one_ne_zero
        (hU ▸ Submodule.subset_span (Set.mem_insert _ _))
  obtain ⟨φ, hφ⟩ := exists_inGeneralPositionWith (W := Fin 2 → ℚ) U
  refine ⟨U, φ, hdim, hne, hφ, fun i ↦ ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [hφ.apply i, hdim i, Module.finrank_fin_fun]
  decide

end LinearMap

end Witnesses
