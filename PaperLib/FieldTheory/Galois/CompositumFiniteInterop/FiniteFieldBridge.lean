module

public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import PaperLib.FieldTheory.Galois.Compositum
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.FieldTheory.AlgHom
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint

/-!
# Artin–Schreier Composita, Algebraic Closure Surjectivity, and Finite-Field Trace Bridges

This module bridges `PaperLib.FieldTheory.Galois.ArtinSchreier`,
`PaperLib.FieldTheory.Galois.Compositum`, `PaperLib.Algebra.CharP.ArtinSchreier`,
`Mathlib.FieldTheory.Finite.Trace`, `TauCeti.FieldTheory.AlgHom`,
`TauCeti.FieldTheory.AlgebraicClosure`, and `TauCeti.FieldTheory.Finite.Card`:

1. **Linear disjointness, Galois composita, and `AlgHom` root matching**:
   Asymmetric compositum Galois product `galSupMulEquivProdOfInfEqBot` and
   `linearDisjoint_of_isGalois_of_inf_eq_bot` (dropping `[FiniteDimensional F N]`), pairwise and
   `n`-fold Artin–Schreier composita (`compositumArtinSchreierGaloisGroupProd`,
   `compositumArtinSchreierGaloisGroupPi`, `linearDisjoint_iSup_adjoin_artinSchreier`), and
   `AlgHom` root conjugation (`exists_algHom_apply_eq_of_artinSchreier_eq`,
   `exists_algHom_apply_eq_of_sq_eq_of_charP_ne_two`).
2. **Surjectivity of $\wp$ on closed fields and `TauCeti.AlgebraicClosure` bridges**:
   Surjectivity of `ExpChar.artinSchreierHom` on separably and algebraically closed fields and on
   `AlgebraicClosure K`, cokernel vanishing, polynomial splitting, tensor-product domain
   permanence (`isDomain_tensorProduct_adjoinRoot_artinSchreier_of_isIntegrallyClosedIn`), relative
   algebraic closedness (`algebraicClosure_eq_bot_of_isDomain_tensorProduct_charP`), and linear
   disjointness from transcendental subextensions.
3. **Finite-field absolute-trace criterion and exact irreducible count $(p - 1) p^{n - 1}$**:
   Identification of `Algebra.trace (ZMod p) K` with `ExpChar.frobeniusTrace K p`, Additive
   Hilbert 90 trace criteria for irreducibility and splitting, the `(ZMod p)`-linear trace
   isomorphism `finiteFieldArtinSchreierCokerEquivZMod`, the exact irreducible count
   `finiteField_card_irred_artinSchreier_eq`, and bridges to `TauCeti.FieldTheory.Finite.Card`.
4. **Non-vacuity witnesses**:
   Concrete counts on `ZMod 2`, `ZMod 3`, and `GaloisField 2 2`, plus a compositum witness over
   `RatFunc (ZMod 2)` inside `AlgebraicClosure (RatFunc (ZMod 2))`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All public declarations live in `namespace FieldTheory.ArtinSchreierInterop`:

* `galSupInfSubgroup_eq_top_of_inf_eq_bot`, `galSupMulEquivProdOfInfEqBot`,
  `linearDisjoint_of_isGalois_of_inf_eq_bot`
* `inf_adjoin_artinSchreier_eq_bot_of_linearIndependent`,
  `linearDisjoint_adjoin_artinSchreier_of_linearIndependent`,
  `compositumArtinSchreierGaloisGroupProd`, `compositumArtinSchreierGaloisGroupPi`,
  `linearDisjoint_iSup_adjoin_artinSchreier`
* `exists_algHom_apply_eq_of_artinSchreier_eq`,
  `exists_algHom_apply_eq_of_sq_eq_of_charP_ne_two`
* `algebraicClosure_artinSchreier_surjective`,
  `isDomain_tensorProduct_adjoinRoot_artinSchreier_of_isIntegrallyClosedIn`,
  `algebraicClosure_eq_bot_of_isDomain_tensorProduct_charP`,
  `linearDisjoint_algebraicClosure_adjoin_of_algebraicIndependent`
* `algebraMap_trace_zmod_eq_frobeniusTrace`, `finiteField_artinSchreier_irred_iff_trace_ne_zero`,
  `finiteFieldArtinSchreierCokerEquivZMod`, `finiteField_card_irred_artinSchreier_eq`,
  `finiteField_even_card_irred_artinSchreier_of_not_isSquare`
* `zmod_two_irred_artinSchreier_witness`, `ratFunc_compositum_artinSchreier_witness`
-/

public section

open scoped TensorProduct

open Polynomial IntermediateField

namespace FieldTheory.ArtinSchreierInterop

/-! ### 1. Linear Disjointness, Galois Composita, and `AlgHom` Root Matching -/

section GeneralCompositum

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- When `M / F` is normal, `N / F` is finite Galois, and `M ⊓ N = ⊥`, the asymmetric
fiber-product subgroup `IntermediateField.galSupInfSubgroup M N` is the full product group. -/
theorem galSupInfSubgroup_eq_top_of_inf_eq_bot (M N : IntermediateField F E)
    [Normal F M] [IsGalois F N] [FiniteDimensional F N] (hinf : M ⊓ N = ⊥) :
    IntermediateField.galSupInfSubgroup M N = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨f₁, f₂⟩ _
  rw [IntermediateField.mem_galSupInfSubgroup_iff]
  rintro ⟨x, hxM, hxN⟩
  have hxbot : x ∈ (⊥ : IntermediateField F E) := hinf ▸ mem_inf.mpr ⟨hxM, hxN⟩
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hxbot
  exact (congr_arg Subtype.val (f₁.commutes c)).trans
    (congr_arg Subtype.val (f₂.commutes c)).symm

/-- Canonical product decomposition `Gal(↥(M ⊔ N)/F) ≃* Gal(M/F) × Gal(N/F)` when `M / F` is
normal, `N / F` is finite Galois, and `M ⊓ N = ⊥`. -/
noncomputable def galSupMulEquivProdOfInfEqBot (M N : IntermediateField F E)
    [Normal F M] [IsGalois F N] [FiniteDimensional F N] (hinf : M ⊓ N = ⊥) :
    Gal(↥(M ⊔ N)/F) ≃* Gal(M/F) × Gal(N/F) :=
  (IntermediateField.galSupRestrictInfEquiv M N).trans
    ((MulEquiv.subgroupCongr (galSupInfSubgroup_eq_top_of_inf_eq_bot M N hinf)).trans
      Subgroup.topEquiv)

/-- Definitional unfolding of `galSupMulEquivProdOfInfEqBot`. -/
theorem galSupMulEquivProdOfInfEqBot_def (M N : IntermediateField F E)
    [Normal F M] [IsGalois F N] [FiniteDimensional F N] (hinf : M ⊓ N = ⊥) :
    galSupMulEquivProdOfInfEqBot M N hinf =
      (IntermediateField.galSupRestrictInfEquiv M N).trans
        ((MulEquiv.subgroupCongr (galSupInfSubgroup_eq_top_of_inf_eq_bot M N hinf)).trans
          Subgroup.topEquiv) := by
  rfl

/-- Evaluation of the first component of `galSupMulEquivProdOfInfEqBot M N hinf σ` on `x : M`
agrees with `σ x` in `E`. -/
@[simp, grind =]
theorem galSupMulEquivProdOfInfEqBot_apply_fst (M N : IntermediateField F E)
    [Normal F M] [IsGalois F N] [FiniteDimensional F N] (hinf : M ⊓ N = ⊥)
    (σ : Gal(↥(M ⊔ N)/F)) (x : M) :
    ((galSupMulEquivProdOfInfEqBot M N hinf σ).1 x : E) =
      (σ ⟨x.1, le_sup_left (a := M) (b := N) x.2⟩ : E) := by
  simpa [galSupMulEquivProdOfInfEqBot] using
    IntermediateField.restrictNormalHomSupProd_fst_apply M N σ x

/-- Evaluation of the second component of `galSupMulEquivProdOfInfEqBot M N hinf σ` on `y : N`
agrees with `σ y` in `E`. -/
@[simp, grind =]
theorem galSupMulEquivProdOfInfEqBot_apply_snd (M N : IntermediateField F E)
    [Normal F M] [IsGalois F N] [FiniteDimensional F N] (hinf : M ⊓ N = ⊥)
    (σ : Gal(↥(M ⊔ N)/F)) (y : N) :
    ((galSupMulEquivProdOfInfEqBot M N hinf σ).2 y : E) =
      (σ ⟨y.1, le_sup_right (a := M) (b := N) y.2⟩ : E) := by
  simpa [galSupMulEquivProdOfInfEqBot] using
    IntermediateField.restrictNormalHomSupProd_snd_apply M N σ y

/-- Asymmetric linear disjointness from trivial intersection: if `M / F` is finite Galois and
`M ⊓ N = ⊥` (without assuming `N / F` is finite or algebraic), then `M` and `N` are linearly
disjoint over `F`. -/
theorem linearDisjoint_of_isGalois_of_inf_eq_bot (M N : IntermediateField F E)
    [IsGalois F M] [FiniteDimensional F M] (hinf : M ⊓ N = ⊥) : M.LinearDisjoint N := by
  let P := IntermediateField.extendScalars (le_sup_right : N ≤ M ⊔ N)
  have : IsGalois N P := IntermediateField.isGalois_extendScalars_sup_right M N
  have : FiniteDimensional N P := IntermediateField.finiteDimensional_extendScalars_sup_right M N
  let e : Gal(↥P/↥N) ≃* Gal(M/F) := IntermediateField.supGalRestrictMulEquiv M N hinf
  have hfin : Module.finrank N P = Module.finrank F M := by
    rw [← IsGalois.card_aut_eq_finrank N P, ← IsGalois.card_aut_eq_finrank F M]
    exact Nat.card_congr e.toEquiv
  let b := Module.finBasis F M
  let w : Fin (Module.finrank F M) → P :=
    fun i ↦ ⟨(b i : E), (le_sup_left : M ≤ M ⊔ N) (b i).2⟩
  have hmem_M (m : M) :
      (⟨(m : E), (le_sup_left : M ≤ M ⊔ N) m.2⟩ : P) ∈ Submodule.span N (Set.range w) := by
    have hm : (⟨(m : E), (le_sup_left : M ≤ M ⊔ N) m.2⟩ : P) =
        ∑ i, algebraMap F N (b.repr m i) • w i := by
      apply Subtype.ext
      change (m : E) = P.val (∑ i, algebraMap F N (b.repr m i) • w i)
      rw [map_sum]
      simp_rw [map_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply F N E]
      have hrepr := congr_arg M.val (b.sum_repr m).symm
      rw [map_sum] at hrepr
      simp_rw [map_smul, Algebra.smul_def] at hrepr
      exact hrepr
    rw [hm]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan : ⊤ ≤ Submodule.span N (Set.range w) := by
    intro x _
    have hx : (x : E) ∈ ((M ⊔ N : IntermediateField F E) : Set E) := x.2
    rw [IntermediateField.coe_sup_eq_span_of_isAlgebraic_left M N] at hx
    obtain ⟨m_len, f, g, hfg⟩ := Submodule.mem_span_set'.mp hx
    have hx_eq : x = ∑ j : Fin m_len, (⟨((g j : E)), (g j).2⟩ : N) •
        (⟨((f j : E)), (le_sup_left : M ≤ M ⊔ N) (f j).2⟩ : P) := by
      apply Subtype.ext
      change (x : E) = P.val (∑ j : Fin m_len, _)
      rw [map_sum, ← hfg]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Algebra.smul_def, Algebra.smul_def]
      exact mul_comm _ _
    rw [hx_eq]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (hmem_M _)
  have hli_P : LinearIndependent N w :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by rw [hfin, Fintype.card_fin])
  have hli_E : LinearIndependent N (M.val ∘ b) :=
    hli_P.map' P.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact IntermediateField.LinearDisjoint.of_basis_left b hli_E

/-- Symmetric variant of `linearDisjoint_of_isGalois_of_inf_eq_bot` when the right factor is
finite Galois over `F`. -/
theorem linearDisjoint_of_isGalois_right_of_inf_eq_bot (M N : IntermediateField F E)
    [IsGalois F N] [FiniteDimensional F N] (hinf : M ⊓ N = ⊥) : M.LinearDisjoint N :=
  (linearDisjoint_of_isGalois_of_inf_eq_bot N M ((inf_comm N M).trans hinf)).symm

end GeneralCompositum

section ArtinSchreierComposita

private lemma notMem_bot_of_linearIndependent_i {p : ℕ} [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [CharP K p] [Algebra K L] {n : ℕ} {a : Fin n → K} {θ : Fin n → L}
    (hθ : ∀ i, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0)
    (hli : LinearIndependent (ZMod p) (fun i ↦ Field.artinSchreierCokerMk K p (a i)))
    (i : Fin n) : θ i ∉ (⊥ : IntermediateField K L) := by
  intro hmem
  obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp hmem
  have hw_eq : w ^ p - w = a i := by
    apply (algebraMap K L).injective
    rw [map_sub, map_pow, hw]
    exact (Polynomial.aeval_artinSchreier_eq_zero_iff p (a i) (θ i)).mp (hθ i)
  exact hli.ne_zero i ((Field.artinSchreierCokerMk_eq_zero_iff p (a i)).mpr ⟨w, hw_eq⟩)

private lemma notMem_bot_two {p : ℕ} [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [CharP K p] [Algebra K L] {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂]) :
    θ₁ ∉ (⊥ : IntermediateField K L) ∧ θ₂ ∉ (⊥ : IntermediateField K L) := by
  have hθ : ∀ i : Fin 2, Polynomial.aeval (![θ₁, θ₂] i)
      (Polynomial.artinSchreier p (![a₁, a₂] i)) = 0 := by
    intro i; fin_cases i <;> assumption
  have hli' : LinearIndependent (ZMod p)
      (fun i : Fin 2 ↦ Field.artinSchreierCokerMk K p (![a₁, a₂] i)) := by
    convert hli using 1
    ext i; fin_cases i <;> rfl
  exact ⟨notMem_bot_of_linearIndependent_i hθ hli' 0,
    notMem_bot_of_linearIndependent_i hθ hli' 1⟩

/-- Two simple Artin–Schreier extensions `K⟮θ₁⟯` and `K⟮θ₂⟯` whose defining elements are
`(ZMod p)`-linearly independent in `Field.ArtinSchreierCoker K p` have trivial intersection. -/
theorem inf_adjoin_artinSchreier_eq_bot_of_linearIndependent (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂]) :
    K⟮θ₁⟯ ⊓ K⟮θ₂⟯ = ⊥ := by
  have hnot₁ := (notMem_bot_two hθ₁ hθ₂ hli).1
  have hfin₁ : Module.finrank K K⟮θ₁⟯ = p :=
    IntermediateField.finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p hθ₁ hnot₁
  have : FiniteDimensional K K⟮θ₁⟯ :=
    IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
      (Fact.out : p.Prime).one_lt hθ₁
  have hdvd : Module.finrank K ↥(K⟮θ₁⟯ ⊓ K⟮θ₂⟯) ∣ p := by
    rw [← hfin₁]
    exact IntermediateField.finrank_dvd_of_le_right inf_le_left
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp
  · exact IntermediateField.finrank_eq_one_iff.mp h1
  · exfalso
    have hI_eq : K⟮θ₁⟯ ⊓ K⟮θ₂⟯ = K⟮θ₁⟯ :=
      IntermediateField.eq_of_le_of_finrank_eq inf_le_left (hp.trans hfin₁.symm)
    have hmem : θ₁ ∈ K⟮θ₂⟯ := (hI_eq ▸ inf_le_right : K⟮θ₁⟯ ≤ K⟮θ₂⟯) (mem_adjoin_simple_self K θ₁)
    let y : K⟮θ₂⟯ := ⟨θ₁, hmem⟩
    have hy : y ^ p - y = algebraMap K K⟮θ₂⟯ a₁ := Subtype.ext
      ((Polynomial.aeval_artinSchreier_eq_zero_iff p a₁ θ₁).mp hθ₁)
    obtain ⟨c, hc⟩ := Field.ArtinSchreierCoker.exists_eq_smul_of_mem_adjoin p hθ₂ hy
    let g : Fin 2 →₀ ZMod p := Finsupp.single 0 1 - Finsupp.single 1 c
    have hg0 : g = 0 := hli <| by
      simp [g, map_sub, Finsupp.linearCombination_single, hc, sub_self]
    have hg_at0 : g 0 = 1 := by simp [g]
    exact one_ne_zero (hg_at0.symm.trans (by simp [hg0]))

/-- Pairwise linear disjointness of simple Artin–Schreier extensions associated with linearly
independent classes in `Field.ArtinSchreierCoker K p`. -/
theorem linearDisjoint_adjoin_artinSchreier_of_linearIndependent (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂]) :
    K⟮θ₁⟯.LinearDisjoint K⟮θ₂⟯ :=
  have : IsGalois K K⟮θ₁⟯ := IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p hθ₁
  have : FiniteDimensional K K⟮θ₁⟯ :=
    IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
      (Fact.out : p.Prime).one_lt hθ₁
  linearDisjoint_of_isGalois_of_inf_eq_bot K⟮θ₁⟯ K⟮θ₂⟯
    (inf_adjoin_artinSchreier_eq_bot_of_linearIndependent p hθ₁ hθ₂ hli)

/-- Canonical product decomposition `Gal(↥(K⟮θ₁⟯ ⊔ K⟮θ₂⟯)/K) ≃* Gal(K⟮θ₁⟯/K) × Gal(K⟮θ₂⟯/K)` for
linearly independent Artin–Schreier extensions. -/
noncomputable def compositumArtinSchreierGaloisGroupProd (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂]) :
    Gal(↥(K⟮θ₁⟯ ⊔ K⟮θ₂⟯)/K) ≃* Gal(K⟮θ₁⟯/K) × Gal(K⟮θ₂⟯/K) :=
  have : Normal K K⟮θ₁⟯ := IntermediateField.normal_adjoin_of_aeval_artinSchreier_eq_zero p hθ₁
  have : IsGalois K K⟮θ₂⟯ := IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p hθ₂
  have : FiniteDimensional K K⟮θ₂⟯ :=
    IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
      (Fact.out : p.Prime).one_lt hθ₂
  galSupMulEquivProdOfInfEqBot K⟮θ₁⟯ K⟮θ₂⟯
    (inf_adjoin_artinSchreier_eq_bot_of_linearIndependent p hθ₁ hθ₂ hli)

/-- Definitional unfolding of `compositumArtinSchreierGaloisGroupProd`. -/
theorem compositumArtinSchreierGaloisGroupProd_def (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂]) :
    compositumArtinSchreierGaloisGroupProd p hθ₁ hθ₂ hli =
      have : Normal K K⟮θ₁⟯ := IntermediateField.normal_adjoin_of_aeval_artinSchreier_eq_zero p hθ₁
      have : IsGalois K K⟮θ₂⟯ :=
        IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p hθ₂
      have : FiniteDimensional K K⟮θ₂⟯ :=
        IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
          (Fact.out : p.Prime).one_lt hθ₂
      galSupMulEquivProdOfInfEqBot K⟮θ₁⟯ K⟮θ₂⟯
        (inf_adjoin_artinSchreier_eq_bot_of_linearIndependent p hθ₁ hθ₂ hli) := by
  rfl

/-- Evaluation of the first component of `compositumArtinSchreierGaloisGroupProd`. -/
@[simp, grind =]
theorem compositumArtinSchreierGaloisGroupProd_apply_fst (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂])
    (σ : Gal(↥(K⟮θ₁⟯ ⊔ K⟮θ₂⟯)/K)) (x : K⟮θ₁⟯) :
    ((compositumArtinSchreierGaloisGroupProd p hθ₁ hθ₂ hli σ).1 x : L) =
      (σ ⟨x.1, le_sup_left (a := K⟮θ₁⟯) (b := K⟮θ₂⟯) x.2⟩ : L) := by
  have : Normal K K⟮θ₁⟯ := IntermediateField.normal_adjoin_of_aeval_artinSchreier_eq_zero p hθ₁
  have : IsGalois K K⟮θ₂⟯ := IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p hθ₂
  have : FiniteDimensional K K⟮θ₂⟯ :=
    IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
      (Fact.out : p.Prime).one_lt hθ₂
  rw [compositumArtinSchreierGaloisGroupProd_def]
  exact galSupMulEquivProdOfInfEqBot_apply_fst K⟮θ₁⟯ K⟮θ₂⟯
    (inf_adjoin_artinSchreier_eq_bot_of_linearIndependent p hθ₁ hθ₂ hli) σ x

/-- Evaluation of the second component of `compositumArtinSchreierGaloisGroupProd`. -/
@[simp, grind =]
theorem compositumArtinSchreierGaloisGroupProd_apply_snd (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂])
    (σ : Gal(↥(K⟮θ₁⟯ ⊔ K⟮θ₂⟯)/K)) (y : K⟮θ₂⟯) :
    ((compositumArtinSchreierGaloisGroupProd p hθ₁ hθ₂ hli σ).2 y : L) =
      (σ ⟨y.1, le_sup_right (a := K⟮θ₁⟯) (b := K⟮θ₂⟯) y.2⟩ : L) := by
  have : Normal K K⟮θ₁⟯ := IntermediateField.normal_adjoin_of_aeval_artinSchreier_eq_zero p hθ₁
  have : IsGalois K K⟮θ₂⟯ := IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p hθ₂
  have : FiniteDimensional K K⟮θ₂⟯ :=
    IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
      (Fact.out : p.Prime).one_lt hθ₂
  rw [compositumArtinSchreierGaloisGroupProd_def]
  exact galSupMulEquivProdOfInfEqBot_apply_snd K⟮θ₁⟯ K⟮θ₂⟯
    (inf_adjoin_artinSchreier_eq_bot_of_linearIndependent p hθ₁ hθ₂ hli) σ y

/-- Bundled Galois-group product decomposition theorem for a linearly independent pair of
Artin–Schreier extensions, packaging `compositumArtinSchreierGaloisGroupProd` with its
componentwise restriction formulas. -/
theorem compositum_artinSchreier_galoisGroup_prod (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂]) :
    ∃ e : Gal(↥(K⟮θ₁⟯ ⊔ K⟮θ₂⟯)/K) ≃* Gal(K⟮θ₁⟯/K) × Gal(K⟮θ₂⟯/K),
      (∀ σ (x : K⟮θ₁⟯),
        ((e σ).1 x : L) = (σ ⟨x.1, le_sup_left (a := K⟮θ₁⟯) (b := K⟮θ₂⟯) x.2⟩ : L)) ∧
      (∀ σ (y : K⟮θ₂⟯),
        ((e σ).2 y : L) = (σ ⟨y.1, le_sup_right (a := K⟮θ₁⟯) (b := K⟮θ₂⟯) y.2⟩ : L)) :=
  ⟨compositumArtinSchreierGaloisGroupProd p hθ₁ hθ₂ hli,
    compositumArtinSchreierGaloisGroupProd_apply_fst p hθ₁ hθ₂ hli,
    compositumArtinSchreierGaloisGroupProd_apply_snd p hθ₁ hθ₂ hli⟩

/-- Explicit group isomorphism `Gal(↥(K⟮θ₁⟯ ⊔ K⟮θ₂⟯)/K) ≃* Multiplicative (ZMod p) ×
Multiplicative (ZMod p)` for linearly independent Artin–Schreier extensions. -/
noncomputable def compositumArtinSchreierGaloisGroupProdEquivZMod (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂]) :
    Gal(↥(K⟮θ₁⟯ ⊔ K⟮θ₂⟯)/K) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
  (compositumArtinSchreierGaloisGroupProd p hθ₁ hθ₂ hli).trans
    (MulEquiv.prodCongr
      (IntermediateField.artinSchreierAutEquivZMod p hθ₁ (notMem_bot_two hθ₁ hθ₂ hli).1)
      (IntermediateField.artinSchreierAutEquivZMod p hθ₂ (notMem_bot_two hθ₁ hθ₂ hli).2))

/-- Evaluation of the first component of `compositumArtinSchreierGaloisGroupProdEquivZMod`. -/
@[simp, grind =]
theorem compositumArtinSchreierGaloisGroupProdEquivZMod_apply_fst (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂])
    (σ : Gal(↥(K⟮θ₁⟯ ⊔ K⟮θ₂⟯)/K)) (hnot₁ : θ₁ ∉ (⊥ : IntermediateField K L)) :
    (compositumArtinSchreierGaloisGroupProdEquivZMod p hθ₁ hθ₂ hli σ).1 =
      IntermediateField.artinSchreierAutEquivZMod p hθ₁ hnot₁
        (compositumArtinSchreierGaloisGroupProd p hθ₁ hθ₂ hli σ).1 := by
  rfl

/-- Evaluation of the second component of `compositumArtinSchreierGaloisGroupProdEquivZMod`. -/
@[simp, grind =]
theorem compositumArtinSchreierGaloisGroupProdEquivZMod_apply_snd (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂])
    (σ : Gal(↥(K⟮θ₁⟯ ⊔ K⟮θ₂⟯)/K)) (hnot₂ : θ₂ ∉ (⊥ : IntermediateField K L)) :
    (compositumArtinSchreierGaloisGroupProdEquivZMod p hθ₁ hθ₂ hli σ).2 =
      IntermediateField.artinSchreierAutEquivZMod p hθ₂ hnot₂
        (compositumArtinSchreierGaloisGroupProd p hθ₁ hθ₂ hli σ).2 := by
  rfl

/-- The degree of a linearly disjoint pair of Artin–Schreier extensions over `K` is `p ^ 2`. -/
theorem compositum_artinSchreier_finrank_eq_sq (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L]
    {a₁ a₂ : K} {θ₁ θ₂ : L}
    (hθ₁ : Polynomial.aeval θ₁ (Polynomial.artinSchreier p a₁) = 0)
    (hθ₂ : Polynomial.aeval θ₂ (Polynomial.artinSchreier p a₂) = 0)
    (hli : LinearIndependent (ZMod p)
      ![Field.artinSchreierCokerMk K p a₁, Field.artinSchreierCokerMk K p a₂]) :
    Module.finrank K ↥(K⟮θ₁⟯ ⊔ K⟮θ₂⟯) = p ^ 2 := by
  have hld := linearDisjoint_adjoin_artinSchreier_of_linearIndependent p hθ₁ hθ₂ hli
  have hnot := notMem_bot_two hθ₁ hθ₂ hli
  have h₁ := IntermediateField.finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p hθ₁ hnot.1
  have h₂ := IntermediateField.finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p hθ₂ hnot.2
  rw [hld.finrank_sup, h₁, h₂, sq]

private lemma iSup_fin_succ_eq_sup {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (θ : Fin (n + 1) → L) :
    (⨆ i : Fin (n + 1), K⟮θ i⟯) = (⨆ j : Fin n, K⟮θ j.castSucc⟯) ⊔ K⟮θ (Fin.last n)⟯ :=
  le_antisymm
    (iSup_le fun i ↦ Fin.lastCases le_sup_right
      (fun j ↦ (le_iSup (fun j : Fin n ↦ K⟮θ j.castSucc⟯) j).trans le_sup_left) i)
    (sup_le (iSup_le fun j ↦ le_iSup_of_le j.castSucc le_rfl) (le_iSup_of_le (Fin.last n) le_rfl))

private lemma notMem_iSup_of_coker_span {p : ℕ} [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [CharP K p] [Algebra K L] {n : ℕ}
    {a : Fin (n + 1) → K} {θ : Fin (n + 1) → L}
    (hθ : ∀ i, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0)
    (hli : LinearIndependent (ZMod p) (fun i ↦ Field.artinSchreierCokerMk K p (a i)))
    (hspan : ∀ (b : K) (y : ↥(⨆ j : Fin n, K⟮θ j.castSucc⟯)),
      y ^ p - y = algebraMap K _ b →
        Field.artinSchreierCokerMk K p b ∈ Submodule.span (ZMod p)
          (Set.range fun j : Fin n ↦ Field.artinSchreierCokerMk K p (a j.castSucc))) :
    θ (Fin.last n) ∉ ⨆ j : Fin n, K⟮θ j.castSucc⟯ := by
  intro hmem
  let En := ⨆ j : Fin n, K⟮θ j.castSucc⟯
  have hy : (⟨θ (Fin.last n), hmem⟩ : En) ^ p - ⟨θ (Fin.last n), hmem⟩ =
      algebraMap K En (a (Fin.last n)) := Subtype.ext
    ((Polynomial.aeval_artinSchreier_eq_zero_iff p (a (Fin.last n)) (θ (Fin.last n))).mp
      (hθ (Fin.last n)))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan (a (Fin.last n)) _ hy)
  let f : Fin (n + 1) →₀ ZMod p :=
    c.mapDomain Fin.castSucc - Finsupp.single (Fin.last n) 1
  have hf0 : f = 0 := hli <| by
    simp only [f, map_sub, Finsupp.linearCombination_single, one_smul]
    rw [Finsupp.linearCombination_mapDomain]
    exact sub_eq_zero.mpr hc
  have hf_last : f (Fin.last n) = -1 := by
    simp only [f, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
    rw [Finsupp.mapDomain_of_notMem_range]
    · exact zero_sub 1
    · rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj
  exact one_ne_zero (neg_eq_zero.mp (hf_last.symm.trans (by simp [hf0])))

private lemma linearDisjoint_iSup_last_of_notMem {p : ℕ} [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [CharP K p] [Algebra K L] {n : ℕ}
    {a : Fin (n + 1) → K} {θ : Fin (n + 1) → L}
    (hθ : ∀ i, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0)
    (hnot_En : θ (Fin.last n) ∉ ⨆ j : Fin n, K⟮θ j.castSucc⟯) :
    (⨆ j : Fin n, K⟮θ j.castSucc⟯).LinearDisjoint K⟮θ (Fin.last n)⟯ := by
  let En := ⨆ j : Fin n, K⟮θ j.castSucc⟯
  let Kn := K⟮θ (Fin.last n)⟯
  have hnot_bot : θ (Fin.last n) ∉ (⊥ : IntermediateField K L) :=
    fun h ↦ hnot_En ((bot_le : (⊥ : IntermediateField K L) ≤ En) h)
  have hdeg_Kn : Module.finrank K Kn = p :=
    IntermediateField.finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p
      (hθ (Fin.last n)) hnot_bot
  have : IsGalois K Kn :=
    IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p (hθ (Fin.last n))
  have : FiniteDimensional K Kn :=
    IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
      (Fact.out : p.Prime).one_lt (hθ (Fin.last n))
  have hinf_bot : En ⊓ Kn = ⊥ := by
    have hdvd : Module.finrank K ↥(En ⊓ Kn) ∣ p := by
      rw [← hdeg_Kn]
      exact IntermediateField.finrank_dvd_of_le_right inf_le_right
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp
    · exact IntermediateField.finrank_eq_one_iff.mp h1
    · exfalso
      have hEq := IntermediateField.eq_of_le_of_finrank_eq inf_le_right (hp.trans hdeg_Kn.symm)
      exact hnot_En ((hEq ▸ inf_le_left : Kn ≤ En) (mem_adjoin_simple_self K (θ (Fin.last n))))
  exact linearDisjoint_of_isGalois_right_of_inf_eq_bot En Kn hinf_bot

private lemma artinSchreier_compositum_induction (p : ℕ) [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [CharP K p] [Algebra K L] :
    ∀ (n : ℕ) {a : Fin n → K} {θ : Fin n → L},
      (∀ i : Fin n, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0) →
      LinearIndependent (ZMod p) (fun i : Fin n ↦ Field.artinSchreierCokerMk K p (a i)) →
      Module.finrank K ↥(⨆ i : Fin n, K⟮θ i⟯) = p ^ n ∧
        (∀ (b : K) (y : ↥(⨆ i : Fin n, K⟮θ i⟯)), y ^ p - y = algebraMap K _ b →
          Field.artinSchreierCokerMk K p b ∈ Submodule.span (ZMod p)
            (Set.range fun i : Fin n ↦ Field.artinSchreierCokerMk K p (a i))) := by
  intro n
  induction n with
  | zero =>
    intro a θ _ _
    have hbot : (⨆ i : Fin 0, K⟮θ i⟯) = ⊥ := by simp
    refine ⟨by simp, fun b y hy ↦ ?_⟩
    have hy_bot : (y : L) ∈ (⊥ : IntermediateField K L) := by rw [← hbot]; exact y.2
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp hy_bot
    have hw_eq : w ^ p - w = b := (algebraMap K L).injective <| by
      rw [map_sub, map_pow, hw]; exact congr_arg Subtype.val hy
    rw [(Field.artinSchreierCokerMk_eq_zero_iff p b).mpr ⟨w, hw_eq⟩]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro a θ hθ hli
    obtain ⟨hdeg_n, hspan_n⟩ := ih (fun j ↦ hθ j.castSucc)
      (hli.comp Fin.castSucc (Fin.castSucc_injective n))
    let En := ⨆ j : Fin n, K⟮θ j.castSucc⟯
    let Kn := K⟮θ (Fin.last n)⟯
    have hnot_En : θ (Fin.last n) ∉ En := notMem_iSup_of_coker_span hθ hli hspan_n
    have hnot_bot : θ (Fin.last n) ∉ (⊥ : IntermediateField K L) :=
      fun h ↦ hnot_En ((bot_le : (⊥ : IntermediateField K L) ≤ En) h)
    have hdeg_Kn := IntermediateField.finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p
      (hθ (Fin.last n)) hnot_bot
    have hld := linearDisjoint_iSup_last_of_notMem hθ hnot_En
    have hsup_eq : (⨆ i : Fin (n + 1), K⟮θ i⟯) = En ⊔ Kn := iSup_fin_succ_eq_sup θ
    have hdeg_next : Module.finrank K ↥(⨆ i : Fin (n + 1), K⟮θ i⟯) = p ^ (n + 1) := by
      rw [hsup_eq, hld.finrank_sup, hdeg_n, hdeg_Kn, pow_succ]
    refine ⟨hdeg_next, fun b y hy ↦ ?_⟩
    let En_next := En ⊔ Kn
    let _ : Algebra En En_next := (IntermediateField.inclusion le_sup_left).toAlgebra
    have : IsScalarTower K En En_next := IsScalarTower.of_algebraMap_eq' rfl
    have : CharP En p := charP_of_injective_algebraMap (algebraMap K En).injective p
    let θ_in : En_next := ⟨θ (Fin.last n), (le_sup_right : Kn ≤ En_next)
      (mem_adjoin_simple_self K (θ (Fin.last n)))⟩
    have hθ_En : Polynomial.aeval θ_in
        (Polynomial.artinSchreier p (algebraMap K En (a (Fin.last n)))) = 0 := by
      rw [Polynomial.aeval_artinSchreier_eq_zero_iff, ← IsScalarTower.algebraMap_apply K En En_next]
      exact Subtype.ext ((Polynomial.aeval_artinSchreier_eq_zero_iff p (a (Fin.last n))
        (θ (Fin.last n))).mp (hθ (Fin.last n)))
    have htop_En : (En⟮θ_in⟯ : IntermediateField En En_next) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      let Lsub : IntermediateField K L :=
        (En⟮θ_in⟯.restrictScalars K).map (IsScalarTower.toAlgHom K En_next L)
      have hEn : En ≤ Lsub := fun u hu ↦
        ⟨⟨u, (le_sup_left : En ≤ En_next) hu⟩, En⟮θ_in⟯.algebraMap_mem ⟨u, hu⟩, rfl⟩
      have hKn : Kn ≤ Lsub := IntermediateField.adjoin_le_iff.mpr <|
        Set.singleton_subset_iff.mpr ⟨θ_in, mem_adjoin_simple_self En θ_in, rfl⟩
      rcases (sup_le hEn hKn) (x.2 : (x : L) ∈ En_next) with ⟨x', hx', hval⟩
      exact (Subtype.ext hval : x' = x) ▸ hx'
    have hy_mem : (y : L) ∈ En_next := by
      change (y : L) ∈ En ⊔ Kn
      rw [← hsup_eq]
      exact y.2
    let y_next : En_next := ⟨y.1, hy_mem⟩
    let y' : En⟮θ_in⟯ := ⟨y_next, htop_En.symm ▸ IntermediateField.mem_top⟩
    have hy' : y' ^ p - y' = algebraMap En En⟮θ_in⟯ (algebraMap K En b) := Subtype.ext <| by
      change y_next ^ p - y_next = algebraMap En En_next (algebraMap K En b)
      rw [← IsScalarTower.algebraMap_apply K En En_next]
      exact Subtype.ext (by simpa using congr_arg Subtype.val hy)
    obtain ⟨c, hc⟩ := Field.ArtinSchreierCoker.exists_eq_smul_of_mem_adjoin p hθ_En hy'
    rw [← Field.artinSchreierCokerMk_zmodCast_mul, Field.artinSchreierCokerMk_eq_iff] at hc
    obtain ⟨z, hz⟩ := hc
    have hz' : z ^ p - z = algebraMap K En (b - (ZMod.cast c : K) * a (Fin.last n)) := by
      rw [map_sub, map_mul, RingHom.map_zmodCast]
      exact hz
    have hb_decomp : Field.artinSchreierCokerMk K p b =
        Field.artinSchreierCokerMk K p (b - (ZMod.cast c : K) * a (Fin.last n)) +
          c • Field.artinSchreierCokerMk K p (a (Fin.last n)) := by
      rw [← Field.artinSchreierCokerMk_zmodCast_mul, ← map_add, sub_add_cancel]
    rw [hb_decomp]
    exact Submodule.add_mem _
      (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩) (hspan_n _ z hz'))
      (Submodule.smul_mem _ c (Submodule.subset_span ⟨Fin.last n, rfl⟩))

/-- Incremental linear disjointness of `n`-fold Artin–Schreier composita: each successive root
adjoins a linearly disjoint degree-`p` extension over the previous compositum. -/
theorem linearDisjoint_iSup_adjoin_artinSchreier (p : ℕ) [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [CharP K p] [Algebra K L] {n : ℕ}
    {a : Fin (n + 1) → K} {θ : Fin (n + 1) → L}
    (hθ : ∀ i, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0)
    (hli : LinearIndependent (ZMod p) (fun i ↦ Field.artinSchreierCokerMk K p (a i))) :
    (⨆ j : Fin n, K⟮θ j.castSucc⟯).LinearDisjoint K⟮θ (Fin.last n)⟯ := by
  obtain ⟨_, hspan_n⟩ := artinSchreier_compositum_induction p n (fun j ↦ hθ j.castSucc)
    (hli.comp Fin.castSucc (Fin.castSucc_injective n))
  exact linearDisjoint_iSup_last_of_notMem hθ (notMem_iSup_of_coker_span hθ hli hspan_n)

/-- Degree of an `n`-fold linearly independent Artin–Schreier compositum over `K`. -/
theorem compositum_artinSchreier_finrank_eq_pow (p : ℕ) [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [CharP K p] [Algebra K L] {n : ℕ}
    {a : Fin n → K} {θ : Fin n → L}
    (hθ : ∀ i : Fin n, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0)
    (hli : LinearIndependent (ZMod p) (fun i : Fin n ↦ Field.artinSchreierCokerMk K p (a i))) :
    Module.finrank K ↥(⨆ i : Fin n, K⟮θ i⟯) = p ^ n :=
  (artinSchreier_compositum_induction p n hθ hli).1

private lemma isGalois_iSup_artinSchreier {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [CharP K p] {n : ℕ} {a : Fin n → K} {θ : Fin n → L}
    (hθ : ∀ i : Fin n, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0) :
    IsGalois K ↥(⨆ i : Fin n, K⟮θ i⟯) := by
  induction n with
  | zero =>
    rw [show (⨆ i : Fin 0, K⟮θ i⟯) = ⊥ by simp]
    exact IsGalois.of_algEquiv (IntermediateField.botEquiv K L).symm
  | succ n ih =>
    rw [iSup_fin_succ_eq_sup θ]
    have : IsGalois K ↥(⨆ j : Fin n, K⟮θ j.castSucc⟯) := ih fun j ↦ hθ j.castSucc
    have : IsGalois K K⟮θ (Fin.last n)⟯ :=
      IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p (hθ (Fin.last n))
    exact show IsGalois K ↥((⨆ j : Fin n, K⟮θ j.castSucc⟯) ⊔ K⟮θ (Fin.last n)⟯) from ⟨⟩

private lemma finiteDimensional_iSup_artinSchreier {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] {n : ℕ} {a : Fin n → K} {θ : Fin n → L}
    (hθ : ∀ i : Fin n, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0) :
    FiniteDimensional K ↥(⨆ i : Fin n, K⟮θ i⟯) := by
  induction n with
  | zero =>
    rw [show (⨆ i : Fin 0, K⟮θ i⟯) = ⊥ by simp]
    infer_instance
  | succ n ih =>
    rw [iSup_fin_succ_eq_sup θ]
    have : FiniteDimensional K ↥(⨆ j : Fin n, K⟮θ j.castSucc⟯) := ih fun j ↦ hθ j.castSucc
    have : FiniteDimensional K K⟮θ (Fin.last n)⟯ :=
      IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
        (Fact.out : p.Prime).one_lt (hθ (Fin.last n))
    exact IntermediateField.finiteDimensional_sup _ _

private noncomputable def iSupArtinSchreierPiHom {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [CharP K p] {n : ℕ} {a : Fin n → K} {θ : Fin n → L}
    (hθ : ∀ i : Fin n, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0) :
    Gal(↥(⨆ i : Fin n, K⟮θ i⟯)/K) →* (∀ i : Fin n, Gal(K⟮θ i⟯/K)) :=
  MonoidHom.pi fun i ↦
    let _ : Normal K K⟮θ i⟯ :=
      IntermediateField.normal_adjoin_of_aeval_artinSchreier_eq_zero p (hθ i)
    let _ : Algebra K⟮θ i⟯ ↥(⨆ j : Fin n, K⟮θ j⟯) :=
      (IntermediateField.inclusion (le_iSup (fun j : Fin n ↦ K⟮θ j⟯) i)).toAlgebra
    have : IsScalarTower K K⟮θ i⟯ ↥(⨆ j : Fin n, K⟮θ j⟯) := IsScalarTower.of_algebraMap_eq' rfl
    AlgEquiv.restrictNormalHom K⟮θ i⟯

private lemma iSupArtinSchreierPiHom_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [CharP K p] {n : ℕ} {a : Fin n → K} {θ : Fin n → L}
    (hθ : ∀ i : Fin n, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0) :
    Function.Injective (iSupArtinSchreierPiHom p hθ) := by
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ ?_
  have hfix : ∀ i : Fin n, σ ⟨θ i, le_iSup (fun j ↦ K⟮θ j⟯) i (mem_adjoin_simple_self K (θ i))⟩ =
      ⟨θ i, le_iSup (fun j ↦ K⟮θ j⟯) i (mem_adjoin_simple_self K (θ i))⟩ := fun i ↦ by
    let _ : Normal K K⟮θ i⟯ :=
      IntermediateField.normal_adjoin_of_aeval_artinSchreier_eq_zero p (hθ i)
    let _ : Algebra K⟮θ i⟯ ↥(⨆ j : Fin n, K⟮θ j⟯) :=
      (IntermediateField.inclusion (le_iSup (fun j : Fin n ↦ K⟮θ j⟯) i)).toAlgebra
    have : IsScalarTower K K⟮θ i⟯ ↥(⨆ j : Fin n, K⟮θ j⟯) := IsScalarTower.of_algebraMap_eq' rfl
    have hcomm := AlgEquiv.restrictNormal_commutes σ K⟮θ i⟯ (AdjoinSimple.gen K (θ i))
    have hi : σ.restrictNormal K⟮θ i⟯ = 1 := congr_fun hσ i
    rw [hi, AlgEquiv.one_apply] at hcomm
    exact hcomm.symm
  let E := ⨆ i : Fin n, K⟮θ i⟯
  have hsub : E ≤
      (IntermediateField.fixedField (Subgroup.closure ({σ} : Set Gal(E/K)))).map E.val :=
    iSup_le fun i ↦ IntermediateField.adjoin_simple_le_iff.mpr <| by
      refine ⟨⟨θ i, le_iSup (fun j ↦ K⟮θ j⟯) i (mem_adjoin_simple_self K (θ i))⟩,
        (IntermediateField.mem_fixedField_iff _ _).mpr fun τ hτ ↦ ?_, rfl⟩
      rw [Subgroup.mem_closure_singleton] at hτ
      rcases hτ with ⟨k, rfl⟩
      change (σ ^ k) _ = _
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix i, ih]
      | pred k ih =>
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have hinv : σ⁻¹ ⟨θ i, le_iSup (fun j ↦ K⟮θ j⟯) i (mem_adjoin_simple_self K (θ i))⟩ =
            ⟨θ i, le_iSup (fun j ↦ K⟮θ j⟯) i (mem_adjoin_simple_self K (θ i))⟩ := by
          rw [AlgEquiv.aut_inv]
          conv_lhs => rw [← hfix i]
          exact σ.symm_apply_apply _
        rw [hinv, ih]
  ext x
  obtain ⟨y, hy, hyx⟩ := hsub x.2
  have hyeq : y = x := Subtype.ext hyx
  subst hyeq
  exact congr_arg Subtype.val ((IntermediateField.mem_fixedField_iff _ y).mp hy σ
    (Subgroup.subset_closure (Set.mem_singleton σ)))

/-- Canonical `n`-fold Galois group product isomorphism
`Gal(↥(⨆ i : Fin n, K⟮θ i⟯)/K) ≃* (∀ i : Fin n, Gal(K⟮θ i⟯/K))` via componentwise restriction. -/
noncomputable def compositumArtinSchreierGaloisGroupPi (p : ℕ) [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [CharP K p] [Algebra K L] {n : ℕ}
    {a : Fin n → K} {θ : Fin n → L}
    (hθ : ∀ i : Fin n, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0)
    (hli : LinearIndependent (ZMod p) (fun i : Fin n ↦ Field.artinSchreierCokerMk K p (a i))) :
    Gal(↥(⨆ i : Fin n, K⟮θ i⟯)/K) ≃* (∀ i : Fin n, Gal(K⟮θ i⟯/K)) :=
  let _ : IsGalois K ↥(⨆ i : Fin n, K⟮θ i⟯) := isGalois_iSup_artinSchreier p hθ
  let _ : FiniteDimensional K ↥(⨆ i : Fin n, K⟮θ i⟯) :=
    finiteDimensional_iSup_artinSchreier p hθ
  let _ : ∀ i : Fin n, IsGalois K K⟮θ i⟯ :=
    fun i ↦ IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p (hθ i)
  let _ : ∀ i : Fin n, FiniteDimensional K K⟮θ i⟯ := fun i ↦
    IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
      (Fact.out : p.Prime).one_lt (hθ i)
  let _ : Fintype Gal(↥(⨆ i : Fin n, K⟮θ i⟯)/K) := Fintype.ofFinite _
  let _ : Fintype (∀ i : Fin n, Gal(K⟮θ i⟯/K)) := Fintype.ofFinite _
  have hcard : Fintype.card Gal(↥(⨆ i : Fin n, K⟮θ i⟯)/K) =
      Fintype.card (∀ i : Fin n, Gal(K⟮θ i⟯/K)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank K ↥(⨆ i : Fin n, K⟮θ i⟯),
      compositum_artinSchreier_finrank_eq_pow p hθ hli, Nat.card_pi]
    simp only [IsGalois.card_aut_eq_finrank]
    have hfin_i : ∀ i : Fin n, Module.finrank K K⟮θ i⟯ = p := fun i ↦
      IntermediateField.finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p (hθ i)
        (notMem_bot_of_linearIndependent_i hθ hli i)
    simp [hfin_i]
  MulEquiv.ofBijective (iSupArtinSchreierPiHom p hθ)
    ((Fintype.bijective_iff_injective_and_card (iSupArtinSchreierPiHom p hθ)).mpr
      ⟨iSupArtinSchreierPiHom_injective p hθ, hcard⟩)

/-- Evaluation of the `i`-th component of `compositumArtinSchreierGaloisGroupPi`. -/
@[simp, grind =]
theorem compositumArtinSchreierGaloisGroupPi_apply (p : ℕ) [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [CharP K p] [Algebra K L] {n : ℕ}
    {a : Fin n → K} {θ : Fin n → L}
    (hθ : ∀ i : Fin n, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0)
    (hli : LinearIndependent (ZMod p) (fun i : Fin n ↦ Field.artinSchreierCokerMk K p (a i)))
    (σ : Gal(↥(⨆ i : Fin n, K⟮θ i⟯)/K)) (i : Fin n) (x : K⟮θ i⟯) :
    ((compositumArtinSchreierGaloisGroupPi p hθ hli σ i) x : L) =
      (σ ⟨x.1, le_iSup (fun j : Fin n ↦ K⟮θ j⟯) i x.2⟩ : L) := by
  let _ : Normal K K⟮θ i⟯ := IntermediateField.normal_adjoin_of_aeval_artinSchreier_eq_zero p (hθ i)
  let _ : Algebra K⟮θ i⟯ ↥(⨆ j : Fin n, K⟮θ j⟯) :=
    (IntermediateField.inclusion (le_iSup (fun j : Fin n ↦ K⟮θ j⟯) i)).toAlgebra
  have : IsScalarTower K K⟮θ i⟯ ↥(⨆ j : Fin n, K⟮θ j⟯) := IsScalarTower.of_algebraMap_eq' rfl
  change ((σ.restrictNormal K⟮θ i⟯) x : L) = _
  exact congr_arg Subtype.val (AlgEquiv.restrictNormal_commutes σ K⟮θ i⟯ x)

/-- Canonical isomorphism `Gal(↥(⨆ i : Fin n, K⟮θ i⟯)/K) ≃* (Fin n → Multiplicative (ZMod p))`
for an `n`-fold linearly independent Artin–Schreier compositum. -/
noncomputable def compositumArtinSchreierGaloisGroupPiEquivZMod (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L] {n : ℕ}
    {a : Fin n → K} {θ : Fin n → L}
    (hθ : ∀ i : Fin n, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0)
    (hli : LinearIndependent (ZMod p) (fun i : Fin n ↦ Field.artinSchreierCokerMk K p (a i))) :
    Gal(↥(⨆ i : Fin n, K⟮θ i⟯)/K) ≃* (Fin n → Multiplicative (ZMod p)) :=
  (compositumArtinSchreierGaloisGroupPi p hθ hli).trans
    (MulEquiv.piCongrRight fun i ↦ IntermediateField.artinSchreierAutEquivZMod p (hθ i)
      (notMem_bot_of_linearIndependent_i hθ hli i))

/-- Evaluation of the `i`-th component of `compositumArtinSchreierGaloisGroupPiEquivZMod`. -/
@[simp, grind =]
theorem compositumArtinSchreierGaloisGroupPiEquivZMod_apply (p : ℕ) [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [CharP K p] [Algebra K L] {n : ℕ}
    {a : Fin n → K} {θ : Fin n → L}
    (hθ : ∀ i : Fin n, Polynomial.aeval (θ i) (Polynomial.artinSchreier p (a i)) = 0)
    (hli : LinearIndependent (ZMod p) (fun i : Fin n ↦ Field.artinSchreierCokerMk K p (a i)))
    (σ : Gal(↥(⨆ i : Fin n, K⟮θ i⟯)/K)) (i : Fin n)
    (hnot : θ i ∉ (⊥ : IntermediateField K L)) :
    compositumArtinSchreierGaloisGroupPiEquivZMod p hθ hli σ i =
      IntermediateField.artinSchreierAutEquivZMod p (hθ i) hnot
        (compositumArtinSchreierGaloisGroupPi p hθ hli σ i) := by
  rfl

end ArtinSchreierComposita

section AlgHomBridge

/-- Artin–Schreier companion to `TauCeti.exists_algHom_apply_eq_of_sq_eq`: if `y : L` and
`z : M` satisfy `y ^ p - y = algebraMap K L a` and `z ^ p - z = algebraMap K M a` (`1 < p`) with
`[K⟮y⟯ : K] = p`, any `K`-algebra homomorphism `M →ₐ[K] L` can be conjugated in `[Normal K L]` to
send `z` to `y`. -/
theorem exists_algHom_apply_eq_of_artinSchreier_eq {K L M : Type*} [Field K] [Field L] [Ring M]
    [Algebra K L] [Algebra K M] [Normal K L] {p : ℕ} (hp : 1 < p) {a : K} {y : L} {z : M}
    (hy : y ^ p - y = algebraMap K L a) (hydegree : Module.finrank K K⟮y⟯ = p)
    (hz : z ^ p - z = algebraMap K M a) (hφ : Nonempty (M →ₐ[K] L)) :
    ∃ φ : M →ₐ[K] L, φ z = y := by
  obtain ⟨φ⟩ := hφ
  have hya : Polynomial.aeval y (Polynomial.artinSchreier p a) = 0 :=
    (Polynomial.aeval_artinSchreier_eq_zero_iff p a y).mpr hy
  have hyint : IsIntegral K y :=
    IntermediateField.isIntegral_of_aeval_artinSchreier_eq_zero hp hya
  have hmin : minpoly K y = Polynomial.artinSchreier p a := by
    have hdeg : (minpoly K y).natDegree = p :=
      (IntermediateField.adjoin.finrank hyint).symm.trans hydegree
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyint)
      (Polynomial.monic_artinSchreier hp a) (minpoly.dvd K y hya)
      ((Polynomial.natDegree_artinSchreier hp a).trans_le hdeg.ge)).symm
  have hroot : Polynomial.aeval (φ z) (minpoly K y) = 0 := by
    rw [hmin, Polynomial.aeval_artinSchreier_eq_zero_iff, ← map_pow, ← map_sub, hz, φ.commutes]
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root hyint.isAlgebraic hroot
  exact ⟨σ.toAlgHom.comp φ, hσ⟩

/-- Bridge to `TauCeti.exists_algHom_apply_eq_of_sq_eq` in characteristic `p ≠ 2`: if `r : K` is
not a square, `y : L` and `z : M` are square roots of `r`, and `Nonempty (M →ₐ[K] L)`, then
`K⟮y⟯ / K` is Galois and some `φ : M →ₐ[K] L` maps `z` to `y`. -/
theorem exists_algHom_apply_eq_of_sq_eq_of_charP_ne_two {K L M : Type*} [Field K] [Field L]
    [Semiring M] [Algebra K L] [Algebra K M] [Normal K L] (p : ℕ) [CharP K p] (hp2 : p ≠ 2)
    {r : K} {y : L} {z : M} (hy : y ^ 2 = algebraMap K L r) (hnsq : ¬ IsSquare r)
    (hz : z ^ 2 = algebraMap K M r) (hφ : Nonempty (M →ₐ[K] L)) :
    (∃ φ : M →ₐ[K] L, φ z = y) ∧ IsGalois K K⟮y⟯ := by
  have hyint : IsIntegral K y := .of_pow two_pos (hy ▸ isIntegral_algebraMap)
  have hnot_bot : y ∉ (⊥ : IntermediateField K L) := fun hmem ↦ by
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp hmem
    exact hnsq ⟨w, (algebraMap K L).injective (by rw [map_mul, hw, ← sq, hy])⟩
  have hdiv : minpoly K y ∣ Polynomial.X ^ 2 - Polynomial.C r := minpoly.dvd K y (by simp [hy])
  have hmon : (Polynomial.X ^ 2 - Polynomial.C r : K[X]).Monic :=
    Polynomial.monic_X_pow_sub_C r two_ne_zero
  have hdeg_le : (minpoly K y).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdiv hmon.ne_zero).trans
      (Polynomial.natDegree_X_pow_sub_C r).le
  have hdeg_ge : 2 ≤ (minpoly K y).natDegree := by
    by_contra! hlt
    have h1 : (minpoly K y).natDegree = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp hlt) (minpoly.natDegree_pos hyint)
    exact hnot_bot ((IntermediateField.finrank_eq_one_iff.mp
      ((IntermediateField.adjoin.finrank hyint).trans h1)) ▸ mem_adjoin_simple_self K y)
  have hydegree : Module.finrank K K⟮y⟯ = 2 :=
    (IntermediateField.adjoin.finrank hyint).trans (le_antisymm hdeg_le hdeg_ge)
  refine ⟨TauCeti.exists_algHom_apply_eq_of_sq_eq hy hydegree hz hφ, ?_⟩
  have h2ne : (2 : K) ≠ 0 := fun h2 ↦ by
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2
    rcases CharP.char_is_prime_or_zero K p with hp | rfl
    · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
    · exact absurd hdvd (by decide)
  have hsep_poly : (Polynomial.X ^ 2 - Polynomial.C r : K[X]).Separable :=
    Polynomial.separable_X_pow_sub_C r h2ne (by rintro rfl; exact hnsq ⟨0, by ring⟩)
  let y₀ : K⟮y⟯ := AdjoinSimple.gen K y
  have hy₀ : y₀ ^ 2 = algebraMap K K⟮y⟯ r :=
    K⟮y⟯.val.injective (by simpa [y₀] using hy)
  have hsplit : ((Polynomial.X ^ 2 - Polynomial.C r).map (algebraMap K K⟮y⟯)).Splits := by
    have hfac : (Polynomial.X ^ 2 - Polynomial.C r).map (algebraMap K K⟮y⟯) =
        (Polynomial.X - Polynomial.C y₀) * (Polynomial.X + Polynomial.C y₀) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        ← hy₀, map_pow]
      ring
    rw [hfac]
    exact (Polynomial.Splits.X_sub_C y₀).mul (by simp)
  have hy_root : y₀ ∈ (Polynomial.X ^ 2 - Polynomial.C r).rootSet K⟮y⟯ := by
    rw [Polynomial.mem_rootSet_of_ne hmon.ne_zero]
    simp [hy₀]
  have hy₀_int : IsIntegral K y₀ := ⟨Polynomial.X ^ 2 - Polynomial.C r, hmon, by simp [hy₀]⟩
  have htop : Algebra.adjoin K ((Polynomial.X ^ 2 - Polynomial.C r).rootSet K⟮y⟯) = ⊤ := by
    rw [eq_top_iff]
    have h2 : Algebra.adjoin K {y₀} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hy₀_int.isAlgebraic,
        IntermediateField.adjoin_adjoinSimple_gen_eq_top y, IntermediateField.top_toSubalgebra]
    rw [← h2]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hy_root)
  have : Polynomial.IsSplittingField K K⟮y⟯ (Polynomial.X ^ 2 - Polynomial.C r) :=
    ⟨hsplit, htop⟩
  exact IsGalois.of_separable_splitting_field hsep_poly

end AlgHomBridge

/-! ### 2. Surjectivity of $\wp$ on Closed Fields and `TauCeti.AlgebraicClosure` Bridges -/

section AlgebraicClosureBridge

/-- On any separably closed field `L` of prime characteristic `p`, `ExpChar.artinSchreierHom L p`
is surjective. -/
theorem isSepClosed_artinSchreier_surjective (L : Type*) [Field L] [IsSepClosed L]
    (p : ℕ) [Fact p.Prime] [CharP L p] :
    Function.Surjective (ExpChar.artinSchreierHom L p) :=
  (Field.isArtinSchreierClosed_iff_surjective_artinSchreierHom L p).mp
    (Field.IsArtinSchreierClosed.of_isSepClosed L)

/-- On any algebraically closed field `L` of prime characteristic `p`,
`ExpChar.artinSchreierHom L p` is surjective. -/
theorem isAlgClosed_artinSchreier_surjective (L : Type*) [Field L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [CharP L p] :
    Function.Surjective (ExpChar.artinSchreierHom L p) :=
  isSepClosed_artinSchreier_surjective L p

/-- On `AlgebraicClosure K` for any characteristic-`p` field `K`, `ExpChar.artinSchreierHom` is
surjective. -/
theorem algebraicClosure_artinSchreier_surjective (K : Type*) [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Surjective (ExpChar.artinSchreierHom (AlgebraicClosure K) p) :=
  isAlgClosed_artinSchreier_surjective (AlgebraicClosure K) p

/-- The Artin–Schreier cokernel `Field.ArtinSchreierCoker (AlgebraicClosure K) p` vanishes. -/
theorem algebraicClosure_artinSchreierCoker_subsingleton (K : Type*) [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Subsingleton (Field.ArtinSchreierCoker (AlgebraicClosure K) p) :=
  ⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := Field.artinSchreierCokerMk_surjective (AlgebraicClosure K) p x
    obtain ⟨b, rfl⟩ := Field.artinSchreierCokerMk_surjective (AlgebraicClosure K) p y
    rw [(Field.artinSchreierCokerMk_eq_zero_iff p a).mpr
        (algebraicClosure_artinSchreier_surjective K p a),
      (Field.artinSchreierCokerMk_eq_zero_iff p b).mpr
        (algebraicClosure_artinSchreier_surjective K p b)]⟩

/-- Every Artin–Schreier polynomial `Polynomial.artinSchreier p a` splits over
`AlgebraicClosure K`. -/
theorem algebraicClosure_artinSchreierPoly_splits (K : Type*) [Field K] (p : ℕ) (a : K) :
    ((Polynomial.artinSchreier p a).map (algebraMap K (AlgebraicClosure K))).Splits :=
  IsAlgClosed.splits _

/-- If `k` is integrally closed in `K` (`IsIntegrallyClosedIn k K`) in characteristic `p` and
`Polynomial.artinSchreier p a` is irreducible over `k`, then
`K ⊗[k] AdjoinRoot (Polynomial.artinSchreier p a)` is an integral domain. -/
theorem isDomain_tensorProduct_adjoinRoot_artinSchreier_of_isIntegrallyClosedIn
    {k K : Type*} [Field k] [Field K] [Algebra k K] (hex : IsIntegrallyClosedIn k K)
    (p : ℕ) [CharP k p] (a : k) [Fact (Irreducible (Polynomial.artinSchreier p a))] :
    IsDomain (K ⊗[k] AdjoinRoot (Polynomial.artinSchreier p a)) :=
  have : Algebra.IsSeparable k (AdjoinRoot (Polynomial.artinSchreier p a)) :=
    AdjoinRoot.isSeparable_artinSchreier p a
  TauCeti.isDomain_tensorProduct_of_isIntegrallyClosedIn hex
    (AdjoinRoot (Polynomial.artinSchreier p a))

/-- If `K ⊗[k] L` is a domain for some algebraically closed extension `L / k` in prime
characteristic `p`, then `k` is algebraically closed in `K` (`algebraicClosure k K = ⊥`) and
irreducible Artin–Schreier polynomials over `k` remain irreducible over `K`. -/
theorem algebraicClosure_eq_bot_of_isDomain_tensorProduct_charP
    {k K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L] [IsDomain (K ⊗[k] L)] :
    algebraicClosure k K = ⊥ ∧
      ∀ a : k, Irreducible (Polynomial.artinSchreier p a) →
        Irreducible (Polynomial.artinSchreier p (algebraMap k K a)) := by
  have hbot : algebraicClosure k K = ⊥ :=
    TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct L
  refine ⟨hbot, fun a ha ↦ ?_⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  rw [Polynomial.irreducible_artinSchreier_iff] at ha ⊢
  intro w hw
  have hw_int : IsIntegral k w := IntermediateField.isIntegral_of_aeval_artinSchreier_eq_zero
    (Fact.out : p.Prime).one_lt ((Polynomial.aeval_artinSchreier_eq_zero_iff p a w).mpr hw)
  have hw_alg : w ∈ algebraicClosure k K := mem_algebraicClosure_iff'.mpr hw_int
  rw [hbot] at hw_alg
  obtain ⟨u, hu⟩ := IntermediateField.mem_bot.mp hw_alg
  exact ha u ((algebraMap k K).injective (by rw [map_sub, map_pow, hu, hw]))

/-- Upgrade of `AlgebraicIndependent.linearDisjoint_algebraicClosure` to `IntermediateField`:
the relative algebraic closure `algebraicClosure k K` is linearly disjoint from the purely
transcendental field `IntermediateField.adjoin k (Set.range x)` generated by an algebraically
independent family `x : ι → K`. -/
theorem linearDisjoint_algebraicClosure_adjoin_of_algebraicIndependent
    {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*} {x : ι → K}
    (hx : AlgebraicIndependent k x) :
    (algebraicClosure k K).LinearDisjoint (IntermediateField.adjoin k (Set.range x)) := by
  classical
  let A := algebraicClosure k K
  let S := Algebra.adjoin k (Set.range x)
  let b := Module.Basis.ofVectorSpace k A
  have hS_li : LinearIndependent S (A.val ∘ b) :=
    hx.linearDisjoint_algebraicClosure.linearIndependent_left_of_flat b.linearIndependent
  refine IntermediateField.LinearDisjoint.of_basis_left b ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hdiv (j : _) : ∃ (r d : S), d ≠ 0 ∧ (g j : K) = (r : K) / (d : K) := by
    obtain ⟨r, hr, d, hd, hdiv⟩ := IntermediateField.mem_adjoin_iff_div.mp (g j).2
    by_cases hd0 : d = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hdiv, hd0]⟩
    · exact ⟨⟨r, hr⟩, ⟨d, hd⟩, fun h ↦ hd0 (congr_arg Subtype.val h), hdiv⟩
  choose r d hd0 hgr using hdiv
  let D : S := ∏ j ∈ s, d j
  let c : _ → S := fun j ↦ r j * ∏ k ∈ s.erase j, d k
  have hc_eq (j : _) (hj : j ∈ s) : (c j : K) = (D : K) * (g j : K) := by
    have hD_split : (D : K) = (d j : K) * ∏ k ∈ s.erase j, (d k : K) := by
      change S.val (∏ k ∈ s, d k) = _
      rw [map_prod]
      exact (Finset.mul_prod_erase s (fun k ↦ (d k : K)) hj).symm
    have hdz : (d j : K) ≠ 0 := fun h ↦ hd0 j (Subtype.ext h)
    calc (c j : K)
        = (r j : K) * ∏ k ∈ s.erase j, (d k : K) := by
          change S.val (r j * ∏ k ∈ s.erase j, d k) = _
          rw [map_mul, map_prod]; rfl
      _ = ((d j : K) * (g j : K)) * ∏ k ∈ s.erase j, (d k : K) := by
          rw [hgr j, mul_div_cancel₀ _ hdz]
      _ = ((d j : K) * ∏ k ∈ s.erase j, (d k : K)) * (g j : K) := by ring
      _ = (D : K) * (g j : K) := by rw [← hD_split]
  have hsum_S : ∑ j ∈ s, c j • (A.val ∘ b) j = 0 := by
    calc ∑ j ∈ s, c j • (A.val ∘ b) j
        = ∑ j ∈ s, (D : K) * ((g j : K) * (b j : K)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          change (c j : K) * (b j : K) = _
          rw [hc_eq j hj, mul_assoc]
      _ = (D : K) * ∑ j ∈ s, (g j : K) * (b j : K) := (Finset.mul_sum _ _ _).symm
      _ = 0 := by
          have : ∑ j ∈ s, (g j : K) * (b j : K) = 0 := hg
          rw [this, mul_zero]
  rw [linearIndependent_iff'] at hS_li
  have hprod0 : (∏ k ∈ s.erase i, d k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd0 k
  have hri : r i = 0 := (mul_eq_zero.mp (hS_li s c hsum_S i hi)).resolve_right hprod0
  apply Subtype.ext
  change (g i : K) = 0
  rw [hgr i, hri, ZeroMemClass.coe_zero, zero_div]

/-- Any simple Artin–Schreier extension `k⟮θ⟯` (`1 < p`) inside `K` is linearly disjoint from
the simple transcendental extension `k⟮t⟯`. -/
theorem linearDisjoint_artinSchreier_adjoin_transcendental {k K : Type*} [Field k] [Field K]
    [Algebra k K] {p : ℕ} (hp : 1 < p) {a : k} {θ t : K}
    (hθ : Polynomial.aeval θ (Polynomial.artinSchreier p a) = 0)
    (ht : Transcendental k t) :
    k⟮θ⟯.LinearDisjoint k⟮t⟯ := by
  have hx : AlgebraicIndependent k (fun _ : Unit ↦ t) :=
    (algebraicIndependent_singleton_iff ()).mpr ht
  have hld := linearDisjoint_algebraicClosure_adjoin_of_algebraicIndependent hx
  rw [Set.range_const] at hld
  have hle : k⟮θ⟯ ≤ algebraicClosure k K :=
    IntermediateField.adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff'.mpr
      (IntermediateField.isIntegral_of_aeval_artinSchreier_eq_zero hp hθ))
  exact hld.of_le_left hle

end AlgebraicClosureBridge

/-! ### 3. Finite-Field Absolute-Trace Criterion and Exact Irreducible Count -/

section FiniteFieldTrace

/-- Over a finite field `K` of prime characteristic `p`, `Algebra.trace (ZMod p) K` maps into
`K` as `ExpChar.frobeniusTrace K p (Module.finrank (ZMod p) K)`. -/
theorem algebraMap_trace_zmod_eq_frobeniusTrace {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (a : K) :
    algebraMap (ZMod p) K (Algebra.trace (ZMod p) K a) =
      ExpChar.frobeniusTrace K p (Module.finrank (ZMod p) K) a := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, ExpChar.frobeniusTrace_apply]

/-- Over a finite field `K` of prime characteristic `p`, `Algebra.trace (ZMod p) K a = 0` iff
`ExpChar.frobeniusTrace K p (Module.finrank (ZMod p) K) a = 0`. -/
theorem trace_zmod_eq_zero_iff_frobeniusTrace_eq_zero {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (a : K) :
    Algebra.trace (ZMod p) K a = 0 ↔
      ExpChar.frobeniusTrace K p (Module.finrank (ZMod p) K) a = 0 := by
  rw [← algebraMap_trace_zmod_eq_frobeniusTrace p a,
    map_eq_zero_iff _ (algebraMap (ZMod p) K).injective]

/-- Additive Hilbert 90 trace criterion for finite fields:
`a ∈ (ExpChar.artinSchreierHom K p).range` if and only if `Algebra.trace (ZMod p) K a = 0`. -/
theorem mem_range_artinSchreierHom_iff_trace_eq_zero {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (a : K) :
    a ∈ (ExpChar.artinSchreierHom K p).range ↔ Algebra.trace (ZMod p) K a = 0 := by
  let _ := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ Module.finrank (ZMod p) K := by
    rw [@Module.card_eq_pow_finrank (ZMod p) K, ZMod.card]
  rw [ExpChar.mem_range_artinSchreierHom_iff_frobeniusTrace_eq_zero p hcard a,
    trace_zmod_eq_zero_iff_frobeniusTrace_eq_zero]

/-- **Trace criterion for irreducibility of Artin–Schreier polynomials over finite fields**:
`Polynomial.artinSchreier p a` is irreducible over `K` iff `Algebra.trace (ZMod p) K a ≠ 0`. -/
theorem finiteField_artinSchreier_irred_iff_trace_ne_zero {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (a : K) :
    Irreducible (Polynomial.artinSchreier p a) ↔ Algebra.trace (ZMod p) K a ≠ 0 := by
  rw [Polynomial.irreducible_artinSchreier_iff]
  simpa only [AddMonoidHom.mem_range, ExpChar.artinSchreierHom_apply, not_exists] using
    not_congr (mem_range_artinSchreierHom_iff_trace_eq_zero p a)

/-- **Trace criterion for splitting of Artin–Schreier polynomials over finite fields**:
`Polynomial.artinSchreier p a` splits over `K` iff `Algebra.trace (ZMod p) K a = 0`. -/
theorem finiteField_artinSchreier_splits_iff_trace_eq_zero {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (a : K) :
    (Polynomial.artinSchreier p a).Splits ↔ Algebra.trace (ZMod p) K a = 0 := by
  rw [← mem_range_artinSchreierHom_iff_trace_eq_zero p a]
  refine ⟨fun hsp ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · have hdeg : (Polynomial.artinSchreier p a).degree ≠ 0 := by
      rw [Polynomial.degree_artinSchreier (Fact.out : p.Prime).one_lt]
      exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    obtain ⟨w, hw⟩ := hsp.exists_eval_eq_zero hdeg
    exact ⟨w, (Polynomial.isRoot_artinSchreier_iff p a w).mp hw⟩
  · simpa [Polynomial.map_id] using Polynomial.splits_artinSchreier_of_aeval_eq_zero p
      ((Polynomial.aeval_artinSchreier_eq_zero_iff p a w).mpr hw)

private noncomputable def finiteFieldArtinSchreierTraceLinearMap (K : Type*) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Field.ArtinSchreierCoker K p →ₗ[ZMod p] ZMod p :=
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let f : Field.ArtinSchreierCoker K p →+ ZMod p :=
    QuotientAddGroup.lift (ExpChar.artinSchreierHom K p).range
      (Algebra.trace (ZMod p) K).toAddMonoidHom fun x hx ↦
        AddMonoidHom.mem_ker.mpr ((mem_range_artinSchreierHom_iff_trace_eq_zero p x).mp hx)
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun c x ↦ by
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, RingHom.id_apply, Nat.cast_smul_eq_nsmul] }

private lemma finiteFieldArtinSchreierTraceLinearMap_bijective (K : Type*) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Bijective (finiteFieldArtinSchreierTraceLinearMap K p) := by
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  refine ⟨fun x y hxy ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Field.artinSchreierCokerMk_surjective K p x
    obtain ⟨b, rfl⟩ := Field.artinSchreierCokerMk_surjective K p y
    rw [← sub_eq_zero, ← map_sub, Field.artinSchreierCokerMk_eq_zero_iff]
    have htr : Algebra.trace (ZMod p) K (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    simpa [AddMonoidHom.mem_range] using
      (mem_range_artinSchreierHom_iff_trace_eq_zero p (a - b)).mpr htr
  · obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod p) K c
    exact ⟨Field.artinSchreierCokerMk K p a, ha⟩

/-- Canonical `(ZMod p)`-linear isomorphism `Field.ArtinSchreierCoker K p ≃ₗ[ZMod p] ZMod p`
induced by the absolute trace `Algebra.trace (ZMod p) K` over a finite field `K`. -/
noncomputable def finiteFieldArtinSchreierCokerEquivZMod (K : Type*) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Field.ArtinSchreierCoker K p ≃ₗ[ZMod p] ZMod p :=
  LinearEquiv.ofBijective (finiteFieldArtinSchreierTraceLinearMap K p)
    (finiteFieldArtinSchreierTraceLinearMap_bijective K p)

/-- Definitional characterization of `finiteFieldArtinSchreierCokerEquivZMod` on coset
representatives. -/
theorem finiteFieldArtinSchreierCokerEquivZMod_def (K : Type*) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (a : K) :
    finiteFieldArtinSchreierCokerEquivZMod K p (Field.artinSchreierCokerMk K p a) =
      Algebra.trace (ZMod p) K a := by
  obtain rfl : ‹Algebra (ZMod p) K› = ZMod.algebra K p := Subsingleton.elim _ _
  rfl

/-- Pointwise evaluation of `finiteFieldArtinSchreierCokerEquivZMod`. -/
@[simp, grind =]
theorem finiteFieldArtinSchreierCokerEquivZMod_apply {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (a : K) :
    finiteFieldArtinSchreierCokerEquivZMod K p (Field.artinSchreierCokerMk K p a) =
      Algebra.trace (ZMod p) K a :=
  finiteFieldArtinSchreierCokerEquivZMod_def K p a

/-- Over any finite field `K` of characteristic `p`, `Field.ArtinSchreierCoker K p` has
cardinality `p`. -/
theorem finiteField_natCard_artinSchreierCoker (K : Type*) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Nat.card (Field.ArtinSchreierCoker K p) = p := by
  rw [Nat.card_congr (finiteFieldArtinSchreierCokerEquivZMod K p).toEquiv, Nat.card_zmod]

/-- Over any finite field `K` of characteristic `p`, `Field.ArtinSchreierCoker K p` has
`(ZMod p)`-dimension `1`. -/
theorem finiteField_finrank_artinSchreierCoker (K : Type*) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Module.finrank (ZMod p) (Field.ArtinSchreierCoker K p) = 1 := by
  rw [(finiteFieldArtinSchreierCokerEquivZMod K p).finrank_eq, Module.finrank_self]

/-- **Exact count of irreducible Artin–Schreier polynomials over a finite field**: over a finite
field `K` of characteristic `p` and cardinality `p ^ n`, there are `(p - 1) * p ^ (n - 1)` elements
`a : K` for which `Polynomial.artinSchreier p a` is irreducible. -/
theorem finiteField_card_irred_artinSchreier_eq {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ} (hcard : Nat.card K = p ^ n) :
    Nat.card { a : K // Irreducible (Polynomial.artinSchreier p a) } = (p - 1) * p ^ (n - 1) := by
  classical
  let _ := Fintype.ofFinite K
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hn : 1 ≤ n := by
    by_contra! hn0
    interval_cases n
    have h1 : 1 < Nat.card K := Finite.one_lt_card
    lia
  have hfcard : Fintype.card K = p ^ n := by rwa [← Nat.card_eq_fintype_card]
  have hrange : Nat.card { a : K // Algebra.trace (ZMod p) K a = 0 } = p ^ (n - 1) := by
    have heq : { a : K // Algebra.trace (ZMod p) K a = 0 } ≃
        (ExpChar.artinSchreierHom K p).range :=
      Equiv.subtypeEquivRight fun a ↦ (mem_range_artinSchreierHom_iff_trace_eq_zero p a).symm
    rw [Nat.card_congr heq, ExpChar.natCard_range_artinSchreierHom p hfcard]
  have hne : Nat.card { a : K // Algebra.trace (ZMod p) K a ≠ 0 } = (p - 1) * p ^ (n - 1) := by
    have hsub : Nat.card { a : K // Algebra.trace (ZMod p) K a ≠ 0 } = p ^ n - p ^ (n - 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hfcard,
        ← Nat.card_eq_fintype_card, hrange]
    rw [hsub]
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hn, pow_succ']
    calc p * p ^ (n - 1) - p ^ (n - 1)
        = p * p ^ (n - 1) - 1 * p ^ (n - 1) := by rw [one_mul]
      _ = (p - 1) * p ^ (n - 1) := (Nat.sub_mul p 1 (p ^ (n - 1))).symm
  have heq_irred : { a : K // Irreducible (Polynomial.artinSchreier p a) } ≃
      { a : K // Algebra.trace (ZMod p) K a ≠ 0 } :=
    Equiv.subtypeEquivRight fun a ↦ finiteField_artinSchreier_irred_iff_trace_ne_zero p a
  exact (Nat.card_congr heq_irred).trans hne

/-- Finrank formulation of the exact irreducible Artin–Schreier count over a finite field. -/
theorem finiteField_card_irred_artinSchreier_finrank {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] :
    Nat.card { a : K // Irreducible (Polynomial.artinSchreier p a) } =
      (p - 1) * p ^ (Module.finrank (ZMod p) K - 1) := by
  let _ := Fintype.ofFinite K
  have hcard : Nat.card K = p ^ Module.finrank (ZMod p) K := by
    rw [Nat.card_eq_fintype_card, @Module.card_eq_pow_finrank (ZMod p) K, ZMod.card]
  exact finiteField_card_irred_artinSchreier_eq p hcard

/-- `Finset.card` formulation of the exact irreducible Artin–Schreier count over a finite field. -/
theorem finiteField_finset_card_irred_artinSchreier_eq {K : Type*} [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ} (hcard : Fintype.card K = p ^ n)
    [DecidablePred fun a : K ↦ Irreducible (Polynomial.artinSchreier p a)] :
    (Finset.univ.filter fun a : K ↦ Irreducible (Polynomial.artinSchreier p a)).card =
      (p - 1) * p ^ (n - 1) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact finiteField_card_irred_artinSchreier_eq p (Nat.card_eq_fintype_card.trans hcard)

/-- Exact count of irreducible Artin–Schreier polynomials over `GaloisField p n`. -/
theorem galoisField_card_irred_artinSchreier_eq (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    Nat.card { a : GaloisField p n // Irreducible (Polynomial.artinSchreier p a) } =
      (p - 1) * p ^ (n - 1) :=
  finiteField_card_irred_artinSchreier_eq p (GaloisField.card p n hn)

/-- Bridge to `TauCeti.FiniteField.natCard_coprime_of_natCast_ne_zero`: in a finite field `K` of
prime characteristic `p`, `Nat.card K` is coprime to `d` iff `(d : K) ≠ 0`. -/
theorem finiteField_natCard_coprime_of_natCast_ne_zero_bridge {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ} :
    (Nat.card K).Coprime d ↔ (d : K) ≠ 0 := by
  refine ⟨fun hcop hd0 ↦ ?_, TauCeti.FiniteField.natCard_coprime_of_natCast_ne_zero⟩
  have hdvd : p ∣ d := (CharP.cast_eq_zero_iff K p d).mp hd0
  let _ := Fintype.ofFinite K
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hcard : Nat.card K = p ^ Module.finrank (ZMod p) K := by
    rw [Nat.card_eq_fintype_card, @Module.card_eq_pow_finrank (ZMod p) K, ZMod.card]
  have hp_dvd_card : p ∣ Nat.card K := by
    rw [hcard]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := K)).ne'
  have hp_dvd_gcd : p ∣ Nat.gcd (Nat.card K) d := Nat.dvd_gcd hp_dvd_card hdvd
  rw [hcop.gcd_eq_one] at hp_dvd_gcd
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hp_dvd_gcd)

/-- Bridge to `TauCeti.FiniteField.odd_card_of_not_isSquare` and
`TauCeti.FiniteField.ringChar_ne_two_of_odd_card`: if a finite field `K` of prime characteristic
`p` contains a non-square `r : K`, then `p ≠ 2`, `(Nat.card K).Coprime 2`, and the count of
irreducible Artin–Schreier polynomials over `K` is even. -/
theorem finiteField_even_card_irred_artinSchreier_of_not_isSquare {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {r : K} (hr : ¬ IsSquare r) :
    p ≠ 2 ∧ (Nat.card K).Coprime 2 ∧
      Even (Nat.card { a : K // Irreducible (Polynomial.artinSchreier p a) }) := by
  have hodd : Odd (Nat.card K) := TauCeti.FiniteField.odd_card_of_not_isSquare hr
  have hring : ringChar K ≠ 2 := TauCeti.FiniteField.ringChar_ne_two_of_odd_card hodd
  have hp2 : p ≠ 2 := fun h ↦ hring ((ringChar.eq K p).trans h)
  have h2ne : ((2 : ℕ) : K) ≠ 0 := fun h0 ↦
    hp2 ((Nat.dvd_prime Nat.prime_two).mp ((CharP.cast_eq_zero_iff K p 2).mp h0) |>.resolve_left
      (Fact.out : p.Prime).ne_one)
  have hcop : (Nat.card K).Coprime 2 :=
    TauCeti.FiniteField.natCard_coprime_of_natCast_ne_zero h2ne
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hcnt := finiteField_card_irred_artinSchreier_finrank p (K := K)
  have hp_odd : Odd p := Nat.odd_iff.mpr (((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2)
  have heven_pred : Even (p - 1) := by
    rcases hp_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  exact ⟨hp2, hcop, hcnt ▸ heven_pred.mul_right _⟩

end FiniteFieldTrace

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Over `ZMod 2`, `artinSchreier 2 1 = X ^ 2 - X - 1` is irreducible, `artinSchreier 2 0` is
reducible, and there is `1` irreducible Artin–Schreier polynomial. -/
theorem zmod_two_irred_artinSchreier_witness :
    Irreducible (Polynomial.artinSchreier 2 (1 : ZMod 2)) ∧
      ¬ Irreducible (Polynomial.artinSchreier 2 (0 : ZMod 2)) ∧
      Nat.card { a : ZMod 2 // Irreducible (Polynomial.artinSchreier 2 a) } = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.irreducible_artinSchreier_iff]
    decide
  · rw [Polynomial.irreducible_artinSchreier_iff]
    push Not
    exact ⟨0, by decide⟩
  · simpa using finiteField_card_irred_artinSchreier_eq 2 (n := 1) (K := ZMod 2) (by simp)

/-- Over `ZMod 3`, there are exactly `2` irreducible Artin–Schreier polynomials. -/
theorem zmod_three_card_irred_artinSchreier_witness :
    Nat.card { a : ZMod 3 // Irreducible (Polynomial.artinSchreier 3 a) } = 2 := by
  simpa using finiteField_card_irred_artinSchreier_eq 3 (n := 1) (K := ZMod 3) (by simp)

/-- Over `GaloisField 2 2` (the field of `4` elements), there are exactly `2` irreducible
Artin–Schreier polynomials. -/
theorem galoisField_two_two_card_irred_artinSchreier_witness :
    Nat.card { a : GaloisField 2 2 // Irreducible (Polynomial.artinSchreier 2 a) } = 2 := by
  simpa using galoisField_card_irred_artinSchreier_eq 2 (n := 2) two_ne_zero

/-- Concrete compositum witness over `RatFunc (ZMod 2)` inside `AlgebraicClosure (RatFunc (ZMod 2))`
exhibiting linear disjointness, degree `4`, and the Galois product decomposition of
`compositumArtinSchreierGaloisGroupProd`. -/
theorem ratFunc_compositum_artinSchreier_witness :
    ∃ (θ₁ θ₂ : AlgebraicClosure (RatFunc (ZMod 2))),
      Polynomial.aeval θ₁ (Polynomial.artinSchreier 2 (RatFunc.X : RatFunc (ZMod 2))) = 0 ∧
      Polynomial.aeval θ₂
        (Polynomial.artinSchreier 2 ((RatFunc.X : RatFunc (ZMod 2)) ^ 3)) = 0 ∧
      (RatFunc (ZMod 2))⟮θ₁⟯.LinearDisjoint (RatFunc (ZMod 2))⟮θ₂⟯ ∧
      Module.finrank (RatFunc (ZMod 2))
        ↥((RatFunc (ZMod 2))⟮θ₁⟯ ⊔ (RatFunc (ZMod 2))⟮θ₂⟯) = 4 ∧
      Nonempty (Gal(↥((RatFunc (ZMod 2))⟮θ₁⟯ ⊔ (RatFunc (ZMod 2))⟮θ₂⟯)/(RatFunc (ZMod 2))) ≃*
        Gal((RatFunc (ZMod 2))⟮θ₁⟯/(RatFunc (ZMod 2))) ×
          Gal((RatFunc (ZMod 2))⟮θ₂⟯/(RatFunc (ZMod 2)))) := by
  have hli_all := RatFunc.linearIndependent_artinSchreierCokerMk (ZMod 2) 2
  have hli : LinearIndependent (ZMod 2)
      ![Field.artinSchreierCokerMk (RatFunc (ZMod 2)) 2 (RatFunc.X : RatFunc (ZMod 2)),
        Field.artinSchreierCokerMk (RatFunc (ZMod 2)) 2 ((RatFunc.X : RatFunc (ZMod 2)) ^ 3)] := by
    have hcomp := hli_all.comp (![0, 1] : Fin 2 → ℕ) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    convert hcomp using 1
    ext i
    fin_cases i
    · change _ = Field.artinSchreierCokerMk (RatFunc (ZMod 2)) 2 (RatFunc.X ^ (0 * 2 + 1))
      simp
    · change _ = Field.artinSchreierCokerMk (RatFunc (ZMod 2)) 2 (RatFunc.X ^ (1 * 2 + 1))
      norm_num
  obtain ⟨θ₁, hθ₁⟩ := Polynomial.exists_aeval_artinSchreier_eq_zero_of_isSepClosed
    (AlgebraicClosure (RatFunc (ZMod 2))) (by decide : 1 < 2) (RatFunc.X : RatFunc (ZMod 2))
  obtain ⟨θ₂, hθ₂⟩ := Polynomial.exists_aeval_artinSchreier_eq_zero_of_isSepClosed
    (AlgebraicClosure (RatFunc (ZMod 2))) (by decide : 1 < 2) ((RatFunc.X : RatFunc (ZMod 2)) ^ 3)
  exact ⟨θ₁, θ₂, hθ₁, hθ₂,
    linearDisjoint_adjoin_artinSchreier_of_linearIndependent 2 hθ₁ hθ₂ hli,
    compositum_artinSchreier_finrank_eq_sq 2 hθ₁ hθ₂ hli,
    ⟨compositumArtinSchreierGaloisGroupProd 2 hθ₁ hθ₂ hli⟩⟩

end Witnesses

end FieldTheory.ArtinSchreierInterop
