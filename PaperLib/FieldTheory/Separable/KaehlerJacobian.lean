module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Localization.Ideal

/-!
# Kähler Differential and Jacobian Criteria for Algebraic Independence and Invariant Fractions

Formalizes: (1) the Kähler differential criterion for algebraic independence over
transcendentally separable and perfect field extensions
(`Algebra.algebraicIndependent_of_linearIndependent_kaehlerDifferential`,
`Algebra.algebraicIndependent_of_linearIndependent_kaehlerDifferential_of_perfectField`);
(2) gradients and the conormal kernel presentation over fraction fields of affine domains
(`MvPolynomial.fractionGradient`, `MvPolynomial.finsuppFractionGradient`,
`KaehlerDifferential.mvPolynomialFractionMap`, `KaehlerDifferential.mvPolynomialPiFractionMap`,
`KaehlerDifferential.isLocalizedModule_map_fractionRing`,
`KaehlerDifferential.ker_mvPolynomialFractionMap`,
`KaehlerDifferential.ker_mvPolynomialFractionMap_of_localization`); (3) the Jacobian matrix rank
criterion (`MvPolynomial.quotientFractionGradient`,
`KaehlerDifferential.mvPolynomialPiFractionMap_quotientFractionGradient`,
`Algebra.algebraicIndependent_of_rank_jacobian`); (4) finite-group invariant fraction quotients
and the Reynolds operator (`MulSemiringAction.exists_fixedPoints_div_of_isFractionRing`,
`MulSemiringAction.exists_fixedPoints_div_of_mem_fixedPoints`,
`MulSemiringAction.reynoldsOperator`); and (5) positive and characteristic-$2$ sharpness witnesses.

## Source correspondence

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, GTM 150, Springer
  (1995), §§16.5–16.6; B. Sturmfels, *Algorithms in Invariant Theory*, Springer (2008), §2.1.
-/

public section

open scoped Cardinal IntermediateField TensorProduct

/-! ### Kähler Differential Criterion for Algebraic Independence -/

section KaehlerIndependence

universe u v w

private lemma finrank_kaehlerDifferential_adjoin_le
    (k : Type*) {L : Type*} [Field k] [Field L] [Algebra k L] (T : Set L) [Finite T] :
    let E := IntermediateField.adjoin k T
    Module.Finite E Ω[E⁄k] ∧ Module.finrank E Ω[E⁄k] ≤ T.ncard := by
  intro E
  classical
  let _ : Fintype T := Fintype.ofFinite T
  let v : T → Ω[E⁄k] :=
    fun t ↦ KaehlerDifferential.D k E ⟨t.1, IntermediateField.subset_adjoin k T t.2⟩
  let M : Submodule E Ω[E⁄k] := Submodule.span E (Set.range v)
  let K₀ : IntermediateField k E :=
    { carrier := {x : E | KaehlerDifferential.D k E x ∈ M}
      zero_mem' := by simp [M]
      add_mem' := fun hx hy ↦ by simpa only [Set.mem_ofPred_eq, map_add] using M.add_mem hx hy
      mul_mem' := fun {x y} hx hy ↦ by
        change KaehlerDifferential.D k E (x * y) ∈ M; rw [Derivation.leibniz]
        exact M.add_mem (M.smul_mem x hy) (M.smul_mem y hx)
      inv_mem' := fun {x} hx ↦ by
        change KaehlerDifferential.D k E x⁻¹ ∈ M; rw [Derivation.leibniz_inv]
        exact M.smul_mem (-x⁻¹ ^ 2) hx
      algebraMap_mem' := fun r ↦ by simp [M] }
  have hE_le : E ≤ K₀.map E.val := IntermediateField.adjoin_le_iff.mpr fun t ht ↦
    ⟨⟨t, IntermediateField.subset_adjoin k T ht⟩, Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩, rfl⟩
  have hM_top : Submodule.span E (Set.range (KaehlerDifferential.D k E)) ≤ M := by
    rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; obtain ⟨y, hy, hyx⟩ := hE_le x.2
    change KaehlerDifferential.D k E y ∈ M at hy; rwa [← Subtype.ext hyx]
  have hspan : M = ⊤ :=
    top_le_iff.mp ((KaehlerDifferential.span_range_derivation (R := k) (S := E)) ▸ hM_top)
  refine ⟨by rw [Module.finite_def, ← hspan]; exact Submodule.fg_span (Set.finite_range v), ?_⟩
  rw [← finrank_top, ← hspan, ← Set.fintypeCard_eq_ncard]
  exact (finrank_span_le_card (Set.range v)).trans <| by
    rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)

private lemma finrank_kaehlerDifferential_lt_of_not_algebraicIndependent
    {k : Type u} {K : Type v} {ι : Type w} [Field k] [Field K] [Algebra k K]
    [Algebra.IsTranscendentalSeparable k K] {f : ι → K} (s : Finset ι)
    (hdep : ¬ AlgebraicIndependent k (fun i : s ↦ f i.1)) :
    let L := IntermediateField.adjoin k (f '' (s : Set ι))
    Module.Finite L Ω[L⁄k] ∧ Module.finrank L Ω[L⁄k] < s.card := by
  intro L
  classical
  have : Finite (f '' (s : Set ι)) := (s.finite_toSet.image f).to_subtype
  obtain ⟨T, hT_tb, hT_sep⟩ :=
    (Algebra.IsTranscendentalSeparable.forall_isSeparablyGenerated L inferInstance).isSeparable
  let E := IntermediateField.adjoin k T
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  have : Subsingleton Ω[L⁄E] := inferInstance
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange k E L) := fun ω ↦
    (KaehlerDifferential.exact_mapBaseChange_map k E L ω).mp (Subsingleton.elim _ _)
  have : Finite T := finite_of_isTranscendenceBasis hT_tb
  obtain ⟨hE_fin, hE_rank⟩ := finrank_kaehlerDifferential_adjoin_le k T
  have : Module.Finite E Ω[E⁄k] := hE_fin
  have : Module.Finite L (L ⊗[E] Ω[E⁄k]) := inferInstance
  have hL_rank_le : Module.finrank L Ω[L⁄k] ≤ T.ncard := by
    calc Module.finrank L Ω[L⁄k] ≤ Module.finrank L (L ⊗[E] Ω[E⁄k]) :=
          LinearMap.finrank_le_finrank_of_surjective hsurj
      _ = Module.finrank E Ω[E⁄k] := Module.finrank_baseChange
      _ ≤ T.ncard := hE_rank
  let g : s → L := fun i ↦ ⟨f i.1, IntermediateField.subset_adjoin k _ ⟨i.1, i.2, rfl⟩⟩
  have hfg_eq : L.val ∘ g = fun i : s ↦ f i.1 := rfl
  have hg_dep : ¬ AlgebraicIndependent k g := fun hg ↦ by
    rw [← hfg_eq] at hdep; exact hdep ((L.val.algebraicIndependent_iff L.val.injective).mpr hg)
  have h_top : IntermediateField.adjoin k (Set.range g) = (⊤ : IntermediateField k L) := by
    rw [eq_top_iff]; intro x _
    have hx_map : x.1 ∈ (IntermediateField.adjoin k (Set.range g)).map L.val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, hfg_eq,
        show Set.range (fun i : s ↦ f i.1) = f '' (s : Set ι) by ext; simp]
      exact x.2
    rw [IntermediateField.mem_map] at hx_map; obtain ⟨y, hy, hyx⟩ := hx_map
    exact Subtype.ext hyx ▸ hy
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range g)) L := ⟨fun x ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ :=
      IntermediateField.mem_adjoin_iff_div.mp (h_top ▸ IntermediateField.mem_top : x ∈ _)
    by_cases hb0 : b = 0
    · subst hb0; rw [div_zero] at hab; subst hab; exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - Polynomial.C ⟨a, ha⟩, fun h0 ↦ hb0 ?_, ?_⟩
    · have h1 := congrArg (fun p : Polynomial (Algebra.adjoin k (Set.range g)) ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
      exact congrArg Subtype.val h1
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change b * x - a = 0; rw [hab, mul_div_cancel₀ _ hb0, sub_self]⟩
  have htrdeg_lt : Cardinal.lift.{w, v} (Algebra.trdeg k L) < Cardinal.lift.{v, w} #s :=
    lt_of_not_ge fun hle ↦
      hg_dep (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k (x := g) hle).1
  have hT_card : (T.ncard : Cardinal.{v}) = Algebra.trdeg k L := by
    rw [Set.cast_ncard (Set.toFinite T), hT_tb.cardinalMk_eq_trdeg]
  have hcard_lt : T.ncard < s.card := by
    simpa only [Cardinal.lift_natCast, Nat.cast_lt] using
      (show Cardinal.lift.{w, v} (T.ncard : Cardinal.{v}) <
        Cardinal.lift.{v, w} (s.card : Cardinal.{w}) by simpa [hT_card] using htrdeg_lt)
  exact ⟨Module.Finite.of_surjective _ hsurj, hL_rank_le.trans_lt hcard_lt⟩

/-- Over a transcendentally separable field extension `K / k`, a family `f : ι → K` whose Kähler
differentials `KaehlerDifferential.D k K (f i)` are `K`-linearly independent in `Ω[K⁄k]` is
algebraically independent over `k`. -/
theorem Algebra.algebraicIndependent_of_linearIndependent_kaehlerDifferential
    {k : Type*} {K : Type*} {ι : Type*} [Field k] [Field K] [Algebra k K]
    [Algebra.IsTranscendentalSeparable k K] {f : ι → K}
    (hf : LinearIndependent K (fun i ↦ KaehlerDifferential.D k K (f i))) :
    AlgebraicIndependent k f := by
  classical
  rw [algebraicIndependent_iff]; intro p hp; by_contra hp0
  let s : Finset ι := p.vars
  have hdep : ¬ AlgebraicIndependent k (fun i : s ↦ f i.1) :=
    fun hs ↦ hp0 ((algebraicIndependent_comp_subtype.mp hs) p p.mem_supported_vars hp)
  let L := IntermediateField.adjoin k (f '' (s : Set ι))
  obtain ⟨hfin, hlt⟩ := finrank_kaehlerDifferential_lt_of_not_algebraicIndependent s hdep
  have : Module.Finite L Ω[L⁄k] := hfin
  let g : s → L := fun i ↦ ⟨f i.1, IntermediateField.subset_adjoin k _ ⟨i.1, i.2, rfl⟩⟩
  have hnotlin : ¬ LinearIndependent L (fun i : s ↦ KaehlerDifferential.D k L (g i)) := fun h ↦
    ((Fintype.card_coe s ▸ hlt).trans_le' h.fintype_card_le_finrank).false
  obtain ⟨c, hc_sum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnotlin
  have hK_sum : ∑ i : s, algebraMap L K (c i) • KaehlerDifferential.D k K (f i.1) = 0 := by
    have hmap := congrArg (KaehlerDifferential.map k k L K) hc_sum
    rw [map_sum, map_zero] at hmap; simp_rw [algebraMap_smul K]; rw [← hmap]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.map_smul, KaehlerDifferential.map_D]; rfl
  have hc0 := Fintype.linearIndependent_iff.mp
    (hf.comp Subtype.val Subtype.val_injective) (fun i ↦ algebraMap L K (c i)) hK_sum i₀
  exact hi₀ ((algebraMap L K).injective (hc0.trans (map_zero _).symm))

/-- Over a perfect base field `k`, a family `f : ι → K` whose Kähler differentials
`KaehlerDifferential.D k K (f i)` are `K`-linearly independent in `Ω[K⁄k]` is algebraically
independent over `k`. -/
theorem Algebra.algebraicIndependent_of_linearIndependent_kaehlerDifferential_of_perfectField
    {k : Type*} {K : Type*} {ι : Type*} [Field k] [Field K] [Algebra k K] [PerfectField k]
    {f : ι → K} (hf : LinearIndependent K (fun i ↦ KaehlerDifferential.D k K (f i))) :
    AlgebraicIndependent k f :=
  Algebra.algebraicIndependent_of_linearIndependent_kaehlerDifferential hf

end KaehlerIndependence

/-! ### Conormal Kernel Presentation and Localized Ideal Criterion -/

section ConormalKernel

namespace MvPolynomial

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
  {σ : Type*} (π : MvPolynomial σ k →ₐ[k] A) (K : Type*) [CommRing K] [Algebra A K]

/-- The gradient of `g : MvPolynomial σ k` pushed forward to `σ → K` via `algebraMap A K ∘ π`. -/
noncomputable def fractionGradient (g : MvPolynomial σ k) : σ → K :=
  fun s ↦ algebraMap A K (π (MvPolynomial.pderiv s g))

/-- Defining formula for `MvPolynomial.fractionGradient`. -/
theorem fractionGradient_def (g : MvPolynomial σ k) :
    fractionGradient π K g = fun s ↦ algebraMap A K (π (MvPolynomial.pderiv s g)) := by rfl

/-- Coordinate evaluation of `MvPolynomial.fractionGradient`. -/
@[simp, grind =]
theorem fractionGradient_apply (g : MvPolynomial σ k) (s : σ) :
    fractionGradient π K g s = algebraMap A K (π (MvPolynomial.pderiv s g)) := by rfl

/-- Finitely supported gradient of `g : MvPolynomial σ k` in `σ →₀ K` via `algebraMap A K ∘ π`. -/
noncomputable def finsuppFractionGradient (g : MvPolynomial σ k) : σ →₀ K :=
  Finsupp.mapRange (algebraMap A K ∘ π) (by simp)
    ((KaehlerDifferential.mvPolynomialBasis k σ).repr (KaehlerDifferential.D k _ g))

/-- Defining formula for `MvPolynomial.finsuppFractionGradient`. -/
theorem finsuppFractionGradient_def (g : MvPolynomial σ k) :
    finsuppFractionGradient π K g = Finsupp.mapRange (algebraMap A K ∘ π) (by simp)
      ((KaehlerDifferential.mvPolynomialBasis k σ).repr (KaehlerDifferential.D k _ g)) := by rfl

/-- Coordinate evaluation of `MvPolynomial.finsuppFractionGradient`. -/
@[simp, grind =]
theorem finsuppFractionGradient_apply (g : MvPolynomial σ k) (s : σ) :
    finsuppFractionGradient π K g s = algebraMap A K (π (MvPolynomial.pderiv s g)) := by
  simp [finsuppFractionGradient]

private lemma finsuppFractionGradient_add (g₁ g₂ : MvPolynomial σ k) :
    finsuppFractionGradient π K (g₁ + g₂) =
      finsuppFractionGradient π K g₁ + finsuppFractionGradient π K g₂ := by ext s; simp

private lemma finsuppFractionGradient_mul (g₁ g₂ : MvPolynomial σ k) :
    finsuppFractionGradient π K (g₁ * g₂) =
      algebraMap A K (π g₁) • finsuppFractionGradient π K g₂ +
        algebraMap A K (π g₂) • finsuppFractionGradient π K g₁ := by
  ext s; simp only [finsuppFractionGradient_apply, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Derivation.leibniz, map_add, map_mul]

end MvPolynomial

namespace KaehlerDifferential

section FractionMaps

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
  {σ : Type*} (π : MvPolynomial σ k →ₐ[k] A) (K : Type*) [CommRing K] [Algebra k K] [Algebra A K]

/-- Canonical `K`-linear map `(σ →₀ K) →ₗ[K] Ω[K⁄k]` sending `e_s` to `D k K (π (X s))`. -/
noncomputable def mvPolynomialFractionMap : (σ →₀ K) →ₗ[K] Ω[K⁄k] :=
  Finsupp.linearCombination K fun s ↦ KaehlerDifferential.D k K (algebraMap A K (π (.X s)))

/-- Evaluation of `KaehlerDifferential.mvPolynomialFractionMap` on a single basis vector. -/
@[simp, grind =]
theorem mvPolynomialFractionMap_single (s : σ) (c : K) :
    mvPolynomialFractionMap π K (Finsupp.single s c) =
      c • KaehlerDifferential.D k K (algebraMap A K (π (.X s))) := by
  simp [mvPolynomialFractionMap]

/-- `KaehlerDifferential.mvPolynomialFractionMap` maps `finsuppFractionGradient π K g` to
`KaehlerDifferential.D k K (algebraMap A K (π g))`. -/
theorem mvPolynomialFractionMap_finsuppFractionGradient [IsScalarTower k A K]
    (g : MvPolynomial σ k) :
    mvPolynomialFractionMap π K (MvPolynomial.finsuppFractionGradient π K g) =
      KaehlerDifferential.D k K (algebraMap A K (π g)) := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [show MvPolynomial.finsuppFractionGradient π K (.C c) = 0 by ext; simp, map_zero,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
      Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [MvPolynomial.finsuppFractionGradient_add, map_add, hp, hq, map_add, map_add, map_add]
  | mul_X p s hp =>
    have hX : MvPolynomial.finsuppFractionGradient π K (.X s) = Finsupp.single s (1 : K) := by
      classical
      ext t; simp [MvPolynomial.pderiv_X, Finsupp.single_apply, Pi.single_apply]
    rw [MvPolynomial.finsuppFractionGradient_mul, hX, map_add, map_smul, map_smul,
      mvPolynomialFractionMap_single, one_smul, hp, map_mul, map_mul, Derivation.leibniz, add_comm]

/-- Finite-type version `(σ → K) →ₗ[K] Ω[K⁄k]` of `KaehlerDifferential.mvPolynomialFractionMap`. -/
noncomputable def mvPolynomialPiFractionMap [Fintype σ] : (σ → K) →ₗ[K] Ω[K⁄k] :=
  (mvPolynomialFractionMap π K).comp (Finsupp.linearEquivFunOnFinite K K σ).symm.toLinearMap

/-- Evaluation of `KaehlerDifferential.mvPolynomialPiFractionMap` on `Pi.single`. -/
@[simp, grind =]
theorem mvPolynomialPiFractionMap_single [Fintype σ] [DecidableEq σ] (s : σ) (c : K) :
    mvPolynomialPiFractionMap π K (Pi.single s c) =
      c • KaehlerDifferential.D k K (algebraMap A K (π (.X s))) := by
  simp [mvPolynomialPiFractionMap]

/-- `KaehlerDifferential.mvPolynomialPiFractionMap` maps `fractionGradient π K g` to
`KaehlerDifferential.D k K (algebraMap A K (π g))`. -/
theorem mvPolynomialPiFractionMap_fractionGradient [Fintype σ] [IsScalarTower k A K]
    (g : MvPolynomial σ k) :
    mvPolynomialPiFractionMap π K (MvPolynomial.fractionGradient π K g) =
      KaehlerDifferential.D k K (algebraMap A K (π g)) := by
  simpa [mvPolynomialPiFractionMap, show (Finsupp.linearEquivFunOnFinite K K σ).symm
    (MvPolynomial.fractionGradient π K g) = MvPolynomial.finsuppFractionGradient π K g by
      ext s; simp] using mvPolynomialFractionMap_finsuppFractionGradient π K g

end FractionMaps

/-- For a localization `K` of `A` at `nonZeroDivisors A`, `KaehlerDifferential.map k k A K`
realizes `Ω[K⁄k]` as the localization of `Ω[A⁄k]` at `nonZeroDivisors A`. -/
theorem isLocalizedModule_map_fractionRing
    (k A K : Type*) [CommRing k] [CommRing A] [CommRing K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
    [IsLocalization (nonZeroDivisors A) K] :
    IsLocalizedModule (nonZeroDivisors A) (KaehlerDifferential.map k k A K) := by
  have : Algebra.FormallyEtale A K := .of_isLocalization (nonZeroDivisors A)
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange k A K) := fun ω ↦
    (KaehlerDifferential.exact_mapBaseChange_map k A K ω).mp (Subsingleton.elim _ _)
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k A K) :=
    (LinearMap.injective_iff_eq_zero_of_exact
      (Algebra.H1Cotangent.exact_δ_mapBaseChange k A K)).mpr (Subsingleton.elim _ _)
  exact (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) K _).mpr <|
    IsBaseChange.of_equiv (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩) fun x ↦
      (KaehlerDifferential.mapBaseChange_tmul k A K 1 x).trans (one_smul _ _)

section ConormalExactness

variable {k A : Type*} [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]
  {σ : Type*} (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
  (K : Type*) [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
  [IsFractionRing A K]

include hπ in
/-- Over a domain `A` presented by a surjection `π : MvPolynomial σ k →ₐ[k] A` and its fraction
field `K`, `LinearMap.ker (mvPolynomialFractionMap π K)` is the `K`-span of the gradients of
elements of `RingHom.ker π.toRingHom`. -/
theorem ker_mvPolynomialFractionMap :
    LinearMap.ker (mvPolynomialFractionMap π K) =
      Submodule.span K (Set.range fun F : RingHom.ker π.toRingHom ↦
        MvPolynomial.finsuppFractionGradient π K F.1) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [LinearMap.mem_ker] at hx
    let _ : Algebra (MvPolynomial σ k) A := π.toRingHom.toAlgebra
    have : IsScalarTower k (MvPolynomial σ k) A := .of_algebraMap_eq' π.comp_algebraMap.symm
    let eA := ((KaehlerDifferential.mvPolynomialBasis k σ).baseChange A).repr
    let φA := (KaehlerDifferential.mapBaseChange k (MvPolynomial σ k) A).comp eA.symm.toLinearMap
    let f₁ : (σ →₀ A) →ₗ[A] (σ →₀ K) := Finsupp.mapRange.linearMap (Algebra.linearMap A K)
    let f₂ := KaehlerDifferential.map k k A K
    have : IsLocalizedModule (nonZeroDivisors A) (Algebra.linearMap A K) :=
      (isLocalizedModule_iff_isLocalization' (nonZeroDivisors A) K).mpr inferInstance
    have : IsLocalizedModule (nonZeroDivisors A) f₂ := isLocalizedModule_map_fractionRing k A K
    have hcomm : (mvPolynomialFractionMap π K).restrictScalars A ∘ₗ f₁ = f₂ ∘ₗ φA := by
      apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext; intro a
      simp [f₁, φA, eA, f₂, KaehlerDifferential.mapBaseChange_tmul]; rfl
    obtain ⟨⟨y, d⟩, hy⟩ := IsLocalizedModule.surj (nonZeroDivisors A) f₁ x
    have hf₂0 : f₂ (φA y) = 0 := by
      rw [show f₂ (φA y) = mvPolynomialFractionMap π K (f₁ y) from by
          simpa using (LinearMap.congr_fun hcomm y).symm,
        ← hy, Submonoid.smul_def, ← algebraMap_smul K, map_smul, hx, smul_zero]
    obtain ⟨d', hd'⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors A) f₂).mp
      (hf₂0.trans (map_zero f₂).symm)
    have hkerA : eA.symm (d'.1 • y) ∈
        LinearMap.ker (KaehlerDifferential.mapBaseChange k (MvPolynomial σ k) A) := by
      rw [LinearMap.mem_ker]; change φA (d'.1 • y) = 0; rw [map_smul]
      simpa [Submonoid.smul_def] using hd'
    obtain ⟨z, hz⟩ := (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
      k (MvPolynomial σ k) A hπ _).mp hkerA
    obtain ⟨F, rfl⟩ := Ideal.toCotangent_surjective _ z
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at hz
    have hgrad_eq : MvPolynomial.finsuppFractionGradient π K F.1 =
        (algebraMap A K (d'.1 * d.1)) • x := by
      have hf₁ := congrArg (fun u ↦ f₁ (eA u)) hz
      rw [eA.apply_symm_apply, show f₁ (eA (1 ⊗ₜ[MvPolynomial σ k] KaehlerDifferential.D k _ F.1)) =
          MvPolynomial.finsuppFractionGradient π K F.1 by
        ext s; simp [f₁, eA, Algebra.smul_def]; rfl, map_smul, ← Submonoid.smul_def d', ← hy,
        Submonoid.smul_def, Submonoid.smul_def, ← algebraMap_smul K d'.1, ← algebraMap_smul K d.1,
        smul_smul, ← map_mul] at hf₁
      exact hf₁
    have hne : algebraMap A K (d'.1 * d.1) ≠ 0 := fun h0 ↦ nonZeroDivisors.coe_ne_zero (d' * d)
      ((IsFractionRing.to_map_eq_zero_iff (R := A) (K := K)).mp h0)
    rw [show x = (algebraMap A K (d'.1 * d.1))⁻¹ • MvPolynomial.finsuppFractionGradient π K F.1
      by rw [hgrad_eq, smul_smul, inv_mul_cancel₀ hne, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl⟩)
  · rintro _ ⟨F, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mvPolynomialFractionMap_finsuppFractionGradient,
      show π F.1 = 0 from F.2, map_zero, map_zero]

include hπ in
/-- Localized ideal criterion for the conormal kernel: if `S` is disjoint from `RingHom.ker π` and
the localization of `RingHom.ker π` at `S` lies in that of `Ideal.span (range F)` with
`range F ⊆ RingHom.ker π`, then `LinearMap.ker (mvPolynomialFractionMap π K)` is spanned over `K`
by the gradients `finsuppFractionGradient π K (F j)`. -/
theorem ker_mvPolynomialFractionMap_of_localization
    {τ : Type*} (S : Submonoid (MvPolynomial σ k)) (hS : ∀ s ∈ S, π s ≠ 0)
    (F : τ → MvPolynomial σ k) (hF : ∀ j, F j ∈ RingHom.ker π.toRingHom)
    (hgen : (RingHom.ker π.toRingHom).map (algebraMap (MvPolynomial σ k) (Localization S)) ≤
      (Ideal.span (Set.range F)).map (algebraMap (MvPolynomial σ k) (Localization S))) :
    LinearMap.ker (mvPolynomialFractionMap π K) =
      Submodule.span K (Set.range fun j ↦ MvPolynomial.finsuppFractionGradient π K (F j)) := by
  rw [ker_mvPolynomialFractionMap π hπ K]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨G, rfl⟩
    obtain ⟨s, hsS, hsG⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S (Localization S)
      (Ideal.span (Set.range F)) G.1).mp (hgen (Ideal.mem_map_of_mem _ G.2))
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hsG
    have hRHS : MvPolynomial.finsuppFractionGradient π K (Finsupp.linearCombination _ F c) ∈
        Submodule.span K (Set.range fun j ↦ MvPolynomial.finsuppFractionGradient π K (F j)) := by
      clear hc; induction c using Finsupp.induction_linear with
      | zero => rw [map_zero, show MvPolynomial.finsuppFractionGradient π K 0 = 0 by ext; simp]
                exact zero_mem _
      | add c₁ c₂ hc₁ hc₂ =>
        rw [map_add, MvPolynomial.finsuppFractionGradient_add]; exact Submodule.add_mem _ hc₁ hc₂
      | single j r =>
        rw [Finsupp.linearCombination_single, smul_eq_mul, MvPolynomial.finsuppFractionGradient_mul,
          show π (F j) = 0 from hF j, map_zero, zero_smul, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [Finsupp.linearCombination_apply, hc, MvPolynomial.finsuppFractionGradient_mul,
      show π G.1 = 0 from G.2, map_zero, zero_smul, add_zero] at hRHS
    have hs_ne : algebraMap A K (π s) ≠ 0 := fun h0 ↦
      hS s hsS ((IsFractionRing.to_map_eq_zero_iff (R := A) (K := K)).mp h0)
    have hres := Submodule.smul_mem _ (algebraMap A K (π s))⁻¹ hRHS
    rwa [smul_smul, inv_mul_cancel₀ hs_ne, one_smul] at hres
  · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨⟨F j, hF j⟩, rfl⟩

end ConormalExactness

end KaehlerDifferential

end ConormalKernel

/-! ### Jacobian Matrix Rank Criterion for Rational Functions -/

section JacobianCriterion

namespace MvPolynomial

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
  {σ : Type*} (π : MvPolynomial σ k →ₐ[k] A) (K : Type*) [Field K] [Algebra A K]

/-- The quotient gradient `(π(h)^2)⁻¹ • (π(h) • ∇g - π(g) • ∇h)` of `g / h` in `σ → K`. -/
noncomputable def quotientFractionGradient (g h : MvPolynomial σ k) : σ → K :=
  (algebraMap A K (π h) ^ 2)⁻¹ •
    (algebraMap A K (π h) • fractionGradient π K g -
      algebraMap A K (π g) • fractionGradient π K h)

/-- Defining formula for `MvPolynomial.quotientFractionGradient`. -/
theorem quotientFractionGradient_def (g h : MvPolynomial σ k) :
    quotientFractionGradient π K g h =
      (algebraMap A K (π h) ^ 2)⁻¹ •
        (algebraMap A K (π h) • fractionGradient π K g -
          algebraMap A K (π g) • fractionGradient π K h) := by rfl

/-- Coordinate evaluation of `MvPolynomial.quotientFractionGradient`. -/
@[simp, grind =]
theorem quotientFractionGradient_apply (g h : MvPolynomial σ k) (s : σ) :
    quotientFractionGradient π K g h s =
      (algebraMap A K (π h) ^ 2)⁻¹ *
        (algebraMap A K (π h) * fractionGradient π K g s -
          algebraMap A K (π g) * fractionGradient π K h s) := by rfl

end MvPolynomial

/-- `KaehlerDifferential.mvPolynomialPiFractionMap` maps `quotientFractionGradient π K g h` to
`KaehlerDifferential.D k K (algebraMap A K (π g) / algebraMap A K (π h))`. -/
theorem KaehlerDifferential.mvPolynomialPiFractionMap_quotientFractionGradient
    {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {σ : Type*} [Fintype σ] (π : MvPolynomial σ k →ₐ[k] A)
    (K : Type*) [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
    (g h : MvPolynomial σ k) (hh : algebraMap A K (π h) ≠ 0) :
    mvPolynomialPiFractionMap π K (MvPolynomial.quotientFractionGradient π K g h) =
      KaehlerDifferential.D k K (algebraMap A K (π g) / algebraMap A K (π h)) := by
  set a : K := algebraMap A K (π g); set b : K := algebraMap A K (π h)
  have hmul : b • KaehlerDifferential.D k K (a / b) =
      KaehlerDifferential.D k K a - (a / b) • KaehlerDifferential.D k K b :=
    eq_sub_of_add_eq' <| by
      simpa [Derivation.leibniz] using congrArg (KaehlerDifferential.D k K) (div_mul_cancel₀ a hh)
  have hD : KaehlerDifferential.D k K (a / b) =
      (b ^ 2)⁻¹ • (b • KaehlerDifferential.D k K a - a • KaehlerDifferential.D k K b) := by
    rw [show (b ^ 2)⁻¹ • (b • KaehlerDifferential.D k K a - a • KaehlerDifferential.D k K b) =
        b⁻¹ • (KaehlerDifferential.D k K a - (a / b) • KaehlerDifferential.D k K b) by
      rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
      congr 1 <;> [congr 1; congr 1] <;> field_simp, ← hmul, smul_smul, inv_mul_cancel₀ hh,
      one_smul]
  rw [MvPolynomial.quotientFractionGradient_def, map_smul, map_sub, map_smul, map_smul,
    mvPolynomialPiFractionMap_fractionGradient, mvPolynomialPiFractionMap_fractionGradient, ← hD]

/-- **Jacobian matrix rank criterion**: over a transcendentally separable field extension `K / k`
with `K = Frac(A)`, `A = k[σ] / ker π`, and `S⁻¹ (ker π) ⊆ S⁻¹ (span (range F))` for `S` disjoint
from `ker π`, if the Jacobian matrix of `quotientFractionGradient` of `g_i / h_i` and
`fractionGradient` of `t` spanning relations `F (ι₀ r)` has rank `ℓ + t`, then `g_i / h_i` are
algebraically independent over `k`. -/
theorem Algebra.algebraicIndependent_of_rank_jacobian
    {k A K : Type*} [Field k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
    [Algebra.IsTranscendentalSeparable k K]
    {σ τ : Type*} [Fintype σ]
    (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
    (S : Submonoid (MvPolynomial σ k)) (hS : ∀ s ∈ S, π s ≠ 0)
    (F : τ → MvPolynomial σ k) (hF : ∀ j, F j ∈ RingHom.ker π.toRingHom)
    (hgen : (RingHom.ker π.toRingHom).map (algebraMap (MvPolynomial σ k) (Localization S)) ≤
      (Ideal.span (Set.range F)).map (algebraMap (MvPolynomial σ k) (Localization S)))
    {ℓ t : ℕ} (ι₀ : Fin t → τ)
    (hspan : Submodule.span K (Set.range fun j ↦ MvPolynomial.fractionGradient π K (F j)) ≤
      Submodule.span K (Set.range fun r ↦ MvPolynomial.fractionGradient π K (F (ι₀ r))))
    (g h : Fin ℓ → MvPolynomial σ k) (hh : ∀ i, algebraMap A K (π (h i)) ≠ 0)
    (hrank :
      (Matrix.of (Sum.elim (fun i ↦ MvPolynomial.quotientFractionGradient π K (g i) (h i))
        (fun r ↦ MvPolynomial.fractionGradient π K (F (ι₀ r))) :
        Matrix (Fin ℓ ⊕ Fin t) σ K)).rank = ℓ + t) :
    AlgebraicIndependent k
      (fun i : Fin ℓ ↦ algebraMap A K (π (g i)) / algebraMap A K (π (h i))) := by
  classical
  let J : Matrix (Fin ℓ ⊕ Fin t) σ K := Matrix.of (Sum.elim
    (fun i ↦ MvPolynomial.quotientFractionGradient π K (g i) (h i))
    (fun r ↦ MvPolynomial.fractionGradient π K (F (ι₀ r))))
  have hcard :
      Fintype.card (Fin ℓ ⊕ Fin t) = Module.finrank K (Submodule.span K (Set.range J.row)) := by
    rw [← Matrix.rank_eq_finrank_span_row]; simpa [Fintype.card_sum] using hrank.symm
  have hlin_J : LinearIndependent K J.row := linearIndependent_iff_card_eq_finrank_span.mpr hcard
  refine Algebra.algebraicIndependent_of_linearIndependent_kaehlerDifferential ?_
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hpi : KaehlerDifferential.mvPolynomialPiFractionMap π K
      (∑ i : Fin ℓ, c i • J.row (Sum.inl i)) = 0 := by
    rw [map_sum]; simpa [J, map_smul,
      KaehlerDifferential.mvPolynomialPiFractionMap_quotientFractionGradient π K
        (g _) (h _) (hh _)] using hc
  have hker_pi : (∑ i : Fin ℓ, c i • J.row (Sum.inl i)) ∈
      Submodule.span K (Set.range fun j ↦ MvPolynomial.fractionGradient π K (F j)) := by
    let e := Finsupp.linearEquivFunOnFinite K K σ
    have hker_finsupp : e.symm (∑ i : Fin ℓ, c i • J.row (Sum.inl i)) ∈
        LinearMap.ker (KaehlerDifferential.mvPolynomialFractionMap π K) := hpi
    rw [KaehlerDifferential.ker_mvPolynomialFractionMap_of_localization π hπ K S hS F hF hgen]
      at hker_finsupp
    have hmem := Submodule.mem_map_of_mem (f := e.toLinearMap) hker_finsupp
    rw [Submodule.map_span, show (e.toLinearMap '' Set.range fun j ↦
        MvPolynomial.finsuppFractionGradient π K (F j)) =
        Set.range fun j ↦ MvPolynomial.fractionGradient π K (F j) by
      ext v; simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe, exists_exists_eq_and]
      exact exists_congr fun j ↦ by simp [e, funext_iff]] at hmem
    simpa [e] using hmem
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan hker_pi)
  have hsum0 : ∑ x : Fin ℓ ⊕ Fin t, Sum.elim c (-d) x • J.row x = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    change (∑ x, c x • J.row (Sum.inl x)) +
      -∑ x, d x • MvPolynomial.fractionGradient π K (F (ι₀ x)) = 0
    rw [hd, add_neg_cancel]
  intro i; exact Fintype.linearIndependent_iff.mp hlin_J (Sum.elim c (-d)) hsum0 (Sum.inl i)

end JacobianCriterion

/-! ### Finite-Group Invariant Fraction Field and Reynolds Operator -/

section InvariantFractions

namespace MulSemiringAction

/-- Any `G`-invariant element of a fraction field `K` of an integral domain `A` under a compatible
action of a finite group `G` can be written as `algebraMap A K a / algebraMap A K b` with
`G`-invariant `a, b ∈ A` and `b ≠ 0`. -/
theorem exists_fixedPoints_div_of_isFractionRing
    {G A K : Type*} [Finite G] [Group G] [CommRing A] [IsDomain A] [MulSemiringAction G A]
    [Field K] [Algebra A K] [IsFractionRing A K] [MulSemiringAction G K]
    [SMulDistribClass G A K] {x : K} (hx : ∀ g : G, g • x = x) :
    ∃ a b : A, b ≠ 0 ∧ (∀ g : G, g • a = a) ∧ (∀ g : G, g • b = b) ∧
      x = algebraMap A K a / algebraMap A K b := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨p, q, hq_nzd, rfl⟩ := IsFractionRing.div_surjective A x
  let c : A := ∏ g ∈ Finset.univ.erase (1 : G), g • q; let b : A := ∏ g : G, g • q
  have hgs : ∀ g : G, g • q ≠ 0 := fun g h0 ↦ nonZeroDivisors.ne_zero hq_nzd
    (by simpa [← mul_smul] using congrArg (g⁻¹ • ·) h0)
  have hb0 : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hgs g
  have hqb : q * c = b := by
    simpa [c, b, one_smul] using
      Finset.mul_prod_erase Finset.univ (fun g ↦ g • q) (Finset.mem_univ (1 : G))
  let a : A := p * c
  have hb_inv : ∀ g : G, g • b = b := fun g ↦ Finset.smul_prod_perm q g
  have hx_eq : algebraMap A K p / algebraMap A K q = algebraMap A K a / algebraMap A K b := by
    have hcq : algebraMap A K c ≠ 0 := mt (IsFractionRing.to_map_eq_zero_iff (R := A) (K := K)).mp
      (Finset.prod_ne_zero_iff.mpr fun g _ ↦ hgs g)
    rw [show algebraMap A K b = algebraMap A K q * algebraMap A K c by rw [← hqb, map_mul],
      show a = p * c from rfl, map_mul, mul_div_mul_right _ _ hcq]
  have ha_K : algebraMap A K a = (algebraMap A K p / algebraMap A K q) * algebraMap A K b := by
    rw [hx_eq, div_mul_cancel₀ _ (mt (IsFractionRing.to_map_eq_zero_iff (R := A) (K := K)).mp hb0)]
  refine ⟨a, b, hb0, fun g ↦ IsFractionRing.injective A K ?_, hb_inv, hx_eq⟩
  rw [algebraMap.smul', ha_K, smul_mul', hx g, ← algebraMap.smul', hb_inv g]

/-- Any `G`-invariant element of `FractionRing A` for an integral domain `A` acted on by a finite
group `G` is a quotient of two `G`-invariant elements of `A`. -/
theorem exists_fixedPoints_div_of_mem_fixedPoints
    {G A : Type*} [Finite G] [Group G] [CommRing A] [IsDomain A] [MulSemiringAction G A]
    (x : FractionRing A) :
    let _ := IsFractionRing.mulSemiringAction G A (FractionRing A)
    (∀ g : G, g • x = x) →
      ∃ a b : A, b ≠ 0 ∧ (∀ g : G, g • a = a) ∧ (∀ g : G, g • b = b) ∧
        x = algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b := by
  let _ := IsFractionRing.mulSemiringAction G A (FractionRing A)
  have _ : SMulDistribClass G A (FractionRing A) := IsFractionRing.smulDistribClass G A _
  exact fun hx ↦ exists_fixedPoints_div_of_isFractionRing hx

/-- The Reynolds operator `(Fintype.card G : K)⁻¹ * ∑ g : G, g • f` on a field `K`. -/
noncomputable def reynoldsOperator (G K : Type*) [Group G] [Fintype G] [Field K]
    [MulSemiringAction G K] (f : K) : K := (Fintype.card G : K)⁻¹ * ∑ g : G, g • f

/-- Defining formula for `MulSemiringAction.reynoldsOperator`. -/
theorem reynoldsOperator_def (G K : Type*) [Group G] [Fintype G] [Field K]
    [MulSemiringAction G K] (f : K) :
    reynoldsOperator G K f = (Fintype.card G : K)⁻¹ * ∑ g : G, g • f := by rfl

/-- The Reynolds operator produces `G`-invariant elements. -/
@[simp]
theorem reynoldsOperator_smul {G K : Type*} [Group G] [Fintype G] [Field K]
    [MulSemiringAction G K] (g : G) (f : K) :
    g • reynoldsOperator G K f = reynoldsOperator G K f := by
  change (MulSemiringAction.toRingHom G K g) (reynoldsOperator G K f) = reynoldsOperator G K f
  simp only [reynoldsOperator, map_mul, map_inv₀, map_natCast, map_sum]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ by
    change g • (h • f) = (g * h) • f; rw [mul_smul]

/-- The Reynolds operator acts as the identity on `G`-invariant elements when `|G| ≠ 0` in `K`. -/
theorem reynoldsOperator_of_invariant {G K : Type*} [Group G] [Fintype G] [Field K]
    [MulSemiringAction G K] (hcard : (Fintype.card G : K) ≠ 0) {f : K}
    (hf : ∀ g : G, g • f = f) : reynoldsOperator G K f = f := by
  simp only [reynoldsOperator, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hcard f

/-- Additivity of the Reynolds operator. -/
@[simp]
theorem reynoldsOperator_add {G K : Type*} [Group G] [Fintype G] [Field K]
    [MulSemiringAction G K] (f₁ f₂ : K) :
    reynoldsOperator G K (f₁ + f₂) = reynoldsOperator G K f₁ + reynoldsOperator G K f₂ := by
  simp [reynoldsOperator, smul_add, Finset.sum_add_distrib, mul_add]

/-- The Reynolds operator commutes with multiplication by any `G`-invariant element of `K`. -/
theorem reynoldsOperator_smul_invariant {G K : Type*} [Group G] [Fintype G] [Field K]
    [MulSemiringAction G K] {a : K} (ha : ∀ g : G, g • a = a) (f : K) :
    reynoldsOperator G K (a * f) = a * reynoldsOperator G K f := by
  simp only [reynoldsOperator, smul_mul', ha, ← Finset.mul_sum]; ring

end MulSemiringAction

end InvariantFractions

/-! ### Concrete Positive and Characteristic-$2$ Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `x / y` and `x + y` in `FractionRing (MvPolynomial (Fin 2) ℚ)` are
algebraically independent over `ℚ`, proved via `Algebra.algebraicIndependent_of_rank_jacobian`. -/
theorem Algebra.algebraicIndependent_fractionRing_mvPolynomial_div_add :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let x : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (.X 1)
    AlgebraicIndependent ℚ (fun i : Fin 2 ↦ match i with | 0 => x / y | 1 => x + y) := by
  intro K x y
  have hst : IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) K :=
    @IsScalarTower.of_algebraMap_eq ℚ (MvPolynomial (Fin 2) ℚ) K _ _ _ _
      OreLocalization.instAlgebra OreLocalization.instAlgebra fun _ ↦ rfl
  let π := AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)
  let g : Fin 2 → MvPolynomial (Fin 2) ℚ := fun | 0 => .X 0 | 1 => .X 0 + .X 1
  let h : Fin 2 → MvPolynomial (Fin 2) ℚ := fun | 0 => .X 1 | 1 => 1
  have hh : ∀ i : Fin 2, algebraMap (MvPolynomial (Fin 2) ℚ) K (π (h i)) ≠ 0 := fun i ↦ by
    fin_cases i
    · exact fun h0 ↦ MvPolynomial.X_ne_zero 1
        ((IsFractionRing.to_map_eq_zero_iff (R := MvPolynomial (Fin 2) ℚ) (K := K)).mp h0)
    · simp [h, π]
  let J : Matrix (Fin 2 ⊕ Fin 0) (Fin 2) K := Matrix.of (Sum.elim
    (fun i ↦ MvPolynomial.quotientFractionGradient π K (g i) (h i))
    (fun r : Fin 0 ↦ MvPolynomial.fractionGradient π K (Empty.elim (Fin.elim0 r))))
  have hlin_J : LinearIndependent K J.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_zero, add_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, J, Matrix.row_apply,
      Matrix.of_apply, Sum.elim_inl, MvPolynomial.quotientFractionGradient_apply,
      MvPolynomial.fractionGradient_apply, g, h, π, AlgHom.id_apply, map_add, map_one,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, MvPolynomial.pderiv_one,
      one_pow, inv_one, mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add] at h0 h1
    have hxy0 : x + y ≠ 0 := fun hsum ↦ by
      have hsumA : MvPolynomial.X (0 : Fin 2) (R := ℚ) + MvPolynomial.X 1 = 0 :=
        (IsFractionRing.to_map_eq_zero_iff (R := MvPolynomial (Fin 2) ℚ) (K := K)).mp
          (by simpa [x, y, map_add] using hsum)
      have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℚ))) hsumA
      simp at hev
    have hy0 : y ≠ 0 := hh 0
    have hdiff : c (Sum.inl 0) * ((x + y) / y ^ 2) = 0 := by
      have hsub := congrArg₂ (· - ·) h0 h1; rw [sub_self] at hsub
      rw [← hsub]; field_simp; ring
    have hc0 : c (Sum.inl 0) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right (div_ne_zero hxy0 (pow_ne_zero 2 hy0))
    have hc1 : c (Sum.inl 1) = 0 := by simpa [hc0] using h0
    rintro (i | r)
    · fin_cases i <;> assumption
    · exact Fin.elim0 r
  have hrank : J.rank = 2 + 0 := by simpa [Fintype.card_sum] using hlin_J.rank_matrix
  have hgen : (RingHom.ker π.toRingHom).map
      (algebraMap (MvPolynomial (Fin 2) ℚ)
        (Localization (⊥ : Submonoid (MvPolynomial (Fin 2) ℚ)))) ≤
      (Ideal.span (Set.range (Empty.elim : Empty → MvPolynomial (Fin 2) ℚ))).map
      (algebraMap (MvPolynomial (Fin 2) ℚ)
        (Localization (⊥ : Submonoid (MvPolynomial (Fin 2) ℚ)))) :=
    Ideal.map_le_iff_le_comap.mpr fun z hz ↦ by rw [show z = 0 from hz]; exact Ideal.zero_mem _
  have hind := @Algebra.algebraicIndependent_of_rank_jacobian
    ℚ (MvPolynomial (Fin 2) ℚ) K _ _ _ _ _ OreLocalization.instAlgebra _ hst _ _
    (Fin 2) Empty _ π Function.surjective_id
    (⊥ : Submonoid (MvPolynomial (Fin 2) ℚ)) (fun s hs ↦ by simp [Submonoid.mem_bot.mp hs])
    Empty.elim (fun e ↦ Empty.elim e) hgen 2 0 Fin.elim0 (by simp) g h hh hrank
  have hfun : (fun i : Fin 2 ↦ algebraMap (MvPolynomial (Fin 2) ℚ) K (π (g i)) /
      algebraMap (MvPolynomial (Fin 2) ℚ) K (π (h i))) =
      (fun | 0 => x / y | 1 => x + y) := by
    ext i; fin_cases i
    · rfl
    · dsimp [g, h, π, x, y]; rw [map_add, map_one, div_one]
  rw [algebraicIndependent_iff]; intro p hp
  refine (@algebraicIndependent_iff (Fin 2) ℚ K _ _ _ OreLocalization.instAlgebra).mp hind p ?_
  change MvPolynomial.eval₂ (@algebraMap ℚ K _ _ OreLocalization.instAlgebra) _ p = 0
  change MvPolynomial.eval₂ (algebraMap ℚ K) _ p = 0 at hp
  rwa [Subsingleton.elim (@algebraMap ℚ K _ _ OreLocalization.instAlgebra) (algebraMap ℚ K),
    hfun]

/-- Characteristic-$2$ sharpness witness (part 1): over `k = RatFunc (ZMod 2)`, in
`K = AdjoinPthRoots k`, `α = AdjoinPthRoots.root k RatFunc.X` satisfies
`KaehlerDifferential.D k K α ≠ 0` and
`LinearIndependent K (fun _ : Unit ↦ KaehlerDifferential.D k K α)`. -/
theorem KaehlerDifferential.D_adjoinPthRoots_ratFunc_zmod_two_ne_zero :
    let k := RatFunc (ZMod 2)
    let K := AdjoinPthRoots k
    let α : K := AdjoinPthRoots.root k RatFunc.X
    KaehlerDifferential.D k K α ≠ 0 ∧
      LinearIndependent K (fun _ : Unit ↦ KaehlerDifferential.D k K α) := by
  intro k K α
  have : CharP k 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) k) 2 (by decide)
  have : ExpChar k 2 := .prime Nat.prime_two
  have hloc : IsLocalizedModule (nonZeroDivisors (Polynomial (ZMod 2)))
      (KaehlerDifferential.map (ZMod 2) (ZMod 2) (Polynomial (ZMod 2)) k) :=
    KaehlerDifferential.isLocalizedModule_map_fractionRing (ZMod 2) (Polynomial (ZMod 2)) k
  let e₁ := ((isLocalizedModule_iff_isBaseChange
    (nonZeroDivisors (Polynomial (ZMod 2))) k _).mp hloc).equiv
  let e₂ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl k k)
    (KaehlerDifferential.polynomialEquiv (ZMod 2))
  let φ : Ω[k⁄ZMod 2] →ₗ[k] k :=
    ((TensorProduct.AlgebraTensorModule.rid (Polynomial (ZMod 2)) k k).toLinearMap.comp
      e₂.toLinearMap).comp e₁.symm.toLinearMap
  let dk : Derivation (ZMod 2) k k := φ.compDer (KaehlerDifferential.D (ZMod 2) k)
  have hdkX : dk RatFunc.X = 1 := by
    change φ (KaehlerDifferential.D (ZMod 2) k RatFunc.X) = 1
    rw [RatFunc.algebraMap_X.symm, ← KaehlerDifferential.map_D (ZMod 2) (ZMod 2) _ k]
    simp only [φ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, e₁,
      IsBaseChange.equiv_symm_apply, e₂, TensorProduct.AlgebraTensorModule.congr_tmul,
      LinearEquiv.refl_apply, KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X,
      TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]
  let d₀ : Derivation k K K :=
    { toFun := fun z ↦ AdjoinPthRoots.root k (dk ((AdjoinPthRoots.root k).symm z))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c z ↦ by
        have hc : (AdjoinPthRoots.root k).symm (algebraMap k K c) = c ^ 2 := by
          apply (AdjoinPthRoots.root k).injective
          rw [RingEquiv.apply_symm_apply, map_pow, AdjoinPthRoots.root_pow 2]
        have hdkc2 : dk (c ^ 2) = 0 := by
          rw [sq, dk.leibniz, smul_eq_mul, ← two_mul, CharP.ofNat_eq_zero k 2, zero_mul]
        change AdjoinPthRoots.root k (dk ((AdjoinPthRoots.root k).symm (c • z))) =
          c • AdjoinPthRoots.root k (dk ((AdjoinPthRoots.root k).symm z))
        rw [Algebra.smul_def, map_mul, hc, dk.leibniz, hdkc2, smul_zero, add_zero, smul_eq_mul,
          map_mul, ← hc, RingEquiv.apply_symm_apply, ← Algebra.smul_def]
      map_one_eq_zero' := by simp
      leibniz' := fun _ _ ↦ by simp [smul_eq_mul] }
  have hd₀_alpha : d₀ α = 1 := by
    change AdjoinPthRoots.root k
      (dk ((AdjoinPthRoots.root k).symm (AdjoinPthRoots.root k RatFunc.X))) = 1
    rw [RingEquiv.symm_apply_apply, hdkX, map_one]
  have hD_ne : KaehlerDifferential.D k K α ≠ 0 := fun h0 ↦ by
    have h1 := congrArg d₀.liftKaehlerDifferential h0
    rw [Derivation.liftKaehlerDifferential_comp_D, hd₀_alpha, map_zero] at h1; exact one_ne_zero h1
  exact ⟨hD_ne, linearIndependent_unique_iff.mpr hD_ne⟩

/-- Characteristic-$2$ sharpness witness (part 2): over `k = RatFunc (ZMod 2)`,
`α = AdjoinPthRoots.root k RatFunc.X` in `K = AdjoinPthRoots k` satisfies `α ^ 2 = algebraMap k K
RatFunc.X`, so `fun _ : Unit ↦ α` is not algebraically independent over `k`. -/
theorem Algebra.not_algebraicIndependent_adjoinPthRoots_ratFunc_zmod_two :
    let k := RatFunc (ZMod 2)
    let K := AdjoinPthRoots k
    let α : K := AdjoinPthRoots.root k RatFunc.X
    ¬ AlgebraicIndependent k (fun _ : Unit ↦ α) := by
  intro k K α
  have : CharP k 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) k) 2 (by decide)
  have : ExpChar k 2 := .prime Nat.prime_two
  rw [algebraicIndependent_unique_type_iff]; intro htr; apply htr
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : k), fun h0 ↦ ?_, ?_⟩
  · have h2 := congrArg (fun p : Polynomial k ↦ p.coeff 2) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_C,
      OfNat.ofNat_ne_zero, sub_zero, Polynomial.coeff_zero] at h2
    exact one_ne_zero h2
  · simp only [Polynomial.aeval_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, α,
      AdjoinPthRoots.root_pow 2]
    exact sub_self _

end Witnesses

end
