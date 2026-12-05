module

public import PaperLib.RepresentationTheory.SmoothAdmissible.FrobeniusExt.Projectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.RepresentationTheory.Coinvariants

import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# Higher-Degree Closed-Subgroup Frobenius Reciprocity and Coinvariants

This module packages compact smooth induction as an exact `A`-linear coproduct-preserving functor
`Rep.Smooth.compactSmoothIndFunctor K` that preserves projective objects for closed subgroups
`K ≤ H`, proves higher-degree closed-subgroup Frobenius reciprocity for `CategoryTheory.Abelian.Ext`
in all degrees `k : ℕ` (both in general with the modular character `δ_H` and in the algebraically
unimodular case `δ_H = 1`, natural in `τ` and `W` and compatible with degree-`0` `Abelian.Ext.mk₀`),
derives the Yoneda coinvariant isomorphism `(c-Ind_K^H τ)_H ≃ₗ[A] (τ ⊗ δ_K⁻¹)_K`, and provides a
domain-authentic `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` over `ℚ`.

## Main declarations

* Functoriality, exactness, and projectives: `Rep.Smooth.compactSmoothIndObj`,
  `Rep.Smooth.compactSmoothIndFunctor`, `Rep.Smooth.compactSmoothIndFunctor_map_shortExact`,
  `Rep.Smooth.preservesFiniteLimits_compactSmoothIndFunctor`,
  `Rep.Smooth.preservesFiniteColimits_compactSmoothIndFunctor`,
  `Rep.Smooth.compactSmoothIndFunctorDirectSumIso`,
  `Rep.Smooth.compactSmoothIndFunctorBotTrivialIso`,
  `Rep.Smooth.compactSmoothIndFunctorRightRegularCcIso`,
  `Rep.Smooth.preservesProjectiveObjects_compactSmoothIndFunctor`.
* Higher-degree Frobenius reciprocity: `Rep.Smooth.trivialCharTwistObj`,
  `Rep.Smooth.trivialCharTwistMap`, `Rep.Smooth.algModCharTwistObj`,
  `Rep.Smooth.algModCharTwistClosedObj`, `Rep.Smooth.algQuotIntegralHom`,
  `Rep.Smooth.compactSmoothIndClosedFrobeniusExtEquivMod`,
  `Rep.Smooth.compactSmoothIndClosedFrobeniusExtEquiv` (with `_mk₀`, `_precomp`, `_postcomp`).
* Coinvariants and witness: `Representation.coinvariantsLiftEquiv`,
  `Representation.charTwistIntertwiningEquiv`,
  `Representation.compactSmoothIndCoinvariantsEquivMod`,
  `Representation.compactSmoothIndCoinvariantsEquiv`, `permFin3_frobeniusExt_witness_rat`.
-/

public section
open CategoryTheory Limits
open scoped DirectSum Pointwise Topology
universe u₀ u v w
namespace Rep.Smooth

/-! ### 1. Compact induction functor `c-Ind_K^H`, exactness, coproducts, and projectivity -/
section CompactSmoothIndFunctor
variable {R : Type u₀} {A : Type u} {H : Type v}
  [CommRing R] [CommRing A] [Algebra R A] [Group H] [TopologicalSpace H]
/-- Object-level compact smooth induction `τ ↦ c-Ind_K^H τ` in `Rep.Smooth.{u, v, max u v w}`. -/
@[expose] noncomputable def compactSmoothIndObj [IsTopologicalGroup H] (K : Subgroup H)
    (τ : Rep.Smooth.{u, v, max u v w} A K) : Rep.Smooth.{u, v, max u v w} A H :=
  ⟨Rep.of (Representation.compactSmoothInd K τ.obj.ρ),
    Representation.isSmooth_compactSmoothInd K τ.obj.ρ⟩

/-- Unfolding definition of `compactSmoothIndObj`. -/
theorem compactSmoothIndObj_def [IsTopologicalGroup H] (K : Subgroup H)
    (τ : Rep.Smooth.{u, v, max u v w} A K) :
    (compactSmoothIndObj K τ).obj = Rep.of (Representation.compactSmoothInd K τ.obj.ρ) := rfl

/-- The compact smooth induction functor `c-Ind_K^H : Rep.Smooth A K ⥤ Rep.Smooth A H` on
`Rep.Smooth.{u, v, max u v w}` (avoiding universe bumps since `max v (max u v w) = max u v w`). -/
@[expose] noncomputable def compactSmoothIndFunctor [IsTopologicalGroup H] (K : Subgroup H) :
    Rep.Smooth.{u, v, max u v w} A K ⥤ Rep.Smooth.{u, v, max u v w} A H where
  obj := compactSmoothIndObj K
  map f := ObjectProperty.homMk (Rep.ofHom f.hom.hom.compactSmoothIndMap)
  map_id _ := hom_ext_apply fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
  map_comp _ _ := hom_ext_apply fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)

/-- Pointwise evaluation of `(compactSmoothIndFunctor K).map f` at `F` and `h : H`. -/
@[simp, grind =] theorem coe_compactSmoothIndFunctor_map_apply [IsTopologicalGroup H]
    (K : Subgroup H) {τ₁ τ₂ : Rep.Smooth.{u, v, max u v w} A K} (f : τ₁ ⟶ τ₂)
    (F : Representation.compactSmoothIndSubmodule K τ₁.obj.ρ) (h : H) :
    (((compactSmoothIndFunctor K).map f).hom.hom F).1 h = f.hom.hom (F.1 h) := rfl

/-- `compactSmoothIndFunctor K` is an additive functor. -/
instance instAdditiveCompactSmoothIndFunctor [IsTopologicalGroup H] (K : Subgroup H) :
    (compactSmoothIndFunctor.{u, v, w} (A := A) K).Additive :=
  ⟨hom_ext_apply fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩

/-- `compactSmoothIndFunctor K` is an `A`-linear functor. -/
instance instLinearCompactSmoothIndFunctor [IsTopologicalGroup H] (K : Subgroup H) :
    (compactSmoothIndFunctor.{u, v, w} (A := A) K).Linear A :=
  ⟨fun _ _ ↦ hom_ext_apply fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩

/-- For locally compact nonarchimedean `H`, `compactSmoothIndFunctor K` preserves short exact
sequences. -/
theorem compactSmoothIndFunctor_map_shortExact [NonarchimedeanGroup H] [LocallyCompactSpace H]
    (K : Subgroup H) {S : ShortComplex (Rep.Smooth.{u, v, max u v w} A K)}
    (hS : S.ShortExact) : (S.map (compactSmoothIndFunctor K)).ShortExact := by
  have hfg : Function.Exact S.f.hom.hom S.g.hom.hom := fun y ↦ ⟨fun hy ↦ by
    let Kobj := ofSubrepresentation S.X₂ S.g.hom.hom.ker
    let ι : Kobj ⟶ S.X₂ := ObjectProperty.homMk (Rep.ofHom S.g.hom.hom.ker.subtype)
    have hι_val : ∀ z : Kobj.obj.V, ι.hom.hom z = z.1 :=
      fun z ↦ congrFun (Subrepresentation.coe_subtype S.g.hom.hom.ker) z
    have hι0 : ι ≫ S.g = 0 := hom_ext_apply fun z ↦ (hι_val z ▸ z.2 : S.g.hom.hom (ι.hom.hom z) = 0)
    let l : Kobj ⟶ S.X₁ := hS.fIsKernel.lift (KernelFork.ofι ι hι0)
    exact ⟨l.hom.hom ⟨y, hy⟩, (congrArg (fun φ : Kobj ⟶ S.X₂ ↦ φ.hom.hom ⟨y, hy⟩)
      (hS.fIsKernel.fac (KernelFork.ofι ι hι0) WalkingParallelPair.zero)).trans (hι_val ⟨y, hy⟩)⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ congrArg (fun φ : S.X₁ ⟶ S.X₃ ↦ φ.hom.hom x) S.zero⟩
  refine ShortExact.reflects_shortExact_of_faithful
    (ObjectProperty.ι (fun M : Rep.{max u v w} A H ↦ M.ρ.IsSmooth)) (ShortComplex.ShortExact.mk'
      ((Rep.exact_iff_function_exact _).mpr
        (Representation.IntertwiningMap.compactSmoothIndMap_exact S.X₁.property hfg))
      ((Rep.mono_iff_injective _).mpr (Representation.IntertwiningMap.compactSmoothIndMap_injective
        ((mono_iff_injective S.f).mp hS.mono_f)))
      ((Rep.epi_iff_surjective _).mpr (Representation.IntertwiningMap.compactSmoothIndMap_surjective
        S.X₂.property ((epi_iff_surjective S.g).mp hS.epi_g))))

/-- `compactSmoothIndFunctor K` preserves finite limits (is left exact). -/
theorem preservesFiniteLimits_compactSmoothIndFunctor [NonarchimedeanGroup H]
    [LocallyCompactSpace H] (K : Subgroup H) :
    PreservesFiniteLimits (compactSmoothIndFunctor.{u, v, w} (A := A) K) :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (compactSmoothIndFunctor K)).mpr
    fun _ hS ↦ ⟨(compactSmoothIndFunctor_map_shortExact K hS).exact,
      (compactSmoothIndFunctor_map_shortExact K hS).mono_f⟩

/-- `compactSmoothIndFunctor K` preserves finite colimits (is right exact). -/
theorem preservesFiniteColimits_compactSmoothIndFunctor [NonarchimedeanGroup H]
    [LocallyCompactSpace H] (K : Subgroup H) :
    PreservesFiniteColimits (compactSmoothIndFunctor.{u, v, w} (A := A) K) :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (compactSmoothIndFunctor K)).mpr
    fun _ hS ↦ ⟨(compactSmoothIndFunctor_map_shortExact K hS).exact,
      (compactSmoothIndFunctor_map_shortExact K hS).epi_g⟩

/-- `compactSmoothIndFunctor K` commutes with arbitrary small direct sums (`directSumCofan`). -/
noncomputable def compactSmoothIndFunctorDirectSumIso [NonarchimedeanGroup H]
    [LocallyCompactSpace H] (K : Subgroup H) {ι : Type (max u v w)} [DecidableEq ι]
    (X : ι → Rep.Smooth.{u, v, max u v w} A K) :
    (directSumCofan fun i ↦ compactSmoothIndObj K (X i)).pt ≅
      compactSmoothIndObj K (directSumCofan X).pt := by
  classical
  let F := compactSmoothIndFunctor.{u, v, w} (A := A) K
  let cDom := directSumCofan X; let cCod := directSumCofan fun i ↦ F.obj (X i)
  let fwd : cCod.pt ⟶ F.obj cDom.pt :=
    Cofan.IsColimit.desc (directSumCofanIsColimit _) fun i ↦ F.map (cDom.inj i)
  let compAt : ∀ i : ι, (⨁ j, (X j).obj.V) →ₗ[A] (X i).obj.V :=
    fun i ↦ DirectSum.component A ι (fun j ↦ (X j).obj.V) i
  let proj : ∀ i : ι, cDom.pt ⟶ X i := fun i ↦ ObjectProperty.homMk <| Rep.ofHom
    ⟨compAt i, fun k ↦ LinearMap.ext fun x ↦ by
      change (DirectSum.lmap (fun j ↦ (X j).obj.ρ k) x) i = (X i).obj.ρ k (x i); simp⟩
  have hcomp_val : ∀ (Φ : (F.obj cDom.pt).obj.V) (h : H) (i : ι),
      (((F.map (proj i)).hom.hom Φ :
        Representation.compactSmoothIndSubmodule K (X i).obj.ρ).1 h) = compAt i (Φ.1 h) :=
    fun _ _ _ ↦ rfl
  have hfin_supp : ∀ Φ : (F.obj cDom.pt).obj.V,
      ∃ S : Finset ι, ∀ i ∉ S, (F.map (proj i)).hom.hom Φ = 0 := fun Φ ↦ by
    obtain ⟨⟨hL, U', hR'⟩, C, hC, hsupp⟩ := Representation.mem_compactSmoothIndSubmodule_iff.mp Φ.2
    obtain ⟨U, _, hUU'⟩ :=
      Representation.exists_compact_openSubgroup_subset (U'.isOpen.mem_nhds U'.one_mem)
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun c : H ↦ (fun u : H ↦ c * u) '' (U : Set H))
      (fun c ↦ isOpenMap_mul_left c (U : Set H) U.isOpen)
      (fun c _ ↦ Set.mem_iUnion.mpr ⟨c, 1, U.one_mem, mul_one c⟩)
    refine ⟨s.biUnion fun b ↦ DFinsupp.support (Φ.1 b), fun i hi ↦ Subtype.ext <| funext fun x ↦ ?_⟩
    change (((F.map (proj i)).hom.hom Φ :
      Representation.compactSmoothIndSubmodule K (X i).obj.ρ).1 x) = 0; rw [hcomp_val]
    by_cases hx : Φ.1 x = 0
    · exact (congrArg (compAt i) hx).trans (map_zero (compAt i))
    · rcases Set.mem_mul.mp (hsupp hx) with ⟨k, hkK, c, hcC, rfl⟩
      rcases Set.mem_iUnion₂.mp (hs hcC) with ⟨b, hbs, u, huU, rfl⟩
      have hval : Φ.1 (k * (b * u)) =
          (Representation.directSum fun j ↦ (X j).obj.ρ) ⟨k, hkK⟩ (Φ.1 b) :=
        (congrArg Φ.1 (by group : k * (b * u) = ((⟨k, hkK⟩ : K) : H) * b * u)).trans
          ((hR' u (hUU' huU) _).trans (hL ⟨k, hkK⟩ b))
      have hbi : compAt i (Φ.1 b) = 0 := by_contra fun hne ↦
        hi (Finset.mem_biUnion.mpr ⟨b, hbs, DFinsupp.mem_support_iff.mpr hne⟩)
      rw [hval]; change (X i).obj.ρ ⟨k, hkK⟩ (compAt i (Φ.1 b)) = 0; rw [hbi, map_zero]
  let bwdFun : (F.obj cDom.pt).obj.V → cCod.pt.obj.V :=
    fun Φ ↦ ∑ i ∈ (hfin_supp Φ).choose, (cCod.inj i).hom.hom ((F.map (proj i)).hom.hom Φ)
  have hbwd_eq : ∀ (Φ : (F.obj cDom.pt).obj.V) (S : Finset ι),
      (∀ i ∉ S, (F.map (proj i)).hom.hom Φ = 0) →
      bwdFun Φ = ∑ i ∈ S, (cCod.inj i).hom.hom ((F.map (proj i)).hom.hom Φ) := fun Φ S hS ↦
    (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
        rw [(hfin_supp Φ).choose_spec i hi, map_zero]).trans
      (Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by rw [hS i hi, map_zero]).symm
  let bwdLin : (F.obj cDom.pt).obj.V →ₗ[A] cCod.pt.obj.V :=
    { toFun := bwdFun
      map_add' := fun Φ Ψ ↦ by
        let S := (hfin_supp Φ).choose ∪ (hfin_supp Ψ).choose
        have hΦ : ∀ i ∉ S, (F.map (proj i)).hom.hom Φ = 0 :=
          fun i hi ↦ (hfin_supp Φ).choose_spec i fun h ↦ hi (Finset.mem_union_left _ h)
        have hΨ : ∀ i ∉ S, (F.map (proj i)).hom.hom Ψ = 0 :=
          fun i hi ↦ (hfin_supp Ψ).choose_spec i fun h ↦ hi (Finset.mem_union_right _ h)
        rw [hbwd_eq (Φ + Ψ) S (fun i hi ↦ by rw [map_add, hΦ i hi, hΨ i hi, add_zero]),
          hbwd_eq Φ S hΦ, hbwd_eq Ψ S hΨ, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun a Φ ↦ by
        have hΦ := (hfin_supp Φ).choose_spec
        rw [hbwd_eq (a • Φ) _ (fun i hi ↦ by rw [map_smul, hΦ i hi, smul_zero]),
          hbwd_eq Φ _ hΦ, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_smul] }
  let bwdMap : Representation.IntertwiningMap (F.obj cDom.pt).obj.ρ cCod.pt.obj.ρ :=
    ⟨bwdLin, fun g ↦ LinearMap.ext fun Φ ↦ by
      have hΦ := (hfin_supp Φ).choose_spec
      change bwdFun ((F.obj cDom.pt).obj.ρ g Φ) = cCod.pt.obj.ρ g (bwdFun Φ)
      rw [hbwd_eq ((F.obj cDom.pt).obj.ρ g Φ) _ (fun i hi ↦ by
          rw [Representation.IntertwiningMap.isIntertwining, hΦ i hi, map_zero]),
        hbwd_eq Φ _ hΦ, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Representation.IntertwiningMap.isIntertwining,
          Representation.IntertwiningMap.isIntertwining]⟩
  refine { hom := fwd, inv := ObjectProperty.homMk (Rep.ofHom bwdMap),
           hom_inv_id := ?_, inv_hom_id := ?_ }
  · refine Cofan.IsColimit.hom_ext (directSumCofanIsColimit _) _ _ fun i ↦ ?_
    rw [Category.comp_id]; refine hom_ext_apply fun φ ↦ ?_
    have hfac : fwd.hom.hom ((cCod.inj i).hom.hom φ) = (F.map (cDom.inj i)).hom.hom φ :=
      congrArg (fun f : F.obj (X i) ⟶ F.obj cDom.pt ↦ f.hom.hom φ)
        (Cofan.IsColimit.fac (directSumCofanIsColimit _) (fun j ↦ F.map (cDom.inj j)) i)
    change bwdFun (fwd.hom.hom ((cCod.inj i).hom.hom φ)) = (cCod.inj i).hom.hom φ; rw [hfac]
    have hvan : ∀ j ∉ ({i} : Finset ι),
        (F.map (proj j)).hom.hom ((F.map (cDom.inj i)).hom.hom φ) = 0 := fun j hj ↦
      Subtype.ext <| funext fun x ↦ by
        have hji : i ≠ j := fun h ↦ hj (Finset.mem_singleton.mpr h.symm)
        change compAt j (DirectSum.lof A ι (fun k ↦ (X k).obj.V) i (φ.1 x)) = 0
        simp [compAt, DirectSum.component.of, hji]
    rw [hbwd_eq _ {i} hvan, Finset.sum_singleton]; congr 1; apply Subtype.ext; funext x
    change compAt i (DirectSum.lof A ι (fun k ↦ (X k).obj.V) i (φ.1 x)) = φ.1 x; simp [compAt]
  · refine hom_ext_apply fun (Φ : (F.obj cDom.pt).obj.V) ↦ ?_
    change fwd.hom.hom (bwdFun Φ) = Φ; dsimp only [bwdFun]; rw [map_sum]
    apply Subtype.ext; funext x; apply DFinsupp.ext; intro j
    have hev : ∀ (S : Finset ι) (f : ι → (F.obj cDom.pt).obj.V),
        compAt j ((∑ i ∈ S, f i).1 x) = ∑ i ∈ S, compAt j ((f i).1 x) := fun S f ↦ by
      induction S using Finset.cons_induction with
      | empty => exact map_zero (compAt j)
      | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; exact map_add (compAt j) _ _
    change compAt j ((∑ i ∈ (hfin_supp Φ).choose,
      fwd.hom.hom ((cCod.inj i).hom.hom ((F.map (proj i)).hom.hom Φ))).1 x) = compAt j (Φ.1 x)
    rw [hev]
    have hterm : ∀ i : ι,
        compAt j ((fwd.hom.hom ((cCod.inj i).hom.hom ((F.map (proj i)).hom.hom Φ))).1 x) =
          if j = i then compAt j (Φ.1 x) else 0 := fun i ↦ by
      have hfac : fwd.hom.hom ((cCod.inj i).hom.hom ((F.map (proj i)).hom.hom Φ)) =
          (F.map (cDom.inj i)).hom.hom ((F.map (proj i)).hom.hom Φ) :=
        congrArg (fun f : F.obj (X i) ⟶ F.obj cDom.pt ↦ f.hom.hom ((F.map (proj i)).hom.hom Φ))
          (Cofan.IsColimit.fac (directSumCofanIsColimit _) (fun k ↦ F.map (cDom.inj k)) i)
      have hval : (fwd.hom.hom ((cCod.inj i).hom.hom ((F.map (proj i)).hom.hom Φ))).1 x =
          DirectSum.lof A ι (fun k ↦ (X k).obj.V) i (compAt i (Φ.1 x)) :=
        congrArg (fun Ψ : (F.obj cDom.pt).obj.V ↦ Ψ.1 x) hfac
      rw [hval]; dsimp only [compAt]; rw [DirectSum.component.of]
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [*, Ne.symm]
    simp_rw [hterm]
    by_cases hj : j ∈ (hfin_supp Φ).choose
    · rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij.symm]) (fun h ↦ (h hj).elim)]; simp
    · rw [show compAt j (Φ.1 x) = 0 by rw [← hcomp_val Φ x j, (hfin_supp Φ).choose_spec j hj]; rfl]
      exact Finset.sum_eq_zero fun i hi ↦ by simp [show j ≠ i from fun h ↦ hj (h ▸ hi)]

/-- Canonical isomorphism `c-Ind_K^H (c-Ind_⊥^K (V_triv)) ≅ c-Ind_⊥^H (V_triv)` in
`Rep.Smooth A H` for closed `K ≤ H` and `A`-module `V`. -/
noncomputable def compactSmoothIndFunctorBotTrivialIso [NonarchimedeanGroup H]
    [LocallyCompactSpace H] {K : Subgroup H} (hK : IsClosed (K : Set H))
    (V : Type (max u w)) [AddCommGroup V] [Module A V] :
    (compactSmoothIndFunctor.{u, v, w} (A := A) K).obj
        (compactSmoothIndBotTrivialObj (A := A) K V) ≅
      compactSmoothIndBotTrivialObj (A := A) H V := by
  let CcK := Representation.compactSmoothIndSubmodule (⊥ : Subgroup K)
    (Representation.trivial A (⊥ : Subgroup K) V)
  let CcH := Representation.compactSmoothIndSubmodule (⊥ : Subgroup H)
    (Representation.trivial A (⊥ : Subgroup H) V)
  let Dom := Representation.compactSmoothIndSubmodule K
    (Representation.compactSmoothInd (⊥ : Subgroup K) (Representation.trivial A (⊥ : Subgroup K) V))
  let fwdFun : Dom → CcH := fun F ↦ ⟨fun h ↦ ((F : H → CcK) h : K → V) 1, by
    obtain ⟨⟨hL, U', hR'⟩, C, hC, hsupp⟩ := Representation.mem_compactSmoothIndSubmodule_iff.mp F.2
    obtain ⟨U, hUc, hUU'⟩ :=
      Representation.exists_compact_openSubgroup_subset (U'.isOpen.mem_nhds U'.one_mem)
    have hR : ∀ u ∈ U, ∀ h : H, (F : H → CcK) (h * u) = (F : H → CcK) h :=
      fun u hu h ↦ hR' u (hUU' hu) h
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun c : H ↦ (fun u : H ↦ c * u) '' (U : Set H))
      (fun c ↦ isOpenMap_mul_left c (U : Set H) U.isOpen)
      (fun c _ ↦ Set.mem_iUnion.mpr ⟨c, 1, U.one_mem, mul_one c⟩)
    let D : H → Set K := fun c ↦
      Classical.choose (Representation.mem_compactSmoothIndSubmodule_iff.mp ((F : H → CcK) c).2).2
    have hDspec := fun c ↦ Classical.choose_spec
      (Representation.mem_compactSmoothIndSubmodule_iff.mp ((F : H → CcK) c).2).2
    refine Representation.mem_compactSmoothIndSubmodule_iff.mpr
      ⟨⟨fun b h ↦ by simp [Subgroup.mem_bot.mp b.2], U, fun u hu h ↦ by simp only [hR u hu h]⟩,
        ⋃ c ∈ s, ((Subtype.val '' D c) * ({c} : Set H)) * (U : Set H), s.isCompact_biUnion fun c _ ↦
          (((hDspec c).1.image continuous_subtype_val).mul (isCompact_singleton (x := c))).mul hUc,
        fun h hh ↦ ?_⟩
    have hh' : ((F : H → CcK) h : K → V) 1 ≠ 0 := hh
    rcases Set.mem_mul.mp (hsupp fun hz ↦ hh' (by rw [hz]; rfl)) with ⟨k, hkK, c, hcC, rfl⟩
    rcases Set.mem_iUnion₂.mp (hs hcC) with ⟨b, hbs, u, huU, rfl⟩
    have hval : ((F : H → CcK) (k * (b * u)) : K → V) 1 = ((F : H → CcK) b : K → V) ⟨k, hkK⟩ := by
      rw [show k * (b * u) = (((⟨k, hkK⟩ : K) : H) * b) * u by group, hR u huU, hL ⟨k, hkK⟩ b]
      change (Representation.compactSmoothInd (⊥ : Subgroup K)
        (Representation.trivial A (⊥ : Subgroup K) V) ⟨k, hkK⟩ ((F : H → CcK) b) : K → V) 1 = _
      rw [Representation.coe_compactSmoothInd_apply, one_mul]
    rcases Set.mem_mul.mp ((hDspec b).2 (hval ▸ hh')) with ⟨z, hz, d, hd, hzd⟩
    rw [Subgroup.mem_bot.mp hz, one_mul] at hzd
    exact Set.mem_mul.mpr ⟨1, Subgroup.mem_bot.mpr rfl, k * (b * u),
      Set.mem_iUnion₂.mpr ⟨b, hbs, Set.mem_mul.mpr ⟨k * b,
        Set.mem_mul.mpr ⟨k, ⟨⟨k, hkK⟩, hzd.symm ▸ hd, rfl⟩, b, rfl, rfl⟩, u, huU,
        mul_assoc k b u⟩⟩, one_mul _⟩⟩
  let bwdInner : CcH → H → CcK := fun φ h ↦ ⟨fun k ↦ (φ : H → V) ((k : H) * h), by
    obtain ⟨⟨_, U, hR⟩, C, hC, hsupp⟩ := Representation.mem_compactSmoothIndSubmodule_iff.mp φ.2
    refine Representation.mem_compactSmoothIndSubmodule_iff.mpr
      ⟨⟨fun b k ↦ by simp [Subgroup.mem_bot.mp b.2],
        (U.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹)).comap
          K.subtype continuous_subtype_val, fun u hu k ↦ ?_⟩,
        Subtype.val ⁻¹' ((fun c ↦ c * h⁻¹) '' C), ?_, fun k hk ↦ ?_⟩
    · change (φ : H → V) (((k : H) * (u : H)) * h) = (φ : H → V) ((k : H) * h)
      rw [show ((k : H) * (u : H)) * h = ((k : H) * h) * (h⁻¹ * (u : H) * h) by group]
      exact hR _ ((OpenSubgroup.mem_comap_conj_inv U h (u : H)).mp hu) _
    · rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' (Subtype.val ⁻¹' ((fun c ↦ c * h⁻¹) '' C) : Set K) =
          (K : Set H) ∩ ((fun c ↦ c * h⁻¹) '' C) := Set.ext fun x ↦
        ⟨fun ⟨⟨_, h1⟩, h2, hx⟩ ↦ hx ▸ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1⟩, h2, rfl⟩⟩
      exact himg ▸ (hC.image (continuous_mul_const h⁻¹)).inter_left hK
    · rcases Set.mem_mul.mp (hsupp hk) with ⟨b, hb, c, hcC, heq⟩
      rw [Subgroup.mem_bot.mp hb, one_mul] at heq
      exact Set.mem_mul.mpr ⟨1, Subgroup.mem_bot.mpr rfl, ⟨c * h⁻¹,
        (show c * h⁻¹ = (k : H) by rw [heq, mul_inv_cancel_right]) ▸ k.2⟩, ⟨c, hcC, rfl⟩,
        Subtype.ext (by simp [heq])⟩⟩
  let bwdFun : CcH → Dom := fun φ ↦ ⟨bwdInner φ, by
    obtain ⟨⟨_, U, hR⟩, C, hC, hsupp⟩ := Representation.mem_compactSmoothIndSubmodule_iff.mp φ.2
    refine Representation.mem_compactSmoothIndSubmodule_iff.mpr
      ⟨⟨fun k₀ h ↦ Subtype.ext (funext fun k ↦ by
          change (φ : H → V) ((k : H) * ((k₀ : H) * h)) = (φ : H → V) (((k : H) * (k₀ : H)) * h)
          rw [mul_assoc]),
        U, fun u hu h ↦ Subtype.ext (funext fun k ↦ by
          change (φ : H → V) ((k : H) * (h * u)) = (φ : H → V) ((k : H) * h)
          rw [← mul_assoc, hR u hu])⟩, C, hC, fun h hh ↦ ?_⟩
    by_contra hnot; apply hh; apply Subtype.ext; funext k
    change (φ : H → V) ((k : H) * h) = 0; by_contra hne
    rcases Set.mem_mul.mp (hsupp hne) with ⟨b, hb, c, hcC, heq⟩
    rw [Subgroup.mem_bot.mp hb, one_mul] at heq
    exact hnot (Set.mem_mul.mpr ⟨(k : H)⁻¹, K.inv_mem k.2, c, hcC, by
      simpa [mul_assoc] using congrArg ((k : H)⁻¹ * ·) heq⟩)⟩
  exact
    { hom := ObjectProperty.homMk <| Rep.ofHom
        { toLinearMap := { toFun := fwdFun, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
      inv := ObjectProperty.homMk <| Rep.ofHom
        { toLinearMap :=
            { toFun := bwdFun
              map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))
              map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)) }
          isIntertwining' := fun g ↦ LinearMap.ext fun φ ↦ Subtype.ext (funext fun h ↦
            Subtype.ext (funext fun k ↦ by
              change (φ : H → V) (((k : H) * h) * g) = (φ : H → V) ((k : H) * (h * g))
              rw [mul_assoc])) }
      hom_inv_id := hom_ext_apply fun (F : Dom) ↦
        Subtype.ext (funext fun h ↦ Subtype.ext (funext fun k ↦ by
          change ((F : H → CcK) ((k : H) * h) : K → V) 1 = ((F : H → CcK) h : K → V) k
          rw [Representation.compactSmoothIndSubmodule_apply_mul_left F k h]
          change (Representation.compactSmoothInd (⊥ : Subgroup K)
            (Representation.trivial A (⊥ : Subgroup K) V) k ((F : H → CcK) h) : K → V) 1 = _
          rw [Representation.coe_compactSmoothInd_apply, one_mul]))
      inv_hom_id := hom_ext_apply fun (φ : CcH) ↦ Subtype.ext (funext fun h ↦ by
        change (φ : H → V) (((1 : K) : H) * h) = (φ : H → V) h; rw [Subgroup.coe_one, one_mul]) }

/-- Specialization of `compactSmoothIndFunctorBotTrivialIso` to `rightRegularCcObj`:
`c-Ind_K^H (C_c^∞(K, A)) ≅ C_c^∞(H, A)` in `Rep.Smooth.{u, v, max u v} A H`. -/
noncomputable def compactSmoothIndFunctorRightRegularCcIso [NonarchimedeanGroup H]
    [LocallyCompactSpace H] {K : Subgroup H} (hK : IsClosed (K : Set H)) :
    (compactSmoothIndFunctor.{u, v, u} (A := A) K).obj (rightRegularCcObj A K) ≅
      rightRegularCcObj A H := compactSmoothIndFunctorBotTrivialIso hK A

/-- On a locally compact, first-countable nonarchimedean group `H` with an open subgroup `U₀` of
`R`-invertible pro-order, `compactSmoothIndFunctor K` preserves projectives for closed `K ≤ H`. -/
theorem preservesProjectiveObjects_compactSmoothIndFunctor [NonarchimedeanGroup H]
    [LocallyCompactSpace H] [FirstCountableTopology H]
    {U₀ : OpenSubgroup H} (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) :
    (compactSmoothIndFunctor.{u, v, w} (A := A) K).PreservesProjectiveObjects := by
  classical
  have : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let F := compactSmoothIndFunctor.{u, v, w} (A := A) K
  let V₀ := ULift.{max u w} A
  let PK : Rep.Smooth.{u, v, max u v w} A K := compactSmoothIndBotTrivialObj (A := A) K V₀
  have : Projective (F.obj PK) := Projective.of_iso
    (compactSmoothIndFunctorBotTrivialIso hK V₀).symm
    (projective_compactSmoothIndBotTrivialObj hU₀ V₀)
  refine ⟨fun {P} _ ↦ ?_⟩
  obtain ⟨π, _⟩ := exists_epi_directSum_compactSmoothIndBotTrivialObj (hU₀.comap_closed hK) P
  let s : P ⟶ (directSumCofan fun _ : P.obj.V ↦ PK).pt := Projective.factorThru (𝟙 P) π
  have hret : Retract (F.obj P) (F.obj (directSumCofan fun _ : P.obj.V ↦ PK).pt) :=
    { i := F.map s, r := F.map π
      retract := by rw [← F.map_comp, Projective.factorThru_comp (𝟙 P) π, F.map_id] }
  have : ∀ _ : P.obj.V, Projective (F.obj PK) := fun _ ↦ inferInstance
  have : Projective (F.obj (directSumCofan fun _ : P.obj.V ↦ PK).pt) :=
    Projective.of_iso (compactSmoothIndFunctorDirectSumIso K (fun _ : P.obj.V ↦ PK))
      (projective_directSumCofan_pt (fun _ : P.obj.V ↦ F.obj PK))
  exact hret.projective
end CompactSmoothIndFunctor

/-! ### 2. Higher-degree closed-subgroup Frobenius reciprocity for `Abelian.Ext` -/
section HigherFrobeniusExt
/-- The kernel of a pointwise product of two open-kernel characters is open. -/
theorem isOpen_ker_mul_char {R' G : Type*} [CommRing R'] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {χ₁ χ₂ : G →* R'ˣ} (h₁ : IsOpen (χ₁.ker : Set G))
    (h₂ : IsOpen (χ₂.ker : Set G)) : IsOpen ((χ₁ * χ₂).ker : Set G) :=
  (χ₁ * χ₂).ker.isOpen_of_openSubgroup (U := ⟨χ₁.ker, h₁⟩ ⊓ ⟨χ₂.ker, h₂⟩) fun _ ⟨hx₁, hx₂⟩ ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.mem_ker.mp hx₁,
      MonoidHom.mem_ker.mp hx₂, mul_one]
section TwistDefs
variable {R : Type u₀} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
/-- Smooth character-twisted trivial representation `W ⊗ χ` bundled in `Rep.Smooth A G`. -/
@[expose] def trivialCharTwistObj {G : Type v} [Group G] [TopologicalSpace G]
    (χ : G →* Rˣ) (hχ : IsOpen (χ.ker : Set G)) (W : Type (max u v w))
    [AddCommGroup W] [Module A W] : Rep.Smooth.{u, v, max u v w} A G :=
  ⟨Rep.of (Representation.charTwist ((Units.map (algebraMap R A : R →* A)).comp χ)
      (Representation.trivial A G W)),
    Representation.isSmooth_iff.mpr fun _ ↦ ⟨⟨χ.ker, hχ⟩, fun _ hg ↦ by
      simp [MonoidHom.mem_ker.mp hg]⟩⟩

/-- Unfolding definition of `trivialCharTwistObj`. -/
theorem trivialCharTwistObj_def {G : Type v} [Group G] [TopologicalSpace G]
    (χ : G →* Rˣ) (hχ : IsOpen (χ.ker : Set G)) (W : Type (max u v w))
    [AddCommGroup W] [Module A W] :
    (trivialCharTwistObj (A := A) χ hχ W).obj =
      Rep.of (Representation.charTwist ((Units.map (algebraMap R A : R →* A)).comp χ)
        (Representation.trivial A G W)) := rfl

/-- Functoriality of `trivialCharTwistObj` in the `A`-module `W`. -/
@[expose] def trivialCharTwistMap {G : Type v} [Group G] [TopologicalSpace G]
    (χ : G →* Rˣ) (hχ : IsOpen (χ.ker : Set G))
    {W₁ W₂ : Type (max u v w)} [AddCommGroup W₁] [Module A W₁] [AddCommGroup W₂] [Module A W₂]
    (f : W₁ →ₗ[A] W₂) :
    trivialCharTwistObj (A := A) χ hχ W₁ ⟶ trivialCharTwistObj (A := A) χ hχ W₂ :=
  ObjectProperty.homMk <| Rep.ofHom ⟨f, fun _ ↦ LinearMap.ext fun _ ↦ by simp⟩

@[simp, grind =] theorem coe_trivialCharTwistMap_apply {G : Type v} [Group G] [TopologicalSpace G]
    (χ : G →* Rˣ) (hχ : IsOpen (χ.ker : Set G))
    {W₁ W₂ : Type (max u v w)} [AddCommGroup W₁] [Module A W₁] [AddCommGroup W₂] [Module A W₂]
    (f : W₁ →ₗ[A] W₂) (x : W₁) : (trivialCharTwistMap (A := A) χ hχ f).hom.hom x = f x := rfl

private def trivialCharTwistCongrIso {G : Type v} [Group G] [TopologicalSpace G]
    {χ₁ χ₂ : G →* Rˣ} (hχ : χ₁ = χ₂) (h₁ : IsOpen (χ₁.ker : Set G))
    (h₂ : IsOpen (χ₂.ker : Set G)) (W : Type (max u v w)) [AddCommGroup W] [Module A W] :
    trivialCharTwistObj (A := A) χ₁ h₁ W ≅ trivialCharTwistObj (A := A) χ₂ h₂ W :=
  { hom := ObjectProperty.homMk <| Rep.ofHom ⟨LinearMap.id, hχ ▸ fun _ ↦ rfl⟩
    inv := ObjectProperty.homMk <| Rep.ofHom ⟨LinearMap.id, hχ.symm ▸ fun _ ↦ rfl⟩
    hom_inv_id := hom_ext_apply fun _ ↦ rfl, inv_hom_id := hom_ext_apply fun _ ↦ rfl }

private noncomputable def extPostcompIso {C : Type*} [Category.{w} C] [Abelian C] [Linear A C]
    [HasExt.{w} C] (X : C) {Y₁ Y₂ : C} (eY : Y₁ ≅ Y₂) (k : ℕ) :
    Abelian.Ext.{w} X Y₁ k ≃ₗ[A] Abelian.Ext.{w} X Y₂ k where
  toFun x := x.comp (Abelian.Ext.mk₀ eY.hom) (add_zero k)
  map_add' _ _ := Abelian.Ext.add_comp _ _ _ _
  map_smul' _ _ := by rw [Abelian.Ext.smul_comp, RingHom.id_apply]
  invFun y := y.comp (Abelian.Ext.mk₀ eY.inv) (add_zero k)
  left_inv x := by
    dsimp only; rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
      eY.hom_inv_id, Abelian.Ext.comp_mk₀_id]
  right_inv y := by
    dsimp only; rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
      eY.inv_hom_id, Abelian.Ext.comp_mk₀_id]

private theorem extPostcompIso_apply {C : Type*} [Category.{w} C] [Abelian C] [Linear A C]
    [HasExt.{w} C] (X : C) {Y₁ Y₂ : C} (eY : Y₁ ≅ Y₂) (k : ℕ) (x : Abelian.Ext.{w} X Y₁ k) :
    extPostcompIso (A := A) X eY k x = x.comp (Abelian.Ext.mk₀ eY.hom) (add_zero k) := rfl
end TwistDefs
section ModReciprocity
variable {R : Type u₀} {A : Type u} {H : Type v}
  [CommRing R] [CommRing A] [Algebra R A] [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
include U₀ hU₀ in omit [Algebra R A] in
private theorem exists_good_openSubgroup {K : Subgroup H} {η : H →* Rˣ}
    (hη : IsOpen (η.ker : Set H)) {V : Type*} [AddCommGroup V] [Module A V]
    {τ : Representation A K V} (hτ : τ.IsSmooth) (v : V) :
    ∃ U : OpenSubgroup H, U.IsProOrderInvertible R ∧ (∀ u ∈ U, η u = 1) ∧
      ∀ k : K, (k : H) ∈ U → τ k v = v := by
  obtain ⟨WK, hWK⟩ := Representation.isSmooth_iff.mp hτ v
  obtain ⟨Ω, hΩ_open, hΩ_eq⟩ := isOpen_induced_iff.mp WK.isOpen
  obtain ⟨U', hU'Ω⟩ := NonarchimedeanGroup.is_nonarchimedean Ω
    (hΩ_open.mem_nhds (show (1 : K) ∈ Subtype.val ⁻¹' Ω from hΩ_eq.symm ▸ WK.one_mem))
  exact ⟨U₀ ⊓ ⟨η.ker, hη⟩ ⊓ U', hU₀.mono (inf_le_left.trans inf_le_left),
    fun _ hu ↦ hu.1.2, fun k hk ↦ hWK k ((SetLike.mem_coe (p := WK)).mp (hΩ_eq ▸ hU'Ω hk.2))⟩

/-- Shorthand for the smooth `H`-representation `W ⊗ (δ_H η)` in `Rep.Smooth.{u, v, max u v w}`. -/
noncomputable abbrev algModCharTwistObj {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H))
    (W : Type (max u v w)) [AddCommGroup W] [Module A W] : Rep.Smooth.{u, v, max u v w} A H :=
  trivialCharTwistObj (A := A) (OpenSubgroup.algModularChar U₀ hU₀ * η)
    (isOpen_ker_mul_char (OpenSubgroup.isOpen_ker_algModularChar U₀ hU₀) hη) W
section ClosedSubgroupMod
variable {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H))
/-- Shorthand for the smooth `K`-representation `W ⊗ (δ_K η|_K)` on a closed subgroup `K ≤ H`. -/
noncomputable abbrev algModCharTwistClosedObj (W : Type (max u v w))
    [AddCommGroup W] [Module A W] : Rep.Smooth.{u, v, max u v w} A K :=
  trivialCharTwistObj (A := A)
    (OpenSubgroup.algModularChar (U₀.comap K.subtype continuous_subtype_val)
      (hU₀.comap_closed hK) * η.comp K.subtype)
    (isOpen_ker_mul_char (OpenSubgroup.isOpen_ker_algModularChar _ (hU₀.comap_closed hK))
      (hη.preimage continuous_subtype_val)) W

/-- The algebraic quotient integral `∫_{K \ H} : c-Ind_K^H (W ⊗ δ_K η|_K) ⟶ W ⊗ δ_H η`. -/
@[expose] noncomputable def algQuotIntegralHom (W : Type (max u v w))
    [AddCommGroup W] [Module A W] :
    (compactSmoothIndFunctor.{u, v, w} (A := A) K).obj
      (algModCharTwistClosedObj U₀ hU₀ hK hη W) ⟶ algModCharTwistObj U₀ hU₀ hη W :=
  ObjectProperty.homMk (Rep.ofHom (Representation.algQuotIntegral U₀ hU₀ hK hη W))

include U₀ hU₀ K hK in
private theorem cancel_algHaarVol_smul {U : OpenSubgroup H} (hU : U.IsProOrderInvertible R)
    {M : Type*} [AddCommGroup M] [Module A M] (m : M) :
    algebraMap R A (OpenSubgroup.algHaarVol (U₀.comap K.subtype continuous_subtype_val)
        (hU₀.comap_closed hK) (U.comap K.subtype continuous_subtype_val)
        (hU.comap_closed hK).isCompact *
      ((OpenSubgroup.algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ U hU).unit⁻¹ : Rˣ)) •
    algebraMap R A (OpenSubgroup.algHaarVol U₀ hU₀ U hU.isCompact *
      ((OpenSubgroup.algHaarVol_isUnit_of_isProOrderInvertible
        (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK)
        (U.comap K.subtype continuous_subtype_val) (hU.comap_closed hK)).unit⁻¹ : Rˣ)) • m = m := by
  rw [smul_smul, ← map_mul]
  set uK := (OpenSubgroup.algHaarVol_isUnit_of_isProOrderInvertible
    (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK)
    (U.comap K.subtype continuous_subtype_val) (hU.comap_closed hK)).unit
  set uH := (OpenSubgroup.algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ U hU).unit
  rw [← (IsUnit.unit_spec _ : (uK : R) = _), ← (IsUnit.unit_spec _ : (uH : R) = _),
    show ((uK : R) * ((uH⁻¹ : Rˣ) : R)) * ((uH : R) * ((uK⁻¹ : Rˣ) : R)) = 1 by
      rw [mul_assoc, ← mul_assoc ((uH⁻¹ : Rˣ) : R), ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one],
    map_one, one_smul]

/-- Degree-`0` factorization: the inverse of `compactSmoothIndClosedFrobeniusEquivMod` sends every
`K`-morphism `ℓ : τ ⟶ W ⊗ δ_K η|_K` to `(c-Ind_K^H ℓ) ≫ algQuotIntegralHom`. -/
theorem compactSmoothIndClosedFrobeniusEquivMod_symm_eq_comp_algQuotIntegral
    (W : Type (max u v w)) [AddCommGroup W] [Module A W]
    (τ : Rep.Smooth.{u, v, max u v w} A K)
    (ℓ : τ ⟶ algModCharTwistClosedObj U₀ hU₀ hK hη W) :
    (Representation.compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W τ.property).symm
        ℓ.hom.hom =
      (((compactSmoothIndFunctor.{u, v, w} (A := A) K).map ℓ) ≫
        algQuotIntegralHom (A := A) U₀ hU₀ hK hη W).hom.hom := by
  let eF := Representation.compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W τ.property
  refine eF.injective ((eF.apply_symm_apply ℓ.hom.hom).trans ?_)
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)
  obtain ⟨U, hU, hUη, hv⟩ := exists_good_openSubgroup U₀ hU₀ hη τ.property v
  have hℓv : ∀ k : K, (k : H) ∈ U →
      (algModCharTwistClosedObj (A := A) U₀ hU₀ hK hη W).obj.ρ k (ℓ.hom.hom v) = ℓ.hom.hom v :=
    fun k hk ↦ (Representation.IntertwiningMap.isIntertwining _ _ ℓ.hom.hom k v).symm.trans
      (congrArg ℓ.hom.hom (hv k hk))
  have hsec_map : (((compactSmoothIndFunctor.{u, v, w} (A := A) K).map ℓ).hom.hom
      (Representation.compactSmoothIndSection K τ.obj.ρ v U hU.isCompact hv)) =
      Representation.compactSmoothIndSection K _ (ℓ.hom.hom v) U hU.isCompact hℓv :=
    Subtype.ext <| funext fun g ↦ by
      by_cases hg : g ∈ (K : Set H) * (U : Set H)
      · rcases Set.mem_mul.mp hg with ⟨k, hkK, u, huU, rfl⟩
        rw [coe_compactSmoothIndFunctor_map_apply, show k * u = ((⟨k, hkK⟩ : K) : H) * u from rfl,
          Representation.coe_compactSmoothIndSection_apply_mul K τ.obj.ρ v U hU.isCompact hv
            ⟨k, hkK⟩ huU,
          Representation.coe_compactSmoothIndSection_apply_mul K _ (ℓ.hom.hom v) U hU.isCompact hℓv
            ⟨k, hkK⟩ huU, Representation.IntertwiningMap.isIntertwining _ _ ℓ.hom.hom]
      · rw [coe_compactSmoothIndFunctor_map_apply,
          Representation.coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hg,
          Representation.coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hg, map_zero]
  change ℓ.hom.hom v = eF (((compactSmoothIndFunctor.{u, v, w} (A := A) K).map ℓ ≫
    algQuotIntegralHom (A := A) U₀ hU₀ hK hη W).hom.hom) v
  refine ((Representation.compactSmoothIndClosedFrobeniusEquivMod_apply U₀ hU₀ hK hη W τ.property
    _ v U hU hUη hv).trans ?_).symm
  exact (congrArg (_ • ·)
    ((congrArg (Representation.algQuotIntegral U₀ hU₀ hK hη W) hsec_map).trans
      (Representation.algQuotIntegral_apply_section U₀ hU₀ hK hη W (ℓ.hom.hom v) U hU hUη
        hℓv))).trans (cancel_algHaarVol_smul U₀ hU₀ hK hU (ℓ.hom.hom v))
section ExtModTheorems
variable [LocallyCompactSpace H] [FirstCountableTopology H]
  [HasExt.{max u v w} (Rep.Smooth.{u, v, max u v w} A K)]
  [HasExt.{max u v w} (Rep.Smooth.{u, v, max u v w} A H)]
omit [FirstCountableTopology H] in
private noncomputable def frobExtInvLinearMap (W : Type (max u v w)) [AddCommGroup W] [Module A W]
    (τ : Rep.Smooth.{u, v, max u v w} A K) (k : ℕ) :
    Abelian.Ext.{max u v w} τ (algModCharTwistClosedObj (A := A) U₀ hU₀ hK hη W) k →ₗ[A]
      Abelian.Ext.{max u v w} ((compactSmoothIndFunctor.{u, v, w} (A := A) K).obj τ)
        (algModCharTwistObj (A := A) U₀ hU₀ hη W) k :=
  have := preservesFiniteLimits_compactSmoothIndFunctor.{u, v, w} (A := A) K
  have := preservesFiniteColimits_compactSmoothIndFunctor.{u, v, w} (A := A) K
  { toFun := fun e ↦ (e.mapExactFunctor (compactSmoothIndFunctor.{u, v, w} (A := A) K)).comp
      (Abelian.Ext.mk₀ (algQuotIntegralHom.{u₀, u, v, w} (A := A) U₀ hU₀ hK hη W)) (add_zero k)
    map_add' := fun _ _ ↦ by rw [Abelian.Ext.mapExactFunctor_add, Abelian.Ext.add_comp]
    map_smul' := fun _ _ ↦ by
      rw [Functor.mapExactFunctor_smul, Abelian.Ext.smul_comp, RingHom.id_apply] }

private theorem frobExtInvLinearMap_bijective (W : Type (max u v w)) [AddCommGroup W] [Module A W]
    (τ : Rep.Smooth.{u, v, max u v w} A K) (k : ℕ) :
    Function.Bijective (frobExtInvLinearMap (A := A) U₀ hU₀ hK hη W τ k) := by
  have : FirstCountableTopology K := Topology.IsInducing.subtypeVal.firstCountableTopology
  have : EnoughProjectives (Rep.Smooth.{u, v, max u v w} A K) :=
    enoughProjectives_repSmooth (hU₀.comap_closed hK)
  let F := compactSmoothIndFunctor.{u, v, w} (A := A) K
  have : PreservesFiniteLimits F := preservesFiniteLimits_compactSmoothIndFunctor K
  have : PreservesFiniteColimits F := preservesFiniteColimits_compactSmoothIndFunctor K
  have : F.PreservesProjectiveObjects := preservesProjectiveObjects_compactSmoothIndFunctor hU₀ hK
  let YK := algModCharTwistClosedObj (A := A) U₀ hU₀ hK hη W
  let YH := algModCharTwistObj (A := A) U₀ hU₀ hη W
  let qHom := algQuotIntegralHom.{u₀, u, v, w} (A := A) U₀ hU₀ hK hη W
  induction k generalizing τ with
  | zero =>
    let eF := Representation.compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W τ.property
    have hmk : ∀ ℓ : τ ⟶ YK, frobExtInvLinearMap (A := A) U₀ hU₀ hK hη W τ 0 (Abelian.Ext.mk₀ ℓ) =
        Abelian.Ext.mk₀ (F.map ℓ ≫ qHom) := fun ℓ ↦ by
      dsimp only [frobExtInvLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀]
    have hsymm := compactSmoothIndClosedFrobeniusEquivMod_symm_eq_comp_algQuotIntegral
      (A := A) U₀ hU₀ hK hη W τ
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨ℓ₁, rfl⟩ := (Abelian.Ext.mk₀_bijective τ YK).2 x₁
      obtain ⟨ℓ₂, rfl⟩ := (Abelian.Ext.mk₀_bijective τ YK).2 x₂
      have heq := congrArg (fun f : F.obj τ ⟶ YH ↦ f.hom.hom)
        ((Abelian.Ext.mk₀_bijective (F.obj τ) YH).1 ((hmk ℓ₁).symm.trans (hx.trans (hmk ℓ₂))))
      rw [← hsymm ℓ₁, ← hsymm ℓ₂] at heq
      exact congrArg Abelian.Ext.mk₀ (hom_ext_apply fun v ↦
        DFunLike.congr_fun (eF.symm.injective heq) v)
    · obtain ⟨Λ, rfl⟩ := (Abelian.Ext.mk₀_bijective (F.obj τ) YH).2 y
      let ℓ : τ ⟶ YK := ObjectProperty.homMk (Rep.ofHom (eF Λ.hom.hom))
      refine ⟨Abelian.Ext.mk₀ ℓ, (hmk ℓ).trans (congrArg Abelian.Ext.mk₀
        (hom_ext_apply fun Φ ↦ ?_))⟩
      exact (DFunLike.congr_fun (hsymm ℓ) Φ).symm.trans
        (DFunLike.congr_fun (eF.symm_apply_apply Λ.hom.hom) Φ)
  | succ k ih =>
    let P : ProjectivePresentation τ := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (kernel.condition P.f)
    have : Projective S.X₂ := P.projective
    have : Projective (S.map F).X₂ :=
      (inferInstance : F.PreservesProjectiveObjects).projective_obj P.projective
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel P.f }
    have hFS : (S.map F).ShortExact := hS.map_of_exact F
    have hsub₁ := Abelian.Ext.subsingleton_of_projective S.X₂ YK k
    have hsub₂ := Abelian.Ext.subsingleton_of_projective (S.map F).X₂ YH k
    let φ₁ := frobExtInvLinearMap (A := A) U₀ hU₀ hK hη W S.X₁ k
    let φ₂ := frobExtInvLinearMap (A := A) U₀ hU₀ hK hη W S.X₂ k
    let φ₃ := frobExtInvLinearMap (A := A) U₀ hU₀ hK hη W S.X₃ (k + 1)
    have hcomm₁ : ∀ e : Abelian.Ext S.X₂ YK k,
        (Abelian.Ext.mk₀ (S.map F).f).comp (φ₂ e) (zero_add k) =
          φ₁ ((Abelian.Ext.mk₀ S.f).comp e (zero_add k)) := fun e ↦ by
      dsimp only [φ₁, φ₂, frobExtInvLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
        Abelian.Ext.comp_assoc_of_third_deg_zero]; rfl
    have hcomm₂ : ∀ e : Abelian.Ext S.X₁ YK k,
        hFS.extClass.comp (φ₁ e) (Nat.add_comm 1 k) =
          φ₃ (hS.extClass.comp e (Nat.add_comm 1 k)) := fun e ↦ by
      dsimp only [φ₁, φ₃, frobExtInvLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_extClass,
        Abelian.Ext.comp_assoc_of_third_deg_zero]
    refine ⟨(injective_iff_map_eq_zero φ₃).mpr fun x₃ hx₃ ↦ ?_, fun y₃ ↦ ?_⟩
    · obtain ⟨x₁, rfl⟩ :=
        Abelian.Ext.contravariant_sequence_exact₃ hS YK x₃ (hsub₁.elim _ _) (Nat.add_comm 1 k)
      obtain ⟨y₂, hy₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hFS YH (φ₁ x₁)
        (Nat.add_comm 1 k) ((hcomm₂ x₁).trans hx₃)
      obtain ⟨x₂, rfl⟩ := (ih S.X₂).2 y₂
      rw [← (ih S.X₁).1 ((hcomm₁ x₂).symm.trans hy₂), ShortComplex.ShortExact.extClass_comp_assoc]
    · obtain ⟨y₁, rfl⟩ :=
        Abelian.Ext.contravariant_sequence_exact₃ hFS YH y₃ (hsub₂.elim _ _) (Nat.add_comm 1 k)
      obtain ⟨x₁, rfl⟩ := (ih S.X₁).2 y₁
      exact ⟨hS.extClass.comp x₁ (Nat.add_comm 1 k), (hcomm₂ x₁).symm⟩

/-- **Higher-degree closed-subgroup Frobenius reciprocity (general modular form)** for all
degrees `k : ℕ`: `Ext^k_H(c-Ind_K^H τ, W ⊗ δ_H η) ≃ₗ[A] Ext^k_K(τ, W ⊗ δ_K η|_K)`
in `Rep.Smooth.{u, v, max u v w}` (without assuming `H` unimodular). -/
noncomputable def compactSmoothIndClosedFrobeniusExtEquivMod (W : Type (max u v w))
    [AddCommGroup W] [Module A W] (τ : Rep.Smooth.{u, v, max u v w} A K) (k : ℕ) :
    Abelian.Ext.{max u v w} ((compactSmoothIndFunctor.{u, v, w} (A := A) K).obj τ)
        (algModCharTwistObj (A := A) U₀ hU₀ hη W) k ≃ₗ[A]
      Abelian.Ext.{max u v w} τ (algModCharTwistClosedObj (A := A) U₀ hU₀ hK hη W) k :=
  (LinearEquiv.ofBijective (frobExtInvLinearMap (A := A) U₀ hU₀ hK hη W τ k)
    (frobExtInvLinearMap_bijective (A := A) U₀ hU₀ hK hη W τ k)).symm

/-- Inverse evaluation of `compactSmoothIndClosedFrobeniusExtEquivMod`. -/
theorem compactSmoothIndClosedFrobeniusExtEquivMod_symm_apply (W : Type (max u v w))
    [AddCommGroup W] [Module A W] (τ : Rep.Smooth.{u, v, max u v w} A K) (k : ℕ)
    (e : Abelian.Ext.{max u v w} τ (algModCharTwistClosedObj (A := A) U₀ hU₀ hK hη W) k) :
    have := preservesFiniteLimits_compactSmoothIndFunctor.{u, v, w} (A := A) K
    have := preservesFiniteColimits_compactSmoothIndFunctor.{u, v, w} (A := A) K
    (compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W τ k).symm e =
      (e.mapExactFunctor (compactSmoothIndFunctor.{u, v, w} (A := A) K)).comp
        (Abelian.Ext.mk₀ (algQuotIntegralHom (A := A) U₀ hU₀ hK hη W)) (add_zero k) := by
  dsimp only [compactSmoothIndClosedFrobeniusExtEquivMod, frobExtInvLinearMap]; rfl

/-- Degree-`0` compatibility of `compactSmoothIndClosedFrobeniusExtEquivMod` with `Ext.mk₀`. -/
theorem compactSmoothIndClosedFrobeniusExtEquivMod_mk₀ (W : Type (max u v w))
    [AddCommGroup W] [Module A W] (τ : Rep.Smooth.{u, v, max u v w} A K)
    (Λ : (compactSmoothIndFunctor.{u, v, w} (A := A) K).obj τ ⟶
      algModCharTwistObj (A := A) U₀ hU₀ hη W) :
    compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W τ 0 (Abelian.Ext.mk₀ Λ) =
      Abelian.Ext.mk₀ (ObjectProperty.homMk (Rep.ofHom
        (Representation.compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W τ.property
          Λ.hom.hom))) := by
  have := preservesFiniteLimits_compactSmoothIndFunctor.{u, v, w} (A := A) K
  have := preservesFiniteColimits_compactSmoothIndFunctor.{u, v, w} (A := A) K
  apply (compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W τ 0).symm.injective
  rw [LinearEquiv.symm_apply_apply, compactSmoothIndClosedFrobeniusExtEquivMod_symm_apply,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀]
  congr 1; apply hom_ext_apply; intro Φ
  have hfac := compactSmoothIndClosedFrobeniusEquivMod_symm_eq_comp_algQuotIntegral
    (A := A) U₀ hU₀ hK hη W τ (ObjectProperty.homMk (Rep.ofHom
      (Representation.compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W τ.property Λ.hom.hom)))
  exact (DFunLike.congr_fun (hfac.symm.trans
    ((Representation.compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W
      τ.property).symm_apply_apply Λ.hom.hom)) Φ).symm

/-- Contravariant naturality of `compactSmoothIndClosedFrobeniusExtEquivMod` in `τ`. -/
theorem compactSmoothIndClosedFrobeniusExtEquivMod_precomp (W : Type (max u v w))
    [AddCommGroup W] [Module A W] {τ₁ τ₂ : Rep.Smooth.{u, v, max u v w} A K} (f : τ₁ ⟶ τ₂) (k : ℕ)
    (e : Abelian.Ext.{max u v w} ((compactSmoothIndFunctor.{u, v, w} (A := A) K).obj τ₂)
      (algModCharTwistObj (A := A) U₀ hU₀ hη W) k) :
    compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W τ₁ k
        ((Abelian.Ext.mk₀ ((compactSmoothIndFunctor.{u, v, w} (A := A) K).map f)).comp e
          (zero_add k)) =
      (Abelian.Ext.mk₀ f).comp
        (compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W τ₂ k e)
        (zero_add k) := by
  have := preservesFiniteLimits_compactSmoothIndFunctor.{u, v, w} (A := A) K
  have := preservesFiniteColimits_compactSmoothIndFunctor.{u, v, w} (A := A) K
  let F := compactSmoothIndFunctor.{u, v, w} (A := A) K
  let eqv₁ := compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W τ₁ k
  let eqv₂ := compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W τ₂ k
  apply eqv₁.symm.injective
  rw [eqv₁.symm_apply_apply, compactSmoothIndClosedFrobeniusExtEquivMod_symm_apply,
    Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.comp_assoc_of_third_deg_zero]
  exact congrArg (fun x ↦ (Abelian.Ext.mk₀ (F.map f)).comp x (zero_add k))
    ((eqv₂.symm_apply_apply e).symm.trans
      (compactSmoothIndClosedFrobeniusExtEquivMod_symm_apply U₀ hU₀ hK hη W τ₂ k (eqv₂ e)))

/-- Covariant naturality of `compactSmoothIndClosedFrobeniusExtEquivMod` in `W`. -/
theorem compactSmoothIndClosedFrobeniusExtEquivMod_postcomp
    {W₁ W₂ : Type (max u v w)} [AddCommGroup W₁] [Module A W₁] [AddCommGroup W₂] [Module A W₂]
    (g : W₁ →ₗ[A] W₂) (τ : Rep.Smooth.{u, v, max u v w} A K) (k : ℕ)
    (e : Abelian.Ext.{max u v w} ((compactSmoothIndFunctor.{u, v, w} (A := A) K).obj τ)
      (algModCharTwistObj (A := A) U₀ hU₀ hη W₁) k) :
    compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W₂ τ k
        (e.comp (Abelian.Ext.mk₀ (trivialCharTwistMap _ _ g)) (add_zero k)) =
      (compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W₁ τ k e).comp
        (Abelian.Ext.mk₀ (trivialCharTwistMap _ _ g)) (add_zero k) := by
  have := preservesFiniteLimits_compactSmoothIndFunctor.{u, v, w} (A := A) K
  have := preservesFiniteColimits_compactSmoothIndFunctor.{u, v, w} (A := A) K
  let F := compactSmoothIndFunctor.{u, v, w} (A := A) K
  let gK := trivialCharTwistMap (A := A)
    (OpenSubgroup.algModularChar (U₀.comap K.subtype continuous_subtype_val)
      (hU₀.comap_closed hK) * η.comp K.subtype)
    (isOpen_ker_mul_char (OpenSubgroup.isOpen_ker_algModularChar _ (hU₀.comap_closed hK))
      (hη.preimage continuous_subtype_val)) g
  let gH := trivialCharTwistMap (A := A) (OpenSubgroup.algModularChar U₀ hU₀ * η)
    (isOpen_ker_mul_char (OpenSubgroup.isOpen_ker_algModularChar U₀ hU₀) hη) g
  have hcomm : F.map gK ≫ algQuotIntegralHom U₀ hU₀ hK hη W₂ =
      algQuotIntegralHom U₀ hU₀ hK hη W₁ ≫ gH := by
    let YK₁ := algModCharTwistClosedObj (A := A) U₀ hU₀ hK hη W₁
    let YH₂ := algModCharTwistObj (A := A) U₀ hU₀ hη W₂
    let eF := Representation.compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W₂ YK₁.property
    apply hom_ext_apply; intro Φ
    refine (congrArg (fun f : Representation.IntertwiningMap (F.obj YK₁).obj.ρ YH₂.obj.ρ ↦ f Φ)
      (compactSmoothIndClosedFrobeniusEquivMod_symm_eq_comp_algQuotIntegral U₀ hU₀ hK hη W₂ YK₁
        gK)).symm.trans
      (congrArg (fun f : Representation.IntertwiningMap (F.obj YK₁).obj.ρ YH₂.obj.ρ ↦ f Φ) ?_)
    refine eF.injective ((eF.apply_symm_apply gK.hom.hom).trans ?_)
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun (w : W₁) ↦ ?_)
    let U : OpenSubgroup H := U₀ ⊓ ⟨η.ker, hη⟩
    have hU : U.IsProOrderInvertible R := hU₀.mono inf_le_left
    have hUη : ∀ u ∈ U, η u = 1 := fun _ hu ↦ hu.2
    have hw : ∀ x : K, (x : H) ∈ U → YK₁.obj.ρ x w = w := fun x hx ↦ by
      let χK := OpenSubgroup.algModularChar (U₀.comap K.subtype continuous_subtype_val)
        (hU₀.comap_closed hK) * η.comp K.subtype
      have hχ1 : χK x = 1 := by
        dsimp only [χK]; rw [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
          OpenSubgroup.algModularChar_apply_of_mem _ (hU₀.comap_closed hK) (hU.comap_closed hK) hx,
          hUη _ hx, mul_one]
      change Representation.charTwist ((Units.map (algebraMap R A : R →* A)).comp χK)
        (Representation.trivial A K W₁) x w = w
      rw [Representation.charTwist_apply_apply, MonoidHom.comp_apply, hχ1, map_one, Units.val_one,
        one_smul, Representation.trivial_apply]
    change g w = eF (algQuotIntegralHom U₀ hU₀ hK hη W₁ ≫ gH).hom.hom w
    refine ((Representation.compactSmoothIndClosedFrobeniusEquivMod_apply U₀ hU₀ hK hη W₂
      YK₁.property _ w U hU hUη hw).trans ?_).symm
    exact (congrArg (_ • ·)
      ((congrArg g (Representation.algQuotIntegral_apply_section U₀ hU₀ hK hη W₁ w U hU hUη
        hw)).trans (map_smul g _ w))).trans (cancel_algHaarVol_smul U₀ hU₀ hK hU (g w))
  let eqv₁ := compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W₁ τ k
  let eqv₂ := compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W₂ τ k
  apply eqv₂.symm.injective
  rw [eqv₂.symm_apply_apply, compactSmoothIndClosedFrobeniusExtEquivMod_symm_apply,
    Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hcomm,
    ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_second_deg_zero]
  exact congrArg (fun x ↦ x.comp (Abelian.Ext.mk₀ gH) (add_zero k))
    ((eqv₁.symm_apply_apply e).symm.trans
      (compactSmoothIndClosedFrobeniusExtEquivMod_symm_apply U₀ hU₀ hK hη W₁ τ k (eqv₁ e)))
end ExtModTheorems
end ClosedSubgroupMod
section ExtUnimTheorems
variable [LocallyCompactSpace H] [FirstCountableTopology H]
  (hunim : OpenSubgroup.IsAlgUnimodular U₀ hU₀)
  {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H))
  [HasExt.{max u v w} (Rep.Smooth.{u, v, max u v w} A K)]
  [HasExt.{max u v w} (Rep.Smooth.{u, v, max u v w} A H)]
include U₀ hU₀ hunim
omit [LocallyCompactSpace H] [FirstCountableTopology H] hK
  [HasExt.{max u v w} (Rep.Smooth.{u, v, max u v w} A K)]
  [HasExt.{max u v w} (Rep.Smooth.{u, v, max u v w} A H)] in
private noncomputable def unimodularTwistIso (W : Type (max u v w)) [AddCommGroup W] [Module A W] :
    trivialCharTwistObj (A := A) η hη W ≅ algModCharTwistObj (A := A) U₀ hU₀ hη W :=
  trivialCharTwistCongrIso (A := A) (MonoidHom.ext fun x ↦ by
      rw [MonoidHom.mul_apply, (OpenSubgroup.isAlgUnimodular_iff U₀ hU₀).mp hunim,
        MonoidHom.one_apply, one_mul]).symm hη
    (isOpen_ker_mul_char (OpenSubgroup.isOpen_ker_algModularChar U₀ hU₀) hη) W

/-- **Higher-degree closed-subgroup Frobenius reciprocity (unimodular `H`)** for all degrees
`k : ℕ`: `Ext^k_H(c-Ind_K^H τ, W ⊗ η) ≃ₗ[A] Ext^k_K(τ, W ⊗ δ_K η|_K)`. -/
noncomputable def compactSmoothIndClosedFrobeniusExtEquiv (W : Type (max u v w))
    [AddCommGroup W] [Module A W] (τ : Rep.Smooth.{u, v, max u v w} A K) (k : ℕ) :
    Abelian.Ext.{max u v w} ((compactSmoothIndFunctor.{u, v, w} (A := A) K).obj τ)
        (trivialCharTwistObj (A := A) η hη W) k ≃ₗ[A]
      Abelian.Ext.{max u v w} τ (algModCharTwistClosedObj (A := A) U₀ hU₀ hK hη W) k :=
  (extPostcompIso (A := A) ((compactSmoothIndFunctor.{u, v, w} (A := A) K).obj τ)
    (unimodularTwistIso (A := A) U₀ hU₀ hunim hη W) k).trans
    (compactSmoothIndClosedFrobeniusExtEquivMod (A := A) U₀ hU₀ hK hη W τ k)

/-- Degree-`0` compatibility of `compactSmoothIndClosedFrobeniusExtEquiv` with `Ext.mk₀`. -/
theorem compactSmoothIndClosedFrobeniusExtEquiv_mk₀ (W : Type (max u v w))
    [AddCommGroup W] [Module A W] (τ : Rep.Smooth.{u, v, max u v w} A K)
    (Λ : (compactSmoothIndFunctor.{u, v, w} (A := A) K).obj τ ⟶
      trivialCharTwistObj (A := A) η hη W) :
    compactSmoothIndClosedFrobeniusExtEquiv (A := A) U₀ hU₀ hunim hK hη W τ 0 (Abelian.Ext.mk₀ Λ) =
      Abelian.Ext.mk₀ (ObjectProperty.homMk (P := fun M : Rep.{max u v w} A K ↦ M.ρ.IsSmooth)
        (X := τ) (Y := algModCharTwistClosedObj (A := A) U₀ hU₀ hK hη W)
        (Rep.ofHom (Representation.compactSmoothIndClosedFrobeniusEquiv U₀ hU₀ hunim hK hη W
          τ.property Λ.hom.hom))) := by
  dsimp only [compactSmoothIndClosedFrobeniusExtEquiv, LinearEquiv.trans_apply]
  rw [extPostcompIso_apply, Abelian.Ext.mk₀_comp_mk₀,
    compactSmoothIndClosedFrobeniusExtEquivMod_mk₀]
  congr 1; apply hom_ext_apply; intro v
  obtain ⟨U, hU, hUη, hv⟩ := exists_good_openSubgroup U₀ hU₀ hη τ.property v
  exact (Representation.compactSmoothIndClosedFrobeniusEquivMod_apply U₀ hU₀ hK hη W τ.property _
      v U hU hUη hv).trans
    (Representation.compactSmoothIndClosedFrobeniusEquiv_apply U₀ hU₀ hunim hK hη W τ.property
      Λ.hom.hom v U hU hUη hv).symm

/-- Contravariant naturality of `compactSmoothIndClosedFrobeniusExtEquiv` in `τ`. -/
theorem compactSmoothIndClosedFrobeniusExtEquiv_precomp (W : Type (max u v w))
    [AddCommGroup W] [Module A W] {τ₁ τ₂ : Rep.Smooth.{u, v, max u v w} A K} (f : τ₁ ⟶ τ₂) (k : ℕ)
    (e : Abelian.Ext.{max u v w} ((compactSmoothIndFunctor.{u, v, w} (A := A) K).obj τ₂)
      (trivialCharTwistObj (A := A) η hη W) k) :
    compactSmoothIndClosedFrobeniusExtEquiv (A := A) U₀ hU₀ hunim hK hη W τ₁ k
        ((Abelian.Ext.mk₀ ((compactSmoothIndFunctor.{u, v, w} (A := A) K).map f)).comp e
          (zero_add k)) =
      (Abelian.Ext.mk₀ f).comp
        (compactSmoothIndClosedFrobeniusExtEquiv (A := A) U₀ hU₀ hunim hK hη W τ₂ k e)
        (zero_add k) := by
  dsimp only [compactSmoothIndClosedFrobeniusExtEquiv, LinearEquiv.trans_apply]
  rw [extPostcompIso_apply, extPostcompIso_apply, Abelian.Ext.comp_assoc_of_third_deg_zero,
    compactSmoothIndClosedFrobeniusExtEquivMod_precomp]

/-- Covariant naturality of `compactSmoothIndClosedFrobeniusExtEquiv` in `W`. -/
theorem compactSmoothIndClosedFrobeniusExtEquiv_postcomp
    {W₁ W₂ : Type (max u v w)} [AddCommGroup W₁] [Module A W₁] [AddCommGroup W₂] [Module A W₂]
    (g : W₁ →ₗ[A] W₂) (τ : Rep.Smooth.{u, v, max u v w} A K) (k : ℕ)
    (e : Abelian.Ext.{max u v w} ((compactSmoothIndFunctor.{u, v, w} (A := A) K).obj τ)
      (trivialCharTwistObj (A := A) η hη W₁) k) :
    compactSmoothIndClosedFrobeniusExtEquiv (A := A) U₀ hU₀ hunim hK hη W₂ τ k
        (e.comp (Abelian.Ext.mk₀ (trivialCharTwistMap η hη g)) (add_zero k)) =
      (compactSmoothIndClosedFrobeniusExtEquiv (A := A) U₀ hU₀ hunim hK hη W₁ τ k e).comp
        (Abelian.Ext.mk₀ (trivialCharTwistMap _ _ g)) (add_zero k) := by
  dsimp only [compactSmoothIndClosedFrobeniusExtEquiv, LinearEquiv.trans_apply]
  rw [extPostcompIso_apply, extPostcompIso_apply]
  have hsq : trivialCharTwistMap η hη g ≫ (unimodularTwistIso U₀ hU₀ hunim hη W₂).hom =
      (unimodularTwistIso U₀ hU₀ hunim hη W₁).hom ≫ trivialCharTwistMap _ _ g :=
    hom_ext_apply fun _ ↦ rfl
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hsq,
    ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
    compactSmoothIndClosedFrobeniusExtEquivMod_postcomp]
end ExtUnimTheorems
end ModReciprocity
end HigherFrobeniusExt
end Rep.Smooth

/-! ### 3. Yoneda coinvariant isomorphism `(c-Ind_K^H τ)_H ≃ₗ[A] (τ ⊗ δ_K⁻¹)_K` -/
namespace Representation
section CoinvariantReciprocity
variable {R : Type u₀} {A : Type u} {H : Type v} {V : Type w} [CommRing R] [CommRing A]
  [Algebra R A] [Group H] [TopologicalSpace H] [AddCommGroup V] [Module A V]
/-- Universal property of coinvariants `(Coinvariants ρ →ₗ[A] W) ≃ₗ[A] Hom_G(ρ, W_triv)`. -/
@[expose] noncomputable def coinvariantsLiftEquiv {G M W : Type*} [Monoid G]
    [AddCommGroup M] [Module A M] [AddCommGroup W] [Module A W] (ρ : Representation A G M) :
    (Coinvariants ρ →ₗ[A] W) ≃ₗ[A] IntertwiningMap ρ (trivial A G W) where
  toFun l := ⟨l.comp (Coinvariants.mk ρ),
    fun _ ↦ LinearMap.ext fun _ ↦ by simp [LinearMap.comp_apply]⟩
  map_add' _ _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  invFun f := Coinvariants.lift ρ f.toLinearMap fun g ↦ LinearMap.ext fun m ↦ by
    simpa [LinearMap.comp_apply] using IntertwiningMap.isIntertwining _ _ f g m
  left_inv _ := Coinvariants.hom_ext (LinearMap.ext fun _ ↦ by simp)
  right_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ by simp)

@[simp, grind =] theorem coe_coinvariantsLiftEquiv_apply_mk {G M W : Type*} [Monoid G]
    [AddCommGroup M] [Module A M] [AddCommGroup W] [Module A W] (ρ : Representation A G M)
    (l : Coinvariants ρ →ₗ[A] W) (m : M) :
    coinvariantsLiftEquiv ρ l m = l (Coinvariants.mk ρ m) := by simp [coinvariantsLiftEquiv]

@[simp, grind =] theorem coinvariantsLiftEquiv_symm_apply_mk {G M W : Type*} [Monoid G]
    [AddCommGroup M] [Module A M] [AddCommGroup W] [Module A W] (ρ : Representation A G M)
    (f : IntertwiningMap ρ (trivial A G W)) (m : M) :
    (coinvariantsLiftEquiv ρ).symm f (Coinvariants.mk ρ m) = f m := by simp [coinvariantsLiftEquiv]

/-- Twisting by `χ⁻¹` identifies `Hom_G(ρ, σ ⊗ χ) ≃ₗ[A] Hom_G(ρ ⊗ χ⁻¹, σ)`. -/
@[expose] def charTwistIntertwiningEquiv {G M N : Type*} [Group G] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (χ : G →* Aˣ) (ρ : Representation A G M)
    (σ : Representation A G N) :
    IntertwiningMap ρ (charTwist χ σ) ≃ₗ[A] IntertwiningMap (charTwist χ⁻¹ ρ) σ where
  toFun f := ⟨f.toLinearMap, fun g ↦ LinearMap.ext fun m ↦ by
    simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap, charTwist_apply_apply,
      map_smul, IntertwiningMap.isIntertwining _ _ f g m, MonoidHom.inv_apply, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]⟩
  map_add' _ _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  invFun f := ⟨f.toLinearMap, fun g ↦ LinearMap.ext fun m ↦ by
    simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap, charTwist_apply_apply]
    have h' : (((χ g)⁻¹ : Aˣ) : A) • f (ρ g m) = σ g (f m) := by
      simpa [charTwist_apply_apply, map_smul] using IntertwiningMap.isIntertwining _ _ f g m
    rw [← h', smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]⟩
  left_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)

@[simp, grind =] theorem coe_charTwistIntertwiningEquiv_apply {G M N : Type*} [Group G]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (χ : G →* Aˣ)
    (ρ : Representation A G M) (σ : Representation A G N)
    (f : IntertwiningMap ρ (charTwist χ σ)) (m : M) :
    charTwistIntertwiningEquiv χ ρ σ f m = f m := by simp [charTwistIntertwiningEquiv]

private noncomputable def yonedaModuleEquiv.{u₁, u₂} {t : Type*} [CommRing t]
    {M : Type u₁} {N : Type u₂} [AddCommGroup M] [Module t M] [AddCommGroup N] [Module t N]
    (α : ∀ W : Type (max u₁ u₂), [AddCommGroup W] → [Module t W] → (M →ₗ[t] W) ≃ₗ[t] (N →ₗ[t] W))
    (hnat : ∀ {W₁ W₂ : Type (max u₁ u₂)} [AddCommGroup W₁] [Module t W₁]
      [AddCommGroup W₂] [Module t W₂] (g : W₁ →ₗ[t] W₂) (f : M →ₗ[t] W₁),
      α W₂ (g.comp f) = g.comp (α W₁ f)) : M ≃ₗ[t] N :=
  let eM := (ULift.moduleEquiv : ULift.{u₂} M ≃ₗ[t] M)
  let eN := (ULift.moduleEquiv : ULift.{u₁} N ≃ₗ[t] N)
  let fwd : M →ₗ[t] N := eN.toLinearMap.comp ((α (ULift.{u₁} N)).symm eN.symm.toLinearMap)
  let bwd : N →ₗ[t] M := eM.toLinearMap.comp (α (ULift.{u₂} M) eM.symm.toLinearMap)
  { __ := fwd, invFun := bwd
    left_inv := fun m ↦ by
      have h4 : (eM.symm.toLinearMap.comp bwd).comp fwd = eM.symm.toLinearMap :=
        (α (ULift.{u₂} M)).injective <| by
          rw [show (eM.symm.toLinearMap.comp bwd).comp fwd =
            ((eM.symm.toLinearMap.comp bwd).comp eN.toLinearMap).comp
              ((α (ULift.{u₁} N)).symm eN.symm.toLinearMap) from rfl, hnat,
            (α (ULift.{u₁} N)).apply_symm_apply]
          ext x; dsimp only [bwd, LinearMap.comp_apply]; simp
      simpa using congrArg eM (LinearMap.congr_fun h4 m)
    right_inv := fun n ↦ by
      have hid' : (eN.symm.toLinearMap.comp fwd).comp bwd = eN.symm.toLinearMap := by
        rw [show (eN.symm.toLinearMap.comp fwd).comp bwd =
          ((eN.symm.toLinearMap.comp fwd).comp eM.toLinearMap).comp
            (α (ULift.{u₂} M) eM.symm.toLinearMap) from rfl, ← hnat,
          show ((eN.symm.toLinearMap.comp fwd).comp eM.toLinearMap).comp eM.symm.toLinearMap =
            (α (ULift.{u₁} N)).symm eN.symm.toLinearMap by
            ext m; dsimp only [fwd, LinearMap.comp_apply]; simp,
          (α (ULift.{u₁} N)).apply_symm_apply]
      simpa using congrArg eN (LinearMap.congr_fun hid' n) }

private def charTwistCongrIntertwiningEquiv {G M N : Type*} [Group G]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {χ₁ χ₂ : G →* Aˣ} (hχ : χ₁ = χ₂) (ρ : Representation A G M) (σ : Representation A G N) :
    IntertwiningMap ρ (charTwist χ₁ σ) ≃ₗ[A] IntertwiningMap ρ (charTwist χ₂ σ) :=
  { toFun := fun f ↦ ⟨f.toLinearMap, hχ ▸ f.isIntertwining'⟩
    map_add' := fun _ _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
    map_smul' := fun _ _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
    invFun := fun f ↦ ⟨f.toLinearMap, hχ.symm ▸ f.isIntertwining'⟩
    left_inv := fun _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
    right_inv := fun _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl) }

/-- **General coinvariant reciprocity** (without assuming `H` unimodular):
`(c-Ind_K^H τ ⊗ δ_H⁻¹)_H ≃ₗ[A] (τ ⊗ δ_K⁻¹)_K` for closed `K ≤ H` and smooth `τ`. -/
noncomputable def compactSmoothIndCoinvariantsEquivMod [NonarchimedeanGroup H]
    (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {τ : Representation A K V} (hτ : τ.IsSmooth) :
    Coinvariants (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (OpenSubgroup.algModularChar U₀ hU₀)⁻¹) (compactSmoothInd K τ)) ≃ₗ[A]
      Coinvariants (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (OpenSubgroup.algModularChar (U₀.comap K.subtype continuous_subtype_val)
          (hU₀.comap_closed hK))⁻¹) τ) := by
  let δH := OpenSubgroup.algModularChar U₀ hU₀
  let δK := OpenSubgroup.algModularChar (U₀.comap K.subtype continuous_subtype_val)
    (hU₀.comap_closed hK)
  let cH : H →* Aˣ := (Units.map (algebraMap R A : R →* A)).comp δH
  let cK : K →* Aˣ := (Units.map (algebraMap R A : R →* A)).comp δK
  have hη1 : IsOpen (((1 : H →* Rˣ)).ker : Set H) :=
    ((1 : H →* Rˣ)).ker.isOpen_of_openSubgroup (U := ⊤) fun _ _ ↦ rfl
  let α (W : Type (max v w)) [AddCommGroup W] [Module A W] :
      (Coinvariants (charTwist cH⁻¹ (compactSmoothInd K τ)) →ₗ[A] W) ≃ₗ[A]
        (Coinvariants (charTwist cK⁻¹ τ) →ₗ[A] W) :=
    ((((coinvariantsLiftEquiv (charTwist cH⁻¹ (compactSmoothInd K τ))).trans
      (charTwistIntertwiningEquiv cH (compactSmoothInd K τ) (trivial A H W)).symm).trans
        (charTwistCongrIntertwiningEquiv (MonoidHom.ext fun _ ↦ by simp [cH, δH]) _ _)).trans
      ((compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη1 W hτ).trans
        (charTwistCongrIntertwiningEquiv (MonoidHom.ext fun _ ↦ by simp [cK, δK]) _ _).symm)).trans
      ((charTwistIntertwiningEquiv cK τ (trivial A K W)).trans
        (coinvariantsLiftEquiv (charTwist cK⁻¹ τ)).symm)
  rw [show (Units.map (algebraMap R A : R →* A)).comp δH⁻¹ = cH⁻¹ from
      MonoidHom.ext fun _ ↦ by simp [cH, δH],
    show (Units.map (algebraMap R A : R →* A)).comp δK⁻¹ = cK⁻¹ from
      MonoidHom.ext fun _ ↦ by simp [cK, δK]]
  refine yonedaModuleEquiv α fun {W₁ W₂} _ _ _ _ g f ↦
    Coinvariants.hom_ext <| LinearMap.ext fun v ↦ ?_
  obtain ⟨WK, hWK⟩ := isSmooth_iff.mp hτ v
  obtain ⟨Ω, hΩ_open, hΩ_eq⟩ := isOpen_induced_iff.mp WK.isOpen
  obtain ⟨U', hU'Ω⟩ := NonarchimedeanGroup.is_nonarchimedean Ω
    (hΩ_open.mem_nhds (show (1 : K) ∈ Subtype.val ⁻¹' Ω from hΩ_eq.symm ▸ WK.one_mem))
  let U : OpenSubgroup H := U₀ ⊓ U'
  have hU : U.IsProOrderInvertible R := hU₀.mono inf_le_left
  have hv : ∀ k : K, (k : H) ∈ U → τ k v = v := fun k hk ↦
    hWK k ((SetLike.mem_coe (p := WK)).mp (hΩ_eq ▸ hU'Ω hk.2))
  simp only [α, LinearEquiv.trans_apply, LinearMap.comp_apply, coinvariantsLiftEquiv_symm_apply_mk,
    coe_charTwistIntertwiningEquiv_apply, charTwistCongrIntertwiningEquiv, LinearEquiv.coe_symm_mk]
  change (compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη1 W₂ hτ _) v =
    g ((compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη1 W₁ hτ _) v)
  rw [compactSmoothIndClosedFrobeniusEquivMod_apply U₀ hU₀ hK hη1 W₂ hτ _ v U hU (fun _ _ ↦ rfl) hv,
    compactSmoothIndClosedFrobeniusEquivMod_apply U₀ hU₀ hK hη1 W₁ hτ _ v U hU (fun _ _ ↦ rfl) hv,
    map_smul]; rfl

/-- **Coinvariant Frobenius reciprocity (unimodular `H`)**:
`(c-Ind_K^H τ)_H ≃ₗ[A] (τ ⊗ δ_K⁻¹)_K` for closed `K ≤ H` and smooth `τ`. -/
noncomputable def compactSmoothIndCoinvariantsEquiv [NonarchimedeanGroup H]
    (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    (hunim : OpenSubgroup.IsAlgUnimodular U₀ hU₀)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {τ : Representation A K V} (hτ : τ.IsSmooth) :
    Coinvariants (compactSmoothInd K τ) ≃ₗ[A]
      Coinvariants (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (OpenSubgroup.algModularChar (U₀.comap K.subtype continuous_subtype_val)
          (hU₀.comap_closed hK))⁻¹) τ) := by
  let ρ₁ := compactSmoothInd K τ
  let ρ₂ := charTwist ((Units.map (algebraMap R A : R →* A)).comp
    (OpenSubgroup.algModularChar U₀ hU₀)⁻¹) ρ₁
  have h1 := (OpenSubgroup.isAlgUnimodular_iff U₀ hU₀).mp hunim
  let m₁₂ := Coinvariants.map ρ₁ ρ₂ ⟨LinearMap.id, fun _ ↦ LinearMap.ext fun _ ↦ by simp [ρ₂, h1]⟩
  let m₂₁ := Coinvariants.map ρ₂ ρ₁ ⟨LinearMap.id, fun _ ↦ LinearMap.ext fun _ ↦ by simp [ρ₂, h1]⟩
  have h21 : m₂₁ ∘ₗ m₁₂ = LinearMap.id :=
    Coinvariants.hom_ext (LinearMap.ext fun _ ↦ by simp [m₁₂, m₂₁])
  have h12 : m₁₂ ∘ₗ m₂₁ = LinearMap.id :=
    Coinvariants.hom_ext (LinearMap.ext fun _ ↦ by simp [m₁₂, m₂₁])
  let e₁₂ : Coinvariants ρ₁ ≃ₗ[A] Coinvariants ρ₂ :=
    { __ := m₁₂, invFun := m₂₁
      left_inv := LinearMap.ext_iff.1 h21, right_inv := LinearMap.ext_iff.1 h12 }
  exact e₁₂.trans (compactSmoothIndCoinvariantsEquivMod U₀ hU₀ hK hτ)
end CoinvariantReciprocity
end Representation

/-! ### 4. Domain-authentic `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` -/
section PermFin3Witness
/-- Positive `[Nontrivial]` witness on `S₃ = Equiv.Perm (Fin 3)` (discrete topology) over `ℚ`
with closed subgroup `A₃ = Equiv.Perm.sign.ker`: `Rep.Smooth ℚ S₃` has `EnoughProjectives`,
`rightRegularCcObj ℚ S₃` is projective, `compactSmoothIndFunctor A₃` preserves projectives,
higher-degree Frobenius reciprocity transports a nonzero degree-`0` `Ext` class while higher
`Ext` vanishes on projectives, and `Coinvariants (c-Ind_{A₃}^{S₃} ℚ_triv)` is nontrivial. -/
theorem permFin3_frobeniusExt_witness_rat :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    have : IsTopologicalGroup (Equiv.Perm (Fin 3)) := ⟨⟩
    have : NonarchimedeanGroup (Equiv.Perm (Fin 3)) := ⟨fun _ hU ↦
      ⟨⟨⊥, isOpen_discrete _⟩, fun _ hx ↦ (Subgroup.mem_bot.mp hx) ▸ mem_of_mem_nhds hU⟩⟩
    have : FirstCountableTopology (Equiv.Perm (Fin 3)) := inferInstance
    have : LocallyCompactSpace (Equiv.Perm (Fin 3)) := inferInstance
    let K : Subgroup (Equiv.Perm (Fin 3)) := (Equiv.Perm.sign (α := Fin 3)).ker
    ∃ (hU₀ : (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))).IsProOrderInvertible ℚ)
      (hunim : OpenSubgroup.IsAlgUnimodular (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))) hU₀),
      EnoughProjectives (Rep.Smooth.{0, 0, 0} ℚ (Equiv.Perm (Fin 3))) ∧
      Projective (Rep.Smooth.rightRegularCcObj ℚ (Equiv.Perm (Fin 3))) ∧
      (Rep.Smooth.compactSmoothIndFunctor.{0, 0, 0} (A := ℚ) K).PreservesProjectiveObjects ∧
      (have := Rep.Smooth.hasExt_repSmooth.{0, 0, 0, 0} (A := ℚ)
         (U₀ := (⊤ : OpenSubgroup (Equiv.Perm (Fin 3)))) hU₀
       have : FirstCountableTopology K := Topology.IsInducing.subtypeVal.firstCountableTopology
       have := Rep.Smooth.hasExt_repSmooth.{0, 0, 0, 0} (A := ℚ)
         (hU₀.comap_closed (K := K) (isClosed_discrete _))
       (∀ (Y : Rep.Smooth.{0, 0, 0} ℚ (Equiv.Perm (Fin 3))) (k : ℕ),
         Subsingleton (Abelian.Ext.{0}
           (Rep.Smooth.rightRegularCcObj ℚ (Equiv.Perm (Fin 3))) Y (k + 1))) ∧
       ∃ e : Abelian.Ext.{0}
           ((Rep.Smooth.compactSmoothIndFunctor.{0, 0, 0} (A := ℚ) K).obj
             ⟨Rep.of (Representation.trivial ℚ K ℚ), Representation.isSmooth_trivial⟩)
           (Rep.Smooth.trivialCharTwistObj (A := ℚ) (1 : Equiv.Perm (Fin 3) →* ℚˣ)
             (isOpen_discrete _) ℚ) 0,
         Rep.Smooth.compactSmoothIndClosedFrobeniusExtEquiv.{0, 0, 0, 0} (A := ℚ)
           (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))) hU₀ hunim (isClosed_discrete _)
           (isOpen_discrete _) ℚ ⟨Rep.of (Representation.trivial ℚ K ℚ),
             Representation.isSmooth_trivial⟩ 0 e ≠ 0) ∧
      Nontrivial (Representation.Coinvariants
        (Representation.compactSmoothInd K (Representation.trivial ℚ K ℚ))) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have : IsTopologicalGroup (Equiv.Perm (Fin 3)) := ⟨⟩
  have : NonarchimedeanGroup (Equiv.Perm (Fin 3)) := ⟨fun _ hU ↦
    ⟨⟨⊥, isOpen_discrete _⟩, fun _ hx ↦ (Subgroup.mem_bot.mp hx) ▸ mem_of_mem_nhds hU⟩⟩
  have : FirstCountableTopology (Equiv.Perm (Fin 3)) := inferInstance
  have : LocallyCompactSpace (Equiv.Perm (Fin 3)) := inferInstance; dsimp only
  have hU₀ := OpenSubgroup.isProOrderInvertible_of_charZero ℚ
    (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))) (Set.toFinite _).isCompact
  have hunim := OpenSubgroup.isAlgUnimodular_of_discreteTopology ⊤ hU₀
  set K : Subgroup (Equiv.Perm (Fin 3)) := (Equiv.Perm.sign (α := Fin 3)).ker
  have hK : IsClosed (K : Set (Equiv.Perm (Fin 3))) := isClosed_discrete _
  set U₀K := (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))).comap K.subtype continuous_subtype_val
  have hunimK : OpenSubgroup.algModularChar U₀K (hU₀.comap_closed hK) = 1 :=
    (OpenSubgroup.isAlgUnimodular_iff _ _).mp
      (OpenSubgroup.isAlgUnimodular_of_discreteTopology U₀K (hU₀.comap_closed hK))
  refine ⟨hU₀, hunim, Rep.Smooth.enoughProjectives_repSmooth hU₀,
    Rep.Smooth.projective_rightRegularCc hU₀,
    Rep.Smooth.preservesProjectiveObjects_compactSmoothIndFunctor hU₀ hK, ?_, ?_⟩
  · have := Rep.Smooth.hasExt_repSmooth.{0, 0, 0, 0} (A := ℚ) hU₀
    have : FirstCountableTopology K := Topology.IsInducing.subtypeVal.firstCountableTopology
    have := Rep.Smooth.hasExt_repSmooth.{0, 0, 0, 0} (A := ℚ) (hU₀.comap_closed hK)
    let τK : Rep.Smooth.{0, 0, 0} ℚ K :=
      ⟨Rep.of (Representation.trivial ℚ K ℚ), Representation.isSmooth_trivial⟩
    have hη1 : IsOpen (((1 : Equiv.Perm (Fin 3) →* ℚˣ)).ker : Set (Equiv.Perm (Fin 3))) :=
      isOpen_discrete _
    let YK := Rep.Smooth.algModCharTwistClosedObj.{0, 0, 0, 0} (A := ℚ) ⊤ hU₀ hK hη1 ℚ
    let ℓ : τK ⟶ YK := ObjectProperty.homMk <| Rep.ofHom
      { toLinearMap := LinearMap.id
        isIntertwining' := fun k ↦ LinearMap.ext fun (q : ℚ) ↦ by
          change Representation.trivial ℚ K ℚ k q =
            Representation.charTwist
              ((Units.map (algebraMap ℚ ℚ : ℚ →* ℚ)).comp
                (OpenSubgroup.algModularChar U₀K (hU₀.comap_closed hK) *
                  (1 : Equiv.Perm (Fin 3) →* ℚˣ).comp K.subtype))
              (Representation.trivial ℚ K ℚ) k (LinearMap.id (R := ℚ) q)
          simp [hunimK] }
    have hℓ_ne : Abelian.Ext.mk₀ ℓ ≠ 0 := fun h0 ↦
      have h10 : (1 : ℚ) = 0 := congrArg (fun f : τK ⟶ YK ↦ f.hom.hom (1 : ℚ))
        ((Abelian.Ext.mk₀_eq_zero_iff ℓ).mp h0)
      one_ne_zero h10
    let eEqv := Rep.Smooth.compactSmoothIndClosedFrobeniusExtEquiv.{0, 0, 0, 0} (A := ℚ) ⊤ hU₀
      hunim hK hη1 ℚ τK 0
    have := Rep.Smooth.projective_rightRegularCc (A := ℚ) hU₀
    exact ⟨fun Y k ↦ Abelian.Ext.subsingleton_of_projective _ Y k,
      eEqv.symm (Abelian.Ext.mk₀ ℓ), by rw [eEqv.apply_symm_apply]; exact hℓ_ne⟩
  · let τ₀ := Representation.trivial ℚ K ℚ
    let ρ' := Representation.charTwist ((Units.map (algebraMap ℚ ℚ : ℚ →* ℚ)).comp
      (OpenSubgroup.algModularChar U₀K (hU₀.comap_closed hK))⁻¹) τ₀
    let eCoinv := Representation.compactSmoothIndCoinvariantsEquiv ⊤ hU₀ hunim hK
      (τ := τ₀) Representation.isSmooth_trivial
    let ev := Representation.Coinvariants.lift ρ' LinearMap.id fun k ↦ LinearMap.ext fun (q : ℚ) ↦
      by simp [ρ', τ₀, hunimK]
    refine nontrivial_iff.mpr ⟨eCoinv.symm (Representation.Coinvariants.mk ρ' (0 : ℚ)),
      eCoinv.symm (Representation.Coinvariants.mk ρ' (1 : ℚ)), fun h ↦ ?_⟩
    have h01 := congrArg ev (eCoinv.symm.injective h); simp [ev] at h01
end PermFin3Witness
