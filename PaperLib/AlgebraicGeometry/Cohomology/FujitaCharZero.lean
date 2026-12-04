module

public import PaperLib.AlgebraicGeometry.Cohomology.FujitaDevissage

import PaperLib.AlgebraicGeometry.Cohomology.ClosedProjIso
import PaperLib.AlgebraicGeometry.Cohomology.FrobeniusVandermonde
import PaperLib.AlgebraicGeometry.Cohomology.GradedNoetherNorm
import PaperLib.AlgebraicGeometry.Cohomology.LineBundleSpread
import PaperLib.AlgebraicGeometry.Cohomology.ProjCyclicStep
import PaperLib.AlgebraicGeometry.Cohomology.ProjFrobeniusFactor
import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveSerreVanishing
import PaperLib.AlgebraicGeometry.Cohomology.SpreadConductor
import PaperLib.AlgebraicGeometry.Cohomology.SubringSpreadOut
import PaperLib.AlgebraicGeometry.Endomorphism.AxGrothendieck.Jacobson
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat

/-!
# Characteristic-Zero Fujita Vanishing Theorem

This module proves Fujita's vanishing theorem for globally generated line bundles over any field
`k` of characteristic zero (`AlgebraicGeometry.fujita_vanishing_globallyGenerated_of_charZero`).

The proof proceeds in four stages:
1. Lifting and flatness helpers over finitely generated `ℤ`-subrings `R ⊆ K`, including flatness
   of affine sections of an invertible sheaf on a flat `R`-scheme.
2. **Uniform Fujita vanishing (`UFV`)** by strong induction on `s ≥ dim (K[X] / L_K)`:
   - Base cases `L_K = ⊤` and `s ≤ 1` via homogeneous Noether normalization and weighted
     Cayley–Hamilton (`ClosedProjIso`).
   - Prime step `s ≥ 2` via spread-out graded Frobenius retractions (`SpreadConductor` and
     `ProjFrobeniusFactor`).
   - General step `s ≥ 2` via homogeneous cyclic chains (`GradedNoetherNorm`, `SubringSpreadOut`,
     and `ProjCyclicStep`).
3. **Generic-fiber descent** (`fujita_vanishing_proj_of_isPrime`): spread out `G`, pass to a flat
   integral model `Proj P₃ ↘ Spec R₃`, reduce modulo a maximal ideal `𝔪` of `R₃` with finite
   residue field `R₃ ⧸ 𝔪`, invoke the uniform prime-characteristic bound, and descend back to `K`
   via `FrobeniusVandermonde.subsingleton_cohomology_pullback_of_fiber_subsingleton`.
4. **Noetherian devissage** (`fujita_vanishing_globallyGenerated_of_charZero`): reduce from a
   proper `k`-scheme `X` with ample `A` and coherent `M` to integral projective subschemes
   `Y ≅ Proj P` and apply descending cohomological induction from `n + 1` down to `1`.

## Main declarations

* `AlgebraicGeometry.fujita_vanishing_proj_of_isPrime`
* `AlgebraicGeometry.fujita_vanishing_globallyGenerated_of_charZero`
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open AlgebraicGeometry.Scheme.Modules (sectionsBasePresheafFunctor sectionsBaseModule)

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### 1. Graded Polynomial Maps, Subring Lifting, and Flatness of Invertible Sections -/

section Helpers

attribute [local instance] MvPolynomial.gradedAlgebra

private def mvPolyGradedMap {A B : Type u} [CommRing A] [CommRing B] {N : ℕ} (φ : A →+* B) :
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B where
  toRingHom := MvPolynomial.map φ
  map_mem {_ _} hp := MvPolynomial.IsHomogeneous.map hp φ

private lemma mvPolyGradedMap_toRingHom {A B : Type u} [CommRing A] [CommRing B] {N : ℕ}
    (φ : A →+* B) : (mvPolyGradedMap (N := N) φ).toRingHom = MvPolynomial.map φ :=
  rfl

private lemma homogeneousIdeal_map_toIdeal {A B : Type u} [CommRing A] [CommRing B] {N : ℕ}
    (φ : A →+* B) (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) :
    (I.map (mvPolyGradedMap φ)).toIdeal = I.toIdeal.map (MvPolynomial.map φ) :=
  rfl

private lemma ideal_map_mvPoly_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {N : ℕ} (φ : A →+* B) (ψ : B →+* C) (I : Ideal (MvPolynomial (Fin (N + 1)) A)) :
    (I.map (MvPolynomial.map φ)).map (MvPolynomial.map ψ) =
      I.map (MvPolynomial.map (ψ.comp φ)) := by
  rw [Ideal.map_map]
  congr 1
  ext <;> simp

private lemma ideal_map_span_singleton_mvPoly {A B : Type u} [CommRing A] [CommRing B] {N : ℕ}
    (φ : A →+* B) (g : MvPolynomial (Fin (N + 1)) A) :
    (Ideal.span {g}).map (MvPolynomial.map φ) = Ideal.span {MvPolynomial.map φ g} := by
  rw [Ideal.map_span, Set.image_singleton]

private def homogeneousSpanSingleton {A : Type u} [CommRing A] {N e : ℕ}
    (g : MvPolynomial (Fin (N + 1)) A)
    (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A e) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) :=
  ⟨Ideal.span {g}, Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨e, hg⟩)⟩

private lemma exists_subring_lift_family {K : Type u} [Field K] {N : ℕ}
    (R : Subring K) [Algebra.FiniteType ℤ R] {ι : Type*} [Finite ι]
    (f : ι → MvPolynomial (Fin (N + 1)) K) :
    ∃ (R' : Subring K) (_ : R ≤ R') (_ : Algebra.FiniteType ℤ R')
      (f' : ι → MvPolynomial (Fin (N + 1)) R'),
      (∀ i, MvPolynomial.map R'.subtype (f' i) = f i) ∧
      (∀ i d, f i ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d →
        f' i ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' d) := by
  classical
  have _ := Fintype.ofFinite ι
  let S : Finset K := Finset.univ.biUnion fun i ↦ (f i).support.image (f i).coeff
  let R' : Subring K := R ⊔ Subring.closure (S : Set K)
  have hRR' : R ≤ R' := le_sup_left
  have hFT' : Algebra.FiniteType ℤ R' := finiteType_sup_closure_finset R S
  have hmem : ∀ (i : ι) (m : Fin (N + 1) →₀ ℕ), m ∈ (f i).support → (f i).coeff m ∈ R' :=
    fun i m hm ↦ (le_sup_right : Subring.closure (S : Set K) ≤ R') <| Subring.subset_closure <|
      Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image_of_mem _ hm⟩
  let f' : ι → MvPolynomial (Fin (N + 1)) R' := fun i ↦
    ∑ m ∈ (f i).support.attach,
      MvPolynomial.monomial m.1 ⟨(f i).coeff m.1, hmem i m.1 m.2⟩
  refine ⟨R', hRR', hFT', f', fun i ↦ ?_, fun i d hfi ↦ ?_⟩
  · rw [map_sum]
    trans ∑ m ∈ (f i).support, MvPolynomial.monomial m ((f i).coeff m)
    · rw [← Finset.sum_attach (f i).support fun m ↦ MvPolynomial.monomial m ((f i).coeff m)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.map_monomial]
      rfl
    · exact (MvPolynomial.as_sum (f i)).symm
  · refine Submodule.sum_mem _ fun m _ ↦ ?_
    exact MvPolynomial.isHomogeneous_monomial _ (by
      rw [Finsupp.degree_apply]
      simpa [Finsupp.weight_apply, Finsupp.sum] using hfi (MvPolynomial.mem_support_iff.mp m.2))

private lemma exists_subring_lift_mem_ideal_family {K : Type u} [Field K] {N : ℕ}
    (R : Subring K) [Algebra.FiniteType ℤ R] {ι : Type*} [Finite ι]
    (L_R : Ideal (MvPolynomial (Fin (N + 1)) R))
    (p : ι → MvPolynomial (Fin (N + 1)) R)
    (hp : ∀ i, MvPolynomial.map R.subtype (p i) ∈ L_R.map (MvPolynomial.map R.subtype)) :
    ∃ (R' : Subring K) (hRR' : R ≤ R') (_ : Algebra.FiniteType ℤ R'),
      ∀ i, MvPolynomial.map (Subring.inclusion hRR') (p i) ∈
        L_R.map (MvPolynomial.map (Subring.inclusion hRR')) := by
  classical
  have _ := Fintype.ofFinite ι
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have _ : IsNoetherianRing (MvPolynomial (Fin (N + 1)) R) := inferInstance
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian L_R
  have hL_span : L_R.map (MvPolynomial.map R.subtype) =
      Ideal.span (Set.range fun g : G ↦ MvPolynomial.map R.subtype g.1) := by
    rw [← hG, Ideal.map_span]
    congr 1
    ext x
    simp
  have hex : ∀ i : ι, ∃ c : G → MvPolynomial (Fin (N + 1)) K,
      MvPolynomial.map R.subtype (p i) =
        ∑ g : G, c g * MvPolynomial.map R.subtype g.1 := fun i ↦ by
    have hmem : MvPolynomial.map R.subtype (p i) ∈
        Ideal.span (Set.range fun g : G ↦ MvPolynomial.map R.subtype g.1) := hL_span ▸ hp i
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm.trans (by simp)⟩
  choose c hc using hex
  obtain ⟨R', hRR', hFT', c', hc'_map, _⟩ :=
    exists_subring_lift_family R (fun x : ι × G ↦ c x.1 x.2)
  refine ⟨R', hRR', hFT', fun i ↦ ?_⟩
  let ιR : R →+* R' := Subring.inclusion hRR'
  have heq : MvPolynomial.map ιR (p i) =
      ∑ g : G, c' (i, g) * MvPolynomial.map ιR g.1 := by
    apply MvPolynomial.map_injective R'.subtype Subtype.val_injective
    rw [MvPolynomial.map_map, map_sum]
    have hcomp : R'.subtype.comp ιR = R.subtype := by ext x; rfl
    rw [hcomp, hc i]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_mul, hc'_map (i, g), MvPolynomial.map_map, hcomp]
  rw [heq]
  refine Ideal.sum_mem _ fun g _ ↦ Ideal.mul_mem_left _ _ ?_
  exact Ideal.mem_map_of_mem _ (hG ▸ Ideal.subset_span g.2)

private lemma exists_subring_lift_homogeneousIdeal {K : Type u} [Field K] {N : ℕ}
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) :
    ∃ (R₀ : Subring K) (_ : Algebra.FiniteType ℤ R₀)
      (I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₀)),
      I_K.toIdeal = I₀.toIdeal.map (MvPolynomial.map R₀.subtype) := by
  classical
  have hFT_bot : Algebra.FiniteType ℤ (⊥ : Subring K) := by
    refine ⟨⟨∅, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
    obtain ⟨n, hn⟩ := Subring.mem_bot.mp x.2
    have hx : x = algebraMap ℤ (⊥ : Subring K) n := Subtype.ext (by simpa using hn.symm)
    rw [hx]
    exact Subalgebra.algebraMap_mem _ n
  obtain ⟨gs, hgs⟩ := exists_homogeneous_generators
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) I_K
  let f : Fin gs.length → MvPolynomial (Fin (N + 1)) K := fun i ↦ (gs.get i).2.1
  obtain ⟨R₀, _, hFT₀, f', hf'_map, hf'_deg⟩ := exists_subring_lift_family (⊥ : Subring K) f
  let I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₀) :=
    ⟨Ideal.span (Set.range f'), Ideal.homogeneous_span _ _ (by
      rintro _ ⟨i, rfl⟩
      exact ⟨(gs.get i).1, hf'_deg i (gs.get i).1 (gs.get i).2.2⟩)⟩
  refine ⟨R₀, hFT₀, I₀, ?_⟩
  rw [hgs, show I₀.toIdeal = Ideal.span (Set.range f') from rfl, Ideal.map_span]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨f' i, ⟨i, rfl⟩, hf'_map i⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨gs.get i, List.get_mem gs i, (hf'_map i).symm⟩

private lemma flat_sectionsBase_of_flat_of_isInvertible {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [AlgebraicGeometry.Flat (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) {W : X.Opens} (hW : IsAffineOpen W) :
    Module.Flat R (((sectionsBasePresheafFunctor R).obj L.obj).obj (op W)) := by
  have _ : L.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV L
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  have happ : (((X ↘ Spec (.of R)).appLE ⊤ W le_top)).hom.Flat :=
    Scheme.Hom.flat_appLE (X ↘ Spec (.of R)) (isAffineOpen_top _) hW le_top
  have hinv_bij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv
  have hFlatAlg : RingHom.Flat (((X.baseRingToStructurePresheaf R).app (op W)).hom) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective hinv_bij) happ
  have _ : Module.Flat R Γ(X, W) := RingHom.flat_algebraMap_iff.mp hFlatAlg
  refine Scheme.Modules.flat_sections_of_flat_stalk R L.obj hW fun x ↦ ?_
  have _ := X.isScalarTower_base_section_stalk R x
  have _ := hW.isLocalization_stalk x
  have _ : Module.Flat Γ(X, W) (X.presheaf.stalk x) :=
    IsLocalization.flat (X.presheaf.stalk x) (hW.primeIdealOf x).asIdeal.primeCompl
  have _ : Module.Flat R (X.presheaf.stalk x) := Module.Flat.trans R Γ(X, W) (X.presheaf.stalk x)
  obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible L.obj x
  exact Module.Flat.of_linearEquiv (e.restrictScalars R).symm

private lemma ringKrullDim_quotient_le_of_le {A : Type u} [CommRing A] {I J : Ideal A}
    (hIJ : I ≤ J) :
    ringKrullDim (A ⧸ J) ≤ ringKrullDim (A ⧸ I) :=
  ringKrullDim_le_of_surjective
    (Ideal.quotientMap J (RingHom.id A) (by simpa using hIJ))
    (fun y ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I a, rfl⟩)

private lemma withBot_le_sub_one_of_add_one_le {x : WithBot ℕ∞} {s : ℕ}
    (h : x + 1 ≤ (s : WithBot ℕ∞)) :
    x ≤ ((s - 1 : ℕ) : WithBot ℕ∞) := by
  cases x with
  | bot => exact bot_le
  | coe a =>
    cases a with
    | top =>
      exfalso
      have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = (⊤ : WithBot ℕ∞) := rfl
      rw [htop] at h
      exact (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top s)).not_ge h
    | coe m =>
      have hm : m + 1 ≤ s := by exact_mod_cast h
      have hms : m ≤ s - 1 := by omega
      exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hms)

private def pullbackEquivOfIso {Y Z : Scheme.{u}} (e : Y ≅ Z) : Z.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pullback e.hom) (Scheme.Modules.pullback e.inv)
    ((Scheme.Modules.pullbackId Z).symm ≪≫
      eqToIso (by rw [e.inv_hom_id]) ≪≫ (Scheme.Modules.pullbackComp e.inv e.hom).symm)
    (Scheme.Modules.pullbackComp e.hom e.inv ≪≫
      eqToIso (by rw [e.hom_inv_id]) ≪≫ Scheme.Modules.pullbackId Y)

private def pushforwardInvIsoPullback {Y Z : Scheme.{u}} (e : Y ≅ Z) :
    Scheme.Modules.pushforward e.inv ≅ Scheme.Modules.pullback e.hom :=
  Adjunction.rightAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction e.inv)
    (pullbackEquivOfIso e).symm.toAdjunction

private lemma isAffineOpen_inf_basicOpen_ulift {A : Type u} [CommRing A] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (s : Finset (ULift.{u} (Fin (N + 1)))) (hs : s.Nonempty) :
    IsAffineOpen (s.inf fun j : ULift.{u} (Fin (N + 1)) ↦
      Proj.basicOpen L.quotientGrading (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X j.down))) := by
  classical
  have hprod : ∀ t : Finset (ULift.{u} (Fin (N + 1))), t.Nonempty →
      t.inf (fun j : ULift.{u} (Fin (N + 1)) ↦
        Proj.basicOpen L.quotientGrading (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X j.down))) =
      Proj.basicOpen L.quotientGrading
        (∏ j ∈ t, Ideal.Quotient.mk L.toIdeal (MvPolynomial.X j.down)) ∧
      (∏ j ∈ t, Ideal.Quotient.mk L.toIdeal (MvPolynomial.X j.down)) ∈
        L.quotientGrading t.card := by
    intro t ht
    induction t using Finset.cons_induction with
    | empty => exact (Finset.not_nonempty_empty ht).elim
    | cons a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | htn
      · simp [L.mk_X_mem_quotientGrading a.down]
      · obtain ⟨hinf, hmem⟩ := ih htn
        rw [Finset.inf_cons, Finset.prod_cons, Finset.card_cons, hinf, Proj.basicOpen_mul]
        refine ⟨rfl, ?_⟩
        simpa [add_comm] using SetLike.mul_mem_graded (L.mk_X_mem_quotientGrading a.down) hmem
  obtain ⟨hinf, hmem⟩ := hprod s hs
  rw [hinf]
  exact Proj.isAffineOpen_basicOpen L.quotientGrading _ hmem (Finset.card_pos.mpr hs)

end Helpers

/-! ### 2. Uniform Characteristic-Independent Fujita Vanishing Bound -/

section UniformFujita

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma eq_zero_of_mem_homogeneousSubmodule_fin0 {K : Type u} [CommRing K] {m : ℕ}
    (hm : 0 < m) {c : MvPolynomial (Fin 0) K}
    (hc : c ∈ MvPolynomial.homogeneousSubmodule (Fin 0) K m) : c = 0 := by
  ext μ
  rw [show (0 : MvPolynomial (Fin 0) K).coeff μ = 0 from rfl]
  by_contra hne
  have hdeg := hc hne
  have hμ0 : μ = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
  rw [hμ0, map_zero] at hdeg
  omega

private lemma exists_mul_X0_of_mem_homogeneousSubmodule_fin1 {K : Type u} [CommRing K] {m : ℕ}
    (hm : 0 < m) {c : MvPolynomial (Fin 1) K}
    (hc : c ∈ MvPolynomial.homogeneousSubmodule (Fin 1) K m) :
    ∃ q : MvPolynomial (Fin 1) K, c = MvPolynomial.X 0 * q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨MvPolynomial.C (c.coeff (Finsupp.single 0 (k + 1))) * (MvPolynomial.X 0) ^ k, ?_⟩
  ext μ
  have hμ : μ = Finsupp.single 0 (μ 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
  have hrhs : (MvPolynomial.X 0 *
      (MvPolynomial.C (c.coeff (Finsupp.single 0 (k + 1))) * (MvPolynomial.X 0) ^ k) :
        MvPolynomial (Fin 1) K) =
      MvPolynomial.monomial (Finsupp.single 0 (k + 1)) (c.coeff (Finsupp.single 0 (k + 1))) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]
    ring
  rw [hrhs, MvPolynomial.coeff_monomial]
  by_cases heq : Finsupp.single (0 : Fin 1) (k + 1) = μ
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    by_contra hne
    have hdeg := hc hne
    have hsum : μ 0 = k + 1 := by
      have h1 : Finsupp.weight (fun _ : Fin 1 ↦ 1) μ = μ 0 := by
        rw [hμ, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
        simp
      rw [← h1]
      exact hdeg
    exact heq (by rw [← hsum, ← hμ])

private abbrev HasUniformFujitaBound {K : Type u} [Field K] {N : ℕ}
    (R : Subring K)
    (L_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) : Prop :=
  ∃ (R' : Subring K) (hRR' : R ≤ R') (_ : Algebra.FiniteType ℤ R') (M₀ : ℤ),
    let L_R' := L_R.map (mvPolyGradedMap (Subring.inclusion hRR'))
    ∀ (κ : Type u) [Field κ] [Finite κ] {p : ℕ} [Fact p.Prime] [CharP κ p]
      (φ : R' →+* κ)
      (L_κ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)),
      L_κ.toIdeal = L_R'.toIdeal.map (MvPolynomial.map φ) →
      ∀ m : ℤ, M₀ ≤ m →
        ∀ (G : InvertibleSheaf (Proj L_κ.quotientGrading)), G.IsGloballyGenerated →
          ∀ q : ℕ, 0 < q →
            Subsingleton (Cohomology (Proj.twistingSheaf L_κ.quotientGrading m ⊗ G.obj) q)

private lemma uniform_fujita_of_eq_top {K : Type u} [Field K] {N : ℕ}
    (R : Subring K) [Algebra.FiniteType ℤ R]
    (L_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (L_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (hLK : L_K.toIdeal = L_R.toIdeal.map (MvPolynomial.map R.subtype))
    (htop : L_K.toIdeal = ⊤) : HasUniformFujitaBound R L_R := by
  have h1 : MvPolynomial.map R.subtype (1 : MvPolynomial (Fin (N + 1)) R) ∈
      L_R.toIdeal.map (MvPolynomial.map R.subtype) := by
    rw [← hLK, htop]
    trivial
  obtain ⟨R', hRR', hFT', h1'⟩ := exists_subring_lift_mem_ideal_family R L_R.toIdeal
    (fun _ : Unit ↦ (1 : MvPolynomial (Fin (N + 1)) R)) (fun _ ↦ h1)
  refine ⟨R', hRR', hFT', 0, fun κ _ _ p _ _ φ L_κ hLκ m _ G _ q hq ↦ ?_⟩
  have h1κ : (1 : MvPolynomial (Fin (N + 1)) κ) ∈ L_κ.toIdeal := by
    rw [hLκ, homogeneousIdeal_map_toIdeal]
    have := Ideal.mem_map_of_mem (MvPolynomial.map φ) (h1' ())
    simpa only [map_one] using this
  have hκ_top : L_κ.toIdeal = ⊤ := Ideal.eq_top_of_isUnit_mem _ h1κ isUnit_one
  have _ : (Proj.twistingSheaf L_κ.quotientGrading m).IsQuasicoherent :=
    isQuasicoherent_invertibleObjFV (projQuotientTwisting L_κ m)
  have _ : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G
  exact subsingleton_cohomology_proj_of_isEmpty L_κ (isEmpty_proj_of_eq_top L_κ hκ_top) _ hq

private lemma uniform_fujita_of_krullDim_le_one {K : Type u} [Field K] [CharZero K] {N : ℕ}
    (R : Subring K) [Algebra.FiniteType ℤ R]
    (L_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (L_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (hLK : L_K.toIdeal = L_R.toIdeal.map (MvPolynomial.map R.subtype))
    (htop : L_K.toIdeal ≠ ⊤)
    (hdim : ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ L_K.toIdeal) ≤ (1 : WithBot ℕ∞)) :
    HasUniformFujitaBound R L_R := by
  classical
  obtain ⟨s₀, _, y_K, hy_deg, _, hy_int, hy_grad, hdim_s₀⟩ :=
    exists_homogeneous_noether_normalization L_K htop
  have hs₀_le : s₀ ≤ 1 := by
    rw [hdim_s₀] at hdim
    exact_mod_cast hdim
  let PR_K := MvPolynomial (Fin s₀) K
  let S_K := MvPolynomial (Fin (N + 1)) K ⧸ L_K.toIdeal
  let φ_K : PR_K →ₐ[K] S_K := (Ideal.Quotient.mkₐ K L_K.toIdeal).comp (MvPolynomial.aeval y_K)
  let _ : Algebra PR_K S_K := φ_K.toRingHom.toAlgebra
  have _ : IsScalarTower K PR_K S_K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap K S_K r = φ_K (algebraMap K PR_K r)
    exact (φ_K.commutes r).symm
  have _ : Algebra.FiniteType PR_K S_K := by
    have _ : Algebra.FiniteType K S_K :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K L_K.toIdeal)
        Ideal.Quotient.mk_surjective
    exact Algebra.FiniteType.of_restrictScalars_finiteType K PR_K S_K
  have _ : Algebra.IsIntegral PR_K S_K := ⟨hy_int⟩
  have _ : Module.Finite PR_K S_K := Algebra.IsIntegral.finite
  have hex_P : ∀ i : Fin (N + 1), ∃ P : Polynomial PR_K, P.Monic ∧
      (∀ k ≤ P.natDegree, P.coeff k ∈ MvPolynomial.homogeneousSubmodule (Fin s₀) K
        (P.natDegree - k)) ∧
      Polynomial.aeval (Ideal.Quotient.mk L_K.toIdeal (MvPolynomial.X i)) P = 0 := fun i ↦
    exists_monic_homogeneous_aeval_eq_zero (MvPolynomial.homogeneousSubmodule (Fin s₀) K)
      L_K.quotientGrading hy_grad (L_K.mk_X_mem_quotientGrading i)
  choose P hP_mon hP_hom hP_eval using hex_P
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs₀_le with rfl | rfl
  · -- `s₀ = 0`: every `X_i` is nilpotent modulo `L_K`, so `Proj L_κ` is empty.
    have hpow : ∀ i : Fin (N + 1),
        (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) K) ^ (P i).natDegree ∈ L_K.toIdeal := by
      intro i
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
      have h0 := hP_eval i
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        (hP_mon i).coeff_natDegree, map_one, one_mul] at h0
      have hsum0 : ∑ k ∈ Finset.range (P i).natDegree,
          algebraMap PR_K S_K ((P i).coeff k) *
            (Ideal.Quotient.mk L_K.toIdeal (MvPolynomial.X i)) ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hklt : k < (P i).natDegree := Finset.mem_range.mp hk
        have hc0 : (P i).coeff k = 0 :=
          eq_zero_of_mem_homogeneousSubmodule_fin0 (by omega) (hP_hom i k hklt.le)
        rw [hc0, map_zero, zero_mul]
      rwa [hsum0, zero_add] at h0
    obtain ⟨R', hRR', hFT', hpow'⟩ := exists_subring_lift_mem_ideal_family R L_R.toIdeal
      (fun i : Fin (N + 1) ↦ (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ^ (P i).natDegree)
      (fun i ↦ by rw [← hLK, map_pow, MvPolynomial.map_X]; exact hpow i)
    refine ⟨R', hRR', hFT', 0, fun κ _ _ p _ _ φ L_κ hLκ m _ G _ q hq ↦ ?_⟩
    have hpow_κ : ∀ i : Fin (N + 1),
        ∃ d : ℕ, (Ideal.Quotient.mk L_κ.toIdeal (MvPolynomial.X i)) ^ d = 0 := fun i ↦ by
      refine ⟨(P i).natDegree, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hLκ, homogeneousIdeal_map_toIdeal]
      have := Ideal.mem_map_of_mem (MvPolynomial.map φ) (hpow' i)
      simpa only [map_pow, MvPolynomial.map_X] using this
    have _ : (Proj.twistingSheaf L_κ.quotientGrading m).IsQuasicoherent :=
      isQuasicoherent_invertibleObjFV (projQuotientTwisting L_κ m)
    have _ : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G
    exact subsingleton_cohomology_proj_of_isEmpty L_κ (isEmpty_proj_of_pow_eq_zero L_κ hpow_κ) _ hq
  · -- `s₀ = 1`: `y_K 0` divides a power of every `X_i` modulo `L_K`, so `Proj L_κ` is affine.
    have hex_r : ∀ i : Fin (N + 1), ∃ r : MvPolynomial (Fin (N + 1)) K,
        (MvPolynomial.X i) ^ (P i).natDegree - y_K 0 * r ∈ L_K.toIdeal := by
      intro i
      have hfac : ∀ k : Fin (P i).natDegree, ∃ q : MvPolynomial (Fin 1) K,
          (P i).coeff k.1 = MvPolynomial.X 0 * q := fun k ↦
        exists_mul_X0_of_mem_homogeneousSubmodule_fin1 (by omega) (hP_hom i k.1 k.2.le)
      choose q hq using hfac
      refine ⟨- ∑ k : Fin (P i).natDegree,
        MvPolynomial.aeval y_K (q k) * (MvPolynomial.X i) ^ k.1, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_mul, map_neg, map_sum,
        mul_neg, sub_neg_eq_add]
      have h0 := hP_eval i
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        (hP_mon i).coeff_natDegree, map_one, one_mul] at h0
      rw [add_comm (Ideal.Quotient.mk L_K.toIdeal (MvPolynomial.X i) ^ (P i).natDegree),
        ← h0, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change Ideal.Quotient.mk L_K.toIdeal (y_K 0) *
          Ideal.Quotient.mk L_K.toIdeal (MvPolynomial.aeval y_K (q k) * (MvPolynomial.X i) ^ k.1) =
        Ideal.Quotient.mk L_K.toIdeal (MvPolynomial.aeval y_K ((P i).coeff k.1)) *
          (Ideal.Quotient.mk L_K.toIdeal (MvPolynomial.X i)) ^ k.1
      rw [hq k, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, map_pow, mul_assoc]
    choose r_K hr_K using hex_r
    let fam : Option (Fin (N + 1)) → MvPolynomial (Fin (N + 1)) K
      | none => y_K 0
      | some i => r_K i
    obtain ⟨R₁, hR_R₁, hFT₁, fam₁, hfam₁_map, hfam₁_deg⟩ := exists_subring_lift_family R fam
    let y₁ := fam₁ none
    let r₁ : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R₁ := fun i ↦ fam₁ (some i)
    have hy₁_deg : y₁ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₁ 1 :=
      hfam₁_deg none 1 (hy_deg 0)
    let L₁ := L_R.map (mvPolyGradedMap (Subring.inclusion hR_R₁))
    have hL₁_map : L_K.toIdeal = L₁.toIdeal.map (MvPolynomial.map R₁.subtype) := by
      rw [hLK, homogeneousIdeal_map_toIdeal, ideal_map_mvPoly_comp]
      rfl
    obtain ⟨R', hR₁_R', hFT', hrel'⟩ := exists_subring_lift_mem_ideal_family R₁ L₁.toIdeal
      (fun i : Fin (N + 1) ↦ (MvPolynomial.X i) ^ (P i).natDegree - y₁ * r₁ i)
      (fun i ↦ by
        rw [← hL₁_map, map_sub, map_pow, MvPolynomial.map_X, map_mul, hfam₁_map none,
          hfam₁_map (some i)]
        exact hr_K i)
    refine ⟨R', hR_R₁.trans hR₁_R', hFT', 0, fun κ _ _ p _ _ φ L_κ hLκ m _ G _ q hq ↦ ?_⟩
    let ι₁' : R₁ →+* R' := Subring.inclusion hR₁_R'
    let φ₁ : R₁ →+* κ := φ.comp ι₁'
    let y_κ := MvPolynomial.map φ₁ y₁
    have hy_κ : y_κ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ 1 :=
      MvPolynomial.IsHomogeneous.map hy₁_deg φ₁
    have hLκ₁ : L_κ.toIdeal = (L₁.toIdeal.map (MvPolynomial.map ι₁')).map (MvPolynomial.map φ) := by
      rw [hLκ, homogeneousIdeal_map_toIdeal, homogeneousIdeal_map_toIdeal, ideal_map_mvPoly_comp,
        ideal_map_mvPoly_comp, ideal_map_mvPoly_comp]
      rfl
    have hpow_κ : ∀ i : Fin (N + 1),
        ∃ (d : ℕ) (r : MvPolynomial (Fin (N + 1)) κ ⧸ L_κ.toIdeal),
          (Ideal.Quotient.mk L_κ.toIdeal (MvPolynomial.X i)) ^ d =
            Ideal.Quotient.mk L_κ.toIdeal y_κ * r := fun i ↦ by
      refine ⟨(P i).natDegree, Ideal.Quotient.mk L_κ.toIdeal (MvPolynomial.map φ₁ (r₁ i)), ?_⟩
      rw [← sub_eq_zero, ← map_pow, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hLκ₁]
      have hmem := Ideal.mem_map_of_mem (MvPolynomial.map φ) (hrel' i)
      simpa only [map_sub, map_pow, MvPolynomial.map_X, map_mul, MvPolynomial.map_map] using hmem
    have _ : (Proj.twistingSheaf L_κ.quotientGrading m).IsQuasicoherent :=
      isQuasicoherent_invertibleObjFV (projQuotientTwisting L_κ m)
    have _ : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G
    exact subsingleton_cohomology_proj_of_pow_mem_span L_κ y_κ hy_κ hpow_κ _ hq

private theorem exists_uniform_fujita_bound_of_krullDim_le
    {K : Type u} [Field K] [CharZero K] {N : ℕ} (s : ℕ) :
    ∀ (R : Subring K) [Algebra.FiniteType ℤ R]
      (L_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
      (L_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)),
      L_K.toIdeal = L_R.toIdeal.map (MvPolynomial.map R.subtype) →
      ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ L_K.toIdeal) ≤ (s : WithBot ℕ∞) →
      HasUniformFujitaBound R L_R := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro R _ L_R L_K hLK hdim
    by_cases htop : L_K.toIdeal = ⊤
    · exact uniform_fujita_of_eq_top R L_R L_K hLK htop
    rcases le_or_gt s 1 with hs1 | hs2
    · exact uniform_fujita_of_krullDim_le_one R L_R L_K hLK htop
        (hdim.trans (by exact_mod_cast hs1))
    -- Prime subcase for `s ≥ 2`: reduce to `ih` on `P ⊔ ⟨g⟩` via spread-out Frobenius retraction.
    have hprime : ∀ (R_P : Subring K) [Algebra.FiniteType ℤ R_P]
        (P_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R_P))
        (P_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)),
        P_K.toIdeal.IsPrime →
        P_K.toIdeal = P_R.toIdeal.map (MvPolynomial.map R_P.subtype) →
        ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ P_K.toIdeal) ≤ (s : WithBot ℕ∞) →
        HasUniformFujitaBound R_P P_R := by
      intro R_P _ P_R P_K hP_prime hPK hdim_P
      obtain ⟨s_P, _, _, _, _, _, _, hdim_sP⟩ :=
        exists_homogeneous_noether_normalization P_K (Ideal.IsPrime.ne_top hP_prime)
      have hsP_le : s_P ≤ s := by
        rw [hdim_sP] at hdim_P
        exact_mod_cast hdim_P
      rcases lt_or_eq_of_le hsP_le with hsP_lt | rfl
      · exact ih s_P hsP_lt R_P P_R P_K hPK (by rw [hdim_sP])
      have hs_eq : s_P = (s_P - 1) + 1 := by omega
      have hdim_succ : ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ P_K.toIdeal) =
          (((s_P - 1) + 1 : ℕ) : WithBot ℕ∞) := by
        rw [hdim_sP]; exact_mod_cast hs_eq
      obtain ⟨R₁, hR₁_le, hFT₁, D₀, g₁, hg₁_deg, hg₁_not, hspec₁⟩ :=
        exists_subring_spreadOut_frobenius_retraction R_P P_R P_K hPK.symm hdim_succ
      let ι₁ : R_P →+* R₁ := Subring.inclusion hR₁_le
      let P₁ := P_R.map (mvPolyGradedMap ι₁)
      let L'₁ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₁) :=
        P₁ ⊔ homogeneousSpanSingleton g₁ hg₁_deg
      let g_K := MvPolynomial.map R₁.subtype g₁
      let L'_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) :=
        P_K ⊔ homogeneousSpanSingleton g_K (MvPolynomial.IsHomogeneous.map hg₁_deg R₁.subtype)
      have hL'_map : L'_K.toIdeal = L'₁.toIdeal.map (MvPolynomial.map R₁.subtype) := by
        change P_K.toIdeal ⊔ Ideal.span {g_K} =
          (P₁.toIdeal ⊔ Ideal.span {g₁}).map (MvPolynomial.map R₁.subtype)
        rw [Ideal.map_sup, ideal_map_span_singleton_mvPoly, homogeneousIdeal_map_toIdeal,
          ideal_map_mvPoly_comp, hPK]
        rfl
      have hdim_L' : ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ L'_K.toIdeal) ≤
          ((s_P - 1 : ℕ) : WithBot ℕ∞) :=
        ringKrullDim_quotient_sup_singleton_le P_K hg₁_not hdim_succ.le
      obtain ⟨R₂, hR₁₂, hFT₂, M_Z, hZ⟩ :=
        ih (s_P - 1) (by omega) R₁ L'₁ L'_K hL'_map hdim_L'
      refine ⟨R₂, hR₁_le.trans hR₁₂, hFT₂, max M_Z (2 * (D₀ : ℤ) + 1),
        fun κ _ _ p _ _ φ P_κ hPκ ↦ ?_⟩
      let ι₁₂ : R₁ →+* R₂ := Subring.inclusion hR₁₂
      let φ₁ : R₁ →+* κ := φ.comp ι₁₂
      let g_κ := MvPolynomial.map φ₁ g₁
      have hPκ₁ : P_κ.toIdeal = P₁.toIdeal.map (MvPolynomial.map φ₁) := by
        rw [hPκ, homogeneousIdeal_map_toIdeal, homogeneousIdeal_map_toIdeal,
          ideal_map_mvPoly_comp, ideal_map_mvPoly_comp]
        rfl
      obtain ⟨hcolon, Λ, hΛ_one, hΛ_mul, hΛ_grad⟩ := hspec₁ κ φ₁ P_κ hPκ₁
      let L'_κ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ) :=
        P_κ ⊔ homogeneousSpanSingleton g_κ (MvPolynomial.IsHomogeneous.map hg₁_deg φ₁)
      have hL'_κ_eq : L'_κ.toIdeal =
          (L'₁.map (mvPolyGradedMap ι₁₂)).toIdeal.map (MvPolynomial.map φ) := by
        change P_κ.toIdeal ⊔ Ideal.span {g_κ} = _
        rw [homogeneousIdeal_map_toIdeal, ideal_map_mvPoly_comp]
        change P_κ.toIdeal ⊔ Ideal.span {g_κ} =
          (P₁.toIdeal ⊔ Ideal.span {g₁}).map (MvPolynomial.map φ₁)
        rw [Ideal.map_sup, ideal_map_span_singleton_mvPoly, hPκ₁]
      exact fujita_vanishing_of_graded_frobenius_retraction
        (le_sup_left : P_κ ≤ L'_κ) (MvPolynomial.IsHomogeneous.map hg₁_deg φ₁) rfl hcolon
        Λ hΛ_one hΛ_mul hΛ_grad M_Z (hZ κ φ L'_κ hL'_κ_eq)
    -- General case for `s ≥ 2`: induct on the length `t` of a homogeneous cyclic chain.
    have hchain : ∀ (t : ℕ) (R_t : Subring K) [Algebra.FiniteType ℤ R_t]
        (L_Rt : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R_t))
        (Ls : Fin (t + 1) → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
        (es : Fin t → ℕ) (g : Fin t → MvPolynomial (Fin (N + 1)) K)
        (Cs : Fin t → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)),
        (Ls 0).toIdeal = L_Rt.toIdeal.map (MvPolynomial.map R_t.subtype) →
        Ls (Fin.last t) = ⊤ →
        (∀ k : Fin t, g k ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (es k)) →
        (∀ k : Fin t, (Ls k.succ).toIdeal = (Ls k.castSucc).toIdeal ⊔ Ideal.span {g k}) →
        (∀ k : Fin t, (Cs k).toIdeal = (Ls k.castSucc).toIdeal.colon (Ideal.span {g k})) →
        (∀ k : Fin t,
          ((Cs k).toIdeal.IsPrime ∧
            ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ (Cs k).toIdeal) ≤ (s : WithBot ℕ∞)) ∨
          ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ (Cs k).toIdeal) ≤
            ((s - 1 : ℕ) : WithBot ℕ∞)) →
        HasUniformFujitaBound R_t L_Rt := by
      intro t
      induction t with
      | zero =>
        intro R_t _ L_Rt Ls _ _ _ hL0 hLt _ _ _ _
        exact uniform_fujita_of_eq_top R_t L_Rt (Ls 0) hL0
          (by rw [show (0 : Fin 1) = Fin.last 0 from rfl, hLt]; rfl)
      | succ t iht =>
        intro R_t _ L_Rt Ls es g Cs hL0 hLt hg_deg hLsucc hCcol hCprop
        obtain ⟨R₁, hR₁_le, hFT₁, g₁, hg₁_deg, hg₁_map, C₁, hC₁_map, _, hcolon₁⟩ :=
          exists_subring_spreadOut_cyclic_step R_t L_Rt (g 0) (hg_deg 0) (Cs 0)
            (by rw [← hL0]; exact hCcol 0)
        let ι₁ : R_t →+* R₁ := Subring.inclusion hR₁_le
        let L₁ := L_Rt.map (mvPolyGradedMap ι₁)
        let L'₁ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₁) :=
          L₁ ⊔ homogeneousSpanSingleton g₁ hg₁_deg
        have hC_bound : HasUniformFujitaBound R₁ C₁ := by
          rcases hCprop 0 with ⟨hCp, hCd⟩ | hCd
          · exact hprime R₁ C₁ (Cs 0) hCp hC₁_map.symm hCd
          · exact ih (s - 1) (by omega) R₁ C₁ (Cs 0) hC₁_map.symm hCd
        obtain ⟨R_C, hR₁C, hFT_C, M_C, hvan_C⟩ := hC_bound
        let ι₁C : R₁ →+* R_C := Subring.inclusion hR₁C
        let L'₁_C := L'₁.map (mvPolyGradedMap ι₁C)
        have hL'₁_map : (Ls (0 : Fin (t + 1)).succ).toIdeal =
            L'₁_C.toIdeal.map (MvPolynomial.map R_C.subtype) := by
          rw [hLsucc 0, homogeneousIdeal_map_toIdeal, ideal_map_mvPoly_comp]
          change (Ls 0).toIdeal ⊔ Ideal.span {g 0} =
            (L₁.toIdeal ⊔ Ideal.span {g₁}).map (MvPolynomial.map R₁.subtype)
          rw [Ideal.map_sup, ideal_map_span_singleton_mvPoly, hg₁_map,
            homogeneousIdeal_map_toIdeal, ideal_map_mvPoly_comp, hL0]
          rfl
        obtain ⟨R_f, hRCf, hFT_f, M_next, hvan_next⟩ := iht R_C L'₁_C
          (fun k ↦ Ls k.succ) (fun k ↦ es k.succ) (fun k ↦ g k.succ) (fun k ↦ Cs k.succ)
          hL'₁_map (by simpa [Fin.succ_last] using hLt)
          (fun k ↦ hg_deg k.succ) (fun k ↦ hLsucc k.succ) (fun k ↦ hCcol k.succ)
          (fun k ↦ hCprop k.succ)
        refine ⟨R_f, hR₁_le.trans (hR₁C.trans hRCf), hFT_f, max M_next (M_C + (es 0 : ℤ)),
          fun κ _ _ p _ _ φ L_κ hLκ m hm G hG q hq ↦ ?_⟩
        let ιCf : R_C →+* R_f := Subring.inclusion hRCf
        let φ_C : R_C →+* κ := φ.comp ιCf
        let φ₁ : R₁ →+* κ := φ_C.comp ι₁C
        let g_κ := MvPolynomial.map φ₁ g₁
        let C_κ := C₁.map (mvPolyGradedMap φ₁)
        let L'_κ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ) :=
          L_κ ⊔ homogeneousSpanSingleton g_κ (MvPolynomial.IsHomogeneous.map hg₁_deg φ₁)
        have hLκ₁ : L_κ.toIdeal = L₁.toIdeal.map (MvPolynomial.map φ₁) := by
          rw [hLκ, homogeneousIdeal_map_toIdeal, homogeneousIdeal_map_toIdeal,
            ideal_map_mvPoly_comp, ideal_map_mvPoly_comp]
          rfl
        have hcolon_κ : ∀ f : MvPolynomial (Fin (N + 1)) κ,
            f * g_κ ∈ L_κ.toIdeal ↔ f ∈ C_κ.toIdeal := by
          rw [hLκ₁]
          exact hcolon₁ κ φ₁
        have hLC : L_κ ≤ C_κ := fun f hf ↦ (hcolon_κ f).mp (L_κ.toIdeal.mul_mem_right _ hf)
        have hCκ_eq : C_κ.toIdeal =
            (C₁.map (mvPolyGradedMap ι₁C)).toIdeal.map (MvPolynomial.map φ_C) := by
          rw [homogeneousIdeal_map_toIdeal, homogeneousIdeal_map_toIdeal, ideal_map_mvPoly_comp]
        have hL'κ_eq : L'_κ.toIdeal =
            (L'₁_C.map (mvPolyGradedMap ιCf)).toIdeal.map (MvPolynomial.map φ) := by
          change L_κ.toIdeal ⊔ Ideal.span {g_κ} = _
          rw [homogeneousIdeal_map_toIdeal, ideal_map_mvPoly_comp, homogeneousIdeal_map_toIdeal,
            ideal_map_mvPoly_comp]
          change L_κ.toIdeal ⊔ Ideal.span {g_κ} =
            (L₁.toIdeal ⊔ Ideal.span {g₁}).map (MvPolynomial.map φ₁)
          rw [Ideal.map_sup, ideal_map_span_singleton_mvPoly, hLκ₁]
        exact fujita_vanishing_at_deg_of_cyclic_step hLC (le_sup_left : L_κ ≤ L'_κ)
          (MvPolynomial.IsHomogeneous.map hg₁_deg φ₁) rfl hcolon_κ m q
          (fun G_C hG_C ↦ hvan_C κ φ_C C_κ hCκ_eq (m - (es 0 : ℤ))
            (by have := (le_max_right M_next (M_C + (es 0 : ℤ))).trans hm; omega) G_C hG_C q hq)
          (fun G' hG' ↦ hvan_next κ φ L'_κ hL'κ_eq m
            ((le_max_left M_next _).trans hm) G' hG' q hq)
          G hG
    obtain ⟨t, Ls, es, g, Cs, hL0, hLt, hg_deg, hLsucc, hCcol, hCprop⟩ :=
      exists_homogeneous_cyclic_chain L_K
    refine hchain t R L_R Ls es g Cs (by rw [hL0, hLK]) hLt hg_deg hLsucc hCcol fun k ↦ ?_
    rcases hCprop k with ⟨hCp, hCle⟩ | hCdim
    · exact Or.inl ⟨hCp, (ringKrullDim_quotient_le_of_le hCle).trans hdim⟩
    · exact Or.inr (withBot_le_sub_one_of_add_one_le (hCdim.trans hdim))

end UniformFujita

/-! ### 3. Generic-Fiber Descent for Prime Projective Quotients -/

section GenericFiberDescent

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Characteristic-zero Fujita vanishing on `Proj (K[X₀, …, X_N] / P)` for a homogeneous prime
`P`**: lifts `P` to a finitely generated `ℤ`-subring `R₀ ⊆ K`, obtains a characteristic-independent
vanishing threshold `M₀` across all finite-field reductions via
`exists_uniform_fujita_bound_of_krullDim_le`, spreads out each globally generated `G` over a flat
integral model `Proj P₃ ↘ Spec R₃`, and descends vanishing from a finite-residue closed fiber to
the generic fiber over `K`. -/
theorem fujita_vanishing_proj_of_isPrime {K : Type u} [Field K] [CharZero K] {N : ℕ}
    (P_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    [hP_prime : P_K.toIdeal.IsPrime] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      ∀ (G : InvertibleSheaf (Proj P_K.quotientGrading)), G.IsGloballyGenerated →
        ∀ q : ℕ, 0 < q →
          Subsingleton (Cohomology (Proj.twistingSheaf P_K.quotientGrading m ⊗ G.obj) q) := by
  classical
  obtain ⟨R₀, hFT₀, P₀, hPK₀⟩ := exists_subring_lift_homogeneousIdeal P_K
  obtain ⟨s, hs_le, _, _, _, _, _, hdim_s⟩ :=
    exists_homogeneous_noether_normalization P_K (Ideal.IsPrime.ne_top hP_prime)
  have hdim : ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ P_K.toIdeal) ≤
      ((N + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hdim_s]
    exact_mod_cast hs_le
  obtain ⟨R₁, hR₀₁, hFT₁, M₀, hUFV⟩ :=
    exists_uniform_fujita_bound_of_krullDim_le (N + 1) R₀ P₀ P_K hPK₀ hdim
  let P₁ := P₀.map (mvPolyGradedMap (Subring.inclusion hR₀₁))
  obtain ⟨a, ha0, hflat_a⟩ := exists_subring_flat_quotient R₁ P₁.toIdeal
  let R_f : Subring K := R₁ ⊔ Subring.closure {(a : K)⁻¹}
  have hR₁f : R₁ ≤ R_f := le_sup_left
  have hFT_f : Algebra.FiniteType ℤ R_f := by
    rw [show R_f = R₁ ⊔ Subring.closure (({(a : K)⁻¹} : Finset K) : Set K) by simp [R_f]]
    exact finiteType_sup_closure_finset R₁ {(a : K)⁻¹}
  let ι₁f : R₁ →+* R_f := Subring.inclusion hR₁f
  let P_f := P₁.map (mvPolyGradedMap ι₁f)
  have hflat_f : Module.Flat R_f (MvPolynomial (Fin (N + 1)) R_f ⧸ P_f.toIdeal) := hflat_a
  have hPK_f : P_K.toIdeal = P_f.toIdeal.map (MvPolynomial.map R_f.subtype) := by
    rw [hPK₀, homogeneousIdeal_map_toIdeal, ideal_map_mvPoly_comp, homogeneousIdeal_map_toIdeal,
      ideal_map_mvPoly_comp]
    rfl
  refine ⟨M₀, fun m hm G hG q hq ↦ ?_⟩
  obtain ⟨R₃, hRf₃, hFT₃, P₃, hP₃_eq, hPK₃, G₃, hG₃, ⟨isoG₃⟩⟩ :=
    exists_subring_spreadOut_globallyGenerated R_f P_f P_K hPK_f G hG
  have hflat₃ : Module.Flat R₃ (MvPolynomial (Fin (N + 1)) R₃ ⧸ P₃.toIdeal) := by
    let _ : Algebra R_f R₃ := (Subring.inclusion hRf₃).toAlgebra
    let e := (mvPolynomialQuotientBaseChangeEquiv (A := R_f) (B := R₃) P_f.toIdeal).trans
      (Ideal.quotientEquivAlgOfEq R₃ hP₃_eq.symm)
    exact Module.Flat.of_linearEquiv e.toLinearEquiv.symm
  let X₃ := Proj P₃.quotientGrading
  have _ : AlgebraicGeometry.Flat (X₃ ↘ Spec (.of R₃)) := flat_projQuotient_of_flat_quotient P₃
  have _ : IsNoetherianRing R₃ := Algebra.FiniteType.isNoetherianRing ℤ R₃
  have _ : IsLocallyNoetherian X₃ := by
    have _ : IsLocallyNoetherian (Spec (.of R₃)) := isLocallyNoetherian_Spec.mpr inferInstance
    have _ : LocallyOfFiniteType (X₃ ↘ Spec (.of R₃)) := by
      have : X₃ ↘ Spec (.of R₃) =
          projQuotientClosedImmersion P₃ ≫ (projectiveSpace R₃ N ↘ Spec (.of R₃)) :=
        (comp_over (projQuotientClosedImmersion P₃) (Spec (.of R₃))).symm
      rw [this]
      infer_instance
    exact LocallyOfFiniteType.isLocallyNoetherian (X₃ ↘ Spec (.of R₃))
  let M₃_inv : InvertibleSheaf X₃ := InvertibleSheaf.tensorProduct (projQuotientTwisting P₃ m) G₃
  let M₃ : X₃.Modules := M₃_inv.obj
  have _ : (Proj.twistingSheaf P₃.quotientGrading m).IsQuasicoherent :=
    isQuasicoherent_invertibleObjFV (projQuotientTwisting P₃ m)
  have _ : G₃.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G₃
  have _ : M₃.IsQuasicoherent := isQuasicoherent_invertibleObjFV M₃_inv
  have _ : M₃.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType M₃).mpr
      ⟨inferInstance, isFiniteType_invertibleObjFV M₃_inv⟩
  have hfin : ∀ n : ℕ, Module.Finite R₃ (Cohomology M₃ n) :=
    moduleFinite_cohomology_of_isClosedImmersion_projectiveSpace
      (projQuotientClosedImmersion P₃) M₃
  let U : ULift.{u} (Fin (N + 1)) → X₃.Opens := fun j ↦
    Proj.basicOpen P₃.quotientGrading (Ideal.Quotient.mk P₃.toIdeal (MvPolynomial.X j.down))
  have hU : ∀ t : Finset (ULift.{u} (Fin (N + 1))), t.Nonempty → IsAffineOpen (t.inf U) :=
    isAffineOpen_inf_basicOpen_ulift P₃
  have hcov : ⨆ j, U j = ⊤ := iSup_basicOpen_ulift_eq_top P₃
  have hflatU : ∀ t : Finset (ULift.{u} (Fin (N + 1))), t.Nonempty →
      Module.Flat R₃ (((sectionsBasePresheafFunctor R₃).obj M₃).obj (op (t.inf U))) :=
    fun t ht ↦ flat_sectionsBase_of_flat_of_isInvertible M₃_inv (hU t ht)
  -- Pick a maximal ideal `𝔪` of `R₃`; its residue field `κ = R₃ / 𝔪` is finite of prime char `p`.
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R₃
  let κ := R₃ ⧸ 𝔪
  let _ : Field κ := Ideal.Quotient.field 𝔪
  have _ : Finite κ := Ideal.finite_quotient_of_finiteType Int.finite_quotient_of_isMaximal 𝔪
  let p := ringChar κ
  have _ : CharP κ p := ringChar.charP κ
  have hp_ne : p ≠ 0 := by
    intro hp0
    have _ : CharZero κ := by
      have _ : CharP κ 0 := hp0 ▸ (inferInstance : CharP κ p)
      exact CharP.charP_to_charZero κ
    exact not_finite κ
  have _ : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero κ p).resolve_right hp_ne⟩
  let P_κ := P₃.map (mvPolyGradedMap (Ideal.Quotient.mk 𝔪))
  let g₀ : Proj P_κ.quotientGrading ⟶ X₃ :=
    fjProjQuotientBaseChange (Ideal.Quotient.mk 𝔪) P₃ P_κ rfl
  have H₀ : IsPullback g₀ (Proj P_κ.quotientGrading ↘ Spec (.of κ)) (X₃ ↘ Spec (.of R₃))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪))) :=
    isPullback_fjProjQuotientBaseChange (Ideal.Quotient.mk 𝔪) P₃ P_κ rfl
  let φ₁ : R₁ →+* κ := (Ideal.Quotient.mk 𝔪).comp (Subring.inclusion (hR₁f.trans hRf₃))
  have hPκ_eq : P_κ.toIdeal = P₁.toIdeal.map (MvPolynomial.map φ₁) := by
    rw [homogeneousIdeal_map_toIdeal, hP₃_eq, homogeneousIdeal_map_toIdeal,
      ideal_map_mvPoly_comp, ideal_map_mvPoly_comp]
    rfl
  have h₀ : ∀ n : ℕ, 0 < n →
      Subsingleton (Cohomology ((Scheme.Modules.pullback g₀).obj M₃) n) := by
    intro n hn
    let G_κ := (InvertibleSheaf.pullback g₀).obj G₃
    let ePull₀ : (Scheme.Modules.pullback g₀).obj M₃ ≅
        Proj.twistingSheaf P_κ.quotientGrading m ⊗ G_κ.obj :=
      (Scheme.Modules.pullback g₀).mapIso
        (InvertibleSheaf.tensorProductObjIso (projQuotientTwisting P₃ m) G₃) ≪≫
      @asIso _ _ _ _
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g₀)
          (Proj.twistingSheaf P₃.quotientGrading m) G₃.obj)
        (Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent_right g₀
          (Proj.twistingSheaf P₃.quotientGrading m) G₃.obj) ≪≫
      whiskerRightIso
        (projQuotientBaseChangePullbackTwistingSheafIso (Ideal.Quotient.mk 𝔪) P₃ P_κ rfl m)
        G_κ.obj
    exact (fujita_subsingleton_cohomology_congr ePull₀ n).mpr
      (hUFV κ φ₁ P_κ hPκ_eq m hm G_κ (hG₃.pullback g₀) n hn)
  -- Descend from the finite-residue fiber `Proj P_κ` to the generic fiber `Proj P_K`.
  let gK : Proj P_K.quotientGrading ⟶ X₃ :=
    fjProjQuotientBaseChange R₃.subtype P₃ P_K hPK₃
  have HK : IsPullback gK (Proj P_K.quotientGrading ↘ Spec (.of K)) (X₃ ↘ Spec (.of R₃))
      (Spec.map (CommRingCat.ofHom (algebraMap R₃ K))) :=
    isPullback_fjProjQuotientBaseChange R₃.subtype P₃ P_K hPK₃
  have hgen := subsingleton_cohomology_pullback_of_fiber_subsingleton M₃ U hU hcov hflatU hfin 𝔪
    H₀ h₀ (κ := K) Subtype.val_injective HK q hq
  let ePullK : (Scheme.Modules.pullback gK).obj M₃ ≅
      Proj.twistingSheaf P_K.quotientGrading m ⊗ G.obj :=
    (Scheme.Modules.pullback gK).mapIso
      (InvertibleSheaf.tensorProductObjIso (projQuotientTwisting P₃ m) G₃) ≪≫
    @asIso _ _ _ _
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback gK)
        (Proj.twistingSheaf P₃.quotientGrading m) G₃.obj)
      (Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent_right gK
        (Proj.twistingSheaf P₃.quotientGrading m) G₃.obj) ≪≫
    tensorIso
      (projQuotientBaseChangePullbackTwistingSheafIso R₃.subtype P₃ P_K hPK₃ m) isoG₃
  exact (fujita_subsingleton_cohomology_congr ePullK q).mp hgen

end GenericFiberDescent

/-! ### 4. Characteristic-Zero Fujita Vanishing on Proper Schemes -/

section CharZero

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Fujita's Vanishing Theorem in characteristic zero**: for a proper scheme `X` over a field `k`
of characteristic zero, an ample invertible sheaf `A`, and a coherent `𝒪_X`-module `M`, there
exists `m₀ : ℤ` such that `H^q(X, (M ⊗ A^{⊗ m}) ⊗ G) = 0` for all `m ≥ m₀`, every globally
generated invertible sheaf `G`, and every `q > 0`. -/
theorem fujita_vanishing_globallyGenerated_of_charZero {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (A : InvertibleSheaf X) (hA : A.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  -- Step 1: pass to a very ample power `A^{⊗ r}`
  obtain ⟨r, hr, hvr⟩ := hA.exists_forall_ge_npow_isVeryAmple k
  have hVA : (A.npow r).IsVeryAmple k := hvr r le_rfl
  refine fujita_vanishing_of_npow A M hr fun j ↦ ?_
  have _ : (A.zpow (j.1 : ℤ)).obj.IsFinitePresentation :=
    isFinitePresentation_invertibleObj (A.zpow (j.1 : ℤ))
  have _ : (M ⊗ (A.zpow (j.1 : ℤ)).obj).IsCoherent :=
    Scheme.Modules.isCoherent_tensorObj_of_left M (A.zpow (j.1 : ℤ)).obj
  have _ : IsLocallyNoetherian X := by
    have _ : IsLocallyNoetherian (Spec (.of k)) := isLocallyNoetherian_Spec.mpr inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  obtain ⟨n, iX, _, _, ⟨eIsoX⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion (R := k)).mp hVA
  let b := Pi.basisFun k (Fin (n + 1))
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 1) → k)
  let eProj := projSymmetricAlgebraIsoProjectiveSpace b
  -- Step 2: Noetherian devissage to integral closed subschemes `jY : Y ↪ X`
  refine fujita_vanishing_of_integral_step (K := k) X (A.npow r)
    (fun Y _ _ jY _ _ _ N _ ↦ ?_) _
  let AY := (InvertibleSheaf.pullback jY).obj (A.npow r)
  let iY_P : Y ⟶ projectiveSpace k n := jY ≫ iX
  let iY : Y ⟶ Proj 𝒜 := iY_P ≫ eProj.inv
  have _ : IsClosedImmersion iY_P := inferInstance
  have _ : iY_P.IsOver (Spec (.of k)) := inferInstance
  have _ : IsClosedImmersion iY := inferInstance
  have _ : iY.IsOver (Spec (.of k)) := inferInstance
  have hAY_P : LineBundleClass.mk AY =
      LineBundleClass.pullback iY_P (LineBundleClass.mk (projectiveSpaceTwistingOne k n)) := by
    have he : LineBundleClass.mk (A.npow r) =
        LineBundleClass.pullback iX (LineBundleClass.mk (projectiveSpaceTwistingOne k n)) := by
      rw [LineBundleClass.mk_eq_mk_iff.mpr ⟨eIsoX⟩, ← LineBundleClass.pullback_mk]
    dsimp only [AY, iY_P]
    rw [← LineBundleClass.pullback_mk, he, LineBundleClass.pullback_comp]
  have hAY_cl : LineBundleClass.mk AY =
      LineBundleClass.pullback iY (LineBundleClass.mk (symTwistingOne k (Fin (n + 1) → k))) := by
    dsimp only [iY, eProj]
    rw [hAY_P, projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp]
  -- Step 3: identify `Y ≅ Proj (k[X₀, …, X_n] / P)` and transfer uniform vanishing for `𝒪_Y`
  obtain ⟨P, hP_prime, eY, _, _, ⟨eO1⟩⟩ :=
    exists_iso_proj_quotientGrading_over_of_isIntegral iY_P
  obtain ⟨mO, hmO⟩ := fujita_vanishing_proj_of_isPrime (K := k) P
  have hO : ∀ q : ℕ, 0 < q →
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
        Subsingleton (Cohomology ((𝟙_ Y.Modules ⊗ (AY.zpow m).obj) ⊗ G.obj) q) := by
    intro q hq
    refine ⟨mO, fun m hm G hG ↦ ?_⟩
    have hAY_eY : LineBundleClass.mk AY =
        LineBundleClass.pullback eY.hom (LineBundleClass.mk (projQuotientTwisting P 1)) := by
      rw [hAY_P, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
      exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(ObjectProperty.ι _).mapIso eO1⟩
    have hAY_m : LineBundleClass.mk (AY.zpow m) =
        LineBundleClass.pullback eY.hom (LineBundleClass.mk (projQuotientTwisting P m)) := by
      rw [InvertibleSheaf.mk_zpow, hAY_eY, lineBundleClass_projQuotientTwisting_eq_zpow P m]
      simp only [← LineBundleClass.pullbackHom_apply, map_zpow]
    obtain ⟨eTw⟩ := LineBundleClass.mk_eq_mk_iff.mp
      (hAY_m.trans (LineBundleClass.pullback_mk eY.hom (projQuotientTwisting P m)))
    let G' := (InvertibleSheaf.pullback eY.inv).obj G
    have hG' : G'.IsGloballyGenerated := hG.pullback eY.inv
    let eG : G.obj ≅ (Scheme.Modules.pullback eY.hom).obj G'.obj :=
      ((Scheme.Modules.pullbackId Y).app G.obj).symm ≪≫
      eqToIso (congrArg (fun f ↦ (Scheme.Modules.pullback f).obj G.obj) eY.hom_inv_id.symm) ≪≫
      ((Scheme.Modules.pullbackComp eY.hom eY.inv).app G.obj).symm
    let M' := Proj.twistingSheaf P.quotientGrading m ⊗ G'.obj
    have _ : (Proj.twistingSheaf P.quotientGrading m).IsQuasicoherent :=
      isQuasicoherent_invertibleObjFV (projQuotientTwisting P m)
    have _ : G'.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G'
    let eFull : (𝟙_ Y.Modules ⊗ (AY.zpow m).obj) ⊗ G.obj ≅
        (Scheme.Modules.pushforward eY.inv).obj M' :=
      whiskerRightIso (λ_ (AY.zpow m).obj ≪≫ eTw) G.obj ≪≫
      whiskerLeftIso _ eG ≪≫
      (@asIso _ _ _ _
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback eY.hom)
          (Proj.twistingSheaf P.quotientGrading m) G'.obj)
        (Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent_right eY.hom
          (Proj.twistingSheaf P.quotientGrading m) G'.obj)).symm ≪≫
      ((pushforwardInvIsoPullback eY).app M').symm
    have _ : IsClosedImmersion eY.inv := inferInstance
    have hpush := (cohomologyPushforwardIso eY.inv M' q).addCommGroupIsoToAddEquiv.toEquiv
      |>.subsingleton_congr.mpr (hmO m hm G' hG' q hq)
    exact (fujita_subsingleton_cohomology_congr eFull q).mpr hpush
  -- Step 4: descending induction on `q` from `n + 1` down to `1`
  have hdeg : ∀ (d q : ℕ), 0 < q → n + 1 ≤ q + d →
      ∀ (Q : Y.Modules) [Q.IsCoherent],
        ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
          Subsingleton (Cohomology ((Q ⊗ (AY.zpow m).obj) ⊗ G.obj) q) := by
    intro d
    induction d with
    | zero =>
      intro q _ hq Q _
      refine ⟨0, fun m _ G _ ↦ ?_⟩
      have _ : (AY.zpow m).obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV (AY.zpow m)
      have _ : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G
      have hpush : Subsingleton (Cohomology
          ((Scheme.Modules.pushforward iY).obj ((Q ⊗ (AY.zpow m).obj) ⊗ G.obj)) q) :=
        b.subsingleton_cohomology_proj_of_card_le _ q (by simpa using hq)
      exact ((cohomologyPushforwardIso iY _ q).addCommGroupIsoToAddEquiv.toEquiv
        |>.subsingleton_congr).mp hpush
    | succ d ih =>
      intro q hq hqd Q _
      exact fujita_vanishing_at_deg_of_structureSheaf iY AY hAY_cl q
        (fun N' _ ↦ ih (q + 1) (Nat.succ_pos q) (by omega) N') (hO q hq) Q
  -- Step 5: combine bounds across `1 ≤ q ≤ n`
  choose mq hmq using fun q : Fin n ↦
    hdeg (n + 1) (q.1 + 1) (Nat.succ_pos q.1) (by omega) N
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨0, fun m _ G _ q hq ↦ ?_⟩
    have _ : (AY.zpow m).obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV (AY.zpow m)
    have _ : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G
    have hpush : Subsingleton (Cohomology
        ((Scheme.Modules.pushforward iY).obj ((N ⊗ (AY.zpow m).obj) ⊗ G.obj)) q) :=
      b.subsingleton_cohomology_proj_of_card_le _ q (by simp; omega)
    exact ((cohomologyPushforwardIso iY _ q).addCommGroupIsoToAddEquiv.toEquiv
      |>.subsingleton_congr).mp hpush
  · refine ⟨Finset.univ.sup' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ mq, fun m hm G hG q hq ↦ ?_⟩
    rcases lt_or_ge q (n + 1) with hlt | hge
    · let q' : Fin n := ⟨q - 1, by omega⟩
      have hq' : q'.1 + 1 = q := by dsimp [q']; omega
      have hle : mq q' ≤ m := (Finset.le_sup' mq (Finset.mem_univ q')).trans hm
      simpa only [hq'] using hmq q' m hle G hG
    · have _ : (AY.zpow m).obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV (AY.zpow m)
      have _ : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G
      have hpush : Subsingleton (Cohomology
          ((Scheme.Modules.pushforward iY).obj ((N ⊗ (AY.zpow m).obj) ⊗ G.obj)) q) :=
        b.subsingleton_cohomology_proj_of_card_le _ q (by simpa using hge)
      exact ((cohomologyPushforwardIso iY _ q).addCommGroupIsoToAddEquiv.toEquiv
        |>.subsingleton_congr).mp hpush

end CharZero

end

end AlgebraicGeometry
