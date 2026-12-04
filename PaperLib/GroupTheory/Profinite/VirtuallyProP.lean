/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Topology.Algebra.Group.Profinite.Completion
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# Products of Virtually Pro-$p$ Groups and Congruence Character Vanishing

This module develops reusable topological and profinite group theory for continuous homomorphisms
from arbitrary products into discrete groups, virtually pro-$p$ groups, profinite-completion
character vanishing, and infinite strictly decreasing chains of congruence subgroups with vanishing
`Hom(-, P)`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `TauCeti.IsVirtuallyProP`: predicate asserting that a topological group contains an open pro-$q$
  subgroup.
* `TauCeti.openNormalPiFinset`: open normal subgroup of `∀ i, K i` restricting to `U i` on a
  finite coordinate set `J : Finset I` and unrestricted outside `J`.
* `TauCeti.openNormalPiFinsetEquiv`: continuous multiplicative equivalence splitting
  `openNormalPiFinset J U` into the finite subproduct over `J` and the remaining coordinates.
* `TauCeti.comapRestrictHom`: restriction of `ι : Γ →* K` to `U.comap ι →* U`.

## Main results

* **Product factorization**: `MonoidHom.exists_finset_ker_of_isOpen_ker`,
  `MonoidHom.pi_eq_one_iff_forall_mulSingle_of_isOpen_ker`,
  `ContinuousMonoidHom.exists_finset_factor_through_subproduct`,
  `ContinuousMonoidHom.pi_eq_one_iff_forall_mulSingle`,
  `ContinuousMonoidHom.finite_support_nontrivial_hom_of_finite_pi_hom`.
* **Profinite completion & coprime pro-`q`**:
  `TauCeti.subsingleton_hom_iff_subsingleton_continuousMonoidHom_profiniteCompletion`,
  `TauCeti.exists_surjective_hom_iff_profiniteCompletion`,
  `TauCeti.IsProP.eq_one_of_isPGroup_of_isOpen_ker`,
  `TauCeti.IsProP.continuousMonoidHom_eq_one_of_isPGroup`,
  `TauCeti.IsProP.subsingleton_continuousMonoidHom_of_isPGroup`,
  `TauCeti.IsProP.continuousMonoidHom_zmod_eq_one_of_ne`.
* **Virtually pro-`q` permanence**: `TauCeti.IsProP.isVirtuallyProP`,
  `TauCeti.isVirtuallyProP_of_discreteTopology`,
  `TauCeti.isVirtuallyProP_iff_exists_openNormalSubgroup`,
  `TauCeti.IsVirtuallyProP.of_openSubgroup`, `TauCeti.isVirtuallyProP_congr`,
  `TauCeti.IsVirtuallyProP.prod`, `TauCeti.IsVirtuallyProP.pi`.
* **Product shrinking**: `ContinuousMonoidHom.eq_one_of_topologicalClosure_commutator_eq_top`,
  `ContinuousMonoidHom.eq_one_of_commutator_eq_top`,
  `TauCeti.prod_pi_continuousMonoidHom_eq_one_of_forall_eq_one`,
  `TauCeti.prod_pi_continuousMonoidHom_eq_one_of_isProP`,
  `TauCeti.exists_finset_openNormal_isProP_pi_subsingleton_hom`,
  `TauCeti.IsVirtuallyProP.exists_strictAnti_openNormal_isProP`,
  `TauCeti.exists_strictAnti_openNormal_prod_pi_subsingleton_hom`.
* **Congruence transfer**: `TauCeti.existsUnique_continuous_lift_of_denseRange_of_congruence`,
  `TauCeti.existsUnique_continuous_lift_openSubgroup_of_denseRange_of_congruence`,
  `TauCeti.subsingleton_hom_comap_of_denseRange_of_congruence`,
  `TauCeti.exists_strictAnti_congruence_subgroups_subsingleton_hom`,
  `TauCeti.exists_strictAnti_congruence_subgroups_subsingleton_hom_zmod`,
  `TauCeti.exists_strictAnti_congruence_subgroups_of_subsingleton_hom`.
* **Witnesses**: `TauCeti.subsingleton_continuousMonoidHom_padicInt_three_zmod_two`,
  `TauCeti.exists_nontrivial_continuousMonoidHom_padicInt_two_zmod_two`,
  `TauCeti.isVirtuallyProP_three_padicInt_prod_perm_fin_three`,
  `TauCeti.exists_nontrivial_hom_zmod_two_padicInt_three_prod_perm_fin_three`,
  `TauCeti.not_isProP_three_padicInt_prod_perm_fin_three`,
  `TauCeti.not_isVirtuallyProP_three_padicInt_two`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Ergebnisse der Mathematik und ihrer
  Grenzgebiete. 3. Folge 40, Springer-Verlag, Berlin, 2010,
  `doi:10.1007/978-3-642-01642-4`, `ISBN 978-3-642-01641-7`.
* J.-P. Serre, *Galois Cohomology*, Springer-Verlag, Berlin, 1997,
  `doi:10.1007/978-3-642-59141-9`.
* J. S. Wilson, *Profinite Groups*, London Mathematical Society Monographs, New Series 19,
  Clarendon Press, Oxford, 1998, `doi:10.1093/oso/9780198500827.001.0001`, `ISBN 0-19-850082-3`.

## Tags

profinite group, virtually pro-p group, congruence subgroup, profinite completion
-/

public section

open CategoryTheory

universe u v w

/-! ### 1. Finite-coordinate support and factorization out of topological group products -/

section ProductFactorization

variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)]

/-- An open-kernel homomorphism `φ : (∀ i, K i) →* P` vanishes on `{x | ∀ i ∈ J, x i = 1}` for
some finite subset `J : Finset I`. -/
theorem _root_.MonoidHom.exists_finset_ker_of_isOpen_ker
    {P : Type w} [Group P] (φ : (∀ i, K i) →* P) (hker : IsOpen (φ.ker : Set (∀ i, K i))) :
    ∃ J : Finset I, ∀ x : ∀ i, K i, (∀ i ∈ J, x i = 1) → x ∈ φ.ker := by
  obtain ⟨J, s, hs, hs_sub⟩ := isOpen_pi_iff.mp hker 1 φ.ker.one_mem
  refine ⟨J, fun x hx ↦ hs_sub fun i hi ↦ ?_⟩
  rw [hx i (Finset.mem_coe.mp hi)]
  exact (hs i (Finset.mem_coe.mp hi)).2

/-- An open-kernel homomorphism `φ : (∀ i, K i) →* P` is trivial iff every coordinate restriction
along `MonoidHom.mulSingle K i` is trivial. -/
theorem _root_.MonoidHom.pi_eq_one_iff_forall_mulSingle_of_isOpen_ker
    [DecidableEq I] {P : Type w} [Group P]
    (φ : (∀ i, K i) →* P) (hker : IsOpen (φ.ker : Set (∀ i, K i))) :
    φ = 1 ↔ ∀ i : I, φ.comp (MonoidHom.mulSingle K i) = 1 := by
  refine ⟨fun h i ↦ by simp [h], fun hall ↦ ?_⟩
  obtain ⟨J, hJ⟩ := φ.exists_finset_ker_of_isOpen_ker hker
  ext x
  have hsplit : x = (fun i ↦ if i ∈ J then x i else 1) * fun i ↦ if i ∈ J then 1 else x i := by
    funext i; by_cases hi : i ∈ J <;> simp [hi]
  have hleft : (fun i ↦ if i ∈ J then x i else 1) ∈ φ.ker :=
    Submonoid.pi_mem_of_mulSingle_mem_aux J _ (fun i hi ↦ by simp [hi]) fun i hi ↦ by
      simpa [hi, MonoidHom.mem_ker] using DFunLike.congr_fun (hall i) (x i)
  exact MonoidHom.mem_ker.mp (hsplit ▸ φ.ker.mul_mem hleft (hJ _ fun i hi ↦ by simp [hi]))

/-- Continuous homomorphisms from a product of topological groups to a discrete group factor
through a finite subproduct. -/
theorem _root_.ContinuousMonoidHom.exists_finset_factor_through_subproduct
    [∀ i, IsTopologicalGroup (K i)] {P : Type w} [Group P] [TopologicalSpace P] [DiscreteTopology P]
    (φ : (∀ i, K i) →ₜ* P) :
    ∃ (J : Finset I) (ψ : (∀ j : J, K j) →ₜ* P), ∀ x : ∀ i, K i, φ x = ψ (fun j ↦ x j) := by
  classical
  obtain ⟨J, hJ⟩ := φ.toMonoidHom.exists_finset_ker_of_isOpen_ker
    (φ.toMonoidHom.continuous_iff_isOpen_ker.mp φ.continuous)
  let extJ : (∀ j : J, K j) →ₜ* ∀ i, K i :=
    { toFun := fun y i ↦ if hi : i ∈ J then y ⟨i, hi⟩ else 1
      map_one' := by funext i; split_ifs <;> rfl
      map_mul' := fun y z ↦ by funext i; by_cases hi : i ∈ J <;> simp [hi]
      continuous_toFun := continuous_pi fun i ↦ by
        by_cases hi : i ∈ J
        · simpa [hi] using continuous_apply (⟨i, hi⟩ : J)
        · simpa [hi] using continuous_const }
  refine ⟨J, φ.comp extJ, fun x ↦ ?_⟩
  let y : ∀ i, K i := extJ (fun j : J ↦ x j)
  have hxy : φ (y⁻¹ * x) = 1 := MonoidHom.mem_ker.mp (hJ _ fun i hi ↦ by simp [y, extJ, hi])
  calc φ x = φ y * φ (y⁻¹ * x) := by rw [← map_mul, mul_inv_cancel_left]
    _ = φ y := by rw [hxy, mul_one]

/-- A continuous homomorphism from `∀ i, K i` to a discrete group `P` is trivial iff every
coordinate restriction `K i →* P` is trivial. -/
theorem _root_.ContinuousMonoidHom.pi_eq_one_iff_forall_mulSingle
    [DecidableEq I] [∀ i, IsTopologicalGroup (K i)] {P : Type w} [Group P] [TopologicalSpace P]
    [DiscreteTopology P] (φ : (∀ i, K i) →ₜ* P) :
    φ = 1 ↔ ∀ i : I, φ.toMonoidHom.comp (MonoidHom.mulSingle K i) = 1 := by
  have hker := φ.toMonoidHom.continuous_iff_isOpen_ker.mp φ.continuous
  refine ⟨fun h i ↦ by ext k; simpa using DFunLike.congr_fun h (Pi.mulSingle (M := K) i k),
    fun hall ↦ ContinuousMonoidHom.ext fun x ↦ DFunLike.congr_fun
      ((φ.toMonoidHom.pi_eq_one_iff_forall_mulSingle_of_isOpen_ker hker).mpr hall) x⟩

/-- If `(∀ i, K i) →ₜ* P` is finite, then only finitely many coordinates `i : I` admit a
nontrivial continuous homomorphism `K i →ₜ* P`. -/
theorem _root_.ContinuousMonoidHom.finite_support_nontrivial_hom_of_finite_pi_hom
    {P : Type w} [Group P] [TopologicalSpace P]
    (hfin : Finite ((∀ i, K i) →ₜ* P)) :
    {i : I | ∃ ψ : K i →ₜ* P, ψ ≠ 1}.Finite := by
  classical
  by_contra hinf
  have : Infinite {i : I | ∃ ψ : K i →ₜ* P, ψ ≠ 1} := Set.infinite_coe_iff.mpr hinf
  choose ψ hψ using fun i : {i : I | ∃ ψ : K i →ₜ* P, ψ ≠ 1} ↦ i.2
  let liftCoord : {i : I | ∃ ψ : K i →ₜ* P, ψ ≠ 1} → ((∀ j, K j) →ₜ* P) :=
    fun i ↦ (ψ i).comp (ContinuousMonoidHom.proj i.1)
  have hinj : Function.Injective liftCoord := fun a b hab ↦ by
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k : K a.1, ψ a k ≠ 1 := by
      by_contra! hall; exact hψ a (ContinuousMonoidHom.ext hall)
    have hval := DFunLike.congr_fun hab (Pi.mulSingle (M := K) a.1 k)
    have ha_ne_b : b.1 ≠ a.1 := fun h ↦ hne (Subtype.ext h.symm)
    change ψ a (ContinuousMonoidHom.proj a.1 (Pi.mulSingle (M := K) a.1 k)) =
      ψ b (ContinuousMonoidHom.proj b.1 (Pi.mulSingle (M := K) a.1 k)) at hval
    rw [ContinuousMonoidHom.proj_apply, ContinuousMonoidHom.proj_apply, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne ha_ne_b, map_one] at hval
    exact hk hval
  have : Infinite ((∀ j, K j) →ₜ* P) := Infinite.of_injective liftCoord hinj
  exact not_finite ((∀ j, K j) →ₜ* P)

end ProductFactorization

/-! ### 2. Profinite completion, coprime pro-$q$ vanishing, and virtually pro-$q$ groups -/

namespace TauCeti

private theorem isPGroup_multiplicative_zmod (p : ℕ) :
    IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])

section CoprimeProP

/-- For a discrete group `Γ` and a finite discrete group `Q`, `Γ` has no nontrivial homomorphisms
to `Q` if and only if its profinite completion has no nontrivial continuous homomorphisms to `Q`. -/
theorem subsingleton_hom_iff_subsingleton_continuousMonoidHom_profiniteCompletion
    {Γ : Type u} [Group Γ] {Q : Type v} [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q] :
    Subsingleton (Γ →* Q) ↔
      Subsingleton (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) →ₜ* Q) :=
  (ProfiniteCompletion.continuousMonoidHomEquiv Γ Q).subsingleton_congr.symm

/-- A discrete group `Γ` admits a surjective homomorphism onto a finite discrete group `Q` if and
only if its profinite completion admits a continuous surjective homomorphism onto `Q`. -/
theorem exists_surjective_hom_iff_profiniteCompletion
    {Γ : Type u} [Group Γ] {Q : Type v} [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q] :
    (∃ f : Γ →* Q, Function.Surjective f) ↔
      ∃ F : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) →ₜ* Q,
        Function.Surjective F := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(ProfiniteCompletion.continuousMonoidHomEquiv Γ Q).symm f,
      ProfiniteCompletion.surjective_continuousMonoidHom_of_denseRange Γ _ ?_⟩
    rw [show (fun g : Γ ↦ (ProfiniteCompletion.continuousMonoidHomEquiv Γ Q).symm f
        (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) g)) = f from
      funext (ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn Γ Q f)]
    exact hf.denseRange
  · rintro ⟨F, hF⟩
    refine ⟨ProfiniteCompletion.continuousMonoidHomEquiv Γ Q F, fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hF q
    obtain ⟨g, hg⟩ := (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of Γ)).exists_mem_open
      ((isOpen_discrete {F x}).preimage F.continuous) ⟨x, rfl⟩
    refine ⟨g, ?_⟩
    rw [ProfiniteCompletion.continuousMonoidHomEquiv_apply]
    exact hg

/-- Any open-kernel homomorphism from a pro-`q` group into a `p`-group is trivial when `q` and `p`
are coprime. -/
theorem IsProP.eq_one_of_isPGroup_of_isOpen_ker {q p : ℕ} {G : Type u} {P : Type v}
    [Group G] [TopologicalSpace G] [Group P] (hG : IsProP q G) (hP : IsPGroup p P)
    (hqp : q.Coprime p) (f : G →* P) (hker : IsOpen (f.ker : Set G)) : f = 1 := by
  have _ : Subsingleton f.range :=
    (hG.isPGroup_range f hker).subsingleton_of_coprime (hP.to_subgroup f.range) hqp
  exact MonoidHom.ext fun x ↦ congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict x) 1)

/-- Any continuous homomorphism from a pro-`q` topological group into a discrete `p`-group is
trivial when `q` and `p` are coprime. -/
theorem IsProP.continuousMonoidHom_eq_one_of_isPGroup {q p : ℕ} {G : Type u} {P : Type v}
    [Group G] [TopologicalSpace G] [ContinuousConstSMul G G] [Group P] [TopologicalSpace P]
    [DiscreteTopology P] (hG : IsProP q G) (hP : IsPGroup p P) (hqp : q.Coprime p)
    (f : G →ₜ* P) : f = 1 :=
  ContinuousMonoidHom.ext fun x ↦ DFunLike.congr_fun
    (hG.eq_one_of_isPGroup_of_isOpen_ker hP hqp f.toMonoidHom
      (f.toMonoidHom.continuous_iff_isOpen_ker.mp f.continuous)) x

/-- When `q` and `p` are coprime, continuous homomorphisms from a pro-`q` group to a discrete
`p`-group form a subsingleton. -/
theorem IsProP.subsingleton_continuousMonoidHom_of_isPGroup {q p : ℕ} {G : Type u} {P : Type v}
    [Group G] [TopologicalSpace G] [ContinuousConstSMul G G] [Group P] [TopologicalSpace P]
    [DiscreteTopology P] (hG : IsProP q G) (hP : IsPGroup p P) (hqp : q.Coprime p) :
    Subsingleton (G →ₜ* P) :=
  subsingleton_of_forall_eq 1 (hG.continuousMonoidHom_eq_one_of_isPGroup hP hqp)

/-- For distinct primes `q ≠ ℓ`, every continuous homomorphism from a pro-`q` topological group into
`Multiplicative (ZMod ℓ)` is trivial. -/
theorem IsProP.continuousMonoidHom_zmod_eq_one_of_ne {q ℓ : ℕ} [Fact q.Prime] [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]
    (hG : IsProP q G) (hne : q ≠ ℓ) (f : G →ₜ* Multiplicative (ZMod ℓ)) : f = 1 :=
  hG.continuousMonoidHom_eq_one_of_isPGroup (isPGroup_multiplicative_zmod ℓ)
    ((Nat.coprime_primes Fact.out Fact.out).mpr hne) f

end CoprimeProP

section VirtuallyProP

/-- A topological group `G` is **virtually pro-`q`** if it contains an open pro-`q` subgroup. -/
@[expose] def IsVirtuallyProP (q : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ U : OpenSubgroup G, IsProP q U.toSubgroup

/-- Definitional unfolding of `TauCeti.IsVirtuallyProP`. -/
theorem isVirtuallyProP_def (q : ℕ) (G : Type u) [Group G] [TopologicalSpace G] :
    IsVirtuallyProP q G = ∃ U : OpenSubgroup G, IsProP q U.toSubgroup := rfl

/-- A topological group `G` is virtually pro-`q` iff it admits an open pro-`q` subgroup. -/
@[simp, grind =]
theorem isVirtuallyProP_iff {q : ℕ} {G : Type u} [Group G] [TopologicalSpace G] :
    IsVirtuallyProP q G ↔ ∃ U : OpenSubgroup G, IsProP q U.toSubgroup := Iff.rfl

/-- Every pro-`q` topological group is virtually pro-`q`. -/
theorem IsProP.isVirtuallyProP {q : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsProP q G) : IsVirtuallyProP q G := ⟨⊤, hG.top⟩

/-- Every discrete topological group is virtually pro-`q` (via its open trivial subgroup `⊥`). -/
theorem isVirtuallyProP_of_discreteTopology (q : ℕ) (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] : IsVirtuallyProP q G :=
  ⟨⟨⊥, isOpen_discrete _⟩, isProP_iff_isPGroup.mpr fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- In a profinite group, `IsVirtuallyProP q G` is equivalent to the existence of an open *normal*
pro-`q` subgroup of `G`. -/
theorem isVirtuallyProP_iff_exists_openNormalSubgroup {q : ℕ} {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] :
    IsVirtuallyProP q G ↔ ∃ N : OpenNormalSubgroup G, IsProP q N.toSubgroup := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun ⟨N, hN⟩ ↦ ⟨N.toOpenSubgroup, hN⟩⟩
  have : U.toSubgroup.FiniteIndex := inferInstance
  exact ⟨{ toSubgroup := U.toSubgroup.normalCore
           isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
             (U.toSubgroup.normalCore_isClosed U.isClosed) },
    hU.mono (Subgroup.normalCore_le U.toSubgroup)⟩

/-- An open subgroup of a virtually pro-`q` profinite group is virtually pro-`q`. -/
theorem IsVirtuallyProP.of_openSubgroup {q : ℕ} {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hG : IsVirtuallyProP q G) (V : OpenSubgroup G) :
    IsVirtuallyProP q V.toSubgroup := by
  obtain ⟨U, hU⟩ := hG
  let W : OpenSubgroup V.toSubgroup := U.comap V.toSubgroup.subtype continuous_subtype_val
  have hW_eq : W.toSubgroup = (U.toSubgroup ⊓ V.toSubgroup).subgroupOf V.toSubgroup := by
    ext x; exact ⟨fun hx ↦ ⟨hx, x.2⟩, fun hx ↦ hx.1⟩
  have hpro : IsProP q (U.toSubgroup ⊓ V.toSubgroup : Subgroup G) := hU.mono inf_le_left
  rw [← Subgroup.isProP_subgroupOf_iff (inf_le_right : U.toSubgroup ⊓ V.toSubgroup ≤ V.toSubgroup),
    ← hW_eq] at hpro
  exact ⟨W, hpro⟩

private theorem isVirtuallyProP_of_equiv {q : ℕ} {A : Type u} {B : Type v}
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (f : A ≃ₜ* B) (hA : IsVirtuallyProP q A) : IsVirtuallyProP q B := by
  obtain ⟨U, hU⟩ := hA
  let V : OpenSubgroup B := U.comap f.symm.toMulEquiv.toMonoidHom f.symm.continuous
  have hmap : ∀ x : U.toSubgroup, f x.1 ∈ V.toSubgroup := fun x ↦ by
    change f.symm (f x.1) ∈ U.toSubgroup; rw [f.symm_apply_apply]; exact x.2
  exact ⟨V, hU.of_equiv
    { toFun := fun x ↦ ⟨f x.1, hmap x⟩
      invFun := fun y ↦ ⟨f.symm y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1)
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk hmap
      continuous_invFun :=
        (f.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ y.2 }⟩

/-- `IsVirtuallyProP q` is invariant under continuous multiplicative equivalences. -/
theorem isVirtuallyProP_congr {q : ℕ} {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    IsVirtuallyProP q G ↔ IsVirtuallyProP q H :=
  ⟨isVirtuallyProP_of_equiv e, isVirtuallyProP_of_equiv e.symm⟩

/-- A binary product of virtually pro-`q` groups is virtually pro-`q`. -/
theorem IsVirtuallyProP.prod {q : ℕ} {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : IsVirtuallyProP q G) (hH : IsVirtuallyProP q H) : IsVirtuallyProP q (G × H) := by
  obtain ⟨U, hU⟩ := hG; obtain ⟨V, hV⟩ := hH
  exact ⟨U.prod V, (hU.prod hV).of_equiv
    { toMulEquiv := (Subgroup.prodEquiv U.toSubgroup V.toSubgroup).symm
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }⟩

/-- A finite product of virtually pro-`q` groups is virtually pro-`q`. -/
theorem IsVirtuallyProP.pi {q : ℕ} {I : Type u} [Finite I] {K : I → Type v}
    [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)] (hK : ∀ i, IsVirtuallyProP q (K i)) :
    IsVirtuallyProP q (∀ i, K i) := by
  classical
  choose U hU using hK
  let W : OpenSubgroup (∀ i, K i) :=
    ⟨Subgroup.pi Set.univ fun i ↦ (U i).toSubgroup,
      isOpen_set_pi Set.finite_univ fun i _ ↦ (U i).isOpen⟩
  exact ⟨W, (IsProP.pi hU).of_equiv
    { toFun := fun x ↦ ⟨fun i ↦ (x i).1, fun i _ ↦ (x i).2⟩
      invFun := fun y i ↦ ⟨y.1 i, y.2 i trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun :=
        (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
      continuous_invFun := continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _ }⟩

end VirtuallyProP

/-! ### 3. Topologically perfect groups and vanishing on profinite products -/

section TopologicallyPerfect

private theorem commutator_le_ker_of_commGroup {G : Type u} {A : Type v}
    [Group G] [CommGroup A] (f : G →* A) : _root_.commutator G ≤ f.ker := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def, mul_comm (f a) (f b)]
  simp [mul_assoc]

/-- Every continuous homomorphism from a topologically perfect group into a `T1` commutative group
is trivial. -/
theorem _root_.ContinuousMonoidHom.eq_one_of_topologicalClosure_commutator_eq_top
    {G : Type u} {A : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] [TopologicalSpace A] [T1Space A]
    (hperf : (_root_.commutator G).topologicalClosure = ⊤) (f : G →ₜ* A) : f = 1 := by
  have hcl_le := (_root_.commutator G).topologicalClosure_minimal
    (commutator_le_ker_of_commGroup f.toMonoidHom) f.isClosed_ker
  rw [hperf] at hcl_le
  exact ContinuousMonoidHom.ext fun x ↦ MonoidHom.mem_ker.mp (hcl_le (Subgroup.mem_top x))

/-- Every continuous homomorphism from a perfect topological group into a commutative topological
group is trivial. -/
theorem _root_.ContinuousMonoidHom.eq_one_of_commutator_eq_top
    {G : Type u} {A : Type v} [Group G] [TopologicalSpace G] [CommGroup A] [TopologicalSpace A]
    (hperf : _root_.commutator G = ⊤) (f : G →ₜ* A) : f = 1 := by
  have hle := commutator_le_ker_of_commGroup f.toMonoidHom
  rw [hperf, top_le_iff] at hle
  exact ContinuousMonoidHom.ext fun x ↦ MonoidHom.mem_ker.mp (hle.symm ▸ Subgroup.mem_top x)

end TopologicallyPerfect

section ProductShrinking

private theorem exists_mem_notMem_of_lt {G : Type u} [Group G] [TopologicalSpace G]
    {A B : OpenNormalSubgroup G} (hlt : A < B) : ∃ x : G, x ∈ B ∧ x ∉ A := by
  by_contra! hall
  exact hlt.ne (le_antisymm hlt.le hall)

/-- Open normal product subgroup `(∏_{i ∈ J} (U i)) × (∏_{i ∉ J} K i)` inside `∀ i : I, K i`. -/
@[expose] def openNormalPiFinset {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    [∀ i, TopologicalSpace (K i)] (J : Finset I) (U : ∀ i, OpenNormalSubgroup (K i)) :
    OpenNormalSubgroup (∀ i, K i) where
  toSubgroup := Subgroup.pi (J : Set I) fun i ↦ (U i).toSubgroup
  isOpen' := isOpen_set_pi J.finite_toSet fun i _ ↦ (U i).isOpen
  isNormal' := { conj_mem := fun n hn g i hi ↦ (U i).isNormal'.conj_mem (n i) (hn i hi) (g i) }

/-- Definitional unfolding of `(openNormalPiFinset J U).toSubgroup`. -/
theorem openNormalPiFinset_def {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    [∀ i, TopologicalSpace (K i)] (J : Finset I) (U : ∀ i, OpenNormalSubgroup (K i)) :
    (openNormalPiFinset J U).toSubgroup = Subgroup.pi (J : Set I) fun i ↦ (U i).toSubgroup := rfl

/-- Membership in `openNormalPiFinset J U` checks membership in `U i` for `i ∈ J`. -/
@[simp, grind =]
theorem mem_openNormalPiFinset_iff {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    [∀ i, TopologicalSpace (K i)] {J : Finset I} {U : ∀ i, OpenNormalSubgroup (K i)}
    {x : ∀ i, K i} : x ∈ openNormalPiFinset J U ↔ ∀ i ∈ J, x i ∈ U i := by
  change x ∈ Subgroup.pi (J : Set I) (fun i ↦ (U i).toSubgroup) ↔ ∀ i ∈ J, x i ∈ U i
  simp only [Subgroup.mem_pi, Finset.mem_coe]
  rfl

/-- Canonical topological group isomorphism from
`(∀ j : J, (U j.1).toSubgroup) × (∀ j : {i : I // i ∉ J}, K j.1)` onto `openNormalPiFinset J U`. -/
@[expose] def openNormalPiFinsetEquiv {I : Type u} [DecidableEq I] {K : I → Type v}
    [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)] (J : Finset I)
    (U : ∀ i, OpenNormalSubgroup (K i)) :
    ((∀ j : J, (U j.1).toSubgroup) × (∀ j : {i : I // i ∉ J}, K j.1)) ≃ₜ*
      (openNormalPiFinset J U).toSubgroup where
  toFun p := ⟨fun i ↦ if hi : i ∈ J then (p.1 ⟨i, hi⟩).1 else p.2 ⟨i, hi⟩,
    fun i hi ↦ by simp [Finset.mem_coe.mp hi]⟩
  invFun x := (fun j ↦ ⟨x.1 j.1, x.2 j.1 j.2⟩, fun j ↦ x.1 j.1)
  left_inv p := by ext j <;> simp [j.2]
  right_inv x := by
    ext i
    by_cases hi : i ∈ J <;> simp [hi]
  map_mul' p q := by
    ext i
    by_cases hi : i ∈ J <;> simp [hi]
  continuous_toFun := (continuous_pi fun i ↦ by
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceDIte]
      exact continuous_subtype_val.comp ((continuous_apply (⟨i, hi⟩ : J)).comp continuous_fst)
    · simp only [hi, ↓reduceDIte]
      exact (continuous_apply (⟨i, hi⟩ : {j : I // j ∉ J})).comp continuous_snd).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun j : J ↦
      ((continuous_apply j.1).comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_pi fun j : {i : I // i ∉ J} ↦
        (continuous_apply j.1).comp continuous_subtype_val)

/-- Coordinate evaluation of `openNormalPiFinsetEquiv J U`. -/
@[simp, grind =]
theorem openNormalPiFinsetEquiv_apply_coe {I : Type u} [DecidableEq I] {K : I → Type v}
    [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)] (J : Finset I)
    (U : ∀ i, OpenNormalSubgroup (K i))
    (p : (∀ j : J, (U j.1).toSubgroup) × (∀ j : {i : I // i ∉ J}, K j.1)) (i : I) :
    ((openNormalPiFinsetEquiv J U p : (openNormalPiFinset J U).toSubgroup) : ∀ i, K i) i =
      if hi : i ∈ J then (p.1 ⟨i, hi⟩).1 else p.2 ⟨i, hi⟩ := rfl

private theorem top_prod_toSubgroup_eq_comap {K₀ : Type u} {K₁ : Type v}
    [Group K₀] [TopologicalSpace K₀] [Group K₁] [TopologicalSpace K₁]
    (W₁ : OpenNormalSubgroup K₁) :
    ((⊤ : OpenNormalSubgroup K₀).prod W₁).toSubgroup =
      W₁.toSubgroup.comap (MonoidHom.snd K₀ K₁) := by
  ext ⟨x₀, x₁⟩
  exact ⟨fun h ↦ (OpenNormalSubgroup.mem_prod.mp h).2,
    fun h ↦ OpenNormalSubgroup.mem_prod.mpr ⟨trivial, h⟩⟩

private theorem finiteIndex_top_prod_openNormal {K₀ : Type u} {K₁ : Type v}
    [Group K₀] [TopologicalSpace K₀] [Group K₁] [TopologicalSpace K₁]
    (W₁ : OpenNormalSubgroup K₁) [W₁.toSubgroup.FiniteIndex] :
    ((⊤ : OpenNormalSubgroup K₀).prod W₁).toSubgroup.FiniteIndex := by
  rw [top_prod_toSubgroup_eq_comap]; infer_instance

private def topProdOpenNormalEquiv {K₀ : Type u} {K₁ : Type v}
    [Group K₀] [TopologicalSpace K₀] [Group K₁] [TopologicalSpace K₁]
    (W₁ : OpenNormalSubgroup K₁) :
    (K₀ × W₁.toSubgroup) ≃ₜ* ((⊤ : OpenNormalSubgroup K₀).prod W₁).toSubgroup where
  toFun p := ⟨(p.1, p.2.1), OpenNormalSubgroup.mem_prod.mpr ⟨trivial, p.2.2⟩⟩
  invFun z := (z.1.1, ⟨z.1.2, (OpenNormalSubgroup.mem_prod.mp z.2).2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private theorem prod_continuousMonoidHom_eq_one {A : Type u} {B : Type v} {P : Type*}
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P]
    (hA : ∀ ψ : A →ₜ* P, ψ = 1) (hB : ∀ ψ : B →ₜ* P, ψ = 1) (φ : (A × B) →ₜ* P) : φ = 1 := by
  ext ⟨a, b⟩
  have hsplit : (a, b) = (a, (1 : B)) * ((1 : A), b) := by simp
  have h1 : φ (a, 1) = 1 := DFunLike.congr_fun (hA (φ.comp (ContinuousMonoidHom.inl A B))) a
  have h2 : φ (1, b) = 1 := DFunLike.congr_fun (hB (φ.comp (ContinuousMonoidHom.inr A B))) b
  change φ (a, b) = 1
  rw [hsplit, map_mul, h1, h2, mul_one]

/-- Vanishing of continuous homomorphisms on `K₀ × ∏_{i ∈ I} K_i` when `Hom_cont(K₀, P) = 1`
and each `K_i` has no nontrivial continuous homomorphisms to `P`. -/
theorem prod_pi_continuousMonoidHom_eq_one_of_forall_eq_one
    {K₀ : Type u} [Group K₀] [TopologicalSpace K₀]
    {I : Type v} {K : I → Type w} [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, IsTopologicalGroup (K i)] {P : Type*} [Group P] [TopologicalSpace P] [DiscreteTopology P]
    (hK₀ : ∀ ψ : K₀ →ₜ* P, ψ = 1) (hK : ∀ i : I, ∀ ψ : K i →ₜ* P, ψ = 1)
    (φ : (K₀ × ∀ i, K i) →ₜ* P) : φ = 1 := by
  classical
  refine prod_continuousMonoidHom_eq_one hK₀ (fun ψ ↦
    (ContinuousMonoidHom.pi_eq_one_iff_forall_mulSingle ψ).mpr fun i ↦ ?_) φ
  let emb : K i →ₜ* ∀ j, K j := ⟨MonoidHom.mulSingle K i, continuous_mulSingle i⟩
  exact MonoidHom.ext fun k ↦ DFunLike.congr_fun (hK i (ψ.comp emb)) k

/-- Specialization when each `K i` is pro-`q i` with `(q i).Coprime p` and `P` is a discrete
`p`-group. -/
theorem prod_pi_continuousMonoidHom_eq_one_of_isProP
    {p : ℕ} {K₀ : Type u} [Group K₀] [TopologicalSpace K₀]
    {I : Type v} {K : I → Type w} [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, IsTopologicalGroup (K i)] {q : I → ℕ} {P : Type*} [Group P] [TopologicalSpace P]
    [DiscreteTopology P] (hP : IsPGroup p P) (hK₀ : ∀ ψ : K₀ →ₜ* P, ψ = 1)
    (hK : ∀ i : I, IsProP (q i) (K i)) (hcop : ∀ i : I, (q i).Coprime p)
    (φ : (K₀ × ∀ i, K i) →ₜ* P) : φ = 1 :=
  prod_pi_continuousMonoidHom_eq_one_of_forall_eq_one hK₀
    (fun i ↦ (hK i).continuousMonoidHom_eq_one_of_isPGroup hP (hcop i)) φ

private theorem subsingleton_hom_prod_openNormalPiFinset
    {p : ℕ} {K₀ : Type u} [Group K₀] [TopologicalSpace K₀]
    {I : Type v} {K : I → Type w} [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, IsTopologicalGroup (K i)] {q : I → ℕ} {P : Type*} [Group P] [TopologicalSpace P]
    [DiscreteTopology P] (hP : IsPGroup p P) (hK₀ : ∀ ψ : K₀ →ₜ* P, ψ = 1)
    (J : Finset I) (U : ∀ i, OpenNormalSubgroup (K i))
    (hU : ∀ i ∈ J, IsProP (q i) (U i).toSubgroup) (hcop : ∀ i ∈ J, (q i).Coprime p)
    (hout : ∀ i ∉ J, ∀ ψ : K i →ₜ* P, ψ = 1) :
    Subsingleton
      (((⊤ : OpenNormalSubgroup K₀).prod (openNormalPiFinset J U)).toSubgroup →ₜ* P) := by
  classical
  refine subsingleton_of_forall_eq 1 fun φ ↦ ?_
  let eSplit := openNormalPiFinsetEquiv J U
  let eTop := topProdOpenNormalEquiv (K₀ := K₀) (openNormalPiFinset J U)
  let eProd :
      (K₀ × ((∀ j : J, (U j.1).toSubgroup) × (∀ j : {i : I // i ∉ J}, K j.1))) ≃ₜ*
        ((⊤ : OpenNormalSubgroup K₀).prod (openNormalPiFinset J U)).toSubgroup :=
    { toMulEquiv := ((MulEquiv.refl K₀).prodCongr eSplit.toMulEquiv).trans eTop.toMulEquiv
      continuous_toFun :=
        eTop.continuous.comp (continuous_fst.prodMk (eSplit.continuous.comp continuous_snd))
      continuous_invFun :=
        (continuous_fst.comp eTop.symm.continuous).prodMk
          (eSplit.symm.continuous.comp (continuous_snd.comp eTop.symm.continuous)) }
  let φ' : _ →ₜ* P := φ.comp ⟨eProd.toMulEquiv.toMonoidHom, eProd.continuous⟩
  have hSub : ∀ ψ : ((∀ j : J, (U j.1).toSubgroup) × (∀ j : {i : I // i ∉ J}, K j.1)) →ₜ* P,
      ψ = 1 := fun ψ ↦
    prod_pi_continuousMonoidHom_eq_one_of_forall_eq_one (fun χ ↦
      (ContinuousMonoidHom.pi_eq_one_iff_forall_mulSingle χ).mpr fun j ↦ by
        let emb : (U j.1).toSubgroup →ₜ* ∀ j' : J, (U j'.1).toSubgroup :=
          ⟨MonoidHom.mulSingle (fun j' : J ↦ (U j'.1).toSubgroup) j,
            continuous_mulSingle (A := fun j' : J ↦ (U j'.1).toSubgroup) j⟩
        exact MonoidHom.ext fun u ↦ DFunLike.congr_fun
          ((hU j.1 j.2).continuousMonoidHom_eq_one_of_isPGroup hP (hcop j.1 j.2) (χ.comp emb)) u)
      (fun j ↦ hout j.1 j.2) ψ
  have hφ' : φ' = 1 := prod_continuousMonoidHom_eq_one hK₀ hSub φ'
  ext w
  obtain ⟨z, rfl⟩ := eProd.surjective w
  exact DFunLike.congr_fun hφ' z

/-- **Profinite shrinking theorem for products of virtually pro-`q_i` groups.** If `∀ i, K i` is
topologically finitely generated, only finitely many coordinates `J : Finset I` admit a nontrivial
continuous homomorphism to the finite discrete `p`-group `P`; replacing them by open normal
pro-`q i` subgroups yields an open normal subgroup `W = ⊤ × openNormalPiFinset J U` with
`Subsingleton (W.toSubgroup →ₜ* P)`. -/
theorem exists_finset_openNormal_isProP_pi_subsingleton_hom
    {p : ℕ} {K₀ : Type u} [Group K₀] [TopologicalSpace K₀]
    {I : Type v} {K : I → Type w} [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, IsTopologicalGroup (K i)] [∀ i, CompactSpace (K i)] [∀ i, TotallyDisconnectedSpace (K i)]
    {q : I → ℕ} {P : Type*} [Group P] [Finite P] [TopologicalSpace P] [DiscreteTopology P]
    (hP : IsPGroup p P) (hfg : IsTopologicallyFinitelyGenerated (∀ i, K i))
    (hK₀ : ∀ ψ : K₀ →ₜ* P, ψ = 1) (hvirt : ∀ i : I, IsVirtuallyProP (q i) (K i))
    (hcop : ∀ i : I, (q i).Coprime p) :
    ∃ (J : Finset I) (U : ∀ i, OpenNormalSubgroup (K i)),
      (∀ i ∈ J, IsProP (q i) (U i).toSubgroup) ∧ (∀ i ∉ J, ∀ ψ : K i →ₜ* P, ψ = 1) ∧
      Subsingleton
        (((⊤ : OpenNormalSubgroup K₀).prod (openNormalPiFinset J U)).toSubgroup →ₜ* P) := by
  classical
  have := hfg.finite_monoidHom_isOpen_ker P
  have hfin_hom : Finite ((∀ i, K i) →ₜ* P) := Finite.of_injective
    (fun φ : (∀ i, K i) →ₜ* P ↦
      (⟨φ.toMonoidHom, φ.toMonoidHom.continuous_iff_isOpen_ker.mp φ.continuous⟩ :
        {f : (∀ i, K i) →* P // IsOpen (f.ker : Set (∀ i, K i))}))
    fun _ _ h ↦ ContinuousMonoidHom.ext fun x ↦ DFunLike.congr_fun (congrArg Subtype.val h) x
  have hbad_fin := ContinuousMonoidHom.finite_support_nontrivial_hom_of_finite_pi_hom hfin_hom
  choose U hU using fun i ↦ isVirtuallyProP_iff_exists_openNormalSubgroup.mp (hvirt i)
  have hout : ∀ i ∉ hbad_fin.toFinset, ∀ ψ : K i →ₜ* P, ψ = 1 := fun i hi ψ ↦ by
    by_contra hψ; exact hi (hbad_fin.mem_toFinset.mpr ⟨ψ, hψ⟩)
  exact ⟨hbad_fin.toFinset, U, fun i _ ↦ hU i, hout,
    subsingleton_hom_prod_openNormalPiFinset hP hK₀ _ U (fun i _ ↦ hU i) (fun i _ ↦ hcop i) hout⟩

/-- Every infinite virtually pro-`q` profinite group (`q` prime) admits a strictly decreasing
sequence of open normal pro-`q` subgroups `V n` with `q ^ n ∣ [G : V n]`. -/
theorem IsVirtuallyProP.exists_strictAnti_openNormal_isProP
    {q : ℕ} [Fact q.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G] (hvirt : IsVirtuallyProP q G) :
    ∃ V : ℕ → OpenNormalSubgroup G, StrictAnti V ∧ (∀ n : ℕ, IsProP q (V n).toSubgroup) ∧
      ∀ n : ℕ, q ^ n ∣ (V n).toSubgroup.index := by
  -- Step 1: Start from an open normal pro-`q` subgroup and prove a refinement step.
  obtain ⟨U_base, hU_base⟩ := isVirtuallyProP_iff_exists_openNormalSubgroup.mp hvirt
  have hstep : ∀ M : OpenNormalSubgroup G, IsProP q M.toSubgroup →
      ∃ M' : OpenNormalSubgroup G, M' < M ∧
        q ∣ M'.toSubgroup.relIndex M.toSubgroup ∧ IsProP q M'.toSubgroup := by
    intro M hM_pro
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_lt_card_quotient (G := G) M.toSubgroup.index
    rw [← Subgroup.index_eq_card] at hN
    let M' : OpenNormalSubgroup G := N ⊓ M
    have hM'_le : M'.toSubgroup ≤ M.toSubgroup := inf_le_right
    have _ : M.toSubgroup.FiniteIndex := inferInstance
    have _ : M'.toSubgroup.FiniteIndex := inferInstance
    have hidx_lt : M.toSubgroup.index < M'.toSubgroup.index :=
      hN.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
        (Subgroup.index_dvd_of_le inf_le_left))
    have hlt : M' < M := lt_of_le_of_ne hM'_le fun heq ↦
      hidx_lt.ne (congrArg (fun S : OpenNormalSubgroup G ↦ S.toSubgroup.index) heq).symm
    have hrel_gt : 1 < M'.toSubgroup.relIndex M.toSubgroup := by
      by_contra! hle1
      have hmul := Subgroup.relIndex_mul_index hM'_le
      have h0 : M'.toSubgroup.relIndex M.toSubgroup ≠ 0 := fun hz ↦ by
        rw [hz, zero_mul] at hmul
        exact Subgroup.FiniteIndex.index_ne_zero hmul.symm
      have heq1 : M'.toSubgroup.relIndex M.toSubgroup = 1 := by omega
      rw [heq1, one_mul] at hmul
      exact hidx_lt.ne hmul
    let M'_in_M : OpenNormalSubgroup M.toSubgroup :=
      M'.comap M.toSubgroup.subtype continuous_subtype_val
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isProP_iff.mp hM_pro M'_in_M)
    have hcard : Nat.card (M.toSubgroup ⧸ M'_in_M.toSubgroup) =
        M'.toSubgroup.relIndex M.toSubgroup := (Subgroup.index_eq_card M'_in_M.toSubgroup).symm
    rw [hcard] at hk
    have hk_ne : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk
      omega
    exact ⟨M', hlt, hk ▸ dvd_pow_self q hk_ne, hM_pro.mono hM'_le⟩
  -- Step 2: Iterate the refinement step to build the strictly decreasing chain.
  let chainRec : ℕ → {M : OpenNormalSubgroup G // IsProP q M.toSubgroup} :=
    Nat.rec ⟨U_base, hU_base⟩ fun _ prev ↦
      let h := hstep prev.1 prev.2
      ⟨Classical.choose h, (Classical.choose_spec h).2.2⟩
  have hlt : ∀ n, (chainRec (n + 1)).1 < (chainRec n).1 :=
    fun n ↦ (Classical.choose_spec (hstep (chainRec n).1 (chainRec n).2)).1
  have hdvd : ∀ n, q ∣ (chainRec (n + 1)).1.toSubgroup.relIndex (chainRec n).1.toSubgroup :=
    fun n ↦ (Classical.choose_spec (hstep (chainRec n).1 (chainRec n).2)).2.1
  -- Step 3: Verify `q ^ n ∣ [G : V n]` by induction on `n`.
  refine ⟨fun n ↦ (chainRec n).1, strictAnti_nat_of_succ_lt hlt, fun n ↦ (chainRec n).2, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Subgroup.relIndex_mul_index (hlt n).le, pow_succ']
    exact mul_dvd_mul (hdvd n) ih

/-- **Infinite strictly decreasing chain of open normal product subgroups of finite index with
vanishing continuous homomorphisms to `P`.** -/
theorem exists_strictAnti_openNormal_prod_pi_subsingleton_hom
    {p : ℕ} {K₀ : Type u} [Group K₀] [TopologicalSpace K₀]
    {I : Type v} {K : I → Type w} [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, IsTopologicalGroup (K i)] [∀ i, CompactSpace (K i)] [∀ i, TotallyDisconnectedSpace (K i)]
    {q : I → ℕ} (i₀ : I) [Fact (q i₀).Prime]
    {P : Type*} [Group P] [Finite P] [TopologicalSpace P] [DiscreteTopology P]
    (hP : IsPGroup p P) (hfg : IsTopologicallyFinitelyGenerated (∀ i, K i))
    (hK₀ : ∀ ψ : K₀ →ₜ* P, ψ = 1) (hvirt : ∀ i : I, IsVirtuallyProP (q i) (K i))
    (hcop : ∀ i : I, (q i).Coprime p) (hinf : Infinite (K i₀)) :
    ∃ W : ℕ → OpenNormalSubgroup (K₀ × ∀ i, K i),
      StrictAnti W ∧ (∀ n : ℕ, (W n).toSubgroup.FiniteIndex) ∧
      (∀ n : ℕ, (q i₀) ^ n ∣ (W n).toSubgroup.index) ∧
      ∀ n : ℕ, Subsingleton ((W n).toSubgroup →ₜ* P) := by
  classical
  -- Step 1: Shrink finitely many bad coordinates `J₀` and extract a strictly decreasing
  -- pro-`q i₀` chain `V_seq` inside the infinite factor `K i₀`.
  obtain ⟨J₀, U₀, hU₀_pro, hout₀, _⟩ :=
    exists_finset_openNormal_isProP_pi_subsingleton_hom hP hfg hK₀ hvirt hcop
  let J : Finset I := insert i₀ J₀
  obtain ⟨V_seq, hV_anti, hV_pro, hV_dvd⟩ := (hvirt i₀).exists_strictAnti_openNormal_isProP
  let U_seq : ℕ → ∀ i, OpenNormalSubgroup (K i) := Function.update U₀ i₀ ∘ V_seq
  let W : ℕ → OpenNormalSubgroup (K₀ × ∀ i, K i) :=
    fun n ↦ (⊤ : OpenNormalSubgroup K₀).prod (openNormalPiFinset J (U_seq n))
  refine ⟨W, strictAnti_nat_of_succ_lt fun n ↦ ?_,
    fun n ↦ finiteIndex_top_prod_openNormal (openNormalPiFinset J (U_seq n)),
    fun n ↦ ?_, fun n ↦ ?_⟩
  -- Step 2: Check strict monotonicity `W (n + 1) < W n`.
  · refine lt_of_le_of_ne (fun z hz ↦ ?_) fun heq ↦ ?_
    · rw [OpenNormalSubgroup.mem_prod, mem_openNormalPiFinset_iff] at hz ⊢
      refine ⟨trivial, fun i hi ↦ ?_⟩
      have hx' := hz.2 i hi
      by_cases hii₀ : i = i₀
      · subst hii₀
        simp only [U_seq, Function.comp_apply, Function.update_self] at hx' ⊢
        exact (hV_anti (Nat.lt_succ_self n)).le hx'
      · simpa [U_seq, Function.update_of_ne hii₀] using hx'
    · obtain ⟨y, hy_mem, hy_not⟩ := exists_mem_notMem_of_lt (hV_anti (Nat.lt_succ_self n))
      have hmemW : ((1 : K₀), Pi.mulSingle (M := K) i₀ y) ∈ W n := by
        rw [OpenNormalSubgroup.mem_prod, mem_openNormalPiFinset_iff]
        refine ⟨trivial, fun i _ ↦ ?_⟩
        by_cases hii₀ : i = i₀
        · subst hii₀
          simp [U_seq, hy_mem]
        · simp [U_seq, Function.update_of_ne hii₀, Pi.mulSingle_eq_of_ne hii₀]
      rw [← heq, OpenNormalSubgroup.mem_prod, mem_openNormalPiFinset_iff] at hmemW
      exact hy_not (by simpa [U_seq] using hmemW.2 i₀ (Finset.mem_insert_self i₀ J₀))
  -- Step 3: Transfer `(q i₀) ^ n ∣ [K i₀ : V_seq n]` to `[K₀ × ∏ K i : W n]`.
  · let proj_i₀ : (K₀ × ∀ i, K i) →* K i₀ :=
      (Pi.evalMonoidHom K i₀).comp (MonoidHom.snd K₀ (∀ i, K i))
    have hsurj : Function.Surjective proj_i₀ := fun y ↦
      ⟨(1, Pi.mulSingle (M := K) i₀ y), by simp [proj_i₀]⟩
    have hle_comap : (W n).toSubgroup ≤ (V_seq n).toSubgroup.comap proj_i₀ := fun z hz ↦ by
      have hz' : z ∈ W n := hz
      rw [OpenNormalSubgroup.mem_prod, mem_openNormalPiFinset_iff] at hz'
      exact (by simpa [U_seq] using hz'.2 i₀ (Finset.mem_insert_self i₀ J₀) : z.2 i₀ ∈ V_seq n)
    have hidx := Subgroup.index_comap_of_surjective (V_seq n).toSubgroup hsurj
    exact (hV_dvd n).trans (hidx ▸ Subgroup.index_dvd_of_le hle_comap)
  -- Step 4: Deduce `Subsingleton ((W n).toSubgroup →ₜ* P)`.
  · refine subsingleton_hom_prod_openNormalPiFinset hP hK₀ J (U_seq n) ?_ (fun i _ ↦ hcop i) ?_
    · intro i hi
      by_cases hii₀ : i = i₀
      · subst hii₀
        have heq : U_seq n i = V_seq n := by simp [U_seq]
        rw [heq]
        exact hV_pro n
      · have heq : U_seq n i = U₀ i := by simp [U_seq, Function.update_of_ne hii₀]
        rw [heq]
        exact hU₀_pro i ((Finset.mem_insert.mp hi).resolve_left hii₀)
    · exact fun i hi ↦ hout₀ i fun hi0 ↦ hi (Finset.mem_insert_of_mem hi0)

end ProductShrinking

/-! ### 4. Dense congruence subgroups and infinite cohomological-vanishing lattice chains -/

section CongruenceTransfer

private theorem strictAnti_comap_of_denseRange
    {Γ : Type u} [Group Γ] {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (ι : Γ →* K) (hdense : DenseRange ι) {W : ℕ → OpenNormalSubgroup K} (hW : StrictAnti W) :
    StrictAnti fun n ↦ (W n).toSubgroup.comap ι := by
  intro m n hmn
  have hlt := hW hmn
  refine lt_of_le_of_ne (Subgroup.comap_mono hlt.le) fun heq ↦ ?_
  dsimp only at heq
  obtain ⟨x, hx_m, hx_not_n⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨γ, hγ_m, hγ_not_n⟩ :=
    hdense.exists_mem_open ((W m).isOpen.sdiff (W n).isClosed) ⟨x, hx_m, hx_not_n⟩
  have hγ_in_m : γ ∈ (W m).toSubgroup.comap ι := hγ_m
  rw [← heq] at hγ_in_m
  exact hγ_not_n hγ_in_m

/-- **Unique continuous extension along a dense congruence homomorphism.** If `ι : Γ →* K` has dense
range in a topological group `K` and satisfies the congruence subgroup property, then every
homomorphism `f : Γ →* Q` to a finite discrete group extends uniquely to `F : K →ₜ* Q`. -/
theorem existsUnique_continuous_lift_of_denseRange_of_congruence
    {Γ : Type u} [Group Γ] {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (ι : Γ →* K) (hdense : DenseRange ι)
    (hcsp : ∀ (N : Subgroup Γ), [N.Normal] → [N.FiniteIndex] →
      ∃ W : OpenNormalSubgroup K, W.toSubgroup.comap ι ≤ N)
    {Q : Type w} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (f : Γ →* Q) :
    ∃! F : K →ₜ* Q, F.toMonoidHom.comp ι = f := by
  -- Step 1: By congruence, find an open normal `W ◁ K` whose preimage `W_Γ` lies in `f.ker`.
  have _ : f.ker.FiniteIndex := f.ker.finiteIndex_of_finite_quotient
  obtain ⟨W, hW⟩ := hcsp f.ker
  let W_Γ : Subgroup Γ := W.toSubgroup.comap ι
  have _ : W_Γ.Normal := W.isNormal'.comap ι
  -- Step 2: Show the induced quotient map `Γ / W_Γ →* K / W` is bijective by density.
  let bar_ι : Γ ⧸ W_Γ →* K ⧸ W.toSubgroup := QuotientGroup.map W_Γ W.toSubgroup ι le_rfl
  have hbar_inj : Function.Injective bar_ι := (injective_iff_map_eq_one bar_ι).mpr fun x hx ↦ by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff γ).mpr ((QuotientGroup.eq_one_iff (ι γ)).mp hx)
  have hbar_surj : Function.Surjective bar_ι := fun q ↦ by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    have hopen : IsOpen ((fun x : K ↦ k⁻¹ * x) ⁻¹' (W : Set K)) :=
      W.isOpen.preimage (continuous_const.mul continuous_id)
    obtain ⟨γ, hγ⟩ := hdense.exists_mem_open hopen ⟨k, by simp⟩
    have hmem : k⁻¹ * ι γ ∈ W.toSubgroup := hγ
    refine ⟨QuotientGroup.mk γ, QuotientGroup.eq.mpr ?_⟩
    simpa [mul_inv_rev] using W.toSubgroup.inv_mem hmem
  let eBij : (Γ ⧸ W_Γ) ≃* (K ⧸ W.toSubgroup) := MulEquiv.ofBijective bar_ι ⟨hbar_inj, hbar_surj⟩
  -- Step 3: Lift `f` through `K / W` to obtain a continuous extension and prove uniqueness.
  let f_bar : Γ ⧸ W_Γ →* Q := QuotientGroup.lift W_Γ f hW
  let F_hom : K →* Q := (f_bar.comp eBij.symm.toMonoidHom).comp (QuotientGroup.mk' W.toSubgroup)
  have hF_ker : W.toSubgroup ≤ F_hom.ker := fun w hw ↦ by
    simp only [F_hom, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [(QuotientGroup.eq_one_iff w).mpr hw, map_one, map_one]
  let F : K →ₜ* Q := ⟨F_hom, F_hom.continuous_of_isOpen_ker (Subgroup.isOpen_mono hF_ker W.isOpen)⟩
  have hF_comp : F.toMonoidHom.comp ι = f := MonoidHom.ext fun γ ↦ by
    change f_bar (eBij.symm (eBij (QuotientGroup.mk γ))) = f γ
    rw [eBij.symm_apply_apply]
    rfl
  refine ⟨F, hF_comp, fun G hG ↦ ContinuousMonoidHom.ext <| congrFun <|
    hdense.equalizer G.continuous F.continuous
      (funext fun γ ↦ (DFunLike.congr_fun hG γ).trans (DFunLike.congr_fun hF_comp γ).symm)⟩

/-- Restriction of a homomorphism `ι : Γ →* K` to the preimage `U.comap ι` of a subgroup `U ≤ K`. -/
@[expose] def comapRestrictHom {Γ : Type u} [Group Γ] {K : Type v} [Group K]
    (ι : Γ →* K) (U : Subgroup K) : (U.comap ι) →* U :=
  (ι.comp (U.comap ι).subtype).codRestrict U fun x ↦ x.2

/-- Definitional unfolding of `comapRestrictHom ι U`. -/
theorem comapRestrictHom_def {Γ : Type u} [Group Γ] {K : Type v} [Group K]
    (ι : Γ →* K) (U : Subgroup K) :
    comapRestrictHom ι U = (ι.comp (U.comap ι).subtype).codRestrict U fun x ↦ x.2 := rfl

/-- Coercion of `comapRestrictHom ι U x` to the ambient group `K`. -/
@[simp, grind =]
theorem comapRestrictHom_apply_coe {Γ : Type u} [Group Γ] {K : Type v} [Group K]
    (ι : Γ →* K) (U : Subgroup K) (x : U.comap ι) : (comapRestrictHom ι U x : K) = ι x.1 := rfl

/-- **Inheritance of density and congruence extension by finite-index open subgroups.** -/
theorem existsUnique_continuous_lift_openSubgroup_of_denseRange_of_congruence
    {Γ : Type u} [Group Γ] {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (ι : Γ →* K) (hdense : DenseRange ι)
    (hcsp : ∀ (N : Subgroup Γ), [N.Normal] → [N.FiniteIndex] →
      ∃ W : OpenNormalSubgroup K, W.toSubgroup.comap ι ≤ N)
    (U : OpenSubgroup K) [U.toSubgroup.FiniteIndex]
    {Q : Type w} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (f : (U.toSubgroup.comap ι) →* Q) :
    ∃! F : U.toSubgroup →ₜ* Q, F.toMonoidHom.comp (comapRestrictHom ι U.toSubgroup) = f := by
  let Γ_U : Subgroup Γ := U.toSubgroup.comap ι
  let ι_U := comapRestrictHom ι U.toSubgroup
  -- Step 1: Transfer density of `ι` to `ι_U : Γ_U →* U`.
  have hdense_U : DenseRange ι_U := fun u ↦ mem_closure_iff.mpr fun V hV huV ↦ by
    obtain ⟨O, hO_open, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨γ, hγU, hγO⟩ := hdense.exists_mem_open (U.isOpen.inter hO_open) ⟨u.1, u.2, huV⟩
    exact ⟨⟨ι γ, hγU⟩, hγO, ⟨⟨γ, hγU⟩, rfl⟩⟩
  -- Step 2: Transfer the congruence subgroup property from `(Γ, ι)` to `(Γ_U, ι_U)`.
  have hcsp_U : ∀ (N : Subgroup Γ_U), [N.Normal] → [N.FiniteIndex] →
      ∃ W : OpenNormalSubgroup U.toSubgroup, W.toSubgroup.comap ι_U ≤ N := by
    intro N _ _
    let N_amb : Subgroup Γ := N.map Γ_U.subtype
    have hrel : N_amb.relIndex Γ_U = N.index := by
      rw [Subgroup.relIndex, Subgroup.subgroupOf,
        Subgroup.comap_map_eq_self_of_injective Γ_U.subtype_injective N]
    have _ : Γ_U.FiniteIndex := inferInstance
    have _ : N_amb.FiniteIndex := ⟨by
      rw [← Subgroup.relIndex_mul_index (Subgroup.map_subtype_le N), hrel]
      exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
    obtain ⟨W₀, hW₀⟩ := hcsp N_amb.normalCore
    refine ⟨W₀.comap U.toSubgroup.subtype continuous_subtype_val, fun x hx ↦ ?_⟩
    obtain ⟨y, hyN, hy_eq⟩ := N_amb.normalCore_le (hW₀ hx)
    exact (Subtype.ext hy_eq) ▸ hyN
  exact existsUnique_continuous_lift_of_denseRange_of_congruence ι_U hdense_U hcsp_U f

/-- Vanishing of discrete homomorphisms on congruence preimages. -/
theorem subsingleton_hom_comap_of_denseRange_of_congruence
    {Γ : Type u} [Group Γ] {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (ι : Γ →* K) (hdense : DenseRange ι)
    (hcsp : ∀ (N : Subgroup Γ), [N.Normal] → [N.FiniteIndex] →
      ∃ W : OpenNormalSubgroup K, W.toSubgroup.comap ι ≤ N)
    (U : OpenSubgroup K) [U.toSubgroup.FiniteIndex]
    {Q : Type w} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (hsub : Subsingleton (U.toSubgroup →ₜ* Q)) :
    Subsingleton ((U.toSubgroup.comap ι) →* Q) :=
  subsingleton_of_forall_eq 1 fun f ↦ by
    obtain ⟨F, hF, _⟩ :=
      existsUnique_continuous_lift_openSubgroup_of_denseRange_of_congruence ι hdense hcsp U f
    rw [Subsingleton.elim F 1] at hF
    exact MonoidHom.ext fun x ↦ (DFunLike.congr_fun hF x).symm

/-- A finitely generated group `Γ` embedded densely in `K₀ × ∀ i, K i` with the congruence subgroup
property (where `K₀` has no nontrivial continuous homomorphisms to the finite discrete `p`-group
`P`, each profinite `K i` is virtually pro-`q i` with `(q i).Coprime p`, and `K i₀` is infinite with
`q i₀` prime) admits a strictly decreasing sequence of finite-index normal congruence subgroups
`Γ_seq n` with `(q i₀) ^ n ∣ [Γ : Γ_seq n]` and `Subsingleton (Γ_seq n →* P)`. -/
theorem exists_strictAnti_congruence_subgroups_subsingleton_hom
    {p : ℕ} {Γ : Type*} [Group Γ] [Group.FG Γ]
    {K₀ : Type u} [Group K₀] [TopologicalSpace K₀] [IsTopologicalGroup K₀]
    {I : Type v} {K : I → Type w} [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, IsTopologicalGroup (K i)] [∀ i, CompactSpace (K i)] [∀ i, TotallyDisconnectedSpace (K i)]
    {q : I → ℕ} (i₀ : I) [Fact (q i₀).Prime]
    {P : Type*} [Group P] [Finite P] [TopologicalSpace P] [DiscreteTopology P]
    (hP : IsPGroup p P) (ι : Γ →* K₀ × ∀ i, K i) (hdense : DenseRange ι)
    (hcsp : ∀ (N : Subgroup Γ), [N.Normal] → [N.FiniteIndex] →
      ∃ W : OpenNormalSubgroup (K₀ × ∀ i, K i), W.toSubgroup.comap ι ≤ N)
    (hK₀ : ∀ ψ : K₀ →ₜ* P, ψ = 1) (hvirt : ∀ i : I, IsVirtuallyProP (q i) (K i))
    (hcop : ∀ i : I, (q i).Coprime p) (hinf : Infinite (K i₀)) :
    ∃ Γ_seq : ℕ → Subgroup Γ,
      StrictAnti Γ_seq ∧ (∀ n : ℕ, (Γ_seq n).Normal ∧ (Γ_seq n).FiniteIndex) ∧
      (∀ n : ℕ, (q i₀) ^ n ∣ (Γ_seq n).index) ∧
      ∀ n : ℕ, Subsingleton (Γ_seq n →* P) := by
  have hfg : IsTopologicallyFinitelyGenerated (∀ i, K i) := by
    let _ : TopologicalSpace Γ := ⊥
    have _ : DiscreteTopology Γ := ⟨rfl⟩
    exact ((isTopologicallyFinitelyGenerated_of_fg (G := Γ)).of_denseRange
      continuous_of_discreteTopology hdense).of_surjective
      (f := (ContinuousMonoidHom.snd K₀ (∀ i, K i)).toMonoidHom) continuous_snd Prod.snd_surjective
  obtain ⟨W, hW_anti, hW_fi, hW_dvd, hW_sub⟩ :=
    exists_strictAnti_openNormal_prod_pi_subsingleton_hom i₀ hP hfg hK₀ hvirt hcop hinf
  refine ⟨fun n ↦ (W n).toSubgroup.comap ι, strictAnti_comap_of_denseRange ι hdense hW_anti,
    fun n ↦ have _ := hW_fi n; ⟨(W n).isNormal'.comap ι, inferInstance⟩, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [Subgroup.index_comap_of_denseRange hdense (W n).isOpen]
    exact hW_dvd n
  · have _ := hW_fi n
    exact subsingleton_hom_comap_of_denseRange_of_congruence ι hdense hcsp
      (W n).toOpenSubgroup (hW_sub n)

/-- Specialization of `exists_strictAnti_congruence_subgroups_subsingleton_hom` to
`Multiplicative (ZMod p)` for a prime `p`: if `K₀` has no nontrivial continuous homomorphisms to
`Multiplicative (ZMod p)` and each profinite `K i` is virtually pro-`q i` for primes `q i ≠ p`, with
`K i₀` infinite, then `Γ` admits a strictly decreasing sequence of finite-index normal congruence
subgroups `Γ_seq n` with `(q i₀) ^ n ∣ [Γ : Γ_seq n]` and
`Subsingleton (Γ_seq n →* Multiplicative (ZMod p))`. -/
theorem exists_strictAnti_congruence_subgroups_subsingleton_hom_zmod
    {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [Group.FG Γ]
    {K₀ : Type u} [Group K₀] [TopologicalSpace K₀] [IsTopologicalGroup K₀]
    {I : Type v} {K : I → Type w} [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, IsTopologicalGroup (K i)] [∀ i, CompactSpace (K i)] [∀ i, TotallyDisconnectedSpace (K i)]
    {q : I → ℕ} [∀ i, Fact (q i).Prime] (i₀ : I)
    (ι : Γ →* K₀ × ∀ i, K i) (hdense : DenseRange ι)
    (hcsp : ∀ (N : Subgroup Γ), [N.Normal] → [N.FiniteIndex] →
      ∃ W : OpenNormalSubgroup (K₀ × ∀ i, K i), W.toSubgroup.comap ι ≤ N)
    (hK₀ : ∀ ψ : K₀ →ₜ* Multiplicative (ZMod p), ψ = 1)
    (hvirt : ∀ i : I, IsVirtuallyProP (q i) (K i))
    (hne : ∀ i : I, q i ≠ p) (hinf : Infinite (K i₀)) :
    ∃ Γ_seq : ℕ → Subgroup Γ,
      StrictAnti Γ_seq ∧ (∀ n : ℕ, (Γ_seq n).Normal ∧ (Γ_seq n).FiniteIndex) ∧
      (∀ n : ℕ, (q i₀) ^ n ∣ (Γ_seq n).index) ∧
      ∀ n : ℕ, Subsingleton (Γ_seq n →* Multiplicative (ZMod p)) := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact exists_strictAnti_congruence_subgroups_subsingleton_hom i₀
    (isPGroup_multiplicative_zmod p) ι hdense hcsp hK₀ hvirt
    (fun i ↦ (Nat.coprime_primes Fact.out Fact.out).mpr (hne i)) hinf

/-- A group `Γ` with `Subsingleton (Γ →* P)` embedded densely in `K₀ × K₁` with the congruence
subgroup property (where `K₁` is infinite virtually pro-`q` with `q` prime and `q.Coprime p`)
admits a strictly decreasing chain of finite-index normal congruence subgroups `Γ_seq n` with
`q ^ n ∣ [Γ : Γ_seq n]` and `Subsingleton (Γ_seq n →* P)`. -/
theorem exists_strictAnti_congruence_subgroups_of_subsingleton_hom
    {p q : ℕ} [Fact q.Prime] {Γ : Type*} [Group Γ]
    {K₀ : Type u} [Group K₀] [TopologicalSpace K₀] [IsTopologicalGroup K₀]
    {K₁ : Type v} [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁]
    [CompactSpace K₁] [TotallyDisconnectedSpace K₁] [Infinite K₁]
    {P : Type w} [Group P] [Finite P] [TopologicalSpace P] [DiscreteTopology P]
    (hP : IsPGroup p P) (ι : Γ →* K₀ × K₁) (hdense : DenseRange ι)
    (hcsp : ∀ (N : Subgroup Γ), [N.Normal] → [N.FiniteIndex] →
      ∃ W : OpenNormalSubgroup (K₀ × K₁), W.toSubgroup.comap ι ≤ N)
    (hΓ : Subsingleton (Γ →* P)) (hvirt : IsVirtuallyProP q K₁) (hcop : q.Coprime p) :
    ∃ Γ_seq : ℕ → Subgroup Γ,
      StrictAnti Γ_seq ∧ (∀ n : ℕ, (Γ_seq n).Normal ∧ (Γ_seq n).FiniteIndex) ∧
      (∀ n : ℕ, q ^ n ∣ (Γ_seq n).index) ∧
      ∀ n : ℕ, Subsingleton (Γ_seq n →* P) := by
  -- Step 1: Deduce vanishing on `K₀` from `Subsingleton (Γ →* P)` and density of `ι`.
  have hK₀ : ∀ ψ : K₀ →ₜ* P, ψ = 1 := fun ψ ↦ by
    let ψ_prod : (K₀ × K₁) →ₜ* P := ψ.comp (ContinuousMonoidHom.fst K₀ K₁)
    have hcomp1 : ψ_prod.toMonoidHom.comp ι = 1 := Subsingleton.elim _ 1
    exact ContinuousMonoidHom.ext fun x₀ ↦ congrFun (hdense.equalizer ψ_prod.continuous
      (1 : (K₀ × K₁) →ₜ* P).continuous (funext fun γ ↦ DFunLike.congr_fun hcomp1 γ)) (x₀, 1)
  -- Step 2: Build the strictly decreasing chain `W n = ⊤ × V n` in `K₀ × K₁`.
  obtain ⟨V, hV_anti, hV_pro, hV_dvd⟩ := hvirt.exists_strictAnti_openNormal_isProP
  let W : ℕ → OpenNormalSubgroup (K₀ × K₁) := fun n ↦ (⊤ : OpenNormalSubgroup K₀).prod (V n)
  have hW_anti : StrictAnti W := fun m n hmn ↦ by
    have hlt_V := hV_anti hmn
    refine lt_of_le_of_ne (fun z hz ↦
      OpenNormalSubgroup.mem_prod.mpr ⟨trivial, hlt_V.le (OpenNormalSubgroup.mem_prod.mp hz).2⟩)
      fun heq ↦ ?_
    obtain ⟨y, hy_m, hy_not_n⟩ := exists_mem_notMem_of_lt hlt_V
    have hmem : ((1 : K₀), y) ∈ W m := OpenNormalSubgroup.mem_prod.mpr ⟨trivial, hy_m⟩
    rw [← heq] at hmem
    exact hy_not_n (OpenNormalSubgroup.mem_prod.mp hmem).2
  -- Step 3: Pull back `W n` along `ι` and transfer index divisibility and character vanishing.
  refine ⟨fun n ↦ (W n).toSubgroup.comap ι, strictAnti_comap_of_denseRange ι hdense hW_anti,
    fun n ↦ have _ := finiteIndex_top_prod_openNormal (K₀ := K₀) (V n);
      ⟨(W n).isNormal'.comap ι, inferInstance⟩,
    fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [Subgroup.index_comap_of_denseRange hdense (W n).isOpen, top_prod_toSubgroup_eq_comap,
      Subgroup.index_comap_of_surjective (V n).toSubgroup Prod.snd_surjective]
    exact hV_dvd n
  · have _ : (W n).toSubgroup.FiniteIndex := finiteIndex_top_prod_openNormal (V n)
    refine subsingleton_hom_comap_of_denseRange_of_congruence ι hdense hcsp
      (W n).toOpenSubgroup (subsingleton_of_forall_eq 1 fun φ ↦ ?_)
    let eW := topProdOpenNormalEquiv (K₀ := K₀) (V n)
    have hφ' := prod_continuousMonoidHom_eq_one hK₀
      ((hV_pro n).continuousMonoidHom_eq_one_of_isPGroup hP hcop)
      (φ.comp ⟨eW.toMulEquiv.toMonoidHom, eW.continuous⟩)
    ext w
    obtain ⟨z, rfl⟩ := eW.surjective w
    exact DFunLike.congr_fun hφ' z

end CongruenceTransfer

/-! ### 5. Nontrivial positive, separation, and negative witnesses -/

section Witnesses

private def unitsIntToZModTwo : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide

/-- **Positive witness:** `Multiplicative ℤ_[3]` is nontrivial and has no nontrivial continuous
homomorphisms to `Multiplicative (ZMod 2)`. -/
theorem subsingleton_continuousMonoidHom_padicInt_three_zmod_two :
    Nontrivial (Multiplicative ℤ_[3]) ∧
      Subsingleton (Multiplicative ℤ_[3] →ₜ* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact ⟨inferInstance, subsingleton_of_forall_eq 1 fun f ↦
    (isProP_multiplicative_padicInt 3).continuousMonoidHom_zmod_eq_one_of_ne (by decide) f⟩

/-- **Negative witness:** `Multiplicative ℤ_[2]` admits a nontrivial continuous homomorphism to
`Multiplicative (ZMod 2)` (showing distinctness `q ≠ ℓ` is necessary). -/
theorem exists_nontrivial_continuousMonoidHom_padicInt_two_zmod_two :
    ∃ φ : Multiplicative ℤ_[2] →ₜ* Multiplicative (ZMod 2), φ ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let φ : Multiplicative ℤ_[2] →ₜ* Multiplicative (ZMod 2) :=
    ⟨(PadicInt.toZModPow (p := 2) 1).toAddMonoidHom.toMultiplicative,
      continuous_toMultiplicative_toZModPow 2 1⟩
  refine ⟨φ, fun hφ ↦ ?_⟩
  obtain ⟨x, hx⟩ := surjective_toMultiplicative_toZModPow 2 1 (Multiplicative.ofAdd (1 : ZMod 2))
  exact (Multiplicative.ofAdd.injective.ne (one_ne_zero : (1 : ZMod 2) ≠ 0))
    (hx.symm.trans (DFunLike.congr_fun hφ x))

/-- **Positive witness:** `Multiplicative ℤ_[3] × Equiv.Perm (Fin 3)` (with discrete topology on
`Equiv.Perm (Fin 3)`) is nontrivial and virtually pro-`3`. -/
theorem isVirtuallyProP_three_padicInt_prod_perm_fin_three :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    Nontrivial (Multiplicative ℤ_[3] × Equiv.Perm (Fin 3)) ∧
    IsVirtuallyProP 3 (Multiplicative ℤ_[3] × Equiv.Perm (Fin 3)) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨inferInstance, (isProP_multiplicative_padicInt 3).isVirtuallyProP.prod
    (isVirtuallyProP_of_discreteTopology 3 (Equiv.Perm (Fin 3)))⟩

/-- **Separation witness:** `Multiplicative ℤ_[3] × Equiv.Perm (Fin 3)` admits a nontrivial
continuous homomorphism to `Multiplicative (ZMod 2)` (via the permutation sign). -/
theorem exists_nontrivial_hom_zmod_two_padicInt_three_prod_perm_fin_three :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    ∃ φ : (Multiplicative ℤ_[3] × Equiv.Perm (Fin 3)) →ₜ* Multiplicative (ZMod 2), φ ≠ 1 := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let signZ2 : Equiv.Perm (Fin 3) →ₜ* Multiplicative (ZMod 2) :=
    ⟨unitsIntToZModTwo.comp Equiv.Perm.sign, continuous_of_discreteTopology⟩
  let φ := signZ2.comp (ContinuousMonoidHom.snd (Multiplicative ℤ_[3]) (Equiv.Perm (Fin 3)))
  refine ⟨φ, fun hφ ↦ ?_⟩
  have hval := DFunLike.congr_fun hφ (1, Equiv.swap (0 : Fin 3) 1)
  have hcalc : φ (1, Equiv.swap (0 : Fin 3) 1) = Multiplicative.ofAdd (1 : ZMod 2) := by
    change unitsIntToZModTwo (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1)) = _
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    decide
  rw [hcalc] at hval
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hval

/-- `Multiplicative ℤ_[3] × Equiv.Perm (Fin 3)` is virtually pro-`3` but *not* pro-`3`. -/
theorem not_isProP_three_padicInt_prod_perm_fin_three :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    ¬ IsProP 3 (Multiplicative ℤ_[3] × Equiv.Perm (Fin 3)) := by
  intro _ hpro
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨φ, hφ⟩ := exists_nontrivial_hom_zmod_two_padicInt_three_prod_perm_fin_three
  have hp2 : IsPGroup 2 (Multiplicative (ZMod 2)) := isPGroup_multiplicative_zmod 2
  exact hφ (hpro.continuousMonoidHom_eq_one_of_isPGroup hp2 (by decide) φ)

/-- **Negative witness:** `Multiplicative ℤ_[2]` is nontrivial and *not* virtually pro-`3`. -/
theorem not_isVirtuallyProP_three_padicInt_two :
    Nontrivial (Multiplicative ℤ_[2]) ∧ ¬ IsVirtuallyProP 3 (Multiplicative ℤ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨inferInstance, ?_⟩
  rintro ⟨U, hU3⟩
  have hU2 : IsProP 2 U.toSubgroup := (isProP_multiplicative_padicInt 2).subgroup U.toSubgroup
  have : CompactSpace U.toSubgroup := inferInstance
  have : Subsingleton U.toSubgroup := hU2.subsingleton_of_ne hU3 (by decide)
  have : Finite U.toSubgroup := Finite.of_subsingleton
  have : U.toSubgroup.FiniteIndex := inferInstance
  have : Infinite (Multiplicative ℤ_[2]) :=
    Infinite.of_injective (Multiplicative.ofAdd ∘ (Nat.cast : ℕ → ℤ_[2]))
      (Multiplicative.ofAdd.injective.comp Nat.cast_injective)
  exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Nat.card_pos.ne'
    (U.toSubgroup.index_mul_card.trans Nat.card_eq_zero_of_infinite)

end Witnesses

end TauCeti
