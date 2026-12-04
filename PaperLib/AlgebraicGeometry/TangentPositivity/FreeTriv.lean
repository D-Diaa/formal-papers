/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.FreeQuotient

import PaperLib.AlgebraicGeometry.Positivity.Cones
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.AlgebraicGeometry.AffineScheme

/-!
# Trace Vanishing and Triviality of Free Quotients of Smooth Fano Covers

Over an algebraically closed field $K$ of characteristic zero, if $p : W \to X$ is a finite étale
cover with integral source $W$ over a smooth projective Fano variety $X / K$, equipped with a
finite group action $\sigma$ of $G$ on $W$ over $X$ having an invariant affine quotient basis and
acting freely on $K$-points of $W$, then:
* every non-identity element $g \in G$ has vanishing trace on $\Gamma(W, (p^* L_X)^{\otimes d})$
  for sufficiently large $d$;
* $G$ is subsingleton.
-/

@[expose] public section

open CategoryTheory Opposite Limits MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry PaperLib.AlgebraicGeometry
open scoped Polynomial

universe u

namespace AlgebraicGeometry

noncomputable section

section Homogenization

private noncomputable def dehomogAt (K : Type u) [Field K] {k : ℕ} (i₀ : Fin (k + 1)) :
    MvPolynomial (Fin (k + 1)) K →+* MvPolynomial (Fin k) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (i₀.insertNth (1 : MvPolynomial (Fin k) K) MvPolynomial.X)

private lemma dehomogAt_X_self (K : Type u) [Field K] {k : ℕ} (i₀ : Fin (k + 1)) :
    dehomogAt K i₀ (MvPolynomial.X i₀) = 1 := by
  simp [dehomogAt]

private lemma dehomogAt_X_succAbove (K : Type u) [Field K] {k : ℕ} (i₀ : Fin (k + 1))
    (j : Fin k) :
    dehomogAt K i₀ (MvPolynomial.X (i₀.succAbove j)) = MvPolynomial.X j := by
  simp [dehomogAt]

private noncomputable def homogAt (K : Type u) [Field K] {k : ℕ} (i₀ : Fin (k + 1))
    (f : MvPolynomial (Fin k) K) : MvPolynomial (Fin (k + 1)) K :=
  ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) *
    (MvPolynomial.X i₀) ^ (f.totalDegree - m.sum fun _ e ↦ e) *
    ∏ j : Fin k, (MvPolynomial.X (i₀.succAbove j)) ^ m j

private lemma homogAt_isHomogeneous (K : Type u) [Field K] {k : ℕ} (i₀ : Fin (k + 1))
    (f : MvPolynomial (Fin k) K) :
    (homogAt K i₀ f).IsHomogeneous f.totalDegree := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hle : (m.sum fun _ e ↦ e) ≤ f.totalDegree :=
    Finset.le_sup (f := fun m : Fin k →₀ ℕ ↦ m.sum fun _ e ↦ e) hm
  have h1 : (MvPolynomial.C (f.coeff m) : MvPolynomial (Fin (k + 1)) K).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h2 : ((MvPolynomial.X i₀ : MvPolynomial (Fin (k + 1)) K) ^
      (f.totalDegree - m.sum fun _ e ↦ e)).IsHomogeneous
      (f.totalDegree - m.sum fun _ e ↦ e) := by
    simpa using (MvPolynomial.isHomogeneous_X K i₀).pow _
  have h3 : (∏ j : Fin k,
      (MvPolynomial.X (i₀.succAbove j) : MvPolynomial (Fin (k + 1)) K) ^ m j).IsHomogeneous
      (∑ j : Fin k, m j) := by
    have hp := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin k))
      (fun j ↦ (MvPolynomial.X (i₀.succAbove j) : MvPolynomial (Fin (k + 1)) K) ^ m j)
      (fun j ↦ m j) (fun j _ ↦ by simpa using (MvPolynomial.isHomogeneous_X K _).pow (m j))
    exact hp
  have hsum : (∑ j : Fin k, m j) = m.sum fun _ e ↦ e :=
    (Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)).symm
  have hmul := (h1.mul h2).mul h3
  rw [zero_add, hsum, Nat.sub_add_cancel hle] at hmul
  exact hmul

private lemma dehomogAt_homogAt (K : Type u) [Field K] {k : ℕ} (i₀ : Fin (k + 1))
    (f : MvPolynomial (Fin k) K) :
    dehomogAt K i₀ (homogAt K i₀ f) = f := by
  dsimp only [homogAt]
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [map_mul, map_pow, map_prod, dehomogAt, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    one_pow, mul_one]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

private lemma eval_homogAt (K : Type u) [Field K] {k : ℕ} (i₀ : Fin (k + 1))
    (f : MvPolynomial (Fin k) K) (a : Fin (k + 1) → K) (ha : a i₀ ≠ 0) :
    MvPolynomial.eval a (homogAt K i₀ f) =
      (a i₀) ^ f.totalDegree * MvPolynomial.eval (fun j ↦ a (i₀.succAbove j) / a i₀) f := by
  dsimp only [homogAt]
  let D := f.totalDegree
  change _ = (a i₀) ^ D * MvPolynomial.eval _ f
  have hD : f.totalDegree = D := rfl
  simp_rw [hD]
  rw [map_sum]
  conv_rhs =>
    arg 2
    rw [MvPolynomial.as_sum f]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : (m.sum fun _ e ↦ e) ≤ D :=
    Finset.le_sup (f := fun m : Fin k →₀ ℕ ↦ m.sum fun _ e ↦ e) hm
  have hsum : (∑ j : Fin k, m j) = m.sum fun _ e ↦ e :=
    (Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)).symm
  simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X,
    MvPolynomial.eval_monomial, Finsupp.prod_fintype (f := m) (g := fun j e ↦ _)
      (fun _ ↦ pow_zero _)]
  have hprod : ∏ j : Fin k, (a (i₀.succAbove j) / a i₀) ^ m j =
      (∏ j : Fin k, a (i₀.succAbove j) ^ m j) / (a i₀) ^ (m.sum fun _ e ↦ e) := by
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  rw [hprod]
  have hpow : (a i₀) ^ D =
      (a i₀) ^ (D - m.sum fun _ e ↦ e) * (a i₀) ^ (m.sum fun _ e ↦ e) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  have hne : (a i₀) ^ (m.sum fun _ e ↦ e) ≠ 0 := pow_ne_zero _ ha
  field_simp

end Homogenization

section FixedPointFree

private lemma restrictGradedSections_injective_of_nonempty' {W : Scheme.{u}} [IsIntegral W]
    (L : InvertibleSheaf W) {U : W.Opens} [Nonempty U] :
    Function.Injective (L.gradedSymmetricAlgebra.obj.restrictGradedSections U.leTop) := by
  have hcomp : ∀ (x : L.globalSectionRing) (d : ℕ),
      (L.gradedSymmetricAlgebra.obj.restrictGradedSections U.leTop x) d =
        (L.gradedSymmetricAlgebra.obj.X d).presheaf.map U.leTop.op (x d) := by
    intro x
    refine DirectSum.induction_on x (fun d ↦ by simp) (fun n a d ↦ ?_)
      (fun x y ihx ihy d ↦ ?_)
    · rw [CategoryTheory.CommMon.restrictGradedSections_of]
      by_cases hnd : n = d
      · subst hnd
        rw [DirectSum.of_eq_same (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)),
          DirectSum.of_eq_same (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, ⊤))]
      · rw [DirectSum.of_eq_of_ne (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)) _ _ _
            (Ne.symm hnd),
          DirectSum.of_eq_of_ne (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, ⊤)) _ _ _
            (Ne.symm hnd), map_zero]
    · rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ihx d, ihy d, map_add]
  intro x y hxy
  ext d
  let Ld : InvertibleSheaf W := ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
  apply InvertibleSheaf.map_injective_of_isIntegral Ld U.leTop
  have h1 := congrArg (· d) hxy
  rwa [hcomp x d, hcomp y d] at h1

theorem no_fixedPoint_of_hfree (K : Type u) [Field K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    [IsIntegral W] {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] [Finite G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : Spec (.of K) ⟶ W,
      x ≫ (W ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) → x ≫ (σ g).asIso.hom ≠ x)
    (L_X : InvertibleSheaf X) {k : ℕ}
    (b : Module.Basis (Fin (k + 1)) K Γ(((InvertibleSheaf.pullback p).obj L_X).obj, ⊤))
    (hb : ((InvertibleSheaf.pullback p).obj L_X).IsGeneratingSectionFamily b)
    (hi : IsClosedImmersion (((InvertibleSheaf.pullback p).obj L_X).toProjectiveSpace K b hb))
    {g : G} (hg : g ≠ 1) {e : ℕ} (μ : Fin (k + 1) → K) (hμ : ∀ i, μ i ≠ 0)
    (hEig : ∀ i, pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g (b i) =
      μ i • b i) :
    ∀ a : Fin (k + 1) → K,
      a ∈ MvPolynomial.zeroLocus K
        (RingHom.ker (globalSectionRingEvalGradedHom K
          ((InvertibleSheaf.pullback p).obj L_X) b).toRingHom) →
      a ≠ 0 → ∀ μ₀ : K, μ₀ ^ e = 1 →
        (fun i ↦ MvPolynomial.eval a (diagMvPolyEquiv K μ hμ (MvPolynomial.X i))) ≠
          μ₀ • a := by
  intro a ha ha0 μ₀ _ hfix
  let L := (InvertibleSheaf.pullback p).obj L_X
  have hai₀ : ∃ i₀ : Fin (k + 1), a i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hai₀
  have hμ_eq : μ i₀ = μ₀ := by
    have h1 := congrFun hfix i₀
    dsimp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [diagMvPolyEquiv_apply_X, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h1
    exact mul_right_cancel₀ hi₀ h1
  have hcoord : ∀ j : Fin k,
      μ (i₀.succAbove j) * a (i₀.succAbove j) = μ i₀ * a (i₀.succAbove j) := fun j ↦ by
    have h1 := congrFun hfix (i₀.succAbove j)
    dsimp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [diagMvPolyEquiv_apply_X, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h1
    rw [h1, hμ_eq]
  let U₀ : W.Opens := L.obj.nonvanishingLocus (b i₀)
  have hbi₀_ne : b i₀ ≠ 0 := b.ne_zero i₀
  have _ : Nonempty U₀ :=
    ⟨⟨genericPoint W,
      Scheme.Modules.genericPoint_mem_nonvanishingLocus_of_ne_zero L hbi₀_ne⟩⟩
  have hpre : L.toProjectiveSpace K b hb ⁻¹ᵁ projectiveSpaceBasicOpen K k i₀ = U₀ :=
    L.toProjectiveSpace_preimage_basicOpen b hb i₀
  have haffU₀ : IsAffineOpen U₀ := by
    let _ : IsAffine (projectiveSpaceBasicOpen K k i₀).toScheme :=
      isAffineOpen_projectiveSpaceBasicOpen K k i₀
    have haff_pre : IsAffineOpen
        (L.toProjectiveSpace K b hb ⁻¹ᵁ projectiveSpaceBasicOpen K k i₀) :=
      isAffine_of_isAffineHom ((L.toProjectiveSpace K b hb) ∣_ projectiveSpaceBasicOpen K k i₀)
    exact hpre ▸ haff_pre
  let chart := L.projectiveSpaceChartHom K b i₀
  have hsurj : Function.Surjective chart :=
    surjective_projectiveSpaceChartHom_of_isClosedImmersion K L b hb hi i₀
  let ev₀ : MvPolynomial (Fin k) K →+* K :=
    MvPolynomial.eval₂Hom (RingHom.id K) (fun j ↦ a (i₀.succAbove j) / a i₀)
  have hker : RingHom.ker chart ≤ RingHom.ker ev₀ := by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    let F := homogAt K i₀ q
    have hF_hom : F.IsHomogeneous q.totalDegree := homogAt_isHomogeneous K i₀ q
    have hchart_comp : chart.comp (dehomogAt K i₀) =
        MvPolynomial.eval₂Hom ((W.baseRingToStructurePresheaf K).app (op U₀)).hom
          (fun i ↦ L.sectionRatio (b i₀) (b i) le_rfl) := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
      · simp only [RingHom.comp_apply, dehomogAt, MvPolynomial.eval₂Hom_C, chart,
          InvertibleSheaf.projectiveSpaceChartHom_C]
        rfl
      · by_cases hi_eq : i = i₀
        · subst hi_eq
          simp only [RingHom.comp_apply, dehomogAt_X_self, map_one, MvPolynomial.eval₂Hom_X']
          exact (L.sectionRatio_self (b i) le_rfl).symm
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi_eq
          simp only [RingHom.comp_apply, dehomogAt_X_succAbove, MvPolynomial.eval₂Hom_X',
            chart, InvertibleSheaf.projectiveSpaceChartHom_X]
    have hσ0 : MvPolynomial.eval₂Hom ((W.baseRingToStructurePresheaf K).app (op U₀)).hom
        (fun i ↦ L.sectionRatio (b i₀) (b i) le_rfl) F = 0 := by
      rw [← hchart_comp, RingHom.comp_apply, dehomogAt_homogAt, hq]
    have hres := restrictGradedSections_eval_eq_polynomial (K := K) L b (i₀ := i₀)
      q.totalDegree hF_hom
    dsimp only at hres
    rw [hσ0, Polynomial.C_0, zero_mul, map_zero] at hres
    have hFeval : globalSectionRingEvalGradedHom K L b F = 0 :=
      restrictGradedSections_injective_of_nonempty' L (U := U₀)
        (hres.trans (map_zero _).symm)
    have hFI : F ∈ RingHom.ker (globalSectionRingEvalGradedHom K L b).toRingHom := hFeval
    have haF : MvPolynomial.eval a F = 0 :=
      (MvPolynomial.mem_zeroLocus_iff).mp ha F hFI
    rw [eval_homogAt K i₀ q a hi₀, mul_eq_zero] at haF
    exact haF.resolve_left (pow_ne_zero _ hi₀)
  let ψ : Γ(W, U₀) →+* K :=
    { toFun := fun r ↦ ev₀ (Function.surjInv hsurj r)
      map_one' := by
        have h1 : Function.surjInv hsurj 1 - 1 ∈ RingHom.ker chart := by
          rw [RingHom.mem_ker, map_sub, Function.surjInv_eq hsurj 1, map_one, sub_self]
        have h2 := RingHom.mem_ker.mp (hker h1)
        rw [map_sub, map_one, sub_eq_zero] at h2
        exact h2
      map_mul' := fun r₁ r₂ ↦ by
        have hm : Function.surjInv hsurj (r₁ * r₂) -
            Function.surjInv hsurj r₁ * Function.surjInv hsurj r₂ ∈ RingHom.ker chart := by
          rw [RingHom.mem_ker, map_sub, map_mul, Function.surjInv_eq hsurj,
            Function.surjInv_eq hsurj, Function.surjInv_eq hsurj, sub_self]
        have h2 := RingHom.mem_ker.mp (hker hm)
        rw [map_sub, map_mul, sub_eq_zero] at h2
        exact h2
      map_zero' := by
        have h0 : Function.surjInv hsurj 0 ∈ RingHom.ker chart := by
          rw [RingHom.mem_ker, Function.surjInv_eq hsurj]
        exact RingHom.mem_ker.mp (hker h0)
      map_add' := fun r₁ r₂ ↦ by
        have ha' : Function.surjInv hsurj (r₁ + r₂) -
            (Function.surjInv hsurj r₁ + Function.surjInv hsurj r₂) ∈ RingHom.ker chart := by
          rw [RingHom.mem_ker, map_sub, map_add, Function.surjInv_eq hsurj,
            Function.surjInv_eq hsurj, Function.surjInv_eq hsurj, sub_self]
        have h2 := RingHom.mem_ker.mp (hker ha')
        rw [map_sub, map_add, sub_eq_zero] at h2
        exact h2 }
  have hψ_chart : ∀ q : MvPolynomial (Fin k) K, ψ (chart q) = ev₀ q := fun q ↦ by
    have hq : Function.surjInv hsurj (chart q) - q ∈ RingHom.ker chart := by
      rw [RingHom.mem_ker, map_sub, Function.surjInv_eq hsurj, sub_self]
    have h2 := RingHom.mem_ker.mp (hker hq)
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  let w₀ : Spec (.of K) ⟶ U₀.toScheme :=
    Spec.map (CommRingCat.ofHom ψ) ≫ haffU₀.isoSpec.inv
  let w : Spec (.of K) ⟶ W := w₀ ≫ U₀.ι
  have hU₀_w₀ : U₀.ι.appLE U₀ ⊤ (by simp) ≫ w₀.appTop =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of K)).inv := by
    rw [← Scheme.Opens.ΓSpecIso_inv_comp_toSpecΓ_appLE U₀ ⊤, Category.assoc]
    have htoSpec : U₀.toSpecΓ.appLE ⊤ ⊤ le_top = haffU₀.isoSpec.hom.appTop := by
      rw [← haffU₀.isoSpec_hom, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    rw [htoSpec]
    have hw₀_app : w₀.appTop =
        haffU₀.isoSpec.inv.appTop ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop := by
      dsimp only [w₀]
      rw [Scheme.Hom.comp_appTop]
    rw [hw₀_app, ← Category.assoc (haffU₀.isoSpec.hom.appTop),
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.id_comp,
      ← Scheme.ΓSpecIso_inv_naturality]
  have hψ_base : ∀ c : K, ψ ((W.baseRingToStructurePresheaf K).app (op U₀) c) = c :=
    fun c ↦ by
    have hc : (W.baseRingToStructurePresheaf K).app (op U₀) c = chart (MvPolynomial.C c) := by
      dsimp only [chart, U₀]
      rw [InvertibleSheaf.projectiveSpaceChartHom_C]
    rw [hc, hψ_chart (MvPolynomial.C c)]
    simp [ev₀]
  have hw_over : w ≫ (W ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    apply (cancel_mono (Spec (.of K)).toSpecΓ).1
    have hspec : Spec.map (w ≫ (W ↘ Spec (.of K))).appTop = 𝟙 _ := by
      rw [← Spec.map_id]
      congr 1
      apply (cancel_epi (Scheme.ΓSpecIso (.of K)).inv).1
      rw [Category.comp_id]
      have hw_app : (w ≫ (W ↘ Spec (.of K))).appTop =
          (W ↘ Spec (.of K)).appLE ⊤ U₀ (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) ≫
            U₀.ι.appLE U₀ ⊤ (by simp) ≫ w₀.appTop := by
        have htop : (U₀.ι ≫ (W ↘ Spec (.of K))).appTop =
            (W ↘ Spec (.of K)).appLE ⊤ U₀
              (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) ≫
              U₀.ι.appLE U₀ ⊤ (by simp) := by
          rw [Scheme.Hom.appLE_comp_appLE U₀.ι (W ↘ Spec (.of K)) ⊤ U₀ ⊤
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) (by simp),
            Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
          rfl
        dsimp only [w]
        rw [Category.assoc, Scheme.Hom.comp_appTop, htop, Category.assoc]
      rw [hw_app, ← Category.assoc, ← Category.assoc]
      have hb_app : (Scheme.ΓSpecIso (.of K)).inv ≫
          (W ↘ Spec (.of K)).appLE ⊤ U₀ (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) =
          (W.baseRingToStructurePresheaf K).app (op U₀) :=
        (Scheme.baseRingToStructurePresheaf_app_eq_appLE K W U₀).symm
      rw [hb_app, Category.assoc, hU₀_w₀]
      ext c
      exact congrArg (Scheme.ΓSpecIso (.of K)).inv (hψ_base c)
    rw [Scheme.toSpecΓ_naturality, hspec, Category.comp_id, Category.id_comp]
  let f := (σ g⁻¹).asIso.hom
  have _ : f.IsOver (Spec (.of K)) := isOver_of_comp_eq (hσp g⁻¹)
  let H := Subgroup.zpowers g
  let σH := σ.comp H.subtype
  let gH : H := ⟨g, Subgroup.mem_zpowers g⟩
  have hU₀_inv : U₀.IsInvariant σH :=
    isInvariant_nonvanishingLocus_of_eigen (K := K) hσp L_X g (hμ i₀) (b i₀) (hEig i₀)
  have eU₀ : U₀ ≤ f ⁻¹ᵁ U₀ := (hU₀_inv.preimage_eq gH⁻¹).ge
  have hf_ψ : ∀ r : Γ(W, U₀), ψ ((f.appLE U₀ U₀ eU₀).hom r) = ψ r := by
    intro r
    obtain ⟨q, rfl⟩ := hsurj r
    let _ := Scheme.sectionsMulSemiringAction σH hU₀_inv
    have hact_eq : ∀ s : Γ(W, U₀), (f.appLE U₀ U₀ eU₀).hom s = gH • s := fun s ↦ by
      rw [Scheme.sectionsMulSemiringAction_smul_def]
      exact congrArg (fun φ : Γ(W, U₀) ⟶ Γ(W, U₀) ↦ φ.hom s)
        (Scheme.Hom.congr_appLE f rfl _ _ _ _)
    rw [hact_eq]
    let gAct : Γ(W, U₀) →+* Γ(W, U₀) := MulSemiringAction.toRingHom H Γ(W, U₀) gH
    have hcomp : (ψ.comp gAct).comp chart = ψ.comp chart := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun j ↦ ?_)
      · simp only [RingHom.comp_apply, gAct, MulSemiringAction.toRingHom_apply, chart, ← hact_eq]
        have hfix_c : (f.appLE U₀ U₀ eU₀).hom
            ((W.baseRingToStructurePresheaf K).app (op U₀) c) =
            (W.baseRingToStructurePresheaf K).app (op U₀) c := by
          rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
          change ((Scheme.ΓSpecIso (.of K)).inv ≫
            ((W ↘ Spec (.of K)).appLE ⊤ U₀
              (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) ≫
            f.appLE U₀ U₀ eU₀)).hom c = _
          rw [Scheme.Hom.appLE_comp_appLE f (W ↘ Spec (.of K)) ⊤ U₀ U₀
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) eU₀]
          have hfeq : ∀ {φ ψ : W ⟶ Spec (.of K)} (_ : φ = ψ) (e₁ e₂),
              φ.appLE ⊤ U₀ e₁ = ψ.appLE ⊤ U₀ e₂ := fun h e₁ e₂ ↦ by subst h; rfl
          rw [hfeq (comp_over f (Spec (.of K))) _
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)]
        change ψ ((f.appLE U₀ U₀ eU₀).hom
          ((InvertibleSheaf.projectiveSpaceChartHom K L (⇑b) i₀) (MvPolynomial.C c))) = _
        rw [InvertibleSheaf.projectiveSpaceChartHom_C]
        exact congrArg ψ hfix_c
      · simp only [RingHom.comp_apply, gAct, MulSemiringAction.toRingHom_apply, chart]
        have hsr := pullbackSectionsAct_sectionRatio (K := K) hσp L_X g hU₀_inv (b i₀) le_rfl
          (μ i₀) (hμ i₀) (hEig i₀) (b (i₀.succAbove j))
        dsimp only at hsr
        rw [InvertibleSheaf.projectiveSpaceChartHom_X]
        change ψ (gH • L.sectionRatio (b i₀) (b (i₀.succAbove j)) le_rfl) = _
        rw [hsr, hEig (i₀.succAbove j)]
        have hsr_smul : L.sectionRatio (b i₀)
            (μ (i₀.succAbove j) • b (i₀.succAbove j)) le_rfl =
            (W.baseRingToStructurePresheaf K).app (op U₀) (μ (i₀.succAbove j)) *
              L.sectionRatio (b i₀) (b (i₀.succAbove j)) le_rfl :=
          L.sectionRatio_base_smul (b i₀) (b (i₀.succAbove j)) (μ (i₀.succAbove j)) le_rfl
        rw [hsr_smul, map_mul, map_mul, hψ_base, hψ_base]
        have hXj : ψ (L.sectionRatio (b i₀) (b (i₀.succAbove j)) le_rfl) =
            a (i₀.succAbove j) / a i₀ := by
          rw [← InvertibleSheaf.projectiveSpaceChartHom_X (R := K) L (⇑b) i₀ j, hψ_chart]
          simp [ev₀]
        rw [hXj]
        have hμi0 : μ i₀ ≠ 0 := hμ i₀
        field_simp
        exact hcoord j
    exact RingHom.congr_fun hcomp q
  have hw₀_fix : w₀ ≫ f.resLE U₀ U₀ eU₀ = w₀ := by
    have happ_eq : (w₀ ≫ (f.resLE U₀ U₀ eU₀ ≫ haffU₀.isoSpec.hom)).appTop =
        (w₀ ≫ haffU₀.isoSpec.hom).appTop := by
      apply (cancel_epi (Scheme.ΓSpecIso Γ(W, U₀)).inv).1
      rw [Scheme.Hom.comp_appTop w₀ (f.resLE U₀ U₀ eU₀ ≫ haffU₀.isoSpec.hom),
        Scheme.Hom.comp_appTop w₀ haffU₀.isoSpec.hom,
        ← Category.assoc (Scheme.ΓSpecIso Γ(W, U₀)).inv,
        ← Category.assoc (Scheme.ΓSpecIso Γ(W, U₀)).inv,
        show (f.resLE U₀ U₀ eU₀ ≫ haffU₀.isoSpec.hom).appTop =
            (f.resLE U₀ U₀ eU₀ ≫ haffU₀.isoSpec.hom).appLE ⊤ ⊤ le_top from by
          rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl,
        Scheme.Hom.ΓSpecIso_inv_comp_resLE_isoSpec_appLE f haffU₀ U₀ eU₀ ⊤,
        Category.assoc, hU₀_w₀]
      dsimp only [w₀]
      rw [Category.assoc, Scheme.Hom.comp_appTop]
      have hcomp_iso : (haffU₀.isoSpec.hom.appTop ≫ haffU₀.isoSpec.inv.appTop) = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      rw [← Category.assoc haffU₀.isoSpec.hom.appTop, hcomp_iso, Category.id_comp,
        ← Scheme.ΓSpecIso_inv_naturality, ← Category.assoc (f.appLE U₀ U₀ eU₀)]
      congr 1
      ext r
      exact hf_ψ r
    apply (cancel_mono haffU₀.isoSpec.hom).1
    rw [Category.assoc w₀ (f.resLE U₀ U₀ eU₀) haffU₀.isoSpec.hom]
    apply (cancel_mono (Spec Γ(W, U₀)).toSpecΓ).1
    rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ_eq]
  have hw_fix_inv : w ≫ f = w := by
    dsimp only [w]
    rw [Category.assoc, ← f.resLE_comp_ι eU₀, ← Category.assoc, hw₀_fix]
  have hw_fix : w ≫ (σ g).asIso.hom = w := by
    calc w ≫ (σ g).asIso.hom
        = (w ≫ f) ≫ (σ g).asIso.hom := by rw [hw_fix_inv]
      _ = w ≫ (f ≫ (σ g).asIso.hom) := Category.assoc _ _ _
      _ = w ≫ 𝟙 W := by
        congr 1
        dsimp only [f]
        rw [← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul, mul_inv_cancel, map_one,
          Aut.one_asIso, Iso.refl_hom]
      _ = w := Category.comp_id w
  exact hfree g hg w hw_over hw_fix

end FixedPointFree

section TraceVanishing

private noncomputable def symPowToNpowIso {W : Scheme.{u}} (L : InvertibleSheaf W) (d : ℕ) :
    L.gradedSymmetricAlgebra.obj.X d ≅ (L.npow d).obj :=
  eqToIso (L.gradedSymmetricAlgebra_obj_X d) ≪≫
    (SheafOfModules.isInvertible W).ι.mapIso (L.symmetricPowerIsoNpow d)

private noncomputable def actDegTransportIso
    {X W : Scheme.{u}} {p : W ⟶ X}
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G) (d : ℕ) :
    (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).obj
        ((((InvertibleSheaf.pullback p).obj L_X).npow d).obj) ≅
      (((InvertibleSheaf.pullback p).obj L_X).npow d).obj :=
  let f := (σ g⁻¹).asIso.hom
  let L := (InvertibleSheaf.pullback p).obj L_X
  let η : (InvertibleSheaf.pullback f).obj L ≅ L := invIsoMk (pullbackActIso hσp L_X.obj g)
  let e_pb := InvertibleSheaf.pullbackGradedSymmetricAlgebraIso f L
  let eQC : ((InvertibleSheaf.pullback f).obj L).toQuasicoherent ≅ L.toQuasicoherent :=
    ObjectProperty.isoMk _ ((SheafOfModules.isInvertible W).ι.mapIso η)
  let eAlg : ((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra ≅
      L.gradedSymmetricAlgebra :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra W).mapIso eQC
  let e_pb_d : ((GradedQuasicoherentAlgebra.pullback f).obj L.gradedSymmetricAlgebra).obj.X d ≅
      ((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra.obj.X d :=
    { hom := e_pb.hom.hom.hom.hom d
      inv := e_pb.inv.hom.hom.hom d
      hom_inv_id := congrArg (fun α ↦ α.hom.hom.hom d) e_pb.hom_inv_id
      inv_hom_id := congrArg (fun α ↦ α.hom.hom.hom d) e_pb.inv_hom_id }
  let eAlg_d : ((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra.obj.X d ≅
      L.gradedSymmetricAlgebra.obj.X d :=
    { hom := eAlg.hom.hom.hom.hom d
      inv := eAlg.inv.hom.hom.hom d
      hom_inv_id := congrArg (fun α ↦ α.hom.hom.hom d) eAlg.hom_inv_id
      inv_hom_id := congrArg (fun α ↦ α.hom.hom.hom d) eAlg.inv_hom_id }
  let iso_L := symPowToNpowIso L d
  let iso_deg : (Scheme.Modules.pullback f).obj (L.gradedSymmetricAlgebra.obj.X d) ≅
      L.gradedSymmetricAlgebra.obj.X d :=
    (eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
      L.gradedSymmetricAlgebra d)).symm ≪≫ e_pb_d ≪≫ eAlg_d
  (Scheme.Modules.pullback f).mapIso iso_L.symm ≪≫ iso_deg ≪≫ iso_L

private noncomputable def gradedSymCompToNpowEquiv (K : Type u) [Field K]
    {W : Scheme.{u}} [W.Over (Spec (.of K))] (L : InvertibleSheaf W) (d : ℕ) :
    Γ(L.gradedSymmetricAlgebra.obj.X d, ⊤) ≃ₗ[K] Γ((L.npow d).obj, ⊤) where
  toAddEquiv := ((L.gradedSectionRingComponentEquiv ⊤ d).trans
    (Scheme.Modules.sectionsLinearEquiv
      ((SheafOfModules.isInvertible W).ι.mapIso (L.symmetricPowerIsoNpow d)) ⊤)).toAddEquiv
  map_smul' c x := by
    rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections]
    exact ((L.gradedSectionRingComponentEquiv ⊤ d).trans
      (Scheme.Modules.sectionsLinearEquiv
        ((SheafOfModules.isInvertible W).ι.mapIso (L.symmetricPowerIsoNpow d)) ⊤)).map_smul
      _ x

private lemma actDegLinear_conj_eq (K : Type u) [Field K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G) (d : ℕ) :
    let f := (σ g⁻¹).asIso.hom
    let L := (InvertibleSheaf.pullback p).obj L_X
    let e12 := gradedSymCompToNpowEquiv K L d
    ∀ s : Γ((L.npow d).obj, ⊤),
      e12 (actDegLinear K hσp L_X g d (e12.symm s)) =
        (actDegTransportIso hσp L_X g d).hom.app ⊤
          (f.pullbackSectionsLE (L.npow d).obj ⊤ ⊤ f.preimage_top.ge s) := by
  intro f L e12 s
  let iso_L := symPowToNpowIso L d
  have he12_apply : ∀ x : Γ(L.gradedSymmetricAlgebra.obj.X d, ⊤),
      e12 x = iso_L.hom.app ⊤ x := fun x ↦ by
    change ((Scheme.Modules.sectionsLinearEquiv
      ((SheafOfModules.isInvertible W).ι.mapIso (L.symmetricPowerIsoNpow d)) ⊤)
      ((L.gradedSectionRingComponentEquiv ⊤ d) x)) =
      (((SheafOfModules.isInvertible W).ι.mapIso (L.symmetricPowerIsoNpow d)).hom.app ⊤)
        ((eqToIso (L.gradedSymmetricAlgebra_obj_X d)).hom.app ⊤ x)
    rw [InvertibleSheaf.gradedSectionRingComponentEquiv_def,
      Scheme.Modules.sectionsLinearEquiv_apply]
    erw [Scheme.Modules.sectionsLinearEquiv_apply]
  let x := e12.symm s
  have hx : iso_L.inv.app ⊤ s = x := by
    apply e12.injective
    rw [e12.apply_symm_apply, he12_apply, hom_app_inv_app]
  let η : (InvertibleSheaf.pullback f).obj L ≅ L := invIsoMk (pullbackActIso hσp L_X.obj g)
  let e_pb := InvertibleSheaf.pullbackGradedSymmetricAlgebraIso f L
  let eQC : ((InvertibleSheaf.pullback f).obj L).toQuasicoherent ≅ L.toQuasicoherent :=
    ObjectProperty.isoMk _ ((SheafOfModules.isInvertible W).ι.mapIso η)
  let eAlg : ((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra ≅
      L.gradedSymmetricAlgebra :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra W).mapIso eQC
  let e_pb_d : ((GradedQuasicoherentAlgebra.pullback f).obj L.gradedSymmetricAlgebra).obj.X d ≅
      ((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra.obj.X d :=
    { hom := e_pb.hom.hom.hom.hom d
      inv := e_pb.inv.hom.hom.hom d
      hom_inv_id := congrArg (fun α ↦ α.hom.hom.hom d) e_pb.hom_inv_id
      inv_hom_id := congrArg (fun α ↦ α.hom.hom.hom d) e_pb.inv_hom_id }
  let eAlg_d : ((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra.obj.X d ≅
      L.gradedSymmetricAlgebra.obj.X d :=
    { hom := eAlg.hom.hom.hom.hom d
      inv := eAlg.inv.hom.hom.hom d
      hom_inv_id := congrArg (fun α ↦ α.hom.hom.hom d) eAlg.hom_inv_id
      inv_hom_id := congrArg (fun α ↦ α.hom.hom.hom d) eAlg.inv_hom_id }
  let M := ((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra.obj.X d
  let N := (GradedQuasicoherentAlgebra.pullback f).obj L.gradedSymmetricAlgebra
  let y_pb : Γ(N.obj.X d, f ⁻¹ᵁ ⊤) :=
    ((eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
      L.gradedSymmetricAlgebra d)).inv.app (f ⁻¹ᵁ ⊤))
      (f.pullbackSections (L.gradedSymmetricAlgebra.obj.X d) ⊤ x)
  let y_res : Γ(M, f ⁻¹ᵁ ⊤) := (e_pb.hom.hom.hom.hom d).app (f ⁻¹ᵁ ⊤) y_pb
  let y_top : Γ(M, ⊤) := M.presheaf.map (homOfLE f.preimage_top.ge).op y_res
  have h1 : InvertibleSheaf.pullbackGradedSectionRingGradedHom f L ⊤ (DirectSum.of _ d x) =
      DirectSum.of _ d y_res := by
    rw [InvertibleSheaf.pullbackGradedSectionRingGradedHom_def, GradedRingHom.comp_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSections_of,
      Scheme.Hom.pullbackSectionsLE_self,
      CommMon.gradedSectionsGradedHom_apply, CommMon.gradedSectionsMap_of]
    rfl
  have h2 : CommMon.restrictGradedSections
      (((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra.obj)
      (homOfLE f.preimage_top.ge) (DirectSum.of _ d y_res) = DirectSum.of _ d y_top :=
    CommMon.restrictGradedSections_of _ (homOfLE f.preimage_top.ge) d y_res
  have h3 : InvertibleSheaf.gradedSectionRingAlgEquivOfIso η ⊤ (DirectSum.of _ d y_top) =
      DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d
        (eAlg_d.hom.app ⊤ y_top) :=
    CommMon.gradedSectionsMap_of _ ⊤ d y_top
  have hact_deg : actDegLinear K hσp L_X g d x = eAlg_d.hom.app ⊤ y_top := by
    rw [actDegLinear_apply]
    have hact_app : actGlobalSectionRing hσp L_X g (DirectSum.of _ d x) =
        InvertibleSheaf.gradedSectionRingAlgEquivOfIso η ⊤
          (CommMon.restrictGradedSections
            (((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra.obj)
            (homOfLE f.preimage_top.ge)
            (InvertibleSheaf.pullbackGradedSectionRingGradedHom f L ⊤ (DirectSum.of _ d x))) :=
      actGlobalSectionRing_apply hσp L_X g (DirectSum.of _ d x)
    rw [hact_app, h1, h2, h3]
    exact DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d _
  have hnat_M : M.presheaf.map (homOfLE f.preimage_top.ge).op y_res =
      (e_pb_d.hom.app ⊤) ((N.obj.X d).presheaf.map (homOfLE f.preimage_top.ge).op y_pb) :=
    ((e_pb.hom.hom.hom.hom d).mapPresheaf.naturality_apply
      (homOfLE f.preimage_top.ge).op y_pb).symm
  have hnat_N : (N.obj.X d).presheaf.map (homOfLE f.preimage_top.ge).op y_pb =
      ((eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
        L.gradedSymmetricAlgebra d)).symm.hom.app ⊤)
        (f.pullbackSectionsLE (L.gradedSymmetricAlgebra.obj.X d) ⊤ ⊤ f.preimage_top.ge x) := by
    have hn := ((eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
      L.gradedSymmetricAlgebra d)).inv.mapPresheaf.naturality_apply
      (homOfLE f.preimage_top.ge).op
      (f.pullbackSections (L.gradedSymmetricAlgebra.obj.X d) ⊤ x)).symm
    rw [← f.pullbackSectionsLE_apply
      (L.gradedSymmetricAlgebra.obj.X d) ⊤ ⊤ f.preimage_top.ge x] at hn
    exact hn
  have hact_rhs : eAlg_d.hom.app ⊤ y_top =
      eAlg_d.hom.app ⊤ (e_pb_d.hom.app ⊤
        (((eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          L.gradedSymmetricAlgebra d)).symm.hom.app ⊤)
          (f.pullbackSectionsLE (L.gradedSymmetricAlgebra.obj.X d) ⊤ ⊤
            f.preimage_top.ge x))) :=
    congrArg (eAlg_d.hom.app ⊤) (hnat_M.trans (congrArg (e_pb_d.hom.app ⊤) hnat_N))
  rw [he12_apply, hact_deg, hact_rhs]
  let iso_deg : (Scheme.Modules.pullback f).obj (L.gradedSymmetricAlgebra.obj.X d) ≅
      L.gradedSymmetricAlgebra.obj.X d :=
    (eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
      L.gradedSymmetricAlgebra d)).symm ≪≫ e_pb_d ≪≫ eAlg_d
  have htr : (actDegTransportIso hσp L_X g d).hom =
      (Scheme.Modules.pullback f).map iso_L.inv ≫ iso_deg.hom ≫ iso_L.hom := rfl
  rw [htr, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    f.pullbackSectionsLE_naturality _ ⊤ ⊤ f.preimage_top.ge iso_L.inv s, hx]
  rfl

private lemma trace_actDegLinear_eq_zero (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over W (Spec (.of K))]
    [IsIntegral W] [IsProper (W ↘ Spec (.of K))] {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] [Finite G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : Spec (.of K) ⟶ W,
      x ≫ (W ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) → x ≫ (σ g).asIso.hom ≠ x)
    (L_X : InvertibleSheaf X) (hVL : ((InvertibleSheaf.pullback p).obj L_X).IsVeryAmple K)
    {k : ℕ} (hk : 1 ≤ k)
    (b : Module.Basis (Fin (k + 1)) K Γ(((InvertibleSheaf.pullback p).obj L_X).obj, ⊤))
    {g : G} (hg : g ≠ 1) {e : ℕ} (he : 1 ≤ e) (μ : Fin (k + 1) → K)
    (hμ_ne : ∀ i, μ i ≠ 0) (hμ_pow : ∀ i, μ i ^ e = 1)
    (hEig : ∀ i,
      pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g (b i) = μ i • b i) :
    ∃ D : ℕ, ∀ d ≥ D, LinearMap.trace K _ (actDegLinear K hσp L_X g d) = 0 := by
  classical
  let _ : GradedRing (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) :=
    MvPolynomial.gradedAlgebra
  let L := (InvertibleSheaf.pullback p).obj L_X
  have hvA :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion_toProjectiveSpace K).mp hVL
  let hb : L.IsGeneratingSectionFamily b :=
    isGeneratingSectionFamily_of_basis K L
      hvA.choose_spec.choose hvA.choose_spec.choose_spec.choose b
  have hi : IsClosedImmersion (L.toProjectiveSpace K b hb) :=
    isClosedImmersion_toProjectiveSpace_of_basis K L hVL b
  have hNoFix := no_fixedPoint_of_hfree K hσp hfree L_X b hb hi hg (e := e) μ hμ_ne hEig
  let I := (globalSectionRingKer K L b).toIdeal
  have hI_hom : ∀ q ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d q ∈ I :=
    fun q hq d ↦ by
    dsimp only [I] at hq ⊢
    by_cases hd : d ∈ Finset.range (q.totalDegree + 1)
    · have hmem_dec := (globalSectionRingKer K L b).isHomogeneous d hq
      have heq : (DirectSum.decompose
          (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) q d :
            MvPolynomial (Fin (k + 1)) K) = MvPolynomial.homogeneousComponent d q := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
        rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
        rw [Finset.sum_eq_single d (fun n _ hne ↦ ?_) (fun hnot ↦ (hnot hd).elim)]
        · rw [DirectSum.decompose_of_mem_same
            (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K)
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.homogeneousComponent_isHomogeneous d q))]
        · rw [DirectSum.decompose_of_mem_ne
            (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K)
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.homogeneousComponent_isHomogeneous n q)) hne]
      exact heq ▸ hmem_dec
    · rw [Finset.mem_range, not_lt] at hd
      have h0 : MvPolynomial.homogeneousComponent d q = 0 := by
        rw [MvPolynomial.homogeneousComponent_apply]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        exfalso
        have hx1 := (Finset.mem_filter.mp hx).1
        have hx2 : Finsupp.degree x = d := (Finset.mem_filter.mp hx).2
        have hxdeg : Finsupp.degree x ≤ q.totalDegree := MvPolynomial.le_totalDegree hx1
        omega
      rw [h0]
      exact Ideal.zero_mem _
  let Φ := diagMvPolyEquiv K μ hμ_ne
  have hΦ_deg := diagMvPolyEquiv_isHomogeneous K μ hμ_ne
  have hΦ_ord := diagMvPolyEquiv_iterate_eq_self K μ hμ_ne hμ_pow
  have hΦ_I : ∀ q ∈ I, Φ q ∈ I := fun q hq ↦ by
    dsimp only [I] at hq ⊢
    rw [mem_globalSectionRingKer_iff] at hq ⊢
    rw [← actGlobalSectionRing_globalSectionRingEvalGradedHom hσp L_X g b μ hμ_ne hEig q,
      hq, map_zero]
  have hI_ker : I = RingHom.ker (globalSectionRingEvalGradedHom K L b).toRingHom :=
    Ideal.ext fun p ↦ mem_globalSectionRingKer_iff K L b p
  obtain ⟨D₀, hD₀⟩ := trace_vanishes_large_degree_of_no_fixedPoint (k + 1) I hI_hom
    Φ hΦ_deg e he hΦ_ord hΦ_I (fun a ha ↦ hNoFix a (hI_ker ▸ ha))
  obtain ⟨D₁, hD₁⟩ :=
    surjective_evalPieceToNpow_of_toProjectiveSpace_closedImmersion K L hk b hb hi
  refine ⟨max D₀ D₁, fun d hd ↦ ?_⟩
  let e12 := gradedSymCompToNpowEquiv K L d
  let φ_lift : (MvPolynomial (Fin (k + 1)) K ⧸ I) →+* L.globalSectionRing :=
    Ideal.Quotient.lift I (globalSectionRingEvalGradedHom K L b).toRingHom
      fun q hq ↦ (mem_globalSectionRingKer_iff K L b q).mp hq
  let φ_deg : (MvPolynomial (Fin (k + 1)) K ⧸ I) →ₗ[K]
      Γ(L.gradedSymmetricAlgebra.obj.X d, ⊤) :=
    { toFun := fun x ↦ (φ_lift x) d
      map_add' := fun x y ↦ by rw [map_add, DirectSum.add_apply]
      map_smul' := fun c x ↦ by
        refine Quotient.inductionOn x fun q ↦ ?_
        change (φ_lift (Ideal.Quotient.mk I (c • q))) d = _
        simp only [φ_lift, Ideal.Quotient.lift_mk, GradedRingHom.coe_toRingHom, Algebra.smul_def,
          MvPolynomial.algebraMap_eq, map_mul, globalSectionRingEvalGradedHom_C, RingHom.id_apply]
        rw [← Algebra.smul_def, DirectSum.smul_apply, Scheme.Modules.base_smul_globalSections]
        rfl }
  let φ_sub : quotientDegSubmodule (k + 1) I d →ₗ[K]
      Γ(L.gradedSymmetricAlgebra.obj.X d, ⊤) :=
    φ_deg.comp (quotientDegSubmodule (k + 1) I d).subtype
  have hφ_inj : Function.Injective φ_sub := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, q, hq, rfl⟩ hx
    change (globalSectionRingEvalGradedHom K L b q) d = 0 at hx
    have hmem : globalSectionRingEvalGradedHom K L b q ∈ L.globalSectionRingGrading d :=
      (globalSectionRingEvalGradedHom K L b).map_mem hq
    obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hmem
    have ha0 : a = 0 := by
      have h1 := congrArg (fun z : L.globalSectionRing ↦ z d) ha
      rw [DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤))] at h1
      exact h1.trans hx
    have hqI : q ∈ I := (mem_globalSectionRingKer_iff K L b q).mpr (by rw [← ha, ha0, map_zero])
    exact Subtype.ext ((Ideal.Quotient.eq_zero_iff_mem).mpr hqI)
  have hφ_surj : Function.Surjective φ_sub := fun y ↦ by
    obtain ⟨q, hq⟩ := hD₁ d (le_trans (le_max_right D₀ D₁) hd) (e12 y)
    refine ⟨⟨Ideal.Quotient.mkₐ K I q.1, q.1, q.2, rfl⟩, e12.injective ?_⟩
    rw [evalPieceToNpow_apply] at hq
    exact hq
  let eDeg := LinearEquiv.ofBijective φ_sub ⟨hφ_inj, hφ_surj⟩
  have hconj_deg : ∀ x, eDeg (quotientDegEndo (k + 1) I Φ hΦ_deg hΦ_I d x) =
      actDegLinear K hσp L_X g d (eDeg x) := by
    rintro ⟨x, q, hq, rfl⟩
    change (globalSectionRingEvalGradedHom K L b (Φ q)) d =
      actDegLinear K hσp L_X g d ((globalSectionRingEvalGradedHom K L b q) d)
    have hmem : globalSectionRingEvalGradedHom K L b q ∈ L.globalSectionRingGrading d :=
      (globalSectionRingEvalGradedHom K L b).map_mem hq
    obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hmem
    have ha' : a = (globalSectionRingEvalGradedHom K L b q) d := by
      have h1 := congrArg (fun z : L.globalSectionRing ↦ z d) ha
      simpa [DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤))]
        using h1
    have hact_eq := congrArg (fun z : L.globalSectionRing ↦ z d)
      (actGlobalSectionRing_globalSectionRingEvalGradedHom hσp L_X g b μ hμ_ne hEig q)
    rw [ha'] at ha
    rw [actDegLinear_apply]
    exact hact_eq.symm.trans
      (congrArg (fun z : L.globalSectionRing ↦ (actGlobalSectionRing hσp L_X g z) d) ha.symm)
  have hconj' : actDegLinear K hσp L_X g d =
      eDeg.conj (quotientDegEndo (k + 1) I Φ hΦ_deg hΦ_I d) := by
    ext y
    rw [LinearEquiv.conj_apply]
    calc actDegLinear K hσp L_X g d y
        = actDegLinear K hσp L_X g d (eDeg (eDeg.symm y)) := by rw [eDeg.apply_symm_apply]
      _ = eDeg (quotientDegEndo (k + 1) I Φ hΦ_deg hΦ_I d (eDeg.symm y)) :=
          (hconj_deg (eDeg.symm y)).symm
  rw [hconj', LinearMap.trace_conj' _ eDeg]
  exact hD₀ d (le_trans (le_max_left D₀ D₁) hd)

private lemma pullbackSectionsActLinear_pow (K : Type u) [Field K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) (g : G) (n : ℕ) (x : Γ((Scheme.Modules.pullback p).obj M, ⊤)) :
    ((pullbackSectionsActLinear (K := K) hσp M g) ^ n) x =
      pullbackSectionsAct hσp M (Scheme.Opens.IsInvariant.top σ) (g ^ n) x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, one_apply_eq_self]
    exact (pullbackSectionsAct_one hσp M (Scheme.Opens.IsInvariant.top σ) x).symm
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', ih x]
    exact (pullbackSectionsAct_mul hσp M (Scheme.Opens.IsInvariant.top σ) g (g ^ n) x).symm

private lemma trace_npow_deg_eq_zero (K : Type u) [Field K] [IsAlgClosed K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    [IsIntegral W] [IsProper (W ↘ Spec (.of K))] {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G) (d : ℕ)
    (hD : LinearMap.trace K _ (actDegLinear K hσp L_X g d) = 0) :
    LinearMap.trace K _ (pullbackSectionsActLinear (K := K) hσp (L_X.npow d).obj g) = 0 := by
  let L := (InvertibleSheaf.pullback p).obj L_X
  let e12 := gradedSymCompToNpowEquiv K L d
  let M := (L.npow d).obj
  let N : W.Modules := (Scheme.Modules.pullback p).obj (L_X.npow d).obj
  let β : N ≅ M := (SheafOfModules.isInvertible W).ι.mapIso (pullbackNpowIso p L_X d)
  let e_pb : Γ(N, ⊤) ≃ₗ[K] Γ(M, ⊤) :=
    { toAddEquiv := (Scheme.Modules.sectionsLinearEquiv β ⊤).toAddEquiv
      map_smul' := fun c x ↦ by
        rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections]
        exact (Scheme.Modules.sectionsLinearEquiv β ⊤).map_smul _ x }
  let f := (σ g⁻¹).asIso.hom
  let α₁ := actDegTransportIso hσp L_X g d
  let α₂ : (Scheme.Modules.pullback f).obj M ≅ M :=
    (Scheme.Modules.pullback f).mapIso β.symm ≪≫
      pullbackActIso hσp (L_X.npow d).obj g ≪≫ β
  let T₁ : Γ(M, ⊤) →ₗ[K] Γ(M, ⊤) := e12.conj (actDegLinear K hσp L_X g d)
  let T₂ : Γ(M, ⊤) →ₗ[K] Γ(M, ⊤) :=
    e_pb.conj (pullbackSectionsActLinear hσp (L_X.npow d).obj g)
  have hT₁_eq : ∀ s : Γ(M, ⊤),
      T₁ s = α₁.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) :=
    fun s ↦ by
    change e12 ((actDegLinear K hσp L_X g d) (e12.symm s)) = _
    exact actDegLinear_conj_eq K hσp L_X g d s
  have hT₂_eq : ∀ s : Γ(M, ⊤),
      T₂ s = α₂.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) :=
    fun s ↦ by
    have hpb_apply : ∀ y, e_pb y = β.hom.app ⊤ y :=
      Scheme.Modules.sectionsLinearEquiv_apply β ⊤
    have hpb_symm : ∀ y, e_pb.symm y = β.inv.app ⊤ y := fun y ↦ by
      apply e_pb.injective
      rw [e_pb.apply_symm_apply, hpb_apply, ← ConcreteCategory.comp_apply,
        ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app,
        ConcreteCategory.id_apply]
    change e_pb (pullbackSectionsActLinear hσp (L_X.npow d).obj g (e_pb.symm s)) = _
    rw [hpb_apply, hpb_symm]
    change β.hom.app ⊤ ((pullbackActIso hσp (L_X.npow d).obj g).hom.app ⊤
      (f.pullbackSectionsLE N ⊤ ⊤ f.preimage_top.ge (β.inv.app ⊤ s))) = _
    simp only [α₂, Iso.trans_hom, Functor.mapIso_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply]
    rw [f.pullbackSectionsLE_naturality _ ⊤ ⊤ f.preimage_top.ge β.symm.hom s]
    rfl
  obtain ⟨c, hc⟩ := exists_eq_smul_of_endo_invertible K (L.npow d) (α₁.inv ≫ α₂.hom)
  have hT₂_smul : T₂ = c • T₁ := by
    ext s
    rw [hT₂_eq, LinearMap.smul_apply, hT₁_eq]
    have hcomp := hc (α₁.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s))
    have hcancel : (α₁.inv ≫ α₂.hom).app ⊤
        (α₁.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s)) =
        α₂.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        inv_app_hom_app α₁ ⊤ _]
    exact (hcomp.symm.trans hcancel).symm
  have htr_T₁ : LinearMap.trace K Γ(M, ⊤) T₁ = 0 := by
    dsimp only [T₁]
    rw [LinearMap.trace_conj' (actDegLinear K hσp L_X g d) e12]
    exact hD
  have htr_T₂ : LinearMap.trace K Γ(M, ⊤) T₂ = 0 := by
    rw [hT₂_smul, map_smul, htr_T₁, smul_zero]
  dsimp only [T₂] at htr_T₂
  rw [← LinearMap.trace_conj' (pullbackSectionsActLinear hσp (L_X.npow d).obj g) e_pb]
  exact htr_T₂

theorem trace_pullbackSectionsActLinear_npow_eq_zero (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over W (Spec (.of K))]
    [IsIntegral W] [IsProper (W ↘ Spec (.of K))] {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] [Finite G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : Spec (.of K) ⟶ W,
      x ≫ (W ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) → x ≫ (σ g).asIso.hom ≠ x)
    (L_X : InvertibleSheaf X) (hVL : ((InvertibleSheaf.pullback p).obj L_X).IsVeryAmple K)
    {k : ℕ} (hk : 1 ≤ k) (hk_dim : Module.finrank K
      Γ(((InvertibleSheaf.pullback p).obj L_X).obj, ⊤) = k + 1)
    {g : G} (hg : g ≠ 1) :
    ∃ D : ℕ, ∀ d ≥ D,
      LinearMap.trace K _ (pullbackSectionsActLinear hσp (L_X.npow d).obj g) = 0 := by
  classical
  let L := (InvertibleSheaf.pullback p).obj L_X
  have hpos : 0 < Module.finrank K Γ(L.obj, ⊤) := by rw [hk_dim]; omega
  have _ : FiniteDimensional K Γ(L.obj, ⊤) := Module.finite_of_finrank_pos hpos
  let e : ℕ := orderOf g
  have he : 1 ≤ e := orderOf_pos g
  let T : Γ(L.obj, ⊤) →ₗ[K] Γ(L.obj, ⊤) :=
    pullbackSectionsActLinear (K := K) hσp L_X.obj g
  have hpow : T ^ e = 1 := by
    ext s
    rw [one_apply_eq_self]
    refine (pullbackSectionsActLinear_pow K hσp L_X.obj g e s).trans ?_
    rw [pow_orderOf_eq_one]
    exact pullbackSectionsAct_one hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) s
  obtain ⟨b₀, μ₀, hμ₀_pow, hEig₀⟩ := exists_eigenbasis_of_pow_eq_one T he hpow
  let b := b₀.reindex (Fin.castOrderIso hk_dim).toEquiv
  let μ := fun i : Fin (k + 1) ↦ μ₀ ((Fin.castOrderIso hk_dim).toEquiv.symm i)
  have hμ_pow : ∀ i, μ i ^ e = 1 := fun i ↦ hμ₀_pow _
  have hμ_ne : ∀ i, μ i ≠ 0 := fun i hi ↦ by
    have h1 := hμ_pow i
    rw [hi, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  have hEig : ∀ i,
      pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g (b i) =
        μ i • b i := by
    intro i
    rw [Module.Basis.reindex_apply]
    exact hEig₀ ((Fin.castOrderIso hk_dim).toEquiv.symm i)
  obtain ⟨D, hD⟩ := trace_actDegLinear_eq_zero K hσp hfree L_X hVL hk b hg he
    μ hμ_ne hμ_pow hEig
  exact ⟨D, fun d hd ↦ trace_npow_deg_eq_zero K hσp L_X g d (hD d hd)⟩

end TraceVanishing

section FreeQuotientTrivial

private lemma eq_of_nat_ge_eval_eq (P Q : ℚ[X]) (D : ℕ)
    (h : ∀ d : ℕ, D ≤ d → P.eval (d : ℚ) = Q.eval (d : ℚ)) : P = Q := by
  by_contra hne
  have hsub : (P - Q) ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℕ := (Finset.range (D + (P - Q).natDegree + 1)).filter (D ≤ ·)
  have hcard : S.card = (P - Q).natDegree + 1 := by
    have hs : S = Finset.Ico D (D + (P - Q).natDegree + 1) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hs, Nat.card_Ico]
    omega
  let R : Finset ℚ := S.image Nat.cast
  have hR_card : R.card = S.card :=
    Finset.card_image_of_injective S Nat.cast_injective
  have hR_sub : R ⊆ (P - Q).roots.toFinset := fun x hx ↦ by
    rw [Finset.mem_image] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    rw [Finset.mem_filter] at hd
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h d hd.2, sub_self]
  have hle : R.card ≤ (P - Q).roots.card :=
    (Finset.card_le_card hR_sub).trans (Multiset.toFinset_card_le _)
  have hdeg := Polynomial.card_roots' (P - Q)
  omega

private lemma finiteDimensional_globalSections_of_isAmple (K : Type u) [Field K]
    {W : Scheme.{u}} [W.Over (Spec (.of K))] [IsProper (W ↘ Spec (.of K))]
    (A : InvertibleSheaf W) (hA : A.IsAmple) (M : InvertibleSheaf W) :
    Module.Finite K Γ(M.obj, ⊤) := by
  have _ : IsNoetherian (Spec (.of K)) := inferInstance
  have _ : IsNoetherian W := isNoetherian_of_finiteType (W ↘ Spec (.of K))
  have _ : IsLocallyNoetherian W := inferInstance
  have _ : M.obj.IsQuasicoherent :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := W.ringCatSheaf) M.obj := M.property
    let F : _root_.SheafOfModules W.ringCatSheaf := M.obj
    inferInstanceAs F.IsQuasicoherent
  have _ : M.obj.IsFiniteType :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := W.ringCatSheaf) M.obj := M.property
    let F : _root_.SheafOfModules W.ringCatSheaf := M.obj
    inferInstanceAs F.IsFiniteType
  have _ : M.obj.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType M.obj).mpr
      ⟨inferInstance, inferInstance⟩
  have _ : Module.Finite K (Scheme.Modules.Cohomology M.obj 0) :=
    serre_finiteness_of_isAmple (R := K) A hA M.obj 0
  exact Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv K W M.obj)

theorem subsingleton_of_free_quotient_isSmoothFanoOver (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over W (Spec (.of K))]
    [X.IsSmoothProjectiveVarietyOver K] [X.IsSmoothFanoOver K]
    [IsIntegral W] {p : W ⟶ X} [p.IsOver (Spec (.of K))] [IsFinite p] [Etale p]
    {G : Type*} [Group G] [Finite G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (hbasis : ∀ (x : X) (O : X.Opens), x ∈ O →
      ∃ U : X.Opens, x ∈ U ∧ U ≤ O ∧ IsAffineOpen U ∧ IsAffineOpen (p ⁻¹ᵁ U) ∧
        Function.Injective (p.app U).hom ∧
        (∀ b : Γ(W, p ⁻¹ᵁ U),
          (let _ := Scheme.sectionsMulSemiringAction σ (preimage_isInvariant_of_comp_eq hσp U)
            ∀ g : G, g • b = b) → b ∈ Set.range (p.app U).hom))
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : Spec (.of K) ⟶ W,
      x ≫ (W ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) → x ≫ (σ g).asIso.hom ≠ x) :
    Subsingleton G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hσ_over : ∀ g : G, ((σ g).asIso.hom).IsOver (Spec (.of K)) := fun g ↦
    isOver_of_comp_eq (hσp g)
  have _ : IsIntegral X :=
    (inferInstance : X.IsSmoothProjectiveVarietyOver K).toIsSmoothVarietyOver.toIsVarietyOver
      |>.toIsIntegral
  have hp_ne : Nonempty W := inferInstance
  obtain ⟨hFanoW, hProjW⟩ := isSmoothFanoOver_and_isProjective_of_finite_etale K
    (inferInstance : X.IsSmoothFanoOver K) p hp_ne
  have _ : IsProper (W ↘ Spec (.of K)) := hFanoW.isProper
  have _ : IsSeparated (W ↘ Spec (.of K)) := inferInstance
  have _ : LocallyOfFiniteType (W ↘ Spec (.of K)) := by
    rw [← comp_over p (Spec (.of K))]
    infer_instance
  have _ : QuasiCompact (W ↘ Spec (.of K)) := by
    rw [← comp_over p (Spec (.of K))]
    infer_instance
  have _ : CompactSpace W :=
    ⟨by simpa using (W ↘ Spec (.of K)).isCompact_preimage (U := ⊤) isCompact_univ⟩
  have _ : Smooth (W ↘ Spec (.of K)) := hFanoW.smooth
  have _ : W.IsVarietyOver K := ⟨inferInstance⟩
  have _ : W.IsSmoothVarietyOver K := ⟨⟩
  have _ : W.IsSmoothProjectiveVarietyOver K :=
    { toIsSmoothVarietyOver := inferInstance
      toIsProjectiveOver := hProjW }
  let _ : W.IsSmoothFanoOver K := hFanoW
  obtain ⟨mX, _, hmXVA⟩ :=
    (inferInstance : X.IsSmoothFanoOver K).isAmple_anticanonicalClass
      |>.exists_forall_ge_pow_isVeryAmple K
  obtain ⟨mW, _, hmWVA⟩ :=
    hFanoW.isAmple_anticanonicalClass.exists_forall_ge_pow_isVeryAmple K
  let m₁ := max (max mX mW) 1
  have hm₁ : 1 ≤ m₁ := le_max_right _ 1
  let L_X : InvertibleSheaf X := (anticanonicalSheaf K X).npow m₁
  let L : InvertibleSheaf W := (InvertibleSheaf.pullback p).obj L_X
  let LW : InvertibleSheaf W := (anticanonicalSheaf K W).npow m₁
  have hLW_iso : L ≅ LW :=
    (pullbackNpowIso p (anticanonicalSheaf K X) m₁) ≪≫
      npowCongr (anticanonicalSheafPullbackEtaleIso K p).symm m₁
  have hLW_va : LW.IsVeryAmple K := by
    have hLW_mk : LineBundleClass.mk LW = (anticanonicalClass K W) ^ m₁ := by
      rw [InvertibleSheaf.mk_npow, anticanonicalClass_def]
    exact LineBundleClass.isVeryAmple_mk_iff.mp
      (hLW_mk ▸ hmWVA m₁ (le_trans (le_max_right mX mW) (le_max_left _ 1)))
  have hL_va : L.IsVeryAmple K :=
    (InvertibleSheaf.isVeryAmple_iff_of_iso_sheaf (R := K) hLW_iso).mpr hLW_va
  have _ : FiniteDimensional K Γ(L.obj, ⊤) :=
    finiteDimensional_globalSections_of_isAmple K L hL_va.isAmple L
  by_cases hdim1 : Module.finrank K Γ(L.obj, ⊤) = 1
  · let b1 := Module.finBasisOfFinrankEq K Γ(L.obj, ⊤) hdim1
    exact subsingleton_of_finrank_eq_one K L hL_va b1 σ hσ_over hfree
  · have hdim_pos : 0 < Module.finrank K Γ(L.obj, ⊤) := by
      have hvA :=
        (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion_toProjectiveSpace K).mp hL_va
      obtain ⟨r, s, hs, _⟩ := hvA
      have hgen := InvertibleSheaf.isGeneratingSectionFamily_iff.mp hs
      have hne0 : ∃ i : Fin (r + 1), s i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hbot : ∀ i, L.obj.nonvanishingLocus (s i) = ⊥ := fun i ↦ by
          rw [hall i]
          exact Scheme.Modules.nonvanishingLocus_zero ⊤
        simp_rw [hbot, ciSup_const] at hgen
        exact Set.notMem_empty _ (show hp_ne.some ∈ (⊥ : W.Opens).1 from
          hgen ▸ TopologicalSpace.Opens.mem_top hp_ne.some)
      obtain ⟨i, hi⟩ := hne0
      have _ : Nontrivial Γ(L.obj, ⊤) := ⟨⟨s i, 0, hi⟩⟩
      exact Module.finrank_pos
    let k := Module.finrank K Γ(L.obj, ⊤) - 1
    have hk : 1 ≤ k := by omega
    have hk_dim : Module.finrank K Γ(L.obj, ⊤) = k + 1 := by omega
    have hDg : ∀ g : G, ∃ Dg : ℕ, g ≠ 1 → ∀ d ≥ Dg,
        LinearMap.trace K _ (pullbackSectionsActLinear hσp (L_X.npow d).obj g) = 0 := by
      intro g
      by_cases hg : g = 1
      · exact ⟨0, fun hne ↦ (hne hg).elim⟩
      · obtain ⟨Dg, hDg⟩ := trace_pullbackSectionsActLinear_npow_eq_zero K hσp hfree L_X hL_va
          hk hk_dim hg
        exact ⟨Dg, fun _ ↦ hDg⟩
    choose Dg hDg using hDg
    let D := Finset.univ.sup Dg
    let n := X.varietyDim K
    have _ : SmoothOfRelativeDimension n (X ↘ Spec (.of K)) :=
      Scheme.IsSmoothVarietyOver.smoothOfRelativeDimension K
    have hcomp_W : p ≫ (X ↘ Spec (.of K)) = (W ↘ Spec (.of K)) := comp_over p (Spec (.of K))
    have h0n : SmoothOfRelativeDimension (0 + n) (p ≫ (X ↘ Spec (.of K))) := inferInstance
    have _ : SmoothOfRelativeDimension n (W ↘ Spec (.of K)) :=
      hcomp_W ▸ ((zero_add n) ▸ h0n)
    have h_hilb_X := hilbertPoly_fano_eval_nat_and_zero K n m₁ hm₁ (Z := X)
    have h_hilb_W := hilbertPoly_fano_eval_nat_and_zero K n m₁ hm₁ (Z := W)
    have h_agree : ∀ d ≥ D,
        (hilbertPoly K n (𝟙_ W.Modules) LW).eval (d : ℚ) =
          ((Fintype.card G : ℚ) * (hilbertPoly K n (𝟙_ X.Modules) L_X).eval (d : ℚ)) := by
      intro d hd
      rw [h_hilb_W.1 d, h_hilb_X.1 d]
      have hiso_d : ((Scheme.Modules.pullback p).obj (L_X.npow d).obj) ≅ (LW.npow d).obj :=
        ((SheafOfModules.isInvertible W).ι.mapIso
          ((pullbackNpowIso p L_X d) ≪≫ npowCongr hLW_iso d))
      have hfin_W : Module.finrank K Γ((LW.npow d).obj, ⊤) =
          Module.finrank K Γ((Scheme.Modules.pullback p).obj (L_X.npow d).obj, ⊤) := by
        let eW : Γ((Scheme.Modules.pullback p).obj (L_X.npow d).obj, ⊤) ≃ₗ[K]
            Γ((LW.npow d).obj, ⊤) :=
          { toAddEquiv := (Scheme.Modules.sectionsLinearEquiv hiso_d ⊤).toAddEquiv
            map_smul' := fun c x ↦ by
              rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections]
              exact (Scheme.Modules.sectionsLinearEquiv hiso_d ⊤).map_smul _ x }
        exact eW.finrank_eq.symm
      rw [hfin_W]
      have _ : FiniteDimensional K Γ((Scheme.Modules.pullback p).obj (L_X.npow d).obj, ⊤) :=
        finiteDimensional_globalSections_of_isAmple K L hL_va.isAmple
          ((InvertibleSheaf.pullback p).obj (L_X.npow d))
      have htr : ∀ g : G, g ≠ 1 →
          LinearMap.trace K _ (pullbackSectionsActLinear (K := K) hσp (L_X.npow d).obj g) = 0 :=
        fun g hg ↦ hDg g hg d (le_trans (Finset.le_sup (Finset.mem_univ g)) hd)
      have h1_act :
          pullbackSectionsActLinear (K := K) hσp (L_X.npow d).obj (1 : G) = LinearMap.id :=
        LinearMap.ext fun s ↦
          pullbackSectionsAct_one hσp (L_X.npow d).obj (Scheme.Opens.IsInvariant.top σ) s
      have hmul_act : ∀ g h : G,
          pullbackSectionsActLinear (K := K) hσp (L_X.npow d).obj (g * h) =
            (pullbackSectionsActLinear (K := K) hσp (L_X.npow d).obj g).comp
              (pullbackSectionsActLinear (K := K) hσp (L_X.npow d).obj h) :=
        fun g h ↦ LinearMap.ext fun s ↦
          pullbackSectionsAct_mul hσp (L_X.npow d).obj (Scheme.Opens.IsInvariant.top σ) g h s
      have hcard_mul := finrank_eq_card_mul_finrank_fixedPoints
        (pullbackSectionsActLinear (K := K) hσp (L_X.npow d).obj) h1_act hmul_act htr
      have hsub_eq :
          fixedPointSubmodule (pullbackSectionsActLinear (K := K) hσp (L_X.npow d).obj) =
            invariantPullbackSectionsSubmodule (K := K) hσp (L_X.npow d).obj :=
        rfl
      have hinv_eq :=
        (invariantGlobalSectionsLinearEquiv (K := K) hσp hbasis (L_X.npow d).obj).finrank_eq
      rw [hcard_mul, hsub_eq, hinv_eq]
      push_cast
      ring
    have hpoly_eq : hilbertPoly K n (𝟙_ W.Modules) LW =
        Polynomial.C (Fintype.card G : ℚ) * hilbertPoly K n (𝟙_ X.Modules) L_X := by
      refine eq_of_nat_ge_eval_eq _ _ D fun d hd ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact h_agree d hd
    have hev0 := congrArg (fun P : ℚ[X] ↦ P.eval 0) hpoly_eq
    rw [h_hilb_W.2, Polynomial.eval_mul, Polynomial.eval_C, h_hilb_X.2, mul_one] at hev0
    have hcard_one : Fintype.card G = 1 := by exact_mod_cast hev0.symm
    exact Fintype.card_le_one_iff_subsingleton.mp hcard_one.le

end FreeQuotientTrivial

end

end AlgebraicGeometry
