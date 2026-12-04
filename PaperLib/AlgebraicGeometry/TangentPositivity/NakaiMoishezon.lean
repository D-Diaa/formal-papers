/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.SerreCriterion
import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents

/-!
# Nakai–Moishezon Criterion for Ampleness

This module proves the Nakai–Moishezon numerical criterion for ampleness of an invertible sheaf
`L` on a proper scheme `X` over an infinite field `k` carrying an auxiliary ample invertible sheaf
`H`: if `Δ_{L|_Z, …, L|_Z}(𝒪_Z) > 0` for every integral closed subscheme
`Z = closedPointClosure η` of positive dimension `r ≥ 1`, then `L` is ample.

## Main Results

* `AlgebraicGeometry.snapperDiff_replicate_zpow`: homogeneity of the diagonal Snapper–Kleiman
  intersection number `Δ_{(L^m)^d}(M) = m^d Δ_{L^d}(M)`.
* `AlgebraicGeometry.isAmple_of_nakaiMoishezon`: the Nakai–Moishezon criterion for ampleness.

## Proof Outline

By `isAmple_of_forall_closedIntegral` and strong induction on `d ≥ dim X`, we reduce to an
integral proper `k`-scheme `Z` of dimension `r + 1 ≥ 1` on which `L|_D` is ample for every
effective Cartier divisor `D` on `Z` and `Δ_{L^{r+1}}(𝒪_Z) > 0`.
1. Using two globally generated twists `H^a` and `L ⊗ H^a`, we cut out effective Cartier divisors
   `A, B` and use Serre vanishing on `A` and `B` to prove `h^q(Z, L^m)` is constant for `m ≫ 0`
   and `q ≥ 2`; comparing with the Hilbert polynomial `hilbertPoly` yields a nonzero global
   section `s ∈ Γ(Z, L^m)` for some `m ≥ 1`.
2. Setting `N := L^m` and `I := zeroLocusIdealSheaf s`, Serre vanishing and global generation of
   `N|_D` on `D := I.subscheme` make `h¹(Z, N^t)` eventually constant, giving surjective
   restriction `Γ(Z, N^{k₁}) ↠ Γ(D, N^{k₁}|_D)` and hence global generation of `M := N^{k₁}`.
3. The induced proper morphism `f : Z ⟶ ℙ^ℓ_k` has finite fibers over every closed point (since
   `M` is trivial on every integral closed subscheme contracted by `f`, forcing dimension `0`),
   so Zariski's Main Theorem (`IsFinite.of_isProper_of_locallyQuasiFinite`) yields `IsFinite f`,
   whence `M ≅ f^* 𝒪(1)` is ample and therefore `L` is ample.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry

section Helpers

private noncomputable def trivOne (X : Scheme.{u}) (U : X.Opens) :
    Γ((InvertibleSheaf.trivial X).obj, U) :=
  (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))

private lemma nonvanishingLocus_trivOne {X : Scheme.{u}} (U : X.Opens) :
    (InvertibleSheaf.trivial X).obj.nonvanishingLocus (trivOne X U) = U :=
  (Scheme.Modules.nonvanishingLocus_hom_app
    (InvertibleSheaf.trivialObjIsoUnit X).symm (1 : Γ(X, U))).trans
    ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(X, U))).trans X.basicOpen_one)

private noncomputable def isoOfMkEq {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (h : LineBundleClass.mk L₁ = LineBundleClass.mk L₂) : L₁.obj ≅ L₂.obj :=
  (LineBundleClass.mk_eq_mk_iff.mp h).some

private noncomputable def isoTensorProductObj {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    (L₁.tensorProduct L₂).obj ≅ L₁.obj ⊗ L₂.obj :=
  InvertibleSheaf.tensorProductObjIso L₁ L₂

private lemma isCoherent_invertibleObj {X : Scheme.{u}} [IsLocallyNoetherian X]
    (L : InvertibleSheaf X) : L.obj.IsCoherent := by
  have _ : L.obj.IsFinitePresentation := ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property.2
  have _ : (𝟙_ X.Modules ⊗ L.obj).IsCoherent :=
    Scheme.Modules.isCoherent_tensorObj_of_left (𝟙_ X.Modules) L.obj
  exact Scheme.Modules.IsCoherent.of_iso (λ_ L.obj)

private lemma mk_pullback_zpow {Z X : Scheme.{u}} (f : Z ⟶ X) (L : InvertibleSheaf X) (m : ℤ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback f).obj (L.zpow m)) =
      LineBundleClass.mk (((InvertibleSheaf.pullback f).obj L).zpow m) := by
  rw [← LineBundleClass.pullback_mk, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply,
    ← LineBundleClass.pullbackHom_apply, map_zpow]

private lemma forall₂_replicate {α : Type*} {R : α → α → Prop} (n : ℕ) {a b : α} (h : R a b) :
    List.Forall₂ R (List.replicate n a) (List.replicate n b) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons h ih

private noncomputable def cohomologyIsoEquiv (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {M N : X.Modules} (e : M ≅ N) (q : ℕ) :
    Cohomology M q ≃ₗ[k] Cohomology N q :=
  LinearEquiv.ofLinearMap
    (Scheme.Modules.cohomologyMapBaseLinear k X e.hom q)
    (Scheme.Modules.cohomologyMapBaseLinear k X e.inv q)
    (by
      rw [← Scheme.Modules.cohomologyMapBaseLinear_comp, Iso.inv_hom_id,
        Scheme.Modules.cohomologyMapBaseLinear_id])
    (by
      rw [← Scheme.Modules.cohomologyMapBaseLinear_comp, Iso.hom_inv_id,
        Scheme.Modules.cohomologyMapBaseLinear_id])

private lemma exists_fixed_of_antitone_nat (f : ℕ → ℕ) (hf : Antitone f) :
    ∃ n : ℕ, f (n + 1) = f n := by
  by_contra hall
  push Not at hall
  have hlt : ∀ n : ℕ, f (n + 1) < f n := fun n ↦
    lt_of_le_of_ne (hf (Nat.le_succ n)) (hall n)
  have hdec : ∀ n : ℕ, f n + n ≤ f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hlt n
      omega
  have := hdec (f 0 + 1)
  omega

private lemma eulerCharBelow_eq_sum (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (M : X.Modules) (N : ℕ) :
    eulerCharBelow k X M N =
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank k (Cohomology M i) : ℤ) := by
  induction N with
  | zero => simp [eulerCharBelow_zero]
  | succ N ih => rw [eulerCharBelow_succ, ih, Finset.sum_range_succ]

private lemma polynomial_tendsto_gt_of_coeff_top_pos (p : Polynomial ℚ) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : p.natDegree ≤ d) (hpos : 0 < p.coeff d) (C : ℚ) (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ C < p.eval (m : ℚ) := by
  let B : ℚ := ∑ i ∈ Finset.range d, |p.coeff i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((B + |C| + 1) / p.coeff d)
  let m : ℕ := max (max m₀ 1) M₀
  refine ⟨m, le_trans (le_max_left m₀ 1) (le_max_left _ _), ?_⟩
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by
    have : 1 ≤ m := le_trans (le_max_right m₀ 1) (le_max_left _ _)
    exact_mod_cast this
  have hM : (B + |C| + 1) / p.coeff d < (m : ℚ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_right (max m₀ 1) M₀)
  have hm_mul : B + |C| + 1 < p.coeff d * (m : ℚ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hpos).mp hM
  have heval : p.eval (m : ℚ) =
      p.coeff d * (m : ℚ) ^ d + ∑ i ∈ Finset.range d, p.coeff i * (m : ℚ) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ, add_comm]
  have hlow : -(B * (m : ℚ) ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, p.coeff i * (m : ℚ) ^ i := by
    have h1 : |∑ i ∈ Finset.range d, p.coeff i * (m : ℚ) ^ i| ≤ B * (m : ℚ) ^ (d - 1) := by
      calc
        |∑ i ∈ Finset.range d, p.coeff i * (m : ℚ) ^ i|
          ≤ ∑ i ∈ Finset.range d, |p.coeff i * (m : ℚ) ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |p.coeff i| * (m : ℚ) ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℚ) ≤ (m : ℚ) from Nat.cast_nonneg m)]
        _ ≤ ∑ i ∈ Finset.range d, |p.coeff i| * (m : ℚ) ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hid : i ≤ d - 1 := by
              have := Finset.mem_range.mp hi
              omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 hid) (abs_nonneg _)
        _ = B * (m : ℚ) ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    exact neg_le_of_abs_le h1
  have hpow : (m : ℚ) ^ d = (m : ℚ) * (m : ℚ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hpow_ge : (1 : ℚ) ≤ (m : ℚ) ^ (d - 1) := one_le_pow₀ hm1
  have hdiff : (|C| + 1) * (m : ℚ) ^ (d - 1) <
      (p.coeff d * (m : ℚ) - B) * (m : ℚ) ^ (d - 1) :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have hC_lt : C < (|C| + 1) * (m : ℚ) ^ (d - 1) := by
    have h1 : C ≤ |C| := le_abs_self C
    have h2 : |C| + 1 ≤ (|C| + 1) * (m : ℚ) ^ (d - 1) :=
      le_mul_of_one_le_right (by positivity) hpow_ge
    linarith
  rw [heval, hpow]
  linarith

private lemma finrank_cohomology_eq_of_shortExact_vanish (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)
    (h1 : Subsingleton (Cohomology S.X₃ q)) (h2 : Subsingleton (Cohomology S.X₃ (q + 1))) :
    Module.finrank k (Cohomology S.X₁ (q + 1)) = Module.finrank k (Cohomology S.X₂ (q + 1)) := by
  let f : Cohomology S.X₁ (q + 1) →ₗ[k] Cohomology S.X₂ (q + 1) :=
    Scheme.Modules.cohomologyMapBaseLinear k X S.f (q + 1)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hx' : cohomologyMap S.f (q + 1) x = 0 := by
      rw [LinearMap.mem_ker, Scheme.Modules.cohomologyMapBaseLinear_apply,
        cohomologyFunctor_map] at hx
      exact hx
    have hex := Scheme.Modules.exact_cohomologyδ_cohomologyMap hS q (q + 1) rfl
    obtain ⟨y, hy⟩ := (hex x).mp hx'
    have hy0 : y = 0 := Subsingleton.elim _ _
    rw [hy0, map_zero] at hy
    exact hy.symm
  have hsurj : Function.Surjective f := by
    intro y
    have hex := Scheme.Modules.exact_cohomologyMap_cohomologyMap hS (q + 1)
    obtain ⟨a, ha⟩ := (hex y).mp (Subsingleton.elim _ _)
    exact ⟨a, by rwa [Scheme.Modules.cohomologyMapBaseLinear_apply, cohomologyFunctor_map]⟩
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq

private lemma mem_zeroLocus_iff_fromSpec_mem_support {X : Scheme.{u}}
    {I : X.IdealSheafData} {U : X.affineOpens} (hU : IsAffineOpen U.1) {a : Γ(X, U)}
    (hIa : I.ideal U = Ideal.span {a}) (q : Spec Γ(X, U)) :
    q ∈ (Spec Γ(X, U)).zeroLocus {(Scheme.ΓSpecIso Γ(X, U)).inv a} ↔
      hU.fromSpec q ∈ (I.support : Set X) := by
  have hqU : hU.fromSpec q ∈ U.1 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact Set.mem_range_self q
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hqU, hIa,
    Scheme.mem_zeroLocus_iff, Scheme.mem_zeroLocus_iff]
  constructor
  · intro hq f hf
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hf
    intro hmem
    have hmem' : hU.fromSpec q ∈ X.basicOpen a := by
      rw [X.basicOpen_mul] at hmem
      exact hmem.1
    have hmem'' : q ∈ (Spec Γ(X, U)).basicOpen ((Scheme.ΓSpecIso Γ(X, U)).inv a) := by
      rw [← hU.fromSpec_preimage_basicOpen']
      exact hmem'
    exact hq _ rfl hmem''
  · intro hq f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    intro hmem
    rw [← hU.fromSpec_preimage_basicOpen'] at hmem
    exact hq a (Ideal.mem_span_singleton_self a) hmem

private lemma genericPoint_notMem_support_of_isEffectiveCartier {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    genericPoint X ∉ (I.support : Set X) := by
  intro hmem
  obtain ⟨U, hxU, a, ha, hIa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI
    (genericPoint X)
  let hU : IsAffineOpen U.1 := U.2
  let p₀ : Spec Γ(X, U) := hU.isoSpec.hom ⟨genericPoint X, hxU⟩
  have _ : Nonempty (Spec Γ(X, U)) := ⟨p₀⟩
  have _ : IsIntegral (Spec Γ(X, U)) := isIntegral_of_isOpenImmersion hU.fromSpec
  let a' : Γ(Spec Γ(X, U), ⊤) := (Scheme.ΓSpecIso Γ(X, U)).inv a
  have ha'0 : a' ≠ 0 := by
    intro h0
    have h0' : a = 0 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X, U)).inv).1
      (by simpa [a'] using h0)
    have _ : Nontrivial Γ(X, U) :=
      ⟨⟨1, 0, fun h ↦ p₀.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ (h ▸ p₀.asIdeal.zero_mem) isUnit_one)⟩⟩
    have h01 : a • (0 : Γ(X, U)) = a • (1 : Γ(X, U)) := by simp [h0']
    exact zero_ne_one (ha h01)
  let g' : Spec Γ(X, U) := hU.primeIdealOf ⟨genericPoint X, hxU⟩
  have hg'_eq : g' = genericPoint (Spec Γ(X, U)) := by
    apply TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
    rw [← Order.coheight_eq_zero, ← coheight_eq_of_isOpenImmersion hU.fromSpec,
      hU.fromSpec_primeIdealOf ⟨genericPoint X, hxU⟩, Order.coheight_eq_zero]
    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hg'_zero : genericPoint (Spec Γ(X, U)) ∈ (Spec Γ(X, U)).zeroLocus {a'} := by
    rw [← hg'_eq, mem_zeroLocus_iff_fromSpec_mem_support hU hIa,
      hU.fromSpec_primeIdealOf ⟨genericPoint X, hxU⟩]
    exact hmem
  exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_notMem_zeroLocus ha'0 hg'_zero

private lemma finite_of_isClosed_of_forall_isClosed_singleton {α : Type*}
    [TopologicalSpace α] [NoetherianSpace α] [QuasiSober α]
    {F : Set α} (hF : IsClosed F) (hpt : ∀ x ∈ F, IsClosed ({x} : Set α)) :
    F.Finite := by
  have hcomp_fin : (irreducibleComponents F).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hcomp_sub : ∀ C ∈ irreducibleComponents F, C.Finite := by
    intro C hC
    have hC_closed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
    have hC_img_irr : IsIrreducible (Subtype.val '' C) :=
      hC.1.image Subtype.val continuous_subtype_val.continuousOn
    have hC_img_closed : IsClosed (Subtype.val '' C) :=
      hF.isClosedEmbedding_subtypeVal.isClosedMap C hC_closed
    obtain ⟨η, hη⟩ := QuasiSober.sober hC_img_irr hC_img_closed
    have hη_mem : η ∈ Subtype.val '' C := hη ▸ subset_closure rfl
    have hη_F : η ∈ F := by
      obtain ⟨⟨y, hyF⟩, _, rfl⟩ := hη_mem
      exact hyF
    have hcl_eq : Subtype.val '' C = {η} := by
      rw [← hη, (hpt η hη_F).closure_eq]
    refine Set.Subsingleton.finite fun a ha b hb ↦ ?_
    apply Subtype.ext
    have ha' : a.1 ∈ ({η} : Set α) := hcl_eq ▸ ⟨a, ha, rfl⟩
    have hb' : b.1 ∈ ({η} : Set α) := hcl_eq ▸ ⟨b, hb, rfl⟩
    exact ha'.trans hb'.symm
  have huniv_fin : (Set.univ : Set F).Finite := by
    rw [← sUnion_irreducibleComponents]
    exact hcomp_fin.sUnion hcomp_sub
  have _ : Finite F := Set.finite_univ_iff.mp huniv_fin
  exact Set.toFinite F

end Helpers

/-! ### 1. Homogeneity of Diagonal Snapper–Kleiman Intersection Numbers -/

section Homogeneity

variable (k : Type u) [Field k]

/-- Diagonal homogeneity of the Snapper–Kleiman intersection number:
`Δ_{(L^m)^d}(M) = m^d · Δ_{L^d}(M)` whenever `supportDim M ≤ d`. -/
theorem snapperDiff_replicate_zpow [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    (d : ℕ) (M : X.Modules) [M.IsCoherent] (hdim : supportDim M ≤ (d : WithBot ℕ∞))
    (L : InvertibleSheaf X) (m : ℤ) :
    snapperDiff k (List.replicate d (L.zpow m)) M =
      m ^ d * snapperDiff k (List.replicate d L) M := by
  have hgen : ∀ (a b : ℕ), a + b = d →
      snapperDiff k (List.replicate a (L.zpow m) ++ List.replicate b L) M =
        m ^ a * snapperDiff k (List.replicate (a + b) L) M := by
    intro a
    induction a with
    | zero =>
      intro b _
      simp
    | succ a ih =>
      intro b hab
      have hlen : (List.replicate a (L.zpow m) ++ List.replicate b L).length = a + b := by
        simp
      have hdim_tail : supportDim M ≤
          (((List.replicate a (L.zpow m) ++ List.replicate b L).length + 1 : ℕ) : WithBot ℕ∞) := by
        rw [hlen]
        have : a + b + 1 = d := by omega
        rwa [this]
      rw [List.replicate_succ, List.cons_append,
        snapperDiff_zpow_left k H hH L m _ M hdim_tail]
      have hperm : (L :: (List.replicate a (L.zpow m) ++ List.replicate b L)).Perm
          (List.replicate a (L.zpow m) ++ List.replicate (b + 1) L) := by
        have h1 : (L :: (List.replicate a (L.zpow m) ++ List.replicate b L)).Perm
            (List.replicate a (L.zpow m) ++ L :: List.replicate b L) :=
          List.perm_middle.symm
        simpa [List.replicate_succ] using h1
      rw [snapperDiff_perm k hperm, ih (b + 1) (by omega), pow_succ', mul_assoc]
      congr 2
      have heq : a + (b + 1) = a + 1 + b := by omega
      rw [heq]
  simpa using hgen d 0 (add_zero d)

end Homogeneity

/-! ### 2. Nakai–Moishezon Criterion for Ampleness -/

section NakaiMoishezon

variable (k : Type u) [Field k]

/-- **Nakai–Moishezon criterion for ampleness**: on a proper `k`-scheme `X` over an infinite
field `k` carrying an auxiliary ample invertible sheaf `H`, an invertible sheaf `L` is ample
if `0 < Δ_{L|_Z, …, L|_Z}(𝒪_Z)` for every integral closed subscheme `Z = closedPointClosure η`
of positive dimension `r ≥ 1`. -/
theorem isAmple_of_nakaiMoishezon [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    (L : InvertibleSheaf X)
    (hpos : ∀ (η : X) (r : ℕ), 1 ≤ r →
      topologicalKrullDim (closedPointClosure η) = (r : WithBot ℕ∞) →
      0 < snapperDiff k
        (List.replicate r ((InvertibleSheaf.pullback (closedPointClosureι η)).obj L))
        (𝟙_ (closedPointClosure η).Modules)) :
    L.IsAmple := by
  -- Strong induction on the dimension bound `d : ℕ`.
  suffices hind : ∀ (d : ℕ) (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
      [IsProper (Y ↘ Spec (.of k))],
      topologicalKrullDim Y ≤ (d : WithBot ℕ∞) →
      ∀ (HY : InvertibleSheaf Y), HY.IsAmple →
      ∀ (LY : InvertibleSheaf Y),
      (∀ (η : Y) (r : ℕ), 1 ≤ r →
        topologicalKrullDim (closedPointClosure η) = (r : WithBot ℕ∞) →
        0 < snapperDiff k
          (List.replicate r ((InvertibleSheaf.pullback (closedPointClosureι η)).obj LY))
          (𝟙_ (closedPointClosure η).Modules)) →
      LY.IsAmple by
    have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
    have hdim_ne : topologicalKrullDim X ≠ ⊤ :=
      topologicalKrullDim_ne_top_of_locallyOfFiniteType (X ↘ Spec (.of k))
    cases hdim : topologicalKrullDim X with
    | bot => exact hind 0 X (hdim ▸ bot_le) H hH L hpos
    | coe e =>
      cases e with
      | top => exact (hdim_ne hdim).elim
      | coe d => exact hind d X (hdim ▸ le_rfl) H hH L hpos
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih_dim =>
    intro Y _ _ hdimY HY hHY LY hposY
    -- Reduce to integral closed subschemes `Z = closedPointClosure η`.
    refine isAmple_of_forall_closedIntegral k LY fun η ↦ ?_
    let Z := closedPointClosure η
    let i := closedPointClosureι η
    have _ : IsProper (Z ↘ Spec (.of k)) := by
      change IsProper (i ≫ (Y ↘ Spec (.of k)))
      infer_instance
    have _ : IsNoetherian (Spec (.of k)) := inferInstance
    have _ : IsNoetherian Z := isNoetherian_of_finiteType (Z ↘ Spec (.of k))
    have _ : IsLocallyNoetherian Z := inferInstance
    have _ : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (Z ↘ Spec (.of k))
    let HZ : InvertibleSheaf Z := (InvertibleSheaf.pullback i).obj HY
    let LZ : InvertibleSheaf Z := (InvertibleSheaf.pullback i).obj LY
    have hHZ : HZ.IsAmple := by
      rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
      exact (InvertibleSheaf.isAmple_iff.mp hHY).pullback_of_isClosedImmersion i
    -- Transfer `hposY` to integral closed subschemes of `Z`.
    have hposZ : ∀ (ζ : Z) (r : ℕ), 1 ≤ r →
        topologicalKrullDim (closedPointClosure ζ) = (r : WithBot ℕ∞) →
        0 < snapperDiff k
          (List.replicate r ((InvertibleSheaf.pullback (closedPointClosureι ζ)).obj LZ))
          (𝟙_ (closedPointClosure ζ).Modules) := by
      intro ζ r hr hdimζ
      obtain ⟨e, he⟩ := isIso_closedPointClosure_pullback i ζ
      have hdim_iζ : topologicalKrullDim (closedPointClosure (i ζ)) = (r : WithBot ℕ∞) := by
        rw [← (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph.topologicalKrullDim_eq,
          hdimζ]
      have hpos_iζ := hposY (i ζ) r hr hdim_iζ
      have _ : IsProper (closedPointClosure ζ ↘ Spec (.of k)) := by
        change IsProper (closedPointClosureι ζ ≫ (Z ↘ Spec (.of k)))
        infer_instance
      have _ : IsProper (closedPointClosure (i ζ) ↘ Spec (.of k)) := by
        change IsProper (closedPointClosureι (i ζ) ≫ (Y ↘ Spec (.of k)))
        infer_instance
      have _ : e.hom.IsOver (Spec (.of k)) := ⟨by
        change e.hom ≫ (closedPointClosureι (i ζ) ≫ (Y ↘ Spec (.of k))) =
          closedPointClosureι ζ ≫ (i ≫ (Y ↘ Spec (.of k)))
        rw [← Category.assoc, he, Category.assoc]⟩
      have _ : IsAffineHom e.hom := inferInstance
      let eUnit : (Scheme.Modules.pushforward e.hom).obj (𝟙_ (closedPointClosure ζ).Modules) ≅
          𝟙_ (closedPointClosure (i ζ)).Modules :=
        pushforwardUnitIsoOfIsIso e.hom
      have heq_snap :
          snapperDiff k
            (List.replicate r ((InvertibleSheaf.pullback (closedPointClosureι (i ζ))).obj LY))
            (𝟙_ (closedPointClosure (i ζ)).Modules) =
          snapperDiff k
            (List.replicate r ((InvertibleSheaf.pullback (closedPointClosureι ζ)).obj LZ))
            (𝟙_ (closedPointClosure ζ).Modules) := by
        rw [← snapperDiff_congr k _ eUnit, snapperDiff_pushforward_isAffineHom k e.hom,
          List.map_replicate]
        refine snapperDiff_congr_list k (forall₂_replicate r ?_) _
        rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
          ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
          LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, he]
      rwa [← heq_snap]
    -- Determine the Krull dimension `r` of the integral scheme `Z`.
    have hdimZ_le : topologicalKrullDim Z ≤ (d : WithBot ℕ∞) := by
      rw [topologicalKrullDim_closedPointClosure η]
      exact ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hdimY
    have _ : Nonempty (IrreducibleCloseds Z) :=
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩⟩
    have hdimZ_nonneg : (0 : WithBot ℕ∞) ≤ topologicalKrullDim Z := Order.krullDim_nonneg
    have hdimZ_eq : ∃ r : ℕ, r ≤ d ∧ topologicalKrullDim Z = (r : WithBot ℕ∞) := by
      cases hval : topologicalKrullDim Z with
      | bot =>
        rw [hval] at hdimZ_nonneg
        exact absurd hdimZ_nonneg (by simp)
      | coe e =>
        cases e with
        | top =>
          rw [hval] at hdimZ_le
          have h1 : (⊤ : ℕ∞) ≤ (d : ℕ∞) := by exact_mod_cast hdimZ_le
          exact absurd (le_antisymm le_top h1).symm (ENat.top_ne_natCast _)
        | coe r =>
          rw [hval] at hdimZ_le
          exact ⟨r, by exact_mod_cast hdimZ_le, rfl⟩
    obtain ⟨r, hr_le, hdimZ⟩ := hdimZ_eq
    -- Base case `r = 0`: `Z` is affine, so `LZ` is ample.
    cases r with
    | zero =>
      have _ : IsAffine Z := isAffine_of_isIntegral_dim_zero k hdimZ
      exact isAmple_of_isAffine k LZ
    | succ r =>
      have hr_lt_d : r < d := by omega
      -- By induction hypothesis, `LZ` is ample on every effective Cartier divisor of `Z`.
      have hample_cartier : ∀ (I : Z.IdealSheafData) (hI : I.IsEffectiveCartier),
          ((InvertibleSheaf.pullback I.subschemeι).obj LZ).IsAmple := by
        intro I hI
        have _ : IsProper (I.subscheme ↘ Spec (.of k)) := by
          change IsProper (I.subschemeι ≫ (Z ↘ Spec (.of k)))
          infer_instance
        have hI_dim : topologicalKrullDim I.subscheme ≤ (r : WithBot ℕ∞) := by
          have hhomeo : Homeomorph I.subscheme (I.support : Set Z) :=
            (I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph).trans
              (Homeomorph.setCongr I.range_subschemeι)
          rw [hhomeo.isHomeomorph.topologicalKrullDim_eq]
          have hlt := topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := k)
            I.support.isClosed (genericPoint_notMem_support_of_isEffectiveCartier hI)
          rw [hdimZ] at hlt
          cases hval : topologicalKrullDim (I.support : Set Z) with
          | bot => exact bot_le
          | coe e =>
            rw [hval] at hlt
            cases e with
            | top =>
              have : (⊤ : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := by exact_mod_cast hlt
              exact (not_lt_of_ge le_top this).elim
            | coe s =>
              have hs : s < r + 1 := by exact_mod_cast hlt
              exact_mod_cast (Nat.le_of_lt_succ hs)
        have hHI : ((InvertibleSheaf.pullback I.subschemeι).obj HZ).IsAmple := by
          rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
          exact (InvertibleSheaf.isAmple_iff.mp hHZ).pullback_of_isClosedImmersion I.subschemeι
        refine ih_dim r hr_lt_d I.subscheme hI_dim _ hHI _ fun ζ s hs hdimζ ↦ ?_
        obtain ⟨e, he⟩ := isIso_closedPointClosure_pullback I.subschemeι ζ
        have hdim_iζ : topologicalKrullDim (closedPointClosure (I.subschemeι ζ)) =
            (s : WithBot ℕ∞) := by
          have he_top :=
            (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph.topologicalKrullDim_eq
          rw [← he_top, hdimζ]
        have hpos_iζ := hposZ (I.subschemeι ζ) s hs hdim_iζ
        have _ : IsProper (closedPointClosure ζ ↘ Spec (.of k)) := by
          change IsProper (closedPointClosureι ζ ≫ (I.subscheme ↘ Spec (.of k)))
          infer_instance
        have _ : IsProper (closedPointClosure (I.subschemeι ζ) ↘ Spec (.of k)) := by
          change IsProper (closedPointClosureι (I.subschemeι ζ) ≫ (Z ↘ Spec (.of k)))
          infer_instance
        have _ : e.hom.IsOver (Spec (.of k)) := ⟨by
          change e.hom ≫ (closedPointClosureι (I.subschemeι ζ) ≫ (Z ↘ Spec (.of k))) =
            closedPointClosureι ζ ≫ (I.subschemeι ≫ (Z ↘ Spec (.of k)))
          rw [← Category.assoc, he, Category.assoc]⟩
        have _ : IsAffineHom e.hom := inferInstance
        let eUnit : (Scheme.Modules.pushforward e.hom).obj (𝟙_ (closedPointClosure ζ).Modules) ≅
            𝟙_ (closedPointClosure (I.subschemeι ζ)).Modules :=
          pushforwardUnitIsoOfIsIso e.hom
        have heq_snap :
            snapperDiff k
              (List.replicate s
                ((InvertibleSheaf.pullback (closedPointClosureι (I.subschemeι ζ))).obj LZ))
              (𝟙_ (closedPointClosure (I.subschemeι ζ)).Modules) =
            snapperDiff k
              (List.replicate s
                ((InvertibleSheaf.pullback (closedPointClosureι ζ)).obj
                  ((InvertibleSheaf.pullback I.subschemeι).obj LZ)))
              (𝟙_ (closedPointClosure ζ).Modules) := by
          rw [← snapperDiff_congr k _ eUnit, snapperDiff_pushforward_isAffineHom k e.hom,
            List.map_replicate]
          refine snapperDiff_congr_list k (forall₂_replicate s ?_) _
          rw [← LineBundleClass.pullback_mk (f := e.hom),
            ← LineBundleClass.pullback_mk (f := closedPointClosureι (I.subschemeι ζ)),
            ← LineBundleClass.pullback_mk (f := closedPointClosureι ζ),
            ← LineBundleClass.pullback_mk (f := I.subschemeι),
            LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, he]
        rwa [← heq_snap]
      -- Top self-intersection positivity on `Z`: `0 < Δ_{LZ^{r+1}}(𝒪_Z)`.
      have hpos_top : 0 < snapperDiff k (List.replicate (r + 1) LZ) (𝟙_ Z.Modules) := by
        let g : closedPointClosure (genericPoint Z) ⟶ Z := closedPointClosureι (genericPoint Z)
        have hdim_gen : topologicalKrullDim (closedPointClosure (genericPoint Z)) =
            ((r + 1 : ℕ) : WithBot ℕ∞) := by
          rw [topologicalKrullDim_closedPointClosure, genericPoint_spec Z]
          exact (Homeomorph.Set.univ Z).isHomeomorph.topologicalKrullDim_eq.trans hdimZ
        have hpos_gen := hposZ (genericPoint Z) (r + 1) (Nat.succ_pos r) hdim_gen
        have hsurj_g : Function.Surjective g.base := by
          have hrange : Set.range g.base = Set.univ := by
            refine Set.eq_univ_of_univ_subset ?_
            rw [← genericPoint_spec Z]
            exact g.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
              (Set.singleton_subset_iff.mpr
                ⟨genericPoint (closedPointClosure (genericPoint Z)),
                  closedPointClosureι_genericPoint (genericPoint Z)⟩)
          exact Set.range_eq_univ.mp hrange
        have _ : Surjective g := ⟨hsurj_g⟩
        have _ : IsIso g := isIso_of_isClosedImmersion_of_surjective g
        have _ : IsProper (closedPointClosure (genericPoint Z) ↘ Spec (.of k)) := by
          change IsProper (g ≫ (Z ↘ Spec (.of k)))
          infer_instance
        have _ : g.IsOver (Spec (.of k)) := ⟨rfl⟩
        let eUnit : (Scheme.Modules.pushforward g).obj
            (𝟙_ (closedPointClosure (genericPoint Z)).Modules) ≅ 𝟙_ Z.Modules :=
          pushforwardUnitIsoOfIsIso g
        rw [← snapperDiff_congr k _ eUnit, snapperDiff_pushforward_isAffineHom k g,
          List.map_replicate]
        exact hpos_gen
      -- Step (a): Find `m ≥ 1` and a nonzero global section `s ∈ Γ(Z, LZ^m)`.
      have hex_sec : ∃ (m : ℕ), 1 ≤ m ∧ ∃ s : Γ((LZ.zpow (m : ℤ)).obj, ⊤), s ≠ 0 := by
        obtain ⟨a₁, ha₁, hgen₁⟩ :=
          (InvertibleSheaf.isAmple_iff.mp hHZ).exists_forall_ge_isGloballyGenerated
            (InvertibleSheaf.trivial Z)
        obtain ⟨a₂, ha₂, hgen₂⟩ :=
          (InvertibleSheaf.isAmple_iff.mp hHZ).exists_forall_ge_isGloballyGenerated LZ
        let a : ℕ := max a₁ a₂
        let AL : InvertibleSheaf Z := HZ.zpow (a : ℤ)
        let BL : InvertibleSheaf Z := LZ.tensorProduct AL
        have hAL_gg : AL.IsGloballyGenerated :=
          (hgen₁ a (le_max_left a₁ a₂) AL (by
            dsimp only [AL]
            rw [InvertibleSheaf.mk_zpow, zpow_natCast, LineBundleClass.mk_trivial, mul_one])).1
        have hBL_gg : BL.IsGloballyGenerated :=
          (hgen₂ a (le_max_right a₁ a₂) BL (by
            dsimp only [BL, AL]
            rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow, zpow_natCast,
              mul_comm])).1
        obtain ⟨t₁, ht₁_nv⟩ :=
          InvertibleSheaf.isGloballyGenerated_iff.mp hAL_gg (genericPoint Z)
        obtain ⟨t₂, ht₂_nv⟩ :=
          InvertibleSheaf.isGloballyGenerated_iff.mp hBL_gg (genericPoint Z)
        have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ by
          rw [h0, Scheme.Modules.nonvanishingLocus_zero] at ht₁_nv
          exact ht₁_nv
        have ht₂_ne : t₂ ≠ 0 := fun h0 ↦ by
          rw [h0, Scheme.Modules.nonvanishingLocus_zero] at ht₂_nv
          exact ht₂_nv
        have hreg₁ : AL.IsRegularSection t₁ :=
          InvertibleSheaf.isRegularSection_iff_ne_zero.mpr ht₁_ne
        have hreg₂ : BL.IsRegularSection t₂ :=
          InvertibleSheaf.isRegularSection_iff_ne_zero.mpr ht₂_ne
        let IA : Z.IdealSheafData := AL.zeroLocusIdealSheaf t₁
        let IB : Z.IdealSheafData := BL.zeroLocusIdealSheaf t₂
        have hIA : IA.IsEffectiveCartier := hreg₁.isEffectiveCartier_zeroLocusIdealSheaf
        have hIB : IB.IsEffectiveCartier := hreg₂.isEffectiveCartier_zeroLocusIdealSheaf
        have _ : IsProper (IA.subscheme ↘ Spec (.of k)) := by
          change IsProper (IA.subschemeι ≫ (Z ↘ Spec (.of k)))
          infer_instance
        have _ : IsProper (IB.subscheme ↘ Spec (.of k)) := by
          change IsProper (IB.subschemeι ≫ (Z ↘ Spec (.of k)))
          infer_instance
        have _ : IsNoetherian IA.subscheme :=
          isNoetherian_of_finiteType (IA.subscheme ↘ Spec (.of k))
        have _ : IsLocallyNoetherian IA.subscheme := inferInstance
        have _ : IsNoetherian IB.subscheme :=
          isNoetherian_of_finiteType (IB.subscheme ↘ Spec (.of k))
        have _ : IsLocallyNoetherian IB.subscheme := inferInstance
        have hLZA_amp : ((InvertibleSheaf.pullback IA.subschemeι).obj LZ).IsAmple :=
          hample_cartier IA hIA
        have hLZB_amp : ((InvertibleSheaf.pullback IB.subschemeι).obj LZ).IsAmple :=
          hample_cartier IB hIB
        have _ := isCoherent_invertibleObj ((InvertibleSheaf.pullback IA.subschemeι).obj AL)
        have _ := isCoherent_invertibleObj ((InvertibleSheaf.pullback IB.subschemeι).obj AL)
        obtain ⟨m₁, hm₁⟩ := serre_vanishing_of_isAmple (R := k)
          ((InvertibleSheaf.pullback IA.subschemeι).obj LZ) hLZA_amp
          ((InvertibleSheaf.pullback IA.subschemeι).obj AL).obj
        obtain ⟨m₂, hm₂⟩ := serre_vanishing_of_isAmple (R := k)
          ((InvertibleSheaf.pullback IB.subschemeι).obj LZ) hLZB_amp
          ((InvertibleSheaf.pullback IB.subschemeι).obj AL).obj
        -- For every `m ≥ max m₁ m₂` and `q ≥ 2`, `h^q(Z, LZ^m) = h^q(Z, LZ^{m-1})`.
        have hstep : ∀ (m : ℤ), max m₁ m₂ ≤ m → ∀ (q : ℕ), 1 ≤ q →
            Module.finrank k (Cohomology (LZ.zpow m).obj (q + 1)) =
              Module.finrank k (Cohomology (LZ.zpow (m - 1)).obj (q + 1)) := by
          intro m hm q hq
          let Fm : InvertibleSheaf Z := (LZ.zpow m).tensorProduct AL
          -- Vanishing on `IA` twisted by `Fm`:
          have hvanA : ∀ p : ℕ, 0 < p → Subsingleton
              (Cohomology (((Scheme.Modules.pushforward IA.subschemeι).obj
                (𝟙_ IA.subscheme.Modules)) ⊗ Fm.obj) p) := by
            intro p hp
            have hmkA : LineBundleClass.mk ((InvertibleSheaf.pullback IA.subschemeι).obj Fm) =
                LineBundleClass.mk (((InvertibleSheaf.pullback IA.subschemeι).obj AL).tensorProduct
                  (((InvertibleSheaf.pullback IA.subschemeι).obj LZ).zpow m)) := by
              dsimp only [Fm]
              rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
                LineBundleClass.pullback_mul, LineBundleClass.mk_tensorProduct,
                LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
                mk_pullback_zpow, mul_comm]
            let eA : ((Scheme.Modules.pushforward IA.subschemeι).obj (𝟙_ IA.subscheme.Modules)) ⊗
                Fm.obj ≅
                (Scheme.Modules.pushforward IA.subschemeι).obj
                  (((InvertibleSheaf.pullback IA.subschemeι).obj AL).obj ⊗
                    (((InvertibleSheaf.pullback IA.subschemeι).obj LZ).zpow m).obj) :=
              pushforwardUnitTensorIso IA.subschemeι Fm ≪≫
                (Scheme.Modules.pushforward IA.subschemeι).mapIso
                  (isoOfMkEq hmkA ≪≫ isoTensorProductObj _ _)
            have _ : Subsingleton (Cohomology
                (((InvertibleSheaf.pullback IA.subschemeι).obj AL).obj ⊗
                  (((InvertibleSheaf.pullback IA.subschemeι).obj LZ).zpow m).obj) p) :=
              hm₁ m (le_of_max_le_left hm) p hp
            have hsubPush : Subsingleton (Cohomology
                ((Scheme.Modules.pushforward IA.subschemeι).obj
                  (((InvertibleSheaf.pullback IA.subschemeι).obj AL).obj ⊗
                    (((InvertibleSheaf.pullback IA.subschemeι).obj LZ).zpow m).obj)) p) :=
              (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv IA.subschemeι k
                (((InvertibleSheaf.pullback IA.subschemeι).obj AL).obj ⊗
                  (((InvertibleSheaf.pullback IA.subschemeι).obj LZ).zpow m).obj)
                p).toEquiv.subsingleton
            exact (((cohomologyFunctor Z p).mapIso eA).addCommGroupIsoToAddEquiv.toEquiv
              ).subsingleton_congr.mpr hsubPush
          -- Vanishing on `IB` twisted by `Fm`:
          have hvanB : ∀ p : ℕ, 0 < p → Subsingleton
              (Cohomology (((Scheme.Modules.pushforward IB.subschemeι).obj
                (𝟙_ IB.subscheme.Modules)) ⊗ Fm.obj) p) := by
            intro p hp
            have hmkB : LineBundleClass.mk ((InvertibleSheaf.pullback IB.subschemeι).obj Fm) =
                LineBundleClass.mk (((InvertibleSheaf.pullback IB.subschemeι).obj AL).tensorProduct
                  (((InvertibleSheaf.pullback IB.subschemeι).obj LZ).zpow m)) := by
              dsimp only [Fm]
              rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
                LineBundleClass.pullback_mul, LineBundleClass.mk_tensorProduct,
                LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
                mk_pullback_zpow, mul_comm]
            let eB : ((Scheme.Modules.pushforward IB.subschemeι).obj (𝟙_ IB.subscheme.Modules)) ⊗
                Fm.obj ≅
                (Scheme.Modules.pushforward IB.subschemeι).obj
                  (((InvertibleSheaf.pullback IB.subschemeι).obj AL).obj ⊗
                    (((InvertibleSheaf.pullback IB.subschemeι).obj LZ).zpow m).obj) :=
              pushforwardUnitTensorIso IB.subschemeι Fm ≪≫
                (Scheme.Modules.pushforward IB.subschemeι).mapIso
                  (isoOfMkEq hmkB ≪≫ isoTensorProductObj _ _)
            have _ : Subsingleton (Cohomology
                (((InvertibleSheaf.pullback IB.subschemeι).obj AL).obj ⊗
                  (((InvertibleSheaf.pullback IB.subschemeι).obj LZ).zpow m).obj) p) :=
              hm₂ m (le_of_max_le_right hm) p hp
            have hsubPush : Subsingleton (Cohomology
                ((Scheme.Modules.pushforward IB.subschemeι).obj
                  (((InvertibleSheaf.pullback IB.subschemeι).obj AL).obj ⊗
                    (((InvertibleSheaf.pullback IB.subschemeι).obj LZ).zpow m).obj)) p) :=
              (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv IB.subschemeι k
                (((InvertibleSheaf.pullback IB.subschemeι).obj AL).obj ⊗
                  (((InvertibleSheaf.pullback IB.subschemeι).obj LZ).zpow m).obj)
                p).toEquiv.subsingleton
            exact (((cohomologyFunctor Z p).mapIso eB).addCommGroupIsoToAddEquiv.toEquiv
              ).subsingleton_congr.mpr hsubPush
          -- Compare `LZ^m` and `Fm` via `IA`:
          have hSA := Scheme.Modules.shortExact_map_tensorRight Fm.obj
            IA.shortExact_toPushforwardSubscheme
          have heqA := finrank_cohomology_eq_of_shortExact_vanish k hSA q
            (hvanA q hq) (hvanA (q + 1) (Nat.succ_pos q))
          have hmk_IA : LineBundleClass.mk (hIA.toInvertibleSheaf.tensorProduct Fm) =
              LineBundleClass.mk (LZ.zpow m) := by
            dsimp only [Fm]
            rw [LineBundleClass.mk_tensorProduct, hreg₁.mk_toInvertibleSheaf_zeroLocusIdealSheaf,
              LineBundleClass.mk_tensorProduct, mul_left_comm, inv_mul_cancel, mul_one]
          have hIA_obj : IA.sheaf = hIA.toInvertibleSheaf.obj := hIA.toInvertibleSheaf_obj.symm
          let eIA_m : IA.sheaf ⊗ Fm.obj ≅ (LZ.zpow m).obj :=
            whiskerRightIso (eqToIso hIA_obj) Fm.obj ≪≫
              (isoTensorProductObj hIA.toInvertibleSheaf Fm).symm ≪≫ isoOfMkEq hmk_IA
          have h1 : Module.finrank k (Cohomology (LZ.zpow m).obj (q + 1)) =
              Module.finrank k (Cohomology Fm.obj (q + 1)) := by
            rw [← finrank_cohomology_congr k eIA_m (q + 1),
              ← finrank_cohomology_congr k (λ_ Fm.obj) (q + 1)]
            exact heqA
          -- Compare `LZ^{m-1}` and `Fm` via `IB`:
          have hSB := Scheme.Modules.shortExact_map_tensorRight Fm.obj
            IB.shortExact_toPushforwardSubscheme
          have heqB := finrank_cohomology_eq_of_shortExact_vanish k hSB q
            (hvanB q hq) (hvanB (q + 1) (Nat.succ_pos q))
          have hmk_IB : LineBundleClass.mk (hIB.toInvertibleSheaf.tensorProduct Fm) =
              LineBundleClass.mk (LZ.zpow (m - 1)) := by
            dsimp only [Fm, BL]
            rw [LineBundleClass.mk_tensorProduct, hreg₂.mk_toInvertibleSheaf_zeroLocusIdealSheaf,
              LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
              InvertibleSheaf.mk_zpow (L := LZ), InvertibleSheaf.mk_zpow (L := LZ),
              mul_inv, zpow_sub_one, mul_assoc, mul_left_comm (LineBundleClass.mk AL)⁻¹,
              inv_mul_cancel, mul_one, mul_comm]
          have hIB_obj : IB.sheaf = hIB.toInvertibleSheaf.obj := hIB.toInvertibleSheaf_obj.symm
          let eIB_m : IB.sheaf ⊗ Fm.obj ≅ (LZ.zpow (m - 1)).obj :=
            whiskerRightIso (eqToIso hIB_obj) Fm.obj ≪≫
              (isoTensorProductObj hIB.toInvertibleSheaf Fm).symm ≪≫ isoOfMkEq hmk_IB
          have h2 : Module.finrank k (Cohomology (LZ.zpow (m - 1)).obj (q + 1)) =
              Module.finrank k (Cohomology Fm.obj (q + 1)) := by
            rw [← finrank_cohomology_congr k eIB_m (q + 1),
              ← finrank_cohomology_congr k (λ_ Fm.obj) (q + 1)]
            exact heqB
          exact h1.trans h2.symm
        -- Hence for `m ≥ m₀`, `h^q(Z, LZ^m) = h^q(Z, LZ^{m₀})` for all `q ≥ 2`.
        let m₀ : ℕ := max 1 (max m₁ m₂).toNat
        have hm₀_ge : max m₁ m₂ ≤ (m₀ : ℤ) := by dsimp only [m₀]; omega
        have hm₀_pos : 1 ≤ m₀ := le_max_left _ _
        have hconst : ∀ (t : ℕ) (q : ℕ), 2 ≤ q →
            Module.finrank k (Cohomology (LZ.zpow ((m₀ + t : ℕ) : ℤ)).obj q) =
              Module.finrank k (Cohomology (LZ.zpow (m₀ : ℤ)).obj q) := by
          intro t
          induction t with
          | zero => intro q _; simp
          | succ t iht =>
            intro q hq
            obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
            have hq' : 1 ≤ q' + 1 := Nat.succ_pos q'
            have hge : max m₁ m₂ ≤ ((m₀ + (t + 1) : ℕ) : ℤ) := by omega
            have hst := hstep ((m₀ + (t + 1) : ℕ) : ℤ) hge (q' + 1) hq'
            have hsub : ((m₀ + (t + 1) : ℕ) : ℤ) - 1 = ((m₀ + t : ℕ) : ℤ) := by omega
            rw [hsub] at hst
            exact hst.trans (iht (q' + 1 + 1) (by omega))
        -- Compare against `hilbertPoly` to force `h⁰(Z, LZ^m) > 0` for large `m ≥ m₀`.
        obtain ⟨Ncoh, hNcoh⟩ :=
          hasQuasicoherentCohomologicalDim_of_isProper_of_isAmple (R := k) HZ hHZ
        let C : ℚ := ∑ j ∈ Finset.range (Ncoh + 1),
          (Module.finrank k (Cohomology (LZ.zpow (m₀ : ℤ)).obj j) : ℚ)
        let P : Polynomial ℚ := hilbertPoly k (r + 1) (𝟙_ Z.Modules) LZ
        have hP_deg : P.natDegree ≤ r + 1 := hilbertPoly_natDegree_le k (r + 1) (𝟙_ Z.Modules) LZ
        have hP_pos : 0 < P.coeff (r + 1) := by
          dsimp only [P]
          rw [hilbertPoly_coeff_top]
          have hnum : (0 : ℚ) < ((snapperDiff k (List.replicate (r + 1) LZ)
              (𝟙_ Z.Modules) : ℤ) : ℚ) := by exact_mod_cast hpos_top
          have hden : (0 : ℚ) < (((r + 1).factorial : ℕ) : ℚ) := by positivity
          exact div_pos hnum hden
        obtain ⟨m, hm_ge, hC_lt⟩ := polynomial_tendsto_gt_of_coeff_top_pos P (r + 1)
          (Nat.succ_pos r) hP_deg hP_pos C m₀
        have hm_pos : 1 ≤ m := le_trans hm₀_pos hm_ge
        have hsupp_unit : supportDim (𝟙_ Z.Modules) ≤ ((r + 1 : ℕ) : WithBot ℕ∞) := by
          calc
            supportDim (𝟙_ Z.Modules) ≤ topologicalKrullDim Z :=
              (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
            _ = ((r + 1 : ℕ) : WithBot ℕ∞) := hdimZ
        have hPeval : P.eval (m : ℚ) = ((sheafChi k (LZ.zpow (m : ℤ)).obj : ℤ) : ℚ) := by
          have h1 := hilbertPoly_eval_int k HZ hHZ (r + 1) (𝟙_ Z.Modules) hsupp_unit LZ (m : ℤ)
          rw [Int.cast_natCast] at h1
          rw [h1, sheafChi_congr k (λ_ (LZ.zpow (m : ℤ)).obj)]
        have hchi_le : ((sheafChi k (LZ.zpow (m : ℤ)).obj : ℤ) : ℚ) ≤
            (Module.finrank k (Cohomology (LZ.zpow (m : ℤ)).obj 0) : ℚ) + C := by
          have hvan_m : ∀ j : ℕ, Ncoh + 1 ≤ j →
              Subsingleton (Cohomology (LZ.zpow (m : ℤ)).obj j) := fun j hj ↦
            Scheme.hasQuasicoherentCohomologicalDim_iff.mp hNcoh (LZ.zpow (m : ℤ)).obj j
              (Nat.lt_of_succ_le hj)
          rw [sheafChi_eq_eulerCharBelow k (LZ.zpow (m : ℤ)).obj (Ncoh + 1) hvan_m,
            eulerCharBelow_eq_sum]
          push_cast
          have hsum_le :
              ∑ j ∈ Finset.range (Ncoh + 1),
                (-1 : ℚ) ^ j * (Module.finrank k (Cohomology (LZ.zpow (m : ℤ)).obj j) : ℚ) ≤
              (Module.finrank k (Cohomology (LZ.zpow (m : ℤ)).obj 0) : ℚ) +
                ∑ j ∈ Finset.range (Ncoh + 1),
                  (Module.finrank k (Cohomology (LZ.zpow (m₀ : ℤ)).obj j) : ℚ) := by
            rw [Finset.sum_range_succ', Finset.sum_range_succ']
            simp only [pow_zero, one_mul]
            have htail :
                ∑ j ∈ Finset.range Ncoh, (-1 : ℚ) ^ (j + 1) *
                  (Module.finrank k (Cohomology (LZ.zpow (m : ℤ)).obj (j + 1)) : ℚ) ≤
                ∑ j ∈ Finset.range Ncoh,
                  (Module.finrank k (Cohomology (LZ.zpow (m₀ : ℤ)).obj (j + 1)) : ℚ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              cases j with
              | zero =>
                simp only [zero_add, pow_one, neg_mul, one_mul]
                have h1 : (0 : ℚ) ≤
                    (Module.finrank k (Cohomology (LZ.zpow (m : ℤ)).obj 1) : ℚ) := by positivity
                have h2 : (0 : ℚ) ≤
                    (Module.finrank k (Cohomology (LZ.zpow (m₀ : ℤ)).obj 1) : ℚ) := by positivity
                linarith
              | succ j =>
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm_ge
                rw [hconst t (j + 2) (by omega)]
                have hneg : (-1 : ℚ) ^ (j + 2) ≤ 1 := by
                  rcases neg_one_pow_eq_or ℚ (j + 2) with h | h <;> linarith
                have hnn : (0 : ℚ) ≤
                    (Module.finrank k (Cohomology (LZ.zpow (m₀ : ℤ)).obj (j + 2)) : ℚ) := by
                  positivity
                nlinarith
            have h0nn : (0 : ℚ) ≤
                (Module.finrank k (Cohomology (LZ.zpow (m₀ : ℤ)).obj 0) : ℚ) := by positivity
            linarith
          exact hsum_le
        have hfin0_pos : 0 < Module.finrank k (Cohomology (LZ.zpow (m : ℤ)).obj 0) := by
          have hq : (0 : ℚ) < (Module.finrank k (Cohomology (LZ.zpow (m : ℤ)).obj 0) : ℚ) := by
            linarith
          exact_mod_cast hq
        have _ : Nontrivial (Cohomology (LZ.zpow (m : ℤ)).obj 0) :=
          Module.nontrivial_of_finrank_pos hfin0_pos
        have _ : Nontrivial Γ((LZ.zpow (m : ℤ)).obj, ⊤) :=
          (Scheme.Modules.cohomologyZeroBaseLinearEquiv k Z (LZ.zpow (m : ℤ)).obj
            ).symm.toEquiv.nontrivial
        obtain ⟨s, hs0⟩ := exists_ne (0 : Γ((LZ.zpow (m : ℤ)).obj, ⊤))
        exact ⟨m, hm_pos, s, hs0⟩
      obtain ⟨m, hm_pos, s, hs0⟩ := hex_sec
      -- Step (b): Cut out the effective Cartier divisor `D = V(s)` for `N := LZ^m`.
      let N : InvertibleSheaf Z := LZ.zpow (m : ℤ)
      have hreg : N.IsRegularSection s := InvertibleSheaf.isRegularSection_iff_ne_zero.mpr hs0
      let I : Z.IdealSheafData := N.zeroLocusIdealSheaf s
      have hI : I.IsEffectiveCartier := hreg.isEffectiveCartier_zeroLocusIdealSheaf
      let D : Scheme.{u} := I.subscheme
      let j : D ⟶ Z := I.subschemeι
      have _ : IsProper (D ↘ Spec (.of k)) := by
        change IsProper (j ≫ (Z ↘ Spec (.of k)))
        infer_instance
      have _ : IsNoetherian D := isNoetherian_of_finiteType (D ↘ Spec (.of k))
      have _ : IsLocallyNoetherian D := inferInstance
      let ND : InvertibleSheaf D := (InvertibleSheaf.pullback j).obj N
      have hND_amp : ND.IsAmple := by
        have hLZD : ((InvertibleSheaf.pullback j).obj LZ).IsAmple := hample_cartier I hI
        rw [InvertibleSheaf.isAmple_iff] at hLZD ⊢
        have hmkND : LineBundleClass.mk ND =
            LineBundleClass.mk ((InvertibleSheaf.pullback j).obj LZ) ^ m := by
          dsimp only [ND, N]
          rw [mk_pullback_zpow, InvertibleSheaf.mk_zpow, zpow_natCast]
        rw [hmkND]
        exact (LineBundleClass.isAmple_pow_iff (Nat.pos_of_ne_zero (by omega))).mpr hLZD
      -- Step (c): Find `k₁ ≥ 1` such that `M := N^{k₁}` is globally generated.
      have hex_gg : ∃ (k₁ : ℕ), 1 ≤ k₁ ∧ (N.zpow (k₁ : ℤ)).IsGloballyGenerated := by
        obtain ⟨c₁, hc₁⟩ := serre_vanishing_of_isAmple (R := k) ND hND_amp (𝟙_ D.Modules)
        obtain ⟨c₂, hc₂, hgenD⟩ :=
          (InvertibleSheaf.isAmple_iff.mp hND_amp).exists_forall_ge_isGloballyGenerated
            (InvertibleSheaf.trivial D)
        let k₀ : ℕ := max c₂ (max 1 c₁.toNat)
        have hk₀_c₂ : c₂ ≤ k₀ := le_max_left _ _
        have hk₀_pos : 1 ≤ k₀ := le_trans (le_max_left _ _) (le_max_right _ _)
        have hk₀_c₁ : c₁ ≤ (k₀ : ℤ) := by dsimp only [k₀]; omega
        -- Helper: exact sequence `0 → N^t → N^{t+1} → j_* (ND^{t+1}) → 0` for `t ≥ k₀`.
        have hsurj_H1 : ∀ (t : ℕ), k₀ ≤ t →
            Subsingleton (Cohomology
              (((Scheme.Modules.pushforward j).obj (𝟙_ D.Modules)) ⊗
                (N.zpow ((t + 1 : ℕ) : ℤ)).obj) 1) := by
          intro t ht
          have hmk_t : LineBundleClass.mk
              ((InvertibleSheaf.pullback j).obj (N.zpow ((t + 1 : ℕ) : ℤ))) =
              LineBundleClass.mk (ND.zpow ((t + 1 : ℕ) : ℤ)) :=
            mk_pullback_zpow j N ((t + 1 : ℕ) : ℤ)
          let ePush : ((Scheme.Modules.pushforward j).obj (𝟙_ D.Modules)) ⊗
              (N.zpow ((t + 1 : ℕ) : ℤ)).obj ≅
              (Scheme.Modules.pushforward j).obj
                (𝟙_ D.Modules ⊗ (ND.zpow ((t + 1 : ℕ) : ℤ)).obj) :=
            pushforwardUnitTensorIso j (N.zpow ((t + 1 : ℕ) : ℤ)) ≪≫
              (Scheme.Modules.pushforward j).mapIso
                (isoOfMkEq hmk_t ≪≫ (λ_ (ND.zpow ((t + 1 : ℕ) : ℤ)).obj).symm)
          have _ : Subsingleton (Cohomology (𝟙_ D.Modules ⊗ (ND.zpow ((t + 1 : ℕ) : ℤ)).obj) 1) :=
            hc₁ ((t + 1 : ℕ) : ℤ) (by omega) 1 Nat.one_pos
          have hsubP : Subsingleton (Cohomology ((Scheme.Modules.pushforward j).obj
              (𝟙_ D.Modules ⊗ (ND.zpow ((t + 1 : ℕ) : ℤ)).obj)) 1) :=
            (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv j k
              (𝟙_ D.Modules ⊗ (ND.zpow ((t + 1 : ℕ) : ℤ)).obj) 1).toEquiv.subsingleton
          exact (((cohomologyFunctor Z 1).mapIso ePush).addCommGroupIsoToAddEquiv.toEquiv
            ).subsingleton_congr.mpr hsubP
        let h1Dim : ℕ → ℕ := fun n ↦
          Module.finrank k (Cohomology (N.zpow ((k₀ + n : ℕ) : ℤ)).obj 1)
        have hanti : Antitone h1Dim := by
          refine antitone_nat_of_succ_le fun n ↦ ?_
          let t := k₀ + n
          let Mt1 : InvertibleSheaf Z := N.zpow ((t + 1 : ℕ) : ℤ)
          let St := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map
            (MonoidalCategory.tensorRight Mt1.obj)
          have hSt : St.ShortExact :=
            Scheme.Modules.shortExact_map_tensorRight Mt1.obj I.shortExact_toPushforwardSubscheme
          have _ : Subsingleton (Cohomology St.X₃ 1) := hsurj_H1 t (Nat.le_add_right k₀ n)
          have hsurj : Function.Surjective
              (Scheme.Modules.cohomologyMapBaseLinear k Z St.f 1) := by
            intro y
            have hex := Scheme.Modules.exact_cohomologyMap_cohomologyMap hSt 1
            obtain ⟨a, ha⟩ := (hex y).mp (Subsingleton.elim _ _)
            exact ⟨a, by rwa [Scheme.Modules.cohomologyMapBaseLinear_apply, cohomologyFunctor_map]⟩
          have hmk_t : LineBundleClass.mk (hI.toInvertibleSheaf.tensorProduct Mt1) =
              LineBundleClass.mk (N.zpow (t : ℤ)) := by
            dsimp only [Mt1]
            rw [LineBundleClass.mk_tensorProduct, hreg.mk_toInvertibleSheaf_zeroLocusIdealSheaf,
              InvertibleSheaf.mk_zpow (L := N), InvertibleSheaf.mk_zpow (L := N)]
            have hcast : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by omega
            rw [hcast, zpow_add_one, ← mul_assoc, mul_right_comm, inv_mul_cancel, one_mul]
          let eX1 : St.X₁ ≅ (N.zpow (t : ℤ)).obj :=
            whiskerRightIso (eqToIso hI.toInvertibleSheaf_obj.symm) Mt1.obj ≪≫
              (isoTensorProductObj hI.toInvertibleSheaf Mt1).symm ≪≫ isoOfMkEq hmk_t
          have _ : FiniteDimensional k (Cohomology St.X₁ 1) := by
            have _ := isCoherent_invertibleObj (N.zpow (t : ℤ))
            have _ : FiniteDimensional k (Cohomology (N.zpow (t : ℤ)).obj 1) :=
              serre_finiteness_of_isAmple (R := k) HZ hHZ (N.zpow (t : ℤ)).obj 1
            exact LinearEquiv.finiteDimensional (cohomologyIsoEquiv k eX1.symm 1)
          have hle : Module.finrank k (Cohomology St.X₂ 1) ≤
              Module.finrank k (Cohomology St.X₁ 1) := by
            let f1 := Scheme.Modules.cohomologyMapBaseLinear k Z St.f 1
            have hadd := LinearMap.finrank_range_add_finrank_ker f1
            rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hadd
            omega
          have h1eq : Module.finrank k (Cohomology St.X₁ 1) = h1Dim n :=
            finrank_cohomology_congr k eX1 1
          have h2eq : Module.finrank k (Cohomology St.X₂ 1) = h1Dim (n + 1) := by
            have heq : Mt1.obj = (N.zpow ((k₀ + (n + 1) : ℕ) : ℤ)).obj := by
              dsimp only [Mt1, t]
              congr 2
            exact finrank_cohomology_congr k ((λ_ Mt1.obj) ≪≫ eqToIso heq) 1
          omega
        obtain ⟨n, hn⟩ := exists_fixed_of_antitone_nat h1Dim hanti
        let t := k₀ + n
        let k₁ := t + 1
        refine ⟨k₁, by omega, ?_⟩
        let M : InvertibleSheaf Z := N.zpow (k₁ : ℤ)
        let S1 := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map
          (MonoidalCategory.tensorRight M.obj)
        have hS1 : S1.ShortExact :=
          Scheme.Modules.shortExact_map_tensorRight M.obj I.shortExact_toPushforwardSubscheme
        have _ : Subsingleton (Cohomology S1.X₃ 1) := hsurj_H1 t (Nat.le_add_right k₀ n)
        -- `H¹(S1.X₁) → H¹(S1.X₂)` is surjective between equal-finrank spaces, hence injective!
        have hmk_t : LineBundleClass.mk (hI.toInvertibleSheaf.tensorProduct M) =
            LineBundleClass.mk (N.zpow (t : ℤ)) := by
          dsimp only [M]
          rw [LineBundleClass.mk_tensorProduct, hreg.mk_toInvertibleSheaf_zeroLocusIdealSheaf,
            InvertibleSheaf.mk_zpow (L := N), InvertibleSheaf.mk_zpow (L := N)]
          have hcast : (k₁ : ℤ) = (t : ℤ) + 1 := by omega
          rw [hcast, zpow_add_one, ← mul_assoc, mul_right_comm, inv_mul_cancel, one_mul]
        let eX1 : S1.X₁ ≅ (N.zpow (t : ℤ)).obj :=
          whiskerRightIso (eqToIso hI.toInvertibleSheaf_obj.symm) M.obj ≪≫
            (isoTensorProductObj hI.toInvertibleSheaf M).symm ≪≫ isoOfMkEq hmk_t
        have _ : FiniteDimensional k (Cohomology S1.X₁ 1) := by
          have _ := isCoherent_invertibleObj (N.zpow (t : ℤ))
          have _ : FiniteDimensional k (Cohomology (N.zpow (t : ℤ)).obj 1) :=
            serre_finiteness_of_isAmple (R := k) HZ hHZ (N.zpow (t : ℤ)).obj 1
          exact LinearEquiv.finiteDimensional (cohomologyIsoEquiv k eX1.symm 1)
        have _ : FiniteDimensional k (Cohomology S1.X₂ 1) := by
          have _ := isCoherent_invertibleObj M
          have _ : FiniteDimensional k (Cohomology M.obj 1) :=
            serre_finiteness_of_isAmple (R := k) HZ hHZ M.obj 1
          exact LinearEquiv.finiteDimensional (cohomologyIsoEquiv k (λ_ M.obj).symm 1)
        have hfin_eq : Module.finrank k (Cohomology S1.X₁ 1) =
            Module.finrank k (Cohomology S1.X₂ 1) := by
          have heq : M.obj = (N.zpow ((k₀ + (n + 1) : ℕ) : ℤ)).obj := by
            dsimp only [M, k₁, t]
            congr 2
          change Module.finrank k (Cohomology S1.X₁ 1) =
            Module.finrank k (Cohomology (𝟙_ Z.Modules ⊗ M.obj) 1)
          rw [finrank_cohomology_congr k eX1 1,
            finrank_cohomology_congr k ((λ_ M.obj) ≪≫ eqToIso heq) 1]
          exact hn.symm
        let φ1 : Cohomology S1.X₁ 1 →ₗ[k] Cohomology S1.X₂ 1 :=
          Scheme.Modules.cohomologyMapBaseLinear k Z S1.f 1
        have hφ1_surj : Function.Surjective φ1 := by
          intro y
          have hex := Scheme.Modules.exact_cohomologyMap_cohomologyMap hS1 1
          obtain ⟨a, ha⟩ := (hex y).mp (Subsingleton.elim _ _)
          exact ⟨a, by rwa [Scheme.Modules.cohomologyMapBaseLinear_apply, cohomologyFunctor_map]⟩
        have hφ1_inj : Function.Injective φ1 :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hφ1_surj
        -- Hence `Γ(M, ⊤) → Γ((j_* 𝒪_D) ⊗ M, ⊤)` is surjective.
        let ψ : M.obj ⟶ ((Scheme.Modules.pushforward j).obj (𝟙_ D.Modules)) ⊗ M.obj :=
          (λ_ M.obj).inv ≫
            (SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom ▷ M.obj)
        have hψ_surj : Function.Surjective (ψ.app ⊤) := by
          have hsurj_H0 : Function.Surjective
              (Scheme.Modules.cohomologyMapBaseLinear k Z S1.g 0) := by
            intro c
            have hex := Scheme.Modules.exact_cohomologyMap_cohomologyδ hS1 0 1 rfl
            obtain ⟨a, ha⟩ := (hex c).mp (by
              apply hφ1_inj
              rw [map_zero, show φ1 (cohomologyδ hS1 0 1 rfl c) =
                cohomologyMap S1.f 1 (cohomologyδ hS1 0 1 rfl c) from by
                  rw [Scheme.Modules.cohomologyMapBaseLinear_apply, cohomologyFunctor_map]
                  rfl]
              have hex2 := Scheme.Modules.exact_cohomologyδ_cohomologyMap hS1 0 1 rfl
              exact (hex2 _).mpr ⟨c, rfl⟩)
            exact ⟨a, by rwa [Scheme.Modules.cohomologyMapBaseLinear_apply, cohomologyFunctor_map]⟩
          intro q
          let e0₂ := Scheme.Modules.cohomologyZeroBaseLinearEquiv k Z S1.X₂
          let e0₃ := Scheme.Modules.cohomologyZeroBaseLinearEquiv k Z S1.X₃
          obtain ⟨c₂, hc₂⟩ := hsurj_H0 (e0₃.symm q)
          refine ⟨(λ_ M.obj).hom.app ⊤ (e0₂ c₂), ?_⟩
          have hnat : S1.g.app ⊤ (e0₂ c₂) =
              e0₃ (Scheme.Modules.cohomologyMapBaseLinear k Z S1.g 0 c₂) :=
            (Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality k Z S1.g c₂).symm
          have hcomp : (λ_ M.obj).hom ≫ ψ = S1.g := Iso.hom_inv_id_assoc (λ_ M.obj) _
          have h1 := congrArg (fun η : S1.X₂ ⟶ S1.X₃ ↦ η.app ⊤ (e0₂ c₂)) hcomp
          change ψ.app ⊤ ((λ_ M.obj).hom.app ⊤ (e0₂ c₂)) = S1.g.app ⊤ (e0₂ c₂) at h1
          rw [h1, hnat, hc₂, LinearEquiv.apply_symm_apply]
        -- Verify global generation of `M` at every point `x : Z`.
        rw [InvertibleSheaf.isGloballyGenerated_iff]
        intro x
        by_cases hxI : x ∈ (I.support : Set Z)
        · -- Case 1: `x = j y ∈ D`. Lift a nonvanishing global section on `D`.
          have hx_range : x ∈ Set.range j.base := by
            rwa [Scheme.IdealSheafData.range_subschemeι]
          obtain ⟨y, rfl⟩ := hx_range
          let MD : InvertibleSheaf D := (InvertibleSheaf.pullback j).obj M
          have hMD_gg : MD.IsGloballyGenerated :=
            (hgenD k₁ (by omega) MD (by
              dsimp only [MD, M, ND]
              rw [LineBundleClass.mk_trivial, mul_one, mk_pullback_zpow,
                InvertibleSheaf.mk_zpow, zpow_natCast])).1
          obtain ⟨u, hyu⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hMD_gg y
          let eProj : ((Scheme.Modules.pushforward j).obj (𝟙_ D.Modules)) ⊗ M.obj ≅
              (Scheme.Modules.pushforward j).obj MD.obj :=
            pushforwardUnitTensorIso j M
          let uPush : Γ((Scheme.Modules.pushforward j).obj MD.obj, ⊤) :=
            MD.obj.presheaf.map (eqToHom j.preimage_top).op u
          obtain ⟨σ, hσ⟩ := hψ_surj (eProj.inv.app ⊤ uPush)
          refine ⟨σ, ?_⟩
          by_contra hnot
          obtain ⟨V, _, hjyV, eV, heV⟩ := exists_affine_trivializing_section M (j y)
          let σV : Γ(M.obj, V) := M.obj.presheaf.map V.leTop.op σ
          obtain ⟨f, hf⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus heV.ge σV
          have hf_not : j y ∉ Z.basicOpen f := by
            intro hjb
            apply hnot
            have hnv_V : M.obj.nonvanishingLocus σV = V ⊓ M.obj.nonvanishingLocus σ := by
              dsimp only [σV]
              rw [Scheme.Modules.nonvanishingLocus_map]
            have hmem : j y ∈ M.obj.nonvanishingLocus σV := by
              rw [← hf, Scheme.Modules.nonvanishingLocus_smul, heV]
              exact ⟨hjb, hjyV⟩
            exact (hnv_V ▸ hmem).2
          -- Evaluate `(ψ ≫ eProj.hom)` on `σ|_V = f • eV` and compare with `u|_{j⁻¹ V}`.
          let θ : M.obj ⟶ (Scheme.Modules.pushforward j).obj MD.obj := ψ ≫ eProj.hom
          have hθ_top : θ.app ⊤ σ = uPush := by
            change eProj.hom.app ⊤ (ψ.app ⊤ σ) = uPush
            rw [hσ]
            change (eProj.inv ≫ eProj.hom).app ⊤ uPush = uPush
            rw [Iso.inv_hom_id]
            rfl
          have hnat : ((Scheme.Modules.pushforward j).obj MD.obj).presheaf.map V.leTop.op
              (θ.app ⊤ σ) = θ.app V σV :=
            (θ.mapPresheaf.naturality_apply V.leTop.op σ).symm
          let wV : Γ(MD.obj, j ⁻¹ᵁ V) := θ.app V eV
          have hθV : θ.app V σV = (j.app V f) • wV := by
            have hsm := congrArg (θ.app V) hf
            dsimp only at hsm
            rw [Scheme.Modules.Hom.app_smul] at hsm
            exact hsm.symm
          have hu_res : MD.obj.presheaf.map (Opens.leTop (j ⁻¹ᵁ V)).op u =
              (j.app V f) • wV := by
            rw [← hθV, ← hnat, hθ_top]
            symm
            change MD.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono j (le_top : V ≤ ⊤))).op
              (MD.obj.presheaf.map (eqToHom j.preimage_top).op u) = _
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
            rfl
          have hy_nv : y ∈ MD.obj.nonvanishingLocus ((j.app V f) • wV) := by
            rw [← hu_res, Scheme.Modules.nonvanishingLocus_map]
            exact ⟨hjyV, hyu⟩
          rw [Scheme.Modules.nonvanishingLocus_smul, ← Scheme.Hom.preimage_basicOpen] at hy_nv
          exact hf_not hy_nv.1
        · -- Case 2: `x ∉ I.support`, so `s` does not vanish at `x`, hence `s^{⊗ k₁}` does not.
          have hx_s : x ∈ N.obj.nonvanishingLocus s := by
            have hcompl : (I.support : Set Z)ᶜ = (N.obj.nonvanishingLocus s : Set Z) :=
              congrArg SetLike.coe (N.compl_support_zeroLocusIdealSheaf s)
            change x ∈ (N.obj.nonvanishingLocus s : Set Z)
            rw [← hcompl]
            exact hxI
          let Nk : InvertibleSheaf Z := N.tensorPowLeft (InvertibleSheaf.trivial Z) k₁
          have hNk_mk : LineBundleClass.mk Nk = LineBundleClass.mk M := by
            dsimp only [Nk, M]
            rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one,
              InvertibleSheaf.mk_zpow (L := N), zpow_natCast]
          let eNk : Nk.obj ≅ M.obj := isoOfMkEq hNk_mk
          let sk : Γ(Nk.obj, ⊤) :=
            N.tensorPowLeftSection (InvertibleSheaf.trivial Z) k₁ ⊤ s (trivOne Z ⊤)
          refine ⟨eNk.hom.app ⊤ sk, ?_⟩
          rw [Scheme.Modules.nonvanishingLocus_hom_app eNk sk,
            InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos N
              (InvertibleSheaf.trivial Z) (by omega) ⊤ s (trivOne Z ⊤),
            nonvanishingLocus_trivOne, inf_top_eq]
          exact hx_s
      obtain ⟨k₁, hk₁_pos, hM_gg⟩ := hex_gg
      -- Step (d): Global generation induces a finite morphism `f : Z ⟶ ℙ^ℓ_k`, hence `LZ` is ample.
      let M : InvertibleSheaf Z := N.zpow (k₁ : ℤ)
      obtain ⟨ℓ, w, hw⟩ := hM_gg.exists_fin_isGeneratingSectionFamily
      let f : Z ⟶ projectiveSpace k ℓ := M.toProjectiveSpace k w hw
      have _ : IsProper f := by
        have _ : IsProper (f ≫ (projectiveSpace k ℓ ↘ Spec (.of k))) := by
          rw [M.toProjectiveSpace_over w hw]
          infer_instance
        exact IsProper.of_comp f (projectiveSpace k ℓ ↘ Spec (.of k))
      have _ : LocallyQuasiFinite f := by
        rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
        by_contra hne
        have hcomp_ne : ((f.quasiFiniteLocus : Set Z)ᶜ).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
          exact hne (SetLike.coe_injective hempty)
        have _ : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace (Z ↘ Spec (.of k))
        obtain ⟨x₀, hx₀_not, hx₀_closed⟩ := nonempty_inter_closedPoints hcomp_ne
          f.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
        let y₀ : projectiveSpace k ℓ := f.base x₀
        have hy₀_closed : IsClosed ({y₀} : Set (projectiveSpace k ℓ)) := by
          have himg : f.base '' ({x₀} : Set Z) = {y₀} := Set.image_singleton
          rw [← himg]
          exact f.isClosedMap _ hx₀_closed
        let F : Set Z := f.base ⁻¹' {y₀}
        have hF_closed : IsClosed F := hy₀_closed.preimage f.continuous
        obtain ⟨j₀, hj₀⟩ := (InvertibleSheaf.isGeneratingSectionFamily_iff_forall M w).mp hw x₀
        have hy₀_U : y₀ ∈ projectiveSpaceBasicOpen k ℓ j₀ := by
          have hmem : x₀ ∈ f ⁻¹ᵁ projectiveSpaceBasicOpen k ℓ j₀ := by
            rwa [M.toProjectiveSpace_preimage_basicOpen w hw j₀]
          exact hmem
        -- Every point `x ∈ F` has `dim (closedPointClosure x) = 0`, hence `{x}` is closed in `Z`.
        have hpt_closed : ∀ x ∈ F, IsClosed ({x} : Set Z) := by
          intro x hxF
          let W := closedPointClosure x
          let ι := closedPointClosureι x
          have hW_dim_le : topologicalKrullDim W ≤ ((r + 1 : ℕ) : WithBot ℕ∞) := by
            rw [topologicalKrullDim_closedPointClosure x, ← hdimZ]
            exact (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
          have _ : Nonempty (IrreducibleCloseds W) :=
            ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ W, isClosed_univ⟩⟩
          have hW_nonneg : (0 : WithBot ℕ∞) ≤ topologicalKrullDim W := Order.krullDim_nonneg
          have hW_dim0 : topologicalKrullDim W = (0 : WithBot ℕ∞) := by
            cases hval : topologicalKrullDim W with
            | bot =>
              rw [hval] at hW_nonneg
              exact absurd hW_nonneg (by simp)
            | coe e =>
              cases e with
              | top =>
                rw [hval] at hW_dim_le
                have h1 : (⊤ : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := by exact_mod_cast hW_dim_le
                exact absurd (le_antisymm le_top h1).symm (ENat.top_ne_natCast _)
              | coe s =>
                cases s with
                | zero => rfl
                | succ s =>
                  exfalso
                  -- `f ∘ ι` maps all of `W` to `y₀ ∈ D_+(j₀)`, so `M|_W ≅ 𝒪_W`.
                  have hW_nv : ((InvertibleSheaf.pullback ι).obj M).obj.IsNowhereVanishing
                      (InvertibleSheaf.pullbackGlobalSection ι M (w j₀)) := by
                    rw [Scheme.Modules.isNowhereVanishing_iff,
                      InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection]
                    apply top_unique
                    intro z _
                    have hsp : x ⤳ ι z := by
                      have h1 := (genericPoint_specializes z).map ι.continuous
                      rwa [closedPointClosureι_genericPoint x] at h1
                    have hfsp : y₀ ⤳ f (ι z) := by
                      have hfx : f x = y₀ := hxF
                      rw [← hfx]
                      exact hsp.map f.continuous
                    have hf_eq : f (ι z) = y₀ := by
                      have hmem : f (ι z) ∈ closure ({y₀} : Set (projectiveSpace k ℓ)) :=
                        specializes_iff_mem_closure.mp hfsp
                      rwa [hy₀_closed.closure_eq] at hmem
                    have hmem : ι z ∈ f ⁻¹ᵁ projectiveSpaceBasicOpen k ℓ j₀ := by
                      change f (ι z) ∈ projectiveSpaceBasicOpen k ℓ j₀
                      rwa [hf_eq]
                    rwa [M.toProjectiveSpace_preimage_basicOpen w hw j₀] at hmem
                  have _ : IsIso (((InvertibleSheaf.pullback ι).obj M).obj.unitHomEquivTop.symm
                      (InvertibleSheaf.pullbackGlobalSection ι M (w j₀))) :=
                    (Scheme.Modules.isIso_unitHomEquivTop_symm_iff_isNowhereVanishing _ _).mpr hW_nv
                  have htriv : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj M) =
                      LineBundleClass.mk (InvertibleSheaf.trivial W) :=
                    LineBundleClass.mk_eq_mk_iff.mpr
                      ⟨(asIso (((InvertibleSheaf.pullback ι).obj M).obj.unitHomEquivTop.symm
                        (InvertibleSheaf.pullbackGlobalSection ι M (w j₀)))).symm ≪≫
                        (InvertibleSheaf.trivialObjIsoUnit W).symm⟩
                  have hsnap0 : snapperDiff k
                      (List.replicate (s + 1) ((InvertibleSheaf.pullback ι).obj M))
                      (𝟙_ W.Modules) = 0 := by
                    rw [snapperDiff_congr_list k (forall₂_replicate (s + 1) htriv) _,
                      List.replicate_succ, snapperDiff_trivial_left]
                  -- On the other hand, `M|_W ≅ (LZ|_W)^{m * k₁}` has positive self-intersection!
                  have _ : IsProper (W ↘ Spec (.of k)) := by
                    change IsProper (ι ≫ (Z ↘ Spec (.of k)))
                    infer_instance
                  have _ : IsNoetherian W := isNoetherian_of_finiteType (W ↘ Spec (.of k))
                  have _ : IsLocallyNoetherian W := inferInstance
                  have hHW : ((InvertibleSheaf.pullback ι).obj HZ).IsAmple := by
                    rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
                    exact (InvertibleSheaf.isAmple_iff.mp hHZ).pullback_of_isClosedImmersion ι
                  have hmk_MW : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj M) =
                      LineBundleClass.mk
                        (((InvertibleSheaf.pullback ι).obj LZ).zpow ((m * k₁ : ℕ) : ℤ)) := by
                    dsimp only [M, N]
                    rw [mk_pullback_zpow, InvertibleSheaf.mk_zpow, mk_pullback_zpow,
                      InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, ← zpow_mul]
                    congr 1
                  have hsuppW : supportDim (𝟙_ W.Modules) ≤ ((s + 1 : ℕ) : WithBot ℕ∞) := by
                    calc
                      supportDim (𝟙_ W.Modules) ≤ topologicalKrullDim W :=
                        (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
                      _ = ((s + 1 : ℕ) : WithBot ℕ∞) := hval
                  have hsnap_pos : 0 < snapperDiff k
                      (List.replicate (s + 1) ((InvertibleSheaf.pullback ι).obj M))
                      (𝟙_ W.Modules) := by
                    rw [snapperDiff_congr_list k (forall₂_replicate (s + 1) hmk_MW) _,
                      snapperDiff_replicate_zpow k _ hHW (s + 1) (𝟙_ W.Modules) hsuppW _ _]
                    have hbase := hposZ x (s + 1) (Nat.succ_pos s) hval
                    have hmk_pos : (0 : ℤ) < ((m * k₁ : ℕ) : ℤ) ^ (s + 1) := by
                      have : 0 < m * k₁ := Nat.mul_pos (by omega) (by omega)
                      positivity
                    exact mul_pos hmk_pos hbase
                  linarith
          exact isClosed_singleton_of_dim_zero k x hW_dim0
        have hF_fin : F.Finite :=
          finite_of_isClosed_of_forall_isClosed_singleton hF_closed hpt_closed
        have _ : Finite (f.fiber (f x₀)) := (f.fiberHomeo (f x₀)).finite_iff.mpr hF_fin
        have hqf : f.QuasiFiniteAt x₀ :=
          Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
        exact hx₀_not hqf
      -- By Zariski's Main Theorem, `f` is finite, so `M ≅ f^* 𝒪(1)` is ample, hence `LZ` is ample!
      have _ : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
      have hpull_amp :
          ((InvertibleSheaf.pullback f).obj (projectiveSpaceTwistingOne k ℓ)).IsAmple := by
        rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
        exact (isAmple_projectiveSpaceTwistingOne k ℓ).pullback_of_isFinite f
      let eTw := M.pullbackTwistingIsoOfToProjectiveSpace k w hw
      have hM_amp : M.IsAmple := by
        rw [InvertibleSheaf.isAmple_iff] at hpull_amp ⊢
        have hmk_eq : LineBundleClass.mk
            ((InvertibleSheaf.pullback f).obj (projectiveSpaceTwistingOne k ℓ)) =
            LineBundleClass.mk M :=
          LineBundleClass.mk_eq_mk_iff.mpr
            ⟨((InvertibleSheaf.toFiniteLocallyFree Z) ⋙
              (Scheme.Modules.isFiniteLocallyFree Z).ι).mapIso eTw⟩
        rwa [← hmk_eq]
      rw [InvertibleSheaf.isAmple_iff] at hM_amp ⊢
      have hmk_M : LineBundleClass.mk M = LineBundleClass.mk LZ ^ (m * k₁) := by
        dsimp only [M, N]
        rw [InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, ← zpow_mul,
          ← Nat.cast_mul, zpow_natCast]
      rw [hmk_M] at hM_amp
      exact (LineBundleClass.isAmple_pow_iff (Nat.mul_pos (by omega) (by omega))).mp hM_amp

end NakaiMoishezon

end AlgebraicGeometry
