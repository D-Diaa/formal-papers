module

public import PaperLib.AlgebraicTopology.ToricTopology.RationalTorusEulerLoc.BorelTateLocalization
public import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.EulerSplicedAbelian
import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.CircleComponentBaer
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Localization.Basic

/-!
# Rank-`1` Circle Torsion-Splicing Category and Divisible Torsion Injectives

This module defines Greenlees's ungraded rank-`1` circle torsion-splicing category
`CircleGreenleesModule` over `(𝒪_ℱ, ℰ_1)` and proves that every componentwise `c_n`-divisible
`ℰ_1`-torsion module defines an injective object `(E, 0, 0)` in `CircleGreenleesModule`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.CircleGreenleesModule`: Greenlees's ungraded
  rank-`1`
  circle torsion-splicing category over `(𝒪_ℱ, ℰ_1)`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.circleGreenleesSphere`: the circle sphere unit
  `S⁰`.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.circleTorsion_injective_of_component_divisible`
  — every componentwise `c_n`-divisible `ℰ_1`-torsion module defines an injective object in
  `CircleGreenleesModule`.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open CategoryTheory
open scoped TensorProduct

public section

/-- Greenlees's ungraded rank-`1` circle torsion-splicing category over `(𝒪_ℱ, ℰ_1)` where
`𝒪_ℱ = ∏_{n ≥ 1} ℚ[c_n]` and `ℰ_1⁻¹ 𝒪_ℱ = t_ℱ`. -/
abbrev CircleGreenleesModule : Type 1 :=
  EulerSplicedModule CircleBorelProduct circleEulerSubmonoid

/-- The sphere unit object `S⁰ = (𝒪_ℱ, ULift ℚ, β_{S⁰})` in the ungraded rank-`1` circle
category. -/
noncomputable abbrev circleGreenleesSphere : CircleGreenleesModule :=
  eulerSplicedSphere CircleBorelProduct circleEulerSubmonoid

private theorem circleTorsion_freeSpan_disjoint {X Y : CircleGreenleesModule}
    (i : X ⟶ Y) {W : Submodule ℚ Y.geomFixed} (projW : Y.geomFixed →ₗ[ℚ] W)
    (hprojW_i : projW.comp i.geomHom = 0) (hprojW_W : ∀ w : W, projW w.1 = w)
    {ι : Type*} (b : Module.Basis ι ℚ W) (sLift : ι → CircleBorelProduct)
    (hsLift : ∀ α, sLift α ∈ circleEulerSubmonoid) (yLift : ι → Y.borelMod)
    (hyLift : ∀ α, Y.splicing (yLift α) =
      sLift α • ((1 : CircleTateRing) ⊗ₜ[ℚ] (b α).1)) :
    Disjoint (LinearMap.range i.borelHom) (Submodule.span CircleBorelProduct (Set.range yLift))
      := by
  classical
  rw [Submodule.disjoint_def]; intro z hz1 hz2
  obtain ⟨x, rfl⟩ := hz1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz2
  have hsplic : Y.splicing (i.borelHom x) =
      ∑ α ∈ c.support, (c α * sLift α) • ((1 : CircleTateRing) ⊗ₜ[ℚ] (b α).1) := by
    rw [← hc, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [map_smul, hyLift α, mul_smul]
  have hproj_lhs : LinearMap.lTensor CircleTateRing projW (Y.splicing (i.borelHom x)) = 0 := by
    rw [i.comm, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hprojW_i]; simp
  have hproj_rhs : LinearMap.lTensor CircleTateRing projW (Y.splicing (i.borelHom x)) =
      ∑ α ∈ c.support, (circleBorelToTate (c α * sLift α)) ⊗ₜ[ℚ] (b α) := by
    rw [hsplic, map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [lTensor_loc_smul, LinearMap.lTensor_tmul, hprojW_W (b α), TensorProduct.smul_tmul',
      Algebra.smul_def, mul_one, ← circleBorelToTate_apply]
  have hsum0 : (∑ α ∈ c.support, (circleBorelToTate (c α * sLift α)) ⊗ₜ[ℚ] (b α)) = 0 :=
    hproj_rhs.symm.trans hproj_lhs
  have hc0 : ∀ α ∈ c.support, c α = 0 := fun α hα ↦ by
    let coord : W →ₗ[ℚ] ℚ := b.coord α
    have hcoord := congrArg (fun t ↦ (TensorProduct.rid ℚ CircleTateRing)
      (LinearMap.lTensor CircleTateRing coord t)) hsum0
    simp only [map_sum, map_zero, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at hcoord
    have hsingle : (∑ β ∈ c.support, (coord (b β)) • circleBorelToTate (c β * sLift β)) =
        circleBorelToTate (c α * sLift α) := by
      rw [Finset.sum_eq_single α]
      · simp [coord]
      · intro β _ hβα
        have h0 : coord (b β) = 0 := by
          simp [coord, b.repr_self, Finsupp.single_eq_of_ne hβα.symm]
        rw [h0, zero_smul]
      · intro h; exact absurd hα h
    have hmul0 : c α * sLift α = 0 :=
      circleBorelToTate_injective (by simpa using hsingle.symm.trans hcoord)
    exact (mem_nonZeroDivisors_iff_right.mp
      (circleEulerSubmonoid_monomial_and_finiteSupport (hsLift α)).2.2) (c α) hmul0
  rw [← hc, Finsupp.sum]
  exact Finset.sum_eq_zero fun α hα ↦ by rw [hc0 α hα, zero_smul]

private theorem circleTorsion_tmul_clear {Y : CircleGreenleesModule}
    {W : Submodule ℚ Y.geomFixed} {ι : Type*} (b : Module.Basis ι ℚ W)
    (sLift : ι → CircleBorelProduct) (hsLift : ∀ α, sLift α ∈ circleEulerSubmonoid)
    (yLift : ι → Y.borelMod)
    (hyLift : ∀ α, Y.splicing (yLift α) = sLift α • ((1 : CircleTateRing) ⊗ₜ[ℚ] (b α).1))
    (t : CircleTateRing) (v : W) :
    ∃ s₁ ∈ circleEulerSubmonoid, ∃ w ∈ Submodule.span CircleBorelProduct (Set.range yLift),
      Y.splicing w = s₁ • LinearMap.lTensor CircleTateRing W.subtype (t ⊗ₜ[ℚ] v) := by
  classical
  induction t using Localization.induction_on with
  | H a =>
    rcases a with ⟨r, s⟩
    let coeff := b.repr v
    let sProd : CircleBorelProduct := s.1 * ∏ α ∈ coeff.support, sLift α
    have hsProd : sProd ∈ circleEulerSubmonoid :=
      circleEulerSubmonoid.mul_mem s.2 (circleEulerSubmonoid.prod_mem fun α _ ↦ hsLift α)
    let w : Y.borelMod :=
      ∑ α ∈ coeff.support, (algebraMap ℚ CircleBorelProduct (coeff α) * r *
        ∏ β ∈ coeff.support.erase α, sLift β) • yLift α
    have hw_mem : w ∈ Submodule.span CircleBorelProduct (Set.range yLift) :=
      Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
    refine ⟨sProd, hsProd, w, hw_mem, ?_⟩
    rw [map_sum]
    have hv : v = ∑ α ∈ coeff.support, coeff α • b α := by
      simpa [coeff, Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.linearCombination_repr v).symm
    have h1 : LinearMap.lTensor CircleTateRing W.subtype (Localization.mk r s ⊗ₜ[ℚ] v) =
        ∑ α ∈ coeff.support, ((coeff α) • Localization.mk r s) ⊗ₜ[ℚ] (b α).1 := by
      conv_lhs => rw [hv]; rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [LinearMap.lTensor_tmul, Submodule.coe_subtype, Submodule.coe_smul_of_tower,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [h1, Finset.smul_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [map_smul, hyLift α, smul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      Algebra.smul_def, Algebra.smul_def]
    congr 1
    rw [mul_one, mul_assoc (algebraMap ℚ CircleBorelProduct (coeff α) * r),
      Finset.prod_erase_mul coeff.support sLift hα]
    have hmk : algebraMap CircleBorelProduct CircleTateRing s.1 * Localization.mk r s =
        algebraMap CircleBorelProduct CircleTateRing r := by
      rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_spec']
    rw [Algebra.smul_def, map_mul, map_mul,
      show sProd = s.1 * ∏ x ∈ coeff.support, sLift x from rfl, map_mul]
    set A := algebraMap ℚ CircleTateRing (coeff α)
    set B := algebraMap CircleBorelProduct CircleTateRing r
    set C := algebraMap CircleBorelProduct CircleTateRing (∏ x ∈ coeff.support, sLift x)
    set D := algebraMap CircleBorelProduct CircleTateRing s.1
    change A * B * C = D * C * (A * Localization.mk r s)
    calc A * B * C = C * (A * B) := mul_comm (A * B) C
      _ = C * (A * (D * Localization.mk r s)) := by rw [hmk]
      _ = D * C * (A * Localization.mk r s) := by
          rw [mul_left_comm A D, ← mul_assoc C D, mul_comm C D, mul_assoc]

private theorem circleTorsion_quotient_mem {X Y : CircleGreenleesModule}
    (i : X ⟶ Y) (retV : Y.geomFixed →ₗ[ℚ] X.geomFixed)
    {W : Submodule ℚ Y.geomFixed} (projW : Y.geomFixed →ₗ[ℚ] W)
    (hdecompV : i.geomHom.comp retV + W.subtype.comp projW = LinearMap.id)
    {ι : Type*} (b : Module.Basis ι ℚ W) (sLift : ι → CircleBorelProduct)
    (hsLift : ∀ α, sLift α ∈ circleEulerSubmonoid) (yLift : ι → Y.borelMod)
    (hyLift : ∀ α, Y.splicing (yLift α) = sLift α • ((1 : CircleTateRing) ⊗ₜ[ℚ] (b α).1))
    (y : Y.borelMod) :
    ∃ s ∈ circleEulerSubmonoid,
      s • y ∈ LinearMap.range i.borelHom ⊔ Submodule.span CircleBorelProduct (Set.range yLift) := by
  let freeSpan := Submodule.span CircleBorelProduct (Set.range yLift)
  let uX := LinearMap.lTensor CircleTateRing retV (Y.splicing y)
  obtain ⟨s₀, hs₀, x₀, hx₀⟩ := X.coker_torsion uX
  let uW := LinearMap.lTensor CircleTateRing projW (Y.splicing y)
  have huW_clear : ∃ s₁ ∈ circleEulerSubmonoid, ∃ w ∈ freeSpan,
      Y.splicing w = s₁ • LinearMap.lTensor CircleTateRing W.subtype uW := by
    induction uW using TensorProduct.inductionOn with
    | tmul t v => exact circleTorsion_tmul_clear b sLift hsLift yLift hyLift t v
    | add _ _ ha₁ ha₂ =>
      obtain ⟨s₁, hs₁, w₁, hw₁, h₁⟩ := ha₁
      obtain ⟨s₂, hs₂, w₂, hw₂, h₂⟩ := ha₂
      refine ⟨s₁ * s₂, circleEulerSubmonoid.mul_mem hs₁ hs₂,
        s₂ • w₁ + s₁ • w₂, freeSpan.add_mem (freeSpan.smul_mem _ hw₁)
          (freeSpan.smul_mem _ hw₂), ?_⟩
      rw [map_add, map_smul, map_smul, h₁, h₂, map_add, smul_add, smul_smul, smul_smul,
        mul_comm s₂ s₁]
  obtain ⟨s₁, hs₁, w, hw_mem, hw_eq⟩ := huW_clear
  have hdecomp_spl : Y.splicing y =
      LinearMap.lTensor CircleTateRing i.geomHom uX +
      LinearMap.lTensor CircleTateRing W.subtype uW := by
    have h2 := congrArg (fun L ↦ LinearMap.lTensor CircleTateRing L (Y.splicing y)) hdecompV
    simpa [LinearMap.lTensor_add, LinearMap.lTensor_comp, uX, uW] using h2.symm
  have hdiff_spl : Y.splicing ((s₀ * s₁) • y - (s₁ • i.borelHom x₀ + s₀ • w)) = 0 := by
    rw [map_sub, map_smul, map_add, map_smul, map_smul, i.comm, hx₀, hw_eq, hdecomp_spl,
      smul_add, lTensor_loc_smul, smul_smul, smul_smul, mul_comm s₁ s₀, sub_self]
  obtain ⟨s₂, hs₂, hs₂_kill⟩ := Y.ker_torsion _ hdiff_spl
  refine ⟨s₂ * (s₀ * s₁), circleEulerSubmonoid.mul_mem hs₂
    (circleEulerSubmonoid.mul_mem hs₀ hs₁), ?_⟩
  have heq : (s₂ * (s₀ * s₁)) • y = s₂ • (s₁ • i.borelHom x₀ + s₀ • w) := by
    rw [mul_smul]; exact sub_eq_zero.mp (by simpa [smul_sub] using hs₂_kill)
  rw [heq]
  exact Submodule.smul_mem _ s₂ (Submodule.add_mem _
    (Submodule.smul_mem _ s₁ (Submodule.mem_sup_left ⟨x₀, rfl⟩))
    (Submodule.smul_mem _ s₀ (Submodule.mem_sup_right hw_mem)))

/-- Every `ℰ_1`-torsion module `E` whose `n`-th idempotent component `e_n E` is `c_n`-divisible
for every `n : ℕ+` defines an injective object `(E, 0, 0)` in `CircleGreenleesModule`. -/
theorem circleTorsion_injective_of_component_divisible (E : Type) [AddCommGroup E]
    [Module CircleBorelProduct E] [Module ℚ E] [IsScalarTower ℚ CircleBorelProduct E]
    (hE_tor : ∀ x : E, ∃ s ∈ circleEulerSubmonoid, s • x = 0)
    (hE_div : ∀ (n : ℕ+) (x : E), circleIdempotent n • x = x →
      ∃ y : E, circleIdempotent n • y = y ∧ circleRepEulerClass n • y = x) :
    Injective (eulerSplicedTorsion CircleBorelProduct circleEulerSubmonoid E hE_tor) where
  factors {X Y} f i _ := by
    classical
    have hib : Function.Injective i.borelHom := (eulerSpliced_mono_injective i).1
    have hig : Function.Injective i.geomHom := (eulerSpliced_mono_injective i).2
    obtain ⟨retV, hretV⟩ :=
      LinearMap.exists_leftInverse_of_injective i.geomHom (LinearMap.ker_eq_bot.mpr hig)
    let W : Submodule ℚ Y.geomFixed := LinearMap.ker retV
    let projW : Y.geomFixed →ₗ[ℚ] W :=
      (LinearMap.id - i.geomHom.comp retV).codRestrict W fun v ↦ by
        change retV (v - i.geomHom (retV v)) = 0
        rw [map_sub, show retV (i.geomHom (retV v)) = retV v from
          LinearMap.congr_fun hretV (retV v), sub_self]
    have hprojW_i : projW.comp i.geomHom = 0 := by
      ext v; change i.geomHom v - i.geomHom (retV (i.geomHom v)) = 0
      rw [show retV (i.geomHom v) = v from LinearMap.congr_fun hretV v, sub_self]
    have hprojW_W : ∀ w : W, projW w.1 = w := fun w ↦ Subtype.ext (by
      change w.1 - i.geomHom (retV w.1) = w.1; rw [w.2, map_zero, sub_zero])
    have hdecompV : i.geomHom.comp retV + W.subtype.comp projW = LinearMap.id := by
      ext v; change i.geomHom (retV v) + (v - i.geomHom (retV v)) = v; abel
    let b := Module.Basis.ofVectorSpace ℚ W
    choose sLift hsLift yLift hyLift using
      fun α ↦ Y.coker_torsion ((1 : CircleTateRing) ⊗ₜ[ℚ] (b α).1)
    let freeSpan : Submodule CircleBorelProduct Y.borelMod :=
      Submodule.span CircleBorelProduct (Set.range yLift)
    let M : Submodule CircleBorelProduct Y.borelMod := LinearMap.range i.borelHom ⊔ freeSpan
    have hdisj := circleTorsion_freeSpan_disjoint i projW hprojW_i hprojW_W b sLift hsLift yLift
      hyLift
    have hM_def : ∀ z : M, ∃ x : X.borelMod, ∃ w ∈ freeSpan, z.1 = i.borelHom x + w := by
      rintro ⟨z, hz⟩; obtain ⟨z₁, ⟨x, rfl⟩, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨x, z₂, hz₂, rfl⟩
    have hM_uniq : ∀ {x₁ x₂ : X.borelMod} {w₁ w₂ : Y.borelMod},
        w₁ ∈ freeSpan → w₂ ∈ freeSpan → i.borelHom x₁ + w₁ = i.borelHom x₂ + w₂ → x₁ = x₂ := by
      intro x₁ x₂ w₁ w₂ hw₁ hw₂ heq
      have hdiff : i.borelHom (x₁ - x₂) = w₂ - w₁ := by
        rw [map_sub, sub_eq_iff_eq_add]
        calc i.borelHom x₁ = i.borelHom x₂ + w₂ - w₁ := by rw [← heq, add_sub_cancel_right]
          _ = w₂ - w₁ + i.borelHom x₂ := by abel
      have hmem : i.borelHom (x₁ - x₂) ∈ LinearMap.range i.borelHom ⊓ freeSpan :=
        ⟨⟨x₁ - x₂, rfl⟩, hdiff ▸ freeSpan.sub_mem hw₂ hw₁⟩
      rw [hdisj.eq_bot] at hmem
      exact sub_eq_zero.mp (hib (by simpa using hmem))
    choose xOf wOf hwOf hdecomp using hM_def
    let fM : M →ₗ[CircleBorelProduct] E :=
      { toFun := fun z ↦ f.borelHom (xOf z)
        map_add' := fun z₁ z₂ ↦ by
          have hx : xOf (z₁ + z₂) = xOf z₁ + xOf z₂ :=
            hM_uniq (hwOf (z₁ + z₂)) (freeSpan.add_mem (hwOf z₁) (hwOf z₂)) (by
              rw [← hdecomp (z₁ + z₂), Submodule.coe_add, hdecomp z₁, hdecomp z₂, map_add]; abel)
          rw [hx, map_add]; rfl
        map_smul' := fun r z ↦ by
          have hx : xOf (r • z) = r • xOf z :=
            hM_uniq (hwOf (r • z)) (freeSpan.smul_mem r (hwOf z)) (by
              rw [← hdecomp (r • z), SetLike.val_smul, hdecomp z, smul_add, map_smul])
          rw [hx, map_smul]; rfl }
    have hYM_tor : ∀ y : Y.borelMod, ∃ s ∈ circleEulerSubmonoid, s • y ∈ M :=
      fun y ↦ circleTorsion_quotient_mem i retV projW hdecompV b sLift hsLift yLift hyLift y
    obtain ⟨g, hg⟩ := circleTorsion_submodule_extend E hE_tor hE_div M fM hYM_tor
    refine ⟨{ borelHom := g, geomHom := 0, comm := fun y ↦ (by
      change (0 : CircleTateRing ⊗[ℚ] PUnit) =
        LinearMap.lTensor CircleTateRing (0 : Y.geomFixed →ₗ[ℚ] PUnit) (Y.splicing y)
      induction Y.splicing y using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ _ _ => simp) }, ?_⟩
    refine eulerSplicedHom_ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun _ ↦ by
      change (0 : PUnit) = _; exact Subsingleton.elim _ _)
    let zx : M := ⟨i.borelHom x, Submodule.mem_sup_left ⟨x, rfl⟩⟩
    have hx : xOf zx = x :=
      hM_uniq (hwOf zx) freeSpan.zero_mem (by simpa using (hdecomp zx).symm)
    exact (hg zx).trans (congrArg f.borelHom hx)

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
