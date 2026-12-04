/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.ReducedSuspension
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace

import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Exactness
import PaperLib.AlgebraicTopology.Homotopy.GaneaSectionDiamond
import PaperLib.AlgebraicTopology.Homotopy.SmashProduct
import PaperLib.AlgebraicTopology.SingularHomology.PuppeSequence
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashHomology
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.Topology.Homotopy.Extension.Collapse
import TauCeti.Topology.Homotopy.Extension.Pushout
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt

/-!
# Odd-Degree Moore Space Smash Commutativity

This module proves Neisendorfer's commutativity theorem for the `3`-dimensional odd-degree Moore
space `P^3(d) ≃_* Σ P^2(d)`: for every odd natural number `d` and every pointed space `(X, x₀)`,
the suspension group `[Σ (mooreSpace 2 d, mooreBasepoint 2 d), (X, x₀)]_*` (and equivalently
`[Σ C_*(sphereDegreeMap 0 d), (X, x₀)]_*`) is abelian.

1. **Mapping-cone collapse and Hurewicz lift on `P^2(d) ∧ P^2(d)`**: Proves the general cofibration
   collapse equivalence `MappingCone (subtypeVal S) ≃ₕ Y` for closed cofibrations `S ⊆ X`, deduces
   that `H_2(M × M; ℤ) → H_2(M ∧ M; ℤ)` is surjective via the Puppe homology sequence, and lifts
   the `d`-torsion and swap-negation laws from `H_2(M × M; ℤ)` to `π_2(M ∧ M, y₀)` via the absolute
   Hurewicz isomorphism.
2. **Nullhomotopy of the odd-degree reduced diagonal**: Identifies `[Σ S^{k+1}, Y]_* ≃* π_{k+2}(Y)`
   via `sphereSuspHomeo`, and combines Puppe exactness with the mapping-cone coaction to prove that
   the reduced diagonal `Δ̄ : P^2(d) → P^2(d) ∧ P^2(d)` is pointed-nullhomotopic for odd `d`.
3. **Commutator factorization and abelianity**: Constructs an explicit pointed nullhomotopy of the
   loop commutator `(a(x) · b(y)) · (a(x)⁻¹ · b(y)⁻¹)` on the wedge `W ⊆ M × M`, extends it to
   `M × M` via the homotopy extension property, factors the time-`1` map through `M ∧ M`, and
   restricts to the diagonal to prove `mul_comm` in `[Σ P^2(d), X]_*`.

## Main definitions

- `sphereSuspMulEquivPi`: canonical group isomorphism `[Σ S^{k+1}, Y]_* ≃* π_{k+2}(Y, y₀)` induced
  by `sphereSuspHomeo k`.

## Main results

- `mul_comm_reducedSuspension_mooreSpace2`: `[Σ (mooreSpace 2 d), X]_*` is commutative for `Odd d`.
- `mul_comm_reducedSuspension_mooreCone0`: `[Σ C_*(sphereDegreeMap 0 d), X]_*` is commutative for
  `Odd d`.

## References

- J. A. Neisendorfer, *Algebraic Methods in Unstable Homotopy Theory*, New Mathematical
  Monographs **12**, Cambridge University Press, 2010, Ch. 1–2 (Theorem 1.7.3).
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §0, §2.2, §4.2.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Metric Set Topology Topology.Homotopy AlgebraicTopology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashHomology
open scoped unitInterval Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashComm

/-! ### 1. Mapping-Cone Collapse, Homology Surjectivity, and Hurewicz Lift -/

private def coneIncl {X : Type} [TopologicalSpace X] {S : Set X} :
    C(TauCeti.TopologicalCone S, TauCeti.MappingCone (ContinuousMap.subtypeVal S)) :=
  TauCeti.MappingCone.lift (TauCeti.MappingCone.apex (ContinuousMap.subtypeVal S))
    (TauCeti.MappingCone.mkCyl (ContinuousMap.subtypeVal S))
    ((TauCeti.MappingCone.mkBase (ContinuousMap.subtypeVal S)).comp (ContinuousMap.subtypeVal S))
    (fun _ ↦ TauCeti.MappingCone.mkCyl_zero _)
    (fun s ↦ TauCeti.MappingCone.mkCyl_one s)

private lemma coneIncl_apex {X : Type} [TopologicalSpace X] {S : Set X} :
    coneIncl (S := S) (TauCeti.MappingCone.apex (ContinuousMap.id S)) =
      TauCeti.MappingCone.apex (ContinuousMap.subtypeVal S) :=
  TauCeti.MappingCone.lift_apex _ _

private lemma coneIncl_mkCyl {X : Type} [TopologicalSpace X] {S : Set X} (p : I × S) :
    coneIncl (S := S) (TauCeti.MappingCone.mkCyl (ContinuousMap.id S) p) =
      TauCeti.MappingCone.mkCyl (ContinuousMap.subtypeVal S) p :=
  TauCeti.MappingCone.lift_mkCyl _ _ p

private lemma coneIncl_mkBase {X : Type} [TopologicalSpace X] {S : Set X} (s : S) :
    coneIncl (S := S) (TauCeti.MappingCone.mkBase (ContinuousMap.id S) s) =
      TauCeti.MappingCone.mkBase (ContinuousMap.subtypeVal S) s.1 :=
  TauCeti.MappingCone.lift_mkBase _ _ s

private lemma coneIncl_injective {X : Type} [TopologicalSpace X] {S : Set X} :
    Function.Injective (coneIncl (S := S)) := by
  intro a b hab
  induction a using TauCeti.MappingCone.ind with
  | hapex =>
    induction b using TauCeti.MappingCone.ind with
    | hapex => rfl
    | hcyl q =>
      rcases q with ⟨t, x⟩
      rw [coneIncl_apex, coneIncl_mkCyl] at hab
      obtain rfl : t = 0 := TauCeti.MappingCone.apex_eq_mkCyl_iff.1 hab
      exact (TauCeti.MappingCone.mkCyl_zero x).symm
    | hbase y =>
      rw [coneIncl_apex, coneIncl_mkBase] at hab
      exact absurd hab (TauCeti.MappingCone.apex_ne_mkBase y.1)
  | hcyl p =>
    induction b using TauCeti.MappingCone.ind with
    | hapex =>
      rcases p with ⟨t, x⟩
      rw [coneIncl_mkCyl, coneIncl_apex] at hab
      obtain rfl : t = 0 := TauCeti.MappingCone.mkCyl_eq_apex_iff.1 hab
      exact TauCeti.MappingCone.mkCyl_zero x
    | hcyl q =>
      rw [coneIncl_mkCyl, coneIncl_mkCyl, TauCeti.MappingCone.mkCyl_eq_mkCyl_iff] at hab
      rw [TauCeti.MappingCone.mkCyl_eq_mkCyl_iff]
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, Subtype.ext h3⟩)
    | hbase y =>
      rw [coneIncl_mkCyl, coneIncl_mkBase, TauCeti.MappingCone.mkCyl_eq_mkBase_iff] at hab
      rw [TauCeti.MappingCone.mkCyl_eq_mkBase_iff]
      exact ⟨hab.1, Subtype.ext hab.2⟩
  | hbase x =>
    induction b using TauCeti.MappingCone.ind with
    | hapex =>
      rw [coneIncl_mkBase, coneIncl_apex] at hab
      exact absurd hab (TauCeti.MappingCone.mkBase_ne_apex x.1)
    | hcyl q =>
      rw [coneIncl_mkBase, coneIncl_mkCyl, TauCeti.MappingCone.mkBase_eq_mkCyl_iff] at hab
      rw [TauCeti.MappingCone.mkBase_eq_mkCyl_iff]
      exact ⟨hab.1, Subtype.ext hab.2⟩
    | hbase y =>
      rw [coneIncl_mkBase, coneIncl_mkBase] at hab
      exact congrArg (TauCeti.MappingCone.mkBase (ContinuousMap.id S))
        (Subtype.ext (TauCeti.MappingCone.mkBase_inj.1 hab))

private lemma isClosedEmbedding_coneIncl {X : Type} [TopologicalSpace X] {S : Set X}
    (hS : IsClosed S) : IsClosedEmbedding (coneIncl (S := S)) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (coneIncl (S := S)).continuous
    coneIncl_injective fun F hF ↦ ?_
  rw [TauCeti.MappingCone.isClosed_iff_preimages] at hF ⊢
  constructor
  · have hpre : TauCeti.MappingCone.mkCyl (ContinuousMap.subtypeVal S) ⁻¹' (coneIncl '' F) =
        TauCeti.MappingCone.mkCyl (ContinuousMap.id S) ⁻¹' F := by
      ext p; simp only [mem_preimage, mem_image]
      refine ⟨fun ⟨a, ha, hEq⟩ ↦ ?_,
        fun hp ↦ ⟨TauCeti.MappingCone.mkCyl (ContinuousMap.id S) p, hp, coneIncl_mkCyl p⟩⟩
      exact (coneIncl_injective (hEq.trans (coneIncl_mkCyl p).symm)) ▸ ha
    rw [hpre]; exact hF.1
  · have hpre : TauCeti.MappingCone.mkBase (ContinuousMap.subtypeVal S) ⁻¹' (coneIncl '' F) =
        Subtype.val '' (TauCeti.MappingCone.mkBase (ContinuousMap.id S) ⁻¹' F) := by
      ext x; simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨a, ha, hEq⟩
        induction a using TauCeti.MappingCone.ind with
        | hapex =>
          rw [coneIncl_apex] at hEq
          exact absurd hEq (TauCeti.MappingCone.apex_ne_mkBase x)
        | hcyl p =>
          rcases p with ⟨t, s⟩
          rw [coneIncl_mkCyl] at hEq
          rcases TauCeti.MappingCone.mkCyl_eq_mkBase_iff.1 hEq with ⟨rfl, rfl⟩
          refine ⟨s, ?_, rfl⟩
          change TauCeti.MappingCone.mkBase (ContinuousMap.id S) ((ContinuousMap.id S) s) ∈ F
          rwa [← TauCeti.MappingCone.mkCyl_one s]
        | hbase s =>
          rw [coneIncl_mkBase] at hEq
          exact ⟨s, ha, TauCeti.MappingCone.mkBase_inj.1 hEq⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨TauCeti.MappingCone.mkBase (ContinuousMap.id S) s, hs, coneIncl_mkBase s⟩
    rw [hpre]
    exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ hF.2

private lemma isPushout_mappingCone_subtypeVal {X : Type} [TopologicalSpace X] (S : Set X) :
    IsPushout (TopCat.ofHom (ContinuousMap.subtypeVal S))
      (TopCat.ofHom (TauCeti.MappingCone.mkBase (ContinuousMap.id S)))
      (TopCat.ofHom (TauCeti.MappingCone.mkBase (ContinuousMap.subtypeVal S)))
      (TopCat.ofHom (coneIncl (S := S))) := by
  have hw : TopCat.ofHom (ContinuousMap.subtypeVal S) ≫
      TopCat.ofHom (TauCeti.MappingCone.mkBase (ContinuousMap.subtypeVal S)) =
      TopCat.ofHom (TauCeti.MappingCone.mkBase (ContinuousMap.id S)) ≫
        TopCat.ofHom (coneIncl (S := S)) := by
    apply TopCat.ext; intro s
    change TauCeti.MappingCone.mkBase (ContinuousMap.subtypeVal S) s.1 =
      coneIncl (TauCeti.MappingCone.mkBase (ContinuousMap.id S) s)
    exact (coneIncl_mkBase s).symm
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
    (fun s ↦ TopCat.ofHom <| TauCeti.MappingCone.lift
      (s.inr (TauCeti.MappingCone.apex (ContinuousMap.id S)))
      (s.inr.hom.comp (TauCeti.MappingCone.mkCyl (ContinuousMap.id S)))
      s.inl.hom
      (fun x ↦ by
        change s.inr (TauCeti.MappingCone.mkCyl (ContinuousMap.id S) (0, x)) = _
        rw [TauCeti.MappingCone.mkCyl_zero])
      (fun x ↦ by
        change s.inr (TauCeti.MappingCone.mkCyl (ContinuousMap.id S) (1, x)) = s.inl x.1
        rw [TauCeti.MappingCone.mkCyl_one]
        exact (ConcreteCategory.congr_hom s.condition x).symm))
    (fun s ↦ by
      apply TopCat.ext; intro x
      exact TauCeti.MappingCone.lift_mkBase _ _ x)
    (fun s ↦ by
      apply TopCat.ext; intro z
      induction z using TauCeti.MappingCone.ind with
      | hapex =>
        change (TauCeti.MappingCone.lift _ _ _ _ _) (coneIncl _) = _
        rw [coneIncl_apex, TauCeti.MappingCone.lift_apex]
      | hcyl p =>
        change (TauCeti.MappingCone.lift _ _ _ _ _) (coneIncl _) = _
        rw [coneIncl_mkCyl, TauCeti.MappingCone.lift_mkCyl]; rfl
      | hbase x =>
        change (TauCeti.MappingCone.lift _ _ _ _ _) (coneIncl _) = _
        rw [coneIncl_mkBase, TauCeti.MappingCone.lift_mkBase]
        exact ConcreteCategory.congr_hom s.condition x)
    (fun s m hml hmr ↦ by
      apply TopCat.ext; intro z
      induction z using TauCeti.MappingCone.ind with
      | hapex =>
        have h := ConcreteCategory.congr_hom hmr (TauCeti.MappingCone.apex (ContinuousMap.id S))
        change m (coneIncl _) = _ at h
        rw [coneIncl_apex] at h
        exact h.trans (TauCeti.MappingCone.lift_apex _ _).symm
      | hcyl p =>
        have h := ConcreteCategory.congr_hom hmr (TauCeti.MappingCone.mkCyl (ContinuousMap.id S) p)
        change m (coneIncl _) = _ at h
        rw [coneIncl_mkCyl] at h
        refine h.trans ?_
        exact (TauCeti.MappingCone.lift_mkCyl
          (g := s.inr.hom.comp (TauCeti.MappingCone.mkCyl (ContinuousMap.id S))) _ _ p).symm
      | hbase x =>
        have h := ConcreteCategory.congr_hom hml x
        exact h.trans (TauCeti.MappingCone.lift_mkBase _ _ x).symm))

private lemma collapse_mappingCone_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {S : Set X} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hS_hep : TauCeti.HasHomotopyExtensionProperty S) (q : C(X, Y)) (hq_quot : IsQuotientMap q)
    (hq_fib : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ S ∧ y ∈ S)) (y₀ : Y) (hy₀ : ∀ x ∈ S, q x = y₀) :
    ∃ e : ContinuousMap.HomotopyEquiv (TauCeti.MappingCone (ContinuousMap.subtypeVal S)) Y,
      ∀ x : X, e.toFun (TauCeti.MappingCone.mkBase (ContinuousMap.subtypeVal S) x) = q x := by
  let ι : C(S, X) := ContinuousMap.subtypeVal S
  let hPO := isPushout_mappingCone_subtypeVal S
  have hrange_ι : range (TopCat.ofHom ι) = S := Subtype.range_coe
  have hHEP : TauCeti.HasHomotopyExtensionProperty (range (coneIncl (S := S))) :=
    hPO.hasHomotopyExtensionProperty_range_inr IsEmbedding.subtypeVal (hrange_ι.symm ▸ hS_hep)
  have hce := isClosedEmbedding_coneIncl hS_closed
  have _ : ContractibleSpace (range (coneIncl (S := S))) :=
    hce.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.contractibleSpace
  let π : C(TauCeti.MappingCone ι, Y) :=
    TauCeti.MappingCone.lift y₀ (ContinuousMap.const (I × S) y₀) q (fun _ ↦ rfl)
      (fun s ↦ (hy₀ s.1 s.2).symm)
  have hπ_apex : π (TauCeti.MappingCone.apex ι) = y₀ := TauCeti.MappingCone.lift_apex _ _
  have hπ_cyl (p : I × S) : π (TauCeti.MappingCone.mkCyl ι p) = y₀ :=
    TauCeti.MappingCone.lift_mkCyl _ _ p
  have hπ_base (x : X) : π (TauCeti.MappingCone.mkBase ι x) = q x :=
    TauCeti.MappingCone.lift_mkBase _ _ x
  have hπ_quot : IsQuotientMap π := by
    rw [isQuotientMap_iff, isCoinducing_iff]
    refine ⟨fun U ↦ ⟨fun hU ↦ hq_quot.isOpen_preimage.1 ?_, fun hU ↦ hU.preimage π.continuous⟩,
      fun y ↦ ?_⟩
    · have hpre : q ⁻¹' U = TauCeti.MappingCone.mkBase ι ⁻¹' (π ⁻¹' U) := by
        ext x; simp [hπ_base]
      rw [hpre]; exact hU.preimage (TauCeti.MappingCone.mkBase ι).continuous
    · obtain ⟨x, rfl⟩ := hq_quot.surjective y
      exact ⟨TauCeti.MappingCone.mkBase ι x, hπ_base x⟩
  have hmem_range (z : TauCeti.MappingCone ι) :
      z ∈ range (coneIncl (S := S)) ↔ π z = y₀ := by
    constructor
    · rintro ⟨a, rfl⟩
      induction a using TauCeti.MappingCone.ind with
      | hapex => rw [coneIncl_apex, hπ_apex]
      | hcyl p => rw [coneIncl_mkCyl, hπ_cyl]
      | hbase s => rw [coneIncl_mkBase, hπ_base]; exact hy₀ s.1 s.2
    · intro hz
      induction z using TauCeti.MappingCone.ind with
      | hapex => exact ⟨TauCeti.MappingCone.apex _, coneIncl_apex⟩
      | hcyl p => exact ⟨TauCeti.MappingCone.mkCyl _ p, coneIncl_mkCyl p⟩
      | hbase x =>
        rw [hπ_base] at hz
        obtain ⟨s₀, hs₀⟩ := hS_ne
        have hqx : q x = q s₀ := hz.trans (hy₀ s₀ hs₀).symm
        rcases (hq_fib x s₀).1 hqx with rfl | ⟨hxS, _⟩
        · exact ⟨TauCeti.MappingCone.mkBase _ ⟨x, hs₀⟩, coneIncl_mkBase ⟨x, hs₀⟩⟩
        · exact ⟨TauCeti.MappingCone.mkBase _ ⟨x, hxS⟩, coneIncl_mkBase ⟨x, hxS⟩⟩
  have hπ_fib : ∀ z₁ z₂, π z₁ = π z₂ ↔
      z₁ = z₂ ∨ (z₁ ∈ range (coneIncl (S := S)) ∧ z₂ ∈ range (coneIncl (S := S))) := by
    intro z₁ z₂
    constructor
    · intro h
      by_cases h1 : π z₁ = y₀
      · exact Or.inr ⟨(hmem_range z₁).2 h1, (hmem_range z₂).2 (h.symm.trans h1)⟩
      · left
        have hz₁ : ∃ x₁, z₁ = TauCeti.MappingCone.mkBase ι x₁ ∧ x₁ ∉ S := by
          induction z₁ using TauCeti.MappingCone.ind with
          | hapex => exact absurd hπ_apex h1
          | hcyl p => exact absurd (hπ_cyl p) h1
          | hbase x₁ => exact ⟨x₁, rfl, fun hx ↦ h1 ((hπ_base x₁).trans (hy₀ x₁ hx))⟩
        have hz₂ : ∃ x₂, z₂ = TauCeti.MappingCone.mkBase ι x₂ ∧ x₂ ∉ S := by
          induction z₂ using TauCeti.MappingCone.ind with
          | hapex => exact absurd (h.trans hπ_apex) h1
          | hcyl p => exact absurd (h.trans (hπ_cyl p)) h1
          | hbase x₂ => exact ⟨x₂, rfl, fun hx ↦ h1 (h.trans ((hπ_base x₂).trans (hy₀ x₂ hx)))⟩
        rcases hz₁ with ⟨x₁, rfl, hx₁⟩
        rcases hz₂ with ⟨x₂, rfl, hx₂⟩
        rw [hπ_base, hπ_base] at h
        rcases (hq_fib x₁ x₂).1 h with rfl | ⟨hx, _⟩
        · rfl
        · exact absurd hx hx₁
    · rintro (rfl | ⟨h1, h2⟩)
      · rfl
      · exact ((hmem_range z₁).1 h1).trans ((hmem_range z₂).1 h2).symm
  exact ⟨hHEP.collapseHomotopyEquiv hπ_quot hπ_fib, fun x ↦
    (TauCeti.HasHomotopyExtensionProperty.collapseHomotopyEquiv_apply hHEP hπ_quot hπ_fib _).trans
      (hπ_base x)⟩

private lemma mappingConeHomologyι_succ_comp_ι {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (R : ModuleCat.{0} ℤ) (n : ℕ) :
    TauCeti.mappingConeHomologyι f R (n + 1) ≫
        (TauCeti.reducedSingularHomologyι R (n + 1)).app (TopCat.of (TauCeti.MappingCone f)) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj R).map
        (TopCat.ofHom (TauCeti.MappingCone.mkBase f)) := by
  have hι_iso : IsIso ((TauCeti.reducedSingularHomologyι R (n + 1)).app
      (TopCat.of (TauCeti.MappingCone f))) := by
    rw [TauCeti.reducedSingularHomologyι_succ_app]; infer_instance
  have hcomp : IsIso ((TauCeti.reducedSingularHomologyι R (n + 1)).app
      (TopCat.of (TauCeti.MappingCone f)) ≫
      (TauCeti.mappingConeApexPair f).singularHomologyπ R (n + 1)) := by
    rw [← TauCeti.mappingConeReducedToRelIso_hom]; infer_instance
  have hπ_iso : IsIso ((TauCeti.mappingConeApexPair f).singularHomologyπ R (n + 1)) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hι_iso hcomp
  have hcancel : (TauCeti.mappingConeReducedToRelIso f R (n + 1)).inv ≫
      (TauCeti.reducedSingularHomologyι R (n + 1)).app (TopCat.of (TauCeti.MappingCone f)) ≫
      (TauCeti.mappingConeApexPair f).singularHomologyπ R (n + 1) = 𝟙 _ := by
    rw [← TauCeti.mappingConeReducedToRelIso_hom, Iso.inv_hom_id]
  apply (cancel_mono ((TauCeti.mappingConeApexPair f).singularHomologyπ R (n + 1))).1
  rw [TauCeti.mappingConeHomologyι_def]
  exact (Category.assoc _ _ _).trans <| (Category.assoc _ _ _).trans <|
    congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans hcancel)).trans (Category.comp_id _)

private lemma epi_singularHomology2_smashMk (d : ℕ) :
    Epi (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (TauCeti.SmashProduct.mk (moorePoleBase d) (moorePoleBase d)))) := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let M := moorePoleModel d
  let p₀ := moorePoleBase d
  let W := mooreWedgeSet d
  let L := mooreWedgeLeft d
  let ιW : C(W, M × M) := ContinuousMap.subtypeVal W
  let ιL : C(L, W) := ContinuousMap.subtypeVal L
  let p₁ : C(W, M) := ContinuousMap.fst.comp ιW
  let p₂ : C(W, M) := ContinuousMap.snd.comp ιW
  have hL_closed : IsClosed L :=
    isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  have hL_ne : L.Nonempty := ⟨⟨(p₀, p₀), Or.inl rfl⟩, rfl⟩
  have _ : CompactSpace W := isCompact_iff_compactSpace.1 (isClosed_mooreWedgeSet d).isCompact
  have hp₂_quot : IsQuotientMap p₂ :=
    p₂.continuous.isClosedMap.isQuotientMap p₂.continuous fun y ↦ ⟨⟨(p₀, y), Or.inl rfl⟩, rfl⟩
  have hp₂_fib : ∀ w₁ w₂ : W, p₂ w₁ = p₂ w₂ ↔ w₁ = w₂ ∨ (w₁ ∈ L ∧ w₂ ∈ L) := by
    rintro ⟨⟨x₁, y₁⟩, hw₁⟩ ⟨⟨x₂, y₂⟩, hw₂⟩
    constructor
    · intro h; change y₁ = y₂ at h; subst h
      by_cases hy : y₁ = p₀
      · exact Or.inr ⟨hy, hy⟩
      · left; apply Subtype.ext; exact Prod.ext ((hw₁.resolve_right hy).trans
          (hw₂.resolve_right hy).symm) rfl
    · rintro (hEq | ⟨h1, h2⟩)
      · exact congrArg p₂ hEq
      · exact h1.trans h2.symm
  obtain ⟨eL, heL⟩ := collapse_mappingCone_homotopyEquiv hL_closed hL_ne
    (hasHomotopyExtensionProperty_mooreWedgeLeft d) p₂ hp₂_quot hp₂_fib p₀ fun _ hw ↦ hw
  let hL_homeo : L ≃ₜ M :=
    { toFun := fun u ↦ u.1.1.1
      invFun := fun x ↦ ⟨⟨(x, p₀), Or.inr rfl⟩, rfl⟩
      left_inv := fun ⟨⟨⟨x, y⟩, _⟩, hy⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl hy.symm))
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hιW_mono : Mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
      (TopCat.ofHom ιW)) := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    suffices h0 : ∀ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj (TopCat.of W),
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map (TopCat.ofHom ιW)).hom z = 0 →
        z = 0 by
      exact sub_eq_zero.1 (h0 (a - b) (by rw [map_sub, hab, sub_self]))
    intro z hz
    have hp1z : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
        (TopCat.ofHom p₁)).hom z = 0 := by
      have hfac : TopCat.ofHom p₁ = TopCat.ofHom ιW ≫ TopCat.ofHom ContinuousMap.fst := rfl
      rw [hfac, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero]
    have hp2z : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
        (TopCat.ofHom p₂)).hom z = 0 := by
      have hfac : TopCat.ofHom p₂ = TopCat.ofHom ιW ≫ TopCat.ofHom ContinuousMap.snd := rfl
      rw [hfac, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero]
    have hcone_fac : TopCat.ofHom p₂ =
        TopCat.ofHom (TauCeti.MappingCone.mkBase ιL) ≫ TopCat.ofHom eL.toFun :=
      TopCat.ext fun w ↦ (heL w).symm
    have hmkBase_z : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
        (TopCat.ofHom (TauCeti.MappingCone.mkBase ιL))).hom z = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (eL.singularHomologyIso R 1).hom).1
      rw [map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, ← Functor.map_comp, ← hcone_fac, hp2z]
    have hιLz : (TauCeti.mappingConeHomologyι ιL R 1).hom z = 0 := by
      have : IsIso ((TauCeti.reducedSingularHomologyι R 1).app
          (TopCat.of (TauCeti.MappingCone ιL))) := by
        rw [TauCeti.reducedSingularHomologyι_succ_app]; infer_instance
      apply (ConcreteCategory.bijective_of_isIso
        ((TauCeti.reducedSingularHomologyι R 1).app (TopCat.of (TauCeti.MappingCone ιL)))).1
      rw [map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        mappingConeHomologyι_succ_comp_ι, hmkBase_z]
    have hExL := TauCeti.mappingCone_exact_target ιL R 1
    rw [ShortComplex.moduleCat_exact_iff] at hExL
    obtain ⟨u, hu⟩ := hExL z hιLz
    have hcomp_homeo : TopCat.ofHom ιL ≫ TopCat.ofHom p₁ =
        (TopCat.isoOfHomeo (X := TopCat.of L) (Y := TopCat.of M) hL_homeo).hom := by
      rw [TopCat.isoOfHomeo_hom]; apply TopCat.ext; intro u; simp [ιL, p₁, ιW, hL_homeo]
    have hu0 : u = 0 := by
      apply (ConcreteCategory.bijective_of_isIso
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).mapIso
          (TopCat.isoOfHomeo (X := TopCat.of L) (Y := TopCat.of M) hL_homeo)).hom).1
      rw [map_zero, Functor.mapIso_hom, ← hcomp_homeo, Functor.map_comp,
        ConcreteCategory.comp_apply]
      change (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map (TopCat.ofHom p₁)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map (TopCat.ofHom ιL)).hom u) = 0
      rw [hu, hp1z]
    rw [← hu, hu0, map_zero]
  have hδ0 : TauCeti.mappingConeδ ιW R 1 = 0 :=
    (TauCeti.mappingCone_exact_source ιW R 1).mono_g_iff.1 hιW_mono
  have hιW2_epi : Epi (TauCeti.mappingConeHomologyι ιW R 2) :=
    (TauCeti.mappingCone_exact_cone ιW R 1).epi_f hδ0
  have hmkBase2_epi : Epi (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map
      (TopCat.ofHom (TauCeti.MappingCone.mkBase ιW))) := by
    rw [← mappingConeHomologyι_succ_comp_ι]
    have : IsIso ((TauCeti.reducedSingularHomologyι R 2).app
        (TopCat.of (TauCeti.MappingCone ιW))) := by
      rw [TauCeti.reducedSingularHomologyι_succ_app]; infer_instance
    exact epi_comp _ _
  have hW_ne : W.Nonempty := ⟨(p₀, p₀), Or.inl rfl⟩
  let q := TauCeti.SmashProduct.mk p₀ p₀
  obtain ⟨eW, heW⟩ := collapse_mappingCone_homotopyEquiv (isClosed_mooreWedgeSet d) hW_ne
    (hasHomotopyExtensionProperty_mooreWedgeSet d) q (TauCeti.SmashProduct.isQuotientMap_mk p₀ p₀)
    (fun _ _ ↦ TauCeti.SmashProduct.mk_eq_mk_iff) (mooreSmashBase d)
    (fun _ hp ↦ TauCeti.SmashProduct.mk_eq_basepoint_iff.2 hp)
  have hq_fac : TopCat.ofHom q =
      TopCat.ofHom (TauCeti.MappingCone.mkBase ιW) ≫ TopCat.ofHom eW.toFun :=
    TopCat.ext fun p ↦ (heW p).symm
  rw [hq_fac, Functor.map_comp]
  have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map
      (TopCat.ofHom eW.toFun)) := by
    rw [← ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]; infer_instance
  exact epi_comp _ _

private def mooreSmashSwap (d : ℕ) : C(mooreSmash d, mooreSmash d) :=
  TauCeti.SmashProduct.lift
    ((TauCeti.SmashProduct.mk (moorePoleBase d) (moorePoleBase d)).comp ContinuousMap.prodSwap)
    (mooreSmashBase d) (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma mooreSmashSwap_mk (d : ℕ) (x y : moorePoleModel d) :
    mooreSmashSwap d (TauCeti.SmashProduct.mk (moorePoleBase d) (moorePoleBase d) (x, y)) =
      TauCeti.SmashProduct.mk (moorePoleBase d) (moorePoleBase d) (y, x) := by
  rw [mooreSmashSwap, TauCeti.SmashProduct.lift_mk]; rfl

private lemma mooreSmashSwap_basepoint (d : ℕ) :
    mooreSmashSwap d (mooreSmashBase d) = mooreSmashBase d :=
  TauCeti.SmashProduct.lift_basepoint _ _ _ _

private lemma mooreSmash_homotopyGroup2_pow_eq_one {d : ℕ} (hd : d ≠ 0)
    (a : HomotopyGroup (Fin 2) (mooreSmash d) (mooreSmashBase d)) : a ^ d = 1 := by
  let eH := HomotopyGroup.hurewiczAddEquiv (n := 0) (simplyConnected_mooreSmash d)
  let q := TauCeti.SmashProduct.mk (moorePoleBase d) (moorePoleBase d)
  have hq_surj : Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom q)).hom :=
    (ModuleCat.epi_iff_surjective _).1 (epi_singularHomology2_smashMk d)
  obtain ⟨z, hz⟩ := hq_surj (eH (Additive.ofMul a))
  apply Additive.ofMul.injective
  apply eH.injective
  rw [ofMul_pow, map_nsmul, ofMul_one, map_zero, ← hz, ← map_nsmul,
    mooreProd_hom2_nsmul_eq_zero hd z, map_zero]

private lemma mooreSmash_homotopyGroup2_swap_eq_inv {d : ℕ} (hd : d ≠ 0)
    (a : HomotopyGroup (Fin 2) (mooreSmash d) (mooreSmashBase d)) :
    HomotopyGroup.map (mooreSmashSwap d) (mooreSmashSwap_basepoint d) a = a⁻¹ := by
  let eH := HomotopyGroup.hurewiczAddEquiv (n := 0) (simplyConnected_mooreSmash d)
  let q := TauCeti.SmashProduct.mk (moorePoleBase d) (moorePoleBase d)
  have hq_surj : Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom q)).hom :=
    (ModuleCat.epi_iff_surjective _).1 (epi_singularHomology2_smashMk d)
  obtain ⟨z, hz⟩ := hq_surj (eH (Additive.ofMul a))
  have hcomm : TopCat.ofHom q ≫ TopCat.ofHom (mooreSmashSwap d) =
      TopCat.ofHom ContinuousMap.prodSwap ≫ TopCat.ofHom q :=
    TopCat.ext fun ⟨x, y⟩ ↦ mooreSmashSwap_mk d x y
  apply Additive.ofMul.injective
  apply eH.injective
  have hL : eH (Additive.ofMul
      (HomotopyGroup.map (mooreSmashSwap d) (mooreSmashSwap_basepoint d) a)) =
      HomotopyGroup.hurewiczIntHom (mooreSmash d) (mooreSmashBase d) 1
        (Additive.ofMul (HomotopyGroup.map (mooreSmashSwap d) (mooreSmashSwap_basepoint d) a)) :=
    HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom (n := 0)
      (simplyConnected_mooreSmash d) _
  have hR : eH (Additive.ofMul a) =
      HomotopyGroup.hurewiczIntHom (mooreSmash d) (mooreSmashBase d) 1 (Additive.ofMul a) :=
    HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom (n := 0)
      (simplyConnected_mooreSmash d) _
  rw [hL, HomotopyGroup.hurewiczIntHom_map, ← hR, ← hz, ← LinearMap.comp_apply,
    ← ModuleCat.hom_comp, ← Functor.map_comp, hcomm, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, mooreProd_hom2_swap_eq_neg hd z, map_neg, hz, ofMul_inv, map_neg]

/-! ### 2. Suspension-Sphere Identification and Odd-Degree Reduced Diagonal Nullhomotopy -/

private def pointedHomotopyEquivOfHomeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ : A} {b₀ : B} (e : A ≃ₜ B) (he : e a₀ = b₀) :
    TauCeti.PointedHomotopyEquiv A a₀ B b₀ where
  toFun := ⟨e, e.continuous⟩
  invFun := ⟨e.symm, e.symm.continuous⟩
  map_basepoint_toFun := he
  map_basepoint_invFun := e.symm_apply_eq.2 he.symm
  left_inv := by
    have h : (⟨e.symm, e.symm.continuous⟩ : C(B, A)).comp ⟨e, e.continuous⟩ =
        ContinuousMap.id A := ContinuousMap.ext fun a ↦ e.symm_apply_apply a
    rw [h]; exact ContinuousMap.HomotopicRel.refl _
  right_inv := by
    have h : (⟨e, e.continuous⟩ : C(A, B)).comp ⟨e.symm, e.symm.continuous⟩ =
        ContinuousMap.id B := ContinuousMap.ext fun b ↦ e.apply_symm_apply b
    rw [h]; exact ContinuousMap.HomotopicRel.refl _

/-- Canonical group isomorphism `[Σ S^{k+1}, Y]_* ≃* π_{k+2}(Y, y₀)` induced by `sphereSuspHomeo k`
and `HomotopyGroup.sphereEquiv (k + 2)` (`\label{def:sct-msc-susp-pi}`). -/
def sphereSuspMulEquivPi (k : ℕ) (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    TauCeti.PointedHomotopySet
        (TauCeti.ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
          (TauCeti.sphereNorthPole (k + 1)))
        (TauCeti.ReducedSuspension.basepoint (TauCeti.sphereNorthPole (k + 1))) Y y₀ ≃*
      HomotopyGroup (Fin (k + 2)) Y y₀ := by
  let eS := sphereSuspHomeo k
  let hbp : eS (TauCeti.ReducedSuspension.basepoint (TauCeti.sphereNorthPole (k + 1))) =
      TauCeti.sphereNorthPole (k + 2) := sphereSuspHomeo_basepoint k
  let ePts := (pointedHomotopyEquivOfHomeomorph eS hbp).pointedHomotopySetCongrLeft Y y₀
  let eEq := ePts.symm.trans (HomotopyGroup.sphereEquiv (k + 2) Y y₀).symm
  refine MulEquiv.mk eEq fun a b ↦ ?_
  induction a with | hmk α =>
  induction b with | hmk β =>
  let toLoop (u : TauCeti.BasedMap (TauCeti.ReducedSuspension
      (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) (TauCeti.sphereNorthPole (k + 1))) Y
      (TauCeti.ReducedSuspension.basepoint (TauCeti.sphereNorthPole (k + 1))) y₀) :
      Ω^ (Fin (k + 2)) Y y₀ :=
    (GenLoop.sphereEquiv (k + 2) Y y₀).symm
      ⟨u.1.comp ⟨eS.symm, eS.symm.continuous⟩, by
        change u.1 (eS.symm (TauCeti.sphereNorthPole (k + 2))) = y₀
        rw [eS.symm_apply_eq.2 hbp.symm, u.2]⟩
  have htoLoop_eval (u : TauCeti.BasedMap _ Y _ y₀) (w : I^(Fin (k + 2))) :
      toLoop u w = u.1 (TauCeti.ReducedSuspension.mk (TauCeti.sphereNorthPole (k + 1))
        (w (Fin.last (k + 1)), TauCeti.cubeToSphere (k + 1) (Fin.init w))) := by
    have hsp := congrArg (fun f : TauCeti.BasedMap _ Y _ y₀ ↦ f.1 (TauCeti.cubeToSphere (k + 2) w))
      ((GenLoop.sphereEquiv (k + 2) Y y₀).apply_symm_apply
        ⟨u.1.comp ⟨eS.symm, eS.symm.continuous⟩, by
          change u.1 (eS.symm (TauCeti.sphereNorthPole (k + 2))) = y₀
          rw [eS.symm_apply_eq.2 hbp.symm, u.2]⟩)
    rw [GenLoop.coe_sphereEquiv_apply, GenLoop.toSphere_cubeToSphere] at hsp
    refine hsp.trans ?_
    change u.1 (eS.symm (TauCeti.cubeToSphere (k + 2) w)) = _
    conv_lhs => rw [← Fin.snoc_init_self w, ← sphereSuspHomeo_mk_cubeToSphere k]
    exact congrArg u.1 ((sphereSuspHomeo k).symm_apply_apply _)
  have heq_apply (u : TauCeti.BasedMap _ Y _ y₀) :
      eEq (TauCeti.PointedHomotopySet.mk u) = ⟦toLoop u⟧ := by
    apply (HomotopyGroup.sphereEquiv (k + 2) Y y₀).injective
    have h1 := Equiv.apply_symm_apply (HomotopyGroup.sphereEquiv (k + 2) Y y₀)
      (ePts.symm (TauCeti.PointedHomotopySet.mk u))
    refine h1.trans ?_
    rw [TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_symm_apply,
      TauCeti.PointedHomotopySet.mapLeft_mk, HomotopyGroup.sphereEquiv_mk,
      ← TauCeti.PointedHomotopySet.mk_def, Equiv.apply_symm_apply]
    rfl
  have hloop_eq : toLoop (TauCeti.ReducedSuspension.wedgeMul α β) =
      GenLoop.transAt (Fin.last (k + 1)) (toLoop α) (toLoop β) := by
    refine GenLoop.ext _ _ fun w ↦ ?_
    rw [htoLoop_eval, TauCeti.ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply]
    by_cases hw : (w (Fin.last (k + 1)) : ℝ) ≤ 1 / 2
    · rw [TauCeti.ReducedSuspension.comul_mk_of_le hw, TauCeti.WedgeSum.lift_incl,
        GenLoop.transAt_apply_of_le (Fin.last (k + 1)) _ _ hw
          (unitInterval.coe_firstHalf_of_le_half hw), htoLoop_eval]
      congr 2
      exact Prod.ext
        (Subtype.ext (by
          rw [Function.update_self, unitInterval.coe_firstHalf_of_le_half hw, Set.coe_projIcc,
            min_eq_right (by linarith), max_eq_right (by linarith [(w (Fin.last (k + 1))).2.1])]))
        (congrArg (TauCeti.cubeToSphere (k + 1))
          (funext fun i ↦ by simp [Fin.init, Fin.castSucc_ne_last]))
    · have hw' : 1 / 2 < (w (Fin.last (k + 1)) : ℝ) := not_le.1 hw
      rw [TauCeti.ReducedSuspension.comul_mk_of_not_le hw, TauCeti.WedgeSum.lift_incl,
        GenLoop.transAt_apply_of_lt (Fin.last (k + 1)) _ _ hw'
          (unitInterval.coe_secondHalf_of_ge_half hw'.le), htoLoop_eval]
      congr 2
      exact Prod.ext
        (Subtype.ext (by
          rw [Function.update_self, unitInterval.coe_secondHalf_of_ge_half hw'.le, Set.coe_projIcc,
            min_eq_right (by linarith [(w (Fin.last (k + 1))).2.2]), max_eq_right (by linarith)]))
        (congrArg (TauCeti.cubeToSphere (k + 1))
          (funext fun i ↦ by simp [Fin.init, Fin.castSucc_ne_last]))
  change eEq (TauCeti.PointedHomotopySet.mk α * TauCeti.PointedHomotopySet.mk β) =
    eEq (TauCeti.PointedHomotopySet.mk α) * eEq (TauCeti.PointedHomotopySet.mk β)
  rw [TauCeti.PointedHomotopySet.mk_mul_mk_reducedSuspension, heq_apply, heq_apply, heq_apply,
    hloop_eq, ← HomotopyGroup.mul_spec]
  exact @mul_comm (HomotopyGroup (Fin (k + 2)) Y y₀) _ ⟦toLoop β⟧ ⟦toLoop α⟧

private lemma sphereSuspMulEquivPi_apply_mk {k : ℕ} {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    (α : TauCeti.BasedMap (TauCeti.ReducedSuspension
      (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) (TauCeti.sphereNorthPole (k + 1))) Y
      (TauCeti.ReducedSuspension.basepoint (TauCeti.sphereNorthPole (k + 1))) y₀) :
    HomotopyGroup.sphereEquiv (k + 2) Y y₀
        (sphereSuspMulEquivPi k Y y₀ (TauCeti.PointedHomotopySet.mk α)) =
      TauCeti.PointedHomotopySet.mk
        ⟨α.1.comp ⟨(sphereSuspHomeo k).symm, (sphereSuspHomeo k).symm.continuous⟩, by
          change α.1 ((sphereSuspHomeo k).symm (TauCeti.sphereNorthPole (k + 2))) = y₀
          rw [(sphereSuspHomeo k).symm_apply_eq.2 (sphereSuspHomeo_basepoint k).symm, α.2]⟩ := by
  have h1 := Equiv.apply_symm_apply (HomotopyGroup.sphereEquiv (k + 2) Y y₀)
    (((pointedHomotopyEquivOfHomeomorph (sphereSuspHomeo k)
      (sphereSuspHomeo_basepoint k)).pointedHomotopySetCongrLeft Y y₀).symm
      (TauCeti.PointedHomotopySet.mk α))
  refine h1.trans ?_
  rw [TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_symm_apply,
    TauCeti.PointedHomotopySet.mapLeft_mk]
  rfl

/-- Explicit sphere-equivalence characterization of `sphereSuspMulEquivPi`
(`\label{def:sct-msc-susp-pi}`). -/
theorem sphereEquiv_sphereSuspMulEquivPi (k : ℕ) {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    (a : TauCeti.PointedHomotopySet
      (TauCeti.ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
        (TauCeti.sphereNorthPole (k + 1)))
      (TauCeti.ReducedSuspension.basepoint (TauCeti.sphereNorthPole (k + 1))) Y y₀) :
    HomotopyGroup.sphereEquiv (k + 2) Y y₀ (sphereSuspMulEquivPi k Y y₀ a) =
      TauCeti.PointedHomotopySet.mapLeft
        ⟨(sphereSuspHomeo k).symm, (sphereSuspHomeo k).symm.continuous⟩
        ((sphereSuspHomeo k).symm_apply_eq.2 (sphereSuspHomeo_basepoint k).symm) a := by
  induction a with | hmk α =>
  rw [sphereSuspMulEquivPi_apply_mk, TauCeti.PointedHomotopySet.mapLeft_mk]

/-- Naturality of `sphereSuspMulEquivPi` under covariant postcomposition
(`\label{def:sct-msc-susp-pi}`). -/
theorem sphereSuspMulEquivPi_mapRight {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {y₀ : Y} {z₀ : Z} (k : ℕ) (g : C(Y, Z)) (hg : g y₀ = z₀)
    (a : TauCeti.PointedHomotopySet
      (TauCeti.ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
        (TauCeti.sphereNorthPole (k + 1)))
      (TauCeti.ReducedSuspension.basepoint (TauCeti.sphereNorthPole (k + 1))) Y y₀) :
    sphereSuspMulEquivPi k Z z₀ (TauCeti.PointedHomotopySet.mapRight g hg a) =
      HomotopyGroup.map g hg (sphereSuspMulEquivPi k Y y₀ a) := by
  induction a with | hmk α =>
  apply (HomotopyGroup.sphereEquiv (k + 2) Z z₀).injective
  let eS := sphereSuspHomeo k
  let hbp : eS (TauCeti.ReducedSuspension.basepoint (TauCeti.sphereNorthPole (k + 1))) =
      TauCeti.sphereNorthPole (k + 2) := sphereSuspHomeo_basepoint k
  let p : Ω^ (Fin (k + 2)) Y y₀ := (GenLoop.sphereEquiv (k + 2) Y y₀).symm
    ⟨α.1.comp ⟨eS.symm, eS.symm.continuous⟩, by
      change α.1 (eS.symm (TauCeti.sphereNorthPole (k + 2))) = y₀
      rw [eS.symm_apply_eq.2 hbp.symm, α.2]⟩
  have hp : sphereSuspMulEquivPi k Y y₀ (TauCeti.PointedHomotopySet.mk α) = ⟦p⟧ := by
    apply (HomotopyGroup.sphereEquiv (k + 2) Y y₀).injective
    rw [sphereSuspMulEquivPi_apply_mk, HomotopyGroup.sphereEquiv_mk,
      ← TauCeti.PointedHomotopySet.mk_def, Equiv.apply_symm_apply]
  rw [hp, HomotopyGroup.map_mk, HomotopyGroup.sphereEquiv_mk,
    ← TauCeti.PointedHomotopySet.mk_def, TauCeti.PointedHomotopySet.mapRight_mk,
    sphereSuspMulEquivPi_apply_mk]
  congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro s
  obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 2) s
  have hsp := congrArg (fun f : TauCeti.BasedMap _ Y _ y₀ ↦ f.1 (TauCeti.cubeToSphere (k + 2) z))
    ((GenLoop.sphereEquiv (k + 2) Y y₀).apply_symm_apply
      ⟨α.1.comp ⟨eS.symm, eS.symm.continuous⟩, by
        change α.1 (eS.symm (TauCeti.sphereNorthPole (k + 2))) = y₀
        rw [eS.symm_apply_eq.2 hbp.symm, α.2]⟩)
  rw [GenLoop.coe_sphereEquiv_apply, GenLoop.toSphere_cubeToSphere] at hsp
  simp only [ContinuousMap.comp_apply, TauCeti.BasedMap.map_apply, ContinuousMap.coe_mk]
  rw [GenLoop.coe_sphereEquiv_apply, GenLoop.toSphere_cubeToSphere, GenLoop.map_apply]
  exact congrArg g hsp.symm

private def reducedDiagonal (d : ℕ) : C(moorePoleModel d, mooreSmash d) :=
  (TauCeti.SmashProduct.mk (moorePoleBase d) (moorePoleBase d)).comp
    ⟨fun x ↦ (x, x), continuous_id.prodMk continuous_id⟩

private lemma reducedDiagonal_basepoint (d : ℕ) :
    reducedDiagonal d (moorePoleBase d) = mooreSmashBase d :=
  TauCeti.SmashProduct.mk_basepoint_left _ _ _

private lemma reducedDiagonal_moorePoleModel_eq_const {d : ℕ} (hd : Odd d) :
    TauCeti.PointedHomotopySet.mk ⟨reducedDiagonal d, reducedDiagonal_basepoint d⟩ =
      TauCeti.PointedHomotopySet.const (moorePoleModel d) (moorePoleBase d)
        (mooreSmash d) (mooreSmashBase d) := by
  have hd0 : d ≠ 0 := by rcases hd with ⟨k, rfl⟩; omega
  let f := sphereDegreeMap 0 d
  let hf := sphereDegreeMap_northPole 0 d
  let e : TauCeti.PointedHomotopyEquiv (moorePoleModel d) (moorePoleBase d)
      (TauCeti.ReducedMappingCone f hf) (TauCeti.ReducedMappingCone.basepoint f hf) :=
    (pointedHomotopyEquivOfHomeomorph (mooreSpace2HomeoPoleModel d)
      (mooreSpace2HomeoPoleModel_basepoint d)).symm.trans (mooreEquivReducedMappingCone 2 d)
  let Δ : TauCeti.PointedHomotopySet (moorePoleModel d) (moorePoleBase d)
      (mooreSmash d) (mooreSmashBase d) :=
    TauCeti.PointedHomotopySet.mk ⟨reducedDiagonal d, reducedDiagonal_basepoint d⟩
  let g := (e.pointedHomotopySetCongrLeft (mooreSmash d) (mooreSmashBase d)).symm Δ
  have hswap_Δ : TauCeti.PointedHomotopySet.mapRight (mooreSmashSwap d)
      (mooreSmashSwap_basepoint d) Δ = Δ := by
    rw [TauCeti.PointedHomotopySet.mapRight_mk]
    congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro x
    rw [TauCeti.BasedMap.map_apply]
    exact mooreSmashSwap_mk d x x
  have hswap_g : TauCeti.PointedHomotopySet.mapRight (mooreSmashSwap d)
      (mooreSmashSwap_basepoint d) g = g := by
    dsimp only [g]
    rw [TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_symm_apply,
      ← TauCeti.PointedHomotopySet.mapLeft_mapRight, hswap_Δ]
  have _ : Subsingleton (HomotopyGroup (Fin 1) (mooreSmash d) (mooreSmashBase d)) :=
    simplyConnected_mooreSmash d 1 (by omega)
  have hpi1 : Subsingleton (TauCeti.PointedHomotopySet
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (TauCeti.sphereNorthPole 1)
      (mooreSmash d) (mooreSmashBase d)) :=
    (HomotopyGroup.sphereEquiv 1 (mooreSmash d) (mooreSmashBase d)).surjective.subsingleton
  have hmkBase : TauCeti.PointedHomotopySet.mapLeft (TauCeti.ReducedMappingCone.mkBase f hf)
      (TauCeti.ReducedMappingCone.mkBase_basepoint f hf) g =
      TauCeti.PointedHomotopySet.const _ _ _ _ :=
    @Subsingleton.elim _ hpi1 _ _
  obtain ⟨α, hα⟩ :=
    (TauCeti.PointedHomotopySet.mapLeft_mkBase_eq_const_iff_mem_range_pinch f hf g).1 hmkBase
  have hα_pow : α ^ d = 1 := by
    apply (sphereSuspMulEquivPi 0 (mooreSmash d) (mooreSmashBase d)).injective
    rw [map_pow, map_one]
    exact mooreSmash_homotopyGroup2_pow_eq_one hd0 _
  have hα_swap : TauCeti.PointedHomotopySet.mapRight (mooreSmashSwap d)
      (mooreSmashSwap_basepoint d) α = α⁻¹ := by
    apply (sphereSuspMulEquivPi 0 (mooreSmash d) (mooreSmashBase d)).injective
    rw [sphereSuspMulEquivPi_mapRight, map_inv]
    exact mooreSmash_homotopyGroup2_swap_eq_inv hd0 _
  let c0 := TauCeti.PointedHomotopySet.const (TauCeti.ReducedMappingCone f hf)
    (TauCeti.ReducedMappingCone.basepoint f hf) (mooreSmash d) (mooreSmashBase d)
  have hg_eq : TauCeti.PointedHomotopySet.coneCoactionAct f hf α c0 =
      TauCeti.PointedHomotopySet.coneCoactionAct f hf α⁻¹ c0 := by
    rw [TauCeti.PointedHomotopySet.coneCoactionAct_const,
      TauCeti.PointedHomotopySet.coneCoactionAct_const, hα, ← hswap_g, ← hα,
      ← TauCeti.PointedHomotopySet.mapLeft_mapRight, hα_swap]
  have hsq : TauCeti.PointedHomotopySet.coneCoactionAct f hf (α ^ 2) c0 = c0 := by
    have hact := congrArg (TauCeti.PointedHomotopySet.coneCoactionAct f hf α) hg_eq
    rw [← TauCeti.PointedHomotopySet.coneCoactionAct_mul,
      ← TauCeti.PointedHomotopySet.coneCoactionAct_mul, mul_inv_cancel,
      TauCeti.PointedHomotopySet.coneCoactionAct_one, ← pow_two] at hact
    exact hact
  have heven : ∀ k : ℕ, TauCeti.PointedHomotopySet.coneCoactionAct f hf (α ^ (2 * k)) c0 = c0 := by
    intro k; induction k with
    | zero => simp [TauCeti.PointedHomotopySet.coneCoactionAct_one]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add,
        TauCeti.PointedHomotopySet.coneCoactionAct_mul, ih, hsq]
  rcases hd with ⟨k, hk⟩
  have hinv_eq : α⁻¹ = α ^ (2 * k) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', ← hk]; exact hα_pow
  have hg_const : g = c0 := by
    rw [← hα, ← TauCeti.PointedHomotopySet.coneCoactionAct_const, hg_eq, hinv_eq, heven k]
  have hΔ_eq : Δ = e.pointedHomotopySetCongrLeft (mooreSmash d) (mooreSmashBase d) g :=
    ((e.pointedHomotopySetCongrLeft (mooreSmash d) (mooreSmashBase d)).apply_symm_apply Δ).symm
  change Δ = _
  rw [hΔ_eq, hg_const, TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply,
    TauCeti.PointedHomotopySet.mapLeft_const]

/-! ### 3. Loop Commutator Factorization and Abelianity of `[Σ P^2(d), X]_*` -/

private def cancelRightLoop {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {x₀ : X}
    (γ : C(A, Ω X x₀)) : C(I × A, Ω X x₀) :=
  ⟨fun p ↦ (Path.Homotopy.reflTransSymm (γ p.2)).eval (σ p.1),
    Path.continuous_uncurry_iff.1 <|
      (Path.continuous_uncurry_iff.2 γ.continuous).comp
        ((continuous_snd.comp continuous_fst).prodMk <| Continuous.subtype_mk
          (Path.Homotopy.continuous_reflTransSymmAux.comp
            ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
              continuous_snd)) _)⟩

private def wedgePieceHomotopyLeft {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {x₀ : X}
    (γ : C(M, Ω X x₀)) : C(I × M, Ω X x₀) := by
  classical
  exact ⟨fun p ↦
      if (p.1 : ℝ) ≤ 1 / 2 then
        (Path.delayReflLeft (unitInterval.firstHalf p.1) (γ p.2)).trans
          (Path.delayReflLeft (unitInterval.firstHalf p.1) (γ p.2).symm)
      else cancelRightLoop γ (unitInterval.secondHalf p.1, p.2),
    Continuous.if_le
      ((Path.continuous_delayReflLeft.comp
          ((unitInterval.continuous_firstHalf.comp continuous_fst).prodMk
            (γ.continuous.comp continuous_snd))).path_trans
        (Path.continuous_delayReflLeft.comp
          ((unitInterval.continuous_firstHalf.comp continuous_fst).prodMk
            (Path.continuous_symm.comp (γ.continuous.comp continuous_snd)))))
      ((cancelRightLoop γ).continuous.comp
        ((unitInterval.continuous_secondHalf.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp ↦ by
        rw [unitInterval.firstHalf_of_ge_half hp.symm.le, unitInterval.secondHalf_of_le_half hp.le,
          Path.delayReflLeft_one, Path.delayReflLeft_one]
        change (γ p.2).trans (γ p.2).symm = (Path.Homotopy.reflTransSymm (γ p.2)).eval (σ 0)
        rw [unitInterval.symm_zero, (Path.Homotopy.reflTransSymm (γ p.2)).eval_one]⟩

private def wedgePieceHomotopyRight {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {x₀ : X} (α : C(M, Ω X x₀)) : C(I × M, Ω X x₀) := by
  classical
  exact ⟨fun p ↦
      if (p.1 : ℝ) ≤ 1 / 2 then
        (Path.delayReflRight (unitInterval.firstHalf p.1) (α p.2)).trans
          (Path.delayReflRight (unitInterval.firstHalf p.1) (α p.2).symm)
      else cancelRightLoop α (unitInterval.secondHalf p.1, p.2),
    Continuous.if_le
      ((Path.continuous_delayReflRight.comp
          ((unitInterval.continuous_firstHalf.comp continuous_fst).prodMk
            (α.continuous.comp continuous_snd))).path_trans
        (Path.continuous_delayReflRight.comp
          ((unitInterval.continuous_firstHalf.comp continuous_fst).prodMk
            (Path.continuous_symm.comp (α.continuous.comp continuous_snd)))))
      ((cancelRightLoop α).continuous.comp
        ((unitInterval.continuous_secondHalf.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp ↦ by
        rw [unitInterval.firstHalf_of_ge_half hp.symm.le, unitInterval.secondHalf_of_le_half hp.le,
          Path.delayReflRight_one, Path.delayReflRight_one]
        change (α p.2).trans (α p.2).symm = (Path.Homotopy.reflTransSymm (α p.2)).eval (σ 0)
        rw [unitInterval.symm_zero, (Path.Homotopy.reflTransSymm (α p.2)).eval_one]⟩

private lemma wedgePieceHomotopyLeft_zero {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {x₀ : X} (γ : C(M, Ω X x₀)) (y : M) :
    wedgePieceHomotopyLeft γ (0, y) =
      ((Path.refl x₀).trans (γ y)).trans ((Path.refl x₀).symm.trans (γ y).symm) := by
  classical
  change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_left_iff.2 fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
    unitInterval.firstHalf_zero, Path.delayReflLeft_zero, Path.delayReflLeft_zero, Path.refl_symm]

private lemma wedgePieceHomotopyRight_zero {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {x₀ : X} (α : C(M, Ω X x₀)) (x : M) :
    wedgePieceHomotopyRight α (0, x) =
      ((α x).trans (Path.refl x₀)).trans ((α x).symm.trans (Path.refl x₀).symm) := by
  classical
  change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_left_iff.2 fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
    unitInterval.firstHalf_zero, Path.delayReflRight_zero, Path.delayReflRight_zero, Path.refl_symm]

private lemma wedgePieceHomotopyLeft_one {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {x₀ : X} (γ : C(M, Ω X x₀)) (y : M) :
    wedgePieceHomotopyLeft γ (1, y) = Path.refl x₀ := by
  classical
  change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right_iff.2 fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
    unitInterval.secondHalf_one]
  change (Path.Homotopy.reflTransSymm (γ y)).eval (σ 1) = Path.refl x₀
  rw [unitInterval.symm_one]; exact (Path.Homotopy.reflTransSymm (γ y)).eval_zero

private lemma wedgePieceHomotopyRight_one {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {x₀ : X} (α : C(M, Ω X x₀)) (x : M) :
    wedgePieceHomotopyRight α (1, x) = Path.refl x₀ := by
  classical
  change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right_iff.2 fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
    unitInterval.secondHalf_one]
  change (Path.Homotopy.reflTransSymm (α x)).eval (σ 1) = Path.refl x₀
  rw [unitInterval.symm_one]; exact (Path.Homotopy.reflTransSymm (α x)).eval_zero

private lemma wedgePieceHomotopyLeft_refl {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {x₀ : X} (γ : C(M, Ω X x₀)) {m : M} (hm : γ m = Path.refl x₀) (s : I) :
    wedgePieceHomotopyLeft γ (s, m) = Path.refl x₀ := by
  classical
  change (if (s : ℝ) ≤ 1 / 2 then _ else _) = _
  split_ifs
  · have hdl : Path.delayReflLeft (unitInterval.firstHalf s) (Path.refl x₀) = Path.refl x₀ := by
      ext t; rfl
    rw [hm, Path.refl_symm, hdl, Path.refl_trans_refl]
  · ext t; change (Path.Homotopy.reflTransSymm (γ m)).eval (σ (unitInterval.secondHalf s)) t = x₀
    rw [hm]; rfl

private lemma wedgePieceHomotopyRight_refl {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {x₀ : X} (α : C(M, Ω X x₀)) {m : M} (hm : α m = Path.refl x₀) (s : I) :
    wedgePieceHomotopyRight α (s, m) = Path.refl x₀ := by
  classical
  change (if (s : ℝ) ≤ 1 / 2 then _ else _) = _
  split_ifs
  · have hdr : Path.delayReflRight (unitInterval.firstHalf s) (Path.refl x₀) = Path.refl x₀ := by
      ext t; rfl
    rw [hm, Path.refl_symm, hdr, Path.refl_trans_refl]
  · ext t; change (Path.Homotopy.reflTransSymm (α m)).eval (σ (unitInterval.secondHalf s)) t = x₀
    rw [hm]; rfl

private lemma mul_comm_loop_moorePoleModel {d : ℕ} (hd : Odd d) {X : Type*} [TopologicalSpace X]
    {x₀ : X} (a b : TauCeti.PointedHomotopySet (moorePoleModel d) (moorePoleBase d)
      (Ω X x₀) (Path.refl x₀)) : a * b = b * a := by
  classical
  induction a with | hmk α =>
  induction b with | hmk β =>
  let M := moorePoleModel d
  let p₀ := moorePoleBase d
  let W := mooreWedgeSet d
  let c : C(M × M, Ω X x₀) :=
    ⟨fun p ↦ ((α.1 p.1).trans (β.1 p.2)).trans ((α.1 p.1).symm.trans (β.1 p.2).symm),
      ((α.1.continuous.comp continuous_fst).path_trans
          (β.1.continuous.comp continuous_snd)).path_trans
        ((Path.continuous_symm.comp (α.1.continuous.comp continuous_fst)).path_trans
          (Path.continuous_symm.comp (β.1.continuous.comp continuous_snd)))⟩
  let HL := wedgePieceHomotopyLeft β.1
  let HR := wedgePieceHomotopyRight α.1
  let HW_fun : I × W → Ω X x₀ := fun p ↦
    if p.2.1.1 = p₀ then HL (p.1, p.2.1.2) else HR (p.1, p.2.1.1)
  have hHW_eq_L (s : I) (w : W) (hw : w.1.1 = p₀) : HW_fun (s, w) = HL (s, w.1.2) :=
    ite_eq_left hw
  have hHW_eq_R (s : I) (w : W) (hw : w.1.2 = p₀) : HW_fun (s, w) = HR (s, w.1.1) := by
    by_cases h1 : w.1.1 = p₀
    · rw [hHW_eq_L s w h1, hw, wedgePieceHomotopyLeft_refl β.1 β.2, h1,
        wedgePieceHomotopyRight_refl α.1 α.2]
    · exact ite_eq_right h1
  let S₁ : Set (I × W) := {p | p.2.1.1 = p₀}
  let S₂ : Set (I × W) := {p | p.2.1.2 = p₀}
  have hS₁ : IsClosed S₁ :=
    isClosed_singleton.preimage (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hS₂ : IsClosed S₂ :=
    isClosed_singleton.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hHW_cont : Continuous HW_fun := by
    rw [← continuousOn_univ]
    have h1 : ContinuousOn HW_fun S₁ :=
      (HL.continuous.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).continuousOn.congr
        fun p hp ↦ hHW_eq_L p.1 p.2 hp
    have h2 : ContinuousOn HW_fun S₂ :=
      (HR.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).continuousOn.congr
        fun p hp ↦ hHW_eq_R p.1 p.2 hp
    exact (h1.union_of_isClosed h2 hS₁ hS₂).mono fun p _ ↦ p.2.2
  let HW : C(I × W, Ω X x₀) := ⟨HW_fun, hHW_cont⟩
  obtain ⟨K, hK0, hKW⟩ :=
    (hasHomotopyExtensionProperty_mooreWedgeSet d).exists_extension_of_isClosed
      (isClosed_mooreWedgeSet d) c HW fun w ↦ by
      rcases w.2 with h1 | h2
      · rw [show HW (0, w) = HL (0, w.1.2) from hHW_eq_L 0 w h1, wedgePieceHomotopyLeft_zero]
        change _ = ((α.1 w.1.1).trans (β.1 w.1.2)).trans ((α.1 w.1.1).symm.trans (β.1 w.1.2).symm)
        rw [h1, α.2]
      · rw [show HW (0, w) = HR (0, w.1.1) from hHW_eq_R 0 w h2, wedgePieceHomotopyRight_zero]
        change _ = ((α.1 w.1.1).trans (β.1 w.1.2)).trans ((α.1 w.1.1).symm.trans (β.1 w.1.2).symm)
        rw [h2, β.2]
  let c₁ : C(M × M, Ω X x₀) :=
    ⟨fun p ↦ K (1, p), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hc₁_L (y : M) : c₁ (p₀, y) = Path.refl x₀ := by
    change K (1, (p₀, y)) = Path.refl x₀
    rw [hKW 1 ⟨(p₀, y), Or.inl rfl⟩, show HW (1, ⟨(p₀, y), Or.inl rfl⟩) = HL (1, y) from
      hHW_eq_L 1 ⟨(p₀, y), Or.inl rfl⟩ rfl, wedgePieceHomotopyLeft_one]
  have hc₁_R (x : M) : c₁ (x, p₀) = Path.refl x₀ := by
    change K (1, (x, p₀)) = Path.refl x₀
    rw [hKW 1 ⟨(x, p₀), Or.inr rfl⟩, show HW (1, ⟨(x, p₀), Or.inr rfl⟩) = HR (1, x) from
      hHW_eq_R 1 ⟨(x, p₀), Or.inr rfl⟩ rfl, wedgePieceHomotopyRight_one]
  let cbar : TauCeti.BasedMap (mooreSmash d) (Ω X x₀) (mooreSmashBase d) (Path.refl x₀) :=
    ⟨TauCeti.SmashProduct.lift c₁ (Path.refl x₀) hc₁_L hc₁_R,
      TauCeti.SmashProduct.lift_basepoint c₁ (Path.refl x₀) hc₁_L hc₁_R⟩
  let commMap : TauCeti.BasedMap M (Ω X x₀) p₀ (Path.refl x₀) :=
    TauCeti.BasedMap.loopTrans (TauCeti.BasedMap.loopTrans α β)
      (TauCeti.BasedMap.loopTrans (TauCeti.BasedMap.loopSymm α) (TauCeti.BasedMap.loopSymm β))
  have hcomm_eq_pull : TauCeti.PointedHomotopySet.mk commMap =
      TauCeti.PointedHomotopySet.mapLeft (reducedDiagonal d) (reducedDiagonal_basepoint d)
        (TauCeti.PointedHomotopySet.mk cbar) := by
    rw [TauCeti.PointedHomotopySet.mapLeft_mk, TauCeti.PointedHomotopySet.mk_eq_mk_iff]
    exact ⟨{
      toFun := fun p ↦ K (p.1, (p.2, p.2))
      continuous_toFun := K.continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
      map_zero_left := fun x ↦ (hK0 (x, x)).trans (by simp [c, commMap])
      map_one_left := fun x ↦ by
        change K (1, (x, x)) = cbar.1 (reducedDiagonal d x)
        exact (TauCeti.SmashProduct.lift_mk c₁ (Path.refl x₀) hc₁_L hc₁_R (x, x)).symm
      prop' := fun s x hx ↦ by
        rw [mem_singleton_iff.1 hx]
        change K (s, (p₀, p₀)) = commMap.1 p₀
        rw [commMap.2, hKW s ⟨(p₀, p₀), Or.inl rfl⟩,
          show HW (s, ⟨(p₀, p₀), Or.inl rfl⟩) = HL (s, p₀) from
            hHW_eq_L s ⟨(p₀, p₀), Or.inl rfl⟩ rfl,
          wedgePieceHomotopyLeft_refl β.1 β.2] }⟩
  have hΔ_null : (reducedDiagonal d).HomotopicRel (ContinuousMap.const M (mooreSmashBase d)) {p₀} :=
    TauCeti.PointedHomotopySet.mk_eq_const_iff.1 (reducedDiagonal_moorePoleModel_eq_const hd)
  have hcomm_one : (TauCeti.PointedHomotopySet.mk α * TauCeti.PointedHomotopySet.mk β) *
      ((TauCeti.PointedHomotopySet.mk α)⁻¹ * (TauCeti.PointedHomotopySet.mk β)⁻¹) = 1 := by
    rw [TauCeti.PointedHomotopySet.mk_mul_mk_loop, TauCeti.PointedHomotopySet.inv_mk_loop,
      TauCeti.PointedHomotopySet.inv_mk_loop, TauCeti.PointedHomotopySet.mk_mul_mk_loop,
      TauCeti.PointedHomotopySet.mk_mul_mk_loop]
    change TauCeti.PointedHomotopySet.mk commMap = 1
    have hconst_bp : ContinuousMap.const M (mooreSmashBase d) p₀ = mooreSmashBase d := rfl
    rw [hcomm_eq_pull, TauCeti.PointedHomotopySet.mapLeft_eq_of_homotopicRel
        (reducedDiagonal_basepoint d) hconst_bp hΔ_null,
      TauCeti.PointedHomotopySet.mapLeft_mk, ← TauCeti.PointedHomotopySet.const_eq_one_loop,
      TauCeti.PointedHomotopySet.const_def]
    congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro x
    exact cbar.2
  have hmul := congrArg (· * (TauCeti.PointedHomotopySet.mk β * TauCeti.PointedHomotopySet.mk α))
    hcomm_one
  simp only [one_mul, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at hmul
  exact hmul

private lemma suspensionMapLeftHom_injective_of_equiv {A B X : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] {a₀ : A} {b₀ : B} {x₀ : X}
    (e : TauCeti.PointedHomotopyEquiv A a₀ B b₀) :
    Function.Injective (TauCeti.PointedHomotopySet.suspensionMapLeftHom (Z := X) (z₀ := x₀)
      e.toFun e.map_basepoint_toFun) := by
  intro u v huv
  let f : C(B, B) := e.toFun.comp e.invFun
  have hf : f b₀ = b₀ := by simp [f, e.map_basepoint_invFun, e.map_basepoint_toFun]
  have hrel : (TauCeti.ReducedSuspension.map f hf).HomotopicRel
      (ContinuousMap.id (TauCeti.ReducedSuspension B b₀))
      {TauCeti.ReducedSuspension.basepoint b₀} := by
    have hid : TauCeti.ReducedSuspension.map (ContinuousMap.id B) rfl =
        ContinuousMap.id (TauCeti.ReducedSuspension B b₀) := TauCeti.ReducedSuspension.map_id b₀
    exact hid ▸ TauCeti.ReducedSuspension.map_homotopicRel hf rfl e.right_inv
  have hcomp := congrArg
    (TauCeti.PointedHomotopySet.mapLeft
      (TauCeti.ReducedSuspension.map e.invFun e.map_basepoint_invFun)
      (TauCeti.ReducedSuspension.map_basepoint _ _)) huv
  simp only [TauCeti.PointedHomotopySet.suspensionMapLeftHom_apply,
    TauCeti.PointedHomotopySet.mapLeft_comp, TauCeti.ReducedSuspension.map_comp] at hcomp
  have hEq := TauCeti.PointedHomotopySet.mapLeft_eq_of_homotopicRel (X := X) (x₀ := x₀)
    (TauCeti.ReducedSuspension.map_basepoint f hf) rfl hrel
  have hu := (congrFun hEq u).trans (TauCeti.PointedHomotopySet.mapLeft_id u)
  have hv := (congrFun hEq v).trans (TauCeti.PointedHomotopySet.mapLeft_id v)
  exact hu.symm.trans (hcomp.trans hv)

/-- **Neisendorfer commutativity on `mooreSpace 2 d`**: for every odd `d` and every pointed space
`(X, x₀)`, the suspension group `[Σ (mooreSpace 2 d), X]_*` is abelian
(`\label{thm:sct-msc-comm}`). -/
theorem mul_comm_reducedSuspension_mooreSpace2 {d : ℕ} (hd : Odd d) {X : Type*}
    [TopologicalSpace X] {x₀ : X}
    (a b : TauCeti.PointedHomotopySet
      (TauCeti.ReducedSuspension (mooreSpace 2 d) (mooreBasepoint 2 d))
      (TauCeti.ReducedSuspension.basepoint (mooreBasepoint 2 d)) X x₀) :
    a * b = b * a := by
  let e : TauCeti.PointedHomotopyEquiv (moorePoleModel d) (moorePoleBase d)
      (mooreSpace 2 d) (mooreBasepoint 2 d) :=
    (pointedHomotopyEquivOfHomeomorph (mooreSpace2HomeoPoleModel d)
      (mooreSpace2HomeoPoleModel_basepoint d)).symm
  let Φ := TauCeti.PointedHomotopySet.suspensionMapLeftHom (Z := X) (z₀ := x₀)
    e.toFun e.map_basepoint_toFun
  apply suspensionMapLeftHom_injective_of_equiv e
  change Φ (a * b) = Φ (b * a)
  rw [map_mul, map_mul]
  apply (TauCeti.PointedHomotopySet.suspensionLoopMulEquiv (moorePoleModel d)
    (moorePoleBase d) X x₀).injective
  rw [map_mul, map_mul]
  exact mul_comm_loop_moorePoleModel hd _ _

/-- **Neisendorfer commutativity on `Σ C_*(sphereDegreeMap 0 d)`**: for every odd `d` and every
pointed space `(X, x₀)`, the suspension group `[Σ C_*(sphereDegreeMap 0 d), X]_*` is abelian
(`\label{thm:sct-msc-comm}`). -/
theorem mul_comm_reducedSuspension_mooreCone0 {d : ℕ} (hd : Odd d) {X : Type*}
    [TopologicalSpace X] {x₀ : X}
    (a b : TauCeti.PointedHomotopySet
      (TauCeti.ReducedSuspension
        (TauCeti.ReducedMappingCone (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
        (TauCeti.ReducedMappingCone.basepoint (sphereDegreeMap 0 d)
          (sphereDegreeMap_northPole 0 d)))
      (TauCeti.ReducedSuspension.basepoint
        (TauCeti.ReducedMappingCone.basepoint (sphereDegreeMap 0 d)
          (sphereDegreeMap_northPole 0 d))) X x₀) :
    a * b = b * a := by
  let e := mooreEquivReducedMappingCone 2 d
  let Φ := TauCeti.PointedHomotopySet.suspensionMapLeftHom (Z := X) (z₀ := x₀)
    e.toFun e.map_basepoint_toFun
  apply suspensionMapLeftHom_injective_of_equiv e
  change Φ (a * b) = Φ (b * a)
  rw [map_mul, map_mul]
  exact mul_comm_reducedSuspension_mooreSpace2 hd (Φ a) (Φ b)

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashComm
