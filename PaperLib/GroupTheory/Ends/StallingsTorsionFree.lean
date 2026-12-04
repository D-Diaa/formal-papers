module

public import PaperLib.GroupTheory.Ends.GrushkoRank
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.Algebra.MonoidAlgebra.CosetBasis
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.GroupTheory.FreeGroup.Commuting
import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Projective Binary Augmentation Ideals and the Swan–Stallings Freeness Theorem

This module proves Stallings' characterization of finitely generated free groups among torsion-free
groups via projectivity (in particular, freeness) of the binary augmentation ideal
`I_G = ker(ε : 𝔽₂[G] → 𝔽₂)` (formalized as `RingHom.ker (augmentation (ZMod 2) G)`).

1. **Proper almost-invariant cuts from projective binary augmentation ideals**
   (`Group.exists_properAlmostInvariant_of_not_rightMul`,
   `Group.exists_properAlmostInvariant_of_projective_ker_augmentation`,
   `Group.projective_ker_augmentation_of_retract`,
   `Group.projective_ker_augmentation_of_mulEquiv`): any left `𝔽₂[G]`-linear map `I_G →ₗ 𝔽₂[G]`
   not given by right multiplication produces a proper `S`-almost invariant cut
   `A_φ = {g : G | (φ (single g⁻¹ 1 - 1)).coeff g⁻¹ = 1}`; for a finitely generated infinite group
   `G` with projective `I_G`, a section of a finite generating surjection supplies such a map; and
   projectivity of `I_G` passes to group retracts via the coset basis `basisCosets`.
2. **The Swan–Stallings Freeness Theorem**
   (`Group.isFreeGroup_of_fg_torsionFree_projective_ker_augmentation`,
   `Group.isFreeGroup_of_fg_torsionFree_free_ker_augmentation`,
   `Group.nonempty_mulEquiv_freeGroup_fin_rank_of_fg_torsionFree_projective_ker_augmentation`):
   by strong induction on `Group.rank G` via
   `Group.exists_coprod_splitting_of_properAlmostInvariant` and Grushko's rank theorem
   (`Group.rank_coprod_eq`), any finitely generated torsion-free group whose `ZMod 2` augmentation
   ideal is projective (or free) is a free group.
3. **Examples and sharpness of hypotheses**
   (`Group.free_ker_augmentation_multiplicative_int`, `Group.isFreeGroup_multiplicative_int`,
   `Group.not_isFreeGroup_z2`, `Group.not_projective_ker_augmentation_z2`,
   `Group.not_isFreeGroup_zmodTwo`, `Group.exists_properAlmostInvariant_infiniteDihedral`):
   the two-ended free group `Multiplicative ℤ`, the one-ended torsion-free non-free group
   `Multiplicative (ℤ × ℤ)` (whose `ZMod 2` augmentation ideal is not projective), and the torsion
   groups `Multiplicative (ZMod 2)` and the infinite dihedral group
   `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))`.
-/

public section

open MonoidAlgebra TauCeti.MonoidAlgebra
open scoped Pointwise

universe u

namespace Group

section AugmentationCuts

private theorem coeff_single_one_mul {R G : Type*} [Ring R] [Group G] (a b : G)
    (z : MonoidAlgebra R G) :
    (single a (1 : R) * z).coeff (a * b) = z.coeff b := by
  classical
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [mul_add, coeff_add, Finsupp.coe_add, Pi.add_apply, hx, hy]
  | single g r =>
    simp only [single_mul_single, one_mul, coeff_single, Finsupp.single_apply, mul_left_cancel_iff]

private theorem coeff_single_one_mul_inv {R G : Type*} [Ring R] [Group G] (g y : G)
    (z : MonoidAlgebra R G) :
    (single g (1 : R) * z).coeff y = z.coeff (g⁻¹ * y) := by
  simpa only [mul_inv_cancel_left] using coeff_single_one_mul g (g⁻¹ * y) z

private theorem single_sub_one_mem_ker_augmentation {R G : Type*} [Ring R] [Group G] (g : G) :
    single g (1 : R) - 1 ∈ RingHom.ker (augmentation R G) := by
  simp [RingHom.mem_ker]

private theorem single_sub_one_mul_decomp {R G : Type*} [Ring R] [Group G] (g h : G) :
    single (g * h) (1 : R) - 1 =
      single g (1 : R) * (single h (1 : R) - 1) + (single g (1 : R) - 1) := by
  simp only [mul_sub, single_mul_single, mul_one, sub_add_sub_cancel]

private theorem zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl

private theorem zmodTwo_ne_one_iff {x : ZMod 2} : x ≠ 1 ↔ x = 0 := by
  obtain rfl | rfl := zmodTwo_eq_zero_or_one x <;> decide

/-- Given a left `𝔽₂[G]`-linear map `φ : I_G →ₗ[𝔽₂[G]] 𝔽₂[G]` on the binary augmentation ideal
`I_G = ker(ε : 𝔽₂[G] → 𝔽₂)` that is not given by right multiplication by an element of `𝔽₂[G]`,
the set `{g : G | (φ (single g⁻¹ 1 - 1)).coeff g⁻¹ = 1}` is a proper `S`-almost invariant cut
for every finite subset `S ⊆ G`. -/
theorem exists_properAlmostInvariant_of_not_rightMul {G : Type u} [Group G] {S : Set G}
    (hS_fin : S.Finite)
    (φ : RingHom.ker (augmentation (ZMod 2) G) →ₗ[MonoidAlgebra (ZMod 2) G]
      MonoidAlgebra (ZMod 2) G)
    (hφ : ¬ ∃ b : MonoidAlgebra (ZMod 2) G,
      ∀ x : RingHom.ker (augmentation (ZMod 2) G), φ x = x.1 * b) :
    ∃ A : Set G, IsProperAlmostInvariant S A := by
  classical
  let I_G := RingHom.ker (augmentation (ZMod 2) G)
  let c : G → MonoidAlgebra (ZMod 2) G :=
    fun g ↦ φ ⟨single g (1 : ZMod 2) - 1, single_sub_one_mem_ker_augmentation (R := ZMod 2) g⟩
  have hc_mul : ∀ g h : G, c (g * h) = single g (1 : ZMod 2) * c h + c g := by
    intro g h
    have heq : (⟨single (g * h) (1 : ZMod 2) - 1,
        single_sub_one_mem_ker_augmentation (R := ZMod 2) (g * h)⟩ : I_G) =
        single g (1 : ZMod 2) •
          (⟨single h (1 : ZMod 2) - 1,
            single_sub_one_mem_ker_augmentation (R := ZMod 2) h⟩ : I_G) +
        (⟨single g (1 : ZMod 2) - 1,
          single_sub_one_mem_ker_augmentation (R := ZMod 2) g⟩ : I_G) :=
      Subtype.ext (single_sub_one_mul_decomp (R := ZMod 2) g h)
    change φ ⟨single (g * h) (1 : ZMod 2) - 1, _⟩ = _
    rw [heq, map_add, map_smul, smul_eq_mul]
  let f : G → ZMod 2 := fun x ↦ (c x⁻¹).coeff x⁻¹
  have hf_step : ∀ x s : G, f (x * s) = f x + (c s⁻¹).coeff (s⁻¹ * x⁻¹) := by
    intro x s
    dsimp only [f]
    rw [mul_inv_rev, hc_mul s⁻¹ x⁻¹, coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_single_one_mul]
  let A : Set G := {g : G | f g = 1}
  refine ⟨A, ?_⟩
  rw [isProperAlmostInvariant_iff, isProperCut_iff, isAlmostInvariant_iff]
  have hz2_neg : ∀ z : ZMod 2, -z = z := fun z ↦ by
    obtain rfl | rfl := zmodTwo_eq_zero_or_one z <;> decide
  have hsum_coeff : ∀ (T : Finset G) (y : G),
      (∑ i ∈ T, single i⁻¹ (1 : ZMod 2)).coeff y =
        ∑ i ∈ T, if i⁻¹ = y then (1 : ZMod 2) else 0 := by
    intro T y
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, coeff_add, Finsupp.coe_add, Pi.add_apply, ih,
        Finset.sum_insert ha, coeff_single, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · have hbound_sub : cutBoundary S A ⊆
        ⋃ s ∈ S, (fun y : G ↦ (y⁻¹ * s⁻¹, s)) '' ((c s⁻¹).coeff.support : Set G) := by
      rintro ⟨x, s⟩ hxs
      rw [mem_cutBoundary_iff] at hxs
      rcases hxs with ⟨hs, hdiff⟩
      have hne : f (x * s) ≠ f x := by
        rcases hdiff with ⟨hxA, hxsA⟩ | ⟨hxA, hxsA⟩
        · change f x = 1 at hxA
          change ¬ f (x * s) = 1 at hxsA
          rw [hxA]; exact hxsA
        · change ¬ f x = 1 at hxA
          change f (x * s) = 1 at hxsA
          rw [hxsA]; exact Ne.symm hxA
      have hcoeff_ne : (c s⁻¹).coeff (s⁻¹ * x⁻¹) ≠ 0 := by
        intro h0
        apply hne
        rw [hf_step, h0, add_zero]
      refine Set.mem_iUnion₂.mpr ⟨s, hs, s⁻¹ * x⁻¹, Finsupp.mem_support_iff.mpr hcoeff_ne, ?_⟩
      simp [mul_assoc]
    exact (hS_fin.biUnion fun s _ ↦ (c s⁻¹).coeff.support.finite_toSet.image _).subset hbound_sub
  · by_contra hA_inf
    rw [Set.not_infinite] at hA_inf
    let b : MonoidAlgebra (ZMod 2) G := ∑ h ∈ hA_inf.toFinset, single h⁻¹ (1 : ZMod 2)
    have hb_coeff : ∀ y : G, b.coeff y = f y⁻¹ := by
      intro y
      rw [hsum_coeff]
      simp only [inv_eq_iff_eq_inv, Finset.sum_ite_eq', hA_inf.mem_toFinset]
      split_ifs with hy
      · exact (hy : f y⁻¹ = 1).symm
      · exact (zmodTwo_ne_one_iff.mp hy).symm
    apply hφ
    refine ⟨b, fun x ↦ ?_⟩
    have hc_eq : ∀ g : G, c g = (single g (1 : ZMod 2) - 1) * b := by
      intro g
      ext y
      rw [sub_mul, one_mul, coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_single_one_mul_inv,
        hb_coeff, hb_coeff, mul_inv_rev, inv_inv]
      have hst := hf_step (y⁻¹ * g) g⁻¹
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel, mul_one, inv_inv,
        mul_inv_cancel_left] at hst
      symm
      calc f (y⁻¹ * g) - f y⁻¹
          = f (y⁻¹ * g) - (f (y⁻¹ * g) + (c g).coeff y) := by rw [hst]
        _ = -(c g).coeff y := by ring
        _ = (c g).coeff y := hz2_neg _
    have hspan_sub : Ideal.span (Set.range fun g : G ↦ single g (1 : ZMod 2) - 1) ≤ I_G := by
      rw [← ker_augmentation_eq_span]
    have h_all : ∀ z, z ∈ Ideal.span (Set.range fun g : G ↦ single g (1 : ZMod 2) - 1) →
        ∀ hz : z ∈ I_G, φ ⟨z, hz⟩ = z * b := by
      intro z hz_mem
      induction hz_mem using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨g, rfl⟩
        intro hz; exact hc_eq g
      | zero =>
        intro hz
        have h0 : (⟨0, hz⟩ : I_G) = 0 := rfl
        rw [h0, map_zero, zero_mul]
      | add u v hu hv ihu ihv =>
        intro hz
        have hadd : (⟨u + v, hz⟩ : I_G) = ⟨u, hspan_sub hu⟩ + ⟨v, hspan_sub hv⟩ := rfl
        rw [hadd, map_add, ihu (hspan_sub hu), ihv (hspan_sub hv), add_mul]
      | smul r u hu ihu =>
        intro hz
        have hsmul : (⟨r • u, hz⟩ : I_G) = r • ⟨u, hspan_sub hu⟩ := rfl
        rw [hsmul, map_smul, smul_eq_mul, ihu (hspan_sub hu), smul_eq_mul, mul_assoc]
    exact h_all x.1 (by rw [← ker_augmentation_eq_span]; exact x.2) x.2
  · by_contra hAc_inf
    rw [Set.not_infinite] at hAc_inf
    let b' : MonoidAlgebra (ZMod 2) G := ∑ h ∈ hAc_inf.toFinset, single h⁻¹ (1 : ZMod 2)
    have hb'_coeff : ∀ y : G, b'.coeff y = 1 + f y⁻¹ := by
      intro y
      rw [hsum_coeff]
      simp only [inv_eq_iff_eq_inv, Finset.sum_ite_eq', hAc_inf.mem_toFinset]
      split_ifs with hy
      · have hf0 : f y⁻¹ = 0 := zmodTwo_ne_one_iff.mp hy
        rw [hf0, add_zero]
      · have hf1 : f y⁻¹ = 1 := not_not.mp hy
        rw [hf1]; rfl
    apply hφ
    refine ⟨b', fun x ↦ ?_⟩
    have hc_eq : ∀ g : G, c g = (single g (1 : ZMod 2) - 1) * b' := by
      intro g
      ext y
      rw [sub_mul, one_mul, coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_single_one_mul_inv,
        hb'_coeff, hb'_coeff, mul_inv_rev, inv_inv]
      have hst := hf_step (y⁻¹ * g) g⁻¹
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel, mul_one, inv_inv,
        mul_inv_cancel_left] at hst
      symm
      calc 1 + f (y⁻¹ * g) - (1 + f y⁻¹)
          = 1 + f (y⁻¹ * g) - (1 + (f (y⁻¹ * g) + (c g).coeff y)) := by rw [hst]
        _ = -(c g).coeff y := by ring
        _ = (c g).coeff y := hz2_neg _
    have hspan_sub : Ideal.span (Set.range fun g : G ↦ single g (1 : ZMod 2) - 1) ≤ I_G := by
      rw [← ker_augmentation_eq_span]
    have h_all : ∀ z, z ∈ Ideal.span (Set.range fun g : G ↦ single g (1 : ZMod 2) - 1) →
        ∀ hz : z ∈ I_G, φ ⟨z, hz⟩ = z * b' := by
      intro z hz_mem
      induction hz_mem using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨g, rfl⟩
        intro hz; exact hc_eq g
      | zero =>
        intro hz
        have h0 : (⟨0, hz⟩ : I_G) = 0 := rfl
        rw [h0, map_zero, zero_mul]
      | add u v hu hv ihu ihv =>
        intro hz
        have hadd : (⟨u + v, hz⟩ : I_G) = ⟨u, hspan_sub hu⟩ + ⟨v, hspan_sub hv⟩ := rfl
        rw [hadd, map_add, ihu (hspan_sub hu), ihv (hspan_sub hv), add_mul]
      | smul r u hu ihu =>
        intro hz
        have hsmul : (⟨r • u, hz⟩ : I_G) = r • ⟨u, hspan_sub hu⟩ := rfl
        rw [hsmul, map_smul, smul_eq_mul, ihu (hspan_sub hu), smul_eq_mul, mul_assoc]
    exact h_all x.1 (by rw [← ker_augmentation_eq_span]; exact x.2) x.2

/-- If `G` is an infinite group generated by a finite set `S` and its binary augmentation ideal
`I_G = ker(ε : 𝔽₂[G] → 𝔽₂)` is projective as a left `𝔽₂[G]`-module, then `G` admits a proper
`S`-almost invariant cut. -/
theorem exists_properAlmostInvariant_of_projective_ker_augmentation {G : Type u} [Group G]
    [Infinite G] {S : Set G} (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤)
    (hproj : Module.Projective (MonoidAlgebra (ZMod 2) G)
      (RingHom.ker (augmentation (ZMod 2) G))) :
    ∃ A : Set G, IsProperAlmostInvariant S A := by
  classical
  let R := MonoidAlgebra (ZMod 2) G
  let I_G := RingHom.ker (augmentation (ZMod 2) G)
  let Sfin : Finset G := hS_fin.toFinset
  let gen : Sfin → I_G :=
    fun s ↦ ⟨single s.1 (1 : ZMod 2) - 1, single_sub_one_mem_ker_augmentation (R := ZMod 2) s.1⟩
  let π : (Sfin → R) →ₗ[R] I_G :=
    { toFun := fun f ↦ ∑ s : Sfin, f s • gen s
      map_add' := fun f g ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hπ_surj : Function.Surjective π := by
    intro x
    have h_all : ∀ z, z ∈ Ideal.span ((fun g : G ↦ single g (1 : ZMod 2) - 1) '' S) →
        ∃ f : Sfin → R, (π f).1 = z := by
      intro z hz_mem
      induction hz_mem using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨s, hsS, rfl⟩
        have hsF : s ∈ Sfin := hS_fin.mem_toFinset.mpr hsS
        refine ⟨fun t ↦ if t = ⟨s, hsF⟩ then 1 else 0, ?_⟩
        simp [π, gen]
      | zero => exact ⟨0, by simp [π]⟩
      | add u v _ _ ihu ihv =>
        obtain ⟨fu, hfu⟩ := ihu
        obtain ⟨fv, hfv⟩ := ihv
        refine ⟨fu + fv, ?_⟩
        rw [map_add, Submodule.coe_add, hfu, hfv]
      | smul r u _ ihu =>
        obtain ⟨fu, hfu⟩ := ihu
        refine ⟨r • fu, ?_⟩
        rw [map_smul, SetLike.val_smul, smul_eq_mul, hfu, smul_eq_mul]
    have hx_mem : x.1 ∈ Ideal.span ((fun g : G ↦ single g (1 : ZMod 2) - 1) '' S) := by
      rw [← ker_augmentation_eq_span_of_closure_eq_top (ZMod 2) hS_gen]
      exact x.2
    obtain ⟨f, hf⟩ := h_all x.1 hx_mem
    exact ⟨f, Subtype.ext hf⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  have hex_not_rmul : ∃ s : Sfin,
      ¬ ∃ b : R, ∀ x : I_G, ((LinearMap.proj s).comp σ) x = x.1 * b := by
    by_contra hall
    push Not at hall
    choose b hb using hall
    let e : R := ∑ s : Sfin, b s * (single s.1 (1 : ZMod 2) - 1)
    have he_mem : e ∈ I_G :=
      Submodule.sum_mem I_G fun s _ ↦
        Ideal.mul_mem_left _ _ (single_sub_one_mem_ker_augmentation (R := ZMod 2) s.1)
    have hmul_e : ∀ x : I_G, x.1 * (1 - e) = 0 := by
      intro x
      have hx_eq : π (σ x) = x := LinearMap.congr_fun hσ x
      have h1 : x.1 = (π (σ x)).1 := (congrArg Subtype.val hx_eq).symm
      have h2 : (π (σ x)).1 = x.1 * e := by
        have hcoe : (π (σ x)).1 = ∑ s : Sfin, (σ x s) * (single s.1 (1 : ZMod 2) - 1) := by
          change (∑ s : Sfin, σ x s • gen s).1 = _
          rw [Submodule.coe_sum]
          rfl
        rw [hcoe]
        simp only [e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsb := hb s x
        simp only [LinearMap.comp_apply, LinearMap.proj_apply] at hsb
        rw [hsb, mul_assoc]
      rw [mul_sub, mul_one, ← h2, ← h1, sub_self]
    have hconst : ∀ g : G, (1 - e).coeff g = (1 - e).coeff 1 := by
      intro g
      have hg0 :=
        hmul_e ⟨single g⁻¹ (1 : ZMod 2) - 1, single_sub_one_mem_ker_augmentation (R := ZMod 2) g⁻¹⟩
      rw [sub_mul, one_mul, sub_eq_zero] at hg0
      have hc := congrArg (fun z : R ↦ z.coeff 1) hg0
      simpa only [coeff_single_one_mul_inv, inv_inv, mul_one] using hc
    have hcoeff1 : (1 - e).coeff 1 = 0 := by
      by_contra hne
      have hsub : Set.univ ⊆ ((1 - e).coeff.support : Set G) := fun g _ ↦
        Finsupp.mem_support_iff.mpr ((hconst g).trans_ne hne)
      exact Set.infinite_univ ((1 - e).coeff.support.finite_toSet.subset hsub)
    have he_eq_one : e = 1 := by
      symm
      rw [← sub_eq_zero]
      ext g
      rw [hconst g, hcoeff1, coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    have haug : augmentation (ZMod 2) G e = 0 := RingHom.mem_ker.mp he_mem
    rw [he_eq_one, map_one] at haug
    exact one_ne_zero haug
  obtain ⟨s, hs⟩ := hex_not_rmul
  exact exists_properAlmostInvariant_of_not_rightMul hS_fin ((LinearMap.proj s).comp σ) hs

/-- If `K` is a retract of a group `G` (`ρ ∘ ι = id`) and the augmentation ideal `I_G` over a ring
`R` is projective as a left `R[G]`-module, then `I_K` is projective as a left `R[K]`-module. -/
theorem projective_ker_augmentation_of_retract {R : Type*} [Ring R] {K G : Type*}
    [Group K] [Group G] (ι : K →* G) (ρ : G →* K) (hcomp : ρ.comp ι = .id K)
    (hproj : Module.Projective (MonoidAlgebra R G) (RingHom.ker (augmentation R G))) :
    Module.Projective (MonoidAlgebra R K) (RingHom.ker (augmentation R K)) := by
  classical
  have hι : Function.Injective ι :=
    (Function.LeftInverse.injective (DFunLike.congr_fun hcomp) : Function.Injective ι)
  let _ : Module (MonoidAlgebra R K) (MonoidAlgebra R G) :=
    (mapDomainRingHom R ι).toModule
  have _ : Module.Projective (MonoidAlgebra R K) (MonoidAlgebra R G) :=
    Module.Projective.of_basis (basisCosets R ι hι)
  let I_G := RingHom.ker (augmentation R G)
  let I_K := RingHom.ker (augmentation R K)
  obtain ⟨s, hs⟩ := hproj.out
  let i_K : I_K →ₗ[MonoidAlgebra R K] Π₀ _ : I_G, MonoidAlgebra R G :=
    { toFun := fun x ↦
        (s ⟨mapDomainRingHom R ι x.1, by
          rw [RingHom.mem_ker, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]
          exact RingHom.mem_ker.mp x.2⟩).toDFinsupp
      map_add' := fun x y ↦ by
        have hxy : (⟨mapDomainRingHom R ι (x + y).1, by
            rw [RingHom.mem_ker, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]
            exact RingHom.mem_ker.mp (x + y).2⟩ : I_G) =
            ⟨mapDomainRingHom R ι x.1, by
              rw [RingHom.mem_ker, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]
              exact RingHom.mem_ker.mp x.2⟩ +
            ⟨mapDomainRingHom R ι y.1, by
              rw [RingHom.mem_ker, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]
              exact RingHom.mem_ker.mp y.2⟩ :=
          Subtype.ext (map_add (mapDomainRingHom R ι) x.1 y.1)
        rw [hxy, map_add, Finsupp.toDFinsupp_add]
      map_smul' := fun r x ↦ by
        have hrx : (⟨mapDomainRingHom R ι (r • x).1, by
            rw [RingHom.mem_ker, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]
            exact RingHom.mem_ker.mp (r • x).2⟩ : I_G) =
            (mapDomainRingHom R ι r) •
              (⟨mapDomainRingHom R ι x.1, by
                rw [RingHom.mem_ker, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]
                exact RingHom.mem_ker.mp x.2⟩ : I_G) :=
          Subtype.ext (map_mul (mapDomainRingHom R ι) r x.1)
        rw [hrx, map_smul]
        refine DFinsupp.ext fun z ↦ ?_
        simp only [RingHom.id_apply, DFinsupp.coe_smul, Pi.smul_apply, Finsupp.toDFinsupp_coe,
          Finsupp.coe_smul, RingHom.toModule_smul, smul_eq_mul] }
  let mulY : ∀ y : I_G, MonoidAlgebra R G →ₗ[MonoidAlgebra R K] MonoidAlgebra R G := fun y ↦
    { toFun := fun a ↦ a * y.1
      map_add' := fun a b ↦ add_mul a b y.1
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply, RingHom.toModule_smul, mul_assoc] }
  let sumG : (Π₀ _ : I_G, MonoidAlgebra R G) →ₗ[MonoidAlgebra R K] MonoidAlgebra R G :=
    DFinsupp.lsum ℕ mulY
  have hsumG_mem : ∀ f : Π₀ _ : I_G, MonoidAlgebra R G, sumG f ∈ I_G := by
    intro f
    induction f using DFinsupp.induction with
    | h0 => simp [sumG, I_G]
    | ha y a f _ _ ih =>
      rw [map_add]
      refine Ideal.add_mem _ ?_ ih
      rw [DFinsupp.lsum_single]
      exact Ideal.mul_mem_left _ a y.2
  let s_K : (Π₀ _ : I_G, MonoidAlgebra R G) →ₗ[MonoidAlgebra R K] I_K :=
    { toFun := fun f ↦
        ⟨mapDomainRingHom R ρ (sumG f), by
          rw [RingHom.mem_ker, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]
          exact RingHom.mem_ker.mp (hsumG_mem f)⟩
      map_add' := fun f g ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun r f ↦ by
        refine Subtype.ext ?_
        change mapDomainRingHom R ρ (sumG (r • f)) = r * mapDomainRingHom R ρ (sumG f)
        rw [map_smul]
        change mapDomainRingHom R ρ (mapDomainRingHom R ι r * sumG f) = _
        rw [map_mul, ← RingHom.comp_apply, ← mapDomainRingHom_comp, hcomp, mapDomainRingHom_id,
          RingHom.id_apply] }
  refine Module.Projective.of_split i_K s_K ?_
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  have hsum_eq : ∀ f : I_G →₀ MonoidAlgebra R G,
      sumG f.toDFinsupp = (Finsupp.linearCombination (MonoidAlgebra R G) id f).1 := by
    intro f
    induction f using Finsupp.induction with
    | zero => simp [sumG]
    | single_add y a g _ _ ih =>
      rw [Finsupp.toDFinsupp_add, Finsupp.toDFinsupp_single, map_add, DFinsupp.lsum_single, ih,
        map_add, Finsupp.linearCombination_single, Submodule.coe_add, SetLike.val_smul,
        smul_eq_mul, id]
      rfl
  change mapDomainRingHom R ρ (sumG (s ⟨mapDomainRingHom R ι x.1, _⟩).toDFinsupp) = x.1
  rw [hsum_eq, hs, ← RingHom.comp_apply, ← mapDomainRingHom_comp, hcomp, mapDomainRingHom_id,
    RingHom.id_apply]

/-- Projectivity of the augmentation ideal is preserved along group isomorphisms. -/
theorem projective_ker_augmentation_of_mulEquiv {R : Type*} [Ring R] {K G : Type*}
    [Group K] [Group G] (e : G ≃* K)
    (hproj : Module.Projective (MonoidAlgebra R G) (RingHom.ker (augmentation R G))) :
    Module.Projective (MonoidAlgebra R K) (RingHom.ker (augmentation R K)) :=
  projective_ker_augmentation_of_retract e.symm.toMonoidHom e.toMonoidHom
    (by ext x; simp) hproj

end AugmentationCuts

section SwanStallings

private theorem isFreeGroup_coprod_same {A B : Type u} [Group A] [Group B]
    [IsFreeGroup A] [IsFreeGroup B] : IsFreeGroup (Monoid.Coprod A B) := by
  have : ∀ b : Bool, IsFreeGroup (cond b B A) := Bool.rec ‹IsFreeGroup A› ‹IsFreeGroup B›
  exact IsFreeGroup.ofMulEquiv (coprodEquivCoprodIBool A B).symm

private theorem infinite_of_nontrivial_isMulTorsionFree {H : Type*} [Group H] [Nontrivial H]
    [IsMulTorsionFree H] : Infinite H := by
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  refine Infinite.of_injective (fun n : ℕ ↦ h ^ n) fun m n hmn ↦ ?_
  exact (IsMulTorsionFree.pow_right_inj hh).mp hmn

private theorem rank_multiplicative_int : Group.rank (Multiplicative ℤ) = 1 := by
  have hb : FreeGroupBasis Unit (Multiplicative ℤ) :=
    FreeGroupBasis.ofRepr (FreeGroup.mulEquivIntOfUnique (α := Unit)).symm
  have : Group.FG (Multiplicative ℤ) := hb.fg_iff_finite.mpr inferInstance
  simpa using hb.rank_eq_nat_card

private theorem fg_ulift_multiplicative_int : Group.FG (ULift.{u} (Multiplicative ℤ)) := by
  have hb : FreeGroupBasis Unit (Multiplicative ℤ) :=
    FreeGroupBasis.ofRepr (FreeGroup.mulEquivIntOfUnique (α := Unit)).symm
  have : Group.FG (Multiplicative ℤ) := hb.fg_iff_finite.mpr inferInstance
  let e : Multiplicative ℤ ≃* ULift.{u} (Multiplicative ℤ) :=
    { toEquiv := Equiv.ulift.symm, map_mul' := fun _ _ ↦ rfl }
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

/-- **Swan–Stallings Freeness Theorem**: every finitely generated torsion-free group `G` whose
binary augmentation ideal `ker(ε : 𝔽₂[G] → 𝔽₂)` is projective as a left `𝔽₂[G]`-module is a free
group. -/
theorem isFreeGroup_of_fg_torsionFree_projective_ker_augmentation (G : Type u) [Group G]
    [Group.FG G] [IsMulTorsionFree G]
    (hproj : Module.Projective (MonoidAlgebra (ZMod 2) G)
      (RingHom.ker (augmentation (ZMod 2) G))) :
    IsFreeGroup G := by
  suffices h : ∀ (r : ℕ) (H : Type u) [Group H] [Group.FG H] [IsMulTorsionFree H],
      Group.rank H = r →
      Module.Projective (MonoidAlgebra (ZMod 2) H) (RingHom.ker (augmentation (ZMod 2) H)) →
      IsFreeGroup H from h (Group.rank G) G rfl hproj
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro H _ _ _ hr_eq hprojH
    by_cases hnt : Nontrivial H
    · have : Infinite H := infinite_of_nontrivial_isMulTorsionFree
      obtain ⟨S₀, _, hS₀⟩ := Group.rank_spec H
      let S : Set H := (S₀ : Set H) ∪ (S₀ : Set H)⁻¹
      have hS_fin : S.Finite := S₀.finite_toSet.union S₀.finite_toSet.inv
      have hS_symm : S⁻¹ ⊆ S := by
        intro x hx
        rw [Set.mem_inv] at hx
        rcases hx with hx | hx
        · exact .inr hx
        · exact .inl (by simpa using hx)
      have hS_gen : Subgroup.closure S = ⊤ := top_unique <|
        hS₀.symm.trans_le (Subgroup.closure_mono Set.subset_union_left)
      have hex_cut :=
        exists_properAlmostInvariant_of_projective_ker_augmentation hS_fin hS_gen hprojH
      rcases exists_coprod_splitting_of_properAlmostInvariant hS_fin hS_symm hS_gen hex_cut with
        ⟨H₁, H₂, hnt₁, hnt₂, ⟨e⟩⟩ | ⟨H₁, ⟨e⟩⟩
      · obtain ⟨hfg₁, hfg₂, hlt₁, hlt₂⟩ := rank_lt_of_mulEquiv_coprod e
        have hprojC : Module.Projective (MonoidAlgebra (ZMod 2) (Monoid.Coprod H₁ H₂))
            (RingHom.ker (augmentation (ZMod 2) (Monoid.Coprod H₁ H₂))) :=
          projective_ker_augmentation_of_mulEquiv e hprojH
        have hproj₁ : Module.Projective (MonoidAlgebra (ZMod 2) H₁)
            (RingHom.ker (augmentation (ZMod 2) H₁)) :=
          projective_ker_augmentation_of_retract Monoid.Coprod.inl (Monoid.Coprod.lift (.id H₁) 1)
            (by ext; simp) hprojC
        have hproj₂ : Module.Projective (MonoidAlgebra (ZMod 2) H₂)
            (RingHom.ker (augmentation (ZMod 2) H₂)) :=
          projective_ker_augmentation_of_retract Monoid.Coprod.inr (Monoid.Coprod.lift 1 (.id H₂))
            (by ext; simp) hprojC
        have hfree₁ : IsFreeGroup H₁ := ih (Group.rank H₁) (hr_eq ▸ hlt₁) H₁ rfl hproj₁
        have hfree₂ : IsFreeGroup H₂ := ih (Group.rank H₂) (hr_eq ▸ hlt₂) H₂ rfl hproj₂
        have hfreeC : IsFreeGroup (Monoid.Coprod H₁ H₂) := isFreeGroup_coprod_same
        exact IsFreeGroup.ofMulEquiv e.symm
      · let Z' := ULift.{u} (Multiplicative ℤ)
        let eZ : Multiplicative ℤ ≃* Z' :=
          { toEquiv := Equiv.ulift.symm, map_mul' := fun _ _ ↦ rfl }
        let eC : Monoid.Coprod H₁ (Multiplicative ℤ) ≃* Monoid.Coprod H₁ Z' :=
          MonoidHom.toMulEquiv
            (Monoid.Coprod.lift Monoid.Coprod.inl (Monoid.Coprod.inr.comp eZ.toMonoidHom))
            (Monoid.Coprod.lift Monoid.Coprod.inl (Monoid.Coprod.inr.comp eZ.symm.toMonoidHom))
            (Monoid.Coprod.hom_ext (by ext; simp) (by ext; simp))
            (Monoid.Coprod.hom_ext (by ext; simp) (by ext; simp))
        let e' : H ≃* Monoid.Coprod H₁ Z' := e.trans eC
        have hfgC : Group.FG (Monoid.Coprod H₁ Z') :=
          Group.fg_of_surjective (f := e'.toMonoidHom) e'.surjective
        have hfg₁ : Group.FG H₁ := (fg_of_fg_coprod H₁ Z').1
        have hfgZ : Group.FG Z' := fg_ulift_multiplicative_int.{u}
        have hrank_eq : Group.rank H = Group.rank H₁ + Group.rank Z' :=
          (Group.rank_congr e').trans (rank_coprod_eq H₁ Z')
        have hlt₁ : Group.rank H₁ < r := by
          have hz1 : Group.rank Z' = 1 := by
            have hbZ : FreeGroupBasis Unit (Multiplicative ℤ) :=
              FreeGroupBasis.ofRepr (FreeGroup.mulEquivIntOfUnique (α := Unit)).symm
            have : Group.FG (Multiplicative ℤ) := hbZ.fg_iff_finite.mpr inferInstance
            exact (Group.rank_congr eZ.symm).trans rank_multiplicative_int
          omega
        have hprojC : Module.Projective (MonoidAlgebra (ZMod 2) (Monoid.Coprod H₁ Z'))
            (RingHom.ker (augmentation (ZMod 2) (Monoid.Coprod H₁ Z'))) :=
          projective_ker_augmentation_of_mulEquiv e' hprojH
        have hproj₁ : Module.Projective (MonoidAlgebra (ZMod 2) H₁)
            (RingHom.ker (augmentation (ZMod 2) H₁)) :=
          projective_ker_augmentation_of_retract Monoid.Coprod.inl (Monoid.Coprod.lift (.id H₁) 1)
            (by ext; simp) hprojC
        have hfree₁ : IsFreeGroup H₁ := ih (Group.rank H₁) hlt₁ H₁ rfl hproj₁
        have hfreeZ : IsFreeGroup Z' :=
          IsFreeGroup.ofMulEquiv ((FreeGroup.mulEquivIntOfUnique (α := PUnit.{u + 1})).trans eZ)
        have hfreeC : IsFreeGroup (Monoid.Coprod H₁ Z') := isFreeGroup_coprod_same
        exact IsFreeGroup.ofMulEquiv e'.symm
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have e_empty : FreeGroup PEmpty.{u + 1} ≃* H :=
        { toFun := fun _ ↦ 1
          invFun := fun _ ↦ 1
          left_inv := fun x ↦ by
            induction x using FreeGroup.induction_on with
            | one => rfl
            | of a => exact PEmpty.elim a
            | inv_of a => exact PEmpty.elim a
            | mul x y hx hy => rw [← hx, ← hy, mul_one]
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_mul' := fun _ _ ↦ (mul_one 1).symm }
      exact IsFreeGroup.ofMulEquiv e_empty

/-- Corollary of the Swan–Stallings theorem: if a finitely generated torsion-free group `G` has a
free binary augmentation ideal `ker(ε : 𝔽₂[G] → 𝔽₂)` over `𝔽₂[G]`, then `G` is a free group. -/
theorem isFreeGroup_of_fg_torsionFree_free_ker_augmentation (G : Type u) [Group G]
    [Group.FG G] [IsMulTorsionFree G]
    (hfree : Module.Free (MonoidAlgebra (ZMod 2) G)
      (RingHom.ker (augmentation (ZMod 2) G))) :
    IsFreeGroup G :=
  isFreeGroup_of_fg_torsionFree_projective_ker_augmentation G Module.Projective.of_free

/-- A finitely generated torsion-free group `G` with projective binary augmentation ideal is
isomorphic to `FreeGroup (Fin (Group.rank G))`. -/
theorem nonempty_mulEquiv_freeGroup_fin_rank_of_fg_torsionFree_projective_ker_augmentation
    (G : Type u) [Group G] [Group.FG G] [IsMulTorsionFree G]
    (hproj : Module.Projective (MonoidAlgebra (ZMod 2) G)
      (RingHom.ker (augmentation (ZMod 2) G))) :
    Nonempty (G ≃* FreeGroup (Fin (Group.rank G))) := by
  have hfg_free : IsFreeGroup G :=
    isFreeGroup_of_fg_torsionFree_projective_ker_augmentation G hproj
  let b := IsFreeGroup.basis G
  have hfin : Finite (IsFreeGroup.Generators G) := b.finite_of_fg
  have hcard : Nat.card (IsFreeGroup.Generators G) = Group.rank G := b.rank_eq_nat_card.symm
  have heq : IsFreeGroup.Generators G ≃ Fin (Group.rank G) := Finite.equivFinOfCardEq hcard
  exact ⟨b.repr.trans (FreeGroup.freeGroupCongr heq)⟩

end SwanStallings

section Examples

/-- `Multiplicative ℤ` is a free group (of rank `1`). -/
theorem isFreeGroup_multiplicative_int : IsFreeGroup (Multiplicative ℤ) :=
  IsFreeGroup.ofMulEquiv (FreeGroup.mulEquivIntOfUnique (α := Unit))

/-- Over any ring `R`, the augmentation ideal of `R[Multiplicative ℤ]` is free of rank `1` with
basis `single (Multiplicative.ofAdd 1) 1 - 1`. -/
noncomputable def basisKerAugmentationMultiplicativeInt (R : Type*) [Ring R] :
    Module.Basis Unit (MonoidAlgebra R (Multiplicative ℤ))
      (RingHom.ker (augmentation R (Multiplicative ℤ))) := by
  let gen : RingHom.ker (augmentation R (Multiplicative ℤ)) :=
    ⟨single (Multiplicative.ofAdd (1 : ℤ)) (1 : R) - 1,
      single_sub_one_mem_ker_augmentation (R := R) _⟩
  refine Module.Basis.mk (v := fun _ : Unit ↦ gen) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc _
    by_contra hne
    have h0 : c () • gen.1 = 0 := by
      have hc' := congrArg Subtype.val hc
      simpa using hc'
    rw [smul_eq_mul] at h0
    set a : MonoidAlgebra R (Multiplicative ℤ) := c ()
    have ha_ne : a.coeff ≠ 0 := fun h ↦ hne (by ext g; exact DFunLike.congr_fun h g)
    have hsupp : a.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr ha_ne
    let S_int : Finset ℤ := a.coeff.support.image Multiplicative.toAdd
    have hS_ne : S_int.Nonempty := hsupp.image _
    let m : ℤ := S_int.max' hS_ne
    have hm_supp : Multiplicative.ofAdd m ∈ a.coeff.support := by
      obtain ⟨g, hg, hgm⟩ := Finset.mem_image.mp (S_int.max'_mem hS_ne)
      dsimp only [m]
      rwa [← hgm, ofAdd_toAdd]
    have hm1_nmem : Multiplicative.ofAdd (m + 1) ∉ a.coeff.support := by
      intro hm1
      have hle : m + 1 ≤ S_int.max' hS_ne := Finset.le_max' S_int (m + 1)
        (Finset.mem_image.mpr ⟨Multiplicative.ofAdd (m + 1), hm1, toAdd_ofAdd _⟩)
      change m + 1 ≤ m at hle
      omega
    have hcoeff : (a * (single (Multiplicative.ofAdd (1 : ℤ)) (1 : R) - 1)).coeff
        (Multiplicative.ofAdd (m + 1)) = a.coeff (Multiplicative.ofAdd m) := by
      rw [mul_sub, mul_one, coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
      have h1 : a.coeff (Multiplicative.ofAdd (m + 1)) = 0 :=
        Finsupp.notMem_support_iff.mp hm1_nmem
      have h2 : (a * single (Multiplicative.ofAdd (1 : ℤ)) (1 : R)).coeff
          (Multiplicative.ofAdd (m + 1)) = a.coeff (Multiplicative.ofAdd m) := by
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => simp only [add_mul, coeff_add, Finsupp.coe_add, Pi.add_apply, hx, hy]
        | single k r =>
          simp only [single_mul_single, mul_one, coeff_single, Finsupp.single_apply]
          have heq : k * Multiplicative.ofAdd (1 : ℤ) = Multiplicative.ofAdd (m + 1) ↔
              k = Multiplicative.ofAdd m := by
            constructor <;> intro h
            · apply Multiplicative.toAdd.injective
              have h' := congrArg Multiplicative.toAdd h
              simp only [toAdd_mul, toAdd_ofAdd] at h'
              rw [toAdd_ofAdd]
              omega
            · rw [h]; ext; simp
          simp only [heq]
      rw [h1, h2, sub_zero]
    have hzero := congrArg (fun z : MonoidAlgebra R (Multiplicative ℤ) ↦
      z.coeff (Multiplicative.ofAdd (m + 1))) h0
    rw [coeff_zero, Finsupp.coe_zero, Pi.zero_apply, hcoeff] at hzero
    exact Finsupp.mem_support_iff.mp hm_supp hzero
  · rw [top_le_iff, eq_top_iff]
    intro x _
    have hclos :
        Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) = ⊤ := by
      rw [eq_top_iff]; intro g _
      rw [← ofAdd_toAdd g, Subgroup.mem_closure_singleton]
      exact ⟨g.toAdd, by apply Multiplicative.toAdd.injective; simp⟩
    have hspan_sub : Ideal.span ({gen.1} : Set (MonoidAlgebra R (Multiplicative ℤ))) ≤
        RingHom.ker (augmentation R (Multiplicative ℤ)) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr gen.2)
    have h_all : ∀ z, z ∈ Ideal.span ({gen.1} : Set (MonoidAlgebra R (Multiplicative ℤ))) →
        ∀ hz : z ∈ RingHom.ker (augmentation R (Multiplicative ℤ)),
          (⟨z, hz⟩ : RingHom.ker (augmentation R (Multiplicative ℤ))) ∈
            Submodule.span (MonoidAlgebra R (Multiplicative ℤ)) (Set.range fun _ : Unit ↦ gen) := by
      intro z hz_mem
      induction hz_mem using Submodule.span_induction with
      | mem u hu =>
        rcases hu with rfl
        intro hz
        exact Submodule.subset_span ⟨(), rfl⟩
      | zero =>
        intro hz
        have h0 : (⟨0, hz⟩ : RingHom.ker (augmentation R (Multiplicative ℤ))) = 0 := rfl
        rw [h0]; exact Submodule.zero_mem _
      | add u v hu hv ihu ihv =>
        intro hz
        have hadd : (⟨u + v, hz⟩ : RingHom.ker (augmentation R (Multiplicative ℤ))) =
            ⟨u, hspan_sub hu⟩ + ⟨v, hspan_sub hv⟩ := rfl
        rw [hadd]
        exact Submodule.add_mem _ (ihu (hspan_sub hu)) (ihv (hspan_sub hv))
      | smul r u hu ihu =>
        intro hz
        have hsmul : (⟨r • u, hz⟩ : RingHom.ker (augmentation R (Multiplicative ℤ))) =
            r • ⟨u, hspan_sub hu⟩ := rfl
        rw [hsmul]
        exact Submodule.smul_mem _ r (ihu (hspan_sub hu))
    have hx_mem : x.1 ∈ Ideal.span ({gen.1} : Set (MonoidAlgebra R (Multiplicative ℤ))) := by
      have hker := ker_augmentation_eq_span_of_closure_eq_top R hclos
      rw [Set.image_singleton] at hker
      rw [← hker]
      exact x.2
    exact h_all x.1 hx_mem x.2

/-- The binary augmentation ideal `ker(ε : 𝔽₂[Multiplicative ℤ] → 𝔽₂)` is a free
`𝔽₂[Multiplicative ℤ]`-module. -/
theorem free_ker_augmentation_multiplicative_int :
    Module.Free (MonoidAlgebra (ZMod 2) (Multiplicative ℤ))
      (RingHom.ker (augmentation (ZMod 2) (Multiplicative ℤ))) :=
  Module.Free.of_basis (basisKerAugmentationMultiplicativeInt (ZMod 2))

/-- `Multiplicative (ℤ × ℤ)` is not a free group. -/
theorem not_isFreeGroup_z2 : ¬ IsFreeGroup (Multiplicative (ℤ × ℤ)) := by
  intro hfree
  have hcyc : IsCyclic (Multiplicative (ℤ × ℤ)) := IsFreeGroup.isCyclic_of_isMulCommutative
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  obtain ⟨m, hm⟩ := hg (Multiplicative.ofAdd (1, 0))
  obtain ⟨n, hn⟩ := hg (Multiplicative.ofAdd (0, 1))
  have hm' := congrArg Multiplicative.toAdd hm
  have hn' := congrArg Multiplicative.toAdd hn
  simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at hm' hn'
  have hm_prod := congrArg Prod.fst hm'
  have hm_snd := congrArg Prod.snd hm'
  have hn_fst := congrArg Prod.fst hn'
  have hn_snd := congrArg Prod.snd hn'
  have hm0 : m ≠ 0 := fun h0 ↦ by simp [h0] at hm_prod
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hn_snd
  have hg2 : g.toAdd.2 = 0 := (mul_eq_zero.mp hm_snd).resolve_left hm0
  have hg1 : g.toAdd.1 = 0 := (mul_eq_zero.mp hn_fst).resolve_left hn0
  simp [hg1] at hm_prod

/-- The binary augmentation ideal of `Multiplicative (ℤ × ℤ)` is not projective over
`𝔽₂[Multiplicative (ℤ × ℤ)]`. -/
theorem not_projective_ker_augmentation_z2 :
    ¬ Module.Projective (MonoidAlgebra (ZMod 2) (Multiplicative (ℤ × ℤ)))
      (RingHom.ker (augmentation (ZMod 2) (Multiplicative (ℤ × ℤ)))) := by
  intro hproj
  let S : Finset (Multiplicative (ℤ × ℤ)) :=
    {Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)), Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))}
  have hfg : Group.FG (Multiplicative (ℤ × ℤ)) := by
    refine Group.fg_iff'.mpr ⟨2, S, ?_, ?_⟩
    · decide
    · rw [eq_top_iff]; rintro g _
      rw [← ofAdd_toAdd g]
      have h10 : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ∈ Subgroup.closure (S : Set _) :=
        Subgroup.subset_closure (by simp [S])
      have h01 : Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ∈ Subgroup.closure (S : Set _) :=
        Subgroup.subset_closure (by simp [S])
      have hmul : Multiplicative.ofAdd g.toAdd =
          Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ g.toAdd.1 *
            Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ g.toAdd.2 := by
        apply Multiplicative.toAdd.injective
        ext <;> simp
      rw [hmul]
      exact mul_mem (zpow_mem h10 g.toAdd.1) (zpow_mem h01 g.toAdd.2)
  have htf : IsMulTorsionFree (Multiplicative (ℤ × ℤ)) := by
    refine ⟨fun n hn x y _ hxy ↦ ?_⟩
    have hxy' : n • x.toAdd = n • y.toAdd := by
      simpa using congrArg Multiplicative.toAdd hxy
    apply Multiplicative.toAdd.injective
    ext
    · have h1 : (n : ℤ) * x.toAdd.1 = (n : ℤ) * y.toAdd.1 := by
        simpa [nsmul_eq_mul] using congrArg Prod.fst hxy'
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) h1
    · have h2 : (n : ℤ) * x.toAdd.2 = (n : ℤ) * y.toAdd.2 := by
        simpa [nsmul_eq_mul] using congrArg Prod.snd hxy'
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) h2
  exact not_isFreeGroup_z2 (isFreeGroup_of_fg_torsionFree_projective_ker_augmentation _ hproj)

/-- The cyclic group `Multiplicative (ZMod 2)` of order two is not a free group. -/
theorem not_isFreeGroup_zmodTwo : ¬ IsFreeGroup (Multiplicative (ZMod 2)) := by
  intro hfree
  let e := (IsFreeGroup.mulEquiv (Multiplicative (ZMod 2))).symm
  have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective; decide
  have he2 : (e (Multiplicative.ofAdd (1 : ZMod 2))) ^ 2 = 1 := by
    rw [← map_pow, h2, map_one]
  have he1 : e (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := sq_eq_one.mp he2
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := e.injective (he1.trans (map_one e).symm)
  exact one_ne_zero (congrArg Multiplicative.toAdd h1)

/-- Standard symmetric generating set `{a, b}` of the infinite dihedral group
`Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))`. -/
def infiniteDihedralSymmGen :
    Set (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
  {Monoid.Coprod.inl (.ofAdd 1), Monoid.Coprod.inr (.ofAdd 1)}

private def reflOneEquiv : Equiv.Perm ℤ :=
  { toFun := fun n ↦ 1 - n, invFun := fun n ↦ 1 - n,
    left_inv := fun n ↦ by dsimp only; omega, right_inv := fun n ↦ by dsimp only; omega }

private theorem reflOneEquiv_apply (n : ℤ) : reflOneEquiv n = 1 - n := rfl

private noncomputable def infiniteDihedralPermHom :
    Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) →* Equiv.Perm ℤ :=
  Monoid.Coprod.lift
    { toFun := fun x ↦ if x.toAdd = 0 then 1 else Equiv.neg ℤ
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        obtain hx | hx := zmodTwo_eq_zero_or_one x.toAdd <;>
          obtain hy | hy := zmodTwo_eq_zero_or_one y.toAdd <;>
          ext n <;> simp [hx, hy, h11] }
    { toFun := fun y ↦ if y.toAdd = 0 then 1 else reflOneEquiv
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        obtain hx | hx := zmodTwo_eq_zero_or_one x.toAdd <;>
          obtain hy | hy := zmodTwo_eq_zero_or_one y.toAdd
        · ext n; simp [hx, hy]
        · ext n; simp [hx, hy]
        · ext n; simp [hx, hy]
        · ext n; simp [hx, hy, h11, reflOneEquiv_apply] }

/-- The infinite dihedral group `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))`
is finitely generated and admits a proper almost-invariant cut, yet is neither torsion-free nor
free. -/
theorem exists_properAlmostInvariant_infiniteDihedral :
    Group.FG (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) ∧
    (∃ A : Set (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))),
      IsProperAlmostInvariant infiniteDihedralSymmGen A) ∧
    ¬ IsMulTorsionFree (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) ∧
    ¬ IsFreeGroup (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) := by
  classical
  let D := Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  let a : D := Monoid.Coprod.inl (.ofAdd 1)
  let b : D := Monoid.Coprod.inr (.ofAdd 1)
  have ha2 : a * a = 1 := by
    dsimp only [a]; rw [← map_mul]
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
      apply Multiplicative.toAdd.injective; decide
    rw [h1, map_one]
  have hb2 : b * b = 1 := by
    dsimp only [b]; rw [← map_mul]
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
      apply Multiplicative.toAdd.injective; decide
    rw [h1, map_one]
  have ha_ne : a ≠ 1 := by
    intro h1
    have hfst := congrArg (Monoid.Coprod.fst : D →* Multiplicative (ZMod 2)) h1
    simp only [a, Monoid.Coprod.fst_apply_inl, map_one] at hfst
    exact one_ne_zero (congrArg Multiplicative.toAdd hfst)
  have hfg : Group.FG D := (fg_coprod_iff _ _).mpr ⟨inferInstance, inferInstance⟩
  have hnot_tf : ¬ IsMulTorsionFree D := by
    intro htf
    exact ha_ne (sq_eq_one.mp (by rw [pow_two, ha2]))
  have hnot_free : ¬ IsFreeGroup D := by
    intro hfree
    let e := (IsFreeGroup.mulEquiv D).symm
    have he2 : (e a) ^ 2 = 1 := by rw [← map_pow, pow_two, ha2, map_one]
    exact ha_ne (e.injective ((sq_eq_one.mp he2).trans (map_one e).symm))
  let ψ := infiniteDihedralPermHom
  have hψa : ∀ n : ℤ, ψ a n = -n := fun n ↦ by
    simp [ψ, a, infiniteDihedralPermHom]
  have hψb : ∀ n : ℤ, ψ b n = 1 - n := fun n ↦ by
    simp [ψ, b, infiniteDihedralPermHom, reflOneEquiv_apply]
  have hψba : ∀ n : ℤ, ψ (b * a) n = n + 1 := fun n ↦ by
    rw [map_mul, Equiv.Perm.mul_apply, hψa, hψb]; omega
  have hψab : ∀ n : ℤ, ψ (a * b) n = n - 1 := fun n ↦ by
    rw [map_mul, Equiv.Perm.mul_apply, hψb, hψa]; omega
  have hψba_pow : ∀ k : ℕ, ∀ n : ℤ, ψ ((b * a) ^ k) n = n + k := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [pow_succ, map_mul, Equiv.Perm.mul_apply, hψba, ih]; omega
  have hψab_pow : ∀ k : ℕ, ∀ n : ℤ, ψ ((a * b) ^ k) n = n - k := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [pow_succ, map_mul, Equiv.Perm.mul_apply, hψab, ih]; omega
  have h_affine : ∀ g : D, (∀ n : ℤ, ψ g n = ψ g 0 + n) ∨ (∀ n : ℤ, ψ g n = ψ g 0 - n) := by
    intro g
    refine Monoid.Coprod.induction_on g (fun x ↦ ?_) (fun y ↦ ?_) (fun g₁ g₂ h₁ h₂ ↦ ?_)
    · obtain hx | hx := zmodTwo_eq_zero_or_one x.toAdd
      · have hx1 : x = 1 := Multiplicative.toAdd.injective hx
        left; intro n; simp [hx1]
      · have hxa : Monoid.Coprod.inl x = a :=
          congrArg Monoid.Coprod.inl (Multiplicative.toAdd.injective hx)
        right; intro n; rw [hxa, hψa, hψa]; omega
    · obtain hy | hy := zmodTwo_eq_zero_or_one y.toAdd
      · have hy1 : y = 1 := Multiplicative.toAdd.injective hy
        left; intro n; simp [hy1]
      · have hyb : Monoid.Coprod.inr y = b :=
          congrArg Monoid.Coprod.inr (Multiplicative.toAdd.injective hy)
        right; intro n; rw [hyb, hψb, hψb]; omega
    · rcases h₁ with h₁p | h₁m <;> rcases h₂ with h₂p | h₂m
      · left; intro n
        rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h₁p (ψ g₂ n), h₁p (ψ g₂ 0),
          h₂p n]
        omega
      · right; intro n
        rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h₁p (ψ g₂ n), h₁p (ψ g₂ 0),
          h₂m n]
        omega
      · right; intro n
        rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h₁m (ψ g₂ n), h₁m (ψ g₂ 0),
          h₂p n]
        omega
      · left; intro n
        rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h₁m (ψ g₂ n), h₁m (ψ g₂ 0),
          h₂m n]
        omega
  have h_ba_flip : ∀ m : ℕ, b * (a * b) ^ m = (b * a) ^ m * b := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc ((b * a) ^ m), pow_succ, mul_assoc]
      simp only [mul_assoc]
  have h_ab_flip : ∀ m : ℕ, a * (b * a) ^ m = (a * b) ^ m * a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc ((a * b) ^ m), pow_succ, mul_assoc]
      simp only [mul_assoc]
  have hclos : Submonoid.closure infiniteDihedralSymmGen = ⊤ := by
    rw [eq_top_iff]; intro g _
    refine Monoid.Coprod.induction_on g (fun x ↦ ?_) (fun y ↦ ?_) (fun _ _ h₁ h₂ ↦ mul_mem h₁ h₂)
    · obtain hx | hx := zmodTwo_eq_zero_or_one x.toAdd
      · have hx1 : x = 1 := Multiplicative.toAdd.injective hx
        rw [hx1, map_one]; exact one_mem _
      · have hxa : Monoid.Coprod.inl x = a :=
          congrArg Monoid.Coprod.inl (Multiplicative.toAdd.injective hx)
        rw [hxa]; exact Submonoid.subset_closure (Or.inl rfl)
    · obtain hy | hy := zmodTwo_eq_zero_or_one y.toAdd
      · have hy1 : y = 1 := Multiplicative.toAdd.injective hy
        rw [hy1, map_one]; exact one_mem _
      · have hyb : Monoid.Coprod.inr y = b :=
          congrArg Monoid.Coprod.inr (Multiplicative.toAdd.injective hy)
        rw [hyb]; exact Submonoid.subset_closure (Or.inr rfl)
  have h_form : ∀ g : D,
      ∃ k : ℕ, g = (a * b) ^ k ∨ g = (a * b) ^ k * a ∨ g = (b * a) ^ k ∨ g = (b * a) ^ k * b := by
    intro g
    induction g using Submonoid.induction_of_closure_eq_top_left hclos with
    | one => exact ⟨0, Or.inl (by simp)⟩
    | mul_left s hs x ih =>
      have hs' : s = a ∨ s = b := hs
      rcases ih with ⟨k, rfl | rfl | rfl | rfl⟩ <;> rcases hs' with rfl | rfl
      · cases k with
        | zero => exact ⟨0, Or.inr (.inl (by simp))⟩
        | succ m =>
          refine ⟨m, Or.inr (.inr (.inr ?_))⟩
          rw [pow_succ', ← mul_assoc, ← mul_assoc a, ha2, one_mul, h_ba_flip]
      · exact ⟨k, Or.inr (.inr (.inr (h_ba_flip k)))⟩
      · cases k with
        | zero => exact ⟨0, Or.inl (by simpa using ha2)⟩
        | succ m =>
          refine ⟨m + 1, Or.inr (.inr (.inl ?_))⟩
          rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc a, ha2, one_mul, h_ba_flip,
            mul_assoc, ← pow_succ]
      · refine ⟨k + 1, Or.inr (.inr (.inl ?_))⟩
        rw [← mul_assoc, h_ba_flip, mul_assoc, ← pow_succ]
      · exact ⟨k, Or.inr (.inl (h_ab_flip k))⟩
      · cases k with
        | zero => exact ⟨0, Or.inr (.inr (.inr (by simp)))⟩
        | succ m =>
          refine ⟨m, Or.inr (.inl ?_)⟩
          rw [pow_succ', ← mul_assoc, ← mul_assoc b, hb2, one_mul, h_ab_flip]
      · refine ⟨k + 1, Or.inl ?_⟩
        rw [← mul_assoc, h_ab_flip, mul_assoc, ← pow_succ]
      · cases k with
        | zero => exact ⟨0, Or.inl (by simpa using hb2)⟩
        | succ m =>
          refine ⟨m + 1, Or.inl ?_⟩
          rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc b, hb2, one_mul, h_ab_flip,
            mul_assoc, ← pow_succ]
  let A : Set D := {g : D | 0 < ψ g 0}
  refine ⟨hfg, ⟨A, ?_⟩, hnot_tf, hnot_free⟩
  rw [isProperAlmostInvariant_iff, isProperCut_iff, isAlmostInvariant_iff]
  refine ⟨?_, ?_, ?_⟩
  · let B : Finset (D × D) := ({1, a, b, b * a} : Finset D) ×ˢ ({a, b} : Finset D)
    have hsub : cutBoundary infiniteDihedralSymmGen A ⊆ (B : Set (D × D)) := by
      rintro ⟨g, s⟩ hgs
      rw [mem_cutBoundary_iff] at hgs
      rcases hgs with ⟨hs, hdiff⟩
      have hs_ab : s = a ∨ s = b := by simpa [infiniteDihedralSymmGen] using hs
      have hne_s : s = b := by
        rcases hs_ab with rfl | rfl
        · exfalso
          have hga : ψ (g * a) 0 = ψ g 0 := by rw [map_mul, Equiv.Perm.mul_apply, hψa 0, neg_zero]
          rcases hdiff with ⟨hgA, hgaA⟩ | ⟨hgA, hgaA⟩
          · change 0 < ψ g 0 at hgA
            change ¬ 0 < ψ (g * a) 0 at hgaA
            omega
          · change ¬ 0 < ψ g 0 at hgA
            change 0 < ψ (g * a) 0 at hgaA
            omega
        · rfl
      subst hne_s
      have h01 : ψ g 0 = 0 ∨ ψ g 0 = 1 := by
        have hgb : ψ (g * b) 0 = ψ g 1 := by
          rw [map_mul, Equiv.Perm.mul_apply, hψb 0, sub_zero]
        have hstep1 : ψ g 1 = ψ g 0 + 1 ∨ ψ g 1 = ψ g 0 - 1 := by
          rcases h_affine g with hp | hm
          · exact .inl (hp 1)
          · exact .inr (hm 1)
        rcases hdiff with ⟨hgA, hgbA⟩ | ⟨hgA, hgbA⟩
        · change 0 < ψ g 0 at hgA
          change ¬ 0 < ψ (g * b) 0 at hgbA
          rw [hgb] at hgbA; omega
        · change ¬ 0 < ψ g 0 at hgA
          change 0 < ψ (g * b) 0 at hgbA
          rw [hgb] at hgbA; omega
      have hg_mem : g ∈ ({1, a, b, b * a} : Finset D) := by
        obtain ⟨k, rfl | rfl | rfl | rfl⟩ := h_form g
        · have hval : ψ ((a * b) ^ k) 0 = -(k : ℤ) := by rw [hψab_pow]; omega
          have hk0 : k = 0 := by omega
          simp [hk0]
        · have hval : ψ ((a * b) ^ k * a) 0 = -(k : ℤ) := by
            rw [map_mul, Equiv.Perm.mul_apply, hψa 0, neg_zero, hψab_pow]; omega
          have hk0 : k = 0 := by omega
          simp [hk0]
        · have hval : ψ ((b * a) ^ k) 0 = k := by rw [hψba_pow]; omega
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp
        · have hval : ψ ((b * a) ^ k * b) 0 = 1 + k := by
            rw [map_mul, Equiv.Perm.mul_apply, hψb 0, sub_zero, hψba_pow]
          have hk0 : k = 0 := by omega
          simp [hk0]
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hg_mem, by simp⟩)
    exact B.finite_toSet.subset hsub
  · refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ (b * a) ^ (k + 1))
        fun m n hmn ↦ ?_).mono ?_
    · have hval := congrArg (fun g : D ↦ ψ g 0) hmn
      simp only [hψba_pow] at hval
      omega
    · rintro _ ⟨k, rfl⟩
      change 0 < ψ ((b * a) ^ (k + 1)) 0
      rw [hψba_pow]; omega
  · refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ (a * b) ^ k)
        fun m n hmn ↦ ?_).mono ?_
    · have hval := congrArg (fun g : D ↦ ψ g 0) hmn
      simp only [hψab_pow] at hval
      omega
    · rintro _ ⟨k, rfl⟩
      change ¬ 0 < ψ ((a * b) ^ k) 0
      rw [hψab_pow]; omega

end Examples

end Group
end
