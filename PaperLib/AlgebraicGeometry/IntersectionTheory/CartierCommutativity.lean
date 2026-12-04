module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FinitePushforward
public import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierIntersection
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Iwasawa.Char.Divisor

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierProjection
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.Intersection
import TauCeti.RingTheory.OrderOfVanishing
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Local and Global Surface Intersection Symmetry and Fulton's Commutativity

Following Fulton's *Intersection Theory* (§2.4), this module proves local intersection symmetry on
two-dimensional regular local rings, global surface intersection symmetry for effective Cartier
divisors meeting properly on two-dimensional regular integral schemes, commutativity of the Chow
first Chern class operators `LineBundleClass.chernOneCap`, and canonical twisting line-bundle class
and degree computations on `ℙ¹_κ`:
1. Local symmetry on two-dimensional regular local rings
   (`length_quotient_span_pair_lt_top_of_forall_height_eq_one`,
   `charDivisor_sum_ord_eq_length_quotient_span_pair`, `charDivisor_sum_ord_comm`).
2. Global surface symmetry and commutativity of `LineBundleClass.chernOneCap`
   (`subschemeCycle_sup_mem_cyclesOfDimension_zero`,
   `intersectCycle_inv_mk_subschemeCycle_eq_sup`,
   `intersectCycle_inv_mk_subschemeCycle_comm`, `chernOneCap_comm`).
3. Canonical twisting line-bundle classes, degrees, and nontriviality on `projectiveLine κ`
   (`ProjectiveLine.twistingLineBundleClass`,
   `ProjectiveLine.curveDegree_chernOneCap_twistingLineBundleClass`,
   `ProjectiveLine.nontrivial_chowGroup_zero`, `ProjectiveLine.nontrivial_projectiveLine`).

## Main declarations

All public declarations live in `PaperLib.AlgebraicGeometry.IntersectionTheory`:

* `charDivisor_apply_quotient_span_singleton`
* `length_quotient_span_pair_lt_top_of_forall_height_eq_one`
* `charDivisor_sum_ord_eq_length_quotient_span_pair`
* `charDivisor_sum_ord_comm`
* `subschemeCycle_sup_mem_cyclesOfDimension_zero`
* `intersectCycle_inv_mk_subschemeCycle_eq_sup`
* `intersectCycle_inv_mk_subschemeCycle_comm`
* `chernOneCap_comm`
* `ProjectiveLine.twistingLineBundleClass`
* `ProjectiveLine.twistingLineBundleClass_def`
* `ProjectiveLine.eulerDegree_twistingLineBundleClass`
* `ProjectiveLine.curveDegree_chernOneCap_twistingLineBundleClass`
* `ProjectiveLine.nontrivial_chowGroup_zero`
* `ProjectiveLine.nontrivial_projectiveLine`
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace PaperLib.AlgebraicGeometry.IntersectionTheory

/-! ### Local Intersection Symmetry on Two-Dimensional Regular Local Rings -/

section LocalSurfaceSymmetry

/-- For a nonzero element `f` of a Noetherian integral domain `R` and a height-one prime `p`,
`charDivisor R (R ⧸ Ideal.span {f}) p = Ring.ord (Localization.AtPrime p.asIdeal) f`. -/
theorem charDivisor_apply_quotient_span_singleton {R : Type*} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] {f : R} (hf : f ≠ 0) (p : PrimeSpectrum R)
    (hp : p.asIdeal.height = 1) :
    (TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {f}) p : ℕ∞) =
      Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ f) := by
  have htor := Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
    (mem_nonZeroDivisors_of_ne_zero hf)
  rw [TauCeti.Iwasawa.coe_charDivisor_apply htor hp, Ring.ord]
  have := IsLocalization.linearMap_compatibleSMul p.asIdeal.primeCompl
    (Localization.AtPrime p.asIdeal)
  let e := (IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
    ((Ideal.span {f}).toLocalizedQuotient' (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl
      (Algebra.linearMap R (Localization.AtPrime p.asIdeal)))
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (R ⧸ Ideal.span {f}))).restrictScalars
    (Localization.AtPrime p.asIdeal)
  rw [← e.length_eq, Ideal.localized'_eq_map, Ideal.map_span, Set.image_singleton]

private lemma charDivisor_sum_ord_eq_length_aux {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 2) {f g : R} (hf0 : f ≠ 0)
    (hcop : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 → ¬ (f ∈ p.asIdeal ∧ g ∈ p.asIdeal)) :
    Module.length R (R ⧸ Ideal.span {f, g}) < ⊤ ∧
      ((TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {f})).sum fun p e ↦
          (e : ℕ∞) * Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal g)) =
        Module.length R (R ⧸ Ideal.span {f, g}) := by
  have : UniqueFactorizationMonoid R := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hd.le
  revert hf0 hcop
  refine UniqueFactorizationMonoid.induction_on_prime f (fun h ↦ (h rfl).elim) (fun u hu _ _ ↦ ?_)
    (fun a p ha0 hp ih _ hcop ↦ ?_)
  · have htop : Ideal.span {u, g} = ⊤ := by
      rw [Ideal.span_insert u ({g} : Set R), Ideal.span_singleton_eq_top.mpr hu, top_sup_eq]
    have : Subsingleton (R ⧸ Ideal.span {u}) :=
      Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
    have : Subsingleton (R ⧸ Ideal.span {u, g}) := Submodule.Quotient.subsingleton_iff.mpr htop
    simp [TauCeti.Iwasawa.charDivisor_of_subsingleton]
  · have hp_prime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    have hp_nd : p ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hp.ne_zero
    have ha_nd : a ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero ha0
    have hp_ht : (Ideal.span {p}).height = 1 :=
      Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hp_nd hp.not_isUnit
    have hgp : g ∉ Ideal.span {p} := fun hgp ↦
      hcop ⟨Ideal.span {p}, hp_prime⟩ hp_ht ⟨Ideal.mem_span_singleton.mpr ⟨a, rfl⟩, hgp⟩
    obtain ⟨hlen_a, hsum_a⟩ := ih ha0 fun q hq ⟨haq, hgq⟩ ↦
      hcop q hq ⟨q.asIdeal.mul_mem_left p haq, hgq⟩
    have hlen_p : Module.length R (R ⧸ Ideal.span {p, g}) < ⊤ :=
      lt_top_iff_ne_top.mpr (Module.length_ne_top_iff.mpr
        (TauCeti.isFiniteLength_quotient_span_pair_of_prime hd hp_nd hp_prime hgp))
    have hp_nzd_g : Ideal.Quotient.mk (Ideal.span {g}) p ∈
        nonZeroDivisors (R ⧸ Ideal.span {g}) := mem_nonZeroDivisors_iff_right.mpr fun y hy ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
      obtain ⟨c, hc⟩ := hy
      have hcg : g * c ∈ Ideal.span {p} :=
        Ideal.mem_span_singleton.mpr ⟨r, by linear_combination -hc⟩
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp ((hp_prime.mem_or_mem hcg).resolve_left hgp)
      have hrd : r = g * d := mul_left_cancel₀ hp.ne_zero (by linear_combination hc)
      rw [hrd, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨d, rfl⟩
    have hadd_len : Module.length R (R ⧸ Ideal.span {p * a, g}) =
        Module.length R (R ⧸ Ideal.span {p, g}) + Module.length R (R ⧸ Ideal.span {a, g}) := by
      rw [TauCeti.length_quotient_span_pair_comm (p * a) g,
        TauCeti.length_quotient_span_pair_comm p g, TauCeti.length_quotient_span_pair_comm a g,
        mul_comm p a, TauCeti.length_quotient_span_pair_mul_eq_add_of_mem_nonZeroDivisors hp_nzd_g,
        add_comm]
    refine ⟨by rw [hadd_len]; exact ENat.add_lt_top.mpr ⟨hlen_p, hlen_a⟩, ?_⟩
    rw [TauCeti.Iwasawa.charDivisor_quotient_span_singleton_mul hp_nd ha_nd,
      TauCeti.Iwasawa.charDivisor_quotient_of_height_eq_one hp_ht,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul]),
      Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul,
      TauCeti.ord_eq_length_quotient_span_pair p g, hsum_a, hadd_len]

/-- In a two-dimensional regular local ring `(R, 𝔪)`, two elements `f, g` with `f ≠ 0` sharing no
common height-one prime divisor generate a quotient `R ⧸ (f, g)` of finite length (`< ⊤`). -/
theorem length_quotient_span_pair_lt_top_of_forall_height_eq_one {R : Type*}
    [CommRing R] [IsRegularLocalRing R] (hd : ringKrullDim R = 2) {f g : R} (hf0 : f ≠ 0)
    (hcop : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 → ¬ (f ∈ p.asIdeal ∧ g ∈ p.asIdeal)) :
    Module.length R (R ⧸ Ideal.span {f, g}) < ⊤ :=
  (charDivisor_sum_ord_eq_length_aux hd hf0 hcop).1

/-- **Local intersection symmetry on two-dimensional regular local rings.** Let `(R, 𝔪)` be a
two-dimensional regular local ring and let `f, g` be nonzero elements sharing no common height-one
prime divisor. Both weighted height-one divisor sums of quotient orders equal the finite local
intersection length `Module.length R (R ⧸ Ideal.span {f, g}) < ⊤`. -/
theorem charDivisor_sum_ord_eq_length_quotient_span_pair {R : Type*}
    [CommRing R] [IsRegularLocalRing R] (hd : ringKrullDim R = 2) {f g : R}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hcop : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 → ¬ (f ∈ p.asIdeal ∧ g ∈ p.asIdeal)) :
    Module.length R (R ⧸ Ideal.span {f, g}) < ⊤ ∧
      ((TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {f})).sum fun p e ↦
          (e : ℕ∞) * Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal g)) =
        Module.length R (R ⧸ Ideal.span {f, g}) ∧
      ((TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {g})).sum fun q e ↦
          (e : ℕ∞) * Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal f)) =
        Module.length R (R ⧸ Ideal.span {f, g}) := by
  obtain ⟨hlen, hsum_fg⟩ := charDivisor_sum_ord_eq_length_aux hd hf0 hcop
  obtain ⟨-, hsum_gf⟩ := charDivisor_sum_ord_eq_length_aux hd hg0
    fun q hq ⟨hgq, hfq⟩ ↦ hcop q hq ⟨hfq, hgq⟩
  rw [TauCeti.length_quotient_span_pair_comm g f] at hsum_gf
  exact ⟨hlen, hsum_fg, hsum_gf⟩

/-- Symmetry of the height-one weighted order sums in `ℕ` on a two-dimensional regular local
ring. -/
theorem charDivisor_sum_ord_comm {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 2) {f g : R} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hcop : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 → ¬ (f ∈ p.asIdeal ∧ g ∈ p.asIdeal)) :
    ((TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {f})).sum fun p e ↦
        e * (Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal g)).toNat) =
      (Module.length R (R ⧸ Ideal.span {f, g})).toNat ∧
    ((TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {f})).sum fun p e ↦
        e * (Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal g)).toNat) =
      ((TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {g})).sum fun q e ↦
        e * (Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal f)).toNat) := by
  obtain ⟨hlen, h1, h2⟩ := charDivisor_sum_ord_eq_length_quotient_span_pair hd hf0 hg0 hcop
  have htoNat (φ ψ : R)
      (hsum : ((TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {φ})).sum fun p e ↦
        (e : ℕ∞) * Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal ψ)) =
        Module.length R (R ⧸ Ideal.span {f, g})) :
      ((TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {φ})).sum fun p e ↦
        e * (Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal ψ)).toNat) =
        (Module.length R (R ⧸ Ideal.span {f, g})).toNat := by
    apply ENat.natCast_inj.mp
    rw [ENat.natCast_toNat hlen.ne, ← hsum, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have he0 : (TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {φ}) p : ℕ∞) ≠ 0 := by
      exact_mod_cast Finsupp.mem_support_iff.mp hp
    have hp_le := Finset.single_le_sum (f := fun q ↦
      (TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {φ}) q : ℕ∞) *
        Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal ψ)) (fun _ _ ↦ zero_le) hp
    have hp_lt : (TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {φ}) p : ℕ∞) *
        Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal ψ) < ⊤ := by
      have hsum' : ∑ q ∈ (TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {φ})).support,
          (TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {φ}) q : ℕ∞) *
            Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal ψ) =
          Module.length R (R ⧸ Ideal.span {f, g}) := hsum
      rw [hsum'] at hp_le; exact lt_of_le_of_lt hp_le hlen
    have hord_ne : Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal ψ) ≠ ⊤ := fun htop ↦ by
      rw [htop, ENat.mul_top he0] at hp_lt; exact lt_irrefl ⊤ hp_lt
    rw [Nat.cast_mul, ENat.natCast_toNat hord_ne]
  exact ⟨htoNat f g h1, (htoNat f g h1).trans (htoNat g f h2).symm⟩

end LocalSurfaceSymmetry

section GlobalSurfaceHelpers

private noncomputable abbrev closureSubscheme (X : Scheme.{u}) (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩

private lemma height_eq_of_coheight_eq (κ : Type u) [Field κ] {W : Scheme.{u}}
    [IrreducibleSpace W] [W.Over (Spec (.of κ))] [LocallyOfFiniteType (W ↘ Spec (.of κ))]
    {d c m : ℕ}
    (hdim : topologicalKrullDim W = d) {w : W} (hw : coheight w = c) (hcm : c + m = d) :
    height w = m := by
  have h := coheight_add_height_eq_topologicalKrullDim κ w
  rw [hdim, hw] at h
  have h' : (c : ℕ∞) + height w = (d : ℕ∞) := WithBot.coe_inj.mp h
  cases hht : height w with
  | top => simp [hht] at h'
  | coe r =>
    rw [hht] at h'; have hr : c + r = d := by exact_mod_cast h'
    exact congrArg Nat.cast (by omega)

private lemma ord_congr_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (a : A) :
    Ring.ord A a = Ring.ord B (e a) := by
  rw [Ring.ord, Ring.ord]
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f := Ideal.quotientEquiv (Ideal.span {a}) (Ideal.span {e a}) e
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  let lmap : (A ⧸ Ideal.span {a}) →ₛₗ[e.toRingHom] (B ⧸ Ideal.span {e a}) :=
    { toFun := f, map_add' := f.map_add,
      map_smul' := fun r x ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        change f (Ideal.Quotient.mk _ (r * x)) =
          Ideal.Quotient.mk _ (e r) * f (Ideal.Quotient.mk _ x)
        rw [map_mul, map_mul]; rfl }
  exact LinearMap.length_eq_of_bijective lmap f.bijective

private lemma comap_stalkSpecializes_fromSpecStalk {W : Scheme.{u}} (w : W)
    (q : PrimeSpectrum (W.presheaf.stalk w)) :
    ∃ h : W.fromSpecStalk w q ⤳ w,
      (maximalIdeal (W.presheaf.stalk (W.fromSpecStalk w q))).comap
        (W.presheaf.stalkSpecializes h).hom = q.asIdeal := by
  have hspec : W.fromSpecStalk w q ⤳ w :=
    ((IsLocalRing.specializes_closedPoint q).map (W.fromSpecStalk w).continuous).trans
      (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
  refine ⟨hspec, ?_⟩
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top w)
  have hqU : W.fromSpecStalk w q ∈ U := hspec.mem_open U.isOpen hwU
  let _ := W.presheaf.algebra_section_stalk ⟨w, hwU⟩
  let _ := W.presheaf.algebra_section_stalk ⟨W.fromSpecStalk w q, hqU⟩
  have := hU.isLocalization_stalk ⟨w, hwU⟩
  have := hU.isLocalization_stalk ⟨W.fromSpecStalk w q, hqU⟩
  rw [← IsLocalization.map_under (hU.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl
      (W.presheaf.stalk w) ((maximalIdeal _).comap (W.presheaf.stalkSpecializes hspec).hom),
    ← IsLocalization.map_under (hU.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl
      (W.presheaf.stalk w) q.asIdeal]
  congr 1
  change Ideal.comap (W.presheaf.germ U w hwU).hom _ =
    Ideal.comap (W.presheaf.germ U w hwU).hom q.asIdeal
  rw [TauCeti.AlgebraicGeometry.Scheme.comap_germ_comap_stalkSpecializes_maximalIdeal hU hwU hspec,
    show hU.primeIdealOf ⟨W.fromSpecStalk w q, hqU⟩ = Spec.map (W.presheaf.germ U w hwU) q from
      hU.fromSpec.isOpenEmbedding.injective ((hU.fromSpec_primeIdealOf _).trans
        (congrArg (fun φ : Spec (W.presheaf.stalk w) ⟶ W ↦ φ q)
          (hU.fromSpecStalk_eq_fromSpecStalk hwU)).symm)]
  rfl

private lemma fromSpecStalk_comap_stalkSpecializes {W : Scheme.{u}} {η w : W} (h : η ⤳ w) :
    W.fromSpecStalk w ⟨(maximalIdeal (W.presheaf.stalk η)).comap
      (W.presheaf.stalkSpecializes h).hom, inferInstance⟩ = η := by
  obtain ⟨hspec, hq_eq⟩ := comap_stalkSpecializes_fromSpecStalk w
    ⟨(maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes h).hom, inferInstance⟩
  exact ((TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
      hspec h hq_eq.le).antisymm
    (TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
      h hspec hq_eq.ge)).eq

private lemma coeff_toWeilDivisor_eq_charDivisor {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W]
    {J : W.IdealSheafData} (hJ : J.IsEffectiveCartier) {U : W.affineOpens} {w : W} (hwU : w ∈ U.1)
    {b : Γ(W, U)} (hbU : J.ideal U = Ideal.span {b})
    (η : CodimensionOnePoint W) (hηw : (η : W) ⤳ w) :
    WeilDivisor.coeff (Scheme.CartierDivisor.toWeilDivisor hJ.toCartierDivisor) η =
      (TauCeti.Iwasawa.charDivisor (W.presheaf.stalk w)
        (W.presheaf.stalk w ⧸ Ideal.span {W.presheaf.germ U.1 w hwU b})
        ⟨(maximalIdeal (W.presheaf.stalk (η : W))).comap
          (W.presheaf.stalkSpecializes hηw).hom, inferInstance⟩ : ℤ) := by
  have hηU : (η : W) ∈ U.1 := hηw.mem_open U.1.isOpen hwU
  have : Nonempty U.1 := ⟨⟨w, hwU⟩⟩
  let fb : W.functionFieldˣ := Units.mk0 (W.germToFunctionField U.1 b)
    (hJ.germToFunctionField_ne_zero_of_ideal_eq_span hbU)
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord hJ.toCartierDivisor η hηU fb
    (hJ.toCartierDivisor_restrict_of_ideal_eq_span U hbU).symm]
  set bw : W.presheaf.stalk w := W.presheaf.germ U.1 w hwU b
  have hbw0 : bw ≠ 0 := fun h0 ↦ fb.ne_zero <| by
    have := W.algebraMap_germ_eq_germToFunctionField hwU b
    rw [show W.presheaf.germ U.1 w hwU b = bw from rfl, h0, map_zero] at this; exact this.symm
  set q : PrimeSpectrum (W.presheaf.stalk w) :=
    ⟨(maximalIdeal (W.presheaf.stalk (η : W))).comap (W.presheaf.stalkSpecializes hηw).hom,
      inferInstance⟩
  have hht : q.asIdeal.height = 1 := by
    have h1 := W.height_eq_ringKrullDim_fromSpecStalk w q
    rw [fromSpecStalk_comap_stalkSpecializes hηw, ringKrullDim_stalk_eq_coheight, η.2] at h1
    exact_mod_cast WithBot.coe_inj.mp h1
  let _ : Algebra (W.presheaf.stalk w) (W.presheaf.stalk (η : W)) :=
    (W.presheaf.stalkSpecializes hηw).hom.toAlgebra
  have : IsLocalization.AtPrime (W.presheaf.stalk (η : W)) q.asIdeal :=
    TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hηw
  let eLoc := IsLocalization.algEquiv q.asIdeal.primeCompl
    (Localization.AtPrime q.asIdeal) (W.presheaf.stalk (η : W))
  have heLoc : eLoc (algebraMap (W.presheaf.stalk w) (Localization.AtPrime q.asIdeal) bw) =
      W.presheaf.germ U.1 (η : W) hηU b :=
    (eLoc.commutes bw).trans
      (ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes W.presheaf hwU hηw) b)
  have hord_eq : Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap _ _ bw) =
      Ring.ord (W.presheaf.stalk (η : W)) (W.presheaf.germ U.1 (η : W) hηU b) := by
    rw [← heLoc]; exact ord_congr_ringEquiv eLoc.toRingEquiv _
  rw [show (fb : W.functionField) = algebraMap _ _ (W.presheaf.germ U.1 (η : W) hηU b) from
      (W.algebraMap_germ_eq_germToFunctionField hηU b).symm,
    Scheme.ord_algebraMap_stalk η.2, ← hord_eq,
    ← charDivisor_apply_quotient_span_singleton hbw0 q hht, ENat.toNat_natCast]

private lemma map_subschemeCycle_comap_vanishingIdeal_apply
    (κ : Type u) [Field κ] {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W]
    [W.Over (Spec (.of κ))] [LocallyOfFiniteType (W ↘ Spec (.of κ))]
    (hdim : topologicalKrullDim W = (2 : ℕ)) {I : W.IdealSheafData} (hI : I.IsEffectiveCartier)
    {U : W.affineOpens} {w : W} (hwU : w ∈ U.1) (hw2 : coheight w = 2)
    {a : Γ(W, U)} (haU : I.ideal U = Ideal.span {a})
    (η : CodimensionOnePoint W) (hηI : (η : W) ∉ (I.support : Set W))
    [Decidable ((η : W) ⤳ w)] :
    AlgebraicCycle.map (closureSubscheme W (η : W)).subschemeι height height
        (AlgebraicCycle.subschemeCycle (I.comap (closureSubscheme W (η : W)).subschemeι)) w =
      if h : (η : W) ⤳ w then
        (Ring.ord (W.presheaf.stalk w ⧸
            (maximalIdeal (W.presheaf.stalk (η : W))).comap (W.presheaf.stalkSpecializes h).hom)
          (Ideal.Quotient.mk _ (W.presheaf.germ U.1 w hwU a))).toNat
      else 0 := by
  set Vη := closureSubscheme W (η : W)
  have hIV := hI.comap_subschemeι_vanishingIdeal_closure_singleton hηI
  let _ : Vη.subscheme.Over (Spec (.of κ)) := ⟨Vη.subschemeι ≫ (W ↘ Spec (.of κ))⟩
  have : LocallyOfFiniteType (Vη.subscheme ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (Vη.subschemeι ≫ (W ↘ Spec (.of κ))))
  have hVη_dim : topologicalKrullDim Vη.subscheme = (1 : ℕ) := by
    have hgen := coheight_add_height_eq_topologicalKrullDim κ (genericPoint Vη.subscheme)
    have hht_gen : height (genericPoint Vη.subscheme) = (1 : ℕ) := by
      rw [← Scheme.Hom.height_apply_eq_height Vη.subschemeι,
        Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]
      exact height_eq_of_coheight_eq κ hdim η.2 rfl
    rw [coheight_eq_zero.mpr Scheme.isMax_genericPoint, hht_gen] at hgen
    simpa using hgen.symm
  by_cases hspec : (η : W) ⤳ w
  · rw [dite_eq_left hspec]
    obtain ⟨v, hv⟩ : w ∈ Set.range Vη.subschemeι := by
      rw [Vη.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
      exact specializes_iff_mem_closure.mp hspec
    have hvU : v ∈ Vη.subschemeι ⁻¹ᵁ U.1 := by change Vη.subschemeι v ∈ U.1; rwa [hv]
    let UV : Vη.subscheme.affineOpens := ⟨Vη.subschemeι ⁻¹ᵁ U.1, U.2.preimage Vη.subschemeι⟩
    have hidV : (I.comap Vη.subschemeι).ideal UV =
        Ideal.span {(Vη.subschemeι.app U.1).hom a} := by
      rw [I.ideal_comap_of_le Vη.subschemeι U UV le_rfl, haU, Ideal.map_span, Set.image_singleton]
      simp [Scheme.Hom.appLE, UV]
    have hv_coht : coheight v = 1 := by
      have hc := coheight_add_height_eq_topologicalKrullDim κ v
      rw [hVη_dim, ← Scheme.Hom.height_apply_eq_height Vη.subschemeι, hv,
        height_eq_of_coheight_eq κ hdim hw2 (m := 0) rfl] at hc
      have hc' : coheight v + 0 = 1 := WithBot.coe_inj.mp hc; simpa using hc'
    subst hv
    rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion Vη.subschemeι _ v]
    set Pη := (maximalIdeal (W.presheaf.stalk (η : W))).comap
      (W.presheaf.stalkSpecializes hspec).hom
    have hkerV : RingHom.ker (Vη.subschemeι.stalkMap v).hom = Pη := by
      rw [Scheme.IdealSheafData.ker_subschemeι_stalkMap Vη U.2 v hwU,
        Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes hwU hspec]
    let eV := (Ideal.quotEquivOfEq hkerV.symm).trans
      (RingHom.quotientKerEquivOfSurjective (Vη.subschemeι.stalkMap_surjective v))
    have heV_apply : eV (Ideal.Quotient.mk Pη (W.presheaf.germ U.1 (Vη.subschemeι v) hwU a)) =
        Vη.subscheme.presheaf.germ UV.1 v hvU ((Vη.subschemeι.app U.1).hom a) :=
      Scheme.Hom.germ_stalkMap_apply Vη.subschemeι U.1 v hwU a
    rw [ord_congr_ringEquiv eV, heV_apply]
    by_cases hvI : v ∈ ((I.comap Vη.subschemeι).support : Set Vη.subscheme)
    · obtain ⟨u, rfl⟩ : v ∈ Set.range (I.comap Vη.subschemeι).subschemeι := by
        rwa [(I.comap Vη.subschemeι).range_subschemeι]
      have hu0 : coheight u = 0 := by
        have h0 := (hIV.coheight_subschemeι_eq_one_iff u).mp hv_coht
        rw [ringKrullDim_stalk_eq_coheight] at h0; exact_mod_cast h0
      rw [AlgebraicCycle.subschemeCycle_apply_subschemeι,
        Scheme.geometricMultiplicity_of_coheight_eq_zero hu0,
        Scheme.IdealSheafData.length_stalk_subscheme_eq (I.comap Vη.subschemeι) UV.2 u hvU,
        hidV, Ideal.map_span, Set.image_singleton, Ring.ord]
    · rw [AlgebraicCycle.subschemeCycle_apply_of_notMem_support _ hvI,
        (TauCeti.Ring.ord_eq_zero_iff _).mpr
          (Scheme.IdealSheafData.isUnit_germ_of_notMem_support (U := UV) hvU hidV hvI),
        ENat.toNat_zero, Nat.cast_zero]
  · rw [dite_eq_right hspec]
    refine AlgebraicCycle.map_apply_eq_zero_of_notMem_range Vη.subschemeι _ _ _ fun hmem ↦ ?_
    rw [Vη.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
      at hmem
    exact hspec (specializes_iff_mem_closure.mpr hmem)

private lemma coheight_eq_two_of_mem_support_sup
    {W : Scheme.{u}} [IsIntegral W] (hdim : topologicalKrullDim W = (2 : ℕ))
    {I J : W.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hprop : ∀ η : CodimensionOnePoint W, ¬ ((η : W) ∈ (I.support : Set W) ∧
      (η : W) ∈ (J.support : Set W)))
    {w : W} (hw_supp : w ∈ ((I ⊔ J).support : Set W)) : coheight w = 2 := by
  have hwIJ : w ∈ (I.support : Set W) ∧ w ∈ (J.support : Set W) := by
    rwa [Scheme.IdealSheafData.support_sup] at hw_supp
  have hw_coht_ne0 : coheight w ≠ 0 := by
    rw [ne_eq, coheight_eq_zero]; intro hmax
    exact hI.genericPoint_notMem_support
      ((Specializes.antisymm (hmax (genericPoint_specializes w))
        (genericPoint_specializes w)).eq ▸ hwIJ.1)
  have hw_coht_ne1 : coheight w ≠ 1 := fun hc1 ↦ hprop ⟨w, hc1⟩ hwIJ
  have hw_coht_le : coheight w ≤ 2 := by
    have h := TauCeti.coheight_le_topologicalKrullDim w
    rw [hdim] at h; exact WithBot.coe_le_coe.mp h
  cases hc : coheight w with
  | top => rw [hc] at hw_coht_le; exact absurd hw_coht_le (by decide)
  | coe m =>
    rw [hc] at hw_coht_ne0 hw_coht_ne1 hw_coht_le
    have : m ≠ 0 := by exact_mod_cast hw_coht_ne0
    have : m ≠ 1 := by exact_mod_cast hw_coht_ne1
    have : m ≤ 2 := ENat.natCast_le_natCast.mp hw_coht_le
    exact congrArg Nat.cast (by omega : m = 2)

/-- When two effective Cartier ideal sheaves `I, J` on a two-dimensional integral Noetherian scheme
`W` locally of finite type over `Spec (.of κ)` meet properly, `[V(I ⊔ J)]_W` is a `0`-cycle. -/
theorem subschemeCycle_sup_mem_cyclesOfDimension_zero
    (κ : Type u) [Field κ]
    {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W]
    [W.Over (Spec (.of κ))] [LocallyOfFiniteType (W ↘ Spec (.of κ))]
    (hdim : topologicalKrullDim W = (2 : ℕ))
    {I J : W.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hprop : ∀ η : CodimensionOnePoint W, ¬ ((η : W) ∈ (I.support : Set W) ∧
      (η : W) ∈ (J.support : Set W))) :
    AlgebraicCycle.subschemeCycle (I ⊔ J) ∈ cyclesOfDimension W 0 :=
  mem_cyclesOfDimension_iff.mpr fun w hw ↦ mem_pointsOfDimension.mpr
    ⟨0, height_eq_of_coheight_eq κ hdim
      (coheight_eq_two_of_mem_support_sup hdim hI hprop (by
        by_contra hnot; exact hw (AlgebraicCycle.subschemeCycle_apply_of_notMem_support _ hnot)))
      rfl, rfl⟩

private lemma exists_common_span_singleton {W : Scheme.{u}} {I J : W.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (w : W) :
    ∃ (U : W.affineOpens) (_ : w ∈ U.1) (a b : Γ(W, U)),
      I.ideal U = Ideal.span {a} ∧ J.ideal U = Ideal.span {b} := by
  obtain ⟨U₁, hwU₁, a₁, -, hIa₁⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI w
  obtain ⟨U₂, hwU₂, b₂, -, hJb₂⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff J).mp hJ w
  obtain ⟨f, g, hfg, hwf⟩ := exists_basicOpen_le_affine_inter U₁.2 U₂.2 w ⟨hwU₁, hwU₂⟩
  let U : W.affineOpens := W.affineBasicOpen f
  let a : Γ(W, U) := (W.presheaf.map (homOfLE (W.basicOpen_le f)).op).hom a₁
  have hIa : I.ideal U = Ideal.span {a} := by
    rw [← I.map_ideal_basicOpen U₁ f, hIa₁, Ideal.map_span, Set.image_singleton]; rfl
  let b_g : Γ(W, (W.affineBasicOpen g).1) :=
    (W.presheaf.map (homOfLE (W.basicOpen_le g)).op).hom b₂
  have hJbg : J.ideal (W.affineBasicOpen g) = Ideal.span {b_g} := by
    rw [← J.map_ideal_basicOpen U₂ g, hJb₂, Ideal.map_span, Set.image_singleton]; rfl
  let φ : Γ(W, (W.affineBasicOpen g).1) →+* Γ(W, U) := (W.presheaf.map (eqToHom hfg).op).hom
  refine ⟨U, hwf, a, φ b_g, hIa, ?_⟩
  rw [← J.map_ideal' (U := U) (V := W.affineBasicOpen g) (eqToHom hfg).op, hJbg,
    Ideal.map_span, Set.image_singleton]; rfl

end GlobalSurfaceHelpers

/-! ### Global Surface Intersection Symmetry and Commutativity -/

section SurfaceSymmetry

/-- **Global surface intersection with `V(I ⊔ J)`.** Let `W` be a two-dimensional regular integral
Noetherian scheme locally of finite type over `Spec (.of κ)` and let `I, J : W.IdealSheafData` be
effective Cartier ideal sheaves on `W` meeting properly (sharing no codimension-one point in
`I.support ∩ J.support`). Then in `ChowGroup W 0`,
`c₁([I]⁻¹) ∩_cyc [V(J)]_W = [[V(I ⊔ J)]_W]`. -/
theorem intersectCycle_inv_mk_subschemeCycle_eq_sup (κ : Type u) [Field κ]
    {W : Scheme.{u}} [IsNoetherian W] [IsIntegral W] [TauCeti.AlgebraicGeometry.IsRegular W]
    [W.Over (Spec (.of κ))] [LocallyOfFiniteType (W ↘ Spec (.of κ))]
    (hdim : topologicalKrullDim W = (2 : ℕ))
    {I J : W.IdealSheafData} (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hprop : ∀ η : CodimensionOnePoint W, ¬ ((η : W) ∈ (I.support : Set W) ∧
      (η : W) ∈ (J.support : Set W))) :
    have hJW : AlgebraicCycle.subschemeCycle J ∈ cyclesOfDimension W 1 := by
      rw [hJ.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor]
      exact toAlgebraicCycle_mem_cyclesOfDimension κ (𝟙 W)
        ((mem_pointsOfDimension_iff_eq_genericPoint κ hdim).mpr rfl) _
    LineBundleClass.intersectCycle κ (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ 1
        ⟨AlgebraicCycle.subschemeCycle J, hJW⟩ =
      cycleClass ⟨AlgebraicCycle.subschemeCycle (I ⊔ J),
        subschemeCycle_sup_mem_cyclesOfDimension_zero κ hdim hI hprop⟩ := by
  classical
  intro hJW
  set DJ : SchemeWeilDivisor W := Scheme.CartierDivisor.toWeilDivisor hJ.toCartierDivisor
  have hJ_eq := hJ.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor
  have hη_mem : ∀ η : CodimensionOnePoint W, (η : W) ∈ pointsOfDimension W 1 := fun η ↦
    mem_pointsOfDimension.mpr ⟨1, height_eq_of_coheight_eq κ hdim η.2 rfl, rfl⟩
  have hJW_sum : (⟨AlgebraicCycle.subschemeCycle J, hJW⟩ : cyclesOfDimension W 1) =
      ∑ η ∈ DJ.support.attach, DJ η.1 • ⟨AlgebraicCycle.primeCycle (η.1 : W),
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr (hη_mem η.1)⟩ := by
    apply Subtype.ext; ext x
    change AlgebraicCycle.subschemeCycle J x =
      ((cyclesOfDimension W 1).subtype (∑ η ∈ DJ.support.attach, _)) x
    rw [hJ_eq, map_sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    simp only [AddSubgroup.subtype_apply, AddSubgroup.coe_zsmul,
      Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, smul_eq_mul]
    by_cases hx1 : coheight x = 1
    · let x1 : CodimensionOnePoint W := ⟨x, hx1⟩
      change SchemeWeilDivisor.toAlgebraicCycle DJ (x1 : W) = _
      rw [SchemeWeilDivisor.toAlgebraicCycle_apply]
      by_cases hx_supp : x1 ∈ DJ.support
      · rw [Finset.sum_eq_single ⟨x1, hx_supp⟩, AlgebraicCycle.primeCycle_apply_self, mul_one]
        · intro η _ hηx
          rw [AlgebraicCycle.primeCycle_apply_of_ne
            (fun h ↦ hηx (Subtype.ext (Subtype.ext h.symm))), mul_zero]
        · intro hnot; exact absurd (Finset.mem_attach _ ⟨x1, hx_supp⟩) hnot
      · rw [Finsupp.notMem_support_iff.mp hx_supp]
        exact (Finset.sum_eq_zero fun η _ ↦ by
          rw [AlgebraicCycle.primeCycle_apply_of_ne
            (fun h ↦ hx_supp (by convert η.2; exact Subtype.ext h)), mul_zero]).symm
    · rw [SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one DJ x hx1]
      exact (Finset.sum_eq_zero fun η _ ↦ by
        rw [AlgebraicCycle.primeCycle_apply_of_ne (by rintro rfl; exact hx1 η.1.2), mul_zero]).symm
  have hη_not_I : ∀ η ∈ DJ.support, (η : W) ∉ (I.support : Set W) := fun η hη hηI ↦ by
    have hDJ_ne : AlgebraicCycle.subschemeCycle J (η : W) ≠ 0 := by
      rw [hJ_eq, SchemeWeilDivisor.toAlgebraicCycle_apply]; exact Finsupp.mem_support_iff.mp hη
    exact hprop η ⟨hηI, by
      by_contra hnot; exact hDJ_ne (AlgebraicCycle.subschemeCycle_apply_of_notMem_support J hnot)⟩
  have hgenV : ∀ η : CodimensionOnePoint W,
      genericPoint (closureSubscheme W (η : W)).subscheme ∈
      pointsOfDimension (closureSubscheme W (η : W)).subscheme 1 := fun η ↦ by
    rw [mem_pointsOfDimension,
      ← Scheme.Hom.height_apply_eq_height (closureSubscheme W (η : W)).subschemeι,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton,
      ← mem_pointsOfDimension]
    exact hη_mem η
  have hterm : ∀ η : {x // x ∈ DJ.support},
      LineBundleClass.intersectCycle κ (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ 1
        (DJ η.1 • ⟨AlgebraicCycle.primeCycle (η.1 : W),
          AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr (hη_mem η.1)⟩) =
      cycleClass (DJ η.1 • cyclesPushforward (closureSubscheme W (η.1 : W)).subschemeι
        ⟨AlgebraicCycle.subschemeCycle (I.comap (closureSubscheme W (η.1 : W)).subschemeι),
          (hI.comap_subschemeι_vanishingIdeal_closure_singleton
            (hη_not_I η.1 η.2)).subschemeCycle_mem_cyclesOfDimension κ _ (hgenV η.1)⟩) := fun η ↦ by
    have : IsLocallyNoetherian (closureSubscheme W (η.1 : W)).subscheme :=
      (isNoetherian_of_closedImmersion
        (closureSubscheme W (η.1 : W)).subschemeι).toIsLocallyNoetherian
    rw [map_zsmul, LineBundleClass.intersectCycle_primeCycle κ _ (hη_mem η.1),
      LineBundleClass.intersectIntegralSubscheme_inv_mk_toInvertibleSheaf κ _ hI
        (hI.comap_subschemeι_vanishingIdeal_closure_singleton (hη_not_I η.1 η.2)) (hgenV η.1),
      map_zsmul]
  rw [hJW_sum, map_sum, Finset.sum_congr rfl fun η _ ↦ hterm η, ← map_sum]
  congr 1
  set LHS := ∑ η ∈ DJ.support.attach,
    DJ η.1 • cyclesPushforward (closureSubscheme W (η.1 : W)).subschemeι
      ⟨AlgebraicCycle.subschemeCycle (I.comap (closureSubscheme W (η.1 : W)).subschemeι),
        (hI.comap_subschemeι_vanishingIdeal_closure_singleton
          (hη_not_I η.1 η.2)).subschemeCycle_mem_cyclesOfDimension κ _ (hgenV η.1)⟩
  set RHS : cyclesOfDimension W 0 := ⟨AlgebraicCycle.subschemeCycle (I ⊔ J),
    subschemeCycle_sup_mem_cyclesOfDimension_zero κ hdim hI hprop⟩
  apply Subtype.ext; ext w
  by_cases hw2 : coheight w = 2
  · obtain ⟨U, hwU, a, b, haU, hbU⟩ := exists_common_span_singleton hI hJ w
    let R := W.presheaf.stalk w
    have hR_dim : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight, hw2]; rfl
    set aw : R := W.presheaf.germ U.1 w hwU a
    set bw : R := W.presheaf.germ U.1 w hwU b
    have : Nonempty U.1 := ⟨⟨w, hwU⟩⟩
    have haw0 : aw ≠ 0 := fun h0 ↦ hI.germToFunctionField_ne_zero_of_ideal_eq_span haU <| by
      have := W.algebraMap_germ_eq_germToFunctionField hwU a
      rw [show W.presheaf.germ U.1 w hwU a = aw from rfl, h0, map_zero] at this; exact this.symm
    have hbw0 : bw ≠ 0 := fun h0 ↦ hJ.germToFunctionField_ne_zero_of_ideal_eq_span hbU <| by
      have := W.algebraMap_germ_eq_germToFunctionField hwU b
      rw [show W.presheaf.germ U.1 w hwU b = bw from rfl, h0, map_zero] at this; exact this.symm
    have hlocal := (charDivisor_sum_ord_comm hR_dim hbw0 haw0
      fun q hq ⟨hbwq, hawq⟩ ↦ by
        obtain ⟨hspec, hq_eq⟩ := comap_stalkSpecializes_fromSpecStalk w q
        have hη1 : coheight (W.fromSpecStalk w q) = 1 := by
          have h1 := W.height_eq_ringKrullDim_fromSpecStalk w q
          rw [ringKrullDim_stalk_eq_coheight, hq] at h1
          exact_mod_cast (WithBot.coe_inj.mp h1).symm
        have hηU : W.fromSpecStalk w q ∈ U.1 := hspec.mem_open U.1.isOpen hwU
        have hga : (W.presheaf.stalkSpecializes hspec).hom aw = W.presheaf.germ U.1 _ hηU a :=
          ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes W.presheaf hwU hspec) a
        have hgb : (W.presheaf.stalkSpecializes hspec).hom bw = W.presheaf.germ U.1 _ hηU b :=
          ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes W.presheaf hwU hspec) b
        rw [← hq_eq, Ideal.mem_comap, hga,
          Scheme.IdealSheafData.germ_mem_maximalIdeal_iff_mem_support hηU haU] at hawq
        rw [← hq_eq, Ideal.mem_comap, hgb,
          Scheme.IdealSheafData.germ_mem_maximalIdeal_iff_mem_support hηU hbU] at hbwq
        exact hprop ⟨W.fromSpecStalk w q, hη1⟩ ⟨hawq, hbwq⟩).1
    have hRHS_eq : (RHS : AlgebraicCycle W ℤ) w =
        ((Module.length R (R ⧸ Ideal.span {bw, aw})).toNat : ℤ) := by
      change AlgebraicCycle.subschemeCycle (I ⊔ J) w = _
      rw [TauCeti.length_quotient_span_pair_comm bw aw]
      by_cases hwIJ : w ∈ ((I ⊔ J).support : Set W)
      · obtain ⟨y, rfl⟩ : w ∈ Set.range (I ⊔ J).subschemeι := by rwa [(I ⊔ J).range_subschemeι]
        have hy0 : coheight y = 0 := coheight_eq_zero.mpr fun z hzy ↦ by
          have hz_supp : (I ⊔ J).subschemeι z ∈ ((I ⊔ J).support : Set W) := by
            rw [← (I ⊔ J).range_subschemeι]; exact ⟨z, rfl⟩
          have hmin : IsMin ((I ⊔ J).subschemeι z) := height_eq_zero.mp
            (height_eq_of_coheight_eq κ hdim
              (coheight_eq_two_of_mem_support_sup hdim hI hprop hz_supp) rfl)
          exact (I ⊔ J).subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
            (hmin (hzy.map (I ⊔ J).subschemeι.continuous))
        rw [AlgebraicCycle.subschemeCycle_apply_subschemeι,
          Scheme.geometricMultiplicity_of_coheight_eq_zero hy0,
          Scheme.IdealSheafData.length_stalk_subscheme_eq (I ⊔ J) U.2 y hwU]
        have hsup_id : ((I ⊔ J).ideal U).map
            (W.presheaf.germ U.1 ((I ⊔ J).subschemeι y) hwU).hom = Ideal.span {aw, bw} := by
          change (I.ideal U ⊔ J.ideal U).map _ = _
          rw [haU, hbU, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
            Set.image_singleton, ← Ideal.span_union, Set.singleton_union]
        rw [hsup_id]
      · rw [AlgebraicCycle.subschemeCycle_apply_of_notMem_support _ hwIJ]
        have hnot_both : ¬ (w ∈ (I.support : Set W) ∧ w ∈ (J.support : Set W)) := by
          rwa [Scheme.IdealSheafData.support_sup] at hwIJ
        have htop_pair : Ideal.span {aw, bw} = ⊤ := by
          by_cases hwI : w ∈ (I.support : Set W)
          · rw [Ideal.span_insert aw ({bw} : Set R), Ideal.span_singleton_eq_top.mpr
              (Scheme.IdealSheafData.isUnit_germ_of_notMem_support hwU hbU
                fun hwJ ↦ hnot_both ⟨hwI, hwJ⟩), sup_top_eq]
          · rw [Ideal.span_insert aw ({bw} : Set R), Ideal.span_singleton_eq_top.mpr
              (Scheme.IdealSheafData.isUnit_germ_of_notMem_support hwU haU hwI), top_sup_eq]
        rw [htop_pair]
        have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
        simp
    have hLHS_eq : (LHS : AlgebraicCycle W ℤ) w =
        (((TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {bw})).sum fun q e ↦
          e * (Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal aw)).toNat : ℕ) : ℤ) := by
      change ((cyclesOfDimension W 0).subtype LHS) w = _
      rw [map_sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
      simp only [AddSubgroup.subtype_apply, AddSubgroup.coe_zsmul,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, smul_eq_mul,
        coe_cyclesPushforward]
      rw [Finsupp.sum, Nat.cast_sum]
      set CB := TauCeti.Iwasawa.charDivisor R (R ⧸ Ideal.span {bw})
      have htorB := Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self bw)
        (mem_nonZeroDivisors_of_ne_zero hbw0)
      set S_eta := DJ.support.attach.filter fun η ↦ (η.1 : W) ⤳ w
      have hfilter : (∑ η ∈ DJ.support.attach,
          DJ η.1 * AlgebraicCycle.map (closureSubscheme W (η.1 : W)).subschemeι height height
            (AlgebraicCycle.subschemeCycle
              (I.comap (closureSubscheme W (η.1 : W)).subschemeι)) w) =
          ∑ η ∈ S_eta,
          DJ η.1 * AlgebraicCycle.map (closureSubscheme W (η.1 : W)).subschemeι height height
            (AlgebraicCycle.subschemeCycle
              (I.comap (closureSubscheme W (η.1 : W)).subschemeι)) w :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun η hη hnot ↦ by
          have hnspec : ¬ ((η.1 : W) ⤳ w) := fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hη, hs⟩)
          rw [map_subschemeCycle_comap_vanishingIdeal_apply κ hdim hI hwU hw2 haU η.1
            (hη_not_I η.1 η.2), dite_eq_right hnspec, Nat.cast_zero, mul_zero]).symm
      rw [hfilter]
      have hηq_coht : ∀ q ∈ CB.support, coheight (W.fromSpecStalk w q) = 1 := fun q hq ↦ by
        have h1 := W.height_eq_ringKrullDim_fromSpecStalk w q
        rw [ringKrullDim_stalk_eq_coheight,
          ((TauCeti.Iwasawa.mem_support_charDivisor htorB).mp hq).2] at h1
        exact_mod_cast (WithBot.coe_inj.mp h1).symm
      have hηq_supp : ∀ (q : PrimeSpectrum (W.presheaf.stalk w)) (hq : q ∈ CB.support),
          (⟨W.fromSpecStalk w q, hηq_coht q hq⟩ : CodimensionOnePoint W) ∈ DJ.support :=
        fun q hq ↦ by
          obtain ⟨hspec, hq_eq⟩ := comap_stalkSpecializes_fromSpecStalk w q
          rw [Finsupp.mem_support_iff]
          change WeilDivisor.coeff DJ ⟨W.fromSpecStalk w q, hηq_coht q hq⟩ ≠ 0
          have hq_eq' : (⟨(maximalIdeal (W.presheaf.stalk (W.fromSpecStalk w q))).comap
            (W.presheaf.stalkSpecializes hspec).hom, inferInstance⟩ :
            PrimeSpectrum (W.presheaf.stalk w)) = q := PrimeSpectrum.ext hq_eq
          rw [coeff_toWeilDivisor_eq_charDivisor hJ hwU hbU _ hspec, hq_eq']
          exact_mod_cast Finsupp.mem_support_iff.mp hq
      symm
      refine Finset.sum_bij (fun q hq ↦ ⟨⟨W.fromSpecStalk w q, hηq_coht q hq⟩, hηq_supp q hq⟩)
        (fun q _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, (comap_stalkSpecializes_fromSpecStalk w q).choose⟩)
        (fun q₁ _ q₂ _ heq ↦ (W.fromSpecStalk w).isEmbedding.injective
          (congrArg (fun z : {x // x ∈ DJ.support} ↦ (z.1 : W)) heq))
        (fun η hη ↦ by
          have hspec : (η.1 : W) ⤳ w := (Finset.mem_filter.mp hη).2
          let q : PrimeSpectrum R := ⟨(maximalIdeal (W.presheaf.stalk (η.1 : W))).comap
            (W.presheaf.stalkSpecializes hspec).hom, inferInstance⟩
          have hq_supp : q ∈ CB.support := Finsupp.mem_support_iff.mpr fun h0 ↦
            Finsupp.mem_support_iff.mp η.2 <| by
              rw [show DJ η.1 = WeilDivisor.coeff DJ η.1 from rfl,
                coeff_toWeilDivisor_eq_charDivisor hJ hwU hbU η.1 hspec]
              exact_mod_cast h0
          exact ⟨q, hq_supp, Subtype.ext (Subtype.ext
            (fromSpecStalk_comap_stalkSpecializes hspec))⟩)
        (fun q hq ↦ by
          obtain ⟨hspec, hq_eq⟩ := comap_stalkSpecializes_fromSpecStalk w q
          let ηq : CodimensionOnePoint W := ⟨W.fromSpecStalk w q, hηq_coht q hq⟩
          change ((CB q *
              (Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal aw)).toNat : ℕ) : ℤ) =
            WeilDivisor.coeff DJ ηq * AlgebraicCycle.map _ height height _ w
          have hq_eq' : (⟨(maximalIdeal (W.presheaf.stalk (ηq : W))).comap
              (W.presheaf.stalkSpecializes hspec).hom, inferInstance⟩ :
              PrimeSpectrum (W.presheaf.stalk w)) = q := PrimeSpectrum.ext hq_eq
          rw [coeff_toWeilDivisor_eq_charDivisor hJ hwU hbU ηq hspec, hq_eq',
            map_subschemeCycle_comap_vanishingIdeal_apply κ hdim hI hwU hw2 haU ηq
              (hη_not_I ηq (hηq_supp q hq)),
            dite_eq_left hspec, Nat.cast_mul]
          congr 2
          let eqQuo : R ⧸ q.asIdeal ≃+* R ⧸ (maximalIdeal (W.presheaf.stalk (ηq : W))).comap
              (W.presheaf.stalkSpecializes hspec).hom := Ideal.quotEquivOfEq hq_eq.symm
          have hmk : eqQuo (Ideal.Quotient.mk q.asIdeal aw) = Ideal.Quotient.mk _ aw := rfl
          rw [ord_congr_ringEquiv eqQuo, hmk])
    rw [hLHS_eq, hRHS_eq, hlocal]
  · have hw_not_mem0 : w ∉ pointsOfDimension W 0 := fun hw0 ↦ by
      obtain ⟨m, hm, hm0⟩ := mem_pointsOfDimension.mp hw0
      obtain rfl : m = 0 := Nat.cast_injective hm0
      have hc := coheight_add_height_eq_topologicalKrullDim κ w; rw [hdim, hm] at hc
      have hc' : coheight w + 0 = 2 := WithBot.coe_inj.mp hc; exact hw2 (by simpa using hc')
    rw [Function.notMem_support.mp fun hs ↦ hw_not_mem0 (mem_cyclesOfDimension_iff.mp LHS.2 hs),
      Function.notMem_support.mp fun hs ↦ hw_not_mem0 (mem_cyclesOfDimension_iff.mp RHS.2 hs)]


/-- **Global surface intersection symmetry (`[I]⁻¹ · [V(J)] = [J]⁻¹ · [V(I)]`).** On a
two-dimensional regular integral Noetherian scheme `W` locally of finite type over `Spec (.of κ)`,
any two effective Cartier ideal sheaves `I, J` meeting properly satisfy
`c₁([I]⁻¹) ∩_cyc [V(J)]_W = c₁([J]⁻¹) ∩_cyc [V(I)]_W` in `ChowGroup W 0`. -/
theorem intersectCycle_inv_mk_subschemeCycle_comm (κ : Type u) [Field κ]
    {W : Scheme.{u}} [IsNoetherian W] [IsIntegral W] [TauCeti.AlgebraicGeometry.IsRegular W]
    [W.Over (Spec (.of κ))] [LocallyOfFiniteType (W ↘ Spec (.of κ))]
    (hdim : topologicalKrullDim W = (2 : ℕ))
    {I J : W.IdealSheafData} (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hprop : ∀ η : CodimensionOnePoint W, ¬ ((η : W) ∈ (I.support : Set W) ∧
      (η : W) ∈ (J.support : Set W))) :
    have hJW : AlgebraicCycle.subschemeCycle J ∈ cyclesOfDimension W 1 := by
      rw [hJ.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor]
      exact toAlgebraicCycle_mem_cyclesOfDimension κ (𝟙 W)
        ((mem_pointsOfDimension_iff_eq_genericPoint κ hdim).mpr rfl) _
    have hIW : AlgebraicCycle.subschemeCycle I ∈ cyclesOfDimension W 1 := by
      rw [hI.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor]
      exact toAlgebraicCycle_mem_cyclesOfDimension κ (𝟙 W)
        ((mem_pointsOfDimension_iff_eq_genericPoint κ hdim).mpr rfl) _
    LineBundleClass.intersectCycle κ (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ 1
        ⟨AlgebraicCycle.subschemeCycle J, hJW⟩ =
      LineBundleClass.intersectCycle κ (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ 1
        ⟨AlgebraicCycle.subschemeCycle I, hIW⟩ := by
  intro hJW hIW
  rw [intersectCycle_inv_mk_subschemeCycle_eq_sup κ hdim hI hJ hprop,
    intersectCycle_inv_mk_subschemeCycle_eq_sup κ hdim hJ hI fun η ⟨hJη, hIη⟩ ↦ hprop η ⟨hIη, hJη⟩]
  exact congrArg cycleClass (Subtype.ext (congrArg AlgebraicCycle.subschemeCycle (sup_comm I J)))

/-- **Commutativity of `chernOneCap` under rational compatibility and componentwise symmetry.**
Whenever `a, b : LineBundleClass X` are rationally compatible in dimensions `k` and `k - 1` and
satisfy `c₁(a) ∩ (b · [V(x)]_X) = c₁(b) ∩ (a · [V(x)]_X)` on every `k`-dimensional component `x`
of `α`, `c₁(a) ∩ (c₁(b) ∩ [α]) = c₁(b) ∩ (c₁(a) ∩ [α])` in `ChowGroup X (k - 2)`. -/
theorem chernOneCap_comm (κ : Type u) [Field κ] {X : Scheme.{u}} [IsNoetherian X]
    [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    {a b : LineBundleClass X} {k : ℤ}
    (ha_k : LineBundleClass.IsRatCompatible κ a k)
    (ha_k1 : LineBundleClass.IsRatCompatible κ a (k - 1))
    (hb_k : LineBundleClass.IsRatCompatible κ b k)
    (hb_k1 : LineBundleClass.IsRatCompatible κ b (k - 1))
    {α : cyclesOfDimension X k}
    (hsym : ∀ x ∈ (α : AlgebraicCycle X ℤ).support,
      LineBundleClass.chernOneCap ha_k1
        (LineBundleClass.intersectIntegralSubscheme κ
          (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι b k) =
      LineBundleClass.chernOneCap hb_k1
        (LineBundleClass.intersectIntegralSubscheme κ
          (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι a k)) :
    LineBundleClass.chernOneCap ha_k1 (LineBundleClass.chernOneCap hb_k (cycleClass α)) =
      LineBundleClass.chernOneCap hb_k1 (LineBundleClass.chernOneCap ha_k (cycleClass α)) := by
  obtain ⟨S, hS, hα⟩ := exists_finset_eq_sum_primeCycle α
  rw [LineBundleClass.chernOneCap_cycleClass, LineBundleClass.chernOneCap_cycleClass]
  conv_lhs => rw [hα]
  conv_rhs => rw [hα]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx0 : (α : AlgebraicCycle X ℤ) x.1 = 0
  · simp [hx0]
  · rw [LineBundleClass.intersectCycle_primeCycle κ b (hS x.1 x.2),
      LineBundleClass.intersectCycle_primeCycle κ a (hS x.1 x.2), hsym x.1 hx0]

end SurfaceSymmetry

/-! ### Twisting Line-Bundle Classes and Degrees on `ℙ¹_κ` -/

namespace ProjectiveLine

section TwistingDegrees

variable (κ : Type u) [Field κ]

/-- The Picard class `[𝒪_{ℙ¹_κ}(m)] : LineBundleClass (projectiveLine κ)` of the `m`-th twisting
invertible sheaf on `ℙ¹_κ`. -/
@[expose] noncomputable def twistingLineBundleClass (m : ℤ) : LineBundleClass (projectiveLine κ) :=
  LineBundleClass.mk
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) m,
      inferInstance⟩

/-- Definitional unfolding of `twistingLineBundleClass κ m` as `LineBundleClass.mk` of
`Proj.twistingSheaf _ m`. -/
lemma twistingLineBundleClass_def (m : ℤ) :
    twistingLineBundleClass κ m =
      LineBundleClass.mk
        ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) m,
          inferInstance⟩ := rfl

/-- The Euler degree of `twistingLineBundleClass κ m` on `ℙ¹_κ` is `m`. -/
@[simp, grind =]
lemma eulerDegree_twistingLineBundleClass (m : ℤ) :
    LineBundleClass.eulerDegree κ (twistingLineBundleClass κ m) = m := by
  rw [twistingLineBundleClass_def, LineBundleClass.eulerDegree_mk,
    projectiveLine.eulerDegree_twistingSheaf]

/-- On `ℙ¹_κ`, `deg_κ(c₁([𝒪_{ℙ¹_κ}(m)]) ∩ [ℙ¹_κ]) = m` for every `m : ℤ`. -/
theorem curveDegree_chernOneCap_twistingLineBundleClass (m : ℤ) :
    have : IsNoetherian (projectiveLine κ) :=
      isNoetherian_of_finiteType (projectiveLine κ ↘ Spec (.of κ))
    have hdim1 : topologicalKrullDim (projectiveLine κ) = (1 : ℕ) :=
      by simpa using (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ)
        (X := projectiveLine κ))
    ChowGroup.curveDegree κ (projectiveLine κ)
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ))
        (LineBundleClass.chernOneCap
          (LineBundleClass.isRatCompatible_top κ hdim1 (twistingLineBundleClass κ m))
          (cycleClass ⟨AlgebraicCycle.fundamentalCycle (projectiveLine κ),
            fundamentalCycle_mem_cyclesOfDimension κ hdim1⟩)) = m := by
  intro _ hdim1
  have hpull := LineBundleClass.pullback_id (twistingLineBundleClass κ m)
  have hcap := LineBundleClass.curveDegree_chernOneCap_fundamentalCycle κ
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ) (X := projectiveLine κ))
    (𝟙 (projectiveLine κ)) (twistingLineBundleClass κ m)
  dsimp only at hcap
  have hcongr : LineBundleClass.chernOneCap
      (LineBundleClass.isRatCompatible_top κ hdim1
        (LineBundleClass.pullback (𝟙 (projectiveLine κ)) (twistingLineBundleClass κ m)))
      (cycleClass ⟨AlgebraicCycle.fundamentalCycle (projectiveLine κ),
        fundamentalCycle_mem_cyclesOfDimension κ hdim1⟩) =
      LineBundleClass.chernOneCap
        (LineBundleClass.isRatCompatible_top κ hdim1 (twistingLineBundleClass κ m))
        (cycleClass ⟨AlgebraicCycle.fundamentalCycle (projectiveLine κ),
          fundamentalCycle_mem_cyclesOfDimension κ hdim1⟩) := by
    rw [LineBundleClass.chernOneCap_cycleClass, LineBundleClass.chernOneCap_cycleClass, hpull]
  rw [← hcongr, hcap, LineBundleClass.intersectionNumber_def, hpull,
    eulerDegree_twistingLineBundleClass]

/-- The zero-dimensional Chow group `CH_0(ℙ¹_κ)` is unconditionally nontrivial over every field
`κ`, since `c₁([𝒪(1)]) ∩ [ℙ¹_κ]` has degree `1` while `0` has degree `0`. -/
theorem nontrivial_chowGroup_zero : Nontrivial (ChowGroup (projectiveLine κ) 0) := by
  have : IsNoetherian (projectiveLine κ) :=
    isNoetherian_of_finiteType (projectiveLine κ ↘ Spec (.of κ))
  have hdim1 : topologicalKrullDim (projectiveLine κ) = (1 : ℕ) :=
    by simpa using (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ)
      (X := projectiveLine κ))
  refine ⟨LineBundleClass.chernOneCap
      (LineBundleClass.isRatCompatible_top κ hdim1 (twistingLineBundleClass κ 1))
      (cycleClass ⟨AlgebraicCycle.fundamentalCycle (projectiveLine κ),
        fundamentalCycle_mem_cyclesOfDimension κ hdim1⟩), 0, fun heq ↦ ?_⟩
  have h1 := curveDegree_chernOneCap_twistingLineBundleClass κ 1
  dsimp only at h1; rw [heq, map_zero] at h1; exact zero_ne_one h1

/-- `projectiveLine κ` has at least two distinct points (as its topological Krull dimension is
`1`). -/
theorem nontrivial_projectiveLine : Nontrivial (projectiveLine κ) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ) (X := projectiveLine κ)
  have hle : topologicalKrullDim (projectiveLine κ) ≤ 0 := iSup_le fun c ↦ by
    cases hlen : c.length with
    | zero => simp
    | succ n =>
      have h0_lt : 0 < c.length + 1 := Nat.zero_lt_succ _
      have h1_lt : 1 < c.length + 1 := by omega
      have hlt : c ⟨0, h0_lt⟩ < c ⟨1, h1_lt⟩ :=
        c.strictMono (show (⟨0, h0_lt⟩ : Fin (c.length + 1)) < ⟨1, h1_lt⟩ from Nat.zero_lt_one)
      obtain ⟨x₀, hx₀⟩ := (c ⟨0, h0_lt⟩).isIrreducible'.1
      obtain ⟨x₁, hx₁⟩ := (c ⟨1, h1_lt⟩).isIrreducible'.1
      exact (hlt.ne (SetLike.ext' (Set.ext fun z ↦
        ⟨fun _ ↦ Subsingleton.elim x₁ z ▸ hx₁, fun _ ↦ Subsingleton.elim x₀ z ▸ hx₀⟩))).elim
  rw [hdim] at hle; exact absurd hle (by decide)

/-- Non-vacuity check on `ℙ¹_κ`: `c₁([𝒪(1)]) ∩ [ℙ¹_κ] ≠ 0` while `c₁([𝒪(0)]) ∩ [ℙ¹_κ] = 0`. -/
example :
    have : IsNoetherian (projectiveLine κ) :=
      isNoetherian_of_finiteType (projectiveLine κ ↘ Spec (.of κ))
    have hdim1 : topologicalKrullDim (projectiveLine κ) = (1 : ℕ) :=
      by simpa using (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ)
        (X := projectiveLine κ))
    let cP1 : cyclesOfDimension (projectiveLine κ) 1 :=
      ⟨AlgebraicCycle.fundamentalCycle (projectiveLine κ),
        fundamentalCycle_mem_cyclesOfDimension κ hdim1⟩
    Nontrivial (projectiveLine κ) ∧ Nontrivial (ChowGroup (projectiveLine κ) 0) ∧
      LineBundleClass.chernOneCap
          (LineBundleClass.isRatCompatible_top κ hdim1 (twistingLineBundleClass κ 1))
          (cycleClass cP1) ≠ 0 ∧
      LineBundleClass.chernOneCap
          (LineBundleClass.isRatCompatible_top κ hdim1 (twistingLineBundleClass κ 0))
          (cycleClass cP1) = 0 := by
  intro _ hdim1 cP1
  refine ⟨nontrivial_projectiveLine κ, nontrivial_chowGroup_zero κ, fun h0 ↦ ?_, ?_⟩
  · have h1 := curveDegree_chernOneCap_twistingLineBundleClass κ 1
    dsimp only at h1; rw [h0, map_zero] at h1; exact zero_ne_one h1
  · have htriv : twistingLineBundleClass κ 0 = 1 :=
      (projectiveLine.picardDegreeEquiv κ).injective <| by
        change projectiveLine.picardDegreeEquiv κ (Additive.ofMul (twistingLineBundleClass κ 0)) =
          projectiveLine.picardDegreeEquiv κ 0
        rw [map_zero, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul,
          eulerDegree_twistingLineBundleClass]
    rw [LineBundleClass.chernOneCap_cycleClass, htriv, LineBundleClass.intersectCycle_one]

end TwistingDegrees

end ProjectiveLine

end PaperLib.AlgebraicGeometry.IntersectionTheory

end
