module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Maps

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Span

/-!
# Central Subgroup Ideal Contraction and Monomial Units over `ZMod 2`

For a group `G`, subgroup `H ≤ G`, and semiring `R`, this module develops subgroup support
restriction `R[G] →ₗ[R] R[H]`, left and right ideal contraction along subgroup and injective group
homomorphism inclusions, ring-homomorphism pushforward of cyclic left quotients, two-sidedness and
annihilator/quotient classification for central subgroups, and monomial units in additive group
rings over `ZMod 2`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.MonoidAlgebra.restrictSubgroup`, `PaperLib.MonoidAlgebra.restrictSubgroup_def`,
  `PaperLib.MonoidAlgebra.restrictSubgroup_apply`,
  `PaperLib.MonoidAlgebra.restrictSubgroup_single_of_mem`,
  `PaperLib.MonoidAlgebra.restrictSubgroup_single_of_not_mem`,
  `PaperLib.MonoidAlgebra.restrictSubgroup_mapDomain_subtype`,
  `PaperLib.MonoidAlgebra.restrictSubgroup_mul_mapDomain_subtype_right`,
  `PaperLib.MonoidAlgebra.restrictSubgroup_mapDomain_subtype_mul_left`,
  `PaperLib.MonoidAlgebra.restrictSubgroup_mem_of_mem_map`,
  `PaperLib.MonoidAlgebra.comap_map_mapDomainRingHom_subtype`,
  `PaperLib.MonoidAlgebra.exists_mul_mapDomain_subtype_eq_iff`,
  `PaperLib.MonoidAlgebra.exists_mapDomain_subtype_mul_eq_iff`,
  `PaperLib.MonoidAlgebra.comap_map_mapDomainRingHom_of_injective`,
  `PaperLib.MonoidAlgebra.map_mapDomainRingHom_eq_iff_of_injective`,
  `PaperLib.MonoidAlgebra.map_mapDomainRingHom_eq_top_iff_of_injective`.
- `PaperLib.Ideal.nonempty_linearEquiv_quotient_span_singleton_map`,
  `PaperLib.Ideal.nontrivial_quotient_span_singleton_of_ringHom`.
- `PaperLib.MonoidAlgebra.mem_submonoidCenter_mapDomain`,
  `PaperLib.MonoidAlgebra.mem_center_mapDomain_of_le_center`,
  `PaperLib.MonoidAlgebra.isTwoSided_map_mapDomainRingHom_of_range_le_center`,
  `PaperLib.MonoidAlgebra.annihilator_quotient_map_mapDomainRingHom`,
  `PaperLib.MonoidAlgebra.nonempty_linearEquiv_quotient_map_iff`,
  `PaperLib.MonoidAlgebra.nontrivial_quotient_map_iff`,
  `PaperLib.MonoidAlgebra.nonempty_linearEquiv_quotient_span_singleton_mapDomain_iff`,
  `PaperLib.MonoidAlgebra.nontrivial_quotient_span_singleton_mapDomain_iff`,
  `PaperLib.MonoidAlgebra.nonempty_linearEquiv_quotient_span_singleton_mapDomain_iff_associated`,
  `PaperLib.MonoidAlgebra.ideal_span_eq_of_linearEquiv_quotient_of_mapDomain_eq`,
  `PaperLib.MonoidAlgebra.associated_of_linearEquiv_quotient_of_mapDomain_eq`,
  `PaperLib.MonoidAlgebra.nontrivial_quotient_of_mapDomain_eq`,
  `PaperLib.MonoidAlgebra.nonempty_linearEquiv_quotient_span_singleton_toMultiplicative_iff`,
  `PaperLib.MonoidAlgebra.nontrivial_quotient_span_singleton_toMultiplicative_iff`,
  `PaperLib.MonoidAlgebra.associated_of_linearEquiv_quotient_toMultiplicative`.
- `PaperLib.AddMonoidAlgebra.isUnit_iff_exists_single_zmod_two`,
  `PaperLib.AddMonoidAlgebra.associated_iff_exists_mul_single_zmod_two`.

## References

- I. G. Connell, *On the Group Ring*, Canadian Journal of Mathematics 15 (1963), 650–685,
  `doi:10.4153/cjm-1963-067-0`.
- R. Gilmer, *Commutative Semigroup Rings*, University of Chicago Press, 1984.
- T. Y. Lam, *Lectures on Modules and Rings*, Springer, 1999, `doi:10.1007/978-1-4612-0525-8`.
- S. Lang, *Algebra*, Springer, 2002, `doi:10.1007/978-1-4613-0041-0`.
- D. S. Passman, *The Algebraic Structure of Group Rings*, Wiley-Interscience, 1977.
-/

namespace PaperLib

/-! ### 1. Subgroup support restriction and ideal contraction -/

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section SubgroupRestriction
variable (R : Type*) [Semiring R] {G : Type*} [Group G]

/-- The `R`-linear projection `R[G] →ₗ[R] R[H]` restricting support to a subgroup `H ≤ G`. -/
public noncomputable def restrictSubgroup (H : Subgroup G) :
    MonoidAlgebra R G →ₗ[R] MonoidAlgebra R H where
  toFun x := ofCoeff (x.coeff.subtypeDomain (· ∈ H))
  map_add' _ _ := by ext h; simp [Finsupp.subtypeDomain_apply]
  map_smul' _ _ := by ext h; simp [Finsupp.subtypeDomain_apply]

/-- Definitional expansion of `PaperLib.MonoidAlgebra.restrictSubgroup`. -/
public theorem restrictSubgroup_def (H : Subgroup G) (x : MonoidAlgebra R G) :
    restrictSubgroup R H x = ofCoeff (x.coeff.subtypeDomain (· ∈ H)) := by rfl

variable {R}
/-- Coefficient evaluation of `PaperLib.MonoidAlgebra.restrictSubgroup`. -/
@[simp, grind =]
public theorem restrictSubgroup_apply (H : Subgroup G) (x : MonoidAlgebra R G) (h : H) :
    (restrictSubgroup R H x).coeff h = x.coeff (h : G) := by simp [restrictSubgroup_def]

/-- `restrictSubgroup` preserves monomials supported in `H`. -/
@[simp]
public theorem restrictSubgroup_single_of_mem {H : Subgroup G} {g : G} (hg : g ∈ H) (r : R) :
    restrictSubgroup R H (single g r) = single ⟨g, hg⟩ r := by
  classical
  ext h; simp only [restrictSubgroup_apply, coeff_single]
  by_cases heq : (⟨g, hg⟩ : H) = h
  · subst heq; simp
  · have hne : g ≠ (h : G) := fun h' ↦ heq (Subtype.ext h'); simp [heq, hne]

/-- `restrictSubgroup` annihilates monomials supported outside `H`. -/
@[simp]
public theorem restrictSubgroup_single_of_not_mem {H : Subgroup G} {g : G} (hg : g ∉ H) (r : R) :
    restrictSubgroup R H (single g r) = 0 := by
  classical
  ext h; have hne : g ≠ (h : G) := fun h' ↦ hg (h' ▸ h.2); simp [hne]

/-- `restrictSubgroup` is a left inverse to `mapDomain H.subtype`. -/
public theorem restrictSubgroup_mapDomain_subtype (H : Subgroup G) (y : MonoidAlgebra R H) :
    restrictSubgroup R H (mapDomain H.subtype y) = y := by
  induction y using induction_linear with
  | zero => simp
  | add _ _ hy₁ hy₂ => rw [mapDomain_add, map_add, hy₁, hy₂]
  | single _ _ => simp [mapDomain_single]

/-- `restrictSubgroup` is right `R[H]`-linear along `mapDomain H.subtype`. -/
public theorem restrictSubgroup_mul_mapDomain_subtype_right (H : Subgroup G)
    (x : MonoidAlgebra R G) (y : MonoidAlgebra R H) :
    restrictSubgroup R H (x * mapDomain H.subtype y) = restrictSubgroup R H x * y := by
  induction x using induction_linear with
  | zero => simp
  | add _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]
  | single g r =>
    induction y using induction_linear with
    | zero => simp
    | add _ _ hy₁ hy₂ => rw [mapDomain_add, mul_add, map_add, mul_add, hy₁, hy₂]
    | single h s =>
      rw [mapDomain_single, Subgroup.coe_subtype, single_mul_single]
      by_cases hg : g ∈ H
      · rw [restrictSubgroup_single_of_mem (H.mul_mem hg h.2),
          restrictSubgroup_single_of_mem hg, single_mul_single]; rfl
      · have hgh : g * (h : G) ∉ H := fun hm ↦
          hg (by simpa [mul_inv_cancel_right] using H.mul_mem hm (H.inv_mem h.2))
        rw [restrictSubgroup_single_of_not_mem hgh, restrictSubgroup_single_of_not_mem hg, zero_mul]

/-- `restrictSubgroup` is left `R[H]`-linear along `mapDomain H.subtype`. -/
public theorem restrictSubgroup_mapDomain_subtype_mul_left (H : Subgroup G)
    (y : MonoidAlgebra R H) (x : MonoidAlgebra R G) :
    restrictSubgroup R H (mapDomain H.subtype y * x) = y * restrictSubgroup R H x := by
  induction y using induction_linear with
  | zero => simp
  | add _ _ hy₁ hy₂ => rw [mapDomain_add, add_mul, map_add, add_mul, hy₁, hy₂]
  | single h s =>
    induction x using induction_linear with
    | zero => simp
    | add _ _ hx₁ hx₂ => rw [mul_add, map_add, map_add, mul_add, hx₁, hx₂]
    | single g r =>
      rw [mapDomain_single, Subgroup.coe_subtype, single_mul_single]
      by_cases hg : g ∈ H
      · rw [restrictSubgroup_single_of_mem (H.mul_mem h.2 hg),
          restrictSubgroup_single_of_mem hg, single_mul_single]; rfl
      · have hhg : (h : G) * g ∉ H := fun hm ↦
          hg (by simpa [inv_mul_cancel_left] using H.mul_mem (H.inv_mem h.2) hm)
        rw [restrictSubgroup_single_of_not_mem hhg, restrictSubgroup_single_of_not_mem hg, mul_zero]

/-- Elements of the extended left ideal `I.map (mapDomainRingHom R H.subtype)` restrict into `I`. -/
public theorem restrictSubgroup_mem_of_mem_map {H : Subgroup G} {I : Ideal (MonoidAlgebra R H)}
    {x : MonoidAlgebra R G} (hx : x ∈ I.map (mapDomainRingHom R H.subtype)) :
    restrictSubgroup R H x ∈ I := by
  have hmul : ∀ a : MonoidAlgebra R G, restrictSubgroup R H (a * x) ∈ I := by
    refine Submodule.span_induction ?_ (fun _ ↦ by simp)
      (fun _ _ _ _ hu hv a ↦ by rw [mul_add, map_add]; exact I.add_mem (hu a) (hv a))
      (fun b _ _ hu a ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hu (a * b)) hx
    rintro _ ⟨y, hy, rfl⟩ a
    rw [mapDomainRingHom_apply, restrictSubgroup_mul_mapDomain_subtype_right]
    exact I.mul_mem_left _ hy
  simpa using hmul 1

/-- Every left ideal `I` of `R[H]` contracts back to itself after extension to `R[G]`. -/
public theorem comap_map_mapDomainRingHom_subtype (H : Subgroup G)
    (I : Ideal (MonoidAlgebra R H)) :
    (I.map (mapDomainRingHom R H.subtype)).comap (mapDomainRingHom R H.subtype) = I := by
  refine le_antisymm (fun y hy ↦ ?_) Ideal.le_comap_map
  have hm := restrictSubgroup_mem_of_mem_map (Ideal.mem_comap.mp hy)
  rwa [mapDomainRingHom_apply, restrictSubgroup_mapDomain_subtype] at hm

/-- Principal left ideal contraction along a subgroup inclusion. -/
public theorem exists_mul_mapDomain_subtype_eq_iff (H : Subgroup G) (f y : MonoidAlgebra R H) :
    (∃ x : MonoidAlgebra R G, x * mapDomain H.subtype f = mapDomain H.subtype y) ↔
      ∃ z : MonoidAlgebra R H, z * f = y :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨restrictSubgroup R H x, by
      simpa only [restrictSubgroup_mul_mapDomain_subtype_right,
        restrictSubgroup_mapDomain_subtype] using congrArg (restrictSubgroup R H) hx⟩,
    fun ⟨z, hz⟩ ↦ ⟨mapDomain H.subtype z, by rw [← mapDomain_mul, hz]⟩⟩

/-- Principal right ideal contraction along a subgroup inclusion. -/
public theorem exists_mapDomain_subtype_mul_eq_iff (H : Subgroup G) (f y : MonoidAlgebra R H) :
    (∃ x : MonoidAlgebra R G, mapDomain H.subtype f * x = mapDomain H.subtype y) ↔
      ∃ z : MonoidAlgebra R H, f * z = y :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨restrictSubgroup R H x, by
      simpa only [restrictSubgroup_mapDomain_subtype_mul_left,
        restrictSubgroup_mapDomain_subtype] using congrArg (restrictSubgroup R H) hx⟩,
    fun ⟨z, hz⟩ ↦ ⟨mapDomain H.subtype z, by rw [← mapDomain_mul, hz]⟩⟩

/-- Left-ideal contraction for any injective group homomorphism `p : K →* G`. -/
public theorem comap_map_mapDomainRingHom_of_injective {K : Type*} [Group K]
    (p : K →* G) (hp : Function.Injective p) (I : Ideal (MonoidAlgebra R K)) :
    (I.map (mapDomainRingHom R p)).comap (mapDomainRingHom R p) = I := by
  let e : K ≃* p.range := MulEquiv.ofBijective p.rangeRestrict
    ⟨fun _ _ h ↦ hp (congrArg Subtype.val h), p.rangeRestrict_surjective⟩
  have hcomp : mapDomainRingHom R p =
      (mapDomainRingHom R p.range.subtype).comp (mapDomainRingEquiv R e).toRingHom := by
    apply ringHom_ext; · intro r; simp
    · intro k; change mapDomain p (single k 1) =
        mapDomain p.range.subtype (mapDomainRingEquiv R e (single k 1))
      rw [mapDomainRingEquiv_single, mapDomain_single, mapDomain_single]
      rfl
  rw [hcomp, ← Ideal.map_map, ← Ideal.comap_comap, comap_map_mapDomainRingHom_subtype]
  ext x; rw [Ideal.mem_comap]
  refine ⟨fun hx ↦ ?_, fun hx ↦ Ideal.mem_map_of_mem _ hx⟩
  have hback := Ideal.mem_map_of_mem (mapDomainRingEquiv R e).symm.toRingHom hx
  rw [Ideal.map_map, show (mapDomainRingEquiv R e).symm.toRingHom.comp
    (mapDomainRingEquiv R e).toRingHom = RingHom.id _ from by apply ringHom_ext <;> intro <;> simp,
    Ideal.map_id] at hback
  exact (mapDomainRingEquiv R e).symm_apply_apply x ▸ hback

/-- Equality of extended left ideals along an injective group homomorphism. -/
public theorem map_mapDomainRingHom_eq_iff_of_injective {K : Type*} [Group K]
    (p : K →* G) (hp : Function.Injective p) {I J : Ideal (MonoidAlgebra R K)} :
    I.map (mapDomainRingHom R p) = J.map (mapDomainRingHom R p) ↔ I = J :=
  (Function.LeftInverse.injective (comap_map_mapDomainRingHom_of_injective p hp)).eq_iff

/-- Properness preservation under left-ideal extension along an injective group homomorphism. -/
public theorem map_mapDomainRingHom_eq_top_iff_of_injective {K : Type*} [Group K]
    (p : K →* G) (hp : Function.Injective p) {I : Ideal (MonoidAlgebra R K)} :
    I.map (mapDomainRingHom R p) = ⊤ ↔ I = ⊤ := by
  rw [← Ideal.map_top (mapDomainRingHom R p), map_mapDomainRingHom_eq_iff_of_injective p hp]
end SubgroupRestriction

end MonoidAlgebra

/-! ### 2. Cyclic quotient pushforward and central subgroup classification -/

namespace Ideal

open _root_.Ideal

section CyclicQuotientPushforward
variable {A B : Type*} [Ring A] [Ring B]

private theorem mul_mem_span_of_mk_one_eq {f g u : A}
    (e : (A ⧸ Ideal.span {f}) ≃ₗ[A] (A ⧸ Ideal.span {g}))
    (hu : Submodule.Quotient.mk u = e (Submodule.Quotient.mk 1)) : f * u ∈ Ideal.span {g} := by
  rw [← Submodule.Quotient.mk_eq_zero]
  have h1 : f • e (Submodule.Quotient.mk (1 : A)) = 0 := by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span rfl), map_zero]
  simpa [← hu, ← Submodule.Quotient.mk_smul, smul_eq_mul] using h1

private theorem one_sub_mul_mem_span_of_mk_one_eq {f g u v : A}
    (e : (A ⧸ Ideal.span {f}) ≃ₗ[A] (A ⧸ Ideal.span {g}))
    (hu : Submodule.Quotient.mk u = e (Submodule.Quotient.mk 1))
    (hv : Submodule.Quotient.mk v = e.symm (Submodule.Quotient.mk 1)) :
    1 - u * v ∈ Ideal.span {f} := by
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
  have h2 : Submodule.Quotient.mk (u * v) = u • e.symm (Submodule.Quotient.mk (1 : A)) := by
    rw [← hv, ← Submodule.Quotient.mk_smul, smul_eq_mul]
  rw [h2, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, hu, e.symm_apply_apply]

/-- Pushforward of a cyclic left-quotient isomorphism `A ⧸ A f ≃ₗ A ⧸ A g` along `ψ : A →+* B`. -/
public theorem nonempty_linearEquiv_quotient_span_singleton_map (ψ : A →+* B) {f g : A}
    (h : Nonempty ((A ⧸ Ideal.span {f}) ≃ₗ[A] (A ⧸ Ideal.span {g}))) :
    Nonempty ((B ⧸ Ideal.span {ψ f}) ≃ₗ[B] (B ⧸ Ideal.span {ψ g})) := by
  obtain ⟨e⟩ := h
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk 1))
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e.symm (Submodule.Quotient.mk 1))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (mul_mem_span_of_mk_one_eq e hu)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (mul_mem_span_of_mk_one_eq e.symm hv)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (one_sub_mul_mem_span_of_mk_one_eq e hu hv)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (one_sub_mul_mem_span_of_mk_one_eq e.symm hv hu)
  let mkMul (J : Ideal B) (w : B) : B →ₗ[B] (B ⧸ J) :=
    { toFun := fun x ↦ Submodule.Quotient.mk (x * w)
      map_add' := fun _ _ ↦ by rw [add_mul, Submodule.Quotient.mk_add]
      map_smul' := fun _ _ ↦ by simp [smul_eq_mul, mul_assoc, ← Submodule.Quotient.mk_smul] }
  have hker : ∀ {p q w r : A}, r * q = p * w →
      Ideal.span {ψ p} ≤ LinearMap.ker (mkMul (Ideal.span {ψ q}) (ψ w)) :=
    fun {p q w r} hrel ↦ by
      rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change Submodule.Quotient.mk (ψ p * ψ w) = 0
      rw [Submodule.Quotient.mk_eq_zero, ← map_mul, ← hrel, map_mul]
      exact Ideal.mem_span_singleton'.mpr ⟨ψ r, rfl⟩
  have hinv : ∀ {p q w₁ w₂ r : A} {h1 : _} {h2 : _}, r * q = 1 - w₁ * w₂ →
      (Submodule.liftQ (Ideal.span {ψ p}) (mkMul (Ideal.span {ψ q}) (ψ w₂)) h2).comp
        (Submodule.liftQ (Ideal.span {ψ q}) (mkMul (Ideal.span {ψ p}) (ψ w₁)) h1) =
        LinearMap.id := fun {p q w₁ w₂ r _ _} hrel ↦ by
    apply Submodule.linearMap_qext; apply LinearMap.ext; intro x
    change Submodule.Quotient.mk (x * ψ w₁ * ψ w₂) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq, mul_assoc, ← map_mul]
    have hB : ψ (w₁ * w₂) = 1 - ψ r * ψ q := by rw [← map_mul, hrel, map_sub, map_one]; abel
    exact Ideal.mem_span_singleton'.mpr
      ⟨-(x * ψ r), by rw [neg_mul, mul_assoc, hB, mul_sub, mul_one, sub_sub_cancel_left]⟩
  exact ⟨LinearEquiv.ofLinearMap (Submodule.liftQ _ (mkMul _ (ψ u)) (hker ha))
    (Submodule.liftQ _ (mkMul _ (ψ v)) (hker hb)) (hinv hd) (hinv hc)⟩

/-- Nontriviality of `B ⧸ B ψ(f)` implies nontriviality of `A ⧸ A f`. -/
public theorem nontrivial_quotient_span_singleton_of_ringHom (ψ : A →+* B) {f : A}
    (h : Nontrivial (B ⧸ Ideal.span {ψ f})) : Nontrivial (A ⧸ Ideal.span {f}) := by
  rw [Submodule.Quotient.nontrivial_iff] at h ⊢
  intro htop; apply h; rw [Ideal.eq_top_iff_one] at htop ⊢
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp htop
  exact Ideal.mem_span_singleton'.mpr ⟨ψ a, by rw [← map_mul, ha, map_one]⟩
end CyclicQuotientPushforward

end Ideal

namespace MonoidAlgebra

open _root_.MonoidAlgebra

private theorem span_singleton_mapDomain {R K G : Type*} [Semiring R] [Monoid K] [Monoid G]
    (p : K →* G) (f : MonoidAlgebra R K) :
    Ideal.span {mapDomain p f} = (Ideal.span {f}).map (mapDomainRingHom R p) := by
  rw [Ideal.map_span, Set.image_singleton, mapDomainRingHom_apply]

section CentralSubgroup
variable {R : Type*} [CommSemiring R] {K G : Type*} [Monoid K] [Monoid G]

/-- If `p : K →* G` maps into `Submonoid.center G`, then `mapDomain p f` is central in `R[G]`. -/
public theorem mem_submonoidCenter_mapDomain (p : K →* G) (hp : ∀ k, p k ∈ Submonoid.center G)
    (f : MonoidAlgebra R K) : mapDomain p f ∈ Submonoid.center (MonoidAlgebra R G) := by
  rw [Submonoid.mem_center_iff]; intro y
  induction y using induction_linear with
  | zero => simp
  | add _ _ hy₁ hy₂ => rw [add_mul, mul_add, hy₁, hy₂]
  | single g r =>
    induction f using induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [mapDomain_add, mul_add, add_mul, hx, hy]
    | single k s =>
      rw [mapDomain_single, single_mul_single, single_mul_single,
        (Submonoid.mem_center_iff.mp (hp k) g).symm, mul_comm r s]

/-- If `H ≤ Subgroup.center G`, then every element of `R[H]` maps into the center of `R[G]`. -/
public theorem mem_center_mapDomain_of_le_center {G' : Type*} [Group G'] {H : Subgroup G'}
    (hH : H ≤ Subgroup.center G') (f : MonoidAlgebra R H) :
    mapDomain H.subtype f ∈ Submonoid.center (MonoidAlgebra R G') :=
  mem_submonoidCenter_mapDomain H.subtype
    (fun h ↦ Submonoid.mem_center_iff.mpr (Subgroup.mem_center_iff.mp (hH h.2))) f

/-- When `p` maps into `Submonoid.center G`, `I.map (mapDomainRingHom R p)` is two-sided. -/
public theorem isTwoSided_map_mapDomainRingHom_of_range_le_center (p : K →* G)
    (hp : ∀ k, p k ∈ Submonoid.center G) (I : Ideal (MonoidAlgebra R K)) :
    (I.map (mapDomainRingHom R p)).IsTwoSided where
  mul_mem_of_left {_} b hx := by
    induction hx using Submodule.span_induction generalizing b with
    | mem _ hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      have hc := Submonoid.mem_center_iff.mp (mem_submonoidCenter_mapDomain p hp y) b
      rw [mapDomainRingHom_apply, ← hc, ← mapDomainRingHom_apply]
      exact Ideal.mul_mem_left _ b (Ideal.mem_map_of_mem _ hy)
    | zero => simp
    | add _ _ _ _ hu hv => rw [add_mul]; exact add_mem (hu b) (hv b)
    | smul a _ _ hu => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a (hu b)
end CentralSubgroup

section CentralQuotients
variable {R : Type*} [CommRing R] {K G : Type*} [Group K] [Group G]

/-- For central `p`, the annihilator of `R[G] ⧸ I.map (mapDomainRingHom R p)` is `I.map`. -/
public theorem annihilator_quotient_map_mapDomainRingHom (p : K →* G)
    (hp_center : ∀ k, p k ∈ Subgroup.center G) (I : Ideal (MonoidAlgebra R K)) :
    Module.annihilator (MonoidAlgebra R G)
        (MonoidAlgebra R G ⧸ I.map (mapDomainRingHom R p)) = I.map (mapDomainRingHom R p) := by
  have hTwo : (I.map (mapDomainRingHom R p)).IsTwoSided :=
    isTwoSided_map_mapDomainRingHom_of_range_le_center p
      (fun k ↦ Submonoid.mem_center_iff.mpr (Subgroup.mem_center_iff.mp (hp_center k))) I
  exact @Ideal.annihilator_quotient _ _ _ hTwo

/-- For injective central `p : K →* G`, `R[G] ⧸ I.map ι ≃ₗ R[G] ⧸ J.map ι` iff `I = J`. -/
public theorem nonempty_linearEquiv_quotient_map_iff (p : K →* G)
    (hp : Function.Injective p) (hp_center : ∀ k, p k ∈ Subgroup.center G)
    {I J : Ideal (MonoidAlgebra R K)} :
    Nonempty ((MonoidAlgebra R G ⧸ I.map (mapDomainRingHom R p)) ≃ₗ[MonoidAlgebra R G]
      (MonoidAlgebra R G ⧸ J.map (mapDomainRingHom R p))) ↔ I = J := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨LinearEquiv.refl _ _⟩⟩
  have hann : I.map (mapDomainRingHom R p) = J.map (mapDomainRingHom R p) := by
    rw [← annihilator_quotient_map_mapDomainRingHom p hp_center I,
      ← annihilator_quotient_map_mapDomainRingHom p hp_center J]; exact e.annihilator_eq
  exact (map_mapDomainRingHom_eq_iff_of_injective p hp).mp hann

/-- For injective `p : K →* G`, `R[G] ⧸ I.map (mapDomainRingHom R p)` is nontrivial iff `I ≠ ⊤`. -/
public theorem nontrivial_quotient_map_iff (p : K →* G) (hp : Function.Injective p)
    {I : Ideal (MonoidAlgebra R K)} :
    Nontrivial (MonoidAlgebra R G ⧸ I.map (mapDomainRingHom R p)) ↔ I ≠ ⊤ := by
  rw [Submodule.Quotient.nontrivial_iff, ne_eq, ne_eq,
    map_mapDomainRingHom_eq_top_iff_of_injective p hp]

/-- Principal cyclic quotient classification for an injective central homomorphism. -/
public theorem nonempty_linearEquiv_quotient_span_singleton_mapDomain_iff (p : K →* G)
    (hp : Function.Injective p) (hp_center : ∀ k, p k ∈ Subgroup.center G)
    {f g : MonoidAlgebra R K} :
    Nonempty ((MonoidAlgebra R G ⧸ Ideal.span {mapDomain p f}) ≃ₗ[MonoidAlgebra R G]
      (MonoidAlgebra R G ⧸ Ideal.span {mapDomain p g})) ↔ Ideal.span {f} = Ideal.span {g} := by
  rw [span_singleton_mapDomain, span_singleton_mapDomain]
  exact nonempty_linearEquiv_quotient_map_iff p hp hp_center

/-- For commutative `K'` and injective `p`, `R[G] ⧸ R[G] mapDomain p f` is nontrivial iff
`¬ IsUnit f`. -/
public theorem nontrivial_quotient_span_singleton_mapDomain_iff {K' : Type*} [CommGroup K']
    (p : K' →* G) (hp : Function.Injective p) {f : MonoidAlgebra R K'} :
    Nontrivial (MonoidAlgebra R G ⧸ Ideal.span {mapDomain p f}) ↔ ¬ IsUnit f := by
  rw [span_singleton_mapDomain, nontrivial_quotient_map_iff p hp, ne_eq,
    Ideal.span_singleton_eq_top]

/-- Over a domain `R` and `[CommGroup K'] [UniqueProds K']`, principal central quotients are
isomorphic iff their generators are associates. -/
public theorem nonempty_linearEquiv_quotient_span_singleton_mapDomain_iff_associated [IsDomain R]
    {K' : Type*} [CommGroup K'] [UniqueProds K']
    (p : K' →* G) (hp : Function.Injective p) (hp_center : ∀ k, p k ∈ Subgroup.center G)
    {f g : MonoidAlgebra R K'} :
    Nonempty ((MonoidAlgebra R G ⧸ Ideal.span {mapDomain p f}) ≃ₗ[MonoidAlgebra R G]
      (MonoidAlgebra R G ⧸ Ideal.span {mapDomain p g})) ↔ Associated f g := by
  rw [nonempty_linearEquiv_quotient_span_singleton_mapDomain_iff p hp hp_center,
    Ideal.span_singleton_eq_span_singleton]

/-- Pushforward + central contraction: `R[Γ] ⧸ R[Γ] f ≃ₗ R[Γ] ⧸ R[Γ] g` forces
`Ideal.span {f₀} = Ideal.span {g₀}`. -/
public theorem ideal_span_eq_of_linearEquiv_quotient_of_mapDomain_eq {Γ : Type*} [Group Γ]
    (φ : Γ →* G) (p : K →* G) (hp : Function.Injective p)
    (hp_center : ∀ k, p k ∈ Subgroup.center G) {f g : MonoidAlgebra R Γ}
    {f₀ g₀ : MonoidAlgebra R K} (hf : mapDomain φ f = mapDomain p f₀)
    (hg : mapDomain φ g = mapDomain p g₀)
    (he : Nonempty ((MonoidAlgebra R Γ ⧸ Ideal.span {f}) ≃ₗ[MonoidAlgebra R Γ]
      (MonoidAlgebra R Γ ⧸ Ideal.span {g}))) : Ideal.span {f₀} = Ideal.span {g₀} := by
  have hpush := PaperLib.Ideal.nonempty_linearEquiv_quotient_span_singleton_map
    (mapDomainRingHom R φ) he
  rw [mapDomainRingHom_apply, mapDomainRingHom_apply, hf, hg] at hpush
  exact (nonempty_linearEquiv_quotient_span_singleton_mapDomain_iff p hp hp_center).mp hpush

/-- Integral-domain specialization of `ideal_span_eq_of_linearEquiv_quotient_of_mapDomain_eq`. -/
public theorem associated_of_linearEquiv_quotient_of_mapDomain_eq [IsDomain R]
    {Γ K' : Type*} [Group Γ] [CommGroup K'] [UniqueProds K']
    (φ : Γ →* G) (p : K' →* G) (hp : Function.Injective p)
    (hp_center : ∀ k, p k ∈ Subgroup.center G) {f g : MonoidAlgebra R Γ}
    {f₀ g₀ : MonoidAlgebra R K'} (hf : mapDomain φ f = mapDomain p f₀)
    (hg : mapDomain φ g = mapDomain p g₀)
    (he : Nonempty ((MonoidAlgebra R Γ ⧸ Ideal.span {f}) ≃ₗ[MonoidAlgebra R Γ]
      (MonoidAlgebra R Γ ⧸ Ideal.span {g}))) : Associated f₀ g₀ :=
  Ideal.span_singleton_eq_span_singleton.mp
    (ideal_span_eq_of_linearEquiv_quotient_of_mapDomain_eq φ p hp hp_center hf hg he)

/-- Nontriviality transfer along `φ : Γ →* G` and injective `p : K' →* G`. -/
public theorem nontrivial_quotient_of_mapDomain_eq {Γ K' : Type*} [Group Γ] [CommGroup K']
    (φ : Γ →* G) (p : K' →* G) (hp : Function.Injective p) {f : MonoidAlgebra R Γ}
    {f₀ : MonoidAlgebra R K'} (hf : mapDomain φ f = mapDomain p f₀) (hnu : ¬ IsUnit f₀) :
    Nontrivial (MonoidAlgebra R Γ ⧸ Ideal.span {f}) := by
  apply PaperLib.Ideal.nontrivial_quotient_span_singleton_of_ringHom (mapDomainRingHom R φ)
  rw [mapDomainRingHom_apply, hf]
  exact (nontrivial_quotient_span_singleton_mapDomain_iff p hp).mpr hnu

/-- Additive-group bridge for central cyclic quotient classification via `toMultiplicative`. -/
public theorem nonempty_linearEquiv_quotient_span_singleton_toMultiplicative_iff [IsDomain R]
    {A : Type*} [AddCommGroup A] [UniqueSums A] (p : Multiplicative A →* G)
    (hp : Function.Injective p) (hp_center : ∀ a, p a ∈ Subgroup.center G)
    {f g : AddMonoidAlgebra R A} :
    Nonempty ((MonoidAlgebra R G ⧸
        Ideal.span {mapDomain p (_root_.AddMonoidAlgebra.toMultiplicative R A f)})
          ≃ₗ[MonoidAlgebra R G]
      (MonoidAlgebra R G ⧸
        Ideal.span {mapDomain p (_root_.AddMonoidAlgebra.toMultiplicative R A g)})) ↔
      Associated f g := by
  rw [nonempty_linearEquiv_quotient_span_singleton_mapDomain_iff_associated p hp hp_center]
  exact ⟨fun h ↦ by
      simpa using h.map (_root_.AddMonoidAlgebra.toMultiplicative R A).symm.toMonoidHom,
    fun h ↦ h.map (_root_.AddMonoidAlgebra.toMultiplicative R A).toMonoidHom⟩

/-- Additive-group bridge for nontriviality of central cyclic quotients via `toMultiplicative`. -/
public theorem nontrivial_quotient_span_singleton_toMultiplicative_iff
    {A : Type*} [AddCommGroup A] (p : Multiplicative A →* G) (hp : Function.Injective p)
    {f : AddMonoidAlgebra R A} :
    Nontrivial (MonoidAlgebra R G ⧸
        Ideal.span {mapDomain p (_root_.AddMonoidAlgebra.toMultiplicative R A f)}) ↔
      ¬ IsUnit f := by
  rw [nontrivial_quotient_span_singleton_mapDomain_iff p hp]
  exact not_congr ⟨fun h ↦ by simpa using h.map (_root_.AddMonoidAlgebra.toMultiplicative R A).symm,
    fun h ↦ h.map (_root_.AddMonoidAlgebra.toMultiplicative R A)⟩

/-- Additive-group bridge combining pushforward along `φ` and central contraction along `p`. -/
public theorem associated_of_linearEquiv_quotient_toMultiplicative [IsDomain R]
    {Γ A : Type*} [Group Γ] [AddCommGroup A] [UniqueSums A] (φ : Γ →* G)
    (p : Multiplicative A →* G) (hp : Function.Injective p)
    (hp_center : ∀ a, p a ∈ Subgroup.center G) {f g : MonoidAlgebra R Γ}
    {f₀ g₀ : AddMonoidAlgebra R A}
    (hf : mapDomain φ f = mapDomain p (_root_.AddMonoidAlgebra.toMultiplicative R A f₀))
    (hg : mapDomain φ g = mapDomain p (_root_.AddMonoidAlgebra.toMultiplicative R A g₀))
    (he : Nonempty ((MonoidAlgebra R Γ ⧸ Ideal.span {f}) ≃ₗ[MonoidAlgebra R Γ]
      (MonoidAlgebra R Γ ⧸ Ideal.span {g}))) : Associated f₀ g₀ := by
  have hassoc := associated_of_linearEquiv_quotient_of_mapDomain_eq φ p hp hp_center hf hg he
  simpa using hassoc.map (_root_.AddMonoidAlgebra.toMultiplicative R A).symm.toMonoidHom
end CentralQuotients

end MonoidAlgebra

/-! ### 3. Monomial units in additive group rings over `ZMod 2` -/

namespace AddMonoidAlgebra

open _root_.AddMonoidAlgebra

section ZModTwoUnits
variable {A : Type*} [AddGroup A] [TwoUniqueSums A]

private theorem card_support_eq_one_of_mul_eq_one {f g : AddMonoidAlgebra (ZMod 2) A}
    (hfg : f * g = 1) : f.coeff.support.card = 1 := by
  classical
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hf0 : f ≠ 0 := fun h0 ↦ h10 (by simpa [h0] using congrArg (fun p ↦ p.coeff 0) hfg.symm)
  have hg0 : g ≠ 0 := fun h0 ↦ h10 (by simpa [h0] using congrArg (fun p ↦ p.coeff 0) hfg.symm)
  have hf_ne : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hf0)
  have hg_ne : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hg0)
  have hcard : f.coeff.support.card * g.coeff.support.card ≤ 1 := by
    by_contra! hlt
    obtain ⟨p, hp, q, hq, hpq, hu, hv⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card hlt
    rw [Finset.mem_product] at hp hq
    have hsum_eq : ∀ a ∈ f.coeff.support, ∀ b ∈ g.coeff.support,
        UniqueAdd f.coeff.support g.coeff.support a b → a + b = 0 := by
      intro a ha b hb hab
      have hnz : (f * g).coeff (a + b) ≠ 0 := by
        rw [coeff_mul_add_of_uniqueAdd hab]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
      have hmem : a + b ∈ (1 : AddMonoidAlgebra (ZMod 2) A).coeff.support :=
        hfg ▸ Finsupp.mem_support_iff.mpr hnz
      rw [one_def] at hmem
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
    have heq := hu hq.1 hq.2 ((hsum_eq _ hq.1 _ hq.2 hv).trans (hsum_eq _ hp.1 _ hp.2 hu).symm)
    exact hpq (Prod.ext heq.1.symm heq.2.symm)
  exact eq_one_of_mul_le_one_left (Finset.card_pos.mpr hf_ne) (Finset.card_pos.mpr hg_ne) hcard

/-- Over `ZMod 2`, the units of `AddMonoidAlgebra (ZMod 2) A` are precisely `single a 1`. -/
public theorem isUnit_iff_exists_single_zmod_two (f : AddMonoidAlgebra (ZMod 2) A) :
    IsUnit f ↔ ∃ a : A, f = single a 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
      (card_support_eq_one_of_mul_eq_one u.mul_inv)
    have hfu : (u : AddMonoidAlgebra (ZMod 2) A) =
        single a ((u : AddMonoidAlgebra (ZMod 2) A).coeff a) :=
      coeff_inj.mp (Finsupp.support_subset_singleton.mp ha.le)
    have hnz : (u : AddMonoidAlgebra (ZMod 2) A).coeff a ≠ 0 := by
      intro hz
      simp [hz] at hfu
    have hc1 : (u : AddMonoidAlgebra (ZMod 2) A).coeff a = 1 := by
      have hdec : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
      exact hdec _ hnz
    exact ⟨a, by rw [hfu, hc1]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨single a 1, single (-a) 1,
      by simp [single_mul_single, one_def], by simp [single_mul_single, one_def]⟩, rfl⟩

/-- Over `ZMod 2` with `[TwoUniqueSums A]`, `f` and `g` are associates iff `f * single a 1 = g`. -/
public theorem associated_iff_exists_mul_single_zmod_two (f g : AddMonoidAlgebra (ZMod 2) A) :
    Associated f g ↔ ∃ a : A, f * single a 1 = g := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (isUnit_iff_exists_single_zmod_two (u : AddMonoidAlgebra (ZMod 2) A)).mp
      u.isUnit
    exact ⟨a, by rw [← ha, hu]⟩
  · obtain ⟨u, hu⟩ := (isUnit_iff_exists_single_zmod_two (single a 1)).mpr ⟨a, rfl⟩
    exact ⟨u, by rw [hu, ha]⟩
end ZModTwoUnits

end AddMonoidAlgebra

/-! ### 4. Concrete non-vacuity check -/

example :
    let G := Equiv.Perm (Fin 3) × Multiplicative ℤ
    let p : Multiplicative ℤ →* G := MonoidHom.inr (Equiv.Perm (Fin 3)) (Multiplicative ℤ)
    let f₀ : _root_.AddMonoidAlgebra (ZMod 2) ℤ := _root_.AddMonoidAlgebra.single 1 1 + 1
    let g₀ := _root_.MonoidAlgebra.mapDomain p
      (_root_.AddMonoidAlgebra.toMultiplicative (ZMod 2) ℤ f₀)
    (∃ g₁ g₂ : G, g₁ * g₂ ≠ g₂ * g₁) ∧ (∀ z, p z ∈ Subgroup.center G) ∧
      Nontrivial (_root_.MonoidAlgebra (ZMod 2) G ⧸ _root_.Ideal.span {g₀}) := by
  refine ⟨⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), fun h ↦ ?_⟩, ?_, ?_⟩
  · have h0 := congrArg (fun x : Equiv.Perm (Fin 3) × Multiplicative ℤ ↦ x.1 0) h
    simp [Equiv.swap_apply_def] at h0
  · intro z; rw [Subgroup.mem_center_iff]; intro g; ext <;> simp [mul_comm]
  · rw [PaperLib.MonoidAlgebra.nontrivial_quotient_span_singleton_toMultiplicative_iff _
        (Prod.mk_right_injective 1),
      PaperLib.AddMonoidAlgebra.isUnit_iff_exists_single_zmod_two]
    rintro ⟨a, ha⟩
    have h0 := congrArg (fun x : _root_.AddMonoidAlgebra (ZMod 2) ℤ ↦ x.coeff 0) ha
    have h1 := congrArg (fun x : _root_.AddMonoidAlgebra (ZMod 2) ℤ ↦ x.coeff 1) ha
    simp only [_root_.AddMonoidAlgebra.one_def, _root_.AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, _root_.AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h0 h1
    by_cases ha0 : a = 0; · subst ha0; simp at h1
    · simp [ha0] at h0

end PaperLib
