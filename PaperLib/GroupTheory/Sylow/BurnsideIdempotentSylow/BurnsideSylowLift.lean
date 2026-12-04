module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication

import PaperLib.RepresentationTheory.Action.BurnsideTableOfMarks.BurnsideGhostMackey
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.GroupAction.FixedPoints

/-!
# `p`-Perfect Residuals, Fixed-Point Congruences, and Sylow `p`-Lifts in Burnside Rings

Under standard Lean axioms, this module develops the `p`-perfect residual subgroup `O^p(H)` of a
subgroup `H ≤ G`, the mod-`p` Burnside mark congruence `φ_H(a) ≡ φ_{O^p(H)}(a) (mod p)`, and
Sylow `p`-lifts `K_p ≤ N_G(K)` for `p`-perfect subgroups `K ≤ G`.

## Main definitions

- `PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck.pPerfectCore`, `IsPPerfect`: the
  `p`-residual subgroup `O^p(H)` and predicate `O^p(H) = H`.
- `PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck.sylowLiftSubgroup`: Sylow `p`-lift
  `K_p ≤ N_G(K)` for a Sylow `p`-subgroup of `W_G(K)`.

## Main results

- `PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck.pPerfectCore_conj_smul`,
  `pPerfectCore_mono`, `pPerfectCore_idem`: conjugation equivariance, monotonicity, and
  idempotence of `O^p`.
- `PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck.mark_pPerfectCore_modEq`: mod-`p`
  Burnside mark congruence between `H` and `O^p(H)`.
- `PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck.pPerfectCore_sylowLiftSubgroup`,
  `not_dvd_weylCard_sylowLiftSubgroup`, `mark_basis_sylowLiftSubgroup_mod_p_ne_zero`,
  `mark_basis_sylowLiftSubgroup_eq_zero_of_not_le`: Dress prime-specialization properties of
  Sylow `p`-lifts.

## References

- A. W. M. Dress, *A characterisation of solvable groups*, Math. Z. 110 (1969), 213–217.
- A. W. M. Dress, *Notes on the theory of representations of finite groups I*, Bielefeld (1971).
- T. tom Dieck, *Transformation Groups and Representation Theory*, LNM 766, Springer (1979).
-/

public section

open scoped Pointwise

universe u

namespace PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck

/-! ### 1. `p`-Perfect Residuals and Sylow `p`-Lifts in Normalizers -/

section PPerfectCore

variable {G : Type u} [Group G]

/-- The `p`-residual subgroup `O^p(H)` of `H ≤ G` viewed as a subgroup of `G`. -/
@[expose] def pPerfectCore (p : ℕ) (H : Subgroup G) : Subgroup G :=
  (Subgroup.piResidual ({p} : Set ℕ) H).map H.subtype

/-- Unfolding formula for `pPerfectCore`. -/
lemma pPerfectCore_def (p : ℕ) (H : Subgroup G) :
    pPerfectCore p H = (Subgroup.piResidual ({p} : Set ℕ) H).map H.subtype :=
  rfl

/-- Every `p`-perfect residual `O^p(H)` is contained in `H`. -/
lemma pPerfectCore_le (p : ℕ) (H : Subgroup G) : pPerfectCore p H ≤ H :=
  Subgroup.map_subtype_le _

/-- `pPerfectCore p H` is normal inside `H`. -/
instance instNormalSubgroupOfPPerfectCore (p : ℕ) (H : Subgroup G) :
    ((pPerfectCore p H).subgroupOf H).Normal := by
  have heq : (pPerfectCore p H).subgroupOf H = Subgroup.piResidual ({p} : Set ℕ) H := by
    rw [pPerfectCore_def]
    ext x
    simp [Subgroup.mem_subgroupOf]
  rw [heq]
  exact Subgroup.instNormalPiResidual {p} H

/-- Predicate asserting that `H ≤ G` is `p`-perfect (`O^p(H) = H`). -/
@[expose] def IsPPerfect (p : ℕ) (H : Subgroup G) : Prop :=
  pPerfectCore p H = H

/-- Characterization of `IsPPerfect p H` in terms of `Subgroup.piResidual`. -/
@[simp, grind =]
theorem isPPerfect_iff_piResidual_eq_top (p : ℕ) (H : Subgroup G) :
    IsPPerfect p H ↔ Subgroup.piResidual ({p} : Set ℕ) H = ⊤ := by
  unfold IsPPerfect
  rw [pPerfectCore_def]
  constructor
  · intro h
    have hinj := H.subtype_injective
    have hmap :
        (Subgroup.piResidual ({p} : Set ℕ) H).map H.subtype = (⊤ : Subgroup H).map H.subtype := by
      rw [h, Subgroup.map_top, Subgroup.range_subtype]
    exact Subgroup.map_injective hinj hmap
  · intro h
    rw [h, Subgroup.map_top, Subgroup.range_subtype]

/-- Conjugation equivariance of `pPerfectCore`: `O^p(g H g⁻¹) = g O^p(H) g⁻¹`. -/
@[simp, grind =]
theorem pPerfectCore_conj_smul (p : ℕ) (g : G) (H : Subgroup G) :
    pPerfectCore p (MulAut.conj g • H) = MulAut.conj g • pPerfectCore p H := by
  let e : H ≃* ↥(MulAut.conj g • H) :=
    { toFun := fun x ↦ ⟨MulAut.conj g x.1, Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by
        change g⁻¹ * (g * x.1 * g⁻¹) * g ∈ H
        have h1 : g⁻¹ * (g * x.1 * g⁻¹) * g = x.1 := by group
        rw [h1]
        exact x.2)⟩
      invFun := fun y ↦ ⟨MulAut.conj g⁻¹ y.1, by
        simpa [MulAut.conj_apply] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        simp only [MulAut.conj_apply]
        group)
      right_inv := fun y ↦ Subtype.ext (by
        simp only [MulAut.conj_apply]
        group)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul (MulAut.conj g) x₁.1 x₂.1) }
  have hpi := MulEquiv.map_piResidual ({p} : Set ℕ) e
  have hsub : ((Subgroup.piResidual ({p} : Set ℕ) H).map e.toMonoidHom).map
      (MulAut.conj g • H).subtype =
      (pPerfectCore p H).map (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.map_map, pPerfectCore_def, Subgroup.map_map]
    rfl
  rw [pPerfectCore_def, ← hpi]
  exact hsub

/-- `pPerfectCore p` is monotone with respect to subgroup inclusion `K ≤ H`. -/
theorem pPerfectCore_mono [Finite G] {p : ℕ} {K H : Subgroup G} (hKH : K ≤ H) :
    pPerfectCore p K ≤ pPerfectCore p H := by
  rw [pPerfectCore_def, pPerfectCore_def]
  intro x hx
  rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
  let ι : K →* H := Subgroup.inclusion hKH
  have hle :
      Subgroup.piResidual ({p} : Set ℕ) K ≤ (Subgroup.piResidual ({p} : Set ℕ) H).comap ι := by
    refine Subgroup.piResidual_le_of_isPiGroup_quotient ?_
    let N : Subgroup H := Subgroup.piResidual ({p} : Set ℕ) H
    have _ : (N.comap ι).Normal := Subgroup.Normal.comap (Subgroup.instNormalPiResidual {p} H) ι
    let q : K ⧸ N.comap ι →* H ⧸ N := QuotientGroup.map (N.comap ι) N ι le_rfl
    have hqinj : Function.Injective q := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro z hz
      induction z using Quotient.inductionOn' with | h k =>
        change QuotientGroup.mk (ι k) = 1 at hz
        rw [QuotientGroup.eq_one_iff] at hz
        change QuotientGroup.mk k ∈ (⊥ : Subgroup (K ⧸ N.comap ι))
        rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
        exact hz
    have _ : Finite H := Subtype.finite
    exact IsPiGroup.of_injective
      (Subgroup.isPiGroup_quotient_piResidual {p} H) q hqinj
  have hyH : ι y ∈ Subgroup.piResidual ({p} : Set ℕ) H := hle hy
  exact Subgroup.mem_map.mpr ⟨ι y, hyH, rfl⟩

/-- Idempotence of `pPerfectCore` for finite subgroups: `O^p(O^p(H)) = O^p(H)`. -/
@[simp, grind =]
theorem pPerfectCore_idem [Finite G] (p : ℕ) (H : Subgroup G) :
    pPerfectCore p (pPerfectCore p H) = pPerfectCore p H := by
  let _ : Finite H := Subtype.finite
  let _ : Finite (pPerfectCore p H) := Subtype.finite
  apply le_antisymm (pPerfectCore_le p _)
  let K := pPerfectCore p H
  let KH : Subgroup H := Subgroup.piResidual ({p} : Set ℕ) H
  let MK : Subgroup K := Subgroup.piResidual ({p} : Set ℕ) K
  let i : K ≃* KH :=
    { toFun := fun x ↦ ⟨⟨x.1, pPerfectCore_le p H x.2⟩, by
        have hx := x.2
        change x.1 ∈ KH.map H.subtype at hx
        rcases Subgroup.mem_map.mp hx with ⟨y, hy, hyx⟩
        have hy' : (⟨x.1, pPerfectCore_le p H x.2⟩ : H) = y := Subtype.ext hyx.symm
        simpa [hy'] using hy⟩
      invFun := fun y ↦ ⟨y.1, Subgroup.mem_map.mpr ⟨y, y.2, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let MH : Subgroup H := (MK.map i.toMonoidHom).map KH.subtype
  have hMK_eq : MK.map (i : K →* KH) = Subgroup.piResidual ({p} : Set ℕ) KH :=
    MulEquiv.map_piResidual ({p} : Set ℕ) i
  have hMH_norm : MH.Normal := by
    have hKH_norm : KH.Normal := Subgroup.instNormalPiResidual {p} H
    have hMH_eq : MH = (Subgroup.piResidual ({p} : Set ℕ) KH).map KH.subtype := by
      change (MK.map (i : K →* KH)).map KH.subtype = _
      rw [hMK_eq]
    rw [hMH_eq]
    exact ⟨fun n hn h ↦ by
      rcases Subgroup.mem_map.mp hn with ⟨x, hx, rfl⟩
      let φ : KH ≃* KH :=
        { toFun := fun u ↦ ⟨h * u.1 * h⁻¹, hKH_norm.conj_mem u.1 u.2 h⟩
          invFun := fun u ↦ ⟨h⁻¹ * u.1 * h, by
            simpa using hKH_norm.conj_mem u.1 u.2 h⁻¹⟩
          left_inv := fun u ↦ Subtype.ext (by group)
          right_inv := fun u ↦ Subtype.ext (by group)
          map_mul' := fun u v ↦ Subtype.ext (by
            simp only [Subgroup.coe_mul]
            group) }
      have hx' : φ x ∈ Subgroup.piResidual ({p} : Set ℕ) KH := by
        rw [← φ.map_piResidual ({p} : Set ℕ)]
        exact Subgroup.mem_map_of_mem _ hx
      exact Subgroup.mem_map.mpr ⟨φ x, hx', rfl⟩⟩
  have hquot_pi : IsPiGroup ({p} : Set ℕ) (H ⧸ MH) := by
    let KH_q : Subgroup (H ⧸ MH) := KH.map (QuotientGroup.mk' MH)
    have _ : KH_q.Normal := Subgroup.Normal.map (Subgroup.instNormalPiResidual {p} H) _
      (QuotientGroup.mk'_surjective MH)
    have hN_pi : IsPiGroup ({p} : Set ℕ) KH_q := by
      let g : K →* KH_q :=
        { toFun := fun x ↦ ⟨QuotientGroup.mk' MH (i x).1,
            Subgroup.mem_map_of_mem (QuotientGroup.mk' MH) (i x).2⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a b ↦ Subtype.ext (by simp) }
      have hgsurj : Function.Surjective g := by
        rintro ⟨_, ⟨h, hh, rfl⟩⟩
        exact ⟨i.symm ⟨h, hh⟩, Subtype.ext rfl⟩
      have hker : MK ≤ g.ker := by
        intro x hx
        rw [MonoidHom.mem_ker, Subtype.ext_iff]
        change QuotientGroup.mk' MH (i x).1 = 1
        exact (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.mem_map.mpr ⟨i x, Subgroup.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)
      let q : K ⧸ MK →* KH_q := QuotientGroup.lift MK g hker
      have hqsurj : Function.Surjective q := fun y ↦ by
        obtain ⟨x, rfl⟩ := hgsurj y
        exact ⟨QuotientGroup.mk x, rfl⟩
      exact (Subgroup.isPiGroup_quotient_piResidual {p} K).of_surjective q hqsurj
    have hQ_pi : IsPiGroup ({p} : Set ℕ) ((H ⧸ MH) ⧸ KH_q) := by
      let ψ : H ⧸ KH →* (H ⧸ MH) ⧸ KH_q :=
        QuotientGroup.lift KH ((QuotientGroup.mk' KH_q).comp (QuotientGroup.mk' MH)) fun h hh ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
          exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem _ hh)
      have hψsurj : Function.Surjective ψ := by
        intro z
        induction z using Quotient.inductionOn' with | h q =>
          induction q using Quotient.inductionOn' with | h h =>
            exact ⟨QuotientGroup.mk h, rfl⟩
      exact (Subgroup.isPiGroup_quotient_piResidual {p} H).of_surjective ψ hψsurj
    exact IsPiGroup.of_subgroup_of_quotient hN_pi hQ_pi
  have hKH_le_MH : KH ≤ MH := Subgroup.piResidual_le_of_isPiGroup_quotient hquot_pi
  intro x hx
  have hx' := hx
  change x ∈ KH.map H.subtype at hx'
  rcases Subgroup.mem_map.mp hx' with ⟨y, hy, rfl⟩
  have hyMH := hKH_le_MH hy
  rcases Subgroup.mem_map.mp hyMH with ⟨z, hz, hyz⟩
  rcases Subgroup.mem_map.mp hz with ⟨w, hw, rfl⟩
  have hwy : (w : G) = (y : G) := by
    have h1 : (i w : H) = y := hyz
    exact congrArg Subtype.val h1
  exact Subgroup.mem_map.mpr ⟨w, hw, hwy⟩

/-- Every `pPerfectCore p H` is `p`-perfect. -/
theorem isPPerfect_pPerfectCore [Finite G] (p : ℕ) (H : Subgroup G) :
    IsPPerfect p (pPerfectCore p H) :=
  pPerfectCore_idem p H

end PPerfectCore

/-! ### 1b. `p`-Group Fixed-Point Congruence and Sylow `p`-Lifts -/

section SylowLiftAndCongruence
open BurnsideRing (basis mark mark_basis mark_ofMulAction ofMulAction_quotient)
open PaperLib.RepresentationTheory.Action (weylCard_eq_index_normalizer)
variable {G : Type u} [Group G]

/-- The trivial subgroup is `p`-perfect for every `p`. -/
theorem isPPerfect_bot (p : ℕ) : IsPPerfect p (⊥ : Subgroup G) :=
  le_antisymm (pPerfectCore_le p ⊥) bot_le

/-- The quotient `H / O^p(H)` is a `p`-group for every subgroup `H ≤ G`. -/
theorem pPerfectCore_quotient_isPGroup [Finite G] (p : ℕ) [Fact p.Prime] (H : Subgroup G) :
    IsPGroup p (H ⧸ (pPerfectCore p H).subgroupOf H) := by
  have heq : (pPerfectCore p H).subgroupOf H = Subgroup.piResidual ({p} : Set ℕ) H :=
    Subgroup.ext fun x ↦ by simp [pPerfectCore_def, Subgroup.mem_subgroupOf]
  have _ : Finite H := Subtype.finite; exact (isPiGroup_singleton_iff_isPGroup.mp
    (Subgroup.isPiGroup_quotient_piResidual {p} H)).of_equiv
    (QuotientGroup.quotientMulEquivOfEq heq.symm)

/-- Any subgroup whose order is coprime to `p` is `p`-perfect. -/
theorem isPPerfect_of_coprime_card [Finite G] {p : ℕ} {H : Subgroup G}
    (hp : (Nat.card H).Coprime p) : IsPPerfect p H := by
  rw [isPPerfect_iff_piResidual_eq_top]; have _ : Finite H := Subtype.finite
  let N := Subgroup.piResidual ({p} : Set ℕ) H
  refine Subgroup.index_eq_one.mp (Subgroup.index_eq_card N ▸ by_contra fun hne ↦ ?_)
  have hq := Nat.minFac_prime hne; have hqp : (Nat.card (H ⧸ N)).minFac = p := by
    simpa using (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_quotient_piResidual {p} H))
      _ hq (Nat.minFac_dvd _)
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hp ((Nat.minFac_dvd _).trans
    ⟨Nat.card N, Subgroup.card_eq_card_quotient_mul_card_subgroup N⟩) (hqp ▸ dvd_refl p))

/-- For any finite `G`-set `X`, `|(X^{O^p(H)})| ≡ |X^H| [MOD p]`. -/
theorem natCard_fixedPointsSet_pPerfectCore_modEq [Finite G] (p : ℕ) [Fact p.Prime]
    (H : Subgroup G) (X : Type*) [MulAction G X] [Finite X] :
    Nat.card (MulAction.fixedPointsSet (pPerfectCore p H) X) ≡
      Nat.card (MulAction.fixedPointsSet H X) [MOD p] := by
  let N := (pPerfectCore p H).subgroupOf H; let _ : MulAction H X := MulAction.compHom X H.subtype
  have e₁ : MulAction.fixedPointsSet (pPerfectCore p H) X ≃ MulAction.fixedPoints N X :=
    Equiv.subtypeEquivRight fun x ↦ by
      simp only [MulAction.mem_fixedPointsSet_iff, MulAction.mem_fixedPoints]
      exact ⟨fun hx ⟨h, hh⟩ ↦ hx h.1 hh, fun hx g hg ↦ hx ⟨⟨g, pPerfectCore_le p H hg⟩, hg⟩⟩
  have e₂ : MulAction.fixedPointsSet H X ≃
      MulAction.fixedPoints (H ⧸ N) (MulAction.fixedPoints N X) :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, fun ⟨h, _⟩ ↦ hx h.1 h.2⟩, fun q ↦ Quotient.inductionOn' q fun h ↦
      Subtype.ext (hx h.1 h.2)⟩, fun ⟨⟨x, _⟩, hxQ⟩ ↦ ⟨x, fun h hh ↦ congrArg Subtype.val
        (hxQ (QuotientGroup.mk ⟨h, hh⟩))⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e₁, Nat.card_congr e₂]
  exact (pPerfectCore_quotient_isPGroup p H).card_modEq_card_fixedPoints _

/-- The Burnside mark at `H` is congruent modulo `p` to the Burnside mark at `O^p(H)`. -/
theorem mark_pPerfectCore_modEq [Finite G] (p : ℕ) [Fact p.Prime] (H : Subgroup G)
    (a : BurnsideRing G) : (BurnsideRing.totalMarkRingHom a (OrbitType.mk H) : ZMod p) =
      (BurnsideRing.totalMarkRingHom a (OrbitType.mk (pPerfectCore p H)) : ZMod p) := by
  rw [← BurnsideRing.sum_coeff_smul_basis a]; simp only [map_sum, Finset.sum_apply, map_zsmul,
    Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun oL _ ↦ congrArg _ ?_
  induction oL using OrbitType.ind with | h L =>
  simp only [BurnsideRing.totalMarkRingHom_apply, ← ofMulAction_quotient L, mark_ofMulAction,
    Int.cast_natCast]; exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (natCard_fixedPointsSet_pPerfectCore_modEq p H (G ⧸ L)).symm

/-- Orbit-type representative version of `mark_pPerfectCore_modEq`. -/
theorem mark_out_pPerfectCore_modEq [Finite G] (p : ℕ) [Fact p.Prime] (o : OrbitType G)
    (a : BurnsideRing G) : (mark o a : ZMod p) =
      (mark (OrbitType.mk (pPerfectCore p o.out)) a : ZMod p) := by
  simpa only [BurnsideRing.totalMarkRingHom_apply, OrbitType.mk_out] using
    mark_pPerfectCore_modEq p o.out a

/-- The Sylow `p`-lift `K_p ≤ N_G(K)` for a Sylow `p`-subgroup `P` of `W_G(K)`. -/
@[expose] def sylowLiftSubgroup (p : ℕ) (K : Subgroup G)
    (P : Sylow p K.WeylGroup) : Subgroup G := ((P : Subgroup K.WeylGroup).comap
  K.normalizerQuotientMk).map (Subgroup.normalizer (K : Set G)).subtype

/-- Unfolding formula for `sylowLiftSubgroup`. -/
lemma sylowLiftSubgroup_def (p : ℕ) (K : Subgroup G) (P : Sylow p K.WeylGroup) :
    sylowLiftSubgroup p K P = ((P : Subgroup K.WeylGroup).comap K.normalizerQuotientMk).map
      (Subgroup.normalizer (K : Set G)).subtype := rfl

/-- Membership characterization for `sylowLiftSubgroup`. -/
@[grind =] lemma mem_sylowLiftSubgroup_iff (p : ℕ) (K : Subgroup G)
    (P : Sylow p K.WeylGroup) {x : G} : x ∈ sylowLiftSubgroup p K P ↔
      ∃ hx : x ∈ Subgroup.normalizer (K : Set G), K.normalizerQuotientMk ⟨x, hx⟩ ∈ P := by
  rw [sylowLiftSubgroup_def, Subgroup.mem_map]
  exact ⟨fun ⟨⟨_, hy⟩, hyP, rfl⟩ ↦ ⟨hy, hyP⟩, fun ⟨hx, hxP⟩ ↦ ⟨⟨x, hx⟩, hxP, rfl⟩⟩

/-- `sylowLiftSubgroup p K P` is contained in `N_G(K)`. -/
lemma sylowLiftSubgroup_le_normalizer (p : ℕ) (K : Subgroup G)
    (P : Sylow p K.WeylGroup) : sylowLiftSubgroup p K P ≤ Subgroup.normalizer (K : Set G) :=
  Subgroup.map_subtype_le _

/-- Every subgroup `K` is contained in its Sylow `p`-lift `sylowLiftSubgroup p K P`. -/
theorem le_sylowLiftSubgroup (p : ℕ) (K : Subgroup G) (P : Sylow p K.WeylGroup) :
    K ≤ sylowLiftSubgroup p K P := fun k hk ↦ (mem_sylowLiftSubgroup_iff p K P).mpr
  ⟨Subgroup.le_normalizer hk, ((K.normalizerQuotientMk_eq_one_iff
    ⟨k, Subgroup.le_normalizer hk⟩).mpr hk).symm ▸ P.one_mem⟩

/-- For `p`-perfect `K`, `O^p(K_p) = K`. -/
theorem pPerfectCore_sylowLiftSubgroup [Finite G] {p : ℕ} [Fact p.Prime] {K : Subgroup G}
    (hK : IsPPerfect p K) (P : Sylow p K.WeylGroup) :
    pPerfectCore p (sylowLiftSubgroup p K P) = K := by
  let Kp := sylowLiftSubgroup p K P; have _ : Finite Kp := Subtype.finite
  refine le_antisymm ?_ (hK.symm.trans_le (pPerfectCore_mono (le_sylowLiftSubgroup p K P)))
  have _ : (Subgroup.comap Kp.subtype K).Normal := ⟨fun n hn g ↦ (Subgroup.mem_normalizer_iff.mp
    (sylowLiftSubgroup_le_normalizer p K P g.2) n).mp hn⟩; let f : Kp →* P :=
    { toFun := fun x ↦ ⟨K.normalizerQuotientMk ⟨x.1, sylowLiftSubgroup_le_normalizer p K P x.2⟩,
        ((mem_sylowLiftSubgroup_iff p K P).mp x.2).choose_spec⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul K.normalizerQuotientMk ⟨a.1, _⟩ ⟨b.1, _⟩) }
  have hfs : Function.Surjective f := fun ⟨w, hw⟩ ↦
    let ⟨⟨x, hx⟩, h⟩ := K.normalizerQuotientMk_surjective w
    ⟨⟨x, (mem_sylowLiftSubgroup_iff p K P).mpr ⟨hx, h ▸ hw⟩⟩, Subtype.ext h⟩
  have hfk : f.ker = Subgroup.comap Kp.subtype K := Subgroup.ext fun x ↦
    (MonoidHom.mem_ker.trans Subtype.ext_iff).trans (K.normalizerQuotientMk_eq_one_iff _)
  rw [pPerfectCore_def]; exact Subgroup.map_le_iff_le_comap.mpr
    (Subgroup.piResidual_le_of_isPiGroup_quotient (isPiGroup_singleton_iff_isPGroup.mpr
      (P.isPGroup.of_equiv ((QuotientGroup.quotientMulEquivOfEq hfk.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hfs)).symm)))

/-- If `K` is `p`-perfect, then `N_G(K_p) ≤ N_G(K)`. -/
theorem normalizer_sylowLiftSubgroup_le [Finite G] {p : ℕ} [Fact p.Prime] {K : Subgroup G}
    (hK : IsPPerfect p K) (P : Sylow p K.WeylGroup) :
    Subgroup.normalizer (sylowLiftSubgroup p K P : Set G) ≤ Subgroup.normalizer (K : Set G) :=
  fun g hg ↦ (Subgroup.conjAct_pointwise_smul_iff (H := K)).mp (by
    have hc : MulAut.conj g • sylowLiftSubgroup p K P = sylowLiftSubgroup p K P :=
      (Subgroup.conjAct_pointwise_smul_iff (H := sylowLiftSubgroup p K P)).mpr hg
    change MulAut.conj g • K = K
    rw [← pPerfectCore_sylowLiftSubgroup hK P, ← pPerfectCore_conj_smul, hc])

/-- For `p`-perfect `K`, `p` does not divide `|W_G(K_p)|`. -/
theorem not_dvd_weylCard_sylowLiftSubgroup [Finite G] {p : ℕ} [Fact p.Prime] {K : Subgroup G}
    (hK : IsPPerfect p K) (P : Sylow p K.WeylGroup) :
    ¬ p ∣ Nat.card (sylowLiftSubgroup p K P).WeylGroup := by
  let Kp := sylowLiftSubgroup p K P; let N := Subgroup.normalizer (K : Set G)
  rw [← OrbitType.weylCard_mk, weylCard_eq_index_normalizer]
  have hdvd : Kp.relIndex (Subgroup.normalizer (Kp : Set G)) ∣ Kp.relIndex N := ⟨_,
    (Subgroup.relIndex_mul_relIndex Kp _ N Subgroup.le_normalizer
      (normalizer_sylowLiftSubgroup_le hK P)).symm⟩
  have hcomap : Kp.subgroupOf N = (P : Subgroup K.WeylGroup).comap K.normalizerQuotientMk :=
    Subgroup.ext fun ⟨_, hx⟩ ↦ by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, mem_sylowLiftSubgroup_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
  have hidx : Kp.relIndex N = (P : Subgroup K.WeylGroup).index := by
    change (Kp.subgroupOf N).index = _; rw [hcomap]
    exact Subgroup.index_comap_of_surjective _ K.normalizerQuotientMk_surjective
  exact fun h ↦ P.not_dvd_index (hidx ▸ h.trans hdvd)

private lemma conj_normalizer_sylowLiftSubgroup {p : ℕ}
    {K : Subgroup G} (P : Sylow p K.WeylGroup) {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) : MulAut.conj g • sylowLiftSubgroup p K P =
      sylowLiftSubgroup p K ((K.normalizerQuotientMk ⟨g, hg⟩) • P) := by
  let N := Subgroup.normalizer (K : Set G); let mk := K.normalizerQuotientMk; ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, show (MulAut.conj g)⁻¹ • x = g⁻¹ * x * g
    from rfl, mem_sylowLiftSubgroup_iff, mem_sylowLiftSubgroup_iff]
  have hn : g⁻¹ * x * g ∈ N ↔ x ∈ N := ⟨fun h ↦ (by group : g * (g⁻¹ * x * g) * g⁻¹ = x) ▸
    N.mul_mem (N.mul_mem hg h) (N.inv_mem hg), fun h ↦ N.mul_mem (N.mul_mem (N.inv_mem hg) h) hg⟩
  have hs (w y : K.WeylGroup) : y ∈ w • P ↔ w⁻¹ * y * w ∈ P := by
    rw [Sylow.smul_def]; change y ∈ MulAut.conj w • (P : Subgroup K.WeylGroup) ↔ _
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; rfl
  have hc (h1 hx) : (mk ⟨g, hg⟩)⁻¹ * mk ⟨x, hx⟩ * mk ⟨g, hg⟩ = mk ⟨g⁻¹ * x * g, h1⟩ := by
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hn.mp h1, (hs _ _).mpr ((hc h1 (hn.mp h1)).symm ▸ h2)⟩,
    fun ⟨hx, h2⟩ ↦ ⟨hn.mpr hx, (hc (hn.mpr hx) hx) ▸ (hs _ _).mp h2⟩⟩

/-- For `p`-perfect `K` and any Sylow `p`-lift `K_p`, `n(K, K_p) ≡ 1 [MOD p]`. -/
theorem subconjugateCount_sylowLiftSubgroup_modEq_one [Finite G] {p : ℕ} [Fact p.Prime]
    {K : Subgroup G} (hK : IsPPerfect p K) (P : Sylow p K.WeylGroup) :
    OrbitType.subconjugateCount (OrbitType.mk K)
      (OrbitType.mk (sylowLiftSubgroup p K P)) ≡ 1 [MOD p] := by
  rw [OrbitType.subconjugateCount_mk]; let Kp := sylowLiftSubgroup p K P
  let f : Sylow p K.WeylGroup → {M : Subgroup G // OrbitType.mk M = OrbitType.mk Kp ∧ K ≤ M} :=
    fun Q ↦ ⟨sylowLiftSubgroup p K Q, by
      obtain ⟨w, rfl⟩ := MulAction.exists_smul_eq K.WeylGroup P Q
      obtain ⟨⟨g, hg⟩, rfl⟩ := K.normalizerQuotientMk_surjective w
      rw [← conj_normalizer_sylowLiftSubgroup P hg]; exact OrbitType.mk_conj_smul g Kp,
      le_sylowLiftSubgroup p K Q⟩
  have hfi : Function.Injective f := fun Q₁ Q₂ hQ ↦ by
    have hsub : sylowLiftSubgroup p K Q₁ = sylowLiftSubgroup p K Q₂ := congrArg Subtype.val hQ
    ext w; obtain ⟨⟨x, hx⟩, rfl⟩ := K.normalizerQuotientMk_surjective w
    have hiff : x ∈ sylowLiftSubgroup p K Q₁ ↔ x ∈ sylowLiftSubgroup p K Q₂ := by rw [hsub]
    rw [mem_sylowLiftSubgroup_iff, mem_sylowLiftSubgroup_iff] at hiff
    exact ⟨fun hw ↦ (hiff.mp ⟨hx, hw⟩).choose_spec, fun hw ↦ (hiff.mpr ⟨hx, hw⟩).choose_spec⟩
  have hfs : Function.Surjective f := fun ⟨M, hconj, hKM⟩ ↦ by
    obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp hconj.symm
    have hKle : K ≤ MulAut.conj g • K := hK.symm.trans_le ((pPerfectCore_mono hKM).trans
      (by rw [← hg, pPerfectCore_conj_smul, pPerfectCore_sylowLiftSubgroup hK P]))
    have hgN : g ∈ Subgroup.normalizer (K : Set G) := (Subgroup.conjAct_pointwise_smul_iff
      (H := K)).mp (Subgroup.eq_of_le_of_card_ge hKle
        ((Subgroup.IsConjugate.card_eq ⟨g, rfl⟩).ge)).symm
    exact ⟨(K.normalizerQuotientMk ⟨g, hgN⟩) • P, Subtype.ext
      ((conj_normalizer_sylowLiftSubgroup P hgN).symm.trans hg)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hfi, hfs⟩)]; exact card_sylow_modEq_one p K.WeylGroup

/-- The Burnside mark of `[G / K_p]` at a `p`-perfect subgroup `K` is non-zero modulo `p`. -/
theorem mark_basis_sylowLiftSubgroup_mod_p_ne_zero [Finite G] {p : ℕ} [Fact p.Prime]
    {K : Subgroup G} (hK : IsPPerfect p K) (P : Sylow p K.WeylGroup) : (mark
      (OrbitType.mk K) (basis (OrbitType.mk (sylowLiftSubgroup p K P))) : ZMod p) ≠ 0 := by
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (subconjugateCount_sylowLiftSubgroup_modEq_one hK P); rw [Nat.cast_one] at h1
  rw [mark_basis, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, h1, one_mul,
    OrbitType.weylCard_mk]
  exact fun h0 ↦ not_dvd_weylCard_sylowLiftSubgroup hK P ((ZMod.natCast_eq_zero_iff _ _).mp h0)

/-- If `O^p(L)` is not subconjugate to `p`-perfect `K`, `mark (mk L) [G / K_p] = 0`. -/
theorem mark_basis_sylowLiftSubgroup_eq_zero_of_not_le [Finite G] {p : ℕ} [Fact p.Prime]
    {K L : Subgroup G} (hK : IsPPerfect p K) (P : Sylow p K.WeylGroup)
    (hL : ¬ OrbitType.mk (pPerfectCore p L) ≤ OrbitType.mk K) :
    mark (OrbitType.mk L) (basis (OrbitType.mk (sylowLiftSubgroup p K P))) = 0 := by
  rw [mark_basis, OrbitType.subconjugateCount_eq_zero_of_not_le, Nat.cast_zero, zero_mul]
  intro hle; obtain ⟨g, hg⟩ := OrbitType.mk_le_mk_iff.mp hle
  refine hL (OrbitType.mk_le_mk_iff.mpr ⟨g, ?_⟩); rw [← pPerfectCore_conj_smul]
  exact (pPerfectCore_mono hg).trans (pPerfectCore_sylowLiftSubgroup hK P).le

end SylowLiftAndCongruence

end PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck
