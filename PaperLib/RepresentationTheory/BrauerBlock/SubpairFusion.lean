module

public import PaperLib.GroupTheory.PGroup.SubgroupFusion.Saturated
public import PaperLib.RepresentationTheory.BrauerBlock.BrauerPair
public import PaperLib.RepresentationTheory.BrauerBlock.SchurGroupAlgebra

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Block Fusion Systems, Brauer Third Main Identification, and the Block-Exoticity Conjecture

Constructs the modular block fusion system `MonoidAlgebra.blockFusion`
($\mathcal{F}_{(P, e_P)}(G, b)$) on a defect group $P$ of a block $b$ of $F[G]$, proves Brauer's
Third Main identification $\mathcal{F}_{(P, e_P)}(G, b_0(G)) = \mathcal{F}_P(G)$, establishes
invariance under scalar extensions between algebraically closed fields and under group isomorphisms,
and defines the canonical Layer 3 open conjecture `Prop` `SubgroupFusion.BlockExoticConjecture`
(`Aschbacher--Kessar--Oliver` IV.7.1, `Craven` 9.4) together with (under standard Lean axioms)
conditional lemmas and
`[Nontrivial]` witnesses.

## Main declarations

* `MonoidAlgebra.blockSubpair`, `MonoidAlgebra.blockFusion`, `MonoidAlgebra.blockFusion_hom_iff`:
  the unique `b`-Brauer pair `(Q, blockSubpair p hbp Q) ≤ (P, eP)` for `Q ≤ P` and the block fusion
  category $\mathcal{F}_{(P, e_P)}(G, b)$ (`SubgroupFusion P`).
* `MonoidAlgebra.blockFusion_principalBlockIdempotent_eq_ofSubgroup`: Brauer's Third Main
  identification $\mathcal{F}_{(P, b_0(C_G(P)))}(G, b_0(G)) = \mathcal{F}_P(G)$ for any
  $p$-subgroup $P \le G$.
* `MonoidAlgebra.blockFusion_mapRingHom_eq`, `MonoidAlgebra.blockFusionMapEquiv`:
  scalar-extension invariance and group-isomorphism transport of `blockFusion`.
* `SubgroupFusion.IsBlockRealizable`, `SubgroupFusion.isBlockRealizable_iff_exists_of_isAlgClosed`,
  `SubgroupFusion.isBlockRealizable_iff_exists_field_group`, `SubgroupFusion.IsBlockExotic`,
  `SubgroupFusion.IsRealizable.isBlockRealizable`, `SubgroupFusion.IsBlockExotic.isExotic`,
  `SubgroupFusion.BlockExoticConjectureAt`, `SubgroupFusion.BlockExoticConjecture`:
  block-realizability, block-exoticity, and the canonical open conjecture `Prop`.
* `MonoidAlgebra.blockFusion_principalBlockIdempotent_perm_fin_three_witness`,
  `SubgroupFusion.isBlockRealizable_ofSubgroup_top_zmod`,
  `SubgroupFusion.not_isBlockExotic_ofSubgroup_top_zmod`,
  `SubgroupFusion.blockExoticConjectureAt_ofSubgroup_top_zmod`: `[Nontrivial]` positive and
  negative witnesses.
-/

@[expose] public section

open scoped MonoidAlgebra MonoidAlgebra.Conj Pointwise

namespace MonoidAlgebra

/-! ### 1. The Block Fusion System $\mathcal{F}_{(P, e_P)}(G, b)$ and Brauer Third Main -/

section BlockFusion

variable {F G : Type*} [Field F] [Group G] [Finite G]

/-- For a `$b$-Brauer pair` `(P, eP)` and a subgroup `Q ≤ P`, the unique local block idempotent
`e_Q : F[C_G(Q)]` such that `(Q, e_Q) ≤ (P, eP)`. -/
noncomputable def blockSubpair (p : ℕ) [Fact p.Prime] [CharP F p] {b : F[G]}
    {P : Subgroup G} {eP : F[Subgroup.centralizer (P : Set G)]}
    (hbp : IsBrauerPair p b P eP) (Q : Subgroup P) :
    F[Subgroup.centralizer ((Q.map P.subtype : Subgroup G) : Set G)] :=
  (existsUnique_isSubpairLe hbp (Subgroup.map_subtype_le Q)).exists.choose

/-- The canonical local idempotent `blockSubpair p hbp Q` forms a subpair `(Q, e_Q) ≤ (P, eP)`. -/
theorem isSubpairLe_blockSubpair (p : ℕ) [Fact p.Prime] [CharP F p] {b : F[G]}
    {P : Subgroup G} {eP : F[Subgroup.centralizer (P : Set G)]}
    (hbp : IsBrauerPair p b P eP) (Q : Subgroup P) :
    IsSubpairLe p b (Q.map P.subtype) (blockSubpair p hbp Q) P eP :=
  (existsUnique_isSubpairLe hbp (Subgroup.map_subtype_le Q)).exists.choose_spec

/-- Uniqueness of `blockSubpair`: any subpair `(Q, e) ≤ (P, eP)` satisfies
`blockSubpair p hbp Q = e`. -/
theorem blockSubpair_eq_of_isSubpairLe {p : ℕ} [Fact p.Prime] [CharP F p] {b : F[G]}
    {P : Subgroup G} {eP : F[Subgroup.centralizer (P : Set G)]}
    (hbp : IsBrauerPair p b P eP) {Q : Subgroup P}
    {e : F[Subgroup.centralizer ((Q.map P.subtype : Subgroup G) : Set G)]}
    (h : IsSubpairLe p b (Q.map P.subtype) e P eP) :
    blockSubpair p hbp Q = e :=
  (existsUnique_isSubpairLe hbp (Subgroup.map_subtype_le Q)).unique
    (isSubpairLe_blockSubpair p hbp Q) h

/-- For every `Q ≤ P`, `(Q, blockSubpair p hbp Q)` is a `b`-Brauer pair. -/
theorem blockSubpair_isBrauerPair (p : ℕ) [Fact p.Prime] [CharP F p] {b : F[G]}
    {P : Subgroup G} {eP : F[Subgroup.centralizer (P : Set G)]}
    (hbp : IsBrauerPair p b P eP) (Q : Subgroup P) :
    IsBrauerPair p b (Q.map P.subtype) (blockSubpair p hbp Q) :=
  (isSubpairLe_blockSubpair p hbp Q).isBrauerPair_left

private lemma blockSubpair_range_eq {p : ℕ} [Fact p.Prime] [CharP F p] {b : F[G]}
    {P : Subgroup G} {eP : F[Subgroup.centralizer (P : Set G)]}
    (hbp : IsBrauerPair p b P eP) {Q R : Subgroup P} {φ : Q →* R} {g : G}
    (hg : ∀ x : Q, (φ x : G) = g * (x : G) * g⁻¹)
    (hsub : IsSubpairLe p b (MulAut.conj g • Q.map P.subtype)
      (domCongr F F (Subgroup.centralizerConjEquiv g (Q.map P.subtype)) (blockSubpair p hbp Q))
      (R.map P.subtype) (blockSubpair p hbp R)) :
    let Im := (R.subtype.comp φ).range
    ∃ hImMap : Im.map P.subtype = MulAut.conj g • Q.map P.subtype,
      ∀ c : Subgroup.centralizer ((Im.map P.subtype : Subgroup G) : Set G),
        (blockSubpair p hbp Im).coeff c =
          (domCongr F F (Subgroup.centralizerConjEquiv g (Q.map P.subtype))
            (blockSubpair p hbp Q)).coeff ⟨c.1, hImMap ▸ c.2⟩ := by
  intro Im
  have hImMap : Im.map P.subtype = MulAut.conj g • Q.map P.subtype := by
    ext z
    simp only [Im, Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply,
      Subgroup.coe_subtype, Subgroup.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨w, ⟨q, hqw⟩, rfl⟩
      refine ⟨q.1, ⟨q, q.2, rfl⟩, ?_⟩
      change g * (q.1 : G) * g⁻¹ = (w : G)
      rw [← hqw]
      exact (hg q).symm
    · rintro ⟨w, ⟨q, hqQ, rfl⟩, rfl⟩
      refine ⟨φ ⟨q, hqQ⟩, ⟨⟨q, hqQ⟩, Subtype.ext rfl⟩, ?_⟩
      change (φ ⟨q, hqQ⟩ : G) = g * (q : G) * g⁻¹
      exact hg ⟨q, hqQ⟩
  refine ⟨hImMap, fun c ↦ ?_⟩
  have heIm : blockSubpair p hbp Im =
      domCongr F F (MulEquiv.subgroupCongr
          (congrArg (fun S : Subgroup G ↦ Subgroup.centralizer (S : Set G)) hImMap.symm))
        (domCongr F F (Subgroup.centralizerConjEquiv g (Q.map P.subtype))
          (blockSubpair p hbp Q)) := by
    refine blockSubpair_eq_of_isSubpairLe hbp ?_
    have h1 := hsub.trans (isSubpairLe_blockSubpair p hbp R)
    exact h1.congr hImMap.symm rfl (fun d ↦ by
      rw [coeff_domCongr]
      congr 1) (fun _ ↦ rfl)
  rw [heIm, coeff_domCongr]
  congr 1

/-- The **block fusion system** $\mathcal{F}_{(P, e_P)}(G, b)$ on `P` associated to a
`$b$-Brauer pair` `(P, eP)` over a field `F` of characteristic `p`. -/
noncomputable def blockFusion (p : ℕ) [Fact p.Prime] [CharP F p] {b : F[G]}
    {P : Subgroup G} {eP : F[Subgroup.centralizer (P : Set G)]}
    (hbp : IsBrauerPair p b P eP) : PaperLib.SubgroupFusion P where
  homSet Q R := { φ : Q →* R | ∃ g : G, (∀ x : Q, (φ x : G) = g * (x : G) * g⁻¹) ∧
    IsSubpairLe p b (MulAut.conj g • Q.map P.subtype)
      (domCongr F F (Subgroup.centralizerConjEquiv g (Q.map P.subtype)) (blockSubpair p hbp Q))
      (R.map P.subtype) (blockSubpair p hbp R) }
  injective' {Q R φ} := fun ⟨g, hg, _⟩ x y hxy ↦ Subtype.ext (Subtype.ext (mul_left_cancel
    (mul_right_cancel (((congrArg (fun z : R ↦ (z : G)) hxy).symm.trans (hg x)).symm.trans
      (hg y)))))
  id_mem' Q := ⟨1, fun _ ↦ by simp, by
    have hQ : Q.map P.subtype = MulAut.conj (1 : G) • Q.map P.subtype := by simp
    refine (IsSubpairLe.refl (isSubpairLe_blockSubpair p hbp Q).isBrauerPair_left).congr hQ rfl
      (fun c ↦ ?_) (fun _ ↦ rfl)
    rw [coeff_domCongr]
    congr 1
    ext1
    change (1 : G)⁻¹ * c.1 * 1 = c.1
    simp⟩
  comp_mem' {Q R T φ ψ} := fun ⟨g₁, hg₁, hsub₁⟩ ⟨g₂, hg₂, hsub₂⟩ ↦ by
    refine ⟨g₂ * g₁, fun x ↦ by rw [MonoidHom.comp_apply, hg₂ _, hg₁ x]; group, ?_⟩
    have hQ : MulAut.conj g₂ • (MulAut.conj g₁ • Q.map P.subtype) =
        MulAut.conj (g₂ * g₁) • Q.map P.subtype := by rw [map_mul, mul_smul]
    refine ((hsub₁.conj_smul g₂).trans hsub₂).congr hQ rfl (fun c ↦ ?_) (fun _ ↦ rfl)
    rw [coeff_domCongr, coeff_domCongr, coeff_domCongr]
    congr 1
    ext1
    change (g₂ * g₁)⁻¹ * c.1 * (g₂ * g₁) = g₁⁻¹ * (g₂⁻¹ * c.1 * g₂) * g₁
    group
  conj_mem' {Q R} p_el hp := by
    refine ⟨p_el.1, fun _ ↦ rfl, ?_⟩
    have hPeq : MulAut.conj p_el.1 • P = P := by
      ext z
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      change p_el.1⁻¹ * z * p_el.1 ∈ P ↔ z ∈ P
      refine ⟨fun hz ↦ ?_, fun hz ↦ P.mul_mem (P.mul_mem (P.inv_mem p_el.2) hz) p_el.2⟩
      have : z = p_el.1 * (p_el.1⁻¹ * z * p_el.1) * p_el.1⁻¹ := by group
      rw [this]
      exact P.mul_mem (P.mul_mem p_el.2 hz) (P.inv_mem p_el.2)
    have hsubP : IsSubpairLe p b (MulAut.conj p_el.1 • Q.map P.subtype)
        (domCongr F F (Subgroup.centralizerConjEquiv p_el.1 (Q.map P.subtype))
          (blockSubpair p hbp Q)) P eP := by
      refine ((isSubpairLe_blockSubpair p hbp Q).conj_smul p_el.1).congr rfl hPeq
        (fun _ ↦ rfl) (fun c ↦ ?_)
      rw [coeff_domCongr]
      congr 1
      ext1
      change c.1 = p_el.1⁻¹ * c.1 * p_el.1
      have hc := c.2 p_el.1 p_el.2
      calc c.1 = p_el.1⁻¹ * (p_el.1 * c.1) := by group
        _ = p_el.1⁻¹ * (c.1 * p_el.1) := by rw [hc]
        _ = p_el.1⁻¹ * c.1 * p_el.1 := (mul_assoc _ _ _).symm
    let Q' : Subgroup P := MulAut.conj p_el • Q
    have hQ'map : Q'.map P.subtype = MulAut.conj p_el.1 • Q.map P.subtype := by
      ext z
      simp only [Q', Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨w, ⟨q, hq, hqw⟩, rfl⟩
        exact ⟨q.1, ⟨q, hq, rfl⟩, by rw [← hqw]; rfl⟩
      · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨p_el * q * p_el⁻¹, ⟨q, hq, rfl⟩, rfl⟩
    have hQ'leR : Q' ≤ R := fun z hz ↦ by
      rw [Subgroup.mem_smul_pointwise_iff_exists] at hz
      obtain ⟨q, hq, hqz⟩ := hz
      rw [← hqz]; exact hp q hq
    obtain ⟨eQ', heQ', -⟩ := existsUnique_isSubpairLe
      (isSubpairLe_blockSubpair p hbp R).isBrauerPair_left (Subgroup.map_mono hQ'leR)
    have hsub_conj : IsSubpairLe p b (Q'.map P.subtype)
        (domCongr F F (MulEquiv.subgroupCongr
            (congrArg (fun S : Subgroup G ↦ Subgroup.centralizer (S : Set G)) hQ'map.symm))
          (domCongr F F (Subgroup.centralizerConjEquiv p_el.1 (Q.map P.subtype))
            (blockSubpair p hbp Q)))
        P eP :=
      hsubP.congr hQ'map.symm rfl (fun c ↦ by rw [coeff_domCongr]; congr 1) (fun _ ↦ rfl)
    have heQ'_eq : eQ' = domCongr F F (MulEquiv.subgroupCongr
          (congrArg (fun S : Subgroup G ↦ Subgroup.centralizer (S : Set G)) hQ'map.symm))
        (domCongr F F (Subgroup.centralizerConjEquiv p_el.1 (Q.map P.subtype))
          (blockSubpair p hbp Q)) :=
      (existsUnique_isSubpairLe hbp (Subgroup.map_subtype_le Q')).unique
        (heQ'.trans (isSubpairLe_blockSubpair p hbp R)) hsub_conj
    refine heQ'.congr hQ'map rfl (fun c ↦ ?_) (fun _ ↦ rfl)
    rw [coeff_domCongr, heQ'_eq, coeff_domCongr, coeff_domCongr]
    congr 1
  range_mem' {Q R φ} := fun ⟨g, hg, hsub⟩ ↦ by
    refine ⟨g, fun x ↦ hg x, ?_⟩
    obtain ⟨hImMap, hcoeff⟩ := blockSubpair_range_eq hbp hg hsub
    have hbpIm := (hsub.trans (isSubpairLe_blockSubpair p hbp R)).isBrauerPair_left
    exact (IsSubpairLe.refl hbpIm).congr rfl hImMap.symm (fun _ ↦ rfl) (fun c ↦ hcoeff c)
  rangeInv_mem' {Q R φ} := fun ⟨g, hg, hsub⟩ ↦ by
    let Im := (R.subtype.comp φ).range
    have hinj : Function.Injective φ := fun x y hxy ↦ Subtype.ext (Subtype.ext (mul_left_cancel
      (mul_right_cancel (((congrArg (fun z : R ↦ (z : G)) hxy).symm.trans (hg x)).symm.trans
        (hg y)))))
    obtain ⟨hImMap, hcoeff⟩ := blockSubpair_range_eq hbp hg hsub
    refine ⟨g⁻¹, fun y ↦ ?_, ?_⟩
    · let x := PaperLib.Subgroup.rangeInvHom φ hinj y
      have hy : (φ x : P) = (y : P) :=
        congrArg Subtype.val (PaperLib.Subgroup.rangeHom_rangeInvHom φ hinj y)
      have hgx := hg x
      change (φ x : G) = g * (x : G) * g⁻¹ at hgx
      rw [← congrArg Subtype.val hy, hgx]
      dsimp only [x]
      group
    · have hQ_eq : MulAut.conj g⁻¹ • Im.map P.subtype = Q.map P.subtype := by
        rw [hImMap, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      have hbpQ := (isSubpairLe_blockSubpair p hbp Q).isBrauerPair_left
      refine (IsSubpairLe.refl hbpQ).congr hQ_eq.symm rfl (fun c ↦ ?_) (fun _ ↦ rfl)
      rw [coeff_domCongr, hcoeff, coeff_domCongr]
      congr 1
      ext1
      change g⁻¹ * ((g⁻¹)⁻¹ * c.1 * g⁻¹) * g = c.1
      group

theorem blockFusion_hom_iff (p : ℕ) [Fact p.Prime] [CharP F p] {b : F[G]}
    {P : Subgroup G} {eP : F[Subgroup.centralizer (P : Set G)]}
    (hbp : IsBrauerPair p b P eP) {Q R : Subgroup P} {φ : Q →* R} :
    (blockFusion p hbp).Hom Q R φ ↔ ∃ g : G, (∀ x : Q, (φ x : G) = g * (x : G) * g⁻¹) ∧
      IsSubpairLe p b (MulAut.conj g • Q.map P.subtype)
        (domCongr F F (Subgroup.centralizerConjEquiv g (Q.map P.subtype)) (blockSubpair p hbp Q))
        (R.map P.subtype) (blockSubpair p hbp R) :=
  Iff.rfl

private lemma domCongr_principalBlockIdempotent_eq
    {H₁ H₂ : Type*} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂] (e : H₁ ≃* H₂) :
    domCongr F F e (principalBlockIdempotent F H₁) = principalBlockIdempotent F H₂ := by
  refine eq_principalBlockIdempotent_iff.mpr
    ⟨(domCongr F F e).toRingEquiv.isBlockIdempotent_iff.mpr
      (isBlockIdempotent_principalBlockIdempotent F H₁), ?_⟩
  have haug : MonoidAlgebra.augmentation F H₂
      (domCongr F F e (principalBlockIdempotent F H₁)) =
      MonoidAlgebra.augmentation F H₁ (principalBlockIdempotent F H₁) := by
    induction principalBlockIdempotent F H₁ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single g r => simp
  rw [haug, augmentation_principalBlockIdempotent]

private lemma isNormalSubpair_principalBlockIdempotent {p : ℕ} [Fact p.Prime] [CharP F p]
    {Q R : Subgroup G} (hR : IsPGroup p R) (hQR : Q ≤ R)
    (hRN : R ≤ Subgroup.normalizer (Q : Set G)) :
    IsNormalSubpair p (principalBlockIdempotent F G)
      Q (principalBlockIdempotent F (Subgroup.centralizer (Q : Set G)))
      R (principalBlockIdempotent F (Subgroup.centralizer (R : Set G))) := by
  have hQ : IsPGroup p Q := hR.to_le hQR
  have hb₀G := isBlockIdempotent_principalBlockIdempotent F G
  have hbpQ : IsBrauerPair p (principalBlockIdempotent F G) Q
      (principalBlockIdempotent F (Subgroup.centralizer (Q : Set G))) := by
    refine ⟨hQ, hb₀G, isBlockIdempotent_principalBlockIdempotent F _, ?_⟩
    rw [brauerRestrict_principalBlockIdempotent Q hQ,
      (isBlockIdempotent_principalBlockIdempotent F _).isIdempotentElem.eq]
  have hbpR : IsBrauerPair p (principalBlockIdempotent F G) R
      (principalBlockIdempotent F (Subgroup.centralizer (R : Set G))) := by
    refine ⟨hR, hb₀G, isBlockIdempotent_principalBlockIdempotent F _, ?_⟩
    rw [brauerRestrict_principalBlockIdempotent R hR,
      (isBlockIdempotent_principalBlockIdempotent F _).isIdempotentElem.eq]
  refine ⟨hbpQ, hbpR, hQR, hRN, fun r ↦ domCongr_principalBlockIdempotent_eq _, ?_⟩
  rw [← brauerRestrict_principalBlockIdempotent Q hQ, brauerRestrict_trans hQR hRN,
    brauerRestrict_principalBlockIdempotent R hR,
    (isBlockIdempotent_principalBlockIdempotent F _).isIdempotentElem.eq]

private lemma isSubpairLe_principalBlockIdempotent {p : ℕ} [Fact p.Prime] [CharP F p] :
    ∀ d : ℕ, ∀ {Q R : Subgroup G}, IsPGroup p R → Q ≤ R → Nat.card R - Nat.card Q = d →
      IsSubpairLe p (principalBlockIdempotent F G)
        Q (principalBlockIdempotent F (Subgroup.centralizer (Q : Set G)))
        R (principalBlockIdempotent F (Subgroup.centralizer (R : Set G))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q R hR hQR hd
    by_cases hEq : Q = R
    · subst hEq
      exact (isNormalSubpair_principalBlockIdempotent hR le_rfl
        Subgroup.le_normalizer).to_isSubpairLe
    · have hlt : Q < R := lt_of_le_of_ne hQR hEq
      let QR : Subgroup R := Q.subgroupOf R
      have hQR_lt : QR < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hlt.ne <|
        le_antisymm hlt.le fun r hr ↦
          (htop ▸ Subgroup.mem_top (⟨r, hr⟩ : R) : (⟨r, hr⟩ : R) ∈ QR)
      have hNil : Group.IsNilpotent R := hR.isNilpotent
      have hQR_lt_norm : QR < Subgroup.normalizer (QR : Set R) :=
        Group.normalizerCondition_of_isNilpotent QR hQR_lt
      let A : Subgroup G := (Subgroup.normalizer (QR : Set R)).map R.subtype
      have hAR : A ≤ R := Subgroup.map_subtype_le _
      have hAN : A ≤ Subgroup.normalizer (Q : Set G) := by
        rintro _ ⟨⟨a, haR⟩, haN, rfl⟩ q
        constructor
        · intro hq
          exact (Subgroup.mem_normalizer_iff.mp haN ⟨q, hlt.le hq⟩).mp hq
        · intro haq
          have hqR : q ∈ R := by
            have h1 : q = a⁻¹ * (a * q * a⁻¹) * a := by group
            rw [h1]
            exact R.mul_mem (R.mul_mem (R.inv_mem haR) (hlt.le haq)) haR
          exact (Subgroup.mem_normalizer_iff.mp haN ⟨q, hqR⟩).mpr haq
      have hQA : Q < A := by
        refine lt_of_le_of_ne (fun q hq ↦ ⟨⟨q, hlt.le hq⟩, Subgroup.le_normalizer hq, rfl⟩) ?_
        intro heq
        apply hQR_lt_norm.ne
        refine le_antisymm Subgroup.le_normalizer fun ⟨a, haR⟩ haN ↦ ?_
        have haQ : a ∈ Q := heq ▸ ⟨⟨a, haR⟩, haN, rfl⟩
        exact haQ
      have hcardQA : Nat.card Q < Nat.card A := by
        let QA : Subgroup A := Q.subgroupOf A
        have hQA_eq : Nat.card QA = Nat.card Q :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQA.le).toEquiv
        have hQA_ne_top : QA ≠ ⊤ := fun htop ↦ hQA.ne <| le_antisymm hQA.le fun a ha ↦
          (htop ▸ Subgroup.mem_top (⟨a, ha⟩ : A) : (⟨a, ha⟩ : A) ∈ QA)
        have h1_lt : 1 < QA.index := by
          rcases Nat.lt_trichotomy QA.index 1 with h0 | h1 | hgt
          · have hpos : 0 < QA.index := Subgroup.index_pos
            omega
          · exact absurd (Subgroup.index_eq_one.mp h1) hQA_ne_top
          · exact hgt
        have hmul := Subgroup.card_mul_index QA
        rw [hQA_eq] at hmul
        nlinarith [Nat.card_pos (α := Q)]
      have hlt_d : Nat.card R - Nat.card A < d := by
        have := Subgroup.card_le_of_le hAR
        omega
      exact (isNormalSubpair_principalBlockIdempotent (hR.to_le hAR) hQA.le
        hAN).to_isSubpairLe.trans (ih (Nat.card R - Nat.card A) hlt_d hR hAR rfl)

/-- **Brauer's Third Main Theorem for fusion systems**: for any `p`-subgroup `P ≤ G` and
principal-block Brauer pair `(P, b₀(C_G(P)))` (in particular for a Sylow `p`-subgroup `P` of `G`),
the block fusion system `blockFusion` coincides with `SubgroupFusion.ofSubgroup P`. -/
theorem blockFusion_principalBlockIdempotent_eq_ofSubgroup {p : ℕ} [Fact p.Prime] [CharP F p]
    (P : Subgroup G) (hP : IsPGroup p P) :
    have hbp : IsBrauerPair p (principalBlockIdempotent F G) P
        (principalBlockIdempotent F (Subgroup.centralizer (P : Set G))) :=
      ⟨hP, isBlockIdempotent_principalBlockIdempotent F G,
        isBlockIdempotent_principalBlockIdempotent F _, by
          rw [brauerRestrict_principalBlockIdempotent P hP,
            (isBlockIdempotent_principalBlockIdempotent F _).isIdempotentElem.eq]⟩
    blockFusion p hbp = PaperLib.SubgroupFusion.ofSubgroup P := by
  intro hbp
  have hsub : ∀ Q : Subgroup P,
      blockSubpair p hbp Q =
        principalBlockIdempotent F
          (Subgroup.centralizer ((Q.map P.subtype : Subgroup G) : Set G)) :=
    fun Q ↦ blockSubpair_eq_of_isSubpairLe hbp
      (isSubpairLe_principalBlockIdempotent (Nat.card P - Nat.card (Q.map P.subtype))
        hP (Subgroup.map_subtype_le Q) rfl)
  ext Q R φ
  rw [blockFusion_hom_iff, PaperLib.SubgroupFusion.ofSubgroup_hom_iff]
  refine ⟨fun ⟨g, hg, _⟩ ↦ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg, ?_⟩⟩
  rw [hsub Q, hsub R, domCongr_principalBlockIdempotent_eq]
  have hle : MulAut.conj g • Q.map P.subtype ≤ R.map P.subtype := by
    rintro x ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    have hq' := hg ⟨q, hq⟩
    change (φ ⟨q, hq⟩ : G) = g * q.1 * g⁻¹ at hq'
    change g * q.1 * g⁻¹ ∈ R.map P.subtype
    rw [← hq']
    exact Subgroup.mem_map_of_mem _ (φ ⟨q, hq⟩).2
  exact isSubpairLe_principalBlockIdempotent
    (Nat.card (R.map P.subtype) - Nat.card ↥(MulAut.conj g • Q.map P.subtype))
    (hP.to_le (Subgroup.map_subtype_le R)) hle rfl

/-! ### 2. Scalar Extension Invariance and Group-Isomorphism Transport -/

section ScalarExtension

theorem isBrauerPair_mapRingHom_iff {p : ℕ}
    {L : Type*} [Field L] [Algebra F L] [IsAlgClosed F] {b : F[G]}
    {Q : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]} :
    IsBrauerPair p (mapRingHom G (algebraMap F L) b) Q
        (mapRingHom (Subgroup.centralizer (Q : Set G)) (algebraMap F L) eQ) ↔
      IsBrauerPair p b Q eQ := by
  have hb_iff : Ring.IsBlockIdempotent (mapRingHom G (algebraMap F L) b) ↔
      Ring.IsBlockIdempotent b := Ring.isBlockIdempotent_mapRingHom_iff b
  have he_iff : Ring.IsBlockIdempotent
      (mapRingHom (Subgroup.centralizer (Q : Set G)) (algebraMap F L) eQ) ↔
      Ring.IsBlockIdempotent eQ := Ring.isBlockIdempotent_mapRingHom_iff eQ
  have hbr : brauerRestrict L Q (mapRingHom G (algebraMap F L) b) =
      mapRingHom (Subgroup.centralizer (Q : Set G)) (algebraMap F L) (brauerRestrict F Q b) := by
    ext c; rw [brauerRestrict_coeff, coeff_mapRingHom, coeff_mapRingHom, brauerRestrict_coeff]
  have hmul : mapRingHom (Subgroup.centralizer (Q : Set G)) (algebraMap F L)
        (brauerRestrict F Q b * eQ) =
      mapRingHom (Subgroup.centralizer (Q : Set G)) (algebraMap F L) eQ ↔
        brauerRestrict F Q b * eQ = eQ := by
    constructor
    · intro h
      ext c
      have hc := congrArg (fun z : L[Subgroup.centralizer (Q : Set G)] ↦ z.coeff c) h
      rw [coeff_mapRingHom, coeff_mapRingHom] at hc
      exact (algebraMap F L).injective hc
    · intro h; rw [h]
  simp only [isBrauerPair_iff, hb_iff, he_iff, hbr, ← map_mul, hmul]

private lemma mapRingHom_injective {L H : Type*} [Field L] [Algebra F L] [Group H] :
    Function.Injective (mapRingHom H (algebraMap F L)) := by
  intro x y hxy
  ext h
  exact (algebraMap F L).injective (by
    simpa [coeff_mapRingHom] using congrArg (fun z : L[H] ↦ z.coeff h) hxy)

private lemma domCongr_mapRingHom {L : Type*} [Field L] [Algebra F L]
    {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) (x : F[H₁]) :
    domCongr L L e (mapRingHom H₁ (algebraMap F L) x) =
      mapRingHom H₂ (algebraMap F L) (domCongr F F e x) := by
  ext c; rw [coeff_domCongr, coeff_mapRingHom, coeff_mapRingHom, coeff_domCongr]

private lemma isNormalSubpair_mapRingHom_iff {p : ℕ}
    {L : Type*} [Field L] [Algebra F L] [IsAlgClosed F] {b : F[G]}
    {Q R : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eR : F[Subgroup.centralizer (R : Set G)]} :
    IsNormalSubpair p (mapRingHom G (algebraMap F L) b) Q
        (mapRingHom (Subgroup.centralizer (Q : Set G)) (algebraMap F L) eQ) R
        (mapRingHom (Subgroup.centralizer (R : Set G)) (algebraMap F L) eR) ↔
      IsNormalSubpair p b Q eQ R eR := by
  have hbrAut : ∀ (hRN : R ≤ Subgroup.normalizer (Q : Set G))
      (x : F[Subgroup.centralizer (Q : Set G)]),
      brauerRestrictAut L ((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN))
          (mapRingHom (Subgroup.centralizer (Q : Set G)) (algebraMap F L) x) =
        mapRingHom _ (algebraMap F L)
          (brauerRestrictAut F ((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)) x) :=
    fun hRN x ↦ by
      ext c
      rw [brauerRestrictAut_coeff, coeff_mapRingHom, coeff_mapRingHom, brauerRestrictAut_coeff]
  constructor
  · rintro ⟨hbpQ, hbpR, hQR, hRN, hstab, hbr⟩
    refine ⟨isBrauerPair_mapRingHom_iff.mp hbpQ, isBrauerPair_mapRingHom_iff.mp hbpR,
      hQR, hRN, fun r ↦ mapRingHom_injective (L := L) ?_,
      mapRingHom_injective (L := L) ?_⟩
    · rw [← domCongr_mapRingHom]; exact hstab r
    · rw [map_mul, ← domCongr_mapRingHom, ← hbrAut hRN]; exact hbr
  · rintro ⟨hbpQ, hbpR, hQR, hRN, hstab, hbr⟩
    refine ⟨isBrauerPair_mapRingHom_iff.mpr hbpQ, isBrauerPair_mapRingHom_iff.mpr hbpR,
      hQR, hRN, fun r ↦ ?_, ?_⟩
    · rw [domCongr_mapRingHom, hstab r]
    · rw [hbrAut hRN, domCongr_mapRingHom, ← map_mul, hbr]

private lemma isSubpairLe_mapRingHom_iff {p : ℕ} [Fact p.Prime] [CharP F p]
    {L : Type*} [Field L] [CharP L p] [Algebra F L] [IsAlgClosed F] {b : F[G]}
    {Q R : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eR : F[Subgroup.centralizer (R : Set G)]} :
    IsSubpairLe p (mapRingHom G (algebraMap F L) b) Q
        (mapRingHom (Subgroup.centralizer (Q : Set G)) (algebraMap F L) eQ) R
        (mapRingHom (Subgroup.centralizer (R : Set G)) (algebraMap F L) eR) ↔
      IsSubpairLe p b Q eQ R eR := by
  have hrt_map : ∀ {x y : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)]},
      Relation.ReflTransGen
          (fun (a c : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)]) ↦
            IsNormalSubpair p b a.1 a.2 c.1 c.2) x y →
        Relation.ReflTransGen
          (fun (a c : Σ H : Subgroup G, L[Subgroup.centralizer (H : Set G)]) ↦
            IsNormalSubpair p (mapRingHom G (algebraMap F L) b) a.1 a.2 c.1 c.2)
          ⟨x.1, mapRingHom _ (algebraMap F L) x.2⟩
          ⟨y.1, mapRingHom _ (algebraMap F L) y.2⟩ := by
    intro x y hrt
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (isNormalSubpair_mapRingHom_iff.mpr hstep)
  have hbwd : ∀ {Q' R' : Subgroup G} {eQ' : F[Subgroup.centralizer (Q' : Set G)]}
      {eR' : F[Subgroup.centralizer (R' : Set G)]},
      IsSubpairLe p b Q' eQ' R' eR' →
        IsSubpairLe p (mapRingHom G (algebraMap F L) b) Q'
          (mapRingHom (Subgroup.centralizer (Q' : Set G)) (algebraMap F L) eQ') R'
          (mapRingHom (Subgroup.centralizer (R' : Set G)) (algebraMap F L) eR') := by
    intro Q' R' eQ' eR' ⟨hbpQ', hbpR', hrt⟩
    exact ⟨isBrauerPair_mapRingHom_iff.mpr hbpQ', isBrauerPair_mapRingHom_iff.mpr hbpR',
      hrt_map hrt⟩
  refine ⟨fun h ↦ ?_, hbwd⟩
  have hbpQ := isBrauerPair_mapRingHom_iff.mp h.isBrauerPair_left
  have hbpR := isBrauerPair_mapRingHom_iff.mp h.isBrauerPair_right
  obtain ⟨eQ', heQ', _⟩ := existsUnique_isSubpairLe hbpR h.le
  have heq : mapRingHom (Subgroup.centralizer (Q : Set G)) (algebraMap F L) eQ' =
      mapRingHom (Subgroup.centralizer (Q : Set G)) (algebraMap F L) eQ :=
    (existsUnique_isSubpairLe h.isBrauerPair_right h.le).unique (hbwd heQ') h
  exact (mapRingHom_injective (L := L) heq) ▸ heQ'

/-- **Scalar-extension invariance of `blockFusion`**: extending scalars along any field extension
`F →+* L` (with `F` algebraically closed of characteristic `p`) preserves the block fusion system
of `(P, eP)` identically. -/
theorem blockFusion_mapRingHom_eq {p : ℕ} [Fact p.Prime] [CharP F p]
    {L : Type*} [Field L] [CharP L p] [Algebra F L] [IsAlgClosed F]
    {b : F[G]} {P : Subgroup G} {eP : F[Subgroup.centralizer (P : Set G)]}
    (hbp : IsBrauerPair p b P eP) :
    have hbpL : IsBrauerPair p (mapRingHom G (algebraMap F L) b) P
        (mapRingHom (Subgroup.centralizer (P : Set G)) (algebraMap F L) eP) :=
      isBrauerPair_mapRingHom_iff.mpr hbp
    blockFusion p hbpL = blockFusion p hbp := by
  intro hbpL
  have hsub : ∀ Q : Subgroup P, blockSubpair p hbpL Q =
      mapRingHom (Subgroup.centralizer ((Q.map P.subtype : Subgroup G) : Set G))
        (algebraMap F L) (blockSubpair p hbp Q) := fun Q ↦
    blockSubpair_eq_of_isSubpairLe hbpL
      (isSubpairLe_mapRingHom_iff.mpr (isSubpairLe_blockSubpair p hbp Q))
  ext Q R φ
  rw [blockFusion_hom_iff, blockFusion_hom_iff]
  simp only [hsub, domCongr_mapRingHom, isSubpairLe_mapRingHom_iff]

/-- Group isomorphism between centralizers $C_G(Q) \simeq^* C_{G'}(e(Q))$ induced by a group
isomorphism $e : G \simeq^* G'$. -/
def centralizerMapEquiv {G' : Type*} [Group G'] (e : G ≃* G') (Q : Subgroup G) :
    Subgroup.centralizer (Q : Set G) ≃*
      Subgroup.centralizer ((Q.map e.toMonoidHom : Subgroup G') : Set G') where
  toFun c := ⟨e c.1, by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨q, hq, rfl⟩
    change e q * e c.1 = e c.1 * e q
    rw [← map_mul, ← map_mul, c.2 q hq]⟩
  invFun c := ⟨e.symm c.1, by
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact c.2 (e q) (Subgroup.mem_map_of_mem _ hq)⟩
  left_inv c := Subtype.ext (e.symm_apply_apply c.1)
  right_inv c := Subtype.ext (e.apply_symm_apply c.1)
  map_mul' c₁ c₂ := Subtype.ext (map_mul e c₁.1 c₂.1)

/-- Subgroup isomorphism $P \simeq^* e(P)$ induced by a group isomorphism $e : G \simeq^* G'$. -/
def subgroupMapMulEquiv {G' : Type*} [Group G'] (e : G ≃* G') (P : Subgroup G) :
    P ≃* P.map e.toMonoidHom where
  toFun x := ⟨e x.1, Subgroup.mem_map_of_mem _ x.2⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    exact e.injective (hxy.trans (e.apply_symm_apply y.1).symm) ▸ hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x₁ x₂ := Subtype.ext (map_mul e x₁.1 x₂.1)

/-- Transport of `IsBrauerPair` across a group isomorphism `e : G ≃* G'`. -/
theorem isBrauerPair_map_mulEquiv_iff {p : ℕ}
    {G' : Type*} [Group G'] [Finite G'] (e : G ≃* G')
    {b : F[G]} {Q : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]} :
    IsBrauerPair p (domCongr F F e b) (Q.map e.toMonoidHom)
        (domCongr F F (centralizerMapEquiv e Q) eQ) ↔
      IsBrauerPair p b Q eQ := by
  have hp : IsPGroup p (Q.map e.toMonoidHom) ↔ IsPGroup p Q :=
    ⟨fun h ↦ by
      have h1 := h.map e.symm.toMonoidHom
      have hmap : (Q.map e.toMonoidHom).map e.symm.toMonoidHom = Q := by ext x; simp
      rw [← hmap]
      exact h1,
     fun h ↦ h.map e.toMonoidHom⟩
  have hb : Ring.IsBlockIdempotent (domCongr F F e b) ↔ Ring.IsBlockIdempotent b :=
    (domCongr F F e).toRingEquiv.isBlockIdempotent_iff
  have he : Ring.IsBlockIdempotent (domCongr F F (centralizerMapEquiv e Q) eQ) ↔
      Ring.IsBlockIdempotent eQ :=
    (domCongr F F (centralizerMapEquiv e Q)).toRingEquiv.isBlockIdempotent_iff
  have hbr : brauerRestrict F (Q.map e.toMonoidHom) (domCongr F F e b) =
      domCongr F F (centralizerMapEquiv e Q) (brauerRestrict F Q b) := by
    ext c; rw [brauerRestrict_coeff, coeff_domCongr, coeff_domCongr, brauerRestrict_coeff]
    congr 1
  have hmul : domCongr F F (centralizerMapEquiv e Q) (brauerRestrict F Q b * eQ) =
      domCongr F F (centralizerMapEquiv e Q) eQ ↔
        brauerRestrict F Q b * eQ = eQ :=
    (domCongr F F (centralizerMapEquiv e Q)).injective.eq_iff
  simp only [isBrauerPair_iff, hp, hb, he, hbr, ← map_mul, hmul]

private lemma isNormalSubpair_map_mulEquiv_iff {p : ℕ}
    {G' : Type*} [Group G'] [Finite G'] (e : G ≃* G')
    {b : F[G]} {Q R : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eR : F[Subgroup.centralizer (R : Set G)]} :
    IsNormalSubpair p (domCongr F F e b) (Q.map e.toMonoidHom)
        (domCongr F F (centralizerMapEquiv e Q) eQ) (R.map e.toMonoidHom)
        (domCongr F F (centralizerMapEquiv e R) eR) ↔
      IsNormalSubpair p b Q eQ R eR := by
  have hle : Q.map e.toMonoidHom ≤ R.map e.toMonoidHom ↔ Q ≤ R :=
    ⟨fun h x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := h (Subgroup.mem_map_of_mem _ hx)
      exact e.injective hyx ▸ hy,
     fun h ↦ Subgroup.map_mono h⟩
  have hnorm_iff : R.map e.toMonoidHom ≤
      Subgroup.normalizer ((Q.map e.toMonoidHom : Subgroup G') : Set G') ↔
      R ≤ Subgroup.normalizer (Q : Set G) := by
    constructor
    · intro h r hr q
      have h1 := Subgroup.mem_normalizer_iff.mp (h (Subgroup.mem_map_of_mem _ hr)) (e q)
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom] at h1
      constructor
      · intro hq
        obtain ⟨w, hwQ, hw⟩ := h1.mp ⟨q, hq, rfl⟩
        change e w = e r * e q * (e r)⁻¹ at hw
        rw [← map_inv, ← map_mul, ← map_mul] at hw
        exact e.injective hw ▸ hwQ
      · intro hq
        obtain ⟨w, hwQ, hw⟩ := h1.mpr ⟨r * q * r⁻¹, hq, by simp [map_mul, map_inv]⟩
        exact e.injective hw ▸ hwQ
    · rintro h _ ⟨r, hr, rfl⟩ y
      have h1 := Subgroup.mem_normalizer_iff.mp (h hr) (e.symm y)
      rw [SetLike.mem_coe, Subgroup.mem_map, SetLike.mem_coe, Subgroup.mem_map]
      constructor
      · rintro ⟨q, hq, hqe⟩
        have hq' : e.symm y = q := by
          apply e.injective; simpa [MulEquiv.coe_toMonoidHom] using hqe.symm
        refine ⟨r * q * r⁻¹, hq' ▸ h1.mp (hq' ▸ hq), ?_⟩
        simp [map_mul, map_inv, show e q = y from by simpa [MulEquiv.coe_toMonoidHom] using hqe]
      · rintro ⟨q, hq, hqy⟩
        have hmem : r * e.symm y * r⁻¹ = q := by
          apply e.injective; simpa [map_mul, map_inv] using hqy.symm
        exact ⟨e.symm y, h1.mpr (hmem ▸ hq), e.apply_symm_apply y⟩
  constructor
  · rintro ⟨hbpQ, hbpR, hQR', hRN', hstab, hbr⟩
    refine ⟨(isBrauerPair_map_mulEquiv_iff e).mp hbpQ,
      (isBrauerPair_map_mulEquiv_iff e).mp hbpR, hle.mp hQR', hnorm_iff.mp hRN', fun r ↦ ?_, ?_⟩
    · have hs := hstab ⟨e r.1, Subgroup.mem_map_of_mem _ r.2⟩
      ext c
      have hc := congrArg (fun z : F[_] ↦ z.coeff (centralizerMapEquiv e Q c)) hs
      rw [coeff_domCongr, coeff_domCongr, coeff_domCongr] at hc
      have harg : (centralizerMapEquiv e Q).symm
          (((Q.map e.toMonoidHom).normalizerConjAut
            ⟨e r.1, hRN' (Subgroup.mem_map_of_mem _ r.2)⟩).symm (centralizerMapEquiv e Q c)) =
          (Q.normalizerConjAut ⟨r.1, hnorm_iff.mp hRN' r.2⟩).symm c := by
        ext1
        change e.symm ((e r.1)⁻¹ * e c.1 * e r.1) = r.1⁻¹ * c.1 * r.1
        simp [map_mul, map_inv]
      rw [harg, MulEquiv.symm_apply_apply] at hc
      rw [coeff_domCongr]
      exact hc
    · apply (domCongr F F (centralizerMapEquiv e R)).injective
      rw [map_mul]
      have hbr_eq : domCongr F F (centralizerMapEquiv e R)
          (domCongr F F (Subgroup.centralizerFixedEquivOfLe (hle.mp hQR') (hnorm_iff.mp hRN'))
            (brauerRestrictAut F ((Subgroup.normalizerConjAut Q).comp
              (Subgroup.inclusion (hnorm_iff.mp hRN'))) eQ)) =
          domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR' hRN')
            (brauerRestrictAut F ((Subgroup.normalizerConjAut (Q.map e.toMonoidHom)).comp
              (Subgroup.inclusion hRN')) (domCongr F F (centralizerMapEquiv e Q) eQ)) := by
        ext c
        rw [coeff_domCongr, coeff_domCongr, brauerRestrictAut_coeff, coeff_domCongr,
          brauerRestrictAut_coeff, coeff_domCongr]
        congr 1
      rw [hbr_eq]
      exact hbr
  · rintro ⟨hbpQ, hbpR, hQR, hRN, hstab, hbr⟩
    refine ⟨(isBrauerPair_map_mulEquiv_iff e).mpr hbpQ,
      (isBrauerPair_map_mulEquiv_iff e).mpr hbpR, hle.mpr hQR, hnorm_iff.mpr hRN,
      fun ⟨y, hy⟩ ↦ ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := hy
      ext c
      have hc := congrArg (fun z : F[_] ↦
        z.coeff ((centralizerMapEquiv e Q).symm c)) (hstab ⟨r, hr⟩)
      rw [coeff_domCongr] at hc
      rw [coeff_domCongr, coeff_domCongr, coeff_domCongr]
      convert hc using 2
      ext1
      change e.symm ((e r)⁻¹ * c.1 * e r) = r⁻¹ * e.symm c.1 * r
      simp [map_mul, map_inv]
    · have hbr' := congrArg (domCongr F F (centralizerMapEquiv e R)) hbr
      rw [map_mul] at hbr'
      have hbr_eq : domCongr F F (centralizerMapEquiv e R)
          (domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN)
            (brauerRestrictAut F ((Subgroup.normalizerConjAut Q).comp
              (Subgroup.inclusion hRN)) eQ)) =
          domCongr F F (Subgroup.centralizerFixedEquivOfLe (hle.mpr hQR) (hnorm_iff.mpr hRN))
            (brauerRestrictAut F ((Subgroup.normalizerConjAut (Q.map e.toMonoidHom)).comp
              (Subgroup.inclusion (hnorm_iff.mpr hRN)))
              (domCongr F F (centralizerMapEquiv e Q) eQ)) := by
        ext c
        rw [coeff_domCongr, coeff_domCongr, brauerRestrictAut_coeff, coeff_domCongr,
          brauerRestrictAut_coeff, coeff_domCongr]
        congr 1
      rwa [hbr_eq] at hbr'

private lemma isSubpairLe_map_mulEquiv_iff {p : ℕ} [Fact p.Prime] [CharP F p]
    {G' : Type*} [Group G'] [Finite G'] (e : G ≃* G')
    {b : F[G]} {Q R : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eR : F[Subgroup.centralizer (R : Set G)]} :
    IsSubpairLe p (domCongr F F e b) (Q.map e.toMonoidHom)
        (domCongr F F (centralizerMapEquiv e Q) eQ) (R.map e.toMonoidHom)
        (domCongr F F (centralizerMapEquiv e R) eR) ↔
      IsSubpairLe p b Q eQ R eR := by
  have hrt_map : ∀ {x y : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)]},
      Relation.ReflTransGen
          (fun (a c : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)]) ↦
            IsNormalSubpair p b a.1 a.2 c.1 c.2) x y →
        Relation.ReflTransGen
          (fun (a c : Σ H : Subgroup G', F[Subgroup.centralizer (H : Set G')]) ↦
            IsNormalSubpair p (domCongr F F e b) a.1 a.2 c.1 c.2)
          ⟨x.1.map e.toMonoidHom, domCongr F F (centralizerMapEquiv e x.1) x.2⟩
          ⟨y.1.map e.toMonoidHom, domCongr F F (centralizerMapEquiv e y.1) y.2⟩ := by
    intro x y hrt
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail ((isNormalSubpair_map_mulEquiv_iff e).mpr hstep)
  have hmap_sub : ∀ {Q' R' : Subgroup G} {eQ' : F[Subgroup.centralizer (Q' : Set G)]}
      {eR' : F[Subgroup.centralizer (R' : Set G)]},
      IsSubpairLe p b Q' eQ' R' eR' →
        IsSubpairLe p (domCongr F F e b) (Q'.map e.toMonoidHom)
          (domCongr F F (centralizerMapEquiv e Q') eQ') (R'.map e.toMonoidHom)
          (domCongr F F (centralizerMapEquiv e R') eR') := by
    intro Q' R' eQ' eR' ⟨hbpQ', hbpR', hrt⟩
    exact ⟨(isBrauerPair_map_mulEquiv_iff e).mpr hbpQ',
      (isBrauerPair_map_mulEquiv_iff e).mpr hbpR', hrt_map hrt⟩
  refine ⟨fun h ↦ ?_, hmap_sub⟩
  have hbpQ := (isBrauerPair_map_mulEquiv_iff e).mp h.isBrauerPair_left
  have hbpR := (isBrauerPair_map_mulEquiv_iff e).mp h.isBrauerPair_right
  have hQR : Q ≤ R := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := h.le (Subgroup.mem_map_of_mem _ hx)
    exact e.injective hyx ▸ hy
  obtain ⟨eQ', heQ', _⟩ := existsUnique_isSubpairLe hbpR hQR
  have heq : domCongr F F (centralizerMapEquiv e Q) eQ' =
      domCongr F F (centralizerMapEquiv e Q) eQ :=
    (existsUnique_isSubpairLe h.isBrauerPair_right h.le).unique (hmap_sub heQ') h
  exact (domCongr F F (centralizerMapEquiv e Q)).injective heq ▸ heQ'

/-- **Group-isomorphism transport of `blockFusion`**: any `e : G ≃* G'` induces a fusion-system
equivalence between `blockFusion p hbp` and the transported block fusion system on
`P.map e.toMonoidHom`. -/
noncomputable def blockFusionMapEquiv {p : ℕ} [Fact p.Prime] [CharP F p]
    {G' : Type*} [Group G'] [Finite G'] (e : G ≃* G')
    {b : F[G]} {P : Subgroup G} {eP : F[Subgroup.centralizer (P : Set G)]}
    (hbp : IsBrauerPair p b P eP) :
    (blockFusion p hbp).Equiv
      (blockFusion p ((isBrauerPair_map_mulEquiv_iff e).mpr hbp)) where
  toMulEquiv := subgroupMapMulEquiv e P
  map_hom_iff {Q R} φ := by
    set eP_mul := subgroupMapMulEquiv e P
    set hbp' := (isBrauerPair_map_mulEquiv_iff e).mpr hbp
    have hmap_sub : ∀ (A : Subgroup P),
        (A.map eP_mul.toMonoidHom).map (P.map e.toMonoidHom).subtype =
          (A.map P.subtype).map e.toMonoidHom := fun A ↦ by
      ext z
      rw [Subgroup.mem_map, Subgroup.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [Subgroup.mem_map] at hy
        rcases hy with ⟨x, hxA, rfl⟩
        exact ⟨x.1, Subgroup.mem_map_of_mem _ hxA, rfl⟩
      · rintro ⟨z', hz', rfl⟩
        rw [Subgroup.mem_map] at hz'
        rcases hz' with ⟨x, hxA, rfl⟩
        exact ⟨eP_mul x, Subgroup.mem_map_of_mem _ hxA, rfl⟩
    have hsub : ∀ (A : Subgroup P)
        (c : Subgroup.centralizer
          (((A.map eP_mul.toMonoidHom).map (P.map e.toMonoidHom).subtype : Subgroup G') : Set G')),
          (blockSubpair p hbp' (A.map eP_mul.toMonoidHom)).coeff c =
            (domCongr F F (centralizerMapEquiv e (A.map P.subtype))
              (blockSubpair p hbp A)).coeff ⟨c.1, (hmap_sub A) ▸ c.2⟩ := by
      intro A c
      have hsub_A := (isSubpairLe_map_mulEquiv_iff e).mpr (isSubpairLe_blockSubpair p hbp A)
      have heq_A : blockSubpair p hbp' (A.map eP_mul.toMonoidHom) =
          domCongr F F (MulEquiv.subgroupCongr
              (congrArg (fun S : Subgroup G' ↦ Subgroup.centralizer (S : Set G'))
                (hmap_sub A).symm))
            (domCongr F F (centralizerMapEquiv e (A.map P.subtype)) (blockSubpair p hbp A)) :=
        blockSubpair_eq_of_isSubpairLe hbp'
          (hsub_A.congr (hmap_sub A).symm rfl
            (fun d ↦ by rw [coeff_domCongr]; congr 1) (fun _ ↦ rfl))
      rw [heq_A, coeff_domCongr]
      congr 1
    have hmap_conj : ∀ (g : G) (A : Subgroup P),
        (MulAut.conj g • A.map P.subtype).map e.toMonoidHom =
          MulAut.conj (e g) •
            ((A.map eP_mul.toMonoidHom).map (P.map e.toMonoidHom).subtype) := fun g A ↦ by
      rw [hmap_sub A]
      ext z
      simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨e a, ⟨a, ha, rfl⟩, by simp [map_mul, map_inv]⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨g * a * g⁻¹, ⟨a, ha, rfl⟩, by simp [map_mul, map_inv]⟩
    rw [blockFusion_hom_iff, blockFusion_hom_iff]
    constructor
    · rintro ⟨g, hg, hle⟩
      refine ⟨e g, fun y ↦ ?_, ?_⟩
      · change (e ((φ ((PaperLib.SubgroupFusion.subgroupMapEquiv eP_mul Q).symm y)).1 : G) : G') =
          e g * (y.1 : G') * (e g)⁻¹
        have hcoe : ((PaperLib.SubgroupFusion.subgroupMapEquiv eP_mul Q).symm y : G) =
            e.symm y.1 := rfl
        rw [hg _, hcoe, map_mul, map_mul, map_inv, e.apply_symm_apply]
      · refine ((isSubpairLe_map_mulEquiv_iff e).mpr hle).congr (hmap_conj g Q)
          (hmap_sub R).symm (fun c ↦ ?_) (fun c ↦ hsub R c)
        rw [coeff_domCongr, coeff_domCongr, hsub Q, coeff_domCongr, coeff_domCongr]
        congr 1
        ext1
        change e.symm ((e g)⁻¹ * c.1 * e g) = g⁻¹ * e.symm c.1 * g
        simp only [map_mul, map_inv, e.symm_apply_apply]
    · rintro ⟨g', hg', hle'⟩
      refine ⟨e.symm g', fun x ↦ ?_, ?_⟩
      · have hgx := hg' (PaperLib.SubgroupFusion.subgroupMapEquiv eP_mul Q x)
        rw [PaperLib.SubgroupFusion.mapHom_apply] at hgx
        change (e ((φ x).1 : G) : G') = g' * (e x.1) * g'⁻¹ at hgx
        have h1 := congrArg e.symm hgx
        simpa [map_mul, map_inv, e.symm_apply_apply] using h1
      · have hconj : MulAut.conj g' •
            ((Q.map eP_mul.toMonoidHom).map (P.map e.toMonoidHom).subtype) =
            (MulAut.conj (e.symm g') • Q.map P.subtype).map e.toMonoidHom := by
          have h := (hmap_conj (e.symm g') Q).symm
          rwa [e.apply_symm_apply] at h
        have hle'' : IsSubpairLe p (domCongr F F e b)
            ((MulAut.conj (e.symm g') • Q.map P.subtype).map e.toMonoidHom)
            (domCongr F F (centralizerMapEquiv e (MulAut.conj (e.symm g') • Q.map P.subtype))
              (domCongr F F (Subgroup.centralizerConjEquiv (e.symm g') (Q.map P.subtype))
                (blockSubpair p hbp Q)))
            ((R.map P.subtype).map e.toMonoidHom)
            (domCongr F F (centralizerMapEquiv e (R.map P.subtype)) (blockSubpair p hbp R)) := by
          refine hle'.congr hconj (hmap_sub R) (fun c ↦ ?_)
            (fun c ↦ (hsub R ⟨c.1, by rw [hmap_sub R]; exact c.2⟩).symm)
          rw [coeff_domCongr, coeff_domCongr]
          symm
          rw [coeff_domCongr, hsub Q, coeff_domCongr]
          congr 1
          ext1
          change e.symm (g'⁻¹ * c.1 * g') = (e.symm g')⁻¹ * e.symm c.1 * (e.symm g')
          simp [map_mul, map_inv]
        exact (isSubpairLe_map_mulEquiv_iff e).mp hle''

private lemma domCongr_mem_centralRelTrace {G' : Type*} [Group G'] [Finite G'] (e : G ≃* G')
    {H : Subgroup G} {x : F[G]} (hx : x ∈ centralRelTrace F G H) :
    domCongr F F e x ∈ centralRelTrace F G' (H.map e.toMonoidHom) := by
  let instFH : Fintype (G ⧸ H) := Fintype.ofFinite _
  let instFH' : Fintype (G' ⧸ H.map e.toMonoidHom) := Fintype.ofFinite _
  have hsmul : ∀ (g : G) (u : F[G]),
      domCongr F F e (g • u) = e g • domCongr F F e u := fun g u ↦ by
    ext c; rw [coeff_domCongr, coeff_conj_smul, coeff_conj_smul, coeff_domCongr]
    congr 1; apply e.injective; simp [map_mul, map_inv]
  let hquo : G ⧸ H ≃ G' ⧸ H.map e.toMonoidHom :=
    { toFun := Quotient.map' e fun g₁ g₂ hrel ↦ by
        rw [QuotientGroup.leftRel_apply] at hrel ⊢
        rw [← map_inv, ← map_mul]
        exact Subgroup.mem_map_of_mem _ hrel
      invFun := Quotient.map' e.symm fun g₁ g₂ hrel ↦ by
        rw [QuotientGroup.leftRel_apply] at hrel ⊢
        obtain ⟨h, hh, hh_eq⟩ := hrel
        have hmem : (e.symm g₁)⁻¹ * e.symm g₂ = h := by
          apply e.injective; simpa [map_mul, map_inv] using hh_eq.symm
        exact hmem ▸ hh
      left_inv := fun q ↦ Quotient.inductionOn' q fun g ↦
        congrArg QuotientGroup.mk (e.symm_apply_apply g)
      right_inv := fun q ↦ Quotient.inductionOn' q fun g ↦
        congrArg QuotientGroup.mk (e.apply_symm_apply g) }
  obtain ⟨a, rfl⟩ := mem_centralRelTrace_iff_sum_quotient.mp hx
  refine mem_centralRelTrace_iff_sum_quotient.mpr ⟨⟨domCongr F F e a.1, fun ⟨h', hh'⟩ ↦ ?_⟩, ?_⟩
  · obtain ⟨h, hh, rfl⟩ := hh'
    change e h • domCongr F F e a.1 = domCongr F F e a.1
    rw [← hsmul, a.2 ⟨h, hh⟩]
  · rw [map_sum]
    refine (Finset.sum_equiv hquo (fun _ ↦ by simp only [Finset.mem_univ]) fun q _ ↦ ?_).symm
    rw [hsmul]
    have hrel : (Quotient.out (hquo q) : G')⁻¹ * e (Quotient.out q) ∈ H.map e.toMonoidHom :=
      QuotientGroup.eq.mp (by
        have h1 : QuotientGroup.mk (Quotient.out (hquo q)) = hquo q := QuotientGroup.out_eq' _
        have h2 : hquo q = QuotientGroup.mk (e (Quotient.out q)) := by
          conv_lhs => rw [← QuotientGroup.out_eq' q]
          rfl
        exact h1.trans h2)
    have hfix : ((Quotient.out (hquo q) : G')⁻¹ * e (Quotient.out q)) • domCongr F F e a.1 =
        domCongr F F e a.1 := by
      obtain ⟨h, hh, hh_eq⟩ := hrel
      have hh_eq' : (Quotient.out (hquo q) : G')⁻¹ * e (Quotient.out q) = e h := hh_eq.symm
      rw [hh_eq', ← hsmul, a.2 ⟨h, hh⟩]
    calc e (Quotient.out q) • domCongr F F e a.1
        = (Quotient.out (hquo q) : G') •
            (((Quotient.out (hquo q) : G')⁻¹ * e (Quotient.out q)) • domCongr F F e a.1) := by
          rw [← mul_smul, mul_inv_cancel_left]
      _ = (Quotient.out (hquo q) : G') • domCongr F F e a.1 := by rw [hfix]

private lemma domCongr_mem_centralRelTrace_iff {G' : Type*} [Group G'] [Finite G'] (e : G ≃* G')
    (H : Subgroup G) (x : F[G]) :
    domCongr F F e x ∈ centralRelTrace F G' (H.map e.toMonoidHom) ↔ x ∈ centralRelTrace F G H := by
  refine ⟨fun hx ↦ ?_, domCongr_mem_centralRelTrace e⟩
  have h1 := domCongr_mem_centralRelTrace e.symm hx
  have hmap : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by ext x; simp
  have hx_eq : domCongr F F e.symm (domCongr F F e x) = x := by
    ext c; rw [coeff_domCongr, coeff_domCongr]; simp
  rwa [hmap, hx_eq] at h1

theorem isDefectGroup_map_mulEquiv_iff {G' : Type*} [Group G'] [Finite G'] (e : G ≃* G')
    {b : F[G]} {D : Subgroup G} :
    IsDefectGroup (domCongr F F e b) (D.map e.toMonoidHom) ↔ IsDefectGroup b D := by
  simp only [isDefectGroup_iff, domCongr_mem_centralRelTrace_iff]
  refine ⟨fun ⟨hb, hmin⟩ ↦ ⟨hb, fun H hHD hbH ↦ ?_⟩,
    fun ⟨hb, hmin⟩ ↦ ⟨hb, fun H' hHD' hbH' ↦ ?_⟩⟩
  · have hHeq := hmin (H.map e.toMonoidHom) (Subgroup.map_mono hHD)
      ((domCongr_mem_centralRelTrace_iff e H b).mpr hbH)
    have hmap := congrArg (Subgroup.map e.symm.toMonoidHom) hHeq
    simpa [Subgroup.map_map] using hmap
  · have hH' : (H'.map e.symm.toMonoidHom).map e.toMonoidHom = H' := by ext x; simp
    have hle : H'.map e.symm.toMonoidHom ≤ D := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, hz, hzy⟩ := hHD' hy
      exact (e.injective (hzy.trans (e.apply_symm_apply y).symm)) ▸ hz
    have hb' : b ∈ centralRelTrace F G (H'.map e.symm.toMonoidHom) :=
      (domCongr_mem_centralRelTrace_iff e (H'.map e.symm.toMonoidHom) b).mp (hH'.symm ▸ hbH')
    have hHeq := hmin (H'.map e.symm.toMonoidHom) hle hb'
    simpa only [hH'] using congrArg (Subgroup.map e.toMonoidHom) hHeq

end ScalarExtension

end BlockFusion

end MonoidAlgebra

/-! ### 3. Block-Realizability, Block-Exoticity, and the Block-Exoticity Conjecture -/

namespace SubgroupFusion

open PaperLib (SubgroupFusion)
open PaperLib.SubgroupFusion

section BlockExoticConjecture

universe u v w

variable {P : Type u} [Group P]

/-- A fusion system `ℱ` on `P` is **block-realizable** (at prime `p`) if there exist an
algebraically closed field `F` of characteristic `p`, a finite group `G`, a block `b` of `F[G]`
with defect group `D`, and a `b`-Brauer pair `(D, e_D)` whose block fusion system
$\mathcal{F}_{(D, e_D)}(G, b)$ is isomorphic to `ℱ`. -/
def IsBlockRealizable (ℱ : SubgroupFusion P) (p : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (F : Type) (_ : Field F) (_ : CharP F p) (_ : IsAlgClosed F)
    (G : Type u) (_ : Group G) (_ : Finite G) (b : F[G])
    (D : Subgroup G) (eD : F[Subgroup.centralizer (D : Set G)])
    (hbp : MonoidAlgebra.IsBrauerPair p b D eD),
    MonoidAlgebra.IsDefectGroup b D ∧ ℱ.IsIso (MonoidAlgebra.blockFusion p hbp)

/-- Definitional unfolding of `ℱ.IsBlockRealizable p`. -/
theorem isBlockRealizable_def (ℱ : SubgroupFusion P) (p : ℕ) :
    IsBlockRealizable ℱ p ↔
      ∃ (_ : Fact p.Prime) (F : Type) (_ : Field F) (_ : CharP F p) (_ : IsAlgClosed F)
        (G : Type u) (_ : Group G) (_ : Finite G) (b : F[G])
        (D : Subgroup G) (eD : F[Subgroup.centralizer (D : Set G)])
        (hbp : MonoidAlgebra.IsBrauerPair p b D eD),
        MonoidAlgebra.IsDefectGroup b D ∧ ℱ.IsIso (MonoidAlgebra.blockFusion p hbp) :=
  Iff.rfl

private lemma blockFusion_eq_of_eq {p : ℕ} [Fact p.Prime] {F G : Type*} [Field F] [CharP F p]
    [Group G] [Finite G] {b₁ b₂ : F[G]} (hb : b₁ = b₂) {P : Subgroup G}
    {e₁ e₂ : F[Subgroup.centralizer (P : Set G)]} (he : e₁ = e₂)
    (hbp₁ : MonoidAlgebra.IsBrauerPair p b₁ P e₁)
    (hbp₂ : MonoidAlgebra.IsBrauerPair p b₂ P e₂) :
    MonoidAlgebra.blockFusion p hbp₁ = MonoidAlgebra.blockFusion p hbp₂ := by
  subst hb he; rfl

private lemma isBlockRealizable_field_transfer {p : ℕ} [Fact p.Prime]
    {F₁ : Type v} [Field F₁] [CharP F₁ p] [IsAlgClosed F₁]
    (F₂ : Type w) [Field F₂] [CharP F₂ p] [IsAlgClosed F₂]
    {G : Type*} [Group G] [Finite G] (ℱ : SubgroupFusion P)
    (h : ∃ (b₁ : F₁[G]) (D : Subgroup G) (eD₁ : F₁[Subgroup.centralizer (D : Set G)])
      (hbp₁ : MonoidAlgebra.IsBrauerPair p b₁ D eD₁),
      MonoidAlgebra.IsDefectGroup b₁ D ∧ ℱ.IsIso (MonoidAlgebra.blockFusion p hbp₁)) :
    ∃ (b₂ : F₂[G]) (D : Subgroup G) (eD₂ : F₂[Subgroup.centralizer (D : Set G)])
      (hbp₂ : MonoidAlgebra.IsBrauerPair p b₂ D eD₂),
      MonoidAlgebra.IsDefectGroup b₂ D ∧ ℱ.IsIso (MonoidAlgebra.blockFusion p hbp₂) := by
  obtain ⟨b₁, D, eD₁, hbp₁, hD, hiso₁⟩ := h
  let K := AlgebraicClosure (ZMod p)
  let _ : Algebra (ZMod p) F₁ := ZMod.algebra F₁ p
  let _ : Algebra (ZMod p) F₂ := ZMod.algebra F₂ p
  let φ₁ : K →ₐ[ZMod p] F₁ := IsAlgClosed.lift
  let φ₂ : K →ₐ[ZMod p] F₂ := IsAlgClosed.lift
  let _ : Algebra K F₁ := φ₁.toRingHom.toAlgebra
  let _ : Algebra K F₂ := φ₂.toRingHom.toAlgebra
  have hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let cG := (MonoidAlgebra.centralIdempotentsMapOrderIso (k := K) (L := F₁) (G := G)).symm
    ⟨b₁, hbp₁.isBlockIdempotent_block.mem_centralIdempotents⟩
  let b₀ : K[G] := cG.1
  have hb₀_map : MonoidAlgebra.mapRingHom G (algebraMap K F₁) b₀ = b₁ := by
    have h := congrArg Subtype.val
      ((MonoidAlgebra.centralIdempotentsMapOrderIso (k := K) (L := F₁) (G := G)).apply_symm_apply
        ⟨b₁, hbp₁.isBlockIdempotent_block.mem_centralIdempotents⟩)
    rwa [MonoidAlgebra.coe_centralIdempotentsMapOrderIso_apply] at h
  let cC := (MonoidAlgebra.centralIdempotentsMapOrderIso (k := K) (L := F₁)
      (G := Subgroup.centralizer (D : Set G))).symm
    ⟨eD₁, hbp₁.isBlockIdempotent_local.mem_centralIdempotents⟩
  let eD₀ : K[Subgroup.centralizer (D : Set G)] := cC.1
  have heD₀_map : MonoidAlgebra.mapRingHom (Subgroup.centralizer (D : Set G))
      (algebraMap K F₁) eD₀ = eD₁ := by
    have h := congrArg Subtype.val
      ((MonoidAlgebra.centralIdempotentsMapOrderIso (k := K) (L := F₁)
        (G := Subgroup.centralizer (D : Set G))).apply_symm_apply
        ⟨eD₁, hbp₁.isBlockIdempotent_local.mem_centralIdempotents⟩)
    rwa [MonoidAlgebra.coe_centralIdempotentsMapOrderIso_apply] at h
  have hbp₀ : MonoidAlgebra.IsBrauerPair p b₀ D eD₀ :=
    MonoidAlgebra.isBrauerPair_mapRingHom_iff.mp (hb₀_map ▸ heD₀_map ▸ hbp₁)
  have hD₀ : MonoidAlgebra.IsDefectGroup b₀ D :=
    (MonoidAlgebra.isDefectGroup_mapRingHom_iff F₁).mp (hb₀_map ▸ hD)
  have hiso₀ : ℱ.IsIso (MonoidAlgebra.blockFusion p hbp₀) := by
    have hbp₀' := (MonoidAlgebra.isBrauerPair_mapRingHom_iff (L := F₁)).mpr hbp₀
    have hfus1 : MonoidAlgebra.blockFusion p hbp₁ = MonoidAlgebra.blockFusion p hbp₀' :=
      blockFusion_eq_of_eq hb₀_map.symm heD₀_map.symm hbp₁ hbp₀'
    have hfus2 : MonoidAlgebra.blockFusion p hbp₀' = MonoidAlgebra.blockFusion p hbp₀ :=
      MonoidAlgebra.blockFusion_mapRingHom_eq (L := F₁) hbp₀
    rwa [← hfus2, ← hfus1]
  let b₂ := MonoidAlgebra.mapRingHom G (algebraMap K F₂) b₀
  let eD₂ := MonoidAlgebra.mapRingHom (Subgroup.centralizer (D : Set G)) (algebraMap K F₂) eD₀
  have hbp₂ : MonoidAlgebra.IsBrauerPair p b₂ D eD₂ :=
    (MonoidAlgebra.isBrauerPair_mapRingHom_iff (L := F₂)).mpr hbp₀
  have hD₂ : MonoidAlgebra.IsDefectGroup b₂ D :=
    (MonoidAlgebra.isDefectGroup_mapRingHom_iff F₂).mpr hD₀
  have hiso₂ : ℱ.IsIso (MonoidAlgebra.blockFusion p hbp₂) := by
    rwa [MonoidAlgebra.blockFusion_mapRingHom_eq (L := F₂) hbp₀]
  exact ⟨b₂, D, eD₂, hbp₂, hD₂, hiso₂⟩

private structure FinCarrier (n : ℕ) : Type where
  val : Fin n

private lemma isBlockRealizable_group_transfer {p : ℕ} [Fact p.Prime]
    {F : Type v} [Field F] [CharP F p]
    {G₁ : Type*} [Group G₁] [Finite G₁] (ℱ : SubgroupFusion P)
    (h : ∃ (b₁ : F[G₁]) (D : Subgroup G₁) (eD₁ : F[Subgroup.centralizer (D : Set G₁)])
      (hbp₁ : MonoidAlgebra.IsBrauerPair p b₁ D eD₁),
      MonoidAlgebra.IsDefectGroup b₁ D ∧ ℱ.IsIso (MonoidAlgebra.blockFusion p hbp₁)) :
    ∃ (G₂ : Type w) (_ : Group G₂) (_ : Finite G₂)
      (b₂ : F[G₂]) (D₂ : Subgroup G₂) (eD₂ : F[Subgroup.centralizer (D₂ : Set G₂)])
      (hbp₂ : MonoidAlgebra.IsBrauerPair p b₂ D₂ eD₂),
      MonoidAlgebra.IsDefectGroup b₂ D₂ ∧ ℱ.IsIso (MonoidAlgebra.blockFusion p hbp₂) := by
  obtain ⟨b₁, D₁, eD₁, hbp₁, hD₁, hiso₁⟩ := h
  obtain ⟨n, ⟨α⟩⟩ := Finite.exists_equiv_fin G₁
  let G₂ : Type w := ULift.{w, 0} (FinCarrier n)
  let e_fin : FinCarrier n ≃ G₁ :=
    ⟨fun x ↦ α.symm x.val, fun g ↦ ⟨α g⟩,
      fun ⟨x⟩ ↦ congrArg FinCarrier.mk (α.apply_symm_apply x), fun g ↦ α.symm_apply_apply g⟩
  let e_ulift : G₂ ≃ G₁ := Equiv.ulift.trans e_fin
  let instG₂ : Group G₂ := e_ulift.group
  let instFinG₂ : Finite G₂ := Finite.of_equiv G₁ e_ulift.symm
  let e : G₁ ≃* G₂ := (e_ulift.mulEquiv).symm
  refine ⟨G₂, instG₂, instFinG₂,
    MonoidAlgebra.domCongr F F e b₁, D₁.map e.toMonoidHom,
    MonoidAlgebra.domCongr F F (MonoidAlgebra.centralizerMapEquiv e D₁) eD₁,
    (MonoidAlgebra.isBrauerPair_map_mulEquiv_iff e).mpr hbp₁,
    (MonoidAlgebra.isDefectGroup_map_mulEquiv_iff e).mpr hD₁,
    isIso_trans hiso₁ ⟨MonoidAlgebra.blockFusionMapEquiv e hbp₁⟩⟩

/-- **Scalar-field and universe independence**: a fusion system `ℱ` is block-realizable at `p` iff
it is realized as the block fusion system of a defect-group Brauer pair of some finite group `G`
in any fixed universe `Type w` over any fixed algebraically closed field `F : Type v` of
characteristic `p`. -/
theorem isBlockRealizable_iff_exists_of_isAlgClosed {p : ℕ} [Fact p.Prime]
    (F : Type v) [Field F] [CharP F p] [IsAlgClosed F] (ℱ : SubgroupFusion P) :
    IsBlockRealizable ℱ p ↔
      ∃ (G : Type w) (_ : Group G) (_ : Finite G) (b : F[G])
        (D : Subgroup G) (eD : F[Subgroup.centralizer (D : Set G)])
        (hbp : MonoidAlgebra.IsBrauerPair p b D eD),
        MonoidAlgebra.IsDefectGroup b D ∧ ℱ.IsIso (MonoidAlgebra.blockFusion p hbp) := by
  constructor
  · rintro ⟨_, F₁, _, _, _, G₁, _, _, b₁, D₁, eD₁, hbp₁, hD₁, hiso₁⟩
    obtain ⟨b', D', eD', hbp', hD', hiso'⟩ :=
      isBlockRealizable_field_transfer F ℱ ⟨b₁, D₁, eD₁, hbp₁, hD₁, hiso₁⟩
    exact isBlockRealizable_group_transfer.{u, v, w} ℱ ⟨b', D', eD', hbp', hD', hiso'⟩
  · rintro ⟨G₁, _, _, b₁, D₁, eD₁, hbp₁, hD₁, hiso₁⟩
    let F₂ := AlgebraicClosure (ZMod p)
    have hchar₂ : CharP F₂ p := charP_of_injective_algebraMap (algebraMap (ZMod p) F₂).injective p
    obtain ⟨b', D', eD', hbp', hD', hiso'⟩ :=
      isBlockRealizable_field_transfer F₂ ℱ ⟨b₁, D₁, eD₁, hbp₁, hD₁, hiso₁⟩
    obtain ⟨G₂, instG₂, instFinG₂, b₂, D₂, eD₂, hbp₂, hD₂, hiso₂⟩ :=
      isBlockRealizable_group_transfer.{u, 0, u} ℱ ⟨b', D', eD', hbp', hD', hiso'⟩
    exact ⟨‹_›, F₂, inferInstance, hchar₂, inferInstance, G₂, instG₂, instFinG₂,
      b₂, D₂, eD₂, hbp₂, hD₂, hiso₂⟩

/-- Universe-polymorphic characterization of `IsBlockRealizable`. -/
theorem isBlockRealizable_iff_exists_field_group (ℱ : SubgroupFusion P) (p : ℕ) :
    IsBlockRealizable ℱ p ↔
      ∃ (_ : Fact p.Prime) (F : Type v) (_ : Field F) (_ : CharP F p) (_ : IsAlgClosed F)
        (G : Type w) (_ : Group G) (_ : Finite G) (b : F[G])
        (D : Subgroup G) (eD : F[Subgroup.centralizer (D : Set G)])
        (hbp : MonoidAlgebra.IsBrauerPair p b D eD),
        MonoidAlgebra.IsDefectGroup b D ∧ ℱ.IsIso (MonoidAlgebra.blockFusion p hbp) := by
  constructor
  · rintro ⟨hp, F₁, _, _, _, G₁, _, _, b₁, D₁, eD₁, hbp₁, hD₁, hiso₁⟩
    let K₀ := ULift.{v, 0} (ZMod p)
    let F₂ : Type v := AlgebraicClosure K₀
    have hcharK₀ : CharP K₀ p := ⟨fun n ↦ by simp [K₀, ULift.ext_iff, ZMod.natCast_eq_zero_iff]⟩
    have hchar₂ : CharP F₂ p := charP_of_injective_algebraMap (algebraMap K₀ F₂).injective p
    obtain ⟨b', D', eD', hbp', hD', hiso'⟩ :=
      isBlockRealizable_field_transfer F₂ ℱ ⟨b₁, D₁, eD₁, hbp₁, hD₁, hiso₁⟩
    obtain ⟨G₂, instG₂, instFinG₂, b₂, D₂, eD₂, hbp₂, hD₂, hiso₂⟩ :=
      isBlockRealizable_group_transfer.{u, v, w} ℱ ⟨b', D', eD', hbp', hD', hiso'⟩
    exact ⟨hp, F₂, inferInstance, hchar₂, inferInstance, G₂, instG₂, instFinG₂,
      b₂, D₂, eD₂, hbp₂, hD₂, hiso₂⟩
  · rintro ⟨hp, F₁, _, _, _, G₁, instG₁, instFinG₁, b₁, D₁, eD₁, hbp₁, hD₁, hiso₁⟩
    exact (isBlockRealizable_iff_exists_of_isAlgClosed.{u, v, w} F₁ ℱ).mpr
      ⟨G₁, instG₁, instFinG₁, b₁, D₁, eD₁, hbp₁, hD₁, hiso₁⟩

/-- `IsBlockRealizable` is invariant under fusion-system isomorphism. -/
theorem IsBlockRealizable.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (p : ℕ) :
    IsBlockRealizable ℱ p ↔ IsBlockRealizable ℰ p := by
  rw [isBlockRealizable_iff_exists_field_group.{u, 0, 0} ℱ p,
    isBlockRealizable_iff_exists_field_group.{v, 0, 0} ℰ p]
  exact ⟨fun ⟨hp, F, iF, cF, acF, G, iG, fG, b, D, eD, hbp, hD, hiso⟩ ↦
      ⟨hp, F, iF, cF, acF, G, iG, fG, b, D, eD, hbp, hD, isIso_trans ⟨e.symm⟩ hiso⟩,
    fun ⟨hp, F, iF, cF, acF, G, iG, fG, b, D, eD, hbp, hD, hiso⟩ ↦
      ⟨hp, F, iF, cF, acF, G, iG, fG, b, D, eD, hbp, hD, isIso_trans ⟨e⟩ hiso⟩⟩

/-- **Brauer Third Main consequence**: every realizable fusion system at a prime `p` is
block-realizable (by the principal `p`-block). -/
theorem IsRealizable.isBlockRealizable {p : ℕ} [Fact p.Prime] {ℱ : SubgroupFusion P}
    (h : ℱ.IsRealizable p) : IsBlockRealizable ℱ p := by
  obtain ⟨G, iG, fG, S, hiso⟩ := (ℱ.isRealizable_iff_exists_group.{u, u} p).mp h
  let F := AlgebraicClosure (ZMod p)
  have hchar : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  let b := MonoidAlgebra.principalBlockIdempotent F G
  let D : Subgroup G := S
  let eD := MonoidAlgebra.principalBlockIdempotent F (Subgroup.centralizer (D : Set G))
  have hbp : MonoidAlgebra.IsBrauerPair p b D eD :=
    ⟨S.isPGroup, MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent F G,
      MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent F _, by
        rw [MonoidAlgebra.brauerRestrict_principalBlockIdempotent D S.isPGroup,
          (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent F _).isIdempotentElem.eq]⟩
  have hD : MonoidAlgebra.IsDefectGroup b D :=
    MonoidAlgebra.isDefectGroup_principalBlockIdempotent_sylow S
  have hfus : MonoidAlgebra.blockFusion p hbp = ofSubgroup D :=
    MonoidAlgebra.blockFusion_principalBlockIdempotent_eq_ofSubgroup D S.isPGroup
  have hiso' : ℱ.IsIso (MonoidAlgebra.blockFusion p hbp) := by rw [hfus]; exact hiso
  exact ⟨‹_›, F, inferInstance, hchar, inferInstance, G, iG, fG, b, D, eD, hbp, hD, hiso'⟩

/-- A fusion system `ℱ` on `P` is **block-exotic** (at prime `p`) if it is saturated and not
block-realizable. -/
def IsBlockExotic (ℱ : SubgroupFusion P) (p : ℕ) : Prop :=
  ℱ.IsSaturated p ∧ ¬ IsBlockRealizable ℱ p

/-- Definitional unfolding of `ℱ.IsBlockExotic p`. -/
theorem isBlockExotic_def (ℱ : SubgroupFusion P) (p : ℕ) :
    IsBlockExotic ℱ p ↔ ℱ.IsSaturated p ∧ ¬ IsBlockRealizable ℱ p := Iff.rfl

/-- Characterization of `ℱ.IsBlockExotic p`. -/
@[grind =] theorem isBlockExotic_iff (ℱ : SubgroupFusion P) (p : ℕ) :
    IsBlockExotic ℱ p ↔ ℱ.IsSaturated p ∧ ¬ IsBlockRealizable ℱ p := Iff.rfl

/-- `IsBlockExotic` is invariant under fusion-system isomorphism. -/
theorem IsBlockExotic.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (p : ℕ) :
    IsBlockExotic ℱ p ↔ IsBlockExotic ℰ p := by
  simp only [isBlockExotic_iff, IsSaturated.congr e p, IsBlockRealizable.congr e p]

/-- Every block-exotic fusion system at prime `p` is saturated. -/
theorem IsBlockExotic.isSaturated {ℱ : SubgroupFusion P} {p : ℕ}
    (h : IsBlockExotic ℱ p) : ℱ.IsSaturated p := h.1

/-- Every block-exotic fusion system at a prime `p` is exotic. -/
theorem IsBlockExotic.isExotic {p : ℕ} [Fact p.Prime] {ℱ : SubgroupFusion P}
    (h : IsBlockExotic ℱ p) : ℱ.IsExotic p :=
  (ℱ.isExotic_iff p).mpr ⟨h.1, fun hreal ↦ h.2 (IsRealizable.isBlockRealizable hreal)⟩

/-- No block-realizable fusion system is block-exotic. -/
theorem IsBlockRealizable.not_isBlockExotic {ℱ : SubgroupFusion P} {p : ℕ}
    (h : IsBlockRealizable ℱ p) : ¬ IsBlockExotic ℱ p :=
  fun hex ↦ hex.2 h

/-- Local instance of the **Block-Exoticity Conjecture** (`Aschbacher--Kessar--Oliver` IV.7.1,
`Craven` 9.4) for a fusion system `ℱ` on `P` at prime `p`: if `ℱ` is exotic, then `ℱ` is
block-exotic. -/
def BlockExoticConjectureAt (ℱ : SubgroupFusion P) (p : ℕ) : Prop :=
  ℱ.IsExotic p → IsBlockExotic ℱ p

/-- Definitional unfolding of `BlockExoticConjectureAt ℱ p`. -/
theorem blockExoticConjectureAt_def (ℱ : SubgroupFusion P) (p : ℕ) :
    BlockExoticConjectureAt ℱ p ↔ (ℱ.IsExotic p → IsBlockExotic ℱ p) := Iff.rfl

/-- Characterization of `BlockExoticConjectureAt ℱ p`. -/
@[grind =] theorem blockExoticConjectureAt_iff (ℱ : SubgroupFusion P) (p : ℕ) :
    BlockExoticConjectureAt ℱ p ↔ (ℱ.IsExotic p → IsBlockExotic ℱ p) := Iff.rfl

/-- `BlockExoticConjectureAt` is invariant under fusion-system isomorphism. -/
theorem BlockExoticConjectureAt.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (p : ℕ) :
    BlockExoticConjectureAt ℱ p ↔ BlockExoticConjectureAt ℰ p := by
  simp only [blockExoticConjectureAt_iff, IsExotic.congr e p, IsBlockExotic.congr e p]

/-- Any non-exotic fusion system satisfies `BlockExoticConjectureAt ℱ p`. -/
theorem BlockExoticConjectureAt.of_not_isExotic {ℱ : SubgroupFusion P} {p : ℕ}
    (h : ¬ ℱ.IsExotic p) : BlockExoticConjectureAt ℱ p :=
  fun hex ↦ absurd hex h

/-- Any block-exotic fusion system satisfies `BlockExoticConjectureAt ℱ p`. -/
theorem BlockExoticConjectureAt.of_isBlockExotic {ℱ : SubgroupFusion P} {p : ℕ}
    (h : IsBlockExotic ℱ p) : BlockExoticConjectureAt ℱ p :=
  fun _ ↦ h

/-- Conditional extraction of `IsBlockExotic` from `BlockExoticConjectureAt` and `IsExotic`. -/
theorem BlockExoticConjectureAt.isBlockExotic_of_isExotic {ℱ : SubgroupFusion P} {p : ℕ}
    (hconj : BlockExoticConjectureAt ℱ p) (hex : ℱ.IsExotic p) : IsBlockExotic ℱ p :=
  hconj hex

end BlockExoticConjecture

/-- Global **Block-Exoticity Conjecture** (`Aschbacher--Kessar--Oliver` IV.7.1, `Craven` 9.4):
every exotic fusion system on any finite `p`-group at any prime `p` is block-exotic. -/
def BlockExoticConjecture : Prop :=
  ∀ {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] (ℱ : SubgroupFusion P),
    IsPGroup p P → BlockExoticConjectureAt ℱ p

/-- Definitional unfolding of `BlockExoticConjecture`. -/
theorem blockExoticConjecture_def :
    BlockExoticConjecture ↔
      ∀ {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] (ℱ : SubgroupFusion P),
        IsPGroup p P → BlockExoticConjectureAt ℱ p :=
  Iff.rfl

/-- Conditional consequence of `BlockExoticConjecture`: every exotic fusion system on a finite
`p`-group (in `Type`) is block-exotic. -/
theorem BlockExoticConjecture.isBlockExotic_of_isExotic (hconj : BlockExoticConjecture)
    {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] {ℱ : SubgroupFusion P}
    (hP : IsPGroup p P) (hex : ℱ.IsExotic p) : IsBlockExotic ℱ p :=
  hconj ℱ hP hex

end SubgroupFusion

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

open SubgroupFusion
open PaperLib.SubgroupFusion

/-- `[Nontrivial]` witness for Brauer Third Main fusion identification: for `G = Equiv.Perm (Fin 3)`
over `ZMod 3` and `A₃ = alternatingGroup (Fin 3)`, the principal-block fusion system
`blockFusion 3 hbp` equals `ofSubgroup A₃`. -/
theorem MonoidAlgebra.blockFusion_principalBlockIdempotent_perm_fin_three_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ∃ hbp : MonoidAlgebra.IsBrauerPair 3
          (MonoidAlgebra.principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3)))
          (alternatingGroup (Fin 3))
          (MonoidAlgebra.principalBlockIdempotent (ZMod 3)
            (Subgroup.centralizer ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) :
              Set (Equiv.Perm (Fin 3))))),
        MonoidAlgebra.blockFusion 3 hbp = ofSubgroup (alternatingGroup (Fin 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hnt, hbp, _⟩ := MonoidAlgebra.isBrauerPair_perm_fin_three_witness
  exact ⟨hnt, hbp, MonoidAlgebra.blockFusion_principalBlockIdempotent_eq_ofSubgroup
    (alternatingGroup (Fin 3)) hbp.isPGroup⟩

/-- Positive `[Nontrivial]` witness for `IsBlockRealizable`: the group-induced fusion system
`ofSubgroup (⊤ : Subgroup (Multiplicative (ZMod p)))` is block-realizable for any prime `p`. -/
theorem SubgroupFusion.isBlockRealizable_ofSubgroup_top_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (Multiplicative (ZMod p)) ∧
      IsBlockRealizable (ofSubgroup (⊤ : Subgroup (Multiplicative (ZMod p)))) p := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial p
  have : Nontrivial (Multiplicative (ZMod p)) := Equiv.nontrivial Multiplicative.toAdd
  refine ⟨inferInstance, ?_⟩
  have hP : IsPGroup p (⊤ : Subgroup (Multiplicative (ZMod p))) :=
    IsPGroup.iff_card.mpr ⟨1, by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card, pow_one]⟩
  have hreal : (ofSubgroup (⊤ : Subgroup (Multiplicative (ZMod p)))).IsRealizable p :=
    ((ofSubgroup (⊤ : Subgroup (Multiplicative (ZMod p)))).isRealizable_iff_exists_group.{0, 0}
        p).mpr
      ⟨Multiplicative (ZMod p), inferInstance, inferInstance, ⟨⊤, ⟨hP, fun _ _ _ ↦ le_top⟩⟩,
        isIso_refl _⟩
  exact SubgroupFusion.IsRealizable.isBlockRealizable hreal

/-- Negative `[Nontrivial]` witness for `IsBlockExotic`: the fusion system
`ofSubgroup (⊤ : Subgroup (Multiplicative (ZMod p)))` is not block-exotic. -/
theorem SubgroupFusion.not_isBlockExotic_ofSubgroup_top_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (Multiplicative (ZMod p)) ∧
      ¬ IsBlockExotic (ofSubgroup (⊤ : Subgroup (Multiplicative (ZMod p)))) p := by
  obtain ⟨hnt, hbr⟩ := SubgroupFusion.isBlockRealizable_ofSubgroup_top_zmod p
  exact ⟨hnt, hbr.not_isBlockExotic⟩

/-- Positive `[Nontrivial]` witness for `BlockExoticConjectureAt`: the fusion system
`ofSubgroup (⊤ : Subgroup (Multiplicative (ZMod p)))` satisfies `BlockExoticConjectureAt`. -/
theorem SubgroupFusion.blockExoticConjectureAt_ofSubgroup_top_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (Multiplicative (ZMod p)) ∧
      BlockExoticConjectureAt (ofSubgroup (⊤ : Subgroup (Multiplicative (ZMod p)))) p := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial p
  have : Nontrivial (Multiplicative (ZMod p)) := Equiv.nontrivial Multiplicative.toAdd
  have hP : IsPGroup p (⊤ : Subgroup (Multiplicative (ZMod p))) :=
    IsPGroup.iff_card.mpr ⟨1, by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card, pow_one]⟩
  have hreal : (ofSubgroup (⊤ : Subgroup (Multiplicative (ZMod p)))).IsRealizable p :=
    ((ofSubgroup (⊤ : Subgroup (Multiplicative (ZMod p)))).isRealizable_iff_exists_group.{0, 0}
        p).mpr
      ⟨Multiplicative (ZMod p), inferInstance, inferInstance, ⟨⊤, ⟨hP, fun _ _ _ ↦ le_top⟩⟩,
        isIso_refl _⟩
  exact ⟨inferInstance, BlockExoticConjectureAt.of_not_isExotic hreal.not_isExotic⟩

end Witnesses
