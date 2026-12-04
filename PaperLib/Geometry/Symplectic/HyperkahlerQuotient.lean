module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symplectic and Hyperkähler Level Quotients, Staged Reduction, and Kempf–Ness Loci

Given a group `G` acting on a space `M` together with moment maps into target spaces, this module
develops the general set-theoretic and topological foundations of Marsden–Weinstein symplectic
quotients, Hitchin–Karlhede–Lindström–Roček hyperkähler quotients, reduction in stages by normal
subgroups, and Kempf–Ness / Donaldson–Uhlenbeck–Yau stability loci:

1. **Invariant moment levels and orbit quotients**: `Symplectic.momentLevel`,
   `Symplectic.LevelOrbitQuotient`, `Symplectic.hyperkahlerLevel`, and
   `Symplectic.HyperkahlerOrbitQuotient`, with equivariant fixed-point invariance criteria.
2. **Reduction in stages (`Symplectic.levelOrbitQuotientStagedEquiv`,
   `Symplectic.hyperkahlerStagedEquiv`)**: for any normal subgroup `H ◁ G`, the quotient group
   `G ⧸ H` acts naturally on the `H`-reduced quotient `M //_{ξ_H} H`, and reducing in two stages
   `(M //_{ξ_H} H) //_{ξ_Q} (G ⧸ H)` is canonically equivalent to the single-stage reduction
   `M //_{(ξ_H, ξ_Q)} G` (and similarly `(M ///_0 H) ///_ξ (G ⧸ H) ≃ M ///_ξ G`).
3. **Analytic Kempf–Ness / DUY stability loci and comparison map**: for a group homomorphism
   `ι : G →* GC` intertwining `MulAction G M` and `MulAction GC M`, the polystable, stable,
   semistable, and unstable loci (`Symplectic.kempfNessPolystable`, `Symplectic.kempfNessStable`,
   `Symplectic.kempfNessSemistable`, `Symplectic.kempfNessUnstable`) are `GC`-invariant, satisfy
   `Stable ⊆ Polystable ⊆ Semistable`, and admit a canonical surjective comparison map
   `Symplectic.duyQuotientMap` which is bijective if and only if every `GC`-orbit intersects the
   hyperkähler level in at most one `G`-orbit.
4. **Kleinian `A₁` hyperkähler model (`Circle ↪ ℂˣ` on `ℂ × ℂ`)**: complete proof that the DUY
   comparison map is bijective for every parameter `(ξ_ℝ, ξ_ℂ) ∈ ℝ × ℂ`, together with concrete
   witnesses separating stable, strictly polystable, strictly semistable, and unstable orbits.

## Main declarations

* `Symplectic.momentLevel`, `Symplectic.momentLevelSubMulAction`, `Symplectic.LevelOrbitQuotient`,
  `Symplectic.hyperkahlerLevel`, `Symplectic.HyperkahlerOrbitQuotient`: moment level sets and
  orbit quotients.
* `Symplectic.stagedQuotientMulAction`, `Symplectic.levelOrbitQuotientStagedEquiv`,
  `Symplectic.hyperkahlerStagedEquiv`: reduction in stages for normal subgroups `H ◁ G`.
* `Symplectic.kempfNessPolystable`, `Symplectic.kempfNessStable`,
  `Symplectic.kempfNessSemistable`, `Symplectic.kempfNessUnstable`,
  `Symplectic.KempfNessQuotient`, `Symplectic.duyQuotientMap`,
  `Symplectic.surjective_duyQuotientMap`, `Symplectic.bijective_duyQuotientMap_iff`: analytic
  stability loci and DUY comparison theorem.
* `Symplectic.kleinianA1RealMoment`, `Symplectic.kleinianA1ComplexMoment`,
  `Symplectic.bijective_duyQuotientMap_kleinianA1`,
  `Symplectic.kleinianA1_stability_witnesses`: Kleinian `A₁` DUY bijectivity and locus separation.
-/

public section

open Filter Set Topology

namespace Symplectic

universe u u' v

/-! ### 1. Symplectic and hyperkähler moment levels and orbit quotients -/

section LevelQuotients

variable {G : Type u} [Group G] {M : Type v} [MulAction G M]
variable {Z : Type*} {ZR : Type*} {ZC : Type*}

/-- The moment level set `μ⁻¹({ξ}) = {m : M | μ m = ξ}`. -/
def momentLevel (μ : M → Z) (ξ : Z) : Set M :=
  {m : M | μ m = ξ}

theorem momentLevel_def (μ : M → Z) (ξ : Z) :
    momentLevel μ ξ = {m : M | μ m = ξ} := by
  rfl

@[simp, grind =]
theorem mem_momentLevel {μ : M → Z} {ξ : Z} {m : M} :
    m ∈ momentLevel μ ξ ↔ μ m = ξ := by
  rfl

/-- An equivariant moment map `μ` at a `G`-fixed parameter `ξ` has a `G`-invariant level set. -/
theorem momentLevel_invariant_of_equivariant [MulAction G Z] {μ : M → Z} {ξ : Z}
    (heq : ∀ (g : G) (m : M), μ (g • m) = g • μ m) (hξ : ∀ g : G, g • ξ = ξ) :
    ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μ ξ → g • m ∈ momentLevel μ ξ := by
  intro g m hm
  rw [mem_momentLevel] at hm ⊢
  rw [heq, hm, hξ]

variable (G) in
/-- A `G`-invariant moment level set packaged as a `SubMulAction G M`. -/
def momentLevelSubMulAction
    (μ : M → Z) (ξ : Z)
    (hinv : ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μ ξ → g • m ∈ momentLevel μ ξ) :
    SubMulAction G M where
  carrier := momentLevel μ ξ
  smul_mem' g _ hm := hinv g hm

@[simp]
theorem mem_momentLevelSubMulAction {μ : M → Z} {ξ : Z}
    {hinv : ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μ ξ → g • m ∈ momentLevel μ ξ} {m : M} :
    m ∈ momentLevelSubMulAction G μ ξ hinv ↔ μ m = ξ := by
  rfl

variable (G) in
/-- The Marsden–Weinstein level orbit quotient `μ⁻¹(ξ) / G`. -/
abbrev LevelOrbitQuotient
    (μ : M → Z) (ξ : Z)
    (hinv : ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μ ξ → g • m ∈ momentLevel μ ξ) :
    Type v :=
  MulAction.orbitRel.Quotient G (momentLevelSubMulAction G μ ξ hinv)

/-- The hyperkähler joint moment level set `μ_ℝ⁻¹(ξ_ℝ) ∩ μ_ℂ⁻¹(ξ_ℂ)`. -/
def hyperkahlerLevel (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC) : Set M :=
  momentLevel μR ξR ∩ momentLevel μC ξC

@[simp, grind =]
theorem mem_hyperkahlerLevel {μR : M → ZR} {μC : M → ZC} {ξR : ZR} {ξC : ZC} {m : M} :
    m ∈ hyperkahlerLevel μR μC ξR ξC ↔ μR m = ξR ∧ μC m = ξC := by
  rfl

variable (G) in
/-- Joint `G`-invariant hyperkähler level set as a `SubMulAction G M`. -/
def hyperkahlerLevelSubMulAction
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hinv : ∀ (g : G) ⦃m : M⦄,
      m ∈ hyperkahlerLevel μR μC ξR ξC → g • m ∈ hyperkahlerLevel μR μC ξR ξC) :
    SubMulAction G M where
  carrier := hyperkahlerLevel μR μC ξR ξC
  smul_mem' g _ hm := hinv g hm

@[simp]
theorem mem_hyperkahlerLevelSubMulAction {μR : M → ZR} {μC : M → ZC} {ξR : ZR} {ξC : ZC}
    {hG : ∀ (g : G) ⦃m : M⦄,
      m ∈ hyperkahlerLevel μR μC ξR ξC → g • m ∈ hyperkahlerLevel μR μC ξR ξC} {m : M} :
    m ∈ hyperkahlerLevelSubMulAction G μR μC ξR ξC hG ↔
      m ∈ hyperkahlerLevel μR μC ξR ξC := by
  rfl

variable (G) in
/-- The hyperkähler quotient `(μ_ℝ⁻¹(ξ_ℝ) ∩ μ_ℂ⁻¹(ξ_ℂ)) / G`. -/
abbrev HyperkahlerOrbitQuotient
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hinv : ∀ (g : G) ⦃m : M⦄,
      m ∈ hyperkahlerLevel μR μC ξR ξC → g • m ∈ hyperkahlerLevel μR μC ξR ξC) :
    Type v :=
  MulAction.orbitRel.Quotient G (hyperkahlerLevelSubMulAction G μR μC ξR ξC hinv)

end LevelQuotients

/-! ### 2. Reduction in stages by a normal subgroup `H ◁ G` -/

section StagedReduction

variable {G : Type u} [Group G] (H : Subgroup G)
variable {M : Type v} [MulAction G M]
variable {ZH : Type*} {ZQ : Type*}

/-- Induced `SubMulAction H M` on a `G`-invariant moment level set `μH⁻¹(ξH)` for `H ≤ G`. -/
def subgroupLevelSubMulAction (μH : M → ZH) (ξH : ZH)
    (hGH : ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μH ξH → g • m ∈ momentLevel μH ξH) :
    SubMulAction H M where
  carrier := momentLevel μH ξH
  smul_mem' h _ hm := hGH (h : G) hm

@[simp]
theorem mem_subgroupLevelSubMulAction {H : Subgroup G} {μH : M → ZH} {ξH : ZH}
    {hGH : ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μH ξH → g • m ∈ momentLevel μH ξH} {m : M} :
    m ∈ subgroupLevelSubMulAction H μH ξH hGH ↔ m ∈ momentLevel μH ξH := by
  rfl

/-- When `μH⁻¹(ξH)` is `G`-invariant and `H ◁ G`, the quotient group `G ⧸ H` acts canonically on
the first-stage orbit quotient `μH⁻¹(ξH) / H`. -/
instance stagedQuotientMulAction [hN : H.Normal] (μH : M → ZH) (ξH : ZH)
    (hGH : ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μH ξH → g • m ∈ momentLevel μH ξH) :
    MulAction (G ⧸ H)
      (MulAction.orbitRel.Quotient H (subgroupLevelSubMulAction H μH ξH hGH)) where
  smul q x :=
    Quotient.liftOn₂' q x
      (fun g m ↦
        (Quotient.mk''
          ⟨g • m.1, mem_subgroupLevelSubMulAction.mpr
            (hGH g (mem_subgroupLevelSubMulAction.mp m.2))⟩ :
          MulAction.orbitRel.Quotient H (subgroupLevelSubMulAction H μH ξH hGH)))
      (by
        rintro g₁ m₁ g₂ m₂ hg ⟨h, heq⟩
        have hm₁ : (h : G) • m₂.1 = m₁.1 := congrArg Subtype.val heq
        rw [QuotientGroup.leftRel_apply] at hg
        apply Quotient.sound'
        let k : G := g₁ * (h : G) * g₂⁻¹
        have hkH : k ∈ H := by
          have hk_eq : k = g₁ * ((h : G) * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := by
            simp [k, mul_inv_rev, mul_assoc]
          rw [hk_eq]
          exact hN.conj_mem _ (H.mul_mem h.2 (H.inv_mem hg)) g₁
        refine ⟨⟨k, hkH⟩, Subtype.ext ?_⟩
        change k • (g₂ • m₂.1) = g₁ • m₁.1
        rw [← hm₁]
        simp only [k, mul_smul, inv_smul_smul])
  one_smul x := by
    refine Quotient.inductionOn' x fun m ↦ ?_
    change (Quotient.mk'' ⟨(1 : G) • m.1, _⟩ :
      MulAction.orbitRel.Quotient H (subgroupLevelSubMulAction H μH ξH hGH)) = Quotient.mk'' m
    simp
  mul_smul q₁ q₂ x := by
    refine QuotientGroup.induction_on q₁ fun g₁ ↦
      QuotientGroup.induction_on q₂ fun g₂ ↦
        Quotient.inductionOn' x fun m ↦ ?_
    change (Quotient.mk'' ⟨(g₁ * g₂) • m.1, _⟩ :
      MulAction.orbitRel.Quotient H (subgroupLevelSubMulAction H μH ξH hGH)) =
        Quotient.mk'' ⟨g₁ • (g₂ • m.1), _⟩
    congr 1
    exact Subtype.ext (mul_smul g₁ g₂ m.1)

@[simp]
theorem stagedQuotient_quotientGroupMk_smul [H.Normal] (μH : M → ZH) (ξH : ZH)
    (hGH : ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μH ξH → g • m ∈ momentLevel μH ξH)
    (g : G) (m : subgroupLevelSubMulAction H μH ξH hGH) :
    (QuotientGroup.mk g : G ⧸ H) •
        (Quotient.mk'' m :
          MulAction.orbitRel.Quotient H (subgroupLevelSubMulAction H μH ξH hGH)) =
      Quotient.mk''
        ⟨g • m.1, mem_subgroupLevelSubMulAction.mpr
          (hGH g (mem_subgroupLevelSubMulAction.mp m.2))⟩ := by
  rfl

/-- An `H`-invariant residual moment map `μQ : M → ZQ` on `μH⁻¹(ξH)` descends to the first-stage
quotient `μH⁻¹(ξH) / H`. -/
def stagedDescendMoment (μH : M → ZH) (ξH : ZH)
    (hGH : ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μH ξH → g • m ∈ momentLevel μH ξH)
    (μQ : M → ZQ) (hHQ : ∀ (h : H) ⦃m : M⦄, m ∈ momentLevel μH ξH → μQ ((h : G) • m) = μQ m) :
    MulAction.orbitRel.Quotient H (subgroupLevelSubMulAction H μH ξH hGH) → ZQ :=
  fun q ↦ Quotient.liftOn' q (fun m ↦ μQ m.1) (by
    rintro m₁ m₂ ⟨h, heq⟩
    have hm₁ : (h : G) • m₂.1 = m₁.1 := congrArg Subtype.val heq
    rw [← hm₁, hHQ h (mem_subgroupLevelSubMulAction.mp m₂.2)])

@[simp]
theorem stagedDescendMoment_mk (μH : M → ZH) (ξH : ZH)
    (hGH : ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μH ξH → g • m ∈ momentLevel μH ξH)
    (μQ : M → ZQ) (hHQ : ∀ (h : H) ⦃m : M⦄, m ∈ momentLevel μH ξH → μQ ((h : G) • m) = μQ m)
    (m : subgroupLevelSubMulAction H μH ξH hGH) :
    stagedDescendMoment H μH ξH hGH μQ hHQ (Quotient.mk'' m) = μQ m.1 := by
  rfl

/-- **Reduction in stages (symplectic form).** For `H ◁ G`, reducing `M` first by `H` at `ξH` and
then by `G ⧸ H` at `ξQ` is canonically equivalent to reducing `M` in one step by `G` at `(ξH, ξQ)`.
-/
def levelOrbitQuotientStagedEquiv [H.Normal] (μH : M → ZH) (ξH : ZH)
    (hGH : ∀ (g : G) ⦃m : M⦄, m ∈ momentLevel μH ξH → g • m ∈ momentLevel μH ξH)
    (μQ : M → ZQ) (ξQ : ZQ)
    (hHQ : ∀ (h : H) ⦃m : M⦄, m ∈ momentLevel μH ξH → μQ ((h : G) • m) = μQ m)
    (hGQ : ∀ (g : G) ⦃m : M⦄,
      m ∈ momentLevel μH ξH → μQ m = ξQ → μQ (g • m) = ξQ) :
    LevelOrbitQuotient (G ⧸ H) (stagedDescendMoment H μH ξH hGH μQ hHQ) ξQ
      (by
        rintro q x hx
        refine QuotientGroup.induction_on q fun g ↦
          Quotient.inductionOn' x (fun m hm ↦ ?_) hx
        rw [mem_momentLevel, stagedDescendMoment_mk] at hm
        rw [mem_momentLevel, stagedQuotient_quotientGroupMk_smul, stagedDescendMoment_mk]
        exact hGQ g (mem_subgroupLevelSubMulAction.mp m.2) hm) ≃
      LevelOrbitQuotient G (fun m ↦ (μH m, μQ m)) (ξH, ξQ)
        (by
          intro g m hm
          rw [mem_momentLevel, Prod.mk.injEq] at hm ⊢
          exact ⟨mem_momentLevel.mp (hGH g (mem_momentLevel.mpr hm.1)),
            hGQ g (mem_momentLevel.mpr hm.1) hm.2⟩) := by
  let hQ_inv : ∀ (q : G ⧸ H) ⦃x : MulAction.orbitRel.Quotient H
      (subgroupLevelSubMulAction H μH ξH hGH)⦄,
      x ∈ momentLevel (stagedDescendMoment H μH ξH hGH μQ hHQ) ξQ →
        q • x ∈ momentLevel (stagedDescendMoment H μH ξH hGH μQ hHQ) ξQ := by
    rintro q x hx
    refine QuotientGroup.induction_on q fun g ↦
      Quotient.inductionOn' x (fun m hm ↦ ?_) hx
    rw [mem_momentLevel, stagedDescendMoment_mk] at hm
    rw [mem_momentLevel, stagedQuotient_quotientGroupMk_smul, stagedDescendMoment_mk]
    exact hGQ g (mem_subgroupLevelSubMulAction.mp m.2) hm
  let hG_joint : ∀ (g : G) ⦃m : M⦄,
      m ∈ momentLevel (fun x ↦ (μH x, μQ x)) (ξH, ξQ) →
        g • m ∈ momentLevel (fun x ↦ (μH x, μQ x)) (ξH, ξQ) := by
    intro g m hm
    rw [mem_momentLevel, Prod.mk.injEq] at hm ⊢
    exact ⟨mem_momentLevel.mp (hGH g (mem_momentLevel.mpr hm.1)),
      hGQ g (mem_momentLevel.mpr hm.1) hm.2⟩
  let S₂ := momentLevelSubMulAction (G ⧸ H) (stagedDescendMoment H μH ξH hGH μQ hHQ) ξQ hQ_inv
  let SG := momentLevelSubMulAction G (fun m ↦ (μH m, μQ m)) (ξH, ξQ) hG_joint
  let liftInner : ∀ (x : MulAction.orbitRel.Quotient H (subgroupLevelSubMulAction H μH ξH hGH)),
      stagedDescendMoment H μH ξH hGH μQ hHQ x = ξQ →
        LevelOrbitQuotient G (fun m ↦ (μH m, μQ m)) (ξH, ξQ) hG_joint :=
    fun x ↦ Quotient.hrecOn' (φ := fun y ↦
        stagedDescendMoment H μH ξH hGH μQ hHQ y = ξQ →
          LevelOrbitQuotient G (fun m ↦ (μH m, μQ m)) (ξH, ξQ) hG_joint) x
      (fun m (hmQ : μQ m.1 = ξQ) ↦
        have hmH : μH m.1 = ξH := mem_momentLevel.mp (mem_subgroupLevelSubMulAction.mp m.2)
        (Quotient.mk'' ⟨m.1, mem_momentLevelSubMulAction.mpr (Prod.ext hmH hmQ)⟩ :
          MulAction.orbitRel.Quotient G SG))
      (by
        rintro m₁ m₂ ⟨h, heq⟩
        have hm₁ : (h : G) • m₂.1 = m₁.1 := congrArg Subtype.val heq
        have hprop : (μQ m₁.1 = ξQ) = (μQ m₂.1 = ξQ) := by
          rw [← hm₁, hHQ h (mem_subgroupLevelSubMulAction.mp m₂.2)]
        refine Function.hfunext hprop fun hmQ₁ hmQ₂ _ ↦ heq_of_eq ?_
        apply Quotient.sound'
        exact ⟨(h : G), Subtype.ext hm₁⟩)
  refine
    { toFun := fun z ↦ Quotient.liftOn' z
        (fun y : S₂ ↦ liftInner y.1 (mem_momentLevelSubMulAction.mp y.2))
        (by
          rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨q, hq⟩
          have hx₁' : q • x₂ = x₁ := congrArg Subtype.val hq
          clear hq
          dsimp only
          revert hx₁
          rw [← hx₁']
          refine QuotientGroup.induction_on q fun g ↦ ?_
          refine Quotient.inductionOn' x₂ (fun m hm₂ hm₁ ↦ ?_) hx₂
          have hsmul :
              liftInner ((QuotientGroup.mk g : G ⧸ H) • Quotient.mk'' m)
                  (mem_momentLevelSubMulAction.mp hm₁) =
                liftInner
                  (Quotient.mk'' ⟨g • m.1, mem_subgroupLevelSubMulAction.mpr
                    (hGH g (mem_subgroupLevelSubMulAction.mp m.2))⟩)
                  (by
                    have hm₁' := mem_momentLevelSubMulAction.mp hm₁
                    simpa only [stagedQuotient_quotientGroupMk_smul] using hm₁') := by
            congr 1
          rw [hsmul]
          dsimp only [liftInner, Quotient.hrecOn', Quotient.hrecOn, Quot.hrecOn]
          apply Quotient.sound'
          exact ⟨g, rfl⟩)
      invFun := fun w ↦ Quotient.liftOn' w
        (fun m : SG ↦
          have hm_eq : (μH m.1, μQ m.1) = (ξH, ξQ) := by
            have hm_mem : m.1 ∈ momentLevelSubMulAction G (fun m ↦ (μH m, μQ m)) (ξH, ξQ)
                hG_joint := m.2
            rwa [mem_momentLevelSubMulAction] at hm_mem
          have hm : μH m.1 = ξH ∧ μQ m.1 = ξQ := Prod.mk.inj hm_eq
          (Quotient.mk''
            ⟨(Quotient.mk''
              ⟨m.1, mem_subgroupLevelSubMulAction.mpr (mem_momentLevel.mpr hm.1)⟩ :
              MulAction.orbitRel.Quotient H (subgroupLevelSubMulAction H μH ξH hGH)),
              mem_momentLevelSubMulAction.mpr hm.2⟩ :
            MulAction.orbitRel.Quotient (G ⧸ H) S₂))
        (by
          rintro m₁ m₂ ⟨g, hg⟩
          have hm₁ : g • m₂.1 = m₁.1 := congrArg Subtype.val hg
          have hm₁_eq : (μH m₁.1, μQ m₁.1) = (ξH, ξQ) := by
            have hm₁_mem : m₁.1 ∈ momentLevelSubMulAction G (fun m ↦ (μH m, μQ m)) (ξH, ξQ)
                hG_joint := m₁.2
            rwa [mem_momentLevelSubMulAction] at hm₁_mem
          have hm₂_eq : (μH m₂.1, μQ m₂.1) = (ξH, ξQ) := by
            have hm₂_mem : m₂.1 ∈ momentLevelSubMulAction G (fun m ↦ (μH m, μQ m)) (ξH, ξQ)
                hG_joint := m₂.2
            rwa [mem_momentLevelSubMulAction] at hm₂_mem
          have h₁ : μH m₁.1 = ξH ∧ μQ m₁.1 = ξQ := Prod.mk.inj hm₁_eq
          have h₂ : μH m₂.1 = ξH ∧ μQ m₂.1 = ξQ := Prod.mk.inj hm₂_eq
          let u₁ : subgroupLevelSubMulAction H μH ξH hGH :=
            ⟨m₁.1, mem_subgroupLevelSubMulAction.mpr (mem_momentLevel.mpr h₁.1)⟩
          let u₂ : subgroupLevelSubMulAction H μH ξH hGH :=
            ⟨m₂.1, mem_subgroupLevelSubMulAction.mpr (mem_momentLevel.mpr h₂.1)⟩
          apply Quotient.sound'
          refine ⟨QuotientGroup.mk g, Subtype.ext ?_⟩
          change (QuotientGroup.mk g : G ⧸ H) •
            (Quotient.mk'' u₂ :
              MulAction.orbitRel.Quotient H (subgroupLevelSubMulAction H μH ξH hGH)) =
            Quotient.mk'' u₁
          rw [stagedQuotient_quotientGroupMk_smul]
          congr 1
          exact Subtype.ext hm₁)
      left_inv := fun z ↦ by
        refine Quotient.inductionOn' z fun ⟨x, hx⟩ ↦ ?_
        revert hx
        refine Quotient.inductionOn' x fun m hx ↦ ?_
        rfl
      right_inv := fun w ↦
        Quotient.inductionOn' w fun _ ↦ rfl }

/-- Invariance of the joint product level set `(μR, μC)⁻¹(ξR, ξC)` from `hyperkahlerLevel`
invariance. -/
theorem hyperkahlerProdLevel_inv {ZR : Type*} {ZC : Type*}
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hG : ∀ (g : G) ⦃m : M⦄,
      m ∈ hyperkahlerLevel μR μC ξR ξC → g • m ∈ hyperkahlerLevel μR μC ξR ξC) :
    ∀ (g : G) ⦃m : M⦄,
      m ∈ momentLevel (fun x ↦ (μR x, μC x)) (ξR, ξC) →
        g • m ∈ momentLevel (fun x ↦ (μR x, μC x)) (ξR, ξC) := by
  intro g m hm
  rw [mem_momentLevel] at hm ⊢
  rcases Prod.mk.inj hm with ⟨hR, hC⟩
  obtain ⟨hR', hC'⟩ := mem_hyperkahlerLevel.mp (hG g (mem_hyperkahlerLevel.mpr ⟨hR, hC⟩))
  exact Prod.ext hR' hC'

/-- **Hyperkähler reduction in stages (`(M ///_0 H) ///_ξ (G ⧸ H) ≃ M ///_ξ G`).** When a normal
subgroup `H ◁ G` acts with `G`-equivariant `(G ⧸ H)`-constant hyperkähler moment maps `(μR, μC)`
at `G`-fixed levels `(ξR, ξC)` (with `ξ_H = 0` coinciding with the `H`-level of `(ξR, ξC)`), the
two-stage hyperkähler quotient by `H` at `(ξR, ξC)` and then by `G ⧸ H` is canonically equivalent
to the single-stage hyperkähler quotient by `G`. -/
def hyperkahlerStagedEquiv [H.Normal] {ZR : Type*} {ZC : Type*}
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hG : ∀ (g : G) ⦃m : M⦄,
      m ∈ hyperkahlerLevel μR μC ξR ξC → g • m ∈ hyperkahlerLevel μR μC ξR ξC) :
    MulAction.orbitRel.Quotient (G ⧸ H)
      (MulAction.orbitRel.Quotient H
        (subgroupLevelSubMulAction (ZH := ZR × ZC) H (fun m ↦ (μR m, μC m)) (ξR, ξC)
          (hyperkahlerProdLevel_inv μR μC ξR ξC hG))) ≃
      HyperkahlerOrbitQuotient G μR μC ξR ξC hG := by
  let hGH := hyperkahlerProdLevel_inv μR μC ξR ξC hG
  let SH := subgroupLevelSubMulAction (ZH := ZR × ZC) H (fun x ↦ (μR x, μC x)) (ξR, ξC) hGH
  refine
    { toFun := fun z ↦ Quotient.liftOn' z
        (fun x : MulAction.orbitRel.Quotient H SH ↦ Quotient.liftOn' x
          (fun m : SH ↦
            have hm_eq : (μR m.1, μC m.1) = (ξR, ξC) := by
              have hm_mem : m.1 ∈ subgroupLevelSubMulAction H (fun x ↦ (μR x, μC x)) (ξR, ξC)
                  hGH := m.2
              rwa [mem_subgroupLevelSubMulAction, mem_momentLevel] at hm_mem
            have hm : μR m.1 = ξR ∧ μC m.1 = ξC := Prod.mk.inj hm_eq
            (Quotient.mk''
              ⟨m.1, mem_hyperkahlerLevelSubMulAction.mpr
                (mem_hyperkahlerLevel.mpr hm)⟩ :
              HyperkahlerOrbitQuotient G μR μC ξR ξC hG))
          (by
            rintro m₁ m₂ ⟨h, heq⟩
            have hm₁ : (h : G) • m₂.1 = m₁.1 := congrArg Subtype.val heq
            apply Quotient.sound'
            exact ⟨(h : G), Subtype.ext hm₁⟩))
        (by
          rintro x₁ x₂ ⟨q, hq⟩
          subst hq
          refine QuotientGroup.induction_on q fun g ↦ Quotient.inductionOn' x₂ fun m ↦ ?_
          have hm_mem : m.1 ∈ subgroupLevelSubMulAction H (fun x ↦ (μR x, μC x)) (ξR, ξC)
              hGH := m.2
          have hsmul :
              ((QuotientGroup.mk g : G ⧸ H) •
                (Quotient.mk'' m : MulAction.orbitRel.Quotient H SH)) =
              Quotient.mk'' ⟨g • m.1, mem_subgroupLevelSubMulAction.mpr
                (hGH g (mem_subgroupLevelSubMulAction.mp hm_mem))⟩ :=
            stagedQuotient_quotientGroupMk_smul
              H (fun x ↦ (μR x, μC x)) (ξR, ξC) hGH g m
          dsimp only
          change Quotient.liftOn'
              ((QuotientGroup.mk g : G ⧸ H) •
                (Quotient.mk'' m : MulAction.orbitRel.Quotient H SH)) _ _ = _
          rw [hsmul]
          apply Quotient.sound'
          exact ⟨g, rfl⟩)
      invFun := fun w ↦ Quotient.liftOn' w
        (fun m ↦
          have hm : μR m.1 = ξR ∧ μC m.1 = ξC :=
            mem_hyperkahlerLevel.mp (mem_hyperkahlerLevelSubMulAction.mp m.2)
          have hm_sub : m.1 ∈ subgroupLevelSubMulAction H (fun x ↦ (μR x, μC x)) (ξR, ξC) hGH :=
            mem_subgroupLevelSubMulAction.mpr (mem_momentLevel.mpr (Prod.ext hm.1 hm.2))
          (Quotient.mk''
            (Quotient.mk'' (⟨m.1, hm_sub⟩ : SH) :
              MulAction.orbitRel.Quotient H SH) :
            MulAction.orbitRel.Quotient (G ⧸ H) (MulAction.orbitRel.Quotient H SH)))
        (by
          rintro m₁ m₂ ⟨g, hg⟩
          have hm₁ : g • m₂.1 = m₁.1 := congrArg Subtype.val hg
          have h₁ : μR m₁.1 = ξR ∧ μC m₁.1 = ξC :=
            mem_hyperkahlerLevel.mp (mem_hyperkahlerLevelSubMulAction.mp m₁.2)
          have h₂ : μR m₂.1 = ξR ∧ μC m₂.1 = ξC :=
            mem_hyperkahlerLevel.mp (mem_hyperkahlerLevelSubMulAction.mp m₂.2)
          have hu₁ : m₁.1 ∈ subgroupLevelSubMulAction H (fun x ↦ (μR x, μC x)) (ξR, ξC) hGH :=
            mem_subgroupLevelSubMulAction.mpr (mem_momentLevel.mpr (Prod.ext h₁.1 h₁.2))
          have hu₂ : m₂.1 ∈ subgroupLevelSubMulAction H (fun x ↦ (μR x, μC x)) (ξR, ξC) hGH :=
            mem_subgroupLevelSubMulAction.mpr (mem_momentLevel.mpr (Prod.ext h₂.1 h₂.2))
          let u₁ : SH := ⟨m₁.1, hu₁⟩
          let u₂ : SH := ⟨m₂.1, hu₂⟩
          apply Quotient.sound'
          refine ⟨QuotientGroup.mk g, ?_⟩
          change (QuotientGroup.mk g : G ⧸ H) •
            (Quotient.mk'' u₂ : MulAction.orbitRel.Quotient H SH) = Quotient.mk'' u₁
          rw [stagedQuotient_quotientGroupMk_smul H (fun x ↦ (μR x, μC x)) (ξR, ξC) hGH g u₂]
          congr 1
          exact Subtype.ext hm₁)
      left_inv := fun z ↦
        Quotient.inductionOn' z fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl
      right_inv := fun w ↦
        Quotient.inductionOn' w fun _ ↦ rfl }

end StagedReduction

/-! ### 3. Analytic Kempf–Ness / DUY stability loci and quotient comparison -/

section KempfNess

variable {G : Type u} [Group G] {GC : Type u'} [Group GC]
variable {M : Type v} [MulAction G M] [MulAction GC M]
variable {ZR : Type*} {ZC : Type*}

variable (GC) in
/-- Analytic `ξR`-polystable locus `{m : M | ∃ g : GC, μR (g • m) = ξR}`: points whose `GC`-orbit
meets `μR⁻¹({ξR})`. -/
def kempfNessPolystable (μR : M → ZR) (ξR : ZR) : Set M :=
  {m : M | ∃ g : GC, μR (g • m) = ξR}

@[simp, grind =]
theorem mem_kempfNessPolystable {μR : M → ZR} {ξR : ZR} {m : M} :
    m ∈ kempfNessPolystable GC μR ξR ↔ ∃ g : GC, μR (g • m) = ξR := by
  rfl

variable (GC) in
/-- Analytic `ξR`-stable locus: `ξR`-polystable points with finite `GC`-stabilizer. -/
def kempfNessStable (μR : M → ZR) (ξR : ZR) : Set M :=
  {m : M | m ∈ kempfNessPolystable GC μR ξR ∧ (MulAction.stabilizer GC m : Set GC).Finite}

@[simp, grind =]
theorem mem_kempfNessStable {μR : M → ZR} {ξR : ZR} {m : M} :
    m ∈ kempfNessStable GC μR ξR ↔
      m ∈ kempfNessPolystable GC μR ξR ∧ (MulAction.stabilizer GC m : Set GC).Finite := by
  rfl

variable (GC) in
/-- Analytic `ξR`-semistable locus: points whose `GC`-orbit closure meets the `ξR`-polystable
locus. -/
def kempfNessSemistable [TopologicalSpace M] (μR : M → ZR) (ξR : ZR) : Set M :=
  {m : M | (closure (MulAction.orbit GC m) ∩ kempfNessPolystable GC μR ξR).Nonempty}

@[simp, grind =]
theorem mem_kempfNessSemistable [TopologicalSpace M] {μR : M → ZR} {ξR : ZR} {m : M} :
    m ∈ kempfNessSemistable GC μR ξR ↔
      (closure (MulAction.orbit GC m) ∩ kempfNessPolystable GC μR ξR).Nonempty := by
  rfl

variable (GC) in
/-- Analytic `ξR`-unstable locus: complement of the `ξR`-semistable locus. -/
def kempfNessUnstable [TopologicalSpace M] (μR : M → ZR) (ξR : ZR) : Set M :=
  (kempfNessSemistable GC μR ξR)ᶜ

@[simp, grind =]
theorem mem_kempfNessUnstable [TopologicalSpace M] {μR : M → ZR} {ξR : ZR} {m : M} :
    m ∈ kempfNessUnstable GC μR ξR ↔ m ∉ kempfNessSemistable GC μR ξR := by
  rfl

/-- `kempfNessPolystable` is invariant under the action of `GC`. -/
theorem smul_mem_kempfNessPolystable {μR : M → ZR} {ξR : ZR} (g : GC) {m : M}
    (hm : m ∈ kempfNessPolystable GC μR ξR) :
    g • m ∈ kempfNessPolystable GC μR ξR := by
  obtain ⟨h, hh⟩ := hm
  exact ⟨h * g⁻¹, by simpa [mul_smul] using hh⟩

/-- `kempfNessStable` is invariant under the action of `GC`. -/
theorem smul_mem_kempfNessStable {μR : M → ZR} {ξR : ZR} (g : GC) {m : M}
    (hm : m ∈ kempfNessStable GC μR ξR) :
    g • m ∈ kempfNessStable GC μR ξR := by
  rw [mem_kempfNessStable] at hm ⊢
  refine ⟨smul_mem_kempfNessPolystable g hm.1, ?_⟩
  have hconj : (MulAction.stabilizer GC (g • m) : Set GC) =
      (fun k : GC ↦ g * k * g⁻¹) '' (MulAction.stabilizer GC m : Set GC) := by
    ext k
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_image]
    constructor
    · intro hk
      refine ⟨g⁻¹ * k * g, ?_, by group⟩
      rw [mul_smul, mul_smul, hk, inv_smul_smul]
    · rintro ⟨h, hh, rfl⟩
      rw [mul_smul, mul_smul, inv_smul_smul, hh]
  rw [hconj]
  exact hm.2.image _

/-- `kempfNessSemistable` is invariant under the action of `GC`. -/
theorem smul_mem_kempfNessSemistable [TopologicalSpace M] {μR : M → ZR} {ξR : ZR}
    (g : GC) {m : M} (hm : m ∈ kempfNessSemistable GC μR ξR) :
    g • m ∈ kempfNessSemistable GC μR ξR := by
  have horb : MulAction.orbit GC (g • m) = MulAction.orbit GC m :=
    MulAction.orbit_eq_iff.mpr ⟨g, rfl⟩
  simpa only [mem_kempfNessSemistable, horb] using hm

/-- `kempfNessUnstable` is invariant under the action of `GC`. -/
theorem smul_mem_kempfNessUnstable [TopologicalSpace M] {μR : M → ZR} {ξR : ZR}
    (g : GC) {m : M} (hm : m ∈ kempfNessUnstable GC μR ξR) :
    g • m ∈ kempfNessUnstable GC μR ξR := by
  rw [mem_kempfNessUnstable] at hm ⊢
  intro hcontra
  exact hm (by simpa using smul_mem_kempfNessSemistable g⁻¹ hcontra)

/-- Inclusion `kempfNessStable ⊆ kempfNessPolystable`. -/
theorem kempfNessStable_subset_polystable (μR : M → ZR) (ξR : ZR) :
    kempfNessStable GC μR ξR ⊆ kempfNessPolystable GC μR ξR := by
  intro _ hm
  exact hm.1

/-- Inclusion `kempfNessPolystable ⊆ kempfNessSemistable`. -/
theorem kempfNessPolystable_subset_semistable [TopologicalSpace M] (μR : M → ZR) (ξR : ZR) :
    kempfNessPolystable GC μR ξR ⊆ kempfNessSemistable GC μR ξR := by
  intro m hm
  exact ⟨m, subset_closure (MulAction.mem_orbit_self m), hm⟩

variable (GC) in
/-- The `GC`-invariant complex polystable level `μC⁻¹(ξC) ∩ kempfNessPolystable GC μR ξR`. -/
def kempfNessSubMulAction
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hC : ∀ (g : GC) ⦃m : M⦄, m ∈ momentLevel μC ξC → g • m ∈ momentLevel μC ξC) :
    SubMulAction GC M where
  carrier := momentLevel μC ξC ∩ kempfNessPolystable GC μR ξR
  smul_mem' g _ hm := ⟨hC g hm.1, smul_mem_kempfNessPolystable g hm.2⟩

@[simp]
theorem mem_kempfNessSubMulAction {μR : M → ZR} {μC : M → ZC} {ξR : ZR} {ξC : ZC}
    {hC : ∀ (g : GC) ⦃m : M⦄, m ∈ momentLevel μC ξC → g • m ∈ momentLevel μC ξC} {m : M} :
    m ∈ kempfNessSubMulAction GC μR μC ξR ξC hC ↔
      m ∈ momentLevel μC ξC ∧ m ∈ kempfNessPolystable GC μR ξR := by
  rfl

theorem mem_kempfNessSubMulAction_of_hyperkahler
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hG : ∀ (g : G) ⦃m : M⦄,
      m ∈ hyperkahlerLevel μR μC ξR ξC → g • m ∈ hyperkahlerLevel μR μC ξR ξC)
    (hC : ∀ (g : GC) ⦃m : M⦄, m ∈ momentLevel μC ξC → g • m ∈ momentLevel μC ξC)
    (m : hyperkahlerLevelSubMulAction G μR μC ξR ξC hG) :
    m.1 ∈ kempfNessSubMulAction GC μR μC ξR ξC hC := by
  obtain ⟨hR, hC'⟩ := mem_hyperkahlerLevel.mp (mem_hyperkahlerLevelSubMulAction.mp m.2)
  exact mem_kempfNessSubMulAction.mpr
    ⟨mem_momentLevel.mpr hC', mem_kempfNessPolystable.mpr ⟨1, by simpa using hR⟩⟩

variable (GC) in
/-- The holomorphic / GIT quotient `(μC⁻¹(ξC) ∩ M^{ps}) / GC`. -/
abbrev KempfNessQuotient
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hC : ∀ (g : GC) ⦃m : M⦄, m ∈ momentLevel μC ξC → g • m ∈ momentLevel μC ξC) :
    Type v :=
  MulAction.orbitRel.Quotient GC (kempfNessSubMulAction GC μR μC ξR ξC hC)

/-- **Canonical DUY / Kempf–Ness comparison map**
`(μR⁻¹(ξR) ∩ μC⁻¹(ξC)) / G → (μC⁻¹(ξC) ∩ M^{ps}) / GC`. -/
def duyQuotientMap (ι : G →* GC) (hcompat : ∀ (g : G) (m : M), ι g • m = g • m)
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hG : ∀ (g : G) ⦃m : M⦄,
      m ∈ hyperkahlerLevel μR μC ξR ξC → g • m ∈ hyperkahlerLevel μR μC ξR ξC)
    (hC : ∀ (g : GC) ⦃m : M⦄, m ∈ momentLevel μC ξC → g • m ∈ momentLevel μC ξC) :
    HyperkahlerOrbitQuotient G μR μC ξR ξC hG →
      KempfNessQuotient GC μR μC ξR ξC hC :=
  fun q ↦ Quotient.liftOn' q
    (fun m ↦
      (Quotient.mk'' ⟨m.1, mem_kempfNessSubMulAction_of_hyperkahler μR μC ξR ξC hG hC m⟩ :
        KempfNessQuotient GC μR μC ξR ξC hC))
    (by
      rintro m₁ m₂ ⟨g, hg⟩
      have hm₁ : g • m₂.1 = m₁.1 := congrArg Subtype.val hg
      apply Quotient.sound'
      refine ⟨ι g, Subtype.ext ?_⟩
      change ι g • m₂.1 = m₁.1
      rw [hcompat, hm₁])

@[simp]
theorem duyQuotientMap_mk (ι : G →* GC) (hcompat : ∀ (g : G) (m : M), ι g • m = g • m)
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hG : ∀ (g : G) ⦃m : M⦄,
      m ∈ hyperkahlerLevel μR μC ξR ξC → g • m ∈ hyperkahlerLevel μR μC ξR ξC)
    (hC : ∀ (g : GC) ⦃m : M⦄, m ∈ momentLevel μC ξC → g • m ∈ momentLevel μC ξC)
    (m : hyperkahlerLevelSubMulAction G μR μC ξR ξC hG) :
    duyQuotientMap ι hcompat μR μC ξR ξC hG hC (Quotient.mk'' m) =
      Quotient.mk'' ⟨m.1, mem_kempfNessSubMulAction_of_hyperkahler μR μC ξR ξC hG hC m⟩ := by
  rfl

/-- **Unconditional surjectivity of the DUY comparison map.** Every `GC`-orbit of a `ξR`-polystable
point in `μC⁻¹(ξC)` contains a representative in `μR⁻¹(ξR) ∩ μC⁻¹(ξC)`. -/
theorem surjective_duyQuotientMap (ι : G →* GC) (hcompat : ∀ (g : G) (m : M), ι g • m = g • m)
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hG : ∀ (g : G) ⦃m : M⦄,
      m ∈ hyperkahlerLevel μR μC ξR ξC → g • m ∈ hyperkahlerLevel μR μC ξR ξC)
    (hC : ∀ (g : GC) ⦃m : M⦄, m ∈ momentLevel μC ξC → g • m ∈ momentLevel μC ξC) :
    Function.Surjective (duyQuotientMap ι hcompat μR μC ξR ξC hG hC) := by
  intro q
  refine Quotient.inductionOn' q fun x ↦ ?_
  obtain ⟨hmC, hps⟩ := mem_kempfNessSubMulAction.mp x.2
  obtain ⟨g, hgR⟩ := mem_kempfNessPolystable.mp hps
  have hgx : g • x.1 ∈ hyperkahlerLevel μR μC ξR ξC :=
    mem_hyperkahlerLevel.mpr ⟨hgR, mem_momentLevel.mp (hC g hmC)⟩
  refine ⟨Quotient.mk'' ⟨g • x.1, mem_hyperkahlerLevelSubMulAction.mpr hgx⟩, ?_⟩
  rw [duyQuotientMap_mk]
  apply Quotient.sound'
  exact ⟨g, rfl⟩

/-- **Exact bijectivity criterion for the DUY comparison map.** `duyQuotientMap` is bijective if
and only if any two points of `hyperkahlerLevel μR μC ξR ξC` lying in the same `GC`-orbit already
lie in the same `G`-orbit. -/
theorem bijective_duyQuotientMap_iff (ι : G →* GC) (hcompat : ∀ (g : G) (m : M), ι g • m = g • m)
    (μR : M → ZR) (μC : M → ZC) (ξR : ZR) (ξC : ZC)
    (hG : ∀ (g : G) ⦃m : M⦄,
      m ∈ hyperkahlerLevel μR μC ξR ξC → g • m ∈ hyperkahlerLevel μR μC ξR ξC)
    (hC : ∀ (g : GC) ⦃m : M⦄, m ∈ momentLevel μC ξC → g • m ∈ momentLevel μC ξC) :
    Function.Bijective (duyQuotientMap ι hcompat μR μC ξR ξC hG hC) ↔
      ∀ ⦃m₁ m₂ : M⦄,
        m₁ ∈ hyperkahlerLevel μR μC ξR ξC →
        m₂ ∈ hyperkahlerLevel μR μC ξR ξC →
        (∃ g : GC, g • m₂ = m₁) →
        ∃ u : G, u • m₂ = m₁ := by
  refine ⟨fun hbij m₁ m₂ hm₁ hm₂ ⟨g, hg⟩ ↦ ?_, fun hunique ↦
    ⟨?_, surjective_duyQuotientMap ι hcompat μR μC ξR ξC hG hC⟩⟩
  · have heq :
        duyQuotientMap ι hcompat μR μC ξR ξC hG hC
            (Quotient.mk'' ⟨m₁, mem_hyperkahlerLevelSubMulAction.mpr hm₁⟩) =
          duyQuotientMap ι hcompat μR μC ξR ξC hG hC
            (Quotient.mk'' ⟨m₂, mem_hyperkahlerLevelSubMulAction.mpr hm₂⟩) := by
      rw [duyQuotientMap_mk, duyQuotientMap_mk]
      apply Quotient.sound'
      exact ⟨g, Subtype.ext hg⟩
    have hmk := hbij.1 heq
    obtain ⟨u, hu⟩ := Quotient.exact' hmk
    exact ⟨u, congrArg Subtype.val hu⟩
  · intro x₁ x₂ hx
    refine Quotient.inductionOn₂' x₁ x₂ (fun m₁ m₂ hm ↦ ?_) hx
    rw [duyQuotientMap_mk, duyQuotientMap_mk] at hm
    obtain ⟨g, hg⟩ := Quotient.exact' hm
    obtain ⟨u, hu⟩ := hunique
      (mem_hyperkahlerLevelSubMulAction.mp m₁.2)
      (mem_hyperkahlerLevelSubMulAction.mp m₂.2)
      ⟨g, congrArg Subtype.val hg⟩
    apply Quotient.sound'
    exact ⟨u, Subtype.ext hu⟩

end KempfNess

/-! ### 4. Kleinian `A₁` hyperkähler quotient model (`Circle ↪ ℂˣ` on `ℂ × ℂ`) -/

section KleinianA1Model

/-- Complexified `ℂˣ` gauge group wrapper acting hyperbolically on `ℂ × ℂ` via
`w • (z₁, z₂) = (w z₁, w⁻¹ z₂)` without colliding with the diagonal `Units` action. -/
@[ext]
structure KleinianGaugeC where
  /-- Underlying nonzero complex scalar. -/
  val : ℂˣ

instance : Group KleinianGaugeC where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc _ _ _ := KleinianGaugeC.ext (mul_assoc _ _ _)
  one_mul _ := KleinianGaugeC.ext (one_mul _)
  mul_one _ := KleinianGaugeC.ext (mul_one _)
  inv_mul_cancel _ := KleinianGaugeC.ext (inv_mul_cancel _)

/-- Compact `U(1)` (`Circle`) gauge group wrapper acting hyperbolically on `ℂ × ℂ`. -/
@[ext]
structure KleinianGaugeU1 where
  /-- Underlying unit-norm complex scalar. -/
  val : Circle

noncomputable instance : Group KleinianGaugeU1 where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc _ _ _ := KleinianGaugeU1.ext (mul_assoc _ _ _)
  one_mul _ := KleinianGaugeU1.ext (one_mul _)
  mul_one _ := KleinianGaugeU1.ext (mul_one _)
  inv_mul_cancel _ := KleinianGaugeU1.ext (inv_mul_cancel _)

/-- Canonical subgroup inclusion `U(1) →* ℂˣ` for the Kleinian `A₁` hyperkähler model. -/
noncomputable def kleinianGaugeInclusion : KleinianGaugeU1 →* KleinianGaugeC where
  toFun u := ⟨Circle.toUnits u.val⟩
  map_one' := KleinianGaugeC.ext (map_one Circle.toUnits)
  map_mul' u₁ u₂ := KleinianGaugeC.ext (map_mul Circle.toUnits u₁.val u₂.val)

instance : MulAction KleinianGaugeC (ℂ × ℂ) where
  smul w p := ((w.val : ℂ) * p.1, ((w.val⁻¹ : ℂˣ) : ℂ) * p.2)
  one_smul p := Prod.ext (one_mul p.1) (by
    change (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) * p.2 = p.2
    simp)
  mul_smul w₁ w₂ p := Prod.ext
    (by
      change ((w₁.val * w₂.val : ℂˣ) : ℂ) * p.1 = (w₁.val : ℂ) * ((w₂.val : ℂ) * p.1)
      simp [mul_assoc])
    (by
      change (((w₁.val * w₂.val)⁻¹ : ℂˣ) : ℂ) * p.2 =
        ((w₁.val⁻¹ : ℂˣ) : ℂ) * (((w₂.val⁻¹ : ℂˣ) : ℂ) * p.2)
      rw [mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
      ring)

noncomputable instance : MulAction KleinianGaugeU1 (ℂ × ℂ) :=
  MulAction.compHom (ℂ × ℂ) kleinianGaugeInclusion

@[simp]
theorem kleinianGaugeC_smul_fst (w : KleinianGaugeC) (p : ℂ × ℂ) :
    (w • p).1 = (w.val : ℂ) * p.1 := by
  rfl

@[simp]
theorem kleinianGaugeC_smul_snd (w : KleinianGaugeC) (p : ℂ × ℂ) :
    (w • p).2 = ((w.val⁻¹ : ℂˣ) : ℂ) * p.2 := by
  rfl

/-- Real moment map `μ_ℝ(z₁, z₂) = ‖z₁‖² - ‖z₂‖²` of the Kleinian `A₁` action on `ℂ × ℂ`. -/
noncomputable def kleinianA1RealMoment (p : ℂ × ℂ) : ℝ :=
  ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2

/-- Complex moment map `μ_ℂ(z₁, z₂) = z₁ z₂` of the Kleinian `A₁` action on `ℂ × ℂ`. -/
def kleinianA1ComplexMoment (p : ℂ × ℂ) : ℂ :=
  p.1 * p.2

@[simp]
theorem kleinianA1RealMoment_apply (z₁ z₂ : ℂ) :
    kleinianA1RealMoment (z₁, z₂) = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 := by
  rfl

@[simp]
theorem kleinianA1ComplexMoment_apply (z₁ z₂ : ℂ) :
    kleinianA1ComplexMoment (z₁, z₂) = z₁ * z₂ := by
  rfl

private lemma kleinianA1ComplexMoment_smul (w : KleinianGaugeC) (p : ℂ × ℂ) :
    kleinianA1ComplexMoment (w • p) = kleinianA1ComplexMoment p := by
  change ((w.val : ℂ) * p.1) * (((w.val⁻¹ : ℂˣ) : ℂ) * p.2) = p.1 * p.2
  calc
    ((w.val : ℂ) * p.1) * (((w.val⁻¹ : ℂˣ) : ℂ) * p.2)
        = ((w.val : ℂ) * ((w.val⁻¹ : ℂˣ) : ℂ)) * (p.1 * p.2) := by ring
    _ = 1 * (p.1 * p.2) := by rw [Units.mul_inv]
    _ = p.1 * p.2 := one_mul _

private lemma kleinianA1RealMoment_u1_smul (u : KleinianGaugeU1) (p : ℂ × ℂ) :
    kleinianA1RealMoment (u • p) = kleinianA1RealMoment p := by
  change ‖(u.val : ℂ) * p.1‖ ^ 2 - ‖(((Circle.toUnits u.val)⁻¹ : ℂˣ) : ℂ) * p.2‖ ^ 2 =
    ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2
  have hu : ‖(u.val : ℂ)‖ = 1 := Circle.norm_coe u.val
  have hu_inv : ‖(((Circle.toUnits u.val)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv]
    change ‖(u.val : ℂ)‖⁻¹ = 1
    rw [hu, inv_one]
  rw [norm_mul, norm_mul, hu, hu_inv, one_mul, one_mul]

/-- **Kleinian `A₁` Kempf–Ness / DUY theorem.** For every `(ξR, ξC) ∈ ℝ × ℂ`, the canonical
comparison map from the `U(1)` hyperkähler quotient of `ℂ × ℂ` to the `ℂˣ` Kempf–Ness polystable
quotient is a bijection. -/
theorem bijective_duyQuotientMap_kleinianA1 (ξR : ℝ) (ξC : ℂ) :
    Function.Bijective
      (duyQuotientMap kleinianGaugeInclusion (fun _ _ ↦ rfl)
        kleinianA1RealMoment kleinianA1ComplexMoment ξR ξC
        (fun u m hm ↦ by
          rw [mem_hyperkahlerLevel] at hm ⊢
          refine ⟨?_, ?_⟩
          · rw [kleinianA1RealMoment_u1_smul, hm.1]
          · change kleinianA1ComplexMoment (kleinianGaugeInclusion u • m) = ξC
            rw [kleinianA1ComplexMoment_smul, hm.2])
        (fun w m hm ↦ by
          rw [mem_momentLevel] at hm ⊢
          rw [kleinianA1ComplexMoment_smul, hm])) := by
  rw [bijective_duyQuotientMap_iff]
  rintro ⟨z₁', z₂'⟩ ⟨z₁, z₂⟩ hm₁ hm₂ ⟨w, hw⟩
  have h1 : ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = ξR := hm₂.1
  have h2 : ‖(w.val : ℂ) * z₁‖ ^ 2 - ‖(((w.val⁻¹ : ℂˣ) : ℂ)) * z₂‖ ^ 2 = ξR := by
    have h := hm₁.1
    rw [← hw] at h
    exact h
  have hw_pos : 0 < ‖(w.val : ℂ)‖ := norm_pos_iff.mpr w.val.ne_zero
  have hwinv : ‖(((w.val⁻¹ : ℂˣ) : ℂ))‖ = ‖(w.val : ℂ)‖⁻¹ := by
    rw [Units.val_inv_eq_inv_val, norm_inv]
  rw [norm_mul, norm_mul, hwinv, mul_pow, mul_pow, inv_pow] at h2
  by_cases hnorm1 : ‖(w.val : ℂ)‖ = 1
  · refine ⟨⟨⟨(w.val : ℂ), mem_sphere_zero_iff_norm.mpr hnorm1⟩⟩, ?_⟩
    rw [← hw]
    ext
    · rfl
    · change (((Circle.toUnits ⟨(w.val : ℂ), mem_sphere_zero_iff_norm.mpr hnorm1⟩)⁻¹ : ℂˣ) : ℂ) *
          z₂ = ((w.val⁻¹ : ℂˣ) : ℂ) * z₂
      rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
      rfl
  · have hsq_ne : ‖(w.val : ℂ)‖ ^ 2 ≠ 1 := by
      intro hsq
      have habs : |‖(w.val : ℂ)‖| = 1 := sq_eq_one_iff.mp hsq |>.elim
        (fun h ↦ by simp [h]) (fun h ↦ by linarith)
      rw [abs_of_pos hw_pos] at habs
      exact hnorm1 habs
    have hdiff : (‖(w.val : ℂ)‖ ^ 2 - 1) * (‖z₁‖ ^ 2 + (‖(w.val : ℂ)‖ ^ 2)⁻¹ * ‖z₂‖ ^ 2) = 0 := by
      have hpos_sq : ‖(w.val : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
      have hcalc :
          (‖(w.val : ℂ)‖ ^ 2 * ‖z₁‖ ^ 2 - (‖(w.val : ℂ)‖ ^ 2)⁻¹ * ‖z₂‖ ^ 2) -
              (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) =
            (‖(w.val : ℂ)‖ ^ 2 - 1) * (‖z₁‖ ^ 2 + (‖(w.val : ℂ)‖ ^ 2)⁻¹ * ‖z₂‖ ^ 2) := by
        field_simp [hpos_sq]
        ring
      linarith [h1, h2, hcalc]
    have hsum_zero : ‖z₁‖ ^ 2 + (‖(w.val : ℂ)‖ ^ 2)⁻¹ * ‖z₂‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hsq_ne)
    have hz₁_sq : ‖z₁‖ ^ 2 = 0 := by
      have hnonneg : 0 ≤ (‖(w.val : ℂ)‖ ^ 2)⁻¹ * ‖z₂‖ ^ 2 := by positivity
      linarith [sq_nonneg ‖z₁‖]
    have hz₂_sq : ‖z₂‖ ^ 2 = 0 := by
      rw [hz₁_sq, zero_add] at hsum_zero
      have hinv_ne : (‖(w.val : ℂ)‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hw_pos.ne')
      exact (mul_eq_zero.mp hsum_zero).resolve_left hinv_ne
    have hz₁ : z₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz₁_sq)
    have hz₂ : z₂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz₂_sq)
    subst hz₁ hz₂
    refine ⟨1, ?_⟩
    rw [← hw, one_smul]
    ext <;> simp

/-- **Kleinian `A₁` stability locus separation.**
1. At `ξR = 0`, `(0, 0)` is strictly polystable (`Polystable` and not `Stable`), whereas `(1, 0)`
   is strictly semistable (`Semistable` and not `Polystable`).
2. At `ξR = 1`, `(1, 0)` is `Stable`, whereas `(0, 1)` lies in `Unstable`. -/
theorem kleinianA1_stability_witnesses :
    ((0 : ℂ), (0 : ℂ)) ∈ kempfNessPolystable KleinianGaugeC kleinianA1RealMoment 0 ∧
      ((0 : ℂ), (0 : ℂ)) ∉ kempfNessStable KleinianGaugeC kleinianA1RealMoment 0 ∧
      ((1 : ℂ), (0 : ℂ)) ∈ kempfNessSemistable KleinianGaugeC kleinianA1RealMoment 0 ∧
      ((1 : ℂ), (0 : ℂ)) ∉ kempfNessPolystable KleinianGaugeC kleinianA1RealMoment 0 ∧
      ((1 : ℂ), (0 : ℂ)) ∈ kempfNessStable KleinianGaugeC kleinianA1RealMoment 1 ∧
      ((0 : ℂ), (1 : ℂ)) ∈ kempfNessUnstable KleinianGaugeC kleinianA1RealMoment 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, by simp⟩
  · intro hst
    let emb : ℕ → KleinianGaugeC := fun n ↦
      ⟨Units.mk0 ((n : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero n)⟩
    have hinj : Function.Injective emb := by
      intro m n hmn
      have hval : ((m : ℂ) + 1) = ((n : ℂ) + 1) :=
        congrArg (fun g : KleinianGaugeC ↦ (g.val : ℂ)) hmn
      exact Nat.cast_inj.mp (add_right_cancel hval)
    have hmem : ∀ n : ℕ, emb n ∈ (MulAction.stabilizer KleinianGaugeC ((0 : ℂ), (0 : ℂ)) :
        Set KleinianGaugeC) := by
      intro n
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
      ext <;> simp
    have hnat_sub : (Set.univ : Set ℕ) ⊆
        emb ⁻¹' (MulAction.stabilizer KleinianGaugeC ((0 : ℂ), (0 : ℂ)) : Set KleinianGaugeC) :=
      fun n _ ↦ hmem n
    have hnat_fin : (Set.univ : Set ℕ).Finite :=
      (hst.2.preimage hinj.injOn).subset hnat_sub
    exact Set.infinite_univ hnat_fin
  · refine ⟨(0, 0), ?_, ⟨1, by simp⟩⟩
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (((((n : ℝ) + 1 : ℝ) : ℂ))⁻¹, 0), fun n ↦ ?_, ?_⟩
    · have hne : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
      refine ⟨⟨Units.mk0 (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹ (inv_ne_zero hne)⟩, ?_⟩
      ext <;> simp
    · have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1 : ℝ) : ℂ))⁻¹) atTop (𝓝 (0 : ℂ)) := by
        have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
        simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using hc
      exact hcomp.prodMk_nhds tendsto_const_nhds
  · rintro ⟨w, hw⟩
    change ‖(w.val : ℂ) * 1‖ ^ 2 - ‖(((w.val⁻¹ : ℂˣ) : ℂ)) * 0‖ ^ 2 = 0 at hw
    simp only [mul_one, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, sq_eq_zero_iff, norm_eq_zero] at hw
    exact w.val.ne_zero hw
  · refine ⟨⟨1, by simp⟩, ?_⟩
    have hsub : (MulAction.stabilizer KleinianGaugeC ((1 : ℂ), (0 : ℂ)) : Set KleinianGaugeC) ⊆
        {1} := by
      intro w hw
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hw
      have hw1 : (w.val : ℂ) * 1 = 1 := congrArg Prod.fst hw
      rw [mul_one] at hw1
      exact Set.mem_singleton_iff.mpr (KleinianGaugeC.ext (Units.ext hw1))
    exact (Set.finite_singleton 1).subset hsub
  · rw [mem_kempfNessUnstable, mem_kempfNessSemistable, Set.not_nonempty_iff_eq_empty]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp_cl ⟨w, hw⟩
    have hp1 : p.1 = 0 := by
      have hclosed : IsClosed {q : ℂ × ℂ | q.1 = 0} :=
        isClosed_eq continuous_fst continuous_const
      have horb_sub : MulAction.orbit KleinianGaugeC ((0 : ℂ), (1 : ℂ)) ⊆
          {q : ℂ × ℂ | q.1 = 0} := by
        rintro _ ⟨v, rfl⟩
        simp
      exact closure_minimal horb_sub hclosed hp_cl
    change ‖(w.val : ℂ) * p.1‖ ^ 2 - ‖(((w.val⁻¹ : ℂˣ) : ℂ)) * p.2‖ ^ 2 = 1 at hw
    rw [hp1, mul_zero, norm_zero, sq, mul_zero, zero_sub] at hw
    linarith [sq_nonneg ‖(((w.val⁻¹ : ℂˣ) : ℂ)) * p.2‖]

end KleinianA1Model

end Symplectic
