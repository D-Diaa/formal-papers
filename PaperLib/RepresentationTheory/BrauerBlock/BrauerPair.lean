module

public import PaperLib.GroupTheory.PGroup.NormalAbelian
public import PaperLib.RepresentationTheory.BrauerBlock.BrauerThirdMain

import Mathlib.GroupTheory.Nilpotent

/-!
# Brauer Subpairs, Alperin--Broué Inclusion, and Maximal Defect Pairs

Theory of modular $b$-Brauer pairs `(Q, e_Q)` in characteristic $p$, Alperin--Broué normal and
general subpair inclusion (`MonoidAlgebra.IsNormalSubpair`, `MonoidAlgebra.IsSubpairLe`) with
existence and uniqueness below any given `$b$-Brauer pair`, Brauer nonvanishing on defect groups,
existence of maximal `$b$-Brauer pairs` on defect groups, and defect subconjugacy.

## Main declarations

* `MonoidAlgebra.IsBrauerPair`, `MonoidAlgebra.IsBrauerPair.conj_smul`:
  $b$-Brauer pairs `(Q, e)` and conjugation equivariance.
* `MonoidAlgebra.IsNormalSubpair`, `MonoidAlgebra.existsUnique_isNormalSubpair`:
  normal subpair inclusion `(Q, e_Q) \trianglelefteq (R, e_R)` with existence and uniqueness.
* `MonoidAlgebra.IsSubpairLe`, `MonoidAlgebra.IsSubpairLe.isNormalSubpair_of_normal`,
  `MonoidAlgebra.existsUnique_isSubpairLe`:
  Alperin--Broué subpair inclusion `(Q, e_Q) ≤ (R, e_R)` with existence and uniqueness.
* `Ring.IsBlockIdempotent.brauerRestrict_ne_zero_of_isDefectGroup`,
  `Ring.IsBlockIdempotent.exists_isBrauerPair_of_isDefectGroup`,
  `MonoidAlgebra.IsBrauerPair.isSubconjugate_of_isDefectGroup`:
  nonvanishing of `brauerRestrict F D b` on defect groups, existence of `$b$-Brauer pairs` on defect
  groups, and subconjugacy of all `$b$-Brauer pair` subgroups to every defect group.
* `MonoidAlgebra.isBrauerPair_perm_fin_three_witness`: `[Nontrivial]` positive and negative witness.
-/

@[expose] public section

open scoped MonoidAlgebra MonoidAlgebra.Conj Pointwise

namespace MonoidAlgebra

/-! ### 1. Brauer Pairs and Normal Subpair Inclusion -/

section BrauerPair

/-- A `$b$-Brauer pair` `(Q, e)` for a block idempotent `b : F[G]` consists of a `p`-subgroup
`Q ≤ G` and a block idempotent `e : F[C_G(Q)]` with `brauerRestrict F Q b * e = e`. -/
def IsBrauerPair (p : ℕ) {F G : Type*} [Field F] [Group G] [Finite G]
    (b : F[G]) (Q : Subgroup G) (e : F[Subgroup.centralizer (Q : Set G)]) : Prop :=
  IsPGroup p Q ∧ Ring.IsBlockIdempotent b ∧ Ring.IsBlockIdempotent e ∧ brauerRestrict F Q b * e = e

variable {p : ℕ} {F G : Type*} [Field F] [Group G] [Finite G]

theorem isBrauerPair_def (b : F[G]) (Q : Subgroup G)
    (e : F[Subgroup.centralizer (Q : Set G)]) :
    IsBrauerPair p b Q e = (IsPGroup p Q ∧ Ring.IsBlockIdempotent b ∧ Ring.IsBlockIdempotent e ∧
      brauerRestrict F Q b * e = e) :=
  rfl

@[simp, grind =]
theorem isBrauerPair_iff {b : F[G]} {Q : Subgroup G}
    {e : F[Subgroup.centralizer (Q : Set G)]} :
    IsBrauerPair p b Q e ↔
      IsPGroup p Q ∧ Ring.IsBlockIdempotent b ∧ Ring.IsBlockIdempotent e ∧
        brauerRestrict F Q b * e = e :=
  Iff.rfl

/-- First component `Q` of a `b`-Brauer pair `(Q, e)` is a `p`-subgroup of `G`. -/
theorem IsBrauerPair.isPGroup {b : F[G]} {Q : Subgroup G}
    {e : F[Subgroup.centralizer (Q : Set G)]} (h : IsBrauerPair p b Q e) : IsPGroup p Q :=
  h.1

/-- Global algebra element `b` of a `b`-Brauer pair `(Q, e)` is a block idempotent of `F[G]`. -/
theorem IsBrauerPair.isBlockIdempotent_block {b : F[G]} {Q : Subgroup G}
    {e : F[Subgroup.centralizer (Q : Set G)]} (h : IsBrauerPair p b Q e) :
    Ring.IsBlockIdempotent b :=
  h.2.1

/-- Local component `e` of a `b`-Brauer pair `(Q, e)` is a block idempotent of `F[C_G(Q)]`. -/
theorem IsBrauerPair.isBlockIdempotent_local {b : F[G]} {Q : Subgroup G}
    {e : F[Subgroup.centralizer (Q : Set G)]} (h : IsBrauerPair p b Q e) :
    Ring.IsBlockIdempotent e :=
  h.2.2.1

/-- Brauer restriction of `b` along `Q` acts as an identity on `e`: `Br_Q(b) * e = e`. -/
theorem IsBrauerPair.brauerRestrict_mul_eq {b : F[G]} {Q : Subgroup G}
    {e : F[Subgroup.centralizer (Q : Set G)]} (h : IsBrauerPair p b Q e) :
    brauerRestrict F Q b * e = e :=
  h.2.2.2

/-- Local block idempotent `e` of a `b`-Brauer pair `(Q, e)` is nonzero. -/
theorem IsBrauerPair.ne_zero {b : F[G]} {Q : Subgroup G}
    {e : F[Subgroup.centralizer (Q : Set G)]} (h : IsBrauerPair p b Q e) : e ≠ 0 :=
  h.isBlockIdempotent_local.ne_zero

/-- Brauer restriction `Br_Q(b)` is nonzero whenever `(Q, e)` is a `b`-Brauer pair. -/
theorem IsBrauerPair.brauerRestrict_ne_zero {b : F[G]} {Q : Subgroup G}
    {e : F[Subgroup.centralizer (Q : Set G)]} (h : IsBrauerPair p b Q e) :
    brauerRestrict F Q b ≠ 0 := fun h0 ↦
  h.ne_zero (by simpa [h0] using h.brauerRestrict_mul_eq.symm)

private lemma domCongr_mulEquiv_apply_block {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) {x : F[H₁]} (hx : Ring.IsBlockIdempotent x) :
    Ring.IsBlockIdempotent (domCongr F F e x) := by
  let σ : F[H₁] ≃+* F[H₂] := (domCongr F F e).toRingEquiv
  exact σ.isBlockIdempotent_iff.mpr hx

omit [Finite G] in
private lemma centralizerConjEquiv_isPGroup_map {Q : Subgroup G} (hQ : IsPGroup p Q) (g : G) :
    IsPGroup p (MulAut.conj g • Q : Subgroup G) :=
  hQ.map (MulAut.conj g : G →* G)

/-- Conjugation by `g : G` transports a `$b$-Brauer pair` `(Q, e)` to `(g Q g⁻¹, g • e)`. -/
theorem IsBrauerPair.conj_smul {b : F[G]} {Q : Subgroup G}
    {e : F[Subgroup.centralizer (Q : Set G)]} (h : IsBrauerPair p b Q e) (g : G) :
    IsBrauerPair p b (MulAut.conj g • Q)
      (domCongr F F (Subgroup.centralizerConjEquiv g Q) e) := by
  refine ⟨centralizerConjEquiv_isPGroup_map h.isPGroup g, h.isBlockIdempotent_block,
    domCongr_mulEquiv_apply_block _ h.isBlockIdempotent_local, ?_⟩
  rw [brauerRestrict_conj_of_mem_center g Q h.isBlockIdempotent_block.mem_center_subalgebra,
    ← map_mul, h.brauerRestrict_mul_eq]

theorem isBrauerPair_conj_smul_iff {b : F[G]} {Q : Subgroup G}
    {e : F[Subgroup.centralizer (Q : Set G)]} (g : G) :
    IsBrauerPair p b (MulAut.conj g • Q)
        (domCongr F F (Subgroup.centralizerConjEquiv g Q) e) ↔
      IsBrauerPair p b Q e := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj_smul g⟩
  have h' := h.conj_smul g⁻¹
  have hQ : MulAut.conj g⁻¹ • (MulAut.conj g • Q) = Q := by simp [← mul_smul]
  have hCQ : Subgroup.centralizer ((MulAut.conj g⁻¹ • (MulAut.conj g • Q) : Subgroup G) : Set G) =
      Subgroup.centralizer (Q : Set G) :=
    congrArg (fun K : Subgroup G ↦ Subgroup.centralizer (K : Set G)) hQ
  refine ⟨?_, h'.isBlockIdempotent_block, ?_, ?_⟩
  · have := h'.isPGroup
    rwa [hQ] at this
  · have hloc := domCongr_mulEquiv_apply_block (MulEquiv.subgroupCongr hCQ)
      h'.isBlockIdempotent_local
    convert hloc using 1
    ext c
    rw [coeff_domCongr, coeff_domCongr, coeff_domCongr]
    have hc : ((Subgroup.centralizerConjEquiv g Q).symm
        ((Subgroup.centralizerConjEquiv g⁻¹ (MulAut.conj g • Q)).symm
          ((MulEquiv.subgroupCongr hCQ).symm c))) = c := by
      ext1
      simp only [Subgroup.coe_centralizerConjEquiv_symm_apply, MulEquiv.subgroupCongr_symm_apply,
        inv_inv]
      group
    rw [hc]
  · have hmul := congrArg (domCongr F F (MulEquiv.subgroupCongr hCQ)) h'.brauerRestrict_mul_eq
    rw [map_mul] at hmul
    have hL : domCongr F F (MulEquiv.subgroupCongr hCQ)
        (brauerRestrict F (MulAut.conj g⁻¹ • (MulAut.conj g • Q)) b) =
        brauerRestrict F Q b := by
      ext c; rw [coeff_domCongr, brauerRestrict_coeff, brauerRestrict_coeff]; rfl
    have hR : domCongr F F (MulEquiv.subgroupCongr hCQ)
        (domCongr F F (Subgroup.centralizerConjEquiv g⁻¹ (MulAut.conj g • Q))
          (domCongr F F (Subgroup.centralizerConjEquiv g Q) e)) = e := by
      ext c; rw [coeff_domCongr, coeff_domCongr, coeff_domCongr]
      have hc : ((Subgroup.centralizerConjEquiv g Q).symm
          ((Subgroup.centralizerConjEquiv g⁻¹ (MulAut.conj g • Q)).symm
            ((MulEquiv.subgroupCongr hCQ).symm c))) = c := by
        ext1
        simp only [Subgroup.coe_centralizerConjEquiv_symm_apply, MulEquiv.subgroupCongr_symm_apply,
          inv_inv]
        group
      rw [hc]
    rwa [hL, hR] at hmul

end BrauerPair

/-- Normal inclusion of `$b$-Brauer pairs`: `(Q, eQ) ⊴ (R, eR)` means `Q ≤ R ≤ N_G(Q)`,
`eQ` is `R`-conjugation invariant, and `Br_R^Q(eQ) * eR = eR`. -/
def IsNormalSubpair (p : ℕ) {F G : Type*} [Field F] [Group G] [Finite G] (b : F[G])
    (Q : Subgroup G) (eQ : F[Subgroup.centralizer (Q : Set G)])
    (R : Subgroup G) (eR : F[Subgroup.centralizer (R : Set G)]) : Prop :=
  IsBrauerPair p b Q eQ ∧ IsBrauerPair p b R eR ∧
    ∃ (hQR : Q ≤ R) (hRN : R ≤ Subgroup.normalizer (Q : Set G)),
      (∀ r : R,
        domCongr F F (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩) eQ = eQ) ∧
      domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN)
        (brauerRestrictAut F ((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)) eQ) *
          eR = eR

section BrauerPair

variable {p : ℕ} {F G : Type*} [Field F] [Group G] [Finite G]

theorem isNormalSubpair_def (b : F[G]) (Q : Subgroup G)
    (eQ : F[Subgroup.centralizer (Q : Set G)]) (R : Subgroup G)
    (eR : F[Subgroup.centralizer (R : Set G)]) :
    IsNormalSubpair p b Q eQ R eR =
      (IsBrauerPair p b Q eQ ∧ IsBrauerPair p b R eR ∧
        ∃ (hQR : Q ≤ R) (hRN : R ≤ Subgroup.normalizer (Q : Set G)),
          (∀ r : R, domCongr F F (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩) eQ = eQ) ∧
          domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN) (brauerRestrictAut F
            ((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)) eQ) * eR = eR) := rfl

theorem isNormalSubpair_iff {b : F[G]} {Q : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]} {R : Subgroup G}
    {eR : F[Subgroup.centralizer (R : Set G)]} :
    IsNormalSubpair p b Q eQ R eR ↔
      IsBrauerPair p b Q eQ ∧ IsBrauerPair p b R eR ∧
        ∃ (hQR : Q ≤ R) (hRN : R ≤ Subgroup.normalizer (Q : Set G)),
          (∀ r : R, domCongr F F (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩) eQ = eQ) ∧
          domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN) (brauerRestrictAut F
            ((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)) eQ) * eR = eR := Iff.rfl

/-- Normal subpair inclusion `(Q, eQ) ◁ (R, eR)` implies subgroup inclusion `Q ≤ R`. -/
theorem IsNormalSubpair.le {b : F[G]} {Q : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {R : Subgroup G} {eR : F[Subgroup.centralizer (R : Set G)]}
    (h : IsNormalSubpair p b Q eQ R eR) : Q ≤ R := h.2.2.1

/-- Normal subpair inclusion `(Q, eQ) ◁ (R, eR)` implies `R ≤ N_G(Q)`. -/
theorem IsNormalSubpair.le_normalizer {b : F[G]} {Q : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]} {R : Subgroup G}
    {eR : F[Subgroup.centralizer (R : Set G)]} (h : IsNormalSubpair p b Q eQ R eR) :
    R ≤ Subgroup.normalizer (Q : Set G) := h.2.2.2.1

/-- Left pair `(Q, eQ)` of a normal subpair `(Q, eQ) ◁ (R, eR)` is a `b`-Brauer pair. -/
theorem IsNormalSubpair.isBrauerPair_left {b : F[G]} {Q : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]} {R : Subgroup G}
    {eR : F[Subgroup.centralizer (R : Set G)]} (h : IsNormalSubpair p b Q eQ R eR) :
    IsBrauerPair p b Q eQ := h.1

/-- Right pair `(R, eR)` of a normal subpair `(Q, eQ) ◁ (R, eR)` is a `b`-Brauer pair. -/
theorem IsNormalSubpair.isBrauerPair_right {b : F[G]} {Q : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]} {R : Subgroup G}
    {eR : F[Subgroup.centralizer (R : Set G)]} (h : IsNormalSubpair p b Q eQ R eR) :
    IsBrauerPair p b R eR := h.2.1

/-- Reflexivity of normal subpair inclusion on any `b`-Brauer pair `(Q, eQ)`. -/
theorem IsNormalSubpair.refl {b : F[G]} {Q : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]} (h : IsBrauerPair p b Q eQ) :
    IsNormalSubpair p b Q eQ Q eQ := by
  refine ⟨h, h, le_rfl, Subgroup.le_normalizer, fun r ↦ ?_, ?_⟩
  · ext c
    rw [coeff_domCongr]
    have hinv : ((Subgroup.normalizerConjAut Q ⟨r.1, Subgroup.le_normalizer r.2⟩).symm c) = c :=
      Subtype.ext (by
        rw [Subgroup.coe_normalizerConjAut_symm_apply]
        have hc := c.2 r.1 r.2
        calc r.1⁻¹ * c.1 * r.1 = r.1⁻¹ * (c.1 * r.1) := mul_assoc _ _ _
          _ = r.1⁻¹ * (r.1 * c.1) := by rw [hc]
          _ = c.1 := by group)
    rw [hinv]
  · have heq : domCongr F F (Subgroup.centralizerFixedEquivOfLe le_rfl Subgroup.le_normalizer)
        (brauerRestrictAut F
          ((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion Subgroup.le_normalizer)) eQ) =
        eQ := by
      ext c; rw [coeff_domCongr, brauerRestrictAut_coeff]; rfl
    rw [heq, h.isBlockIdempotent_local.isIdempotentElem.eq]

/-- Conjugation by `g : G` preserves normal subpair inclusion `(Q, eQ) ◁ (R, eR)`. -/
theorem IsNormalSubpair.conj_smul {b : F[G]} {Q : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]} {R : Subgroup G}
    {eR : F[Subgroup.centralizer (R : Set G)]} (h : IsNormalSubpair p b Q eQ R eR) (g : G) :
    IsNormalSubpair p b (MulAut.conj g • Q) (domCongr F F (Subgroup.centralizerConjEquiv g Q) eQ)
      (MulAut.conj g • R) (domCongr F F (Subgroup.centralizerConjEquiv g R) eR) := by
  obtain ⟨hbpQ, hbpR, hQR, hRN, hstab, hbr⟩ := h
  have hQR' : MulAut.conj g • Q ≤ MulAut.conj g • R :=
    Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hQR
  have hRN' : MulAut.conj g • R ≤
      Subgroup.normalizer ((MulAut.conj g • Q : Subgroup G) : Set G) := by
    rintro _ ⟨r, hr, rfl⟩ z
    have hnr := Subgroup.mem_normalizer_iff.mp (hRN hr) (g⁻¹ * z * g)
    have hsmul : ∀ w : G, (MulAut.conj g)⁻¹ • w = g⁻¹ * w * g := fun _ ↦ rfl
    change z ∈ MulAut.conj g • Q ↔ (g * r * g⁻¹) * z * (g * r * g⁻¹)⁻¹ ∈ MulAut.conj g • Q
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hsmul, hsmul,
      show g⁻¹ * (g * r * g⁻¹ * z * (g * r * g⁻¹)⁻¹) * g = r * (g⁻¹ * z * g) * r⁻¹ by group]
    exact hnr
  refine ⟨hbpQ.conj_smul g, hbpR.conj_smul g, hQR', hRN', fun ⟨y, hy⟩ ↦ ?_, ?_⟩
  · have hy_inv : g⁻¹ * y * g ∈ R := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hy
    let r : R := ⟨g⁻¹ * y * g, hy_inv⟩
    ext c
    rw [coeff_domCongr, coeff_domCongr, coeff_domCongr]
    have h1 := congrArg (fun z : F[Subgroup.centralizer (Q : Set G)] ↦
      z.coeff ((Subgroup.centralizerConjEquiv g Q).symm c)) (hstab r)
    rw [coeff_domCongr] at h1
    have harg : (Subgroup.centralizerConjEquiv g Q).symm
        ((Subgroup.normalizerConjAut (MulAut.conj g • Q) ⟨y, hRN' hy⟩).symm c) =
        (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩).symm
          ((Subgroup.centralizerConjEquiv g Q).symm c) := by
      ext1
      simp only [Subgroup.coe_centralizerConjEquiv_symm_apply,
        Subgroup.coe_normalizerConjAut_symm_apply]
      change g⁻¹ * (y⁻¹ * c.1 * y) * g = (g⁻¹ * y * g)⁻¹ * (g⁻¹ * c.1 * g) * (g⁻¹ * y * g)
      group
    rw [harg]
    exact h1
  · have htr : domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR' hRN')
        (brauerRestrictAut F ((Subgroup.normalizerConjAut (MulAut.conj g • Q)).comp
          (Subgroup.inclusion hRN'))
          (domCongr F F (Subgroup.centralizerConjEquiv g Q) eQ)) =
        domCongr F F (Subgroup.centralizerConjEquiv g R)
          (domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN)
            (brauerRestrictAut F ((Subgroup.normalizerConjAut Q).comp
              (Subgroup.inclusion hRN)) eQ)) := by
      ext c
      rw [coeff_domCongr, brauerRestrictAut_coeff, coeff_domCongr, coeff_domCongr, coeff_domCongr,
        brauerRestrictAut_coeff]
      rfl
    rw [htr, ← map_mul, hbr]

omit [Finite G] in
private lemma domCongr_normalizerConjAut_coeff_inv {R Q : Subgroup G}
    (hRN : R ≤ Subgroup.normalizer (Q : Set G)) (eQ : F[Subgroup.centralizer (Q : Set G)])
    (hstab : ∀ r : R, domCongr F F (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩) eQ = eQ)
    (r : R) (x : Subgroup.centralizer (Q : Set G)) :
    eQ.coeff (((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)) r x) = eQ.coeff x := by
  have h1 := congrArg (fun z : F[Subgroup.centralizer (Q : Set G)] ↦
    z.coeff (((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)) r x)) (hstab r)
  rw [coeff_domCongr] at h1
  have heq : (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩).symm
      (((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)) r x) = x :=
    (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩).symm_apply_apply x
  rw [heq] at h1
  exact h1.symm

private lemma brauerRestrictAut_normalizerConjAut_block [Fact p.Prime] [CharP F p]
    {Q R : Subgroup G} (hR : IsPGroup p R) (hQR : Q ≤ R)
    (hRN : R ≤ Subgroup.normalizer (Q : Set G))
    {eQ : F[Subgroup.centralizer (Q : Set G)]} (heQ : Ring.IsBlockIdempotent eQ)
    (hstab : ∀ r : R, domCongr F F (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩) eQ = eQ) :
    let φ : R →* MulAut (Subgroup.centralizer (Q : Set G)) :=
      (Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)
    let br := domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN) (brauerRestrictAut F φ eQ)
    br ∈ TauCeti.centralIdempotents F[Subgroup.centralizer (R : Set G)] := by
  intro φ br
  have hinv : ∀ (r : R) (x : Subgroup.centralizer (Q : Set G)), eQ.coeff (φ r x) = eQ.coeff x :=
    domCongr_normalizerConjAut_coeff_inv hRN eQ hstab
  have hcent : br ∈ Subalgebra.center F F[Subgroup.centralizer (R : Set G)] := by
    dsimp [br]
    rw [Subalgebra.mem_center_iff]
    intro y
    have hc := Subalgebra.mem_center_iff.mp
      (brauerRestrictAut_mem_center φ heQ.mem_center_subalgebra)
      ((domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN)).symm y)
    have hmap := congrArg (domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN)) hc
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using hmap
  refine TauCeti.mem_centralIdempotents.mpr ⟨?_, Subring.mem_center_iff.mpr
    (Subalgebra.mem_center_iff.mp hcent)⟩
  change br * br = br
  dsimp [br]
  rw [← map_mul, ← brauerRestrictAut_mul_of_inv hR hinv hinv, heQ.isIdempotentElem.eq]

private lemma block_mul_eq_zero_or_eq_of_mem_centralIdempotents {A : Type*} [Ring A] {e c : A}
    (he : Ring.IsBlockIdempotent e) (hc : c ∈ TauCeti.centralIdempotents A) :
    c * e = 0 ∨ c * e = e := by
  rcases he.mul_eq_zero_or_eq hc with h0 | h1
  · left; simpa [TauCeti.mul_comm_of_mem_centralIdempotents hc e] using h0
  · right; simpa [TauCeti.mul_comm_of_mem_centralIdempotents hc e] using h1

omit [Finite G] in
private lemma normalizerConjAut_block_act_unique {Q R : Subgroup G}
    (hRN : R ≤ Subgroup.normalizer (Q : Set G)) {n : ℕ}
    {blk : Fin n → F[Subgroup.centralizer (Q : Set G)]}
    (hcomp : CompleteOrthogonalIdempotents blk) (hblock : ∀ i, Ring.IsBlockIdempotent (blk i))
    (r : R) (i : Fin n) :
    ∃! j : Fin n,
      blk j = domCongr F F ((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN) r)
        (blk i) := by
  have hb' : Ring.IsBlockIdempotent
      (domCongr F F ((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN) r) (blk i)) :=
    domCongr_mulEquiv_apply_block _ (hblock i)
  have hmem : domCongr F F ((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN) r)
      (blk i) ∈ Set.range blk := by
    rw [← hcomp.setOf_isBlockIdempotent_eq_range hblock]
    exact hb'
  obtain ⟨j, hj⟩ := hmem
  exact ⟨j, hj, fun k hk ↦ hcomp.injective_of_isBlockIdempotent hblock (hk.trans hj.symm)⟩

/-- **Existence and uniqueness of normal Brauer subpairs**: given a `$b$-Brauer pair` `(R, eR)` and
a normal subgroup `Q ⊴ R` (`Q ≤ R ≤ N_G(Q)`), there is a unique `eQ : F[C_G(Q)]` such that
`(Q, eQ) ⊴ (R, eR)`. -/
theorem existsUnique_isNormalSubpair [Fact p.Prime] [CharP F p] {b : F[G]} {Q R : Subgroup G}
    {eR : F[Subgroup.centralizer (R : Set G)]} (hbpR : IsBrauerPair p b R eR)
    (hQR : Q ≤ R) (hRN : R ≤ Subgroup.normalizer (Q : Set G)) :
    ∃! eQ : F[Subgroup.centralizer (Q : Set G)], IsNormalSubpair p b Q eQ R eR := by
  classical
  let φ : R →* MulAut (Subgroup.centralizer (Q : Set G)) :=
    (Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)
  let brRQ : F[Subgroup.centralizer (Q : Set G)] → F[Subgroup.centralizer (R : Set G)] := fun x ↦
    domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN) (brauerRestrictAut F φ x)
  have hbrRQ_add : ∀ x y, brRQ (x + y) = brRQ x + brRQ y := fun x y ↦ by
    dsimp [brRQ]; rw [brauerRestrictAut_add, map_add]
  have hbrRQ_sum : ∀ {n : ℕ} (s : Finset (Fin n)) (f : Fin n → F[Subgroup.centralizer (Q : Set G)]),
      brRQ (∑ i ∈ s, f i) = ∑ i ∈ s, brRQ (f i) := by
    intro n s f
    induction s using Finset.induction_on with
    | empty => dsimp [brRQ]; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hbrRQ_add, ih]
  have hbrRQ_one : brRQ 1 = 1 := by
    dsimp [brRQ]; rw [brauerRestrictAut_one, map_one]
  have hbrRQ_conj : ∀ (r : R) (x : F[Subgroup.centralizer (Q : Set G)]),
      brRQ (domCongr F F (φ r) x) = brRQ x := fun r x ↦ by
    ext c
    dsimp [brRQ]
    rw [coeff_domCongr, brauerRestrictAut_coeff, coeff_domCongr]
    have hfix : ((φ r).symm ((Subgroup.centralizerFixedEquivOfLe hQR hRN).symm c).1) =
        ((Subgroup.centralizerFixedEquivOfLe hQR hRN).symm c).1 := by
      have h := ((Subgroup.centralizerFixedEquivOfLe hQR hRN).symm c).2 r⁻¹
      simpa [φ, map_inv] using h
    rw [hfix, coeff_domCongr, brauerRestrictAut_coeff]
  have : Module.Finite F F[Subgroup.centralizer (Q : Set G)] :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ F)
  have : IsNoetherianRing F[Subgroup.centralizer (Q : Set G)] := IsNoetherianRing.of_finite F _
  obtain ⟨n, blk, hcomp, hblock⟩ :=
    Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent F[Subgroup.centralizer (Q : Set G)]
  let act : R → Fin n → Fin n := fun r i ↦
    (normalizerConjAut_block_act_unique hRN hcomp hblock r i).choose
  have hact : ∀ (r : R) (i : Fin n),
      blk (act r i) = domCongr F F (φ r) (blk i) := fun r i ↦
    (normalizerConjAut_block_act_unique hRN hcomp hblock r i).choose_spec.1
  let instMA : MulAction R (Fin n) :=
    { smul := act
      one_smul := fun i ↦ hcomp.injective_of_isBlockIdempotent hblock <| by
        change blk (act 1 i) = blk i
        rw [hact 1 i, map_one]; ext c; simp; rfl
      mul_smul := fun r₁ r₂ i ↦ hcomp.injective_of_isBlockIdempotent hblock <| by
        change blk (act (r₁ * r₂) i) = blk (act r₁ (act r₂ i))
        rw [hact (r₁ * r₂) i, hact r₁ (act r₂ i), hact r₂ i, map_mul]
        ext c; simp [coeff_domCongr]; rfl }
  let Sfix := Finset.univ.filter (fun i : Fin n ↦ ∀ r : R, act r i = i)
  have hbr_sum_fixed : (1 : F[Subgroup.centralizer (R : Set G)]) = ∑ i ∈ Sfix, brRQ (blk i) := by
    rw [← hbrRQ_one, ← hcomp.complete, hbrRQ_sum]
    ext c
    have hc_sum : ∀ (s : Finset (Fin n)) (g : Fin n → F[Subgroup.centralizer (R : Set G)]),
        (∑ i ∈ s, g i).coeff c = ∑ i ∈ s, (g i).coeff c := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hc_sum, hc_sum]
    refine @IsPGroup.sum_eq_sum_fixed_of_charP p _ F R (Fin n) _ _ _ _ instMA _ _
      hbpR.isPGroup (fun i ↦ (brRQ (blk i)).coeff c) fun r i ↦ ?_
    change (brRQ (blk (act r i))).coeff c = (brRQ (blk i)).coeff c
    rw [hact r i, hbrRQ_conj]
  have hstab_of_mem : ∀ i ∈ Sfix, ∀ r : R, domCongr F F (φ r) (blk i) = blk i := fun i hi r ↦ by
    have hfix := (Finset.mem_filter.mp hi).2 r
    rw [← hact r i]; exact congrArg blk hfix
  have hsum_eR : eR = ∑ i ∈ Sfix, brRQ (blk i) * eR := by
    conv_lhs => rw [← one_mul eR, hbr_sum_fixed, Finset.sum_mul]
  have hex : ∃ i ∈ Sfix, brRQ (blk i) * eR = eR := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i ∈ Sfix, brRQ (blk i) * eR = 0 := fun i hi ↦ by
      have hcent := brauerRestrictAut_normalizerConjAut_block hbpR.isPGroup hQR hRN (hblock i)
        (hstab_of_mem i hi)
      exact (block_mul_eq_zero_or_eq_of_mem_centralIdempotents hbpR.isBlockIdempotent_local
        hcent).resolve_right (hnone i hi)
    have he0 : eR = 0 := hsum_eR.trans (Finset.sum_eq_zero hzero)
    exact hbpR.ne_zero he0
  obtain ⟨i₀, hi₀S, hi₀_mul⟩ := hex
  have hpair₀ : IsBrauerPair p b Q (blk i₀) := by
    refine ⟨hbpR.isPGroup.to_le hQR, hbpR.isBlockIdempotent_block, hblock i₀, ?_⟩
    have hbQ_cent : brauerRestrict F Q b ∈ TauCeti.centralIdempotents
        F[Subgroup.centralizer (Q : Set G)] :=
      brauerRestrict_mem_centralIdempotents (hbpR.isPGroup.to_le hQR)
        hbpR.isBlockIdempotent_block.mem_centralIdempotents
    rcases block_mul_eq_zero_or_eq_of_mem_centralIdempotents (hblock i₀) hbQ_cent with h0 | h1
    · exfalso
      have hbQ_inv : ∀ (r : R) (x : Subgroup.centralizer (Q : Set G)),
          (brauerRestrict F Q b).coeff (φ r x) = (brauerRestrict F Q b).coeff x := fun r x ↦ by
        rw [brauerRestrict_coeff, brauerRestrict_coeff]
        exact coeff_conj_eq_of_mem_center hbpR.isBlockIdempotent_block.mem_center_subalgebra r.1 x.1
      have hblk_inv : ∀ (r : R) (x : Subgroup.centralizer (Q : Set G)),
          (blk i₀).coeff (φ r x) = (blk i₀).coeff x :=
        domCongr_normalizerConjAut_coeff_inv hRN (blk i₀) (hstab_of_mem i₀ hi₀S)
      have hmul_br : brRQ (brauerRestrict F Q b * blk i₀) =
          brauerRestrict F R b * brRQ (blk i₀) := by
        dsimp [brRQ]
        rw [brauerRestrictAut_mul_of_inv hbpR.isPGroup hbQ_inv hblk_inv, map_mul,
          brauerRestrict_trans hQR hRN b]
      rw [h0] at hmul_br
      have h0' : brRQ 0 = 0 := by dsimp [brRQ]; simp
      rw [h0'] at hmul_br
      have hcontra := congrArg (· * eR) hmul_br
      rw [zero_mul, mul_assoc, hi₀_mul, hbpR.brauerRestrict_mul_eq] at hcontra
      exact hbpR.ne_zero hcontra.symm
    · exact h1
  refine ⟨blk i₀, ⟨hpair₀, hbpR, hQR, hRN, hstab_of_mem i₀ hi₀S, hi₀_mul⟩, ?_⟩
  intro e' ⟨hbp', _, _, _, hstab', hbr'⟩
  have he'mem : e' ∈ Set.range blk := by
    rw [← hcomp.setOf_isBlockIdempotent_eq_range hblock]
    exact hbp'.isBlockIdempotent_local
  obtain ⟨j, rfl⟩ := he'mem
  by_contra hne
  have hj_ne : j ≠ i₀ := fun h ↦ hne (congrArg blk h)
  have hblk_inv' : ∀ (r : R) (x : Subgroup.centralizer (Q : Set G)),
      (blk j).coeff (φ r x) = (blk j).coeff x :=
    domCongr_normalizerConjAut_coeff_inv hRN (blk j) hstab'
  have hblk_inv₀ : ∀ (r : R) (x : Subgroup.centralizer (Q : Set G)),
      (blk i₀).coeff (φ r x) = (blk i₀).coeff x :=
    domCongr_normalizerConjAut_coeff_inv hRN (blk i₀) (hstab_of_mem i₀ hi₀S)
  have hortho : brRQ (blk j) * brRQ (blk i₀) = 0 := by
    have hmul : brRQ (blk j * blk i₀) = brRQ (blk j) * brRQ (blk i₀) := by
      dsimp [brRQ]
      rw [brauerRestrictAut_mul_of_inv hbpR.isPGroup hblk_inv' hblk_inv₀, map_mul]
    rw [hcomp.ortho hj_ne] at hmul
    have h0' : brRQ 0 = 0 := by dsimp [brRQ]; simp
    exact hmul.symm.trans h0'
  have heR0 : eR = 0 := by
    calc eR = (brRQ (blk j) * eR) * (brRQ (blk i₀) * eR) := by
          rw [hbr', hi₀_mul, hbpR.isBlockIdempotent_local.isIdempotentElem.eq]
      _ = (brRQ (blk j) * brRQ (blk i₀)) * (eR * eR) := by
          have hcent := brauerRestrictAut_normalizerConjAut_block hbpR.isPGroup hQR hRN (hblock i₀)
            (hstab_of_mem i₀ hi₀S)
          have hcomm : eR * brRQ (blk i₀) = brRQ (blk i₀) * eR :=
            (TauCeti.mul_comm_of_mem_centralIdempotents hcent eR).symm
          calc (brRQ (blk j) * eR) * (brRQ (blk i₀) * eR)
              = brRQ (blk j) * (eR * brRQ (blk i₀)) * eR := by simp only [mul_assoc]
            _ = brRQ (blk j) * (brRQ (blk i₀) * eR) * eR := by rw [hcomm]
            _ = (brRQ (blk j) * brRQ (blk i₀)) * (eR * eR) := by simp only [mul_assoc]
      _ = 0 := by rw [hortho, zero_mul]
  exact hbpR.ne_zero heR0

end BrauerPair

/-! ### 2. Alperin--Broué Subpair Inclusion and Defect Pairs -/

section SubpairInclusion

/-- General inclusion of `$b$-Brauer pairs` `(Q, eQ) ≤ (R, eR)`, defined as the reflexive-transitive
closure of normal subpair inclusion `IsNormalSubpair`. -/
def IsSubpairLe (p : ℕ) {F G : Type*} [Field F] [Group G] [Finite G] (b : F[G])
    (Q : Subgroup G) (eQ : F[Subgroup.centralizer (Q : Set G)])
    (R : Subgroup G) (eR : F[Subgroup.centralizer (R : Set G)]) : Prop :=
  IsBrauerPair p b Q eQ ∧ IsBrauerPair p b R eR ∧
    Relation.ReflTransGen
      (fun x y : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)] ↦
        IsNormalSubpair p b x.1 x.2 y.1 y.2)
      ⟨Q, eQ⟩ ⟨R, eR⟩

variable {p : ℕ} {F G : Type*} [Field F] [Group G] [Finite G]

theorem isSubpairLe_def (b : F[G]) (Q : Subgroup G)
    (eQ : F[Subgroup.centralizer (Q : Set G)]) (R : Subgroup G)
    (eR : F[Subgroup.centralizer (R : Set G)]) :
    IsSubpairLe p b Q eQ R eR =
      (IsBrauerPair p b Q eQ ∧ IsBrauerPair p b R eR ∧
        Relation.ReflTransGen
          (fun x y : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)] ↦
            IsNormalSubpair p b x.1 x.2 y.1 y.2)
          ⟨Q, eQ⟩ ⟨R, eR⟩) :=
  rfl

theorem isSubpairLe_iff {b : F[G]} {Q : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]} {R : Subgroup G}
    {eR : F[Subgroup.centralizer (R : Set G)]} :
    IsSubpairLe p b Q eQ R eR ↔
      IsBrauerPair p b Q eQ ∧ IsBrauerPair p b R eR ∧
        Relation.ReflTransGen
          (fun x y : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)] ↦
            IsNormalSubpair p b x.1 x.2 y.1 y.2)
          ⟨Q, eQ⟩ ⟨R, eR⟩ :=
  Iff.rfl

/-- Left pair `(Q, eQ)` of a subpair inclusion `(Q, eQ) ≤ (R, eR)` is a `b`-Brauer pair. -/
theorem IsSubpairLe.isBrauerPair_left {b : F[G]} {Q : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]} {R : Subgroup G}
    {eR : F[Subgroup.centralizer (R : Set G)]} (h : IsSubpairLe p b Q eQ R eR) :
    IsBrauerPair p b Q eQ :=
  h.1

/-- Right pair `(R, eR)` of a subpair inclusion `(Q, eQ) ≤ (R, eR)` is a `b`-Brauer pair. -/
theorem IsSubpairLe.isBrauerPair_right {b : F[G]} {Q : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]} {R : Subgroup G}
    {eR : F[Subgroup.centralizer (R : Set G)]} (h : IsSubpairLe p b Q eQ R eR) :
    IsBrauerPair p b R eR :=
  h.2.1

/-- Reflexivity of subpair inclusion on any `b`-Brauer pair `(Q, eQ)`. -/
theorem IsSubpairLe.refl {b : F[G]} {Q : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]} (h : IsBrauerPair p b Q eQ) :
    IsSubpairLe p b Q eQ Q eQ :=
  ⟨h, h, Relation.ReflTransGen.refl⟩

/-- Transitivity of subpair inclusion `IsSubpairLe`. -/
theorem IsSubpairLe.trans {b : F[G]} {Q R T : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eR : F[Subgroup.centralizer (R : Set G)]}
    {eT : F[Subgroup.centralizer (T : Set G)]}
    (h₁ : IsSubpairLe p b Q eQ R eR) (h₂ : IsSubpairLe p b R eR T eT) :
    IsSubpairLe p b Q eQ T eT :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- Every normal subpair inclusion `(Q, eQ) ◁ (R, eR)` yields `(Q, eQ) ≤ (R, eR)`. -/
theorem IsNormalSubpair.to_isSubpairLe {b : F[G]} {Q R : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eR : F[Subgroup.centralizer (R : Set G)]}
    (h : IsNormalSubpair p b Q eQ R eR) : IsSubpairLe p b Q eQ R eR :=
  ⟨h.1, h.2.1, Relation.ReflTransGen.single h⟩

/-- Subpair inclusion `(Q, eQ) ≤ (R, eR)` implies subgroup inclusion `Q ≤ R`. -/
theorem IsSubpairLe.le {b : F[G]} {Q R : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eR : F[Subgroup.centralizer (R : Set G)]}
    (h : IsSubpairLe p b Q eQ R eR) : Q ≤ R := by
  have hrec : ∀ {x y : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)]},
      Relation.ReflTransGen
        (fun a c : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)] ↦
          IsNormalSubpair p b a.1 a.2 c.1 c.2) x y → x.1 ≤ y.1 := by
    intro x y hrt
    induction hrt with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans hstep.le
  exact hrec h.2.2

/-- Conjugation by `g : G` preserves subpair inclusion `(Q, eQ) ≤ (R, eR)`. -/
theorem IsSubpairLe.conj_smul {b : F[G]} {Q R : Subgroup G}
    {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eR : F[Subgroup.centralizer (R : Set G)]}
    (h : IsSubpairLe p b Q eQ R eR) (g : G) :
    IsSubpairLe p b (MulAut.conj g • Q) (domCongr F F (Subgroup.centralizerConjEquiv g Q) eQ)
      (MulAut.conj g • R) (domCongr F F (Subgroup.centralizerConjEquiv g R) eR) := by
  refine ⟨h.1.conj_smul g, h.2.1.conj_smul g, ?_⟩
  let act : (Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)]) →
      (Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)]) :=
    fun x ↦ ⟨MulAut.conj g • x.1, domCongr F F (Subgroup.centralizerConjEquiv g x.1) x.2⟩
  have hrec : ∀ {x y : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)]},
      Relation.ReflTransGen
        (fun a c : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)] ↦
          IsNormalSubpair p b a.1 a.2 c.1 c.2) x y →
      Relation.ReflTransGen
        (fun a c : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)] ↦
          IsNormalSubpair p b a.1 a.2 c.1 c.2) (act x) (act y) := by
    intro x y hrt
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (hstep.conj_smul g)
  exact hrec h.2.2

/-- Congruence transport of `IsSubpairLe` along equal subgroups and matching local coefficients. -/
theorem IsSubpairLe.congr {b : F[G]} {Q₁ Q₂ R₁ R₂ : Subgroup G} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
    {eQ₁ : F[Subgroup.centralizer (Q₁ : Set G)]} {eQ₂ : F[Subgroup.centralizer (Q₂ : Set G)]}
    {eR₁ : F[Subgroup.centralizer (R₁ : Set G)]} {eR₂ : F[Subgroup.centralizer (R₂ : Set G)]}
    (heQ : ∀ c : Subgroup.centralizer (Q₂ : Set G),
      eQ₂.coeff c = eQ₁.coeff ⟨c.1, by simp [hQ]⟩)
    (heR : ∀ c : Subgroup.centralizer (R₂ : Set G),
      eR₂.coeff c = eR₁.coeff ⟨c.1, by simp [hR]⟩)
    (h : IsSubpairLe p b Q₁ eQ₁ R₁ eR₁) : IsSubpairLe p b Q₂ eQ₂ R₂ eR₂ := by
  subst hQ hR
  have h1 : eQ₁ = eQ₂ := by ext c; exact (heQ c).symm
  have h2 : eR₁ = eR₂ := by ext c; exact (heR c).symm
  subst h1 h2
  exact h

private lemma exists_intermediate_central_mod [Fact p.Prime] {Q R : Subgroup G}
    (hR : IsPGroup p R) (hQR : Q < R) :
    ∃ A : Subgroup G, Q < A ∧ A ≤ Subgroup.normalizer (Q : Set G) ⊓ R ∧
      ∀ Q₁ : Subgroup G, Q ≤ Q₁ → Q₁ ≤ Subgroup.normalizer (Q : Set G) ⊓ R →
        Q₁ ≤ Subgroup.normalizer (A : Set G) ∧ A ≤ Subgroup.normalizer (Q₁ : Set G) := by
  let QR : Subgroup R := Q.subgroupOf R
  have hQR_lt : QR < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hQR.ne
    refine le_antisymm hQR.le fun r hr ↦ ?_
    have : (⟨r, hr⟩ : R) ∈ QR := htop ▸ Subgroup.mem_top _
    exact this
  have hNil : Group.IsNilpotent R := hR.isNilpotent
  have hQR_lt_norm : QR < Subgroup.normalizer (QR : Set R) :=
    Group.normalizerCondition_of_isNilpotent QR hQR_lt
  let NR : Subgroup R := Subgroup.normalizer (QR : Set R)
  let QNR : Subgroup NR := QR.subgroupOf NR
  have hQNR_norm : QNR.Normal := ⟨fun n hn m ↦ by
    change m.1 * n.1 * m.1⁻¹ ∈ QR
    exact (Subgroup.mem_normalizer_iff.mp m.2 n.1).mp hn⟩
  have hQNR_lt : QNR < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hQR_lt_norm.ne
    refine le_antisymm Subgroup.le_normalizer fun x hx ↦ ?_
    have : (⟨x, hx⟩ : NR) ∈ QNR := htop ▸ Subgroup.mem_top _
    exact this
  let Qquot := NR ⧸ QNR
  have hQquot_nt : Nontrivial Qquot := by
    rw [lt_top_iff_ne_top] at hQNR_lt
    obtain ⟨x, hx⟩ : ∃ x : NR, x ∉ QNR := by
      by_contra hnone; apply hQNR_lt
      exact le_antisymm le_top fun x _ ↦ not_not.mp fun h ↦ hnone ⟨x, h⟩
    exact ⟨⟨1, QuotientGroup.mk x, fun h ↦ hx ((QuotientGroup.eq_one_iff x).mp h.symm)⟩⟩
  have hQquot_p : IsPGroup p Qquot :=
    (hR.to_subgroup NR).to_quotient QNR
  obtain ⟨A₀, hA₀_cen, _, hA₀_card⟩ := hQquot_p.exists_le_inf_center_card_eq_prime
    (N := ⊤) top_ne_bot
  let A_NR : Subgroup NR := A₀.comap (QuotientGroup.mk' QNR)
  let A : Subgroup G := (A_NR.map NR.subtype).map R.subtype
  have hQ_le_A : Q ≤ A := fun q hq ↦ by
    have hqR : q ∈ R := hQR.le hq
    have hqNR : (⟨q, hqR⟩ : R) ∈ NR := Subgroup.le_normalizer hq
    refine ⟨⟨q, hqR⟩, ⟨⟨⟨q, hqR⟩, hqNR⟩, ?_, rfl⟩, rfl⟩
    change QuotientGroup.mk' QNR ⟨⟨q, hqR⟩, hqNR⟩ ∈ A₀
    have hmk1 : QuotientGroup.mk' QNR ⟨⟨q, hqR⟩, hqNR⟩ = 1 :=
      (QuotientGroup.eq_one_iff (N := QNR) ⟨⟨q, hqR⟩, hqNR⟩).mpr hq
    rw [hmk1]
    exact A₀.one_mem
  have hQ_lt_A : Q < A := by
    refine lt_of_le_of_ne hQ_le_A fun hEq ↦ ?_
    have hA₀_ne : A₀ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Subgroup.card_bot] at hA₀_card
      exact (Fact.out : p.Prime).ne_one hA₀_card.symm
    rw [Subgroup.ne_bot_iff_exists_ne_one] at hA₀_ne
    obtain ⟨⟨x₀, hx₀A⟩, hx₀_ne⟩ := hA₀_ne
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective QNR x₀
    obtain ⟨⟨x, hxR⟩, hxNR⟩ := y
    have hyA₀ : QuotientGroup.mk' QNR ⟨⟨x, hxR⟩, hxNR⟩ ∈ A₀ := hy.symm ▸ hx₀A
    have hxA : x ∈ A := ⟨⟨x, hxR⟩, ⟨⟨⟨x, hxR⟩, hxNR⟩, hyA₀, rfl⟩, rfl⟩
    have hxQ : x ∈ Q := hEq ▸ hxA
    have h1 : x₀ = 1 := hy.symm.trans
      ((QuotientGroup.eq_one_iff (N := QNR) ⟨⟨x, hxR⟩, hxNR⟩).mpr hxQ)
    exact hx₀_ne (Subtype.ext h1)
  have hA_le_normR : A ≤ Subgroup.normalizer (Q : Set G) ⊓ R := by
    rintro y ⟨⟨x, hxR⟩, ⟨⟨⟨x', hxR'⟩, hxNR⟩, -, hx_eq⟩, hy_eq⟩
    have hx' : (⟨x', hxR'⟩ : R) = ⟨x, hxR⟩ := hx_eq
    have hxNR' : (⟨x, hxR⟩ : R) ∈ NR := hx' ▸ hxNR
    rw [← hy_eq]
    refine ⟨Subgroup.mem_normalizer_iff.mpr fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩, hxR⟩
    · exact (Subgroup.mem_normalizer_iff.mp hxNR' ⟨q, hQR.le hq⟩).mp hq
    · have hqR : q ∈ R := by
        have h1 : x * q * x⁻¹ ∈ R := hQR.le hq
        have : q = x⁻¹ * (x * q * x⁻¹) * x := by group
        rw [this]; exact R.mul_mem (R.mul_mem (R.inv_mem hxR) h1) hxR
      exact (Subgroup.mem_normalizer_iff.mp hxNR' ⟨q, hqR⟩).mpr hq
  have hmem_NR : ∀ {x : G}, x ∈ Subgroup.normalizer (Q : Set G) ⊓ R →
      ∃ (hxR : x ∈ R), (⟨x, hxR⟩ : R) ∈ NR := fun ⟨hxN, hxR⟩ ↦
    ⟨hxR, Subgroup.mem_normalizer_iff.mpr fun q ↦
      ⟨fun hq ↦ (Subgroup.mem_normalizer_iff.mp hxN q.1).mp hq,
       fun hq ↦ (Subgroup.mem_normalizer_iff.mp hxN q.1).mpr hq⟩⟩
  have hA_quot_comm : ∀ {x a : G} (hx : x ∈ Subgroup.normalizer (Q : Set G) ⊓ R) (ha : a ∈ A),
      (x * a * x⁻¹)⁻¹ * a ∈ Q := by
    intro x a hx ha
    obtain ⟨hxR, hxNR⟩ := hmem_NR hx
    obtain ⟨⟨a', haR⟩, ⟨⟨⟨a'', haR'⟩, haNR⟩, haA₀, ha_eq⟩, ha_eq2⟩ := ha
    have ha_eq' : (⟨a'', haR'⟩ : R) = ⟨a', haR⟩ := ha_eq
    have haNR' : (⟨a', haR⟩ : R) ∈ NR := ha_eq' ▸ haNR
    have haA₀' : QuotientGroup.mk' QNR (⟨⟨a', haR⟩, haNR'⟩ : NR) ∈ A₀ := by
      have : (⟨⟨a', haR⟩, haNR'⟩ : NR) = ⟨⟨a'', haR'⟩, haNR⟩ := Subtype.ext ha_eq'.symm
      rwa [this]
    have hxN : x ∈ Subgroup.normalizer (Q : Set G) := hx.1
    have hxaxN : x * a' * x⁻¹ ∈ Subgroup.normalizer (Q : Set G) ⊓ R :=
      ⟨(Subgroup.normalizer (Q : Set G)).mul_mem
        ((Subgroup.normalizer (Q : Set G)).mul_mem hxN (hA_le_normR ⟨⟨a', haR⟩,
          ⟨⟨⟨a', haR⟩, haNR'⟩, haA₀', rfl⟩, rfl⟩).1)
        ((Subgroup.normalizer (Q : Set G)).inv_mem hxN),
       R.mul_mem (R.mul_mem hxR haR) (R.inv_mem hxR)⟩
    have hxaxNR : (⟨x * a' * x⁻¹, hxaxN.2⟩ : R) ∈ NR := (hmem_NR hxaxN).2
    have hcen := (Subgroup.mem_center_iff.mp (hA₀_cen haA₀').2
      (QuotientGroup.mk' QNR ⟨⟨x, hxR⟩, hxNR⟩)).symm
    have heq_q : QuotientGroup.mk' QNR (⟨⟨x * a' * x⁻¹, hxaxN.2⟩, hxaxNR⟩ : NR) =
        QuotientGroup.mk' QNR ⟨⟨a', haR⟩, haNR'⟩ := by
      have hprod : (⟨⟨x * a' * x⁻¹, hxaxN.2⟩, hxaxNR⟩ : NR) =
          ⟨⟨x, hxR⟩, hxNR⟩ * ⟨⟨a', haR⟩, haNR'⟩ * (⟨⟨x, hxR⟩, hxNR⟩)⁻¹ :=
        Subtype.ext (Subtype.ext rfl)
      rw [hprod, map_mul, map_mul, map_inv, ← hcen, mul_inv_cancel_right]
    have ha_val : a' = a := ha_eq2
    rw [← ha_val]
    exact (QuotientGroup.eq (s := QNR)).mp heq_q
  refine ⟨A, hQ_lt_A, hA_le_normR, fun Q₁ hQQ₁ hQ₁_normR ↦ ⟨?_, ?_⟩⟩
  · have hstep : ∀ x ∈ Q₁, ∀ a ∈ A, x * a * x⁻¹ ∈ A := fun x hxQ₁ a haA ↦ by
      have hq : (x * a * x⁻¹)⁻¹ * a ∈ Q := hA_quot_comm (hQ₁_normR hxQ₁) haA
      have hinv : a⁻¹ * (x * a * x⁻¹) ∈ Q := by
        have := Q.inv_mem hq
        simpa [mul_assoc] using this
      have hprod : a * (a⁻¹ * (x * a * x⁻¹)) ∈ A := A.mul_mem haA (hQ_le_A hinv)
      simpa [mul_assoc] using hprod
    intro x hxQ₁
    rw [Subgroup.mem_normalizer_iff]
    intro a
    refine ⟨hstep x hxQ₁ a, fun ha ↦ ?_⟩
    have h := hstep x⁻¹ (Q₁.inv_mem hxQ₁) (x * a * x⁻¹) ha
    simpa [mul_assoc] using h
  · have hstep : ∀ a ∈ A, ∀ x ∈ Q₁, a * x * a⁻¹ ∈ Q₁ := fun a haA x hxQ₁ ↦ by
      have hq : (x⁻¹ * a * x)⁻¹ * a ∈ Q := by
        have h1 := hA_quot_comm (hQ₁_normR (Q₁.inv_mem hxQ₁)) haA
        simpa only [inv_inv] using h1
      have hmem : x⁻¹ * (a⁻¹ * x * a) ∈ Q := by
        have h1 : (x⁻¹ * a * x)⁻¹ * a = x⁻¹ * a⁻¹ * x * a := by group
        rwa [h1, mul_assoc x⁻¹ a⁻¹ x, mul_assoc x⁻¹] at hq
      have hmem' : (a * x * a⁻¹)⁻¹ * x ∈ Q := by
        have heq_w : (a * x * a⁻¹)⁻¹ * x = a * (x⁻¹ * (a⁻¹ * x * a)) * a⁻¹ := by group
        rw [heq_w]
        exact (Subgroup.mem_normalizer_iff.mp (hA_le_normR haA).1 _).mp hmem
      have hinv : x⁻¹ * (a * x * a⁻¹) ∈ Q₁ := hQQ₁ (by
        have := Q.inv_mem hmem'
        simpa [mul_assoc] using this)
      simpa [mul_assoc] using Q₁.mul_mem hxQ₁ hinv
    intro a haA
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨hstep a haA x, fun hx ↦ ?_⟩
    have h := hstep a⁻¹ (A.inv_mem haA) (a * x * a⁻¹) hx
    simpa [mul_assoc] using h

private lemma isNormalSubpair_trans_of_le_normalizer [Fact p.Prime] [CharP F p] {b : F[G]}
    {Q T R : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eT : F[Subgroup.centralizer (T : Set G)]} {eR : F[Subgroup.centralizer (R : Set G)]}
    (h₁ : IsNormalSubpair p b Q eQ T eT) (h₂ : IsNormalSubpair p b T eT R eR)
    (hRN : R ≤ Subgroup.normalizer (Q : Set G)) :
    IsNormalSubpair p b Q eQ R eR := by
  have hQR : Q ≤ R := h₁.le.trans h₂.le
  have hstabQ : ∀ r : R,
      domCongr F F (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩) eQ = eQ := by
    intro r
    have hconj := h₁.conj_smul r.1
    have hQeq : MulAut.conj r.1 • Q = Q := by
      ext z
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      change r.1⁻¹ * z * r.1 ∈ Q ↔ z ∈ Q
      simpa [inv_inv] using (Subgroup.mem_normalizer_iff.mp
        ((Subgroup.normalizer (Q : Set G)).inv_mem (hRN r.2)) z).symm
    have hTeq : MulAut.conj r.1 • T = T := by
      ext z
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      change r.1⁻¹ * z * r.1 ∈ T ↔ z ∈ T
      simpa [inv_inv] using (Subgroup.mem_normalizer_iff.mp
        ((Subgroup.normalizer (T : Set G)).inv_mem (h₂.le_normalizer r.2)) z).symm
    have hQT' : Q ≤ T := h₁.le
    have hTN' : T ≤ Subgroup.normalizer (Q : Set G) := h₁.le_normalizer
    have heT_stab : domCongr F F (Subgroup.normalizerConjAut T ⟨r.1, h₂.le_normalizer r.2⟩) eT =
        eT := h₂.2.2.2.2.1 r
    let eQ' := domCongr F F (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩) eQ
    have hnorm' : IsNormalSubpair p b Q eQ' T eT := by
      obtain ⟨hbpQ', hbpT', hQT_sm, hTN_sm, hstab', hbr'⟩ := hconj
      have hbpQ_eq : IsBrauerPair p b Q eQ' := by
        refine ⟨h₁.isBrauerPair_left.isPGroup, h₁.isBrauerPair_left.isBlockIdempotent_block,
          domCongr_mulEquiv_apply_block _ h₁.isBrauerPair_left.isBlockIdempotent_local, ?_⟩
        have hCEq : Subgroup.centralizer ((MulAut.conj r.1 • Q : Subgroup G) : Set G) =
            Subgroup.centralizer (Q : Set G) :=
          congrArg (fun K : Subgroup G ↦ Subgroup.centralizer (K : Set G)) hQeq
        have hmul := congrArg (domCongr F F (MulEquiv.subgroupCongr hCEq))
          hbpQ'.brauerRestrict_mul_eq
        rw [map_mul] at hmul
        have hL : domCongr F F (MulEquiv.subgroupCongr hCEq)
            (brauerRestrict F (MulAut.conj r.1 • Q) b) = brauerRestrict F Q b := by
          ext c; rw [coeff_domCongr, brauerRestrict_coeff, brauerRestrict_coeff]; rfl
        have hR : domCongr F F (MulEquiv.subgroupCongr hCEq)
            (domCongr F F (Subgroup.centralizerConjEquiv r.1 Q) eQ) = eQ' := by
          ext c; rw [coeff_domCongr, coeff_domCongr, coeff_domCongr]; rfl
        rwa [hL, hR] at hmul
      refine ⟨hbpQ_eq, h₁.isBrauerPair_right, hQT', hTN', fun t ↦ ?_, ?_⟩
      · ext c
        rw [coeff_domCongr]
        have ht_mem : t.1 ∈ (MulAut.conj r.1 • T : Subgroup G) := hTeq.symm ▸ t.2
        let t' : ↥(MulAut.conj r.1 • T) := ⟨t.1, ht_mem⟩
        let c' : Subgroup.centralizer ((MulAut.conj r.1 • Q : Subgroup G) : Set G) :=
          ⟨c.1, by rw [hQeq]; exact c.2⟩
        have ht1 := congrArg
          (fun z : F[Subgroup.centralizer ((MulAut.conj r.1 • Q : Subgroup G) : Set G)] ↦
            z.coeff c') (hstab' t')
        rw [coeff_domCongr, coeff_domCongr, coeff_domCongr] at ht1
        have harg : (Subgroup.centralizerConjEquiv r.1 Q).symm
            ((Subgroup.normalizerConjAut (MulAut.conj r.1 • Q) ⟨t'.1, hTN_sm t'.2⟩).symm c') =
            (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩).symm
              ((Subgroup.normalizerConjAut Q ⟨t.1, hTN' t.2⟩).symm c) := by
          ext1; rfl
        have harg2 : (Subgroup.centralizerConjEquiv r.1 Q).symm c' =
            (Subgroup.normalizerConjAut Q ⟨r.1, hRN r.2⟩).symm c := by
          ext1; rfl
        rw [harg, harg2] at ht1
        rw [coeff_domCongr, coeff_domCongr]
        exact ht1
      · have hCTeq : Subgroup.centralizer ((MulAut.conj r.1 • T : Subgroup G) : Set G) =
            Subgroup.centralizer (T : Set G) :=
          congrArg (fun K : Subgroup G ↦ Subgroup.centralizer (K : Set G)) hTeq
        have heT_eq : domCongr F F (MulEquiv.subgroupCongr hCTeq)
            (domCongr F F (Subgroup.centralizerConjEquiv r.1 T) eT) = eT := by
          calc domCongr F F (MulEquiv.subgroupCongr hCTeq)
                (domCongr F F (Subgroup.centralizerConjEquiv r.1 T) eT)
              = domCongr F F (Subgroup.normalizerConjAut T ⟨r.1, h₂.le_normalizer r.2⟩) eT := by
                ext c; rw [coeff_domCongr, coeff_domCongr, coeff_domCongr]; rfl
            _ = eT := heT_stab
        have hbr_tr := congrArg (domCongr F F (MulEquiv.subgroupCongr hCTeq)) hbr'
        rw [map_mul, heT_eq] at hbr_tr
        have hbr_L : domCongr F F (MulEquiv.subgroupCongr hCTeq)
            (domCongr F F (Subgroup.centralizerFixedEquivOfLe hQT_sm hTN_sm)
              (brauerRestrictAut F _
                (domCongr F F (Subgroup.centralizerConjEquiv r.1 Q) eQ))) =
            domCongr F F (Subgroup.centralizerFixedEquivOfLe hQT' hTN')
              (brauerRestrictAut F ((Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hTN'))
                eQ') := by
          ext c
          rw [coeff_domCongr, coeff_domCongr, brauerRestrictAut_coeff, coeff_domCongr,
            coeff_domCongr, brauerRestrictAut_coeff, coeff_domCongr]
          rfl
        rwa [hbr_L] at hbr_tr
    exact (existsUnique_isNormalSubpair h₁.isBrauerPair_right hQT' hTN').unique hnorm' h₁
  refine ⟨h₁.1, h₂.2.1, hQR, hRN, hstabQ, ?_⟩
  let φQR := (Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)
  let φQT := (Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion h₁.le_normalizer)
  let φTR := (Subgroup.normalizerConjAut T).comp (Subgroup.inclusion h₂.le_normalizer)
  let brTQ : F[Subgroup.centralizer (T : Set G)] :=
    domCongr F F (Subgroup.centralizerFixedEquivOfLe h₁.le h₁.le_normalizer)
      (brauerRestrictAut F φQT eQ)
  have hbr_comp : domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN)
        (brauerRestrictAut F φQR eQ) =
      domCongr F F (Subgroup.centralizerFixedEquivOfLe h₂.le h₂.le_normalizer)
        (brauerRestrictAut F φTR brTQ) := by
    ext c
    rw [coeff_domCongr, brauerRestrictAut_coeff, coeff_domCongr, brauerRestrictAut_coeff,
      coeff_domCongr, brauerRestrictAut_coeff]
    rfl
  have hbrTQ_inv : ∀ (r : R) (c : Subgroup.centralizer (T : Set G)),
      brTQ.coeff (φTR r c) = brTQ.coeff c := fun r c ↦ by
    dsimp [brTQ]
    rw [coeff_domCongr, brauerRestrictAut_coeff, coeff_domCongr, brauerRestrictAut_coeff]
    have hinv := domCongr_normalizerConjAut_coeff_inv hRN eQ hstabQ r
      ((Subgroup.centralizerFixedEquivOfLe h₁.le h₁.le_normalizer).symm c).1
    convert hinv using 2
    ext1; rfl
  have heT_inv : ∀ (r : R) (c : Subgroup.centralizer (T : Set G)),
      eT.coeff (φTR r c) = eT.coeff c :=
    domCongr_normalizerConjAut_coeff_inv h₂.le_normalizer eT h₂.2.2.2.2.1
  have hmul_br :
      domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN) (brauerRestrictAut F φQR eQ) *
        domCongr F F (Subgroup.centralizerFixedEquivOfLe h₂.le h₂.le_normalizer)
          (brauerRestrictAut F φTR eT) =
      domCongr F F (Subgroup.centralizerFixedEquivOfLe h₂.le h₂.le_normalizer)
        (brauerRestrictAut F φTR eT) := by
    rw [hbr_comp, ← map_mul, ← brauerRestrictAut_mul_of_inv h₂.2.1.isPGroup hbrTQ_inv heT_inv,
      h₁.2.2.2.2.2]
  have heR_step :
      domCongr F F (Subgroup.centralizerFixedEquivOfLe hQR hRN) (brauerRestrictAut F φQR eQ) *
        (domCongr F F (Subgroup.centralizerFixedEquivOfLe h₂.le h₂.le_normalizer)
          (brauerRestrictAut F φTR eT) * eR) = eR := by
    rw [← mul_assoc, hmul_br, h₂.2.2.2.2.2]
  rwa [h₂.2.2.2.2.2] at heR_step

/-- Any subpair inclusion `(Q, eQ) ≤ (R, eR)` with `R ≤ N_G(Q)` is already a normal subpair
inclusion `(Q, eQ) ⊴ (R, eR)`. -/
theorem IsSubpairLe.isNormalSubpair_of_normal [Fact p.Prime] [CharP F p] {b : F[G]}
    {Q R : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eR : F[Subgroup.centralizer (R : Set G)]}
    (h : IsSubpairLe p b Q eQ R eR) (hRN : R ≤ Subgroup.normalizer (Q : Set G)) :
    IsNormalSubpair p b Q eQ R eR := by
  have hrec : ∀ {x y : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)]},
      Relation.ReflTransGen
        (fun a c : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)] ↦
          IsNormalSubpair p b a.1 a.2 c.1 c.2) x y →
      IsBrauerPair p b x.1 x.2 → y.1 ≤ Subgroup.normalizer (x.1 : Set G) →
      IsNormalSubpair p b x.1 x.2 y.1 y.2 := by
    intro x y hrt hx hnorm
    induction hrt with
    | refl => exact IsNormalSubpair.refl hx
    | @tail b' c hrest hstep ih =>
      have hb_le : b'.1 ≤ c.1 := hstep.le
      exact isNormalSubpair_trans_of_le_normalizer (ih (hb_le.trans hnorm)) hstep hnorm
  exact hrec h.2.2 h.1 hRN

private lemma card_lt_card_of_lt_subpair {H K : Subgroup G} (h : H < K) :
    Nat.card H < Nat.card K := by
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective
    (fun x : H ↦ (⟨x.1, h.le x.2⟩ : K))
    (fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)) ?_
  intro hsurj
  apply h.ne
  exact le_antisymm h.le fun k hk ↦ by
    obtain ⟨⟨x, hx⟩, hxk⟩ := hsurj ⟨k, hk⟩
    have hxk' : x = k := congrArg Subtype.val hxk
    exact hxk' ▸ hx

private lemma exists_isSubpairLe_aux [Fact p.Prime] [CharP F p] {b : F[G]} :
    ∀ d : ℕ, ∀ {Q R : Subgroup G} {eR : F[Subgroup.centralizer (R : Set G)]},
      IsBrauerPair p b R eR → Q ≤ R → Nat.card R - Nat.card Q = d →
      ∃ eQ : F[Subgroup.centralizer (Q : Set G)], IsSubpairLe p b Q eQ R eR := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q R eR hbpR hQR hd
    by_cases hEq : Q = R
    · subst hEq
      exact ⟨eR, IsSubpairLe.refl hbpR⟩
    · have hlt : Q < R := lt_of_le_of_ne hQR hEq
      obtain ⟨A, hQA, hANR, _⟩ := exists_intermediate_central_mod hbpR.isPGroup hlt
      have hAR : A ≤ R := hANR.trans inf_le_right
      have hAN : A ≤ Subgroup.normalizer (Q : Set G) := hANR.trans inf_le_left
      have hlt_d : Nat.card R - Nat.card A < d := by
        have hlt_card := card_lt_card_of_lt_subpair hQA
        have hle_card : Nat.card A ≤ Nat.card R := Subgroup.card_le_of_le hAR
        omega
      obtain ⟨eA, hsubA⟩ := ih (Nat.card R - Nat.card A) hlt_d hbpR hAR rfl
      obtain ⟨eQ, hnormQ, _⟩ := existsUnique_isNormalSubpair hsubA.isBrauerPair_left hQA.le hAN
      exact ⟨eQ, hnormQ.to_isSubpairLe.trans hsubA⟩

private lemma exists_first_strict_step_of_isSubpairLe [Fact p.Prime] [CharP F p] {b : F[G]}
    {Q R : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]}
    {eR : F[Subgroup.centralizer (R : Set G)]}
    (h : IsSubpairLe p b Q eQ R eR) (hQR : Q < R) :
    ∃ (Q₁ : Subgroup G) (f₁ : F[Subgroup.centralizer (Q₁ : Set G)]),
      Q < Q₁ ∧ IsNormalSubpair p b Q eQ Q₁ f₁ ∧ IsSubpairLe p b Q₁ f₁ R eR := by
  have hrec : ∀ {x y : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)]},
      Relation.ReflTransGen
        (fun a c : Σ H : Subgroup G, F[Subgroup.centralizer (H : Set G)] ↦
          IsNormalSubpair p b a.1 a.2 c.1 c.2) x y →
      x.1 < y.1 →
      ∃ (Q₁ : Subgroup G) (f₁ : F[Subgroup.centralizer (Q₁ : Set G)]),
        x.1 < Q₁ ∧ IsNormalSubpair p b x.1 x.2 Q₁ f₁ ∧ IsSubpairLe p b Q₁ f₁ y.1 y.2 := by
    intro x y hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => intro hlt; exact absurd rfl hlt.ne
    | @head a c hstep hrest ih =>
      intro hlt
      by_cases hac : a.1 = c.1
      · have heq_e : domCongr F F (MulEquiv.subgroupCongr
              (congrArg (fun K : Subgroup G ↦ Subgroup.centralizer (K : Set G)) hac.symm))
            c.2 = a.2 := by
          rcases a with ⟨a1, a2⟩
          rcases c with ⟨c1, c2⟩
          dsimp at hac
          subst hac
          have hnorm_a : IsNormalSubpair p b a1 a2 a1 c2 := hstep
          have hrefl : IsNormalSubpair p b a1 c2 a1 c2 :=
            IsNormalSubpair.refl hstep.isBrauerPair_right
          have hun := (existsUnique_isNormalSubpair hstep.isBrauerPair_right le_rfl
            Subgroup.le_normalizer).unique hnorm_a hrefl
          have hdom : domCongr F F (MulEquiv.subgroupCongr
              (congrArg (fun K : Subgroup G ↦ Subgroup.centralizer (K : Set G))
                (rfl : a1 = a1))) c2 = c2 := by
            ext w; rw [coeff_domCongr]; rfl
          rw [hdom]
          exact hun.symm
        obtain ⟨Q₁, f₁, hQ₁, hnormQ₁, hsubQ₁⟩ := ih (hac ▸ hlt)
        have hc_eq : c = a := by
          rcases a with ⟨a1, a2⟩
          rcases c with ⟨c1, c2⟩
          dsimp at hac heq_e
          subst hac
          have hdom : domCongr F F (MulEquiv.subgroupCongr
              (congrArg (fun K : Subgroup G ↦ Subgroup.centralizer (K : Set G))
                (rfl : a1 = a1))) c2 = c2 := by
            ext w; rw [coeff_domCongr]; rfl
          rw [hdom] at heq_e
          subst heq_e
          rfl
        subst hc_eq
        exact ⟨Q₁, f₁, hQ₁, hnormQ₁, hsubQ₁⟩
      · have hlt_ac : a.1 < c.1 := lt_of_le_of_ne hstep.le hac
        have hybp : IsBrauerPair p b y.1 y.2 := by
          induction hrest with
          | refl => exact hstep.isBrauerPair_right
          | tail _ hs _ => exact hs.isBrauerPair_right
        exact ⟨c.1, c.2, hlt_ac, hstep, hstep.isBrauerPair_right, hybp, hrest⟩
  exact hrec h.2.2 hQR

private lemma isSubpairLe_unique_aux [Fact p.Prime] [CharP F p] {b : F[G]} :
    ∀ d : ℕ, ∀ {Q R : Subgroup G} {e₁ e₂ : F[Subgroup.centralizer (Q : Set G)]}
      {eR : F[Subgroup.centralizer (R : Set G)]},
      Nat.card R - Nat.card Q = d →
      IsSubpairLe p b Q e₁ R eR → IsSubpairLe p b Q e₂ R eR → e₁ = e₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q R e₁ e₂ eR hd h₁ h₂
    by_cases hEq : Q = R
    · subst hEq
      have hn₁ := h₁.isNormalSubpair_of_normal Subgroup.le_normalizer
      have hn₂ := h₂.isNormalSubpair_of_normal Subgroup.le_normalizer
      exact (existsUnique_isNormalSubpair h₁.isBrauerPair_right le_rfl
        Subgroup.le_normalizer).unique hn₁ hn₂
    · have hQR : Q < R := lt_of_le_of_ne h₁.le hEq
      obtain ⟨A, hQA, hANR, hAcomm⟩ :=
        exists_intermediate_central_mod h₁.isBrauerPair_right.isPGroup hQR
      have hAR : A ≤ R := hANR.trans inf_le_right
      have hAN : A ≤ Subgroup.normalizer (Q : Set G) := hANR.trans inf_le_left
      obtain ⟨eA, hsubA⟩ := exists_isSubpairLe_aux (Nat.card R - Nat.card A)
        h₁.isBrauerPair_right hAR rfl
      obtain ⟨eA', hnormA'⟩ := existsUnique_isNormalSubpair hsubA.isBrauerPair_left hQA.le hAN
      have heq_canonical : ∀ {e : F[Subgroup.centralizer (Q : Set G)]},
          IsSubpairLe p b Q e R eR → e = eA' := fun {e} hsub ↦ by
        obtain ⟨Q₁, f₁, hQQ₁, hnormQ₁, hsubQ₁⟩ := exists_first_strict_step_of_isSubpairLe hsub hQR
        have hQ₁R : Q₁ ≤ R := hsubQ₁.le
        have hQ₁N : Q₁ ≤ Subgroup.normalizer (Q : Set G) := hnormQ₁.le_normalizer
        obtain ⟨hQ₁NA, hANQ₁⟩ := hAcomm Q₁ hQQ₁.le (le_inf hQ₁N hQ₁R)
        let M := Q₁ ⊔ A
        have hMR : M ≤ R := sup_le hQ₁R hAR
        have hQ₁M : Q₁ ≤ M := le_sup_left
        have hAM : A ≤ M := le_sup_right
        have hMN_Q : M ≤ Subgroup.normalizer (Q : Set G) := sup_le hQ₁N hAN
        have hMN_Q₁ : M ≤ Subgroup.normalizer (Q₁ : Set G) :=
          sup_le Subgroup.le_normalizer hANQ₁
        have hMN_A : M ≤ Subgroup.normalizer (A : Set G) :=
          sup_le hQ₁NA Subgroup.le_normalizer
        obtain ⟨eM, hsubM⟩ := exists_isSubpairLe_aux (Nat.card R - Nat.card M)
          h₁.isBrauerPair_right hMR rfl
        obtain ⟨f₁', hnorm_f₁'⟩ := existsUnique_isNormalSubpair hsubM.isBrauerPair_left hQ₁M hMN_Q₁
        have hf₁_eq : f₁' = f₁ := ih (Nat.card R - Nat.card Q₁) (by
          have := card_lt_card_of_lt_subpair hQQ₁
          have := Subgroup.card_le_of_le hQ₁R
          omega) rfl (hnorm_f₁'.1.to_isSubpairLe.trans hsubM) hsubQ₁
        have hnorm_eM : IsNormalSubpair p b Q e M eM :=
          (hnormQ₁.to_isSubpairLe.trans
            ((hf₁_eq ▸ hnorm_f₁'.1).to_isSubpairLe)).isNormalSubpair_of_normal hMN_Q
        obtain ⟨eA_M, hnorm_eA_M⟩ := existsUnique_isNormalSubpair hsubM.isBrauerPair_left hAM hMN_A
        have heA_eq : eA_M = eA := ih (Nat.card R - Nat.card A) (by
          have := card_lt_card_of_lt_subpair hQA
          have := Subgroup.card_le_of_le hAR
          omega) rfl (hnorm_eA_M.1.to_isSubpairLe.trans hsubM) hsubA
        have hnorm_eA'_M : IsNormalSubpair p b Q eA' M eM :=
          (hnormA'.1.to_isSubpairLe.trans
            ((heA_eq ▸ hnorm_eA_M.1).to_isSubpairLe)).isNormalSubpair_of_normal hMN_Q
        exact (existsUnique_isNormalSubpair hsubM.isBrauerPair_left (hQA.le.trans hAM) hMN_Q).unique
          hnorm_eM hnorm_eA'_M
      exact (heq_canonical h₁).trans (heq_canonical h₂).symm

/-- **Alperin--Broué subpair inclusion existence and uniqueness**: given a `$b$-Brauer pair`
`(R, eR)` and any subgroup `Q ≤ R`, there exists a unique `eQ : F[C_G(Q)]` such that
`(Q, eQ) ≤ (R, eR)`. -/
theorem existsUnique_isSubpairLe [Fact p.Prime] [CharP F p] {b : F[G]} {Q R : Subgroup G}
    {eR : F[Subgroup.centralizer (R : Set G)]} (hbpR : IsBrauerPair p b R eR) (hQR : Q ≤ R) :
    ∃! eQ : F[Subgroup.centralizer (Q : Set G)], IsSubpairLe p b Q eQ R eR := by
  obtain ⟨eQ, heQ⟩ := exists_isSubpairLe_aux (Nat.card R - Nat.card Q) hbpR hQR rfl
  exact ⟨eQ, heQ, fun e' he' ↦ isSubpairLe_unique_aux (Nat.card R - Nat.card Q) rfl he' heQ⟩

end SubpairInclusion

/-! ### 3. Maximal Brauer Pairs, Brauer Nonvanishing on Defect Groups, and Defect Subconjugacy -/

section MaximalBrauerPairs

variable {p : ℕ} {F G : Type*} [Field F] [Group G] [Finite G]

/-- If `D` is a defect group of a block idempotent `b : F[G]` in characteristic `p`, then
`brauerRestrict F D b ≠ 0`. -/
theorem _root_.Ring.IsBlockIdempotent.brauerRestrict_ne_zero_of_isDefectGroup {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) {D : Subgroup G}
    (hD : IsDefectGroup b D) : brauerRestrict F D b ≠ 0 := by
  classical
  intro hbr0
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (G ⧸ D) := Fintype.ofFinite _
  obtain ⟨a, ha⟩ := mem_centralRelTrace_iff_sum_quotient.mp hD.1
  let S : Set G := { x : G | ∀ g : G, g * x * g⁻¹ ∉ Subgroup.centralizer (D : Set G) }
  have hS_conj : ∀ (g x : G), g * x * g⁻¹ ∈ S ↔ x ∈ S := fun g x ↦ by
    simp only [S, Set.mem_ofPred_eq]
    refine ⟨fun h h' hx ↦ h (h' * g⁻¹) (by simpa [mul_assoc] using hx),
      fun h h' hx ↦ h (h' * g) (by simpa [mul_assoc] using hx)⟩
  let a' : F[G] := ∑ x ∈ Finset.univ.filter (· ∈ S), MonoidAlgebra.single x (a.1.coeff x)
  have ha'_coeff : ∀ x : G, a'.coeff x = if x ∈ S then a.1.coeff x else 0 := fun x ↦ by
    dsimp [a']
    have hsum : ∀ (s : Finset G) (f : G → F[G]),
        (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert u s hu _ => simp [Finset.sum_insert hu]
    rw [hsum]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx.symm]
      · intro hx; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩) hx
    · simp only [hxS, ↓reduceIte]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).2
      have hyx : y ≠ x := fun h ↦ hxS (h ▸ hyS)
      simp [hyx.symm]
  have hb_eq_tr : ∑ q : G ⧸ D, (Quotient.out q : G) • a' = b := by
    ext y
    rw [← ha]
    have hsum : ∀ (s : Finset (G ⧸ D)) (f : G ⧸ D → F[G]),
        (∑ i ∈ s, f i).coeff y = ∑ i ∈ s, (f i).coeff y := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert u s hu _ => simp [Finset.sum_insert hu]
    rw [hsum, hsum]
    by_cases hyS : y ∈ S
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [coeff_conj_smul, coeff_conj_smul, ha'_coeff]
      have hqy : (Quotient.out q : G)⁻¹ * y * Quotient.out q ∈ S := by
        simpa [inv_inv] using (hS_conj (Quotient.out q : G)⁻¹ y).mpr hyS
      simp only [hqy, ↓reduceIte]
    · have hb_zero : (∑ q : G ⧸ D, ((Quotient.out q : G) • a.1).coeff y) = 0 := by
        rw [← hsum, ha]
        simp only [S, Set.mem_ofPred_eq, not_forall, not_not] at hyS
        obtain ⟨g, hg⟩ := hyS
        have hbc := congrArg (fun z : F[Subgroup.centralizer (D : Set G)] ↦
          z.coeff ⟨g * y * g⁻¹, hg⟩) hbr0
        rw [brauerRestrict_coeff, coeff_zero] at hbc
        rw [← coeff_conj_eq_of_mem_center hb.mem_center_subalgebra g y]
        exact hbc
      rw [hb_zero]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [coeff_conj_smul, ha'_coeff]
      have hqy : ¬ ((Quotient.out q : G)⁻¹ * y * Quotient.out q ∈ S) := fun h ↦ by
        apply hyS
        have h' : (Quotient.out q : G)⁻¹ * y * ((Quotient.out q : G)⁻¹)⁻¹ ∈ S := by
          simpa [inv_inv] using h
        exact (hS_conj (Quotient.out q : G)⁻¹ y).mp h'
      simp only [hqy, ↓reduceIte]
  let rOrb : Setoid G :=
    { r := fun x y ↦ ∃ d : D, d.1 * x * d.1⁻¹ = y
      iseqv :=
        { refl := fun x ↦ ⟨1, by simp⟩
          symm := fun ⟨d, hd⟩ ↦ ⟨d⁻¹, by rw [← hd]; simp [mul_assoc]⟩
          trans := fun ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ↦ ⟨d₂ * d₁, by
            rw [← hd₂, ← hd₁]; simp [mul_assoc]⟩ } }
  let Ω := Quotient rOrb
  have : Fintype Ω := Fintype.ofFinite Ω
  let orbSum (ω : Ω) : F[G] :=
    ∑ x ∈ Finset.univ.filter (fun y : G ↦ (Quotient.mk rOrb y : Ω) = ω),
      MonoidAlgebra.single x (a'.coeff x)
  have ha'_decomp : a' = ∑ ω : Ω, orbSum ω := by
    ext x
    have hsum : ∀ (s : Finset Ω) (f : Ω → F[G]),
        (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert u s hu _ => simp [Finset.sum_insert hu]
    rw [hsum]
    have hterm : ∀ ω : Ω,
        (orbSum ω).coeff x = if (Quotient.mk rOrb x : Ω) = ω then a'.coeff x else 0 := fun ω ↦ by
      dsimp [orbSum]
      have hsumG : ∀ (s : Finset G) (f : G → F[G]),
          (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert u s hu _ => simp [Finset.sum_insert hu]
      rw [hsumG]
      by_cases hxω : (Quotient.mk rOrb x : Ω) = ω
      · simp only [hxω, ↓reduceIte]
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [hyx.symm]
        · intro hx; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxω⟩) hx
      · simp only [hxω, ↓reduceIte]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hyω : (Quotient.mk rOrb y : Ω) = ω := (Finset.mem_filter.mp hy).2
        have hyx : y ≠ x := fun h ↦ hxω (h ▸ hyω)
        simp [hyx.symm]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq]
    simp
  let Jsup : Submodule F F[G] := ⨆ H : { H : Subgroup G // H < D }, centralRelTrace F G H.1
  have horb_mem : ∀ ω : Ω, (∑ q : G ⧸ D, (Quotient.out q : G) • orbSum ω) ∈ Jsup := by
    intro ω
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep ω
    by_cases hx₀S : x₀ ∈ S
    · have hx₀_notC : x₀ ∉ Subgroup.centralizer (D : Set G) := fun hxC ↦ hx₀S 1 (by simpa using hxC)
      let H : Subgroup G := D ⊓ Subgroup.centralizer ({x₀} : Set G)
      have hH_lt : H < D := by
        refine lt_of_le_of_ne inf_le_left fun hEq ↦ hx₀_notC ?_
        rw [Subgroup.mem_centralizer_iff]
        intro d hd
        have hdH : d ∈ H := hEq ▸ hd
        exact (hdH.2 x₀ rfl).symm
      have hx₀_fix : MonoidAlgebra.single x₀ (a'.coeff x₀) ∈
          MulAction.fixedPointsSubmodule F F[G] H := by
        intro ⟨h, hh⟩
        rw [conj_smul_single]
        have hhx : h * x₀ * h⁻¹ = x₀ := by rw [← hh.2 x₀ rfl]; group
        rw [hhx]
      have horb_eq_tr : orbSum (Quotient.mk rOrb x₀) =
          (MulAction.subgroupRelativeTraceMap F F[G] D H
            ⟨MonoidAlgebra.single x₀ (a'.coeff x₀), hx₀_fix⟩ : F[G]) := by
        rw [MulAction.subgroupRelativeTraceMap_coe_apply]
        dsimp [orbSum]
        refine (Finset.sum_bij (s := Finset.univ)
          (t := Finset.univ.filter
            (fun y : G ↦ (Quotient.mk rOrb y : Ω) = Quotient.mk rOrb x₀))
          (fun (q : D ⧸ H.subgroupOf D) _ ↦ (Quotient.out q : D).1 * x₀ * (Quotient.out q : D).1⁻¹)
          (fun q _ ↦ by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _,
              Quotient.sound ⟨⟨(Quotient.out q : D).1⁻¹, D.inv_mem (Quotient.out q).2⟩, by group⟩⟩)
          (fun q₁ _ q₂ _ hq ↦ by
            have hconj : ((Quotient.out q₁ : D).1⁻¹ * (Quotient.out q₂ : D).1) * x₀ *
                ((Quotient.out q₁ : D).1⁻¹ * (Quotient.out q₂ : D).1)⁻¹ = x₀ := by
              have hq1 : (Quotient.out q₂ : D).1 * x₀ * (Quotient.out q₂ : D).1⁻¹ =
                  (Quotient.out q₁ : D).1 * x₀ * (Quotient.out q₁ : D).1⁻¹ := hq.symm
              calc ((Quotient.out q₁ : D).1⁻¹ * (Quotient.out q₂ : D).1) * x₀ *
                    ((Quotient.out q₁ : D).1⁻¹ * (Quotient.out q₂ : D).1)⁻¹
                  = (Quotient.out q₁ : D).1⁻¹ *
                      ((Quotient.out q₂ : D).1 * x₀ * (Quotient.out q₂ : D).1⁻¹) *
                      (Quotient.out q₁ : D).1 := by group
                _ = x₀ := by rw [hq1]; group
            have hmemH : (Quotient.out q₁ : D)⁻¹ * (Quotient.out q₂ : D) ∈ H.subgroupOf D := by
              refine ⟨D.mul_mem (D.inv_mem (Quotient.out q₁).2) (Quotient.out q₂).2, ?_⟩
              change ((Quotient.out q₁ : D).1⁻¹ * (Quotient.out q₂ : D).1) ∈
                Subgroup.centralizer ({x₀} : Set G)
              rw [Subgroup.mem_centralizer_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]
              have hc := congrArg (· * ((Quotient.out q₁ : D).1⁻¹ * (Quotient.out q₂ : D).1)) hconj
              simpa [mul_assoc] using hc.symm
            have hmk : QuotientGroup.mk (Quotient.out q₁ : D) =
                (QuotientGroup.mk (Quotient.out q₂ : D) : D ⧸ H.subgroupOf D) :=
              QuotientGroup.eq.mpr hmemH
            simpa [QuotientGroup.out_eq'] using hmk)
          (fun y hy ↦ by
            obtain ⟨d, hd⟩ := Quotient.exact (s := rOrb) (Finset.mem_filter.mp hy).2.symm
            let q : D ⧸ H.subgroupOf D := QuotientGroup.mk d
            refine ⟨q, Finset.mem_univ _, ?_⟩
            have hrel : (Quotient.out q : D)⁻¹ * d ∈ H.subgroupOf D :=
              QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
            have hc : x₀ * ((Quotient.out q : D).1⁻¹ * d.1) =
                ((Quotient.out q : D).1⁻¹ * d.1) * x₀ := hrel.2 x₀ rfl
            have hfix : ((Quotient.out q : D).1⁻¹ * d.1) * x₀ *
                ((Quotient.out q : D).1⁻¹ * d.1)⁻¹ = x₀ := by rw [← hc]; group
            calc (Quotient.out q : D).1 * x₀ * (Quotient.out q : D).1⁻¹
                = (Quotient.out q : D).1 * (((Quotient.out q : D).1⁻¹ * d.1) * x₀ *
                    ((Quotient.out q : D).1⁻¹ * d.1)⁻¹) * (Quotient.out q : D).1⁻¹ := by rw [hfix]
              _ = y := by rw [← hd]; group)
          (fun q _ ↦ by
            change ((Quotient.out q : D) : G) • MonoidAlgebra.single x₀ (a'.coeff x₀) = _
            rw [conj_smul_single]
            have ha'_eq : a'.coeff ((Quotient.out q : D).1 * x₀ * (Quotient.out q : D).1⁻¹) =
                a'.coeff x₀ := by
              have hqS : (Quotient.out q : D).1 * x₀ * (Quotient.out q : D).1⁻¹ ∈ S :=
                (hS_conj _ _).mpr hx₀S
              rw [ha'_coeff, ha'_coeff]
              simp only [hqS, hx₀S, ↓reduceIte]
              exact (congrArg (fun z : F[G] ↦ z.coeff ((Quotient.out q : D).1 * x₀ *
                (Quotient.out q : D).1⁻¹)) (a.2 (Quotient.out q))).symm.trans (by
                  rw [coeff_conj_smul, show (Quotient.out q : D).1⁻¹ *
                      ((Quotient.out q : D).1 * x₀ * (Quotient.out q : D).1⁻¹) *
                      (Quotient.out q : D).1 = x₀ from by group])
            rw [ha'_eq])).symm
      rw [horb_eq_tr]
      have htr := congrArg Subtype.val
        (MulAction.subgroupRelativeTraceMap_trans (show H ≤ D from inf_le_left) (le_top : D ≤ ⊤)
          ⟨MonoidAlgebra.single x₀ (a'.coeff x₀), hx₀_fix⟩)
      have hcoe_top : ∑ q : G ⧸ D, (Quotient.out q : G) •
          (MulAction.subgroupRelativeTraceMap F F[G] D H
            ⟨MonoidAlgebra.single x₀ (a'.coeff x₀), hx₀_fix⟩ : F[G]) =
          (MulAction.subgroupRelativeTraceMap F F[G] ⊤ D
            (MulAction.subgroupRelativeTraceMap F F[G] D H
              ⟨MonoidAlgebra.single x₀ (a'.coeff x₀), hx₀_fix⟩) : F[G]) :=
        (MulAction.subgroupRelativeTraceMap_top_coe_eq_sum_quotient D _).symm
      rw [hcoe_top, htr]
      exact Submodule.mem_iSup_of_mem ⟨H, hH_lt⟩ (mem_centralRelTrace_iff.mpr ⟨_, rfl⟩)
    · have horb_zero : orbSum (Quotient.mk rOrb x₀) = 0 := Finset.sum_eq_zero fun y hy ↦ by
        obtain ⟨d, hd⟩ := Quotient.exact (s := rOrb) (Finset.mem_filter.mp hy).2.symm
        have hyS : y ∉ S := fun h ↦ hx₀S ((hS_conj d.1 x₀).mp (hd ▸ h))
        simp [ha'_coeff, hyS]
      simp [horb_zero, Jsup.zero_mem]
  have hb_in_Jsup : b ∈ Jsup := by
    have heq_sum : b = ∑ ω : Ω, ∑ q : G ⧸ D, (Quotient.out q : G) • orbSum ω := by
      rw [← hb_eq_tr, ha'_decomp]
      simp_rw [Finset.smul_sum]
      exact Finset.sum_comm
    rw [heq_sum]
    exact Submodule.sum_mem _ fun ω _ ↦ horb_mem ω
  have : IsArtinianRing (Subalgebra.center F F[G]) := IsArtinianRing.of_finite F _
  have : IsLocalRing hb.isIdempotentElem_centerElem.Corner := hb.isLocalRing_centerCorner
  let traceIdeal (H : { H : Subgroup G // H < D }) : Ideal (Subalgebra.center F F[G]) :=
    { carrier := {z | z.1 ∈ centralRelTrace F G H.1}
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
      smul_mem' := fun c {_} hx ↦ mul_mem_centralRelTrace_of_mem_center_left c.2 hx }
  let K (H : { H : Subgroup G // H < D }) :
      TwoSidedIdeal hb.isIdempotentElem_centerElem.Corner :=
    TwoSidedIdeal.mk' {x : hb.isIdempotentElem_centerElem.Corner | x.1 ∈ traceIdeal H}
      (traceIdeal H).zero_mem (fun hx hy ↦ (traceIdeal H).add_mem hx hy)
      (fun hx ↦ (traceIdeal H).neg_mem hx) (fun {x _} hy ↦ (traceIdeal H).mul_mem_left x.1 hy)
      (fun {_ y} hx ↦ (traceIdeal H).mul_mem_right y.1 hx)
  let Ksup := ⨆ H : { H : Subgroup G // H < D }, K H
  have hmem_Ksup : (1 : hb.isIdempotentElem_centerElem.Corner) ∈ Ksup := by
    have hrec : ∀ z ∈ Jsup, ∃ hz : z ∈ Subalgebra.center F F[G],
        hb.isIdempotentElem_centerElem.compress ⟨z, hz⟩ ∈ Ksup := by
      intro z hz
      refine Submodule.iSup_induction (p := fun H : { H : Subgroup G // H < D } ↦
          centralRelTrace F G H.1)
        (motive := fun w ↦ ∃ hw : w ∈ Subalgebra.center F F[G],
          hb.isIdempotentElem_centerElem.compress ⟨w, hw⟩ ∈ Ksup) hz ?_ ?_ ?_
      · intro H w hw
        refine ⟨centralRelTrace_le_center hw, (le_iSup K H : K H ≤ Ksup) <|
          (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ?_⟩
        change (hb.isIdempotentElem_centerElem.compress ⟨w, centralRelTrace_le_center hw⟩).1.1 ∈
          centralRelTrace F G H.1
        rw [congrArg Subtype.val (hb.isIdempotentElem_centerElem.val_compress _)]
        exact mul_mem_centralRelTrace_of_mem_center_right
          (mul_mem_centralRelTrace_of_mem_center_left hb.mem_center_subalgebra hw)
          hb.mem_center_subalgebra
      · exact ⟨Subalgebra.zero_mem _, by
          rw [show hb.isIdempotentElem_centerElem.compress ⟨0, Subalgebra.zero_mem _⟩ = 0 from
            Subtype.ext (Subtype.ext (by simp))]
          exact Ksup.zero_mem⟩
      · intro x y ihx ihy
        obtain ⟨hxZ, hxK⟩ := ihx
        obtain ⟨hyZ, hyK⟩ := ihy
        refine ⟨Subalgebra.add_mem _ hxZ hyZ, ?_⟩
        rw [show hb.isIdempotentElem_centerElem.compress ⟨x + y, Subalgebra.add_mem _ hxZ hyZ⟩ =
            hb.isIdempotentElem_centerElem.compress ⟨x, hxZ⟩ +
              hb.isIdempotentElem_centerElem.compress ⟨y, hyZ⟩ from
          Subtype.ext (Subtype.ext (by simp [mul_add, add_mul]))]
        exact Ksup.add_mem hxK hyK
    obtain ⟨hbZ, hmem⟩ := hrec b hb_in_Jsup
    have h1 : hb.isIdempotentElem_centerElem.compress ⟨b, hbZ⟩ = 1 :=
      hb.isIdempotentElem_centerElem.compress_val 1
    rwa [h1] at hmem
  obtain ⟨H, hHK⟩ := IsLocalRing.exists_eq_top_of_iSup_twoSidedIdeal_eq_top_of_finite K
    (Ksup.one_mem_iff.mp hmem_Ksup)
  have hbH : b ∈ centralRelTrace F G H.1 :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ 1).mp (hHK ▸ TwoSidedIdeal.mem_top _)
  exact H.2.ne (hD.eq_of_le H.2.le hbH)

/-- Every block idempotent `b : F[G]` with defect group `D` admits a `$b$-Brauer pair` `(D, eD)`
with `IsBrauerPair p b D eD`. -/
theorem _root_.Ring.IsBlockIdempotent.exists_isBrauerPair_of_isDefectGroup [Fact p.Prime]
    [CharP F p] {b : F[G]} (hb : Ring.IsBlockIdempotent b) {D : Subgroup G}
    (hD : IsDefectGroup b D) :
    ∃ eD : F[Subgroup.centralizer (D : Set G)], IsBrauerPair p b D eD := by
  classical
  have hDp : IsPGroup p D := hD.isPGroup p hb
  have hne : brauerRestrict F D b ≠ 0 := hb.brauerRestrict_ne_zero_of_isDefectGroup hD
  have hcent : brauerRestrict F D b ∈
      TauCeti.centralIdempotents F[Subgroup.centralizer (D : Set G)] :=
    brauerRestrict_mem_centralIdempotents hDp hb.mem_centralIdempotents
  have : Module.Finite F F[Subgroup.centralizer (D : Set G)] :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ F)
  have : IsNoetherianRing F[Subgroup.centralizer (D : Set G)] := IsNoetherianRing.of_finite F _
  obtain ⟨n, blk, hcomp, hblock⟩ :=
    Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent F[Subgroup.centralizer (D : Set G)]
  have hex : ∃ i : Fin n, brauerRestrict F D b * blk i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hne
    calc brauerRestrict F D b = brauerRestrict F D b * 1 := (mul_one _).symm
      _ = brauerRestrict F D b * ∑ i : Fin n, blk i := by rw [hcomp.complete]
      _ = ∑ i : Fin n, brauerRestrict F D b * blk i := Finset.mul_sum _ _ _
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ hnone i
  obtain ⟨i, hi⟩ := hex
  rcases block_mul_eq_zero_or_eq_of_mem_centralIdempotents (hblock i) hcent with h0 | h1
  · exact absurd h0 hi
  · exact ⟨blk i, hDp, hb, hblock i, h1⟩

/-- Every `$b$-Brauer pair` `(Q, eQ)` has `Q` subconjugate in `G` to any defect group `D` of `b`. -/
theorem IsBrauerPair.isSubconjugate_of_isDefectGroup [Fact p.Prime] [CharP F p] {b : F[G]}
    {Q : Subgroup G} {eQ : F[Subgroup.centralizer (Q : Set G)]} (hbp : IsBrauerPair p b Q eQ)
    {D : Subgroup G} (hD : IsDefectGroup b D) : Subgroup.IsSubconjugate Q D := by
  by_contra hnot
  have h0 := brauerRestrict_eq_zero_of_mem_centralRelTrace (F := F) hbp.isPGroup (fun g hle ↦ by
    apply hnot
    refine ⟨g⁻¹, fun x hx ↦ ?_⟩
    rcases hx with ⟨q, hq, rfl⟩
    simpa [← map_inv] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (hle hq)
    ) hD.1
  exact hbp.brauerRestrict_ne_zero h0

end MaximalBrauerPairs

/-! ### 4. `[Nontrivial]` Witness -/

/-- `[Nontrivial]` witness for Brauer pairs: for `G = Equiv.Perm (Fin 3)` over `ZMod 3`
(`p = 3`) and `b₀ = principalBlockIdempotent (ZMod 3) G`,
`(alternatingGroup (Fin 3), principalBlockIdempotent)` is a `b₀`-Brauer pair, whereas `(⊤, e)` is
never a `b₀`-Brauer pair. -/
theorem isBrauerPair_perm_fin_three_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsBrauerPair 3 (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3)))
        (alternatingGroup (Fin 3))
        (principalBlockIdempotent (ZMod 3)
          (Subgroup.centralizer ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) :
            Set (Equiv.Perm (Fin 3))))) ∧
      ¬ ∃ e : (ZMod 3)[Subgroup.centralizer ((⊤ : Subgroup (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3)))],
        IsBrauerPair 3 (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3))) ⊤ e := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hnt, hA3_p, hbr, _, _⟩ :=
    brauerRestrict_principalBlockIdempotent_perm_fin_three_witness
  have hb₀G := isBlockIdempotent_principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3))
  have hb₀C := isBlockIdempotent_principalBlockIdempotent (ZMod 3)
    (Subgroup.centralizer ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) :
      Set (Equiv.Perm (Fin 3))))
  have hbp : IsBrauerPair 3 (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3)))
      (alternatingGroup (Fin 3)) _ :=
    ⟨hA3_p, hb₀G, hb₀C, by rw [hbr, hb₀C.isIdempotentElem.eq]⟩
  have hnot : ¬ ∃ e, IsBrauerPair 3
      (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3))) ⊤ e := by
    rintro ⟨e, he⟩
    obtain ⟨k, hk⟩ := he.isPGroup.exists_card_eq
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin] at hk
    have h6 : 6 = 3 ^ k := hk.symm.trans (by decide) |>.symm
    have hk_lt : k < 2 := by
      by_contra! hk2; exact absurd (Nat.pow_le_pow_right (n := 3) (by decide) hk2) (by omega)
    interval_cases k <;> simp at h6
  exact ⟨hnt, hbp, hnot⟩

end MonoidAlgebra
