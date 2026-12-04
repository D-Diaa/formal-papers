/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChipFiring.GraphJacobian.MetricVolume
public import PaperLib.Combinatorics.SimpleGraph.HarmonicCover.Defs

/-!
# Vertex Dilation Subgroups, Dilated Cohomology, and Abelian Harmonic Covers

This module develops vertex dilation subgroups, dilated simplicial cochains and cohomology
$H^1(\Gamma, O, D)$, the explicit dilated voltage cover construction, and the
Len--Ulirsch--Zakharov classification of abelian harmonic $G$-covers on Serre graphs
(`TauCeti.SerreGraph`):

1. **Dilation subgroups (`section DilationSubgroup`)**: `dilationSubgroup`,
   `mem_dilationSubgroup_iff`, `mem_dilationSubgroup_iff_of_mapV_eq`,
   `IsHarmonicCover.deg_eq_card_dilationSubgroup`,
   `IsHarmonicCover.card_fiber_mul_card_dilationSubgroup`, `HarmonicCoverIso.dilationSubgroup_eq`,
   `IsHarmonicCover.isFree_iff_dilationSubgroup_eq_bot`, `IsFreeVertex`, and `IsDilatedVertex`.
2. **Dilated cochains and cohomology (`section DilatedCohomology`)**: `DilatedC0`, `DilatedC1`,
   `dilatedEdgeQuotLeft`, `dilatedEdgeQuotRight`, `dilatedSrcDual`, `dilatedTgtDual`,
   `dilatedCoboundary`, `DilatedH1`, `simplicialCoboundary`, and `dilatedH1BotEquiv`.
3. **Dilated voltage cover (`section DilatedVoltageCover`)**: `dilatedVoltageGraph`,
   `dilatedVoltageProj`, `dilatedVoltageDeg`, `dilatedVoltageAction`,
   `isHarmonicCover_dilatedVoltageProj`, and `dilationSubgroup_dilatedVoltageProj`.
4. **Len--Ulirsch--Zakharov classification (`section LenUlirschZakharov`)**:
   `IsHarmonicCover.dilatedClass`, `IsHarmonicCover.dilatedClass_eq`,
   `dilatedClass_dilatedVoltageProj`, `IsHarmonicCover.isoDilatedVoltage`,
   `nonempty_harmonicCoverIso_dilatedVoltageProj_iff`, `HarmonicCoverWithDilation`,
   `HarmonicCoverModIso`, and `lenUlirschZakharovEquiv`.

## Main definitions

* `PaperLib.HarmonicCover.dilationSubgroup`, `PaperLib.HarmonicCover.IsFreeVertex`,
  `PaperLib.HarmonicCover.IsDilatedVertex`.
* `PaperLib.HarmonicCover.DilatedC0`, `PaperLib.HarmonicCover.DilatedC1`,
  `PaperLib.HarmonicCover.dilatedEdgeQuotLeft`, `PaperLib.HarmonicCover.dilatedEdgeQuotRight`,
  `PaperLib.HarmonicCover.dilatedSrcDual`, `PaperLib.HarmonicCover.dilatedTgtDual`,
  `PaperLib.HarmonicCover.dilatedCoboundary`, `PaperLib.HarmonicCover.DilatedH1`,
  `PaperLib.HarmonicCover.dilatedH1Mk`, `PaperLib.HarmonicCover.simplicialCoboundary`,
  `PaperLib.HarmonicCover.dilatedH1BotEquiv`.
* `PaperLib.HarmonicCover.dilatedVoltageGraph`, `PaperLib.HarmonicCover.dilatedVoltageProj`,
  `PaperLib.HarmonicCover.dilatedVoltageDeg`, `PaperLib.HarmonicCover.dilatedVoltageAction`.
* `PaperLib.HarmonicCover.IsHarmonicCover.dilatedClass`,
  `PaperLib.HarmonicCover.HarmonicCoverWithDilation`,
  `PaperLib.HarmonicCover.dilatedVoltageCover`,
  `PaperLib.HarmonicCover.harmonicCoverWithDilationSetoid`,
  `PaperLib.HarmonicCover.HarmonicCoverModIso`,
  `PaperLib.HarmonicCover.lenUlirschZakharovEquiv`.

## Main results

* `PaperLib.HarmonicCover.mem_dilationSubgroup_iff`,
  `PaperLib.HarmonicCover.mem_dilationSubgroup_iff_of_mapV_eq`,
  `PaperLib.HarmonicCover.IsHarmonicCover.deg_eq_card_dilationSubgroup`,
  `PaperLib.HarmonicCover.IsHarmonicCover.card_fiber_mul_card_dilationSubgroup`,
  `PaperLib.HarmonicCover.HarmonicCoverIso.dilationSubgroup_eq`,
  `PaperLib.HarmonicCover.IsHarmonicCover.isFree_iff_dilationSubgroup_eq_bot`.
* `PaperLib.HarmonicCover.dilatedCoboundary_mk`, `PaperLib.HarmonicCover.dilatedH1Mk_eq_iff`.
* `PaperLib.HarmonicCover.isHarmonicCover_dilatedVoltageProj`,
  `PaperLib.HarmonicCover.dilationSubgroup_dilatedVoltageProj`.
* `PaperLib.HarmonicCover.dilatedClass_dilatedVoltageProj`,
  `PaperLib.HarmonicCover.IsHarmonicCover.dilatedClass_eq`,
  `PaperLib.HarmonicCover.IsHarmonicCover.isoDilatedVoltage`,
  `PaperLib.HarmonicCover.nonempty_harmonicCoverIso_dilatedVoltageProj_iff`.

## References

* Y. Len, M. Ulirsch, and D. Zakharov, *Abelian tropical covers*,
  Math. Proc. Cambridge Philos. Soc. 176 (2024), 395--416, Theorem 2.3.
* M. Baker and S. Norine, *Harmonic morphisms and hyperelliptic graphs*,
  Int. Math. Res. Not. IMRN (2009), 2914--2955.
* H. M. Stark and A. A. Terras, *Zeta functions of finite graphs and coverings, Part II*,
  Adv. Math. 154 (2000), 132--195.
* J.-P. Serre, *Trees*, Springer, 1980.
-/

public section

universe u v w u₁ v₁ u₂ v₂

namespace PaperLib.HarmonicCover

open TauCeti TauCeti.SerreGraph

/-! ### Vertex dilation subgroups and freeness criteria -/

section DilationSubgroup

variable {Γ' : SerreGraph.{u₁, v₁}} {Γ : SerreGraph.{u, v}} {G : Type w} [AddCommGroup G]

/-- The vertex dilation subgroup `D(v) ≤ G` of a morphism `p : Γ'.Hom Γ` with an additive
abelian action `α : Multiplicative G →* Γ'.Aut`, consisting of all `g : G` fixing every
preimage vertex of `v` in `Γ'`. -/
def dilationSubgroup (p : Γ'.Hom Γ) (α : Multiplicative G →* Γ'.Aut) (v : Γ.V) :
    AddSubgroup G where
  carrier := {g : G | ∀ v' : Γ'.V, p.mapV v' = v → α (Multiplicative.ofAdd g) • v' = v'}
  zero_mem' _ _ := by simp
  add_mem' ha hb v' hv' := by rw [ofAdd_add, map_mul, mul_smul, hb v' hv', ha v' hv']
  neg_mem' ha v' hv' := by rw [ofAdd_neg, map_inv]; exact inv_smul_eq_iff.mpr (ha v' hv').symm

/-- Definitional unfolding of `PaperLib.HarmonicCover.dilationSubgroup`. -/
theorem dilationSubgroup_def (p : Γ'.Hom Γ) (α : Multiplicative G →* Γ'.Aut) (v : Γ.V) :
    (dilationSubgroup p α v : Set G) =
      {g : G | ∀ v' : Γ'.V, p.mapV v' = v → α (Multiplicative.ofAdd g) • v' = v'} := by rfl

/-- Membership characterization for `PaperLib.HarmonicCover.dilationSubgroup`. -/
@[grind =]
theorem mem_dilationSubgroup_iff (p : Γ'.Hom Γ) (α : Multiplicative G →* Γ'.Aut)
    (v : Γ.V) (g : G) :
    g ∈ dilationSubgroup p α v ↔
      ∀ v' : Γ'.V, p.mapV v' = v → α (Multiplicative.ofAdd g) • v' = v' := by rfl

/-- In an abelian harmonic `G`-cover, membership in `dilationSubgroup p α v` is determined by
fixing any single preimage vertex `v'` over `v`. -/
theorem mem_dilationSubgroup_iff_of_mapV_eq [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : Multiplicative G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) {v' : Γ'.V} {v : Γ.V} (hv' : p.mapV v' = v) (g : G) :
    g ∈ dilationSubgroup p α v ↔ α (Multiplicative.ofAdd g) • v' = v' := by
  refine ⟨fun hg ↦ hg v' hv', fun hg w' hw' ↦ ?_⟩
  obtain ⟨k, hk⟩ := hcov.transitiveV v ⟨v', hv'⟩ ⟨w', hw'⟩
  dsimp only at hk
  have hcomm : Multiplicative.ofAdd g * k = k * Multiplicative.ofAdd g := mul_comm _ _
  calc α (Multiplicative.ofAdd g) • w'
      = α (Multiplicative.ofAdd g * k) • v' := by rw [← hk, map_mul, mul_smul]
    _ = α (k * Multiplicative.ofAdd g) • v' := by rw [hcomm]
    _ = w' := by rw [map_mul, mul_smul, hg, hk]

private def dilationSubgroupEquivStabilizer [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : Multiplicative G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) {v' : Γ'.V} {v : Γ.V} (hv' : p.mapV v' = v) :
    dilationSubgroup p α v ≃ vertexStabilizer α v' where
  toFun g := ⟨Multiplicative.ofAdd g.1, (mem_vertexStabilizer_iff α v' _).mpr
    ((mem_dilationSubgroup_iff_of_mapV_eq hcov hv' g.1).mp g.2)⟩
  invFun m := ⟨Multiplicative.toAdd m.1, (mem_dilationSubgroup_iff_of_mapV_eq hcov hv' _).mpr
    ((mem_vertexStabilizer_iff α v' _).mp m.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In an abelian harmonic `G`-cover, the local degree at `v'` equals the cardinality of the
dilation subgroup at `p.mapV v'`. -/
theorem IsHarmonicCover.deg_eq_card_dilationSubgroup [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : Multiplicative G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (v' : Γ'.V) :
    deg v' = Nat.card (dilationSubgroup p α (p.mapV v')) := by
  rw [hcov.deg_eq_card_stabilizer v', Nat.card_congr (dilationSubgroupEquivStabilizer hcov rfl)]

/-- Orbit-stabilizer cardinality formula for vertex fibers of an abelian harmonic `G`-cover. -/
theorem IsHarmonicCover.card_fiber_mul_card_dilationSubgroup
    [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : Multiplicative G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (v : Γ.V) :
    Nat.card {v' : Γ'.V // p.mapV v' = v} * Nat.card (dilationSubgroup p α v) = Nat.card G := by
  have hfin : {v' : Γ'.V | p.mapV v' = v}.Finite := Set.toFinite _
  let _ : Fintype {v' : Γ'.V | p.mapV v' = v} := Fintype.ofFinite _
  have hsum : (∑ᶠ v' ∈ {v' : Γ'.V | p.mapV v' = v}, deg v') =
      Nat.card {v' : Γ'.V // p.mapV v' = v} * Nat.card (dilationSubgroup p α v) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hcongr : ∑ v' ∈ hfin.toFinset, deg v' =
        ∑ _ ∈ hfin.toFinset, Nat.card (dilationSubgroup p α v) :=
      Finset.sum_congr rfl fun v' hv' ↦ by
        rw [hcov.deg_eq_card_dilationSubgroup v', hfin.mem_toFinset.mp hv']
    rw [hcongr, Finset.sum_const, smul_eq_mul, Set.Finite.card_toFinset,
      ← Nat.card_eq_fintype_card]; rfl
  rw [← hsum, hcov.globalDeg v, Nat.card_congr Multiplicative.toAdd]

/-- An isomorphism of abelian harmonic `G`-covers preserves vertex dilation subgroups. -/
theorem HarmonicCoverIso.dilationSubgroup_eq {Γ₁ : SerreGraph.{u₁, v₁}}
    {Γ₂ : SerreGraph.{u₂, v₂}} {p₁ : Γ₁.Hom Γ} {α₁ : Multiplicative G →* Γ₁.Aut}
    {p₂ : Γ₂.Hom Γ} {α₂ : Multiplicative G →* Γ₂.Aut}
    (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) (v : Γ.V) :
    dilationSubgroup p₁ α₁ v = dilationSubgroup p₂ α₂ v := by
  ext g
  simp only [mem_dilationSubgroup_iff]
  refine ⟨fun h v₂ hv₂ ↦ ?_, fun h v₁ hv₁ ↦ ?_⟩
  · have hv₁ : p₁.mapV (φ.toIso.equivV.symm v₂) = v := by
      rw [← φ.mapV_equivV, Equiv.apply_symm_apply, hv₂]
    have hfix := congrArg φ.toIso.equivV (h (φ.toIso.equivV.symm v₂) hv₁)
    rwa [φ.equivariantV, Equiv.apply_symm_apply] at hfix
  · have hfix := h (φ.toIso.equivV v₁) (by rw [φ.mapV_equivV, hv₁])
    rw [← φ.equivariantV] at hfix
    exact φ.toIso.equivV.injective hfix

/-- A base vertex `v : Γ.V` is *free* for `(p, α)` if its dilation subgroup is trivial. -/
def IsFreeVertex (p : Γ'.Hom Γ) (α : Multiplicative G →* Γ'.Aut) (v : Γ.V) : Prop :=
  dilationSubgroup p α v = ⊥

/-- Definitional unfolding of `PaperLib.HarmonicCover.IsFreeVertex`. -/
theorem isFreeVertex_def (p : Γ'.Hom Γ) (α : Multiplicative G →* Γ'.Aut) (v : Γ.V) :
    IsFreeVertex p α v = (dilationSubgroup p α v = ⊥) := by rfl

/-- Characterization of `PaperLib.HarmonicCover.IsFreeVertex`. -/
@[simp, grind =]
theorem isFreeVertex_iff (p : Γ'.Hom Γ) (α : Multiplicative G →* Γ'.Aut) (v : Γ.V) :
    IsFreeVertex p α v ↔ dilationSubgroup p α v = ⊥ := by rfl

/-- A base vertex `v : Γ.V` is *dilated* for `(p, α)` if its dilation subgroup is nontrivial. -/
def IsDilatedVertex (p : Γ'.Hom Γ) (α : Multiplicative G →* Γ'.Aut) (v : Γ.V) : Prop :=
  dilationSubgroup p α v ≠ ⊥

/-- Definitional unfolding of `PaperLib.HarmonicCover.IsDilatedVertex`. -/
theorem isDilatedVertex_def (p : Γ'.Hom Γ) (α : Multiplicative G →* Γ'.Aut) (v : Γ.V) :
    IsDilatedVertex p α v = (dilationSubgroup p α v ≠ ⊥) := by rfl

/-- Characterization of `PaperLib.HarmonicCover.IsDilatedVertex`. -/
@[simp, grind =]
theorem isDilatedVertex_iff (p : Γ'.Hom Γ) (α : Multiplicative G →* Γ'.Aut) (v : Γ.V) :
    IsDilatedVertex p α v ↔ dilationSubgroup p α v ≠ ⊥ := by rfl

/-- An abelian harmonic `G`-cover has local degree `1` everywhere iff every base vertex has
trivial dilation subgroup. -/
theorem IsHarmonicCover.isFree_iff_dilationSubgroup_eq_bot
    [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : Multiplicative G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) :
    (∀ v' : Γ'.V, deg v' = 1) ↔ ∀ v : Γ.V, dilationSubgroup p α v = ⊥ := by
  rw [hcov.isFree_iff_isFreeAction, isFreeAction_iff]
  refine ⟨fun hfree v ↦ ?_, fun hbot m hm v' hfix ↦ ?_⟩
  · ext g; rw [mem_dilationSubgroup_iff, AddSubgroup.mem_bot]
    refine ⟨fun hg ↦ ?_, fun hg ↦ by subst hg; intro _ _; simp⟩
    obtain ⟨v', hv'⟩ := hcov.surjective_mapV v
    by_contra hg0
    exact hfree (Multiplicative.ofAdd g) (fun h1 ↦ hg0 (Multiplicative.ofAdd.injective h1))
      v' (hg v' hv')
  · have hg : Multiplicative.toAdd m ∈ dilationSubgroup p α (p.mapV v') :=
      (mem_dilationSubgroup_iff_of_mapV_eq hcov rfl _).mpr hfix
    rw [hbot (p.mapV v'), AddSubgroup.mem_bot] at hg
    exact hm (Multiplicative.toAdd.injective hg)

end DilationSubgroup

/-! ### Dilated cochains, coboundary, and dilated cohomology -/

section DilatedCohomology

variable (Γ : SerreGraph.{u, v}) (O : Set Γ.E) {G : Type w} [AddCommGroup G]
  (D : Γ.V → AddSubgroup G)

/-- Dilated `0`-cochains `C^0(Γ, D) = ∏_{v ∈ V(Γ)} G / D(v)`. -/
abbrev DilatedC0 : Type (max u w) := ∀ v : Γ.V, G ⧸ D v

/-- Dilated `1`-cochains `C^1(Γ, O, D) = ∏_{e ∈ O} G / (D(src e) + D(tgt e))`. -/
abbrev DilatedC1 : Type (max v w) := ∀ e : O, G ⧸ (D (Γ.src e.1) ⊔ D (Γ.tgt e.1))

/-- Canonical quotient map `G ⧸ D (Γ.src e) →+ G ⧸ (D (Γ.src e) ⊔ D (Γ.tgt e))`. -/
def dilatedEdgeQuotLeft (e : Γ.E) :
    G ⧸ D (Γ.src e) →+ G ⧸ (D (Γ.src e) ⊔ D (Γ.tgt e)) :=
  QuotientAddGroup.map (D (Γ.src e)) (D (Γ.src e) ⊔ D (Γ.tgt e)) (AddMonoidHom.id G) le_sup_left

/-- Evaluation of `dilatedEdgeQuotLeft` on a coset `QuotientAddGroup.mk g`. -/
@[simp, grind =]
theorem dilatedEdgeQuotLeft_mk (e : Γ.E) (g : G) :
    dilatedEdgeQuotLeft Γ D e (QuotientAddGroup.mk g) = QuotientAddGroup.mk g := by rfl

/-- Canonical quotient map `G ⧸ D (Γ.tgt e) →+ G ⧸ (D (Γ.src e) ⊔ D (Γ.tgt e))`. -/
def dilatedEdgeQuotRight (e : Γ.E) :
    G ⧸ D (Γ.tgt e) →+ G ⧸ (D (Γ.src e) ⊔ D (Γ.tgt e)) :=
  QuotientAddGroup.map (D (Γ.tgt e)) (D (Γ.src e) ⊔ D (Γ.tgt e)) (AddMonoidHom.id G) le_sup_right

/-- Evaluation of `dilatedEdgeQuotRight` on a coset `QuotientAddGroup.mk g`. -/
@[simp, grind =]
theorem dilatedEdgeQuotRight_mk (e : Γ.E) (g : G) :
    dilatedEdgeQuotRight Γ D e (QuotientAddGroup.mk g) = QuotientAddGroup.mk g := by rfl

/-- Dual source homomorphism `DilatedC0 Γ D →+ DilatedC1 Γ O D`. -/
def dilatedSrcDual : DilatedC0 Γ D →+ DilatedC1 Γ O D where
  toFun f e := dilatedEdgeQuotLeft Γ D e.1 (f (Γ.src e.1))
  map_zero' := by ext e; simp
  map_add' f₁ f₂ := by ext e; simp

/-- Evaluation of `dilatedSrcDual` at `e : O`. -/
@[simp, grind =]
theorem dilatedSrcDual_apply (f : DilatedC0 Γ D) (e : O) :
    dilatedSrcDual Γ O D f e = dilatedEdgeQuotLeft Γ D e.1 (f (Γ.src e.1)) := by rfl

/-- Dual target homomorphism `DilatedC0 Γ D →+ DilatedC1 Γ O D`. -/
def dilatedTgtDual : DilatedC0 Γ D →+ DilatedC1 Γ O D where
  toFun f e := dilatedEdgeQuotRight Γ D e.1 (f (Γ.tgt e.1))
  map_zero' := by ext e; simp
  map_add' f₁ f₂ := by ext e; simp

/-- Evaluation of `dilatedTgtDual` at `e : O`. -/
@[simp, grind =]
theorem dilatedTgtDual_apply (f : DilatedC0 Γ D) (e : O) :
    dilatedTgtDual Γ O D f e = dilatedEdgeQuotRight Γ D e.1 (f (Γ.tgt e.1)) := by rfl

/-- The dilated coboundary homomorphism `d_D = dilatedTgtDual - dilatedSrcDual`. -/
def dilatedCoboundary : DilatedC0 Γ D →+ DilatedC1 Γ O D :=
  dilatedTgtDual Γ O D - dilatedSrcDual Γ O D

/-- Evaluation of `dilatedCoboundary` at `e : O`. -/
@[simp, grind =]
theorem dilatedCoboundary_apply (f : DilatedC0 Γ D) (e : O) :
    dilatedCoboundary Γ O D f e =
      dilatedEdgeQuotRight Γ D e.1 (f (Γ.tgt e.1)) -
        dilatedEdgeQuotLeft Γ D e.1 (f (Γ.src e.1)) := by rfl

/-- Evaluation of `dilatedCoboundary` on a lifted `0`-cochain `fun v ↦ mk (φ v)`. -/
theorem dilatedCoboundary_mk (φ : Γ.V → G) (e : O) :
    dilatedCoboundary Γ O D (fun v ↦ QuotientAddGroup.mk (φ v)) e =
      QuotientAddGroup.mk (φ (Γ.tgt e.1) - φ (Γ.src e.1)) := by
  rw [dilatedCoboundary_apply, dilatedEdgeQuotRight_mk, dilatedEdgeQuotLeft_mk]; rfl

/-- First dilated cohomology group
`H^1(Γ, O, D) = DilatedC1 Γ O D ⧸ (dilatedCoboundary Γ O D).range`. -/
abbrev DilatedH1 : Type (max v w) :=
  DilatedC1 Γ O D ⧸ (dilatedCoboundary Γ O D).range

/-- Canonical quotient homomorphism `DilatedC1 Γ O D →+ DilatedH1 Γ O D`. -/
def dilatedH1Mk : DilatedC1 Γ O D →+ DilatedH1 Γ O D :=
  QuotientAddGroup.mk' (dilatedCoboundary Γ O D).range

/-- Equality criterion in `DilatedH1 Γ O D`. -/
theorem dilatedH1Mk_eq_iff (c₁ c₂ : DilatedC1 Γ O D) :
    dilatedH1Mk Γ O D c₁ = dilatedH1Mk Γ O D c₂ ↔
      ∃ f : DilatedC0 Γ D, dilatedCoboundary Γ O D f = c₂ - c₁ := by
  change QuotientAddGroup.mk c₁ = QuotientAddGroup.mk c₂ ↔ _
  rw [QuotientAddGroup.eq, AddMonoidHom.mem_range, neg_add_eq_sub]

end DilatedCohomology

section FreeSpecialization

variable (Γ : SerreGraph.{u, v}) (O : Set Γ.E) (G : Type w) [AddCommGroup G]

/-- Standard simplicial coboundary `(Γ.V → G) →+ (O → G)`. -/
def simplicialCoboundary : (Γ.V → G) →+ (O → G) where
  toFun φ e := φ (Γ.tgt e.1) - φ (Γ.src e.1)
  map_zero' := by ext e; simp
  map_add' φ₁ φ₂ := by ext e; simp [add_sub_add_comm]

/-- Evaluation of `simplicialCoboundary` at `e : O`. -/
@[simp, grind =]
theorem simplicialCoboundary_apply (φ : Γ.V → G) (e : O) :
    simplicialCoboundary Γ O G φ e = φ (Γ.tgt e.1) - φ (Γ.src e.1) := by rfl

private def dilatedC0BotEquiv :
    DilatedC0 Γ (fun _ : Γ.V ↦ (⊥ : AddSubgroup G)) ≃+ (Γ.V → G) where
  toFun f v := QuotientAddGroup.quotientBot (f v)
  invFun φ v := QuotientAddGroup.mk (φ v)
  left_inv f := by ext v; exact QuotientAddGroup.quotientBot.symm_apply_apply (f v)
  right_inv _ := rfl
  map_add' _ _ := by ext v; exact map_add QuotientAddGroup.quotientBot _ _

private def quotientBotSupEquiv :
    G ⧸ ((⊥ : AddSubgroup G) ⊔ ⊥) ≃+ G where
  toFun := QuotientAddGroup.lift ((⊥ : AddSubgroup G) ⊔ ⊥) (AddMonoidHom.id G) (by
    intro g hg; rw [bot_sup_eq, AddSubgroup.mem_bot] at hg; exact hg)
  invFun g := QuotientAddGroup.mk g
  left_inv x := by induction x using QuotientAddGroup.induction_on with | H g => rfl
  right_inv _ := rfl
  map_add' x₁ x₂ := map_add _ x₁ x₂

private def dilatedC1BotEquiv :
    DilatedC1 Γ O (fun _ : Γ.V ↦ (⊥ : AddSubgroup G)) ≃+ (O → G) where
  toFun c e := quotientBotSupEquiv G (c e)
  invFun η e := QuotientAddGroup.mk (η e)
  left_inv c := by ext e; exact (quotientBotSupEquiv G).symm_apply_apply (c e)
  right_inv _ := rfl
  map_add' _ _ := by ext e; exact map_add (quotientBotSupEquiv G) _ _

private lemma dilatedC1BotEquiv_coboundary
    (f : DilatedC0 Γ (fun _ : Γ.V ↦ (⊥ : AddSubgroup G))) :
    dilatedC1BotEquiv Γ O G (dilatedCoboundary Γ O (fun _ ↦ ⊥) f) =
      simplicialCoboundary Γ O G (dilatedC0BotEquiv Γ G f) := by
  have hf : f = fun v ↦ QuotientAddGroup.mk (dilatedC0BotEquiv Γ G f v) :=
    ((dilatedC0BotEquiv Γ G).symm_apply_apply f).symm
  ext e
  change quotientBotSupEquiv G (dilatedCoboundary Γ O (fun _ ↦ ⊥) f e) = _
  rw [hf, dilatedCoboundary_mk]; rfl

/-- For the trivial dilation datum `D = fun _ ↦ ⊥`, `DilatedH1 Γ O D` is additively isomorphic
to standard simplicial cohomology `(O → G) ⧸ (simplicialCoboundary Γ O G).range`. -/
def dilatedH1BotEquiv :
    DilatedH1 Γ O (fun _ : Γ.V ↦ (⊥ : AddSubgroup G)) ≃+
      ((O → G) ⧸ (simplicialCoboundary Γ O G).range) where
  toFun := QuotientAddGroup.lift (dilatedCoboundary Γ O (fun _ ↦ ⊥)).range
    ((QuotientAddGroup.mk' (simplicialCoboundary Γ O G).range).comp
      (dilatedC1BotEquiv Γ O G).toAddMonoidHom)
    (by
      rintro _ ⟨f, rfl⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        dilatedC1BotEquiv_coboundary, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨dilatedC0BotEquiv Γ G f, rfl⟩)
  invFun := QuotientAddGroup.lift (simplicialCoboundary Γ O G).range
    ((dilatedH1Mk Γ O (fun _ ↦ ⊥)).comp (dilatedC1BotEquiv Γ O G).symm.toAddMonoidHom)
    (by
      rintro _ ⟨φ, rfl⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      change QuotientAddGroup.mk
        ((dilatedC1BotEquiv Γ O G).symm ((simplicialCoboundary Γ O G) φ)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨(dilatedC0BotEquiv Γ G).symm φ, ?_⟩
      apply (dilatedC1BotEquiv Γ O G).injective
      rw [dilatedC1BotEquiv_coboundary, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H c =>
      change dilatedH1Mk Γ O (fun _ ↦ ⊥)
        ((dilatedC1BotEquiv Γ O G).symm (dilatedC1BotEquiv Γ O G c)) = QuotientAddGroup.mk c
      rw [(dilatedC1BotEquiv Γ O G).symm_apply_apply]; rfl
  right_inv y := by
    induction y using QuotientAddGroup.induction_on with
    | H η =>
      change QuotientAddGroup.mk
        (dilatedC1BotEquiv Γ O G ((dilatedC1BotEquiv Γ O G).symm η)) = QuotientAddGroup.mk η
      rw [(dilatedC1BotEquiv Γ O G).apply_symm_apply]
  map_add' x₁ x₂ := by
    induction x₁ using QuotientAddGroup.induction_on with
    | H c₁ =>
      induction x₂ using QuotientAddGroup.induction_on with
      | H c₂ =>
        change QuotientAddGroup.mk (dilatedC1BotEquiv Γ O G (c₁ + c₂)) =
          QuotientAddGroup.mk (dilatedC1BotEquiv Γ O G c₁) +
            QuotientAddGroup.mk (dilatedC1BotEquiv Γ O G c₂)
        rw [map_add, QuotientAddGroup.mk_add]

end FreeSpecialization

/-! ### Explicit dilated voltage cover construction -/

section DilatedVoltageCover

variable (Γ : SerreGraph.{u, v}) {O : Set Γ.E} (hO : Γ.IsOrientation O)
  {G : Type w} [AddCommGroup G] (D : Γ.V → AddSubgroup G) (η : O → G)

/-- The explicit dilated voltage covering Serre graph attached to an orientation `hO`,
dilation datum `D : Γ.V → AddSubgroup G`, and raw edge lifts `η : O → G`. -/
@[expose] def dilatedVoltageGraph : SerreGraph.{max u w, max v w} :=
  let _ := hO
  { V := Σ v : Γ.V, G ⧸ D v
    E := O × G × Bool
    src d :=
      if d.2.2 then ⟨Γ.src d.1.1, QuotientAddGroup.mk d.2.1⟩
      else ⟨Γ.tgt d.1.1, QuotientAddGroup.mk (d.2.1 + η d.1)⟩
    rev d := (d.1, d.2.1, !d.2.2)
    rev_rev d := by rcases d with ⟨e, g, b⟩; cases b <;> rfl
    rev_ne d h := by
      rcases d with ⟨e, g, b⟩
      have hb := congrArg (fun x : O × G × Bool ↦ x.2.2) h
      cases b <;> simp at hb }

/-- Finite vertex instance on `dilatedVoltageGraph Γ hO D η`. -/
instance instFiniteDilatedVoltageGraphV [Finite Γ.V] [Finite G] :
    Finite (dilatedVoltageGraph Γ hO D η).V :=
  inferInstanceAs (Finite (Σ v : Γ.V, G ⧸ D v))

/-- Finite dart instance on `dilatedVoltageGraph Γ hO D η`. -/
instance instFiniteDilatedVoltageGraphE [Finite Γ.E] [Finite G] :
    Finite (dilatedVoltageGraph Γ hO D η).E :=
  inferInstanceAs (Finite (O × G × Bool))

/-- Source of a forward dart `(e, g, true)` in `dilatedVoltageGraph Γ hO D η`. -/
@[simp, grind =]
theorem dilatedVoltageGraph_src_true (e : O) (g : G) :
    (dilatedVoltageGraph Γ hO D η).src ((e, g, true) : (dilatedVoltageGraph Γ hO D η).E) =
      (⟨Γ.src e.1, QuotientAddGroup.mk g⟩ : (dilatedVoltageGraph Γ hO D η).V) := rfl

/-- Source of a reverse dart `(e, g, false)` in `dilatedVoltageGraph Γ hO D η`. -/
@[simp, grind =]
theorem dilatedVoltageGraph_src_false (e : O) (g : G) :
    (dilatedVoltageGraph Γ hO D η).src ((e, g, false) : (dilatedVoltageGraph Γ hO D η).E) =
      (⟨Γ.tgt e.1, QuotientAddGroup.mk (g + η e)⟩ : (dilatedVoltageGraph Γ hO D η).V) := rfl

/-- Reversal of a dart `(e, g, b)` in `dilatedVoltageGraph Γ hO D η`. -/
@[simp, grind =]
theorem dilatedVoltageGraph_rev (e : O) (g : G) (b : Bool) :
    (dilatedVoltageGraph Γ hO D η).rev ((e, g, b) : (dilatedVoltageGraph Γ hO D η).E) =
      ((e, g, !b) : (dilatedVoltageGraph Γ hO D η).E) := rfl

/-- Target of a forward dart `(e, g, true)` in `dilatedVoltageGraph Γ hO D η`. -/
@[simp, grind =]
theorem dilatedVoltageGraph_tgt_true (e : O) (g : G) :
    (dilatedVoltageGraph Γ hO D η).tgt ((e, g, true) : (dilatedVoltageGraph Γ hO D η).E) =
      (⟨Γ.tgt e.1, QuotientAddGroup.mk (g + η e)⟩ : (dilatedVoltageGraph Γ hO D η).V) := rfl

/-- Target of a reverse dart `(e, g, false)` in `dilatedVoltageGraph Γ hO D η`. -/
@[simp, grind =]
theorem dilatedVoltageGraph_tgt_false (e : O) (g : G) :
    (dilatedVoltageGraph Γ hO D η).tgt ((e, g, false) : (dilatedVoltageGraph Γ hO D η).E) =
      (⟨Γ.src e.1, QuotientAddGroup.mk g⟩ : (dilatedVoltageGraph Γ hO D η).V) := rfl

/-- Canonical covering projection `dilatedVoltageGraph Γ hO D η → Γ`. -/
@[expose] def dilatedVoltageProj : (dilatedVoltageGraph Γ hO D η).Hom Γ where
  mapV v' := v'.1
  mapE d := if d.2.2 then d.1.1 else Γ.rev d.1.1
  map_src d := by
    rcases d with ⟨e, g, b⟩; cases b
    · exact Γ.src_rev e.1
    · rfl
  map_rev d := by
    rcases d with ⟨e, g, b⟩; cases b
    · exact (Γ.rev_rev e.1).symm
    · rfl

/-- Action of `dilatedVoltageProj` on vertices. -/
@[simp, grind =]
theorem dilatedVoltageProj_mapV (v : Γ.V) (x : G ⧸ D v) :
    (dilatedVoltageProj Γ hO D η).mapV (⟨v, x⟩ : (dilatedVoltageGraph Γ hO D η).V) = v := rfl

/-- Action of `dilatedVoltageProj` on forward darts. -/
@[simp, grind =]
theorem dilatedVoltageProj_mapE_true (e : O) (g : G) :
    (dilatedVoltageProj Γ hO D η).mapE ((e, g, true) : (dilatedVoltageGraph Γ hO D η).E) =
      e.1 := rfl

/-- Action of `dilatedVoltageProj` on reverse darts. -/
@[simp, grind =]
theorem dilatedVoltageProj_mapE_false (e : O) (g : G) :
    (dilatedVoltageProj Γ hO D η).mapE ((e, g, false) : (dilatedVoltageGraph Γ hO D η).E) =
      Γ.rev e.1 := rfl

/-- Local degree `Nat.card (D v)` at a vertex over `v` in `dilatedVoltageGraph Γ hO D η`. -/
noncomputable def dilatedVoltageDeg (v' : (dilatedVoltageGraph Γ hO D η).V) : ℕ :=
  Nat.card (D v'.1)

/-- Evaluation of `dilatedVoltageDeg` on a vertex `⟨v, x⟩`. -/
@[simp, grind =]
theorem dilatedVoltageDeg_apply (v : Γ.V) (x : G ⧸ D v) :
    dilatedVoltageDeg Γ hO D η ⟨v, x⟩ = Nat.card (D v) := by rfl

private def dilatedVoltageAut (m : Multiplicative G) :
    (dilatedVoltageGraph Γ hO D η).Aut where
  equivV := Equiv.sigmaCongrRight fun _ ↦
    Equiv.addLeft (QuotientAddGroup.mk (Multiplicative.toAdd m))
  equivE := Equiv.prodCongrRight fun _ ↦ Equiv.prodCongrLeft fun _ ↦
    Equiv.addLeft (Multiplicative.toAdd m)
  map_src d := by
    rcases d with ⟨e, g, b⟩
    cases b
    · change (⟨Γ.tgt e.1, QuotientAddGroup.mk ((Multiplicative.toAdd m + g) + η e)⟩ :
          (dilatedVoltageGraph Γ hO D η).V) =
        ⟨Γ.tgt e.1, QuotientAddGroup.mk (Multiplicative.toAdd m) +
          QuotientAddGroup.mk (g + η e)⟩
      rw [add_assoc, QuotientAddGroup.mk_add]
    · change (⟨Γ.src e.1, QuotientAddGroup.mk (Multiplicative.toAdd m + g)⟩ :
          (dilatedVoltageGraph Γ hO D η).V) =
        ⟨Γ.src e.1, QuotientAddGroup.mk (Multiplicative.toAdd m) + QuotientAddGroup.mk g⟩
      rw [QuotientAddGroup.mk_add]
  map_rev d := by rcases d with ⟨e, g, b⟩; cases b <;> rfl

/-- Deck transformation action `Multiplicative G →* (dilatedVoltageGraph Γ hO D η).Aut`. -/
def dilatedVoltageAction : Multiplicative G →* (dilatedVoltageGraph Γ hO D η).Aut where
  toFun := dilatedVoltageAut Γ hO D η
  map_one' := by
    apply TauCeti.SerreGraph.Iso.ext
    · intro ⟨v, x⟩
      change (⟨v, QuotientAddGroup.mk (0 : G) + x⟩ : (dilatedVoltageGraph Γ hO D η).V) = ⟨v, x⟩
      rw [QuotientAddGroup.mk_zero, zero_add]
    · intro ⟨e, g, b⟩
      change ((e, (0 : G) + g, b) : (dilatedVoltageGraph Γ hO D η).E) = (e, g, b)
      rw [zero_add]
  map_mul' m₁ m₂ := by
    apply TauCeti.SerreGraph.Iso.ext
    · intro ⟨v, x⟩
      change (⟨v, QuotientAddGroup.mk (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) + x⟩ :
          (dilatedVoltageGraph Γ hO D η).V) =
        ⟨v, QuotientAddGroup.mk (Multiplicative.toAdd m₁) +
          (QuotientAddGroup.mk (Multiplicative.toAdd m₂) + x)⟩
      rw [QuotientAddGroup.mk_add, add_assoc]
    · intro ⟨e, g, b⟩
      change ((e, (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) + g, b) :
          (dilatedVoltageGraph Γ hO D η).E) =
        (e, Multiplicative.toAdd m₁ + (Multiplicative.toAdd m₂ + g), b)
      rw [add_assoc]

/-- Action of `dilatedVoltageAction` on vertices. -/
@[simp, grind =]
theorem dilatedVoltageAction_smul_vertex (m : Multiplicative G) (v : Γ.V) (x : G ⧸ D v) :
    @HSMul.hSMul _ (dilatedVoltageGraph Γ hO D η).V (dilatedVoltageGraph Γ hO D η).V _
      (dilatedVoltageAction Γ hO D η m) ⟨v, x⟩ =
      (⟨v, QuotientAddGroup.mk (Multiplicative.toAdd m) + x⟩ :
        (dilatedVoltageGraph Γ hO D η).V) := by rfl

/-- Action of `dilatedVoltageAction` on darts. -/
@[simp, grind =]
theorem dilatedVoltageAction_smul_dart (m : Multiplicative G) (e : O) (g : G) (b : Bool) :
    @HSMul.hSMul _ (dilatedVoltageGraph Γ hO D η).E (dilatedVoltageGraph Γ hO D η).E _
      (dilatedVoltageAction Γ hO D η m) (e, g, b) =
      ((e, Multiplicative.toAdd m + g, b) : (dilatedVoltageGraph Γ hO D η).E) := by rfl

private noncomputable def dilatedVoltageLocalDartEquivPos
    (v : Γ.V) (x : G ⧸ D v) (h : Γ.E) (hv : Γ.src h = v) (hhO : h ∈ O) :
    D v ≃ {h' : (dilatedVoltageGraph Γ hO D η).E //
      (dilatedVoltageGraph Γ hO D η).src h' = ⟨v, x⟩ ∧
        (dilatedVoltageProj Γ hO D η).mapE h' = h} := by
  subst hv
  let g₀ : G := Quotient.out x
  have hg₀ : QuotientAddGroup.mk g₀ = x := Quotient.out_eq' x
  refine
    { toFun := fun d ↦
        ⟨(⟨h, hhO⟩, g₀ + d.1, true), by
           rw [dilatedVoltageGraph_src_true]
           have hmk : QuotientAddGroup.mk (g₀ + d.1) = x := by
             rw [QuotientAddGroup.mk_add, hg₀, (QuotientAddGroup.eq_zero_iff d.1).mpr d.2,
               add_zero]
           exact congrArg (fun y : G ⧸ D (Γ.src h) ↦
             (⟨Γ.src h, y⟩ : (dilatedVoltageGraph Γ hO D η).V)) hmk, rfl⟩
      invFun := fun ⟨⟨e, g', b⟩, hsrc, hmap⟩ ↦
        ⟨g' - g₀, by
          cases b
          · rw [dilatedVoltageProj_mapE_false] at hmap
            have hrevO : Γ.rev h ∈ O := by rw [← hmap, Γ.rev_rev]; exact e.2
            exact False.elim (hO.rev_notMem_of_mem Γ h hhO hrevO)
          · rw [dilatedVoltageProj_mapE_true] at hmap
            have he : e = ⟨h, hhO⟩ := Subtype.ext hmap; subst he
            rw [dilatedVoltageGraph_src_true] at hsrc
            have hx : x = QuotientAddGroup.mk g' :=
              (eq_of_heq (Sigma.mk.inj_iff.mp hsrc).2).symm
            rw [← hg₀, QuotientAddGroup.eq, neg_add_eq_sub] at hx; exact hx⟩
      left_inv := fun d ↦ Subtype.ext (add_sub_cancel_left g₀ d.1)
      right_inv := fun ⟨⟨e, g', b⟩, _, hmap⟩ ↦ by
        cases b
        · rw [dilatedVoltageProj_mapE_false] at hmap
          have hrevO : Γ.rev h ∈ O := by rw [← hmap, Γ.rev_rev]; exact e.2
          exact False.elim (hO.rev_notMem_of_mem Γ h hhO hrevO)
        · rw [dilatedVoltageProj_mapE_true] at hmap
          have he : e = ⟨h, hhO⟩ := Subtype.ext hmap; subst he
          exact Subtype.ext (Prod.ext rfl (Prod.ext (add_sub_cancel g₀ g') rfl)) }

private noncomputable def dilatedVoltageLocalDartEquivNeg
    (v : Γ.V) (x : G ⧸ D v) (h : Γ.E) (hv : Γ.src h = v) (hhO : h ∉ O) :
    D v ≃ {h' : (dilatedVoltageGraph Γ hO D η).E //
      (dilatedVoltageGraph Γ hO D η).src h' = ⟨v, x⟩ ∧
        (dilatedVoltageProj Γ hO D η).mapE h' = h} := by
  have hrO : Γ.rev h ∈ O := (hO.mem_rev_iff Γ h).mpr hhO
  let e₀ : O := ⟨Γ.rev h, hrO⟩
  have htgt : Γ.tgt e₀.1 = v := (Γ.tgt_rev h).trans hv
  let g₀ : G := Quotient.out x
  have hg₀ : QuotientAddGroup.mk g₀ = x := Quotient.out_eq' x
  refine
    { toFun := fun d ↦
        ⟨(e₀, g₀ - η e₀ + d.1, false), by
           rw [dilatedVoltageGraph_src_false]
           have hsum : g₀ - η e₀ + d.1 + η e₀ = g₀ + d.1 := by abel
           have hmk : (QuotientAddGroup.mk (g₀ - η e₀ + d.1 + η e₀) : G ⧸ D v) = x := by
             rw [hsum, QuotientAddGroup.mk_add, hg₀, (QuotientAddGroup.eq_zero_iff d.1).mpr d.2,
               add_zero]
           refine Sigma.ext htgt ?_
           rw [← hmk]
           cases htgt; rfl,
         by rw [dilatedVoltageProj_mapE_false]; exact Γ.rev_rev h⟩
      invFun := fun ⟨⟨e, g', b⟩, hsrc, hmap⟩ ↦
        ⟨g' + η e₀ - g₀, by
          cases b
          · rw [dilatedVoltageProj_mapE_false] at hmap
            have he : e = e₀ := Subtype.ext (by rw [← Γ.rev_rev e.1, hmap]); subst he
            rw [dilatedVoltageGraph_src_false] at hsrc
            have hx : x = (QuotientAddGroup.mk (g' + η e₀) : G ⧸ D v) := by
              have h2 := (Sigma.mk.inj_iff.mp hsrc).2
              cases htgt
              exact (eq_of_heq h2).symm
            rw [← hg₀, QuotientAddGroup.eq, neg_add_eq_sub] at hx; exact hx
          · rw [dilatedVoltageProj_mapE_true] at hmap
            exact False.elim (hhO (hmap ▸ e.2))⟩
      left_inv := fun d ↦ Subtype.ext (by change g₀ - η e₀ + d.1 + η e₀ - g₀ = d.1; abel)
      right_inv := fun ⟨⟨e, g', b⟩, _, hmap⟩ ↦ by
        cases b
        · rw [dilatedVoltageProj_mapE_false] at hmap
          have he : e = e₀ := Subtype.ext (by rw [← Γ.rev_rev e.1, hmap]); subst he
          exact Subtype.ext (Prod.ext rfl (Prod.ext (by dsimp; abel) rfl))
        · rw [dilatedVoltageProj_mapE_true] at hmap
          exact False.elim (hhO (hmap ▸ e.2)) }

/-- The dilated voltage projection `dilatedVoltageProj Γ hO D η` is a harmonic `G`-cover with
local degrees `dilatedVoltageDeg Γ hO D η` and deck action `dilatedVoltageAction Γ hO D η`. -/
theorem isHarmonicCover_dilatedVoltageProj [Finite Γ.V] [Finite Γ.E] [Finite G] :
    IsHarmonicCover (dilatedVoltageProj Γ hO D η) (dilatedVoltageDeg Γ hO D η)
      (dilatedVoltageAction Γ hO D η) where
  harmonic :=
    { pos_deg := fun _ ↦ Nat.card_pos
      local_balancing := fun ⟨v, x⟩ h hv ↦ by
        by_cases hhO : h ∈ O
        · exact (Nat.card_congr (dilatedVoltageLocalDartEquivPos Γ hO D η v x h hv hhO)).symm
        · exact (Nat.card_congr (dilatedVoltageLocalDartEquivNeg Γ hO D η v x h hv hhO)).symm }
  globalDeg := fun v ↦ by
    have hfin : {v' : (dilatedVoltageGraph Γ hO D η).V |
        (dilatedVoltageProj Γ hO D η).mapV v' = v}.Finite := Set.toFinite _
    let _ : Fintype {v' : (dilatedVoltageGraph Γ hO D η).V |
        (dilatedVoltageProj Γ hO D η).mapV v' = v} := Fintype.ofFinite _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hcongr : ∑ v' ∈ hfin.toFinset, dilatedVoltageDeg Γ hO D η v' =
        ∑ _ ∈ hfin.toFinset, Nat.card (D v) :=
      Finset.sum_congr rfl fun ⟨u, x⟩ hu ↦ by
        have huv : u = v := hfin.mem_toFinset.mp hu; subst huv; rfl
    rw [hcongr, Finset.sum_const, smul_eq_mul, Set.Finite.card_toFinset,
      ← Nat.card_eq_fintype_card]
    have hfib : Nat.card ({v' : (dilatedVoltageGraph Γ hO D η).V |
        (dilatedVoltageProj Γ hO D η).mapV v' = v} : Set _) = Nat.card (G ⧸ D v) :=
      Nat.card_congr
        { toFun := fun ⟨⟨u, x⟩, hu⟩ ↦ (hu : u = v) ▸ x
          invFun := fun x ↦ ⟨⟨v, x⟩, rfl⟩
          left_inv := fun ⟨⟨u, x⟩, hu⟩ ↦ by have huv : u = v := hu; subst huv; rfl
          right_inv := fun _ ↦ rfl }
    rw [hfib, mul_comm, ← AddSubgroup.index_eq_card, (D v).card_mul_index,
      Nat.card_congr Multiplicative.toAdd]
  equivariantV := fun _ ⟨_, _⟩ ↦ rfl
  equivariantE := fun _ ⟨_, _, b⟩ ↦ by cases b <;> rfl
  equivariantDeg := fun _ _ ↦ rfl
  transitiveV := fun v ⟨⟨u₁, x₁⟩, hu₁⟩ ⟨⟨u₂, x₂⟩, hu₂⟩ ↦ by
    have h₁ : u₁ = v := hu₁; have h₂ : u₂ = v := hu₂; subst u₁; subst u₂
    refine ⟨Multiplicative.ofAdd (Quotient.out x₂ - Quotient.out x₁), ?_⟩
    rw [dilatedVoltageAction_smul_vertex, toAdd_ofAdd]
    have hx : (QuotientAddGroup.mk (Quotient.out x₂ - Quotient.out x₁) : G ⧸ D v) + x₁ = x₂ := by
      nth_rw 2 [← Quotient.out_eq' x₁]
      rw [← QuotientAddGroup.mk_add, sub_add_cancel]; exact Quotient.out_eq' x₂
    exact congrArg (fun y : G ⧸ D v ↦ (⟨v, y⟩ : (dilatedVoltageGraph Γ hO D η).V)) hx
  freeTransitiveE := fun _ e₁' e₂' ↦ by
    let Γ' := dilatedVoltageGraph Γ hO D η
    obtain ⟨d₁, hd₁⟩ := Γ'.edge_surjective e₁'.1
    obtain ⟨d₂, hd₂⟩ := Γ'.edge_surjective e₂'.1
    have h1 := e₁'.2; rw [← hd₁, Hom.toEdge_edge] at h1
    have h2 := e₂'.2; rw [← hd₂, Hom.toEdge_edge] at h2
    rcases d₁ with ⟨e₁, g₁, b₁⟩
    rcases d₂ with ⟨e₂, g₂, b₂⟩
    have heq_edge : Γ.edge e₁.1 = Γ.edge e₂.1 := by
      have hk1 : Γ.edge ((dilatedVoltageProj Γ hO D η).mapE
          ((e₁, g₁, b₁) : Γ'.E)) = Γ.edge e₁.1 := by
        cases b₁ <;> simp [Γ.edge_rev]
      have hk2 : Γ.edge ((dilatedVoltageProj Γ hO D η).mapE
          ((e₂, g₂, b₂) : Γ'.E)) = Γ.edge e₂.1 := by
        cases b₂ <;> simp [Γ.edge_rev]
      rw [hk1] at h1; rw [hk2] at h2; exact h1.trans h2.symm
    have he12 : e₁ = e₂ :=
      Subtype.ext ((PaperLib.SerreGraph.IsOrientation.edge_bijOn hO).injOn e₁.2 e₂.2 heq_edge)
    subst he12
    let d₁₀ : Γ'.E := (e₁, g₁, b₁)
    let d₂₀ : Γ'.E := (e₁, g₂, b₂)
    let d₂₁ : Γ'.E := (e₁, g₂, b₁)
    have hd₁₀ : Γ'.edge d₁₀ = e₁'.1 := hd₁
    have hd₂₀ : Γ'.edge d₂₀ = e₂'.1 := hd₂
    have hex : smulEdge (dilatedVoltageAction Γ hO D η (Multiplicative.ofAdd (g₂ - g₁))) e₁'.1 =
        e₂'.1 := by
      rw [← hd₁₀, ← hd₂₀, smulEdge_edge]
      have hact : dilatedVoltageAction Γ hO D η (Multiplicative.ofAdd (g₂ - g₁)) • d₁₀ = d₂₁ := by
        dsimp only [d₁₀, d₂₁]
        rw [dilatedVoltageAction_smul_dart, toAdd_ofAdd, sub_add_cancel]
      rw [hact]
      dsimp only [d₂₁, d₂₀]
      cases b₁ <;> cases b₂
      · rfl
      · exact Γ'.edge_rev ((e₁, g₂, true) : Γ'.E)
      · exact (Γ'.edge_rev ((e₁, g₂, true) : Γ'.E)).symm
      · rfl
    refine ⟨Multiplicative.ofAdd (g₂ - g₁), hex, fun m hm ↦ ?_⟩
    have hsame : smulEdge (dilatedVoltageAction Γ hO D η m) (Γ'.edge d₁₀) = Γ'.edge d₂₁ := by
      rw [hd₁₀, hm, ← hex, ← hd₁₀, smulEdge_edge]
      have hact : dilatedVoltageAction Γ hO D η (Multiplicative.ofAdd (g₂ - g₁)) • d₁₀ = d₂₁ := by
        dsimp only [d₁₀, d₂₁]
        rw [dilatedVoltageAction_smul_dart, toAdd_ofAdd, sub_add_cancel]
      rw [hact]
    rw [smulEdge_edge, Γ'.edge_eq_iff] at hsame
    have hsmul_m : dilatedVoltageAction Γ hO D η m • d₁₀ =
        ((e₁, Multiplicative.toAdd m + g₁, b₁) : Γ'.E) := by
      dsimp only [d₁₀]; rw [dilatedVoltageAction_smul_dart]
    have hrev_d₂₁ : Γ'.rev d₂₁ = ((e₁, g₂, !b₁) : Γ'.E) := rfl
    rw [hsmul_m, hrev_d₂₁] at hsame
    rcases hsame with h1 | h2
    · exact Multiplicative.toAdd.injective (eq_sub_of_add_eq (congrArg (fun d ↦ d.2.1) h1))
    · have hb := congrArg (fun d : O × G × Bool ↦ d.2.2) h2
      cases b₁ <;> simp at hb

/-- The vertex dilation subgroup of `dilatedVoltageProj Γ hO D η` at `v` equals `D v`. -/
theorem dilationSubgroup_dilatedVoltageProj [Finite Γ.V] [Finite Γ.E] [Finite G] (v : Γ.V) :
    dilationSubgroup (dilatedVoltageProj Γ hO D η) (dilatedVoltageAction Γ hO D η) v = D v := by
  ext g
  have hmem := mem_dilationSubgroup_iff_of_mapV_eq
    (isHarmonicCover_dilatedVoltageProj Γ hO D η)
    (v' := (⟨v, 0⟩ : (dilatedVoltageGraph Γ hO D η).V)) (v := v) rfl g
  rw [hmem, dilatedVoltageAction_smul_vertex, toAdd_ofAdd, add_zero]
  refine ⟨fun h ↦ (QuotientAddGroup.eq_zero_iff g).mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2),
    fun hg ↦ by rw [(QuotientAddGroup.eq_zero_iff g).mpr hg]⟩

end DilatedVoltageCover

/-! ### Len--Ulirsch--Zakharov classification theorem -/

section LenUlirschZakharov

private def IsHarmonicCoverLiftSystem {Γ' : SerreGraph.{u₁, v₁}} {Γ : SerreGraph.{u, v}}
    {G : Type w} [AddCommGroup G] (p : Γ'.Hom Γ) (α : Multiplicative G →* Γ'.Aut)
    (O : Set Γ.E) (v₀ : Γ.V → Γ'.V) (e' : O → Γ'.E) (η : O → G) : Prop :=
  (∀ v : Γ.V, p.mapV (v₀ v) = v) ∧
  (∀ e : O, Γ'.src (e' e) = v₀ (Γ.src e.1) ∧ p.mapE (e' e) = e.1) ∧
  (∀ e : O, α (Multiplicative.ofAdd (η e)) • v₀ (Γ.tgt e.1) = Γ'.tgt (e' e))

private lemma exists_liftSystem {Γ' : SerreGraph.{u₁, v₁}} {Γ : SerreGraph.{u, v}}
    {G : Type w} [AddCommGroup G] [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : Multiplicative G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (O : Set Γ.E) :
    ∃ (v₀ : Γ.V → Γ'.V) (e' : O → Γ'.E) (η : O → G),
      IsHarmonicCoverLiftSystem p α O v₀ e' η := by
  classical
  let v₀ : Γ.V → Γ'.V := fun v ↦ Classical.choose (hcov.surjective_mapV v)
  have hv₀ : ∀ v : Γ.V, p.mapV (v₀ v) = v :=
    fun v ↦ Classical.choose_spec (hcov.surjective_mapV v)
  have hex_e : ∀ e : O, ∃ d' : Γ'.E, Γ'.src d' = v₀ (Γ.src e.1) ∧ p.mapE d' = e.1 := fun e ↦ by
    have hpos : 0 < Nat.card {d' : Γ'.E // Γ'.src d' = v₀ (Γ.src e.1) ∧ p.mapE d' = e.1} := by
      rw [hcov.harmonic.local_balancing (v₀ (Γ.src e.1)) e.1 (hv₀ (Γ.src e.1)).symm]
      exact hcov.harmonic.pos_deg _
    obtain ⟨⟨d', hd'⟩⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨d', hd'⟩
  let e' : O → Γ'.E := fun e ↦ Classical.choose (hex_e e)
  have he' : ∀ e : O, Γ'.src (e' e) = v₀ (Γ.src e.1) ∧ p.mapE (e' e) = e.1 :=
    fun e ↦ Classical.choose_spec (hex_e e)
  have hex_η : ∀ e : O, ∃ g : G,
      α (Multiplicative.ofAdd g) • v₀ (Γ.tgt e.1) = Γ'.tgt (e' e) := fun e ↦ by
    have htgt : p.mapV (Γ'.tgt (e' e)) = Γ.tgt e.1 := by rw [← p.map_tgt, (he' e).2]
    obtain ⟨m, hm⟩ := hcov.transitiveV (Γ.tgt e.1) ⟨v₀ (Γ.tgt e.1), hv₀ _⟩ ⟨Γ'.tgt (e' e), htgt⟩
    exact ⟨Multiplicative.toAdd m, by simpa using hm⟩
  exact ⟨v₀, e', fun e ↦ Classical.choose (hex_η e),
    hv₀, he', fun e ↦ Classical.choose_spec (hex_η e)⟩

private lemma dilatedH1Mk_eq_of_liftSystems {Γ' : SerreGraph.{u₁, v₁}} {Γ : SerreGraph.{u, v}}
    {G : Type w} [AddCommGroup G] [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : Multiplicative G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (O : Set Γ.E) {D : Γ.V → AddSubgroup G}
    (hD : dilationSubgroup p α = D)
    {v₀₁ v₀₂ : Γ.V → Γ'.V} {e'₁ e'₂ : O → Γ'.E} {η₁ η₂ : O → G}
    (h1 : IsHarmonicCoverLiftSystem p α O v₀₁ e'₁ η₁)
    (h2 : IsHarmonicCoverLiftSystem p α O v₀₂ e'₂ η₂) :
    dilatedH1Mk Γ O D (fun e ↦ QuotientAddGroup.mk (η₁ e)) =
      dilatedH1Mk Γ O D (fun e ↦ QuotientAddGroup.mk (η₂ e)) := by
  classical
  have hex_φ : ∀ v : Γ.V, ∃ g : G, α (Multiplicative.ofAdd g) • v₀₁ v = v₀₂ v := fun v ↦ by
    obtain ⟨m, hm⟩ := hcov.transitiveV v ⟨v₀₁ v, h1.1 v⟩ ⟨v₀₂ v, h2.1 v⟩
    exact ⟨Multiplicative.toAdd m, by simpa using hm⟩
  let φ : Γ.V → G := fun v ↦ Classical.choose (hex_φ v)
  have hφ : ∀ v : Γ.V, α (Multiplicative.ofAdd (φ v)) • v₀₁ v = v₀₂ v :=
    fun v ↦ Classical.choose_spec (hex_φ v)
  rw [dilatedH1Mk_eq_iff]
  refine ⟨fun v ↦ QuotientAddGroup.mk (-φ v), ?_⟩
  ext e
  rw [dilatedCoboundary_mk, Pi.sub_apply, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq]
  have htoEdge : Hom.toEdge p (Γ'.edge (e'₁ e)) = Hom.toEdge p (Γ'.edge (e'₂ e)) := by
    rw [Hom.toEdge_edge, Hom.toEdge_edge, (h1.2.1 e).2, (h2.2.1 e).2]
  obtain ⟨m, hm, _⟩ := hcov.freeTransitiveE (Hom.toEdge p (Γ'.edge (e'₁ e)))
    ⟨Γ'.edge (e'₁ e), rfl⟩ ⟨Γ'.edge (e'₂ e), htoEdge.symm⟩
  let ψ : G := Multiplicative.toAdd m
  have hψ_dart : α (Multiplicative.ofAdd ψ) • e'₁ e = e'₂ e := by
    rw [smulEdge_edge, Γ'.edge_eq_iff] at hm
    rcases hm with hd | hrev
    · exact hd
    · exfalso; have hp := congrArg p.mapE hrev
      rw [hcov.equivariantE, p.map_rev, (h1.2.1 e).2, (h2.2.1 e).2] at hp
      exact Γ.rev_ne e.1 hp.symm
  have hsrc_fix : α (Multiplicative.ofAdd (ψ - φ (Γ.src e.1))) • v₀₁ (Γ.src e.1) =
      v₀₁ (Γ.src e.1) := by
    have hs := congrArg Γ'.src hψ_dart
    rw [Aut.src_smul, (h1.2.1 e).1, (h2.2.1 e).1, ← hφ (Γ.src e.1)] at hs
    rw [sub_eq_add_neg, add_comm, ofAdd_add, map_mul, mul_smul, ofAdd_neg, map_inv,
      inv_smul_eq_iff]
    exact hs
  have htgt_fix :
      α (Multiplicative.ofAdd ((ψ + η₁ e) - (η₂ e + φ (Γ.tgt e.1)))) • v₀₁ (Γ.tgt e.1) =
        v₀₁ (Γ.tgt e.1) := by
    have ht := congrArg Γ'.tgt hψ_dart
    rw [Aut.tgt_smul, ← h1.2.2 e, ← h2.2.2 e, ← hφ (Γ.tgt e.1), ← mul_smul, ← map_mul,
      ← ofAdd_add, ← mul_smul, ← map_mul, ← ofAdd_add] at ht
    rw [sub_eq_add_neg, add_comm, ofAdd_add, map_mul, mul_smul, ofAdd_neg, map_inv,
      inv_smul_eq_iff]
    exact ht
  have hmem_src : ψ - φ (Γ.src e.1) ∈ D (Γ.src e.1) := by
    rw [← hD]; exact (mem_dilationSubgroup_iff_of_mapV_eq hcov (h1.1 (Γ.src e.1)) _).mpr hsrc_fix
  have hmem_tgt : (ψ + η₁ e) - (η₂ e + φ (Γ.tgt e.1)) ∈ D (Γ.tgt e.1) := by
    rw [← hD]; exact (mem_dilationSubgroup_iff_of_mapV_eq hcov (h1.1 (Γ.tgt e.1)) _).mpr htgt_fix
  have hgoal : -(-φ (Γ.tgt e.1) - -φ (Γ.src e.1)) + (η₂ e - η₁ e) =
      (ψ - φ (Γ.src e.1)) - ((ψ + η₁ e) - (η₂ e + φ (Γ.tgt e.1))) := by abel
  rw [hgoal]
  exact AddSubgroup.sub_mem _ (AddSubgroup.mem_sup_left hmem_src)
    (AddSubgroup.mem_sup_right hmem_tgt)

/-- The canonical cohomology class in `DilatedH1 Γ O D` associated to any abelian harmonic
`G`-cover `hcov : IsHarmonicCover p deg α` over `Γ` with `dilationSubgroup p α = D`. -/
noncomputable def IsHarmonicCover.dilatedClass {Γ' : SerreGraph.{u₁, v₁}} {Γ : SerreGraph.{u, v}}
    {G : Type w} [AddCommGroup G] [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : Multiplicative G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (O : Set Γ.E) {D : Γ.V → AddSubgroup G}
    (_hD : dilationSubgroup p α = D) : DilatedH1 Γ O D :=
  let sys := exists_liftSystem hcov O
  dilatedH1Mk Γ O D (fun e ↦ QuotientAddGroup.mk
    ((Classical.choose_spec (Classical.choose_spec sys)).choose e))

private lemma IsHarmonicCover.dilatedClass_eq_of_liftSystem {Γ' : SerreGraph.{u₁, v₁}}
    {Γ : SerreGraph.{u, v}} {G : Type w} [AddCommGroup G] [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : Multiplicative G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (O : Set Γ.E) {D : Γ.V → AddSubgroup G}
    (hD : dilationSubgroup p α = D) {v₀ : Γ.V → Γ'.V} {e' : O → Γ'.E} {η : O → G}
    (hsys : IsHarmonicCoverLiftSystem p α O v₀ e' η) :
    hcov.dilatedClass O hD = dilatedH1Mk Γ O D (fun e ↦ QuotientAddGroup.mk (η e)) :=
  dilatedH1Mk_eq_of_liftSystems hcov O hD
    (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (exists_liftSystem hcov O))))
    hsys

/-- The dilated cohomology class of `dilatedVoltageProj Γ hO D η` equals `[η]` in
`DilatedH1 Γ O D`. -/
theorem dilatedClass_dilatedVoltageProj (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) {G : Type w} [AddCommGroup G] [Finite G]
    (D : Γ.V → AddSubgroup G) (η : O → G) :
    (isHarmonicCover_dilatedVoltageProj Γ hO D η).dilatedClass O
        (funext fun v ↦ dilationSubgroup_dilatedVoltageProj Γ hO D η v) =
      dilatedH1Mk Γ O D (fun e ↦ QuotientAddGroup.mk (η e)) := by
  refine (isHarmonicCover_dilatedVoltageProj Γ hO D η).dilatedClass_eq_of_liftSystem O _
    (v₀ := fun v ↦ ⟨v, 0⟩) (e' := fun e ↦ (e, 0, true)) (η := η)
    ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩, fun e ↦ ?_⟩
  rw [dilatedVoltageAction_smul_vertex, toAdd_ofAdd, add_zero]
  dsimp only
  rw [dilatedVoltageGraph_tgt_true, zero_add]

/-- Isomorphic abelian harmonic `G`-covers over `Γ` determine the same class in
`DilatedH1 Γ O D`. -/
theorem IsHarmonicCover.dilatedClass_eq {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    {Γ : SerreGraph.{u, v}} {G : Type w} [AddCommGroup G] [Finite Γ₁.V] [Finite Γ₁.E]
    [Finite Γ₂.V] [Finite Γ₂.E] [Finite G] {p₁ : Γ₁.Hom Γ} {deg₁ : Γ₁.V → ℕ}
    {α₁ : Multiplicative G →* Γ₁.Aut} (h₁ : IsHarmonicCover p₁ deg₁ α₁) (O : Set Γ.E)
    {D : Γ.V → AddSubgroup G} (hD₁ : dilationSubgroup p₁ α₁ = D) {p₂ : Γ₂.Hom Γ}
    {deg₂ : Γ₂.V → ℕ} {α₂ : Multiplicative G →* Γ₂.Aut} (h₂ : IsHarmonicCover p₂ deg₂ α₂)
    (hD₂ : dilationSubgroup p₂ α₂ = D) (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) :
    h₁.dilatedClass O hD₁ = h₂.dilatedClass O hD₂ := by
  obtain ⟨v₀, e', η, hsys⟩ := exists_liftSystem h₁ O
  rw [h₁.dilatedClass_eq_of_liftSystem O hD₁ hsys]
  refine (h₂.dilatedClass_eq_of_liftSystem O hD₂
    (v₀ := fun v ↦ φ.toIso.equivV (v₀ v)) (e' := fun e ↦ φ.toIso.equivE (e' e)) (η := η)
    ⟨fun v ↦ by rw [φ.mapV_equivV, hsys.1 v],
     fun e ↦ ⟨by dsimp only; rw [φ.toIso.map_src, (hsys.2.1 e).1],
       by dsimp only; rw [φ.mapE_equivE, (hsys.2.1 e).2]⟩,
     fun e ↦ by dsimp only; rw [← φ.equivariantV, hsys.2.2 e, φ.toIso.map_tgt]⟩).symm

/-- **Reconstruction (Len--Ulirsch--Zakharov)**: every abelian harmonic `G`-cover
`(Γ', p, deg, α)` over `Γ` with `dilationSubgroup p α = D` is `G`-equivariantly isomorphic to
`dilatedVoltageGraph Γ hO D η` for a representative `η` of its dilated cohomology class. -/
theorem IsHarmonicCover.isoDilatedVoltage {Γ' : SerreGraph.{u₁, v₁}} {Γ : SerreGraph.{u, v}}
    {G : Type w} [AddCommGroup G] [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : Multiplicative G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    {D : Γ.V → AddSubgroup G} (hD : dilationSubgroup p α = D) :
    ∃ η : O → G,
      dilatedH1Mk Γ O D (fun e ↦ QuotientAddGroup.mk (η e)) = hcov.dilatedClass O hD ∧
      Nonempty (HarmonicCoverIso p α (dilatedVoltageProj Γ hO D η)
        (dilatedVoltageAction Γ hO D η)) := by
  obtain ⟨v₀, e', η, hsys⟩ := exists_liftSystem hcov O
  refine ⟨η, (hcov.dilatedClass_eq_of_liftSystem O hD hsys).symm, ?_⟩
  let liftV : (dilatedVoltageGraph Γ hO D η).V → Γ'.V := fun ⟨v, x⟩ ↦
    Quotient.liftOn' x (fun g ↦ α (Multiplicative.ofAdd g) • v₀ v) fun g₁ g₂ hrel ↦ by
      have hmem : -g₁ + g₂ ∈ dilationSubgroup p α v := by
        rw [hD]; exact QuotientAddGroup.leftRel_apply.mp hrel
      have hfix := (mem_dilationSubgroup_iff p α v _).mp hmem (v₀ v) (hsys.1 v)
      calc α (Multiplicative.ofAdd g₁) • v₀ v
          = α (Multiplicative.ofAdd g₁) • (α (Multiplicative.ofAdd (-g₁ + g₂)) • v₀ v) := by
              rw [hfix]
        _ = α (Multiplicative.ofAdd (g₁ + (-g₁ + g₂))) • v₀ v := by
              rw [← mul_smul, ← map_mul, ← ofAdd_add]
        _ = α (Multiplicative.ofAdd g₂) • v₀ v := by rw [add_neg_cancel_left]
  let liftE : (dilatedVoltageGraph Γ hO D η).E → Γ'.E := fun ⟨e, g, b⟩ ↦
    if b then α (Multiplicative.ofAdd g) • e' e else Γ'.rev (α (Multiplicative.ofAdd g) • e' e)
  have hV_bij : Function.Bijective liftV := by
    refine ⟨fun ⟨u₁, x₁⟩ ⟨u₂, x₂⟩ hw ↦ ?_, fun v' ↦ ?_⟩
    · induction x₁ using QuotientAddGroup.induction_on with
      | H g₁ =>
        induction x₂ using QuotientAddGroup.induction_on with
        | H g₂ =>
          change α (Multiplicative.ofAdd g₁) • v₀ u₁ = α (Multiplicative.ofAdd g₂) • v₀ u₂ at hw
          have hu : u₁ = u₂ := by
            have hp := congrArg p.mapV hw
            rwa [hcov.equivariantV, hcov.equivariantV, hsys.1 u₁, hsys.1 u₂] at hp
          subst hu
          have hfix : α (Multiplicative.ofAdd (-g₁ + g₂)) • v₀ u₁ = v₀ u₁ := by
            rw [ofAdd_add, map_mul, mul_smul, ofAdd_neg, map_inv, inv_smul_eq_iff]; exact hw.symm
          have hmem : -g₁ + g₂ ∈ D u₁ := by
            rw [← hD]; exact (mem_dilationSubgroup_iff_of_mapV_eq hcov (hsys.1 u₁) _).mpr hfix
          exact Sigma.ext rfl (heq_of_eq (QuotientAddGroup.eq.mpr hmem))
    · obtain ⟨m, hm⟩ := hcov.transitiveV (p.mapV v')
        ⟨v₀ (p.mapV v'), hsys.1 (p.mapV v')⟩ ⟨v', rfl⟩
      exact ⟨⟨p.mapV v', QuotientAddGroup.mk (Multiplicative.toAdd m)⟩, by simpa [liftV] using hm⟩
  have hE_bij : Function.Bijective liftE := by
    refine ⟨fun ⟨e₁, g₁, b₁⟩ ⟨e₂, g₂, b₂⟩ hd ↦ ?_, fun d' ↦ ?_⟩
    · have hb : b₁ = b₂ := by
        have hp := congrArg p.mapE hd
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          change p.mapE (Γ'.rev (α (Multiplicative.ofAdd g₁) • e' e₁)) =
            p.mapE (α (Multiplicative.ofAdd g₂) • e' e₂) at hp
          rw [p.map_rev, hcov.equivariantE, hcov.equivariantE, (hsys.2.1 e₁).2,
            (hsys.2.1 e₂).2] at hp
          exact hO.rev_notMem_of_mem Γ e₁.1 e₁.2 (hp ▸ e₂.2)
        · exfalso
          change p.mapE (α (Multiplicative.ofAdd g₁) • e' e₁) =
            p.mapE (Γ'.rev (α (Multiplicative.ofAdd g₂) • e' e₂)) at hp
          rw [p.map_rev, hcov.equivariantE, hcov.equivariantE, (hsys.2.1 e₁).2,
            (hsys.2.1 e₂).2] at hp
          exact hO.rev_notMem_of_mem Γ e₂.1 e₂.2 (hp ▸ e₁.2)
        · rfl
      subst hb
      have he : e₁ = e₂ := by
        apply Subtype.ext; apply (PaperLib.SerreGraph.IsOrientation.edge_bijOn hO).injOn e₁.2 e₂.2
        have hp := congrArg (fun x : Γ'.E ↦ Γ.edge (p.mapE x)) hd
        cases b₁
        · change Γ.edge (p.mapE (Γ'.rev (α (Multiplicative.ofAdd g₁) • e' e₁))) =
            Γ.edge (p.mapE (Γ'.rev (α (Multiplicative.ofAdd g₂) • e' e₂))) at hp
          rwa [p.map_rev, p.map_rev, Γ.edge_rev, Γ.edge_rev, hcov.equivariantE,
            hcov.equivariantE, (hsys.2.1 e₁).2, (hsys.2.1 e₂).2] at hp
        · change Γ.edge (p.mapE (α (Multiplicative.ofAdd g₁) • e' e₁)) =
            Γ.edge (p.mapE (α (Multiplicative.ofAdd g₂) • e' e₂)) at hp
          rwa [hcov.equivariantE, hcov.equivariantE, (hsys.2.1 e₁).2, (hsys.2.1 e₂).2] at hp
      subst he
      have hsmul : α (Multiplicative.ofAdd g₁) • e' e₁ = α (Multiplicative.ofAdd g₂) • e' e₁ := by
        cases b₁
        · exact Γ'.rev_injective hd
        · exact hd
      have hfix : α (Multiplicative.ofAdd (-g₁ + g₂)) • e' e₁ = e' e₁ := by
        rw [ofAdd_add, map_mul, mul_smul, ofAdd_neg, map_inv, inv_smul_eq_iff]; exact hsmul.symm
      have hg : g₁ = g₂ := by
        by_contra hne
        exact (isEdgeFreeAction_iff α).mp hcov.isEdgeFreeAction (Multiplicative.ofAdd (-g₁ + g₂))
          (fun h1 ↦ hne (eq_of_neg_add_eq_zero (Multiplicative.ofAdd.injective h1)))
          (e' e₁) hfix
      subst hg; rfl
    · have hex_pos : ∀ (x' : Γ'.E) (hxO : p.mapE x' ∈ O),
          ∃ g : G, α (Multiplicative.ofAdd g) • e' ⟨p.mapE x', hxO⟩ = x' := fun x' hxO ↦ by
        let e : O := ⟨p.mapE x', hxO⟩
        have htoEdge : Hom.toEdge p (Γ'.edge (e' e)) = Hom.toEdge p (Γ'.edge x') := by
          rw [Hom.toEdge_edge, Hom.toEdge_edge, (hsys.2.1 e).2]
        obtain ⟨m, hm, _⟩ := hcov.freeTransitiveE (Hom.toEdge p (Γ'.edge (e' e)))
          ⟨Γ'.edge (e' e), rfl⟩ ⟨Γ'.edge x', htoEdge.symm⟩
        rw [smulEdge_edge, Γ'.edge_eq_iff] at hm
        rcases hm with h1 | h2
        · exact ⟨Multiplicative.toAdd m, by simpa using h1⟩
        · exfalso; have hp := congrArg p.mapE h2
          rw [hcov.equivariantE, p.map_rev, (hsys.2.1 e).2] at hp
          exact Γ.rev_ne (p.mapE x') hp.symm
      by_cases hhO : p.mapE d' ∈ O
      · obtain ⟨g, hg⟩ := hex_pos d' hhO; exact ⟨(⟨p.mapE d', hhO⟩, g, true), hg⟩
      · have hrO : p.mapE (Γ'.rev d') ∈ O := by rw [p.map_rev]; exact (hO.mem_rev_iff Γ _).mpr hhO
        obtain ⟨g, hg⟩ := hex_pos (Γ'.rev d') hrO
        exact ⟨(⟨p.mapE (Γ'.rev d'), hrO⟩, g, false), by
          change Γ'.rev (α (Multiplicative.ofAdd g) • e' ⟨p.mapE (Γ'.rev d'), hrO⟩) = d'
          rw [hg, Γ'.rev_rev]⟩
  let backIso : (dilatedVoltageGraph Γ hO D η).Iso Γ' :=
    { equivV := Equiv.ofBijective liftV hV_bij
      equivE := Equiv.ofBijective liftE hE_bij
      map_src := fun ⟨e, g, b⟩ ↦ by
        cases b
        · change Γ'.src (Γ'.rev (α (Multiplicative.ofAdd g) • e' e)) =
            α (Multiplicative.ofAdd (g + η e)) • v₀ (Γ.tgt e.1)
          rw [Γ'.src_rev, Aut.tgt_smul, ← hsys.2.2 e, ← mul_smul, ← map_mul, ← ofAdd_add]
        · change Γ'.src (α (Multiplicative.ofAdd g) • e' e) =
            α (Multiplicative.ofAdd g) • v₀ (Γ.src e.1)
          rw [Aut.src_smul, (hsys.2.1 e).1]
      map_rev := fun ⟨e, g, b⟩ ↦ by
        cases b
        · change α (Multiplicative.ofAdd g) • e' e =
            Γ'.rev (Γ'.rev (α (Multiplicative.ofAdd g) • e' e)); rw [Γ'.rev_rev]
        · rfl }
  let fwd : HarmonicCoverIso (dilatedVoltageProj Γ hO D η) (dilatedVoltageAction Γ hO D η) p α :=
    { toIso := backIso
      comm_proj := by
        apply TauCeti.SerreGraph.Hom.ext
        · rw [TauCeti.SerreGraph.Hom.comp_mapV]; funext v'
          rcases v' with ⟨v, x⟩
          induction x using QuotientAddGroup.induction_on with
          | H g =>
            change p.mapV (α (Multiplicative.ofAdd g) • v₀ v) = v
            rw [hcov.equivariantV, hsys.1 v]
        · rw [TauCeti.SerreGraph.Hom.comp_mapE]; funext d'
          rcases d' with ⟨e, g, b⟩
          cases b
          · change p.mapE (Γ'.rev (α (Multiplicative.ofAdd g) • e' e)) = Γ.rev e.1
            rw [p.map_rev, hcov.equivariantE, (hsys.2.1 e).2]
          · change p.mapE (α (Multiplicative.ofAdd g) • e' e) = e.1
            rw [hcov.equivariantE, (hsys.2.1 e).2]
      equivariantV := fun m ⟨v, x⟩ ↦ by
        induction x using QuotientAddGroup.induction_on with
        | H g =>
          change α (Multiplicative.ofAdd (Multiplicative.toAdd m + g)) • v₀ v =
            α m • (α (Multiplicative.ofAdd g) • v₀ v)
          rw [ofAdd_add, ofAdd_toAdd, map_mul, mul_smul]
      equivariantE := fun m ⟨e, g, b⟩ ↦ by
        cases b
        · change Γ'.rev (α (Multiplicative.ofAdd (Multiplicative.toAdd m + g)) • e' e) =
            α m • Γ'.rev (α (Multiplicative.ofAdd g) • e' e)
          rw [← Aut.rev_smul, ofAdd_add, ofAdd_toAdd, map_mul, mul_smul]
        · change α (Multiplicative.ofAdd (Multiplicative.toAdd m + g)) • e' e =
            α m • (α (Multiplicative.ofAdd g) • e' e)
          rw [ofAdd_add, ofAdd_toAdd, map_mul, mul_smul] }
  exact ⟨fwd.symm⟩

private noncomputable def dilatedVoltageIsoOfCoboundary (Γ : SerreGraph.{u, v}) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {G : Type w} [AddCommGroup G] (D : Γ.V → AddSubgroup G)
    {η₁ η₂ : O → G} {φ : Γ.V → G} {a b : O → G}
    (ha : ∀ e : O, a e ∈ D (Γ.src e.1)) (hb : ∀ e : O, b e ∈ D (Γ.tgt e.1))
    (hrel : ∀ e : O, φ (Γ.src e.1) + a e + η₂ e = η₁ e + φ (Γ.tgt e.1) - b e) :
    HarmonicCoverIso (dilatedVoltageProj Γ hO D η₁) (dilatedVoltageAction Γ hO D η₁)
      (dilatedVoltageProj Γ hO D η₂) (dilatedVoltageAction Γ hO D η₂) := by
  let swIso : (dilatedVoltageGraph Γ hO D η₁).Iso (dilatedVoltageGraph Γ hO D η₂) :=
    { equivV := Equiv.sigmaCongrRight fun v ↦ Equiv.addLeft (QuotientAddGroup.mk (φ v))
      equivE :=
        { toFun := fun t ↦ (t.1, t.2.1 + φ (Γ.src t.1.1) + a t.1, t.2.2)
          invFun := fun t ↦ (t.1, t.2.1 - a t.1 - φ (Γ.src t.1.1), t.2.2)
          left_inv := fun ⟨e, g, bool⟩ ↦ Prod.ext rfl (Prod.ext (by dsimp; abel) rfl)
          right_inv := fun ⟨e, g, bool⟩ ↦ Prod.ext rfl (Prod.ext (by dsimp; abel) rfl) }
      map_src := fun ⟨e, g, bool⟩ ↦ by
        cases bool
        · change (⟨Γ.tgt e.1, QuotientAddGroup.mk ((g + φ (Γ.src e.1) + a e) + η₂ e)⟩ :
              (dilatedVoltageGraph Γ hO D η₂).V) =
            ⟨Γ.tgt e.1, QuotientAddGroup.mk (φ (Γ.tgt e.1)) + QuotientAddGroup.mk (g + η₁ e)⟩
          have hsum : (g + φ (Γ.src e.1) + a e) + η₂ e =
              (φ (Γ.tgt e.1) + (g + η₁ e)) - b e := by
            calc (g + φ (Γ.src e.1) + a e) + η₂ e
                = g + (φ (Γ.src e.1) + a e + η₂ e) := by abel
              _ = g + (η₁ e + φ (Γ.tgt e.1) - b e) := by rw [hrel e]
              _ = (φ (Γ.tgt e.1) + (g + η₁ e)) - b e := by abel
          rw [hsum, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
            (QuotientAddGroup.eq_zero_iff (b e)).mpr (hb e), sub_zero]
        · change (⟨Γ.src e.1, QuotientAddGroup.mk (g + φ (Γ.src e.1) + a e)⟩ :
              (dilatedVoltageGraph Γ hO D η₂).V) =
            ⟨Γ.src e.1, QuotientAddGroup.mk (φ (Γ.src e.1)) + QuotientAddGroup.mk g⟩
          rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
            (QuotientAddGroup.eq_zero_iff (a e)).mpr (ha e), add_zero, add_comm]
      map_rev := fun ⟨_, _, bool⟩ ↦ by cases bool <;> rfl }
  refine
    { toIso := swIso
      comm_proj := ?_
      equivariantV := fun m ⟨v, x⟩ ↦ by
        change (⟨v, QuotientAddGroup.mk (φ v) +
            (QuotientAddGroup.mk (Multiplicative.toAdd m) + x)⟩ :
            (dilatedVoltageGraph Γ hO D η₂).V) =
          ⟨v, QuotientAddGroup.mk (Multiplicative.toAdd m) + (QuotientAddGroup.mk (φ v) + x)⟩
        rw [add_left_comm]
      equivariantE := fun m d ↦ by
        rcases d with ⟨e, g, bool⟩
        change ((e, (Multiplicative.toAdd m + g) + φ (Γ.src e.1) + a e, bool) :
            (dilatedVoltageGraph Γ hO D η₂).E) =
          (e, Multiplicative.toAdd m + (g + φ (Γ.src e.1) + a e), bool)
        exact Prod.ext rfl (Prod.ext (by dsimp; abel) rfl) }
  apply TauCeti.SerreGraph.Hom.ext
  · rw [TauCeti.SerreGraph.Hom.comp_mapV]; funext v'; rcases v' with ⟨v, x⟩; rfl
  · rw [TauCeti.SerreGraph.Hom.comp_mapE]; funext d'
    rcases d' with ⟨e, g, bool⟩; cases bool <;> rfl

/-- **Switching Equivalence (Len--Ulirsch--Zakharov)**: two dilated voltage covers
`dilatedVoltageGraph Γ hO D η₁` and `dilatedVoltageGraph Γ hO D η₂` are `G`-equivariantly
isomorphic iff `[η₁] = [η₂]` in `DilatedH1 Γ O D`. -/
theorem nonempty_harmonicCoverIso_dilatedVoltageProj_iff
    (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E] {O : Set Γ.E} (hO : Γ.IsOrientation O)
    {G : Type w} [AddCommGroup G] [Finite G] (D : Γ.V → AddSubgroup G) (η₁ η₂ : O → G) :
    Nonempty (HarmonicCoverIso (dilatedVoltageProj Γ hO D η₁) (dilatedVoltageAction Γ hO D η₁)
      (dilatedVoltageProj Γ hO D η₂) (dilatedVoltageAction Γ hO D η₂)) ↔
      dilatedH1Mk Γ O D (fun e ↦ QuotientAddGroup.mk (η₁ e)) =
        dilatedH1Mk Γ O D (fun e ↦ QuotientAddGroup.mk (η₂ e)) := by
  refine ⟨fun ⟨ψ⟩ ↦ ?_, fun hcls ↦ ?_⟩
  · rw [← dilatedClass_dilatedVoltageProj Γ hO D η₁,
      ← dilatedClass_dilatedVoltageProj Γ hO D η₂]
    exact (isHarmonicCover_dilatedVoltageProj Γ hO D η₁).dilatedClass_eq O
      (funext fun v ↦ dilationSubgroup_dilatedVoltageProj Γ hO D η₁ v)
      (isHarmonicCover_dilatedVoltageProj Γ hO D η₂)
      (funext fun v ↦ dilationSubgroup_dilatedVoltageProj Γ hO D η₂ v) ψ
  · obtain ⟨f₀, hf₀⟩ := (dilatedH1Mk_eq_iff Γ O D _ _).mp hcls
    let φ : Γ.V → G := fun v ↦ Quotient.out (f₀ v)
    have hφ : ∀ v : Γ.V, QuotientAddGroup.mk (φ v) = f₀ v := fun v ↦ Quotient.out_eq' (f₀ v)
    have hmem : ∀ e : O, φ (Γ.src e.1) - φ (Γ.tgt e.1) + (η₂ e - η₁ e) ∈
        D (Γ.src e.1) ⊔ D (Γ.tgt e.1) := fun e ↦ by
      have he := congrFun hf₀ e
      rw [dilatedCoboundary_apply, ← hφ (Γ.tgt e.1), ← hφ (Γ.src e.1),
        dilatedEdgeQuotRight_mk, dilatedEdgeQuotLeft_mk, Pi.sub_apply,
        ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq,
        neg_sub] at he
      exact he
    have hex : ∀ e : O, ∃ ab : G × G, ab.1 ∈ D (Γ.src e.1) ∧ ab.2 ∈ D (Γ.tgt e.1) ∧
        φ (Γ.src e.1) + ab.1 + η₂ e = η₁ e + φ (Γ.tgt e.1) - ab.2 := fun e ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp (hmem e)
      refine ⟨(-a, -b), (D (Γ.src e.1)).neg_mem ha, (D (Γ.tgt e.1)).neg_mem hb, ?_⟩
      have h1 : φ (Γ.src e.1) + -a + η₂ e - (η₁ e + φ (Γ.tgt e.1) - -b) =
          (φ (Γ.src e.1) - φ (Γ.tgt e.1) + (η₂ e - η₁ e)) - (a + b) := by abel
      rw [hab, sub_self] at h1
      exact sub_eq_zero.mp h1
    exact ⟨dilatedVoltageIsoOfCoboundary Γ hO D
      (fun e ↦ (Classical.choose_spec (hex e)).1)
      (fun e ↦ (Classical.choose_spec (hex e)).2.1)
      (fun e ↦ (Classical.choose_spec (hex e)).2.2)⟩

/-- A harmonic `G`-cover of `Γ` (in universes `max u w, max v w`) with dilation datum `D`. -/
structure HarmonicCoverWithDilation (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    {G : Type w} [AddCommGroup G] [Finite G] (D : Γ.V → AddSubgroup G) where
  /-- Covering Serre graph. -/
  cover : SerreGraph.{max u w, max v w}
  /-- Finiteness of covering vertices. -/
  finiteV : Finite cover.V
  /-- Finiteness of covering darts. -/
  finiteE : Finite cover.E
  /-- Covering projection morphism onto `Γ`. -/
  proj : cover.Hom Γ
  /-- Local vertex degree function. -/
  deg : cover.V → ℕ
  /-- Deck transformation action of `Multiplicative G`. -/
  action : Multiplicative G →* cover.Aut
  /-- Proof that `(proj, deg, action)` is a harmonic `G`-cover. -/
  isHarmonicCover :
    @IsHarmonicCover cover Γ (Multiplicative G) _ finiteV finiteE _ proj deg action
  /-- Equality of vertex dilation subgroups with `D`. -/
  dilationSubgroup_eq : dilationSubgroup proj action = D

/-- The dilated voltage cover packaged as an element of `HarmonicCoverWithDilation Γ D`. -/
noncomputable def dilatedVoltageCover (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) {G : Type w} [AddCommGroup G] [Finite G]
    (D : Γ.V → AddSubgroup G) (η : O → G) : HarmonicCoverWithDilation Γ D where
  cover := dilatedVoltageGraph Γ hO D η
  finiteV := instFiniteDilatedVoltageGraphV Γ hO D η
  finiteE := instFiniteDilatedVoltageGraphE Γ hO D η
  proj := dilatedVoltageProj Γ hO D η
  deg := dilatedVoltageDeg Γ hO D η
  action := dilatedVoltageAction Γ hO D η
  isHarmonicCover := isHarmonicCover_dilatedVoltageProj Γ hO D η
  dilationSubgroup_eq := funext fun v ↦ dilationSubgroup_dilatedVoltageProj Γ hO D η v

/-- Isomorphism relation `Nonempty (HarmonicCoverIso ...)` on `HarmonicCoverWithDilation Γ D`. -/
def harmonicCoverWithDilationSetoid (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    {G : Type w} [AddCommGroup G] [Finite G] (D : Γ.V → AddSubgroup G) :
    Setoid (HarmonicCoverWithDilation Γ D) where
  r C₁ C₂ := Nonempty (HarmonicCoverIso C₁.proj C₁.action C₂.proj C₂.action)
  iseqv :=
    { refl := fun C ↦ ⟨HarmonicCoverIso.refl C.proj C.action⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

/-- Isomorphism classes of harmonic `G`-covers of `Γ` with vertex dilation datum `D`. -/
abbrev HarmonicCoverModIso (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    {G : Type w} [AddCommGroup G] [Finite G] (D : Γ.V → AddSubgroup G) :
    Type (max u v w + 1) :=
  Quotient (harmonicCoverWithDilationSetoid Γ D)

/-- **Len--Ulirsch--Zakharov Classification Theorem**: for any finite Serre graph `Γ` with
orientation `O`, finite additive abelian group `G`, and dilation datum `D : Γ.V → AddSubgroup G`,
isomorphism classes of harmonic `G`-covers of `Γ` with dilation datum `D` are in canonical
bijection with the dilated cohomology group `DilatedH1 Γ O D`. -/
noncomputable def lenUlirschZakharovEquiv (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) {G : Type w} [AddCommGroup G] [Finite G]
    (D : Γ.V → AddSubgroup G) :
    HarmonicCoverModIso Γ D ≃ DilatedH1 Γ O D where
  toFun := Quotient.lift
    (fun C ↦
      let _ := C.finiteV; let _ := C.finiteE
      C.isHarmonicCover.dilatedClass O C.dilationSubgroup_eq)
    (fun C₁ C₂ ⟨φ⟩ ↦ by
      let _ := C₁.finiteV; let _ := C₁.finiteE; let _ := C₂.finiteV; let _ := C₂.finiteE
      exact C₁.isHarmonicCover.dilatedClass_eq O C₁.dilationSubgroup_eq
        C₂.isHarmonicCover C₂.dilationSubgroup_eq φ)
  invFun := Quotient.lift
    (fun c : DilatedC1 Γ O D ↦
      Quotient.mk (harmonicCoverWithDilationSetoid Γ D)
        (dilatedVoltageCover Γ hO D (fun e ↦ Quotient.out (c e))))
    (fun c₁ c₂ hrel ↦ by
      have hdiff : -c₁ + c₂ ∈ (dilatedCoboundary Γ O D).range :=
        QuotientAddGroup.leftRel_apply.mp hrel
      apply Quotient.sound
      change Nonempty (HarmonicCoverIso
        (dilatedVoltageProj Γ hO D (fun e ↦ Quotient.out (c₁ e)))
        (dilatedVoltageAction Γ hO D _)
        (dilatedVoltageProj Γ hO D (fun e ↦ Quotient.out (c₂ e)))
        (dilatedVoltageAction Γ hO D _))
      rw [nonempty_harmonicCoverIso_dilatedVoltageProj_iff Γ hO D]
      have hout₁ : (fun e : O ↦ (QuotientAddGroup.mk (Quotient.out (c₁ e)) :
          G ⧸ (D (Γ.src e.1) ⊔ D (Γ.tgt e.1)))) = c₁ := by ext e; exact Quotient.out_eq' (c₁ e)
      have hout₂ : (fun e : O ↦ (QuotientAddGroup.mk (Quotient.out (c₂ e)) :
          G ⧸ (D (Γ.src e.1) ⊔ D (Γ.tgt e.1)))) = c₂ := by ext e; exact Quotient.out_eq' (c₂ e)
      rw [hout₁, hout₂, dilatedH1Mk_eq_iff]
      obtain ⟨f₀, hf₀⟩ := hdiff
      exact ⟨f₀, hf₀.trans (neg_add_eq_sub c₁ c₂)⟩)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h C =>
      let _ := C.finiteV; let _ := C.finiteE
      obtain ⟨η, hη_cls, ⟨φ⟩⟩ := C.isHarmonicCover.isoDilatedVoltage hO C.dilationSubgroup_eq
      change Quotient.lift _ _ (C.isHarmonicCover.dilatedClass O C.dilationSubgroup_eq) =
        Quotient.mk _ C
      rw [← hη_cls]
      let cη : DilatedC1 Γ O D := fun e ↦ QuotientAddGroup.mk (η e)
      change Quotient.mk (harmonicCoverWithDilationSetoid Γ D)
        (dilatedVoltageCover Γ hO D (fun e ↦ Quotient.out (cη e))) =
        Quotient.mk (harmonicCoverWithDilationSetoid Γ D) C
      apply Quotient.sound
      have hiso_eta : Nonempty (HarmonicCoverIso
          (dilatedVoltageProj Γ hO D (fun e ↦ Quotient.out (cη e)))
          (dilatedVoltageAction Γ hO D _)
          (dilatedVoltageProj Γ hO D η) (dilatedVoltageAction Γ hO D η)) := by
        rw [nonempty_harmonicCoverIso_dilatedVoltageProj_iff Γ hO D]
        have hout : (fun e : O ↦ (QuotientAddGroup.mk (Quotient.out (cη e)) :
            G ⧸ (D (Γ.src e.1) ⊔ D (Γ.tgt e.1)))) = cη := by ext e; exact Quotient.out_eq' _
        rw [hout]
      obtain ⟨ψ⟩ := hiso_eta
      exact ⟨ψ.trans φ.symm⟩
  right_inv cls := by
    induction cls using QuotientAddGroup.induction_on with
    | H c =>
      let C₀ := dilatedVoltageCover Γ hO D (fun e ↦ Quotient.out (c e))
      let _ := C₀.finiteV; let _ := C₀.finiteE
      change C₀.isHarmonicCover.dilatedClass O C₀.dilationSubgroup_eq = QuotientAddGroup.mk c
      rw [show C₀.isHarmonicCover.dilatedClass O C₀.dilationSubgroup_eq =
          dilatedH1Mk Γ O D (fun e ↦ QuotientAddGroup.mk (Quotient.out (c e))) from
        dilatedClass_dilatedVoltageProj Γ hO D (fun e ↦ Quotient.out (c e))]
      have hout : (fun e : O ↦ (QuotientAddGroup.mk (Quotient.out (c e)) :
          G ⧸ (D (Γ.src e.1) ⊔ D (Γ.tgt e.1)))) = c := by ext e; exact Quotient.out_eq' (c e)
      rw [hout]; rfl

end LenUlirschZakharov

/-! ### Concrete non-vacuity witness -/

section Witnesses

/-- `rose Unit` has finitely many vertices. -/
local instance instFiniteRoseUnitVDilated : Finite (rose Unit).V :=
  inferInstanceAs (Finite PUnit)

/-- `rose Unit` has finitely many darts. -/
local instance instFiniteRoseUnitEDilated : Finite (rose Unit).E :=
  inferInstanceAs (Finite (Unit × Bool))

/-- `ZMod 4` is finite. -/
local instance instFiniteZModFourDilated : Finite (ZMod 4) :=
  inferInstanceAs (Finite (Fin 4))

private lemma one_not_mem_zmultiples_two_zmod4 :
    (1 : ZMod 4) ∉ AddSubgroup.zmultiples (2 : ZMod 4) := by
  intro h1
  rcases AddSubgroup.mem_zmultiples_iff.mp h1 with ⟨k, hk⟩
  have hmul : (2 : ZMod 4) * (k • (2 : ZMod 4)) = (2 : ZMod 4) * 1 := congrArg (2 * ·) hk
  have hzero : (2 : ZMod 4) * (k • (2 : ZMod 4)) = 0 := by
    rw [zsmul_eq_mul, ← mul_left_comm]; change (k : ZMod 4) * (4 : ZMod 4) = 0
    rw [show (4 : ZMod 4) = 0 by decide, mul_zero]
  rw [hzero] at hmul
  exact (by decide : (0 : ZMod 4) ≠ 2 * 1) hmul

/-- Concrete non-vacuity witness on `rose Unit` with `G = ZMod 4`, proper nontrivial dilation
subgroup `D () = AddSubgroup.zmultiples 2`, and raw edge lift `η = 1`: produces a 2-vertex,
4-edge harmonic `ZMod 4`-cover with local degree `2`, nontrivial dilation subgroup, and nonzero
class in `DilatedH1`. -/
private theorem rose_zmod4_dilatedCover_witness :
    let hO := rose_isOrientation Unit
    let O : Set (rose Unit).E := {e | e.2 = true}
    let v₀ : (rose Unit).V := PUnit.unit
    let D : (rose Unit).V → AddSubgroup (ZMod 4) := fun _ ↦ AddSubgroup.zmultiples (2 : ZMod 4)
    let η : O → ZMod 4 := fun _ ↦ (1 : ZMod 4)
    let hcov := isHarmonicCover_dilatedVoltageProj (rose Unit) hO D η
    let hD := funext fun v ↦ dilationSubgroup_dilatedVoltageProj (rose Unit) hO D η v
    IsHarmonicCover (dilatedVoltageProj (rose Unit) hO D η)
      (dilatedVoltageDeg (rose Unit) hO D η) (dilatedVoltageAction (rose Unit) hO D η) ∧
      IsDilatedVertex (dilatedVoltageProj (rose Unit) hO D η)
        (dilatedVoltageAction (rose Unit) hO D η) v₀ ∧
      dilationSubgroup (dilatedVoltageProj (rose Unit) hO D η)
        (dilatedVoltageAction (rose Unit) hO D η) v₀ ≠ ⊤ ∧
      hcov.dilatedClass O hD ≠ 0 ∧
      Nat.card (dilatedVoltageGraph (rose Unit) hO D η).V = 2 := by
  intro hO O v₀ D η hcov hD
  refine ⟨hcov, ?_, ?_, ?_, ?_⟩
  · rw [isDilatedVertex_iff, dilationSubgroup_dilatedVoltageProj (rose Unit) hO D η v₀]
    intro hbot
    have h2 : (2 : ZMod 4) ∈ D v₀ := AddSubgroup.mem_zmultiples (2 : ZMod 4)
    rw [hbot, AddSubgroup.mem_bot] at h2
    exact (by decide : (2 : ZMod 4) ≠ 0) h2
  · rw [dilationSubgroup_dilatedVoltageProj (rose Unit) hO D η v₀]
    intro htop
    have h1 : (1 : ZMod 4) ∈ D v₀ := by rw [htop]; trivial
    exact one_not_mem_zmultiples_two_zmod4 h1
  · rw [dilatedClass_dilatedVoltageProj (rose Unit) hO D η]
    intro hzero
    change dilatedH1Mk (rose Unit) O D (fun _ ↦ QuotientAddGroup.mk (1 : ZMod 4)) =
      dilatedH1Mk (rose Unit) O D 0 at hzero
    obtain ⟨f, hf⟩ := (dilatedH1Mk_eq_iff (rose Unit) O D _ _).mp hzero
    let e₀ : O := ⟨((), true), rfl⟩
    have he₀ := congrFun hf e₀
    rw [dilatedCoboundary_apply, Pi.sub_apply, Pi.zero_apply, zero_sub] at he₀
    have hdiff : dilatedEdgeQuotRight (rose Unit) D e₀.1 (f ((rose Unit).tgt e₀.1)) -
        dilatedEdgeQuotLeft (rose Unit) D e₀.1 (f ((rose Unit).src e₀.1)) = 0 := sub_self _
    rw [hdiff] at he₀
    have hmk1 : (QuotientAddGroup.mk (1 : ZMod 4) : ZMod 4 ⧸ (D v₀ ⊔ D v₀)) = 0 :=
      neg_eq_zero.mp he₀.symm
    have h1 : (1 : ZMod 4) ∈ D v₀ ⊔ D v₀ := (QuotientAddGroup.eq_zero_iff (1 : ZMod 4)).mp hmk1
    rw [sup_idem] at h1
    exact one_not_mem_zmultiples_two_zmod4 h1
  · have hfib := hcov.card_fiber_mul_card_dilationSubgroup v₀
    rw [dilationSubgroup_dilatedVoltageProj (rose Unit) hO D η v₀] at hfib
    have hfull : Nat.card {v' : (dilatedVoltageGraph (rose Unit) hO D η).V //
        (dilatedVoltageProj (rose Unit) hO D η).mapV v' = v₀} =
        Nat.card (dilatedVoltageGraph (rose Unit) hO D η).V :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _)
    have hcard4 : Nat.card (ZMod 4) = 4 := Nat.card_eq_fintype_card.trans (ZMod.card 4)
    have hcardD : Nat.card (D v₀) = 2 := by
      have heqv : Bool ≃ D v₀ :=
        { toFun := fun b ↦ if b then ⟨2, ⟨1, by simp⟩⟩ else ⟨0, ⟨0, by simp⟩⟩
          invFun := fun x ↦ decide (x.1 = 2)
          left_inv := fun b ↦ by cases b <;> decide
          right_inv := fun ⟨x, hx⟩ ↦ by
            apply Subtype.ext; fin_cases x
            · rfl
            · exact False.elim (one_not_mem_zmultiples_two_zmod4 hx)
            · rfl
            · have h3 : (-1 : ZMod 4) ∈ D v₀ := hx
              exact False.elim (one_not_mem_zmultiples_two_zmod4
                (by simpa using (D v₀).neg_mem h3)) }
      rw [← Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [hfull, hcardD, hcard4] at hfib
    omega

end Witnesses

end PaperLib.HarmonicCover
