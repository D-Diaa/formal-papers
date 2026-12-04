/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GreenbergControl.OrdinaryFiltration
public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.OpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.Free.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.Free.PadicInt
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension

/-!
# Continuous Cohomology of $\mathbb{Z}_p$-Groups: Dimension One and Procyclic $H^1$ Duality

This module develops the group-cohomological properties of profinite groups topologically
isomorphic to the additive group of $p$-adic integers (`Multiplicative ℤ_[p]`), working entirely in
continuous group cohomology under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Topological $\mathbb{Z}_p$-groups and congruence-level stability**:
   `PaperLib.Iwasawa.ZpCohomology.IsZpTopologicalGroup p Γ` characterizes topological groups
   admitting a topological group isomorphism onto `Multiplicative ℤ_[p]`. Every nontrivial closed
   subgroup and every open subgroup—in particular every $p$-adic congruence level
   `padicIntLevel p n` and `padicIntClosedLevel p n`, every canonical filtration subgroup
   `zpGroupLevel p hΓ n`, and every Galois layer subgroup `zpGaloisLevel p K L n` of a
   $\mathbb{Z}_p$-extension $L / K$—again satisfies `IsZpTopologicalGroup p`.
2. **Cohomological dimension $\mathrm{cd}_p(\Gamma) = 1$ and vanishing of $H^2(\Gamma, M)$**:
   Combining `TauCeti.freeProP.equivPadicInt` and `TauCeti.freeProP.cohomologicalDimensionAt_le_one`
   with universe-polymorphic `ULift` transport across `explicitH2AddEquivContinuousCohomology`, we
   prove $\mathrm{cd}_p(\Gamma) = 1$ and deduce `Subsingleton (H2 Γ M)` for every topological
   $\mathbb{Z}_p$-group $\Gamma$ and every discrete $p$-primary torsion continuous $\Gamma$-module
   $M$ (`IsAddPGroup p M`), finite or infinite, in independent universes.
3. **Procyclic cocycle evaluation, coinvariants, and Herbrand cardinality duality**:
   For any topological generator $\gamma \in \Gamma$ (`IsTopologicalGenerator γ`) and any discrete
   continuous $\Gamma$-module $M$, the four-term sequence
   $0 \to H^0(\Gamma, M) \to M \xrightarrow{\gamma - 1} M \to M / (\gamma - 1) M \to 0$ is exact,
   giving $|M / (\gamma - 1) M| = |H^0(\Gamma, M)|$ when $M$ is finite. When $M$ is a finite
   discrete $p$-primary $\Gamma$-module, evaluation at $\gamma$ induces an exact additive
   isomorphism $Z^1(\Gamma, M) \xrightarrow{\sim} M$ carrying $B^1(\Gamma, M)$ onto
   $(\gamma - 1) M$, yielding $H^1(\Gamma, M) \simeq_+ M / (\gamma - 1) M$ and
   $|H^1(\Gamma, M)| = |H^0(\Gamma, M)| \le |M|$.

## Main declarations

* `PaperLib.Iwasawa.ZpCohomology.IsZpTopologicalGroup`:
  predicate `Nonempty (Γ ≃ₜ* Multiplicative ℤ_[p])`.
* `PaperLib.Iwasawa.ZpCohomology.padicIntLevelEquiv`,
  `PaperLib.Iwasawa.ZpCohomology.padicIntClosedLevelEquiv`:
  explicit topological group isomorphisms $p^n \mathbb{Z}_p \simeq_{\mathrm{top}} \mathbb{Z}_p$.
* `PaperLib.Iwasawa.ZpCohomology.zpGroupLevel`: canonical generator-independent open normal subgroup
  filtration $\Gamma_n \trianglelefteq \Gamma$ of index $p^n$ on any $\mathbb{Z}_p$-group.
* `PaperLib.Iwasawa.ZpCohomology.cohomologicalDimensionAt_padicInt_le_one`,
  `PaperLib.Iwasawa.ZpCohomology.cohomologicalDimensionAt_le_one_of_isZpTopologicalGroup`,
  `PaperLib.Iwasawa.ZpCohomology.cohomologicalDimensionAt_eq_one_of_isZpTopologicalGroup`:
  $\mathrm{cd}_p(\Gamma) = 1$ for every topological $\mathbb{Z}_p$-group $\Gamma$.
* `PaperLib.Iwasawa.ZpCohomology.subsingleton_H2_of_isZpTopologicalGroup`: degree-two vanishing
  $H^2(\Gamma, M) = 0$ for discrete $p$-primary torsion continuous $\Gamma$-modules $M$.
* `PaperLib.Iwasawa.ZpCohomology.IsTopologicalGenerator`,
  `PaperLib.Iwasawa.ZpCohomology.smulSubIdHom`,
  `PaperLib.Iwasawa.ZpCohomology.coinvariantSubgroup`,
  `PaperLib.Iwasawa.ZpCohomology.natCard_coinvariants_eq_natCard_H0`:
  invariants-coinvariants exact sequence and finite cardinality identity.
* `PaperLib.Iwasawa.ZpCohomology.evalZ1Equiv`, `PaperLib.Iwasawa.ZpCohomology.H1EquivCoinvariants`,
  `PaperLib.Iwasawa.ZpCohomology.natCard_H1_eq_natCard_H0_of_isZpTopologicalGroup`,
  `PaperLib.Iwasawa.ZpCohomology.natCard_H1_le_natCard_of_isZpTopologicalGroup`:
  procyclic cocycle evaluation isomorphism $H^1(\Gamma, M) \simeq_+ M / (\gamma - 1) M$ and
  cardinality identity $|H^1(\Gamma, M)| = |H^0(\Gamma, M)| \le |M|$.

## References

* R. Greenberg (1989), *Iwasawa theory for $p$-adic representations*, Adv. Stud. Pure Math. 17,
  97–137.
* R. Greenberg (1999), *Iwasawa theory for elliptic curves*, LNM 1716, Springer, 51–144.
* B. Mazur (1972), *Rational points of abelian varieties with values in towers of number fields*,
  Invent. Math. 18, 183–266.
-/

public section

open Iwasawa

namespace PaperLib.Iwasawa.ZpCohomology

open MulAction TauCeti TauCeti.ContCohomology

universe u v

/-! ### 1. Topological $\mathbb{Z}_p$-groups, congruence levels, and open subgroup stability -/

section ZpTopologicalGroups

/-- A topological group $\Gamma$ is a *topological $\mathbb{Z}_p$-group*
(`IsZpTopologicalGroup p Γ`) if it admits a topological group isomorphism onto the additive
profinite group of $p$-adic integers written multiplicatively (`Multiplicative ℤ_[p]`). -/
@[expose] def IsZpTopologicalGroup (p : ℕ) [Fact p.Prime] (Γ : Type u) [Group Γ]
    [TopologicalSpace Γ] : Prop :=
  Nonempty (Γ ≃ₜ* Multiplicative ℤ_[p])

/-- Definitional unfolding of `IsZpTopologicalGroup`. -/
theorem isZpTopologicalGroup_def (p : ℕ) [Fact p.Prime] (Γ : Type u) [Group Γ]
    [TopologicalSpace Γ] :
    IsZpTopologicalGroup p Γ ↔ Nonempty (Γ ≃ₜ* Multiplicative ℤ_[p]) :=
  Iff.rfl

/-- `Multiplicative ℤ_[p]` is tautologically a topological $\mathbb{Z}_p$-group. -/
@[simp]
theorem isZpTopologicalGroup_padicInt (p : ℕ) [Fact p.Prime] :
    IsZpTopologicalGroup p (Multiplicative ℤ_[p]) :=
  ⟨ContinuousMulEquiv.refl (Multiplicative ℤ_[p])⟩

/-- Transport of `IsZpTopologicalGroup` along a topological group isomorphism. -/
theorem IsZpTopologicalGroup.of_continuousMulEquiv {p : ℕ} [Fact p.Prime]
    {Γ₁ : Type u} {Γ₂ : Type v} [Group Γ₁] [TopologicalSpace Γ₁] [Group Γ₂]
    [TopologicalSpace Γ₂] (e : Γ₁ ≃ₜ* Γ₂) (h₂ : IsZpTopologicalGroup p Γ₂) :
    IsZpTopologicalGroup p Γ₁ := by
  obtain ⟨κ⟩ := h₂
  exact ⟨e.trans κ⟩

/-- Invariance of `IsZpTopologicalGroup` under topological group isomorphism. -/
theorem isZpTopologicalGroup_congr {p : ℕ} [Fact p.Prime]
    {Γ₁ : Type u} {Γ₂ : Type v} [Group Γ₁] [TopologicalSpace Γ₁] [Group Γ₂]
    [TopologicalSpace Γ₂] (e : Γ₁ ≃ₜ* Γ₂) :
    IsZpTopologicalGroup p Γ₁ ↔ IsZpTopologicalGroup p Γ₂ :=
  ⟨fun h₁ ↦ IsZpTopologicalGroup.of_continuousMulEquiv e.symm h₁,
    fun h₂ ↦ IsZpTopologicalGroup.of_continuousMulEquiv e h₂⟩

/-- The Galois group `Gal(L/K)` of any $\mathbb{Z}_p$-extension $L / K$ is a topological
$\mathbb{Z}_p$-group. -/
theorem IsZpExtension.isZpTopologicalGroup_gal (p : ℕ) [Fact p.Prime]
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsZpExtension p K L] :
    IsZpTopologicalGroup p Gal(L/K) :=
  IsZpExtension.nonempty_galoisEquiv (p := p) (K := K) (L := L)

/-- Concrete arithmetic witness: the Galois group of the rational cyclotomic
$\mathbb{Z}_p$-extension $\mathbb{Q}_{\infty, p} / \mathbb{Q}$ is a topological
$\mathbb{Z}_p$-group for every prime $p$. -/
theorem isZpTopologicalGroup_ratCyclotomicZpExtension (p : ℕ) [Fact p.Prime] :
    IsZpTopologicalGroup p Gal(↥(ratCyclotomicZpExtension p)/ℚ) :=
  IsZpExtension.isZpTopologicalGroup_gal p ℚ (ratCyclotomicZpExtension p)

section StructuralProperties

variable {p : ℕ} [hp : Fact p.Prime] {Γ : Type u} [Group Γ] [TopologicalSpace Γ]

/-- Every topological $\mathbb{Z}_p$-group is compact. -/
theorem IsZpTopologicalGroup.compactSpace (hΓ : IsZpTopologicalGroup p Γ) :
    CompactSpace Γ := by
  obtain ⟨e⟩ := hΓ
  exact e.symm.toHomeomorph.compactSpace

/-- Every topological $\mathbb{Z}_p$-group is Hausdorff ($T_2$). -/
theorem IsZpTopologicalGroup.t2Space (hΓ : IsZpTopologicalGroup p Γ) :
    T2Space Γ := by
  obtain ⟨e⟩ := hΓ
  exact e.symm.toHomeomorph.t2Space

/-- Every topological $\mathbb{Z}_p$-group is totally disconnected. -/
theorem IsZpTopologicalGroup.totallyDisconnectedSpace (hΓ : IsZpTopologicalGroup p Γ) :
    TotallyDisconnectedSpace Γ := by
  obtain ⟨e⟩ := hΓ
  refine ⟨fun s _ hs ↦ fun x hx y hy ↦ e.injective ?_⟩
  have hImg : IsPreconnected (e '' s) := hs.image e e.continuous.continuousOn
  exact TotallyDisconnectedSpace.isTotallyDisconnected_univ (e '' s) (Set.subset_univ _) hImg
    ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- Every topological $\mathbb{Z}_p$-group is infinite. -/
theorem IsZpTopologicalGroup.infinite (hΓ : IsZpTopologicalGroup p Γ) :
    Infinite Γ := by
  obtain ⟨e⟩ := hΓ
  exact Infinite.of_injective (fun n : ℕ ↦ e.symm (Multiplicative.ofAdd (n : ℤ_[p])))
    fun a b hab ↦ Nat.cast_injective (Multiplicative.ofAdd.injective (e.symm.injective hab))

/-- Every topological $\mathbb{Z}_p$-group is nontrivial. -/
theorem IsZpTopologicalGroup.nontrivial (hΓ : IsZpTopologicalGroup p Γ) :
    Nontrivial Γ := by
  let _ : Infinite Γ := IsZpTopologicalGroup.infinite hΓ
  exact inferInstance

/-- Every topological $\mathbb{Z}_p$-group is commutative. -/
theorem IsZpTopologicalGroup.mul_comm (hΓ : IsZpTopologicalGroup p Γ) (x y : Γ) :
    x * y = y * x := by
  obtain ⟨e⟩ := hΓ
  exact e.injective (by rw [map_mul, map_mul, _root_.mul_comm])

/-- Every topological $\mathbb{Z}_p$-group is torsion-free: no non-identity element has finite
order. -/
theorem IsZpTopologicalGroup.not_isOfFinOrder_of_ne_one (hΓ : IsZpTopologicalGroup p Γ)
    {g : Γ} (hg : g ≠ 1) : ¬ IsOfFinOrder g := by
  obtain ⟨e⟩ := hΓ
  rintro hfin
  obtain ⟨n, hn_pos, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hmap : (e g) ^ n = 1 := by rw [← map_pow, hgn, map_one]
  have hadd : n • (e g).toAdd = 0 := by
    simpa [toAdd_pow] using congrArg Multiplicative.toAdd hmap
  have hmul : (n : ℤ_[p]) * (e g).toAdd = 0 := by simpa [nsmul_eq_mul] using hadd
  have hne : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hzero : (e g).toAdd = 0 := (mul_eq_zero.mp hmul).resolve_left hne
  have he1 : e g = e 1 := Multiplicative.toAdd.injective (by rw [hzero, map_one, toAdd_one])
  exact hg (e.injective he1)

/-- Every topological $\mathbb{Z}_p$-group is a pro-$p$ group (`TauCeti.IsProP p Γ`). -/
theorem IsZpTopologicalGroup.isProP (hΓ : IsZpTopologicalGroup p Γ) :
    IsProP p Γ := by
  let _ : CompactSpace Γ := IsZpTopologicalGroup.compactSpace hΓ
  let _ : TotallyDisconnectedSpace Γ := IsZpTopologicalGroup.totallyDisconnectedSpace hΓ
  obtain ⟨e⟩ := hΓ
  exact (isProP_multiplicative_padicInt p).of_equiv e.symm

end StructuralProperties

section CongruenceLevels

variable (p : ℕ) [hp : Fact p.Prime]

/-- Continuous multiplication-by-$p^n$ homomorphism from `Multiplicative ℤ_[p]` onto its $n$-th
open congruence subgroup `(padicIntLevel p n).toSubgroup`. -/
@[expose] noncomputable def padicIntToLevelHom (n : ℕ) :
    Multiplicative ℤ_[p] →ₜ* (padicIntLevel p n).toSubgroup where
  toFun x := ⟨Multiplicative.ofAdd ((p : ℤ_[p]) ^ n * x.toAdd),
    (mem_padicIntLevel_iff p n).mpr (dvd_mul_right _ _)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_add])
  continuous_toFun :=
    (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)).subtype_mk _

/-- Bijectivity of `padicIntToLevelHom p n`. -/
theorem bijective_padicIntToLevelHom (n : ℕ) :
    Function.Bijective (padicIntToLevelHom p n) := by
  have hp0 : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have hval : (p : ℤ_[p]) ^ n * x.toAdd = (p : ℤ_[p]) ^ n * y.toAdd := by
      simpa [padicIntToLevelHom] using congrArg (fun u ↦ Multiplicative.toAdd u.1) hxy
    exact Multiplicative.toAdd.injective (mul_left_cancel₀ hp0 hval)
  · obtain ⟨w, hw⟩ := (mem_padicIntLevel_iff p n).mp z.2
    refine ⟨Multiplicative.ofAdd w, Subtype.ext ?_⟩
    exact Multiplicative.toAdd.injective (by simpa [padicIntToLevelHom] using hw.symm)

/-- Explicit topological group isomorphism `(padicIntLevel p n).toSubgroup ≃ₜ* Multiplicative ℤ_[p]`
dividing by $p^n$, with inverse `x ↦ p^n x`. -/
@[expose] noncomputable def padicIntLevelEquiv (n : ℕ) :
    (padicIntLevel p n).toSubgroup ≃ₜ* Multiplicative ℤ_[p] := by
  let eMul : Multiplicative ℤ_[p] ≃* (padicIntLevel p n).toSubgroup :=
    MulEquiv.ofBijective (padicIntToLevelHom p n).toMonoidHom (bijective_padicIntToLevelHom p n)
  have hcont : Continuous eMul := (padicIntToLevelHom p n).continuous
  have hsymm : Continuous eMul.symm :=
    hcont.continuous_symm_of_equiv_compact_to_t2 (f := eMul.toEquiv)
  exact (ContinuousMulEquiv.mk eMul hcont hsymm).symm

/-- Applying `(padicIntLevelEquiv p n).symm` multiplies the additive coordinate by $p^n$. -/
@[simp]
theorem coe_padicIntLevelEquiv_symm_apply (n : ℕ) (x : Multiplicative ℤ_[p]) :
    (((padicIntLevelEquiv p n).symm x : (padicIntLevel p n).toSubgroup) :
        Multiplicative ℤ_[p]) =
      Multiplicative.ofAdd ((p : ℤ_[p]) ^ n * x.toAdd) :=
  rfl

/-- Applying `padicIntLevelEquiv p n` characterizes division by $p^n$ in `ℤ_[p]`. -/
@[simp]
theorem mul_toAdd_padicIntLevelEquiv (n : ℕ) (z : (padicIntLevel p n).toSubgroup) :
    (p : ℤ_[p]) ^ n * (padicIntLevelEquiv p n z).toAdd = z.1.toAdd := by
  have h := congrArg (fun u : Multiplicative ℤ_[p] ↦ u.toAdd)
    (congrArg Subtype.val ((padicIntLevelEquiv p n).symm_apply_apply z))
  rwa [coe_padicIntLevelEquiv_symm_apply, toAdd_ofAdd] at h

/-- Explicit topological group isomorphism
`(padicIntClosedLevel p n).toSubgroup ≃ₜ* Multiplicative ℤ_[p]`. -/
@[expose] noncomputable def padicIntClosedLevelEquiv (n : ℕ) :
    (padicIntClosedLevel p n).toSubgroup ≃ₜ* Multiplicative ℤ_[p] :=
  ContinuousMulEquiv.trans
    { toMulEquiv := MulEquiv.subgroupCongr (padicIntClosedLevel_toSubgroup p n)
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
    (padicIntLevelEquiv p n)

/-- Every open congruence level `(padicIntLevel p n).toSubgroup` ($p^n \mathbb{Z}_p$) is itself a
topological $\mathbb{Z}_p$-group. -/
theorem isZpTopologicalGroup_padicIntLevel (n : ℕ) :
    IsZpTopologicalGroup p (padicIntLevel p n).toSubgroup :=
  ⟨padicIntLevelEquiv p n⟩

/-- Every closed congruence level `(padicIntClosedLevel p n).toSubgroup` ($p^n \mathbb{Z}_p$) is a
topological $\mathbb{Z}_p$-group. -/
theorem isZpTopologicalGroup_padicIntClosedLevel (n : ℕ) :
    IsZpTopologicalGroup p (padicIntClosedLevel p n).toSubgroup :=
  ⟨padicIntClosedLevelEquiv p n⟩

end CongruenceLevels

section SubgroupStability

variable {p : ℕ} [hp : Fact p.Prime]

/-- Restricting a `ContinuousMulEquiv` to a subgroup and its image produces a topological group
isomorphism between the two subgroups. -/
@[expose] noncomputable def continuousMulEquivSubgroupMap {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (e : G₁ ≃ₜ* G₂) (H : Subgroup G₁) :
    H ≃ₜ* H.map e.toMulEquiv.toMonoidHom where
  toMulEquiv := e.toMulEquiv.subgroupMap H
  continuous_toFun :=
    (e.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ ⟨x.1, x.2, rfl⟩
  continuous_invFun :=
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := y.2
      have hxy' : e x = y.1 := hxy
      have heq : e.symm y.1 = x := e.symm_apply_eq.mpr hxy'.symm
      change e.symm y.1 ∈ H
      rw [heq]
      exact hx

/-- If a `ContinuousMulEquiv` identifies a subgroup `H ≤ G₁` with `K ≤ G₂`, it restricts to a
topological group isomorphism `H ≃ₜ* K`. -/
@[expose] noncomputable def continuousMulEquivSubgroupOfMapEq {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (e : G₁ ≃ₜ* G₂) (H : Subgroup G₁) (K : Subgroup G₂)
    (hHK : H.map e.toMulEquiv.toMonoidHom = K) :
    H ≃ₜ* K :=
  (continuousMulEquivSubgroupMap e H).trans
    { toMulEquiv := MulEquiv.subgroupCongr hHK
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }

/-- Every nontrivial closed subgroup of a topological $\mathbb{Z}_p$-group is again a topological
$\mathbb{Z}_p$-group, and conversely no trivial subgroup is one. -/
theorem IsZpTopologicalGroup.closedSubgroup_iff_toSubgroup_ne_bot
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (hΓ : IsZpTopologicalGroup p Γ) (H : ClosedSubgroup Γ) :
    IsZpTopologicalGroup p H.toSubgroup ↔ H.toSubgroup ≠ ⊥ := by
  let _ : T2Space Γ := IsZpTopologicalGroup.t2Space hΓ
  refine ⟨fun hH hbot ↦ ?_, fun hne ↦ ?_⟩
  · have hSub : Subsingleton H.toSubgroup := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha : a.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ a.2)
      have hb : b.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ b.2)
      exact ha.trans hb.symm
    let _ : Nontrivial H.toSubgroup := IsZpTopologicalGroup.nontrivial hH
    exact not_subsingleton H.toSubgroup hSub
  · obtain ⟨e⟩ := hΓ
    let imgH : ClosedSubgroup (Multiplicative ℤ_[p]) := e.closedSubgroupOrderIso H
    rcases closedSubgroup_padicInt_eq_bot_or_existsUnique p imgH with hbot | ⟨n, hn, _⟩
    · exfalso
      apply hne
      have himg : H = ⊥ :=
        e.closedSubgroupOrderIso.injective (hbot.trans e.closedSubgroupOrderIso.map_bot.symm)
      exact congrArg ClosedSubgroup.toSubgroup himg
    · have hmap : H.toSubgroup.map e.toMulEquiv.toMonoidHom = (padicIntLevel p n).toSubgroup := by
        have hsub := congrArg ClosedSubgroup.toSubgroup hn
        rwa [e.closedSubgroupOrderIso_apply_toSubgroup, padicIntClosedLevel_toSubgroup] at hsub
      exact IsZpTopologicalGroup.of_continuousMulEquiv
        (continuousMulEquivSubgroupOfMapEq e H.toSubgroup (padicIntLevel p n).toSubgroup hmap)
        (isZpTopologicalGroup_padicIntLevel p n)

/-- Every open subgroup of a topological $\mathbb{Z}_p$-group is again a topological
$\mathbb{Z}_p$-group. -/
theorem IsZpTopologicalGroup.openSubgroup
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ) (U : OpenSubgroup Γ) :
    IsZpTopologicalGroup p U.toSubgroup := by
  let _ : T2Space Γ := IsZpTopologicalGroup.t2Space hΓ
  let _ : CompactSpace Γ := IsZpTopologicalGroup.compactSpace hΓ
  let _ : Infinite Γ := IsZpTopologicalGroup.infinite hΓ
  let H : ClosedSubgroup Γ := ⟨U.toSubgroup, U.isClosed⟩
  refine (IsZpTopologicalGroup.closedSubgroup_iff_toSubgroup_ne_bot hΓ H).mpr fun hUbot ↦ ?_
  have hU : U.toSubgroup = ⊥ := hUbot
  have _ : Finite (Γ ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have hcard : Nat.card (Γ ⧸ U.toSubgroup) = 0 := by
    rw [← Subgroup.index_eq_card, hU, Subgroup.index_bot]
    exact Nat.card_eq_zero_of_infinite
  exact Nat.card_pos.ne' hcard

end SubgroupStability

/-- For every $\mathbb{Z}_p$-extension $L / K$ and every level $n \in \mathbb{N}$, the canonical
open subgroup `(zpGaloisLevel p K L n).toSubgroup` ($\Gamma_n = \mathrm{Gal}(L / K_n)$) is a
topological $\mathbb{Z}_p$-group. -/
theorem IsZpExtension.isZpTopologicalGroup_zpGaloisLevel
    (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsZpExtension p K L] (n : ℕ) :
    IsZpTopologicalGroup p (zpGaloisLevel p K L n).toSubgroup :=
  IsZpTopologicalGroup.openSubgroup (IsZpExtension.isZpTopologicalGroup_gal p K L)
    (zpGaloisLevel p K L n).toOpenSubgroup

/-- Concrete witness on the rational cyclotomic tower: every level subgroup
`zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) n` is a topological $\mathbb{Z}_p$-group. -/
theorem isZpTopologicalGroup_zpGaloisLevel_ratCyclotomic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsZpTopologicalGroup p (zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) n).toSubgroup :=
  IsZpExtension.isZpTopologicalGroup_zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) n

section CanonicalFiltration

variable (p : ℕ) [hp : Fact p.Prime]

/-- The canonical $n$-th open normal subgroup $\Gamma_n \trianglelefteq \Gamma$ of index $p^n$ in
any topological $\mathbb{Z}_p$-group $\Gamma$, independent of the chosen topological isomorphism
$\Gamma \simeq_{\mathrm{top}} \mathbb{Z}_p$. -/
@[expose] noncomputable def zpGroupLevel {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (hΓ : IsZpTopologicalGroup p Γ) (n : ℕ) : OpenNormalSubgroup Γ :=
  (padicIntLevel p n).comap hΓ.some.toMulEquiv.toMonoidHom hΓ.some.continuous

/-- Generator-independence of `zpGroupLevel`: for *every* topological isomorphism
$\kappa : \Gamma \simeq_{\mathrm{top}} \mathbb{Z}_p$, `zpGroupLevel p hΓ n` equals
$\kappa^{-1}(p^n \mathbb{Z}_p)$. -/
theorem zpGroupLevel_eq_comap {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (hΓ : IsZpTopologicalGroup p Γ) (κ : Γ ≃ₜ* Multiplicative ℤ_[p]) (n : ℕ) :
    zpGroupLevel p hΓ n =
      (padicIntLevel p n).comap κ.toMulEquiv.toMonoidHom κ.continuous := by
  set κ₀ := hΓ.some
  let α : Multiplicative ℤ_[p] ≃ₜ* Multiplicative ℤ_[p] := κ₀.symm.trans κ
  have hα : (padicIntLevel p n).toSubgroup =
      (padicIntLevel p n).toSubgroup.comap α.toMulEquiv.toMonoidHom :=
    congrArg (fun U : OpenNormalSubgroup (Multiplicative ℤ_[p]) ↦ U.toSubgroup)
      (comap_aut_padicIntLevel p α n).symm
  apply OpenNormalSubgroup.toSubgroup_injective
  change (padicIntLevel p n).toSubgroup.comap κ₀.toMulEquiv.toMonoidHom =
    (padicIntLevel p n).toSubgroup.comap κ.toMulEquiv.toMonoidHom
  conv_lhs => rw [hα]
  ext g
  simp [α]

/-- On `Multiplicative ℤ_[p]`, `zpGroupLevel` recovers `padicIntLevel p n`. -/
@[simp]
theorem zpGroupLevel_padicInt (n : ℕ) :
    zpGroupLevel p (isZpTopologicalGroup_padicInt p) n = padicIntLevel p n := by
  rw [zpGroupLevel_eq_comap p _ (ContinuousMulEquiv.refl (Multiplicative ℤ_[p])) n]
  ext x
  rfl

/-- On `Gal(L/K)` of a $\mathbb{Z}_p$-extension, `zpGroupLevel` recovers
`zpGaloisLevel p K L n`. -/
@[simp]
theorem zpGroupLevel_gal_eq_zpGaloisLevel (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsZpExtension p K L] (n : ℕ) :
    zpGroupLevel p (IsZpExtension.isZpTopologicalGroup_gal p K L) n =
      zpGaloisLevel p K L n := by
  obtain ⟨κ⟩ := IsZpExtension.nonempty_galoisEquiv (p := p) (K := K) (L := L)
  rw [zpGroupLevel_eq_comap p _ κ n, zpGaloisLevel_eq_comap p K L κ n]

/-- At level `0`, `zpGroupLevel p hΓ 0` is the whole group `⊤`. -/
@[simp]
theorem zpGroupLevel_zero {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (hΓ : IsZpTopologicalGroup p Γ) :
    zpGroupLevel p hΓ 0 = ⊤ := by
  refine SetLike.ext fun g ↦ ⟨fun _ ↦ OpenNormalSubgroup.mem_top g, fun _ ↦ ?_⟩
  change hΓ.some g ∈ padicIntLevel p 0
  rw [mem_padicIntLevel_iff]
  simp

/-- Antitonicity of `zpGroupLevel`: $\Gamma_n \le \Gamma_m \iff m \le n$. -/
@[simp]
theorem zpGroupLevel_le_iff {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (hΓ : IsZpTopologicalGroup p Γ) {m n : ℕ} :
    zpGroupLevel p hΓ n ≤ zpGroupLevel p hΓ m ↔ m ≤ n := by
  set κ := hΓ.some
  constructor
  · intro h
    rw [← padicIntClosedLevel_le_iff p]
    intro x hx
    obtain ⟨g, rfl⟩ := κ.surjective x
    have hgn : g ∈ zpGroupLevel p hΓ n := by
      change κ g ∈ padicIntLevel p n
      exact (mem_padicIntLevel_iff p n).mpr ((mem_padicIntClosedLevel_iff p).mp hx)
    have hgm : κ g ∈ padicIntLevel p m := h hgn
    exact (mem_padicIntClosedLevel_iff p).mpr ((mem_padicIntLevel_iff p m).mp hgm)
  · intro hmn g hg
    change κ g ∈ padicIntLevel p m
    have hgn : (p : ℤ_[p]) ^ n ∣ (κ g).toAdd := (mem_padicIntLevel_iff p n).mp hg
    exact (mem_padicIntLevel_iff p m).mpr ((pow_dvd_pow (p : ℤ_[p]) hmn).trans hgn)

/-- The index $[\Gamma : \Gamma_n]$ of `zpGroupLevel p hΓ n` equals $p^n$. -/
@[simp]
theorem index_zpGroupLevel {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (hΓ : IsZpTopologicalGroup p Γ) (n : ℕ) :
    (zpGroupLevel p hΓ n).toSubgroup.index = p ^ n := by
  change ((padicIntLevel p n).toSubgroup.comap hΓ.some.toMulEquiv.toMonoidHom).index = p ^ n
  rw [Subgroup.index_comap_of_surjective _ hΓ.some.surjective, index_padicIntLevel]

/-- The intersection $\bigcap_{n \in \mathbb{N}} \Gamma_n$ in $\Gamma$ is trivial (`⊥`). -/
@[simp]
theorem iInf_zpGroupLevel {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (hΓ : IsZpTopologicalGroup p Γ) :
    (⨅ n : ℕ, (zpGroupLevel p hΓ n).toSubgroup) = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr ?_
  have hmem : hΓ.some g ∈ ⨅ n : ℕ, (padicIntLevel p n).toSubgroup :=
    Subgroup.mem_iInf.mpr fun n ↦ Subgroup.mem_iInf.mp hg n
  rw [iInf_padicIntLevel p, Subgroup.mem_bot] at hmem
  exact hΓ.some.injective (hmem.trans (map_one hΓ.some).symm)

/-- Every canonical level subgroup `(zpGroupLevel p hΓ n).toSubgroup` of a topological
$\mathbb{Z}_p$-group is again a topological $\mathbb{Z}_p$-group. -/
theorem isZpTopologicalGroup_zpGroupLevel {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (hΓ : IsZpTopologicalGroup p Γ) (n : ℕ) :
    IsZpTopologicalGroup p (zpGroupLevel p hΓ n).toSubgroup :=
  IsZpTopologicalGroup.openSubgroup hΓ (zpGroupLevel p hΓ n).toOpenSubgroup

end CanonicalFiltration

end ZpTopologicalGroups

/-! ### 2. Topological generators, $\mathrm{cd}_p(\Gamma) = 1$, and vanishing of $H^2(\Gamma, M)$ -/

section TopologicalGenerators

/-- An element $\gamma \in \Gamma$ of a topological group is a *topological generator*
(`IsTopologicalGenerator γ`) if the subgroup it generates is dense in $\Gamma$. -/
@[expose] def IsTopologicalGenerator {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (γ : Γ) : Prop :=
  (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤

/-- Definitional unfolding of `IsTopologicalGenerator`. -/
theorem isTopologicalGenerator_def {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (γ : Γ) :
    IsTopologicalGenerator γ ↔ (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤ :=
  Iff.rfl

/-- `Multiplicative.ofAdd (1 : ℤ_[p])` is a topological generator of `Multiplicative ℤ_[p]`. -/
@[simp]
theorem isTopologicalGenerator_ofAdd_one (p : ℕ) [Fact p.Prime] :
    IsTopologicalGenerator (Multiplicative.ofAdd (1 : ℤ_[p])) := by
  rw [isTopologicalGenerator_def]
  exact topologicallyGenerates_ofAdd_one_padicInt p

/-- Transport of `IsTopologicalGenerator` along a `ContinuousMulEquiv`. -/
theorem IsTopologicalGenerator.map {Γ₁ : Type u} {Γ₂ : Type v}
    [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
    [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂]
    (e : Γ₁ ≃ₜ* Γ₂) {γ : Γ₁} (hγ : IsTopologicalGenerator γ) :
    IsTopologicalGenerator (e γ) := by
  rw [isTopologicalGenerator_def] at hγ ⊢
  refine eq_top_iff.mpr fun y _ ↦ ?_
  let K₂ : Subgroup Γ₂ := (Subgroup.closure ({e γ} : Set Γ₂)).topologicalClosure
  let K₁ : Subgroup Γ₁ := K₂.comap e.toMulEquiv.toMonoidHom
  have hClosed₁ : IsClosed (K₁ : Set Γ₁) :=
    (Subgroup.isClosed_topologicalClosure _).preimage e.continuous
  have hγMem : γ ∈ K₁ :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_singleton (e γ)))
  have hle : (Subgroup.closure ({γ} : Set Γ₁)).topologicalClosure ≤ K₁ :=
    Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hγMem)) hClosed₁
  rw [hγ] at hle
  have hMem₁ : e.symm y ∈ K₁ := hle (Subgroup.mem_top (e.symm y))
  have hMem₂ : e (e.symm y) ∈ K₂ := hMem₁
  rwa [e.apply_symm_apply] at hMem₂

/-- For any topological isomorphism $e : \Gamma \simeq_{\mathrm{top}} \mathbb{Z}_p$, the preimage
$e^{-1}(\mathrm{ofAdd}\, 1)$ is a topological generator of $\Gamma$. -/
theorem isTopologicalGenerator_symm_ofAdd_one {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (e : Γ ≃ₜ* Multiplicative ℤ_[p]) :
    IsTopologicalGenerator (e.symm (Multiplicative.ofAdd (1 : ℤ_[p]))) :=
  (isTopologicalGenerator_ofAdd_one p).map e.symm

/-- Every topological $\mathbb{Z}_p$-group admits a topological generator. -/
theorem IsZpTopologicalGroup.exists_isTopologicalGenerator {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ) :
    ∃ γ : Γ, IsTopologicalGenerator γ := by
  obtain ⟨e⟩ := hΓ
  exact ⟨e.symm (Multiplicative.ofAdd (1 : ℤ_[p])), isTopologicalGenerator_symm_ofAdd_one e⟩

/-- Concrete arithmetic witness: `Gal(↥(ratCyclotomicZpExtension p)/ℚ)` admits a topological
generator for every prime $p$. -/
theorem exists_isTopologicalGenerator_ratCyclotomic (p : ℕ) [Fact p.Prime] :
    ∃ γ : Gal(↥(ratCyclotomicZpExtension p)/ℚ), IsTopologicalGenerator γ :=
  IsZpTopologicalGroup.exists_isTopologicalGenerator
    (isZpTopologicalGroup_ratCyclotomicZpExtension p)

end TopologicalGenerators

section CohomologicalDimensionAndH2

/-- **The $p$-cohomological dimension of $\mathbb{Z}_p$ is at most one**:
$\mathrm{cd}_p(\mathrm{Multiplicative}\,\mathbb{Z}_p) \le 1$, deduced from the topological
isomorphism `TauCeti.freeProP.equivPadicInt p PUnit` with the free pro-$p$ group on one generator
and `TauCeti.freeProP.cohomologicalDimensionAt_le_one`. -/
theorem cohomologicalDimensionAt_padicInt_le_one (p : ℕ) [hp : Fact p.Prime] :
    cohomologicalDimensionAt.{0} p (Multiplicative ℤ_[p]) ≤ 1 := by
  rw [← cohomologicalDimensionAt_congr (freeProP.equivPadicInt p PUnit)]
  exact freeProP.cohomologicalDimensionAt_le_one hp.out.ne_zero

/-- Every topological $\mathbb{Z}_p$-group $\Gamma : \mathrm{Type}\, u$ is topologically isomorphic
in its own universe to the free pro-$p$ group `freeProP p (ULift.{u} Unit)` on one generator. -/
theorem IsZpTopologicalGroup.nonempty_continuousMulEquiv_freeProP
    {p : ℕ} [Fact p.Prime] {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ) :
    Nonempty (Γ ≃ₜ* freeProP p (ULift.{u} Unit)) := by
  let _ : CompactSpace Γ := IsZpTopologicalGroup.compactSpace hΓ
  let _ : TotallyDisconnectedSpace Γ := IsZpTopologicalGroup.totallyDisconnectedSpace hΓ
  have hProP : IsProP p Γ := IsZpTopologicalGroup.isProP hΓ
  obtain ⟨e⟩ := id hΓ
  let γ : Γ := e.symm (Multiplicative.ofAdd (1 : ℤ_[p]))
  have hgen : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤ :=
    (isTopologicalGenerator_def γ).mp (isTopologicalGenerator_symm_ofAdd_one e)
  have hne : γ ≠ 1 := by
    intro h1
    have h0 : (1 : ℤ_[p]) = 0 := by
      simpa [γ] using congrArg (fun u ↦ (e u).toAdd) h1
    exact one_ne_zero h0
  exact freeProP.nonempty_continuousMulEquiv_of_not_isOfFinOrder
    (X := ULift.{u} Unit) hProP hgen
    (IsZpTopologicalGroup.not_isOfFinOrder_of_ne_one hΓ hne)

/-- **Cohomological dimension bound $\mathrm{cd}_p(\Gamma) \le 1$**: for every topological
$\mathbb{Z}_p$-group $\Gamma : \mathrm{Type}\, u$, `cohomologicalDimensionAt.{u} p Γ ≤ 1`. -/
theorem cohomologicalDimensionAt_le_one_of_isZpTopologicalGroup
    {p : ℕ} [hp : Fact p.Prime] {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (hΓ : IsZpTopologicalGroup p Γ) :
    cohomologicalDimensionAt.{u} p Γ ≤ 1 := by
  obtain ⟨ef⟩ := IsZpTopologicalGroup.nonempty_continuousMulEquiv_freeProP hΓ
  rw [cohomologicalDimensionAt_congr ef]
  exact freeProP.cohomologicalDimensionAt_le_one hp.out.ne_zero

/-- Nonvanishing of `cohomologicalDimensionAt.{u} p Γ` for any topological $\mathbb{Z}_p$-group
$\Gamma$, witnessed by the surjective continuous mod-$p$ reduction character on
`ULift.{u} (ZMod p)`. -/
theorem cohomologicalDimensionAt_ne_zero_of_isZpTopologicalGroup
    {p : ℕ} [hp : Fact p.Prime] {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (hΓ : IsZpTopologicalGroup p Γ) :
    cohomologicalDimensionAt.{u} p Γ ≠ 0 := by
  intro hcd0
  obtain ⟨e⟩ := id hΓ
  let A : Type u := ULift.{u} (ZMod p)
  let instTopA : TopologicalSpace A := ⊥
  have instDiscA : DiscreteTopology A := ⟨rfl⟩
  let instActA : DistribMulAction Γ A :=
    { smul _ a := a
      one_smul _ := rfl
      mul_smul _ _ _ := rfl
      smul_zero _ := rfl
      smul_add _ _ _ := rfl }
  have instContA : ContinuousSMul Γ A := ⟨continuous_snd⟩
  have htrivA : ∀ (g : Γ) (a : A), g • a = a := fun _ _ ↦ rfl
  have hcardA : Nat.card A = p ^ 1 := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_zmod, pow_one]
  have hAP : IsAddPGroup p A := IsAddPGroup.of_card hcardA
  have hSubCont : Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ Γ A)) :=
    (cohomologicalDimensionAt_eq_zero_iff p Γ).mp hcd0 A hAP 1 zero_lt_one
  let φ : Γ →ₜ* Multiplicative A :=
    { toFun g := Multiplicative.ofAdd (ULift.up (PadicInt.toZMod (e g).toAdd))
      map_one' := by
        change Multiplicative.ofAdd (ULift.up (PadicInt.toZMod (e 1).toAdd)) = 1
        rw [map_one, toAdd_one, map_zero]
        rfl
      map_mul' g₁ g₂ := by
        change Multiplicative.ofAdd (ULift.up (PadicInt.toZMod (e (g₁ * g₂)).toAdd)) = _
        rw [map_mul, toAdd_mul, map_add]
        rfl
      continuous_toFun :=
        (continuous_of_discreteTopology
          (f := fun z : ZMod p ↦ Multiplicative.ofAdd (ULift.up.{u} z))).comp
          ((PadicInt.continuous_toZMod (p := p)).comp (continuous_toAdd.comp e.continuous)) }
  let c₁ : H1 Γ A := (H1EquivOfSmulEqSelf htrivA).symm (Additive.ofMul φ)
  have hc₁_zero : c₁ = 0 :=
    (explicitH1AddEquivContinuousCohomology Γ A).injective
      (hSubCont.elim (explicitH1AddEquivContinuousCohomology Γ A c₁)
        (explicitH1AddEquivContinuousCohomology Γ A 0))
  have hφ0 : Additive.ofMul φ = 0 := by
    have hsym := congrArg (H1EquivOfSmulEqSelf htrivA) hc₁_zero
    rwa [AddEquiv.apply_symm_apply, map_zero] at hsym
  have heval := DFunLike.congr_fun (Additive.ofMul.injective hφ0)
    (e.symm (Multiplicative.ofAdd (1 : ℤ_[p])))
  let _ : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hraw := congrArg (fun z : Multiplicative A ↦ (Multiplicative.toAdd z).down) heval
  simp [φ] at hraw

/-- **Exact $p$-cohomological dimension $\mathrm{cd}_p(\Gamma) = 1$**: every topological
$\mathbb{Z}_p$-group has exact $p$-cohomological dimension $1$. -/
theorem cohomologicalDimensionAt_eq_one_of_isZpTopologicalGroup
    {p : ℕ} [Fact p.Prime] {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (hΓ : IsZpTopologicalGroup p Γ) :
    cohomologicalDimensionAt.{u} p Γ = 1 := by
  refine le_antisymm (cohomologicalDimensionAt_le_one_of_isZpTopologicalGroup hΓ) ?_
  exact Order.one_le_iff_ne_zero.mpr (cohomologicalDimensionAt_ne_zero_of_isZpTopologicalGroup hΓ)

/-- In particular, $\mathrm{cd}_p(\mathrm{Multiplicative}\,\mathbb{Z}_p) = 1$. -/
@[scoped simp]
theorem cohomologicalDimensionAt_padicInt_eq_one (p : ℕ) [Fact p.Prime] :
    cohomologicalDimensionAt.{0} p (Multiplicative ℤ_[p]) = 1 :=
  cohomologicalDimensionAt_eq_one_of_isZpTopologicalGroup (isZpTopologicalGroup_padicInt p)

private theorem subsingleton_H2_of_isZpTopologicalGroup_sameUniv
    {p : ℕ} [Fact p.Prime] {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ)
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] (hM : IsAddPGroup p M) :
    Subsingleton (H2 Γ M) := by
  let _ : CompactSpace Γ := IsZpTopologicalGroup.compactSpace hΓ
  have hcd : CohomologicalDimensionLE.{u} p Γ 1 :=
    (cohomologicalDimensionAt_le_iff p Γ 1).mp
      (cohomologicalDimensionAt_le_one_of_isZpTopologicalGroup hΓ)
  let _ : Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ Γ M)) :=
    cohomologicalDimensionLE_iff.mp hcd M hM 2 one_lt_two
  exact (explicitH2AddEquivContinuousCohomology Γ M).toEquiv.subsingleton

/-- **Degree-two cohomology vanishing $H^2(\Gamma, M) = 0$ for $\mathbb{Z}_p$-groups**: for *every*
topological $\mathbb{Z}_p$-group $\Gamma : \mathrm{Type}\, u$ and *every* discrete $p$-primary
torsion continuous $\Gamma$-module $M : \mathrm{Type}\, v$ (`IsAddPGroup p M`, finite or infinite,
in independent universes $u$ and $v$), `Subsingleton (H2 Γ M)` holds. -/
theorem subsingleton_H2_of_isZpTopologicalGroup
    {p : ℕ} [Fact p.Prime] {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ)
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] (hM : IsAddPGroup p M) :
    Subsingleton (H2 Γ M) := by
  let Γ' : Type (max u v) := ULift.{v} Γ
  let M' : Type (max u v) := ULift.{u} M
  let instTopM' : TopologicalSpace M' := ⊥
  have instDiscM' : DiscreteTopology M' := ⟨rfl⟩
  let instActM' : DistribMulAction Γ' M' :=
    { smul g m := ULift.up (g.down • m.down)
      one_smul m := congrArg ULift.up (one_smul Γ m.down)
      mul_smul g h m := congrArg ULift.up (mul_smul g.down h.down m.down)
      smul_zero _ := congrArg ULift.up (smul_zero _)
      smul_add g x y := congrArg ULift.up (smul_add g.down x.down y.down) }
  have instContSMulM' : ContinuousSMul Γ' M' := by
    refine ⟨continuous_prod_of_discrete_right.mpr fun m ↦ ?_⟩
    exact continuous_of_discreteTopology.comp
      ((continuous_id.smul continuous_const : Continuous fun g : Γ ↦ g • m.down).comp
        continuous_uliftDown)
  let eG : Γ' ≃ₜ* Γ := ContinuousMulEquiv.ulift
  have hΓ' : IsZpTopologicalGroup p Γ' :=
    IsZpTopologicalGroup.of_continuousMulEquiv eG hΓ
  have hM' : IsAddPGroup p M' := by
    intro x
    obtain ⟨k, hk⟩ := hM x.down
    refine ⟨k, ?_⟩
    change ULift.up (p ^ k • x.down) = ULift.up 0
    rw [hk]
  let _ : Subsingleton (H2 Γ' M') :=
    subsingleton_H2_of_isZpTopologicalGroup_sameUniv hΓ' M' hM'
  let eAdd : M' ≃+ M := AddEquiv.ulift
  let hEquiv2 : H2 Γ' M' ≃+ H2 Γ M :=
    explicitMap2Equiv Γ' M' Γ M eG.symm eAdd
      continuous_of_discreteTopology continuous_of_discreteTopology fun g m ↦ by
        dsimp only [eG]
        rw [ContinuousMulEquiv.ulift_symm_apply]
        rfl
  exact hEquiv2.symm.toEquiv.subsingleton

/-- Specialization of $H^2 = 0$ to `Multiplicative ℤ_[p]` on any discrete $p$-primary module. -/
theorem subsingleton_H2_padicInt {p : ℕ} [Fact p.Prime]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (Multiplicative ℤ_[p]) M] [ContinuousSMul (Multiplicative ℤ_[p]) M]
    (hM : IsAddPGroup p M) :
    Subsingleton (H2 (Multiplicative ℤ_[p]) M) :=
  subsingleton_H2_of_isZpTopologicalGroup (isZpTopologicalGroup_padicInt p) M hM

/-- Specialization of $H^2 = 0$ to `Gal(L/K)` of any $\mathbb{Z}_p$-extension $L / K$. -/
theorem subsingleton_H2_gal_of_isZpExtension (p : ℕ) [Fact p.Prime]
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsZpExtension p K L]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Gal(L/K) M] [ContinuousSMul Gal(L/K) M] (hM : IsAddPGroup p M) :
    Subsingleton (H2 Gal(L/K) M) :=
  subsingleton_H2_of_isZpTopologicalGroup (IsZpExtension.isZpTopologicalGroup_gal p K L) M hM

end CohomologicalDimensionAndH2

/-! ### 3. Procyclic invariants-coinvariants sequence and uniform $H^1$ cardinality identity -/

section ProcyclicCohomology

section InvariantsCoinvariants

/-- The augmentation difference endomorphism $\gamma - 1 : M \to_+ M$, sending $m \mapsto
\gamma \cdot m - m$. -/
@[expose]
def smulSubIdHom {Γ : Type u} [Group Γ] (M : Type v) [AddCommGroup M] [DistribMulAction Γ M]
    (γ : Γ) : M →+ M where
  toFun m := γ • m - m
  map_zero' := by simp
  map_add' x y := by
    rw [smul_add]
    abel

/-- Pointwise evaluation of `smulSubIdHom M γ`. -/
@[simp]
theorem smulSubIdHom_apply {Γ : Type u} [Group Γ] (M : Type v) [AddCommGroup M]
    [DistribMulAction Γ M] (γ : Γ) (m : M) :
    smulSubIdHom M γ m = γ • m - m :=
  rfl

/-- `smulSubIdHom M γ m` agrees with the degree-zero coboundary `d0 Γ M m` evaluated at `γ`. -/
theorem smulSubIdHom_eq_d0_apply {Γ : Type u} [Group Γ]
    (M : Type v) [AddCommGroup M] [DistribMulAction Γ M] (γ : Γ) (m : M) :
    smulSubIdHom M γ m = d0 Γ M m γ := by
  rw [smulSubIdHom_apply, d0_apply]

/-- The coinvariant subgroup $(\gamma - 1) M = \mathrm{im}(\mathrm{smulSubIdHom}\, M\, \gamma) \le
M$ attached to an element $\gamma \in \Gamma$. -/
@[expose] def coinvariantSubgroup {Γ : Type u} [Group Γ] (M : Type v) [AddCommGroup M]
    [DistribMulAction Γ M] (γ : Γ) : AddSubgroup M :=
  (smulSubIdHom M γ).range

/-- Membership in `coinvariantSubgroup M γ`. -/
theorem mem_coinvariantSubgroup_iff {Γ : Type u} [Group Γ] (M : Type v) [AddCommGroup M]
    [DistribMulAction Γ M] {γ : Γ} {x : M} :
    x ∈ coinvariantSubgroup M γ ↔ ∃ m : M, γ • m - m = x :=
  Iff.rfl

/-- Right-middle exactness at $M$ in $0 \to H^0(\Gamma, M) \to M \xrightarrow{\gamma - 1} M \to
M / (\gamma - 1) M \to 0$. -/
theorem exact_smulSubIdHom_coinvariants {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    [DistribMulAction Γ M] (γ : Γ) :
    Function.Exact (smulSubIdHom M γ) (QuotientAddGroup.mk' (coinvariantSubgroup M γ)) := by
  rw [AddMonoidHom.exact_iff, QuotientAddGroup.ker_mk']
  rfl

section TopologicalInvariants

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction Γ M] [ContinuousSMul Γ M]

/-- When $\gamma$ topologically generates $\Gamma$ and $M$ is a discrete continuous $\Gamma$-module,
an element $m \in M$ is fixed by all of $\Gamma$ if and only if $\gamma \cdot m = m$. -/
theorem mem_H0_iff_smul_eq_self {γ : Γ} (hγ : IsTopologicalGenerator γ) {m : M} :
    m ∈ H0 Γ M ↔ γ • m = m := by
  refine ⟨fun hm ↦ (FixedPoints.mem_addSubgroup Γ M m).mp hm γ, fun hfix ↦ ?_⟩
  refine (FixedPoints.mem_addSubgroup Γ M m).mpr fun g ↦ ?_
  let stab : Subgroup Γ := MulAction.stabilizer Γ m
  have hClosed : IsClosed (stab : Set Γ) := by
    have hset : (stab : Set Γ) = (fun x : Γ ↦ x • m) ⁻¹' ({m} : Set M) := rfl
    rw [hset]
    exact isClosed_singleton.preimage (continuous_id.smul continuous_const)
  have hle : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure ≤ stab :=
    Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hfix)) hClosed
  rw [(isTopologicalGenerator_def γ).mp hγ] at hle
  exact hle (Subgroup.mem_top g)

/-- **Kernel of $\gamma - 1$ equals $H^0(\Gamma, M)$**: for any topological generator
$\gamma \in \Gamma$ and discrete continuous $\Gamma$-module $M$,
`(smulSubIdHom M γ).ker = H0 Γ M`. -/
theorem ker_smulSubIdHom_eq_H0 {γ : Γ} (hγ : IsTopologicalGenerator γ) :
    (smulSubIdHom M γ).ker = H0 Γ M := by
  ext m
  rw [AddMonoidHom.mem_ker, smulSubIdHom_apply, sub_eq_zero, mem_H0_iff_smul_eq_self hγ]

/-- Left exactness at $M$ in $0 \to H^0(\Gamma, M) \to M \xrightarrow{\gamma - 1} M \to
M / (\gamma - 1) M \to 0$. -/
theorem exact_H0_smulSubIdHom {γ : Γ} (hγ : IsTopologicalGenerator γ) :
    Function.Exact (H0 Γ M).subtype (smulSubIdHom M γ) := by
  rw [AddMonoidHom.exact_iff, ker_smulSubIdHom_eq_H0 hγ, AddSubgroup.range_subtype]

/-- **Finite Herbrand Invariants-Coinvariants Cardinality Identity**: for any topological generator
$\gamma \in \Gamma$ and any *finite* discrete continuous $\Gamma$-module $M$,
$|M / (\gamma - 1) M| = |H^0(\Gamma, M)|$. -/
theorem natCard_coinvariants_eq_natCard_H0 [Finite M] {γ : Γ}
    (hγ : IsTopologicalGenerator γ) :
    Nat.card (M ⧸ coinvariantSubgroup M γ) = Nat.card (H0 Γ M) := by
  set f := smulSubIdHom M γ
  have h1 : Nat.card M = Nat.card (M ⧸ f.ker) * Nat.card f.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have h2 : Nat.card M = Nat.card (M ⧸ coinvariantSubgroup M γ) *
      Nat.card (coinvariantSubgroup M γ) :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (coinvariantSubgroup M γ)
  have hIso : Nat.card (M ⧸ f.ker) = Nat.card (coinvariantSubgroup M γ) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [hIso, ker_smulSubIdHom_eq_H0 hγ, mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h2.symm.trans h1)

end TopologicalInvariants

end InvariantsCoinvariants

section CocycleEvaluation

/-- Evaluation homomorphism `Z1 Γ M →+ M` at a chosen group element $\gamma \in \Gamma$. -/
@[expose] def evalZ1Hom {Γ : Type u} [Monoid Γ] [TopologicalSpace Γ]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribSMul Γ M] (γ : Γ) : Z1 Γ M →+ M where
  toFun c := (c : Γ → M) γ
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Pointwise evaluation of `evalZ1Hom M γ`. -/
@[simp]
theorem evalZ1Hom_apply {Γ : Type u} [Monoid Γ] [TopologicalSpace Γ]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribSMul Γ M] (γ : Γ) (c : Z1 Γ M) :
    evalZ1Hom M γ c = (c : Γ → M) γ :=
  rfl

/-- **Uniqueness of continuous $1$-cocycles on a topological generator**: when $\gamma$
topologically generates $\Gamma$ and $M$ is discrete, `evalZ1Hom M γ : Z1 Γ M →+ M` is
injective. -/
theorem evalZ1Hom_injective {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] {γ : Γ} (hγ : IsTopologicalGenerator γ) :
    Function.Injective (evalZ1Hom M γ) := by
  rw [injective_iff_map_eq_zero]
  intro c hc0
  obtain ⟨hcont, hcoc⟩ := mem_Z1_iff.mp c.2
  let zeroSub : Subgroup Γ :=
    { carrier := {g : Γ | (c : Γ → M) g = 0}
      one_mem' := map_one_of_mem_Z1 c.2
      mul_mem' := by
        intro g h hg hh
        change (c : Γ → M) (g * h) = 0
        rw [hcoc g h, hh, hg, smul_zero, add_zero]
      inv_mem' := by
        intro g hg
        change (c : Γ → M) g⁻¹ = 0
        have h1 : (c : Γ → M) (g⁻¹ * g) = 0 := by
          rw [inv_mul_cancel]
          exact map_one_of_mem_Z1 c.2
        have hg' : (c : Γ → M) g = 0 := hg
        rw [hcoc g⁻¹ g, hg', smul_zero, zero_add] at h1
        exact h1 }
  have hClosed : IsClosed (zeroSub : Set Γ) :=
    isClosed_singleton.preimage hcont
  have hle : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure ≤ zeroSub :=
    Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hc0)) hClosed
  rw [(isTopologicalGenerator_def γ).mp hγ] at hle
  exact Subtype.ext (funext fun g ↦ hle (Subgroup.mem_top g))

/-- Surjectivity of cocycle evaluation at `Multiplicative.ofAdd (1 : ℤ_[p])` onto any finite
discrete $p$-primary continuous `Multiplicative ℤ_[p]`-module $M$: for every $m_0 \in M$, the
geometric sum $S(r) = \sum_{j < r} \gamma_0^j \cdot m_0$ becomes periodic modulo $p^{k + d + 1}$
once $\gamma_0^{p^k}$ acts trivially and $p^d$ annihilates $M$, descending via
`PadicInt.toZModPow` to a continuous $1$-cocycle taking value $m_0$ at $\gamma_0$. -/
theorem padicIntEvalZ1_surjective {p : ℕ} [hp : Fact p.Prime]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (Multiplicative ℤ_[p]) M] [ContinuousSMul (Multiplicative ℤ_[p]) M]
    [Finite M] (hM : IsAddPGroup p M) :
    Function.Surjective (evalZ1Hom M (Multiplicative.ofAdd (1 : ℤ_[p]))) := by
  intro m₀
  set γ₀ : Multiplicative ℤ_[p] := Multiplicative.ofAdd (1 : ℤ_[p])
  -- 1. Find congruence level `p^k ℤ_p` acting trivially on the finite discrete module `M`.
  let kerAct : Subgroup (Multiplicative ℤ_[p]) :=
    (MulAction.toPermHom (Multiplicative ℤ_[p]) M).ker
  have hKerEq : (kerAct : Set (Multiplicative ℤ_[p])) =
      ⋂ m : M, (fun g : Multiplicative ℤ_[p] ↦ g • m) ⁻¹' ({m} : Set M) := by
    ext g
    simp only [kerAct, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Equiv.Perm.ext_iff]
    rfl
  have hKerOpen : IsOpen (kerAct : Set (Multiplicative ℤ_[p])) := by
    rw [hKerEq]
    exact isOpen_iInter_of_finite fun m ↦
      (isOpen_discrete ({m} : Set M)).preimage (continuous_id.smul continuous_const)
  obtain ⟨k, hk⟩ := exists_padicIntLevel_le p ⟨kerAct, hKerOpen⟩
  have hActTrivK : ∀ g ∈ padicIntLevel p k, ∀ m : M, g • m = m := by
    intro g hg m
    have hgk : MulAction.toPermHom (Multiplicative ℤ_[p]) M g = 1 := hk hg
    exact Equiv.Perm.ext_iff.mp hgk m
  -- 2. Since `M` is a finite `p`-group, a uniform power `p^d` annihilates `M`.
  let _ : Fintype M := Fintype.ofFinite M
  let d : ℕ := Finset.univ.sup fun x : M ↦ (hM x).choose
  have hKillM : ∀ x : M, (p ^ d) • x = 0 := by
    intro x
    set kx := (hM x).choose
    have hkx : (p ^ kx) • x = 0 := (hM x).choose_spec
    have hle : kx ≤ d := Finset.le_sup (f := fun y : M ↦ (hM y).choose) (Finset.mem_univ x)
    have hpow : p ^ d = p ^ (d - kx) * p ^ kx := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul, hkx, smul_zero]
  -- 3. Work at level `N = k + d + 1 ≥ 1`.
  let N : ℕ := k + d + 1
  have hkN : k ≤ N := by omega
  have hActTrivN : ∀ g ∈ padicIntLevel p N, ∀ m : M, g • m = m := fun g hg m ↦
    hActTrivK g ((mem_padicIntLevel_iff p k).mpr
      ((pow_dvd_pow (p : ℤ_[p]) hkN).trans ((mem_padicIntLevel_iff p N).mp hg))) m
  have hγPowMem : ∀ e : ℕ, γ₀ ^ (p ^ e) ∈ padicIntLevel p e := by
    intro e
    rw [mem_padicIntLevel_iff]
    have htoAdd : (γ₀ ^ (p ^ e)).toAdd = (p : ℤ_[p]) ^ e := by
      simp [γ₀, toAdd_pow]
    rw [htoAdd]
  have hγPowK : ∀ m : M, (γ₀ ^ (p ^ k)) • m = m :=
    hActTrivK _ (hγPowMem k)
  have hγPowN : ∀ m : M, (γ₀ ^ (p ^ N)) • m = m :=
    hActTrivN _ (hγPowMem N)
  -- 4. Geometric orbital partial sums `S r = ∑_{j < r} (γ₀ ^ j) • m₀`.
  let S : ℕ → M := fun r ↦ ∑ j ∈ Finset.range r, (γ₀ ^ j) • m₀
  have hS_add : ∀ a b : ℕ, S (a + b) = S a + (γ₀ ^ a) • S b := by
    intro a b
    dsimp only [S]
    rw [Finset.sum_range_add, Finset.smul_sum]
    refine congrArg (S a + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [pow_add, mul_smul]
  have hS_mul_pk : ∀ q : ℕ, S (q * p ^ k) = q • S (p ^ k) := by
    intro q
    induction q with
    | zero => simp [S]
    | succ q ih =>
      have hmul : (q + 1) * p ^ k = q * p ^ k + p ^ k := Nat.succ_mul q (p ^ k)
      have hfixQ : (γ₀ ^ (q * p ^ k)) • S (p ^ k) = S (p ^ k) := by
        rw [mul_comm, pow_mul]
        clear ih hmul
        induction q with
        | zero => simp
        | succ t iht => rw [pow_succ', mul_smul, iht, hγPowK]
      rw [hmul, hS_add, ih, hfixQ, succ_nsmul]
  have hS_pN : S (p ^ N) = 0 := by
    have hsplit : p ^ N = (p ^ (d + 1)) * p ^ k := by
      change p ^ (k + d + 1) = (p ^ (d + 1)) * p ^ k
      rw [show k + d + 1 = (d + 1) + k by omega, pow_add]
    rw [hsplit, hS_mul_pk, pow_succ', mul_smul, hKillM, smul_zero]
  have hS_period : ∀ t r : ℕ, S (p ^ N * t + r) = S r := by
    intro t
    induction t with
    | zero =>
      intro r
      simp
    | succ t ih =>
      intro r
      have hrew : p ^ N * (t + 1) + r = p ^ N + (p ^ N * t + r) := by ring
      rw [hrew, hS_add, hS_pN, zero_add, hγPowN, ih]
  have hS_mod : ∀ a : ℕ, S (a % p ^ N) = S a := by
    intro a
    conv_rhs => rw [← Nat.div_add_mod a (p ^ N)]
    exact (hS_period (a / p ^ N) (a % p ^ N)).symm
  -- 5. Descend `S` along `PadicInt.toZModPow N` to a continuous 1-cocycle on `ℤ_[p]`.
  let cFun : Multiplicative ℤ_[p] → M := fun g ↦ S (PadicInt.toZModPow N g.toAdd).val
  have hcCont : Continuous cFun :=
    (continuous_of_discreteTopology (f := fun z : ZMod (p ^ N) ↦ S z.val)).comp
      ((PadicInt.continuous_toZModPow N).comp continuous_toAdd)
  have hcMem : cFun ∈ Z1 (Multiplicative ℤ_[p]) M := by
    refine mem_Z1_iff.mpr ⟨hcCont, fun g h ↦ ?_⟩
    set a : ℕ := (PadicInt.toZModPow N g.toAdd).val
    set b : ℕ := (PadicInt.toZModPow N h.toAdd).val
    let _ : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
    have hgh : (PadicInt.toZModPow N (g * h).toAdd).val = (a + b) % p ^ N := by
      rw [toAdd_mul, map_add, ZMod.val_add]
    have hDiffMem : (γ₀ ^ a)⁻¹ * g ∈ padicIntLevel p N := by
      rw [mem_padicIntLevel_iff, ← PadicInt.toZModPow_eq_zero_iff_dvd]
      have htoAdd : ((γ₀ ^ a)⁻¹ * g).toAdd = g.toAdd - (a : ℤ_[p]) := by
        simp [γ₀, toAdd_mul, toAdd_inv, toAdd_pow, sub_eq_neg_add]
      rw [htoAdd, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have hActEq : g • cFun h = (γ₀ ^ a) • cFun h := by
      have htriv := hActTrivN ((γ₀ ^ a)⁻¹ * g) hDiffMem (cFun h)
      have hmul : γ₀ ^ a * ((γ₀ ^ a)⁻¹ * g) = g := mul_inv_cancel_left (γ₀ ^ a) g
      calc g • cFun h = (γ₀ ^ a * ((γ₀ ^ a)⁻¹ * g)) • cFun h := by rw [hmul]
        _ = (γ₀ ^ a) • (((γ₀ ^ a)⁻¹ * g) • cFun h) := mul_smul _ _ _
        _ = (γ₀ ^ a) • cFun h := by rw [htriv]
    change S (PadicInt.toZModPow N (g * h).toAdd).val = g • cFun h + cFun g
    rw [hgh, hS_mod, hS_add, hActEq, add_comm]
  refine ⟨⟨cFun, hcMem⟩, ?_⟩
  have h1lt : 1 < p ^ N := one_lt_pow₀ hp.out.one_lt (by omega)
  let _ : Fact (1 < p ^ N) := ⟨h1lt⟩
  have hval1 : (PadicInt.toZModPow N (γ₀.toAdd)).val = 1 := by
    simp [γ₀, ZMod.val_one]
  change S (PadicInt.toZModPow N γ₀.toAdd).val = m₀
  rw [hval1]
  simp [S]

/-- **Procyclic $1$-cocycle evaluation isomorphism**: for *any* topological $\mathbb{Z}_p$-group
$\Gamma$, *any* topological generator $\gamma \in \Gamma$, and *any* finite discrete $p$-primary
continuous $\Gamma$-module $M$, evaluation at $\gamma$ is an additive isomorphism
$Z^1(\Gamma, M) \xrightarrow{\sim} M$. -/
@[expose] noncomputable def evalZ1Equiv {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ) {γ : Γ} (hγ : IsTopologicalGenerator γ)
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] [Finite M] (hM : IsAddPGroup p M) :
    Z1 Γ M ≃+ M := by
  refine AddEquiv.ofBijective (evalZ1Hom M γ) ⟨evalZ1Hom_injective hγ, ?_⟩
  let _ : CompactSpace Γ := IsZpTopologicalGroup.compactSpace hΓ
  let _ : TotallyDisconnectedSpace Γ := IsZpTopologicalGroup.totallyDisconnectedSpace hΓ
  have hγ_ne : γ ≠ 1 := by
    intro h1
    have htriv : (⊤ : Subgroup Γ) = ⊥ := by
      have hcl : (Subgroup.closure ({(1 : Γ)} : Set Γ)).topologicalClosure = ⊥ := by
        let _ : T2Space Γ := IsZpTopologicalGroup.t2Space hΓ
        rw [Subgroup.closure_singleton_one]
        exact isClosed_singleton.subgroup_topologicalClosure_eq
      have htop := (isTopologicalGenerator_def γ).mp hγ
      rw [h1, hcl] at htop
      exact htop.symm
    have hSub : Subsingleton Γ :=
      ⟨fun a b ↦ by
        have ha : a = 1 := Subgroup.mem_bot.mp (htriv ▸ Subgroup.mem_top a)
        have hb : b = 1 := Subgroup.mem_bot.mp (htriv ▸ Subgroup.mem_top b)
        exact ha.trans hb.symm⟩
    let _ : Nontrivial Γ := IsZpTopologicalGroup.nontrivial hΓ
    exact not_subsingleton Γ hSub
  have hProP : IsProP p Γ := IsZpTopologicalGroup.isProP hΓ
  let e : Multiplicative ℤ_[p] ≃ₜ* Γ :=
    hProP.padicPowEquiv ((isTopologicalGenerator_def γ).mp hγ)
      (IsZpTopologicalGroup.not_isOfFinOrder_of_ne_one hΓ hγ_ne)
  have he1 : e (Multiplicative.ofAdd (1 : ℤ_[p])) = γ := by
    rw [IsProP.padicPowEquiv_apply, toAdd_ofAdd]
    exact hProP.padicPow_one γ
  intro m₀
  let instActZp : DistribMulAction (Multiplicative ℤ_[p]) M :=
    DistribMulAction.compHom M (e : Multiplicative ℤ_[p] →* Γ)
  have instContZp : ContinuousSMul (Multiplicative ℤ_[p]) M :=
    ⟨(continuous_smul (M := Γ) (X := M)).comp
      ((e.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨c₀, hc₀⟩ := padicIntEvalZ1_surjective M hM m₀
  let c : Z1 Γ M := cocyclesMap1 (Multiplicative ℤ_[p]) M Γ M e.symm (AddMonoidHom.id M)
    continuous_id (fun g m ↦ by
      change e (e.symm g) • m = g • m
      rw [e.apply_symm_apply]) c₀
  refine ⟨c, ?_⟩
  change (c : Γ → M) γ = m₀
  rw [cocyclesMap1_apply, AddMonoidHom.id_apply]
  have hsymm : (e.symm : Γ →ₜ* Multiplicative ℤ_[p]) γ = Multiplicative.ofAdd (1 : ℤ_[p]) :=
    e.symm_apply_eq.mpr he1.symm
  rw [hsymm]
  exact hc₀

/-- Pointwise evaluation of `evalZ1Equiv`. -/
@[simp]
theorem evalZ1Equiv_apply {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ) {γ : Γ} (hγ : IsTopologicalGenerator γ)
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] [Finite M] (hM : IsAddPGroup p M)
    (c : Z1 Γ M) :
    evalZ1Equiv hΓ hγ M hM c = (c : Γ → M) γ :=
  rfl

/-- Under evaluation at a topological generator $\gamma$, a continuous $1$-cocycle $c \in
Z^1(\Gamma, M)$ is a $1$-coboundary if and only if $c(\gamma) \in (\gamma - 1) M$. -/
theorem mem_B1_iff_eval_mem_coinvariantSubgroup {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ]
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {γ : Γ} (hγ : IsTopologicalGenerator γ)
    (c : Z1 Γ M) :
    (c : Γ → M) ∈ B1 Γ M ↔ (c : Γ → M) γ ∈ coinvariantSubgroup M γ := by
  refine ⟨fun hb ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := mem_B1_iff.mp hb
    exact ⟨m, hm γ⟩
  · have hb_mem : d0 Γ M m ∈ B1 Γ M := d0_mem_B1 m
    let b : Z1 Γ M := ⟨d0 Γ M m, B1_le_Z1 Γ M hb_mem⟩
    have hEqEval : evalZ1Hom M γ c = evalZ1Hom M γ b := by
      change (c : Γ → M) γ = d0 Γ M m γ
      rw [d0_apply, ← hm, smulSubIdHom_apply]
    have hEq : c = b := evalZ1Hom_injective hγ hEqEval
    rw [hEq]
    exact hb_mem

/-- **Procyclic $H^1$ coinvariant isomorphism**: for any topological $\mathbb{Z}_p$-group $\Gamma$,
topological generator $\gamma \in \Gamma$, and finite discrete $p$-primary continuous
$\Gamma$-module $M$, cocycle evaluation at $\gamma$ descends to an additive isomorphism
$H^1(\Gamma, M) \simeq_+ M / (\gamma - 1) M$. -/
@[expose] noncomputable def H1EquivCoinvariants {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ) {γ : Γ} (hγ : IsTopologicalGenerator γ)
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] [Finite M] (hM : IsAddPGroup p M) :
    H1 Γ M ≃+ (M ⧸ coinvariantSubgroup M γ) := by
  let φ : Z1 Γ M →+ (M ⧸ coinvariantSubgroup M γ) :=
    (QuotientAddGroup.mk' (coinvariantSubgroup M γ)).comp (evalZ1Equiv hΓ hγ M hM).toAddMonoidHom
  have hsurj : Function.Surjective φ :=
    (QuotientAddGroup.mk'_surjective (coinvariantSubgroup M γ)).comp
      (evalZ1Equiv hΓ hγ M hM).surjective
  have hker : (B1 Γ M).addSubgroupOf (Z1 Γ M) = φ.ker := by
    ext c
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    change (c : Γ → M) ∈ B1 Γ M ↔
      QuotientAddGroup.mk' (coinvariantSubgroup M γ) ((c : Γ → M) γ) = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      mem_B1_iff_eval_mem_coinvariantSubgroup hγ]
  exact QuotientAddGroup.liftEquiv ((B1 Γ M).addSubgroupOf (Z1 Γ M)) hsurj hker

/-- `H1EquivCoinvariants` maps the cohomology class of a $1$-cocycle $c$ to the coset of
$c(\gamma)$ modulo $(\gamma - 1) M$. -/
@[simp]
theorem H1EquivCoinvariants_mk {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ) {γ : Γ} (hγ : IsTopologicalGenerator γ)
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] [Finite M] (hM : IsAddPGroup p M)
    (c : Z1 Γ M) :
    H1EquivCoinvariants hΓ hγ M hM (c : H1 Γ M) =
      QuotientAddGroup.mk' (coinvariantSubgroup M γ) ((c : Γ → M) γ) := by
  dsimp only [H1EquivCoinvariants]
  exact QuotientAddGroup.liftEquiv_coe _ _ _ c

/-- For any topological $\mathbb{Z}_p$-group $\Gamma$ and finite discrete $p$-primary continuous
$\Gamma$-module $M$, $H^1(\Gamma, M)$ is finite. -/
theorem finite_H1_of_isZpTopologicalGroup {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ)
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] [Finite M] (hM : IsAddPGroup p M) :
    Finite (H1 Γ M) := by
  obtain ⟨γ, hγ⟩ := IsZpTopologicalGroup.exists_isTopologicalGenerator hΓ
  exact Finite.of_equiv (M ⧸ coinvariantSubgroup M γ)
    (H1EquivCoinvariants hΓ hγ M hM).symm.toEquiv

/-- **Procyclic Herbrand Cardinality Theorem**: for every topological $\mathbb{Z}_p$-group $\Gamma$
and every finite discrete $p$-primary continuous $\Gamma$-module $M$,
$\mathrm{Nat.card}(H^1(\Gamma, M)) = \mathrm{Nat.card}(H^0(\Gamma, M))$. -/
theorem natCard_H1_eq_natCard_H0_of_isZpTopologicalGroup {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ)
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] [Finite M] (hM : IsAddPGroup p M) :
    Nat.card (H1 Γ M) = Nat.card (H0 Γ M) := by
  obtain ⟨γ, hγ⟩ := IsZpTopologicalGroup.exists_isTopologicalGenerator hΓ
  rw [Nat.card_congr (H1EquivCoinvariants hΓ hγ M hM).toEquiv,
    natCard_coinvariants_eq_natCard_H0 hγ]

/-- **Uniform $H^1$ Cardinality Bound**: for every topological $\mathbb{Z}_p$-group $\Gamma$ and
every finite discrete $p$-primary continuous $\Gamma$-module $M$,
$\mathrm{Nat.card}(H^1(\Gamma, M)) \le \mathrm{Nat.card}(M)$. -/
theorem natCard_H1_le_natCard_of_isZpTopologicalGroup {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ)
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] [Finite M] (hM : IsAddPGroup p M) :
    Nat.card (H1 Γ M) ≤ Nat.card M := by
  rw [natCard_H1_eq_natCard_H0_of_isZpTopologicalGroup hΓ M hM]
  exact Nat.card_le_card_of_injective (H0 Γ M).subtype Subtype.val_injective

/-- Vanishing equivalence $H^1(\Gamma, M) = 0 \iff H^0(\Gamma, M) = 0$ for finite discrete
$p$-primary continuous $\Gamma$-modules over a topological $\mathbb{Z}_p$-group. -/
theorem subsingleton_H1_iff_subsingleton_H0_of_isZpTopologicalGroup {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : IsZpTopologicalGroup p Γ)
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] [Finite M] (hM : IsAddPGroup p M) :
    Subsingleton (H1 Γ M) ↔ Subsingleton (H0 Γ M) := by
  let _ : Finite (H1 Γ M) := finite_H1_of_isZpTopologicalGroup hΓ M hM
  rw [← Finite.card_le_one_iff_subsingleton, ← Finite.card_le_one_iff_subsingleton,
    natCard_H1_eq_natCard_H0_of_isZpTopologicalGroup hΓ M hM]

/-- **Uniform Layer Bound on $H^1(\Gamma_n, M)$**: for any $\mathbb{Z}_p$-extension $L / K$, any
finite discrete $p$-primary continuous $\mathrm{Gal}(L / K)$-module $M$, and *every* layer
$n \in \mathbb{N}$, $|H^1(\Gamma_n, M)| = |H^0(\Gamma_n, M)| \le |M|$. -/
theorem natCard_H1_zpGaloisLevel_le_natCard (p : ℕ) [Fact p.Prime]
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsZpExtension p K L]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Gal(L/K) M] [ContinuousSMul Gal(L/K) M] [Finite M]
    (hM : IsAddPGroup p M) (n : ℕ) :
    Nat.card (H1 (zpGaloisLevel p K L n).toSubgroup M) =
        Nat.card (H0 (zpGaloisLevel p K L n).toSubgroup M) ∧
      Nat.card (H1 (zpGaloisLevel p K L n).toSubgroup M) ≤ Nat.card M := by
  have hΓn := IsZpExtension.isZpTopologicalGroup_zpGaloisLevel p K L n
  exact ⟨natCard_H1_eq_natCard_H0_of_isZpTopologicalGroup hΓn M hM,
    natCard_H1_le_natCard_of_isZpTopologicalGroup hΓn M hM⟩

end CocycleEvaluation

end ProcyclicCohomology

end PaperLib.Iwasawa.ZpCohomology
