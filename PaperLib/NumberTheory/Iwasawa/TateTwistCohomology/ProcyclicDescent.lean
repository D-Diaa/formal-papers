/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.ProcyclicBase
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DeltaNaturality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCyclic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist

/-!
# Procyclic Profinite Cohomology and Hochschild–Serre Descent

Building on `PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.ProcyclicBase`, this module
establishes the low-degree Hochschild–Serre descent exact sequence in continuous profinite group
cohomology together with non-vacuity witnesses and sharpness counterexamples from standard Lean
axioms:

1. **Hochschild–Serre Short Exact Descent for Closed Normal Subgroups and
   $\mathbb{Z}_p$-Quotients**:
   For a closed normal subgroup $H \trianglelefteq G$ of a profinite group $G$ with quotient
   $\Gamma = G / H$ and discrete continuous $G$-module $M$, conjugation induces continuous
   $\Gamma$-actions on `DiscreteH1 H M` and `DiscreteH2 H M`. Dimension shifting via the discrete
   coinduced module $\mathrm{Coind}_1^G(M)$ produces the short exact sequence
   $0 \to H^1_{\mathrm{cont}}(\Gamma, H^1_{\mathrm{cont}}(H, M)) \to H^2_{\mathrm{cont}}(G, M) \to
   H^2_{\mathrm{cont}}(H, M)^\Gamma \to 0$ whenever the degree-two quotient obstructions vanish,
   and unconditionally when $\mathrm{cd}_p(\Gamma) \le 1$ and $M$ is $p$-primary torsion. For
   $\Gamma \simeq_{\mathrm{top}} \mathbb{Z}_p$ with topological generator $\gamma$, this specializes
   to $0 \to H^1_{\mathrm{cont}}(H, M)_\gamma \to H^2_{\mathrm{cont}}(G, M) \to
   H^2_{\mathrm{cont}}(H, M)^\gamma \to 0$, yielding the finiteness equivalence and exact `Nat.card`
   multiplicativity.
2. **Non-Vacuity Witnesses and Sharpness Counterexamples**:
   We construct the twisted discrete module $\mathbb{Z}/p^n\mathbb{Z}$ ($1 \mapsto 1 + p$) over
   `Multiplicative ℤ_[p]` with $|M_n^\gamma| = |(M_n)_\gamma| = |H^0| = |H^1| = p$ and $H^2 = 0$,
   and prove $H^2_{\mathrm{cont}}(C_p, \mathbb{Z}/p\mathbb{Z}) \simeq \mathbb{Z}/p\mathbb{Z} \neq 0$
   for the finite cyclic group $C_p = \mathbb{Z}/p\mathbb{Z}$, demonstrating sharpness of
   torsion-freeness of $\Gamma$ and of the $H^2(\Gamma, M^H) = 0$ hypothesis in degree-two descent.

## Main declarations

* `Iwasawa.ProcyclicDescent.explicitConj2`, `Iwasawa.ProcyclicDescent.H2ConjInvariants`,
  `Iwasawa.ProcyclicDescent.explicitResConj2`, `Iwasawa.ProcyclicDescent.H2ConjInvariantsEquivH0`.
* `Iwasawa.ProcyclicDescent.coindInvariantsImage`,
  `Iwasawa.ProcyclicDescent.coindInvariantsImageH1Equiv`,
  `Iwasawa.ProcyclicDescent.hochschildSerreMap`,
  `Iwasawa.ProcyclicDescent.hochschildSerre_shortExact_of_subsingleton`.
* `Iwasawa.ProcyclicDescent.infRes1_shortExact_of_cohomologicalDimensionLE_one`,
  `Iwasawa.ProcyclicDescent.hochschildSerre_shortExact_of_cohomologicalDimensionLE_one`,
  `Iwasawa.ProcyclicDescent.hochschildSerre_zpQuotient_shortExact`,
  `Iwasawa.ProcyclicDescent.finite_H2_iff_of_zpQuotient`,
  `Iwasawa.ProcyclicDescent.natCard_H2_eq_mul_of_zpQuotient`.
* `Iwasawa.ProcyclicDescent.oneAddPChar`, `Iwasawa.ProcyclicDescent.twistedZModPow`,
  `Iwasawa.ProcyclicDescent.padicInt_twistedZModPow_cohomology`,
  `Iwasawa.ProcyclicDescent.finiteCyclicH2ZModEquiv`,
  `Iwasawa.ProcyclicDescent.nontrivial_H2_finiteCyclic_zmod`.
-/

public section

open Function Submodule TauCeti TauCeti.ContCohomology PaperLib.Iwasawa.ProcyclicBase

universe u v

namespace PaperLib.Iwasawa.ProcyclicDescent

/-! ### 1. Hochschild–Serre Degree-Two Short Exact Descent Sequence -/

section HochschildSerreDescent

section ConjugationAction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (H : Subgroup G) [H.Normal]

/-- Conjugation action `(g)_* : H²_cont(H, M) →+ H²_cont(H, M)` for `H ◁ G`. -/
@[expose] noncomputable def explicitConj2 (g : G) : H2 H M →+ H2 H M :=
  explicitMap2 H M H M (H.inverseConjugationHom g) (DistribSMul.toAddMonoidHom M g)
    ((continuous_const_smul g).congr fun _ ↦ rfl) (H.inverseConjugationHom_smul g)

@[simp]
theorem explicitConj2_mk (g : G) (c : Z2 H M) :
    explicitConj2 H g (c : H2 H M) =
      (cocyclesMap2 H M H M (H.inverseConjugationHom g) (DistribSMul.toAddMonoidHom M g)
        ((continuous_const_smul g).congr fun _ ↦ rfl) (H.inverseConjugationHom_smul g) c :
          H2 H M) :=
  explicitMap2_mk H M H M _ _ _ _ c

@[simp]
theorem explicitConj2_one : explicitConj2 (M := M) H 1 = AddMonoidHom.id _ := by
  unfold explicitConj2
  have hf : DistribSMul.toAddMonoidHom M (1 : G) = AddMonoidHom.id M := by ext m; simp
  exact (explicitMap2_congr_of_eq H M H M (H.inverseConjugationHom 1) (ContinuousMonoidHom.id H)
    (DistribSMul.toAddMonoidHom M (1 : G)) (AddMonoidHom.id M)
    (hf := (continuous_const_smul 1).congr fun _ ↦ rfl) (hq := continuous_id)
    (hφ := H.inverseConjugationHom_smul 1) (hψ := fun _ _ ↦ rfl) H.inverseConjugationHom_one
    hf).trans (explicitMap2_id H M (fun _ _ ↦ rfl))

@[simp]
theorem explicitConj2_mul (g k : G) :
    explicitConj2 (M := M) H (g * k) =
      (explicitConj2 (M := M) H g).comp (explicitConj2 (M := M) H k) := by
  unfold explicitConj2
  have hf : DistribSMul.toAddMonoidHom M (g * k) =
      (DistribSMul.toAddMonoidHom M g).comp (DistribSMul.toAddMonoidHom M k) := by
    ext m
    simp [mul_smul]
  have hcomp := (H.inverseConjugationHom k).comp_map_smul (H.inverseConjugationHom g)
    (DistribSMul.toAddMonoidHom M k) (DistribSMul.toAddMonoidHom M g)
    (H.inverseConjugationHom_smul k) (H.inverseConjugationHom_smul g)
  have hcg : Continuous (DistribSMul.toAddMonoidHom M g) :=
    (continuous_const_smul g).congr fun _ ↦ rfl
  have hck : Continuous (DistribSMul.toAddMonoidHom M k) :=
    (continuous_const_smul k).congr fun _ ↦ rfl
  exact (explicitMap2_congr_of_eq H M H M (H.inverseConjugationHom (g * k))
    ((H.inverseConjugationHom k).comp (H.inverseConjugationHom g))
    (DistribSMul.toAddMonoidHom M (g * k))
    ((DistribSMul.toAddMonoidHom M g).comp (DistribSMul.toAddMonoidHom M k))
    (hf := (continuous_const_smul (g * k)).congr fun _ ↦ rfl) (hq := hcg.comp hck)
    (hφ := H.inverseConjugationHom_smul (g * k)) (hψ := hcomp)
    (H.inverseConjugationHom_mul g k) hf).trans
      (explicitMap2_comp H M H M (H.inverseConjugationHom k) (DistribSMul.toAddMonoidHom M k)
        hck (H.inverseConjugationHom_smul k) H M (H.inverseConjugationHom g)
        (DistribSMul.toAddMonoidHom M g) hcg (H.inverseConjugationHom_smul g) hcomp)

theorem explicitConj1_eq_explicitMap1 {N : Type*} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N] (g : G)
    (hf : Continuous (DistribSMul.toAddMonoidHom N g))
    (hφ : ∀ (h : H) (n : N), DistribSMul.toAddMonoidHom N g (H.inverseConjugationHom g h • n) =
      h • DistribSMul.toAddMonoidHom N g n) :
    explicitConj1 H g =
      explicitMap1 H N H N (H.inverseConjugationHom g) (DistribSMul.toAddMonoidHom N g) hf hφ := by
  ext z
  simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
  rw [explicitConj1_apply_eq_smul, smul_mk, explicitMap1_mk]

theorem explicitConj2_eq_id_of_mem (h : H) :
    explicitConj2 (M := M) H (h : G) = AddMonoidHom.id _ := by
  ext c
  simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
  rw [explicitConj2_mk, AddMonoidHom.id_apply, H2pi_eq_iff, mem_B2_iff]
  refine ⟨inverseConjugationHomotopy2 h c,
    continuous_inverseConjugationHomotopy2 h (mem_Z2_iff.mp c.2).1, ?_⟩
  ext ⟨h₁, h₂⟩
  have hcoe (x : H) :
      (H.inverseConjugationHom (h : G) : H →* H) x = H.inverseConjugationHom (h : G) x := by
    ext
    simp [Subgroup.inverseConjugationHom_apply]
  have hspec := congrFun (inverseConjugationHomotopy2_spec H h c).symm (h₁, h₂)
  simpa only [Pi.sub_apply, cochainsMap2_apply, cocyclesMap2_apply, hcoe] using hspec

variable (G M) in
/-- The conjugation-invariant subgroup `H²_cont(H, M)^{G/H}` of `H²_cont(H, M)`. -/
@[expose] def H2ConjInvariants : AddSubgroup (H2 H M) where
  carrier := {x | ∀ g : G, explicitConj2 H g x = x}
  zero_mem' _ := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  neg_mem' hx g := by rw [map_neg, hx g]

theorem mem_H2ConjInvariants_iff {x : H2 H M} :
    x ∈ H2ConjInvariants G M H ↔ ∀ g : G, explicitConj2 H g x = x := Iff.rfl

theorem explicitRes2_mem_H2ConjInvariants (x : H2 G M) :
    explicitRes2 G M H x ∈ H2ConjInvariants G M H :=
  fun g ↦ explicitMap2_explicitRes2_of_conj G M H H g (H.inverseConjugationHom g)
    (by simp) (DistribSMul.toAddMonoidHom M g) (fun _ ↦ rfl) x

variable (G M) in
/-- Degree-two restriction `H²_cont(G, M) →+ H²_cont(H, M)^{G/H}` into conjugation invariants. -/
@[expose] noncomputable def explicitResConj2 : H2 G M →+ H2ConjInvariants G M H :=
  (explicitRes2 G M H).codRestrict (H2ConjInvariants G M H) (explicitRes2_mem_H2ConjInvariants H)

@[simp]
theorem coe_explicitResConj2 (x : H2 G M) :
    (explicitResConj2 G M H x : H2 H M) = explicitRes2 G M H x := rfl

/-- Quotient `G ⧸ H` distributive action descended from an `H`-trivial `G`-action across `e`. -/
@[expose, instance_reducible]
noncomputable def quotDistribMulActionOfConj {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (e : B ≃+ A) (act : G → A →+ A) (hone : act 1 = .id A)
    (hmul : ∀ g k : G, act (g * k) = (act g).comp (act k))
    (hmem : ∀ h : H, act h = .id A) : DistribMulAction (G ⧸ H) B where
  smul q x := Quotient.liftOn' q (fun g ↦ e.symm (act g (e x))) fun g₁ g₂ hrel ↦ by
    have hm : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
    apply e.injective
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    have hfix : act (⟨g₁⁻¹ * g₂, hm⟩ : H) (e x) = e x := by
      rw [hmem ⟨g₁⁻¹ * g₂, hm⟩, AddMonoidHom.id_apply]
    calc act g₁ (e x) = act g₁ (act (⟨g₁⁻¹ * g₂, hm⟩ : H) (e x)) := congrArg (act g₁) hfix.symm
      _ = (act g₁).comp (act (g₁⁻¹ * g₂)) (e x) := rfl
      _ = act (g₁ * (g₁⁻¹ * g₂)) (e x) := by rw [← hmul]
      _ = act g₂ (e x) := by rw [mul_inv_cancel_left]
  one_smul x := by
    change e.symm (act 1 (e x)) = x
    rw [hone, AddMonoidHom.id_apply, e.symm_apply_apply]
  mul_smul q₁ q₂ x := Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦ by
    change e.symm (act (g₁ * g₂) (e x)) = e.symm (act g₁ (e (e.symm (act g₂ (e x)))))
    rw [e.apply_symm_apply, hmul, AddMonoidHom.comp_apply]
  smul_zero q := Quotient.inductionOn' q fun g ↦ by
    change e.symm (act g (e 0)) = 0
    rw [map_zero, map_zero, map_zero]
  smul_add q x y := Quotient.inductionOn' q fun g ↦ by
    change e.symm (act g (e (x + y))) = _
    rw [map_add, map_add, map_add]
    rfl

/-- Distributive action of `G ⧸ H` on `DiscreteH1 H M` induced by conjugation. -/
@[expose, instance_reducible]
noncomputable def instDistribMulActionQuotH1 :
    DistribMulAction (G ⧸ H) (DiscreteH1 H M) :=
  quotDistribMulActionOfConj H (discreteH1Equiv H M) (explicitConj1 H)
    (explicitConj1_one H) (explicitConj1_mul H) (explicitConj1_eq_id_of_mem H)

attribute [local instance] instDistribMulActionQuotH1

@[simp]
theorem discreteH1_quot_smul_mk (g : G) (x : DiscreteH1 H M) :
    discreteH1Equiv H M ((g : G ⧸ H) • x) = explicitConj1 H g (discreteH1Equiv H M x) :=
  AddEquiv.apply_symm_apply _ _

/-- Distributive action of `G ⧸ H` on `DiscreteH2 H M` induced by conjugation. -/
@[expose, instance_reducible]
noncomputable def instDistribMulActionQuotH2 :
    DistribMulAction (G ⧸ H) (DiscreteH2 H M) :=
  quotDistribMulActionOfConj H (discreteH2Equiv H M) (explicitConj2 H)
    (explicitConj2_one H) (explicitConj2_mul H) (explicitConj2_eq_id_of_mem H)

attribute [local instance] instDistribMulActionQuotH2

@[simp]
theorem discreteH2_quot_smul_mk (g : G) (x : DiscreteH2 H M) :
    discreteH2Equiv H M ((g : G ⧸ H) • x) = explicitConj2 H g (discreteH2Equiv H M x) :=
  AddEquiv.apply_symm_apply _ _

/-- Equivalence identifying `H2ConjInvariants G M H` with `H0 (G ⧸ H) (DiscreteH2 H M)`. -/
@[expose] noncomputable def H2ConjInvariantsEquivH0 :
    H2ConjInvariants G M H ≃+ H0 (G ⧸ H) (DiscreteH2 H M) where
  toFun x := ⟨(discreteH2Equiv H M).symm x.1, (FixedPoints.mem_addSubgroup _ _ _).mpr fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply (discreteH2Equiv H M).injective
    rw [discreteH2_quot_smul_mk, AddEquiv.apply_symm_apply, x.2 g]⟩
  invFun y := ⟨discreteH2Equiv H M y.1, fun g ↦ by
    simpa using congrArg (discreteH2Equiv H M) ((FixedPoints.mem_addSubgroup _ _ _).mp y.2 g)⟩
  left_inv x := Subtype.ext (AddEquiv.apply_symm_apply _ _)
  right_inv y := Subtype.ext (AddEquiv.symm_apply_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

omit [IsTopologicalGroup G] in
theorem comm_mem_normal_inf (V₁ : OpenNormalSubgroup G) {v : G} (hv₁ : v ∈ V₁.toSubgroup)
    (h : H) : (h : G)⁻¹ * v⁻¹ * (h : G) * v ∈ H ∧
      (h : G)⁻¹ * v⁻¹ * (h : G) * v ∈ V₁.toSubgroup := by
  have h1 : v⁻¹ * (h : G) * v ∈ H := by
    simpa [mul_assoc] using (inferInstance : H.Normal).conj_mem (h : G) h.2 v⁻¹
  have h2 : (h : G)⁻¹ * v⁻¹ * (h : G) ∈ V₁.toSubgroup := by
    simpa [mul_assoc] using V₁.isNormal'.conj_mem v⁻¹ (V₁.inv_mem hv₁) (h : G)⁻¹
  exact ⟨by simpa [mul_assoc] using H.mul_mem (H.inv_mem h.2) h1, V₁.mul_mem h2 hv₁⟩

/-- Continuity of the `G ⧸ H` action on `DiscreteH1 H M` for profinite `G` and closed `H ◁ G`. -/
theorem instContinuousSMulQuotH1 [CompactSpace G] [TotallyDisconnectedSpace G]
    [DiscreteTopology M] [hH : IsClosed (H : Set G)] :
    ContinuousSMul (G ⧸ H) (DiscreteH1 H M) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ ?_
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (discreteH1Equiv H M x)
  have hc_cont : Continuous (c : H → M) := (mem_Z1_iff.mp c.2).1
  have hc_coc : groupCohomology.IsCocycle₁ (c : H → M) := (mem_Z1_iff.mp c.2).2
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp
    ((isOpen_discrete ({(0 : M)} : Set M)).preimage hc_cont)
  have h1O : (1 : G) ∈ O := by
    change (1 : H) ∈ Subtype.val ⁻¹' O
    rw [hO_eq]
    exact map_one_of_mem_Z1 c.2
  obtain ⟨V₁, hV₁⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO_open h1O
  obtain ⟨V₂, hV₂⟩ := ((IsLocallyConstant.iff_continuous _).mpr
    hc_cont).range_finite.exists_openNormalSubgroup_smul_eq_self (G := G)
  let Qopen : Subgroup (G ⧸ H) := (V₁ ⊓ V₂).toSubgroup.map (QuotientGroup.mk' H)
  have hQopen : IsOpen (Qopen : Set (G ⧸ H)) := by
    rw [Subgroup.coe_map, QuotientGroup.coe_mk']
    exact QuotientGroup.isOpenMap_coe (N := H) ((V₁ ⊓ V₂).toSubgroup : Set G) (V₁ ⊓ V₂).isOpen
  refine Subgroup.isOpen_mono (H₁ := Qopen) ?_ hQopen
  rintro _ ⟨v, hv, rfl⟩
  rw [MulAction.mem_stabilizer_iff, QuotientGroup.mk'_apply]
  apply (discreteH1Equiv H M).injective
  rw [discreteH1_quot_smul_mk, ← hc, explicitConj1_apply_eq_smul, smul_mk]
  apply congrArg QuotientAddGroup.mk
  ext h
  rw [cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply]
  obtain ⟨huH, huV₁⟩ := comm_mem_normal_inf H V₁ hv.1 h
  let u : H := ⟨(h : G)⁻¹ * v⁻¹ * (h : G) * v, huH⟩
  have hcu : (c : H → M) u = 0 := by
    have hu_pre : u ∈ Subtype.val ⁻¹' O := hV₁ huV₁
    rwa [hO_eq] at hu_pre
  have hconj_eq : H.inverseConjugationHom v h = h * u := by
    ext
    simp only [u, Subgroup.coe_mul, Subgroup.inverseConjugationHom_apply]
    group
  rw [hconj_eq, hc_coc h u, hcu, smul_zero, zero_add]
  exact hV₂ v hv.2 ((c : H → M) h) ⟨h, rfl⟩

attribute [local instance] instContinuousSMulQuotH1

/-- Continuity of the `G ⧸ H` action on `DiscreteH2 H M` for profinite `G` and closed `H ◁ G`. -/
theorem instContinuousSMulQuotH2 [CompactSpace G] [TotallyDisconnectedSpace G]
    [DiscreteTopology M] [hH : IsClosed (H : Set G)] :
    ContinuousSMul (G ⧸ H) (DiscreteH2 H M) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ ?_
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (discreteH2Equiv H M x)
  have hloc : IsLocallyConstant (c : H × H → M) :=
    (IsLocallyConstant.iff_continuous _).mpr (mem_Z2_iff.mp c.2).1
  let W := rightTranslationStabilizer (c : H × H → M)
  have hW_open : IsOpen (W : Set (H × H)) := isOpen_rightTranslationStabilizer hloc
  obtain ⟨O₁, hO₁_open, hO₁_eq⟩ := isOpen_induced_iff.mp
    (hW_open.preimage
      (continuous_id.prodMk continuous_const : Continuous fun u : H ↦ (u, (1 : H))))
  obtain ⟨O₂, hO₂_open, hO₂_eq⟩ := isOpen_induced_iff.mp
    (hW_open.preimage
      (continuous_const.prodMk continuous_id : Continuous fun u : H ↦ ((1 : H), u)))
  have h1O₁ : (1 : G) ∈ O₁ := by
    change (1 : H) ∈ Subtype.val ⁻¹' O₁
    rw [hO₁_eq]
    exact W.one_mem
  have h1O₂ : (1 : G) ∈ O₂ := by
    change (1 : H) ∈ Subtype.val ⁻¹' O₂
    rw [hO₂_eq]
    exact W.one_mem
  obtain ⟨V₁, hV₁⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hO₁_open.inter hO₂_open) ⟨h1O₁, h1O₂⟩
  obtain ⟨V₂, hV₂⟩ := hloc.range_finite.exists_openNormalSubgroup_smul_eq_self (G := G)
  let Qopen : Subgroup (G ⧸ H) := (V₁ ⊓ V₂).toSubgroup.map (QuotientGroup.mk' H)
  have hQopen : IsOpen (Qopen : Set (G ⧸ H)) := by
    rw [Subgroup.coe_map, QuotientGroup.coe_mk']
    exact QuotientGroup.isOpenMap_coe (N := H) ((V₁ ⊓ V₂).toSubgroup : Set G) (V₁ ⊓ V₂).isOpen
  refine Subgroup.isOpen_mono (H₁ := Qopen) ?_ hQopen
  rintro _ ⟨v, hv, rfl⟩
  rw [MulAction.mem_stabilizer_iff, QuotientGroup.mk'_apply]
  apply (discreteH2Equiv H M).injective
  rw [discreteH2_quot_smul_mk, ← hc, explicitConj2_mk]
  apply congrArg QuotientAddGroup.mk
  ext ⟨h₁, h₂⟩
  rw [cocyclesMap2_apply, DistribSMul.toAddMonoidHom_apply]
  obtain ⟨hu₁H, hu₁V₁⟩ := comm_mem_normal_inf H V₁ hv.1 h₁
  obtain ⟨hu₂H, hu₂V₁⟩ := comm_mem_normal_inf H V₁ hv.1 h₂
  let u₁ : H := ⟨(h₁ : G)⁻¹ * v⁻¹ * (h₁ : G) * v, hu₁H⟩
  let u₂ : H := ⟨(h₂ : G)⁻¹ * v⁻¹ * (h₂ : G) * v, hu₂H⟩
  have hu₁W : (u₁, (1 : H)) ∈ W := by
    have hp : u₁ ∈ Subtype.val ⁻¹' O₁ := (hV₁ hu₁V₁).1
    rwa [hO₁_eq] at hp
  have hu₂W : ((1 : H), u₂) ∈ W := by
    have hp : u₂ ∈ Subtype.val ⁻¹' O₂ := (hV₁ hu₂V₁).2
    rwa [hO₂_eq] at hp
  have huW : (u₁, u₂) ∈ W := by simpa using W.mul_mem hu₁W hu₂W
  have hc₁ : H.inverseConjugationHom v h₁ = h₁ * u₁ := by
    ext
    simp only [u₁, Subgroup.coe_mul, Subgroup.inverseConjugationHom_apply]
    group
  have hc₂ : H.inverseConjugationHom v h₂ = h₂ * u₂ := by
    ext
    simp only [u₂, Subgroup.coe_mul, Subgroup.inverseConjugationHom_apply]
    group
  rw [hc₁, hc₂, ← Prod.mk_mul_mk, mem_rightTranslationStabilizer.mp huW (h₁, h₂)]
  exact hV₂ v hv.2 ((c : H × H → M) (h₁, h₂)) ⟨(h₁, h₂), rfl⟩

attribute [local instance] instContinuousSMulQuotH2

end ConjugationAction

attribute [local instance] instDistribMulActionQuotH1 instDistribMulActionQuotH2
attribute [local instance] instContinuousSMulQuotH1 instContinuousSMulQuotH2

section DimensionShiftDescent

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (H : Subgroup G) [H.Normal] [hHc : IsClosed (H : Set G)]

omit [ContinuousSMul G M] in
theorem subsingleton_H1_H2_res_discreteCoind_bot :
    Subsingleton (H1 H (DiscreteCoind G ⊥ M)) ∧ Subsingleton (H2 H (DiscreteCoind G ⊥ M)) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hHc.isCompact
  have : TotallyDisconnectedSpace H := Subtype.totallyDisconnectedSpace
  obtain ⟨s, hs_cont, hs_sec, -⟩ := exists_continuous_section H hHc
  let u : G → H := fun g ↦ ⟨(s (g : G ⧸ H))⁻¹ * g, by rw [← QuotientGroup.eq, hs_sec]⟩
  have hu_cont : Continuous u :=
    Continuous.subtype_mk (((hs_cont.comp QuotientGroup.continuous_mk).inv).mul continuous_id) _
  let actBQ : DistribMulAction (⊥ : Subgroup (G ⧸ H)) M :=
    { smul := fun _ m ↦ m, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
      smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }
  let A : Type (max u v) := @DiscreteCoind (G ⧸ H) _ _ ⊥ M _ actBQ
  let actB : DistribMulAction (⊥ : Subgroup H) A :=
    { smul := fun _ a ↦ a, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
      smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }
  have hcontB : @ContinuousSMul (⊥ : Subgroup H) A actB.toSMul _ _ := ⟨continuous_snd⟩
  let toF : DiscreteCoind G ⊥ M →+ @DiscreteCoind H _ _ ⊥ A _ actB :=
    { toFun := fun f ↦ @DiscreteCoind.mk H _ _ ⊥ A _ actB
        (fun h ↦ @DiscreteCoind.mk (G ⧸ H) _ _ ⊥ M _ actBQ (fun q ↦ f (s q * (h : G)))
          ((DiscreteCoind.isLocallyConstant f).comp_continuous (hs_cont.mul continuous_const))
          (fun w _ ↦ by
            rw [Subsingleton.elim w 1, Subgroup.coe_one, one_mul]
            rfl))
        ((IsLocallyConstant.iff_exists_open _).mpr fun h₀ ↦ by
          let W := MulAction.stabilizer G f
          let U : Set H := (fun h : H ↦ (h₀ : G)⁻¹ * (h : G)) ⁻¹' (W : Set G)
          have hUo : IsOpen U :=
            (stabilizer_isOpen G f).preimage (continuous_const.mul continuous_subtype_val)
          have hh₀ : h₀ ∈ U := by
            change (h₀ : G)⁻¹ * (h₀ : G) ∈ W
            rw [inv_mul_cancel]
            exact W.one_mem
          refine ⟨U, hUo, hh₀, fun h₁ hh₁ ↦ DiscreteCoind.ext fun q ↦ ?_⟩
          have hfix := DiscreteCoind.ext_iff.mp (MulAction.mem_stabilizer_iff.mp hh₁)
            (s q * (h₀ : G))
          rw [DiscreteCoind.coe_smul] at hfix
          have hmul : s q * (h₀ : G) * ((h₀ : G)⁻¹ * (h₁ : G)) = s q * (h₁ : G) := by group
          simp only [DiscreteCoind.mk_apply, ← hmul, hfix])
        (fun w _ ↦ by
          rw [Subsingleton.elim w 1, Subgroup.coe_one, one_mul]
          rfl)
      map_zero' := DiscreteCoind.ext fun _ ↦ DiscreteCoind.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ DiscreteCoind.ext fun _ ↦ DiscreteCoind.ext fun _ ↦ rfl }
  let invF : @DiscreteCoind H _ _ ⊥ A _ actB →+ DiscreteCoind G ⊥ M :=
    { toFun := fun Φ ↦ DiscreteCoind.mk G ⊥ M (fun g ↦ Φ (u g) (g : G ⧸ H))
        ((IsLocallyConstant.iff_continuous _).mpr <| continuous_iff_continuousAt.mpr fun g₀ ↦ by
          have h1 : Continuous fun g : G ↦ (Φ (u g) : A) :=
            ((IsLocallyConstant.iff_continuous _).mp (DiscreteCoind.isLocallyConstant Φ)).comp
              hu_cont
          have hcont_q : Continuous fun g : G ↦ Φ (u g₀) (g : G ⧸ H) :=
            ((IsLocallyConstant.iff_continuous _).mp
              (DiscreteCoind.isLocallyConstant (Φ (u g₀)))).comp QuotientGroup.continuous_mk
          refine hcont_q.continuousAt.congr_of_eventuallyEq ?_
          exact Filter.eventually_of_mem
            (((isOpen_discrete ({Φ (u g₀)} : Set A)).preimage h1).mem_nhds rfl) fun g hg ↦ by
              have hg' : Φ (u g) = Φ (u g₀) := hg
              change Φ (u g) (g : G ⧸ H) = Φ (u g₀) (g : G ⧸ H)
              rw [hg'])
        (fun w _ ↦ by rw [Subsingleton.elim w 1, Subgroup.coe_one, one_mul, one_smul])
      map_zero' := DiscreteCoind.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ DiscreteCoind.ext fun _ ↦ rfl }
  let DC := @DiscreteCoind H _ _ ⊥ A _ actB
  let e : DiscreteCoind G ⊥ M ≃+ DC :=
    { toFun := toF.toFun
      invFun := invF.toFun
      left_inv := fun f ↦ DiscreteCoind.ext fun g ↦ by
        change f (s (g : G ⧸ H) * ((s (g : G ⧸ H))⁻¹ * g)) = f g
        rw [mul_inv_cancel_left]
      right_inv := fun Φ ↦ DiscreteCoind.ext fun h ↦ DiscreteCoind.ext fun q ↦ by
        have hq : ((s q * (h : G) : G) : G ⧸ H) = q := by
          rw [QuotientGroup.mk_mul, hs_sec, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one]
        have hu_eq : u (s q * (h : G)) = h := by
          ext
          simp only [u, hq, inv_mul_cancel_left]
        change Φ (u (s q * (h : G))) ((s q * (h : G) : G) : G ⧸ H) = Φ h q
        rw [hu_eq, hq]
      map_add' := toF.map_add' }
  have heq (h : H) (f : DiscreteCoind G ⊥ M) : e (h • f) = h • e f :=
    DiscreteCoind.ext fun h₁ ↦ DiscreteCoind.ext fun q ↦ by
      change f (s q * (h₁ : G) * (h : G)) = f (s q * ↑(h₁ * h))
      rw [Subgroup.coe_mul, mul_assoc]
  have : Subsingleton (H1 H DC) :=
    @subsingleton_H1_discreteCoind_bot H _ _ _ _ _ A _ _ _ actB hcontB
  have : Subsingleton (H2 H DC) :=
    @subsingleton_H2_discreteCoind_bot H _ _ _ _ _ A _ _ _ actB hcontB
  exact ⟨(explicitCoeff1Equiv H (DiscreteCoind G ⊥ M) e continuous_of_discreteTopology
      continuous_of_discreteTopology heq).toEquiv.subsingleton,
    (explicitCoeff2Equiv H (DiscreteCoind G ⊥ M) e continuous_of_discreteTopology
      continuous_of_discreteTopology heq).toEquiv.subsingleton⟩

omit [ContinuousSMul G M] in
theorem subsingleton_H1_H2_quot_invariants_discreteCoind_bot :
    Subsingleton (H1 (G ⧸ H) (FixedPoints.addSubgroup H (DiscreteCoind G ⊥ M))) ∧
      Subsingleton (H2 (G ⧸ H) (FixedPoints.addSubgroup H (DiscreteCoind G ⊥ M))) := by
  let invH := FixedPoints.addSubgroup H (DiscreteCoind G ⊥ M)
  let actBQ : DistribMulAction (⊥ : Subgroup (G ⧸ H)) M :=
    { smul := fun _ m ↦ m, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
      smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }
  have hcontBQ : @ContinuousSMul (⊥ : Subgroup (G ⧸ H)) M actBQ.toSMul _ _ := ⟨continuous_snd⟩
  let toF : invH →+ @DiscreteCoind (G ⧸ H) _ _ ⊥ M _ actBQ :=
    { toFun := fun f ↦ @DiscreteCoind.mk (G ⧸ H) _ _ ⊥ M _ actBQ
        (fun q ↦ Quotient.liftOn' q (f.1 : G → M) fun g₁ g₂ hrel ↦ by
          have hm : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
          have hfix := DiscreteCoind.ext_iff.mp
            ((FixedPoints.mem_addSubgroup H _ f.1).mp f.2 ⟨g₁⁻¹ * g₂, hm⟩) g₁
          rw [Subgroup.smul_def, DiscreteCoind.coe_smul, mul_inv_cancel_left] at hfix
          exact hfix.symm)
        ((IsLocallyConstant.iff_continuous _).mpr <|
          (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
            ((IsLocallyConstant.iff_continuous _).mp (DiscreteCoind.isLocallyConstant f.1)))
        (fun w _ ↦ by
          rw [Subsingleton.elim w 1, Subgroup.coe_one, one_mul]
          rfl)
      map_zero' := DiscreteCoind.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      map_add' := fun _ _ ↦ DiscreteCoind.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl }
  let invF : @DiscreteCoind (G ⧸ H) _ _ ⊥ M _ actBQ →+ invH :=
    { toFun := fun ψ ↦ ⟨DiscreteCoind.mk G ⊥ M (fun g ↦ ψ (g : G ⧸ H))
        ((DiscreteCoind.isLocallyConstant ψ).comp_continuous QuotientGroup.continuous_mk)
        (fun w _ ↦ by rw [Subsingleton.elim w 1, Subgroup.coe_one, one_mul, one_smul]),
        (FixedPoints.mem_addSubgroup H _ _).mpr fun h ↦ DiscreteCoind.ext fun g ↦ by
          change ψ ((g * (h : G) : G) : G ⧸ H) = ψ (g : G ⧸ H)
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one]⟩
      map_zero' := Subtype.ext (DiscreteCoind.ext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ Subtype.ext (DiscreteCoind.ext fun _ ↦ rfl) }
  let DCQ := @DiscreteCoind (G ⧸ H) _ _ ⊥ M _ actBQ
  let e : invH ≃+ DCQ :=
    { toFun := toF.toFun
      invFun := invF.toFun
      left_inv := fun _ ↦ Subtype.ext (DiscreteCoind.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ DiscreteCoind.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      map_add' := toF.map_add' }
  have heq (q : G ⧸ H) (f : invH) : e (q • f) = q • e f :=
    Quotient.inductionOn' q fun _ ↦ DiscreteCoind.ext fun q₁ ↦ Quotient.inductionOn' q₁ fun _ ↦ rfl
  have : Subsingleton (H1 (G ⧸ H) DCQ) :=
    @subsingleton_H1_discreteCoind_bot (G ⧸ H) _ _ _ _ _ M _ _ _ actBQ hcontBQ
  have : Subsingleton (H2 (G ⧸ H) DCQ) :=
    @subsingleton_H2_discreteCoind_bot (G ⧸ H) _ _ _ _ _ M _ _ _ actBQ hcontBQ
  exact ⟨(explicitCoeff1Equiv (G ⧸ H) invH e continuous_of_discreteTopology
      continuous_of_discreteTopology heq).toEquiv.subsingleton,
    (explicitCoeff2Equiv (G ⧸ H) invH e continuous_of_discreteTopology
      continuous_of_discreteTopology heq).toEquiv.subsingleton⟩

variable (G M) in
omit [CompactSpace G] [TotallyDisconnectedSpace G] [hHc : IsClosed (H : Set G)] in
/-- Image `B = im((Coind_1^G M)^H → (Coind_1^G M ⧸ M)^H)` as a discrete `G ⧸ H`-module. -/
@[expose]
def coindInvariantsImage : AddSubgroup (FixedPoints.addSubgroup H (CoindQuotient G ⊥ M)) :=
  (explicitCoeff0 H (DiscreteCoind G ⊥ M)
    ((coindShortExact G ⊥ M).restrict H).projDistribMulActionHom).range

omit [TotallyDisconnectedSpace G] [hHc : IsClosed (H : Set G)] in
/-- Induced distributive `G ⧸ H` action on `coindInvariantsImage G M H`. -/
@[expose, instance_reducible]
noncomputable def instDistribMulActionCoindInvariantsImage :
    DistribMulAction (G ⧸ H) (coindInvariantsImage G M H) where
  smul q b := ⟨q • b.1, by
    obtain ⟨f, hf⟩ := b.2
    refine Quotient.inductionOn' q fun g ↦ ⟨⟨g • f.1, (FixedPoints.mem_addSubgroup H _ _).mpr
      fun h ↦ by
        have hcomm : (h : G) * g = g * (H.inverseConjugationHom g h : G) := by
          simp only [Subgroup.inverseConjugationHom_apply]
          group
        rw [Subgroup.smul_def, ← mul_smul, hcomm, mul_smul, ← Subgroup.smul_def]
        exact congrArg (g • ·) ((FixedPoints.mem_addSubgroup H _ f.1).mp f.2 _)⟩, ?_⟩
    apply Subtype.ext
    have hf' := congrArg Subtype.val hf
    simp only [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply,
      DiscreteShortExact.restrict_proj] at hf'
    simp only [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply,
      DiscreteShortExact.restrict_proj]
    change (coindShortExact G ⊥ M).proj (g • f.1) =
      (((g : G ⧸ H) • b.1 : FixedPoints.addSubgroup H (CoindQuotient G ⊥ M)) :
        CoindQuotient G ⊥ M)
    rw [coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup,
      (coindShortExact G ⊥ M).proj_equivariant, hf']⟩
  one_smul b := Subtype.ext (one_smul _ b.1)
  mul_smul q₁ q₂ b := Subtype.ext (mul_smul q₁ q₂ b.1)
  smul_zero q := Subtype.ext (smul_zero q)
  smul_add q x y := Subtype.ext (smul_add q x.1 y.1)

attribute [local instance] instDistribMulActionCoindInvariantsImage

omit [TotallyDisconnectedSpace G] [hHc : IsClosed (H : Set G)] in
/-- Continuity of the `G ⧸ H` action on `coindInvariantsImage G M H`. -/
theorem instContinuousSMulCoindInvariantsImage :
    ContinuousSMul (G ⧸ H) (coindInvariantsImage G M H) :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun b ↦
    Subgroup.isOpen_mono
      (fun _ hq ↦
        MulAction.mem_stabilizer_iff.mpr (Subtype.ext (MulAction.mem_stabilizer_iff.mp hq)))
      (stabilizer_isOpen (G ⧸ H) b.1)

attribute [local instance] instContinuousSMulCoindInvariantsImage

/-- Short exact sequence `0 → M^H → (Coind_1^G M)^H → coindInvariantsImage G M H → 0`. -/
@[expose] noncomputable def coindInvariantsLeftShortExact :
    DiscreteShortExact (G ⧸ H) (FixedPoints.addSubgroup H M)
      (FixedPoints.addSubgroup H (DiscreteCoind G ⊥ M)) (coindInvariantsImage G M H) where
  incl := explicitCoeff0 H M ((coindShortExact G ⊥ M).restrict H).inclDistribMulActionHom
  proj := (explicitCoeff0 H (DiscreteCoind G ⊥ M)
    ((coindShortExact G ⊥ M).restrict H).projDistribMulActionHom).rangeRestrict
  incl_equivariant q a := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      simp only [coe_explicitCoeff0, DiscreteShortExact.inclDistribMulActionHom_apply,
        DiscreteShortExact.restrict_incl, coe_quotient_smul_fixedPoints_addSubgroup,
        coe_smul_fixedPoints_addSubgroup, (coindShortExact G ⊥ M).incl_equivariant]
  proj_equivariant q f := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      apply Subtype.ext
      change (((explicitCoeff0 H (DiscreteCoind G ⊥ M)
        ((coindShortExact G ⊥ M).restrict H).projDistribMulActionHom)
          (QuotientGroup.mk g • f) : FixedPoints.addSubgroup H (CoindQuotient G ⊥ M)) :
            CoindQuotient G ⊥ M) =
        ((QuotientGroup.mk g • (explicitCoeff0 H (DiscreteCoind G ⊥ M)
          ((coindShortExact G ⊥ M).restrict H).projDistribMulActionHom f) :
            FixedPoints.addSubgroup H (CoindQuotient G ⊥ M)) : CoindQuotient G ⊥ M)
      simp only [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply,
        DiscreteShortExact.restrict_proj, coe_quotient_smul_fixedPoints_addSubgroup,
        coe_smul_fixedPoints_addSubgroup, (coindShortExact G ⊥ M).proj_equivariant]
  incl_injective := ((coindShortExact G ⊥ M).restrict H).explicitLongExact_H0A
  proj_surjective := AddMonoidHom.rangeRestrict_surjective _
  exact f := ⟨fun hf ↦ ((coindShortExact G ⊥ M).restrict H).explicitLongExact_H0B.ge
      (congrArg Subtype.val hf),
    by
      rintro ⟨a, rfl⟩
      exact Subtype.ext (((coindShortExact G ⊥ M).restrict H).explicitLongExact_H0B.le ⟨a, rfl⟩)⟩

/-- Connecting isomorphism `H¹_cont(G ⧸ H, coindInvariantsImage G M H) ≃+ H²_cont(G ⧸ H, M^H)`. -/
@[expose] noncomputable def coindInvariantsImageH1Equiv :
    H1 (G ⧸ H) (coindInvariantsImage G M H) ≃+ H2 (G ⧸ H) (FixedPoints.addSubgroup H M) := by
  obtain ⟨_, _⟩ := subsingleton_H1_H2_quot_invariants_discreteCoind_bot (M := M) H
  exact AddEquiv.ofBijective (coindInvariantsLeftShortExact H).explicitDelta1
    (coindInvariantsLeftShortExact H).explicitDelta1_bijective_of_subsingleton

/-- Short exact sequence `0 → coindInvariantsImage G M H → (CoindQuotient G ⊥ M)^H →
DiscreteH1 H M → 0`. -/
@[expose] noncomputable def coindInvariantsRightShortExact :
    DiscreteShortExact (G ⧸ H) (coindInvariantsImage G M H)
      (FixedPoints.addSubgroup H (CoindQuotient G ⊥ M)) (DiscreteH1 H M) := by
  obtain ⟨_, -⟩ := subsingleton_H1_H2_res_discreteCoind_bot (M := M) H
  exact
    { incl := (coindInvariantsImage G M H).subtype
      proj := (discreteH1Equiv H M).symm.toAddMonoidHom.comp
        ((coindShortExact G ⊥ M).restrict H).explicitDelta0
      incl_equivariant := fun _ _ ↦ rfl
      proj_equivariant := fun q c ↦ by
        induction q using QuotientGroup.induction_on with
        | H g =>
          apply (discreteH1Equiv H M).injective
          rw [discreteH1_quot_smul_mk]
          simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
            AddEquiv.apply_symm_apply]
          have hnat := ((coindShortExact G ⊥ M).restrict H).explicitDelta0_naturality
            ((coindShortExact G ⊥ M).restrict H) (H.inverseConjugationHom g)
            (DistribSMul.toAddMonoidHom M g)
            (DistribSMul.toAddMonoidHom (DiscreteCoind G ⊥ M) g)
            (DistribSMul.toAddMonoidHom (CoindQuotient G ⊥ M) g)
            (H.inverseConjugationHom_smul g) (H.inverseConjugationHom_smul g)
            (fun a ↦ by
              simp only [DistribSMul.toAddMonoidHom_apply, DiscreteShortExact.restrict_incl]
              exact ((coindShortExact G ⊥ M).incl_equivariant g a).symm)
            (fun b ↦ by
              simp only [DistribSMul.toAddMonoidHom_apply, DiscreteShortExact.restrict_proj]
              exact ((coindShortExact G ⊥ M).proj_equivariant g b).symm)
            c (QuotientGroup.mk g • c) (by
              rw [DistribSMul.toAddMonoidHom_apply, coe_quotient_smul_fixedPoints_addSubgroup,
                coe_smul_fixedPoints_addSubgroup])
          rw [← explicitConj1_eq_explicitMap1 H g] at hnat
          exact hnat.symm
      incl_injective := Subtype.val_injective
      proj_surjective := (discreteH1Equiv H M).symm.surjective.comp
        ((coindShortExact G ⊥ M).restrict H).explicitDelta0_surjective_of_subsingleton
      exact := fun c ↦ by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.map_eq_zero_iff]
        rw [← AddMonoidHom.mem_ker, ← ((coindShortExact G ⊥ M).restrict H).explicitLongExact_H0C]
        exact ⟨fun hc ↦ ⟨⟨c, hc⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.2⟩ }

/-- Dimension-shifting isomorphism `(H¹_cont(H, CoindQuotient G ⊥ M))^{G/H} ≃+
H²_cont(H, M)^{G/H}`. -/
@[expose] noncomputable def dimensionShiftH1ConjInvariantsEquiv :
    H1ConjInvariants G (CoindQuotient G ⊥ M) H ≃+ H2ConjInvariants G M H := by
  obtain ⟨_, _⟩ := subsingleton_H1_H2_res_discreteCoind_bot (M := M) H
  let δH : H1 H (CoindQuotient G ⊥ M) ≃+ H2 H M :=
    AddEquiv.ofBijective ((coindShortExact G ⊥ M).restrict H).explicitDelta1
      ((coindShortExact G ⊥ M).restrict H).explicitDelta1_bijective_of_subsingleton
  have hcomm (g : G) (x : H1 H (CoindQuotient G ⊥ M)) :
      explicitConj2 H g (δH x) = δH (explicitConj1 H g x) := by
    have : CompactSpace H := isCompact_iff_compactSpace.mp hHc.isCompact
    have hnat := ((coindShortExact G ⊥ M).restrict H).explicitDelta1_naturality
      ((coindShortExact G ⊥ M).restrict H) (H.inverseConjugationHom g)
      (DistribSMul.toAddMonoidHom M g)
      (DistribSMul.toAddMonoidHom (DiscreteCoind G ⊥ M) g)
      (DistribSMul.toAddMonoidHom (CoindQuotient G ⊥ M) g)
      (H.inverseConjugationHom_smul g) (H.inverseConjugationHom_smul g)
      (H.inverseConjugationHom_smul g)
      (fun a ↦ by
        simp only [DistribSMul.toAddMonoidHom_apply, DiscreteShortExact.restrict_incl]
        exact ((coindShortExact G ⊥ M).incl_equivariant g a).symm)
      (fun b ↦ by
        simp only [DistribSMul.toAddMonoidHom_apply, DiscreteShortExact.restrict_proj]
        exact ((coindShortExact G ⊥ M).proj_equivariant g b).symm) x
    rw [← explicitConj1_eq_explicitMap1 H g] at hnat
    exact hnat
  exact
    { toFun := fun x ↦ ⟨δH x.1, fun g ↦ by
        rw [hcomm, (mem_H1ConjInvariants_iff G (CoindQuotient G ⊥ M) H).mp x.2 g]⟩
      invFun := fun y ↦ ⟨δH.symm y.1,
        (mem_H1ConjInvariants_iff G (CoindQuotient G ⊥ M) H).mpr fun g ↦ δH.injective (by
          rw [← hcomm, AddEquiv.apply_symm_apply, y.2 g])⟩
      left_inv := fun x ↦ Subtype.ext (δH.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (δH.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add δH x.1 y.1) }

@[simp]
theorem coe_dimensionShiftH1ConjInvariantsEquiv_apply
    (x : H1ConjInvariants G (CoindQuotient G ⊥ M) H) :
    (dimensionShiftH1ConjInvariantsEquiv H x : H2 H M) =
      ((coindShortExact G ⊥ M).restrict H).explicitDelta1 x.1 := by
  simp [dimensionShiftH1ConjInvariantsEquiv]

/-- Equivalence `(δ⁰_H)_* : H¹_cont(G ⧸ H, (CoindQuotient G ⊥ M)^H) ≃+
H¹_cont(G ⧸ H, DiscreteH1 H M)` when `H²(G ⧸ H, M^H) = 0` and `H²(G ⧸ H, B) = 0`. -/
@[expose] noncomputable def hochschildSerreSourceEquiv
    [Subsingleton (H2 (G ⧸ H) (FixedPoints.addSubgroup H M))]
    [Subsingleton (H2 (G ⧸ H) (coindInvariantsImage G M H))] :
    H1 (G ⧸ H) (FixedPoints.addSubgroup H (CoindQuotient G ⊥ M)) ≃+
      H1 (G ⧸ H) (DiscreteH1 H M) := by
  have : Subsingleton (H1 (G ⧸ H) (coindInvariantsImage G M H)) :=
    (coindInvariantsImageH1Equiv (M := M) H).toEquiv.subsingleton
  let S₂ := coindInvariantsRightShortExact (M := M) H
  refine AddEquiv.ofBijective
    (explicitCoeff1 (G ⧸ H) _ S₂.projDistribMulActionHom continuous_of_discreteTopology) ⟨?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, ← S₂.explicitLongExact_H1B, eq_bot_iff]
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z 0, map_zero]
    exact AddSubgroup.zero_mem _
  · intro y
    have hy : y ∈ S₂.explicitDelta1.ker := Subsingleton.elim (S₂.explicitDelta1 y) 0
    rwa [← S₂.explicitLongExact_H1C] at hy

/-- **The Hochschild–Serre degree-two map**
`ι_HS : H¹_cont(G ⧸ H, DiscreteH1 H M) →+ H²_cont(G, M)`. -/
@[expose] noncomputable def hochschildSerreMap
    [Subsingleton (H2 (G ⧸ H) (FixedPoints.addSubgroup H M))]
    [Subsingleton (H2 (G ⧸ H) (coindInvariantsImage G M H))] :
    H1 (G ⧸ H) (DiscreteH1 H M) →+ H2 G M :=
  (explicitDimensionShift1 G M).toAddMonoidHom.comp <|
    (explicitInfl1 G (CoindQuotient G ⊥ M) H).comp
      (hochschildSerreSourceEquiv (M := M) H).symm.toAddMonoidHom

/-- **General Hochschild–Serre degree-two short exact sequence**: under
`H²(G ⧸ H, M^H) = 0`, `H²(G ⧸ H, B) = 0`, and `H²(G ⧸ H, H¹(H, M)) = 0`,
`0 → H¹_cont(G ⧸ H, DiscreteH1 H M) → H²_cont(G, M) → H²_cont(H, M)^{G/H} → 0` is short exact. -/
theorem hochschildSerre_shortExact_of_subsingleton
    [Subsingleton (H2 (G ⧸ H) (FixedPoints.addSubgroup H M))]
    [Subsingleton (H2 (G ⧸ H) (coindInvariantsImage G M H))]
    [Subsingleton (H2 (G ⧸ H) (DiscreteH1 H M))] :
    Injective (hochschildSerreMap (M := M) H) ∧
      Exact (hochschildSerreMap (M := M) H) (explicitResConj2 G M H) ∧
      Surjective (explicitResConj2 G M H) := by
  let Q := CoindQuotient G ⊥ M
  let S₂ := coindInvariantsRightShortExact (M := M) H
  have hQ_sub : Subsingleton (H2 (G ⧸ H) (FixedPoints.addSubgroup H Q)) := by
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    have hz : z ∈ (explicitCoeff2 (G ⧸ H) _ S₂.projDistribMulActionHom
        continuous_of_discreteTopology).ker := Subsingleton.elim _ 0
    rw [← S₂.explicitLongExact_H2B] at hz
    obtain ⟨w, rfl⟩ := hz
    rw [Subsingleton.elim w 0, map_zero]
  have hinj : Injective (hochschildSerreMap (M := M) H) :=
    (explicitDimensionShift1 G M).injective.comp <|
      (explicitInfl1_injective G Q H).comp (hochschildSerreSourceEquiv (M := M) H).symm.injective
  have hres_comm (x : H1 G Q) :
      explicitResConj2 G M H (explicitDimensionShift1 G M x) =
        dimensionShiftH1ConjInvariantsEquiv H (explicitResConj1 G Q H x) := by
    apply Subtype.ext
    rw [coe_explicitResConj2, coe_dimensionShiftH1ConjInvariantsEquiv_apply,
      coe_explicitResConj1, explicitDimensionShift1_apply]
    exact (coindShortExact G ⊥ M).explicitDelta1_res H x
  have hexact : Exact (hochschildSerreMap (M := M) H) (explicitResConj2 G M H) := by
    intro y
    obtain ⟨x, rfl⟩ := (explicitDimensionShift1 G M).surjective y
    rw [hres_comm, AddEquiv.map_eq_zero_iff, ← AddMonoidHom.mem_ker,
      ← explicitInfResConj_exact G Q H]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      exact ⟨hochschildSerreSourceEquiv (M := M) H u, by simp [hochschildSerreMap, Q]⟩
    · rintro ⟨v, hv⟩
      refine ⟨(hochschildSerreSourceEquiv (M := M) H).symm v, ?_⟩
      exact (explicitDimensionShift1 G M).injective hv
  have hsurj : Surjective (explicitResConj2 G M H) := by
    intro z
    let zQ := (dimensionShiftH1ConjInvariantsEquiv H).symm z
    have htg : zQ ∈ (transgression G Q H hHc).ker := hQ_sub.elim (transgression G Q H hHc zQ) 0
    rw [← fiveTerm_exact_H1N G Q H hHc] at htg
    obtain ⟨x, hx⟩ := htg
    exact ⟨explicitDimensionShift1 G M x, by rw [hres_comm, hx, AddEquiv.apply_symm_apply]⟩
  exact ⟨hinj, hexact, hsurj⟩

end DimensionShiftDescent

attribute [local instance] instDistribMulActionCoindInvariantsImage
attribute [local instance] instContinuousSMulCoindInvariantsImage

section CohomologicalDimensionOneDescent

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (H : Subgroup G) [H.Normal] [hHc : IsClosed (H : Set G)]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [H.Normal]
  [hHc : IsClosed (H : Set G)] in
/-- `DiscreteH1 H M` is `p`-primary torsion whenever `H` is compact and `M` is discrete
`p`-primary torsion. -/
theorem isAddPGroup_discreteH1 [CompactSpace H] (hM : IsAddPGroup p M) :
    IsAddPGroup p (DiscreteH1 H M) := by
  intro x
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (discreteH1Equiv H M x)
  choose k hk using hM
  have hfin : (Set.range (c : H → M)).Finite :=
    (isCompact_range (mem_Z1_iff.mp c.2).1).finite_of_discrete
  let K := hfin.toFinset.sup k
  refine ⟨K, (discreteH1Equiv H M).injective ?_⟩
  rw [map_nsmul, ← hc, ← QuotientAddGroup.mk_nsmul, map_zero, QuotientAddGroup.eq_zero_iff]
  suffices hzero : p ^ K • c = 0 by
    rw [hzero]
    exact ZeroMemClass.zero_mem _
  ext h
  rw [AddSubgroup.coe_nsmul, Pi.smul_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  obtain ⟨d, hd⟩ := pow_dvd_pow p
    (Finset.le_sup (f := k) (hfin.mem_toFinset.mpr (Set.mem_range_self h)))
  rw [hd, mul_comm, mul_smul, hk, smul_zero]

private lemma isAddPGroup_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Injective f) (hB : IsAddPGroup p B) : IsAddPGroup p A := fun a ↦ by
  obtain ⟨k, hk⟩ := hB (f a)
  exact ⟨k, hf (by rw [map_nsmul, hk, map_zero])⟩

/-- **Degree-one short exact inflation–restriction descent** when `cd_p(G ⧸ H) ≤ 1` and `M` is
discrete `p`-primary torsion. -/
theorem infRes1_shortExact_of_cohomologicalDimensionLE_one
    (hcd : CohomologicalDimensionLE.{u} p (G ⧸ H) 1) (hM : IsAddPGroup p M) :
    Injective (explicitInfl1 G M H) ∧
      Exact (explicitInfl1 G M H) (explicitResConj1 G M H) ∧
      Surjective (explicitResConj1 G M H) := by
  have hMH : IsAddPGroup p (FixedPoints.addSubgroup H M) :=
    isAddPGroup_of_injective (FixedPoints.addSubgroup H M).subtype Subtype.val_injective hM
  have : Subsingleton (H2 (G ⧸ H) (FixedPoints.addSubgroup H M)) := hcd.subsingleton_H2 _ hMH
  refine ⟨explicitInfl1_injective G M H,
    AddMonoidHom.exact_iff.mpr (explicitInfResConj_exact G M H).symm, fun y ↦ ?_⟩
  have hy : y ∈ (transgression G M H hHc).ker := Subsingleton.elim _ 0
  rwa [← fiveTerm_exact_H1N G M H hHc] at hy

/-- **Unconditional Hochschild–Serre degree-two short exact descent** when `cd_p(G ⧸ H) ≤ 1` and
`M` is discrete `p`-primary torsion. -/
theorem hochschildSerre_shortExact_of_cohomologicalDimensionLE_one
    (hcd : CohomologicalDimensionLE.{u} p (G ⧸ H) 1) (hM : IsAddPGroup p M) :
    ∃ ι : H1 (G ⧸ H) (DiscreteH1 H M) →+ H2 G M,
      Injective ι ∧ Exact ι (explicitResConj2 G M H) ∧ Surjective (explicitResConj2 G M H) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hHc.isCompact
  have hMH : IsAddPGroup p (FixedPoints.addSubgroup H M) :=
    isAddPGroup_of_injective (FixedPoints.addSubgroup H M).subtype Subtype.val_injective hM
  have hQH : IsAddPGroup p (FixedPoints.addSubgroup H (CoindQuotient G ⊥ M)) :=
    isAddPGroup_of_injective (FixedPoints.addSubgroup H (CoindQuotient G ⊥ M)).subtype
      Subtype.val_injective (isAddPGroup_coindQuotient G ⊥ M hM)
  have hB : IsAddPGroup p (coindInvariantsImage G M H) :=
    isAddPGroup_of_injective (coindInvariantsImage G M H).subtype Subtype.val_injective hQH
  have : Subsingleton (H2 (G ⧸ H) (FixedPoints.addSubgroup H M)) := hcd.subsingleton_H2 _ hMH
  have : Subsingleton (H2 (G ⧸ H) (coindInvariantsImage G M H)) := hcd.subsingleton_H2 _ hB
  have : Subsingleton (H2 (G ⧸ H) (DiscreteH1 H M)) :=
    hcd.subsingleton_H2 _ (isAddPGroup_discreteH1 H hM)
  exact ⟨hochschildSerreMap H, hochschildSerre_shortExact_of_subsingleton H⟩

/-- **Hochschild–Serre coinvariant–invariant short exact sequence for `ℤ_p`-quotients**:
when `κ : (G ⧸ H) ≃ₜ* Multiplicative ℤ_[p]` with topological generator `γ = κ⁻¹(1)` and `M` is
discrete `p`-primary torsion, there is a short exact sequence
`0 → H¹_cont(H, M)_γ → H²_cont(G, M) → H²_cont(H, M)^γ → 0`. -/
theorem hochschildSerre_zpQuotient_shortExact [Fact p.Prime]
    (κ : (G ⧸ H) ≃ₜ* Multiplicative ℤ_[p]) (hM : IsAddPGroup p M) :
    let γ : G ⧸ H := κ.symm (Multiplicative.ofAdd 1)
    ∃ (f : coinvariants (intSmulEnd γ (DiscreteH1 H M)) →+ H2 G M)
      (g : H2 G M →+ invariants (intSmulEnd γ (DiscreteH2 H M))),
      Injective f ∧ Exact f g ∧ Surjective g := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hHc.isCompact
  let γ : G ⧸ H := κ.symm (Multiplicative.ofAdd 1)
  obtain ⟨hΓ, hgen, hfin⟩ := proP_topGen_of_equiv_padicInt κ
  obtain ⟨ι, hι_inj, h_ex, h_surj⟩ := hochschildSerre_shortExact_of_cohomologicalDimensionLE_one H
    (cohomologicalDimensionLE_one_of_equiv_padicInt κ) hM
  let e1 : H1 (G ⧸ H) (DiscreteH1 H M) ≃+ coinvariants (intSmulEnd γ (DiscreteH1 H M)) :=
    H1ProPProcyclicAddEquiv hΓ hgen hfin (DiscreteH1 H M) (isAddPGroup_discreteH1 H hM)
  let e2 : H2ConjInvariants G M H ≃+ invariants (intSmulEnd γ (DiscreteH2 H M)) :=
    (H2ConjInvariantsEquivH0 H).trans (H0TopGenAddEquiv hgen (DiscreteH2 H M))
  refine ⟨ι.comp e1.symm.toAddMonoidHom, e2.toAddMonoidHom.comp (explicitResConj2 G M H),
    hι_inj.comp e1.symm.injective, fun x ↦ ?_, e2.surjective.comp h_surj⟩
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.map_eq_zero_iff]
  rw [h_ex x]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨e1 y, by simpa using hy⟩, fun ⟨z, hz⟩ ↦ ⟨e1.symm z, hz⟩⟩

/-- **Finiteness criterion for `H²_cont(G, M)` across a `ℤ_p`-quotient**: `H²_cont(G, M)` is finite
if and only if both `H¹_cont(H, M)_γ` and `H²_cont(H, M)^γ` are finite. -/
theorem finite_H2_iff_of_zpQuotient [Fact p.Prime]
    (κ : (G ⧸ H) ≃ₜ* Multiplicative ℤ_[p]) (hM : IsAddPGroup p M) :
    let γ : G ⧸ H := κ.symm (Multiplicative.ofAdd 1)
    Finite (H2 G M) ↔
      Finite (coinvariants (intSmulEnd γ (DiscreteH1 H M))) ∧
        Finite (invariants (intSmulEnd γ (DiscreteH2 H M))) := by
  intro γ
  obtain ⟨f, g, hf, hfg, hg⟩ := hochschildSerre_zpQuotient_shortExact H κ hM
  refine ⟨fun _ ↦ ⟨Finite.of_injective f hf, Finite.of_surjective g hg⟩, fun ⟨hC, hI⟩ ↦ ?_⟩
  let _ := @Fintype.ofFinite (coinvariants (intSmulEnd γ (DiscreteH1 H M))) hC
  let _ := @Fintype.ofFinite (invariants (intSmulEnd γ (DiscreteH2 H M))) hI
  exact (AddGroup.fintypeOfKerLeRange f g fun x hx ↦ (hfg x).mp hx).finite

/-- **Exact `Nat.card` multiplicativity across a `ℤ_p`-quotient**:
`|H²_cont(G, M)| = |H¹_cont(H, M)_γ| * |H²_cont(H, M)^γ|`. -/
theorem natCard_H2_eq_mul_of_zpQuotient [Fact p.Prime]
    (κ : (G ⧸ H) ≃ₜ* Multiplicative ℤ_[p]) (hM : IsAddPGroup p M) :
    let γ : G ⧸ H := κ.symm (Multiplicative.ofAdd 1)
    Nat.card (H2 G M) =
      Nat.card (coinvariants (intSmulEnd γ (DiscreteH1 H M))) *
        Nat.card (invariants (intSmulEnd γ (DiscreteH2 H M))) := by
  intro γ
  obtain ⟨f, g, hf, hfg, hg⟩ := hochschildSerre_zpQuotient_shortExact H κ hM
  rw [← AddSubgroup.card_ker_mul_card_of_surjective (f := g) hg, AddMonoidHom.exact_iff.mp hfg]
  change Nat.card (Set.range f) * Nat.card (invariants (intSmulEnd γ (DiscreteH2 H M))) = _
  rw [Nat.card_congr (Equiv.ofInjective f hf).symm]

end CohomologicalDimensionOneDescent

end HochschildSerreDescent

/-! ### 2. Non-Vacuity Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- The principal unit `1 + p ∈ 1 + p ℤ_p ≤ ℤ_pˣ` for any prime `p` (including `p = 2`). -/
@[expose] noncomputable def oneAddPPrincipalUnit (p : ℕ) [Fact p.Prime] : unitsPrincipal p 1 :=
  unitsPrincipalMk (f := 1) one_ne_zero (v := 1 + (p : ℤ_[p])) (by simp)

/-- Continuous character `χ_{1+p} : Multiplicative ℤ_[p] →ₜ* ℤ_[p]ˣ` sending `1` to `1 + p`. -/
@[expose] noncomputable def oneAddPChar (p : ℕ) [Fact p.Prime] : Multiplicative ℤ_[p] →ₜ* ℤ_[p]ˣ :=
  (ContinuousMonoidHom.subgroupSubtype (unitsPrincipal p 1)).comp
    ((isProP_unitsPrincipal (p := p) zero_lt_one).padicPowHom (oneAddPPrincipalUnit p))

@[simp]
theorem coe_oneAddPChar_ofAdd_one (p : ℕ) [Fact p.Prime] :
    ((oneAddPChar p (Multiplicative.ofAdd 1) : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) := by
  simp [oneAddPChar, oneAddPPrincipalUnit]

/-- Twisted discrete continuous `Multiplicative ℤ_[p]`-module `ℤ / p^n ℤ` with `1 ↦ (1 + p) * ·`. -/
abbrev twistedZModPow (p : ℕ) [Fact p.Prime] (n : ℕ) : Type := ZModTwist (oneAddPChar p) n

theorem val_smul_ofAdd_one_twistedZModPow (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : twistedZModPow p n) :
    ((Multiplicative.ofAdd (1 : ℤ_[p]) • x : twistedZModPow p n)).val =
      (1 + (p : ZMod (p ^ n))) * x.val := by
  rw [ZModTwist.val_smul, charScalar_apply, coe_oneAddPChar_ofAdd_one, map_add, map_one,
    map_natCast]

theorem val_augMap_twistedZModPow (p : ℕ) [Fact p.Prime] (n : ℕ) (x : twistedZModPow p n) :
    (augMap (intSmulEnd (Multiplicative.ofAdd (1 : ℤ_[p])) (twistedZModPow p n)) x).val =
      (p : ZMod (p ^ n)) * x.val := by
  rw [augMap_apply, smulEnd_apply, ZModTwist.val_sub, val_smul_ofAdd_one_twistedZModPow]
  ring

/-- For `n ≥ 2`, the action of `Multiplicative ℤ_[p]` on `twistedZModPow p n` is nontrivial. -/
theorem exists_smul_ne_self_twistedZModPow (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : twistedZModPow p n, Multiplicative.ofAdd (1 : ℤ_[p]) • x ≠ x := by
  refine ⟨⟨1⟩, fun h ↦ ?_⟩
  have hval := congrArg ZModTwist.val h
  rw [val_smul_ofAdd_one_twistedZModPow, mul_one, add_eq_left] at hval
  have hle : p ^ n ≤ p := Nat.le_of_dvd hp.out.pos ((ZMod.natCast_eq_zero_iff p (p ^ n)).mp hval)
  have hlt : p < p ^ n := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ n := Nat.pow_lt_pow_right hp.out.one_lt hn
  omega

/-- Isomorphism identifying the coinvariants of `twistedZModPow p n` (`1 ≤ n`) with `ZMod p`. -/
@[expose]
noncomputable def coinvariantsTwistedZModPowEquiv (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    coinvariants (intSmulEnd (Multiplicative.ofAdd (1 : ℤ_[p])) (twistedZModPow p n)) ≃+
      ZMod p := by
  have hdvd : p ∣ p ^ n := dvd_pow_self p (by omega : n ≠ 0)
  let eZ := ZModTwist.equiv (oneAddPChar p) n
  let φ : twistedZModPow p n →+ ZMod p := (ZMod.castHom hdvd (ZMod p)).toAddMonoidHom.comp eZ
  have hφ_surj : Surjective φ := (ZMod.castHom_surjective hdvd).comp eZ.surjective
  have hker : (LinearMap.range (augMap (intSmulEnd (Multiplicative.ofAdd (1 : ℤ_[p]))
      (twistedZModPow p n)))).toAddSubgroup = φ.ker := by
    ext x
    rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddMonoidHom.mem_ker]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      let ay := augMap (intSmulEnd (Multiplicative.ofAdd (1 : ℤ_[p])) (twistedZModPow p n)) y
      have hphi : φ ay = ZMod.castHom hdvd (ZMod p) ay.val := by
        change ZMod.castHom hdvd (ZMod p) (eZ ay) = _
        rw [show eZ ay = ay.val from ZModTwist.equiv_apply (oneAddPChar p) n ay]
      rw [hphi, val_augMap_twistedZModPow, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
    · have hcast : ((x.val.val : ℕ) : ZMod p) = 0 := by
        have hx' : ZMod.castHom hdvd (ZMod p) x.val = 0 := by
          simpa [φ, eZ] using hx
        rwa [← ZMod.natCast_zmod_val x.val, map_natCast] at hx'
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val.val p).mp hcast
      refine ⟨⟨(q : ZMod (p ^ n))⟩, eZ.injective ?_⟩
      simp only [eZ, ZModTwist.equiv_apply, val_augMap_twistedZModPow, ← Nat.cast_mul, ← hq,
        ZMod.natCast_zmod_val]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)

theorem natCard_coinvariants_twistedZModPow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (coinvariants (intSmulEnd (Multiplicative.ofAdd (1 : ℤ_[p]))
      (twistedZModPow p n))) = p := by
  rw [Nat.card_congr (coinvariantsTwistedZModPowEquiv p hn).toEquiv, Nat.card_zmod]

theorem natCard_invariants_twistedZModPow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (invariants (intSmulEnd (Multiplicative.ofAdd (1 : ℤ_[p]))
      (twistedZModPow p n))) = p := by
  rw [natCard_invariants_eq_natCard_coinvariants, natCard_coinvariants_twistedZModPow p hn]

theorem nontrivial_of_natCard_eq_prime {X : Type*} {p : ℕ} [hp : Fact p.Prime]
    (h : Nat.card X = p) : Nontrivial X := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  rcases isEmpty_or_nonempty X with hem | hne
  · let _ : Fintype X := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero] at h
    exact hp.out.ne_zero h.symm
  · obtain ⟨x₀⟩ := hne
    have : Unique X := ⟨⟨x₀⟩, fun y ↦ hsub.elim y x₀⟩
    rw [Nat.card_unique] at h
    exact hp.out.ne_one h.symm

/-- **Combined witness on `twistedZModPow p n` (`1 ≤ n`)**: nontrivial invariants and coinvariants
of equal cardinality `p`, `|H⁰_cont| = |H¹_cont| = p`, and `H²_cont(ℤ_p, M_n) = 0`. -/
theorem padicInt_twistedZModPow_cohomology (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (invariants (intSmulEnd (Multiplicative.ofAdd (1 : ℤ_[p]))
      (twistedZModPow p n))) ∧
    Nontrivial (coinvariants (intSmulEnd (Multiplicative.ofAdd (1 : ℤ_[p]))
      (twistedZModPow p n))) ∧
    Nat.card (H0 (Multiplicative ℤ_[p]) (twistedZModPow p n)) = p ∧
    Nat.card (H1 (Multiplicative ℤ_[p]) (twistedZModPow p n)) = p ∧
    Subsingleton (H2 (Multiplicative ℤ_[p]) (twistedZModPow p n)) := by
  have hI := natCard_invariants_twistedZModPow p hn
  have hC := natCard_coinvariants_twistedZModPow p hn
  refine ⟨nontrivial_of_natCard_eq_prime hI, nontrivial_of_natCard_eq_prime hC, ?_, ?_,
    subsingleton_H2_multiplicative_padicInt p (twistedZModPow p n)
      (ZModTwist.isAddPGroup (oneAddPChar p) n)⟩
  · rw [Nat.card_congr (H0TopGenAddEquiv (topologicallyGenerates_ofAdd_one_padicInt p)
      (twistedZModPow p n)).toEquiv, hI]
  · rw [Nat.card_congr (H1PadicIntAddEquiv p (twistedZModPow p n)
      (ZModTwist.isAddPGroup (oneAddPChar p) n)).toEquiv, hC]

/-- Discrete finite cyclic group `C_p = Multiplicative (ZMod p)`. -/
@[expose] def DiscreteCyclicGroup (p : ℕ) : Type := Multiplicative (ZMod p)

/-- Commutative group structure on `DiscreteCyclicGroup p`. -/
@[expose, instance_reducible]
def instCommGroupDiscreteCyclicGroup (p : ℕ) : CommGroup (DiscreteCyclicGroup p) :=
  inferInstanceAs (CommGroup (Multiplicative (ZMod p)))

/-- Finite type structure on `DiscreteCyclicGroup p` for nonzero `p`. -/
@[expose, instance_reducible]
def instFintypeDiscreteCyclicGroup (p : ℕ) [NeZero p] : Fintype (DiscreteCyclicGroup p) :=
  inferInstanceAs (Fintype (Multiplicative (ZMod p)))

/-- Discrete topological space structure on `DiscreteCyclicGroup p`. -/
@[expose, instance_reducible]
def instTopologicalSpaceDiscreteCyclicGroup (p : ℕ) :
    TopologicalSpace (DiscreteCyclicGroup p) := ⊥

attribute [local instance] instCommGroupDiscreteCyclicGroup instFintypeDiscreteCyclicGroup
attribute [local instance] instTopologicalSpaceDiscreteCyclicGroup

theorem instDiscreteTopologyDiscreteCyclicGroup (p : ℕ) :
    DiscreteTopology (DiscreteCyclicGroup p) := ⟨rfl⟩

attribute [local instance] instDiscreteTopologyDiscreteCyclicGroup

/-- Trivial discrete `DiscreteCyclicGroup p`-module carrier `ZMod p`. -/
@[expose] def TrivialCyclicZMod (p : ℕ) : Type := ZMod p

/-- Additive commutative group structure on `TrivialCyclicZMod p`. -/
@[expose, instance_reducible]
def instAddCommGroupTrivialCyclicZMod (p : ℕ) : AddCommGroup (TrivialCyclicZMod p) :=
  inferInstanceAs (AddCommGroup (ZMod p))

/-- Discrete topological space structure on `TrivialCyclicZMod p`. -/
@[expose, instance_reducible]
def instTopologicalSpaceTrivialCyclicZMod (p : ℕ) :
    TopologicalSpace (TrivialCyclicZMod p) := ⊥

attribute [local instance] instAddCommGroupTrivialCyclicZMod
attribute [local instance] instTopologicalSpaceTrivialCyclicZMod

theorem instDiscreteTopologyTrivialCyclicZMod (p : ℕ) :
    DiscreteTopology (TrivialCyclicZMod p) := ⟨rfl⟩

attribute [local instance] instDiscreteTopologyTrivialCyclicZMod

/-- Trivial distributive `DiscreteCyclicGroup p`-action on `TrivialCyclicZMod p`. -/
@[expose, instance_reducible]
def instDistribMulActionTrivialCyclicZMod (p : ℕ) :
    DistribMulAction (DiscreteCyclicGroup p) (TrivialCyclicZMod p) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

attribute [local instance] instDistribMulActionTrivialCyclicZMod

theorem instContinuousSMulTrivialCyclicZMod (p : ℕ) :
    ContinuousSMul (DiscreteCyclicGroup p) (TrivialCyclicZMod p) :=
  ⟨continuous_snd⟩

attribute [local instance] instContinuousSMulTrivialCyclicZMod

/-- **Finite-cyclic sharpness isomorphism `H²_cont(C_p, ℤ/pℤ) ≃+ ℤ/pℤ`.** -/
@[expose] noncomputable def finiteCyclicH2ZModEquiv (p : ℕ) [Fact p.Prime] :
    H2 (DiscreteCyclicGroup p) (TrivialCyclicZMod p) ≃+ ZMod p := by
  let g : DiscreteCyclicGroup p := Multiplicative.ofAdd (1 : ZMod p)
  have hg : ∀ x : DiscreteCyclicGroup p, x ∈ Subgroup.zpowers g := fun x ↦ by
    let x' : Multiplicative (ZMod p) := x
    have hx' : (Multiplicative.ofAdd (1 : ZMod p)) ^ (x'.toAdd.val : ℤ) = x' := by
      rw [zpow_natCast, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    exact ⟨(x'.toAdd.val : ℤ), hx'⟩
  let e1 := explicitH2CyclicEquiv (DiscreteCyclicGroup p) (TrivialCyclicZMod p) g hg
  have hnorm_bot : (groupNorm (DiscreteCyclicGroup p) (TrivialCyclicZMod p)).range.addSubgroupOf
      (H0 (DiscreteCyclicGroup p) (TrivialCyclicZMod p)) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨m, hm⟩ := AddSubgroup.mem_addSubgroupOf.mp hy
    rw [AddSubgroup.mem_bot]
    apply Subtype.ext
    rw [← hm, groupNorm_apply]
    have htriv : ∀ x : DiscreteCyclicGroup p, x • m = m := fun _ ↦ rfl
    simp only [htriv]
    let m' : ZMod p := m
    have hsum : (∑ _x : Multiplicative (ZMod p), m') = (0 : ZMod p) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card,
        nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    exact hsum
  let e2 : (H0 (DiscreteCyclicGroup p) (TrivialCyclicZMod p) ⧸
      (groupNorm (DiscreteCyclicGroup p) (TrivialCyclicZMod p)).range.addSubgroupOf
        (H0 (DiscreteCyclicGroup p) (TrivialCyclicZMod p))) ≃+
      H0 (DiscreteCyclicGroup p) (TrivialCyclicZMod p) :=
    (QuotientAddGroup.quotientAddEquivOfEq hnorm_bot).trans QuotientAddGroup.quotientBot
  let e3 : H0 (DiscreteCyclicGroup p) (TrivialCyclicZMod p) ≃+ ZMod p :=
    { toFun := fun x ↦ (x.1 : ZMod p)
      invFun := fun z ↦ ⟨z, (FixedPoints.mem_addSubgroup _ _ _).mpr fun _ ↦ rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact (e1.trans e2).trans e3

/-- **Sharpness counterexample**: `H²_cont(C_p, ℤ/pℤ)` is nontrivial of cardinality `p`. -/
theorem nontrivial_H2_finiteCyclic_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (H2 (DiscreteCyclicGroup p) (TrivialCyclicZMod p)) ∧
      Nat.card (H2 (DiscreteCyclicGroup p) (TrivialCyclicZMod p)) = p := by
  let e := finiteCyclicH2ZModEquiv p
  have hcard : Nat.card (H2 (DiscreteCyclicGroup p) (TrivialCyclicZMod p)) = p := by
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  exact ⟨nontrivial_of_natCard_eq_prime hcard, hcard⟩

end WitnessesAndSharpness

end PaperLib.Iwasawa.ProcyclicDescent

end
