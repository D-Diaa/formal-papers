/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.PadicGL.FrobeniusIntegral

import PaperLib.RepresentationTheory.SmoothAdmissible.DiscreteBridge
import PaperLib.RepresentationTheory.SmoothAdmissible.Schur
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Orbit Filtrations, Iwasawa Compactness, Baire Homeomorphism, and Clopen Lifting

This module develops (under standard Lean axioms) topological and representation-theoretic
foundations for parabolic
restriction and double-coset filtrations on $\mathrm{GL}_r(F)$ over a non-Archimedean local
field $F$:

1. **Parabolic restriction and orbit-support subrepresentations**: `PadicGL.subgroupOfToLeft`,
   `PadicGL.parabolicSubgroupRep`, `PadicGL.restrictToSubgroupMap`,
   `PadicGL.restrictToClosedOrbitMap`, `PadicGL.doubleCoset`, `PadicGL.orbitPartialUnion`,
   `PadicGL.orbitInducingSubgroup`, `PadicGL.conjSubgroupToParabolic`, `PadicGL.orbitInducingRep`,
   `PadicGL.orbitStabilizerSubgroup`, `PadicGL.inflateTwoBlockRep`, `PadicGL.orbitModulusChar`,
   `PadicGL.orbitSupportSubmodule`, and `PadicGL.orbitSupportSubrep`.
2. **standard Lean axioms Iwasawa compactness**: for every $a, b \in \mathbb{N}$,
   $P_{a,b}(F) \cdot \mathrm{GL}_{a+b}(\mathcal{O}_F) = \mathrm{GL}_{a+b}(F)$
   (`PadicGL.exists_isCompact_twoBlockParabolic_mul_eq_univ`), so
   $P_{a,b}(F) \backslash \mathrm{GL}_{a+b}(F)$ is compact Hausdorff
   (`PadicGL.compactSpace_quotient_twoBlockParabolic`).
3. **Under standard Lean axioms, smoothness, modular-character transport, Baire orbit
   homeomorphism, and clopen
   partition lifting**: for any locally closed double coset $P \eta H \subseteq Y$, Baire category
   gives $(H \cap \eta^{-1} P \eta) \backslash H \simeq_{\mathrm{top}} \pi(P \eta H)$
   (`PadicGL.orbitQuotientHomeomorph`), and clopen partition lifting produces smooth parabolic
   lifts (`PadicGL.exists_parabolicInd_lift_of_orbit_locallyClosed`).

## Main declarations

* `PadicGL.subgroupOfToLeft`, `PadicGL.parabolicSubgroupRep`, `PadicGL.restrictToSubgroupMap`,
  `PadicGL.restrictToClosedOrbitMap`, `PadicGL.doubleCoset`, `PadicGL.orbitPartialUnion`,
  `PadicGL.orbitSupportSubmodule`, `PadicGL.orbitSupportSubrep`,
  `PadicGL.orbitStabilizerSubgroup`, `PadicGL.isClosed_orbitStabilizerSubgroup`,
  `PadicGL.orbitInducingSubgroup`, `PadicGL.conjSubgroupToParabolic`, `PadicGL.orbitInducingRep`,
  `PadicGL.orbitModulusChar`, `PadicGL.inflateTwoBlockRep`.
* `PadicGL.exists_isCompact_twoBlockParabolic_mul_eq_univ`,
  `PadicGL.compactSpace_quotient_twoBlockParabolic`.
* `PadicGL.continuous_twoBlockLeviProj`, `PadicGL.isSmooth_twoBlockParabolicRep`,
  `PadicGL.intertwiningMapCharTwistEquiv`, `PadicGL.modularCharacter_map_homeomorph`,
  `PadicGL.orbitQuotientFun`, `PadicGL.orbitQuotientHomeomorph`,
  `PadicGL.exists_compact_mul_of_isCompact_quotient`,
  `PadicGL.exists_parabolicInd_lift_of_orbit_locallyClosed`.
-/

@[expose] public section

open MeasureTheory Filter Topology ValuativeRel
open scoped NNReal ENNReal Pointwise TensorProduct

namespace PadicGL

open PaperLib.ZelevinskyLanglands

universe u v w

/-! ### Section 1: Parabolic restriction, orbit stabilizers, and orbit support subrepresentations -/

section ParabolicRestriction

variable {G M W : Type*} [Group G] [Group M] [AddCommGroup W] [Module ℂ W]

/-- Canonical subgroup homomorphism $P \cap H$ (viewed as `P.subgroupOf H`) into $P$. -/
def subgroupOfToLeft (P H : Subgroup G) : P.subgroupOf H →* P where
  toFun p := ⟨p.1.1, p.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma coe_subgroupOfToLeft_apply (P H : Subgroup G) (p : P.subgroupOf H) :
    ((subgroupOfToLeft P H p : P) : G) = (p.1 : G) := rfl

/-- The $\delta$-twisted inflated representation $(\delta \sigma)|_{P \cap H}$ of
`P.subgroupOf H`. -/
def parabolicSubgroupRep (P H : Subgroup G) (q : P →* M) (δ : M →* ℂˣ)
    (σ : Representation ℂ M W) : Representation ℂ (P.subgroupOf H) W :=
  (σ.charTwist δ).comp (q.comp (subgroupOfToLeft P H))

lemma parabolicSubgroupRep_def (P H : Subgroup G) (q : P →* M) (δ : M →* ℂˣ)
    (σ : Representation ℂ M W) :
    parabolicSubgroupRep P H q δ σ = (σ.charTwist δ).comp (q.comp (subgroupOfToLeft P H)) := rfl

@[simp, grind =] lemma parabolicSubgroupRep_apply (P H : Subgroup G) (q : P →* M) (δ : M →* ℂˣ)
    (σ : Representation ℂ M W) (p : P.subgroupOf H) (w : W) :
    parabolicSubgroupRep P H q δ σ p w =
      (δ (q (subgroupOfToLeft P H p)) : ℂ) • σ (q (subgroupOfToLeft P H p)) w := by
  rw [parabolicSubgroupRep_def, MonoidHom.comp_apply, MonoidHom.comp_apply,
    Representation.charTwist_apply, LinearMap.smul_apply]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- standard Lean axioms $H$-equivariant restriction from smooth parabolic induction on $G$ to
smooth
induction from $P \cap H$ on $H$. -/
def restrictToSubgroupMap (P H : Subgroup G) (q : P →* M) (δ : M →* ℂˣ)
    (σ : Representation ℂ M W) :
    Representation.IntertwiningMap
      ((Representation.smoothParabolicInd P q δ σ).comp H.subtype)
      (Representation.smoothInd (P.subgroupOf H) (parabolicSubgroupRep P H q δ σ)) where
  toLinearMap :=
    { toFun f := ⟨fun h : H ↦ (f : G → W) (h : G), by
        obtain ⟨hL, K, hR⟩ := Representation.mem_smoothParabolicIndSubmodule_iff.mp f.2
        refine ⟨fun p h ↦ ?_, K.comap H.subtype continuous_subtype_val, fun u hu h ↦ hR u.1 hu h.1⟩
        change (f : G → W) ((p.1 : G) * (h : G)) = _
        have hp := hL (subgroupOfToLeft P H p) (h : G)
        rwa [coe_subgroupOfToLeft_apply, Units.smul_def, ← parabolicSubgroupRep_apply] at hp⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  isIntertwining' _ := LinearMap.ext fun _ ↦ Subtype.ext rfl

@[simp, grind =] lemma coe_restrictToSubgroupMap_apply (P H : Subgroup G) (q : P →* M)
    (δ : M →* ℂˣ) (σ : Representation ℂ M W)
    (f : Representation.smoothParabolicIndSubmodule P q δ σ) (h : H) :
    (restrictToSubgroupMap P H q δ σ f : H → W) h = (f : G → W) (h : G) := rfl

/-- standard Lean axioms $H$-equivariant restriction from smooth parabolic induction on $G$ to
compact smooth
induction on $H$ whenever $(P \cap H) \backslash H$ is compact (`(P.subgroupOf H) * C = univ`). -/
def restrictToClosedOrbitMap (P H : Subgroup G) (q : P →* M) (δ : M →* ℂˣ)
    (σ : Representation ℂ M W)
    (hcomp : ∃ C : Set H, IsCompact C ∧ ((P.subgroupOf H : Subgroup H) : Set H) * C = Set.univ) :
    Representation.IntertwiningMap
      ((Representation.smoothParabolicInd P q δ σ).comp H.subtype)
      (Representation.compactSmoothInd (P.subgroupOf H) (parabolicSubgroupRep P H q δ σ)) :=
  (Representation.compactSmoothIndEquivSmoothIndOfMulCompact
    (parabolicSubgroupRep P H q δ σ) hcomp).symm.toIntertwiningMap.comp
      (restrictToSubgroupMap P H q δ σ)

@[simp, grind =] lemma coe_restrictToClosedOrbitMap_apply (P H : Subgroup G) (q : P →* M)
    (δ : M →* ℂˣ) (σ : Representation ℂ M W)
    (hcomp : ∃ C : Set H, IsCompact C ∧ ((P.subgroupOf H : Subgroup H) : Set H) * C = Set.univ)
    (f : Representation.smoothParabolicIndSubmodule P q δ σ) (h : H) :
    (restrictToClosedOrbitMap P H q δ σ hcomp f : H → W) h = (f : G → W) (h : G) := rfl

end ParabolicRestriction

section OrbitFiltrationDefs

/-- The $(P, H)$-double coset $P \eta H \subseteq G$. -/
def doubleCoset {G : Type*} [Group G] (P H : Subgroup G) (η : G) : Set G :=
  {g : G | ∃ p ∈ P, ∃ h ∈ H, g = p * η * h}

lemma doubleCoset_def {G : Type*} [Group G] (P H : Subgroup G) (η : G) :
    doubleCoset P H η = {g : G | ∃ p ∈ P, ∃ h ∈ H, g = p * η * h} := rfl

@[simp, grind =] lemma mem_doubleCoset_iff {G : Type*} [Group G] {P H : Subgroup G} {η g : G} :
    g ∈ doubleCoset P H η ↔ ∃ p ∈ P, ∃ h ∈ H, g = p * η * h := Iff.rfl

/-- Partial union $Y_k = \bigcup_{j < k} P \eta_j H$ for $k \in \mathrm{Fin}\ (N + 1)$. -/
def orbitPartialUnion {G : Type*} [Group G] (P H : Subgroup G) {N : ℕ} (η : Fin N → G)
    (k : Fin (N + 1)) : Set G :=
  ⋃ j ∈ {j : Fin N | j.1 < k.1}, doubleCoset P H (η j)

lemma orbitPartialUnion_def {G : Type*} [Group G] (P H : Subgroup G) {N : ℕ} (η : Fin N → G)
    (k : Fin (N + 1)) :
    orbitPartialUnion P H η k = ⋃ j ∈ {j : Fin N | j.1 < k.1}, doubleCoset P H (η j) := rfl

@[simp, grind =] lemma orbitPartialUnion_zero {G : Type*} [Group G] (P H : Subgroup G) {N : ℕ}
    (η : Fin N → G) : orbitPartialUnion P H η 0 = ∅ := by
  ext g; simp [orbitPartialUnion]

/-- Partial unions $Y_k$ are monotone in $k$. -/
theorem orbitPartialUnion_mono {G : Type*} [Group G] (P H : Subgroup G) {N : ℕ} (η : Fin N → G)
    {k₁ k₂ : Fin (N + 1)} (h : k₁ ≤ k₂) :
    orbitPartialUnion P H η k₁ ⊆ orbitPartialUnion P H η k₂ := by
  intro g hg
  simp only [orbitPartialUnion, Set.mem_iUnion] at hg ⊢
  obtain ⟨j, hjk, hgj⟩ := hg; exact ⟨j, Nat.lt_of_lt_of_le hjk h, hgj⟩

/-- Every partial union $Y_k = \bigcup_{j < k} P \eta_j H$ is right-$H$-invariant. -/
theorem orbitPartialUnion_right_mul_mem {G : Type*} [Group G] (P H : Subgroup G) {N : ℕ}
    (η : Fin N → G) (k : Fin (N + 1)) {g : G} (hg : g ∈ orbitPartialUnion P H η k) (h : H) :
    g * (h : G) ∈ orbitPartialUnion P H η k := by
  simp only [orbitPartialUnion, Set.mem_iUnion, mem_doubleCoset_iff] at hg ⊢
  obtain ⟨j, hjk, p, hp, h', hh', rfl⟩ := hg
  exact ⟨j, hjk, p, hp, h' * (h : G), H.mul_mem hh' h.2, by group⟩

/-- Partial-union set difference: for pairwise disjoint double cosets $P \eta_j H$,
$Y_{i+1} \setminus P \eta_i H = Y_i$. -/
theorem orbitPartialUnion_succ_diff {G : Type*} [Group G] (P H : Subgroup G) {N : ℕ}
    (η : Fin N → G) (hdisj : ∀ i j : Fin N, i ≠ j →
      Disjoint (doubleCoset P H (η i)) (doubleCoset P H (η j))) (i : Fin N) :
    orbitPartialUnion P H η i.succ \ doubleCoset P H (η i) =
      orbitPartialUnion P H η i.castSucc := by
  ext g
  simp only [Set.mem_sdiff, orbitPartialUnion_def, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨j, hj_lt, hgj⟩, hg_not⟩
    have hj_ne : j ≠ i := fun hEq ↦ hg_not (hEq ▸ hgj)
    exact ⟨j, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj_lt) (Fin.val_ne_of_ne hj_ne), hgj⟩
  · rintro ⟨j, hj_lt, hgj⟩
    have hj_ne : j ≠ i := Fin.ne_of_lt hj_lt
    exact ⟨⟨j, Nat.lt_succ_of_lt hj_lt, hgj⟩,
      fun hgi ↦ Set.disjoint_left.mp (hdisj j i hj_ne) hgj hgi⟩

/-- Conjugated subgroup $H_\eta = H \cap \eta^{-1} P \eta$ as a subgroup of $H$. -/
def orbitInducingSubgroup {G : Type*} [Group G] (P H : Subgroup G) (η : G) : Subgroup H :=
  (P.map (MulAut.conj η⁻¹).toMonoidHom).subgroupOf H

lemma orbitInducingSubgroup_def {G : Type*} [Group G] (P H : Subgroup G) (η : G) :
    orbitInducingSubgroup P H η = (P.map (MulAut.conj η⁻¹).toMonoidHom).subgroupOf H := rfl

@[simp, grind =] lemma mem_orbitInducingSubgroup_iff {G : Type*} [Group G] {P H : Subgroup G}
    {η : G} {h : H} : h ∈ orbitInducingSubgroup P H η ↔ η * (h : G) * η⁻¹ ∈ P := by
  simp only [orbitInducingSubgroup_def, Subgroup.mem_subgroupOf, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  refine ⟨fun ⟨p, hp, hEq⟩ ↦ ?_, fun hmem ↦ ⟨η * (h : G) * η⁻¹, hmem, by group⟩⟩
  have : η * (h : G) * η⁻¹ = p := by rw [← hEq]; group
  rwa [this]

/-- Canonical conjugation homomorphism $H \cap \eta^{-1} P \eta \to P$, sending
$h \mapsto \eta h \eta^{-1}$. -/
def conjSubgroupToParabolic {G : Type*} [Group G] (P H : Subgroup G) (η : G) :
    orbitInducingSubgroup P H η →* P where
  toFun h := ⟨η * (h.1 : G) * η⁻¹, mem_orbitInducingSubgroup_iff.mp h.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

@[simp, grind =] lemma coe_conjSubgroupToParabolic_apply {G : Type*} [Group G] (P H : Subgroup G)
    (η : G) (h : orbitInducingSubgroup P H η) :
    ((conjSubgroupToParabolic P H η h : P) : G) = η * (h.1 : G) * η⁻¹ := rfl

/-- The orbit-inducing representation $\tau_\eta(h) = \delta(q(\eta h \eta^{-1}))
\sigma(q(\eta h \eta^{-1}))$ of $H_\eta = H \cap \eta^{-1} P \eta$. -/
def orbitInducingRep {G M W : Type*} [Group G] [Group M] [AddCommGroup W] [Module ℂ W]
    (P H : Subgroup G) (q : P →* M) (δ : M →* ℂˣ) (σ : Representation ℂ M W) (η : G) :
    Representation ℂ (orbitInducingSubgroup P H η) W :=
  (σ.charTwist δ).comp (q.comp (conjSubgroupToParabolic P H η))

lemma orbitInducingRep_def {G M W : Type*} [Group G] [Group M] [AddCommGroup W] [Module ℂ W]
    (P H : Subgroup G) (q : P →* M) (δ : M →* ℂˣ) (σ : Representation ℂ M W) (η : G) :
    orbitInducingRep P H q δ σ η = (σ.charTwist δ).comp (q.comp (conjSubgroupToParabolic P H η)) :=
  rfl

/-- The stabilizer subgroup $P_\eta = P_{a,b} \cap \eta H \eta^{-1} \le \mathrm{GL}_{a+b}(F)$. -/
def orbitStabilizerSubgroup (F : Type u) [Field F] (a b : ℕ)
    (H : Subgroup (GL (Fin (a + b)) F)) (η : GL (Fin (a + b)) F) :
    Subgroup (GL (Fin (a + b)) F) :=
  twoBlockParabolic F a b ⊓ H.map (MulAut.conj η).toMonoidHom

lemma orbitStabilizerSubgroup_def (F : Type u) [Field F] (a b : ℕ)
    (H : Subgroup (GL (Fin (a + b)) F)) (η : GL (Fin (a + b)) F) :
    orbitStabilizerSubgroup F a b H η =
      twoBlockParabolic F a b ⊓ H.map (MulAut.conj η).toMonoidHom := rfl

/-- Inflation of $\sigma_1 \boxtimes \sigma_2$ from the Levi $\mathrm{GL}_a(F) \times
\mathrm{GL}_b(F)$ to any subgroup $P_0 \le P_{a,b}(F)$. -/
noncomputable def inflateTwoBlockRep {F : Type u} [Field F] {a b : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (σ₁ : Representation ℂ (GL (Fin a) F) V₁) (σ₂ : Representation ℂ (GL (Fin b) F) V₂)
    (P₀ : Subgroup (GL (Fin (a + b)) F)) (hP₀ : P₀ ≤ twoBlockParabolic F a b) :
    Representation ℂ P₀ (V₁ ⊗[ℂ] V₂) :=
  (extTensor σ₁ σ₂).comp ((twoBlockLeviProj F a b).comp (Subgroup.inclusion hP₀))

lemma inflateTwoBlockRep_def {F : Type u} [Field F] {a b : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (σ₁ : Representation ℂ (GL (Fin a) F) V₁) (σ₂ : Representation ℂ (GL (Fin b) F) V₂)
    (P₀ : Subgroup (GL (Fin (a + b)) F)) (hP₀ : P₀ ≤ twoBlockParabolic F a b) :
    inflateTwoBlockRep σ₁ σ₂ P₀ hP₀ =
      (extTensor σ₁ σ₂).comp ((twoBlockLeviProj F a b).comp (Subgroup.inclusion hP₀)) := rfl

section LocalFieldOrbitDefs

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- When $H$ is closed in $\mathrm{GL}_{a+b}(F)$, every orbit stabilizer
$P_\eta = P_{a,b} \cap \eta H \eta^{-1}$ is closed. -/
theorem isClosed_orbitStabilizerSubgroup {a b : ℕ} {H : Subgroup (GL (Fin (a + b)) F)}
    (hH : IsClosed (H : Set (GL (Fin (a + b)) F))) (η : GL (Fin (a + b)) F) :
    IsClosed (orbitStabilizerSubgroup F a b H η : Set (GL (Fin (a + b)) F)) := by
  have hconj : IsClosed ((H.map (MulAut.conj η).toMonoidHom : Subgroup (GL (Fin (a + b)) F)) :
      Set (GL (Fin (a + b)) F)) := by
    have heq : ((H.map (MulAut.conj η).toMonoidHom : Subgroup (GL (Fin (a + b)) F)) :
        Set (GL (Fin (a + b)) F)) = (fun g ↦ η⁻¹ * g * η) ⁻¹' (H : Set (GL (Fin (a + b)) F)) := by
      ext g
      simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        Set.mem_preimage]
      refine ⟨fun ⟨h, hh, hEq⟩ ↦ ?_, fun hg ↦ ⟨η⁻¹ * g * η, hg, by group⟩⟩
      have : η⁻¹ * g * η = h := by rw [← hEq]; group
      rwa [this]
    rw [heq]; exact hH.preimage ((continuous_const_mul η⁻¹).mul_const η)
  exact (isClosed_twoBlockParabolic F a b).inter hconj

/-- The orbit modulus character $\delta_{P_0} \delta_{P_{a,b}}^{-1/2} : P_0 \to \mathbb{C}$ on a
closed subgroup $P_0 \le P_{a,b}(F)$. -/
noncomputable def orbitModulusChar {a b : ℕ} (P₀ : Subgroup (GL (Fin (a + b)) F))
    (hP₀ : P₀ ≤ twoBlockParabolic F a b) (hP₀_closed : IsClosed (P₀ : Set (GL (Fin (a + b)) F))) :
    P₀ →* ℂ :=
  let _ : LocallyCompactSpace P₀ := hP₀_closed.locallyCompactSpace
  modularCharComplex P₀ *
    ((Units.coeHom ℂ).comp
      (((twoBlockModularSqrtUnit F a b)⁻¹).comp
        ((twoBlockLeviProj F a b).comp (Subgroup.inclusion hP₀))))

@[simp, grind =] lemma orbitModulusChar_apply {a b : ℕ} (P₀ : Subgroup (GL (Fin (a + b)) F))
    (hP₀ : P₀ ≤ twoBlockParabolic F a b) (hP₀_closed : IsClosed (P₀ : Set (GL (Fin (a + b)) F)))
    [LocallyCompactSpace P₀] (p : P₀) :
    orbitModulusChar P₀ hP₀ hP₀_closed p =
      ((Measure.modularCharacter p : ℝ) : ℂ) *
        (((twoBlockModularSqrtUnit F a b (twoBlockLeviProj F a b ⟨p.1, hP₀ p.2⟩))⁻¹ : ℂˣ) : ℂ) :=
  rfl

/-- The submodule of `parabolicInd σ₁ σ₂` consisting of functions supported inside `Y`. -/
def orbitSupportSubmodule {a b : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (σ₁ : Representation ℂ (GL (Fin a) F) V₁) (σ₂ : Representation ℂ (GL (Fin b) F) V₂)
    (Y : Set (GL (Fin (a + b)) F)) :
    Submodule ℂ (Representation.smoothParabolicIndSubmodule (twoBlockParabolic F a b)
      (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂)) where
  carrier := {f | Function.support (f : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) ⊆ Y}
  zero_mem' := by simp
  add_mem' {f₁ f₂} h₁ h₂ := by
    change Function.support ((f₁ : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) +
      (f₂ : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂)) ⊆ Y
    exact (Function.support_add _ _).trans (Set.union_subset h₁ h₂)
  smul_mem' c f hf g hg := hf fun h0 ↦ hg (by
    change c • (f : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) g = 0; rw [h0, smul_zero])

@[simp, grind =] lemma mem_orbitSupportSubmodule_iff {a b : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (σ₁ : Representation ℂ (GL (Fin a) F) V₁) (σ₂ : Representation ℂ (GL (Fin b) F) V₂)
    (Y : Set (GL (Fin (a + b)) F))
    (f : Representation.smoothParabolicIndSubmodule (twoBlockParabolic F a b)
      (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂)) :
    f ∈ orbitSupportSubmodule σ₁ σ₂ Y ↔
      Function.support (f : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) ⊆ Y := Iff.rfl

/-- For a right-$H$-invariant subset $Y \subseteq \mathrm{GL}_{a+b}(F)$,
`orbitSupportSubmodule σ₁ σ₂ Y` is an $H$-subrepresentation of `(parabolicInd σ₁ σ₂)|_H`. -/
def orbitSupportSubrep {a b : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (σ₁ : Representation ℂ (GL (Fin a) F) V₁) (σ₂ : Representation ℂ (GL (Fin b) F) V₂)
    (H : Subgroup (GL (Fin (a + b)) F)) (Y : Set (GL (Fin (a + b)) F))
    (hY : ∀ g ∈ Y, ∀ h : H, g * (h : GL (Fin (a + b)) F) ∈ Y) :
    Subrepresentation ((parabolicInd σ₁ σ₂).comp H.subtype) where
  toSubmodule := orbitSupportSubmodule σ₁ σ₂ Y
  apply_mem_toSubmodule h f hf g hg := by
    have hback := hY (g * (h : GL (Fin (a + b)) F)) (hf hg) h⁻¹
    simpa [mul_assoc] using hback

@[simp, grind =] lemma orbitSupportSubrep_empty {a b : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (σ₁ : Representation ℂ (GL (Fin a) F) V₁) (σ₂ : Representation ℂ (GL (Fin b) F) V₂)
    (H : Subgroup (GL (Fin (a + b)) F)) :
    orbitSupportSubrep σ₁ σ₂ H ∅ (fun _ h _ ↦ False.elim h) = ⊥ := by
  apply Subrepresentation.toSubmodule_injective; ext f
  change Function.support (f : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) ⊆ ∅ ↔ f = 0
  rw [Set.subset_empty_iff, Function.support_eq_empty_iff]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h]; rfl⟩

@[simp, grind =] lemma orbitSupportSubrep_univ {a b : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (σ₁ : Representation ℂ (GL (Fin a) F) V₁) (σ₂ : Representation ℂ (GL (Fin b) F) V₂)
    (H : Subgroup (GL (Fin (a + b)) F)) :
    orbitSupportSubrep σ₁ σ₂ H Set.univ (fun _ _ _ ↦ trivial) = ⊤ := by
  apply Subrepresentation.toSubmodule_injective; ext f
  change Function.support (f : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) ⊆ Set.univ ↔ True
  simp

end LocalFieldOrbitDefs

end OrbitFiltrationDefs

/-! ### Section 2: standard Lean axioms Iwasawa compactness of $P_{a,b}(F) \backslash
\mathrm{GL}_{a+b}(F)$ -/

section IwasawaCompactness

section IntMatrices

variable {F : Type u} [Field F] [ValuativeRel F]

/-- Swap-column permutation matrix in $\mathrm{GL}_r(\mathcal{O}_F)$. -/
private def swapColGLInt {r : ℕ} (j₁ j₂ : Fin r) : glIntCompactSubgroup F r := by
  classical
  let σ := Equiv.swap j₁ j₂
  let M : Matrix (Fin r) (Fin r) F := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hM2 : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ j)]
    · simp only [M, Matrix.of_apply, ↓reduceIte, mul_one, σ, Equiv.swap_apply_self]
    · intro k _ hne; simp [M, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨⟨M, M, hM2, hM2⟩, ?_, ?_⟩ <;> intro i j <;> dsimp only [M, Matrix.of_apply] <;>
    split_ifs <;> simp

/-- Integral last-row shear matrix $I + e_r c^T \in \mathrm{GL}_{r+1}(\mathcal{O}_F)$ for
$c : \mathrm{Fin}\ (r + 1) \to \mathcal{O}_F$ with $c(\mathrm{last}\ r) = 0$. -/
private def lastRowShearGLInt {r : ℕ} (c : Fin (r + 1) → F) (hc_last : c (Fin.last r) = 0)
    (hc_int : ∀ j, c j ∈ 𝒪[F]) : glIntCompactSubgroup F (r + 1) := by
  classical
  let M : (Fin (r + 1) → F) → Matrix (Fin (r + 1)) (Fin (r + 1)) F := fun d ↦
    Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i = Fin.last r then d j else 0)
  have hmul : ∀ d : Fin (r + 1) → F, d (Fin.last r) = 0 → M d * M (-d) = 1 := fun d hd ↦ by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsplit : ∀ k : Fin (r + 1), M d i k * M (-d) k j =
        (if i = k then (if k = j then 1 else 0) + (if k = Fin.last r then -d j else 0) else 0) +
        (if i = Fin.last r then d k * (if k = j then 1 else 0) +
          (if k = Fin.last r then d k * (-d j) else 0) else 0) := fun k ↦ by
      simp only [M, Matrix.of_apply, Pi.neg_apply]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin (r + 1), if i = k then
        (if k = j then (1 : F) else 0) + (if k = Fin.last r then -d j else 0) else 0) =
        (if i = j then 1 else 0) + (if i = Fin.last r then -d j else 0) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hne; exact ite_eq_right (Ne.symm hne)
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : (∑ k : Fin (r + 1), if i = Fin.last r then
        d k * (if k = j then 1 else 0) + (if k = Fin.last r then d k * (-d j) else 0) else 0) =
        if i = Fin.last r then d j else 0 := by
      by_cases hi : i = Fin.last r
      · simp only [hi, ↓reduceIte, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single j (fun k _ hne ↦ by simp [hne])
              (fun h ↦ absurd (Finset.mem_univ j) h),
          Finset.sum_eq_single (Fin.last r) (fun k _ hne ↦ by simp [hne])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [hd]
      · simp [hi]
    rw [h1, h2]; by_cases hi : i = Fin.last r <;> simp [hi]
  refine ⟨⟨M c, M (-c), hmul c hc_last, by simpa using hmul (-c) (by simp [hc_last])⟩, ?_, ?_⟩
  · intro i j; dsimp only [M, Matrix.of_apply]
    refine add_mem (by split_ifs <;> simp) ?_
    split_ifs
    · exact hc_int j
    · simp
  · intro i j; dsimp only [M, Matrix.of_apply, Pi.neg_apply]
    refine add_mem (by split_ifs <;> simp) ?_
    split_ifs
    · exact neg_mem (hc_int j)
    · simp

/-- Upper-left block embedding preserves $\mathrm{GL}_r(\mathcal{O}_F)$. -/
private lemma embedUpperLeft_mem_glInt {r : ℕ} {k : GL (Fin r) F}
    (hk : k ∈ glIntCompactSubgroup F r) :
    embedUpperLeft r k ∈ glIntCompactSubgroup F (r + 1) := by
  have hval : ∀ {m : GL (Fin r) F}, (∀ i j, m.val i j ∈ 𝒪[F]) →
      ∀ i j : Fin (r + 1), (embedUpperLeft r m).val i j ∈ 𝒪[F] := fun hm i j ↦ by
    rw [embedUpperLeft_apply, embedBlockDiag_apply]
    split_ifs
    · exact hm _ _
    · exact zero_mem _
    · exact zero_mem _
    · change (1 : Matrix (Fin 1) (Fin 1) F) _ _ ∈ 𝒪[F]
      by_cases h : (⟨i.1 - r, by omega⟩ : Fin 1) = ⟨j.1 - r, by omega⟩ <;>
        simp [Matrix.one_apply, h]
  refine ⟨hval hk.1, fun i j ↦ ?_⟩
  change ((embedUpperLeft r k)⁻¹).val i j ∈ 𝒪[F]
  rw [← map_inv]; exact hval hk.2 i j

end IntMatrices

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- standard Lean axioms Borel Iwasawa decomposition on $\mathrm{GL}_r(F)$: every $g \in
\mathrm{GL}_r(F)$
factors as $g = b \cdot k$ with $b$ upper triangular and $k \in \mathrm{GL}_r(\mathcal{O}_F)$. -/
private lemma exists_upperTriangular_mul_glInt : ∀ (r : ℕ) (g : GL (Fin r) F),
    ∃ (b : GL (Fin r) F) (k : glIntCompactSubgroup F r),
      (∀ i j : Fin r, j < i → b.val i j = 0) ∧ g = b * (k : GL (Fin r) F)
  | 0, g => ⟨g, 1, fun i ↦ i.elim0, (mul_one g).symm⟩
  | r + 1, g => by
    classical
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin (r + 1) ↦ TauCeti.normalizedAbsoluteValue F (g.val (Fin.last r) j))
      Finset.univ_nonempty
    have hj₀_ne : g.val (Fin.last r) j₀ ≠ 0 := by
      intro h0
      have hrow0 : ∀ j : Fin (r + 1), g.val (Fin.last r) j = 0 := fun j ↦ by
        have hle := hj₀_max j (Finset.mem_univ j)
        rw [h0, map_zero, nonpos_iff_eq_zero] at hle
        exact (TauCeti.normalizedAbsoluteValue F).eq_zero.mp hle
      have h1 : (g.val * g.inv) (Fin.last r) (Fin.last r) = 1 := by rw [g.val_inv]; simp
      rw [Matrix.mul_apply] at h1
      simp only [hrow0, zero_mul, Finset.sum_const_zero] at h1
      exact zero_ne_one h1
    let k₁ := swapColGLInt (F := F) j₀ (Fin.last r)
    let g₁ : GL (Fin (r + 1)) F := g * (k₁ : GL (Fin (r + 1)) F)
    have hg₁_row : ∀ j : Fin (r + 1),
        g₁.val (Fin.last r) j = g.val (Fin.last r) (Equiv.swap j₀ (Fin.last r) j) := fun j ↦ by
      change (g.val * (k₁ : GL (Fin (r + 1)) F).val) (Fin.last r) j = _
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (Equiv.swap j₀ (Fin.last r) j)]
      · simp [k₁, swapColGLInt]
      · intro m _ hne; simp [k₁, swapColGLInt, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hg₁_last : g₁.val (Fin.last r) (Fin.last r) = g.val (Fin.last r) j₀ := by
      rw [hg₁_row, Equiv.swap_apply_right]
    let c : Fin (r + 1) → F := fun j ↦
      if j = Fin.last r then 0 else -(g₁.val (Fin.last r) j / g₁.val (Fin.last r) (Fin.last r))
    have hc_last : c (Fin.last r) = 0 := by simp [c]
    have hc_int : ∀ j : Fin (r + 1), c j ∈ 𝒪[F] := fun j ↦ by
      dsimp only [c]; split_ifs
      · exact zero_mem _
      · refine neg_mem ((TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mpr ?_)
        rw [map_div₀, hg₁_row, hg₁_last]
        exact div_le_one_of_le₀ (hj₀_max _ (Finset.mem_univ _)) (by positivity)
    let k₂ := lastRowShearGLInt c hc_last hc_int
    let g₂ : GL (Fin (r + 1)) F := g₁ * (k₂ : GL (Fin (r + 1)) F)
    have hg₂_parab : g₂ ∈ twoBlockParabolic F r 1 := by
      rw [mem_twoBlockParabolic_iff_of_field]
      intro i j hi hj
      have hi_eq : i = Fin.last r := Fin.ext (by simp; omega)
      have hj_ne : j ≠ Fin.last r := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      subst hi_eq
      change (g₁.val * (k₂ : GL (Fin (r + 1)) F).val) (Fin.last r) j = 0
      rw [Matrix.mul_apply]
      have hterm : ∀ m : Fin (r + 1), g₁.val (Fin.last r) m * (k₂ : GL (Fin (r + 1)) F).val m j =
          (if m = j then g₁.val (Fin.last r) j else 0) +
          (if m = Fin.last r then g₁.val (Fin.last r) (Fin.last r) * c j else 0) := fun m ↦ by
        change g₁.val (Fin.last r) m *
          ((if m = j then (1 : F) else 0) + (if m = Fin.last r then c j else 0)) = _
        by_cases h1 : m = j <;> by_cases h2 : m = Fin.last r
        · subst h1; exact absurd h2 hj_ne
        · subst h1; simp [h2]
        · subst h2; simp [h1]
        · simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j (fun m _ hne ↦ by simp [hne])
            (fun h ↦ absurd (Finset.mem_univ j) h),
        Finset.sum_eq_single (Fin.last r) (fun m _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, c, hj_ne]
      have hne : g₁.val (Fin.last r) (Fin.last r) ≠ 0 := hg₁_last ▸ hj₀_ne
      field_simp [hne]; ring
    let g' : GL (Fin r) F := (twoBlockLeviProj F r 1 ⟨g₂, hg₂_parab⟩).1
    obtain ⟨b', k', hb'_tri, hg'_eq⟩ := exists_upperTriangular_mul_glInt r g'
    let k₃ : glIntCompactSubgroup F (r + 1) :=
      ⟨embedUpperLeft r (k' : GL (Fin r) F), embedUpperLeft_mem_glInt k'.2⟩
    have hk₃_parab : (k₃ : GL (Fin (r + 1)) F) ∈ twoBlockParabolic F r 1 := by
      rw [mem_twoBlockParabolic_iff_of_field]; intro i j hi hj
      change (embedBlockDiag r 1 ((k' : GL (Fin r) F), 1)).val i j = 0
      rw [embedBlockDiag_apply]; simp [not_lt.mpr hi, hj]
    let b : GL (Fin (r + 1)) F := g₂ * (k₃ : GL (Fin (r + 1)) F)⁻¹
    have hb_parab : b ∈ twoBlockParabolic F r 1 :=
      (twoBlockParabolic F r 1).mul_mem hg₂_parab ((twoBlockParabolic F r 1).inv_mem hk₃_parab)
    have hb_tri : ∀ i j : Fin (r + 1), j < i → b.val i j = 0 := fun i j hji ↦ by
      by_cases hi : i.1 < r
      · have hj : j.1 < r := lt_trans hji hi
        have hproj : (twoBlockLeviProj F r 1 ⟨b, hb_parab⟩).1 = b' := by
          have hmul : (⟨b, hb_parab⟩ : twoBlockParabolic F r 1) =
              ⟨g₂, hg₂_parab⟩ * (⟨(k₃ : GL (Fin (r + 1)) F), hk₃_parab⟩)⁻¹ := Subtype.ext rfl
          rw [hmul, map_mul, map_inv, Prod.fst_mul, Prod.fst_inv]
          have hk₃_proj : (twoBlockLeviProj F r 1 ⟨(k₃ : GL (Fin (r + 1)) F), hk₃_parab⟩).1 =
              (k' : GL (Fin r) F) := Units.ext <| Matrix.ext fun p q ↦ by
            change (embedBlockDiag r 1 ((k' : GL (Fin r) F), 1)).val (Fin.castAdd 1 p)
              (Fin.castAdd 1 q) = (k' : GL (Fin r) F).val p q
            simp [embedBlockDiag_apply, p.2, q.2]
          rw [hk₃_proj]; change g' * (k' : GL (Fin r) F)⁻¹ = b'; rw [hg'_eq]; group
        have hij : b.val i j = (twoBlockLeviProj F r 1 ⟨b, hb_parab⟩).1.val ⟨i.1, hi⟩ ⟨j.1, hj⟩ :=
          rfl
        rw [hij, hproj]; exact hb'_tri ⟨i.1, hi⟩ ⟨j.1, hj⟩ hji
      · exact ((mem_twoBlockParabolic_iff_of_field).mp hb_parab) i j (not_lt.mp hi) (by omega)
    refine ⟨b, k₃ * k₂⁻¹ * k₁⁻¹, hb_tri, ?_⟩
    change g = (g * (k₁ : GL (Fin (r + 1)) F) * (k₂ : GL (Fin (r + 1)) F) *
        (k₃ : GL (Fin (r + 1)) F)⁻¹) *
      ((k₃ : GL (Fin (r + 1)) F) * (k₂ : GL (Fin (r + 1)) F)⁻¹ * (k₁ : GL (Fin (r + 1)) F)⁻¹)
    group

/-- **standard Lean axioms Iwasawa compactness**: for every $a, b \in \mathbb{N}$ over a
non-Archimedean local
field $F$, $\mathrm{GL}_{a+b}(F) = P_{a,b}(F) \cdot \mathrm{GL}_{a+b}(\mathcal{O}_F)$, where
$\mathrm{GL}_{a+b}(\mathcal{O}_F)$ is compact. -/
theorem exists_isCompact_twoBlockParabolic_mul_eq_univ (a b : ℕ) :
    ∃ K : Set (GL (Fin (a + b)) F), IsCompact K ∧
      (twoBlockParabolic F a b : Set (GL (Fin (a + b)) F)) * K = Set.univ := by
  refine ⟨(glIntCompactSubgroup F (a + b) : Set (GL (Fin (a + b)) F)),
    isCompact_glIntCompactSubgroup F (a + b), Set.eq_univ_of_forall fun g ↦ ?_⟩
  obtain ⟨p, k, hp_tri, rfl⟩ := exists_upperTriangular_mul_glInt (F := F) (a + b) g
  have hp_mem : p ∈ twoBlockParabolic F a b :=
    mem_twoBlockParabolic_iff_of_field.mpr fun i j hi hj ↦ hp_tri i j (by omega)
  exact Set.mem_mul.mpr ⟨p, hp_mem, (k : GL (Fin (a + b)) F), k.2, rfl⟩

/-- The flag variety $P_{a,b}(F) \backslash \mathrm{GL}_{a+b}(F)$ is compact. -/
theorem compactSpace_quotient_twoBlockParabolic (a b : ℕ) :
    CompactSpace (Quotient (QuotientGroup.rightRel (twoBlockParabolic F a b))) := by
  obtain ⟨K, hK_comp, hPK⟩ := exists_isCompact_twoBlockParabolic_mul_eq_univ (F := F) a b
  refine ⟨?_⟩
  have hsurj : Quotient.mk (QuotientGroup.rightRel (twoBlockParabolic F a b)) '' K = Set.univ := by
    refine Set.eq_univ_of_forall fun q ↦ ?_
    induction q using Quotient.inductionOn with | h g =>
    have hg : g ∈ (twoBlockParabolic F a b : Set (GL (Fin (a + b)) F)) * K := by
      rw [hPK]; trivial
    rcases Set.mem_mul.mp hg with ⟨p, hp, k, hk, rfl⟩
    refine ⟨k, hk, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    rw [show p * k * k⁻¹ = p by group]; exact hp
  rw [← hsurj]
  exact hK_comp.image continuous_quotient_mk'

end IwasawaCompactness

/-! ### Section 3: Smoothness, modular transport, Baire homeomorphism, and clopen lifting -/

section SmoothnessAndModularTransport

/-- The Levi projection `twoBlockLeviProj F a b` is continuous. -/
theorem continuous_twoBlockLeviProj {F : Type u} [Field F] [TopologicalSpace F]
    (a b : ℕ) : Continuous (twoBlockLeviProj F a b) := by
  have hval : Continuous
      (fun p : twoBlockParabolic F a b ↦ (p.1.val : Matrix (Fin (a + b)) (Fin (a + b)) F)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hinv : Continuous
      (fun p : twoBlockParabolic F a b ↦ (p.1.inv : Matrix (Fin (a + b)) (Fin (a + b)) F)) :=
    Units.continuous_coe_inv.comp continuous_subtype_val
  have hsub : ∀ {d : ℕ} (idx : Fin d → Fin (a + b)),
      Continuous (fun p : twoBlockParabolic F a b ↦
        (p.1.val.submatrix idx idx, MulOpposite.op (p.1.inv.submatrix idx idx))) := fun idx ↦ by
    refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
    · exact continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (idx j)).comp ((continuous_apply (idx i)).comp hval)
    · exact continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (idx j)).comp ((continuous_apply (idx i)).comp hinv)
  exact Continuous.prodMk
    (Units.isEmbedding_embedProduct.continuous_iff.mpr (hsub (Fin.castAdd b)))
    (Units.isEmbedding_embedProduct.continuous_iff.mpr (hsub (Fin.natAdd a)))

/-- The $\delta^{1/2}$-twisted inflated representation of $P_{a,b}(F)$ is smooth whenever
$\sigma_1$ and $\sigma_2$ are smooth. -/
theorem isSmooth_twoBlockParabolicRep {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {a b : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {σ₂ : Representation ℂ (GL (Fin b) F) V₂}
    (hσ₁ : σ₁.IsSmooth) (hσ₂ : σ₂.IsSmooth) :
    Representation.IsSmooth
      (((extTensor σ₁ σ₂).charTwist (twoBlockModularSqrtUnit F a b)).comp
        (twoBlockLeviProj F a b)) := by
  have htw : ((extTensor σ₁ σ₂).charTwist (twoBlockModularSqrtUnit F a b)).IsSmooth :=
    (Representation.isSmooth_charTwist_iff_of_isOpen_ker (extTensor σ₁ σ₂)
      (isOpen_ker_twoBlockModularSqrtUnit F a b)).mpr
      (Representation.IsSmooth.externalTensor hσ₁ hσ₂)
  rw [Representation.isSmooth_iff] at htw ⊢
  intro v; obtain ⟨U, hU⟩ := htw v
  exact ⟨U.comap (twoBlockLeviProj F a b) (continuous_twoBlockLeviProj a b),
    fun p hp ↦ hU (twoBlockLeviProj F a b p) hp⟩

/-- Untwisting a unit character `charTwist δ` on `IntertwiningMap` into a character. -/
def intertwiningMapCharTwistEquiv {K W : Type*} [Group K] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K W) (δ : K →* ℂˣ) (χ : K →* ℂ) :
    Representation.IntertwiningMap (ρ.charTwist δ) (charRep χ) ≃ₗ[ℂ]
      Representation.IntertwiningMap ρ (charRep (χ * (Units.coeHom ℂ).comp δ⁻¹)) where
  toFun ℓ :=
    { toLinearMap := ℓ.toLinearMap
      isIntertwining' k := LinearMap.ext fun w ↦ by
        have h := Representation.IntertwiningMap.isIntertwining (ρ.charTwist δ) (charRep χ) ℓ k w
        simp only [Representation.charTwist_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
          charRep_apply] at h
        simp only [LinearMap.comp_apply, charRep_apply, MonoidHom.mul_apply, MonoidHom.comp_apply,
          MonoidHom.inv_apply, Units.coeHom_apply, Units.val_inv_eq_inv_val]
        calc ℓ (ρ k w) = ((δ k : ℂ)⁻¹ * (δ k : ℂ)) * ℓ (ρ k w) := by
              rw [inv_mul_cancel₀ (δ k).ne_zero, one_mul]
          _ = (δ k : ℂ)⁻¹ * (χ k * ℓ w) := by rw [mul_assoc, h]
          _ = χ k * (δ k : ℂ)⁻¹ * ℓ w := by ring }
  invFun ℓ :=
    { toLinearMap := ℓ.toLinearMap
      isIntertwining' k := LinearMap.ext fun w ↦ by
        have h := Representation.IntertwiningMap.isIntertwining ρ
          (charRep (χ * (Units.coeHom ℂ).comp δ⁻¹)) ℓ k w
        simp only [charRep_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply,
          Units.coeHom_apply, Units.val_inv_eq_inv_val] at h
        simp only [LinearMap.comp_apply, Representation.charTwist_apply, LinearMap.smul_apply,
          map_smul, smul_eq_mul, charRep_apply]
        change (δ k : ℂ) * ℓ (ρ k w) = χ k * ℓ w
        rw [h]
        calc (δ k : ℂ) * (χ k * (δ k : ℂ)⁻¹ * ℓ w)
            = ((δ k : ℂ) * (δ k : ℂ)⁻¹) * (χ k * ℓ w) := by ring
          _ = χ k * ℓ w := by rw [mul_inv_cancel₀ (δ k).ne_zero, one_mul] }
  map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext w; rfl
  map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext w; rfl
  left_inv _ := by apply Representation.IntertwiningMap.ext; ext w; rfl
  right_inv _ := by apply Representation.IntertwiningMap.ext; ext w; rfl

/-- Topological group isomorphisms preserve the modular character. -/
theorem modularCharacter_map_homeomorph {K₁ K₂ : Type*} [Group K₁] [Group K₂]
    [TopologicalSpace K₁] [TopologicalSpace K₂] [IsTopologicalGroup K₁] [IsTopologicalGroup K₂]
    [LocallyCompactSpace K₁] [LocallyCompactSpace K₂] [T2Space K₂]
    (e : K₁ ≃* K₂) (he_cont : Continuous e) (he_symm_cont : Continuous e.symm) (k : K₁) :
    Measure.modularCharacter (e k) = Measure.modularCharacter k := by
  let h : K₁ ≃ₜ K₂ := ⟨e.toEquiv, he_cont, he_symm_cont⟩
  let _ : MeasurableSpace K₁ := borel K₁; let _ : MeasurableSpace K₂ := borel K₂
  have _ : BorelSpace K₁ := ⟨rfl⟩; have _ : BorelSpace K₂ := ⟨rfl⟩
  let μ₁ : Measure K₁ := Measure.haar
  have _ : μ₁.IsHaarMeasure := inferInstance
  let ν : Measure K₂ := Measure.map h μ₁
  have hν_left : ν.IsMulLeftInvariant := ⟨fun a ↦ by
    rw [Measure.map_map (continuous_const_mul a).measurable h.continuous.measurable]
    have hcomp : (fun y : K₂ ↦ a * y) ∘ h = h ∘ (fun x : K₁ ↦ e.symm a * x) :=
      funext fun x ↦ by simp [h, map_mul]
    rw [hcomp,
      ← Measure.map_map h.continuous.measurable (continuous_const_mul (e.symm a)).measurable,
      MeasureTheory.map_mul_left_eq_self μ₁ (e.symm a)]⟩
  have hν_fin : IsFiniteMeasureOnCompacts ν := ⟨fun C hC ↦ by
    rw [Measure.map_apply h.continuous.measurable hC.measurableSet]
    exact (h.isCompact_preimage.mpr hC).measure_lt_top⟩
  have hν_open : ν.IsOpenPosMeasure := ⟨fun U hU hne ↦ by
    rw [Measure.map_apply h.continuous.measurable hU.measurableSet]
    rcases hne with ⟨y, hy⟩
    exact ((hU.preimage h.continuous).measure_pos μ₁ ⟨h.symm y, by simpa [h] using hy⟩).ne'⟩
  have _ : ν.IsHaarMeasure := {}
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : K₂)
  have hfi_ν : ∫ y, f y ∂ν ≠ 0 :=
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1).ne'
  have hfe_cont : Continuous (fun x : K₁ ↦ f (e x)) := f.continuous.comp he_cont
  have hfe_supp : HasCompactSupport (fun x : K₁ ↦ f (e x)) := hfc.comp_homeomorph h
  have hint_eq : ∫ y, f y ∂ν = ∫ x, f (e x) ∂μ₁ :=
    integral_map h.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
  have hint_shift : ∫ y, f (y * e k) ∂ν = ∫ x, f (e (x * k)) ∂μ₁ := by
    have hmap := integral_map (μ := μ₁) (φ := h) (f := fun y : K₂ ↦ f (y * e k))
      h.continuous.measurable.aemeasurable
      (f.continuous.comp (continuous_mul_const (e k))).aestronglyMeasurable
    rw [hmap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [h, map_mul])
  have hreal : (Measure.modularCharacter (e k) : ℝ) = (Measure.modularCharacter k : ℝ) := by
    rw [TauCeti.modularCharacter_eq_integral_div (μ := ν) f.continuous hfc hfi_ν (e k),
      TauCeti.modularCharacter_eq_integral_div (μ := μ₁) hfe_cont hfe_supp (hint_eq ▸ hfi_ν) k,
      hint_eq, hint_shift]
  exact NNReal.coe_injective hreal

end SmoothnessAndModularTransport

section BaireOrbitAndClopenLifting

/-- Orbit map $(H \cap \eta^{-1} P \eta) \backslash H \to \pi(P \eta H)$ sending
$H_\eta h \mapsto P (\eta h)$. -/
def orbitQuotientFun {G : Type*} [Group G] {P H : Subgroup G} (η : G) :
    Quotient (QuotientGroup.rightRel (orbitInducingSubgroup P H η)) →
      (Quotient.mk (QuotientGroup.rightRel P) '' doubleCoset P H η) :=
  Quotient.lift
    (fun h : H ↦ ⟨Quotient.mk (QuotientGroup.rightRel P) (η * (h : G)),
      ⟨η * (h : G), ⟨1, P.one_mem, (h : G), h.2, by simp⟩, rfl⟩⟩)
    fun a b hab ↦ Subtype.ext <| by
      have hmem : η * ((b : G) * (a : G)⁻¹) * η⁻¹ ∈ P :=
        mem_orbitInducingSubgroup_iff.mp (QuotientGroup.rightRel_apply.mp hab)
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
        rwa [show (η * (b : G)) * (η * (a : G))⁻¹ = η * ((b : G) * (a : G)⁻¹) * η⁻¹ by group])

@[simp, grind =] lemma coe_orbitQuotientFun_mk {G : Type*} [Group G] {P H : Subgroup G} (η : G)
    (h : H) :
    ((orbitQuotientFun (P := P) (H := H) η
      (Quotient.mk (QuotientGroup.rightRel (orbitInducingSubgroup P H η)) h) :
      (Quotient.mk (QuotientGroup.rightRel P) '' doubleCoset P H η)) :
      Quotient (QuotientGroup.rightRel P)) =
      Quotient.mk (QuotientGroup.rightRel P) (η * (h : G)) := rfl

/-- The orbit map $(H \cap \eta^{-1} P \eta) \backslash H \to \pi(P \eta H)$ is bijective. -/
theorem bijective_orbitQuotientFun {G : Type*} [Group G] {P H : Subgroup G} (η : G) :
    Function.Bijective (orbitQuotientFun (P := P) (H := H) η) := by
  let π : G → Quotient (QuotientGroup.rightRel P) := Quotient.mk (QuotientGroup.rightRel P)
  let Hη := orbitInducingSubgroup P H η
  let πH : H → Quotient (QuotientGroup.rightRel Hη) := Quotient.mk (QuotientGroup.rightRel Hη)
  refine ⟨fun q₁ q₂ hEq ↦ ?_, fun z ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn with | h a =>
    induction q₂ using Quotient.inductionOn with | h b =>
    have hπeq : π (η * (a : G)) = π (η * (b : G)) := congrArg Subtype.val hEq
    have hrel : (η * (b : G)) * (η * (a : G))⁻¹ ∈ P :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact hπeq)
    refine Quotient.sound
      (QuotientGroup.rightRel_apply.mpr (mem_orbitInducingSubgroup_iff.mpr ?_))
    rwa [show η * ((b * a⁻¹ : H) : G) * η⁻¹ = (η * (b : G)) * (η * (a : G))⁻¹ by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group]
  · rcases z.2 with ⟨_, ⟨p, hp, h, hhH, rfl⟩, hzEq⟩
    refine ⟨πH ⟨h, hhH⟩, Subtype.ext ?_⟩
    change π (η * h) = z.1; rw [← hzEq]
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
      rw [show p * η * h * (η * h)⁻¹ = p by group]; exact hp)

/-- Continuity of the orbit map $(H \cap \eta^{-1} P \eta) \backslash H \to \pi(P \eta H)$. -/
theorem continuous_orbitQuotientFun {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {P H : Subgroup G} (η : G) :
    Continuous (orbitQuotientFun (P := P) (H := H) η) :=
  Continuous.quotient_lift
    ((continuous_quotient_mk'.comp
      ((continuous_const_mul η).comp continuous_subtype_val)).subtype_mk _) _

/-- Baire openness of the orbit map $(H \cap \eta^{-1} P \eta) \backslash H \to \pi(P \eta H)$
when $P \eta H$ is locally closed inside an open subset $Y \subseteq G$. -/
theorem isOpenMap_orbitQuotientFun {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [TotallyDisconnectedSpace G] {P H : Subgroup G} (hP : IsClosed (P : Set G))
    (hH : IsClosed (H : Set G)) (η : G) {Y : Set G} (hY_open : IsOpen Y)
    (hsub : doubleCoset P H η ⊆ Y) (hcompl_open : IsOpen (Y \ doubleCoset P H η)) :
    IsOpenMap (orbitQuotientFun (P := P) (H := H) η) := by
  let π : G → Quotient (QuotientGroup.rightRel P) := Quotient.mk (QuotientGroup.rightRel P)
  let Z : Set (Quotient (QuotientGroup.rightRel P)) := π '' doubleCoset P H η
  let Hη := orbitInducingSubgroup P H η
  let πH : H → Quotient (QuotientGroup.rightRel Hη) := Quotient.mk (QuotientGroup.rightRel Hη)
  have hπ_open : IsOpenMap π := isOpenMap_rightRel_mk P
  have _ : T2Space (Quotient (QuotientGroup.rightRel P)) := t2Space_rightRel hP
  have _ : LocallyCompactSpace (Quotient (QuotientGroup.rightRel P)) :=
    IsOpenQuotientMap.locallyCompactSpace ⟨Quotient.mk_surjective, continuous_quotient_mk', hπ_open⟩
  have _ : LocallyCompactSpace H := hH.locallyCompactSpace
  have _ : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : TotallyDisconnectedSpace H := inferInstance
  let UY : Set (Quotient (QuotientGroup.rightRel P)) := π '' Y
  have hUY_open : IsOpen UY := hπ_open Y hY_open
  have hZ_sub_UY : Z ⊆ UY := Set.image_mono hsub
  have hZ_closed_in_UY : IsClosed ((Subtype.val : UY → _) ⁻¹' Z) := by
    have hEq : ((Subtype.val : UY → _) ⁻¹' Z)ᶜ =
        (Subtype.val : UY → _) ⁻¹' (π '' (Y \ doubleCoset P H η)) := by
      ext ⟨q, hq⟩; simp only [Set.mem_compl_iff, Set.mem_preimage]
      rcases hq with ⟨y, hyY, rfl⟩
      constructor
      · intro hnotZ
        exact ⟨y, ⟨hyY, fun hyDC ↦ hnotZ ⟨y, hyDC, rfl⟩⟩, rfl⟩
      · rintro ⟨y', ⟨_, hy'not⟩, hπeq⟩ ⟨x, hxDC, hπx⟩
        have hrel : y' * x⁻¹ ∈ P :=
          QuotientGroup.rightRel_apply.mp (Quotient.exact (hπx.trans hπeq.symm))
        rcases hxDC with ⟨p, hp, h, hh, rfl⟩
        exact hy'not ⟨(y' * (p * η * h)⁻¹) * p, P.mul_mem hrel hp, h, hh, by group⟩
    rw [← isOpen_compl_iff, hEq]
    exact (hπ_open _ hcompl_open).preimage continuous_subtype_val
  have _ : LocallyCompactSpace UY := hUY_open.locallyCompactSpace
  have hZ_homeo : Z ≃ₜ ((Subtype.val : UY → _) ⁻¹' Z) :=
    { toFun z := ⟨⟨z.1, hZ_sub_UY z.2⟩, z.2⟩
      invFun u := ⟨u.1.1, u.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := by
        exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  have _ : LocallyCompactSpace ((Subtype.val : UY → _) ⁻¹' Z) := hZ_closed_in_UY.locallyCompactSpace
  have _ : LocallyCompactSpace Z := hZ_homeo.isClosedEmbedding.locallyCompactSpace
  have _ : BaireSpace Z := BaireSpace.of_t2Space_locallyCompactSpace
  have _ : Nonempty Z := ⟨⟨π η, ⟨η, ⟨1, P.one_mem, 1, H.one_mem, by simp⟩, rfl⟩⟩⟩
  let ψ : H → Z := fun h ↦
    ⟨π (η * (h : G)), ⟨η * (h : G), ⟨1, P.one_mem, (h : G), h.2, by simp⟩, rfl⟩⟩
  have hψ_cont : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_quotient_mk'.comp ((continuous_const_mul η).comp continuous_subtype_val)
  let rightActZ : H → Z ≃ₜ Z := fun h ↦
    { toFun z := ⟨ContRepresentation.rightCosetMul P (h : G) z.1, by
        rcases z.2 with ⟨_, ⟨p, hp, x, hx, rfl⟩, hzEq⟩
        refine ⟨p * η * (x * (h : G)), ⟨p, hp, x * (h : G), H.mul_mem hx h.2, rfl⟩, ?_⟩
        calc π (p * η * (x * (h : G))) = π (p * η * x * (h : G)) := congrArg π (by group)
          _ = ContRepresentation.rightCosetMul P (h : G) (π (p * η * x)) := rfl
          _ = ContRepresentation.rightCosetMul P (h : G) z.1 := by rw [hzEq]⟩
      invFun z := ⟨ContRepresentation.rightCosetMul P (h⁻¹ : H).1 z.1, by
        rcases z.2 with ⟨_, ⟨p, hp, x, hx, rfl⟩, hzEq⟩
        refine ⟨p * η * (x * (h⁻¹ : H).1), ⟨p, hp, x * (h⁻¹ : H).1, H.mul_mem hx h⁻¹.2, rfl⟩, ?_⟩
        calc π (p * η * (x * (h⁻¹ : H).1)) = π (p * η * x * (h⁻¹ : H).1) := congrArg π (by group)
          _ = ContRepresentation.rightCosetMul P (h⁻¹ : H).1 (π (p * η * x)) := rfl
          _ = ContRepresentation.rightCosetMul P (h⁻¹ : H).1 z.1 := by rw [hzEq]⟩
      left_inv z := Subtype.ext <| by
        rcases z with ⟨q, hq⟩
        induction q using Quotient.inductionOn with | h g =>
        change π (g * (h : G) * (h : G)⁻¹) = π g; simp
      right_inv z := Subtype.ext <| by
        rcases z with ⟨q, hq⟩
        induction q using Quotient.inductionOn with | h g =>
        change π (g * (h : G)⁻¹ * (h : G)) = π g; simp
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (ContRepresentation.rightCosetHomeomorph P (h : G)).continuous.comp
          continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (ContRepresentation.rightCosetHomeomorph P (h⁻¹ : H).1).continuous.comp
          continuous_subtype_val }
  have hright_ψ : ∀ (x h : H), rightActZ h (ψ x) = ψ (x * h) := fun x h ↦ Subtype.ext <| by
    change π (η * (x : G) * (h : G)) = π (η * ((x : G) * (h : G))); rw [mul_assoc]
  have hψ_int : ∀ (V : OpenSubgroup H), IsCompact (V : Set H) →
      ψ 1 ∈ interior (ψ '' (V : Set H)) := by
    intro V hV_comp
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
    have _ : Countable D := hD_count.to_subtype
    let C : D → Set Z := fun d ↦ ψ '' ((fun v : H ↦ v * d.1) '' (V : Set H))
    have hC_closed : ∀ d : D, IsClosed (C d) := fun d ↦
      ((hV_comp.image (continuous_mul_const d.1)).image hψ_cont).isClosed
    have hC_cov : ⋃ d : D, C d = Set.univ := by
      refine Set.eq_univ_of_forall fun z ↦ ?_
      rcases z.2 with ⟨_, ⟨p, hp, x, hxH, rfl⟩, hzEq⟩
      have hopen : IsOpen ((fun v : H ↦ v⁻¹ * ⟨x, hxH⟩) '' (V : Set H)) :=
        ((Homeomorph.inv H).trans (Homeomorph.mulRight ⟨x, hxH⟩)).isOpenMap _ V.isOpen
      obtain ⟨d, ⟨v, hvV, hdv⟩, hdD⟩ := hD_dense.inter_open_nonempty _ hopen
        ⟨⟨x, hxH⟩, 1, V.one_mem, by simp⟩
      have hvd : v * d = ⟨x, hxH⟩ := by
        have hdv' : v⁻¹ * ⟨x, hxH⟩ = d := hdv
        rw [← hdv']; group
      refine Set.mem_iUnion.mpr ⟨⟨d, hdD⟩, ⟨x, hxH⟩, ⟨v, hvV, hvd⟩, Subtype.ext ?_⟩
      change π (η * x) = z.1
      rw [← hzEq]
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
        rw [show p * η * x * (η * x)⁻¹ = p by group]; exact hp)
    obtain ⟨d₀, z₀, hz₀⟩ := nonempty_interior_of_iUnion_of_closed hC_closed hC_cov
    rcases interior_subset hz₀ with ⟨_, ⟨v₀, hv₀V, rfl⟩, rfl⟩
    let shift := rightActZ (d₀.1⁻¹ * v₀⁻¹)
    have hmem : shift (ψ (v₀ * d₀.1)) ∈ interior (shift '' C d₀) := by
      rw [← shift.image_interior]; exact ⟨ψ (v₀ * d₀.1), hz₀, rfl⟩
    have hval : shift (ψ (v₀ * d₀.1)) = ψ 1 := by
      rw [hright_ψ]; congr 1; group
    have hsubV : shift '' C d₀ ⊆ ψ '' (V : Set H) := by
      rintro _ ⟨_, ⟨_, ⟨v, hvV, rfl⟩, rfl⟩, rfl⟩
      refine ⟨v * v₀⁻¹, V.mul_mem hvV (V.inv_mem hv₀V), ?_⟩
      rw [hright_ψ]; congr 1; group
    rw [hval] at hmem
    exact interior_mono hsubV hmem
  intro O hO
  rw [isOpen_iff_mem_nhds]; intro z hz
  rcases hz with ⟨q, hqO, rfl⟩
  induction q using Quotient.inductionOn with | h h =>
  have hO_pre : IsOpen ((fun x : H ↦ x * h) ⁻¹' (πH ⁻¹' O)) :=
    (hO.preimage continuous_quotient_mk').preimage (continuous_mul_const h)
  obtain ⟨V, hV_cs, hV_sub⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (hO_pre.mem_nhds (by change πH (1 * h) ∈ O; rwa [one_mul]))
  have h1_int := hψ_int V (isCompact_iff_compactSpace.mpr hV_cs)
  have hsubO : (rightActZ h) '' (ψ '' (V : Set H)) ⊆
      orbitQuotientFun (P := P) (H := H) η '' O := by
    rintro _ ⟨_, ⟨v, hvV, rfl⟩, rfl⟩
    rw [hright_ψ]; exact ⟨πH (v * h), hV_sub hvV, rfl⟩
  refine Filter.mem_of_superset (isOpen_interior.mem_nhds ?_) (interior_subset.trans hsubO)
  rw [← (rightActZ h).image_interior]
  exact ⟨ψ 1, h1_int, by rw [hright_ψ, one_mul]; rfl⟩

/-- **Baire orbit homeomorphism**: for closed subgroups $P, H$ of a second-countable locally
profinite group $G$ and a locally closed double coset $P \eta H \subseteq Y$ (where $Y$ is open
and $Y \setminus P \eta H$ is open), the orbit map induces a homeomorphism
$(H \cap \eta^{-1} P \eta) \backslash H \simeq_{\mathrm{top}} \pi(P \eta H)$ inside
$P \backslash G$. -/
noncomputable def orbitQuotientHomeomorph {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [TotallyDisconnectedSpace G] {P H : Subgroup G} (hP : IsClosed (P : Set G))
    (hH : IsClosed (H : Set G)) (η : G) {Y : Set G} (hY_open : IsOpen Y)
    (hsub : doubleCoset P H η ⊆ Y) (hcompl_open : IsOpen (Y \ doubleCoset P H η)) :
    Quotient (QuotientGroup.rightRel (orbitInducingSubgroup P H η)) ≃ₜ
      (Quotient.mk (QuotientGroup.rightRel P) '' doubleCoset P H η) :=
  let eΦ := Equiv.ofBijective (orbitQuotientFun (P := P) (H := H) η) (bijective_orbitQuotientFun η)
  { toEquiv := eΦ
    continuous_toFun := continuous_orbitQuotientFun η
    continuous_invFun := by
      rw [continuous_def]
      intro O hO
      change IsOpen (eΦ.symm ⁻¹' O)
      have hpre : eΦ.symm ⁻¹' O = orbitQuotientFun (P := P) (H := H) η '' O := by
        ext z; constructor
        · intro hz; exact ⟨eΦ.symm z, hz, eΦ.apply_symm_apply z⟩
        · rintro ⟨q, hq, rfl⟩
          change eΦ.symm (eΦ q) ∈ O; rwa [eΦ.symm_apply_apply]
      rw [hpre]; exact isOpenMap_orbitQuotientFun hP hH η hY_open hsub hcompl_open O hO }

/-- Evaluating `orbitQuotientHomeomorph` on a coset `Quotient.mk _ h` yields `π (η * h)`. -/
@[simp, grind =] lemma coe_orbitQuotientHomeomorph_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [TotallyDisconnectedSpace G] {P H : Subgroup G}
    (hP : IsClosed (P : Set G)) (hH : IsClosed (H : Set G)) (η : G) {Y : Set G}
    (hY_open : IsOpen Y) (hsub : doubleCoset P H η ⊆ Y)
    (hcompl_open : IsOpen (Y \ doubleCoset P H η)) (h : H) :
    ((orbitQuotientHomeomorph hP hH η hY_open hsub hcompl_open
      (Quotient.mk (QuotientGroup.rightRel (orbitInducingSubgroup P H η)) h) :
      (Quotient.mk (QuotientGroup.rightRel P) '' doubleCoset P H η)) :
      Quotient (QuotientGroup.rightRel P)) =
      Quotient.mk (QuotientGroup.rightRel P) (η * (h : G)) := rfl

/-- Pulling back a compact subset of $K \backslash H$ along $H \to K \backslash H$ into $K \cdot C$
for a compact subset $C \subseteq H$. -/
theorem exists_compact_mul_of_isCompact_quotient {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (K : Subgroup H) {S : Set (Quotient (QuotientGroup.rightRel K))} (hS : IsCompact S) :
    ∃ C : Set H, IsCompact C ∧
      (Quotient.mk (QuotientGroup.rightRel K)) ⁻¹' S ⊆ (K : Set H) * C := by
  obtain ⟨V, hV_cs, _⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (G := H) Filter.univ_mem
  have hV_comp : IsCompact (V : Set H) := isCompact_iff_compactSpace.mpr hV_cs
  let πK : H → Quotient (QuotientGroup.rightRel K) := Quotient.mk (QuotientGroup.rightRel K)
  have hπK_open : IsOpenMap πK := isOpenMap_rightRel_mk K
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover
    (fun h : H ↦ πK '' ((fun v : H ↦ h * v) '' (V : Set H)))
    (fun h ↦ hπK_open _ ((Homeomorph.mulLeft h).isOpenMap _ V.isOpen))
    fun q _ ↦ Quotient.inductionOn q fun h ↦
      Set.mem_iUnion.mpr ⟨h, h, ⟨1, V.one_mem, mul_one h⟩, rfl⟩
  refine ⟨⋃ h ∈ t, (fun v : H ↦ h * v) '' (V : Set H),
    t.isCompact_biUnion fun h _ ↦ hV_comp.image (continuous_const_mul h), fun x hx ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hx) with ⟨h, hht, y, hy, hπeq⟩
  have hrel : x * y⁻¹ ∈ K := QuotientGroup.rightRel_apply.mp (Quotient.exact hπeq)
  exact Set.mem_mul.mpr ⟨x * y⁻¹, hrel, y, Set.mem_iUnion₂.mpr ⟨h, hht, hy⟩,
    inv_mul_cancel_right x y⟩

/-- **Under standard Lean axioms, clopen partition lifting**: for a locally closed double coset $P
\eta H \subseteq Y$
and a smooth inducing representation $\rho_P = (\delta \sigma) \circ q$, every
$\varphi \in \mathrm{c\text{-}Ind}_{H_\eta}^H(\tau_\eta)$ lifts to a smooth parabolically induced
section $f \in \mathrm{Ind}_P^G(\delta \sigma)$ supported inside $Y$ with
$f(\eta h) = \varphi(h)$. -/
theorem exists_parabolicInd_lift_of_orbit_locallyClosed {G M W : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [TotallyDisconnectedSpace G] [Group M] [AddCommGroup W]
    [Module ℂ W] {P H : Subgroup G}
    (hP : IsClosed (P : Set G)) (hH : IsClosed (H : Set G)) (η : G) {Y : Set G}
    (hY_open : IsOpen Y) (hY_left : ∀ p ∈ P, ∀ g ∈ Y, p * g ∈ Y)
    (hsub : doubleCoset P H η ⊆ Y) (hcompl_open : IsOpen (Y \ doubleCoset P H η))
    {q : P →* M} {δ : M →* ℂˣ} {σ : Representation ℂ M W}
    (hρ : Representation.IsSmooth ((σ.charTwist δ).comp q))
    (φ : Representation.compactSmoothIndSubmodule (orbitInducingSubgroup P H η)
      (orbitInducingRep P H q δ σ η)) :
    ∃ f : Representation.smoothParabolicIndSubmodule P q δ σ,
      Function.support (f : G → W) ⊆ Y ∧
      ∀ h : H, (f : G → W) (η * (h : G)) = (φ : H → W) h := by
  classical
  let ρP : Representation ℂ P W := (σ.charTwist δ).comp q
  let π : G → Quotient (QuotientGroup.rightRel P) := Quotient.mk (QuotientGroup.rightRel P)
  let Hη := orbitInducingSubgroup P H η
  let πH : H → Quotient (QuotientGroup.rightRel Hη) := Quotient.mk (QuotientGroup.rightRel Hη)
  have hπ_open : IsOpenMap π := isOpenMap_rightRel_mk P
  have _ : T2Space (Quotient (QuotientGroup.rightRel P)) := t2Space_rightRel hP
  let hΦ := orbitQuotientHomeomorph hP hH η hY_open hsub hcompl_open
  obtain ⟨⟨hφL, Uφ, hφR⟩, C, hC_comp, hφ_supp⟩ :=
    Representation.mem_compactSmoothIndSubmodule_iff.mp φ.2
  have hlocal : ∀ c : H, ∃ (K : OpenSubgroup G) (hK_comp : IsCompact (K : Set G))
      (hw : ∀ p : P, (p : G) ∈ (fun u : G ↦ (η * (c : G)) * u * (η * (c : G))⁻¹) '' (K : Set G) →
        ρP p ((φ : H → W) c) = (φ : H → W) c),
      (∀ u ∈ K, η * (c : G) * u ∈ Y) ∧
      (∀ x : H, π (η * (x : G)) ∈ π '' ((fun u : G ↦ η * (c : G) * u) '' (K : Set G)) →
        (elemSection P ρP (η * (c : G)) K hK_comp ((φ : H → W) c) hw : G → W) (η * (x : G)) =
          (φ : H → W) x) := by
    intro c
    obtain ⟨U₁, hU₁_comp, hU₁_fix⟩ :=
      exists_compactOpenSubgroup_fixing_vector (K := P) hρ ((φ : H → W) c)
    let K₁ : OpenSubgroup G := ContRepresentation.conjOpenSubgroup (η * (c : G))⁻¹ U₁
    have hK₁_fix : ∀ p : P,
        (p : G) ∈ (fun u : G ↦ (η * (c : G)) * u * (η * (c : G))⁻¹) '' (K₁ : Set G) →
        ρP p ((φ : H → W) c) = (φ : H → W) c := by
      rintro p ⟨u, huK₁, hpu⟩
      have huU₁ : (η * (c : G)) * u * (η * (c : G))⁻¹ ∈ U₁ := by
        simpa [K₁, ContRepresentation.mem_conjOpenSubgroup_iff, inv_inv] using huK₁
      exact hU₁_fix p ⟨(p : G), hpu ▸ huU₁, by simp⟩
    obtain ⟨Oφ, hOφ_open, hOφ_eq⟩ := isOpen_induced_iff.mp Uφ.isOpen
    have h1Oφ : (1 : G) ∈ Oφ := by
      have : (1 : H) ∈ (Subtype.val : H → G) ⁻¹' Oφ := by rw [hOφ_eq]; exact Uφ.one_mem
      exact this
    have hY_nhds : (fun u : G ↦ η * (c : G) * u) ⁻¹' Y ∈ 𝓝 (1 : G) :=
      (continuous_const_mul (η * (c : G))).continuousAt.preimage_mem_nhds
        (hY_open.mem_nhds (by simpa [mul_one] using hsub ⟨1, P.one_mem, c.1, c.2, by simp⟩))
    obtain ⟨K₂, hK₂_cs, hK₂_sub⟩ :=
      TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
        (Filter.inter_mem (K₁.isOpen.mem_nhds K₁.one_mem)
          (Filter.inter_mem (hOφ_open.mem_nhds h1Oφ) hY_nhds))
    let Vc : OpenSubgroup H := K₂.comap H.subtype continuous_subtype_val
    have hVc_sub_Uφ : (Vc : Set H) ⊆ (Uφ : Set H) := fun v hv ↦ by
      have : v ∈ (Subtype.val : H → G) ⁻¹' Oφ := (hK₂_sub hv).2.1
      rwa [hOφ_eq] at this
    let Oc : Set (Quotient (QuotientGroup.rightRel Hη)) :=
      πH '' ((fun v : H ↦ c * v) '' (Vc : Set H))
    have hOc_open : IsOpen Oc :=
      (isOpenMap_rightRel_mk Hη) _ ((Homeomorph.mulLeft c).isOpenMap _ Vc.isOpen)
    have hΦOc_open : IsOpen (hΦ '' Oc) := hΦ.isOpenMap _ hOc_open
    obtain ⟨Wc, hWc_open, hWc_eq⟩ := isOpen_induced_iff.mp hΦOc_open
    have hΦ_mk : ∀ y : H, (hΦ (πH y)).1 = π (η * (y : G)) := fun _ ↦ rfl
    have hηc_Wc : π (η * (c : G)) ∈ Wc := by
      have hmem : (hΦ (πH c)).1 ∈ Wc := by
        change hΦ (πH c) ∈ (Subtype.val : _ → _) ⁻¹' Wc
        rw [hWc_eq]; exact ⟨πH c, ⟨c, ⟨1, Vc.one_mem, mul_one c⟩, rfl⟩, rfl⟩
      rwa [hΦ_mk c] at hmem
    have hWc_nhds : (fun u : G ↦ π (η * (c : G) * u)) ⁻¹' Wc ∈ 𝓝 (1 : G) :=
      (continuous_quotient_mk'.comp
        (continuous_const_mul (η * (c : G)))).continuousAt.preimage_mem_nhds
        (hWc_open.mem_nhds (by change π (η * (c : G) * 1) ∈ Wc; rwa [mul_one]))
    obtain ⟨K', hK'_cs, hK'_sub⟩ :=
      TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
        (Filter.inter_mem (K₂.isOpen.mem_nhds K₂.one_mem) hWc_nhds)
    have hK'_comp : IsCompact (K' : Set G) := isCompact_iff_compactSpace.mpr hK'_cs
    have hK'_le_K₁ : (K' : Set G) ⊆ (K₁ : Set G) := fun u hu ↦ (hK₂_sub (hK'_sub hu).1).1
    have hw : ∀ p : P,
        (p : G) ∈ (fun u : G ↦ (η * (c : G)) * u * (η * (c : G))⁻¹) '' (K' : Set G) →
        ρP p ((φ : H → W) c) = (φ : H → W) c :=
      fun p ⟨u, hu, hpu⟩ ↦ hK₁_fix p ⟨u, hK'_le_K₁ hu, hpu⟩
    refine ⟨K', hK'_comp, hw, fun u hu ↦ (hK₂_sub (hK'_sub hu).1).2.2, fun x hx ↦ ?_⟩
    rcases hx with ⟨_, ⟨u₁, hu₁K', rfl⟩, hπeq⟩
    have hrel₁ : (η * (x : G)) * (η * (c : G) * u₁)⁻¹ ∈ P :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact hπeq)
    let p₁ : P := ⟨(η * (x : G)) * (η * (c : G) * u₁)⁻¹, hrel₁⟩
    have hηx_eq₁ : η * (x : G) = (p₁ : G) * (η * (c : G)) * (⟨u₁, hu₁K'⟩ : K').1 := by
      change η * (x : G) = ((η * (x : G)) * (η * (c : G) * u₁)⁻¹) * (η * (c : G)) * u₁; group
    have hx_in_Wc : π (η * (x : G)) ∈ Wc := by
      rw [← hπeq]; exact (hK'_sub hu₁K').2
    have hx_in_ΦOc : hΦ (πH x) ∈ hΦ '' Oc := by
      rw [← hWc_eq]
      change (hΦ (πH x)).1 ∈ Wc
      rwa [hΦ_mk x]
    rcases hx_in_ΦOc with ⟨q₀, ⟨_, ⟨v, hvVc, rfl⟩, rfl⟩, hΦeq⟩
    have hq_eq : πH (c * v) = πH x := hΦ.injective hΦeq
    have hk₀_mem : x * (c * v)⁻¹ ∈ Hη := QuotientGroup.rightRel_apply.mp (Quotient.exact hq_eq)
    let k₀ : Hη := ⟨x * (c * v)⁻¹, hk₀_mem⟩
    let p₀ : P := conjSubgroupToParabolic P H η k₀
    have hp₀_eq : (p₀ : G) * (η * (c : G)) * (v : G) = η * (x : G) := by
      change (η * ((x : G) * ((c : G) * (v : G))⁻¹) * η⁻¹) * (η * (c : G)) * (v : G) = η * (x : G)
      group
    have hdiff_K₁ : ((p₀⁻¹ * p₁ : P) : G) ∈
        (fun u : G ↦ (η * (c : G)) * u * (η * (c : G))⁻¹) '' (K₁ : Set G) := by
      have hvK₁ : (v : G) ∈ K₁ := (hK₂_sub hvVc).1
      refine ⟨(v : G) * u₁⁻¹, K₁.mul_mem hvK₁ (K₁.inv_mem (hK'_le_K₁ hu₁K')), ?_⟩
      change (η * (c : G)) * ((v : G) * u₁⁻¹) * (η * (c : G))⁻¹ = (p₀ : G)⁻¹ * (p₁ : G)
      calc (η * (c : G)) * ((v : G) * u₁⁻¹) * (η * (c : G))⁻¹
          = (p₀ : G)⁻¹ * ((p₀ : G) * (η * (c : G)) * (v : G)) * u₁⁻¹ * (η * (c : G))⁻¹ := by group
        _ = (p₀ : G)⁻¹ * (η * (x : G)) * u₁⁻¹ * (η * (c : G))⁻¹ := by rw [hp₀_eq]
        _ = (p₀ : G)⁻¹ * ((p₁ : G) * (η * (c : G)) * u₁) * u₁⁻¹ * (η * (c : G))⁻¹ := by
              rw [hηx_eq₁]
        _ = (p₀ : G)⁻¹ * (p₁ : G) := by group
    have hp₁_eq_p₀ : ρP p₁ ((φ : H → W) c) = ρP p₀ ((φ : H → W) c) := by
      calc ρP p₁ ((φ : H → W) c) = ρP p₀ (ρP (p₀⁻¹ * p₁) ((φ : H → W) c)) := by
            rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
        _ = ρP p₀ ((φ : H → W) c) := by rw [hK₁_fix (p₀⁻¹ * p₁) hdiff_K₁]
    rw [hηx_eq₁, elemSection_apply_mul, hp₁_eq_p₀]
    have hx_decomp : x = (k₀ : H) * (c * v) := by
      change x = (x * (c * v)⁻¹) * (c * v); group
    conv_rhs => rw [hx_decomp]
    rw [hφL k₀ (c * v), hφR v (hVc_sub_Uφ hvVc) c]; rfl
  choose Kc hKc_comp hwc hKc_Y hKc_eq using hlocal
  let KC : Set (Quotient (QuotientGroup.rightRel P)) :=
    (fun h : H ↦ π (η * (h : G))) '' C
  have hKC_comp : IsCompact KC :=
    hC_comp.image
      (continuous_quotient_mk'.comp ((continuous_const_mul η).comp continuous_subtype_val))
  obtain ⟨t, ht⟩ := hKC_comp.elim_finite_subcover
    (fun c : H ↦ π '' ((fun u : G ↦ η * (c : G) * u) '' (Kc c : Set G)))
    (fun c ↦ hπ_open _ ((Homeomorph.mulLeft (η * (c : G))).isOpenMap _ (Kc c).isOpen))
    fun q hq ↦ by
      rcases hq with ⟨c, _, rfl⟩
      exact Set.mem_iUnion.mpr ⟨c, η * (c : G), ⟨1, (Kc c).one_mem, mul_one _⟩, rfl⟩
  let m : ℕ := Fintype.card t
  let e : Fin m ≃ t := (Fintype.equivFin t).symm
  let c : Fin m → H := fun j ↦ (e j).1
  let A : Fin m → Set (Quotient (QuotientGroup.rightRel P)) :=
    fun j ↦ π '' ((fun u : G ↦ η * (c j : G) * u) '' (Kc (c j) : Set G))
  let B : Fin m → Set (Quotient (QuotientGroup.rightRel P)) :=
    fun j ↦ A j \ ⋃ k < j, A k
  obtain ⟨U₀, _, _⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (G := G) Filter.univ_mem
  let Kall : OpenSubgroup G := U₀ ⊓ OpenSubgroup.iInfOfFinite fun j : Fin m ↦ Kc (c j)
  have hKall_le : ∀ j : Fin m, (Kall : Set G) ⊆ (Kc (c j) : Set G) := fun j _ hu ↦
    OpenSubgroup.iInfOfFinite_le (fun j : Fin m ↦ Kc (c j)) j hu.2
  have hA_right : ∀ (j : Fin m) (u : G), u ∈ Kall → ∀ g : G, π (g * u) ∈ A j ↔ π g ∈ A j := by
    intro j u hu g
    have hu' : u ∈ Kc (c j) := hKall_le j hu
    constructor <;> rintro ⟨_, ⟨v, hv, rfl⟩, hπeq⟩
    · have hrel : (g * u) * (η * (c j : G) * v)⁻¹ ∈ P :=
        QuotientGroup.rightRel_apply.mp (Quotient.exact hπeq)
      refine ⟨η * (c j : G) * (v * u⁻¹),
        ⟨v * u⁻¹, (Kc (c j)).mul_mem hv ((Kc (c j)).inv_mem hu'), rfl⟩,
        Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      rwa [show g * (η * (c j : G) * (v * u⁻¹))⁻¹ = (g * u) * (η * (c j : G) * v)⁻¹ by group]
    · have hrel : g * (η * (c j : G) * v)⁻¹ ∈ P :=
        QuotientGroup.rightRel_apply.mp (Quotient.exact hπeq)
      refine ⟨η * (c j : G) * (v * u), ⟨v * u, (Kc (c j)).mul_mem hv hu', rfl⟩,
        Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      rwa [show g * u * (η * (c j : G) * (v * u))⁻¹ = g * (η * (c j : G) * v)⁻¹ by group]
  have hB_right : ∀ (j : Fin m) (u : G), u ∈ Kall → ∀ g : G, π (g * u) ∈ B j ↔ π g ∈ B j :=
    fun j u hu g ↦ by simp only [B, Set.mem_sdiff, Set.mem_iUnion, hA_right _ u hu g]
  have hπ_left : ∀ (p : P) (g : G), π ((p : G) * g) = π g := fun p g ↦
    Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
      rw [show g * ((p : G) * g)⁻¹ = (p : G)⁻¹ by group]; exact P.inv_mem p.2)
  let sec : Fin m → G → W := fun j g ↦
    if π g ∈ B j then
      (elemSection P ρP (η * (c j : G)) (Kc (c j)) (hKc_comp (c j)) ((φ : H → W) (c j))
        (hwc (c j)) : G → W) g
    else 0
  let f : G → W := fun g ↦ ∑ j : Fin m, sec j g
  have hf_mem : f ∈ Representation.smoothParabolicIndSubmodule P q δ σ := by
    refine ⟨fun p g ↦ ?_, Kall, fun u hu g ↦ ?_⟩
    · simp only [f, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sec, hπ_left p g]
      split_ifs
      · have hL := Representation.compactSmoothIndSubmodule_apply_mul_left
          (elemSection P ρP (η * (c j : G)) (Kc (c j)) (hKc_comp (c j)) ((φ : H → W) (c j))
            (hwc (c j))) p g
        simpa only [ρP, MonoidHom.comp_apply, Representation.charTwist_apply, LinearMap.smul_apply,
          Units.smul_def] using hL
      · simp
    · simp only [f]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sec, hB_right j u hu g]
      split_ifs
      · have hRu : ∀ v ∈ Kc (c j), ∀ x : G,
            (elemSection P ρP (η * (c j : G)) (Kc (c j)) (hKc_comp (c j)) ((φ : H → W) (c j))
              (hwc (c j)) : G → W) (x * v) =
            (elemSection P ρP (η * (c j : G)) (Kc (c j)) (hKc_comp (c j)) ((φ : H → W) (c j))
              (hwc (c j)) : G → W) x := fun v hv x ↦ by
          by_cases hex : ∃ (p : P) (w : Kc (c j)), (p : G) * (η * (c j : G)) * (w : G) = x
          · obtain ⟨p, w, rfl⟩ := hex
            rw [show (p : G) * (η * (c j : G)) * (w : G) * v =
              (p : G) * (η * (c j : G)) * ((w * ⟨v, hv⟩ : Kc (c j)) : G) by simp [mul_assoc],
              elemSection_apply_mul, elemSection_apply_mul]
          · have hex' : ¬ ∃ (p : P) (w : Kc (c j)),
                (p : G) * (η * (c j : G)) * (w : G) = x * v := by
              rintro ⟨p, w, hEq⟩
              exact hex ⟨p, w * ⟨v⁻¹, (Kc (c j)).inv_mem hv⟩, by
                change (p : G) * (η * (c j : G)) * ((w : G) * v⁻¹) = x
                rw [← mul_assoc, hEq, mul_inv_cancel_right]⟩
            rw [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex',
              elemSection_apply_of_notMem _ _ _ _ _ _ _ hex]
        exact hRu u (hKall_le j hu) g
      · rfl
  refine ⟨⟨f, hf_mem⟩, fun g hg ↦ ?_, fun x ↦ ?_⟩
  · by_contra hgY
    refine hg (show ∑ j : Fin m, sec j g = 0 from Finset.sum_eq_zero fun j _ ↦ ?_)
    have hnotB : π g ∉ B j := fun hB ↦ by
      rcases hB.1 with ⟨_, ⟨u, hu, rfl⟩, hπeq⟩
      have hrel : g * (η * (c j : G) * u)⁻¹ ∈ P :=
        QuotientGroup.rightRel_apply.mp (Quotient.exact hπeq)
      have hmemY := hY_left _ hrel _ (hKc_Y (c j) u hu)
      rw [inv_mul_cancel_right] at hmemY; exact hgY hmemY
    simp [sec, hnotB]
  · change ∑ j : Fin m, sec j (η * (x : G)) = (φ : H → W) x
    by_cases hcov : ∃ j : Fin m, π (η * (x : G)) ∈ A j
    · let Sx : Finset (Fin m) := Finset.univ.filter fun j ↦ π (η * (x : G)) ∈ A j
      have hSx_ne : Sx.Nonempty := by
        obtain ⟨j, hj⟩ := hcov
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ : Fin m := Sx.min' hSx_ne
      have hj₀A : π (η * (x : G)) ∈ A j₀ := (Finset.mem_filter.mp (Finset.min'_mem Sx hSx_ne)).2
      have hj₀_min : ∀ k : Fin m, k < j₀ → π (η * (x : G)) ∉ A k := fun k hk hAk ↦
        not_le.mpr hk (Finset.min'_le Sx k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hAk⟩))
      have hj₀B : π (η * (x : G)) ∈ B j₀ := ⟨hj₀A, by
        simp only [Set.mem_iUnion, not_exists]
        exact hj₀_min⟩
      rw [Finset.sum_eq_single j₀]
      · simp only [sec, hj₀B, ↓reduceIte]
        exact hKc_eq (c j₀) x hj₀A
      · intro j _ hne
        have hnotB : π (η * (x : G)) ∉ B j := fun hBj ↦ by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hj₀_min j hlt hBj.1
          · exact hBj.2 (Set.mem_iUnion₂.mpr ⟨j₀, hgt, hj₀A⟩)
        simp [sec, hnotB]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · push Not at hcov
      have h0_lhs : ∑ j : Fin m, sec j (η * (x : G)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp [sec, show π (η * (x : G)) ∉ B j from fun h ↦ hcov j h.1]
      have h0_rhs : (φ : H → W) x = 0 := Function.notMem_support.mp fun hxsupp ↦ by
        rcases Set.mem_mul.mp (hφ_supp hxsupp) with ⟨k, hkHη, y, hyC, rfl⟩
        have hπ_in_KC : π (η * ((k * y : H) : G)) ∈ KC := by
          refine ⟨y, hyC, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
          have hkP : η * (k : G) * η⁻¹ ∈ P := mem_orbitInducingSubgroup_iff.mp hkHη
          rwa [show (η * ((k * y : H) : G)) * (η * (y : G))⁻¹ = η * (k : G) * η⁻¹ by
            simp only [Subgroup.coe_mul]; group]
        rcases Set.mem_iUnion₂.mp (ht hπ_in_KC) with ⟨y₀, hy₀t, hmem⟩
        exact hcov (e.symm ⟨y₀, hy₀t⟩) (by simpa [A, c, e.apply_symm_apply] using hmem)
      rw [h0_lhs, h0_rhs]

end BaireOrbitAndClopenLifting

end PadicGL
