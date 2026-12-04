module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.Basic
public import TauCeti.GroupTheory.DoubleCoset.Orbits
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A

import all TauCeti.GroupTheory.DoubleCoset.Orbits

/-!
# Bruhat Flag-Pair Orbits, Ramanan--Ramanathan Semistability, and Central-Preserving Morphisms

This module develops the double-coset parametrization of diagonal $G$-orbits on products of coset
spaces $(G / P) \times (G / Q)$ together with flag-pair stabilizers and Bruhat transversals,
Ramanan--Ramanathan parabolic semistability and associated weight-multiplicity slopes on root
pairings equipped with a base, and central coweights, central-orthogonal weights, and
central-preserving morphisms between root pairings.

## Main declarations

* `DoubleCoset.flagPairToDoubleCoset`, `DoubleCoset.flagOrbitEquivDoubleCoset`,
  `DoubleCoset.flagOrbitEquivDoubleCoset_symm_eq`,
  `DoubleCoset.exists_smul_baseFlagPair_eq_iff_mem_doubleCoset`,
  `DoubleCoset.stabilizer_quotientGroup_mk_eq_map`, `DoubleCoset.stabilizer_flagPair`,
  `DoubleCoset.stabilizer_baseFlagPair`, `DoubleCoset.IsTransversal`,
  `DoubleCoset.IsTransversal.orbitEquiv`, `DoubleCoset.IsTransversal.stabilizer_eq`:
  Bruhat double-coset bijection for diagonal flag-pair orbits, point stabilizers, and transversals.
* `RootPairing.IsParabolicDominant`, `RootPairing.IsParabolicAntiDominant`,
  `RootPairing.IsRamanathanSemistable`, `RootPairing.IsRamanathanStable`,
  `RootPairing.IsRamanathanQuotientSemistable`,
  `RootPairing.isRamanathanSemistable_iff_quotient`, `RootPairing.weightRank`,
  `RootPairing.weightDegree`, `RootPairing.weightSlope`:
  parabolic dominance, Ramanan--Ramanathan semistability under subbundle and quotient sign
  conventions, associated weight-multiplicity rank/degree/slope, and equal-slope convexity.
* `RootPairing.IsCentralCoweight`, `RootPairing.centralCoweightSubmodule`,
  `RootPairing.IsCentralOrthogonalWeight`, `RootPairing.centralOrthogonalWeightSubmodule`,
  `RootPairing.CentralPreservingHom`, `RootPairing.CentralPreservingHom.id`,
  `RootPairing.CentralPreservingHom.comp`:
  central coweights, central-orthogonal weights, and central-preserving root-pairing morphisms.

## Source correspondence

* `prop:bruhat-double-coset-orbit`: `DoubleCoset.flagPairToDoubleCoset`,
  `DoubleCoset.flagOrbitEquivDoubleCoset`, `DoubleCoset.flagOrbitEquivDoubleCoset_symm_eq`,
  `DoubleCoset.exists_smul_baseFlagPair_eq_iff_mem_doubleCoset`,
  `DoubleCoset.stabilizer_quotientGroup_mk_eq_map`, `DoubleCoset.stabilizer_flagPair`,
  `DoubleCoset.stabilizer_baseFlagPair`, `DoubleCoset.IsTransversal`,
  `DoubleCoset.IsTransversal.orbitEquiv`, `DoubleCoset.IsTransversal.stabilizer_eq`,
  `DoubleCoset.exists_nontrivial_isTransversal_perm_fin3`,
  `DoubleCoset.exists_nontrivial_not_isTransversal_perm_fin3`.
* `def:ramanan-ramanathan-parabolic-semistability`: `RootPairing.IsParabolicDominant`,
  `RootPairing.IsParabolicAntiDominant`, `RootPairing.IsRamanathanSemistable`,
  `RootPairing.IsRamanathanStable`, `RootPairing.IsRamanathanQuotientSemistable`.
* `prop:associated-bundle-slope-criterion`: `RootPairing.IsRamanathanStable.isRamanathanSemistable`,
  `RootPairing.IsParabolicDominant.nsmul`, `RootPairing.isParabolicAntiDominant_neg_iff`,
  `RootPairing.isRamanathanSemistable_iff_quotient`, `RootPairing.weightRank`,
  `RootPairing.weightDegree`, `RootPairing.weightSlope`, `RootPairing.weightDegree_eq_deg_sum`,
  `RootPairing.weightRank_union_of_disjoint`, `RootPairing.weightDegree_union_of_disjoint`,
  `RootPairing.weightDegree_eq_zero_of_nsmul_sum_eq_zero`,
  `RootPairing.weightSlope_eq_zero_of_nsmul_sum_eq_zero`,
  `RootPairing.weightSlope_nonpos_iff_deg_sum_nonpos`,
  `RootPairing.weightSlope_le_iff_deg_sum_nonpos`,
  `RootPairing.weightSlope_le_iff_deg_sum_nonpos_of_sum_eq_zero`,
  `RootPairing.add_div_add_eq_of_div_eq`, `RootPairing.sum_div_sum_le_of_div_le`,
  `RootPairing.sum_div_sum_eq_of_div_eq`,
  `RootPairing.exists_nontrivial_ramanan_ramanathan_typeATwo_witnesses`.
* `def:central-preserving-root-pairing-hom`: `RootPairing.IsCentralCoweight`,
  `RootPairing.IsCentralOrthogonalWeight`, `RootPairing.CentralPreservingHom`.
* `prop:central-preserving-root-pairing-hom-properties`: `RootPairing.centralCoweightSubmodule`,
  `RootPairing.centralOrthogonalWeightSubmodule`, `RootPairing.isCentralOrthogonalWeight_root`,
  `RootPairing.span_root_le_centralOrthogonalWeightSubmodule`,
  `RootPairing.isCentralCoweight_iff_forall_mem_support`,
  `RootPairing.isCentralCoweight_iff_forall_mem_posRoots`,
  `RootPairing.CentralPreservingHom.isCentralCoweight_coweightPush`,
  `RootPairing.CentralPreservingHom.isCentralOrthogonalWeight_weightPullback`,
  `RootPairing.CentralPreservingHom.isCentralOrthogonalWeight_weightPullback_root`,
  `RootPairing.CentralPreservingHom.id`, `RootPairing.CentralPreservingHom.comp`,
  `RootPairing.coordinateRootDatum_fin2_central_witnesses`,
  `RootPairing.exists_nontrivial_centralPreservingHom_gl2_to_sl2`.
-/

@[expose] public section

namespace DoubleCoset

section FlagPairOrbits

variable {G : Type*} [Group G] (P Q : Subgroup G)

/-- Canonical map `(G ⧸ P) × (G ⧸ Q) → DoubleCoset.Quotient P Q` sending a pair of cosets
`(g₁ P, g₂ Q)` to the double coset `P (g₁⁻¹ * g₂) Q`. -/
def flagPairToDoubleCoset (x : (G ⧸ P) × (G ⧸ Q)) : DoubleCoset.Quotient (P : Set G) Q :=
  Quotient.liftOn₂' x.1 x.2 (fun g₁ g₂ ↦ DoubleCoset.mk P Q (g₁⁻¹ * g₂)) fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ by
    rw [QuotientGroup.leftRel_apply] at h₁ h₂
    rw [DoubleCoset.eq]
    exact ⟨(a₁⁻¹ * b₁)⁻¹, P.inv_mem h₁, a₂⁻¹ * b₂, h₂, by simp [mul_assoc]⟩

/-- Definitional unfolding of `DoubleCoset.flagPairToDoubleCoset`. -/
lemma flagPairToDoubleCoset_def (x : (G ⧸ P) × (G ⧸ Q)) :
    flagPairToDoubleCoset P Q x =
      Quotient.liftOn₂' x.1 x.2 (fun g₁ g₂ ↦ DoubleCoset.mk P Q (g₁⁻¹ * g₂))
        (fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ by
          rw [QuotientGroup.leftRel_apply] at h₁ h₂
          rw [DoubleCoset.eq]
          exact ⟨(a₁⁻¹ * b₁)⁻¹, P.inv_mem h₁, a₂⁻¹ * b₂, h₂, by simp [mul_assoc]⟩) := rfl

@[simp, grind =]
lemma flagPairToDoubleCoset_mk (g₁ g₂ : G) :
    flagPairToDoubleCoset P Q ((g₁ : G ⧸ P), (g₂ : G ⧸ Q)) = DoubleCoset.mk P Q (g₁⁻¹ * g₂) := rfl

@[simp, grind =]
lemma flagPairToDoubleCoset_smul (g : G) (x : (G ⧸ P) × (G ⧸ Q)) :
    flagPairToDoubleCoset P Q (g • x) = flagPairToDoubleCoset P Q x := by
  rcases x with ⟨q₁, q₂⟩
  induction q₁ using QuotientGroup.induction_on with | H g₁ =>
  induction q₂ using QuotientGroup.induction_on with | H g₂ =>
  simp [Prod.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]

/-- Canonical bijection between the diagonal `G`-orbit quotient of `(G ⧸ P) × (G ⧸ Q)` and the
double-coset space `DoubleCoset.Quotient P Q`, sending the orbit of `(g₁ P, g₂ Q)` to
`P (g₁⁻¹ * g₂) Q` with inverse sending `P w Q` to the orbit of `(1 • P, w • Q)`. -/
def flagOrbitEquivDoubleCoset :
    MulAction.orbitRel.Quotient G ((G ⧸ P) × (G ⧸ Q)) ≃ DoubleCoset.Quotient (P : Set G) Q where
  toFun q := Quotient.liftOn' q (flagPairToDoubleCoset P Q) fun a b hab ↦ by
    obtain ⟨g, hg⟩ := hab
    rw [← hg, flagPairToDoubleCoset_smul]
  invFun c := Quotient.liftOn' c
    (fun w ↦ (Quotient.mk'' (((1 : G) : G ⧸ P), ((w : G) : G ⧸ Q)) :
      MulAction.orbitRel.Quotient G ((G ⧸ P) × (G ⧸ Q))))
    fun a b hab ↦ by
      rcases DoubleCoset.rel_iff.mp hab with ⟨p, hp, q, hq, rfl⟩
      rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨p⁻¹, Prod.ext ?_ ?_⟩
      · rw [Prod.smul_fst, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
        simpa using hp
      · rw [Prod.smul_snd, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
        have h : (p⁻¹ * (p * a * q))⁻¹ * a = q⁻¹ := by simp [mul_assoc]
        rw [h]
        exact Q.inv_mem hq
  left_inv x := by
    induction x using Quotient.inductionOn' with | h p =>
    rcases p with ⟨q₁, q₂⟩
    induction q₁ using QuotientGroup.induction_on with | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with | H g₂ =>
    change Quotient.mk'' (((1 : G) : G ⧸ P), (((g₁⁻¹ * g₂ : G) : G ⧸ Q))) =
      Quotient.mk'' ((g₁ : G ⧸ P), (g₂ : G ⧸ Q))
    rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨g₁⁻¹, Prod.ext (by simp) (by simp)⟩
  right_inv c := by
    induction c using Quotient.inductionOn' with | h w =>
    change flagPairToDoubleCoset P Q (((1 : G) : G ⧸ P), ((w : G) : G ⧸ Q)) =
      DoubleCoset.mk P Q w
    simp

/-- Definitional unfolding of `DoubleCoset.flagOrbitEquivDoubleCoset` on an orbit class. -/
lemma flagOrbitEquivDoubleCoset_def (q : MulAction.orbitRel.Quotient G ((G ⧸ P) × (G ⧸ Q))) :
    flagOrbitEquivDoubleCoset P Q q =
      Quotient.liftOn' q (flagPairToDoubleCoset P Q) (fun a b hab ↦ by
        obtain ⟨g, hg⟩ := hab
        rw [← hg, flagPairToDoubleCoset_smul]) := rfl

@[simp, grind =]
lemma flagOrbitEquivDoubleCoset_mk (g₁ g₂ : G) :
    flagOrbitEquivDoubleCoset P Q (Quotient.mk'' ((g₁ : G ⧸ P), (g₂ : G ⧸ Q))) =
      DoubleCoset.mk P Q (g₁⁻¹ * g₂) := rfl

@[simp, grind =]
lemma flagOrbitEquivDoubleCoset_symm_mk (w : G) :
    (flagOrbitEquivDoubleCoset P Q).symm (DoubleCoset.mk P Q w) =
      Quotient.mk'' (((1 : G) : G ⧸ P), ((w : G) : G ⧸ Q)) := rfl

/-- The inverse of `DoubleCoset.flagOrbitEquivDoubleCoset` coincides with
`TauCeti.doubleCosetEquivOrbitQuotient`. -/
theorem flagOrbitEquivDoubleCoset_symm_eq :
    (flagOrbitEquivDoubleCoset P Q).symm = TauCeti.doubleCosetEquivOrbitQuotient P Q := by
  ext c
  induction c using Quotient.inductionOn' with | h w =>
  change (flagOrbitEquivDoubleCoset P Q).symm (DoubleCoset.mk P Q w) =
    TauCeti.doubleCosetEquivOrbitQuotient P Q (DoubleCoset.mk P Q w)
  rw [flagOrbitEquivDoubleCoset_symm_mk, TauCeti.doubleCosetEquivOrbitQuotient_apply_mk]
  exact rfl

/-- Transporter characterization of double cosets: there exists `g : G` carrying `(1 • P, w • Q)`
to `(g₁ P, g₂ Q)` under the diagonal action if and only if `g₁⁻¹ * g₂ ∈ P w Q`. -/
theorem exists_smul_baseFlagPair_eq_iff_mem_doubleCoset (w g₁ g₂ : G) :
    (∃ g : G, g • (((1 : G) : G ⧸ P), ((w : G) : G ⧸ Q)) = ((g₁ : G ⧸ P), (g₂ : G ⧸ Q))) ↔
      g₁⁻¹ * g₂ ∈ DoubleCoset.doubleCoset w (P : Set G) Q := by
  have horb :
      (∃ g : G, g • (((1 : G) : G ⧸ P), ((w : G) : G ⧸ Q)) = ((g₁ : G ⧸ P), (g₂ : G ⧸ Q))) ↔
        (Quotient.mk'' ((g₁ : G ⧸ P), (g₂ : G ⧸ Q)) :
          MulAction.orbitRel.Quotient G ((G ⧸ P) × (G ⧸ Q))) =
          Quotient.mk'' (((1 : G) : G ⧸ P), ((w : G) : G ⧸ Q)) := by
    rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  rw [horb, ← (flagOrbitEquivDoubleCoset P Q).apply_eq_iff_eq,
    flagOrbitEquivDoubleCoset_mk, flagOrbitEquivDoubleCoset_mk, inv_one, one_mul,
    eq_comm, DoubleCoset.eq, DoubleCoset.mem_doubleCoset]
  rfl

open scoped Pointwise in
/-- The stabilizer in `G` of `g P ∈ G ⧸ P` equals `P.map (MulAut.conj g).toMonoidHom`. -/
theorem stabilizer_quotientGroup_mk_eq_map (g : G) :
    MulAction.stabilizer G (g : G ⧸ P) = P.map (MulAut.conj g).toMonoidHom := by
  rw [TauCeti.stabilizer_quotientGroup_mk, Subgroup.pointwise_smul_def]
  rfl

private lemma stabilizer_prod_mk {α β : Type*} [MulAction G α] [MulAction G β] (a : α) (b : β) :
    MulAction.stabilizer G (a, b) = MulAction.stabilizer G a ⊓ MulAction.stabilizer G b := by
  ext x
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_inf, MulAction.mem_stabilizer_iff,
    MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]

/-- The diagonal `G`-stabilizer of `(g₁ P, g₂ Q)` in `(G ⧸ P) × (G ⧸ Q)` is
`(g₁ P g₁⁻¹) ∩ (g₂ Q g₂⁻¹)`. -/
theorem stabilizer_flagPair (g₁ g₂ : G) :
    MulAction.stabilizer G ((g₁ : G ⧸ P), (g₂ : G ⧸ Q)) =
      P.map (MulAut.conj g₁).toMonoidHom ⊓ Q.map (MulAut.conj g₂).toMonoidHom := by
  rw [stabilizer_prod_mk, stabilizer_quotientGroup_mk_eq_map, stabilizer_quotientGroup_mk_eq_map]

/-- The diagonal `G`-stabilizer of `(1 • P, w • Q)` in `(G ⧸ P) × (G ⧸ Q)` is `P ∩ w Q w⁻¹`. -/
theorem stabilizer_baseFlagPair (w : G) :
    MulAction.stabilizer G (((1 : G) : G ⧸ P), ((w : G) : G ⧸ Q)) =
      P ⊓ Q.map (MulAut.conj w).toMonoidHom := by
  have h1 : P.map (MulAut.conj (1 : G)).toMonoidHom = P := by ext x; simp
  rw [stabilizer_flagPair, h1]

/-- A map `rep : WIdx → G` is a **double-coset transversal** for `(P, Q)` if
`w ↦ DoubleCoset.mk P Q (rep w)` is a bijection `WIdx ≃ P \ G / Q`. -/
def IsTransversal {WIdx : Type*} (rep : WIdx → G) : Prop :=
  Function.Bijective fun w : WIdx ↦ DoubleCoset.mk P Q (rep w)

@[simp, grind =]
lemma isTransversal_iff {WIdx : Type*} (rep : WIdx → G) :
    IsTransversal P Q rep ↔
      Function.Bijective fun w : WIdx ↦ DoubleCoset.mk P Q (rep w) := Iff.rfl

variable {P Q}

/-- A double-coset transversal `rep : WIdx → G` for `(P, Q)` induces a canonical bijection between
`WIdx` and the diagonal `G`-orbit space of `(G ⧸ P) × (G ⧸ Q)`. -/
noncomputable def IsTransversal.orbitEquiv {WIdx : Type*} {rep : WIdx → G}
    (hrep : IsTransversal P Q rep) :
    WIdx ≃ MulAction.orbitRel.Quotient G ((G ⧸ P) × (G ⧸ Q)) :=
  (Equiv.ofBijective _ hrep).trans (flagOrbitEquivDoubleCoset P Q).symm

/-- Definitional unfolding of `DoubleCoset.IsTransversal.orbitEquiv`. -/
lemma IsTransversal.orbitEquiv_def {WIdx : Type*} {rep : WIdx → G}
    (hrep : IsTransversal P Q rep) :
    hrep.orbitEquiv = (Equiv.ofBijective _ hrep).trans (flagOrbitEquivDoubleCoset P Q).symm := rfl

@[simp, grind =]
lemma IsTransversal.orbitEquiv_apply {WIdx : Type*} {rep : WIdx → G}
    (hrep : IsTransversal P Q rep) (w : WIdx) :
    hrep.orbitEquiv w = Quotient.mk'' (((1 : G) : G ⧸ P), ((rep w : G) : G ⧸ Q)) := rfl

/-- Point stabilizer of `(1 • P, rep w • Q)` and orbit-stabilizer cardinality of `hrep.orbitEquiv w`
for a double-coset transversal `rep : WIdx → G`. -/
theorem IsTransversal.stabilizer_eq {WIdx : Type*} {rep : WIdx → G}
    (hrep : IsTransversal P Q rep) (w : WIdx) :
    MulAction.stabilizer G (((1 : G) : G ⧸ P), ((rep w : G) : G ⧸ Q)) =
        P ⊓ Q.map (MulAut.conj (rep w)).toMonoidHom ∧
      TauCeti.cardStabilizerOnOrbit (hrep.orbitEquiv w) =
        Nat.card ↥(P ⊓ Q.map (MulAut.conj (rep w)).toMonoidHom) := by
  have hstab := stabilizer_baseFlagPair P Q (rep w)
  refine ⟨hstab, ?_⟩
  rw [hrep.orbitEquiv_apply, TauCeti.cardStabilizerOnOrbit_mk, hstab]

end FlagPairOrbits

section PermFin3Witnesses

/-- Positive `[Nontrivial]` witness for `DoubleCoset.IsTransversal` on `Equiv.Perm (Fin 3)` with
proper nontrivial point stabilizer `MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)` and
transversal `{1, Equiv.swap 1 2}` indexed by `Bool`. -/
theorem exists_nontrivial_isTransversal_perm_fin3 :
    let P := MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
    let rep : Bool → Equiv.Perm (Fin 3) := fun b ↦ if b then Equiv.swap 1 2 else 1
    Nontrivial (Equiv.Perm (Fin 3)) ∧ Nontrivial Bool ∧
      P ≠ ⊥ ∧ P ≠ ⊤ ∧ IsTransversal P P rep := by
  refine ⟨inferInstance, inferInstance, fun hbot ↦ ?_, fun htop ↦ ?_,
    ⟨fun b₁ b₂ heq ↦ ?_, fun q ↦ Quotient.inductionOn' q fun g ↦ ?_⟩⟩
  · have hmem : Equiv.swap 0 1 ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by decide
    rw [hbot, Subgroup.mem_bot] at hmem
    exact absurd (congrArg (fun σ ↦ σ 0) hmem) (by decide)
  · have hmem : Equiv.swap 1 2 ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))) := Subgroup.mem_top _
    rw [← htop] at hmem
    exact absurd hmem (by decide)
  · cases b₁ <;> cases b₂ <;> try rfl
    all_goals
      rcases DoubleCoset.eq.mp heq with ⟨a, ha, c, hc, hac⟩
      revert a ha c hc hac
      decide
  · by_cases hg : g 2 = 2
    · exact ⟨false, DoubleCoset.eq.mpr ⟨g, hg, 1, rfl, by simp⟩⟩
    · refine ⟨true, DoubleCoset.eq.mpr ?_⟩
      revert g hg
      decide

/-- Negative `[Nontrivial]` witness for `DoubleCoset.IsTransversal` on `Equiv.Perm (Fin 3)`: the
constant map `fun _ : Bool ↦ 1` is not a double-coset transversal for
`MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)`. -/
theorem exists_nontrivial_not_isTransversal_perm_fin3 :
    let P := MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
    Nontrivial (Equiv.Perm (Fin 3)) ∧ Nontrivial Bool ∧ P ≠ ⊥ ∧ P ≠ ⊤ ∧
      ¬ IsTransversal P P (fun _ : Bool ↦ (1 : Equiv.Perm (Fin 3))) := by
  obtain ⟨hG, hB, hne_bot, hne_top, -⟩ := exists_nontrivial_isTransversal_perm_fin3
  exact ⟨hG, hB, hne_bot, hne_top, fun hbij ↦ Bool.noConfusion (@hbij.1 false true rfl)⟩

end PermFin3Witnesses

end DoubleCoset

namespace RootPairing

section ParabolicSemistability

variable {ι R M N : Type*} [CommRing R] [LinearOrder R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base)

/-- A weight `χ : M` is **parabolically dominant** relative to `(b, J)` if `⟨χ, αᵢ^∨⟩ = 0` for all
`i ∈ ↑b.support ∩ J` and `0 < ⟨χ, αᵢ^∨⟩` for all `i ∈ ↑b.support \ J`. -/
def IsParabolicDominant (J : Set ι) (χ : M) : Prop :=
  (∀ i ∈ (b.support : Set ι) ∩ J, P.coroot' i χ = 0) ∧
    ∀ i ∈ (b.support : Set ι) \ J, 0 < P.coroot' i χ

@[simp, grind =]
lemma isParabolicDominant_iff (J : Set ι) (χ : M) :
    P.IsParabolicDominant b J χ ↔
      (∀ i ∈ (b.support : Set ι) ∩ J, P.coroot' i χ = 0) ∧
        ∀ i ∈ (b.support : Set ι) \ J, 0 < P.coroot' i χ := Iff.rfl

/-- A weight `χ : M` is **parabolically anti-dominant** relative to `(b, J)` if `⟨χ, αᵢ^∨⟩ = 0` for
all `i ∈ ↑b.support ∩ J` and `⟨χ, αᵢ^∨⟩ < 0` for all `i ∈ ↑b.support \ J`. -/
def IsParabolicAntiDominant (J : Set ι) (χ : M) : Prop :=
  (∀ i ∈ (b.support : Set ι) ∩ J, P.coroot' i χ = 0) ∧
    ∀ i ∈ (b.support : Set ι) \ J, P.coroot' i χ < 0

@[simp, grind =]
lemma isParabolicAntiDominant_iff (J : Set ι) (χ : M) :
    P.IsParabolicAntiDominant b J χ ↔
      (∀ i ∈ (b.support : Set ι) ∩ J, P.coroot' i χ = 0) ∧
        ∀ i ∈ (b.support : Set ι) \ J, P.coroot' i χ < 0 := Iff.rfl

variable {P b} in
/-- Positive natural-number multiples preserve parabolic dominance. -/
theorem IsParabolicDominant.nsmul [IsStrictOrderedRing R] {J : Set ι} {χ : M}
    (hχ : P.IsParabolicDominant b J χ) {n : ℕ} (hn : 0 < n) :
    P.IsParabolicDominant b J (n • χ) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [map_nsmul, hχ.1 i hi, nsmul_zero]
  · rw [map_nsmul]
    exact nsmul_pos (hχ.2 i hi) (Nat.ne_of_gt hn)

/-- Negation exchanges parabolic dominance and parabolic anti-dominance. -/
@[grind =]
theorem isParabolicAntiDominant_neg_iff [IsStrictOrderedRing R] (J : Set ι) (χ : M) :
    P.IsParabolicAntiDominant b J (-χ) ↔ P.IsParabolicDominant b J χ := by
  simp only [isParabolicAntiDominant_iff, isParabolicDominant_iff, map_neg, neg_eq_zero,
    Left.neg_neg_iff]

/-- **Ramanan--Ramanathan parabolic semistability** (subbundle convention) for a family of
parabolic reductions `σ : Σ` with parabolic root-index subsets `J σ : Set ι` and additive degree
homomorphisms `deg σ : M →+ ℤ`: for every reduction proper on simple roots
(`¬((b.support : Set ι) ⊆ J σ)`) and every parabolically dominant weight `χ`, `deg σ χ ≤ 0`. -/
def IsRamanathanSemistable {σIdx : Type*} (J : σIdx → Set ι) (deg : σIdx → (M →+ ℤ)) : Prop :=
  ∀ σ : σIdx, ¬((b.support : Set ι) ⊆ J σ) →
    ∀ χ : M, P.IsParabolicDominant b (J σ) χ → deg σ χ ≤ 0

@[simp, grind =]
lemma isRamanathanSemistable_iff {σIdx : Type*} (J : σIdx → Set ι) (deg : σIdx → (M →+ ℤ)) :
    P.IsRamanathanSemistable b J deg ↔
      ∀ σ : σIdx, ¬((b.support : Set ι) ⊆ J σ) →
        ∀ χ : M, P.IsParabolicDominant b (J σ) χ → deg σ χ ≤ 0 := Iff.rfl

/-- **Ramanan--Ramanathan parabolic stability** (subbundle convention): for every reduction proper
on simple roots and every parabolically dominant weight `χ`, `deg σ χ < 0`. -/
def IsRamanathanStable {σIdx : Type*} (J : σIdx → Set ι) (deg : σIdx → (M →+ ℤ)) : Prop :=
  ∀ σ : σIdx, ¬((b.support : Set ι) ⊆ J σ) →
    ∀ χ : M, P.IsParabolicDominant b (J σ) χ → deg σ χ < 0

@[simp, grind =]
lemma isRamanathanStable_iff {σIdx : Type*} (J : σIdx → Set ι) (deg : σIdx → (M →+ ℤ)) :
    P.IsRamanathanStable b J deg ↔
      ∀ σ : σIdx, ¬((b.support : Set ι) ⊆ J σ) →
        ∀ χ : M, P.IsParabolicDominant b (J σ) χ → deg σ χ < 0 := Iff.rfl

/-- **Ramanan--Ramanathan parabolic semistability in the quotient convention**: for every reduction
proper on simple roots and every parabolically anti-dominant weight `χ`, `0 ≤ deg σ χ`. -/
def IsRamanathanQuotientSemistable {σIdx : Type*} (J : σIdx → Set ι)
    (deg : σIdx → (M →+ ℤ)) : Prop :=
  ∀ σ : σIdx, ¬((b.support : Set ι) ⊆ J σ) →
    ∀ χ : M, P.IsParabolicAntiDominant b (J σ) χ → 0 ≤ deg σ χ

@[simp, grind =]
lemma isRamanathanQuotientSemistable_iff {σIdx : Type*} (J : σIdx → Set ι) (deg : σIdx → (M →+ ℤ)) :
    P.IsRamanathanQuotientSemistable b J deg ↔
      ∀ σ : σIdx, ¬((b.support : Set ι) ⊆ J σ) →
        ∀ χ : M, P.IsParabolicAntiDominant b (J σ) χ → 0 ≤ deg σ χ := Iff.rfl

variable {P b} in
/-- Ramanan--Ramanathan stability implies Ramanan--Ramanathan semistability. -/
theorem IsRamanathanStable.isRamanathanSemistable {σIdx : Type*} {J : σIdx → Set ι}
    {deg : σIdx → (M →+ ℤ)} (h : P.IsRamanathanStable b J deg) :
    P.IsRamanathanSemistable b J deg :=
  fun σ hprop χ hχ ↦ le_of_lt (h σ hprop χ hχ)

/-- Equivalence of subbundle-convention (`≤ 0`) and quotient-convention (`≥ 0`) Ramanan--Ramanathan
parabolic semistability via weight negation `χ ↦ -χ`. -/
theorem isRamanathanSemistable_iff_quotient [IsStrictOrderedRing R] {σIdx : Type*}
    (J : σIdx → Set ι) (deg : σIdx → (M →+ ℤ)) :
    P.IsRamanathanSemistable b J deg ↔ P.IsRamanathanQuotientSemistable b J deg := by
  constructor
  · intro hss σ hprop χ hanti
    have hdom : P.IsParabolicDominant b (J σ) (-χ) := by
      rwa [← P.isParabolicAntiDominant_neg_iff, neg_neg]
    have hle := hss σ hprop (-χ) hdom
    rw [map_neg] at hle
    omega
  · intro hq σ hprop χ hdom
    have hanti : P.IsParabolicAntiDominant b (J σ) (-χ) :=
      (P.isParabolicAntiDominant_neg_iff b (J σ) χ).mpr hdom
    have hge := hq σ hprop (-χ) hanti
    rw [map_neg] at hge
    omega

end ParabolicSemistability

section AssociatedWeightSlopes

section Rank

variable {M : Type*}

/-- Total multiplicity (associated bundle rank) `r(F, mult) = ∑ μ ∈ F, mult μ` of a finite weight
set `F`. -/
def weightRank (F : Finset M) (mult : M → ℕ) : ℕ := ∑ μ ∈ F, mult μ

/-- Definitional unfolding of `RootPairing.weightRank`. -/
lemma weightRank_def (F : Finset M) (mult : M → ℕ) :
    weightRank F mult = ∑ μ ∈ F, mult μ := rfl

@[simp, grind =]
lemma weightRank_empty (mult : M → ℕ) : weightRank (∅ : Finset M) mult = 0 := Finset.sum_empty

@[simp, grind =]
lemma weightRank_singleton (μ : M) (mult : M → ℕ) : weightRank {μ} mult = mult μ :=
  Finset.sum_singleton mult μ

/-- Additivity of `RootPairing.weightRank` over a disjoint union of finite weight sets. -/
theorem weightRank_union_of_disjoint [DecidableEq M] {F₁ F₂ : Finset M}
    (hdisj : Disjoint F₁ F₂) (mult : M → ℕ) :
    weightRank (F₁ ∪ F₂) mult = weightRank F₁ mult + weightRank F₂ mult :=
  Finset.sum_union hdisj

end Rank

variable {M : Type*} [AddCommGroup M]

/-- Weighted degree `d(F, mult, deg) = ∑ μ ∈ F, mult μ * deg μ` of a finite weight set `F` with
respect to `mult : M → ℕ` and `deg : M →+ ℤ`. -/
def weightDegree (F : Finset M) (mult : M → ℕ) (deg : M →+ ℤ) : ℤ := ∑ μ ∈ F, (mult μ : ℤ) * deg μ

/-- Definitional unfolding of `RootPairing.weightDegree`. -/
lemma weightDegree_def (F : Finset M) (mult : M → ℕ) (deg : M →+ ℤ) :
    weightDegree F mult deg = ∑ μ ∈ F, (mult μ : ℤ) * deg μ := rfl

@[simp, grind =]
lemma weightDegree_empty (mult : M → ℕ) (deg : M →+ ℤ) :
    weightDegree (∅ : Finset M) mult deg = 0 := Finset.sum_empty

@[simp, grind =]
lemma weightDegree_singleton (μ : M) (mult : M → ℕ) (deg : M →+ ℤ) :
    weightDegree {μ} mult deg = (mult μ : ℤ) * deg μ :=
  Finset.sum_singleton (fun x ↦ (mult x : ℤ) * deg x) μ

/-- Associated weight slope `weightDegree F mult deg / weightRank F mult` in `ℚ`. Slope comparisons
below explicitly require `0 < weightRank F mult` to guard rational division by zero. -/
def weightSlope (F : Finset M) (mult : M → ℕ) (deg : M →+ ℤ) : ℚ :=
  (weightDegree F mult deg : ℚ) / (weightRank F mult : ℚ)

/-- Definitional unfolding of `RootPairing.weightSlope`. -/
lemma weightSlope_def (F : Finset M) (mult : M → ℕ) (deg : M →+ ℤ) :
    weightSlope F mult deg = (weightDegree F mult deg : ℚ) / (weightRank F mult : ℚ) := rfl

/-- The weighted degree equals `deg` evaluated at the determinant weight `∑ μ ∈ F, mult μ • μ`. -/
theorem weightDegree_eq_deg_sum (F : Finset M) (mult : M → ℕ) (deg : M →+ ℤ) :
    weightDegree F mult deg = deg (∑ μ ∈ F, mult μ • μ) := by
  rw [weightDegree_def, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_nsmul, nsmul_eq_mul]

/-- Additivity of `RootPairing.weightDegree` over disjoint finite subsets. -/
theorem weightDegree_union_of_disjoint [DecidableEq M] {F₁ F₂ : Finset M}
    (hdisj : Disjoint F₁ F₂) (mult : M → ℕ) (deg : M →+ ℤ) :
    weightDegree (F₁ ∪ F₂) mult deg = weightDegree F₁ mult deg + weightDegree F₂ mult deg :=
  Finset.sum_union hdisj

/-- If a positive multiple `N • ∑ μ ∈ F, mult μ • μ = 0` vanishes in `M`, then
`weightDegree F mult deg = 0`. -/
theorem weightDegree_eq_zero_of_nsmul_sum_eq_zero (F : Finset M) (mult : M → ℕ) (deg : M →+ ℤ)
    {N : ℕ} (hN : 0 < N) (htors : N • (∑ μ ∈ F, mult μ • μ) = 0) :
    weightDegree F mult deg = 0 := by
  rw [weightDegree_eq_deg_sum]
  have hmul : N • deg (∑ μ ∈ F, mult μ • μ) = 0 := by
    rw [← map_nsmul, htors, map_zero]
  rw [nsmul_eq_mul] at hmul
  rcases mul_eq_zero.mp hmul with hN0 | hd0
  · exact absurd (Int.ofNat_inj.mp hN0) (Nat.ne_of_gt hN)
  · exact hd0

/-- Guarded vanishing of `weightSlope F mult deg` when `0 < weightRank F mult` and a positive
multiple of the determinant weight `∑ μ ∈ F, mult μ • μ` vanishes. -/
theorem weightSlope_eq_zero_of_nsmul_sum_eq_zero (F : Finset M) (mult : M → ℕ) (deg : M →+ ℤ)
    (hrk : 0 < weightRank F mult) {N : ℕ} (hN : 0 < N)
    (htors : N • (∑ μ ∈ F, mult μ • μ) = 0) :
    weightSlope F mult deg = 0 := by
  have hrk_ne : (weightRank F mult : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrk)
  rw [weightSlope_def, div_eq_iff hrk_ne, zero_mul,
    weightDegree_eq_zero_of_nsmul_sum_eq_zero F mult deg hN htors, Int.cast_zero]

/-- Subbundle slope nonpositivity criterion: for a finite subset `F_sub` of positive rank
`0 < weightRank F_sub mult`, `weightSlope F_sub mult deg ≤ 0` iff
`deg (∑ μ ∈ F_sub, mult μ • μ) ≤ 0`. -/
theorem weightSlope_nonpos_iff_deg_sum_nonpos (F_sub : Finset M) (mult : M → ℕ) (deg : M →+ ℤ)
    (hrk_sub : 0 < weightRank F_sub mult) :
    weightSlope F_sub mult deg ≤ 0 ↔ deg (∑ μ ∈ F_sub, mult μ • μ) ≤ 0 := by
  rw [weightSlope_def, weightDegree_eq_deg_sum, div_le_iff₀ (Nat.cast_pos.mpr hrk_sub),
    zero_mul, Int.cast_nonpos]

/-- Associated-bundle slope comparison under torsion determinant weight: when both `F` and `F_sub`
have positive rank and `N • ∑ μ ∈ F, mult μ • μ = 0` (`0 < N`),
`weightSlope F_sub mult deg ≤ weightSlope F mult deg` iff `deg (∑ μ ∈ F_sub, mult μ • μ) ≤ 0`. -/
theorem weightSlope_le_iff_deg_sum_nonpos (F F_sub : Finset M) (mult : M → ℕ) (deg : M →+ ℤ)
    (hrk : 0 < weightRank F mult) (hrk_sub : 0 < weightRank F_sub mult)
    {N : ℕ} (hN : 0 < N) (htors : N • (∑ μ ∈ F, mult μ • μ) = 0) :
    weightSlope F_sub mult deg ≤ weightSlope F mult deg ↔
      deg (∑ μ ∈ F_sub, mult μ • μ) ≤ 0 := by
  rw [weightSlope_eq_zero_of_nsmul_sum_eq_zero F mult deg hrk hN htors,
    weightSlope_nonpos_iff_deg_sum_nonpos F_sub mult deg hrk_sub]

/-- Specialization of `RootPairing.weightSlope_le_iff_deg_sum_nonpos` to strict determinant
vanishing `∑ μ ∈ F, mult μ • μ = 0`. -/
theorem weightSlope_le_iff_deg_sum_nonpos_of_sum_eq_zero (F F_sub : Finset M) (mult : M → ℕ)
    (deg : M →+ ℤ) (hrk : 0 < weightRank F mult) (hrk_sub : 0 < weightRank F_sub mult)
    (hsum : ∑ μ ∈ F, mult μ • μ = 0) :
    weightSlope F_sub mult deg ≤ weightSlope F mult deg ↔
      deg (∑ μ ∈ F_sub, mult μ • μ) ≤ 0 :=
  weightSlope_le_iff_deg_sum_nonpos F F_sub mult deg hrk hrk_sub Nat.one_pos
    (by rw [one_smul, hsum])

/-- Two-term equal-slope identity: if `d₁ / r₁ = q` and `d₂ / r₂ = q` in `ℚ` with `0 < r₁` and
`0 < r₂`, then `((d₁ + d₂) : ℚ) / ((r₁ + r₂) : ℚ) = q`. -/
theorem add_div_add_eq_of_div_eq {d₁ d₂ : ℤ} {r₁ r₂ : ℕ} {q : ℚ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : (d₁ : ℚ) / (r₁ : ℚ) = q) (h₂ : (d₂ : ℚ) / (r₂ : ℚ) = q) :
    ((d₁ + d₂ : ℤ) : ℚ) / ((r₁ + r₂ : ℕ) : ℚ) = q := by
  have hr₁_ne : (r₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr₁)
  have hr₂_ne : (r₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr₂)
  have hr_sum_ne : ((r₁ + r₂ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₁ : (d₁ : ℚ) = q * (r₁ : ℚ) := (div_eq_iff hr₁_ne).mp h₁
  have hd₂ : (d₂ : ℚ) = q * (r₂ : ℚ) := (div_eq_iff hr₂_ne).mp h₂
  rw [div_eq_iff hr_sum_ne]
  push_cast
  linarith

/-- Nonempty finite slope-convexity inequality: if `d i / r i ≤ q` for all `i ∈ I` (`I.Nonempty`)
with `0 < r i`, then `(∑ i ∈ I, d i) / (∑ i ∈ I, r i) ≤ q`. -/
theorem sum_div_sum_le_of_div_le {κ : Type*} (I : Finset κ) (hI : I.Nonempty)
    (d : κ → ℤ) (r : κ → ℕ) (q : ℚ)
    (hr : ∀ i ∈ I, 0 < r i) (hle : ∀ i ∈ I, (d i : ℚ) / (r i : ℚ) ≤ q) :
    ((∑ i ∈ I, d i : ℤ) : ℚ) / ((∑ i ∈ I, r i : ℕ) : ℚ) ≤ q := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hr_pos : 0 < ∑ i ∈ I, r i :=
    lt_of_lt_of_le (hr i₀ hi₀) (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (r i)) hi₀)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hr_pos)]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ (div_le_iff₀ (Nat.cast_pos.mpr (hr i hi))).mp (hle i hi)

/-- Nonempty finite equal-slope convexity identity: if `d i / r i = q` for all `i ∈ I`
(`I.Nonempty`) with `0 < r i`, then `(∑ i ∈ I, d i) / (∑ i ∈ I, r i) = q`. -/
theorem sum_div_sum_eq_of_div_eq {κ : Type*} (I : Finset κ) (hI : I.Nonempty)
    (d : κ → ℤ) (r : κ → ℕ) (q : ℚ)
    (hr : ∀ i ∈ I, 0 < r i) (heq : ∀ i ∈ I, (d i : ℚ) / (r i : ℚ) = q) :
    ((∑ i ∈ I, d i : ℤ) : ℚ) / ((∑ i ∈ I, r i : ℕ) : ℚ) = q := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hr_pos : 0 < ∑ i ∈ I, r i :=
    lt_of_lt_of_le (hr i₀ hi₀) (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (r i)) hi₀)
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr_pos))]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hr i hi)))).mp (heq i hi)

end AssociatedWeightSlopes

section TypeATwoSemistabilityWitnesses

private abbrev sl3Datum := TauCeti.DynkinType.typeASimplyConnectedRootDatum 2
private abbrev sl3Base := TauCeti.DynkinType.typeASimplyConnectedBase 2

private lemma sl3_coroot'_simple (k : Fin 2) (χ : Fin 2 → ℤ) :
    sl3Datum.coroot' (TauCeti.DynkinType.typeASimpleIndex 2 k) χ = χ k := by
  change sl3Datum.toLinearMap χ (sl3Datum.coroot (TauCeti.DynkinType.typeASimpleIndex 2 k)) = χ k
  rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
    TauCeti.DynkinType.coroot_typeASimpleIndex, dotProduct_single, mul_one]

private lemma sl3_mem_support_iff (i : Fin (2 * (2 + 1))) :
    i ∈ (sl3Base.support : Set (Fin (2 * (2 + 1)))) ↔
      i = TauCeti.DynkinType.typeASimpleIndex 2 0 ∨
        i = TauCeti.DynkinType.typeASimpleIndex 2 1 := by
  rw [Finset.mem_coe, TauCeti.DynkinType.mem_typeASimplyConnectedBase_support]
  refine ⟨fun hi ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with h0 | h1
  · exact Or.inl (Fin.ext (by simpa using h0))
  · exact Or.inr (Fin.ext (by simpa using h1))

private def sl3DegHom (d : ℤ) : (Fin 2 → ℤ) →+ ℤ where
  toFun χ := d * χ 1
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

/-- Concrete `[Nontrivial]` positive and negative witnesses on `typeASimplyConnectedRootDatum 2`
(`SL₃`) for `IsParabolicDominant`, `IsParabolicAntiDominant`, `IsRamanathanStable`,
`IsRamanathanSemistable`, and `IsRamanathanQuotientSemistable`. -/
theorem exists_nontrivial_ramanan_ramanathan_typeATwo_witnesses :
    let P₂ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 2
    let b₂ := TauCeti.DynkinType.typeASimplyConnectedBase 2
    let i₀ := TauCeti.DynkinType.typeASimpleIndex 2 0
    let J : Unit → Set (Fin (2 * (2 + 1))) := fun _ ↦ {i₀}
    let ω₁ : Fin 2 → ℤ := ![0, 1]
    Nontrivial (Fin 2 → ℤ) ∧ ¬((b₂.support : Set (Fin (2 * (2 + 1)))) ⊆ J ()) ∧
      P₂.IsParabolicDominant b₂ (J ()) ω₁ ∧ ¬P₂.IsParabolicDominant b₂ (J ()) (-ω₁) ∧
      P₂.IsParabolicAntiDominant b₂ (J ()) (-ω₁) ∧ ¬P₂.IsParabolicAntiDominant b₂ (J ()) ω₁ ∧
      (∃ deg : Unit → ((Fin 2 → ℤ) →+ ℤ), P₂.IsRamanathanStable b₂ J deg) ∧
      (∃ deg : Unit → ((Fin 2 → ℤ) →+ ℤ),
        P₂.IsRamanathanSemistable b₂ J deg ∧ ¬P₂.IsRamanathanStable b₂ J deg) ∧
      (∃ deg : Unit → ((Fin 2 → ℤ) →+ ℤ),
        ¬P₂.IsRamanathanSemistable b₂ J deg ∧ ¬P₂.IsRamanathanQuotientSemistable b₂ J deg) := by
  set i₀ := TauCeti.DynkinType.typeASimpleIndex 2 0
  set i₁ := TauCeti.DynkinType.typeASimpleIndex 2 1
  set J : Unit → Set (Fin (2 * (2 + 1))) := fun _ ↦ {i₀}
  set ω₁ : Fin 2 → ℤ := ![0, 1]
  have hi₀_ne : i₁ ≠ i₀ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  have hi₁_diff : i₁ ∈ (sl3Base.support : Set (Fin (2 * (2 + 1)))) \ J () :=
    ⟨(sl3_mem_support_iff i₁).mpr (Or.inr rfl), hi₀_ne⟩
  have hprop : ¬((sl3Base.support : Set (Fin (2 * (2 + 1)))) ⊆ J ()) :=
    fun hsub ↦ hi₁_diff.2 (hsub hi₁_diff.1)
  have hdom : sl3Datum.IsParabolicDominant sl3Base (J ()) ω₁ :=
    ⟨fun i hi ↦ by rw [Set.mem_singleton_iff.mp hi.2, sl3_coroot'_simple 0 ω₁]; rfl,
     fun i hi ↦ (sl3_mem_support_iff i).mp hi.1 |>.elim
       (fun h ↦ absurd (h ▸ Set.mem_singleton i₀) hi.2)
       (fun h ↦ by rw [h, sl3_coroot'_simple 1 ω₁]; decide)⟩
  have hnot_dom : ¬sl3Datum.IsParabolicDominant sl3Base (J ()) (-ω₁) := fun h ↦ by
    have hpos := h.2 i₁ hi₁_diff; rw [sl3_coroot'_simple 1 (-ω₁)] at hpos
    exact absurd hpos (by decide)
  have hanti : sl3Datum.IsParabolicAntiDominant sl3Base (J ()) (-ω₁) :=
    (sl3Datum.isParabolicAntiDominant_neg_iff sl3Base (J ()) ω₁).mpr hdom
  have hnot_anti : ¬sl3Datum.IsParabolicAntiDominant sl3Base (J ()) ω₁ := fun h ↦
    hnot_dom ((sl3Datum.isParabolicAntiDominant_neg_iff sl3Base (J ()) (-ω₁)).mp
      (by rwa [neg_neg]))
  refine ⟨inferInstance, hprop, hdom, hnot_dom, hanti, hnot_anti, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ sl3DegHom (-1), fun _ _ χ hχ ↦ ?_⟩
    have hpos := hχ.2 i₁ hi₁_diff; rw [sl3_coroot'_simple 1 χ] at hpos
    change (-1 : ℤ) * χ 1 < 0; omega
  · refine ⟨fun _ ↦ sl3DegHom 0, fun _ _ _ _ ↦ by simp [sl3DegHom], fun hst ↦ ?_⟩
    have hlt := hst () hprop ω₁ hdom; simp [sl3DegHom] at hlt
  · refine ⟨fun _ ↦ sl3DegHom 1, ?_⟩
    have hnot_ss : ¬sl3Datum.IsRamanathanSemistable sl3Base J (fun _ ↦ sl3DegHom 1) :=
      fun hss ↦ absurd (hss () hprop ω₁ hdom) (by decide)
    exact ⟨hnot_ss, mt (sl3Datum.isRamanathanSemistable_iff_quotient sl3Base J _).mpr hnot_ss⟩

end TypeATwoSemistabilityWitnesses

section CentralPreservingMorphisms

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- A coweight `ν : N` is **central** for a root pairing `P` if `⟨αᵢ, ν⟩ = 0` for every root index
`i : ι`. -/
def IsCentralCoweight (ν : N) : Prop :=
  ∀ i : ι, P.toLinearMap (P.root i) ν = 0

@[simp, grind =]
lemma isCentralCoweight_iff (ν : N) :
    P.IsCentralCoweight ν ↔ ∀ i : ι, P.toLinearMap (P.root i) ν = 0 := Iff.rfl

/-- The `R`-submodule `N_cent(P) ≤ N` of central coweights of `P`. -/
def centralCoweightSubmodule : Submodule R N where
  carrier := {ν : N | P.IsCentralCoweight ν}
  zero_mem' i := map_zero (P.toLinearMap (P.root i))
  add_mem' {ν₁ ν₂} h₁ h₂ i := by rw [map_add, h₁ i, h₂ i, add_zero]
  smul_mem' c {ν} h i := by rw [map_smul, h i, smul_zero]

/-- Definitional unfolding of the carrier of `RootPairing.centralCoweightSubmodule`. -/
lemma centralCoweightSubmodule_def :
    (P.centralCoweightSubmodule : Set N) = {ν : N | P.IsCentralCoweight ν} := rfl

@[simp, grind =]
lemma mem_centralCoweightSubmodule_iff (ν : N) :
    ν ∈ P.centralCoweightSubmodule ↔ P.IsCentralCoweight ν := Iff.rfl

/-- Relative to a base `b : P.Base`, a coweight `ν : N` is central if and only if it pairs to `0`
with every simple root `i ∈ b.support`. -/
theorem isCentralCoweight_iff_forall_mem_support (b : P.Base) (ν : N) :
    P.IsCentralCoweight ν ↔ ∀ i ∈ b.support, P.toLinearMap (P.root i) ν = 0 := by
  constructor
  · exact fun hν i _ ↦ hν i
  · intro hsupp i
    have hcone : ∀ u ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι)),
        P.toLinearMap u ν = 0 := fun u hu ↦
      AddSubmonoid.closure_induction
        (by rintro _ ⟨j, hj, rfl⟩; exact hsupp j hj)
        (by rw [map_zero, LinearMap.zero_apply])
        (fun x y _ _ hx hy ↦ by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
        hu
    rcases b.root_mem_or_neg_mem i with hpos | hneg
    · exact hcone (P.root i) hpos
    · have h0 := hcone (-P.root i) hneg
      rwa [map_neg, LinearMap.neg_apply, neg_eq_zero] at h0

/-- Over a characteristic-zero ring `R` equipped with a base `b : P.Base`, a coweight `ν : N` is
central if and only if it pairs to `0` with every positive root `i ∈ TauCeti.posRoots P b`. -/
theorem isCentralCoweight_iff_forall_mem_posRoots [CharZero R] (b : P.Base) (ν : N) :
    P.IsCentralCoweight ν ↔ ∀ i ∈ TauCeti.posRoots P b, P.toLinearMap (P.root i) ν = 0 := by
  rw [P.isCentralCoweight_iff_forall_mem_support b]
  refine ⟨fun hsupp i hi ↦ ?_, fun hpos i hi ↦
    hpos i (TauCeti.support_subset_posRoots P b hi)⟩
  exact (P.isCentralCoweight_iff_forall_mem_support b ν).mpr hsupp i

/-- A weight `χ : M` is **central-orthogonal** for `P` if `⟨χ, ν⟩ = 0` for every central coweight
`ν : N`. -/
def IsCentralOrthogonalWeight (χ : M) : Prop :=
  ∀ ⦃ν : N⦄, P.IsCentralCoweight ν → P.toLinearMap χ ν = 0

@[simp, grind =]
lemma isCentralOrthogonalWeight_iff (χ : M) :
    P.IsCentralOrthogonalWeight χ ↔ ∀ ⦃ν : N⦄, P.IsCentralCoweight ν → P.toLinearMap χ ν = 0 :=
  Iff.rfl

/-- The `R`-submodule `M_orth(P) ≤ M` of central-orthogonal weights of `P`. -/
def centralOrthogonalWeightSubmodule : Submodule R M where
  carrier := {χ : M | P.IsCentralOrthogonalWeight χ}
  zero_mem' _ _ := by rw [map_zero, LinearMap.zero_apply]
  add_mem' {χ₁ χ₂} h₁ h₂ ν hν := by
    rw [map_add, LinearMap.add_apply, h₁ hν, h₂ hν, add_zero]
  smul_mem' c {χ} h ν hν := by
    rw [map_smul, LinearMap.smul_apply, h hν, smul_zero]

/-- Definitional unfolding of the carrier of `RootPairing.centralOrthogonalWeightSubmodule`. -/
lemma centralOrthogonalWeightSubmodule_def :
    (P.centralOrthogonalWeightSubmodule : Set M) = {χ : M | P.IsCentralOrthogonalWeight χ} := rfl

@[simp, grind =]
lemma mem_centralOrthogonalWeightSubmodule_iff (χ : M) :
    χ ∈ P.centralOrthogonalWeightSubmodule ↔ P.IsCentralOrthogonalWeight χ := Iff.rfl

/-- Every root `P.root i` is central-orthogonal. -/
theorem isCentralOrthogonalWeight_root (i : ι) :
    P.IsCentralOrthogonalWeight (P.root i) := fun _ hν ↦ hν i

/-- The `R`-submodule spanned by all roots of `P` is contained in
`P.centralOrthogonalWeightSubmodule`. -/
theorem span_root_le_centralOrthogonalWeightSubmodule :
    Submodule.span R (Set.range P.root) ≤ P.centralOrthogonalWeightSubmodule := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact P.isCentralOrthogonalWeight_root i

end CentralPreservingMorphisms

section CentralPreservingHom

/-- A **central-preserving root-pairing homomorphism** `f : CentralPreservingHom P₁ P₂` between
root pairings over a commutative ring `R` consists of an `R`-linear contravariant weight pullback
`weightPullback : M₂ →ₗ[R] M₁` and an `R`-linear covariant coweight pushforward
`coweightPush : N₁ →ₗ[R] N₂` that are adjoint under the root pairings and map central coweights of
`P₁` to central coweights of `P₂`. -/
@[ext]
structure CentralPreservingHom {ι₁ ι₂ R M₁ N₁ M₂ N₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    (P₁ : RootPairing ι₁ R M₁ N₁) (P₂ : RootPairing ι₂ R M₂ N₂) where
  /-- Contravariant `R`-linear weight pullback `M₂ →ₗ[R] M₁`. -/
  weightPullback : M₂ →ₗ[R] M₁
  /-- Covariant `R`-linear coweight pushforward `N₁ →ₗ[R] N₂`. -/
  coweightPush : N₁ →ₗ[R] N₂
  /-- Pairing adjointness `⟨f*(χ₂), ν₁⟩₁ = ⟨χ₂, f_*(ν₁)⟩₂`. -/
  adjoint_apply :
    ∀ (χ₂ : M₂) (ν₁ : N₁),
      P₁.toLinearMap (weightPullback χ₂) ν₁ = P₂.toLinearMap χ₂ (coweightPush ν₁)
  /-- Central coweights of `P₁` push forward to central coweights of `P₂`. -/
  map_central :
    ∀ ⦃ν₁ : N₁⦄, P₁.IsCentralCoweight ν₁ →
      ∀ i₂ : ι₂, P₂.toLinearMap (P₂.root i₂) (coweightPush ν₁) = 0

namespace CentralPreservingHom

section Basic

variable {ι₁ ι₂ ι₃ R M₁ N₁ M₂ N₂ M₃ N₃ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃] [Module R N₃]
  {P₁ : RootPairing ι₁ R M₁ N₁} {P₂ : RootPairing ι₂ R M₂ N₂} {P₃ : RootPairing ι₃ R M₃ N₃}

/-- A central-preserving root-pairing homomorphism pushes central coweights of `P₁` forward to
central coweights of `P₂`. -/
theorem isCentralCoweight_coweightPush (f : CentralPreservingHom P₁ P₂) {ν₁ : N₁}
    (hν₁ : P₁.IsCentralCoweight ν₁) :
    P₂.IsCentralCoweight (f.coweightPush ν₁) := f.map_central hν₁

/-- Pullback along a central-preserving root-pairing homomorphism preserves central-orthogonality
of weights. -/
theorem isCentralOrthogonalWeight_weightPullback (f : CentralPreservingHom P₁ P₂) {χ₂ : M₂}
    (hχ₂ : P₂.IsCentralOrthogonalWeight χ₂) :
    P₁.IsCentralOrthogonalWeight (f.weightPullback χ₂) := by
  intro ν₁ hν₁
  rw [f.adjoint_apply]
  exact hχ₂ (f.isCentralCoweight_coweightPush hν₁)

/-- Pulling back any root `P₂.root i₂` along `f : CentralPreservingHom P₁ P₂` yields a
central-orthogonal weight of `P₁`. -/
theorem isCentralOrthogonalWeight_weightPullback_root (f : CentralPreservingHom P₁ P₂) (i₂ : ι₂) :
    P₁.IsCentralOrthogonalWeight (f.weightPullback (P₂.root i₂)) :=
  f.isCentralOrthogonalWeight_weightPullback (P₂.isCentralOrthogonalWeight_root i₂)

variable (P₁) in
/-- Identity central-preserving root-pairing homomorphism on `P₁`. -/
def id : CentralPreservingHom P₁ P₁ where
  weightPullback := LinearMap.id
  coweightPush := LinearMap.id
  adjoint_apply _ _ := rfl
  map_central _ hν i := hν i

/-- Definitional unfolding of `RootPairing.CentralPreservingHom.id`. -/
lemma id_def :
    CentralPreservingHom.id P₁ =
      ⟨LinearMap.id, LinearMap.id, fun _ _ ↦ rfl, fun _ hν i ↦ hν i⟩ := rfl

@[simp, grind =]
lemma id_weightPullback : (CentralPreservingHom.id P₁).weightPullback = LinearMap.id := rfl

@[simp, grind =]
lemma id_coweightPush : (CentralPreservingHom.id P₁).coweightPush = LinearMap.id := rfl

/-- Composition `g.comp f : CentralPreservingHom P₁ P₃` of central-preserving root-pairing
homomorphisms `f : CentralPreservingHom P₁ P₂` and `g : CentralPreservingHom P₂ P₃`. -/
def comp (g : CentralPreservingHom P₂ P₃) (f : CentralPreservingHom P₁ P₂) :
    CentralPreservingHom P₁ P₃ where
  weightPullback := f.weightPullback.comp g.weightPullback
  coweightPush := g.coweightPush.comp f.coweightPush
  adjoint_apply χ₃ ν₁ := by
    simp only [LinearMap.comp_apply]
    rw [f.adjoint_apply, g.adjoint_apply]
  map_central _ hν₁ i₃ :=
    g.map_central (f.isCentralCoweight_coweightPush hν₁) i₃

/-- Definitional unfolding of `RootPairing.CentralPreservingHom.comp`. -/
lemma comp_def (g : CentralPreservingHom P₂ P₃) (f : CentralPreservingHom P₁ P₂) :
    g.comp f =
      ⟨f.weightPullback.comp g.weightPullback, g.coweightPush.comp f.coweightPush,
        (g.comp f).adjoint_apply, (g.comp f).map_central⟩ := rfl

@[simp, grind =]
lemma comp_weightPullback (g : CentralPreservingHom P₂ P₃) (f : CentralPreservingHom P₁ P₂) :
    (g.comp f).weightPullback = f.weightPullback.comp g.weightPullback := rfl

@[simp, grind =]
lemma comp_coweightPush (g : CentralPreservingHom P₂ P₃) (f : CentralPreservingHom P₁ P₂) :
    (g.comp f).coweightPush = g.coweightPush.comp f.coweightPush := rfl

@[simp, grind =] lemma comp_id (f : CentralPreservingHom P₁ P₂) : f.comp (.id P₁) = f := by
  ext <;> rfl

@[simp, grind =] lemma id_comp (f : CentralPreservingHom P₁ P₂) :
    (CentralPreservingHom.id P₂).comp f = f := by ext <;> rfl

/-- Associativity of composition of central-preserving root-pairing homomorphisms. -/
lemma comp_assoc {ι₄ M₄ N₄ : Type*} [AddCommGroup M₄] [Module R M₄]
    [AddCommGroup N₄] [Module R N₄] {P₄ : RootPairing ι₄ R M₄ N₄}
    (h : CentralPreservingHom P₃ P₄) (g : CentralPreservingHom P₂ P₃)
    (f : CentralPreservingHom P₁ P₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext <;> rfl

end Basic

end CentralPreservingHom

end CentralPreservingHom

noncomputable section GL2ToSL2Witnesses

private abbrev gl2Datum := TauCeti.SplitTorus.coordinateRootDatum (Fin 2)
private abbrev sl2Datum := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1

private def gl2ToSl2WeightPullback : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 2 →₀ ℤ) where
  toFun χ := χ 0 • TauCeti.SplitTorus.coordinateRoot 0 1
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [mul_smul]

private def gl2ToSl2CoweightPush : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) where
  toFun ν _ := ν 0 - ν 1
  map_add' x y := by ext i; fin_cases i; simp; ring
  map_smul' c x := by ext i; fin_cases i; simp [mul_sub]

/-- Concrete `[Nontrivial]` witnesses on `coordinateRootDatum (Fin 2)` (`GL₂`): the diagonal
coweight `(1, 1)` is nonzero and central while `(1, 0)` is not central, and the root `e₀ - e₁` is
nonzero and central-orthogonal while `e₀ + e₁` is not central-orthogonal. -/
theorem coordinateRootDatum_fin2_central_witnesses :
    let P_gl2 := TauCeti.SplitTorus.coordinateRootDatum (Fin 2)
    let ν_diag : Fin 2 → ℤ := fun _ ↦ 1
    let ν_noncent : Fin 2 → ℤ := ![1, 0]
    let α₀₁ : Fin 2 →₀ ℤ := TauCeti.SplitTorus.coordinateRoot 0 1
    let det_wt : Fin 2 →₀ ℤ := Finsupp.single 0 1 + Finsupp.single 1 1
    Nontrivial (Fin 2 →₀ ℤ) ∧ Nontrivial (Fin 2 → ℤ) ∧
      ν_diag ≠ 0 ∧ P_gl2.IsCentralCoweight ν_diag ∧ ¬P_gl2.IsCentralCoweight ν_noncent ∧
      α₀₁ ≠ 0 ∧ P_gl2.IsCentralOrthogonalWeight α₀₁ ∧ ¬P_gl2.IsCentralOrthogonalWeight det_wt := by
  set ν_diag : Fin 2 → ℤ := fun _ ↦ 1
  set ν_noncent : Fin 2 → ℤ := ![1, 0]
  set α₀₁ : Fin 2 →₀ ℤ := TauCeti.SplitTorus.coordinateRoot 0 1
  set det_wt : Fin 2 →₀ ℤ := Finsupp.single 0 1 + Finsupp.single 1 1
  set p₀₁ : TauCeti.SplitTorus.CoordinateRootIndex (Fin 2) := ⟨(0, 1), by decide⟩
  have hν_ne : ν_diag ≠ 0 := fun h ↦ absurd (congrFun h 0) (by decide)
  have hν_cent : gl2Datum.IsCentralCoweight ν_diag := by
    intro p
    rw [TauCeti.SplitTorus.coordinateRootDatum_toLinearMap,
      TauCeti.SplitTorus.coordinateRootDatum_root, TauCeti.SplitTorus.coordinateRoot_def]
    simp [TauCeti.SplitTorus.dotPairing_apply, ν_diag]
  have hν_not_cent : ¬gl2Datum.IsCentralCoweight ν_noncent := by
    intro h
    have hp := h p₀₁
    rw [TauCeti.SplitTorus.coordinateRootDatum_toLinearMap,
      TauCeti.SplitTorus.coordinateRootDatum_root, TauCeti.SplitTorus.coordinateRoot_def] at hp
    simp [TauCeti.SplitTorus.dotPairing_apply, p₀₁, ν_noncent] at hp
  have hα_ne : α₀₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℤ ↦ f 0) h; simp [α₀₁] at h0
  have hα_orth : gl2Datum.IsCentralOrthogonalWeight α₀₁ := by
    rw [show α₀₁ = gl2Datum.root p₀₁ from (TauCeti.SplitTorus.coordinateRootDatum_root p₀₁).symm]
    exact gl2Datum.isCentralOrthogonalWeight_root p₀₁
  have hdet_not_orth : ¬gl2Datum.IsCentralOrthogonalWeight det_wt := fun horth ↦ by
    have hval := horth hν_cent
    rw [TauCeti.SplitTorus.coordinateRootDatum_toLinearMap] at hval
    simp [TauCeti.SplitTorus.dotPairing_apply, det_wt, ν_diag] at hval
  exact ⟨inferInstance, inferInstance, hν_ne, hν_cent, hν_not_cent,
    hα_ne, hα_orth, hdet_not_orth⟩

/-- Concrete `[Nontrivial]` witness of a nonzero `CentralPreservingHom` from
`coordinateRootDatum (Fin 2)` (`GL₂`) to `typeASimplyConnectedRootDatum 1` (`SL₂`) given by
`χ ↦ χ 0 • (e₀ - e₁)` and `ν ↦ (fun _ ↦ ν 0 - ν 1)`. -/
theorem exists_nontrivial_centralPreservingHom_gl2_to_sl2 :
    let P_gl2 := TauCeti.SplitTorus.coordinateRootDatum (Fin 2)
    let P_sl2 := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
    Nontrivial (Fin 2 →₀ ℤ) ∧ Nontrivial (Fin 1 → ℤ) ∧
      ∃ f : CentralPreservingHom P_gl2 P_sl2, f.weightPullback ≠ 0 ∧ f.coweightPush ≠ 0 := by
  let p₀₁ : TauCeti.SplitTorus.CoordinateRootIndex (Fin 2) := ⟨(0, 1), by decide⟩
  let f : CentralPreservingHom gl2Datum sl2Datum :=
    { weightPullback := gl2ToSl2WeightPullback
      coweightPush := gl2ToSl2CoweightPush
      adjoint_apply := fun χ ν ↦ by
        rw [TauCeti.SplitTorus.coordinateRootDatum_toLinearMap,
          TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum]
        change TauCeti.SplitTorus.dotPairing
            (χ 0 • TauCeti.SplitTorus.coordinateRoot 0 1) ν =
          χ ⬝ᵥ fun _ ↦ ν 0 - ν 1
        rw [map_smul, LinearMap.smul_apply, TauCeti.SplitTorus.coordinateRoot_def]
        simp [TauCeti.SplitTorus.dotPairing_apply, dotProduct, mul_sub]
      map_central := fun ν hν i ↦ by
        have hp := hν p₀₁
        rw [TauCeti.SplitTorus.coordinateRootDatum_toLinearMap,
          TauCeti.SplitTorus.coordinateRootDatum_root, TauCeti.SplitTorus.coordinateRoot_def] at hp
        simp only [map_sub, LinearMap.sub_apply, TauCeti.SplitTorus.dotPairing_apply,
          Finsupp.sum_single_index, zero_mul, one_mul] at hp
        have hzero : gl2ToSl2CoweightPush ν = 0 := by ext k; fin_cases k; exact hp
        rw [hzero, map_zero] }
  refine ⟨inferInstance, inferInstance, f, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hval := congrArg (fun (g : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 2 →₀ ℤ)) ↦ g (fun _ ↦ 1) 0) h0
    simp [f, gl2ToSl2WeightPullback] at hval
  · have hval := congrArg (fun (g : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ)) ↦ g ![1, 0] 0) h0
    simp [f, gl2ToSl2CoweightPush] at hval

end GL2ToSL2Witnesses

end RootPairing
