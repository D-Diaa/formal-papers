module

public import PaperLib.GroupTheory.Finite.Crown.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
public import PaperLib.GroupTheory.Index.NormalCore

import PaperLib.GroupTheory.Finite.Crown.LinearSemidirect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Ore's Theorem, Maximal-Subgroup Conjugacy, and Counting Bound Predicates

Structural theory of core-free maximal subgroups in finite solvable groups (Doerk–Hawkes A.15.6),
Ore's conjugacy theorem (Doerk–Hawkes A.16.1), the product factorization theorem for non-conjugate
maximal subgroups (Doerk–Hawkes A.16.2), maximal-subgroup conjugacy classes
`Group.MaximalSubgroupConjClasses` with canonical bound under standard Lean axioms predicates
(Wall's bound, relative
Wall bounds, and Aschbacher–Guralnick bounds), and authentic `[Nontrivial]` witnesses on
`Equiv.Perm (Fin 3)`, `Multiplicative (ZMod 2)`, and `alternatingGroup (Fin 5)`.

## Main declarations

- **Normal cores & quotients**: `Subgroup.isCoatom_map_mulEquiv`,
  `Subgroup.isCoatom_conjAct_smul_iff`, `Subgroup.normalCore_conjAct_smul`,
  `Subgroup.isCoatom_map_mk'_of_le`, `Subgroup.normalCore_map_mk'_of_le`,
  `Subgroup.normalCore_map_mk'_eq_bot`, `Subgroup.conjAct_smul_eq_of_map_mk'`.
- **Coset action bridge (A.15.6)**: `Subgroup.stabilizer_quotient_mk_one`,
  `Subgroup.nontrivial_quotient_of_ne_top`, `Subgroup.faithfulSMul_quotient_iff_normalCore_eq_bot`,
  `Subgroup.isPreprimitive_quotient_iff_isCoatom`,
  `Subgroup.isMinimalNormal_socle_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.eq_socle_of_isMinimalNormal_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.exists_elementaryAbelian_socle_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.isMulCommutative_socle_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.centralizer_socle_eq_self_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.isComplement'_socle_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.center_eq_bot_of_isCoatom_of_normalCore_eq_bot_of_ne_bot`,
  `Subgroup.faithfulSMul_additive_socle_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.isIrreducibleGModule_additive_socle_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.primitive_coreFree_structure_of_isSolvable`.
- **Ore's theorem (A.16.1)**:
  `Subgroup.exists_socle_conjAct_smul_eq_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.existsUnique_socle_conjAct_smul_eq_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.exists_conjAct_smul_eq_of_isCoatom_of_normalCore_eq_bot`,
  `Subgroup.exists_conjAct_smul_eq_of_normalCore_eq`,
  `Subgroup.normalCore_eq_iff_exists_conjAct_smul_eq`.
- **Non-conjugate product (A.16.2)**:
  `Subgroup.mul_eq_univ_of_isCoatom_of_normalCore_ne`,
  `Subgroup.mul_eq_univ_of_isCoatom_of_not_conj`, `Subgroup.forall_conjAct_mul_eq_univ_of_not_conj`.
- **Conjugacy classes & bounds**: `Group.maximalSubgroupConjSetoid`,
  `Group.MaximalSubgroupConjClasses` (`.mk`, `.toNormalCore`,
  `.toNormalCore_injective_of_isSolvable`, `.natCard_le_normalSubgroup_of_isSolvable`),
  `Group.SatisfiesWallBound`, `Group.SatisfiesRelativeWallBound`,
  `Group.SatisfiesStrongRelativeWallBound`, `Group.SatisfiesAschbacherGuralnickBound`,
  `Group.SatisfiesStrictAschbacherGuralnickBound`, and `MulEquiv` invariance.
- **Witnesses**: `Subgroup.ore_and_product_witness_perm_fin_three`,
  `Group.bounds_witness_perm_fin_three`,
  `Subgroup.not_existsUnique_socle_conjAct_smul_multiplicative_zmod_two`,
  `Subgroup.ore_not_solvable_counterexample_alternatingGroup_fin_five`.
-/

@[expose] public section

open scoped Pointwise IsMulCommutative Nat

/-! ### Normal cores under conjugation and quotients -/

namespace Subgroup

section ConjugationAndQuotient
variable {G : Type*} [Group G]

private lemma map_conj_eq_conjAct_smul (g : G) (H : Subgroup G) :
    H.map (MulAut.conj g : G →* G) = ConjAct.toConjAct g • H := by
  ext x
  rw [← MulEquiv.toMonoidHom_eq_coe, mem_map_equiv, mem_conjAct_smul_iff, MulAut.conj_symm_apply]

private lemma card_conjAct_smul (g : G) (H : Subgroup G) :
    Nat.card (ConjAct.toConjAct g • H : Subgroup G) = Nat.card H := by
  rw [← map_conj_eq_conjAct_smul]; exact card_map_of_injective (MulAut.conj g).injective

/-- Group isomorphisms preserve maximal subgroups (`IsCoatom`). -/
theorem isCoatom_map_mulEquiv {H : Type*} [Group H] (e : G ≃* H) {M : Subgroup G}
    (hM : IsCoatom M) : IsCoatom (M.map e.toMonoidHom) := by
  refine ⟨fun htop ↦ hM.1 ?_, fun K hlt ↦ ?_⟩
  · have h := congrArg (comap e.toMonoidHom) htop
    rwa [comap_map_eq_self_of_injective e.injective, comap_top] at h
  · have hMlt : M < K.comap e.toMonoidHom :=
      lt_of_le_of_ne (fun _ hx ↦ hlt.le (mem_map_of_mem _ hx)) fun heq ↦ hlt.ne <| by
        have h := congrArg (map e.toMonoidHom) heq
        rwa [map_comap_eq_self_of_surjective e.surjective] at h
    have h := congrArg (map e.toMonoidHom) (hM.2 _ hMlt)
    rwa [map_comap_eq_self_of_surjective e.surjective, map_top_of_surjective _ e.surjective] at h

/-- Conjugation preserves maximality (`IsCoatom`) of subgroups. -/
@[simp]
theorem isCoatom_conjAct_smul_iff (g : G) (M : Subgroup G) :
    IsCoatom (ConjAct.toConjAct g • M) ↔ IsCoatom M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := isCoatom_map_mulEquiv (MulAut.conj g⁻¹) h
    rwa [MulEquiv.toMonoidHom_eq_coe, map_conj_eq_conjAct_smul, ← mul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul] at h'
  · have h' := isCoatom_map_mulEquiv (MulAut.conj g) h
    rwa [MulEquiv.toMonoidHom_eq_coe, map_conj_eq_conjAct_smul] at h'

/-- Conjugate subgroups have the same normal core in `G`. -/
@[simp, grind =]
theorem normalCore_conjAct_smul (g : G) (M : Subgroup G) :
    (ConjAct.toConjAct g • M).normalCore = M.normalCore := by
  have hle (a : G) (K : Subgroup G) : K.normalCore ≤ (ConjAct.toConjAct a • K).normalCore :=
    normal_le_normalCore.mpr fun x hx ↦ mem_conjAct_smul_iff.mpr <|
      K.normalCore_le (by simpa [mul_assoc] using K.normalCore_normal.conj_mem x hx a⁻¹)
  refine le_antisymm ?_ (hle g M)
  simpa [← mul_smul] using hle g⁻¹ (ConjAct.toConjAct g • M)

/-- The image of a maximal subgroup `M` containing a normal subgroup `N` in `G ⧸ N` is maximal. -/
theorem isCoatom_map_mk'_of_le {N M : Subgroup G} [N.Normal] (hNM : N ≤ M) (hM : IsCoatom M) :
    IsCoatom (M.map (QuotientGroup.mk' N)) := by
  have hsurj := QuotientGroup.mk'_surjective N
  have hcomap : (M.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = M := by
    rw [comap_map_eq_self]; rwa [QuotientGroup.ker_mk']
  refine ⟨fun htop ↦ hM.1 (by rw [← hcomap, htop, comap_top]), fun K hlt ↦ ?_⟩
  have hMlt : M < K.comap (QuotientGroup.mk' N) :=
    lt_of_le_of_ne (by rw [← hcomap]; exact comap_mono hlt.le) fun heq ↦ hlt.ne <| by
      simpa [map_comap_eq_self_of_surjective hsurj] using congrArg (map (QuotientGroup.mk' N)) heq
  simpa [map_comap_eq_self_of_surjective hsurj, map_top_of_surjective _ hsurj] using
    congrArg (map (QuotientGroup.mk' N)) (hM.2 _ hMlt)

/-- For `N ◁ G` with `N ≤ M`, the normal core of `M / N` in `G / N` is `M.normalCore / N`. -/
theorem normalCore_map_mk'_of_le {N M : Subgroup G} [N.Normal] (hNM : N ≤ M) :
    (M.map (QuotientGroup.mk' N)).normalCore = M.normalCore.map (QuotientGroup.mk' N) := by
  have _ : (M.normalCore.map (QuotientGroup.mk' N)).Normal :=
    Normal.map M.normalCore_normal (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  refine le_antisymm ?_ (normal_le_normalCore.mpr (map_mono M.normalCore_le))
  have hle : (M.map (QuotientGroup.mk' N)).normalCore.comap (QuotientGroup.mk' N) ≤ M.normalCore :=
    normal_le_normalCore.mpr <|
      (comap_mono (normalCore_le _)).trans (by rw [comap_map_eq_self]; rwa [QuotientGroup.ker_mk'])
  rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)
    (M.map (QuotientGroup.mk' N)).normalCore]
  exact map_mono hle

/-- The image of any subgroup `M` in `G ⧸ M.normalCore` is core-free. -/
@[simp]
theorem normalCore_map_mk'_eq_bot (M : Subgroup G) :
    (M.map (QuotientGroup.mk' M.normalCore)).normalCore = ⊥ := by
  rw [normalCore_map_mk'_of_le M.normalCore_le]
  exact eq_bot_iff.mpr fun _ ⟨x, hx, hxq⟩ ↦ by
    rw [← hxq, mem_bot]; exact (QuotientGroup.eq_one_iff x).mpr hx

/-- Conjugacy of subgroups containing a normal subgroup `N` lifts from `G ⧸ N` back to `G`. -/
theorem conjAct_smul_eq_of_map_mk' {N M₁ M₂ : Subgroup G} [N.Normal] (hN₁ : N ≤ M₁)
    (hN₂ : N ≤ M₂) {g : G}
    (hconj : ConjAct.toConjAct (QuotientGroup.mk' N g) • M₁.map (QuotientGroup.mk' N) =
      M₂.map (QuotientGroup.mk' N)) :
    ConjAct.toConjAct g • M₁ = M₂ := by
  have hmap : (ConjAct.toConjAct g • M₁).map (QuotientGroup.mk' N) =
      M₂.map (QuotientGroup.mk' N) := by
    rw [← hconj]; ext q; simp only [mem_map, mem_conjAct_smul_iff]
    exact ⟨fun ⟨x, hx, hxq⟩ ↦ ⟨g⁻¹ * x * g, hx, by simp [← hxq, map_mul, map_inv, mul_assoc]⟩,
      fun ⟨y, hy, hyq⟩ ↦ ⟨g * y * g⁻¹, by simpa [mul_assoc] using hy, by
        rw [map_mul, map_mul, map_inv, hyq]; group⟩⟩
  have hNconj : N ≤ ConjAct.toConjAct g • M₁ := fun n hn ↦ mem_conjAct_smul_iff.mpr <|
    hN₁ (by simpa [mul_assoc] using ‹N.Normal›.conj_mem n hn g⁻¹)
  have hc := congrArg (comap (QuotientGroup.mk' N)) hmap
  rwa [comap_map_eq_self (by rwa [QuotientGroup.ker_mk']),
    comap_map_eq_self (by rwa [QuotientGroup.ker_mk'])] at hc

end ConjugationAndQuotient

/-! ### Coset action bridge for core-free maximal subgroups (Doerk–Hawkes A.15.6) -/

section CoreFreeMaximalAction
variable {G : Type*} [Group G]

/-- The point stabilizer of the identity coset `QuotientGroup.mk (1 : G)` equals `M`. -/
theorem stabilizer_quotient_mk_one (M : Subgroup G) :
    MulAction.stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ M) = M := by
  ext g; change (QuotientGroup.mk (g * 1) : G ⧸ M) = QuotientGroup.mk (1 : G) ↔ g ∈ M
  rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]

/-- If `M ≠ ⊤`, the left coset space `G ⧸ M` is nontrivial. -/
theorem nontrivial_quotient_of_ne_top {M : Subgroup G} (hM : M ≠ ⊤) : Nontrivial (G ⧸ M) := by
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ M := by
    by_contra hall; push Not at hall; exact hM (eq_top_iff.mpr fun g _ ↦ hall g)
  exact ⟨(QuotientGroup.mk g : G ⧸ M), QuotientGroup.mk (1 : G), fun h ↦
    hg (by rw [QuotientGroup.eq, mul_one, inv_mem_iff] at h; exact h)⟩

/-- Left multiplication of `G` on `G ⧸ M` is faithful if and only if `M` is core-free. -/
theorem faithfulSMul_quotient_iff_normalCore_eq_bot (M : Subgroup G) :
    FaithfulSMul G (G ⧸ M) ↔ M.normalCore = ⊥ := by
  rw [M.normalCore_eq_ker, MonoidHom.ker_eq_bot_iff]
  exact ⟨fun h a b hab ↦ eq_of_smul_eq_smul (α := G ⧸ M) fun q ↦ by
      simpa using Equiv.Perm.ext_iff.mp hab q,
    fun hinj ↦ ⟨fun {a b} h ↦ hinj (Equiv.Perm.ext fun q ↦ h q)⟩⟩

/-- For proper `M ≠ ⊤`, left multiplication of `G` on `G ⧸ M` is primitive iff `IsCoatom M`. -/
theorem isPreprimitive_quotient_iff_isCoatom {M : Subgroup G} (hM : M ≠ ⊤) :
    MulAction.IsPreprimitive G (G ⧸ M) ↔ IsCoatom M := by
  have : Nontrivial (G ⧸ M) := nontrivial_quotient_of_ne_top hM
  rw [MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer G
    (QuotientGroup.mk (1 : G) : G ⧸ M), stabilizer_quotient_mk_one]
  exact and_iff_right inferInstance

section FiniteSolvableCoreFree
variable [Finite G] [Group.IsSolvable G] {M : Subgroup G}

private lemma coreFree_galois_aux (hM : IsCoatom M) (hcore : M.normalCore = ⊥) :
    PaperLib.Subgroup.IsMinimalNormal (socle G) ∧
      (∀ N : Subgroup G, PaperLib.Subgroup.IsMinimalNormal N → N = socle G) ∧
      MulAction.IsRegular (socle G) (G ⧸ M) ∧
      (∃ (p d : ℕ), p.Prime ∧ 1 ≤ d ∧ Nonempty (socle G ≃* (Fin d → Multiplicative (ZMod p))) ∧
        Nat.card (socle G) = p ^ d ∧ Nat.card (G ⧸ M) = p ^ d) ∧
      centralizer (socle G : Set G) = socle G ∧ socle G ⊔ M = ⊤ ∧ socle G ⊓ M = ⊥ := by
  have : Nontrivial (G ⧸ M) := nontrivial_quotient_of_ne_top hM.1
  have : FaithfulSMul G (G ⧸ M) := (faithfulSMul_quotient_iff_normalCore_eq_bot M).mpr hcore
  have : MulAction.IsPreprimitive G (G ⧸ M) := (isPreprimitive_quotient_iff_isCoatom hM.1).mpr hM
  have hg := MulAction.galois_affine_socle_of_isSolvable (G := G) (Ω := G ⧸ M)
    (QuotientGroup.mk (1 : G))
  rw [stabilizer_quotient_mk_one] at hg
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1⟩

/-- If finite solvable `G` has a core-free maximal subgroup `M`, `socle G` is minimal normal. -/
theorem isMinimalNormal_socle_of_isCoatom_of_normalCore_eq_bot (hM : IsCoatom M)
    (hcore : M.normalCore = ⊥) : PaperLib.Subgroup.IsMinimalNormal (socle G) :=
  (coreFree_galois_aux hM hcore).1

/-- If finite solvable `G` has a core-free maximal subgroup `M`, `socle G` is the unique minimal
normal subgroup of `G`. -/
theorem eq_socle_of_isMinimalNormal_of_isCoatom_of_normalCore_eq_bot (hM : IsCoatom M)
    (hcore : M.normalCore = ⊥) {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    N = socle G :=
  (coreFree_galois_aux hM hcore).2.1 N hN

/-- If finite solvable `G` has a core-free maximal subgroup `M`, `socle G` is an elementary abelian
`p`-group of order `p ^ d = M.index` for some prime `p` and `d ≥ 1`. -/
theorem exists_elementaryAbelian_socle_of_isCoatom_of_normalCore_eq_bot (hM : IsCoatom M)
    (hcore : M.normalCore = ⊥) :
    ∃ (p d : ℕ), p.Prime ∧ 1 ≤ d ∧ Nonempty (socle G ≃* (Fin d → Multiplicative (ZMod p))) ∧
      Nat.card (socle G) = p ^ d ∧ M.index = p ^ d := (coreFree_galois_aux hM hcore).2.2.2.1

/-- If finite solvable `G` has a core-free maximal subgroup `M`, `socle G` is abelian. -/
theorem isMulCommutative_socle_of_isCoatom_of_normalCore_eq_bot (hM : IsCoatom M)
    (hcore : M.normalCore = ⊥) : IsMulCommutative (socle G) :=
  let ⟨_, _, _, _, ⟨e⟩, _, _⟩ :=
    exists_elementaryAbelian_socle_of_isCoatom_of_normalCore_eq_bot hM hcore
  .of_comm fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])

/-- If finite solvable `G` has a core-free maximal subgroup `M`, `socle G` is self-centralizing. -/
theorem centralizer_socle_eq_self_of_isCoatom_of_normalCore_eq_bot (hM : IsCoatom M)
    (hcore : M.normalCore = ⊥) : centralizer (socle G : Set G) = socle G :=
  (coreFree_galois_aux hM hcore).2.2.2.2.1

/-- In finite solvable `G`, `socle G` complements every core-free maximal subgroup `M`. -/
theorem isComplement'_socle_of_isCoatom_of_normalCore_eq_bot (hM : IsCoatom M)
    (hcore : M.normalCore = ⊥) : (socle G).IsComplement' M := by
  simpa [stabilizer_quotient_mk_one] using
    (coreFree_galois_aux hM hcore).2.2.1.isComplement'_stabilizer (QuotientGroup.mk (1 : G))

/-- If finite solvable `G` has a nontrivial core-free maximal subgroup `M ≠ ⊥`, `center G = ⊥`. -/
theorem center_eq_bot_of_isCoatom_of_normalCore_eq_bot_of_ne_bot (hM : IsCoatom M)
    (hcore : M.normalCore = ⊥) (hne : M ≠ ⊥) : center G = ⊥ := by
  have hmin := isMinimalNormal_socle_of_isCoatom_of_normalCore_eq_bot hM hcore
  have hcent := centralizer_socle_eq_self_of_isCoatom_of_normalCore_eq_bot hM hcore
  have hle : center G ≤ socle G := hcent ▸ fun z hz ↦
    mem_centralizer_iff.mpr fun s _ ↦ mem_center_iff.mp hz s
  rcases hmin.eq_bot_or_eq_self inferInstance hle with hbot | htop
  · exact hbot
  · exfalso
    have hsoc_top : socle G = ⊤ := hcent.symm.trans <| eq_top_iff.mpr fun g _ ↦
      mem_centralizer_iff.mpr fun s hs ↦ (mem_center_iff.mp (htop.symm ▸ hs) g).symm
    have hinf := (coreFree_galois_aux hM hcore).2.2.2.2.2.2
    rw [hsoc_top, top_inf_eq] at hinf; exact hne hinf

/-- A core-free maximal subgroup `M` of finite solvable `G` acts faithfully by conjugation on
`Additive (socle G)`. -/
theorem faithfulSMul_additive_socle_of_isCoatom_of_normalCore_eq_bot (hM : IsCoatom M)
    (hcore : M.normalCore = ⊥) :
    let _ := (socle G).conjugationAction
    FaithfulSMul M (Additive (socle G)) := by
  let _ := (socle G).conjugationAction
  have hcent := centralizer_socle_eq_self_of_isCoatom_of_normalCore_eq_bot hM hcore
  have hinf := (coreFree_galois_aux hM hcore).2.2.2.2.2.2
  refine ⟨fun {m₁ m₂} hEq ↦ ?_⟩
  have hmem_cent : ((m₂⁻¹ * m₁ : M) : G) ∈ centralizer (socle G : Set G) := by
    rw [mem_centralizer_iff]; intro s hs
    have hval : (((m₁ : G) • (⟨s, hs⟩ : socle G) : socle G) : G) =
        ((m₂ : G) • (⟨s, hs⟩ : socle G) : socle G) :=
      congrArg Subtype.val (congrArg Additive.toMul (hEq (Additive.ofMul ⟨s, hs⟩)))
    rw [coe_conjugationAction_smul, coe_conjugationAction_smul] at hval
    calc s * ((m₂ : G)⁻¹ * (m₁ : G))
        = (m₂ : G)⁻¹ * ((m₂ : G) * s * (m₂ : G)⁻¹) * (m₁ : G) := by group
      _ = (m₂ : G)⁻¹ * ((m₁ : G) * s * (m₁ : G)⁻¹) * (m₁ : G) := by rw [← hval]
      _ = (m₂ : G)⁻¹ * (m₁ : G) * s := by group
  have hmem_inf : ((m₂⁻¹ * m₁ : M) : G) ∈ socle G ⊓ M := ⟨hcent ▸ hmem_cent, (m₂⁻¹ * m₁).2⟩
  rw [hinf, mem_bot] at hmem_inf; exact (inv_mul_eq_one.mp (Subtype.ext hmem_inf)).symm

/-- `Additive (socle G)` is an irreducible `M`-module under conjugation for any core-free maximal
subgroup `M` of finite solvable `G`. -/
theorem isIrreducibleGModule_additive_socle_of_isCoatom_of_normalCore_eq_bot (hM : IsCoatom M)
    (hcore : M.normalCore = ⊥) :
    let _ := (socle G).conjugationAction
    have _ : IsMulCommutative (socle G) :=
      isMulCommutative_socle_of_isCoatom_of_normalCore_eq_bot hM hcore
    Group.IsIrreducibleGModule M (Additive (socle G)) := by
  let _ := (socle G).conjugationAction
  have _ := isMulCommutative_socle_of_isCoatom_of_normalCore_eq_bot hM hcore
  have hG_irr :=
    (isMinimalNormal_socle_of_isCoatom_of_normalCore_eq_bot hM hcore).isIrreducibleGModule
  have hcomp := isComplement'_socle_of_isCoatom_of_normalCore_eq_bot hM hcore
  refine ⟨hG_irr.1, fun W hW ↦ hG_irr.2 W fun g w hw ↦ ?_⟩
  obtain ⟨⟨v, m⟩, rfl⟩ := hcomp.surjective g
  have hv_triv : (v : G) • ((m : G) • w) = (m : G) • w :=
    Additive.toMul.injective (conjugationAction_coe_smul v _)
  rw [mul_smul, hv_triv]; exact hW m w hw

/-- **Doerk–Hawkes Theorem A.15.6**: structural characterization of a finite solvable group `G`
possessing a core-free maximal subgroup `M`. -/
theorem primitive_coreFree_structure_of_isSolvable (hM : IsCoatom M) (hcore : M.normalCore = ⊥) :
    let _ := (socle G).conjugationAction
    have _ : IsMulCommutative (socle G) :=
      isMulCommutative_socle_of_isCoatom_of_normalCore_eq_bot hM hcore
    PaperLib.Subgroup.IsMinimalNormal (socle G) ∧
      (∀ N : Subgroup G, PaperLib.Subgroup.IsMinimalNormal N → N = socle G) ∧
      (∃ (p d : ℕ), p.Prime ∧ 1 ≤ d ∧ Nonempty (socle G ≃* (Fin d → Multiplicative (ZMod p))) ∧
        Nat.card (socle G) = p ^ d ∧ M.index = p ^ d) ∧
      centralizer (socle G : Set G) = socle G ∧ (socle G).IsComplement' M ∧
      FaithfulSMul M (Additive (socle G)) ∧ Group.IsIrreducibleGModule M (Additive (socle G)) :=
  ⟨isMinimalNormal_socle_of_isCoatom_of_normalCore_eq_bot hM hcore,
    fun _ hN ↦ eq_socle_of_isMinimalNormal_of_isCoatom_of_normalCore_eq_bot hM hcore hN,
    exists_elementaryAbelian_socle_of_isCoatom_of_normalCore_eq_bot hM hcore,
    centralizer_socle_eq_self_of_isCoatom_of_normalCore_eq_bot hM hcore,
    isComplement'_socle_of_isCoatom_of_normalCore_eq_bot hM hcore,
    faithfulSMul_additive_socle_of_isCoatom_of_normalCore_eq_bot hM hcore,
    isIrreducibleGModule_additive_socle_of_isCoatom_of_normalCore_eq_bot hM hcore⟩

end FiniteSolvableCoreFree
end CoreFreeMaximalAction

/-! ### Ore's theorem (Doerk–Hawkes Theorem A.16.1) -/

section OreTheorem
variable {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {M₁ M₂ : Subgroup G}

/-- **Core-free Ore's theorem (existence in `socle G`)**: any two core-free maximal subgroups of a
finite solvable group `G` are conjugate by an element of `socle G`. -/
theorem exists_socle_conjAct_smul_eq_of_isCoatom_of_normalCore_eq_bot (hM₁ : IsCoatom M₁)
    (hM₂ : IsCoatom M₂) (hcore₁ : M₁.normalCore = ⊥) (hcore₂ : M₂.normalCore = ⊥) :
    ∃ v : socle G, ConjAct.toConjAct (v : G) • M₁ = M₂ := by
  by_cases hbot : M₁ = ⊥
  · have hM₂bot : M₂ = ⊥ := by
      by_contra hne; exact hM₂.1 (hM₁.2 M₂ (hbot ▸ bot_lt_iff_ne_bot.mpr hne))
    exact ⟨1, by rw [hbot, hM₂bot, Subgroup.coe_one, map_one, one_smul]⟩
  · let _ := (socle G).conjugationAction
    have _ := isMulCommutative_socle_of_isCoatom_of_normalCore_eq_bot hM₁ hcore₁
    have _ : Nontrivial M₁ := (nontrivial_iff_ne_bot M₁).mpr hbot
    have _ := faithfulSMul_additive_socle_of_isCoatom_of_normalCore_eq_bot hM₁ hcore₁
    have hirr := isIrreducibleGModule_additive_socle_of_isCoatom_of_normalCore_eq_bot hM₁ hcore₁
    have hcomp₂ := isComplement'_socle_of_isCoatom_of_normalCore_eq_bot hM₂ hcore₂
    let δ : M₁ → Additive (socle G) := fun m ↦ Additive.ofMul (hcomp₂.crossedProjection m)
    have hδ_coc : groupCohomology.IsCocycle₁ δ := fun a b ↦
      congrArg Additive.ofMul (hcomp₂.isMulCocycle₁_crossedProjection a b)
    obtain ⟨v₀, hv₀⟩ := hirr.exists_smul_sub_eq_of_isCocycle₁_of_isSolvable hδ_coc
    let a : socle G := v₀.toMul
    refine ⟨a⁻¹, ?_⟩
    have hle : ConjAct.toConjAct ((a⁻¹ : socle G) : G) • M₁ ≤ M₂ := by
      intro x hx; rw [mem_conjAct_smul_iff] at hx
      let m : M₁ := ⟨((a⁻¹ : socle G) : G)⁻¹ * x * ((a⁻¹ : socle G) : G), hx⟩
      have hx_eq : x = (a⁻¹ : socle G) * (m : G) * (a : G) := by
        simp only [m, InvMemClass.coe_inv, inv_inv]; group
      rw [← hcomp₂.crossedProjection_eq_one_iff, hx_eq, mul_assoc,
        hcomp₂.isMulCocycle₁_crossedProjection ((a⁻¹ : socle G) : G) ((m : G) * (a : G)),
        hcomp₂.isMulCocycle₁_crossedProjection (m : G) (a : G),
        hcomp₂.crossedProjection_coe a⁻¹, hcomp₂.crossedProjection_coe a,
        conjugationAction_coe_smul]
      have hpm : hcomp₂.crossedProjection m = a * ((m : G) • a)⁻¹ :=
        (congrArg Additive.toMul (hv₀ m)).trans
          (by rw [sub_eq_add_neg, toMul_add, toMul_neg]; rfl)
      rw [hpm, mul_comm' a ((m : G) • a)⁻¹, mul_inv_cancel_left, mul_inv_cancel]
    have hcoat := (isCoatom_conjAct_smul_iff ((a⁻¹ : socle G) : G) M₁).mpr hM₁
    exact (eq_or_lt_of_le hle).resolve_right fun hlt ↦ hM₂.1 (hcoat.2 M₂ hlt)

/-- **Core-free Ore's theorem (unique conjugator in `socle G`)**: in finite solvable `G`, any two
nontrivial core-free maximal subgroups `M₁, M₂` (`M₁ ≠ ⊥`) are conjugate by a **unique** element
of `socle G`. Sharp: `M₁ = ⊥` fails in `Multiplicative (ZMod 2)`. -/
theorem existsUnique_socle_conjAct_smul_eq_of_isCoatom_of_normalCore_eq_bot (hM₁ : IsCoatom M₁)
    (hM₂ : IsCoatom M₂) (hcore₁ : M₁.normalCore = ⊥) (hcore₂ : M₂.normalCore = ⊥)
    (hne : M₁ ≠ ⊥) : ∃! v : socle G, ConjAct.toConjAct (v : G) • M₁ = M₂ := by
  have _ := isMulCommutative_socle_of_isCoatom_of_normalCore_eq_bot hM₁ hcore₁
  have hcomp₁ := isComplement'_socle_of_isCoatom_of_normalCore_eq_bot hM₁ hcore₁
  have hZ := center_eq_bot_of_isCoatom_of_normalCore_eq_bot_of_ne_bot hM₁ hcore₁ hne
  obtain ⟨v, hv⟩ := exists_socle_conjAct_smul_eq_of_isCoatom_of_normalCore_eq_bot
    hM₁ hM₂ hcore₁ hcore₂
  refine ⟨v, hv, fun w hw ↦ ?_⟩
  let d : socle G := v⁻¹ * w
  have hfix : ConjAct.toConjAct (d : G) • M₁ = M₁ := by
    simp only [d, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, mul_smul, hw, ← hv]
    rw [← mul_smul]; simp
  have hmemZ : (d : G) ∈ center G := by
    rw [mem_center_iff]; intro g; obtain ⟨⟨u, m⟩, rfl⟩ := hcomp₁.surjective g
    have hcomm_u : (u : G) * d = (d : G) * u := congrArg Subtype.val (mul_comm' u d)
    have hcomm_m : (m : G) * d = (d : G) * m := by
      have hm_conj : (d : G)⁻¹ * m * d ∈ M₁ := mem_conjAct_smul_iff.mp (hfix.symm ▸ m.2)
      have hcomm_elem : (d : G)⁻¹ * m * d * (m : G)⁻¹ ∈ socle G ⊓ M₁ :=
        ⟨(by group : (d : G)⁻¹ * (m * d * (m : G)⁻¹) = (d : G)⁻¹ * m * d * (m : G)⁻¹) ▸
          (socle G).mul_mem ((socle G).inv_mem d.2)
            ((instNormalSocle (G := G)).conj_mem (d : G) d.2 m),
          M₁.mul_mem hm_conj (M₁.inv_mem m.2)⟩
      rw [disjoint_iff.mp hcomp₁.disjoint, mem_bot] at hcomm_elem
      calc (m : G) * d = (d : G) * ((d : G)⁻¹ * m * d * (m : G)⁻¹) * m := by group
        _ = (d : G) * m := by rw [hcomm_elem]; group
    calc (u : G) * m * d = (u : G) * d * m := by rw [mul_assoc, hcomm_m, ← mul_assoc]
      _ = (d : G) * ((u : G) * m) := by rw [hcomm_u, mul_assoc]
  rw [hZ, mem_bot] at hmemZ; exact (inv_mul_eq_one.mp (Subtype.ext hmemZ)).symm

/-- **Core-free Ore's theorem (`G`-conjugacy)**: any two core-free maximal subgroups of finite
solvable `G` are conjugate in `G`. -/
theorem exists_conjAct_smul_eq_of_isCoatom_of_normalCore_eq_bot (hM₁ : IsCoatom M₁)
    (hM₂ : IsCoatom M₂) (hcore₁ : M₁.normalCore = ⊥) (hcore₂ : M₂.normalCore = ⊥) :
    ∃ g : G, ConjAct.toConjAct g • M₁ = M₂ :=
  let ⟨v, hv⟩ := exists_socle_conjAct_smul_eq_of_isCoatom_of_normalCore_eq_bot
    hM₁ hM₂ hcore₁ hcore₂; ⟨v, hv⟩

/-- **Ore's theorem (Doerk–Hawkes Theorem A.16.1)**: in finite solvable `G`, any two maximal
subgroups with the same normal core are conjugate in `G`. -/
theorem exists_conjAct_smul_eq_of_normalCore_eq (hM₁ : IsCoatom M₁) (hM₂ : IsCoatom M₂)
    (hcore : M₁.normalCore = M₂.normalCore) : ∃ g : G, ConjAct.toConjAct g • M₁ = M₂ := by
  let N : Subgroup G := M₁.normalCore
  have hN₁ : N ≤ M₁ := M₁.normalCore_le
  have hN₂ : N ≤ M₂ := by simpa only [N, hcore] using M₂.normalCore_le
  have hcore₂' : (M₂.map (QuotientGroup.mk' N)).normalCore = ⊥ := by
    rw [normalCore_map_mk'_of_le hN₂, ← hcore]
    exact eq_bot_iff.mpr fun _ ⟨x, hx, hxq⟩ ↦ by
      rw [← hxq, mem_bot]; exact (QuotientGroup.eq_one_iff x).mpr hx
  obtain ⟨q, hq⟩ := exists_conjAct_smul_eq_of_isCoatom_of_normalCore_eq_bot
    (isCoatom_map_mk'_of_le hN₁ hM₁) (isCoatom_map_mk'_of_le hN₂ hM₂)
    (normalCore_map_mk'_eq_bot M₁) hcore₂'
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  exact ⟨g, conjAct_smul_eq_of_map_mk' hN₁ hN₂ hq⟩

/-- **Ore's theorem (`iff` characterization)**: in finite solvable `G`, two maximal subgroups have
the same normal core if and only if they are conjugate in `G`. -/
theorem normalCore_eq_iff_exists_conjAct_smul_eq (hM₁ : IsCoatom M₁) (hM₂ : IsCoatom M₂) :
    M₁.normalCore = M₂.normalCore ↔ ∃ g : G, ConjAct.toConjAct g • M₁ = M₂ :=
  ⟨exists_conjAct_smul_eq_of_normalCore_eq hM₁ hM₂,
    fun ⟨g, hg⟩ ↦ by rw [← hg, normalCore_conjAct_smul]⟩

end OreTheorem

/-! ### Product of non-conjugate maximal subgroups (Doerk–Hawkes Theorem A.16.2) -/

section NonConjugateProduct

/-- In an arbitrary group `G`, any two maximal subgroups with distinct normal cores satisfy
`(M₁ : Set G) * (M₂ : Set G) = Set.univ`. -/
theorem mul_eq_univ_of_isCoatom_of_normalCore_ne {G : Type*} [Group G] {M₁ M₂ : Subgroup G}
    (hM₁ : IsCoatom M₁) (hM₂ : IsCoatom M₂) (hne : M₁.normalCore ≠ M₂.normalCore) :
    (M₁ : Set G) * (M₂ : Set G) = Set.univ := by
  have hnot_both : ¬ (M₁.normalCore ≤ M₂.normalCore ∧ M₂.normalCore ≤ M₁.normalCore) :=
    fun ⟨h₁, h₂⟩ ↦ hne (le_antisymm h₁ h₂)
  rcases not_and_or.mp hnot_both with h₁ | h₂
  · have hsup : M₁.normalCore ⊔ M₂ = ⊤ := hM₂.2 _ <|
      lt_of_le_of_ne le_sup_right fun heq ↦ h₁ (normal_le_normalCore.mpr (heq ▸ le_sup_left))
    refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    have hmem : g ∈ ((M₁.normalCore ⊔ M₂ : Subgroup G) : Set G) := by rw [hsup]; trivial
    rw [normal_mul M₁.normalCore M₂] at hmem
    obtain ⟨a, ha, b, hb, rfl⟩ := hmem; exact ⟨a, M₁.normalCore_le ha, b, hb, rfl⟩
  · have hsup : M₁ ⊔ M₂.normalCore = ⊤ := hM₁.2 _ <|
      lt_of_le_of_ne le_sup_left fun heq ↦ h₂ (normal_le_normalCore.mpr (heq ▸ le_sup_right))
    refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    have hmem : g ∈ ((M₁ ⊔ M₂.normalCore : Subgroup G) : Set G) := by rw [hsup]; trivial
    rw [mul_normal M₁ M₂.normalCore] at hmem
    obtain ⟨a, ha, b, hb, rfl⟩ := hmem; exact ⟨a, ha, b, M₂.normalCore_le hb, rfl⟩

/-- **Doerk–Hawkes Theorem A.16.2**: in finite solvable `G`, any two non-conjugate maximal
subgroups `M₁, M₂` satisfy `(M₁ : Set G) * (M₂ : Set G) = Set.univ`. -/
theorem mul_eq_univ_of_isCoatom_of_not_conj {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {M₁ M₂ : Subgroup G} (hM₁ : IsCoatom M₁) (hM₂ : IsCoatom M₂)
    (hnc : ¬ ∃ g : G, ConjAct.toConjAct g • M₁ = M₂) : (M₁ : Set G) * (M₂ : Set G) = Set.univ :=
  mul_eq_univ_of_isCoatom_of_normalCore_ne hM₁ hM₂
    (fun h ↦ hnc ((normalCore_eq_iff_exists_conjAct_smul_eq hM₁ hM₂).mp h))

/-- In finite solvable `G`, every pair of conjugates of non-conjugate maximal subgroups `M₁, M₂`
satisfies `(g • M₁) * (h • M₂) = Set.univ`. -/
theorem forall_conjAct_mul_eq_univ_of_not_conj {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {M₁ M₂ : Subgroup G} (hM₁ : IsCoatom M₁) (hM₂ : IsCoatom M₂)
    (hnc : ¬ ∃ g : G, ConjAct.toConjAct g • M₁ = M₂) (g h : G) :
    ((ConjAct.toConjAct g • M₁ : Subgroup G) : Set G) *
      ((ConjAct.toConjAct h • M₂ : Subgroup G) : Set G) = Set.univ := by
  refine mul_eq_univ_of_isCoatom_of_not_conj ((isCoatom_conjAct_smul_iff g M₁).mpr hM₁)
    ((isCoatom_conjAct_smul_iff h M₂).mpr hM₂) fun ⟨x, hx⟩ ↦ hnc ⟨h⁻¹ * x * g, ?_⟩
  calc ConjAct.toConjAct (h⁻¹ * x * g) • M₁
      = ConjAct.toConjAct h⁻¹ • (ConjAct.toConjAct x • (ConjAct.toConjAct g • M₁)) := by
          simp [map_mul, mul_smul]
    _ = M₂ := by rw [hx]; simp [← mul_smul]

end NonConjugateProduct
end Subgroup

/-! ### Maximal-subgroup conjugacy classes and canonical counting bound predicates -/

namespace Group

section MaximalSubgroupConjClasses
variable (G : Type*) [Group G]

/-- The conjugacy `Setoid` on maximal subgroups `{M : Subgroup G // IsCoatom M}` of `G`. -/
def maximalSubgroupConjSetoid : Setoid {M : Subgroup G // IsCoatom M} where
  r M₁ M₂ := ∃ g : G, ConjAct.toConjAct g • M₁.1 = M₂.1
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, ← mul_smul]; simp⟩
      trans := fun ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨h * g, by rw [map_mul, mul_smul, hg, hh]⟩ }

@[simp, grind =]
theorem maximalSubgroupConjSetoid_iff (M₁ M₂ : {M : Subgroup G // IsCoatom M}) :
    (maximalSubgroupConjSetoid G).r M₁ M₂ ↔ ∃ g : G, ConjAct.toConjAct g • M₁.1 = M₂.1 := Iff.rfl

/-- The quotient of conjugacy classes of maximal subgroups of `G`. -/
def MaximalSubgroupConjClasses : Type _ := Quotient (maximalSubgroupConjSetoid G)

variable {G}

namespace MaximalSubgroupConjClasses

/-- Canonical projection from maximal subgroups to their conjugacy classes. -/
def mk (M : {M : Subgroup G // IsCoatom M}) : MaximalSubgroupConjClasses G :=
  Quotient.mk (maximalSubgroupConjSetoid G) M

theorem mk_def (M : {M : Subgroup G // IsCoatom M}) :
    mk M = Quotient.mk (maximalSubgroupConjSetoid G) M := rfl

@[simp, grind =]
theorem mk_eq_mk_iff {M₁ M₂ : {M : Subgroup G // IsCoatom M}} :
    mk M₁ = mk M₂ ↔ ∃ g : G, ConjAct.toConjAct g • M₁.1 = M₂.1 := Quotient.eq'

/-- The quotient projection `MaximalSubgroupConjClasses.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (G := G)) := Quotient.mk_surjective

instance instFinite [Finite G] : Finite (MaximalSubgroupConjClasses G) :=
  Finite.of_surjective mk mk_surjective

/-- For finite `G`, the number of conjugacy classes of maximal subgroups is at most the number of
maximal subgroups. -/
theorem natCard_le [Finite G] :
    Nat.card (MaximalSubgroupConjClasses G) ≤ Nat.card {M : Subgroup G // IsCoatom M} :=
  Nat.card_le_card_of_surjective mk mk_surjective

/-- Well-defined normal core map sending `[M]` to `M.normalCore`. -/
def toNormalCore : MaximalSubgroupConjClasses G → Subgroup G :=
  Quotient.lift (fun M ↦ M.1.normalCore) fun _ _ ⟨g, hg⟩ ↦ by
    rw [← hg, Subgroup.normalCore_conjAct_smul]

@[simp, grind =]
theorem toNormalCore_mk (M : {M : Subgroup G // IsCoatom M}) :
    toNormalCore (mk M) = M.1.normalCore := rfl

/-- For finite solvable `G`, Ore's theorem implies `toNormalCore` is injective. -/
theorem toNormalCore_injective_of_isSolvable [Finite G] [Group.IsSolvable G] :
    Function.Injective (toNormalCore (G := G)) := by
  intro c₁ c₂ hEq; obtain ⟨M₁, rfl⟩ := mk_surjective c₁; obtain ⟨M₂, rfl⟩ := mk_surjective c₂
  exact mk_eq_mk_iff.mpr ((Subgroup.normalCore_eq_iff_exists_conjAct_smul_eq M₁.2 M₂.2).mp hEq)

/-- For finite solvable `G`, the number of conjugacy classes of maximal subgroups is at most the
number of normal subgroups of `G`. -/
theorem natCard_le_normalSubgroup_of_isSolvable [Finite G] [Group.IsSolvable G] :
    Nat.card (MaximalSubgroupConjClasses G) ≤ Nat.card {N : Subgroup G // N.Normal} := by
  let f : MaximalSubgroupConjClasses G → {N : Subgroup G // N.Normal} :=
    Quotient.lift (fun M ↦ ⟨M.1.normalCore, M.1.normalCore_normal⟩) fun M₁ M₂ ⟨g, hg⟩ ↦
      Subtype.ext (show M₁.1.normalCore = M₂.1.normalCore by
        rw [← hg, Subgroup.normalCore_conjAct_smul])
  refine Nat.card_le_card_of_injective f fun c₁ c₂ hEq ↦ toNormalCore_injective_of_isSolvable ?_
  obtain ⟨M₁, rfl⟩ := mk_surjective c₁; obtain ⟨M₂, rfl⟩ := mk_surjective c₂
  exact congrArg Subtype.val hEq

end MaximalSubgroupConjClasses
end MaximalSubgroupConjClasses

section CountingBoundPredicates

/-- **Wall's bound predicate** for `G`: `G` is finite and `|{M ≤ G | M maximal}| < |G|`. -/
def SatisfiesWallBound (G : Type*) [Group G] : Prop :=
  Finite G ∧ Nat.card {M : Subgroup G // IsCoatom M} < Nat.card G

theorem satisfiesWallBound_def (G : Type*) [Group G] :
    SatisfiesWallBound G =
      (Finite G ∧ Nat.card {M : Subgroup G // IsCoatom M} < Nat.card G) := rfl

@[simp, grind =] theorem satisfiesWallBound_iff (G : Type*) [Group G] :
    SatisfiesWallBound G ↔
      Finite G ∧ Nat.card {M : Subgroup G // IsCoatom M} < Nat.card G := Iff.rfl

/-- **Relative Wall bound predicate** at `H ≤ G`: `G` is finite and
`|{M maximal | H < M}| < [G : H]`. -/
def SatisfiesRelativeWallBound {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Finite G ∧ Nat.card {M : Subgroup G // IsCoatom M ∧ H < M} < H.index

theorem satisfiesRelativeWallBound_def {G : Type*} [Group G] (H : Subgroup G) :
    SatisfiesRelativeWallBound H =
      (Finite G ∧ Nat.card {M : Subgroup G // IsCoatom M ∧ H < M} < H.index) := rfl

@[simp, grind =] theorem satisfiesRelativeWallBound_iff {G : Type*} [Group G]
    (H : Subgroup G) :
    SatisfiesRelativeWallBound H ↔
      Finite G ∧ Nat.card {M : Subgroup G // IsCoatom M ∧ H < M} < H.index := Iff.rfl

/-- **Strong relative Wall bound predicate** at `H ≤ G`: `G` is finite and
`|{M maximal | H ≤ M}| < [G : H]`. -/
def SatisfiesStrongRelativeWallBound {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Finite G ∧ Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M} < H.index

theorem satisfiesStrongRelativeWallBound_def {G : Type*} [Group G] (H : Subgroup G) :
    SatisfiesStrongRelativeWallBound H =
      (Finite G ∧ Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M} < H.index) := rfl

@[simp, grind =] theorem satisfiesStrongRelativeWallBound_iff {G : Type*} [Group G]
    (H : Subgroup G) :
    SatisfiesStrongRelativeWallBound H ↔
      Finite G ∧ Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M} < H.index := Iff.rfl

/-- The strong relative Wall bound implies the relative Wall bound. -/
theorem SatisfiesStrongRelativeWallBound.to_relative {G : Type*} [Group G]
    {H : Subgroup G} (h : SatisfiesStrongRelativeWallBound H) : SatisfiesRelativeWallBound H :=
  have _ : Finite G := h.1
  ⟨h.1, lt_of_le_of_lt
    (Nat.card_le_card_of_injective
      (fun M : {M : Subgroup G // IsCoatom M ∧ H < M} ↦ (⟨M.1, M.2.1, M.2.2.le⟩ :
        {M : Subgroup G // IsCoatom M ∧ H ≤ M}))
      fun _ _ hEq ↦ Subtype.ext
        (congrArg (fun K : {M : Subgroup G // IsCoatom M ∧ H ≤ M} ↦ K.1) hEq)) h.2⟩

/-- At `H = ⊥`, the strong relative Wall bound coincides with `SatisfiesWallBound G`. -/
@[grind =]
theorem satisfiesStrongRelativeWallBound_bot_iff {G : Type*} [Group G] :
    SatisfiesStrongRelativeWallBound (⊥ : Subgroup G) ↔ SatisfiesWallBound G := by
  simp only [satisfiesStrongRelativeWallBound_iff, satisfiesWallBound_iff, Subgroup.index_bot]
  exact and_congr_right fun _ ↦ (Nat.card_congr
    (⟨fun M ↦ ⟨M.1, M.2.1⟩, fun M ↦ ⟨M.1, M.2, bot_le⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {M : Subgroup G // IsCoatom M ∧ ⊥ ≤ M} ≃ {M : Subgroup G // IsCoatom M})).symm ▸ Iff.rfl

/-- The strong relative Wall bound holds unconditionally at `H = ⊤` (`0 < 1`). -/
theorem satisfiesStrongRelativeWallBound_top {G : Type*} [Group G] [Finite G] :
    SatisfiesStrongRelativeWallBound (⊤ : Subgroup G) := by
  rw [satisfiesStrongRelativeWallBound_iff, Subgroup.index_top]
  have : IsEmpty {M : Subgroup G // IsCoatom M ∧ ⊤ ≤ M} := ⟨fun M ↦ M.2.1.1 (top_unique M.2.2)⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_of_isEmpty]; decide

/-- The strong relative Wall bound holds unconditionally at any maximal subgroup `M`. -/
theorem satisfiesStrongRelativeWallBound_of_isCoatom {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : IsCoatom M) : SatisfiesStrongRelativeWallBound M := by
  rw [satisfiesStrongRelativeWallBound_iff]
  have huniq : Unique {K : Subgroup G // IsCoatom K ∧ M ≤ K} :=
    ⟨⟨⟨M, hM, le_rfl⟩⟩, fun K ↦ Subtype.ext <| (eq_or_lt_of_le K.2.2).elim Eq.symm
      fun hlt ↦ absurd (hM.2 K.1 hlt) K.2.1.1⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_unique]
  have hne : M.index ≠ 1 := fun h1 ↦ hM.1 (Subgroup.index_eq_one.mp h1)
  have hpos : 0 < M.index := M.index_pos
  omega

/-- **Aschbacher–Guralnick bound predicate** for `G`: `G` is finite and
`|MaximalSubgroupConjClasses G| ≤ |ConjClasses G|`. -/
def SatisfiesAschbacherGuralnickBound (G : Type*) [Group G] : Prop :=
  Finite G ∧ Nat.card (MaximalSubgroupConjClasses G) ≤ Nat.card (ConjClasses G)

theorem satisfiesAschbacherGuralnickBound_def (G : Type*) [Group G] :
    SatisfiesAschbacherGuralnickBound G =
      (Finite G ∧ Nat.card (MaximalSubgroupConjClasses G) ≤ Nat.card (ConjClasses G)) := rfl

@[simp, grind =] theorem satisfiesAschbacherGuralnickBound_iff (G : Type*) [Group G] :
    SatisfiesAschbacherGuralnickBound G ↔
      Finite G ∧ Nat.card (MaximalSubgroupConjClasses G) ≤ Nat.card (ConjClasses G) := Iff.rfl

/-- **Strict Aschbacher–Guralnick bound predicate** for `G`: `G` is finite and
`|MaximalSubgroupConjClasses G| < |ConjClasses G|`. -/
def SatisfiesStrictAschbacherGuralnickBound (G : Type*) [Group G] : Prop :=
  Finite G ∧ Nat.card (MaximalSubgroupConjClasses G) < Nat.card (ConjClasses G)

theorem satisfiesStrictAschbacherGuralnickBound_def (G : Type*) [Group G] :
    SatisfiesStrictAschbacherGuralnickBound G =
      (Finite G ∧ Nat.card (MaximalSubgroupConjClasses G) < Nat.card (ConjClasses G)) := rfl

@[simp, grind =] theorem satisfiesStrictAschbacherGuralnickBound_iff (G : Type*) [Group G] :
    SatisfiesStrictAschbacherGuralnickBound G ↔
      Finite G ∧ Nat.card (MaximalSubgroupConjClasses G) < Nat.card (ConjClasses G) := Iff.rfl

/-- The strict Aschbacher–Guralnick bound implies the non-strict bound. -/
theorem SatisfiesStrictAschbacherGuralnickBound.to_le {G : Type*} [Group G]
    (h : SatisfiesStrictAschbacherGuralnickBound G) : SatisfiesAschbacherGuralnickBound G :=
  ⟨h.1, le_of_lt h.2⟩

end CountingBoundPredicates
end Group

section MulEquivTransfer

/-- A group isomorphism `e : G ≃* H` induces a bijection on maximal subgroups. -/
def MulEquiv.maximalSubgroupEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    {M : Subgroup G // IsCoatom M} ≃ {M : Subgroup H // IsCoatom M} where
  toFun M := ⟨M.1.map e.toMonoidHom, Subgroup.isCoatom_map_mulEquiv e M.2⟩
  invFun K := ⟨K.1.map e.symm.toMonoidHom, Subgroup.isCoatom_map_mulEquiv e.symm K.2⟩
  left_inv M := Subtype.ext (by ext x; simp)
  right_inv K := Subtype.ext (by ext x; simp)

private lemma map_conjAct_smul {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G)
    (M : Subgroup G) :
    (ConjAct.toConjAct g • M).map e.toMonoidHom =
      ConjAct.toConjAct (e g) • M.map e.toMonoidHom := by
  ext y; rw [Subgroup.mem_conjAct_smul_iff]
  simp only [Subgroup.mem_map, Subgroup.mem_conjAct_smul_iff, MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨g⁻¹ * x * g, hx, ?_⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨g * x * g⁻¹, ?_, ?_⟩⟩
  · simp [← hxy, map_mul, map_inv, mul_assoc]
  · simpa [mul_assoc] using hx
  · rw [map_mul, map_mul, map_inv, hxy]; group

/-- A group isomorphism `e : G ≃* H` induces a bijection on maximal-subgroup conjugacy classes. -/
def MulEquiv.maximalSubgroupConjClassesEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.MaximalSubgroupConjClasses G ≃ Group.MaximalSubgroupConjClasses H where
  toFun := Quotient.map e.maximalSubgroupEquiv fun M₁ M₂ ⟨g, hg⟩ ↦
    ⟨e g, show ConjAct.toConjAct (e g) • M₁.1.map e.toMonoidHom = M₂.1.map e.toMonoidHom by
      rw [← map_conjAct_smul, hg]⟩
  invFun := Quotient.map e.symm.maximalSubgroupEquiv fun K₁ K₂ ⟨h, hh⟩ ↦
    ⟨e.symm h, show ConjAct.toConjAct (e.symm h) • K₁.1.map e.symm.toMonoidHom =
        K₂.1.map e.symm.toMonoidHom by rw [← map_conjAct_smul, hh]⟩
  left_inv c := by
    obtain ⟨M, rfl⟩ := Group.MaximalSubgroupConjClasses.mk_surjective c
    exact congrArg Group.MaximalSubgroupConjClasses.mk (e.maximalSubgroupEquiv.left_inv M)
  right_inv c := by
    obtain ⟨K, rfl⟩ := Group.MaximalSubgroupConjClasses.mk_surjective c
    exact congrArg Group.MaximalSubgroupConjClasses.mk (e.maximalSubgroupEquiv.right_inv K)

private def conjClassesEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    ConjClasses G ≃ ConjClasses H where
  toFun := ConjClasses.map e.toMonoidHom
  invFun := ConjClasses.map e.symm.toMonoidHom
  left_inv c := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (e.symm (e g)) = ConjClasses.mk g; simp
  right_inv c := by
    obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (e (e.symm h)) = ConjClasses.mk h; simp

/-- Wall's bound is invariant under group isomorphisms. -/
theorem MulEquiv.satisfiesWallBound_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : Group.SatisfiesWallBound G ↔ Group.SatisfiesWallBound H := by
  simp only [Group.satisfiesWallBound_iff, Nat.card_congr e.toEquiv,
    Nat.card_congr e.maximalSubgroupEquiv, e.toEquiv.finite_iff]

/-- The Aschbacher–Guralnick bound is invariant under group isomorphisms. -/
theorem MulEquiv.satisfiesAschbacherGuralnickBound_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    Group.SatisfiesAschbacherGuralnickBound G ↔ Group.SatisfiesAschbacherGuralnickBound H := by
  simp only [Group.satisfiesAschbacherGuralnickBound_iff,
    Nat.card_congr e.maximalSubgroupConjClassesEquiv, Nat.card_congr (conjClassesEquiv e),
    e.toEquiv.finite_iff]

/-- The strict Aschbacher–Guralnick bound is invariant under group isomorphisms. -/
theorem MulEquiv.satisfiesStrictAschbacherGuralnickBound_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    Group.SatisfiesStrictAschbacherGuralnickBound G ↔
      Group.SatisfiesStrictAschbacherGuralnickBound H := by
  simp only [Group.satisfiesStrictAschbacherGuralnickBound_iff,
    Nat.card_congr e.maximalSubgroupConjClassesEquiv, Nat.card_congr (conjClassesEquiv e),
    e.toEquiv.finite_iff]

end MulEquivTransfer

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma natCard_perm_fin_three : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma natCard_alternatingGroup_fin_three : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  have h := Subgroup.card_mul_index (alternatingGroup (Fin 3))
  rw [alternatingGroup.index_eq_two, natCard_perm_fin_three] at h; omega

private lemma isCoatom_of_index_prime {G : Type*} [Group G] [Finite G] {M : Subgroup G}
    (hp : M.index.Prime) : IsCoatom M := by
  refine ⟨fun htop ↦ hp.ne_one (by rw [htop, Subgroup.index_top]), fun K hlt ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd K.index (Subgroup.index_dvd_of_le hlt.le) with h1 | heq
  · exact Subgroup.index_eq_one.mp h1
  · have hmul : K.index * Nat.card K = M.index * Nat.card M := by
      rw [Subgroup.index_mul_card, Subgroup.index_mul_card]
    rw [heq] at hmul
    exact (hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le
      (Nat.eq_of_mul_eq_mul_left hp.pos hmul.symm).ge)).elim

private lemma mem_zpowers_of_sq {G : Type*} [Group G] {g x : G} (hsq : g * g = 1) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun h ↦ h ▸ Subgroup.one_mem _)
    (fun h ↦ h ▸ Subgroup.mem_zpowers _)⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two, hsq]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [← two_mul, zpow_mul, h2, one_zpow]
  · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

private lemma zpowers_swap_card_and_index (i j : Fin 3) (hij : i ≠ j) :
    Nat.card (Subgroup.zpowers (Equiv.swap i j)) = 2 ∧
      (Subgroup.zpowers (Equiv.swap i j)).index = 3 := by
  have hord : orderOf (Equiv.swap i j) = 2 :=
    orderOf_eq_prime (by rw [pow_two]; exact Equiv.swap_mul_self i j) fun h ↦ hij <| by
      simpa [Equiv.swap_apply_left] using (congrArg (fun f : Equiv.Perm (Fin 3) ↦ f i) h).symm
  have hcard : Nat.card (Subgroup.zpowers (Equiv.swap i j)) = 2 := by rw [Nat.card_zpowers, hord]
  have hmul := (Subgroup.zpowers (Equiv.swap i j)).card_mul_index
  rw [hcard, natCard_perm_fin_three] at hmul; exact ⟨hcard, by omega⟩

private lemma isCoatom_zpowers_swap (i j : Fin 3) (hij : i ≠ j) :
    IsCoatom (Subgroup.zpowers (Equiv.swap i j)) :=
  isCoatom_of_index_prime (by rw [(zpowers_swap_card_and_index i j hij).2]; decide)

private lemma conj_zpowers_swap (g : Equiv.Perm (Fin 3)) (a b c d : Fin 3)
    (hab : a ≠ b) (hcd : c ≠ d) (h : g⁻¹ * Equiv.swap c d * g = Equiv.swap a b) :
    ConjAct.toConjAct g • Subgroup.zpowers (Equiv.swap a b) =
      Subgroup.zpowers (Equiv.swap c d) :=
  (Subgroup.eq_of_le_of_card_ge
    (by rw [Subgroup.zpowers_le, Subgroup.mem_conjAct_smul_iff, h]; exact Subgroup.mem_zpowers _)
    (by rw [Subgroup.card_conjAct_smul, (zpowers_swap_card_and_index a b hab).1,
          (zpowers_swap_card_and_index c d hcd).1])).symm

/-- **Solvable witness on `Equiv.Perm (Fin 3)`**: the two distinct order-2 maximal subgroups
`⟨(0 1)⟩` and `⟨(0 2)⟩` are nontrivial and core-free, hence conjugate by a unique element of
`socle (Equiv.Perm (Fin 3))`; `alternatingGroup (Fin 3)` and `⟨(0 1)⟩` are non-conjugate maximal
subgroups multiplying to `Set.univ`. -/
theorem Subgroup.ore_and_product_witness_perm_fin_three :
    let M₁ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
    let M₂ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 2)
    let A₃ : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
    Nontrivial (Equiv.Perm (Fin 3)) ∧ Group.IsSolvable (Equiv.Perm (Fin 3)) ∧
      IsCoatom M₁ ∧ IsCoatom M₂ ∧ M₁ ≠ M₂ ∧ M₁ ≠ ⊥ ∧ M₁.normalCore = ⊥ ∧ M₂.normalCore = ⊥ ∧
      (∃! v : Subgroup.socle (Equiv.Perm (Fin 3)),
        ConjAct.toConjAct (v : Equiv.Perm (Fin 3)) • M₁ = M₂) ∧
      IsCoatom A₃ ∧ (¬ ∃ g : Equiv.Perm (Fin 3), ConjAct.toConjAct g • A₃ = M₁) ∧
      (A₃ : Set (Equiv.Perm (Fin 3))) * (M₁ : Set (Equiv.Perm (Fin 3))) = Set.univ := by
  let M₁ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
  let M₂ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 2)
  let A₃ : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  have hsolv : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    Subgroup.solvableRadical_eq_top_iff.mp Subgroup.solvableRadical_perm_fin_three
  have hM₁ := isCoatom_zpowers_swap 0 1 (by decide)
  have hM₂ := isCoatom_zpowers_swap 0 2 (by decide)
  have hA₃ : IsCoatom A₃ := isCoatom_of_index_prime (by rw [alternatingGroup.index_eq_two]; decide)
  have hconj12 : ConjAct.toConjAct (Equiv.swap (1 : Fin 3) 2) • M₁ = M₂ :=
    conj_zpowers_swap (Equiv.swap 1 2) 0 1 0 2 (by decide) (by decide) (by decide)
  have hM₁_core : M₁.normalCore = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    rcases (mem_zpowers_of_sq (Equiv.swap_mul_self (0 : Fin 3) 1)).mp (M₁.normalCore_le hx) with
      rfl | rfl
    · exact Subgroup.one_mem _
    · exfalso
      have h := (mem_zpowers_of_sq (Equiv.swap_mul_self (0 : Fin 3) 1)).mp
        (M₁.normalCore_le (M₁.normalCore_normal.conj_mem _ hx (Equiv.swap 0 2)))
      revert h; decide
  have hM₂_core : M₂.normalCore = ⊥ := by
    rw [← hconj12, Subgroup.normalCore_conjAct_smul, hM₁_core]
  have hne12 : M₁ ≠ M₂ := fun heq ↦ by
    have h := (mem_zpowers_of_sq (Equiv.swap_mul_self (0 : Fin 3) 1)).mp
      (show Equiv.swap (0 : Fin 3) 2 ∈ M₁ by rw [heq]; exact Subgroup.mem_zpowers _)
    revert h; decide
  have hM₁_ne_bot : M₁ ≠ ⊥ := fun hbot ↦ absurd (Subgroup.mem_bot.mp
    (show Equiv.swap (0 : Fin 3) 1 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) by
      rw [← hbot]; exact Subgroup.mem_zpowers _)) (by decide)
  have hnc : ¬ ∃ g : Equiv.Perm (Fin 3), ConjAct.toConjAct g • A₃ = M₁ := fun ⟨g, hg⟩ ↦ by
    have hc := congrArg (fun K : Subgroup (Equiv.Perm (Fin 3)) ↦ Nat.card K) hg
    rw [Subgroup.card_conjAct_smul, natCard_alternatingGroup_fin_three,
      (zpowers_swap_card_and_index 0 1 (by decide)).1] at hc; omega
  exact ⟨inferInstance, hsolv, hM₁, hM₂, hne12, hM₁_ne_bot, hM₁_core, hM₂_core,
    Subgroup.existsUnique_socle_conjAct_smul_eq_of_isCoatom_of_normalCore_eq_bot
      hM₁ hM₂ hM₁_core hM₂_core hM₁_ne_bot,
    hA₃, hnc, Subgroup.mul_eq_univ_of_isCoatom_of_not_conj hA₃ hM₁ hnc⟩

/-- **Positive witness for Wall and Aschbacher–Guralnick bounds on `Equiv.Perm (Fin 3)`**:
`S₃` has `4` maximal subgroups (`< 6 = |S₃|`) falling into `2` conjugacy classes (`< 3 = k(S₃)`). -/
theorem Group.bounds_witness_perm_fin_three :
    Nat.card {M : Subgroup (Equiv.Perm (Fin 3)) // IsCoatom M} = 4 ∧
      Nat.card (Group.MaximalSubgroupConjClasses (Equiv.Perm (Fin 3))) = 2 ∧
      Group.SatisfiesWallBound (Equiv.Perm (Fin 3)) ∧
      Group.SatisfiesStrongRelativeWallBound (⊥ : Subgroup (Equiv.Perm (Fin 3))) ∧
      Group.SatisfiesRelativeWallBound (⊥ : Subgroup (Equiv.Perm (Fin 3))) ∧
      Group.SatisfiesStrictAschbacherGuralnickBound (Equiv.Perm (Fin 3)) ∧
      Group.SatisfiesAschbacherGuralnickBound (Equiv.Perm (Fin 3)) := by
  let S₃ := Equiv.Perm (Fin 3)
  let A₃ : Subgroup S₃ := alternatingGroup (Fin 3)
  let S₀₁ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  let S₀₂ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)
  let S₁₂ := Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)
  have hA₃ : IsCoatom A₃ := isCoatom_of_index_prime (by rw [alternatingGroup.index_eq_two]; decide)
  have hS₀₁ := isCoatom_zpowers_swap 0 1 (by decide)
  have hS₀₂ := isCoatom_zpowers_swap 0 2 (by decide)
  have hS₁₂ := isCoatom_zpowers_swap 1 2 (by decide)
  have hclassify : ∀ M : Subgroup S₃, IsCoatom M → M = A₃ ∨ M = S₀₁ ∨ M = S₀₂ ∨ M = S₁₂ := by
    intro M hM
    have hdvd : Nat.card M ∣ 6 := by rw [← natCard_perm_fin_three]; exact M.card_subgroup_dvd_card
    have hlt : Nat.card M < 6 := lt_of_le_of_ne (Nat.le_of_dvd (by decide) hdvd) fun h6 ↦
      hM.1 (Subgroup.eq_top_of_card_eq M (h6.trans natCard_perm_fin_three.symm))
    have hne1 : Nat.card M ≠ 1 := fun h1 ↦ hA₃.1 <| hM.2 A₃ <|
      (Subgroup.eq_bot_of_card_eq M h1) ▸ bot_lt_iff_ne_bot.mpr fun h ↦ by
        have hc := congrArg (fun K : Subgroup S₃ ↦ Nat.card K) h
        rw [natCard_alternatingGroup_fin_three, Subgroup.card_bot] at hc; omega
    have hpos : 0 < Nat.card M := Nat.card_pos
    have h23 : Nat.card M = 2 ∨ Nat.card M = 3 := by interval_cases h : Nat.card M <;> simp_all
    rcases h23 with h2 | h3
    · have : Nontrivial M := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, hx1⟩ := exists_ne (1 : M)
      have hsq : (x : S₃) ^ 2 = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by have hd := M.orderOf_dvd_natCard x.2; rwa [h2] at hd)
      have heq (a b : Fin 3) (hab : a ≠ b) (hx : (x : S₃) = Equiv.swap a b) :
          M = Subgroup.zpowers (Equiv.swap a b) :=
        (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hx ▸ x.2))
          (by rw [h2, (zpowers_swap_card_and_index a b hab).1])).symm
      have hdec : ∀ p : S₃, p ≠ 1 → p ^ 2 = 1 →
          p = Equiv.swap 0 1 ∨ p = Equiv.swap 0 2 ∨ p = Equiv.swap 1 2 := by decide
      rcases hdec x (fun h ↦ hx1 (Subtype.ext h)) hsq with h | h | h
      · exact Or.inr <| Or.inl (heq 0 1 (by decide) h)
      · exact Or.inr <| Or.inr <| Or.inl (heq 0 2 (by decide) h)
      · exact Or.inr <| Or.inr <| Or.inr (heq 1 2 (by decide) h)
    · left; refine Subgroup.eq_of_le_of_card_ge (fun x hx ↦ ?_)
        (by rw [h3, natCard_alternatingGroup_fin_three])
      have hcube : x ^ 3 = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by have hd := M.orderOf_dvd_natCard hx; rwa [h3] at hd)
      exact Equiv.Perm.mem_alternatingGroup.mpr
        ((by decide : ∀ p : S₃, p ^ 3 = 1 → Equiv.Perm.sign p = 1) x hcube)
  let f : Fin 4 → {M : Subgroup S₃ // IsCoatom M}
    | 0 => ⟨A₃, hA₃⟩ | 1 => ⟨S₀₁, hS₀₁⟩ | 2 => ⟨S₀₂, hS₀₂⟩ | 3 => ⟨S₁₂, hS₁₂⟩
  have hswap_ne : ∀ a b c d : Fin 3, Equiv.swap c d ≠ 1 → Equiv.swap c d ≠ Equiv.swap a b →
      Subgroup.zpowers (Equiv.swap a b) ≠ Subgroup.zpowers (Equiv.swap c d) :=
    fun a b c d h1 h2 heq ↦ ((mem_zpowers_of_sq (Equiv.swap_mul_self a b)).mp
      (show Equiv.swap c d ∈ Subgroup.zpowers (Equiv.swap a b) by
        rw [heq]; exact Subgroup.mem_zpowers _)).elim h1 h2
  have hcard_ne : ∀ (a b : Fin 3), a ≠ b → A₃ ≠ Subgroup.zpowers (Equiv.swap a b) :=
    fun a b hab heq ↦ by
      have hc := congrArg (fun K : Subgroup S₃ ↦ Nat.card K) heq
      rw [natCard_alternatingGroup_fin_three, (zpowers_swap_card_and_index a b hab).1] at hc; omega
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun M ↦ ?_⟩
    · have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;>
        (first
          | rfl
          | exact (hcard_ne _ _ (by decide) hval).elim
          | exact (hcard_ne _ _ (by decide) hval.symm).elim
          | exact (hswap_ne _ _ _ _ (by decide) (by decide) hval).elim)
    · rcases hclassify M.1 M.2 with h | h | h | h
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
      · exact ⟨2, Subtype.ext h.symm⟩
      · exact ⟨3, Subtype.ext h.symm⟩
  have hcard_max : Nat.card {M : Subgroup S₃ // IsCoatom M} = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_fin]
  let q : Fin 2 → Group.MaximalSubgroupConjClasses S₃
    | 0 => Group.MaximalSubgroupConjClasses.mk ⟨A₃, hA₃⟩
    | 1 => Group.MaximalSubgroupConjClasses.mk ⟨S₀₁, hS₀₁⟩
  have hq_bij : Function.Bijective q := by
    refine ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> try rfl
      all_goals
        obtain ⟨g, hg⟩ := Group.MaximalSubgroupConjClasses.mk_eq_mk_iff.mp hij
        have hc := congrArg (fun K : Subgroup S₃ ↦ Nat.card K) hg
        rw [Subgroup.card_conjAct_smul, natCard_alternatingGroup_fin_three,
          (zpowers_swap_card_and_index 0 1 (by decide)).1] at hc; omega
    · obtain ⟨M, rfl⟩ := Group.MaximalSubgroupConjClasses.mk_surjective c
      rcases hclassify M.1 M.2 with h | h | h | h
      · exact ⟨0, congrArg Group.MaximalSubgroupConjClasses.mk (Subtype.ext h.symm)⟩
      · exact ⟨1, congrArg Group.MaximalSubgroupConjClasses.mk (Subtype.ext h.symm)⟩
      · exact ⟨1, Group.MaximalSubgroupConjClasses.mk_eq_mk_iff.mpr ⟨Equiv.swap 1 2,
          h ▸ conj_zpowers_swap (Equiv.swap 1 2) 0 1 0 2 (by decide) (by decide) (by decide)⟩⟩
      · exact ⟨1, Group.MaximalSubgroupConjClasses.mk_eq_mk_iff.mpr ⟨Equiv.swap 0 2,
          h ▸ conj_zpowers_swap (Equiv.swap 0 2) 0 1 1 2 (by decide) (by decide) (by decide)⟩⟩
  have hcard_conj : Nat.card (Group.MaximalSubgroupConjClasses S₃) = 2 := by
    rw [← Nat.card_congr (Equiv.ofBijective q hq_bij), Nat.card_fin]
  have hcard_elem : 3 ≤ Nat.card (ConjClasses S₃) := by
    let e : Fin 3 → ConjClasses S₃
      | 0 => ConjClasses.mk 1 | 1 => ConjClasses.mk (Equiv.swap 0 1)
      | 2 => ConjClasses.mk (finRotate 3)
    have hord_conj : ∀ a b : S₃, ConjClasses.mk a = ConjClasses.mk b → orderOf a = orderOf b :=
      fun a b h ↦ by
        obtain ⟨c, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
        exact (MulEquiv.orderOf_eq (MulAut.conj c) a).symm
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h1 : orderOf (1 : S₃) = 1 := orderOf_one
    have h2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime (by decide) (by decide)
    have h3 : orderOf (finRotate 3) = 3 := orderOf_eq_prime (by decide) (by decide)
    have hinj : Function.Injective e := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        (first
          | rfl
          | (have ho := hord_conj _ _ (show ConjClasses.mk _ = ConjClasses.mk _ from hij); omega))
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective e hinj
  have hwall : Group.SatisfiesWallBound S₃ := by
    rw [Group.satisfiesWallBound_iff, hcard_max, natCard_perm_fin_three]
    exact ⟨inferInstance, by decide⟩
  have hstrong := Group.satisfiesStrongRelativeWallBound_bot_iff.mpr hwall
  have hstrict : Group.SatisfiesStrictAschbacherGuralnickBound S₃ := by
    rw [Group.satisfiesStrictAschbacherGuralnickBound_iff, hcard_conj]
    exact ⟨inferInstance, by omega⟩
  exact ⟨hcard_max, hcard_conj, hwall, hstrong, hstrong.to_relative, hstrict, hstrict.to_le⟩

/-- **Sharpness witness for `M₁ ≠ ⊥` in core-free Ore uniqueness**: in `Multiplicative (ZMod 2)`,
`M = ⊥` is a core-free maximal subgroup, yet two distinct elements of `socle G = ⊤` fix `⊥`. -/
theorem Subgroup.not_existsUnique_socle_conjAct_smul_multiplicative_zmod_two :
    let G := Multiplicative (ZMod 2)
    Nontrivial G ∧ Group.IsSolvable G ∧
      IsCoatom (⊥ : Subgroup G) ∧ (⊥ : Subgroup G).normalCore = ⊥ ∧
      ¬ ∃! v : Subgroup.socle G, ConjAct.toConjAct (v : G) • (⊥ : Subgroup G) = ⊥ := by
  let G := Multiplicative (ZMod 2)
  have hcardG : Nat.card G = 2 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hbot_coat : IsCoatom (⊥ : Subgroup G) := isCoatom_of_index_prime <| by
    rw [Subgroup.index_bot, hcardG]; decide
  have hsoc_top : Subgroup.socle G = ⊤ := top_unique <| Subgroup.le_socle_of_isMinimalNormal
    ⟨inferInstance, top_ne_bot, fun K _ _ ↦ by
      by_cases hK : K = ⊥
      · exact Or.inl hK
      · exact Or.inr (hbot_coat.2 K (bot_lt_iff_ne_bot.mpr hK))⟩
  refine ⟨inferInstance, inferInstance, hbot_coat, Subgroup.normalCore_bot, fun ⟨v, _, huniq⟩ ↦ ?_⟩
  let a : Subgroup.socle G := ⟨Multiplicative.ofAdd (1 : ZMod 2), hsoc_top.symm ▸ trivial⟩
  have hEq : (1 : G) = Multiplicative.ofAdd (1 : ZMod 2) :=
    congrArg Subtype.val ((huniq 1 (by simp)).trans (huniq a (by simp)).symm)
  exact absurd (congrArg Multiplicative.toAdd hEq) (by decide)

private lemma natCard_alternatingGroup_fin_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have hmul : Nat.card (alternatingGroup (Fin 5)) * 2 = 120 := by
    have h := Subgroup.card_mul_index (alternatingGroup (Fin 5))
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at h; exact h
  omega

/-- **Non-solvable sharpness counterexample for Ore's theorem**: in simple
`alternatingGroup (Fin 5)` of order `60`, there exist two core-free maximal subgroups `M₁`
(order `12`, index `5`) and `M₂` (order `10`, index `6`) with identical normal core `⊥` that are
not conjugate. -/
theorem Subgroup.ore_not_solvable_counterexample_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧ ¬ Group.IsSolvable (alternatingGroup (Fin 5)) ∧
      ∃ M₁ M₂ : Subgroup (alternatingGroup (Fin 5)),
        IsCoatom M₁ ∧ IsCoatom M₂ ∧ M₁.normalCore = ⊥ ∧ M₂.normalCore = ⊥ ∧
        Nat.card M₁ = 12 ∧ Nat.card M₂ = 10 ∧
        ¬ ∃ g : alternatingGroup (Fin 5), ConjAct.toConjAct g • M₁ = M₂ := by
  have hns : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) :=
    Group.IsNonabelianSimple.not_isSolvable
  let A₅ := alternatingGroup (Fin 5)
  let M₁ := MulAction.stabilizer A₅ (0 : Fin 5)
  have hprim := alternatingGroup.isPreprimitive_of_three_le_card (Fin 5) (by simp)
  have hM₁_coat : IsCoatom M₁ :=
    ((MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer
      A₅ (0 : Fin 5)).mp hprim).2
  have hM₁_idx : M₁.index = 5 := by
    have : MulAction.IsPretransitive A₅ (Fin 5) := hprim.toIsPretransitive
    rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin]
  have hM₁_card : Nat.card M₁ = 12 := by
    have hmul := M₁.card_mul_index; rw [hM₁_idx, natCard_alternatingGroup_fin_five] at hmul; omega
  have hcore_bot : ∀ K : Subgroup A₅, K ≠ ⊤ → K.normalCore = ⊥ := fun K hK ↦
    K.normalCore_normal.eq_bot_or_eq_top.resolve_right fun ht ↦
      hK (top_unique (ht ▸ K.normalCore_le))
  let σ : A₅ := ⟨finRotate 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let τ : A₅ := ⟨Equiv.swap 1 4 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let P := Subgroup.zpowers σ; let T := Subgroup.zpowers τ
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcardP : Nat.card P = 5 := by
    rw [Nat.card_zpowers, Subgroup.orderOf_mk]
    exact orderOf_eq_prime (by ext i; fin_cases i <;> decide)
      (fun h ↦ absurd (congrArg (fun f : Equiv.Perm (Fin 5) ↦ f 0) h) (by decide))
  have hcardT : Nat.card T = 2 := by
    rw [Nat.card_zpowers, Subgroup.orderOf_mk]
    exact orderOf_eq_prime (by ext i; fin_cases i <;> decide)
      (fun h ↦ absurd (congrArg (fun f : Equiv.Perm (Fin 5) ↦ f 1) h) (by decide))
  have hdisj : Disjoint P T := by
    rw [disjoint_iff, eq_bot_iff]; intro x hx
    have h5 : orderOf x ∣ 5 := by have hd := P.orderOf_dvd_natCard hx.1; rwa [hcardP] at hd
    have h2 : orderOf x ∣ 2 := by have hd := T.orderOf_dvd_natCard hx.2; rwa [hcardT] at hd
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd h5 h2)))
  have hsq : τ * τ = 1 := Subtype.ext (by ext i; fin_cases i <;> decide)
  have hconj : τ * σ * τ⁻¹ = σ⁻¹ := Subtype.ext (by ext i; fin_cases i <;> decide)
  have hnorm : ∀ t ∈ T, ∀ p ∈ P, t * p * t⁻¹ ∈ P := by
    intro t ht p hp
    rcases (mem_zpowers_of_sq hsq).mp ht with rfl | rfl
    · simpa using hp
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hp
      rw [show τ * σ ^ k * τ⁻¹ = (σ⁻¹) ^ k by rw [← hconj, conj_zpow], inv_zpow, ← zpow_neg]
      exact Subgroup.zpow_mem_zpowers σ (-k)
  let M₂ : Subgroup A₅ :=
    { carrier := (P : Set A₅) * (T : Set A₅)
      one_mem' := ⟨1, P.one_mem, 1, T.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, hp₁, t₁, ht₁, rfl⟩ ⟨p₂, hp₂, t₂, ht₂, rfl⟩
        exact ⟨p₁ * (t₁ * p₂ * t₁⁻¹), P.mul_mem hp₁ (hnorm t₁ ht₁ p₂ hp₂),
          t₁ * t₂, T.mul_mem ht₁ ht₂, by group⟩
      inv_mem' := by
        rintro _ ⟨p, hp, t, ht, rfl⟩
        exact ⟨t⁻¹ * p⁻¹ * (t⁻¹)⁻¹, hnorm t⁻¹ (T.inv_mem ht) p⁻¹ (P.inv_mem hp),
          t⁻¹, T.inv_mem ht, by group⟩ }
  have hM₂_card : Nat.card M₂ = 10 := by
    let ψ : P × T → M₂ := fun x ↦ ⟨(x.1 : A₅) * x.2, ⟨x.1, x.1.2, x.2, x.2.2, rfl⟩⟩
    have hψ_bij : Function.Bijective ψ := ⟨fun x y hxy ↦ by
      have hv : (x.1 : A₅) * x.2 = (y.1 : A₅) * y.2 := congrArg Subtype.val hxy
      have heq : (y.1 : A₅)⁻¹ * x.1 = y.2 * (x.2 : A₅)⁻¹ := by
        calc (y.1 : A₅)⁻¹ * x.1
            = (y.1 : A₅)⁻¹ * ((x.1 : A₅) * x.2) * (x.2 : A₅)⁻¹ := by group
          _ = y.2 * (x.2 : A₅)⁻¹ := by rw [hv]; group
      have hm : (y.1 : A₅)⁻¹ * x.1 ∈ P ⊓ T :=
        ⟨P.mul_mem (P.inv_mem y.1.2) x.1.2, heq ▸ T.mul_mem y.2.2 (T.inv_mem x.2.2)⟩
      rw [disjoint_iff.mp hdisj, Subgroup.mem_bot] at hm
      exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp hm).symm)
        (Subtype.ext (mul_inv_eq_one.mp (heq.symm.trans hm)).symm),
      fun ⟨_, p, hp, t, ht, hpt⟩ ↦ ⟨(⟨p, hp⟩, ⟨t, ht⟩), Subtype.ext hpt⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective ψ hψ_bij), Nat.card_prod, hcardP, hcardT]
  have hM₂_idx : M₂.index = 6 := by
    have hmul := M₂.card_mul_index; rw [hM₂_card, natCard_alternatingGroup_fin_five] at hmul; omega
  have hM₂_coat : IsCoatom M₂ := by
    refine ⟨fun ht ↦ by rw [ht, Subgroup.index_top] at hM₂_idx; omega, fun H hlt ↦ ?_⟩
    by_contra hHne
    have hHidx_dvd : H.index ∣ 6 := hM₂_idx ▸ Subgroup.index_dvd_of_le hlt.le
    have hHidx_ne6 : H.index ≠ 6 := fun h6 ↦ by
      have hmul : H.index * Nat.card H = M₂.index * Nat.card M₂ := by
        rw [Subgroup.index_mul_card, Subgroup.index_mul_card]
      rw [h6, hM₂_idx] at hmul
      exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le
        (Nat.eq_of_mul_eq_mul_left (by decide) hmul.symm).ge)
    have hHidx_ne1 : H.index ≠ 1 := fun h1 ↦ hHne (Subgroup.index_eq_one.mp h1)
    have hfac : 60 ≤ H.index ! := by
      have h := H.index_normalCore_le_factorial_index
      rwa [hcore_bot H hHne, Subgroup.index_bot, natCard_alternatingGroup_fin_five] at h
    have hle6 : H.index ≤ 6 := Nat.le_of_dvd (by decide) hHidx_dvd
    have hpos : 0 < H.index := H.index_pos
    have hfac_le : H.index ! ≤ 6 := by
      interval_cases h : H.index
      · exact (hHidx_ne1 rfl).elim
      · decide
      · decide
      · norm_num at hHidx_dvd
      · norm_num at hHidx_dvd
      · exact (hHidx_ne6 rfl).elim
    omega
  refine ⟨inferInstance, hns, M₁, M₂, hM₁_coat, hM₂_coat, hcore_bot M₁ hM₁_coat.1,
    hcore_bot M₂ hM₂_coat.1, hM₁_card, hM₂_card, fun ⟨g, hg⟩ ↦ ?_⟩
  have hc := congrArg (fun L : Subgroup A₅ ↦ Nat.card L) hg
  rw [Subgroup.card_conjAct_smul, hM₁_card, hM₂_card] at hc; omega

end Witnesses
