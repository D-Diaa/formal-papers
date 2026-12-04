module

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.RepresentationTheory.SU2.BinaryDihedral
public import TauCeti.RepresentationTheory.SU2.Weyl.Basic

import Mathlib.GroupTheory.IndexNormal
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Algebra.Group.NormalizerQuotient.Conjugation
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.RepresentationTheory.SU2.TorusConjugacy
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Binary Polyhedral, Dihedral, and Cyclic Subgroups of $\mathrm{SU}(2)$

Develops the closed cyclic, binary dihedral, torus-normalizer, and finite binary polyhedral
subgroups inside $\mathrm{SU}(2)$ in Lean under standard Lean axioms, together with their
topological closedness, central involution membership, exact cardinalities, perfectness of the
binary icosahedral group, and normalizer and Weyl-group computations for the infinite and dihedral
families:

1. **Torus normalizer, cyclic, and binary dihedral subgroups**: the maximal-torus normalizer
   $\mathrm{Pin}(2)$ (`Matrix.pin2Subgroup`), cyclic subgroups $C_n \le T_{\mathrm{SU}(2)}$
   (`Matrix.su2CyclicSubgroup n`), and binary dihedral inclusions and intersections for
   `TauCeti.SU2.binaryDihedralSubgroup n`, including $Q_4 \le \mathrm{SU}(2)$ conjugacy to $C_4$.
2. **Binary tetrahedral, octahedral, and icosahedral subgroups**: the Hurwitz binary tetrahedral
   group $\widetilde{A}_4$ (`Matrix.binaryTetrahedralSU2`, order $24$), binary octahedral group
   $\widetilde{\Sigma}_4$ (`Matrix.binaryOctahedralSU2`, order $48$, normalizing $Q_8$ and
   $\widetilde{A}_4$), and binary icosahedral group $\widetilde{A}_5 = 2I$
   (`Matrix.binaryIcosahedralSU2`, order $120$, perfect with trivial abelianization).
3. **Normalizers and Weyl groups in $\mathrm{SU}(2)$**: normalizer and `normalizerQuotient`
   identifications for $T_{\mathrm{SU}(2)}$ ($N = \mathrm{Pin}(2)$, $W \simeq C_2$),
   $\mathrm{Pin}(2)$ (self-normalizing, $W = 1$), $C_n$ for $n \ge 3$ ($N = \mathrm{Pin}(2)$), and
   $Q_{4n}$ for $n \ge 3$ ($N = Q_{8n}$, $W \simeq C_2$). The normalizers of $Q_8$,
   $\widetilde{A}_4$, $\widetilde{\Sigma}_4$, and $\widetilde{A}_5$ are established alongside their
   $\mathrm{SO}(3)$ images in `PaperLib.GroupTheory.CompactLie.PolyhedralSO3`.

## Main declarations

- `Matrix.pin2Subgroup`, `Matrix.su2CyclicSubgroup`, `Matrix.su2CyclicSubgroupEquiv`,
  `Matrix.binaryTetrahedralSU2`, `Matrix.binaryOctahedralSU2`, `Matrix.binaryIcosahedralSU2`:
  closed subgroups of $\mathrm{SU}(2)$ and canonical group isomorphisms.
- `Matrix.isClosed_pin2Subgroup`, `Matrix.isClosed_su2CyclicSubgroup`,
  `Matrix.isClosed_binaryDihedralSubgroup`, `Matrix.isClosed_binaryTetrahedralSU2`,
  `Matrix.isClosed_binaryOctahedralSU2`, `Matrix.isClosed_binaryIcosahedralSU2`:
  topological closedness in $\mathrm{SU}(2)$.
- `Matrix.natCard_su2CyclicSubgroup`, `Matrix.natCard_binaryTetrahedralSU2`,
  `Matrix.natCard_binaryOctahedralSU2`, `Matrix.natCard_binaryIcosahedralSU2`,
  `Matrix.subsingleton_abelianization_binaryIcosahedralSU2`:
  exact subgroup orders and perfectness of $2I$.
- `Matrix.normalizer_su2Torus_eq_pin2Subgroup`, `Matrix.su2TorusNormalizerQuotientEquiv`,
  `Matrix.normalizer_pin2Subgroup`, `Matrix.subsingleton_pin2Subgroup_normalizerQuotient`,
  `Matrix.normalizer_su2CyclicSubgroup`, `Matrix.normalizer_binaryDihedralSubgroup`,
  `Matrix.binaryDihedralNormalizerQuotientEquiv`:
  normalizers and Weyl groups in $\mathrm{SU}(2)$.

## Source correspondence

- `sec:gt-compact-lie-binary-polyhedral-su2` — Module overview of binary polyhedral, dihedral, and
  cyclic subgroups of $\mathrm{SU}(2)$.
- `def:gt-compact-lie-binary-polyhedral-su2` — `Matrix.pin2Subgroup`, `Matrix.su2CyclicSubgroup`,
  `Matrix.binaryTetrahedralSU2`, `Matrix.binaryOctahedralSU2`, `Matrix.octahedralGenSU2`,
  `Matrix.binaryIcosahedralSU2`, `Matrix.icosahedralGenSU2`.
- `prop:gt-compact-lie-binary-polyhedral-su2-orders` — `Matrix.isClosed_pin2Subgroup`,
  `Matrix.isClosed_su2CyclicSubgroup`, `Matrix.isClosed_binaryDihedralSubgroup`,
  `Matrix.isClosed_binaryTetrahedralSU2`, `Matrix.isClosed_binaryOctahedralSU2`,
  `Matrix.isClosed_binaryIcosahedralSU2`, `Matrix.torusHom_neg_one_mem_pin2Subgroup`,
  `Matrix.torusHom_neg_one_mem_binaryDihedralSubgroup`,
  `Matrix.torusHom_neg_one_mem_binaryTetrahedralSU2`,
  `Matrix.torusHom_neg_one_mem_binaryOctahedralSU2`,
  `Matrix.torusHom_neg_one_mem_binaryIcosahedralSU2`, `Matrix.natCard_su2CyclicSubgroup`,
  `Matrix.natCard_binaryTetrahedralSU2`, `Matrix.natCard_binaryOctahedralSU2`,
  `Matrix.natCard_binaryIcosahedralSU2`,
  `Matrix.binaryDihedralSubgroup_one_conj_su2CyclicSubgroup_four`,
  `Matrix.subsingleton_abelianization_binaryIcosahedralSU2`.
- `thm:gt-compact-lie-binary-polyhedral-su2-weyl` —
  `Matrix.normalizer_su2Torus_eq_pin2Subgroup`, `Matrix.su2TorusNormalizerQuotientEquiv`,
  `Matrix.normalizer_pin2Subgroup`, `Matrix.subsingleton_pin2Subgroup_normalizerQuotient`,
  `Matrix.normalizer_su2CyclicSubgroup`, `Matrix.normalizer_binaryDihedralSubgroup`,
  `Matrix.natCard_binaryDihedralSubgroup_normalizerQuotient`,
  `Matrix.binaryDihedralNormalizerQuotientEquiv`.
-/

public section

open TauCeti TauCeti.SU2
open scoped Real Quaternion

namespace Matrix

/-! ### Section 1: Generic Normalizer-Quotient and Quaternionic Helpers -/

section Helpers

private lemma isClosed_of_finite_subgroup {G : Type*} [Group G] [TopologicalSpace G] [T1Space G]
    (H : Subgroup G) [Finite H] : IsClosed (H : Set G) := by
  have : Finite (H : Set G) := Finite.of_equiv H (Equiv.refl _)
  exact (Set.toFinite (H : Set G)).isClosed

private lemma subsingleton_normalizerQuotient_of_eq {G : Type*} [Group G] {H : Subgroup G}
    (hN : Subgroup.normalizer (H : Set G) = H) :
    Subsingleton H.normalizerQuotient := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on with | H x =>
  induction b using QuotientGroup.induction_on with | H y =>
  apply QuotientGroup.eq.mpr
  rw [Subgroup.mem_subgroupOf]
  have hx : (x : G) ∈ H := (SetLike.ext_iff.mp hN (x : G)).mp x.2
  have hy : (y : G) ∈ H := (SetLike.ext_iff.mp hN (y : G)).mp y.2
  exact H.mul_mem (H.inv_mem hx) hy

private noncomputable def mulEquivZModTwoOfCardTwo {W : Type*} [Group W] (hW : Nat.card W = 2) :
    W ≃* Multiplicative (ZMod 2) := by
  have : Finite W := Nat.finite_of_card_ne_zero (by omega)
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hfc : Fintype.card W = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let g : W := Classical.choose (exists_ne (1 : W))
  have hg1 : g ≠ 1 := Classical.choose_spec (exists_ne (1 : W))
  have hg2 : g * g = 1 := by simpa [sq, hfc] using pow_card_eq_one (x := g)
  let f : Multiplicative (ZMod 2) →* W :=
    { toFun := fun k ↦ g ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        obtain ⟨a', rfl⟩ : ∃ x : ZMod 2, Multiplicative.ofAdd x = a := ⟨a.toAdd, rfl⟩
        obtain ⟨b', rfl⟩ : ∃ x : ZMod 2, Multiplicative.ofAdd x = b := ⟨b.toAdd, rfl⟩
        change g ^ (a' + b').val = g ^ a'.val * g ^ b'.val
        fin_cases a' <;> fin_cases b'
        · change g ^ 0 = g ^ 0 * g ^ 0; simp
        · change g ^ 1 = g ^ 0 * g ^ 1; simp
        · change g ^ 1 = g ^ 1 * g ^ 0; simp
        · change g ^ 0 = g ^ 1 * g ^ 1; simpa using hg2.symm }
  have hinj : Function.Injective f := fun a b hab ↦ by
    obtain ⟨a', rfl⟩ : ∃ x : ZMod 2, Multiplicative.ofAdd x = a := ⟨a.toAdd, rfl⟩
    obtain ⟨b', rfl⟩ : ∃ x : ZMod 2, Multiplicative.ofAdd x = b := ⟨b.toAdd, rfl⟩
    change g ^ a'.val = g ^ b'.val at hab
    fin_cases a' <;> fin_cases b'
    · rfl
    · change g ^ 0 = g ^ 1 at hab; exact (hg1 (by simpa using hab.symm)).elim
    · change g ^ 1 = g ^ 0 at hab; exact (hg1 (by simpa using hab)).elim
    · rfl
  exact (MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_multiplicative, ZMod.card, hfc]⟩)).symm

private lemma natCard_normalizerQuotient_of_eq_two_mul {G : Type*} [Group G]
    {H N : Subgroup G} [Finite N] (hH : H ≤ N) (hN : Subgroup.normalizer (H : Set G) = N)
    (hcard : Nat.card N = 2 * Nat.card H) :
    Nat.card H.normalizerQuotient = 2 := by
  have : Finite H := Finite.of_injective (Subgroup.inclusion hH) (Subgroup.inclusion_injective hH)
  have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (H.subgroupOf (Subgroup.normalizer (H : Set G)))
  have e : H.subgroupOf (Subgroup.normalizer (H : Set G)) ≃* H :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, Subgroup.le_normalizer x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have : 0 < Nat.card H := Nat.card_pos (α := H)
  rw [show Nat.card (Subgroup.normalizer (H : Set G)) = Nat.card N by rw [hN],
    Nat.card_congr e.toEquiv, hcard] at hprod
  change 2 * Nat.card H = Nat.card H.normalizerQuotient * Nat.card H at hprod
  nlinarith

private lemma subgroup_le_normalizer_map_ker {G M : Type*} [Group G] [Group M]
    (K : Subgroup G) (f : K →* M) :
    K ≤ Subgroup.normalizer ((f.ker.map K.subtype : Subgroup G) : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  refine fun y ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    have hfw : f w = 1 := hw
    refine ⟨⟨x, hx⟩ * w * ⟨x, hx⟩⁻¹, ?_, rfl⟩
    change f (⟨x, hx⟩ * w * ⟨x, hx⟩⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hfw, mul_one, mul_inv_cancel]
  · rintro ⟨w, hw, hwy⟩
    have hwK : x * y * x⁻¹ ∈ K := (show (w : G) = x * y * x⁻¹ from hwy) ▸ w.2
    have hyK : y ∈ K := by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hx) hwK) hx
    refine ⟨⟨y, hyK⟩, ?_, rfl⟩
    have hweq : (⟨x, hx⟩ * ⟨y, hyK⟩ * ⟨x, hx⟩⁻¹ : K) = w := Subtype.ext hwy.symm
    have hfw : f (⟨x, hx⟩ * ⟨y, hyK⟩ * ⟨x, hx⟩⁻¹) = 1 := hweq ▸ hw
    rw [map_mul, map_mul, map_inv] at hfw
    change f ⟨y, hyK⟩ = 1
    calc f ⟨y, hyK⟩ = (f ⟨x, hx⟩)⁻¹ * (f ⟨x, hx⟩ * f ⟨y, hyK⟩ * (f ⟨x, hx⟩)⁻¹) * f ⟨x, hx⟩ := by
          group
      _ = 1 := by rw [hfw]; group

private lemma unitaryEquiv_neg_one :
    Quaternion.unitaryEquivSpecialUnitaryGroup (-1) = torusHom (-1) := by
  ext i j
  rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, coe_torusHom,
    Unitary.coe_neg, OneMemClass.coe_one, map_neg, map_one]
  fin_cases i <;> fin_cases j <;>
    simp [torusMatrix_apply_zero_zero, torusMatrix_apply_one_one,
      torusMatrix_apply_zero_one, torusMatrix_apply_one_zero]

end Helpers

/-! ### Section 2: `Pin(2)`, Cyclic Subgroups, and Binary Dihedral Subgroups in `SU(2)` -/

section Pin2AndCyclic

/-- The normalizer of the maximal torus in $\mathrm{SU}(2)$:
$\mathrm{Pin}(2) = N_{\mathrm{SU}(2)}(T_{\mathrm{SU}(2)}) =
T_{\mathrm{SU}(2)} \sqcup w T_{\mathrm{SU}(2)}$. -/
noncomputable def pin2Subgroup : Subgroup SU2 :=
  Subgroup.normalizer (torus : Set SU2)

/-- Unfolding characterization of `Matrix.pin2Subgroup`. -/
theorem pin2Subgroup_def :
    pin2Subgroup = Subgroup.normalizer (torus : Set SU2) := by
  rfl

/-- Membership in `Matrix.pin2Subgroup`: either $g \in T_{\mathrm{SU}(2)}$ or
$w^{-1} g \in T_{\mathrm{SU}(2)}$. -/
@[simp, grind =]
theorem mem_pin2Subgroup_iff {g : SU2} :
    g ∈ pin2Subgroup ↔ g ∈ torus ∨ weylElement⁻¹ * g ∈ torus :=
  mem_normalizer_torus_iff

/-- Decomposition $\mathrm{Pin}(2) = T_{\mathrm{SU}(2)} \sqcup w T_{\mathrm{SU}(2)}$ as a subgroup
join. -/
theorem pin2Subgroup_eq_sup :
    pin2Subgroup = torus ⊔ Subgroup.zpowers weylElement :=
  normalizer_torus

/-- The maximal torus `TauCeti.SU2.torus` is contained in `Matrix.pin2Subgroup`. -/
theorem torus_le_pin2Subgroup : torus ≤ pin2Subgroup :=
  Subgroup.le_normalizer

/-- The Weyl element lies in `Matrix.pin2Subgroup`. -/
theorem weylElement_mem_pin2Subgroup : weylElement ∈ pin2Subgroup :=
  weylElement_mem_normalizer

/-- The central involution $-I_2$ lies in `Matrix.pin2Subgroup`. -/
theorem torusHom_neg_one_mem_pin2Subgroup : torusHom (-1) ∈ pin2Subgroup :=
  torus_le_pin2Subgroup (torusHom_mem_torus (-1))

/-- `Matrix.pin2Subgroup` is a closed subgroup of $\mathrm{SU}(2)$. -/
theorem isClosed_pin2Subgroup : IsClosed (pin2Subgroup : Set SU2) := by
  have htor_eq : (torus : Set SU2) = Set.range torusHom := by
    ext g; exact mem_torus_iff_exists_torusHom
  have htor : IsClosed (torus : Set SU2) := by
    rw [htor_eq]; exact (isCompact_range continuous_torusHom).isClosed
  exact Subgroup.isClosed_normalizer htor

/-- `Matrix.pin2Subgroup` is compact in the subspace topology from $\mathrm{SU}(2)$. -/
instance instCompactSpacePin2Subgroup : CompactSpace pin2Subgroup :=
  isCompact_iff_compactSpace.mp isClosed_pin2Subgroup.isCompact

private lemma off_torus_sq_eq_neg_one {g : SU2} (hg : weylElement⁻¹ * g ∈ torus) :
    g ^ 2 = torusHom (-1) := by
  obtain ⟨z, hz⟩ := mem_torus_iff_exists_torusHom.mp hg
  have hg_eq : g = weylElement * torusHom z := by
    calc g = weylElement * (weylElement⁻¹ * g) := by group
      _ = weylElement * torusHom z := by rw [hz]
  rw [hg_eq, pow_two]
  calc
    (weylElement * torusHom z) * (weylElement * torusHom z)
      = weylElement * (torusHom z * weylElement) * torusHom z := by group
    _ = weylElement * (weylElement * torusHom z⁻¹) * torusHom z := by
          have h := weylElement_mul_torusHom z⁻¹; rw [inv_inv] at h; rw [h]
    _ = weylElement ^ 2 := by
          rw [mul_assoc, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, ← pow_two]
    _ = torusHom (-1) := by
          have h := weylElement_inv_sq_eq_torusHom_neg_one
          have hinv : weylElement ^ 2 = (weylElement⁻¹ ^ 2)⁻¹ := by group
          rw [hinv, h, ← map_inv]; congr 1; ext; simp

/-- Every element of `Matrix.pin2Subgroup` outside `TauCeti.SU2.torus` has fourth power equal to
$1$. -/
theorem pow_four_eq_one_of_mem_pin2Subgroup_notMem_torus {g : SU2}
    (hpin : g ∈ pin2Subgroup) (htor : g ∉ torus) : g ^ 4 = 1 := by
  have hcos : weylElement⁻¹ * g ∈ torus := (mem_pin2Subgroup_iff.mp hpin).resolve_left htor
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, off_torus_sq_eq_neg_one hcos,
    ← map_pow, neg_sq, one_pow, map_one]

/-- The cyclic subgroup $C_n \le T_{\mathrm{SU}(2)}$ of order $n$ ($n \ge 1$), generated by
$\mathrm{diag}(e^{2\pi i / n}, e^{-2\pi i / n})$. -/
noncomputable def su2CyclicSubgroup (n : ℕ) [NeZero n] : Subgroup SU2 :=
  (torusHom.comp (ZMod.toCircle (N := n)).toMonoidHom).range

/-- Unfolding characterization of `Matrix.su2CyclicSubgroup`. -/
theorem su2CyclicSubgroup_def (n : ℕ) [NeZero n] :
    su2CyclicSubgroup n = (torusHom.comp (ZMod.toCircle (N := n)).toMonoidHom).range := by
  rfl

/-- Membership criterion for `Matrix.su2CyclicSubgroup`. -/
@[simp, grind =]
theorem mem_su2CyclicSubgroup_iff (n : ℕ) [NeZero n] {g : SU2} :
    g ∈ su2CyclicSubgroup n ↔ ∃ j : ZMod n, torusHom (ZMod.toCircle j) = g := by
  rw [su2CyclicSubgroup_def, MonoidHom.mem_range]
  simp only [MonoidHom.coe_comp, Function.comp_apply, AddChar.toMonoidHom_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.toAdd, hj⟩, fun ⟨j, hj⟩ ↦ ⟨Multiplicative.ofAdd j, hj⟩⟩

/-- `Matrix.su2CyclicSubgroup n` is contained in the maximal torus `TauCeti.SU2.torus`. -/
theorem su2CyclicSubgroup_le_torus (n : ℕ) [NeZero n] : su2CyclicSubgroup n ≤ torus := by
  intro g hg
  obtain ⟨j, rfl⟩ := (mem_su2CyclicSubgroup_iff n).mp hg
  exact torusHom_mem_torus _

/-- Canonical isomorphism `Multiplicative (ZMod n) ≃* su2CyclicSubgroup n`. -/
noncomputable def su2CyclicSubgroupEquiv (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) ≃* su2CyclicSubgroup n :=
  MulEquiv.ofBijective
    ((torusHom.comp (ZMod.toCircle (N := n)).toMonoidHom).rangeRestrict)
    ⟨fun a b h ↦ by
      have ha : torusHom (ZMod.toCircle a.toAdd) = torusHom (ZMod.toCircle b.toAdd) :=
        congrArg Subtype.val h
      exact Multiplicative.toAdd.injective (ZMod.injective_toCircle (torusHom_injective ha)),
     (torusHom.comp (ZMod.toCircle (N := n)).toMonoidHom).rangeRestrict_surjective⟩

/-- `Matrix.su2CyclicSubgroup n` is finite for every nonzero $n$. -/
instance instFiniteSU2CyclicSubgroup (n : ℕ) [NeZero n] : Finite (su2CyclicSubgroup n) :=
  Finite.of_equiv _ (su2CyclicSubgroupEquiv n).toEquiv

/-- `Matrix.su2CyclicSubgroup n` is a cyclic group. -/
instance instIsCyclicSU2CyclicSubgroup (n : ℕ) [NeZero n] : IsCyclic (su2CyclicSubgroup n) :=
  isCyclic_of_surjective (su2CyclicSubgroupEquiv n).toMonoidHom
    (su2CyclicSubgroupEquiv n).surjective

/-- `Matrix.su2CyclicSubgroup n` is closed in $\mathrm{SU}(2)$. -/
theorem isClosed_su2CyclicSubgroup (n : ℕ) [NeZero n] :
    IsClosed (su2CyclicSubgroup n : Set SU2) :=
  isClosed_of_finite_subgroup (su2CyclicSubgroup n)

/-- Exact cardinality $|C_n| = n$ in $\mathrm{SU}(2)$. -/
theorem natCard_su2CyclicSubgroup (n : ℕ) [NeZero n] : Nat.card (su2CyclicSubgroup n) = n := by
  rw [← Nat.card_congr (su2CyclicSubgroupEquiv n).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

/-- The central involution $-I_2$ belongs to every even-order cyclic subgroup $C_{2n}$. -/
theorem torusHom_neg_one_mem_su2CyclicSubgroup_two_mul (n : ℕ) [NeZero n] :
    torusHom (-1) ∈ su2CyclicSubgroup (2 * n) := by
  rw [mem_su2CyclicSubgroup_iff]
  refine ⟨(n : ZMod (2 * n)), ?_⟩
  congr 1; apply Subtype.ext; simp [ZMod.coe_toCircle_natCast_self]

/-- `TauCeti.SU2.binaryDihedralSubgroup n` is closed in $\mathrm{SU}(2)$. -/
theorem isClosed_binaryDihedralSubgroup (n : ℕ) [NeZero n] :
    IsClosed (binaryDihedralSubgroup n : Set SU2) :=
  isClosed_of_finite_subgroup (binaryDihedralSubgroup n)

/-- The maximal cyclic rotation subgroup of `TauCeti.SU2.binaryDihedralSubgroup n` is
`Matrix.su2CyclicSubgroup (2 * n)`. -/
theorem su2CyclicSubgroup_two_mul_le_binaryDihedralSubgroup (n : ℕ) [NeZero n] :
    su2CyclicSubgroup (2 * n) ≤ binaryDihedralSubgroup n := by
  intro g hg
  obtain ⟨j, rfl⟩ := (mem_su2CyclicSubgroup_iff (2 * n)).mp hg
  rw [← binaryDihedralHom_a]
  exact binaryDihedralHom_mem_binaryDihedralSubgroup n (QuaternionGroup.a j)

/-- Intersection of `TauCeti.SU2.binaryDihedralSubgroup n` with `TauCeti.SU2.torus` equals
`Matrix.su2CyclicSubgroup (2 * n)`. -/
theorem binaryDihedralSubgroup_inf_torus (n : ℕ) [NeZero n] :
    binaryDihedralSubgroup n ⊓ torus = su2CyclicSubgroup (2 * n) := by
  refine le_antisymm ?_ (le_inf (su2CyclicSubgroup_two_mul_le_binaryDihedralSubgroup n)
    (su2CyclicSubgroup_le_torus (2 * n)))
  intro g hg
  rcases Subgroup.mem_inf.mp hg with ⟨hgQ, htor⟩
  rw [binaryDihedralSubgroup_eq_range, MonoidHom.mem_range] at hgQ
  rcases hgQ with ⟨x, rfl⟩
  cases x with
  | a i => exact (mem_su2CyclicSubgroup_iff (2 * n)).mpr ⟨i, (binaryDihedralHom_a n i).symm⟩
  | xa i =>
    have hcontra : weylElement⁻¹ ∈ torus := by
      have hmem := mul_mem htor (inv_mem (torusHom_mem_torus (ZMod.toCircle i)))
      simpa [binaryDihedralHom_xa, mul_assoc] using hmem
    exact (weylElement_notMem_torus (inv_mem_iff.mp hcontra)).elim

/-- Every binary dihedral subgroup $Q_{4n}$ lies in $\mathrm{Pin}(2)$. -/
theorem binaryDihedralSubgroup_le_pin2Subgroup (n : ℕ) [NeZero n] :
    binaryDihedralSubgroup n ≤ pin2Subgroup := by
  rw [binaryDihedralSubgroup_eq_closure, Subgroup.closure_le, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  refine ⟨?_, mem_pin2Subgroup_iff.mpr (Or.inr ?_)⟩
  · rw [binaryDihedralRotation_def]
    exact torus_le_pin2Subgroup (torusHom_mem_torus _)
  · rw [← sq, weylElement_inv_sq_eq_torusHom_neg_one]
    exact torusHom_mem_torus (-1)

/-- The central involution $-I_2$ belongs to every binary dihedral subgroup $Q_{4n}$. -/
@[simp]
theorem torusHom_neg_one_mem_binaryDihedralSubgroup (n : ℕ) [NeZero n] :
    torusHom (-1) ∈ binaryDihedralSubgroup n :=
  su2CyclicSubgroup_two_mul_le_binaryDihedralSubgroup n
    (torusHom_neg_one_mem_su2CyclicSubgroup_two_mul n)

private lemma binaryDihedralRotation_two_mul_sq (n : ℕ) [NeZero n] :
    binaryDihedralRotation (2 * n) ^ 2 = binaryDihedralRotation n := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [binaryDihedralRotation_def, binaryDihedralRotation_def, ← map_pow]
  congr 1; apply Subtype.ext
  rw [Circle.coe_pow, sq]
  have h1 := ZMod.toCircle_natCast (N := 2 * (2 * n)) 1
  have h2 := ZMod.toCircle_natCast (N := 2 * n) 1
  simp only [Nat.cast_one, Nat.cast_mul, Nat.cast_two] at h1 h2
  rw [h1, h2, ← Complex.exp_add]
  congr 1; field_simp [hn]; ring

/-- Every binary dihedral subgroup $Q_{4n}$ is contained in $Q_{8n}$. -/
theorem binaryDihedralSubgroup_le_two_mul (n : ℕ) [NeZero n] :
    binaryDihedralSubgroup n ≤ binaryDihedralSubgroup (2 * n) := by
  rw [binaryDihedralSubgroup_eq_closure, Subgroup.closure_le, Set.insert_subset_iff,
    Set.singleton_subset_iff, ← binaryDihedralRotation_two_mul_sq n]
  exact ⟨pow_mem (binaryDihedralRotation_mem_binaryDihedralSubgroup (2 * n)) 2,
    inv_mem (weylElement_mem_binaryDihedralSubgroup (2 * n))⟩

/-- At $n = 1$, the binary dihedral subgroup $Q_4 = \langle w^{-1} \rangle$ of order $4$ is
conjugate in $\mathrm{SU}(2)$ to the cyclic torus subgroup $C_4$. -/
theorem binaryDihedralSubgroup_one_conj_su2CyclicSubgroup_four :
    ∃ g : SU2, (binaryDihedralSubgroup 1).map (MulAut.conj g).toMonoidHom =
      su2CyclicSubgroup 4 := by
  let u : unitary ℍ[ℝ] :=
    ⟨⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩,
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
        (by rw [Quaternion.normSq_def']; norm_num)⟩
  let g : SU2 := Quaternion.unitaryEquivSpecialUnitaryGroup u⁻¹
  refine ⟨g, ?_⟩
  have hrot1 : binaryDihedralRotation 1 = torusHom (-1) := by
    rw [binaryDihedralRotation_def]
    congr 1; apply Subtype.ext
    simpa using ZMod.coe_toCircle_natCast_self 1
  have hrot2 : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI =
      binaryDihedralRotation 2 := by
    have h := Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation 2
    have hi : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by
      ext <;> simp [Quaternion.coe_binaryDihedralUnitaryRotation, Quaternion.coe_unitI,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
    rwa [hi] at h
  have hconjJ : u⁻¹ * Quaternion.unitJ * u = Quaternion.unitI := by
    ext <;> simp [u, ← Unitary.star_eq_inv, Quaternion.coe_unitI, Quaternion.coe_unitJ]; norm_num
  have hconjW : g * weylElement⁻¹ * g⁻¹ = binaryDihedralRotation 2 := by
    rw [← Quaternion.unitaryEquivSpecialUnitaryGroup_unitJ, ← hrot2]
    simp only [g, ← map_inv, ← map_mul, inv_inv, hconjJ]
  have hconjNeg : g * torusHom (-1) * g⁻¹ = torusHom (-1) := by
    rw [← unitaryEquiv_neg_one, ← map_inv, ← map_mul, ← map_mul]
    congr 1; ext <;> simp
  have hle : (binaryDihedralSubgroup 1).map (MulAut.conj g).toMonoidHom ≤
      su2CyclicSubgroup 4 := by
    rw [binaryDihedralSubgroup_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, rfl | rfl, rfl⟩
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hrot1, hconjNeg]
      exact torusHom_neg_one_mem_su2CyclicSubgroup_two_mul 2
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hconjW,
        binaryDihedralRotation_def]
      exact (mem_su2CyclicSubgroup_iff 4).mpr ⟨1, rfl⟩
  have hcard : Nat.card ((binaryDihedralSubgroup 1).map (MulAut.conj g).toMonoidHom) = 4 := by
    have e := Subgroup.equivMapOfInjective (binaryDihedralSubgroup 1)
      (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
    rw [← Nat.card_congr e.toEquiv, natCard_binaryDihedralSubgroup]
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard, natCard_su2CyclicSubgroup])

end Pin2AndCyclic

/-! ### Section 3: Binary Tetrahedral and Binary Octahedral Subgroups -/

section BinaryTetAndOct

/-- The binary tetrahedral group $\widetilde{A}_4 \le \mathrm{SU}(2)$ of order $24$, image of the
$24$ Hurwitz unit quaternions under `Quaternion.unitaryEquivSpecialUnitaryGroup`. -/
noncomputable def binaryTetrahedralSU2 : Subgroup SU2 :=
  Quaternion.binaryTetrahedralSubgroup.map
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom

/-- Unfolding characterization of `Matrix.binaryTetrahedralSU2`. -/
theorem binaryTetrahedralSU2_def :
    binaryTetrahedralSU2 =
      Quaternion.binaryTetrahedralSubgroup.map
        Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := by
  rfl

/-- Membership criterion for `Matrix.binaryTetrahedralSU2`. -/
@[simp, grind =]
theorem mem_binaryTetrahedralSU2_iff {g : SU2} :
    g ∈ binaryTetrahedralSU2 ↔
      Quaternion.unitaryEquivSpecialUnitaryGroup.symm g ∈
        Quaternion.binaryTetrahedralSubgroup := by
  rw [binaryTetrahedralSU2_def, Subgroup.mem_map]
  exact ⟨fun ⟨q, hq, hqg⟩ ↦ by simpa [← hqg] using hq,
    fun h ↦ ⟨_, h, MulEquiv.apply_symm_apply _ g⟩⟩

/-- The binary octahedral group $\widetilde{\Sigma}_4 \le \mathrm{SU}(2)$ of order $48$. -/
noncomputable def binaryOctahedralSU2 : Subgroup SU2 :=
  Quaternion.binaryOctahedralSubgroup.map
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom

/-- Unfolding characterization of `Matrix.binaryOctahedralSU2`. -/
theorem binaryOctahedralSU2_def :
    binaryOctahedralSU2 =
      Quaternion.binaryOctahedralSubgroup.map
        Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := by
  rfl

/-- Membership criterion for `Matrix.binaryOctahedralSU2`. -/
@[simp, grind =]
theorem mem_binaryOctahedralSU2_iff {g : SU2} :
    g ∈ binaryOctahedralSU2 ↔
      Quaternion.unitaryEquivSpecialUnitaryGroup.symm g ∈
        Quaternion.binaryOctahedralSubgroup := by
  rw [binaryOctahedralSU2_def, Subgroup.mem_map]
  exact ⟨fun ⟨q, hq, hqg⟩ ↦ by simpa [← hqg] using hq,
    fun h ↦ ⟨_, h, MulEquiv.apply_symm_apply _ g⟩⟩

/-- Canonical isomorphism `Quaternion.binaryTetrahedralSubgroup ≃* binaryTetrahedralSU2`. -/
noncomputable def binaryTetrahedralEquiv :
    Quaternion.binaryTetrahedralSubgroup ≃* binaryTetrahedralSU2 :=
  Quaternion.unitaryEquivSpecialUnitaryGroup.subgroupMap
    Quaternion.binaryTetrahedralSubgroup

/-- Canonical isomorphism `Quaternion.binaryOctahedralSubgroup ≃* binaryOctahedralSU2`. -/
noncomputable def binaryOctahedralEquiv :
    Quaternion.binaryOctahedralSubgroup ≃* binaryOctahedralSU2 :=
  Quaternion.unitaryEquivSpecialUnitaryGroup.subgroupMap
    Quaternion.binaryOctahedralSubgroup

/-- `Matrix.binaryTetrahedralSU2` is finite. -/
instance instFiniteBinaryTetrahedralSU2 : Finite binaryTetrahedralSU2 :=
  Finite.of_equiv _ binaryTetrahedralEquiv.toEquiv

/-- `Matrix.binaryOctahedralSU2` is finite. -/
instance instFiniteBinaryOctahedralSU2 : Finite binaryOctahedralSU2 :=
  Finite.of_equiv _ binaryOctahedralEquiv.toEquiv

/-- `Matrix.binaryTetrahedralSU2` is closed in $\mathrm{SU}(2)$. -/
theorem isClosed_binaryTetrahedralSU2 : IsClosed (binaryTetrahedralSU2 : Set SU2) :=
  isClosed_of_finite_subgroup binaryTetrahedralSU2

/-- `Matrix.binaryOctahedralSU2` is closed in $\mathrm{SU}(2)$. -/
theorem isClosed_binaryOctahedralSU2 : IsClosed (binaryOctahedralSU2 : Set SU2) :=
  isClosed_of_finite_subgroup binaryOctahedralSU2

/-- Exact cardinality $|\widetilde{A}_4| = 24$. -/
theorem natCard_binaryTetrahedralSU2 : Nat.card binaryTetrahedralSU2 = 24 := by
  rw [← Nat.card_congr binaryTetrahedralEquiv.toEquiv, Quaternion.natCard_binaryTetrahedralSubgroup]

/-- Exact cardinality $|\widetilde{\Sigma}_4| = 48$. -/
theorem natCard_binaryOctahedralSU2 : Nat.card binaryOctahedralSU2 = 48 := by
  rw [← Nat.card_congr binaryOctahedralEquiv.toEquiv, Quaternion.natCard_binaryOctahedralSubgroup]

/-- The quaternion group $Q_8$ (`binaryDihedralSubgroup 2`) lies in `binaryTetrahedralSU2`. -/
theorem binaryDihedralSubgroup_two_le_binaryTetrahedralSU2 :
    binaryDihedralSubgroup 2 ≤ binaryTetrahedralSU2 := by
  intro g hg
  rw [mem_binaryTetrahedralSU2_iff]
  apply Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
  rw [Quaternion.mem_binaryDihedralUnitarySubgroup_iff, MulEquiv.apply_symm_apply]
  exact hg

/-- `Matrix.binaryTetrahedralSU2` is a subgroup of `Matrix.binaryOctahedralSU2`. -/
theorem binaryTetrahedralSU2_le_binaryOctahedralSU2 :
    binaryTetrahedralSU2 ≤ binaryOctahedralSU2 :=
  Subgroup.map_mono Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup

/-- The central involution $-I_2$ belongs to `Matrix.binaryTetrahedralSU2`. -/
theorem torusHom_neg_one_mem_binaryTetrahedralSU2 :
    torusHom (-1) ∈ binaryTetrahedralSU2 :=
  binaryDihedralSubgroup_two_le_binaryTetrahedralSU2
    (torusHom_neg_one_mem_binaryDihedralSubgroup 2)

/-- The central involution $-I_2$ belongs to `Matrix.binaryOctahedralSU2`. -/
theorem torusHom_neg_one_mem_binaryOctahedralSU2 :
    torusHom (-1) ∈ binaryOctahedralSU2 :=
  binaryTetrahedralSU2_le_binaryOctahedralSU2 torusHom_neg_one_mem_binaryTetrahedralSU2

/-- The octahedral generator $(1 + i)/\sqrt{2}$ inside $\mathrm{SU}(2)$. -/
noncomputable def octahedralGenSU2 : SU2 :=
  Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.octahedralGen

/-- Unfolding characterization of `Matrix.octahedralGenSU2`. -/
theorem octahedralGenSU2_def :
    octahedralGenSU2 = Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.octahedralGen := by
  rfl

/-- `Matrix.octahedralGenSU2` belongs to `Matrix.binaryOctahedralSU2`. -/
theorem octahedralGenSU2_mem_binaryOctahedralSU2 : octahedralGenSU2 ∈ binaryOctahedralSU2 := by
  rw [octahedralGenSU2_def, binaryOctahedralSU2_def]
  exact ⟨Quaternion.octahedralGen, Quaternion.octahedralGen_mem_binaryOctahedralSubgroup, rfl⟩

/-- $\widetilde{A}_4 \trianglelefteq \widetilde{\Sigma}_4$ inside $\mathrm{SU}(2)$:
`Matrix.binaryOctahedralSU2` normalizes `Matrix.binaryTetrahedralSU2`. -/
theorem binaryOctahedralSU2_le_normalizer_binaryTetrahedralSU2 :
    binaryOctahedralSU2 ≤ Subgroup.normalizer (binaryTetrahedralSU2 : Set SU2) := by
  have hnorm : Quaternion.binaryOctahedralSubgroup ≤
      Subgroup.normalizer (Quaternion.binaryTetrahedralSubgroup : Set (unitary ℍ[ℝ])) := by
    rw [← Quaternion.map_ker_binaryOctahedralSignHom]
    exact subgroup_le_normalizer_map_ker Quaternion.binaryOctahedralSubgroup
      Quaternion.binaryOctahedralSignHom
  have hmap := Subgroup.map_equiv_normalizer_eq Quaternion.binaryTetrahedralSubgroup
    Quaternion.unitaryEquivSpecialUnitaryGroup
  rw [← binaryTetrahedralSU2_def] at hmap
  rw [binaryOctahedralSU2_def]
  rintro g ⟨q, hq, rfl⟩
  have hmem : Quaternion.unitaryEquivSpecialUnitaryGroup q ∈
      (Subgroup.normalizer (Quaternion.binaryTetrahedralSubgroup : Set (unitary ℍ[ℝ]))).map
        Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom :=
    ⟨q, hnorm hq, rfl⟩
  rwa [hmap] at hmem

/-- $Q_8 \trianglelefteq \widetilde{\Sigma}_4$ inside $\mathrm{SU}(2)$:
`Matrix.binaryOctahedralSU2` normalizes `TauCeti.SU2.binaryDihedralSubgroup 2`. -/
theorem binaryOctahedralSU2_le_normalizer_binaryDihedralSubgroup_two :
    binaryOctahedralSU2 ≤ Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2) := by
  have hQ8_tet : Quaternion.binaryTetrahedralSubgroup ≤
      Subgroup.normalizer (Quaternion.binaryDihedralUnitarySubgroup 2 : Set (unitary ℍ[ℝ])) := by
    rw [← Quaternion.map_ker_binaryTetrahedralCubicHom]
    exact subgroup_le_normalizer_map_ker Quaternion.binaryTetrahedralSubgroup
      Quaternion.binaryTetrahedralCubicHom
  have hrot : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by
    ext <;> simp [Quaternion.coe_binaryDihedralUnitaryRotation, Quaternion.coe_unitI,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hconj_oct : ∀ y ∈ Quaternion.binaryDihedralUnitarySubgroup 2,
      Quaternion.octahedralGen * y * Quaternion.octahedralGen⁻¹ ∈
        Quaternion.binaryDihedralUnitarySubgroup 2 := by
    intro y hy
    rw [Quaternion.binaryDihedralUnitarySubgroup_eq_closure 2] at hy
    refine Subgroup.closure_induction (p := fun y _ ↦
      Quaternion.octahedralGen * y * Quaternion.octahedralGen⁻¹ ∈
        Quaternion.binaryDihedralUnitarySubgroup 2) ?_ ?_ ?_ ?_ hy
    · rintro z (rfl | rfl)
      · have heq : Quaternion.octahedralGen * Quaternion.binaryDihedralUnitaryRotation 2 *
            Quaternion.octahedralGen⁻¹ = Quaternion.unitI := by
          rw [hrot]
          ext <;>
          · simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
              Quaternion.coe_octahedralGen, Quaternion.coe_unitI,
              Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
              Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [heq, ← hrot]; exact Quaternion.binaryDihedralUnitaryRotation_mem 2
      · have heq : Quaternion.octahedralGen * Quaternion.unitJ * Quaternion.octahedralGen⁻¹ =
            Quaternion.unitK := by
          ext <;>
          · simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
              Quaternion.coe_octahedralGen, Quaternion.coe_unitJ, Quaternion.coe_unitK,
              Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
              Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [heq, show Quaternion.unitK = Quaternion.unitI * Quaternion.unitJ by
          ext <;> simp [Quaternion.coe_unitI, Quaternion.coe_unitJ, Quaternion.coe_unitK], ← hrot]
        exact mul_mem (Quaternion.binaryDihedralUnitaryRotation_mem 2)
          (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2)
    · simp
    · intro a b _ _ ha hb
      rw [show Quaternion.octahedralGen * (a * b) * Quaternion.octahedralGen⁻¹ =
          (Quaternion.octahedralGen * a * Quaternion.octahedralGen⁻¹) *
            (Quaternion.octahedralGen * b * Quaternion.octahedralGen⁻¹) by group]
      exact mul_mem ha hb
    · intro a _ ha
      rw [show Quaternion.octahedralGen * a⁻¹ * Quaternion.octahedralGen⁻¹ =
          (Quaternion.octahedralGen * a * Quaternion.octahedralGen⁻¹)⁻¹ by group]
      exact inv_mem ha
  have hoct_norm : Quaternion.octahedralGen ∈
      Subgroup.normalizer (Quaternion.binaryDihedralUnitarySubgroup 2 : Set (unitary ℍ[ℝ])) := by
    rw [Subgroup.mem_normalizer_iff]
    refine fun y ↦ ⟨hconj_oct y, fun hy ↦ ?_⟩
    have hi : Quaternion.unitI ∈ Quaternion.binaryDihedralUnitarySubgroup 2 :=
      hrot ▸ Quaternion.binaryDihedralUnitaryRotation_mem 2
    have hmem := mul_mem (mul_mem (inv_mem hi) hy) hi
    rw [show Quaternion.unitI⁻¹ *
        (Quaternion.octahedralGen * y * Quaternion.octahedralGen⁻¹) * Quaternion.unitI =
        Quaternion.octahedralGen⁻¹ * y * Quaternion.octahedralGen by
      rw [← Quaternion.octahedralGen_sq, sq]; group] at hmem
    simpa [mul_assoc] using hconj_oct _ hmem
  have hQ8_oct : Quaternion.binaryOctahedralSubgroup ≤
      Subgroup.normalizer (Quaternion.binaryDihedralUnitarySubgroup 2 : Set (unitary ℍ[ℝ])) := by
    intro x hx
    rcases Quaternion.mem_binaryOctahedralSubgroup_iff.mp hx with hx | hx
    · exact hQ8_tet hx
    · rw [show x = (x * Quaternion.octahedralGen⁻¹) * Quaternion.octahedralGen by group]
      exact mul_mem (hQ8_tet hx) hoct_norm
  have hQ8_map : (Quaternion.binaryDihedralUnitarySubgroup 2).map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom = binaryDihedralSubgroup 2 := by
    ext g
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      Quaternion.mem_binaryDihedralUnitarySubgroup_iff]
    exact ⟨fun ⟨q, hq, hqg⟩ ↦ hqg ▸ hq, fun hg ↦
      ⟨Quaternion.unitaryEquivSpecialUnitaryGroup.symm g,
        by simpa using hg, MulEquiv.apply_symm_apply _ g⟩⟩
  have hmap := Subgroup.map_equiv_normalizer_eq (Quaternion.binaryDihedralUnitarySubgroup 2)
    Quaternion.unitaryEquivSpecialUnitaryGroup
  rw [hQ8_map] at hmap
  rw [binaryOctahedralSU2_def]
  rintro g ⟨q, hq, rfl⟩
  exact hmap ▸ ⟨q, hQ8_oct hq, rfl⟩

end BinaryTetAndOct

/-! ### Section 4: Binary Icosahedral Subgroup $\widetilde{A}_5 = 2I$ in `SU(2)` -/

section BinaryIcosahedral

/-- The binary icosahedral group $\widetilde{A}_5 = 2I \le \mathrm{SU}(2)$ of order $120$,
image of `Quaternion.binaryIcosahedralSubgroup` under
`Quaternion.unitaryEquivSpecialUnitaryGroup`. -/
noncomputable def binaryIcosahedralSU2 : Subgroup SU2 :=
  Quaternion.binaryIcosahedralSubgroup.map
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom

/-- Unfolding characterization of `Matrix.binaryIcosahedralSU2`. -/
theorem binaryIcosahedralSU2_def :
    binaryIcosahedralSU2 =
      Quaternion.binaryIcosahedralSubgroup.map
        Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := by
  rfl

/-- Membership criterion for `Matrix.binaryIcosahedralSU2`. -/
@[simp, grind =]
theorem mem_binaryIcosahedralSU2_iff {g : SU2} :
    g ∈ binaryIcosahedralSU2 ↔
      Quaternion.unitaryEquivSpecialUnitaryGroup.symm g ∈
        Quaternion.binaryIcosahedralSubgroup := by
  rw [binaryIcosahedralSU2_def, Subgroup.mem_map]
  exact ⟨fun ⟨q, hq, hqg⟩ ↦ by simpa [← hqg] using hq,
    fun h ↦ ⟨_, h, MulEquiv.apply_symm_apply _ g⟩⟩

/-- Canonical isomorphism `Quaternion.binaryIcosahedralSubgroup ≃* binaryIcosahedralSU2`. -/
noncomputable def binaryIcosahedralEquiv :
    Quaternion.binaryIcosahedralSubgroup ≃* binaryIcosahedralSU2 :=
  Quaternion.unitaryEquivSpecialUnitaryGroup.subgroupMap
    Quaternion.binaryIcosahedralSubgroup

/-- `Matrix.binaryIcosahedralSU2` is finite. -/
instance instFiniteBinaryIcosahedralSU2 : Finite binaryIcosahedralSU2 :=
  Finite.of_equiv _ binaryIcosahedralEquiv.toEquiv

/-- `Matrix.binaryIcosahedralSU2` is closed in $\mathrm{SU}(2)$. -/
theorem isClosed_binaryIcosahedralSU2 : IsClosed (binaryIcosahedralSU2 : Set SU2) :=
  isClosed_of_finite_subgroup binaryIcosahedralSU2

/-- Exact cardinality $|2I| = 120$. -/
theorem natCard_binaryIcosahedralSU2 : Nat.card binaryIcosahedralSU2 = 120 := by
  rw [← Nat.card_congr binaryIcosahedralEquiv.toEquiv, Quaternion.natCard_binaryIcosahedralSubgroup]

/-- `Matrix.binaryTetrahedralSU2` is a subgroup of `Matrix.binaryIcosahedralSU2`. -/
theorem binaryTetrahedralSU2_le_binaryIcosahedralSU2 :
    binaryTetrahedralSU2 ≤ binaryIcosahedralSU2 :=
  Subgroup.map_mono Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup

/-- The quaternion group $Q_8$ (`binaryDihedralSubgroup 2`) lies in `binaryIcosahedralSU2`. -/
theorem binaryDihedralSubgroup_two_le_binaryIcosahedralSU2 :
    binaryDihedralSubgroup 2 ≤ binaryIcosahedralSU2 :=
  binaryTetrahedralSU2_le_binaryIcosahedralSU2.trans'
    binaryDihedralSubgroup_two_le_binaryTetrahedralSU2

/-- The central involution $-I_2$ belongs to `Matrix.binaryIcosahedralSU2`. -/
theorem torusHom_neg_one_mem_binaryIcosahedralSU2 :
    torusHom (-1) ∈ binaryIcosahedralSU2 :=
  binaryTetrahedralSU2_le_binaryIcosahedralSU2 torusHom_neg_one_mem_binaryTetrahedralSU2

/-- The order-$5$ golden generator $(((\sqrt{5} - 1) + (\sqrt{5} + 1) i + 2 j) / 4)$ inside
$\mathrm{SU}(2)$. -/
noncomputable def icosahedralGenSU2 : SU2 :=
  Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen

/-- Unfolding characterization of `Matrix.icosahedralGenSU2`. -/
theorem icosahedralGenSU2_def :
    icosahedralGenSU2 = Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen := by
  rfl

/-- `Matrix.icosahedralGenSU2` belongs to `Matrix.binaryIcosahedralSU2`. -/
theorem icosahedralGenSU2_mem_binaryIcosahedralSU2 : icosahedralGenSU2 ∈ binaryIcosahedralSU2 := by
  rw [icosahedralGenSU2_def, binaryIcosahedralSU2_def]
  exact ⟨Quaternion.icosahedralGen, Quaternion.icosahedralGen_mem_binaryIcosahedralSubgroup, rfl⟩

/-- `Matrix.icosahedralGenSU2` has fifth power equal to $1$. -/
@[simp]
theorem icosahedralGenSU2_pow_five : icosahedralGenSU2 ^ 5 = 1 := by
  rw [icosahedralGenSU2_def, ← map_pow, Quaternion.icosahedralGen_pow_five, map_one]

private lemma unitary_quat_sq (q : unitary ℍ[ℝ]) :
    (q : ℍ[ℝ]) ^ 2 = (2 * (q : ℍ[ℝ]).re) • (q : ℍ[ℝ]) - 1 := by
  have hns : (q : ℍ[ℝ]).re ^ 2 + (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 +
      (q : ℍ[ℝ]).imK ^ 2 = 1 := by
    have h := (Quaternion.mem_unitary_iff_normSq_eq_one (q : ℍ[ℝ])).mp q.2
    simpa [Quaternion.normSq_def', sq] using h
  ext <;> simp [sq] <;> linarith

private lemma unitary_quat_pow_eq_of_re (q : unitary ℍ[ℝ]) :
    ((q : ℍ[ℝ]).re = 1 / 2 → q = (-1) * (q ^ 2) ^ 2) ∧
    ((q : ℍ[ℝ]).re = -1 / 2 → q = (q ^ 2) ^ 2) ∧
    (((q : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4 ∨ (q : ℍ[ℝ]).re = -(1 + Real.sqrt 5) / 4) →
      q = (q ^ 3) ^ 2) := by
  set x : ℍ[ℝ] := (q : ℍ[ℝ])
  set r : ℝ := 2 * x.re
  have hx2 : x ^ 2 = r • x - 1 := unitary_quat_sq q
  have hx3 : x ^ 3 = (r ^ 2 - 1) • x - r • 1 := by
    rw [pow_succ, hx2, sub_mul, smul_mul_assoc, one_mul, ← sq, hx2, smul_sub, smul_smul, ← sq]
    ext <;> simp <;> ring
  have hx4 : x ^ 4 = (r ^ 3 - 2 * r) • x - (r ^ 2 - 1) • 1 := by
    rw [pow_succ, hx3, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← sq, hx2, smul_sub,
      smul_smul]
    ext <;> simp <;> ring
  have hx5 : x ^ 5 = (r ^ 4 - 3 * r ^ 2 + 1) • x - (r ^ 3 - 2 * r) • 1 := by
    rw [pow_succ, hx4, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← sq, hx2, smul_sub,
      smul_smul]
    ext <;> simp <;> ring
  refine ⟨fun h1 ↦ Subtype.ext ?_, fun h2 ↦ Subtype.ext ?_, fun h5 ↦ ?_⟩
  · have hr : r = 1 := by linarith [show r = 2 * x.re from rfl, h1]
    rw [Submonoid.coe_mul, Unitary.coe_neg, OneMemClass.coe_one, ← pow_mul, SubmonoidClass.coe_pow]
    change x = -1 * x ^ 4; rw [hx4, hr]; ext <;> (simp; ring)
  · have hr : r = -1 := by linarith [show r = 2 * x.re from rfl, h2]
    rw [← pow_mul, SubmonoidClass.coe_pow]
    change x = x ^ 4; rw [hx4, hr]; ext <;> (simp; ring)
  · have hr2 : r ^ 2 + r - 1 = 0 := by
      rcases h5 with h | h <;> (simp only [r, h]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring)
    have hc1 : r ^ 4 - 3 * r ^ 2 + 1 = 0 := by linear_combination (r ^ 2 - r - 1) * hr2
    have hc0 : r ^ 3 - 2 * r = -1 := by linear_combination (r - 1) * hr2
    have hq5 : q ^ 5 = 1 := Subtype.ext <| by
      rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
      change x ^ 5 = 1; rw [hx5, hc1, hc0, zero_smul, neg_one_smul, zero_sub, neg_neg]
    calc q = q ^ 5 * q := by rw [hq5, one_mul]
      _ = (q ^ 3) ^ 2 := by rw [← pow_succ, ← pow_mul]

private noncomputable def icosGenX : Quaternion.binaryIcosahedralSubgroup :=
  ⟨(-1 : unitary ℍ[ℝ]) * Quaternion.unitJ * Quaternion.icosahedralGen,
    mul_mem (mul_mem Quaternion.neg_one_mem_binaryIcosahedralSubgroup
      (Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup
        (Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
          (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2))))
      Quaternion.icosahedralGen_mem_binaryIcosahedralSubgroup⟩

private noncomputable def icosGenY : Quaternion.binaryIcosahedralSubgroup :=
  ⟨(-1 : unitary ℍ[ℝ]) * Quaternion.icosahedralGen⁻¹,
    mul_mem Quaternion.neg_one_mem_binaryIcosahedralSubgroup
      (inv_mem Quaternion.icosahedralGen_mem_binaryIcosahedralSubgroup)⟩

private noncomputable def icosNegOne : Quaternion.binaryIcosahedralSubgroup :=
  ⟨-1, Quaternion.neg_one_mem_binaryIcosahedralSubgroup⟩

private lemma icosGenX_re : (icosGenX.1 : ℍ[ℝ]).re = 1 / 2 := by
  change (((-1 : unitary ℍ[ℝ]) * Quaternion.unitJ * Quaternion.icosahedralGen : unitary ℍ[ℝ]) :
    ℍ[ℝ]).re = 1 / 2
  simp only [Submonoid.coe_mul, Unitary.coe_neg, OneMemClass.coe_one,
    Quaternion.coe_unitJ, Quaternion.coe_icosahedralGen]
  norm_num

private lemma icosGenX_mul_icosGenY_sq : (icosGenX * icosGenY) ^ 2 = icosNegOne := by
  have hxy : (icosGenX * icosGenY).1 = Quaternion.unitJ := by
    change (-1 * Quaternion.unitJ * Quaternion.icosahedralGen) *
      (-1 * Quaternion.icosahedralGen⁻¹) = Quaternion.unitJ
    have hc1 : (-1 : unitary ℍ[ℝ]) * Quaternion.icosahedralGen⁻¹ =
        Quaternion.icosahedralGen⁻¹ * (-1) := by ext <;> simp
    have hc2 : (-1 : unitary ℍ[ℝ]) * Quaternion.unitJ = Quaternion.unitJ * (-1) := by
      ext <;> simp
    have hn : (-1 : unitary ℍ[ℝ]) * (-1) = 1 := by ext <;> simp
    calc (-1 : unitary ℍ[ℝ]) * Quaternion.unitJ * Quaternion.icosahedralGen *
          (-1 * Quaternion.icosahedralGen⁻¹)
        = (-1 * Quaternion.unitJ) * (Quaternion.icosahedralGen * Quaternion.icosahedralGen⁻¹) *
            (-1) := by rw [hc1]; group
      _ = Quaternion.unitJ * (-1 * -1) := by rw [mul_inv_cancel, mul_one, hc2, mul_assoc]
      _ = Quaternion.unitJ := by rw [hn, mul_one]
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, hxy]
  ext <;> simp [icosNegOne, sq, Quaternion.coe_unitJ, Unitary.coe_neg]

private lemma icosGenX_pow_three : icosGenX ^ 3 = icosNegOne := by
  have h4 := (unitary_quat_pow_eq_of_re icosGenX.1).1 icosGenX_re
  have h4' : (-1 : unitary ℍ[ℝ]) * icosGenX.1 ^ 4 = icosGenX.1 := by
    simpa [← pow_mul] using h4.symm
  have hpow4 : icosGenX.1 ^ 4 = (-1 : unitary ℍ[ℝ]) * icosGenX.1 := by
    calc icosGenX.1 ^ 4 = (-1) * (-1) * icosGenX.1 ^ 4 := by ext <;> simp
      _ = (-1) * ((-1) * icosGenX.1 ^ 4) := by group
      _ = (-1) * icosGenX.1 := by rw [h4']
  apply Subtype.ext
  have hcancel : icosGenX.1 ^ 3 * icosGenX.1 = (-1) * icosGenX.1 := by rw [← pow_succ, hpow4]
  exact mul_right_cancel hcancel

private lemma icosGenY_pow_five : icosGenY ^ 5 = icosNegOne := by
  apply Subtype.ext
  change ((-1 : unitary ℍ[ℝ]) * Quaternion.icosahedralGen⁻¹) ^ 5 = -1
  have hcomm : Commute (-1 : unitary ℍ[ℝ]) Quaternion.icosahedralGen⁻¹ := by ext <;> simp
  rw [hcomm.mul_pow, inv_pow, Quaternion.icosahedralGen_pow_five, inv_one, mul_one]
  ext <;> simp [pow_succ]

private lemma closure_icosGenX_icosGenY :
    Subgroup.closure ({icosGenX, icosGenY} : Set Quaternion.binaryIcosahedralSubgroup) = ⊤ := by
  let H : Subgroup Quaternion.binaryIcosahedralSubgroup := Subgroup.closure {icosGenX, icosGenY}
  have hx_memH : icosGenX ∈ H := Subgroup.subset_closure (by simp)
  have hy_memH : icosGenY ∈ H := Subgroup.subset_closure (by simp)
  have hneg_memH : icosNegOne ∈ H :=
    icosGenX_mul_icosGenY_sq ▸ pow_mem (mul_mem hx_memH hy_memH) 2
  have hord_x : orderOf icosGenX = 6 := by
    refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hdvd h1 ↦ ?_
    · rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, icosGenX_pow_three]
      apply Subtype.ext; ext <;> simp [icosNegOne, sq]
    · have hp_cases : p = 2 ∨ p = 3 := by
        have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le
        interval_cases p <;> revert hp hdvd <;> decide
      rcases hp_cases with rfl | rfl
      · rw [show 6 / 2 = 3 from rfl, icosGenX_pow_three] at h1
        have := congrArg (fun g : Quaternion.binaryIcosahedralSubgroup ↦ (g.1 : ℍ[ℝ]).re) h1
        norm_num [icosNegOne, Unitary.coe_neg] at this
      · rw [show 6 / 3 = 2 from rfl] at h1
        have hre := congrArg (fun g : Quaternion.binaryIcosahedralSubgroup ↦ (g.1 : ℍ[ℝ]).re) h1
        change ((icosGenX.1 : ℍ[ℝ]) ^ 2).re = 1 at hre
        rw [unitary_quat_sq icosGenX.1, icosGenX_re] at hre
        simp [icosGenX_re] at hre; norm_num at hre
  have hord_y : orderOf icosGenY = 10 := by
    refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hdvd h1 ↦ ?_
    · rw [show (10 : ℕ) = 5 * 2 from rfl, pow_mul, icosGenY_pow_five]
      apply Subtype.ext; ext <;> simp [icosNegOne, sq]
    · have hp_cases : p = 2 ∨ p = 5 := by
        have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le
        interval_cases p <;> revert hp hdvd <;> decide
      rcases hp_cases with rfl | rfl
      · rw [show 10 / 2 = 5 from rfl, icosGenY_pow_five] at h1
        have := congrArg (fun g : Quaternion.binaryIcosahedralSubgroup ↦ (g.1 : ℍ[ℝ]).re) h1
        norm_num [icosNegOne, Unitary.coe_neg] at this
      · rw [show 10 / 5 = 2 from rfl] at h1
        have h1' : Quaternion.icosahedralGen ^ 2 = 1 := by
          have hy2 : icosGenY.1 ^ 2 = (Quaternion.icosahedralGen ^ 2)⁻¹ := by
            ext <;> simp [icosGenY, sq, ← Unitary.star_eq_inv]
          exact inv_eq_one.mp (hy2 ▸ congrArg Subtype.val h1)
        have hg1 : Quaternion.icosahedralGen = 1 := by
          calc Quaternion.icosahedralGen
              = Quaternion.icosahedralGen ^ 5 * (Quaternion.icosahedralGen ^ 2)⁻¹ ^ 2 := by group
            _ = 1 := by rw [Quaternion.icosahedralGen_pow_five, h1']; simp
        have hre := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) hg1
        simp only [Quaternion.coe_icosahedralGen, OneMemClass.coe_one, Quaternion.re_one] at hre
        have hirr : Irrational (Real.sqrt 5) := by
          simpa using (show Nat.Prime 5 by decide).irrational_sqrt
        exact hirr ⟨5, by norm_num; linarith⟩
  have hord_xy : orderOf (icosGenX * icosGenY) = 4 := by
    refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hdvd h1 ↦ ?_
    · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, icosGenX_mul_icosGenY_sq]
      apply Subtype.ext; ext <;> simp [icosNegOne, sq]
    · have hp2 : p = 2 := by
        have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le
        interval_cases p <;> revert hp hdvd <;> decide
      subst hp2; rw [show 4 / 2 = 2 from rfl, icosGenX_mul_icosGenY_sq] at h1
      have := congrArg (fun g : Quaternion.binaryIcosahedralSubgroup ↦ (g.1 : ℍ[ℝ]).re) h1
      norm_num [icosNegOne, Unitary.coe_neg] at this
  have h6 : 6 ∣ Nat.card H := by
    simpa [Subgroup.orderOf_mk, hord_x] using orderOf_dvd_natCard (⟨icosGenX, hx_memH⟩ : H)
  have h10 : 10 ∣ Nat.card H := by
    simpa [Subgroup.orderOf_mk, hord_y] using orderOf_dvd_natCard (⟨icosGenY, hy_memH⟩ : H)
  have h4 : 4 ∣ Nat.card H := by
    simpa [Subgroup.orderOf_mk, hord_xy] using
      orderOf_dvd_natCard (⟨icosGenX * icosGenY, mul_mem hx_memH hy_memH⟩ : H)
  have h60 : 60 ∣ Nat.card H := by
    simpa [show Nat.lcm (Nat.lcm 6 10) 4 = 60 by decide] using Nat.lcm_dvd (Nat.lcm_dvd h6 h10) h4
  have hdvd120 : Nat.card H ∣ 120 := by
    simpa [Quaternion.natCard_binaryIcosahedralSubgroup] using Subgroup.card_subgroup_dvd_card H
  have hcases : Nat.card H = 60 ∨ Nat.card H = 120 := by
    have := Nat.le_of_dvd (by decide) hdvd120
    have : 0 < Nat.card H := Nat.card_pos
    rcases h60 with ⟨k, hk⟩; omega
  rcases hcases with hcard60 | hcard120
  · exfalso
    classical
    have hidx : H.index = 2 := by
      have hmul := Subgroup.card_mul_index H
      rw [hcard60, Quaternion.natCard_binaryIcosahedralSubgroup] at hmul; omega
    have : H.Normal := Subgroup.normal_of_index_eq_two hidx
    let _ : Fintype (Quaternion.binaryIcosahedralSubgroup ⧸ H) := Fintype.ofFinite _
    have hsq_mem : ∀ g : Quaternion.binaryIcosahedralSubgroup, g ^ 2 ∈ H := fun g ↦ by
      have hquot : Fintype.card (Quaternion.binaryIcosahedralSubgroup ⧸ H) = 2 := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
      have h1 : (QuotientGroup.mk g : Quaternion.binaryIcosahedralSubgroup ⧸ H) ^ 2 = 1 := by
        simpa [hquot] using pow_card_eq_one
          (x := (QuotientGroup.mk g : Quaternion.binaryIcosahedralSubgroup ⧸ H))
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    let P : ℝ → Prop := fun t ↦
      t = 1 / 2 ∨ t = -1 / 2 ∨ t = (Real.sqrt 5 - 1) / 4 ∨ t = -(1 + Real.sqrt 5) / 4
    let f : ℝ → ℕ := fun t ↦ if P t then 1 else 0
    have hsum64 : ∑ g : Quaternion.binaryIcosahedralSubgroup, f (g.1 : ℍ[ℝ]).re = 64 := by
      rw [Quaternion.sum_binaryIcosahedralSubgroup_re]
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hnn5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      have hsqrt_gt : 2 < Real.sqrt 5 := by nlinarith
      have hsqrt_lt : Real.sqrt 5 < 3 := by nlinarith
      have hf1 : f 1 = 0 := ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h | h | h <;> linarith
      have hfm1 : f (-1) = 0 := ite_eq_right_iff.mpr fun h ↦ by
        rcases h with h | h | h | h <;> linarith
      have hf0 : f 0 = 0 := ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h | h | h <;> linarith
      have hfh : f (1 / 2) = 1 := ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim
      have hfmh : f (-1 / 2) = 1 := ite_eq_left_iff.mpr fun h ↦ (h (Or.inr (Or.inl rfl))).elim
      have hfp1 : f ((1 + Real.sqrt 5) / 4) = 0 := ite_eq_right_iff.mpr fun h ↦ by
        rcases h with h | h | h | h <;> linarith
      have hfmp1 : f (-((1 + Real.sqrt 5) / 4)) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ (h (Or.inr (Or.inr (Or.inr (by ring))))).elim
      have hfp2 : f ((Real.sqrt 5 - 1) / 4) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ (h (Or.inr (Or.inr (Or.inl rfl)))).elim
      have hfmp2 : f (-((Real.sqrt 5 - 1) / 4)) = 0 := ite_eq_right_iff.mpr fun h ↦ by
        rcases h with h | h | h | h <;> linarith
      rw [hf1, hfm1, hf0, hfh, hfmh, hfp1, hfmp1, hfp2, hfmp2]; norm_num
    have hle_H : ∀ g : Quaternion.binaryIcosahedralSubgroup,
        f (g.1 : ℍ[ℝ]).re ≤ if g ∈ H then 1 else 0 := fun g ↦ by
      by_cases hP : P (g.1 : ℍ[ℝ]).re
      · have hgH : g ∈ H := by
          have hpow := unitary_quat_pow_eq_of_re g.1
          rcases hP with h | h | h | h
          · exact (show g = icosNegOne * (g ^ 2) ^ 2 from Subtype.ext (hpow.1 h)) ▸
              mul_mem hneg_memH (hsq_mem (g ^ 2))
          · exact (show g = (g ^ 2) ^ 2 from Subtype.ext (hpow.2.1 h)) ▸ hsq_mem (g ^ 2)
          · exact (show g = (g ^ 3) ^ 2 from Subtype.ext (hpow.2.2 (Or.inl h))) ▸ hsq_mem (g ^ 3)
          · exact (show g = (g ^ 3) ^ 2 from Subtype.ext (hpow.2.2 (Or.inr h))) ▸ hsq_mem (g ^ 3)
        simp [f, hP, hgH]
      · simp [f, hP]
    have h64_le : 64 ≤ Nat.card H := by
      rw [← hsum64, Nat.card_eq_fintype_card]
      calc ∑ g : Quaternion.binaryIcosahedralSubgroup, f (g.1 : ℍ[ℝ]).re
          ≤ ∑ g : Quaternion.binaryIcosahedralSubgroup, (if g ∈ H then 1 else 0) :=
            Finset.sum_le_sum fun g _ ↦ hle_H g
        _ = Fintype.card H := by
            rw [Finset.sum_boole, ← Fintype.card_subtype]
            exact Fintype.card_congr (Equiv.refl H)
    omega
  · exact Subgroup.eq_top_of_card_eq H (by
      rw [hcard120, Quaternion.natCard_binaryIcosahedralSubgroup])

/-- **The binary icosahedral subgroup `Matrix.binaryIcosahedralSU2` is perfect**:
its abelianization is trivial. -/
theorem subsingleton_abelianization_binaryIcosahedralSU2 :
    Subsingleton (Group.Abelianization binaryIcosahedralSU2) := by
  have hsub : Subsingleton (Group.Abelianization Quaternion.binaryIcosahedralSubgroup) := by
    let a : Group.Abelianization Quaternion.binaryIcosahedralSubgroup :=
      Group.Abelianization.of icosGenX
    let b : Group.Abelianization Quaternion.binaryIcosahedralSubgroup :=
      Group.Abelianization.of icosGenY
    have hab : a ^ 2 * b ^ 2 = a ^ 3 := by
      rw [← mul_pow, ← map_mul, ← map_pow, icosGenX_mul_icosGenY_sq, ← icosGenX_pow_three, map_pow]
    have hb2 : b ^ 2 = a := by
      calc b ^ 2 = (a ^ 2)⁻¹ * (a ^ 2 * b ^ 2) := by group
        _ = a := by rw [hab]; group
    have hb1 : b = 1 := by
      have hb56 : b ^ 5 = b ^ 6 := by
        calc b ^ 5 = Group.Abelianization.of (icosGenY ^ 5) := (map_pow _ _ _).symm
          _ = Group.Abelianization.of (icosGenX ^ 3) := by
            rw [icosGenY_pow_five, icosGenX_pow_three]
          _ = a ^ 3 := map_pow _ _ _
          _ = b ^ 6 := by rw [← hb2, ← pow_mul]
      calc b = (b ^ 5)⁻¹ * b ^ 6 := by group
        _ = 1 := by rw [← hb56, inv_mul_cancel]
    have ha1 : a = 1 := by rw [← hb2, hb1, one_pow]
    have hall : ∀ g : Quaternion.binaryIcosahedralSubgroup, Group.Abelianization.of g = 1 :=
      fun g ↦ by
      have hle : (⊤ : Subgroup Quaternion.binaryIcosahedralSubgroup) ≤
          (Group.Abelianization.of (G := Quaternion.binaryIcosahedralSubgroup)).ker := by
        rw [← closure_icosGenX_icosGenY, Subgroup.closure_le]
        rintro _ (rfl | rfl)
        · exact MonoidHom.mem_ker.mpr ha1
        · exact MonoidHom.mem_ker.mpr hb1
      exact MonoidHom.mem_ker.mp (hle trivial)
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨gu, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨gv, rfl⟩ := QuotientGroup.mk_surjective v
    change Group.Abelianization.of gu = Group.Abelianization.of gv
    rw [hall gu, hall gv]
  let φ : Group.Abelianization Quaternion.binaryIcosahedralSubgroup →*
      Group.Abelianization binaryIcosahedralSU2 :=
    Group.Abelianization.lift ((Group.Abelianization.of).comp binaryIcosahedralEquiv.toMonoidHom)
  exact Function.Surjective.subsingleton (f := φ) fun w ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨Group.Abelianization.of (binaryIcosahedralEquiv.symm g), by
      change φ (Group.Abelianization.of (binaryIcosahedralEquiv.symm g)) =
        Group.Abelianization.of g; simp [φ]⟩

end BinaryIcosahedral

/-! ### Section 5: Normalizers and Weyl Groups in `SU(2)` -/

section NormalizersSU2

private lemma mem_pin2Subgroup_of_conj_torusHom_mem_torus {z : Circle} (hz : (z : ℂ) ^ 2 ≠ 1)
    {g : SU2} (hmem : g * torusHom z * g⁻¹ ∈ torus) :
    g ∈ pin2Subgroup := by
  obtain ⟨w, hw⟩ := mem_torus_iff_exists_torusHom.mp hmem
  rcases eq_or_eq_inv_of_conj_torusHom hw.symm with hwz | hwz
  · rw [hwz] at hw
    refine torus_le_pin2Subgroup (centralizer_torusHom hz ▸ Subgroup.mem_centralizer_iff.mpr ?_)
    rintro _ rfl
    calc torusHom z * g = (g * torusHom z * g⁻¹) * g := by rw [← hw]
      _ = g * torusHom z := by group
  · rw [hwz] at hw
    have hc : (weylElement * g) * torusHom z * (weylElement * g)⁻¹ = torusHom z := by
      calc (weylElement * g) * torusHom z * (weylElement * g)⁻¹
          = weylElement * (g * torusHom z * g⁻¹) * weylElement⁻¹ := by group
        _ = torusHom z := by rw [← hw, weylElement_conj_torusHom, inv_inv]
    have hwg : torusHom z * (weylElement * g) = (weylElement * g) * torusHom z := by
      calc torusHom z * (weylElement * g)
          = ((weylElement * g) * torusHom z * (weylElement * g)⁻¹) * (weylElement * g) := by
              rw [hc]
        _ = (weylElement * g) * torusHom z := by group
    rw [show g = weylElement⁻¹ * (weylElement * g) by group]
    exact mul_mem (inv_mem weylElement_mem_pin2Subgroup)
      (torus_le_pin2Subgroup (mem_torus_of_commute_torusHom hz hwg))

/-- The normalizer of `TauCeti.SU2.torus` in $\mathrm{SU}(2)$ is `Matrix.pin2Subgroup`. -/
theorem normalizer_su2Torus_eq_pin2Subgroup :
    Subgroup.normalizer (torus : Set SU2) = pin2Subgroup :=
  pin2Subgroup_def.symm

/-- Canonical Weyl-group isomorphism $W_{\mathrm{SU}(2)}(T_{\mathrm{SU}(2)}) \simeq^* C_2$. -/
noncomputable def su2TorusNormalizerQuotientEquiv :
    torus.normalizerQuotient ≃* Multiplicative (ZMod 2) :=
  mulEquivZModTwoOfCardTwo card_weylGroup

private lemma mem_pin2Subgroup_of_conj_binaryDihedralRotation (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    {g : SU2} (hpin : g * binaryDihedralRotation n * g⁻¹ ∈ pin2Subgroup) :
    g ∈ pin2Subgroup := by
  let z : Circle := ZMod.toCircle (1 : ZMod (2 * n))
  have hr_eq : binaryDihedralRotation n = torusHom z := binaryDihedralRotation_def n
  have hord : orderOf (torusHom z) = 2 * n := by
    simpa [hr_eq] using orderOf_binaryDihedralRotation n
  rw [hr_eq] at hpin
  have hconj_tor : g * torusHom z * g⁻¹ ∈ torus := by
    by_contra hnot
    have hpow4 := pow_four_eq_one_of_mem_pin2Subgroup_notMem_torus hpin hnot
    have hcp : (g * torusHom z * g⁻¹) ^ 4 = g * torusHom z ^ 4 * g⁻¹ := by simp
    have hz4 : torusHom z ^ 4 = 1 := by
      calc torusHom z ^ 4 = g⁻¹ * (g * torusHom z ^ 4 * g⁻¹) * g := by group
        _ = 1 := by rw [← hcp, hpow4]; group
    have := Nat.le_of_dvd (by decide) (hord ▸ orderOf_dvd_of_pow_eq_one hz4); omega
  have hz2 : (z : ℂ) ^ 2 ≠ 1 := fun h2 ↦ by
    have hz_sq : torusHom z ^ 2 = 1 := by
      rw [← map_pow, show z ^ 2 = 1 from Subtype.ext (by simpa [Circle.coe_pow] using h2), map_one]
    have := Nat.le_of_dvd (by decide) (hord ▸ orderOf_dvd_of_pow_eq_one hz_sq); omega
  exact mem_pin2Subgroup_of_conj_torusHom_mem_torus hz2 hconj_tor

/-- `Matrix.pin2Subgroup` is self-normalizing in $\mathrm{SU}(2)$:
$N_{\mathrm{SU}(2)}(\mathrm{Pin}(2)) = \mathrm{Pin}(2)$. -/
theorem normalizer_pin2Subgroup :
    Subgroup.normalizer (pin2Subgroup : Set SU2) = pin2Subgroup := by
  refine le_antisymm (fun g hg ↦ mem_pin2Subgroup_of_conj_binaryDihedralRotation 3 (by decide) ?_)
    Subgroup.le_normalizer
  exact (Subgroup.mem_normalizer_iff.mp hg _).mp
    (binaryDihedralSubgroup_le_pin2Subgroup 3 (binaryDihedralRotation_mem_binaryDihedralSubgroup 3))

/-- The Weyl group $W_{\mathrm{SU}(2)}(\mathrm{Pin}(2))$ is trivial. -/
theorem subsingleton_pin2Subgroup_normalizerQuotient :
    Subsingleton pin2Subgroup.normalizerQuotient :=
  subsingleton_normalizerQuotient_of_eq normalizer_pin2Subgroup

private lemma torus_comm {a b : SU2} (ha : a ∈ torus) (hb : b ∈ torus) : a * b = b * a := by
  obtain ⟨z₁, rfl⟩ := mem_torus_iff_exists_torusHom.mp ha
  obtain ⟨z₂, rfl⟩ := mem_torus_iff_exists_torusHom.mp hb
  rw [← map_mul, ← map_mul, mul_comm]

private lemma pin2Subgroup_le_normalizer_su2CyclicSubgroup (n : ℕ) [NeZero n] :
    pin2Subgroup ≤ Subgroup.normalizer (su2CyclicSubgroup n : Set SU2) := by
  rw [pin2Subgroup_eq_sup, sup_le_iff]
  refine ⟨fun t ht ↦ ?_, Subgroup.zpowers_le.mpr ?_⟩
  · rw [Subgroup.mem_normalizer_iff]
    refine fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hc := torus_comm ht (su2CyclicSubgroup_le_torus n hx)
      rwa [show t * x * t⁻¹ = (t * x) * t⁻¹ by rfl, hc, mul_inv_cancel_right]
    · have hc := torus_comm (inv_mem ht) (su2CyclicSubgroup_le_torus n hx)
      rwa [show x = (t⁻¹ * (t * x * t⁻¹)) * t by group, hc, inv_mul_cancel_right]
  · rw [Subgroup.mem_normalizer_iff]
    refine fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := (mem_su2CyclicSubgroup_iff n).mp hx
      rw [weylElement_conj_torusHom, ← AddChar.map_neg_eq_inv]
      exact (mem_su2CyclicSubgroup_iff n).mpr ⟨-j, rfl⟩
    · obtain ⟨j, hj⟩ := (mem_su2CyclicSubgroup_iff n).mp hx
      have hx_eq : x = torusHom (ZMod.toCircle (-j)) := by
        have h := weylElement_mul_torusHom (ZMod.toCircle j)⁻¹
        rw [inv_inv] at h
        calc x = weylElement⁻¹ * (weylElement * x * weylElement⁻¹) * weylElement := by group
          _ = weylElement⁻¹ * (torusHom (ZMod.toCircle j) * weylElement) := by rw [← hj]; group
          _ = torusHom (ZMod.toCircle (-j)) := by
              rw [← h, ← mul_assoc, inv_mul_cancel, one_mul, AddChar.map_neg_eq_inv]
      exact (mem_su2CyclicSubgroup_iff n).mpr ⟨-j, hx_eq.symm⟩

/-- For $n \ge 3$, the normalizer of $C_n$ in $\mathrm{SU}(2)$ is $\mathrm{Pin}(2)$. -/
theorem normalizer_su2CyclicSubgroup (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Subgroup.normalizer (su2CyclicSubgroup n : Set SU2) = pin2Subgroup := by
  refine le_antisymm (fun g hg ↦ ?_) (pin2Subgroup_le_normalizer_su2CyclicSubgroup n)
  let z : Circle := ZMod.toCircle (1 : ZMod n)
  have hc_mem : torusHom z ∈ su2CyclicSubgroup n := (mem_su2CyclicSubgroup_iff n).mpr ⟨1, rfl⟩
  have hconj : g * torusHom z * g⁻¹ ∈ torus :=
    su2CyclicSubgroup_le_torus n ((Subgroup.mem_normalizer_iff.mp hg (torusHom z)).mp hc_mem)
  have hz2 : (z : ℂ) ^ 2 ≠ 1 := fun h2 ↦ by
    have heq : ZMod.toCircle ((2 : ℕ) : ZMod n) = ZMod.toCircle ((0 : ℕ) : ZMod n) := by
      apply Subtype.ext
      have hadd := AddChar.map_add_eq_mul (ZMod.toCircle (N := n)) 1 1
      rw [show ((2 : ℕ) : ZMod n) = 1 + 1 by norm_num, hadd, Circle.coe_mul, ← sq, h2]
      simp [Nat.cast_zero]
    have hmod := ZMod.injective_toCircle heq
    rw [Nat.cast_zero] at hmod
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp hmod); omega
  exact mem_pin2Subgroup_of_conj_torusHom_mem_torus hz2 hconj

/-- For $n \ge 3$, the normalizer of the binary dihedral subgroup $Q_{4n}$ in $\mathrm{SU}(2)$ is
$Q_{8n}$. -/
theorem normalizer_binaryDihedralSubgroup (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Subgroup.normalizer (binaryDihedralSubgroup n : Set SU2) =
      binaryDihedralSubgroup (2 * n) := by
  have hR_norm : binaryDihedralRotation (2 * n) ∈
      Subgroup.normalizer (binaryDihedralSubgroup n : Set SU2) := by
    set R := binaryDihedralRotation (2 * n)
    have hR_sq : R ^ 2 = binaryDihedralRotation n := binaryDihedralRotation_two_mul_sq n
    have hR_tor : R ∈ torus := by
      rw [show R = _ from binaryDihedralRotation_def (2 * n)]; exact torusHom_mem_torus _
    have hr_tor : binaryDihedralRotation n ∈ torus := by
      rw [binaryDihedralRotation_def]; exact torusHom_mem_torus _
    have hconj_fwd : ∀ x ∈ binaryDihedralSubgroup n, R * x * R⁻¹ ∈ binaryDihedralSubgroup n := by
      intro x hx
      rw [binaryDihedralSubgroup_eq_closure] at hx
      refine Subgroup.closure_induction (p := fun x _ ↦ R * x * R⁻¹ ∈ binaryDihedralSubgroup n)
        ?_ (by simp) (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hx
      · rintro y (rfl | rfl)
        · rw [show R * binaryDihedralRotation n * R⁻¹ = (R * binaryDihedralRotation n) * R⁻¹ by rfl,
            torus_comm hR_tor hr_tor, mul_inv_cancel_right]
          exact binaryDihedralRotation_mem_binaryDihedralSubgroup n
        · have h1 : R * weylElement⁻¹ = weylElement⁻¹ * R⁻¹ := by
            rw [show R = torusHom (ZMod.toCircle (1 : ZMod (2 * (2 * n)))) from
              binaryDihedralRotation_def (2 * n), torusHom_mul_weylElement_inv, map_inv]
          have hs : R * weylElement⁻¹ * R⁻¹ = weylElement⁻¹ * (binaryDihedralRotation n)⁻¹ := by
            rw [← hR_sq, sq]; calc R * weylElement⁻¹ * R⁻¹ = (R * weylElement⁻¹) * R⁻¹ := rfl
              _ = weylElement⁻¹ * (R * R)⁻¹ := by rw [h1]; group
          rw [hs]
          exact mul_mem (inv_mem (weylElement_mem_binaryDihedralSubgroup n))
            (inv_mem (binaryDihedralRotation_mem_binaryDihedralSubgroup n))
      · rw [show R * (a * b) * R⁻¹ = (R * a * R⁻¹) * (R * b * R⁻¹) by group]; exact mul_mem ha hb
      · rw [show R * a⁻¹ * R⁻¹ = (R * a * R⁻¹)⁻¹ by group]; exact inv_mem ha
    rw [Subgroup.mem_normalizer_iff]
    refine fun x ↦ ⟨hconj_fwd x, fun hx ↦ ?_⟩
    have hstep : x =
        (binaryDihedralRotation n)⁻¹ * (R * (R * x * R⁻¹) * R⁻¹) * binaryDihedralRotation n := by
      rw [← hR_sq, sq]; group
    rw [hstep]
    exact mul_mem (mul_mem (inv_mem (binaryDihedralRotation_mem_binaryDihedralSubgroup n))
      (hconj_fwd _ hx)) (binaryDihedralRotation_mem_binaryDihedralSubgroup n)
  have h2n_le : binaryDihedralSubgroup (2 * n) ≤
      Subgroup.normalizer (binaryDihedralSubgroup n : Set SU2) := by
    rw [binaryDihedralSubgroup_eq_closure, Subgroup.closure_le, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨hR_norm, Subgroup.le_normalizer (inv_mem (weylElement_mem_binaryDihedralSubgroup n))⟩
  refine le_antisymm (fun g hg ↦ ?_) h2n_le
  have hg_pin : g ∈ pin2Subgroup :=
    mem_pin2Subgroup_of_conj_binaryDihedralRotation n hn
      (binaryDihedralSubgroup_le_pin2Subgroup n
        ((Subgroup.mem_normalizer_iff.mp hg _).mp
          (binaryDihedralRotation_mem_binaryDihedralSubgroup n)))
  have htor_case : ∀ t : SU2, t ∈ torus →
      t ∈ Subgroup.normalizer (binaryDihedralSubgroup n : Set SU2) →
        t ∈ binaryDihedralSubgroup (2 * n) := by
    intro t ht htn
    obtain ⟨w, rfl⟩ := mem_torus_iff_exists_torusHom.mp ht
    have hs_mem : torusHom w * weylElement⁻¹ * (torusHom w)⁻¹ ∈ binaryDihedralSubgroup n :=
      (Subgroup.mem_normalizer_iff.mp htn weylElement⁻¹).mp
        (inv_mem (weylElement_mem_binaryDihedralSubgroup n))
    have hs_eq : torusHom w * weylElement⁻¹ * (torusHom w)⁻¹ =
        weylElement⁻¹ * torusHom ((w ^ 2)⁻¹) := by
      rw [torusHom_mul_weylElement_inv, ← map_inv, mul_assoc, ← map_mul]; congr 2; group
    rw [hs_eq] at hs_mem
    have hw2_mem : torusHom (w ^ 2) ∈ su2CyclicSubgroup (2 * n) := by
      rw [← binaryDihedralSubgroup_inf_torus]
      refine ⟨?_, torusHom_mem_torus _⟩
      have hinv_mem : torusHom ((w ^ 2)⁻¹) ∈ binaryDihedralSubgroup n := by
        simpa [mul_assoc] using mul_mem (weylElement_mem_binaryDihedralSubgroup n) hs_mem
      simpa [map_inv] using inv_mem hinv_mem
    obtain ⟨j, hj⟩ := (mem_su2CyclicSubgroup_iff (2 * n)).mp hw2_mem
    have hw2_eq : w ^ 2 = ZMod.toCircle j := torusHom_injective hj.symm
    let u : Circle := ZMod.toCircle ((j.val : ℕ) : ZMod (2 * (2 * n)))
    have hu_sq : (u : ℂ) ^ 2 = (w : ℂ) ^ 2 := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hw_coe : (w : ℂ) ^ 2 = (ZMod.toCircle j : ℂ) := by rw [← Circle.coe_pow, hw2_eq]
      rw [hw_coe, sq]
      have hu1 := ZMod.toCircle_natCast (N := 2 * (2 * n)) j.val
      have hj1 := ZMod.toCircle_natCast (N := 2 * n) j.val
      rw [ZMod.natCast_zmod_val] at hj1
      rw [hu1, hj1, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hn0]; ring
    have hu_mem : torusHom u ∈ binaryDihedralSubgroup (2 * n) :=
      su2CyclicSubgroup_two_mul_le_binaryDihedralSubgroup (2 * n)
        ((mem_su2CyclicSubgroup_iff (2 * (2 * n))).mpr ⟨(j.val : ZMod (2 * (2 * n))), rfl⟩)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq.symm with hw_u | hw_neg
    · rw [show w = u from Subtype.ext hw_u]; exact hu_mem
    · rw [show w = (-1) * u from Subtype.ext (by simp [hw_neg]), map_mul]
      exact mul_mem (torusHom_neg_one_mem_binaryDihedralSubgroup (2 * n)) hu_mem
  rcases mem_pin2Subgroup_iff.mp hg_pin with hgt | hgcos
  · exact htor_case g hgt hg
  · have hw_norm : weylElement⁻¹ ∈ Subgroup.normalizer (binaryDihedralSubgroup n : Set SU2) :=
      Subgroup.le_normalizer (inv_mem (weylElement_mem_binaryDihedralSubgroup n))
    rw [show g = weylElement * (weylElement⁻¹ * g) by group]
    exact mul_mem (weylElement_mem_binaryDihedralSubgroup (2 * n))
      (htor_case (weylElement⁻¹ * g) hgcos (mul_mem hw_norm hg))

/-- For $n \ge 3$, the Weyl group $W_{\mathrm{SU}(2)}(Q_{4n})$ has cardinality $2$. -/
theorem natCard_binaryDihedralSubgroup_normalizerQuotient (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Nat.card (binaryDihedralSubgroup n).normalizerQuotient = 2 :=
  natCard_normalizerQuotient_of_eq_two_mul (binaryDihedralSubgroup_le_two_mul n)
    (normalizer_binaryDihedralSubgroup n hn) (by
      rw [natCard_binaryDihedralSubgroup, natCard_binaryDihedralSubgroup]; ring)

/-- Canonical Weyl-group isomorphism $W_{\mathrm{SU}(2)}(Q_{4n}) \simeq^* C_2$ for $n \ge 3$. -/
noncomputable def binaryDihedralNormalizerQuotientEquiv (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (binaryDihedralSubgroup n).normalizerQuotient ≃* Multiplicative (ZMod 2) :=
  mulEquivZModTwoOfCardTwo (natCard_binaryDihedralSubgroup_normalizerQuotient n hn)

end NormalizersSU2

end Matrix
