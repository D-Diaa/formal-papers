module

public import PaperLib.NumberTheory.Automorphic.MaximalHermitLat3
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Noetherian.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definite Rank-3 Unitary Double-Coset Mass, Local Factors, and Algebraic Modular Forms

Formalization of finite adelic double-coset decompositions, the Gross--Gan--Yu arithmetic mass
formula for definite rank-3 unitary groups, and finite free algebraic modular forms, following
Gross (1997, *Asian J. Math.* 1, 208--213, and 1999, *Israel J. Math.* 113, 61--93, Sections 1--5)
and Gan--Yu (2000, *Duke Math. J.* 103, 457--510): double-coset mass and orbit-stabilizer level
refinement, motive L-values and split/inert parahoric factors, algebraic modular form rank, and
Gaussian (`1/384`, neat `63`), Eisenstein (`1/1296`), and `Sym(3)` (`3/2`) realizations.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace NumberTheory.Automorphic.UnitaryCosetMass3

/-! ### 1. Arithmetic Stabilizers, Double-Coset Mass, and Orbit-Stabilizer Refinement -/

/-- Arithmetic stabilizer `Γ ∩ x K x⁻¹` attached to subgroups `Γ, K ≤ G` and `x ∈ G`. -/
def arithStab {G : Type*} [Group G] (Γ K : Subgroup G) (x : G) : Subgroup G :=
  Γ ⊓ K.map (MulAut.conj x).toMonoidHom

/-- Membership in `arithStab Γ K x` holds iff `g ∈ Γ` and `x⁻¹ * g * x ∈ K`. -/
@[scoped simp]
theorem mem_arithStab_iff {G : Type*} [Group G] {Γ K : Subgroup G} {x g : G} :
    g ∈ arithStab Γ K x ↔ g ∈ Γ ∧ x⁻¹ * g * x ∈ K := by
  rw [arithStab, Subgroup.mem_inf, Subgroup.mem_map]
  constructor
  · rintro ⟨hgΓ, k, hkK, hconj⟩
    have heq : x⁻¹ * g * x = k := by
      rw [← show x * k * x⁻¹ = g from hconj]
      group
    exact ⟨hgΓ, heq ▸ hkK⟩
  · rintro ⟨hgΓ, hxK⟩
    exact ⟨hgΓ, x⁻¹ * g * x, hxK, show x * (x⁻¹ * g * x) * x⁻¹ = g by group⟩

/-- At the identity representative `x = 1`, `arithStab Γ K 1` is `Γ ⊓ K`. -/
@[scoped simp]
theorem arithStab_one {G : Type*} [Group G] (Γ K : Subgroup G) :
    arithStab Γ K 1 = Γ ⊓ K := by
  ext g
  simp [mem_arithStab_iff]

/-- Conjugation isomorphism `arithStab Γ K x ≃* arithStab Γ K (γ * x * k)` for `γ ∈ Γ`, `k ∈ K`. -/
def arithStabConjEquiv {G : Type*} [Group G] {Γ K : Subgroup G} {x γ k : G}
    (hγ : γ ∈ Γ) (hk : k ∈ K) :
    arithStab Γ K x ≃* arithStab Γ K (γ * x * k) where
  toFun g :=
    ⟨γ * g.1 * γ⁻¹, by
      obtain ⟨hgΓ, hgK⟩ := mem_arithStab_iff.mp g.2
      have hrew : (γ * x * k)⁻¹ * (γ * g.1 * γ⁻¹) * (γ * x * k) =
          k⁻¹ * (x⁻¹ * g.1 * x) * k := by group
      exact mem_arithStab_iff.mpr ⟨Γ.mul_mem (Γ.mul_mem hγ hgΓ) (Γ.inv_mem hγ),
        hrew ▸ K.mul_mem (K.mul_mem (K.inv_mem hk) hgK) hk⟩⟩
  invFun g :=
    ⟨γ⁻¹ * g.1 * γ, by
      obtain ⟨hgΓ, hgK⟩ := mem_arithStab_iff.mp g.2
      have hrew : x⁻¹ * (γ⁻¹ * g.1 * γ) * x =
          k * ((γ * x * k)⁻¹ * g.1 * (γ * x * k)) * k⁻¹ := by group
      exact mem_arithStab_iff.mpr ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hgΓ) hγ,
        hrew ▸ K.mul_mem (K.mul_mem hk hgK) (K.inv_mem hk)⟩⟩
  left_inv _ := Subtype.ext (by group)
  right_inv _ := Subtype.ext (by group)
  map_mul' _ _ := Subtype.ext (by
    simp only [Subgroup.coe_mul]
    group)

/-- Bijectivity and identity preservation of `arithStabConjEquiv`. -/
theorem arithStabConjEquiv_bijective {G : Type*} [Group G] {Γ K : Subgroup G} {x γ k : G}
    (hγ : γ ∈ Γ) (hk : k ∈ K) :
    ((arithStabConjEquiv (x := x) hγ hk 1) : G) = 1 ∧
      Function.Bijective (arithStabConjEquiv (x := x) hγ hk) :=
  ⟨by simp [arithStabConjEquiv], (arithStabConjEquiv (x := x) hγ hk).bijective⟩

/-- Arithmetic stabilizer cardinality is invariant along double cosets `Γ x K`. -/
theorem natCard_arithStab_eq_of_mk_eq {G : Type*} [Group G] {Γ K : Subgroup G} {x y : G}
    (hxy : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K y) :
    Nat.card (arithStab Γ K x) = Nat.card (arithStab Γ K y) := by
  obtain ⟨γ, hγ, k, hk, rfl⟩ := DoubleCoset.eq.mp hxy
  exact Nat.card_congr (arithStabConjEquiv hγ hk).toEquiv

/-- Well-defined stabilizer order `q ↦ #(Γ ∩ x K x⁻¹)` on `DoubleCoset.Quotient Γ K`. -/
noncomputable def doubleCosetStabCard {G : Type*} [Group G] (Γ K : Subgroup G) :
    DoubleCoset.Quotient (Γ : Set G) K → ℕ :=
  fun q ↦ Quotient.liftOn' q (fun x ↦ Nat.card (arithStab Γ K x)) fun _ _ hrel ↦
    natCard_arithStab_eq_of_mk_eq (DoubleCoset.eq''.mpr hrel)
/-- Value of `doubleCosetStabCard` on `DoubleCoset.mk Γ K x` is `Nat.card (arithStab Γ K x)`. -/
@[scoped simp]
theorem doubleCosetStabCard_mk {G : Type*} [Group G] (Γ K : Subgroup G) (x : G) :
    doubleCosetStabCard Γ K (DoubleCoset.mk Γ K x) = Nat.card (arithStab Γ K x) :=
  rfl

/-- Every finite arithmetic stabilizer has positive cardinality `1 ≤ doubleCosetStabCard Γ K q`. -/
theorem doubleCosetStabCard_pos {G : Type*} [Group G] (Γ K : Subgroup G)
    [∀ x : G, Finite (arithStab Γ K x)] (q : DoubleCoset.Quotient (Γ : Set G) K) :
    1 ≤ doubleCosetStabCard Γ K q ∧ doubleCosetStabCard Γ K q ≠ 0 :=
  Quotient.inductionOn' q fun x ↦ by
    change 1 ≤ Nat.card (arithStab Γ K x) ∧ Nat.card (arithStab Γ K x) ≠ 0
    exact ⟨Nat.succ_le_of_lt Nat.card_pos, Nat.ne_of_gt Nat.card_pos⟩

/-- Arithmetic mass `∑_{[x] ∈ Γ \ G / K} (#Γ_x)⁻¹` with coefficients in a field `E`. -/
noncomputable def groupArithMassOver (E : Type*) [Field E] {G : Type*} [Group G]
    (Γ K : Subgroup G) [Fintype (DoubleCoset.Quotient (Γ : Set G) K)] : E :=
  ∑ q : DoubleCoset.Quotient (Γ : Set G) K, (doubleCosetStabCard Γ K q : E)⁻¹
/-- Rational arithmetic mass `∑_{[x] ∈ Γ \ G / K} (#(Γ ∩ x K x⁻¹))⁻¹ ∈ ℚ`. -/
noncomputable def groupArithMass {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCoset.Quotient (Γ : Set G) K)] : ℚ :=
  groupArithMassOver ℚ Γ K
/-- Over characteristic-zero `E`, `groupArithMassOver E Γ K` equals `(groupArithMass Γ K : E)`. -/
theorem groupArithMassOver_eq_ratCast (E : Type*) [Field E] [CharZero E] {G : Type*} [Group G]
    (Γ K : Subgroup G) [Fintype (DoubleCoset.Quotient (Γ : Set G) K)] :
    groupArithMassOver E Γ K = (groupArithMass Γ K : E) := by
  simp [groupArithMass, groupArithMassOver]

/-- Strict positivity and nonvanishing of `groupArithMass Γ K` for finite stabilizers. -/
theorem groupArithMass_pos {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCoset.Quotient (Γ : Set G) K)] [∀ x : G, Finite (arithStab Γ K x)] :
    0 < groupArithMass Γ K ∧ groupArithMass Γ K ≠ 0 := by
  have hpos : 0 < groupArithMass Γ K := by
    unfold groupArithMass groupArithMassOver
    refine Finset.sum_pos (fun q _ ↦ inv_pos.mpr ?_) Finset.univ_nonempty
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (doubleCosetStabCard_pos Γ K q).1
  exact ⟨hpos, ne_of_gt hpos⟩

private def doubleCosetConjRightEquiv {G : Type*} [Group G] (Γ K : Subgroup G) (g : G) :
    DoubleCoset.Quotient (Γ : Set G) (K.map (MulAut.conj g).toMonoidHom) ≃
      DoubleCoset.Quotient (Γ : Set G) K where
  toFun q := Quotient.liftOn' q (fun x ↦ DoubleCoset.mk Γ K (x * g)) fun x y hxy ↦ by
    obtain ⟨γ, hγ, k', hk', rfl⟩ := DoubleCoset.rel_iff.mp hxy
    obtain ⟨k, hkK, rfl⟩ := Subgroup.mem_map.mp hk'
    exact DoubleCoset.eq.mpr
      ⟨γ, hγ, k, hkK, show γ * x * (g * k * g⁻¹) * g = γ * (x * g) * k by group⟩
  invFun q := Quotient.liftOn' q
      (fun x ↦ DoubleCoset.mk Γ (K.map (MulAut.conj g).toMonoidHom) (x * g⁻¹)) fun x y hxy ↦ by
    obtain ⟨γ, hγ, k, hkK, rfl⟩ := DoubleCoset.rel_iff.mp hxy
    exact DoubleCoset.eq.mpr ⟨γ, hγ, g * k * g⁻¹, Subgroup.mem_map.mpr ⟨k, hkK, rfl⟩, by group⟩
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    change DoubleCoset.mk Γ _ (x * g * g⁻¹) = DoubleCoset.mk Γ _ x
    rw [mul_inv_cancel_right]
  right_inv q := Quotient.inductionOn' q fun x ↦ by
    change DoubleCoset.mk Γ K (x * g⁻¹ * g) = DoubleCoset.mk Γ K x
    rw [inv_mul_cancel_right]

/-- Right-conjugating the compact open level `K` by `g ∈ G` preserves `groupArithMass`. -/
theorem groupArithMass_conj_right {G : Type*} [Group G] (Γ K : Subgroup G) (g : G)
    [Fintype (DoubleCoset.Quotient (Γ : Set G) K)]
    [Fintype (DoubleCoset.Quotient (Γ : Set G) (K.map (MulAut.conj g).toMonoidHom))] :
    groupArithMass Γ (K.map (MulAut.conj g).toMonoidHom) = groupArithMass Γ K := by
  unfold groupArithMass groupArithMassOver
  rw [← Equiv.sum_comp (doubleCosetConjRightEquiv Γ K g)]
  refine Finset.sum_congr rfl fun q _ ↦ Quotient.inductionOn' q fun x ↦ ?_
  have heq : arithStab Γ (K.map (MulAut.conj g).toMonoidHom) x = arithStab Γ K (x * g) := by
    rw [arithStab, arithStab, Subgroup.map_map]
    congr 2
    ext k
    simp [MulAut.conj_apply, mul_assoc]
  change (Nat.card (arithStab Γ (K.map (MulAut.conj g).toMonoidHom) x) : ℚ)⁻¹ =
    (Nat.card (arithStab Γ K (x * g)) : ℚ)⁻¹
  rw [heq]

/-- Finite group orbit-stabilizer reciprocal sum on `K ⧸ K'`: summing `(# Stab_Λ(ω))⁻¹` over
`Λ`-orbits yields `[K : K'] / #Λ`. -/
theorem sum_inv_card_stabilizer_quotient_eq {K : Type*} [Group K]
    (Λ K' : Subgroup K) [Fintype Λ] [Finite (K ⧸ K')]
    [Fintype (MulAction.orbitRel.Quotient Λ (K ⧸ K'))]
    [∀ ω : MulAction.orbitRel.Quotient Λ (K ⧸ K'), Fintype (MulAction.stabilizer Λ ω.out)] :
    (Fintype.card Λ : ℚ) ≠ 0 ∧
      (∑ ω : MulAction.orbitRel.Quotient Λ (K ⧸ K'),
        (Fintype.card (MulAction.stabilizer Λ ω.out) : ℚ)⁻¹) =
        (K'.index : ℚ) / (Fintype.card Λ : ℚ) := by
  classical
  let instFinQuot : Fintype (K ⧸ K') := Fintype.ofFinite (K ⧸ K')
  have hΛne : (Fintype.card Λ : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt Fintype.card_pos
  refine ⟨hΛne, ?_⟩
  have hterm : ∀ ω : MulAction.orbitRel.Quotient Λ (K ⧸ K'),
      (Fintype.card (MulAction.stabilizer Λ ω.out) : ℚ)⁻¹ =
        (Fintype.card (MulAction.orbit Λ ω.out) : ℚ) * (Fintype.card Λ : ℚ)⁻¹ := fun ω ↦ by
    have horb : (Fintype.card (MulAction.orbit Λ ω.out) : ℚ) *
        (Fintype.card (MulAction.stabilizer Λ ω.out) : ℚ) = (Fintype.card Λ : ℚ) := by
      exact_mod_cast MulAction.card_orbit_mul_card_stabilizer_eq_card_group Λ ω.out
    have hstab_ne : (Fintype.card (MulAction.stabilizer Λ ω.out) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Fintype.card_pos (α := MulAction.stabilizer Λ ω.out))
    rw [← div_eq_mul_inv, eq_div_iff hΛne, inv_mul_eq_div, div_eq_iff hstab_ne]
    linarith
  simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv]
  congr 1
  have hcard : Fintype.card (K ⧸ K') =
      ∑ ω : MulAction.orbitRel.Quotient Λ (K ⧸ K'), Fintype.card (MulAction.orbit Λ ω.out) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (MulAction.selfEquivSigmaOrbits Λ (K ⧸ K'))
  rw [show K'.index = Fintype.card (K ⧸ K') from Nat.card_eq_fintype_card, hcard]
  push_cast
  rfl

/-- Pullback subgroup `K ∩ x⁻¹ Γ x ≤ K` isomorphic via `MulAut.conj x` to `arithStab Γ K x`. -/
def pullbackStab {G : Type*} [Group G] (Γ K : Subgroup G) (x : G) : Subgroup K :=
  (Γ.comap (MulAut.conj x).toMonoidHom).subgroupOf K

private def pullbackStabEquiv {G : Type*} [Group G] (Γ K : Subgroup G) (x : G) :
    pullbackStab Γ K x ≃ arithStab Γ K x where
  toFun k :=
    ⟨x * k.1.1 * x⁻¹, mem_arithStab_iff.mpr ⟨k.2, by
      have hrew : x⁻¹ * (x * k.1.1 * x⁻¹) * x = k.1.1 := by group
      rw [hrew]
      exact k.1.2⟩⟩
  invFun g :=
    ⟨⟨x⁻¹ * g.1 * x, (mem_arithStab_iff.mp g.2).2⟩, by
      change x * (x⁻¹ * g.1 * x) * x⁻¹ ∈ Γ
      have hrew : x * (x⁻¹ * g.1 * x) * x⁻¹ = g.1 := by group
      rw [hrew]
      exact (mem_arithStab_iff.mp g.2).1⟩
  left_inv _ := Subtype.ext (Subtype.ext (by group))
  right_inv _ := Subtype.ext (by group)

/-- Double-coset refinement bijection identifying `Γ \ G / K'` (`K' ≤ K`) with the sigma union
of `(K ∩ x⁻¹ Γ x)`-orbits on `K ⧸ K'` over `[x] ∈ Γ \ G / K`. -/
noncomputable def doubleCosetRefinementEquiv {G : Type*} [Group G]
    (Γ K K' : Subgroup G) (hKK' : K' ≤ K) :
    (Σ q : DoubleCoset.Quotient (Γ : Set G) K,
      MulAction.orbitRel.Quotient (pullbackStab Γ K q.out) (K ⧸ K'.subgroupOf K)) ≃
      DoubleCoset.Quotient (Γ : Set G) K' :=
  Equiv.ofBijective
    (fun p ↦
      (fun (x : G) (ω : MulAction.orbitRel.Quotient (pullbackStab Γ K x) (K ⧸ K'.subgroupOf K)) ↦
        Quotient.liftOn' ω
          (fun c : K ⧸ K'.subgroupOf K ↦
            Quotient.liftOn' c (fun y : K ↦ DoubleCoset.mk Γ K' (x * y.1)) fun y₁ y₂ hy ↦ by
              have hmem : y₁.1⁻¹ * y₂.1 ∈ K' :=
                Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hy)
              exact DoubleCoset.eq.mpr ⟨1, Γ.one_mem, y₁.1⁻¹ * y₂.1, hmem, by group⟩)
          fun c₁ c₂ horb ↦ by
            induction c₁ using QuotientGroup.induction_on with
            | H y₁ =>
              induction c₂ using QuotientGroup.induction_on with
              | H y₂ =>
                obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.mp horb
                dsimp only at hδ
                rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul,
                  QuotientGroup.eq] at hδ
                have hrel : (δ.1.1 * y₂.1)⁻¹ * y₁.1 ∈ K' := Subgroup.mem_subgroupOf.mp hδ
                change DoubleCoset.mk Γ K' (x * y₁.1) = DoubleCoset.mk Γ K' (x * y₂.1)
                exact DoubleCoset.eq.mpr ⟨(x * δ.1.1 * x⁻¹)⁻¹, Γ.inv_mem δ.2,
                  ((δ.1.1 * y₂.1)⁻¹ * y₁.1)⁻¹, K'.inv_mem hrel, by group⟩)
        p.1.out p.2)
    ⟨by
      rintro ⟨q₁, ω₁⟩ ⟨q₂, ω₂⟩ heq
      refine Quotient.inductionOn' ω₁ (fun c₁ ↦ QuotientGroup.induction_on c₁ fun y₁ ↦
        Quotient.inductionOn' ω₂ (fun c₂ ↦ QuotientGroup.induction_on c₂ fun y₂ ↦ ?_)) heq
      intro heq'
      change DoubleCoset.mk Γ K' (q₁.out * y₁.1) = DoubleCoset.mk Γ K' (q₂.out * y₂.1) at heq'
      obtain ⟨γ, hγ, k', hk', hmul⟩ := DoubleCoset.eq.mp heq'
      have hq : q₁ = q₂ := by
        rw [← DoubleCoset.out_eq' q₁, ← DoubleCoset.out_eq' q₂, DoubleCoset.eq]
        refine ⟨γ, hγ, y₁.1 * k' * y₂.1⁻¹,
          K.mul_mem (K.mul_mem y₁.2 (hKK' hk')) (K.inv_mem y₂.2), ?_⟩
        rw [eq_mul_inv_of_mul_eq hmul]
        group
      subst hq
      refine Sigma.ext rfl (heq_of_eq ?_)
      let x : G := q₁.out
      have hx2 : x = γ * (x * y₁.1) * k' * y₂.1⁻¹ := eq_mul_inv_of_mul_eq hmul
      have hdK : x⁻¹ * γ⁻¹ * x ∈ K := by
        have hrew : x⁻¹ * γ⁻¹ * x = y₁.1 * k' * y₂.1⁻¹ :=
          (congrArg (x⁻¹ * γ⁻¹ * ·) hx2).trans (by group)
        rw [hrew]
        exact K.mul_mem (K.mul_mem y₁.2 (hKK' hk')) (K.inv_mem y₂.2)
      have hdΓ : x * (x⁻¹ * γ⁻¹ * x) * x⁻¹ ∈ Γ := by
        have hrew : x * (x⁻¹ * γ⁻¹ * x) * x⁻¹ = γ⁻¹ := by group
        rw [hrew]
        exact Γ.inv_mem hγ
      let δ : pullbackStab Γ K x := ⟨⟨x⁻¹ * γ⁻¹ * x, hdK⟩, hdΓ⟩
      have hrel : (δ.1 * y₂)⁻¹ * y₁ ∈ K'.subgroupOf K := by
        rw [Subgroup.mem_subgroupOf]
        change ((x⁻¹ * γ⁻¹ * x) * y₂.1)⁻¹ * y₁.1 ∈ K'
        have hrew : ((x⁻¹ * γ⁻¹ * x) * y₂.1)⁻¹ * y₁.1 = k'⁻¹ := by
          have hy2 : x * y₂.1 = γ * (x * y₁.1) * k' := hmul
          calc
            ((x⁻¹ * γ⁻¹ * x) * y₂.1)⁻¹ * y₁.1 = (x * y₂.1)⁻¹ * γ * (x * y₁.1) := by group
            _ = (γ * (x * y₁.1) * k')⁻¹ * γ * (x * y₁.1) := by rw [hy2]
            _ = k'⁻¹ := by group
        rw [hrew]
        exact K'.inv_mem hk'
      have hsmul : δ • (QuotientGroup.mk y₂ : K ⧸ K'.subgroupOf K) = QuotientGroup.mk y₁ := by
        rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
        exact hrel
      exact Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨δ, hsmul⟩),
     fun q' ↦ Quotient.inductionOn' q' fun g ↦ by
      let q := DoubleCoset.mk Γ K g
      obtain ⟨γ, hγ, k, hkK, hg⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' q)
      let ω₀ : MulAction.orbitRel.Quotient (pullbackStab Γ K q.out) (K ⧸ K'.subgroupOf K) :=
        Quotient.mk'' (QuotientGroup.mk ⟨k, hkK⟩)
      refine ⟨⟨q, ω₀⟩, ?_⟩
      change DoubleCoset.mk Γ K' (q.out * k) = DoubleCoset.mk Γ K' g
      refine DoubleCoset.eq.mpr ⟨γ, hγ, 1, K'.one_mem, ?_⟩
      rw [hg]
      group⟩

/-- Fiber evaluation and bijectivity of `doubleCosetRefinementEquiv`. -/
theorem doubleCosetRefinementEquiv_mk_and_bijective {G : Type*} [Group G] (Γ K K' : Subgroup G)
    (hKK' : K' ≤ K) (q : DoubleCoset.Quotient (Γ : Set G) K) (y : K) :
    doubleCosetRefinementEquiv Γ K K' hKK'
        ⟨q, (Quotient.mk'' (QuotientGroup.mk y) :
          MulAction.orbitRel.Quotient (pullbackStab Γ K q.out) (K ⧸ K'.subgroupOf K))⟩ =
      DoubleCoset.mk Γ K' (q.out * y.1) ∧
      Function.Bijective (doubleCosetRefinementEquiv Γ K K' hKK') := by
  refine ⟨?_, (doubleCosetRefinementEquiv Γ K K' hKK').bijective⟩
  unfold doubleCosetRefinementEquiv
  rfl

private def fiberStabilizerEquiv {G : Type*} [Group G]
    (Γ K K' : Subgroup G) (hKK' : K' ≤ K) (x : G) (y : K) :
    MulAction.stabilizer (pullbackStab Γ K x)
        (QuotientGroup.mk y : K ⧸ K'.subgroupOf K) ≃
      arithStab Γ K' (x * y.1) where
  toFun s :=
    ⟨x * s.1.1.1 * x⁻¹, mem_arithStab_iff.mpr ⟨s.1.2, by
      have hsmul : s.1 • (QuotientGroup.mk y : K ⧸ K'.subgroupOf K) = QuotientGroup.mk y := s.2
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at hsmul
      have hsG : (s.1.1.1 * y.1)⁻¹ * y.1 ∈ K' := Subgroup.mem_subgroupOf.mp hsmul
      have hrew : (x * y.1)⁻¹ * (x * s.1.1.1 * x⁻¹) * (x * y.1) =
          ((s.1.1.1 * y.1)⁻¹ * y.1)⁻¹ := by group
      rw [hrew]
      exact K'.inv_mem hsG⟩⟩
  invFun g :=
    ⟨⟨⟨x⁻¹ * g.1 * x, by
        have hg := (mem_arithStab_iff.mp g.2).2
        have hrew : x⁻¹ * g.1 * x = y.1 * ((x * y.1)⁻¹ * g.1 * (x * y.1)) * y.1⁻¹ := by group
        rw [hrew]
        exact K.mul_mem (K.mul_mem y.2 (hKK' hg)) (K.inv_mem y.2)⟩, by
        change x * (x⁻¹ * g.1 * x) * x⁻¹ ∈ Γ
        have hrew : x * (x⁻¹ * g.1 * x) * x⁻¹ = g.1 := by group
        rw [hrew]
        exact (mem_arithStab_iff.mp g.2).1⟩, by
      rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulAction.Quotient.smul_mk,
        smul_eq_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change ((x⁻¹ * g.1 * x) * y.1)⁻¹ * y.1 ∈ K'
      have hrew : ((x⁻¹ * g.1 * x) * y.1)⁻¹ * y.1 =
          ((x * y.1)⁻¹ * g.1 * (x * y.1))⁻¹ := by group
      rw [hrew]
      exact K'.inv_mem (mem_arithStab_iff.mp g.2).2⟩
  left_inv _ := Subtype.ext (Subtype.ext (Subtype.ext (by group)))
  right_inv _ := Subtype.ext (by group)

/-- Open level-refinement index scaling: for `K' ≤ K ≤ G` of finite relative index `[K : K']`,
`groupArithMass Γ K' = [K : K'] * groupArithMass Γ K`. -/
theorem groupArithMass_of_le {G : Type*} [Group G] (Γ K K' : Subgroup G) (hKK' : K' ≤ K)
    [Finite (K ⧸ K'.subgroupOf K)] [∀ x : G, Finite (arithStab Γ K x)]
    [Fintype (DoubleCoset.Quotient (Γ : Set G) K)]
    [Fintype (DoubleCoset.Quotient (Γ : Set G) K')] :
    groupArithMass Γ K' = (K'.relIndex K : ℚ) * groupArithMass Γ K := by
  classical
  have : ∀ x : G, Finite (pullbackStab Γ K x) := fun x ↦
    Finite.of_equiv (arithStab Γ K x) (pullbackStabEquiv Γ K x).symm
  let instFinPull : ∀ x : G, Fintype (pullbackStab Γ K x) := fun _ ↦ Fintype.ofFinite _
  let instFinOrb : ∀ q : DoubleCoset.Quotient (Γ : Set G) K,
      Fintype (MulAction.orbitRel.Quotient (pullbackStab Γ K q.out) (K ⧸ K'.subgroupOf K)) :=
    fun _ ↦ Fintype.ofFinite _
  let instFinStab : ∀ (q : DoubleCoset.Quotient (Γ : Set G) K)
      (ω : MulAction.orbitRel.Quotient (pullbackStab Γ K q.out) (K ⧸ K'.subgroupOf K)),
      Fintype (MulAction.stabilizer (pullbackStab Γ K q.out) ω.out) :=
    fun _ _ ↦ Fintype.ofFinite _
  unfold groupArithMass groupArithMassOver
  rw [← Equiv.sum_comp (doubleCosetRefinementEquiv Γ K K' hKK'), Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hstab_eq : ∀ ω : MulAction.orbitRel.Quotient (pullbackStab Γ K q.out)
      (K ⧸ K'.subgroupOf K),
      (doubleCosetStabCard Γ K' (doubleCosetRefinementEquiv Γ K K' hKK' ⟨q, ω⟩) : ℚ)⁻¹ =
        (Fintype.card (MulAction.stabilizer (pullbackStab Γ K q.out) ω.out) : ℚ)⁻¹ := fun ω ↦ by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective ω.out
    have hω : (Quotient.mk'' (QuotientGroup.mk y) :
        MulAction.orbitRel.Quotient (pullbackStab Γ K q.out) (K ⧸ K'.subgroupOf K)) = ω :=
      (congrArg Quotient.mk'' hy).trans (Quotient.out_eq' ω)
    have hlhs : doubleCosetStabCard Γ K' (doubleCosetRefinementEquiv Γ K K' hKK' ⟨q, ω⟩) =
        Nat.card (arithStab Γ K' (q.out * y.1)) := by
      rw [← hω, (doubleCosetRefinementEquiv_mk_and_bijective Γ K K' hKK' q y).1,
        doubleCosetStabCard_mk]
    have hrhs : Fintype.card (MulAction.stabilizer (pullbackStab Γ K q.out) ω.out) =
        Nat.card (arithStab Γ K' (q.out * y.1)) := by
      rw [← Nat.card_eq_fintype_card]
      exact (congrArg (fun c ↦ Nat.card (MulAction.stabilizer (pullbackStab Γ K q.out) c))
        hy.symm).trans (Nat.card_congr (fiberStabilizerEquiv Γ K K' hKK' q.out y))
    rw [hlhs, hrhs]
  simp_rw [hstab_eq]
  rw [(sum_inv_card_stabilizer_quotient_eq (pullbackStab Γ K q.out) (K'.subgroupOf K)).2]
  have hcard_pull : Fintype.card (pullbackStab Γ K q.out) = doubleCosetStabCard Γ K q := by
    conv_rhs => rw [← DoubleCoset.out_eq' q, doubleCosetStabCard_mk]
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (pullbackStabEquiv Γ K q.out)
  rw [hcard_pull]
  rfl

/-- Neatness predicate on `(Γ, K)`: every arithmetic stabilizer `Γ ∩ x K x⁻¹` is trivial. -/
def IsNeatLevel {G : Type*} [Group G] (Γ K : Subgroup G) : Prop :=
  ∀ x : G, Subsingleton (arithStab Γ K x)
/-- Subgroup `K` satisfies `IsNeatLevel Γ K` iff every `Nat.card (arithStab Γ K x) = 1`. -/
theorem isNeatLevel_iff_forall_natCard_eq_one {G : Type*} [Group G] (Γ K : Subgroup G) :
    IsNeatLevel Γ K ↔ ∀ x : G, Nat.card (arithStab Γ K x) = 1 := by
  refine forall_congr' fun x ↦ ?_
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun ⟨h, _⟩ ↦ h⟩
/-- The trivial subgroup `⊥ ≤ G` is neat with respect to every `Γ ≤ G`. -/
theorem isNeatLevel_bot {G : Type*} [Group G] (Γ : Subgroup G) :
    IsNeatLevel Γ (⊥ : Subgroup G) := by
  refine fun x ↦ ⟨fun a b ↦ Subtype.ext ?_⟩
  have hone : ∀ u : arithStab Γ (⊥ : Subgroup G) x, u.1 = 1 := fun u ↦ by
    have hu : x⁻¹ * u.1 * x = 1 := Subgroup.mem_bot.mp (mem_arithStab_iff.mp u.2).2
    calc
      u.1 = x * (x⁻¹ * u.1 * x) * x⁻¹ := by group
      _ = x * 1 * x⁻¹ := by rw [hu]
      _ = 1 := by group
  rw [hone a, hone b]

/-- Neatness rigidity: when `K` is neat, `groupArithMass Γ K` equals `#(Γ \ G / K)`. -/
theorem groupArithMass_eq_card_of_isNeatLevel {G : Type*} [Group G] {Γ K : Subgroup G}
    [Fintype (DoubleCoset.Quotient (Γ : Set G) K)] (hNeat : IsNeatLevel Γ K) :
    groupArithMass Γ K = (Fintype.card (DoubleCoset.Quotient (Γ : Set G) K) : ℚ) := by
  unfold groupArithMass groupArithMassOver
  have hterm : ∀ q : DoubleCoset.Quotient (Γ : Set G) K,
      (doubleCosetStabCard Γ K q : ℚ)⁻¹ = 1 := fun q ↦
    Quotient.inductionOn' q fun x ↦ by
      rw [doubleCosetStabCard_mk, Nat.card_eq_one_iff_unique.mpr ⟨hNeat x, inferInstance⟩]
      norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Explicit finite indexed double-coset transversal record for `Γ \ G / K`. -/
structure DoubleCosetDecomp3 (G : Type*) [Group G] where
  /-- Rational / discrete arithmetic subgroup `Γ ≤ G`. -/
  arithSubgroup : Subgroup G
  /-- Compact open level subgroup `K ≤ G`. -/
  levelSubgroup : Subgroup G
  /-- Number of double-coset representatives `h = #(Γ \ G / K)`. -/
  cosetCount : ℕ
  /-- Indexed family of double-coset representatives `x_i ∈ G`. -/
  cosetRep : Fin cosetCount → G

/-- Extensionality for `DoubleCosetDecomp3` when subgroup and count fields match. -/
@[scoped ext (iff := false)]
theorem doubleCosetDecomp3_ext {G : Type*} [Group G] {D₁ D₂ : DoubleCosetDecomp3 G}
    (hArith : D₁.arithSubgroup = D₂.arithSubgroup) (hLevel : D₁.levelSubgroup = D₂.levelSubgroup)
    (hCount : D₁.cosetCount = D₂.cosetCount)
    (hRep : ∀ i : Fin D₁.cosetCount, D₁.cosetRep i = D₂.cosetRep (i.cast hCount)) :
    D₁ = D₂ := by
  cases D₁
  cases D₂
  dsimp only at hArith hLevel hCount hRep
  subst hArith hLevel hCount
  congr
  exact funext hRep
/-- Canonical `Inhabited` instance on `DoubleCosetDecomp3 G`. -/
scoped instance instInhabitedDoubleCosetDecomp3 {G : Type*} [Group G] :
    Inhabited (DoubleCosetDecomp3 G) :=
  ⟨⟨⊤, ⊤, 1, fun _ ↦ 1⟩⟩
/-- Arithmetic stabilizer subgroup `Γ ∩ x_i K x_i⁻¹` at transversal index `i`. -/
def decompStab {G : Type*} [Group G] (D : DoubleCosetDecomp3 G)
    (i : Fin D.cosetCount) : Subgroup G :=
  arithStab D.arithSubgroup D.levelSubgroup (D.cosetRep i)
/-- Rational arithmetic mass `∑_{i < h} (# decompStab D i)⁻¹` of an indexed transversal `D`. -/
noncomputable def decompArithMass {G : Type*} [Group G] (D : DoubleCosetDecomp3 G) : ℚ :=
  ∑ i : Fin D.cosetCount, (Nat.card (decompStab D i) : ℚ)⁻¹
/-- Genus mass `∑_{i : ι} (# Aut i)⁻¹` of a finite genus with finite automorphism groups `Aut i`. -/
noncomputable def genusStabMass {ι : Type*} [Fintype ι] (Aut : ι → Type*)
    [∀ i : ι, Fintype (Aut i)] : ℚ :=
  ∑ i : ι, (Fintype.card (Aut i) : ℚ)⁻¹

/-- Agreement of `decompArithMass D` with `genusStabMass` and positivity for `1 ≤ D.cosetCount`. -/
theorem decompArithMass_eq_genusStabMass_and_pos {G : Type*} [Group G] (D : DoubleCosetDecomp3 G)
    (hCount : 1 ≤ D.cosetCount) [∀ i : Fin D.cosetCount, Fintype (decompStab D i)] :
    decompArithMass D = genusStabMass (fun i : Fin D.cosetCount ↦ decompStab D i) ∧
      0 < genusStabMass (fun i : Fin D.cosetCount ↦ decompStab D i) ∧
      0 < decompArithMass D := by
  have heq : decompArithMass D = genusStabMass (fun i : Fin D.cosetCount ↦ decompStab D i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.card_eq_fintype_card]
  have hpos : 0 < genusStabMass (fun i : Fin D.cosetCount ↦ decompStab D i) := by
    refine Finset.sum_pos (fun i _ ↦ inv_pos.mpr ?_)
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hCount⟩, Finset.mem_univ _⟩
    exact_mod_cast Fintype.card_pos (α := decompStab D i)
  exact ⟨heq, hpos, heq ▸ hpos⟩

/-- Exactness of `D`: bijective double-coset indexing with finite stabilizers. -/
def IsExactDoubleCosetDecomp3 {G : Type*} [Group G] (D : DoubleCosetDecomp3 G) : Prop :=
  Function.Bijective
      (fun i : Fin D.cosetCount ↦
        DoubleCoset.mk D.arithSubgroup D.levelSubgroup (D.cosetRep i)) ∧
    ∀ i : Fin D.cosetCount, Finite (decompStab D i)
/-- Predicate asserting that every stabilizer `decompStab D i` of `D` is trivial. -/
def IsNeatDecomp3 {G : Type*} [Group G] (D : DoubleCosetDecomp3 G) : Prop :=
  ∀ i : Fin D.cosetCount, Subsingleton (decompStab D i)

/-- Representative invariance: for exact `D`, `decompArithMass D` equals `groupArithMass`. -/
theorem decompArithMass_eq_groupArithMass {G : Type*} [Group G] (D : DoubleCosetDecomp3 G)
    [Fintype (DoubleCoset.Quotient (D.arithSubgroup : Set G) D.levelSubgroup)]
    (hExact : IsExactDoubleCosetDecomp3 D) :
    decompArithMass D = groupArithMass D.arithSubgroup D.levelSubgroup := by
  unfold decompArithMass groupArithMass groupArithMassOver
  rw [← Equiv.sum_comp (Equiv.ofBijective _ hExact.1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Nat.card (decompStab D i) : ℚ)⁻¹ =
    (doubleCosetStabCard D.arithSubgroup D.levelSubgroup
      (DoubleCoset.mk D.arithSubgroup D.levelSubgroup (D.cosetRep i)) : ℚ)⁻¹
  rw [doubleCosetStabCard_mk]
  rfl

/-- Neatness rigidity on `DoubleCosetDecomp3`: when `IsNeatDecomp3 D`, `decompArithMass D = h`. -/
theorem decompArithMass_eq_cosetCount_of_isNeatDecomp3 {G : Type*} [Group G]
    {D : DoubleCosetDecomp3 G} (hNeat : IsNeatDecomp3 D) :
    decompArithMass D = (D.cosetCount : ℚ) := by
  unfold decompArithMass
  have hterm : ∀ i : Fin D.cosetCount, (Nat.card (decompStab D i) : ℚ)⁻¹ = 1 := fun i ↦ by
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hNeat i, inferInstance⟩]
    norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-! ### 2. Gross Motive Special L-Values and Gan--Yu Local Parahoric Factors -/

/-- Gross motive special L-value record for `M_{U(3)}^∨(1)` of exponents `(1, 2, 3)`. -/
structure MotiveLValues3 where
  /-- Nonzero rational special value `L(ε_{F/F⁺}, 0) ∈ ℚˣ` of exponent `1`. -/
  lOne : ℚˣ
  /-- Nonzero rational Dedekind zeta value `ζ_{F⁺}(-1) ∈ ℚˣ` of exponent `2`. -/
  zetaNegOne : ℚˣ
  /-- Nonzero rational special value `L(ε_{F/F⁺}, -2) ∈ ℚˣ` of exponent `3`. -/
  lNegTwo : ℚˣ
  /-- Nonnegative dyadic defect exponent `a` in `2⁻ᵃ L(M_{U(3)}^∨(1), 0)`. -/
  dyadicExp : ℕ

/-- Extensionality for `MotiveLValues3`. -/
@[scoped ext]
theorem motiveLValues3_ext {M₁ M₂ : MotiveLValues3}
    (h₁ : M₁.lOne = M₂.lOne) (h₂ : M₁.zetaNegOne = M₂.zetaNegOne)
    (h₃ : M₁.lNegTwo = M₂.lNegTwo) (ha : M₁.dyadicExp = M₂.dyadicExp) :
    M₁ = M₂ := by
  cases M₁
  cases M₂
  congr
/-- Canonical `Inhabited` instance on `MotiveLValues3`. -/
scoped instance instInhabitedMotiveLValues3 : Inhabited MotiveLValues3 := ⟨⟨1, 1, 1, 0⟩⟩
/-- Rational motive special L-value `L(M_{U(3)}^∨(1), 0) = L₁ · Z₂ · L₃ ∈ ℚ`. -/
def motiveSpecialL (M : MotiveLValues3) : ℚ := ((M.lOne * M.zetaNegOne * M.lNegTwo : ℚˣ) : ℚ)
/-- Multiplicative expansion of `motiveSpecialL M` into its three Artin--Tate factors. -/
@[scoped simp]
theorem motiveSpecialL_eq (M : MotiveLValues3) :
    motiveSpecialL M = (M.lOne : ℚ) * (M.zetaNegOne : ℚ) * (M.lNegTwo : ℚ) := rfl
/-- Nonvanishing `motiveSpecialL M ≠ 0` of Gross's motive special L-value. -/
theorem motiveSpecialL_ne_zero (M : MotiveLValues3) : motiveSpecialL M ≠ 0 :=
  Units.ne_zero (M.lOne * M.zetaNegOne * M.lNegTwo)
/-- Dyadic defect factor `(2 ^ a)⁻¹` in a field `E`. -/
def dyadicDefectOver (E : Type*) [Field E] (a : ℕ) : E := ((2 : E) ^ a)⁻¹
/-- Nonvanishing and rational-cast compatibility of `dyadicDefectOver E a`. -/
theorem dyadicDefectOver_ne_zero_and_ratCast (E : Type*) [Field E] [CharZero E] (a : ℕ) :
    dyadicDefectOver E a ≠ 0 ∧ dyadicDefectOver E a = (dyadicDefectOver ℚ a : E) := by
  refine ⟨inv_ne_zero (pow_ne_zero a two_ne_zero), ?_⟩
  unfold dyadicDefectOver
  rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]
/-- Unmodified rational motive mass `2⁻ᵃ * L(M_{U(3)}^∨(1), 0) ∈ ℚ`. -/
def baseMotiveMass (M : MotiveLValues3) : ℚ := dyadicDefectOver ℚ M.dyadicExp * motiveSpecialL M

/-- Nonvanishing of `baseMotiveMass M` and strict positivity whenever `0 < motiveSpecialL M`. -/
theorem baseMotiveMass_ne_zero_and_pos (M : MotiveLValues3) :
    baseMotiveMass M ≠ 0 ∧ (0 < motiveSpecialL M → 0 < baseMotiveMass M) := by
  refine ⟨mul_ne_zero (dyadicDefectOver_ne_zero_and_ratCast ℚ M.dyadicExp).1
    (motiveSpecialL_ne_zero M), fun hPos ↦ ?_⟩
  unfold baseMotiveMass dyadicDefectOver
  exact mul_pos (inv_pos.mpr (by positivity)) hPos

/-- Cardinality `#GL_3(𝔽_q) = (q³ - 1)(q³ - q)(q³ - q²)` at prime power `q`. -/
def gl3FqCard (q : ℕ) : ℕ := (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2)
/-- Cardinality `#U_3(𝔽_{q²}) = (q + 1)(q² - 1)(q³ + 1) q³` at prime power `q`. -/
def u3Fq2Card (q : ℕ) : ℕ := (q + 1) * (q ^ 2 - 1) * (q ^ 3 + 1) * q ^ 3

/-- Cyclotomic factorization of `gl3FqCard q` and positivity of `gl3FqCard q`, `u3Fq2Card q`. -/
theorem gl3FqCard_and_u3Fq2Card_pos (q : ℕ) (hq : 2 ≤ q) :
    1 ≤ q ∧ gl3FqCard q = (q - 1) * (q ^ 2 - 1) * (q ^ 3 - 1) * q ^ 3 ∧
      0 < gl3FqCard q ∧ 0 < u3Fq2Card q := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : 4 ≤ q ^ 2 := by nlinarith
  have hfac : gl3FqCard q = (q - 1) * (q ^ 2 - 1) * (q ^ 3 - 1) * q ^ 3 := by
    unfold gl3FqCard
    zify [hq1, show 1 ≤ q ^ 2 by omega, show 1 ≤ q ^ 3 by nlinarith,
      show q ≤ q ^ 3 by nlinarith, show q ^ 2 ≤ q ^ 3 by nlinarith]
    ring
  have hm1 : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have hm2 : 0 < q ^ 2 - 1 := Nat.sub_pos_of_lt (by omega)
  have hm3 : 0 < q ^ 3 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  have hq3p : 0 < q ^ 3 := by positivity
  have hposU : 0 < u3Fq2Card q := by
    unfold u3Fq2Card
    have hp1 : 0 < q + 1 := by omega
    have hp3 : 0 < q ^ 3 + 1 := by positivity
    positivity
  exact ⟨hq1, hfac, hfac ▸ by positivity, hposU⟩

/-- Gan--Yu hyperspecial local volume factor `λ_split(q) = (q - 1)(q² - 1)(q³ - 1) / q⁶`. -/
def splitLocalFactor (q : ℕ) : ℚ :=
  ((q : ℚ) - 1) * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 3 - 1) / (q : ℚ) ^ 6
/-- Gan--Yu hyperspecial local volume factor `λ_inert(q) = (q + 1)(q² - 1)(q³ + 1) / q⁶`. -/
def inertLocalFactor (q : ℕ) : ℚ :=
  ((q : ℚ) + 1) * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 3 + 1) / (q : ℚ) ^ 6

/-- Euler-product and `#GL_3(𝔽_q) / q⁹` identities for `splitLocalFactor q` (`2 ≤ q`). -/
theorem splitLocalFactor_identities (q : ℕ) (hq : 2 ≤ q) :
    (q : ℚ) ≠ 0 ∧ ((q : ℚ) ^ 9) ≠ 0 ∧
      splitLocalFactor q =
        (1 - (q : ℚ)⁻¹) * (1 - ((q : ℚ) ^ 2)⁻¹) * (1 - ((q : ℚ) ^ 3)⁻¹) ∧
      splitLocalFactor q = (gl3FqCard q : ℚ) / (q : ℚ) ^ 9 := by
  have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  refine ⟨hq_ne, pow_ne_zero 9 hq_ne, ?_, ?_⟩
  · unfold splitLocalFactor
    field_simp [hq_ne]
  · obtain ⟨hq1, hfac, _, _⟩ := gl3FqCard_and_u3Fq2Card_pos q hq
    have hq2 : 4 ≤ q ^ 2 := by nlinarith
    have hcast : (gl3FqCard q : ℚ) =
        ((q : ℚ) - 1) * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 3 - 1) * (q : ℚ) ^ 3 := by
      rw [hfac]
      push_cast [hq1, show 1 ≤ q ^ 2 by omega, show 1 ≤ q ^ 3 by nlinarith]
      ring
    rw [hcast]
    unfold splitLocalFactor
    field_simp [hq_ne]

/-- Euler-product and `#U_3(𝔽_{q²}) / q⁹` identities for `inertLocalFactor q` (`2 ≤ q`). -/
theorem inertLocalFactor_identities (q : ℕ) (hq : 2 ≤ q) :
    (q : ℚ) ≠ 0 ∧ ((q : ℚ) ^ 9) ≠ 0 ∧
      inertLocalFactor q =
        (1 + (q : ℚ)⁻¹) * (1 - ((q : ℚ) ^ 2)⁻¹) * (1 + ((q : ℚ) ^ 3)⁻¹) ∧
      inertLocalFactor q = (u3Fq2Card q : ℚ) / (q : ℚ) ^ 9 := by
  have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  refine ⟨hq_ne, pow_ne_zero 9 hq_ne, ?_, ?_⟩
  · unfold inertLocalFactor
    field_simp [hq_ne]
  · have hcast : (u3Fq2Card q : ℚ) =
        ((q : ℚ) + 1) * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 3 + 1) * (q : ℚ) ^ 3 := by
      unfold u3Fq2Card
      push_cast [show 1 ≤ q ^ 2 by nlinarith]
      ring
    rw [hcast]
    unfold inertLocalFactor
    field_simp [hq_ne]

/-- Strict positivity and nonvanishing of `splitLocalFactor q` and `inertLocalFactor q`. -/
theorem split_and_inert_localFactor_pos (q : ℕ) (hq : 2 ≤ q) :
    0 < splitLocalFactor q ∧ splitLocalFactor q ≠ 0 ∧
      0 < inertLocalFactor q ∧ inertLocalFactor q ≠ 0 := by
  obtain ⟨_, _, hposG, hposU⟩ := gl3FqCard_and_u3Fq2Card_pos q hq
  have hq9 : (0 : ℚ) < (q : ℚ) ^ 9 := by
    have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hsp : 0 < splitLocalFactor q :=
    (splitLocalFactor_identities q hq).2.2.2.symm ▸ div_pos (by exact_mod_cast hposG) hq9
  have hin : 0 < inertLocalFactor q :=
    (inertLocalFactor_identities q hq).2.2.2.symm ▸ div_pos (by exact_mod_cast hposU) hq9
  exact ⟨hsp, ne_of_gt hsp, hin, ne_of_gt hin⟩

/-- Exact gap `λ_inert(q) - λ_split(q) = 2 (q⁴ - 1) / q⁵` and `λ_split(q) < λ_inert(q)`. -/
theorem inertLocalFactor_sub_splitLocalFactor (q : ℕ) (hq : 2 ≤ q) :
    ((q : ℚ) ^ 5) ≠ 0 ∧
      inertLocalFactor q - splitLocalFactor q = 2 * ((q : ℚ) ^ 4 - 1) / (q : ℚ) ^ 5 ∧
      splitLocalFactor q < inertLocalFactor q := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos
  have hdiff : inertLocalFactor q - splitLocalFactor q =
      2 * ((q : ℚ) ^ 4 - 1) / (q : ℚ) ^ 5 := by
    unfold inertLocalFactor splitLocalFactor
    field_simp [hq_ne]
    ring
  have hlt : splitLocalFactor q < inertLocalFactor q := by
    rw [← sub_pos, hdiff]
    have hq4 : (16 : ℚ) ≤ (q : ℚ) ^ 4 := by exact_mod_cast Nat.pow_le_pow_left hq 4
    exact div_pos (by linarith) (by positivity)
  exact ⟨pow_ne_zero 5 hq_ne, hdiff, hlt⟩

/-- Principal congruence kernel local Haar density `q⁻⁹` for `K_v(p)` of dimension `9`. -/
def congruenceLocalDensity (q : ℕ) : ℚ := ((q : ℚ) ^ 9)⁻¹

/-- Index scaling `congruenceLocalDensity q = λ_split / #GL_3(𝔽_q) = λ_inert / #U_3(𝔽_{q²})`. -/
theorem congruenceLocalDensity_eq_quotients (q : ℕ) (hq : 2 ≤ q) :
    (gl3FqCard q : ℚ) ≠ 0 ∧ (u3Fq2Card q : ℚ) ≠ 0 ∧
      congruenceLocalDensity q = splitLocalFactor q / (gl3FqCard q : ℚ) ∧
      congruenceLocalDensity q = inertLocalFactor q / (u3Fq2Card q : ℚ) := by
  obtain ⟨_, _, hposG, hposU⟩ := gl3FqCard_and_u3Fq2Card_pos q hq
  have hgl : (gl3FqCard q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hposG
  have hu3 : (u3Fq2Card q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hposU
  obtain ⟨_, hq9_ne, _, hsp⟩ := splitLocalFactor_identities q hq
  obtain ⟨_, _, _, hin⟩ := inertLocalFactor_identities q hq
  refine ⟨hgl, hu3, ?_, ?_⟩
  · unfold congruenceLocalDensity
    rw [hsp]
    field_simp [hgl, hq9_ne]
  · unfold congruenceLocalDensity
    rw [hin]
    field_simp [hu3, hq9_ne]

/-- Gan--Yu local parahoric factor record at a finite place `v` of `F⁺`. -/
structure LocalParahoricFactor3 where
  /-- Residue field cardinality `q_v = #(𝒪_{F⁺,v} / 𝔭_v)`. -/
  residueCard : ℕ
  /-- Hyperspecial local Euler/density factor `λ_v^{hs} ∈ ℚˣ`. -/
  hyperspecialFactor : ℚˣ
  /-- Open-compact subgroup index `[G(𝒪_v) : K_v]`. -/
  levelIndex : ℕ
  /-- Local parahoric / congruence volume factor `λ_v(K_v) ∈ ℚˣ`. -/
  parahoricFactor : ℚˣ

/-- Extensionality for `LocalParahoricFactor3`. -/
@[scoped ext]
theorem localParahoricFactor3_ext {L₁ L₂ : LocalParahoricFactor3}
    (hq : L₁.residueCard = L₂.residueCard) (hhs : L₁.hyperspecialFactor = L₂.hyperspecialFactor)
    (hidx : L₁.levelIndex = L₂.levelIndex) (hpar : L₁.parahoricFactor = L₂.parahoricFactor) :
    L₁ = L₂ := by
  cases L₁
  cases L₂
  congr
/-- Canonical `Inhabited` instance on `LocalParahoricFactor3`. -/
scoped instance instInhabitedLocalParahoricFactor3 : Inhabited LocalParahoricFactor3 :=
  ⟨⟨2, 1, 1, 1⟩⟩
/-- Coherence predicate `λ_v(K_v) * [G(𝒪_v) : K_v] = λ_v^{hs}` with `2 ≤ q_v` and `1 ≤ m_v`. -/
def IsCoherentLocalFactor3 (L : LocalParahoricFactor3) : Prop :=
  (L.parahoricFactor : ℚ) * (L.levelIndex : ℚ) = (L.hyperspecialFactor : ℚ) ∧
    2 ≤ L.residueCard ∧ 1 ≤ L.levelIndex
/-- Euler-normalized local factor `λ_v(K_v) / λ_v^{hs} ∈ ℚˣ`. -/
def eulerNormalizedFactorUnit (L : LocalParahoricFactor3) : ℚˣ :=
  L.parahoricFactor * L.hyperspecialFactor⁻¹
/-- Split hyperspecial local factor record at residue cardinality `2 ≤ q`. -/
def splitHyperspecialFactor3 (q : ℕ) (hq : 2 ≤ q) : LocalParahoricFactor3 :=
  ⟨q, Units.mk0 (splitLocalFactor q) (split_and_inert_localFactor_pos q hq).2.1,
    1, Units.mk0 (splitLocalFactor q) (split_and_inert_localFactor_pos q hq).2.1⟩
/-- Unramified-inert hyperspecial local factor record at residue cardinality `2 ≤ q`. -/
def inertHyperspecialFactor3 (q : ℕ) (hq : 2 ≤ q) : LocalParahoricFactor3 :=
  ⟨q, Units.mk0 (inertLocalFactor q) (split_and_inert_localFactor_pos q hq).2.2.2,
    1, Units.mk0 (inertLocalFactor q) (split_and_inert_localFactor_pos q hq).2.2.2⟩
/-- Split principal congruence level `K_v(𝔭_v)` factor record at residue cardinality `2 ≤ q`. -/
def splitCongruenceFactor3 (q : ℕ) (hq : 2 ≤ q) : LocalParahoricFactor3 :=
  ⟨q, Units.mk0 (splitLocalFactor q) (split_and_inert_localFactor_pos q hq).2.1,
    gl3FqCard q, Units.mk0 (congruenceLocalDensity q)
      (inv_ne_zero (splitLocalFactor_identities q hq).2.1)⟩
/-- Unramified-inert principal congruence level `K_v(𝔭_v)` factor record at `2 ≤ q`. -/
def inertCongruenceFactor3 (q : ℕ) (hq : 2 ≤ q) : LocalParahoricFactor3 :=
  ⟨q, Units.mk0 (inertLocalFactor q) (split_and_inert_localFactor_pos q hq).2.2.2,
    u3Fq2Card q, Units.mk0 (congruenceLocalDensity q)
      (inv_ne_zero (inertLocalFactor_identities q hq).2.1)⟩

/-- All four canonical Gan--Yu local factor constructors satisfy `IsCoherentLocalFactor3`. -/
theorem isCoherentLocalFactor3_canonical (q : ℕ) (hq : 2 ≤ q) :
    IsCoherentLocalFactor3 (splitHyperspecialFactor3 q hq) ∧
      IsCoherentLocalFactor3 (inertHyperspecialFactor3 q hq) ∧
      IsCoherentLocalFactor3 (splitCongruenceFactor3 q hq) ∧
      IsCoherentLocalFactor3 (inertCongruenceFactor3 q hq) := by
  obtain ⟨hgl_ne, hu3_ne, hsp_c, hin_c⟩ := congruenceLocalDensity_eq_quotients q hq
  obtain ⟨_, _, hposG, hposU⟩ := gl3FqCard_and_u3Fq2Card_pos q hq
  refine ⟨⟨by simp [splitHyperspecialFactor3], hq, le_rfl⟩,
    ⟨by simp [inertHyperspecialFactor3], hq, le_rfl⟩, ?_, ?_⟩
  · refine ⟨?_, hq, Nat.succ_le_of_lt hposG⟩
    change congruenceLocalDensity q * (gl3FqCard q : ℚ) = splitLocalFactor q
    rw [hsp_c, div_mul_cancel₀ _ hgl_ne]
  · refine ⟨?_, hq, Nat.succ_le_of_lt hposU⟩
    change congruenceLocalDensity q * (u3Fq2Card q : ℚ) = inertLocalFactor q
    rw [hin_c, div_mul_cancel₀ _ hu3_ne]

/-- Global Gross--Gan--Yu arithmetic mass formula record. -/
structure ArithMassFormula3 where
  /-- Global motive special L-value triple and dyadic defect exponent. -/
  motive : MotiveLValues3
  /-- Number of finite places in the finite modification set `S`. -/
  numPlaces : ℕ
  /-- Local parahoric factor record at each place in `S`. -/
  localPlace : Fin numPlaces → LocalParahoricFactor3

/-- Extensionality for `ArithMassFormula3`. -/
@[scoped ext (iff := false)]
theorem arithMassFormula3_ext {F₁ F₂ : ArithMassFormula3}
    (hm : F₁.motive = F₂.motive) (hn : F₁.numPlaces = F₂.numPlaces)
    (hl : ∀ i : Fin F₁.numPlaces, F₁.localPlace i = F₂.localPlace (i.cast hn)) : F₁ = F₂ := by
  cases F₁
  cases F₂
  dsimp only at hm hn hl
  subst hm hn
  congr
  exact funext hl
/-- Canonical `Inhabited` instance on `ArithMassFormula3`. -/
scoped instance instInhabitedArithMassFormula3 : Inhabited ArithMassFormula3 :=
  ⟨⟨default, 1, fun _ ↦ default⟩⟩
/-- `S`-depleted motive special L-value `L^S(M_{U(3)}^∨(1), 0) = L(M^∨(1), 0) * ∏ λ_v^{hs}`. -/
def depletedMotiveL (F : ArithMassFormula3) : ℚ :=
  motiveSpecialL F.motive * ∏ i : Fin F.numPlaces, ((F.localPlace i).hyperspecialFactor : ℚ)
/-- Gross--Gan--Yu predicted arithmetic mass `2⁻ᵃ * L^S(M^∨(1), 0) * ∏ λ_v(K_v)⁻¹ ∈ ℚ`. -/
def predictedMass (F : ArithMassFormula3) : ℚ :=
  dyadicDefectOver ℚ F.motive.dyadicExp * depletedMotiveL F *
    ∏ i : Fin F.numPlaces, (((F.localPlace i).parahoricFactor⁻¹ : ℚˣ) : ℚ)

/-- Equivalence of `S`-depleted and Euler-normalized mass expressions and nonvanishing. -/
theorem predictedMass_eq_baseMotiveMass_mul_prod (F : ArithMassFormula3) :
    depletedMotiveL F ≠ 0 ∧ predictedMass F ≠ 0 ∧
      predictedMass F =
        baseMotiveMass F.motive *
          ∏ i : Fin F.numPlaces, (((eulerNormalizedFactorUnit (F.localPlace i))⁻¹ : ℚˣ) : ℚ) := by
  have hdep : depletedMotiveL F ≠ 0 := mul_ne_zero (motiveSpecialL_ne_zero F.motive)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _)
  have hrew : predictedMass F = baseMotiveMass F.motive *
      ∏ i : Fin F.numPlaces, (((eulerNormalizedFactorUnit (F.localPlace i))⁻¹ : ℚˣ) : ℚ) := by
    unfold predictedMass depletedMotiveL baseMotiveMass eulerNormalizedFactorUnit
    rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← mul_assoc]
    refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [mul_inv_rev, inv_inv, Units.val_mul]
  exact ⟨hdep, hrew ▸ mul_ne_zero (baseMotiveMass_ne_zero_and_pos F.motive).1
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _), hrew⟩

/-- For coherent local factors, `predictedMass F = baseMotiveMass F.motive * ∏ [G(𝒪_v) : K_v]`. -/
theorem predictedMass_eq_baseMotiveMass_mul_prod_index {F : ArithMassFormula3}
    (hCoh : ∀ i : Fin F.numPlaces, IsCoherentLocalFactor3 (F.localPlace i)) :
    predictedMass F =
      baseMotiveMass F.motive * ∏ i : Fin F.numPlaces, ((F.localPlace i).levelIndex : ℚ) := by
  rw [(predictedMass_eq_baseMotiveMass_mul_prod F).2.2]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨hrel, _, _⟩ := hCoh i
  have hpar_ne : ((F.localPlace i).parahoricFactor : ℚ) ≠ 0 := Units.ne_zero _
  unfold eulerNormalizedFactorUnit
  rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, ← hrel]
  field_simp [hpar_ne]

/-- Gross--Gan--Yu local-modification ratio formula across `v ∈ S`. -/
theorem predictedMass_ratio_eq_prod_local_ratio (motive : MotiveLValues3) (n : ℕ)
    (L L' : Fin n → LocalParahoricFactor3)
    (hHS : ∀ i : Fin n, (L' i).hyperspecialFactor = (L i).hyperspecialFactor) :
    predictedMass ⟨motive, n, L⟩ ≠ 0 ∧
      (∀ i : Fin n, ((L' i).parahoricFactor : ℚ) ≠ 0) ∧
      predictedMass ⟨motive, n, L'⟩ / predictedMass ⟨motive, n, L⟩ =
        ∏ i : Fin n, (((L i).parahoricFactor : ℚ) / ((L' i).parahoricFactor : ℚ)) := by
  obtain ⟨hdep_ne, hne, _⟩ := predictedMass_eq_baseMotiveMass_mul_prod ⟨motive, n, L⟩
  have hL'_ne : ∀ i : Fin n, ((L' i).parahoricFactor : ℚ) ≠ 0 := fun _ ↦ Units.ne_zero _
  refine ⟨hne, hL'_ne, ?_⟩
  have hdep : depletedMotiveL ⟨motive, n, L'⟩ = depletedMotiveL ⟨motive, n, L⟩ := by
    unfold depletedMotiveL
    exact congrArg (motiveSpecialL motive * ·) (Finset.prod_congr rfl fun i _ ↦ by rw [hHS i])
  have hbase_ne := mul_ne_zero (dyadicDefectOver_ne_zero_and_ratCast ℚ motive.dyadicExp).1 hdep_ne
  unfold predictedMass
  dsimp only
  rw [hdep, mul_div_mul_left _ _ hbase_ne, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hLi_ne : ((L i).parahoricFactor : ℚ) ≠ 0 := Units.ne_zero _
  have hL'i_ne : ((L' i).parahoricFactor : ℚ) ≠ 0 := hL'_ne i
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  field_simp [hLi_ne, hL'i_ne]

/-- Compatibility predicate `IsExactDoubleCosetDecomp3 D ∧ decompArithMass D = predictedMass F`. -/
def ObeysGrossMass3 {G : Type*} [Group G] (D : DoubleCosetDecomp3 G)
    (F : ArithMassFormula3) : Prop :=
  IsExactDoubleCosetDecomp3 D ∧ decompArithMass D = predictedMass F

/-- Open level-refinement permanence of the Gross--Gan--Yu mass formula. -/
theorem groupArithMass_eq_predictedMass_of_refinement {G : Type*} [Group G]
    (Γ K K' : Subgroup G) (hKK' : K' ≤ K) [Finite (K ⧸ K'.subgroupOf K)]
    [∀ x : G, Finite (arithStab Γ K x)] [Fintype (DoubleCoset.Quotient (Γ : Set G) K)]
    [Fintype (DoubleCoset.Quotient (Γ : Set G) K')] (motive : MotiveLValues3) (n : ℕ)
    (L L' : Fin n → LocalParahoricFactor3)
    (hHS : ∀ i : Fin n, (L' i).hyperspecialFactor = (L i).hyperspecialFactor)
    (hBase : groupArithMass Γ K = predictedMass ⟨motive, n, L⟩)
    (hIndex : (K'.relIndex K : ℚ) =
      ∏ i : Fin n, (((L i).parahoricFactor : ℚ) / ((L' i).parahoricFactor : ℚ))) :
    groupArithMass Γ K' = predictedMass ⟨motive, n, L'⟩ := by
  obtain ⟨hne, _, hrat⟩ := predictedMass_ratio_eq_prod_local_ratio motive n L L' hHS
  rw [groupArithMass_of_le Γ K K' hKK', hBase, hIndex, ← hrat, div_mul_cancel₀ _ hne]

/-! ### 3. Algebraic Modular Forms `S_λ(K, R)` and Finite Free `R`-Rank -/

/-- Stabilizer-invariant `R`-submodule `W^H = { w : W | ∀ γ : H, γ • w = w }`. -/
def fixedSubmodule (R H W : Type*) [Semiring R] [AddCommMonoid W] [Module R W]
    [Monoid H] [DistribMulAction H W] [SMulCommClass H R W] : Submodule R W :=
  ⨅ γ : H, LinearMap.eqLocus
    { toFun := fun w ↦ γ • w, map_add' := smul_add γ, map_smul' := smul_comm γ } LinearMap.id
/-- Pointwise characterization `w ∈ fixedSubmodule R H W ↔ ∀ γ : H, γ • w = w`. -/
@[scoped simp]
theorem mem_fixedSubmodule_iff {R H W : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    [Monoid H] [DistribMulAction H W] [SMulCommClass H R W] {w : W} :
    w ∈ fixedSubmodule R H W ↔ ∀ γ : H, γ • w = w := by
  rw [fixedSubmodule, Submodule.mem_iInf]
  rfl
/-- Submodule of Gross algebraic modular forms on `ι` with `Γ i`-equivariant values in `W`. -/
def algFormModule3 (R : Type*) {ι : Type*} (Γ : ι → Type*) (W : Type*)
    [Semiring R] [AddCommMonoid W] [Module R W] [∀ i : ι, Monoid (Γ i)]
    [∀ i : ι, DistribMulAction (Γ i) W] [∀ i : ι, SMulCommClass (Γ i) R W] :
    Submodule R (ι → W) :=
  Submodule.pi Set.univ fun i : ι ↦ fixedSubmodule R (Γ i) W
/-- Membership `f ∈ algFormModule3 R Γ W ↔ ∀ i (γ : Γ i), γ • f i = f i`. -/
@[scoped simp]
theorem mem_algFormModule3_iff {R : Type*} {ι : Type*} {Γ : ι → Type*} {W : Type*}
    [Semiring R] [AddCommMonoid W] [Module R W] [∀ i : ι, Monoid (Γ i)]
    [∀ i : ι, DistribMulAction (Γ i) W] [∀ i : ι, SMulCommClass (Γ i) R W] {f : ι → W} :
    f ∈ algFormModule3 R Γ W ↔ ∀ (i : ι) (γ : Γ i), γ • f i = f i := by
  simp [algFormModule3, Submodule.mem_pi]

/-- Canonical `R`-linear equivalence `algFormModule3 R Γ W ≃ₗ[R] ∏ᵢ W^{Γᵢ}`. -/
def algFormEquivPiFixed (R : Type*) {ι : Type*} (Γ : ι → Type*) (W : Type*)
    [Semiring R] [AddCommMonoid W] [Module R W] [∀ i : ι, Monoid (Γ i)]
    [∀ i : ι, DistribMulAction (Γ i) W] [∀ i : ι, SMulCommClass (Γ i) R W] :
    algFormModule3 R Γ W ≃ₗ[R] (∀ i : ι, fixedSubmodule R (Γ i) W) where
  toFun f i := ⟨f.1 i, mem_fixedSubmodule_iff.mpr ((mem_algFormModule3_iff.mp f.2) i)⟩
  invFun g :=
    ⟨fun i ↦ (g i).1, mem_algFormModule3_iff.mpr fun i ↦ mem_fixedSubmodule_iff.mp (g i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Zero preservation and bijectivity of `algFormEquivPiFixed R Γ W`. -/
theorem algFormEquivPiFixed_zero_and_bijective (R : Type*) {ι : Type*} (Γ : ι → Type*) (W : Type*)
    [Semiring R] [AddCommMonoid W] [Module R W] [∀ i : ι, Monoid (Γ i)]
    [∀ i : ι, DistribMulAction (Γ i) W] [∀ i : ι, SMulCommClass (Γ i) R W] :
    algFormEquivPiFixed R Γ W 0 = 0 ∧ Function.Bijective (algFormEquivPiFixed R Γ W) :=
  ⟨map_zero _, (algFormEquivPiFixed R Γ W).bijective⟩

/-- Over a Noetherian ring `R`, finite `ι` and finitely generated `W` imply `Module.Finite R`. -/
theorem moduleFinite_algFormModule3 (R : Type*) {ι : Type*} (Γ : ι → Type*) (W : Type*)
    [Ring R] [IsNoetherianRing R] [AddCommGroup W] [Module R W] [Finite ι] [Module.Finite R W]
    [∀ i : ι, Monoid (Γ i)] [∀ i : ι, DistribMulAction (Γ i) W]
    [∀ i : ι, SMulCommClass (Γ i) R W] :
    Module.Finite R (algFormModule3 R Γ W) := by
  have : IsNoetherian R W := isNoetherian_of_isNoetherianRing_of_finite R W
  have : IsNoetherian R (ι → W) := isNoetherian_pi'
  exact Module.IsNoetherian.finite R (algFormModule3 R Γ W)

/-- Neatness freeness and rank: trivial stabilizers and `W ≃ₗ[R] (Fin d → R)` give rank `#ι * d`. -/
theorem moduleFree_and_finrank_algFormModule3_of_neat (R : Type*) {ι : Type*} [Fintype ι]
    (Γ : ι → Type*) (W : Type*) {d : ℕ} [Semiring R] [StrongRankCondition R]
    [AddCommMonoid W] [Module R W] [∀ i : ι, Monoid (Γ i)]
    [∀ i : ι, DistribMulAction (Γ i) W] [∀ i : ι, SMulCommClass (Γ i) R W]
    (hNeat : ∀ i : ι, Subsingleton (Γ i)) (eW : W ≃ₗ[R] (Fin d → R)) :
    Module.Free R (algFormModule3 R Γ W) ∧
      Module.Finite R (algFormModule3 R Γ W) ∧
      Module.finrank R (algFormModule3 R Γ W) = Fintype.card ι * d := by
  have htop : algFormModule3 R Γ W = ⊤ := by
    ext f
    rw [mem_algFormModule3_iff]
    simp only [Submodule.mem_top, iff_true]
    intro i γ
    have : Subsingleton (Γ i) := hNeat i
    rw [Subsingleton.elim γ 1, one_smul]
  let e : algFormModule3 R Γ W ≃ₗ[R] (ι → Fin d → R) :=
    (LinearEquiv.ofTop (algFormModule3 R Γ W) htop).trans
      (LinearEquiv.piCongrRight fun _ : ι ↦ eW)
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype R]
  simp

/-- Module of algebraic modular forms attached to a transversal `D` and `G`-module `W`. -/
def decompAlgForms (R : Type*) {G : Type*} [Group G] (D : DoubleCosetDecomp3 G) (W : Type*)
    [Semiring R] [AddCommMonoid W] [Module R W] [DistribMulAction G W] [SMulCommClass G R W] :
    Submodule R (Fin D.cosetCount → W) :=
  algFormModule3 R (fun i : Fin D.cosetCount ↦ decompStab D i) W

/-- At neat `D`, `decompAlgForms R D W` is finite free of rank `D.cosetCount * d = Mass(D) * d`. -/
theorem finrank_decompAlgForms_eq_mass_mul_of_neat (R : Type*) [CommRing R] [Nontrivial R]
    {G : Type*} [Group G] {D : DoubleCosetDecomp3 G} (W : Type*) {d : ℕ}
    [AddCommMonoid W] [Module R W] [DistribMulAction G W] [SMulCommClass G R W]
    (hNeat : IsNeatDecomp3 D) (eW : W ≃ₗ[R] (Fin d → R)) :
    Module.Free R (decompAlgForms R D W) ∧
      Module.Finite R (decompAlgForms R D W) ∧
      Module.finrank R (decompAlgForms R D W) = D.cosetCount * d ∧
      (Module.finrank R (decompAlgForms R D W) : ℚ) = decompArithMass D * (d : ℚ) := by
  obtain ⟨hFree, hFin, hRank⟩ :=
    moduleFree_and_finrank_algFormModule3_of_neat R
      (fun i : Fin D.cosetCount ↦ decompStab D i) W hNeat eW
  rw [Fintype.card_fin] at hRank
  have hRankD : Module.finrank R (decompAlgForms R D W) = D.cosetCount * d := hRank
  refine ⟨hFree, hFin, hRankD, ?_⟩
  rw [hRankD, decompArithMass_eq_cosetCount_of_isNeatDecomp3 hNeat]
  push_cast
  rfl

/-- Under `ObeysGrossMass3 D F` and neatness, `finrank` equals `predictedMass F * d`. -/
theorem finrank_decompAlgForms_eq_predictedMass_mul (R : Type*) [CommRing R] [Nontrivial R]
    {G : Type*} [Group G] {D : DoubleCosetDecomp3 G} {F : ArithMassFormula3} (W : Type*) {d : ℕ}
    [AddCommMonoid W] [Module R W] [DistribMulAction G W] [SMulCommClass G R W]
    (hMass : ObeysGrossMass3 D F) (hNeat : IsNeatDecomp3 D) (eW : W ≃ₗ[R] (Fin d → R)) :
    Module.Finite R (decompAlgForms R D W) ∧
      (Module.finrank R (decompAlgForms R D W) : ℚ) = predictedMass F * (d : ℚ) := by
  obtain ⟨_, hFin, _, hEq⟩ := finrank_decompAlgForms_eq_mass_mul_of_neat R W hNeat eW
  exact ⟨hFin, hEq.trans (by rw [hMass.2])⟩

/-! ### 4. Closed Ground Realizations (Gaussian, Eisenstein, `Sym(3)`) and Sharpness -/

/-- Closed Gaussian CM (`ℚ(i)/ℚ`) motive L-values: `(1/2, -1/12, -1/2)` with `dyadicExp = 3`. -/
def gaussianMotive3 : MotiveLValues3 :=
  ⟨Units.mk0 (1 / 2 : ℚ) (by norm_num), Units.mk0 (-1 / 12 : ℚ) (by norm_num),
    Units.mk0 (-1 / 2 : ℚ) (by norm_num), 3⟩
/-- Closed Eisenstein CM (`ℚ(√-3)/ℚ`) motive L-values: `(1/3, -1/12, -2/9)` with `dyadicExp = 3`. -/
def eisensteinMotive3 : MotiveLValues3 :=
  ⟨Units.mk0 (1 / 3 : ℚ) (by norm_num), Units.mk0 (-1 / 12 : ℚ) (by norm_num),
    Units.mk0 (-2 / 9 : ℚ) (by norm_num), 3⟩
/-- Closed inert prime `q = 3` congruence factor for `ℚ(i)/ℚ` (`#U_3(𝔽_9) = 24192`). -/
def gaussianInertThreeCongruence3 : LocalParahoricFactor3 := inertCongruenceFactor3 3 (by decide)
/-- Closed split prime `q = 2` congruence factor (`#GL_3(𝔽_2) = 168`). -/
def splitTwoCongruence3 : LocalParahoricFactor3 := splitCongruenceFactor3 2 (by decide)
/-- Closed Gaussian unimodular mass formula record (`predictedMass = 1 / 384`). -/
def gaussianMass3 : ArithMassFormula3 :=
  ⟨gaussianMotive3, 1, fun _ ↦ inertHyperspecialFactor3 3 (by decide)⟩
/-- Closed Gaussian principal-congruence level-`3` mass formula record (`predictedMass = 63`). -/
def neatLevelThreeMass3 : ArithMassFormula3 :=
  ⟨gaussianMotive3, 1, fun _ ↦ gaussianInertThreeCongruence3⟩
/-- Closed Eisenstein unimodular mass formula record (`predictedMass = 1 / 1296`). -/
def eisensteinMass3 : ArithMassFormula3 :=
  ⟨eisensteinMotive3, 2,
    ![inertHyperspecialFactor3 2 (by decide), splitHyperspecialFactor3 7 (by decide)]⟩

/-- Closed evaluation of Gaussian and Eisenstein motive L-values and predicted masses. -/
theorem closed_gaussian_and_eisenstein_mass_values :
    (motiveSpecialL gaussianMotive3 = 1 / 48 ∧ motiveSpecialL eisensteinMotive3 = 1 / 162) ∧
      predictedMass gaussianMass3 = 1 / 384 ∧
      predictedMass neatLevelThreeMass3 = 63 ∧
      predictedMass eisensteinMass3 = 1 / 1296 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [gaussianMotive3]
    norm_num
  · simp [eisensteinMotive3]
    norm_num
  · unfold gaussianMass3
    simp [predictedMass, depletedMotiveL, dyadicDefectOver, gaussianMotive3,
      inertHyperspecialFactor3, inertLocalFactor]
    norm_num
  · unfold neatLevelThreeMass3
    simp [predictedMass, depletedMotiveL, dyadicDefectOver, gaussianMotive3,
      gaussianInertThreeCongruence3, inertCongruenceFactor3, inertLocalFactor,
      congruenceLocalDensity]
    norm_num
  · unfold eisensteinMass3
    simp [predictedMass, depletedMotiveL, dyadicDefectOver, eisensteinMotive3,
      Fin.prod_univ_two, inertHyperspecialFactor3, splitHyperspecialFactor3, inertLocalFactor,
      splitLocalFactor]
    norm_num

/-- Coherence and closed values `#U_3(𝔽_9) = 24192`, `λ_inert(3)`, `#GL_3(𝔽_2) = 168`, `λ_split(2)`.
-/
theorem closed_local_factor_evaluations :
    (IsCoherentLocalFactor3 gaussianInertThreeCongruence3 ∧
      gaussianInertThreeCongruence3.levelIndex = 24192 ∧ inertLocalFactor 3 = 896 / 729) ∧
    (IsCoherentLocalFactor3 splitTwoCongruence3 ∧
      splitTwoCongruence3.levelIndex = 168 ∧ splitLocalFactor 2 = 21 / 64) := by
  refine ⟨⟨(isCoherentLocalFactor3_canonical 3 (by decide)).2.2.2,
    by simp [gaussianInertThreeCongruence3, inertCongruenceFactor3, u3Fq2Card], ?_⟩,
    ⟨(isCoherentLocalFactor3_canonical 2 (by decide)).2.2.1,
    by simp [splitTwoCongruence3, splitCongruenceFactor3, gl3FqCard], ?_⟩⟩
  · unfold inertLocalFactor
    norm_num
  · unfold splitLocalFactor
    norm_num

/-- Closed single-class Gaussian unimodular transversal (`#Γ = 4³ * 3! = 384`). -/
def gaussianUnimodDecomp3 :
    DoubleCosetDecomp3 ((Fin 3 → Multiplicative (ZMod 4)) × Equiv.Perm (Fin 3)) :=
  ⟨⊤, ⊤, 1, fun _ ↦ 1⟩
/-- Closed single-class Eisenstein unimodular transversal (`#Γ = 6³ * 3! = 1296`). -/
def eisensteinUnimodDecomp3 :
    DoubleCosetDecomp3 ((Fin 3 → Multiplicative (ZMod 6)) × Equiv.Perm (Fin 3)) :=
  ⟨⊤, ⊤, 1, fun _ ↦ 1⟩
/-- Closed 63-class neat Gaussian level-`3` transversal. -/
def neatGaussianThreeDecomp3 : DoubleCosetDecomp3 (Multiplicative (ZMod 63)) :=
  ⟨⊥, ⊥, 63, fun i ↦ Multiplicative.ofAdd (i.1 : ZMod 63)⟩

private theorem topSingle_exact_and_mass {G : Type*} [Group G] [Fintype G] :
    IsExactDoubleCosetDecomp3 (⟨⊤, ⊤, 1, fun _ ↦ 1⟩ : DoubleCosetDecomp3 G) ∧
      decompArithMass (⟨⊤, ⊤, 1, fun _ ↦ 1⟩ : DoubleCosetDecomp3 G) = (Fintype.card G : ℚ)⁻¹ := by
  refine ⟨⟨⟨fun i j _ ↦ Subsingleton.elim i j, fun q ↦ Quotient.inductionOn' q fun g ↦
    ⟨0, DoubleCoset.eq.mpr ⟨g, Subgroup.mem_top g, 1, Subgroup.mem_top 1, by group⟩⟩⟩,
    fun _ ↦ inferInstance⟩, ?_⟩
  unfold decompArithMass decompStab
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, arithStab_one,
    le_top, inf_of_le_left, Subgroup.card_top, Nat.card_eq_fintype_card]

/-- Verification of `ObeysGrossMass3` on Gaussian (`1/384`), Eisenstein (`1/1296`), neat `63`. -/
theorem obeysGrossMass3_closed_realizations :
    ObeysGrossMass3 gaussianUnimodDecomp3 gaussianMass3 ∧
      ObeysGrossMass3 eisensteinUnimodDecomp3 eisensteinMass3 ∧
      IsNeatDecomp3 neatGaussianThreeDecomp3 ∧
      ObeysGrossMass3 neatGaussianThreeDecomp3 neatLevelThreeMass3 := by
  obtain ⟨_, hpG, hpG3, hpE⟩ := closed_gaussian_and_eisenstein_mass_values
  have hG : ObeysGrossMass3 gaussianUnimodDecomp3 gaussianMass3 := by
    obtain ⟨hEx, hM⟩ :=
      topSingle_exact_and_mass (G := (Fin 3 → Multiplicative (ZMod 4)) × Equiv.Perm (Fin 3))
    refine ⟨hEx, ?_⟩
    change decompArithMass (⟨⊤, ⊤, 1, fun _ ↦ 1⟩ : DoubleCosetDecomp3 _) = _
    rw [hM, hpG, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    simp [ZMod.card, Nat.factorial]
  have hE : ObeysGrossMass3 eisensteinUnimodDecomp3 eisensteinMass3 := by
    obtain ⟨hEx, hM⟩ :=
      topSingle_exact_and_mass (G := (Fin 3 → Multiplicative (ZMod 6)) × Equiv.Perm (Fin 3))
    refine ⟨hEx, ?_⟩
    change decompArithMass (⟨⊤, ⊤, 1, fun _ ↦ 1⟩ : DoubleCosetDecomp3 _) = _
    rw [hM, hpE, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    simp [ZMod.card, Nat.factorial]
  have hNeat63 : IsNeatDecomp3 neatGaussianThreeDecomp3 := fun i ↦
    isNeatLevel_bot ⊥ (neatGaussianThreeDecomp3.cosetRep i)
  have hExact63 : IsExactDoubleCosetDecomp3 neatGaussianThreeDecomp3 := by
    refine ⟨⟨?_, fun q ↦ Quotient.inductionOn' q fun g ↦ ?_⟩, fun _ ↦ inferInstance⟩
    · intro i j hij
      obtain ⟨γ, hγ, k, hk, hmul⟩ := DoubleCoset.eq.mp hij
      rw [Subgroup.mem_bot.mp hγ, Subgroup.mem_bot.mp hk, one_mul, mul_one] at hmul
      have hv := congrArg ZMod.val (Multiplicative.ofAdd.injective hmul.symm)
      have hi : i.1 < 63 := i.2
      have hj : j.1 < 63 := j.2
      rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
      exact Fin.ext hv
    · let z : ZMod 63 := Multiplicative.toAdd g
      refine ⟨⟨z.val, z.val_lt⟩, ?_⟩
      change DoubleCoset.mk ⊥ ⊥ (Multiplicative.ofAdd ((z.val : ℕ) : ZMod 63)) =
        DoubleCoset.mk ⊥ ⊥ g
      rw [ZMod.natCast_zmod_val z, ofAdd_toAdd]
  exact ⟨hG, hE, hNeat63, ⟨hExact63, by
    rw [decompArithMass_eq_cosetCount_of_isNeatDecomp3 hNeat63, hpG3]
    rfl⟩⟩

/-- Exact free `ℤ`-rank `63 * d` for algebraic modular forms on the 63 neat Gaussian classes. -/
theorem neatLevelThree_algForms_free_zrank (d : ℕ) (hd : 1 ≤ d) :
    1 ≤ d ∧
      Module.Free ℤ (algFormModule3 ℤ (fun _ : Fin neatGaussianThreeDecomp3.cosetCount ↦
        ↥(⊥ : Subgroup (Module.End ℤ (Fin d → ℤ))ˣ)) (Fin d → ℤ)) ∧
      Module.Finite ℤ (algFormModule3 ℤ (fun _ : Fin neatGaussianThreeDecomp3.cosetCount ↦
        ↥(⊥ : Subgroup (Module.End ℤ (Fin d → ℤ))ˣ)) (Fin d → ℤ)) ∧
      Module.finrank ℤ (algFormModule3 ℤ (fun _ : Fin neatGaussianThreeDecomp3.cosetCount ↦
        ↥(⊥ : Subgroup (Module.End ℤ (Fin d → ℤ))ˣ)) (Fin d → ℤ)) = 63 * d := by
  obtain ⟨hFree, hFin, hRank⟩ :=
    moduleFree_and_finrank_algFormModule3_of_neat ℤ
      (fun _ : Fin neatGaussianThreeDecomp3.cosetCount ↦
        ↥(⊥ : Subgroup (Module.End ℤ (Fin d → ℤ))ˣ))
      (Fin d → ℤ) (fun _ ↦ inferInstance) (LinearEquiv.refl ℤ (Fin d → ℤ))
  rw [Fintype.card_fin] at hRank
  exact ⟨hd, hFree, hFin, hRank⟩

/-- Non-neat two-coset decomposition of `Perm (Fin 3)` with stabilizer orders `2` and `1`. -/
def sym3NonNeatDecomp3 : DoubleCosetDecomp3 (Equiv.Perm (Fin 3)) :=
  ⟨Subgroup.zpowers (Equiv.swap 0 1), Subgroup.zpowers (Equiv.swap 0 1),
    2, ![1, Equiv.swap 1 2]⟩

private theorem mem_zpowers_swap01_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ↔ σ = 1 ∨ σ = Equiv.swap 0 1 := by
  constructor
  · intro hσ
    have hle : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ≤
        MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) :=
      Subgroup.zpowers_le.mpr (by decide)
    have hdec : ∀ τ : Equiv.Perm (Fin 3), τ 2 = 2 → τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
    exact hdec σ (hle hσ)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- Exactness, unequal stabilizer orders `2` and `1`, and mass `3 / 2` of `sym3NonNeatDecomp3`. -/
theorem sym3_multiOrbit_mass_and_refinement :
    IsExactDoubleCosetDecomp3 sym3NonNeatDecomp3 ∧
      Nat.card (decompStab sym3NonNeatDecomp3 ⟨0, by decide⟩) = 2 ∧
      Nat.card (decompStab sym3NonNeatDecomp3 ⟨1, by decide⟩) = 1 ∧
      decompArithMass sym3NonNeatDecomp3 = 3 / 2 := by
  have hExact : IsExactDoubleCosetDecomp3 sym3NonNeatDecomp3 := by
    refine ⟨⟨?_, fun q ↦ Quotient.inductionOn' q fun g ↦ ?_⟩, fun _ ↦ inferInstance⟩
    · intro i j hij
      obtain ⟨γ, hγ, k, hk, hmul⟩ := DoubleCoset.eq.mp hij
      have hinj : ∀ (a b : Fin 2) (u v : Equiv.Perm (Fin 3)),
          (u = 1 ∨ u = Equiv.swap 0 1) → (v = 1 ∨ v = Equiv.swap 0 1) →
          ![(1 : Equiv.Perm (Fin 3)), Equiv.swap 1 2] b =
            u * ![(1 : Equiv.Perm (Fin 3)), Equiv.swap 1 2] a * v → a = b := by decide
      exact hinj i j γ k ((mem_zpowers_swap01_iff γ).mp hγ)
        ((mem_zpowers_swap01_iff k).mp hk) hmul
    · have hsurj : ∀ x : Equiv.Perm (Fin 3), ∃ (i : Fin 2) (u v : Equiv.Perm (Fin 3)),
          (u = 1 ∨ u = Equiv.swap 0 1) ∧ (v = 1 ∨ v = Equiv.swap 0 1) ∧
          x = u * ![(1 : Equiv.Perm (Fin 3)), Equiv.swap 1 2] i * v := by decide
      obtain ⟨i, u, v, hu, hv, hx⟩ := hsurj g
      exact ⟨i, DoubleCoset.eq.mpr ⟨u, (mem_zpowers_swap01_iff u).mpr hu,
        v, (mem_zpowers_swap01_iff v).mpr hv, hx⟩⟩
  have hStab0 : Nat.card (decompStab sym3NonNeatDecomp3 ⟨0, by decide⟩) = 2 := by
    let H := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let instFinH : Fintype H := Fintype.ofFinite H
    have heq : decompStab sym3NonNeatDecomp3 ⟨0, by decide⟩ = H := by
      change arithStab H H 1 = H
      rw [arithStab_one, inf_idem]
    rw [heq, Nat.card_eq_fintype_card,
      Fintype.card_congr (Equiv.subtypeEquivRight mem_zpowers_swap01_iff)]
    decide
  have hStab1 : Nat.card (decompStab sym3NonNeatDecomp3 ⟨1, by decide⟩) = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ Subtype.ext ?_⟩, inferInstance⟩
    have hone : ∀ u : decompStab sym3NonNeatDecomp3 ⟨1, by decide⟩, u.1 = 1 := fun u ↦ by
      obtain ⟨hu1, hu2⟩ := mem_arithStab_iff.mp u.2
      have htriv : ∀ σ : Equiv.Perm (Fin 3), (σ = 1 ∨ σ = Equiv.swap 0 1) →
          ((Equiv.swap (1 : Fin 3) 2)⁻¹ * σ * Equiv.swap 1 2 = 1 ∨
            (Equiv.swap (1 : Fin 3) 2)⁻¹ * σ * Equiv.swap 1 2 = Equiv.swap 0 1) →
          σ = 1 := by decide
      exact htriv u.1 ((mem_zpowers_swap01_iff u.1).mp hu1) ((mem_zpowers_swap01_iff _).mp hu2)
    rw [hone a, hone b]
  have hMass : decompArithMass sym3NonNeatDecomp3 = 3 / 2 := by
    unfold decompArithMass
    change ∑ i : Fin 2, (Nat.card (decompStab sym3NonNeatDecomp3 i) : ℚ)⁻¹ = 3 / 2
    rw [Fin.sum_univ_two]
    change (Nat.card (decompStab sym3NonNeatDecomp3 ⟨0, by decide⟩) : ℚ)⁻¹ +
      (Nat.card (decompStab sym3NonNeatDecomp3 ⟨1, by decide⟩) : ℚ)⁻¹ = 3 / 2
    rw [hStab0, hStab1]
    norm_num
  exact ⟨hExact, hStab0, hStab1, hMass⟩

/-- Sharpness 1 (negation-free): without neatness, `decompArithMass D < D.cosetCount`. -/
theorem sharpness_nonNeat_mass_lt_cosetCount :
    ∃ D : DoubleCosetDecomp3 (Equiv.Perm (Fin 3)),
      IsExactDoubleCosetDecomp3 D ∧
        decompArithMass D < (D.cosetCount : ℚ) ∧
        decompArithMass D ≠ (D.cosetCount : ℚ) := by
  refine ⟨sym3NonNeatDecomp3, sym3_multiOrbit_mass_and_refinement.1, ?_, ?_⟩
  · rw [sym3_multiOrbit_mass_and_refinement.2.2.2]
    change (3 / 2 : ℚ) < (2 : ℚ)
    norm_num
  · rw [sym3_multiOrbit_mass_and_refinement.2.2.2]
    change (3 / 2 : ℚ) ≠ (2 : ℚ)
    norm_num

/-- Coordinate-swap involution `(v₀, v₁, v₂) ↦ (v₁, v₀, v₂)` in `(Module.End ℚ (Fin 3 → ℚ))ˣ`. -/
def coordSwapUnit3 : (Module.End ℚ (Fin 3 → ℚ))ˣ where
  val := LinearMap.funLeft ℚ ℚ (Equiv.swap (0 : Fin 3) 1)
  inv := LinearMap.funLeft ℚ ℚ (Equiv.swap (0 : Fin 3) 1)
  val_inv := by
    ext v i
    simp [LinearMap.funLeft_apply]
  inv_val := by
    ext v i
    simp [LinearMap.funLeft_apply]

/-- Sharpness 2 (negation-free): nontrivial reflection stabilizer drops rank to `2 < 3` and
global 2-coset algebraic-form rank to `5 < 2 * 3`. -/
theorem sharpness_nonNeat_algForm_rank_lt :
    Module.Finite ℚ (Fin 3 → ℚ) ∧
      Module.finrank ℚ (fixedSubmodule ℚ (Subgroup.zpowers coordSwapUnit3) (Fin 3 → ℚ)) = 2 ∧
      Module.finrank ℚ (algFormModule3 ℚ (fun i : Fin 2 ↦
        ↥(![Subgroup.zpowers coordSwapUnit3,
          (⊥ : Subgroup (Module.End ℚ (Fin 3 → ℚ))ˣ)] i)) (Fin 3 → ℚ)) = 5 ∧
      Module.finrank ℚ (algFormModule3 ℚ (fun i : Fin 2 ↦
        ↥(![Subgroup.zpowers coordSwapUnit3,
          (⊥ : Subgroup (Module.End ℚ (Fin 3 → ℚ))ˣ)] i)) (Fin 3 → ℚ)) < 2 * 3 := by
  let H := Subgroup.zpowers coordSwapUnit3
  let eFix : fixedSubmodule ℚ H (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v j ↦ v.1 (if j = 0 then 0 else 2)
      invFun := fun u ↦
        ⟨fun i ↦ if i = 2 then u 1 else u 0, by
          rw [mem_fixedSubmodule_iff]
          rintro ⟨g, hg⟩
          rw [Subgroup.smul_def, ← MulAction.mem_stabilizer_iff]
          refine Subgroup.zpowers_le.mpr ?_ hg
          rw [MulAction.mem_stabilizer_iff]
          ext i
          fin_cases i
          · rfl
          · rfl
          · rfl⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by
        have hv : coordSwapUnit3 • v.1 = v.1 :=
          (mem_fixedSubmodule_iff.mp v.2) ⟨coordSwapUnit3, Subgroup.mem_zpowers _⟩
        have hv01 : v.1 1 = v.1 0 := congrFun hv 0
        fin_cases i
        · rfl
        · exact hv01.symm
        · rfl)
      right_inv := fun u ↦ funext fun j ↦ by
        fin_cases j
        · rfl
        · rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hFixRank : Module.finrank ℚ (fixedSubmodule ℚ H (Fin 3 → ℚ)) = 2 := by
    rw [eFix.finrank_eq, Module.finrank_fin_fun]
  let subFam : Fin 2 → Subgroup (Module.End ℚ (Fin 3 → ℚ))ˣ := ![H, ⊥]
  have : Subsingleton (subFam 1) := by
    change Subsingleton ↥(⊥ : Subgroup (Module.End ℚ (Fin 3 → ℚ))ˣ)
    infer_instance
  have htop : fixedSubmodule ℚ (subFam 1) (Fin 3 → ℚ) = ⊤ := by
    ext w
    simp only [mem_fixedSubmodule_iff, Submodule.mem_top, iff_true]
    exact fun γ ↦ Subsingleton.elim γ 1 ▸ one_smul _ w
  let eAlg : algFormModule3 ℚ (fun i ↦ subFam i) (Fin 3 → ℚ) ≃ₗ[ℚ]
      (Fin 2 → ℚ) × (Fin 3 → ℚ) :=
    (algFormEquivPiFixed ℚ (fun i ↦ subFam i) (Fin 3 → ℚ)).trans
      ((LinearEquiv.piFinTwo ℚ (fun i ↦ fixedSubmodule ℚ (subFam i) (Fin 3 → ℚ))).trans
        (eFix.prodCongr (LinearEquiv.ofTop _ htop)))
  have hAlgRank : Module.finrank ℚ (algFormModule3 ℚ (fun i ↦ subFam i) (Fin 3 → ℚ)) = 5 := by
    rw [eAlg.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  refine ⟨inferInstance, hFixRank, hAlgRank, ?_⟩
  rw [hAlgRank]
  decide

/-- Sharpness 3 (negation-free): `λ_split(q) < λ_inert(q)` at every residue cardinality `2 ≤ q`. -/
theorem sharpness_split_lt_inert_localFactor :
    splitLocalFactor 2 < inertLocalFactor 2 ∧
      splitLocalFactor 2 ≠ inertLocalFactor 2 ∧
      ∀ q : ℕ, 2 ≤ q → splitLocalFactor q < inertLocalFactor q := by
  have h2 := (inertLocalFactor_sub_splitLocalFactor 2 (by decide)).2.2
  exact ⟨h2, ne_of_lt h2, fun q hq ↦ (inertLocalFactor_sub_splitLocalFactor q hq).2.2⟩

/-- Sharpness 4 (negation-free): omitting `dyadicExp = 3` inflates mass (`1/384 < 1/48`). -/
theorem sharpness_dyadicDefect_gaussian :
    predictedMass gaussianMass3 < motiveSpecialL gaussianMotive3 ∧
      predictedMass gaussianMass3 ≠ motiveSpecialL gaussianMotive3 := by
  obtain ⟨⟨hmG, _⟩, hpG, _, _⟩ := closed_gaussian_and_eisenstein_mass_values
  rw [hpG, hmG]
  exact ⟨by norm_num, by norm_num⟩

/-! ### 5. Shimura--Gross Synthesis with Rank-3 Maximal Hermitian Lattices -/

/-- Single-class double-coset transversal on the Hermitian stabilizer `U(H)(R)`. -/
def hermitLatSingleDecomp3 {R : Type*} [CommRing R]
    (I : MaximalHermitLat3.InvolutionRing R) (H : Matrix (Fin 3) (Fin 3) R) :
    DoubleCosetDecomp3 ↥(MaximalHermitLat3.unitaryStab3 I H) :=
  ⟨⊤, ⊤, 1, fun _ ↦ 1⟩

/-- Exactness and reciprocal-stabilizer mass of `hermitLatSingleDecomp3 I H`. -/
theorem decompArithMass_hermitLatSingleDecomp3 {R : Type*} [CommRing R]
    (I : MaximalHermitLat3.InvolutionRing R) (H : Matrix (Fin 3) (Fin 3) R)
    [Finite ↥(MaximalHermitLat3.unitaryStab3 I H)] :
    IsExactDoubleCosetDecomp3 (hermitLatSingleDecomp3 I H) ∧
      decompArithMass (hermitLatSingleDecomp3 I H) =
        (Nat.card ↥(MaximalHermitLat3.unitaryStab3 I H) : ℚ)⁻¹ := by
  classical
  let instFinStab3 : Fintype ↥(MaximalHermitLat3.unitaryStab3 I H) := Fintype.ofFinite _
  obtain ⟨hEx, hM⟩ :=
    topSingle_exact_and_mass (G := ↥(MaximalHermitLat3.unitaryStab3 I H))
  refine ⟨hEx, ?_⟩
  change decompArithMass (⟨⊤, ⊤, 1, fun _ ↦ 1⟩ : DoubleCosetDecomp3 _) = _
  rw [hM, ← Nat.card_eq_fintype_card]

/-- Single-class transversal on the standard unimodular Gaussian stabilizer `U(I₃)(ℤ[i])`. -/
def gaussianHermitStdDecomp3 :
    DoubleCosetDecomp3
      ↥(MaximalHermitLat3.unitaryStab3 MaximalHermitLat3.gaussianInvRing 1) :=
  hermitLatSingleDecomp3 MaximalHermitLat3.gaussianInvRing 1

/-- Single-class transversal on the skew unimodular Gaussian stabilizer. -/
def gaussianHermitSkewDecomp3 :
    DoubleCosetDecomp3
      ↥(MaximalHermitLat3.unitaryStab3 MaximalHermitLat3.gaussianInvRing
        MaximalHermitLat3.gaussianSkewMat3) :=
  hermitLatSingleDecomp3 MaximalHermitLat3.gaussianInvRing
    MaximalHermitLat3.gaussianSkewMat3

/-- Shimura--Gross synthesis: both maximal unimodular Gaussian rank-3 Hermitian lattices obey
Gross's motive mass formula (`1 / 384`). -/
theorem shimura_gross_gaussian_hermitian_mass_synthesis :
    MaximalHermitLat3.IsDualCoherentMax3 (Int.castRingHom GaussianInt)
        MaximalHermitLat3.gaussianStdLat3 ∧
      MaximalHermitLat3.IsDualCoherentMax3 (Int.castRingHom GaussianInt)
        MaximalHermitLat3.gaussianSkewLat3 ∧
      ObeysGrossMass3 gaussianHermitStdDecomp3 gaussianMass3 ∧
      ObeysGrossMass3 gaussianHermitSkewDecomp3 gaussianMass3 := by
  have hNeStd :
      Nat.card ↥(MaximalHermitLat3.unitaryStab3 MaximalHermitLat3.gaussianInvRing 1) ≠ 0 := by
    rw [MaximalHermitLat3.natCard_gaussianStdStab3]
    decide
  have hNeSkew :
      Nat.card ↥(MaximalHermitLat3.unitaryStab3 MaximalHermitLat3.gaussianInvRing
        MaximalHermitLat3.gaussianSkewMat3) ≠ 0 := by
    rw [MaximalHermitLat3.natCard_gaussianSkewStab3]
    decide
  have : Finite ↥(MaximalHermitLat3.unitaryStab3 MaximalHermitLat3.gaussianInvRing 1) :=
    Nat.finite_of_card_ne_zero hNeStd
  have : Finite ↥(MaximalHermitLat3.unitaryStab3 MaximalHermitLat3.gaussianInvRing
      MaximalHermitLat3.gaussianSkewMat3) :=
    Nat.finite_of_card_ne_zero hNeSkew
  obtain ⟨hExStd, hMStd⟩ :=
    decompArithMass_hermitLatSingleDecomp3 MaximalHermitLat3.gaussianInvRing 1
  obtain ⟨hExSkew, hMSkew⟩ :=
    decompArithMass_hermitLatSingleDecomp3 MaximalHermitLat3.gaussianInvRing
      MaximalHermitLat3.gaussianSkewMat3
  obtain ⟨_, hpG, _, _⟩ := closed_gaussian_and_eisenstein_mass_values
  refine ⟨MaximalHermitLat3.isDualCoherentMax3_gaussianStdLat3,
    MaximalHermitLat3.isDualCoherentMax3_gaussianSkewLat3, ⟨hExStd, ?_⟩, ⟨hExSkew, ?_⟩⟩
  · unfold gaussianHermitStdDecomp3
    rw [hMStd, MaximalHermitLat3.natCard_gaussianStdStab3, hpG]
    norm_num
  · unfold gaussianHermitSkewDecomp3
    rw [hMSkew, MaximalHermitLat3.natCard_gaussianSkewStab3, hpG]
    norm_num

/-- Gaussian Hermitian stabilizer mass `1 / 384` times inert-`3` index `#U_3(𝔽_9) = 24192`
recovers the neat level-`3` class count `63`. -/
theorem shimura_gross_congruence_mass_ratio_gaussian3 :
    decompArithMass gaussianHermitStdDecomp3 = 1 / 384 ∧
      decompArithMass gaussianHermitSkewDecomp3 = 1 / 384 ∧
      (gaussianInertThreeCongruence3.levelIndex : ℚ) *
        decompArithMass gaussianHermitStdDecomp3 =
          decompArithMass neatGaussianThreeDecomp3 := by
  obtain ⟨_, _, hStd, hSkew⟩ := shimura_gross_gaussian_hermitian_mass_synthesis
  obtain ⟨_, hpG, hpG3, _⟩ := closed_gaussian_and_eisenstein_mass_values
  obtain ⟨_, _, _, hOb63⟩ := obeysGrossMass3_closed_realizations
  have hmStd : decompArithMass gaussianHermitStdDecomp3 = 1 / 384 := hStd.2.trans hpG
  have hmSkew : decompArithMass gaussianHermitSkewDecomp3 = 1 / 384 := hSkew.2.trans hpG
  refine ⟨hmStd, hmSkew, ?_⟩
  rw [closed_local_factor_evaluations.1.2.1, hmStd, hOb63.2, hpG3]
  norm_num

end NumberTheory.Automorphic.UnitaryCosetMass3
