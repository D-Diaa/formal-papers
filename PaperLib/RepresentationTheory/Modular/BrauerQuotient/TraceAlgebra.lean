module

public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.PermutationIso
public import PaperLib.RingTheory.Idempotents.Equivalence
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.CentralIdempotent

import Mathlib.GroupTheory.Sylow

/-!
# Brauer Quotient Algebras, Mackey Trace Product, and Rosenberg's Lemma

This module develops the ring- and algebra-theoretic infrastructure of the Brauer construction for
finite $G$-algebras over a commutative base ring $R$.

## Main declarations

- Fixed-point subalgebra compatibility (`FixedPoints.subalgebra` with
  `MulAction.toSubmodule_fixedPoints_subalgebra`,
  `MulAction.fixedPointsSubalgebraEquivFixedPointsSubmodule`,
  `MulAction.fixedPoints_subalgebra_antitone`, `MulAction.fixedPoints_subalgebra_bot`).
- Frobenius reciprocity and transitivity for relative trace maps
  (`MulAction.subgroupRelativeTraceMap_mul_right`, `MulAction.subgroupRelativeTraceMap_mul_left`,
  `MulAction.subgroupRelativeTraceMap_of_le`, `MulAction.subgroupRelativeTraceMap_comp`).
- Two-sided relative trace ideals (`MulAction.relativeTraceIdeal`,
  `MulAction.relativeTraceSumIdeal`), intrinsic Brauer quotient algebra
  (`MulAction.IntrinsicBrauerAlgebra`, `MulAction.brauerAlgebraMk`), and linear equivalence
  `MulAction.intrinsicBrauerQuotientEquivAlgebra`.
- Conjugation $G$-algebra action on $R[G]$ (scoped under `MulAction.BrauerAlg`),
  identification $(R[G])^G \simeq_R Z(R[G])$, and Brauer's isomorphism
  `MulAction.brauerAlgebraEquivMonoidAlgebra`.
- Mackey's relative trace product formula
  (`MulAction.subgroupRelativeTraceMap_mul_subgroupRelativeTraceMap_mem_iSup`,
  `MulAction.relativeTraceIdeal_mul_le`) and Rosenberg's lemma
  (`IsIdempotentElem.mem_of_mem_sup_ideal`, `IsIdempotentElem.mem_of_mem_biSup_ideal`,
  `IsIdempotentElem.mem_of_mem_iSup_ideal`).
- Concrete $\mathfrak{S}_3$ and $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ witnesses.
-/

public section
open scoped Pointwise

namespace MulAction

section BrauerAlgebras

section FixedPointsSubalgebra

variable {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Group G]
  [MulSemiringAction G A] [SMulCommClass G R A]

/-- Carrier of `FixedPoints.subalgebra R A P` as fixed points of `P`. -/
lemma coe_fixedPoints_subalgebra (P : Subgroup G) :
    (FixedPoints.subalgebra R A P : Set A) = fixedPoints P A := by
  ext a; exact FixedPoints.mem_subalgebra

/-- Subgroup inclusion reverses inclusion of fixed subalgebras: $P \le Q \implies A^Q \le A^P$. -/
lemma fixedPoints_subalgebra_antitone :
    Antitone (fun P : Subgroup G ↦ FixedPoints.subalgebra R A P) :=
  fun _ _ hPQ _ ha ↦ FixedPoints.mem_subalgebra.mpr fun u ↦
    (FixedPoints.mem_subalgebra.mp ha) ⟨u.1, hPQ u.2⟩

/-- The fixed subalgebra of the trivial subgroup $\bot \le G$ is $\top$. -/
lemma fixedPoints_subalgebra_bot :
    FixedPoints.subalgebra R A (⊥ : Subgroup G) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ FixedPoints.mem_subalgebra.mpr fun ⟨u, hu⟩ ↦ by
    rcases Subgroup.mem_bot.mp hu with rfl; exact one_smul _ _

end FixedPointsSubalgebra

section FixedPointsSubmoduleCompat

variable {R A G : Type*} [CommRing R] [Ring A] [Algebra R A] [Group G]
  [MulSemiringAction G A] [SMulCommClass G R A]

/-- Underlying $R$-submodule of `FixedPoints.subalgebra R A P` equals `fixedPointsSubmodule`. -/
lemma toSubmodule_fixedPoints_subalgebra (P : Subgroup G) :
    (FixedPoints.subalgebra R A P).toSubmodule = fixedPointsSubmodule R A P := by
  ext a; exact FixedPoints.mem_subalgebra (A := R)

variable (R A) in
/-- Canonical $R$-linear equivalence between `FixedPoints.subalgebra R A P` and
`fixedPointsSubmodule R A P`. -/
def fixedPointsSubalgebraEquivFixedPointsSubmodule (P : Subgroup G) :
    FixedPoints.subalgebra R A P ≃ₗ[R] fixedPointsSubmodule R A P where
  toFun x := ⟨x.1, FixedPoints.mem_subalgebra.mp x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨x.1, FixedPoints.mem_subalgebra.mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying element of `MulAction.fixedPointsSubalgebraEquivFixedPointsSubmodule`. -/
@[simp, grind =] lemma coe_fixedPointsSubalgebraEquivFixedPointsSubmodule_apply
    (P : Subgroup G) (x : FixedPoints.subalgebra R A P) :
    (fixedPointsSubalgebraEquivFixedPointsSubmodule R A P x : A) = x.1 := by rfl

/-- Underlying element of the inverse of `fixedPointsSubalgebraEquivFixedPointsSubmodule`. -/
@[simp, grind =] lemma coe_fixedPointsSubalgebraEquivFixedPointsSubmodule_symm_apply
    (P : Subgroup G) (x : fixedPointsSubmodule R A P) :
    ((fixedPointsSubalgebraEquivFixedPointsSubmodule R A P).symm x : A) = x.1 := by rfl

end FixedPointsSubmoduleCompat

section FrobeniusReciprocityAndIdeals

variable {R A G : Type*} [CommRing R] [Ring A] [Algebra R A] [Group G]
  [MulSemiringAction G A] [SMulCommClass G R A]

/-- If $Q \le P$, $a \in A^Q$, and $b \in A^P$, then $a b \in A^Q$. -/
lemma mul_mem_fixedPointsSubmodule_left {P Q : Subgroup G} (hQP : Q ≤ P)
    (a : fixedPointsSubmodule R A Q) (b : fixedPointsSubmodule R A P) :
    a.1 * b.1 ∈ fixedPointsSubmodule R A Q := fun u ↦ by
  rw [smul_mul', a.2 u, b.2 ⟨u.1, hQP u.2⟩]

/-- If $Q \le P$, $b \in A^P$, and $a \in A^Q$, then $b a \in A^Q$. -/
lemma mul_mem_fixedPointsSubmodule_right {P Q : Subgroup G} (hQP : Q ≤ P)
    (b : fixedPointsSubmodule R A P) (a : fixedPointsSubmodule R A Q) :
    b.1 * a.1 ∈ fixedPointsSubmodule R A Q := fun u ↦ by
  rw [smul_mul', b.2 ⟨u.1, hQP u.2⟩, a.2 u]

/-- Right Frobenius reciprocity: $\mathrm{Tr}_Q^P(a) b = \mathrm{Tr}_Q^P(a b)$ for $Q \le P$. -/
theorem subgroupRelativeTraceMap_mul_right {P Q : Subgroup G} (hQP : Q ≤ P)
    [Fintype (P ⧸ Q.subgroupOf P)] (a : fixedPointsSubmodule R A Q)
    (b : fixedPointsSubmodule R A P) :
    (subgroupRelativeTraceMap R A P Q a : A) * (b : A) =
      (subgroupRelativeTraceMap R A P Q
        ⟨a.1 * b.1, mul_mem_fixedPointsSubmodule_left hQP a b⟩ : A) := by
  rw [subgroupRelativeTraceMap_coe_apply, subgroupRelativeTraceMap_coe_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_mul', b.2 (Quotient.out q)]

/-- Left Frobenius reciprocity: $b\, \mathrm{Tr}_Q^P(a) = \mathrm{Tr}_Q^P(b a)$ for $Q \le P$. -/
theorem subgroupRelativeTraceMap_mul_left {P Q : Subgroup G} (hQP : Q ≤ P)
    [Fintype (P ⧸ Q.subgroupOf P)] (b : fixedPointsSubmodule R A P)
    (a : fixedPointsSubmodule R A Q) :
    (b : A) * (subgroupRelativeTraceMap R A P Q a : A) =
      (subgroupRelativeTraceMap R A P Q
        ⟨b.1 * a.1, mul_mem_fixedPointsSubmodule_right hQP b a⟩ : A) := by
  rw [subgroupRelativeTraceMap_coe_apply, subgroupRelativeTraceMap_coe_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_mul', b.2 (Quotient.out q)]

/-- Relative trace of a $P$-fixed element along $Q \le P$ scales by $[P : Q]$. -/
theorem subgroupRelativeTraceMap_of_le {P Q : Subgroup G} (hQP : Q ≤ P)
    [Fintype (P ⧸ Q.subgroupOf P)] (a : fixedPointsSubmodule R A P) :
    (subgroupRelativeTraceMap R A P Q ⟨a.1, fixedPointsSubmodule_antitone hQP a.2⟩ : A) =
      (Nat.card (P ⧸ Q.subgroupOf P) : R) • (a : A) := by
  rw [subgroupRelativeTraceMap_coe_apply]
  have hfix (q : P ⧸ Q.subgroupOf P) : ((Quotient.out q : P) : G) • (a : A) = a.1 :=
    a.2 (Quotient.out q)
  simp_rw [hfix, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul,
    Algebra.smul_def, map_natCast]

/-- Transitivity of subgroup relative trace: $\mathrm{Tr}_D^P(\mathrm{Tr}_Q^D(a)) =
\mathrm{Tr}_Q^P(a)$ for $Q \le D \le P$. -/
theorem subgroupRelativeTraceMap_comp {P D Q : Subgroup G} (hQD : Q ≤ D) (hDP : D ≤ P)
    [Fintype (P ⧸ D.subgroupOf P)] [Fintype (D ⧸ Q.subgroupOf D)]
    [Fintype (P ⧸ Q.subgroupOf P)] (a : fixedPointsSubmodule R A Q) :
    (subgroupRelativeTraceMap R A P D (subgroupRelativeTraceMap R A D Q a) : A) =
      (subgroupRelativeTraceMap R A P Q a : A) := by
  let toQ : (P ⧸ D.subgroupOf P) × (D ⧸ Q.subgroupOf D) → P ⧸ Q.subgroupOf P := fun pd ↦
    QuotientGroup.mk (Quotient.out pd.1 * ⟨(Quotient.out pd.2 : D), hDP (Quotient.out pd.2).2⟩)
  let e := Equiv.ofBijective toQ ⟨by
    rintro ⟨p₁, d₁⟩ ⟨p₂, d₂⟩ h
    have hm := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp h)
    have hp : p₁ = p₂ := (QuotientGroup.out_eq' p₁).symm.trans ((QuotientGroup.eq.mpr (by
      rw [Subgroup.mem_subgroupOf]
      have h1 : ((Quotient.out d₁ : D) : G)⁻¹ * (((Quotient.out p₁ : P) : G)⁻¹ *
          ((Quotient.out p₂ : P) : G)) * ((Quotient.out d₂ : D) : G) ∈ D := by
        simpa [mul_assoc, mul_inv_rev] using hQD hm
      simpa [mul_assoc] using D.mul_mem (D.mul_mem (Quotient.out d₁).2 h1)
        (D.inv_mem (Quotient.out d₂).2))).trans (QuotientGroup.out_eq' p₂))
    subst hp
    exact Prod.ext rfl ((QuotientGroup.out_eq' d₁).symm.trans ((QuotientGroup.eq.mpr (by
      rw [Subgroup.mem_subgroupOf]; simpa [mul_assoc, mul_inv_rev] using hm)).trans
      (QuotientGroup.out_eq' d₂))), fun q ↦ by
    rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
    let p : P ⧸ D.subgroupOf P := QuotientGroup.mk x
    let d₀ : D := ⟨((Quotient.out p : P)⁻¹ * x : P),
      Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' p))⟩
    let d : D ⧸ Q.subgroupOf D := QuotientGroup.mk d₀
    refine ⟨(p, d), QuotientGroup.eq.mpr ?_⟩
    have hQ := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' d))
    rw [Subgroup.mem_subgroupOf]
    change ((Quotient.out p * ⟨(Quotient.out d : D), hDP (Quotient.out d).2⟩ : P) : G)⁻¹ *
      (x : G) ∈ Q
    rwa [show ((Quotient.out p * ⟨(Quotient.out d : D), hDP (Quotient.out d).2⟩ : P) : G)⁻¹ *
      (x : G) = ((Quotient.out d : D) : G)⁻¹ * (d₀ : G) by simp [d₀, mul_assoc]]⟩
  simp_rw [subgroupRelativeTraceMap_coe_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← smul_eq_quotientOut_smul_of_mk_eq a (x := Quotient.out p * ⟨(Quotient.out d : D),
    hDP (Quotient.out d).2⟩) (q := e (p, d)) rfl, Subgroup.coe_mul, mul_smul]

variable (R A) in
/-- Two-sided ideal $\mathrm{Tr}_Q^P(A^Q) \trianglelefteq A^P$ for $Q \le P$. -/
noncomputable def relativeTraceIdeal (P Q : Subgroup G) (hQP : Q ≤ P)
    [Fintype (P ⧸ Q.subgroupOf P)] : Ideal (FixedPoints.subalgebra R A P) where
  carrier := {x : FixedPoints.subalgebra R A P |
    ∃ a : fixedPointsSubmodule R A Q, (subgroupRelativeTraceMap R A P Q a : A) = x.1}
  add_mem' := fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦
    ⟨a₁ + a₂, by rw [map_add, Submodule.coe_add, ha₁, ha₂]; rfl⟩
  zero_mem' := ⟨0, by rw [map_zero]; rfl⟩
  smul_mem' b _ := fun ⟨a, ha⟩ ↦
    ⟨⟨b.1 * a.1, mul_mem_fixedPointsSubmodule_right hQP
        ⟨b.1, FixedPoints.mem_subalgebra.mp b.2⟩ a⟩, by
      rw [← subgroupRelativeTraceMap_mul_left hQP ⟨b.1, FixedPoints.mem_subalgebra.mp b.2⟩ a, ha]
      rfl⟩

/-- Definitional unfolding of `MulAction.relativeTraceIdeal`. -/
lemma relativeTraceIdeal_def (P Q : Subgroup G) (hQP : Q ≤ P) [Fintype (P ⧸ Q.subgroupOf P)] :
    (relativeTraceIdeal R A P Q hQP : Set (FixedPoints.subalgebra R A P)) =
      {x : FixedPoints.subalgebra R A P |
        ∃ a : fixedPointsSubmodule R A Q, (subgroupRelativeTraceMap R A P Q a : A) = x.1} := by rfl

/-- Membership characterization in `MulAction.relativeTraceIdeal`. -/
@[simp, grind =] lemma mem_relativeTraceIdeal_iff {P Q : Subgroup G} (hQP : Q ≤ P)
    [Fintype (P ⧸ Q.subgroupOf P)] (x : FixedPoints.subalgebra R A P) :
    x ∈ relativeTraceIdeal R A P Q hQP ↔
      ∃ a : fixedPointsSubmodule R A Q, (subgroupRelativeTraceMap R A P Q a : A) = x.1 := by rfl

/-- Every relative trace ideal $\mathrm{Tr}_Q^P(A^Q) \trianglelefteq A^P$ is two-sided. -/
instance instIsTwoSidedRelativeTraceIdeal (P Q : Subgroup G) (hQP : Q ≤ P)
    [Fintype (P ⧸ Q.subgroupOf P)] : (relativeTraceIdeal R A P Q hQP).IsTwoSided :=
  Ideal.IsTwoSided.mk fun {x} b hx ↦ by
    rcases (mem_relativeTraceIdeal_iff hQP x).mp hx with ⟨a, ha⟩
    exact (mem_relativeTraceIdeal_iff hQP (x * b)).mpr
      ⟨⟨a.1 * b.1, mul_mem_fixedPointsSubmodule_left hQP a
          ⟨b.1, FixedPoints.mem_subalgebra.mp b.2⟩⟩, by
        rw [← subgroupRelativeTraceMap_mul_right hQP a
          ⟨b.1, FixedPoints.mem_subalgebra.mp b.2⟩, ha]
        rfl⟩

/-- The relative trace ideal $\mathrm{Tr}_P^P(A^P)$ equals $\top$. -/
@[simp, grind =] theorem relativeTraceIdeal_self (P : Subgroup G) [Fintype (P ⧸ P.subgroupOf P)] :
    relativeTraceIdeal R A P P le_rfl = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ (mem_relativeTraceIdeal_iff le_rfl x).mpr
    ⟨⟨x.1, FixedPoints.mem_subalgebra.mp x.2⟩, by simp⟩

/-- Monotonicity of relative trace ideals: $Q_1 \le Q_2 \le P \implies \mathrm{Tr}_{Q_1}^P(A^{Q_1})
\le \mathrm{Tr}_{Q_2}^P(A^{Q_2})$. -/
theorem relativeTraceIdeal_mono {P Q₁ Q₂ : Subgroup G} (h₁₂ : Q₁ ≤ Q₂) (h₂P : Q₂ ≤ P)
    [Fintype (P ⧸ Q₁.subgroupOf P)] [Fintype (P ⧸ Q₂.subgroupOf P)] :
    relativeTraceIdeal R A P Q₁ (h₁₂.trans h₂P) ≤ relativeTraceIdeal R A P Q₂ h₂P := fun x hx ↦ by
  rcases (mem_relativeTraceIdeal_iff (h₁₂.trans h₂P) x).mp hx with ⟨a, ha⟩
  let incl : (Q₂ ⧸ Q₁.subgroupOf Q₂) → (P ⧸ Q₁.subgroupOf P) :=
    Quotient.lift (fun q : Q₂ ↦ QuotientGroup.mk (⟨q.1, h₂P q.2⟩ : P)) fun q₁ q₂ h ↦ by
      change (QuotientGroup.leftRel (Q₁.subgroupOf Q₂)) q₁ q₂ at h
      rw [QuotientGroup.leftRel_apply] at h
      rw [QuotientGroup.eq]
      exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mp h)
  have hincl_inj : Function.Injective incl := fun x₁ x₂ h ↦ by
    induction x₁ using QuotientGroup.induction_on with | _ q₁ =>
    induction x₂ using QuotientGroup.induction_on with | _ q₂ =>
    change QuotientGroup.mk (⟨q₁.1, h₂P q₁.2⟩ : P) = QuotientGroup.mk ⟨q₂.1, h₂P q₂.2⟩ at h
    rw [QuotientGroup.eq] at h ⊢
    exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mp h)
  have _ : Finite (Q₂ ⧸ Q₁.subgroupOf Q₂) := Finite.of_injective incl hincl_inj
  let : Fintype (Q₂ ⧸ Q₁.subgroupOf Q₂) := Fintype.ofFinite _
  exact (mem_relativeTraceIdeal_iff h₂P x).mpr
    ⟨subgroupRelativeTraceMap R A Q₂ Q₁ a, (subgroupRelativeTraceMap_comp h₁₂ h₂P a).trans ha⟩

private lemma ideal_isTwoSided_iSup {S : Type*} [Ring S] {ι : Sort*} (I : ι → Ideal S)
    (hI : ∀ i, (I i).IsTwoSided) : (⨆ i, I i).IsTwoSided :=
  Ideal.IsTwoSided.mk fun {a} b ha ↦ by
    let J : Ideal S :=
      { carrier := {x : S | x * b ∈ ⨆ i, I i}
        add_mem' := fun hx hy ↦ by
          change (_ + _) * b ∈ ⨆ i, I i; rw [add_mul]; exact (⨆ i, I i).add_mem hx hy
        zero_mem' := by change 0 * b ∈ ⨆ i, I i; rw [zero_mul]; exact (⨆ i, I i).zero_mem
        smul_mem' := fun r _ hx ↦ by
          change (r * _) * b ∈ ⨆ i, I i; rw [mul_assoc]; exact (⨆ i, I i).mul_mem_left r hx }
    exact (iSup_le fun i _ hx ↦ Submodule.mem_iSup_of_mem i ((hI i).mul_mem_of_left b hx) :
      (⨆ i, I i) ≤ J) ha

variable (R A) in
/-- Proper subgroup relative trace ideal $A_{<P}^P = \sum_{Q < P} \mathrm{Tr}_Q^P(A^Q)$. -/
noncomputable def relativeTraceSumIdeal (P : Subgroup G) [Finite P] :
    Ideal (FixedPoints.subalgebra R A P) :=
  ⨆ (Q : Subgroup G) (hQP : Q < P),
    have : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
    relativeTraceIdeal R A P Q hQP.le

/-- Definitional unfolding of `MulAction.relativeTraceSumIdeal`. -/
lemma relativeTraceSumIdeal_def (P : Subgroup G) [Finite P] :
    relativeTraceSumIdeal R A P = ⨆ (Q : Subgroup G) (hQP : Q < P),
      have : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
      relativeTraceIdeal R A P Q hQP.le := by rfl

/-- The proper subgroup trace ideal $A_{<P}^P$ is two-sided in $A^P$. -/
instance instIsTwoSidedRelativeTraceSumIdeal (P : Subgroup G) [Finite P] :
    (relativeTraceSumIdeal R A P).IsTwoSided :=
  ideal_isTwoSided_iSup _ fun Q ↦ ideal_isTwoSided_iSup _ fun hQP ↦
    let : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
    instIsTwoSidedRelativeTraceIdeal P Q hQP.le

/-- For $Q < P$, $\mathrm{Tr}_Q^P(A^Q) \le A_{<P}^P$. -/
lemma relativeTraceIdeal_le_relativeTraceSumIdeal {P Q : Subgroup G} [Finite P]
    [Fintype (P ⧸ Q.subgroupOf P)] (hQP : Q < P) :
    relativeTraceIdeal R A P Q hQP.le ≤ relativeTraceSumIdeal R A P := by
  rw [relativeTraceSumIdeal_def]; refine le_iSup_of_le Q (le_iSup_of_le hQP ?_); convert le_rfl

/-- At the trivial subgroup $\bot$, `MulAction.relativeTraceSumIdeal` is $\bot$. -/
@[simp, grind =] theorem relativeTraceSumIdeal_bot :
    relativeTraceSumIdeal R A (⊥ : Subgroup G) = ⊥ :=
  eq_bot_iff.mpr (by rw [relativeTraceSumIdeal_def]; exact iSup₂_le fun _ hQ ↦ (not_lt_bot hQ).elim)

/-- Membership in `relativeTraceSumIdeal` matches membership in `properSubgroupTraceSubmodule`. -/
theorem mem_relativeTraceSumIdeal_iff_mem_properSubgroupTraceSubmodule (P : Subgroup G) [Finite P]
    (x : FixedPoints.subalgebra R A P) :
    x ∈ relativeTraceSumIdeal R A P ↔
      fixedPointsSubalgebraEquivFixedPointsSubmodule R A P x ∈
        properSubgroupTraceSubmodule R A P := by
  let e := fixedPointsSubalgebraEquivFixedPointsSubmodule R A P
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · let μ (r : FixedPoints.subalgebra R A P) :=
      e.toLinearMap.comp ((LinearMap.mulLeft R r).comp e.symm.toLinearMap)
    have hμ (r : FixedPoints.subalgebra R A P) :
        properSubgroupTraceSubmodule R A P ≤ (properSubgroupTraceSubmodule R A P).comap (μ r) := by
      refine iSup₂_le fun Q hQP ↦ ?_
      let : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
      rintro _ ⟨a, rfl⟩
      change μ r (subgroupRelativeTraceMap R A P Q a) ∈ properSubgroupTraceSubmodule R A P
      have hmul : μ r (subgroupRelativeTraceMap R A P Q a) = subgroupRelativeTraceMap R A P Q
          ⟨r.1 * a.1, mul_mem_fixedPointsSubmodule_right hQP.le
            ⟨r.1, FixedPoints.mem_subalgebra.mp r.2⟩ a⟩ :=
        Subtype.ext (subgroupRelativeTraceMap_mul_left hQP.le
          ⟨r.1, FixedPoints.mem_subalgebra.mp r.2⟩ a)
      rw [hmul]; exact subgroupRelativeTraceMap_mem_properSubgroupTraceSubmodule P hQP _
    let J : Ideal (FixedPoints.subalgebra R A P) :=
      { carrier := {y | e y ∈ properSubgroupTraceSubmodule R A P}
        add_mem' := fun h₁ h₂ ↦ (properSubgroupTraceSubmodule R A P).add_mem h₁ h₂
        zero_mem' := (properSubgroupTraceSubmodule R A P).zero_mem
        smul_mem' := fun r _ hy ↦ hμ r hy }
    have hle : relativeTraceSumIdeal R A P ≤ J := by
      rw [relativeTraceSumIdeal_def]; refine iSup₂_le fun Q hQP ↦ ?_
      let : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
      intro y hy; rcases (mem_relativeTraceIdeal_iff hQP.le y).mp hy with ⟨a, ha⟩
      change e y ∈ properSubgroupTraceSubmodule R A P
      have htr : e y = subgroupRelativeTraceMap R A P Q a := Subtype.ext ha.symm
      rw [htr]; exact subgroupRelativeTraceMap_mem_properSubgroupTraceSubmodule P hQP a
    exact hle hx
  · let M₀ : Submodule R (fixedPointsSubmodule R A P) :=
      ((relativeTraceSumIdeal R A P).restrictScalars R).comap e.symm.toLinearMap
    have hle : properSubgroupTraceSubmodule R A P ≤ M₀ := by
      refine iSup₂_le fun Q hQP ↦ ?_
      let : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
      rintro _ ⟨a, rfl⟩
      exact relativeTraceIdeal_le_relativeTraceSumIdeal hQP
        ((mem_relativeTraceIdeal_iff hQP.le _).mpr ⟨a, rfl⟩)
    exact hle hx

variable (R A) in
/-- Intrinsic Brauer quotient algebra $A(P) = A^P / \sum_{Q < P} \mathrm{Tr}_Q^P(A^Q)$. -/
abbrev IntrinsicBrauerAlgebra (P : Subgroup G) [Finite P] : Type _ :=
  (FixedPoints.subalgebra R A P) ⧸ (relativeTraceSumIdeal R A P)

variable (R A) in
/-- Canonical surjective $R$-algebra projection $A^P \twoheadrightarrow A(P)$. -/
noncomputable def brauerAlgebraMk (P : Subgroup G) [Finite P] :
    FixedPoints.subalgebra R A P →ₐ[R] IntrinsicBrauerAlgebra R A P :=
  Ideal.Quotient.mkₐ R (relativeTraceSumIdeal R A P)

/-- Definitional unfolding of `MulAction.brauerAlgebraMk`. -/
lemma brauerAlgebraMk_def (P : Subgroup G) [Finite P] :
    brauerAlgebraMk R A P = Ideal.Quotient.mkₐ R (relativeTraceSumIdeal R A P) := by rfl

/-- Evaluation of `MulAction.brauerAlgebraMk` as `Ideal.Quotient.mk`. -/
lemma brauerAlgebraMk_apply (P : Subgroup G) [Finite P]
    (x : FixedPoints.subalgebra R A P) :
    brauerAlgebraMk R A P x = Ideal.Quotient.mk (relativeTraceSumIdeal R A P) x := by rfl

/-- Surjectivity of `MulAction.brauerAlgebraMk`. -/
theorem brauerAlgebraMk_surjective (P : Subgroup G) [Finite P] :
    Function.Surjective (brauerAlgebraMk R A P) :=
  Ideal.Quotient.mk_surjective

/-- Kernel characterization for `MulAction.brauerAlgebraMk`. -/
@[simp, grind =] theorem brauerAlgebraMk_eq_zero_iff (P : Subgroup G) [Finite P]
    (x : FixedPoints.subalgebra R A P) :
    brauerAlgebraMk R A P x = 0 ↔ x ∈ relativeTraceSumIdeal R A P :=
  Ideal.Quotient.eq_zero_iff_mem

variable (R A) in
/-- Canonical $R$-linear equivalence between `IntrinsicBrauerQuotient` and
`IntrinsicBrauerAlgebra`. -/
noncomputable def intrinsicBrauerQuotientEquivAlgebra (P : Subgroup G) [Finite P] :
    IntrinsicBrauerQuotient R A P ≃ₗ[R] IntrinsicBrauerAlgebra R A P :=
  let e := fixedPointsSubalgebraEquivFixedPointsSubmodule R A P
  LinearEquiv.ofBijective (Submodule.liftQ (properSubgroupTraceSubmodule R A P)
      ((brauerAlgebraMk R A P).toLinearMap.comp e.symm.toLinearMap) fun m hm ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          brauerAlgebraMk_eq_zero_iff,
          mem_relativeTraceSumIdeal_iff_mem_properSubgroupTraceSubmodule]
        simpa [e] using hm)
    ⟨by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
      induction q using Submodule.Quotient.induction_on with | H m =>
        rw [LinearMap.mem_ker] at hq
        change brauerAlgebraMk R A P (e.symm m) = 0 at hq
        rw [brauerAlgebraMk_eq_zero_iff,
          mem_relativeTraceSumIdeal_iff_mem_properSubgroupTraceSubmodule] at hq
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]; simpa [e] using hq, fun y ↦ by
      obtain ⟨x, rfl⟩ := brauerAlgebraMk_surjective P y
      exact ⟨Submodule.Quotient.mk (e x), rfl⟩⟩

/-- Evaluation of `MulAction.intrinsicBrauerQuotientEquivAlgebra` on quotient classes. -/
@[simp, grind =] lemma intrinsicBrauerQuotientEquivAlgebra_mk (P : Subgroup G) [Finite P]
    (x : fixedPointsSubmodule R A P) :
    intrinsicBrauerQuotientEquivAlgebra R A P (Submodule.Quotient.mk x) =
      brauerAlgebraMk R A P ((fixedPointsSubalgebraEquivFixedPointsSubmodule R A P).symm x) := by
  rfl

/-- Evaluation of the inverse of `intrinsicBrauerQuotientEquivAlgebra` on algebra classes. -/
@[simp, grind =] lemma intrinsicBrauerQuotientEquivAlgebra_symm_mk (P : Subgroup G) [Finite P]
    (x : FixedPoints.subalgebra R A P) :
    (intrinsicBrauerQuotientEquivAlgebra R A P).symm (brauerAlgebraMk R A P x) =
      Submodule.Quotient.mk (fixedPointsSubalgebraEquivFixedPointsSubmodule R A P x) :=
  (intrinsicBrauerQuotientEquivAlgebra R A P).injective (by simp)

end FrobeniusReciprocityAndIdeals

section MonoidAlgebraBrauer

/-- Conjugation `MulSemiringAction` of $G$ on $R[G]$, scoped under `MulAction.BrauerAlg`. -/
@[expose, instance_reducible]
noncomputable def monoidAlgebraConjAction (R G : Type*) [CommRing R] [Group G] :
    MulSemiringAction G (MonoidAlgebra R G) where
  smul g x := MonoidAlgebra.mapDomainAlgHom R R (MulAut.conj g : G →* G) x
  one_smul x := by
    change MonoidAlgebra.mapDomainAlgHom R R (MulAut.conj (1 : G) : G →* G) x = x
    rw [show (MulAut.conj (1 : G) : G →* G) = MonoidHom.id G by ext; simp,
      MonoidAlgebra.mapDomainAlgHom_id]; rfl
  mul_smul g₁ g₂ x := by
    change MonoidAlgebra.mapDomainAlgHom R R (MulAut.conj (g₁ * g₂) : G →* G) x =
      MonoidAlgebra.mapDomainAlgHom R R (MulAut.conj g₁ : G →* G)
        (MonoidAlgebra.mapDomainAlgHom R R (MulAut.conj g₂ : G →* G) x)
    rw [show (MulAut.conj (g₁ * g₂) : G →* G) =
      (MulAut.conj g₁ : G →* G).comp (MulAut.conj g₂ : G →* G) by ext; simp [mul_assoc],
      MonoidAlgebra.mapDomainAlgHom_comp]; rfl
  smul_zero _ := map_zero _
  smul_add _ x y := map_add _ x y
  smul_one _ := map_one _
  smul_mul _ x y := map_mul _ x y

scoped[MulAction.BrauerAlg] attribute [instance] monoidAlgebraConjAction
open scoped MulAction.BrauerAlg

/-- Scalar multiplications by $G$ (`monoidAlgebraConjAction`) and $R$ commute on $R[G]$. -/
theorem monoidAlgebraConjSMulCommClass (R G : Type*) [CommRing R] [Group G] :
    SMulCommClass G R (MonoidAlgebra R G) :=
  ⟨fun g r x ↦ map_smul (MonoidAlgebra.mapDomainAlgHom R R (MulAut.conj g : G →* G)) r x⟩

scoped[MulAction.BrauerAlg] attribute [instance] monoidAlgebraConjSMulCommClass

variable {R G : Type*} [CommRing R] [Group G]

/-- Definitional formula for the conjugation action on `MonoidAlgebra R G`. -/
lemma monoidAlgebraConjAction_smul_def (g : G) (x : MonoidAlgebra R G) :
    g • x = MonoidAlgebra.mapDomain (fun h ↦ g * h * g⁻¹) x := by
  change MonoidAlgebra.mapDomainAlgHom R R (MulAut.conj g : G →* G) x = _
  rw [MonoidAlgebra.mapDomainAlgHom_apply]; rfl

/-- Conjugation action on a basis element `MonoidAlgebra.single h r`. -/
@[simp, grind =] lemma monoidAlgebraConjAction_smul_single (g h : G) (r : R) :
    g • MonoidAlgebra.single h r = MonoidAlgebra.single (g * h * g⁻¹) r := by
  rw [monoidAlgebraConjAction_smul_def, MonoidAlgebra.mapDomain_single]

/-- Coefficient formula for the conjugation action on `MonoidAlgebra R G`. -/
@[simp, grind =] lemma monoidAlgebraConjAction_coeff_smul (g h : G) (x : MonoidAlgebra R G) :
    (g • x).coeff h = x.coeff (g⁻¹ * h * g) := by
  rw [monoidAlgebraConjAction_smul_def, MonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_equiv_apply (f := (MulAut.conj g).toEquiv) x.coeff h

private lemma monoidAlgebraConjAction_smul_eq_single_mul_single (g : G) (x : MonoidAlgebra R G) :
    g • x = MonoidAlgebra.single g (1 : R) * x * MonoidAlgebra.single g⁻¹ (1 : R) := by
  induction x using MonoidAlgebra.induction_on with
  | of h =>
    rw [MonoidAlgebra.of_apply, monoidAlgebraConjAction_smul_single,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  | add _ _ hx hy => rw [smul_add, hx, hy, mul_add, add_mul]
  | smul _ _ hx => rw [smul_comm, hx, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Elements of $(R[G])^G$ are precisely the central elements of $R[G]$. -/
theorem mem_fixedPointsSubalgebra_top_monoidAlgebra_iff_mem_center (x : MonoidAlgebra R G) :
    x ∈ FixedPoints.subalgebra R (MonoidAlgebra R G) (⊤ : Subgroup G) ↔
      x ∈ Subalgebra.center R (MonoidAlgebra R G) := by
  rw [FixedPoints.mem_subalgebra, Subalgebra.mem_center_iff]
  refine ⟨fun hx y ↦ ?_, fun hx ⟨g, _⟩ ↦ ?_⟩
  · induction y using MonoidAlgebra.induction_on with
    | of g =>
      have hg : MonoidAlgebra.single g (1 : R) * x * MonoidAlgebra.single g⁻¹ (1 : R) = x := by
        rw [← monoidAlgebraConjAction_smul_eq_single_mul_single]; exact hx ⟨g, trivial⟩
      calc MonoidAlgebra.of R G g * x
          = MonoidAlgebra.single g (1 : R) * x *
              (MonoidAlgebra.single g⁻¹ (1 : R) * MonoidAlgebra.single g (1 : R)) := by
              rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, ← MonoidAlgebra.one_def,
                mul_one, MonoidAlgebra.of_apply]
        _ = (MonoidAlgebra.single g (1 : R) * x * MonoidAlgebra.single g⁻¹ (1 : R)) *
              MonoidAlgebra.single g (1 : R) := by simp only [mul_assoc]
        _ = x * MonoidAlgebra.of R G g := by rw [hg, MonoidAlgebra.of_apply]
    | add _ _ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
    | smul _ _ hy => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hy]
  · change (g : G) • x = x
    rw [monoidAlgebraConjAction_smul_eq_single_mul_single, hx (MonoidAlgebra.single g (1 : R)),
      mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
      ← MonoidAlgebra.one_def, mul_one]

variable (R G) in
/-- Canonical $R$-algebra isomorphism $(R[G])^G \simeq_R Z(R[G])$. -/
def fixedPointsSubalgebraTopMonoidAlgebraAlgEquivCenter :
    FixedPoints.subalgebra R (MonoidAlgebra R G) (⊤ : Subgroup G) ≃ₐ[R]
      Subalgebra.center R (MonoidAlgebra R G) where
  toFun x := ⟨x.1, (mem_fixedPointsSubalgebra_top_monoidAlgebra_iff_mem_center x.1).mp x.2⟩
  invFun x := ⟨x.1, (mem_fixedPointsSubalgebra_top_monoidAlgebra_iff_mem_center x.1).mpr x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
  commutes' _ := rfl

/-- Evaluation of `MulAction.fixedPointsSubalgebraTopMonoidAlgebraAlgEquivCenter`. -/
@[simp, grind =] lemma coe_fixedPointsSubalgebraTopMonoidAlgebraAlgEquivCenter_apply
    (x : FixedPoints.subalgebra R (MonoidAlgebra R G) (⊤ : Subgroup G)) :
    (fixedPointsSubalgebraTopMonoidAlgebraAlgEquivCenter R G x : MonoidAlgebra R G) = x.1 := by
  rfl

/-- Characterization of central idempotents of $R[G]$ (`TauCeti.centralIdempotents`). -/
theorem mem_centralIdempotents_monoidAlgebra_iff (e : MonoidAlgebra R G) :
    e ∈ TauCeti.centralIdempotents (MonoidAlgebra R G) ↔
      ∃ e₀ : FixedPoints.subalgebra R (MonoidAlgebra R G) (⊤ : Subgroup G),
        IsIdempotentElem e₀ ∧ (e₀ : MonoidAlgebra R G) = e := by
  rw [TauCeti.mem_centralIdempotents]
  refine ⟨fun ⟨hidem, hcent⟩ ↦ ⟨⟨e, (mem_fixedPointsSubalgebra_top_monoidAlgebra_iff_mem_center
      e).mpr hcent⟩, Subtype.ext hidem.eq, rfl⟩, fun ⟨e₀, hidem, he⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [IsIdempotentElem, ← he]; exact congrArg Subtype.val hidem.eq
  · exact Subring.mem_center_iff.mpr fun y ↦ Subalgebra.mem_center_iff.mp
      ((mem_fixedPointsSubalgebra_top_monoidAlgebra_iff_mem_center e).mp (he ▸ e₀.2)) y

private lemma mapDomain_centralizer_mem_fixedPointsSubalgebra (P : Subgroup G)
    (y : MonoidAlgebra R (Subgroup.centralizer (P : Set G))) :
    MonoidAlgebra.mapDomain (Subgroup.centralizer (P : Set G)).subtype y ∈
      FixedPoints.subalgebra R (MonoidAlgebra R G) P := by
  rw [FixedPoints.mem_subalgebra]; intro u
  induction y using MonoidAlgebra.induction_on with
  | of c =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, Subgroup.smul_def,
      Subgroup.coe_subtype, monoidAlgebraConjAction_smul_single,
      Subgroup.mem_centralizer_iff.mp c.2 u u.2, mul_inv_cancel_right]
  | add _ _ h₁ h₂ => rw [MonoidAlgebra.mapDomain_add, smul_add, h₁, h₂]
  | smul _ _ hy => rw [MonoidAlgebra.mapDomain_smul, smul_comm, hy]

variable (R G) in
/-- Canonical $R$-algebra inclusion $R[C_G(P)] \hookrightarrow (R[G])^P$. -/
noncomputable def centralizerMonoidAlgebraHom (P : Subgroup G) :
    MonoidAlgebra R (Subgroup.centralizer (P : Set G)) →ₐ[R]
      FixedPoints.subalgebra R (MonoidAlgebra R G) P where
  toFun y := ⟨MonoidAlgebra.mapDomainAlgHom R R (Subgroup.centralizer (P : Set G)).subtype y, by
    rw [MonoidAlgebra.mapDomainAlgHom_apply]
    exact mapDomain_centralizer_mem_fixedPointsSubalgebra P y⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext (AlgHom.commutes _ r)

/-- Coefficient of `MulAction.centralizerMonoidAlgebraHom` at $c \in C_G(P)$. -/
@[simp, grind =] lemma coeff_centralizerMonoidAlgebraHom (P : Subgroup G)
    (y : MonoidAlgebra R (Subgroup.centralizer (P : Set G)))
    (c : Subgroup.centralizer (P : Set G)) :
    (centralizerMonoidAlgebraHom R G P y : MonoidAlgebra R G).coeff c.1 = y.coeff c := by
  change (MonoidAlgebra.mapDomain (Subgroup.centralizer (P : Set G)).subtype y).coeff c.1 =
    y.coeff c
  rw [MonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply' Set.univ y.coeff (Set.subset_univ _)
    Subtype.coe_injective.injOn (Set.mem_univ c)

variable (R G) in
/-- Canonical $R$-algebra map $R[C_G(P)] \to_R (R[G])(P)$ into the Brauer quotient algebra. -/
noncomputable def brauerAlgebraCentralizerIncl (P : Subgroup G) [Finite P] :
    MonoidAlgebra R (Subgroup.centralizer (P : Set G)) →ₐ[R]
      IntrinsicBrauerAlgebra R (MonoidAlgebra R G) P :=
  (brauerAlgebraMk R (MonoidAlgebra R G) P).comp (centralizerMonoidAlgebraHom R G P)

variable (R G) in
/-- Coefficient restriction $R$-linear map $(R[G])^P \to_R R[C_G(P)]$. -/
noncomputable def brauerMonoidAlgebraResLinear (P : Subgroup G) :
    FixedPoints.subalgebra R (MonoidAlgebra R G) P →ₗ[R]
      MonoidAlgebra R (Subgroup.centralizer (P : Set G)) where
  toFun x := MonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (Subgroup.centralizer (P : Set G)).subtype x.1.coeff
      Subtype.coe_injective.injOn)
  map_add' x₁ x₂ := MonoidAlgebra.coeff_inj.mp <| Finsupp.ext fun c ↦ by
    change (Finsupp.comapDomain (Subgroup.centralizer (P : Set G)).subtype (x₁ + x₂).1.coeff
      Subtype.coe_injective.injOn) c = _
    simp [Finsupp.comapDomain_apply, MonoidAlgebra.coeff_add]
  map_smul' r x := MonoidAlgebra.coeff_inj.mp <| Finsupp.ext fun c ↦ by
    simp [Finsupp.comapDomain_apply, MonoidAlgebra.coeff_smul]

/-- Coefficient formula for `MulAction.brauerMonoidAlgebraResLinear`. -/
@[simp, grind =] lemma brauerMonoidAlgebraResLinear_coeff (P : Subgroup G)
    (x : FixedPoints.subalgebra R (MonoidAlgebra R G) P)
    (c : Subgroup.centralizer (P : Set G)) :
    (brauerMonoidAlgebraResLinear R G P x).coeff c = x.1.coeff c.1 :=
  Finsupp.comapDomain_apply _ _ _ _

/-- `brauerMonoidAlgebraResLinear` is a left inverse to `centralizerMonoidAlgebraHom`. -/
@[simp, grind =] theorem brauerMonoidAlgebraResLinear_comp_centralizerMonoidAlgebraHom
    (P : Subgroup G) (y : MonoidAlgebra R (Subgroup.centralizer (P : Set G))) :
    brauerMonoidAlgebraResLinear R G P (centralizerMonoidAlgebraHom R G P y) = y :=
  MonoidAlgebra.coeff_inj.mp <| Finsupp.ext fun _ ↦ by simp

private lemma finsupp_sum_apply_eq {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ _ => simp [Finset.sum_cons, *]

private lemma coeff_mul_eq_sum {H : Type*} [Group H] [Fintype H]
    (x y : MonoidAlgebra R H) (m : H) :
    (x * y).coeff m = ∑ m₁ : H, x.coeff m₁ * y.coeff (m₁⁻¹ * m) := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_eq_single (m₁⁻¹ * m)]
  · simp
  · intro m₂ _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (eq_inv_mul_iff_mul_eq.mpr h) hne
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma monoidAlgebra_coeff_conj_eq {P : Subgroup G}
    (a : FixedPoints.subalgebra R (MonoidAlgebra R G) P) (u : P) (x : G) :
    a.1.coeff ((u : G) * x * (u : G)⁻¹) = a.1.coeff x := by
  have h := (FixedPoints.mem_subalgebra.mp a.2) u⁻¹
  rw [Subgroup.smul_def] at h
  simpa [monoidAlgebraConjAction_coeff_smul] using
    congrArg (fun z : MonoidAlgebra R G ↦ z.coeff x) h

private structure ConjPt (α : Type*) where val : α

private lemma conjPt_ext {α : Type*} {x y : ConjPt α} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance instMulActionConjPt (P : Subgroup G) : MulAction P (ConjPt G) where
  smul u x := ⟨(u : G) * x.val * (u : G)⁻¹⟩
  one_smul x := conjPt_ext (by change ((1 : P) : G) * x.val * ((1 : P) : G)⁻¹ = x.val; simp)
  mul_smul u₁ u₂ x := conjPt_ext (by
    change ((u₁ * u₂ : P) : G) * x.val * ((u₁ * u₂ : P) : G)⁻¹ =
      (u₁ : G) * ((u₂ : G) * x.val * (u₂ : G)⁻¹) * (u₁ : G)⁻¹; simp [mul_assoc])

private lemma orbit_conjPt_not_mem_centralizer {P : Subgroup G} {x y : ConjPt G}
    (hx : x.val ∉ Subgroup.centralizer (P : Set G)) (hy : y ∈ orbit P x) :
    y.val ∉ Subgroup.centralizer (P : Set G) := by
  rcases hy with ⟨u, rfl⟩; refine fun hyC ↦ hx fun g hg ↦ ?_
  have hconj := Subgroup.mem_centralizer_iff.mp hyC ((u : G) * g * (u : G)⁻¹)
    (by simpa [mul_assoc] using P.mul_mem u.2 (P.mul_mem hg (P.inv_mem u.2)))
  change ((u : G) * g * (u : G)⁻¹) * ((u : G) * x.val * (u : G)⁻¹) =
    ((u : G) * x.val * (u : G)⁻¹) * ((u : G) * g * (u : G)⁻¹) at hconj
  exact mul_left_cancel (mul_right_cancel (by
    calc (u : G) * (g * x.val) * (u : G)⁻¹
        = ((u : G) * g * (u : G)⁻¹) * ((u : G) * x.val * (u : G)⁻¹) := by group
      _ = ((u : G) * x.val * (u : G)⁻¹) * ((u : G) * g * (u : G)⁻¹) := hconj
      _ = (u : G) * (x.val * g) * (u : G)⁻¹ := by group))

/-- Over a finite group $G$, if $P \le G$ is a $p$-group with $(p : R) = 0$, the coefficient
restriction map $(R[G])^P \to_R R[C_G(P)]$ preserves multiplication. -/
theorem brauerMonoidAlgebraResLinear_mul [Finite G] {p : ℕ} {P : Subgroup G}
    (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0)
    (a b : FixedPoints.subalgebra R (MonoidAlgebra R G) P) :
    brauerMonoidAlgebraResLinear R G P (a * b) =
      brauerMonoidAlgebraResLinear R G P a * brauerMonoidAlgebraResLinear R G P b := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let C := Subgroup.centralizer (P : Set G); let : Fintype C := Fintype.ofFinite C
  refine MonoidAlgebra.coeff_inj.mp <| Finsupp.ext fun c ↦ ?_
  rw [brauerMonoidAlgebraResLinear_coeff, Subalgebra.coe_mul, coeff_mul_eq_sum, coeff_mul_eq_sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : G ↦ x ∈ C)
    (fun x ↦ a.1.coeff x * b.1.coeff (x⁻¹ * c.1))
  have hC_sum : ∑ x ∈ Finset.univ.filter (fun x : G ↦ x ∈ C),
      a.1.coeff x * b.1.coeff (x⁻¹ * c.1) =
      ∑ x : C, (brauerMonoidAlgebraResLinear R G P a).coeff x *
        (brauerMonoidAlgebraResLinear R G P b).coeff (x⁻¹ * c) := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun x : G ↦ x ∈ C))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun _ ↦ by
      simp [brauerMonoidAlgebraResLinear_coeff]
  rw [← hsplit, hC_sum]
  suffices hzero :
      ∑ x ∈ Finset.univ.filter (fun x : G ↦ x ∉ C), a.1.coeff x * b.1.coeff (x⁻¹ * c.1) = 0 by
    rw [hzero, add_zero]
  let ePt : G ≃ ConjPt G := ⟨ConjPt.mk, ConjPt.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let : Fintype (ConjPt G) := Fintype.ofEquiv G ePt
  let f : ConjPt G → R := fun x ↦ a.1.coeff x.val * b.1.coeff (x.val⁻¹ * c.1)
  have hreidx : ∑ x ∈ Finset.univ.filter (fun x : G ↦ x ∉ C), a.1.coeff x * b.1.coeff (x⁻¹ * c.1) =
      ∑ x ∈ Finset.univ.filter (fun x : ConjPt G ↦ x.val ∉ C), f x := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun x : G ↦ x ∉ C)),
      ← Finset.sum_coe_sort (Finset.univ.filter (fun x : ConjPt G ↦ x.val ∉ C))]
    exact Fintype.sum_equiv (Equiv.subtypeEquiv ePt (by simp [ePt])) _ _ fun _ ↦ rfl
  have hf_inv (u : P) (x : ConjPt G) : f (u • x) = f x := by
    have hc : (u : G)⁻¹ * c.1 = c.1 * (u : G)⁻¹ := inv_mul_eq_iff_eq_mul.mpr (by
      rw [← mul_assoc, Subgroup.mem_centralizer_iff.mp c.2 u u.2, mul_assoc, mul_inv_cancel,
        mul_one])
    have hinv : ((u : G) * x.val * (u : G)⁻¹)⁻¹ * c.1 = (u : G) * (x.val⁻¹ * c.1) * (u : G)⁻¹ := by
      calc ((u : G) * x.val * (u : G)⁻¹)⁻¹ * c.1
          = (u : G) * x.val⁻¹ * ((u : G)⁻¹ * c.1) := by simp [mul_assoc]
        _ = (u : G) * (x.val⁻¹ * c.1) * (u : G)⁻¹ := by rw [hc]; simp [mul_assoc]
    change a.1.coeff ((u : G) * x.val * (u : G)⁻¹) *
      b.1.coeff (((u : G) * x.val * (u : G)⁻¹)⁻¹ * c.1) = f x
    rw [monoidAlgebra_coeff_conj_eq a u x.val, hinv, monoidAlgebra_coeff_conj_eq b u]
  let : Fintype (orbitRel.Quotient P (ConjPt G)) := Fintype.ofFinite _
  rw [hreidx, ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (orbitRel P (ConjPt G)))
      (t := (Finset.univ : Finset (orbitRel.Quotient P (ConjPt G)))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun o _ ↦ ?_
  have hs_eq : (Finset.univ.filter (fun x : ConjPt G ↦ x.val ∉ C)).filter
      (fun x ↦ Quotient.mk (orbitRel P (ConjPt G)) x = o) =
      Finset.univ.filter (fun x : ConjPt G ↦ x.val ∉ C ∧
        Quotient.mk (orbitRel P (ConjPt G)) x = o) := by ext; simp
  rw [hs_eq]
  by_cases ho : o.out.val ∈ C
  · refine Finset.sum_eq_zero fun x hx ↦ False.elim ?_
    rcases Finset.mem_filter.mp hx with ⟨_, hxC, hxo⟩
    rcases (Quotient.exact (hxo.trans (Quotient.out_eq o).symm) : x ∈ orbit P o.out) with ⟨u, rfl⟩
    have hux : u • o.out = o.out := conjPt_ext <| by
      change (u : G) * o.out.val * (u : G)⁻¹ = o.out.val
      rw [Subgroup.mem_centralizer_iff.mp ho u u.2, mul_inv_cancel_right]
    exact hxC (by change (u • o.out).val ∈ C; rw [hux]; exact ho)
  · have hfilter : Finset.univ.filter (fun x : ConjPt G ↦ x.val ∉ C ∧
        Quotient.mk (orbitRel P (ConjPt G)) x = o) =
        Finset.univ.filter (fun x : ConjPt G ↦ x ∈ orbit P o.out) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hxo⟩ ↦ Quotient.exact (hxo.trans (Quotient.out_eq o).symm),
        fun horb ↦ ⟨orbit_conjPt_not_mem_centralizer ho horb,
          (Quotient.sound horb).trans (Quotient.out_eq o)⟩⟩
    rw [hfilter, Finset.sum_congr rfl (g := fun _ ↦ f o.out) fun x hx ↦ by
        rcases (Finset.mem_filter.mp hx).2 with ⟨u, hu⟩; rw [← hu]; exact hf_inv u o.out,
      Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : ConjPt G ↦ x ∈ orbit P o.out)).card =
        Nat.card (P ⧸ stabilizer P o.out) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (orbitEquivQuotientStabilizer P o.out)
    have hst_ne : stabilizer P o.out ≠ ⊤ := fun htop ↦ ho fun g hg ↦ mul_inv_eq_iff_eq_mul.mp
      (congrArg ConjPt.val (show (⟨g, hg⟩ : P) ∈ stabilizer P o.out from htop.symm ▸ trivial))
    let : Fact p.Prime := ⟨hp⟩
    have hgt : 1 < (stabilizer P o.out).index := Subgroup.one_lt_index_of_ne_top hst_ne
    obtain ⟨k, hk⟩ := hP.index (stabilizer P o.out)
    obtain ⟨m, hm⟩ : p ∣ (Finset.univ.filter (fun x : ConjPt G ↦ x ∈ orbit P o.out)).card := by
      rw [hcard, ← Subgroup.index_eq_card, hk]
      exact dvd_pow_self p fun h0 ↦ by simp [h0, hk] at hgt
    rw [hm, Nat.cast_mul, hpR, zero_mul, zero_mul]

private lemma brauerMonoidAlgebraResLinear_one (P : Subgroup G) :
    brauerMonoidAlgebraResLinear R G P 1 = 1 :=
  MonoidAlgebra.coeff_inj.mp <| Finsupp.ext fun c ↦ by
    rw [brauerMonoidAlgebraResLinear_coeff, Subalgebra.coe_one, MonoidAlgebra.one_def,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
    by_cases hc : c = 1
    · subst hc; simp
    · simp [hc, show (c : G) ≠ 1 from fun h ↦ hc (Subtype.ext h)]

variable (R G) in
/-- Brauer's $R$-algebra homomorphism $(R[G])^P \to_R R[C_G(P)]$. -/
noncomputable def brauerMonoidAlgebraAlgHom [Finite G] {p : ℕ} (P : Subgroup G) (hp : p.Prime)
    (hP : IsPGroup p P) (hpR : (p : R) = 0) :
    FixedPoints.subalgebra R (MonoidAlgebra R G) P →ₐ[R]
      MonoidAlgebra R (Subgroup.centralizer (P : Set G)) where
  toFun := brauerMonoidAlgebraResLinear R G P; map_zero' := map_zero _; map_add' := map_add _
  map_one' := brauerMonoidAlgebraResLinear_one P
  map_mul' := brauerMonoidAlgebraResLinear_mul hp hP hpR
  commutes' r := by
    change brauerMonoidAlgebraResLinear R G P (algebraMap R _ r) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, brauerMonoidAlgebraResLinear_one,
      Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `MulAction.brauerMonoidAlgebraAlgHom` at any element. -/
@[simp, grind =] lemma brauerMonoidAlgebraAlgHom_apply [Finite G] {p : ℕ} (P : Subgroup G)
    (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0)
    (x : FixedPoints.subalgebra R (MonoidAlgebra R G) P) :
    brauerMonoidAlgebraAlgHom R G P hp hP hpR x = brauerMonoidAlgebraResLinear R G P x := by rfl

private lemma properSubgroupTraceSubmodule_le_ker_brauerMonoidAlgebra [Finite G] {p : ℕ}
    {P : Subgroup G} (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0)
    {x : FixedPoints.subalgebra R (MonoidAlgebra R G) P}
    (hx : x ∈ relativeTraceSumIdeal R (MonoidAlgebra R G) P) :
    brauerMonoidAlgebraAlgHom R G P hp hP hpR x = 0 := by
  have hle : relativeTraceSumIdeal R (MonoidAlgebra R G) P ≤
      RingHom.ker (brauerMonoidAlgebraAlgHom R G P hp hP hpR) := by
    rw [relativeTraceSumIdeal_def]; refine iSup₂_le fun Q hQP ↦ ?_
    let : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
    intro y hy; rcases (mem_relativeTraceIdeal_iff hQP.le y).mp hy with ⟨a, ha⟩
    refine RingHom.mem_ker.mpr <| MonoidAlgebra.coeff_inj.mp <| Finsupp.ext fun c ↦ ?_
    change (brauerMonoidAlgebraAlgHom R G P hp hP hpR y).coeff c = (0 : MonoidAlgebra R _).coeff c
    rw [brauerMonoidAlgebraAlgHom_apply, brauerMonoidAlgebraResLinear_coeff, ← ha,
      subgroupRelativeTraceMap_coe_apply, MonoidAlgebra.coeff_sum, finsupp_sum_apply_eq,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hconst : ∀ q : P ⧸ Q.subgroupOf P,
        ((((Quotient.out q : P) : G) • a.1).coeff c.1) = a.1.coeff c.1 := fun q ↦ by
      rw [monoidAlgebraConjAction_coeff_smul, show ((Quotient.out q : P) : G)⁻¹ * c.1 *
        ((Quotient.out q : P) : G) = c.1 from by
        rw [mul_assoc, ← Subgroup.mem_centralizer_iff.mp c.2 _ (Quotient.out q).2,
          inv_mul_cancel_left]]
    obtain ⟨m, hm⟩ := index_dvd_of_proper_pGroup hp hP hQP
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
      hm, Nat.cast_mul, hpR, zero_mul]
  exact RingHom.mem_ker.mp (hle hx)

private lemma single_mem_fixedPointsSubmodule_stab {P : Subgroup G} (x₀ : ConjPt G) (r : R) :
    MonoidAlgebra.single x₀.val r ∈
      fixedPointsSubmodule R (MonoidAlgebra R G) ((stabilizer P x₀).map P.subtype) := by
  intro w; rcases Subgroup.mem_map.mp w.2 with ⟨u, hu, huw⟩
  have hfix : (u : G) * x₀.val * (u : G)⁻¹ = x₀.val := congrArg ConjPt.val hu
  rw [← huw, Subgroup.coe_subtype, monoidAlgebraConjAction_smul_single, hfix]

private noncomputable def conjOrbitTraceElem (P : Subgroup G) [Finite P]
    (x : FixedPoints.subalgebra R (MonoidAlgebra R G) P) (o : orbitRel.Quotient P (ConjPt G)) :
    FixedPoints.subalgebra R (MonoidAlgebra R G) P :=
  let S := (stabilizer P o.out).map P.subtype
  let : Fintype (P ⧸ S.subgroupOf P) := Fintype.ofFinite _
  (fixedPointsSubalgebraEquivFixedPointsSubmodule R (MonoidAlgebra R G) P).symm
    (subgroupRelativeTraceMap R (MonoidAlgebra R G) P S
      ⟨MonoidAlgebra.single o.out.val (x.1.coeff o.out.val),
        single_mem_fixedPointsSubmodule_stab o.out _⟩)

private lemma conjOrbitTraceElem_mem_relativeTraceSumIdeal {P : Subgroup G} [Finite P]
    (x : FixedPoints.subalgebra R (MonoidAlgebra R G) P)
    {o : orbitRel.Quotient P (ConjPt G)} (ho : o.out.val ∉ Subgroup.centralizer (P : Set G)) :
    conjOrbitTraceElem P x o ∈ relativeTraceSumIdeal R (MonoidAlgebra R G) P := by
  let S := (stabilizer P o.out).map P.subtype
  let : Fintype (P ⧸ S.subgroupOf P) := Fintype.ofFinite _
  have hlt : S < P := lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ ho fun g hg ↦ by
    rcases Subgroup.mem_map.mp (heq.symm ▸ hg : g ∈ S) with ⟨u, hu, rfl⟩
    exact mul_inv_eq_iff_eq_mul.mp (congrArg ConjPt.val hu)
  exact relativeTraceIdeal_le_relativeTraceSumIdeal hlt ((mem_relativeTraceIdeal_iff hlt.le _).mpr
    ⟨_, rfl⟩)

private lemma conjOrbitTraceElem_coeff_of_mem {P : Subgroup G} [Finite P]
    (x : FixedPoints.subalgebra R (MonoidAlgebra R G) P)
    (o : orbitRel.Quotient P (ConjPt G)) {g : G} (hg : ConjPt.mk g ∈ orbit P o.out) :
    (conjOrbitTraceElem P x o : MonoidAlgebra R G).coeff g = x.1.coeff g := by
  classical
  let S := (stabilizer P o.out).map P.subtype
  let : Fintype (P ⧸ S.subgroupOf P) := Fintype.ofFinite _
  change (subgroupRelativeTraceMap R (MonoidAlgebra R G) P S _ : MonoidAlgebra R G).coeff g = _
  rw [subgroupRelativeTraceMap_coe_apply, MonoidAlgebra.coeff_sum, finsupp_sum_apply_eq]
  rcases hg with ⟨u, hu⟩
  have hu_eq : (u : G) * o.out.val * (u : G)⁻¹ = g := congrArg ConjPt.val hu
  let q₀ : P ⧸ S.subgroupOf P := QuotientGroup.mk u
  rw [Finset.sum_eq_single q₀]
  · rcases Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp
        (QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀))) with ⟨v, hv, hvu⟩
    have hv_fix : (v : G) * o.out.val * (v : G)⁻¹ = o.out.val := congrArg ConjPt.val hv
    have hout_eq : ((Quotient.out q₀ : P) : G) * o.out.val *
        ((Quotient.out q₀ : P) : G)⁻¹ = g :=
      calc _ = ((Quotient.out q₀ : P) : G) * ((v : G) * o.out.val * (v : G)⁻¹) *
            ((Quotient.out q₀ : P) : G)⁻¹ := by rw [hv_fix]
        _ = g := by rw [show (v : G) = _ from by simpa using hvu, ← hu_eq]; group
    rw [monoidAlgebraConjAction_smul_single, hout_eq, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, ← hu_eq, monoidAlgebra_coeff_conj_eq x u o.out.val]
  · intro q _ hne
    rw [monoidAlgebraConjAction_smul_single, MonoidAlgebra.coeff_single]
    refine Finsupp.single_eq_of_ne fun hconj ↦ hne ?_
    have hstab : u⁻¹ * Quotient.out q ∈ stabilizer P o.out := conjPt_ext <| by
      change ((u⁻¹ * Quotient.out q : P) : G) * o.out.val *
          ((u⁻¹ * Quotient.out q : P) : G)⁻¹ = o.out.val
      calc _ = (u : G)⁻¹ * (((Quotient.out q : P) : G) * o.out.val *
              ((Quotient.out q : P) : G)⁻¹) * (u : G) := by simp [mul_assoc]
        _ = o.out.val := by rw [← hconj, ← hu_eq]; group
    exact (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr (by
      rw [Subgroup.mem_subgroupOf]; exact Subgroup.mem_map.mpr ⟨_, hstab, rfl⟩)).symm
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma conjOrbitTraceElem_coeff_of_not_mem {P : Subgroup G} [Finite P]
    (x : FixedPoints.subalgebra R (MonoidAlgebra R G) P)
    (o : orbitRel.Quotient P (ConjPt G)) {g : G} (hg : ConjPt.mk g ∉ orbit P o.out) :
    (conjOrbitTraceElem P x o : MonoidAlgebra R G).coeff g = 0 := by
  classical
  let S := (stabilizer P o.out).map P.subtype
  let : Fintype (P ⧸ S.subgroupOf P) := Fintype.ofFinite _
  change (subgroupRelativeTraceMap R (MonoidAlgebra R G) P S _ : MonoidAlgebra R G).coeff g = 0
  rw [subgroupRelativeTraceMap_coe_apply, MonoidAlgebra.coeff_sum, finsupp_sum_apply_eq]
  exact Finset.sum_eq_zero fun q _ ↦ by
    rw [monoidAlgebraConjAction_smul_single, MonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne fun hconj ↦ hg ⟨Quotient.out q, conjPt_ext hconj.symm⟩

private lemma mem_relativeTraceSumIdeal_of_ker_brauerMonoidAlgebra [Finite G] {p : ℕ}
    {P : Subgroup G} (hx_p : IsPGroup p P) (hp : p.Prime) (hpR : (p : R) = 0)
    {x : FixedPoints.subalgebra R (MonoidAlgebra R G) P}
    (hx : brauerMonoidAlgebraAlgHom R G P hp hx_p hpR x = 0) :
    x ∈ relativeTraceSumIdeal R (MonoidAlgebra R G) P := by
  classical
  let C := Subgroup.centralizer (P : Set G)
  have hxC : ∀ c ∈ C, x.1.coeff c = 0 := fun c hc ↦ by
    have h := congrArg (fun z : MonoidAlgebra R C ↦ z.coeff ⟨c, hc⟩) hx
    change (brauerMonoidAlgebraResLinear R G P x).coeff ⟨c, hc⟩ = 0 at h
    rwa [brauerMonoidAlgebraResLinear_coeff] at h
  let : Finite (ConjPt G) := Finite.of_equiv G ⟨ConjPt.mk, ConjPt.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let : Fintype (orbitRel.Quotient P (ConjPt G)) := Fintype.ofFinite _
  let s : Finset (orbitRel.Quotient P (ConjPt G)) := Finset.univ.filter (fun o ↦ o.out.val ∉ C)
  have hsum : x = ∑ o ∈ s, conjOrbitTraceElem P x o := by
    refine Subtype.ext <| MonoidAlgebra.coeff_inj.mp <| Finsupp.ext fun g ↦ ?_
    rw [show ((∑ o ∈ s, conjOrbitTraceElem P x o : FixedPoints.subalgebra R (MonoidAlgebra R G) P) :
        MonoidAlgebra R G) = ∑ o ∈ s, (conjOrbitTraceElem P x o : MonoidAlgebra R G) from
        map_sum (Subalgebra.val (FixedPoints.subalgebra R (MonoidAlgebra R G) P)) _ s,
      MonoidAlgebra.coeff_sum, finsupp_sum_apply_eq]
    by_cases hgC : g ∈ C
    · rw [hxC g hgC]
      exact (Finset.sum_eq_zero fun o ho ↦ conjOrbitTraceElem_coeff_of_not_mem x o fun horb ↦
        orbit_conjPt_not_mem_centralizer (Finset.mem_filter.mp ho).2 horb hgC).symm
    · let o₀ : orbitRel.Quotient P (ConjPt G) := Quotient.mk (orbitRel P (ConjPt G)) ⟨g⟩
      have horb₀ : ConjPt.mk g ∈ orbit P o₀.out := Quotient.exact (Quotient.out_eq o₀).symm
      have ho₀ : o₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ o₀, fun hoC ↦ hgC (by
        rcases horb₀ with ⟨u, hu⟩
        have hux : u • o₀.out = o₀.out := conjPt_ext (by
          change (u : G) * o₀.out.val * (u : G)⁻¹ = o₀.out.val
          rw [Subgroup.mem_centralizer_iff.mp hoC u u.2, mul_inv_cancel_right])
        have heq : g = o₀.out.val := congrArg ConjPt.val (hu.symm.trans hux)
        rw [heq]; exact hoC)⟩
      rw [Finset.sum_eq_single o₀]
      · exact (conjOrbitTraceElem_coeff_of_mem x o₀ horb₀).symm
      · exact fun o _ hne ↦ conjOrbitTraceElem_coeff_of_not_mem x o fun horb ↦
          hne ((Quotient.sound horb).trans (Quotient.out_eq o)).symm
      · exact fun h ↦ (h ho₀).elim
  rw [hsum]
  exact (relativeTraceSumIdeal R (MonoidAlgebra R G) P).sum_mem fun o ho ↦
    conjOrbitTraceElem_mem_relativeTraceSumIdeal x (Finset.mem_filter.mp ho).2

variable (R G) in
/-- **Brauer's group-algebra isomorphism**: for finite $G$, $p$-subgroup $P \le G$, and
$(p : R) = 0$, $(R[G])(P) \simeq_R R[C_G(P)]$. -/
noncomputable def brauerAlgebraEquivMonoidAlgebra [Finite G] {p : ℕ} (P : Subgroup G)
    (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0) :
    IntrinsicBrauerAlgebra R (MonoidAlgebra R G) P ≃ₐ[R]
      MonoidAlgebra R (Subgroup.centralizer (P : Set G)) :=
  let φ := brauerMonoidAlgebraAlgHom R G P hp hP hpR
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (relativeTraceSumIdeal R (MonoidAlgebra R G) P) φ fun _ ha ↦
      properSubgroupTraceSubmodule_le_ker_brauerMonoidAlgebra hp hP hpR ha)
    (brauerAlgebraCentralizerIncl R G P)
    (AlgHom.ext fun y ↦ by
      change φ (centralizerMonoidAlgebraHom R G P y) = y
      rw [brauerMonoidAlgebraAlgHom_apply,
        brauerMonoidAlgebraResLinear_comp_centralizerMonoidAlgebraHom])
    (AlgHom.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := brauerAlgebraMk_surjective P q
      change brauerAlgebraMk R (MonoidAlgebra R G) P
        (centralizerMonoidAlgebraHom R G P (φ x)) = brauerAlgebraMk R (MonoidAlgebra R G) P x
      rw [← sub_eq_zero, ← map_sub, brauerAlgebraMk_eq_zero_iff]
      apply mem_relativeTraceSumIdeal_of_ker_brauerMonoidAlgebra hP hp hpR
      rw [map_sub, brauerMonoidAlgebraAlgHom_apply, brauerMonoidAlgebraAlgHom_apply,
        brauerMonoidAlgebraResLinear_comp_centralizerMonoidAlgebraHom, sub_self])

/-- Evaluation of `MulAction.brauerAlgebraEquivMonoidAlgebra` on quotient classes. -/
@[simp, grind =] lemma brauerAlgebraEquivMonoidAlgebra_mk [Finite G] {p : ℕ} (P : Subgroup G)
    (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0)
    (x : FixedPoints.subalgebra R (MonoidAlgebra R G) P) :
    brauerAlgebraEquivMonoidAlgebra R G P hp hP hpR
        (brauerAlgebraMk R (MonoidAlgebra R G) P x) =
      brauerMonoidAlgebraResLinear R G P x := by rfl

/-- Evaluation of the inverse of `MulAction.brauerAlgebraEquivMonoidAlgebra`. -/
@[simp, grind =] lemma brauerAlgebraEquivMonoidAlgebra_symm [Finite G] {p : ℕ} (P : Subgroup G)
    (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0)
    (y : MonoidAlgebra R (Subgroup.centralizer (P : Set G))) :
    (brauerAlgebraEquivMonoidAlgebra R G P hp hP hpR).symm y =
      brauerAlgebraCentralizerIncl R G P y := by rfl

end MonoidAlgebraBrauer

section MackeyTraceProduct

variable {R A G : Type*} [CommRing R] [Ring A] [Algebra R A] [Group G]
  [MulSemiringAction G A] [SMulCommClass G R A]

private lemma sum_quotientOut_smul_eq_sum_orbit {P α R' : Type*} [Group P] [MulAction P α]
    [Fintype α] [AddCommMonoid R'] (x₀ : α) (H : Subgroup P)
    [Fintype (P ⧸ H)] [DecidablePred (· ∈ orbit P x₀)]
    (hH : ∀ u : P, u • x₀ = x₀ ↔ u ∈ H) (f : α → R') :
    ∑ q : P ⧸ H, f (Quotient.out q • x₀) =
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ orbit P x₀), f x := by
  refine Finset.sum_bij (fun q _ ↦ Quotient.out q • x₀)
    (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Quotient.out q, rfl⟩⟩)
    (fun q₁ _ q₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · have hu : ((Quotient.out q₁)⁻¹ * Quotient.out q₂) • x₀ = x₀ := by
      rw [mul_smul, h.symm, inv_smul_smul]
    exact ((QuotientGroup.out_eq' q₁).symm.trans
      (QuotientGroup.eq.mpr ((hH _).mp hu))).trans (QuotientGroup.out_eq' q₂)
  · rcases (Finset.mem_filter.mp hx).2 with ⟨u, rfl⟩
    let q : P ⧸ H := QuotientGroup.mk u
    have hu : ((Quotient.out q)⁻¹ * u) • x₀ = x₀ :=
      (hH _).mpr (QuotientGroup.eq.mp (QuotientGroup.out_eq' q))
    rw [mul_smul] at hu
    exact ⟨q, Finset.mem_univ _, (congrArg (Quotient.out q • ·) hu).symm.trans (smul_inv_smul _ _)⟩

private lemma sum_eq_sum_orbit_quotient {P α R' : Type*} [Group P] [MulAction P α]
    [Fintype α] [Fintype (orbitRel.Quotient P α)]
    [∀ o : orbitRel.Quotient P α, DecidablePred (· ∈ orbit P o.out)] [AddCommMonoid R']
    (f : α → R') :
    ∑ x : α, f x =
      ∑ o : orbitRel.Quotient P α, ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ orbit P o.out), f x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (orbitRel P α)) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr (by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ Quotient.exact (hx.trans (Quotient.out_eq o).symm),
      fun hx ↦ (Quotient.sound (hx : orbitRel P _ x o.out)).trans (Quotient.out_eq o)⟩)
    fun _ _ ↦ rfl

private structure MackeyPair (Q K : Subgroup G) where
  fst : (⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤
  snd : (⊤ : Subgroup G) ⧸ K.subgroupOf ⊤

private lemma mackeyPair_ext {Q K : Subgroup G} {x y : MackeyPair Q K}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by cases x; cases y; congr

private instance instFiniteMackeyPair [Finite G] (Q K : Subgroup G) : Finite (MackeyPair Q K) :=
  Finite.of_equiv _ (⟨fun pk ↦ ⟨pk.1, pk.2⟩, fun p ↦ (p.fst, p.snd), fun ⟨_, _⟩ ↦ rfl,
    fun ⟨_, _⟩ ↦ rfl⟩ :
    ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) × ((⊤ : Subgroup G) ⧸ K.subgroupOf ⊤) ≃ MackeyPair Q K)

private instance instMulActionMackeyPair (Q K : Subgroup G) : MulAction G (MackeyPair Q K) where
  smul g p := ⟨(⟨g, trivial⟩ : (⊤ : Subgroup G)) • p.fst,
    (⟨g, trivial⟩ : (⊤ : Subgroup G)) • p.snd⟩
  one_smul p := mackeyPair_ext (one_smul (⊤ : Subgroup G) p.fst) (one_smul (⊤ : Subgroup G) p.snd)
  mul_smul g₁ g₂ p := mackeyPair_ext
    (mul_smul (⟨g₁, trivial⟩ : (⊤ : Subgroup G)) (⟨g₂, trivial⟩ : (⊤ : Subgroup G)) p.fst)
    (mul_smul (⟨g₁, trivial⟩ : (⊤ : Subgroup G)) (⟨g₂, trivial⟩ : (⊤ : Subgroup G)) p.snd)

private lemma smul_quotientOut_top {Q : Subgroup G} (a : fixedPointsSubmodule R A Q)
    (g : G) (q : (⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) :
    g • (((Quotient.out q : (⊤ : Subgroup G)) : G) • a.1) =
      ((Quotient.out ((⟨g, trivial⟩ : (⊤ : Subgroup G)) • q) : (⊤ : Subgroup G)) : G) • a.1 := by
  rw [← mul_smul]
  refine smul_eq_quotientOut_smul_of_mk_eq a
    (x := (⟨g, trivial⟩ : (⊤ : Subgroup G)) * Quotient.out q)
    (q := (⟨g, trivial⟩ : (⊤ : Subgroup G)) • q) ?_
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  exact (MulAction.Quotient.smul_mk (Q.subgroupOf ⊤) (⟨g, trivial⟩ : (⊤ : Subgroup G))
    (Quotient.out q)).symm

/-- **Mackey formula for relative traces**: $\mathrm{Tr}_Q^G(a) \cdot \mathrm{Tr}_K^G(b) \in
\sum_{g \in G} \mathrm{Tr}_{Q \cap gKg^{-1}}^G(A^{Q \cap gKg^{-1}})$. -/
theorem subgroupRelativeTraceMap_mul_subgroupRelativeTraceMap_mem_iSup [Finite G]
    (Q K : Subgroup G) (a : fixedPointsSubmodule R A Q) (b : fixedPointsSubmodule R A K) :
    have : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
    have : Fintype ((⊤ : Subgroup G) ⧸ K.subgroupOf ⊤) := Fintype.ofFinite _
    (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G)).symm
        (subgroupRelativeTraceMap R A (⊤ : Subgroup G) Q a) *
      (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G)).symm
        (subgroupRelativeTraceMap R A (⊤ : Subgroup G) K b) ∈
      ⨆ g : G,
        have : Fintype ((⊤ : Subgroup G) ⧸ (Q ⊓ MulAut.conj g • K).subgroupOf ⊤) :=
          Fintype.ofFinite _
        relativeTraceIdeal R A (⊤ : Subgroup G) (Q ⊓ MulAut.conj g • K) le_top := by
  classical
  dsimp only
  let : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
  let : Fintype ((⊤ : Subgroup G) ⧸ K.subgroupOf ⊤) := Fintype.ofFinite _
  let f : MackeyPair Q K → A := fun p ↦
    ((Quotient.out p.fst : (⊤ : Subgroup G)) : G) • a.1 *
      ((Quotient.out p.snd : (⊤ : Subgroup G)) : G) • b.1
  have hf_smul (g : G) (p : MackeyPair Q K) : g • f p = f (g • p) := by
    change g • (_ * _) = _; rw [smul_mul', smul_quotientOut_top a, smul_quotientOut_top b]; rfl
  let : Fintype (MackeyPair Q K) := Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient G (MackeyPair Q K)) := Fintype.ofFinite _
  let eProd : ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) × ((⊤ : Subgroup G) ⧸ K.subgroupOf ⊤) ≃
      MackeyPair Q K :=
    ⟨fun pk ↦ ⟨pk.1, pk.2⟩, fun p ↦ (p.fst, p.snd), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let pOrb (o : orbitRel.Quotient G (MackeyPair Q K)) : MackeyPair Q K :=
    (((Quotient.out o.out.fst : (⊤ : Subgroup G)) : G)⁻¹) • o.out
  let gOrb (o : orbitRel.Quotient G (MackeyPair Q K)) : G :=
    ((Quotient.out (pOrb o).snd : (⊤ : Subgroup G)) : G)
  have hpOrb_fst (o : orbitRel.Quotient G (MackeyPair Q K)) :
      (pOrb o).fst = QuotientGroup.mk (1 : (⊤ : Subgroup G)) := by
    let g₁ : (⊤ : Subgroup G) := Quotient.out o.out.fst
    change g₁⁻¹ • o.out.fst = QuotientGroup.mk (1 : (⊤ : Subgroup G))
    conv_lhs => arg 2; rw [← QuotientGroup.out_eq' o.out.fst]
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
  have hstab_eq (o : orbitRel.Quotient G (MackeyPair Q K)) :
      stabilizer G (pOrb o) = Q ⊓ MulAut.conj (gOrb o) • K := by
    ext u
    rw [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_stabilizer_iff,
      show u • pOrb o = pOrb o ↔ (u • pOrb o).fst = (pOrb o).fst ∧ (u • pOrb o).snd = (pOrb o).snd
        from ⟨fun h ↦ ⟨congrArg MackeyPair.fst h, congrArg MackeyPair.snd h⟩,
          fun ⟨h₁, h₂⟩ ↦ mackeyPair_ext h₁ h₂⟩]
    refine and_congr ?_ ?_
    · change (⟨u, trivial⟩ : (⊤ : Subgroup G)) • (pOrb o).fst = (pOrb o).fst ↔ u ∈ Q
      rw [hpOrb_fst o, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]; simp
    · change (⟨u, trivial⟩ : (⊤ : Subgroup G)) • (pOrb o).snd = (pOrb o).snd ↔ _
      conv_lhs => rw [← QuotientGroup.out_eq' (pOrb o).snd]
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have h1 : (((⟨u, trivial⟩ * Quotient.out (pOrb o).snd : (⊤ : Subgroup G))⁻¹ *
            Quotient.out (pOrb o).snd : (⊤ : Subgroup G)) : G) = ((gOrb o)⁻¹ * u * gOrb o)⁻¹ := by
        change (u * gOrb o)⁻¹ * gOrb o = ((gOrb o)⁻¹ * u * gOrb o)⁻¹; group
      change (((⟨u, trivial⟩ * Quotient.out (pOrb o).snd : (⊤ : Subgroup G))⁻¹ *
          Quotient.out (pOrb o).snd : (⊤ : Subgroup G)) : G) ∈ K ↔ _
      rw [h1, Subgroup.inv_mem_iff]; simp [gOrb, MulAut.inv_def]
  let orbTerm (o : orbitRel.Quotient G (MackeyPair Q K)) :
      FixedPoints.subalgebra R A (⊤ : Subgroup G) :=
    let H := Q ⊓ MulAut.conj (gOrb o) • K
    let : Fintype ((⊤ : Subgroup G) ⧸ H.subgroupOf ⊤) := Fintype.ofFinite _
    (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G)).symm
      (subgroupRelativeTraceMap R A (⊤ : Subgroup G) H ⟨f (pOrb o), fun u ↦ by
        rw [hf_smul,
          mem_stabilizer_iff.mp ((hstab_eq o).symm ▸ u.2 : u.1 ∈ stabilizer G (pOrb o))]⟩)
  have horbTerm_val (o : orbitRel.Quotient G (MackeyPair Q K)) :
      (orbTerm o : A) = ∑ p ∈ Finset.univ.filter (fun p ↦ p ∈ orbit G o.out), f p := by
    let H := Q ⊓ MulAut.conj (gOrb o) • K
    let : Fintype ((⊤ : Subgroup G) ⧸ H.subgroupOf ⊤) := Fintype.ofFinite _
    let : MulAction (⊤ : Subgroup G) (MackeyPair Q K) :=
      { smul := fun u p ↦ (u : G) • p, one_smul := fun p ↦ one_smul G p,
        mul_smul := fun u₁ u₂ p ↦ mul_smul (u₁ : G) (u₂ : G) p }
    change (subgroupRelativeTraceMap R A (⊤ : Subgroup G) H _ : A) = _
    rw [subgroupRelativeTraceMap_coe_apply]; simp_rw [hf_smul]
    have hs := sum_quotientOut_smul_eq_sum_orbit (P := (⊤ : Subgroup G)) (pOrb o) (H.subgroupOf ⊤)
      (fun u ↦ by
        change (u : G) • pOrb o = pOrb o ↔ (u : G) ∈ H
        rw [← mem_stabilizer_iff, hstab_eq o]) f
    refine hs.trans (Finset.sum_congr (by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have horb : orbit G (pOrb o) = orbit G o.out := orbit_eq_iff.mpr ⟨_, rfl⟩
      exact ⟨fun ⟨u, hu⟩ ↦ horb ▸ ⟨u.1, hu⟩, fun hp ↦ by
        rcases horb.symm ▸ hp with ⟨g, rfl⟩; exact ⟨⟨g, trivial⟩, rfl⟩⟩) fun _ _ ↦ rfl)
  have heq : (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G)).symm
        (subgroupRelativeTraceMap R A (⊤ : Subgroup G) Q a) *
      (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G)).symm
        (subgroupRelativeTraceMap R A (⊤ : Subgroup G) K b) = ∑ o, orbTerm o := by
    refine Subtype.ext ?_
    change _ = (FixedPoints.subalgebra R A (⊤ : Subgroup G)).val (∑ o, orbTerm o)
    rw [Subalgebra.coe_mul, map_sum (Subalgebra.val (FixedPoints.subalgebra R A (⊤ : Subgroup G)))]
    change (subgroupRelativeTraceMap R A (⊤ : Subgroup G) Q a : A) *
        (subgroupRelativeTraceMap R A (⊤ : Subgroup G) K b : A) = _
    have hprod := Fintype.sum_equiv eProd (fun x ↦ f (eProd x)) f (fun _ ↦ rfl)
    rw [subgroupRelativeTraceMap_coe_apply, subgroupRelativeTraceMap_coe_apply, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    change (∑ x, f (eProd x)) = _
    rw [hprod, sum_eq_sum_orbit_quotient (P := G)]
    exact Finset.sum_congr rfl fun o _ ↦ (horbTerm_val o).symm
  rw [heq]
  refine (⨆ g : G,
      have : Fintype ((⊤ : Subgroup G) ⧸ (Q ⊓ MulAut.conj g • K).subgroupOf ⊤) :=
        Fintype.ofFinite _;
      relativeTraceIdeal R A (⊤ : Subgroup G) (Q ⊓ MulAut.conj g • K) le_top).sum_mem
    fun o _ ↦ Submodule.mem_iSup_of_mem (gOrb o) ?_
  let : Fintype ((⊤ : Subgroup G) ⧸ (Q ⊓ MulAut.conj (gOrb o) • K).subgroupOf ⊤) :=
    Fintype.ofFinite _
  exact (mem_relativeTraceIdeal_iff le_top (orbTerm o)).mpr ⟨_, by
    change (subgroupRelativeTraceMap R A (⊤ : Subgroup G)
      (Q ⊓ MulAut.conj (gOrb o) • K) _ : A) = (orbTerm o : A); congr!⟩

/-- **Mackey trace product ideal inclusion**: $\mathrm{Tr}_Q^G(A^Q) \cdot \mathrm{Tr}_K^G(A^K)
\le \sum_{g \in G} \mathrm{Tr}_{Q \cap gKg^{-1}}^G(A^{Q \cap gKg^{-1}})$. -/
theorem relativeTraceIdeal_mul_le [Finite G] (Q K : Subgroup G) :
    have : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
    have : Fintype ((⊤ : Subgroup G) ⧸ K.subgroupOf ⊤) := Fintype.ofFinite _
    relativeTraceIdeal R A (⊤ : Subgroup G) Q le_top *
        relativeTraceIdeal R A (⊤ : Subgroup G) K le_top ≤
      ⨆ g : G,
        have : Fintype ((⊤ : Subgroup G) ⧸ (Q ⊓ MulAut.conj g • K).subgroupOf ⊤) :=
          Fintype.ofFinite _
        relativeTraceIdeal R A (⊤ : Subgroup G) (Q ⊓ MulAut.conj g • K) le_top := by
  dsimp only
  let : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
  let : Fintype ((⊤ : Subgroup G) ⧸ K.subgroupOf ⊤) := Fintype.ofFinite _
  refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
  rcases (mem_relativeTraceIdeal_iff le_top x).mp hx with ⟨a, ha⟩
  rcases (mem_relativeTraceIdeal_iff le_top y).mp hy with ⟨b, hb⟩
  rw [show x = (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G)).symm
      (subgroupRelativeTraceMap R A (⊤ : Subgroup G) Q a) from Subtype.ext ha.symm,
    show y = (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G)).symm
      (subgroupRelativeTraceMap R A (⊤ : Subgroup G) K b) from Subtype.ext hb.symm]
  exact subgroupRelativeTraceMap_mul_subgroupRelativeTraceMap_mem_iSup Q K a b

end MackeyTraceProduct

end BrauerAlgebras

end MulAction

namespace IsIdempotentElem

/-- **Rosenberg's lemma (binary case)**: if $e \in S$ has a local corner ring $eSe$ and
$e \in I \sqcup J$ for two-sided ideals $I, J \trianglelefteq S$, then $e \in I \lor e \in J$. -/
theorem mem_of_mem_sup_ideal {S : Type*} [Ring S] {e : S} (he : IsIdempotentElem e)
    [IsLocalRing he.Corner] {I J : Ideal S} [I.IsTwoSided] [J.IsTwoSided] (heIJ : e ∈ I ⊔ J) :
    e ∈ I ∨ e ∈ J := by
  rcases Submodule.mem_sup.mp heIJ with ⟨a, ha, b, hb, hab⟩
  have hsum : he.compress a + he.compress b = 1 := Subtype.ext <| by
    rw [Corner.val_add, val_compress, val_compress, Corner.val_one]
    calc e * a * e + e * b * e = e * (a + b) * e := by rw [← add_mul, ← mul_add]
      _ = e := by rw [hab, he.eq, he.eq]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (he.compress a) with ⟨u, hu⟩ | ⟨u, hu⟩
  · left; have h1 := congrArg Subtype.val (Units.mul_inv u)
    rw [Corner.val_mul, Corner.val_one, hu, val_compress] at h1
    exact h1 ▸ Ideal.IsTwoSided.mul_mem_of_left _ (Ideal.IsTwoSided.mul_mem_of_left e
      (I.mul_mem_left e ha))
  · right; rw [sub_eq_of_eq_add' hsum.symm] at hu
    have h1 := congrArg Subtype.val (Units.mul_inv u)
    rw [Corner.val_mul, Corner.val_one, hu, val_compress] at h1
    exact h1 ▸ Ideal.IsTwoSided.mul_mem_of_left _ (Ideal.IsTwoSided.mul_mem_of_left e
      (J.mul_mem_left e hb))

/-- **Rosenberg's lemma (Finset-indexed)**: if $e$ has local corner ring $eSe$ and
$e \in \sum_{i \in s} I_i$ for two-sided ideals $I_i \trianglelefteq S$, then $\exists i \in s,\,
e \in I_i$. -/
theorem mem_of_mem_biSup_ideal {S : Type*} [Ring S] {e : S} (he : IsIdempotentElem e)
    [IsLocalRing he.Corner] {ι : Type*} (s : Finset ι) (I : ι → Ideal S)
    (hI : ∀ i ∈ s, (I i).IsTwoSided) (heI : e ∈ ⨆ i ∈ s, I i) :
    ∃ i ∈ s, e ∈ I i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso; have h0 : e = 0 := by simpa using heI
    exact (one_ne_zero : (1 : he.Corner) ≠ 0)
      (Subtype.ext (by rw [Corner.val_one, Corner.val_zero, h0]))
  | insert a s ha ih =>
    let : (I a).IsTwoSided := hI a (Finset.mem_insert_self a s)
    let : (⨆ i ∈ s, I i).IsTwoSided := MulAction.ideal_isTwoSided_iSup _ fun i ↦
      MulAction.ideal_isTwoSided_iSup _ fun hi ↦ hI i (Finset.mem_insert_of_mem hi)
    rw [show (⨆ i ∈ insert a s, I i) = I a ⊔ ⨆ i ∈ s, I i by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]] at heI
    rcases he.mem_of_mem_sup_ideal heI with hea | hes
    · exact ⟨a, Finset.mem_insert_self a s, hea⟩
    · obtain ⟨i, his, hei⟩ := ih (fun i hi ↦ hI i (Finset.mem_insert_of_mem hi)) hes
      exact ⟨i, Finset.mem_insert_of_mem his, hei⟩

/-- **Rosenberg's lemma (finite-indexed)**: if $e$ has local corner ring $eSe$ and
$e \in \sum_i I_i$ for a finite family of two-sided ideals $I_i \trianglelefteq S$, then
$\exists i,\, e \in I_i$. -/
theorem mem_of_mem_iSup_ideal {S : Type*} [Ring S] {e : S} (he : IsIdempotentElem e)
    [IsLocalRing he.Corner] {ι : Type*} [Finite ι] (I : ι → Ideal S)
    (hI : ∀ i, (I i).IsTwoSided) (heI : e ∈ ⨆ i, I i) :
    ∃ i, e ∈ I i := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i, _, hei⟩ := he.mem_of_mem_biSup_ideal Finset.univ I (fun i _ ↦ hI i)
    (by simpa using heI)
  exact ⟨i, hei⟩

end IsIdempotentElem

namespace MulAction

section Witnesses

open scoped MulAction.BrauerAlg

private abbrev S3 := Equiv.Perm (Fin 3)

private abbrev A3 := alternatingGroup (Fin 3)

private lemma isPGroup_alternatingGroup_fin_three : IsPGroup 3 (alternatingGroup (Fin 3)) :=
  IsPGroup.of_card (n := 1) (by rw [nat_card_alternatingGroup, Nat.card_fin]; rfl)

/-- Positive witness: $(\mathbb{F}_3[\mathfrak{S}_3])(A_3)$ is nontrivial. -/
theorem nontrivial_intrinsicBrauerAlgebra_perm_fin_three :
    Nontrivial (IntrinsicBrauerAlgebra (ZMod 3) (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3)))
      (alternatingGroup (Fin 3))) := by
  let φ := brauerAlgebraEquivMonoidAlgebra (ZMod 3) S3 A3
    Nat.prime_three isPGroup_alternatingGroup_fin_three (by decide)
  exact ⟨⟨1, 0, fun h ↦ by have h1 := congrArg (fun z ↦ (φ z).coeff 1) h; simp at h1⟩⟩

/-- Positive witness: $1 \in (\mathbb{F}_3[\mathfrak{S}_3])^{A_3}$ remains nonzero in
$(\mathbb{F}_3[\mathfrak{S}_3])(A_3)$. -/
theorem brauerAlgebraMk_one_ne_zero_perm_fin_three :
    brauerAlgebraMk (ZMod 3) (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3)))
      (alternatingGroup (Fin 3)) 1 ≠ 0 := by
  have := nontrivial_intrinsicBrauerAlgebra_perm_fin_three; rw [map_one]; exact one_ne_zero

/-- Negative witness: $1 \in (\mathbb{F}_3[\mathfrak{S}_3])^{\mathfrak{S}_3}$ is not a relative
trace from $\bot$. -/
theorem one_not_mem_relativeTraceIdeal_bot_perm_fin_three :
    have : Fintype ((⊤ : Subgroup (Equiv.Perm (Fin 3))) ⧸
        (⊥ : Subgroup (Equiv.Perm (Fin 3))).subgroupOf ⊤) := Fintype.ofFinite _
    (1 : FixedPoints.subalgebra (ZMod 3) (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3)))
      (⊤ : Subgroup (Equiv.Perm (Fin 3)))) ∉
      relativeTraceIdeal (ZMod 3) (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3)))
        (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊥ bot_le := by
  dsimp only; intro h
  let : Fintype ((⊤ : Subgroup S3) ⧸ (⊥ : Subgroup S3).subgroupOf ⊤) := Fintype.ofFinite _
  rcases (mem_relativeTraceIdeal_iff bot_le _).mp (by convert h) with ⟨a, ha⟩
  have h1 := congrArg (fun z : MonoidAlgebra (ZMod 3) S3 ↦ z.coeff 1) ha
  rw [subgroupRelativeTraceMap_coe_apply, MonoidAlgebra.coeff_sum, finsupp_sum_apply_eq] at h1
  have hc : ∀ q : (⊤ : Subgroup S3) ⧸ (⊥ : Subgroup S3).subgroupOf ⊤,
      (((Quotient.out q : (⊤ : Subgroup S3)) : S3) • a.1).coeff 1 = a.1.coeff 1 := fun q ↦ by
    rw [monoidAlgebraConjAction_coeff_smul, mul_one, inv_mul_cancel]
  simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card ((⊤ : Subgroup S3) ⧸ (⊥ : Subgroup S3).subgroupOf ⊤) = 6 from by
      rw [← Nat.card_eq_fintype_card, show ((⊥ : Subgroup S3).subgroupOf ⊤) = ⊥ from by
          ext ⟨_, _⟩; simp, Nat.card_congr QuotientGroup.quotientBot.toEquiv, Subgroup.card_top,
        Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl,
    show ((6 : ℕ) : ZMod 3) = 0 from by decide, zero_mul] at h1
  exact (by decide : (0 : ZMod 3) ≠ 1) (h1.trans (by simp [MonoidAlgebra.one_def]))

/-- Negative witness: $1 \in \mathbb{F}_2 \times \mathbb{F}_2$ does not have a local corner
ring. -/
theorem not_isLocalRing_one_corner_zmod_two_prod :
    ¬ IsLocalRing (IsIdempotentElem.one (M := ZMod 2 × ZMod 2)).Corner := by
  intro hloc
  let x : (IsIdempotentElem.one (M := ZMod 2 × ZMod 2)).Corner :=
    IsIdempotentElem.one.compress ((1 : ZMod 2), (0 : ZMod 2))
  rcases @IsLocalRing.isUnit_or_isUnit_one_sub_self _ _ hloc x with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hmul := congrArg (fun z : (IsIdempotentElem.one (M := ZMod 2 × ZMod 2)).Corner ↦ z.1.2)
      (Units.mul_inv u)
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one, hu] at hmul
    simp [x, IsIdempotentElem.val_compress] at hmul
  · have hmul := congrArg (fun z : (IsIdempotentElem.one (M := ZMod 2 × ZMod 2)).Corner ↦ z.1.1)
      (Units.mul_inv u)
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one, hu,
      IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_one] at hmul
    simp [x, IsIdempotentElem.val_compress] at hmul

/-- Negative witness: Rosenberg's lemma fails when the idempotent corner ring is non-local. -/
theorem exists_twoSided_ideal_sup_counterexample_zmod_two_prod :
    ∃ I J : Ideal (ZMod 2 × ZMod 2),
      I.IsTwoSided ∧ J.IsTwoSided ∧ (1 : ZMod 2 × ZMod 2) ∈ I ⊔ J ∧
        (1 : ZMod 2 × ZMod 2) ∉ I ∧ (1 : ZMod 2 × ZMod 2) ∉ J := by
  refine ⟨Ideal.span {((1 : ZMod 2), (0 : ZMod 2))}, Ideal.span {((0 : ZMod 2), (1 : ZMod 2))},
    inferInstance, inferInstance, Submodule.mem_sup.mpr ⟨(1, 0), Ideal.subset_span rfl, (0, 1),
      Ideal.subset_span rfl, by ext <;> simp⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Ideal.mem_span_singleton.mp h with ⟨r, hr⟩; have h2 := congrArg Prod.snd hr; simp at h2
  · rcases Ideal.mem_span_singleton.mp h with ⟨r, hr⟩; have h1 := congrArg Prod.fst hr; simp at h1

end Witnesses

end MulAction
