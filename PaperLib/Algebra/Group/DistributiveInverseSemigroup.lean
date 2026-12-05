module

public import PaperLib.Algebra.Group.InverseSemigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.Ideal

/-!
# Distributive Inverse Semigroups, Pseudogroup Homomorphisms, and Ideal Completions

This module develops source and target idempotents, zero and binary meets, and infinite
distributivity in abstract pseudogroups; introduces distributive inverse semigroups together with
homomorphisms of pseudogroups and distributive inverse semigroups; constructs the zero-augmented
group pseudogroup $G^0$; and establishes the compatible-ideal completion $\mathbf{I}(A)$ of a
distributive inverse semigroup $A$, embedding $A$ via principal ideals and identifying the frame
of idempotent ideals $E(\mathbf{I}(A))$ with the lattice of order ideals $\mathrm{Idl}(E(A))$.

## Main declarations

- `InverseSemigroup.src`, `InverseSemigroup.tgt`,
  `InverseSemigroup.star_mul_eq_star_mul_self_of_eq`,
  `InverseSemigroup.mul_star_eq_mul_star_self_of_eq`, `Pseudogroup.srcIdem`, `Pseudogroup.tgtIdem`:
  source ($s^* s$) and target ($s s^*$) idempotents and natural partial order identities.
- `Pseudogroup.instZero`, `Pseudogroup.instSemilatticeInf`, `Pseudogroup.mul_inf`,
  `Pseudogroup.inf_mul`, `Pseudogroup.inf_sSup_of_isCompatibleSet`,
  `Pseudogroup.sSup_inf_of_isCompatibleSet`, `Pseudogroup.src_sSup_of_isCompatibleSet`,
  `Pseudogroup.tgt_sSup_of_isCompatibleSet`, `Pseudogroup.coe_inf_idempotents_eq_inf`: zero,
  binary meets, and infinite distributivity in pseudogroups.
- `DistInvSemigroup`, `Pseudogroup.toDistInvSemigroup`, `PseudogroupHom`,
  `PseudogroupHom.restrictIdempotents`, `PseudogroupHom.toDistInvSemigroupHom`,
  `DistInvSemigroupHom`: distributive inverse semigroups and structure-preserving maps.
- `Pseudogroup.instPseudogroupWithZero`: zero-augmented group pseudogroup structure on
  `WithZero G`.
- `DistInvIdeal`, `DistInvIdeal.instPseudogroup`, `DistInvIdeal.principalHom`,
  `DistInvIdeal.principalHom_injective`, `DistInvIdeal.idempotentsOrderIsoIdeal`: ideal
  completion of a distributive inverse semigroup, principal ideal embedding, and idempotent-ideal
  order isomorphism.
-/

@[expose] public section

namespace InverseSemigroup

section Basic
variable {S : Type*} [InverseSemigroup S]

/-- The source (domain) idempotent $a^* a \in E(S)$ of an element $a$ in an inverse semigroup. -/
def src (a : S) : S := star a * a

/-- The target (range) idempotent $a a^* \in E(S)$ of an element $a$ in an inverse semigroup. -/
def tgt (a : S) : S := a * star a

/-- Definitional formula for `InverseSemigroup.src`. -/
theorem src_def (a : S) : src a = star a * a := rfl

/-- Definitional formula for `InverseSemigroup.tgt`. -/
theorem tgt_def (a : S) : tgt a = a * star a := rfl

theorem src_mem_idempotents (a : S) : src a ∈ idempotents S :=
  star_mul_self_mem_idempotents a

theorem tgt_mem_idempotents (a : S) : tgt a ∈ idempotents S :=
  mul_star_self_mem_idempotents a

@[simp] theorem src_star (a : S) : src (star a) = tgt a := by rw [src_def, tgt_def, star_star]

@[simp] theorem tgt_star (a : S) : tgt (star a) = src a := by rw [tgt_def, src_def, star_star]

@[simp] theorem mul_src (a : S) : a * src a = a := by
  rw [src_def, ← mul_assoc, InverseSemigroup.mul_star_mul_self]

@[simp] theorem tgt_mul (a : S) : tgt a * a = a := by
  rw [tgt_def, InverseSemigroup.mul_star_mul_self]

/-- If $a = b a^* a$ in an inverse semigroup, then $b^* a = a^* a$. -/
theorem star_mul_eq_star_mul_self_of_eq {a b : S} (h : a = b * star a * a) :
    star b * a = star a * a := by
  have hstar : star a = star a * a * star b := by
    simpa only [star_mul, star_star, mul_assoc] using congrArg star h
  have hba : star b * a = (star b * b) * (star a * a) := by
    calc star b * a = star b * (b * star a * a) := by conv_lhs => rw [h]
      _ = (star b * b) * (star a * a) := by simp only [mul_assoc]
  calc star b * a = (star b * b) * ((star a * a) * (star a * a)) := by
        rw [hba, mem_idempotents_iff.mp (star_mul_self_mem_idempotents a)]
    _ = ((star b * b) * (star a * a)) * (star a * a) := by simp only [mul_assoc]
    _ = (star a * a) * ((star b * b) * (star a * a)) :=
        InverseSemigroup.comm_of_idempotent
          (mul_mem_idempotents (star_mul_self_mem_idempotents b) (star_mul_self_mem_idempotents a))
          (star_mul_self_mem_idempotents a)
    _ = (star a * a * star b) * a := by rw [← hba]; simp only [mul_assoc]
    _ = star a * a := by rw [← hstar]

/-- If $a = b a^* a$ in an inverse semigroup, then $a b^* = a a^*$. -/
theorem mul_star_eq_mul_star_self_of_eq {a b : S} (h : a = b * star a * a) :
    a * star b = a * star a := by
  have hstar : star a = star a * a * star b := by
    simpa only [star_mul, star_star, mul_assoc] using congrArg star h
  calc a * star b = (a * star a * a) * star b := by rw [InverseSemigroup.mul_star_mul_self a]
    _ = a * (star a * a * star b) := by simp only [mul_assoc]
    _ = a * star a := by rw [← hstar]
end Basic

/-- If $a \le b$ in a pseudogroup, then $b^* a = a^* a$. -/
theorem star_mul_eq_star_mul_self_of_le {P : Type*} [Pseudogroup P] {a b : P} (hab : a ≤ b) :
    star b * a = star a * a :=
  star_mul_eq_star_mul_self_of_eq ((Pseudogroup.le_iff_eq_mul_star_self a b).mp hab)

/-- If $a \le b$ in a pseudogroup, then $a b^* = a a^*$. -/
theorem mul_star_eq_mul_star_self_of_le {P : Type*} [Pseudogroup P] {a b : P} (hab : a ≤ b) :
    a * star b = a * star a :=
  mul_star_eq_mul_star_self_of_eq ((Pseudogroup.le_iff_eq_mul_star_self a b).mp hab)

/-- Compatibility is downward closed in the natural partial order of a pseudogroup. -/
theorem AreCompatible.of_le {P : Type*} [Pseudogroup P] {x y s t : P}
    (hxs : x ≤ s) (hyt : y ≤ t) (hst : AreCompatible s t) : AreCompatible x y := by
  rw [Pseudogroup.le_iff_eq_mul_star_self, ← exists_mul_idempotent_iff] at hxs hyt
  rcases hxs with ⟨e, he, rfl⟩; rcases hyt with ⟨f, hf, rfl⟩
  have hxs' := Pseudogroup.mul_idempotent_le (x := s) he
  have hyt' := Pseudogroup.mul_idempotent_le (x := t) hf
  rw [Pseudogroup.le_iff_eq_mul_star_self, ← exists_idempotent_mul_iff] at hxs' hyt'
  rcases hxs' with ⟨g, hg, hge⟩; rcases hyt' with ⟨h, hh, hhf⟩
  refine ⟨?_, ?_⟩
  · have h1 : star (s * e) * (t * f) = e * (star s * t) * f := by
      simp only [star_mul, star_eq_self_of_mem_idempotents he, mul_assoc]
    exact h1 ▸ mul_mem_idempotents (mul_mem_idempotents he hst.1) hf
  · rw [hge, hhf]
    have h2 : (g * s) * star (h * t) = g * (s * star t) * h := by
      simp only [star_mul, star_eq_self_of_mem_idempotents hh, mul_assoc]
    exact h2 ▸ mul_mem_idempotents (mul_mem_idempotents hg hst.2) hh

end InverseSemigroup

namespace Pseudogroup

open InverseSemigroup

section SrcTgt
variable {P : Type*} [Pseudogroup P]

/-- The bundled source idempotent $a^* a \in E(P)$ of an element $a$ in a pseudogroup $P$. -/
def srcIdem (a : P) : idempotents P := ⟨src a, src_mem_idempotents a⟩

/-- The bundled target idempotent $a a^* \in E(P)$ of an element $a$ in a pseudogroup $P$. -/
def tgtIdem (a : P) : idempotents P := ⟨tgt a, tgt_mem_idempotents a⟩

@[simp] theorem coe_srcIdem (a : P) : (srcIdem a : P) = src a := rfl

@[simp] theorem coe_tgtIdem (a : P) : (tgtIdem a : P) = tgt a := rfl

/-- If $a \le b$ in a pseudogroup, then $b^* a = a^* a$. -/
theorem star_mul_eq_star_mul_self_of_le {a b : P} (hab : a ≤ b) : star b * a = star a * a :=
  InverseSemigroup.star_mul_eq_star_mul_self_of_le hab

/-- If $a \le b$ in a pseudogroup, then $a b^* = a a^*$. -/
theorem mul_star_eq_mul_star_self_of_le {a b : P} (hab : a ≤ b) : a * star b = a * star a :=
  InverseSemigroup.mul_star_eq_mul_star_self_of_le hab
end SrcTgt

/-- Every pseudogroup has a zero element $0_P = \bigsqcup \emptyset$. -/
instance instZero (P : Type*) [Pseudogroup P] : Zero P := ⟨sSup ∅⟩

/-- Definitional formula for `0` in a pseudogroup. -/
theorem zero_def {P : Type*} [Pseudogroup P] : (0 : P) = sSup ∅ := rfl

/-- Zero is the least element of a pseudogroup. -/
theorem bot_le {P : Type*} [Pseudogroup P] (a : P) : (0 : P) ≤ a :=
  sSup_le_of_isCompatibleSet isCompatibleSet_empty (fun _ h ↦ False.elim h)

/-- Every pseudogroup is an `OrderBot` with `⊥ = 0`. -/
instance instOrderBot (P : Type*) [Pseudogroup P] : OrderBot P where
  bot := 0; bot_le := bot_le

/-- Every pseudogroup is a meet-semilattice with $a \sqcap b = \bigsqcup \{c \mid c \le a, b\}$. -/
noncomputable instance instSemilatticeInf (P : Type*) [inst : Pseudogroup P] :
    SemilatticeInf P :=
  { toPartialOrder := inst.toPartialOrder
    inf := fun a b ↦ sSup {c : P | c ≤ a ∧ c ≤ b}
    inf_le_left := fun a b ↦ sSup_le_of_isCompatibleSet (X := {c : P | c ≤ a ∧ c ≤ b})
      (fun _ (h₁ : _ ≤ a ∧ _ ≤ b) _ (h₂ : _ ≤ a ∧ _ ≤ b) ↦ areCompatible_of_le_of_le h₁.1 h₂.1)
      (fun _ (h : _ ≤ a ∧ _ ≤ b) ↦ h.1)
    inf_le_right := fun a b ↦ sSup_le_of_isCompatibleSet (X := {c : P | c ≤ a ∧ c ≤ b})
      (fun _ (h₁ : _ ≤ a ∧ _ ≤ b) _ (h₂ : _ ≤ a ∧ _ ≤ b) ↦ areCompatible_of_le_of_le h₁.1 h₂.1)
      (fun _ (h : _ ≤ a ∧ _ ≤ b) ↦ h.2)
    le_inf := fun a b c ha hb ↦ le_sSup_of_isCompatibleSet (X := {d : P | d ≤ b ∧ d ≤ c})
      (fun _ (h₁ : _ ≤ b ∧ _ ≤ c) _ (h₂ : _ ≤ b ∧ _ ≤ c) ↦ areCompatible_of_le_of_le h₁.1 h₂.1)
      (⟨ha, hb⟩ : a ∈ {d : P | d ≤ b ∧ d ≤ c}) }

section MeetDistrib
variable {P : Type*} [Pseudogroup P]

theorem zero_mem_idempotents : (0 : P) ∈ idempotents P :=
  sSup_mem_idempotents (Set.empty_subset _)

@[simp] theorem zero_mul (a : P) : (0 : P) * a = 0 := by
  change sSup (∅ : Set P) * a = sSup ∅
  rw [sSup_mul_of_isCompatibleSet isCompatibleSet_empty a, Set.image_empty]

@[simp] theorem mul_zero (a : P) : a * (0 : P) = 0 := by
  change a * sSup (∅ : Set P) = sSup ∅
  rw [mul_sSup_of_isCompatibleSet a isCompatibleSet_empty, Set.image_empty]

@[simp] theorem star_zero : star (0 : P) = 0 := by
  change star (sSup (∅ : Set P)) = sSup ∅
  rw [star_sSup_of_isCompatibleSet isCompatibleSet_empty, Set.image_empty]

/-- Definitional formula for binary meet in a pseudogroup. -/
theorem inf_def (a b : P) : a ⊓ b = sSup {c : P | c ≤ a ∧ c ≤ b} := rfl

@[simp] theorem star_inf (a b : P) : star (a ⊓ b) = star a ⊓ star b := by
  refine le_antisymm (le_inf (star_mono inf_le_left) (star_mono inf_le_right)) ?_
  have h1 : star (star a ⊓ star b) ≤ a := by
    have h := star_mono (inf_le_left : star a ⊓ star b ≤ star a); rwa [star_star] at h
  have h2 : star (star a ⊓ star b) ≤ b := by
    have h := star_mono (inf_le_right : star a ⊓ star b ≤ star b); rwa [star_star] at h
  have h3 : star (star (star a ⊓ star b)) ≤ star (a ⊓ b) := star_mono (le_inf h1 h2)
  rwa [star_star] at h3

/-- Left multiplication distributes over binary meets in a pseudogroup. -/
theorem mul_inf (c a b : P) : c * (a ⊓ b) = (c * a) ⊓ (c * b) := by
  refine le_antisymm (le_inf (mul_le_mul le_rfl inf_le_left) (mul_le_mul le_rfl inf_le_right)) ?_
  set d := (c * a) ⊓ (c * b)
  have hda : d ≤ c * a := inf_le_left
  have hcd : star c * d ≤ a ⊓ b :=
    le_inf ((mul_le_mul le_rfl hda).trans ((mul_assoc (star c) c a).symm.trans_le
        (idempotent_mul_le (star_mul_self_mem_idempotents c))))
      ((mul_le_mul le_rfl inf_le_right).trans ((mul_assoc (star c) c b).symm.trans_le
        (idempotent_mul_le (star_mul_self_mem_idempotents c))))
  have hd_eq : d = (c * a) * star d * d := (Pseudogroup.le_iff_eq_mul_star_self d (c * a)).mp hda
  have hrecover : c * (star c * d) = d := by
    calc c * (star c * d) = c * (star c * ((c * a) * star d * d)) := by conv_lhs => rw [hd_eq]
      _ = (c * star c * c) * (a * star d * d) := by simp only [mul_assoc]
      _ = c * (a * star d * d) := by rw [InverseSemigroup.mul_star_mul_self c]
      _ = (c * a) * star d * d := by simp only [mul_assoc]
      _ = d := hd_eq.symm
  exact hrecover.symm.trans_le (mul_le_mul le_rfl hcd)

/-- Right multiplication distributes over binary meets in a pseudogroup. -/
theorem inf_mul (a b c : P) : (a ⊓ b) * c = (a * c) ⊓ (b * c) := by
  have h := mul_inf (star c) (star a) (star b)
  rw [← star_inf, ← star_mul, ← star_mul, ← star_mul, ← star_inf] at h
  simpa only [star_star] using congrArg star h

/-- Left binary meet distributes over joins of compatible subsets in a pseudogroup. -/
theorem inf_sSup_of_isCompatibleSet (a : P) {S : Set P} (hS : IsCompatibleSet S) :
    a ⊓ sSup S = sSup ((a ⊓ ·) '' S) := by
  have hSc : IsCompatibleSet ((a ⊓ ·) '' S) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩; exact (hS hs ht).of_le inf_le_right inf_le_right
  refine le_antisymm ?_ (sSup_le_of_isCompatibleSet hSc (by
    rintro _ ⟨s, hs, rfl⟩
    exact le_inf inf_le_left (inf_le_right.trans (le_sSup_of_isCompatibleSet hS hs))))
  set d := a ⊓ sSup S
  have hd_eq : d = sSup S * (star d * d) := by
    rw [← mul_assoc]; exact (Pseudogroup.le_iff_eq_mul_star_self d (sSup S)).mp inf_le_right
  rw [hd_eq, sSup_mul_of_isCompatibleSet hS (star d * d)]
  refine sSup_le_of_isCompatibleSet (isCompatibleSet_image_mul_right hS (star d * d)) ?_
  rintro _ ⟨s, hs, rfl⟩
  have h1 : s * (star d * d) ≤ s := mul_idempotent_le (star_mul_self_mem_idempotents d)
  have h2 : s * (star d * d) ≤ a :=
    (mul_le_mul (le_sSup_of_isCompatibleSet hS hs) le_rfl).trans (hd_eq.symm.trans_le inf_le_left)
  exact (le_inf h2 h1).trans (le_sSup_of_isCompatibleSet hSc ⟨s, hs, rfl⟩)

/-- Right binary meet distributes over joins of compatible subsets in a pseudogroup. -/
theorem sSup_inf_of_isCompatibleSet {S : Set P} (hS : IsCompatibleSet S) (a : P) :
    sSup S ⊓ a = sSup ((· ⊓ a) '' S) := by
  have himg : ((a ⊓ ·) '' S) = ((· ⊓ a) '' S) := by ext x; simp only [Set.mem_image, inf_comm a]
  rw [inf_comm, inf_sSup_of_isCompatibleSet a hS, himg]

/-- Source idempotent distributes over joins of compatible subsets in a pseudogroup. -/
theorem src_sSup_of_isCompatibleSet {S : Set P} (hS : IsCompatibleSet S) :
    src (sSup S) = sSup (src '' S) := by
  have hsrc_compat : IsCompatibleSet (src '' S) :=
    isCompatibleSet_idempotents.mono (by rintro _ ⟨s, _, rfl⟩; exact src_mem_idempotents s)
  refine le_antisymm ?_ (sSup_le_of_isCompatibleSet hsrc_compat (by
    rintro _ ⟨s, hs, rfl⟩
    have hsle : s ≤ sSup S := le_sSup_of_isCompatibleSet hS hs
    exact mul_le_mul (star_mono hsle) hsle))
  rw [src_def, star_sSup_of_isCompatibleSet hS, sSup_mul_of_isCompatibleSet hS.image_star]
  refine sSup_le_of_isCompatibleSet (isCompatibleSet_image_mul_right hS.image_star (sSup S)) ?_
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  dsimp only; rw [mul_sSup_of_isCompatibleSet (star s) hS]
  refine sSup_le_of_isCompatibleSet (isCompatibleSet_image_mul_left hS (star s)) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hst : star s * t ∈ idempotents P := (hS hs ht).1
  have hsymm : star t * s = star s * t := by
    simpa only [star_mul, star_star] using star_eq_self_of_mem_idempotents hst
  have hle_src : star s * t ≤ src s := by
    calc star s * t = (star s * t) * (star s * t) := (mem_idempotents_iff.mp hst).symm
      _ = (star s * t) * (star t * s) := by rw [hsymm]
      _ = star s * ((t * star t) * s) := by simp only [mul_assoc]
      _ ≤ star s * s := mul_le_mul le_rfl (idempotent_mul_le (mul_star_self_mem_idempotents t))
  exact hle_src.trans (le_sSup_of_isCompatibleSet hsrc_compat ⟨s, hs, rfl⟩)

/-- Target idempotent distributes over joins of compatible subsets in a pseudogroup. -/
theorem tgt_sSup_of_isCompatibleSet {S : Set P} (hS : IsCompatibleSet S) :
    tgt (sSup S) = sSup (tgt '' S) := by
  have himg : src '' (star '' S) = tgt '' S := by
    rw [Set.image_image]; congr 1 with s; exact src_star s
  rw [← src_star, star_sSup_of_isCompatibleSet hS, src_sSup_of_isCompatibleSet hS.image_star, himg]

/-- Binary meet in `idempotents P` coincides with binary meet in `P`. -/
theorem coe_inf_idempotents_eq_inf (e f : idempotents P) :
    ((e ⊓ f : idempotents P) : P) = (e.val ⊓ f.val : P) := by
  rw [coe_inf_idempotents]
  refine le_antisymm (le_inf (mul_idempotent_le f.prop) (idempotent_mul_le e.prop)) ?_
  set c := e.val ⊓ f.val
  have hc_idem : c ∈ idempotents P := mem_idempotents_of_le inf_le_left e.prop
  have hce : c = c * e.val := (le_iff_eq_mul_of_mem_idempotents hc_idem e.prop).mp inf_le_left
  have hcf : c = c * f.val := (le_iff_eq_mul_of_mem_idempotents hc_idem f.prop).mp inf_le_right
  calc c = c * c := (mem_idempotents_iff.mp hc_idem).symm
    _ = (c * e.val) * (c * f.val) := by rw [← hce, ← hcf]
    _ ≤ (1 * e.val) * (1 * f.val) :=
        mul_le_mul (mul_le_mul (mem_idempotents_iff_le_one.mp hc_idem) le_rfl)
          (mul_le_mul (mem_idempotents_iff_le_one.mp hc_idem) le_rfl)
    _ = e.val * f.val := by rw [one_mul, one_mul]
end MeetDistrib

end Pseudogroup

open InverseSemigroup

/-- A *distributive inverse semigroup* is an inverse semigroup with zero and identity whose
natural partial order admits binary meets everywhere and binary joins of compatible pairs,
with multiplication distributing over binary joins of compatible pairs. -/
class DistInvSemigroup (S : Type*) extends
    InverseSemigroup S, Zero S, One S, SemilatticeInf S, Max S where
  /-- The partial order coincides with the natural partial order $a \le b \iff a = b a^* a$. -/
  le_iff_eq_mul_star_self : ∀ a b : S, a ≤ b ↔ a = b * star a * a
  /-- Zero is a left absorbing element. -/
  zero_mul : ∀ a : S, 0 * a = 0
  /-- Zero is a right absorbing element. -/
  mul_zero : ∀ a : S, a * 0 = 0
  /-- One is a left multiplicative identity. -/
  one_mul : ∀ a : S, 1 * a = a
  /-- One is a right multiplicative identity. -/
  mul_one : ∀ a : S, a * 1 = a
  /-- For compatible elements $a, b$, $a \sqcup b$ is the least upper bound of $\{a, b\}$. -/
  isLUB_sup_of_areCompatible : ∀ {a b : S}, AreCompatible a b → IsLUB {a, b} (a ⊔ b)
  /-- Left multiplication distributes over joins of compatible pairs. -/
  mul_sup_of_areCompatible :
    ∀ (c : S) {a b : S}, AreCompatible a b → c * (a ⊔ b) = (c * a) ⊔ (c * b)
  /-- Right multiplication distributes over joins of compatible pairs. -/
  sup_mul_of_areCompatible :
    ∀ {a b : S}, AreCompatible a b → ∀ (c : S), (a ⊔ b) * c = (a * c) ⊔ (b * c)

namespace DistInvSemigroup

variable {S : Type*} [DistInvSemigroup S]

/-- Multiplication in a distributive inverse semigroup is monotone. -/
theorem mul_le_mul {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  rw [DistInvSemigroup.le_iff_eq_mul_star_self, ← exists_mul_idempotent_iff] at hab hcd ⊢
  rcases hab with ⟨e, he, rfl⟩; rcases hcd with ⟨f, hf, rfl⟩
  refine ⟨(star d * e * d) * f, mul_mem_idempotents (conj_mem_idempotents d he) hf, ?_⟩
  calc (b * e) * (d * f) = b * (e * d) * f := by simp only [mul_assoc]
    _ = (b * d) * ((star d * e * d) * f) := by
        rw [idempotent_mul_eq_mul_conj d he]; simp only [mul_assoc]

/-- Involution in a distributive inverse semigroup is monotone. -/
theorem star_mono {a b : S} (hab : a ≤ b) : star a ≤ star b := by
  rw [DistInvSemigroup.le_iff_eq_mul_star_self, ← exists_idempotent_mul_iff] at hab
  rw [DistInvSemigroup.le_iff_eq_mul_star_self, ← exists_mul_idempotent_iff]
  rcases hab with ⟨f, hf, rfl⟩
  exact ⟨f, hf, by rw [star_mul, star_eq_self_of_mem_idempotents hf]⟩

/-- Right multiplication by an idempotent is decreasing. -/
theorem mul_idempotent_le {x e : S} (he : e ∈ idempotents S) : x * e ≤ x :=
  (DistInvSemigroup.le_iff_eq_mul_star_self _ _).mpr
    ((exists_mul_idempotent_iff _ _).mp ⟨e, he, rfl⟩)

/-- An element of a distributive inverse semigroup is idempotent iff it is at most `1`. -/
theorem mem_idempotents_iff_le_one {e : S} : e ∈ idempotents S ↔ e ≤ 1 := by
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · rw [DistInvSemigroup.le_iff_eq_mul_star_self, DistInvSemigroup.one_mul,
      star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he]
  · have h := (DistInvSemigroup.le_iff_eq_mul_star_self e 1).mp he
    rw [DistInvSemigroup.one_mul] at h; exact h ▸ star_mul_self_mem_idempotents e

@[simp] theorem star_zero : star (0 : S) = 0 :=
  ((isSemigroupInverse_iff_eq_star (0 : S) 0).mp
    ⟨by rw [DistInvSemigroup.zero_mul, DistInvSemigroup.zero_mul],
     by rw [DistInvSemigroup.zero_mul, DistInvSemigroup.zero_mul]⟩).symm

/-- Zero is the bottom element in a distributive inverse semigroup. -/
theorem zero_le (a : S) : (0 : S) ≤ a := by
  rw [DistInvSemigroup.le_iff_eq_mul_star_self, star_zero, DistInvSemigroup.mul_zero]

/-- Any two elements with a common upper bound are compatible. -/
theorem areCompatible_of_le_of_le {a b u : S} (ha : a ≤ u) (hb : b ≤ u) : AreCompatible a b := by
  rw [DistInvSemigroup.le_iff_eq_mul_star_self, ← exists_mul_idempotent_iff] at ha hb
  rcases ha with ⟨e, he, rfl⟩; rcases hb with ⟨f, hf, rfl⟩
  refine ⟨?_, ?_⟩
  · have h1 : star (u * e) * (u * f) = e * (star u * u) * f := by
      simp only [star_mul, star_eq_self_of_mem_idempotents he, mul_assoc]
    exact h1 ▸ mul_mem_idempotents (mul_mem_idempotents he (star_mul_self_mem_idempotents u)) hf
  · have h2 : (u * e) * star (u * f) = star (star u) * (e * f) * star u := by
      simp only [star_mul, star_star, star_eq_self_of_mem_idempotents hf, mul_assoc]
    exact h2 ▸ conj_mem_idempotents (star u) (mul_mem_idempotents he hf)

/-- Compatibility is downward closed in a distributive inverse semigroup. -/
theorem AreCompatible.of_le {x y s t : S}
    (hxs : x ≤ s) (hyt : y ≤ t) (hst : AreCompatible s t) : AreCompatible x y := by
  rw [DistInvSemigroup.le_iff_eq_mul_star_self, ← exists_mul_idempotent_iff] at hxs hyt
  rcases hxs with ⟨e, he, rfl⟩; rcases hyt with ⟨f, hf, rfl⟩
  have hxs' : s * e ≤ s := mul_idempotent_le he
  have hyt' : t * f ≤ t := mul_idempotent_le hf
  rw [DistInvSemigroup.le_iff_eq_mul_star_self, ← exists_idempotent_mul_iff] at hxs' hyt'
  rcases hxs' with ⟨g, hg, hge⟩; rcases hyt' with ⟨h, hh, hhf⟩
  refine ⟨?_, ?_⟩
  · have h1 : star (s * e) * (t * f) = e * (star s * t) * f := by
      simp only [star_mul, star_eq_self_of_mem_idempotents he, mul_assoc]
    exact h1 ▸ mul_mem_idempotents (mul_mem_idempotents he hst.1) hf
  · rw [hge, hhf]
    have h2 : (g * s) * star (h * t) = g * (s * star t) * h := by
      simp only [star_mul, star_eq_self_of_mem_idempotents hh, mul_assoc]
    exact h2 ▸ mul_mem_idempotents (mul_mem_idempotents hg hst.2) hh

/-- Involution distributes over binary joins of compatible pairs. -/
theorem star_sup_of_areCompatible {a b : S} (hab : AreCompatible a b) :
    star (a ⊔ b) = star a ⊔ star b := by
  have hstar : AreCompatible (star a) (star b) := by
    rw [areCompatible_iff, star_star, star_star]; exact ⟨hab.2, hab.1⟩
  have h1 := DistInvSemigroup.isLUB_sup_of_areCompatible hab
  have h2 := DistInvSemigroup.isLUB_sup_of_areCompatible hstar
  refine le_antisymm ?_ (h2.2 (by
    rintro _ (rfl | rfl)
    exacts [star_mono (h1.1 (Or.inl rfl)), star_mono (h1.1 (Or.inr rfl))]))
  have hle2 : a ⊔ b ≤ star (star a ⊔ star b) := h1.2 (by
    rintro _ (rfl | rfl)
    · simpa only [star_star] using star_mono (h2.1 (Or.inl rfl))
    · simpa only [star_star] using star_mono (h2.1 (Or.inr rfl)))
  simpa only [star_star] using star_mono hle2

/-- Binary join of two idempotents in a distributive inverse semigroup is an idempotent. -/
theorem sup_mem_idempotents {e f : S} (he : e ∈ idempotents S) (hf : f ∈ idempotents S) :
    e ⊔ f ∈ idempotents S := by
  rw [mem_idempotents_iff_le_one] at he hf ⊢
  exact (DistInvSemigroup.isLUB_sup_of_areCompatible (areCompatible_of_le_of_le he hf)).2
    (by rintro _ (rfl | rfl) <;> assumption)

end DistInvSemigroup

/-- Every pseudogroup is canonically a distributive inverse semigroup with compatible binary join
$a \sqcup b = \bigsqcup \{a, b\}$. Defined as a `def` rather than a global `instance` to avoid
typeclass diamonds with `Pseudogroup.instMonoid`, `Pseudogroup.instZero`, and
`Pseudogroup.instSemilatticeInf`. -/
@[reducible]
noncomputable def Pseudogroup.toDistInvSemigroup (P : Type*) [inst : Pseudogroup P] :
    DistInvSemigroup P :=
  { toInverseSemigroup := inst.toInverseSemigroup
    toZero := Pseudogroup.instZero P
    toOne := (@Pseudogroup.instMonoid P inst).toOne
    toSemilatticeInf := Pseudogroup.instSemilatticeInf P
    max a b := sSup {a, b}
    le_iff_eq_mul_star_self := Pseudogroup.le_iff_eq_mul_star_self
    zero_mul := Pseudogroup.zero_mul
    mul_zero := Pseudogroup.mul_zero
    one_mul := one_mul
    mul_one := mul_one
    isLUB_sup_of_areCompatible := fun {a b} hab ↦ Pseudogroup.isLUB_sSup (by
      rintro x (rfl | rfl) y (rfl | rfl)
      exacts [AreCompatible.refl _, hab, hab.symm, AreCompatible.refl _])
    mul_sup_of_areCompatible := fun c {a b} hab ↦ by
      have hc : IsCompatibleSet ({a, b} : Set P) := by
        rintro x (rfl | rfl) y (rfl | rfl)
        exacts [AreCompatible.refl _, hab, hab.symm, AreCompatible.refl _]
      change c * sSup {a, b} = sSup {c * a, c * b}
      rw [Pseudogroup.mul_sSup_of_isCompatibleSet c hc, Set.image_pair]
    sup_mul_of_areCompatible := fun {a b} hab c ↦ by
      have hc : IsCompatibleSet ({a, b} : Set P) := by
        rintro x (rfl | rfl) y (rfl | rfl)
        exacts [AreCompatible.refl _, hab, hab.symm, AreCompatible.refl _]
      change sSup {a, b} * c = sSup {a * c, b * c}
      rw [Pseudogroup.sSup_mul_of_isCompatibleSet hc c, Set.image_pair] }

/-- A *homomorphism of distributive inverse semigroups* preserves multiplication, identity, zero,
binary meets, and binary joins of compatible pairs. -/
structure DistInvSemigroupHom (A B : Type*) [DistInvSemigroup A] [DistInvSemigroup B] where
  /-- The underlying function of a distributive inverse semigroup homomorphism. -/
  toFun : A → B
  /-- Preserves multiplication. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Preserves the multiplicative identity. -/
  map_one' : toFun 1 = 1
  /-- Preserves zero. -/
  map_zero' : toFun 0 = 0
  /-- Preserves binary meets. -/
  map_inf' : ∀ x y : A, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preserves binary joins of compatible pairs. -/
  map_sup_of_areCompatible' :
    ∀ {x y : A}, AreCompatible x y → toFun (x ⊔ y) = toFun x ⊔ toFun y

namespace DistInvSemigroupHom

section Ops
variable {A B C : Type*} [DistInvSemigroup A] [DistInvSemigroup B] [DistInvSemigroup C]

instance : FunLike (DistInvSemigroupHom A B) A B where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : DistInvSemigroupHom A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_mk (f : A → B) (hmul hone hzero hinf hsup) :
    ⇑(mk f hmul hone hzero hinf hsup) = f := rfl

@[simp] theorem toFun_eq_coe (f : DistInvSemigroupHom A B) : f.toFun = f := rfl

@[simp] theorem map_mul (f : DistInvSemigroupHom A B) (x y : A) : f (x * y) = f x * f y :=
  f.map_mul' x y

@[simp] theorem map_one (f : DistInvSemigroupHom A B) : f 1 = 1 := f.map_one'

@[simp] theorem map_zero (f : DistInvSemigroupHom A B) : f 0 = 0 := f.map_zero'

@[simp] theorem map_inf (f : DistInvSemigroupHom A B) (x y : A) : f (x ⊓ y) = f x ⊓ f y :=
  f.map_inf' x y

/-- A homomorphism of distributive inverse semigroups preserves joins of compatible pairs. -/
theorem map_sup_of_areCompatible (f : DistInvSemigroupHom A B) {x y : A}
    (hxy : AreCompatible x y) : f (x ⊔ y) = f x ⊔ f y := f.map_sup_of_areCompatible' hxy

@[simp] theorem map_star (f : DistInvSemigroupHom A B) (x : A) : f (star x) = star (f x) :=
  (isSemigroupInverse_iff_eq_star (f x) (f (star x))).mp
    ⟨by rw [← f.map_mul, ← f.map_mul, InverseSemigroup.mul_star_mul_self],
     by rw [← f.map_mul, ← f.map_mul, star_mul_self_mul_star]⟩

/-- Every homomorphism of distributive inverse semigroups is monotone. -/
theorem monotone (f : DistInvSemigroupHom A B) : Monotone f := by
  intro x y hxy; rw [DistInvSemigroup.le_iff_eq_mul_star_self] at hxy ⊢
  calc f x = f (y * star x * x) := congrArg f hxy
    _ = f y * star (f x) * f x := by rw [f.map_mul, f.map_mul, f.map_star]

/-- Composition of homomorphisms of distributive inverse semigroups. -/
def comp (g : DistInvSemigroupHom B C) (f : DistInvSemigroupHom A B) :
    DistInvSemigroupHom A C where
  toFun a := g (f a)
  map_mul' x y := by rw [f.map_mul, g.map_mul]
  map_one' := by rw [f.map_one, g.map_one]
  map_zero' := by rw [f.map_zero, g.map_zero]
  map_inf' x y := by rw [f.map_inf, g.map_inf]
  map_sup_of_areCompatible' {x y} hxy := by
    have hfxy : AreCompatible (f x) (f y) :=
      ⟨by rw [mem_idempotents_iff, ← f.map_star, ← f.map_mul, ← f.map_mul,
          mem_idempotents_iff.mp hxy.1],
       by rw [mem_idempotents_iff, ← f.map_star, ← f.map_mul, ← f.map_mul,
          mem_idempotents_iff.mp hxy.2]⟩
    rw [f.map_sup_of_areCompatible hxy, g.map_sup_of_areCompatible hfxy]

@[simp] theorem comp_apply (g : DistInvSemigroupHom B C) (f : DistInvSemigroupHom A B) (a : A) :
    g.comp f a = g (f a) := rfl
end Ops

/-- The identity homomorphism of a distributive inverse semigroup. -/
def id (A : Type*) [DistInvSemigroup A] : DistInvSemigroupHom A A where
  toFun a := a; map_mul' _ _ := rfl; map_one' := rfl; map_zero' := rfl
  map_inf' _ _ := rfl; map_sup_of_areCompatible' _ := rfl

@[simp] theorem id_apply {A : Type*} [DistInvSemigroup A] (a : A) : id A a = a := rfl

end DistInvSemigroupHom

/-- A *pseudogroup homomorphism* between pseudogroups $A$ and $B$ is a map preserving
multiplication, the identity, binary meets, and suprema of compatible subsets. -/
structure PseudogroupHom (A B : Type*) [Pseudogroup A] [Pseudogroup B] where
  /-- The underlying function of a pseudogroup homomorphism. -/
  toFun : A → B
  /-- Preserves multiplication. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Preserves the multiplicative identity. -/
  map_one' : toFun 1 = 1
  /-- Preserves binary meets. -/
  map_inf' : ∀ x y : A, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preserves suprema of compatible subsets. -/
  map_sSup_of_isCompatibleSet' :
    ∀ {S : Set A}, IsCompatibleSet S → toFun (sSup S) = sSup (toFun '' S)

namespace PseudogroupHom

variable {A B : Type*} [Pseudogroup A] [Pseudogroup B]

instance : FunLike (PseudogroupHom A B) A B where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : PseudogroupHom A B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem coe_mk (f : A → B) (hmul hone hinf hsSup) :
    ⇑(mk f hmul hone hinf hsSup) = f := rfl

@[simp] theorem toFun_eq_coe (f : PseudogroupHom A B) : f.toFun = f := rfl

@[simp] theorem map_mul (f : PseudogroupHom A B) (x y : A) : f (x * y) = f x * f y :=
  f.map_mul' x y

@[simp] theorem map_one (f : PseudogroupHom A B) : f 1 = 1 := f.map_one'

@[simp] theorem map_inf (f : PseudogroupHom A B) (x y : A) : f (x ⊓ y) = f x ⊓ f y :=
  f.map_inf' x y

/-- A pseudogroup homomorphism preserves suprema of compatible subsets. -/
theorem map_sSup_of_isCompatibleSet (f : PseudogroupHom A B) {S : Set A}
    (hS : IsCompatibleSet S) : f (sSup S) = sSup (f '' S) := f.map_sSup_of_isCompatibleSet' hS

@[simp] theorem map_star (f : PseudogroupHom A B) (x : A) : f (star x) = star (f x) :=
  (isSemigroupInverse_iff_eq_star (f x) (f (star x))).mp
    ⟨by rw [← f.map_mul, ← f.map_mul, InverseSemigroup.mul_star_mul_self],
     by rw [← f.map_mul, ← f.map_mul, star_mul_self_mul_star]⟩

@[simp] theorem map_zero (f : PseudogroupHom A B) : f 0 = 0 := by
  change f (sSup (∅ : Set A)) = sSup (∅ : Set B)
  rw [f.map_sSup_of_isCompatibleSet isCompatibleSet_empty, Set.image_empty]

@[simp] theorem map_bot (f : PseudogroupHom A B) : f ⊥ = ⊥ := f.map_zero

/-- Every pseudogroup homomorphism is monotone. -/
theorem monotone (f : PseudogroupHom A B) : Monotone f := by
  intro x y hxy; rw [Pseudogroup.le_iff_eq_mul_star_self] at hxy ⊢
  calc f x = f (y * star x * x) := congrArg f hxy
    _ = f y * star (f x) * f x := by rw [f.map_mul, f.map_mul, f.map_star]

/-- A pseudogroup homomorphism maps idempotents to idempotents. -/
theorem map_mem_idempotents (f : PseudogroupHom A B) {e : A} (he : e ∈ idempotents A) :
    f e ∈ idempotents B := by
  rw [mem_idempotents_iff, ← f.map_mul, mem_idempotents_iff.mp he]

/-- Restriction of a pseudogroup homomorphism $f : A \to B$ to the frames of idempotents
$E(A) \to E(B)$. -/
def restrictIdempotents (f : PseudogroupHom A B) :
    FrameHom (idempotents A) (idempotents B) where
  toFun e := ⟨f e.val, f.map_mem_idempotents e.prop⟩
  map_inf' e₁ e₂ := Subtype.ext <| by simp only [Pseudogroup.coe_inf_idempotents, f.map_mul]
  map_top' := Subtype.ext f.map_one
  map_sSup' U := Subtype.ext <| by
    have hc : IsCompatibleSet (Subtype.val '' U) :=
      isCompatibleSet_idempotents.mono (Pseudogroup.coe_image_subset_idempotents U)
    simp only [Pseudogroup.coe_sSup_idempotents, f.map_sSup_of_isCompatibleSet hc, Set.image_image]

@[simp] theorem coe_restrictIdempotents_apply (f : PseudogroupHom A B) (e : idempotents A) :
    ((f.restrictIdempotents e : idempotents B) : B) = f e.val := rfl

/-- View a pseudogroup homomorphism as a homomorphism of the induced distributive inverse
semigroups. -/
def toDistInvSemigroupHom (f : PseudogroupHom A B) :
    @DistInvSemigroupHom A B
      (Pseudogroup.toDistInvSemigroup A) (Pseudogroup.toDistInvSemigroup B) :=
  @DistInvSemigroupHom.mk A B
    (Pseudogroup.toDistInvSemigroup A) (Pseudogroup.toDistInvSemigroup B)
    f f.map_mul f.map_one f.map_zero f.map_inf (fun {x y} hxy ↦ by
      have hc : IsCompatibleSet ({x, y} : Set A) := by
        rintro u (rfl | rfl) v (rfl | rfl)
        exacts [AreCompatible.refl _, hxy, hxy.symm, AreCompatible.refl _]
      change f (sSup {x, y}) = sSup {f x, f y}
      rw [f.map_sSup_of_isCompatibleSet hc, Set.image_pair])

end PseudogroupHom

namespace Pseudogroup

open InverseSemigroup

/-- Star involution on `WithZero G` fixing `0` and sending `g : G` to `g⁻¹`. -/
scoped instance instStarWithZero (G : Type*) [Group G] : Star (WithZero G) where
  star x := match x with | 0 => 0 | (g : G) => ((g⁻¹ : G) : WithZero G)

@[scoped simp] theorem withZero_star_zero (G : Type*) [Group G] : star (0 : WithZero G) = 0 := rfl

@[scoped simp] theorem withZero_star_coe (G : Type*) [Group G] (g : G) :
    star (g : WithZero G) = ((g⁻¹ : G) : WithZero G) := rfl

private lemma withZero_idempotent_eq_zero_or_one {G : Type*} [Group G] {e : WithZero G}
    (he : e * e = e) : e = 0 ∨ e = 1 := by
  cases e with
  | zero => exact Or.inl rfl
  | coe g => exact Or.inr (congrArg WithZero.coe (mul_eq_right.mp (WithZero.coe_inj.mp he)))

/-- `WithZero G` is an inverse semigroup for any group `G`. -/
instance instInverseSemigroupWithZero (G : Type*) [Group G] :
    InverseSemigroup (WithZero G) where
  star_involutive x := by
    cases x with | zero => rfl | coe g => exact congrArg WithZero.coe (inv_inv g)
  star_mul x y := by
    cases x with
    | zero => cases y <;> rfl
    | coe a =>
      cases y with
      | zero => rfl
      | coe b =>
        change (((a * b)⁻¹ : G) : WithZero G) = ((b⁻¹ : G) : WithZero G) * ((a⁻¹ : G) : WithZero G)
        rw [mul_inv_rev, WithZero.coe_mul]
  mul_star_mul_self x := by
    cases x with
    | zero => rfl
    | coe g =>
      change ((g : WithZero G) * ((g⁻¹ : G) : WithZero G)) * (g : WithZero G) = (g : WithZero G)
      rw [← WithZero.coe_mul, ← WithZero.coe_mul, mul_inv_cancel, one_mul]
  comm_of_idempotent {e f} he hf := by
    rcases withZero_idempotent_eq_zero_or_one he with rfl | rfl <;>
      rcases withZero_idempotent_eq_zero_or_one hf with rfl | rfl <;> simp

/-- Compatibility on `WithZero G` holds iff one element is `0` or the two elements coincide. -/
theorem withZero_areCompatible_iff {G : Type*} [Group G] {x y : WithZero G} :
    AreCompatible x y ↔ x = 0 ∨ y = 0 ∨ x = y := by
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · cases x with
    | zero => exact Or.inl rfl
    | coe g =>
      cases y with
      | zero => exact Or.inr (Or.inl rfl)
      | coe h =>
        right; right
        have h1 : (((g⁻¹ * h : G) : WithZero G)) * (((g⁻¹ * h : G) : WithZero G)) =
            ((g⁻¹ * h : G) : WithZero G) := by
          have hmem := hxy.1
          rw [mem_idempotents_iff, withZero_star_coe, ← WithZero.coe_mul] at hmem; exact hmem
        rcases withZero_idempotent_eq_zero_or_one h1 with h0 | h1'
        · exact absurd h0 WithZero.coe_ne_zero
        · exact congrArg WithZero.coe (inv_mul_eq_one.mp (WithZero.coe_inj.mp h1'))
  · rintro (rfl | rfl | rfl)
    · refine ⟨?_, ?_⟩ <;> simp [mem_idempotents_iff]
    · refine ⟨?_, ?_⟩ <;> simp [mem_idempotents_iff]
    · exact AreCompatible.refl x

/-- Natural partial order on `WithZero G`, with `0 ≤ x` and `(a : G) ≤ (b : G) ↔ a = b`. -/
scoped instance instPartialOrderWithZero (G : Type*) : PartialOrder (WithZero G) where
  le x y := match x, y with | 0, _ => True | (_ : G), 0 => False | (a : G), (b : G) => a = b
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all

@[scoped simp] theorem withZero_zero_le {G : Type*} (x : WithZero G) :
    (0 : WithZero G) ≤ x := trivial

@[scoped simp] theorem withZero_coe_le_zero_iff {G : Type*} (g : G) :
    ¬((g : WithZero G) ≤ 0) := id

@[scoped simp] theorem withZero_coe_le_coe_iff {G : Type*} (a b : G) :
    (a : WithZero G) ≤ (b : WithZero G) ↔ a = b := Iff.rfl

/-- Supremum operation on `WithZero G`, returning the nonzero element of `S` if one exists
and `0` otherwise. -/
noncomputable scoped instance instSupSetWithZero (G : Type*) : SupSet (WithZero G) where
  sSup S := by
    classical
    exact if h : ∃ g : G, (g : WithZero G) ∈ S then (h.choose : WithZero G) else 0

private lemma withZero_sSup_eq_coe_of_mem {G : Type*} [Group G] {S : Set (WithZero G)}
    (hS : IsCompatibleSet S) {g : G} (hg : (g : WithZero G) ∈ S) :
    sSup S = (g : WithZero G) := by
  classical
  have hex : ∃ g' : G, (g' : WithZero G) ∈ S := ⟨g, hg⟩
  change (if h : ∃ g' : G, (g' : WithZero G) ∈ S then (h.choose : WithZero G) else 0) = _
  rw [dite_eq_left hex]
  rcases withZero_areCompatible_iff.mp (hS hex.choose_spec hg) with h1 | h2 | h3
  · exact absurd h1 WithZero.coe_ne_zero
  · exact absurd h2 WithZero.coe_ne_zero
  · exact h3

private lemma withZero_sSup_eq_zero_of_forall {G : Type*} {S : Set (WithZero G)}
    (hS : ∀ g : G, (g : WithZero G) ∉ S) : sSup S = 0 := by
  classical
  change (if h : ∃ g' : G, (g' : WithZero G) ∈ S then (h.choose : WithZero G) else 0) = 0
  exact dite_eq_right (not_exists.mpr hS)

private lemma withZero_mul_zero_eq {G : Type*} [Group G] (x : WithZero G) : x * 0 = 0 := by
  cases x <;> rfl

/-- For every group `G`, the zero-augmented group $G^0 = \mathrm{WithZero}\ G$ is a pseudogroup. -/
noncomputable instance instPseudogroupWithZero (G : Type*) [Group G] :
    Pseudogroup (WithZero G) where
  le_iff_eq_mul_star_self x y := by
    cases x with
    | zero => simp
    | coe a =>
      cases y with
      | zero => simp
      | coe b =>
        simp only [withZero_coe_le_coe_iff, withZero_star_coe]
        change a = b ↔ (a : WithZero G) = ((b * a⁻¹ * a : G) : WithZero G)
        rw [WithZero.coe_inj]
        refine ⟨fun h ↦ by subst h; simp, fun h ↦ ?_⟩
        have h1 : a * a⁻¹ = b * a⁻¹ * a * a⁻¹ := congrArg (· * a⁻¹) h
        simp only [mul_inv_cancel, mul_inv_cancel_right] at h1
        exact inv_mul_eq_one.mp (by
          calc a⁻¹ * b = a⁻¹ * (b * a⁻¹) * a := by simp [mul_assoc]
            _ = a⁻¹ * 1 * a := by rw [← h1]
            _ = 1 := by simp)
  isLUB_sSup {S} hS := by
    refine ⟨fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · cases x with
      | zero => exact withZero_zero_le _
      | coe g => rw [withZero_sSup_eq_coe_of_mem hS hx]
    · by_cases hex : ∃ g : G, (g : WithZero G) ∈ S
      · rcases hex with ⟨g, hg⟩; rw [withZero_sSup_eq_coe_of_mem hS hg]; exact hb hg
      · rw [withZero_sSup_eq_zero_of_forall (not_exists.mp hex)]; exact withZero_zero_le b
  mul_sSup_of_isCompatibleSet s {S} hS := by
    cases s with
    | zero =>
      change (0 : WithZero G) = sSup _
      refine (withZero_sSup_eq_zero_of_forall fun g hgmem ↦ ?_).symm
      rcases hgmem with ⟨x, _, hx⟩; exact WithZero.coe_ne_zero hx.symm
    | coe a =>
      by_cases hex : ∃ g : G, (g : WithZero G) ∈ S
      · rcases hex with ⟨g, hg⟩
        have hmem : ((a * g : G) : WithZero G) ∈ ((a : WithZero G) * ·) '' S :=
          ⟨(g : WithZero G), hg, (WithZero.coe_mul a g).symm⟩
        rw [withZero_sSup_eq_coe_of_mem hS hg,
          withZero_sSup_eq_coe_of_mem (isCompatibleSet_image_mul_left hS (a : WithZero G)) hmem]
        exact (WithZero.coe_mul a g).symm
      · rw [withZero_sSup_eq_zero_of_forall (not_exists.mp hex), withZero_mul_zero_eq]; symm
        refine withZero_sSup_eq_zero_of_forall fun h hhmem ↦ ?_
        rcases hhmem with ⟨x, hxS, hx⟩; dsimp only at hx
        cases x with
        | zero => rw [withZero_mul_zero_eq] at hx; exact WithZero.coe_ne_zero hx.symm
        | coe g => exact absurd ⟨g, hxS⟩ hex
  sSup_mul_of_isCompatibleSet {S} hS s := by
    cases s with
    | zero =>
      rw [withZero_mul_zero_eq]; symm
      refine withZero_sSup_eq_zero_of_forall fun g hgmem ↦ ?_
      rcases hgmem with ⟨x, _, hx⟩; dsimp only at hx
      rw [withZero_mul_zero_eq] at hx; exact WithZero.coe_ne_zero hx.symm
    | coe a =>
      by_cases hex : ∃ g : G, (g : WithZero G) ∈ S
      · rcases hex with ⟨g, hg⟩
        have hmem : ((g * a : G) : WithZero G) ∈ (· * (a : WithZero G)) '' S :=
          ⟨(g : WithZero G), hg, (WithZero.coe_mul g a).symm⟩
        rw [withZero_sSup_eq_coe_of_mem hS hg,
          withZero_sSup_eq_coe_of_mem (isCompatibleSet_image_mul_right hS (a : WithZero G)) hmem]
        exact (WithZero.coe_mul g a).symm
      · rw [withZero_sSup_eq_zero_of_forall (not_exists.mp hex)]
        change (0 : WithZero G) * (a : WithZero G) = sSup _
        refine (withZero_sSup_eq_zero_of_forall fun h hhmem ↦ ?_).symm
        rcases hhmem with ⟨x, hxS, hx⟩; dsimp only at hx
        cases x with
        | zero => exact WithZero.coe_ne_zero hx.symm
        | coe g => exact absurd ⟨g, hxS⟩ hex

end Pseudogroup

open InverseSemigroup

/-- A *compatible ideal* (or *distributive inverse semigroup ideal*) of a distributive inverse
semigroup $A$ is a downward-closed compatible subset containing `0` and closed under binary
joins. -/
structure DistInvIdeal (A : Type*) [DistInvSemigroup A] where
  /-- The underlying subset of elements of the ideal. -/
  carrier : Set A
  /-- Every ideal contains `0`. -/
  zero_mem' : (0 : A) ∈ carrier
  /-- Ideals are downward closed in the natural partial order. -/
  down_closed' : ∀ ⦃x y : A⦄, x ≤ y → y ∈ carrier → x ∈ carrier
  /-- Any two elements of an ideal are compatible. -/
  compatible' : IsCompatibleSet carrier
  /-- Ideals are closed under binary joins. -/
  sup_mem' : ∀ ⦃x y : A⦄, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier

namespace DistInvIdeal

section Ops
variable {A : Type*} [DistInvSemigroup A]

instance : SetLike (DistInvIdeal A) A where
  coe I := I.carrier; coe_injective I J h := by cases I; cases J; congr

@[ext] theorem ext {I J : DistInvIdeal A} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

instance : PartialOrder (DistInvIdeal A) :=
  PartialOrder.lift (SetLike.coe : DistInvIdeal A → Set A) SetLike.coe_injective

@[simp] theorem mem_mk {carrier : Set A} {hz hdown hcomp hsup} {x : A} :
    x ∈ mk carrier hz hdown hcomp hsup ↔ x ∈ carrier := Iff.rfl

@[simp] theorem coe_mk {carrier : Set A} {hz hdown hcomp hsup} :
    ((mk carrier hz hdown hcomp hsup : DistInvIdeal A) : Set A) = carrier := rfl

@[simp] theorem zero_mem (I : DistInvIdeal A) : (0 : A) ∈ I := I.zero_mem'

theorem down_closed (I : DistInvIdeal A) {x y : A} (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  I.down_closed' hxy hy

theorem compatible (I : DistInvIdeal A) : IsCompatibleSet (I : Set A) := I.compatible'

theorem sup_mem (I : DistInvIdeal A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I :=
  I.sup_mem' hx hy

/-- The zero compatible ideal `{0}`. -/
def botIdeal : DistInvIdeal A where
  carrier := {0}; zero_mem' := rfl
  down_closed' := fun _ _ hxy hy ↦ by
    rw [Set.mem_singleton_iff] at hy ⊢; subst hy
    exact le_antisymm hxy (DistInvSemigroup.zero_le _)
  compatible' := by rintro _ rfl _ rfl; exact AreCompatible.refl 0
  sup_mem' := by
    rintro _ _ rfl rfl
    have h0 : (0 : A) ⊔ 0 = 0 := le_antisymm
      ((DistInvSemigroup.isLUB_sup_of_areCompatible (AreCompatible.refl (0 : A))).2
        (by rintro _ (rfl | rfl) <;> exact le_rfl)) (DistInvSemigroup.zero_le _)
    exact h0.symm ▸ Set.mem_singleton (0 : A)

/-- Product of two compatible ideals in a distributive inverse semigroup. -/
def mul (I J : DistInvIdeal A) : DistInvIdeal A where
  carrier := {z : A | ∃ x ∈ I, ∃ y ∈ J, z = x * y}
  zero_mem' := ⟨0, I.zero_mem, 0, J.zero_mem, (DistInvSemigroup.zero_mul 0).symm⟩
  down_closed' := by
    rintro z _ hzw ⟨x, hx, y, hy, rfl⟩
    refine ⟨x, hx, y * star z * z, J.down_closed (by
      rw [mul_assoc]; exact DistInvSemigroup.mul_idempotent_le (x := y)
        (star_mul_self_mem_idempotents z)) hy, ?_⟩
    simp only [← mul_assoc]; exact (DistInvSemigroup.le_iff_eq_mul_star_self z (x * y)).mp hzw
  compatible' := by
    rintro _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    refine ⟨?_, ?_⟩
    · have h1 : star (x₁ * y₁) * (x₂ * y₂) =
          (star y₁ * y₂) * (star y₂ * (star x₁ * x₂) * y₂) := by
        calc star (x₁ * y₁) * (x₂ * y₂) = star y₁ * ((star x₁ * x₂) * y₂) := by
              simp only [star_mul, mul_assoc]
          _ = star y₁ * (y₂ * (star y₂ * (star x₁ * x₂) * y₂)) := by
              rw [idempotent_mul_eq_mul_conj y₂ (I.compatible hx₁ hx₂).1]
          _ = (star y₁ * y₂) * (star y₂ * (star x₁ * x₂) * y₂) := by simp only [mul_assoc]
      exact h1 ▸ mul_mem_idempotents (J.compatible hy₁ hy₂).1
        (conj_mem_idempotents y₂ (I.compatible hx₁ hx₂).1)
    · have h2 : (x₁ * y₁) * star (x₂ * y₂) =
          (x₁ * star x₂) * (star (star x₂) * (y₁ * star y₂) * star x₂) := by
        calc (x₁ * y₁) * star (x₂ * y₂) = x₁ * ((y₁ * star y₂) * star x₂) := by
              simp only [star_mul, mul_assoc]
          _ = x₁ * (star x₂ * (star (star x₂) * (y₁ * star y₂) * star x₂)) := by
              rw [idempotent_mul_eq_mul_conj (star x₂) (J.compatible hy₁ hy₂).2]
          _ = (x₁ * star x₂) * (star (star x₂) * (y₁ * star y₂) * star x₂) := by
              simp only [mul_assoc]
      exact h2 ▸ mul_mem_idempotents (I.compatible hx₁ hx₂).2
        (conj_mem_idempotents (star x₂) (J.compatible hy₁ hy₂).2)
  sup_mem' := by
    rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    have hx12 := I.compatible hx₁ hx₂; have hy12 := J.compatible hy₁ hy₂
    have hle1 : x₁ * y₁ ≤ (x₁ ⊔ x₂) * (y₁ ⊔ y₂) := DistInvSemigroup.mul_le_mul
      ((DistInvSemigroup.isLUB_sup_of_areCompatible hx12).1 (Or.inl rfl))
      ((DistInvSemigroup.isLUB_sup_of_areCompatible hy12).1 (Or.inl rfl))
    have hle2 : x₂ * y₂ ≤ (x₁ ⊔ x₂) * (y₁ ⊔ y₂) := DistInvSemigroup.mul_le_mul
      ((DistInvSemigroup.isLUB_sup_of_areCompatible hx12).1 (Or.inr rfl))
      ((DistInvSemigroup.isLUB_sup_of_areCompatible hy12).1 (Or.inr rfl))
    have hsup_le : (x₁ * y₁) ⊔ (x₂ * y₂) ≤ (x₁ ⊔ x₂) * (y₁ ⊔ y₂) :=
      (DistInvSemigroup.isLUB_sup_of_areCompatible
        (DistInvSemigroup.areCompatible_of_le_of_le hle1 hle2)).2
        (by rintro _ (rfl | rfl) <;> assumption)
    refine ⟨x₁ ⊔ x₂, I.sup_mem hx₁ hx₂,
      (y₁ ⊔ y₂) * star ((x₁ * y₁) ⊔ (x₂ * y₂)) * ((x₁ * y₁) ⊔ (x₂ * y₂)),
      J.down_closed (by
        rw [mul_assoc]; exact DistInvSemigroup.mul_idempotent_le (x := y₁ ⊔ y₂)
          (star_mul_self_mem_idempotents _)) (J.sup_mem hy₁ hy₂), ?_⟩
    simp only [← mul_assoc]; exact (DistInvSemigroup.le_iff_eq_mul_star_self _ _).mp hsup_le

/-- Involution of a compatible ideal in a distributive inverse semigroup. -/
def starIdeal (I : DistInvIdeal A) : DistInvIdeal A where
  carrier := {x : A | star x ∈ I}
  zero_mem' := by simp [I.zero_mem]
  down_closed' := fun _ _ hxy hy ↦ I.down_closed (DistInvSemigroup.star_mono hxy) hy
  compatible' := fun x hx y hy ↦ by
    have h := I.compatible hx hy; rw [areCompatible_iff, star_star, star_star] at h
    exact ⟨h.2, h.1⟩
  sup_mem' := fun x y hx hy ↦ by
    have h := I.compatible hx hy; rw [areCompatible_iff, star_star, star_star] at h
    change star (x ⊔ y) ∈ I
    rw [DistInvSemigroup.star_sup_of_areCompatible ⟨h.2, h.1⟩]; exact I.sup_mem hx hy

private lemma subset_idempotents_of_sq_eq {E : DistInvIdeal A}
    (hE : mul E E = E) : (E : Set A) ⊆ idempotents A := by
  intro e he
  rcases (hE.symm ▸ he : e ∈ mul E E) with ⟨x, hx, y, hy, rfl⟩
  have hle_x : x * y ≤ x := by
    calc x * y = (x * star x * x) * y := by rw [InverseSemigroup.mul_star_mul_self x]
      _ = x * (star x * (x * y)) := by simp only [mul_assoc]
      _ ≤ x * 1 := DistInvSemigroup.mul_le_mul le_rfl
          (DistInvSemigroup.mem_idempotents_iff_le_one.mp (E.compatible hx he).1)
      _ = x := DistInvSemigroup.mul_one x
  have hle_y : x * y ≤ y := by
    calc x * y = x * (y * star y * y) := by rw [InverseSemigroup.mul_star_mul_self y]
      _ = ((x * y) * star y) * y := by simp only [mul_assoc]
      _ ≤ 1 * y := DistInvSemigroup.mul_le_mul
          (DistInvSemigroup.mem_idempotents_iff_le_one.mp (E.compatible he hy).2) le_rfl
      _ = y := DistInvSemigroup.one_mul y
  have hxe : x * (x * y) = x * y := by
    have hy_eq := (DistInvSemigroup.le_iff_eq_mul_star_self (x * y) y).mp hle_y
    calc x * (x * y) = x * (y * star (x * y) * (x * y)) := by conv_lhs => rw [hy_eq]
      _ = (x * y) * star (x * y) * (x * y) := by simp only [mul_assoc]
      _ = x * y := InverseSemigroup.mul_star_mul_self (x * y)
  have hx_eq := (DistInvSemigroup.le_iff_eq_mul_star_self (x * y) x).mp hle_x
  have hleft_x : ((x * y) * star (x * y)) * x = x * y := by
    apply star_injective
    calc star (((x * y) * star (x * y)) * x) = (star x * (x * y)) * star (x * y) := by
          simp only [star_mul, star_star, mul_assoc]
      _ = (star (x * y) * (x * y)) * star (x * y) := by
          rw [star_mul_eq_star_mul_self_of_eq hx_eq]
      _ = star (x * y) := star_mul_self_mul_star (x * y)
  rw [mem_idempotents_iff]
  calc (x * y) * (x * y) = (((x * y) * star (x * y)) * x) * (x * y) := by rw [hleft_x]
    _ = ((x * y) * star (x * y)) * (x * (x * y)) := mul_assoc _ x (x * y)
    _ = (x * y) * star (x * y) * (x * y) := by rw [hxe]
    _ = x * y := InverseSemigroup.mul_star_mul_self (x * y)

private lemma sq_eq_of_subset_idempotents {I J : DistInvIdeal A}
    (hsub : (mul I J : Set A) ⊆ idempotents A) :
    mul (mul I J) (mul I J) = mul I J := by
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩
    exact (mul I J).down_closed ((DistInvSemigroup.mul_le_mul
      (DistInvSemigroup.mem_idempotents_iff_le_one.mp (hsub ⟨x, hx, y, hy, rfl⟩)) le_rfl).trans_eq
      (DistInvSemigroup.one_mul w)) hw
  · rcases hz with ⟨x, hx, y, hy, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, x * y, ⟨x, hx, y, hy, rfl⟩,
      (mem_idempotents_iff.mp (hsub ⟨x, hx, y, hy, rfl⟩)).symm⟩
end Ops

/-- The compatible ideals of a distributive inverse semigroup form an inverse semigroup. -/
instance instInverseSemigroup (A : Type*) [DistInvSemigroup A] :
    InverseSemigroup (DistInvIdeal A) where
  mul := mul
  star := starIdeal
  mul_assoc I J K := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩
      exact ⟨x, hx, y * w, ⟨y, hy, w, hw, rfl⟩, mul_assoc x y w⟩
    · rintro ⟨x, hx, _, ⟨y, hy, w, hw, rfl⟩, rfl⟩
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, w, hw, (mul_assoc x y w).symm⟩
  star_involutive I := by ext x; change star (star x) ∈ I ↔ x ∈ I; rw [star_star]
  star_mul I J := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, y, hy, hz⟩
      refine ⟨star y, ?_, star x, ?_, ?_⟩
      · change star (star y) ∈ J; rwa [star_star]
      · change star (star x) ∈ I; rwa [star_star]
      · simpa only [star_mul, star_star] using congrArg star hz
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨star v, hv, star u, hu, star_mul u v⟩
  mul_star_mul_self I := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨z * star z, ⟨z, hz, star z, by
      change star (star z) ∈ I; rwa [star_star], rfl⟩, z, hz,
      (InverseSemigroup.mul_star_mul_self z).symm⟩⟩
    rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩
    have hxy := (I.compatible hx hy).2; rw [star_star] at hxy
    exact I.down_closed ((DistInvSemigroup.mul_le_mul
      (DistInvSemigroup.mem_idempotents_iff_le_one.mp hxy) le_rfl).trans_eq
      (DistInvSemigroup.one_mul w)) hw
  comm_of_idempotent {E F} hE hF := by
    have hEsub := subset_idempotents_of_sq_eq hE
    have hFsub := subset_idempotents_of_sq_eq hF
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y, hy, x, hx, InverseSemigroup.comm_of_idempotent
        (mem_idempotents_iff.mp (hEsub hx)) (mem_idempotents_iff.mp (hFsub hy))⟩
    · rintro ⟨y, hy, x, hx, rfl⟩
      exact ⟨x, hx, y, hy, InverseSemigroup.comm_of_idempotent
        (mem_idempotents_iff.mp (hFsub hy)) (mem_idempotents_iff.mp (hEsub hx))⟩

section Closure
variable {A : Type*} [DistInvSemigroup A]

@[simp] theorem mem_mul_iff {I J : DistInvIdeal A} {z : A} :
    z ∈ I * J ↔ ∃ x ∈ I, ∃ y ∈ J, z = x * y := Iff.rfl

@[simp] theorem mem_star_iff {I : DistInvIdeal A} {x : A} : x ∈ star I ↔ star x ∈ I := Iff.rfl

/-- Inductive ideal closure of a subset `U : Set A` under `0`, downward closure, and `⊔`. -/
inductive IdealClosure (U : Set A) : A → Prop
  | zero : IdealClosure U 0
  | of_mem {x : A} : x ∈ U → IdealClosure U x
  | down {x y : A} : x ≤ y → IdealClosure U y → IdealClosure U x
  | sup {x y : A} : IdealClosure U x → IdealClosure U y → IdealClosure U (x ⊔ y)

private inductive IdealClosureN (U : Set A) : ℕ → A → Prop
  | zero : IdealClosureN U 0 0
  | of_mem {x : A} : x ∈ U → IdealClosureN U 0 x
  | down (n : ℕ) {x y : A} : x ≤ y → IdealClosureN U n y → IdealClosureN U (n + 1) x
  | sup (m n : ℕ) {x y : A} :
      IdealClosureN U m x → IdealClosureN U n y → IdealClosureN U (m + n + 1) (x ⊔ y)

private lemma idealClosure_iff_exists_idealClosureN {U : Set A} {x : A} :
    IdealClosure U x ↔ ∃ n, IdealClosureN U n x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · induction hx with
    | zero => exact ⟨0, IdealClosureN.zero⟩
    | of_mem h => exact ⟨0, IdealClosureN.of_mem h⟩
    | down hle _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, IdealClosureN.down n hle hn⟩
    | sup _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨m, hm⟩; rcases ih₂ with ⟨n, hn⟩
      exact ⟨m + n + 1, IdealClosureN.sup m n hm hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero => exact IdealClosure.zero
    | of_mem h => exact IdealClosure.of_mem h
    | down _ hle _ ih => exact IdealClosure.down hle ih
    | sup _ _ _ _ ih₁ ih₂ => exact IdealClosure.sup ih₁ ih₂

private lemma areCompatible_sup_left {x₁ x₂ y : A}
    (hx₁ : AreCompatible x₁ y) (hx₂ : AreCompatible x₂ y) (h12 : AreCompatible x₁ x₂) :
    AreCompatible (x₁ ⊔ x₂) y := by
  refine ⟨?_, ?_⟩
  · rw [DistInvSemigroup.star_sup_of_areCompatible h12,
      DistInvSemigroup.sup_mul_of_areCompatible (by
        rw [areCompatible_iff, star_star, star_star]; exact ⟨h12.2, h12.1⟩)]
    exact DistInvSemigroup.sup_mem_idempotents hx₁.1 hx₂.1
  · rw [DistInvSemigroup.sup_mul_of_areCompatible h12]
    exact DistInvSemigroup.sup_mem_idempotents hx₁.2 hx₂.2

/-- Ideal closure of a compatible subset is compatible. -/
theorem idealClosure_compatible {U : Set A} (hU : IsCompatibleSet U) :
    IsCompatibleSet {x : A | IdealClosure U x} := by
  have h0 : ∀ z : A, AreCompatible (0 : A) z := fun z ↦ by
    refine ⟨?_, ?_⟩ <;> simp [mem_idempotents_iff, DistInvSemigroup.zero_mul]
  have hbound : ∀ k m n x y, m + n ≤ k →
      IdealClosureN U m x → IdealClosureN U n y → AreCompatible x y := by
    intro k
    induction k with
    | zero =>
      intro m n x y hmn hx hy
      have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0; subst hn0
      cases hx with
      | zero => exact h0 y
      | of_mem hxU => cases hy with | zero => exact (h0 _).symm | of_mem hyU => exact hU hxU hyU
    | succ k ih =>
      intro m n x y hmn hx hy
      cases hx with
      | zero => exact h0 y
      | of_mem hxU =>
        cases hy with
        | zero => exact (h0 _).symm
        | of_mem hyU => exact hU hxU hyU
        | @down n' _ y' hle hy' =>
          exact DistInvSemigroup.AreCompatible.of_le le_rfl hle
            (ih 0 n' x y' (by omega) (IdealClosureN.of_mem hxU) hy')
        | @sup n₁ n₂ y₁ y₂ hy₁ hy₂ =>
          exact (areCompatible_sup_left
            (ih n₁ 0 y₁ x (by omega) hy₁ (IdealClosureN.of_mem hxU))
            (ih n₂ 0 y₂ x (by omega) hy₂ (IdealClosureN.of_mem hxU))
            (ih n₁ n₂ y₁ y₂ (by omega) hy₁ hy₂)).symm
      | @down m' _ x' hle hx' =>
        exact DistInvSemigroup.AreCompatible.of_le hle le_rfl (ih m' n x' y (by omega) hx' hy)
      | @sup m₁ m₂ x₁ x₂ hx₁ hx₂ =>
        exact areCompatible_sup_left
          (ih m₁ n x₁ y (by omega) hx₁ hy) (ih m₂ n x₂ y (by omega) hx₂ hy)
          (ih m₁ m₂ x₁ x₂ (by omega) hx₁ hx₂)
  intro x hx y hy
  rcases idealClosure_iff_exists_idealClosureN.mp hx with ⟨m, hm⟩
  rcases idealClosure_iff_exists_idealClosureN.mp hy with ⟨n, hn⟩
  exact hbound (m + n) m n x y le_rfl hm hn

/-- The union of a compatible family of ideals is a compatible subset. -/
theorem isCompatibleSet_biUnion {𝒜 : Set (DistInvIdeal A)} (h𝒜 : IsCompatibleSet 𝒜) :
    IsCompatibleSet (⋃ I ∈ 𝒜, (I : Set A)) := by
  rintro x hx y hy
  rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
  rcases Set.mem_iUnion₂.mp hy with ⟨J, hJ, hyJ⟩
  have hIJ := h𝒜 hI hJ
  have hx' : star x ∈ star I := by rw [mem_star_iff, star_star]; exact hxI
  have hy' : star y ∈ star J := by rw [mem_star_iff, star_star]; exact hyJ
  exact ⟨subset_idempotents_of_sq_eq hIJ.1 (mem_mul_iff.mpr ⟨star x, hx', y, hyJ, rfl⟩),
    subset_idempotents_of_sq_eq hIJ.2 (mem_mul_iff.mpr ⟨x, hxI, star y, hy', rfl⟩)⟩
end Closure

/-- Supremum operation on `DistInvIdeal A`. -/
noncomputable instance instSupSet (A : Type*) [DistInvSemigroup A] : SupSet (DistInvIdeal A) where
  sSup 𝒜 := by
    classical
    exact if h𝒜 : IsCompatibleSet 𝒜 then
      { carrier := {x : A | IdealClosure (⋃ I ∈ 𝒜, (I : Set A)) x}
        zero_mem' := IdealClosure.zero
        down_closed' := fun _ _ hxy hy ↦ IdealClosure.down hxy hy
        compatible' := idealClosure_compatible (isCompatibleSet_biUnion h𝒜)
        sup_mem' := fun _ _ hx hy ↦ IdealClosure.sup hx hy }
    else botIdeal

private lemma mem_sSup_iff_idealClosure {A : Type*} [DistInvSemigroup A]
    {𝒜 : Set (DistInvIdeal A)} (h𝒜 : IsCompatibleSet 𝒜)
    {x : A} : x ∈ sSup 𝒜 ↔ IdealClosure (⋃ I ∈ 𝒜, (I : Set A)) x := by
  classical
  change x ∈ (if h : IsCompatibleSet 𝒜 then _ else botIdeal) ↔ _
  rw [dite_eq_left h𝒜]
  rfl

/-- The compatible ideals of a distributive inverse semigroup form a pseudogroup. -/
noncomputable instance instPseudogroup (A : Type*) [DistInvSemigroup A] :
    Pseudogroup (DistInvIdeal A) where
  le_iff_eq_mul_star_self I J := by
    refine ⟨fun hIJ ↦ ?_, fun h ↦ ?_⟩
    · ext z; simp only [mem_mul_iff, mem_star_iff]
      refine ⟨fun hz ↦ ⟨z * star z, ⟨z, hIJ hz, star z, by simpa using hz, rfl⟩, z, hz,
        (InverseSemigroup.mul_star_mul_self z).symm⟩, ?_⟩
      rintro ⟨_, ⟨y, hyJ, w, hw, rfl⟩, u, hu, rfl⟩
      have hyw := (J.compatible hyJ (hIJ hw)).2; rw [star_star] at hyw
      exact I.down_closed ((DistInvSemigroup.mul_le_mul
        (DistInvSemigroup.mem_idempotents_iff_le_one.mp hyw) le_rfl).trans_eq
        (DistInvSemigroup.one_mul u)) hu
    · intro z hz; rw [h] at hz
      rcases mem_mul_iff.mp hz with ⟨_, ⟨y, hyJ, w, hw, rfl⟩, u, huI, rfl⟩
      rw [mem_star_iff] at hw
      have hwu := (I.compatible hw huI).1; rw [star_star] at hwu
      exact J.down_closed ((mul_assoc y w u).trans_le ((DistInvSemigroup.mul_le_mul le_rfl
        (DistInvSemigroup.mem_idempotents_iff_le_one.mp hwu)).trans_eq
        (DistInvSemigroup.mul_one y))) hyJ
  isLUB_sSup {𝒜} h𝒜 := by
    refine ⟨fun I hI x hx ↦ ?_, fun B hB x hx ↦ ?_⟩
    · change x ∈ sSup 𝒜; rw [mem_sSup_iff_idealClosure h𝒜]
      exact IdealClosure.of_mem (Set.mem_iUnion₂.mpr ⟨I, hI, hx⟩)
    · change x ∈ sSup 𝒜 at hx; rw [mem_sSup_iff_idealClosure h𝒜] at hx
      induction hx with
      | zero => exact B.zero_mem
      | of_mem hy => rcases Set.mem_iUnion₂.mp hy with ⟨I, hI, hyI⟩; exact hB hI hyI
      | down hle _ ih => exact B.down_closed hle ih
      | sup _ _ ih₁ ih₂ => exact B.sup_mem ih₁ ih₂
  mul_sSup_of_isCompatibleSet I {𝒜} h𝒜 := by
    have hc := isCompatibleSet_image_mul_left h𝒜 I
    refine le_antisymm ?_ (fun z hz ↦ ?_)
    · rintro z ⟨a, ha, y, hy, rfl⟩
      change a * y ∈ sSup ((I * ·) '' 𝒜)
      rw [mem_sSup_iff_idealClosure h𝒜] at hy; rw [mem_sSup_iff_idealClosure hc]
      induction hy with
      | zero => rw [DistInvSemigroup.mul_zero]; exact IdealClosure.zero
      | of_mem hyU =>
        rcases Set.mem_iUnion₂.mp hyU with ⟨J, hJ, hyJ⟩
        exact IdealClosure.of_mem
          (Set.mem_iUnion₂.mpr ⟨I * J, ⟨J, hJ, rfl⟩, ⟨a, ha, _, hyJ, rfl⟩⟩)
      | down hle _ ih => exact IdealClosure.down (DistInvSemigroup.mul_le_mul le_rfl hle) ih
      | sup hy₁ hy₂ ih₁ ih₂ =>
        rw [DistInvSemigroup.mul_sup_of_areCompatible a
          ((idealClosure_compatible (isCompatibleSet_biUnion h𝒜)) hy₁ hy₂)]
        exact IdealClosure.sup ih₁ ih₂
    · change z ∈ sSup ((I * ·) '' 𝒜) at hz; rw [mem_sSup_iff_idealClosure hc] at hz
      induction hz with
      | zero => exact (I * sSup 𝒜).zero_mem
      | of_mem hyU =>
        rcases Set.mem_iUnion₂.mp hyU with ⟨_, ⟨J, hJ, rfl⟩, a, ha, b, hb, rfl⟩
        exact ⟨a, ha, b, (mem_sSup_iff_idealClosure h𝒜).mpr
          (IdealClosure.of_mem (Set.mem_iUnion₂.mpr ⟨J, hJ, hb⟩)), rfl⟩
      | down hle _ ih => exact (I * sSup 𝒜).down_closed hle ih
      | sup _ _ ih₁ ih₂ => exact (I * sSup 𝒜).sup_mem ih₁ ih₂
  sSup_mul_of_isCompatibleSet {𝒜} h𝒜 I := by
    have hc := isCompatibleSet_image_mul_right h𝒜 I
    refine le_antisymm ?_ (fun z hz ↦ ?_)
    · rintro z ⟨y, hy, a, ha, rfl⟩
      change y * a ∈ sSup ((· * I) '' 𝒜)
      rw [mem_sSup_iff_idealClosure h𝒜] at hy; rw [mem_sSup_iff_idealClosure hc]
      induction hy with
      | zero => rw [DistInvSemigroup.zero_mul]; exact IdealClosure.zero
      | of_mem hyU =>
        rcases Set.mem_iUnion₂.mp hyU with ⟨J, hJ, hyJ⟩
        exact IdealClosure.of_mem
          (Set.mem_iUnion₂.mpr ⟨J * I, ⟨J, hJ, rfl⟩, ⟨_, hyJ, a, ha, rfl⟩⟩)
      | down hle _ ih => exact IdealClosure.down (DistInvSemigroup.mul_le_mul hle le_rfl) ih
      | sup hy₁ hy₂ ih₁ ih₂ =>
        rw [DistInvSemigroup.sup_mul_of_areCompatible
          ((idealClosure_compatible (isCompatibleSet_biUnion h𝒜)) hy₁ hy₂) a]
        exact IdealClosure.sup ih₁ ih₂
    · change z ∈ sSup ((· * I) '' 𝒜) at hz; rw [mem_sSup_iff_idealClosure hc] at hz
      induction hz with
      | zero => exact (sSup 𝒜 * I).zero_mem
      | of_mem hyU =>
        rcases Set.mem_iUnion₂.mp hyU with ⟨_, ⟨J, hJ, rfl⟩, b, hb, a, ha, rfl⟩
        exact ⟨b, (mem_sSup_iff_idealClosure h𝒜).mpr
          (IdealClosure.of_mem (Set.mem_iUnion₂.mpr ⟨J, hJ, hb⟩)), a, ha, rfl⟩
      | down hle _ ih => exact (sSup 𝒜 * I).down_closed hle ih
      | sup _ _ ih₁ ih₂ => exact (sSup 𝒜 * I).sup_mem ih₁ ih₂

/-- The principal compatible ideal ${\downarrow a} = \{x \in A \mid x \le a\}$ generated by
$a \in A$. -/
def principal {A : Type*} [DistInvSemigroup A] (a : A) : DistInvIdeal A where
  carrier := Set.Iic a
  zero_mem' := DistInvSemigroup.zero_le a
  down_closed' _ _ hxy hy := hxy.trans hy
  compatible' _ hx _ hy := DistInvSemigroup.areCompatible_of_le_of_le hx hy
  sup_mem' _ _ hx hy :=
    (DistInvSemigroup.isLUB_sup_of_areCompatible
      (DistInvSemigroup.areCompatible_of_le_of_le hx hy)).2
      (by rintro _ (rfl | rfl) <;> assumption)

@[simp] theorem mem_principal_iff {A : Type*} [DistInvSemigroup A] {a x : A} :
    x ∈ principal a ↔ x ≤ a := Iff.rfl

/-- The principal ideal embedding $a \mapsto {\downarrow a}$ from a distributive inverse
semigroup $A$ into its ideal completion $\mathbf{I}(A)$. -/
noncomputable def principalHom (A : Type*) [instA : DistInvSemigroup A] :
    @DistInvSemigroupHom A (DistInvIdeal A)
      instA (Pseudogroup.toDistInvSemigroup (DistInvIdeal A)) :=
  @DistInvSemigroupHom.mk A (DistInvIdeal A)
    instA (Pseudogroup.toDistInvSemigroup (DistInvIdeal A))
    principal
    (fun a b ↦ by
      ext z
      refine ⟨fun (hz : z ≤ a * b) ↦ ⟨a, le_rfl, b * star z * z, by
        rw [mul_assoc]; exact DistInvSemigroup.mul_idempotent_le (x := b)
          (star_mul_self_mem_idempotents z), ?_⟩,
        by rintro ⟨x, hxa, y, hyb, rfl⟩; exact DistInvSemigroup.mul_le_mul hxa hyb⟩
      simp only [← mul_assoc]; exact (DistInvSemigroup.le_iff_eq_mul_star_self z (a * b)).mp hz)
    (by
      refine le_antisymm ?_ ?_
      · refine Pseudogroup.mem_idempotents_iff_le_one.mp (mem_idempotents_iff.mpr ?_)
        ext z
        refine ⟨?_, fun (hz : z ≤ 1) ↦ ?_⟩
        · rintro ⟨x, hx1, y, hy1, rfl⟩
          exact (DistInvSemigroup.mul_le_mul hx1 hy1).trans_eq (DistInvSemigroup.one_mul 1)
        · have hz_idem := DistInvSemigroup.mem_idempotents_iff_le_one.mpr hz
          refine ⟨z * star z, ?_, z, hz, (InverseSemigroup.mul_star_mul_self z).symm⟩
          rwa [star_eq_self_of_mem_idempotents hz_idem, mem_idempotents_iff.mp hz_idem]
      · change sSup (idempotents (DistInvIdeal A)) ≤ principal 1
        exact Pseudogroup.sSup_le_of_isCompatibleSet isCompatibleSet_idempotents
          (fun E hE x hxE ↦ DistInvSemigroup.mem_idempotents_iff_le_one.mp
            (subset_idempotents_of_sq_eq hE hxE)))
    (by
      ext z
      have h0 : (sSup (∅ : Set (DistInvIdeal A))) = botIdeal :=
        le_antisymm (Pseudogroup.sSup_le_of_isCompatibleSet isCompatibleSet_empty
          (fun _ h ↦ False.elim h)) (fun _ h ↦ by
            rw [show _ = (0 : A) from h]; exact (sSup (∅ : Set (DistInvIdeal A))).zero_mem)
      change z ≤ 0 ↔ z ∈ sSup (∅ : Set (DistInvIdeal A)); rw [h0]
      exact ⟨fun hz ↦ le_antisymm hz (DistInvSemigroup.zero_le z), fun hz ↦ hz ▸ le_rfl⟩)
    (fun a b ↦ by
      ext z
      change z ≤ a ⊓ b ↔ z ∈ sSup {I : DistInvIdeal A | I ≤ principal a ∧ I ≤ principal b}
      have hc : IsCompatibleSet {I : DistInvIdeal A | I ≤ principal a ∧ I ≤ principal b} :=
        fun _ h₁ _ h₂ ↦ Pseudogroup.areCompatible_of_le_of_le h₁.1 h₂.1
      have hmem : principal (a ⊓ b) ∈ {I : DistInvIdeal A | I ≤ principal a ∧ I ≤ principal b} :=
        ⟨fun _ hx ↦ hx.trans inf_le_left, fun _ hx ↦ hx.trans inf_le_right⟩
      refine ⟨fun hz ↦ Pseudogroup.le_sSup_of_isCompatibleSet hc hmem hz, fun hz ↦ ?_⟩
      exact (Pseudogroup.sSup_le_of_isCompatibleSet hc (b := principal (a ⊓ b))
        (fun _ hI _ hxI ↦ le_inf (hI.1 hxI) (hI.2 hxI))) hz)
    (fun {a b} hab ↦ by
      have hp : AreCompatible (principal a) (principal b) :=
        ⟨mem_idempotents_iff.mpr (sq_eq_of_subset_idempotents (by
          rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [mem_star_iff, mem_principal_iff] at hx; rw [mem_principal_iff] at hy
          have h := (DistInvSemigroup.AreCompatible.of_le hx hy hab).1; rwa [star_star] at h)),
         mem_idempotents_iff.mpr (sq_eq_of_subset_idempotents (by
          rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [mem_principal_iff] at hx; rw [mem_star_iff, mem_principal_iff] at hy
          have h := (DistInvSemigroup.AreCompatible.of_le hx hy hab).2; rwa [star_star] at h))⟩
      have hpair : IsCompatibleSet ({principal a, principal b} : Set (DistInvIdeal A)) := by
        rintro u (rfl | rfl) v (rfl | rfl)
        exacts [AreCompatible.refl _, hp, hp.symm, AreCompatible.refl _]
      change principal (a ⊔ b) = sSup {principal a, principal b}
      refine le_antisymm ?_
        (Pseudogroup.sSup_le_of_isCompatibleSet hpair (by
          rintro _ (rfl | rfl) x hx
          · exact hx.trans ((DistInvSemigroup.isLUB_sup_of_areCompatible hab).1 (Or.inl rfl))
          · exact hx.trans ((DistInvSemigroup.isLUB_sup_of_areCompatible hab).1 (Or.inr rfl))))
      intro z hz
      have ha := Pseudogroup.le_sSup_of_isCompatibleSet hpair (Or.inl rfl) (le_rfl : a ≤ a)
      have hb := Pseudogroup.le_sSup_of_isCompatibleSet hpair (Or.inr rfl) (le_rfl : b ≤ b)
      exact (sSup ({principal a, principal b} : Set (DistInvIdeal A))).down_closed hz
        ((sSup ({principal a, principal b} : Set (DistInvIdeal A))).sup_mem ha hb))

/-- The principal ideal homomorphism $A \to \mathbf{I}(A)$ is injective. -/
theorem principalHom_injective (A : Type*) [DistInvSemigroup A] :
    Function.Injective (principalHom A) := by
  intro a b hab
  have h : ∀ x, x ∈ principalHom A a ↔ x ∈ principalHom A b := fun x ↦ hab ▸ Iff.rfl
  have ha : a ∈ principalHom A a := (le_rfl : a ≤ a)
  have hb : b ∈ principalHom A b := (le_rfl : b ≤ b)
  exact le_antisymm ((h a).mp ha) ((h b).mpr hb)

/-- The compatible ideal of `A` generated by an order ideal `J` of idempotents `idempotents A`. -/
def idealOfOrderIdeal {A : Type*} [DistInvSemigroup A]
    (J : Order.Ideal (idempotents A)) : DistInvIdeal A where
  carrier := Subtype.val '' (J : Set (idempotents A))
  zero_mem' := by
    rcases J.nonempty with ⟨e₀, he₀J⟩
    exact ⟨⟨0, DistInvSemigroup.mem_idempotents_iff_le_one.mpr (DistInvSemigroup.zero_le 1)⟩,
      J.lower (DistInvSemigroup.zero_le e₀.val) he₀J, rfl⟩
  down_closed' := by
    rintro x _ hxy ⟨e, heJ, rfl⟩
    exact ⟨⟨x, DistInvSemigroup.mem_idempotents_iff_le_one.mpr
      (hxy.trans (DistInvSemigroup.mem_idempotents_iff_le_one.mp e.prop))⟩,
      J.lower hxy heJ, rfl⟩
  compatible' := by
    rintro _ ⟨e₁, _, rfl⟩ _ ⟨e₂, _, rfl⟩; exact AreCompatible.of_mem_idempotents e₁.prop e₂.prop
  sup_mem' := by
    rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
    rcases J.directed e₁ he₁ e₂ he₂ with ⟨e₃, he₃, h13, h23⟩
    have hsup_le : e₁.val ⊔ e₂.val ≤ e₃.val :=
      (DistInvSemigroup.isLUB_sup_of_areCompatible
        (AreCompatible.of_mem_idempotents e₁.prop e₂.prop)).2
        (by rintro _ (rfl | rfl) <;> assumption)
    exact ⟨⟨e₁.val ⊔ e₂.val, DistInvSemigroup.sup_mem_idempotents e₁.prop e₂.prop⟩,
      J.lower hsup_le he₃, rfl⟩

/-- Canonical order isomorphism between the idempotents $E(\mathbf{I}(A))$ of the ideal
completion and the lattice of order ideals $\mathrm{Idl}(E(A))$. -/
def idempotentsOrderIsoIdeal (A : Type*) [DistInvSemigroup A] :
    idempotents (DistInvIdeal A) ≃o Order.Ideal (idempotents A) where
  toFun E :=
    { carrier := {e : idempotents A | e.val ∈ E.val}
      lower' := fun _ _ hle he₂ ↦ E.val.down_closed hle he₂
      nonempty' := ⟨⟨0, DistInvSemigroup.mem_idempotents_iff_le_one.mpr
        (DistInvSemigroup.zero_le 1)⟩, E.val.zero_mem⟩
      directed' := fun e₁ he₁ e₂ he₂ ↦ by
        have hc := DistInvSemigroup.areCompatible_of_le_of_le
          (DistInvSemigroup.mem_idempotents_iff_le_one.mp e₁.prop)
          (DistInvSemigroup.mem_idempotents_iff_le_one.mp e₂.prop)
        exact ⟨⟨e₁.val ⊔ e₂.val, DistInvSemigroup.sup_mem_idempotents e₁.prop e₂.prop⟩,
          E.val.sup_mem he₁ he₂,
          (DistInvSemigroup.isLUB_sup_of_areCompatible hc).1 (Or.inl rfl),
          (DistInvSemigroup.isLUB_sup_of_areCompatible hc).1 (Or.inr rfl)⟩ }
  invFun J :=
    ⟨idealOfOrderIdeal J, by
      change mul (idealOfOrderIdeal J) (idealOfOrderIdeal J) = idealOfOrderIdeal J
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨e₁, he₁, rfl⟩, _, ⟨e₂, he₂, rfl⟩, rfl⟩
        exact ⟨⟨e₁.val * e₂.val, mul_mem_idempotents e₁.prop e₂.prop⟩,
          J.lower (DistInvSemigroup.mul_idempotent_le e₂.prop) he₁, rfl⟩
      · rintro ⟨e, heJ, rfl⟩
        exact ⟨e.val, ⟨e, heJ, rfl⟩, e.val, ⟨e, heJ, rfl⟩,
          (mem_idempotents_iff.mp e.prop).symm⟩⟩
  left_inv E := by
    apply Subtype.ext; ext x
    change x ∈ Subtype.val '' {e : idempotents A | e.val ∈ E.val} ↔ x ∈ E.val
    refine ⟨?_, fun hx ↦ ⟨⟨x, subset_idempotents_of_sq_eq E.prop hx⟩, hx, rfl⟩⟩
    rintro ⟨e, he, rfl⟩; exact he
  right_inv J := by
    ext e
    change e.val ∈ Subtype.val '' (J : Set (idempotents A)) ↔ e ∈ J
    refine ⟨?_, fun he ↦ ⟨e, he, rfl⟩⟩
    rintro ⟨e', he', hval⟩; exact Subtype.ext hval ▸ he'
  map_rel_iff' := by
    intro E F
    rw [← Order.Ideal.coe_subset_coe]
    refine ⟨fun h x hxE ↦ ?_, fun hEF e heE ↦ hEF heE⟩
    exact h (a := ⟨x, subset_idempotents_of_sq_eq E.prop hxE⟩) hxE

end DistInvIdeal
