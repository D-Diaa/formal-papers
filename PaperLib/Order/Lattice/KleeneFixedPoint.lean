module

public import PaperLib.Order.Lattice.InvolutionLattice

/-!
# Kleene Fixed Points and Dual-Join De Morgan Constructors

This module extends the involution, De Morgan, and Kleene lattice hierarchy (`InvolutionLattice`,
`InvolutionLattice.DeMorganAlgebra`, `InvolutionLattice.IsKleeneRegular`, `KleeneThreeChain`) with
the theory of involution fixed points and dual-join De Morgan constructors:

1. **Kleene fixed points (`InvolutionLattice.IsKleeneFixedPoint`)**:
   - Elements $u \in L$ fixed by the involution ($u' = u$), invariance under the involution
     (`InvolutionLattice.isKleeneFixedPoint_inv_iff`), and concrete positive and negative witnesses
     on `KleeneThreeChain`.
2. **Dual-join De Morgan constructors (`InvolutionLattice.ofInvSup`,
   `InvolutionLattice.DeMorganAlgebra.ofInvSup`)**:
   - Equivalence of order-reversing antitonicity with the De Morgan join identity
     $f(a \sqcup b) = f(a) \sqcap f(b)$ for any involutive unary map on a lattice
     (`InvolutionLattice.inv_antitone_iff_inv_sup`), yielding constructors for `InvolutionLattice`
     and `InvolutionLattice.DeMorganAlgebra`.
3. **Sandwich bounds and uniqueness under Kleene regularity**:
   - Under `InvolutionLattice.IsKleeneRegular`, every Kleene fixed point separates all
     contradictions $a \sqcap a'$ from all excluded-middle joins $b \sqcup b'$ and is therefore
     unique (`InvolutionLattice.IsKleeneRegular.eq_of_isKleeneFixedPoint`), whereas any separating
     element conversely implies Kleene regularity
     (`InvolutionLattice.isKleeneRegular_of_exists_between`).

## Main declarations

- `InvolutionLattice.IsKleeneFixedPoint`, `InvolutionLattice.isKleeneFixedPoint_iff`,
  `InvolutionLattice.isKleeneFixedPoint_inv_iff`: involution fixed points on `InvolutionLattice`.
- `InvolutionLattice.inv_antitone_iff_inv_sup`, `InvolutionLattice.ofInvSup`,
  `InvolutionLattice.DeMorganAlgebra.ofInvSup`: dual-join characterization and constructors for
  involution lattices and De Morgan algebras.
- `InvolutionLattice.IsKleeneRegular.inf_inv_le_of_isKleeneFixedPoint`,
  `InvolutionLattice.IsKleeneRegular.le_sup_inv_of_isKleeneFixedPoint`,
  `InvolutionLattice.IsKleeneRegular.eq_of_isKleeneFixedPoint`,
  `InvolutionLattice.not_isKleeneRegular_of_ne_of_isKleeneFixedPoint`,
  `InvolutionLattice.isKleeneRegular_of_exists_between`: sandwich bounds, fixed-point uniqueness,
  and separating criterion for Kleene regularity.
-/

@[expose] public section

section KleeneFixedPoint

namespace InvolutionLattice

/-- An element $u$ of an involution lattice $L$ is a **Kleene fixed point** (or involution fixed
point) if $u' = u$. -/
def IsKleeneFixedPoint {L : Type*} [InvolutionLattice L] (u : L) : Prop :=
  inv u = u

/-- Definitional unfolding of `InvolutionLattice.IsKleeneFixedPoint`. -/
@[simp, grind =]
theorem isKleeneFixedPoint_iff {L : Type*} [InvolutionLattice L] (u : L) :
    IsKleeneFixedPoint u ↔ inv u = u :=
  Iff.rfl

/-- Satisfiability witness for `InvolutionLattice.IsKleeneFixedPoint`: the middle element of
`KleeneThreeChain` is a fixed point of the involution. -/
theorem isKleeneFixedPoint_kleeneThreeChain_mid :
    IsKleeneFixedPoint KleeneThreeChain.mid :=
  rfl

/-- Non-tautology witness for `InvolutionLattice.IsKleeneFixedPoint`: the bottom element of
`KleeneThreeChain` is not a fixed point of the involution. -/
theorem not_isKleeneFixedPoint_kleeneThreeChain_bot :
    ¬IsKleeneFixedPoint KleeneThreeChain.bot := by
  rw [isKleeneFixedPoint_iff]
  decide

/-- Satisfiability witness for `InvolutionLattice.IsKleeneFixedPoint` on a nontrivial involution
lattice (`KleeneThreeChain`). -/
theorem exists_isKleeneFixedPoint :
    ∃ (L : Type) (_ : Nontrivial L) (_ : InvolutionLattice L) (u : L),
      IsKleeneFixedPoint u :=
  ⟨KleeneThreeChain, inferInstance, inferInstance, .mid, isKleeneFixedPoint_kleeneThreeChain_mid⟩

/-- Non-tautology witness for `InvolutionLattice.IsKleeneFixedPoint` on a nontrivial involution
lattice (`KleeneThreeChain`). -/
theorem exists_not_isKleeneFixedPoint :
    ∃ (L : Type) (_ : Nontrivial L) (_ : InvolutionLattice L) (u : L),
      ¬IsKleeneFixedPoint u :=
  ⟨KleeneThreeChain, inferInstance, inferInstance, .bot,
    not_isKleeneFixedPoint_kleeneThreeChain_bot⟩

/-- The involution of an element $u \in L$ is a Kleene fixed point if and only if $u$ is a Kleene
fixed point. -/
@[grind =]
theorem isKleeneFixedPoint_inv_iff {L : Type*} [InvolutionLattice L] (u : L) :
    IsKleeneFixedPoint (inv u) ↔ IsKleeneFixedPoint u := by
  rw [isKleeneFixedPoint_iff, isKleeneFixedPoint_iff, inv_inv, eq_comm]

/-- On any lattice $M$, an involutive unary operation $f : M \to M$ ($f(f(a)) = a$) is
order-reversing if and only if it satisfies the De Morgan join law
$f(a \sqcup b) = f(a) \sqcap f(b)$ for all $a, b \in M$. -/
theorem inv_antitone_iff_inv_sup {M : Type*} [Lattice M] (f : M → M)
    (hf : ∀ a : M, f (f a) = a) :
    (∀ ⦃a b : M⦄, a ≤ b → f b ≤ f a) ↔ ∀ a b : M, f (a ⊔ b) = f a ⊓ f b := by
  constructor
  · intro hanti a b
    let inst : InvolutionLattice M := { inv := f, inv_antitone := hanti, inv_inv := hf }
    exact @inv_sup M inst a b
  · intro hsup a b hab
    have h : a ⊔ b = b := sup_eq_right.mpr hab
    have hinf : f a ⊓ f b = f b := by rw [← hsup, h]
    exact inf_eq_right.mp hinf

/-- Construct an `InvolutionLattice` from a lattice equipped with an involutive unary operation
satisfying the De Morgan join identity $f(a \sqcup b) = f(a) \sqcap f(b)$. -/
@[instance_reducible]
def ofInvSup {M : Type*} [Lattice M] (f : M → M) (hf : ∀ a : M, f (f a) = a)
    (hsup : ∀ a b : M, f (a ⊔ b) = f a ⊓ f b) : InvolutionLattice M where
  inv := f
  inv_antitone := (inv_antitone_iff_inv_sup f hf).mpr hsup
  inv_inv := hf

/-- Definitional unfolding of `InvolutionLattice.ofInvSup`. -/
lemma ofInvSup_def {M : Type*} [Lattice M] (f : M → M) (hf : ∀ a : M, f (f a) = a)
    (hsup : ∀ a b : M, f (a ⊔ b) = f a ⊓ f b) :
    ofInvSup f hf hsup =
      { inv := f, inv_antitone := (inv_antitone_iff_inv_sup f hf).mpr hsup, inv_inv := hf } :=
  rfl

/-- Evaluation of the involution constructed by `InvolutionLattice.ofInvSup`. -/
@[simp]
lemma inv_ofInvSup {M : Type*} [Lattice M] (f : M → M) (hf : ∀ a : M, f (f a) = a)
    (hsup : ∀ a b : M, f (a ⊔ b) = f a ⊓ f b) (a : M) :
    @inv M (ofInvSup f hf hsup) a = f a :=
  rfl

/-- Construct an `InvolutionLattice.DeMorganAlgebra` from a bounded distributive lattice equipped
with an involutive unary operation satisfying the De Morgan join identity
$f(a \sqcup b) = f(a) \sqcap f(b)$. -/
@[instance_reducible]
def DeMorganAlgebra.ofInvSup {M : Type*} [DistribLattice M] [BoundedOrder M] (f : M → M)
    (hf : ∀ a : M, f (f a) = a) (hsup : ∀ a b : M, f (a ⊔ b) = f a ⊓ f b) :
    DeMorganAlgebra M where
  inv := f
  inv_antitone := (inv_antitone_iff_inv_sup f hf).mpr hsup
  inv_inv := hf

/-- Definitional unfolding of `InvolutionLattice.DeMorganAlgebra.ofInvSup`. -/
lemma DeMorganAlgebra.ofInvSup_def {M : Type*} [DistribLattice M] [BoundedOrder M] (f : M → M)
    (hf : ∀ a : M, f (f a) = a) (hsup : ∀ a b : M, f (a ⊔ b) = f a ⊓ f b) :
    DeMorganAlgebra.ofInvSup f hf hsup =
      { inv := f, inv_antitone := (inv_antitone_iff_inv_sup f hf).mpr hsup, inv_inv := hf } :=
  rfl

/-- Evaluation of the involution constructed by `InvolutionLattice.DeMorganAlgebra.ofInvSup`. -/
@[simp]
lemma DeMorganAlgebra.inv_ofInvSup {M : Type*} [DistribLattice M] [BoundedOrder M] (f : M → M)
    (hf : ∀ a : M, f (f a) = a) (hsup : ∀ a b : M, f (a ⊔ b) = f a ⊓ f b) (a : M) :
    @inv M (DeMorganAlgebra.ofInvSup f hf hsup).toInvolutionLattice a = f a :=
  rfl

/-- In a Kleene-regular involution lattice $L$, every contradiction $a \sqcap a'$ lies below every
Kleene fixed point $u = u'$. -/
theorem IsKleeneRegular.inf_inv_le_of_isKleeneFixedPoint {L : Type*} [InvolutionLattice L]
    (hK : IsKleeneRegular L) {u : L} (hu : IsKleeneFixedPoint u) (a : L) :
    a ⊓ inv a ≤ u := by
  have h := (isKleeneRegular_iff L).mp hK a u
  rwa [(isKleeneFixedPoint_iff u).mp hu, sup_idem] at h

/-- In a Kleene-regular involution lattice $L$, every Kleene fixed point $u = u'$ lies below every
excluded-middle join $b \sqcup b'$. -/
theorem IsKleeneRegular.le_sup_inv_of_isKleeneFixedPoint {L : Type*} [InvolutionLattice L]
    (hK : IsKleeneRegular L) {u : L} (hu : IsKleeneFixedPoint u) (b : L) :
    u ≤ b ⊔ inv b := by
  have h := (isKleeneRegular_iff L).mp hK u b
  rwa [(isKleeneFixedPoint_iff u).mp hu, inf_idem] at h

/-- Any Kleene-regular involution lattice $L$ has at most one Kleene fixed point: if $u' = u$ and
$v' = v$, then $u = v$. -/
theorem IsKleeneRegular.eq_of_isKleeneFixedPoint {L : Type*} [InvolutionLattice L]
    (hK : IsKleeneRegular L) {u v : L} (hu : IsKleeneFixedPoint u)
    (hv : IsKleeneFixedPoint v) : u = v := by
  apply le_antisymm
  · have h1 := hK.inf_inv_le_of_isKleeneFixedPoint hv u
    rwa [(isKleeneFixedPoint_iff u).mp hu, inf_idem] at h1
  · have h2 := hK.inf_inv_le_of_isKleeneFixedPoint hu v
    rwa [(isKleeneFixedPoint_iff v).mp hv, inf_idem] at h2

/-- If an involution lattice $L$ possesses two distinct Kleene fixed points $u \neq v$, then $L$
cannot satisfy Kleene regularity. -/
theorem not_isKleeneRegular_of_ne_of_isKleeneFixedPoint {L : Type*} [InvolutionLattice L]
    {u v : L} (hu : IsKleeneFixedPoint u) (hv : IsKleeneFixedPoint v) (hne : u ≠ v) :
    ¬IsKleeneRegular L :=
  fun hK ↦ hne (hK.eq_of_isKleeneFixedPoint hu hv)

/-- If an involution lattice $L$ admits a separating element $u \in L$ such that $a \sqcap a' \le u$
and $u \le b \sqcup b'$ for all $a, b \in L$, then $L$ satisfies Kleene regularity. -/
theorem isKleeneRegular_of_exists_between {L : Type*} [InvolutionLattice L]
    (u : L) (hlow : ∀ a : L, a ⊓ inv a ≤ u) (hhigh : ∀ b : L, u ≤ b ⊔ inv b) :
    IsKleeneRegular L :=
  (isKleeneRegular_iff L).mpr fun a b ↦ le_trans (hlow a) (hhigh b)

end InvolutionLattice

end KleeneFixedPoint
