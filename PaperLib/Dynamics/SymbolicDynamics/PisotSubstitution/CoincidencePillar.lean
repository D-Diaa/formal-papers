module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPair
public import PaperLib.Meta.Megatheorem

/-!
# Hollander–Solomyak Coincidence Criterion and Barge–Diamond Binary Pisot Theorem

Canonical proved missing-pillar `megatheorem`s connecting pure discrete spectrum of an irreducible
Pisot substitution with coincidence termination of Livshits's balanced-pair algorithm, together with
their `@[megatheorem_corollary]` consequences:

1. **Hollander–Solomyak coincidence criterion**
   (`hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence`): an irreducible Pisot
   substitution `φ` admitting a fixed point `u` has pure discrete spectrum if and only if there
   exists a word `x` (necessarily a nonempty prefix of `u`) on which the balanced-pair algorithm
   terminates with coincidence.
2. **Barge–Diamond binary Pisot theorem** (`bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two`):
   every irreducible Pisot substitution on a two-letter finite discrete alphabet has pure discrete
   spectrum (`pisotSubstitutionConjectureFor_fin_two`), and hence terminates with coincidence on
   some nonempty prefix of any fixed point.
3. **Conditional, directional, and Fibonacci corollaries**: conditional termination under
   `PisotSubstitutionConjecture`, separated forward/converse directions of Hollander–Solomyak,
   and `hasPureDiscreteSpectrum_fibonacciSubstitution`.

## Main declarations

* `hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence`
* `bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two`
* `pisotSubstitutionConjectureFor_fin_two`
* `exists_terminatesWithCoincidence_of_isIrreduciblePisot_card_eq_two`
* `exists_terminatesWithCoincidence_of_pisotSubstitutionConjecture`
* `exists_terminatesWithCoincidence_of_hasPureDiscreteSpectrum`
* `hasPureDiscreteSpectrum_of_terminatesWithCoincidence`
* `hasPureDiscreteSpectrum_fibonacciSubstitution`
-/

public section

open _root_.SymbolicDynamics.Substitution

namespace PaperLib.SymbolicDynamics.Substitution

/-! ### 1. Canonical Proved Missing-Pillar Megatheorems -/

/-- **Hollander–Solomyak coincidence criterion** (Hollander–Solomyak 2003, *Ergodic Theory Dynam.
Systems* 23, 533–540; Akiyama–Barge–Berthé–Lee–Siegel 2015, in *Mathematics of Aperiodic Order*,
Progress in Math. 309, pp. 33–72, Birkhäuser, Thm. 5.3): an irreducible Pisot substitution `φ` over
a finite discrete alphabet `α` admitting a fixed point `u : ℕ → α` has pure discrete spectrum if
and only if there exists a nonempty prefix `x` of `u` such that the balanced-pair algorithm for `φ`
on `(u, x)` terminates with coincidence. -/
public megatheorem hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u) :
    HasPureDiscreteSpectrum φ ↔ ∃ x : List α, TerminatesWithCoincidence φ u x

/-- **Barge–Diamond binary Pisot substitution theorem** (Barge–Diamond 2002, *Bull. Soc. Math.
France* 130(4), 619–626; Hollander–Solomyak 2003, *Ergodic Theory Dynam. Systems* 23, 533–540):
every irreducible Pisot substitution `φ` on a two-letter finite discrete alphabet has pure discrete
spectrum. -/
public megatheorem bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    (hcard : Fintype.card α = 2) {φ : α → List α} (hφ : IsIrreduciblePisot φ) :
    HasPureDiscreteSpectrum φ

/-! ### 2. Standard `@[megatheorem_corollary]` Consequences -/

/-- **Binary case of the Pisot Substitution Conjecture**: every irreducible Pisot substitution on
`Fin 2` has pure discrete spectrum. -/
@[megatheorem_corollary]
theorem pisotSubstitutionConjectureFor_fin_two : PisotSubstitutionConjectureFor (Fin 2) :=
  fun _ hφ ↦ bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two (Fintype.card_fin 2) hφ

/-- **Forward Hollander–Solomyak direction**: if an irreducible Pisot substitution `φ` with fixed
point `u` has pure discrete spectrum, then the balanced-pair algorithm terminates with coincidence
on some nonempty prefix `x` of `u`. -/
@[megatheorem_corollary]
theorem exists_terminatesWithCoincidence_of_hasPureDiscreteSpectrum
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u)
    (hpds : HasPureDiscreteSpectrum φ) :
    ∃ x : List α, IsNonemptyPrefix x u ∧ TerminatesWithCoincidence φ u x := by
  obtain ⟨x, hx⟩ :=
    (hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence hφ hu).mp hpds
  exact ⟨x, hx.1, hx⟩

/-- **Converse Hollander–Solomyak direction**: if an irreducible Pisot substitution `φ` with fixed
point `u` terminates with coincidence on some word `x`, then `φ` has pure discrete spectrum. -/
@[megatheorem_corollary]
theorem hasPureDiscreteSpectrum_of_terminatesWithCoincidence
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u)
    {x : List α} (hx : TerminatesWithCoincidence φ u x) :
    HasPureDiscreteSpectrum φ :=
  (hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence hφ hu).mpr ⟨x, hx⟩

/-- **Barge–Diamond binary coincidence termination**: every irreducible Pisot substitution `φ` on a
two-letter finite discrete alphabet admitting a fixed point `u` terminates with coincidence on some
nonempty prefix `x` of `u`. -/
@[megatheorem_corollary]
theorem exists_terminatesWithCoincidence_of_isIrreduciblePisot_card_eq_two
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    (hcard : Fintype.card α = 2) {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α}
    (hu : IsFixedPoint φ u) :
    ∃ x : List α, IsNonemptyPrefix x u ∧ TerminatesWithCoincidence φ u x :=
  exists_terminatesWithCoincidence_of_hasPureDiscreteSpectrum hφ hu
    (bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two hcard hφ)

/-- **Conditional general coincidence termination**: assuming `PisotSubstitutionConjecture`, every
irreducible Pisot substitution `φ` over any finite discrete alphabet `α` admitting a fixed point `u`
terminates with coincidence on some nonempty prefix `x` of `u`. -/
@[megatheorem_corollary]
theorem exists_terminatesWithCoincidence_of_pisotSubstitutionConjecture
    (hconj : PisotSubstitutionConjecture)
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u) :
    ∃ x : List α, IsNonemptyPrefix x u ∧ TerminatesWithCoincidence φ u x :=
  exists_terminatesWithCoincidence_of_hasPureDiscreteSpectrum hφ hu
    (pisotSubstitutionConjecture_iff_forall_fintype.mp hconj α φ hφ)

/-- **Non-vacuity witness for both pillars**: the binary Fibonacci substitution
`fibonacciSubstitution` has pure discrete spectrum, verifying via Hollander–Solomyak and
`terminatesWithCoincidence_fibonacciSubstitution` that the hypotheses of both pillars are jointly
satisfied on a concrete intended-domain substitution. -/
@[megatheorem_corollary]
theorem hasPureDiscreteSpectrum_fibonacciSubstitution :
    HasPureDiscreteSpectrum fibonacciSubstitution :=
  hasPureDiscreteSpectrum_of_terminatesWithCoincidence
    isIrreduciblePisot_fibonacciSubstitution
    (isFixedPoint_prolongFixedPoint isProlongableAt_fibonacciSubstitution)
    terminatesWithCoincidence_fibonacciSubstitution

end PaperLib.SymbolicDynamics.Substitution
