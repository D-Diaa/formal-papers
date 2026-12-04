module

public import PaperLib.Algebra.QuantizationMomentumMap.Basic
public import PaperLib.RingTheory.Poisson.Basic.Subalgebra
public import PaperLib.RingTheory.Poisson.Polynomial.Biderivation
public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Equiv
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.AssociatedGraded

/-!
# Lie Subalgebra Commutants, Poisson Centralizers, and PBW Symmetrization

Let `R` be a commutative ring, `L` a Lie algebra over `R`, and `H : LieSubalgebra R L` a Lie
subalgebra. This module develops:

1. **General Poisson centralizers** (`LinearMap.poissonCentralizer`): the subalgebra of elements
   in a Poisson `R`-algebra `(P, B)` commuting under `B` with a subset `s : Set P`, together with
   its Poisson subalgebra closure by the Jacobi identity.
2. **Enveloping subalgebra commutants** (`UniversalEnvelopingAlgebra.subalgebraCommutant`): the
   associative `R`-subalgebra `U(L)^H = {u ∈ U(L) | ∀ h ∈ H, ⁅ι h, u⁆ = 0}`, its identification
   with `LieHom.derivationInvariants`, specialization at `H = ⊤` to `Subalgebra.center R U(L)`,
   and PBW bracket degree drop on commutants.
3. **Symmetric-algebra Poisson centralizers and global PBW symmetrization**: the subalgebra
   `SymmetricAlgebra.poissonCentralizer R H = S(L)^H` (`TauCeti.SymmetricAlgebra.lieInvariants`),
   its Poisson subalgebra closure and generator detection (`LieSubalgebra.lieSpan`), global
   `L`-equivariance of `TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationMap`, and the
   module-freeness-free PBW linear isomorphism
   `UniversalEnvelopingAlgebra.pbwSymmetrizationCommutantEquiv : S(L)^H ≃ₗ[R] U(L)^H`
   over any commutative `ℚ`-algebra `R : Type`.
4. **Coordinate Lie--Poisson brackets**: for any basis `b : Module.Basis σ R L`, the coordinate
   Lie--Poisson bracket `Module.Basis.liePoissonBracket b` on `MvPolynomial σ R` via
   `MvPolynomial.polyBiderivation`, the Poisson algebra equivalence
   `SymmetricAlgebra.equivMvPolynomial b`, partial-derivative expansions, and PDE centralizer
   characterization.

## Main declarations

- `LinearMap.poissonCentralizer`,
  `LinearMap.IsPoissonBracket.isPoissonSubalgebra_poissonCentralizer`: general Poisson centralizers
  and their closure as Poisson subalgebras.
- `UniversalEnvelopingAlgebra.subalgebraCommutant`,
  `UniversalEnvelopingAlgebra.subalgebraCommutant_top_eq_center`,
  `UniversalEnvelopingAlgebra.lie_mem_pbwFiltrationPrevious_of_mem`: enveloping commutants and PBW
  degree drop.
- `SymmetricAlgebra.poissonCentralizer`, `SymmetricAlgebra.poissonCentralizer_eq_lieInvariants`,
  `SymmetricAlgebra.isPoissonSubalgebra_poissonCentralizer`,
  `SymmetricAlgebra.mem_poissonCentralizer_iff_lieSpan`: Poisson centralizers in `S(L)`.
- `UniversalEnvelopingAlgebra.lie_ι_pbwSymmetrizationMap`,
  `UniversalEnvelopingAlgebra.pbwSymmetrizationMap_mem_subalgebraCommutant_iff`,
  `UniversalEnvelopingAlgebra.pbwSymmetrizationCommutantEquiv`: global equivariance and PBW
  symmetrization isomorphism `S(L)^H ≃ₗ[R] U(L)^H`.
- `Module.Basis.liePoissonBracket`, `Module.Basis.isPoissonBracket_liePoissonBracket`,
  `Module.Basis.isPoissonAlgHom_equivMvPolynomial`,
  `Module.Basis.mem_poissonCentralizer_equivMvPolynomial_iff_lieSpan`: coordinate Lie--Poisson
  brackets and PDE centralizer criteria.
- `SymmetricAlgebra.heisenbergZ_mem_poissonCentralizer_top`,
  `SymmetricAlgebra.not_mem_poissonCentralizer_top_heisenbergX`,
  `UniversalEnvelopingAlgebra.slFinTwo_diag_mem_commutant_and_not_center`: concrete centralizer
  and non-centrality witnesses.
-/

public section

namespace LinearMap

section PoissonCentralizer

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- The Poisson centralizer `{f : P | ∀ x ∈ s, B x f = 0}` of a subset `s : Set P` inside a
Poisson `R`-algebra `(P, B)`. -/
def poissonCentralizer (B : P →ₗ[R] P →ₗ[R] P) (hB : B.IsPoissonBracket) (s : Set P) :
    Subalgebra R P where
  carrier := {f : P | ∀ x ∈ s, B x f = 0}
  mul_mem' {f₁ f₂} hf₁ hf₂ x hx := by
    rw [hB.leibniz_right, hf₁ x hx, hf₂ x hx, zero_mul, mul_zero, add_zero]
  add_mem' {f₁ f₂} hf₁ hf₂ x hx := by
    rw [map_add, hf₁ x hx, hf₂ x hx, add_zero]
  algebraMap_mem' r x _ := hB.apply_algebraMap_right x r

/-- Definitional carrier characterization of `LinearMap.poissonCentralizer`. -/
theorem poissonCentralizer_def (B : P →ₗ[R] P →ₗ[R] P) (hB : B.IsPoissonBracket) (s : Set P) :
    (poissonCentralizer B hB s : Set P) = {f : P | ∀ x ∈ s, B x f = 0} := by rfl

/-- Membership in `LinearMap.poissonCentralizer B hB s` holds iff `B x f = 0` for all `x ∈ s`. -/
@[simp, grind =]
theorem mem_poissonCentralizer_iff {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    {s : Set P} {f : P} : f ∈ poissonCentralizer B hB s ↔ ∀ x ∈ s, B x f = 0 := Iff.rfl

/-- Passing to a larger subset shrinks the Poisson centralizer. -/
theorem poissonCentralizer_antitone {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    Antitone (poissonCentralizer B hB) :=
  fun _ _ h _ hf x hx ↦ hf x (h hx)

/-- The Poisson centralizer of `∅` is the entire algebra `⊤`. -/
@[simp]
theorem poissonCentralizer_empty (B : P →ₗ[R] P →ₗ[R] P) (hB : B.IsPoissonBracket) :
    poissonCentralizer B hB ∅ = ⊤ := by
  ext f; simp

/-- The Poisson centralizer of `Set.univ` coincides with `hB.poissonCenter`. -/
@[simp]
theorem poissonCentralizer_univ (B : P →ₗ[R] P →ₗ[R] P) (hB : B.IsPoissonBracket) :
    poissonCentralizer B hB Set.univ = hB.poissonCenter := by
  ext f
  rw [mem_poissonCentralizer_iff, hB.mem_poissonCenter_iff]
  refine ⟨fun h g ↦ ?_, fun h g _ ↦ ?_⟩
  · rw [hB.skew, h g (Set.mem_univ g), neg_zero]
  · rw [hB.skew, h g, neg_zero]

/-- By the Jacobi identity, `LinearMap.poissonCentralizer B hB s` is closed under `B`. -/
theorem mem_poissonCentralizer_apply {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    {s : Set P} {f g : P} (hf : f ∈ poissonCentralizer B hB s)
    (hg : g ∈ poissonCentralizer B hB s) :
    B f g ∈ poissonCentralizer B hB s := by
  intro x hx
  rw [hB.leibniz_bracket, hf x hx, hg x hx, map_zero, LinearMap.zero_apply, map_zero, add_zero]

/-- By the Jacobi identity, `LinearMap.poissonCentralizer B hB s` is a Poisson subalgebra of
`(P, B)`. -/
theorem IsPoissonBracket.isPoissonSubalgebra_poissonCentralizer {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (s : Set P) :
    B.IsPoissonSubalgebra (poissonCentralizer B hB s) :=
  (isPoissonSubalgebra_iff B (poissonCentralizer B hB s)).mpr fun _ hf _ hg ↦
    mem_poissonCentralizer_apply hB hf hg

end PoissonCentralizer

end LinearMap

namespace UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Commutant

universe u v

variable (R : Type u) {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The commutant `U(L)^H = {u ∈ U(L) | ∀ h ∈ H, ⁅ι h, u⁆ = 0}` of a Lie subalgebra
`H : LieSubalgebra R L` inside the universal enveloping algebra `U(L)`. -/
def subalgebraCommutant (H : LieSubalgebra R L) :
    Subalgebra R (UniversalEnvelopingAlgebra R L) where
  carrier := {u : UniversalEnvelopingAlgebra R L | ∀ h ∈ H, ⁅ι R h, u⁆ = 0}
  mul_mem' {a b} ha hb h hh := by
    have hcomm (x y : UniversalEnvelopingAlgebra R L) :
        ⁅ι R h, x * y⁆ = ⁅ι R h, x⁆ * y + x * ⁅ι R h, y⁆ := by
      simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, mul_assoc]; abel
    rw [hcomm, ha h hh, hb h hh, zero_mul, mul_zero, add_zero]
  one_mem' h _ := by simp [LieRing.of_associative_ring_bracket]
  add_mem' {a b} ha hb h hh := by rw [lie_add, ha h hh, hb h hh, add_zero]
  zero_mem' h _ := lie_zero _
  algebraMap_mem' r h _ := by
    simp [LieRing.of_associative_ring_bracket, Algebra.commutes]

variable {R}

/-- Definitional carrier characterization of `UniversalEnvelopingAlgebra.subalgebraCommutant`. -/
theorem subalgebraCommutant_def (H : LieSubalgebra R L) :
    (subalgebraCommutant R H : Set (UniversalEnvelopingAlgebra R L)) =
      {u | ∀ h ∈ H, ⁅ι R h, u⁆ = 0} := by rfl

/-- Membership in `subalgebraCommutant R H` holds iff `⁅ι R h, u⁆ = 0` for all `h ∈ H`. -/
@[simp, grind =]
theorem mem_subalgebraCommutant_iff {H : LieSubalgebra R L}
    {u : UniversalEnvelopingAlgebra R L} :
    u ∈ subalgebraCommutant R H ↔ ∀ h ∈ H, ⁅ι R h, u⁆ = 0 := Iff.rfl

/-- Characterization of `subalgebraCommutant R H` via associative commutation in `U(L)`. -/
theorem mem_subalgebraCommutant_iff_commute {H : LieSubalgebra R L}
    {u : UniversalEnvelopingAlgebra R L} :
    u ∈ subalgebraCommutant R H ↔ ∀ h ∈ H, Commute (ι R h) u := by
  refine mem_subalgebraCommutant_iff.trans (forall₂_congr fun h _ ↦ ?_)
  rw [LieRing.of_associative_ring_bracket, sub_eq_zero, commute_iff_eq]

/-- `subalgebraCommutant R H` coincides with `LieHom.derivationInvariants` for the inner adjoint
action of `H` on `U(L)`. -/
theorem subalgebraCommutant_eq_derivationInvariants (H : LieSubalgebra R L) :
    subalgebraCommutant R H =
      LieHom.derivationInvariants
        ((TauCeti.innerDerivation R).comp ((ι R : L →ₗ⁅R⁆ _).comp H.incl)) := by
  ext u
  rw [mem_subalgebraCommutant_iff, LieHom.mem_derivationInvariants_iff]
  refine ⟨fun h ⟨x, hx⟩ ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [TauCeti.coe_innerDerivation] using h x hx
  · simpa [TauCeti.coe_innerDerivation] using h ⟨x, hx⟩

private def centralizerLieSubalgebra (u : UniversalEnvelopingAlgebra R L) : LieSubalgebra R L where
  carrier := {h : L | ⁅ι R h, u⁆ = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ⁅ι R (a + b), u⁆ = 0
    rw [map_add, add_lie, ha, hb, add_zero]
  smul_mem' r {a} ha := by
    change ⁅ι R (r • a), u⁆ = 0
    rw [map_smul, smul_lie, ha, smul_zero]
  lie_mem' {a b} ha hb := by
    change ⁅ι R ⁅a, b⁆, u⁆ = 0
    rw [LieHom.map_lie, lie_lie]
    have ha' : ⁅ι R a, u⁆ = 0 := ha
    have hb' : ⁅ι R b, u⁆ = 0 := hb
    rw [ha', hb', lie_zero, lie_zero, sub_self]

/-- The commutant of the zero subalgebra `⊥` is the whole enveloping algebra `⊤`. -/
@[simp]
theorem subalgebraCommutant_bot :
    subalgebraCommutant R (⊥ : LieSubalgebra R L) = ⊤ := by
  ext u
  simp only [mem_subalgebraCommutant_iff, Algebra.mem_top, iff_true]
  intro h hh
  rw [(LieSubalgebra.mem_bot _).mp hh, map_zero, zero_lie]

/-- The commutant of the full Lie algebra `⊤` is the center `Subalgebra.center R U(L)`. -/
@[simp]
theorem subalgebraCommutant_top_eq_center :
    subalgebraCommutant R (⊤ : LieSubalgebra R L) =
      Subalgebra.center R (UniversalEnvelopingAlgebra R L) := by
  ext u
  rw [mem_subalgebraCommutant_iff, TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ ?_⟩
  · rw [← lie_skew, h x trivial, neg_zero]
  · rw [← lie_skew, h x, neg_zero]

/-- Passing to a larger Lie subalgebra shrinks the enveloping commutant. -/
theorem subalgebraCommutant_antitone :
    Antitone (subalgebraCommutant R (L := L)) :=
  fun _ _ h _ hu x hx ↦ hu x (h hx)

/-- The commutant of a supremum of Lie subalgebras equals the intersection of their commutants. -/
theorem subalgebraCommutant_sup (H₁ H₂ : LieSubalgebra R L) :
    subalgebraCommutant R (H₁ ⊔ H₂) = subalgebraCommutant R H₁ ⊓ subalgebraCommutant R H₂ := by
  ext u
  change H₁ ⊔ H₂ ≤ centralizerLieSubalgebra u ↔
    H₁ ≤ centralizerLieSubalgebra u ∧ H₂ ≤ centralizerLieSubalgebra u
  exact sup_le_iff

/-- If `H = LieSubalgebra.lieSpan R L s`, commutant membership need only be checked on `s`. -/
theorem mem_subalgebraCommutant_iff_lieSpan {s : Set L}
    {u : UniversalEnvelopingAlgebra R L} :
    u ∈ subalgebraCommutant R (LieSubalgebra.lieSpan R L s) ↔ ∀ x ∈ s, ⁅ι R x, u⁆ = 0 :=
  LieSubalgebra.lieSpan_le (R := R) (L := L) (K := centralizerLieSubalgebra u)

/-- The associative commutator of two elements of `subalgebraCommutant R H` lies in
`subalgebraCommutant R H` and drops PBW filtration degree strictly below the sum of their
degrees. -/
theorem lie_mem_pbwFiltrationPrevious_of_mem {H : LieSubalgebra R L} {i j : ℕ}
    {a b : UniversalEnvelopingAlgebra R L}
    (ha : a ∈ subalgebraCommutant R H) (hb : b ∈ subalgebraCommutant R H)
    (hai : a ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L i)
    (hbj : b ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L j) :
    ⁅a, b⁆ ∈ subalgebraCommutant R H ∧
      ⁅a, b⁆ ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious R L (i + j) := by
  refine ⟨fun h hh ↦ ?_, ?_⟩
  · rw [leibniz_lie, ha h hh, hb h hh, lie_zero, zero_lie, add_zero]
  · rw [LieRing.of_associative_ring_bracket]
    exact TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_mem_pbwFiltrationPrevious R L hai hbj

end Commutant

end UniversalEnvelopingAlgebra

namespace SymmetricAlgebra

section PoissonCentralizer

universe u v

variable (R : Type u) {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Poisson centralizer `S(L)^H = {p ∈ S(L) | ∀ h ∈ H, {ι h, p} = 0}` of a Lie subalgebra
`H : LieSubalgebra R L` inside the Lie--Poisson algebra `SymmetricAlgebra R L`. -/
noncomputable def poissonCentralizer (H : LieSubalgebra R L) :
    Subalgebra R (SymmetricAlgebra R L) :=
  LinearMap.poissonCentralizer (liePoissonBracket R L) isPoissonBracket_liePoissonBracket
    (SymmetricAlgebra.ι R L '' (H : Set L))

variable {R}

/-- Definitional characterization of `SymmetricAlgebra.poissonCentralizer`. -/
theorem poissonCentralizer_def (H : LieSubalgebra R L) :
    poissonCentralizer R H =
      LinearMap.poissonCentralizer (liePoissonBracket R L) isPoissonBracket_liePoissonBracket
        (SymmetricAlgebra.ι R L '' (H : Set L)) := by rfl

/-- Membership in `SymmetricAlgebra.poissonCentralizer R H` holds iff `{ι h, p} = 0` for all
`h ∈ H`. -/
@[simp, grind =]
theorem mem_poissonCentralizer_iff {H : LieSubalgebra R L} {p : SymmetricAlgebra R L} :
    p ∈ poissonCentralizer R H ↔
      ∀ h ∈ H, liePoissonBracket R L (SymmetricAlgebra.ι R L h) p = 0 := by
  rw [poissonCentralizer_def, LinearMap.mem_poissonCentralizer_iff]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hxq⟩ ↦ hxq ▸ h x hx⟩

/-- `SymmetricAlgebra.poissonCentralizer R H` equals `TauCeti.SymmetricAlgebra.lieInvariants R H L`.
-/
theorem poissonCentralizer_eq_lieInvariants (H : LieSubalgebra R L) :
    poissonCentralizer R H = TauCeti.SymmetricAlgebra.lieInvariants R H L := by
  ext p
  rw [mem_poissonCentralizer_iff, TauCeti.SymmetricAlgebra.mem_lieInvariants]
  have heq : ∀ h : H,
      TauCeti.SymmetricAlgebra.lieModuleDerivation R H L h p =
        liePoissonBracket R L (SymmetricAlgebra.ι R L (h : L)) p := by
    intro h
    rw [liePoissonBracket_ι_left]
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => simp
    | ι x =>
      simp only [TauCeti.SymmetricAlgebra.lieModuleDerivation_ι]
      rfl
    | add a b ha hb => simp [map_add, ha, hb]
    | mul a b ha hb => simp [Derivation.leibniz, ha, hb]
  refine ⟨fun h ⟨x, hx⟩ ↦ (heq ⟨x, hx⟩).trans (h x hx), fun h x hx ↦ ?_⟩
  exact (heq ⟨x, hx⟩).symm.trans (h ⟨x, hx⟩)

/-- `SymmetricAlgebra.poissonCentralizer R H` is a Poisson subalgebra of
`(SymmetricAlgebra R L, liePoissonBracket R L)`. -/
theorem isPoissonSubalgebra_poissonCentralizer (H : LieSubalgebra R L) :
    (liePoissonBracket R L).IsPoissonSubalgebra (poissonCentralizer R H) :=
  (LinearMap.isPoissonSubalgebra_iff _ _).mpr fun _ hf _ hg ↦
    LinearMap.mem_poissonCentralizer_apply isPoissonBracket_liePoissonBracket hf hg

private noncomputable def poissonCentralizerLieSubalgebra
    (p : SymmetricAlgebra R L) : LieSubalgebra R L where
  carrier := {h : L | liePoissonBracket R L (ι R L h) p = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change liePoissonBracket R L (ι R L (a + b)) p = 0
    rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  smul_mem' r {a} ha := by
    change liePoissonBracket R L (ι R L (r • a)) p = 0
    rw [map_smul, map_smul, LinearMap.smul_apply, ha, smul_zero]
  lie_mem' {a b} ha hb := by
    change liePoissonBracket R L (ι R L ⁅a, b⁆) p = 0
    have ha' : liePoissonBracket R L (ι R L a) p = 0 := ha
    have hb' : liePoissonBracket R L (ι R L b) p = 0 := hb
    have hl := isPoissonBracket_liePoissonBracket.leibniz_bracket (ι R L a) (ι R L b) p
    simp only [ha', hb', map_zero, add_zero, liePoissonBracket_ι_ι] at hl
    exact hl.symm

/-- The Poisson centralizer of `⊥` is `⊤`. -/
@[simp]
theorem poissonCentralizer_bot :
    poissonCentralizer R (⊥ : LieSubalgebra R L) = ⊤ := by
  ext p
  simp only [mem_poissonCentralizer_iff, Algebra.mem_top, iff_true]
  intro h hh
  rw [(LieSubalgebra.mem_bot _).mp hh, map_zero, map_zero, LinearMap.zero_apply]

/-- The Poisson centralizer of `⊤` is the Poisson center of `SymmetricAlgebra R L`. -/
@[simp]
theorem poissonCentralizer_top_eq_poissonCenter :
    poissonCentralizer R (⊤ : LieSubalgebra R L) =
      (isPoissonBracket_liePoissonBracket (R := R) (L := L)).poissonCenter := by
  ext p
  rw [mem_poissonCentralizer_iff, isPoissonBracket_liePoissonBracket.mem_poissonCenter_iff]
  refine ⟨fun h g ↦ ?_, fun h x _ ↦ ?_⟩
  · rw [isPoissonBracket_liePoissonBracket.skew]
    suffices hright : ∀ q : SymmetricAlgebra R L,
        (∀ x : L, liePoissonBracket R L (ι R L x) q = 0) →
          ∀ g : SymmetricAlgebra R L, liePoissonBracket R L g q = 0 from
      neg_eq_zero.mpr (hright p (fun x ↦ h x trivial) g)
    intro q hq g'
    induction g' using SymmetricAlgebra.induction with
    | algebraMap r => rw [isPoissonBracket_liePoissonBracket.apply_algebraMap_left]
    | ι x => exact hq x
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | mul a b ha hb =>
      rw [isPoissonBracket_liePoissonBracket.leibniz_left, ha, hb, mul_zero, zero_mul, add_zero]
  · rw [isPoissonBracket_liePoissonBracket.skew, h (ι R L x), neg_zero]

/-- Passing to a larger Lie subalgebra shrinks the Poisson centralizer. -/
theorem poissonCentralizer_antitone :
    Antitone (poissonCentralizer R (L := L)) := by
  intro H₁ H₂ h p hp
  rw [mem_poissonCentralizer_iff] at hp ⊢
  exact fun x hx ↦ hp x (h hx)

/-- The Poisson centralizer of a supremum of Lie subalgebras equals the intersection of their
centralizers. -/
theorem poissonCentralizer_sup (H₁ H₂ : LieSubalgebra R L) :
    poissonCentralizer R (H₁ ⊔ H₂) = poissonCentralizer R H₁ ⊓ poissonCentralizer R H₂ := by
  ext p
  refine ⟨fun hp ↦ ⟨poissonCentralizer_antitone le_sup_left hp,
      poissonCentralizer_antitone le_sup_right hp⟩, fun hp ↦ ?_⟩
  rw [mem_poissonCentralizer_iff]
  exact fun h hh ↦ (sup_le
    (show H₁ ≤ poissonCentralizerLieSubalgebra p from mem_poissonCentralizer_iff.mp hp.1)
    (show H₂ ≤ poissonCentralizerLieSubalgebra p from mem_poissonCentralizer_iff.mp hp.2)) hh

/-- If `H = LieSubalgebra.lieSpan R L s`, Poisson centralizer membership need only be checked on
the generators `x ∈ s`. -/
theorem mem_poissonCentralizer_iff_lieSpan {s : Set L} {p : SymmetricAlgebra R L} :
    p ∈ poissonCentralizer R (LieSubalgebra.lieSpan R L s) ↔
      ∀ x ∈ s, liePoissonBracket R L (SymmetricAlgebra.ι R L x) p = 0 := by
  rw [mem_poissonCentralizer_iff]
  exact LieSubalgebra.lieSpan_le (R := R) (L := L) (K := poissonCentralizerLieSubalgebra p)

/-- A symmetric polynomial lies in `poissonCentralizer R H` iff each of its homogeneous
components does. -/
theorem decompose_mem_poissonCentralizer_iff {H : LieSubalgebra R L}
    {p : SymmetricAlgebra R L} :
    (∀ n, (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule R L) p n :
        SymmetricAlgebra R L) ∈ poissonCentralizer R H) ↔
      p ∈ poissonCentralizer R H := by
  simp only [poissonCentralizer_eq_lieInvariants,
    TauCeti.SymmetricAlgebra.decompose_mem_lieInvariants_iff]

end PoissonCentralizer

end SymmetricAlgebra

namespace UniversalEnvelopingAlgebra

open TauCeti.UniversalEnvelopingAlgebra

section GlobalEquivariance

universe v

variable (R : Type) (L : Type v) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Global `L`-equivariance of PBW symmetrization** over any commutative `ℚ`-algebra `R`
(without any freeness hypothesis on `L`): for all `x : L` and `p : SymmetricAlgebra R L`,
`⁅ι x, pbwSymmetrizationMap R L p⁆ = pbwSymmetrizationMap R L {ι x, p}`. -/
theorem lie_ι_pbwSymmetrizationMap (x : L) (p : SymmetricAlgebra R L) :
    ⁅_root_.UniversalEnvelopingAlgebra.ι R x, pbwSymmetrizationMap R L p⁆ =
      pbwSymmetrizationMap R L
        (_root_.SymmetricAlgebra.liePoissonBracket R L (_root_.SymmetricAlgebra.ι R L x) p) := by
  classical
  let 𝒮 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R L
  have hdecomp : p = ∑ n ∈ (DirectSum.decompose 𝒮 p).support,
      (DirectSum.decompose 𝒮 p n : SymmetricAlgebra R L) :=
    (DirectSum.sum_support_decompose 𝒮 p).symm
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [map_sum, lie_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  let qn : 𝒮 n := DirectSum.decompose 𝒮 p n
  let hn : IsUnit (n.factorial : R) := IsUnit.natCast_factorial_of_algebra ℚ n
  let rn : 𝒮 n :=
    ⟨TauCeti.SymmetricAlgebra.lieModuleDerivation R L L x qn,
      TauCeti.SymmetricAlgebra.lieModuleDerivation_mem_homogeneousSubmodule R L L x qn.2⟩
  rw [pbwSymmetrizationMap_of_mem R L qn.2,
    lie_ι_pbwHomogeneousSymmetrization R L n hn x (q := rn) rfl,
    ← pbwSymmetrizationMap_of_mem R L rn.2,
    _root_.SymmetricAlgebra.liePoissonBracket_ι_left]

variable {R L}

/-- PBW symmetrization carries `SymmetricAlgebra.poissonCentralizer R H` onto
`UniversalEnvelopingAlgebra.subalgebraCommutant R H` for every Lie subalgebra `H` over a
commutative `ℚ`-algebra `R`, with no freeness assumption on `L`. -/
theorem pbwSymmetrizationMap_mem_subalgebraCommutant_iff {H : LieSubalgebra R L}
    {p : SymmetricAlgebra R L} :
    pbwSymmetrizationMap R L p ∈ subalgebraCommutant R H ↔
      p ∈ _root_.SymmetricAlgebra.poissonCentralizer R H := by
  rw [mem_subalgebraCommutant_iff, _root_.SymmetricAlgebra.mem_poissonCentralizer_iff]
  refine forall₂_congr fun h _ ↦ ?_
  rw [lie_ι_pbwSymmetrizationMap R L h p, ← map_zero (pbwSymmetrizationMap R L)]
  exact (pbwSymmetrizationMap_injective R L).eq_iff

variable (R L)

/-- **PBW symmetrization isomorphism on subalgebra commutants**: for every Lie subalgebra
`H : LieSubalgebra R L` over a commutative `ℚ`-algebra `R`, `pbwSymmetrizationEquiv R L`
restricts to an `R`-linear isomorphism `S(L)^H ≃ₗ[R] U(L)^H`. -/
noncomputable def pbwSymmetrizationCommutantEquiv (H : LieSubalgebra R L) :
    _root_.SymmetricAlgebra.poissonCentralizer R H ≃ₗ[R] subalgebraCommutant R H where
  toFun p :=
    ⟨pbwSymmetrizationEquiv R L p.1, by
      rw [pbwSymmetrizationEquiv_apply, pbwSymmetrizationMap_mem_subalgebraCommutant_iff]
      exact p.2⟩
  invFun u :=
    ⟨(pbwSymmetrizationEquiv R L).symm u.1,
      (pbwSymmetrizationMap_mem_subalgebraCommutant_iff (R := R) (L := L)).mp (by
        rw [← pbwSymmetrizationEquiv_apply R L, (pbwSymmetrizationEquiv R L).apply_symm_apply]
        exact u.2)⟩
  left_inv p := Subtype.ext ((pbwSymmetrizationEquiv R L).symm_apply_apply p.1)
  right_inv u := Subtype.ext ((pbwSymmetrizationEquiv R L).apply_symm_apply u.1)
  map_add' p q := Subtype.ext (map_add _ _ _)
  map_smul' r p := Subtype.ext (map_smul _ _ _)

/-- Underlying element of `pbwSymmetrizationCommutantEquiv R L H p` in `U(L)`. -/
@[simp, grind =]
theorem coe_pbwSymmetrizationCommutantEquiv_apply (H : LieSubalgebra R L)
    (p : _root_.SymmetricAlgebra.poissonCentralizer R H) :
    ((pbwSymmetrizationCommutantEquiv R L H p : subalgebraCommutant R H) :
        _root_.UniversalEnvelopingAlgebra R L) =
      pbwSymmetrizationMap R L p.1 :=
  pbwSymmetrizationEquiv_apply R L p.1

/-- Underlying element of `(pbwSymmetrizationCommutantEquiv R L H).symm u` in `S(L)`. -/
@[simp, grind =]
theorem coe_pbwSymmetrizationCommutantEquiv_symm_apply (H : LieSubalgebra R L)
    (u : subalgebraCommutant R H) :
    (((pbwSymmetrizationCommutantEquiv R L H).symm u :
        _root_.SymmetricAlgebra.poissonCentralizer R H) :
        _root_.SymmetricAlgebra R L) =
      (pbwSymmetrizationEquiv R L).symm u.1 := by rfl

end GlobalEquivariance

end UniversalEnvelopingAlgebra

namespace Module.Basis

section CoordinateLiePoisson

variable {σ R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (b : Module.Basis σ R L)

/-- The coordinate Lie--Poisson bracket on `MvPolynomial σ R` attached to a basis
`b : Module.Basis σ R L`, uniquely extending `{X i, X j} = b.constr R X ⁅b i, b j⁆` as a
biderivation. -/
noncomputable def liePoissonBracket :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  MvPolynomial.polyBiderivation fun i j ↦ b.constr R MvPolynomial.X ⁅b i, b j⁆

/-- Definitional unfolding of `Module.Basis.liePoissonBracket`. -/
theorem liePoissonBracket_def :
    b.liePoissonBracket =
      MvPolynomial.polyBiderivation fun i j ↦ b.constr R MvPolynomial.X ⁅b i, b j⁆ := by rfl

/-- Coordinate Lie--Poisson bracket of two indeterminates `X i` and `X j`. -/
@[simp, grind =]
theorem liePoissonBracket_X_X (i j : σ) :
    b.liePoissonBracket (MvPolynomial.X i) (MvPolynomial.X j) =
      b.constr R MvPolynomial.X ⁅b i, b j⁆ :=
  MvPolynomial.polyBiderivation_X_X _ i j

/-- Coordinate Lie--Poisson bracket of a basis linear form `b.constr R X x` with `X j`. -/
@[simp]
theorem liePoissonBracket_constr_X (x : L) (j : σ) :
    b.liePoissonBracket (b.constr R MvPolynomial.X x) (MvPolynomial.X j) =
      b.constr R MvPolynomial.X ⁅x, b j⁆ := by
  have h : b.liePoissonBracket.flip (MvPolynomial.X j) ∘ₗ (b.constr R MvPolynomial.X) =
      (b.constr R MvPolynomial.X) ∘ₗ (LieModule.toEnd R L L).flip (b j) := by
    refine b.ext fun i ↦ ?_
    simp [b.liePoissonBracket_X_X]
  exact LinearMap.congr_fun h x

/-- Coordinate Lie--Poisson bracket of two basis linear forms `b.constr R X x` and `b.constr R X y`.
-/
@[simp]
theorem liePoissonBracket_constr_constr (x y : L) :
    b.liePoissonBracket (b.constr R MvPolynomial.X x) (b.constr R MvPolynomial.X y) =
      b.constr R MvPolynomial.X ⁅x, y⁆ := by
  have h : b.liePoissonBracket (b.constr R MvPolynomial.X x) ∘ₗ (b.constr R MvPolynomial.X) =
      (b.constr R MvPolynomial.X) ∘ₗ LieModule.toEnd R L L x := by
    refine b.ext fun j ↦ ?_
    simp
  exact LinearMap.congr_fun h y

/-- `b.liePoissonBracket` is an algebraic Poisson bracket on `MvPolynomial σ R`. -/
theorem isPoissonBracket_liePoissonBracket : b.liePoissonBracket.IsPoissonBracket := by
  rw [liePoissonBracket_def, MvPolynomial.isPoissonBracket_polyBiderivation_iff]
  refine ⟨fun i ↦ by simp, fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · rw [← lie_skew (b i) (b j), map_neg]
  · simp only [← liePoissonBracket_def]
    have heq (a c d : σ) :
        b.liePoissonBracket (MvPolynomial.X a) (b.constr R MvPolynomial.X ⁅b c, b d⁆) =
          b.constr R MvPolynomial.X ⁅b a, ⁅b c, b d⁆⁆ := by
      have ha : b.constr R (MvPolynomial.X (R := R)) (b a) = MvPolynomial.X a := by simp
      rw [← ha, liePoissonBracket_constr_constr]
    rw [heq i j k, heq j k i, heq k i j, ← map_add, ← map_add, lie_jacobi, map_zero]

/-- Explicit partial-derivative sum expansion of `b.liePoissonBracket f g` over finite bases. -/
theorem liePoissonBracket_eq_sum [Fintype σ] (f g : MvPolynomial σ R) :
    b.liePoissonBracket f g =
      ∑ i : σ, ∑ j : σ,
        (b.constr R MvPolynomial.X ⁅b i, b j⁆) *
          MvPolynomial.pderiv i f * MvPolynomial.pderiv j g :=
  MvPolynomial.polyBiderivation_eq_sum _ f g

/-- The basis equivalence `SymmetricAlgebra.equivMvPolynomial b` is a Poisson algebra isomorphism
between `(SymmetricAlgebra R L, SymmetricAlgebra.liePoissonBracket R L)` and
`(MvPolynomial σ R, b.liePoissonBracket)`. -/
theorem isPoissonAlgHom_equivMvPolynomial :
    LinearMap.IsPoissonAlgHom
      (SymmetricAlgebra.liePoissonBracket R L)
      b.liePoissonBracket
      (SymmetricAlgebra.equivMvPolynomial b).toAlgHom := by
  refine SymmetricAlgebra.isPoissonBracket_liePoissonBracket.isPoissonAlgHom_of_eq_on_generators
    b.isPoissonBracket_liePoissonBracket
    (s := Set.range (SymmetricAlgebra.ι R L)) (SymmetricAlgebra.adjoin_range_ι R L) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  change SymmetricAlgebra.equivMvPolynomial b
      (SymmetricAlgebra.liePoissonBracket R L
        (SymmetricAlgebra.ι R L x) (SymmetricAlgebra.ι R L y)) =
    b.liePoissonBracket (SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R L x))
      (SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R L y))
  rw [SymmetricAlgebra.liePoissonBracket_ι_ι, SymmetricAlgebra.equivMvPolynomial_ι,
    SymmetricAlgebra.equivMvPolynomial_ι, SymmetricAlgebra.equivMvPolynomial_ι,
    liePoissonBracket_constr_constr]

/-- Transfer of Poisson centralizers along `SymmetricAlgebra.equivMvPolynomial b` when `H` is
generated by `s : Set L`: `p ∈ poissonCentralizer R (lieSpan s)` iff its coordinate polynomial
Poisson commutes with every linear form `b.constr R X x` (`x ∈ s`). -/
theorem mem_poissonCentralizer_equivMvPolynomial_iff_lieSpan {s : Set L}
    {p : SymmetricAlgebra R L} :
    p ∈ SymmetricAlgebra.poissonCentralizer R (LieSubalgebra.lieSpan R L s) ↔
      ∀ x ∈ s,
        b.liePoissonBracket (b.constr R MvPolynomial.X x)
          (SymmetricAlgebra.equivMvPolynomial b p) = 0 := by
  rw [SymmetricAlgebra.mem_poissonCentralizer_iff_lieSpan]
  refine forall₂_congr fun x _ ↦ ?_
  have hhom := (LinearMap.isPoissonAlgHom_iff _ _ _).mp b.isPoissonAlgHom_equivMvPolynomial
    (SymmetricAlgebra.ι R L x) p
  change SymmetricAlgebra.equivMvPolynomial b
      (SymmetricAlgebra.liePoissonBracket R L (SymmetricAlgebra.ι R L x) p) =
    b.liePoissonBracket (SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R L x))
      (SymmetricAlgebra.equivMvPolynomial b p) at hhom
  rw [SymmetricAlgebra.equivMvPolynomial_ι] at hhom
  rw [← hhom]
  exact (EmbeddingLike.map_eq_zero_iff (f := SymmetricAlgebra.equivMvPolynomial b)).symm

end CoordinateLiePoisson

end Module.Basis

namespace SymmetricAlgebra

section Witnesses

/-- Over any commutative ring `R`, `ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R)` lies in
`SymmetricAlgebra.poissonCentralizer R ⊤` (nontriviality and non-centrality over `[Nontrivial R]`
are established by `not_mem_poissonCentralizer_top_heisenbergX`). -/
theorem heisenbergZ_mem_poissonCentralizer_top (R : Type*) [CommRing R] :
    ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R) ∈
      poissonCentralizer R (⊤ : LieSubalgebra R (TauCeti.heisenberg R)) := by
  rw [mem_poissonCentralizer_iff]
  intro h _
  simp

/-- Over any nontrivial commutative ring `R`, the Poisson centralizer of the full Heisenberg Lie
algebra is properly contained in `⊤` (`ι X ∉ S(H)^H`). -/
theorem not_mem_poissonCentralizer_top_heisenbergX (R : Type*) [CommRing R] [Nontrivial R] :
    ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R) ∉
      poissonCentralizer R (⊤ : LieSubalgebra R (TauCeti.heisenberg R)) := by
  intro hp
  have hy := (mem_poissonCentralizer_iff.mp hp) (TauCeti.heisenbergY R) trivial
  rw [liePoissonBracket_ι_ι, TauCeti.lie_heisenbergY_heisenbergX, ← neg_eq_zero] at hy
  exact liePoissonBracket_heisenbergX_heisenbergY_ne_zero R (by simpa [neg_neg] using hy)

end Witnesses

end SymmetricAlgebra

namespace UniversalEnvelopingAlgebra

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over `ℚ`, the commutant of the diagonal Cartan subalgebra in `U(sl_2(ℚ))` is preserved by
`pbwSymmetrizationCommutantEquiv` and witnesses a non-central commutant element. -/
theorem slFinTwo_diag_mem_commutant_and_not_center :
    let h : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
      LieAlgebra.SpecialLinear.singleSubSingle 0 1 1
    let H : LieSubalgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :=
      LieSubalgebra.lieSpan ℚ _ {h}
    let e := pbwSymmetrizationCommutantEquiv ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) H
    let u : _root_.UniversalEnvelopingAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :=
      e ⟨_root_.SymmetricAlgebra.ι ℚ _ h,
        _root_.SymmetricAlgebra.mem_poissonCentralizer_iff_lieSpan.mpr (by rintro _ rfl; simp)⟩
    u ∈ subalgebraCommutant ℚ H ∧
      u ∉ Subalgebra.center ℚ
        (_root_.UniversalEnvelopingAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)) := by
  intro h H e u
  refine ⟨Subtype.coe_prop _, fun hu ↦ ?_⟩
  let x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1
  have hcomm : ⁅_root_.UniversalEnvelopingAlgebra.ι ℚ x, u⁆ = 0 := by
    rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι] at hu
    rw [← lie_skew, hu x, neg_zero]
  have heq : ⁅_root_.UniversalEnvelopingAlgebra.ι ℚ x, u⁆ =
      TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationMap ℚ _
        (_root_.SymmetricAlgebra.ι ℚ _ ⁅x, h⁆) := by
    dsimp [u]
    rw [coe_pbwSymmetrizationCommutantEquiv_apply, lie_ι_pbwSymmetrizationMap,
      _root_.SymmetricAlgebra.liePoissonBracket_ι_ι]
  rw [hcomm, ← map_zero (TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationMap ℚ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))] at heq
  have hι := TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationMap_injective ℚ _ heq.symm
  let φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] ℚ :=
    ⟨⟨fun A ↦ A.val 0 1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hval := congrArg (_root_.SymmetricAlgebra.lift φ) hι
  simp only [_root_.SymmetricAlgebra.lift_ι_apply, map_zero] at hval
  have hnz : φ ⁅x, h⁆ = (-2 : ℚ) := by
    change (⁅x, h⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).val 0 1 = -2
    simp only [x, h, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      LieAlgebra.SpecialLinear.val_single, LieAlgebra.SpecialLinear.val_singleSubSingle]
    norm_num
  rw [hnz] at hval
  norm_num at hval

end Witnesses

end UniversalEnvelopingAlgebra
