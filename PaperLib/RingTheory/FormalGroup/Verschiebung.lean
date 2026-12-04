module

public import TauCeti.RingTheory.FormalGroup.BaseChange
public import TauCeti.RingTheory.FormalGroup.Frobenius.Basic
public import TauCeti.RingTheory.FormalGroup.Height.Ideal

import TauCeti.RingTheory.FormalGroup.Frobenius.Factorization
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Verschiebung Homomorphisms, Hasse Invariants, and Ordinary Formal Groups

This module develops the Hasse invariant, `p`-ordinary one-dimensional formal group laws, the
Verschiebung homomorphism and its `h`-fold iterates in prime characteristic `p`, and the ring-,
isomorphism-, ideal-, and height-theoretic characterizations of ordinariness, building on
`TauCeti.RingTheory.FormalGroup.Frobenius.Basic`, `TauCeti.RingTheory.FormalGroup.Height.Basic`,
`TauCeti.RingTheory.FormalGroup.Height.Ideal`, and `TauCeti.RingTheory.PowerSeries.Cartier`:

1. **Hasse invariant and `p`-ordinary formal group laws over arbitrary commutative rings
   (`FormalGroup.hasseInvariant`, `FormalGroup.IsOrdinary`)**: degree-`p` coefficient
   `v₁(F, p) = [X ^ p]([p]_F(X))`, base-change compatibility, explicit evaluations on `𝔾ₘ` and
   `𝔾ₐ`, the unit-Hasse-invariant mixin `FormalGroup.IsOrdinary`, base-change permanence, and
   nontrivial positive and negative witnesses (`FormalGroup.instIsOrdinary𝔾ₘ`,
   `FormalGroup.isOrdinary_𝔾ₘ`, `FormalGroup.not_isOrdinary_𝔾ₐ`).
2. **Verschiebung and iterated Verschiebung in prime characteristic `p`
   (`FormalGroup.verschiebungHom`, `FormalGroup.iterateVerschiebungHom`)**: unique factorization of
   `[p]_F` and `[p ^ h]_F` through relative Frobenius over arbitrary commutative `𝔽_p`-algebras
   (allowing nilpotent elements), explicit residue-zero Cartier series representations, dual
   compositions `V_F ∘ Φ_F = [p]_F` and `Φ_F ∘ V_F = [p]_{F^{(p)}}` (and their `h`-fold iterates),
   step recurrence `V_F^{(h + 1)}(X) = V_F(V_{F^{(p)}}^{(h)}(X))`, naturality under formal group
   homomorphisms, base change along ring homomorphisms, and evaluations on `𝔾ₐ` and `𝔾ₘ`.
3. **Characterizations of `p`-ordinariness (`FormalGroup.heightIdeal_two`,
   `TauCeti.FormalGroupIso.isOrdinary_iff`, `FormalGroup.tfae_isOrdinary`,
   `FormalGroup.isOrdinary_iff_height_eq_one`)**: Landweber presentation
   `I₂(F, p) = (p, v₁(F, p))`, modulo-`p` Hasse-invariant transformation law along homomorphisms
   and isomorphisms, characteristic-`p` isomorphism invariance of ordinariness, three-way
   equivalence between `p`-ordinariness, invertibility of `V_F`, and `I₂(F, p) = ⊤`, and equivalence
   with `F.height p = 1` over fields of characteristic `p`.

## Main declarations

* `FormalGroup.hasseInvariant`: Hasse invariant `[X ^ p]([p]_F(X))` of a formal group law `F`.
* `FormalGroup.IsOrdinary`: `Prop`-valued class asserting that `F.hasseInvariant p` is a unit.
* `FormalGroup.verschiebungHom`: Verschiebung homomorphism `F.map (frobenius R p) → F` in
  characteristic `p`.
* `FormalGroup.iterateVerschiebungHom`: `h`-fold iterated Verschiebung homomorphism
  `F.map (iterateFrobenius R p h) → F` in characteristic `p`.
* `FormalGroup.verschiebungHom_comp_frobeniusHom`, `FormalGroup.frobeniusHom_comp_verschiebungHom`,
  `FormalGroup.iterateVerschiebungHom_comp_iterateFrobeniusHom`,
  `FormalGroup.iterateFrobeniusHom_comp_iterateVerschiebungHom`: single-step and iterated dual
  Frobenius–Verschiebung factorizations.
* `TauCeti.FormalGroupHom.comp_verschiebungHom`,
  `TauCeti.FormalGroupHom.comp_iterateVerschiebungHom`: naturality of Verschiebung and iterated
  Verschiebung under formal group homomorphisms.
* `FormalGroup.heightIdeal_two`,
  `TauCeti.FormalGroupIso.hasseInvariant_mul_coeff_one_pow_sub_mem_span`,
  `TauCeti.FormalGroupIso.heightIdeal_two_eq_top_iff`: integral second height ideal formula and
  modulo-`p` coordinate transformation of the Hasse invariant.
* `FormalGroup.verschiebungIso`, `TauCeti.FormalGroupIso.isOrdinary_iff`,
  `FormalGroup.isOrdinary_iff_exists_formalGroupIso_verschiebungHom`,
  `FormalGroup.isOrdinary_iff_heightIdeal_two_eq_top`, `FormalGroup.tfae_isOrdinary`,
  `FormalGroup.isOrdinary_iff_height_eq_one`: characterizations of `p`-ordinariness over
  characteristic-`p` rings and fields.
-/

@[expose] public section

namespace FormalGroup

/-! ### Hasse invariants and `p`-ordinary formal group laws -/

section HasseInvariant

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Hasse invariant of a one-dimensional formal group law `F` over `R` at `p : ℕ`, defined as
the degree-`p` coefficient `[X ^ p]([p]_F(X))` of its multiplication-by-`p` series. -/
noncomputable def hasseInvariant (F : FormalGroup R) (p : ℕ) : R :=
  PowerSeries.coeff p (F.nsmulSeries p)

/-- Explicit formula for `FormalGroup.hasseInvariant` as the degree-`p` coefficient of
`F.nsmulSeries p`. -/
theorem hasseInvariant_def (F : FormalGroup R) (p : ℕ) :
    F.hasseInvariant p = PowerSeries.coeff p (F.nsmulSeries p) :=
  rfl

/-- The Hasse invariant of any formal group law at `0` is `0`. -/
@[simp, grind =]
theorem hasseInvariant_zero (F : FormalGroup R) : F.hasseInvariant 0 = 0 := by
  simp [hasseInvariant_def]

/-- The Hasse invariant of any formal group law at `1` is `1`. -/
@[simp, grind =]
theorem hasseInvariant_one (F : FormalGroup R) : F.hasseInvariant 1 = 1 := by
  simp [hasseInvariant_def]

/-- The Hasse invariant of the base-changed formal group law `F.map φ` at `p` equals the image
under `φ` of the Hasse invariant of `F` at `p`. -/
@[simp, grind =]
theorem hasseInvariant_map (F : FormalGroup R) (φ : R →+* S) (p : ℕ) :
    (F.map φ).hasseInvariant p = φ (F.hasseInvariant p) := by
  simp [hasseInvariant_def]

/-- Base change along a ring homomorphism `φ : R →+* S` carries the Hasse invariant of `F` at `p`
to the Hasse invariant of `F.map φ` at `p`. -/
theorem map_hasseInvariant (F : FormalGroup R) (φ : R →+* S) (p : ℕ) :
    φ (F.hasseInvariant p) = (F.map φ).hasseInvariant p :=
  (F.hasseInvariant_map φ p).symm

/-- For every `m ≥ 1`, the Hasse invariant of the multiplicative formal group law `𝔾ₘ` at `m` is
`1`. -/
@[simp, grind =]
theorem hasseInvariant_𝔾ₘ {m : ℕ} (hm : 1 ≤ m) :
    (𝔾ₘ : FormalGroup R).hasseInvariant m = 1 := by
  have hm0 : m ≠ 0 := by omega
  rw [hasseInvariant_def, nsmulSeries_𝔾ₘ, map_sub, add_comm, add_pow]
  simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one, hm0]

/-- For every `m ≥ 2`, the Hasse invariant of the additive formal group law `𝔾ₐ` at `m` is `0`. -/
@[simp, grind =]
theorem hasseInvariant_𝔾ₐ {m : ℕ} (hm : 2 ≤ m) :
    (𝔾ₐ : FormalGroup R).hasseInvariant m = 0 := by
  have hm1 : m ≠ 1 := by omega
  rw [hasseInvariant_def, nsmulSeries_𝔾ₐ, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X]
  simp [hm1]

/-- A one-dimensional formal group law `F` over `R` is `p`-ordinary if its Hasse invariant
`F.hasseInvariant p` is a unit in `R`. -/
class IsOrdinary (F : FormalGroup R) (p : ℕ) : Prop where
  /-- The Hasse invariant of a `p`-ordinary formal group law is invertible in `R`. -/
  isUnit_hasseInvariant : IsUnit (F.hasseInvariant p)

/-- A formal group law `F` is `p`-ordinary if and only if `F.hasseInvariant p` is a unit in `R`. -/
@[simp, grind =]
theorem isOrdinary_iff {F : FormalGroup R} {p : ℕ} :
    F.IsOrdinary p ↔ IsUnit (F.hasseInvariant p) :=
  ⟨fun h ↦ h.isUnit_hasseInvariant, fun h ↦ ⟨h⟩⟩

/-- Base change along any ring homomorphism preserves `p`-ordinariness. -/
instance isOrdinary_map (F : FormalGroup R) (p : ℕ) [h : F.IsOrdinary p] (φ : R →+* S) :
    (F.map φ).IsOrdinary p :=
  ⟨by rw [hasseInvariant_map]; exact φ.isUnit_map h.isUnit_hasseInvariant⟩

/-- Over any commutative ring `R`, the multiplicative formal group law `𝔾ₘ` is `m`-ordinary for
every `m ≥ 1`. -/
theorem isOrdinary_𝔾ₘ {m : ℕ} (hm : 1 ≤ m) : (𝔾ₘ : FormalGroup R).IsOrdinary m :=
  ⟨by simp [hm]⟩

/-- The multiplicative formal group law `𝔾ₘ` is `m`-ordinary for every nonzero `m : ℕ`. -/
instance instIsOrdinary𝔾ₘ (m : ℕ) [NeZero m] : (𝔾ₘ : FormalGroup R).IsOrdinary m :=
  isOrdinary_𝔾ₘ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))

/-- Over any nontrivial commutative ring `R`, the additive formal group law `𝔾ₐ` is not
`m`-ordinary for any `m ≥ 2`. -/
theorem not_isOrdinary_𝔾ₐ [Nontrivial R] {m : ℕ} (hm : 2 ≤ m) :
    ¬ (𝔾ₐ : FormalGroup R).IsOrdinary m := by
  simp [hm]

/-- Over every nontrivial commutative ring `R` and every `m ≥ 2`, there exist both an `m`-ordinary
commutative formal group law (`𝔾ₘ`) and a non-`m`-ordinary commutative formal group law (`𝔾ₐ`). -/
theorem exists_isOrdinary_and_not_isOrdinary [Nontrivial R] {m : ℕ} (hm : 2 ≤ m) :
    (∃ F : FormalGroup R, F.IsComm ∧ F.IsOrdinary m) ∧
      (∃ F : FormalGroup R, F.IsComm ∧ ¬ F.IsOrdinary m) :=
  ⟨⟨𝔾ₘ, inferInstance, isOrdinary_𝔾ₘ (by omega)⟩, ⟨𝔾ₐ, inferInstance, not_isOrdinary_𝔾ₐ hm⟩⟩

end HasseInvariant

end FormalGroup

namespace TauCeti.FormalGroupHom

/-! ### Intertwining multiplication by `n` and right-cancellation along Frobenius -/

section IntertwineAndCancel

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

/-- Every homomorphism between commutative formal group laws commutes with the bundled
multiplication-by-`n` endomorphisms. -/
theorem comp_nsmulHom [F.IsComm] [G.IsComm] (f : FormalGroupHom F G) (n : ℕ) :
    f.comp (F.nsmulHom n) = (G.nsmulHom n).comp f := by
  ext1
  simpa only [comp_toPowerSeries, FormalGroup.nsmulHom_toPowerSeries] using f.subst_nsmulSeries n

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- Precomposition with the `h`-fold iterated relative Frobenius homomorphism cancels on the right
for formal group homomorphisms over any commutative ring of prime characteristic `p`. -/
theorem eq_of_comp_iterateFrobeniusHom_eq {h : ℕ}
    {g₁ g₂ : FormalGroupHom (F.map (iterateFrobenius R p h)) G}
    (heq : g₁.comp (F.iterateFrobeniusHom p h) = g₂.comp (F.iterateFrobeniusHom p h)) :
    g₁ = g₂ := by
  ext1
  exact PowerSeries.expand_injective (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero) <| by
    simpa only [comp_iterateFrobeniusHom_toPowerSeries] using congrArg toPowerSeries heq

/-- Precomposition with `FormalGroup.iterateFrobeniusHom` is injective. -/
theorem comp_iterateFrobeniusHom_inj {h : ℕ} :
    Function.Injective fun g : FormalGroupHom (F.map (iterateFrobenius R p h)) G ↦
      g.comp (F.iterateFrobeniusHom p h) :=
  fun _ _ ↦ eq_of_comp_iterateFrobeniusHom_eq

/-- Precomposition with the single-step relative Frobenius homomorphism cancels on the right for
formal group homomorphisms over any commutative ring of prime characteristic `p`. -/
theorem eq_of_comp_frobeniusHom_eq
    {g₁ g₂ : FormalGroupHom (F.map (frobenius R p)) G}
    (heq : g₁.comp (F.frobeniusHom p) = g₂.comp (F.frobeniusHom p)) :
    g₁ = g₂ := by
  ext1
  exact PowerSeries.expand_injective p (Fact.out : p.Prime).ne_zero <| by
    simpa only [comp_toPowerSeries, FormalGroup.frobeniusHom_toPowerSeries,
      ← PowerSeries.expand_apply p (Fact.out : p.Prime).ne_zero] using congrArg toPowerSeries heq

/-- Precomposition with `FormalGroup.frobeniusHom` is injective. -/
theorem comp_frobeniusHom_inj :
    Function.Injective fun g : FormalGroupHom (F.map (frobenius R p)) G ↦
      g.comp (F.frobeniusHom p) :=
  fun _ _ ↦ eq_of_comp_frobeniusHom_eq

end IntertwineAndCancel

end TauCeti.FormalGroupHom

namespace FormalGroup

/-! ### Verschiebung and iterated Verschiebung in prime characteristic `p` -/

section Verschiebung

/-- The Verschiebung homomorphism `V_F : F.map (frobenius R p) → F` of a commutative formal group
law `F` over a commutative ring `R` of prime characteristic `p`, obtained by factoring
multiplication by `p` through relative Frobenius. -/
noncomputable def verschiebungHom {R : Type*} [CommRing R] (F : FormalGroup R) (p : ℕ)
    [Fact p.Prime] [CharP R p] [F.IsComm] : TauCeti.FormalGroupHom (F.map (frobenius R p)) F :=
  (F.nsmulHom p).frobeniusFactor (by simp [CharP.cast_eq_zero])

variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- Explicit definition of `FormalGroup.verschiebungHom` via
`TauCeti.FormalGroupHom.frobeniusFactor`. -/
theorem verschiebungHom_def (F : FormalGroup R) [F.IsComm] :
    F.verschiebungHom p = (F.nsmulHom p).frobeniusFactor (by simp [CharP.cast_eq_zero]) :=
  rfl

/-- The underlying formal power series of `FormalGroup.verschiebungHom` is the residue-zero
Cartier component of `F.nsmulSeries p`. -/
@[simp, grind =]
theorem verschiebungHom_toPowerSeries (F : FormalGroup R) [F.IsComm] :
    (F.verschiebungHom p).toPowerSeries = PowerSeries.cartier R p 0 (F.nsmulSeries p) := by
  simp [verschiebungHom_def]

/-- The degree-`n` coefficient of `F.verschiebungHom p` is the degree-`(p * n)` coefficient of
`F.nsmulSeries p`. -/
theorem coeff_verschiebungHom (F : FormalGroup R) [F.IsComm] (n : ℕ) :
    PowerSeries.coeff n (F.verschiebungHom p).toPowerSeries =
      PowerSeries.coeff (p * n) (F.nsmulSeries p) := by
  simp

/-- The linear coefficient (tangent scalar) of `F.verschiebungHom p` equals the Hasse invariant
`F.hasseInvariant p`. -/
theorem coeff_one_verschiebungHom (F : FormalGroup R) [F.IsComm] :
    PowerSeries.coeff 1 (F.verschiebungHom p).toPowerSeries = F.hasseInvariant p := by
  simp [hasseInvariant_def]

/-- Composing Verschiebung after relative Frobenius recovers multiplication by `p` on `F`. -/
@[simp]
theorem verschiebungHom_comp_frobeniusHom (F : FormalGroup R) [F.IsComm] :
    (F.verschiebungHom p).comp (F.frobeniusHom p) = F.nsmulHom p :=
  (F.nsmulHom p).frobeniusFactor_comp_frobeniusHom _

/-- Composing relative Frobenius after Verschiebung recovers multiplication by `p` on the
Frobenius twist `F.map (frobenius R p)`. -/
@[simp]
theorem frobeniusHom_comp_verschiebungHom (F : FormalGroup R) [F.IsComm] :
    (F.frobeniusHom p).comp (F.verschiebungHom p) = (F.map (frobenius R p)).nsmulHom p := by
  apply TauCeti.FormalGroupHom.eq_of_comp_frobeniusHom_eq
  rw [TauCeti.FormalGroupHom.comp_assoc, verschiebungHom_comp_frobeniusHom,
    (F.frobeniusHom p).comp_nsmulHom p]

/-- A formal group homomorphism `g : F.map (frobenius R p) → F` satisfies
`g ∘ Φ_F = [p]_F` if and only if `g = F.verschiebungHom p`. -/
theorem comp_frobeniusHom_eq_nsmulHom_iff {F : FormalGroup R} [F.IsComm]
    {g : TauCeti.FormalGroupHom (F.map (frobenius R p)) F} :
    g.comp (F.frobeniusHom p) = F.nsmulHom p ↔ g = F.verschiebungHom p := by
  rw [← F.verschiebungHom_comp_frobeniusHom (p := p)]
  exact TauCeti.FormalGroupHom.comp_frobeniusHom_inj.eq_iff

private noncomputable def iterateVerschiebungAux :
    (h : ℕ) → (F : FormalGroup R) → [F.IsComm] →
      TauCeti.FormalGroupHom (F.map (iterateFrobenius R p h)) F
  | 0, F, _ =>
    (TauCeti.FormalGroupHom.id F).ofSourceEq (by rw [iterateFrobenius_zero, F.map_id])
  | h + 1, F, _ =>
    ((F.verschiebungHom p).comp
      (iterateVerschiebungAux h (F.map (frobenius R p)))).ofSourceEq
      (by rw [F.map_comp, iterateFrobenius_add, iterateFrobenius_one])

private theorem iterateVerschiebungAux_comp_iterateFrobeniusHom (h : ℕ) :
    ∀ (F : FormalGroup R) [F.IsComm],
      (iterateVerschiebungAux (p := p) h F).comp (F.iterateFrobeniusHom p h) =
        F.nsmulHom (p ^ h) := by
  induction h with
  | zero =>
    intro F _
    ext1
    simp [iterateVerschiebungAux, PowerSeries.X_subst]
  | succ h ih =>
    intro F _
    let F' := F.map (frobenius R p)
    have hih := congrArg TauCeti.FormalGroupHom.toPowerSeries (ih F')
    rw [TauCeti.FormalGroupHom.comp_toPowerSeries, iterateFrobeniusHom_toPowerSeries,
      nsmulHom_toPowerSeries] at hih
    have hXp : PowerSeries.HasSubst (PowerSeries.X ^ p : PowerSeries R) :=
      PowerSeries.HasSubst.X_pow (Fact.out : p.Prime).ne_zero
    have hXph : PowerSeries.HasSubst (PowerSeries.X ^ p ^ h : PowerSeries R) :=
      PowerSeries.HasSubst.X_pow (pow_ne_zero h (Fact.out : p.Prime).ne_zero)
    have hXph1 : PowerSeries.HasSubst (PowerSeries.X ^ p ^ (h + 1) : PowerSeries R) :=
      PowerSeries.HasSubst.X_pow (pow_ne_zero (h + 1) (Fact.out : p.Prime).ne_zero)
    have hpow : (PowerSeries.X ^ p ^ (h + 1) : PowerSeries R) =
        PowerSeries.subst (PowerSeries.X ^ p : PowerSeries R)
          (PowerSeries.X ^ p ^ h : PowerSeries R) := by
      rw [PowerSeries.subst_pow hXp, PowerSeries.subst_X hXp, ← pow_mul, ← pow_succ']
    ext1
    simp only [iterateVerschiebungAux, TauCeti.FormalGroupHom.comp_toPowerSeries,
      TauCeti.FormalGroupHom.ofSourceEq_toPowerSeries, iterateFrobeniusHom_toPowerSeries,
      nsmulHom_toPowerSeries]
    rw [PowerSeries.subst_comp_subst_apply (iterateVerschiebungAux (p := p) h F').hasSubst hXph1,
      hpow, ← PowerSeries.subst_comp_subst_apply hXph hXp, hih,
      ← PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero' (F'.constantCoeff_nsmulSeries (p ^ h))) hXp,
      (F.verschiebungHom p).subst_nsmulSeries (p ^ h),
      PowerSeries.subst_comp_subst_apply (F.verschiebungHom p).hasSubst hXp]
    have hv : PowerSeries.subst (PowerSeries.X ^ p) (F.verschiebungHom p).toPowerSeries =
        F.nsmulSeries p := by
      simpa only [TauCeti.FormalGroupHom.comp_toPowerSeries, frobeniusHom_toPowerSeries,
        nsmulHom_toPowerSeries] using
        congrArg TauCeti.FormalGroupHom.toPowerSeries
          (F.verschiebungHom_comp_frobeniusHom (p := p))
    rw [hv, ← F.nsmulSeries_mul (p ^ h) p, ← pow_succ]

private theorem iterateVerschiebungAux_toPowerSeries (F : FormalGroup R) [F.IsComm] (h : ℕ) :
    (iterateVerschiebungAux (p := p) h F).toPowerSeries =
      PowerSeries.cartier R (p ^ h) 0 (F.nsmulSeries (p ^ h)) := by
  ext n
  rw [PowerSeries.coeff_cartier, Nat.add_zero]
  simpa only [nsmulHom_toPowerSeries] using
    (F.nsmulHom (p ^ h)).coeff_of_comp_iterateFrobeniusHom_eq h _
      (iterateVerschiebungAux_comp_iterateFrobeniusHom h F) n

end Verschiebung

/-- The `h`-fold iterated Verschiebung homomorphism `V_F^{(h)} : F.map (iterateFrobenius R p h) → F`
of a commutative formal group law `F` over a commutative ring `R` of prime characteristic `p`,
with underlying power series `PowerSeries.cartier R (p ^ h) 0 (F.nsmulSeries (p ^ h))`. -/
noncomputable def iterateVerschiebungHom {R : Type*} [CommRing R] (F : FormalGroup R) (p : ℕ)
    [Fact p.Prime] [CharP R p] [F.IsComm] (h : ℕ) :
    TauCeti.FormalGroupHom (F.map (iterateFrobenius R p h)) F where
  toPowerSeries := PowerSeries.cartier R (p ^ h) 0 (F.nsmulSeries (p ^ h))
  zero_constantCoeff := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_cartier, Nat.mul_zero,
      Nat.add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, F.constantCoeff_nsmulSeries]
  hom := by
    rw [← iterateVerschiebungAux_toPowerSeries]
    exact (iterateVerschiebungAux (p := p) h F).hom

section IterateVerschiebung

variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- The underlying formal power series of `FormalGroup.iterateVerschiebungHom` is definitionally
`PowerSeries.cartier R (p ^ h) 0 (F.nsmulSeries (p ^ h))`. -/
@[simp, grind =]
theorem iterateVerschiebungHom_toPowerSeries (F : FormalGroup R) [F.IsComm] (h : ℕ) :
    (F.iterateVerschiebungHom p h).toPowerSeries =
      PowerSeries.cartier R (p ^ h) 0 (F.nsmulSeries (p ^ h)) :=
  rfl

private theorem iterateVerschiebungHom_eq_aux (F : FormalGroup R) [F.IsComm] (h : ℕ) :
    F.iterateVerschiebungHom p h = iterateVerschiebungAux (p := p) h F := by
  ext1
  exact (iterateVerschiebungAux_toPowerSeries F h).symm

/-- The degree-`n` coefficient of `F.iterateVerschiebungHom p h` is the degree-`(p ^ h * n)`
coefficient of `F.nsmulSeries (p ^ h)`. -/
theorem coeff_iterateVerschiebungHom (F : FormalGroup R) [F.IsComm] (h n : ℕ) :
    PowerSeries.coeff n (F.iterateVerschiebungHom p h).toPowerSeries =
      PowerSeries.coeff (p ^ h * n) (F.nsmulSeries (p ^ h)) := by
  simp

/-- Composing `h`-fold iterated Verschiebung after `h`-fold iterated relative Frobenius recovers
multiplication by `p ^ h` on `F`. -/
@[simp]
theorem iterateVerschiebungHom_comp_iterateFrobeniusHom (F : FormalGroup R) [F.IsComm] (h : ℕ) :
    (F.iterateVerschiebungHom p h).comp (F.iterateFrobeniusHom p h) = F.nsmulHom (p ^ h) := by
  rw [iterateVerschiebungHom_eq_aux]
  exact iterateVerschiebungAux_comp_iterateFrobeniusHom h F

/-- Composing `h`-fold iterated relative Frobenius after `h`-fold iterated Verschiebung recovers
multiplication by `p ^ h` on the Frobenius twist `F.map (iterateFrobenius R p h)`. -/
@[simp]
theorem iterateFrobeniusHom_comp_iterateVerschiebungHom (F : FormalGroup R) [F.IsComm] (h : ℕ) :
    (F.iterateFrobeniusHom p h).comp (F.iterateVerschiebungHom p h) =
      (F.map (iterateFrobenius R p h)).nsmulHom (p ^ h) := by
  apply TauCeti.FormalGroupHom.eq_of_comp_iterateFrobeniusHom_eq
  rw [TauCeti.FormalGroupHom.comp_assoc, iterateVerschiebungHom_comp_iterateFrobeniusHom,
    (F.iterateFrobeniusHom p h).comp_nsmulHom (p ^ h)]

/-- A formal group homomorphism `g : F.map (iterateFrobenius R p h) → F` satisfies
`g ∘ Φ_F^{(h)} = [p ^ h]_F` if and only if `g = F.iterateVerschiebungHom p h`. -/
theorem comp_iterateFrobeniusHom_eq_nsmulHom_iff {F : FormalGroup R} [F.IsComm] {h : ℕ}
    {g : TauCeti.FormalGroupHom (F.map (iterateFrobenius R p h)) F} :
    g.comp (F.iterateFrobeniusHom p h) = F.nsmulHom (p ^ h) ↔
      g = F.iterateVerschiebungHom p h := by
  rw [← F.iterateVerschiebungHom_comp_iterateFrobeniusHom h]
  exact TauCeti.FormalGroupHom.comp_iterateFrobeniusHom_inj.eq_iff

/-- At `h = 0`, the iterated Verschiebung power series is `PowerSeries.X`. -/
theorem iterateVerschiebungHom_zero_toPowerSeries (F : FormalGroup R) [F.IsComm] :
    (F.iterateVerschiebungHom p 0).toPowerSeries = PowerSeries.X := by
  simp

/-- At `h = 0`, iterated Verschiebung agrees with the identity homomorphism after transporting the
source along `iterateFrobenius_zero` and `FormalGroup.map_id`. -/
theorem iterateVerschiebungHom_zero (F : FormalGroup R) [F.IsComm] :
    (F.iterateVerschiebungHom p 0).ofSourceEq (by rw [iterateFrobenius_zero, F.map_id]) =
      TauCeti.FormalGroupHom.id F := by
  ext1
  simp

/-- At `h = 1`, iterated Verschiebung agrees with single-step Verschiebung after transporting the
source along `iterateFrobenius_one`. -/
theorem iterateVerschiebungHom_one (F : FormalGroup R) [F.IsComm] :
    (F.iterateVerschiebungHom p 1).ofSourceEq (congrArg F.map (iterateFrobenius_one R p)) =
      F.verschiebungHom p := by
  ext1
  simp

/-- At `h = 1`, the underlying power series of `F.iterateVerschiebungHom p 1` equals that of
`F.verschiebungHom p`. -/
theorem iterateVerschiebungHom_one_toPowerSeries (F : FormalGroup R) [F.IsComm] :
    (F.iterateVerschiebungHom p 1).toPowerSeries = (F.verschiebungHom p).toPowerSeries := by
  simp

/-- Step recurrence for iterated Verschiebung at the level of formal power series:
`V_F^{(h + 1)}(X) = V_F(V_{F^{(p)}}^{(h)}(X))`. -/
theorem iterateVerschiebungHom_succ_toPowerSeries (F : FormalGroup R) [F.IsComm] (h : ℕ) :
    (F.iterateVerschiebungHom p (h + 1)).toPowerSeries =
      (F.verschiebungHom p).toPowerSeries.subst
        (((F.map (frobenius R p)).iterateVerschiebungHom p h).toPowerSeries) := by
  rw [iterateVerschiebungHom_eq_aux, iterateVerschiebungHom_eq_aux]
  simp [iterateVerschiebungAux]

/-- Along any ring homomorphism `ψ : R →+* S` between commutative rings of prime characteristic `p`,
base change commutes with Verschiebung on underlying formal power series. -/
theorem map_verschiebungHom_toPowerSeries [CharP S p] (F : FormalGroup R) [F.IsComm]
    (ψ : R →+* S) :
    ((F.verschiebungHom p).map ψ).toPowerSeries = ((F.map ψ).verschiebungHom p).toPowerSeries := by
  ext n
  simp

/-- Along any ring homomorphism `ψ : R →+* S` between commutative rings of prime characteristic `p`,
base change commutes with `h`-fold iterated Verschiebung on underlying formal power series. -/
theorem map_iterateVerschiebungHom_toPowerSeries [CharP S p] (F : FormalGroup R) [F.IsComm]
    (ψ : R →+* S) (h : ℕ) :
    ((F.iterateVerschiebungHom p h).map ψ).toPowerSeries =
      ((F.map ψ).iterateVerschiebungHom p h).toPowerSeries := by
  ext n
  simp

/-- In prime characteristic `p`, the Verschiebung series of the additive formal group law `𝔾ₐ` is
identically `0`. -/
@[simp high, grind =]
theorem verschiebungHom_𝔾ₐ_toPowerSeries :
    ((𝔾ₐ : FormalGroup R).verschiebungHom p).toPowerSeries = 0 := by
  ext n
  simp [CharP.cast_eq_zero]

/-- In prime characteristic `p`, the Verschiebung series of the multiplicative formal group law `𝔾ₘ`
is `PowerSeries.X`. -/
@[simp high, grind =]
theorem verschiebungHom_𝔾ₘ_toPowerSeries :
    ((𝔾ₘ : FormalGroup R).verschiebungHom p).toPowerSeries = PowerSeries.X := by
  have : CharP (PowerSeries R) p :=
    charP_of_injective_algebraMap PowerSeries.C_injective p
  ext n
  rw [verschiebungHom_toPowerSeries, PowerSeries.coeff_cartier, nsmulSeries_𝔾ₘ, add_pow_char,
    one_pow, add_sub_cancel_left, Nat.add_zero, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
  simp [(Fact.out : p.Prime).ne_zero]

/-- In prime characteristic `p`, for every `h ≠ 0`, the `h`-fold iterated Verschiebung series of
`𝔾ₐ` is identically `0`. -/
@[simp high, grind =]
theorem iterateVerschiebungHom_𝔾ₐ_toPowerSeries {h : ℕ} (hh : h ≠ 0) :
    ((𝔾ₐ : FormalGroup R).iterateVerschiebungHom p h).toPowerSeries = 0 := by
  have : CharP (PowerSeries R) p :=
    charP_of_injective_algebraMap PowerSeries.C_injective p
  ext n
  simp [CharP.cast_eq_zero, zero_pow hh]

/-- In prime characteristic `p`, for every `h : ℕ`, the `h`-fold iterated Verschiebung series of
`𝔾ₘ` is `PowerSeries.X`. -/
@[simp high, grind =]
theorem iterateVerschiebungHom_𝔾ₘ_toPowerSeries (h : ℕ) :
    ((𝔾ₘ : FormalGroup R).iterateVerschiebungHom p h).toPowerSeries = PowerSeries.X := by
  have : ExpChar (PowerSeries R) p :=
    expChar_of_injective_algebraMap PowerSeries.C_injective p
  have hph : p ^ h ≠ 0 := pow_ne_zero h (Fact.out : p.Prime).ne_zero
  ext n
  rw [iterateVerschiebungHom_toPowerSeries, PowerSeries.coeff_cartier, nsmulSeries_𝔾ₘ,
    add_pow_expChar_pow, one_pow, add_sub_cancel_left, Nat.add_zero, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X]
  simp [Nat.mul_eq_left hph]

end IterateVerschiebung

end FormalGroup

namespace TauCeti.FormalGroupHom

/-! ### Naturality of Verschiebung under formal group homomorphisms -/

section Naturality

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
  {F G : FormalGroup R} [F.IsComm] [G.IsComm]

/-- Iterated Verschiebung is natural with respect to formal group homomorphisms:
`f ∘ V_F^{(h)} = V_G^{(h)} ∘ (iterateFrobenius R p h)_* f`. -/
theorem comp_iterateVerschiebungHom (f : FormalGroupHom F G) (h : ℕ) :
    f.comp (F.iterateVerschiebungHom p h) =
      (G.iterateVerschiebungHom p h).comp (f.map (iterateFrobenius R p h)) := by
  apply eq_of_comp_iterateFrobeniusHom_eq
  rw [comp_assoc, F.iterateVerschiebungHom_comp_iterateFrobeniusHom h, f.comp_nsmulHom (p ^ h),
    comp_assoc, f.map_comp_iterateFrobeniusHom h, ← comp_assoc,
    G.iterateVerschiebungHom_comp_iterateFrobeniusHom h]

/-- Single-step Verschiebung is natural with respect to formal group homomorphisms:
`f ∘ V_F = V_G ∘ (frobenius R p)_* f`. -/
theorem comp_verschiebungHom (f : FormalGroupHom F G) :
    f.comp (F.verschiebungHom p) =
      (G.verschiebungHom p).comp (f.map (frobenius R p)) := by
  apply eq_of_comp_frobeniusHom_eq
  rw [comp_assoc, F.verschiebungHom_comp_frobeniusHom, f.comp_nsmulHom p,
    comp_assoc, f.map_comp_frobeniusHom, ← comp_assoc,
    G.verschiebungHom_comp_frobeniusHom]

end Naturality

end TauCeti.FormalGroupHom

namespace FormalGroup

/-! ### Characterizations of `p`-ordinary formal group laws -/

private theorem le_order_nsmulSeries_of_natCast_eq_zero {R : Type*} [CommRing R]
    (F : FormalGroup R) [F.IsComm] {p : ℕ} (hp : p.Prime) (hpR : (p : R) = 0) :
    (p : ℕ∞) ≤ (F.nsmulSeries p).order := by
  by_cases h0 : F.nsmulSeries p = 0
  · simp [h0]
  · obtain ⟨h, hh0, hord⟩ := F.exists_order_nsmulSeries_eq_pow hp hpR h0
    rw [hord, Nat.cast_le]
    exact Nat.le_self_pow hh0 p

/-- Over any commutative ring `R` and any prime `p`, the second height ideal `I₂(F, p)` of a
commutative formal group law `F` is generated by `p` and the Hasse invariant `F.hasseInvariant p`.
-/
theorem heightIdeal_two {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm] {p : ℕ}
    (hp : p.Prime) :
    F.heightIdeal p 2 = Ideal.span {(p : R)} ⊔ Ideal.span {F.hasseInvariant p} := by
  rw [F.heightIdeal_succ hp 1, F.heightIdeal_one hp, pow_one, ← hasseInvariant_def]

/-- When `F` is a `p`-ordinary commutative formal group law over a commutative ring `R` of prime
characteristic `p`, its Verschiebung homomorphism upgrades to a formal group isomorphism
`F.map (frobenius R p) → F`. -/
noncomputable def verschiebungIso {R : Type*} [CommRing R] (F : FormalGroup R) (p : ℕ)
    [Fact p.Prime] [CharP R p] [F.IsComm] [F.IsOrdinary p] :
    TauCeti.FormalGroupIso (F.map (frobenius R p)) F :=
  (F.verschiebungHom p).toIso <| by
    rw [F.coeff_one_verschiebungHom]
    exact IsOrdinary.isUnit_hasseInvariant

section OrdinarinessCharP

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- The underlying homomorphism of `F.verschiebungIso p` is `F.verschiebungHom p`. -/
@[simp]
theorem verschiebungIso_toHom (F : FormalGroup R) [F.IsComm] [F.IsOrdinary p] :
    (F.verschiebungIso p).toHom = F.verschiebungHom p := by
  simp [verschiebungIso]

/-- Over a commutative ring `R` of prime characteristic `p`, a commutative formal group law `F` is
`p`-ordinary if and only if `F.verschiebungHom p` extends to an isomorphism of formal group laws. -/
theorem isOrdinary_iff_exists_formalGroupIso_verschiebungHom (F : FormalGroup R) [F.IsComm] :
    F.IsOrdinary p ↔
      ∃ e : TauCeti.FormalGroupIso (F.map (frobenius R p)) F, e.toHom = F.verschiebungHom p := by
  refine ⟨fun h ↦ ⟨F.verschiebungIso p, F.verschiebungIso_toHom⟩, ?_⟩
  rintro ⟨e, he⟩
  rw [isOrdinary_iff, ← F.coeff_one_verschiebungHom (p := p), ← he]
  exact e.isUnit_coeff_one

/-- Over a commutative ring `R` of prime characteristic `p`, a commutative formal group law `F` is
`p`-ordinary if and only if its second height ideal `F.heightIdeal p 2` is the unit ideal `⊤`. -/
theorem isOrdinary_iff_heightIdeal_two_eq_top (F : FormalGroup R) [F.IsComm] :
    F.IsOrdinary p ↔ F.heightIdeal p 2 = ⊤ := by
  rw [F.heightIdeal_two (Fact.out : p.Prime), CharP.cast_eq_zero R p,
    Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq, Ideal.span_singleton_eq_top, isOrdinary_iff]

/-- Three-way characterization of `p`-ordinariness for a commutative formal group law `F` over a
commutative ring `R` of prime characteristic `p`:
1. `F` is `p`-ordinary (`F.IsOrdinary p`);
2. `F.verschiebungHom p` is the forward homomorphism of a `TauCeti.FormalGroupIso`;
3. the second height ideal `F.heightIdeal p 2` equals `⊤`. -/
theorem tfae_isOrdinary (F : FormalGroup R) [F.IsComm] :
    [F.IsOrdinary p,
      ∃ e : TauCeti.FormalGroupIso (F.map (frobenius R p)) F, e.toHom = F.verschiebungHom p,
      F.heightIdeal p 2 = ⊤].TFAE := by
  tfae_have 1 ↔ 2 := F.isOrdinary_iff_exists_formalGroupIso_verschiebungHom
  tfae_have 1 ↔ 3 := F.isOrdinary_iff_heightIdeal_two_eq_top
  tfae_finish

end OrdinarinessCharP

section OrdinarinessField

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

/-- Over a field `K` of characteristic `p`, a commutative formal group law `F` is `p`-ordinary if
and only if `F.height p = 1`. -/
theorem isOrdinary_iff_height_eq_one (F : FormalGroup K) [F.IsComm] :
    F.IsOrdinary p ↔ F.height p = 1 := by
  rw [isOrdinary_iff, isUnit_iff_ne_zero, hasseInvariant_def, F.height_eq_one_iff]

end OrdinarinessField

end FormalGroup

namespace TauCeti

section OrdinarinessCongruence

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

/-- Over any commutative ring `R`, any homomorphism `f : F → G` between commutative formal group
laws relates their Hasse invariants at a prime `p` modulo `p R` by
`v₁(G, p) * u ^ p ≡ u * v₁(F, p) (mod p R)`, where `u = [X ^ 1] f(X)`. -/
theorem FormalGroupHom.hasseInvariant_mul_coeff_one_pow_sub_mem_span [F.IsComm] [G.IsComm]
    (f : FormalGroupHom F G) {p : ℕ} (hp : p.Prime) :
    G.hasseInvariant p * (PowerSeries.coeff 1 f.toPowerSeries) ^ p -
      PowerSeries.coeff 1 f.toPowerSeries * F.hasseInvariant p ∈ Ideal.span {(p : R)} := by
  let I : Ideal R := Ideal.span {(p : R)}
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hp0 : (p : R ⧸ I) = 0 := by
    rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self (p : R)
  have hrel := (f.map π).coeff_nsmulSeries_mul_coeff_one_pow_of_le_order p
    ((F.map π).le_order_nsmulSeries_of_natCast_eq_zero hp hp0)
    ((G.map π).le_order_nsmulSeries_of_natCast_eq_zero hp hp0)
  simpa only [map_mul, map_pow, FormalGroup.hasseInvariant_def, FormalGroup.coeff_nsmulSeries_map,
    FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map] using hrel

/-- Over any commutative ring `R`, any isomorphism `e : F ≃ G` between commutative formal group laws
satisfies `v₁(G, p) * u ^ p - u * v₁(F, p) ∈ (p)` for every prime `p`, where
`u = [X ^ 1] e(X)`. -/
theorem FormalGroupIso.hasseInvariant_mul_coeff_one_pow_sub_mem_span [F.IsComm] [G.IsComm]
    (e : FormalGroupIso F G) {p : ℕ} (hp : p.Prime) :
    G.hasseInvariant p * (PowerSeries.coeff 1 e.toHom.toPowerSeries) ^ p -
      PowerSeries.coeff 1 e.toHom.toPowerSeries * F.hasseInvariant p ∈ Ideal.span {(p : R)} :=
  e.toHom.hasseInvariant_mul_coeff_one_pow_sub_mem_span hp

/-- Any formal group isomorphism `e : F ≃ G` preserves triviality of the second height ideal
`heightIdeal p 2 = ⊤`. -/
theorem FormalGroupIso.heightIdeal_two_eq_top_iff (e : FormalGroupIso F G) (p : ℕ) :
    F.heightIdeal p 2 = ⊤ ↔ G.heightIdeal p 2 = ⊤ := by
  rw [e.heightIdeal_eq p 2]

/-- In prime characteristic `p`, any formal group homomorphism `f : F → G` between commutative
formal group laws satisfies `v₁(G, p) * u ^ p = u * v₁(F, p)` for `u = [X ^ 1] f(X)`. -/
theorem FormalGroupHom.hasseInvariant_mul_coeff_one_pow {p : ℕ} [Fact p.Prime] [CharP R p]
    [F.IsComm] [G.IsComm] (f : FormalGroupHom F G) :
    G.hasseInvariant p * (PowerSeries.coeff 1 f.toPowerSeries) ^ p =
      PowerSeries.coeff 1 f.toPowerSeries * F.hasseInvariant p := by
  have h := f.hasseInvariant_mul_coeff_one_pow_sub_mem_span (Fact.out : p.Prime)
  rw [CharP.cast_eq_zero R p, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot, sub_eq_zero] at h
  exact h

/-- Over a commutative ring `R` of prime characteristic `p`, any isomorphism `e : F ≃ G` between
commutative formal group laws preserves and reflects `p`-ordinariness. -/
theorem FormalGroupIso.isOrdinary_iff {p : ℕ} [Fact p.Prime] [CharP R p]
    [F.IsComm] [G.IsComm] (e : FormalGroupIso F G) :
    F.IsOrdinary p ↔ G.IsOrdinary p := by
  rw [F.isOrdinary_iff_heightIdeal_two_eq_top, G.isOrdinary_iff_heightIdeal_two_eq_top,
    e.heightIdeal_eq p 2]

end OrdinarinessCongruence

end TauCeti
