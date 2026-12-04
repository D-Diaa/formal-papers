module

public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.AlgebraicGeometry.Positivity.Volume
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
public import PaperLib.NumberTheory.FaltingsMordell.CallSilverman
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate

import PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyDegree
import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FrobeniusPeriodicBundle
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

/-!
# Frobenius Action on the Picard Group, Ample-Pullback Finiteness, and Polarized Endomorphisms

On a scheme `X`, an endomorphism `f : X ⟶ X` is **$q$-polarized** with respect to a Picard
line-bundle class `a ∈ Pic(X)` (`Scheme.Hom.IsPolarized f a q`) if `a` is ample, `1 ≤ q`, and
`LineBundleClass.pullback f a = a ^ q`, and **strictly $q$-polarized**
(`Scheme.Hom.IsStrictlyPolarized f a q`) if `2 ≤ q`. This module develops the universal action of
absolute and finite-field Frobenius endomorphisms on `Pic(X)`, proves that proper morphisms pulling
back a line bundle to an ample line bundle are finite, and establishes the rigidity, dynamical
torsion-freeness, Call–Silverman canonical heights, Northcott preperiodic finiteness, and explicit
$\mathbb{P}^1_K$ realizations of polarized endomorphisms:

* **Polarization predicates & iteration**: `Scheme.Hom.IsPolarized` and
  `Scheme.Hom.IsStrictlyPolarized`, closed under composition and powers in `End X`.
* **Frobenius action on `Pic(X)`**: `F_X^*(a) = a ^ p`, `(F_X^{[n]})^*(a) = a ^ (p ^ n)`, and
  `F_{X, q}^*(a) = a ^ Nat.card k` on any characteristic-`p` scheme `X`, making `F_X` and `F_{X, q}`
  strictly polarized with respect to every ample class.
* **Ample-pullback finiteness & surjectivity**: proper quasi-affine morphisms over affine bases are
  affine and finite; proper morphisms pulling back a class to an ample class are finite; proper
  polarized endomorphisms are finite, and surjective on proper integral schemes over a field.
* **Infinite-order dynamics, volume obstruction & Northcott finiteness**: exponent uniqueness,
  iterate injectivity, and non-invertibility under `IsBig`; Call–Silverman canonical heights and
  finiteness of `Dynamics.singlePreperiodicSet` on `L`-rational points; and `ℙ¹_K` witnesses.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.IsPolarized`, `AlgebraicGeometry.Scheme.Hom.IsStrictlyPolarized`
* `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_qPowerFrobenius`,
  `AlgebraicGeometry.Scheme.isStrictlyPolarized_frobenius`,
  `AlgebraicGeometry.Scheme.isStrictlyPolarized_qPowerFrobenius` (building on
  `PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius` and
  `PaperLib.AlgebraicGeometry.LineBundleClass.pullback_iterateFrobenius` from
  `PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FrobeniusPeriodicBundle`)
* `AlgebraicGeometry.isAffine_and_isFinite_of_isProper_of_isQuasiAffine`,
  `AlgebraicGeometry.isFinite_of_isProper_of_isAmple_pullback`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isAmple_pullback_iff_isFinite`,
  `AlgebraicGeometry.Scheme.Hom.IsPolarized.isFinite_and_surjective_of_isProper_over_field`
* `TauCeti.AlgebraicGeometry.LineBundleClass.ennrealVolume_eq_zero_of_isOfFinOrder`,
  `AlgebraicGeometry.Scheme.Hom.IsStrictlyPolarized.not_isIso_pow_end_of_isBig`,
  `AlgebraicGeometry.Scheme.Hom.IsStrictlyPolarized.preperiodic_eq_and_finite_of_northcott`
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Filter
open scoped ENNReal NNReal Topology
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.LineBundleClass

universe u

/-! ### 1. Polarized and strictly polarized endomorphisms of schemes -/

namespace AlgebraicGeometry.Scheme.Hom

section Definitions

variable {X : Scheme.{u}}

/-- An endomorphism `f : X ⟶ X` of a scheme `X` is **$q$-polarized** with respect to a Picard
line-bundle class `a : LineBundleClass X` (`q : ℕ`) if `a` is ample on `X`, `1 ≤ q`, and
`LineBundleClass.pullback f a = a ^ q` in `LineBundleClass X`. -/
def IsPolarized (f : X ⟶ X) (a : LineBundleClass X) (q : ℕ) : Prop :=
  a.IsAmple ∧ 1 ≤ q ∧ LineBundleClass.pullback f a = a ^ q

/-- Explicit unfolding equation for `Scheme.Hom.IsPolarized`. -/
theorem isPolarized_def (f : X ⟶ X) (a : LineBundleClass X) (q : ℕ) :
    f.IsPolarized a q = (a.IsAmple ∧ 1 ≤ q ∧ LineBundleClass.pullback f a = a ^ q) := by rfl

/-- Conjunction characterization of `Scheme.Hom.IsPolarized`. -/
@[grind =]
theorem isPolarized_iff {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ} :
    f.IsPolarized a q ↔ a.IsAmple ∧ 1 ≤ q ∧ LineBundleClass.pullback f a = a ^ q := Iff.rfl

/-- Ampleness projection from `Scheme.Hom.IsPolarized`. -/
theorem IsPolarized.isAmple {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsPolarized a q) : a.IsAmple := hf.1
/-- Degree bound `1 ≤ q` from `Scheme.Hom.IsPolarized`. -/
theorem IsPolarized.one_le {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsPolarized a q) : 1 ≤ q := hf.2.1
/-- Positivity `0 < q` from `Scheme.Hom.IsPolarized`. -/
theorem IsPolarized.pos {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsPolarized a q) : 0 < q := hf.one_le
/-- Pullback identity `LineBundleClass.pullback f a = a ^ q` from `Scheme.Hom.IsPolarized`. -/
theorem IsPolarized.pullback_eq {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsPolarized a q) : LineBundleClass.pullback f a = a ^ q := hf.2.2

/-- The identity endomorphism `𝟙 X` is `1`-polarized with respect to every ample line-bundle class
`a` on `X`. -/
theorem IsPolarized.id_of_isAmple {a : LineBundleClass X} (ha : a.IsAmple) :
    IsPolarized (𝟙 X) a 1 :=
  ⟨ha, le_rfl, (LineBundleClass.pullback_id a).trans (pow_one a).symm⟩

/-- Composition of polarized endomorphisms with respect to the same ample class multiplies their
polarization degrees: if `f` is `q₁`-polarized and `g` is `q₂`-polarized with respect to `a`, then
`f ≫ g` is `(q₂ * q₁)`-polarized with respect to `a`. -/
theorem IsPolarized.comp {f g : X ⟶ X} {a : LineBundleClass X} {q₁ q₂ : ℕ}
    (hf : f.IsPolarized a q₁) (hg : g.IsPolarized a q₂) :
    IsPolarized (f ≫ g) a (q₂ * q₁) := by
  refine ⟨hf.isAmple, Nat.mul_pos hg.pos hf.pos, ?_⟩
  rw [← LineBundleClass.pullback_comp, hg.pullback_eq, ← LineBundleClass.pullbackHom_apply,
    map_pow, LineBundleClass.pullbackHom_apply, hf.pullback_eq, ← pow_mul, mul_comm]

/-- An endomorphism `f : X ⟶ X` of a scheme `X` is **strictly $q$-polarized** with respect to a
Picard line-bundle class `a : LineBundleClass X` (`q : ℕ`) if `a` is ample on `X`, `2 ≤ q`, and
`LineBundleClass.pullback f a = a ^ q` in `LineBundleClass X`. -/
def IsStrictlyPolarized (f : X ⟶ X) (a : LineBundleClass X) (q : ℕ) : Prop :=
  a.IsAmple ∧ 2 ≤ q ∧ LineBundleClass.pullback f a = a ^ q

/-- Explicit unfolding equation for `Scheme.Hom.IsStrictlyPolarized`. -/
theorem isStrictlyPolarized_def (f : X ⟶ X) (a : LineBundleClass X) (q : ℕ) :
    f.IsStrictlyPolarized a q =
      (a.IsAmple ∧ 2 ≤ q ∧ LineBundleClass.pullback f a = a ^ q) := by rfl

/-- Conjunction characterization of `Scheme.Hom.IsStrictlyPolarized`. -/
@[grind =]
theorem isStrictlyPolarized_iff {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ} :
    f.IsStrictlyPolarized a q ↔
      a.IsAmple ∧ 2 ≤ q ∧ LineBundleClass.pullback f a = a ^ q := Iff.rfl

/-- An endomorphism is strictly `q`-polarized with respect to `a` if and only if it is
`q`-polarized with respect to `a` and `2 ≤ q`. -/
theorem isStrictlyPolarized_iff_isPolarized_and_two_le {f : X ⟶ X} {a : LineBundleClass X}
    {q : ℕ} : f.IsStrictlyPolarized a q ↔ f.IsPolarized a q ∧ 2 ≤ q := by
  rw [isStrictlyPolarized_iff, isPolarized_iff]
  exact ⟨fun ⟨ha, hq, hp⟩ ↦ ⟨⟨ha, by omega, hp⟩, hq⟩,
    fun ⟨⟨ha, _, hp⟩, hq⟩ ↦ ⟨ha, hq, hp⟩⟩

/-- Ampleness projection from `Scheme.Hom.IsStrictlyPolarized`. -/
theorem IsStrictlyPolarized.isAmple {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsStrictlyPolarized a q) : a.IsAmple := hf.1
/-- Degree bound `2 ≤ q` from `Scheme.Hom.IsStrictlyPolarized`. -/
theorem IsStrictlyPolarized.two_le {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsStrictlyPolarized a q) : 2 ≤ q := hf.2.1
/-- Strict inequality `1 < q` from `Scheme.Hom.IsStrictlyPolarized`. -/
theorem IsStrictlyPolarized.one_lt {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsStrictlyPolarized a q) : 1 < q := hf.two_le
/-- Pullback equation `LineBundleClass.pullback f a = a ^ q` from `IsStrictlyPolarized`. -/
theorem IsStrictlyPolarized.pullback_eq {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsStrictlyPolarized a q) : LineBundleClass.pullback f a = a ^ q := hf.2.2

/-- Every strictly `q`-polarized endomorphism is `q`-polarized. -/
theorem IsStrictlyPolarized.isPolarized {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsStrictlyPolarized a q) : f.IsPolarized a q :=
  (isStrictlyPolarized_iff_isPolarized_and_two_le.mp hf).1

/-- For every `n : ℕ`, the `n`-th iterate `((End.of f) ^ n).asHom` of an endomorphism satisfying
`LineBundleClass.pullback f a = a ^ q` pulls `a` back to `a ^ (q ^ n)`. -/
theorem pullback_pow_end_of_pullback_eq {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hpull : LineBundleClass.pullback f a = a ^ q) (n : ℕ) :
    LineBundleClass.pullback ((End.of f ^ n).asHom) a = a ^ (q ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one, End.one_asHom, LineBundleClass.pullback_id]
  | succ m ih =>
    rw [pow_succ', End.mul_asHom]
    change LineBundleClass.pullback (((End.of f) ^ m).asHom ≫ f) a = a ^ (q ^ (m + 1))
    rw [← LineBundleClass.pullback_comp, hpull, ← LineBundleClass.pullbackHom_apply, map_pow,
      LineBundleClass.pullbackHom_apply, ih, ← pow_mul, ← pow_succ]

/-- For every `n : ℕ`, the `n`-th iterate `((End.of f) ^ n).asHom` of a `q`-polarized endomorphism
pulls `a` back to `a ^ (q ^ n)`. -/
theorem IsPolarized.pullback_pow_end {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsPolarized a q) (n : ℕ) :
    LineBundleClass.pullback ((End.of f ^ n).asHom) a = a ^ (q ^ n) :=
  pullback_pow_end_of_pullback_eq hf.pullback_eq n

/-- For every `n : ℕ`, the `n`-th iterate `((End.of f) ^ n).asHom` of a `q`-polarized endomorphism
is `(q ^ n)`-polarized with respect to `a`. -/
theorem IsPolarized.pow_end {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsPolarized a q) (n : ℕ) :
    ((End.of f ^ n).asHom).IsPolarized a (q ^ n) :=
  ⟨hf.isAmple, Nat.one_le_pow n q hf.pos, hf.pullback_pow_end n⟩

/-- For every positive `n ≥ 1`, the `n`-th iterate `((End.of f) ^ n).asHom` of a strictly
`q`-polarized endomorphism is strictly `(q ^ n)`-polarized with respect to `a`. -/
theorem IsStrictlyPolarized.pow_end {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsStrictlyPolarized a q) {n : ℕ} (hn : 1 ≤ n) :
    ((End.of f ^ n).asHom).IsStrictlyPolarized a (q ^ n) :=
  isStrictlyPolarized_iff_isPolarized_and_two_le.mpr
    ⟨hf.isPolarized.pow_end n, le_trans hf.two_le (Nat.le_self_pow (by omega) q)⟩

end Definitions

end AlgebraicGeometry.Scheme.Hom

/-! ### 2. Universal action of absolute and finite-field Frobenius on `Pic(X)` -/

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

section Frobenius

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]

/-- Over any field `k` of prime characteristic `p` with `Nat.card k = p ^ r`, pulling a
line-bundle class `a : LineBundleClass X` on a `k`-scheme `π : X ⟶ Spec (.of k)` back along
`X.qPowerFrobenius k π r hr` yields `a ^ Nat.card k`. -/
@[simp, grind =]
theorem pullback_qPowerFrobenius (k : Type u) [Field k] [CharP k p]
    (π : X ⟶ Spec (.of k)) (r : ℕ) (hr : Nat.card k = p ^ r) (a : LineBundleClass X) :
    pullback (X.qPowerFrobenius k π r hr) a = a ^ Nat.card k := by
  rw [Scheme.qPowerFrobenius_eq_iterated,
    PaperLib.AlgebraicGeometry.LineBundleClass.pullback_iterateFrobenius, hr]

end Frobenius

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace AlgebraicGeometry.Scheme

section FrobeniusPolarized

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]

/-- Whenever `a ∈ Pic(X)` is ample on a scheme `X` in which a prime `p` vanishes globally, the
absolute Frobenius `X.frobenius p hX` is strictly `p`-polarized with respect to `a`. -/
theorem isStrictlyPolarized_frobenius (hX : (p : Γ(X, ⊤)) = 0) {a : LineBundleClass X}
    (ha : a.IsAmple) :
    (X.frobenius p hX).IsStrictlyPolarized a p :=
  ⟨ha, (Fact.out : p.Prime).two_le,
    PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius hX a⟩

/-- Over a finite field `k` of characteristic `p` and cardinality `Nat.card k = p ^ r`, for any
`k`-scheme `π : X ⟶ Spec (.of k)` and any ample class `a ∈ Pic(X)`, the finite-field Frobenius
`X.qPowerFrobenius k π r hr` is strictly `Nat.card k`-polarized with respect to `a`. -/
theorem isStrictlyPolarized_qPowerFrobenius (k : Type u) [Field k] [Finite k] [CharP k p]
    (π : X ⟶ Spec (.of k)) (r : ℕ) (hr : Nat.card k = p ^ r) {a : LineBundleClass X}
    (ha : a.IsAmple) :
    (X.qPowerFrobenius k π r hr).IsStrictlyPolarized a (Nat.card k) := by
  let _ : Fintype k := Fintype.ofFinite k
  exact ⟨ha, Nat.card_eq_fintype_card.trans_ge Fintype.one_lt_card,
    LineBundleClass.pullback_qPowerFrobenius k π r hr a⟩

end FrobeniusPolarized

end AlgebraicGeometry.Scheme

/-! ### 3. Proper morphisms with ample pullback are finite, and surjectivity on integral schemes -/

namespace AlgebraicGeometry

section AmplePullbackFinite

/-- **Proper quasi-affine morphisms to affine schemes are affine and finite.** If `f : X ⟶ Y` is a
proper morphism into an affine scheme `Y` and `X` is quasi-affine, then `X` is affine and `f` is a
finite morphism. -/
theorem isAffine_and_isFinite_of_isProper_of_isQuasiAffine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [IsAffine Y] [X.IsQuasiAffine] : IsAffine X ∧ IsFinite f := by
  have hfac : X.toSpecΓ ≫ (Spec.map f.appTop ≫ Y.isoSpec.inv) = f := by
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality f, Category.assoc,
      Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
  have hprop_comp : IsProper (X.toSpecΓ ≫ (Spec.map f.appTop ≫ Y.isoSpec.inv)) := by rwa [hfac]
  have hprop_η : IsProper X.toSpecΓ :=
    IsProper.of_comp X.toSpecΓ (Spec.map f.appTop ≫ Y.isoSpec.inv)
  have hdom : IsDominant X.toSpecΓ := inferInstance
  have hrange : Set.range X.toSpecΓ = Set.univ :=
    X.toSpecΓ.isClosedMap.isClosed_range.closure_eq ▸ hdom.denseRange.closure_eq
  have hopens : X.toSpecΓ.opensRange = ⊤ := Opens.ext hrange
  have hAff : IsAffine X := ⟨isIso_of_isOpenImmersion_of_opensRange_eq_top X.toSpecΓ hopens⟩
  exact ⟨hAff, IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩⟩

/-- **Stacks Project Tag 0B5V: a proper morphism pulling a line bundle back to an ample line bundle
is finite.** If `f : X ⟶ Y` is a proper morphism of schemes and there exists `a : LineBundleClass Y`
such that `(LineBundleClass.pullback f a).IsAmple`, then `IsFinite f`. -/
theorem isFinite_of_isProper_of_isAmple_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {a : LineBundleClass Y} (ha : (LineBundleClass.pullback f a).IsAmple) : IsFinite f := by
  suffices IsAffineHom f from IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, this⟩
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  refine isAffineHom_of_forall_exists_isAffineOpen f fun y ↦ ?_
  obtain ⟨W, t, hyW⟩ := @Scheme.Modules.exists_mem_trivialization Y L.obj L.property y
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyW W.isOpen
  have htrivW : LineBundleClass.pullback W.ι (LineBundleClass.mk L) = 1 := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
    exact ⟨((Scheme.Modules.restrictFunctorIsoPullback W.ι).app L.obj).symm ≪≫
      (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t).symm⟩
  have htrivV : LineBundleClass.pullback (Scheme.Opens.ι V) (LineBundleClass.mk L) = 1 := by
    rw [← Y.homOfLE_ι hVW, ← LineBundleClass.pullback_comp, htrivW, LineBundleClass.pullback_one]
  have : IsAffine (V : Scheme) := hV
  have : CompactSpace (f ⁻¹ᵁ V : Scheme) := QuasiCompact.compactSpace_of_compactSpace (f ∣_ V)
  have hamp1 : (1 : LineBundleClass (f ⁻¹ᵁ V : Scheme)).IsAmple := by
    have h1 : LineBundleClass.pullback (f ⁻¹ᵁ V).ι
        (LineBundleClass.pullback f (LineBundleClass.mk L)) = 1 := by
      rw [LineBundleClass.pullback_comp, ← morphismRestrict_ι f V, ← LineBundleClass.pullback_comp,
        htrivV, LineBundleClass.pullback_one]
    exact h1 ▸ ha.pullback_of_isOpenImmersion (f ⁻¹ᵁ V).ι
  have : (f ⁻¹ᵁ V : Scheme).IsQuasiAffine := LineBundleClass.isAmple_one_iff.mp hamp1
  exact ⟨V, hyV, hV, PaperLib.AlgebraicGeometry.isAffine_of_isProper_of_isQuasiAffine (f ∣_ V)⟩

end AmplePullbackFinite

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

/-- **Ample-pullback characterization of finiteness for proper morphisms.** For a proper morphism
`f : X ⟶ Y` and an ample line-bundle class `a : LineBundleClass Y`, the pullback
`LineBundleClass.pullback f a` is ample on `X` if and only if `f` is a finite morphism. -/
theorem IsAmple.isAmple_pullback_iff_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {a : LineBundleClass Y} (ha : a.IsAmple) :
    (pullback f a).IsAmple ↔ IsFinite f :=
  ⟨isFinite_of_isProper_of_isAmple_pullback f, fun _ ↦ ha.pullback_of_isFinite f⟩

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace AlgebraicGeometry.Scheme.Hom

section InfiniteOrderDynamics

variable {X : Scheme.{u}} {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}

private lemma pow_eq_pow_inj_of_not_isOfFinOrder (ha : ¬ IsOfFinOrder a) {m n : ℕ}
    (hmn : a ^ m = a ^ n) : m = n := by
  by_contra hne
  have hfin {u v : ℕ} (huv : u < v) (heq : a ^ u = a ^ v) : IsOfFinOrder a :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨v - u, Nat.sub_pos_of_lt huv,
      mul_right_cancel (b := a ^ u) (by rw [← pow_add, Nat.sub_add_cancel huv.le, one_mul, heq])⟩
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ ha (hfin h hmn)) (fun h ↦ ha (hfin h hmn.symm))

/-- If `a` has infinite multiplicative order in `LineBundleClass X` (`¬ IsOfFinOrder a`), then the
polarization degree `q` is uniquely determined by `(f, a)`. -/
theorem IsPolarized.eq_of_isPolarized_of_not_isOfFinOrder (hf : f.IsPolarized a q)
    (ha : ¬ IsOfFinOrder a) {q' : ℕ} (hf' : f.IsPolarized a q') : q' = q :=
  pow_eq_pow_inj_of_not_isOfFinOrder ha (hf'.pullback_eq.symm.trans hf.pullback_eq)

/-- Uniqueness of the polarization degree for a strictly polarized endomorphism when
`¬ IsOfFinOrder a`. -/
theorem IsStrictlyPolarized.eq_of_isPolarized_of_not_isOfFinOrder
    (hf : f.IsStrictlyPolarized a q) (ha : ¬ IsOfFinOrder a) {q' : ℕ}
    (hf' : f.IsPolarized a q') : q' = q :=
  hf.isPolarized.eq_of_isPolarized_of_not_isOfFinOrder ha hf'

/-- If `f` is strictly `q`-polarized (`q ≥ 2`) with respect to `a` and `¬ IsOfFinOrder a`, then the
iteration map `n ↦ (End.of f) ^ n` into `End X` is injective. -/
theorem IsStrictlyPolarized.pow_end_injective_of_not_isOfFinOrder
    (hf : f.IsStrictlyPolarized a q) (ha : ¬ IsOfFinOrder a) :
    Function.Injective (fun n : ℕ ↦ (End.of f) ^ n) := by
  intro m n hmn
  have hpull : LineBundleClass.pullback ((End.of f ^ m).asHom) a =
      LineBundleClass.pullback ((End.of f ^ n).asHom) a :=
    congrArg (fun g : End X ↦ LineBundleClass.pullback g.asHom a) hmn
  rw [hf.isPolarized.pullback_pow_end m, hf.isPolarized.pullback_pow_end n] at hpull
  exact Nat.pow_right_injective hf.two_le (pow_eq_pow_inj_of_not_isOfFinOrder ha hpull)

/-- If `f` is strictly `q`-polarized (`q ≥ 2`) with respect to `a` and `¬ IsOfFinOrder a`, then the
morphism-valued iteration map `n ↦ ((End.of f) ^ n).asHom` is injective. -/
theorem IsStrictlyPolarized.pow_end_asHom_injective_of_not_isOfFinOrder
    (hf : f.IsStrictlyPolarized a q) (ha : ¬ IsOfFinOrder a) :
    Function.Injective (fun n : ℕ ↦ ((End.of f) ^ n).asHom) :=
  fun _ _ h ↦ hf.pow_end_injective_of_not_isOfFinOrder ha (End.ext h)

/-- No positive iterate `f^{[n]}` (`n ≥ 1`) of a strictly `q`-polarized endomorphism with respect
to an infinite-order class `a` is idempotent (`f^{[2 n]} ≠ f^{[n]}`). -/
theorem IsStrictlyPolarized.pow_two_mul_ne_of_not_isOfFinOrder
    (hf : f.IsStrictlyPolarized a q) (ha : ¬ IsOfFinOrder a) {n : ℕ} (hn : 1 ≤ n) :
    ((End.of f ^ (2 * n)).asHom) ≠ ((End.of f ^ n).asHom) :=
  fun h ↦ by have := hf.pow_end_asHom_injective_of_not_isOfFinOrder ha h; omega

/-- No positive iterate `f^{[n]}` (`n ≥ 1`) of a strictly `q`-polarized endomorphism with respect
to an infinite-order class `a` has finite order in `End X` (`f^{[n * m]} ≠ 𝟙 X` for `m ≥ 1`). -/
theorem IsStrictlyPolarized.pow_mul_ne_id_of_not_isOfFinOrder
    (hf : f.IsStrictlyPolarized a q) (ha : ¬ IsOfFinOrder a) {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) :
    ((End.of f ^ (n * m)).asHom) ≠ 𝟙 X :=
  fun h ↦ by
    have h0 : ((End.of f ^ 0).asHom) = 𝟙 X := by rw [pow_zero, End.one_asHom]
    have := hf.pow_end_asHom_injective_of_not_isOfFinOrder ha (h.trans h0.symm)
    have := Nat.mul_pos hn hm; omega

/-- If `f` is `q`-polarized with respect to `a` and `a` has no `(q ^ n)`-th root in
`LineBundleClass X`, then the iterate `((End.of f) ^ n).asHom` is not an isomorphism of schemes. -/
theorem IsPolarized.not_isIso_pow_end_of_forall_pow_ne (hf : f.IsPolarized a q) {n : ℕ}
    (hroot : ∀ b : LineBundleClass X, b ^ (q ^ n) ≠ a) :
    ¬ IsIso ((End.of f ^ n).asHom) := by
  intro hIso
  let e : X ≅ X := asIso ((End.of f ^ n).asHom)
  refine hroot (LineBundleClass.pullback e.inv a) ?_
  rw [← LineBundleClass.pullbackHom_apply, ← map_pow, LineBundleClass.pullbackHom_apply,
    ← hf.pullback_pow_end n, LineBundleClass.pullback_comp]
  change LineBundleClass.pullback (e.inv ≫ e.hom) a = a
  rw [e.inv_hom_id, LineBundleClass.pullback_id]

/-- Specialization of `IsPolarized.not_isIso_pow_end_of_forall_pow_ne` to strictly `q`-polarized
endomorphisms. -/
theorem IsStrictlyPolarized.not_isIso_pow_end_of_forall_pow_ne
    (hf : f.IsStrictlyPolarized a q) {n : ℕ}
    (hroot : ∀ b : LineBundleClass X, b ^ (q ^ n) ≠ a) :
    ¬ IsIso ((End.of f ^ n).asHom) :=
  hf.isPolarized.not_isIso_pow_end_of_forall_pow_ne hroot

end InfiniteOrderDynamics

section PolarizedRigidity

private lemma surjective_of_isFinite_of_irreducibleSpace {X : Scheme.{u}} [IrreducibleSpace X]
    (hdim : topologicalKrullDim X ≠ ⊤) (f : X ⟶ X) [IsFinite f] :
    Function.Surjective f := by
  have hf_fin : IsFinite f.toImage := by
    have : IsFinite (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
    exact IsFinite.of_comp f.toImage f.imageι
  have hf_surj : Function.Surjective f.toImage := by
    rw [← Set.range_eq_univ]
    exact f.toImage.isClosedMap.isClosed_range.closure_eq ▸ f.toImage.denseRange.closure_eq
  have : Surjective f.toImage := ⟨hf_surj⟩
  have hdim_eq : topologicalKrullDim f.image = topologicalKrullDim X := by
    let 𝒰 := f.image.affineCover
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_iSup_openCover 𝒰,
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_iSup_openCover (𝒰.pullback₁ f.toImage)]
    refine iSup_congr fun i ↦ ?_
    let U : Scheme.{u} := 𝒰.X i
    let V : Scheme.{u} := (𝒰.pullback₁ f.toImage).X i
    let p : V ⟶ U := Limits.pullback.snd f.toImage (𝒰.f i)
    have : IsAffine U := inferInstanceAs (IsAffine (Spec _))
    have : IsIntegralHom p :=
      inferInstanceAs (IsIntegralHom (Limits.pullback.snd f.toImage (𝒰.f i)))
    have : IsAffine V := isAffine_of_isAffineHom p
    have hp_surj : Surjective p :=
      inferInstanceAs (Surjective (Limits.pullback.snd f.toImage (𝒰.f i)))
    have hdimU : topologicalKrullDim U = ringKrullDim Γ(U, ⊤) :=
      U.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
    have hdimV : topologicalKrullDim V = ringKrullDim Γ(V, ⊤) :=
      V.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
    rw [hdimU, hdimV]
    let _ : Algebra Γ(U, ⊤) Γ(V, ⊤) := p.appTop.hom.toAlgebra
    have : Algebra.IsIntegral Γ(U, ⊤) Γ(V, ⊤) :=
      Algebra.isIntegral_def.mpr (p.isIntegral_app ⊤ (isAffineOpen_top U))
    have hcomap : Function.Surjective (PrimeSpectrum.comap (algebraMap Γ(U, ⊤) Γ(V, ⊤))) := by
      have hfac : p = V.toSpecΓ ≫ Spec.map p.appTop ≫ U.isoSpec.inv := by
        rw [← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
      intro q
      obtain ⟨x, hx⟩ := hp_surj.surj (U.isoSpec.inv q)
      refine ⟨V.toSpecΓ x, ?_⟩
      apply U.isoSpec.inv.homeomorph.injective
      change (V.toSpecΓ ≫ Spec.map p.appTop ≫ U.isoSpec.inv) x = _
      rwa [← hfac]
    exact le_antisymm (TauCeti.ringKrullDim_le_of_hasGoingUp_of_surjective hcomap)
      TauCeti.ringKrullDim_le_of_isIntegral
  have hdense : DenseRange f.imageι := by
    by_contra hnd
    exact absurd hdim_eq (f.imageι.isEmbedding.isInducing.topologicalKrullDim_lt hnd hdim).ne
  have hrange_eq : Set.range f.imageι = Set.univ :=
    f.imageι.isClosedEmbedding.isClosed_range.closure_eq ▸ hdense.closure_eq
  rw [← Set.range_eq_univ, ← f.toImage_imageι, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, Set.range_eq_univ.mpr hf_surj, Set.image_univ, hrange_eq]

/-- **Every proper $q$-polarized endomorphism of a scheme is a finite morphism.** -/
theorem IsPolarized.isFinite_of_isProper {X : Scheme.{u}} {f : X ⟶ X} {a : LineBundleClass X}
    {q : ℕ} (hf : f.IsPolarized a q) [IsProper f] : IsFinite f :=
  isFinite_of_isProper_of_isAmple_pullback f (hf.pullback_eq.symm ▸ hf.isAmple.pow hf.pos)

/-- **Every $q$-polarized $S$-endomorphism of a proper $S$-scheme is a finite morphism.** -/
theorem IsPolarized.isFinite_of_comp_isProper {X S : Scheme.{u}} {π : X ⟶ S} [IsProper π]
    {f : X ⟶ X} (hπ : f ≫ π = π) {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsPolarized a q) : IsFinite f := by
  have : IsProper (f ≫ π) := by rwa [hπ]
  have : IsProper f := IsProper.of_comp f π
  exact hf.isFinite_of_isProper

/-- On any irreducible scheme `X` of finite Krull dimension (`topologicalKrullDim X ≠ ⊤`), every
proper `q`-polarized endomorphism `f : X ⟶ X` is finite and surjective. -/
theorem IsPolarized.isFinite_and_surjective_of_isProper {X : Scheme.{u}} [IrreducibleSpace X]
    (hdim : topologicalKrullDim X ≠ ⊤) {f : X ⟶ X} [IsProper f] {a : LineBundleClass X} {q : ℕ}
    (hf : f.IsPolarized a q) :
    IsFinite f ∧ Function.Surjective f := by
  have hfin : IsFinite f := hf.isFinite_of_isProper
  exact ⟨hfin, surjective_of_isFinite_of_irreducibleSpace hdim f⟩

/-- **Finiteness and surjectivity of polarized $k$-endomorphisms on proper integral $k$-schemes.**
If `k` is a field, `π : X ⟶ Spec (.of k)` is a proper morphism from an integral scheme `X` (whose
Krull dimension is automatically finite), `f ≫ π = π`, and `f : X ⟶ X` is `q`-polarized with
respect to `a`, then `f` is both finite and surjective (hence dominant). -/
theorem IsPolarized.isFinite_and_surjective_of_isProper_over_field {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] {π : X ⟶ Spec (.of k)} [IsProper π]
    {f : X ⟶ X} (hπ : f ≫ π = π) {a : LineBundleClass X} {q : ℕ} (hf : f.IsPolarized a q) :
    IsFinite f ∧ Function.Surjective f := by
  have hfin : IsFinite f := hf.isFinite_of_comp_isProper hπ
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  have hdim : topologicalKrullDim X ≠ ⊤ :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType π
  exact ⟨hfin, surjective_of_isFinite_of_irreducibleSpace hdim f⟩

end PolarizedRigidity

end AlgebraicGeometry.Scheme.Hom

/-! ### 4. Infinite-order dynamics, volume obstruction to invertibility, and Northcott heights -/

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

section VolumeTorsionFree

/-- **Every torsion class in $\mathrm{Pic}(X)$ has zero asymptotic volume in positive degrees.**
Over any field `k`, on any `k`-scheme `X` (without properness, integrality, or finiteness
hypotheses), if `1 ≤ d` and `a : LineBundleClass X` has finite multiplicative order
(`IsOfFinOrder a`), then `a.ennrealVolume k d = 0`. -/
theorem ennrealVolume_eq_zero_of_isOfFinOrder (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {d : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X} (hfin : IsOfFinOrder a) :
    ennrealVolume k d a = 0 := by
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let B : ℕ := (Finset.range m).sup fun r ↦ cohomologyFinrank k 0 (a ^ r)
  have hle_B (n : ℕ) : cohomologyFinrank k 0 (a ^ n) ≤ B := by
    have hrem : a ^ n = a ^ (n % m) := by
      conv_lhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, hpow, one_pow, one_mul]
    rw [hrem]
    exact Finset.le_sup (f := fun r ↦ cohomologyFinrank k 0 (a ^ r))
      (Finset.mem_range.mpr (Nat.mod_lt n hm))
  let g : ℕ → ℝ≥0 := fun n ↦ ((B * d.factorial : ℕ) : ℝ≥0) / ((n : ℝ≥0) ^ d)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (cohomologyFinrank k 0 (a ^ n) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((n : ℝ≥0∞) ^ d) ≤
        (g n : ℝ≥0∞) := by
    refine (eventually_ge_atTop 1).mono fun n hn1 ↦ ?_
    have hn0 : (n : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    have hnn : (cohomologyFinrank k 0 (a ^ n) : ℝ≥0) * (d.factorial : ℝ≥0) / ((n : ℝ≥0) ^ d) ≤
        g n := by
      dsimp only [g]; push_cast; gcongr; exact_mod_cast hle_B n
    simpa [ENNReal.coe_div hn0] using ENNReal.coe_le_coe.mpr hnn
  have htend : Filter.Tendsto g Filter.atTop (𝓝 (0 : ℝ≥0)) :=
    NNReal.tendsto_coe.mp (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_natCast_atTop_atTop))
  rw [ennrealVolume_def]
  exact nonpos_iff_eq_zero.mp ((Filter.limsup_le_limsup hev).trans_eq
    (by simpa using (ENNReal.tendsto_coe.mpr htend).limsup_eq))

/-- Any Picard class `a` on a `k`-scheme `X` with strictly positive extended degree-`d` volume
(`0 < ennrealVolume k d a`, `1 ≤ d`) has infinite multiplicative order in `LineBundleClass X`. -/
theorem not_isOfFinOrder_of_ennrealVolume_pos {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {d : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X}
    (hvol : 0 < ennrealVolume k d a) : ¬ IsOfFinOrder a :=
  fun hfin ↦ hvol.ne' (ennrealVolume_eq_zero_of_isOfFinOrder k hd hfin)

/-- Every big line-bundle class `IsBig k d a` (`1 ≤ d`) on a `k`-scheme `X` has infinite
multiplicative order in `LineBundleClass X`. -/
theorem IsBig.not_isOfFinOrder {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {d : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X} (ha : IsBig k d a) : ¬ IsOfFinOrder a :=
  not_isOfFinOrder_of_ennrealVolume_pos hd ha.ennrealVolume_pos

/-- Pulling back a line-bundle class along a `k`-automorphism (`IsIso f`) of a `k`-scheme `X`
preserves its sheaf cohomology dimension in every degree `q : ℕ`. -/
theorem cohomologyFinrank_pullback_endo_of_isIso (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (f : X ⟶ X) [IsIso f] [f.IsOver (Spec (.of k))] (q : ℕ)
    (a : LineBundleClass X) :
    cohomologyFinrank k q (pullback f a) = cohomologyFinrank k q a := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, cohomologyFinrank_mk, cohomologyFinrank_mk]
  let eIso := asIso f
  let E₁ : X.Modules ≌ X.Modules := CategoryTheory.Equivalence.mk
    (Scheme.Modules.pushforward f)
    (Scheme.Modules.pushforward eIso.inv)
    ((Scheme.Modules.pushforwardId X).symm ≪≫
      Scheme.Modules.pushforwardCongr eIso.hom_inv_id.symm ≪≫
      (Scheme.Modules.pushforwardComp f eIso.inv).symm)
    (Scheme.Modules.pushforwardComp eIso.inv f ≪≫
      Scheme.Modules.pushforwardCongr eIso.inv_hom_id ≪≫
      Scheme.Modules.pushforwardId X)
  let natIso : Scheme.Modules.pullback f ≅ Scheme.Modules.pushforward eIso.inv :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).leftAdjointUniq E₁.symm.toAdjunction
  have he_inv : eIso.inv ≫ (X ↘ Spec (.of k)) = X ↘ Spec (.of k) :=
    (Iso.inv_comp_eq eIso).mpr (HomIsOver.comp_over (f := f) (S := Spec (.of k))).symm
  have : eIso.inv.IsOver (Spec (.of k)) := ⟨he_inv⟩
  let eMod : ((InvertibleSheaf.pullback f).obj L).obj ≅
      (Scheme.Modules.pushforward eIso.inv).obj L.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj f L) ≪≫ natIso.app L.obj
  exact (Scheme.Modules.finrank_cohomology_congr k eMod q).trans
    (Scheme.Hom.finrank_cohomology_pushforward eIso.inv k L.obj q)

/-- Pulling back a line-bundle class along a `k`-automorphism (`IsIso f`) of a `k`-scheme `X`
preserves its extended asymptotic volume `ennrealVolume k d`. -/
theorem ennrealVolume_pullback_endo_of_isIso (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (f : X ⟶ X) [IsIso f] [f.IsOver (Spec (.of k))] (d : ℕ)
    (a : LineBundleClass X) :
    ennrealVolume k d (pullback f a) = ennrealVolume k d a := by
  rw [ennrealVolume_def, ennrealVolume_def]
  have hterm (m : ℕ) :
      cohomologyFinrank k 0 ((pullback f a) ^ m) = cohomologyFinrank k 0 (a ^ m) := by
    rw [← pullbackHom_apply, ← map_pow, pullbackHom_apply,
      cohomologyFinrank_pullback_endo_of_isIso k f 0 (a ^ m)]
  simp_rw [hterm]

end VolumeTorsionFree

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace AlgebraicGeometry.Scheme.Hom

section VolumeNonInvertibility

private lemma pow_end_comp_over {X S : Scheme.{u}} [X.Over S] (f : X ⟶ X) [f.IsOver S]
    (n : ℕ) : ((End.of f ^ n).asHom) ≫ (X ↘ S) = X ↘ S := by
  induction n with
  | zero => rw [pow_zero, End.one_asHom, Category.id_comp]
  | succ m ih =>
    rw [pow_succ', End.mul_asHom, Category.assoc, HomIsOver.comp_over (f := f) (S := S), ih]

/-- **Volume obstruction to invertibility of strictly polarized iterates.** Let `k` be a field, let
`X` be an integral `k`-scheme, let `1 ≤ d`, and let `f : X ⟶ X` be a `k`-endomorphism strictly
`q`-polarized (`2 ≤ q`) with respect to a class `a` satisfying `IsBig k d a` (i.e.
`0 < ennrealVolume k d a < ⊤` with finite `H⁰` of positive powers). Then for every `n ≥ 1`, the
iterate `((End.of f) ^ n).asHom` is not an isomorphism of schemes. -/
theorem IsStrictlyPolarized.not_isIso_pow_end_of_isBig {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {f : X ⟶ X} [f.IsOver (Spec (.of k))]
    {a : LineBundleClass X} {q d : ℕ} (hd : 1 ≤ d) (hf : f.IsStrictlyPolarized a q)
    (hbig : IsBig k d a) {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsIso ((End.of f ^ n).asHom) := by
  intro hIso
  let fn : X ⟶ X := (End.of f ^ n).asHom
  have : fn.IsOver (Spec (.of k)) := ⟨pow_end_comp_over f n⟩
  have hvol_pull : ennrealVolume k d (LineBundleClass.pullback fn a) = ennrealVolume k d a :=
    LineBundleClass.ennrealVolume_pullback_endo_of_isIso k fn d a
  obtain ⟨N, _, hgen⟩ := hf.isAmple.exists_forall_ge_isGloballyGenerated
    (InvertibleSheaf.trivial X)
  have hsec : ∃ N₀ : ℕ, ∀ m ≥ N₀, ∃ L : InvertibleSheaf X,
      LineBundleClass.mk L = a ^ m ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (a ^ m)
    obtain ⟨s, hxs, -⟩ := (hgen m hm L (by rw [LineBundleClass.mk_trivial, mul_one, hL])).2
      (genericPoint X)
    refine ⟨L, hL, s, fun hs0 ↦ ?_⟩
    rw [hs0, Scheme.Modules.nonvanishingLocus_zero] at hxs; exact hxs
  have hfin_ev : ∀ᶠ m : ℕ in Filter.atTop, FiniteCohomology k 0 (a ^ m) :=
    (eventually_ge_atTop 1).mono fun m hm ↦ hbig.hasBoundedSectionGrowth.finiteCohomology hm
  have hqn_pos : 0 < q ^ n := pow_pos (Nat.zero_lt_of_lt hf.one_lt) n
  have hvol_pow : ennrealVolume k d (a ^ (q ^ n)) =
      ((q ^ n : ℕ) : ℝ≥0∞) ^ d * ennrealVolume k d a :=
    ennrealVolume_pow k d a hqn_pos (Or.inr ⟨hfin_ev, hsec⟩)
  rw [hf.isPolarized.pullback_pow_end n] at hvol_pull
  have hv_eq : ((q ^ n : ℕ) : ℝ≥0∞) ^ d * ennrealVolume k d a = 1 * ennrealVolume k d a := by
    rw [one_mul, ← hvol_pow, hvol_pull]
  have hmul_eq : ((q ^ n : ℕ) : ℝ≥0∞) ^ d = 1 :=
    (ENNReal.mul_left_inj hbig.ennrealVolume_pos.ne'
      hbig.hasBoundedSectionGrowth.ennrealVolume_ne_top).mp hv_eq
  have hqn_ge2 : 2 ≤ q ^ n := le_trans hf.two_le (Nat.le_self_pow (by omega) q)
  have hpow_gt1 : 1 < (q ^ n) ^ d := one_lt_pow₀ (by omega : 1 < q ^ n) (by omega : d ≠ 0)
  have hnat_eq : (q ^ n) ^ d = 1 := by exact_mod_cast hmul_eq
  omega

end VolumeNonInvertibility

section DynamicalHeightsAndNorthcott

variable {k : Type u} [CommRing k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)}
  {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
  {L : Type u} [Field L] [Algebra k L]

/-- Any Weil height `h : π.RationalPoint L → ℝ` satisfying
`|h (RationalPoint.map hπ P) - q * h P| ≤ C` on `L`-rational points of a `k`-scheme `X` equipped
with a strictly `q`-polarized `k`-endomorphism `f` (`f ≫ π = π`) is a `(f_L, q)`-quasi-scaling
height in the sense of `Height.IsQuasiScalingHeight`. -/
theorem IsStrictlyPolarized.isQuasiScalingHeight_rationalPointMap (hf : f.IsStrictlyPolarized a q)
    (hπ : f ≫ π = π) {h : π.RationalPoint L → ℝ} {C : ℝ}
    (hC : ∀ P : π.RationalPoint L, |h (RationalPoint.map hπ P) - (q : ℝ) * h P| ≤ C) :
    Height.IsQuasiScalingHeight (RationalPoint.map hπ (L := L)) (q : ℝ) h :=
  (Height.isQuasiScalingHeight_iff _ _ _).mpr ⟨by exact_mod_cast hf.one_lt, C, hC⟩

/-- Exact `q`-scaling `ĥ_f(f_L(P)) = q * ĥ_f(P)` of the Call–Silverman dynamical canonical height
on `L`-rational points under a strictly `q`-polarized `k`-endomorphism. -/
theorem IsStrictlyPolarized.dynamicalHeight_rationalPointMap_apply
    (hf : f.IsStrictlyPolarized a q) (hπ : f ≫ π = π) {h : π.RationalPoint L → ℝ} {C : ℝ}
    (hC : ∀ P : π.RationalPoint L, |h (RationalPoint.map hπ P) - (q : ℝ) * h P| ≤ C)
    (P : π.RationalPoint L) :
    Height.dynamicalHeight (RationalPoint.map hπ (L := L)) (q : ℝ) h (RationalPoint.map hπ P) =
      (q : ℝ) * Height.dynamicalHeight (RationalPoint.map hπ (L := L)) (q : ℝ) h P :=
  Height.dynamicalHeight_apply_map (hf.isQuasiScalingHeight_rationalPointMap hπ hC) P

/-- Explicit bounded-difference estimate `|ĥ_f(P) - h(P)| ≤ C / (q - 1)` between the
Call–Silverman dynamical canonical height and the base height `h` on `L`-rational points. -/
theorem IsStrictlyPolarized.abs_dynamicalHeight_rationalPointMap_sub_le
    (hf : f.IsStrictlyPolarized a q) (hπ : f ≫ π = π) {h : π.RationalPoint L → ℝ} {C : ℝ}
    (hC : ∀ P : π.RationalPoint L, |h (RationalPoint.map hπ P) - (q : ℝ) * h P| ≤ C)
    (P : π.RationalPoint L) :
    |Height.dynamicalHeight (RationalPoint.map hπ (L := L)) (q : ℝ) h P - h P| ≤
      C / ((q : ℝ) - 1) :=
  Height.abs_dynamicalHeight_sub_le (by exact_mod_cast hf.one_lt) hC P

/-- Every preperiodic `L`-rational point `P ∈ Dynamics.singlePreperiodicSet (RationalPoint.map hπ)`
under a strictly `q`-polarized `k`-endomorphism has Call–Silverman canonical height `0`. -/
theorem IsStrictlyPolarized.dynamicalHeight_eq_zero_of_mem_preperiodic
    (hf : f.IsStrictlyPolarized a q) (hπ : f ≫ π = π) {h : π.RationalPoint L → ℝ} {C : ℝ}
    (hC : ∀ P : π.RationalPoint L, |h (RationalPoint.map hπ P) - (q : ℝ) * h P| ≤ C)
    {P : π.RationalPoint L}
    (hP : P ∈ Dynamics.singlePreperiodicSet (RationalPoint.map hπ (L := L))) :
    Height.dynamicalHeight (RationalPoint.map hπ (L := L)) (q : ℝ) h P = 0 := by
  obtain ⟨m, n, hmn, heq⟩ := Dynamics.mem_singlePreperiodicSet_iff _ P |>.mp hP
  exact Height.dynamicalHeight_eq_zero_of_iterate_eq
    (hf.isQuasiScalingHeight_rationalPointMap hπ hC) hmn heq

/-- **Northcott characterization and finiteness of preperiodic $L$-rational points.** When `h`
satisfies `[Northcott h]` and quasi-scales with factor `q ≥ 2` along a strictly `q`-polarized
`k`-endomorphism `f`, the preperiodic locus `Dynamics.singlePreperiodicSet (RationalPoint.map hπ)`
coincides with `{P | dynamicalHeight ... P = 0}` and is finite. -/
theorem IsStrictlyPolarized.preperiodic_eq_and_finite_of_northcott
    (hf : f.IsStrictlyPolarized a q) (hπ : f ≫ π = π) {h : π.RationalPoint L → ℝ} [Northcott h]
    {C : ℝ} (hC : ∀ P : π.RationalPoint L, |h (RationalPoint.map hπ P) - (q : ℝ) * h P| ≤ C) :
    Dynamics.singlePreperiodicSet (RationalPoint.map hπ (L := L)) =
        {P : π.RationalPoint L |
          Height.dynamicalHeight (RationalPoint.map hπ (L := L)) (q : ℝ) h P = 0} ∧
      (Dynamics.singlePreperiodicSet (RationalPoint.map hπ (L := L))).Finite := by
  have hqs := hf.isQuasiScalingHeight_rationalPointMap hπ hC
  have heq : Dynamics.singlePreperiodicSet (RationalPoint.map hπ (L := L)) =
      {P : π.RationalPoint L |
        Height.dynamicalHeight (RationalPoint.map hπ (L := L)) (q : ℝ) h P = 0} := by
    ext P
    rw [Dynamics.mem_singlePreperiodicSet_iff, Set.mem_ofPred_eq,
      Height.dynamicalHeight_eq_zero_iff_exists_iterate_eq hqs P]
  have hN : Northcott (Height.dynamicalHeight (RationalPoint.map hπ (L := L)) (q : ℝ) h) :=
    (Height.northcott_dynamicalHeight_iff hqs).mpr inferInstance
  exact ⟨heq, heq ▸ (hN.finite_le 0).subset fun _ hP ↦ le_of_eq hP⟩

end DynamicalHeightsAndNorthcott

end AlgebraicGeometry.Scheme.Hom

/-! ### 5. Explicit polarizations and non-vacuity witnesses on `ℙ¹_K` -/

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry

section ProjectiveLinePolarizations

variable (K : Type u) [Field K]

/-- On `ℙ¹_K` over any field `K`, `[𝒪(1)]` (`projTwistingClass K (Fin 2 → K) 1`) is ample. -/
theorem isAmple_projTwistingClass_one :
    (projTwistingClass K (Fin 2 → K) 1).IsAmple := by
  rw [projTwistingClass_def]; exact isAmple_twistingSheaf_one K

/-- On `ℙ¹_K` over any field `K`, `[𝒪(1)]` (`projTwistingClass K (Fin 2 → K) 1`) is big of
dimension `1` over `K` with asymptotic real volume `1`. -/
theorem isBig_and_volume_one_twistingSheaf_one :
    IsBig K 1 (projTwistingClass K (Fin 2 → K) 1) ∧
      volume K 1 (projTwistingClass K (Fin 2 → K) 1) = 1 := by
  refine ⟨(isBig_projTwistingClass_iff K (Pi.basisFun K (Fin 2))
      (le_rfl : 1 ≤ 1) (by simp : Fintype.card (Fin 2) = 1 + 1) 1).mpr zero_lt_one, ?_⟩
  have hv := volume_projTwistingClass K (Pi.basisFun K (Fin 2))
    (le_rfl : 1 ≤ 1) (by simp : Fintype.card (Fin 2) = 1 + 1) 1
  norm_num at hv; exact hv

/-- On `ℙ¹_K` over any field `K`, `[𝒪(1)]` has infinite multiplicative order in
`LineBundleClass (projectiveLine K)`. -/
theorem not_isOfFinOrder_twistingSheaf_one :
    ¬ IsOfFinOrder (projTwistingClass K (Fin 2 → K) 1) :=
  LineBundleClass.IsBig.not_isOfFinOrder le_rfl (isBig_and_volume_one_twistingSheaf_one K).1

/-- Over any field `K` of prime characteristic `p`, `p` vanishes in `Γ(ℙ¹_K, ⊤)`. -/
theorem natCast_prime_eq_zero (p : ℕ) [CharP K p] :
    (p : Γ(projectiveLine K, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom (projectiveLine K ↘ Spec (.of K))
    (Scheme.natCast_spec_eq_zero (.of K))

/-- **Explicit strict Frobenius polarization on $\mathbb{P}^1_K$ in characteristic $p$.** Over any
field `K` of prime characteristic `p`, the absolute Frobenius of `ℙ¹_K` is strictly `p`-polarized
with respect to `[𝒪(1)]`. -/
theorem isStrictlyPolarized_frobenius_twistingSheaf_one (p : ℕ) [Fact p.Prime] [CharP K p] :
    ((projectiveLine K).frobenius p (natCast_prime_eq_zero K p)).IsStrictlyPolarized
      (projTwistingClass K (Fin 2 → K) 1) p :=
  Scheme.isStrictlyPolarized_frobenius (natCast_prime_eq_zero K p)
    (isAmple_projTwistingClass_one K)

/-- On `ℙ¹_K` over any field `K`, `𝟙 (projectiveLine K)` is `1`-polarized with respect to
`[𝒪(1)]`. -/
theorem isPolarized_id_twistingSheaf_one :
    Scheme.Hom.IsPolarized (𝟙 (projectiveLine K))
      (projTwistingClass K (Fin 2 → K) 1) 1 :=
  Scheme.Hom.IsPolarized.id_of_isAmple (isAmple_projTwistingClass_one K)

/-- On `ℙ¹_K` over any field `K`, `𝟙 (projectiveLine K)` is not strictly `q`-polarized with respect
to `[𝒪(1)]` for any `q : ℕ`. -/
theorem not_isStrictlyPolarized_id_twistingSheaf_one (q : ℕ) :
    ¬ Scheme.Hom.IsStrictlyPolarized (𝟙 (projectiveLine K))
      (projTwistingClass K (Fin 2 → K) 1) q := fun h ↦ by
  have := h.eq_of_isPolarized_of_not_isOfFinOrder (not_isOfFinOrder_twistingSheaf_one K)
    (isPolarized_id_twistingSheaf_one K)
  have := h.two_le; omega

end ProjectiveLinePolarizations

section Witnesses

/-- Positive non-vacuity witness on `ℙ¹_(ZMod 2)`: there exist an endomorphism, a Picard class, and
`q : ℕ` satisfying `Scheme.Hom.IsStrictlyPolarized` (hence `Scheme.Hom.IsPolarized`) on a scheme
with nontrivial Picard group. -/
theorem exists_isStrictlyPolarized_projectiveLine_zmod_two :
    ∃ (f : projectiveLine (ZMod 2) ⟶ projectiveLine (ZMod 2))
      (a : LineBundleClass (projectiveLine (ZMod 2))) (q : ℕ),
      f.IsStrictlyPolarized a q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨(projectiveLine (ZMod 2)).frobenius 2 (natCast_prime_eq_zero (ZMod 2) 2),
    projTwistingClass (ZMod 2) (Fin 2 → ZMod 2) 1, 2,
    isStrictlyPolarized_frobenius_twistingSheaf_one (ZMod 2) 2⟩

/-- Negative non-tautology witness on `ℙ¹_ℚ`: `𝟙 (ℙ¹_ℚ)` is `1`-polarized with respect to `[𝒪(1)]`
but not strictly `q`-polarized for any `q : ℕ`, while `𝟙 (ℙ¹_ℚ)` is not `1`-polarized with respect
to `[𝒪]` (`1`). -/
theorem exists_isPolarized_and_not_isStrictlyPolarized_projectiveLine_rat :
    (∃ (f : projectiveLine ℚ ⟶ projectiveLine ℚ) (a : LineBundleClass (projectiveLine ℚ)),
      f.IsPolarized a 1 ∧ ∀ q : ℕ, ¬ f.IsStrictlyPolarized a q) ∧
    ∃ (f : projectiveLine ℚ ⟶ projectiveLine ℚ) (a : LineBundleClass (projectiveLine ℚ)),
      ¬ f.IsPolarized a 1 :=
  ⟨⟨𝟙 (projectiveLine ℚ), projTwistingClass ℚ (Fin 2 → ℚ) 1,
      isPolarized_id_twistingSheaf_one ℚ, not_isStrictlyPolarized_id_twistingSheaf_one ℚ⟩,
    ⟨𝟙 (projectiveLine ℚ), 1, fun h ↦ not_isAmple_one ℚ h.isAmple⟩⟩

end Witnesses

end TauCeti.AlgebraicGeometry.projectiveLine

end
