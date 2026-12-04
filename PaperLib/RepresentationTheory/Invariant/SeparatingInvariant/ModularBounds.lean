module

public import PaperLib.RepresentationTheory.Invariant.SeparatingInvariant.Basic
public import Mathlib.GroupTheory.Sylow
public import TauCeti.RepresentationTheory.RelativeNorm

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.SymmetricAlgebra.OrbitSeparation

/-!
# Modular Bounds on Zero-Separating Degrees and the Regular Representation

Modular and infinite-field bounds for the zero-separation degrees `ε`, `γ`, and `δ` of a
representation `ρ : Representation R G V`, without finite-dimensionality of `V` or infinitude
of the ground field `K`:

1. **Left-coset transfer & Sylow bound**: relative transfer on `Sym(V*)` for finite-index `H ≤ G`,
   transversal independence, `ε` invariance under index-unit restriction, the Sylow upper bound
   `δ(G, V) ≤ |P|` in characteristic `p`, and the Maschke bound `δ(G, V) ≤ 1` when `|G| ≠ 0` in
   `K`.
2. **Nagata–Miyata / Elmer–Kohls `p`-divisibility**: basis-free jet and directional gradient via
   `TrivSqZeroExt`, Euler's identity `(∇_v f)(v) = d * eval_v(f)`, and `p ∣ d` for invariants
   separating `v ∈ V^G ∩ 𝒱((V*)^G)` in characteristic `p`.
3. **Dade's bound over infinite fields**: `γ(G, V) ≤ |G|` and uniform zero-separation without
   finite-dimensionality.
4. **Regular representation (Elmer–Kohls)**: `γ(G, K[G]) ≤ |G|` over any field `K` via elementary
   symmetric polynomials, `δ = γ = |P|` for finite `p`-groups `P`, and `δ(G, K[G]) = |P|` for any
   finite group `G` and Sylow `p`-subgroup `P ≤ G`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Representation.cosetTransferSym`: left-coset transfer operator on `Sym(V*)` for a
  finite-index subgroup `H ≤ G`.
- `PaperLib.Representation.symJetAt`: first-order jet homomorphism
  `Sym(V*) →ₐ[R] TrivSqZeroExt R V*`.
- `PaperLib.Representation.symGradAt`: basis-free directional gradient `∇f(v) ∈ V*`.
- `PaperLib.Representation.regularSumVec`: canonical constant-`1` fixed vector in
  `MonoidAlgebra R G`.

## Main results

- `PaperLib.Representation.cosetTransferSym_eq_sum`,
  `PaperLib.Representation.cosetTransferSym_mem_symmetricAlgebraInvariants`,
  `PaperLib.Representation.cosetTransferSym_mem_homogeneousSubmodule`: transversal independence,
  invariance, and degree preservation for left-coset transfer.
- `PaperLib.Representation.reductivityDeg_le_comp_of_isUnit_index`,
  `PaperLib.Representation.reductivityDeg_le_card_sylow`,
  `PaperLib.Representation.reductivityDeg_le_one_of_natCard_ne_zero`,
  `PaperLib.Representation.reductivityDeg_eq_one_iff_invariants_ne_bot`: index-unit restriction,
  Sylow `p`-subgroup upper bound, and Maschke degree-`1` bounds.
- `PaperLib.Representation.symGradAt_apply_self`,
  `PaperLib.Representation.dvd_of_hasHomogeneousInvariantSeparating_of_mem_dualInvariantsVanishing`,
  `PaperLib.Representation.reductivityDeg_eq_zero_or_one_or_prime_dvd`,
  `PaperLib.Representation.prime_dvd_reductivityDeg_of_one_lt`: basis-free Euler identity and
  Nagata–Miyata / Elmer–Kohls `p`-divisibility.
- `PaperLib.Representation.isZeroSeparated_of_infinite`, `PaperLib.Representation.gammaDeg_le_card`:
  Dade's uniform zero-separation and upper bound over infinite fields.
- `PaperLib.Representation.isZeroSeparated_leftRegular`,
  `PaperLib.Representation.gammaDeg_leftRegular_le_card`,
  `PaperLib.Representation.reductivityDeg_leftRegular_of_isPGroup`,
  `PaperLib.Representation.gammaDeg_leftRegular_of_isPGroup`,
  `PaperLib.Representation.reductivityDeg_leftRegular`: universal regular-representation bound and
  Elmer–Kohls Sylow equality `δ(G, K[G]) = |P|`.

## References

- E. Noether, *Der Endlichkeitssatz der Invarianten endlicher Gruppen*, Math. Ann., 1915.
  `doi:10.1007/bf01456821`
- P. Fleischmann, *The Noether bound in invariant theory of finite groups*, Adv. Math., 2000.
  `doi:10.1006/aima.2000.1952`
- M. Domokos and P. Hegedűs, *Noether's bound for polynomial invariants of finite groups*,
  Arch. Math., 2000. `doi:10.1007/s000130050426`
- H. Derksen and G. Kemper, *Computational Invariant Theory*, Springer, 2002.
  `doi:10.1007/978-3-662-04958-7`
- G. Kemper, *Separating invariants*, J. Symbolic Comput. 44 (2009), 1212–1223.
  `doi:10.1016/j.jsc.2008.02.012`
- E. Dufresne, *Separating invariants and finite reflection groups*, Adv. Math. 221 (2009),
  1979–1989. `doi:10.1016/j.aim.2009.03.013`
- H. E. A. E. Campbell and D. L. Wehlau, *Modular Invariant Theory*, Springer, 2011.
  `doi:10.1007/978-3-642-17404-9`
-/

public section

namespace PaperLib.Representation

open TauCeti.SymmetricAlgebra
open _root_.Representation

/-! ### 1. Left-coset transfer and Sylow `p`-subgroup upper bound -/

section CosetTransfer

variable {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V) (H : Subgroup G)

/-- The left-coset transfer `∑ q ∈ G ⧸ H, q.out • f` on `Sym(V*)` for finite-index `H ≤ G`. -/
noncomputable def cosetTransferSym [Fintype (G ⧸ H)] :
    Module.End R (SymmetricAlgebra R (Module.Dual R V)) :=
  relNorm ρ.dual.symmetricAlgebra H

theorem cosetTransferSym_def [Fintype (G ⧸ H)] :
    cosetTransferSym ρ H = relNorm ρ.dual.symmetricAlgebra H := by
  rw [cosetTransferSym]

theorem cosetTransferSym_apply [Fintype (G ⧸ H)] (f : SymmetricAlgebra R (Module.Dual R V)) :
    cosetTransferSym ρ H f = ∑ q : G ⧸ H, ρ.dual.symmetricAlgebra q.out f := by
  rw [cosetTransferSym_def, relNorm_apply]

/-- On `H`-invariants, `cosetTransferSym` is independent of the choice of coset transversal. -/
theorem cosetTransferSym_eq_sum [Fintype (G ⧸ H)] {ι : Type*} [Fintype ι] (s : ι → G)
    (hs : Function.Bijective fun i ↦ ((s i : G) : G ⧸ H))
    {f : SymmetricAlgebra R (Module.Dual R V)}
    (hf : f ∈ _root_.Representation.symmetricAlgebraInvariants
      (_root_.Representation.dual (ρ.comp H.subtype))) :
    cosetTransferSym ρ H f = ∑ i : ι, ρ.dual.symmetricAlgebra (s i) f := by
  have hfH : ∀ h : H, ρ.dual.symmetricAlgebra h f = f := fun h ↦ by
    have h' := (mem_symmetricAlgebraInvariants _ f).1 hf h
    rwa [dual_comp, symmetricAlgebra_comp_apply] at h'
  let e : ι ≃ G ⧸ H := Equiv.ofBijective _ hs
  rw [cosetTransferSym_apply, ← Equiv.sum_comp e fun q ↦ ρ.dual.symmetricAlgebra q.out f]
  exact Finset.sum_congr rfl fun i _ ↦
    ρ.dual.symmetricAlgebra.apply_eq_apply_of_quotientGroup_mk_eq hfH (QuotientGroup.out_eq' (e i))

/-- The left-coset transfer sends `H`-invariants to `G`-invariants. -/
theorem cosetTransferSym_mem_symmetricAlgebraInvariants [Fintype (G ⧸ H)]
    {f : SymmetricAlgebra R (Module.Dual R V)}
    (hf : f ∈ _root_.Representation.symmetricAlgebraInvariants
      (_root_.Representation.dual (ρ.comp H.subtype))) :
    cosetTransferSym ρ H f ∈ ρ.dual.symmetricAlgebraInvariants := by
  rw [mem_symmetricAlgebraInvariants, cosetTransferSym_def]
  refine relNorm_apply_eq_self (ρ := ρ.dual.symmetricAlgebra) (H := H) fun h ↦ ?_
  have h' := (mem_symmetricAlgebraInvariants _ f).1 hf h
  rwa [dual_comp, symmetricAlgebra_comp_apply] at h'

/-- The left-coset transfer preserves homogeneity of every degree `d`. -/
theorem cosetTransferSym_mem_homogeneousSubmodule [Fintype (G ⧸ H)] {d : ℕ}
    {f : SymmetricAlgebra R (Module.Dual R V)}
    (hf : f ∈ homogeneousSubmodule R (Module.Dual R V) d) :
    cosetTransferSym ρ H f ∈ homogeneousSubmodule R (Module.Dual R V) d := by
  rw [cosetTransferSym_apply]
  exact Submodule.sum_mem _ fun q _ ↦ ρ.dual.symmetricAlgebra_mem_homogeneousSubmodule q.out hf

/-- Evaluating `cosetTransferSym H f` at `v` sums evaluations of `f` at `ρ q.out⁻¹ v`. -/
theorem lift_eval_cosetTransferSym [Fintype (G ⧸ H)] (v : V)
    (f : SymmetricAlgebra R (Module.Dual R V)) :
    SymmetricAlgebra.lift (Module.Dual.eval R V v) (cosetTransferSym ρ H f) =
      ∑ q : G ⧸ H, SymmetricAlgebra.lift (Module.Dual.eval R V (ρ q.out⁻¹ v)) f := by
  rw [cosetTransferSym_apply, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ ρ.lift_eval_symmetricAlgebra_dual q.out v f

/-- On a `G`-fixed vector `v`, `cosetTransferSym H f` evaluates to `[G : H] * eval_v(f)`. -/
theorem lift_eval_cosetTransferSym_of_forall_apply_eq [Fintype (G ⧸ H)] {v : V}
    (hv : ∀ g : G, ρ g v = v) (f : SymmetricAlgebra R (Module.Dual R V)) :
    SymmetricAlgebra.lift (Module.Dual.eval R V v) (cosetTransferSym ρ H f) =
      (H.index : R) * SymmetricAlgebra.lift (Module.Dual.eval R V v) f := by
  rw [lift_eval_cosetTransferSym,
    Finset.sum_congr rfl fun q _ ↦ by rw [hv q.out⁻¹],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.index, Nat.card_eq_fintype_card]

end CosetTransfer

section CosetTransferRing

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V) (H : Subgroup G)

/-- On `v ∈ ρ.invariants`, `cosetTransferSym H f` evaluates to `(H.index : R) * eval_v(f)`. -/
theorem lift_eval_cosetTransferSym_of_mem_invariants [Fintype (G ⧸ H)] {v : V}
    (hv : v ∈ ρ.invariants) (f : SymmetricAlgebra R (Module.Dual R V)) :
    SymmetricAlgebra.lift (Module.Dual.eval R V v) (cosetTransferSym ρ H f) =
      (H.index : R) * SymmetricAlgebra.lift (Module.Dual.eval R V v) f :=
  lift_eval_cosetTransferSym_of_forall_apply_eq ρ H ((mem_invariants _ _).1 hv) f

/-- If `[G : H]` is a unit in `R` and `v ∈ ρ.invariants` is separated in degree `d` over `H`,
then `v` is separated in degree `d` over `G`. -/
theorem hasHomogeneousInvariantSeparating_of_comp_of_isUnit_index [Finite (G ⧸ H)] {v : V}
    (hv : v ∈ ρ.invariants) (hu : IsUnit (H.index : R)) {d : ℕ}
    (h : HasHomogeneousInvariantSeparating (ρ.comp H.subtype) d v) :
    HasHomogeneousInvariantSeparating ρ d v := by
  have := Fintype.ofFinite (G ⧸ H)
  obtain ⟨f, hfH, hfd, hfne⟩ := (hasHomogeneousInvariantSeparating_def _ _ _).1 h
  refine (hasHomogeneousInvariantSeparating_def _ _ _).2
    ⟨cosetTransferSym ρ H f, cosetTransferSym_mem_symmetricAlgebraInvariants ρ H hfH,
      cosetTransferSym_mem_homogeneousSubmodule ρ H hfd, ?_⟩
  rw [lift_eval_cosetTransferSym_of_mem_invariants ρ H hv f]
  exact hu.mul_right_eq_zero.not.2 hfne

/-- When `[G : H]` is a unit in `R`, degree-`d` separation of `v ∈ ρ.invariants` is equivalent
over `H` and over `G`. -/
theorem hasHomogeneousInvariantSeparating_comp_iff_of_isUnit_index [Finite (G ⧸ H)] {v : V}
    (hv : v ∈ ρ.invariants) (hu : IsUnit (H.index : R)) (d : ℕ) :
    HasHomogeneousInvariantSeparating (ρ.comp H.subtype) d v ↔
      HasHomogeneousInvariantSeparating ρ d v :=
  ⟨hasHomogeneousInvariantSeparating_of_comp_of_isUnit_index ρ H hv hu,
    hasHomogeneousInvariantSeparating_comp ρ H.subtype⟩

/-- When `[G : H]` is a unit in `R`, restricting to `H` preserves `sepDeg` on `G`-fixed vectors. -/
theorem sepDeg_comp_eq_of_isUnit_index [Finite (G ⧸ H)] {v : V} (hv : v ∈ ρ.invariants)
    (hu : IsUnit (H.index : R)) :
    sepDeg (ρ.comp H.subtype) v = sepDeg ρ v := by
  simp only [sepDeg_def, hasHomogeneousInvariantSeparating_comp_iff_of_isUnit_index ρ H hv hu]

/-- When `[G : H]` is a unit in `R`, `sepDeg v ≤ sepDeg (ρ.comp H.subtype) v` on `V^G`. -/
theorem sepDeg_le_comp_of_isUnit_index [Finite (G ⧸ H)] {v : V} (hv : v ∈ ρ.invariants)
    (hu : IsUnit (H.index : R)) : sepDeg ρ v ≤ sepDeg (ρ.comp H.subtype) v :=
  (sepDeg_comp_eq_of_isUnit_index ρ H hv hu).ge

end CosetTransferRing

section SylowAndMaschke

variable {K G V : Type*} [Field K] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

/-- If `[G : H]` is a unit in `K`, then `δ(G, V) ≤ δ(H, V)`. -/
theorem reductivityDeg_le_comp_of_isUnit_index (H : Subgroup G) (hu : IsUnit (H.index : K)) :
    reductivityDeg ρ ≤ reductivityDeg (ρ.comp H.subtype) :=
  reductivityDeg_le_of_forall_le ρ fun v hv _ ↦ by
    rw [← sepDeg_comp_eq_of_isUnit_index ρ H hv hu]
    exact sepDeg_le_reductivityDeg (ρ.comp H.subtype)
      ((mem_invariants _ _).2 fun h ↦ (mem_invariants _ _).1 hv h.1)

/-- If `[G : H] ≠ 0` in `K`, then `δ(G, V) ≤ δ(H, V)`. -/
theorem reductivityDeg_le_comp_of_index_ne_zero (H : Subgroup G) (hH : (H.index : K) ≠ 0) :
    reductivityDeg ρ ≤ reductivityDeg (ρ.comp H.subtype) :=
  reductivityDeg_le_comp_of_isUnit_index ρ H (IsUnit.mk0 _ hH)

/-- In characteristic `p`, `sepDeg v ≤ |P|` for every `v ∈ ρ.invariants` and `P : Sylow p G`
(with no finiteness on `V` or infinitude on `K`). -/
theorem sepDeg_le_card_sylow_of_mem_invariants {p : ℕ} [Fact p.Prime] [CharP K p] (P : Sylow p G)
    {v : V} (hv : v ∈ ρ.invariants) : sepDeg ρ v ≤ Nat.card P := by
  have hne : ((P : Subgroup G).index : K) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff K p]; exact P.not_dvd_index
  rw [← sepDeg_comp_eq_of_isUnit_index ρ (P : Subgroup G) hv (IsUnit.mk0 _ hne)]
  exact sepDeg_le_card_of_mem_invariants (ρ.comp (P : Subgroup G).subtype)
    ((mem_invariants _ _).2 fun h ↦ (mem_invariants _ _).1 hv h.1)

/-- **Sylow `p`-subgroup upper bound**: in characteristic `p`, `δ(G, V) ≤ |P|` for any Sylow
`p`-subgroup `P : Sylow p G` (finite or infinite `K`, possibly infinite-dimensional `V`). -/
theorem reductivityDeg_le_card_sylow {p : ℕ} [Fact p.Prime] [CharP K p] (P : Sylow p G) :
    reductivityDeg ρ ≤ Nat.card P :=
  reductivityDeg_le_of_forall_le ρ fun _ hv _ ↦ sepDeg_le_card_sylow_of_mem_invariants ρ P hv

/-- In the non-modular case (`|G| ≠ 0` in `K`), every nonzero `G`-fixed vector has `sepDeg = 1`. -/
theorem sepDeg_eq_one_of_mem_invariants_of_natCard_ne_zero (hG : (Nat.card G : K) ≠ 0) {v : V}
    (hv : v ∈ ρ.invariants) (hne : v ≠ 0) : sepDeg ρ v = 1 := by
  have hbot : ((⊥ : Subgroup G).index : K) ≠ 0 := by rwa [Subgroup.index_bot]
  have hle : sepDeg ρ v ≤ Nat.card (⊥ : Subgroup G) := by
    rw [← sepDeg_comp_eq_of_isUnit_index ρ (⊥ : Subgroup G) hv (IsUnit.mk0 _ hbot)]
    exact sepDeg_le_card_of_mem_invariants (ρ.comp (⊥ : Subgroup G).subtype)
      ((mem_invariants _ _).2 fun h ↦ (mem_invariants _ _).1 hv h.1)
  have hcard : Nat.card (⊥ : Subgroup G) = 1 := Nat.card_unique
  have hge := one_le_sepDeg_of_mem_invariants ρ hv hne
  omega

/-- In the non-modular case (`|G| ≠ 0` in `K`), `V^G ∩ 𝒱((V*)^G) = ⊥`. -/
theorem invariants_inf_dualInvariantsVanishing_eq_bot_of_natCard_ne_zero
    (hG : (Nat.card G : K) ≠ 0) : ρ.invariants ⊓ dualInvariantsVanishing ρ = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun v ⟨hinv, hvan⟩ ↦ by_contra fun hne ↦
    ((sepDeg_eq_one_iff ρ v).1
      (sepDeg_eq_one_of_mem_invariants_of_natCard_ne_zero ρ hG hinv hne)) hvan

/-- **Non-modular / Maschke upper bound**: when `|G| ≠ 0` in `K`, `δ(G, V) ≤ 1`. -/
theorem reductivityDeg_le_one_of_natCard_ne_zero (hG : (Nat.card G : K) ≠ 0) :
    reductivityDeg ρ ≤ 1 :=
  reductivityDeg_le_of_forall_le ρ fun _ hv hne ↦
    (sepDeg_eq_one_of_mem_invariants_of_natCard_ne_zero ρ hG hv hne).le

/-- When `|G| ≠ 0` in `K`, `δ(G, V) = 1` iff `V^G ≠ ⊥`. -/
theorem reductivityDeg_eq_one_iff_invariants_ne_bot (hG : (Nat.card G : K) ≠ 0) :
    reductivityDeg ρ = 1 ↔ ρ.invariants ≠ ⊥ := by
  simp [reductivityDeg_eq_one_iff,
    invariants_inf_dualInvariantsVanishing_eq_bot_of_natCard_ne_zero ρ hG]

/-- Over a field of characteristic zero, `δ(G, V) ≤ 1` for every finite group `G`. -/
theorem reductivityDeg_le_one_of_charZero [CharZero K] : reductivityDeg ρ ≤ 1 :=
  reductivityDeg_le_one_of_natCard_ne_zero ρ (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- In characteristic `p` with `¬ p ∣ |G|`, `δ(G, V) ≤ 1`. -/
theorem reductivityDeg_le_one_of_not_dvd_card {p : ℕ} [CharP K p] (hp : ¬ p ∣ Nat.card G) :
    reductivityDeg ρ ≤ 1 :=
  reductivityDeg_le_one_of_natCard_ne_zero ρ fun h ↦ hp ((CharP.cast_eq_zero_iff K p _).1 h)

end SylowAndMaschke

/-! ### 2. Basis-free gradient, Euler identity, and Nagata–Miyata / Elmer–Kohls `p`-divisibility -/

section GradientAndDivisibility

section Euler

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Algebra homomorphism `Sym(V*) →ₐ[R] TrivSqZeroExt R V*` sending `ι φ ↦ (φ v, φ)`. -/
noncomputable def symJetAt (v : V) :
    SymmetricAlgebra R (Module.Dual R V) →ₐ[R] TrivSqZeroExt R (Module.Dual R V) :=
  SymmetricAlgebra.lift
    ((TrivSqZeroExt.inlAlgHom R R (Module.Dual R V)).toLinearMap.comp (Module.Dual.eval R V v) +
      TrivSqZeroExt.inrHom R (Module.Dual R V))

theorem symJetAt_def (v : V) :
    symJetAt (R := R) v = SymmetricAlgebra.lift
      ((TrivSqZeroExt.inlAlgHom R R (Module.Dual R V)).toLinearMap.comp (Module.Dual.eval R V v) +
        TrivSqZeroExt.inrHom R (Module.Dual R V)) := by
  rw [symJetAt]

@[simp] theorem fst_symJetAt (v : V) (f : SymmetricAlgebra R (Module.Dual R V)) :
    TrivSqZeroExt.fst (symJetAt (R := R) v f) =
      SymmetricAlgebra.lift (Module.Dual.eval R V v) f :=
  AlgHom.congr_fun (show (TrivSqZeroExt.fstHom R R (Module.Dual R V)).comp (symJetAt (R := R) v) =
      SymmetricAlgebra.lift (Module.Dual.eval R V v) from
    SymmetricAlgebra.algHom_ext <| LinearMap.ext fun φ ↦ by simp [symJetAt_def]) f

/-- Basis-free directional gradient `∇f(v) ∈ V*` of `f ∈ Sym(V*)` at `v : V`. -/
noncomputable def symGradAt (v : V) :
    SymmetricAlgebra R (Module.Dual R V) →ₗ[R] Module.Dual R V where
  toFun f := TrivSqZeroExt.snd (symJetAt (R := R) v f)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem symGradAt_def (v : V) (f : SymmetricAlgebra R (Module.Dual R V)) :
    symGradAt (R := R) v f = TrivSqZeroExt.snd (symJetAt (R := R) v f) := by
  rw [symGradAt]; rfl

@[simp] theorem symGradAt_ι (v : V) (φ : Module.Dual R V) :
    symGradAt (R := R) v (SymmetricAlgebra.ι R (Module.Dual R V) φ) = φ := by
  simp [symGradAt_def, symJetAt_def]

/-- Leibniz product rule for the basis-free gradient `symGradAt`. -/
theorem symGradAt_mul (v : V) (f g : SymmetricAlgebra R (Module.Dual R V)) :
    symGradAt (R := R) v (f * g) =
      SymmetricAlgebra.lift (Module.Dual.eval R V v) f • symGradAt (R := R) v g +
        SymmetricAlgebra.lift (Module.Dual.eval R V v) g • symGradAt (R := R) v f := by
  simp only [symGradAt_def, map_mul, TrivSqZeroExt.snd_mul, fst_symJetAt, op_smul_eq_smul]

/-- **Basis-free Euler identity**: for `f ∈ Symᵈ(V*)`, `(∇f(v))(v) = d * f(v)`. -/
theorem symGradAt_apply_self (v : V) {d : ℕ} {f : SymmetricAlgebra R (Module.Dual R V)}
    (hf : f ∈ homogeneousSubmodule R (Module.Dual R V) d) :
    symGradAt (R := R) v f v = (d : R) * SymmetricAlgebra.lift (Module.Dual.eval R V v) f := by
  let ev : TrivSqZeroExt R (Module.Dual R V) →ₐ[R] TrivSqZeroExt R R :=
    TrivSqZeroExt.map (Module.Dual.eval R V v)
  let base : SymmetricAlgebra R (Module.Dual R V) →ₐ[R] TrivSqZeroExt R R :=
    (TrivSqZeroExt.inlAlgHom R R R).comp (SymmetricAlgebra.lift (Module.Dual.eval R V v))
  have hcomp : ∀ φ : Module.Dual R V,
      (ev.comp (symJetAt (R := R) v)) (SymmetricAlgebra.ι R (Module.Dual R V) φ) =
        (TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr (1 : R)) *
          base (SymmetricAlgebra.ι R (Module.Dual R V) φ) := fun φ ↦
    TrivSqZeroExt.ext (by simp [ev, symJetAt_def, base]) (by simp [ev, symJetAt_def, base])
  have hpow := AlgHom.apply_eq_pow_mul_of_forall_ι_eq base (ev.comp (symJetAt (R := R) v))
    (TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr (1 : R)) hcomp hf
  have hstep : TrivSqZeroExt.snd ((TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr (1 : R)) ^ d) =
      (d : R) := by rw [TrivSqZeroExt.snd_pow]; simp
  have hfsts : TrivSqZeroExt.fst ((TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr (1 : R)) ^ d) =
      1 := by rw [TrivSqZeroExt.fst_pow]; simp
  simpa [ev, base, symGradAt_def, TrivSqZeroExt.snd_mul, hstep, hfsts, mul_comm] using
    congrArg TrivSqZeroExt.snd hpow

end Euler

section Invariance

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V)

/-- If `v ∈ ρ.invariants` and `f ∈ Sym(V*)^G`, then `∇f(v) ∈ (V*)^G`. -/
theorem symGradAt_mem_dual_invariants {v : V} (hv : v ∈ ρ.invariants)
    {f : SymmetricAlgebra R (Module.Dual R V)} (hf : f ∈ ρ.dual.symmetricAlgebraInvariants) :
    symGradAt (R := R) v f ∈ ρ.dual.invariants := by
  rw [mem_invariants]; intro g
  have hcomm : (TrivSqZeroExt.map (ρ.dual g)).comp (symJetAt (R := R) v) =
      (symJetAt (R := R) v).comp (SymmetricAlgebra.map R (ρ.dual g)) :=
    SymmetricAlgebra.algHom_ext <| LinearMap.ext fun φ ↦ TrivSqZeroExt.ext
      (by simp [symJetAt_def, Module.Dual.transpose_apply, (mem_invariants _ _).1 hv g⁻¹])
      (by simp [symJetAt_def])
  have hsnd := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hcomm f)
  simp only [AlgHom.comp_apply, TrivSqZeroExt.snd_map] at hsnd
  rw [symGradAt_def, hsnd, ← symmetricAlgebra_apply,
    (ρ.dual.mem_symmetricAlgebraInvariants f).1 hf g]

/-- **Nagata–Miyata divisibility identity**: if `v ∈ V^G ∩ 𝒱((V*)^G)` and `f ∈ Symᵈ(V*)^G`,
then `(d : R) * f(v) = 0`. -/
theorem mul_lift_eval_eq_zero_of_mem_dualInvariantsVanishing {v : V} (hv : v ∈ ρ.invariants)
    (hvan : v ∈ dualInvariantsVanishing ρ) {d : ℕ} {f : SymmetricAlgebra R (Module.Dual R V)}
    (hfG : f ∈ ρ.dual.symmetricAlgebraInvariants)
    (hfd : f ∈ homogeneousSubmodule R (Module.Dual R V) d) :
    (d : R) * SymmetricAlgebra.lift (Module.Dual.eval R V v) f = 0 := by
  rw [← symGradAt_apply_self v hfd]
  exact (mem_dualInvariantsVanishing_iff ρ).1 hvan (symGradAt (R := R) v f)
    (symGradAt_mem_dual_invariants ρ hv hfG)

end Invariance

section CharPDivisibility

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

/-- Over a field of characteristic `p` (no finiteness on `G` or `V`, no infinitude on `K`), if
`v ∈ V^G ∩ 𝒱((V*)^G)` is separated in degree `d`, then `p ∣ d`. -/
theorem dvd_of_hasHomogeneousInvariantSeparating_of_mem_dualInvariantsVanishing {p : ℕ}
    [CharP K p] {d : ℕ} {v : V} (hv : v ∈ ρ.invariants)
    (hvan : v ∈ dualInvariantsVanishing ρ) (hs : HasHomogeneousInvariantSeparating ρ d v) :
    p ∣ d := by
  obtain ⟨f, hfG, hfd, hfne⟩ := (hasHomogeneousInvariantSeparating_def _ _ _).1 hs
  have h0 := mul_lift_eval_eq_zero_of_mem_dualInvariantsVanishing ρ hv hvan hfG hfd
  exact (CharP.cast_eq_zero_iff K p d).1 ((mul_eq_zero.1 h0).resolve_right hfne)

/-- If `v ∈ V^G ∩ 𝒱((V*)^G)` is separated in some positive degree in char `p`, then
`p ∣ sepDeg v`. -/
theorem prime_dvd_sepDeg_of_mem_dualInvariantsVanishing_of_exists {p : ℕ} [CharP K p] {v : V}
    (hv : v ∈ ρ.invariants) (hvan : v ∈ dualInvariantsVanishing ρ)
    (hex : ∃ d, 0 < d ∧ HasHomogeneousInvariantSeparating ρ d v) : p ∣ sepDeg ρ v :=
  dvd_of_hasHomogeneousInvariantSeparating_of_mem_dualInvariantsVanishing ρ hv hvan
    (hasHomogeneousInvariantSeparating_sepDeg ρ hex)

/-- For a finite group `G` in char `p`, every nonzero `v ∈ V^G ∩ 𝒱((V*)^G)` satisfies
`p ∣ sepDeg v`. -/
theorem prime_dvd_sepDeg_of_mem_dualInvariantsVanishing [Finite G] {p : ℕ} [CharP K p] {v : V}
    (hv : v ∈ ρ.invariants) (hvan : v ∈ dualInvariantsVanishing ρ) (hne : v ≠ 0) :
    p ∣ sepDeg ρ v :=
  prime_dvd_sepDeg_of_mem_dualInvariantsVanishing_of_exists ρ hv hvan
    (let ⟨d, hd, _, hs⟩ := exists_hasHomogeneousInvariantSeparating_of_ne_zero ρ hne
    ⟨d, hd, hs⟩)

/-- For a finite group over any field `K`, `1 < δ(G, V)` iff `V^G ∩ 𝒱((V*)^G) ≠ ⊥`. -/
theorem one_lt_reductivityDeg_iff [Finite G] :
    1 < reductivityDeg ρ ↔ ρ.invariants ⊓ dualInvariantsVanishing ρ ≠ ⊥ := by
  refine ⟨fun hlt hbot ↦ ?_, fun hne ↦ ?_⟩
  · by_cases hinv : ρ.invariants = ⊥
    · rw [reductivityDeg_eq_zero_of_invariants_eq_bot ρ hinv] at hlt; omega
    · rw [(reductivityDeg_eq_one_iff ρ).2 ⟨hinv, hbot⟩] at hlt; omega
  · obtain ⟨v, ⟨hinv, hvan⟩, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hge := one_le_sepDeg_of_mem_invariants ρ hinv hvne
    have hne1 : sepDeg ρ v ≠ 1 := fun h1 ↦ ((sepDeg_eq_one_iff ρ v).1 h1) hvan
    have hle := sepDeg_le_reductivityDeg ρ hinv
    omega

/-- **Elmer–Kohls divisibility**: for a finite group `G` in char `p`, `1 < δ(G, V) → p ∣ δ(G, V)`.
-/
theorem prime_dvd_reductivityDeg_of_one_lt [Finite G] {p : ℕ} [CharP K p]
    (h : 1 < reductivityDeg ρ) : p ∣ reductivityDeg ρ := by
  have hne : ρ.invariants ≠ ⊥ := fun hb ↦ by
    rw [reductivityDeg_eq_zero_of_invariants_eq_bot ρ hb] at h; omega
  obtain ⟨v, hv, hvne, heq⟩ := exists_mem_invariants_sepDeg_eq_reductivityDeg ρ hne
  have hvan : v ∈ dualInvariantsVanishing ρ := by
    by_contra hnvan; have h1 := (sepDeg_eq_one_iff ρ v).2 hnvan; omega
  rw [← heq]
  exact prime_dvd_sepDeg_of_mem_dualInvariantsVanishing ρ hv hvan hvne

/-- For a finite group `G` in char `p`, `δ(G, V)` is `0`, `1`, or divisible by `p`. -/
theorem reductivityDeg_eq_zero_or_one_or_prime_dvd [Finite G] {p : ℕ} [CharP K p] :
    reductivityDeg ρ = 0 ∨ reductivityDeg ρ = 1 ∨ p ∣ reductivityDeg ρ := by
  by_cases h0 : reductivityDeg ρ = 0
  · exact Or.inl h0
  · by_cases h1 : reductivityDeg ρ = 1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (prime_dvd_reductivityDeg_of_one_lt ρ (by omega)))

end CharPDivisibility

end GradientAndDivisibility

/-! ### 3. Dade's bound over infinite fields -/

section DadeBound

variable {K G V : Type*} [Field K] [Infinite K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] (ρ : Representation K G V)

/-- **Dade's orbit-norm separation over infinite fields** (no `[Module.Finite K V]`): any nonzero
`v : V` is separated from zero in degree `|G|` by `orbitNormSym φ` for a suitable `φ ∈ V*`. -/
theorem hasHomogeneousInvariantSeparating_card_of_infinite {v : V} (hv : v ≠ 0) :
    HasHomogeneousInvariantSeparating ρ (Nat.card G) v := by
  have := Fintype.ofFinite G
  have hne : ∀ g : G, ρ g⁻¹ v ≠ 0 := fun g h ↦ hv <| by
    have := congrArg (ρ g) h; simpa using this
  obtain ⟨φ, hφ⟩ :=
    Module.exists_dual_forall_apply_ne_zero (K := K) (fun g : G ↦ ρ g⁻¹ v) hne
  exact (hasHomogeneousInvariantSeparating_def _ _ _).2
    ⟨orbitNormSym ρ φ, orbitNormSym_mem_symmetricAlgebraInvariants ρ φ,
      Nat.card_eq_fintype_card (α := G) ▸ orbitNormSym_mem_homogeneousSubmodule ρ φ, by
        rw [lift_eval_orbitNormSym ρ φ v]; exact Finset.prod_ne_zero_iff.2 fun g _ ↦ hφ g⟩

/-- Over an infinite field, every vector `v : V` has `sepDeg v ≤ |G|`. -/
theorem sepDeg_le_card_of_infinite (v : V) : sepDeg ρ v ≤ Nat.card G :=
  (eq_or_ne v 0).elim (fun h ↦ by simp [h]) fun hv ↦
    sepDeg_le_of_hasHomogeneousInvariantSeparating ρ Nat.card_pos
      (hasHomogeneousInvariantSeparating_card_of_infinite ρ hv)

/-- Every representation of a finite group over an infinite field is uniformly zero-separated. -/
theorem isZeroSeparated_of_infinite : IsZeroSeparated ρ :=
  (isZeroSeparated_def _).2 ⟨Nat.card G, fun _ hv ↦
    ⟨Nat.card G, Nat.card_pos, le_rfl, hasHomogeneousInvariantSeparating_card_of_infinite ρ hv⟩⟩

/-- **Dade's bound**: for any finite group `G` and any representation `ρ` over an infinite field `K`
(possibly infinite-dimensional), `γ(G, V) ≤ |G|`. -/
theorem gammaDeg_le_card : gammaDeg ρ ≤ Nat.card G :=
  gammaDeg_le_of_forall_le ρ fun v _ ↦ sepDeg_le_card_of_infinite ρ v

end DadeBound

/-! ### 4. Regular representation and Elmer–Kohls formula -/

section RegularRepresentation

/-- The canonical constant-`1` sum vector `∑ g ∈ G, single g 1` in `MonoidAlgebra R G`. -/
noncomputable def regularSumVec (R G : Type*) [Semiring R] [Finite G] : MonoidAlgebra R G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun _ ↦ (1 : R))

section RegularSumVec

variable {R G : Type*} [Semiring R] [Finite G]

theorem regularSumVec_def :
    regularSumVec R G =
      MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun _ ↦ (1 : R)) := by
  rw [regularSumVec]

@[simp, grind =] theorem coeff_regularSumVec (g : G) : (regularSumVec R G).coeff g = 1 := by
  rw [regularSumVec_def]; rfl

/-- Coordinates of `regularSumVec R G` in `MonoidAlgebra.basis G R` are identically `1`. -/
theorem basis_equivFun_regularSumVec :
    (MonoidAlgebra.basis G R).equivFun (regularSumVec R G) = fun _ ↦ (1 : R) := by
  rw [regularSumVec_def]; rfl

/-- Over a nontrivial semiring and nonempty finite type, `regularSumVec R G ≠ 0`. -/
theorem regularSumVec_ne_zero [Nontrivial R] [Nonempty G] : regularSumVec R G ≠ 0 := fun h ↦ by
  obtain ⟨g⟩ := ‹Nonempty G›
  have hg := congrArg (fun x : MonoidAlgebra R G ↦ x.coeff g) h; simp at hg

end RegularSumVec

section RegularAction

variable {R G : Type*} [CommRing R] [Group G] [Finite G]

/-- The constant-`1` vector `regularSumVec R G` is fixed by the left regular representation. -/
theorem regularSumVec_mem_invariants : regularSumVec R G ∈ (leftRegular R G).invariants := by
  rw [mem_invariants]; intro g; ext h
  rw [coeff_ofMulAction, coeff_regularSumVec, coeff_regularSumVec]

/-- In `MonoidAlgebra.basis G R`, the polynomial action of `leftRegular R G` on
`MvPolynomial G R` is coordinate renaming `rename (g * ·)`. -/
theorem repPolyAction_leftRegular_eq_rename [DecidableEq G] (g : G) :
    repPolyAction (leftRegular R G) (MonoidAlgebra.basis G R) g =
      MvPolynomial.rename (fun x : G ↦ g * x) := by
  have := Fintype.ofFinite G
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [repPolyAction_X_eq_sum, MvPolynomial.rename_X]
  have hterm : ∀ j : G, (MonoidAlgebra.basis G R).equivFun
      (leftRegular R G g⁻¹ (MonoidAlgebra.basis G R j)) i = if j = g * i then (1 : R) else 0 := by
    intro j
    change (leftRegular R G g⁻¹ (MonoidAlgebra.single j (1 : R))).coeff i = _
    rw [ofMulAction_single, smul_eq_mul, MonoidAlgebra.coeff_single]
    by_cases h : g⁻¹ * j = i
    · have hj : j = g * i := by rw [← h, mul_inv_cancel_left]
      simp [hj]
    · have hj : j ≠ g * i := fun hj ↦ h (by rw [hj, inv_mul_cancel_left])
      simp [h, hj]
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]]; simp

end RegularAction

private theorem exists_esymm_eval_ne_zero {K G : Type*} [Field K] [Fintype G] {x : G → K}
    (hx : ∃ g : G, x g ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card G ∧ MvPolynomial.eval x (MvPolynomial.esymm G K k) ≠ 0 := by
  classical
  by_contra h; push Not at h
  obtain ⟨g₀, hg₀⟩ := hx
  have hprod0 : ∏ g : G, (-x g + x g₀) = 0 := Finset.prod_eq_zero (Finset.mem_univ g₀) (by ring)
  have hexpand : ∏ g : G, (-x g + x g₀) = ∑ t ∈ (Finset.univ : Finset G).powerset,
      (-1 : K) ^ t.card * x g₀ ^ (Fintype.card G - t.card) * ∏ g ∈ t, x g := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hsub : (Finset.univ \ t).card = Fintype.card G - t.card := by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 ht), Finset.card_univ]
    have hneg : ∏ g ∈ t, (-x g) = (-1 : K) ^ t.card * ∏ g ∈ t, x g := by
      rw [show (fun g ↦ -x g) = fun g ↦ (-1 : K) * x g from funext fun _ ↦ by ring,
        Finset.prod_mul_distrib, Finset.prod_const]
    rw [Finset.prod_const, hsub, hneg]; ring
  have hgroup : ∑ t ∈ (Finset.univ : Finset G).powerset,
      (-1 : K) ^ t.card * x g₀ ^ (Fintype.card G - t.card) * ∏ g ∈ t, x g =
      ∑ k ∈ Finset.range (Fintype.card G + 1),
        (-1 : K) ^ k * x g₀ ^ (Fintype.card G - k) *
          MvPolynomial.eval x (MvPolynomial.esymm G K k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (Fintype.card G + 1)) fun t _ ↦
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ t))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : (Finset.univ : Finset G).powerset.filter (fun t ↦ t.card = k) =
        (Finset.univ : Finset G).powersetCard k := by ext t; simp [Finset.mem_powersetCard]
    rw [hfilt, MvPolynomial.esymm, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_powersetCard.1 ht).2, map_prod]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have hsum : ∑ k ∈ Finset.range (Fintype.card G + 1),
      (-1 : K) ^ k * x g₀ ^ (Fintype.card G - k) *
        MvPolynomial.eval x (MvPolynomial.esymm G K k) = x g₀ ^ Fintype.card G := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      rw [h k (Nat.pos_of_ne_zero hk0) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), mul_zero]
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
  rw [hexpand, hgroup, hsum] at hprod0
  exact pow_ne_zero (Fintype.card G) hg₀ hprod0

section RegularUpperBound

variable {K G : Type*} [Field K] [Group G] [Finite G]

/-- Every nonzero vector of `leftRegular K G` is separated from zero in degree `1 ≤ d ≤ |G|` over
*any* field `K` (finite or infinite), via elementary symmetric polynomials. -/
theorem hasHomogeneousInvariantSeparating_leftRegular_le_card {v : MonoidAlgebra K G}
    (hv : v ≠ 0) :
    ∃ d, 0 < d ∧ d ≤ Nat.card G ∧ HasHomogeneousInvariantSeparating (leftRegular K G) d v := by
  classical
  have := Fintype.ofFinite G
  have hx : ∃ g : G, (MonoidAlgebra.basis G K).equivFun v g ≠ 0 := by
    by_contra h; push Not at h; exact hv (MonoidAlgebra.ext (Finsupp.ext fun g ↦ h g))
  obtain ⟨k, hkpos, hkle, hne⟩ := exists_esymm_eval_ne_zero (K := K) (G := G) hx
  refine ⟨k, hkpos, Nat.card_eq_fintype_card (α := G) ▸ hkle, ?_⟩
  rw [hasHomogeneousInvariantSeparating_iff_mvPolynomial (leftRegular K G)
    (MonoidAlgebra.basis G K) k v]
  refine ⟨MvPolynomial.esymm G K k, ?_, fun g ↦ ?_, hne⟩
  · rw [MvPolynomial.esymm]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht ↦ ?_
    simpa [(Finset.mem_powersetCard.1 ht).2] using MvPolynomial.IsHomogeneous.prod t
      (fun i ↦ MvPolynomial.X i) (fun _ ↦ 1) fun i _ ↦ MvPolynomial.isHomogeneous_X K i
  · rw [repPolyAction_leftRegular_eq_rename]
    exact MvPolynomial.esymm_isSymmetric G K k (Equiv.mulLeft g)

/-- `leftRegular K G` is uniformly zero-separated over *every* field `K` (finite or infinite). -/
theorem isZeroSeparated_leftRegular : IsZeroSeparated (leftRegular K G) :=
  (isZeroSeparated_def _).2 ⟨Nat.card G, fun _ hv ↦
    hasHomogeneousInvariantSeparating_leftRegular_le_card hv⟩

/-- Over *any* field `K` (finite or infinite), `γ(G, K[G]) ≤ |G|`. -/
theorem gammaDeg_leftRegular_le_card : gammaDeg (leftRegular K G) ≤ Nat.card G :=
  gammaDeg_le_of_forall_le (leftRegular K G) fun _ hv ↦
    let ⟨_, hd, hdle, hs⟩ := hasHomogeneousInvariantSeparating_leftRegular_le_card hv
    (sepDeg_le_of_hasHomogeneousInvariantSeparating (leftRegular K G) hd hs).trans hdle

end RegularUpperBound

section PGroupRegularLowerBound

private theorem sum_orbit_invariant_eq_zero {P : Type*} [Group P] [Finite P] {K : Type*}
    [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p] (hP : IsPGroup p P)
    {α : Type*} [MulAction P α] (c : α → K) :
    ∀ (n : ℕ) (s : Finset α), s.card ≤ n →
      (∀ g : P, ∀ x ∈ s, g • x ∈ s) → (∀ x ∈ s, ∃ g : P, g • x ≠ x) →
      (∀ g : P, ∀ x ∈ s, c (g • x) = c x) → ∑ x ∈ s, c x = 0 := by
  classical
  intro n; induction n with
  | zero => intro s hs _ _ _; rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hs), Finset.sum_empty]
  | succ n ih =>
    intro s hs hstab hnofix hconst
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
    have := Fintype.ofFinite P
    let O : Finset α := Finset.univ.image (fun g : P ↦ g • x₀)
    have hOsub : O ⊆ s := fun _ hy ↦
      let ⟨g, _, h⟩ := Finset.mem_image.1 hy; h ▸ hstab g x₀ hx₀
    have hOgt1 : 1 < O.card := let ⟨g, hg⟩ := hnofix x₀ hx₀
      Finset.one_lt_card.2 ⟨g • x₀, Finset.mem_image.2 ⟨g, Finset.mem_univ g, rfl⟩,
        x₀, Finset.mem_image.2 ⟨1, Finset.mem_univ 1, one_smul P x₀⟩, hg⟩
    have hOeq : (O : Set α) = MulAction.orbit P x₀ := by ext y; simp [O, MulAction.mem_orbit_iff]
    have : Finite (MulAction.orbit P x₀) := by rw [← hOeq]; exact Finset.finite_toSet O
    have hOcard : O.card = Nat.card (MulAction.orbit P x₀) := by
      rw [← hOeq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    obtain ⟨k, hk⟩ := hP.card_orbit x₀
    have hpdvd : p ∣ O.card := by
      rw [hOcard, hk]; rcases k with _ | k
      · rw [pow_zero] at hk; rw [hOcard, hk] at hOgt1; omega
      · exact dvd_pow_self p (Nat.succ_ne_zero k)
    have hsumO : ∑ x ∈ O, c x = 0 := by
      rw [Finset.sum_congr rfl fun y hy ↦
          let ⟨g, _, h⟩ := Finset.mem_image.1 hy; h ▸ hconst g x₀ hx₀,
        Finset.sum_const, nsmul_eq_mul, (CharP.cast_eq_zero_iff K p O.card).2 hpdvd, zero_mul]
    have hsdiff_card : (s \ O).card ≤ n := by
      rw [Finset.card_sdiff_of_subset hOsub]; have := Finset.card_le_card hOsub; omega
    have hsdiff_stab : ∀ g : P, ∀ x ∈ s \ O, g • x ∈ s \ O := fun g x hx ↦ by
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨hstab g x hx.1, fun hmem ↦ hx.2 ?_⟩
      obtain ⟨h, _, heq⟩ := Finset.mem_image.1 hmem
      exact Finset.mem_image.2 ⟨g⁻¹ * h, Finset.mem_univ _, by rw [mul_smul, heq, inv_smul_smul]⟩
    rw [← Finset.sum_sdiff hOsub, hsumO, add_zero]
    exact ih (s \ O) hsdiff_card hsdiff_stab (fun x hx ↦ hnofix x (Finset.sdiff_subset hx))
      (fun g x hx ↦ hconst g x (Finset.sdiff_subset hx))

/-- **Orbit-sum vanishing for finite `p`-groups**: every homogeneous `P`-invariant polynomial
`f : MvPolynomial P K` of degree `0 < d < |P|` over a ring `K` of char `p` vanishes at
`(1, ..., 1)`. -/
theorem eval_one_eq_zero_of_isPGroup_of_lt_card {P : Type*} [Group P] [Finite P] {K : Type*}
    [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p] (hP : IsPGroup p P)
    {d : ℕ} (hdpos : 0 < d) (hdlt : d < Nat.card P) {f : MvPolynomial P K}
    (hfh : MvPolynomial.IsHomogeneous f d)
    (hfP : ∀ g : P, MvPolynomial.rename (fun x : P ↦ g * x) f = f) :
    MvPolynomial.eval (fun _ : P ↦ (1 : K)) f = 0 := by
  classical
  have := Fintype.ofFinite P
  let : MulAction P (P →₀ ℕ) :=
    { smul := fun g m ↦ Finsupp.mapDomain (fun x : P ↦ g * x) m
      one_smul := fun m ↦ by change Finsupp.mapDomain (fun x : P ↦ 1 * x) m = m; simp
      mul_smul := fun g h m ↦ by
        change Finsupp.mapDomain (fun x : P ↦ g * h * x) m =
          Finsupp.mapDomain (fun x : P ↦ g * x) (Finsupp.mapDomain (fun x : P ↦ h * x) m)
        rw [← Finsupp.mapDomain_comp]
        exact congrFun (congrArg Finsupp.mapDomain (funext fun x ↦ mul_assoc g h x)) m }
  have hcoeff : ∀ (g : P) (m : P →₀ ℕ), f.coeff (g • m) = f.coeff m := fun g m ↦ by
    have h1 := congrArg (fun q : MvPolynomial P K ↦ q.coeff (Finsupp.mapDomain (g * ·) m)) (hfP g)
    have hren : (MvPolynomial.rename (fun x : P ↦ g * x) f).coeff
        (Finsupp.mapDomain (fun x : P ↦ g * x) m) = f.coeff m :=
      MvPolynomial.coeff_rename_mapDomain _ (mul_right_injective g) f m
    exact (hren.symm.trans h1).symm
  have hstab : ∀ g : P, ∀ m ∈ f.support, g • m ∈ f.support := fun g m hm ↦ by
    rw [MvPolynomial.mem_support_iff] at hm ⊢; rwa [hcoeff]
  have hnofix : ∀ m ∈ f.support, ∃ g : P, g • m ≠ m := fun m hm ↦ by
    by_contra hfix; push Not at hfix
    have hm_const : ∀ x : P, m x = m 1 := fun x ↦ by
      have heval : (Finsupp.mapDomain (fun y : P ↦ x * y) m) (x * (x⁻¹ * x)) = m (x⁻¹ * x) :=
        Finsupp.mapDomain_apply_of_injective (mul_right_injective x) m (x⁻¹ * x)
      rw [mul_inv_cancel_left, inv_mul_cancel] at heval
      exact (heval.symm.trans (DFunLike.congr_fun (hfix x) x)).symm
    have hdeg : ∑ x : P, m x = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
        hfh (MvPolynomial.mem_support_iff.1 hm)
    have hd_eq : Nat.card P * m 1 = d := by
      rw [← hdeg, Finset.sum_congr rfl fun x _ ↦ hm_const x, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, Nat.card_eq_fintype_card]
    have := Nat.le_of_dvd hdpos ⟨m 1, hd_eq.symm⟩; omega
  rw [MvPolynomial.eval_eq']
  have hev : (∑ m ∈ f.support, f.coeff m * ∏ i : P, (1 : K) ^ m i) =
      ∑ m ∈ f.support, f.coeff m := Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hev]
  exact sum_orbit_invariant_eq_zero hP f.coeff f.support.card f.support le_rfl hstab hnofix
    fun g m _ ↦ hcoeff g m

/-- For a finite `p`-group `P` over any field `K` of char `p`, `ε(P, regularSumVec) = |P|`. -/
theorem sepDeg_leftRegular_sum_eq_card {K P : Type*} [Field K] [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hP : IsPGroup p P) :
    sepDeg (leftRegular K P) (regularSumVec K P) = Nat.card P := by
  classical
  have hinv := regularSumVec_mem_invariants (R := K) (G := P)
  have hne := regularSumVec_ne_zero (R := K) (G := P)
  refine le_antisymm (sepDeg_le_card_of_mem_invariants (leftRegular K P) hinv) ?_
  refine le_sepDeg_of_forall_not (leftRegular K P)
    (let ⟨d, hd, _, hs⟩ := exists_hasHomogeneousInvariantSeparating_of_ne_zero (leftRegular K P) hne
    ⟨d, hd, hs⟩)
    fun d hd hlt hs ↦ ?_
  rw [hasHomogeneousInvariantSeparating_iff_mvPolynomial (leftRegular K P)
    (MonoidAlgebra.basis P K) d (regularSumVec K P)] at hs
  obtain ⟨f, hfh, hfP, hfne⟩ := hs
  have hfP' : ∀ g : P, MvPolynomial.rename (fun x : P ↦ g * x) f = f := fun g ↦ by
    rw [← repPolyAction_leftRegular_eq_rename]; exact hfP g
  rw [basis_equivFun_regularSumVec] at hfne
  exact hfne (eval_one_eq_zero_of_isPGroup_of_lt_card hP hd hlt hfh hfP')

/-- For a finite `p`-group `P` over any field `K` of char `p`, `δ(P, K[P]) = |P|`. -/
theorem reductivityDeg_leftRegular_of_isPGroup {K P : Type*} [Field K] [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hP : IsPGroup p P) :
    reductivityDeg (leftRegular K P) = Nat.card P :=
  le_antisymm (reductivityDeg_le_card (leftRegular K P)) <| by
    rw [← sepDeg_leftRegular_sum_eq_card (K := K) hP]
    exact sepDeg_le_reductivityDeg (leftRegular K P) regularSumVec_mem_invariants

/-- For a finite `p`-group `P` over *any* field `K` of char `p` (finite or infinite!),
`γ(P, K[P]) = |P|`. -/
theorem gammaDeg_leftRegular_of_isPGroup {K P : Type*} [Field K] [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hP : IsPGroup p P) :
    gammaDeg (leftRegular K P) = Nat.card P :=
  le_antisymm gammaDeg_leftRegular_le_card <| by
    rw [← reductivityDeg_leftRegular_of_isPGroup (K := K) hP]
    exact reductivityDeg_le_gammaDeg isZeroSeparated_leftRegular

end PGroupRegularLowerBound

section ElmerKohlsRegular

private noncomputable def rightCosetRetract {G : Type*} [Group G] (H : Subgroup G) (x : G) : H :=
  ⟨x * ((x⁻¹ : G) : G ⧸ H).out, by
    have hq : ((x⁻¹ : G) : G ⧸ H) = ((((x⁻¹ : G) : G ⧸ H).out : G) : G ⧸ H) :=
      (QuotientGroup.out_eq' ((x⁻¹ : G) : G ⧸ H)).symm
    simpa using QuotientGroup.eq.1 hq⟩

private theorem rightCosetRetract_mul {G : Type*} [Group G] (H : Subgroup G) (h : H) (x : G) :
    rightCosetRetract H ((h : G) * x) = h * rightCosetRetract H x := by
  ext
  have hcos : ((((h : G) * x)⁻¹ : G) : G ⧸ H) = ((x⁻¹ : G) : G ⧸ H) := by
    rw [QuotientGroup.eq]
    have : ((h : G) * x) * x⁻¹ = (h : G) := by group
    simp [mul_inv_rev, this]
  change (h : G) * x * ((((h : G) * x)⁻¹ : G) : G ⧸ H).out =
    (h : G) * (x * ((x⁻¹ : G) : G ⧸ H).out)
  rw [hcos, mul_assoc]

private noncomputable def diagRegularMap {R G : Type*} [CommRing R] [Group G] [Finite G]
    (H : Subgroup G) : MonoidAlgebra R H →ₗ[R] MonoidAlgebra R G where
  toFun y := MonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm fun x : G ↦ y.coeff (rightCosetRetract H x))
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

private theorem isIntertwiningMap_diagRegularMap {R G : Type*} [CommRing R] [Group G] [Finite G]
    (H : Subgroup G) :
    IsIntertwiningMap (leftRegular R H) ((leftRegular R G).comp H.subtype)
      (diagRegularMap (R := R) H) := ⟨fun h y ↦ by
  ext x
  change (diagRegularMap (R := R) H (leftRegular R H h y)).coeff x =
    (leftRegular R G (h : G) (diagRegularMap (R := R) H y)).coeff x
  rw [coeff_ofMulAction]
  change (leftRegular R H h y).coeff (rightCosetRetract H x) =
    y.coeff (rightCosetRetract H ((h : G)⁻¹ * x))
  rw [coeff_ofMulAction]; congr 1
  simpa using (rightCosetRetract_mul H h⁻¹ x).symm⟩

private theorem diagRegularMap_regularSumVec {R G : Type*} [CommRing R] [Group G] [Finite G]
    (H : Subgroup G) :
    diagRegularMap (R := R) H (regularSumVec R H) = regularSumVec R G := by
  ext x; simp [diagRegularMap, coeff_regularSumVec]

/-- For any finite group `G`, field `K` of char `p`, and `P : Sylow p G`,
`ε(G, regularSumVec) = |P|`. -/
theorem sepDeg_leftRegular_sum_eq_card_sylow {K G : Type*} [Field K] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] [CharP K p] (P : Sylow p G) :
    sepDeg (leftRegular K G) (regularSumVec K G) = Nat.card P := by
  have hinvG := regularSumVec_mem_invariants (R := K) (G := G)
  have hneG := regularSumVec_ne_zero (R := K) (G := G)
  have hupper := sepDeg_le_card_sylow_of_mem_invariants (leftRegular K G) P hinvG
  have hsepG := exists_hasHomogeneousInvariantSeparating_of_ne_zero (leftRegular K G) hneG
  have hcomp : sepDeg ((leftRegular K G).comp (P : Subgroup G).subtype) (regularSumVec K G) ≤
      sepDeg (leftRegular K G) (regularSumVec K G) :=
    sepDeg_comp_le (leftRegular K G) (P : Subgroup G).subtype
      (let ⟨d, hd, _, hs⟩ := hsepG; ⟨d, hd, hs⟩)
  have hdiag : sepDeg (leftRegular K P) (regularSumVec K P) ≤
      sepDeg ((leftRegular K G).comp (P : Subgroup G).subtype) (regularSumVec K G) := by
    let f : IntertwiningMap (leftRegular K P) ((leftRegular K G).comp (P : Subgroup G).subtype) :=
      { toLinearMap := diagRegularMap (R := K) (P : Subgroup G)
        isIntertwining' := fun g ↦
          LinearMap.ext ((isIntertwiningMap_diagRegularMap (P : Subgroup G)).isIntertwining g) }
    have hfv : f (regularSumVec K P) = regularSumVec K G :=
      diagRegularMap_regularSumVec (P : Subgroup G)
    have hsepP : ∃ d, 0 < d ∧ HasHomogeneousInvariantSeparating
        ((leftRegular K G).comp (P : Subgroup G).subtype) d (f (regularSumVec K P)) := by
      rw [hfv]; obtain ⟨d, hd, _, hs⟩ := hsepG
      exact ⟨d, hd, hasHomogeneousInvariantSeparating_comp (leftRegular K G) _ hs⟩
    have hle := sepDeg_le_of_intertwiningMap f hsepP
    rwa [hfv] at hle
  have hlow : Nat.card P ≤ sepDeg (leftRegular K G) (regularSumVec K G) := by
    rw [← sepDeg_leftRegular_sum_eq_card (K := K) P.isPGroup]
    exact hdiag.trans hcomp
  exact le_antisymm hupper hlow

/-- **Elmer–Kohls regular-representation formula**: for any finite group `G`, any field `K` of char
`p` (finite or infinite), and any `P : Sylow p G`, `δ(G, K[G]) = |P|`. -/
theorem reductivityDeg_leftRegular {K G : Type*} [Field K] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] [CharP K p] (P : Sylow p G) :
    reductivityDeg (leftRegular K G) = Nat.card P :=
  le_antisymm (reductivityDeg_le_card_sylow (leftRegular K G) P) <| by
    rw [← sepDeg_leftRegular_sum_eq_card_sylow (K := K) P]
    exact sepDeg_le_reductivityDeg (leftRegular K G) regularSumVec_mem_invariants

end ElmerKohlsRegular

end RegularRepresentation

/-! ### 5. Concrete witnesses on nontrivial finite groups -/

section Witnesses

/-- Modular `p`-group witness over `ZMod 2`: `leftRegular (ZMod 2) (Multiplicative (ZMod 2))`
satisfies `δ = γ = 2`. -/
private theorem leftRegular_zmod2_witness :
    reductivityDeg (leftRegular (ZMod 2) (Multiplicative (ZMod 2))) = 2 ∧
      gammaDeg (leftRegular (ZMod 2) (Multiplicative (ZMod 2))) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hP : IsPGroup 2 (Multiplicative (ZMod 2)) :=
    isPGroup_iff_card_dvd_pow.2 ⟨1, by rw [hcard, pow_one]⟩
  exact ⟨(reductivityDeg_leftRegular_of_isPGroup hP).trans hcard,
    (gammaDeg_leftRegular_of_isPGroup hP).trans hcard⟩

/-- Non-`p`-group, vanishing-locus, Maschke, and Dade witnesses for `S₃ = Equiv.Perm (Fin 3)`
(order `6 = 2 · 3`): `δ = 2` over `ZMod 2`, `regularSumVec ∈ dualInvariantsVanishing`, `δ = 3` over
`ZMod 3`, `δ = 1` and `γ ≤ 6` over `ℚ`. -/
private theorem leftRegular_perm3_witness :
    reductivityDeg (leftRegular (ZMod 2) (Equiv.Perm (Fin 3))) = 2 ∧
      regularSumVec (ZMod 2) (Equiv.Perm (Fin 3)) ∈
        dualInvariantsVanishing (leftRegular (ZMod 2) (Equiv.Perm (Fin 3))) ∧
      reductivityDeg (leftRegular (ZMod 3) (Equiv.Perm (Fin 3))) = 3 ∧
      reductivityDeg (leftRegular ℚ (Equiv.Perm (Fin 3))) = 1 ∧
      gammaDeg (leftRegular ℚ (Equiv.Perm (Fin 3))) ≤ 6 := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hfac6 : (6 : ℕ).factorization = (2 : ℕ).factorization + (3 : ℕ).factorization := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.factorization_mul (by decide) (by decide)]
  have h2 : reductivityDeg (leftRegular (ZMod 2) (Equiv.Perm (Fin 3))) = 2 ∧
      regularSumVec (ZMod 2) (Equiv.Perm (Fin 3)) ∈
        dualInvariantsVanishing (leftRegular (ZMod 2) (Equiv.Perm (Fin 3))) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (Equiv.Perm (Fin 3))))
    have hP : Nat.card P = 2 := by
      rw [P.card_eq_multiplicity, hcard, hfac6]
      simp [Nat.prime_two.factorization, Nat.prime_three.factorization]
    refine ⟨(reductivityDeg_leftRegular P).trans hP, by_contra fun hn ↦ ?_⟩
    have h1 := (sepDeg_eq_one_iff (leftRegular (ZMod 2) (Equiv.Perm (Fin 3))) _).2 hn
    have h2' := (sepDeg_leftRegular_sum_eq_card_sylow (K := ZMod 2) P).trans hP
    omega
  have h3 : reductivityDeg (leftRegular (ZMod 3) (Equiv.Perm (Fin 3))) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 (Equiv.Perm (Fin 3))))
    rw [reductivityDeg_leftRegular P, P.card_eq_multiplicity, hcard, hfac6]
    simp [Nat.prime_two.factorization, Nat.prime_three.factorization]
  have hQ1 : reductivityDeg (leftRegular ℚ (Equiv.Perm (Fin 3))) = 1 := by
    refine (reductivityDeg_eq_one_iff_invariants_ne_bot
      (leftRegular ℚ (Equiv.Perm (Fin 3))) (Nat.cast_ne_zero.2 Nat.card_pos.ne')).2 fun hb ↦ ?_
    exact regularSumVec_ne_zero (R := ℚ) (G := Equiv.Perm (Fin 3))
      ((Submodule.mem_bot ℚ).1 (hb ▸ regularSumVec_mem_invariants))
  exact ⟨h2.1, h2.2, h3, hQ1,
    (gammaDeg_le_card (leftRegular ℚ (Equiv.Perm (Fin 3)))).trans hcard.le⟩

end Witnesses

end PaperLib.Representation
