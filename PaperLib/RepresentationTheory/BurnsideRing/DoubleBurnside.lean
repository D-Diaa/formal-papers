/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BurnsideRing.BifreeBiset
public import PaperLib.RepresentationTheory.BurnsideRing.Fibered.Subcharacter
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Double Burnside Modules, Bifree Subgroups, and Opposite Biset Duality

This module formalizes bifree subgroups of $T \times S$, their twisted-diagonal classification and
coordinate-swap involution, the $(T \times S)$-conjugacy quotient $\mathcal{B}(T, S)$, its
comparison with injective subcharacter orbits in $S \backslash \mathcal{M}_S^T$, and the double
Burnside module $B(T, S)_R$ over a semiring $R$ (with augmentation when $R$ is commutative), in
namespace `PaperLib.RepresentationTheory.BurnsideRing`:

1. **Bifree subgroups and twisted diagonals (`IsBifreeSubgroup`,
   `isBifreeSubgroup_iff_exists_twistedDiagonalSubgroup`)**: trivial intersection with
   $T \times \{1\}$ and $\{1\} \times S$, injectivity of both coordinate projections, equivalence
   with injectivity of $\varphi : P \to^* T$ on $\Delta(P, \varphi)$, Bouc's subgroup
   characterization $L = \Delta(P, \varphi)$, and subgroup-order divisibility
   $\lvert L \rvert \mid \lvert T \rvert$ with quotient $[T : \mathrm{pr}_1(L)]$.
2. **Opposite biset isomorphism and coordinate swap (`oppositeBisetEquiv`, `prodSwap`,
   `TransitiveBifreeClass`)**: the canonical $(S, T)$-biset isomorphism
   $(T \times_{(P, \varphi)} S)^{\mathrm{op}} \xrightarrow{\sim}
   S \times_{(\varphi(P), \varphi^{-1})} T$, the coordinate-swap involution
   $L \mapsto L^{\mathrm{op}}$ preserving bifreeness and conjugacy with
   $\Delta(P, \varphi)^{\mathrm{op}} = \Delta(\varphi(P), \varphi^{-1})$, the
   $(T \times S)$-conjugacy quotient `TransitiveBifreeClass` ($\mathcal{B}(T, S)$) with its
   self-inverse equivalence `TransitiveBifreeClass.oppositeEquiv`, its injective embedding into
   `OrbitType (T × S)`, and its conjugacy-invariant cardinality factoring through `OrbitType.card`.
3. **Subcharacter-orbit comparison (`TransitiveBifreeClass.ofInjectiveSubcharacterOrbit`,
   `TransitiveBifreeClass.subgroupCard_ofInjectiveSubcharacterOrbit`,
   `TransitiveBifreeClass.equivInjectiveSubcharacterOrbit`)**: canonical surjection from injective
   $T$-subcharacter orbits in $S \backslash \mathcal{M}_S^T$ onto $\mathcal{B}(T, S)$ matching
   `TransitiveBifreeClass.subgroupCard` with `RepresentationTheory.SubcharacterOrbit.subgroupCard`,
   bijectivity when $T$ is commutative, and an explicit counterexample to injectivity on $S_3$
   when $T$ is non-abelian.
4. **Double Burnside module and augmentation (`DoubleBurnsideGroup`,
   `doubleBurnsideOppositeLinearEquiv`, `burnsideAugmentationHom`)**: the free $R$-module
   $\bigoplus_{[L] \in \mathcal{B}(T, S)} R \cdot [L]$, its involutive $R$-linear opposite
   isomorphism $B(T, S)_R \simeq_R B(S, T)_R$, the Burnside augmentation homomorphism
   $\varepsilon_{T, S} : B(T, S)_R \to+ R$ (for a commutative semiring $R$) sending
   $r \cdot [L] \mapsto r \cdot (\lvert T \rvert / \lvert L \rvert)$, and concrete examples on
   $S_3$.

All definitions and results below live in namespace `PaperLib.RepresentationTheory.BurnsideRing`.

## Main definitions

* `IsBifreeSubgroup`: typeclass of bifree subgroups of $T \times S$.
* `injRangeInvHom`: inverse homomorphism $\varphi^{-1} : \varphi(P) \to^* T$ for an injective
  homomorphism $\varphi : P \to^* S$.
* `prodSwap`: coordinate-swap subgroup $L^{\mathrm{op}} \le S \times T$.
* `oppositeBisetEquiv`: canonical bijection $(T \times_{(P, \varphi)} S)^{\mathrm{op}}
  \xrightarrow{\sim} S \times_{(\varphi(P), \varphi^{-1})} T$.
* `bifreeConjSetoid`, `TransitiveBifreeClass`, `TransitiveBifreeClass.oppositeEquiv`,
  `TransitiveBifreeClass.toOrbitType`, `TransitiveBifreeClass.subgroupCard`:
  $(T \times S)$-conjugacy classes $\mathcal{B}(T, S)$, opposite involution, orbit-type
  embedding, and subgroup cardinality.
* `TransitiveBifreeClass.IsInjectiveSubcharacterOrbit`,
  `TransitiveBifreeClass.ofInjectiveSubcharacterOrbit`,
  `TransitiveBifreeClass.equivInjectiveSubcharacterOrbit`: comparison map from injective
  $T$-subcharacter orbits of $S$ to $\mathcal{B}(T, S)$.
* `DoubleBurnsideGroup`, `doubleBurnsideOppositeLinearEquiv`, `burnsideAugmentationHom`: the
  double Burnside module $B(T, S)_R$, $R$-linear opposite isomorphism, and Burnside augmentation
  homomorphism (for a commutative semiring $R$).

## Main results

* `isBifreeSubgroup_twistedDiagonalSubgroup_iff`,
  `isBifreeSubgroup_iff_exists_twistedDiagonalSubgroup`: twisted-diagonal classification of bifree
  subgroups of $T \times S$.
* `isBisetEquiv_oppositeBisetEquiv`, `prodSwap_twistedDiagonalSubgroup`, `isConjugate_prodSwap`:
  opposite $(S, T)$-biset isomorphism and coordinate-swap invariance of bifreeness and conjugacy.
* `IsBifreeSubgroup.card_dvd_card_left`, `IsBifreeSubgroup.card_div_eq_index_map_fst`: Lagrange
  divisibility $\lvert L \rvert \mid \lvert T \rvert$ and index formula.
* `TransitiveBifreeClass.opposite_ofTwistedDiagonal`, `TransitiveBifreeClass.opposite_opposite`,
  `TransitiveBifreeClass.injective_toOrbitType`,
  `TransitiveBifreeClass.subgroupCard_ofTwistedDiagonal`,
  `TransitiveBifreeClass.subgroupCard_dvd_card`: opposite duality, orbit-type injectivity, and
  cardinality bounds on $\mathcal{B}(T, S)$.
* `TransitiveBifreeClass.subgroupCard_ofInjectiveSubcharacterOrbit`,
  `TransitiveBifreeClass.subgroupCard_eq_subcharacterOrbit_subgroupCard`,
  `TransitiveBifreeClass.exists_ne_ofInjectiveSubcharacterOrbit_eq_perm_fin3`: comparison between
  `TransitiveBifreeClass` and `RepresentationTheory.SubcharacterOrbit`, bijectivity for
  commutative $T$, and non-injectivity on $S_3$.
* `doubleBurnsideOppositeLinearEquiv_opposite`, `burnsideAugmentationHom_single_mk`,
  `burnsideAugmentationHom_single_ofTwistedDiagonal`, `isBifreeSubgroup_diag_perm_fin3`,
  `not_isBifreeSubgroup_trivialHom_perm_fin3`,
  `exists_ne_and_isConjugate_bifreeSubgroup_perm_fin3`, `not_isConjugate_bot_diag_perm_fin3`:
  opposite involution, augmentation evaluation, and concrete examples on $S_3$.

## References

* S. Bouc, *Biset Functors for Finite Groups* (2010), Lecture Notes in Mathematics 1990, Chapter 2,
  §§2.2–2.3, doi:10.1007/978-3-642-11297-3, ISBN 978-3-642-11296-6.
* S. Bouc, *Foncteurs d'ensembles munis d'une double action* (1996), Journal of Algebra 183(3),
  664–736.
* R. Boltje and O. Coşkun, *Fibered biset functors* (2018), Advances in Mathematics 339.

## Tags

double Burnside module, bifree subgroup, twisted diagonal, opposite biset, subcharacter orbit
-/

public section

namespace PaperLib.RepresentationTheory.BurnsideRing

open scoped Pointwise
open MulAction

/-! ### Bifree subgroups of $T \times S$ and twisted diagonals -/

/-- A subgroup $L \le T \times S$ is *bifree* if it intersects both factor slices
$T \times \{1\}$ and $\{1\} \times S$ trivially, equivalently if both coordinate projections
$L \to T$ and $L \to S$ are injective. -/
@[mk_iff]
class IsBifreeSubgroup {T S : Type*} [Group T] [Group S] (L : Subgroup (T × S)) : Prop where
  /-- Triviality of the left factor slice $L \cap (T \times \{1\})$. -/
  fst_eq_one_of_mem : ∀ ⦃t : T⦄, (t, (1 : S)) ∈ L → t = 1
  /-- Triviality of the right factor slice $L \cap (\{1\} \times S)$. -/
  snd_eq_one_of_mem : ∀ ⦃s : S⦄, ((1 : T), s) ∈ L → s = 1

section ProjectionsAndSwap

variable {T S : Type*} [Group T] [Group S]

/-- For a bifree subgroup $L \le T \times S$, the first-coordinate projection $L \to^* T$ is
injective. -/
theorem IsBifreeSubgroup.injective_fst_subtype (L : Subgroup (T × S)) [IsBifreeSubgroup L] :
    Function.Injective ((MonoidHom.fst T S).comp L.subtype) := by
  intro x y hxy
  dsimp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_fst] at hxy
  have hmem : ((1 : T), x.1.2⁻¹ * y.1.2) ∈ L := by
    have h1 : (x.1.1⁻¹ * y.1.1, x.1.2⁻¹ * y.1.2) ∈ L := (x⁻¹ * y).2
    rwa [inv_mul_eq_one.mpr hxy] at h1
  exact Subtype.ext (Prod.ext hxy (inv_mul_eq_one.mp (IsBifreeSubgroup.snd_eq_one_of_mem hmem)))

/-- For a bifree subgroup $L \le T \times S$, the second-coordinate projection $L \to^* S$ is
injective. -/
theorem IsBifreeSubgroup.injective_snd_subtype (L : Subgroup (T × S)) [IsBifreeSubgroup L] :
    Function.Injective ((MonoidHom.snd T S).comp L.subtype) := by
  intro x y hxy
  dsimp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_snd] at hxy
  have hmem : (x.1.1⁻¹ * y.1.1, (1 : S)) ∈ L := by
    have h1 : (x.1.1⁻¹ * y.1.1, x.1.2⁻¹ * y.1.2) ∈ L := (x⁻¹ * y).2
    rwa [inv_mul_eq_one.mpr hxy] at h1
  exact Subtype.ext (Prod.ext (inv_mul_eq_one.mp (IsBifreeSubgroup.fst_eq_one_of_mem hmem)) hxy)

/-- The inverse homomorphism $\varphi^{-1} : \varphi(P) \to^* T$ for a subgroup $P \le T$ and an
injective homomorphism $\varphi : P \to^* S$. -/
noncomputable def injRangeInvHom (P : Subgroup T) {φ : P →* S} (hφ : Function.Injective φ) :
    φ.range →* T :=
  P.subtype.comp (MonoidHom.ofInjective hφ).symm.toMonoidHom

/-- Unfolding `injRangeInvHom`. -/
lemma rangeInvHom_def (P : Subgroup T) {φ : P →* S} (hφ : Function.Injective φ) :
    injRangeInvHom P hφ = P.subtype.comp (MonoidHom.ofInjective hφ).symm.toMonoidHom := by
  rfl

/-- Evaluating `injRangeInvHom` on $\varphi(u) \in \varphi(P)$ recovers $u \in T$. -/
@[simp, grind =]
lemma rangeInvHom_apply_coe (P : Subgroup T) {φ : P →* S} (hφ : Function.Injective φ) (u : P) :
    injRangeInvHom P hφ ⟨φ u, ⟨u, rfl⟩⟩ = u.1 :=
  congr_arg Subtype.val ((MonoidHom.ofInjective hφ).symm_apply_apply u)

/-- For an injective homomorphism $\varphi : P \to^* S$, `injRangeInvHom` is injective. -/
theorem injective_rangeInvHom (P : Subgroup T) {φ : P →* S} (hφ : Function.Injective φ) :
    Function.Injective (injRangeInvHom P hφ) :=
  Subtype.val_injective.comp (MonoidHom.ofInjective hφ).symm.injective

/-- Coordinate-swap operation $L \mapsto L^{\mathrm{op}} := \{(s, t) \in S \times T \mid
(t, s) \in L\}$ on subgroups of $T \times S$. -/
def prodSwap (L : Subgroup (T × S)) : Subgroup (S × T) :=
  L.map (MulEquiv.prodComm : T × S ≃* S × T).toMonoidHom

/-- Unfolding `prodSwap`. -/
lemma prodSwap_def (L : Subgroup (T × S)) :
    prodSwap L = L.map (MulEquiv.prodComm : T × S ≃* S × T).toMonoidHom := by
  rfl

/-- Membership in `prodSwap`: $(s, t) \in L^{\mathrm{op}} \iff (t, s) \in L$. -/
@[simp, grind =]
lemma mem_prodSwap_iff (L : Subgroup (T × S)) (q : S × T) :
    q ∈ prodSwap L ↔ (q.2, q.1) ∈ L := by
  rcases q with ⟨s, t⟩
  simp [prodSwap]

/-- Coordinate swap on subgroups of $T \times S$ is a strict involution:
$(L^{\mathrm{op}})^{\mathrm{op}} = L$. -/
@[simp, grind =]
theorem prodSwap_prodSwap (L : Subgroup (T × S)) :
    prodSwap (prodSwap L) = L := by
  ext ⟨t, s⟩
  simp

/-- Coordinate swap preserves bifreeness of subgroups. -/
lemma IsBifreeSubgroup.prodSwap {L : Subgroup (T × S)} (hL : IsBifreeSubgroup L) :
    IsBifreeSubgroup (prodSwap L) where
  fst_eq_one_of_mem _ hs := hL.snd_eq_one_of_mem (by simpa using hs)
  snd_eq_one_of_mem _ ht := hL.fst_eq_one_of_mem (by simpa using ht)

/-- Typeclass instance propagating `IsBifreeSubgroup` across `prodSwap`. -/
instance prodSwap_isBifreeSubgroup (L : Subgroup (T × S)) [IsBifreeSubgroup L] :
    IsBifreeSubgroup (prodSwap L) :=
  (inferInstance : IsBifreeSubgroup L).prodSwap

/-- Coordinate swap preserves subgroup conjugacy. -/
theorem isConjugate_prodSwap {L₁ L₂ : Subgroup (T × S)}
    (h : Subgroup.IsConjugate L₁ L₂) :
    Subgroup.IsConjugate (prodSwap L₁) (prodSwap L₂) := by
  rcases Subgroup.isConjugate_iff.mp h with ⟨⟨a, b⟩, rfl⟩
  refine Subgroup.isConjugate_iff.mpr ⟨(b, a), ?_⟩
  ext ⟨s, t⟩
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]

private lemma range_fst_comp_subtype_eq_map_fst (L : Subgroup (T × S)) :
    ((MonoidHom.fst T S).comp L.subtype).range = L.map (MonoidHom.fst T S) := by
  ext t
  simp [MonoidHom.mem_range, Subgroup.mem_map]

/-- For a bifree subgroup $L \le T \times S$, $\lvert L \rvert$ equals the cardinality of its
first-coordinate projection $\mathrm{pr}_1(L) \le T$. -/
theorem IsBifreeSubgroup.card_eq_card_map_fst (L : Subgroup (T × S)) [IsBifreeSubgroup L] :
    Nat.card L = Nat.card (L.map (MonoidHom.fst T S)) := by
  rw [← range_fst_comp_subtype_eq_map_fst]
  exact Nat.card_congr (MonoidHom.ofInjective (IsBifreeSubgroup.injective_fst_subtype L)).toEquiv

/-- For every bifree subgroup $L \le T \times S$, $\lvert L \rvert$ divides $\lvert T \rvert$. -/
theorem IsBifreeSubgroup.card_dvd_card_left (L : Subgroup (T × S)) [IsBifreeSubgroup L] :
    Nat.card L ∣ Nat.card T := by
  rw [IsBifreeSubgroup.card_eq_card_map_fst L]
  exact Subgroup.card_subgroup_dvd_card (L.map (MonoidHom.fst T S))

/-- For a bifree subgroup $L \le T \times S$ with $T$ finite, $\lvert T \rvert / \lvert L \rvert$
equals the subgroup index $[T : \mathrm{pr}_1(L)]$. -/
theorem IsBifreeSubgroup.card_div_eq_index_map_fst [Finite T] (L : Subgroup (T × S))
    [IsBifreeSubgroup L] :
    Nat.card T / Nat.card L = (L.map (MonoidHom.fst T S)).index := by
  rw [IsBifreeSubgroup.card_eq_card_map_fst L,
    ← Subgroup.index_mul_card (L.map (MonoidHom.fst T S)),
    Nat.mul_div_cancel _ Nat.card_pos]

end ProjectionsAndSwap

/-! ### Twisted-diagonal classification and opposite biset duality -/

section TwistedDiagonalAndOpposite

variable {T S : Type*} [Group T] [Group S]

/-- Two standard transitive $(T, S)$-bisets $T \times_{(P, \varphi)} S$ and
$T \times_{(Q, \psi)} S$ are isomorphic as $(T, S)$-bisets if and only if their twisted diagonal
subgroups $\Delta(P, \varphi)$ and $\Delta(Q, \psi)$ are conjugate in $T \times S$. -/
theorem exists_isBisetEquiv_transitiveBifreeBiset_iff_isConjugate (P Q : Subgroup S)
    (φ : P →* T) (ψ : Q →* T) :
    Nonempty {e : TransitiveBifreeBiset P φ ≃ TransitiveBifreeBiset Q ψ // IsBisetEquiv T S e} ↔
      Subgroup.IsConjugate (twistedDiagonalSubgroup P φ) (twistedDiagonalSubgroup Q ψ) := by
  rw [exists_isBisetEquiv_transitiveBifreeBiset_iff_exists_map_conj, Subgroup.isConjugate_iff]
  refine exists_congr fun g ↦ ?_
  rw [Subgroup.pointwise_smul_def]
  rfl

/-- Passing to opposite bisets transports a $(T, S)$-biset isomorphism $U \simeq V$ to an
$(S, T)$-biset isomorphism $U^{\mathrm{op}} \simeq V^{\mathrm{op}}$. -/
lemma isBisetEquiv_oppositeBiset_map {U V : Type*} [MulAction T U] [MulAction Sᵐᵒᵖ U]
    [MulAction T V] [MulAction Sᵐᵒᵖ V] {e : U ≃ V} (he : IsBisetEquiv T S e) :
    IsBisetEquiv S T (((OppositeBiset.equiv U).trans e).trans (OppositeBiset.equiv V).symm) := by
  rw [isBisetEquiv_iff] at he ⊢
  exact ⟨fun s u ↦ by ext; simpa using he.2 s⁻¹ u.unop,
    fun t u ↦ by ext; simpa using he.1 t⁻¹ u.unop⟩

/-- The twisted diagonal subgroup $\Delta(P, \varphi) \le T \times S$ is bifree if and only if
$\varphi : P \to^* T$ is injective. -/
theorem isBifreeSubgroup_twistedDiagonalSubgroup_iff (P : Subgroup S) (φ : P →* T) :
    IsBifreeSubgroup (twistedDiagonalSubgroup P φ) ↔ Function.Injective φ := by
  rw [isBifreeSubgroup_iff]
  refine ⟨fun ⟨_, hsnd⟩ u₁ u₂ hu ↦ ?_, fun hφ ↦ ⟨?_, ?_⟩⟩
  · have hmem : ((1 : T), u₁.1⁻¹ * u₂.1) ∈ twistedDiagonalSubgroup P φ := by
      rw [mem_twistedDiagonalSubgroup_iff]
      exact ⟨u₁⁻¹ * u₂, by simp [map_mul, map_inv, hu], rfl⟩
    exact Subtype.ext (inv_mul_eq_one.mp (hsnd hmem))
  · intro t ht
    rcases (mem_twistedDiagonalSubgroup_iff P φ (t, 1)).mp ht with ⟨u, rfl, hu2⟩
    have hu : u = 1 := Subtype.ext hu2.symm
    rw [hu, map_one]
  · intro s hs
    rcases (mem_twistedDiagonalSubgroup_iff P φ (1, s)).mp hs with ⟨u, hu1, rfl⟩
    have hu : u = 1 := hφ (hu1.symm.trans (map_one φ).symm)
    rw [hu, Subgroup.coe_one]

/-- When $\varphi : P \to^* T$ is injective, $\Delta(P, \varphi)$ is a bifree subgroup of
$T \times S$. -/
theorem isBifreeSubgroup_twistedDiagonalSubgroup (P : Subgroup S) {φ : P →* T}
    (hφ : Function.Injective φ) : IsBifreeSubgroup (twistedDiagonalSubgroup P φ) :=
  (isBifreeSubgroup_twistedDiagonalSubgroup_iff P φ).mpr hφ

/-- Canonical bijection $(T \times_{(P, \varphi)} S)^{\mathrm{op}} \xrightarrow{\sim}
S \times_{(\varphi(P), \varphi^{-1})} T$ sending $[a, b]^{\mathrm{op}}$ to $[b^{-1}, a^{-1}]$ for
a subgroup $P \le S$ and an injective homomorphism $\varphi : P \to^* T$. -/
noncomputable def oppositeBisetEquiv (P : Subgroup S) {φ : P →* T}
    (hφ : Function.Injective φ) :
    OppositeBiset (TransitiveBifreeBiset P φ) ≃
      TransitiveBifreeBiset φ.range (injRangeInvHom P hφ) where
  toFun x := Quotient.liftOn x.unop
    (fun p : T × S ↦ TransitiveBifreeBiset.mk φ.range (injRangeInvHom P hφ) p.2⁻¹ p.1⁻¹)
    (fun x₁ x₂ hp ↦ by
      rcases (TransitiveBifreeBiset.mk_eq_mk_iff P φ x₁.1 x₂.1 x₁.2 x₂.2).mp
        (by rw [TransitiveBifreeBiset.mk_def, TransitiveBifreeBiset.mk_def]
            exact Quotient.sound hp) with ⟨u, hu1, hu2⟩
      rw [TransitiveBifreeBiset.mk_eq_mk_iff]
      refine ⟨⟨φ u, ⟨u, rfl⟩⟩, ?_, ?_⟩
      · rw [rangeInvHom_apply_coe, hu2, mul_inv_rev, inv_inv]
      · rw [hu1, mul_inv_rev])
  invFun y := OppositeBiset.ofBiset (Quotient.liftOn y
    (fun q : S × T ↦ TransitiveBifreeBiset.mk P φ q.2⁻¹ q.1⁻¹)
    (fun q₁ q₂ hq ↦ by
      rcases (TransitiveBifreeBiset.mk_eq_mk_iff φ.range (injRangeInvHom P hφ)
        q₁.1 q₂.1 q₁.2 q₂.2).mp
        (by rw [TransitiveBifreeBiset.mk_def, TransitiveBifreeBiset.mk_def]
            exact Quotient.sound hq) with ⟨v, hv1, hv2⟩
      obtain ⟨u, hu⟩ := v.2
      have hv : v = ⟨φ u, ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
      rw [TransitiveBifreeBiset.mk_eq_mk_iff]
      refine ⟨u, ?_, ?_⟩
      · rw [hv2, ← hu, mul_inv_rev, inv_inv]
      · rw [hv1, hv, rangeInvHom_apply_coe, mul_inv_rev]))
  left_inv x := by
    cases x with | ofBiset q =>
    refine congr_arg OppositeBiset.ofBiset (TransitiveBifreeBiset.ind (fun a b ↦ ?_) q)
    rw [TransitiveBifreeBiset.mk_def]
    exact congr_arg₂ (TransitiveBifreeBiset.mk P φ) (inv_inv a) (inv_inv b)
  right_inv y := TransitiveBifreeBiset.ind (fun s t ↦ by
    rw [TransitiveBifreeBiset.mk_def]
    exact congr_arg₂ (TransitiveBifreeBiset.mk φ.range (injRangeInvHom P hφ))
      (inv_inv s) (inv_inv t)) y

/-- Unfolding `oppositeBisetEquiv` on an element `x`. -/
lemma oppositeBisetEquiv_def (P : Subgroup S) {φ : P →* T} (hφ : Function.Injective φ)
    (x : OppositeBiset (TransitiveBifreeBiset P φ)) :
    oppositeBisetEquiv P hφ x =
      Quotient.liftOn x.unop
        (fun p : T × S ↦
          TransitiveBifreeBiset.mk φ.range (injRangeInvHom P hφ) p.2⁻¹ p.1⁻¹)
        (fun x₁ x₂ hp ↦ by
          rcases (TransitiveBifreeBiset.mk_eq_mk_iff P φ x₁.1 x₂.1 x₁.2 x₂.2).mp
            (by rw [TransitiveBifreeBiset.mk_def, TransitiveBifreeBiset.mk_def]
                exact Quotient.sound hp) with ⟨u, hu1, hu2⟩
          rw [TransitiveBifreeBiset.mk_eq_mk_iff]
          exact ⟨⟨φ u, ⟨u, rfl⟩⟩,
            by rw [rangeInvHom_apply_coe, hu2, mul_inv_rev, inv_inv],
            by rw [hu1, mul_inv_rev]⟩) := by
  rfl

/-- Evaluating `oppositeBisetEquiv` on $[a, b]^{\mathrm{op}}$ gives $[b^{-1}, a^{-1}]$. -/
@[simp, grind =]
lemma oppositeBisetEquiv_ofBiset_mk (P : Subgroup S) {φ : P →* T} (hφ : Function.Injective φ)
    (a : T) (b : S) :
    oppositeBisetEquiv P hφ (OppositeBiset.ofBiset (TransitiveBifreeBiset.mk P φ a b)) =
      TransitiveBifreeBiset.mk φ.range (injRangeInvHom P hφ) b⁻¹ a⁻¹ := by
  rw [TransitiveBifreeBiset.mk_def]
  rfl

/-- Evaluating `(oppositeBisetEquiv P hφ).symm` on $[s, t]$ gives $[t^{-1}, s^{-1}]^{\mathrm{op}}$.
-/
@[simp, grind =]
lemma oppositeBisetEquiv_symm_mk (P : Subgroup S) {φ : P →* T} (hφ : Function.Injective φ)
    (s : S) (t : T) :
    (oppositeBisetEquiv P hφ).symm
      (TransitiveBifreeBiset.mk φ.range (injRangeInvHom P hφ) s t) =
      OppositeBiset.ofBiset (TransitiveBifreeBiset.mk P φ t⁻¹ s⁻¹) := by
  rw [TransitiveBifreeBiset.mk_def]
  rfl

/-- For an injective homomorphism $\varphi : P \to^* T$, `oppositeBisetEquiv` is an isomorphism of
$(S, T)$-bisets between $(T \times_{(P, \varphi)} S)^{\mathrm{op}}$ and
$S \times_{(\varphi(P), \varphi^{-1})} T$. -/
theorem isBisetEquiv_oppositeBisetEquiv (P : Subgroup S) {φ : P →* T}
    (hφ : Function.Injective φ) : IsBisetEquiv S T (oppositeBisetEquiv P hφ) := by
  rw [isBisetEquiv_iff]
  refine ⟨fun s ⟨q⟩ ↦ ?_, fun t ⟨q⟩ ↦ ?_⟩
  · induction q using TransitiveBifreeBiset.ind with
    | mk a b =>
      have hlhs : s • OppositeBiset.ofBiset (TransitiveBifreeBiset.mk P φ a b) =
          OppositeBiset.ofBiset (TransitiveBifreeBiset.mk P φ a (b * s⁻¹)) := by
        ext
        simp
      rw [hlhs, oppositeBisetEquiv_ofBiset_mk, oppositeBisetEquiv_ofBiset_mk,
        TransitiveBifreeBiset.left_smul_mk, mul_inv_rev, inv_inv]
  · induction q using TransitiveBifreeBiset.ind with
    | mk a b =>
      have hlhs : MulOpposite.op t • OppositeBiset.ofBiset (TransitiveBifreeBiset.mk P φ a b) =
          OppositeBiset.ofBiset (TransitiveBifreeBiset.mk P φ (t⁻¹ * a) b) := by
        ext
        simp
      rw [hlhs, oppositeBisetEquiv_ofBiset_mk, oppositeBisetEquiv_ofBiset_mk,
        TransitiveBifreeBiset.right_smul_mk, MulOpposite.unop_op, mul_inv_rev, inv_inv]

/-- For an injective homomorphism $\varphi : P \to^* T$, swapping coordinates sends
$\Delta(P, \varphi)$ to $\Delta(\varphi(P), \varphi^{-1})$. -/
theorem prodSwap_twistedDiagonalSubgroup (P : Subgroup S) {φ : P →* T}
    (hφ : Function.Injective φ) :
    prodSwap (twistedDiagonalSubgroup P φ) =
      twistedDiagonalSubgroup φ.range (injRangeInvHom P hφ) := by
  ext ⟨s, t⟩
  rw [mem_prodSwap_iff, mem_twistedDiagonalSubgroup_iff, mem_twistedDiagonalSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨⟨φ u, ⟨u, rfl⟩⟩, (rangeInvHom_apply_coe P hφ u).symm, rfl⟩
  · rintro ⟨v, hs, rfl⟩
    obtain ⟨u, hu⟩ := v.2
    have hv : v = ⟨φ u, ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
    exact ⟨u, hu.symm, by rw [hs, hv, rangeInvHom_apply_coe]⟩

/-- The first-coordinate projection of $\Delta(P, \varphi) \le T \times S$ is $\varphi(P) \le T$
(scoped in `PaperLib.RepresentationTheory.BurnsideRing`). -/
@[scoped simp, scoped grind =]
lemma map_fst_twistedDiagonalSubgroup (P : Subgroup S) (φ : P →* T) :
    (twistedDiagonalSubgroup P φ).map (MonoidHom.fst T S) = φ.range := by
  ext t
  simp only [Subgroup.mem_map, mem_twistedDiagonalSubgroup_iff, MonoidHom.coe_fst,
    Prod.exists, MonoidHom.mem_range]
  exact ⟨fun ⟨a, _, ⟨u, ha, _⟩, hat⟩ ↦ ⟨u, hat ▸ ha.symm⟩,
    fun ⟨u, hu⟩ ↦ ⟨φ u, u.1, ⟨u, rfl, rfl⟩, hu⟩⟩

/-- Bouc's subgroup characterization: a subgroup $L \le T \times S$ is bifree if and only if
$L = \Delta(P, \varphi)$ for some subgroup $P \le S$ and injective homomorphism
$\varphi : P \to^* T$. -/
theorem isBifreeSubgroup_iff_exists_twistedDiagonalSubgroup (L : Subgroup (T × S)) :
    IsBifreeSubgroup L ↔
      ∃ (P : Subgroup S) (φ : P →* T),
        Function.Injective φ ∧ twistedDiagonalSubgroup P φ = L := by
  refine ⟨fun hL ↦ ?_, ?_⟩
  · let f : L →* S := (MonoidHom.snd T S).comp L.subtype
    have hf : Function.Injective f := IsBifreeSubgroup.injective_snd_subtype L
    let e : L ≃* f.range := MonoidHom.ofInjective hf
    let g : L →* T := (MonoidHom.fst T S).comp L.subtype
    have hg : Function.Injective g := IsBifreeSubgroup.injective_fst_subtype L
    let φ : f.range →* T := g.comp e.symm.toMonoidHom
    refine ⟨f.range, φ, hg.comp e.symm.injective, ?_⟩
    ext ⟨t, s⟩
    rw [mem_twistedDiagonalSubgroup_iff]
    refine ⟨?_, fun hts ↦ ⟨e ⟨(t, s), hts⟩, ?_, rfl⟩⟩
    · rintro ⟨u, rfl, rfl⟩
      have hu : ((e.symm u : L) : T × S) = (φ u, u.1) := by
        refine Prod.ext rfl ?_
        change f (e.symm u) = u.1
        exact congr_arg Subtype.val (e.apply_symm_apply u)
      exact hu ▸ (e.symm u).2
    · dsimp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [e.symm_apply_apply]
      rfl
  · rintro ⟨P, φ, hφ, rfl⟩
    exact isBifreeSubgroup_twistedDiagonalSubgroup P hφ

end TwistedDiagonalAndOpposite

/-! ### $(T \times S)$-conjugacy classes $\mathcal{B}(T, S)$ and the double Burnside module -/

section TransitiveBifreeClasses

variable (T S : Type*) [Group T] [Group S]

/-- The $(T \times S)$-conjugacy setoid on bifree subgroups of $T \times S$. -/
@[expose]
def bifreeConjSetoid : Setoid {L : Subgroup (T × S) // IsBifreeSubgroup L} where
  r L₁ L₂ := Subgroup.IsConjugate L₁.1 L₂.1
  iseqv :=
    { refl := fun _ ↦ Subgroup.isConjugate_refl _
      symm := fun h ↦ Subgroup.isConjugate_symm h
      trans := fun h₁ h₂ ↦ Subgroup.isConjugate_trans h₁ h₂ }

/-- Unfolding the relation of `bifreeConjSetoid`. -/
lemma bifreeConjSetoid_def (L₁ L₂ : {L : Subgroup (T × S) // IsBifreeSubgroup L}) :
    (bifreeConjSetoid T S).r L₁ L₂ = Subgroup.IsConjugate L₁.1 L₂.1 := by
  rfl

/-- The type $\mathcal{B}(T, S)$ of $(T \times S)$-conjugacy classes of bifree subgroups of
$T \times S$, classifying isomorphism classes of transitive bifree $(T, S)$-bisets. -/
@[expose]
def TransitiveBifreeClass : Type _ :=
  Quotient (bifreeConjSetoid T S)

variable {T S}

/-- Quotient projection sending a bifree subgroup $L \le T \times S$ to its
$(T \times S)$-conjugacy class $[L] \in \mathcal{B}(T, S)$. -/
def TransitiveBifreeClass.mk (L : {L : Subgroup (T × S) // IsBifreeSubgroup L}) :
    TransitiveBifreeClass T S :=
  Quotient.mk (bifreeConjSetoid T S) L

/-- Unfolding `TransitiveBifreeClass.mk`. -/
lemma TransitiveBifreeClass.mk_def (L : {L : Subgroup (T × S) // IsBifreeSubgroup L}) :
    TransitiveBifreeClass.mk L = Quotient.mk (bifreeConjSetoid T S) L := by
  rfl

/-- The class $[\Delta(P, \varphi)] \in \mathcal{B}(T, S)$ attached to a subgroup $P \le S$ and an
injective homomorphism $\varphi : P \to^* T$. -/
def TransitiveBifreeClass.ofTwistedDiagonal (P : Subgroup S) {φ : P →* T}
    (hφ : Function.Injective φ) : TransitiveBifreeClass T S :=
  TransitiveBifreeClass.mk ⟨twistedDiagonalSubgroup P φ,
    isBifreeSubgroup_twistedDiagonalSubgroup P hφ⟩

/-- Unfolding `TransitiveBifreeClass.ofTwistedDiagonal`. -/
lemma TransitiveBifreeClass.ofTwistedDiagonal_def (P : Subgroup S) {φ : P →* T}
    (hφ : Function.Injective φ) :
    TransitiveBifreeClass.ofTwistedDiagonal P hφ =
      TransitiveBifreeClass.mk ⟨twistedDiagonalSubgroup P φ,
        isBifreeSubgroup_twistedDiagonalSubgroup P hφ⟩ := by
  rfl

/-- Quotient induction principle for `TransitiveBifreeClass`. -/
@[elab_as_elim]
lemma TransitiveBifreeClass.ind {motive : TransitiveBifreeClass T S → Prop}
    (mk : ∀ L : {L : Subgroup (T × S) // IsBifreeSubgroup L},
      motive (TransitiveBifreeClass.mk L))
    (c : TransitiveBifreeClass T S) : motive c :=
  Quotient.ind mk c

/-- Two bifree subgroups represent the same class in $\mathcal{B}(T, S)$ if and only if they are
conjugate in $T \times S$. -/
@[simp, grind =]
lemma TransitiveBifreeClass.mk_eq_mk_iff
    {L₁ L₂ : {L : Subgroup (T × S) // IsBifreeSubgroup L}} :
    TransitiveBifreeClass.mk L₁ = TransitiveBifreeClass.mk L₂ ↔ Subgroup.IsConjugate L₁.1 L₂.1 :=
  Quotient.eq (r := bifreeConjSetoid T S)

/-- Opposite operation $[L] \mapsto [L^{\mathrm{op}}]$ on $(T \times S)$-conjugacy classes of
bifree subgroups. -/
def TransitiveBifreeClass.opposite (c : TransitiveBifreeClass T S) :
    TransitiveBifreeClass S T :=
  Quotient.lift (s := bifreeConjSetoid T S)
    (fun L ↦ TransitiveBifreeClass.mk ⟨prodSwap L.1, L.2.prodSwap⟩)
    (fun _ _ h ↦ TransitiveBifreeClass.mk_eq_mk_iff.mpr (isConjugate_prodSwap h)) c

/-- Unfolding `TransitiveBifreeClass.opposite`. -/
lemma TransitiveBifreeClass.opposite_def (c : TransitiveBifreeClass T S) :
    c.opposite =
      Quotient.lift (s := bifreeConjSetoid T S)
        (fun L ↦ TransitiveBifreeClass.mk ⟨prodSwap L.1, L.2.prodSwap⟩)
        (fun _ _ h ↦ TransitiveBifreeClass.mk_eq_mk_iff.mpr (isConjugate_prodSwap h)) c := by
  rfl

/-- Evaluating `TransitiveBifreeClass.opposite` on $[L]$ yields $[L^{\mathrm{op}}]$. -/
@[simp, grind =]
lemma TransitiveBifreeClass.opposite_mk
    (L : {L : Subgroup (T × S) // IsBifreeSubgroup L}) :
    (TransitiveBifreeClass.mk L).opposite =
      TransitiveBifreeClass.mk ⟨prodSwap L.1, L.2.prodSwap⟩ := by
  rfl

/-- On twisted-diagonal classes, `TransitiveBifreeClass.opposite` sends
$[\Delta(P, \varphi)]$ to $[\Delta(\varphi(P), \varphi^{-1})]$. -/
theorem TransitiveBifreeClass.opposite_ofTwistedDiagonal (P : Subgroup S) {φ : P →* T}
    (hφ : Function.Injective φ) :
    (TransitiveBifreeClass.ofTwistedDiagonal P hφ).opposite =
      TransitiveBifreeClass.ofTwistedDiagonal φ.range (injective_rangeInvHom P hφ) := by
  rw [TransitiveBifreeClass.ofTwistedDiagonal_def, TransitiveBifreeClass.ofTwistedDiagonal_def,
    TransitiveBifreeClass.opposite_mk]
  congr 1
  exact Subtype.ext (prodSwap_twistedDiagonalSubgroup P hφ)

/-- The opposite operation on `TransitiveBifreeClass` is a strict involution. -/
@[simp, grind =]
theorem TransitiveBifreeClass.opposite_opposite (c : TransitiveBifreeClass T S) :
    c.opposite.opposite = c :=
  TransitiveBifreeClass.ind (fun L ↦ by
    rw [TransitiveBifreeClass.opposite_mk, TransitiveBifreeClass.opposite_mk]
    exact congr_arg TransitiveBifreeClass.mk (Subtype.ext (prodSwap_prodSwap L.1))) c

variable (T S) in
/-- Self-inverse equivalence $\mathcal{B}(T, S) \simeq \mathcal{B}(S, T)$ induced by opposite
biset duality. -/
def TransitiveBifreeClass.oppositeEquiv :
    TransitiveBifreeClass T S ≃ TransitiveBifreeClass S T where
  toFun := TransitiveBifreeClass.opposite
  invFun := TransitiveBifreeClass.opposite
  left_inv := TransitiveBifreeClass.opposite_opposite
  right_inv := TransitiveBifreeClass.opposite_opposite

variable (T S) in
/-- Unfolding `TransitiveBifreeClass.oppositeEquiv`. -/
lemma TransitiveBifreeClass.oppositeEquiv_def :
    TransitiveBifreeClass.oppositeEquiv T S =
      ⟨TransitiveBifreeClass.opposite, TransitiveBifreeClass.opposite,
        TransitiveBifreeClass.opposite_opposite, TransitiveBifreeClass.opposite_opposite⟩ := by
  rfl

/-- Forward application of `TransitiveBifreeClass.oppositeEquiv`. -/
@[simp, grind =]
lemma TransitiveBifreeClass.oppositeEquiv_apply (c : TransitiveBifreeClass T S) :
    TransitiveBifreeClass.oppositeEquiv T S c = c.opposite := by
  rfl

/-- Inverse application of `TransitiveBifreeClass.oppositeEquiv`. -/
@[simp, grind =]
lemma TransitiveBifreeClass.oppositeEquiv_symm_apply (c : TransitiveBifreeClass S T) :
    (TransitiveBifreeClass.oppositeEquiv T S).symm c = c.opposite := by
  rfl

/-- Forgetful map sending a $(T \times S)$-conjugacy class $[L] \in \mathcal{B}(T, S)$ of
bifree subgroups to its underlying subgroup conjugacy class in `OrbitType (T × S)`. -/
def TransitiveBifreeClass.toOrbitType (c : TransitiveBifreeClass T S) : OrbitType (T × S) :=
  Quotient.lift (s := bifreeConjSetoid T S)
    (fun L ↦ OrbitType.mk L.1)
    (fun _ _ h ↦ OrbitType.mk_eq_mk_iff.mpr h) c

/-- Unfolding `TransitiveBifreeClass.toOrbitType`. -/
lemma TransitiveBifreeClass.toOrbitType_def (c : TransitiveBifreeClass T S) :
    c.toOrbitType =
      Quotient.lift (s := bifreeConjSetoid T S)
        (fun L ↦ OrbitType.mk L.1)
        (fun _ _ h ↦ OrbitType.mk_eq_mk_iff.mpr h) c := by
  rfl

/-- Evaluating `TransitiveBifreeClass.toOrbitType` on $[L]$ yields `OrbitType.mk L.1`. -/
@[simp, grind =]
lemma TransitiveBifreeClass.toOrbitType_mk
    (L : {L : Subgroup (T × S) // IsBifreeSubgroup L}) :
    (TransitiveBifreeClass.mk L).toOrbitType = OrbitType.mk L.1 := by
  rfl

/-- `TransitiveBifreeClass.toOrbitType` is injective. -/
theorem TransitiveBifreeClass.injective_toOrbitType :
    Function.Injective (TransitiveBifreeClass.toOrbitType (T := T) (S := S)) := by
  intro c₁ c₂
  refine TransitiveBifreeClass.ind (fun L₁ ↦ TransitiveBifreeClass.ind (fun L₂ h ↦ ?_) c₂) c₁
  rw [TransitiveBifreeClass.toOrbitType_mk, TransitiveBifreeClass.toOrbitType_mk,
    OrbitType.mk_eq_mk_iff] at h
  exact TransitiveBifreeClass.mk_eq_mk_iff.mpr h

/-- Conjugacy-invariant subgroup cardinality $\lvert L \rvert$ of a class
$[L] \in \mathcal{B}(T, S)$, factoring through `OrbitType.card` on $T \times S$.

Unlike `RepresentationTheory.SubcharacterOrbit.subgroupCard` (which is defined on $G$-conjugacy
orbits of arbitrary $A$-subcharacters $(H, \varphi)$ modulo $G$-conjugation alone),
`TransitiveBifreeClass.subgroupCard` is defined on $(T \times S)$-conjugacy classes of
bifree subgroups of $T \times S$ (equivalently injective homomorphisms $\varphi : P \to^* T$ modulo
$(T \times S)$-conjugation). The two invariants coincide along
`TransitiveBifreeClass.ofInjectiveSubcharacterOrbit`, which is bijective when $T$ is
commutative and strictly non-injective when $T$ is non-abelian. -/
noncomputable def TransitiveBifreeClass.subgroupCard (c : TransitiveBifreeClass T S) : ℕ :=
  c.toOrbitType.card

/-- `TransitiveBifreeClass.subgroupCard` equals `OrbitType.card` of the underlying subgroup orbit
type in $T \times S$. -/
lemma TransitiveBifreeClass.subgroupCard_eq_toOrbitType_card (c : TransitiveBifreeClass T S) :
    c.subgroupCard = c.toOrbitType.card := by
  rfl

/-- Unfolding `TransitiveBifreeClass.subgroupCard`. -/
lemma TransitiveBifreeClass.subgroupCard_def (c : TransitiveBifreeClass T S) :
    c.subgroupCard =
      Quotient.lift (s := bifreeConjSetoid T S)
        (fun L ↦ Nat.card L.1)
        (fun _ _ h ↦ Subgroup.IsConjugate.card_eq h) c :=
  TransitiveBifreeClass.ind (fun _ ↦ rfl) c

/-- Evaluating `TransitiveBifreeClass.subgroupCard` on $[L]$ gives $\lvert L \rvert$. -/
@[simp, grind =]
lemma TransitiveBifreeClass.subgroupCard_mk
    (L : {L : Subgroup (T × S) // IsBifreeSubgroup L}) :
    (TransitiveBifreeClass.mk L).subgroupCard = Nat.card L.1 := by
  rfl

/-- Evaluating `TransitiveBifreeClass.subgroupCard` on $[\Delta(P, \varphi)]$ gives
$\lvert P \rvert$. -/
@[simp, grind =]
theorem TransitiveBifreeClass.subgroupCard_ofTwistedDiagonal (P : Subgroup S) {φ : P →* T}
    (hφ : Function.Injective φ) :
    (TransitiveBifreeClass.ofTwistedDiagonal P hφ).subgroupCard = Nat.card P := by
  rw [TransitiveBifreeClass.ofTwistedDiagonal_def, TransitiveBifreeClass.subgroupCard_mk,
    card_twistedDiagonalSubgroup]

/-- The subgroup cardinality of every $[L] \in \mathcal{B}(T, S)$ divides $\lvert T \rvert$. -/
theorem TransitiveBifreeClass.subgroupCard_dvd_card (c : TransitiveBifreeClass T S) :
    c.subgroupCard ∣ Nat.card T :=
  TransitiveBifreeClass.ind
    (fun L ↦ by
      have : IsBifreeSubgroup L.1 := L.2
      exact IsBifreeSubgroup.card_dvd_card_left L.1) c

end TransitiveBifreeClasses

section SubcharacterOrbitBridge

variable {T S : Type*} [Group T] [Group S]

/-- Swapping coordinates of the graph subgroup $\Gamma_\varphi(P) \le S \times T$ of a
subcharacter $p = (P, \varphi)$ yields the twisted diagonal subgroup
$\Delta(P, \varphi) \le T \times S$. -/
@[simp, grind =]
lemma prodSwap_subcharacterGraph (p : RepresentationTheory.Subcharacter S T) :
    prodSwap p.graph = twistedDiagonalSubgroup p.subgroup p.hom := by
  ext ⟨t, s⟩
  rw [mem_prodSwap_iff, RepresentationTheory.Subcharacter.mem_graph_iff,
    mem_twistedDiagonalSubgroup_iff]
  refine ⟨fun ⟨hs, ht⟩ ↦ ⟨⟨s, hs⟩, ht, rfl⟩, ?_⟩
  rintro ⟨u, ht, hs⟩
  dsimp only at ht hs
  exact ⟨hs ▸ u.2, ht.trans (congrArg p.hom (Subtype.ext hs.symm))⟩

/-- The graph subgroup $\Gamma_\varphi(P) \le S \times T$ of a subcharacter $p = (P, \varphi)$ is
bifree if and only if $\varphi : P \to^* T$ is injective. -/
theorem isBifreeSubgroup_subcharacterGraph_iff (p : RepresentationTheory.Subcharacter S T) :
    IsBifreeSubgroup p.graph ↔ Function.Injective p.hom := by
  rw [← isBifreeSubgroup_twistedDiagonalSubgroup_iff p.subgroup p.hom, ← prodSwap_subcharacterGraph]
  exact ⟨fun h ↦ h.prodSwap, fun h ↦ by simpa only [prodSwap_prodSwap] using h.prodSwap⟩

private lemma isBifreeSubgroup_conj_smul (a : T) (b : S) {L : Subgroup (T × S)}
    (hL : IsBifreeSubgroup L) : IsBifreeSubgroup (MulAut.conj (a, b) • L) := by
  rw [isBifreeSubgroup_iff]
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · have hm : (a⁻¹ * t * a, (1 : S)) ∈ L := by
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp ht
    have h1 := hL.fst_eq_one_of_mem hm
    calc t = a * (a⁻¹ * t * a) * a⁻¹ := by group
      _ = a * 1 * a⁻¹ := by rw [h1]
      _ = 1 := by group
  · have hm : ((1 : T), b⁻¹ * s * b) ∈ L := by
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hs
    have h1 := hL.snd_eq_one_of_mem hm
    calc s = b * (b⁻¹ * s * b) * b⁻¹ := by group
      _ = b * 1 * b⁻¹ := by rw [h1]
      _ = 1 := by group

/-- Conjugating a subcharacter $p = (P, \varphi)$ by $g \in S$ preserves injectivity of
$\varphi$. -/
lemma injective_smul_subcharacter_hom_iff (g : S) (p : RepresentationTheory.Subcharacter S T) :
    Function.Injective (g • p).hom ↔ Function.Injective p.hom := by
  rw [← isBifreeSubgroup_subcharacterGraph_iff, ← isBifreeSubgroup_subcharacterGraph_iff,
    ← RepresentationTheory.Subcharacter.conj_one_smul_graph g p]
  refine ⟨fun h ↦ ?_, fun h ↦ isBifreeSubgroup_conj_smul g 1 h⟩
  have hinv := isBifreeSubgroup_conj_smul g⁻¹ (1 : T) h
  have hprod : ((g⁻¹, (1 : T)) * (g, (1 : T))) = 1 := by simp
  rwa [← mul_smul, ← map_mul, hprod, map_one, one_smul] at hinv

/-- A $T$-subcharacter orbit $[P, \varphi]_S \in S \backslash \mathcal{M}_S^T$ is *injective* if
its representative homomorphism $\varphi : P \to^* T$ is injective (a property invariant under
$S$-conjugation). -/
def TransitiveBifreeClass.IsInjectiveSubcharacterOrbit
    (o : RepresentationTheory.SubcharacterOrbit S T) : Prop :=
  Quotient.lift (s := RepresentationTheory.Subcharacter.subcharacterSetoid S T)
    (fun p ↦ Function.Injective p.hom)
    (fun _ q h ↦ by
      rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
      exact propext (injective_smul_subcharacter_hom_iff g q)) o

/-- Unfolding `TransitiveBifreeClass.IsInjectiveSubcharacterOrbit`. -/
lemma TransitiveBifreeClass.isInjectiveSubcharacterOrbit_def
    (o : RepresentationTheory.SubcharacterOrbit S T) :
    TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o =
      Quotient.lift (s := RepresentationTheory.Subcharacter.subcharacterSetoid S T)
        (fun p ↦ Function.Injective p.hom)
        (fun _ q h ↦ by
          rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
          exact propext (injective_smul_subcharacter_hom_iff g q)) o := by
  rfl

/-- An orbit $[P, \varphi]_S$ satisfies `IsInjectiveSubcharacterOrbit` if and only if
$\varphi : P \to^* T$ is injective. -/
@[simp, grind =]
lemma TransitiveBifreeClass.isInjectiveSubcharacterOrbit_mk
    (p : RepresentationTheory.Subcharacter S T) :
    TransitiveBifreeClass.IsInjectiveSubcharacterOrbit
      (RepresentationTheory.SubcharacterOrbit.mk p) ↔ Function.Injective p.hom := by
  rfl

/-- Canonical comparison map from injective $T$-subcharacter orbits of $S$ to
$(T \times S)$-conjugacy classes of bifree subgroups $\mathcal{B}(T, S)$, sending
$[P, \varphi]_S$ to $[\Delta(P, \varphi)]_{T \times S}$. -/
def TransitiveBifreeClass.ofInjectiveSubcharacterOrbit
    (o : RepresentationTheory.SubcharacterOrbit S T)
    (ho : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o) :
    TransitiveBifreeClass T S :=
  Quotient.hrecOn
    (motive := fun x : RepresentationTheory.SubcharacterOrbit S T ↦
      TransitiveBifreeClass.IsInjectiveSubcharacterOrbit x → TransitiveBifreeClass T S) o
    (fun p hp ↦ TransitiveBifreeClass.ofTwistedDiagonal p.subgroup
      ((TransitiveBifreeClass.isInjectiveSubcharacterOrbit_mk p).mp hp))
    (fun _ q h ↦ by
      rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
      refine Function.hfunext
        (propext (injective_smul_subcharacter_hom_iff g q)) fun hp hq _ ↦ heq_of_eq ?_
      rw [TransitiveBifreeClass.ofTwistedDiagonal_def, TransitiveBifreeClass.ofTwistedDiagonal_def,
        TransitiveBifreeClass.mk_eq_mk_iff]
      dsimp only
      rw [← prodSwap_subcharacterGraph, ← prodSwap_subcharacterGraph]
      exact isConjugate_prodSwap (Subgroup.isConjugate_symm
        ⟨(g, 1), RepresentationTheory.Subcharacter.conj_one_smul_graph g q⟩)) ho

/-- Unfolding `TransitiveBifreeClass.ofInjectiveSubcharacterOrbit`. -/
lemma TransitiveBifreeClass.ofInjectiveSubcharacterOrbit_def
    (o : RepresentationTheory.SubcharacterOrbit S T)
    (ho : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o) :
    TransitiveBifreeClass.ofInjectiveSubcharacterOrbit o ho =
      Quotient.hrecOn
        (motive := fun x : RepresentationTheory.SubcharacterOrbit S T ↦
          TransitiveBifreeClass.IsInjectiveSubcharacterOrbit x → TransitiveBifreeClass T S) o
        (fun p hp ↦ TransitiveBifreeClass.ofTwistedDiagonal p.subgroup
          ((TransitiveBifreeClass.isInjectiveSubcharacterOrbit_mk p).mp hp))
        (fun _ q h ↦ by
          rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
          refine Function.hfunext
            (propext (injective_smul_subcharacter_hom_iff g q)) fun hp hq _ ↦ heq_of_eq ?_
          rw [TransitiveBifreeClass.ofTwistedDiagonal_def,
            TransitiveBifreeClass.ofTwistedDiagonal_def,
            TransitiveBifreeClass.mk_eq_mk_iff]
          dsimp only
          rw [← prodSwap_subcharacterGraph, ← prodSwap_subcharacterGraph]
          exact isConjugate_prodSwap (Subgroup.isConjugate_symm
            ⟨(g, 1), RepresentationTheory.Subcharacter.conj_one_smul_graph g q⟩)) ho := by
  rfl

/-- Evaluating `TransitiveBifreeClass.ofInjectiveSubcharacterOrbit` on $[p]_S$ yields
$[\Delta(p.\mathrm{subgroup}, p.\mathrm{hom})]$. -/
@[simp, grind =]
lemma TransitiveBifreeClass.ofInjectiveSubcharacterOrbit_mk
    (p : RepresentationTheory.Subcharacter S T)
    (hp : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit
      (RepresentationTheory.SubcharacterOrbit.mk p)) :
    TransitiveBifreeClass.ofInjectiveSubcharacterOrbit
      (RepresentationTheory.SubcharacterOrbit.mk p) hp =
      TransitiveBifreeClass.ofTwistedDiagonal p.subgroup
        ((TransitiveBifreeClass.isInjectiveSubcharacterOrbit_mk p).mp hp) := by
  rfl

/-- Along `TransitiveBifreeClass.ofInjectiveSubcharacterOrbit`, `TransitiveBifreeClass.subgroupCard`
agrees identically with `RepresentationTheory.SubcharacterOrbit.subgroupCard`. -/
@[simp, grind =]
theorem TransitiveBifreeClass.subgroupCard_ofInjectiveSubcharacterOrbit
    (o : RepresentationTheory.SubcharacterOrbit S T)
    (ho : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o) :
    (TransitiveBifreeClass.ofInjectiveSubcharacterOrbit o ho).subgroupCard = o.subgroupCard :=
  RepresentationTheory.SubcharacterOrbit.ind (fun p hp ↦ by
    rw [TransitiveBifreeClass.ofInjectiveSubcharacterOrbit_mk,
      TransitiveBifreeClass.subgroupCard_ofTwistedDiagonal,
      RepresentationTheory.SubcharacterOrbit.subgroupCard_mk]) o ho

/-- Every bifree conjugacy class $c \in \mathcal{B}(T, S)$ arises from an injective
$T$-subcharacter orbit of $S$. -/
theorem TransitiveBifreeClass.exists_ofInjectiveSubcharacterOrbit
    (c : TransitiveBifreeClass T S) :
    ∃ (o : RepresentationTheory.SubcharacterOrbit S T)
      (ho : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o),
      TransitiveBifreeClass.ofInjectiveSubcharacterOrbit o ho = c := by
  refine TransitiveBifreeClass.ind (fun L ↦ ?_) c
  rcases (isBifreeSubgroup_iff_exists_twistedDiagonalSubgroup L.1).mp L.2 with
    ⟨P, φ, hφ, hL⟩
  refine ⟨RepresentationTheory.SubcharacterOrbit.mk ⟨P, φ⟩,
    (TransitiveBifreeClass.isInjectiveSubcharacterOrbit_mk ⟨P, φ⟩).mpr hφ, ?_⟩
  rw [TransitiveBifreeClass.ofInjectiveSubcharacterOrbit_mk,
    TransitiveBifreeClass.ofTwistedDiagonal_def]
  exact congr_arg TransitiveBifreeClass.mk (Subtype.ext hL)

end SubcharacterOrbitBridge

section SubcharacterOrbitBridgeComm

variable {T S : Type*} [CommGroup T] [Group S]

/-- When $T$ is commutative, two injective $T$-subcharacter orbits of $S$ determine the same class
in $\mathcal{B}(T, S)$ if and only if they are equal in `RepresentationTheory.SubcharacterOrbit`. -/
theorem TransitiveBifreeClass.ofInjectiveSubcharacterOrbit_eq_iff
    {o₁ o₂ : RepresentationTheory.SubcharacterOrbit S T}
    (ho₁ : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o₁)
    (ho₂ : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o₂) :
    TransitiveBifreeClass.ofInjectiveSubcharacterOrbit o₁ ho₁ =
      TransitiveBifreeClass.ofInjectiveSubcharacterOrbit o₂ ho₂ ↔ o₁ = o₂ := by
  refine RepresentationTheory.SubcharacterOrbit.ind
    (fun p₁ hp₁ ↦ RepresentationTheory.SubcharacterOrbit.ind (fun p₂ hp₂ ↦ ?_) o₂ ho₂) o₁ ho₁
  rw [TransitiveBifreeClass.ofInjectiveSubcharacterOrbit_mk,
    TransitiveBifreeClass.ofInjectiveSubcharacterOrbit_mk,
    TransitiveBifreeClass.ofTwistedDiagonal_def, TransitiveBifreeClass.ofTwistedDiagonal_def,
    TransitiveBifreeClass.mk_eq_mk_iff,
    RepresentationTheory.SubcharacterOrbit.mk_eq_mk_iff_isConjugate_graph]
  dsimp only
  rw [← prodSwap_subcharacterGraph, ← prodSwap_subcharacterGraph]
  exact ⟨fun h ↦ by simpa only [prodSwap_prodSwap] using isConjugate_prodSwap h,
    fun h ↦ isConjugate_prodSwap h⟩

variable (T S) in
/-- When $T$ is commutative, $(T \times S)$-conjugacy classes of bifree subgroups
$\mathcal{B}(T, S)$ are canonically equivalent to injective $T$-subcharacter orbits of $S$. -/
noncomputable def TransitiveBifreeClass.equivInjectiveSubcharacterOrbit :
    {o : RepresentationTheory.SubcharacterOrbit S T //
      TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o} ≃ TransitiveBifreeClass T S :=
  Equiv.ofBijective
    (fun x ↦ TransitiveBifreeClass.ofInjectiveSubcharacterOrbit x.1 x.2)
    ⟨fun x y h ↦ Subtype.ext ((TransitiveBifreeClass.ofInjectiveSubcharacterOrbit_eq_iff
        x.2 y.2).mp h),
      fun c ↦ let ⟨o, ho, h⟩ := TransitiveBifreeClass.exists_ofInjectiveSubcharacterOrbit c
        ⟨⟨o, ho⟩, h⟩⟩

/-- Forward evaluation of `TransitiveBifreeClass.equivInjectiveSubcharacterOrbit`. -/
@[simp, grind =]
lemma TransitiveBifreeClass.equivInjectiveSubcharacterOrbit_apply
    (x : {o : RepresentationTheory.SubcharacterOrbit S T //
      TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o}) :
    TransitiveBifreeClass.equivInjectiveSubcharacterOrbit T S x =
      TransitiveBifreeClass.ofInjectiveSubcharacterOrbit x.1 x.2 := by
  rfl

/-- When $T$ is commutative, `TransitiveBifreeClass.subgroupCard` equals
`RepresentationTheory.SubcharacterOrbit.subgroupCard` transported along
`TransitiveBifreeClass.equivInjectiveSubcharacterOrbit`. -/
theorem TransitiveBifreeClass.subgroupCard_eq_subcharacterOrbit_subgroupCard
    (c : TransitiveBifreeClass T S) :
    c.subgroupCard =
      ((TransitiveBifreeClass.equivInjectiveSubcharacterOrbit T S).symm c).1.subgroupCard := by
  have h := (TransitiveBifreeClass.equivInjectiveSubcharacterOrbit T S).apply_symm_apply c
  conv_lhs => rw [← h]
  exact TransitiveBifreeClass.subgroupCard_ofInjectiveSubcharacterOrbit _ _

end SubcharacterOrbitBridgeComm

section SubcharacterOrbitBridgeWitness

/-- Counterexample on $S_3$: when $T$ is non-abelian,
`TransitiveBifreeClass.ofInjectiveSubcharacterOrbit` is not injective — two distinct injective
$S_3$-subcharacter orbits of $S_3$ (with common domain $\langle (0\,1) \rangle$ and embeddings
onto $\langle (0\,1) \rangle$ vs.\ $\langle (0\,2) \rangle$) map to the same
$(S_3 \times S_3)$-conjugacy class in $\mathcal{B}(S_3, S_3)$. -/
theorem TransitiveBifreeClass.exists_ne_ofInjectiveSubcharacterOrbit_eq_perm_fin3 :
    ∃ (o₁ o₂ : RepresentationTheory.SubcharacterOrbit
        (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))
      (ho₁ : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o₁)
      (ho₂ : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit o₂),
      o₁ ≠ o₂ ∧
        TransitiveBifreeClass.ofInjectiveSubcharacterOrbit o₁ ho₁ =
          TransitiveBifreeClass.ofInjectiveSubcharacterOrbit o₂ ho₂ := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let P : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers a
  let φ₁ : P →* Equiv.Perm (Fin 3) := P.subtype
  let φ₂ : P →* Equiv.Perm (Fin 3) := (MulAut.conj b).toMonoidHom.comp P.subtype
  let p₁ : RepresentationTheory.Subcharacter (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) := ⟨P, φ₁⟩
  let p₂ : RepresentationTheory.Subcharacter (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) := ⟨P, φ₂⟩
  have hp₁ : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit
      (RepresentationTheory.SubcharacterOrbit.mk p₁) :=
    (TransitiveBifreeClass.isInjectiveSubcharacterOrbit_mk p₁).mpr Subtype.val_injective
  have hp₂ : TransitiveBifreeClass.IsInjectiveSubcharacterOrbit
      (RepresentationTheory.SubcharacterOrbit.mk p₂) :=
    (TransitiveBifreeClass.isInjectiveSubcharacterOrbit_mk p₂).mpr
      ((MulAut.conj b).injective.comp Subtype.val_injective)
  refine ⟨RepresentationTheory.SubcharacterOrbit.mk p₁,
    RepresentationTheory.SubcharacterOrbit.mk p₂, hp₁, hp₂, ?_, ?_⟩
  · -- Step 1: distinctness of the S₃-orbits of p₁ and p₂
    intro heq
    rcases RepresentationTheory.SubcharacterOrbit.mk_eq_mk_iff.mp heq with ⟨g, hg⟩
    have ha : a ∈ P := Subgroup.mem_zpowers a
    have hsub : MulAut.conj g • P = P :=
      congrArg RepresentationTheory.Subcharacter.subgroup hg
    have hha : a ∈ MulAut.conj g • P := hsub.symm ▸ ha
    have hga : g⁻¹ * a * g ∈ P := by
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hha
    have hhom : g⁻¹ * a * g = b * a * b⁻¹ := by
      have h2 := (RepresentationTheory.Subcharacter.eq_iff.mp hg).2 a hha ha
      rw [RepresentationTheory.Subcharacter.smul_hom_apply] at h2
      simpa [p₁, p₂, φ₁, φ₂, MulAut.conj_apply] using h2
    have hmem : b * a * b⁻¹ ∈ Subgroup.zpowers a := hhom ▸ hga
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    have ha2 : a ^ (2 : ℤ) = 1 := by decide
    have hpow : a ^ k = 1 ∨ a ^ k = a := by
      rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · left
        rw [← two_mul, zpow_mul, ha2, one_zpow]
      · right
        rw [zpow_add, zpow_one, zpow_mul, ha2, one_zpow, one_mul]
    rw [hk] at hpow
    revert hpow
    decide
  · -- Step 2: equality of their (S₃ × S₃)-conjugacy classes via (b, 1)-conjugation
    rw [TransitiveBifreeClass.ofInjectiveSubcharacterOrbit_mk,
      TransitiveBifreeClass.ofInjectiveSubcharacterOrbit_mk,
      TransitiveBifreeClass.ofTwistedDiagonal_def, TransitiveBifreeClass.ofTwistedDiagonal_def,
      TransitiveBifreeClass.mk_eq_mk_iff, Subgroup.isConjugate_iff]
    refine ⟨(b, 1), ?_⟩
    ext ⟨t, s⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_twistedDiagonalSubgroup_iff,
      mem_twistedDiagonalSubgroup_iff]
    change (∃ u : P, b⁻¹ * t * b = φ₁ u ∧ 1⁻¹ * s * 1 = u.1) ↔ ∃ u : P, t = φ₂ u ∧ s = u.1
    simp only [inv_one, one_mul, mul_one, φ₁, φ₂, Subgroup.coe_subtype, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine exists_congr fun u ↦ and_congr_left' ?_
    constructor
    · intro h
      calc t = b * (b⁻¹ * t * b) * b⁻¹ := by group
        _ = b * u.1 * b⁻¹ := by rw [h]
    · intro h
      calc b⁻¹ * t * b = b⁻¹ * (b * u.1 * b⁻¹) * b := by rw [h]
        _ = u.1 := by group

end SubcharacterOrbitBridgeWitness

section DoubleBurnsideOperations

/-- The double Burnside module $B(T, S)_R$ of finitely supported formal $R$-linear combinations of
$(T \times S)$-conjugacy classes of bifree subgroups of $T \times S$. -/
abbrev DoubleBurnsideGroup (R T S : Type*) [Group T] [Group S] [Zero R] :=
  TransitiveBifreeClass T S →₀ R

variable {T S : Type*} [Group T] [Group S]

/-- The $R$-linear opposite isomorphism $(-)^{\mathrm{op}} : B(T, S)_R \simeq_R B(S, T)_R$ on the
double Burnside module induced by `TransitiveBifreeClass.oppositeEquiv`. -/
noncomputable def doubleBurnsideOppositeLinearEquiv (R : Type*) [Semiring R] :
    DoubleBurnsideGroup R T S ≃ₗ[R] DoubleBurnsideGroup R S T :=
  Finsupp.domLCongr (TransitiveBifreeClass.oppositeEquiv T S)

/-- Unfolding `doubleBurnsideOppositeLinearEquiv`. -/
lemma doubleBurnsideOppositeLinearEquiv_def (R : Type*) [Semiring R] :
    doubleBurnsideOppositeLinearEquiv (T := T) (S := S) R =
      Finsupp.domLCongr (TransitiveBifreeClass.oppositeEquiv T S) := by
  rfl

/-- `doubleBurnsideOppositeLinearEquiv` sends a basis generator $r \cdot [L]$ to
$r \cdot [L^{\mathrm{op}}]$. -/
@[simp, grind =]
lemma doubleBurnsideOppositeLinearEquiv_single {R : Type*} [Semiring R]
    (c : TransitiveBifreeClass T S) (r : R) :
    doubleBurnsideOppositeLinearEquiv R (Finsupp.single c r) = Finsupp.single c.opposite r := by
  simp [doubleBurnsideOppositeLinearEquiv]

/-- Coordinate evaluation of `doubleBurnsideOppositeLinearEquiv`. -/
@[simp, grind =]
lemma doubleBurnsideOppositeLinearEquiv_apply {R : Type*} [Semiring R]
    (X : DoubleBurnsideGroup R T S) (c : TransitiveBifreeClass S T) :
    doubleBurnsideOppositeLinearEquiv R X c = X c.opposite := by
  simp [doubleBurnsideOppositeLinearEquiv]

/-- Coordinate evaluation of `(doubleBurnsideOppositeLinearEquiv R).symm`. -/
@[simp, grind =]
lemma doubleBurnsideOppositeLinearEquiv_symm_apply {R : Type*} [Semiring R]
    (Y : DoubleBurnsideGroup R S T) (c : TransitiveBifreeClass T S) :
    (doubleBurnsideOppositeLinearEquiv R).symm Y c = Y c.opposite := by
  simp [doubleBurnsideOppositeLinearEquiv]

/-- Applying `doubleBurnsideOppositeLinearEquiv` twice recovers the original element of
$B(T, S)_R$. -/
@[simp, grind =]
theorem doubleBurnsideOppositeLinearEquiv_opposite {R : Type*} [Semiring R]
    (X : DoubleBurnsideGroup R T S) :
    doubleBurnsideOppositeLinearEquiv R (doubleBurnsideOppositeLinearEquiv R X) = X := by
  ext c
  simp

/-- The Burnside augmentation additive homomorphism $\varepsilon_{T, S} : B(T, S)_R \to+ R$
sending $r \cdot [L]$ to $r \cdot (\lvert T \rvert / \lvert L \rvert)$ ($= r \cdot
[T : \mathrm{pr}_1(L)]$ when $T$ is finite). -/
noncomputable def burnsideAugmentationHom (R : Type*) [CommSemiring R] :
    DoubleBurnsideGroup R T S →+ R :=
  Finsupp.liftAddHom fun c ↦ AddMonoidHom.mulRight ((Nat.card T / c.subgroupCard : ℕ) : R)

/-- Unfolding `burnsideAugmentationHom`. -/
lemma burnsideAugmentationHom_def (R : Type*) [CommSemiring R] :
    burnsideAugmentationHom (T := T) (S := S) R =
      Finsupp.liftAddHom fun c ↦ AddMonoidHom.mulRight ((Nat.card T / c.subgroupCard : ℕ) : R) := by
  rfl

/-- Evaluating `burnsideAugmentationHom` as a finite sum over support. -/
lemma burnsideAugmentationHom_apply {R : Type*} [CommSemiring R]
    (X : DoubleBurnsideGroup R T S) :
    burnsideAugmentationHom R X =
      X.sum fun c r ↦ r * ((Nat.card T / c.subgroupCard : ℕ) : R) := by
  rfl

/-- Evaluating `burnsideAugmentationHom` on a single generator $r \cdot c$. -/
@[simp, grind =]
lemma burnsideAugmentationHom_single {R : Type*} [CommSemiring R]
    (c : TransitiveBifreeClass T S) (r : R) :
    burnsideAugmentationHom R (Finsupp.single c r) =
      r * ((Nat.card T / c.subgroupCard : ℕ) : R) := by
  rw [burnsideAugmentationHom_apply, Finsupp.sum_single_index (zero_mul _)]

/-- On the generator attached to a bifree subgroup $L \le T \times S$ with $T$ finite,
`burnsideAugmentationHom` evaluates to $r \cdot [T : \mathrm{pr}_1(L)]$. -/
theorem burnsideAugmentationHom_single_mk {R : Type*} [CommSemiring R] [Finite T]
    (L : {L : Subgroup (T × S) // IsBifreeSubgroup L}) (r : R) :
    burnsideAugmentationHom R (Finsupp.single (TransitiveBifreeClass.mk L) r) =
      r * ((L.1.map (MonoidHom.fst T S)).index : R) := by
  have : IsBifreeSubgroup L.1 := L.2
  rw [burnsideAugmentationHom_single, TransitiveBifreeClass.subgroupCard_mk,
    IsBifreeSubgroup.card_div_eq_index_map_fst L.1]

/-- On the generator $[\Delta(P, \varphi)]$ attached to a subgroup $P \le S$ and an injective
homomorphism $\varphi : P \to^* T$ with $T$ finite, `burnsideAugmentationHom` evaluates to
$r \cdot [T : \varphi(P)]$. -/
theorem burnsideAugmentationHom_single_ofTwistedDiagonal {R : Type*} [CommSemiring R] [Finite T]
    (P : Subgroup S) {φ : P →* T} (hφ : Function.Injective φ) (r : R) :
    burnsideAugmentationHom R
      (Finsupp.single (TransitiveBifreeClass.ofTwistedDiagonal P hφ) r) =
      r * (φ.range.index : R) := by
  rw [TransitiveBifreeClass.ofTwistedDiagonal_def, burnsideAugmentationHom_single_mk,
    map_fst_twistedDiagonalSubgroup]

end DoubleBurnsideOperations

/-! ### Non-vacuity and non-tautology witnesses on $S_3$ -/

section SymmetricThreeWitnesses

/-- Positive non-vacuity witness: the diagonal subgroup $\Delta(S_3, \mathrm{id}) \le S_3 \times
S_3$ of the non-abelian symmetric group $S_3$ is bifree. -/
theorem isBifreeSubgroup_diag_perm_fin3 :
    IsBifreeSubgroup (twistedDiagonalSubgroup
      (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Subgroup.subtype ⊤)) :=
  isBifreeSubgroup_twistedDiagonalSubgroup ⊤ Subtype.val_injective

/-- Negative non-tautology witness: the twisted diagonal subgroup $\Delta(S_3, 1) \le S_3 \times
S_3$ attached to the trivial homomorphism is left-free but not bifree. -/
theorem not_isBifreeSubgroup_trivialHom_perm_fin3 :
    ¬ IsBifreeSubgroup (twistedDiagonalSubgroup
      (⊤ : Subgroup (Equiv.Perm (Fin 3)))
      (1 : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* Equiv.Perm (Fin 3))) := by
  rw [isBifreeSubgroup_twistedDiagonalSubgroup_iff]
  intro h
  have h1 : (⟨Equiv.swap 0 1, trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) = ⟨1, trivial⟩ :=
    h rfl
  have h2 : Equiv.swap (0 : Fin 3) 1 = 1 := congr_arg Subtype.val h1
  revert h2
  decide

/-- Non-degeneracy witness for conjugacy on bifree subgroups of $S_3 \times S_3$: there exist
distinct bifree subgroups $L_1 \ne L_2$ that are $(S_3 \times S_3)$-conjugate. -/
theorem exists_ne_and_isConjugate_bifreeSubgroup_perm_fin3 :
    ∃ L₁ L₂ : Subgroup (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)),
      IsBifreeSubgroup L₁ ∧ IsBifreeSubgroup L₂ ∧ L₁ ≠ L₂ ∧ Subgroup.IsConjugate L₁ L₂ := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let φ₁ : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* Equiv.Perm (Fin 3) := Subgroup.subtype ⊤
  let φ₂ : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* Equiv.Perm (Fin 3) :=
    (MulAut.conj s).toMonoidHom.comp (Subgroup.subtype ⊤)
  refine ⟨twistedDiagonalSubgroup ⊤ φ₁, twistedDiagonalSubgroup ⊤ φ₂,
    isBifreeSubgroup_twistedDiagonalSubgroup ⊤ Subtype.val_injective,
    isBifreeSubgroup_twistedDiagonalSubgroup ⊤
      ((MulAut.conj s).injective.comp Subtype.val_injective),
    fun heq ↦ ?_, ?_⟩
  · have hmem : (Equiv.swap 0 2, Equiv.swap 0 2) ∈ twistedDiagonalSubgroup ⊤ φ₂ := by
      rw [← heq, mem_twistedDiagonalSubgroup_iff]
      exact ⟨⟨Equiv.swap 0 2, trivial⟩, rfl, rfl⟩
    rcases (mem_twistedDiagonalSubgroup_iff ⊤ φ₂ _).mp hmem with ⟨u, hu1, hu2⟩
    dsimp only [φ₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      MulAut.conj_apply] at hu1 hu2
    rw [← hu2] at hu1
    revert hu1
    decide
  · rw [← exists_isBisetEquiv_transitiveBifreeBiset_iff_isConjugate,
      exists_isBisetEquiv_transitiveBifreeBiset_iff]
    refine ⟨s⁻¹, 1, fun ⟨a, b⟩ ↦ ?_⟩
    simp only [φ₁, φ₂, mem_twistedDiagonalSubgroup_iff, Subgroup.coe_subtype,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, one_mul,
      inv_one, mul_one]
    refine ⟨fun ⟨u, hu1, hu2⟩ ↦ ⟨u, by rw [hu1], hu2⟩,
      fun ⟨u, hu1, hu2⟩ ↦ ⟨u, ?_, hu2⟩⟩
    calc a = s⁻¹ * (s * a * s⁻¹) * s := by group
      _ = s⁻¹ * (s * u.1 * s⁻¹) * s := by rw [hu1]
      _ = u.1 := by group

/-- Non-triviality witness for `TransitiveBifreeClass`: the trivial and diagonal bifree
subgroups of $S_3 \times S_3$ are not $(S_3 \times S_3)$-conjugate. -/
theorem not_isConjugate_bot_diag_perm_fin3 :
    ¬ Subgroup.IsConjugate
      (twistedDiagonalSubgroup (⊥ : Subgroup (Equiv.Perm (Fin 3)))
        (⊥ : Subgroup (Equiv.Perm (Fin 3))).subtype)
      (twistedDiagonalSubgroup (⊤ : Subgroup (Equiv.Perm (Fin 3)))
        (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype) := by
  intro h
  have hc := Subgroup.IsConjugate.card_eq h
  rw [card_twistedDiagonalSubgroup, card_twistedDiagonalSubgroup,
    Subgroup.card_bot, Subgroup.card_top] at hc
  exact Nat.ne_of_lt (Finite.one_lt_card (α := Equiv.Perm (Fin 3))) hc

end SymmetricThreeWitnesses

end PaperLib.RepresentationTheory.BurnsideRing
