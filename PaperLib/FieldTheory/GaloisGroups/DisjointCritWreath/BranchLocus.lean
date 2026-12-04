module

public import PaperLib.FieldTheory.GaloisGroups.DisjointCritWreath.Ramification

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Recursive Branch Locus of Iterated Preimage Towers

Let $K$ be a field and $(p, q) \in K[X]^2$ a coprime rational map pair of formal degree $d \ge 1$
with nonzero Wronskian $W(p, q) \ne 0$. This module establishes the valuation-theoretic ingredients
governing the branch locus of the level-$n$ preimage splitting field over $\mathrm{RatFunc}\,K$:

1. **Orbit disjointness equivalence and projective functoriality**:
   `Set.forall_iterate_eq_iff_of_one_le` proves that pairwise disjointness and injectivity of
   postcritical orbits over all $m, n \in \mathbb{N}$ is equivalent to pairwise disjointness and
   injectivity over positive iterates $m, n \ge 1$. Along any $K$-algebra homomorphism of fields,
   `P1.map` commutes with `evalP1` and preserves/reflects membership in `criticalPointsP1`.
2. **Valuation-ring double-root specialization**:
   If two distinct level-$1$ preimages $u \ne v$ of a transcendental element $t \in M$ specialize
   to the same point $\gamma \in \mathbb{P}^1(K)$ modulo a place $Q$ of $M / K$, then
   $\gamma \in \mathrm{Crit}_{\mathbb{P}^1}(p, q; K)$
   (`Polynomial.mem_criticalPointsP1_of_two_roots_same_ord`).
3. **Recursive level-$n$ branch-place bound**:
   Over an algebraically closed field $K$, every branch place of the level-$n$ Galois preimage
   splitting field $E_n = (\mathrm{RatFunc}\,K)(F_n^{-1}(0))$ over $\mathrm{RatFunc}\,K$ has the
   form `((evalP1 K d p q)^[m] a).ratFuncPlace` for some critical point
   $a \in \mathrm{Crit}_{\mathbb{P}^1}(p, q; K)$ and iterate index $1 \le m \le n$
   (`Polynomial.branchPlaces_adjoin_rootSet_iteratedPreimagePoly_subset`).

## Main declarations

* `Set.forall_iterate_eq_iff_of_one_le`
* `Polynomial.map_evalP1`, `Polynomial.map_evalP1_iterate`,
  `Polynomial.mem_criticalPointsP1_map_iff`, `Polynomial.image_map_criticalPointsP1`
* `Polynomial.mem_criticalPointsP1_of_two_roots_same_ord`
* `Polynomial.mem_rootSet_iteratedPreimagePoly_succ_iff`,
  `Polynomial.splits_iteratedPreimagePoly_one_of_splits`
* `Polynomial.algEquivAdjoinRootOne`, `Polynomial.algEquivAdjoinRootOne_X`,
  `Polynomial.restrict_map_ratFuncPlace_eq_evalP1`,
  `Polynomial.isUnramified_map_iff_of_isAlgClosed`,
  `Polynomial.iteratedPreimagePoly_dvd_succ_of_mem_rootSet_one`
* `Polynomial.branchPlaces_adjoin_rootSet_iteratedPreimagePoly_subset`
-/

@[expose] public section

open Polynomial IntermediateField Module

/-! ### 1. Orbit Disjointness Equivalence and Projective Base-Change Functoriality -/

/-- Pairwise disjointness and injectivity of orbits over all $m, n \in \mathbb{N}$ is logically
equivalent to pairwise disjointness and injectivity over positive iterates $m, n \ge 1$. -/
theorem Set.forall_iterate_eq_iff_of_one_le {α : Type*} (f : α → α) (C : Set α) :
    (∀ a ∈ C, ∀ b ∈ C, ∀ m n : ℕ, f^[m] a = f^[n] b ↔ m = n ∧ a = b) ↔
      (∀ a ∈ C, ∀ b ∈ C, ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → (f^[m] a = f^[n] b ↔ m = n ∧ a = b)) := by
  refine ⟨fun h a ha b hb _ _ _ _ ↦ h a ha b hb _ _, fun h a ha b hb m n ↦ ?_⟩
  refine ⟨fun heq ↦ ?_, fun ⟨hmn, hab⟩ ↦ by subst hmn hab; rfl⟩
  have hsucc : f^[m + 1] a = f^[n + 1] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
  obtain ⟨hmn, hab⟩ := (h a ha b hb (Nat.succ_pos m) (Nat.succ_pos n)).mp hsucc
  exact ⟨Nat.succ.inj hmn, hab⟩

private lemma p1_map_mkHom {L M F : Type*} [Field L] [Field M] [FunLike F L M] [RingHomClass F L M]
    (f : F) (x y : L) :
    P1.map f (P1.mkHom x y) = P1.mkHom (f x) (f y) := by
  by_cases hy : y = 0
  · rw [hy, map_zero, P1.mkHom_zero_right, P1.mkHom_zero_right, P1.map_infty]
  · have hfy : f y ≠ 0 := (map_ne_zero_iff f (RingHomClass.toRingHom f).injective).mpr hy
    rw [P1.mkHom_of_ne_zero x hy, P1.mkHom_of_ne_zero (f x) hfy, P1.map_finite, map_div₀]

namespace Polynomial

section Functoriality

variable {K L M : Type*} [CommRing K] [Field L] [Algebra K L] [Field M] [Algebra K M]

/-- `P1.map` along a $K$-algebra homomorphism of fields conjugates `evalP1 L d p q` to
`evalP1 M d p q`. -/
theorem map_evalP1 {d : ℕ} {p q : K[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (f : L →ₐ[K] M) (z : P1 L) :
    P1.map f (evalP1 L d p q z) = evalP1 M d p q (P1.map f z) := by
  cases z with
  | finite x =>
    rw [P1.map_finite, evalP1_finite hp hq, evalP1_finite hp hq, p1_map_mkHom f]
    simp [aeval_algHom_apply]
  | infty =>
    rw [P1.map_infty, evalP1_infty, evalP1_infty, p1_map_mkHom f]
    simp

/-- `P1.map` along a $K$-algebra homomorphism of fields commutes with all iterates of `evalP1`. -/
theorem map_evalP1_iterate {d : ℕ} {p q : K[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (f : L →ₐ[K] M) (n : ℕ) (z : P1 L) :
    P1.map f ((evalP1 L d p q)^[n] z) = (evalP1 M d p q)^[n] (P1.map f z) :=
  Function.Semiconj.iterate_right (map_evalP1 hp hq f) n z

/-- Membership in `criticalPointsP1` is preserved and reflected by `P1.map` along any $K$-algebra
homomorphism of fields. -/
@[simp]
theorem mem_criticalPointsP1_map_iff (d : ℕ) (p q : K[X]) (f : L →ₐ[K] M) (z : P1 L) :
    P1.map f z ∈ criticalPointsP1 d p q M ↔ z ∈ criticalPointsP1 d p q L := by
  cases z with
  | finite a =>
    rw [P1.map_finite, mem_criticalPointsP1_finite, mem_criticalPointsP1_finite,
      aeval_algHom_apply f a (wronskian p q)]
    exact map_eq_zero_iff f f.injective
  | infty =>
    rw [P1.map_infty, mem_criticalPointsP1_infty, mem_criticalPointsP1_infty]

/-- Along a $K$-algebra isomorphism $e : L \simeq_K M$ of fields, `P1.map e` maps
`criticalPointsP1 d p q L` bijectively onto `criticalPointsP1 d p q M`. -/
theorem image_map_criticalPointsP1 (d : ℕ) (p q : K[X]) (e : L ≃ₐ[K] M) :
    P1.map e '' criticalPointsP1 d p q L = criticalPointsP1 d p q M := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_criticalPointsP1_map_iff d p q e.toAlgHom w).mpr hw
  · intro hz
    refine ⟨P1.map e.symm z, ?_, by cases z <;> simp⟩
    exact (mem_criticalPointsP1_map_iff d p q e.toAlgHom (P1.map e.symm z)).mp
      (by cases z <;> simp [hz])

end Functoriality

/-! ### 2. Valuation-Ring Double-Root Specialization Lemma -/

section DoubleRootSpecialization

/-- If a polynomial over a commutative ring is divisible by $(X - c)^2$, both the polynomial and
its formal derivative vanish at $c$. -/
private lemma eval_and_derivative_eq_zero_of_sq_dvd {R : Type*} [CommRing R] {H : R[X]} {c : R}
    (hdvd : (X - C c) ^ 2 ∣ H) : H.eval c = 0 ∧ H.derivative.eval c = 0 := by
  obtain ⟨G, rfl⟩ := hdvd
  rw [sq, mul_assoc]
  refine ⟨by simp, ?_⟩
  rw [derivative_mul, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  simp

/-- Monic division descent to a subring: if $H \in V[X]$ and $M \in V[X]$ is monic whose image in
$M'[X]$ along an injective ring homomorphism $\iota : V \hookrightarrow M'$ divides
$H.\mathrm{map}\,\iota$, then $M \mid H$ in $V[X]$. -/
private lemma dvd_of_map_dvd_of_monic {V M' : Type*} [CommRing V] [CommRing M'] {ι : V →+* M'}
    (hι : Function.Injective ι) {M H : V[X]} (hM : M.Monic) (hdvd : M.map ι ∣ H.map ι) :
    M ∣ H := by
  rw [← modByMonic_eq_zero_iff_dvd hM]
  apply Polynomial.map_injective ι hι
  rw [Polynomial.map_zero, map_modByMonic ι hM]
  exact (modByMonic_eq_zero_iff_dvd (hM.map ι)).mpr hdvd

/-- Core valuation-ring specialization: if $u \ne v$ in $M$ both satisfy $A(x) = t \cdot B(x)$ for
$t \ne 0$ and both reduce to the same constant $c \in K$ modulo the maximal ideal of a valuation
subring $V \subseteq M$ containing $K$, then $W(A, B)(c) = 0$. -/
private lemma wronskian_eval_eq_zero_of_two_roots_same_residue {K M : Type*} [Field K] [Field M]
    [Algebra K M] (V : ValuationSubring M) (hKV : ∀ a : K, algebraMap K M a ∈ V)
    (A B : K[X]) {t u v : M} (ht0 : t ≠ 0) (huv : u ≠ v)
    (hu_eq : aeval u A = t * aeval u B) (hv_eq : aeval v A = t * aeval v B)
    (c : K) (hu_mem : ∃ huV : u - algebraMap K M c ∈ V,
      (⟨u - algebraMap K M c, huV⟩ : V) ∈ IsLocalRing.maximalIdeal V)
    (hv_mem : ∃ hvV : v - algebraMap K M c ∈ V,
      (⟨v - algebraMap K M c, hvV⟩ : V) ∈ IsLocalRing.maximalIdeal V) :
    (wronskian A B).eval c = 0 := by
  obtain ⟨hucV, hucM⟩ := hu_mem
  obtain ⟨hvcV, hvcM⟩ := hv_mem
  have hcV : algebraMap K M c ∈ V := hKV c
  have huV : u ∈ V := by have := add_mem hucV hcV; rwa [sub_add_cancel] at this
  have hvV : v ∈ V := by have := add_mem hvcV hcV; rwa [sub_add_cancel] at this
  let u0 : V := ⟨u, huV⟩
  let v0 : V := ⟨v, hvV⟩
  let c0 : V := ⟨algebraMap K M c, hcV⟩
  let ρ := IsLocalRing.residue V
  have hρu : ρ u0 = ρ c0 := by
    rw [← sub_eq_zero, ← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).mpr hucM
  have hρv : ρ v0 = ρ c0 := by
    rw [← sub_eq_zero, ← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).mpr hvcM
  let kToV : K →+* V :=
    { toFun := fun a ↦ ⟨algebraMap K M a, hKV a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  have hkToV_comp : V.subtype.comp kToV = algebraMap K M := RingHom.ext fun _ ↦ rfl
  let f : K →+* IsLocalRing.ResidueField V := ρ.comp kToV
  have hfc : f c = ρ c0 := rfl
  let Mpoly : V[X] := (X - C u0) * (X - C v0)
  have hM_monic : Mpoly.Monic := (monic_X_sub_C u0).mul (monic_X_sub_C v0)
  have hM_map : Mpoly.map V.subtype = (X - C u) * (X - C v) := by simp [Mpoly, u0, v0]
  have hM_res : Mpoly.map ρ = (X - C (f c)) ^ 2 := by simp [Mpoly, hρu, hρv, hfc, sq]
  have hcop_uv : IsCoprime (X - C u) (X - C v) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr huv))
  have hsq_dvd (H : V[X]) (hHu : (H.map V.subtype).eval u = 0)
      (hHv : (H.map V.subtype).eval v = 0) : (X - C (f c)) ^ 2 ∣ H.map ρ := by
    have hdvdM : Mpoly.map V.subtype ∣ H.map V.subtype := by
      rw [hM_map]
      exact hcop_uv.mul_dvd (dvd_iff_isRoot.mpr hHu) (dvd_iff_isRoot.mpr hHv)
    rw [← hM_res]
    exact Polynomial.map_dvd ρ (dvd_of_map_dvd_of_monic Subtype.val_injective hM_monic hdvdM)
  rcases V.mem_or_inv_mem t with htV | htinvV
  · let H : V[X] := A.map kToV - C ⟨t, htV⟩ * B.map kToV
    have hH_sub : H.map V.subtype = A.map (algebraMap K M) - C t * B.map (algebraMap K M) := by
      simp [H, Polynomial.map_map, hkToV_comp]
    have hHu : (H.map V.subtype).eval u = 0 := by
      rw [hH_sub, eval_sub, eval_mul, eval_C, eval_map, eval_map, ← aeval_def, ← aeval_def,
        hu_eq, sub_self]
    have hHv : (H.map V.subtype).eval v = 0 := by
      rw [hH_sub, eval_sub, eval_mul, eval_C, eval_map, eval_map, ← aeval_def, ← aeval_def,
        hv_eq, sub_self]
    have hH_res : H.map ρ = A.map f - C (ρ ⟨t, htV⟩) * B.map f := by
      simp [H, Polynomial.map_map, f]
    obtain ⟨h0, h1⟩ := eval_and_derivative_eq_zero_of_sq_dvd (hH_res ▸ hsq_dvd H hHu hHv)
    rw [eval_sub, eval_mul, eval_C, eval_map_apply, eval_map_apply] at h0
    rw [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_map,
      derivative_map, eval_sub, eval_mul, eval_C, eval_map_apply, eval_map_apply] at h1
    apply f.injective
    rw [map_zero, wronskian, eval_sub, eval_mul, eval_mul, map_sub, map_mul, map_mul]
    linear_combination f (B.derivative.eval c) * h0 - f (B.eval c) * h1
  · let H : V[X] := C ⟨t⁻¹, htinvV⟩ * A.map kToV - B.map kToV
    have hH_sub : H.map V.subtype = C t⁻¹ * A.map (algebraMap K M) - B.map (algebraMap K M) := by
      simp [H, Polynomial.map_map, hkToV_comp]
    have hHu : (H.map V.subtype).eval u = 0 := by
      rw [hH_sub, eval_sub, eval_mul, eval_C, eval_map, eval_map, ← aeval_def, ← aeval_def,
        hu_eq, inv_mul_cancel_left₀ ht0, sub_self]
    have hHv : (H.map V.subtype).eval v = 0 := by
      rw [hH_sub, eval_sub, eval_mul, eval_C, eval_map, eval_map, ← aeval_def, ← aeval_def,
        hv_eq, inv_mul_cancel_left₀ ht0, sub_self]
    have hH_res : H.map ρ = C (ρ ⟨t⁻¹, htinvV⟩) * A.map f - B.map f := by
      simp [H, Polynomial.map_map, f]
    obtain ⟨h0, h1⟩ := eval_and_derivative_eq_zero_of_sq_dvd (hH_res ▸ hsq_dvd H hHu hHv)
    rw [eval_sub, eval_mul, eval_C, eval_map_apply, eval_map_apply] at h0
    rw [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_map,
      derivative_map, eval_sub, eval_mul, eval_C, eval_map_apply, eval_map_apply] at h1
    apply f.injective
    rw [map_zero, wronskian, eval_sub, eval_mul, eval_mul, map_sub, map_mul, map_mul]
    linear_combination f (A.derivative.eval c) * h0 - f (A.eval c) * h1

/-- **Double-root specialization to projective critical points**: if $Q$ is a place of an
extension $M / K$, $t \in M$ is transcendental over $K$, and $u \ne v$ are two distinct roots of
`iteratedPreimagePoly d p q 1 t` in $M$ that both specialize to $\gamma \in \mathbb{P}^1(K)$ at $Q$
(positive $Q$-adic order of $x - c$ when $\gamma = \iota(c)$, or of $x^{-1}$ when
$\gamma = \infty$), then $\gamma \in \mathrm{Crit}_{\mathbb{P}^1}(p, q; K)$. -/
theorem mem_criticalPointsP1_of_two_roots_same_ord {K M : Type*} [Field K] [Field M] [Algebra K M]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q)
    {t u v : M} (ht : Transcendental K t) (huv : u ≠ v)
    (hu : u ∈ (iteratedPreimagePoly d p q 1 t).rootSet M)
    (hv : v ∈ (iteratedPreimagePoly d p q 1 t).rootSet M)
    (Q : TauCeti.Place K M) (γ : P1 K)
    (hQu : match γ with
      | .finite c => 0 < Q.ord (u - algebraMap K M c)
      | .infty => 0 < Q.ord u⁻¹)
    (hQv : match γ with
      | .finite c => 0 < Q.ord (v - algebraMap K M c)
      | .infty => 0 < Q.ord v⁻¹) :
    γ ∈ criticalPointsP1 d p q K := by
  have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ isAlgebraic_zero)
  have hu_tr : Transcendental K u := transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht hu
  have hv_tr : Transcendental K v := transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht hv
  have hu_eq : aeval u p = t * aeval u q := by
    have h0 := aeval_eq_zero_of_mem_rootSet hu
    rwa [aeval_iteratedPreimagePoly, iterateP_one h.natDegree_left_le,
      iterateQ_one p h.natDegree_right_le, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
      at h0
  have hv_eq : aeval v p = t * aeval v q := by
    have h0 := aeval_eq_zero_of_mem_rootSet hv
    rwa [aeval_iteratedPreimagePoly, iterateP_one h.natDegree_left_le,
      iterateQ_one p h.natDegree_right_le, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
      at h0
  have hmax_of_ord {x : M} (hx0 : x ≠ 0) (hpos : 0 < Q.ord x) :
      ∃ hxV : x ∈ Q.integers, (⟨x, hxV⟩ : Q.integers) ∈ IsLocalRing.maximalIdeal Q.integers := by
    have hxV : x ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr hpos.le
    exact ⟨hxV, (Q.mem_maximalIdeal_iff_ord_pos hx0).mpr hpos⟩
  cases γ with
  | finite c =>
    have huc_ne : u - algebraMap K M c ≠ 0 :=
      fun h0 ↦ hu_tr (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap c)
    have hvc_ne : v - algebraMap K M c ≠ 0 :=
      fun h0 ↦ hv_tr (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap c)
    rw [mem_criticalPointsP1_finite, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id]
    exact wronskian_eval_eq_zero_of_two_roots_same_residue Q.integers Q.algebraMap_mem_integers
      p q ht0 huv hu_eq hv_eq c (hmax_of_ord huc_ne hQu) (hmax_of_ord hvc_ne hQv)
  | infty =>
    have hu0 : u ≠ 0 := fun h0 ↦ hu_tr (h0 ▸ isAlgebraic_zero)
    have hv0 : v ≠ 0 := fun h0 ↦ hv_tr (h0 ▸ isAlgebraic_zero)
    have huinv_ne : u⁻¹ ≠ 0 := inv_ne_zero hu0
    have hvinv_ne : v⁻¹ ≠ 0 := inv_ne_zero hv0
    have huv_inv : u⁻¹ ≠ v⁻¹ := fun hinv ↦ huv (inv_injective hinv)
    have href_eq {x : M} (hx0 : x ≠ 0) (hxeq : aeval x p = t * aeval x q) :
        aeval x⁻¹ (reflect d p) = t * aeval x⁻¹ (reflect d q) := by
      let _ : Invertible x := invertibleOfNonzero hx0
      have hpow_ne : x ^ d ≠ 0 := pow_ne_zero d hx0
      apply mul_right_cancel₀ hpow_ne
      have hp_ref := eval₂_reflect_mul_pow (algebraMap K M) x d p h.natDegree_left_le
      have hq_ref := eval₂_reflect_mul_pow (algebraMap K M) x d q h.natDegree_right_le
      rw [invOf_eq_inv] at hp_ref hq_ref
      rw [aeval_def, hp_ref, ← aeval_def, hxeq, mul_assoc, aeval_def (p := reflect d q), hq_ref,
        ← aeval_def]
    rw [mem_criticalPointsP1_infty_iff_reflect hd h.natDegree_left_le h.natDegree_right_le,
      mem_criticalPointsP1_finite, show wronskian (reflect d q) (reflect d p) =
        -wronskian (reflect d p) (reflect d q) from
        neg_eq_iff_eq_neg.mp (wronskian_neg_eq _ _),
      map_neg, neg_eq_zero, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id]
    exact wronskian_eval_eq_zero_of_two_roots_same_residue Q.integers Q.algebraMap_mem_integers
      (reflect d p) (reflect d q) ht0 huv_inv (href_eq hu0 hu_eq) (href_eq hv0 hv_eq) 0
      (hmax_of_ord (by simpa using huinv_ne) (by simpa using hQu))
      (hmax_of_ord (by simpa using hvinv_ne) (by simpa using hQv))

end DoubleRootSpecialization

/-! ### 3. Recursive Branch Places of Iterated Preimage Splitting Fields -/

section BranchLocus

variable {K : Type*} [Field K]

/-- Decomposition of the $(n + 1)$-st preimage root set into the union of depth-$n$ preimage root
sets over all level-$1$ preimages $u \in F_1.\mathrm{rootSet}\,E$. -/
lemma mem_rootSet_iteratedPreimagePoly_succ_iff {L E : Type*} [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t)
    (z : E) :
    z ∈ (iteratedPreimagePoly d p q (n + 1) t).rootSet E ↔
      ∃ u ∈ (iteratedPreimagePoly d p q 1 t).rootSet E,
        z ∈ (iteratedPreimagePoly d p q n u).rootSet E := by
  rw [rootSet_iteratedPreimagePoly_eq_iteratedPreimage h (n + 1) ht]
  constructor
  · intro hz
    rw [mem_iteratedPreimage_iff, Function.iterate_succ_apply'] at hz
    have hmem1 : (evalP1 E d p q)^[n] (P1.finite z) ∈
        iteratedPreimageP1 E d p q 1 (P1.finite (algebraMap L E t)) := hz
    obtain ⟨u, hu, heq⟩ :=
      (mem_iteratedPreimageP1_iff_exists_mem_rootSet_iteratedPreimagePoly h 1 ht _).mp hmem1
    have hu_tr := transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht hu
    refine ⟨u, hu, ?_⟩
    rw [rootSet_iteratedPreimagePoly_eq_iteratedPreimage h n hu_tr, mem_iteratedPreimage_iff]
    exact heq
  · rintro ⟨u, hu, hz⟩
    have hu_tr := transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht hu
    rw [rootSet_iteratedPreimagePoly_eq_iteratedPreimage h n hu_tr, mem_iteratedPreimage_iff] at hz
    rw [mem_iteratedPreimage_iff, Function.iterate_succ_apply', hz]
    rwa [rootSet_iteratedPreimagePoly_eq_iteratedPreimage h 1 ht, mem_iteratedPreimage_iff] at hu

/-- If `iteratedPreimagePoly d p q (n + 1) t` splits in $E$, then `iteratedPreimagePoly d p q 1 t`
also splits in $E$. -/
lemma splits_iteratedPreimagePoly_one_of_splits {L E : Type*} [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    {d : ℕ} (hd : 0 < d) {p q : K[X]} (h : IsRationalMapPair d p q)
    (n : ℕ) {t : L} (ht : Transcendental K t)
    (hsplit : ((iteratedPreimagePoly d p q (n + 1) t).map (algebraMap L E)).Splits) :
    ((iteratedPreimagePoly d p q 1 t).map (algebraMap L E)).Splits := by
  induction n with
  | zero => exact hsplit
  | succ m ihm => exact ihm (splits_iteratedPreimagePoly_of_succ hd h (m + 1) ht hsplit)

/-- Over an algebraically closed field $K$, unramifiedness is preserved under any commutative
square of $K$-algebra isomorphisms between finite extensions of function fields. -/
lemma isUnramified_map_iff_of_isAlgClosed [IsAlgClosed K]
    {F F' L L' : Type*} [Field F] [Field F'] [Field L] [Field L']
    [Algebra K F] [Algebra K F'] [Algebra K L] [Algebra K L']
    [Algebra F L] [Algebra F' L'] [IsScalarTower K F L] [IsScalarTower K F' L']
    [FiniteDimensional F L] [FiniteDimensional F' L']
    (hF : TauCeti.IsFunctionField K F) (hF' : TauCeti.IsFunctionField K F')
    (σ : F ≃ₐ[K] F') (e : L ≃ₐ[K] L')
    (he : ∀ x, e (algebraMap F L x) = algebraMap F' L' (σ x)) (P : TauCeti.Place K F) :
    (P.map σ).IsUnramified (k' := K) (F' := L') ↔ P.IsUnramified (k' := K) (F' := L) := by
  have he_symm : ∀ y, e.symm (algebraMap F' L' y) = algebraMap F L (σ.symm y) := fun y ↦
    e.injective (by rw [e.apply_symm_apply, he, σ.apply_symm_apply])
  rw [TauCeti.Place.isUnramified_iff, TauCeti.Place.isUnramified_iff]
  refine ⟨fun ⟨⟨Q', hQ'⟩, hfor'⟩ ↦ ?_, fun ⟨⟨Q, hQ⟩, hfor⟩ ↦ ?_⟩
  · refine ⟨⟨Q'.map e.symm, ?_⟩, fun Q hQ ↦ ?_⟩
    · rw [TauCeti.Place.restrict_map e.symm σ.symm he_symm, hQ', TauCeti.Place.map_symm_map]
    · refine ⟨?_, isSeparable_residueField_of_isAlgClosed hF Q⟩
      rw [← TauCeti.Place.ramificationIdx_map e σ.toRingEquiv he Q]
      exact (hfor' (Q.map e) (by rw [TauCeti.Place.restrict_map e σ he, hQ])).1
  · refine ⟨⟨Q.map e, ?_⟩, fun Q' hQ' ↦ ?_⟩
    · rw [TauCeti.Place.restrict_map e σ he, hQ]
    · refine ⟨?_, isSeparable_residueField_of_isAlgClosed hF' Q'⟩
      rw [← TauCeti.Place.ramificationIdx_map e.symm σ.symm.toRingEquiv he_symm Q']
      exact (hfor (Q'.map e.symm) (by
        rw [TauCeti.Place.restrict_map e.symm σ.symm he_symm, hQ', TauCeti.Place.map_symm_map])).1

/-- Carrier equality `(RatFunc K)⟮u⟯ = K⟮u⟯` in $E$ for any level-$1$ preimage $u$ of
`RatFunc.X`, packaged as the canonical $K$-algebra equivalence `RatFunc K ≃ₐ[K] (RatFunc K)⟮u⟯`
sending `RatFunc.X ↦ u`. -/
noncomputable def algEquivAdjoinRootOne {E : Type*} [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {u : E} (hu : u ∈ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) :
    RatFunc K ≃ₐ[K] ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) E) :=
  let hu_tr := transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 RatFunc.transcendental_X hu
  have hcar : (K⟮u⟯ : Set E) = (((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) E) : Set E) := by
    ext x
    constructor
    · intro hx
      exact (IntermediateField.adjoin_simple_le_iff.mpr
        (mem_adjoin_simple_self (RatFunc K) u) :
          K⟮u⟯ ≤ ((RatFunc K)⟮u⟯).restrictScalars K) hx
    · intro hx
      have ht_mem : algebraMap (RatFunc K) E RatFunc.X ∈ K⟮u⟯ := by
        have h0 := aeval_eq_zero_of_mem_rootSet hu
        have hq_ne : aeval u q ≠ 0 := by
          intro hq0
          rw [aeval_iteratedPreimagePoly, iterateP_one h.natDegree_left_le,
            iterateQ_one p h.natDegree_right_le, hq0, mul_zero, sub_zero] at h0
          obtain ⟨a, b, hab⟩ := h.isCoprime
          simpa [h0, hq0] using congrArg (aeval u) hab
        rw [aeval_iteratedPreimagePoly, iterateP_one h.natDegree_left_le,
          iterateQ_one p h.natDegree_right_le, sub_eq_zero] at h0
        rw [(div_eq_of_eq_mul hq_ne h0).symm]
        have hp_mem : aeval u p ∈ K⟮u⟯ := by
          have := (aeval (AdjoinSimple.gen K u) p).2
          rwa [show (aeval (AdjoinSimple.gen K u) p : E) = aeval u p from
            (aeval_algHom_apply K⟮u⟯.val (AdjoinSimple.gen K u) p).symm] at this
        have hq_mem : aeval u q ∈ K⟮u⟯ := by
          have := (aeval (AdjoinSimple.gen K u) q).2
          rwa [show (aeval (AdjoinSimple.gen K u) q : E) = aeval u q from
            (aeval_algHom_apply K⟮u⟯.val (AdjoinSimple.gen K u) q).symm] at this
        exact K⟮u⟯.div_mem hp_mem hq_mem
      have hKu_mem (r : RatFunc K) : algebraMap (RatFunc K) E r ∈ K⟮u⟯ := by
        have hpoly (P : K[X]) :
            algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) P) ∈ K⟮u⟯ := by
          induction P using Polynomial.induction_on' with
          | add P₁ P₂ ih₁ ih₂ =>
            rw [map_add, map_add]; exact add_mem ih₁ ih₂
          | monomial m c =>
            rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
              RatFunc.algebraMap_X, map_mul, map_pow, ← RatFunc.algebraMap_eq_C,
              ← IsScalarTower.algebraMap_apply K (RatFunc K) E]
            exact mul_mem (K⟮u⟯.algebraMap_mem c) (pow_mem ht_mem m)
        rw [← r.num_div_denom, map_div₀]
        exact K⟮u⟯.div_mem (hpoly r.num) (hpoly r.denom)
      let Ku_RF : IntermediateField (RatFunc K) E :=
        { carrier := (K⟮u⟯ : Set E)
          add_mem' := K⟮u⟯.add_mem'
          zero_mem' := K⟮u⟯.zero_mem'
          mul_mem' := K⟮u⟯.mul_mem'
          one_mem' := K⟮u⟯.one_mem'
          inv_mem' := K⟮u⟯.inv_mem'
          algebraMap_mem' := hKu_mem }
      exact (IntermediateField.adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K u) :
        (RatFunc K)⟮u⟯ ≤ Ku_RF) hx
  (RatFunc.algEquivOfTranscendental u hu_tr).trans
    { toFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hcar x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hcar x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

/-- `algEquivAdjoinRootOne` sends `RatFunc.X` to `u`. -/
@[simp]
lemma algEquivAdjoinRootOne_X {E : Type*} [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {u : E} (hu : u ∈ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) :
    (algEquivAdjoinRootOne h hu RatFunc.X : E) = u :=
  RatFunc.algEquivOfTranscendental_X u
    (transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 RatFunc.transcendental_X hu)

/-- Restricting `(γ.ratFuncPlace).map (algEquivAdjoinRootOne h hu)` from `(RatFunc K)⟮u⟯` to
`RatFunc K` yields `(evalP1 K d p q γ).ratFuncPlace`. -/
lemma restrict_map_ratFuncPlace_eq_evalP1 {E : Type*} [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q)
    {u : E} (hu : u ∈ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E)
    (γ : P1 K) :
    let _ : FiniteDimensional (RatFunc K) ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) E) :=
      IntermediateField.adjoin.finiteDimensional
        (IsAlgebraic.isIntegral ⟨iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K),
          iteratedPreimagePoly_ne_zero h 1 RatFunc.transcendental_X,
          aeval_eq_zero_of_mem_rootSet hu⟩)
    ((γ.ratFuncPlace).map (algEquivAdjoinRootOne h hu)).restrict K (RatFunc K) =
      (evalP1 K d p q γ).ratFuncPlace := by
  intro _
  classical
  set B : IntermediateField (RatFunc K) E := (RatFunc K)⟮u⟯
  have _ : FiniteDimensional (RatFunc K) B :=
    IntermediateField.adjoin.finiteDimensional
      (IsAlgebraic.isIntegral ⟨iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K),
        iteratedPreimagePoly_ne_zero h 1 RatFunc.transcendental_X,
        aeval_eq_zero_of_mem_rootSet hu⟩)
  set eB := algEquivAdjoinRootOne h hu
  have heB_X : (eB RatFunc.X : E) = u := algEquivAdjoinRootOne_X h hu
  set t0 : RatFunc K := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  have heB_symm_X : eB.symm (algebraMap (RatFunc K) B RatFunc.X) = t0 := by
    apply ((B.val.restrictScalars K).comp eB.toAlgHom).injective
    change (eB (eB.symm (algebraMap (RatFunc K) B RatFunc.X)) : E) = (eB t0 : E)
    rw [eB.apply_symm_apply]
    have hpoly (P : K[X]) : (eB (algebraMap K[X] (RatFunc K) P) : E) = aeval u P := by
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | monomial m c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          map_mul, map_pow, MulMemClass.coe_mul, SubmonoidClass.coe_pow, heB_X,
          ← RatFunc.algebraMap_eq_C]
        have hc : (eB (algebraMap K (RatFunc K) c) : E) = algebraMap K E c := by
          rw [eB.commutes]; rfl
        rw [hc]; simp
    have h0 := aeval_eq_zero_of_mem_rootSet hu
    have hq_ne : aeval u q ≠ 0 := by
      intro hq0
      rw [aeval_iteratedPreimagePoly, iterateP_one h.natDegree_left_le,
        iterateQ_one p h.natDegree_right_le, hq0, mul_zero, sub_zero] at h0
      obtain ⟨a, b, hab⟩ := h.isCoprime
      simpa [h0, hq0] using congrArg (aeval u) hab
    rw [aeval_iteratedPreimagePoly, iterateP_one h.natDegree_left_le,
      iterateQ_one p h.natDegree_right_le, sub_eq_zero] at h0
    have ht0_div : (eB t0 : E) =
        (eB (algebraMap K[X] (RatFunc K) p) : E) / (eB (algebraMap K[X] (RatFunc K) q) : E) := by
      rw [show t0 = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q from rfl,
        map_div₀]
      rfl
    rw [ht0_div, hpoly p, hpoly q]
    exact (div_eq_of_eq_mul hq_ne h0).symm
  set P' : TauCeti.Place K B := (γ.ratFuncPlace).map eB
  set P0 : TauCeti.Place K (RatFunc K) := P'.restrict K (RatFunc K)
  have hram_pos : (0 : ℤ) < TauCeti.Place.ramificationIdx (RatFunc K) P' :=
    Nat.cast_pos.mpr (TauCeti.Place.ramificationIdx_pos (RatFunc K) P')
  have hq0 : q ≠ 0 := h.right_ne_zero_of_pos hd
  have hqF : algebraMap K[X] (RatFunc K) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
  have haeval_K (g : K[X]) (x : K) : aeval x g = g.eval x := by simp [aeval_def]
  cases hβ : evalP1 K d p q γ with
  | finite b =>
    have hsub_ne : p - C b * q ≠ 0 := fun h0 ↦ by
      have hp_eq : p = C b * q := sub_eq_zero.mp h0
      obtain ⟨u1, v1, huv1⟩ := h.isCoprime
      have hqu : IsUnit q := isUnit_of_dvd_one ⟨u1 * C b + v1, by rw [← huv1, hp_eq]; ring⟩
      have hqd0 := natDegree_eq_zero_of_isUnit hqu
      have hpd0 : p.natDegree = 0 := by
        rw [hp_eq]; exact Nat.eq_zero_of_le_zero ((natDegree_C_mul_le b q).trans_eq hqd0)
      have := h.max_natDegree; omega
    have hord_γ_pos : 0 < γ.ratFuncPlace.ord (t0 - RatFunc.C b) := by
      have ht0_sub : t0 - RatFunc.C b =
          algebraMap K[X] (RatFunc K) (p - C b * q) / algebraMap K[X] (RatFunc K) q := by
        rw [← RatFunc.algebraMap_C, div_sub' hqF, ← map_mul, mul_comm q (C b), ← map_sub]
      cases γ with
      | finite a =>
        rw [evalP1_finite h.natDegree_left_le h.natDegree_right_le, haeval_K, haeval_K] at hβ
        have hqa : q.eval a ≠ 0 := fun hqa0 ↦ by
          rw [hqa0, P1.mkHom_zero_right] at hβ; exact P1.infty_ne_finite b hβ
        rw [P1.mkHom_of_ne_zero _ hqa] at hβ
        have hb_eq : b = p.eval a / q.eval a := (P1.finite_injective hβ).symm
        have hroot : (p - C b * q).eval a = 0 := by simp [hb_eq, div_mul_cancel₀ _ hqa]
        have hndvd_q : ¬ (X - C a) ∣ q := fun hdvd ↦ hqa (dvd_iff_isRoot.mp hdvd)
        have hm := rootMultiplicity_eq_multiplicity (p := p - C b * q) (a := a)
        rw [ite_eq_right_iff.mpr fun h0 ↦ (hsub_ne h0).elim] at hm
        rw [P1.ratFuncPlace_finite, ht0_sub,
          TauCeti.Place.ord_div _ (RatFunc.algebraMap_ne_zero hsub_ne) hqF,
          TauCeti.Place.ord_adicOfIrreducible_algebraMap,
          TauCeti.Place.ord_adicOfIrreducible_algebraMap,
          multiplicity_eq_zero_of_not_dvd hndvd_q, Nat.cast_zero, sub_zero, Nat.cast_pos, ← hm]
        exact (rootMultiplicity_pos hsub_ne).mpr hroot
      | infty =>
        rw [evalP1_infty, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at hβ
        have hqd : q.coeff d ≠ 0 := fun hqd0 ↦ by
          rw [hqd0, P1.mkHom_zero_right] at hβ; exact P1.infty_ne_finite b hβ
        rw [P1.mkHom_of_ne_zero _ hqd] at hβ
        have hb_eq : b = p.coeff d / q.coeff d := (P1.finite_injective hβ).symm
        have hqdeg : q.natDegree = d := h.natDegree_right_eq_of_coeff_ne_zero hqd
        have hdeg_lt : (p - C b * q).natDegree < d := by
          refine lt_of_le_of_ne (natDegree_sub_le _ _ |>.trans
            (max_le h.natDegree_left_le ((natDegree_C_mul_le b q).trans h.natDegree_right_le))) ?_
          intro heq
          have hlc : (p - C b * q).coeff d ≠ 0 := by
            rw [← heq]; exact leadingCoeff_ne_zero.mpr hsub_ne
          apply hlc; simp [hb_eq, div_mul_cancel₀ _ hqd]
        rw [P1.ratFuncPlace_infty, ht0_sub,
          TauCeti.Place.ord_div _ (RatFunc.algebraMap_ne_zero hsub_ne) hqF,
          TauCeti.Place.ord_infty, TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial,
          RatFunc.intDegree_polynomial, hqdeg]
        omega
    have he_sub : eB.symm (algebraMap (RatFunc K) B (RatFunc.X - RatFunc.C b)) =
        t0 - RatFunc.C b := by
      rw [map_sub, map_sub, heB_symm_X, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply K (RatFunc K) B, eB.symm.commutes]
    have hord_eq : γ.ratFuncPlace.ord (t0 - RatFunc.C b) =
        TauCeti.Place.ramificationIdx (RatFunc K) P' * P0.ord (RatFunc.X - RatFunc.C b) := by
      have h1 := TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) P' (RatFunc.X - RatFunc.C b)
      rw [TauCeti.Place.ord_map, he_sub] at h1
      exact h1
    exact TauCeti.Place.ord_X_sub_C_pos_iff.mp
      (pos_of_mul_pos_right (hord_eq ▸ hord_γ_pos) hram_pos.le)
  | infty =>
    have hp0 : p ≠ 0 := by
      rintro rfl
      cases γ with
      | finite a =>
        rw [evalP1_finite (by simp) h.natDegree_right_le, haeval_K, haeval_K] at hβ
        have hqa0 : q.eval a = 0 := by
          by_contra hqa; rw [P1.mkHom_of_ne_zero _ hqa] at hβ; exact P1.finite_ne_infty _ hβ
        obtain ⟨u1, v1, huv1⟩ := h.isCoprime
        have h1 := congrArg (eval a) huv1
        simp [hqa0] at h1
      | infty =>
        rw [evalP1_infty, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at hβ
        have hqd0 : q.coeff d = 0 := by
          by_contra hqd
          rw [P1.mkHom_of_ne_zero _ hqd] at hβ
          exact P1.finite_ne_infty _ hβ
        rcases h.coeff_ne_zero with hp | hq
        · simp at hp
        · exact hq hqd0
    have hpF : algebraMap K[X] (RatFunc K) p ≠ 0 := RatFunc.algebraMap_ne_zero hp0
    have ht0_inv : t0⁻¹ = algebraMap K[X] (RatFunc K) q / algebraMap K[X] (RatFunc K) p :=
      inv_div _ _
    have hord_γ_pos : 0 < γ.ratFuncPlace.ord t0⁻¹ := by
      cases γ with
      | finite a =>
        rw [evalP1_finite h.natDegree_left_le h.natDegree_right_le, haeval_K, haeval_K] at hβ
        have hqa0 : q.eval a = 0 := by
          by_contra hqa; rw [P1.mkHom_of_ne_zero _ hqa] at hβ; exact P1.finite_ne_infty _ hβ
        have hpa : p.eval a ≠ 0 := fun hpa0 ↦ by
          obtain ⟨u1, v1, huv1⟩ := h.isCoprime
          have h1 := congrArg (eval a) huv1
          simp [hpa0, hqa0] at h1
        have hndvd_p : ¬ (X - C a) ∣ p := fun hdvd ↦ hpa (dvd_iff_isRoot.mp hdvd)
        have hm := rootMultiplicity_eq_multiplicity (p := q) (a := a)
        rw [ite_eq_right_iff.mpr fun h0 ↦ (hq0 h0).elim] at hm
        rw [P1.ratFuncPlace_finite, ht0_inv, TauCeti.Place.ord_div _ hqF hpF,
          TauCeti.Place.ord_adicOfIrreducible_algebraMap,
          TauCeti.Place.ord_adicOfIrreducible_algebraMap,
          multiplicity_eq_zero_of_not_dvd hndvd_p, Nat.cast_zero, sub_zero, Nat.cast_pos, ← hm]
        exact (rootMultiplicity_pos hq0).mpr hqa0
      | infty =>
        rw [evalP1_infty, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at hβ
        have hqd0 : q.coeff d = 0 := by
          by_contra hqd
          rw [P1.mkHom_of_ne_zero _ hqd] at hβ; exact P1.finite_ne_infty _ hβ
        have hpd : p.coeff d ≠ 0 := by
          rcases h.coeff_ne_zero with hp | hq
          · exact hp
          · exact (hq hqd0).elim
        have hpdeg : p.natDegree = d := h.natDegree_left_eq_of_coeff_ne_zero hpd
        have hqdeg_lt : q.natDegree < d :=
          lt_of_le_of_ne h.natDegree_right_le fun heq ↦
            leadingCoeff_ne_zero.mpr hq0 (by rw [leadingCoeff, heq, hqd0])
        rw [P1.ratFuncPlace_infty, ht0_inv, TauCeti.Place.ord_div _ hqF hpF,
          TauCeti.Place.ord_infty, TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial,
          RatFunc.intDegree_polynomial, hpdeg]
        omega
    have he_inv : eB.symm (algebraMap (RatFunc K) B (RatFunc.X : RatFunc K)⁻¹) = t0⁻¹ := by
      rw [map_inv₀, map_inv₀, heB_symm_X]
    have hord_eq : γ.ratFuncPlace.ord t0⁻¹ =
        TauCeti.Place.ramificationIdx (RatFunc K) P' * P0.ord (RatFunc.X : RatFunc K)⁻¹ := by
      have h1 := TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) P' (RatFunc.X : RatFunc K)⁻¹
      rw [TauCeti.Place.ord_map, he_inv] at h1
      exact h1
    have hP0_pos : 0 < P0.ord (RatFunc.X : RatFunc K)⁻¹ :=
      pos_of_mul_pos_right (hord_eq ▸ hord_γ_pos) hram_pos.le
    rw [P1.ratFuncPlace_infty]
    refine TauCeti.Place.X_notMem_integers_iff_eq_infty.mp ?_
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg, not_le]
    rw [TauCeti.Place.ord_inv] at hP0_pos
    omega

/-- Divisibility of depth-$n$ preimage polynomial at $u \in F_1.\mathrm{rootSet}\,E$ into
$F_{n+1}$. -/
lemma iteratedPreimagePoly_dvd_succ_of_mem_rootSet_one {E : Type*} [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (n : ℕ) {u : E} (hu : u ∈ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) :
    iteratedPreimagePoly d p q n u ∣
      (iteratedPreimagePoly d p q (n + 1) (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E) := by
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  have hu_tr := transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht hu
  have hsep_u := separable_iteratedPreimagePoly_of_wronskian_ne_zero hd h hW n hu_tr
  let Ω := AlgebraicClosure E
  refine (Polynomial.map_dvd_map' (algebraMap E Ω)).mp ?_
  have hne_uΩ : (iteratedPreimagePoly d p q n u).map (algebraMap E Ω) ≠ 0 :=
    Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h n hu_tr)
  have hsep_Ω : ((iteratedPreimagePoly d p q n u).map (algebraMap E Ω)).Separable :=
    (separable_map (algebraMap E Ω)).mpr hsep_u
  have hsp_uΩ : ((iteratedPreimagePoly d p q n u).map (algebraMap E Ω)).Splits :=
    IsAlgClosed.splits _
  have hsp_n1Ω : (((iteratedPreimagePoly d p q (n + 1) (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).map (algebraMap E Ω)).Splits :=
    IsAlgClosed.splits _
  rw [hsp_uΩ.eq_prod_roots, hsp_n1Ω.eq_prod_roots]
  have hunit_lc : IsUnit (C ((iteratedPreimagePoly d p q n u).map (algebraMap E Ω)).leadingCoeff) :=
    isUnit_C.mpr (IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr hne_uΩ))
  refine hunit_lc.mul_left_dvd.mpr (dvd_mul_of_dvd_right (Multiset.prod_dvd_prod_of_le
    (Multiset.map_le_map ((Multiset.le_iff_subset (nodup_roots hsep_Ω)).mpr fun z hz ↦ ?_))) _)
  rw [mem_roots hne_uΩ] at hz
  have hz_root_u : z ∈ (iteratedPreimagePoly d p q n (algebraMap E Ω u)).rootSet Ω := by
    rw [← map_iteratedPreimagePoly d p q n u, rootSet_map]
    exact (mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n hu_tr)).mpr
      (by rwa [aeval_def, eval₂_eq_eval_map])
  have hu_root_Ω : algebraMap E Ω u ∈
      (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet Ω := by
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h 1 ht),
      show algebraMap E Ω u = (IsScalarTower.toAlgHom (RatFunc K) E Ω) u from rfl,
      aeval_algHom_apply, aeval_eq_zero_of_mem_rootSet hu, map_zero]
  have hz_Fn1 : z ∈ (iteratedPreimagePoly d p q (n + 1) (RatFunc.X : RatFunc K)).rootSet Ω :=
    (mem_rootSet_iteratedPreimagePoly_succ_iff h n ht z).mpr
      ⟨algebraMap E Ω u, hu_root_Ω, hz_root_u⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
    mem_roots (Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h (n + 1) ht))]
  have h0 := aeval_eq_zero_of_mem_rootSet hz_Fn1
  rwa [aeval_def, eval₂_eq_eval_map] at h0

end BranchLocus

section BranchLocusAux

/-- Base-switched inductive branch-place step over `Bu ≃ₐ[K] RatFunc K`. -/
private lemma branchPlaces_Nu_over_Bu.{u, v}
    {K : Type u} [Field K] [IsAlgClosed K]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    (n : ℕ)
    (ih : ∀ {E' : Type v} [Field E'] [Algebra K E'] [Algebra (RatFunc K) E']
        [IsScalarTower K (RatFunc K) E']
        (hsplit : ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
          (algebraMap (RatFunc K) E')).Splits),
      let Fn := iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)
      let En := IntermediateField.adjoin (RatFunc K) (Fn.rootSet E')
      let _ : FiniteDimensional (RatFunc K) En :=
        let _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit
        IsSplittingField.finiteDimensional En Fn
      TauCeti.Place.branchPlaces K En ⊆
        {P | ∃ a ∈ criticalPointsP1 d p q K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
          P = ((evalP1 K d p q)^[m] a).ratFuncPlace})
    {M : Type v} [Field M] [Algebra K M] [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
    {Bu : Type v} [Field Bu] [Algebra K Bu] [Algebra Bu M] [IsScalarTower K Bu M]
    [FiniteDimensional Bu M] (hBu_ff : TauCeti.IsFunctionField K Bu)
    (eBu : RatFunc K ≃ₐ[K] Bu)
    (hcomm : ∀ r : RatFunc K, algebraMap (RatFunc K) M r = algebraMap Bu M (eBu r))
    {Nu : IntermediateField Bu M} [FiniteDimensional Bu Nu]
    {u : M} (hu_eq : algebraMap (RatFunc K) M RatFunc.X = u) (hu_tr : Transcendental K u)
    (hsplit_u : (iteratedPreimagePoly d p q n u).Splits)
    (hNu_sub : Nu.toSubfield =
      Subfield.closure (Set.range (algebraMap Bu M) ∪ (iteratedPreimagePoly d p q n u).rootSet M))
    (P1 : TauCeti.Place K Bu)
    (hP1_br : P1 ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu) K Nu) :
    ∃ a ∈ criticalPointsP1 d p q K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      P1.map eBu.symm = ((evalP1 K d p q)^[m] a).ratFuncPlace := by
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  let Fn : (RatFunc K)[X] := iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)
  have hpoly_eq_u : Fn.map (algebraMap (RatFunc K) M) = iteratedPreimagePoly d p q n u := by
    have := map_iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K) (L := RatFunc K) (M := M)
    rwa [hu_eq] at this
  have hsplit_ih : (Fn.map (algebraMap (RatFunc K) M)).Splits := hpoly_eq_u ▸ hsplit_u
  set M_rf : IntermediateField (RatFunc K) M := IntermediateField.adjoin (RatFunc K) (Fn.rootSet M)
  have _ : FiniteDimensional (RatFunc K) M_rf :=
    let _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit_ih
    IsSplittingField.finiteDimensional M_rf Fn
  have hroot_eq : Fn.rootSet M = (iteratedPreimagePoly d p q n u).rootSet M := by
    ext z
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n ht),
      mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n hu_tr),
      aeval_def, eval₂_eq_eval_map, hpoly_eq_u, aeval_def, eval₂_eq_eval_map,
      Algebra.algebraMap_self, Polynomial.map_id]
  have hrange : Set.range (algebraMap (RatFunc K) M) = Set.range (algebraMap Bu M) := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨eBu r, (hcomm r).symm⟩
    · rintro ⟨b, rfl⟩; exact ⟨eBu.symm b, by rw [hcomm, eBu.apply_symm_apply]⟩
  have hsub_eq : M_rf.toSubfield = Nu.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, hNu_sub, hrange, hroot_eq]
  have hcar (z : M) : z ∈ M_rf ↔ z ∈ Nu := SetLike.ext_iff.mp hsub_eq z
  let eM : M_rf ≃ₐ[K] Nu :=
    { toFun := fun x ↦ ⟨x.1, (hcar x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hcar x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have he_comm : ∀ r : RatFunc K,
      eM (algebraMap (RatFunc K) M_rf r) = algebraMap Bu Nu (eBu r) := fun r ↦
    Subtype.ext (hcomm r)
  set Q1 : TauCeti.Place K (RatFunc K) := P1.map eBu.symm
  have hP1_eq : P1 = Q1.map eBu := (TauCeti.Place.map_map_symm eBu P1).symm
  have hQ1_br : Q1 ∈ TauCeti.Place.branchPlaces K M_rf := by
    rw [TauCeti.Place.mem_branchPlaces_iff]
    intro hunramQ1
    rw [TauCeti.Place.mem_branchPlaces_iff] at hP1_br
    apply hP1_br
    rw [hP1_eq]
    exact (isUnramified_map_iff_of_isAlgClosed (TauCeti.IsFunctionField.ratFunc K) hBu_ff eBu eM
      he_comm Q1).mpr hunramQ1
  exact ih hsplit_ih hQ1_br

private lemma branchPlaces_adjoin_rootSet_iteratedPreimagePoly_succ_aux.{u, v}
    {K : Type u} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (n : ℕ)
    (ih : ∀ {E' : Type v} [Field E'] [Algebra K E'] [Algebra (RatFunc K) E']
        [IsScalarTower K (RatFunc K) E']
        (hsplit : ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
          (algebraMap (RatFunc K) E')).Splits),
      let Fn := iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)
      let En := IntermediateField.adjoin (RatFunc K) (Fn.rootSet E')
      let _ : FiniteDimensional (RatFunc K) En :=
        let _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit
        IsSplittingField.finiteDimensional En Fn
      TauCeti.Place.branchPlaces K En ⊆
        {P | ∃ a ∈ criticalPointsP1 d p q K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
          P = ((evalP1 K d p q)^[m] a).ratFuncPlace})
    {M : Type v} [Field M] [Algebra K M] [Algebra (RatFunc K) M]
    [IsScalarTower K (RatFunc K) M] [FiniteDimensional (RatFunc K) M]
    [Normal (RatFunc K) M] [Algebra.IsSeparable (RatFunc K) M]
    (hsplit_M : ((iteratedPreimagePoly d p q (n + 1) (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) M)).Splits)
    (hM_top : IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q (n + 1) (RatFunc.X : RatFunc K)).rootSet M) = ⊤) :
    TauCeti.Place.branchPlaces K M ⊆
      {P | ∃ a ∈ criticalPointsP1 d p q K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n + 1 ∧
        P = ((evalP1 K d p q)^[m] a).ratFuncPlace} := by
  intro P hP
  have _ : IsGalois (RatFunc K) M := ⟨⟩
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  let F1 : (RatFunc K)[X] := iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)
  let R1 := F1.rootSet M
  let Nu : R1 → IntermediateField (RatFunc K) M := fun u ↦
    IntermediateField.adjoin (RatFunc K)
      (insert (u : M) ((iteratedPreimagePoly d p q n (u : M)).rootSet M))
  have hex_u : ∃ u : R1, P ∈ TauCeti.Place.branchPlaces K (Nu u) := by
    rw [TauCeti.Place.mem_branchPlaces_iff, TauCeti.Place.isUnramified_iff] at hP
    have hnot_top : ¬ P.IsUnramified (k' := K)
        (F' := (⊤ : IntermediateField (RatFunc K) M)) := by
      rw [TauCeti.Place.isUnramified_iff_of_algEquiv P IntermediateField.topEquiv,
        TauCeti.Place.isUnramified_iff]
      exact hP
    rw [TauCeti.Place.isUnramified_iff_forall_le_inertiaField
      (TauCeti.IsFunctionField.ratFunc K)] at hnot_top
    push Not at hnot_top
    obtain ⟨Q, hQ_res, htop_not_le⟩ := hnot_top
    by_contra hall_unram
    push Not at hall_unram
    apply htop_not_le
    rw [← hM_top, IntermediateField.adjoin_le_iff]
    intro z hz
    obtain ⟨u, hu, hzu⟩ := (mem_rootSet_iteratedPreimagePoly_succ_iff h n ht z).mp hz
    have hNu_unram : P.IsUnramified (k' := K) (F' := Nu ⟨u, hu⟩) := by
      by_contra hbr
      exact hall_unram ⟨u, hu⟩ (TauCeti.Place.mem_branchPlaces_iff.mpr hbr)
    have hNu_le := ((TauCeti.Place.isUnramified_iff_forall_le_inertiaField
      (TauCeti.IsFunctionField.ratFunc K) P (Nu ⟨u, hu⟩)).mp hNu_unram) Q hQ_res
    exact hNu_le (IntermediateField.subset_adjoin (RatFunc K) _ (Or.inr hzu))
  obtain ⟨u, hP_Nu⟩ := hex_u
  have hu_root : (u : M) ∈ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet M := u.2
  let Bu : IntermediateField (RatFunc K) M := (RatFunc K)⟮(u : M)⟯
  have hu_Bu : Bu ≤ Nu u :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin (RatFunc K) _ (Or.inl rfl))
  let Nu_over_Bu : IntermediateField Bu M := IntermediateField.extendScalars hu_Bu
  have _ : FiniteDimensional (RatFunc K) Bu := inferInstance
  have _ : FiniteDimensional Bu M := Module.Finite.of_restrictScalars_finite (RatFunc K) Bu M
  have _ : FiniteDimensional Bu Nu_over_Bu := inferInstance
  have _ : FiniteDimensional (RatFunc K) Nu_over_Bu := Module.Finite.trans Bu Nu_over_Bu
  have _ : Algebra.IsIntegral (RatFunc K) Bu := Algebra.IsIntegral.of_finite (RatFunc K) Bu
  have _ : Algebra.IsIntegral Bu Nu_over_Bu := Algebra.IsIntegral.of_finite Bu Nu_over_Bu
  have _ : Algebra.IsIntegral (RatFunc K) Nu_over_Bu :=
    Algebra.IsIntegral.of_finite (RatFunc K) Nu_over_Bu
  have _ : IsScalarTower K (RatFunc K) Nu_over_Bu :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      Subtype.ext (IsScalarTower.algebraMap_apply K (RatFunc K) M c)
  have _ : IsScalarTower (RatFunc K) Bu Nu_over_Bu :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K Bu Nu_over_Bu :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hBu_ff : TauCeti.IsFunctionField K Bu :=
    (TauCeti.IsFunctionField.ratFunc K).finite_extension
  have hNu_ff : TauCeti.IsFunctionField K Nu_over_Bu := hBu_ff.finite_extension
  let eNu : Nu u ≃ₐ[RatFunc K] Nu_over_Bu :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hP_Nu' : P ∈ TauCeti.Place.branchPlaces (k := K) (F := RatFunc K) K Nu_over_Bu := by
    rw [TauCeti.Place.mem_branchPlaces_iff, ← TauCeti.Place.isUnramified_iff_of_algEquiv P eNu]
    exact TauCeti.Place.mem_branchPlaces_iff.mp hP_Nu
  rw [TauCeti.Place.branchPlaces_eq_image_union (k₁ := K) (F₁ := Bu) hNu_ff] at hP_Nu'
  rcases hP_Nu' with ⟨P1, hP1_br, rfl⟩ | hP_Bu
  · have hu_tr : Transcendental K (u : M) :=
      transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht hu_root
    have hsplit_u : (iteratedPreimagePoly d p q n (u : M)).Splits :=
      hsplit_M.of_dvd (Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h (n + 1) ht))
        (iteratedPreimagePoly_dvd_succ_of_mem_rootSet_one hd h hW n hu_root)
    let eBu : RatFunc K ≃ₐ[K] Bu := algEquivAdjoinRootOne h hu_root
    have heBu_X : (eBu RatFunc.X : M) = (u : M) := algEquivAdjoinRootOne_X h hu_root
    have hNu_sub : Nu_over_Bu.toSubfield = Subfield.closure
        (Set.range (algebraMap Bu M) ∪ (iteratedPreimagePoly d p q n (u : M)).rootSet M) := by
      have hcar : (Nu_over_Bu : IntermediateField Bu M).toSubfield = (Nu u).toSubfield := rfl
      rw [hcar, IntermediateField.adjoin_toSubfield]
      refine le_antisymm (Subfield.closure_le.mpr (Set.union_subset ?_ ?_))
        (Subfield.closure_le.mpr (Set.union_subset ?_ ?_))
      · rintro _ ⟨r, rfl⟩
        exact Subfield.subset_closure (Or.inl ⟨algebraMap (RatFunc K) Bu r, rfl⟩)
      · rintro w (rfl | hw)
        · exact Subfield.subset_closure
            (Or.inl ⟨⟨(u : M), mem_adjoin_simple_self (RatFunc K) (u : M)⟩, rfl⟩)
        · exact Subfield.subset_closure (Or.inr hw)
      · rintro _ ⟨⟨b, hb⟩, rfl⟩
        have hle : Bu.toSubfield ≤ (Nu u).toSubfield := by
          rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
          exact Subfield.closure_mono (Set.union_subset Set.subset_union_left
            (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl))))
        exact hle hb
      · intro w hw
        exact Subfield.subset_closure (Or.inr (Or.inr hw))
    obtain ⟨a, ha, m, hm1, hmn, hQ1_eq⟩ :
        ∃ a ∈ criticalPointsP1 d p q K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
          P1.map eBu.symm = ((evalP1 K d p q)^[m] a).ratFuncPlace := by
      let algM_u : Algebra (RatFunc K) M := (Bu.val.toRingHom.comp eBu.toRingHom).toAlgebra
      have hstM_u : @IsScalarTower K (RatFunc K) M _ algM_u.toSMul _ :=
        @IsScalarTower.of_algebraMap_eq K (RatFunc K) M _ _ _ _ algM_u _ fun c ↦ by
          change algebraMap K M c = ((eBu (algebraMap K (RatFunc K) c) : Bu) : M)
          rw [eBu.commutes c]; rfl
      exact @branchPlaces_Nu_over_Bu K _ _ d p q h n ih M _ _ algM_u hstM_u Bu _ _ _ _ _
        hBu_ff eBu (fun _ ↦ rfl) Nu_over_Bu _ (u : M) heBu_X hu_tr hsplit_u hNu_sub P1 hP1_br
    refine ⟨a, ha, m + 1, by omega, by omega, ?_⟩
    have hP1_eq : P1 = (P1.map eBu.symm).map eBu := (TauCeti.Place.map_map_symm eBu P1).symm
    rw [hP1_eq, hQ1_eq, Function.iterate_succ_apply']
    exact restrict_map_ratFuncPlace_eq_evalP1 hd h hu_root ((evalP1 K d p q)^[m] a)
  · have hu_mem_Bu : (u : M) ∈ Bu := mem_adjoin_simple_self (RatFunc K) (u : M)
    have hBu_gen : (RatFunc K)⟮(⟨(u : M), hu_mem_Bu⟩ : Bu)⟯ = ⊤ := by
      rw [eq_top_iff]; rintro ⟨z, hz⟩ _
      have hsub : Bu ≤ ((RatFunc K)⟮(⟨(u : M), hu_mem_Bu⟩ : Bu)⟯).map Bu.val :=
        IntermediateField.adjoin_simple_le_iff.mpr
          ⟨⟨(u : M), hu_mem_Bu⟩, mem_adjoin_simple_self _ _, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hsub hz
      exact (Subtype.ext hyz : y = ⟨z, hz⟩) ▸ hy
    have hu_root_Bu : aeval (⟨(u : M), hu_mem_Bu⟩ : Bu) F1 = 0 := by
      apply Bu.val.injective
      change Bu.val (aeval (⟨(u : M), hu_mem_Bu⟩ : Bu) F1) = 0
      rw [← aeval_algHom_apply Bu.val]
      exact aeval_eq_zero_of_mem_rootSet hu_root
    obtain ⟨a, ha, hPa⟩ :=
      branchPlaces_of_adjoin_root_iteratedPreimagePoly_one_subset hd h hBu_gen hu_root_Bu hP_Bu
    exact ⟨a, ha, 1, le_rfl, Nat.succ_pos n, by simpa using hPa.symm⟩

end BranchLocusAux

section BranchLocus

variable {K : Type*} [Field K]

/-- **Recursive branch-place bound for the level-$n$ Galois preimage field**: over an algebraically
closed field $K$, for $(p, q)$ a rational map pair of formal degree $d \ge 1$ with $W(p, q) \ne 0$,
every branch place of $E_n = (\mathrm{RatFunc}\,K)(F_n^{-1}(0))$ over `RatFunc K` has the form
`((evalP1 K d p q)^[m] a).ratFuncPlace` for some $a \in \mathrm{Crit}_{\mathbb{P}^1}(p, q; K)$ and
$1 \le m \le n$. -/
theorem branchPlaces_adjoin_rootSet_iteratedPreimagePoly_subset [IsAlgClosed K]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (n : ℕ) {E : Type*} [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    (hsplit : ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    let Fn := iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)
    let En := IntermediateField.adjoin (RatFunc K) (Fn.rootSet E)
    let _ : FiniteDimensional (RatFunc K) En :=
      let _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit
      IsSplittingField.finiteDimensional En Fn
    TauCeti.Place.branchPlaces K En ⊆
      {P | ∃ a ∈ criticalPointsP1 d p q K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        P = ((evalP1 K d p q)^[m] a).ratFuncPlace} := by
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  induction n generalizing E with
  | zero =>
    intro F0 E0 _ P hP
    have _ : FiniteDimensional (RatFunc K) E0 :=
      let _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit
      IsSplittingField.finiteDimensional E0 F0
    have hbot : E0 = ⊥ := by
      rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
      intro z hz
      have hz0 := aeval_eq_zero_of_mem_rootSet hz
      dsimp only [F0] at hz0
      rw [iteratedPreimagePoly_zero, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz0
      rw [hz0]; exact (⊥ : IntermediateField (RatFunc K) E).algebraMap_mem _
    have hunram : P.IsUnramified (k' := K) (F' := E0) := by
      let e0 : E0 ≃ₐ[RatFunc K] RatFunc K :=
        (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv (RatFunc K) E)
      rw [TauCeti.Place.isUnramified_iff_of_algEquiv P e0, TauCeti.Place.isUnramified_iff]
      refine ⟨⟨P, P.restrict_self⟩, fun P' hP' ↦ ?_⟩
      rw [TauCeti.Place.restrict_self] at hP'
      rcases hP' with rfl
      exact ⟨TauCeti.Place.ramificationIdx_self P',
        isSeparable_residueField_of_isAlgClosed (TauCeti.IsFunctionField.ratFunc K) P'⟩
    rw [TauCeti.Place.mem_branchPlaces_iff] at hP
    exact (hP hunram).elim
  | succ n ih =>
    intro Fn1 M _ P hP
    have hsfM : IsSplittingField (RatFunc K) M Fn1 :=
      IntermediateField.adjoin_rootSet_isSplittingField hsplit
    have _ : FiniteDimensional (RatFunc K) M := IsSplittingField.finiteDimensional M Fn1
    have _ : Normal (RatFunc K) M := Normal.of_isSplittingField Fn1
    have hsep_n1 := separable_iteratedPreimagePoly_of_wronskian_ne_zero hd h hW (n + 1) ht
    have _ : Algebra.IsSeparable (RatFunc K) M :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable (RatFunc K) E).mpr fun x hx ↦
        hsep_n1.of_dvd (minpoly.dvd (RatFunc K) x (aeval_eq_zero_of_mem_rootSet hx))
    have hsplit_M : (Fn1.map (algebraMap (RatFunc K) M)).Splits := hsfM.splits
    have hM_top : IntermediateField.adjoin (RatFunc K) (Fn1.rootSet M) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨z, hz⟩ _
      have hsub : M ≤ (IntermediateField.adjoin (RatFunc K) (Fn1.rootSet M)).map M.val := by
        refine IntermediateField.adjoin_le_iff.mpr fun w hw ↦ ?_
        have hw_mem : w ∈ M := IntermediateField.subset_adjoin (RatFunc K) _ hw
        have hwM : (⟨w, hw_mem⟩ : M) ∈ Fn1.rootSet M :=
          (mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h (n + 1) ht)).mpr <| by
            apply M.val.injective
            change M.val (aeval (⟨w, hw_mem⟩ : M) Fn1) = 0
            rw [← aeval_algHom_apply M.val]
            exact aeval_eq_zero_of_mem_rootSet hw
        exact ⟨⟨w, hw_mem⟩, IntermediateField.subset_adjoin (RatFunc K) (Fn1.rootSet M) hwM, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hsub hz
      exact (Subtype.ext hyz : y = ⟨z, hz⟩) ▸ hy
    exact branchPlaces_adjoin_rootSet_iteratedPreimagePoly_succ_aux hd h hW n ih hsplit_M
      hM_top hP

end BranchLocus

end Polynomial
