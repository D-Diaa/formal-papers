module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Quillen's Axiom Q for Two-Variable Polynomial Automorphisms over Domains

This module establishes Quillen's Axiom Q (splitting lemma) for `K[X]`-automorphisms of
`MvPolynomial (Fin 2) K[X]` that preserve a localization `locRing S (s * t)` of a subring `S ⊆ K`
at a product of coprime elements `s, t ∈ S` and reduce to the identity at `X = 0`.

## Main declarations

- `Polynomial.PlaneFibration.locRing`: localization subring `S[1/r] ⊆ K` for `r ∈ S`.
- `Polynomial.PlaneFibration.polySub`: subring of `MvPolynomial (Fin 2) K[X]` with coefficients
  in a subring `T ⊆ K`.
- `Polynomial.PlaneFibration.evalAtMap`, `Polynomial.PlaneFibration.evalAtAut`: specialization at
  `X = c` for `MvPolynomial (Fin 2) K[X]` and its `K[X]`-automorphisms.
- `Polynomial.PlaneFibration.quillen_axiom_q_fin_two`: Quillen's splitting lemma for `Fin 2`.
-/

open scoped Polynomial

namespace Polynomial.PlaneFibration

universe u

section SubringLoc

variable {K : Type u} [Field K]

/-- The localization subring `S[1/r] ⊆ K` of a subring `S ⊆ K` away from `r ∈ S`. -/
public def locRing (S : Subring K) (r : S) : Subring K where
  carrier := { x : K | ∃ n : ℕ, (r : K) ^ n * x ∈ S }
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add]
    have heq : (r : K) ^ m * (r : K) ^ n * (x * y) = ((r : K) ^ m * x) * ((r : K) ^ n * y) := by
      ring
    rw [heq]
    exact S.mul_mem hm hn
  one_mem' := ⟨0, by simp [S.one_mem]⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_add]
    have h1 : (r : K) ^ m * (r : K) ^ n * x = (r : K) ^ n * ((r : K) ^ m * x) := by ring
    have h2 : (r : K) ^ m * (r : K) ^ n * y = (r : K) ^ m * ((r : K) ^ n * y) := by ring
    rw [h1, h2]
    exact S.add_mem (S.mul_mem (S.pow_mem r.2 n) hm) (S.mul_mem (S.pow_mem r.2 m) hn)
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [mul_neg]; exact S.neg_mem hn⟩

@[simp]
public theorem mem_locRing_iff {S : Subring K} {r : S} {x : K} :
    x ∈ locRing S r ↔ ∃ n : ℕ, (r : K) ^ n * x ∈ S := Iff.rfl

public theorem le_locRing (S : Subring K) (r : S) : S ≤ locRing S r :=
  fun x hx ↦ ⟨0, by simpa using hx⟩

public theorem locRing_one (S : Subring K) : locRing S 1 = S := by
  ext x
  simp

public theorem locRing_le_locRing_mul_left (S : Subring K) (s t : S) :
    locRing S s ≤ locRing S (s * t) := by
  rintro x ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [Subring.coe_mul, mul_pow, mul_comm ((s : K) ^ n), mul_assoc]
  exact S.mul_mem (S.pow_mem t.2 n) hn

public theorem locRing_le_locRing_mul_right (S : Subring K) (s t : S) :
    locRing S t ≤ locRing S (s * t) := by
  rintro x ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [Subring.coe_mul, mul_pow, mul_assoc]
  exact S.mul_mem (S.pow_mem s.2 n) hn

public theorem locRing_inf_eq_of_isCoprime {S : Subring K} {s t : S} (hcop : IsCoprime s t) :
    locRing S s ⊓ locRing S t = S := by
  apply le_antisymm
  · rintro x ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    obtain ⟨a, b, hab⟩ := IsCoprime.pow (m := m) (n := n) hcop
    have habK : (a : K) * (s : K) ^ m + (b : K) * (t : K) ^ n = 1 := by
      simpa only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_one] using
        congr_arg Subtype.val hab
    have hx : x = (a : K) * ((s : K) ^ m * x) + (b : K) * ((t : K) ^ n * x) := by
      calc x = 1 * x := (one_mul x).symm
        _ = ((a : K) * (s : K) ^ m + (b : K) * (t : K) ^ n) * x := by rw [habK]
        _ = (a : K) * ((s : K) ^ m * x) + (b : K) * ((t : K) ^ n * x) := by ring
    rw [hx]
    exact S.add_mem (S.mul_mem a.2 hm) (S.mul_mem b.2 hn)
  · exact le_inf (le_locRing S s) (le_locRing S t)

end SubringLoc

section PolySubring

variable {K : Type u} [Field K]

/-- Subring of `K[X]` whose coefficients lie in a subring `T ⊆ K`. -/
private noncomputable def uniSub (T : Subring K) : Subring K[X] :=
  (Polynomial.mapRingHom T.subtype).range

private lemma mem_uniSub_iff {T : Subring K} {p : K[X]} :
    p ∈ uniSub T ↔ ∀ k : ℕ, p.coeff k ∈ T := by
  constructor
  · rintro ⟨q, rfl⟩ k
    simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Subring.coe_subtype]
    exact (q.coeff k).2
  · intro hp
    classical
    refine ⟨∑ k ∈ p.support, Polynomial.monomial k ⟨p.coeff k, hp k⟩, ?_⟩
    rw [map_sum]
    simp_rw [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Subring.coe_subtype]
    exact (Polynomial.as_sum_support p).symm

/-- Subring of `MvPolynomial (Fin 2) K[X]` whose `K`-coefficients all lie in a subring `T ⊆ K`. -/
public noncomputable def polySub (T : Subring K) : Subring (MvPolynomial (Fin 2) K[X]) :=
  (MvPolynomial.map (Polynomial.mapRingHom T.subtype)).range

@[simp]
public theorem mem_polySub_iff {T : Subring K} {F : MvPolynomial (Fin 2) K[X]} :
    F ∈ polySub T ↔ ∀ (m : Fin 2 →₀ ℕ) (k : ℕ), (F.coeff m).coeff k ∈ T := by
  constructor
  · rintro ⟨G, rfl⟩ m k
    rw [MvPolynomial.coeff_map]
    simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Subring.coe_subtype]
    exact ((G.coeff m).coeff k).2
  · intro hF
    classical
    have hcoeff : ∀ m : Fin 2 →₀ ℕ, ∃ q : T[X], Polynomial.mapRingHom T.subtype q = F.coeff m :=
      fun m ↦ mem_uniSub_iff.mpr (hF m)
    refine ⟨∑ m ∈ F.support, MvPolynomial.monomial m (Classical.choose (hcoeff m)), ?_⟩
    rw [map_sum]
    simp_rw [MvPolynomial.map_monomial, Classical.choose_spec (hcoeff _)]
    exact (MvPolynomial.as_sum F).symm

public theorem polySub_mono {T₁ T₂ : Subring K} (h : T₁ ≤ T₂) : polySub T₁ ≤ polySub T₂ := by
  intro F hF
  rw [mem_polySub_iff] at hF ⊢
  exact fun m k ↦ h (hF m k)

public theorem polySub_inf {T₁ T₂ : Subring K} : polySub (T₁ ⊓ T₂) = polySub T₁ ⊓ polySub T₂ := by
  ext F
  simp only [Subring.mem_inf, mem_polySub_iff]
  exact ⟨fun h ↦ ⟨fun m k ↦ (h m k).1, fun m k ↦ (h m k).2⟩, fun ⟨h₁, h₂⟩ m k ↦ ⟨h₁ m k, h₂ m k⟩⟩

public theorem C_mem_polySub_of_coeff {T : Subring K} {p : K[X]} (hp : ∀ k, p.coeff k ∈ T) :
    MvPolynomial.C p ∈ polySub T := by
  rw [mem_polySub_iff]
  intro m k
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hp k
  · simp [T.zero_mem]

public theorem X_mem_polySub (T : Subring K) (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) K[X]) ∈ polySub T := by
  rw [mem_polySub_iff]
  intro m k
  rw [MvPolynomial.coeff_X]
  split_ifs
  · rw [Polynomial.coeff_one]; split_ifs <;> simp [T.one_mem, T.zero_mem]
  · simp [T.zero_mem]

public theorem map_mem_polySub_of_X_mem {T : Subring K}
    (f : MvPolynomial (Fin 2) K[X] →ₐ[K[X]] MvPolynomial (Fin 2) K[X])
    (hX : ∀ i : Fin 2, f (MvPolynomial.X i) ∈ polySub T)
    {F : MvPolynomial (Fin 2) K[X]} (hF : F ∈ polySub T) :
    f F ∈ polySub T := by
  obtain ⟨G, rfl⟩ := hF
  induction G using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, f.commutes, MvPolynomial.algebraMap_eq]
    exact C_mem_polySub_of_coeff fun k ↦ by
      simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Subring.coe_subtype]
      exact (p.coeff k).2
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (polySub T).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul]
    exact (polySub T).mul_mem hp (hX i)

public theorem aut_preserves_polySub_iff {T : Subring K}
    (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) :
    (∀ F, F ∈ polySub T ↔ σ F ∈ polySub T) ↔
      (∀ i : Fin 2, σ (MvPolynomial.X i) ∈ polySub T ∧ σ.symm (MvPolynomial.X i) ∈ polySub T) := by
  constructor
  · intro h i
    exact ⟨(h _).mp (X_mem_polySub T i),
      (h _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact X_mem_polySub T i)⟩
  · intro h F
    refine ⟨fun hF ↦ map_mem_polySub_of_X_mem σ.toAlgHom (fun i ↦ (h i).1) hF, fun hσF ↦ ?_⟩
    have hsym := map_mem_polySub_of_X_mem σ.symm.toAlgHom (fun i ↦ (h i).2) hσF
    simpa only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using hsym

/-- Subring of `MvPolynomial (Fin 2) K[X][X]` whose `K`-coefficients all lie in `T`. -/
private noncomputable def polySub2 (T : Subring K) : Subring (MvPolynomial (Fin 2) K[X][X]) :=
  (MvPolynomial.map (Polynomial.mapRingHom (Polynomial.mapRingHom T.subtype))).range

private lemma mem_polySub2_iff {T : Subring K} {F : MvPolynomial (Fin 2) K[X][X]} :
    F ∈ polySub2 T ↔ ∀ (m : Fin 2 →₀ ℕ) (k j : ℕ), ((F.coeff m).coeff k).coeff j ∈ T := by
  constructor
  · rintro ⟨G, rfl⟩ m k j
    rw [MvPolynomial.coeff_map]
    simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Subring.coe_subtype]
    exact (((G.coeff m).coeff k).coeff j).2
  · intro hF
    classical
    have hinner : ∀ (m : Fin 2 →₀ ℕ) (k : ℕ),
        ∃ q : T[X], Polynomial.mapRingHom T.subtype q = (F.coeff m).coeff k :=
      fun m k ↦ mem_uniSub_iff.mpr (hF m k)
    let pLift (m : Fin 2 →₀ ℕ) : T[X][X] :=
      ∑ k ∈ (F.coeff m).support, Polynomial.monomial k (Classical.choose (hinner m k))
    have hpLift : ∀ m : Fin 2 →₀ ℕ,
        Polynomial.mapRingHom (Polynomial.mapRingHom T.subtype) (pLift m) = F.coeff m := by
      intro m
      simp only [pLift, map_sum, Polynomial.coe_mapRingHom, Polynomial.map_monomial]
      simp_rw [← Polynomial.coe_mapRingHom, Classical.choose_spec (hinner m _)]
      exact (Polynomial.as_sum_support (F.coeff m)).symm
    refine ⟨∑ m ∈ F.support, MvPolynomial.monomial m (pLift m), ?_⟩
    rw [map_sum]
    simp_rw [MvPolynomial.map_monomial, hpLift]
    exact (MvPolynomial.as_sum F).symm

private lemma map_mem_polySub2_of_X_mem {T : Subring K}
    (f : MvPolynomial (Fin 2) K[X][X] →ₐ[K[X][X]] MvPolynomial (Fin 2) K[X][X])
    (hX : ∀ i : Fin 2, f (MvPolynomial.X i) ∈ polySub2 T)
    {F : MvPolynomial (Fin 2) K[X][X]} (hF : F ∈ polySub2 T) :
    f F ∈ polySub2 T := by
  obtain ⟨G, rfl⟩ := hF
  induction G using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, f.commutes, MvPolynomial.algebraMap_eq]
    exact ⟨MvPolynomial.C p, by rw [MvPolynomial.map_C]⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (polySub2 T).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul]
    exact (polySub2 T).mul_mem hp (hX i)

end PolySubring

section EvalAndSubst

variable {K : Type u} [Field K]

/-- Specialization map `X ↦ c` from `MvPolynomial (Fin 2) K[X]` to `MvPolynomial (Fin 2) K`. -/
public noncomputable def evalAtMap (c : K) :
    MvPolynomial (Fin 2) K[X] →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.mapAlgHom (Polynomial.aeval c)

@[simp]
public theorem evalAtMap_C (c : K) (p : K[X]) :
    evalAtMap c (MvPolynomial.C p) = MvPolynomial.C (p.eval c) := by
  rw [evalAtMap, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]
  change MvPolynomial.C (Polynomial.aeval c p) = MvPolynomial.C (p.eval c)
  rw [Polynomial.aeval_def]
  rfl

@[simp]
public theorem evalAtMap_X (c : K) (i : Fin 2) :
    evalAtMap c (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [evalAtMap]

/-- Base change of a `K[X]`-algebra endomorphism `f` of `MvPolynomial (Fin 2) K[X]` along
`Polynomial.aeval u : K[X] →ₐ[K] L`. -/
private noncomputable def substEnd {L : Type u} [CommRing L] [Algebra K L]
    (f : MvPolynomial (Fin 2) K[X] →ₐ[K[X]] MvPolynomial (Fin 2) K[X]) (u : L) :
    MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.map (Polynomial.aeval u).toRingHom (f (MvPolynomial.X i))

private lemma substEnd_map {L : Type u} [CommRing L] [Algebra K L]
    (f : MvPolynomial (Fin 2) K[X] →ₐ[K[X]] MvPolynomial (Fin 2) K[X]) (u : L)
    (F : MvPolynomial (Fin 2) K[X]) :
    substEnd f u (MvPolynomial.map (Polynomial.aeval u).toRingHom F) =
      MvPolynomial.map (Polynomial.aeval u).toRingHom (f F) := by
  induction F using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, (substEnd f u).commutes,
      ← MvPolynomial.algebraMap_eq, f.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, hp, map_mul, map_mul]
    simp [substEnd]

private lemma substEnd_comp {L : Type u} [CommRing L] [Algebra K L]
    (f g : MvPolynomial (Fin 2) K[X] →ₐ[K[X]] MvPolynomial (Fin 2) K[X]) (u : L) :
    (substEnd f u).comp (substEnd g u) = substEnd (f.comp g) u := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, substEnd, MvPolynomial.aeval_X]
  exact substEnd_map f u (g (MvPolynomial.X i))

private lemma substEnd_id {L : Type u} [CommRing L] [Algebra K L] (u : L) :
    substEnd (AlgHom.id K[X] (MvPolynomial (Fin 2) K[X])) u =
      AlgHom.id L (MvPolynomial (Fin 2) L) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp [substEnd]

/-- Base change of a `K[X]`-automorphism `σ` of `MvPolynomial (Fin 2) K[X]` along `X ↦ u ∈ L`. -/
private noncomputable def substAut {L : Type u} [CommRing L] [Algebra K L]
    (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) (u : L) :
    MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
  AlgEquiv.ofAlgHom (substEnd σ.toAlgHom u) (substEnd σ.symm.toAlgHom u)
    (by rw [substEnd_comp]; convert substEnd_id u; ext x; simp)
    (by rw [substEnd_comp]; convert substEnd_id u; ext x; simp)

private lemma substAut_X {L : Type u} [CommRing L] [Algebra K L]
    (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) (u : L) (i : Fin 2) :
    substAut σ u (MvPolynomial.X i) =
      MvPolynomial.map (Polynomial.aeval u).toRingHom (σ (MvPolynomial.X i)) := by
  simp [substAut, substEnd]

private lemma substAut_symm {L : Type u} [CommRing L] [Algebra K L]
    (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) (u : L) :
    (substAut σ u).symm = substAut σ.symm u := rfl

private lemma substAut_eq_self (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) :
    substAut σ Polynomial.X = σ := by
  have haev : (Polynomial.aeval (Polynomial.X : K[X])).toRingHom = RingHom.id K[X] := by
    ext <;> simp
  apply AlgEquiv.coe_toAlgHom_injective
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  change substAut σ Polynomial.X (MvPolynomial.X i) = σ (MvPolynomial.X i)
  rw [substAut_X, haev, MvPolynomial.map_id]

private lemma map_substAut {L₁ L₂ : Type u} [CommRing L₁] [Algebra K L₁]
    [CommRing L₂] [Algebra K L₂] (φ : L₁ →ₐ[K] L₂)
    (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) (u : L₁)
    (G : MvPolynomial (Fin 2) L₁) :
    MvPolynomial.map φ.toRingHom (substAut σ u G) =
      substAut σ (φ u) (MvPolynomial.map φ.toRingHom G) := by
  have hcomp : φ.toRingHom.comp (Polynomial.aeval (R := K) u).toRingHom =
      (Polynomial.aeval (R := K) (φ u)).toRingHom :=
    Polynomial.ringHom_ext' (by ext c; simp [AlgHom.commutes]) (by simp)
  induction G using MvPolynomial.induction_on with
  | C l =>
    rw [← MvPolynomial.algebraMap_eq, (substAut σ u).commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, (substAut σ (φ u)).commutes,
      MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, substAut_X, MvPolynomial.map_map, hcomp]

/-- Specialization of a `K[X]`-automorphism `σ` of `MvPolynomial (Fin 2) K[X]` at `X = c ∈ K`. -/
public noncomputable def evalAtAut (c : K)
    (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  substAut σ c

@[simp]
public theorem evalAtAut_X (c : K)
    (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) (i : Fin 2) :
    evalAtAut c σ (MvPolynomial.X i) = evalAtMap c (σ (MvPolynomial.X i)) := by
  exact substAut_X σ c i

public theorem evalAtMap_comp_aut (c : K)
    (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X])
    (F : MvPolynomial (Fin 2) K[X]) :
    evalAtMap c (σ F) = evalAtAut c σ (evalAtMap c F) :=
  (substEnd_map σ.toAlgHom c F).symm

@[simp]
public theorem evalAtAut_refl (c : K) :
    evalAtAut c (AlgEquiv.refl : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) =
      AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact substEnd_id c

public theorem evalAtAut_trans (c : K)
    (σ τ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) :
    evalAtAut c (σ.trans τ) = (evalAtAut c σ).trans (evalAtAut c τ) := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact (substEnd_comp τ.toAlgHom σ.toAlgHom c).symm

public theorem evalAtAut_symm (c : K)
    (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]) :
    evalAtAut c σ.symm = (evalAtAut c σ).symm := by
  apply AlgEquiv.coe_toAlgHom_injective
  rfl

end EvalAndSubst

section QuillenAxiomQ

variable {K : Type u} [Field K]

private lemma aeval_mul_X_mem_uniSub {T : Subring K} {c : K} (hc : c ∈ T) {p : K[X]}
    (hp : p ∈ uniSub T) : Polynomial.aeval (Polynomial.C c * Polynomial.X) p ∈ uniSub T := by
  rw [Polynomial.as_sum_support_C_mul_X_pow p]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  refine (uniSub T).sum_mem fun k _ ↦ (uniSub T).mul_mem ?_
    ((uniSub T).pow_mem ((uniSub T).mul_mem ?_ ?_) k)
  · exact mem_uniSub_iff.mpr fun j ↦ by
      change (Polynomial.C (p.coeff k)).coeff j ∈ T
      rw [Polynomial.coeff_C]; split_ifs
      · exact mem_uniSub_iff.mp hp k
      · exact T.zero_mem
  · exact mem_uniSub_iff.mpr fun j ↦ by
      rw [Polynomial.coeff_C]; split_ifs
      · exact hc
      · exact T.zero_mem
  · exact mem_uniSub_iff.mpr fun j ↦ by
      rw [Polynomial.coeff_X]; split_ifs <;> simp [T.one_mem, T.zero_mem]

private lemma aeval_scale_mem_uniSub {S : Subring K} {r a : S} {N : ℕ} {q : K[X]}
    (hq0 : q.coeff 0 ∈ locRing S r)
    (hqk : ∀ k : ℕ, 1 ≤ k → (a : K) ^ N * q.coeff k ∈ locRing S r)
    (c : S) :
    Polynomial.aeval (Polynomial.C ((c : K) * (a : K) ^ N) * Polynomial.X) q ∈
      uniSub (locRing S r) := by
  rw [Polynomial.as_sum_support_C_mul_X_pow q, map_sum]
  refine (uniSub (locRing S r)).sum_mem fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  have heq : (algebraMap K K[X]) (q.coeff k) *
      (Polynomial.C ((c : K) * (a : K) ^ N) * Polynomial.X) ^ k =
      Polynomial.C (q.coeff k * ((c : K) * (a : K) ^ N) ^ k) * Polynomial.X ^ k := by
    rw [mul_pow, ← map_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  rw [heq]
  refine (uniSub (locRing S r)).mul_mem ?_ ((uniSub (locRing S r)).pow_mem
    (mem_uniSub_iff.mpr fun j ↦ by
      rw [Polynomial.coeff_X]
      split_ifs <;> simp [(locRing S r).one_mem, (locRing S r).zero_mem]) k)
  refine mem_uniSub_iff.mpr fun j ↦ ?_
  rw [Polynomial.coeff_C]
  split_ifs
  · rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hq0
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsplit : q.coeff k * ((c : K) * (a : K) ^ N) ^ k =
          ((a : K) ^ N * q.coeff k) * ((c : K) ^ k * (a : K) ^ (N * (k - 1))) := by
        rw [mul_pow, ← pow_mul]
        have hpow : (a : K) ^ (N * k) = (a : K) ^ N * (a : K) ^ (N * (k - 1)) := by
          rw [← pow_add]
          congr 1
          have := Nat.sub_add_cancel hk1
          calc N * k = N * (k - 1 + 1) := by rw [this]
            _ = N + N * (k - 1) := by ring
        rw [hpow]; ring
      rw [hsplit]
      exact (locRing S r).mul_mem (hqk k hk1)
        (le_locRing S r (S.mul_mem (S.pow_mem c.2 k) (S.pow_mem a.2 _)))
  · exact (locRing S r).zero_mem

/-- **Quillen's Axiom Q (Splitting Lemma) for `Fin 2`**: if `s, t ∈ S` are coprime in a subring
`S ⊆ K` and `σ ∈ Aut_{K[X]}(K[X][Y_0, Y_1])` preserves `polySub (locRing S (s * t))` and reduces
to the identity at `X = 0`, then `σ = σ₁ ∘ σ₂` with `σ₁` preserving `polySub (locRing S s)`,
`σ₂` preserving `polySub (locRing S t)`, and both reducing to the identity at `X = 0`. -/
public theorem quillen_axiom_q_fin_two {S : Subring K} {s t : S} (hcop : IsCoprime s t)
    (σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X])
    (hσ_st : ∀ F, F ∈ polySub (locRing S (s * t)) ↔ σ F ∈ polySub (locRing S (s * t)))
    (hσ_0 : evalAtAut 0 σ = AlgEquiv.refl) :
    ∃ (σ₁ σ₂ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X]),
      (∀ F, F ∈ polySub (locRing S s) ↔ σ₁ F ∈ polySub (locRing S s)) ∧
      (∀ F, F ∈ polySub (locRing S t) ↔ σ₂ F ∈ polySub (locRing S t)) ∧
      evalAtAut 0 σ₁ = AlgEquiv.refl ∧ evalAtAut 0 σ₂ = AlgEquiv.refl ∧
      σ₂.trans σ₁ = σ := by
  classical
  let Tst := locRing S (s * t)
  let Ts := locRing S s
  let Tt := locRing S t
  have hσ_X : ∀ i : Fin 2, σ (MvPolynomial.X i) ∈ polySub Tst ∧
      σ.symm (MvPolynomial.X i) ∈ polySub Tst :=
    (aut_preserves_polySub_iff σ).mp hσ_st
  -- Step 1: Build the two-parameter shift `θ(W, Z) = σ(W + Z) ∘ σ(W)⁻¹` over `L = K[X][X]`.
  let W : K[X][X] := Polynomial.C Polynomial.X
  let Z : K[X][X] := Polynomial.X
  let θ : MvPolynomial (Fin 2) K[X][X] ≃ₐ[K[X][X]] MvPolynomial (Fin 2) K[X][X] :=
    (substAut σ W).symm.trans (substAut σ (W + Z))
  have hmap_polySub2 : ∀ (u : K[X][X]) (_ : ∀ k j, (u.coeff k).coeff j ∈ Tst)
      (F : MvPolynomial (Fin 2) K[X]), F ∈ polySub Tst →
        MvPolynomial.map (Polynomial.aeval u).toRingHom F ∈ polySub2 Tst := by
    intro u hu F hF
    obtain ⟨G, rfl⟩ := hF
    induction G using MvPolynomial.induction_on with
    | C p =>
      rw [MvPolynomial.map_C, MvPolynomial.map_C]
      have hp_mem : ∀ q : Tst[X],
          Polynomial.aeval u (Polynomial.map Tst.subtype q) ∈
            (Polynomial.mapRingHom (Polynomial.mapRingHom Tst.subtype)).range := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ =>
          rw [Polynomial.map_add, map_add]
          exact Subring.add_mem _ h₁ h₂
        | monomial n c =>
          rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]
          refine Subring.mul_mem _ ⟨Polynomial.C (Polynomial.C c), by simp⟩
            (Subring.pow_mem _ ?_ n)
          have hu' : MvPolynomial.C u ∈ polySub2 Tst := by
            rw [mem_polySub2_iff]
            intro m k j
            rw [MvPolynomial.coeff_C]
            split_ifs
            · exact hu k j
            · simp [Tst.zero_mem]
          obtain ⟨Gu, hGu⟩ := hu'
          refine ⟨Gu.coeff 0, ?_⟩
          have h0 := congr_arg (fun H : MvPolynomial (Fin 2) K[X][X] ↦ H.coeff 0) hGu
          simpa only [MvPolynomial.coeff_map, MvPolynomial.coeff_C, ite_true] using h0
      obtain ⟨q', hq'⟩ := hp_mem p
      exact ⟨MvPolynomial.C q', by rw [MvPolynomial.map_C]; exact congr_arg MvPolynomial.C hq'⟩
    | add p q hp hq =>
      rw [map_add, map_add]
      exact (polySub2 Tst).add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.map_X]
      exact (polySub2 Tst).mul_mem hp ⟨MvPolynomial.X i, by rw [MvPolynomial.map_X]⟩
  have hW_mem : ∀ k j, (W.coeff k).coeff j ∈ Tst := fun k j ↦ by
    change ((Polynomial.C Polynomial.X : K[X][X]).coeff k).coeff j ∈ Tst
    rw [Polynomial.coeff_C]; split_ifs
    · rw [Polynomial.coeff_X]; split_ifs <;> simp [Tst.one_mem, Tst.zero_mem]
    · simp [Tst.zero_mem]
  have hWZ_mem : ∀ k j, ((W + Z).coeff k).coeff j ∈ Tst := fun k j ↦ by
    rw [Polynomial.coeff_add, Polynomial.coeff_add]
    refine Tst.add_mem (hW_mem k j) ?_
    change ((Polynomial.X : K[X][X]).coeff k).coeff j ∈ Tst
    rw [Polynomial.coeff_X]; split_ifs
    · rw [Polynomial.coeff_one]; split_ifs <;> simp [Tst.one_mem, Tst.zero_mem]
    · simp [Tst.zero_mem]
  have hθ_mem : ∀ i : Fin 2, θ (MvPolynomial.X i) ∈ polySub2 Tst ∧
      θ.symm (MvPolynomial.X i) ∈ polySub2 Tst := by
    intro i
    have hsubW_symm : ∀ j, (substAut σ W).symm (MvPolynomial.X j) ∈ polySub2 Tst := fun j ↦ by
      rw [substAut_symm, substAut_X]
      exact hmap_polySub2 W hW_mem _ (hσ_X j).2
    have hsubW : ∀ j, substAut σ W (MvPolynomial.X j) ∈ polySub2 Tst := fun j ↦ by
      rw [substAut_X]
      exact hmap_polySub2 W hW_mem _ (hσ_X j).1
    have hsubWZ : ∀ j, substAut σ (W + Z) (MvPolynomial.X j) ∈ polySub2 Tst := fun j ↦ by
      rw [substAut_X]
      exact hmap_polySub2 (W + Z) hWZ_mem _ (hσ_X j).1
    have hsubWZ_symm : ∀ j, (substAut σ (W + Z)).symm (MvPolynomial.X j) ∈ polySub2 Tst :=
      fun j ↦ by
        rw [substAut_symm, substAut_X]
        exact hmap_polySub2 (W + Z) hWZ_mem _ (hσ_X j).2
    constructor
    · exact map_mem_polySub2_of_X_mem (substAut σ (W + Z)).toAlgHom hsubWZ (hsubW_symm i)
    · exact map_mem_polySub2_of_X_mem (substAut σ W).toAlgHom hsubW (hsubWZ_symm i)
  -- Step 2: Check that `θ(W, 0) = id` and `θ⁻¹(W, 0) = id`.
  let evZ0 : K[X][X] →ₐ[K] K[X] := (Polynomial.aeval (0 : K[X])).restrictScalars K
  have hevZ0_W : evZ0 W = Polynomial.X := by simp [evZ0, W]
  have hevZ0_WZ : evZ0 (W + Z) = Polynomial.X := by simp [evZ0, W, Z]
  have hθ_Z0 : ∀ i : Fin 2,
      MvPolynomial.map evZ0.toRingHom (θ (MvPolynomial.X i)) = MvPolynomial.X i ∧
      MvPolynomial.map evZ0.toRingHom (θ.symm (MvPolynomial.X i)) = MvPolynomial.X i := by
    intro i
    constructor
    · change MvPolynomial.map evZ0.toRingHom
        (substAut σ (W + Z) ((substAut σ W).symm (MvPolynomial.X i))) = MvPolynomial.X i
      rw [map_substAut, substAut_symm, map_substAut, hevZ0_WZ, hevZ0_W, MvPolynomial.map_X,
        ← substAut_symm, AlgEquiv.apply_symm_apply]
    · change MvPolynomial.map evZ0.toRingHom
        (substAut σ W ((substAut σ (W + Z)).symm (MvPolynomial.X i))) = MvPolynomial.X i
      rw [map_substAut, substAut_symm, map_substAut, hevZ0_W, hevZ0_WZ, MvPolynomial.map_X,
        ← substAut_symm, AlgEquiv.apply_symm_apply]
  -- Step 3: Pick exponents `M` (clearing `t` in `θ, θ⁻¹`) and `N` (clearing `s` in `σ, σ⁻¹`).
  have hclear_t : ∀ c : K, c ∈ Tst → ∃ n : ℕ, (t : K) ^ n * c ∈ Ts := by
    rintro c ⟨n, hn⟩
    refine ⟨n, n, ?_⟩
    have heq : (s : K) ^ n * ((t : K) ^ n * c) = ((s * t : S) : K) ^ n * c := by
      rw [Subring.coe_mul, mul_pow]; ring
    rw [heq]; exact hn
  have hclear_s : ∀ c : K, c ∈ Tst → ∃ n : ℕ, (s : K) ^ n * c ∈ Tt := by
    rintro c ⟨n, hn⟩
    refine ⟨n, n, ?_⟩
    have heq : (t : K) ^ n * ((s : K) ^ n * c) = ((s * t : S) : K) ^ n * c := by
      rw [Subring.coe_mul, mul_pow]; ring
    rw [heq]; exact hn
  let expT (c : K) : ℕ := if h : c ∈ Tst then Classical.choose (hclear_t c h) else 0
  let expS (c : K) : ℕ := if h : c ∈ Tst then Classical.choose (hclear_s c h) else 0
  have hexpT : ∀ (c : K) (_ : c ∈ Tst) (M : ℕ), expT c ≤ M → (t : K) ^ M * c ∈ Ts := by
    intro c hc M hle
    have h1 : (t : K) ^ expT c * c ∈ Ts := by
      simp only [expT, hc, ↓reduceDIte]; exact Classical.choose_spec (hclear_t c hc)
    have hpow : (t : K) ^ M * c = (t : K) ^ (M - expT c) * ((t : K) ^ expT c * c) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    exact Ts.mul_mem (le_locRing S s (S.pow_mem t.2 _)) h1
  have hexpS : ∀ (c : K) (_ : c ∈ Tst) (N : ℕ), expS c ≤ N → (s : K) ^ N * c ∈ Tt := by
    intro c hc N hle
    have h1 : (s : K) ^ expS c * c ∈ Tt := by
      simp only [expS, hc, ↓reduceDIte]; exact Classical.choose_spec (hclear_s c hc)
    have hpow : (s : K) ^ N * c = (s : K) ^ (N - expS c) * ((s : K) ^ expS c * c) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    exact Tt.mul_mem (le_locRing S t (S.pow_mem s.2 _)) h1
  let supPoly2 (G : MvPolynomial (Fin 2) K[X][X]) : ℕ :=
    G.support.sup fun m ↦ (G.coeff m).support.sup fun k ↦
      ((G.coeff m).coeff k).support.sup fun j ↦ expT (((G.coeff m).coeff k).coeff j)
  let supPoly1 (F : MvPolynomial (Fin 2) K[X]) : ℕ :=
    F.support.sup fun m ↦ (F.coeff m).support.sup fun k ↦ expS ((F.coeff m).coeff k)
  let M : ℕ := (Finset.univ : Finset (Fin 2)).sup fun i ↦
    max (supPoly2 (θ (MvPolynomial.X i))) (supPoly2 (θ.symm (MvPolynomial.X i)))
  let N : ℕ := (Finset.univ : Finset (Fin 2)).sup fun i ↦
    max (supPoly1 (σ (MvPolynomial.X i))) (supPoly1 (σ.symm (MvPolynomial.X i)))
  -- Step 4: Bezout identity `a * s^N + b * t^M = 1` in `S`, define `σ₂` and `σ₁`.
  obtain ⟨a, b, hab⟩ := IsCoprime.pow (m := N) (n := M) hcop
  have habK : (a : K) * (s : K) ^ N + (b : K) * (t : K) ^ M = 1 := by
    simpa only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_one] using
      congr_arg Subtype.val hab
  let u₂ : K[X] := Polynomial.C ((a : K) * (s : K) ^ N) * Polynomial.X
  let uZ : K[X] := Polynomial.C ((b : K) * (t : K) ^ M) * Polynomial.X
  let σ₂ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X] := substAut σ u₂
  let σ₁ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X] := σ₂.symm.trans σ
  have hσ₂_0 : evalAtAut 0 σ₂ = AlgEquiv.refl := by
    apply AlgEquiv.coe_toAlgHom_injective
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change evalAtAut 0 σ₂ (MvPolynomial.X i) = MvPolynomial.X i
    rw [evalAtAut_X]
    change MvPolynomial.map (Polynomial.aeval (0 : K)).toRingHom
      (substAut σ u₂ (MvPolynomial.X i)) = MvPolynomial.X i
    rw [map_substAut (Polynomial.aeval (0 : K)) σ u₂ (MvPolynomial.X i), MvPolynomial.map_X]
    have hu₂0 : Polynomial.aeval (0 : K) u₂ = 0 := by simp [u₂]
    rw [hu₂0]
    exact congr_arg (fun e : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K ↦
      e (MvPolynomial.X i)) hσ_0
  have hσ₁_0 : evalAtAut 0 σ₁ = AlgEquiv.refl := by
    rw [evalAtAut_trans, evalAtAut_symm, hσ₂_0, hσ_0]
    ext x; simp
  -- Step 5: Verify `σ₂` preserves `polySub Tt`.
  have hσ₂_mem : ∀ F, F ∈ polySub Tt ↔ σ₂ F ∈ polySub Tt := by
    rw [aut_preserves_polySub_iff]
    have hgen : ∀ (τ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X])
        (_ : ∀ i, τ (MvPolynomial.X i) ∈ polySub Tst)
        (_ : evalAtAut 0 τ = AlgEquiv.refl)
        (_ : ∀ i, supPoly1 (τ (MvPolynomial.X i)) ≤ N) (i : Fin 2),
        substAut τ u₂ (MvPolynomial.X i) ∈ polySub Tt := by
      intro τ hτ_st hτ_0 hτ_le i
      rw [substAut_X, mem_polySub_iff]
      intro m k
      rw [MvPolynomial.coeff_map]
      have h0_eq : ((τ (MvPolynomial.X i)).coeff m).coeff 0 =
          ((MvPolynomial.X i : MvPolynomial (Fin 2) K).coeff m) := by
        have h1 := congr_arg (fun e : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K ↦
          (e (MvPolynomial.X i)).coeff m) hτ_0
        simp only [evalAtAut_X, AlgEquiv.coe_refl, id_eq] at h1
        change (MvPolynomial.map (Polynomial.aeval (0 : K)).toRingHom
          (τ (MvPolynomial.X i))).coeff m = _ at h1
        rw [MvPolynomial.coeff_map] at h1
        simpa [Polynomial.coeff_zero_eq_eval_zero] using h1
      have hq0 : ((τ (MvPolynomial.X i)).coeff m).coeff 0 ∈ Tt := by
        rw [h0_eq, MvPolynomial.coeff_X]; split_ifs <;> simp [Tt.one_mem, Tt.zero_mem]
      have hqk : ∀ k' : ℕ, 1 ≤ k' →
          (s : K) ^ N * ((τ (MvPolynomial.X i)).coeff m).coeff k' ∈ Tt := by
        intro k' _
        by_cases hm : m ∈ (τ (MvPolynomial.X i)).support
        · by_cases hk' : k' ∈ ((τ (MvPolynomial.X i)).coeff m).support
          · refine hexpS _ (mem_polySub_iff.mp (hτ_st i) m k') N ?_
            exact le_trans (le_trans (Finset.le_sup (f := fun k'' ↦
              expS (((τ (MvPolynomial.X i)).coeff m).coeff k'')) hk')
              (Finset.le_sup (f := fun m' ↦ ((τ (MvPolynomial.X i)).coeff m').support.sup fun k'' ↦
                expS (((τ (MvPolynomial.X i)).coeff m').coeff k'')) hm)) (hτ_le i)
          · rw [Polynomial.notMem_support_iff.mp hk', mul_zero]; exact Tt.zero_mem
        · rw [MvPolynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero, mul_zero]
          exact Tt.zero_mem
      exact mem_uniSub_iff.mp (aeval_scale_mem_uniSub hq0 hqk a) k
    intro i
    refine ⟨hgen σ (fun j ↦ (hσ_X j).1) hσ_0 (fun j ↦
      le_trans (le_max_left _ _) (Finset.le_sup (f := fun j' : Fin 2 ↦
        max (supPoly1 (σ (MvPolynomial.X j'))) (supPoly1 (σ.symm (MvPolynomial.X j'))))
          (Finset.mem_univ j))) i,
      ?_⟩
    rw [substAut_symm]
    exact hgen σ.symm (fun j ↦ (hσ_X j).2)
      (by rw [evalAtAut_symm, hσ_0]; rfl)
      (fun j ↦ le_trans (le_max_right _ _) (Finset.le_sup (f := fun j' : Fin 2 ↦
        max (supPoly1 (σ (MvPolynomial.X j'))) (supPoly1 (σ.symm (MvPolynomial.X j'))))
          (Finset.mem_univ j))) i
  -- Step 6: Verify `σ₁` preserves `polySub Ts` by specializing `θ(W, Z)` at `W ↦ u₂, Z ↦ uZ`.
  let φ₁ : K[X][X] →ₐ[K] K[X] :=
    (Polynomial.aeval uZ).restrictScalars K |>.comp
      ((Polynomial.mapAlgHom (Polynomial.aeval u₂)).restrictScalars K)
  have hφ₁_C : ∀ p : K[X], φ₁ (Polynomial.C p) = Polynomial.aeval u₂ p := fun p ↦ by
    simp [φ₁]
  have hφ₁_X : φ₁ Polynomial.X = uZ := by simp [φ₁]
  have hφ₁_W : φ₁ W = u₂ := by simp [W, hφ₁_C]
  have hφ₁_WZ : φ₁ (W + Z) = Polynomial.X := by
    rw [map_add, hφ₁_W, hφ₁_X]
    change Polynomial.C ((a : K) * (s : K) ^ N) * Polynomial.X +
      Polynomial.C ((b : K) * (t : K) ^ M) * Polynomial.X = Polynomial.X
    rw [← add_mul, ← Polynomial.C_add, habK, Polynomial.C_1, one_mul]
  have hσ₁_eq : ∀ i : Fin 2,
      σ₁ (MvPolynomial.X i) = MvPolynomial.map φ₁.toRingHom (θ (MvPolynomial.X i)) ∧
      σ₁.symm (MvPolynomial.X i) = MvPolynomial.map φ₁.toRingHom (θ.symm (MvPolynomial.X i)) := by
    intro i
    constructor
    · change σ (σ₂.symm (MvPolynomial.X i)) = MvPolynomial.map φ₁.toRingHom
        (substAut σ (W + Z) ((substAut σ W).symm (MvPolynomial.X i)))
      rw [map_substAut, substAut_symm, substAut_symm, map_substAut, hφ₁_WZ, hφ₁_W,
        MvPolynomial.map_X, substAut_eq_self]
    · change σ₂ (σ.symm (MvPolynomial.X i)) = MvPolynomial.map φ₁.toRingHom
        (substAut σ W ((substAut σ (W + Z)).symm (MvPolynomial.X i)))
      rw [map_substAut, substAut_symm, map_substAut, hφ₁_W, hφ₁_WZ, MvPolynomial.map_X,
        substAut_eq_self]
  have hσ₁_mem : ∀ F, F ∈ polySub Ts ↔ σ₁ F ∈ polySub Ts := by
    rw [aut_preserves_polySub_iff]
    have hspec : ∀ (G : MvPolynomial (Fin 2) K[X][X]) (_ : G ∈ polySub2 Tst)
        (_ : MvPolynomial.map evZ0.toRingHom G = MvPolynomial.X 0 ∨
          MvPolynomial.map evZ0.toRingHom G = MvPolynomial.X 1)
        (_ : supPoly2 G ≤ M),
        MvPolynomial.map φ₁.toRingHom G ∈ polySub Ts := by
      intro G hG_st hG_Z0 hG_le
      rw [mem_polySub_iff]
      intro m k
      rw [MvPolynomial.coeff_map]
      refine mem_uniSub_iff.mp ?_ k
      let P : K[X][X] := G.coeff m
      change φ₁ P ∈ uniSub Ts
      rw [Polynomial.as_sum_support_C_mul_X_pow P]
      simp only [map_sum, map_mul, map_pow, hφ₁_C, hφ₁_X]
      refine (uniSub Ts).sum_mem fun d hd ↦ ?_
      rcases eq_or_ne d 0 with rfl | hd0
      · rw [pow_zero, mul_one]
        have hP0_mem : P.coeff 0 ∈ uniSub Ts := by
          have hP0_eq : P.coeff 0 = (MvPolynomial.map evZ0.toRingHom G).coeff m := by
            rw [MvPolynomial.coeff_map]
            simp [P, evZ0, Polynomial.coeff_zero_eq_eval_zero]
          rw [hP0_eq]
          rcases hG_Z0 with h0 | h1
          · rw [h0]; exact mem_uniSub_iff.mpr fun j ↦
              mem_polySub_iff.mp (X_mem_polySub Ts 0) m j
          · rw [h1]; exact mem_uniSub_iff.mpr fun j ↦
              mem_polySub_iff.mp (X_mem_polySub Ts 1) m j
        exact aeval_mul_X_mem_uniSub (le_locRing S s (S.mul_mem a.2 (S.pow_mem s.2 N))) hP0_mem
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have huZ_split : uZ ^ d = Polynomial.C ((t : K) ^ M) *
            (Polynomial.C ((b : K) ^ d * (t : K) ^ (M * (d - 1))) * Polynomial.X ^ d) := by
          change (Polynomial.C ((b : K) * (t : K) ^ M) * Polynomial.X) ^ d = _
          rw [mul_pow, ← map_pow, ← mul_assoc, ← Polynomial.C_mul, mul_pow, ← pow_mul]
          congr 2
          have hpow : (t : K) ^ (M * d) = (t : K) ^ M * (t : K) ^ (M * (d - 1)) := by
            rw [← pow_add]
            congr 1
            have := Nat.sub_add_cancel hd1
            calc M * d = M * (d - 1 + 1) := by rw [this]
              _ = M + M * (d - 1) := by ring
          rw [hpow]; ring
        rw [huZ_split, ← mul_assoc]
        have hmul_mem : Polynomial.aeval u₂ (P.coeff d) * Polynomial.C ((t : K) ^ M) ∈
            uniSub Ts := by
          have hpull : Polynomial.aeval u₂ (P.coeff d) * Polynomial.C ((t : K) ^ M) =
              Polynomial.aeval u₂ (Polynomial.C ((t : K) ^ M) * P.coeff d) := by
            rw [map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq, mul_comm]
          rw [hpull]
          refine aeval_mul_X_mem_uniSub (le_locRing S s (S.mul_mem a.2 (S.pow_mem s.2 N)))
            (mem_uniSub_iff.mpr fun j ↦ ?_)
          rw [Polynomial.coeff_C_mul]
          by_cases hm : m ∈ G.support
          · by_cases hj : j ∈ (P.coeff d).support
            · refine hexpT _ (mem_polySub2_iff.mp hG_st m d j) M ?_
              have h1 : expT ((P.coeff d).coeff j) ≤
                  (P.coeff d).support.sup (fun j' ↦ expT ((P.coeff d).coeff j')) :=
                Finset.le_sup (f := fun j' ↦ expT ((P.coeff d).coeff j')) hj
              have h2 : (P.coeff d).support.sup (fun j' ↦ expT ((P.coeff d).coeff j')) ≤
                  P.support.sup (fun d' ↦ (P.coeff d').support.sup fun j' ↦
                    expT ((P.coeff d').coeff j')) :=
                Finset.le_sup (f := fun d' ↦ (P.coeff d').support.sup fun j' ↦
                  expT ((P.coeff d').coeff j')) hd
              have h3 : P.support.sup (fun d' ↦ (P.coeff d').support.sup fun j' ↦
                  expT ((P.coeff d').coeff j')) ≤ supPoly2 G :=
                Finset.le_sup (f := fun m' ↦ (G.coeff m').support.sup fun d' ↦
                  ((G.coeff m').coeff d').support.sup fun j' ↦
                    expT (((G.coeff m').coeff d').coeff j')) hm
              exact le_trans (le_trans (le_trans h1 h2) h3) hG_le
            · rw [Polynomial.notMem_support_iff.mp hj, mul_zero]; exact Ts.zero_mem
          · have hP0 : P = 0 := MvPolynomial.notMem_support_iff.mp hm
            rw [hP0, Polynomial.coeff_zero, Polynomial.coeff_zero, mul_zero]; exact Ts.zero_mem
        refine (uniSub Ts).mul_mem hmul_mem ((uniSub Ts).mul_mem ?_ ?_)
        · exact mem_uniSub_iff.mpr fun j ↦ by
            rw [Polynomial.coeff_C]; split_ifs
            · exact le_locRing S s (S.mul_mem (S.pow_mem b.2 d) (S.pow_mem t.2 _))
            · exact Ts.zero_mem
        · exact (uniSub Ts).pow_mem (mem_uniSub_iff.mpr fun j ↦ by
            rw [Polynomial.coeff_X]; split_ifs <;> simp [Ts.one_mem, Ts.zero_mem]) d
    intro i
    have hi_cases : ∀ (H : MvPolynomial (Fin 2) K[X]),
        H = MvPolynomial.X i → H = MvPolynomial.X 0 ∨ H = MvPolynomial.X 1 := by
      intro H hH; fin_cases i <;> [exact Or.inl hH; exact Or.inr hH]
    refine ⟨?_, ?_⟩
    · rw [(hσ₁_eq i).1]
      exact hspec (θ (MvPolynomial.X i)) (hθ_mem i).1 (hi_cases _ (hθ_Z0 i).1)
        (le_trans (le_max_left _ _) (Finset.le_sup (f := fun j : Fin 2 ↦
          max (supPoly2 (θ (MvPolynomial.X j))) (supPoly2 (θ.symm (MvPolynomial.X j))))
            (Finset.mem_univ i)))
    · rw [(hσ₁_eq i).2]
      exact hspec (θ.symm (MvPolynomial.X i)) (hθ_mem i).2 (hi_cases _ (hθ_Z0 i).2)
        (le_trans (le_max_right _ _) (Finset.le_sup (f := fun j : Fin 2 ↦
          max (supPoly2 (θ (MvPolynomial.X j))) (supPoly2 (θ.symm (MvPolynomial.X j))))
            (Finset.mem_univ i)))
  exact ⟨σ₁, σ₂, hσ₁_mem, hσ₂_mem, hσ₁_0, hσ₂_0, AlgEquiv.ext fun x ↦ by simp [σ₁]⟩

end QuillenAxiomQ

end Polynomial.PlaneFibration
