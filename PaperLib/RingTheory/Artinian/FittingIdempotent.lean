module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Idempotents

/-!
# Fitting Idempotents and Hida's Ordinary Projector in Artinian Rings

This module develops the commutative-algebraic theory of Fitting idempotents, Hida's ordinary
projector in commutative Artinian rings, and the Fitting product decomposition into ordinary and
nilpotent factors:

1. **Fitting idempotents in commutative rings**: the predicate structure `IsFittingIdempotent`
   characterizing an idempotent $e \in B$ attached to $u \in B$ on which $u$ acts invertibly
   ($\exists w,\; e u w = e$) and on whose complementary factor $(1 - e) u$ is nilpotent, together
   with uniqueness of the Fitting idempotent, functoriality under ring homomorphisms and ring
   equivalences, stability under positive powers and direct products, and evaluation on units,
   nilpotent elements, and idempotents.
2. **Hida's ordinary projector and the Fitting decomposition in commutative Artinian rings**:
   existence and uniqueness of `IsArtinianRing.ordinaryIdempotent`, characterizations of when the
   ordinary projector equals $1$ (units) or $0$ (nilpotent elements), the ordinary quotient
   `IsArtinianRing.OrdinaryPart` and nilpotent quotient `IsArtinianRing.NilpotentPart`, the
   canonical $R$-algebra isomorphism `IsArtinianRing.fittingAlgEquivProd`, nontriviality criteria
   for both factors, and the universal factorization `IsArtinianRing.liftOrdinaryPart` and
   equivalence `IsArtinianRing.liftOrdinaryPartEquiv` of ring homomorphisms inverting $u$.
3. **Concrete product and quotient witnesses**: non-vacuous and non-tautological realizations of
   `IsFittingIdempotent` on $K \times K$ and on the nontrivial quotient ring
   $\mathbb{Z} \mathbin{/} \langle 12 \rangle$ with distinct operator and nonzero nilpotent
   complement.

## Main declarations

* `IsFittingIdempotent`, `isFittingIdempotent_def`, `isFittingIdempotent_iff`: predicate structure
  characterizing the Fitting (ordinary) idempotent $e \in B$ attached to an element $u \in B$.
* `IsFittingIdempotent.unique`, `IsFittingIdempotent.map`, `RingEquiv.isFittingIdempotent_iff`,
  `IsFittingIdempotent.map_eq_one_of_isUnit`, `IsFittingIdempotent.map_eq_zero_of_isNilpotent`,
  `IsFittingIdempotent.pow`, `IsFittingIdempotent.prod_iff`: uniqueness, functoriality, power
  invariance, and direct-product stability for Fitting idempotents.
* `IsArtinianRing.existsUnique_isFittingIdempotent`, `IsArtinianRing.ordinaryIdempotent`,
  `IsArtinianRing.isFittingIdempotent_ordinaryIdempotent`,
  `IsFittingIdempotent.eq_ordinaryIdempotent`,
  `IsArtinianRing.ordinaryIdempotent_eq_one_iff`, `IsArtinianRing.ordinaryIdempotent_eq_zero_iff`,
  `IsArtinianRing.ordinaryIdempotent_pow`, `IsArtinianRing.ordinaryIdempotent_prod`: Hida's
  ordinary projector $e(u) \in B$ in a commutative Artinian ring $B$ and its algebraic laws.
* `IsArtinianRing.OrdinaryPart`, `IsArtinianRing.NilpotentPart`,
  `IsArtinianRing.fittingAlgEquivProd`, `IsArtinianRing.isUnit_mk_ordinaryPart`,
  `IsArtinianRing.isNilpotent_mk_nilpotentPart`, `IsArtinianRing.nontrivial_ordinaryPart_iff`,
  `IsArtinianRing.nontrivial_nilpotentPart_iff`: the ordinary and nilpotent quotients and the
  Fitting $R$-algebra decomposition $B \simeq_R B^{\mathrm{ord}}(u) \times B^{\mathrm{nil}}(u)$.
* `IsArtinianRing.liftOrdinaryPart`, `IsArtinianRing.liftOrdinaryPart_mk`,
  `IsArtinianRing.liftOrdinaryPart_comp_mk`, `IsArtinianRing.liftOrdinaryPart_unique`,
  `IsArtinianRing.liftOrdinaryPartEquiv`: universal factorization of ring homomorphisms inverting
  $u$ through $B^{\mathrm{ord}}(u)$.
-/

@[expose] public section

section FittingIdempotent

/-- In a commutative ring $B$, an element $e \in B$ is a *Fitting (ordinary) idempotent* for
$u \in B$ if $e$ is idempotent ($e^2 = e$), $u$ acts invertibly on $e B$
($\exists w \in B,\; e u w = e$), and $(1 - e) u$ is nilpotent in $B$. -/
structure IsFittingIdempotent {B : Type*} [CommRing B] (u e : B) : Prop where
  /-- A Fitting idempotent is an idempotent element (`IsIdempotentElem`). -/
  isIdempotentElem : IsIdempotentElem e
  /-- Multiplication by $u$ admits a relative inverse on the principal ideal $e B$. -/
  exists_mul_eq_self : ∃ w : B, e * u * w = e
  /-- The complementary multiple $(1 - e) u$ is nilpotent in $B$. -/
  isNilpotent_one_sub_mul : IsNilpotent ((1 - e) * u)

/-- Definitional unfolding of `IsFittingIdempotent`. -/
theorem isFittingIdempotent_def {B : Type*} [CommRing B] (u e : B) :
    IsFittingIdempotent u e ↔
      IsIdempotentElem e ∧ (∃ w : B, e * u * w = e) ∧ IsNilpotent ((1 - e) * u) :=
  ⟨fun ⟨he, hw, hnil⟩ ↦ ⟨he, hw, hnil⟩, fun ⟨he, hw, hnil⟩ ↦ ⟨he, hw, hnil⟩⟩

/-- Characterization of `IsFittingIdempotent` as a conjunction of idempotence, invertibility of
$u$ on $e B$, and nilpotency of $(1 - e) u$. -/
@[simp, grind =]
theorem isFittingIdempotent_iff {B : Type*} [CommRing B] {u e : B} :
    IsFittingIdempotent u e ↔
      IsIdempotentElem e ∧ (∃ w : B, e * u * w = e) ∧ IsNilpotent ((1 - e) * u) :=
  isFittingIdempotent_def u e

namespace IsFittingIdempotent

variable {B : Type*} [CommRing B] {u e : B}

/-- In a commutative ring $B$, if $e u w = e$, then $e u^k w^k = e$ for every $k \in \mathbb{N}$. -/
theorem mul_pow_eq_self {w : B} (hw : e * u * w = e) (k : ℕ) :
    e * u ^ k * w ^ k = e := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc e * u ^ (k + 1) * w ^ (k + 1)
        = (e * u ^ k * w ^ k) * u * w := by ring
      _ = e := by rw [ih, hw]

/-- For an idempotent element $e \in B$ and any positive exponent $m > 0$,
$(1 - e) u^m = ((1 - e) u)^m$. -/
theorem one_sub_mul_pow_eq (he : IsIdempotentElem e) {m : ℕ} (hm : 0 < m) :
    (1 - e) * u ^ m = ((1 - e) * u) ^ m := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨k, rfl⟩
  rw [mul_pow, he.one_sub.pow_succ_eq]

/-- In any commutative ring $B$, any two Fitting idempotents $e_1, e_2$ for the same element
$u \in B$ are equal. -/
theorem unique {e₁ e₂ : B} (h₁ : IsFittingIdempotent u e₁) (h₂ : IsFittingIdempotent u e₂) :
    e₁ = e₂ := by
  have absorb : ∀ {x y : B}, IsFittingIdempotent u x → IsFittingIdempotent u y → x = y * x := by
    intro x y hx hy
    rcases hx.exists_mul_eq_self with ⟨w, hw⟩
    rcases hy.isNilpotent_one_sub_mul with ⟨m, hm⟩
    have hm1 : ((1 - y) * u) ^ (m + 1) = 0 := by
      rw [pow_succ, hm, zero_mul]
    have hpow : (1 - y) * u ^ (m + 1) = 0 := by
      rw [one_sub_mul_pow_eq hy.isIdempotentElem (Nat.succ_pos m), hm1]
    have hsub : (1 - y) * x = 0 := by
      calc (1 - y) * x
          = (1 - y) * (x * u ^ (m + 1) * w ^ (m + 1)) := by rw [mul_pow_eq_self hw (m + 1)]
        _ = ((1 - y) * u ^ (m + 1)) * (x * w ^ (m + 1)) := by ring
        _ = 0 := by rw [hpow, zero_mul]
    rwa [sub_mul, one_mul, sub_eq_zero] at hsub
  rw [absorb h₁ h₂, mul_comm, ← absorb h₂ h₁]

/-- Any ring homomorphism $f : B \to A$ between commutative rings preserves
`IsFittingIdempotent`. -/
theorem map {A : Type*} [CommRing A] (f : B →+* A) (h : IsFittingIdempotent u e) :
    IsFittingIdempotent (f u) (f e) := by
  rcases h with ⟨he, ⟨w, hw⟩, hnil⟩
  refine ⟨he.map f, ⟨f w, ?_⟩, ?_⟩
  · simpa only [map_mul] using congrArg f hw
  · simpa only [map_mul, map_sub, map_one] using hnil.map f

/-- Any ring isomorphism $f : B \simeq+* A$ between commutative rings preserves and reflects
`IsFittingIdempotent`. -/
theorem _root_.RingEquiv.isFittingIdempotent_iff {A : Type*} [CommRing A] (f : B ≃+* A) :
    IsFittingIdempotent (f u) (f e) ↔ IsFittingIdempotent u e := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f.toRingHom⟩
  simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply] using
    h.map f.symm.toRingHom

/-- If a ring homomorphism $f : B \to A$ maps $u \in B$ to a unit in $A$, then $f(e) = 1$ for any
Fitting idempotent $e$ of $u$. -/
theorem map_eq_one_of_isUnit {A : Type*} [CommRing A] (f : B →+* A) (h : IsFittingIdempotent u e)
    (hu : IsUnit (f u)) : f e = 1 := by
  have hf : IsFittingIdempotent (f u) (f e) := h.map f
  rcases hf.isNilpotent_one_sub_mul with ⟨m, hm⟩
  have hm1 : ((1 - f e) * f u) ^ (m + 1) = 0 := by rw [pow_succ, hm, zero_mul]
  have hpow : (1 - f e) * f u ^ (m + 1) = 0 := by
    rw [one_sub_mul_pow_eq hf.isIdempotentElem (Nat.succ_pos m), hm1]
  have hsub : 1 - f e = 0 := (hu.pow (m + 1)).mul_left_eq_zero.mp hpow
  exact (sub_eq_zero.mp hsub).symm

/-- For any nilpotent element $u \in B$, $0 \in B$ is a Fitting idempotent of $u$. -/
theorem of_isNilpotent (hu : IsNilpotent u) : IsFittingIdempotent u 0 :=
  ⟨IsIdempotentElem.zero, ⟨0, by simp⟩, by simpa only [sub_zero, one_mul] using hu⟩

/-- If a ring homomorphism $f : B \to A$ maps $u \in B$ to a nilpotent element in $A$, then
$f(e) = 0$ for any Fitting idempotent $e$ of $u$. -/
theorem map_eq_zero_of_isNilpotent {A : Type*} [CommRing A] (f : B →+* A)
    (h : IsFittingIdempotent u e) (hu : IsNilpotent (f u)) : f e = 0 :=
  (h.map f).unique (of_isNilpotent hu)

/-- For $u = 0 \in B$, $0 \in B$ is a Fitting idempotent. -/
theorem zero : IsFittingIdempotent (0 : B) (0 : B) :=
  of_isNilpotent IsNilpotent.zero

/-- If $e \in B$ is a Fitting idempotent for $u \in B$, then $e = 0$ if and only if $u$ is
nilpotent in $B$. -/
theorem eq_zero_iff (h : IsFittingIdempotent u e) : e = 0 ↔ IsNilpotent u := by
  refine ⟨fun he0 ↦ ?_, fun hu ↦ h.unique (of_isNilpotent hu)⟩
  have hnil := h.isNilpotent_one_sub_mul
  rwa [he0, sub_zero, one_mul] at hnil

/-- For any unit $u \in B^\times$, $1 \in B$ is a Fitting idempotent of $u$. -/
theorem of_isUnit (hu : IsUnit u) : IsFittingIdempotent u 1 :=
  ⟨IsIdempotentElem.one, ⟨↑hu.unit⁻¹, by simp⟩, ⟨1, by simp⟩⟩

/-- For $u = 1 \in B$, $1 \in B$ is a Fitting idempotent. -/
theorem one : IsFittingIdempotent (1 : B) (1 : B) :=
  of_isUnit isUnit_one

/-- If $e \in B$ is a Fitting idempotent for $u \in B$, then $e = 1$ if and only if $u$ is a unit
in $B$. -/
theorem eq_one_iff (h : IsFittingIdempotent u e) : e = 1 ↔ IsUnit u := by
  refine ⟨fun he1 ↦ ?_, fun hu ↦ h.unique (of_isUnit hu)⟩
  rcases h.exists_mul_eq_self with ⟨w, hw⟩
  rw [he1, one_mul] at hw
  exact isUnit_iff_exists_inv.mpr ⟨w, hw⟩

/-- Every idempotent element $e \in B$ is its own Fitting idempotent. -/
theorem of_isIdempotentElem (he : IsIdempotentElem e) : IsFittingIdempotent e e :=
  ⟨he, ⟨1, by simp [he.eq]⟩, ⟨1, by simp [he.one_sub_mul_self]⟩⟩

/-- If $e \in B$ is a Fitting idempotent for $u \in B$, then $e$ is also a Fitting idempotent for
every positive power $u^k$ ($0 < k$). -/
theorem pow (h : IsFittingIdempotent u e) {k : ℕ} (hk : 0 < k) :
    IsFittingIdempotent (u ^ k) e := by
  rcases h with ⟨he, ⟨w, hw⟩, ⟨m, hm⟩⟩
  refine ⟨he, ⟨w ^ k, mul_pow_eq_self hw k⟩, ⟨m, ?_⟩⟩
  rw [one_sub_mul_pow_eq he hk, ← pow_mul, Nat.mul_comm, pow_mul, hm, zero_pow (Nat.ne_of_gt hk)]

/-- In a product of commutative rings $B_1 \times B_2$, $(e_1, e_2)$ is a Fitting idempotent for
$(u_1, u_2)$ whenever $e_1$ is a Fitting idempotent for $u_1$ and $e_2$ is a Fitting idempotent for
$u_2$. -/
theorem prod {B₁ B₂ : Type*} [CommRing B₁] [CommRing B₂] {u₁ e₁ : B₁} {u₂ e₂ : B₂}
    (h₁ : IsFittingIdempotent u₁ e₁) (h₂ : IsFittingIdempotent u₂ e₂) :
    IsFittingIdempotent (u₁, u₂) (e₁, e₂) := by
  rcases h₁ with ⟨he₁, ⟨w₁, hw₁⟩, ⟨m₁, hm₁⟩⟩
  rcases h₂ with ⟨he₂, ⟨w₂, hw₂⟩, ⟨m₂, hm₂⟩⟩
  refine ⟨?_, ⟨(w₁, w₂), ?_⟩, ⟨m₁ + m₂, ?_⟩⟩
  · ext <;> [exact he₁.eq; exact he₂.eq]
  · ext <;> [exact hw₁; exact hw₂]
  · rw [Prod.mk_sub_mk, Prod.mk_mul_mk]
    simp only [Prod.fst_one, Prod.snd_one, pow_add, Prod.pow_mk, hm₁, hm₂, Prod.mk_mul_mk,
      zero_mul, mul_zero, Prod.mk_eq_zero, and_self]

/-- In a product of commutative rings $B_1 \times B_2$, $(e_1, e_2)$ is a Fitting idempotent for
$(u_1, u_2)$ if and only if $e_1$ is a Fitting idempotent for $u_1$ and $e_2$ is a Fitting
idempotent for $u_2$. -/
@[grind =]
theorem prod_iff {B₁ B₂ : Type*} [CommRing B₁] [CommRing B₂] {u₁ e₁ : B₁} {u₂ e₂ : B₂} :
    IsFittingIdempotent (u₁, u₂) (e₁, e₂) ↔
      IsFittingIdempotent u₁ e₁ ∧ IsFittingIdempotent u₂ e₂ :=
  ⟨fun h ↦ ⟨h.map (RingHom.fst B₁ B₂), h.map (RingHom.snd B₁ B₂)⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prod h₂⟩

/-- Over any nontrivial commutative ring $B$, $1 \in B$ is not a Fitting idempotent for
$0 \in B$. -/
theorem not_isFittingIdempotent_one_zero [Nontrivial B] :
    ¬ IsFittingIdempotent (0 : B) (1 : B) :=
  fun h ↦ one_ne_zero (h.unique zero)

/-- Over any nontrivial commutative ring $B$, $0 \in B$ is not a Fitting idempotent for
$1 \in B$. -/
theorem not_isFittingIdempotent_zero_one [Nontrivial B] :
    ¬ IsFittingIdempotent (1 : B) (0 : B) :=
  fun h ↦ zero_ne_one (h.unique one)

end IsFittingIdempotent

end FittingIdempotent

section ArtinianOrdinaryProjector

namespace IsArtinianRing

variable {B : Type*} [CommRing B] [IsArtinianRing B]

/-- In a commutative Artinian ring $B$, every element $u \in B$ admits a unique Fitting idempotent
$e \in B$. -/
theorem existsUnique_isFittingIdempotent (u : B) :
    ∃! e : B, IsFittingIdempotent u e := by
  rcases IsArtinian.range_smul_pow_stabilizes B u with ⟨n₀, hn₀⟩
  let n := n₀ + 1
  have hn_pos : 0 < n := Nat.succ_pos n₀
  have hrange : LinearMap.range (u ^ n • LinearMap.id : B →ₗ[B] B) =
      LinearMap.range (u ^ (2 * n) • LinearMap.id : B →ₗ[B] B) := by
    rw [← hn₀ n (Nat.le_succ n₀), ← hn₀ (2 * n) (by omega)]
  have hmem : u ^ n ∈ LinearMap.range (u ^ (2 * n) • LinearMap.id : B →ₗ[B] B) := by
    rw [← hrange]
    exact ⟨1, by simp⟩
  rcases hmem with ⟨v, hv⟩
  dsimp at hv
  have he_idem : IsIdempotentElem (u ^ n * v) := by
    rw [IsIdempotentElem]
    calc (u ^ n * v) * (u ^ n * v)
        = (u ^ (2 * n) * v) * v := by ring
      _ = u ^ n * v := by rw [hv]
  have hw : (u ^ n * v) * u * (u ^ n₀ * v) = u ^ n * v := by
    have hpow : u * u ^ n₀ = u ^ n := by
      dsimp [n]
      rw [pow_succ']
    calc (u ^ n * v) * u * (u ^ n₀ * v)
        = (u ^ n * v) * ((u * u ^ n₀) * v) := by ring
      _ = (u ^ n * v) * (u ^ n * v) := by rw [hpow]
      _ = u ^ n * v := he_idem.eq
  have hnil : IsNilpotent ((1 - u ^ n * v) * u) := by
    refine ⟨n, ?_⟩
    rw [← IsFittingIdempotent.one_sub_mul_pow_eq he_idem hn_pos]
    calc (1 - u ^ n * v) * u ^ n
        = u ^ n - u ^ (2 * n) * v := by ring
      _ = 0 := by rw [hv, sub_self]
  have hfit : IsFittingIdempotent u (u ^ n * v) := ⟨he_idem, ⟨u ^ n₀ * v, hw⟩, hnil⟩
  exact ⟨u ^ n * v, hfit, fun e' he' ↦ he'.unique hfit⟩

/-- Hida's ordinary projector $e(u) \in B$ attached to $u \in B$ in a commutative Artinian ring $B$,
defined as the unique Fitting idempotent for $u$. -/
noncomputable def ordinaryIdempotent (u : B) : B :=
  (existsUnique_isFittingIdempotent u).exists.choose

/-- Hida's ordinary projector $e(u)$ (`IsArtinianRing.ordinaryIdempotent`) satisfies
`IsFittingIdempotent` for $u$. -/
theorem isFittingIdempotent_ordinaryIdempotent (u : B) :
    IsFittingIdempotent u (ordinaryIdempotent u) :=
  (existsUnique_isFittingIdempotent u).exists.choose_spec

/-- Hida's ordinary projector `IsArtinianRing.ordinaryIdempotent` is an idempotent element
(`IsIdempotentElem`) of $B$. -/
theorem isIdempotentElem_ordinaryIdempotent (u : B) :
    IsIdempotentElem (ordinaryIdempotent u) :=
  (isFittingIdempotent_ordinaryIdempotent u).isIdempotentElem

/-- Uniqueness characterization of `IsArtinianRing.ordinaryIdempotent`: any Fitting idempotent
$e \in B$ for $u \in B$ equals $e(u)$. -/
theorem _root_.IsFittingIdempotent.eq_ordinaryIdempotent {u e : B} (h : IsFittingIdempotent u e) :
    e = ordinaryIdempotent u :=
  h.unique (isFittingIdempotent_ordinaryIdempotent u)

/-- Every idempotent element $e \in B$ equals its own ordinary projector $e(e) = e$. -/
theorem ordinaryIdempotent_of_isIdempotentElem {e : B} (he : IsIdempotentElem e) :
    ordinaryIdempotent e = e :=
  (IsFittingIdempotent.of_isIdempotentElem he).eq_ordinaryIdempotent.symm

/-- Applying `IsArtinianRing.ordinaryIdempotent` is idempotent: $e(e(u)) = e(u)$. -/
@[simp, grind =]
theorem ordinaryIdempotent_ordinaryIdempotent (u : B) :
    ordinaryIdempotent (ordinaryIdempotent u) = ordinaryIdempotent u :=
  ordinaryIdempotent_of_isIdempotentElem (isIdempotentElem_ordinaryIdempotent u)

/-- Any ring homomorphism between commutative Artinian rings preserves
`IsArtinianRing.ordinaryIdempotent`. -/
theorem ordinaryIdempotent_map {A : Type*} [CommRing A] [IsArtinianRing A] (f : B →+* A) (u : B) :
    f (ordinaryIdempotent u) = ordinaryIdempotent (f u) :=
  ((isFittingIdempotent_ordinaryIdempotent u).map f).eq_ordinaryIdempotent

/-- If $u \in B$ is a unit, then its ordinary projector is $e(u) = 1$. -/
@[grind =]
theorem ordinaryIdempotent_of_isUnit {u : B} (hu : IsUnit u) :
    ordinaryIdempotent u = 1 :=
  (IsFittingIdempotent.of_isUnit hu).eq_ordinaryIdempotent.symm

/-- The ordinary projector of $1 \in B$ is $1$. -/
@[simp, grind =]
theorem ordinaryIdempotent_one : ordinaryIdempotent (1 : B) = 1 :=
  ordinaryIdempotent_of_isUnit isUnit_one

/-- The ordinary projector of $0 \in B$ is $0$. -/
@[simp, grind =]
theorem ordinaryIdempotent_zero : ordinaryIdempotent (0 : B) = 0 :=
  IsFittingIdempotent.zero.eq_ordinaryIdempotent.symm

/-- If $u \in B$ is nilpotent, then its ordinary projector is $e(u) = 0$. -/
theorem ordinaryIdempotent_of_isNilpotent {u : B} (hu : IsNilpotent u) :
    ordinaryIdempotent u = 0 :=
  (IsFittingIdempotent.of_isNilpotent hu).eq_ordinaryIdempotent.symm

/-- In a commutative Artinian ring $B$, the ordinary projector $e(u)$ equals $1$ if and only if
$u$ is a unit in $B$. -/
@[simp, grind =]
theorem ordinaryIdempotent_eq_one_iff {u : B} :
    ordinaryIdempotent u = 1 ↔ IsUnit u :=
  (isFittingIdempotent_ordinaryIdempotent u).eq_one_iff

/-- In a commutative Artinian ring $B$, the ordinary projector $e(u)$ equals $0$ if and only if
$u$ is nilpotent in $B$. -/
@[simp, grind =]
theorem ordinaryIdempotent_eq_zero_iff {u : B} :
    ordinaryIdempotent u = 0 ↔ IsNilpotent u :=
  (isFittingIdempotent_ordinaryIdempotent u).eq_zero_iff

/-- In a commutative Artinian ring $B$, the ordinary projector is invariant under positive powers:
$e(u^k) = e(u)$ for every $0 < k$. -/
theorem ordinaryIdempotent_pow (u : B) {k : ℕ} (hk : 0 < k) :
    ordinaryIdempotent (u ^ k) = ordinaryIdempotent u :=
  ((isFittingIdempotent_ordinaryIdempotent u).pow hk).eq_ordinaryIdempotent.symm

/-- In a direct product of commutative Artinian rings $B \times A$, the ordinary projector acts
componentwise: $e(u, v) = (e(u), e(v))$. -/
@[simp, grind =]
theorem ordinaryIdempotent_prod {A : Type*} [CommRing A] [IsArtinianRing A] (u : B) (v : A) :
    ordinaryIdempotent (u, v) = (ordinaryIdempotent u, ordinaryIdempotent v) :=
  ((isFittingIdempotent_ordinaryIdempotent u).prod
    (isFittingIdempotent_ordinaryIdempotent v)).eq_ordinaryIdempotent.symm

/-- The *ordinary part* $B^{\mathrm{ord}}(u) := B \mathbin{/} \langle 1 - e(u) \rangle$ of a
commutative Artinian ring $B$ with respect to $u \in B$. -/
abbrev OrdinaryPart (u : B) : Type _ :=
  B ⧸ Ideal.span {1 - ordinaryIdempotent u}

/-- The *nilpotent part* $B^{\mathrm{nil}}(u) := B \mathbin{/} \langle e(u) \rangle$ of a
commutative Artinian ring $B$ with respect to $u \in B$. -/
abbrev NilpotentPart (u : B) : Type _ :=
  B ⧸ Ideal.span {ordinaryIdempotent u}

/-- The canonical Fitting $R$-algebra product decomposition
$B \simeq_R B^{\mathrm{ord}}(u) \times B^{\mathrm{nil}}(u)$ of a commutative Artinian $R$-algebra
$B$ with respect to $u \in B$. -/
noncomputable def fittingAlgEquivProd (R : Type*) [CommRing R] [Algebra R B] (u : B) :
    B ≃ₐ[R] OrdinaryPart u × NilpotentPart u :=
  AlgEquiv.prodQuotientOfIsIdempotentElem R
    (isIdempotentElem_ordinaryIdempotent u).one_sub
    (isIdempotentElem_ordinaryIdempotent u)
    (sub_add_cancel 1 (ordinaryIdempotent u))
    (isIdempotentElem_ordinaryIdempotent u).one_sub_mul_self

/-- First component of `IsArtinianRing.fittingAlgEquivProd`. -/
@[simp, grind =]
theorem fittingAlgEquivProd_apply_fst (R : Type*) [CommRing R] [Algebra R B] (u x : B) :
    (fittingAlgEquivProd R u x).1 =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x :=
  rfl

/-- Second component of `IsArtinianRing.fittingAlgEquivProd`. -/
@[simp, grind =]
theorem fittingAlgEquivProd_apply_snd (R : Type*) [CommRing R] [Algebra R B] (u x : B) :
    (fittingAlgEquivProd R u x).2 =
      Ideal.Quotient.mk (Ideal.span {ordinaryIdempotent u}) x :=
  rfl

/-- In the ordinary part $B^{\mathrm{ord}}(u)$, the quotient image of $e(u)$
(`IsArtinianRing.ordinaryIdempotent`) is $1$. -/
@[grind =]
theorem mk_ordinaryPart_ordinaryIdempotent (u : B) :
    Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) (ordinaryIdempotent u) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u})),
    Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨-1, by ring⟩

/-- In the nilpotent part $B^{\mathrm{nil}}(u)$, the quotient image of $e(u)$
(`IsArtinianRing.ordinaryIdempotent`) is $0$. -/
@[grind =]
theorem mk_nilpotentPart_ordinaryIdempotent (u : B) :
    Ideal.Quotient.mk (Ideal.span {ordinaryIdempotent u}) (ordinaryIdempotent u) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- Inverse evaluation of `IsArtinianRing.fittingAlgEquivProd` on a pair of quotient classes. -/
@[simp, grind =]
theorem fittingAlgEquivProd_symm_mk_mk (R : Type*) [CommRing R] [Algebra R B] (u x y : B) :
    (fittingAlgEquivProd R u).symm
      (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x,
        Ideal.Quotient.mk (Ideal.span {ordinaryIdempotent u}) y) =
      ordinaryIdempotent u * x + (1 - ordinaryIdempotent u) * y := by
  apply (fittingAlgEquivProd R u).injective
  rw [AlgEquiv.apply_symm_apply]
  ext
  · rw [fittingAlgEquivProd_apply_fst]
    simp only [map_add, map_mul, mk_ordinaryPart_ordinaryIdempotent, map_sub, map_one,
      one_mul, sub_self, zero_mul, add_zero]
  · rw [fittingAlgEquivProd_apply_snd]
    simp only [map_add, map_mul, map_sub, map_one, mk_nilpotentPart_ordinaryIdempotent,
      zero_mul, sub_zero, one_mul, zero_add]

/-- In the ordinary part $B^{\mathrm{ord}}(u)$, the image of $u$ is a unit. -/
theorem isUnit_mk_ordinaryPart (u : B) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) u) := by
  rcases (isFittingIdempotent_ordinaryIdempotent u).exists_mul_eq_self with ⟨w, hw⟩
  rw [isUnit_iff_exists_inv]
  refine ⟨Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) w, ?_⟩
  have h1 := congrArg (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u})) hw
  rwa [map_mul, map_mul, mk_ordinaryPart_ordinaryIdempotent, one_mul] at h1

/-- In the nilpotent part $B^{\mathrm{nil}}(u)$, the image of $u$ is nilpotent. -/
theorem isNilpotent_mk_nilpotentPart (u : B) :
    IsNilpotent (Ideal.Quotient.mk (Ideal.span {ordinaryIdempotent u}) u) := by
  have hmap := (isFittingIdempotent_ordinaryIdempotent u).isNilpotent_one_sub_mul.map
    (Ideal.Quotient.mk (Ideal.span {ordinaryIdempotent u}))
  rwa [map_mul, map_sub, map_one, mk_nilpotentPart_ordinaryIdempotent, sub_zero, one_mul] at hmap

/-- The ordinary part $B^{\mathrm{ord}}(u)$ is a subsingleton if and only if $u$ is nilpotent in
$B$. -/
theorem subsingleton_ordinaryPart_iff {u : B} :
    Subsingleton (OrdinaryPart u) ↔ IsNilpotent u := by
  rw [Ideal.Quotient.subsingleton_iff, Ideal.eq_top_iff_one, Ideal.mem_span_singleton,
    ← ordinaryIdempotent_eq_zero_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h0 ↦ ⟨1, by rw [h0, sub_zero, mul_one]⟩⟩
  calc ordinaryIdempotent u
      = ordinaryIdempotent u * 1 := (mul_one _).symm
    _ = ordinaryIdempotent u * ((1 - ordinaryIdempotent u) * c) := by rw [← hc]
    _ = ((1 - ordinaryIdempotent u) * ordinaryIdempotent u) * c := by ring
    _ = 0 := by rw [(isIdempotentElem_ordinaryIdempotent u).one_sub_mul_self, zero_mul]

/-- The ordinary part $B^{\mathrm{ord}}(u)$ is nontrivial if and only if $u$ is not nilpotent in
$B$. -/
theorem nontrivial_ordinaryPart_iff {u : B} :
    Nontrivial (OrdinaryPart u) ↔ ¬ IsNilpotent u := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_ordinaryPart_iff]

/-- The nilpotent part $B^{\mathrm{nil}}(u)$ is a subsingleton if and only if $u$ is a unit in
$B$. -/
theorem subsingleton_nilpotentPart_iff {u : B} :
    Subsingleton (NilpotentPart u) ↔ IsUnit u := by
  rw [Ideal.Quotient.subsingleton_iff, Ideal.eq_top_iff_one, Ideal.mem_span_singleton,
    ← ordinaryIdempotent_eq_one_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h1 ↦ ⟨1, by rw [h1, mul_one]⟩⟩
  calc ordinaryIdempotent u
      = ordinaryIdempotent u * 1 := (mul_one _).symm
    _ = ordinaryIdempotent u * (ordinaryIdempotent u * c) := by rw [← hc]
    _ = (ordinaryIdempotent u * ordinaryIdempotent u) * c := by ring
    _ = ordinaryIdempotent u * c := by rw [(isIdempotentElem_ordinaryIdempotent u).eq]
    _ = 1 := hc.symm

/-- The nilpotent part $B^{\mathrm{nil}}(u)$ is nontrivial if and only if $u$ is not a unit in
$B$. -/
theorem nontrivial_nilpotentPart_iff {u : B} :
    Nontrivial (NilpotentPart u) ↔ ¬ IsUnit u := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_nilpotentPart_iff]

/-- Any ring homomorphism $f : B \to A$ sending $u \in B$ to a unit in $A$ factors canonically
through the ordinary part $B^{\mathrm{ord}}(u)$. -/
noncomputable def liftOrdinaryPart {A : Type*} [CommRing A] {u : B} (f : B →+* A)
    (hf : IsUnit (f u)) :
    OrdinaryPart u →+* A :=
  Ideal.Quotient.lift (Ideal.span {1 - ordinaryIdempotent u}) f fun x hx ↦ by
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [map_mul, map_sub, map_one,
      (isFittingIdempotent_ordinaryIdempotent u).map_eq_one_of_isUnit f hf, sub_self, zero_mul]

/-- Universal property of `IsArtinianRing.liftOrdinaryPart`: evaluating on the quotient class of
$x \in B$ recovers $f(x)$. -/
@[simp, grind =]
theorem liftOrdinaryPart_mk {A : Type*} [CommRing A] {u : B} (f : B →+* A) (hf : IsUnit (f u))
    (x : B) :
    liftOrdinaryPart f hf (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x) = f x :=
  rfl

/-- Precomposing `IsArtinianRing.liftOrdinaryPart` with the canonical quotient homomorphism
$B \to B^{\mathrm{ord}}(u)$ recovers $f$. -/
@[simp, grind =]
theorem liftOrdinaryPart_comp_mk {A : Type*} [CommRing A] {u : B} (f : B →+* A)
    (hf : IsUnit (f u)) :
    (liftOrdinaryPart f hf).comp (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u})) =
      f :=
  RingHom.ext fun x ↦ liftOrdinaryPart_mk f hf x

/-- Uniqueness of the factorization through the ordinary part: any ring homomorphism
$g : B^{\mathrm{ord}}(u) \to A$ whose composition with the quotient map equals $f$ must equal
`IsArtinianRing.liftOrdinaryPart` applied to $f$. -/
theorem liftOrdinaryPart_unique {A : Type*} [CommRing A] {u : B} {f : B →+* A}
    (hf : IsUnit (f u)) {g : OrdinaryPart u →+* A}
    (hg : g.comp (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u})) = f) :
    g = liftOrdinaryPart f hf :=
  Ideal.Quotient.ringHom_ext (hg.trans (liftOrdinaryPart_comp_mk f hf).symm)

/-- Bundled universal property of the ordinary part $B^{\mathrm{ord}}(u)$: ring homomorphisms
$B^{\mathrm{ord}}(u) \to A$ correspond bijectively via precomposition with the canonical quotient
projection to ring homomorphisms $f : B \to A$ sending $u$ to a unit in $A$. -/
noncomputable def liftOrdinaryPartEquiv (A : Type*) [CommRing A] (u : B) :
    (OrdinaryPart u →+* A) ≃ {f : B →+* A // IsUnit (f u)} where
  toFun g := ⟨g.comp (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u})),
    (isUnit_mk_ordinaryPart u).map g⟩
  invFun f := liftOrdinaryPart f.1 f.2
  left_inv g := (liftOrdinaryPart_unique (g := g) _ rfl).symm
  right_inv f := Subtype.ext (liftOrdinaryPart_comp_mk f.1 f.2)

/-- Applying `IsArtinianRing.liftOrdinaryPartEquiv` to $g : B^{\mathrm{ord}}(u) \to A$ yields the
composite $g \circ \pi$ with the quotient projection $\pi : B \to B^{\mathrm{ord}}(u)$. -/
@[simp, grind =]
theorem liftOrdinaryPartEquiv_apply {A : Type*} [CommRing A] {u : B}
    (g : OrdinaryPart u →+* A) :
    (liftOrdinaryPartEquiv A u g : B →+* A) =
      g.comp (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u})) :=
  rfl

/-- The inverse of `IsArtinianRing.liftOrdinaryPartEquiv` is given by
`IsArtinianRing.liftOrdinaryPart`. -/
@[simp, grind =]
theorem liftOrdinaryPartEquiv_symm_apply {A : Type*} [CommRing A] {u : B}
    (f : {f : B →+* A // IsUnit (f u)}) :
    (liftOrdinaryPartEquiv A u).symm f = liftOrdinaryPart f.1 f.2 :=
  rfl

end IsArtinianRing

end ArtinianOrdinaryProjector

section FittingIdempotentWitnesses

namespace IsFittingIdempotent

/-- In the product ring $K \times K$ over a commutative ring $K$, the idempotent $(1, 0)$ is the
Fitting idempotent of $(1, 0)$. -/
theorem fst_one_zero_prod (K : Type*) [CommRing K] :
    IsFittingIdempotent ((1 : K), (0 : K)) ((1 : K), (0 : K)) :=
  one.prod zero

/-- In the product ring $K \times K$ over a commutative ring $K$, the idempotent $(0, 1)$ is the
Fitting idempotent of $(0, 1)$. -/
theorem snd_zero_one_prod (K : Type*) [CommRing K] :
    IsFittingIdempotent ((0 : K), (1 : K)) ((0 : K), (1 : K)) :=
  zero.prod one

/-- Over a nontrivial commutative ring $K$, $(0, 0) \in K \times K$ is not a Fitting idempotent
for $(1, 0) \in K \times K$. -/
theorem not_isFittingIdempotent_zero_fst_one_zero_prod (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ IsFittingIdempotent ((1 : K), (0 : K)) ((0 : K), (0 : K)) :=
  fun h ↦ zero_ne_one (congrArg Prod.fst (h.unique (fst_one_zero_prod K)))

/-- Over a nontrivial commutative ring $K$, $(1, 1) \in K \times K$ is not a Fitting idempotent
for $(1, 0) \in K \times K$. -/
theorem not_isFittingIdempotent_one_fst_one_zero_prod (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ IsFittingIdempotent ((1 : K), (0 : K)) ((1 : K), (1 : K)) :=
  fun h ↦ one_ne_zero (congrArg Prod.snd (h.unique (fst_one_zero_prod K)))

private lemma int_quotient_span_twelve_mk_ne_zero {z : ℤ} (hz : ¬ (12 : ℤ) ∣ z) :
    Ideal.Quotient.mk (Ideal.span {(12 : ℤ)}) z ≠ 0 := by
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hz

/-- The quotient ring $\mathbb{Z} \mathbin{/} \langle 12 \rangle$ is nontrivial. -/
theorem nontrivial_int_quotient_span_twelve :
    Nontrivial (ℤ ⧸ Ideal.span {(12 : ℤ)}) :=
  ⟨⟨0, 1, fun h01 ↦
    int_quotient_span_twelve_mk_ne_zero (z := 1) (by omega) (by simpa using h01.symm)⟩⟩

/-- In the nontrivial quotient ring $\mathbb{Z} \mathbin{/} \langle 12 \rangle$, the residue class
$\overline{4}$ is the Fitting idempotent for $\overline{2}$. -/
theorem two_four_int_quotient_span_twelve :
    IsFittingIdempotent (2 : ℤ ⧸ Ideal.span {(12 : ℤ)}) (4 : ℤ ⧸ Ideal.span {(12 : ℤ)}) := by
  have h12 : (12 : ℤ ⧸ Ideal.span {(12 : ℤ)}) = 0 := by
    simpa only [map_ofNat] using
      (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(12 : ℤ)})).mpr
        (Ideal.mem_span_singleton_self (12 : ℤ))
  refine ⟨?_, ⟨2, ?_⟩, ⟨2, ?_⟩⟩
  · rw [IsIdempotentElem]
    calc (4 : ℤ ⧸ Ideal.span {(12 : ℤ)}) * 4 = 12 + 4 := by ring
      _ = 4 := by rw [h12, zero_add]
  · calc (4 : ℤ ⧸ Ideal.span {(12 : ℤ)}) * 2 * 2 = 12 + 4 := by ring
      _ = 4 := by rw [h12, zero_add]
  · calc ((1 - (4 : ℤ ⧸ Ideal.span {(12 : ℤ)})) * 2) ^ 2 = 3 * 12 := by ring
      _ = 0 := by rw [h12, mul_zero]

/-- In $\mathbb{Z} \mathbin{/} \langle 12 \rangle$, the operator $\overline{2}$ and its Fitting
idempotent $\overline{4}$ are distinct ($\overline{2} \neq \overline{4}$). -/
theorem two_ne_four_int_quotient_span_twelve :
    (2 : ℤ ⧸ Ideal.span {(12 : ℤ)}) ≠ 4 := by
  intro h
  refine int_quotient_span_twelve_mk_ne_zero (z := 2 - 4) (by omega) ?_
  simpa only [map_sub, map_ofNat] using sub_eq_zero.mpr h

/-- In $\mathbb{Z} \mathbin{/} \langle 12 \rangle$, the Fitting idempotent $\overline{4}$ of
$\overline{2}$ is nonzero ($\overline{4} \neq 0$). -/
theorem four_ne_zero_int_quotient_span_twelve :
    (4 : ℤ ⧸ Ideal.span {(12 : ℤ)}) ≠ 0 := by
  simpa only [map_ofNat] using int_quotient_span_twelve_mk_ne_zero (z := 4) (by omega)

/-- In $\mathbb{Z} \mathbin{/} \langle 12 \rangle$, the Fitting idempotent $\overline{4}$ of
$\overline{2}$ is not $1$ ($\overline{4} \neq 1$). -/
theorem four_ne_one_int_quotient_span_twelve :
    (4 : ℤ ⧸ Ideal.span {(12 : ℤ)}) ≠ 1 := by
  intro h
  refine int_quotient_span_twelve_mk_ne_zero (z := 4 - 1) (by omega) ?_
  simpa only [map_sub, map_ofNat, map_one] using sub_eq_zero.mpr h

/-- In $\mathbb{Z} \mathbin{/} \langle 12 \rangle$, the nilpotent complement
$(1 - \overline{4}) \cdot \overline{2} = -\overline{6}$ is nonzero. -/
theorem one_sub_four_mul_two_ne_zero_int_quotient_span_twelve :
    (1 - (4 : ℤ ⧸ Ideal.span {(12 : ℤ)})) * 2 ≠ 0 := by
  simpa only [map_mul, map_sub, map_one, map_ofNat] using
    int_quotient_span_twelve_mk_ne_zero (z := (1 - 4) * 2) (by omega)

/-- Combined arithmetic witness in $\mathbb{Z} \mathbin{/} \langle 12 \rangle$: there exist
elements $u, e \in \mathbb{Z} \mathbin{/} \langle 12 \rangle$ such that $e$ is the Fitting
idempotent of $u$ while $u \neq e$, $e \neq 0$, $e \neq 1$, and $(1 - e) u \neq 0$. -/
theorem exists_int_quotient_span_twelve_witness :
    ∃ u e : ℤ ⧸ Ideal.span {(12 : ℤ)},
      IsFittingIdempotent u e ∧ u ≠ e ∧ e ≠ 0 ∧ e ≠ 1 ∧ (1 - e) * u ≠ 0 :=
  ⟨2, 4, two_four_int_quotient_span_twelve, two_ne_four_int_quotient_span_twelve,
    four_ne_zero_int_quotient_span_twelve, four_ne_one_int_quotient_span_twelve,
    one_sub_four_mul_two_ne_zero_int_quotient_span_twelve⟩

end IsFittingIdempotent

end FittingIdempotentWitnesses

