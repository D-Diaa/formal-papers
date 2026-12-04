module

public import PaperLib.AlgebraicGeometry.AbelianVarieties.DieudonneDisplayDeformation
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Canonical and Quasi-Canonical CM Liftings in Serre–Tate Coordinates

This module establishes the endomorphism lifting theory, canonical CM lifting theorem, and Gross's
complete classification of quasi-canonical liftings in Serre–Tate formal coordinates (Lubin, Serre,
and Tate, Woods Hole Summer Institute Lecture Notes, 1964, Gross, *On canonical and quasi-canonical
liftings*, *Invent. Math.* 84 (1986), 321–326, and Yu, 2004), building directly on
`PaperLib.AlgebraicGeometry.AbelianVarieties.DieudonneDisplayDeformation`:

1. **Special-fiber homomorphisms (`SpecialFiberHom`)**: global Serre–Tate pairing intertwining vs.
   the character-matrix equation, first-order thickening $A^\circ_f T = T' M^{\mathrm{et}}_f$, and
   additive/composition closure.
2. **Serre–Tate–Gross canonical lifting (`SpecialEndomorphism`, `liftedEndSubring`)**: full
   endomorphism and CM algebra lifting at $Q = 1$, Rosati symmetry ($Q^{\mathsf{T}} = Q$), diagonal
   CM criterion, and uniqueness under torsion-free or coprime $p$-primary torsion hypotheses.
3. **Gross's quasi-canonical CM order classification (`QuadraticCmOrder`, `CmCharacterPair`)**: at
   $\mathrm{ord}(\zeta) = p^s$, the lifted order has conductor $p^{s - v_p(|\Delta_P|)}$, quotient
   $\mathcal{O}_{t,n}/\mathcal{O}_{t,n,f} \simeq+ \mathbb{Z}/f\mathbb{Z}$, index $f$, and primitive
   count $\varphi(p^s) = p^{s-1}(p - 1)$.
4. **Explicit examples and sharpness**: level-$1$ mod $25$ and level-$2$ mod $27$ liftings,
   non-torsion coordinates admitting only $\mathbb{Z}$, and ramified valuation shift mod $27$.

## Main declarations

* `SpecialFiberHom`, `SpecialFiberHom.IntertwinesPairing`,
  `SpecialFiberHom.CharacterMatrixEquation`, `serreTate_hom_lifting_iff`,
  `serreTate_firstOrder_lifting_iff`
* `SpecialEndomorphism`, `liftedEndSubring`, `rosatiDual`, `liftedEndSubring_canonical_eq_top`,
  `canonicalLiftEndRingEquiv`, `mem_liftedEndSubring_rosatiDual_iff`,
  `diagonalEndomorphism_mem_liftedEndSubring_iff`, `canonical_unique_of_regular_torsionFree`,
  `canonical_unique_of_coprime_prime_pow_torsion`
* `QuadraticCmOrder`, `conductorOrder`, `CmCharacterPair`, `CmCharacterPair.liftedOrder`,
  `CmCharacterPair.mem_liftedOrder_iff`, `CmCharacterPair.liftedOrder_eq_conductorOrder`,
  `CmCharacterPair.liftedOrder_eq_conductorOrder_of_coprime`,
  `diagonalCm_mem_liftedEndSubring_iff`
* `quotientConductorOrderEquivZMod`, `index_conductorOrder`,
  `CmCharacterPair.index_liftedOrder_of_coprime`, `card_primitiveQuasicanonicalPowers`,
  `sum_quasicanonical_level_counts`, `ground_quasicanonical_mod25`, `ground_quasicanonical_mod27`,
  `nontorsion_liftedOrder_eq_scalars`, `ramified_difference_strict_superorder`
-/

@[expose] public section

namespace AlgebraicGeometry.AbelianVarieties

/-! ### Special-Fiber Homomorphisms and the Serre–Tate Lifting Criterion -/

/-- A special-fiber homomorphism from an ordinary `p`-divisible group of type `(d, c)` to one of
type `(d', c')`, represented by its covariant connected lattice matrix `connMat ∈ Mat_{d' × d}(ℤ)`
and its covariant étale Tate-module matrix `etaleMat ∈ Mat_{c' × c}(ℤ)`. -/
structure SpecialFiberHom (d c d' c' : ℕ) where
  /-- Covariant connected tangent/character-dual matrix `A^∘_f ∈ Mat_{d' × d}(ℤ)`. -/
  connMat : Matrix (Fin d') (Fin d) ℤ
  /-- Covariant étale Tate-lattice matrix `M^{et}_f ∈ Mat_{c' × c}(ℤ)`. -/
  etaleMat : Matrix (Fin c') (Fin c) ℤ

/-- Extensionality for `SpecialFiberHom`. -/
@[ext]
theorem SpecialFiberHom.ext {d c d' c' : ℕ} {f g : SpecialFiberHom d c d' c'}
    (hc : f.connMat = g.connMat) (he : f.etaleMat = g.etaleMat) : f = g := by
  cases f
  cases g
  congr

/-- Componentwise additive commutative group structure on `SpecialFiberHom d c d' c'`. -/
scoped instance instAddCommGroupSpecialFiberHom {d c d' c' : ℕ} :
    AddCommGroup (SpecialFiberHom d c d' c') where
  zero := ⟨0, 0⟩
  add f g := ⟨f.connMat + g.connMat, f.etaleMat + g.etaleMat⟩
  neg f := ⟨-f.connMat, -f.etaleMat⟩
  nsmul n f := ⟨n • f.connMat, n • f.etaleMat⟩
  zsmul z f := ⟨z • f.connMat, z • f.etaleMat⟩
  add_assoc f g h :=
    SpecialFiberHom.ext (add_assoc f.connMat g.connMat h.connMat)
      (add_assoc f.etaleMat g.etaleMat h.etaleMat)
  zero_add f := SpecialFiberHom.ext (zero_add f.connMat) (zero_add f.etaleMat)
  add_zero f := SpecialFiberHom.ext (add_zero f.connMat) (add_zero f.etaleMat)
  nsmul_zero f := SpecialFiberHom.ext (zero_nsmul f.connMat) (zero_nsmul f.etaleMat)
  nsmul_succ n f := SpecialFiberHom.ext (succ_nsmul f.connMat n) (succ_nsmul f.etaleMat n)
  zsmul_zero' f := SpecialFiberHom.ext (zero_zsmul f.connMat) (zero_zsmul f.etaleMat)
  zsmul_succ' n f :=
    SpecialFiberHom.ext (SubNegMonoid.zsmul_succ' n f.connMat)
      (SubNegMonoid.zsmul_succ' n f.etaleMat)
  zsmul_neg' n f :=
    SpecialFiberHom.ext (SubNegMonoid.zsmul_neg' n f.connMat)
      (SubNegMonoid.zsmul_neg' n f.etaleMat)
  neg_add_cancel f := SpecialFiberHom.ext (neg_add_cancel f.connMat) (neg_add_cancel f.etaleMat)
  add_comm f g :=
    SpecialFiberHom.ext (add_comm f.connMat g.connMat) (add_comm f.etaleMat g.etaleMat)

namespace SpecialFiberHom

variable {d c d' c' d'' c'' : ℕ}

/-- Identity special-fiber homomorphism of type `(d, c)`. -/
def id (d c : ℕ) : SpecialFiberHom d c d c := ⟨1, 1⟩

/-- Composition of special-fiber homomorphisms `g ∘ f`. -/
def comp (g : SpecialFiberHom d' c' d'' c'') (f : SpecialFiberHom d c d' c') :
    SpecialFiberHom d c d'' c'' := ⟨g.connMat * f.connMat, g.etaleMat * f.etaleMat⟩

/-- Contravariant Cartier-dual matrix `M^∘_f = (A^∘_f)^T ∈ Mat_{d × d'}(ℤ)`. -/
def connDualMat (f : SpecialFiberHom d c d' c') : Matrix (Fin d) (Fin d') ℤ :=
  f.connMat.transpose

/-- Contravariance `(g ∘ f)^∘_dual = f^∘_dual * g^∘_dual`. -/
@[scoped simp]
theorem connDualMat_comp (g : SpecialFiberHom d' c' d'' c'') (f : SpecialFiberHom d c d' c') :
    (g.comp f).connDualMat = f.connDualMat * g.connDualMat :=
  Matrix.transpose_mul g.connMat f.connMat

/-- Additivity `(f + g)^∘_dual = f^∘_dual + g^∘_dual`. -/
@[scoped simp]
theorem connDualMat_add (f g : SpecialFiberHom d c d' c') :
    (f + g).connDualMat = f.connDualMat + g.connDualMat :=
  Matrix.transpose_add f.connMat g.connMat

/-- Zero law `0^∘_dual = 0`. -/
@[scoped simp]
theorem connDualMat_zero : (0 : SpecialFiberHom d c d' c').connDualMat = 0 :=
  Matrix.transpose_zero

/-- Negation law `(-f)^∘_dual = -f^∘_dual`. -/
@[scoped simp]
theorem connDualMat_neg (f : SpecialFiberHom d c d' c') :
    (-f).connDualMat = -f.connDualMat :=
  Matrix.transpose_neg f.connMat

/-- Global Serre–Tate pairing intertwining condition: `f` lifts from `(Q, Q')` when
`q_{Q'}(y', M^{et}_f x) = q_Q(M^∘_f y', x)` for all `y' ∈ ℤ^{d'}` and `x ∈ ℤ^c`. -/
def IntertwinesPairing {G : Type*} [CommGroup G] (f : SpecialFiberHom d c d' c')
    (Q : Fin d → Fin c → G) (Q' : Fin d' → Fin c' → G) : Prop :=
  ∀ (y' : Fin d' → ℤ) (x : Fin c → ℤ),
    (SerreTatePairing.ofMatrix Q').toFun y' (f.etaleMat.mulVec x) =
      (SerreTatePairing.ofMatrix Q).toFun (f.connDualMat.mulVec y') x

/-- Basis character-matrix equation for lifting `f` between coordinate matrices `Q` and `Q'`:
`∏ k, (Q' i k) ^ (M^{et}_f k j) = ∏ l, (Q l j) ^ (M^∘_f l i)` for all `i, j`. -/
def CharacterMatrixEquation {G : Type*} [CommGroup G] (f : SpecialFiberHom d c d' c')
    (Q : Fin d → Fin c → G) (Q' : Fin d' → Fin c' → G) : Prop :=
  ∀ (i : Fin d') (j : Fin c),
    (∏ k : Fin c', (Q' i k) ^ (f.etaleMat k j)) =
      ∏ l : Fin d, (Q l j) ^ (f.connDualMat l i)

/-- The zero homomorphism intertwines every pair of coordinate matrices `(Q, Q')`. -/
theorem IntertwinesPairing.zero {G : Type*} [CommGroup G]
    (Q : Fin d → Fin c → G) (Q' : Fin d' → Fin c' → G) :
    (0 : SpecialFiberHom d c d' c').IntertwinesPairing Q Q' := by
  intro y' x
  change (SerreTatePairing.ofMatrix Q').toFun y' ((0 : Matrix (Fin c') (Fin c) ℤ).mulVec x) =
    (SerreTatePairing.ofMatrix Q).toFun
      ((0 : SpecialFiberHom d c d' c').connDualMat.mulVec y') x
  rw [connDualMat_zero, Matrix.zero_mulVec, Matrix.zero_mulVec]
  rw [SerreTatePairing.map_zero_right, SerreTatePairing.map_zero_left]

/-- The identity homomorphism intertwines `(Q, Q)` for every coordinate matrix `Q`. -/
theorem IntertwinesPairing.id {G : Type*} [CommGroup G] (Q : Fin d → Fin c → G) :
    (SpecialFiberHom.id d c).IntertwinesPairing Q Q := by
  intro y x
  dsimp [SpecialFiberHom.id, connDualMat]
  rw [Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec]

/-- Sum of two intertwining special-fiber homomorphisms intertwines `(Q, Q')`. -/
theorem IntertwinesPairing.add {G : Type*} [CommGroup G]
    {f g : SpecialFiberHom d c d' c'} {Q : Fin d → Fin c → G} {Q' : Fin d' → Fin c' → G}
    (hf : f.IntertwinesPairing Q Q') (hg : g.IntertwinesPairing Q Q') :
    (f + g).IntertwinesPairing Q Q' := by
  intro y' x
  change (SerreTatePairing.ofMatrix Q').toFun y' ((f.etaleMat + g.etaleMat).mulVec x) =
    (SerreTatePairing.ofMatrix Q).toFun ((f + g).connDualMat.mulVec y') x
  rw [connDualMat_add, Matrix.add_mulVec, Matrix.add_mulVec]
  rw [(SerreTatePairing.ofMatrix Q').map_add_right, (SerreTatePairing.ofMatrix Q).map_add_left]
  rw [hf y' x, hg y' x]

/-- Negation preserves Serre–Tate pairing intertwining. -/
theorem IntertwinesPairing.neg {G : Type*} [CommGroup G]
    {f : SpecialFiberHom d c d' c'} {Q : Fin d → Fin c → G} {Q' : Fin d' → Fin c' → G}
    (hf : f.IntertwinesPairing Q Q') :
    (-f).IntertwinesPairing Q Q' := by
  intro y' x
  have hneg_et : ((-f).etaleMat).mulVec x = (-1 : ℤ) • (f.etaleMat.mulVec x) := by
    change (-f.etaleMat).mulVec x = (-1 : ℤ) • (f.etaleMat.mulVec x)
    rw [Matrix.neg_mulVec, neg_one_smul]
  have hneg_co : ((-f).connDualMat).mulVec y' = (-1 : ℤ) • (f.connDualMat.mulVec y') := by
    rw [connDualMat_neg, Matrix.neg_mulVec, neg_one_smul]
  rw [hneg_et, hneg_co]
  rw [(SerreTatePairing.ofMatrix Q').map_zsmul_right]
  rw [(SerreTatePairing.ofMatrix Q).map_zsmul_left]
  rw [hf y' x]

/-- Composition of intertwining special-fiber homomorphisms intertwines `(Q, Q'')`. -/
theorem IntertwinesPairing.comp {G : Type*} [CommGroup G]
    {g : SpecialFiberHom d' c' d'' c''} {f : SpecialFiberHom d c d' c'}
    {Q : Fin d → Fin c → G} {Q' : Fin d' → Fin c' → G} {Q'' : Fin d'' → Fin c'' → G}
    (hg : g.IntertwinesPairing Q' Q'') (hf : f.IntertwinesPairing Q Q') :
    (g.comp f).IntertwinesPairing Q Q'' := by
  intro z'' x
  dsimp [SpecialFiberHom.comp]
  rw [← Matrix.mulVec_mulVec]
  rw [hg z'' (f.etaleMat.mulVec x)]
  rw [hf (g.connDualMat.mulVec z'') x]
  have hdual : (g.comp f).connDualMat.mulVec z'' =
      f.connDualMat.mulVec (g.connDualMat.mulVec z'') := by
    rw [connDualMat_comp, Matrix.mulVec_mulVec]
  dsimp [SpecialFiberHom.comp] at hdual
  rw [← hdual]

end SpecialFiberHom

/-- Integer power of a finite sum in an abelian group expands as a finite product. -/
private theorem zpow_sum_finset {ι G : Type*} [CommGroup G] (g : G) (s : Finset ι) (e : ι → ℤ) :
    g ^ (∑ a ∈ s, e a) = ∏ a ∈ s, g ^ (e a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, zpow_add, ih, Finset.prod_insert hat]

/-- Evaluating `SerreTatePairing.ofMatrix Q'` on a left standard basis vector `Pi.single i 1`. -/
private theorem ofMatrix_single_left {d' c' : ℕ} {G : Type*} [CommGroup G]
    (Q' : Fin d' → Fin c' → G) (i : Fin d') (v : Fin c' → ℤ) :
    (SerreTatePairing.ofMatrix Q').toFun (Pi.single i 1) v =
      ∏ k : Fin c', (Q' i k) ^ (v k) := by
  rw [SerreTatePairing.ofMatrix_apply]
  rw [Finset.prod_eq_single i]
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp
  · intro a _ ha
    exact Finset.prod_eq_one fun k _ => by simp [Pi.single_eq_of_ne ha]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Evaluating `SerreTatePairing.ofMatrix Q` on a right standard basis vector `Pi.single j 1`. -/
private theorem ofMatrix_single_right {d c : ℕ} {G : Type*} [CommGroup G]
    (Q : Fin d → Fin c → G) (u : Fin d → ℤ) (j : Fin c) :
    (SerreTatePairing.ofMatrix Q).toFun u (Pi.single j 1) =
      ∏ l : Fin d, (Q l j) ^ (u l) := by
  rw [SerreTatePairing.ofMatrix_apply]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Serre–Tate Homomorphism Lifting Theorem (Global Multiplicative Form)**: a special-fiber
homomorphism `f` intertwines the Serre–Tate pairings of `Q` and `Q'` if and only if `f` satisfies
the basis character-matrix equation
`∏ k, (Q' i k) ^ (f.etaleMat k j) = ∏ l, (Q l j) ^ (f.connDualMat l i)` for all `i, j`. -/
theorem serreTate_hom_lifting_iff {d c d' c' : ℕ} {G : Type*} [CommGroup G]
    (f : SpecialFiberHom d c d' c') (Q : Fin d → Fin c → G) (Q' : Fin d' → Fin c' → G) :
    f.IntertwinesPairing Q Q' ↔ f.CharacterMatrixEquation Q Q' := by
  constructor
  · intro hint i j
    have hij := hint (Pi.single i 1) (Pi.single j 1)
    rw [ofMatrix_single_left, ofMatrix_single_right] at hij
    have het : ∀ k : Fin c', f.etaleMat.mulVec (Pi.single j 1) k = f.etaleMat k j := fun k => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hco : ∀ l : Fin d, f.connDualMat.mulVec (Pi.single i 1) l = f.connDualMat l i :=
      fun l => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simpa only [het, hco] using hij
  · intro hchar y' x
    have hlhs : (SerreTatePairing.ofMatrix Q').toFun y' (f.etaleMat.mulVec x) =
        ∏ i : Fin d', ∏ j : Fin c,
          (∏ k : Fin c', (Q' i k) ^ (f.etaleMat k j)) ^ (y' i * x j) := by
      rw [SerreTatePairing.ofMatrix_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hstep : (∏ k : Fin c', (Q' i k) ^ (y' i * f.etaleMat.mulVec x k)) =
          ∏ k : Fin c', ∏ j : Fin c,
            ((Q' i k) ^ (f.etaleMat k j)) ^ (y' i * x j) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum, zpow_sum_finset]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_mul]
        congr 1
        ring
      rw [hstep, Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_zpow]
    have hrhs : (SerreTatePairing.ofMatrix Q).toFun (f.connDualMat.mulVec y') x =
        ∏ i : Fin d', ∏ j : Fin c,
          (∏ l : Fin d, (Q l j) ^ (f.connDualMat l i)) ^ (y' i * x j) := by
      rw [SerreTatePairing.ofMatrix_apply]
      have hstep : (∏ l : Fin d, ∏ j : Fin c, (Q l j) ^ (f.connDualMat.mulVec y' l * x j)) =
          ∏ l : Fin d, ∏ j : Fin c, ∏ i : Fin d',
            ((Q l j) ^ (f.connDualMat l i)) ^ (y' i * x j) := by
        refine Finset.prod_congr rfl fun l _ => ?_
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp [Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul, zpow_sum_finset]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_mul]
        congr 1
        ring
      rw [hstep, Finset.prod_comm]
      have hswap : (∏ j : Fin c, ∏ l : Fin d, ∏ i : Fin d',
            ((Q l j) ^ (f.connDualMat l i)) ^ (y' i * x j)) =
          ∏ j : Fin c, ∏ i : Fin d',
            (∏ l : Fin d, (Q l j) ^ (f.connDualMat l i)) ^ (y' i * x j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_zpow]
      rw [hswap, Finset.prod_comm]
    rw [hlhs, hrhs]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hchar i j]

/-- Product of any two elements in a square-zero ideal `I * I = ⊥` vanishes. -/
theorem mul_eq_zero_of_squareZero {R : Type*} [CommRing R] {I : Ideal R}
    (hsq : I * I = ⊥) {a b : R} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
  have hmem : a * b ∈ I * I := Ideal.mul_mem_mul ha hb
  rwa [hsq, Ideal.mem_bot] at hmem

/-- Unit `1 + t ∈ Rˣ` with explicit inverse `1 - t` for `t` in a square-zero ideal `I * I = ⊥`. -/
def squareZeroUnit {R : Type*} [CommRing R] {I : Ideal R} (hsq : I * I = ⊥)
    (t : R) (ht : t ∈ I) : Rˣ where
  val := 1 + t
  inv := 1 - t
  val_inv := by
    calc (1 + t) * (1 - t) = 1 - t * t := by ring
      _ = 1 := by rw [mul_eq_zero_of_squareZero hsq ht ht, sub_zero]
  inv_val := by
    calc (1 - t) * (1 + t) = 1 - t * t := by ring
      _ = 1 := by rw [mul_eq_zero_of_squareZero hsq ht ht, sub_zero]

/-- Natural-number power expansion `(1 + t)^n = 1 + n t` for `t` in a square-zero ideal. -/
private theorem coe_squareZeroUnit_pow {R : Type*} [CommRing R] {I : Ideal R} (hsq : I * I = ⊥)
    {t : R} (ht : t ∈ I) (n : ℕ) :
    (((squareZeroUnit hsq t ht) ^ n : Rˣ) : R) = 1 + (n : R) * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih]
    dsimp [squareZeroUnit]
    have htt : t * t = 0 := mul_eq_zero_of_squareZero hsq ht ht
    calc (1 + (n : R) * t) * (1 + t) = 1 + ((n : R) + 1) * t + (n : R) * (t * t) := by ring
      _ = 1 + ((n + 1 : ℕ) : R) * t := by
        rw [htt, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]

/-- Integer power expansion `(1 + t)^m = 1 + m t` for `t` in a square-zero ideal and `m ∈ ℤ`. -/
private theorem coe_squareZeroUnit_zpow {R : Type*} [CommRing R] {I : Ideal R} (hsq : I * I = ⊥)
    {t : R} (ht : t ∈ I) (m : ℤ) :
    (((squareZeroUnit hsq t ht) ^ m : Rˣ) : R) = 1 + (m : R) * t := by
  cases m with
  | ofNat n =>
    simpa using coe_squareZeroUnit_pow hsq ht n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have hinv : (squareZeroUnit hsq t ht)⁻¹ = squareZeroUnit hsq (-t) (Submodule.neg_mem I ht) := by
      ext
      dsimp [squareZeroUnit]
      ring
    rw [hinv, coe_squareZeroUnit_pow hsq (Submodule.neg_mem I ht) (n + 1)]
    push_cast
    ring

/-- Finite product expansion `∏ r ∈ s, (1 + u r) = 1 + ∑ r ∈ s, u r` for elements `u r` in a
square-zero ideal `I * I = ⊥`. -/
private theorem prod_one_add_of_squareZero {ι R : Type*} [CommRing R] {I : Ideal R}
    (hsq : I * I = ⊥)
    (s : Finset ι) (u : ι → R) (hu : ∀ r ∈ s, u r ∈ I) :
    (∏ r ∈ s, (1 + u r)) = 1 + ∑ r ∈ s, u r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s' ha ih =>
    have hua : u a ∈ I := hu a (Finset.mem_insert_self a s')
    have hus' : ∀ r ∈ s', u r ∈ I := fun r hr => hu r (Finset.mem_insert_of_mem hr)
    have hsum_mem : (∑ r ∈ s', u r) ∈ I := Submodule.sum_mem I hus'
    have hzero : u a * (∑ r ∈ s', u r) = 0 := mul_eq_zero_of_squareZero hsq hua hsum_mem
    rw [Finset.prod_insert ha, ih hus', Finset.sum_insert ha]
    calc
      (1 + u a) * (1 + ∑ r ∈ s', u r) =
          1 + (u a + ∑ r ∈ s', u r) + u a * (∑ r ∈ s', u r) := by ring
      _ = 1 + (u a + ∑ r ∈ s', u r) := by rw [hzero, add_zero]

/-- **Serre–Tate Homomorphism Lifting Theorem (First-Order Square-Zero Thickening Form)**: over a
square-zero ideal `I * I = ⊥` in a commutative ring `R`, a special-fiber homomorphism `f` lifts
between infinitesimal deformation matrices `T` and `T'` (`Q = 1 + T`, `Q' = 1 + T'`) if and only if
`A^∘_f * T = T' * M^{et}_f` in `Mat_{d' × c}(R)`. -/
theorem serreTate_firstOrder_lifting_iff {d c d' c' : ℕ} {R : Type*} [CommRing R]
    {I : Ideal R} (hsq : I * I = ⊥) (f : SpecialFiberHom d c d' c')
    (T : Matrix (Fin d) (Fin c) R) (hT : ∀ i j, T i j ∈ I)
    (T' : Matrix (Fin d') (Fin c') R) (hT' : ∀ i k, T' i k ∈ I) :
    f.IntertwinesPairing (fun l j => squareZeroUnit hsq (T l j) (hT l j))
        (fun i k => squareZeroUnit hsq (T' i k) (hT' i k)) ↔
      f.connMat.map (Int.castRingHom R) * T = T' * f.etaleMat.map (Int.castRingHom R) := by
  rw [serreTate_hom_lifting_iff]
  have hlhs : ∀ (i : Fin d') (j : Fin c),
      (∏ k : Fin c', (((squareZeroUnit hsq (T' i k) (hT' i k)) ^ (f.etaleMat k j) : Rˣ) : R)) =
        1 + (T' * f.etaleMat.map (Int.castRingHom R)) i j := by
    intro i j
    have hpow : ∀ k : Fin c',
        (((squareZeroUnit hsq (T' i k) (hT' i k)) ^ (f.etaleMat k j) : Rˣ) : R) =
          1 + T' i k * (f.etaleMat k j : R) := by
      intro k
      rw [coe_squareZeroUnit_zpow hsq (hT' i k) (f.etaleMat k j), mul_comm]
    simp_rw [hpow]
    rw [prod_one_add_of_squareZero hsq]
    · simp [Matrix.mul_apply]
    · intro k _
      exact Ideal.mul_mem_right _ I (hT' i k)
  have hrhs : ∀ (i : Fin d') (j : Fin c),
      (∏ l : Fin d, (((squareZeroUnit hsq (T l j) (hT l j)) ^ (f.connDualMat l i) : Rˣ) : R)) =
        1 + (f.connMat.map (Int.castRingHom R) * T) i j := by
    intro i j
    have hpow : ∀ l : Fin d,
        (((squareZeroUnit hsq (T l j) (hT l j)) ^ (f.connDualMat l i) : Rˣ) : R) =
          1 + (f.connMat i l : R) * T l j := by
      intro l
      rw [coe_squareZeroUnit_zpow hsq (hT l j) (f.connDualMat l i)]
      rfl
    simp_rw [hpow]
    rw [prod_one_add_of_squareZero hsq]
    · simp [Matrix.mul_apply]
    · intro l _
      exact Ideal.mul_mem_left I _ (hT l j)
  constructor
  · intro hchar
    ext i j
    have hij := congrArg (Units.coeHom R) (hchar i j)
    rw [map_prod, map_prod] at hij
    change (∏ k : Fin c', (((squareZeroUnit hsq (T' i k) (hT' i k)) ^ (f.etaleMat k j) : Rˣ) : R)) =
      (∏ l : Fin d, (((squareZeroUnit hsq (T l j) (hT l j)) ^ (f.connDualMat l i) : Rˣ) : R)) at hij
    rw [hlhs i j, hrhs i j] at hij
    exact (add_left_cancel hij).symm
  · intro hmat i j
    apply Units.ext
    change ((Units.coeHom R) (∏ k : Fin c', _)) = (Units.coeHom R) (∏ l : Fin d, _)
    rw [map_prod, map_prod]
    change (∏ k : Fin c', (((squareZeroUnit hsq (T' i k) (hT' i k)) ^ (f.etaleMat k j) : Rˣ) : R)) =
      ∏ l : Fin d, (((squareZeroUnit hsq (T l j) (hT l j)) ^ (f.connDualMat l i) : Rˣ) : R)
    rw [hlhs i j, hrhs i j, hmat]

/-! ### The Serre–Tate–Gross Canonical Lifting Theorem -/

/-- A special-fiber endomorphism of an ordinary `p`-divisible group of type `(d, c)`, given by a
pair of square integer matrices `(connMat, etaleMat) ∈ Mat_{d × d}(ℤ) × Mat_{c × c}(ℤ)`. -/
structure SpecialEndomorphism (d c : ℕ) where
  /-- Connected lattice endomorphism matrix `A^∘ ∈ Mat_{d × d}(ℤ)`. -/
  connMat : Matrix (Fin d) (Fin d) ℤ
  /-- Étale Tate-lattice endomorphism matrix `M^{et} ∈ Mat_{c × c}(ℤ)`. -/
  etaleMat : Matrix (Fin c) (Fin c) ℤ

namespace SpecialEndomorphism

variable {d c : ℕ}

/-- Extensionality for `SpecialEndomorphism`. -/
@[ext]
theorem ext {f g : SpecialEndomorphism d c}
    (hc : f.connMat = g.connMat) (he : f.etaleMat = g.etaleMat) : f = g := by
  cases f
  cases g
  congr

/-- Underlying `SpecialFiberHom d c d c` of a `SpecialEndomorphism d c`. -/
def toHom (f : SpecialEndomorphism d c) : SpecialFiberHom d c d c := ⟨f.connMat, f.etaleMat⟩

end SpecialEndomorphism

/-- Ring structure on `SpecialEndomorphism d c` under componentwise matrix operations. -/
scoped instance instRingSpecialEndomorphism {d c : ℕ} : Ring (SpecialEndomorphism d c) where
  zero := ⟨0, 0⟩
  one := ⟨1, 1⟩
  add f g := ⟨f.connMat + g.connMat, f.etaleMat + g.etaleMat⟩
  mul f g := ⟨f.connMat * g.connMat, f.etaleMat * g.etaleMat⟩
  neg f := ⟨-f.connMat, -f.etaleMat⟩
  sub f g := ⟨f.connMat - g.connMat, f.etaleMat - g.etaleMat⟩
  nsmul n f := ⟨n • f.connMat, n • f.etaleMat⟩
  zsmul z f := ⟨z • f.connMat, z • f.etaleMat⟩
  npow n f := ⟨f.connMat ^ n, f.etaleMat ^ n⟩
  natCast n := ⟨n, n⟩
  intCast z := ⟨z, z⟩
  add_assoc f g h :=
    SpecialEndomorphism.ext (add_assoc f.connMat g.connMat h.connMat)
      (add_assoc f.etaleMat g.etaleMat h.etaleMat)
  zero_add f := SpecialEndomorphism.ext (zero_add f.connMat) (zero_add f.etaleMat)
  add_zero f := SpecialEndomorphism.ext (add_zero f.connMat) (add_zero f.etaleMat)
  nsmul_zero f := SpecialEndomorphism.ext (zero_nsmul f.connMat) (zero_nsmul f.etaleMat)
  nsmul_succ n f := SpecialEndomorphism.ext (succ_nsmul f.connMat n) (succ_nsmul f.etaleMat n)
  sub_eq_add_neg f g :=
    SpecialEndomorphism.ext (sub_eq_add_neg f.connMat g.connMat)
      (sub_eq_add_neg f.etaleMat g.etaleMat)
  zsmul_zero' f := SpecialEndomorphism.ext (zero_zsmul f.connMat) (zero_zsmul f.etaleMat)
  zsmul_succ' n f :=
    SpecialEndomorphism.ext (SubNegMonoid.zsmul_succ' n f.connMat)
      (SubNegMonoid.zsmul_succ' n f.etaleMat)
  zsmul_neg' n f :=
    SpecialEndomorphism.ext (SubNegMonoid.zsmul_neg' n f.connMat)
      (SubNegMonoid.zsmul_neg' n f.etaleMat)
  neg_add_cancel f := SpecialEndomorphism.ext (neg_add_cancel f.connMat) (neg_add_cancel f.etaleMat)
  add_comm f g :=
    SpecialEndomorphism.ext (add_comm f.connMat g.connMat) (add_comm f.etaleMat g.etaleMat)
  left_distrib f g h :=
    SpecialEndomorphism.ext (mul_add f.connMat g.connMat h.connMat)
      (mul_add f.etaleMat g.etaleMat h.etaleMat)
  right_distrib f g h :=
    SpecialEndomorphism.ext (add_mul f.connMat g.connMat h.connMat)
      (add_mul f.etaleMat g.etaleMat h.etaleMat)
  zero_mul f := SpecialEndomorphism.ext (zero_mul f.connMat) (zero_mul f.etaleMat)
  mul_zero f := SpecialEndomorphism.ext (mul_zero f.connMat) (mul_zero f.etaleMat)
  mul_assoc f g h :=
    SpecialEndomorphism.ext (Matrix.mul_assoc f.connMat g.connMat h.connMat)
      (Matrix.mul_assoc f.etaleMat g.etaleMat h.etaleMat)
  one_mul f := SpecialEndomorphism.ext (Matrix.one_mul f.connMat) (Matrix.one_mul f.etaleMat)
  mul_one f := SpecialEndomorphism.ext (Matrix.mul_one f.connMat) (Matrix.mul_one f.etaleMat)
  npow_zero f := SpecialEndomorphism.ext (pow_zero f.connMat) (pow_zero f.etaleMat)
  npow_succ n f := SpecialEndomorphism.ext (pow_succ f.connMat n) (pow_succ f.etaleMat n)
  natCast_zero := SpecialEndomorphism.ext Nat.cast_zero Nat.cast_zero
  natCast_succ n := SpecialEndomorphism.ext (Nat.cast_succ n) (Nat.cast_succ n)
  intCast_ofNat n := SpecialEndomorphism.ext (Int.cast_natCast n) (Int.cast_natCast n)
  intCast_negSucc n := SpecialEndomorphism.ext (Int.cast_negSucc n) (Int.cast_negSucc n)

/-- The subring `End_Q(d, c) ≤ SpecialEndomorphism d c` of special-fiber endomorphisms lifting to
the deformation with Serre–Tate coordinate matrix `Q : Fin d → Fin c → G`. -/
def liftedEndSubring {d c : ℕ} {G : Type*} [CommGroup G] (Q : Fin d → Fin c → G) :
    Subring (SpecialEndomorphism d c) where
  carrier := {f : SpecialEndomorphism d c | f.toHom.IntertwinesPairing Q Q}
  mul_mem' {f g} hf hg := by
    change (f * g).toHom.IntertwinesPairing Q Q
    rw [show (f * g).toHom = f.toHom.comp g.toHom from rfl]
    exact SpecialFiberHom.IntertwinesPairing.comp hf hg
  one_mem' := by
    change (1 : SpecialEndomorphism d c).toHom.IntertwinesPairing Q Q
    rw [show (1 : SpecialEndomorphism d c).toHom = SpecialFiberHom.id d c from rfl]
    exact SpecialFiberHom.IntertwinesPairing.id Q
  add_mem' {f g} hf hg := by
    change (f + g).toHom.IntertwinesPairing Q Q
    rw [show (f + g).toHom = f.toHom + g.toHom from rfl]
    exact SpecialFiberHom.IntertwinesPairing.add hf hg
  zero_mem' := by
    change (0 : SpecialEndomorphism d c).toHom.IntertwinesPairing Q Q
    rw [show (0 : SpecialEndomorphism d c).toHom = 0 from rfl]
    exact SpecialFiberHom.IntertwinesPairing.zero Q Q
  neg_mem' {f} hf := by
    change (-f).toHom.IntertwinesPairing Q Q
    rw [show (-f).toHom = -f.toHom from rfl]
    exact SpecialFiberHom.IntertwinesPairing.neg hf

/-- Lifted endomorphism subring attached directly to an `OrdinaryDeformation d c R`. -/
noncomputable def OrdinaryDeformation.liftedEndSubring {d c : ℕ} {R : Type*}
    [CommRing R] [IsLocalRing R] (D : OrdinaryDeformation d c R) :
    Subring (SpecialEndomorphism d c) :=
  AlgebraicGeometry.AbelianVarieties.liftedEndSubring (fun i j => D.qCoord i j)

/-- Rosati–Cartier dual involution `f^† = ((M^{et}_f)^T, (A^∘_f)^T)` on
`SpecialEndomorphism g g`. -/
def rosatiDual {g : ℕ} (f : SpecialEndomorphism g g) : SpecialEndomorphism g g :=
  ⟨f.etaleMat.transpose, f.connMat.transpose⟩

/-- The Rosati–Cartier dual is an involution: `(f^†)^† = f`. -/
@[scoped simp]
theorem rosatiDual_rosatiDual {g : ℕ} (f : SpecialEndomorphism g g) :
    rosatiDual (rosatiDual f) = f :=
  SpecialEndomorphism.ext (Matrix.transpose_transpose f.connMat)
    (Matrix.transpose_transpose f.etaleMat)

/-- Rosati–Cartier duality reverses multiplication: `(f * h)^† = h^† * f^†`. -/
theorem rosatiDual_mul {g : ℕ} (f h : SpecialEndomorphism g g) :
    rosatiDual (f * h) = rosatiDual h * rosatiDual f :=
  SpecialEndomorphism.ext (Matrix.transpose_mul f.etaleMat h.etaleMat)
    (Matrix.transpose_mul f.connMat h.connMat)

/-- **Serre–Tate–Gross Canonical Lifting Theorem (Part i)**: at the canonical identity coordinate
`Q_can = 1` (`Q i j = 1`), every special-fiber endomorphism lifts:
`liftedEndSubring (fun _ _ => 1) = ⊤`. -/
theorem liftedEndSubring_canonical_eq_top (d c : ℕ) (G : Type*) [CommGroup G] :
    liftedEndSubring (fun (_ : Fin d) (_ : Fin c) => (1 : G)) = ⊤ := by
  ext f
  simp only [Subring.mem_top, iff_true]
  change f.toHom.IntertwinesPairing _ _
  rw [serreTate_hom_lifting_iff]
  intro i j
  simp

/-- At `OrdinaryDeformation.canonical d c R`, every special-fiber endomorphism lifts. -/
theorem OrdinaryDeformation.liftedEndSubring_canonical (d c : ℕ) (R : Type*)
    [CommRing R] [IsLocalRing R] :
    (OrdinaryDeformation.canonical d c R).liftedEndSubring = ⊤ := by
  dsimp [OrdinaryDeformation.liftedEndSubring]
  rw [show (fun i j => (OrdinaryDeformation.canonical d c R).qCoord i j) =
      fun (_ : Fin d) (_ : Fin c) => (1 : principalUnitSubgroup R) from
    funext fun i => funext fun j => OrdinaryDeformation.qCoord_canonical i j]
  exact liftedEndSubring_canonical_eq_top d c (principalUnitSubgroup R)

/-- Canonical ring isomorphism `SpecialEndomorphism d c ≃+* liftedEndSubring (fun _ _ => 1)`
realizing the full Serre–Tate endomorphism lifting at the canonical coordinate `Q = 1`. -/
def canonicalLiftEndRingEquiv (d c : ℕ) (G : Type*) [CommGroup G] :
    SpecialEndomorphism d c ≃+*
      liftedEndSubring (fun (_ : Fin d) (_ : Fin c) => (1 : G)) :=
  Subring.topEquiv.symm.trans
    (RingEquiv.subringCongr (liftedEndSubring_canonical_eq_top d c G).symm)

/-- Every CM ring homomorphism `ρ : S →+* SpecialEndomorphism d c` lifts uniquely through the
canonical coordinate subring `liftedEndSubring (fun _ _ => 1)`. -/
def liftCmRingAction {d c : ℕ} {S G : Type*} [Ring S] [CommGroup G]
    (ρ : S →+* SpecialEndomorphism d c) :
    S →+* liftedEndSubring (fun (_ : Fin d) (_ : Fin c) => (1 : G)) :=
  (canonicalLiftEndRingEquiv d c G).toRingHom.comp ρ

/-- **Serre–Tate–Gross Canonical Lifting Theorem (Part ii — Rosati Symmetry)**: on any symmetric
(principally polarized) Serre–Tate coordinate matrix `Q` (`Q i j = Q j i`), `rosatiDual f` lifts to
`Q` if and only if `f` lifts to `Q`. -/
theorem mem_liftedEndSubring_rosatiDual_iff {g : ℕ} {G : Type*} [CommGroup G]
    {Q : Fin g → Fin g → G} (hsym : ∀ i j : Fin g, Q i j = Q j i)
    (f : SpecialEndomorphism g g) :
    rosatiDual f ∈ liftedEndSubring Q ↔ f ∈ liftedEndSubring Q := by
  have hforward : ∀ h : SpecialEndomorphism g g,
      h ∈ liftedEndSubring Q → rosatiDual h ∈ liftedEndSubring Q := by
    intro h hh
    change h.toHom.IntertwinesPairing Q Q at hh
    change (rosatiDual h).toHom.IntertwinesPairing Q Q
    rw [serreTate_hom_lifting_iff] at hh ⊢
    intro i j
    have hji := (hh j i).symm
    have hl : (∏ k : Fin g, (Q i k) ^ ((rosatiDual h).toHom.etaleMat k j)) =
        ∏ k : Fin g, (Q k i) ^ (h.toHom.connDualMat k j) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hsym i k]
      rfl
    have hr : (∏ l : Fin g, (Q l j) ^ ((rosatiDual h).toHom.connDualMat l i)) =
        ∏ l : Fin g, (Q j l) ^ (h.toHom.etaleMat l i) := by
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [hsym l j]
      rfl
    rw [hl, hr]
    exact hji
  constructor
  · intro hdual
    have hdd := hforward (rosatiDual f) hdual
    rwa [rosatiDual_rosatiDual] at hdd
  · exact hforward f

/-- Diagonal special-fiber endomorphism with connected eigenvalues `eigConn ∈ ℤ^d` and étale
eigenvalues `eigEt ∈ ℤ^c`. -/
def diagonalEndomorphism {d c : ℕ} (eigConn : Fin d → ℤ) (eigEt : Fin c → ℤ) :
    SpecialEndomorphism d c :=
  ⟨Matrix.diagonal eigConn, Matrix.diagonal eigEt⟩

/-- **Diagonal CM Operator Lifting Criterion**: `diagonalEndomorphism eigConn eigEt` lifts to `Q`
if and only if `(Q i j) ^ (eigEt j - eigConn i) = 1` for every `(i, j) ∈ Fin d × Fin c`. -/
theorem diagonalEndomorphism_mem_liftedEndSubring_iff {d c : ℕ} {G : Type*} [CommGroup G]
    (Q : Fin d → Fin c → G) (eigConn : Fin d → ℤ) (eigEt : Fin c → ℤ) :
    diagonalEndomorphism eigConn eigEt ∈ liftedEndSubring Q ↔
      ∀ (i : Fin d) (j : Fin c), (Q i j) ^ (eigEt j - eigConn i) = 1 := by
  change (diagonalEndomorphism eigConn eigEt).toHom.IntertwinesPairing Q Q ↔ _
  rw [serreTate_hom_lifting_iff]
  have hl : ∀ (i : Fin d) (j : Fin c),
      (∏ k : Fin c, (Q i k) ^ ((diagonalEndomorphism eigConn eigEt).toHom.etaleMat k j)) =
        (Q i j) ^ (eigEt j) := by
    intro i j
    rw [Finset.prod_eq_single j]
    · simp [diagonalEndomorphism, SpecialEndomorphism.toHom]
    · intro k _ hk
      simp [diagonalEndomorphism, SpecialEndomorphism.toHom, Matrix.diagonal_apply_ne eigEt hk]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hr : ∀ (i : Fin d) (j : Fin c),
      (∏ l : Fin d, (Q l j) ^ ((diagonalEndomorphism eigConn eigEt).toHom.connDualMat l i)) =
        (Q i j) ^ (eigConn i) := by
    intro i j
    rw [Finset.prod_eq_single i]
    · simp [diagonalEndomorphism, SpecialEndomorphism.toHom, SpecialFiberHom.connDualMat]
    · intro l _ hl_ne
      simp [diagonalEndomorphism, SpecialEndomorphism.toHom, SpecialFiberHom.connDualMat,
        Matrix.diagonal_apply_ne eigConn hl_ne.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  constructor
  · intro h i j
    have hij := h i j
    rw [hl i j, hr i j] at hij
    rw [zpow_sub, hij, mul_inv_cancel]
  · intro h i j
    rw [hl i j, hr i j]
    exact eq_of_div_eq_one (by simpa only [zpow_sub, div_eq_mul_inv] using h i j)

/-- **Uniqueness of the Canonical Fixed Point (Torsion-Free Case)**: if `G` has no nontrivial
`ℤ`-torsion (`∀ g, ∀ n ≠ 0, g ^ n = 1 → g = 1`) and a diagonal CM operator has regular/distinct
connected vs. étale eigenvalues (`eigEt j ≠ eigConn i` for all `i, j`), then `Q = 1` is the unique
coordinate matrix to which `diagonalEndomorphism eigConn eigEt` lifts. -/
theorem canonical_unique_of_regular_torsionFree {d c : ℕ} {G : Type*} [CommGroup G]
    (htf : ∀ (g : G) (n : ℤ), n ≠ 0 → g ^ n = 1 → g = 1)
    {eigConn : Fin d → ℤ} {eigEt : Fin c → ℤ}
    (hreg : ∀ (i : Fin d) (j : Fin c), eigEt j ≠ eigConn i)
    (Q : Fin d → Fin c → G)
    (hlift : diagonalEndomorphism eigConn eigEt ∈ liftedEndSubring Q) :
    Q = fun _ _ => 1 := by
  rw [diagonalEndomorphism_mem_liftedEndSubring_iff] at hlift
  funext i j
  exact htf (Q i j) (eigEt j - eigConn i) (sub_ne_zero.mpr (hreg i j)) (hlift i j)

/-- **Uniqueness of the Canonical Fixed Point (Coprime `p`-Primary Torsion Case)**: over an
Artinian local thickening where every element of `G` satisfies `g ^ (p ^ N) = 1` and `p` is
coprime to `|eigEt j - eigConn i|` for all `(i, j)`, `Q = 1` is again the unique coordinate matrix
to which `diagonalEndomorphism eigConn eigEt` lifts. -/
theorem canonical_unique_of_coprime_prime_pow_torsion {d c : ℕ} {G : Type*} [CommGroup G]
    {p N : ℕ} (hpN : ∀ g : G, g ^ (p ^ N) = 1)
    {eigConn : Fin d → ℤ} {eigEt : Fin c → ℤ}
    (hcop : ∀ (i : Fin d) (j : Fin c), p.Coprime (eigEt j - eigConn i).natAbs)
    (Q : Fin d → Fin c → G)
    (hlift : diagonalEndomorphism eigConn eigEt ∈ liftedEndSubring Q) :
    Q = fun _ _ => 1 := by
  rw [diagonalEndomorphism_mem_liftedEndSubring_iff] at hlift
  funext i j
  have hdvd_diff : (orderOf (Q i j) : ℤ) ∣ (eigEt j - eigConn i) :=
    orderOf_dvd_iff_zpow_eq_one.mpr (hlift i j)
  have hdvd_abs : orderOf (Q i j) ∣ (eigEt j - eigConn i).natAbs :=
    Int.ofNat_dvd_left.mp hdvd_diff
  have hdvd_pow : orderOf (Q i j) ∣ p ^ N :=
    orderOf_dvd_iff_pow_eq_one.mpr (hpN (Q i j))
  have hcopN : (p ^ N).Coprime (eigEt j - eigConn i).natAbs :=
    (hcop i j).pow_left N
  have hdvd_gcd : orderOf (Q i j) ∣ (p ^ N).gcd (eigEt j - eigConn i).natAbs :=
    Nat.dvd_gcd hdvd_pow hdvd_abs
  rw [hcopN.gcd_eq_one, Nat.dvd_one] at hdvd_gcd
  exact orderOf_eq_one_iff.mp hdvd_gcd

/-! ### Gross's Classification of Quasi-Canonical CM Liftings -/

/-- The monogenic quadratic ring `O_{tr, nm} = ℤ[τ]/(τ^2 - tr * τ + nm)`, represented by integer
coordinates `re + im * τ` (`re, im ∈ ℤ`). -/
structure QuadraticCmOrder (tr nm : ℤ) where
  /-- Rational integer coordinate `a` in `a + b * τ`. -/
  re : ℤ
  /-- Generator coordinate `b` in `a + b * τ`. -/
  im : ℤ
  deriving DecidableEq

/-- Extensionality for `QuadraticCmOrder`. -/
@[ext]
theorem QuadraticCmOrder.ext {tr nm : ℤ} {x y : QuadraticCmOrder tr nm}
    (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  congr

/-- Commutative ring structure on `QuadraticCmOrder tr nm` with relation `τ^2 = tr * τ - nm`. -/
scoped instance instCommRingQuadraticCmOrder {tr nm : ℤ} :
    CommRing (QuadraticCmOrder tr nm) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re - nm * x.im * y.im,
    x.re * y.im + x.im * y.re + tr * x.im * y.im⟩
  nsmul n x := ⟨n * x.re, n * x.im⟩
  zsmul z x := ⟨z * x.re, z * x.im⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  add_assoc x y z := QuadraticCmOrder.ext (add_assoc x.re y.re z.re) (add_assoc x.im y.im z.im)
  zero_add x := QuadraticCmOrder.ext (zero_add x.re) (zero_add x.im)
  add_zero x := QuadraticCmOrder.ext (add_zero x.re) (add_zero x.im)
  nsmul_zero x := by
    apply QuadraticCmOrder.ext
    · change ((0 : ℕ) : ℤ) * x.re = 0
      simp
    · change ((0 : ℕ) : ℤ) * x.im = 0
      simp
  nsmul_succ n x := by
    apply QuadraticCmOrder.ext
    · change ((n + 1 : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re
      push_cast
      ring
    · change ((n + 1 : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im
      push_cast
      ring
  sub_eq_add_neg x y := QuadraticCmOrder.ext (sub_eq_add_neg x.re y.re) (sub_eq_add_neg x.im y.im)
  zsmul_zero' x := QuadraticCmOrder.ext (zero_mul x.re) (zero_mul x.im)
  zsmul_succ' n x := by
    apply QuadraticCmOrder.ext
    · change ((n.succ : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re
      rw [Nat.succ_eq_add_one]
      push_cast
      ring
    · change ((n.succ : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im
      rw [Nat.succ_eq_add_one]
      push_cast
      ring
  zsmul_neg' n x := by
    apply QuadraticCmOrder.ext
    · change Int.negSucc n * x.re = -(((n.succ : ℕ) : ℤ) * x.re)
      rw [Int.negSucc_eq, Nat.succ_eq_add_one]
      push_cast
      ring
    · change Int.negSucc n * x.im = -(((n.succ : ℕ) : ℤ) * x.im)
      rw [Int.negSucc_eq, Nat.succ_eq_add_one]
      push_cast
      ring
  neg_add_cancel x := QuadraticCmOrder.ext (neg_add_cancel x.re) (neg_add_cancel x.im)
  add_comm x y := QuadraticCmOrder.ext (add_comm x.re y.re) (add_comm x.im y.im)
  left_distrib x y z := by
    apply QuadraticCmOrder.ext
    · change x.re * (y.re + z.re) - nm * x.im * (y.im + z.im) =
        (x.re * y.re - nm * x.im * y.im) + (x.re * z.re - nm * x.im * z.im)
      ring
    · change x.re * (y.im + z.im) + x.im * (y.re + z.re) + tr * x.im * (y.im + z.im) =
        (x.re * y.im + x.im * y.re + tr * x.im * y.im) +
          (x.re * z.im + x.im * z.re + tr * x.im * z.im)
      ring
  right_distrib x y z := by
    apply QuadraticCmOrder.ext
    · change (x.re + y.re) * z.re - nm * (x.im + y.im) * z.im =
        (x.re * z.re - nm * x.im * z.im) + (y.re * z.re - nm * y.im * z.im)
      ring
    · change (x.re + y.re) * z.im + (x.im + y.im) * z.re + tr * (x.im + y.im) * z.im =
        (x.re * z.im + x.im * z.re + tr * x.im * z.im) +
          (y.re * z.im + y.im * z.re + tr * y.im * z.im)
      ring
  zero_mul x := by
    apply QuadraticCmOrder.ext
    · change 0 * x.re - nm * 0 * x.im = 0
      ring
    · change 0 * x.im + 0 * x.re + tr * 0 * x.im = 0
      ring
  mul_zero x := by
    apply QuadraticCmOrder.ext
    · change x.re * 0 - nm * x.im * 0 = 0
      ring
    · change x.re * 0 + x.im * 0 + tr * x.im * 0 = 0
      ring
  mul_assoc x y z := by
    apply QuadraticCmOrder.ext
    · change (x.re * y.re - nm * x.im * y.im) * z.re -
          nm * (x.re * y.im + x.im * y.re + tr * x.im * y.im) * z.im =
        x.re * (y.re * z.re - nm * y.im * z.im) -
          nm * x.im * (y.re * z.im + y.im * z.re + tr * y.im * z.im)
      ring
    · change (x.re * y.re - nm * x.im * y.im) * z.im +
          (x.re * y.im + x.im * y.re + tr * x.im * y.im) * z.re +
          tr * (x.re * y.im + x.im * y.re + tr * x.im * y.im) * z.im =
        x.re * (y.re * z.im + y.im * z.re + tr * y.im * z.im) +
          x.im * (y.re * z.re - nm * y.im * z.im) +
          tr * x.im * (y.re * z.im + y.im * z.re + tr * y.im * z.im)
      ring
  one_mul x := by
    apply QuadraticCmOrder.ext
    · change 1 * x.re - nm * 0 * x.im = x.re
      ring
    · change 1 * x.im + 0 * x.re + tr * 0 * x.im = x.im
      ring
  mul_one x := by
    apply QuadraticCmOrder.ext
    · change x.re * 1 - nm * x.im * 0 = x.re
      ring
    · change x.re * 0 + x.im * 1 + tr * x.im * 0 = x.im
      ring
  natCast_zero := rfl
  natCast_succ n := QuadraticCmOrder.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl
  mul_comm x y := by
    apply QuadraticCmOrder.ext
    · change x.re * y.re - nm * x.im * y.im = y.re * x.re - nm * y.im * x.im
      ring
    · change x.re * y.im + x.im * y.re + tr * x.im * y.im =
        y.re * x.im + y.im * x.re + tr * y.im * x.im
      ring

namespace QuadraticCmOrder

variable {tr nm : ℤ}

/-- Distinguished generator `τ = 0 + 1 * τ ∈ QuadraticCmOrder tr nm`. -/
def gen (tr nm : ℤ) : QuadraticCmOrder tr nm := ⟨0, 1⟩

/-- Defining quadratic polynomial identity `τ^2 - tr * τ + nm = 0`. -/
theorem gen_sq_sub_tr_add_nm (tr nm : ℤ) :
    (gen tr nm) ^ 2 - (tr : QuadraticCmOrder tr nm) * gen tr nm +
      (nm : QuadraticCmOrder tr nm) = 0 := by
  rw [pow_two]
  apply ext
  · change (0 * 0 - nm * 1 * 1) - (tr * 0 - nm * 0 * 1) + nm = 0
    ring
  · change (0 * 1 + 1 * 0 + tr * 1 * 1) - (tr * 1 + 0 * 0 + tr * 0 * 1) + 0 = 0
    ring

end QuadraticCmOrder

/-- The subring `O_{tr, nm, f} = ℤ + f * O_{tr, nm}` of conductor `f ∈ ℕ` inside
`QuadraticCmOrder tr nm`, consisting of `a + b τ` with `(f : ℤ) ∣ b`. -/
def conductorOrder (tr nm : ℤ) (f : ℕ) : Subring (QuadraticCmOrder tr nm) where
  carrier := {x : QuadraticCmOrder tr nm | (f : ℤ) ∣ x.im}
  mul_mem' {x y} hx hy := by
    change (f : ℤ) ∣ (x.re * y.im + x.im * y.re + tr * x.im * y.im)
    have h1 : (f : ℤ) ∣ x.re * y.im := dvd_mul_of_dvd_right hy x.re
    have h2 : (f : ℤ) ∣ x.im * y.re := dvd_mul_of_dvd_left hx y.re
    have h3 : (f : ℤ) ∣ tr * x.im * y.im := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hx y.im) tr
    exact dvd_add (dvd_add h1 h2) h3
  one_mem' := dvd_zero (f : ℤ)
  add_mem' {x y} hx hy := dvd_add hx hy
  zero_mem' := dvd_zero (f : ℤ)
  neg_mem' {x} hx := dvd_neg.mpr hx

/-- At conductor `f = 1`, `conductorOrder tr nm 1 = ⊤` is the full quadratic order. -/
@[scoped simp]
theorem conductorOrder_one_eq_top (tr nm : ℤ) :
    conductorOrder tr nm 1 = ⊤ := by
  ext x
  simp only [Subring.mem_top, iff_true]
  exact one_dvd x.im

/-- Divisibility `f₁ ∣ f₂` reverses inclusion of conductor orders:
`conductorOrder tr nm f₂ ≤ conductorOrder tr nm f₁`. -/
theorem conductorOrder_antitone_dvd (tr nm : ℤ) {f₁ f₂ : ℕ} (hdvd : f₁ ∣ f₂) :
    conductorOrder tr nm f₂ ≤ conductorOrder tr nm f₁ := by
  intro x hx
  exact dvd_trans (Int.ofNat_dvd.mpr hdvd) hx

/-- A split CM character pair `P = (cConn, cEt)` with distinct connected and étale eigenvalues
`cConn ≠ cEt`, modeling an ordinary split CM action of `O_{cConn + cEt, cConn * cEt}` on a
1-dimensional ordinary `p`-divisible group. -/
structure CmCharacterPair where
  /-- Connected tangent character value `ψ^∘(τ) ∈ ℤ`. -/
  cConn : ℤ
  /-- Étale Tate character value `ψ^{et}(τ) ∈ ℤ`. -/
  cEt : ℤ
  /-- Distinctness of split CM characters `ψ^∘(τ) ≠ ψ^{et}(τ)`. -/
  cConn_ne_cEt : cConn ≠ cEt

namespace CmCharacterPair

/-- Trace `t_P = cConn + cEt` of a `CmCharacterPair`. -/
def trace (P : CmCharacterPair) : ℤ := P.cConn + P.cEt

/-- Norm `n_P = cConn * cEt` of a `CmCharacterPair`. -/
def norm (P : CmCharacterPair) : ℤ := P.cConn * P.cEt

/-- Character difference `Δ_P = cEt - cConn ≠ 0`. -/
def charDiff (P : CmCharacterPair) : ℤ := P.cEt - P.cConn

/-- The character difference `P.charDiff` is nonzero. -/
theorem charDiff_ne_zero (P : CmCharacterPair) : P.charDiff ≠ 0 :=
  sub_ne_zero.mpr P.cConn_ne_cEt.symm

/-- Connected character ring homomorphism `ψ^∘ : QuadraticCmOrder P.trace P.norm →+* ℤ`. -/
def connChar (P : CmCharacterPair) : QuadraticCmOrder P.trace P.norm →+* ℤ where
  toFun x := x.re + x.im * P.cConn
  map_one' := add_eq_left.mpr (zero_mul P.cConn)
  map_zero' := add_eq_left.mpr (zero_mul P.cConn)
  map_add' x y := by
    change (x.re + y.re) + (x.im + y.im) * P.cConn =
      (x.re + x.im * P.cConn) + (y.re + y.im * P.cConn)
    ring
  map_mul' x y := by
    change (x.re * y.re - (P.cConn * P.cEt) * x.im * y.im) +
        (x.re * y.im + x.im * y.re + (P.cConn + P.cEt) * x.im * y.im) * P.cConn =
      (x.re + x.im * P.cConn) * (y.re + y.im * P.cConn)
    ring

/-- Étale character ring homomorphism `ψ^{et} : QuadraticCmOrder P.trace P.norm →+* ℤ`. -/
def etaleChar (P : CmCharacterPair) : QuadraticCmOrder P.trace P.norm →+* ℤ where
  toFun x := x.re + x.im * P.cEt
  map_one' := add_eq_left.mpr (zero_mul P.cEt)
  map_zero' := add_eq_left.mpr (zero_mul P.cEt)
  map_add' x y := by
    change (x.re + y.re) + (x.im + y.im) * P.cEt =
      (x.re + x.im * P.cEt) + (y.re + y.im * P.cEt)
    ring
  map_mul' x y := by
    change (x.re * y.re - (P.cConn * P.cEt) * x.im * y.im) +
        (x.re * y.im + x.im * y.re + (P.cConn + P.cEt) * x.im * y.im) * P.cEt =
      (x.re + x.im * P.cEt) * (y.re + y.im * P.cEt)
    ring

/-- Induced special-fiber CM action
`ρ_P : QuadraticCmOrder P.trace P.norm →+* SpecialEndomorphism 1 1`. -/
def specialAction (P : CmCharacterPair) :
    QuadraticCmOrder P.trace P.norm →+* SpecialEndomorphism 1 1 where
  toFun x := diagonalEndomorphism (fun _ => P.connChar x) (fun _ => P.etaleChar x)
  map_one' := SpecialEndomorphism.ext
    (by rw [show (fun (_ : Fin 1) => P.connChar 1) = 1 from funext fun _ => map_one P.connChar]
        exact Matrix.diagonal_one)
    (by rw [show (fun (_ : Fin 1) => P.etaleChar 1) = 1 from funext fun _ => map_one P.etaleChar]
        exact Matrix.diagonal_one)
  map_zero' := SpecialEndomorphism.ext
    (by rw [show (fun (_ : Fin 1) => P.connChar 0) = 0 from funext fun _ => map_zero P.connChar]
        exact Matrix.diagonal_zero)
    (by rw [show (fun (_ : Fin 1) => P.etaleChar 0) = 0 from funext fun _ => map_zero P.etaleChar]
        exact Matrix.diagonal_zero)
  map_add' x y := SpecialEndomorphism.ext
    (by change Matrix.diagonal _ = Matrix.diagonal _ + Matrix.diagonal _
        rw [Matrix.diagonal_add]
        exact congrArg Matrix.diagonal (funext fun _ => map_add P.connChar x y))
    (by change Matrix.diagonal _ = Matrix.diagonal _ + Matrix.diagonal _
        rw [Matrix.diagonal_add]
        exact congrArg Matrix.diagonal (funext fun _ => map_add P.etaleChar x y))
  map_mul' x y := SpecialEndomorphism.ext
    (by change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]
        exact congrArg Matrix.diagonal (funext fun _ => map_mul P.connChar x y))
    (by change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]
        exact congrArg Matrix.diagonal (funext fun _ => map_mul P.etaleChar x y))

/-- Pulled-back lifted CM order `O_P(ζ) = ρ_P⁻¹(End_{(ζ)}(1, 1)) ≤ QuadraticCmOrder P.trace P.norm`
at a Serre–Tate coordinate `ζ ∈ G`. -/
def liftedOrder {G : Type*} [CommGroup G] (P : CmCharacterPair) (ζ : G) :
    Subring (QuadraticCmOrder P.trace P.norm) :=
  (liftedEndSubring (fun (_ : Fin 1) (_ : Fin 1) => ζ)).comap P.specialAction

/-- **Gross's Quasi-Canonical Endomorphism Order Classification (Part i)**: an element `x = a + b τ`
lifts to the deformation with Serre–Tate coordinate `ζ` if and only if
`ζ ^ (b * (cEt - cConn)) = 1`. -/
theorem mem_liftedOrder_iff {G : Type*} [CommGroup G] (P : CmCharacterPair)
    (ζ : G) (x : QuadraticCmOrder P.trace P.norm) :
    x ∈ P.liftedOrder ζ ↔ ζ ^ (x.im * (P.cEt - P.cConn)) = 1 := by
  change P.specialAction x ∈ liftedEndSubring (fun (_ : Fin 1) (_ : Fin 1) => ζ) ↔ _
  dsimp [specialAction]
  rw [diagonalEndomorphism_mem_liftedEndSubring_iff]
  have hexp : P.etaleChar x - P.connChar x = x.im * (P.cEt - P.cConn) := by
    dsimp [etaleChar, connChar]
    ring
  constructor
  · intro h
    have h0 := h 0 0
    rwa [hexp] at h0
  · intro h i j
    fin_cases i
    fin_cases j
    rwa [hexp]

/-- **Gross's Quasi-Canonical Endomorphism Order Classification (Part ii)**: for prime `p`, level
`s ∈ ℕ`, and `ζ ∈ G` of exact multiplicative order `orderOf ζ = p ^ s`, the lifted CM order is the
exact conductor order `ℤ + p ^ (s - v_p(|cEt - cConn|)) * O_{t_P, n_P}` (where natural subtraction
`s - v` equals `max(s - v, 0)`). -/
theorem liftedOrder_eq_conductorOrder {G : Type*} [CommGroup G] (P : CmCharacterPair)
    (p : ℕ) [hp : Fact p.Prime] (s : ℕ) (ζ : G) (hord : orderOf ζ = p ^ s) :
    P.liftedOrder ζ =
      conductorOrder P.trace P.norm (p ^ (s - (P.cEt - P.cConn).natAbs.factorization p)) := by
  ext x
  rw [P.mem_liftedOrder_iff]
  have hcond : x ∈ conductorOrder P.trace P.norm
      (p ^ (s - (P.cEt - P.cConn).natAbs.factorization p)) ↔
        ((p ^ (s - (P.cEt - P.cConn).natAbs.factorization p) : ℕ) : ℤ) ∣ x.im :=
    Iff.rfl
  rw [hcond, ← orderOf_dvd_iff_zpow_eq_one, hord]
  rw [Int.ofNat_dvd_left, Int.ofNat_dvd_left, Int.natAbs_mul]
  set m : ℕ := (P.cEt - P.cConn).natAbs
  have hm_ne : m ≠ 0 := Int.natAbs_ne_zero.mpr P.charDiff_ne_zero
  set v : ℕ := m.factorization p
  set u : ℕ := m / p ^ v
  have hfact : p ^ v * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop_u : p.Coprime u := Nat.coprime_ordCompl hp.out hm_ne
  by_cases hsv : s ≤ v
  · have hsub : s - v = 0 := Nat.sub_eq_zero_of_le hsv
    rw [hsub, pow_zero]
    constructor
    · intro _
      exact one_dvd x.im.natAbs
    · intro _
      have hdvd1 : p ^ s ∣ p ^ v := Nat.pow_dvd_pow p hsv
      have hdvd2 : p ^ v ∣ m := ⟨u, hfact.symm⟩
      exact dvd_trans (dvd_trans hdvd1 hdvd2) (dvd_mul_left m x.im.natAbs)
  · have hvs : v ≤ s := Nat.le_of_not_ge hsv
    have hs_eq : s = v + (s - v) := (Nat.add_sub_of_le hvs).symm
    have hpow_split : p ^ s = p ^ v * p ^ (s - v) := by
      conv_lhs => rw [hs_eq]
      exact pow_add p v (s - v)
    have hmul_split : x.im.natAbs * m = p ^ v * (x.im.natAbs * u) := by
      rw [← hfact]
      ring
    have hpv_ne : p ^ v ≠ 0 := pow_ne_zero v hp.out.ne_zero
    rw [hpow_split, hmul_split, mul_dvd_mul_iff_left hpv_ne]
    have hcop_pow : (p ^ (s - v)).Coprime u := hcop_u.pow_left (s - v)
    constructor
    · intro hdvd
      exact hcop_pow.dvd_of_dvd_mul_right hdvd
    · intro hdvd
      exact dvd_mul_of_dvd_left hdvd u

/-- **Gross's Classification at Ordinary Unramified Split CM Primes**: when `p` is coprime to
`|cEt - cConn|` (so `v_p(|cEt - cConn|) = 0`), at `ζ` of exact order `p ^ s` the lifted CM order is
precisely `conductorOrder P.trace P.norm (p ^ s) = ℤ + p ^ s * O_{t_P, n_P}`. -/
theorem liftedOrder_eq_conductorOrder_of_coprime {G : Type*} [CommGroup G]
    (P : CmCharacterPair) (p : ℕ) [hp : Fact p.Prime] (s : ℕ) (ζ : G)
    (hord : orderOf ζ = p ^ s) (hcop : p.Coprime (P.cEt - P.cConn).natAbs) :
    P.liftedOrder ζ = conductorOrder P.trace P.norm (p ^ s) := by
  have hv0 : (P.cEt - P.cConn).natAbs.factorization p = 0 := by
    have hndvd : ¬ p ∣ (P.cEt - P.cConn).natAbs :=
      hp.out.coprime_iff_not_dvd.mp hcop
    exact Nat.factorization_eq_zero_of_not_dvd hndvd
  rw [P.liftedOrder_eq_conductorOrder p s ζ hord, hv0, Nat.sub_zero]

end CmCharacterPair

/-- Higher-rank diagonal Serre–Tate coordinate matrix `diag(ζ_1, …, ζ_g)` in `G` (with `1` off the
diagonal). -/
def diagonalCoordMatrix {g : ℕ} {G : Type*} [One G] [DecidableEq (Fin g)] (ζ : Fin g → G) :
    Fin g → Fin g → G :=
  fun i j => if i = j then ζ i else 1

/-- **Higher-Rank Diagonal Quasi-Canonical Lifting Criterion**: for `g ≥ 1`, diagonal CM pairs
`P : Fin g → CmCharacterPair`, and diagonal coordinate matrix `diagonalCoordMatrix ζ`, a tuple of
CM elements `x i ∈ O_{t_{P i}, n_{P i}}` lifts if and only if
`(ζ i) ^ ((x i).im * ((P i).cEt - (P i).cConn)) = 1` for every `i : Fin g`. -/
theorem diagonalCm_mem_liftedEndSubring_iff {g : ℕ} {G : Type*} [CommGroup G]
    (P : Fin g → CmCharacterPair) (ζ : Fin g → G)
    (x : ∀ i : Fin g, QuadraticCmOrder (P i).trace (P i).norm) :
    diagonalEndomorphism (fun i => (P i).connChar (x i)) (fun i => (P i).etaleChar (x i)) ∈
        liftedEndSubring (diagonalCoordMatrix ζ) ↔
      ∀ i : Fin g, (ζ i) ^ ((x i).im * ((P i).cEt - (P i).cConn)) = 1 := by
  rw [diagonalEndomorphism_mem_liftedEndSubring_iff]
  constructor
  · intro h i
    have hii := h i i
    simp only [diagonalCoordMatrix, ↓reduceIte] at hii
    have hexp : (P i).etaleChar (x i) - (P i).connChar (x i) =
        (x i).im * ((P i).cEt - (P i).cConn) := by
      dsimp [CmCharacterPair.etaleChar, CmCharacterPair.connChar]
      ring
    rwa [hexp] at hii
  · intro h i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonalCoordMatrix, ↓reduceIte]
      have hexp : (P i).etaleChar (x i) - (P i).connChar (x i) =
          (x i).im * ((P i).cEt - (P i).cConn) := by
        dsimp [CmCharacterPair.etaleChar, CmCharacterPair.connChar]
        ring
      rw [hexp]
      exact h i
    · simp [diagonalCoordMatrix, hij]

/-! ### Exact Conductor Index and Primitive Quasi-Canonical Class Count -/

/-- Surjective additive homomorphism `a + b τ ↦ (b : ZMod f)` with kernel
`conductorOrder tr nm f`. -/
def conductorResidueAddHom (tr nm : ℤ) (f : ℕ) :
    QuadraticCmOrder tr nm →+ ZMod f where
  toFun x := (x.im : ZMod f)
  map_zero' := Int.cast_zero
  map_add' x y := by
    change ((x.im + y.im : ℤ) : ZMod f) = (x.im : ZMod f) + (y.im : ZMod f)
    push_cast
    rfl

/-- Surjectivity of `conductorResidueAddHom tr nm f`. -/
theorem conductorResidueAddHom_surjective (tr nm : ℤ) (f : ℕ) :
    Function.Surjective (conductorResidueAddHom tr nm f) := by
  intro r
  cases f with
  | zero =>
    exact ⟨⟨0, r⟩, Int.cast_id⟩
  | succ n =>
    refine ⟨⟨0, r.val⟩, ?_⟩
    change ((r.val : ℤ) : ZMod (n + 1)) = r
    simp

/-- The additive kernel of `conductorResidueAddHom tr nm f` equals
`(conductorOrder tr nm f).toAddSubgroup`. -/
theorem ker_conductorResidueAddHom (tr nm : ℤ) (f : ℕ) :
    (conductorResidueAddHom tr nm f).ker = (conductorOrder tr nm f).toAddSubgroup := by
  ext x
  change (x.im : ZMod f) = 0 ↔ (f : ℤ) ∣ x.im
  exact ZMod.intCast_zmod_eq_zero_iff_dvd x.im f

/-- **Conductor Quotient Isomorphism**: `O_{tr, nm} / O_{tr, nm, f} ≃+ ZMod f`. -/
noncomputable def quotientConductorOrderEquivZMod (tr nm : ℤ) (f : ℕ) :
    (QuadraticCmOrder tr nm ⧸ (conductorOrder tr nm f).toAddSubgroup) ≃+ ZMod f :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_conductorResidueAddHom tr nm f).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (conductorResidueAddHom tr nm f)
      (conductorResidueAddHom_surjective tr nm f))

/-- **Exact Conductor Index Formula**: the additive subgroup index `[O_{tr, nm} : O_{tr, nm, f}]`
equals `f` for every `f ∈ ℕ`. -/
theorem index_conductorOrder (tr nm : ℤ) (f : ℕ) :
    (conductorOrder tr nm f).toAddSubgroup.index = f := by
  rw [AddSubgroup.index_eq_card]
  rw [Nat.card_congr (quotientConductorOrderEquivZMod tr nm f).toEquiv]
  exact Nat.card_zmod f

/-- At an ordinary unramified split CM prime (`gcd(p, |cEt - cConn|) = 1`), the lifted order at a
coordinate `ζ` of exact order `p ^ s` has exact index `p ^ s` in `O_{t_P, n_P}`. -/
theorem CmCharacterPair.index_liftedOrder_of_coprime {G : Type*} [CommGroup G]
    (P : CmCharacterPair) (p : ℕ) [Fact p.Prime] (s : ℕ) (ζ : G)
    (hord : orderOf ζ = p ^ s) (hcop : p.Coprime (P.cEt - P.cConn).natAbs) :
    (P.liftedOrder ζ).toAddSubgroup.index = p ^ s := by
  rw [P.liftedOrder_eq_conductorOrder_of_coprime p s ζ hord hcop]
  exact index_conductorOrder P.trace P.norm (p ^ s)

/-- Injectivity of `k ↦ ζ ^ k` on `{0, …, n - 1}` when `orderOf ζ = n`. -/
theorem injOn_pow_range_of_orderOf {G : Type*} [CommGroup G] {ζ : G} {n : ℕ}
    (hord : orderOf ζ = n) : Set.InjOn (fun k : ℕ => ζ ^ k) (Finset.range n) := by
  intro k₁ hk₁ k₂ hk₂ heq
  dsimp at heq
  rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
  · exact (this hk₂ hk₁ heq.symm (Nat.le_of_not_ge hle)).symm
  have hsub : ζ ^ (k₂ - k₁) * ζ ^ k₁ = 1 * ζ ^ k₁ := by
    rw [← pow_add, Nat.sub_add_cancel hle, one_mul, heq]
  have hpow1 : ζ ^ (k₂ - k₁) = 1 := mul_right_cancel hsub
  have hdvd : n ∣ k₂ - k₁ := by
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
  have hlt : k₂ - k₁ < n := Nat.lt_of_le_of_lt (Nat.sub_le k₂ k₁) hk₂
  have hzero : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  omega

/-- Finset of all `n` cyclic powers `{ζ^0, ζ^1, …, ζ^{n-1}}` in `G`. -/
def quasicanonicalSubgroupFinset {G : Type*} [Monoid G] [DecidableEq G]
    (ζ : G) (n : ℕ) : Finset G :=
  (Finset.range n).image (fun k => ζ ^ k)

/-- Finset of primitive level-`n` quasi-canonical coordinates in `{ζ^0, …, ζ^{n-1}}` having exact
multiplicative order `n`. -/
noncomputable def primitiveQuasicanonicalPowers {G : Type*} [Monoid G] [DecidableEq G]
    (ζ : G) (n : ℕ) : Finset G := by
  classical
  exact {x ∈ quasicanonicalSubgroupFinset ζ n | orderOf x = n}

/-- **Primitive Quasi-Canonical Coordinate Count**: for prime `p`, level `s ≥ 1`, and `ζ ∈ G` of
exact order `p ^ s`, the number of primitive level-`s` quasi-canonical coordinates in
`{ζ^k : 0 ≤ k < p^s}` equals Euler's totient `φ(p ^ s) = p ^ (s - 1) * (p - 1)`. -/
theorem card_primitiveQuasicanonicalPowers {G : Type*} [CommGroup G] [DecidableEq G]
    (p : ℕ) [hp : Fact p.Prime] {s : ℕ} (hs : 1 ≤ s) (ζ : G) (hord : orderOf ζ = p ^ s) :
    (primitiveQuasicanonicalPowers ζ (p ^ s)).card = p ^ (s - 1) * (p - 1) := by
  classical
  have h1lt : 1 < p ^ s := one_lt_pow₀ hp.out.one_lt (Nat.ne_of_gt hs)
  have hpos : 0 < p ^ s := Nat.lt_trans Nat.zero_lt_one h1lt
  have hinj : Set.InjOn (fun k : ℕ => ζ ^ k) (Finset.range (p ^ s)) :=
    injOn_pow_range_of_orderOf hord
  have himg : primitiveQuasicanonicalPowers ζ (p ^ s) =
      ({k ∈ Finset.range (p ^ s) | (p ^ s).Coprime k}).image (fun k => ζ ^ k) := by
    ext x
    simp only [primitiveQuasicanonicalPowers, quasicanonicalSubgroupFinset, Finset.mem_filter,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hxk⟩
      refine ⟨k, ⟨hk, ?_⟩, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0
        rw [pow_zero, orderOf_one] at hxk
        exact absurd hxk (Nat.ne_of_lt h1lt)
      · rw [orderOf_pow' ζ hk0, hord] at hxk
        have hgcd_dvd : (p ^ s).gcd k ∣ p ^ s := Nat.gcd_dvd_left (p ^ s) k
        have hmul : (p ^ s / (p ^ s).gcd k) * (p ^ s).gcd k = p ^ s * 1 := by
          rw [Nat.div_mul_cancel hgcd_dvd, mul_one]
        rw [hxk] at hmul
        exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hpos hmul)
    · rintro ⟨k, ⟨hk, hcop⟩, rfl⟩
      refine ⟨⟨k, hk, rfl⟩, ?_⟩
      have hk0 : k ≠ 0 := by
        intro hk0
        subst hk0
        rw [Nat.coprime_zero_right] at hcop
        exact Nat.ne_of_gt h1lt hcop
      rw [orderOf_pow' ζ hk0, hord, hcop.gcd_eq_one, Nat.div_one]
  have hinj_sub : Set.InjOn (fun k : ℕ => ζ ^ k)
      ↑({k ∈ Finset.range (p ^ s) | (p ^ s).Coprime k}) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact hinj ha.1 hb.1 hab
  rw [himg, Finset.card_image_of_injOn hinj_sub]
  rw [← Nat.totient_eq_card_coprime]
  exact Nat.totient_prime_pow hp.out hs

/-- **Telescoping Quasi-Canonical Level Sum**: summing the canonical lift (`r = 0`, count `1`)
together with the primitive quasi-canonical counts `p ^ (r - 1) * (p - 1)` for `1 ≤ r ≤ s` yields
the full `p ^ s`-torsion coordinate cardinality `p ^ s`. -/
theorem sum_quasicanonical_level_counts (p s : ℕ) (hp : 1 ≤ p) :
    1 + ∑ r ∈ Finset.Icc 1 s, p ^ (r - 1) * (p - 1) = p ^ s := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 s), ← add_assoc, ih, Nat.add_sub_cancel]
    calc
      p ^ s + p ^ s * (p - 1) = p ^ s * (1 + (p - 1)) := by ring
      _ = p ^ s * p := by rw [Nat.add_sub_of_le hp]
      _ = p ^ (s + 1) := (pow_succ p s).symm

/-! ### Concrete Quasi-Canonical Ground Instances and Sharpness Counterexamples -/

/-- Concrete ground special-fiber projection homomorphism from type `(2, 2)` to `(1, 1)`. -/
def groundProjectionSpecialHom : SpecialFiberHom 2 2 1 1 :=
  ⟨fun _ j => if j = 0 then 1 else 0, fun _ j => if j = 0 then 1 else 0⟩

/-- Concrete ground special-fiber coordinate-swap homomorphism on type `(2, 2)`. -/
def groundSwapSpecialHom : SpecialFiberHom 2 2 2 2 :=
  ⟨fun i j => if i = j then 0 else 1, fun i j => if i = j then 0 else 1⟩

/-- Ground Producer 1 for `CmCharacterPair`: unramified split CM pair `(-1, 1)` (`Δ = 2`). -/
def cmPairMod25 : CmCharacterPair := ⟨-1, 1, by decide⟩

/-- Ground Producer 2 for `CmCharacterPair`: unramified split CM pair `(0, 2)` (`Δ = 2`). -/
def cmPairMod27 : CmCharacterPair := ⟨0, 2, by decide⟩

/-- Ground Producer 3 for `CmCharacterPair`: `3`-ramified pair `(0, 3)` (`Δ = 3`, `v_3(Δ) = 1`). -/
def cmPairRamifiedMod27 : CmCharacterPair := ⟨0, 3, by decide⟩

/-- Concrete principal unit `ζ = 6 = 1 + 5 ∈ (ZMod 25)ˣ` with inverse `21` (`6 * 21 = 126 ≡ 1`). -/
def unitSixMod25 : (ZMod 25)ˣ := Units.mkOfMulEqOne 6 21 (by decide)

/-- `unitSixMod25` has exact multiplicative order `5` in `(ZMod 25)ˣ`. -/
theorem unitSixMod25_orderOf : orderOf unitSixMod25 = 5 := by
  rw [orderOf_eq_iff (by decide : 0 < 5)]
  have hmem : ∀ m ∈ Finset.Ioo 0 5, unitSixMod25 ^ m ≠ 1 := by decide
  exact ⟨by decide, fun m hm_lt hm_pos => hmem m (Finset.mem_Ioo.mpr ⟨hm_pos, hm_lt⟩)⟩

/-- **Concrete Ground Instance 1 (Level-`1` Quasi-Canonical Lifting mod `25`)**: at
`ζ = 6 ∈ (ZMod 25)ˣ` (matching `lubinTateEllipticDeformationZMod 5 2`) and `cmPairMod25 = (-1, 1)`,
the lifted order is `ℤ + 5 * O_{0, -1}` of exact index `5`, with `4` primitive level-`1`
quasi-canonical coordinates in `⟨ζ⟩`. -/
theorem ground_quasicanonical_mod25 :
    cmPairMod25.liftedOrder unitSixMod25 = conductorOrder 0 (-1) 5 ∧
      (cmPairMod25.liftedOrder unitSixMod25).toAddSubgroup.index = 5 ∧
      (primitiveQuasicanonicalPowers unitSixMod25 5).card = 4 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hord : orderOf unitSixMod25 = 5 ^ 1 := by simpa using unitSixMod25_orderOf
  have hcop : (5 : ℕ).Coprime (cmPairMod25.cEt - cmPairMod25.cConn).natAbs := by decide
  refine ⟨?_, @CmCharacterPair.index_liftedOrder_of_coprime (ZMod 25)ˣ _ cmPairMod25 5 hp5 1
    unitSixMod25 hord hcop, ?_⟩
  · simpa [cmPairMod25, CmCharacterPair.trace, CmCharacterPair.norm] using
      @CmCharacterPair.liftedOrder_eq_conductorOrder_of_coprime (ZMod 25)ˣ _
        cmPairMod25 5 hp5 1 unitSixMod25 hord hcop
  · simpa using @card_primitiveQuasicanonicalPowers (ZMod 25)ˣ _ _ 5 hp5 1 (by decide)
      unitSixMod25 hord

/-- Concrete principal unit `ζ = 4 = 1 + 3 ∈ (ZMod 27)ˣ` with inverse `7` (`4 * 7 = 28 ≡ 1`). -/
def unitFourMod27 : (ZMod 27)ˣ := Units.mkOfMulEqOne 4 7 (by decide)

/-- `unitFourMod27` has exact multiplicative order `9 = 3 ^ 2` in `(ZMod 27)ˣ`. -/
theorem unitFourMod27_orderOf : orderOf unitFourMod27 = 9 := by
  rw [orderOf_eq_iff (by decide : 0 < 9)]
  have hmem : ∀ m ∈ Finset.Ioo 0 9, unitFourMod27 ^ m ≠ 1 := by decide
  exact ⟨by decide, fun m hm_lt hm_pos => hmem m (Finset.mem_Ioo.mpr ⟨hm_pos, hm_lt⟩)⟩

/-- **Concrete Ground Instance 2 (Level-`2` Quasi-Canonical Lifting mod `27`)**: at
`ζ = 4 ∈ (ZMod 27)ˣ` of order `9 = 3 ^ 2` and `cmPairMod27 = (0, 2)`, the lifted order is
`ℤ + 9 * O_{2, 0}` of exact index `9`, with `φ(9) = 6` primitive level-`2` quasi-canonical
coordinates in `⟨ζ⟩`. -/
theorem ground_quasicanonical_mod27 :
    cmPairMod27.liftedOrder unitFourMod27 = conductorOrder 2 0 9 ∧
      (cmPairMod27.liftedOrder unitFourMod27).toAddSubgroup.index = 9 ∧
      (primitiveQuasicanonicalPowers unitFourMod27 9).card = 6 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hord : orderOf unitFourMod27 = 3 ^ 2 := unitFourMod27_orderOf
  have hcop : (3 : ℕ).Coprime (cmPairMod27.cEt - cmPairMod27.cConn).natAbs := by decide
  refine ⟨?_, @CmCharacterPair.index_liftedOrder_of_coprime (ZMod 27)ˣ _ cmPairMod27 3 hp3 2
    unitFourMod27 hord hcop, ?_⟩
  · simpa [cmPairMod27, CmCharacterPair.trace, CmCharacterPair.norm] using
      @CmCharacterPair.liftedOrder_eq_conductorOrder_of_coprime (ZMod 27)ˣ _
        cmPairMod27 3 hp3 2 unitFourMod27 hord hcop
  · simpa using @card_primitiveQuasicanonicalPowers (ZMod 27)ˣ _ _ 3 hp3 2 (by decide)
      unitFourMod27 hord

/-- **Sharpness Counterexample 1 (Non-Torsion Serre–Tate Coordinate Admits Only `ℤ`)**: at the
infinite-order generator `q = Multiplicative.ofAdd 1 ∈ Multiplicative ℤ`, for every split CM
character pair `P`, `P.liftedOrder q = conductorOrder P.trace P.norm 0` (`x` lifts iff `x.im = 0`),
so NO non-scalar CM endomorphism lifts. -/
theorem nontorsion_liftedOrder_eq_scalars (P : CmCharacterPair) :
    P.liftedOrder (Multiplicative.ofAdd (1 : ℤ)) = conductorOrder P.trace P.norm 0 ∧
      QuadraticCmOrder.gen P.trace P.norm ∉
        P.liftedOrder (Multiplicative.ofAdd (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · ext x
    rw [P.mem_liftedOrder_iff]
    have hcond : x ∈ conductorOrder P.trace P.norm 0 ↔ ((0 : ℕ) : ℤ) ∣ x.im := Iff.rfl
    rw [hcond, Nat.cast_zero, zero_dvd_iff]
    change Multiplicative.ofAdd ((x.im * (P.cEt - P.cConn)) • (1 : ℤ)) = 1 ↔ x.im = 0
    rw [smul_eq_mul, mul_one]
    refine Iff.trans ⟨fun h => congrArg Multiplicative.toAdd h,
      fun h => congrArg Multiplicative.ofAdd h⟩ ?_
    exact mul_eq_zero_iff_right P.charDiff_ne_zero
  · rw [P.mem_liftedOrder_iff]
    intro hgen
    have hto := congrArg Multiplicative.toAdd hgen
    have hval : (QuadraticCmOrder.gen P.trace P.norm).im * (P.cEt - P.cConn) = 0 := by
      simpa [QuadraticCmOrder.gen] using hto
    simp only [QuadraticCmOrder.gen, one_mul] at hval
    exact P.charDiff_ne_zero hval

/-- **Sharpness Counterexample 2 (Ramified Character-Difference Valuation Shift)**: at
`ζ = unitFourMod27` (`orderOf ζ = 3 ^ 2 = 9`) and `cmPairRamifiedMod27 = (0, 3)` (`v_3(Δ) = 1 > 0`),
the lifted order is `conductorOrder 3 0 3 = ℤ + 3 * O_{3, 0}` and strictly contains the naive
conductor-`9` order (`3 τ ∈ O_P(ζ) \ (ℤ + 9 * O_{3, 0})`), proving sharpness of the exponent
`s - v_p(|Δ_P|)` in `CmCharacterPair.liftedOrder_eq_conductorOrder`. -/
theorem ramified_difference_strict_superorder :
    cmPairRamifiedMod27.liftedOrder unitFourMod27 = conductorOrder 3 0 3 ∧
      (⟨0, 3⟩ : QuadraticCmOrder cmPairRamifiedMod27.trace cmPairRamifiedMod27.norm) ∈
        cmPairRamifiedMod27.liftedOrder unitFourMod27 ∧
      (⟨0, 3⟩ : QuadraticCmOrder cmPairRamifiedMod27.trace cmPairRamifiedMod27.norm) ∉
        conductorOrder cmPairRamifiedMod27.trace cmPairRamifiedMod27.norm 9 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hord : orderOf unitFourMod27 = 3 ^ 2 := unitFourMod27_orderOf
  have heq := @CmCharacterPair.liftedOrder_eq_conductorOrder (ZMod 27)ˣ _
    cmPairRamifiedMod27 3 hp3 2 unitFourMod27 hord
  have hval : (cmPairRamifiedMod27.cEt - cmPairRamifiedMod27.cConn).natAbs.factorization 3 = 1 := by
    have h3 : (cmPairRamifiedMod27.cEt - cmPairRamifiedMod27.cConn).natAbs = 3 := by decide
    rw [h3]
    exact hp3.out.factorization_self
  rw [hval] at heq
  refine ⟨?_, ?_, ?_⟩
  · simpa [cmPairRamifiedMod27, CmCharacterPair.trace, CmCharacterPair.norm] using heq
  · rw [heq]
    change ((3 : ℕ) : ℤ) ∣ (3 : ℤ)
    decide
  · change ¬ (((9 : ℕ) : ℤ) ∣ (3 : ℤ))
    decide

end AlgebraicGeometry.AbelianVarieties
