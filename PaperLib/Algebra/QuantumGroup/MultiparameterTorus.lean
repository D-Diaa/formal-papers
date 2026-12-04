module

public import PaperLib.Algebra.OreExtension.SkewLaurent
public import PaperLib.Algebra.QuantumGroup.MultiparameterAffine
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Multiparameter Quantum Tori $\mathcal{O}_{\mathbf{q}}((k^\times)^n)$

This module defines multiparameter quantum tori $\mathcal{O}_{\mathbf{q}}((k^\times)^n)$
(`QuantumGroup.QuantumTorus`) over any commutative ring `k` via twisted group algebras of
$\mathbb{Z}^n$, identifies them recursively with iterated skew-Laurent polynomial rings,
establishes the isomorphism $Q(\mathcal{O}_{\mathbf{q}}(k^n)) \simeq
Q(\mathcal{O}_{\mathbf{q}}((k^\times)^n))$, proves Brown--Goodearl Proposition II.3.8 on
central elements in two-sided ideals and $Z(Q(T)) = Q(Z(T))$, and constructs the rank-$(n-1)$
skew-Laurent splitting when `q` contains a non-root-of-unity entry.
-/

public section

noncomputable section

open scoped BigOperators nonZeroDivisors TensorProduct

universe u

namespace QuantumGroup

section FactorSet

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Biadditive lower-triangular pairing $\beta_{\mathbf{q}}(a, b) =
\prod_{j < i} q_{ij}^{a_i b_j}$ defining the factor set of the multiparameter quantum torus
$\mathcal{O}_{\mathbf{q}}((k^\times)^n)$. -/
def torusBilin (q : Matrix (Fin n) (Fin n) kˣ) (a b : Fin n → ℤ) : kˣ :=
  ∏ i : Fin n, ∏ j : Fin n, if j < i then q i j ^ (a i * b j) else 1

@[simp]
lemma torusBilin_zero_left (q : Matrix (Fin n) (Fin n) kˣ) (b : Fin n → ℤ) :
    torusBilin q 0 b = 1 := by simp [torusBilin]

@[simp]
lemma torusBilin_zero_right (q : Matrix (Fin n) (Fin n) kˣ) (a : Fin n → ℤ) :
    torusBilin q a 0 = 1 := by simp [torusBilin]

lemma torusBilin_add_left (q : Matrix (Fin n) (Fin n) kˣ) (a₁ a₂ b : Fin n → ℤ) :
    torusBilin q (a₁ + a₂) b = torusBilin q a₁ b * torusBilin q a₂ b := by
  simp only [torusBilin, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j < i <;> simp [hji, add_mul, zpow_add]

lemma torusBilin_add_right (q : Matrix (Fin n) (Fin n) kˣ) (a b₁ b₂ : Fin n → ℤ) :
    torusBilin q a (b₁ + b₂) = torusBilin q a b₁ * torusBilin q a b₂ := by
  simp only [torusBilin, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j < i <;> simp [hji, mul_add, zpow_add]

lemma torusBilin_neg_left (q : Matrix (Fin n) (Fin n) kˣ) (a b : Fin n → ℤ) :
    torusBilin q (-a) b = (torusBilin q a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← torusBilin_add_left, neg_add_cancel, torusBilin_zero_left]

lemma torusBilin_neg_right (q : Matrix (Fin n) (Fin n) kˣ) (a b : Fin n → ℤ) :
    torusBilin q a (-b) = (torusBilin q a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← torusBilin_add_right, neg_add_cancel, torusBilin_zero_right]

/-- Normalized `2`-cocycle factor set on `Multiplicative (Fin n → ℤ)` induced by
`QuantumGroup.torusBilin`. -/
def torusFactorSet (q : Matrix (Fin n) (Fin n) kˣ) :
    Multiplicative (Fin n → ℤ) → Multiplicative (Fin n → ℤ) → kˣ :=
  fun g h ↦ torusBilin q (Multiplicative.toAdd g) (Multiplicative.toAdd h)

instance instIsFactorSetTorusFactorSet (q : Matrix (Fin n) (Fin n) kˣ) :
    TauCeti.IsFactorSet (torusFactorSet q) where
  cocycle g h j := by
    simp only [torusFactorSet, toAdd_mul]; rw [torusBilin_add_left, torusBilin_add_right]; ac_rfl
  one_left g := by simp [torusFactorSet]

end FactorSet

/-- The **multiparameter quantum torus** $\mathcal{O}_{\mathbf{q}}((k^\times)^n)$ over a
commutative ring `k`, defined as the twisted group algebra of `Multiplicative (Fin n → ℤ)` with
factor set `QuantumGroup.torusFactorSet q`. -/
abbrev QuantumTorus (k : Type u) [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) : Type u :=
  TauCeti.twistedMonoidAlgebra k (Multiplicative (Fin n → ℤ)) (torusFactorSet q)

namespace QuantumTorus

section BasicAndGenerators

variable {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}

/-- Standard Laurent monomial $x^\gamma$ in `QuantumTorus k q` for $\gamma \in \mathbb{Z}^n$. -/
def ofVec (v : Fin n → ℤ) : QuantumTorus k q :=
  TauCeti.TwistedMonoidAlgebra.of (Multiplicative.ofAdd v)

@[simp]
lemma ofVec_zero : (ofVec (0 : Fin n → ℤ) : QuantumTorus k q) = 1 := by simp [ofVec]

lemma ofVec_mul_ofVec (u v : Fin n → ℤ) :
    (ofVec u : QuantumTorus k q) * ofVec v = (torusBilin q u v : k) • ofVec (u + v) := by
  simp only [ofVec, TauCeti.TwistedMonoidAlgebra.of_mul_of]; rfl

lemma isUnit_ofVec (v : Fin n → ℤ) : IsUnit (ofVec v : QuantumTorus k q) :=
  TauCeti.TwistedMonoidAlgebra.isUnit_of (Multiplicative.ofAdd v)

/-- The canonical unit `ofVecUnit v : (QuantumTorus k q)ˣ` lifting `ofVec v`. -/
def ofVecUnit (v : Fin n → ℤ) : (QuantumTorus k q)ˣ := (isUnit_ofVec v).unit

@[simp]
lemma coe_ofVecUnit (v : Fin n → ℤ) :
    ((ofVecUnit v : (QuantumTorus k q)ˣ) : QuantumTorus k q) = ofVec v := by
  rw [ofVecUnit]; exact (isUnit_ofVec v).unit_spec

lemma conj_ofVec (g v : Fin n → ℤ) :
    ((ofVecUnit g : (QuantumTorus k q)ˣ) : QuantumTorus k q) * ofVec v *
        (((ofVecUnit g : (QuantumTorus k q)ˣ)⁻¹ : (QuantumTorus k q)ˣ) : QuantumTorus k q) =
      ((torusBilin q g v * (torusBilin q v g)⁻¹ : kˣ) : k) • ofVec v := by
  have hcomm : ((ofVecUnit g : (QuantumTorus k q)ˣ) : QuantumTorus k q) * ofVec v =
      ((torusBilin q g v * (torusBilin q v g)⁻¹ : kˣ) : k) •
        (ofVec v * ((ofVecUnit g : (QuantumTorus k q)ˣ) : QuantumTorus k q)) := by
    simp only [coe_ofVecUnit, ofVec_mul_ofVec, add_comm v g, smul_smul, ← Units.val_mul,
      mul_assoc, inv_mul_cancel, mul_one]
  rw [hcomm, smul_mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- The `i`-th canonical Laurent generator $x_i$ of `QuantumTorus k q`. -/
def gen (i : Fin n) : QuantumTorus k q := ofVec (Pi.single i 1)

/-- The `i`-th canonical Laurent generator as a unit in `(QuantumTorus k q)ˣ`. -/
def genUnit (i : Fin n) : (QuantumTorus k q)ˣ := ofVecUnit (Pi.single i 1)

@[simp]
lemma coe_genUnit (i : Fin n) :
    ((genUnit i : (QuantumTorus k q)ˣ) : QuantumTorus k q) = gen i := by
  rw [genUnit, gen, coe_ofVecUnit]

lemma torusBilin_single_single (q : Matrix (Fin n) (Fin n) kˣ) (i j : Fin n) (a b : ℤ) :
    torusBilin q (Pi.single i a) (Pi.single j b) = if j < i then q i j ^ (a * b) else 1 := by
  simp only [torusBilin]
  rw [Finset.prod_eq_single i (fun r _ hr ↦ by simp [Pi.single_apply, hr]) (by simp)]
  rw [Finset.prod_eq_single j (fun c _ hc ↦ by simp [hc]) (by simp)]
  simp only [Pi.single_eq_same]

theorem gen_mul_gen_lt {i j : Fin n} (hji : j < i) :
    (gen i : QuantumTorus k q) * gen j = (q i j : k) • (gen j * gen i) := by
  simp only [gen, ofVec_mul_ofVec, torusBilin_single_single, hji, not_lt.mpr hji.le,
    ↓reduceIte, mul_one, zpow_one, Units.val_one, one_smul]
  rw [add_comm]

theorem gen_mul_gen (hq : IsSkewParamMatrix q) (i j : Fin n) :
    (gen i : QuantumTorus k q) * gen j = (q i j : k) • (gen j * gen i) := by
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact gen_mul_gen_lt hji
  · rw [hq.diag, Units.val_one, one_smul]
  · have h := congrArg (fun z : QuantumTorus k q ↦ (q i j : k) • z) (gen_mul_gen_lt hij)
    rw [smul_smul, ← Units.val_mul, hq.mul_symm i j, Units.val_one, one_smul] at h
    exact h.symm

/-- Canonical `k`-basis of `QuantumTorus k q` indexed by `Fin n → ℤ`. -/
def basisVec : Module.Basis (Fin n → ℤ) k (QuantumTorus k q) :=
  (TauCeti.TwistedMonoidAlgebra.basis k (Multiplicative (Fin n → ℤ)) (torusFactorSet q)).reindex
    Multiplicative.toAdd

@[simp]
lemma basisVec_apply (v : Fin n → ℤ) : (basisVec (k := k) (q := q)) v = ofVec v := by
  simp [basisVec, ofVec]

/-- Coefficient of $x^v$ in `t : QuantumTorus k q`. -/
def coeff (t : QuantumTorus k q) (v : Fin n → ℤ) : k :=
  (basisVec (k := k) (q := q)).repr t v

/-- Finite support `{v : Fin n → ℤ | t.coeff v ≠ 0}` of `t : QuantumTorus k q`. -/
def support (t : QuantumTorus k q) : Finset (Fin n → ℤ) :=
  ((basisVec (k := k) (q := q)).repr t).support

@[simp]
lemma mem_support_iff {t : QuantumTorus k q} {v : Fin n → ℤ} :
    v ∈ t.support ↔ t.coeff v ≠ 0 := Finsupp.mem_support_iff

@[simp]
lemma support_zero : (0 : QuantumTorus k q).support = ∅ := by simp [support]

@[simp]
lemma support_eq_empty_iff {t : QuantumTorus k q} : t.support = ∅ ↔ t = 0 := by
  simp [support, Finsupp.support_eq_empty]

lemma support_nonempty_iff {t : QuantumTorus k q} : t.support.Nonempty ↔ t ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty_iff]

@[simp]
lemma coeff_zero (v : Fin n → ℤ) : (0 : QuantumTorus k q).coeff v = 0 := by simp [coeff]

@[simp]
lemma coeff_add (s t : QuantumTorus k q) (v : Fin n → ℤ) :
    (s + t).coeff v = s.coeff v + t.coeff v := by simp [coeff]

@[simp]
lemma coeff_sub (s t : QuantumTorus k q) (v : Fin n → ℤ) :
    (s - t).coeff v = s.coeff v - t.coeff v := by simp [coeff]

@[simp]
lemma coeff_smul (c : k) (t : QuantumTorus k q) (v : Fin n → ℤ) :
    (c • t).coeff v = c * t.coeff v := by simp [coeff]

@[simp]
lemma coeff_ofVec (u v : Fin n → ℤ) :
    (ofVec u : QuantumTorus k q).coeff v = if u = v then 1 else 0 := by
  rw [coeff, ← basisVec_apply (k := k) (q := q) u, Module.Basis.repr_self, Finsupp.single_apply]

lemma sum_support_ofVec (t : QuantumTorus k q) :
    ∑ v ∈ t.support, t.coeff v • ofVec v = t := by
  have h := (basisVec (k := k) (q := q)).linearCombination_repr t
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  simpa [support, coeff, basisVec_apply] using h

private lemma induction_ofVec {P : QuantumTorus k q → Prop} (h0 : P 0)
    (hof : ∀ v : Fin n → ℤ, P (ofVec v)) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : k) x, P x → P (c • x)) (t : QuantumTorus k q) : P t := by
  rw [← sum_support_ofVec t]
  exact Finset.sum_induction _ _ hadd h0 fun v _ ↦ hsmul _ _ (hof v)

@[ext]
theorem ext_coeff {s t : QuantumTorus k q} (h : ∀ v : Fin n → ℤ, s.coeff v = t.coeff v) :
    s = t :=
  (basisVec (k := k) (q := q)).repr.injective (Finsupp.ext h)

@[ext]
theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A]
    {f g : QuantumTorus k q →ₐ[k] A} (h : ∀ v : Fin n → ℤ, f (ofVec v) = g (ofVec v)) :
    f = g := by
  refine TauCeti.TwistedMonoidAlgebra.algHom_ext fun x ↦ ?_
  simpa [ofVec] using h (Multiplicative.toAdd x)

/-- Universal property of `QuantumTorus k q` from an exponent-indexed projective family. -/
def liftVec {A : Type*} [Semiring A] [Algebra k A] (u : (Fin n → ℤ) → A)
    (hu0 : u 0 = 1)
    (hu : ∀ v₁ v₂ : Fin n → ℤ, u v₁ * u v₂ = (torusBilin q v₁ v₂ : k) • u (v₁ + v₂)) :
    QuantumTorus k q →ₐ[k] A :=
  TauCeti.TwistedMonoidAlgebra.lift (fun g ↦ u (Multiplicative.toAdd g)) hu0
    fun g h ↦ hu (Multiplicative.toAdd g) (Multiplicative.toAdd h)

@[simp]
theorem liftVec_ofVec {A : Type*} [Semiring A] [Algebra k A] (u : (Fin n → ℤ) → A)
    (hu0 : u 0 = 1)
    (hu : ∀ v₁ v₂ : Fin n → ℤ, u v₁ * u v₂ = (torusBilin q v₁ v₂ : k) • u (v₁ + v₂))
    (v : Fin n → ℤ) : liftVec (k := k) (q := q) u hu0 hu (ofVec v) = u v := by
  simpa [liftVec, ofVec] using
    TauCeti.TwistedMonoidAlgebra.lift_of (α := torusFactorSet q)
      (fun g ↦ u (Multiplicative.toAdd g)) hu0 (fun g h ↦ hu _ _) (Multiplicative.ofAdd v)

private lemma genUnit_zpow (i : Fin n) (z : ℤ) :
    ((genUnit i ^ z : (QuantumTorus k q)ˣ) : QuantumTorus k q) = ofVec (Pi.single i z) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih, coe_genUnit, gen, ofVec_mul_ofVec,
      torusBilin_single_single, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl i)),
      Units.val_one, one_smul, ← Pi.single_add]
  | pred m ih =>
    have h1 : (ofVec (Pi.single i (-1 : ℤ)) : QuantumTorus k q) * gen i = 1 := by
      rw [gen, ofVec_mul_ofVec, torusBilin_single_single,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl i)), Units.val_one, one_smul,
        ← Pi.single_add, neg_add_cancel, Pi.single_zero, ofVec_zero]
    have hinv : (((genUnit i : (QuantumTorus k q)ˣ)⁻¹ : (QuantumTorus k q)ˣ) :
        QuantumTorus k q) = ofVec (Pi.single i (-1 : ℤ)) := by
      have hR : (gen i : QuantumTorus k q) * (((genUnit i : (QuantumTorus k q)ˣ)⁻¹ :
          (QuantumTorus k q)ˣ) : QuantumTorus k q) = 1 := by
        rw [← coe_genUnit (k := k) (q := q) i, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [← mul_one (ofVec (Pi.single i (-1 : ℤ)) : QuantumTorus k q), ← hR, ← mul_assoc, h1,
        one_mul]
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, hinv, ofVec_mul_ofVec,
      torusBilin_single_single, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl i)),
      Units.val_one, one_smul, ← Pi.single_add]

private lemma torusBilin_single_sum_gt (q : Matrix (Fin n) (Fin n) kˣ) (a : Fin n)
    (t : List (Fin n)) (ht : ∀ j ∈ t, a < j) (v : Fin n → ℤ) :
    torusBilin q (Pi.single a (v a)) (∑ j ∈ t.toFinset, Pi.single j (v j)) = 1 := by
  simp only [torusBilin]
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
  by_cases hji : j < i
  · simp only [hji, ↓reduceIte]
    by_cases hia : i = a
    · subst hia
      have hj0 : (∑ c ∈ t.toFinset, Pi.single c (v c)) j = 0 := by
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hca : i < c := ht c (List.mem_toFinset.mp hc)
        simp only [Pi.single_apply, ite_eq_right_iff]
        intro hjc
        exact absurd (hjc ▸ lt_trans hji hca) (lt_irrefl _)
      rw [hj0, mul_zero, zpow_zero]
    · simp [Pi.single_apply, hia]
  · simp [hji]

private lemma orderedMonom_list_eq_ofVec :
    ∀ (L : List (Fin n)) (_ : L.Pairwise (· < ·)) (v : Fin n → ℤ),
      L.foldr (fun i acc ↦
          ((genUnit i ^ v i : (QuantumTorus k q)ˣ) : QuantumTorus k q) * acc) 1 =
        ofVec (∑ i ∈ L.toFinset, Pi.single i (v i))
  | [], _, _ => by simp
  | a :: t, hL, v => by
    simp only [List.pairwise_cons] at hL
    simp only [List.foldr_cons]
    rw [orderedMonom_list_eq_ofVec t hL.2 v, genUnit_zpow, ofVec_mul_ofVec,
      torusBilin_single_sum_gt q a t hL.1 v, Units.val_one, one_smul]
    have ha : a ∉ t.toFinset := fun h ↦ (lt_irrefl a) (hL.1 a (List.mem_toFinset.mp h))
    rw [List.toFinset_cons, Finset.sum_insert ha]

theorem orderedMonom_eq_ofVec (v : Fin n → ℤ) :
    (List.finRange n).foldr
        (fun i acc ↦ ((genUnit i ^ v i : (QuantumTorus k q)ˣ) : QuantumTorus k q) * acc) 1 =
      ofVec v := by
  rw [orderedMonom_list_eq_ofVec (List.finRange n) (List.pairwise_lt_finRange n) v]
  congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Diagonal scaling `k`-algebra automorphism of `QuantumTorus k q` scaling `ofVec v` by
`∏ i, c i ^ v i`. -/
def scaleAlgEquiv (c : Fin n → kˣ) : QuantumTorus k q ≃ₐ[k] QuantumTorus k q :=
  let φ (d : Fin n → kˣ) : QuantumTorus k q →ₐ[k] QuantumTorus k q :=
    liftVec (fun v ↦ ((∏ i : Fin n, d i ^ v i : kˣ) : k) • ofVec v) (by simp) fun v₁ v₂ ↦ by
      simp only [smul_mul_assoc, mul_smul_comm, ofVec_mul_ofVec, smul_smul, ← Units.val_mul,
        Pi.add_apply]
      congr 2
      calc (∏ i, d i ^ v₂ i) * ((∏ i, d i ^ v₁ i) * torusBilin q v₁ v₂)
          = torusBilin q v₁ v₂ * ((∏ i, d i ^ v₁ i) * ∏ i, d i ^ v₂ i) := by ac_rfl
        _ = torusBilin q v₁ v₂ * ∏ i, d i ^ (v₁ i + v₂ i) := by
            rw [← Finset.prod_mul_distrib]
            exact congrArg (torusBilin q v₁ v₂ * ·)
              (Finset.prod_congr rfl fun i _ ↦ (zpow_add _ _ _).symm)
  AlgEquiv.ofAlgHom (φ c) (φ c⁻¹)
    (algHom_ext fun v ↦ by
      simp only [φ, AlgHom.coe_comp, Function.comp_apply, liftVec_ofVec, map_smul, smul_smul,
        ← Units.val_mul, Pi.inv_apply, AlgHom.id_apply, ← Finset.prod_mul_distrib]
      rw [Finset.prod_eq_one fun i _ ↦ by rw [inv_zpow, inv_mul_cancel], Units.val_one, one_smul])
    (algHom_ext fun v ↦ by
      simp only [φ, AlgHom.coe_comp, Function.comp_apply, liftVec_ofVec, map_smul, smul_smul,
        ← Units.val_mul, Pi.inv_apply, AlgHom.id_apply, ← Finset.prod_mul_distrib]
      rw [Finset.prod_eq_one fun i _ ↦ by rw [inv_zpow, mul_inv_cancel], Units.val_one, one_smul])

@[simp]
lemma scaleAlgEquiv_ofVec (c : Fin n → kˣ) (v : Fin n → ℤ) :
    (scaleAlgEquiv c (ofVec v : QuantumTorus k q)) =
      ((∏ i : Fin n, c i ^ v i : kˣ) : k) • ofVec v := by
  dsimp [scaleAlgEquiv]; exact liftVec_ofVec _ _ _ v

end BasicAndGenerators

section SkewLaurentTowerAndGoldie

/-- Base `0`-dimensional quantum torus is isomorphic to `k`. -/
def zeroAlgEquiv (k : Type u) [CommRing k] (q : Matrix (Fin 0) (Fin 0) kˣ) :
    QuantumTorus k q ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom
    (liftVec (fun _ ↦ (1 : k)) rfl fun _ _ ↦ by
      have h1 : ∀ a b : Fin 0 → ℤ, torusBilin q a b = 1 := fun _ _ ↦ by simp [torusBilin]
      simp [h1])
    (Algebra.ofId k _) (by ext)
    (QuantumTorus.algHom_ext fun v ↦ by rw [Subsingleton.elim v 0, ofVec_zero, map_one, map_one])

private lemma torusBilin_snoc_zero_single_last {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) (v : Fin n → ℤ) (m : ℤ) :
    torusBilin q (@Fin.snoc n (fun _ ↦ ℤ) v 0) (Pi.single (Fin.last n) m) = 1 := by
  simp only [torusBilin]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, zero_mul, zpow_zero, ite_self, Finset.prod_const_one, mul_one]
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
  by_cases hj : j = Fin.last n
  · subst hj; simp [not_lt_of_gt (Fin.castSucc_lt_last i)]
  · simp [hj]

private def stepSkewLaurentBase {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) :
    QuantumTorus k (qInit q) →ₐ[k] QuantumTorus k q :=
  let fSnoc : (Fin n → ℤ) → ℤ → (Fin (n + 1) → ℤ) := @Fin.snoc n (fun _ ↦ ℤ)
  have hsnoc : ∀ u v : Fin n → ℤ,
      torusBilin q (fSnoc u 0) (fSnoc v 0) = torusBilin (qInit q) u v := fun u v ↦ by
    simp only [fSnoc, torusBilin, Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
      mul_zero, zero_mul, zpow_zero, ite_self, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Fin.castSucc_lt_castSucc_iff]; rfl
  liftVec (fun v ↦ (ofVec (fSnoc v 0) : QuantumTorus k q))
    (by have h0 : fSnoc 0 0 = 0 := by ext i; induction i using Fin.lastCases <;> simp [fSnoc]
        rw [h0, ofVec_zero])
    (fun u v ↦ by
      have hadd : fSnoc (u + v) 0 = fSnoc u 0 + fSnoc v 0 := by
        ext i; induction i using Fin.lastCases <;> simp [fSnoc]
      rw [ofVec_mul_ofVec, hsnoc u v, hadd])

private lemma stepSkewLaurentBase_ofVec {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) (v : Fin n → ℤ) :
    stepSkewLaurentBase q (ofVec v) = ofVec (@Fin.snoc n (fun _ ↦ ℤ) v 0) :=
  liftVec_ofVec _ _ _ v

private lemma stepSkewLaurentBase_comm {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) (a : QuantumTorus k (qInit q)) :
    ((genUnit (k := k) (q := q) (Fin.last n) : (QuantumTorus k q)ˣ) : QuantumTorus k q) *
        stepSkewLaurentBase q a =
      stepSkewLaurentBase q (scaleAlgEquiv (k := k) (q := qInit q) (qLast q) a) *
        ((genUnit (k := k) (q := q) (Fin.last n) : (QuantumTorus k q)ˣ) :
          QuantumTorus k q) := by
  let fSnoc : (Fin n → ℤ) → ℤ → (Fin (n + 1) → ℤ) := @Fin.snoc n (fun _ ↦ ℤ)
  revert a
  refine induction_ofVec (by simp) (fun v ↦ ?_)
    (fun x y hx hy ↦ by simp only [map_add, mul_add, add_mul, hx, hy])
    (fun c x hx ↦ by simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx])
  have hyU_v : ((genUnit (k := k) (q := q) (Fin.last n) : (QuantumTorus k q)ˣ) :
      QuantumTorus k q) = ofVec (Pi.single (Fin.last n) 1) := by simp [coe_genUnit, gen]
  simp only [scaleAlgEquiv_ofVec, map_smul, stepSkewLaurentBase_ofVec, hyU_v]
  have hmul1 : (ofVec (Pi.single (Fin.last n) 1) : QuantumTorus k q) * ofVec (fSnoc v 0) =
      ((∏ j : Fin n, qLast q j ^ v j : kˣ) : k) • ofVec (fSnoc v 1) := by
    rw [ofVec_mul_ofVec]
    have hadd : Pi.single (Fin.last n) (1 : ℤ) + fSnoc v 0 = fSnoc v 1 := by
      ext i; induction i using Fin.lastCases <;> simp [fSnoc]
    have hbil : torusBilin q (Pi.single (Fin.last n) 1) (fSnoc v 0) =
        ∏ j : Fin n, qLast q j ^ v j := by
      simp only [torusBilin]
      rw [Finset.prod_eq_single (Fin.last n) (fun i _ hi ↦ Finset.prod_eq_one fun j _ ↦ by
        split_ifs with hji <;> simp_all) (by simp), Fin.prod_univ_castSucc]
      simp [fSnoc, Fin.castSucc_lt_last]; rfl
    rw [hadd, hbil]
  have hmul2 : (ofVec (fSnoc v 0) : QuantumTorus k q) * ofVec (Pi.single (Fin.last n) 1) =
      ofVec (fSnoc v 1) := by
    rw [ofVec_mul_ofVec]
    have hadd : fSnoc v 0 + Pi.single (Fin.last n) (1 : ℤ) = fSnoc v 1 := by
      ext i; induction i using Fin.lastCases <;> simp [fSnoc]
    rw [hadd, torusBilin_snoc_zero_single_last q v 1, Units.val_one, one_smul]
  rw [hmul1, smul_mul_assoc, hmul2]

private def stepSkewLaurentFwd {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) :
    OreExtension.SkewLaurent (scaleAlgEquiv (k := k) (q := qInit q) (qLast q)) →ₐ[k]
      QuantumTorus k q :=
  OreExtension.SkewLaurent.liftAlgHom (stepSkewLaurentBase q) (genUnit (Fin.last n))
    (stepSkewLaurentBase_comm q)

private lemma stepSkewLaurentFwd_y {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) :
    stepSkewLaurentFwd q OreExtension.SkewLaurent.y = gen (Fin.last n) :=
  (OreExtension.SkewLaurent.liftAlgHom_y (stepSkewLaurentBase q) (genUnit (Fin.last n))
    (stepSkewLaurentBase_comm q)).trans (coe_genUnit _)

private lemma stepSkewLaurentFwd_C_ofVec {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) (v : Fin n → ℤ) :
    stepSkewLaurentFwd q (OreExtension.SkewLaurent.C (ofVec (k := k) (q := qInit q) v)) =
      ofVec (@Fin.snoc n (fun _ ↦ ℤ) v 0) :=
  (OreExtension.SkewLaurent.liftAlgHom_C (stepSkewLaurentBase q) (genUnit (Fin.last n))
    (stepSkewLaurentBase_comm q) (ofVec v)).trans (stepSkewLaurentBase_ofVec q v)

private lemma stepSkewLaurentFwd_bijective {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) :
    Function.Bijective (stepSkewLaurentFwd q) := by
  let eτ := scaleAlgEquiv (k := k) (q := qInit q) (qLast q)
  let fSnoc : (Fin n → ℤ) → ℤ → (Fin (n + 1) → ℤ) := @Fin.snoc n (fun _ ↦ ℤ)
  have hfwd_basis : ∀ (v : Fin n → ℤ) (m : ℤ),
      stepSkewLaurentFwd q (OreExtension.SkewLaurent.C (ofVec (k := k) (q := qInit q) v) *
          ((OreExtension.SkewLaurent.yUnit (eτ := eτ) ^ m :
            (OreExtension.SkewLaurent eτ)ˣ) : OreExtension.SkewLaurent eτ)) =
        ofVec (fSnoc v m) := by
    intro v m
    have hy_zpow : ((genUnit (k := k) (q := q) (Fin.last n) ^ m : (QuantumTorus k q)ˣ) :
        QuantumTorus k q) = ofVec (Pi.single (Fin.last n) m) := genUnit_zpow (Fin.last n) m
    have hu1 : Units.map (stepSkewLaurentFwd q).toMonoidHom
        (OreExtension.SkewLaurent.yUnit (eτ := eτ)) = genUnit (Fin.last n) :=
      Units.ext (stepSkewLaurentFwd_y q)
    have hyU : stepSkewLaurentFwd q ((OreExtension.SkewLaurent.yUnit (eτ := eτ) ^ m :
        (OreExtension.SkewLaurent eτ)ˣ) : OreExtension.SkewLaurent eτ) =
        ((genUnit (k := k) (q := q) (Fin.last n) ^ m : (QuantumTorus k q)ˣ) :
          QuantumTorus k q) := by
      change ((Units.map (stepSkewLaurentFwd q).toMonoidHom
        (OreExtension.SkewLaurent.yUnit (eτ := eτ) ^ m) : (QuantumTorus k q)ˣ) :
        QuantumTorus k q) = _
      rw [map_zpow, hu1]
    rw [map_mul, stepSkewLaurentFwd_C_ofVec q v, hyU, hy_zpow, ofVec_mul_ofVec]
    have hadd : fSnoc v 0 + Pi.single (Fin.last n) m = fSnoc v m := by
      ext i; induction i using Fin.lastCases <;> simp [fSnoc]
    rw [hadd, torusBilin_snoc_zero_single_last q v m, Units.val_one, one_smul]
  refine ⟨?_, ?_⟩
  · let bwdLin : QuantumTorus k q →ₗ[k] OreExtension.SkewLaurent eτ :=
      (basisVec (k := k) (q := q)).constr k fun w ↦
        OreExtension.SkewLaurent.C (ofVec (k := k) (q := qInit q) (Fin.init w)) *
          ((OreExtension.SkewLaurent.yUnit (eτ := eτ) ^ w (Fin.last n) :
            (OreExtension.SkewLaurent eτ)ˣ) : OreExtension.SkewLaurent eτ)
    have hbwd_mon : ∀ (m : ℤ) (a : QuantumTorus k (qInit q)),
        bwdLin (stepSkewLaurentFwd q (OreExtension.SkewLaurent.monomial m a)) =
          OreExtension.SkewLaurent.monomial m a := fun m ↦ by
      refine induction_ofVec (by simp) (fun v ↦ ?_)
        (fun x y hx hy ↦ by simp only [map_add] at hx hy ⊢; rw [hx, hy])
        (fun c x hx ↦ by simp only [map_smul] at hx ⊢; rw [hx])
      rw [← OreExtension.SkewLaurent.C_mul_yUnit_zpow, hfwd_basis v m,
        ← basisVec_apply (k := k) (q := q), Module.Basis.constr_basis]
      dsimp only [fSnoc]; rw [Fin.init_snoc, Fin.snoc_last]
    exact Function.LeftInverse.injective (g := bwdLin) fun p ↦ by
      induction p using OreExtension.SkewLaurent.induction_on with
      | zero => simp
      | add m a p' _ _ ih => rw [map_add, map_add, hbwd_mon m a, ih]
  · intro x; rw [← sum_support_ofVec x]
    refine Subalgebra.sum_mem (AlgHom.range (stepSkewLaurentFwd q)) fun v _ ↦
      Subalgebra.smul_mem _ ?_ (x.coeff v)
    refine ⟨OreExtension.SkewLaurent.C (ofVec (k := k) (q := qInit q) (Fin.init v)) *
        ((OreExtension.SkewLaurent.yUnit (eτ := eτ) ^ v (Fin.last n) :
          (OreExtension.SkewLaurent eτ)ˣ) : OreExtension.SkewLaurent eτ), ?_⟩
    change stepSkewLaurentFwd q _ = _
    rw [hfwd_basis]; exact congrArg ofVec (Fin.snoc_init_self v)

/-- Inductive skew-Laurent identification
$\mathcal{O}_{\mathbf{q}}((k^\times)^{n+1}) \simeq
\mathcal{O}_{\mathbf{q}_{\mathrm{init}}}((k^\times)^n)[x_n^{\pm 1}; \tau]$. -/
def stepSkewLaurentEquiv {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) :
    OreExtension.SkewLaurent (scaleAlgEquiv (k := k) (q := qInit q) (qLast q)) ≃ₐ[k]
      QuantumTorus k q :=
  AlgEquiv.ofBijective (stepSkewLaurentFwd q) (stepSkewLaurentFwd_bijective q)

private lemma stepSkewLaurentEquiv_y {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) :
    stepSkewLaurentEquiv q OreExtension.SkewLaurent.y = gen (Fin.last n) := stepSkewLaurentFwd_y q

private lemma stepSkewLaurentEquiv_C_ofVec {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) (v : Fin n → ℤ) :
    stepSkewLaurentEquiv q (OreExtension.SkewLaurent.C (ofVec (k := k) (q := qInit q) v)) =
      ofVec (Fin.snoc v 0) := stepSkewLaurentFwd_C_ofVec q v

private lemma isDomain_quantumTorus {k : Type u} [CommRing k] [IsDomain k] :
    ∀ {n : ℕ} (q : Matrix (Fin n) (Fin n) kˣ), IsDomain (QuantumTorus k q)
  | 0, q => Function.Injective.isDomain (zeroAlgEquiv k q).toRingEquiv.toRingHom
      (zeroAlgEquiv k q).toRingEquiv.injective
  | _ + 1, q =>
    have _ : IsDomain (QuantumTorus k (qInit q)) := isDomain_quantumTorus (qInit q)
    Function.Injective.isDomain (stepSkewLaurentEquiv q).symm.toRingEquiv.toRingHom
      (stepSkewLaurentEquiv q).symm.toRingEquiv.injective

instance instIsDomain {k : Type u} [CommRing k] [IsDomain k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} : IsDomain (QuantumTorus k q) := isDomain_quantumTorus q

private lemma isNoetherianRing_quantumTorus {k : Type u} [CommRing k] [IsNoetherianRing k] :
    ∀ {n : ℕ} (q : Matrix (Fin n) (Fin n) kˣ), IsNoetherianRing (QuantumTorus k q)
  | 0, q => isNoetherianRing_of_ringEquiv k (zeroAlgEquiv k q).symm.toRingEquiv
  | _ + 1, q =>
    have _ : IsNoetherianRing (QuantumTorus k (qInit q)) :=
      isNoetherianRing_quantumTorus (qInit q)
    isNoetherianRing_of_ringEquiv _ (stepSkewLaurentEquiv q).toRingEquiv

instance instIsNoetherianRing {k : Type u} [CommRing k] [IsNoetherianRing k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} : IsNoetherianRing (QuantumTorus k q) :=
  isNoetherianRing_quantumTorus q

instance instOreSetNonZeroDivisors {k : Type u} [CommRing k] [IsDomain k] [IsNoetherianRing k]
    {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ} : OreLocalization.OreSet (QuantumTorus k q)⁰ :=
  oreSetOfIsNoetherianDomain

/-- Canonical `k`-algebra homomorphism
$\mathcal{O}_{\mathbf{q}}(k^n) \to_k \mathcal{O}_{\mathbf{q}}((k^\times)^n)$
sending each generator $x_i$ to the corresponding Laurent generator $x_i$. -/
def ofAffineAlgHom (k : Type u) [CommRing k] {n : ℕ} (q : Matrix (Fin n) (Fin n) kˣ) :
    QuantumAffineSpace k q →ₐ[k] QuantumTorus k q :=
  QuantumAffineSpace.liftAlgHom gen fun _ _ hji ↦ gen_mul_gen_lt hji

@[simp]
lemma ofAffineAlgHom_gen (k : Type u) [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (i : Fin n) :
    ofAffineAlgHom k q (QuantumAffineSpace.gen i) = gen i := by simp [ofAffineAlgHom]

private lemma coeff_mapAlgHom_zero {k R R' : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring R'] [Algebra k R'] {σ : R →ₐ[k] R} {σ' : R' →ₐ[k] R'}
    (f : R →ₐ[k] R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (p : TauCeti.OreExtension σ 0) (m : ℕ) :
    TauCeti.OreExtension.coeff (TauCeti.OreExtension.mapAlgHom
        (δ := (0 : TauCeti.SigmaDerivation σ)) (δ' := (0 : TauCeti.SigmaDerivation σ'))
        f hσ (fun _ ↦ map_zero f) p) m =
      f (TauCeti.OreExtension.coeff p m) := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add r a q _ _ ih =>
    rw [map_add, TauCeti.OreExtension.coeff_add, ih, TauCeti.OreExtension.mapAlgHom_monomial,
      TauCeti.OreExtension.coeff_monomial, TauCeti.OreExtension.coeff_add, map_add,
      TauCeti.OreExtension.coeff_monomial]
    by_cases h : r = m <;> simp [h]

theorem ofAffineAlgHom_injective (k : Type u) [CommRing k] :
    ∀ {n : ℕ} (q : Matrix (Fin n) (Fin n) kˣ), Function.Injective (ofAffineAlgHom k q)
  | 0, q => by
    let _ := (oreTower k 0 q).ring; let _ := (oreTower k 0 q).algebra
    let eA := QuantumAffineSpace.towerAlgEquiv k q
    have hcomp : (zeroAlgEquiv k q).toAlgHom.comp (ofAffineAlgHom k q) = eA.toAlgHom :=
      QuantumAffineSpace.algHom_ext fun i ↦ i.elim0
    intro x y hxy
    have h1 := congrArg (zeroAlgEquiv k q) hxy
    change ((zeroAlgEquiv k q).toAlgHom.comp (ofAffineAlgHom k q)) x =
      ((zeroAlgEquiv k q).toAlgHom.comp (ofAffineAlgHom k q)) y at h1
    rw [hcomp] at h1; exact eA.injective h1
  | n + 1, q => by
    let prev := oreTower k n (qInit q)
    let _ := prev.ring
    let _ := prev.algebra
    let σ₀ := prev.scale (qLast q)
    let ePrev := QuantumAffineSpace.towerAlgEquiv k (qInit q)
    let ιPrev : prev.carrier →ₐ[k] QuantumTorus k (qInit q) :=
      (ofAffineAlgHom k (qInit q)).comp ePrev.symm.toAlgHom
    have hι_inj : Function.Injective ιPrev :=
      (ofAffineAlgHom_injective k (qInit q)).comp ePrev.symm.injective
    have heσ : ePrev.symm.toAlgHom.comp (σ₀.toAlgHom.comp ePrev.toAlgHom) =
        (QuantumAffineSpace.scaleAlgEquiv (qLast q)).toAlgHom := by
      refine QuantumAffineSpace.algHom_ext fun i ↦ ?_
      change ePrev.symm (σ₀ (ePrev (QuantumAffineSpace.gen i))) =
        QuantumAffineSpace.scaleAlgEquiv (qLast q) (QuantumAffineSpace.gen i)
      rw [QuantumAffineSpace.scaleAlgEquiv_gen]
      have hgi : ePrev (QuantumAffineSpace.gen i) = prev.gen i := rfl
      rw [hgi, show σ₀ (prev.gen i) = (qLast q i : k) • prev.gen i from prev.scale_gen _ i,
        map_smul, ← hgi, ePrev.symm_apply_apply]
    have hcomm_aff : (ofAffineAlgHom k (qInit q)).comp
          (QuantumAffineSpace.scaleAlgEquiv (qLast q)).toAlgHom =
        (scaleAlgEquiv (k := k) (q := qInit q) (qLast q)).toAlgHom.comp
          (ofAffineAlgHom k (qInit q)) := by
      refine QuantumAffineSpace.algHom_ext fun i ↦ ?_
      change ofAffineAlgHom k (qInit q)
          (QuantumAffineSpace.scaleAlgEquiv (qLast q) (QuantumAffineSpace.gen i)) =
        scaleAlgEquiv (k := k) (q := qInit q) (qLast q)
          (ofAffineAlgHom k (qInit q) (QuantumAffineSpace.gen i))
      rw [QuantumAffineSpace.scaleAlgEquiv_gen, map_smul, ofAffineAlgHom_gen]
      change _ = scaleAlgEquiv (k := k) (q := qInit q) (qLast q) (ofVec (Pi.single i 1))
      rw [scaleAlgEquiv_ofVec]; congr 1
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), Pi.single_eq_same,
        zpow_one]
    have hσ : ∀ a : prev.carrier,
        ιPrev (σ₀.toAlgHom a) =
          (scaleAlgEquiv (k := k) (q := qInit q) (qLast q)).toAlgHom (ιPrev a) := fun a ↦ by
      have h1 := congrArg (ofAffineAlgHom k (qInit q)) (AlgHom.congr_fun heσ (ePrev.symm a))
      have h2 := AlgHom.congr_fun hcomm_aff (ePrev.symm a)
      simpa [ιPrev] using h1.trans h2
    let mAlg := TauCeti.OreExtension.mapAlgHom
      (δ := (0 : TauCeti.SigmaDerivation σ₀.toAlgHom))
      (δ' := (0 : TauCeti.SigmaDerivation
        (scaleAlgEquiv (k := k) (q := qInit q) (qLast q)).toAlgHom))
      ιPrev hσ (fun _ ↦ map_zero ιPrev)
    have hm_inj : Function.Injective mAlg := fun p₁ p₂ hp ↦ by
      ext m
      exact hι_inj (by
        rw [← coeff_mapAlgHom_zero ιPrev hσ p₁ m, ← coeff_mapAlgHom_zero ιPrev hσ p₂ m, hp])
    let cur := oreTower k (n + 1) q
    let _ := cur.ring
    let _ := cur.algebra
    let eFull := QuantumAffineSpace.towerAlgEquiv k q
    let ψ : QuantumAffineSpace k q →ₐ[k] QuantumTorus k q :=
      (stepSkewLaurentEquiv q).toAlgHom.comp
        ((OreExtension.SkewLaurent.toLaurentAlgHom _).comp (mAlg.comp eFull.toAlgHom))
    have hψ_inj : Function.Injective ψ :=
      (stepSkewLaurentEquiv q).injective.comp
        (OreExtension.SkewLaurent.toLaurentAlgHom_injective.comp (hm_inj.comp eFull.injective))
    have hψ_eq : ψ = ofAffineAlgHom k q := by
      refine QuantumAffineSpace.algHom_ext fun i ↦ ?_
      rw [ofAffineAlgHom_gen]
      induction i using Fin.lastCases with
      | last =>
        have hX : eFull (QuantumAffineSpace.gen (Fin.last n)) = TauCeti.OreExtension.X := by
          change Fin.lastCases (TauCeti.OreExtension.X : TauCeti.OreExtension σ₀.toAlgHom 0)
            (fun i ↦ TauCeti.OreExtension.C (prev.gen i)) (Fin.last n) = TauCeti.OreExtension.X
          exact Fin.lastCases_last
        change stepSkewLaurentEquiv q (OreExtension.SkewLaurent.toLaurentAlgHom _
          (mAlg (eFull (QuantumAffineSpace.gen (Fin.last n))))) = gen (Fin.last n)
        rw [hX, TauCeti.OreExtension.mapAlgHom_X, OreExtension.SkewLaurent.toLaurentAlgHom_X,
          stepSkewLaurentEquiv_y]
      | cast j =>
        have hC : eFull (QuantumAffineSpace.gen j.castSucc) =
            TauCeti.OreExtension.C (prev.gen j) := by
          change Fin.lastCases (TauCeti.OreExtension.X : TauCeti.OreExtension σ₀.toAlgHom 0)
            (fun i ↦ TauCeti.OreExtension.C (prev.gen i)) j.castSucc =
            TauCeti.OreExtension.C (prev.gen j)
          exact Fin.lastCases_castSucc j
        have hι_gen : ιPrev (prev.gen j) = gen j := by
          have hj : ePrev.symm (prev.gen j) = QuantumAffineSpace.gen j := by
            rw [AlgEquiv.symm_apply_eq]; rfl
          change ofAffineAlgHom k (qInit q) (ePrev.symm (prev.gen j)) = gen j
          rw [hj, ofAffineAlgHom_gen]
        change stepSkewLaurentEquiv q (OreExtension.SkewLaurent.toLaurentAlgHom _
          (mAlg (eFull (QuantumAffineSpace.gen j.castSucc)))) = gen j.castSucc
        rw [hC, TauCeti.OreExtension.mapAlgHom_C, hι_gen,
          OreExtension.SkewLaurent.toLaurentAlgHom_C]
        change stepSkewLaurentEquiv q (OreExtension.SkewLaurent.C (ofVec (Pi.single j 1))) = _
        rw [stepSkewLaurentEquiv_C_ofVec]
        change ofVec (Fin.snoc (Pi.single j (1 : ℤ) : Fin n → ℤ) 0) =
          ofVec (Pi.single j.castSucc (1 : ℤ) : Fin (n + 1) → ℤ)
        have hsnoc : Fin.snoc (Pi.single j (1 : ℤ) : Fin n → ℤ) 0 =
            (Pi.single j.castSucc (1 : ℤ) : Fin (n + 1) → ℤ) := by
          ext r; induction r using Fin.lastCases <;> simp [Pi.single_apply, Fin.castSucc_inj]
        rw [hsnoc]
    rwa [← hψ_eq]

private lemma orderedMonom_eq_ofVec_nat {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (e : Fin n → ℕ) :
    ofAffineAlgHom k q ((List.finRange n).foldr
        (fun i acc ↦ (QuantumAffineSpace.gen i : QuantumAffineSpace k q) ^ e i * acc) 1) =
      ofVec (fun i ↦ (e i : ℤ)) := by
  have h1 : ∀ (L : List (Fin n)),
      ofAffineAlgHom k q (L.foldr
        (fun i acc ↦ (QuantumAffineSpace.gen i : QuantumAffineSpace k q) ^ e i * acc) 1) =
      L.foldr (fun i acc ↦ ((genUnit i ^ (e i : ℤ) : (QuantumTorus k q)ˣ) : QuantumTorus k q) *
        acc) 1 := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons, map_mul, map_pow, ofAffineAlgHom_gen, ih]
      rw [← coe_genUnit (k := k) (q := q) a, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
  rw [h1, orderedMonom_eq_ofVec (fun i ↦ (e i : ℤ))]

/-- Canonical `k`-algebra isomorphism identifying the Goldie quotient skew field of
$\mathcal{O}_{\mathbf{q}}(k^n)$ with that of $\mathcal{O}_{\mathbf{q}}((k^\times)^n)$. -/
def goldieQuotientAffineEquivTorus (k : Type u) [Field k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) :
    GoldieQuotient (QuantumAffineSpace k q) ≃ₐ[k] GoldieQuotient (QuantumTorus k q) := by
  classical
  let A := QuantumAffineSpace k q
  let T := QuantumTorus k q
  let φ := ofAffineAlgHom k q
  let h : A →+* GoldieQuotient T :=
    (OreLocalization.numeratorRingHom : T →+* GoldieQuotient T).comp φ.toRingHom
  have hinj : Function.Injective h :=
    GoldieQuotient.numeratorRingHom_injective.comp (ofAffineAlgHom_injective k q)
  have hh_unit : ∀ s : A⁰, IsUnit (h s) := fun s ↦
    IsUnit.mk0 (h s) fun hs0 ↦
      nonZeroDivisors.coe_ne_zero s (hinj (hs0.trans h.map_zero.symm))
  have hh_surj : ∀ z : GoldieQuotient T, ∃ (a : A) (s : A⁰), h s * z = h a := by
    intro z; refine OreLocalization.ind (fun t₁ t₂ ↦ ?_) z
    let N : Fin n → ℕ := fun i ↦ (t₁.support ∪ (t₂ : T).support).sup fun v ↦ (v i).natAbs
    let d : A := (List.finRange n).foldr
      (fun i acc ↦ (QuantumAffineSpace.gen i : A) ^ N i * acc) 1
    have hd_val : φ d = ofVec (fun i ↦ (N i : ℤ)) := orderedMonom_eq_ofVec_nat N
    have hclear : ∀ t : T, (∀ v ∈ t.support, ∀ i : Fin n, 0 ≤ (N i : ℤ) + v i) →
        ∃ a : A, φ a = φ d * t := fun t ht ↦ by
      let a : A := ∑ v ∈ t.support,
        (t.coeff v * (torusBilin q (fun i ↦ (N i : ℤ)) v : k)) •
          ((List.finRange n).foldr (fun i acc ↦
            (QuantumAffineSpace.gen i : A) ^ ((N i : ℤ) + v i).toNat * acc) 1)
      refine ⟨a, ?_⟩
      rw [map_sum, hd_val]; conv_rhs => rw [← sum_support_ofVec t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [map_smul, orderedMonom_eq_ofVec_nat, mul_smul_comm, ofVec_mul_ofVec, smul_smul,
        mul_comm (t.coeff v)]
      congr 2; ext i; exact Int.toNat_of_nonneg (ht v hv i)
    have hN_nonneg : ∀ t : T, t.support ⊆ t₁.support ∪ (t₂ : T).support →
        ∀ v ∈ t.support, ∀ i : Fin n, 0 ≤ (N i : ℤ) + v i := fun t ht v hv i ↦ by
      have hle : (v i).natAbs ≤ N i := Finset.le_sup (f := fun w ↦ (w i).natAbs) (ht hv); omega
    obtain ⟨a₁, ha₁⟩ := hclear t₁ (hN_nonneg t₁ Finset.subset_union_left)
    obtain ⟨a₂, ha₂⟩ := hclear (t₂ : T) (hN_nonneg (t₂ : T) Finset.subset_union_right)
    have ha₂_ne : a₂ ≠ 0 := fun ha₂0 ↦ by
      rw [ha₂0, map_zero] at ha₂
      have ht₂0 : (t₂ : T) = 0 :=
        (hd_val.symm ▸ isUnit_ofVec (k := k) (q := q) (fun i ↦ (N i : ℤ))).mul_right_eq_zero.mp
          ha₂.symm
      exact nonZeroDivisors.coe_ne_zero t₂ ht₂0
    refine ⟨a₁, ⟨a₂, mem_nonZeroDivisors_of_ne_zero ha₂_ne⟩, ?_⟩
    change OreLocalization.numeratorRingHom (φ a₂) * (t₁ /ₒ t₂) =
      OreLocalization.numeratorRingHom (φ a₁)
    rw [ha₂, ha₁, map_mul, map_mul, mul_assoc, GoldieQuotient.numeratorRingHom_mul_oreDiv]
  have hl : OreLocalization.IsLeftOreLocalization A⁰ h := ⟨hinj, hh_unit, hh_surj⟩
  exact AlgEquiv.ofRingEquiv (f := hl.ringEquiv) fun c ↦ by
    change hl.ringEquiv (OreLocalization.numeratorRingHom (algebraMap k A c)) =
      OreLocalization.numeratorRingHom (algebraMap k T c)
    rw [hl.ringEquiv_numeratorRingHom, RingHom.comp_apply]; exact congr_arg _ (φ.commutes c)

end SkewLaurentTowerAndGoldie

section IdealCenterAndGoldie

private lemma coeff_finset_sum {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    {ι : Type*} (s : Finset ι) (f : ι → QuantumTorus k q) (w : Fin n → ℤ) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  simp only [coeff, map_sum, Finset.sum_apply']

/-- **Brown--Goodearl Proposition II.3.8**: every nonzero two-sided ideal of a multiparameter
quantum torus over a field `k` contains a nonzero central element. -/
theorem exists_nonzero_mem_center_of_ideal {k : Type u} [Field k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (I : Ideal (QuantumTorus k q))
    (hI_two : I.IsTwoSided) (hI_ne : I ≠ ⊥) :
    ∃ u ∈ I, u ∈ Subalgebra.center k (QuantumTorus k q) ∧ u ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀I, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
  let P : ℕ → Prop := fun m ↦ ∃ x : QuantumTorus k q, x ∈ I ∧ x ≠ 0 ∧ x.support.card = m
  have hP : ∃ m, P m := ⟨x₀.support.card, x₀, hx₀I, hx₀_ne, rfl⟩
  let m := Nat.find hP; obtain ⟨x, hxI, hx_ne, hx_card⟩ := Nat.find_spec hP
  obtain ⟨v₀, hv₀⟩ := support_nonempty_iff.mpr hx_ne
  have hxv₀_ne : x.coeff v₀ ≠ 0 := mem_support_iff.mp hv₀
  let c : k := (x.coeff v₀ * (torusBilin q (-v₀) v₀ : k))⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (mul_ne_zero hxv₀_ne (torusBilin q (-v₀) v₀).ne_zero)
  let y : QuantumTorus k q := c • (ofVec (-v₀) * x)
  have hyI : y ∈ I := by
    rw [show y = algebraMap k _ c * (ofVec (-v₀) * x) from Algebra.smul_def _ _]
    exact I.mul_mem_left _ (I.mul_mem_left _ hxI)
  have hy_expand : y = ∑ v ∈ x.support,
      (c * (x.coeff v * (torusBilin q (-v₀) v : k))) • ofVec (-v₀ + v) := by
    rw [show y = c • (ofVec (-v₀) * ∑ v ∈ x.support, x.coeff v • ofVec v) by
      rw [sum_support_ofVec], Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_smul_comm, ofVec_mul_ofVec, smul_smul, smul_smul]; congr 1; ring
  have hy_coeff_shift : ∀ v ∈ x.support,
      y.coeff (-v₀ + v) = c * (x.coeff v * (torusBilin q (-v₀) v : k)) := fun v hv ↦ by
    rw [hy_expand, coeff_finset_sum, Finset.sum_eq_single v (fun u _ huv ↦ by
      rw [coeff_smul, coeff_ofVec, ite_eq_right_iff.mpr fun h ↦ absurd (add_left_cancel h) huv,
        mul_zero]) (fun h ↦ (h hv).elim), coeff_smul, coeff_ofVec,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
  have hy_coeff_zero : ∀ w : Fin n → ℤ, v₀ + w ∉ x.support → y.coeff w = 0 := fun w hw ↦ by
    rw [hy_expand, coeff_finset_sum]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [coeff_smul, coeff_ofVec, ite_eq_right_iff.mpr (fun h ↦ absurd (by
      have hv_eq : v = v₀ + w := by rw [← h]; abel
      rwa [← hv_eq]) hw), mul_zero]
  have hy_supp : y.support = x.support.image (-v₀ + ·) := by
    ext w; rw [mem_support_iff, Finset.mem_image]; constructor
    · intro hw; by_contra hnot
      exact hw (hy_coeff_zero w fun hmem ↦ hnot ⟨v₀ + w, hmem, by abel⟩)
    · rintro ⟨v, hv, rfl⟩; rw [hy_coeff_shift v hv]
      exact mul_ne_zero hc_ne (mul_ne_zero (mem_support_iff.mp hv) (torusBilin q (-v₀) v).ne_zero)
  have hy_card : y.support.card = m := by
    rw [hy_supp, Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h), hx_card]
  have hy0 : y.coeff 0 = 1 := by
    have h0 := hy_coeff_shift v₀ hv₀; rw [neg_add_cancel] at h0; rw [h0]
    exact inv_mul_cancel₀ (mul_ne_zero hxv₀_ne (torusBilin q (-v₀) v₀).ne_zero)
  have hy0_supp : (0 : Fin n → ℤ) ∈ y.support :=
    mem_support_iff.mpr (by rw [hy0]; exact one_ne_zero)
  have hy_comm_ofVec : ∀ g : Fin n → ℤ,
      ((ofVecUnit g : (QuantumTorus k q)ˣ) : QuantumTorus k q) * y *
        (((ofVecUnit g : (QuantumTorus k q)ˣ)⁻¹ : (QuantumTorus k q)ˣ) : QuantumTorus k q) = y := by
    intro g
    let gU : QuantumTorus k q := ((ofVecUnit g : (QuantumTorus k q)ˣ) : QuantumTorus k q)
    let gInv : QuantumTorus k q :=
      (((ofVecUnit g : (QuantumTorus k q)ˣ)⁻¹ : (QuantumTorus k q)ˣ) : QuantumTorus k q)
    let z : QuantumTorus k q := gU * y * gInv - y
    have hzI : z ∈ I := I.sub_mem (hI_two.mul_mem_of_left _ (I.mul_mem_left _ hyI)) hyI
    have hz_expand : z = ∑ v ∈ y.support,
        (y.coeff v * (((torusBilin q g v * (torusBilin q v g)⁻¹ : kˣ) : k) - 1)) • ofVec v := by
      rw [show z = (gU * (∑ v ∈ y.support, y.coeff v • ofVec v)) * gInv -
          ∑ v ∈ y.support, y.coeff v • ofVec v by rw [sum_support_ofVec]]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, conj_ofVec, smul_smul, ← sub_smul]; congr 1; ring
    have hz_supp : z.support ⊆ y.support.erase 0 := by
      intro w hw; rw [mem_support_iff, hz_expand, coeff_finset_sum] at hw
      have hw_ne0 : w ≠ 0 := by
        rintro rfl; apply hw; refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hv : v = 0
        · subst hv; simp
        · rw [coeff_smul, coeff_ofVec, ite_eq_right_iff.mpr fun h ↦ absurd h hv, mul_zero]
      have hw_mem : w ∈ y.support := by
        by_contra hnot; apply hw; refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [coeff_smul, coeff_ofVec, ite_eq_right_iff.mpr fun h ↦ absurd (by rwa [← h]) hnot,
          mul_zero]
      exact Finset.mem_erase.mpr ⟨hw_ne0, hw_mem⟩
    have hz0 : z = 0 := by
      by_contra hz_ne
      have hcard_lt : z.support.card < m := calc
        z.support.card ≤ (y.support.erase 0).card := Finset.card_le_card hz_supp
        _ < y.support.card := Finset.card_erase_lt_of_mem hy0_supp
        _ = m := hy_card
      exact Nat.find_min hP hcard_lt ⟨z, hzI, hz_ne, rfl⟩
    exact sub_eq_zero.mp hz0
  have hy_ne : y ≠ 0 := fun hy0' ↦ by simp [hy0'] at hy0
  refine ⟨y, hyI, Subalgebra.mem_center_iff.mpr fun t ↦ ?_, hy_ne⟩
  rw [← sum_support_ofVec t, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hcomm_g : (ofVec g : QuantumTorus k q) * y = y * ofVec g := by
    rw [← coe_ofVecUnit g]
    have hc := congrArg (· * ((ofVecUnit g : (QuantumTorus k q)ˣ) : QuantumTorus k q))
      (hy_comm_ofVec g)
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at hc; exact hc
  rw [smul_mul_assoc, hcomm_g, ← mul_smul_comm]

/-- For a multiparameter quantum torus $T = \mathcal{O}_{\mathbf{q}}((k^\times)^n)$ over a field
`k`, $Z(Q(T)) = Q(Z(T))$, i.e., every element of $Z(Q(T))$ has the form $u^{-1} r$ for
$r, u \in Z(T)$ with $u \neq 0$. -/
theorem mem_center_goldieQuotient_iff {k : Type u} [Field k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (z : GoldieQuotient (QuantumTorus k q)) :
    z ∈ Subring.center (GoldieQuotient (QuantumTorus k q)) ↔
      ∃ r ∈ Subalgebra.center k (QuantumTorus k q),
        ∃ u ∈ Subalgebra.center k (QuantumTorus k q), u ≠ 0 ∧
          z = (OreLocalization.numeratorRingHom u)⁻¹ * OreLocalization.numeratorRingHom r := by
  let numHom : QuantumTorus k q →+* GoldieQuotient (QuantumTorus k q) :=
    OreLocalization.numeratorRingHom
  constructor
  · intro hz
    let I : Ideal (QuantumTorus k q) :=
      { carrier := { t : QuantumTorus k q | ∃ r : QuantumTorus k q, numHom t * z = numHom r }
        add_mem' := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, by
          change numHom (_ + _) * z = _
          rw [numHom.map_add, add_mul, hr₁, hr₂, ← numHom.map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun s _ ⟨r, hr⟩ ↦ ⟨s * r, by
          change numHom (_ * _) * z = _
          rw [numHom.map_mul, mul_assoc, hr, ← numHom.map_mul]⟩ }
    have hI_two : I.IsTwoSided := ⟨fun s ⟨r, hr⟩ ↦ ⟨r * s, by
      rw [numHom.map_mul, mul_assoc, Subring.mem_center_iff.mp hz (numHom s), ← mul_assoc, hr,
        numHom.map_mul]⟩⟩
    have hI_ne : I ≠ ⊥ := by
      induction z using OreLocalization.ind with | _ a d =>
      exact fun hbot ↦ nonZeroDivisors.coe_ne_zero d <| by
        rw [← Ideal.mem_bot, ← hbot]; exact ⟨a, GoldieQuotient.numeratorRingHom_mul_oreDiv a d⟩
    obtain ⟨u, huI, huZ, hu_ne⟩ := exists_nonzero_mem_center_of_ideal I hI_two hI_ne
    obtain ⟨r, hr⟩ := huI
    have hrZ : r ∈ Subalgebra.center k (QuantumTorus k q) := by
      rw [Subalgebra.mem_center_iff]; intro s
      apply GoldieQuotient.numeratorRingHom_injective
      change numHom (s * r) = numHom (r * s)
      rw [numHom.map_mul, numHom.map_mul, ← hr, ← mul_assoc, ← numHom.map_mul,
        Subalgebra.mem_center_iff.mp huZ s, numHom.map_mul, mul_assoc,
        Subring.mem_center_iff.mp hz (numHom s), ← mul_assoc]
    have hιu_ne : numHom u ≠ 0 :=
      (GoldieQuotient.numeratorRingHom_eq_zero_iff (R := QuantumTorus k q)).not.mpr hu_ne
    exact ⟨r, hrZ, u, huZ, hu_ne,
      by change z = (numHom u)⁻¹ * numHom r; rw [← hr, inv_mul_cancel_left₀ hιu_ne]⟩
  · rintro ⟨r, hrZ, u, huZ, _, rfl⟩
    exact Subring.mul_mem _
      (GoldieQuotient.inv_mem_center <| GoldieQuotient.numeratorRingHom_mem_center
        (Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp huZ)))
      (GoldieQuotient.numeratorRingHom_mem_center
        (Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hrZ)))

end IdealCenterAndGoldie

section SkewLaurentSplitting

private def commFactor {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (a b : Fin n → ℤ) : kˣ :=
  torusBilin q a b * (torusBilin q b a)⁻¹

private lemma commFactor_self {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (a : Fin n → ℤ) : commFactor q a a = 1 := mul_inv_cancel _

private lemma commFactor_symm {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (a b : Fin n → ℤ) :
    commFactor q b a = (commFactor q a b)⁻¹ := by
  simp only [commFactor, mul_inv_rev, inv_inv, mul_comm]

private lemma commFactor_zero_left {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (b : Fin n → ℤ) :
    commFactor q 0 b = 1 := by simp [commFactor]

private lemma commFactor_zero_right {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (a : Fin n → ℤ) :
    commFactor q a 0 = 1 := by simp [commFactor]

private lemma commFactor_add_left {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (a₁ a₂ b : Fin n → ℤ) :
    commFactor q (a₁ + a₂) b = commFactor q a₁ b * commFactor q a₂ b := by
  simp only [commFactor, torusBilin_add_left, torusBilin_add_right, mul_inv_rev]; ac_rfl

private lemma commFactor_add_right {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (a b₁ b₂ : Fin n → ℤ) :
    commFactor q a (b₁ + b₂) = commFactor q a b₁ * commFactor q a b₂ := by
  simp only [commFactor, torusBilin_add_left, torusBilin_add_right, mul_inv_rev]; ac_rfl

private lemma commFactor_neg_left {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (a b : Fin n → ℤ) :
    commFactor q (-a) b = (commFactor q a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← commFactor_add_left, neg_add_cancel, commFactor_zero_left]

private lemma commFactor_neg_right {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (a b : Fin n → ℤ) :
    commFactor q a (-b) = (commFactor q a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← commFactor_add_right, neg_add_cancel, commFactor_zero_right]

private lemma commFactor_zsmul_left {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (m : ℤ) (a b : Fin n → ℤ) :
    commFactor q (m • a) b = commFactor q a b ^ m := by
  induction m using Int.induction_on with
  | zero => simp [commFactor_zero_left]
  | succ m ih => rw [add_smul, one_smul, commFactor_add_left, ih, zpow_add_one]
  | pred m ih =>
    rw [sub_eq_add_neg, add_smul, show (-1 : ℤ) • a = -a by simp, commFactor_add_left,
      commFactor_neg_left, ih, zpow_add, zpow_neg_one]

private lemma commFactor_zsmul_right {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) (m : ℤ) (a b : Fin n → ℤ) :
    commFactor q a (m • b) = commFactor q a b ^ m := by
  rw [commFactor_symm, commFactor_zsmul_left, ← inv_zpow, ← commFactor_symm]

private lemma commFactor_single_single {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (hq : IsSkewParamMatrix q) (i j : Fin n) :
    commFactor q (Pi.single i 1) (Pi.single j 1) = q i j := by
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [commFactor, torusBilin_single_single, hji, not_lt.mpr hji.le]
  · exact (commFactor_self q _).trans (hq.diag _).symm
  · simp [commFactor, torusBilin_single_single, hij, not_lt.mpr hij.le, hq.symm i j]

private lemma ofVecUnit_mul_ofVec {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (a b : Fin n → ℤ) :
    ((ofVecUnit a : (QuantumTorus k q)ˣ) : QuantumTorus k q) * ofVec b =
      (commFactor q a b : k) •
        (ofVec b * ((ofVecUnit a : (QuantumTorus k q)ˣ) : QuantumTorus k q)) := by
  have h := conj_ofVec (k := k) (q := q) a b
  have h' := congrArg (· * ((ofVecUnit a : (QuantumTorus k q)ˣ) : QuantumTorus k q)) h
  rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, smul_mul_assoc] at h'
  exact h'

private lemma ofVecUnit_zpow_mul_ofVec {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (a b : Fin n → ℤ) (m : ℤ) :
    ((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q) * ofVec b =
      ((commFactor q a b ^ m : kˣ) : k) •
        (ofVec b * ((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q)) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, mul_assoc, ofVecUnit_mul_ofVec, mul_smul_comm, ← mul_assoc,
      ih, smul_mul_assoc, smul_smul, ← Units.val_mul, mul_comm (commFactor q a b),
      ← zpow_add_one, mul_assoc]
  | pred m ih =>
    let aInv : QuantumTorus k q :=
      (((ofVecUnit a : (QuantumTorus k q)ˣ)⁻¹ : (QuantumTorus k q)ˣ) : QuantumTorus k q)
    have hinv : aInv * ofVec b = ((commFactor q a b)⁻¹ : kˣ).1 • (ofVec b * aInv) := by
      have h1 := ofVecUnit_mul_ofVec (k := k) (q := q) a b
      rw [coe_ofVecUnit] at h1
      have hL : aInv * ofVec a = 1 := by
        dsimp [aInv]; rw [← coe_ofVecUnit a, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hR : ofVec a * aInv = 1 := by
        dsimp [aInv]; rw [← coe_ofVecUnit a, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : ofVec b * aInv = (commFactor q a b : k) • (aInv * (ofVec b * ofVec a) * aInv) :=
        calc ofVec b * aInv = aInv * ofVec a * ofVec b * aInv := by rw [hL, one_mul]
          _ = aInv * (ofVec a * ofVec b) * aInv := by simp only [mul_assoc]
          _ = (commFactor q a b : k) • (aInv * (ofVec b * ofVec a) * aInv) := by
              rw [h1, mul_smul_comm, smul_mul_assoc]
      have h2' : ofVec b * aInv = (commFactor q a b : k) • (aInv * ofVec b) := by
        rwa [mul_assoc aInv, mul_assoc (ofVec b), hR, mul_one] at h2
      have h3 := congrArg (fun z : QuantumTorus k q ↦ ((commFactor q a b)⁻¹ : kˣ).1 • z) h2'.symm
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h3
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, mul_assoc, hinv, mul_smul_comm,
      ← mul_assoc, ih, smul_mul_assoc, smul_smul, ← Units.val_mul,
      ← zpow_neg_one (commFactor q a b), ← zpow_add, add_comm (-1 : ℤ) (-↑m), mul_assoc]

private lemma ofVecUnit_zpow_mul_zpow {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (a b : Fin n → ℤ) (m l : ℤ) :
    ((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q) *
        ((ofVecUnit b ^ l : (QuantumTorus k q)ˣ) : QuantumTorus k q) =
      ((commFactor q a b ^ (m * l) : kˣ) : k) •
        (((ofVecUnit b ^ l : (QuantumTorus k q)ˣ) : QuantumTorus k q) *
          ((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q)) := by
  induction l using Int.induction_on with
  | zero => simp
  | succ l ih =>
    rw [zpow_add_one, Units.val_mul, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, coe_ofVecUnit b,
      ofVecUnit_zpow_mul_ofVec a b m, ← coe_ofVecUnit b, mul_smul_comm, smul_smul,
      ← Units.val_mul, ← zpow_add, ← mul_add_one, mul_assoc]
  | pred l ih =>
    let bInv : QuantumTorus k q :=
      (((ofVecUnit b : (QuantumTorus k q)ˣ)⁻¹ : (QuantumTorus k q)ˣ) : QuantumTorus k q)
    have hinv : ((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q) * bInv =
        ((commFactor q a b ^ (-m) : kˣ) : k) •
          (bInv * ((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q)) := by
      have h1 := ofVecUnit_zpow_mul_ofVec (k := k) (q := q) a b m
      have hL : bInv * ofVec b = 1 := by
        dsimp [bInv]; rw [← coe_ofVecUnit b, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hR : ofVec b * bInv = 1 := by
        dsimp [bInv]; rw [← coe_ofVecUnit b, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc ((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q) * bInv
          = bInv * ofVec b * (((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q) *
              bInv) := by rw [hL, one_mul]
        _ = bInv * (ofVec b * ((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q)) *
              bInv := by simp only [mul_assoc]
        _ = ((commFactor q a b ^ m)⁻¹ : kˣ).1 • (bInv * (((ofVecUnit a ^ m :
              (QuantumTorus k q)ˣ) : QuantumTorus k q) * ofVec b) * bInv) := by
            rw [h1, mul_smul_comm, smul_mul_assoc, smul_smul, ← Units.val_mul, inv_mul_cancel,
              Units.val_one, one_smul, mul_assoc]
        _ = ((commFactor q a b ^ (-m) : kˣ) : k) • (bInv *
              ((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q)) := by
            rw [zpow_neg, mul_assoc, mul_assoc _ (ofVec b), hR, mul_one]
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ← mul_assoc, ih, smul_mul_assoc,
      mul_assoc, hinv, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add,
      show m * -(l : ℤ) + -m = m * (-(l : ℤ) + -1) by ring, mul_assoc]

private lemma exists_unit_ofVecUnit_zpow {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (a : Fin n → ℤ) (m : ℤ) :
    ∃ c : kˣ, ((ofVecUnit a ^ m : (QuantumTorus k q)ˣ) : QuantumTorus k q) =
      (c : k) • ofVec (m • a) := by
  induction m using Int.induction_on with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    rw [zpow_add_one, Units.val_mul, hc, smul_mul_assoc, coe_ofVecUnit, ofVec_mul_ofVec, smul_smul,
      ← Units.val_mul, add_smul, one_smul]
    exact ⟨c * torusBilin q ((m : ℤ) • a) a, rfl⟩
  | pred m ih =>
    obtain ⟨c, hc⟩ := ih
    let aInv : QuantumTorus k q :=
      (((ofVecUnit a : (QuantumTorus k q)ˣ)⁻¹ : (QuantumTorus k q)ˣ) : QuantumTorus k q)
    have hinv : aInv = ((torusBilin q (-a) a)⁻¹ : kˣ).1 • ofVec (-a) := by
      have hL : aInv * ofVec a = 1 := by
        dsimp [aInv]; rw [← coe_ofVecUnit a, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h1 : (ofVec a : QuantumTorus k q) *
          (((torusBilin q (-a) a)⁻¹ : kˣ).1 • ofVec (-a)) = 1 := by
        rw [mul_smul_comm, ofVec_mul_ofVec, add_neg_cancel, ofVec_zero, smul_smul,
          ← Units.val_mul, torusBilin_neg_left, torusBilin_neg_right, inv_inv, mul_inv_cancel,
          Units.val_one, one_smul]
      rw [← mul_one aInv, ← h1, ← mul_assoc, hL, one_mul]
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, hc]
    change ∃ c_1 : kˣ, (c : k) • ofVec ((-(m : ℤ)) • a) * aInv = _
    rw [hinv, smul_mul_assoc, mul_smul_comm, ofVec_mul_ofVec, smul_smul, smul_smul,
      show (-(m : ℤ)) • a + -a = (-(m : ℤ) + -1) • a by rw [add_smul]; simp]
    exact ⟨c * (torusBilin q (-a) a)⁻¹ * torusBilin q ((-(m : ℤ)) • a) (-a),
      by simp only [Units.val_mul, mul_assoc]⟩

private lemma exists_unit_list_foldr {k : Type u} [CommRing k] {n r : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (v : Fin r → (Fin n → ℤ)) :
    ∀ (L : List (Fin r)) (_ : L.Nodup) (u : Fin r → ℤ),
      ∃ c : kˣ,
        L.foldr (fun i acc ↦
            ((ofVecUnit (v i) ^ u i : (QuantumTorus k q)ˣ) : QuantumTorus k q) * acc) 1 =
          (c : k) • ofVec (∑ i ∈ L.toFinset, u i • v i)
  | [], _, _ => ⟨1, by simp⟩
  | a :: t, hL, u => by
    obtain ⟨hat, ht_nodup⟩ := List.nodup_cons.mp hL
    have hat' : a ∉ t.toFinset := by simpa [List.mem_toFinset] using hat
    obtain ⟨ct, hct⟩ := exists_unit_list_foldr (k := k) (q := q) v t ht_nodup u
    obtain ⟨ca, hca⟩ := exists_unit_ofVecUnit_zpow (k := k) (q := q) (v a) (u a)
    simp only [List.foldr_cons, hca, hct, smul_mul_assoc, mul_smul_comm, ofVec_mul_ofVec,
      smul_smul, ← Units.val_mul, List.toFinset_cons, Finset.sum_insert hat']
    exact ⟨ca * ct * torusBilin q (u a • v a) (∑ i ∈ t.toFinset, u i • v i),
      by simp only [Units.val_mul]; ring_nf⟩

private lemma list_foldr_mul_ofVecUnit_right {k : Type u} [CommRing k] {n r : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (v : Fin r → (Fin n → ℤ))
    (qr : Matrix (Fin r) (Fin r) kˣ) (hqr : ∀ i j : Fin r, qr i j = commFactor q (v i) (v j))
    (a : Fin r) (u₁ u₂ : Fin r → ℤ) :
    ∀ (L : List (Fin r)), L.Pairwise (· < ·) → (∀ j ∈ L, a < j) →
      L.foldr (fun i acc ↦
          ((ofVecUnit (v i) ^ u₁ i : (QuantumTorus k q)ˣ) : QuantumTorus k q) * acc) 1 *
        ((ofVecUnit (v a) ^ u₂ a : (QuantumTorus k q)ˣ) : QuantumTorus k q) =
        ((∏ j ∈ L.toFinset, qr j a ^ (u₁ j * u₂ a) : kˣ) : k) •
          (((ofVecUnit (v a) ^ u₂ a : (QuantumTorus k q)ˣ) : QuantumTorus k q) *
            L.foldr (fun i acc ↦
              ((ofVecUnit (v i) ^ u₁ i : (QuantumTorus k q)ˣ) : QuantumTorus k q) * acc) 1)
  | [], _, _ => by simp
  | b :: s, hLp, hgt => by
    simp only [List.pairwise_cons] at hLp
    have hbs : b ∉ s.toFinset := fun h ↦ (lt_irrefl b) (hLp.1 b (List.mem_toFinset.mp h))
    have hs : ∀ j ∈ s, a < j := fun j hj ↦ hgt j (List.mem_cons_of_mem b hj)
    simp only [List.foldr_cons, mul_assoc,
      list_foldr_mul_ofVecUnit_right v qr hqr a u₁ u₂ s hLp.2 hs, mul_smul_comm]
    rw [← mul_assoc ((ofVecUnit (v b) ^ u₁ b : (QuantumTorus k q)ˣ) : QuantumTorus k q),
      ofVecUnit_zpow_mul_zpow (v b) (v a) (u₁ b) (u₂ a), ← hqr b a, smul_mul_assoc,
      smul_smul, ← Units.val_mul, List.toFinset_cons, Finset.prod_insert hbs, mul_assoc]
    congr 2; exact mul_comm _ _

private lemma list_foldr_pairwise_mul {k : Type u} [CommRing k] {n r : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (v : Fin r → (Fin n → ℤ))
    (qr : Matrix (Fin r) (Fin r) kˣ)
    (hqr : ∀ i j : Fin r, qr i j = commFactor q (v i) (v j)) :
    ∀ (L : List (Fin r)), L.Pairwise (· < ·) → ∀ (u₁ u₂ : Fin r → ℤ),
      L.foldr (fun i acc ↦
          ((ofVecUnit (v i) ^ u₁ i : (QuantumTorus k q)ˣ) : QuantumTorus k q) * acc) 1 *
        L.foldr (fun i acc ↦
          ((ofVecUnit (v i) ^ u₂ i : (QuantumTorus k q)ˣ) : QuantumTorus k q) * acc) 1 =
        ((∏ i ∈ L.toFinset, ∏ j ∈ L.toFinset,
          if j < i then qr i j ^ (u₁ i * u₂ j) else 1 : kˣ) : k) •
          L.foldr (fun i acc ↦
            ((ofVecUnit (v i) ^ (u₁ i + u₂ i) : (QuantumTorus k q)ˣ) : QuantumTorus k q) * acc) 1
  | [], _, _, _ => by simp
  | a :: t, hL, u₁, u₂ => by
    simp only [List.pairwise_cons] at hL
    have hat : a ∉ t.toFinset := fun h ↦ (lt_irrefl a) (hL.1 a (List.mem_toFinset.mp h))
    simp only [List.foldr_cons, mul_assoc]
    rw [← mul_assoc (t.foldr (fun i acc ↦
        ((ofVecUnit (v i) ^ u₁ i : (QuantumTorus k q)ˣ) : QuantumTorus k q) * acc) 1),
      list_foldr_mul_ofVecUnit_right v qr hqr a u₁ u₂ t hL.2 hL.1, smul_mul_assoc, mul_smul_comm]
    conv_lhs => rhs; rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← zpow_add, mul_assoc]
    rw [list_foldr_pairwise_mul v qr hqr t hL.2 u₁ u₂, mul_smul_comm, smul_smul, ← Units.val_mul]
    have hfirst :
        (∏ j ∈ insert a t.toFinset, if j < a then qr a j ^ (u₁ a * u₂ j) else 1) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · simp
        · simp [not_lt.mpr (hL.1 j (List.mem_toFinset.mp hjt)).le]
    have hrest :
        (∏ i ∈ t.toFinset, ∏ j ∈ insert a t.toFinset,
          if j < i then qr i j ^ (u₁ i * u₂ j) else 1) =
          (∏ j ∈ t.toFinset, qr j a ^ (u₁ j * u₂ a)) *
            ∏ i ∈ t.toFinset, ∏ j ∈ t.toFinset,
              if j < i then qr i j ^ (u₁ i * u₂ j) else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hai : a < i := hL.1 i (List.mem_toFinset.mp hi)
      rw [Finset.prod_insert hat, ite_eq_left_iff.mpr (fun h ↦ absurd hai h)]
    rw [List.toFinset_cons, Finset.prod_insert hat, hfirst, one_mul, hrest]

private def basisSubtorusHom {k : Type u} [Field k] {n r : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (v : Fin r → (Fin n → ℤ))
    (qr : Matrix (Fin r) (Fin r) kˣ) (hqr : ∀ i j : Fin r, qr i j = commFactor q (v i) (v j)) :
    QuantumTorus k qr →ₐ[k] QuantumTorus k q :=
  let orderedProd : (Fin r → ℤ) → QuantumTorus k q := fun u ↦
    (List.finRange r).foldr (fun i acc ↦
      ((ofVecUnit (v i) ^ u i : (QuantumTorus k q)ˣ) : QuantumTorus k q) * acc) 1
  have hord0 : orderedProd 0 = 1 := by
    have hfold : ∀ L : List (Fin r),
        L.foldr (fun _ acc ↦ (1 : QuantumTorus k q) * acc) 1 = 1 :=
      fun L ↦ by induction L with | nil => rfl | cons _ _ ih => exact (one_mul _).trans ih
    dsimp only [orderedProd]; simp only [Pi.zero_apply, zpow_zero, Units.val_one]
    exact hfold (List.finRange r)
  have hord_mul : ∀ u₁ u₂ : Fin r → ℤ,
      orderedProd u₁ * orderedProd u₂ = (torusBilin qr u₁ u₂ : k) • orderedProd (u₁ + u₂) := by
    intro u₁ u₂
    simpa [orderedProd, torusBilin] using list_foldr_pairwise_mul v qr hqr
      (List.finRange r) (List.pairwise_lt_finRange r) u₁ u₂
  liftVec orderedProd hord0 hord_mul

private lemma basisSubtorusHom_ofVec {k : Type u} [Field k] {n r : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (v : Fin r → (Fin n → ℤ))
    (qr : Matrix (Fin r) (Fin r) kˣ) (hqr : ∀ i j : Fin r, qr i j = commFactor q (v i) (v j))
    (u : Fin r → ℤ) :
    ∃ c : kˣ, basisSubtorusHom v qr hqr (ofVec u) = (c : k) • ofVec (∑ i : Fin r, u i • v i) := by
  simpa [basisSubtorusHom] using
    exists_unit_list_foldr (k := k) (q := q) v (List.finRange r) (List.nodup_finRange r) u

private lemma exists_skewLaurent_equiv_of_basis {k : Type u} [Field k] {n r : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (v : Fin r → (Fin n → ℤ)) (β : Fin n → ℤ)
    (qr : Matrix (Fin r) (Fin r) kˣ) (hqr : ∀ i j : Fin r, qr i j = commFactor q (v i) (v j))
    (scaleβ : Fin r → kˣ) (hscaleβ : ∀ i : Fin r, scaleβ i = commFactor q β (v i))
    (eτ : QuantumTorus k qr ≃ₐ[k] QuantumTorus k qr)
    (heτ : ∀ u : Fin r → ℤ, eτ (ofVec u) = ((∏ i : Fin r, scaleβ i ^ u i : kˣ) : k) • ofVec u)
    (eCoord : ((Fin r → ℤ) × ℤ) ≃ (Fin n → ℤ))
    (hCoord : ∀ u z, eCoord (u, z) = (∑ i : Fin r, u i • v i) + z • β)
    (hZ_zero : ∀ w : Fin n → ℤ,
      (∀ g : Fin n → ℤ, torusBilin q g w = torusBilin q w g) → (eCoord.symm w).2 = 0) :
    ∃ Φ : OreExtension.SkewLaurent eτ ≃ₐ[k] QuantumTorus k q,
      ∀ t ∈ Subalgebra.center k (QuantumTorus k q),
        ∃ s ∈ Subalgebra.center k (QuantumTorus k qr), Φ (OreExtension.SkewLaurent.C s) = t := by
  classical
  let fS := basisSubtorusHom v qr hqr
  let yU : (QuantumTorus k q)ˣ := ofVecUnit β
  have hcomm : ∀ a : QuantumTorus k qr,
      (yU : QuantumTorus k q) * fS a = fS (eτ a) * (yU : QuantumTorus k q) := by
    refine induction_ofVec (by simp) (fun u ↦ ?_)
      (fun x y hx hy ↦ by simp only [map_add, mul_add, add_mul, hx, hy])
      (fun c x hx ↦ by simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx])
    obtain ⟨cu, hcu⟩ := basisSubtorusHom_ofVec v qr hqr u
    have hβ_comm : commFactor q β (∑ i : Fin r, u i • v i) = ∏ i : Fin r, scaleβ i ^ u i := by
      have hadd : ∀ s : Finset (Fin r),
          commFactor q β (∑ i ∈ s, u i • v i) = ∏ i ∈ s, scaleβ i ^ u i := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp [commFactor_zero_right]
        | insert a s has ih =>
          rw [Finset.sum_insert has, Finset.prod_insert has, commFactor_add_right, ih,
            commFactor_zsmul_right, hscaleβ]
      exact hadd Finset.univ
    rw [heτ u, map_smul, hcu, mul_smul_comm, smul_mul_assoc,
      ofVecUnit_mul_ofVec β (∑ i : Fin r, u i • v i), hβ_comm, smul_comm (cu : k), smul_mul_assoc]
  let Φhom : OreExtension.SkewLaurent eτ →ₐ[k] QuantumTorus k q :=
    OreExtension.SkewLaurent.liftAlgHom fS yU hcomm
  have hΦC : ∀ x : QuantumTorus k qr, Φhom (OreExtension.SkewLaurent.C x) = fS x :=
    OreExtension.SkewLaurent.liftAlgHom_C fS yU hcomm
  have hex_Φ : ∀ (u : Fin r → ℤ) (z : ℤ),
      ∃ c : kˣ, Φhom (OreExtension.SkewLaurent.monomial z (ofVec u)) =
        (c : k) • ofVec (eCoord (u, z)) := fun u z ↦ by
    obtain ⟨cu, hcu⟩ := basisSubtorusHom_ofVec v qr hqr u
    obtain ⟨cz, hcz⟩ := exists_unit_ofVecUnit_zpow (k := k) (q := q) β z
    have hu1 : Units.map Φhom.toMonoidHom (OreExtension.SkewLaurent.yUnit (eτ := eτ)) = yU :=
      Units.ext (OreExtension.SkewLaurent.liftAlgHom_y fS yU hcomm)
    have hyz : Φhom ((OreExtension.SkewLaurent.yUnit (eτ := eτ) ^ z :
        (OreExtension.SkewLaurent eτ)ˣ) : OreExtension.SkewLaurent eτ) =
        ((yU ^ z : (QuantumTorus k q)ˣ) : QuantumTorus k q) := by
      change ((Units.map Φhom.toMonoidHom (OreExtension.SkewLaurent.yUnit (eτ := eτ) ^ z) :
        (QuantumTorus k q)ˣ) : QuantumTorus k q) = _
      rw [map_zpow, hu1]
    rw [← OreExtension.SkewLaurent.C_mul_yUnit_zpow, map_mul, hΦC, hyz, hcu, hcz, smul_mul_assoc,
      mul_smul_comm, ofVec_mul_ofVec, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      ← hCoord u z]
    exact ⟨cu * cz * torusBilin q (∑ i : Fin r, u i • v i) (z • β), rfl⟩
  let cΦ : (Fin r → ℤ) → ℤ → kˣ := fun u z ↦ (hex_Φ u z).choose
  have hcΦ : ∀ (u : Fin r → ℤ) (z : ℤ), Φhom (OreExtension.SkewLaurent.monomial z (ofVec u)) =
      (cΦ u z : k) • ofVec (eCoord (u, z)) := fun u z ↦ (hex_Φ u z).choose_spec
  let bwdLin : QuantumTorus k q →ₗ[k] OreExtension.SkewLaurent eτ :=
    (basisVec (k := k) (q := q)).constr k fun w ↦
      (((cΦ (eCoord.symm w).1 (eCoord.symm w).2)⁻¹ : kˣ) : k) •
        OreExtension.SkewLaurent.monomial (eCoord.symm w).2
          (ofVec (k := k) (q := qr) (eCoord.symm w).1)
  have hbwd_ofVec : ∀ w : Fin n → ℤ,
      bwdLin (ofVec w) = (((cΦ (eCoord.symm w).1 (eCoord.symm w).2)⁻¹ : kˣ) : k) •
        OreExtension.SkewLaurent.monomial (eCoord.symm w).2
          (ofVec (k := k) (q := qr) (eCoord.symm w).1) := fun w ↦ by
    rw [← basisVec_apply (k := k) (q := q), Module.Basis.constr_basis]
  have hbwd_mon : ∀ (z : ℤ) (a : QuantumTorus k qr),
      bwdLin (Φhom (OreExtension.SkewLaurent.monomial z a)) =
        OreExtension.SkewLaurent.monomial z a := fun z ↦
    induction_ofVec (by simp) (fun u ↦ by
      rw [hcΦ u z, map_smul, hbwd_ofVec, eCoord.symm_apply_apply, smul_smul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_smul])
      (fun x y hx hy ↦ by simp only [map_add] at hx hy ⊢; rw [hx, hy])
      (fun c x hx ↦ by simp only [map_smul] at hx ⊢; rw [hx])
  have hleft : Function.LeftInverse bwdLin Φhom := fun p ↦ by
    induction p using OreExtension.SkewLaurent.induction_on with
    | zero => simp
    | add z a p' _ _ ih => rw [map_add, map_add, hbwd_mon z a, ih]
  have hright : Function.RightInverse bwdLin Φhom :=
    induction_ofVec (by simp) (fun w ↦ by
      rw [hbwd_ofVec, map_smul, hcΦ, eCoord.apply_symm_apply, smul_smul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul])
      (fun x y hx hy ↦ by simp only [map_add, hx, hy])
      (fun c x hx ↦ by simp only [map_smul, hx])
  refine ⟨AlgEquiv.ofBijective Φhom ⟨hleft.injective, hright.surjective⟩, fun t ht ↦ ?_⟩
  have hsupp_Z : ∀ w ∈ t.support, ∀ g : Fin n → ℤ, torusBilin q g w = torusBilin q w g :=
    fun w hw g ↦ by
      let gU : QuantumTorus k q := ((ofVecUnit g : (QuantumTorus k q)ˣ) : QuantumTorus k q)
      let gInv : QuantumTorus k q :=
        (((ofVecUnit g : (QuantumTorus k q)ˣ)⁻¹ : (QuantumTorus k q)ˣ) : QuantumTorus k q)
      have hc : gU * t * gInv = t := by
        rw [Subalgebra.mem_center_iff.mp ht gU, mul_assoc, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, mul_one]
      have hlhs : (gU * t * gInv).coeff w = (commFactor q g w : k) * t.coeff w := by
        have hsum : gU * t * gInv =
            ∑ u ∈ t.support, (t.coeff u * (commFactor q g u : k)) • ofVec u := by
          conv_lhs => rw [← sum_support_ofVec t]; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [mul_smul_comm, smul_mul_assoc, conj_ofVec, smul_smul]; rfl
        rw [hsum, coeff_finset_sum, Finset.sum_eq_single w
          (fun u _ huw ↦ by simp [coeff_ofVec, huw]) (fun h ↦ (h hw).elim),
          coeff_smul, coeff_ofVec, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, mul_comm]
      have heq_coeff := congrArg (fun x : QuantumTorus k q ↦ x.coeff w) hc
      rw [hlhs] at heq_coeff
      have h1 : (commFactor q g w : k) = 1 :=
        mul_right_cancel₀ (mem_support_iff.mp hw) (heq_coeff.trans (one_mul _).symm)
      exact mul_inv_eq_one.mp (Units.val_injective h1 : torusBilin q g w * (torusBilin q w g)⁻¹ = 1)
  have hbwd_t : ∃ s : QuantumTorus k qr, bwdLin t = OreExtension.SkewLaurent.C s := by
    let s : QuantumTorus k qr := ∑ w ∈ t.support,
      (t.coeff w * (((cΦ (eCoord.symm w).1 0)⁻¹ : kˣ) : k)) • ofVec (eCoord.symm w).1
    refine ⟨s, ?_⟩
    rw [map_sum]; conv_lhs => rw [← sum_support_ofVec t, map_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [map_smul, hbwd_ofVec, hZ_zero w (hsupp_Z w hw),
      OreExtension.SkewLaurent.monomial_zero_left, map_smul, smul_smul]
  obtain ⟨s, hs⟩ := hbwd_t
  have hΦs' : Φhom (OreExtension.SkewLaurent.C s) = t := by
    calc Φhom (OreExtension.SkewLaurent.C s) = Φhom (bwdLin t) := by rw [← hs]
      _ = t := hright t
  have hsZ : s ∈ Subalgebra.center k (QuantumTorus k qr) := by
    rw [Subalgebra.mem_center_iff]; intro a
    apply OreExtension.SkewLaurent.C_injective (eτ := eτ)
    apply hleft.injective
    rw [hΦC (a * s), hΦC (s * a), map_mul, map_mul, (hΦC s).symm.trans hΦs']
    exact Subalgebra.mem_center_iff.mp ht _
  exact ⟨s, hsZ, hΦs'⟩

/-- **Rank-$(n-1)$ skew-Laurent splitting**: if `q` is a skew-symmetry matrix over a field `k`
with at least one entry $q_{lm}$ that is not a root of unity, then
$T = \mathcal{O}_{\mathbf{q}}((k^\times)^n)$ splits as a skew-Laurent extension
$S[y^{\pm 1}; \tau] \simeq T$ over a rank-$(n-1)$ multiparameter quantum torus
$S = \mathcal{O}_{\mathbf{r}}((k^\times)^{n-1})$ containing the image of $Z(T)$, with
$Q(S) \otimes_k Q(S)^{\mathrm{op}}$ left Noetherian. -/
theorem exists_skewLaurent_equiv_of_not_isRootOfUnity {k : Type u} [Field k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (hq : IsSkewParamMatrix q)
    (hn : ∃ l m : Fin n, ∀ c : ℕ, 0 < c → q l m ^ c ≠ 1) :
    ∃ (r : ℕ) (qr : Matrix (Fin r) (Fin r) kˣ)
      (eτ : QuantumTorus k qr ≃ₐ[k] QuantumTorus k qr)
      (Φ : OreExtension.SkewLaurent eτ ≃ₐ[k] QuantumTorus k q),
      r + 1 = n ∧ IsSkewParamMatrix qr ∧
        (∀ t ∈ Subalgebra.center k (QuantumTorus k q),
          ∃ s ∈ Subalgebra.center k (QuantumTorus k qr), Φ (OreExtension.SkewLaurent.C s) = t) ∧
        IsNoetherianRing (GoldieQuotient (QuantumTorus k qr) ⊗[k]
          (GoldieQuotient (QuantumTorus k qr))ᵐᵒᵖ) := by
  classical
  obtain ⟨l, m, hlm⟩ := hn
  have hlm_z : ∀ c : ℤ, c ≠ 0 → q l m ^ c ≠ 1 := fun c hc ↦ by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hpow := hlm (-c).toNat (by omega)
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg] at hpow
      exact fun heq ↦ hpow (by rw [heq, inv_one])
    · have hpow := hlm c.toNat (by omega)
      rwa [← zpow_natCast, Int.toNat_of_nonneg (by omega)] at hpow
  let ΓZ : AddSubgroup (Fin n → ℤ) :=
    { carrier := { γ | ∀ v : Fin n → ℤ, torusBilin q γ v = torusBilin q v γ }
      zero_mem' := fun v ↦ by simp
      add_mem' := fun {a b} ha hb v ↦ by rw [torusBilin_add_left, torusBilin_add_right, ha v, hb v]
      neg_mem' := fun {a} ha v ↦ by rw [torusBilin_neg_left, torusBilin_neg_right, ha v] }
  let Γsat : Submodule ℤ (Fin n → ℤ) :=
    { carrier := { γ | ∃ c : ℤ, c ≠ 0 ∧ c • γ ∈ ΓZ }
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := fun {a b} ⟨c₁, hc₁, ha⟩ ⟨c₂, hc₂, hb⟩ ↦ ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by
        rw [smul_add, mul_comm c₁ c₂, mul_smul, mul_comm c₂ c₁, mul_smul]
        exact ΓZ.add_mem (ΓZ.zsmul_mem ha c₂) (ΓZ.zsmul_mem hb c₁)⟩
      smul_mem' := fun c {a} ⟨d, hd, ha⟩ ↦ ⟨d, hd, by rw [smul_comm]; exact ΓZ.zsmul_mem ha c⟩ }
  let Qmod := (Fin n → ℤ) ⧸ Γsat
  have _ : Module.Finite ℤ Qmod := Module.Finite.quotient ℤ Γsat
  have _ : Module.IsTorsionFree ℤ Qmod := ⟨fun c hc x₁ x₂ hce ↦ by
    obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective Γsat x₁
    obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective Γsat x₂
    have hdiff : c • (y₁ - y₂) ∈ Γsat := (Submodule.Quotient.mk_eq_zero Γsat).mp <| by
      rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub, smul_sub, sub_eq_zero]; exact hce
    obtain ⟨d, hd, hdc⟩ := hdiff
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    exact ⟨d * c, mul_ne_zero hd hc.ne_zero, by rwa [mul_smul]⟩⟩
  have _ : Nontrivial Qmod := ⟨⟨Submodule.Quotient.mk (Pi.single l 1), 0, fun heq ↦ by
    obtain ⟨c, hc, hc_mem⟩ := (Submodule.Quotient.mk_eq_zero Γsat).mp heq
    have hc_eq : commFactor q (c • Pi.single l 1) (Pi.single m 1) = 1 := by
      rw [commFactor, hc_mem (Pi.single m 1), mul_inv_cancel]
    rw [commFactor_zsmul_left, commFactor_single_single hq] at hc_eq; exact hlm_z c hc hc_eq⟩⟩
  obtain ⟨mQ, bQ⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Qmod)
  have hmQ_pos : 0 < mQ := by
    by_contra hm0; have hm0' : mQ = 0 := by omega
    subst hm0'; have _ : Subsingleton Qmod := bQ.repr.injective.subsingleton
    exact false_of_nontrivial_of_subsingleton Qmod
  let ψ : (Fin n → ℤ) →ₗ[ℤ] ℤ := (bQ.coord ⟨0, hmQ_pos⟩).comp (Submodule.mkQ Γsat)
  have hψ_vanish : ∀ γ ∈ ΓZ, ψ γ = 0 := fun γ hγ ↦ by
    change bQ.coord ⟨0, hmQ_pos⟩ (Submodule.Quotient.mk γ) = 0
    rw [(Submodule.Quotient.mk_eq_zero Γsat).mpr ⟨1, one_ne_zero, by simpa using hγ⟩, map_zero]
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → ℤ, ψ β = 1 := by
    obtain ⟨β, hβQ⟩ := Submodule.Quotient.mk_surjective Γsat (bQ ⟨0, hmQ_pos⟩)
    refine ⟨β, ?_⟩
    change (bQ.repr (Submodule.Quotient.mk β)) ⟨0, hmQ_pos⟩ = 1
    rw [hβQ, Module.Basis.repr_self, Finsupp.single_eq_same]
  let Γ' : Submodule ℤ (Fin n → ℤ) := LinearMap.ker ψ
  have hker : ∀ x : Fin n → ℤ, x - ψ x • β ∈ Γ' := fun x ↦ by
    rw [LinearMap.mem_ker, map_sub, map_smul, hβ, smul_eq_mul, mul_one, sub_self]
  obtain ⟨r, b'⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) Γ'
  let v : Fin r → (Fin n → ℤ) := fun i ↦ (b' i).1
  have hcoe : ∀ f : Fin r → Γ',
      (∑ i : Fin r, f i : Γ').1 = ∑ i : Fin r, (f i : Fin n → ℤ) := fun _ ↦ by simp
  let eCoord : ((Fin r → ℤ) × ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun p ↦ (∑ i : Fin r, p.1 i • v i) + p.2 • β
      invFun := fun x ↦ (b'.repr ⟨x - ψ x • β, hker x⟩, ψ x)
      left_inv := fun p ↦ by
        have hψ_sum : ψ ((∑ i : Fin r, p.1 i • v i) + p.2 • β) = p.2 := by
          rw [map_add, map_sum, Finset.sum_eq_zero fun j _ ↦ by
            rw [map_smul, LinearMap.mem_ker.mp (b' j).2, smul_zero], zero_add, map_smul, hβ,
            smul_eq_mul, mul_one]
        have hsub : (⟨((∑ i : Fin r, p.1 i • v i) + p.2 • β) -
            ψ ((∑ i : Fin r, p.1 i • v i) + p.2 • β) • β, hker _⟩ : Γ') =
            ∑ i : Fin r, p.1 i • b' i := Subtype.ext <| by
          change (((∑ i : Fin r, p.1 i • v i) + p.2 • β) -
              ψ ((∑ i : Fin r, p.1 i • v i) + p.2 • β) • β) = (∑ i : Fin r, p.1 i • b' i : Γ').1
          rw [hψ_sum, add_sub_cancel_right, hcoe]; rfl
        refine Prod.ext (funext fun i ↦ ?_) hψ_sum
        change b'.coord i ⟨_, hker _⟩ = p.1 i
        rw [hsub, map_sum, Finset.sum_eq_single i
          (fun j _ hj ↦ by rw [map_smul, b'.coord_apply, Module.Basis.repr_self]; simp [hj])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        rw [map_smul, b'.coord_apply, Module.Basis.repr_self]; simp
      right_inv := fun x ↦ by
        have hs := congrArg Subtype.val (b'.sum_repr ⟨x - ψ x • β, hker x⟩)
        rw [hcoe] at hs; simp only [SetLike.val_smul] at hs
        change (∑ i : Fin r, b'.repr ⟨x - ψ x • β, hker x⟩ i • v i) + ψ x • β = x
        change (∑ i : Fin r, b'.repr ⟨x - ψ x • β, hker x⟩ i • v i) = x - ψ x • β at hs
        rw [hs, sub_add_cancel]
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_add,
          Finset.smul_sum, mul_smul]; rfl }
  let eFin : (Fin (r + 1) → ℤ) ≃ₗ[ℤ] ((Fin r → ℤ) × ℤ) :=
    { toFun := fun f ↦ (Fin.init f, f (Fin.last r))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun f ↦ Fin.snoc_init_self f, right_inv := fun p ↦ by simp
      map_add' := fun _ _ ↦ Prod.ext (by ext i; simp [Fin.init]) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by ext i; simp [Fin.init]) rfl }
  have hr_eq : r + 1 = n := by simpa [Module.finrank_fin_fun] using (eFin.trans eCoord).finrank_eq
  let qr : Matrix (Fin r) (Fin r) kˣ := Matrix.of fun i j ↦ commFactor q (v i) (v j)
  have hqr_skew : IsSkewParamMatrix qr :=
    ⟨fun i ↦ commFactor_self q (v i), fun i j ↦ commFactor_symm q (v i) (v j)⟩
  let scaleβ : Fin r → kˣ := fun i ↦ commFactor q β (v i)
  let eτ := scaleAlgEquiv (k := k) (q := qr) scaleβ
  obtain ⟨Φ, hZ_sub⟩ := exists_skewLaurent_equiv_of_basis v β qr (fun _ _ ↦ rfl) scaleβ
    (fun _ ↦ rfl) eτ (scaleAlgEquiv_ofVec scaleβ) eCoord.toEquiv (fun _ _ ↦ rfl)
    fun w hw ↦ hψ_vanish w fun g ↦ (hw g).symm
  have hnoeth_env : IsNoetherianRing (GoldieQuotient (QuantumTorus k qr) ⊗[k]
      (GoldieQuotient (QuantumTorus k qr))ᵐᵒᵖ) := by
    let eQT := goldieQuotientAffineEquivTorus k qr
    let eQT_op : (GoldieQuotient (QuantumAffineSpace k qr))ᵐᵒᵖ ≃ₐ[k]
        (GoldieQuotient (QuantumTorus k qr))ᵐᵒᵖ :=
      { toFun := fun x ↦ MulOpposite.op (eQT x.unop)
        invFun := fun x ↦ MulOpposite.op (eQT.symm x.unop)
        left_inv := fun x ↦ MulOpposite.unop_injective (eQT.symm_apply_apply x.unop)
        right_inv := fun x ↦ MulOpposite.unop_injective (eQT.apply_symm_apply x.unop)
        map_mul' := fun x y ↦ MulOpposite.unop_injective (map_mul eQT y.unop x.unop)
        map_add' := fun x y ↦ MulOpposite.unop_injective (map_add eQT x.unop y.unop)
        commutes' := fun c ↦ MulOpposite.unop_injective (eQT.commutes c) }
    have _ : IsNoetherianRing (GoldieQuotient (QuantumAffineSpace k qr) ⊗[k]
        (GoldieQuotient (QuantumAffineSpace k qr))ᵐᵒᵖ) :=
      QuantumAffineSpace.isNoetherianRing_enveloping_goldieQuotient qr
    exact isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.congr eQT eQT_op).toRingEquiv
  exact ⟨r, qr, eτ, Φ, hr_eq, hqr_skew, hZ_sub, hnoeth_env⟩

end SkewLaurentSplitting

end QuantumTorus

end QuantumGroup
