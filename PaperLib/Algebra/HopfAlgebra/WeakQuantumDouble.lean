module

public import PaperLib.Algebra.HopfAlgebra.WeakHopf
public import PaperLib.Algebra.HopfAlgebra.WeakComoduleAlgebra
public import PaperLib.Algebra.Bialgebra.SkewPairing
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Weak Skew-Pairings and Generalized Quantum Doubles of Weak Bicomodule Algebras

Over a commutative semiring (and commutative ring for quotient constructions) $R$, this module
develops skew-pairings between weak Hopf algebras and the generalized quantum double of a pair of
skew-paired weak bicomodule algebras:

1. **Weak skew-pairings**: `HopfAlgebra.IsWeakSkewPairing`, axiomatizing an $R$-bilinear form
   $p : U \to_R V \to_R R$ between weak Hopf algebras $U$ and $V$ whose left multiplication is dual
   to $\Delta_V$, whose right multiplication is dual to $\Delta_U^{\mathrm{op}}$, whose units are
   dual to the counits, and which is symmetric with respect to the weak antipodes; together with
   Sweedler sum formulas, non-existence of the zero skew-pairing on nontrivial weak Hopf algebras,
   and positive witnesses on $R$ and on the strictly non-Hopf weak Hopf algebra $R \times R$.
2. **Skew-paired bicomodule data and canonical structure maps**:
   `HopfAlgebra.SkewBicomodulePairing`, packaging a $(U_1, U_2)$-weak bicomodule algebra
   $R_{\mathrm{alg}}$, a $(V_1, V_2)$-weak bicomodule algebra $L_{\mathrm{alg}}$, weak
   skew-pairings $p_1 : U_1 \to_R V_1 \to_R R$ and $p_2 : U_2 \to_R V_2 \to_R R$, and a two-sided
   antipode inverse $S_{V_2}^{-1}$, together with the four canonical $R$-linear structure maps
   `iota₁`, `iota₂`, `alpha₁`, and `alpha₂`.
3. **Twisted pre-multiplication**: `SkewBicomodulePairing.doubleTwist` and
   `SkewBicomodulePairing.doubleMul` on $R_{\mathrm{alg}} \otimes_R L_{\mathrm{alg}}$,
   given on pure tensors by
   $(r \otimes l)(s \otimes m) = \sum p_1(s^{[-1]}, l^{[-1]})
   p_2(s^{[1]}, S_{V_2}^{-1}(l^{[1]})) \cdot (r s^{[0]}) \otimes (l^{[0]} m)$.
4. **Generalized quantum double quotient**: `SkewBicomodulePairing.doubleRelSubmodule` and
   `HopfAlgebra.GeneralizedQuantumDouble`, with canonical generator map `mk`, distinguished unit
   `one`, balancing relations `mk_iota₁_eq_alpha₁` and `mk_iota₂_eq_alpha₂`, and universal
   lifting property `lift`.
5. **Non-vacuity witnesses**: `SkewBicomodulePairing.self` on $R$ (where `doubleRelSubmodule`
   is $\bot$ and `doubleMul` reduces to ordinary multiplication on $R \otimes_R R$) and
   `SkewBicomodulePairing.prodSelf` on $R \times R$ (where `doubleRelSubmodule ≠ ⊥` over any
   nontrivial commutative ring $R$).

## Main declarations

- `HopfAlgebra.IsWeakSkewPairing`, `HopfAlgebra.isWeakSkewPairing_iff`,
  `HopfAlgebra.IsWeakSkewPairing.pair_mul_left_sum`,
  `HopfAlgebra.IsWeakSkewPairing.pair_mul_right_sum`,
  `HopfAlgebra.not_isWeakSkewPairing_zero`, `HopfAlgebra.isWeakSkewPairing_mul_self`,
  `HopfAlgebra.prodSelfPairing`, `HopfAlgebra.isWeakSkewPairing_prodSelf`.
- `HopfAlgebra.SkewBicomodulePairing`, `HopfAlgebra.SkewBicomodulePairing.iota₁`,
  `HopfAlgebra.SkewBicomodulePairing.iota₂`, `HopfAlgebra.SkewBicomodulePairing.alpha₁`,
  `HopfAlgebra.SkewBicomodulePairing.alpha₂`,
  `HopfAlgebra.SkewBicomodulePairing.bicoactR`,
  `HopfAlgebra.SkewBicomodulePairing.bicoactL`,
  `HopfAlgebra.SkewBicomodulePairing.doubleTwist`,
  `HopfAlgebra.SkewBicomodulePairing.doubleMul`,
  `HopfAlgebra.SkewBicomodulePairing.doubleMul_tmul_eq`.
- `HopfAlgebra.SkewBicomodulePairing.doubleRelSubmodule`,
  `HopfAlgebra.GeneralizedQuantumDouble`, `HopfAlgebra.GeneralizedQuantumDouble.mk`,
  `HopfAlgebra.GeneralizedQuantumDouble.one`,
  `HopfAlgebra.GeneralizedQuantumDouble.mk_iota₁_eq_alpha₁`,
  `HopfAlgebra.GeneralizedQuantumDouble.mk_iota₂_eq_alpha₂`,
  `HopfAlgebra.GeneralizedQuantumDouble.lift`.
- `HopfAlgebra.SkewBicomodulePairing.self`, `HopfAlgebra.SkewBicomodulePairing.prodSelf`,
  `HopfAlgebra.SkewBicomodulePairing.doubleRelSubmodule_self`,
  `HopfAlgebra.SkewBicomodulePairing.doubleRelSubmodule_prodSelf_ne_bot`.
-/

public section

universe u v₁ v₂ v₃ v₄ w₁ w₂

open Coalgebra TensorProduct

namespace HopfAlgebra

/-! ### 1. Weak Skew-Pairings -/

section WeakSkewPairing

variable {R : Type u} {U : Type v₁} {V : Type v₂}
  [CommSemiring R] [Semiring U] [WeakHopfAlgebra R U] [Semiring V] [WeakHopfAlgebra R V]

/-- A skew-pairing between weak Hopf algebras $U$ and $V$ over a commutative semiring $R$: an
$R$-bilinear map $p : U \to_R V \to_R R$ satisfying left and skew-right multiplication duality,
unit-counit duality, and antipode symmetry $p(S_U(u), v) = p(u, S_V(v))$. -/
structure IsWeakSkewPairing (p : U →ₗ[R] V →ₗ[R] R) : Prop where
  /-- Left multiplication duality:
  $p(u_1 u_2, v) = (p \otimes p)(u_1 \otimes u_2, \Delta_V(v))$. -/
  pair_mul_left (u₁ u₂ : U) (v : V) :
    p (u₁ * u₂) v = Bialgebra.tensorPairing p p (u₁ ⊗ₜ[R] u₂) (comul (R := R) v)
  /-- Skew right multiplication duality:
  $p(u, v_1 v_2) = (p \otimes p)(\Delta_U(u), v_2 \otimes v_1)$. -/
  pair_mul_right (u : U) (v₁ v₂ : V) :
    p u (v₁ * v₂) = Bialgebra.tensorPairing p p (comul (R := R) u) (v₂ ⊗ₜ[R] v₁)
  /-- Left unit-counit duality: $p(1_U, v) = \varepsilon_V(v)$. -/
  pair_one_left (v : V) : p 1 v = counit (R := R) v
  /-- Right unit-counit duality: $p(u, 1_V) = \varepsilon_U(u)$. -/
  pair_one_right (u : U) : p u 1 = counit (R := R) u
  /-- Antipode symmetry: $p(S_U(u), v) = p(u, S_V(v))$. -/
  pair_antipode (u : U) (v : V) :
    p (WeakHopfAlgebra.antipode R u) v = p u (WeakHopfAlgebra.antipode R v)

/-- Characterization of `IsWeakSkewPairing` by its five defining identities. -/
theorem isWeakSkewPairing_iff (p : U →ₗ[R] V →ₗ[R] R) :
    IsWeakSkewPairing p ↔
      (∀ (u₁ u₂ : U) (v : V),
        p (u₁ * u₂) v = Bialgebra.tensorPairing p p (u₁ ⊗ₜ[R] u₂) (comul (R := R) v)) ∧
      (∀ (u : U) (v₁ v₂ : V),
        p u (v₁ * v₂) = Bialgebra.tensorPairing p p (comul (R := R) u) (v₂ ⊗ₜ[R] v₁)) ∧
      (∀ v : V, p 1 v = counit (R := R) v) ∧
      (∀ u : U, p u 1 = counit (R := R) u) ∧
      (∀ (u : U) (v : V),
        p (WeakHopfAlgebra.antipode R u) v = p u (WeakHopfAlgebra.antipode R v)) :=
  ⟨fun h => ⟨h.pair_mul_left, h.pair_mul_right, h.pair_one_left, h.pair_one_right,
      h.pair_antipode⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- Sweedler sum form of left multiplication duality for a weak skew-pairing. -/
theorem IsWeakSkewPairing.pair_mul_left_sum {p : U →ₗ[R] V →ₗ[R] R} (hp : IsWeakSkewPairing p)
    {ι : Type*} (u₁ u₂ : U) {v : V} (repr : Coalgebra.Repr R v ι) :
    p (u₁ * u₂) v = ∑ i ∈ repr.index, p u₁ (repr.left i) * p u₂ (repr.right i) := by
  rw [hp.pair_mul_left, ← repr.eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => Bialgebra.tensorPairing_tmul p p _ _ _ _

/-- Sweedler sum form of skew right multiplication duality for a weak skew-pairing. -/
theorem IsWeakSkewPairing.pair_mul_right_sum {p : U →ₗ[R] V →ₗ[R] R} (hp : IsWeakSkewPairing p)
    {ι : Type*} {u : U} (repr : Coalgebra.Repr R u ι) (v₁ v₂ : V) :
    p u (v₁ * v₂) = ∑ i ∈ repr.index, p (repr.left i) v₂ * p (repr.right i) v₁ := by
  rw [hp.pair_mul_right, ← repr.eq, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Bialgebra.tensorPairing_tmul p p _ _ _ _

/-- Over any nontrivial weak Hopf algebra $V$, the zero bilinear form $0 : U \to_R V \to_R R$ is
not a weak skew-pairing. -/
theorem not_isWeakSkewPairing_zero [Nontrivial V] :
    ¬ IsWeakSkewPairing (0 : U →ₗ[R] V →ₗ[R] R) := by
  intro h
  have hc : counit (R := R) (A := V) = 0 := by ext v; exact (h.pair_one_left v).symm
  have hzero : ∀ v : V, v = 0 := fun v => by
    have h0 := congr_arg (TensorProduct.lid R V) (Coalgebra.rTensor_counit_comul (R := R) v)
    rw [hc] at h0
    simpa using h0.symm
  obtain ⟨v, w, hvw⟩ := exists_pair_ne V
  exact hvw ((hzero v).trans (hzero w).symm)

end WeakSkewPairing

section WeakSkewPairingWitnesses

variable (R : Type u) [CommSemiring R]

/-- Scalar multiplication `LinearMap.mul R R` is a weak skew-pairing on $R$ viewed as a weak Hopf
algebra via `WeakHopfAlgebra.ofHopfAlgebra R R`. -/
theorem isWeakSkewPairing_mul_self :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    IsWeakSkewPairing (LinearMap.mul R R) := by
  let _ := WeakHopfAlgebra.ofHopfAlgebra R R
  refine ⟨?_, ?_, fun _ => by simp, fun _ => by simp, fun _ _ => rfl⟩
  · intro u₁ u₂ v
    simp only [CommSemiring.comul_apply, Bialgebra.tensorPairing_tmul, LinearMap.mul_apply',
      mul_one, mul_assoc]
  · intro u v₁ v₂
    simp only [CommSemiring.comul_apply, Bialgebra.tensorPairing_tmul, LinearMap.mul_apply',
      one_mul, mul_assoc, mul_comm v₂]

/-- The diagonal $R$-bilinear pairing $(a_1, b_1), (a_2, b_2) \mapsto a_1 a_2 + b_1 b_2$ on
$R \times R$. -/
def prodSelfPairing : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, add_mul]; ac_rfl)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add, mul_assoc])
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, mul_add]; ac_rfl)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add, mul_left_comm])

/-- Evaluation of `prodSelfPairing` on pairs. -/
@[simp]
theorem prodSelfPairing_apply (x y : R × R) :
    prodSelfPairing R x y = x.1 * y.1 + x.2 * y.2 := by
  rfl

/-- The diagonal pairing `prodSelfPairing R` is a weak skew-pairing on `WeakHopfAlgebra.prodSelf R`.
-/
theorem isWeakSkewPairing_prodSelf :
    let _ := WeakHopfAlgebra.prodSelf R
    IsWeakSkewPairing (prodSelfPairing R) := by
  let _ := WeakHopfAlgebra.prodSelf R
  refine ⟨?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨c, d⟩
    change (a₁ * a₂) * c + (b₁ * b₂) * d =
      Bialgebra.tensorPairing (prodSelfPairing R) (prodSelfPairing R)
        ((a₁, b₁) ⊗ₜ[R] (a₂, b₂))
        (((1 : R), (0 : R)) ⊗ₜ[R] (c, (0 : R)) + ((0 : R), (1 : R)) ⊗ₜ[R] ((0 : R), d))
    simp [mul_assoc]
  · rintro ⟨a, b⟩ ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
    change a * (c₁ * c₂) + b * (d₁ * d₂) =
      Bialgebra.tensorPairing (prodSelfPairing R) (prodSelfPairing R)
        (((1 : R), (0 : R)) ⊗ₜ[R] (a, (0 : R)) + ((0 : R), (1 : R)) ⊗ₜ[R] ((0 : R), b))
        ((c₂, d₂) ⊗ₜ[R] (c₁, d₁))
    simp [mul_comm, mul_left_comm]
  · rintro ⟨c, d⟩; simp [Prod.counit_apply]
  · rintro ⟨a, b⟩; simp [Prod.counit_apply]

end WeakSkewPairingWitnesses

/-! ### 2. Skew-Paired Bicomodule Datum and Canonical Structure Maps -/

/-- An admissible skew-paired bicomodule datum $(R_{\mathrm{alg}}, L_{\mathrm{alg}};
U_1, U_2, V_1, V_2; p_1, p_2)$ over a commutative semiring $R$: a $(U_1, U_2)$-weak bicomodule
algebra $R_{\mathrm{alg}}$, a $(V_1, V_2)$-weak bicomodule algebra $L_{\mathrm{alg}}$, weak
skew-pairings $p_1 : U_1 \to_R V_1 \to_R R$ and $p_2 : U_2 \to_R V_2 \to_R R$, and a two-sided
$R$-linear inverse $S_{V_2}^{-1}$ to the antipode of $V_2$. -/
structure SkewBicomodulePairing (R : Type u) (U₁ : Type v₁) (U₂ : Type v₂) (V₁ : Type v₃)
    (V₂ : Type v₄) (RAlg : Type w₁) (LAlg : Type w₂)
    [CommSemiring R] [Semiring U₁] [WeakHopfAlgebra R U₁] [Semiring U₂] [WeakHopfAlgebra R U₂]
    [Semiring V₁] [WeakHopfAlgebra R V₁] [Semiring V₂] [WeakHopfAlgebra R V₂]
    [Semiring RAlg] [Algebra R RAlg] [WeakLeftComoduleAlgebra R U₁ RAlg]
    [WeakRightComoduleAlgebra R U₂ RAlg] [WeakBicomoduleAlgebra R U₁ U₂ RAlg]
    [Semiring LAlg] [Algebra R LAlg] [WeakLeftComoduleAlgebra R V₁ LAlg]
    [WeakRightComoduleAlgebra R V₂ LAlg] [WeakBicomoduleAlgebra R V₁ V₂ LAlg] where
  /-- Left weak skew-pairing $p_1 : U_1 \to_R V_1 \to_R R$. -/
  p₁ : U₁ →ₗ[R] V₁ →ₗ[R] R
  /-- Proof that $p_1$ is a weak skew-pairing. -/
  hp₁ : IsWeakSkewPairing p₁
  /-- Right weak skew-pairing $p_2 : U_2 \to_R V_2 \to_R R$. -/
  p₂ : U₂ →ₗ[R] V₂ →ₗ[R] R
  /-- Proof that $p_2$ is a weak skew-pairing. -/
  hp₂ : IsWeakSkewPairing p₂
  /-- Two-sided $R$-linear inverse $S_{V_2}^{-1} : V_2 \to_R V_2$ to the antipode of $V_2$. -/
  antipodeInvV₂ : V₂ →ₗ[R] V₂
  /-- Right inverse law $S_{V_2} \circ S_{V_2}^{-1} = \mathrm{id}_{V_2}$. -/
  antipodeV₂_comp_inv : WeakHopfAlgebra.antipode R (W := V₂) ∘ₗ antipodeInvV₂ = LinearMap.id
  /-- Left inverse law $S_{V_2}^{-1} \circ S_{V_2} = \mathrm{id}_{V_2}$. -/
  inv_comp_antipodeV₂ : antipodeInvV₂ ∘ₗ WeakHopfAlgebra.antipode R (W := V₂) = LinearMap.id

namespace SkewBicomodulePairing

section StructureMaps

variable {R : Type u} {U₁ : Type v₁} {U₂ : Type v₂} {V₁ : Type v₃} {V₂ : Type v₄}
  {RAlg : Type w₁} {LAlg : Type w₂}
  [CommSemiring R] [Semiring U₁] [WeakHopfAlgebra R U₁] [Semiring U₂] [WeakHopfAlgebra R U₂]
  [Semiring V₁] [WeakHopfAlgebra R V₁] [Semiring V₂] [WeakHopfAlgebra R V₂]
  [Semiring RAlg] [Algebra R RAlg] [WeakLeftComoduleAlgebra R U₁ RAlg]
  [WeakRightComoduleAlgebra R U₂ RAlg] [WeakBicomoduleAlgebra R U₁ U₂ RAlg]
  [Semiring LAlg] [Algebra R LAlg] [WeakLeftComoduleAlgebra R V₁ LAlg]
  [WeakRightComoduleAlgebra R V₂ LAlg] [WeakBicomoduleAlgebra R V₁ V₂ LAlg]
  (D : SkewBicomodulePairing R U₁ U₂ V₁ V₂ RAlg LAlg)

/-- Pointwise right inverse law $S_{V_2}(S_{V_2}^{-1}(y)) = y$. -/
@[simp]
theorem antipodeV₂_antipodeInvV₂ (y : V₂) :
    WeakHopfAlgebra.antipode R (D.antipodeInvV₂ y) = y :=
  LinearMap.congr_fun D.antipodeV₂_comp_inv y

/-- Pointwise left inverse law $S_{V_2}^{-1}(S_{V_2}(y)) = y$. -/
@[simp]
theorem antipodeInvV₂_antipodeV₂ (y : V₂) :
    D.antipodeInvV₂ (WeakHopfAlgebra.antipode R y) = y :=
  LinearMap.congr_fun D.inv_comp_antipodeV₂ y

/-- The inverse antipode preserves the unit: $S_{V_2}^{-1}(1) = 1$. -/
@[simp]
theorem antipodeInvV₂_one : D.antipodeInvV₂ 1 = 1 := by
  calc
    D.antipodeInvV₂ 1 = D.antipodeInvV₂ (WeakHopfAlgebra.antipode R (1 : V₂)) := by
      rw [WeakHopfAlgebra.antipode_one]
    _ = 1 := D.antipodeInvV₂_antipodeV₂ 1

/-- Antipode cancellation under $p_2$: $p_2(S_{U_2}(u), S_{V_2}^{-1}(y)) = p_2(u, y)$. -/
@[simp]
theorem pair_antipodeInvV₂ (u : U₂) (y : V₂) :
    D.p₂ (WeakHopfAlgebra.antipode R u) (D.antipodeInvV₂ y) = D.p₂ u y := by
  rw [D.hp₂.pair_antipode, D.antipodeV₂_antipodeInvV₂]

/-- The first left-target structure map
$\iota_1 : V_1 \to_R L_{\mathrm{alg}}$, $x \mapsto \sum \varepsilon_{V_1}(1_L^{[-1]} x) \cdot
1_L^{[0]}$. -/
def iota₁ (_D : SkewBicomodulePairing R U₁ U₂ V₁ V₂ RAlg LAlg) : V₁ →ₗ[R] LAlg where
  toFun x :=
    TensorProduct.lid R LAlg
      (((counit (R := R) ∘ₗ LinearMap.mulRight R x).rTensor LAlg)
        (Coalgebra.LeftComodule.lcoact (R := R) (C := V₁) (1 : LAlg)))
  map_add' x y := by
    have hlin : counit (R := R) ∘ₗ LinearMap.mulRight R (x + y) =
        counit (R := R) ∘ₗ LinearMap.mulRight R x + counit (R := R) ∘ₗ LinearMap.mulRight R y := by
      ext v; simp [mul_add]
    rw [hlin, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
  map_smul' r x := by
    have hlin : counit (R := R) ∘ₗ LinearMap.mulRight R (r • x) =
        r • (counit (R := R) ∘ₗ LinearMap.mulRight R x) := by
      ext v; simp
    rw [hlin, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- Evaluation formula for `iota₁`. -/
theorem iota₁_apply (x : V₁) :
    D.iota₁ x = TensorProduct.lid R LAlg
      (((counit (R := R) ∘ₗ LinearMap.mulRight R x).rTensor LAlg)
        (Coalgebra.LeftComodule.lcoact (R := R) (C := V₁) (1 : LAlg))) := by
  rfl

/-- Sweedler sum formula for `iota₁`. -/
theorem iota₁_eq_sum {ι : Type*} (s : Finset ι) (v : ι → V₁) (l : ι → LAlg)
    (h : Coalgebra.LeftComodule.lcoact (R := R) (C := V₁) (1 : LAlg) =
      ∑ i ∈ s, v i ⊗ₜ[R] l i) (x : V₁) :
    D.iota₁ x = ∑ i ∈ s, counit (R := R) (v i * x) • l i := by
  rw [iota₁_apply, h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- The structure map $\iota_1$ preserves the unit: $\iota_1(1) = 1$. -/
@[simp]
theorem iota₁_one : D.iota₁ 1 = 1 := by
  rw [iota₁_apply]
  have hmul : counit (R := R) ∘ₗ LinearMap.mulRight R (1 : V₁) = counit (R := R) := by
    ext v; simp
  rw [hmul, Coalgebra.LeftComodule.lid_rTensor_counit_lcoact]

/-- The second right-source structure map
$\iota_2 : V_2 \to_R L_{\mathrm{alg}}$, $y \mapsto \sum \varepsilon_{V_2}(y\, 1_L^{[1]}) \cdot
1_L^{[0]}$. -/
def iota₂ (_D : SkewBicomodulePairing R U₁ U₂ V₁ V₂ RAlg LAlg) : V₂ →ₗ[R] LAlg where
  toFun y :=
    TensorProduct.rid R LAlg
      (((counit (R := R) ∘ₗ LinearMap.mulLeft R y).lTensor LAlg)
        (TauCeti.Comodule.coact (R := R) (C := V₂) (1 : LAlg)))
  map_add' y₁ y₂ := by
    have hlin : counit (R := R) ∘ₗ LinearMap.mulLeft R (y₁ + y₂) =
        counit (R := R) ∘ₗ LinearMap.mulLeft R y₁ + counit (R := R) ∘ₗ LinearMap.mulLeft R y₂ := by
      ext v; simp [add_mul]
    rw [hlin, LinearMap.lTensor_add, LinearMap.add_apply, map_add]
  map_smul' r y := by
    have hlin : counit (R := R) ∘ₗ LinearMap.mulLeft R (r • y) =
        r • (counit (R := R) ∘ₗ LinearMap.mulLeft R y) := by
      ext v; simp
    rw [hlin, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- Evaluation formula for `iota₂`. -/
theorem iota₂_apply (y : V₂) :
    D.iota₂ y = TensorProduct.rid R LAlg
      (((counit (R := R) ∘ₗ LinearMap.mulLeft R y).lTensor LAlg)
        (TauCeti.Comodule.coact (R := R) (C := V₂) (1 : LAlg))) := by
  rfl

/-- Sweedler sum formula for `iota₂`. -/
theorem iota₂_eq_sum {ι : Type*} (s : Finset ι) (l : ι → LAlg) (v : ι → V₂)
    (h : TauCeti.Comodule.coact (R := R) (C := V₂) (1 : LAlg) =
      ∑ i ∈ s, l i ⊗ₜ[R] v i) (y : V₂) :
    D.iota₂ y = ∑ i ∈ s, counit (R := R) (y * v i) • l i := by
  rw [iota₂_apply, h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- The structure map $\iota_2$ preserves the unit: $\iota_2(1) = 1$. -/
@[simp]
theorem iota₂_one : D.iota₂ 1 = 1 := by
  rw [iota₂_apply]
  have hmul : counit (R := R) ∘ₗ LinearMap.mulLeft R (1 : V₂) = counit (R := R) := by
    ext v; simp
  rw [hmul, TauCeti.Comodule.lTensor_counit_coact]
  simp

/-- The first pairing-induced structure map
$\alpha_1 : V_1 \to_R R_{\mathrm{alg}}$, $x \mapsto \sum p_1(1_R^{[-1]}, x) \cdot 1_R^{[0]}$. -/
def alpha₁ : V₁ →ₗ[R] RAlg where
  toFun x :=
    TensorProduct.lid R RAlg
      (((D.p₁.flip x).rTensor RAlg)
        (Coalgebra.LeftComodule.lcoact (R := R) (C := U₁) (1 : RAlg)))
  map_add' x y := by rw [map_add, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
  map_smul' r x := by
    rw [map_smul, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- Evaluation formula for `alpha₁`. -/
theorem alpha₁_apply (x : V₁) :
    D.alpha₁ x = TensorProduct.lid R RAlg
      (((D.p₁.flip x).rTensor RAlg)
        (Coalgebra.LeftComodule.lcoact (R := R) (C := U₁) (1 : RAlg))) := by
  rfl

/-- Sweedler sum formula for `alpha₁`. -/
theorem alpha₁_eq_sum {ι : Type*} (s : Finset ι) (u : ι → U₁) (r : ι → RAlg)
    (h : Coalgebra.LeftComodule.lcoact (R := R) (C := U₁) (1 : RAlg) =
      ∑ i ∈ s, u i ⊗ₜ[R] r i) (x : V₁) :
    D.alpha₁ x = ∑ i ∈ s, D.p₁ (u i) x • r i := by
  rw [alpha₁_apply, h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- The structure map $\alpha_1$ preserves the unit: $\alpha_1(1) = 1$. -/
@[simp]
theorem alpha₁_one : D.alpha₁ 1 = 1 := by
  rw [alpha₁_apply]
  have hp : D.p₁.flip 1 = counit (R := R) := by ext u; exact D.hp₁.pair_one_right u
  rw [hp, Coalgebra.LeftComodule.lid_rTensor_counit_lcoact]

/-- The second pairing-induced structure map
$\alpha_2 : V_2 \to_R R_{\mathrm{alg}}$, $y \mapsto \sum p_2(1_R^{[1]}, y) \cdot 1_R^{[0]}$. -/
def alpha₂ : V₂ →ₗ[R] RAlg where
  toFun y :=
    TensorProduct.rid R RAlg
      (((D.p₂.flip y).lTensor RAlg)
        (TauCeti.Comodule.coact (R := R) (C := U₂) (1 : RAlg)))
  map_add' y₁ y₂ := by rw [map_add, LinearMap.lTensor_add, LinearMap.add_apply, map_add]
  map_smul' r y := by
    rw [map_smul, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- Evaluation formula for `alpha₂`. -/
theorem alpha₂_apply (y : V₂) :
    D.alpha₂ y = TensorProduct.rid R RAlg
      (((D.p₂.flip y).lTensor RAlg)
        (TauCeti.Comodule.coact (R := R) (C := U₂) (1 : RAlg))) := by
  rfl

/-- Sweedler sum formula for `alpha₂`. -/
theorem alpha₂_eq_sum {ι : Type*} (s : Finset ι) (r : ι → RAlg) (u : ι → U₂)
    (h : TauCeti.Comodule.coact (R := R) (C := U₂) (1 : RAlg) =
      ∑ i ∈ s, r i ⊗ₜ[R] u i) (y : V₂) :
    D.alpha₂ y = ∑ i ∈ s, D.p₂ (u i) y • r i := by
  rw [alpha₂_apply, h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- The structure map $\alpha_2$ preserves the unit: $\alpha_2(1) = 1$. -/
@[simp]
theorem alpha₂_one : D.alpha₂ 1 = 1 := by
  rw [alpha₂_apply]
  have hp : D.p₂.flip 1 = counit (R := R) := by ext u; exact D.hp₂.pair_one_right u
  rw [hp, TauCeti.Comodule.lTensor_counit_coact]
  simp

/-! ### 3. Twisted Pre-Multiplication on $R_{\mathrm{alg}} \otimes_R L_{\mathrm{alg}}$ -/

/-- The combined two-sided coaction
$s \mapsto (\mathrm{id}_{U_1} \otimes \rho_{R_{\mathrm{alg}}})(\beta_{R_{\mathrm{alg}}}(s))$
on $R_{\mathrm{alg}}$. -/
def bicoactR (_D : SkewBicomodulePairing R U₁ U₂ V₁ V₂ RAlg LAlg) :
    RAlg →ₗ[R] U₁ ⊗[R] (RAlg ⊗[R] U₂) :=
  (TauCeti.Comodule.coact (R := R) (C := U₂) (M := RAlg)).lTensor U₁ ∘ₗ
    Coalgebra.LeftComodule.lcoact (R := R) (C := U₁) (M := RAlg)

/-- Explicit composition definition of `bicoactR`. -/
theorem bicoactR_def :
    D.bicoactR =
      (TauCeti.Comodule.coact (R := R) (C := U₂) (M := RAlg)).lTensor U₁ ∘ₗ
        Coalgebra.LeftComodule.lcoact (R := R) (C := U₁) (M := RAlg) := by
  rfl

/-- Evaluation formula for `bicoactR`. -/
@[simp]
theorem bicoactR_apply (s : RAlg) :
    D.bicoactR s =
      (TauCeti.Comodule.coact (R := R) (C := U₂) (M := RAlg)).lTensor U₁
        (Coalgebra.LeftComodule.lcoact (R := R) (C := U₁) (M := RAlg) s) := by
  rfl

/-- The combined two-sided coaction
$l \mapsto (\mathrm{id}_{V_1} \otimes \rho_{L_{\mathrm{alg}}})(\beta_{L_{\mathrm{alg}}}(l))$
on $L_{\mathrm{alg}}$. -/
def bicoactL (_D : SkewBicomodulePairing R U₁ U₂ V₁ V₂ RAlg LAlg) :
    LAlg →ₗ[R] V₁ ⊗[R] (LAlg ⊗[R] V₂) :=
  (TauCeti.Comodule.coact (R := R) (C := V₂) (M := LAlg)).lTensor V₁ ∘ₗ
    Coalgebra.LeftComodule.lcoact (R := R) (C := V₁) (M := LAlg)

/-- Explicit composition definition of `bicoactL`. -/
theorem bicoactL_def :
    D.bicoactL =
      (TauCeti.Comodule.coact (R := R) (C := V₂) (M := LAlg)).lTensor V₁ ∘ₗ
        Coalgebra.LeftComodule.lcoact (R := R) (C := V₁) (M := LAlg) := by
  rfl

/-- Evaluation formula for `bicoactL`. -/
@[simp]
theorem bicoactL_apply (l : LAlg) :
    D.bicoactL l =
      (TauCeti.Comodule.coact (R := R) (C := V₂) (M := LAlg)).lTensor V₁
        (Coalgebra.LeftComodule.lcoact (R := R) (C := V₁) (M := LAlg) l) := by
  rfl

private def rightPairKernel :
    (RAlg ⊗[R] U₂) →ₗ[R] (LAlg ⊗[R] V₂) →ₗ[R] (RAlg ⊗[R] LAlg) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun r₀ u₂ => TensorProduct.lift (LinearMap.mk₂ R
      (fun l₀ v₂ => D.p₂ u₂ (D.antipodeInvV₂ v₂) • (r₀ ⊗ₜ[R] l₀))
      (fun _ _ _ => by simp [TensorProduct.tmul_add, smul_add])
      (fun c l₀ v₂ => by rw [TensorProduct.tmul_smul, smul_comm])
      (fun _ _ _ => by simp [map_add, add_smul])
      (fun _ _ _ => by simp [map_smul, smul_eq_mul, mul_smul])))
    (fun _ _ _ => by
      apply TensorProduct.ext'; intro l₀ v₂; simp [TensorProduct.add_tmul, smul_add])
    (fun c r₀ u₂ => by
      apply TensorProduct.ext'; intro l₀ v₂
      simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.smul_apply]
      rw [← TensorProduct.smul_tmul', smul_comm])
    (fun _ _ _ => by apply TensorProduct.ext'; intro l₀ v₂; simp [add_smul])
    (fun _ _ _ => by apply TensorProduct.ext'; intro l₀ v₂; simp [smul_eq_mul, mul_smul]))

private theorem rightPairKernel_tmul (r₀ : RAlg) (u₂ : U₂) (l₀ : LAlg) (v₂ : V₂) :
    D.rightPairKernel (r₀ ⊗ₜ[R] u₂) (l₀ ⊗ₜ[R] v₂) =
      D.p₂ u₂ (D.antipodeInvV₂ v₂) • (r₀ ⊗ₜ[R] l₀) := by
  simp [rightPairKernel]

/-- Bilinear pairing kernel on bicoaction outputs contracting the left factor via `p₁` and the
right factor via `p₂` twisted by `antipodeInvV₂`. -/
def bicoactPairKernel :
    (U₁ ⊗[R] (RAlg ⊗[R] U₂)) →ₗ[R] (V₁ ⊗[R] (LAlg ⊗[R] V₂)) →ₗ[R] (RAlg ⊗[R] LAlg) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun u₁ ru => TensorProduct.lift (LinearMap.mk₂ R
      (fun v₁ lv => D.p₁ u₁ v₁ • D.rightPairKernel ru lv)
      (fun _ _ _ => by simp [map_add, add_smul])
      (fun _ _ _ => by simp [map_smul, smul_eq_mul, mul_smul])
      (fun _ _ _ => by simp [map_add, smul_add])
      (fun c v₁ lv => by rw [map_smul, smul_comm])))
    (fun _ _ _ => by apply TensorProduct.ext'; intro v₁ lv; simp [add_smul])
    (fun _ _ _ => by apply TensorProduct.ext'; intro v₁ lv; simp [smul_eq_mul, mul_smul])
    (fun _ _ _ => by apply TensorProduct.ext'; intro v₁ lv; simp [map_add, smul_add])
    (fun c u₁ ru => by
      apply TensorProduct.ext'; intro v₁ lv
      simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul]
      rw [smul_comm]))

/-- Evaluation of `bicoactPairKernel` on pure tensors. -/
@[simp]
theorem bicoactPairKernel_tmul
    (u₁ : U₁) (r₀ : RAlg) (u₂ : U₂) (v₁ : V₁) (l₀ : LAlg) (v₂ : V₂) :
    D.bicoactPairKernel (u₁ ⊗ₜ[R] (r₀ ⊗ₜ[R] u₂)) (v₁ ⊗ₜ[R] (l₀ ⊗ₜ[R] v₂)) =
      (D.p₁ u₁ v₁ * D.p₂ u₂ (D.antipodeInvV₂ v₂)) • (r₀ ⊗ₜ[R] l₀) := by
  simp [bicoactPairKernel, rightPairKernel_tmul, mul_smul]

/-- The generalized quantum double twisting map
$s, l \mapsto \sum p_1(s^{[-1]}, l^{[-1]}) p_2(s^{[1]}, S_{V_2}^{-1}(l^{[1]})) \cdot
(s^{[0]} \otimes l^{[0]})$. -/
def doubleTwist : RAlg →ₗ[R] LAlg →ₗ[R] (RAlg ⊗[R] LAlg) :=
  (D.bicoactPairKernel.comp D.bicoactR).compl₂ D.bicoactL

/-- Definitional formula for `doubleTwist`. -/
theorem doubleTwist_def :
    D.doubleTwist = (D.bicoactPairKernel.comp D.bicoactR).compl₂ D.bicoactL := by
  rfl

/-- Sweedler sum evaluation of `doubleTwist`. -/
theorem doubleTwist_eq_sum {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (u₁ : ι₁ → U₁) (r₀ : ι₁ → RAlg) (u₂ : ι₁ → U₂)
    (v₁ : ι₂ → V₁) (l₀ : ι₂ → LAlg) (v₂ : ι₂ → V₂)
    {s : RAlg} {l : LAlg}
    (hR : D.bicoactR s = ∑ i ∈ I, u₁ i ⊗ₜ[R] (r₀ i ⊗ₜ[R] u₂ i))
    (hL : D.bicoactL l = ∑ j ∈ J, v₁ j ⊗ₜ[R] (l₀ j ⊗ₜ[R] v₂ j)) :
    D.doubleTwist s l =
      ∑ i ∈ I, ∑ j ∈ J,
        (D.p₁ (u₁ i) (v₁ j) * D.p₂ (u₂ i) (D.antipodeInvV₂ (v₂ j))) • (r₀ i ⊗ₜ[R] l₀ j) := by
  change D.bicoactPairKernel (D.bicoactR s) (D.bicoactL l) = _
  rw [hR, hL]
  simp only [map_sum, LinearMap.sum_apply, bicoactPairKernel_tmul]
  rw [Finset.sum_comm]

/-- The twisted pre-multiplication on $R_{\mathrm{alg}} \otimes_R L_{\mathrm{alg}}$ given on pure
tensors by $(r \otimes l)(s \otimes m) = \sum p_1(s^{[-1]}, l^{[-1]})
p_2(s^{[1]}, S_{V_2}^{-1}(l^{[1]})) \cdot (r s^{[0]}) \otimes (l^{[0]} m)$. -/
def doubleMul : (RAlg ⊗[R] LAlg) →ₗ[R] (RAlg ⊗[R] LAlg) →ₗ[R] (RAlg ⊗[R] LAlg) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun r l => TensorProduct.lift (LinearMap.mk₂ R
      (fun s m =>
        TensorProduct.map (LinearMap.mulLeft R r) (LinearMap.mulRight R m) (D.doubleTwist s l))
      (fun _ _ _ => by simp [map_add])
      (fun _ _ _ => by simp [map_smul])
      (fun s m₁ m₂ => by
        have hm : LinearMap.mulRight R (m₁ + m₂) =
            LinearMap.mulRight R m₁ + LinearMap.mulRight R m₂ := by ext a; simp [mul_add]
        rw [hm, TensorProduct.map_add_right, LinearMap.add_apply])
      (fun c s m => by
        have hm : LinearMap.mulRight R (c • m) = c • LinearMap.mulRight R m := by ext a; simp
        rw [hm, TensorProduct.map_smul_right, LinearMap.smul_apply])))
    (fun r₁ r₂ l => by
      apply TensorProduct.ext'; intro s m
      have hr : LinearMap.mulLeft R (r₁ + r₂) =
          LinearMap.mulLeft R r₁ + LinearMap.mulLeft R r₂ := by ext a; simp [add_mul]
      simp [hr, TensorProduct.map_add_left])
    (fun c r l => by
      apply TensorProduct.ext'; intro s m
      have hr : LinearMap.mulLeft R (c • r) = c • LinearMap.mulLeft R r := by ext a; simp
      simp [hr, TensorProduct.map_smul_left])
    (fun _ _ _ => by apply TensorProduct.ext'; intro s m; simp [map_add])
    (fun _ _ _ => by apply TensorProduct.ext'; intro s m; simp [map_smul]))

/-- Evaluation of `doubleMul` on pure tensors in terms of `doubleTwist`. -/
@[simp]
theorem doubleMul_tmul (r s : RAlg) (l m : LAlg) :
    D.doubleMul (r ⊗ₜ[R] l) (s ⊗ₜ[R] m) =
      TensorProduct.map (LinearMap.mulLeft R r) (LinearMap.mulRight R m) (D.doubleTwist s l) := by
  simp [doubleMul]

/-- Explicit Sweedler sum formula for `doubleMul` on pure tensors:
$(r \otimes l)(s \otimes m) = \sum p_1(s^{[-1]}, l^{[-1]})
p_2(s^{[1]}, S_{V_2}^{-1}(l^{[1]})) \cdot (r s^{[0]}) \otimes (l^{[0]} m)$. -/
theorem doubleMul_tmul_eq {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (u₁ : ι₁ → U₁) (r₀ : ι₁ → RAlg) (u₂ : ι₁ → U₂)
    (v₁ : ι₂ → V₁) (l₀ : ι₂ → LAlg) (v₂ : ι₂ → V₂)
    (r s : RAlg) (l m : LAlg)
    (hR : D.bicoactR s = ∑ i ∈ I, u₁ i ⊗ₜ[R] (r₀ i ⊗ₜ[R] u₂ i))
    (hL : D.bicoactL l = ∑ j ∈ J, v₁ j ⊗ₜ[R] (l₀ j ⊗ₜ[R] v₂ j)) :
    D.doubleMul (r ⊗ₜ[R] l) (s ⊗ₜ[R] m) =
      ∑ i ∈ I, ∑ j ∈ J,
        (D.p₁ (u₁ i) (v₁ j) * D.p₂ (u₂ i) (D.antipodeInvV₂ (v₂ j))) •
          ((r * r₀ i) ⊗ₜ[R] (l₀ j * m)) := by
  rw [doubleMul_tmul, D.doubleTwist_eq_sum I J u₁ r₀ u₂ v₁ l₀ v₂ hR hL, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp

end StructureMaps

/-! ### 4. Relation Submodule and Generalized Quantum Double Quotient -/

section QuotientSubmodule

variable {R : Type u} {U₁ : Type v₁} {U₂ : Type v₂} {V₁ : Type v₃} {V₂ : Type v₄}
  {RAlg : Type w₁} {LAlg : Type w₂}
  [CommRing R] [Semiring U₁] [WeakHopfAlgebra R U₁] [Semiring U₂] [WeakHopfAlgebra R U₂]
  [Semiring V₁] [WeakHopfAlgebra R V₁] [Semiring V₂] [WeakHopfAlgebra R V₂]
  [Ring RAlg] [Algebra R RAlg] [WeakLeftComoduleAlgebra R U₁ RAlg]
  [WeakRightComoduleAlgebra R U₂ RAlg] [WeakBicomoduleAlgebra R U₁ U₂ RAlg]
  [Ring LAlg] [Algebra R LAlg] [WeakLeftComoduleAlgebra R V₁ LAlg]
  [WeakRightComoduleAlgebra R V₂ LAlg] [WeakBicomoduleAlgebra R V₁ V₂ LAlg]
  (D : SkewBicomodulePairing R U₁ U₂ V₁ V₂ RAlg LAlg)

/-- The left target relation generators
$\{ r \otimes (\iota_1(x) l) - (r \alpha_1(x)) \otimes l \mid x \in (V_1)_L \}$. -/
def doubleRelGenLeft : Set (RAlg ⊗[R] LAlg) :=
  { t | ∃ (r : RAlg) (l : LAlg) (x : V₁), x ∈ targetSubalgebra R V₁ ∧
      t = r ⊗ₜ[R] (D.iota₁ x * l) - (r * D.alpha₁ x) ⊗ₜ[R] l }

/-- Definitional characterization of `doubleRelGenLeft`. -/
theorem doubleRelGenLeft_def :
    D.doubleRelGenLeft =
      { t | ∃ (r : RAlg) (l : LAlg) (x : V₁), x ∈ targetSubalgebra R V₁ ∧
          t = r ⊗ₜ[R] (D.iota₁ x * l) - (r * D.alpha₁ x) ⊗ₜ[R] l } := by
  rfl

/-- The right source relation generators
$\{ r \otimes (\iota_2(y) l) - (r \alpha_2(y)) \otimes l \mid y \in (V_2)_R \}$. -/
def doubleRelGenRight : Set (RAlg ⊗[R] LAlg) :=
  { t | ∃ (r : RAlg) (l : LAlg) (y : V₂), y ∈ sourceSubalgebra R V₂ ∧
      t = r ⊗ₜ[R] (D.iota₂ y * l) - (r * D.alpha₂ y) ⊗ₜ[R] l }

/-- Definitional characterization of `doubleRelGenRight`. -/
theorem doubleRelGenRight_def :
    D.doubleRelGenRight =
      { t | ∃ (r : RAlg) (l : LAlg) (y : V₂), y ∈ sourceSubalgebra R V₂ ∧
          t = r ⊗ₜ[R] (D.iota₂ y * l) - (r * D.alpha₂ y) ⊗ₜ[R] l } := by
  rfl

@[simp]
theorem mem_doubleRelGenLeft_iff {t : RAlg ⊗[R] LAlg} :
    t ∈ D.doubleRelGenLeft ↔
      ∃ (r : RAlg) (l : LAlg) (x : V₁), x ∈ targetSubalgebra R V₁ ∧
        t = r ⊗ₜ[R] (D.iota₁ x * l) - (r * D.alpha₁ x) ⊗ₜ[R] l := by
  rfl

@[simp]
theorem mem_doubleRelGenRight_iff {t : RAlg ⊗[R] LAlg} :
    t ∈ D.doubleRelGenRight ↔
      ∃ (r : RAlg) (l : LAlg) (y : V₂), y ∈ sourceSubalgebra R V₂ ∧
        t = r ⊗ₜ[R] (D.iota₂ y * l) - (r * D.alpha₂ y) ⊗ₜ[R] l := by
  rfl

/-- The defining $R$-submodule $J \subseteq R_{\mathrm{alg}} \otimes_R L_{\mathrm{alg}}$ of the
generalized quantum double, spanned by the left target and right source relations. -/
def doubleRelSubmodule : Submodule R (RAlg ⊗[R] LAlg) :=
  Submodule.span R (D.doubleRelGenLeft ∪ D.doubleRelGenRight)

/-- Definitional characterization of `doubleRelSubmodule`. -/
theorem doubleRelSubmodule_def :
    D.doubleRelSubmodule = Submodule.span R (D.doubleRelGenLeft ∪ D.doubleRelGenRight) := by
  rfl

/-- Every left target relation generator lies in `doubleRelSubmodule`. -/
theorem mem_doubleRelSubmodule_left (r : RAlg) (l : LAlg) {x : V₁}
    (hx : x ∈ targetSubalgebra R V₁) :
    r ⊗ₜ[R] (D.iota₁ x * l) - (r * D.alpha₁ x) ⊗ₜ[R] l ∈ D.doubleRelSubmodule :=
  Submodule.subset_span (Or.inl ⟨r, l, x, hx, rfl⟩)

/-- Every right source relation generator lies in `doubleRelSubmodule`. -/
theorem mem_doubleRelSubmodule_right (r : RAlg) (l : LAlg) {y : V₂}
    (hy : y ∈ sourceSubalgebra R V₂) :
    r ⊗ₜ[R] (D.iota₂ y * l) - (r * D.alpha₂ y) ⊗ₜ[R] l ∈ D.doubleRelSubmodule :=
  Submodule.subset_span (Or.inr ⟨r, l, y, hy, rfl⟩)

end QuotientSubmodule

end SkewBicomodulePairing

section GeneralizedQuantumDoubleDef

variable {R : Type u} {U₁ : Type v₁} {U₂ : Type v₂} {V₁ : Type v₃} {V₂ : Type v₄}
  {RAlg : Type w₁} {LAlg : Type w₂}
  [CommRing R] [Semiring U₁] [WeakHopfAlgebra R U₁] [Semiring U₂] [WeakHopfAlgebra R U₂]
  [Semiring V₁] [WeakHopfAlgebra R V₁] [Semiring V₂] [WeakHopfAlgebra R V₂]
  [Ring RAlg] [Algebra R RAlg] [WeakLeftComoduleAlgebra R U₁ RAlg]
  [WeakRightComoduleAlgebra R U₂ RAlg] [WeakBicomoduleAlgebra R U₁ U₂ RAlg]
  [Ring LAlg] [Algebra R LAlg] [WeakLeftComoduleAlgebra R V₁ LAlg]
  [WeakRightComoduleAlgebra R V₂ LAlg] [WeakBicomoduleAlgebra R V₁ V₂ LAlg]

/-- The generalized quantum double $(R_{\mathrm{alg}} \otimes_R L_{\mathrm{alg}}) / J$ associated
to a skew-paired bicomodule datum $D$. -/
abbrev GeneralizedQuantumDouble (D : SkewBicomodulePairing R U₁ U₂ V₁ V₂ RAlg LAlg) :=
  (RAlg ⊗[R] LAlg) ⧸ D.doubleRelSubmodule

namespace GeneralizedQuantumDouble

variable (D : SkewBicomodulePairing R U₁ U₂ V₁ V₂ RAlg LAlg)

/-- The canonical image $[r \otimes l]$ of a pure tensor in `GeneralizedQuantumDouble D`. -/
def mk (r : RAlg) (l : LAlg) : GeneralizedQuantumDouble D :=
  Submodule.Quotient.mk (r ⊗ₜ[R] l)

/-- Definitional formula for `GeneralizedQuantumDouble.mk`. -/
theorem mk_def (r : RAlg) (l : LAlg) : mk D r l = Submodule.Quotient.mk (r ⊗ₜ[R] l) := by rfl

/-- The distinguished unit element $[1 \otimes 1]$ of `GeneralizedQuantumDouble D`. -/
def one : GeneralizedQuantumDouble D := mk D 1 1

/-- Definitional formula for `GeneralizedQuantumDouble.one`. -/
theorem one_def : one D = mk D 1 1 := by rfl

@[simp]
theorem mk_add_left (r₁ r₂ : RAlg) (l : LAlg) :
    mk D (r₁ + r₂) l = mk D r₁ l + mk D r₂ l := by
  simp [mk_def, TensorProduct.add_tmul]

@[simp]
theorem mk_add_right (r : RAlg) (l₁ l₂ : LAlg) :
    mk D r (l₁ + l₂) = mk D r l₁ + mk D r l₂ := by
  simp [mk_def, TensorProduct.tmul_add]

@[simp]
theorem mk_smul_left (c : R) (r : RAlg) (l : LAlg) :
    mk D (c • r) l = c • mk D r l := by
  rw [mk_def, mk_def, ← TensorProduct.smul_tmul', Submodule.Quotient.mk_smul]

@[simp]
theorem mk_smul_right (c : R) (r : RAlg) (l : LAlg) :
    mk D r (c • l) = c • mk D r l := by
  simp [mk_def, TensorProduct.tmul_smul]

@[simp]
theorem mk_zero_left (l : LAlg) : mk D 0 l = 0 := by simp [mk_def]

@[simp]
theorem mk_zero_right (r : RAlg) : mk D r 0 = 0 := by simp [mk_def]

/-- Left target balancing relation in `GeneralizedQuantumDouble D`:
$[r \otimes \iota_1(x) l] = [r \alpha_1(x) \otimes l]$ for every $x \in (V_1)_L$. -/
theorem mk_iota₁_eq_alpha₁ (r : RAlg) (l : LAlg) {x : V₁} (hx : x ∈ targetSubalgebra R V₁) :
    mk D r (D.iota₁ x * l) = mk D (r * D.alpha₁ x) l := by
  rw [mk_def, mk_def, Submodule.Quotient.eq]
  exact D.mem_doubleRelSubmodule_left r l hx

/-- Right source balancing relation in `GeneralizedQuantumDouble D`:
$[r \otimes \iota_2(y) l] = [r \alpha_2(y) \otimes l]$ for every $y \in (V_2)_R$. -/
theorem mk_iota₂_eq_alpha₂ (r : RAlg) (l : LAlg) {y : V₂} (hy : y ∈ sourceSubalgebra R V₂) :
    mk D r (D.iota₂ y * l) = mk D (r * D.alpha₂ y) l := by
  rw [mk_def, mk_def, Submodule.Quotient.eq]
  exact D.mem_doubleRelSubmodule_right r l hy

/-- Universal property of `GeneralizedQuantumDouble D`: any $R$-linear map out of
$R_{\mathrm{alg}} \otimes_R L_{\mathrm{alg}}$ equalizing the target and source balancing
relations factors uniquely through the quotient. -/
def lift {M : Type*} [AddCommGroup M] [Module R M] (f : (RAlg ⊗[R] LAlg) →ₗ[R] M)
    (hL : ∀ (r : RAlg) (l : LAlg) (x : V₁), x ∈ targetSubalgebra R V₁ →
      f (r ⊗ₜ[R] (D.iota₁ x * l)) = f ((r * D.alpha₁ x) ⊗ₜ[R] l))
    (hR : ∀ (r : RAlg) (l : LAlg) (y : V₂), y ∈ sourceSubalgebra R V₂ →
      f (r ⊗ₜ[R] (D.iota₂ y * l)) = f ((r * D.alpha₂ y) ⊗ₜ[R] l)) :
    GeneralizedQuantumDouble D →ₗ[R] M :=
  D.doubleRelSubmodule.liftQ f (by
    rw [SkewBicomodulePairing.doubleRelSubmodule_def, Submodule.span_le]
    rintro t (⟨r, l, x, hx, rfl⟩ | ⟨r, l, y, hy, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hL r l x hx
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hR r l y hy)

/-- Evaluation of `GeneralizedQuantumDouble.lift` on canonical generators. -/
@[simp]
theorem lift_mk {M : Type*} [AddCommGroup M] [Module R M] (f : (RAlg ⊗[R] LAlg) →ₗ[R] M)
    (hL : ∀ (r : RAlg) (l : LAlg) (x : V₁), x ∈ targetSubalgebra R V₁ →
      f (r ⊗ₜ[R] (D.iota₁ x * l)) = f ((r * D.alpha₁ x) ⊗ₜ[R] l))
    (hR : ∀ (r : RAlg) (l : LAlg) (y : V₂), y ∈ sourceSubalgebra R V₂ →
      f (r ⊗ₜ[R] (D.iota₂ y * l)) = f ((r * D.alpha₂ y) ⊗ₜ[R] l))
    (r : RAlg) (l : LAlg) :
    lift D f hL hR (mk D r l) = f (r ⊗ₜ[R] l) := by
  rfl

end GeneralizedQuantumDouble

end GeneralizedQuantumDoubleDef

/-! ### 5. Non-Vacuity Witnesses: Base Ring $R$ and Strictly Non-Hopf $R \times R$ -/

namespace SkewBicomodulePairing

section SelfWitness

variable (R : Type u) [CommSemiring R]

/-- The canonical skew-paired bicomodule datum on the base commutative semiring $R$ with
$U_1 = U_2 = V_1 = V_2 = R_{\mathrm{alg}} = L_{\mathrm{alg}} = R$, $p_1 = p_2 = \mu_R$, and
$S_R^{-1} = \mathrm{id}_R$. -/
@[expose]
def self :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    SkewBicomodulePairing R R R R R R R := by
  let _ := WeakHopfAlgebra.ofHopfAlgebra R R
  exact
    { p₁ := LinearMap.mul R R
      hp₁ := isWeakSkewPairing_mul_self R
      p₂ := LinearMap.mul R R
      hp₂ := isWeakSkewPairing_mul_self R
      antipodeInvV₂ := LinearMap.id
      antipodeV₂_comp_inv := by apply LinearMap.ext; intro x; rfl
      inv_comp_antipodeV₂ := by apply LinearMap.ext; intro x; rfl }

/-- The left pairing of `SkewBicomodulePairing.self R` is multiplication on `R`. -/
theorem self_p₁ :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).p₁ = LinearMap.mul R R :=
  rfl

/-- The right pairing of `SkewBicomodulePairing.self R` is multiplication on `R`. -/
theorem self_p₂ :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).p₂ = LinearMap.mul R R :=
  rfl

/-- The inverse antipode of `SkewBicomodulePairing.self R` is `LinearMap.id`. -/
theorem self_antipodeInvV₂ :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).antipodeInvV₂ = LinearMap.id :=
  rfl

/-- Definitional unfolding of `SkewBicomodulePairing.self R`: both pairings are multiplication
on `R` and the inverse antipode on `V₂ = R` is `LinearMap.id`. -/
theorem self_def :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).p₁ = LinearMap.mul R R ∧
      (self R).p₂ = LinearMap.mul R R ∧
      (self R).antipodeInvV₂ = LinearMap.id :=
  ⟨rfl, rfl, rfl⟩

@[simp]
theorem iota₁_self :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).iota₁ = LinearMap.id := by
  let _ := WeakHopfAlgebra.ofHopfAlgebra R R
  apply LinearMap.ext; intro x
  rw [iota₁_apply, Coalgebra.LeftComodule.lcoact_self, CommSemiring.comul_apply]
  simp

@[simp]
theorem iota₂_self :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).iota₂ = LinearMap.id := by
  let _ := WeakHopfAlgebra.ofHopfAlgebra R R
  apply LinearMap.ext; intro y
  rw [iota₂_apply, TauCeti.Comodule.instSelf_coact, CommSemiring.comul_apply]
  simp

@[simp]
theorem alpha₁_self :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).alpha₁ = LinearMap.id := by
  let _ := WeakHopfAlgebra.ofHopfAlgebra R R
  apply LinearMap.ext; intro x
  rw [alpha₁_apply, Coalgebra.LeftComodule.lcoact_self, CommSemiring.comul_apply]
  simp [self]

@[simp]
theorem alpha₂_self :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).alpha₂ = LinearMap.id := by
  let _ := WeakHopfAlgebra.ofHopfAlgebra R R
  apply LinearMap.ext; intro y
  rw [alpha₂_apply, TauCeti.Comodule.instSelf_coact, CommSemiring.comul_apply]
  simp [self]

/-- On the base-ring datum `self R`, the twisted pre-multiplication on pure tensors coincides with
ordinary multiplication in $R \otimes_R R$. -/
theorem doubleMul_self_tmul (r l s m : R) :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).doubleMul (r ⊗ₜ[R] l) (s ⊗ₜ[R] m) = (r * s) ⊗ₜ[R] (l * m) := by
  let _ := WeakHopfAlgebra.ofHopfAlgebra R R
  have htmul : ∀ a : R, (1 : R) ⊗ₜ[R] a = a ⊗ₜ[R] (1 : R) := fun a => by
    simpa using (TensorProduct.smul_tmul a (1 : R) (1 : R)).symm
  have hR : (self R).bicoactR s = (1 : R) ⊗ₜ[R] (s ⊗ₜ[R] (1 : R)) := by
    rw [bicoactR_apply, Coalgebra.LeftComodule.lcoact_self, TauCeti.Comodule.instSelf_coact,
      CommSemiring.comul_apply, LinearMap.lTensor_tmul, CommSemiring.comul_apply, htmul]
  have hL : (self R).bicoactL l = (1 : R) ⊗ₜ[R] (l ⊗ₜ[R] (1 : R)) := by
    rw [bicoactL_apply, Coalgebra.LeftComodule.lcoact_self, TauCeti.Comodule.instSelf_coact,
      CommSemiring.comul_apply, LinearMap.lTensor_tmul, CommSemiring.comul_apply, htmul]
  have hsum := (self R).doubleMul_tmul_eq {()} {()} (fun _ => (1 : R)) (fun _ => s)
    (fun _ => (1 : R)) (fun _ => (1 : R)) (fun _ => l) (fun _ => (1 : R)) r s l m
    (by simpa using hR) (by simpa using hL)
  simpa [self] using hsum

/-- On the base-ring datum `self R`, `doubleMul` coincides with ordinary multiplication on
$R \otimes_R R$. -/
theorem doubleMul_self_eq_mul (x y : R ⊗[R] R) :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).doubleMul x y = x * y := by
  let _ := WeakHopfAlgebra.ofHopfAlgebra R R
  induction x using TensorProduct.inductionOn with
  | tmul r l =>
    induction y using TensorProduct.inductionOn with
    | tmul s m => rw [doubleMul_self_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, mul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, add_mul, hx₁, hx₂]

end SelfWitness

section SelfWitnessRing

variable (R : Type u) [CommRing R]

/-- On the base-ring datum `self R`, every relation generator vanishes and therefore
`doubleRelSubmodule = ⊥`. -/
@[simp]
theorem doubleRelSubmodule_self :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    (self R).doubleRelSubmodule = ⊥ := by
  let _ := WeakHopfAlgebra.ofHopfAlgebra R R
  rw [doubleRelSubmodule_def, Submodule.span_eq_bot]
  have hbal : ∀ r l x : R, r ⊗ₜ[R] (x * l) - (r * x) ⊗ₜ[R] l = 0 := fun r l x => by
    have h : r ⊗ₜ[R] (x * l) = (r * x) ⊗ₜ[R] l := by
      calc
        r ⊗ₜ[R] (x * l) = r ⊗ₜ[R] (x • l) := rfl
        _ = (x • r) ⊗ₜ[R] l := (TensorProduct.smul_tmul x r l).symm
        _ = (r * x) ⊗ₜ[R] l := by rw [smul_eq_mul, mul_comm]
    rw [h, sub_self]
  rintro t (⟨r, l, x, _, rfl⟩ | ⟨r, l, y, _, rfl⟩)
  · rw [iota₁_self, alpha₁_self]; exact hbal r l x
  · rw [iota₂_self, alpha₂_self]; exact hbal r l y

/-- The generalized quantum double of the base-ring datum `self R` is canonically $R$-linearly
equivalent to $R \otimes_R R$. -/
@[expose]
noncomputable def doubleEquivSelf :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    GeneralizedQuantumDouble (self R) ≃ₗ[R] (R ⊗[R] R) := by
  let _ := WeakHopfAlgebra.ofHopfAlgebra R R
  exact Submodule.quotEquivOfEqBot (self R).doubleRelSubmodule (doubleRelSubmodule_self R)

/-- Definitional formula for `SkewBicomodulePairing.doubleEquivSelf`. -/
theorem doubleEquivSelf_def :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    doubleEquivSelf R =
      Submodule.quotEquivOfEqBot (self R).doubleRelSubmodule (doubleRelSubmodule_self R) :=
  rfl

/-- Evaluation of `SkewBicomodulePairing.doubleEquivSelf` on canonical pure-tensor generators. -/
@[simp]
theorem doubleEquivSelf_mk (r l : R) :
    let _ := WeakHopfAlgebra.ofHopfAlgebra R R
    doubleEquivSelf R (GeneralizedQuantumDouble.mk (self R) r l) = r ⊗ₜ[R] l := by
  rfl

end SelfWitnessRing

section ProdSelfWitness

variable (R : Type u) [CommSemiring R]

/-- The strictly non-Hopf skew-paired bicomodule datum on $R \times R$ equipped with
`WeakHopfAlgebra.prodSelf R`, regular self-bicomodule algebra structures, diagonal pairing
`prodSelfPairing R`, and $S^{-1} = \mathrm{id}$. -/
@[expose]
def prodSelf :
    let _ := WeakHopfAlgebra.prodSelf R
    SkewBicomodulePairing R (R × R) (R × R) (R × R) (R × R) (R × R) (R × R) := by
  let _ := WeakHopfAlgebra.prodSelf R
  exact
    { p₁ := prodSelfPairing R
      hp₁ := isWeakSkewPairing_prodSelf R
      p₂ := prodSelfPairing R
      hp₂ := isWeakSkewPairing_prodSelf R
      antipodeInvV₂ := LinearMap.id
      antipodeV₂_comp_inv := by apply LinearMap.ext; intro x; rfl
      inv_comp_antipodeV₂ := by apply LinearMap.ext; intro x; rfl }

/-- The left pairing of `SkewBicomodulePairing.prodSelf R` is `prodSelfPairing R`. -/
theorem prodSelf_p₁ :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf R).p₁ = prodSelfPairing R :=
  rfl

/-- The right pairing of `SkewBicomodulePairing.prodSelf R` is `prodSelfPairing R`. -/
theorem prodSelf_p₂ :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf R).p₂ = prodSelfPairing R :=
  rfl

/-- The inverse antipode of `SkewBicomodulePairing.prodSelf R` is `LinearMap.id`. -/
theorem prodSelf_antipodeInvV₂ :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf R).antipodeInvV₂ = LinearMap.id :=
  rfl

/-- Definitional unfolding of `SkewBicomodulePairing.prodSelf R`: both pairings are
`prodSelfPairing R` and the inverse antipode on `V₂ = R × R` is `LinearMap.id`. -/
theorem prodSelf_def :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf R).p₁ = prodSelfPairing R ∧
      (prodSelf R).p₂ = prodSelfPairing R ∧
      (prodSelf R).antipodeInvV₂ = LinearMap.id :=
  ⟨rfl, rfl, rfl⟩

@[simp]
theorem iota₁_prodSelf :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf R).iota₁ = LinearMap.id := by
  let _ := WeakHopfAlgebra.prodSelf R
  apply LinearMap.ext; rintro ⟨a, b⟩
  rw [iota₁_apply, Coalgebra.LeftComodule.lcoact_self]
  change TensorProduct.lid R (R × R)
      (((counit (R := R) ∘ₗ LinearMap.mulRight R (a, b)).rTensor (R × R))
        (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R)) +
          ((0 : R), (1 : R)) ⊗ₜ[R] ((0 : R), (1 : R)))) = (a, b)
  simp [Prod.counit_apply]

@[simp]
theorem iota₂_prodSelf :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf R).iota₂ = LinearMap.id := by
  let _ := WeakHopfAlgebra.prodSelf R
  apply LinearMap.ext; rintro ⟨a, b⟩
  rw [iota₂_apply, TauCeti.Comodule.instSelf_coact]
  change TensorProduct.rid R (R × R)
      (((counit (R := R) ∘ₗ LinearMap.mulLeft R (a, b)).lTensor (R × R))
        (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R)) +
          ((0 : R), (1 : R)) ⊗ₜ[R] ((0 : R), (1 : R)))) = (a, b)
  simp [Prod.counit_apply]

@[simp]
theorem alpha₁_prodSelf :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf R).alpha₁ = LinearMap.id := by
  let _ := WeakHopfAlgebra.prodSelf R
  apply LinearMap.ext; rintro ⟨a, b⟩
  rw [alpha₁_apply, Coalgebra.LeftComodule.lcoact_self]
  change TensorProduct.lid R (R × R)
      ((((prodSelfPairing R).flip (a, b)).rTensor (R × R))
        (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R)) +
          ((0 : R), (1 : R)) ⊗ₜ[R] ((0 : R), (1 : R)))) = (a, b)
  simp

@[simp]
theorem alpha₂_prodSelf :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf R).alpha₂ = LinearMap.id := by
  let _ := WeakHopfAlgebra.prodSelf R
  apply LinearMap.ext; rintro ⟨a, b⟩
  rw [alpha₂_apply, TauCeti.Comodule.instSelf_coact]
  change TensorProduct.rid R (R × R)
      ((((prodSelfPairing R).flip (a, b)).lTensor (R × R))
        (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R)) +
          ((0 : R), (1 : R)) ⊗ₜ[R] ((0 : R), (1 : R)))) = (a, b)
  simp

end ProdSelfWitness

section ProdSelfWitnessRing

variable (R : Type u) [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring $R$, the relation submodule of the strictly non-Hopf datum
`prodSelf R` is nonzero: $-(e_1 \otimes e_2) \in J \setminus \{0\}$. -/
theorem doubleRelSubmodule_prodSelf_ne_bot :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf R).doubleRelSubmodule ≠ ⊥ := by
  dsimp only
  let _ := WeakHopfAlgebra.prodSelf R
  intro hbot
  let e₁ : R × R := (1, 0)
  let e₂ : R × R := (0, 1)
  have hx : e₁ ∈ targetSubalgebra R (R × R) := by
    rw [mem_targetSubalgebra_iff, counitalLeft_prodSelf]
  have hmem := (prodSelf R).mem_doubleRelSubmodule_left e₁ e₂ hx
  rw [hbot, Submodule.mem_bot, iota₁_prodSelf, alpha₁_prodSelf] at hmem
  simp only [LinearMap.id_apply] at hmem
  let φ : (R × R) ⊗[R] (R × R) →ₗ[R] R :=
    (LinearMap.mul' R R).comp (TensorProduct.map (LinearMap.fst R R R) (LinearMap.snd R R R))
  have hφ := congr_arg φ hmem
  have h1 : φ (e₁ ⊗ₜ[R] (e₁ * e₂) - (e₁ * e₁) ⊗ₜ[R] e₂) = -1 := by
    simp [φ, e₁, e₂]
  rw [h1, map_zero] at hφ
  exact one_ne_zero (neg_eq_zero.mp hφ)

end ProdSelfWitnessRing

end SkewBicomodulePairing

end HopfAlgebra
