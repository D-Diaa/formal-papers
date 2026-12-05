/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PaperLib.AlgebraicGeometry.Moduli.DeterminantLine

/-!
# Knudsen–Mumford Graded Invertible Modules, Koszul Sign Braiding, and Graded Picard Determinants

In *The projectivity of the moduli space of stable curves. I: Preliminaries on "det" and "Div"*
(*Math. Scand.* **39** (1976), §1, pp. 19–28), F. Knudsen and D. Mumford show that determinant
lines of projective modules and complexes must carry a locally constant integer rank grading so
short-exact multiplicativity commutes with direct-sum transposition: swapping summands on
$R \oplus R$ multiplies $e_1 \wedge e_2 \in \bigwedge^2(R \oplus R)$ by $-1$, whereas unsigned
tensor symmetry fixes $e_1 \otimes e_2$. Equipping graded invertible modules $(L, a)$ with the
Koszul braiding $x \otimes y \mapsto (-1)^{|ab|}(y \otimes x)$ and refining $\mathrm{Pic}(R)$ to
$\mathrm{Pic}^{\mathbb{Z}}(R) = \mathrm{Pic}(R) \times \mathbb{Z}$ resolves this obstruction.

## Main declarations

* `AlgebraicGeometry.Arakelov.koszulSign`, `AlgebraicGeometry.Arakelov.koszulBraiding`,
  `AlgebraicGeometry.Arakelov.koszulBraiding_hexagon_left`,
  `AlgebraicGeometry.Arakelov.koszulBraiding_hexagon_right`,
  `AlgebraicGeometry.Arakelov.koszulBraiding_distribBaseChange`.
* `AlgebraicGeometry.Arakelov.GradedPic`, `AlgebraicGeometry.Arakelov.GradedPic.ofPic`,
  `AlgebraicGeometry.Arakelov.GradedPic.lineClassHom`,
  `AlgebraicGeometry.Arakelov.GradedPic.rankDegAddHom`,
  `AlgebraicGeometry.Arakelov.GradedPic.mapAlgebra`,
  `AlgebraicGeometry.Arakelov.GradedPic.mapRingHom`.
* `AlgebraicGeometry.Arakelov.gradedPicDet`, `AlgebraicGeometry.Arakelov.gradedPicDet_shortExact`,
  `AlgebraicGeometry.Arakelov.gradedKnudsenMumfordPic`,
  `AlgebraicGeometry.Arakelov.gradedKnudsenMumfordPic_of_exact`,
  `AlgebraicGeometry.Arakelov.directSumDetEquiv`,
  `AlgebraicGeometry.Arakelov.exteriorPower_prodComm_directSumDetEquiv`.
* `AlgebraicGeometry.Arakelov.gradedPicDet_zsqrtdNegFiveIdeal_sq`,
  `AlgebraicGeometry.Arakelov.gradedKnudsenMumfordPic_zsqrtdNegFiveIdeal_ne_one`,
  `AlgebraicGeometry.Arakelov.exteriorPower_prodComm_basisWedge_int`,
  `AlgebraicGeometry.Arakelov.not_comm_unsigned_directSumDetEquiv_int`.
-/

@[expose] public section

universe u v w

open Module TensorProduct

namespace AlgebraicGeometry.Arakelov

/-! ### 1. Koszul sign pairing and bimultiplicative coherence -/
/-- The **Koszul sign pairing** $\varepsilon(a, b) := (-1)^{|ab|} \in \{1, -1\} \subset \mathbb{Z}$
governing graded commutativity of degree-$a$ and degree-$b$ invertible modules. -/
def koszulSign (a b : ℤ) : ℤ := (-1 : ℤ) ^ (a * b).natAbs

/-- Definitional equation for `koszulSign`. -/
theorem koszulSign_def (a b : ℤ) : koszulSign a b = (-1 : ℤ) ^ (a * b).natAbs := rfl

private theorem neg_one_pow_eq_ite_mod_two (n : ℕ) :
    (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]

private theorem neg_one_pow_natAbs_add (x y : ℤ) :
    (-1 : ℤ) ^ (x + y).natAbs = (-1 : ℤ) ^ x.natAbs * (-1 : ℤ) ^ y.natAbs := by
  rw [neg_one_pow_eq_ite_mod_two, neg_one_pow_eq_ite_mod_two, neg_one_pow_eq_ite_mod_two]
  by_cases hx : x.natAbs % 2 = 0
  · by_cases hy : y.natAbs % 2 = 0
    · have hxy : (x + y).natAbs % 2 = 0 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x + y).natAbs % 2 ≠ 0 := by omega
      simp [hx, hy, hxy]
  · by_cases hy : y.natAbs % 2 = 0
    · have hxy : (x + y).natAbs % 2 ≠ 0 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x + y).natAbs % 2 = 0 := by omega
      simp [hx, hy, hxy]

/-- At left degree $0$, the Koszul sign is $+1$. -/
@[simp] theorem koszulSign_zero_left (b : ℤ) : koszulSign 0 b = 1 := by simp [koszulSign]

/-- At right degree $0$, the Koszul sign is $+1$. -/
@[simp] theorem koszulSign_zero_right (a : ℤ) : koszulSign a 0 = 1 := by simp [koszulSign]

/-- At odd degrees $(1, 1)$, the Koszul sign is $-1$. -/
@[simp] theorem koszulSign_one_one : koszulSign 1 1 = -1 := by decide

/-- The odd-odd Koszul sign $\varepsilon(1, 1) = -1$ is distinct from $+1$ in $\mathbb{Z}$. -/
theorem koszulSign_one_one_ne_one : koszulSign 1 1 ≠ 1 := by decide

/-- Symmetry of the Koszul sign pairing: $\varepsilon(a, b) = \varepsilon(b, a)$. -/
theorem koszulSign_symm (a b : ℤ) : koszulSign a b = koszulSign b a := by
  rw [koszulSign, koszulSign, mul_comm]

/-- Every Koszul sign squares to $1$: $\varepsilon(a, b) \cdot \varepsilon(a, b) = 1$. -/
@[simp] theorem koszulSign_mul_self (a b : ℤ) : koszulSign a b * koszulSign a b = 1 := by
  rw [koszulSign, neg_one_pow_eq_ite_mod_two]
  split_ifs with h
  · ring
  · ring

/-- Power-two form of Koszul sign involutivity: $\varepsilon(a, b)^2 = 1$. -/
@[simp] theorem koszulSign_sq (a b : ℤ) : koszulSign a b ^ 2 = 1 := by
  rw [sq]
  exact koszulSign_mul_self a b

/-- Negating the left degree preserves the Koszul sign. -/
@[simp] theorem koszulSign_neg_left (a b : ℤ) : koszulSign (-a) b = koszulSign a b := by
  simp [koszulSign]

/-- Negating the right degree preserves the Koszul sign. -/
@[simp] theorem koszulSign_neg_right (a b : ℤ) : koszulSign a (-b) = koszulSign a b := by
  simp [koszulSign]

/-- Left bimultiplicativity: $\varepsilon(a_1 + a_2, b) = \varepsilon(a_1, b)\varepsilon(a_2, b)$.
-/
theorem koszulSign_add_left (a₁ a₂ b : ℤ) :
    koszulSign (a₁ + a₂) b = koszulSign a₁ b * koszulSign a₂ b := by
  rw [koszulSign, koszulSign, koszulSign, add_mul]
  exact neg_one_pow_natAbs_add (a₁ * b) (a₂ * b)

/-- Right bimultiplicativity: $\varepsilon(a, b_1 + b_2) = \varepsilon(a, b_1)\varepsilon(a, b_2)$.
-/
theorem koszulSign_add_right (a b₁ b₂ : ℤ) :
    koszulSign a (b₁ + b₂) = koszulSign a b₁ * koszulSign a b₂ := by
  rw [koszulSign_symm, koszulSign_add_left, koszulSign_symm b₁ a, koszulSign_symm b₂ a]

/-- Subtraction in the left degree multiplies Koszul signs. -/
theorem koszulSign_sub_left (a₁ a₂ b : ℤ) :
    koszulSign (a₁ - a₂) b = koszulSign a₁ b * koszulSign a₂ b := by
  rw [sub_eq_add_neg, koszulSign_add_left, koszulSign_neg_left]

/-- Subtraction in the right degree multiplies Koszul signs. -/
theorem koszulSign_sub_right (a b₁ b₂ : ℤ) :
    koszulSign a (b₁ - b₂) = koszulSign a b₁ * koszulSign a b₂ := by
  rw [sub_eq_add_neg, koszulSign_add_right, koszulSign_neg_right]

/-- Associativity of degree multiplication inside `koszulSign`. -/
theorem koszulSign_mul_assoc (a₁ a₂ b : ℤ) : koszulSign (a₁ * a₂) b = koszulSign a₁ (a₂ * b) := by
  rw [koszulSign, koszulSign, mul_assoc]

/-- On natural-number degrees, `koszulSign (m : ℤ) (n : ℤ)` equals `(-1 : ℤ) ^ (m * n)`. -/
@[simp] theorem koszulSign_natCast (m n : ℕ) :
    koszulSign (m : ℤ) (n : ℤ) = (-1 : ℤ) ^ (m * n) := by
  rw [koszulSign, ← Nat.cast_mul, Int.natAbs_natCast]

/-- When the left degree $a$ is even, $\varepsilon(a, b) = 1$. -/
theorem koszulSign_even_left {a : ℤ} (ha : Even a) (b : ℤ) : koszulSign a b = 1 := by
  obtain ⟨k, rfl⟩ := ha
  rw [koszulSign_add_left, koszulSign_mul_self]

/-- When the right degree $b$ is even, $\varepsilon(a, b) = 1$. -/
theorem koszulSign_even_right (a : ℤ) {b : ℤ} (hb : Even b) : koszulSign a b = 1 := by
  rw [koszulSign_symm]
  exact koszulSign_even_left hb a

/-- When both degrees $a$ and $b$ are odd, $\varepsilon(a, b) = -1$. -/
theorem koszulSign_odd_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) : koszulSign a b = -1 := by
  obtain ⟨j, rfl⟩ := ha
  obtain ⟨k, rfl⟩ := hb
  have hev_j : Even (2 * j) := ⟨j, by ring⟩
  have hev_k : Even (2 * k) := ⟨k, by ring⟩
  rw [koszulSign_add_left, koszulSign_even_left hev_j, one_mul, koszulSign_add_right,
    koszulSign_even_right 1 hev_k, one_mul, koszulSign_one_one]

/-- Dichotomy: every Koszul sign is either $1$ or $-1$. -/
theorem koszulSign_eq_one_or_neg_one (a b : ℤ) : koszulSign a b = 1 ∨ koszulSign a b = -1 := by
  rw [koszulSign, neg_one_pow_eq_ite_mod_two]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every Koszul sign is a unit in $\mathbb{Z}$. -/
theorem isUnit_koszulSign (a b : ℤ) : IsUnit (koszulSign a b) :=
  IsUnit.of_mul_eq_one (koszulSign a b) (koszulSign_mul_self a b)

/-- The integer cast of `koszulSign a b` into any ring $R$ is a unit in $R^\times$. -/
theorem isUnit_intCast_koszulSign (R : Type*) [Ring R] (a b : ℤ) :
    IsUnit ((koszulSign a b : ℤ) : R) := (isUnit_koszulSign a b).map (Int.castRingHom R)

/-- Acting twice by `koszulSign a b` on any additive group is the identity. -/
@[simp] theorem koszulSign_smul_smul {M : Type*} [AddCommGroup M] (a b : ℤ) (x : M) :
    koszulSign a b • (koszulSign a b • x) = x := by rw [smul_smul, koszulSign_mul_self, one_smul]

/-- Acting by `koszulSign b a` cancels `koszulSign a b` on any additive group. -/
@[simp] theorem koszulSign_smul_symm {M : Type*} [AddCommGroup M] (a b : ℤ) (x : M) :
    koszulSign b a • (koszulSign a b • x) = x := by rw [koszulSign_symm b a, koszulSign_smul_smul]

/-! ### 2. Module-level Koszul sign-braided symmetry on graded modules -/
private theorem zsmul_tmul_eq {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (k : ℤ) (x : M) (y : N) : (k • x) ⊗ₜ[R] y = k • (x ⊗ₜ[R] y) := by
  rw [← Int.cast_smul_eq_zsmul R k x, ← Int.cast_smul_eq_zsmul R k (x ⊗ₜ[R] y),
    TensorProduct.smul_tmul']

private theorem tmul_zsmul_eq {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (k : ℤ) (x : M) (y : N) : x ⊗ₜ[R] (k • y) = k • (x ⊗ₜ[R] y) := by
  rw [← Int.cast_smul_eq_zsmul R k y, ← Int.cast_smul_eq_zsmul R k (x ⊗ₜ[R] y),
    TensorProduct.tmul_smul]

/-- **Knudsen–Mumford Koszul sign-braided symmetry** on graded $R$-modules: for integer degrees $a,
b \in \mathbb{Z}$ and $R$-modules $L, M$, the $R$-linear equivalence $(L \otimes_R M) \simeq_R (M
\otimes_R L)$ sending $x \otimes y \mapsto (-1)^{|ab|}(y \otimes x)$. -/
def koszulBraiding (R : Type*) [CommRing R] (a b : ℤ) (L M : Type*)
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] : (L ⊗[R] M) ≃ₗ[R] (M ⊗[R] L) :=
  LinearEquiv.ofLinearMap
    (koszulSign a b • (TensorProduct.comm R L M).toLinearMap)
    (koszulSign b a • (TensorProduct.comm R M L).toLinearMap)
    (TensorProduct.ext' fun y x ↦ by simp) (TensorProduct.ext' fun x y ↦ by simp)

section KoszulBraidingAPI
variable (R : Type*) [CommRing R] (a b c : ℤ)
  (L M N : Type*) [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
/-- Underlying $R$-linear map of `koszulBraiding` as `koszulSign a b • TensorProduct.comm`. -/
theorem toLinearMap_koszulBraiding : (koszulBraiding R a b L M).toLinearMap =
      koszulSign a b • (TensorProduct.comm R L M).toLinearMap := rfl

/-- Evaluation of `koszulBraiding` on an elementary tensor $x \otimes y$. -/
@[simp] theorem koszulBraiding_tmul (x : L) (y : M) :
    koszulBraiding R a b L M (x ⊗ₜ[R] y) = koszulSign a b • (y ⊗ₜ[R] x) := rfl

/-- The inverse of `koszulBraiding R a b L M` is `koszulBraiding R b a M L`. -/
@[simp] theorem koszulBraiding_symm : (koszulBraiding R a b L M).symm = koszulBraiding R b a M L :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

/-- Evaluation of `(koszulBraiding R a b L M).symm` on an elementary tensor $y \otimes x$. -/
@[simp] theorem koszulBraiding_symm_tmul (y : M) (x : L) :
    (koszulBraiding R a b L M).symm (y ⊗ₜ[R] x) = koszulSign b a • (x ⊗ₜ[R] y) := rfl

/-- **Symmetric involution of `koszulBraiding`.** Composing `koszulBraiding R a b L M` with
`koszulBraiding R b a M L` yields `LinearEquiv.refl R (L ⊗[R] M)`. -/
@[simp] theorem koszulBraiding_trans_symm :
    (koszulBraiding R a b L M).trans (koszulBraiding R b a M L) =
      LinearEquiv.refl R (L ⊗[R] M) := by
  rw [← koszulBraiding_symm]
  exact LinearEquiv.self_trans_symm (koszulBraiding R a b L M)

/-- Pointwise involutivity of `koszulBraiding`. -/
@[simp] theorem koszulBraiding_apply_koszulBraiding (z : L ⊗[R] M) :
    koszulBraiding R b a M L (koszulBraiding R a b L M z) = z :=
  LinearEquiv.congr_fun (koszulBraiding_trans_symm R a b L M) z

/-- At left degree $0$, `koszulBraiding` agrees with unsigned `TensorProduct.comm`. -/
@[simp] theorem koszulBraiding_zero_left : koszulBraiding R 0 b L M = TensorProduct.comm R L M :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x y ↦ by simp)

/-- At right degree $0$, `koszulBraiding` agrees with unsigned `TensorProduct.comm`. -/
@[simp] theorem koszulBraiding_zero_right : koszulBraiding R a 0 L M = TensorProduct.comm R L M :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x y ↦ by simp)

/-- When the left degree $a$ is even, `koszulBraiding` agrees with `TensorProduct.comm`. -/
theorem koszulBraiding_of_even_left {a' : ℤ} (ha : Even a') :
    koszulBraiding R a' b L M = TensorProduct.comm R L M :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x y ↦ by
    simp [koszulSign_even_left ha b])

/-- When the right degree $b$ is even, `koszulBraiding` agrees with `TensorProduct.comm`. -/
theorem koszulBraiding_of_even_right {b' : ℤ} (hb : Even b') :
    koszulBraiding R a b' L M = TensorProduct.comm R L M :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x y ↦ by
    simp [koszulSign_even_right a hb])

/-- At odd degrees $(1, 1)$, `koszulBraiding` negates `TensorProduct.comm` as $R$-linear maps. -/
theorem toLinearMap_koszulBraiding_one_one :
    (koszulBraiding R 1 1 L M).toLinearMap = -(TensorProduct.comm R L M).toLinearMap := by
  rw [toLinearMap_koszulBraiding, koszulSign_one_one, neg_one_zsmul]

/-- When both $a$ and $b$ are odd, `koszulBraiding` negates `TensorProduct.comm` as linear maps. -/
theorem toLinearMap_koszulBraiding_of_odd {a' b' : ℤ} (ha : Odd a') (hb : Odd b') :
    (koszulBraiding R a' b' L M).toLinearMap = -(TensorProduct.comm R L M).toLinearMap := by
  rw [toLinearMap_koszulBraiding, koszulSign_odd_odd ha hb, neg_one_zsmul]

/-- Pointwise evaluation of `koszulBraiding R 1 1 L M` on $x \otimes y$ gives $-(y \otimes x)$. -/
theorem koszulBraiding_one_one_tmul (x : L) (y : M) :
    koszulBraiding R 1 1 L M (x ⊗ₜ[R] y) = -(y ⊗ₜ[R] x) := by simp

/-- Naturality of `koszulBraiding` with respect to $R$-linear maps. -/
theorem koszulBraiding_naturality {L' M' : Type*} [AddCommGroup L'] [Module R L']
    [AddCommGroup M'] [Module R M'] (f : L →ₗ[R] L') (g : M →ₗ[R] M') :
    (koszulBraiding R a b L' M').toLinearMap ∘ₗ TensorProduct.map f g =
      TensorProduct.map g f ∘ₗ (koszulBraiding R a b L M).toLinearMap :=
  TensorProduct.ext' fun x y ↦ by simp

/-- Naturality of `koszulBraiding` with respect to `LinearEquiv`s `eL` and `eM`. -/
theorem koszulBraiding_congr_trans {L' M' : Type*} [AddCommGroup L'] [Module R L']
    [AddCommGroup M'] [Module R M'] (eL : L ≃ₗ[R] L') (eM : M ≃ₗ[R] M') :
    (TensorProduct.congr eL eM).trans (koszulBraiding R a b L' M') =
      (koszulBraiding R a b L M).trans (TensorProduct.congr eM eL) :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x y ↦ by simp)

/-- **Left Hexagon Coherence for Koszul Braiding (Knudsen–Mumford 1976, §1).** Braiding $(L
\otimes_R M)$ of total degree $a + b$ past $N$ of degree $c$ factors through `TensorProduct.assoc`
via `koszulBraiding R b c M N` followed by `koszulBraiding R a c L N`. -/
theorem koszulBraiding_hexagon_left : koszulBraiding R (a + b) c (L ⊗[R] M) N =
      (TensorProduct.assoc R L M N).trans
        ((TensorProduct.congr (LinearEquiv.refl R L) (koszulBraiding R b c M N)).trans
          ((TensorProduct.assoc R L N M).symm.trans
            ((TensorProduct.congr (koszulBraiding R a c L N) (LinearEquiv.refl R M)).trans
              (TensorProduct.assoc R N L M)))) := by
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext_threefold fun x y z ↦ ?_
  simp only [LinearEquiv.coe_coe, koszulBraiding_tmul, LinearEquiv.trans_apply,
    TensorProduct.assoc_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  rw [tmul_zsmul_eq, map_zsmul, TensorProduct.assoc_symm_tmul, map_zsmul,
    TensorProduct.congr_tmul, koszulBraiding_tmul, LinearEquiv.refl_apply, zsmul_tmul_eq,
    map_zsmul, map_zsmul, TensorProduct.assoc_tmul, smul_smul,
    mul_comm (koszulSign b c) (koszulSign a c), ← koszulSign_add_left]

/-- **Right Hexagon Coherence for Koszul Braiding.** Braiding $L$ of degree $a$ past $(M \otimes_R
N)$ of total degree $b + c$ factors through `TensorProduct.assoc` via `koszulBraiding R a b L M`
followed by `koszulBraiding R a c L N`. -/
theorem koszulBraiding_hexagon_right : koszulBraiding R a (b + c) L (M ⊗[R] N) =
      (TensorProduct.assoc R L M N).symm.trans
        ((TensorProduct.congr (koszulBraiding R a b L M) (LinearEquiv.refl R N)).trans
          ((TensorProduct.assoc R M L N).trans
            ((TensorProduct.congr (LinearEquiv.refl R M) (koszulBraiding R a c L N)).trans
              (TensorProduct.assoc R M N L).symm))) := by
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext fun w ↦ ?_
  induction w using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z =>
      simp only [LinearEquiv.coe_coe, koszulBraiding_tmul, LinearEquiv.trans_apply,
        TensorProduct.assoc_symm_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      rw [zsmul_tmul_eq, map_zsmul, TensorProduct.assoc_tmul, map_zsmul, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, koszulBraiding_tmul, tmul_zsmul_eq, map_zsmul, map_zsmul,
        TensorProduct.assoc_symm_tmul, smul_smul, ← koszulSign_add_right]
    | add u₁ u₂ hu₁ hu₂ => rw [tmul_add, map_add, map_add, hu₁, hu₂]
  | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add, hw₁, hw₂]

/-- **Base-Change Compatibility of `koszulBraiding`.** Along any commutative $R$-algebra $S$, the
base-changed Koszul braiding commutes with `AlgebraTensorModule.distribBaseChange`. -/
theorem koszulBraiding_distribBaseChange (S : Type*) [CommRing S] [Algebra R S] :
    ((koszulBraiding R a b L M).baseChange R S (L ⊗[R] M) (M ⊗[R] L)).trans
        (AlgebraTensorModule.distribBaseChange R S M L) =
      (AlgebraTensorModule.distribBaseChange R S L M).trans
        (koszulBraiding S a b (S ⊗[R] L) (S ⊗[R] M)) := by
  apply LinearEquiv.toLinearMap_injective
  refine AlgebraTensorModule.ext fun s z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      koszulBraiding_tmul, AlgebraTensorModule.distribBaseChange_tmul]
    rw [tmul_zsmul_eq, map_zsmul, AlgebraTensorModule.distribBaseChange_tmul]
    have hswap : s • (((1 : S) ⊗ₜ[R] y) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x)) =
        ((1 : S) ⊗ₜ[R] y) ⊗ₜ[S] (s ⊗ₜ[R] x) := by
      calc s • (((1 : S) ⊗ₜ[R] y) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x))
          = ((1 : S) ⊗ₜ[R] y) ⊗ₜ[S] (s • ((1 : S) ⊗ₜ[R] x)) :=
            (TensorProduct.tmul_smul (R := S) s ((1 : S) ⊗ₜ[R] y) ((1 : S) ⊗ₜ[R] x)).symm
        _ = ((1 : S) ⊗ₜ[R] y) ⊗ₜ[S] (s ⊗ₜ[R] x) := by simp [TensorProduct.smul_tmul']
    have hlhs : (s ⊗ₜ[R] y) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x) =
        ((1 : S) ⊗ₜ[R] y) ⊗ₜ[S] (s ⊗ₜ[R] x) := by
      calc (s ⊗ₜ[R] y) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x)
          = (s • ((1 : S) ⊗ₜ[R] y)) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x) := by simp [TensorProduct.smul_tmul']
        _ = s • (((1 : S) ⊗ₜ[R] y) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x)) :=
            TensorProduct.smul_tmul' s ((1 : S) ⊗ₜ[R] y) ((1 : S) ⊗ₜ[R] x)
        _ = ((1 : S) ⊗ₜ[R] y) ⊗ₜ[S] (s ⊗ₜ[R] x) := hswap
    rw [hlhs]
  | add z₁ z₂ hz₁ hz₂ => rw [tmul_add, map_add, map_add, hz₁, hz₂]

/-- Pointwise form of base-change compatibility for `koszulBraiding`. -/
theorem koszulBraiding_distribBaseChange_apply (S : Type*) [CommRing S] [Algebra R S]
    (w : S ⊗[R] (L ⊗[R] M)) : AlgebraTensorModule.distribBaseChange R S M L
        ((koszulBraiding R a b L M).baseChange R S (L ⊗[R] M) (M ⊗[R] L) w) =
      koszulBraiding S a b (S ⊗[R] L) (S ⊗[R] M)
        (AlgebraTensorModule.distribBaseChange R S L M w) :=
  LinearEquiv.congr_fun (koszulBraiding_distribBaseChange R a b L M S) w

end KoszulBraidingAPI

/-! ### 3. Graded Picard group `GradedPic R` and base-change functoriality -/
/-- The **Knudsen–Mumford graded Picard group** $\mathrm{Pic}^{\mathbb{Z}}(R)$ of a commutative
ring $R$, consisting of pairs `(lineClass, rankDeg)` with `lineClass : CommRing.Pic R` and locally
constant integer degree `rankDeg : ℤ`. -/
@[ext]
structure GradedPic (R : Type u) [CommRing R] : Type u where
  /-- Underlying isomorphism class in $\mathrm{Pic}(R)$. -/
  lineClass : CommRing.Pic R
  /-- Integer rank/parity degree in $\mathbb{Z}$. -/
  rankDeg : ℤ

namespace GradedPic

section GroupStructure
variable {R : Type u} [CommRing R]
noncomputable instance : One (GradedPic R) := ⟨⟨1, 0⟩⟩

noncomputable instance : Mul (GradedPic R) :=
  ⟨fun x y ↦ ⟨x.lineClass * y.lineClass, x.rankDeg + y.rankDeg⟩⟩

noncomputable instance : Inv (GradedPic R) := ⟨fun x ↦ ⟨x.lineClass⁻¹, -x.rankDeg⟩⟩

noncomputable instance : Div (GradedPic R) :=
  ⟨fun x y ↦ ⟨x.lineClass / y.lineClass, x.rankDeg - y.rankDeg⟩⟩

noncomputable instance : Pow (GradedPic R) ℕ := ⟨fun x n ↦ ⟨x.lineClass ^ n, (n : ℤ) * x.rankDeg⟩⟩

noncomputable instance : Pow (GradedPic R) ℤ := ⟨fun x n ↦ ⟨x.lineClass ^ n, n * x.rankDeg⟩⟩

noncomputable instance : Inhabited (GradedPic R) := ⟨1⟩

/-- Underlying Picard class of `1 : GradedPic R`. -/
@[simp] theorem lineClass_one : (1 : GradedPic R).lineClass = 1 := rfl

/-- Integer rank degree of `1 : GradedPic R`. -/
@[simp] theorem rankDeg_one : (1 : GradedPic R).rankDeg = 0 := rfl

/-- Normalization of `⟨1, 0⟩` to `1 : GradedPic R`. -/
@[simp] theorem mk_one_zero : (⟨1, 0⟩ : GradedPic R) = 1 := rfl

/-- Underlying Picard class of a product in `GradedPic R`. -/
@[simp] theorem lineClass_mul (x y : GradedPic R) :
    (x * y).lineClass = x.lineClass * y.lineClass := rfl

/-- Integer rank degree of a product in `GradedPic R`. -/
@[simp] theorem rankDeg_mul (x y : GradedPic R) : (x * y).rankDeg = x.rankDeg + y.rankDeg := rfl

/-- Explicit pair multiplication in `GradedPic R`. -/
@[simp] theorem mk_mul_mk (L₁ L₂ : CommRing.Pic R) (a₁ a₂ : ℤ) :
    (⟨L₁, a₁⟩ : GradedPic R) * ⟨L₂, a₂⟩ = ⟨L₁ * L₂, a₁ + a₂⟩ := rfl

/-- Underlying Picard class of an inverse in `GradedPic R`. -/
@[simp] theorem lineClass_inv (x : GradedPic R) : x⁻¹.lineClass = x.lineClass⁻¹ := rfl

/-- Integer rank degree of an inverse in `GradedPic R`. -/
@[simp] theorem rankDeg_inv (x : GradedPic R) : x⁻¹.rankDeg = -x.rankDeg := rfl

/-- Explicit pair inversion in `GradedPic R`. -/
@[simp] theorem mk_inv (L : CommRing.Pic R) (a : ℤ) : (⟨L, a⟩ : GradedPic R)⁻¹ = ⟨L⁻¹, -a⟩ := rfl

/-- Underlying Picard class of a quotient in `GradedPic R`. -/
@[simp] theorem lineClass_div (x y : GradedPic R) :
    (x / y).lineClass = x.lineClass / y.lineClass := rfl

/-- Integer rank degree of a quotient in `GradedPic R`. -/
@[simp] theorem rankDeg_div (x y : GradedPic R) : (x / y).rankDeg = x.rankDeg - y.rankDeg := rfl

/-- Underlying Picard class of a natural power in `GradedPic R`. -/
@[simp] theorem lineClass_pow (x : GradedPic R) (n : ℕ) : (x ^ n).lineClass = x.lineClass ^ n :=
  rfl

/-- Integer rank degree of a natural power in `GradedPic R`. -/
@[simp] theorem rankDeg_pow (x : GradedPic R) (n : ℕ) :
    (x ^ n).rankDeg = (n : ℤ) * x.rankDeg := rfl

/-- Underlying Picard class of an integer power in `GradedPic R`. -/
@[simp] theorem lineClass_zpow (x : GradedPic R) (n : ℤ) : (x ^ n).lineClass = x.lineClass ^ n :=
  rfl

/-- Integer rank degree of an integer power in `GradedPic R`. -/
@[simp] theorem rankDeg_zpow (x : GradedPic R) (n : ℤ) : (x ^ n).rankDeg = n * x.rankDeg := rfl

noncomputable instance : CommGroup (GradedPic R) where
  mul := (· * ·)
  mul_assoc x y z := GradedPic.ext (mul_assoc _ _ _) (add_assoc _ _ _)
  one := 1
  one_mul x := GradedPic.ext (one_mul _) (zero_add _)
  mul_one x := GradedPic.ext (mul_one _) (add_zero _)
  npow n x := x ^ n
  npow_zero x := GradedPic.ext (pow_zero _) (by simp)
  npow_succ n x := GradedPic.ext (pow_succ _ _) (by
    change ((n + 1 : ℕ) : ℤ) * x.rankDeg = (n : ℤ) * x.rankDeg + x.rankDeg
    push_cast
    ring)
  inv := (·⁻¹)
  div := (· / ·)
  div_eq_mul_inv x y := GradedPic.ext (div_eq_mul_inv _ _) (sub_eq_add_neg _ _)
  zpow n x := x ^ n
  zpow_zero' x := GradedPic.ext (zpow_zero _) (zero_mul _)
  zpow_succ' n x := GradedPic.ext (DivInvMonoid.zpow_succ' n x.lineClass) (by
    change ((n + 1 : ℕ) : ℤ) * x.rankDeg = (n : ℤ) * x.rankDeg + x.rankDeg
    push_cast
    ring)
  zpow_neg' n x := GradedPic.ext (zpow_negSucc _ _) (by
    change (Int.negSucc n : ℤ) * x.rankDeg = -(((n + 1 : ℕ) : ℤ) * x.rankDeg)
    rw [Int.negSucc_eq]
    push_cast
    ring)
  inv_mul_cancel x := GradedPic.ext (inv_mul_cancel _) (neg_add_cancel _)
  mul_comm x y := GradedPic.ext (mul_comm _ _) (add_comm _ _)

/-- An element of `GradedPic R` equals `1` iff its Picard class is `1` and its degree is `0`. -/
theorem eq_one_iff (x : GradedPic R) : x = 1 ↔ x.lineClass = 1 ∧ x.rankDeg = 0 :=
  ⟨fun h ↦ ⟨congrArg lineClass h, congrArg rankDeg h⟩, fun ⟨hL, hd⟩ ↦ GradedPic.ext hL hd⟩

/-- A graded Picard class with nontrivial `lineClass` is nontrivial in `GradedPic R`. -/
theorem ne_one_of_lineClass_ne_one {x : GradedPic R} (h : x.lineClass ≠ 1) : x ≠ 1 :=
  fun hx ↦ h (congrArg lineClass hx)

/-- A graded Picard class with nonzero `rankDeg` is nontrivial in `GradedPic R`. -/
theorem ne_one_of_rankDeg_ne_zero {x : GradedPic R} (h : x.rankDeg ≠ 0) : x ≠ 1 :=
  fun hx ↦ h (congrArg rankDeg hx)

end GroupStructure

section Homomorphisms
variable (R : Type u) [CommRing R]
/-- Canonical degree-$0$ group embedding $\iota \colon \mathrm{Pic}(R) \hookrightarrow
\mathrm{Pic}^{\mathbb{Z}}(R)$ sending $[L] \mapsto ([L], 0)$. -/
noncomputable def ofPic : CommRing.Pic R →* GradedPic R where
  toFun L := ⟨L, 0⟩
  map_one' := rfl
  map_mul' _ _ := GradedPic.ext rfl (zero_add 0).symm

/-- Evaluation of `ofPic` as the degree-$0$ pair `⟨L, 0⟩`. -/
@[simp] theorem ofPic_apply (L : CommRing.Pic R) : ofPic R L = ⟨L, 0⟩ := rfl

/-- Underlying Picard class of `ofPic R L`. -/
@[simp] theorem lineClass_ofPic (L : CommRing.Pic R) : (ofPic R L).lineClass = L := rfl

/-- Integer rank degree of `ofPic R L` is $0$. -/
@[simp] theorem rankDeg_ofPic (L : CommRing.Pic R) : (ofPic R L).rankDeg = 0 := rfl

/-- The degree-$0$ embedding `ofPic R` is injective. -/
theorem ofPic_injective : Function.Injective (ofPic R) := fun _ _ h ↦ congrArg lineClass h

/-- Group homomorphism projecting `GradedPic R` onto `CommRing.Pic R`. -/
noncomputable def lineClassHom : GradedPic R →* CommRing.Pic R where
  toFun := lineClass
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `lineClassHom`. -/
@[simp] theorem lineClassHom_apply (x : GradedPic R) : lineClassHom R x = x.lineClass := rfl

/-- `lineClassHom R` splits `ofPic R`. -/
@[simp] theorem lineClassHom_comp_ofPic :
    (lineClassHom R).comp (ofPic R) = MonoidHom.id (CommRing.Pic R) := rfl

/-- Additive group homomorphism projecting `Additive (GradedPic R)` onto the integer rank degree
$\mathbb{Z}$. -/
def rankDegAddHom : Additive (GradedPic R) →+ ℤ where
  toFun x := (Additive.toMul x).rankDeg
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Alias for `rankDegAddHom`. -/
abbrev rankDegHom : Additive (GradedPic R) →+ ℤ := rankDegAddHom R

/-- Evaluation of `rankDegAddHom`. -/
@[simp] theorem rankDegAddHom_apply (x : Additive (GradedPic R)) :
    rankDegAddHom R x = (Additive.toMul x).rankDeg := rfl

/-- Evaluation of `rankDegHom` on `Additive.ofMul x`. -/
@[simp] theorem rankDegHom_apply (x : GradedPic R) :
    rankDegHom R (Additive.ofMul x) = x.rankDeg := rfl

/-- Surjectivity of `rankDegAddHom R` for every commutative ring $R$. -/
theorem surjective_rankDegAddHom : Function.Surjective (rankDegAddHom R) :=
  fun d ↦ ⟨Additive.ofMul ⟨1, d⟩, rfl⟩

/-- **Exactness of $1 \to \mathrm{Pic}(R) \to \mathrm{Pic}^{\mathbb{Z}}(R) \to \mathbb{Z} \to 0$.**
An element of `Additive (GradedPic R)` lies in `ker (rankDegAddHom R)` iff it lies in the range of
`ofPic R`. -/
theorem exact_ofPic_rankDegAddHom :
    Function.Exact (MonoidHom.toAdditive (ofPic R)) (rankDegAddHom R) := by
  intro x
  refine ⟨fun hx ↦ ⟨Additive.ofMul (Additive.toMul x).lineClass, ?_⟩, ?_⟩
  · apply Additive.toMul.injective
    exact GradedPic.ext rfl hx.symm
  · rintro ⟨L, rfl⟩
    rfl

/-- For every commutative ring $R$, `GradedPic R` is nontrivial since `⟨1, 1⟩ ≠ 1`. -/
instance nontrivial : Nontrivial (GradedPic R) :=
  ⟨⟨⟨1, 1⟩, 1, ne_one_of_rankDeg_ne_zero one_ne_zero⟩⟩

end Homomorphisms

section BaseChange

/-- Covariant base-change group homomorphism $\mathrm{Pic}^{\mathbb{Z}}(R) \to
\mathrm{Pic}^{\mathbb{Z}}(S)$ along an $R$-algebra $S$. -/
noncomputable def mapAlgebra (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S] :
    GradedPic R →* GradedPic S where
  toFun x := ⟨CommRing.Pic.mapAlgebra R S x.lineClass, x.rankDeg⟩
  map_one' := GradedPic.ext (map_one _) rfl
  map_mul' x y := GradedPic.ext (map_mul _ x.lineClass y.lineClass) rfl

/-- Evaluation of `GradedPic.mapAlgebra`. -/
@[simp] theorem mapAlgebra_apply (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (x : GradedPic R) :
    mapAlgebra R S x = ⟨CommRing.Pic.mapAlgebra R S x.lineClass, x.rankDeg⟩ := rfl

/-- Underlying Picard class after `GradedPic.mapAlgebra`. -/
@[simp] theorem lineClass_mapAlgebra (R : Type u) [CommRing R] (S : Type v) [CommRing S]
    [Algebra R S] (x : GradedPic R) :
    (mapAlgebra R S x).lineClass = CommRing.Pic.mapAlgebra R S x.lineClass := rfl

/-- `GradedPic.mapAlgebra` preserves the integer rank degree `rankDeg`. -/
@[simp] theorem rankDeg_mapAlgebra (R : Type u) [CommRing R] (S : Type v) [CommRing S]
    [Algebra R S] (x : GradedPic R) : (mapAlgebra R S x).rankDeg = x.rankDeg := rfl

/-- Identity functoriality of `GradedPic.mapAlgebra` applied to an element. -/
theorem mapAlgebra_self_apply {R : Type u} [CommRing R] (x : GradedPic R) :
    mapAlgebra R R x = x := GradedPic.ext CommRing.Pic.mapAlgebra_self_apply rfl

/-- Identity functoriality of `GradedPic.mapAlgebra` as a group homomorphism. -/
@[simp] theorem mapAlgebra_self (R : Type u) [CommRing R] :
    mapAlgebra R R = MonoidHom.id (GradedPic R) := by
  ext x
  · exact CommRing.Pic.mapAlgebra_self_apply
  · rfl

/-- Composition of `GradedPic.mapAlgebra` along a scalar tower $R \to S \to T$ on elements. -/
theorem mapAlgebra_mapAlgebra {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (x : GradedPic R) :
    mapAlgebra S T (mapAlgebra R S x) = mapAlgebra R T x :=
  GradedPic.ext CommRing.Pic.mapAlgebra_mapAlgebra rfl

/-- Composition functoriality of `GradedPic.mapAlgebra` along a scalar tower $R \to S \to T$. -/
theorem mapAlgebra_comp_mapAlgebra (R : Type u) (S : Type v) (T : Type w)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] : (mapAlgebra S T).comp (mapAlgebra R S) = mapAlgebra R T := by
  ext x
  · exact CommRing.Pic.mapAlgebra_mapAlgebra
  · rfl

/-- Covariant base-change group homomorphism $\mathrm{Pic}^{\mathbb{Z}}(R) \to
\mathrm{Pic}^{\mathbb{Z}}(S)$ along a ring homomorphism $\varphi \colon R \to S$. -/
noncomputable def mapRingHom {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) : GradedPic R →* GradedPic S where
  toFun x := ⟨CommRing.Pic.mapRingHom φ x.lineClass, x.rankDeg⟩
  map_one' := GradedPic.ext (map_one _) rfl
  map_mul' x y := GradedPic.ext (map_mul _ x.lineClass y.lineClass) rfl

/-- Evaluation of `GradedPic.mapRingHom`. -/
@[simp] theorem mapRingHom_apply {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : GradedPic R) :
    mapRingHom φ x = ⟨CommRing.Pic.mapRingHom φ x.lineClass, x.rankDeg⟩ := rfl

/-- Underlying Picard class after `GradedPic.mapRingHom`. -/
@[simp] theorem lineClass_mapRingHom {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : GradedPic R) :
    (mapRingHom φ x).lineClass = CommRing.Pic.mapRingHom φ x.lineClass := rfl

/-- `GradedPic.mapRingHom` preserves the integer rank degree `rankDeg`. -/
@[simp] theorem rankDeg_mapRingHom {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : GradedPic R) : (mapRingHom φ x).rankDeg = x.rankDeg := rfl

/-- Compatibility of `GradedPic.mapRingHom (algebraMap R S)` with `GradedPic.mapAlgebra R S`. -/
theorem mapRingHom_algebraMap (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S] :
    mapRingHom (algebraMap R S) = mapAlgebra R S := by
  ext x
  · simp [CommRing.Pic.mapRingHom_algebraMap]
  · rfl

/-- Identity functoriality of `GradedPic.mapRingHom` on elements. -/
theorem mapRingHom_id_apply {R : Type u} [CommRing R] (x : GradedPic R) :
    mapRingHom (RingHom.id R) x = x := GradedPic.ext CommRing.Pic.mapRingHom_id_apply rfl

/-- Identity functoriality of `GradedPic.mapRingHom`. -/
@[simp] theorem mapRingHom_id (R : Type u) [CommRing R] :
    mapRingHom (RingHom.id R) = MonoidHom.id (GradedPic R) := by
  ext x
  · exact CommRing.Pic.mapRingHom_id_apply
  · rfl

/-- Composition functoriality of `GradedPic.mapRingHom` on elements. -/
theorem mapRingHom_mapRingHom {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) (x : GradedPic R) :
    mapRingHom ψ (mapRingHom φ x) = mapRingHom (ψ.comp φ) x :=
  GradedPic.ext CommRing.Pic.mapRingHom_mapRingHom rfl

/-- Composition functoriality of `GradedPic.mapRingHom` as group homomorphisms. -/
theorem mapRingHom_comp_mapRingHom {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) :
    (mapRingHom ψ).comp (mapRingHom φ) = mapRingHom (ψ.comp φ) := by
  ext x
  · exact CommRing.Pic.mapRingHom_mapRingHom
  · rfl

end BaseChange

end GradedPic

/-! ### 4. Knudsen–Mumford graded determinants and direct-sum Koszul commutativity -/
/-- The **Knudsen–Mumford graded determinant class** $\det^{\mathbb{Z}}_r(P) := ([\bigwedge^r_R
P],\, r) \in \mathrm{Pic}^{\mathbb{Z}}(R)$ of a finitely generated projective $R$-module $P$ of
constant stalk rank $r$ on $\mathrm{Spec}(R)$. -/
noncomputable def gradedPicDet (R : Type u) [CommRing R] (r : ℕ) (P : Type*)
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) : GradedPic R :=
  ⟨CommRing.Pic.picardDet R r P hr, (r : ℤ)⟩

/-- Definitional equation for `gradedPicDet`. -/
theorem gradedPicDet_def (R : Type u) [CommRing R] (r : ℕ) (P : Type*)
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) :
    gradedPicDet R r P hr = ⟨CommRing.Pic.picardDet R r P hr, (r : ℤ)⟩ := rfl

section GradedPicDetAPI
variable {R : Type u} [CommRing R] {r r' : ℕ} {P : Type*}
  [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
/-- Underlying Picard class of `gradedPicDet R r P hr`. -/
@[simp] theorem lineClass_gradedPicDet (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) :
    (gradedPicDet R r P hr).lineClass = CommRing.Pic.picardDet R r P hr := rfl

/-- Integer rank degree of `gradedPicDet R r P hr`. -/
@[simp] theorem rankDeg_gradedPicDet (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) :
    (gradedPicDet R r P hr).rankDeg = (r : ℤ) := rfl

/-- Projection of `gradedPicDet` under `GradedPic.lineClassHom`. -/
@[simp] theorem lineClassHom_gradedPicDet
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) :
    GradedPic.lineClassHom R (gradedPicDet R r P hr) = CommRing.Pic.picardDet R r P hr := rfl

/-- Projection of `gradedPicDet` under `GradedPic.rankDegAddHom`. -/
@[simp] theorem rankDegAddHom_gradedPicDet
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) :
    GradedPic.rankDegAddHom R (Additive.ofMul (gradedPicDet R r P hr)) = (r : ℤ) := rfl

/-- Isomorphic constant-rank finite projective $R$-modules have equal `gradedPicDet`. -/
theorem gradedPicDet_congr {P' : Type*} [AddCommGroup P'] [Module R P']
    [Module.Finite R P'] [Module.Projective R P'] (e : P ≃ₗ[R] P')
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r)
    (hr' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P' p = r) :
    gradedPicDet R r P hr = gradedPicDet R r P' hr' :=
  GradedPic.ext (CommRing.Pic.picardDet_congr e hr hr') rfl

/-- Rewriting the constant stalk rank along an equality preserves `gradedPicDet`. -/
theorem gradedPicDet_congr_rank (hrr' : r = r')
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r)
    (hr' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r') :
    gradedPicDet R r P hr = gradedPicDet R r' P hr' := by
  subst hrr'
  rfl

/-- A finite projective $R$-module of constant stalk rank $0$ has trivial `gradedPicDet`. -/
@[simp] theorem gradedPicDet_zero (h0 : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = 0) :
    gradedPicDet R 0 P h0 = 1 := GradedPic.ext (CommRing.Pic.picardDet_zero h0) rfl

/-- Base-change commutation of `gradedPicDet` along an $R$-algebra $S$. -/
theorem mapAlgebra_gradedPicDet (S : Type v) [CommRing S] [Algebra R S]
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r)
    (hrS : ∀ q : PrimeSpectrum S, Module.rankAtStalk (R := S) (S ⊗[R] P) q = r :=
      fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P) q).trans (hr _)) :
    GradedPic.mapAlgebra R S (gradedPicDet R r P hr) = gradedPicDet S r (S ⊗[R] P) hrS :=
  GradedPic.ext (CommRing.Pic.mapAlgebra_picardDet S hr hrS) rfl

/-- Base-change commutation of `gradedPicDet` along a ring homomorphism $\varphi \colon R \to S$.
-/
theorem mapRingHom_gradedPicDet {S : Type v} [CommRing S] (φ : R →+* S)
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) :
    let : Algebra R S := φ.toAlgebra
    GradedPic.mapRingHom φ (gradedPicDet R r P hr) = gradedPicDet S r (S ⊗[R] P)
      (fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P) q).trans (hr _)) :=
  let : Algebra R S := φ.toAlgebra
  GradedPic.ext (CommRing.Pic.mapRingHom_picardDet φ hr) rfl

end GradedPicDetAPI
/-- For an invertible $R$-module $L$, `gradedPicDet R 1 L` equals `⟨CommRing.Pic.mk R L, 1⟩`. -/
@[simp] theorem gradedPicDet_one {R : Type u} [CommRing R] {L : Type*} [AddCommGroup L]
    [Module R L] [Module.Invertible R L] (h1 : ∀ p : PrimeSpectrum R, Module.rankAtStalk L p = 1 :=
      Module.Invertible.rankAtStalk_eq_one) :
    gradedPicDet R 1 L h1 = ⟨CommRing.Pic.mk R L, 1⟩ :=
  GradedPic.ext (CommRing.Pic.picardDet_one h1) rfl

/-- Every invertible $R$-module $L$ has `gradedPicDet R 1 L ≠ 1` since `rankDeg = 1 ≠ 0`. -/
theorem gradedPicDet_one_ne_one {R : Type u} [CommRing R] {L : Type*} [AddCommGroup L]
    [Module R L] [Module.Invertible R L] (h1 : ∀ p : PrimeSpectrum R, Module.rankAtStalk L p = 1 :=
      Module.Invertible.rankAtStalk_eq_one) :
    gradedPicDet R 1 L h1 ≠ 1 := GradedPic.ne_one_of_rankDeg_ne_zero (by simp)

/-- For a finitely generated free $R$-module $P$ of constant stalk rank $r$, `gradedPicDet R r P hr
= ⟨1, (r : ℤ)⟩`. -/
@[simp] theorem gradedPicDet_of_free {R : Type u} [CommRing R] {r : ℕ} {P : Type*}
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Free R P]
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) :
    gradedPicDet R r P hr = ⟨1, (r : ℤ)⟩ := GradedPic.ext (CommRing.Pic.picardDet_of_free hr) rfl

/-- Any free $R$-module of constant stalk rank $r \ge 1$ has `gradedPicDet ≠ 1` despite having
trivial underlying Picard class `lineClass = 1`. -/
theorem gradedPicDet_of_free_ne_one {R : Type u} [CommRing R] {r : ℕ} {P : Type*}
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Free R P]
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) (hr_pos : 1 ≤ r) :
    gradedPicDet R r P hr ≠ 1 :=
  GradedPic.ne_one_of_rankDeg_ne_zero (by
    rw [rankDeg_gradedPicDet]
    omega)

/-- The standard rank-$r$ free $R$-module `Fin r → R` has constant stalk rank $r$ at every prime
$\mathfrak{p} \in \mathrm{Spec}(R)$. -/
theorem rankAtStalk_fin_fun (R : Type u) [CommRing R] (r : ℕ) (p : PrimeSpectrum R) :
    Module.rankAtStalk (Fin r → R) p = r := by
  have hnt : Nontrivial R := ⟨⟨1, 0, fun h10 ↦ p.isPrime.ne_top
    ((Ideal.eq_top_iff_one p.asIdeal).mpr (h10 ▸ p.asIdeal.zero_mem))⟩⟩
  rw [congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := Fin r → R)) p,
    Pi.natCast_apply]
  exact Module.finrank_fin_fun R

/-- Explicit graded determinant of `Fin r → R`: `gradedPicDet R r (Fin r → R) = ⟨1, (r : ℤ)⟩`. -/
theorem gradedPicDet_fin_fun_eq (R : Type u) [CommRing R] (r : ℕ) :
    gradedPicDet R r (Fin r → R) (rankAtStalk_fin_fun R r) = ⟨1, (r : ℤ)⟩ :=
  gradedPicDet_of_free (rankAtStalk_fin_fun R r)

/-- Underlying Picard class of `gradedPicDet R r (Fin r → R)` is trivial (`= 1`). -/
theorem lineClass_gradedPicDet_fin_fun (R : Type u) [CommRing R] (r : ℕ) :
    (gradedPicDet R r (Fin r → R) (rankAtStalk_fin_fun R r)).lineClass = 1 := by simp

/-- **Graded nontriviality of positive-rank free modules.** Whenever $r \ge 1$, `gradedPicDet R r
(Fin r → R) ≠ 1` in `GradedPic R`, even though its `lineClass` is $1$. -/
theorem gradedPicDet_fin_fun_ne_one (R : Type u) [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    gradedPicDet R r (Fin r → R) (rankAtStalk_fin_fun R r) ≠ 1 :=
  gradedPicDet_of_free_ne_one (rankAtStalk_fin_fun R r) hr

/-- **Short-Exact Multiplicativity of `gradedPicDet`.** For a short exact sequence $0 \to P'
\xrightarrow{f} P \xrightarrow{g} P'' \to 0$ of finite projective $R$-modules of constant stalk
ranks $a$, $a + c$, and $c$, $\det^{\mathbb{Z}}_{a + c}(P) = \det^{\mathbb{Z}}_a(P') \cdot
\det^{\mathbb{Z}}_c(P'')$ in both Picard class and integer stalk rank. -/
theorem gradedPicDet_shortExact {R : Type u} [CommRing R] {P' P P'' : Type*}
    [AddCommGroup P'] [Module R P'] [Module.Finite R P'] [Module.Projective R P']
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup P''] [Module R P''] [Module.Finite R P''] [Module.Projective R P'']
    {f : P' →ₗ[R] P} {g : P →ₗ[R] P''}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) {a c : ℕ}
    (hP' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P' p = a)
    (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = a + c)
    (hP'' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P'' p = c) : gradedPicDet R (a + c) P hP =
      gradedPicDet R a P' hP' * gradedPicDet R c P'' hP'' :=
  GradedPic.ext (CommRing.Pic.picardDet_shortExact hf hfg hg hP' hP hP'') (Nat.cast_add a c)

/-- Exactness of the canonical split direct-sum sequence $P \xrightarrow{\mathrm{inl}} P \times Q
\xrightarrow{\mathrm{snd}} Q$. -/
theorem exact_inl_snd (R P Q : Type*) [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] :
    Function.Exact (LinearMap.inl R P Q) (LinearMap.snd R P Q) := by
  rintro ⟨p, q⟩
  refine ⟨fun hq ↦ ⟨p, Prod.ext rfl hq.symm⟩, ?_⟩
  rintro ⟨p', hp'⟩
  exact (congrArg Prod.snd hp').symm

/-- Direct-sum multiplicativity of `gradedPicDet` on `P × Q`. -/
theorem gradedPicDet_prod {R : Type u} [CommRing R] {a c : ℕ} {P Q : Type*}
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (ha : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = a)
    (hc : ∀ p : PrimeSpectrum R, Module.rankAtStalk Q p = c)
    (hac : ∀ p : PrimeSpectrum R, Module.rankAtStalk (P × Q) p = a + c :=
      Module.rankAtStalk_eq_add_of_exact (fun _ _ h ↦ congrArg Prod.fst h) (exact_inl_snd R P Q)
        (fun q ↦ ⟨(0, q), rfl⟩) ha hc) :
    gradedPicDet R (a + c) (P × Q) hac =
      gradedPicDet R a P ha * gradedPicDet R c Q hc :=
  gradedPicDet_shortExact (fun _ _ h ↦ congrArg Prod.fst h) (exact_inl_snd R P Q)
    (fun q ↦ ⟨(0, q), rfl⟩) ha hac hc

section GradedKnudsenMumfordPic
variable (R : Type u) [CommRing R] (r₀ r₁ : ℕ) (P₀ P₁ : Type*)
  [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀] [Module.Projective R P₀]
  [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁]
/-- The **two-term Knudsen–Mumford graded determinant class** $\det^{\mathbb{Z}}_{r_0, r_1}(P_0 \to
P_1) := ([\det_{r_0, r_1}(P_0 \to P_1)],\, r_0 - r_1) \in \mathrm{Pic}^{\mathbb{Z}}(R)$ of finite
projective $R$-modules $P_0, P_1$ of constant stalk ranks $r_0, r_1$. -/
noncomputable def gradedKnudsenMumfordPic
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) : GradedPic R :=
  ⟨CommRing.Pic.knudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁, (r₀ : ℤ) - (r₁ : ℤ)⟩

/-- Definitional equation for `gradedKnudsenMumfordPic`. -/
theorem gradedKnudsenMumfordPic_def (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁ =
      ⟨CommRing.Pic.knudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁, (r₀ : ℤ) - (r₁ : ℤ)⟩ := rfl

/-- Underlying Picard class of `gradedKnudsenMumfordPic`. -/
@[simp] theorem lineClass_gradedKnudsenMumfordPic
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    (gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁).lineClass =
      CommRing.Pic.knudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁ := rfl

/-- Integer Euler-characteristic rank degree $r_0 - r_1$ of `gradedKnudsenMumfordPic`. -/
@[simp] theorem rankDeg_gradedKnudsenMumfordPic
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    (gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁).rankDeg = (r₀ : ℤ) - (r₁ : ℤ) := rfl

/-- Factorization `gradedKnudsenMumfordPic = gradedPicDet P₀ * (gradedPicDet P₁)⁻¹`. -/
theorem gradedKnudsenMumfordPic_eq_mul_inv
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁ =
      gradedPicDet R r₀ P₀ hr₀ * (gradedPicDet R r₁ P₁ hr₁)⁻¹ :=
  GradedPic.ext (CommRing.Pic.knudsenMumfordPic_eq_mul_inv R r₀ r₁ P₀ P₁ hr₀ hr₁)
    (sub_eq_add_neg (r₀ : ℤ) (r₁ : ℤ))

/-- Quotient form `gradedKnudsenMumfordPic = gradedPicDet P₀ / gradedPicDet P₁`. -/
theorem gradedKnudsenMumfordPic_eq_div (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁ =
      gradedPicDet R r₀ P₀ hr₀ / gradedPicDet R r₁ P₁ hr₁ := by
  rw [div_eq_mul_inv]
  exact gradedKnudsenMumfordPic_eq_mul_inv R r₀ r₁ P₀ P₁ hr₀ hr₁

/-- Swapping $P_0$ and $P_1$ (cohomological shift $[1]$) inverts `gradedKnudsenMumfordPic`. -/
theorem gradedKnudsenMumfordPic_swap (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    gradedKnudsenMumfordPic R r₁ r₀ P₁ P₀ hr₁ hr₀ =
      (gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁)⁻¹ := by
  rw [gradedKnudsenMumfordPic_eq_div, gradedKnudsenMumfordPic_eq_div, inv_div]

end GradedKnudsenMumfordPic

section GradedKnudsenMumfordAPI
variable {R : Type u} [CommRing R] {r₀ r₁ : ℕ} {P₀ P₁ : Type*}
  [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀] [Module.Projective R P₀]
  [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁]
/-- Termwise `LinearEquiv` congruence of `gradedKnudsenMumfordPic`. -/
theorem gradedKnudsenMumfordPic_congr {P₀' P₁' : Type*}
    [AddCommGroup P₀'] [Module R P₀'] [Module.Finite R P₀'] [Module.Projective R P₀']
    [AddCommGroup P₁'] [Module R P₁'] [Module.Finite R P₁'] [Module.Projective R P₁']
    (e₀ : P₀ ≃ₗ[R] P₀') (e₁ : P₁ ≃ₗ[R] P₁')
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (hr₀' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀' p = r₀)
    (hr₁' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁' p = r₁) :
    gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁ =
      gradedKnudsenMumfordPic R r₀ r₁ P₀' P₁' hr₀' hr₁' := by
  rw [gradedKnudsenMumfordPic_eq_mul_inv, gradedKnudsenMumfordPic_eq_mul_inv,
    gradedPicDet_congr e₀ hr₀ hr₀', gradedPicDet_congr e₁ hr₁ hr₁']

/-- An $R$-linear isomorphism $e \colon P_0 \simeq_R P_1$ between finite projective $R$-modules of
constant stalk rank $r$ trivializes `gradedKnudsenMumfordPic R r r P₀ P₁ = 1`. -/
theorem gradedKnudsenMumfordPic_of_linearEquiv {r : ℕ} (e : P₀ ≃ₗ[R] P₁)
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r) :
    gradedKnudsenMumfordPic R r r P₀ P₁ hr₀ hr₁ = 1 := by
  rw [gradedKnudsenMumfordPic_eq_mul_inv, gradedPicDet_congr e hr₀ hr₁, mul_inv_cancel]

/-- **Projective Resolution Identity in `GradedPic R`.** For an exact sequence $0 \to P_0
\xrightarrow{d} P_1 \xrightarrow{q} Q \to 0$ of finite projective $R$-modules of constant stalk
ranks $r_0$, $r_0 + k$, and $k$, $\det^{\mathbb{Z}}_{r_0, r_0 + k}(P_0 \to P_1) =
(\det^{\mathbb{Z}}_k(Q))^{-1}$. -/
theorem gradedKnudsenMumfordPic_of_exact {Q : Type*}
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    {d : P₀ →ₗ[R] P₁} {q : P₁ →ₗ[R] Q}
    (hd : Function.Injective d) (hdq : Function.Exact d q) (hq : Function.Surjective q) {k : ℕ}
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₀ + k)
    (hQ : ∀ p : PrimeSpectrum R, Module.rankAtStalk Q p = k) :
    gradedKnudsenMumfordPic R r₀ (r₀ + k) P₀ P₁ hr₀ hr₁ = (gradedPicDet R k Q hQ)⁻¹ :=
  GradedPic.ext (CommRing.Pic.knudsenMumfordPic_of_exact hd hdq hq hr₀ hr₁ hQ) (by
    change (r₀ : ℤ) - ((r₀ + k : ℕ) : ℤ) = -(k : ℤ)
    push_cast
    ring)

/-- **Base-Change Commutation of `gradedKnudsenMumfordPic` along an $R$-algebra $S$.** -/
theorem mapAlgebra_gradedKnudsenMumfordPic (S : Type v) [CommRing S] [Algebra R S]
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (hr₀S : ∀ q : PrimeSpectrum S, Module.rankAtStalk (R := S) (S ⊗[R] P₀) q = r₀ :=
      fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P₀) q).trans (hr₀ _))
    (hr₁S : ∀ q : PrimeSpectrum S, Module.rankAtStalk (R := S) (S ⊗[R] P₁) q = r₁ :=
      fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P₁) q).trans (hr₁ _)) :
    GradedPic.mapAlgebra R S (gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁) =
      gradedKnudsenMumfordPic S r₀ r₁ (S ⊗[R] P₀) (S ⊗[R] P₁) hr₀S hr₁S :=
  GradedPic.ext (CommRing.Pic.mapAlgebra_knudsenMumfordPic S hr₀ hr₁ hr₀S hr₁S) rfl

/-- Ring-homomorphism form of base-change commutation for `gradedKnudsenMumfordPic`. -/
theorem mapRingHom_gradedKnudsenMumfordPic {S : Type v} [CommRing S] (φ : R →+* S)
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    let : Algebra R S := φ.toAlgebra
    GradedPic.mapRingHom φ (gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁) =
      gradedKnudsenMumfordPic S r₀ r₁ (S ⊗[R] P₀) (S ⊗[R] P₁)
        (fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P₀) q).trans (hr₀ _))
        (fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P₁) q).trans (hr₁ _)) :=
  let : Algebra R S := φ.toAlgebra
  GradedPic.ext (CommRing.Pic.mapRingHom_knudsenMumfordPic φ hr₀ hr₁) rfl

end GradedKnudsenMumfordAPI

section DirectSumKoszulCommutativity

private theorem exteriorAlgebra_ι_mul_comm {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (x y : M) : ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
      -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

private theorem exteriorAlgebra_ι_mul_ιMulti {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] : ∀ (c : ℕ) (v : M) (w : Fin c → M),
      ExteriorAlgebra.ι R v * ExteriorAlgebra.ιMulti R c w =
        ((-1 : ℤ) ^ c) • (ExteriorAlgebra.ιMulti R c w * ExteriorAlgebra.ι R v)
  | 0, v, w => by rw [ExteriorAlgebra.ιMulti_zero_apply, mul_one, one_mul, pow_zero, one_smul]
  | c + 1, v, w => by
    have hw : ExteriorAlgebra.ιMulti R (c + 1) w =
        ExteriorAlgebra.ι R (w 0) * ExteriorAlgebra.ιMulti R c (Fin.tail w) := by
      rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ,
        List.prod_cons]
      rfl
    rw [hw, ← mul_assoc, exteriorAlgebra_ι_mul_comm v (w 0), neg_mul, mul_assoc,
      exteriorAlgebra_ι_mul_ιMulti c v (Fin.tail w), mul_smul_comm, ← neg_smul, ← mul_assoc,
      pow_succ]
    congr 1
    ring

private theorem exteriorAlgebra_ιMulti_mul_comm {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] : ∀ (a c : ℕ) (u : Fin a → M) (w : Fin c → M),
      ExteriorAlgebra.ιMulti R a u * ExteriorAlgebra.ιMulti R c w =
        koszulSign (a : ℤ) (c : ℤ) •
          (ExteriorAlgebra.ιMulti R c w * ExteriorAlgebra.ιMulti R a u)
  | 0, c, u, w => by
    rw [ExteriorAlgebra.ιMulti_zero_apply, one_mul, mul_one, Nat.cast_zero, koszulSign_zero_left,
      one_smul]
  | a + 1, c, u, w => by
    have hu : ExteriorAlgebra.ιMulti R (a + 1) u =
        ExteriorAlgebra.ι R (u 0) * ExteriorAlgebra.ιMulti R a (Fin.tail u) := by
      rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ,
        List.prod_cons]
      rfl
    rw [hu, mul_assoc, exteriorAlgebra_ιMulti_mul_comm a c (Fin.tail u) w, mul_smul_comm,
      ← mul_assoc, exteriorAlgebra_ι_mul_ιMulti c (u 0) w, smul_mul_assoc, smul_smul, mul_assoc,
      koszulSign_natCast, koszulSign_natCast, add_mul, one_mul, pow_add, mul_comm ((-1 : ℤ) ^ _)]

private theorem ext_ιMulti_local {R M Q : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] {n : ℕ} {ψ₁ ψ₂ : (⋀[R]^n M) →ₗ[R] Q}
    (h : ∀ u : Fin n → M, ψ₁ (exteriorPower.ιMulti R n u) = ψ₂ (exteriorPower.ιMulti R n u)) :
    ψ₁ = ψ₂ := by
  apply LinearMap.ext
  intro y
  have hy : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := M))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hy using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨u, rfl⟩ := hm
    exact h u
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ hz => simp [hz]

/-- **Canonical Knudsen–Mumford direct-sum determinant isomorphism** $(\bigwedge^a_R P) \otimes_R
(\bigwedge^c_R Q) \simeq_R \bigwedge^{a+c}_R (P \times Q)$ associated to $0 \to P
\xrightarrow{\mathrm{inl}} P \times Q \xrightarrow{\mathrm{snd}} Q \to 0$. -/
noncomputable def directSumDetEquiv (R : Type*) [CommRing R] (a c : ℕ) (P Q : Type*)
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (ha : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = a)
    (hc : ∀ p : PrimeSpectrum R, Module.rankAtStalk Q p = c) :
    (⋀[R]^a P) ⊗[R] (⋀[R]^c Q) ≃ₗ[R] ⋀[R]^(a + c) (P × Q) :=
  exteriorPower.projectiveShortExactDetEquiv (fun _ _ h ↦ congrArg Prod.fst h)
    (exact_inl_snd R P Q) (fun q ↦ ⟨(0, q), rfl⟩) ha hc

/-- Action of `directSumDetEquiv` on elementary wedges. -/
@[simp] theorem directSumDetEquiv_tmul_ιMulti {R : Type*} [CommRing R] {a c : ℕ} {P Q : Type*}
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (ha : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = a)
    (hc : ∀ p : PrimeSpectrum R, Module.rankAtStalk Q p = c) (u : Fin a → P) (w : Fin c → Q) :
    directSumDetEquiv R a c P Q ha hc
        (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c w) =
      exteriorPower.ιMulti R (a + c)
        (Fin.append (LinearMap.inl R P Q ∘ u) (LinearMap.inr R P Q ∘ w)) := by
  have hsec : ⇑(LinearMap.snd R P Q) ∘ ⇑(LinearMap.inr R P Q) ∘ w = w := funext fun _ ↦ rfl
  rw [← hsec, directSumDetEquiv]
  exact exteriorPower.projectiveShortExactDetEquiv_tmul_ιMulti
    (fun _ _ h ↦ congrArg Prod.fst h) (exact_inl_snd R P Q) (fun q ↦ ⟨(0, q), rfl⟩) ha hc
    u (LinearMap.inr R P Q ∘ w)

/-- Inverse action of `directSumDetEquiv` on appended elementary wedges. -/
theorem directSumDetEquiv_symm_ιMulti {R : Type*} [CommRing R] {a c : ℕ} {P Q : Type*}
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (ha : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = a)
    (hc : ∀ p : PrimeSpectrum R, Module.rankAtStalk Q p = c) (u : Fin a → P) (w : Fin c → Q) :
    (directSumDetEquiv R a c P Q ha hc).symm
        (exteriorPower.ιMulti R (a + c)
          (Fin.append (LinearMap.inl R P Q ∘ u) (LinearMap.inr R P Q ∘ w))) =
      exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c w :=
  (directSumDetEquiv R a c P Q ha hc).symm_apply_eq.mpr
    (directSumDetEquiv_tmul_ιMulti ha hc u w).symm

/-- **Knudsen–Mumford Direct-Sum Koszul Commutativity Theorem (*Math. Scand.* 39 (1976), §1, Prop.
1).** For constant-rank finite projective $R$-modules $P, Q$ of stalk ranks $a, c$,
`LinearEquiv.prodComm R P Q` acts on top exterior powers compatibly with `directSumDetEquiv` via
the Koszul sign braiding `koszulBraiding R (a : ℤ) (c : ℤ)`. -/
theorem exteriorPower_prodComm_directSumDetEquiv {R : Type*} [CommRing R] {a c : ℕ}
    {P Q : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (ha : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = a)
    (hc : ∀ p : PrimeSpectrum R, Module.rankAtStalk Q p = c) :
    (directSumDetEquiv R a c P Q ha hc).trans
        ((LinearEquiv.prodComm R P Q).exteriorPower (a + c)) =
      (koszulBraiding R (a : ℤ) (c : ℤ) (⋀[R]^a P) (⋀[R]^c Q)).trans
        ((directSumDetEquiv R c a Q P hc ha).trans
          (LinearEquiv.ofEq (⋀[R]^(c + a) (Q × P)) (⋀[R]^(a + c) (Q × P))
            (congrArg (fun n ↦ ⋀[R]^n (Q × P)) (add_comm c a)))) := by
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext (ext_ιMulti_local fun u ↦ ext_ιMulti_local fun w ↦ ?_)
  change (LinearEquiv.prodComm R P Q).exteriorPower (a + c)
      (directSumDetEquiv R a c P Q ha hc
        (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c w)) =
    LinearEquiv.ofEq (⋀[R]^(c + a) (Q × P)) (⋀[R]^(a + c) (Q × P))
      (congrArg (fun n ↦ ⋀[R]^n (Q × P)) (add_comm c a))
      (directSumDetEquiv R c a Q P hc ha
        (koszulBraiding R (a : ℤ) (c : ℤ) (⋀[R]^a P) (⋀[R]^c Q)
          (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c w)))
  rw [directSumDetEquiv_tmul_ιMulti, koszulBraiding_tmul, map_zsmul, map_zsmul,
    directSumDetEquiv_tmul_ιMulti]
  have hswap : (LinearEquiv.prodComm R P Q).exteriorPower (a + c)
      (exteriorPower.ιMulti R (a + c)
        (Fin.append (LinearMap.inl R P Q ∘ u) (LinearMap.inr R P Q ∘ w))) =
      exteriorPower.ιMulti R (a + c)
        (Fin.append (LinearMap.inr R Q P ∘ u) (LinearMap.inl R Q P ∘ w)) := by
    change exteriorPower.map (a + c) (LinearEquiv.prodComm R P Q).toLinearMap _ = _
    rw [exteriorPower.map_apply_ιMulti]
    refine congrArg (exteriorPower.ιMulti R (a + c)) (funext fun i ↦ ?_)
    exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  rw [hswap]
  apply Subtype.ext
  have hcast : ∀ {m n : ℕ} (hmn : m = n) (z : ⋀[R]^m (Q × P)),
      ((LinearEquiv.ofEq (⋀[R]^m (Q × P)) (⋀[R]^n (Q × P))
        (congrArg (fun k ↦ ⋀[R]^k (Q × P)) hmn) z : ⋀[R]^n (Q × P)) :
        ExteriorAlgebra R (Q × P)) = (z : ExteriorAlgebra R (Q × P)) := by
    rintro m n rfl z
    rfl
  have hcoe : ∀ (k : ℤ) (z : ⋀[R]^(a + c) (Q × P)),
      ((k • z : ⋀[R]^(a + c) (Q × P)) : ExteriorAlgebra R (Q × P)) =
        k • (z : ExteriorAlgebra R (Q × P)) :=
    fun k z ↦ map_zsmul (⋀[R]^(a + c) (Q × P)).subtype k z
  rw [hcoe, hcast (add_comm c a), exteriorPower.ιMulti_apply_coe,
    exteriorPower.ιMulti_apply_coe, ← ExteriorAlgebra.ιMulti_mul_ιMulti,
    ← ExteriorAlgebra.ιMulti_mul_ιMulti]
  exact exteriorAlgebra_ιMulti_mul_comm a c (LinearMap.inr R Q P ∘ u) (LinearMap.inl R Q P ∘ w)

/-- Symmetric diagonal specialization ($P = Q$, $a = c$): `prodComm` acts on `directSumDetEquiv`
strictly via `koszulBraiding R (a : ℤ) (a : ℤ)` without degree-cast transport. -/
theorem exteriorPower_prodComm_directSumDetEquiv_symm {R : Type*} [CommRing R] {a : ℕ}
    {P : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (ha : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = a) :
    (directSumDetEquiv R a a P P ha ha).trans
        ((LinearEquiv.prodComm R P P).exteriorPower (a + a)) =
      (koszulBraiding R (a : ℤ) (a : ℤ) (⋀[R]^a P) (⋀[R]^a P)).trans
        (directSumDetEquiv R a a P P ha ha) := by
  rw [exteriorPower_prodComm_directSumDetEquiv ha ha]
  rfl

end DirectSumKoszulCommutativity

/-! ### 5. Non-vacuity witnesses (`ℤ[√-5]`) and Koszul-sign necessity counterexample (`ℤ × ℤ`) -/

section ZsqrtdWitness

/-- Over $\mathbb{Z}[\sqrt{-5}]$, the graded determinant of $\mathfrak{p} = (2, 1 + \sqrt{-5})$ has
nontrivial underlying Picard class `lineClass ≠ 1`. -/
theorem lineClass_gradedPicDet_zsqrtdNegFiveIdeal_ne_one :
    (gradedPicDet (Zsqrtd (-5)) 1 Zsqrtd.zsqrtdNegFiveIdeal
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal).lineClass ≠ 1 :=
  Zsqrtd.picardDet_zsqrtdNegFiveIdeal_ne_one Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal

/-- Over $\mathbb{Z}[\sqrt{-5}]$, `gradedPicDet` of $\mathfrak{p} = (2, 1 + \sqrt{-5})$ has integer
rank degree $1$. -/
@[simp] theorem rankDeg_gradedPicDet_zsqrtdNegFiveIdeal :
    (gradedPicDet (Zsqrtd (-5)) 1 Zsqrtd.zsqrtdNegFiveIdeal
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal).rankDeg = 1 := rfl

/-- `gradedPicDet` distinguishes the rank-$1$ projective ideal $\mathfrak{p} = (2, 1 + \sqrt{-5})$
from the trivial rank-$1$ free class `⟨1, 1⟩`. -/
theorem gradedPicDet_zsqrtdNegFiveIdeal_ne_free :
    gradedPicDet (Zsqrtd (-5)) 1 Zsqrtd.zsqrtdNegFiveIdeal
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal ≠ ⟨1, 1⟩ := by
  intro h
  exact lineClass_gradedPicDet_zsqrtdNegFiveIdeal_ne_one (congrArg GradedPic.lineClass h)

/-- `gradedPicDet` of $\mathfrak{p} = (2, 1 + \sqrt{-5})$ is nontrivial in `GradedPic (Zsqrtd
(-5))`. -/
theorem gradedPicDet_zsqrtdNegFiveIdeal_ne_one :
    gradedPicDet (Zsqrtd (-5)) 1 Zsqrtd.zsqrtdNegFiveIdeal
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal ≠ 1 :=
  GradedPic.ne_one_of_lineClass_ne_one lineClass_gradedPicDet_zsqrtdNegFiveIdeal_ne_one

/-- Because $\mathfrak{p}^2 = (2)$ is principal in $\mathbb{Z}[\sqrt{-5}]$, the square of
`gradedPicDet (Zsqrtd (-5)) 1 zsqrtdNegFiveIdeal` equals `⟨1, 2⟩`. -/
theorem gradedPicDet_zsqrtdNegFiveIdeal_sq : gradedPicDet (Zsqrtd (-5)) 1 Zsqrtd.zsqrtdNegFiveIdeal
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal ^ 2 = ⟨1, 2⟩ := by
  refine GradedPic.ext ?_ (by decide)
  rw [GradedPic.lineClass_pow, lineClass_gradedPicDet]
  exact Zsqrtd.picardDet_zsqrtdNegFiveIdeal_sq Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal

/-- Underlying Picard class of `gradedPicDet ... ^ 2` is $1$ in `Pic (Zsqrtd (-5))`. -/
theorem lineClass_gradedPicDet_zsqrtdNegFiveIdeal_sq :
    (gradedPicDet (Zsqrtd (-5)) 1 Zsqrtd.zsqrtdNegFiveIdeal
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal ^ 2).lineClass = 1 := by
  rw [gradedPicDet_zsqrtdNegFiveIdeal_sq]

/-- Even though `lineClass` has order $2$ in `Pic (Zsqrtd (-5))`, `gradedPicDet ... ^ 2 ≠ 1` in
`GradedPic (Zsqrtd (-5))` because its `rankDeg` is $2 \neq 0$. -/
theorem gradedPicDet_zsqrtdNegFiveIdeal_sq_ne_one :
    gradedPicDet (Zsqrtd (-5)) 1 Zsqrtd.zsqrtdNegFiveIdeal
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal ^ 2 ≠ 1 := by
  rw [gradedPicDet_zsqrtdNegFiveIdeal_sq]
  exact GradedPic.ne_one_of_rankDeg_ne_zero (by decide)

/-- The two-term Knudsen–Mumford graded determinant of $\mathfrak{p} \to \mathbb{Z}[\sqrt{-5}]$ has
Euler-characteristic rank degree $1 - 1 = 0$. -/
theorem rankDeg_gradedKnudsenMumfordPic_zsqrtdNegFiveIdeal :
    (gradedKnudsenMumfordPic (Zsqrtd (-5)) 1 1 Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5))
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal (congrFun Module.rankAtStalk_self)).rankDeg = 0 := rfl

/-- Underlying Picard class of `gradedKnudsenMumfordPic` for $\mathfrak{p} \to
\mathbb{Z}[\sqrt{-5}]$ is nontrivial (`≠ 1`). -/
theorem lineClass_gradedKnudsenMumfordPic_zsqrtdNegFiveIdeal_ne_one :
    (gradedKnudsenMumfordPic (Zsqrtd (-5)) 1 1 Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5))
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal
      (congrFun Module.rankAtStalk_self)).lineClass ≠ 1 :=
  Zsqrtd.knudsenMumfordPic_zsqrtdNegFiveIdeal_ne_one
    Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal (congrFun Module.rankAtStalk_self)

/-- **Euler-characteristic-$0$ non-vacuity witness.** Over $\mathbb{Z}[\sqrt{-5}]$,
`gradedKnudsenMumfordPic` of $\mathfrak{p} \to \mathbb{Z}[\sqrt{-5}]$ has `rankDeg = 0` yet is
nontrivial (`≠ 1`) in `GradedPic (Zsqrtd (-5))`. -/
theorem gradedKnudsenMumfordPic_zsqrtdNegFiveIdeal_ne_one :
    gradedKnudsenMumfordPic (Zsqrtd (-5)) 1 1 Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5))
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal (congrFun Module.rankAtStalk_self) ≠ 1 :=
  GradedPic.ne_one_of_lineClass_ne_one lineClass_gradedKnudsenMumfordPic_zsqrtdNegFiveIdeal_ne_one

end ZsqrtdWitness

section KoszulSignSharpnessCounterexample

private def intPlaneDetAlt : (ℤ × ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ :=
  (Matrix.detRowAlternating : AlternatingMap ℤ (Fin 2 → ℤ) ℤ (Fin 2)).compLinearMap
    { toFun := fun x ↦ ![x.1, x.2]
      map_add' := fun x y ↦ funext fun i ↦ by
        fin_cases i
        · rfl
        · rfl
      map_smul' := fun r x ↦ funext fun i ↦ by
        fin_cases i
        · rfl
        · rfl }

private theorem intPlaneDetLinear_basisWedge :
    exteriorPower.alternatingMapLinearEquiv intPlaneDetAlt
        (exteriorPower.ιMulti ℤ 2 ![((1 : ℤ), (0 : ℤ)), (0, 1)]) = 1 := by
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  decide

/-- **Explicit Koszul-Sign Action of Coordinate Swap on $\bigwedge^2_{\mathbb{Z}}(\mathbb{Z} \times
\mathbb{Z})$ (Knudsen–Mumford 1976, §1 Remark).** On the direct sum $\mathbb{Z} \times \mathbb{Z}$
of two rank-$1$ free $\mathbb{Z}$-modules, `LinearEquiv.prodComm ℤ ℤ ℤ` multiplies the basis wedge
`(1, 0) ∧ (0, 1)` by `koszulSign 1 1 = -1`. -/
theorem exteriorPower_prodComm_basisWedge_int : (LinearEquiv.prodComm ℤ ℤ ℤ).exteriorPower 2
        (exteriorPower.ιMulti ℤ 2 ![((1 : ℤ), (0 : ℤ)), (0, 1)]) =
      koszulSign 1 1 • exteriorPower.ιMulti ℤ 2 ![((1 : ℤ), (0 : ℤ)), (0, 1)] := by
  change exteriorPower.map 2 (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap _ = _
  rw [exteriorPower.map_apply_ιMulti, koszulSign_one_one, neg_one_zsmul]
  have hcomp : ((LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap ∘ ![((1 : ℤ), (0 : ℤ)), (0, 1)] :
      Fin 2 → ℤ × ℤ) = ![((1 : ℤ), (0 : ℤ)), (0, 1)] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i
    · rfl
    · rfl
  rw [hcomp]
  exact AlternatingMap.map_swap (exteriorPower.ιMulti ℤ 2) ![((1 : ℤ), (0 : ℤ)), (0, 1)]
    (by decide : (0 : Fin 2) ≠ 1)

/-- The basis wedge `(1, 0) ∧ (0, 1)` in `⋀[ℤ]^2 (ℤ × ℤ)` is nonzero. -/
theorem basisWedge_int_ne_zero : exteriorPower.ιMulti ℤ 2 ![((1 : ℤ), (0 : ℤ)), (0, 1)] ≠ 0 := by
  intro h0
  have h1 : exteriorPower.alternatingMapLinearEquiv intPlaneDetAlt
      (exteriorPower.ιMulti ℤ 2 ![((1 : ℤ), (0 : ℤ)), (0, 1)]) = 0 := by
    rw [h0, map_zero]
  rw [intPlaneDetLinear_basisWedge] at h1
  exact one_ne_zero h1

/-- Because `-1 ≠ (1 : ℤ)` and `(1, 0) ∧ (0, 1) ≠ 0`, the coordinate swap `prodComm` does **not**
fix the basis wedge `(1, 0) ∧ (0, 1)` in `⋀[ℤ]^2 (ℤ × ℤ)`. -/
theorem exteriorPower_prodComm_basisWedge_int_ne_self :
    (LinearEquiv.prodComm ℤ ℤ ℤ).exteriorPower 2
        (exteriorPower.ιMulti ℤ 2 ![((1 : ℤ), (0 : ℤ)), (0, 1)]) ≠
      exteriorPower.ιMulti ℤ 2 ![((1 : ℤ), (0 : ℤ)), (0, 1)] := by
  intro heq
  have hval := congrArg (exteriorPower.alternatingMapLinearEquiv intPlaneDetAlt) heq
  rw [exteriorPower_prodComm_basisWedge_int, map_zsmul, intPlaneDetLinear_basisWedge,
    koszulSign_one_one] at hval
  exact (by decide : (-1 : ℤ) ≠ 1) hval

/-- On $\mathbb{Z} \oplus \mathbb{Z}$, `directSumDetEquiv` commutes with `(prodComm).exteriorPower
2` via the signed `koszulBraiding ℤ 1 1`. -/
theorem directSumDetEquiv_int_comm_koszulBraiding
    (h1 : ∀ p : PrimeSpectrum ℤ, Module.rankAtStalk ℤ p = 1 := congrFun Module.rankAtStalk_self) :
    (directSumDetEquiv ℤ 1 1 ℤ ℤ h1 h1).trans ((LinearEquiv.prodComm ℤ ℤ ℤ).exteriorPower 2) =
      (koszulBraiding ℤ 1 1 (⋀[ℤ]^1 ℤ) (⋀[ℤ]^1 ℤ)).trans (directSumDetEquiv ℤ 1 1 ℤ ℤ h1 h1) :=
  exteriorPower_prodComm_directSumDetEquiv_symm h1

/-- **Koszul-Sign Necessity Counterexample (Knudsen–Mumford 1976, §1).** Replacing the signed
`koszulBraiding ℤ 1 1` by the unsigned `TensorProduct.comm ℤ (⋀[ℤ]^1 ℤ) (⋀[ℤ]^1 ℤ)` **fails** to
commute with `(LinearEquiv.prodComm ℤ ℤ ℤ).exteriorPower 2` under `directSumDetEquiv`. -/
theorem not_comm_unsigned_directSumDetEquiv_int
    (h1 : ∀ p : PrimeSpectrum ℤ, Module.rankAtStalk ℤ p = 1 := congrFun Module.rankAtStalk_self) :
    (directSumDetEquiv ℤ 1 1 ℤ ℤ h1 h1).trans ((LinearEquiv.prodComm ℤ ℤ ℤ).exteriorPower 2) ≠
      (TensorProduct.comm ℤ (⋀[ℤ]^1 ℤ) (⋀[ℤ]^1 ℤ)).trans (directSumDetEquiv ℤ 1 1 ℤ ℤ h1 h1) := by
  intro hbad
  let e1 : ⋀[ℤ]^1 ℤ := exteriorPower.ιMulti ℤ 1 ![1]
  have happ : Fin.append (LinearMap.inl ℤ ℤ ℤ ∘ ![(1 : ℤ)]) (LinearMap.inr ℤ ℤ ℤ ∘ ![(1 : ℤ)]) =
      ![((1 : ℤ), (0 : ℤ)), (0, 1)] := by
    funext i
    fin_cases i
    · rfl
    · rfl
  have heval := LinearEquiv.congr_fun hbad (e1 ⊗ₜ[ℤ] e1)
  simp only [LinearEquiv.trans_apply, TensorProduct.comm_tmul, e1,
    directSumDetEquiv_tmul_ιMulti, happ] at heval
  exact exteriorPower_prodComm_basisWedge_int_ne_self heval

end KoszulSignSharpnessCounterexample

end AlgebraicGeometry.Arakelov
