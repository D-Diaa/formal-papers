module
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
/-!
# Harish-Chandra Elliptic Weyl Character Theory for Real Reductive Unitary Signature Groups
Discrete-series character theory on the compact Cartan torus $T \subset U(p) \times U(q) \subset
U(p, q)$ ($n = p + q \ge 2$, $q_G = p q$) and general positive-root gradings, following
Harish-Chandra (1966), *Discrete series for semisimple Lie groups II*, Acta Math. 116, 1–111
(Theorem 13 and Corollary 1 to Lemma 83), and M. Atiyah and W. Schmid (1977), *A geometric
construction of the discrete series for semisimple Lie groups*, Invent. Math. 42, 1–62 (Theorem
4.1).
-/
@[expose] public section
namespace RepresentationTheory.RealReductive.EllipticWeylCharacter
/-- Positive-root partition into $m_c$ compact and $m_n$ noncompact vectors in $\mathbb{Z}^r$. -/
structure EllipticRootGrading (r mc mn : ℕ) where
  /-- Integer coordinate vectors of the positive compact roots in $\mathbb{Z}^r$. -/
  compactPosRoot : Fin mc → Fin r → ℤ
  /-- Integer coordinate vectors of the positive noncompact roots in $\mathbb{Z}^r$. -/
  noncompactPosRoot : Fin mn → Fin r → ℤ
theorem EllipticRootGrading.ext {r mc mn : ℕ} {G₁ G₂ : EllipticRootGrading r mc mn} (hc :
    G₁.compactPosRoot = G₂.compactPosRoot) (hn : G₁.noncompactPosRoot = G₂.noncompactPosRoot) : G₁
    = G₂ := congrArg₂ EllipticRootGrading.mk hc hn
theorem EllipticRootGrading.ext_iff {r mc mn : ℕ} (G₁ G₂ : EllipticRootGrading r mc mn) : G₁ = G₂ ↔
    G₁.compactPosRoot = G₂.compactPosRoot ∧ G₁.noncompactPosRoot = G₂.noncompactPosRoot := ⟨fun h ↦
    ⟨congrArg _ h, congrArg _ h⟩, fun h ↦ EllipticRootGrading.ext h.1 h.2⟩
/-- Scoped decidable equality on `EllipticRootGrading r mc mn`. -/
scoped instance instDecidableEqEllipticRootGrading {r mc mn : ℕ} : DecidableEq (EllipticRootGrading
    r mc mn) := fun G₁ G₂ ↦ decidable_of_iff _ (EllipticRootGrading.ext_iff G₁ G₂).symm
/-- Standard pairing $\langle \alpha, x \rangle = \sum_{j=1}^r \alpha_j x_j$. -/
def rootPairing {r : ℕ} (alpha : Fin r → ℤ) (x : Fin r → ℝ) : ℝ := ∑ j : Fin r, (alpha j : ℝ) * x j
/-- Single Weyl root factor $e^{i \theta / 2} - e^{-i \theta / 2}$ for $\theta \in \mathbb{R}$. -/
noncomputable def rootFactor (theta : ℝ) : ℂ := Complex.exp (Complex.I * (theta / 2)) - Complex.exp
    (-Complex.I * (theta / 2))
@[scoped simp] theorem rootFactor_zero : rootFactor 0 = 0 := by simp [rootFactor]
theorem rootFactor_eq_two_mul_I_mul_sin (theta : ℝ) : rootFactor theta = 2 * Complex.I * (Real.sin
    (theta / 2) : ℂ) := by
  rw [rootFactor, Complex.ofReal_sin, Complex.sin, Complex.ofReal_div, Complex.ofReal_ofNat, show
    -((theta : ℂ) / 2) * Complex.I = -Complex.I * ((theta : ℂ) / 2) by ring, show (theta : ℂ) / 2 *
    Complex.I = Complex.I * ((theta : ℂ) / 2) by ring]
  field_simp [Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring
@[scoped simp] theorem rootFactor_neg (theta : ℝ) : rootFactor (-theta) = -rootFactor theta := by
  rw [rootFactor_eq_two_mul_I_mul_sin, rootFactor_eq_two_mul_I_mul_sin, show (-theta) / 2 = -(theta
    / 2) by ring, Real.sin_neg, Complex.ofReal_neg]
  ring
theorem conj_rootFactor (theta : ℝ) : starRingEnd ℂ (rootFactor theta) = -rootFactor theta := by
  rw [rootFactor_eq_two_mul_I_mul_sin]
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  ring
theorem rootFactor_ne_zero_iff (theta : ℝ) : rootFactor theta ≠ 0 ↔ Real.sin (theta / 2) ≠ 0 := by
  rw [rootFactor_eq_two_mul_I_mul_sin, mul_ne_zero_iff, and_iff_right (mul_ne_zero two_ne_zero
    Complex.I_ne_zero), ne_eq, Complex.ofReal_eq_zero]
/-- Full Weyl denominator of an `EllipticRootGrading` as compact times noncompact root product. -/
noncomputable def gradingWeylDenominator {r mc mn : ℕ} (G : EllipticRootGrading r mc mn) (H : Fin r
    → ℝ) : ℂ := (∏ a : Fin mc, rootFactor (rootPairing (G.compactPosRoot a) H)) * ∏ b : Fin mn,
    rootFactor (rootPairing (G.noncompactPosRoot b) H)
/-- Standard rank-$4$ positive `EllipticRootGrading` for $U(3, 1)$ with $(m_c, m_n) = (3, 3)$. -/
def u31RootGrading : EllipticRootGrading 4 3 3 where
  compactPosRoot := ![![1, -1, 0, 0], ![1, 0, -1, 0], ![0, 1, -1, 0]]
  noncompactPosRoot := ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1]]
/-- Opposite-chamber rank-$4$ `EllipticRootGrading` for $U(3, 1)$ reversing every root sign. -/
def u31OppositeGrading : EllipticRootGrading 4 3 3 where
  compactPosRoot := ![![-1, 1, 0, 0], ![-1, 0, 1, 0], ![0, -1, 1, 0]]
  noncompactPosRoot := ![![-1, 0, 0, 1], ![0, -1, 0, 1], ![0, 0, -1, 1]]
/-- Standard rank-$4$ positive `EllipticRootGrading` for $U(2, 2)$. -/
def u22RootGrading : EllipticRootGrading 4 2 4 where
  compactPosRoot := ![![1, -1, 0, 0], ![0, 0, 1, -1]]
  noncompactPosRoot := ![![1, 0, -1, 0], ![1, 0, 0, -1], ![0, 1, -1, 0], ![0, 1, 0, -1]]
/-- Opposite-chamber rank-$4$ `EllipticRootGrading` for $U(2, 2)$ reversing every root sign. -/
def u22OppositeGrading : EllipticRootGrading 4 2 4 where
  compactPosRoot := ![![-1, 1, 0, 0], ![0, 0, -1, 1]]
  noncompactPosRoot := ![![-1, 0, 1, 0], ![-1, 0, 0, 1], ![0, -1, 1, 0], ![0, -1, 0, 1]]
theorem u31RootGrading_nondegenerate :
    u31RootGrading.compactPosRoot ≠ 0 ∧ u31RootGrading.noncompactPosRoot ≠ 0 :=
  ⟨fun hc ↦ by simpa [u31RootGrading] using congrFun (congrFun hc 0) 0,
    fun hn ↦ by simpa [u31RootGrading] using congrFun (congrFun hn 0) 0⟩
theorem u22RootGrading_nondegenerate :
    u22RootGrading.compactPosRoot ≠ 0 ∧ u22RootGrading.noncompactPosRoot ≠ 0 :=
  ⟨fun hc ↦ by simpa [u22RootGrading] using congrFun (congrFun hc 0) 0,
    fun hn ↦ by simpa [u22RootGrading] using congrFun (congrFun hn 0) 0⟩
private lemma castAdd_lt_natAdd_fin {p q : ℕ} (a : Fin p) (b : Fin q) : Fin.castAdd q a <
    Fin.natAdd p b := by
  simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  omega
/-- Ordered index pairs $\{(j, k) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n \mid j < k\}$. -/
def posRootPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun jk ↦ jk.1 < jk.2)
@[scoped simp] theorem mem_posRootPairs_iff {n : ℕ} (jk : Fin n × Fin n) :
    jk ∈ posRootPairs n ↔ jk.1 < jk.2 := by simp [posRootPairs]
private lemma prod_posRootPairs {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) : (∏ jk
    ∈ posRootPairs n, f jk.1 jk.2) = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := by
  rw [posRootPairs, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j
  simp
private lemma sum_posRootPairs_add {n : ℕ} (H : Fin n → ℝ) : (∑ jk ∈ posRootPairs n, (H jk.1 + H
    jk.2)) = ((n : ℝ) - 1) * ∑ j : Fin n, H j := by
  have hsum : ((∑ jk : Fin n × Fin n, if jk.1 < jk.2 then H jk.1 + H jk.2 else 0) + (∑ jk : Fin n ×
    Fin n, if jk.2 < jk.1 then H jk.1 + H jk.2 else 0)) + (∑ jk : Fin n × Fin n, if jk.1 = jk.2
    then H jk.1 + H jk.2 else 0) = ∑ jk : Fin n × Fin n, (H jk.1 + H jk.2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    rcases lt_trichotomy jk.1 jk.2 with h | h | h
    · simp [h, lt_asymm h, ne_of_lt h]
    · simp [h]
    · simp [h, lt_asymm h, ne_of_gt h]
  have hswap : (∑ jk : Fin n × Fin n, if jk.2 < jk.1 then H jk.1 + H jk.2 else 0) = ∑ jk ∈
    posRootPairs n, (H jk.1 + H jk.2) := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)), posRootPairs, Finset.sum_filter]
    exact Finset.sum_congr rfl fun jk _ ↦ by simp [add_comm (H jk.2) (H jk.1)]
  have hdiag : (∑ jk : Fin n × Fin n, if jk.1 = jk.2 then H jk.1 + H jk.2 else 0) = 2 * ∑ j : Fin
    n, H j := by
    simp only [Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_add_distrib]
    ring
  have hfull : (∑ jk : Fin n × Fin n, (H jk.1 + H jk.2)) = 2 * (n : ℝ) * ∑ j : Fin n, H j := by
    simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [posRootPairs, Finset.sum_filter] at hswap ⊢
  linarith
/-- Left permutation action $(\sigma \cdot x)_j = x_{\sigma^{-1}(j)}$ of $S_n$ on $n$-tuples. -/
def permAct {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n)) (x : Fin n → α) : Fin n → α := fun j ↦ x
    (σ.symm j)
@[scoped simp] theorem permAct_apply {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n)) (x : Fin n → α)
    (j : Fin n) : permAct σ x j = x (σ.symm j) := rfl
@[scoped simp] theorem permAct_one {n : ℕ} {α : Type*} (x : Fin n → α) : permAct 1 x = x := rfl
theorem permAct_mul {n : ℕ} {α : Type*} (σ τ : Equiv.Perm (Fin n)) (x : Fin n → α) : permAct (σ *
    τ) x = permAct σ (permAct τ x) := funext fun j ↦ by simp [permAct, Equiv.Perm.mul_def]
private lemma sum_permAct {n : ℕ} {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin n)) (x : Fin n
    → M) : (∑ j : Fin n, permAct σ x j) = ∑ j : Fin n, x j := Equiv.sum_comp σ.symm x
/-- Weyl denominator $\Delta_{\Phi^+}(H)$ over ordered pairs $1 \le j < k \le n$. -/
noncomputable def weylDenominator {n : ℕ} (H : Fin n → ℝ) : ℂ := ∏ jk ∈ posRootPairs n, rootFactor
    (H jk.1 - H jk.2)
theorem weylDenominator_eq_prod_sin {n : ℕ} (H : Fin n → ℝ) : weylDenominator H = (2 * Complex.I) ^
    (posRootPairs n).card * ∏ jk ∈ posRootPairs n, (Real.sin ((H jk.1 - H jk.2) / 2) : ℂ) := by
  rw [weylDenominator, Finset.prod_congr rfl fun jk _ ↦ rootFactor_eq_two_mul_I_mul_sin (H jk.1 - H
    jk.2), Finset.prod_mul_distrib, Finset.prod_const]
theorem weylDenominator_eq_vandermonde {n : ℕ} (H : Fin n → ℝ) : weylDenominator H = (-1 : ℂ) ^
    (posRootPairs n).card * Complex.exp (-Complex.I * ((((n : ℝ) - 1) / 2) * ∑ j : Fin n, H j)) *
    (Matrix.vandermonde (fun j : Fin n ↦ Complex.exp (Complex.I * H j))).det := by
  have hfac : ∀ j k : Fin n, rootFactor (H j - H k) = (-1 : ℂ) * Complex.exp (-Complex.I * ((H j +
    H k) / 2)) * (Complex.exp (Complex.I * H k) - Complex.exp (Complex.I * H j)) := fun j k ↦ by
    unfold rootFactor
    push_cast
    rw [mul_sub, mul_assoc (-1 : ℂ), mul_assoc (-1 : ℂ), ← Complex.exp_add, ← Complex.exp_add, show
      -Complex.I * (((H j : ℂ) + H k) / 2) + Complex.I * H k = -Complex.I * ((H j - H k) / 2)
      by ring, show -Complex.I * (((H j : ℂ) + H k) / 2) + Complex.I * H j = Complex.I * ((H j - H
      k) / 2) by ring]
    ring
  rw [weylDenominator, Finset.prod_congr rfl fun jk _ ↦ hfac jk.1 jk.2, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_sum, prod_posRootPairs (fun i j ↦
    Complex.exp (Complex.I * H j) - Complex.exp (Complex.I * H i)), ← Matrix.det_vandermonde]
  refine congrArg₂ _ (congrArg₂ _ rfl (congrArg Complex.exp ?_)) rfl
  rw [show -Complex.I * (((((n : ℝ) : ℂ) - 1) / 2) * ↑(∑ j : Fin n, H j)) = (-Complex.I / 2) *
    ↑(((n : ℝ) - 1) * ∑ j : Fin n, H j) by
    push_cast
    ring, ← sum_posRootPairs_add, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  push_cast
  ring
/-- Regularity predicate $T_{\mathrm{reg}}$ requiring $\sin((H_j - H_k)/2) \neq 0$ for $j < k$. -/
def IsRegularTorus {n : ℕ} (H : Fin n → ℝ) : Prop := ∀ j k : Fin n, j < k → Real.sin ((H j - H k) /
    2) ≠ 0
theorem isRegularTorus_iff_ne_zero {n : ℕ} (H : Fin n → ℝ) : IsRegularTorus H ↔ weylDenominator H ≠
    0 := by
  rw [weylDenominator, IsRegularTorus, Finset.prod_ne_zero_iff]
  exact ⟨fun h jk hjk ↦ (rootFactor_ne_zero_iff _).mpr (h jk.1 jk.2 ((mem_posRootPairs_iff jk).mp
    hjk)), fun h j k hjk ↦ (rootFactor_ne_zero_iff _).mp (h (j, k) ((mem_posRootPairs_iff (j,
    k)).mpr hjk))⟩
theorem weylDenominator_permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (H : Fin n → ℝ) : weylDenominator
    (permAct σ H) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * weylDenominator H := by
  rw [weylDenominator_eq_vandermonde (permAct σ H), weylDenominator_eq_vandermonde H, sum_permAct,
    show Matrix.vandermonde (fun j : Fin n ↦ Complex.exp (Complex.I * permAct σ H j)) =
      (Matrix.vandermonde (fun j : Fin n ↦ Complex.exp (Complex.I * H j))).submatrix (⇑σ⁻¹) id
      from Matrix.ext fun i j ↦ by simp [Matrix.vandermonde, permAct, Equiv.Perm.inv_def],
    Matrix.det_permute, Equiv.Perm.sign_inv]
  ring
theorem conj_weylDenominator {n : ℕ} (H : Fin n → ℝ) : starRingEnd ℂ (weylDenominator H) = (-1 : ℂ)
    ^ (posRootPairs n).card * weylDenominator H := by
  rw [weylDenominator, map_prod, Finset.prod_congr rfl fun jk _ ↦ (conj_rootFactor (H jk.1 - H
    jk.2)).trans (by ring : -rootFactor _ = (-1 : ℂ) * _), Finset.prod_mul_distrib,
    Finset.prod_const, ← weylDenominator]
private lemma weylDenominator_add_const {n : ℕ} (H : Fin n → ℝ) (c : ℝ) : weylDenominator (fun j ↦
    H j + c) = weylDenominator H := Finset.prod_congr rfl fun _ _ ↦ congrArg rootFactor (by ring)
/-- Subtraction-free integer parity character $(-1)^m \in \{1, -1\} \subset \mathbb{C}$. -/
def intParitySign (m : ℤ) : ℂ := if Even m then 1 else -1
private lemma exp_I_mul_pi_int (m : ℤ) : Complex.exp (Complex.I * Real.pi * (m : ℂ)) =
    intParitySign m := by
  unfold intParitySign
  by_cases hm : Even m
  · rcases hm with ⟨r, rfl⟩
    simp only [Even.add_self, ↓reduceIte]
    push_cast
    rw [show Complex.I * Real.pi * (r + r) = (r : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I r
  · simp only [hm, ↓reduceIte]
    rcases Int.not_even_iff_odd.mp hm with ⟨r, rfl⟩
    push_cast
    rw [show Complex.I * Real.pi * (2 * r + 1) = (r : ℂ) * (2 * Real.pi * Complex.I) + Real.pi *
      Complex.I by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_pi_mul_I]
theorem weylDenominator_add_two_pi_int {n : ℕ} (H : Fin n → ℝ) (k : Fin n → ℤ) : weylDenominator
    (fun j ↦ H j + 2 * Real.pi * (k j : ℝ)) = intParitySign (((n : ℤ) - 1) * ∑ j : Fin n, k j) *
    weylDenominator H := by
  rw [weylDenominator_eq_vandermonde, weylDenominator_eq_vandermonde]
  have hvand : (fun j : Fin n ↦ Complex.exp (Complex.I * ↑(H j + 2 * Real.pi * (k j : ℝ)))) = fun j
    : Fin n ↦ Complex.exp (Complex.I * H j) := funext fun j ↦ by
    push_cast
    rw [show Complex.I * (H j + 2 * Real.pi * k j) = Complex.I * H j + (k j : ℂ) * (2 * Real.pi *
      Complex.I) by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hneg_pi : ∀ m : ℤ, Complex.exp (-Complex.I * Real.pi * (m : ℂ)) = intParitySign m := fun m ↦
    by
      rw [show -Complex.I * Real.pi * (m : ℂ) = Complex.I * Real.pi * ((-m : ℤ) : ℂ) by
        push_cast
        ring, exp_I_mul_pi_int]
      simp [intParitySign, even_neg]
  have harg : -Complex.I * (((((n : ℝ) : ℂ) - 1) / 2) * ↑(∑ j : Fin n, (H j + 2 * Real.pi * (k j :
    ℝ)))) = -Complex.I * Real.pi * ((((n : ℤ) - 1) * ∑ j : Fin n, k j : ℤ) : ℂ) + (-Complex.I *
    (((((n : ℝ) : ℂ) - 1) / 2) * ↑(∑ j : Fin n, H j))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Int.cast_sum]
    push_cast
    ring
  rw [hvand, harg, Complex.exp_add, hneg_pi]
  ring
/-- Half the real dimension $q_G = p q$ of $U(p, q) / (U(p) \times U(q))$. -/
def halfSymSpaceDim (p q : ℕ) : ℕ := p * q
@[scoped simp] theorem halfSymSpaceDim_eq (p q : ℕ) : halfSymSpaceDim p q = p * q := rfl
/-- Compact Weyl denominator $\Delta_{\Phi_c^+}(H)$ for $K = U(p) \times U(q) \subset U(p, q)$. -/
noncomputable def compactWeylDenominator (p q : ℕ) (H : Fin (p + q) → ℝ) : ℂ := weylDenominator
    (fun a : Fin p ↦ H (Fin.castAdd q a)) * weylDenominator (fun c : Fin q ↦ H (Fin.natAdd p c))
private lemma rootPairing_fin3 (a b c : ℤ) (H : Fin 3 → ℝ) : rootPairing ![a, b, c] H = (a : ℝ) * H
    0 + (b : ℝ) * H 1 + (c : ℝ) * H 2 := by simp [rootPairing, Fin.sum_univ_three]
private lemma rootPairing_fin4 (a b c d : ℤ) (H : Fin 4 → ℝ) : rootPairing ![a, b, c, d] H = (a :
    ℝ) * H 0 + (b : ℝ) * H 1 + (c : ℝ) * H 2 + (d : ℝ) * H 3 := by
  simp [rootPairing, Fin.sum_univ_four]
theorem gradingWeylDenominator_u31_eq (H : Fin 4 → ℝ) : gradingWeylDenominator u31RootGrading H =
    weylDenominator H := by
  have hp4 : posRootPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [gradingWeylDenominator, weylDenominator, Fin.prod_univ_three, Fin.prod_univ_three, hp4,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [u31RootGrading, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, rootPairing_fin4]
  norm_num
  simp only [← sub_eq_add_neg]
  ring
private lemma gradingWeylDenominator_neg {r mc mn : ℕ} (G : EllipticRootGrading r mc mn) (H : Fin r
    → ℝ) : gradingWeylDenominator ⟨-G.compactPosRoot, -G.noncompactPosRoot⟩ H = (-1 : ℂ) ^ (mc +
    mn) * gradingWeylDenominator G H := by
  have hp : ∀ α : Fin r → ℤ, rootFactor (rootPairing (-α) H) = (-1 : ℂ) * rootFactor (rootPairing α
    H) := fun α ↦ by
    simp only [rootPairing, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
      rootFactor_neg]
    ring
  simp only [gradingWeylDenominator, Pi.neg_apply, hp, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin]
  ring
theorem gradingWeylDenominator_u31Opp_eq (H : Fin 4 → ℝ) : gradingWeylDenominator
    u31OppositeGrading H = weylDenominator H := by
  rw [EllipticRootGrading.ext (G₁ := u31OppositeGrading) (G₂ := ⟨-u31RootGrading.compactPosRoot,
    -u31RootGrading.noncompactPosRoot⟩) (by decide) (by decide), gradingWeylDenominator_neg,
    gradingWeylDenominator_u31_eq]
  ring
theorem gradingWeylDenominator_u22_eq (H : Fin 4 → ℝ) : gradingWeylDenominator u22RootGrading H =
    weylDenominator H := by
  have hp4 : posRootPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [gradingWeylDenominator, weylDenominator, Fin.prod_univ_two, Fin.prod_univ_four, hp4,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [u22RootGrading, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, rootPairing_fin4]
  norm_num
  simp only [← sub_eq_add_neg]
  ring
theorem gradingWeylDenominator_u22Opp_eq (H : Fin 4 → ℝ) : gradingWeylDenominator
    u22OppositeGrading H = weylDenominator H := by
  rw [EllipticRootGrading.ext (G₁ := u22OppositeGrading) (G₂ := ⟨-u22RootGrading.compactPosRoot,
    -u22RootGrading.noncompactPosRoot⟩) (by decide) (by decide), gradingWeylDenominator_neg,
    gradingWeylDenominator_u22_eq]
  ring
/-- Embedding of integral Harish-Chandra parameters $\mu \in \mathbb{Z}^n$ into $\mathbb{R}^n$. -/
def intWeight {n : ℕ} (mu : Fin n → ℤ) : Fin n → ℝ := fun j ↦ (mu j : ℝ)
@[scoped simp] theorem intWeight_apply {n : ℕ} (mu : Fin n → ℤ) (j : Fin n) : intWeight mu j = (mu
    j : ℝ) := rfl
/-- Regularity predicate on Harish-Chandra parameters requiring $\lambda_j \neq \lambda_k$. -/
def IsRegularWeight {n : ℕ} (lam : Fin n → ℝ) : Prop := ∀ j k : Fin n, j < k → lam j ≠ lam k
/-- Product of root signs $\mathrm{sgn}_\Phi(\lambda)$ over ordered pairs $j < k$. -/
noncomputable def rootSign {n : ℕ} (lam : Fin n → ℝ) : ℝ := ∏ jk ∈ posRootPairs n, (SignType.sign
    (lam jk.1 - lam jk.2) : ℝ)
private lemma sign_cast_ne_zero_iff (x : ℝ) : (SignType.sign x : ℝ) ≠ 0 ↔ x ≠ 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [sign_neg hx, ne_of_lt hx]
  · simp
  · simp [sign_pos hx, ne_of_gt hx]
private lemma sign_cast_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) : (∏ i ∈ s,
    (SignType.sign (f i) : ℝ)) = (SignType.sign (∏ i ∈ s, f i) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, sign_mul, SignType.coe_mul, ih]
/-- Harish-Chandra discrete-series chamber sign $\varepsilon_\Phi(\lambda)$ for $(p, q)$. -/
noncomputable def chamberSign (p q : ℕ) (lam : Fin (p + q) → ℝ) : ℂ := (-1 : ℂ) ^ halfSymSpaceDim p
    q * (rootSign lam : ℂ)
theorem chamberSign_ne_zero_iff (p q : ℕ) (lam : Fin (p + q) → ℝ) : chamberSign p q lam ≠ 0 ↔
    IsRegularWeight lam := by
  rw [chamberSign, IsRegularWeight, rootSign, mul_ne_zero_iff, and_iff_right (pow_ne_zero _
    (by norm_num : (-1 : ℂ) ≠ 0)), ne_eq, Complex.ofReal_eq_zero, ← ne_eq, Finset.prod_ne_zero_iff]
  exact ⟨fun h j k hjk ↦ sub_ne_zero.mp ((sign_cast_ne_zero_iff _).mp (h (j, k)
    ((mem_posRootPairs_iff (j, k)).mpr hjk))), fun h jk hjk ↦ (sign_cast_ne_zero_iff _).mpr
    (sub_ne_zero.mpr (h jk.1 jk.2 ((mem_posRootPairs_iff jk).mp hjk)))⟩
theorem rootSign_permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) : rootSign (permAct σ
    lam) = (Equiv.Perm.sign σ : ℤ) * rootSign lam := by
  have hvand : ∀ x : Fin n → ℝ, (∏ jk ∈ posRootPairs n, (x jk.1 - x jk.2)) = (-1 : ℝ) ^
    (posRootPairs n).card * (Matrix.vandermonde x).det := fun x ↦ by
    rw [Finset.prod_congr rfl fun jk _ ↦ (by ring : x jk.1 - x jk.2 = (-1 : ℝ) * (x jk.2 - x
      jk.1)), Finset.prod_mul_distrib, Finset.prod_const, prod_posRootPairs (f := fun i j ↦ x j - x
      i), ← Matrix.det_vandermonde]
  unfold rootSign
  rw [sign_cast_finset_prod, sign_cast_finset_prod, hvand (permAct σ lam), hvand lam,
    show Matrix.vandermonde (permAct σ lam) = (Matrix.vandermonde lam).submatrix (⇑σ⁻¹) id
      from Matrix.ext fun i j ↦ by simp [Matrix.vandermonde, permAct, Equiv.Perm.inv_def],
    Matrix.det_permute, Equiv.Perm.sign_inv,
    show (-1 : ℝ) ^ (posRootPairs n).card *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.vandermonde lam).det) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((-1 : ℝ) ^ (posRootPairs n).card * (Matrix.vandermonde lam).det) by ring,
    sign_mul, SignType.coe_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
  · simp [h1]
  · simp [hm1, sign_neg (by norm_num : (-1 : ℝ) < 0)]
theorem chamberSign_neg (p q : ℕ) (lam : Fin (p + q) → ℝ) : chamberSign p q (-lam) = (-1 : ℂ) ^
    (posRootPairs (p + q)).card * chamberSign p q lam := by
  have hstep : ∀ jk : Fin (p + q) × Fin (p + q), (SignType.sign ((-lam) jk.1 - (-lam) jk.2) : ℝ) =
    (-1 : ℝ) * (SignType.sign (lam jk.1 - lam jk.2) : ℝ) := fun jk ↦ by
    simp only [Pi.neg_apply]
    rw [show -lam jk.1 - -lam jk.2 = -(lam jk.1 - lam jk.2) by ring, Left.sign_neg,
      SignType.coe_neg]
    ring
  rw [chamberSign, chamberSign, rootSign, rootSign, Finset.prod_congr rfl fun jk _ ↦ hstep jk,
    Finset.prod_mul_distrib, Finset.prod_const]
  push_cast
  ring
/-- Block Weyl embedding $W(K, T) = S_p \times S_q \hookrightarrow S_{p+q}$. -/
def blockPerm {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : Equiv.Perm (Fin (p + q)) :=
    finSumFinEquiv.permCongr (Equiv.Perm.sumCongr w.1 w.2)
/-- Block determinant sign $\det(w) = \mathrm{sgn}(w_1)\, \mathrm{sgn}(w_2)$ on $W(K, T)$. -/
def compactSign {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : ℂ := ((Equiv.Perm.sign
    w.1 : ℤ) : ℂ) * ((Equiv.Perm.sign w.2 : ℤ) : ℂ)
@[scoped simp] theorem blockPerm_one (p q : ℕ) : blockPerm (1 : Equiv.Perm (Fin p) × Equiv.Perm
    (Fin q)) = 1 := by
  ext j
  rcases finSumFinEquiv.surjective j with ⟨a | c, rfl⟩
  · simp [blockPerm]
  · simp [blockPerm]
private lemma blockPerm_mul {p q : ℕ} (w v : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : blockPerm
    (w * v) = blockPerm w * blockPerm v := by
  ext j
  rcases finSumFinEquiv.surjective j with ⟨a | c, rfl⟩
  · simp [blockPerm, Equiv.Perm.mul_def]
  · simp [blockPerm, Equiv.Perm.mul_def]
private lemma blockPerm_inv {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : blockPerm w⁻¹
    = (blockPerm w)⁻¹ := mul_eq_one_iff_eq_inv.mp ((blockPerm_mul w⁻¹ w).symm.trans ((congrArg
    blockPerm (inv_mul_cancel w)).trans (blockPerm_one p q)))
@[scoped simp] theorem blockPerm_castAdd {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (a
    : Fin p) : blockPerm w (Fin.castAdd q a) = Fin.castAdd q (w.1 a) := by
  change finSumFinEquiv.permCongr _ (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (w.1 a))
  simp
@[scoped simp] theorem blockPerm_natAdd {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (c
    : Fin q) : blockPerm w (Fin.natAdd p c) = Fin.natAdd p (w.2 c) := by
  change finSumFinEquiv.permCongr _ (finSumFinEquiv (Sum.inr c)) = finSumFinEquiv (Sum.inr (w.2 c))
  simp
theorem blockPerm_injective (p q : ℕ) : Function.Injective (@blockPerm p q) := fun w v h ↦ by
  refine Prod.ext (Equiv.ext fun a ↦ ?_) (Equiv.ext fun c ↦ ?_)
  · have ha := congrArg (fun σ ↦ σ (Fin.castAdd q a)) h
    simp only [blockPerm_castAdd] at ha
    exact Fin.castAdd_injective p q ha
  · have hc := congrArg (fun σ ↦ σ (Fin.natAdd p c)) h
    simp only [blockPerm_natAdd] at hc
    exact Fin.natAdd_injective q p hc
theorem sign_blockPerm {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : ((Equiv.Perm.sign
    (blockPerm w) : ℤ) : ℂ) = compactSign w := by
  rw [blockPerm, compactSign, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Units.val_mul,
    Int.cast_mul]
private lemma compactSign_mul {p q : ℕ} (w v : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    compactSign (w * v) = compactSign w * compactSign v := by
  rw [← sign_blockPerm, ← sign_blockPerm, ← sign_blockPerm, blockPerm_mul, map_mul, Units.val_mul,
    Int.cast_mul]
private lemma compactSign_mul_self {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    compactSign w * compactSign w = 1 := by
  rw [← sign_blockPerm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (blockPerm w)) with h1 | hm1
  · simp [h1]
  · simp [hm1]
private lemma compactSign_inv {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : compactSign
    w⁻¹ = compactSign w := by
  rw [← sign_blockPerm, ← sign_blockPerm, blockPerm_inv, Equiv.Perm.sign_inv]
@[scoped simp] theorem norm_compactSign {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    ‖compactSign w‖ = 1 := by
  rw [← sign_blockPerm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (blockPerm w)) with h1 | hm1
  · simp [h1]
  · simp [hm1]
/-- Torus character exponential $\exp(i \sum_j \lambda_j H_j)$. -/
noncomputable def torusExp {n : ℕ} (lam H : Fin n → ℝ) : ℂ := Complex.exp (Complex.I * ∑ j : Fin n,
    (lam j * H j : ℝ))
@[scoped simp] theorem torusExp_zero_right {n : ℕ} (lam : Fin n → ℝ) : torusExp lam 0 = 1 := by
  simp [torusExp]
@[scoped simp] theorem norm_torusExp {n : ℕ} (lam H : Fin n → ℝ) : ‖torusExp lam H‖ = 1 :=
    (congrArg norm (congrArg Complex.exp (mul_comm Complex.I _))).trans
    (Complex.norm_exp_ofReal_mul_I _)
private lemma torusExp_permAct_left {n : ℕ} (σ : Equiv.Perm (Fin n)) (lam H : Fin n → ℝ) :
    torusExp (permAct σ lam) H = torusExp lam (permAct σ.symm H) :=
  congrArg Complex.exp (congrArg _ (congrArg Complex.ofReal
    ((Finset.sum_congr rfl fun _ _ ↦ by simp).trans
      (Equiv.sum_comp σ.symm (fun k ↦ lam k * H (σ k))))))
/-- Alternating compact Weyl numerator $N_{p,q}(\lambda, H)$ over $W(K, T) = S_p \times S_q$. -/
noncomputable def compactNumerator (p q : ℕ) (lam H : Fin (p + q) → ℝ) : ℂ := ∑ w : Equiv.Perm (Fin
    p) × Equiv.Perm (Fin q), compactSign w * torusExp (permAct (blockPerm w) lam) H
/-- Exponential Cauchy matrix $(e^{i u_a v_b})_{1 \le a, b \le m}$ of a single compact block. -/
noncomputable def expBlockMatrix {m : ℕ} (u v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ := fun a b ↦
    Complex.exp (Complex.I * (u a * v b : ℝ))
theorem compactNumerator_eq_det_mul_det (p q : ℕ) (lam H : Fin (p + q) → ℝ) : compactNumerator p q
    lam H = (expBlockMatrix (fun a : Fin p ↦ lam (Fin.castAdd q a)) (fun b : Fin p ↦ H (Fin.castAdd
    q b))).det * (expBlockMatrix (fun c : Fin q ↦ lam (Fin.natAdd p c)) (fun d : Fin q ↦ H
    (Fin.natAdd p d))).det := by
  have hdet : ∀ {m : ℕ} (u v : Fin m → ℝ), (expBlockMatrix u v).det = ∑ σ : Equiv.Perm (Fin m),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * Complex.exp (Complex.I * ∑ b : Fin m, (u (σ.symm b) * v b : ℝ))
    := fun u v ↦ by
    rw [Matrix.det_apply]
    refine (Equiv.sum_comp (Equiv.inv _) _).symm.trans (Finset.sum_congr rfl fun σ _ ↦ ?_)
    simp only [Equiv.inv_apply, Units.smul_def, zsmul_eq_mul, expBlockMatrix, Equiv.Perm.inv_def, ←
      Complex.exp_sum]
    rw [← Equiv.Perm.inv_def, Equiv.Perm.sign_inv, Complex.ofReal_sum, Finset.mul_sum]
  rw [hdet, hdet, Fintype.sum_mul_sum, compactNumerator, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_
  have hw_inv : blockPerm (w₁, w₂)⁻¹ = (blockPerm (w₁, w₂))⁻¹ := blockPerm_inv (w₁, w₂)
  have hb : ∀ b : Fin p, (blockPerm (w₁, w₂)).symm (Fin.castAdd q b) = Fin.castAdd q (w₁.symm b) :=
    fun b ↦ (congrFun (congrArg DFunLike.coe hw_inv.symm) _).trans (blockPerm_castAdd (w₁⁻¹, w₂⁻¹)
    b)
  have hd : ∀ d : Fin q, (blockPerm (w₁, w₂)).symm (Fin.natAdd p d) = Fin.natAdd p (w₂.symm d) :=
    fun d ↦ (congrFun (congrArg DFunLike.coe hw_inv.symm) _).trans (blockPerm_natAdd (w₁⁻¹, w₂⁻¹)
    d)
  unfold torusExp compactSign
  rw [Fin.sum_univ_add]
  simp only [permAct_apply, hb, hd, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring
theorem compactNumerator_perm_weight (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (lam H
    : Fin (p + q) → ℝ) : compactNumerator p q (permAct (blockPerm w) lam) H = compactSign w *
    compactNumerator p q lam H := by
  rw [compactNumerator, compactNumerator, Finset.mul_sum]
  refine (Equiv.sum_comp (Equiv.mulRight w⁻¹) _).symm.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  change compactSign (u * w⁻¹) * torusExp (permAct (blockPerm (u * w⁻¹)) (permAct (blockPerm w)
    lam)) H = _
  rw [← permAct_mul, ← blockPerm_mul, mul_assoc, inv_mul_cancel, mul_one, compactSign_mul,
    compactSign_inv]
  ring
theorem compactNumerator_perm_torus (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (lam H
    : Fin (p + q) → ℝ) : compactNumerator p q lam (permAct (blockPerm w) H) = compactSign w *
    compactNumerator p q lam H := by
  rw [compactNumerator, compactNumerator, Finset.mul_sum]
  refine (Equiv.sum_comp (Equiv.mulLeft w) _).symm.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  change compactSign (w * u) * torusExp (permAct (blockPerm (w * u)) lam) (permAct (blockPerm w) H)
    = _
  have hinv : permAct (blockPerm w).symm (permAct (blockPerm w) H) = H :=
    funext fun j ↦ by simp [permAct]
  rw [blockPerm_mul, permAct_mul, torusExp_permAct_left, hinv, compactSign_mul, mul_assoc]
theorem norm_compactNumerator_le_factorial (p q : ℕ) (lam H : Fin (p + q) → ℝ) : ‖compactNumerator
    p q lam H‖ ≤ (Nat.factorial p * Nat.factorial q : ℝ) := by
  rw [compactNumerator]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun w _ ↦ ?_).trans ?_)
  · rw [norm_mul, norm_compactSign, norm_torusExp, mul_one]
  · simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
/-- Harish-Chandra's elliptic discrete-series character formula on $T_{\mathrm{reg}}$. -/
noncomputable def ellipticCharacter (p q : ℕ) (lam H : Fin (p + q) → ℝ) : ℂ := (chamberSign p q lam
    * compactNumerator p q lam H) / weylDenominator H
theorem weylDenom_mul_ellipticCharacter (p q : ℕ) (lam : Fin (p + q) → ℝ) {H : Fin (p + q) → ℝ}
    (hreg : weylDenominator H ≠ 0) : weylDenominator H * ellipticCharacter p q lam H = chamberSign
    p q lam * compactNumerator p q lam H := mul_div_cancel₀ _ hreg
theorem ellipticCharacter_perm_torus (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (lam :
    Fin (p + q) → ℝ) {H : Fin (p + q) → ℝ} (hreg : weylDenominator H ≠ 0) : ellipticCharacter p q
    lam (permAct (blockPerm w) H) = ellipticCharacter p q lam H := by
  have hsgn_ne : compactSign w ≠ 0 := fun h0 ↦ zero_ne_one ((zero_mul (compactSign w)).symm.trans
    (h0 ▸ compactSign_mul_self w))
  have hden_w : weylDenominator (permAct (blockPerm w) H) ≠ 0 := by
    rw [weylDenominator_permAct, sign_blockPerm]
    exact mul_ne_zero hsgn_ne hreg
  apply mul_left_cancel₀ hden_w
  rw [weylDenom_mul_ellipticCharacter p q lam hden_w, weylDenominator_permAct, sign_blockPerm,
    compactNumerator_perm_torus, mul_assoc, weylDenom_mul_ellipticCharacter p q lam hreg]
  ring
theorem ellipticCharacter_perm_weight (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (lam
    : Fin (p + q) → ℝ) {H : Fin (p + q) → ℝ} (hreg : weylDenominator H ≠ 0) : ellipticCharacter p q
    (permAct (blockPerm w) lam) H = ellipticCharacter p q lam H := by
  apply mul_left_cancel₀ hreg
  rw [weylDenom_mul_ellipticCharacter p q _ hreg, weylDenom_mul_ellipticCharacter p q _ hreg,
    compactNumerator_perm_weight, chamberSign, chamberSign, rootSign_permAct, Complex.ofReal_mul,
    Complex.ofReal_intCast, sign_blockPerm]
  linear_combination ((-1 : ℂ) ^ halfSymSpaceDim p q * rootSign lam * compactNumerator p q lam H) *
    compactSign_mul_self w
theorem ellipticCharacter_neg_weight_eq_conj (p q : ℕ) (lam : Fin (p + q) → ℝ) {H : Fin (p + q) →
    ℝ} (hreg : weylDenominator H ≠ 0) : ellipticCharacter p q (-lam) H = starRingEnd ℂ
    (ellipticCharacter p q lam H) := by
  have hnum_neg : compactNumerator p q (-lam) H = starRingEnd ℂ (compactNumerator p q lam H) := by
    rw [compactNumerator, compactNumerator, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcs : starRingEnd ℂ (compactSign w) = compactSign w := by simp [compactSign]
    rw [torusExp, torusExp, map_mul, hcs, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, permAct, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, Complex.ofReal_neg]
    ring
  have hch_conj : starRingEnd ℂ (chamberSign p q lam) = chamberSign p q lam := by simp [chamberSign]
  have hsgn_ne : (-1 : ℂ) ^ (posRootPairs (p + q)).card ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsq : (-1 : ℂ) ^ (posRootPairs (p + q)).card * (-1 : ℂ) ^ (posRootPairs (p + q)).card = 1 :=
    by norm_num [← pow_add, ← two_mul, pow_mul]
  apply mul_left_cancel₀ hreg
  rw [weylDenom_mul_ellipticCharacter p q (-lam) hreg, ellipticCharacter, map_div₀, map_mul, ←
    hnum_neg, chamberSign_neg, conj_weylDenominator, hch_conj, ← mul_div_mul_left (chamberSign p q
    lam * compactNumerator p q (-lam) H) _ hsgn_ne, ← mul_assoc ((-1 : ℂ) ^ (posRootPairs (p +
    q)).card) ((-1 : ℂ) ^ (posRootPairs (p + q)).card) (weylDenominator H), hsq, one_mul,
    mul_div_cancel₀ _ hreg]
  ring
theorem ellipticCharacter_add_central (p q : ℕ) (lam : Fin (p + q) → ℝ) {H : Fin (p + q) → ℝ} (c :
    ℝ) (hreg : weylDenominator H ≠ 0) : ellipticCharacter p q lam (fun j ↦ H j + c) = Complex.exp
    (Complex.I * (c * ∑ j : Fin (p + q), lam j : ℝ)) * ellipticCharacter p q lam H := by
  have hreg_c : weylDenominator (fun j ↦ H j + c) ≠ 0 := (weylDenominator_add_const H c).symm ▸ hreg
  apply mul_left_cancel₀ hreg_c
  rw [weylDenom_mul_ellipticCharacter p q lam hreg_c, weylDenominator_add_const]
  have hnum : compactNumerator p q lam (fun j ↦ H j + c) = Complex.exp (Complex.I * (c * ∑ j : Fin
    (p + q), lam j : ℝ)) * compactNumerator p q lam H := by
    rw [compactNumerator, compactNumerator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hlin : (∑ j : Fin (p + q), permAct (blockPerm w) lam j * (H j + c)) = c * (∑ j : Fin (p +
      q), lam j) + ∑ j : Fin (p + q), permAct (blockPerm w) lam j * H j := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_permAct]
      ring
    rw [torusExp, torusExp, hlin, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  rw [hnum]
  linear_combination Complex.exp (Complex.I * (c * ∑ j : Fin (p + q), lam j : ℝ)) *
    (weylDenom_mul_ellipticCharacter p q lam hreg).symm
/-- Formal Weyl dimension product over ordered pairs in `Fin m`. -/
noncomputable def weylBlockDimRatio {m : ℕ} (u : Fin m → ℝ) : ℝ := ∏ ab ∈ posRootPairs m, (u ab.1 -
    u ab.2) / ((ab.2 : ℝ) - (ab.1 : ℝ))
/-- Compact-block Weyl character ratio $N_{p,q}(\lambda, H) / \Delta_{\Phi_c^+}(H)$. -/
noncomputable def compactBlockQuotient (p q : ℕ) (lam H : Fin (p + q) → ℝ) : ℂ := compactNumerator
    p q lam H / compactWeylDenominator p q H
theorem compactDenom_mul_blockQuotient (p q : ℕ) (lam : Fin (p + q) → ℝ) {H : Fin (p + q) → ℝ}
    (hc_reg : compactWeylDenominator p q H ≠ 0) : compactWeylDenominator p q H *
    compactBlockQuotient p q lam H = compactNumerator p q lam H := mul_div_cancel₀ _ hc_reg
private lemma hasDerivAt_cexp_linear (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((a : ℂ) * (t : ℂ) + b)))
      (Complex.exp (Complex.I * ((a : ℂ) * (x : ℂ) + b)) * (Complex.I * a)) x :=
  (Complex.hasDerivAt_exp _).comp x
    ((by simpa using (((hasDerivAt_id x).ofReal_comp).const_mul (a : ℂ)).add_const (b : ℂ) :
      HasDerivAt (fun t : ℝ ↦ (a : ℂ) * (t : ℂ) + (b : ℂ)) (a : ℂ) x).const_mul Complex.I)
private lemma tendsto_exp_diff_div_rootFactor (u₁ u₂ : ℝ) {d : ℝ} (hd : d ≠ 0) : Filter.Tendsto
    (fun t : ℝ ↦ (Complex.exp (Complex.I * (u₂ * t : ℝ)) - Complex.exp (Complex.I * (u₁ * t : ℝ)))
    / rootFactor ((-d) * t)) (nhdsWithin 0 {0}ᶜ) (nhds (((u₁ - u₂) / d : ℝ) : ℂ)) := by
  have hd0 : ∀ a : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (a * t : ℝ)))
      (Complex.I * a) 0 := fun a ↦ by simpa using hasDerivAt_cexp_linear a 0 0
  have hd_num : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (u₂ * t : ℝ)) - Complex.exp
    (Complex.I * (u₁ * t : ℝ))) (Complex.I * (u₂ - u₁)) 0 := by
    convert (hd0 u₂).sub (hd0 u₁) using 1
    ring
  have hd_den : HasDerivAt (fun t : ℝ ↦ rootFactor ((-d) * t)) (-Complex.I * d) 0 := by
    convert (hd0 (-d / 2)).sub (hd0 (d / 2)) using 1
    · ext t
      dsimp only [Pi.sub_apply]
      unfold rootFactor
      push_cast
      rw [show Complex.I * (-d * t / 2) = Complex.I * (-d / 2 * t) by ring, show -Complex.I * (-d *
        t / 2) = Complex.I * (d / 2 * t) by ring]
    · push_cast
      ring
  have hs1 := hd_num.tendsto_slope_zero
  have hs2 := hd_den.tendsto_slope_zero
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, sub_self, rootFactor_zero, sub_zero]
    at hs1 hs2
  have hdiv := hs1.div hs2 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hd))
  rw [show (Complex.I * ((u₂ : ℂ) - u₁)) / (-Complex.I * d) = (((u₁ - u₂) / d : ℝ) : ℂ) by
    push_cast
    field_simp [Complex.I_ne_zero]
    ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Pi.div_apply, zero_add, Complex.real_smul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero ht))
private lemma tendsto_block_vandermonde_limit {m : ℕ} (u : Fin m → ℝ) (θ₀ : ℝ) : Filter.Tendsto
    (fun t : ℝ ↦ (expBlockMatrix u (fun b : Fin m ↦ θ₀ + t * (b : ℝ))).det / weylDenominator (fun b
    : Fin m ↦ θ₀ + t * (b : ℝ))) (nhdsWithin 0 {0}ᶜ) (nhds (Complex.exp (Complex.I * (θ₀ * ∑ a :
    Fin m, u a : ℝ)) * (weylBlockDimRatio u : ℂ))) := by
  have hdet_ray : ∀ t : ℝ, (expBlockMatrix u (fun b : Fin m ↦ θ₀ + t * (b : ℝ))).det = Complex.exp
    (Complex.I * (θ₀ * ∑ a : Fin m, u a : ℝ)) * ∏ ab ∈ posRootPairs m, (Complex.exp (Complex.I * (u
    ab.2 * t : ℝ)) - Complex.exp (Complex.I * (u ab.1 * t : ℝ))) := fun t ↦ by
    have hmat : expBlockMatrix u (fun b : Fin m ↦ θ₀ + t * (b : ℝ)) = Matrix.diagonal (fun a : Fin
      m ↦ Complex.exp (Complex.I * (u a * θ₀ : ℝ))) * Matrix.vandermonde (fun a : Fin m ↦
      Complex.exp (Complex.I * (u a * t : ℝ))) := by
      ext a b
      rw [Matrix.diagonal_mul, Matrix.vandermonde_apply, expBlockMatrix, ← Complex.exp_nsmul, ←
        Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ← Complex.exp_sum, Matrix.det_vandermonde, ←
      prod_posRootPairs (f := fun i j ↦ Complex.exp (Complex.I * (u j * t : ℝ)) - Complex.exp
      (Complex.I * (u i * t : ℝ)))]
    congr 2
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    push_cast
    ring
  have hprod_gen : ∀ s : Finset (Fin m × Fin m), s ⊆ posRootPairs m → Filter.Tendsto (fun t : ℝ ↦ ∏
    ab ∈ s, ((Complex.exp (Complex.I * (u ab.2 * t : ℝ)) - Complex.exp (Complex.I * (u ab.1 * t :
    ℝ))) / rootFactor (-(((ab.2 : ℝ) - (ab.1 : ℝ))) * t))) (nhdsWithin 0 {0}ᶜ) (nhds (∏ ab ∈ s,
    (((u ab.1 - u ab.2) / ((ab.2 : ℝ) - (ab.1 : ℝ)) : ℝ) : ℂ))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact fun _ ↦ by simp only [Finset.prod_empty, tendsto_const_nhds]
    | @insert ab r hab ih =>
      intro hsub
      have hd : ((ab.2 : ℝ) - (ab.1 : ℝ)) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr
        ((mem_posRootPairs_iff ab).mp (hsub (Finset.mem_insert_self ab r)))))
      simpa [Finset.prod_insert hab] using (tendsto_exp_diff_div_rootFactor (u ab.1) (u ab.2)
        hd).mul (ih (Finset.Subset.trans (Finset.subset_insert ab r) hsub))
  refine ((by simpa only [weylBlockDimRatio, Complex.ofReal_prod] using
      hprod_gen _ Finset.Subset.rfl : Filter.Tendsto _ _
        (nhds (weylBlockDimRatio u : ℂ))).const_mul
    (Complex.exp (Complex.I * (θ₀ * ∑ a : Fin m, u a : ℝ)))).congr' ?_
  filter_upwards with t
  rw [hdet_ray t, weylDenominator, Finset.prod_div_distrib, mul_div_assoc]
  exact congrArg _ (congrArg₂ HDiv.hDiv rfl (Finset.prod_congr rfl fun _ _ ↦ congrArg rootFactor
    (by ring)))
theorem tendsto_compactBlock_weylDim_limit (p q : ℕ) (lam : Fin (p + q) → ℝ) (θ₀ φ₀ : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ compactBlockQuotient p q lam (Fin.addCases (fun a : Fin p ↦ θ₀ + t
    * (a : ℝ)) (fun c : Fin q ↦ φ₀ + t * (c : ℝ)))) (nhdsWithin 0 {0}ᶜ) (nhds ((Complex.exp
    (Complex.I * (θ₀ * ∑ a : Fin p, lam (Fin.castAdd q a) : ℝ)) * (weylBlockDimRatio (fun a : Fin p
    ↦ lam (Fin.castAdd q a)) : ℂ)) * (Complex.exp (Complex.I * (φ₀ * ∑ c : Fin q, lam (Fin.natAdd p
    c) : ℝ)) * (weylBlockDimRatio (fun c : Fin q ↦ lam (Fin.natAdd p c)) : ℂ)))) := by
  refine ((tendsto_block_vandermonde_limit (fun a : Fin p ↦ lam (Fin.castAdd q a)) θ₀).mul
    (tendsto_block_vandermonde_limit (fun c : Fin q ↦ lam (Fin.natAdd p c)) φ₀)).congr' ?_
  filter_upwards with t
  rw [compactBlockQuotient, compactNumerator_eq_det_mul_det, compactWeylDenominator]
  simp only [Fin.addCases_left, Fin.addCases_right]
  exact div_mul_div_comm _ _ _ _
/-- Noncompact root transposition $s_{a, b} \in S_{p+q}$ swapping $a$ with $p + b$. -/
def noncompactTransp {p q : ℕ} (a : Fin p) (b : Fin q) : Equiv.Perm (Fin (p + q)) := Equiv.swap
    (Fin.castAdd q a) (Fin.natAdd p b)
@[scoped simp] theorem sign_noncompactTransp {p q : ℕ} (a : Fin p) (b : Fin q) : Equiv.Perm.sign
    (noncompactTransp a b) = -1 := Equiv.Perm.sign_swap (ne_of_lt (castAdd_lt_natAdd_fin a b))
/-- Centralizer subgroup $W_{a,b}(K, T)$ of the noncompact root wall $H_a = H_{p+b}$. -/
def wallStabilizer (p q : ℕ) (a : Fin p) (b : Fin q) : Finset (Equiv.Perm (Fin p) × Equiv.Perm (Fin
    q)) := Finset.univ.filter (fun w ↦ w.1 a = a ∧ w.2 b = b)
/-- Complementary Levi cofactor sum $C_{a,b}(\lambda, H)$ over $W_{a,b}(K, T)$. -/
noncomputable def wallCofactor (p q : ℕ) (a : Fin p) (b : Fin q) (lam H : Fin (p + q) → ℝ) : ℂ := ∑
    w ∈ wallStabilizer p q a b, compactSign w * Complex.exp (Complex.I * ∑ j ∈ (Finset.univ.erase
    (Fin.castAdd q a)).erase (Fin.natAdd p b), (permAct (blockPerm w) lam j * H j : ℝ))
theorem wallCofactor_perm_noncompactTransp (p q : ℕ) (a : Fin p) (b : Fin q) (lam H : Fin (p + q) →
    ℝ) : wallCofactor p q a b (permAct (noncompactTransp a b) lam) H = wallCofactor p q a b lam H
    := by
  refine Finset.sum_congr rfl fun w hw ↦ congrArg _ (congrArg Complex.exp (congrArg _ ?_))
  simp only [wallStabilizer, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  refine congrArg Complex.ofReal (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hjb : j ≠ Fin.natAdd p b := (Finset.mem_erase.mp hj).1
  have hja : j ≠ Fin.castAdd q a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  simp only [permAct_apply, noncompactTransp, Equiv.symm_swap]
  rw [Equiv.swap_apply_of_ne_of_ne (fun e ↦ hja (by simpa [hw.1] using congrArg (blockPerm w) e))
    (fun e ↦ hjb (by simpa [hw.2] using congrArg (blockPerm w) e))]
/-- Principal Levi cofactor numerator $N^{\mathrm{stab}}_{a,b}(\lambda, H)$. -/
noncomputable def wallStabilizerNumerator (p q : ℕ) (a : Fin p) (b : Fin q) (lam H : Fin (p + q) →
    ℝ) : ℂ := wallCofactor p q a b lam H * Complex.exp (Complex.I * ((lam (Fin.castAdd q a) * H
    (Fin.castAdd q a) + lam (Fin.natAdd p b) * H (Fin.natAdd p b)) : ℝ))
/-- Punctured Weyl denominator omitting the noncompact pair $(a, p + b)$. -/
noncomputable def weylDenominatorPunctured (p q : ℕ) (a : Fin p) (b : Fin q) (H : Fin (p + q) → ℝ)
    : ℂ := ∏ jk ∈ (posRootPairs (p + q)).erase (Fin.castAdd q a, Fin.natAdd p b), rootFactor (H
    jk.1 - H jk.2)
theorem weylDenominator_eq_mul_punctured (p q : ℕ) (a : Fin p) (b : Fin q) (H : Fin (p + q) → ℝ) :
    weylDenominator H = rootFactor (H (Fin.castAdd q a) - H (Fin.natAdd p b)) *
    weylDenominatorPunctured p q a b H := (Finset.mul_prod_erase (posRootPairs (p + q)) (fun jk ↦
    rootFactor (H jk.1 - H jk.2)) ((mem_posRootPairs_iff (Fin.castAdd q a, Fin.natAdd p b)).mpr
    (castAdd_lt_natAdd_fin a b))).symm
/-- Principal Levi character component attached to $W_{a,b}(K, T)$. -/
noncomputable def wallStabilizerCharacter (p q : ℕ) (a : Fin p) (b : Fin q) (lam H : Fin (p + q) →
    ℝ) : ℂ := (chamberSign p q lam * wallStabilizerNumerator p q a b lam H) / weylDenominator H
/-- Trigonometric quotient polynomial $Q_{a,b}(\lambda, m, H)$ across the noncompact root wall. -/
noncomputable def wallPoleQuotient (p q : ℕ) (a : Fin p) (b : Fin q) (lam : Fin (p + q) → ℝ) (m :
    ℕ) (H : Fin (p + q) → ℝ) : ℂ := wallCofactor p q a b lam H * ∑ r ∈ Finset.range m, Complex.exp
    (Complex.I * (((lam (Fin.natAdd p b) + (r : ℝ) + 1 / 2) * H (Fin.castAdd q a) + (lam
    (Fin.castAdd q a) - (r : ℝ) - 1 / 2) * H (Fin.natAdd p b)) : ℝ))
theorem wallStabNumerator_sub_swap_on_wall (p q : ℕ) (a : Fin p) (b : Fin q) (lam : Fin (p + q) →
    ℝ) {H : Fin (p + q) → ℝ} (hwall : H (Fin.castAdd q a) = H (Fin.natAdd p b)) :
    wallStabilizerNumerator p q a b lam H - wallStabilizerNumerator p q a b (permAct
    (noncompactTransp a b) lam) H = 0 := by
  unfold wallStabilizerNumerator
  rw [wallCofactor_perm_noncompactTransp, sub_eq_zero, hwall]
  simp only [permAct_apply, noncompactTransp, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  exact congrArg _ (congrArg (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) (by ring))
theorem wallStabilizerCharacter_add_swap_eq (p q : ℕ) (a : Fin p) (b : Fin q) (lam : Fin (p + q) →
    ℝ) (m : ℕ) (hm : lam (Fin.castAdd q a) - lam (Fin.natAdd p b) = (m : ℝ)) {H : Fin (p + q) → ℝ}
    (hfac_ne : rootFactor (H (Fin.castAdd q a) - H (Fin.natAdd p b)) ≠ 0) (hpunc :
    weylDenominatorPunctured p q a b H ≠ 0) : wallStabilizerCharacter p q a b lam H +
    wallStabilizerCharacter p q a b (permAct (noncompactTransp a b) lam) H = (chamberSign p q lam *
    wallPoleQuotient p q a b lam m H) / weylDenominatorPunctured p q a b H := by
  have hsplit := weylDenominator_eq_mul_punctured p q a b H
  have hcham_swap : chamberSign p q (permAct (noncompactTransp a b) lam) = -chamberSign p q lam :=
    by
    rw [chamberSign, chamberSign, rootSign_permAct, sign_noncompactTransp]
    push_cast
    ring
  let g : ℕ → ℂ := fun r ↦ Complex.exp (Complex.I * (((lam (Fin.natAdd p b) + (r : ℝ)) * H
    (Fin.castAdd q a) + (lam (Fin.castAdd q a) - (r : ℝ)) * H (Fin.natAdd p b)) : ℝ))
  have hstep : ∀ r : ℕ, rootFactor (H (Fin.castAdd q a) - H (Fin.natAdd p b)) * Complex.exp
    (Complex.I * (((lam (Fin.natAdd p b) + (r : ℝ) + 1 / 2) * H (Fin.castAdd q a) + (lam
    (Fin.castAdd q a) - (r : ℝ) - 1 / 2) * H (Fin.natAdd p b)) : ℝ)) = g (r + 1) - g r := fun r ↦
    by
      rw [rootFactor, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      dsimp only [g]
      push_cast
      exact congrArg₂ _ (congrArg Complex.exp (by ring)) (congrArg Complex.exp (by ring))
  have htel : rootFactor (H (Fin.castAdd q a) - H (Fin.natAdd p b)) * (∑ r ∈ Finset.range m,
    Complex.exp (Complex.I * (((lam (Fin.natAdd p b) + (r : ℝ) + 1 / 2) * H (Fin.castAdd q a) +
    (lam (Fin.castAdd q a) - (r : ℝ) - 1 / 2) * H (Fin.natAdd p b)) : ℝ))) = Complex.exp (Complex.I
    * ((lam (Fin.castAdd q a) * H (Fin.castAdd q a) + lam (Fin.natAdd p b) * H (Fin.natAdd p b)) :
    ℝ)) - Complex.exp (Complex.I * ((lam (Fin.natAdd p b) * H (Fin.castAdd q a) + lam (Fin.castAdd
    q a) * H (Fin.natAdd p b)) : ℝ)) := by
    rw [Finset.mul_sum, (Finset.sum_congr rfl fun r _ ↦ hstep r).trans (Finset.sum_range_sub g m)]
    dsimp only [g]
    rw [show lam (Fin.natAdd p b) + (m : ℝ) = lam (Fin.castAdd q a) by linarith, show lam
      (Fin.castAdd q a) - (m : ℝ) = lam (Fin.natAdd p b) by linarith]
    simp
  have hfac : wallStabilizerNumerator p q a b lam H - wallStabilizerNumerator p q a b (permAct
    (noncompactTransp a b) lam) H = rootFactor (H (Fin.castAdd q a) - H (Fin.natAdd p b)) *
    wallPoleQuotient p q a b lam m H := by
    rw [wallStabilizerNumerator, wallStabilizerNumerator, wallPoleQuotient,
      wallCofactor_perm_noncompactTransp]
    simp only [permAct_apply, noncompactTransp, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    linear_combination wallCofactor p q a b lam H * htel.symm
  have hden_ne := mul_ne_zero hfac_ne hpunc
  apply mul_left_cancel₀ hden_ne
  rw [wallStabilizerCharacter, wallStabilizerCharacter, hcham_swap, ← add_div, hsplit,
    mul_div_cancel₀ _ hden_ne, mul_assoc, mul_div_cancel₀ _ hpunc]
  linear_combination chamberSign p q lam * hfac
/-- Euclidean squared norm $\|\lambda\|^2 = \sum_{j=1}^n \lambda_j^2$ of a real Cartan weight. -/
noncomputable def weightNormSq {n : ℕ} (lam : Fin n → ℝ) : ℝ := ∑ j : Fin n, (lam j) ^ 2
@[scoped simp] theorem weightNormSq_zero (n : ℕ) : weightNormSq (0 : Fin n → ℝ) = 0 := by
  simp [weightNormSq]
theorem weightNormSq_permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) : weightNormSq
    (permAct σ lam) = weightNormSq lam := Equiv.sum_comp σ.symm (fun j ↦ (lam j) ^ 2)
/-- Radial Harish-Chandra Casimir Laplacian $\mathcal{D} F(H) = \sum_{j=1}^n \partial_j^2 F(H)$. -/
noncomputable def cartanCasimir {n : ℕ} (F : (Fin n → ℝ) → ℂ) (H : Fin n → ℝ) : ℂ := ∑ j : Fin n,
    deriv (deriv (fun t : ℝ ↦ F (Function.update H j t))) (H j)
private lemma hasDerivAt_torusExp_update {n : ℕ} (lam H : Fin n → ℝ) (j : Fin n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ torusExp lam (Function.update H j t)) ((Complex.I * (lam j : ℂ)) *
    torusExp lam (Function.update H j x)) x := by
  let rest : ℝ := ∑ k ∈ Finset.univ.erase j, lam k * H k
  have hfun : (fun t : ℝ ↦ torusExp lam (Function.update H j t)) = fun t : ℝ ↦ Complex.exp
    (Complex.I * ((lam j : ℂ) * (t : ℂ) + rest)) := funext fun t ↦ by
    unfold torusExp
    congr 2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
      Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]]
    dsimp only [rest]
    push_cast
    ring
  have hd := hasDerivAt_cexp_linear (lam j) rest x
  rw [← hfun] at hd
  convert hd using 1
  rw [congrFun hfun x]
  ring
theorem cartanCasimir_torusExp {n : ℕ} (lam H : Fin n → ℝ) : cartanCasimir (torusExp lam) H =
    -(weightNormSq lam : ℂ) * torusExp lam H := by
  have h2 : ∀ j : Fin n, deriv (deriv (fun t : ℝ ↦ torusExp lam (Function.update H j t))) (H j) =
    -((lam j : ℂ) ^ 2) * torusExp lam H := fun j ↦ by
    have hd1 : deriv (fun t : ℝ ↦ torusExp lam (Function.update H j t)) = fun x : ℝ ↦ (Complex.I *
      (lam j : ℂ)) * torusExp lam (Function.update H j x) := funext fun x ↦
      (hasDerivAt_torusExp_update lam H j x).deriv
    rw [hd1, ((hasDerivAt_torusExp_update lam H j (H j)).const_mul (Complex.I * (lam j :
      ℂ))).deriv, Function.update_eq_self]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [cartanCasimir, h2, ← Finset.sum_mul, weightNormSq, Complex.ofReal_sum,
    Complex.ofReal_pow, Finset.sum_neg_distrib]
theorem cartanCasimir_permAct_torusExp {n : ℕ} (σ : Equiv.Perm (Fin n)) (lam H : Fin n → ℝ) :
    cartanCasimir (torusExp (permAct σ lam)) H = -(weightNormSq lam : ℂ) * torusExp (permAct σ lam)
    H := by rw [cartanCasimir_torusExp, weightNormSq_permAct]
private lemma cartanCasimir_finset_sum_torusExp {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ) (mu
    : ι → Fin n → ℝ) (H : Fin n → ℝ) : cartanCasimir (fun H' ↦ ∑ i ∈ s, c i * torusExp (mu i) H') H
    = ∑ i ∈ s, c i * (-(weightNormSq (mu i) : ℂ) * torusExp (mu i) H) := by
  have hd1 : ∀ (coeff : ι → ℂ) (j : Fin n) (x : ℝ), deriv (fun y : ℝ ↦ ∑ i ∈ s, coeff i * torusExp
    (mu i) (Function.update H j y)) x = ∑ i ∈ s, (coeff i * (Complex.I * (mu i j : ℂ))) * torusExp
    (mu i) (Function.update H j x) := fun coeff j x ↦ by
    have hs := HasDerivAt.sum fun i (_ : i ∈ s) ↦ (hasDerivAt_torusExp_update (mu i) H j
      x).const_mul (coeff i)
    have hfn : (∑ i ∈ s, fun y : ℝ ↦ coeff i * torusExp (mu i) (Function.update H j y)) =
        fun y : ℝ ↦ ∑ i ∈ s, coeff i * torusExp (mu i) (Function.update H j y) :=
      funext fun y ↦ by simp
    rw [← hfn, hs.deriv]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [cartanCasimir]
  have hp2 : ∀ j : Fin n, deriv (deriv (fun t : ℝ ↦ ∑ i ∈ s, c i * torusExp (mu i) (Function.update
    H j t))) (H j) = ∑ i ∈ s, c i * (-((mu i j : ℂ) ^ 2) * torusExp (mu i) H) := fun j ↦ by
    rw [funext (hd1 c j), hd1 (fun i ↦ c i * (Complex.I * (mu i j : ℂ))) j (H j),
      Function.update_eq_self]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hp2 j, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, weightNormSq, Complex.ofReal_sum,
      Complex.ofReal_pow, Finset.sum_neg_distrib]
private lemma cartanCasimir_congr_regular {n : ℕ} {F G : (Fin n → ℝ) → ℂ} (heq : ∀ H' : Fin n → ℝ,
    weylDenominator H' ≠ 0 → F H' = G H') {H : Fin n → ℝ} (hreg : weylDenominator H ≠ 0) :
    cartanCasimir F H = cartanCasimir G H := by
  have hcont_den : Continuous (@weylDenominator n) := by
    unfold weylDenominator rootFactor
    fun_prop
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem : {t : ℝ | weylDenominator (Function.update H j t) ≠ 0} ∈ nhds (H j) :=
    ((isOpen_compl_singleton.preimage hcont_den).preimage
    (by fun_prop : Continuous fun t : ℝ ↦ Function.update H j t)).mem_nhds (by simpa using hreg)
  have hev : (fun t : ℝ ↦ F (Function.update H j t)) =ᶠ[nhds (H j)] fun t : ℝ ↦ G (Function.update
    H j t) := by
    filter_upwards [hmem] with t ht
    exact heq _ ht
  exact hev.deriv.deriv_eq
theorem cartanCasimir_weylDenom_mul_char (p q : ℕ) (lam : Fin (p + q) → ℝ) {H : Fin (p + q) → ℝ}
    (hreg : weylDenominator H ≠ 0) : cartanCasimir (fun H' ↦ weylDenominator H' * ellipticCharacter
    p q lam H') H = -(weightNormSq lam : ℂ) * (weylDenominator H * ellipticCharacter p q lam H) :=
    by
  have heq : ∀ H' : Fin (p + q) → ℝ, weylDenominator H' ≠ 0 → weylDenominator H' *
    ellipticCharacter p q lam H' = ∑ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q), (chamberSign p q
    lam * compactSign w) * torusExp (permAct (blockPerm w) lam) H' := fun H' hH' ↦ by
      rw [weylDenom_mul_ellipticCharacter p q lam hH', compactNumerator, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [cartanCasimir_congr_regular heq hreg, heq H hreg, cartanCasimir_finset_sum_torusExp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [weightNormSq_permAct]
  ring
theorem norm_weylDenom_mul_char_le (p q : ℕ) (lam : Fin (p + q) → ℝ) {H : Fin (p + q) → ℝ} (hreg :
    weylDenominator H ≠ 0) : ‖weylDenominator H * ellipticCharacter p q lam H‖ ≤ (Fintype.card
    (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : ℝ) := by
  rw [weylDenom_mul_ellipticCharacter p q lam hreg, norm_mul]
  have hcs : ‖chamberSign p q lam‖ ≤ 1 := by
    rw [chamberSign, rootSign, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sign_cast_finset_prod]
    rcases SignType.trichotomy (SignType.sign (∏ i ∈ posRootPairs (p + q), (lam i.1 - lam i.2)))
      with h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
  have hnum := norm_compactNumerator_le_factorial p q lam H
  rw [show (Nat.factorial p * Nat.factorial q : ℝ) = (Fintype.card (Equiv.Perm (Fin p) × Equiv.Perm
    (Fin q)) : ℝ) by
    simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]] at hnum
  exact (mul_le_mul hcs hnum (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
private lemma exists_strictMono_separating_vec {n : ℕ} (S : Finset (Fin n → ℝ)) : ∃ v : Fin n → ℝ,
    StrictMono v ∧ Set.InjOn (fun mu : Fin n → ℝ ↦ ∑ j : Fin n, mu j * v j) S := by
  classical
  induction n with
  | zero => exact ⟨0, fun j ↦ Fin.elim0 j, fun _ _ _ _ _ ↦ funext fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    rcases ih (S.image (fun mu ↦ fun i : Fin m ↦ mu i.castSucc)) with ⟨v₀, hvmono, hv₀⟩
    let ratio : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun p ↦ |-(∑ i : Fin m, (p.1
      i.castSucc - p.2 i.castSucc) * v₀ i) / (p.1 (Fin.last m) - p.2 (Fin.last m))|
    let t : ℝ := 1 + (∑ i : Fin m, |v₀ i|) + ∑ p ∈ S ×ˢ S, ratio p
    have hrsum : 0 ≤ ∑ p ∈ S ×ˢ S, ratio p := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨Fin.snoc v₀ t, fun i j hij ↦ ?_, fun x hx y hy heq ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j hij
      · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun i₀ _ ↦ ?_) i
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        have hi_le := (le_abs_self (v₀ i₀)).trans (Finset.single_le_sum (fun k _ ↦ abs_nonneg (v₀
          k)) (Finset.mem_univ i₀))
        dsimp only [t]
        linarith
      · refine Fin.lastCases (fun h ↦ absurd (lt_of_lt_of_le h (Fin.le_last _)) (lt_irrefl _)) (fun
        i₀ hlt ↦ ?_) i
        simpa using hvmono (Fin.castSucc_lt_castSucc_iff.mp hlt)
    · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at heq
      by_cases hlast : x (Fin.last m) = y (Fin.last m)
      · rw [hlast] at heq
        have hinit := hv₀ (Finset.mem_image.mpr ⟨x, hx, rfl⟩) (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
          (by linarith)
        exact funext fun j ↦ Fin.lastCases hlast (fun i ↦ congrFun hinit i) j
      · exfalso
        have ht_eq : t = -(∑ i : Fin m, (x i.castSucc - y i.castSucc) * v₀ i) / (x (Fin.last m) - y
          (Fin.last m)) := by
          rw [eq_div_iff (sub_ne_zero.mpr hlast)]
          have hsub : (∑ i : Fin m, (x i.castSucc - y i.castSucc) * v₀ i) = (∑ i : Fin m, x
            i.castSucc * v₀ i) - ∑ i : Fin m, y i.castSucc * v₀ i := by
            simp only [sub_mul, Finset.sum_sub_distrib]
          linarith
        have hle := Finset.single_le_sum (f := ratio) (fun _ _ ↦ abs_nonneg _)
          (Finset.mk_mem_product (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy))
        have habs : t ≤ ratio (x, y) := ht_eq ▸ le_abs_self t
        have hvsum : 0 ≤ ∑ i : Fin m, |v₀ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp only [t] at habs
        linarith
theorem torusExp_linearIndep_regularTorus {n : ℕ} {S : Finset (Fin n → ℝ)} {c : (Fin n → ℝ) → ℂ}
    (hzero : ∀ H : Fin n → ℝ, weylDenominator H ≠ 0 → ∑ mu ∈ S, c mu * torusExp mu H = 0) : ∀ mu ∈
    S, c mu = 0 := by
  classical
  rcases exists_strictMono_separating_vec S with ⟨v, hvmono, hv⟩
  let M : ℝ := 1 + 2 * (∑ j : Fin n, |v j|) + ∑ mu ∈ S, |∑ j : Fin n, mu j * v j|
  have hv_nn : 0 ≤ ∑ j : Fin n, |v j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha_nn : 0 ≤ ∑ mu ∈ S, |∑ j : Fin n, mu j * v j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM : 0 < M := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg
    zero_le_two hv_nn)) ha_nn
  let tau : ℝ := 1 / (((S.card : ℝ) + 1) * M)
  have hcard1 : 0 < (S.card : ℝ) + 1 := by positivity
  have htau : 0 < tau := div_pos zero_lt_one (mul_pos hcard1 hM)
  let e : Fin S.card ≃ S := S.equivFin.symm
  let z : Fin S.card → ℂ := fun b ↦ Complex.exp (Complex.I * (tau * ∑ j : Fin n, (e b).1 j * v j :
    ℝ))
  have hz_inj : Function.Injective z := fun b₁ b₂ hzb ↦ by
    by_contra hne
    have ha_ne : (∑ j : Fin n, (e b₁).1 j * v j) ≠ ∑ j : Fin n, (e b₂).1 j * v j := fun h ↦ hne
      (e.injective (Subtype.ext (hv (e b₁).2 (e b₂).2 h)))
    rcases Complex.exp_eq_exp_iff_exists_int.mp hzb with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    have hreal_eq : tau * ((∑ j : Fin n, (e b₁).1 j * v j) - ∑ j : Fin n, (e b₂).1 j * v j) = (k :
      ℝ) * (2 * Real.pi) := by linarith
    have h1 := Finset.single_le_sum (f := fun mu : Fin n → ℝ ↦ |∑ j : Fin n, mu j * v j|) (fun _ _
      ↦ abs_nonneg _) (e b₁).2
    have h2 := Finset.single_le_sum (f := fun mu : Fin n → ℝ ↦ |∑ j : Fin n, mu j * v j|) (fun _ _
      ↦ abs_nonneg _) (e b₂).2
    have habs_lt : |tau * ((∑ j : Fin n, (e b₁).1 j * v j) - ∑ j : Fin n, (e b₂).1 j * v j)| < 2 :=
      by
      rw [abs_mul, abs_of_pos htau, show tau = ((S.card + 1 : ℝ) * M)⁻¹ from one_div _,
        inv_mul_lt_iff₀ (mul_pos hcard1 hM)]
      have htri := abs_sub (∑ j : Fin n, (e b₁).1 j * v j) (∑ j : Fin n, (e b₂).1 j * v j)
      dsimp only [M]
      nlinarith
    rw [hreal_eq, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at habs_lt
    have hk_abs : |(k : ℝ)| < 1 := by nlinarith [Real.two_le_pi]
    have hk1 : k < 1 := by exact_mod_cast (abs_lt.mp hk_abs).2
    have hk2 : (-1 : ℤ) < k := by exact_mod_cast (abs_lt.mp hk_abs).1
    rw [show k = 0 by omega, Int.cast_zero, zero_mul] at hreal_eq
    exact mul_ne_zero (ne_of_gt htau) (sub_ne_zero.mpr ha_ne) hreal_eq
  have hdet_ne : (Matrix.vandermonde z).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz_inj
  let vec : Fin S.card → ℂ := fun b ↦ c (e b).1 * z b
  have hmul_zero : (Matrix.vandermonde z).transpose.mulVec vec = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hreg_k : weylDenominator (fun j ↦ ((k : ℝ) + 1) * tau * v j) ≠ 0 := by
      rw [weylDenominator, Finset.prod_ne_zero_iff]
      intro jk hjk
      rw [rootFactor_ne_zero_iff, show (((k : ℝ) + 1) * tau * v jk.1 - ((k : ℝ) + 1) * tau * v
        jk.2) / 2 = -((((k : ℝ) + 1) * tau * (v jk.2 - v jk.1)) / 2) by ring, Real.sin_neg,
        neg_ne_zero]
      have hlt : v jk.1 < v jk.2 := hvmono (Finset.mem_filter.mp hjk).2
      have hv_diff_le : v jk.2 - v jk.1 < M := by
        have hs1 := (le_abs_self (v jk.2)).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j))
          (Finset.mem_univ jk.2))
        have hs2 := (neg_le_abs (v jk.1)).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j))
          (Finset.mem_univ jk.1))
        dsimp only [M]
        linarith
      have hk_le : (k : ℝ) + 1 ≤ (S.card : ℝ) + 1 := by
        linarith [Nat.cast_le (α := ℝ).mpr (le_of_lt k.isLt)]
      have hprod_lt : ((k : ℝ) + 1) * tau * (v jk.2 - v jk.1) < 1 := by
        dsimp only [tau]
        rw [show ((k : ℝ) + 1) * (1 / (((S.card : ℝ) + 1) * M)) * (v jk.2 - v jk.1) = (((k : ℝ) +
          1) * (v jk.2 - v jk.1)) / (((S.card : ℝ) + 1) * M) by ring, div_lt_one (mul_pos hcard1
          hM)]
        have hpos_d : 0 < v jk.2 - v jk.1 := sub_pos.mpr hlt
        nlinarith
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos (by positivity) (sub_pos.mpr
        hlt)) two_pos) (by linarith [Real.two_le_pi]))
    have hspec := hzero (fun j ↦ ((k : ℝ) + 1) * tau * v j) hreg_k
    rw [← Finset.sum_attach S] at hspec
    refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans ((Equiv.sum_comp e (fun sub ↦ c sub.1 *
      torusExp sub.1 (fun j ↦ ((k : ℝ) + 1) * tau * v j))).trans hspec)
    dsimp only [vec, z]
    rw [show z b ^ (k : ℕ) * (c (e b).1 * z b) = c (e b).1 * (z b ^ ((k : ℕ) + 1)) by ring]
    congr 1
    dsimp only [z]
    rw [← Complex.exp_nsmul, torusExp]
    congr 1
    simp only [nsmul_eq_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    push_cast
    ring
  have hadj := congrArg (Matrix.vandermonde z).transpose.adjugate.mulVec hmul_zero
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hadj
  have hvec0 := (smul_eq_zero.mp hadj).resolve_left hdet_ne
  intro mu hmu
  have hb : c mu * z (e.symm ⟨mu, hmu⟩) = 0 := by
    simpa [vec] using congrFun hvec0 (e.symm ⟨mu, hmu⟩)
  exact (mul_eq_zero.mp hb).resolve_right (Complex.exp_ne_zero _)
theorem eq_ellipticCharacter_of_casimir (p q : ℕ) {lam : Fin (p + q) → ℝ} (hlam : IsRegularWeight
    lam) {S : Finset (Fin (p + q) → ℝ)} (hmem : lam ∈ S) (hS : ∀ (w : Equiv.Perm (Fin p) ×
    Equiv.Perm (Fin q)) (mu : Fin (p + q) → ℝ), mu ∈ S → permAct (blockPerm w) mu ∈ S) {c : (Fin (p
    + q) → ℝ) → ℂ} {Ψ : (Fin (p + q) → ℝ) → ℂ} (hexp : ∀ H : Fin (p + q) → ℝ, weylDenominator H ≠ 0
    → weylDenominator H * Ψ H = ∑ mu ∈ S, c mu * torusExp mu H) (hcas : ∀ H : Fin (p + q) → ℝ,
    weylDenominator H ≠ 0 → cartanCasimir (fun H' ↦ weylDenominator H' * Ψ H') H = -(weightNormSq
    lam : ℂ) * (weylDenominator H * Ψ H)) (hinv : ∀ (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (H : Fin (p + q) → ℝ), weylDenominator H ≠ 0 → Ψ (permAct (blockPerm w) H) = Ψ H) (hsupp : ∀ mu
    ∈ S, weightNormSq mu = weightNormSq lam → c mu ≠ 0 → ∃ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin
    q), permAct (blockPerm w) lam = mu) (hlead : c lam = chamberSign p q lam) {H : Fin (p + q) → ℝ}
    (hreg : weylDenominator H ≠ 0) : Ψ H = ellipticCharacter p q lam H := by
  classical
  have hcas_coeff := torusExp_linearIndep_regularTorus (S := S) (c := fun mu ↦ c mu *
    ((weightNormSq lam : ℂ) - (weightNormSq mu : ℂ))) fun H' hH' ↦ by
    have hFG : cartanCasimir (fun x ↦ ∑ mu ∈ S, c mu * torusExp mu x) H' = -(weightNormSq lam : ℂ)
      * ∑ mu ∈ S, c mu * torusExp mu H' := by
      rw [← cartanCasimir_congr_regular hexp hH', hcas H' hH', hexp H' hH']
    rw [cartanCasimir_finset_sum_torusExp, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      at hFG
    exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans hFG
  have horb_c : ∀ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q), c (permAct (blockPerm w) lam) =
    compactSign w * chamberSign p q lam := fun w ↦ by
    have hd_all := torusExp_linearIndep_regularTorus (S := S) (c := fun mu ↦ c (permAct (blockPerm
      w) mu) - compactSign w * c mu) fun H' hH' ↦ by
      have hsgn_ne : compactSign w ≠ 0 := fun h0 ↦ zero_ne_one ((zero_mul (compactSign
        w)).symm.trans (h0 ▸ compactSign_mul_self w))
      have hH'_w : weylDenominator (permAct (blockPerm w) H') ≠ 0 := by
        rw [weylDenominator_permAct, sign_blockPerm]
        exact mul_ne_zero hsgn_ne hH'
      have hskew : (∑ nu ∈ S, c nu * torusExp nu (permAct (blockPerm w) H')) = compactSign w * ∑ mu
        ∈ S, c mu * torusExp mu H' := by
        rw [← hexp _ hH'_w, ← hexp H' hH', hinv w H' hH', weylDenominator_permAct, sign_blockPerm,
          mul_assoc]
      have hreidx : (∑ mu ∈ S, c (permAct (blockPerm w) mu) * torusExp mu H') = ∑ nu ∈ S, c nu *
        torusExp nu (permAct (blockPerm w) H') := Finset.sum_nbij' (permAct (blockPerm w)) (permAct
        (blockPerm w⁻¹)) (fun mu hmu ↦ hS w mu hmu) (fun nu hnu ↦ hS w⁻¹ nu hnu) (fun mu _ ↦ by
            rw [← permAct_mul, ← blockPerm_mul, inv_mul_cancel, blockPerm_one, permAct_one]) (fun
              nu _ ↦ by
            rw [← permAct_mul, ← blockPerm_mul, mul_inv_cancel, blockPerm_one, permAct_one]) (fun
              mu _ ↦ congrArg (c (permAct (blockPerm w) mu) * ·) ((torusExp_permAct_left (blockPerm
              w) mu (permAct (blockPerm w) H')).trans (congrArg (torusExp mu) (funext fun j ↦
              congrArg H' (Equiv.symm_apply_apply _ j)))).symm)
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hreidx]
      exact sub_eq_zero.mpr hskew
    exact (sub_eq_zero.mp (hd_all lam hmem)).trans (by rw [hlead])
  have hinj_orb : Function.Injective (fun w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ↦ permAct
    (blockPerm w) lam) := fun w₁ w₂ heq ↦ by
    apply blockPerm_injective p q
    ext j
    have hj := congrFun heq (blockPerm w₁ j)
    simp only [permAct_apply, Equiv.symm_apply_apply] at hj
    by_contra hne_idx
    have hne_fin : j ≠ (blockPerm w₂).symm (blockPerm w₁ j) := fun h ↦ hne_idx (congrArg Fin.val
      ((Equiv.apply_symm_apply _ _).symm.trans (congrArg _ h.symm)))
    rcases lt_or_gt_of_ne hne_fin with hlt | hgt
    · exact hlam j _ hlt hj
    · exact hlam _ j hgt hj.symm
  let orb : Finset (Fin (p + q) → ℝ) := Finset.univ.image (fun w ↦ permAct (blockPerm w) lam)
  have horb_sub : orb ⊆ S := Finset.image_subset_iff.mpr fun w _ ↦ hS w lam hmem
  have hzero_off : ∀ mu ∈ S, mu ∉ orb → c mu * torusExp mu H = 0 := fun mu hmu hnot_orb ↦ by
    by_cases hc0 : c mu = 0
    · simp [hc0]
    · rcases mul_eq_zero.mp (hcas_coeff mu hmu) with hc_z | hdiff_z
      · exact absurd hc_z hc0
      · have hsub_r : weightNormSq lam - weightNormSq mu = 0 := by exact_mod_cast hdiff_z
        rcases hsupp mu hmu (by linarith) hc0 with ⟨w, rfl⟩
        exact absurd (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩) hnot_orb
  apply mul_left_cancel₀ hreg
  rw [hexp H hreg, ← Finset.sum_subset horb_sub hzero_off, weylDenom_mul_ellipticCharacter p q lam
    hreg, Finset.sum_image (fun _ _ _ _ h ↦ hinj_orb h), compactNumerator, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [horb_c w]
  ring
/-- Closed rank-$3$ Harish-Chandra parameter $\lambda_{U(2,1)} = (3, 2, 1)$ for $U(2, 1)$. -/
def u21HarishChandraParam : Fin 3 → ℝ := intWeight ![3, 2, 1]
/-- Closed rank-$3$ regular compact Cartan torus element $H_{U(2,1)} = (\pi, \pi/2, 0)$. -/
noncomputable def u21TorusPoint : Fin 3 → ℝ := fun j ↦ ((![2, 1, 0] : Fin 3 → ℤ) j : ℝ) * (Real.pi
    / 2)
/-- Closed rank-$3$ singular compact Cartan element $(1, 1, 0)$ on $H_0 = H_1$. -/
def u21SingularPoint : Fin 3 → ℝ := ![1, 1, 0]
/-- Closed rank-$3$ singular weight $(2, 2, 1)$ on $\lambda_0 = \lambda_1$. -/
def u21SingularWeight : Fin 3 → ℝ := intWeight ![2, 2, 1]
/-- Closed rank-$4$ Harish-Chandra parameter $\lambda_{U(2,2)} = (4, 3, 2, 1)$ for $U(2, 2)$. -/
def u22HarishChandraParam : Fin 4 → ℝ := intWeight ![4, 3, 2, 1]
/-- Closed rank-$4$ regular compact Cartan element $(\pi, \pi/2, 0, -\pi/2)$ on $U(2, 2)$. -/
noncomputable def u22TorusPoint : Fin 4 → ℝ := fun j ↦ ((![2, 1, 0, -1] : Fin 4 → ℤ) j : ℝ) *
    (Real.pi / 2)
private lemma isRegularTorus_of_halfPi {n : ℕ} {v : Fin n → ℤ} (hv : ∀ j k : Fin n, j < k → 0 < v j
    - v k ∧ v j - v k < 4) : IsRegularTorus (fun j ↦ (v j : ℝ) * (Real.pi / 2)) := fun j k hjk ↦ by
  obtain ⟨hpos, hlt4⟩ := hv j k hjk
  have hd_pos : (0 : ℝ) < ((v j : ℝ) - v k) := sub_pos.mpr (Int.cast_lt.mpr (sub_pos.mp hpos))
  have hd_lt : ((v j : ℝ) - v k) < 4 := by exact_mod_cast hlt4
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos]))
theorem isRegularTorus_u21Point : IsRegularTorus u21TorusPoint := isRegularTorus_of_halfPi
    (by decide)
theorem not_isRegularTorus_u21Singular : ¬ IsRegularTorus u21SingularPoint :=
  fun h ↦ by simpa [u21SingularPoint] using h 0 1 (by decide)
theorem isRegularTorus_u22Point : IsRegularTorus u22TorusPoint := isRegularTorus_of_halfPi
    (by decide)
theorem isRegularWeight_u21Param : IsRegularWeight u21HarishChandraParam := fun j k hjk heq ↦
    absurd (Int.cast_injective heq) ((by decide : ∀ a b : Fin 3, a < b → (![3, 2, 1] : Fin 3 → ℤ) a
    ≠ (![3, 2, 1] : Fin 3 → ℤ) b) j k hjk)
theorem not_isRegularWeight_u21Singular : ¬ IsRegularWeight u21SingularWeight := fun h ↦ h 0 1
    (by decide) rfl
theorem isRegularWeight_u22Param : IsRegularWeight u22HarishChandraParam := fun j k hjk heq ↦
    absurd (Int.cast_injective heq) ((by decide : ∀ a b : Fin 4, a < b → (![4, 3, 2, 1] : Fin 4 →
    ℤ) a ≠ (![4, 3, 2, 1] : Fin 4 → ℤ) b) j k hjk)
private lemma exp_int_halfPi (a b q : ℤ) (r : ℕ) (hm : a * b = 4 * q + (r : ℤ)) : Complex.exp
    (Complex.I * ((a : ℝ) * ((b : ℝ) * (Real.pi / 2)) : ℝ)) = Complex.I ^ r := by
  have heq : Complex.I * ↑((a : ℝ) * ((b : ℝ) * (Real.pi / 2))) = (q : ℂ) * (2 * Real.pi *
    Complex.I) + (r : ℕ) • ((Real.pi : ℂ) / 2 * Complex.I) := by
    rw [← mul_assoc, ← Int.cast_mul, hm]
    push_cast
    simp only [nsmul_eq_mul]
    ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_nsmul,
    Complex.exp_pi_div_two_mul_I]
private lemma u21_num_halfPi (u v : Fin 3 → ℤ) (q00 q11 q01 q10 q22 : ℤ) (r00 r11 r01 r10 r22 : ℕ)
    (h00 : u 0 * v 0 = 4 * q00 + (r00 : ℤ)) (h11 : u 1 * v 1 = 4 * q11 + (r11 : ℤ)) (h01 : u 0 * v
    1 = 4 * q01 + (r01 : ℤ)) (h10 : u 1 * v 0 = 4 * q10 + (r10 : ℤ)) (h22 : u 2 * v 2 = 4 * q22 +
    (r22 : ℤ)) : compactNumerator 2 1 (intWeight u) (fun j ↦ (v j : ℝ) * (Real.pi / 2)) =
    (Complex.I ^ r00 * Complex.I ^ r11 - Complex.I ^ r01 * Complex.I ^ r10) * Complex.I ^ r22 := by
  rw [compactNumerator_eq_det_mul_det, Matrix.det_fin_two, Matrix.det_fin_one]
  dsimp only [expBlockMatrix, intWeight]
  rw [show Fin.castAdd 1 (0 : Fin 2) = 0 from rfl, show Fin.castAdd 1 (1 : Fin 2) = 1 from rfl,
    show Fin.natAdd 2 (0 : Fin 1) = 2 from rfl, exp_int_halfPi _ _ _ _ h00, exp_int_halfPi _ _ _ _
    h11, exp_int_halfPi _ _ _ _ h01, exp_int_halfPi _ _ _ _ h10, exp_int_halfPi _ _ _ _ h22]
private lemma chamberSign_intWeight_eq_one {p q : ℕ} {u : Fin (p + q) → ℤ} (hpq : Even
    (halfSymSpaceDim p q)) (hu : ∀ jk ∈ posRootPairs (p + q), u jk.2 < u jk.1) : chamberSign p q
    (intWeight u) = 1 := by
  rcases hpq with ⟨m, hm⟩
  have hprod : (∏ jk ∈ posRootPairs (p + q), (SignType.sign (intWeight u jk.1 - intWeight u jk.2) :
    ℝ)) = 1 := Finset.prod_eq_one fun jk hjk ↦ by
      simp [intWeight, sign_pos (sub_pos.mpr (Int.cast_lt.mpr (hu jk hjk)))]
  rw [chamberSign, rootSign, hm, hprod, Complex.ofReal_one, mul_one, ← two_mul, pow_mul]
  norm_num
private lemma chamberSign_u21Param : chamberSign 2 1 u21HarishChandraParam = 1 :=
    chamberSign_intWeight_eq_one ⟨1, rfl⟩ (by decide)
private lemma weylDenominator_u22_eval : weylDenominator u22TorusPoint = -16 := by
  have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp4 : posRootPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [weylDenominator_eq_prod_sin, hp4]
  have hcard : ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)).card = 6
    := by decide
  rw [hcard, ← Complex.ofReal_prod, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp only [u22TorusPoint, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.cast_ofNat, Int.cast_one, Int.cast_zero, Int.cast_neg]
  rw [show ((2 : ℝ) * (Real.pi / 2) - 1 * (Real.pi / 2)) / 2 = Real.pi / 4 by ring, show ((2 : ℝ) *
    (Real.pi / 2) - 0 * (Real.pi / 2)) / 2 = Real.pi / 2 by ring, show ((2 : ℝ) * (Real.pi / 2) -
    -1 * (Real.pi / 2)) / 2 = Real.pi - Real.pi / 4 by ring, show ((1 : ℝ) * (Real.pi / 2) - 0 *
    (Real.pi / 2)) / 2 = Real.pi / 4 by ring, show ((1 : ℝ) * (Real.pi / 2) - -1 * (Real.pi / 2)) /
    2 = Real.pi / 2 by ring, show ((0 : ℝ) * (Real.pi / 2) - -1 * (Real.pi / 2)) / 2 = Real.pi / 4
    by ring, Real.sin_pi_sub, Real.sin_pi_div_four, Real.sin_pi_div_two]
  push_cast
  rw [show (2 * Complex.I) ^ 6 * (((Real.sqrt 2 : ℂ) / 2) * (1 * (((Real.sqrt 2 : ℂ) / 2) *
    (((Real.sqrt 2 : ℂ) / 2) * (1 * ((Real.sqrt 2 : ℂ) / 2)))))) = ((Complex.I ^ 2) ^ 3) *
    (((Real.sqrt 2 : ℂ) ^ 2) ^ 2) * 4 by ring, Complex.I_sq, hsq2]
  norm_num
theorem ellipticCharacter_u22_eval : ellipticCharacter 2 2 u22HarishChandraParam u22TorusPoint =
    Complex.I / 8 := by
  have hcham : chamberSign 2 2 u22HarishChandraParam = 1 := chamberSign_intWeight_eq_one ⟨2, rfl⟩
    (by decide)
  have hnum : compactNumerator 2 2 u22HarishChandraParam u22TorusPoint = -2 * Complex.I := by
    rw [compactNumerator_eq_det_mul_det, Matrix.det_fin_two, Matrix.det_fin_two]
    dsimp only [expBlockMatrix, u22HarishChandraParam, intWeight, u22TorusPoint]
    rw [show Fin.castAdd 2 (0 : Fin 2) = 0 from rfl, show Fin.castAdd 2 (1 : Fin 2) = 1 from rfl,
      show Fin.natAdd 2 (0 : Fin 2) = 2 from rfl, show Fin.natAdd 2 (1 : Fin 2) = 3 from rfl,
      exp_int_halfPi _ _ 2 0 (by decide), exp_int_halfPi _ _ 0 3 (by decide), exp_int_halfPi _ _ 1
      0 (by decide), exp_int_halfPi _ _ 1 2 (by decide), exp_int_halfPi _ _ 0 0 (by decide),
      exp_int_halfPi _ _ (-1) 3 (by decide), exp_int_halfPi _ _ (-1) 2 (by decide), exp_int_halfPi
      _ _ 0 0 (by decide), pow_zero, Complex.I_sq, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I
      by ring, Complex.I_sq]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [ellipticCharacter, hcham, hnum, weylDenominator_u22_eval]
  ring
private lemma u21_num_at_torus : compactNumerator 2 1 u21HarishChandraParam u21TorusPoint = 1 +
    Complex.I := by
  unfold u21HarishChandraParam u21TorusPoint
  rw [u21_num_halfPi ![3, 2, 1] ![2, 1, 0] 1 0 0 1 0 2 2 3 0 0 (by decide) (by decide) (by decide)
    (by decide) (by decide), pow_zero, Complex.I_sq, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I
    by ring, Complex.I_sq]
  ring
theorem ellipticCharacter_u21_chamber_ne : ellipticCharacter 2 1 (permAct (noncompactTransp 1 0)
    u21HarishChandraParam) u21TorusPoint ≠ ellipticCharacter 2 1 u21HarishChandraParam
    u21TorusPoint := by
  have hreg := (isRegularTorus_iff_ne_zero u21TorusPoint).mp isRegularTorus_u21Point
  intro heq
  have hmul := congrArg (fun z ↦ weylDenominator u21TorusPoint * z) heq
  rw [weylDenom_mul_ellipticCharacter 2 1 _ hreg,
    weylDenom_mul_ellipticCharacter 2 1 _ hreg] at hmul
  have hcham_sw : chamberSign 2 1 (permAct (noncompactTransp (p := 2) (q := 1) 1 0)
    u21HarishChandraParam) = -1 := by
    rw [chamberSign, rootSign_permAct, sign_noncompactTransp]
    have hc := chamberSign_u21Param
    rw [chamberSign] at hc
    push_cast
    linear_combination -hc
  have hsw_eq : permAct (noncompactTransp (p := 2) (q := 1) 1 0) u21HarishChandraParam = intWeight
    ![3, 1, 2] := funext fun i ↦ congrArg Int.cast ((by decide : ∀ k : Fin 3, (![3, 2, 1] : Fin 3 →
    ℤ) ((noncompactTransp (p := 2) (q := 1) 1 0).symm k) = (![3, 1, 2] : Fin 3 → ℤ) k) i)
  rw [chamberSign_u21Param, hcham_sw, one_mul, u21_num_at_torus, hsw_eq] at hmul
  unfold u21TorusPoint at hmul
  rw [u21_num_halfPi ![3, 1, 2] ![2, 1, 0] 1 0 0 0 0 2 1 3 2 0 (by decide) (by decide) (by decide)
    (by decide) (by decide), pow_zero, pow_one, Complex.I_sq, show Complex.I ^ 3 = Complex.I ^ 2 *
    Complex.I by ring, Complex.I_sq] at hmul
  have hre := congrArg Complex.re hmul
  norm_num at hre
theorem ellipticCharacter_u21_perm_ne : ellipticCharacter 2 1 u21HarishChandraParam (permAct
    (noncompactTransp 1 0) u21TorusPoint) ≠ ellipticCharacter 2 1 u21HarishChandraParam
    u21TorusPoint := by
  have hreg := (isRegularTorus_iff_ne_zero u21TorusPoint).mp isRegularTorus_u21Point
  have hden_sw : weylDenominator (permAct (noncompactTransp (p := 2) (q := 1) 1 0) u21TorusPoint) =
    -weylDenominator u21TorusPoint := by
    rw [weylDenominator_permAct, sign_noncompactTransp]
    simp
  have hreg_sw : weylDenominator (permAct (noncompactTransp (p := 2) (q := 1) 1 0) u21TorusPoint) ≠
    0 := hden_sw ▸ neg_ne_zero.mpr hreg
  intro heq
  have hmul := congrArg (fun z ↦ weylDenominator u21TorusPoint * z) heq
  have h1 := weylDenom_mul_ellipticCharacter 2 1 u21HarishChandraParam hreg_sw
  rw [hden_sw, chamberSign_u21Param, one_mul] at h1
  rw [show weylDenominator u21TorusPoint * ellipticCharacter 2 1 u21HarishChandraParam
        (permAct (noncompactTransp (p := 2) (q := 1) 1 0) u21TorusPoint) =
      -compactNumerator 2 1 u21HarishChandraParam
        (permAct (noncompactTransp (p := 2) (q := 1) 1 0) u21TorusPoint) by linear_combination -h1,
    weylDenom_mul_ellipticCharacter 2 1 _ hreg, chamberSign_u21Param, one_mul,
    u21_num_at_torus] at hmul
  have hsw_t : permAct (noncompactTransp (p := 2) (q := 1) 1 0) u21TorusPoint = fun j ↦ ((![2, 0,
    1] : Fin 3 → ℤ) j : ℝ) * (Real.pi / 2) := funext fun j ↦ congrArg (fun z : ℤ ↦ (z : ℝ) *
    (Real.pi / 2)) ((by decide : ∀ k : Fin 3, (![2, 1, 0] : Fin 3 → ℤ) ((noncompactTransp (p := 2)
    (q := 1) 1 0).symm k) = (![2, 0, 1] : Fin 3 → ℤ) k) j)
  rw [hsw_t, u21HarishChandraParam, u21_num_halfPi ![3, 2, 1] ![2, 0, 1] 1 0 0 1 0 2 0 0 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide), pow_zero, pow_one, Complex.I_sq]
    at hmul
  have hre := congrArg Complex.re hmul
  norm_num at hre
/-- One-parameter Cartan path $H(t) = (\pi, 0, -t)$ in $U(2, 1)$ approaching $H_1 = H_2 = 0$. -/
noncomputable def u21WallCurve (t : ℝ) : Fin 3 → ℝ := ![Real.pi, 0, -t]
theorem isRegularTorus_u21WallCurve (t : ℝ) (ht0 : 0 < t) (htpi : t < Real.pi / 2) : IsRegularTorus
    (u21WallCurve t) := by
  rw [isRegularTorus_iff_ne_zero, weylDenominator, Finset.prod_ne_zero_iff]
  intro jk hjk
  rw [rootFactor_ne_zero_iff]
  rw [(by decide : posRootPairs 3 = {(0, 1), (0, 2), (1, 2)})] at hjk
  rcases Finset.mem_insert.mp hjk with rfl | h1
  · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (show 0 < (Real.pi - 0) / 2 by linarith) (show
    (Real.pi - 0) / 2 < Real.pi by linarith))
  · rcases Finset.mem_insert.mp h1 with rfl | h2
    · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (show 0 < (Real.pi - -t) / 2 by linarith) (show
      (Real.pi - -t) / 2 < Real.pi by linarith))
    · rw [Finset.mem_singleton.mp h2]
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (show 0 < (0 - -t) / 2 by linarith) (show (0 -
        -t) / 2 < Real.pi by linarith))
theorem le_norm_char_u21WallCurve (t : ℝ) (ht0 : 0 < t) (htpi : t < Real.pi / 2) : 1 / (2 * t) ≤
    ‖ellipticCharacter 2 1 u21HarishChandraParam (u21WallCurve t)‖ := by
  have hnum_norm : 2 ≤ ‖compactNumerator 2 1 u21HarishChandraParam (u21WallCurve t)‖ := by
    rw [compactNumerator_eq_det_mul_det, Matrix.det_fin_two, Matrix.det_fin_one]
    dsimp only [expBlockMatrix, u21HarishChandraParam, intWeight, u21WallCurve]
    rw [show Fin.castAdd 1 (0 : Fin 2) = 0 from rfl, show Fin.castAdd 1 (1 : Fin 2) = 1 from rfl,
      show Fin.natAdd 2 (0 : Fin 1) = 2 from rfl]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one, one_mul]
    have e00 : Complex.exp (Complex.I * ↑(((3 : ℤ) : ℝ) * Real.pi)) = -1 := by
      simpa [mul_comm (3 : ℂ), mul_assoc, intParitySign, (by decide : ¬ Even (3 : ℤ))] using
        exp_I_mul_pi_int 3
    have e10 : Complex.exp (Complex.I * ↑(((2 : ℤ) : ℝ) * Real.pi)) = 1 := by
      simpa [mul_comm (2 : ℂ), mul_assoc, intParitySign, (by decide : Even (2 : ℤ))] using
        exp_I_mul_pi_int 2
    have enrm : ‖Complex.exp (Complex.I * ↑(((1 : ℤ) : ℝ) * -t))‖ = 1 := (mul_comm Complex.I _) ▸
      Complex.norm_exp_ofReal_mul_I _
    rw [e00, e10, norm_mul, enrm]
    norm_num
  have hden_pos : 0 < ‖weylDenominator (u21WallCurve t)‖ := norm_pos_iff.mpr
    ((isRegularTorus_iff_ne_zero _).mp (isRegularTorus_u21WallCurve t ht0 htpi))
  have hden_le : ‖weylDenominator (u21WallCurve t)‖ ≤ 4 * t := by
    have hp3 : posRootPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [weylDenominator, hp3, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, norm_mul, norm_mul]
    simp only [u21WallCurve, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [show (Real.pi : ℝ) - 0 = Real.pi by ring, show (Real.pi : ℝ) - -t = Real.pi + t by ring,
      show (0 : ℝ) - -t = t by ring]
    have nrf : ∀ θ : ℝ, ‖rootFactor θ‖ = 2 * |Real.sin (θ / 2)| := fun θ ↦ by
      rw [rootFactor_eq_two_mul_I_mul_sin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [nrf, nrf, nrf, Real.sin_pi_div_two, abs_one, mul_one]
    have h1 : |Real.sin ((Real.pi + t) / 2)| ≤ 1 := Real.abs_sin_le_one _
    have h3 : |Real.sin (t / 2)| ≤ t / 2 := (abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith))).trans_le (Real.sin_le (by linarith))
    linarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2), mul_le_mul (show 2 *
      |Real.sin ((Real.pi + t) / 2)| ≤ 2 by linarith) (show 2 * |Real.sin (t / 2)| ≤ t by linarith)
      (by positivity) (by positivity)]
  rw [ellipticCharacter, chamberSign_u21Param, one_mul, norm_div]
  calc
    1 / (2 * t) = 2 / (4 * t) := by ring
    _ ≤ 2 / ‖weylDenominator (u21WallCurve t)‖ :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    _ ≤ ‖compactNumerator 2 1 u21HarishChandraParam (u21WallCurve t)‖ /
        ‖weylDenominator (u21WallCurve t)‖ :=
      div_le_div_of_nonneg_right hnum_norm (le_of_lt hden_pos)
theorem tendsto_norm_char_u21WallCurve : Filter.Tendsto (fun t : ℝ ↦ ‖ellipticCharacter 2 1
    u21HarishChandraParam (u21WallCurve t)‖) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hδ_pos : 0 < min (Real.pi / 4) (1 / (2 * M)) := lt_min (div_pos Real.pi_pos (by norm_num))
    (div_pos zero_lt_one (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
  have htpi : t < Real.pi / 2 := by
    linarith [ht.2, min_le_left (Real.pi / 4) (1 / (2 * M)), Real.pi_pos]
  have hlow := le_norm_char_u21WallCurve t ht.1 htpi
  have h2 : t ≤ 1 / (2 * M) := (le_of_lt ht.2).trans (min_le_right _ _)
  have h4 : (2 : ℝ) * (1 / (2 * M)) = 1 / M := by field_simp
  have ht_le : 2 * t ≤ 1 / M := by linarith
  have hM_le : M ≤ 1 / (2 * t) := by
    simpa using one_div_le_one_div_of_le (mul_pos (by norm_num) ht.1) ht_le
  exact ((le_max_left B 1).trans hM_le).trans hlow
theorem u21_root_and_compact_ground : rootPairing (u31OppositeGrading.compactPosRoot 0)
    u22TorusPoint = -Real.pi / 2 ∧ gradingWeylDenominator u31OppositeGrading u22TorusPoint = -16
    ∧ gradingWeylDenominator u22OppositeGrading u22TorusPoint = -16
    ∧ intParitySign (halfSymSpaceDim 2 1 : ℤ) = 1 ∧ rootSign u21HarishChandraParam = 1 := by
  refine ⟨?_, (gradingWeylDenominator_u31Opp_eq u22TorusPoint).trans weylDenominator_u22_eval,
    (gradingWeylDenominator_u22Opp_eq u22TorusPoint).trans weylDenominator_u22_eval,
    by simp [intParitySign, halfSymSpaceDim], ?_⟩
  · simp only [u31OppositeGrading, u22TorusPoint, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, rootPairing_fin4]
    norm_num
    ring
  · have hc := chamberSign_u21Param
    unfold chamberSign halfSymSpaceDim at hc
    norm_num at hc
    exact_mod_cast hc
theorem u21_block_quotient_ground : (posRootPairs 3).card = 3 ∧ compactSign (1 : Equiv.Perm (Fin 2)
    × Equiv.Perm (Fin 1)) * torusExp (permAct (blockPerm (1 : Equiv.Perm (Fin 2) × Equiv.Perm (Fin
    1))) (intWeight ![3, 2, 1])) 0 = 1 ∧ (expBlockMatrix (fun a : Fin 2 ↦ u21HarishChandraParam
    (Fin.castAdd 1 a)) (fun b : Fin 2 ↦ u21TorusPoint (Fin.castAdd 1 b))).det = 1 + Complex.I ∧
    weylBlockDimRatio (fun a : Fin 2 ↦ u21HarishChandraParam (Fin.castAdd 1 a)) = 1 ∧
    compactWeylDenominator 2 1 (Fin.addCases ![Real.pi, 0] ![0]) * compactBlockQuotient 2 1
    u21HarishChandraParam (Fin.addCases ![Real.pi, 0] ![0]) = compactNumerator 2 1
    u21HarishChandraParam (Fin.addCases ![Real.pi, 0] ![0]) := by
  have hd := compactNumerator_eq_det_mul_det 2 1 u21HarishChandraParam u21TorusPoint
  have hd2 : (expBlockMatrix (fun c : Fin 1 ↦ u21HarishChandraParam (Fin.natAdd 2 c)) (fun d : Fin
    1 ↦ u21TorusPoint (Fin.natAdd 2 d))).det = 1 := by
    rw [Matrix.det_fin_one]
    simp [expBlockMatrix, u21TorusPoint]
  rw [u21_num_at_torus, hd2, mul_one] at hd
  have hp2 : posRootPairs 2 = {(0, 1)} := by decide
  have hc_ne : compactWeylDenominator 2 1 (Fin.addCases ![Real.pi, 0] ![0]) ≠ 0 := by
    rw [compactWeylDenominator]
    simp only [Fin.addCases_left, Fin.addCases_right]
    refine mul_ne_zero ?_ ((isRegularTorus_iff_ne_zero _).mp fun j k hjk ↦ by omega)
    rw [weylDenominator, hp2, Finset.prod_singleton, rootFactor_ne_zero_iff]
    simp [Real.sin_pi_div_two]
  refine ⟨by decide, by simp [compactSign], hd.symm, ?_,
    compactDenom_mul_blockQuotient 2 1 _ hc_ne⟩
  simp only [weylBlockDimRatio, hp2, Finset.prod_singleton, u21HarishChandraParam, intWeight,
    Fin.isValue]
  norm_num
theorem u21_wall_and_casimir_ground : (wallStabilizer 2 1 1 0).card = 1 ∧ wallStabilizerNumerator 2
    1 1 0 u21HarishChandraParam (u21WallCurve 0) - wallStabilizerNumerator 2 1 1 0 (permAct
    (noncompactTransp 1 0) u21HarishChandraParam) (u21WallCurve 0) = 0 ∧ wallCofactor 2 1 1 0
    (permAct (noncompactTransp 1 0) u21HarishChandraParam) u21TorusPoint = wallCofactor 2 1 1 0
    u21HarishChandraParam u21TorusPoint ∧ wallStabilizerCharacter 2 1 1 0 u21HarishChandraParam
    u21TorusPoint + wallStabilizerCharacter 2 1 1 0 (permAct (noncompactTransp 1 0)
    u21HarishChandraParam) u21TorusPoint = (chamberSign 2 1 u21HarishChandraParam *
    wallPoleQuotient 2 1 1 0 u21HarishChandraParam 1 u21TorusPoint) / weylDenominatorPunctured 2 1
    1 0 u21TorusPoint ∧ cartanCasimir (fun H' ↦ weylDenominator H' * ellipticCharacter 2 1
    u21HarishChandraParam H') u21TorusPoint = -(weightNormSq u21HarishChandraParam : ℂ) *
    (weylDenominator u21TorusPoint * ellipticCharacter 2 1 u21HarishChandraParam u21TorusPoint) :=
    by
  have hsp := weylDenominator_eq_mul_punctured 2 1 1 0 u21TorusPoint
  have hnz := mul_ne_zero_iff.mp (hsp ▸ (isRegularTorus_iff_ne_zero _).mp isRegularTorus_u21Point)
  exact ⟨by decide, wallStabNumerator_sub_swap_on_wall 2 1 1 0 _ (by simp [u21WallCurve]),
    wallCofactor_perm_noncompactTransp 2 1 1 0 _ _, wallStabilizerCharacter_add_swap_eq 2 1 1 0 _ 1
    (by norm_num [u21HarishChandraParam, intWeight]) hnz.1 hnz.2, cartanCasimir_weylDenom_mul_char
    2 1 u21HarishChandraParam ((isRegularTorus_iff_ne_zero _).mp isRegularTorus_u21Point)⟩
end RepresentationTheory.RealReductive.EllipticWeylCharacter
