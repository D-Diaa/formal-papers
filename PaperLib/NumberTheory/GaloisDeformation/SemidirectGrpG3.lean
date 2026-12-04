module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clozel-Harris-Taylor Polarized Group Scheme G_3 and Local Lie Balance

Concrete algebra, adjoint Lie representation, rank-3 parity rigidity, and polarized
conjugate-self-dual dictionary for $\mathcal{G}_3(R) = (\mathrm{GL}_3(R) \times R^\times)
\rtimes (\mathbb{Z}/2\mathbb{Z})$ following Clozel-Harris-Taylor (Section 2.1) and Thorne
(Section 3).

## References

* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1-181.
* J. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855-920.
-/

@[expose] public section
namespace NumberTheory.GaloisDeformation.SemidirectGrpG3
open Matrix
private theorem zmod2_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl
private theorem zmod2_add_self (s : ZMod 2) : s + s = 0 := by
  rcases zmod2_cases s with rfl | rfl
  all_goals rfl
private theorem zmod2_ne_zero_of_eq_one {s : ZMod 2} (hs : s = 1) : s ≠ 0 := by
  rw [hs]
  decide
private theorem gl3_val_mul_inv {R : Type*} [CommRing R] (g : GL (Fin 3) R) :
    g.val * (g⁻¹).val = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
private theorem gl3_inv_mul_val {R : Type*} [CommRing R] (g : GL (Fin 3) R) :
    (g⁻¹).val * g.val = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
private theorem eq_zero_of_eq_neg_charZero {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a = -a) : a = 0 := by
  have hsum : a + a = 0 := by
    nth_rw 1 [ha]
    exact neg_add_cancel a
  rw [← two_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
private theorem zmod2_pow_invol_add {M : Type*} [Monoid M] {u : M} (hu : u * u = 1)
    (a b : ZMod 2) :
    (if a + b = 0 then (1 : M) else u) =
      (if a = 0 then (1 : M) else u) * (if b = 0 then (1 : M) else u) := by
  rcases zmod2_cases a with rfl | rfl
  · rw [zero_add]
    exact (one_mul _).symm
  · rcases zmod2_cases b with rfl | rfl
    · rw [add_zero]
      exact (mul_one _).symm
    · have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
      simp only [h11, zmod2_ne_zero_of_eq_one rfl, ↓reduceIte, hu]
private theorem mul_mul_mul_comm_of_comm {M : Type*} [Monoid M] (a b c d : M)
    (h : b * c = c * b) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc
    (a * b) * (c * d) = a * (b * c) * d := by simp only [mul_assoc]
    _ = (a * c) * (b * d) := by
      rw [h]
      simp only [mul_assoc]
/-! ### Part I: The Disconnected Polarized Group $\mathcal{G}_3(R)$ -/
section ThetaInvolution
variable {R : Type*} [CommRing R]
/-- The $\mu$-twisted Cartan inverse-transpose map $(g, \mu) \mapsto \mu \cdot (g^{-1})^\top$. -/
def thetaGL3 (g : GL (Fin 3) R) (μ : Rˣ) : GL (Fin 3) R :=
  ⟨(μ : R) • ((g⁻¹).val)ᵀ, ((μ⁻¹ : Rˣ) : R) • (g.val)ᵀ,
    by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul,
        ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one],
    by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul,
        ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one]⟩
/-- Underlying matrix of `thetaGL3 g μ`. -/
@[scoped simp] theorem thetaGL3_val (g : GL (Fin 3) R) (μ : Rˣ) :
    (thetaGL3 g μ).val = (μ : R) • ((g⁻¹).val)ᵀ := rfl
/-- Underlying matrix of `(thetaGL3 g μ)⁻¹`. -/
@[scoped simp] theorem thetaGL3_inv_val (g : GL (Fin 3) R) (μ : Rˣ) :
    ((thetaGL3 g μ)⁻¹).val = ((μ⁻¹ : Rˣ) : R) • (g.val)ᵀ := rfl
/-- `thetaGL3` maps `(1, 1)` to `1`. -/
@[scoped simp] theorem thetaGL3_one : thetaGL3 (1 : GL (Fin 3) R) (1 : Rˣ) = 1 := by
  ext i j
  simp [thetaGL3]
/-- Applying `thetaGL3` twice with the same multiplier `μ` recovers `g`. -/
@[scoped simp] theorem thetaGL3_involutive (g : GL (Fin 3) R) (μ : Rˣ) :
    thetaGL3 (thetaGL3 g μ) μ = g := by
  apply Units.ext
  rw [thetaGL3_val, thetaGL3_inv_val, Matrix.transpose_smul, Matrix.transpose_transpose,
    smul_smul, Units.mul_inv, one_smul]
/-- `thetaGL3` is jointly multiplicative in `(g, μ)`. -/
theorem thetaGL3_mul (g₁ g₂ : GL (Fin 3) R) (μ₁ μ₂ : Rˣ) :
    thetaGL3 (g₁ * g₂) (μ₁ * μ₂) = thetaGL3 g₁ μ₁ * thetaGL3 g₂ μ₂ := by
  apply Units.ext
  rw [Units.val_mul, thetaGL3_val, thetaGL3_val, thetaGL3_val, _root_.mul_inv_rev,
    Units.val_mul, Units.val_mul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
/-- `thetaGL3` commutes with simultaneous inversion in `GL (Fin 3) R` and `Rˣ`. -/
theorem thetaGL3_inv (g : GL (Fin 3) R) (μ : Rˣ) :
    thetaGL3 g⁻¹ μ⁻¹ = (thetaGL3 g μ)⁻¹ := by
  apply mul_left_cancel (a := thetaGL3 g μ)
  rw [← thetaGL3_mul, mul_inv_cancel, mul_inv_cancel, thetaGL3_one, mul_inv_cancel]
/-- Outer involution $\theta(g, \mu) = (\mu (g^{-1})^\top, \mu)$ on `GL (Fin 3) R × Rˣ`. -/
def thetaG3 (u : GL (Fin 3) R × Rˣ) : GL (Fin 3) R × Rˣ := (thetaGL3 u.1 u.2, u.2)
/-- `thetaG3` has order `2`. -/
@[scoped simp] theorem thetaG3_involutive (u : GL (Fin 3) R × Rˣ) : thetaG3 (thetaG3 u) = u :=
  Prod.ext (thetaGL3_involutive u.1 u.2) rfl
/-- `thetaG3` fixes `(1, 1)`. -/
@[scoped simp] theorem thetaG3_one :
    thetaG3 (1 : GL (Fin 3) R × Rˣ) = 1 := Prod.ext thetaGL3_one rfl
/-- `thetaG3` is a group automorphism of `GL (Fin 3) R × Rˣ`. -/
theorem thetaG3_mul_and_inv (u₁ u₂ : GL (Fin 3) R × Rˣ) :
    thetaG3 (u₁ * u₂) = thetaG3 u₁ * thetaG3 u₂ ∧ thetaG3 u₁⁻¹ = (thetaG3 u₁)⁻¹ :=
  ⟨Prod.ext (thetaGL3_mul u₁.1 u₂.1 u₁.2 u₂.2) rfl, Prod.ext (thetaGL3_inv u₁.1 u₁.2) rfl⟩
/-- Action of $\mathbb{Z}/2\mathbb{Z}$ on $\mathrm{GL}_3(R) \times R^\times$ via `thetaG3`. -/
def zmod2ActG3 (s : ZMod 2) (u : GL (Fin 3) R × Rˣ) : GL (Fin 3) R × Rˣ :=
  if s = 0 then u else thetaG3 u
/-- The trivial coset `0 : ZMod 2` acts as the identity. -/
@[scoped simp] theorem zmod2ActG3_zero (u : GL (Fin 3) R × Rˣ) : zmod2ActG3 0 u = u := by
  simp [zmod2ActG3]
/-- The nontrivial coset `1 : ZMod 2` acts by `thetaG3`. -/
@[scoped simp] theorem zmod2ActG3_one_coset (u : GL (Fin 3) R × Rˣ) :
    zmod2ActG3 1 u = thetaG3 u := by simp [zmod2ActG3, zmod2_ne_zero_of_eq_one rfl]
/-- `zmod2ActG3` fixes `(1, 1)` and preserves the multiplier coordinate. -/
theorem zmod2ActG3_one_and_snd (s : ZMod 2) (u : GL (Fin 3) R × Rˣ) :
    zmod2ActG3 s (1 : GL (Fin 3) R × Rˣ) = 1 ∧ (zmod2ActG3 s u).2 = u.2 := by
  rcases zmod2_cases s with rfl | rfl
  · exact ⟨zmod2ActG3_zero 1, rfl⟩
  · exact ⟨by rw [zmod2ActG3_one_coset, thetaG3_one], rfl⟩
/-- `zmod2ActG3` is multiplicative in `u` and additive-to-compositional in `ZMod 2`. -/
theorem zmod2ActG3_mul_and_add (s₁ s₂ : ZMod 2) (u₁ u₂ : GL (Fin 3) R × Rˣ) :
    zmod2ActG3 s₁ (u₁ * u₂) = zmod2ActG3 s₁ u₁ * zmod2ActG3 s₁ u₂ ∧
      zmod2ActG3 (s₁ + s₂) u₁ = zmod2ActG3 s₁ (zmod2ActG3 s₂ u₁) ∧
      zmod2ActG3 s₁ u₁⁻¹ = (zmod2ActG3 s₁ u₁)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rcases zmod2_cases s₁ with rfl | rfl
    · simp
    · rw [zmod2ActG3_one_coset, zmod2ActG3_one_coset, zmod2ActG3_one_coset,
        (thetaG3_mul_and_inv u₁ u₂).1]
  · rcases zmod2_cases s₁ with rfl | rfl
    · rw [zero_add, zmod2ActG3_zero]
    · rcases zmod2_cases s₂ with rfl | rfl
      · rw [add_zero, zmod2ActG3_zero]
      · rw [zmod2_add_self, zmod2ActG3_zero, zmod2ActG3_one_coset, zmod2ActG3_one_coset,
          thetaG3_involutive]
  · rcases zmod2_cases s₁ with rfl | rfl
    · rfl
    · rw [zmod2ActG3_one_coset, zmod2ActG3_one_coset, (thetaG3_mul_and_inv u₁ 1).2]
end ThetaInvolution
/-- Identity element `((1, 1), 0)` of $\mathcal{G}_3(R)$. -/
def g3One (R : Type*) [CommRing R] : (GL (Fin 3) R × Rˣ) × ZMod 2 := ((1, 1), 0)
/-- Canonical outer involution coset element $\jmath = ((1, 1), 1) \in \mathcal{G}_3(R)$. -/
def g3J (R : Type*) [CommRing R] : (GL (Fin 3) R × Rˣ) × ZMod 2 := ((1, 1), 1)
/-- Sign character $\mathbb{Z}/2\mathbb{Z} \to R^\times$ mapping `0 ↦ 1` and `1 ↦ -1`. -/
def zmod2SignUnit (R : Type*) [CommRing R] (s : ZMod 2) : Rˣ := if s = 0 then 1 else -1
section SemidirectGroupOps
variable {R : Type*} [CommRing R]
/-- Inclusion $(g, \mu) \mapsto ((g, \mu), 0)$ of $\mathcal{G}_3^0(R)$ into $\mathcal{G}_3(R)$. -/
def g3Inl (g : GL (Fin 3) R) (μ : Rˣ) : (GL (Fin 3) R × Rˣ) × ZMod 2 := ((g, μ), 0)
/-- Multiplier-twisted coset element $\jmath_\varepsilon = ((1, \varepsilon), 1)$. -/
def g3JEps (ε : Rˣ) : (GL (Fin 3) R × Rˣ) × ZMod 2 := ((1, ε), 1)
/-- Semidirect product $(u_1, s_1) \star (u_2, s_2) = (u_1 (s_1 \cdot_\theta u_2), s_1 + s_2)$. -/
def g3Mul (x y : (GL (Fin 3) R × Rˣ) × ZMod 2) : (GL (Fin 3) R × Rˣ) × ZMod 2 :=
  (x.1 * zmod2ActG3 x.2 y.1, x.2 + y.2)
/-- Group inverse $(u, s)^{-1} = (s \cdot_\theta u^{-1}, s)$ on $\mathcal{G}_3(R)$. -/
def g3Inv (x : (GL (Fin 3) R × Rˣ) × ZMod 2) : (GL (Fin 3) R × Rˣ) × ZMod 2 :=
  (zmod2ActG3 x.2 x.1⁻¹, x.2)
/-- Conjugation $x \star y \star x^{-1}$ in $\mathcal{G}_3(R)$. -/
def g3Conj (x y : (GL (Fin 3) R × Rˣ) × ZMod 2) : (GL (Fin 3) R × Rˣ) × ZMod 2 :=
  g3Mul (g3Mul x y) (g3Inv x)
/-- Underlying $\mathrm{GL}_3(R)$ matrix coordinate of an element of $\mathcal{G}_3(R)$. -/
def g3Mat (x : (GL (Fin 3) R × Rˣ) × ZMod 2) : GL (Fin 3) R := x.1.1
/-- Connected-component projection $\pi_0 : \mathcal{G}_3(R) \to \mathbb{Z}/2\mathbb{Z}$. -/
def g3Pi0 (x : (GL (Fin 3) R × Rˣ) × ZMod 2) : ZMod 2 := x.2
/-- Membership predicate for the identity component $\mathcal{G}_3^0(R) = \ker \pi_0$. -/
def IsIdentityComponentG3 (x : (GL (Fin 3) R × Rˣ) × ZMod 2) : Prop := g3Pi0 x = 0
/-- Untwisted CHT multiplier character $\nu_0 : \mathcal{G}_3(R) \to R^\times$. -/
def g3Nu0 (x : (GL (Fin 3) R × Rˣ) × ZMod 2) : Rˣ := x.1.2
/-- Signed multiplier character $\nu_{\mathrm{sgn}}(g, \mu, s) = (-1)^s \mu$ in $R^\times$. -/
def g3NuSgn (x : (GL (Fin 3) R × Rˣ) × ZMod 2) : Rˣ := zmod2SignUnit R x.2 * x.1.2
/-- Left identity law for `g3One` under `g3Mul`. -/
@[scoped simp] theorem g3One_mul (x : (GL (Fin 3) R × Rˣ) × ZMod 2) : g3Mul (g3One R) x = x := by
  refine Prod.ext ?_ (zero_add x.2)
  change (1 : GL (Fin 3) R × Rˣ) * zmod2ActG3 0 x.1 = x.1
  rw [zmod2ActG3_zero, one_mul]
/-- Right identity law for `g3One` under `g3Mul`. -/
@[scoped simp] theorem g3Mul_one (x : (GL (Fin 3) R × Rˣ) × ZMod 2) : g3Mul x (g3One R) = x := by
  refine Prod.ext ?_ (add_zero x.2)
  change x.1 * zmod2ActG3 x.2 1 = x.1
  rw [(zmod2ActG3_one_and_snd x.2 1).1, mul_one]
/-- Full associativity of `g3Mul` on $\mathcal{G}_3(R)$. -/
theorem g3Mul_assoc (x y z : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    g3Mul (g3Mul x y) z = g3Mul x (g3Mul y z) := by
  refine Prod.ext ?_ (add_assoc x.2 y.2 z.2)
  change (x.1 * zmod2ActG3 x.2 y.1) * zmod2ActG3 (x.2 + y.2) z.1 =
    x.1 * zmod2ActG3 x.2 (y.1 * zmod2ActG3 y.2 z.1)
  rw [(zmod2ActG3_mul_and_add x.2 y.2 z.1 z.1).2.1,
    (zmod2ActG3_mul_and_add x.2 0 y.1 (zmod2ActG3 y.2 z.1)).1, mul_assoc]
/-- Right inverse law `x ⋆ x⁻¹ = 1` in $\mathcal{G}_3(R)$. -/
@[scoped simp] theorem g3Mul_inv_cancel (x : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    g3Mul x (g3Inv x) = g3One R := by
  refine Prod.ext ?_ (zmod2_add_self x.2)
  change x.1 * zmod2ActG3 x.2 (zmod2ActG3 x.2 x.1⁻¹) = (1, 1)
  rw [← (zmod2ActG3_mul_and_add x.2 x.2 x.1⁻¹ x.1⁻¹).2.1, zmod2_add_self, zmod2ActG3_zero,
    mul_inv_cancel]
  rfl
/-- Left inverse law `x⁻¹ ⋆ x = 1` in $\mathcal{G}_3(R)$. -/
@[scoped simp] theorem g3Inv_mul_cancel (x : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    g3Mul (g3Inv x) x = g3One R := by
  refine Prod.ext ?_ (zmod2_add_self x.2)
  change zmod2ActG3 x.2 x.1⁻¹ * zmod2ActG3 x.2 x.1 = (1, 1)
  rw [← (zmod2ActG3_mul_and_add x.2 0 x.1⁻¹ x.1).1, inv_mul_cancel,
    (zmod2ActG3_one_and_snd x.2 1).1]
  rfl
/-- Inversion `g3Inv` is involutive and reverses multiplication order on $\mathcal{G}_3(R)$. -/
theorem g3Inv_involutive_and_mul_rev (x y : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    g3Inv (g3Inv x) = x ∧ g3Inv (g3Mul x y) = g3Mul (g3Inv y) (g3Inv x) := by
  refine ⟨Prod.ext ?_ rfl, Prod.ext ?_ (add_comm x.2 y.2)⟩
  · change zmod2ActG3 x.2 (zmod2ActG3 x.2 x.1⁻¹)⁻¹ = x.1
    rw [← (zmod2ActG3_mul_and_add x.2 0 x.1⁻¹ x.1⁻¹).2.2,
      ← (zmod2ActG3_mul_and_add x.2 x.2 x.1⁻¹⁻¹ x.1⁻¹⁻¹).2.1, zmod2_add_self, zmod2ActG3_zero,
      inv_inv]
  · change zmod2ActG3 (x.2 + y.2) (x.1 * zmod2ActG3 x.2 y.1)⁻¹ =
      zmod2ActG3 y.2 y.1⁻¹ * zmod2ActG3 y.2 (zmod2ActG3 x.2 x.1⁻¹)
    rw [_root_.mul_inv_rev, add_comm,
      (zmod2ActG3_mul_and_add y.2 x.2 ((zmod2ActG3 x.2 y.1)⁻¹ * x.1⁻¹) 1).2.1,
      (zmod2ActG3_mul_and_add x.2 0 (zmod2ActG3 x.2 y.1)⁻¹ x.1⁻¹).1,
      ← (zmod2ActG3_mul_and_add x.2 0 y.1 y.1).2.2,
      ← (zmod2ActG3_mul_and_add x.2 x.2 y.1⁻¹ y.1⁻¹).2.1, zmod2_add_self, zmod2ActG3_zero]
    exact (zmod2ActG3_mul_and_add y.2 0 y.1⁻¹ (zmod2ActG3 x.2 x.1⁻¹)).1
/-- `g3Inl` embeds $\mathrm{GL}_3(R) \times R^\times$ as a subgroup of $\mathcal{G}_3(R)$. -/
theorem g3Inl_hom (g₁ g₂ : GL (Fin 3) R) (μ₁ μ₂ : Rˣ) :
    g3Inl (1 : GL (Fin 3) R) (1 : Rˣ) = g3One R ∧
      g3Mul (g3Inl g₁ μ₁) (g3Inl g₂ μ₂) = g3Inl (g₁ * g₂) (μ₁ * μ₂) ∧
      g3Inv (g3Inl g₁ μ₁) = g3Inl g₁⁻¹ μ₁⁻¹ :=
  ⟨rfl, Prod.ext (by simp [g3Inl, g3Mul]) (zero_add 0), Prod.ext (by simp [g3Inl, g3Inv]) rfl⟩
/-- Coset reflection relations for `g3J` and `g3JEps`. -/
theorem g3J_and_g3JEps_sq (ε : Rˣ) :
    g3Mul (g3J R) (g3J R) = g3One R ∧ g3Inv (g3J R) = g3J R ∧
      g3JEps (1 : Rˣ) = g3J R ∧ g3Mul (g3JEps ε) (g3JEps ε) = g3Inl (thetaGL3 1 ε) (ε * ε) := by
  refine ⟨Prod.ext ?_ (zmod2_add_self 1), Prod.ext ?_ rfl, rfl, Prod.ext ?_ (zmod2_add_self 1)⟩
  · change (1 : GL (Fin 3) R × Rˣ) * zmod2ActG3 1 1 = 1
    rw [(zmod2ActG3_one_and_snd 1 1).1, mul_one]
  · change zmod2ActG3 1 (1 : GL (Fin 3) R × Rˣ)⁻¹ = 1
    rw [inv_one, (zmod2ActG3_one_and_snd 1 1).1]
  · change (1, ε) * zmod2ActG3 1 (1, ε) = (thetaGL3 1 ε, ε * ε)
    rw [zmod2ActG3_one_coset]
    exact Prod.ext (one_mul (thetaGL3 1 ε)) rfl
/-- Coset conjugation applies `thetaGL3`, and `g3Conj x` is multiplicative on $\mathcal{G}_3(R)$. -/
theorem g3Conj_coset_and_mul (ε : Rˣ) (g : GL (Fin 3) R) (μ : Rˣ)
    (x y z : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    g3Conj (g3J R) (g3Inl g μ) = g3Inl (thetaGL3 g μ) μ ∧
      g3Conj (g3JEps ε) (g3Inl g μ) = g3Inl (thetaGL3 g μ) μ ∧
      g3Conj x (g3Mul y z) = g3Mul (g3Conj x y) (g3Conj x z) := by
  have hJeps : ∀ δ_u : Rˣ, g3Conj (g3JEps δ_u) (g3Inl g μ) = g3Inl (thetaGL3 g μ) μ := fun δ_u ↦ by
    rw [g3Conj]
    refine Prod.ext ?_ (by
      change ((1 : ZMod 2) + 0) + 1 = 0
      decide)
    change ((1, δ_u) * zmod2ActG3 1 (g, μ)) * zmod2ActG3 1 (zmod2ActG3 1 (1, δ_u)⁻¹) =
      (thetaGL3 g μ, μ)
    rw [← (zmod2ActG3_mul_and_add 1 1 (1, δ_u)⁻¹ 1).2.1, zmod2_add_self, zmod2ActG3_zero,
      zmod2ActG3_one_coset]
    refine Prod.ext (by simp [thetaG3]) ?_
    change (δ_u * μ) * δ_u⁻¹ = μ
    rw [mul_comm δ_u μ, mul_assoc, mul_inv_cancel, mul_one]
  have hJ1 : g3Conj (g3J R) (g3Inl g μ) = g3Inl (thetaGL3 g μ) μ := by
    rw [← (g3J_and_g3JEps_sq (R := R) 1).2.2.1]
    exact hJeps 1
  refine ⟨hJ1, hJeps ε, ?_⟩
  rw [g3Conj, g3Conj, g3Conj]
  calc
    g3Mul (g3Mul x (g3Mul y z)) (g3Inv x) =
        g3Mul (g3Mul (g3Mul x y) (g3One R)) (g3Mul z (g3Inv x)) := by
      rw [← g3Mul_assoc x y z, g3Mul_one, g3Mul_assoc]
    _ = g3Mul (g3Mul (g3Mul x y) (g3Inv x)) (g3Mul (g3Mul x z) (g3Inv x)) := by
      rw [← g3Inv_mul_cancel x]
      simp only [g3Mul_assoc]
/-- Matrix coordinate of `g3One`. -/
@[scoped simp] theorem g3Mat_g3One : g3Mat (g3One R) = 1 := rfl
/-- Matrix coordinate of `g3Inl g μ`. -/
@[scoped simp] theorem g3Mat_g3Inl (g : GL (Fin 3) R) (μ : Rˣ) : g3Mat (g3Inl g μ) = g := rfl
/-- When `x` lies in the identity component, `g3Mat` is multiplicative on `(x, y)`. -/
theorem g3Mat_mul_of_idComp {x : (GL (Fin 3) R × Rˣ) × ZMod 2} (hx : IsIdentityComponentG3 x)
    (y : (GL (Fin 3) R × Rˣ) × ZMod 2) : g3Mat (g3Mul x y) = g3Mat x * g3Mat y := by
  have hx0 : x.2 = 0 := hx
  change (x.1 * zmod2ActG3 x.2 y.1).1 = x.1.1 * y.1.1
  rw [hx0, zmod2ActG3_zero]
  rfl
/-- Component projection of `g3One`. -/
@[scoped simp] theorem g3Pi0_g3One : g3Pi0 (g3One R) = 0 := rfl
/-- `g3Pi0` is a group homomorphism onto $(\mathbb{Z}/2\mathbb{Z}, +)$. -/
@[scoped simp] theorem g3Pi0_g3Mul (x y : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    g3Pi0 (g3Mul x y) = g3Pi0 x + g3Pi0 y := rfl
/-- Component projection on `g3Inl`, `g3J`, `g3JEps`, and `g3Conj`. -/
theorem g3Pi0_coset_and_conj (g : GL (Fin 3) R) (μ ε : Rˣ)
    (x y : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    g3Pi0 (g3Inl g μ) = 0 ∧ g3Pi0 (g3J R) = 1 ∧ g3Pi0 (g3JEps ε) = 1 ∧
      g3Pi0 (g3Conj x y) = g3Pi0 y := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change (x.2 + y.2) + x.2 = y.2
  rw [add_comm x.2 y.2, add_assoc, zmod2_add_self, add_zero]
/-- `g3One R` and `g3Inl g μ` belong to $\mathcal{G}_3^0(R)$. -/
theorem isIdentityComponentG3_inl (g : GL (Fin 3) R) (μ : Rˣ) :
    IsIdentityComponentG3 (g3One R) ∧ IsIdentityComponentG3 (g3Inl g μ) :=
  ⟨by rw [IsIdentityComponentG3, g3Pi0_g3One],
    by rw [IsIdentityComponentG3, (g3Pi0_coset_and_conj g μ 1 (g3One R) (g3One R)).1]⟩
/-- $\mathcal{G}_3^0(R)$ is a normal subgroup of $\mathcal{G}_3(R)$. -/
theorem isIdentityComponentG3_normal_subgrp (z : (GL (Fin 3) R × Rˣ) × ZMod 2)
    {x y : (GL (Fin 3) R × Rˣ) × ZMod 2}
    (hx : IsIdentityComponentG3 x) (hy : IsIdentityComponentG3 y) :
    IsIdentityComponentG3 (g3Mul x y) ∧
      IsIdentityComponentG3 (g3Inv x) ∧ IsIdentityComponentG3 (g3Conj z x) :=
  ⟨by rw [IsIdentityComponentG3, g3Pi0_g3Mul, hx, hy, add_zero], hx,
    by rw [IsIdentityComponentG3, (g3Pi0_coset_and_conj 1 1 1 z x).2.2.2, hx]⟩
/-- Sign character `zmod2SignUnit` values and multiplicativity on `ZMod 2`. -/
theorem zmod2SignUnit_hom (s₁ s₂ : ZMod 2) :
    zmod2SignUnit R 0 = 1 ∧ zmod2SignUnit R 1 = -1 ∧
      zmod2SignUnit R (s₁ + s₂) = zmod2SignUnit R s₁ * zmod2SignUnit R s₂ := by
  have hz0 : zmod2SignUnit R 0 = 1 := by simp [zmod2SignUnit]
  have hz1 : zmod2SignUnit R 1 = -1 := by simp [zmod2SignUnit, zmod2_ne_zero_of_eq_one rfl]
  refine ⟨hz0, hz1, ?_⟩
  rcases zmod2_cases s₁ with rfl | rfl
  · rw [zero_add, hz0, one_mul]
  · rcases zmod2_cases s₂ with rfl | rfl
    · rw [add_zero, hz0, mul_one]
    · rw [zmod2_add_self, hz0, hz1, neg_mul_neg, one_mul]
/-- Multiplier `g3Nu0` on `g3One`. -/
@[scoped simp] theorem g3Nu0_g3One : g3Nu0 (g3One R) = 1 := rfl
/-- `g3Nu0` is a group homomorphism $\mathcal{G}_3(R) \to R^\times$. -/
@[scoped simp] theorem g3Nu0_g3Mul (x y : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    g3Nu0 (g3Mul x y) = g3Nu0 x * g3Nu0 y := by
  change x.1.2 * (zmod2ActG3 x.2 y.1).2 = x.1.2 * y.1.2
  rw [(zmod2ActG3_one_and_snd x.2 y.1).2]
/-- Signed multiplier `g3NuSgn` is a homomorphism matching `g3Nu0` on $\mathcal{G}_3^0(R)$. -/
theorem g3NuSgn_hom_and_coset (x y : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    g3NuSgn (g3One R) = 1 ∧ g3NuSgn (g3J R) = -1 ∧
      g3NuSgn (g3Mul x y) = g3NuSgn x * g3NuSgn y ∧
      (IsIdentityComponentG3 x → g3NuSgn x = g3Nu0 x) := by
  obtain ⟨hz0, hz1, hzadd⟩ := zmod2SignUnit_hom (R := R) x.2 y.2
  refine ⟨by rw [g3NuSgn, g3One, hz0, one_mul], by rw [g3NuSgn, g3J, hz1, mul_one], ?_, fun hx ↦ ?_⟩
  · change zmod2SignUnit R (x.2 + y.2) * (x.1.2 * (zmod2ActG3 x.2 y.1).2) =
      (zmod2SignUnit R x.2 * x.1.2) * (zmod2SignUnit R y.2 * y.1.2)
    rw [hzadd, (zmod2ActG3_one_and_snd x.2 y.1).2]
    simp only [mul_assoc, mul_left_comm (x.1.2)]
  · have hx0 : x.2 = 0 := hx
    rw [g3NuSgn, hx0, hz0, one_mul, g3Nu0]
end SemidirectGroupOps
/-! ### Part II: Adjoint Lie Representation $\mathrm{ad}\,\mathcal{G}_3$ & Parity Rigidity -/
section AdjointAction
variable {R : Type*} [CommRing R]
private theorem thetaGL3_conj_val (g : GL (Fin 3) R) (μ : Rˣ) (Y : Matrix (Fin 3) (Fin 3) R) :
    (thetaGL3 g μ).val * Y * ((thetaGL3 g μ)⁻¹).val = ((g⁻¹).val)ᵀ * Y * g.valᵀ := by
  rw [thetaGL3_val, thetaGL3_inv_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, Units.inv_mul, one_smul]
/-- Adjoint action of $\mathcal{G}_3(R)$ on $\mathfrak{gl}_3(R) = \mathrm{M}_3(R)$. -/
def adG3Act (x : (GL (Fin 3) R × Rˣ) × ZMod 2) (X : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  if x.2 = 0 then x.1.1.val * X * (x.1.1⁻¹).val else -(x.1.1.val * Xᵀ * (x.1.1⁻¹).val)
/-- Action identity law `1 · X = X` for `adG3Act`. -/
@[scoped simp] theorem adG3Act_g3One (X : Matrix (Fin 3) (Fin 3) R) :
    adG3Act (g3One R) X = X := by simp [adG3Act, g3One]
/-- On `g3Inl g μ`, `adG3Act` acts by matrix conjugation `g X g⁻¹`. -/
@[scoped simp] theorem adG3Act_g3Inl (g : GL (Fin 3) R) (μ : Rˣ) (X : Matrix (Fin 3) (Fin 3) R) :
    adG3Act (g3Inl g μ) X = g.val * X * (g⁻¹).val := by simp [adG3Act, g3Inl]
/-- The coset reflection `g3J` acts by negative transposition `X ↦ -Xᵀ`. -/
@[scoped simp] theorem adG3Act_g3J (X : Matrix (Fin 3) (Fin 3) R) : adG3Act (g3J R) X = -Xᵀ := by
  simp [adG3Act, g3J, zmod2_ne_zero_of_eq_one rfl]
/-- Formula for `adG3Act` on any element in the non-identity coset `g3Pi0 x = 1`. -/
theorem adG3Act_coset_one {x : (GL (Fin 3) R × Rˣ) × ZMod 2} (hx : g3Pi0 x = 1)
    (X : Matrix (Fin 3) (Fin 3) R) :
    adG3Act x X = -((g3Mat x).val * Xᵀ * ((g3Mat x)⁻¹).val) := by
  have hx0 : x.2 ≠ 0 := zmod2_ne_zero_of_eq_one hx
  simp [adG3Act, g3Mat, hx0]
/-- Composition law `(x ⋆ y) · X = x · (y · X)` for `adG3Act`. -/
theorem adG3Act_g3Mul (x y : (GL (Fin 3) R × Rˣ) × ZMod 2) (X : Matrix (Fin 3) (Fin 3) R) :
    adG3Act (g3Mul x y) X = adG3Act x (adG3Act y X) := by
  rcases x with ⟨⟨g₁, μ₁⟩, s₁⟩
  rcases y with ⟨⟨g₂, μ₂⟩, s₂⟩
  have h10 : (1 : ZMod 2) ≠ 0 := zmod2_ne_zero_of_eq_one rfl
  rcases zmod2_cases s₁ with rfl | rfl
  · rcases zmod2_cases s₂ with rfl | rfl
    · simp only [adG3Act, g3Mul, zmod2ActG3_zero, zero_add, ↓reduceIte]
      change (g₁ * g₂).val * X * ((g₁ * g₂)⁻¹).val = g₁.val * (g₂.val * X * (g₂⁻¹).val) * (g₁⁻¹).val
      rw [Units.val_mul, _root_.mul_inv_rev, Units.val_mul]
      simp only [Matrix.mul_assoc]
    · simp only [adG3Act, g3Mul, zmod2ActG3_zero, zero_add, h10, ↓reduceIte]
      change -((g₁ * g₂).val * Xᵀ * ((g₁ * g₂)⁻¹).val) =
        g₁.val * -(g₂.val * Xᵀ * (g₂⁻¹).val) * (g₁⁻¹).val
      rw [Units.val_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_neg, Matrix.neg_mul]
      simp only [Matrix.mul_assoc]
  · rcases zmod2_cases s₂ with rfl | rfl
    · simp only [adG3Act, g3Mul, zmod2ActG3_one_coset, add_zero, h10, ↓reduceIte]
      congr 1
      change (g₁ * thetaGL3 g₂ μ₂).val * Xᵀ * ((g₁ * thetaGL3 g₂ μ₂)⁻¹).val =
        g₁.val * (g₂.val * X * (g₂⁻¹).val)ᵀ * (g₁⁻¹).val
      rw [Units.val_mul, _root_.mul_inv_rev, Units.val_mul]
      have ha : g₁.val * (thetaGL3 g₂ μ₂).val * Xᵀ * (((thetaGL3 g₂ μ₂)⁻¹).val * (g₁⁻¹).val) =
          g₁.val * ((thetaGL3 g₂ μ₂).val * Xᵀ * ((thetaGL3 g₂ μ₂)⁻¹).val) * (g₁⁻¹).val := by
        simp only [Matrix.mul_assoc]
      rw [ha, thetaGL3_conj_val, Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    · simp only [adG3Act, g3Mul, zmod2ActG3_one_coset, zmod2_add_self, h10, ↓reduceIte]
      change (g₁ * thetaGL3 g₂ μ₂).val * X * ((g₁ * thetaGL3 g₂ μ₂)⁻¹).val =
        -(g₁.val * (-(g₂.val * Xᵀ * (g₂⁻¹).val))ᵀ * (g₁⁻¹).val)
      rw [Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
        Units.val_mul, _root_.mul_inv_rev, Units.val_mul]
      have ha : g₁.val * (thetaGL3 g₂ μ₂).val * X * (((thetaGL3 g₂ μ₂)⁻¹).val * (g₁⁻¹).val) =
          g₁.val * ((thetaGL3 g₂ μ₂).val * X * ((thetaGL3 g₂ μ₂)⁻¹).val) * (g₁⁻¹).val := by
        simp only [Matrix.mul_assoc]
      rw [ha, thetaGL3_conj_val, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
/-- `R`-linearity of `adG3Act x` in the matrix argument. -/
theorem adG3Act_linear (x : (GL (Fin 3) R × Rˣ) × ZMod 2) (r : R)
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    adG3Act x 0 = 0 ∧
      adG3Act x (X + Y) = adG3Act x X + adG3Act x Y ∧
      adG3Act x (r • X) = r • adG3Act x X := by
  rcases zmod2_cases x.2 with hx | hx
  · exact ⟨by simp [adG3Act, hx],
      by simp only [adG3Act, hx, ↓reduceIte, Matrix.mul_add, Matrix.add_mul],
      by simp [adG3Act, hx]⟩
  · have hx0 : x.2 ≠ 0 := zmod2_ne_zero_of_eq_one hx
    exact ⟨by simp [adG3Act, hx0],
      by simp only [adG3Act, hx0, ↓reduceIte, Matrix.transpose_add, Matrix.mul_add,
        Matrix.add_mul, neg_add],
      by simp [adG3Act, hx0]⟩
/-- Bundled $R$-linear endomorphism of $\mathrm{M}_3(R)$ attached to $x \in \mathcal{G}_3(R)$. -/
def adG3LinearMap (x : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    Matrix (Fin 3) (Fin 3) R →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun := adG3Act x
  map_add' X Y := (adG3Act_linear x 1 X Y).2.1
  map_smul' r X := (adG3Act_linear x r X 0).2.2
/-- `adG3LinearMap` respects `g3One` and `g3Mul`. -/
theorem adG3LinearMap_hom (x y : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    adG3LinearMap (g3One R) = LinearMap.id ∧
      adG3LinearMap (g3Mul x y) = (adG3LinearMap x).comp (adG3LinearMap y) := by
  refine ⟨?_, ?_⟩
  · ext X i j
    exact congrFun (congrFun (adG3Act_g3One X) i) j
  · ext X i j
    exact congrFun (congrFun (adG3Act_g3Mul x y X) i) j
/-- Trace invariance on $\mathcal{G}_3^0(R)$, anti-invariance on the outer coset, and signed law. -/
theorem trace_adG3Act_laws (x : (GL (Fin 3) R × Rˣ) × ZMod 2) (X : Matrix (Fin 3) (Fin 3) R) :
    (IsIdentityComponentG3 x → (adG3Act x X).trace = X.trace) ∧
      (g3Pi0 x = 1 → (adG3Act x X).trace = -X.trace) ∧
      (adG3Act x X).trace = (zmod2SignUnit R (g3Pi0 x) : R) * X.trace := by
  have hid_tr : IsIdentityComponentG3 x → (adG3Act x X).trace = X.trace := fun hx ↦ by
    have hx0 : x.2 = 0 := hx
    simp only [adG3Act, hx0, ↓reduceIte]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl3_inv_mul_val, Matrix.one_mul]
  have hcos_tr : g3Pi0 x = 1 → (adG3Act x X).trace = -X.trace := fun hx ↦ by
    rw [adG3Act_coset_one hx, Matrix.trace_neg]
    congr 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl3_inv_mul_val, Matrix.one_mul]
    exact Matrix.trace_transpose X
  refine ⟨hid_tr, hcos_tr, ?_⟩
  obtain ⟨hz0, hz1, _⟩ := zmod2SignUnit_hom (R := R) 0 0
  rcases zmod2_cases x.2 with hx | hx
  · rw [hid_tr hx, g3Pi0, hx, hz0, Units.val_one, one_mul]
  · rw [hcos_tr hx, g3Pi0, hx, hz1, Units.val_neg, Units.val_one, neg_one_mul]
end AdjointAction
/-- The trace-zero Lie subalgebra $\mathfrak{sl}_3(R) \subseteq \mathrm{M}_3(R)$. -/
def sl3Subspace (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {X | X.trace = 0}
  add_mem' {X Y} hX hY := by
    change (X + Y).trace = 0
    rw [Matrix.trace_add, hX, hY, add_zero]
  zero_mem' := Matrix.trace_zero (Fin 3) R
  smul_mem' c {X} hX := by
    change (c • X).trace = 0
    rw [Matrix.trace_smul, hX, smul_zero]
section LieBracketAndSkewDet
variable {R : Type*} [CommRing R]
/-- Membership in `sl3Subspace R` is equivalent to vanishing trace. -/
@[scoped simp] theorem mem_sl3Subspace_iff (X : Matrix (Fin 3) (Fin 3) R) :
    X ∈ sl3Subspace R ↔ X.trace = 0 := Iff.rfl
/-- Matrix commutator Lie bracket $[X, Y] = X Y - Y X$ on $\mathrm{M}_3(R)$. -/
def matLieBracket (X Y : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R := X * Y - Y * X
/-- Skew-symmetry, Jacobi identity, and $\mathcal{G}_3(R)$-stability of `sl3Subspace R`. -/
theorem matLieBracket_and_sl3_props (x : (GL (Fin 3) R × Rˣ) × ZMod 2)
    (X Y Z : Matrix (Fin 3) (Fin 3) R) :
    matLieBracket Y X = -matLieBracket X Y ∧
      matLieBracket X (matLieBracket Y Z) + matLieBracket Y (matLieBracket Z X) +
        matLieBracket Z (matLieBracket X Y) = 0 ∧
      matLieBracket X Y ∈ sl3Subspace R ∧
      (X ∈ sl3Subspace R → adG3Act x X ∈ sl3Subspace R) := by
  refine ⟨by rw [matLieBracket, matLieBracket, neg_sub], ?_, ?_, fun hX ↦ ?_⟩
  · simp only [matLieBracket, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  · rw [mem_sl3Subspace_iff, matLieBracket, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
  · rw [mem_sl3Subspace_iff] at hX ⊢
    rw [(trace_adG3Act_laws x X).2.2, hX, mul_zero]
private theorem gl3_conj_mul {g : GL (Fin 3) R} (A B : Matrix (Fin 3) (Fin 3) R) :
    g.val * A * (g⁻¹).val * (g.val * B * (g⁻¹).val) = g.val * (A * B) * (g⁻¹).val := by
  calc
    g.val * A * (g⁻¹).val * (g.val * B * (g⁻¹).val) =
        g.val * A * ((g⁻¹).val * g.val) * B * (g⁻¹).val := by simp only [Matrix.mul_assoc]
    _ = g.val * (A * B) * (g⁻¹).val := by
      rw [gl3_inv_mul_val, Matrix.mul_one, Matrix.mul_assoc g.val A B]
/-- Full Lie-bracket equivariance of `adG3Act` on $\mathfrak{gl}_3(R)$. -/
theorem adG3Act_matLieBracket (x : (GL (Fin 3) R × Rˣ) × ZMod 2)
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    adG3Act x (matLieBracket X Y) = matLieBracket (adG3Act x X) (adG3Act x Y) := by
  rcases x with ⟨⟨g, μ⟩, s⟩
  rcases zmod2_cases s with rfl | rfl
  · simp only [adG3Act, ↓reduceIte, matLieBracket]
    rw [Matrix.mul_sub, Matrix.sub_mul, gl3_conj_mul, gl3_conj_mul]
  · simp only [adG3Act, zmod2_ne_zero_of_eq_one rfl, ↓reduceIte, matLieBracket]
    rw [neg_mul_neg, neg_mul_neg, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.mul_sub, Matrix.sub_mul, neg_sub, gl3_conj_mul, gl3_conj_mul]
/-- Every $3 \times 3$ skew-symmetric matrix over `R` satisfies `2 * A.det = 0`. -/
theorem two_mul_det_eq_zero_of_skewSym3 {A : Matrix (Fin 3) (Fin 3) R} (hA : Aᵀ = -A) :
    (2 : R) * A.det = 0 := by
  have h2 : (-A).det = -A.det := by
    rw [Matrix.det_neg, Fintype.card_fin]
    ring
  calc
    (2 : R) * A.det = Aᵀ.det + A.det := by rw [two_mul, Matrix.det_transpose]
    _ = -A.det + A.det := by rw [hA, h2]
    _ = 0 := neg_add_cancel A.det
end LieBracketAndSkewDet
section ParityRigidity
variable {K : Type*} [Field K]
/-- Over `[Field K]` with `(2 : K) ≠ 0`, every $3 \times 3$ skew-symmetric matrix is singular. -/
theorem det_eq_zero_of_skewSym3_two_ne_zero (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin 3) (Fin 3) K} (hA : Aᵀ = -A) : A.det = 0 :=
  (mul_eq_zero.mp (two_mul_det_eq_zero_of_skewSym3 hA)).resolve_left h2
/-- Over `[CharZero K]`, every $3 \times 3$ skew-symmetric matrix has determinant `0`. -/
theorem det_eq_zero_of_skewSym3 [CharZero K] {A : Matrix (Fin 3) (Fin 3) K} (hA : Aᵀ = -A) :
    A.det = 0 := det_eq_zero_of_skewSym3_two_ne_zero two_ne_zero hA
/-- **Rank-3 alternating impossibility** (`(2 : K) ≠ 0`): no `J ∈ GL_3(K)` is skew-symmetric. -/
theorem gl3_transpose_ne_neg_two_ne_zero (h2 : (2 : K) ≠ 0) (J : GL (Fin 3) K) :
    J.valᵀ ≠ -J.val := by
  intro hJ
  have hmul : J.val.det * (J⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, gl3_val_mul_inv, Matrix.det_one]
  rw [det_eq_zero_of_skewSym3_two_ne_zero h2 hJ, zero_mul] at hmul
  exact zero_ne_one hmul
/-- **Rank-3 alternating impossibility** (`[CharZero K]`): no `J ∈ GL_3(K)` satisfies `Jᵀ = -J`. -/
theorem gl3_transpose_ne_neg [CharZero K] (J : GL (Fin 3) K) :
    J.valᵀ ≠ -J.val ∧ thetaGL3 J (-1) ≠ J⁻¹ := by
  refine ⟨gl3_transpose_ne_neg_two_ne_zero two_ne_zero J, fun hth ↦ ?_⟩
  have hval := congrArg Units.val hth
  rw [thetaGL3_val, Units.val_neg, Units.val_one, neg_one_smul] at hval
  have htr := congrArg Matrix.transpose hval
  rw [Matrix.transpose_neg, Matrix.transpose_transpose] at htr
  exact gl3_transpose_ne_neg_two_ne_zero two_ne_zero J⁻¹ htr.symm
/-- **Rank-3 $\varepsilon$-symmetric parity rigidity**: `Jᵀ = ε • J` with `ε ^ 2 = 1` forces `ε
= 1` and `Jᵀ = J` whenever `(2 : K) ≠ 0`. -/
theorem gl3_eps_symm_forces_pos_one (h2 : (2 : K) ≠ 0) (J : GL (Fin 3) K) {ε : K}
    (hε : ε ^ 2 = 1) (hJ : J.valᵀ = ε • J.val) : ε = 1 ∧ J.valᵀ = J.val := by
  have hfac : (ε - 1) * (ε + 1) = 0 := by
    calc
      (ε - 1) * (ε + 1) = ε ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hε
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · have hε1 : ε = 1 := sub_eq_zero.mp hpos
    exact ⟨hε1, by rw [hJ, hε1, one_smul]⟩
  · rw [eq_neg_of_add_eq_zero_left hneg, neg_one_smul] at hJ
    exact False.elim (gl3_transpose_ne_neg_two_ne_zero h2 J hJ)
end ParityRigidity
/-- Subspace $\mathfrak{k}^+ = \mathfrak{so}_3(K) = \{X \in \mathrm{M}_3(K) \mid X^\top = -X\}$. -/
def skewSym3Subspace (K : Type*) [Field K] : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | Xᵀ = -X}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ = -(X + Y)
    rw [Matrix.transpose_add, hX, hY, neg_add]
  zero_mem' := by
    change (0 : Matrix (Fin 3) (Fin 3) K)ᵀ = -0
    rw [Matrix.transpose_zero, neg_zero]
  smul_mem' c {X} hX := by
    change (c • X)ᵀ = -(c • X)
    rw [Matrix.transpose_smul, hX, smul_neg]
/-- Subspace $\mathfrak{p}^- = \{X \in \mathrm{M}_3(K) \mid X^\top = X\}$. -/
def sym3Subspace (K : Type*) [Field K] : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | Xᵀ = X}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ = X + Y
    rw [Matrix.transpose_add, hX, hY]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c {X} hX := by
    change (c • X)ᵀ = c • X
    rw [Matrix.transpose_smul, hX]
/-- Coordinate isomorphism $\mathfrak{so}_3(K) \simeq_K K^3$ via $(X_{0,1}, X_{0,2}, X_{1,2})$. -/
def skewSym3CoordEquiv (K : Type*) [Field K] [CharZero K] :
    skewSym3Subspace K ≃ₗ[K] (Fin 3 → K) where
  toFun X := ![X.1 0 1, X.1 0 2, X.1 1 2]
  invFun v :=
    ⟨Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => v 0 | 0, 2 => v 1 | 1, 0 => -v 0
      | 1, 2 => v 2 | 2, 0 => -v 1 | 2, 1 => -v 2 | _, _ => 0,
      by
        change (Matrix.of _ : Matrix (Fin 3) (Fin 3) K)ᵀ = -Matrix.of _
        ext i j
        fin_cases i
        · fin_cases j
          all_goals simp
        · fin_cases j
          all_goals simp
        · fin_cases j
          all_goals simp⟩
  map_add' _ _ := by
    ext k
    fin_cases k
    all_goals simp
  map_smul' _ _ := by
    ext k
    fin_cases k
    all_goals simp
  left_inv X := by
    apply Subtype.ext
    have entry : ∀ i j : Fin 3, X.1 j i = -X.1 i j := fun i j ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun X.2 i) j
    have diag0 : ∀ i : Fin 3, X.1 i i = 0 := fun i ↦ (mul_eq_zero.mp (by
      rw [two_mul]
      nth_rw 1 [entry i i]
      exact neg_add_cancel _)).resolve_left two_ne_zero
    have h10 : X.1 1 0 = -X.1 0 1 := entry 0 1
    have h20 : X.1 2 0 = -X.1 0 2 := entry 0 2
    have h21 : X.1 2 1 = -X.1 1 2 := entry 1 2
    ext i j
    fin_cases i
    · fin_cases j
      all_goals simp [diag0]
    · fin_cases j
      all_goals simp [diag0, h10]
    · fin_cases j
      all_goals simp [diag0, h20, h21]
  right_inv _ := by
    ext k
    fin_cases k
    all_goals simp
/-- Coordinate isomorphism $\mathfrak{p}^- \simeq_K K^6$ extracting diagonal and upper entries. -/
def sym3CoordEquiv (K : Type*) [Field K] : sym3Subspace K ≃ₗ[K] (Fin 6 → K) where
  toFun X := ![X.1 0 0, X.1 1 1, X.1 2 2, X.1 0 1, X.1 0 2, X.1 1 2]
  invFun v :=
    ⟨Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => v 0 | 1, 1 => v 1 | 2, 2 => v 2
      | 0, 1 => v 3 | 1, 0 => v 3 | 0, 2 => v 4
      | 2, 0 => v 4 | 1, 2 => v 5 | 2, 1 => v 5,
      by
        change (Matrix.of _ : Matrix (Fin 3) (Fin 3) K)ᵀ = Matrix.of _
        ext i j
        fin_cases i
        · fin_cases j
          all_goals simp
        · fin_cases j
          all_goals simp
        · fin_cases j
          all_goals simp⟩
  map_add' _ _ := by
    ext k
    fin_cases k
    all_goals simp
  map_smul' _ _ := by
    ext k
    fin_cases k
    all_goals simp
  left_inv X := by
    apply Subtype.ext
    have hs : ∀ i j : Fin 3, X.1 j i = X.1 i j := fun i j ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun X.2 i) j
    have h10 : X.1 1 0 = X.1 0 1 := hs 0 1
    have h20 : X.1 2 0 = X.1 0 2 := hs 0 2
    have h21 : X.1 2 1 = X.1 1 2 := hs 1 2
    ext i j
    fin_cases i
    · fin_cases j
      all_goals simp
    · fin_cases j
      all_goals simp [h10]
    · fin_cases j
      all_goals simp [h20, h21]
  right_inv _ := by
    ext k
    fin_cases k
    all_goals simp
/-- Fixed-point Lie subspace $H^0(\langle x \rangle, \mathrm{ad}\,\mathcal{G}_3) = \{X \in
\mathrm{M}_3(K) \mid x \cdot X = X\}$. -/
def adFixedSubspace (K : Type*) [Field K] (x : (GL (Fin 3) K × Kˣ) × ZMod 2) :
    Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | adG3Act x X = X}
  add_mem' {X Y} hX hY := by
    change adG3Act x (X + Y) = X + Y
    rw [(adG3Act_linear x 1 X Y).2.1, hX, hY]
  zero_mem' := (adG3Act_linear x 1 0 0).1
  smul_mem' c {X} hX := by
    change adG3Act x (c • X) = c • X
    rw [(adG3Act_linear x c X 0).2.2, hX]
section LieDecompositionThms
variable {K : Type*} [Field K]
/-- Membership in `skewSym3Subspace K`. -/
@[scoped simp] theorem mem_skewSym3Subspace_iff (X : Matrix (Fin 3) (Fin 3) K) :
    X ∈ skewSym3Subspace K ↔ Xᵀ = -X := Iff.rfl
/-- Membership in `sym3Subspace K`. -/
@[scoped simp] theorem mem_sym3Subspace_iff (X : Matrix (Fin 3) (Fin 3) K) :
    X ∈ sym3Subspace K ↔ Xᵀ = X := Iff.rfl
/-- Lie-subalgebra closure of `skewSym3Subspace K`, trace vanishing, and `1 ∈ sym3Subspace K`. -/
theorem skewSym3_and_sym3_subalgebra_props [CharZero K]
    {X Y : Matrix (Fin 3) (Fin 3) K}
    (hX : X ∈ skewSym3Subspace K) (hY : Y ∈ skewSym3Subspace K) :
    matLieBracket X Y ∈ skewSym3Subspace K ∧
      X ∈ sl3Subspace K ∧ (1 : Matrix (Fin 3) (Fin 3) K) ∈ sym3Subspace K := by
  refine ⟨?_, ?_, Matrix.transpose_one⟩
  · rw [mem_skewSym3Subspace_iff] at hX hY ⊢
    rw [matLieBracket, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      hX, hY, neg_mul_neg, neg_mul_neg, neg_sub]
  · rw [mem_sl3Subspace_iff]
    exact eq_zero_of_eq_neg_charZero (by
      calc
        X.trace = Xᵀ.trace := (Matrix.trace_transpose X).symm
        _ = -X.trace := by rw [hX, Matrix.trace_neg])
/-- Coordinate evaluations and dimensions `3` and `6` of `skewSym3Subspace` and `sym3Subspace`. -/
theorem finrank_skewSym3_and_sym3 [CharZero K] (X : skewSym3Subspace K) (Y : sym3Subspace K) :
    skewSym3CoordEquiv K X 0 = X.1 0 1 ∧ sym3CoordEquiv K Y 0 = Y.1 0 0 ∧
      Module.finrank K (skewSym3Subspace K) = 3 ∧ Module.finrank K (sym3Subspace K) = 6 :=
  ⟨rfl, rfl, by rw [(skewSym3CoordEquiv K).finrank_eq, Module.finrank_fin_fun],
    by rw [(sym3CoordEquiv K).finrank_eq, Module.finrank_fin_fun]⟩
/-- Direct-sum Cartan decomposition $\mathrm{M}_3(K) = \mathfrak{k}^+ \oplus \mathfrak{p}^-$. -/
theorem isCompl_skewSym3_sym3 [CharZero K] :
    IsCompl (skewSym3Subspace K) (sym3Subspace K) := by
  refine IsCompl.mk (Submodule.disjoint_def.mpr fun Z hz1 hz2 ↦ ?_)
    (Submodule.codisjoint_iff_exists_add_eq.mpr fun Z ↦ ?_)
  · ext i j
    exact eq_zero_of_eq_neg_charZero (congrFun (congrFun (hz2.symm.trans hz1) i) j)
  · refine ⟨(2 : K)⁻¹ • (Z - Zᵀ), (2 : K)⁻¹ • (Z + Zᵀ), ?_, ?_, ?_⟩
    · rw [mem_skewSym3Subspace_iff, Matrix.transpose_smul, Matrix.transpose_sub,
        Matrix.transpose_transpose, ← smul_neg, neg_sub]
    · rw [mem_sym3Subspace_iff, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_transpose, add_comm]
    · rw [← smul_add, sub_add_add_cancel, ← two_smul K Z, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
/-- Left multiplication `Y ↦ J · Y` identifies `skewSym3Subspace K` with `adFixedSubspace K ((J,
μ), 1)` whenever $J \in \mathrm{GL}_3(K)$ satisfies $J^\top = J$. -/
def skewSym3EquivAdFixedSymmCoset {J : GL (Fin 3) K} (hJ : J.valᵀ = J.val) (μ : Kˣ) :
    skewSym3Subspace K ≃ₗ[K] adFixedSubspace K ((J, μ), 1) where
  toFun Y :=
    ⟨J.val * Y.1, by
      change adG3Act ((J, μ), 1) (J.val * Y.1) = J.val * Y.1
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [adG3Act, h10, ↓reduceIte]
      rw [Matrix.transpose_mul, Y.2, hJ, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      calc
        J.val * (Y.1 * J.val) * (J⁻¹).val = J.val * Y.1 * (J.val * (J⁻¹).val) := by
          simp only [Matrix.mul_assoc]
        _ = J.val * Y.1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]⟩
  invFun X :=
    ⟨(J⁻¹).val * X.1, by
      rw [mem_skewSym3Subspace_iff]
      have hX : -(J.val * X.1ᵀ * (J⁻¹).val) = X.1 := X.2
      have hJJ : J.val * (J⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hJiJ : (J⁻¹).val * J.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hJiT : ((J⁻¹).val)ᵀ = (J⁻¹).val := by
        calc
          ((J⁻¹).val)ᵀ = (((J⁻¹).val)ᵀ * J.valᵀ) * (J⁻¹).val := by
            rw [hJ, Matrix.mul_assoc, hJJ, Matrix.mul_one]
          _ = (J⁻¹).val := by rw [← Matrix.transpose_mul, hJJ, Matrix.transpose_one, Matrix.one_mul]
      calc
        ((J⁻¹).val * X.1)ᵀ = ((J⁻¹).val * J.val) * X.1ᵀ * (J⁻¹).val := by
          rw [Matrix.transpose_mul, hJiT, hJiJ, Matrix.one_mul]
        _ = (J⁻¹).val * (J.val * X.1ᵀ * (J⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = -((J⁻¹).val * X.1) := by rw [neg_eq_iff_eq_neg.mp hX, Matrix.mul_neg]⟩
  map_add' Y₁ Y₂ := Subtype.ext (Matrix.mul_add J.val Y₁.1 Y₂.1)
  map_smul' c Y := Subtype.ext (Matrix.mul_smul J.val c Y.1)
  left_inv Y := Subtype.ext (by
    change (J⁻¹).val * (J.val * Y.1) = Y.1
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul])
  right_inv X := Subtype.ext (by
    change J.val * ((J⁻¹).val * X.1) = X.1
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul])
/-- Evaluation of `skewSym3EquivAdFixedSymmCoset` as left multiplication by `J`. -/
@[scoped simp] theorem skewSym3EquivAdFixedSymmCoset_apply {J : GL (Fin 3) K}
    (hJ : J.valᵀ = J.val) (μ : Kˣ) (Y : skewSym3Subspace K) :
    ((skewSym3EquivAdFixedSymmCoset hJ μ Y : adFixedSubspace K ((J, μ), 1)) :
      Matrix (Fin 3) (Fin 3) K) = J.val * Y.1 := rfl
/-- **CHT Lemma 2.1.3 local Lie fixed-point balance**: for symmetric $J \in \mathrm{GL}_3(K)$
and $\mu \in K^\times$ over `[CharZero K]`, `adFixedSubspace K ((J, μ), 1)` has dimension `3`
and codimension `6` inside $\mathrm{M}_3(K)$. -/
theorem finrank_adFixedSubspace_symm_coset [CharZero K] {J : GL (Fin 3) K} (hJ : J.valᵀ = J.val)
    (μ : Kˣ) :
    adFixedSubspace K (g3J K) = skewSym3Subspace K ∧
      Module.finrank K (adFixedSubspace K ((J, μ), 1)) = 3 ∧
      Module.finrank K (Matrix (Fin 3) (Fin 3) K) -
        Module.finrank K (adFixedSubspace K ((J, μ), 1)) = 6 := by
  have hg3J : adFixedSubspace K (g3J K) = skewSym3Subspace K := by
    ext X
    change adG3Act (g3J K) X = X ↔ Xᵀ = -X
    rw [adG3Act_g3J, neg_eq_iff_eq_neg]
  have hfix : Module.finrank K (adFixedSubspace K ((J, μ), 1)) = 3 := by
    rw [← (skewSym3EquivAdFixedSymmCoset hJ μ).finrank_eq]
    exact (finrank_skewSym3_and_sym3 (K := K) 0 0).2.2.1
  refine ⟨hg3J, hfix, ?_⟩
  have htot : Module.finrank K (Matrix (Fin 3) (Fin 3) K) = 9 := by
    rw [Module.finrank_matrix, Module.finrank_self]
    norm_num
  rw [htot, hfix]
end LieDecompositionThms
/-! ### Part III: CHT Lemma 2.1.1 Polarized Representation Bijection -/
section PolarizedBijection
variable {G : Type*} [Group G] {R : Type*} [CommRing R]
/-- Multiplicative-to-additive homomorphism condition $\delta : G \to \mathbb{Z}/2\mathbb{Z}$. -/
def IsQuadHomZMod2 (δ : G → ZMod 2) : Prop :=
  δ 1 = 0 ∧ ∀ x y : G, δ (x * y) = δ x + δ y
/-- Coset, inversion, conjugation, and square identities for `IsQuadHomZMod2`. -/
theorem isQuadHomZMod2_props {δ : G → ZMod 2} (hδ : IsQuadHomZMod2 δ) (g : G) :
    δ g⁻¹ = δ g ∧ δ (g * g) = 0 ∧
      (∀ {h : G}, δ h = 0 → δ (g * h * g⁻¹) = 0) ∧
      (∀ {c₀ : G}, δ c₀ = 1 → δ g = 1 → δ (g * c₀⁻¹) = 0) := by
  have hinv : ∀ x : G, δ x⁻¹ = δ x := fun x ↦ by
    have h1 : δ x + δ x⁻¹ = 0 := by rw [← hδ.2, mul_inv_cancel, hδ.1]
    rcases zmod2_cases (δ x) with hx | hx
    · rw [hx, zero_add] at h1
      rw [hx, h1]
    · rw [hx] at h1 ⊢
      rcases zmod2_cases (δ x⁻¹) with hi | hi
      · rw [hi, add_zero] at h1
        exact False.elim (zmod2_ne_zero_of_eq_one rfl h1)
      · exact hi
  refine ⟨hinv g, by rw [hδ.2, zmod2_add_self], fun {h} hh ↦ ?_, fun {c₀} hc₀ hg ↦ ?_⟩
  · rw [hδ.2, hδ.2, hinv g, hh, add_zero, zmod2_add_self]
  · rw [hδ.2, hinv c₀, hg, hc₀, zmod2_add_self]
/-- A Clozel-Harris-Taylor $\mathcal{G}_3$-parameter for $\delta : G \to \mathbb{Z}/2\mathbb{Z}$. -/
def IsG3Parameter (δ : G → ZMod 2) (r : G → (GL (Fin 3) R × Rˣ) × ZMod 2) : Prop :=
  r 1 = g3One R ∧ (∀ x y : G, r (x * y) = g3Mul (r x) (r y)) ∧ ∀ x : G, g3Pi0 (r x) = δ x
/-- Inversion compatibility and identity-component kernel characterization for `IsG3Parameter`. -/
theorem isG3Parameter_inv_and_ker {δ : G → ZMod 2} {r : G → (GL (Fin 3) R × Rˣ) × ZMod 2}
    (hr : IsG3Parameter δ r) (x : G) :
    r x⁻¹ = g3Inv (r x) ∧ (IsIdentityComponentG3 (r x) ↔ δ x = 0) := by
  refine ⟨?_, by rw [IsIdentityComponentG3, hr.2.2 x]⟩
  calc
    r x⁻¹ = g3Mul (r x⁻¹) (g3Mul (r x) (g3Inv (r x))) := by rw [g3Mul_inv_cancel, g3Mul_one]
    _ = g3Mul (r (x⁻¹ * x)) (g3Inv (r x)) := by rw [← g3Mul_assoc, ← hr.2.1]
    _ = g3Inv (r x) := by rw [inv_mul_cancel, hr.1, g3One_mul]
/-- Extracted matrix map $x \mapsto \mathrm{g3Mat}(r(x))$ of a parameter $r$. -/
def g3ParamMat (r : G → (GL (Fin 3) R × Rˣ) × ZMod 2) (x : G) : GL (Fin 3) R := g3Mat (r x)
/-- Extracted global multiplier character $\mu_r : G \to R^\times$ of a parameter $r$. -/
def g3ParamMult (r : G → (GL (Fin 3) R × Rˣ) × ZMod 2) (x : G) : Rˣ := g3Nu0 (r x)
/-- Extracted polarization matrix $A = \mathrm{g3Mat}(r(c_0)) \in \mathrm{GL}_3(R)$ at $c_0$. -/
def g3ParamPol (c₀ : G) (r : G → (GL (Fin 3) R × Rˣ) × ZMod 2) : GL (Fin 3) R := g3Mat (r c₀)
/-- Polarized conjugate-self-dual rank-3 representation predicate (CHT Lemma 2.1.1). -/
def IsPolarizedConjSelfDual3 (δ : G → ZMod 2) (c₀ : G) (ρ : G → GL (Fin 3) R)
    (μ : G → Rˣ) (A : GL (Fin 3) R) : Prop :=
  (∀ x y : G, μ (x * y) = μ x * μ y) ∧
    (∀ h₁ h₂ : G, δ h₁ = 0 → δ h₂ = 0 → ρ (h₁ * h₂) = ρ h₁ * ρ h₂) ∧
    (∀ h : G, δ h = 0 → ρ (c₀ * h * c₀⁻¹) = A * thetaGL3 (ρ h) (μ h) * A⁻¹) ∧
    ρ (c₀ * c₀) = A * thetaGL3 A (μ c₀)
private theorem pol_units_one {δ : G → ZMod 2} (hδ : IsQuadHomZMod2 δ) {c₀ : G}
    {ρ : G → GL (Fin 3) R} {μ : G → Rˣ} {A : GL (Fin 3) R}
    (hp : IsPolarizedConjSelfDual3 δ c₀ ρ μ A) : ρ 1 = 1 ∧ μ 1 = 1 := by
  have hρ : ρ (1 * 1) = ρ 1 * ρ 1 := hp.2.1 1 1 hδ.1 hδ.1
  have hμ : μ (1 * 1) = μ 1 * μ 1 := hp.1 1 1
  rw [one_mul] at hρ hμ
  exact ⟨mul_left_cancel (hρ.symm.trans (mul_one (ρ 1)).symm),
    mul_left_cancel (hμ.symm.trans (mul_one (μ 1)).symm)⟩
/-- Conjugate-self-duality and polarization transpose relation extracted from $r$. -/
theorem g3Param_csd_and_pol_transpose {δ : G → ZMod 2} {r : G → (GL (Fin 3) R × Rˣ) × ZMod 2}
    (hr : IsG3Parameter δ r) {c₀ h : G} (hc₀ : δ c₀ = 1) (hh : δ h = 0) :
    g3ParamMat r (c₀ * h * c₀⁻¹) =
        g3ParamPol c₀ r * thetaGL3 (g3ParamMat r h) (g3ParamMult r h) * (g3ParamPol c₀ r)⁻¹ ∧
      g3ParamMat r (c₀ * c₀) = g3ParamPol c₀ r * thetaGL3 (g3ParamPol c₀ r) (g3ParamMult r c₀) ∧
      (g3ParamPol c₀ r).valᵀ =
        (g3ParamMult r c₀ : R) • (((g3ParamMat r (c₀ * c₀))⁻¹).val * (g3ParamPol c₀ r).val) := by
  have hrc₀_pi : (r c₀).2 = 1 := (hr.2.2 c₀).trans hc₀
  have hrh_pi : (r h).2 = 0 := (hr.2.2 h).trans hh
  have hcsd : g3ParamMat r (c₀ * h * c₀⁻¹) =
      g3ParamPol c₀ r * thetaGL3 (g3ParamMat r h) (g3ParamMult r h) * (g3ParamPol c₀ r)⁻¹ := by
    have hconj : r (c₀ * h * c₀⁻¹) = g3Conj (r c₀) (r h) := by
      rw [hr.2.1, hr.2.1, (isG3Parameter_inv_and_ker hr c₀).1, g3Conj]
    change (r (c₀ * h * c₀⁻¹)).1.1 = (r c₀).1.1 * thetaGL3 (r h).1.1 (r h).1.2 * ((r c₀).1.1)⁻¹
    rw [hconj]
    rcases hr_c : r c₀ with ⟨⟨A, μ₀⟩, sc⟩
    rcases hr_h : r h with ⟨⟨B, μh⟩, sh⟩
    rw [hr_c] at hrc₀_pi
    rw [hr_h] at hrh_pi
    subst hrc₀_pi
    subst hrh_pi
    change (((A, μ₀) * zmod2ActG3 1 (B, μh)) * zmod2ActG3 (1 + 0) (zmod2ActG3 1 (A, μ₀)⁻¹)).1 =
      A * thetaGL3 B μh * A⁻¹
    rw [add_zero, ← (zmod2ActG3_mul_and_add 1 1 (A, μ₀)⁻¹ 1).2.1, zmod2_add_self, zmod2ActG3_zero,
      zmod2ActG3_one_coset]
    rfl
  have hsq : g3ParamMat r (c₀ * c₀) =
      g3ParamPol c₀ r * thetaGL3 (g3ParamPol c₀ r) (g3ParamMult r c₀) := by
    change (r (c₀ * c₀)).1.1 = (r c₀).1.1 * thetaGL3 (r c₀).1.1 (r c₀).1.2
    rw [hr.2.1]
    rcases hr_c : r c₀ with ⟨⟨A, μ₀⟩, sc⟩
    rw [hr_c] at hrc₀_pi
    subst hrc₀_pi
    change ((A, μ₀) * zmod2ActG3 1 (A, μ₀)).1 = A * thetaGL3 A μ₀
    rw [zmod2ActG3_one_coset]
    rfl
  refine ⟨hcsd, hsq, ?_⟩
  rw [hsq, _root_.mul_inv_rev, Units.val_mul, thetaGL3_inv_val, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc, gl3_inv_mul_val, Matrix.mul_one, smul_smul, Units.mul_inv, one_smul]
/-- When $c_0^2 = 1$ over `[Field K] [CharZero K]`, every $\mathcal{G}_3$-parameter forces
$\mu(c_0) = 1$ and $A^\top = A$. -/
theorem g3Param_involution_forces_symm {K : Type*} [Field K] [CharZero K]
    {δ : G → ZMod 2} {r : G → (GL (Fin 3) K × Kˣ) × ZMod 2} (hr : IsG3Parameter δ r)
    {c₀ : G} (hc₀ : δ c₀ = 1) (hinv : c₀ * c₀ = 1) :
    g3ParamMult r c₀ = 1 ∧ (g3ParamPol c₀ r).valᵀ = (g3ParamPol c₀ r).val := by
  have hd1 : δ 1 = 0 := by rw [← hr.2.2 1, hr.1, g3Pi0_g3One]
  obtain ⟨_, _, hAT⟩ := g3Param_csd_and_pol_transpose hr hc₀ hd1
  have hmat1 : g3ParamMat r (c₀ * c₀) = 1 := by rw [hinv, g3ParamMat, hr.1, g3Mat_g3One]
  rw [hmat1, inv_one, Units.val_one, Matrix.one_mul] at hAT
  have hμsq : ((g3ParamMult r c₀ : Kˣ) : K) ^ 2 = 1 := by
    have hmul : g3ParamMult r c₀ * g3ParamMult r c₀ = 1 := by
      calc
        g3ParamMult r c₀ * g3ParamMult r c₀ = g3Nu0 (r (c₀ * c₀)) := by
          rw [hr.2.1, g3Nu0_g3Mul]
          rfl
        _ = 1 := by rw [hinv, hr.1, g3Nu0_g3One]
    rw [sq, ← Units.val_mul, hmul, Units.val_one]
  obtain ⟨hε1, hsym⟩ := gl3_eps_symm_forces_pos_one two_ne_zero (g3ParamPol c₀ r) hμsq hAT
  exact ⟨Units.ext hε1, hsym⟩
/-- **CHT Lemma 2.1.1 (forward direction)**: every $\mathcal{G}_3$-parameter $r$ induces a
polarized conjugate-self-dual triple `(g3ParamMat r, g3ParamMult r, g3ParamPol c₀ r)`. -/
theorem isPolarizedConjSelfDual3_of_isG3Parameter {δ : G → ZMod 2}
    {r : G → (GL (Fin 3) R × Rˣ) × ZMod 2} (hr : IsG3Parameter δ r) {c₀ : G} (hc₀ : δ c₀ = 1) :
    IsPolarizedConjSelfDual3 δ c₀ (g3ParamMat r) (g3ParamMult r) (g3ParamPol c₀ r) := by
  have hd1 : δ 1 = 0 := by rw [← hr.2.2 1, hr.1, g3Pi0_g3One]
  refine ⟨fun x y ↦ ?_, fun h₁ h₂ hh₁ _ ↦ ?_,
    fun h hh ↦ (g3Param_csd_and_pol_transpose hr hc₀ hh).1,
    (g3Param_csd_and_pol_transpose hr hc₀ hd1).2.1⟩
  · rw [g3ParamMult, hr.2.1, g3Nu0_g3Mul]
    rfl
  · have hid₁ : IsIdentityComponentG3 (r h₁) := (isG3Parameter_inv_and_ker hr h₁).2.mpr hh₁
    rw [g3ParamMat, hr.2.1, g3Mat_mul_of_idComp hid₁]
    rfl
/-- Reconstruction of $r : G \to \mathcal{G}_3(R)$ from polarized data $(\rho, \mu, A)$. -/
def reconstructG3Param (δ : G → ZMod 2) (c₀ : G) (ρ : G → GL (Fin 3) R)
    (μ : G → Rˣ) (A : GL (Fin 3) R) (x : G) : (GL (Fin 3) R × Rˣ) × ZMod 2 :=
  if δ x = 0 then ((ρ x, μ x), 0) else ((ρ (x * c₀⁻¹) * A, μ x), 1)
/-- **CHT Lemma 2.1.1 (reverse direction)**: `reconstructG3Param δ c₀ ρ μ A` satisfies
`IsG3Parameter δ` whenever $(\rho, \mu, A)$ satisfies `IsPolarizedConjSelfDual3`. -/
theorem isG3Parameter_reconstructG3Param {δ : G → ZMod 2} (hδ : IsQuadHomZMod2 δ)
    {c₀ : G} (hc₀ : δ c₀ = 1) {ρ : G → GL (Fin 3) R} {μ : G → Rˣ} {A : GL (Fin 3) R}
    (hp : IsPolarizedConjSelfDual3 δ c₀ ρ μ A) :
    IsG3Parameter δ (reconstructG3Param δ c₀ ρ μ A) := by
  obtain ⟨hρ1, hμ1⟩ := pol_units_one hδ hp
  refine ⟨by simp [reconstructG3Param, hδ.1, hρ1, hμ1, g3One], fun x y ↦ ?_, fun x ↦ ?_⟩
  · have hδxy : δ (x * y) = δ x + δ y := hδ.2 x y
    rcases zmod2_cases (δ x) with hx | hx
    · rcases zmod2_cases (δ y) with hy | hy
      · have hxy0 : δ (x * y) = 0 := by rw [hδxy, hx, hy, add_zero]
        simp only [reconstructG3Param, hx, hy, hxy0, ↓reduceIte, g3Mul, zmod2ActG3_zero, add_zero]
        rw [hp.2.1 x y hx hy, hp.1 x y]
        rfl
      · have hy0 : δ y ≠ 0 := zmod2_ne_zero_of_eq_one hy
        have hxy1 : δ (x * y) ≠ 0 := zmod2_ne_zero_of_eq_one (by rw [hδxy, hx, hy, zero_add])
        have hyc : δ (y * c₀⁻¹) = 0 := (isQuadHomZMod2_props hδ y).2.2.2 hc₀ hy
        simp only [reconstructG3Param, hx, hy0, hxy1, ↓reduceIte, g3Mul, zmod2ActG3_zero, zero_add]
        rw [mul_assoc x y c₀⁻¹, hp.2.1 x (y * c₀⁻¹) hx hyc, mul_assoc, hp.1 x y]
        rfl
    · have hx0 : δ x ≠ 0 := zmod2_ne_zero_of_eq_one hx
      have hxc : δ (x * c₀⁻¹) = 0 := (isQuadHomZMod2_props hδ x).2.2.2 hc₀ hx
      rcases zmod2_cases (δ y) with hy | hy
      · have hxy1 : δ (x * y) ≠ 0 := zmod2_ne_zero_of_eq_one (by rw [hδxy, hx, hy, add_zero])
        have hcy : δ (c₀ * y * c₀⁻¹) = 0 := (isQuadHomZMod2_props hδ c₀).2.2.1 hy
        simp only [reconstructG3Param, hx0, hy, hxy1, ↓reduceIte, g3Mul, zmod2ActG3_one_coset,
          add_zero]
        refine Prod.ext (Prod.ext ?_ (hp.1 x y)) rfl
        change ρ (x * y * c₀⁻¹) * A = (ρ (x * c₀⁻¹) * A) * thetaGL3 (ρ y) (μ y)
        have hgrp : x * y * c₀⁻¹ = (x * c₀⁻¹) * (c₀ * y * c₀⁻¹) := by group
        rw [hgrp, hp.2.1 (x * c₀⁻¹) (c₀ * y * c₀⁻¹) hxc hcy, hp.2.2.1 y hy]
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      · have hy0 : δ y ≠ 0 := zmod2_ne_zero_of_eq_one hy
        have hxy0 : δ (x * y) = 0 := by rw [hδxy, hx, hy, zmod2_add_self]
        have hyc : δ (y * c₀⁻¹) = 0 := (isQuadHomZMod2_props hδ y).2.2.2 hc₀ hy
        have hcy : δ (c₀ * (y * c₀⁻¹) * c₀⁻¹) = 0 := (isQuadHomZMod2_props hδ c₀).2.2.1 hyc
        have hc2 : δ (c₀ * c₀) = 0 := (isQuadHomZMod2_props hδ c₀).2.1
        have hxc_cy : δ ((x * c₀⁻¹) * (c₀ * (y * c₀⁻¹) * c₀⁻¹)) = 0 := by
          rw [hδ.2, hxc, hcy, add_zero]
        simp only [reconstructG3Param, hx0, hy0, hxy0, ↓reduceIte, g3Mul, zmod2ActG3_one_coset]
        refine Prod.ext (Prod.ext ?_ (hp.1 x y)) (zmod2_add_self 1).symm
        change ρ (x * y) = (ρ (x * c₀⁻¹) * A) * thetaGL3 (ρ (y * c₀⁻¹) * A) (μ y)
        have hgrp : x * y = ((x * c₀⁻¹) * (c₀ * (y * c₀⁻¹) * c₀⁻¹)) * (c₀ * c₀) := by group
        have hμy : μ y = μ (y * c₀⁻¹) * μ c₀ := by
          conv_lhs => rw [show y = (y * c₀⁻¹) * c₀ by group]
          exact hp.1 (y * c₀⁻¹) c₀
        rw [hgrp, hp.2.1 _ (c₀ * c₀) hxc_cy hc2, hp.2.1 (x * c₀⁻¹) _ hxc hcy,
          hp.2.2.1 (y * c₀⁻¹) hyc, hp.2.2.2, hμy, thetaGL3_mul]
        simp only [mul_assoc, inv_mul_cancel_left]
  · rcases zmod2_cases (δ x) with hx | hx
    · simp [reconstructG3Param, g3Pi0, hx]
    · simp [reconstructG3Param, g3Pi0, hx]
/-- **CHT Lemma 2.1.1 round-trip bijection**: reconstructing from extracted polarized data
recovers $r$ pointwise, and extracting from `reconstructG3Param` recovers $(\rho|_{\ker\delta},
\mu, A)$. -/
theorem g3Param_polarized_bijection {δ : G → ZMod 2} (hδ : IsQuadHomZMod2 δ) {c₀ : G}
    (hc₀ : δ c₀ = 1) {r : G → (GL (Fin 3) R × Rˣ) × ZMod 2} (hr : IsG3Parameter δ r)
    {ρ : G → GL (Fin 3) R} {μ : G → Rˣ} {A : GL (Fin 3) R}
    (hp : IsPolarizedConjSelfDual3 δ c₀ ρ μ A) :
    (∀ x : G, reconstructG3Param δ c₀ (g3ParamMat r) (g3ParamMult r) (g3ParamPol c₀ r) x = r x) ∧
      (∀ h : G, δ h = 0 → g3ParamMat (reconstructG3Param δ c₀ ρ μ A) h = ρ h) ∧
      (∀ x : G, g3ParamMult (reconstructG3Param δ c₀ ρ μ A) x = μ x) ∧
      g3ParamPol c₀ (reconstructG3Param δ c₀ ρ μ A) = A := by
  refine ⟨fun x ↦ ?_, fun h hh ↦ ?_, fun x ↦ ?_, ?_⟩
  · rcases zmod2_cases (δ x) with hx | hx
    · have hpi : (r x).2 = 0 := (hr.2.2 x).trans hx
      simp only [reconstructG3Param, hx, ↓reduceIte, g3ParamMat, g3ParamMult, g3Mat, g3Nu0]
      exact Prod.ext rfl hpi.symm
    · have hx0 : δ x ≠ 0 := zmod2_ne_zero_of_eq_one hx
      have hxc : δ (x * c₀⁻¹) = 0 := (isQuadHomZMod2_props hδ x).2.2.2 hc₀ hx
      have hid : IsIdentityComponentG3 (r (x * c₀⁻¹)) :=
        (isG3Parameter_inv_and_ker hr (x * c₀⁻¹)).2.mpr hxc
      have hpi : (r x).2 = 1 := (hr.2.2 x).trans hx
      have hmat : g3Mat (r x) = g3Mat (r (x * c₀⁻¹)) * g3Mat (r c₀) := by
        conv_lhs => rw [show x = (x * c₀⁻¹) * c₀ by group]
        rw [hr.2.1, g3Mat_mul_of_idComp hid]
      simp only [reconstructG3Param, hx0, ↓reduceIte, g3ParamMat, g3ParamMult, g3ParamPol]
      rw [← hmat]
      exact Prod.ext rfl hpi.symm
  · simp [g3ParamMat, reconstructG3Param, hh, g3Mat]
  · by_cases hx : δ x = 0
    · simp [g3ParamMult, reconstructG3Param, hx, g3Nu0]
    · simp [g3ParamMult, reconstructG3Param, hx, g3Nu0]
  · simp [g3ParamPol, reconstructG3Param, zmod2_ne_zero_of_eq_one hc₀, g3Mat, mul_inv_cancel,
      (pol_units_one hδ hp).1]
/-- Split-place unpolarized projection $\mathcal{G}_3(R) \to \mathrm{GL}_3(R)$, $((g, \mu), s)
\mapsto g$. -/
def splitPlaceProj (x : (GL (Fin 3) R × Rˣ) × ZMod 2) : GL (Fin 3) R := g3Mat x
/-- Restricted split-place map $x \mapsto \mathrm{splitPlaceProj}(r(x))$ attached to $r$. -/
def splitPlaceRep (r : G → (GL (Fin 3) R × Rˣ) × ZMod 2) (x : G) : GL (Fin 3) R :=
  splitPlaceProj (r x)
/-- `splitPlaceProj` recovers `g` on `g3Inl g μ`. -/
@[scoped simp] theorem splitPlaceProj_g3Inl (g : GL (Fin 3) R) (μ : Rˣ) :
    splitPlaceProj (g3Inl g μ) = g := rfl
/-- **CHT Lemma 2.1.2 split-place restriction**: on $\ker\delta$, `splitPlaceRep r` is a
$\mathrm{GL}_3(R)$-homomorphism whose conjugation action equals `adG3Act (r h)`. -/
theorem splitPlaceRep_hom_and_adjoint {δ : G → ZMod 2} {r : G → (GL (Fin 3) R × Rˣ) × ZMod 2}
    (hr : IsG3Parameter δ r) :
    splitPlaceRep r 1 = 1 ∧
      (∀ h₁ h₂ : G, δ h₁ = 0 → δ h₂ = 0 →
        splitPlaceRep r (h₁ * h₂) = splitPlaceRep r h₁ * splitPlaceRep r h₂) ∧
      (∀ h : G, δ h = 0 → ∀ X : Matrix (Fin 3) (Fin 3) R,
        adG3Act (r h) X = (splitPlaceRep r h).val * X * ((splitPlaceRep r h)⁻¹).val) := by
  refine ⟨?_, fun h₁ h₂ hh₁ _ ↦ ?_, fun h hh X ↦ ?_⟩
  · rw [splitPlaceRep, splitPlaceProj, hr.1, g3Mat_g3One]
  · have hid₁ : IsIdentityComponentG3 (r h₁) := (isG3Parameter_inv_and_ker hr h₁).2.mpr hh₁
    rw [splitPlaceRep, hr.2.1, splitPlaceProj, g3Mat_mul_of_idComp hid₁]
    rfl
  · have hpi0 : (r h).2 = 0 := (isG3Parameter_inv_and_ker hr h).2.mpr hh
    simp [adG3Act, hpi0, splitPlaceRep, splitPlaceProj, g3Mat]
end PolarizedBijection
/-! ### Part IV: Closed Ground Realizations & Sharpness Counterexamples -/
/-- Ground split orthogonal anti-diagonal polarization in $\mathrm{GL}_3(\mathbb{Q})$. -/
noncomputable def ratOrthogonalJ3 : GL (Fin 3) ℚ :=
  let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦ if i.val + j.val = 2 then 1 else 0
  have hM : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i
    · fin_cases j
      all_goals simp [M]
    · fin_cases j
      all_goals simp [M]
    · fin_cases j
      all_goals simp [M]
  ⟨M, M, hM, hM⟩
/-- `ratOrthogonalJ3` is symmetric, involutive, and has determinant `-1`. -/
theorem ratOrthogonalJ3_eval :
    ratOrthogonalJ3.valᵀ = ratOrthogonalJ3.val ∧
      ratOrthogonalJ3 * ratOrthogonalJ3 = 1 ∧ ratOrthogonalJ3.val.det = -1 := by
  refine ⟨?_, Units.ext (gl3_val_mul_inv _), ?_⟩
  · ext i j
    simp only [ratOrthogonalJ3, Matrix.transpose_apply, Matrix.of_apply, Nat.add_comm]
  · rw [Matrix.det_fin_three]
    simp only [ratOrthogonalJ3, Matrix.of_apply]
    norm_num
/-- Closed ground diagonal symmetric polarization $\mathrm{diag}(1, 2, 3) \in
\mathrm{GL}_3(\mathbb{Q})$. -/
noncomputable def ratDiagPolarJ3 : GL (Fin 3) ℚ :=
  ⟨Matrix.diagonal fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 3,
    Matrix.diagonal fun i ↦ if i = 0 then 1 else if i = 1 then 1 / 2 else 1 / 3,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
      fin_cases i
      all_goals norm_num,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
      fin_cases i
      all_goals norm_num⟩
/-- `ratDiagPolarJ3` is symmetric with determinant `6`, trace `6`, and non-identity Cartan image. -/
theorem ratDiagPolarJ3_eval :
    ratDiagPolarJ3.valᵀ = ratDiagPolarJ3.val ∧ ratDiagPolarJ3.val.det = 6 ∧
      ratDiagPolarJ3.val.trace = 6 ∧ thetaGL3 ratDiagPolarJ3 1 ≠ ratDiagPolarJ3 := by
  refine ⟨Matrix.diagonal_transpose _, ?_, ?_, fun hEq ↦ ?_⟩
  · dsimp [ratDiagPolarJ3]
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  · dsimp [ratDiagPolarJ3]
    rw [Matrix.trace_diagonal, Fin.sum_univ_three]
    norm_num
  · have hval := congrArg Units.val hEq
    rw [thetaGL3_val, Units.val_one, one_smul] at hval
    have h11 := congrFun (congrFun hval 1) 1
    dsimp [ratDiagPolarJ3] at h11
    norm_num [Matrix.diagonal] at h11
/-- Ground rank-2 skew-symmetric matrix $E_{0,1} - E_{1,0} \in \mathrm{M}_3(\mathbb{Q})$. -/
def ratSkewRankTwo3 : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
/-- `ratSkewRankTwo3` is nonzero and belongs to `skewSym3Subspace ℚ`. -/
theorem ratSkewRankTwo3_mem_skewSym3 :
    ratSkewRankTwo3 ∈ skewSym3Subspace ℚ ∧ ratSkewRankTwo3 ≠ 0 := by
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [mem_skewSym3Subspace_iff]
    ext i j
    fin_cases i
    · fin_cases j
      all_goals simp [ratSkewRankTwo3]
    · fin_cases j
      all_goals simp [ratSkewRankTwo3]
    · fin_cases j
      all_goals simp [ratSkewRankTwo3]
  · have h01 := congrFun (congrFun h0 0) 1
    simp [ratSkewRankTwo3] at h01
/-- Closed ground split-component element in $\mathcal{G}_3(\mathbb{Z}/5\mathbb{Z})$. -/
def zmod5SplitG3Elem : (GL (Fin 3) (ZMod 5) × (ZMod 5)ˣ) × ZMod 2 :=
  g3Inl ⟨Matrix.diagonal ![2, 3, 4], Matrix.diagonal ![3, 2, 4], by decide, by decide⟩
    ⟨2, 3, by decide, by decide⟩
/-- `zmod5SplitG3Elem` lies in $\mathcal{G}_3^0(\mathbb{Z}/5\mathbb{Z})$ with multiplier `2` and
split-place trace `4`. -/
theorem zmod5SplitG3Elem_eval :
    IsIdentityComponentG3 zmod5SplitG3Elem ∧
      (g3Nu0 zmod5SplitG3Elem : ZMod 5) = 2 ∧
      g3Mul zmod5SplitG3Elem (g3Inv zmod5SplitG3Elem) = g3One (ZMod 5) ∧
      (splitPlaceProj zmod5SplitG3Elem).val.trace = 4 :=
  ⟨(isIdentityComponentG3_inl _ _).2, rfl, g3Mul_inv_cancel zmod5SplitG3Elem, by decide⟩
/-- Closed ground outer-coset element in $\mathcal{G}_3(\mathbb{Z}/7\mathbb{Z})$. -/
def zmod7CosetG3Elem : (GL (Fin 3) (ZMod 7) × (ZMod 7)ˣ) × ZMod 2 :=
  ((⟨Matrix.diagonal ![2, 4, 1], Matrix.diagonal ![4, 2, 1], by decide, by decide⟩,
    ⟨3, 5, by decide, by decide⟩), 1)
/-- `zmod7CosetG3Elem` projects to coset `1 : ZMod 2`. -/
@[scoped simp] theorem zmod7CosetG3Elem_pi0 : g3Pi0 zmod7CosetG3Elem = 1 := rfl
/-- Evaluation of coset non-membership, signed multiplier, and trace flip on `zmod7CosetG3Elem`. -/
theorem zmod7CosetG3Elem_eval :
    ¬IsIdentityComponentG3 zmod7CosetG3Elem ∧
      (g3NuSgn zmod7CosetG3Elem : ZMod 7) = 4 ∧
      (adG3Act zmod7CosetG3Elem 1).trace = 4 := by
  refine ⟨fun hid ↦ zmod2_ne_zero_of_eq_one rfl hid, ?_, ?_⟩
  · change ((zmod2SignUnit (ZMod 7) 1 * ⟨3, 5, _, _⟩ : (ZMod 7)ˣ) : ZMod 7) = 4
    rw [(zmod2SignUnit_hom (R := ZMod 7) 0 0).2.1, Units.val_mul, Units.val_neg, Units.val_one]
    decide
  · rw [(trace_adG3Act_laws zmod7CosetG3Elem 1).2.1 zmod7CosetG3Elem_pi0, Matrix.trace_one,
      Fintype.card_fin]
    decide
/-- Quadratic character $\delta : V_4 \to \mathbb{Z}/2\mathbb{Z}$ on the Klein four-group. -/
def kleinFourDelta (x : Multiplicative (ZMod 2 × ZMod 2)) : ZMod 2 := (Multiplicative.toAdd x).2
/-- Chosen coset generator $c_0 = (0, 1) \in V_4$ with `kleinFourDelta kleinFourC0 = 1`. -/
def kleinFourC0 : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
/-- Palindromic diagonal involution $\mathrm{diag}(-1, 1, -1) \in \mathrm{GL}_3(\mathbb{Q})$. -/
noncomputable def kleinFourSignDiag3 : GL (Fin 3) ℚ :=
  let d : Fin 3 → ℚ := fun i ↦ if i = 1 then 1 else -1
  have hd : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    fin_cases i
    all_goals norm_num [d]
  ⟨Matrix.diagonal d, Matrix.diagonal d, hd, hd⟩
/-- Closed ground $\mathcal{G}_3(\mathbb{Q})$-parameter on the Klein four-group $V_4$. -/
noncomputable def kleinFourG3Rep (x : Multiplicative (ZMod 2 × ZMod 2)) :
    (GL (Fin 3) ℚ × ℚˣ) × ZMod 2 :=
  let p := Multiplicative.toAdd x
  (((if p.1 = 0 then 1 else kleinFourSignDiag3) *
      (if p.2 = 0 then 1 else ratOrthogonalJ3), 1), p.2)
/-- `kleinFourDelta` satisfies `IsQuadHomZMod2`. -/
theorem kleinFourDelta_isQuadHom : IsQuadHomZMod2 kleinFourDelta :=
  ⟨by change (Multiplicative.toAdd (1 : Multiplicative (ZMod 2 × ZMod 2))).2 = 0
      rw [toAdd_one]
      rfl,
    fun x y ↦ by
      change (Multiplicative.toAdd (x * y)).2 =
        (Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2
      rw [toAdd_mul]
      rfl⟩
/-- `kleinFourSignDiag3` has order `2`, commutes with `ratOrthogonalJ3`, and is fixed by
`thetaGL3 - 1`, while `kleinFourDelta kleinFourC0 = 1`. -/
theorem kleinFourSignDiag3_props :
    kleinFourDelta kleinFourC0 = 1 ∧
      kleinFourSignDiag3 * kleinFourSignDiag3 = 1 ∧
      kleinFourSignDiag3 * ratOrthogonalJ3 = ratOrthogonalJ3 * kleinFourSignDiag3 ∧
      thetaGL3 kleinFourSignDiag3 1 = kleinFourSignDiag3 := by
  refine ⟨by change (Multiplicative.toAdd (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)))).2 = 1
             rw [toAdd_ofAdd],
    Units.ext (gl3_val_mul_inv _), ?_, ?_⟩
  · apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_three]
    dsimp [kleinFourSignDiag3, ratOrthogonalJ3]
    fin_cases i
    · fin_cases j
      all_goals norm_num [Matrix.diagonal]
    · fin_cases j
      all_goals norm_num [Matrix.diagonal]
    · fin_cases j
      all_goals norm_num [Matrix.diagonal]
  · apply Units.ext
    rw [thetaGL3_val, Units.val_one, one_smul]
    dsimp [kleinFourSignDiag3]
    exact Matrix.diagonal_transpose _
/-- `kleinFourG3Rep` is a genuine $\mathcal{G}_3(\mathbb{Q})$-parameter for `kleinFourDelta`. -/
theorem kleinFourG3Rep_isG3Parameter : IsG3Parameter kleinFourDelta kleinFourG3Rep := by
  obtain ⟨_, hD2, hcomm, hthD⟩ := kleinFourSignDiag3_props
  obtain ⟨hJsym, hJ2, _⟩ := ratOrthogonalJ3_eval
  have hthJ : thetaGL3 ratOrthogonalJ3 1 = ratOrthogonalJ3 := by
    apply Units.ext
    rw [thetaGL3_val, Units.val_one, one_smul]
    exact hJsym
  refine ⟨by simp [kleinFourG3Rep, g3One], fun x y ↦ ?_, fun _ ↦ rfl⟩
  have hth_y :
      zmod2ActG3 (Multiplicative.toAdd x).2 (kleinFourG3Rep y).1 = (kleinFourG3Rep y).1 := by
    rcases zmod2_cases (Multiplicative.toAdd x).2 with hx2 | hx2
    · rw [hx2, zmod2ActG3_zero]
    · rw [hx2, zmod2ActG3_one_coset]
      refine Prod.ext ?_ rfl
      change thetaGL3
        ((if (Multiplicative.toAdd y).1 = 0 then 1 else kleinFourSignDiag3) *
          (if (Multiplicative.toAdd y).2 = 0 then 1 else ratOrthogonalJ3)) 1 = _
      rw [show (1 : ℚˣ) = 1 * 1 from (mul_one 1).symm, thetaGL3_mul]
      congr 1
      · rcases zmod2_cases (Multiplicative.toAdd y).1 with hy1 | hy1
        · simp [hy1]
        · simp [hy1, hthD]
      · rcases zmod2_cases (Multiplicative.toAdd y).2 with hy2 | hy2
        · simp [hy2]
        · simp [hy2, hthJ]
  have hcomm_mid :
      (if (Multiplicative.toAdd y).1 = 0 then 1 else kleinFourSignDiag3) *
        (if (Multiplicative.toAdd x).2 = 0 then 1 else ratOrthogonalJ3) =
        (if (Multiplicative.toAdd x).2 = 0 then 1 else ratOrthogonalJ3) *
        (if (Multiplicative.toAdd y).1 = 0 then 1 else kleinFourSignDiag3) := by
    rcases zmod2_cases (Multiplicative.toAdd y).1 with hy1 | hy1
    · simp [hy1]
    · rcases zmod2_cases (Multiplicative.toAdd x).2 with hx2 | hx2
      · simp [hx2]
      · simp [hy1, hx2, hcomm]
  refine Prod.ext ?_ (kleinFourDelta_isQuadHom.2 x y).symm
  dsimp only [g3Mul]
  have hx2_eq : (kleinFourG3Rep x).2 = (Multiplicative.toAdd x).2 := rfl
  rw [hx2_eq, hth_y]
  refine Prod.ext ?_ (mul_one 1).symm
  dsimp only [kleinFourG3Rep]
  rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zmod2_pow_invol_add hD2, zmod2_pow_invol_add hJ2]
  exact mul_mul_mul_comm_of_comm _ _ _ _ hcomm_mid
/-- `kleinFourG3Rep` induces a concrete polarized conjugate-self-dual representation over `ℚ`. -/
theorem kleinFourG3Rep_isPolarized :
    IsPolarizedConjSelfDual3 kleinFourDelta kleinFourC0 (g3ParamMat kleinFourG3Rep)
      (g3ParamMult kleinFourG3Rep) ratOrthogonalJ3 := by
  have hpol : g3ParamPol kleinFourC0 kleinFourG3Rep = ratOrthogonalJ3 := by
    simp [g3ParamPol, kleinFourC0, kleinFourG3Rep, g3Mat]
  rw [← hpol]
  exact isPolarizedConjSelfDual3_of_isG3Parameter kleinFourG3Rep_isG3Parameter
    kleinFourSignDiag3_props.1
/-- Untwisted direct-product multiplication on `(GL (Fin 3) R × Rˣ) × ZMod 2` ignoring `thetaG3`. -/
def naiveG3Mul {R : Type*} [CommRing R] (x y : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    (GL (Fin 3) R × Rˣ) × ZMod 2 := (x.1 * y.1, x.2 + y.2)
/-- On $\mathcal{G}_3^0(R)$, `naiveG3Mul` agrees with `g3Mul`. -/
theorem naiveG3Mul_idComp_eq {R : Type*} [CommRing R] {x : (GL (Fin 3) R × Rˣ) × ZMod 2}
    (hx : IsIdentityComponentG3 x) (y : (GL (Fin 3) R × Rˣ) × ZMod 2) :
    naiveG3Mul x y = g3Mul x y := by
  have hx0 : x.2 = 0 := hx
  simp [naiveG3Mul, g3Mul, hx0]
/-- **Sharpness 1 (`thetaG3` semidirect twist necessity)**: omitting the Cartan transpose twist
in `naiveG3Mul` disagrees with `g3Mul` and fails $\jmath (g, 1, 0) \jmath^{-1}$ conjugation. -/
theorem sharpness_naive_mul_fails_without_theta :
    naiveG3Mul (g3J ℚ) (g3Inl ratDiagPolarJ3 1) ≠ g3Mul (g3J ℚ) (g3Inl ratDiagPolarJ3 1) ∧
      naiveG3Mul (naiveG3Mul (g3J ℚ) (g3Inl ratDiagPolarJ3 1)) (g3J ℚ) ≠
        g3Conj (g3J ℚ) (g3Inl ratDiagPolarJ3 1) := by
  have hne : thetaGL3 ratDiagPolarJ3 1 ≠ ratDiagPolarJ3 := ratDiagPolarJ3_eval.2.2.2
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · have hmat : ratDiagPolarJ3 = thetaGL3 ratDiagPolarJ3 1 := by
      simpa [naiveG3Mul, g3Mul, g3J, g3Inl, thetaG3] using congrArg (fun z ↦ z.1.1) hEq
    exact hne hmat.symm
  · rw [(g3Conj_coset_and_mul 1 ratDiagPolarJ3 1 (g3One ℚ) (g3One ℚ) (g3One ℚ)).1] at hEq
    have hmat : ratDiagPolarJ3 = thetaGL3 ratDiagPolarJ3 1 := by
      simpa [naiveG3Mul, g3J, g3Inl] using congrArg (fun z ↦ z.1.1) hEq
    exact hne hmat.symm
/-- **Sharpness 2 (odd-rank skew-symmetric degeneracy)**: `ratSkewRankTwo3` is a nonzero
skew-symmetric $3 \times 3$ rational matrix with vanishing determinant. -/
theorem sharpness_skewSym3_det_eq_zero :
    ratSkewRankTwo3 ≠ 0 ∧ ratSkewRankTwo3ᵀ = -ratSkewRankTwo3 ∧
      ratSkewRankTwo3.det = 0 ∧ ¬IsUnit ratSkewRankTwo3.det := by
  obtain ⟨hmem, hne⟩ := ratSkewRankTwo3_mem_skewSym3
  have hdet : ratSkewRankTwo3.det = 0 := det_eq_zero_of_skewSym3 hmem
  refine ⟨hne, hmem, hdet, ?_⟩
  rw [hdet]
  exact not_isUnit_zero
/-- **Sharpness 3 (trace non-invariance on the outer coset)**: on $\mathrm{M}_3(\mathbb{Q})$,
`adG3Act (g3J ℚ)` sends $I_3$ of trace `3` to $-I_3$ of trace `-3 ≠ 3`. -/
theorem sharpness_trace_noninvariant_on_coset :
    (adG3Act (g3J ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)).trace = -3 ∧
      (1 : Matrix (Fin 3) (Fin 3) ℚ).trace = 3 ∧
      (adG3Act (g3J ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)).trace ≠
        (1 : Matrix (Fin 3) (Fin 3) ℚ).trace := by
  have htr1 : (1 : Matrix (Fin 3) (Fin 3) ℚ).trace = 3 := by
    rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  have htrJ : (adG3Act (g3J ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)).trace = -3 := by
    rw [(trace_adG3Act_laws (g3J ℚ) 1).2.1 rfl, htr1]
  refine ⟨htrJ, htr1, ?_⟩
  rw [htrJ, htr1]
  norm_num
/-- Parity homomorphism $\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ on `Multiplicative ℤ`. -/
def intParityDelta (x : Multiplicative ℤ) : ZMod 2 := ((Multiplicative.toAdd x : ℤ) : ZMod 2)
/-- `intParityDelta` satisfies `IsQuadHomZMod2`. -/
theorem intParityDelta_isQuadHom : IsQuadHomZMod2 intParityDelta :=
  ⟨by simp [intParityDelta], fun x y ↦ by simp [intParityDelta, Int.cast_add]⟩
/-- Homomorphism $\mathrm{Multiplicative}\,\mathbb{Z} \to \mathcal{G}_3(\mathbb{Q})$ landing in
$\pi_0 = 0$ via powers of `ratDiagPolarJ3`. -/
noncomputable def unpolarizedIntG3Hom (x : Multiplicative ℤ) : (GL (Fin 3) ℚ × ℚˣ) × ZMod 2 :=
  g3Inl (ratDiagPolarJ3 ^ Multiplicative.toAdd x) 1
/-- `unpolarizedIntG3Hom` is a genuine group homomorphism into $\mathcal{G}_3(\mathbb{Q})$. -/
theorem unpolarizedIntG3Hom_mul (x y : Multiplicative ℤ) :
    unpolarizedIntG3Hom (x * y) = g3Mul (unpolarizedIntG3Hom x) (unpolarizedIntG3Hom y) := by
  simp only [unpolarizedIntG3Hom, toAdd_mul]
  rw [(g3Inl_hom _ _ 1 1).2.1, zpow_add, mul_one]
/-- **Sharpness 4 (failure of conjugate-self-duality when $\pi_0(r(c_0)) = 0$)**:
`unpolarizedIntG3Hom` breaks conjugate-self-duality at `ofAdd 2 ∈ ker intParityDelta`. -/
theorem sharpness_wrong_pi0_coset_breaks_csd :
    intParityDelta (Multiplicative.ofAdd 1) = 1 ∧
      g3Pi0 (unpolarizedIntG3Hom (Multiplicative.ofAdd 1)) = 0 ∧
      intParityDelta (Multiplicative.ofAdd 2) = 0 ∧
      ¬IsPolarizedConjSelfDual3 intParityDelta (Multiplicative.ofAdd 1)
        (g3ParamMat unpolarizedIntG3Hom) (g3ParamMult unpolarizedIntG3Hom)
        (g3ParamPol (Multiplicative.ofAdd 1) unpolarizedIntG3Hom) := by
  have hh0 : intParityDelta (Multiplicative.ofAdd 2) = 0 := by decide
  refine ⟨by simp [intParityDelta], rfl, hh0, fun hp ↦ ?_⟩
  have hcsd := hp.2.2.1 (Multiplicative.ofAdd 2) hh0
  have hconj_eq : Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd 2 *
      (Multiplicative.ofAdd 1)⁻¹ = Multiplicative.ofAdd 2 :=
    Multiplicative.toAdd.injective (by simp)
  rw [hconj_eq] at hcsd
  have hth_J : thetaGL3 ratDiagPolarJ3 1 = ratDiagPolarJ3⁻¹ := by
    apply Units.ext
    rw [thetaGL3_val, Units.val_one, one_smul]
    dsimp [ratDiagPolarJ3]
    exact Matrix.diagonal_transpose _
  have hth_sq : thetaGL3 (ratDiagPolarJ3 ^ (2 : ℤ)) 1 = (ratDiagPolarJ3 ^ (2 : ℤ))⁻¹ := by
    rw [zpow_two, show (1 : ℚˣ) = 1 * 1 from (mul_one 1).symm, thetaGL3_mul, hth_J,
      _root_.mul_inv_rev]
  simp only [g3ParamMat, g3ParamMult, g3ParamPol, unpolarizedIntG3Hom, toAdd_ofAdd, zpow_one,
    g3Mat, g3Nu0, g3Inl, hth_sq] at hcsd
  have hrhs_simp : ratDiagPolarJ3 * (ratDiagPolarJ3 ^ (2 : ℤ))⁻¹ * ratDiagPolarJ3⁻¹ =
      (ratDiagPolarJ3 ^ (2 : ℤ))⁻¹ := by group
  rw [hrhs_simp] at hcsd
  have hval := congrArg Units.val hcsd
  rw [zpow_two, Units.val_mul, _root_.mul_inv_rev, Units.val_mul] at hval
  dsimp [ratDiagPolarJ3] at hval
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal] at hval
  have h11 := congrFun (congrFun hval 1) 1
  norm_num [Matrix.diagonal] at h11
/-- **Sharpness 5 (necessity of the minus sign in $\jmath \cdot X = -X^\top$)**: bare
transposition $+X^\top$ fails to preserve `matLieBracket` on $\mathrm{M}_3(\mathbb{Q})$. -/
theorem sharpness_plus_transpose_breaks_lie_bracket :
    (matLieBracket (Matrix.single (0 : Fin 3) 1 (1 : ℚ))
      (Matrix.single (1 : Fin 3) 2 (1 : ℚ)))ᵀ ≠
      matLieBracket (Matrix.single (0 : Fin 3) 1 (1 : ℚ))ᵀ
        (Matrix.single (1 : Fin 3) 2 (1 : ℚ))ᵀ := by
  intro hEq
  have h20 := congrFun (congrFun hEq 2) 0
  simp [matLieBracket] at h20
  norm_num at h20
end NumberTheory.GaloisDeformation.SemidirectGrpG3
