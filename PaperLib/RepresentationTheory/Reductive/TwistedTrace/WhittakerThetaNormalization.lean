module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.RepresentationTheory.Reductive.TwistedTrace.TwistedIntertwiningTrace
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Group

/-!
# Pinned Outer Involution on $\mathrm{GL}_n$ and Canonical Whittaker $\theta$-Normalization

This module constructs the pinned transpose-inverse outer involution
$\theta_\sigma(g) = J_n (\sigma(g)^T)^{-1} J_n^{-1}$ on $\mathrm{GL}_n(E)$ attached to a ring
automorphism $\sigma \in \mathrm{Aut}(E)$ and establishes the canonical Whittaker normalization of
local and global $\theta$-intertwiners:

1. **Pinned outer involution on $\mathrm{GL}_n(E)$**: We define the anti-diagonal matrix
   $(J_n)_{i, j} = (-1)^i \delta_{i + j + 1, n}$, prove $J_n^2 = (-1)^{n-1} I_n$ and
   $J_n^T = (-1)^{n-1} J_n$, construct `glPinnedTheta n σ : MulAut (GL (Fin n) E)`, prove that
   it has order $2$ whenever $\sigma^2 = \mathrm{id}$, stabilizes the canonical maximal unipotent
   subgroup `AutomorphicForm.maxUnipotentSubgroup E n`, and intertwines the canonical
   superdiagonal additive character sum `AutomorphicForm.superdiagSum` with $\sigma$.
2. **Canonical Whittaker-normalized intertwiner $A^W(\theta)$**: For a $\psi$-Whittaker space on
   a group $G$ with $\theta(U) \subseteq U$ and $\psi \circ \theta = \psi$, we identify
   `whittakerThetaIntertwiner θ W := twistedAction θ W`, prove that it preserves
   $\psi$-Whittaker functions, intertwines right translation by $g$ with right translation by
   $\theta^{-1}(g)$, is involutive when $\theta^2 = \mathrm{id}$, fixes the unique normalized
   spherical Whittaker vector $W_0$ ($W_0(1) = 1$, $K$-right-invariant), yields
   $\mathrm{Tr}(P_K \circ A^W(\theta)) = 1$, and forces the global factorization constant
   $c_\pi = 1$ by global uniqueness of Whittaker models.
3. **Explicit $\mathrm{GL}_2(\mathbb{C})$ spherical Whittaker witness**: We instantiate
   `glPinnedTheta 2 (starRingAut (R := ℂ))` on $\mathrm{GL}_2(\mathbb{C})$ and construct an
   explicit right-$U(2)$-invariant, nontrivial $\psi$-Whittaker function $W_0$ with $W_0(1) = 1$
   and $A^W(\theta)(W_0) = W_0$.

## Main declarations

- `PaperLib.RepresentationTheory.TwistedTrace.antiDiagMatrix`,
  `PaperLib.RepresentationTheory.TwistedTrace.antiDiagGL`,
  `PaperLib.RepresentationTheory.TwistedTrace.glPinnedTheta`,
  `PaperLib.RepresentationTheory.TwistedTrace.glPinnedTheta_involutive`,
  `PaperLib.RepresentationTheory.TwistedTrace.glPinnedTheta_mem_upperUnipotent`,
  `PaperLib.RepresentationTheory.TwistedTrace.glPinnedTheta_superdiagSum`.
- `PaperLib.RepresentationTheory.TwistedTrace.IsWhittakerFun`,
  `PaperLib.RepresentationTheory.TwistedTrace.whittakerThetaIntertwiner`,
  `PaperLib.RepresentationTheory.TwistedTrace.isWhittakerFun_whittakerThetaIntertwiner`,
  `PaperLib.RepresentationTheory.TwistedTrace.whittakerThetaIntertwiner_involutive`,
  `PaperLib.RepresentationTheory.TwistedTrace.whittakerThetaIntertwiner_spherical_eq_self`,
  `PaperLib.RepresentationTheory.TwistedTrace.operatorTrace_sphericalProj_comp_eq_one`,
  `PaperLib.RepresentationTheory.TwistedTrace.global_whittaker_factorization_scalar_eq_one`.

## References

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. 120, Princeton Univ. Press, 1989.
- R. E. Kottwitz and D. Shelstad, *Foundations of Twisted Endoscopy*, Astérisque 255, 1999.
- C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
  Mem. Amer. Math. Soc. 235 (2015).
-/

public section

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace MatrixGroups

namespace PaperLib.RepresentationTheory.TwistedTrace

/-! ### 1. Pinned Anti-Diagonal Matrix and Outer Involution on $\mathrm{GL}_n(E)$ -/

section PinnedOuterInvolution

variable {E : Type*} [CommRing E]

/-- The pinned anti-diagonal matrix $J_n \in \mathrm{Mat}_n(E)$ with entries
$(J_n)_{i, j} = (-1)^i \delta_{i + j + 1, n}$, satisfying $J_n^2 = (-1)^{n-1} I_n$. -/
def antiDiagMatrix (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = n then (-1 : R) ^ i.1 else 0

/-- Entry formula for `antiDiagMatrix`. -/
@[simp, grind =] lemma antiDiagMatrix_apply (n : ℕ) (R : Type*) [CommRing R]
    (i j : Fin n) :
    antiDiagMatrix n R i j = if i.1 + j.1 + 1 = n then (-1 : R) ^ i.1 else 0 := by
  rfl

/-- The square of `antiDiagMatrix n R` is $(-1)^{n-1} I_n$. -/
theorem antiDiagMatrix_mul_self (n : ℕ) (R : Type*) [CommRing R] :
    antiDiagMatrix n R * antiDiagMatrix n R =
      ((-1 : R) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i k
  simp only [Matrix.mul_apply, antiDiagMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  let j₀ : Fin n := ⟨n - 1 - i.1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · have h1 : i.1 + j₀.1 + 1 = n := by simp [j₀]; omega
    simp only [h1, ↓reduceIte]
    by_cases hik : i = k
    · subst hik
      have h2 : j₀.1 + i.1 + 1 = n := by omega
      simp only [h2, ↓reduceIte, mul_one, ← pow_add]
      have hexp : i.1 + j₀.1 = n - 1 := by omega
      rw [hexp]
    · have h2 : ¬ (j₀.1 + k.1 + 1 = n) := by
        intro h
        apply hik
        ext
        omega
      simp [h2, hik]
  · intro j _ hj
    have hne : ¬ (i.1 + j.1 + 1 = n) := by
      intro h
      apply hj
      ext
      simp [j₀]
      omega
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Transpose identity $J_n^T = (-1)^{n-1} J_n$. -/
theorem antiDiagMatrix_transpose (n : ℕ) (R : Type*) [CommRing R] :
    (antiDiagMatrix n R).transpose = ((-1 : R) ^ (n - 1)) • antiDiagMatrix n R := by
  ext i j
  simp only [Matrix.transpose_apply, antiDiagMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i.1 + j.1 + 1 = n
  · have h' : j.1 + i.1 + 1 = n := by omega
    simp only [h', h, ↓reduceIte, ← pow_add]
    have hpar : (n - 1 + i.1) = j.1 + 2 * i.1 := by omega
    rw [hpar, pow_add, pow_mul]
    simp
  · have h' : ¬ (j.1 + i.1 + 1 = n) := by omega
    simp [h', h]

/-- The pinned anti-diagonal element $J_n \in \mathrm{GL}_n(E)$. -/
def antiDiagGL (n : ℕ) (R : Type*) [CommRing R] : GL (Fin n) R where
  val := antiDiagMatrix n R
  inv := ((-1 : R) ^ (n - 1)) • antiDiagMatrix n R
  val_inv := by
    rw [Matrix.mul_smul, antiDiagMatrix_mul_self, smul_smul, ← pow_add, ← two_mul,
      pow_mul]
    simp
  inv_val := by
    rw [Matrix.smul_mul, antiDiagMatrix_mul_self, smul_smul, ← pow_add, ← two_mul,
      pow_mul]
    simp

/-- Underlying matrix of `antiDiagGL`. -/
@[simp, grind =] lemma coe_antiDiagGL (n : ℕ) (R : Type*) [CommRing R] :
    (antiDiagGL n R : Matrix (Fin n) (Fin n) R) = antiDiagMatrix n R := by
  rfl

/-- Underlying matrix of `(antiDiagGL n R)⁻¹`. -/
@[grind =] lemma coe_inv_antiDiagGL (n : ℕ) (R : Type*) [CommRing R] :
    ((antiDiagGL n R)⁻¹ : GL (Fin n) R).val =
      ((-1 : R) ^ (n - 1)) • antiDiagMatrix n R := by
  rfl

private def glTransposeInvHom (n : ℕ) (R : Type*) [CommRing R] :
    GL (Fin n) R →* GL (Fin n) R where
  toFun g :=
    { val := (g.inv).transpose
      inv := (g.val).transpose
      val_inv := by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one] }
  map_one' := by
    apply Units.ext
    exact Matrix.transpose_one
  map_mul' g₁ g₂ := by
    apply Units.ext
    change (g₂.inv * g₁.inv).transpose = g₁.inv.transpose * g₂.inv.transpose
    exact Matrix.transpose_mul g₂.inv g₁.inv

private lemma glTransposeInvHom_involutive (n : ℕ) (R : Type*) [CommRing R] (g : GL (Fin n) R) :
    glTransposeInvHom n R (glTransposeInvHom n R g) = g := by
  ext i j
  rfl

private def glRawPinnedThetaHom (n : ℕ) (σ : E ≃+* E) : GL (Fin n) E →* GL (Fin n) E :=
  (MulAut.conj (antiDiagGL n E)).toMonoidHom.comp
    ((glTransposeInvHom n E).comp (Matrix.GeneralLinearGroup.map σ.toRingHom))

private lemma antiDiagGL_map (n : ℕ) (σ : E ≃+* E) :
    Matrix.GeneralLinearGroup.map σ.toRingHom (antiDiagGL n E) = antiDiagGL n E := by
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply, coe_antiDiagGL, antiDiagMatrix_apply]
  split_ifs <;> simp

private lemma glRawPinnedThetaHom_comp_symm (n : ℕ) (σ : E ≃+* E) (g : GL (Fin n) E) :
    glRawPinnedThetaHom n σ.symm (glRawPinnedThetaHom n σ g) = g := by
  have h1 : Matrix.GeneralLinearGroup.map σ.symm.toRingHom
      (antiDiagGL n E * glTransposeInvHom n E (Matrix.GeneralLinearGroup.map σ.toRingHom g) *
        (antiDiagGL n E)⁻¹) =
      antiDiagGL n E *
        Matrix.GeneralLinearGroup.map σ.symm.toRingHom
          (glTransposeInvHom n E (Matrix.GeneralLinearGroup.map σ.toRingHom g)) *
        (antiDiagGL n E)⁻¹ := by
    rw [map_mul, map_mul, map_inv, antiDiagGL_map]
  have h2 : Matrix.GeneralLinearGroup.map σ.symm.toRingHom
      (glTransposeInvHom n E (Matrix.GeneralLinearGroup.map σ.toRingHom g)) =
      glTransposeInvHom n E g := by
    apply Units.ext
    change (((g.inv).map σ).transpose).map σ.symm = (g.inv).transpose
    ext a b
    simp
  have h3 : glTransposeInvHom n E (antiDiagGL n E) = antiDiagGL n E := by
    apply Units.ext
    change (((-1 : E) ^ (n - 1)) • antiDiagMatrix n E).transpose = antiDiagMatrix n E
    rw [Matrix.transpose_smul, antiDiagMatrix_transpose, smul_smul, ← pow_add, ← two_mul,
      pow_mul]
    simp
  have h4 : glRawPinnedThetaHom n σ.symm (glRawPinnedThetaHom n σ g) =
      (antiDiagGL n E * antiDiagGL n E) * g * (antiDiagGL n E * antiDiagGL n E)⁻¹ := by
    change antiDiagGL n E * glTransposeInvHom n E
      (Matrix.GeneralLinearGroup.map σ.symm.toRingHom
        (antiDiagGL n E * glTransposeInvHom n E (Matrix.GeneralLinearGroup.map σ.toRingHom g) *
          (antiDiagGL n E)⁻¹)) * (antiDiagGL n E)⁻¹ = _
    rw [h1, h2, map_mul, map_mul, map_inv, h3, glTransposeInvHom_involutive]
    group
  rw [h4]
  apply Units.ext
  have hsq : ((antiDiagGL n E * antiDiagGL n E : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      ((-1 : E) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) E) :=
    antiDiagMatrix_mul_self n E
  have hsq_inv :
      (((antiDiagGL n E * antiDiagGL n E)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
        ((-1 : E) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) E) := by
    rw [mul_inv_rev]
    change (((-1 : E) ^ (n - 1)) • antiDiagMatrix n E) *
        (((-1 : E) ^ (n - 1)) • antiDiagMatrix n E) =
      ((-1 : E) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) E)
    rw [Matrix.smul_mul, Matrix.mul_smul, antiDiagMatrix_mul_self, smul_smul, smul_smul,
      ← pow_add, ← pow_add]
    have hexp : n - 1 + (n - 1) + (n - 1) = (n - 1) + 2 * (n - 1) := by omega
    rw [hexp, pow_add, pow_mul]
    simp
  simp only [Units.val_mul, hsq, hsq_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

/-- The pinned outer automorphism $\theta_\sigma(g) = J_n (\sigma(g)^T)^{-1} J_n^{-1}$ of
$\mathrm{GL}_n(E)$ attached to a ring automorphism $\sigma \in \mathrm{Aut}(E)$. -/
def glPinnedTheta (n : ℕ) (σ : E ≃+* E) : MulAut (GL (Fin n) E) where
  toFun := glRawPinnedThetaHom n σ
  invFun := glRawPinnedThetaHom n σ.symm
  left_inv := glRawPinnedThetaHom_comp_symm n σ
  right_inv := by
    intro g
    simpa using glRawPinnedThetaHom_comp_symm n σ.symm g
  map_mul' := (glRawPinnedThetaHom n σ).map_mul'

/-- Explicit matrix formula for `glPinnedTheta`. -/
theorem coe_glPinnedTheta (n : ℕ) (σ : E ≃+* E) (g : GL (Fin n) E) :
    (glPinnedTheta n σ g : Matrix (Fin n) (Fin n) E) =
      antiDiagMatrix n E * ((g.inv).map σ).transpose *
        (((-1 : E) ^ (n - 1)) • antiDiagMatrix n E) := by
  rfl

/-- When $\sigma$ is an involution ($\sigma^2 = \mathrm{id}$), `glPinnedTheta n σ` has order $2$. -/
theorem glPinnedTheta_involutive (n : ℕ) {σ : E ≃+* E} (hσ : ∀ x : E, σ (σ x) = x)
    (g : GL (Fin n) E) :
    glPinnedTheta n σ (glPinnedTheta n σ g) = g := by
  have hsymm : σ.symm = σ := by
    ext x
    apply σ.injective
    simp [hσ x]
  have h := glRawPinnedThetaHom_comp_symm n σ g
  rw [hsymm] at h
  exact h

/-- Entry formula for `glPinnedTheta n σ g` at indices `(i, j)`. -/
theorem glPinnedTheta_entry (n : ℕ) (σ : E ≃+* E) (g : GL (Fin n) E) (i j : Fin n) :
    (glPinnedTheta n σ g : Matrix (Fin n) (Fin n) E) i j =
      (-1 : E) ^ (i.1 + j.1) *
        σ (g.inv ⟨n - 1 - j.1, by omega⟩ ⟨n - 1 - i.1, by omega⟩) := by
  rw [coe_glPinnedTheta]
  simp only [Matrix.mul_apply, antiDiagMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, Matrix.map_apply]
  let a : Fin n := ⟨n - 1 - i.1, by omega⟩
  let b : Fin n := ⟨n - 1 - j.1, by omega⟩
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · have ha : i.1 + a.1 + 1 = n := by simp [a]; omega
      have hb : b.1 + j.1 + 1 = n := by simp [b]; omega
      simp only [ha, hb, ↓reduceIte]
      have hsign : (-1 : E) ^ i.1 * ((-1 : E) ^ (n - 1) * (-1 : E) ^ b.1) =
          (-1 : E) ^ (i.1 + j.1) := by
        rw [← pow_add, ← pow_add]
        have hexp : i.1 + (n - 1 + b.1) = (i.1 + j.1) + 2 * b.1 := by simp [b]; omega
        rw [hexp, pow_add, pow_mul]
        simp
      calc (-1 : E) ^ i.1 * σ (g.inv b a) * ((-1 : E) ^ (n - 1) * (-1 : E) ^ b.1)
          = (-1 : E) ^ i.1 * ((-1 : E) ^ (n - 1) * (-1 : E) ^ b.1) * σ (g.inv b a) := by ring
        _ = (-1 : E) ^ (i.1 + j.1) * σ (g.inv b a) := by rw [hsign]
    · intro k _ hka
      have hne : ¬ (i.1 + k.1 + 1 = n) := by
        intro h; apply hka; ext; simp [a]; omega
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro k _ hkb
    have hne : ¬ (k.1 + j.1 + 1 = n) := by
      intro h; apply hkb; ext; simp [b]; omega
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma glPinnedTheta_upperUnitri (n : ℕ) (σ : E ≃+* E) {v : GL (Fin n) E}
    (hdiag : ∀ i j : Fin n, i = j → (v⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) E) i j)
    (hlow : ∀ i j : Fin n, j < i → (v⁻¹).val i j = 0) :
    (∀ i j : Fin n, i = j →
      (glPinnedTheta n σ v).val i j = (1 : Matrix (Fin n) (Fin n) E) i j) ∧
    (∀ i j : Fin n, j < i → (glPinnedTheta n σ v).val i j = 0) := by
  refine ⟨fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩
  · subst hij
    rw [glPinnedTheta_entry]
    have h1 : (-1 : E) ^ (i.1 + i.1) = 1 := by
      rw [← two_mul, pow_mul]; simp
    have hd : v.inv ⟨n - 1 - i.1, by omega⟩ ⟨n - 1 - i.1, by omega⟩ = 1 := by
      simpa using hdiag ⟨n - 1 - i.1, by omega⟩ ⟨n - 1 - i.1, by omega⟩ rfl
    rw [h1, one_mul, hd, map_one, Matrix.one_apply_eq]
  · rw [glPinnedTheta_entry]
    have hlt : (⟨n - 1 - i.1, by omega⟩ : Fin n) < ⟨n - 1 - j.1, by omega⟩ := by
      simp only [Fin.lt_def]
      omega
    have hzero : v.inv ⟨n - 1 - j.1, by omega⟩ ⟨n - 1 - i.1, by omega⟩ = 0 := hlow _ _ hlt
    rw [hzero, map_zero, mul_zero]

/-- The pinned outer involution `glPinnedTheta n σ` stabilizes the canonical maximal
upper-triangular unipotent subgroup `AutomorphicForm.maxUnipotentSubgroup E n`. -/
theorem glPinnedTheta_mem_upperUnipotent (n : ℕ) (σ : E ≃+* E) {u : GL (Fin n) E}
    (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup E n) :
    glPinnedTheta n σ u ∈ AutomorphicForm.maxUnipotentSubgroup E n := by
  rcases hu with ⟨hu1, hu2, hu3, hu4⟩
  have hfwd := glPinnedTheta_upperUnitri n σ hu3 hu4
  have hinv_eq : (glPinnedTheta n σ u)⁻¹ = glPinnedTheta n σ u⁻¹ := (map_inv _ _).symm
  have hbwd := glPinnedTheta_upperUnitri n σ (v := u⁻¹)
    (fun i j hij ↦ by simpa using hu1 i j hij)
    (fun i j hji ↦ by simpa using hu2 i j hji)
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  exact ⟨hfwd.1, hfwd.2, fun i j hij ↦ by rw [hinv_eq]; exact hbwd.1 i j hij,
    fun i j hji ↦ by rw [hinv_eq]; exact hbwd.2 i j hji⟩

/-- The superdiagonal entry of $u^{-1}$ for $u \in U_n(R)$ equals $-u_{a, b}$ whenever
$b = a + 1$. -/
theorem inv_upperUnipotent_superdiag {n : ℕ} {R : Type*} [CommRing R] {u : GL (Fin n) R}
    (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup R n) {a b : Fin n} (hab : b.1 = a.1 + 1) :
    u.inv a b = - (u : Matrix (Fin n) (Fin n) R) a b := by
  rcases hu with ⟨hu1, hu2, hu3, hu4⟩
  have hne : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  have hmul : (u.val * u.inv) a b = 0 := by
    rw [u.val_inv, Matrix.one_apply_ne hne]
  rw [Matrix.mul_apply] at hmul
  have hpair : (∑ k : Fin n, u.val a k * u.inv k b) = u.inv a b + u.val a b := by
    have hsub : (Finset.univ : Finset (Fin n)) =
        insert a (insert b (((Finset.univ : Finset (Fin n)).erase a).erase b)) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      by_cases hka : k = a
      · exact Or.inl hka
      · by_cases hkb : k = b
        · exact Or.inr (Or.inl hkb)
        · exact Or.inr (Or.inr ⟨hkb, hka, trivial⟩)
    rw [hsub, Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp)]
    have hrest :
        ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b, u.val a k * u.inv k b = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_erase] at hk
      by_cases hka : k < a
      · rw [hu2 a k hka, zero_mul]
      · have hbk : b < k := by
          simp only [Fin.lt_def] at hka ⊢
          have h1 : k.1 ≠ a.1 := fun h ↦ hk.2.1 (Fin.ext h)
          have h2 : k.1 ≠ b.1 := fun h ↦ hk.1 (Fin.ext h)
          omega
        have hk0 : u.inv k b = 0 := hu4 k b hbk
        rw [hk0, mul_zero]
    have haa : u.val a a = 1 := by simpa using hu1 a a rfl
    have hbb : u.inv b b = 1 := by simpa using hu3 b b rfl
    rw [hrest, add_zero, haa, one_mul, hbb, mul_one]
  rw [hpair] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

/-- The pinned outer involution `glPinnedTheta n σ` intertwines the canonical superdiagonal sum
`AutomorphicForm.superdiagSum` with $\sigma$:
$\sigma_{\mathrm{sup}}(\theta_\sigma(u)) = \sigma(\sigma_{\mathrm{sup}}(u))$. -/
theorem glPinnedTheta_superdiagSum (n : ℕ) (σ : E ≃+* E) {u : GL (Fin n) E}
    (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup E n) :
    AutomorphicForm.superdiagSum (glPinnedTheta n σ u : Matrix (Fin n) (Fin n) E) =
      σ (AutomorphicForm.superdiagSum (u : Matrix (Fin n) (Fin n) E)) := by
  rw [AutomorphicForm.superdiagSum_def, AutomorphicForm.superdiagSum_def]
  simp_rw [Finset.sum_filter, map_sum]
  let rev : Fin n ≃ Fin n :=
    { toFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
      invFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
      left_inv := fun i ↦ by ext; simp; omega
      right_inv := fun i ↦ by ext; simp; omega }
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv rev _ _ fun j ↦ ?_
  refine Fintype.sum_equiv rev _ _ fun i ↦ ?_
  have hiff : j.1 = i.1 + 1 ↔ (rev i).1 = (rev j).1 + 1 := by
    simp only [rev, Equiv.coe_fn_mk]
    omega
  by_cases hij : j.1 = i.1 + 1
  · have hij' : (rev i).1 = (rev j).1 + 1 := hiff.1 hij
    simp only [hij, hij', ↓reduceIte]
    rw [glPinnedTheta_entry]
    have h1 : (-1 : E) ^ (i.1 + j.1) = -1 := by
      have hexp : i.1 + j.1 = 2 * i.1 + 1 := by omega
      rw [hexp, pow_add, pow_mul]
      simp
    rw [h1]
    have hinv : u.inv (rev j) (rev i) = - (u : Matrix (Fin n) (Fin n) E) (rev j) (rev i) :=
      inv_upperUnipotent_superdiag hu hij'
    change (-1 : E) * σ (u.inv (rev j) (rev i)) = σ ((u : Matrix (Fin n) (Fin n) E) (rev j) (rev i))
    rw [hinv, map_neg]
    ring
  · have hij' : ¬ (rev i).1 = (rev j).1 + 1 := mt hiff.2 hij
    simp [hij, hij']

end PinnedOuterInvolution

/-! ### 2. Canonical Whittaker-Normalized $\theta$-Intertwiner and Global Factorization -/

section WhittakerNormalization

/-- Predicate for a $\psi$-Whittaker function $W : G \to \mathbb{C}$ satisfying
$W(u g) = \psi(u) W(g)$ for all $u \in U$ and $g \in G$. -/
def IsWhittakerFun {G : Type*} [Group G] (U : Subgroup G) (ψ : U →* ℂ) (W : G → ℂ) : Prop :=
  ∀ (u : U) (g : G), W ((u : G) * g) = ψ u * W g

/-- Definitional equality for `IsWhittakerFun`. -/
lemma isWhittakerFun_def {G : Type*} [Group G] (U : Subgroup G) (ψ : U →* ℂ) (W : G → ℂ) :
    IsWhittakerFun U ψ W = (∀ (u : U) (g : G), W ((u : G) * g) = ψ u * W g) := by
  rfl

/-- Logical characterization of `IsWhittakerFun`. -/
lemma isWhittakerFun_iff {G : Type*} [Group G] (U : Subgroup G) (ψ : U →* ℂ) (W : G → ℂ) :
    IsWhittakerFun U ψ W ↔ ∀ (u : U) (g : G), W ((u : G) * g) = ψ u * W g := by
  rfl

/-- The canonical Whittaker-normalized $\theta$-intertwiner $A^W(\theta)(W)(g) = W(\theta(g))$,
definitionally identical to `twistedAction θ W`. -/
abbrev whittakerThetaIntertwiner {G : Type*} [Group G] (θ : MulAut G) (W : G → ℂ) : G → ℂ :=
  twistedAction θ W

/-- Pointwise evaluation of `whittakerThetaIntertwiner`. -/
lemma whittakerThetaIntertwiner_apply {G : Type*} [Group G] (θ : MulAut G)
    (W : G → ℂ) (g : G) :
    whittakerThetaIntertwiner θ W g = W (θ g) :=
  twistedAction_apply θ W g

/-- Value of `whittakerThetaIntertwiner θ W` at the identity $1 \in G$. -/
lemma whittakerThetaIntertwiner_one {G : Type*} [Group G] (θ : MulAut G) (W : G → ℂ) :
    whittakerThetaIntertwiner θ W 1 = W 1 := by
  simp

/-- When $\theta$ stabilizes $U$ and preserves the generic character $\psi$, the canonical
intertwiner `whittakerThetaIntertwiner θ` preserves $\psi$-Whittaker functions. -/
theorem isWhittakerFun_whittakerThetaIntertwiner {G : Type*} [Group G] {θ : MulAut G}
    {U : Subgroup G} (hU : ∀ u : U, θ u ∈ U) {ψ : U →* ℂ}
    (hψ : ∀ u : U, ψ ⟨θ u, hU u⟩ = ψ u) {W : G → ℂ} (hW : IsWhittakerFun U ψ W) :
    IsWhittakerFun U ψ (whittakerThetaIntertwiner θ W) := by
  intro u g
  rw [whittakerThetaIntertwiner_apply, map_mul]
  have h1 := hW ⟨θ u, hU u⟩ (θ g)
  simpa [hψ u] using h1

/-- `whittakerThetaIntertwiner θ` intertwines right translation $R(h)$ with $R(\theta^{-1}(h))$. -/
theorem whittakerThetaIntertwiner_rightTranslate {G : Type*} [Group G] (θ : MulAut G)
    (W : G → ℂ) (h g : G) :
    whittakerThetaIntertwiner θ (fun x ↦ W (x * h)) g =
      whittakerThetaIntertwiner θ W (g * θ.symm h) := by
  simp [map_mul]

/-- Involution property: when $\theta^2 = \mathrm{id}$, $(A^W(\theta))^2 = \mathrm{id}$. -/
theorem whittakerThetaIntertwiner_involutive {G : Type*} [Group G] {θ : MulAut G}
    (hθ : ∀ g : G, θ (θ g) = g) (W : G → ℂ) :
    whittakerThetaIntertwiner θ (whittakerThetaIntertwiner θ W) = W :=
  twistedAction_involutive hθ W

/-- **Unramified spherical Whittaker normalization**: If $W_0$ is the normalized spherical
Whittaker vector ($W_0(1) = 1$, right $K_v$-invariant) in a Whittaker model $\mathcal{W}$ whose
$K_v$-fixed subspace is spanned by $W_0$ and preserved by $A^W(\theta)$, with $\theta(K_v) = K_v$,
then $A^W(\theta)(W_0) = W_0$. -/
theorem whittakerThetaIntertwiner_spherical_eq_self {G : Type*} [Group G] {θ : MulAut G}
    {K : Subgroup G} (hK : ∀ k ∈ K, θ k ∈ K)
    {𝒲 : Submodule ℂ (G → ℂ)}
    (hθ𝒲 : ∀ W ∈ 𝒲, whittakerThetaIntertwiner θ W ∈ 𝒲)
    {W₀ : G → ℂ} (hW₀_mem : W₀ ∈ 𝒲) (hW₀_one : W₀ 1 = 1)
    (hW₀_K : ∀ k ∈ K, ∀ g : G, W₀ (g * k) = W₀ g)
    (hsph_one : ∀ W ∈ 𝒲, (∀ k ∈ K, ∀ g : G, W (g * k) = W g) → ∃ c : ℂ, W = c • W₀) :
    whittakerThetaIntertwiner θ W₀ = W₀ := by
  have hmem : whittakerThetaIntertwiner θ W₀ ∈ 𝒲 := hθ𝒲 W₀ hW₀_mem
  have hinv : ∀ k ∈ K, ∀ g : G,
      whittakerThetaIntertwiner θ W₀ (g * k) = whittakerThetaIntertwiner θ W₀ g := by
    intro k hk g
    rw [whittakerThetaIntertwiner_apply, whittakerThetaIntertwiner_apply, map_mul,
      hW₀_K (θ k) (hK k hk) (θ g)]
  obtain ⟨c, hc⟩ := hsph_one _ hmem hinv
  have h1 : whittakerThetaIntertwiner θ W₀ 1 = (c • W₀) 1 := congrFun hc 1
  simp only [whittakerThetaIntertwiner_one, Pi.smul_apply, smul_eq_mul, hW₀_one, mul_one] at h1
  rw [hc, ← h1, one_smul]

/-- Trace of the rank-one spherical projector $P_{K_v} = \mathrm{rankOne}(W_0, W_0)$ composed with
an intertwiner $A$ fixing the unit spherical vector $W_0$ equals $1$. -/
theorem operatorTrace_sphericalProj_comp_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {W₀ : H} (hnorm : ‖W₀‖ = 1)
    {A : H →L[ℂ] H} (hfix : A W₀ = W₀) :
    hilbertOperatorTrace ((InnerProductSpace.rankOne ℂ W₀ W₀).comp A) = 1 := by
  have hnuc : (InnerProductSpace.rankOne ℂ W₀ W₀).nuclearENorm < ∞ := by
    rw [nuclearENorm_rankOne W₀ W₀]
    exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top
  have hcomm := hilbertOperatorTrace_comp_comm hnuc A
  rw [← hcomm]
  have hcomp : A.comp (InnerProductSpace.rankOne ℂ W₀ W₀) =
      InnerProductSpace.rankOne ℂ W₀ W₀ := by
    ext v
    simp [InnerProductSpace.rankOne_apply, map_smul, hfix]
  rw [hcomp, hilbertOperatorTrace_rankOne, inner_self_eq_norm_sq_to_K, hnorm]
  norm_num

/-- **Global Whittaker factorization normalization ($c_\pi = 1$)**: If the global $\theta$-action
on a factorizable Whittaker function $W(g) = \prod_{v \in S} W_v(g_v)$ satisfies both
$(I_\theta W)(g) = W(\theta(g))$ and $(I_\theta W)(g) = c_\pi \prod_{v \in S} W_v(\theta_v(g_v))$,
with $W(\theta(g_0)) \neq 0$ at some point $g_0$, then $c_\pi = 1$. -/
theorem global_whittaker_factorization_scalar_eq_one {ι : Type*} {G : ι → Type*}
    [∀ v, Group (G v)] (S : Finset ι) (θ : ∀ v, MulAut (G v))
    (W_loc : ∀ v, G v → ℂ) (W_glob : (∀ v, G v) → ℂ) (IθW : (∀ v, G v) → ℂ) (cπ : ℂ)
    (hfact : ∀ g : ∀ v, G v, W_glob g = ∏ v ∈ S, W_loc v (g v))
    (hglob : ∀ g : ∀ v, G v, IθW g = W_glob (fun v ↦ θ v (g v)))
    (hloc : ∀ g : ∀ v, G v,
      IθW g = cπ * ∏ v ∈ S, whittakerThetaIntertwiner (θ v) (W_loc v) (g v))
    {g₀ : ∀ v, G v} (hne : W_glob (fun v ↦ θ v (g₀ v)) ≠ 0) :
    cπ = 1 := by
  have h1 : W_glob (fun v ↦ θ v (g₀ v)) =
      cπ * ∏ v ∈ S, whittakerThetaIntertwiner (θ v) (W_loc v) (g₀ v) := by
    rw [← hglob g₀, hloc g₀]
  have h2 : (∏ v ∈ S, whittakerThetaIntertwiner (θ v) (W_loc v) (g₀ v)) =
      W_glob (fun v ↦ θ v (g₀ v)) := by
    simp [hfact]
  rw [h2] at h1
  have h3 : (1 : ℂ) * W_glob (fun v ↦ θ v (g₀ v)) = cπ * W_glob (fun v ↦ θ v (g₀ v)) := by
    rw [one_mul]; exact h1
  exact (mul_right_cancel₀ hne h3).symm

end WhittakerNormalization

/-! ### 3. Concrete $\mathrm{GL}_2(\mathbb{C})$ Spherical Whittaker Witness -/

section Witnesses

private noncomputable def gl2IwasawaTau (g : GL (Fin 2) ℂ) : ℂ :=
  ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
    (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)) /
  ((Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
    Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ)

private lemma gl2_bottom_row_normSq_pos (g : GL (Fin 2) ℂ) :
    0 < Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
  by_contra hle
  push Not at hle
  have h10 : Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 :=
    le_antisymm (by linarith [Complex.normSq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)])
      (Complex.normSq_nonneg _)
  have h11 : Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 0 :=
    le_antisymm (by linarith [Complex.normSq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)])
      (Complex.normSq_nonneg _)
  have hc0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := Complex.normSq_eq_zero.1 h10
  have hc1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := Complex.normSq_eq_zero.1 h11
  have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    rw [Matrix.det_fin_two, hc0, hc1]
    ring
  exact ((Matrix.isUnit_iff_isUnit_det (g : Matrix (Fin 2) (Fin 2) ℂ)).1 g.isUnit).ne_zero hdet

private lemma gl2_pinnedTheta_eq_conj_det_inv_smul (g : GL (Fin 2) ℂ) :
    (glPinnedTheta 2 (starRingAut (R := ℂ)) g : Matrix (Fin 2) (Fin 2) ℂ) =
      (starRingEnd ℂ (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ)))⁻¹ •
        ((g : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)) := by
  have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (g : Matrix (Fin 2) (Fin 2) ℂ)).1 g.isUnit).ne_zero
  have hinv : g.inv =
      (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ •
        Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul : g.val *
        ((Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ •
          Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    calc g.inv
        = g.inv * 1 := (Matrix.mul_one _).symm
      _ = g.inv * (g.val *
            ((Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ •
              Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℂ))) := by rw [hmul]
      _ = (g.inv * g.val) *
            ((Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ •
              Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [Matrix.mul_assoc]
      _ = (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ •
            Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [g.inv_val, Matrix.one_mul]
  ext i j
  rw [glPinnedTheta_entry]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hinv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [map_mul, map_inv₀, map_neg]

/-- Concrete witness of canonical Whittaker normalization on $\mathrm{GL}_2(\mathbb{C})$ under
conjugate-transpose-inverse $\theta(g) = J_2 (\overline{g}^T)^{-1} J_2^{-1}$: $\theta$ has order
$2$, stabilizes `AutomorphicForm.maxUnipotentSubgroup ℂ 2`, preserves the real-part superdiagonal
character, and fixes a nontrivial right-$U(2)$-invariant spherical Whittaker function $W_0$ with
$W_0(1) = 1$. -/
private theorem exists_gl2_complex_whittaker_theta_witness :
    let θ := glPinnedTheta 2 (starRingAut (R := ℂ))
    (∀ g : GL (Fin 2) ℂ, θ (θ g) = g) ∧
    (∀ u ∈ AutomorphicForm.maxUnipotentSubgroup ℂ 2,
      θ u ∈ AutomorphicForm.maxUnipotentSubgroup ℂ 2) ∧
    (∃ (ψ : AutomorphicForm.maxUnipotentSubgroup ℂ 2 →* ℂ) (W₀ : GL (Fin 2) ℂ → ℂ),
      IsWhittakerFun (AutomorphicForm.maxUnipotentSubgroup ℂ 2) ψ W₀ ∧
      W₀ 1 = 1 ∧
      whittakerThetaIntertwiner θ W₀ = W₀ ∧
      (∀ k : GL (Fin 2) ℂ,
        (k : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 →
        ∀ g : GL (Fin 2) ℂ, W₀ (g * k) = W₀ g) ∧
      ∃ g : GL (Fin 2) ℂ, W₀ g ≠ 1) := by
  dsimp only
  refine ⟨glPinnedTheta_involutive 2 (fun z ↦ by simp),
    fun u hu ↦ glPinnedTheta_mem_upperUnipotent 2 (starRingAut (R := ℂ)) hu, ?_⟩
  let ψ : AutomorphicForm.maxUnipotentSubgroup ℂ 2 →* ℂ :=
    { toFun := fun u ↦ Complex.exp (Complex.I * (((u.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re : ℂ))
      map_one' := by simp
      map_mul' := fun u v ↦ by
        have h01 : (((u * v).1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) =
            (u.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (v.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
          rcases u.2 with ⟨hu1, -, -, -⟩
          rcases v.2 with ⟨hv1, -, -, -⟩
          have hu00 : (u.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by simpa using hu1 0 0 rfl
          have hv11 : (v.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by simpa using hv1 1 1 rfl
          simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
          rw [hu00, hv11, one_mul, mul_one, add_comm]
        rw [h01, Complex.add_re, Complex.ofReal_add, mul_add, Complex.exp_add] }
  let W₀ : GL (Fin 2) ℂ → ℂ := fun g ↦ Complex.exp (Complex.I * ((gl2IwasawaTau g).re : ℂ))
  refine ⟨ψ, W₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro u g
    rcases u.2 with ⟨hu1, hu2, -, -⟩
    have hu00 : (u.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by simpa using hu1 0 0 rfl
    have hu11 : (u.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by simpa using hu1 1 1 rfl
    have hu10 : (u.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hu2 1 0 (by decide)
    have hpos : ((Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
        Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (gl2_bottom_row_normSq_pos g).ne'
    have htau : gl2IwasawaTau ((u : GL (Fin 2) ℂ) * g) =
        (u.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + gl2IwasawaTau g := by
      simp only [gl2IwasawaTau, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        hu00, hu11, hu10, one_mul, zero_mul, zero_add]
      have hns0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
          starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
          (Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) : ℂ) :=
        Complex.mul_conj _
      have hns1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
          starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
          (Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℂ) :=
        Complex.mul_conj _
      field_simp [hpos]
      push_cast
      rw [← hns0, ← hns1]
      ring
    simp only [W₀, ψ, MonoidHom.coe_mk, OneHom.coe_mk, htau, Complex.add_re,
      Complex.ofReal_add, mul_add, Complex.exp_add]
  · simp [W₀, gl2IwasawaTau]
  · ext g
    rw [whittakerThetaIntertwiner_apply]
    have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (g : Matrix (Fin 2) (Fin 2) ℂ)).1 g.isUnit).ne_zero
    have htau : gl2IwasawaTau (glPinnedTheta 2 (starRingAut (R := ℂ)) g) =
        starRingEnd ℂ (gl2IwasawaTau g) := by
      set c : ℂ := (starRingEnd ℂ (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ)))⁻¹
      have hc0 : c ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hdet)
      have hdnC : (Complex.normSq c : ℂ) ≠ 0 := by
        exact_mod_cast mt Complex.normSq_eq_zero.1 hc0
      have hpos : ((Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
          Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (gl2_bottom_row_normSq_pos g).ne'
      have hθm : (glPinnedTheta 2 (starRingAut (R := ℂ)) g : Matrix (Fin 2) (Fin 2) ℂ) =
          c • ((g : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)) :=
        gl2_pinnedTheta_eq_conj_det_inv_smul g
      simp only [gl2IwasawaTau, hθm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        map_div₀, map_add, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
        Complex.normSq_conj]
      have hden_eq :
          ((Complex.normSq c * Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
            Complex.normSq c * Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ) =
          (Complex.normSq c : ℂ) *
            ((Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
              Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hden_eq]
      have hcmul : c * starRingEnd ℂ c = (Complex.normSq c : ℂ) := Complex.mul_conj c
      field_simp [hpos, hdnC]
      rw [← hcmul]
      ring
    simp only [W₀, htau, Complex.conj_re]
  · intro k hk g
    have htau : gl2IwasawaTau (g * k) = gl2IwasawaTau g := by
      have hk00 : (k : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
            starRingEnd ℂ ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
          (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
            starRingEnd ℂ ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
        have h := congrFun (congrFun hk 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have hk01 : (k : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
            starRingEnd ℂ ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
          (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
            starRingEnd ℂ ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 0 := by
        have h := congrFun (congrFun hk 0) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have hk10 : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
            starRingEnd ℂ ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
          (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
            starRingEnd ℂ ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 0 := by
        have h := congrFun (congrFun hk 1) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have hk11 : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
            starRingEnd ℂ ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
          (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
            starRingEnd ℂ ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 1 := by
        have h := congrFun (congrFun hk 1) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have hnum :
          ((g * k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
            starRingEnd ℂ (((g * k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
          ((g * k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
            starRingEnd ℂ (((g * k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
            starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
            starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
        simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
        linear_combination
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
            starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * hk00 +
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
            starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * hk01 +
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
            starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * hk10 +
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
            starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * hk11
      have hden :
          ((Complex.normSq (((g * k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
            Complex.normSq (((g * k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ) =
          ((Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
            Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ) := by
        push_cast
        simp only [← Complex.mul_conj, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
        linear_combination
          (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
            starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * hk00 +
          (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
            starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * hk01 +
          (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
            starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * hk10 +
          (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
            starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * hk11
      simp only [gl2IwasawaTau, hnum, hden]
    simp only [W₀, htau]
  · let gπ : GL (Fin 2) ℂ :=
      { val := Matrix.of ![![1, (Real.pi : ℂ)], ![0, 1]]
        inv := Matrix.of ![![1, -(Real.pi : ℂ)], ![0, 1]]
        val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
        inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
    refine ⟨gπ, ?_⟩
    have htau : gl2IwasawaTau gπ = (Real.pi : ℂ) := by
      simp [gl2IwasawaTau, gπ]
    simp only [W₀, htau, Complex.ofReal_re, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]
    norm_num

/-- Negative sharpness witness: a constant nonzero function fails `IsWhittakerFun` for any
nontrivial additive character on `AutomorphicForm.maxUnipotentSubgroup ℂ 2`. -/
private theorem exists_not_isWhittakerFun_witness :
    ∃ (ψ : AutomorphicForm.maxUnipotentSubgroup ℂ 2 →* ℂ) (W : GL (Fin 2) ℂ → ℂ),
      ¬ IsWhittakerFun (AutomorphicForm.maxUnipotentSubgroup ℂ 2) ψ W := by
  let ψ : AutomorphicForm.maxUnipotentSubgroup ℂ 2 →* ℂ :=
    { toFun := fun u ↦ Complex.exp (Complex.I * (((u.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re : ℂ))
      map_one' := by simp
      map_mul' := fun u v ↦ by
        have h01 : (((u * v).1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) =
            (u.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (v.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
          rcases u.2 with ⟨hu1, -, -, -⟩
          rcases v.2 with ⟨hv1, -, -, -⟩
          have hu00 : (u.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by simpa using hu1 0 0 rfl
          have hv11 : (v.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by simpa using hv1 1 1 rfl
          simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
          rw [hu00, hv11, one_mul, mul_one, add_comm]
        rw [h01, Complex.add_re, Complex.ofReal_add, mul_add, Complex.exp_add] }
  refine ⟨ψ, fun _ ↦ 1, ?_⟩
  intro h
  let uπ : GL (Fin 2) ℂ :=
    { val := Matrix.of ![![1, (Real.pi : ℂ)], ![0, 1]]
      inv := Matrix.of ![![1, -(Real.pi : ℂ)], ![0, 1]]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
  have huπ : uπ ∈ AutomorphicForm.maxUnipotentSubgroup ℂ 2 := by
    rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hji ↦ ?_, fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩ <;>
      (fin_cases i <;> fin_cases j <;> simp_all [uπ])
  have h1 := h ⟨uπ, huπ⟩ 1
  simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, mul_one, uπ, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re,
    mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at h1
  norm_num at h1

end Witnesses

end PaperLib.RepresentationTheory.TwistedTrace
