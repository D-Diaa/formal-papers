module

public import PaperLib.RepresentationTheory.Lie.Lorentz.Basic
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FinCases

/-!
# Restricted Root-Space Decomposition and Distinguished $\mathfrak{sl}_2$-Triple

For $n \ge 2$ (parametrized by `n = m + 1` or `n = d + 2`), this module constructs:

1. **Restricted root-space decomposition** $\mathfrak{so}(n, 1; R) = \mathfrak{g}_{-1} \oplus
   \mathfrak{m} \oplus \mathfrak{a} \oplus \mathfrak{g}_{1}$ with respect to the Cartan subspace
   $\mathfrak{a} = R Y_n$ (using the last boost $Y_{n-1}$ in 0-indexed `Fin n`), where
   $\mathrm{ad}\,Y_n$ acts with eigenvalues $-1, 0, +1$, $\mathfrak{m} \simeq_{\mathrm{Lie}}
   \mathfrak{so}(n-1; R)$, $\dim \mathfrak{g}_{\pm 1} = n - 1$, and the half-sum of positive roots
   is $\rho_n = (n - 1) / 2$.
2. **Distinguished $\mathfrak{sl}_2$-triple and Lie embedding**: for $n = d + 2$ ($n \ge 2$), the
   horocycle generator $U \in \mathfrak{g}_{-1}$, opposite horocycle generator $\tilde{U} \in
   \mathfrak{g}_1$, and Cartan element $2 Y_n$ form an `IsSl2Triple`, inducing a Lie algebra
   embedding $\mathfrak{sl}_2(R) \to_{\mathrm{Lie}} \mathfrak{so}(d+2, 1; R)$, with
   $U^3 = 0$, $\tilde{U}^3 = 0$, and $(\mathrm{ad}\,U)^3 = 0$.
3. **Lie algebra generation**: for $n = d + 2 \ge 2$ and `2` invertible in $R$, the negative root
   space $\mathfrak{g}_{-1}$ together with $\tilde{U}$ generates the entire Lie algebra
   $\mathfrak{so}(d+2, 1; R)$ as a Lie subalgebra.

## Main definitions

- `PaperLib.LieAlgebra.lorentzCartanGen`: the Cartan boost $Y_n$ (last index `Fin.last m`).
- `PaperLib.LieAlgebra.lorentzNegRootMap`, `PaperLib.LieAlgebra.lorentzPosRootMap`,
  `PaperLib.LieAlgebra.lorentzCompactMEmbed`: explicit linear and Lie parametrizations of
  $\mathfrak{g}_{-1}$, $\mathfrak{g}_1$, and $\mathfrak{m}$.
- `PaperLib.LieAlgebra.lorentzNegRootSubspace`, `PaperLib.LieAlgebra.lorentzPosRootSubspace`,
  `PaperLib.LieAlgebra.lorentzCartanSubspace`, `PaperLib.LieAlgebra.lorentzMSubalgebra`: the four
  summands of the restricted root-space decomposition.
- `PaperLib.LieAlgebra.lorentzRootEquiv`: explicit linear equivalence
  $\mathfrak{so}(m+1, 1; R) \simeq_R \mathfrak{g}_{-1} \times \mathfrak{m} \times \mathfrak{a}
  \times \mathfrak{g}_1$.
- `PaperLib.LieAlgebra.lorentzHalfSumRoots`: $\rho_n = (n - 1) / 2$.
- `PaperLib.LieAlgebra.lorentzNilpotentU`, `PaperLib.LieAlgebra.lorentzNilpotentUTilde`: horocycle
  generators $U \in \mathfrak{g}_{-1}$ and $\tilde{U} \in \mathfrak{g}_1$ for $n = d + 2$.
- `PaperLib.LieAlgebra.sl2ToLorentzLieHom`, `PaperLib.LieAlgebra.lorentzSl2Subalgebra`: Lie
  embedding $\mathfrak{sl}_2(R) \to_{\mathrm{Lie}} \mathfrak{so}(d+2, 1; R)$ and its image.

## Main results

- `PaperLib.LieAlgebra.lie_lorentzCartanGen_negRoot`,
  `PaperLib.LieAlgebra.lie_lorentzCartanGen_posRoot`,
  `PaperLib.LieAlgebra.lie_lorentzCartanGen_compactM`: adjoint eigenvalue and centralizer laws
  for $Y_n$ on $\mathfrak{g}_{-1}$, $\mathfrak{g}_1$, and $\mathfrak{m}$.
- `PaperLib.LieAlgebra.lie_lorentzNegRootMap`, `PaperLib.LieAlgebra.lie_lorentzPosRootMap`,
  `PaperLib.LieAlgebra.lie_lorentzNegRootMap_lorentzPosRootMap`: abelianness of
  $\mathfrak{g}_{\pm 1}$ and explicit bracket
  $[\mathfrak{g}_{-1}, \mathfrak{g}_1] \subseteq \mathfrak{m} \oplus \mathfrak{a}$.
- `PaperLib.LieAlgebra.isSl2Triple_lorentz`: `IsSl2Triple` witness for the Lorentz
  $\mathfrak{sl}_2$-triple.
- `PaperLib.LieAlgebra.ad_lorentzNilpotentU_pow_three`: $(\mathrm{ad}\,U)^3 = 0$.
- `PaperLib.LieAlgebra.lieSpan_lorentzNegRoot_union_uTilde`: $\mathfrak{g}_{-1} \cup \{\tilde{U}\}$
  generates $\mathfrak{so}(d+2, 1; R)$ as a Lie subalgebra.

## References

- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, vol. 140,
  Birkhäuser, Boston, 2002. ISBN: 9780817642594.
- S. Helgason, *Groups and Geometric Analysis*, Mathematical Surveys and Monographs, vol. 83,
  American Mathematical Society, Providence, RI, 2000. DOI: 10.1090/surv/083.
-/

public section

open Matrix

namespace PaperLib.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Restricted root-space decomposition $\mathfrak{g} = \mathfrak{g}_{-1} \oplus
\mathfrak{m} \oplus \mathfrak{a} \oplus \mathfrak{g}_1$ -/

section RootSpaceDecomp

variable (m : ℕ) (R : Type*) [CommRing R]

private lemma lorentz_coe_add (X Y : lorentzLieAlgebra (m + 1) R) :
    ((X + Y : lorentzLieAlgebra (m + 1) R) :
        Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R) =
      (X : Matrix _ _ R) + (Y : Matrix _ _ R) :=
  rfl

private lemma lorentz_coe_smul (r : R) (X : lorentzLieAlgebra (m + 1) R) :
    ((r • X : lorentzLieAlgebra (m + 1) R) :
        Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R) =
      r • (X : Matrix _ _ R) :=
  rfl

private lemma lorentz_coe_sum {ι : Type*} (s : Finset ι) (f : ι → lorentzLieAlgebra (m + 1) R)
    (x y : Fin (m + 1) ⊕ Unit) :
    ((∑ i ∈ s, f i : lorentzLieAlgebra (m + 1) R) :
        Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R) x y =
      ∑ i ∈ s, (f i : Matrix _ _ R) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lorentz_coe_add, Matrix.add_apply, ih]

/-- The Cartan boost generator $Y_{m+1} \in \mathfrak{so}(m + 1, 1; R)$ along the last spatial
coordinate `Fin.last m`. -/
@[expose]
def lorentzCartanGen : lorentzLieAlgebra (m + 1) R :=
  lorentzBoostGen (m + 1) R (Fin.last m)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzCartanGen`. -/
theorem lorentzCartanGen_def :
    lorentzCartanGen m R = lorentzBoostGen (m + 1) R (Fin.last m) :=
  rfl

/-- The half-sum of positive restricted roots $\rho_n = (n - 1) / 2$ for $\mathfrak{so}(n, 1)$. -/
@[expose]
noncomputable def lorentzHalfSumRoots (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) / 2

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzHalfSumRoots`. -/
theorem lorentzHalfSumRoots_def (n : ℕ) :
    lorentzHalfSumRoots n = ((n : ℝ) - 1) / 2 :=
  rfl

@[simp, grind =]
theorem lorentzHalfSumRoots_apply (n : ℕ) :
    lorentzHalfSumRoots n = ((n : ℝ) - 1) / 2 :=
  rfl

/-- Linear map parametrizing the negative root space $\mathfrak{g}_{-1} \le
\mathfrak{so}(m + 1, 1; R)$ via $u \in R^m \mapsto \sum_{i < m} u_i (Y_i + \Theta_{m, i})$:
its $(i, \mathrm{last})$ and $(i, \star)$ entries are $u_i$, its $(\mathrm{last}, i)$ entry is
$-u_i$, and its $(\star, i)$ entry is $u_i$, satisfying $[Y_n, X] = -X$. -/
noncomputable def lorentzNegRootMap : (Fin m → R) →ₗ[R] lorentzLieAlgebra (m + 1) R where
  toFun u :=
    ∑ i : Fin m, u i • (lorentzBoostGen (m + 1) R i.castSucc +
      lorentzRotGen (m + 1) R (Fin.last m) i.castSucc)
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzNegRootMap`. -/
theorem lorentzNegRootMap_def (u : Fin m → R) :
    lorentzNegRootMap m R u =
      ∑ i : Fin m, u i • (lorentzBoostGen (m + 1) R i.castSucc +
        lorentzRotGen (m + 1) R (Fin.last m) i.castSucc) := by
  rw [lorentzNegRootMap]; rfl

@[simp, grind =]
theorem lorentzNegRootMap_apply_castSucc_castSucc (u : Fin m → R) (a b : Fin m) :
    (lorentzNegRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl a.castSucc) (Sum.inl b.castSucc) = 0 := by
  rw [lorentzNegRootMap_def, lorentz_coe_sum]
  simp [lorentz_coe_add, Fin.castSucc_ne_last]

@[simp, grind =]
theorem lorentzNegRootMap_apply_castSucc_last (u : Fin m → R) (a : Fin m) :
    (lorentzNegRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl a.castSucc) (Sum.inl (Fin.last m)) = u a := by
  rw [lorentzNegRootMap_def, lorentz_coe_sum]
  simp [lorentz_coe_add, Fin.castSucc_ne_last]

@[simp, grind =]
theorem lorentzNegRootMap_apply_last_castSucc (u : Fin m → R) (b : Fin m) :
    (lorentzNegRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl (Fin.last m)) (Sum.inl b.castSucc) = -u b := by
  rw [lorentzNegRootMap_def, lorentz_coe_sum]
  simp [lorentz_coe_add, (Fin.castSucc_ne_last _).symm]

@[simp, grind =]
theorem lorentzNegRootMap_apply_last_last (u : Fin m → R) :
    (lorentzNegRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl (Fin.last m)) (Sum.inl (Fin.last m)) = 0 := by
  rw [lorentzNegRootMap_def, lorentz_coe_sum]
  simp [lorentz_coe_add]

@[simp, grind =]
theorem lorentzNegRootMap_apply_castSucc_inr (u : Fin m → R) (a : Fin m) (v : Unit) :
    (lorentzNegRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl a.castSucc) (Sum.inr v) = u a := by
  rw [lorentzNegRootMap_def, lorentz_coe_sum]
  simp [lorentz_coe_add]

@[simp, grind =]
theorem lorentzNegRootMap_apply_last_inr (u : Fin m → R) (v : Unit) :
    (lorentzNegRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl (Fin.last m)) (Sum.inr v) = 0 := by
  rw [lorentzNegRootMap_def, lorentz_coe_sum]
  simp [lorentz_coe_add, (Fin.castSucc_ne_last _).symm]

@[simp, grind =]
theorem lorentzNegRootMap_apply_inr_castSucc (u : Fin m → R) (v : Unit) (b : Fin m) :
    (lorentzNegRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inr v) (Sum.inl b.castSucc) = u b := by
  rw [lorentzNegRootMap_def, lorentz_coe_sum]
  simp [lorentz_coe_add]

@[simp, grind =]
theorem lorentzNegRootMap_apply_inr_last (u : Fin m → R) (v : Unit) :
    (lorentzNegRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inr v) (Sum.inl (Fin.last m)) = 0 := by
  rw [lorentzNegRootMap_def, lorentz_coe_sum]
  simp [lorentz_coe_add, (Fin.castSucc_ne_last _).symm]

@[simp, grind =]
theorem lorentzNegRootMap_apply_inr_inr (u : Fin m → R) (v w : Unit) :
    (lorentzNegRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inr v) (Sum.inr w) = 0 := by
  rw [lorentzNegRootMap_def, lorentz_coe_sum]
  simp [lorentz_coe_add]

/-- Linear map parametrizing the positive root space $\mathfrak{g}_{1} \le
\mathfrak{so}(m + 1, 1; R)$ via $u \in R^m \mapsto \sum_{i < m} u_i (Y_i - \Theta_{m, i})$,
satisfying $[Y_n, X] = X$. -/
noncomputable def lorentzPosRootMap : (Fin m → R) →ₗ[R] lorentzLieAlgebra (m + 1) R where
  toFun u :=
    ∑ i : Fin m, u i • (lorentzBoostGen (m + 1) R i.castSucc -
      lorentzRotGen (m + 1) R (Fin.last m) i.castSucc)
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzPosRootMap`. -/
theorem lorentzPosRootMap_def (u : Fin m → R) :
    lorentzPosRootMap m R u =
      ∑ i : Fin m, u i • (lorentzBoostGen (m + 1) R i.castSucc -
        lorentzRotGen (m + 1) R (Fin.last m) i.castSucc) := by
  rw [lorentzPosRootMap]; rfl

@[simp, grind =]
theorem lorentzPosRootMap_apply_castSucc_castSucc (u : Fin m → R) (a b : Fin m) :
    (lorentzPosRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl a.castSucc) (Sum.inl b.castSucc) = 0 := by
  rw [lorentzPosRootMap_def, lorentz_coe_sum]
  simp [Fin.castSucc_ne_last]

@[simp, grind =]
theorem lorentzPosRootMap_apply_castSucc_last (u : Fin m → R) (a : Fin m) :
    (lorentzPosRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl a.castSucc) (Sum.inl (Fin.last m)) = -u a := by
  rw [lorentzPosRootMap_def, lorentz_coe_sum]
  simp [Fin.castSucc_ne_last]

@[simp, grind =]
theorem lorentzPosRootMap_apply_last_castSucc (u : Fin m → R) (b : Fin m) :
    (lorentzPosRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl (Fin.last m)) (Sum.inl b.castSucc) = u b := by
  rw [lorentzPosRootMap_def, lorentz_coe_sum]
  simp [(Fin.castSucc_ne_last _).symm]

@[simp, grind =]
theorem lorentzPosRootMap_apply_last_last (u : Fin m → R) :
    (lorentzPosRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl (Fin.last m)) (Sum.inl (Fin.last m)) = 0 := by
  rw [lorentzPosRootMap_def, lorentz_coe_sum]
  simp

@[simp, grind =]
theorem lorentzPosRootMap_apply_castSucc_inr (u : Fin m → R) (a : Fin m) (v : Unit) :
    (lorentzPosRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl a.castSucc) (Sum.inr v) = u a := by
  rw [lorentzPosRootMap_def, lorentz_coe_sum]
  simp

@[simp, grind =]
theorem lorentzPosRootMap_apply_last_inr (u : Fin m → R) (v : Unit) :
    (lorentzPosRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl (Fin.last m)) (Sum.inr v) = 0 := by
  rw [lorentzPosRootMap_def, lorentz_coe_sum]
  simp [(Fin.castSucc_ne_last _).symm]

@[simp, grind =]
theorem lorentzPosRootMap_apply_inr_castSucc (u : Fin m → R) (v : Unit) (b : Fin m) :
    (lorentzPosRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inr v) (Sum.inl b.castSucc) = u b := by
  rw [lorentzPosRootMap_def, lorentz_coe_sum]
  simp

@[simp, grind =]
theorem lorentzPosRootMap_apply_inr_last (u : Fin m → R) (v : Unit) :
    (lorentzPosRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inr v) (Sum.inl (Fin.last m)) = 0 := by
  rw [lorentzPosRootMap_def, lorentz_coe_sum]
  simp [(Fin.castSucc_ne_last _).symm]

@[simp, grind =]
theorem lorentzPosRootMap_apply_inr_inr (u : Fin m → R) (v w : Unit) :
    (lorentzPosRootMap m R u : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inr v) (Sum.inr w) = 0 := by
  rw [lorentzPosRootMap_def, lorentz_coe_sum]
  simp

/-- Embedding $\mathfrak{so}(m; R) \hookrightarrow \mathfrak{so}(m + 1, 1; R)$ onto the compact
centralizer $\mathfrak{m} = Z_{\mathfrak{l}}(\mathfrak{a})$ acting on the first $m$ coordinates. -/
@[expose]
def lorentzCompactMEmbed :
    LieAlgebra.Orthogonal.so (Fin m) R →ₗ⁅R⁆ lorentzLieAlgebra (m + 1) R where
  toFun A :=
    lorentzCompactEmbed (m + 1) R
      ⟨Matrix.of fun i j ↦
        if hi : i.1 < m then if hj : j.1 < m then (A : Matrix (Fin m) (Fin m) R) ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else 0
        else 0, by
        rw [LieAlgebra.Orthogonal.mem_so]
        have hA := (LieAlgebra.Orthogonal.mem_so (Fin m) R A).mp A.2
        ext i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · simp only [hi, hj, ↓reduceDIte]
          exact congrFun (congrFun hA ⟨i.1, hi⟩) ⟨j.1, hj⟩
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]⟩
  map_add' A B := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;>
        simp [hi, hj]
    · simp
    · simp
    · simp
  map_smul' r A := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;>
        simp [hi, hj]
    · simp
    · simp
    · simp
  map_lie' {A B} := by
    ext x y
    change _ = ((lorentzCompactEmbed (m + 1) R _).1 * (lorentzCompactEmbed (m + 1) R _).1 -
      (lorentzCompactEmbed (m + 1) R _).1 * (lorentzCompactEmbed (m + 1) R _).1) x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · simp only [lorentzCompactEmbed_apply_inl_inl, Matrix.of_apply, Matrix.sub_apply,
        Matrix.mul_apply, Fintype.sum_sum_type, lorentzCompactEmbed_apply_inl_inr,
        lorentzCompactEmbed_apply_inr_inl, mul_zero, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, add_zero]
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · simp only [hi, hj, ↓reduceDIte, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt,
          Fin.val_last, lt_self_iff_false, mul_zero, add_zero]
        rfl
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]

@[simp, grind =]
theorem lorentzCompactMEmbed_apply_castSucc_castSucc
    (A : LieAlgebra.Orthogonal.so (Fin m) R) (a b : Fin m) :
    (lorentzCompactMEmbed m R A : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl a.castSucc) (Sum.inl b.castSucc) = (A : Matrix (Fin m) (Fin m) R) a b := by
  simp [lorentzCompactMEmbed]

@[simp, grind =]
theorem lorentzCompactMEmbed_apply_castSucc_last
    (A : LieAlgebra.Orthogonal.so (Fin m) R) (a : Fin m) :
    (lorentzCompactMEmbed m R A : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl a.castSucc) (Sum.inl (Fin.last m)) = 0 := by
  simp [lorentzCompactMEmbed]

@[simp, grind =]
theorem lorentzCompactMEmbed_apply_last_castSucc
    (A : LieAlgebra.Orthogonal.so (Fin m) R) (b : Fin m) :
    (lorentzCompactMEmbed m R A : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl (Fin.last m)) (Sum.inl b.castSucc) = 0 := by
  simp [lorentzCompactMEmbed]

@[simp, grind =]
theorem lorentzCompactMEmbed_apply_last_last
    (A : LieAlgebra.Orthogonal.so (Fin m) R) :
    (lorentzCompactMEmbed m R A : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl (Fin.last m)) (Sum.inl (Fin.last m)) = 0 := by
  simp [lorentzCompactMEmbed]

@[simp, grind =]
theorem lorentzCompactMEmbed_apply_inl_inr
    (A : LieAlgebra.Orthogonal.so (Fin m) R) (i : Fin (m + 1)) (u : Unit) :
    (lorentzCompactMEmbed m R A : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inl i) (Sum.inr u) = 0 :=
  rfl

@[simp, grind =]
theorem lorentzCompactMEmbed_apply_inr_inl
    (A : LieAlgebra.Orthogonal.so (Fin m) R) (u : Unit) (j : Fin (m + 1)) :
    (lorentzCompactMEmbed m R A : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inr u) (Sum.inl j) = 0 :=
  rfl

@[simp, grind =]
theorem lorentzCompactMEmbed_apply_inr_inr
    (A : LieAlgebra.Orthogonal.so (Fin m) R) (v w : Unit) :
    (lorentzCompactMEmbed m R A : Matrix (Fin (m + 1) ⊕ Unit) (Fin (m + 1) ⊕ Unit) R)
      (Sum.inr v) (Sum.inr w) = 0 :=
  rfl

/-- The negative root space $\mathfrak{g}_{-1} \le \mathfrak{so}(m + 1, 1; R)$. -/
@[expose]
noncomputable def lorentzNegRootSubspace : Submodule R (lorentzLieAlgebra (m + 1) R) :=
  LinearMap.range (lorentzNegRootMap m R)

/-- The positive root space $\mathfrak{g}_1 \le \mathfrak{so}(m + 1, 1; R)$. -/
@[expose]
noncomputable def lorentzPosRootSubspace : Submodule R (lorentzLieAlgebra (m + 1) R) :=
  LinearMap.range (lorentzPosRootMap m R)

/-- The Cartan subspace $\mathfrak{a} = R Y_{m+1} \le \mathfrak{so}(m + 1, 1; R)$. -/
@[expose]
def lorentzCartanSubspace : Submodule R (lorentzLieAlgebra (m + 1) R) :=
  Submodule.span R {lorentzCartanGen m R}

/-- The compact centralizer $\mathfrak{m} = Z_{\mathfrak{l}}(\mathfrak{a}) \simeq \mathfrak{so}(m;
R)$ inside $\mathfrak{so}(m + 1, 1; R)$. -/
@[expose]
def lorentzMSubalgebra : LieSubalgebra R (lorentzLieAlgebra (m + 1) R) :=
  (lorentzCompactMEmbed m R).range

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzNegRootSubspace`. -/
theorem lorentzNegRootSubspace_def :
    lorentzNegRootSubspace m R = LinearMap.range (lorentzNegRootMap m R) :=
  rfl

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzPosRootSubspace`. -/
theorem lorentzPosRootSubspace_def :
    lorentzPosRootSubspace m R = LinearMap.range (lorentzPosRootMap m R) :=
  rfl

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzCartanSubspace`. -/
theorem lorentzCartanSubspace_def :
    lorentzCartanSubspace m R = Submodule.span R {lorentzCartanGen m R} :=
  rfl

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzMSubalgebra`. -/
theorem lorentzMSubalgebra_def :
    lorentzMSubalgebra m R = (lorentzCompactMEmbed m R).range :=
  rfl

/-- Eigenvalue equation $[Y_n, X] = -X$ on $\mathfrak{g}_{-1}$. -/
theorem lie_lorentzCartanGen_negRoot (u : Fin m → R) :
    ⁅lorentzCartanGen m R, lorentzNegRootMap m R u⁆ = -lorentzNegRootMap m R u := by
  rw [lorentzCartanGen, lorentzNegRootMap_def, lie_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lie_smul, lie_add, lie_lorentzBoostGen, ← lie_skew (lorentzBoostGen (m + 1) R (Fin.last m)),
    lie_lorentzRotGen_lorentzBoostGen]
  simp [(Fin.castSucc_ne_last _).symm, smul_neg, add_comm]

/-- Eigenvalue equation $[Y_n, X] = X$ on $\mathfrak{g}_1$. -/
theorem lie_lorentzCartanGen_posRoot (u : Fin m → R) :
    ⁅lorentzCartanGen m R, lorentzPosRootMap m R u⁆ = lorentzPosRootMap m R u := by
  rw [lorentzCartanGen, lorentzPosRootMap_def, lie_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lie_smul, lie_sub, lie_lorentzBoostGen, ← lie_skew (lorentzBoostGen (m + 1) R (Fin.last m)),
    lie_lorentzRotGen_lorentzBoostGen]
  simp [(Fin.castSucc_ne_last _).symm, sub_eq_add_neg, add_comm]

/-- Centralizer equation $[Y_n, M] = 0$ for $M \in \mathfrak{m}$. -/
theorem lie_lorentzCartanGen_compactM (A : LieAlgebra.Orthogonal.so (Fin m) R) :
    ⁅lorentzCartanGen m R, lorentzCompactMEmbed m R A⁆ = 0 := by
  ext x y
  change ((lorentzCartanGen m R).1 * (lorentzCompactMEmbed m R A).1 -
    (lorentzCompactMEmbed m R A).1 * (lorentzCartanGen m R).1) x y = 0
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, lorentzCartanGen]
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, lorentzCartanGen, Fin.castSucc_ne_last]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, lorentzCartanGen, Fin.castSucc_ne_last]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, lorentzCartanGen]

/-- The negative root space $\mathfrak{g}_{-1}$ is abelian: $[X, Y] = 0$ for $X, Y \in
\mathfrak{g}_{-1}$. -/
theorem lie_lorentzNegRootMap (u v : Fin m → R) :
    ⁅lorentzNegRootMap m R u, lorentzNegRootMap m R v⁆ = 0 := by
  ext x y
  change ((lorentzNegRootMap m R u).1 * (lorentzNegRootMap m R v).1 -
    (lorentzNegRootMap m R v).1 * (lorentzNegRootMap m R u).1) x y = 0
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, mul_comm]
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, mul_comm]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, mul_comm]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, mul_comm]

/-- The positive root space $\mathfrak{g}_1$ is abelian: $[X, Y] = 0$ for $X, Y \in
\mathfrak{g}_1$. -/
theorem lie_lorentzPosRootMap (u v : Fin m → R) :
    ⁅lorentzPosRootMap m R u, lorentzPosRootMap m R v⁆ = 0 := by
  ext x y
  change ((lorentzPosRootMap m R u).1 * (lorentzPosRootMap m R v).1 -
    (lorentzPosRootMap m R v).1 * (lorentzPosRootMap m R u).1) x y = 0
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, mul_comm]
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, mul_comm]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, mul_comm]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, mul_comm]

/-- Explicit bracket $[\mathfrak{g}_{-1}, \mathfrak{g}_1] \subseteq \mathfrak{m} \oplus
\mathfrak{a}$: for $u, v \in R^m$,
$[X_-(u), X_+(v)] = -2 \langle u, v \rangle Y_n + 2 \iota_{\mathfrak{m}}(u v^{\mathsf{T}} -
v u^{\mathsf{T}})$. -/
theorem lie_lorentzNegRootMap_lorentzPosRootMap (u v : Fin m → R) :
    ⁅lorentzNegRootMap m R u, lorentzPosRootMap m R v⁆ =
      (-(2 : R) * ∑ i : Fin m, u i * v i) • lorentzCartanGen m R +
        lorentzCompactMEmbed m R
          ⟨Matrix.of fun a b ↦ (2 : R) * (u a * v b - v a * u b), by
            rw [LieAlgebra.Orthogonal.mem_so]
            ext a b
            simp [Matrix.of_apply]; ring⟩ := by
  ext x y
  change ((lorentzNegRootMap m R u).1 * (lorentzPosRootMap m R v).1 -
    (lorentzPosRootMap m R v).1 * (lorentzNegRootMap m R u).1) x y = _
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, mul_comm,
        lorentz_coe_add, lorentzCartanGen]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentz_coe_add, lorentzCartanGen]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentz_coe_add, lorentzCartanGen]
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentzNegRootMap_apply_castSucc_castSucc, lorentzPosRootMap_apply_castSucc_castSucc,
        mul_zero, Finset.sum_const_zero, zero_add, lorentzNegRootMap_apply_castSucc_last,
        lorentzPosRootMap_apply_last_castSucc, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, lorentzNegRootMap_apply_castSucc_inr,
        lorentzPosRootMap_apply_inr_castSucc, lorentzPosRootMap_apply_castSucc_last,
        lorentzNegRootMap_apply_last_castSucc, lorentzPosRootMap_apply_castSucc_inr,
        lorentzNegRootMap_apply_inr_castSucc, lorentz_coe_add, lorentz_coe_smul,
        Matrix.add_apply, Matrix.smul_apply, lorentzCartanGen, lorentzBoostGen_apply_inl_inl,
        smul_zero, lorentzCompactMEmbed_apply_castSucc_castSucc, Matrix.of_apply]
      ring
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentzNegRootMap_apply_last_castSucc, lorentzPosRootMap_apply_castSucc_inr,
        lorentzNegRootMap_apply_last_last, lorentzPosRootMap_apply_last_inr, mul_zero, add_zero,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        lorentzNegRootMap_apply_last_inr, lorentzPosRootMap_apply_inr_inr,
        lorentzPosRootMap_apply_last_castSucc, lorentzNegRootMap_apply_castSucc_inr,
        lorentzPosRootMap_apply_last_last, lorentzNegRootMap_apply_last_inr,
        lorentzPosRootMap_apply_last_inr, lorentzNegRootMap_apply_inr_inr, lorentz_coe_add,
        lorentz_coe_smul, Matrix.add_apply, Matrix.smul_apply, lorentzCartanGen,
        lorentzBoostGen_apply_inl_inr, ↓reduceIte, smul_eq_mul, mul_one,
        lorentzCompactMEmbed_apply_inl_inr, Finset.sum_neg_distrib, neg_mul]
      have hcomm : ∑ x : Fin m, v x * u x = ∑ x : Fin m, u x * v x :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hcomm]; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentz_coe_add, lorentzCartanGen, Fin.castSucc_ne_last]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentzNegRootMap_apply_inr_castSucc, lorentzPosRootMap_apply_castSucc_last,
        lorentzNegRootMap_apply_inr_last, lorentzPosRootMap_apply_last_last, mul_zero, add_zero,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        lorentzNegRootMap_apply_inr_inr, lorentzPosRootMap_apply_inr_last,
        lorentzPosRootMap_apply_inr_castSucc, lorentzNegRootMap_apply_castSucc_last,
        lorentzPosRootMap_apply_inr_last, lorentzNegRootMap_apply_last_last,
        lorentzPosRootMap_apply_inr_inr, lorentzNegRootMap_apply_inr_last, lorentz_coe_add,
        lorentz_coe_smul, Matrix.add_apply, Matrix.smul_apply, lorentzCartanGen,
        lorentzBoostGen_apply_inr_inl, ↓reduceIte, smul_eq_mul, mul_one,
        lorentzCompactMEmbed_apply_inr_inl, mul_neg, Finset.sum_neg_distrib]
      have hcomm : ∑ x : Fin m, v x * u x = ∑ x : Fin m, u x * v x :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hcomm]; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentz_coe_add, lorentzCartanGen, Fin.castSucc_ne_last]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, mul_comm,
      lorentz_coe_add, lorentzCartanGen]

/-- Bracket of $\mathfrak{m}$ with $\mathfrak{g}_{-1}$: $[\iota_{\mathfrak{m}}(A), X_-(u)] =
X_-(A u)$. -/
theorem lie_lorentzCompactMEmbed_negRoot (A : LieAlgebra.Orthogonal.so (Fin m) R) (u : Fin m → R) :
    ⁅lorentzCompactMEmbed m R A, lorentzNegRootMap m R u⁆ =
      lorentzNegRootMap m R (Matrix.mulVec (A : Matrix (Fin m) (Fin m) R) u) := by
  have hA := (LieAlgebra.Orthogonal.mem_so (Fin m) R A).mp A.2
  ext x y
  change ((lorentzCompactMEmbed m R A).1 * (lorentzNegRootMap m R u).1 -
    (lorentzNegRootMap m R u).1 * (lorentzCompactMEmbed m R A).1) x y = _
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentzCompactMEmbed_apply_last_castSucc, lorentzNegRootMap_apply_castSucc_castSucc,
        mul_zero, Finset.sum_const_zero, lorentzCompactMEmbed_apply_last_last,
        lorentzNegRootMap_apply_last_castSucc, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, lorentzCompactMEmbed_apply_inl_inr,
        lorentzNegRootMap_apply_inr_castSucc, add_zero,
        lorentzCompactMEmbed_apply_castSucc_castSucc, lorentzCompactMEmbed_apply_last_castSucc,
        lorentzNegRootMap_apply_last_inr, lorentzCompactMEmbed_apply_inr_inl,
        Matrix.mulVec, dotProduct]
      have hsum : ∑ k : Fin m, -u k * (A : Matrix (Fin m) (Fin m) R) k b =
          ∑ k : Fin m, (A : Matrix (Fin m) (Fin m) R) b k * u k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkb := congrFun (congrFun hA b) k
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hkb
        rw [hkb]; ring
      rw [hsum]; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        Matrix.mulVec, dotProduct]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        Matrix.mulVec, dotProduct]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentzCompactMEmbed_apply_inr_inl, zero_mul, Finset.sum_const_zero, Finset.univ_unique,
        PUnit.default_eq_unit, lorentzCompactMEmbed_apply_inr_inr, add_zero,
        zero_sub, lorentzNegRootMap_apply_inr_castSucc,
        lorentzCompactMEmbed_apply_castSucc_castSucc, lorentzNegRootMap_apply_inr_last,
        lorentzCompactMEmbed_apply_last_castSucc, mul_zero, lorentzNegRootMap_apply_inr_inr,
        Matrix.mulVec, dotProduct]
      have hsum : ∑ k : Fin m, u k * (A : Matrix (Fin m) (Fin m) R) k b =
          -∑ k : Fin m, (A : Matrix (Fin m) (Fin m) R) b k * u k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkb := congrFun (congrFun hA b) k
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hkb
        rw [hkb]; ring
      rw [hsum, neg_neg]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Bracket of $\mathfrak{m}$ with $\mathfrak{g}_1$: $[\iota_{\mathfrak{m}}(A), X_+(u)] =
X_+(A u)$. -/
theorem lie_lorentzCompactMEmbed_posRoot (A : LieAlgebra.Orthogonal.so (Fin m) R) (u : Fin m → R) :
    ⁅lorentzCompactMEmbed m R A, lorentzPosRootMap m R u⁆ =
      lorentzPosRootMap m R (Matrix.mulVec (A : Matrix (Fin m) (Fin m) R) u) := by
  have hA := (LieAlgebra.Orthogonal.mem_so (Fin m) R A).mp A.2
  ext x y
  change ((lorentzCompactMEmbed m R A).1 * (lorentzPosRootMap m R u).1 -
    (lorentzPosRootMap m R u).1 * (lorentzCompactMEmbed m R A).1) x y = _
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentzCompactMEmbed_apply_last_castSucc, lorentzPosRootMap_apply_castSucc_castSucc,
        mul_zero, Finset.sum_const_zero, lorentzCompactMEmbed_apply_last_last,
        lorentzPosRootMap_apply_last_castSucc, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, lorentzCompactMEmbed_apply_inl_inr,
        lorentzPosRootMap_apply_inr_castSucc, add_zero,
        lorentzCompactMEmbed_apply_castSucc_castSucc, lorentzCompactMEmbed_apply_last_castSucc,
        lorentzPosRootMap_apply_last_inr, lorentzCompactMEmbed_apply_inr_inl,
        Matrix.mulVec, dotProduct]
      have hsum : ∑ k : Fin m, u k * (A : Matrix (Fin m) (Fin m) R) k b =
          -∑ k : Fin m, (A : Matrix (Fin m) (Fin m) R) b k * u k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkb := congrFun (congrFun hA b) k
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hkb
        rw [hkb]; ring
      rw [hsum]; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        Matrix.mulVec, dotProduct]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        lorentzCompactMEmbed_apply_inr_inl, zero_mul, Finset.sum_const_zero, Finset.univ_unique,
        PUnit.default_eq_unit, lorentzCompactMEmbed_apply_inr_inr, add_zero,
        zero_sub, lorentzPosRootMap_apply_inr_castSucc,
        lorentzCompactMEmbed_apply_castSucc_castSucc, lorentzPosRootMap_apply_inr_last,
        lorentzCompactMEmbed_apply_last_castSucc, mul_zero, lorentzPosRootMap_apply_inr_inr,
        Matrix.mulVec, dotProduct]
      have hsum : ∑ k : Fin m, u k * (A : Matrix (Fin m) (Fin m) R) k b =
          -∑ k : Fin m, (A : Matrix (Fin m) (Fin m) R) b k * u k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkb := congrFun (congrFun hA b) k
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hkb
        rw [hkb]; ring
      rw [hsum, neg_neg]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Lie algebra equivalence $\mathfrak{m} \simeq_{\mathrm{Lie}} \mathfrak{so}(m; R)$. -/
@[expose]
noncomputable def lorentzMEquivSo :
    lorentzMSubalgebra m R ≃ₗ⁅R⁆ LieAlgebra.Orthogonal.so (Fin m) R :=
  (LieEquiv.ofInjective (lorentzCompactMEmbed m R) fun A B hAB ↦ by
    ext a b
    have h := congrFun (congrFun (congrArg Subtype.val hAB)
      (Sum.inl a.castSucc)) (Sum.inl b.castSucc)
    simpa using h).symm

/-- Linear equivalence $\mathfrak{g}_{-1} \simeq_R R^m$. -/
@[expose]
noncomputable def lorentzNegRootEquiv : lorentzNegRootSubspace m R ≃ₗ[R] (Fin m → R) :=
  (LinearEquiv.ofInjective (lorentzNegRootMap m R) fun u v huv ↦ by
    funext a
    have h := congrFun (congrFun (congrArg Subtype.val huv)
      (Sum.inl a.castSucc)) (Sum.inr ())
    simpa using h).symm

/-- Linear equivalence $\mathfrak{g}_1 \simeq_R R^m$. -/
@[expose]
noncomputable def lorentzPosRootEquiv : lorentzPosRootSubspace m R ≃ₗ[R] (Fin m → R) :=
  (LinearEquiv.ofInjective (lorentzPosRootMap m R) fun u v huv ↦ by
    funext a
    have h := congrFun (congrFun (congrArg Subtype.val huv)
      (Sum.inl a.castSucc)) (Sum.inr ())
    simpa using h).symm

/-- Restricted root-space decomposition $\mathfrak{so}(m + 1, 1; R) \simeq_R R^m \times
\mathfrak{so}(m; R) \times R \times R^m$ corresponding to
$\mathfrak{g} = \mathfrak{g}_{-1} \oplus \mathfrak{m} \oplus \mathfrak{a} \oplus \mathfrak{g}_1$
when `2` is invertible. -/
noncomputable def lorentzRootEquiv [Invertible (2 : R)] :
    lorentzLieAlgebra (m + 1) R ≃ₗ[R]
      (Fin m → R) × LieAlgebra.Orthogonal.so (Fin m) R × R × (Fin m → R) where
  toFun X :=
    (fun a ↦ ⅟(2 : R) * (X.1 (Sum.inl a.castSucc) (Sum.inr ()) +
        X.1 (Sum.inl a.castSucc) (Sum.inl (Fin.last m))),
     ⟨Matrix.of fun a b ↦ X.1 (Sum.inl a.castSucc) (Sum.inl b.castSucc), by
        rw [LieAlgebra.Orthogonal.mem_so]
        have hX := (mem_lorentzLieAlgebra_iff_entries (m + 1) R X.1).mp X.2
        ext a b
        exact eq_neg_of_add_eq_zero_left (hX.1 a.castSucc b.castSucc)⟩,
     X.1 (Sum.inl (Fin.last m)) (Sum.inr ()),
     fun a ↦ ⅟(2 : R) * (X.1 (Sum.inl a.castSucc) (Sum.inr ()) -
        X.1 (Sum.inl a.castSucc) (Sum.inl (Fin.last m))))
  map_add' X Y := by
    refine Prod.ext (funext fun a ↦ by simp [lorentz_coe_add, mul_add]; ring)
      (Prod.ext (by ext a b; simp [lorentz_coe_add]) (Prod.ext (by simp [lorentz_coe_add])
        (funext fun a ↦ by simp [lorentz_coe_add, mul_add]; ring)))
  map_smul' r X := by
    refine Prod.ext (funext fun a ↦ by simp; ring)
      (Prod.ext (by ext a b; simp) (Prod.ext (by simp)
        (funext fun a ↦ by simp; ring)))
  invFun q :=
    lorentzNegRootMap m R q.1 + lorentzCompactMEmbed m R q.2.1 +
      q.2.2.1 • lorentzCartanGen m R + lorentzPosRootMap m R q.2.2.2
  left_inv X := by
    have hX := (mem_lorentzLieAlgebra_iff_entries (m + 1) R X.1).mp X.2
    have hdiag := diag_eq_zero_of_mem_lorentzLieAlgebra (m + 1) R X.2
    have htwo : ∀ a b : R, ⅟(2 : R) * (a + b) + ⅟(2 : R) * (a - b) = a := fun a b ↦ by
      rw [← mul_add, show (a + b) + (a - b) = (2 : R) * a by ring, ← mul_assoc,
        invOf_mul_self, one_mul]
    have htwo' : ∀ a b : R, ⅟(2 : R) * (a + b) - ⅟(2 : R) * (a - b) = b := fun a b ↦ by
      rw [← mul_sub, show (a + b) - (a - b) = (2 : R) * b by ring, ← mul_assoc,
        invOf_mul_self, one_mul]
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simpa [lorentz_coe_add, lorentzCartanGen] using
          (hdiag (Sum.inl (Fin.last m))).symm
      · simp only [lorentz_coe_add, lorentz_coe_smul, Matrix.add_apply, Matrix.smul_apply,
          lorentzNegRootMap_apply_last_castSucc, lorentzCompactMEmbed_apply_last_castSucc,
          lorentzCartanGen, lorentzBoostGen_apply_inl_inl, smul_zero, add_zero,
          lorentzPosRootMap_apply_last_castSucc]
        rw [neg_add_eq_sub, show ⅟(2 : R) * (X.1 (Sum.inl b.castSucc) (Sum.inr ()) -
            X.1 (Sum.inl b.castSucc) (Sum.inl (Fin.last m))) -
          ⅟(2 : R) * (X.1 (Sum.inl b.castSucc) (Sum.inr ()) +
            X.1 (Sum.inl b.castSucc) (Sum.inl (Fin.last m))) =
          -(⅟(2 : R) * (X.1 (Sum.inl b.castSucc) (Sum.inr ()) +
            X.1 (Sum.inl b.castSucc) (Sum.inl (Fin.last m))) -
          ⅟(2 : R) * (X.1 (Sum.inl b.castSucc) (Sum.inr ()) -
            X.1 (Sum.inl b.castSucc) (Sum.inl (Fin.last m)))) by ring, htwo']
        exact eq_neg_of_add_eq_zero_left (hX.1 b.castSucc (Fin.last m)) |>.symm
      · simp only [lorentz_coe_add, lorentz_coe_smul, Matrix.add_apply, Matrix.smul_apply,
          lorentzNegRootMap_apply_castSucc_last, lorentzCompactMEmbed_apply_castSucc_last,
          lorentzCartanGen, lorentzBoostGen_apply_inl_inl, smul_zero, add_zero,
          lorentzPosRootMap_apply_castSucc_last, ← sub_eq_add_neg]
        exact htwo' _ _
      · simp [lorentz_coe_add, lorentzCartanGen]
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i
      · simp [lorentz_coe_add, lorentzCartanGen]
      · simp only [lorentz_coe_add, lorentz_coe_smul, Matrix.add_apply, Matrix.smul_apply,
          lorentzNegRootMap_apply_castSucc_inr, lorentzCompactMEmbed_apply_inl_inr, add_zero,
          lorentzCartanGen, lorentzBoostGen_apply_inl_inr, Fin.castSucc_ne_last, ↓reduceIte,
          smul_zero, lorentzPosRootMap_apply_castSucc_inr]
        exact htwo _ _
    · refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simpa [lorentz_coe_add, lorentzCartanGen] using
          (hX.2.1 (Fin.last m)).symm
      · simp only [lorentz_coe_add, lorentz_coe_smul, Matrix.add_apply, Matrix.smul_apply,
          lorentzNegRootMap_apply_inr_castSucc, lorentzCompactMEmbed_apply_inr_inl, add_zero,
          lorentzCartanGen, lorentzBoostGen_apply_inr_inl, Fin.castSucc_ne_last, ↓reduceIte,
          smul_zero, lorentzPosRootMap_apply_inr_castSucc]
        rw [htwo, hX.2.1 b.castSucc]
    · simpa [lorentz_coe_add, lorentzCartanGen] using (hdiag (Sum.inr ())).symm
  right_inv q := by
    rcases q with ⟨u, A, c, v⟩
    have h2 : ∀ a b : R, ⅟(2 : R) * (a + b + (a - b)) = a := fun a b ↦ by
      rw [show a + b + (a - b) = (2 : R) * a by ring, ← mul_assoc, invOf_mul_self, one_mul]
    have h2' : ∀ a b : R, ⅟(2 : R) * (a + b - (a - b)) = b := fun a b ↦ by
      rw [show a + b - (a - b) = (2 : R) * b by ring, ← mul_assoc, invOf_mul_self, one_mul]
    refine Prod.ext (funext fun a ↦ ?_) (Prod.ext ?_ (Prod.ext ?_ (funext fun a ↦ ?_)))
    · simp only [lorentz_coe_add, lorentz_coe_smul, Matrix.add_apply, Matrix.smul_apply,
        lorentzNegRootMap_apply_castSucc_inr, lorentzCompactMEmbed_apply_inl_inr, add_zero,
        lorentzCartanGen, lorentzBoostGen_apply_inl_inr, Fin.castSucc_ne_last, ↓reduceIte,
        smul_zero, lorentzPosRootMap_apply_castSucc_inr, lorentzNegRootMap_apply_castSucc_last,
        lorentzCompactMEmbed_apply_castSucc_last, lorentzBoostGen_apply_inl_inl,
        lorentzPosRootMap_apply_castSucc_last, ← sub_eq_add_neg]
      exact h2 (u a) (v a)
    · ext a b
      simp [lorentz_coe_add, lorentzCartanGen]
    · simp [lorentz_coe_add, lorentzCartanGen]
    · simp only [lorentz_coe_add, lorentz_coe_smul, Matrix.add_apply, Matrix.smul_apply,
        lorentzNegRootMap_apply_castSucc_inr, lorentzCompactMEmbed_apply_inl_inr, add_zero,
        lorentzCartanGen, lorentzBoostGen_apply_inl_inr, Fin.castSucc_ne_last, ↓reduceIte,
        smul_zero, lorentzPosRootMap_apply_castSucc_inr, lorentzNegRootMap_apply_castSucc_last,
        lorentzCompactMEmbed_apply_castSucc_last, lorentzBoostGen_apply_inl_inl,
        lorentzPosRootMap_apply_castSucc_last, ← sub_eq_add_neg]
      exact h2' (u a) (v a)

@[simp, grind =]
theorem lorentzRootEquiv_symm_apply [Invertible (2 : R)]
    (q : (Fin m → R) × LieAlgebra.Orthogonal.so (Fin m) R × R × (Fin m → R)) :
    (lorentzRootEquiv m R).symm q =
      lorentzNegRootMap m R q.1 + lorentzCompactMEmbed m R q.2.1 +
        q.2.2.1 • lorentzCartanGen m R + lorentzPosRootMap m R q.2.2.2 := by
  rw [lorentzRootEquiv]; rfl

/-- Dimension of $\mathfrak{g}_{-1}$ is $m$ (i.e. $n - 1$). -/
theorem finrank_lorentzNegRootSubspace [StrongRankCondition R] :
    Module.finrank R (lorentzNegRootSubspace m R) = m := by
  rw [(lorentzNegRootEquiv m R).finrank_eq, Module.finrank_fin_fun]

/-- Dimension of $\mathfrak{g}_1$ is $m$ (i.e. $n - 1$). -/
theorem finrank_lorentzPosRootSubspace [StrongRankCondition R] :
    Module.finrank R (lorentzPosRootSubspace m R) = m := by
  rw [(lorentzPosRootEquiv m R).finrank_eq, Module.finrank_fin_fun]

end RootSpaceDecomp

/-! ### 2. Distinguished $\mathfrak{sl}_2$-triple and Lie embedding -/

section Sl2Triple

variable (d : ℕ) (R : Type*) [CommRing R]

/-- Distinguished negative-root nilpotent horocycle generator $U \in \mathfrak{g}_{-1} \le
\mathfrak{so}(d + 2, 1; R)$ corresponding to $e_{d} = e_{n-1} \in R^{d+1}$. -/
@[expose]
noncomputable def lorentzNilpotentU : lorentzLieAlgebra (d + 2) R :=
  lorentzNegRootMap (d + 1) R (Pi.single (Fin.last d) 1)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzNilpotentU`. -/
theorem lorentzNilpotentU_def :
    lorentzNilpotentU d R = lorentzNegRootMap (d + 1) R (Pi.single (Fin.last d) 1) :=
  rfl

/-- Distinguished positive-root nilpotent opposite horocycle generator $\tilde{U} \in
\mathfrak{g}_1 \le \mathfrak{so}(d + 2, 1; R)$ corresponding to $e_{d} = e_{n-1} \in R^{d+1}$. -/
@[expose]
noncomputable def lorentzNilpotentUTilde : lorentzLieAlgebra (d + 2) R :=
  lorentzPosRootMap (d + 1) R (Pi.single (Fin.last d) 1)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzNilpotentUTilde`. -/
theorem lorentzNilpotentUTilde_def :
    lorentzNilpotentUTilde d R = lorentzPosRootMap (d + 1) R (Pi.single (Fin.last d) 1) :=
  rfl

/-- Commutation relation $[Y_n, U] = -U$. -/
theorem lie_lorentzCartanGen_lorentzNilpotentU :
    ⁅lorentzCartanGen (d + 1) R, lorentzNilpotentU d R⁆ = -lorentzNilpotentU d R :=
  lie_lorentzCartanGen_negRoot (d + 1) R (Pi.single (Fin.last d) 1)

/-- Commutation relation $[Y_n, \tilde{U}] = \tilde{U}$. -/
theorem lie_lorentzCartanGen_lorentzNilpotentUTilde :
    ⁅lorentzCartanGen (d + 1) R, lorentzNilpotentUTilde d R⁆ = lorentzNilpotentUTilde d R :=
  lie_lorentzCartanGen_posRoot (d + 1) R (Pi.single (Fin.last d) 1)

/-- Commutation relation $[U, \tilde{U}] = -2 Y_n$. -/
theorem lie_lorentzNilpotentU_lorentzNilpotentUTilde :
    ⁅lorentzNilpotentU d R, lorentzNilpotentUTilde d R⁆ =
      -(2 : R) • lorentzCartanGen (d + 1) R := by
  rw [lorentzNilpotentU_def, lorentzNilpotentUTilde_def, lie_lorentzNegRootMap_lorentzPosRootMap]
  have hsum : ∑ i : Fin (d + 1),
      (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) i *
        (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) i = 1 := by
    simp [Pi.single_apply]
  have hzero : (⟨Matrix.of fun a b ↦ (2 : R) *
      ((Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) a *
        (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) b -
       (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) a *
        (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) b), by
      rw [LieAlgebra.Orthogonal.mem_so]; ext a b; simp⟩ :
        LieAlgebra.Orthogonal.so (Fin (d + 1)) R) = 0 := by
    ext a b; simp
  rw [hsum, mul_one, hzero, map_zero, add_zero]

/-- Commutation relation $[\tilde{U}, U] = 2 Y_n$. -/
theorem lie_lorentzNilpotentUTilde_lorentzNilpotentU :
    ⁅lorentzNilpotentUTilde d R, lorentzNilpotentU d R⁆ =
      (2 : R) • lorentzCartanGen (d + 1) R := by
  rw [← lie_skew, lie_lorentzNilpotentU_lorentzNilpotentUTilde, neg_smul, neg_neg]

/-- Mathlib `IsSl2Triple` bridge: with $h = 2 Y_n$, $e = \tilde{U}$, and $f = U$, we have
$[h, e] = 2 e$, $[h, f] = -2 f$, and $[e, f] = h$ whenever $2 \ne 0$ in $R$. -/
theorem isSl2Triple_lorentz (h2 : (2 : R) ≠ 0) :
    IsSl2Triple ((2 : R) • lorentzCartanGen (d + 1) R)
      (lorentzNilpotentUTilde d R) (lorentzNilpotentU d R) where
  h_ne_zero hzero := by
    have hval := congrFun (congrFun (congrArg Subtype.val hzero)
      (Sum.inl (Fin.last (d + 1)))) (Sum.inr ())
    exact h2 (by simpa [lorentzCartanGen, lorentz_coe_smul] using hval)
  lie_e_f := lie_lorentzNilpotentUTilde_lorentzNilpotentU d R
  lie_h_e_nsmul := by
    rw [smul_lie, lie_lorentzCartanGen_lorentzNilpotentUTilde, two_smul, two_smul]
  lie_h_f_nsmul := by
    rw [smul_lie, lie_lorentzCartanGen_lorentzNilpotentU, smul_neg, two_smul, two_smul]

/-- Explicit Lie algebra homomorphism $\mathfrak{sl}_2(R) \to_{\mathrm{Lie}}
\mathfrak{so}(d + 2, 1; R)$ sending $\begin{pmatrix} a & b \\ c & -a \end{pmatrix}$ to
$2 a Y_n + b \tilde{U} + c U$ (equivalently $H_{\mathrm{std}} \mapsto 2 Y_n$,
$E_{\mathrm{std}} \mapsto \tilde{U}$, $F_{\mathrm{std}} \mapsto U$). -/
noncomputable def sl2ToLorentzLieHom :
    LieAlgebra.SpecialLinear.sl (Fin 2) R →ₗ⁅R⁆ lorentzLieAlgebra (d + 2) R where
  toFun X :=
    ((2 : R) * X.1 0 0) • lorentzCartanGen (d + 1) R +
      X.1 0 1 • lorentzNilpotentUTilde d R +
      X.1 1 0 • lorentzNilpotentU d R
  map_add' X Y := by
    have hadd : ∀ i j, (X + Y).1 i j = X.1 i j + Y.1 i j := fun _ _ ↦ rfl
    simp only [hadd, mul_add, add_smul]
    abel
  map_smul' r X := by
    have hsmul : ∀ i j, (r • X).1 i j = r * X.1 i j := fun _ _ ↦ rfl
    simp only [hsmul, RingHom.id_apply, smul_add, smul_smul]
    congr 1; congr 1; ring_nf
  map_lie' {X Y} := by
    have htrX : X.1 0 0 + X.1 1 1 = 0 := by
      have := LinearMap.mem_ker.mp X.2
      simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using this
    have htrY : Y.1 0 0 + Y.1 1 1 = 0 := by
      have := LinearMap.mem_ker.mp Y.2
      simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using this
    have hX11 : X.1 1 1 = -X.1 0 0 := eq_neg_of_add_eq_zero_right htrX
    have hY11 : Y.1 1 1 = -Y.1 0 0 := eq_neg_of_add_eq_zero_right htrY
    have h00 : ⁅X, Y⁆.1 0 0 = X.1 0 1 * Y.1 1 0 - Y.1 0 1 * X.1 1 0 := by
      change (X.1 * Y.1 - Y.1 * X.1) 0 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h01 : ⁅X, Y⁆.1 0 1 = 2 * (X.1 0 0 * Y.1 0 1 - Y.1 0 0 * X.1 0 1) := by
      change (X.1 * Y.1 - Y.1 * X.1) 0 1 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, hX11, hY11]; ring
    have h10 : ⁅X, Y⁆.1 1 0 = 2 * (Y.1 0 0 * X.1 1 0 - X.1 0 0 * Y.1 1 0) := by
      change (X.1 * Y.1 - Y.1 * X.1) 1 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, hX11, hY11]; ring
    rw [h00, h01, h10]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
      lie_lorentzCartanGen_lorentzNilpotentU, lie_lorentzCartanGen_lorentzNilpotentUTilde,
      lie_lorentzNilpotentU_lorentzNilpotentUTilde, lie_lorentzNilpotentUTilde_lorentzNilpotentU,
      ← lie_skew (lorentzNilpotentUTilde d R) (lorentzCartanGen (d + 1) R),
      ← lie_skew (lorentzNilpotentU d R) (lorentzCartanGen (d + 1) R),
      neg_neg, smul_neg, smul_smul]
    module

/-- Definitional unfolding of `PaperLib.LieAlgebra.sl2ToLorentzLieHom`. -/
theorem sl2ToLorentzLieHom_def (X : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    sl2ToLorentzLieHom d R X =
      ((2 : R) * X.1 0 0) • lorentzCartanGen (d + 1) R +
        X.1 0 1 • lorentzNilpotentUTilde d R +
        X.1 1 0 • lorentzNilpotentU d R := by
  rw [sl2ToLorentzLieHom]; rfl

@[simp, grind =]
theorem sl2ToLorentzLieHom_apply (X : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    sl2ToLorentzLieHom d R X =
      ((2 : R) * X.1 0 0) • lorentzCartanGen (d + 1) R +
        X.1 0 1 • lorentzNilpotentUTilde d R +
        X.1 1 0 • lorentzNilpotentU d R := by
  rw [sl2ToLorentzLieHom_def]

/-- The embedded $\mathfrak{sl}_2(R)$ Lie subalgebra $\mathrm{span}\{U, Y_n, \tilde{U}\} \le
\mathfrak{so}(d + 2, 1; R)$. -/
@[expose]
noncomputable def lorentzSl2Subalgebra : LieSubalgebra R (lorentzLieAlgebra (d + 2) R) :=
  (sl2ToLorentzLieHom d R).range

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzSl2Subalgebra`. -/
theorem lorentzSl2Subalgebra_def :
    lorentzSl2Subalgebra d R = (sl2ToLorentzLieHom d R).range :=
  rfl

/-- Injectivity of `sl2ToLorentzLieHom` when `2` is invertible. -/
theorem sl2ToLorentzLieHom_injective [Invertible (2 : R)] :
    Function.Injective (sl2ToLorentzLieHom d R) := by
  intro X Y hXY
  let D := X - Y
  have hsub : sl2ToLorentzLieHom d R D = 0 := by rw [map_sub, hXY, sub_self]
  have htr : D.1 0 0 + D.1 1 1 = 0 := by
    have := LinearMap.mem_ker.mp D.2
    simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using this
  have hroot := congrArg (lorentzRootEquiv (d + 1) R) hsub
  rw [map_zero] at hroot
  have hsymm : lorentzRootEquiv (d + 1) R (sl2ToLorentzLieHom d R D) =
      (D.1 1 0 • Pi.single (Fin.last d) 1, 0, (2 : R) * D.1 0 0,
        D.1 0 1 • Pi.single (Fin.last d) 1) := by
    apply (lorentzRootEquiv (d + 1) R).symm.injective
    rw [(lorentzRootEquiv (d + 1) R).symm_apply_apply, lorentzRootEquiv_symm_apply,
      sl2ToLorentzLieHom_def, map_zero, add_zero, map_smul, map_smul,
      ← lorentzNilpotentU_def, ← lorentzNilpotentUTilde_def]
    abel
  rw [hsymm] at hroot
  have h10 : D.1 1 0 = 0 := by
    have := congrFun (congrArg Prod.fst hroot) (Fin.last d)
    simpa using this
  have h00 : D.1 0 0 = 0 := by
    have h2 : (2 : R) * D.1 0 0 = 0 := congrArg (fun q ↦ q.2.2.1) hroot
    have := congrArg (fun r ↦ ⅟(2 : R) * r) h2
    simpa [← mul_assoc] using this
  have h01 : D.1 0 1 = 0 := by
    have := congrFun (congrArg (fun q ↦ q.2.2.2) hroot) (Fin.last d)
    simpa using this
  have h11 : D.1 1 1 = 0 := by
    rw [h00, zero_add] at htr; exact htr
  have hXY0 : X - Y = 0 := by
    change D = 0
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  exact sub_eq_zero.mp hXY0

/-- Lie equivalence $\mathfrak{sl}_2(R) \simeq_{\mathrm{Lie}} \mathfrak{sl}_2^{\mathrm{Lor}}$
onto `lorentzSl2Subalgebra` when `2` is invertible. -/
noncomputable def sl2EquivLorentzSl2 [Invertible (2 : R)] :
    LieAlgebra.SpecialLinear.sl (Fin 2) R ≃ₗ⁅R⁆ lorentzSl2Subalgebra d R :=
  LieEquiv.ofInjective (sl2ToLorentzLieHom d R) (sl2ToLorentzLieHom_injective d R)

/-- Matrix cube of $U$ vanishes: $U^3 = 0$ (and in fact $U^2$ has rank 1 supported on the last
two coordinates). -/
theorem lorentzNilpotentU_pow_three :
    ((lorentzNilpotentU d R : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) R)) ^ 3 = 0 := by
  let U : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) R := lorentzNilpotentU d R
  have hU2 : ∀ x y, (U * U) x y =
      if (x = Sum.inl (Fin.last (d + 1)) ∨ x = Sum.inr ()) ∧
         (y = Sum.inl (Fin.last (d + 1)) ∨ y = Sum.inr ()) then
        (if x = Sum.inl (Fin.last (d + 1)) then -1 else 1)
      else 0 := fun x y ↦ by
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
        simp [U, lorentzNilpotentU_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;>
        simp [U, lorentzNilpotentU_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
    · refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
        simp [U, lorentzNilpotentU_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
    · simp [U, lorentzNilpotentU_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_castSucc, Pi.single_apply]
  change U ^ 3 = 0
  rw [pow_succ]
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  simp only [pow_two, hU2, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Matrix.zero_apply]
  rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [U, lorentzNilpotentU_def, Fin.castSucc_ne_last]
    · by_cases hx : x = Sum.inl (Fin.last (d + 1)) ∨ x = Sum.inr () <;>
        simp [hx, U, lorentzNilpotentU_def, Fin.castSucc_ne_last]
  · simp [U, lorentzNilpotentU_def, Fin.castSucc_ne_last]

/-- Matrix cube of $\tilde{U}$ vanishes: $\tilde{U}^3 = 0$. -/
theorem lorentzNilpotentUTilde_pow_three :
    ((lorentzNilpotentUTilde d R :
      Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) R)) ^ 3 = 0 := by
  let U : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) R := lorentzNilpotentUTilde d R
  have hU2 : ∀ x y, (U * U) x y =
      if (x = Sum.inl (Fin.last (d + 1)) ∨ x = Sum.inr ()) ∧
         (y = Sum.inl (Fin.last (d + 1)) ∨ y = Sum.inr ()) then
        (if y = Sum.inl (Fin.last (d + 1)) then -1 else 1)
      else 0 := fun x y ↦ by
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply]
      · simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
      · simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
      · simp only [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, lorentzPosRootMap_apply_castSucc_castSucc, mul_zero,
          Finset.sum_const_zero, zero_add, lorentzPosRootMap_apply_castSucc_last,
          lorentzPosRootMap_apply_last_castSucc, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.sum_singleton, lorentzPosRootMap_apply_castSucc_inr,
          lorentzPosRootMap_apply_inr_castSucc, Sum.inl.injEq, Fin.castSucc_ne_last,
          reduceCtorEq, or_self, and_self, ↓reduceIte]
        ring
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;>
        simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
    · refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
        simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
    · simp [U, lorentzNilpotentUTilde_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_castSucc, Pi.single_apply]
  change U ^ 3 = 0
  rw [pow_succ]
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  simp only [pow_two, hU2, ↓reduceIte, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, Matrix.zero_apply]
  rcases y with j | ⟨⟩
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [U, lorentzNilpotentUTilde_def, Fin.castSucc_ne_last]
    · by_cases hx : x = Sum.inl (Fin.last (d + 1)) ∨ x = Sum.inr () <;>
        simp [hx, U, lorentzNilpotentUTilde_def, Fin.castSucc_ne_last]
  · simp [U, lorentzNilpotentUTilde_def, Fin.castSucc_ne_last]

/-- Nilpotency of $\mathrm{ad}\,U$ on $\mathfrak{so}(d + 2, 1; R)$: $(\mathrm{ad}\,U)^3 = 0$.
In fact, since $\mathrm{ad}(U)$ lowers the $Y_n$-eigenvalue by $1$ and the eigenvalues of
$\mathrm{ad}(Y_n)$ are in $\{-1, 0, 1\}$, applying $\mathrm{ad}(U)$ three times annihilates
every element of $\mathfrak{so}(d + 2, 1; R)$. -/
theorem ad_lorentzNilpotentU_pow_three [Invertible (2 : R)] :
    (LieAlgebra.ad R (lorentzLieAlgebra (d + 2) R) (lorentzNilpotentU d R)) ^ 3 = 0 := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.zero_apply, ← (lorentzRootEquiv (d + 1) R).symm_apply_apply X]
  rcases lorentzRootEquiv (d + 1) R X with ⟨u, A, c, v⟩
  rw [lorentzRootEquiv_symm_apply]
  simp only [map_add, map_smul]
  have h1 : ∀ w : Fin (d + 1) → R,
      ⁅lorentzNilpotentU d R, lorentzNegRootMap (d + 1) R w⁆ = 0 := fun w ↦ by
    simpa [lorentzNilpotentU_def] using lie_lorentzNegRootMap (d + 1) R _ w
  have hpow3 (Z : lorentzLieAlgebra (d + 2) R) :
      ((LieAlgebra.ad R (lorentzLieAlgebra (d + 2) R) (lorentzNilpotentU d R)) ^ 3) Z =
        ⁅lorentzNilpotentU d R, ⁅lorentzNilpotentU d R, ⁅lorentzNilpotentU d R, Z⁆⁆⁆ := by
    simp [pow_succ]
  rw [hpow3, hpow3, hpow3, hpow3]
  have ha : ⁅lorentzNilpotentU d R, lorentzNegRootMap (d + 1) R u⁆ = 0 := h1 u
  have hb : ⁅lorentzNilpotentU d R, lorentzCompactMEmbed (d + 1) R A⁆ ∈
      LinearMap.range (lorentzNegRootMap (d + 1) R) := by
    rw [← lie_skew, lorentzNilpotentU_def, lie_lorentzCompactMEmbed_negRoot, ← map_neg]
    exact LinearMap.mem_range_self _ _
  have hc : ⁅lorentzNilpotentU d R, lorentzCartanGen (d + 1) R⁆ = lorentzNilpotentU d R := by
    rw [← lie_skew, lie_lorentzCartanGen_lorentzNilpotentU, neg_neg]
  have hd : ⁅lorentzNilpotentU d R, ⁅lorentzNilpotentU d R, lorentzPosRootMap (d + 1) R v⁆⁆ ∈
      LinearMap.range (lorentzNegRootMap (d + 1) R) := by
    rw [lorentzNilpotentU_def, lie_lorentzNegRootMap_lorentzPosRootMap, lie_add, lie_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
    · rw [← lorentzNilpotentU_def, hc, lorentzNilpotentU_def]
      exact LinearMap.mem_range_self _ _
    · rw [← lorentzNilpotentU_def, ← lie_skew, lorentzNilpotentU_def,
        lie_lorentzCompactMEmbed_negRoot, ← map_neg]
      exact LinearMap.mem_range_self _ _
  obtain ⟨wb, hwb⟩ := hb
  obtain ⟨wd, hwd⟩ := hd
  rw [ha, lie_zero, lie_zero, ← hwb, h1 wb, lie_zero, hc, lie_self, lie_zero, ← hwd, h1 wd]
  simp

/-- Lie algebra generation of $\mathfrak{so}(d + 2, 1; R)$ by $\mathfrak{g}_{-1}$ and
$\tilde{U}$ (when `2` is invertible): any Lie subalgebra containing $\mathfrak{g}_{-1}$ and
$\tilde{U}$ equals the entire Lorentz Lie algebra. -/
theorem lieSpan_lorentzNegRoot_union_uTilde [Invertible (2 : R)] :
    LieSubalgebra.lieSpan R (lorentzLieAlgebra (d + 2) R)
      ((lorentzNegRootSubspace (d + 1) R : Set (lorentzLieAlgebra (d + 2) R)) ∪
        {lorentzNilpotentUTilde d R}) = ⊤ := by
  set S := LieSubalgebra.lieSpan R (lorentzLieAlgebra (d + 2) R)
    ((lorentzNegRootSubspace (d + 1) R : Set (lorentzLieAlgebra (d + 2) R)) ∪
      {lorentzNilpotentUTilde d R})
  have hneg : ∀ u : Fin (d + 1) → R, lorentzNegRootMap (d + 1) R u ∈ S := fun u ↦
    LieSubalgebra.subset_lieSpan (Or.inl (LinearMap.mem_range_self _ u))
  have hUt : lorentzNilpotentUTilde d R ∈ S :=
    LieSubalgebra.subset_lieSpan (Or.inr rfl)
  have hU : lorentzNilpotentU d R ∈ S := hneg (Pi.single (Fin.last d) 1)
  have hY : lorentzCartanGen (d + 1) R ∈ S := by
    have h2Y : (2 : R) • lorentzCartanGen (d + 1) R ∈ S := by
      rw [← lie_lorentzNilpotentUTilde_lorentzNilpotentU d R]
      exact S.lie_mem hUt hU
    simpa [smul_smul] using S.smul_mem (⅟(2 : R)) h2Y
  have hM_mem_of_pos : ∀ {a b : Fin (d + 1)},
      lorentzPosRootMap (d + 1) R (Pi.single b 1) ∈ S →
        lorentzCompactMEmbed (d + 1) R
          ⟨Matrix.single a b (1 : R) - Matrix.single b a (1 : R), by
            rw [LieAlgebra.Orthogonal.mem_so]; ext p q; simp [Matrix.single, and_comm]⟩ ∈ S :=
      fun {a b} hb_pos ↦ by
    have hbr := S.lie_mem (hneg (Pi.single a 1)) hb_pos
    rw [lie_lorentzNegRootMap_lorentzPosRootMap] at hbr
    set c_ab : R := -(2 : R) * ∑ k : Fin (d + 1),
      (Pi.single a (1 : R) : Fin (d + 1) → R) k *
        (Pi.single b (1 : R) : Fin (d + 1) → R) k
    have hsub := S.toSubmodule.sub_mem hbr (S.smul_mem c_ab hY)
    simp only [add_sub_cancel_left] at hsub
    have hsc := S.smul_mem (⅟(2 : R)) hsub
    convert hsc using 1
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    ext p q
    change ((Matrix.single a b (1 : R) - Matrix.single b a (1 : R)) p q : R) =
      (⅟(2 : R) • (Matrix.of _ : Matrix _ _ R)) p q
    simp only [Matrix.sub_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.of_apply,
      Pi.single_apply, smul_eq_mul, ← mul_assoc, invOf_mul_self, one_mul]
    by_cases hp1 : p = a <;> by_cases hq1 : q = b <;>
      by_cases hp2 : p = b <;> by_cases hq2 : q = a <;> by_cases hab : a = b <;>
      simp [hp1, hq1, hp2, hq2, hab, Ne.symm]
  have hpos : ∀ u : Fin (d + 1) → R, lorentzPosRootMap (d + 1) R u ∈ S := fun u ↦ by
    have hbasis : ∀ i : Fin (d + 1), lorentzPosRootMap (d + 1) R (Pi.single i 1) ∈ S := fun i ↦ by
      by_cases hi : i = Fin.last d
      · subst hi; exact hUt
      · have hbr := S.lie_mem (hM_mem_of_pos hUt (a := i)) hUt
        rw [lorentzNilpotentUTilde_def, lie_lorentzCompactMEmbed_posRoot] at hbr
        convert hbr using 2
        funext a
        simp [Matrix.mulVec, dotProduct, Matrix.single, Pi.single_apply, hi, eq_comm]
    have hsum : u = ∑ i : Fin (d + 1), u i • Pi.single i (1 : R) := by
      funext a; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, map_sum]
    exact S.toSubmodule.sum_mem fun i _ ↦ by
      rw [map_smul]; exact S.smul_mem _ (hbasis i)
  have hM : ∀ A : LieAlgebra.Orthogonal.so (Fin (d + 1)) R,
      lorentzCompactMEmbed (d + 1) R A ∈ S := fun A ↦ by
    have hA := (LieAlgebra.Orthogonal.mem_so (Fin (d + 1)) R A).mp A.2
    have hso_sum : ∀ (s : Finset (StrictUpperPair (d + 1)))
        (f : StrictUpperPair (d + 1) → LieAlgebra.Orthogonal.so (Fin (d + 1)) R)
        (x y : Fin (d + 1)),
        ((∑ i ∈ s, f i).1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R) x y =
          ∑ i ∈ s, ((f i).1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R) x y := fun s f x y ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd : ((f a + ∑ i ∈ t, f i).1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R) =
          (f a).1 + (∑ i ∈ t, f i).1 := rfl
        rw [hadd, Matrix.add_apply, ih]
    have hdecomp : A = ∑ p : StrictUpperPair (d + 1),
        A.1 p.fst p.snd •
          ⟨Matrix.single p.fst p.snd (1 : R) - Matrix.single p.snd p.fst (1 : R), by
            rw [LieAlgebra.Orthogonal.mem_so]; ext x y; simp [Matrix.single, and_comm]⟩ := by
      apply Subtype.ext
      ext x y
      rw [hso_sum]
      have hsmul_entry : ∀ p : StrictUpperPair (d + 1),
          ((A.1 p.fst p.snd •
            (⟨Matrix.single p.fst p.snd (1 : R) - Matrix.single p.snd p.fst (1 : R), by
              rw [LieAlgebra.Orthogonal.mem_so]; ext x y; simp [Matrix.single, and_comm]⟩ :
              LieAlgebra.Orthogonal.so (Fin (d + 1)) R)).1 :
            Matrix (Fin (d + 1)) (Fin (d + 1)) R) x y =
            A.1 p.fst p.snd *
              ((if p.fst = x ∧ p.snd = y then 1 else 0) -
                (if p.snd = x ∧ p.fst = y then 1 else 0)) := fun p ↦ by
        change (A.1 p.fst p.snd •
          (Matrix.single p.fst p.snd (1 : R) - Matrix.single p.snd p.fst (1 : R))) x y = _
        simp [Matrix.single]
      rw [Finset.sum_congr rfl fun p _ ↦ hsmul_entry p]
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · rw [Finset.sum_eq_single ⟨x, y, hxy⟩]
        · have hne : ¬ (y = x ∧ x = y) := by rintro ⟨h, _⟩; exact (ne_of_gt hxy) h
          simp [hne]
        · rintro ⟨a, b, hab⟩ _ hne
          have h1 : ¬ (a = x ∧ b = y) := by rintro ⟨rfl, rfl⟩; exact hne rfl
          have h2 : ¬ (b = x ∧ a = y) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hxy hab
          simp [h1, h2]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hdiag : A.1 x x = 0 := by
          have hxx := congrFun (congrFun hA x) x
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at hxx
          have h2x : (2 : R) * A.1 x x = 0 := by
            rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hxx
          have := congrArg (fun r ↦ ⅟(2 : R) * r) h2x
          simpa [← mul_assoc] using this
        change A.1 x x = _
        rw [hdiag]
        symm
        refine Finset.sum_eq_zero fun ⟨a, b, hab⟩ _ ↦ ?_
        have h1 : ¬ (a = x ∧ b = x) := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab
        have h2 : ¬ (b = x ∧ a = x) := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab
        simp [h1, h2]
      · rw [Finset.sum_eq_single ⟨y, x, hyx⟩]
        · have hne : ¬ (y = x ∧ x = y) := by rintro ⟨h, _⟩; exact (ne_of_lt hyx) h
          simp only [hne, ↓reduceIte, and_self, zero_sub, mul_neg, mul_one]
          have hxy := congrFun (congrFun hA y) x
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at hxy
          exact hxy
        · rintro ⟨a, b, hab⟩ _ hne
          have h1 : ¬ (a = x ∧ b = y) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hyx hab
          have h2 : ¬ (b = x ∧ a = y) := by rintro ⟨rfl, rfl⟩; exact hne rfl
          simp [h1, h2]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hdecomp, map_sum]
    exact S.toSubmodule.sum_mem fun p _ ↦ by
      rw [map_smul]; exact S.smul_mem _ (hM_mem_of_pos (hpos (Pi.single p.snd 1)))
  rw [eq_top_iff]
  intro X _
  rw [← (lorentzRootEquiv (d + 1) R).symm_apply_apply X]
  rcases lorentzRootEquiv (d + 1) R X with ⟨u, A, c, v⟩
  rw [lorentzRootEquiv_symm_apply]
  exact S.add_mem (S.add_mem (S.add_mem (hneg u) (hM A)) (S.smul_mem c hY)) (hpos v)

end Sl2Triple

end PaperLib.LieAlgebra
