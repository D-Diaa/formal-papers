/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Wedderburn--Artin Potential and Strict-Chain Bound for Complex Matrix Star-Subalgebras

Every unital $\mathbb{C}$-$*$-subalgebra $\mathcal{B} \subseteq M_V(\mathbb{C})$ over a finite
vertex type $V$ is finite-dimensional and carries the restriction of the Frobenius inner product
$\langle A, B \rangle_F = \sum_{u, v \in V} A_{u, v} \overline{B_{u, v}}$. Because left
multiplication by $M \in \mathcal{B}$ is adjoint to left multiplication by $M^* \in \mathcal{B}$,
the Frobenius orthogonal complement of every left ideal of $\mathcal{B}$ is again a left ideal,
establishing that $\mathcal{B}$ is a semisimple ring.

By the Wedderburn--Artin theorem over the algebraically closed field $\mathbb{C}$, any such
$*$-subalgebra admits an isomorphism of $\mathbb{C}$-algebras
\[
  \mathcal{B} \simeq_{\mathbb{C}} \prod_{r = 0}^{R - 1} M_{d_r}(\mathbb{C})
\]
with block ranks $d_r \ge 1$. Associating to $\mathcal{B}$ the integer potential
\[
  \Phi(\mathcal{B}) = 2 \sum_{r = 0}^{R - 1} d_r - R,
\]
matrix-unit decompositions of representations of $\mathcal{B}$ show that $\Phi(\mathcal{B})$ is
independent of the chosen Wedderburn--Artin isomorphism, satisfies $\Phi(\mathcal{B}) \le 2 |V|$,
and increases strictly along every strict inclusion $\mathcal{B} < \mathcal{B}'$. Consequently, any
strictly increasing chain $\mathcal{B}_0 < \mathcal{B}_1 < \dots < \mathcal{B}_L$ of unital
$*$-subalgebras of $M_V(\mathbb{C})$ has length $L \le 2 |V|$.

## Main declarations

* `PaperLib.WeisfeilerLeman.frobeniusInner`,
  `PaperLib.WeisfeilerLeman.frobeniusInner_self_eq_zero_iff`,
  `PaperLib.WeisfeilerLeman.frobeniusInner_mul_left`: Frobenius sesquilinear form on
  $M_V(\mathbb{C})$, anisotropy, and adjointness of left matrix multiplication.
* `PaperLib.WeisfeilerLeman.isSemisimpleRing_starSubalgebra_matrix`,
  `PaperLib.WeisfeilerLeman.exists_algEquiv_pi_matrix_starSubalgebra`: semisimplicity and
  Wedderburn--Artin product-of-matrix-algebras decomposition for every unital $*$-subalgebra of
  $M_V(\mathbb{C})$.
* `PaperLib.WeisfeilerLeman.starAlgPotential`,
  `PaperLib.WeisfeilerLeman.exists_starAlgPotential_decomp`,
  `PaperLib.WeisfeilerLeman.starAlgPotential_eq_of_algEquiv`: Wedderburn--Artin block-rank
  potential $2 \sum_r d_r - R$ and its invariance across Wedderburn--Artin decompositions.
* `PaperLib.WeisfeilerLeman.starAlgPotential_le_two_mul_card`,
  `PaperLib.WeisfeilerLeman.starAlgPotential_mono`,
  `PaperLib.WeisfeilerLeman.starAlgPotential_lt_of_lt`,
  `PaperLib.WeisfeilerLeman.length_le_two_mul_card_of_strictMono`: upper bound $2 |V|$,
  monotonicity, strict increase under strict inclusion, and chain-length bound $L \le 2 |V|$.
* `PaperLib.WeisfeilerLeman.starAlgPotential_bot_fin_two`,
  `PaperLib.WeisfeilerLeman.starAlgPotential_top_fin_two`: explicit evaluations $\Phi(\bot) = 1$
  and $\Phi(\top) = 3$ on $M_2(\mathbb{C})$.

## References

* D. G. Higman, *Coherent configurations*, Geometriae Dedicata (1975),
  DOI `10.1007/bf00147398`.
* B. Weisfeiler, *On Construction and Identification of Graphs*, Lecture Notes in Mathematics,
  Springer (1976), DOI `10.1007/bfb0089374`.
* J.-Y. Cai, M. Fürer, and N. Immerman, *An optimal lower bound on the number of variables for
  graph identification*, Combinatorica (1992), DOI `10.1007/bf01305232`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press (2012),
  DOI `10.1017/cbo9781139020411`.
* M. Grohe, M. Lichter, and D. Neuen, *The Iteration Number of the Weisfeiler-Leman Algorithm*,
  ACM Transactions on Computational Logic (2025), DOI `10.1145/3708891`.
-/

public section

namespace PaperLib.WeisfeilerLeman

section FrobeniusInner

variable {V : Type*} [Fintype V]

/-- The Frobenius sesquilinear inner product $\sum_{u, v \in V} A_{u, v} \overline{B_{u, v}}$ on
complex $V \times V$ matrices, $\mathbb{C}$-linear in the first slot and conjugate-linear in the
second slot. -/
def frobeniusInner (A B : Matrix V V ℂ) : ℂ :=
  ∑ u : V, ∑ v : V, A u v * star (B u v)

theorem frobeniusInner_def (A B : Matrix V V ℂ) :
    frobeniusInner A B = ∑ u : V, ∑ v : V, A u v * star (B u v) := by
  rfl

@[simp, grind =]
theorem frobeniusInner_zero_left (B : Matrix V V ℂ) :
    frobeniusInner 0 B = 0 := by
  simp [frobeniusInner_def]

@[simp, grind =]
theorem frobeniusInner_zero_right (A : Matrix V V ℂ) :
    frobeniusInner A 0 = 0 := by
  simp [frobeniusInner_def]

theorem frobeniusInner_add_left (A₁ A₂ B : Matrix V V ℂ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp only [frobeniusInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frobeniusInner_add_right (A B₁ B₂ : Matrix V V ℂ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  simp only [frobeniusInner_def, Matrix.add_apply, star_add, mul_add, Finset.sum_add_distrib]

theorem frobeniusInner_smul_left (c : ℂ) (A B : Matrix V V ℂ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem frobeniusInner_smul_right (c : ℂ) (A B : Matrix V V ℂ) :
    frobeniusInner A (c • B) = star c * frobeniusInner A B := by
  simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- Conjugate symmetry of the Frobenius inner product on complex matrices. -/
theorem frobeniusInner_star_symm (A B : Matrix V V ℂ) :
    star (frobeniusInner A B) = frobeniusInner B A := by
  simp only [frobeniusInner_def, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

private lemma re_mul_star_self_eq (z : ℂ) : (z * star z).re = z.re * z.re + z.im * z.im := by
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

private lemma re_mul_star_self_nonneg (z : ℂ) : 0 ≤ (z * star z).re := by
  rw [re_mul_star_self_eq]
  exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

private lemma mul_star_self_eq_zero_of_re_eq_zero {z : ℂ} (h : (z * star z).re = 0) : z = 0 := by
  rw [re_mul_star_self_eq] at h
  have hre : z.re * z.re = 0 :=
    le_antisymm (by linarith [mul_self_nonneg z.im]) (mul_self_nonneg z.re)
  have him : z.im * z.im = 0 :=
    le_antisymm (by linarith [mul_self_nonneg z.re]) (mul_self_nonneg z.im)
  exact Complex.ext (mul_self_eq_zero.mp hre) (mul_self_eq_zero.mp him)

/-- Anisotropy of the Frobenius inner product: $\langle A, A \rangle_F = 0$ if and only if
$A = 0$. -/
@[simp, grind =]
theorem frobeniusInner_self_eq_zero_iff (A : Matrix V V ℂ) :
    frobeniusInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hre : (∑ u : V, ∑ v : V, (A u v * star (A u v)).re) = 0 := by
      have h0 : (frobeniusInner A A).re = 0 := by simp [h]
      simpa [frobeniusInner_def, Complex.re_sum] using h0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      re_mul_star_self_nonneg (A u v))] at hre
    ext u v
    have huv : (A u v * star (A u v)).re = 0 := by
      have hu := hre u (Finset.mem_univ u)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ re_mul_star_self_nonneg (A u w))] at hu
      exact hu v (Finset.mem_univ v)
    exact mul_star_self_eq_zero_of_re_eq_zero huv
  · rintro rfl
    exact frobeniusInner_zero_left 0

/-- Left multiplication by $M$ is adjoint to left multiplication by $M^*$ with respect to the
Frobenius inner product. -/
theorem frobeniusInner_mul_left (M A B : Matrix V V ℂ) :
    frobeniusInner (M * A) B = frobeniusInner A (star M * B) := by
  calc
    frobeniusInner (M * A) B
      = ∑ u : V, ∑ v : V, ∑ w : V, M u w * A w v * star (B u v) := by
        simp only [frobeniusInner_def, Matrix.mul_apply, Finset.sum_mul]
    _ = ∑ u : V, ∑ w : V, ∑ v : V, M u w * A w v * star (B u v) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ w : V, ∑ u : V, ∑ v : V, M u w * A w v * star (B u v) := Finset.sum_comm
    _ = ∑ w : V, ∑ v : V, ∑ u : V, A w v * (M u w * star (B u v)) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
    _ = frobeniusInner A (star M * B) := by
        simp only [frobeniusInner_def, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Finset.mul_sum]

end FrobeniusInner

section SemisimpleAndPotential

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma finiteDimensional_starSubalgebra
    (ℬ : StarSubalgebra ℂ (Matrix V V ℂ)) : FiniteDimensional ℂ ℬ :=
  let e : ℬ ≃ₗ[ℂ] ℬ.toSubalgebra :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  Module.Finite.equiv e.symm

/-- Every unital $\mathbb{C}$-$*$-subalgebra $\mathcal{B} \subseteq M_V(\mathbb{C})$ over a finite
index type $V$ is a semisimple ring: each left ideal $I \le \mathcal{B}$ is complemented by its
Frobenius orthogonal complement $I^\perp = \{ y \in \mathcal{B} \mid \forall x \in I,\;
\langle y, x \rangle_F = 0 \}$. -/
theorem isSemisimpleRing_starSubalgebra_matrix
    (ℬ : StarSubalgebra ℂ (Matrix V V ℂ)) : IsSemisimpleRing ℬ := by
  have : FiniteDimensional ℂ ℬ := finiteDimensional_starSubalgebra ℬ
  refine (isSemisimpleModule_iff ℬ ℬ).mpr ⟨fun I ↦ ?_⟩
  let IC : Submodule ℂ ℬ := I.restrictScalars ℂ
  let Iperp : Submodule ℬ ℬ :=
    { carrier := { y : ℬ | ∀ x ∈ I, frobeniusInner y.1 x.1 = 0 }
      add_mem' := fun {y₁ y₂} hy₁ hy₂ x hx ↦ by
        rw [Subalgebra.coe_add, frobeniusInner_add_left, hy₁ x hx, hy₂ x hx, add_zero]
      zero_mem' := fun x _ ↦ frobeniusInner_zero_left x.1
      smul_mem' := fun m {y} hy x hx ↦ by
        change frobeniusInner (m * y).1 x.1 = 0
        have hstar : star m * x ∈ I := I.smul_mem (star m) hx
        calc
          frobeniusInner (m.1 * y.1) x.1 = frobeniusInner y.1 (star m.1 * x.1) :=
            frobeniusInner_mul_left m.1 y.1 x.1
          _ = frobeniusInner y.1 ((star m * x).1) := rfl
          _ = 0 := hy (star m * x) hstar }
  have hdisj : Disjoint I Iperp := by
    rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxI, hxP⟩
    have h0 : frobeniusInner x.1 x.1 = 0 := hxP x hxI
    have hx0 : x = 0 := Subtype.ext ((frobeniusInner_self_eq_zero_iff x.1).mp h0)
    simp [hx0]
  have hinfC : IC ⊓ Iperp.restrictScalars ℂ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx' : x ∈ I ⊓ Iperp := hx
    rw [disjoint_iff.mp hdisj] at hx'
    exact hx'
  have : Module.Free ℂ IC := Module.Free.of_divisionRing ℂ IC
  let b := Module.finBasis ℂ IC
  let L : ℬ →ₗ[ℂ] (Fin (Module.finrank ℂ IC) → ℂ) :=
    { toFun := fun y i ↦ frobeniusInner y.1 (b i).1.1
      map_add' := fun y₁ y₂ ↦ by
        ext i
        exact frobeniusInner_add_left y₁.1 y₂.1 (b i).1.1
      map_smul' := fun c y ↦ by
        ext i
        exact frobeniusInner_smul_left c y.1 (b i).1.1 }
  have hker : LinearMap.ker L = Iperp.restrictScalars ℂ := by
    ext y
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    constructor
    · intro hy x hx
      have hxIC : x ∈ IC := hx
      have hrepr : (⟨x, hxIC⟩ : IC) = ∑ i, (b.repr ⟨x, hxIC⟩ i) • b i :=
        (b.sum_repr ⟨x, hxIC⟩).symm
      have hx_eq : x.1 = (∑ i, (b.repr ⟨x, hxIC⟩ i) • b i).1.1 :=
        congrArg (fun z : IC ↦ z.1.1) hrepr
      have hsum_IC : ∀ (s : Finset (Fin (Module.finrank ℂ IC)))
          (c : Fin (Module.finrank ℂ IC) → ℂ),
          frobeniusInner y.1 (∑ i ∈ s, c i • b i).1.1 =
            ∑ i ∈ s, star (c i) * frobeniusInner y.1 (b i).1.1 := by
        intro s c
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          change frobeniusInner y.1 (c a • (b a).1.1 + (∑ i ∈ s, c i • b i).1.1) = _
          rw [frobeniusInner_add_right, frobeniusInner_smul_right, ih, Finset.sum_insert ha]
      rw [hx_eq, hsum_IC]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hyi : frobeniusInner y.1 (b i).1.1 = 0 := congrFun hy i
      rw [hyi, mul_zero]
    · intro hy
      ext i
      exact hy (b i).1 (b i).2
  have hle_range :
      Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ IC := by
    calc
      Module.finrank ℂ (LinearMap.range L)
        ≤ Module.finrank ℂ (Fin (Module.finrank ℂ IC) → ℂ) := Submodule.finrank_le _
      _ = Module.finrank ℂ IC := by simp
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hker] at hrn
  let ISup : Submodule ℂ ℬ := IC ⊔ Iperp.restrictScalars ℂ
  have hgrass : Module.finrank ℂ ISup =
      Module.finrank ℂ IC + Module.finrank ℂ (Iperp.restrictScalars ℂ) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq IC (Iperp.restrictScalars ℂ)
    rw [hinfC, finrank_bot, add_zero] at h
    exact h
  have hsup_le : Module.finrank ℂ ISup ≤ Module.finrank ℂ ℬ :=
    Submodule.finrank_le _
  have hsup_eq : Module.finrank ℂ ISup = Module.finrank ℂ ℬ := by
    omega
  have htopC : ISup = ⊤ := Submodule.eq_top_of_finrank_eq hsup_eq
  have hcodisj : Codisjoint I Iperp := by
    rw [codisjoint_iff, eq_top_iff]
    intro z _
    have hz : z ∈ ISup := by
      rw [htopC]
      trivial
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
    exact Submodule.add_mem_sup hu hv
  exact ⟨Iperp, hdisj, hcodisj⟩

/-- Wedderburn--Artin decomposition for a unital $\mathbb{C}$-$*$-subalgebra of $M_V(\mathbb{C})$:
$\mathcal{B}$ is isomorphic as a $\mathbb{C}$-algebra to a finite product of full complex matrix
algebras of positive sizes. -/
theorem exists_algEquiv_pi_matrix_starSubalgebra
    (ℬ : StarSubalgebra ℂ (Matrix V V ℂ)) :
    ∃ (R : ℕ) (d : Fin R → ℕ), (∀ r, NeZero (d r)) ∧
      Nonempty (ℬ ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ) := by
  have : FiniteDimensional ℂ ℬ := finiteDimensional_starSubalgebra ℬ
  have : IsSemisimpleRing ℬ := isSemisimpleRing_starSubalgebra_matrix ℬ
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ ℬ

/-- The Wedderburn--Artin block-rank potential $\Phi(\mathcal{B}) = 2 \sum_{r = 0}^{R - 1} d_r - R$
of a unital $\mathbb{C}$-$*$-subalgebra $\mathcal{B} \subseteq M_V(\mathbb{C})$. -/
noncomputable def starAlgPotential (ℬ : StarSubalgebra ℂ (Matrix V V ℂ)) : ℕ :=
  let h := exists_algEquiv_pi_matrix_starSubalgebra ℬ
  2 * (∑ r : Fin h.choose, h.choose_spec.choose r) - h.choose

/-- Existence of a Wedderburn--Artin decomposition realizing `starAlgPotential ℬ`. -/
theorem exists_starAlgPotential_decomp (ℬ : StarSubalgebra ℂ (Matrix V V ℂ)) :
    ∃ (R : ℕ) (d : Fin R → ℕ), (∀ r, NeZero (d r)) ∧
      Nonempty (ℬ ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ) ∧
      starAlgPotential ℬ = 2 * (∑ r : Fin R, d r) - R := by
  let h := exists_algEquiv_pi_matrix_starSubalgebra ℬ
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2, rfl⟩

end SemisimpleAndPotential

section MatrixUnitsAndBounds

/-- Direct-sum dimension decomposition of a subspace $W \le E$ under a finite family of pairwise
orthogonal linear endomorphisms summing to the identity on $W$. -/
private lemma finrank_eq_sum_finrank_map_of_orthog
    {E ι : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] [DecidableEq ι] (W : Submodule ℂ E) (P : ι → (E →ₗ[ℂ] E))
    (hinv : ∀ i, ∀ w ∈ W, P i w ∈ W)
    (hsum : ∀ w ∈ W, ∑ i : ι, P i w = w)
    (horth : ∀ i j, ∀ w ∈ W, P i (P j w) = if i = j then P j w else 0) :
    Module.finrank ℂ W = ∑ i : ι, Module.finrank ℂ (W.map (P i)) := by
  have hle : ∀ i, W.map (P i) ≤ W := by
    intro i u hu
    rcases Submodule.mem_map.mp hu with ⟨w, hw, rfl⟩
    exact hinv i w hw
  let e : W ≃ₗ[ℂ] Π i : ι, W.map (P i) :=
    { toFun := fun w i ↦ ⟨P i w.1, Submodule.mem_map_of_mem w.2⟩
      map_add' := fun w₁ w₂ ↦ by ext i; simp
      map_smul' := fun c w ↦ by ext i; simp
      invFun := fun f ↦ ⟨∑ i : ι, (f i).1, Submodule.sum_mem W fun i _ ↦ hle i (f i).2⟩
      left_inv := fun w ↦ by
        ext1
        exact hsum w.1 w.2
      right_inv := fun f ↦ by
        ext i
        change P i (∑ j : ι, (f j).1) = (f i).1
        rw [map_sum]
        have hterm : ∀ j : ι, P i (f j).1 = if i = j then (f j).1 else 0 := by
          intro j
          rcases Submodule.mem_map.mp (f j).2 with ⟨w, hw, hw_eq⟩
          rw [← hw_eq, horth i j w hw]
        simp [hterm] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype ℂ]

private lemma sum_mulVec {U ι : Type*} [Fintype U]
    (s : Finset ι) (M : ι → Matrix U U ℂ) (w : U → ℂ) :
    ∑ i ∈ s, (M i).mulVec w = (∑ i ∈ s, M i).mulVec w := by
  ext u
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

section BlockRep

variable {B U : Type*} [Ring B] [Algebra ℂ B] [Fintype U] [DecidableEq U]

private noncomputable def blockIdemp {R : ℕ} {d : Fin R → ℕ}
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ) (r : Fin R) : B :=
  e.symm (Pi.single r 1)

private noncomputable def matrixUnit {R : ℕ} {d : Fin R → ℕ}
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (r : Fin R) (i j : Fin (d r)) : B :=
  e.symm (Pi.single r (Matrix.single i j 1))

private lemma blockIdemp_ne_zero {R : ℕ} {d : Fin R → ℕ} (hd : ∀ r, NeZero (d r))
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ) (r : Fin R) :
    blockIdemp e r ≠ 0 := by
  have := hd r
  intro h0
  have h1 : (e (blockIdemp e r)) r 0 0 = (e 0) r 0 0 := by rw [h0]
  simp [blockIdemp] at h1

private lemma sum_blockIdemp {R : ℕ} {d : Fin R → ℕ}
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    ∑ r : Fin R, blockIdemp e r = 1 := by
  apply e.injective
  simp only [map_sum, map_one, blockIdemp, AlgEquiv.apply_symm_apply]
  ext s
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · simp
  · intro c _ hcs; exact Pi.single_eq_of_ne' hcs 1
  · simp

private lemma blockIdemp_mul {R : ℕ} {d : Fin R → ℕ}
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ) (r₁ r₂ : Fin R) :
    blockIdemp e r₁ * blockIdemp e r₂ = if r₁ = r₂ then blockIdemp e r₂ else 0 := by
  apply e.injective
  by_cases h : r₁ = r₂
  · subst h
    simp [blockIdemp, ← Pi.single_mul]
  · simp only [h, ↓reduceIte, map_mul, map_zero, blockIdemp, AlgEquiv.apply_symm_apply]
    ext s i j
    by_cases hs : s = r₁ <;> simp [hs, h]

private lemma sum_matrixUnit_diag {R : ℕ} {d : Fin R → ℕ}
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ) (r : Fin R) :
    ∑ i : Fin (d r), matrixUnit e r i i = blockIdemp e r := by
  apply e.injective
  simp only [map_sum, matrixUnit, blockIdemp, AlgEquiv.apply_symm_apply]
  ext s a b
  by_cases hs : s = r
  · subst hs
    by_cases hab : a = b <;>
      simp [Finset.sum_apply, Matrix.sum_apply, Matrix.single_apply, hab]
  · simp [Finset.sum_apply, Pi.single_eq_of_ne hs]

private lemma matrixUnit_mul {R : ℕ} {d : Fin R → ℕ}
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (r : Fin R) (i j k l : Fin (d r)) :
    matrixUnit e r i j * matrixUnit e r k l = if j = k then matrixUnit e r i l else 0 := by
  apply e.injective
  by_cases h : j = k
  · subst h
    simp [matrixUnit, ← Pi.single_mul]
  · simp only [h, ↓reduceIte, map_mul, map_zero, matrixUnit, AlgEquiv.apply_symm_apply,
      ← Pi.single_mul]
    ext s a b
    by_cases hs : s = r
    · subst hs
      simp [h]
    · simp [Pi.single_eq_of_ne hs]

private lemma blockIdemp_mul_matrixUnit {R : ℕ} {d : Fin R → ℕ}
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (r : Fin R) (i j : Fin (d r)) :
    blockIdemp e r * matrixUnit e r i j = matrixUnit e r i j := by
  apply e.injective
  simp [blockIdemp, matrixUnit, ← Pi.single_mul]

private lemma matrixUnit_mul_blockIdemp {R : ℕ} {d : Fin R → ℕ}
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (r : Fin R) (i j : Fin (d r)) :
    matrixUnit e r i j * blockIdemp e r = matrixUnit e r i j := by
  apply e.injective
  simp [matrixUnit, blockIdemp, ← Pi.single_mul]

/-- If $W \le \mathbb{C}^U$ is fixed pointwise by $\psi(p_r)$ and invariant under all matrix units
$\psi(E_{r, i, j})$, then $\dim_{\mathbb{C}} W = d_r \cdot \dim_{\mathbb{C}} \psi(E_{r, 0, 0})(W)$.
-/
private lemma finrank_invariant_eq_mul_zero_block {R : ℕ} {d : Fin R → ℕ}
    (hd : ∀ r, NeZero (d r))
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (ψ : B →ₐ[ℂ] Matrix U U ℂ) (r : Fin R)
    (W : Submodule ℂ (U → ℂ))
    (hW_id : ∀ w ∈ W, (ψ (blockIdemp e r)).mulVec w = w)
    (hW_inv : ∀ i j : Fin (d r), ∀ w ∈ W, (ψ (matrixUnit e r i j)).mulVec w ∈ W) :
    have := hd r
    Module.finrank ℂ W =
      d r * Module.finrank ℂ (W.map (ψ (matrixUnit e r 0 0)).mulVecLin) := by
  have := hd r
  let P : Fin (d r) → ((U → ℂ) →ₗ[ℂ] (U → ℂ)) :=
    fun i ↦ (ψ (matrixUnit e r i i)).mulVecLin
  have hdecomp : Module.finrank ℂ W = ∑ i : Fin (d r), Module.finrank ℂ (W.map (P i)) := by
    refine finrank_eq_sum_finrank_map_of_orthog W P
      (fun i w hw ↦ hW_inv i i w hw) ?_ ?_
    · intro w hw
      have hsumM : ∑ i : Fin (d r), ψ (matrixUnit e r i i) = ψ (blockIdemp e r) := by
        rw [← map_sum, sum_matrixUnit_diag]
      calc
        ∑ i : Fin (d r), (ψ (matrixUnit e r i i)).mulVec w
          = (∑ i : Fin (d r), ψ (matrixUnit e r i i)).mulVec w :=
            sum_mulVec Finset.univ (fun i ↦ ψ (matrixUnit e r i i)) w
        _ = (ψ (blockIdemp e r)).mulVec w := by rw [hsumM]
        _ = w := hW_id w hw
    · intro i j w _
      simp only [P, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul, matrixUnit_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  have hiso : ∀ i : Fin (d r),
      Module.finrank ℂ (W.map (P i)) = Module.finrank ℂ (W.map (P 0)) := by
    intro i
    have hmem_to : ∀ u ∈ W.map (P 0), (ψ (matrixUnit e r i 0)).mulVec u ∈ W.map (P i) := by
      intro u hu
      rcases Submodule.mem_map.mp hu with ⟨w, hw, rfl⟩
      simp only [P, Matrix.mulVecLin_apply]
      have hw0 : (ψ (matrixUnit e r 0 0)).mulVec w ∈ W := hW_inv 0 0 w hw
      have hw1 : (ψ (matrixUnit e r i 0)).mulVec ((ψ (matrixUnit e r 0 0)).mulVec w) ∈ W :=
        hW_inv i 0 _ hw0
      refine Submodule.mem_map.mpr ⟨_, hw1, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul, matrixUnit_mul,
        ↓reduceIte]
    have hmem_inv : ∀ v ∈ W.map (P i), (ψ (matrixUnit e r 0 i)).mulVec v ∈ W.map (P 0) := by
      intro v hv
      rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
      simp only [P, Matrix.mulVecLin_apply]
      have hwi : (ψ (matrixUnit e r i i)).mulVec w ∈ W := hW_inv i i w hw
      have hw1 : (ψ (matrixUnit e r 0 i)).mulVec ((ψ (matrixUnit e r i i)).mulVec w) ∈ W :=
        hW_inv 0 i _ hwi
      refine Submodule.mem_map.mpr ⟨_, hw1, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul, matrixUnit_mul,
        ↓reduceIte]
    let φ : W.map (P 0) ≃ₗ[ℂ] W.map (P i) :=
      { toFun := fun u ↦ ⟨(ψ (matrixUnit e r i 0)).mulVec u.1, hmem_to u.1 u.2⟩
        map_add' := fun u₁ u₂ ↦ by ext1; exact Matrix.mulVec_add _ u₁.1 u₂.1
        map_smul' := fun c u ↦ by ext1; exact Matrix.mulVec_smul _ c u.1
        invFun := fun v ↦ ⟨(ψ (matrixUnit e r 0 i)).mulVec v.1, hmem_inv v.1 v.2⟩
        left_inv := fun u ↦ by
          ext1
          rcases Submodule.mem_map.mp u.2 with ⟨w, _, hw⟩
          simp only [P, Matrix.mulVecLin_apply] at hw
          change (ψ (matrixUnit e r 0 i)).mulVec ((ψ (matrixUnit e r i 0)).mulVec u.1) = u.1
          rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul,
            matrixUnit_mul]
          simp [matrixUnit_mul]
        right_inv := fun v ↦ by
          ext1
          rcases Submodule.mem_map.mp v.2 with ⟨w, _, hw⟩
          simp only [P, Matrix.mulVecLin_apply] at hw
          change (ψ (matrixUnit e r i 0)).mulVec ((ψ (matrixUnit e r 0 i)).mulVec v.1) = v.1
          rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul,
            matrixUnit_mul]
          simp [matrixUnit_mul] }
    exact (LinearEquiv.finrank_eq φ).symm
  rw [hdecomp]
  simp [hiso, P]

/-- Every unital algebra representation $\psi : B \to M_U(\mathbb{C})$ decomposes $\mathbb{C}^U$
with multiplicities $m_r \in \mathbb{N}$ satisfying $|U| = \sum_r d_r m_r$ and
$1 \le m_r \iff \psi(p_r) \neq 0$. -/
private lemma exists_rep_multiplicities {R : ℕ} {d : Fin R → ℕ}
    (hd : ∀ r, NeZero (d r))
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (ψ : B →ₐ[ℂ] Matrix U U ℂ) :
    ∃ m : Fin R → ℕ,
      Fintype.card U = ∑ r : Fin R, d r * m r ∧
      ∀ r : Fin R, (1 ≤ m r ↔ ψ (blockIdemp e r) ≠ 0) := by
  let W : Fin R → Submodule ℂ (U → ℂ) :=
    fun r ↦ LinearMap.range (ψ (blockIdemp e r)).mulVecLin
  let m : Fin R → ℕ := fun r ↦
    have := hd r
    Module.finrank ℂ ((W r).map (ψ (matrixUnit e r 0 0)).mulVecLin)
  have hdimW : ∀ r : Fin R, Module.finrank ℂ (W r) = d r * m r := fun r ↦
    finrank_invariant_eq_mul_zero_block hd e ψ r (W r)
      (by
        rintro _ ⟨u, rfl⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul, blockIdemp_mul,
          ↓reduceIte])
      (by
        rintro i j _ ⟨u, rfl⟩
        refine ⟨(ψ (matrixUnit e r i j)).mulVec u, ?_⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul,
          blockIdemp_mul_matrixUnit, matrixUnit_mul_blockIdemp])
  refine ⟨m, ?_, ?_⟩
  · have htop : Module.finrank ℂ (⊤ : Submodule ℂ (U → ℂ)) =
        ∑ r : Fin R, Module.finrank ℂ ((⊤ : Submodule ℂ (U → ℂ)).map
          (ψ (blockIdemp e r)).mulVecLin) := by
      refine finrank_eq_sum_finrank_map_of_orthog ⊤
        (fun r ↦ (ψ (blockIdemp e r)).mulVecLin)
        (fun _ _ _ ↦ trivial) ?_ ?_
      · intro w _
        have hsum1 : ∑ r : Fin R, ψ (blockIdemp e r) = 1 := by
          rw [← map_sum, sum_blockIdemp, map_one]
        calc
          ∑ r : Fin R, (ψ (blockIdemp e r)).mulVec w
            = (∑ r : Fin R, ψ (blockIdemp e r)).mulVec w :=
              sum_mulVec Finset.univ (fun r ↦ ψ (blockIdemp e r)) w
          _ = (1 : Matrix U U ℂ).mulVec w := by rw [hsum1]
          _ = w := Matrix.one_mulVec w
      · intro r₁ r₂ w _
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul, blockIdemp_mul]
        by_cases h : r₁ = r₂
        · subst h; simp
        · simp [h]
    have hcard : Module.finrank ℂ (⊤ : Submodule ℂ (U → ℂ)) = Fintype.card U := by
      rw [finrank_top, Module.finrank_pi ℂ]
    rw [hcard] at htop
    rw [htop]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Submodule.map_top]
    exact hdimW r
  · intro r
    have hdr : d r ≠ 0 := (hd r).out
    constructor
    · intro hm hzero
      have hWbot : W r = ⊥ := by simp [W, hzero]
      have h0 := hdimW r
      rw [hWbot, finrank_bot] at h0
      exact mul_ne_zero hdr (by omega) h0.symm
    · intro hne
      have hex : ∃ u : U → ℂ, (ψ (blockIdemp e r)).mulVec u ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        ext a b
        have hb := congrFun (hall (Pi.single b 1)) a
        simpa [Matrix.mulVec] using hb
      rcases hex with ⟨u, hu⟩
      have hW_ne : W r ≠ ⊥ := by
        intro hbot
        have hu_mem : (ψ (blockIdemp e r)).mulVec u ∈ W r := ⟨u, rfl⟩
        rw [hbot, Submodule.mem_bot] at hu_mem
        exact hu hu_mem
      by_contra hm0
      have hm_zero : m r = 0 := by omega
      have hW0 : Module.finrank ℂ (W r) = 0 := by rw [hdimW r, hm_zero, mul_zero]
      have hbot_eq : (⊥ : Submodule ℂ (U → ℂ)) = W r :=
        Submodule.eq_of_le_of_finrank_eq bot_le (by simp [hW0])
      exact hW_ne hbot_eq.symm

private lemma finrank_eq_sum_sq_of_algEquiv
    {R : ℕ} {d : Fin R → ℕ}
    (e : B ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    Module.finrank ℂ B = ∑ r : Fin R, d r * d r := by
  rw [LinearEquiv.finrank_eq e.toLinearEquiv, Module.finrank_pi_fintype ℂ]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Module.finrank_matrix]

private lemma branching_potential_le_and_sum_sq_eq
    {R R' : ℕ} {d : Fin R → ℕ} {d' : Fin R' → ℕ}
    (hdr_pos : ∀ r : Fin R, 1 ≤ d r) (hds_pos : ∀ s : Fin R', 1 ≤ d' s)
    (m : Fin R' → Fin R → ℕ)
    (hm_eq : ∀ s : Fin R', d' s = ∑ r : Fin R, d r * m s r)
    (hk_pos : ∀ r : Fin R, 1 ≤ ∑ s : Fin R', m s r) :
    2 * (∑ r : Fin R, d r) - R ≤ 2 * (∑ s : Fin R', d' s) - R' ∧
      (2 * (∑ r : Fin R, d r) - R = 2 * (∑ s : Fin R', d' s) - R' →
        ∑ r : Fin R, d r * d r = ∑ s : Fin R', d' s * d' s) := by
  let k : Fin R → ℕ := fun r ↦ ∑ s : Fin R', m s r
  let l : Fin R' → ℕ := fun s ↦ ∑ r : Fin R, m s r
  have hk_pos : ∀ r : Fin R, 1 ≤ k r := hk_pos
  have hl_pos : ∀ s : Fin R', 1 ≤ l s := by
    intro s
    have hds := hds_pos s
    rw [hm_eq s] at hds
    by_contra h0
    have hl0 : ∑ r : Fin R, m s r = 0 := Nat.eq_zero_of_not_pos h0
    rw [Finset.sum_eq_zero_iff] at hl0
    have hsum0 : ∑ r : Fin R, d r * m s r = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [hl0 r (Finset.mem_univ r)]
    rw [hsum0] at hds
    omega
  have hsum_d' : ∑ s : Fin R', d' s = ∑ r : Fin R, d r * k r := by
    calc
      ∑ s : Fin R', d' s = ∑ s : Fin R', ∑ r : Fin R, d r * m s r :=
        Finset.sum_congr rfl fun s _ ↦ hm_eq s
      _ = ∑ r : Fin R, ∑ s : Fin R', d r * m s r := Finset.sum_comm
      _ = ∑ r : Fin R, d r * k r :=
        Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum Finset.univ (fun s ↦ m s r) (d r)).symm
  have hM_eq : ∑ r : Fin R, k r = ∑ s : Fin R', l s := Finset.sum_comm
  have hR_le_A : R ≤ ∑ r : Fin R, d r := by
    calc R = ∑ _r : Fin R, 1 := by simp
      _ ≤ ∑ r : Fin R, d r := Finset.sum_le_sum fun r _ ↦ hdr_pos r
  have hR'_le_A' : R' ≤ ∑ s : Fin R', d' s := by
    calc R' = ∑ _s : Fin R', 1 := by simp
      _ ≤ ∑ s : Fin R', d' s := Finset.sum_le_sum fun s _ ↦ hds_pos s
  have hR_le_M : R ≤ ∑ r : Fin R, k r := by
    calc R = ∑ _r : Fin R, 1 := by simp
      _ ≤ ∑ r : Fin R, k r := Finset.sum_le_sum fun r _ ↦ hk_pos r
  have hR'_le_M : R' ≤ ∑ r : Fin R, k r := by
    rw [hM_eq]
    calc R' = ∑ _s : Fin R', 1 := by simp
      _ ≤ ∑ s : Fin R', l s := Finset.sum_le_sum fun s _ ↦ hl_pos s
  have _hA_le_A' : ∑ r : Fin R, d r ≤ ∑ s : Fin R', d' s := by
    rw [hsum_d']
    exact Finset.sum_le_sum fun r _ ↦ Nat.le_mul_of_pos_right (d r) (hk_pos r)
  have hdiff_ge : ∑ r : Fin R, d r + ∑ r : Fin R, k r ≤ ∑ s : Fin R', d' s + R := by
    have hpt : ∀ r : Fin R, d r + k r ≤ d r * k r + 1 := fun r ↦ by
      have := hdr_pos r; have := hk_pos r
      nlinarith [Nat.zero_le ((d r - 1) * (k r - 1))]
    calc
      ∑ r : Fin R, d r + ∑ r : Fin R, k r = ∑ r : Fin R, (d r + k r) :=
        Finset.sum_add_distrib.symm
      _ ≤ ∑ r : Fin R, (d r * k r + 1) := Finset.sum_le_sum fun r _ ↦ hpt r
      _ = (∑ r : Fin R, d r * k r) + R := by simp [Finset.sum_add_distrib]
      _ = ∑ s : Fin R', d' s + R := by rw [← hsum_d']
  refine ⟨by omega, fun hpot_eq ↦ ?_⟩
  have hR_eq : R = R' := by omega
  have hM_eq_R : ∑ r : Fin R, k r = R := by omega
  have hk_eq_one : ∀ r : Fin R, k r = 1 := by
    by_contra hall; push Not at hall; rcases hall with ⟨r₀, hr₀⟩
    have hr₀_gt : 2 ≤ k r₀ := by have := hk_pos r₀; omega
    have hgt : R < ∑ r : Fin R, k r :=
      calc R = ∑ _r : Fin R, 1 := by simp
        _ < ∑ r : Fin R, k r :=
          Finset.sum_lt_sum (fun r _ ↦ hk_pos r) ⟨r₀, Finset.mem_univ r₀, by omega⟩
    omega
  have hl_eq_one : ∀ s : Fin R', l s = 1 := by
    have _hM_eq_R' : ∑ s : Fin R', l s = R' := by omega
    by_contra hall; push Not at hall; rcases hall with ⟨s₀, hs₀⟩
    have hs₀_gt : 2 ≤ l s₀ := by have := hl_pos s₀; omega
    have hgt : R' < ∑ s : Fin R', l s :=
      calc R' = ∑ _s : Fin R', 1 := by simp
        _ < ∑ s : Fin R', l s :=
          Finset.sum_lt_sum (fun s _ ↦ hl_pos s) ⟨s₀, Finset.mem_univ s₀, by omega⟩
    omega
  have hex_g : ∀ r : Fin R, ∃ s : Fin R', m s r = 1 ∧ ∀ t : Fin R', t ≠ s → m t r = 0 := by
    intro r
    have hk1 : ∑ s : Fin R', m s r = 1 := hk_eq_one r
    have hex_pos : ∃ s : Fin R', 0 < m s r := by
      by_contra h0; push Not at h0
      have hsum0 : ∑ s : Fin R', m s r = 0 :=
        Finset.sum_eq_zero fun s _ ↦ Nat.eq_zero_of_le_zero (h0 s)
      omega
    rcases hex_pos with ⟨s, hs⟩
    refine ⟨s, ?_, ?_⟩
    · have hle := Finset.single_le_sum (f := fun t ↦ m t r)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
      omega
    · intro t hts
      have hpair := Finset.add_le_sum (f := fun u ↦ m u r) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ s) (Finset.mem_univ t) hts.symm
      omega
  choose g hg_one hg_zero using hex_g
  have hg_surj : Function.Surjective g := by
    intro s
    have hl1 : ∑ r : Fin R, m s r = 1 := hl_eq_one s
    have hex_r : ∃ r : Fin R, 0 < m s r := by
      by_contra h0; push Not at h0
      have hsum0 : ∑ r : Fin R, m s r = 0 :=
        Finset.sum_eq_zero fun r _ ↦ Nat.eq_zero_of_le_zero (h0 r)
      omega
    rcases hex_r with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    by_contra hne
    have := hg_zero r s (Ne.symm hne)
    omega
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, by simp [hR_eq]⟩
  let eg : Fin R ≃ Fin R' := Equiv.ofBijective g hg_bij
  have hd_eq : ∀ r : Fin R, d' (eg r) = d r := by
    intro r
    change d' (g r) = d r
    rw [hm_eq (g r), Finset.sum_eq_single r
      (fun r' _ hr' ↦ by simp [hg_zero r' (g r) fun heq ↦ hr' (hg_bij.1 heq.symm)])
      (fun h ↦ absurd (Finset.mem_univ r) h)]
    simp [hg_one r]
  rw [← eg.sum_comp (fun s ↦ d' s * d' s)]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [hd_eq r]

/-- Given an injective unital $\mathbb{C}$-algebra homomorphism between products of matrix algebras,
the potential $2 \sum_r d_r - R$ is monotone, and equality forces equal $\mathbb{C}$-dimensions. -/
private lemma potential_le_and_finrank_eq_of_injective
    {B₁ B₂ : Type*} [Ring B₁] [Algebra ℂ B₁] [Ring B₂] [Algebra ℂ B₂]
    {R : ℕ} {d : Fin R → ℕ} (hd : ∀ r, NeZero (d r))
    (e₁ : B₁ ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    {R' : ℕ} {d' : Fin R' → ℕ} (hd' : ∀ s, NeZero (d' s))
    (e₂ : B₂ ≃ₐ[ℂ] Π s : Fin R', Matrix (Fin (d' s)) (Fin (d' s)) ℂ)
    (ι : B₁ →ₐ[ℂ] B₂) (hι : Function.Injective ι) :
    2 * (∑ r : Fin R, d r) - R ≤ 2 * (∑ s : Fin R', d' s) - R' ∧
      (2 * (∑ r : Fin R, d r) - R = 2 * (∑ s : Fin R', d' s) - R' →
        Module.finrank ℂ B₁ = Module.finrank ℂ B₂) := by
  let ψ (s : Fin R') : B₁ →ₐ[ℂ] Matrix (Fin (d' s)) (Fin (d' s)) ℂ :=
    (Pi.evalAlgHom ℂ (fun t : Fin R' ↦ Matrix (Fin (d' t)) (Fin (d' t)) ℂ) s).comp
      (e₂.toAlgHom.comp ι)
  have hex : ∀ s : Fin R', ∃ m : Fin R → ℕ,
      d' s = ∑ r : Fin R, d r * m r ∧
      ∀ r : Fin R, (1 ≤ m r ↔ ψ s (blockIdemp e₁ r) ≠ 0) := by
    intro s
    rcases exists_rep_multiplicities hd e₁ (ψ s) with ⟨m, hm_sum, hm_pos⟩
    rw [Fintype.card_fin] at hm_sum
    exact ⟨m, hm_sum, hm_pos⟩
  choose m hm_eq hm_pos using hex
  have hk_pos : ∀ r : Fin R, 1 ≤ ∑ s : Fin R', m s r := by
    intro r
    have hp_ne : e₂ (ι (blockIdemp e₁ r)) ≠ 0 := fun h0 ↦
      blockIdemp_ne_zero hd e₁ r (hι (e₂.injective (by simpa using h0)))
    have hex_s : ∃ s : Fin R', ψ s (blockIdemp e₁ r) ≠ 0 := by
      by_contra hall; push Not at hall; exact hp_ne (funext hall)
    rcases hex_s with ⟨s₀, hs₀⟩
    exact le_trans ((hm_pos s₀ r).mpr hs₀)
      (Finset.single_le_sum (f := fun s ↦ m s r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀))
  have hbr := branching_potential_le_and_sum_sq_eq
    (fun r ↦ Nat.one_le_iff_ne_zero.mpr (hd r).out)
    (fun s ↦ Nat.one_le_iff_ne_zero.mpr (hd' s).out)
    m hm_eq hk_pos
  refine ⟨hbr.1, fun hpot_eq ↦ ?_⟩
  rw [finrank_eq_sum_sq_of_algEquiv e₁, finrank_eq_sum_sq_of_algEquiv e₂]
  exact hbr.2 hpot_eq

end BlockRep

section StarAlgPotentialTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every Wedderburn--Artin decomposition of $\mathcal{B}$ yields the same potential
`starAlgPotential ℬ = 2 * ∑ r, d r - R`. -/
theorem starAlgPotential_eq_of_algEquiv
    (ℬ : StarSubalgebra ℂ (Matrix V V ℂ)) {R : ℕ} {d : Fin R → ℕ}
    (hd : ∀ r, NeZero (d r))
    (e : ℬ ≃ₐ[ℂ] Π r : Fin R, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    starAlgPotential ℬ = 2 * (∑ r : Fin R, d r) - R := by
  rcases exists_starAlgPotential_decomp ℬ with ⟨R₀, d₀, hd₀, ⟨e₀⟩, hpot⟩
  rw [hpot]
  have hle₁ := (potential_le_and_finrank_eq_of_injective hd₀ e₀ hd e (AlgHom.id ℂ ℬ)
    Function.injective_id).1
  have hle₂ := (potential_le_and_finrank_eq_of_injective hd e hd₀ e₀ (AlgHom.id ℂ ℬ)
    Function.injective_id).1
  omega

/-- For any unital $\mathbb{C}$-$*$-subalgebra $\mathcal{B} \subseteq M_V(\mathbb{C})$, the
Wedderburn--Artin potential satisfies $\Phi(\mathcal{B}) \le 2 |V|$. -/
theorem starAlgPotential_le_two_mul_card
    (ℬ : StarSubalgebra ℂ (Matrix V V ℂ)) :
    starAlgPotential ℬ ≤ 2 * Fintype.card V := by
  rcases exists_starAlgPotential_decomp ℬ with ⟨R, d, hd, ⟨e⟩, hpot⟩
  let ψ : ℬ →ₐ[ℂ] Matrix V V ℂ := ℬ.toSubalgebra.val
  rcases exists_rep_multiplicities hd e ψ with ⟨m, hcard, hm_pos⟩
  have hm_one : ∀ r : Fin R, 1 ≤ m r := by
    intro r
    refine (hm_pos r).mpr ?_
    intro h0
    apply blockIdemp_ne_zero hd e r
    exact Subtype.ext h0
  have hsum_le : ∑ r : Fin R, d r ≤ Fintype.card V := by
    rw [hcard]
    exact Finset.sum_le_sum fun r _ ↦ Nat.le_mul_of_pos_right (d r) (hm_one r)
  omega

/-- Monotonicity of the Wedderburn--Artin potential under inclusion of unital $*$-subalgebras. -/
theorem starAlgPotential_mono {ℬ ℬ' : StarSubalgebra ℂ (Matrix V V ℂ)}
    (h : ℬ ≤ ℬ') : starAlgPotential ℬ ≤ starAlgPotential ℬ' := by
  rcases exists_starAlgPotential_decomp ℬ with ⟨R, d, hd, ⟨e⟩, hpot⟩
  rcases exists_starAlgPotential_decomp ℬ' with ⟨R', d', hd', ⟨e'⟩, hpot'⟩
  rw [hpot, hpot']
  exact (potential_le_and_finrank_eq_of_injective hd e hd' e'
    (Subalgebra.inclusion h) (Subalgebra.inclusion_injective h)).1

/-- Strict monotonicity of the Wedderburn--Artin potential under strict inclusion of unital
$*$-subalgebras of $M_V(\mathbb{C})$. -/
theorem starAlgPotential_lt_of_lt {ℬ ℬ' : StarSubalgebra ℂ (Matrix V V ℂ)}
    (h : ℬ < ℬ') : starAlgPotential ℬ < starAlgPotential ℬ' := by
  rcases exists_starAlgPotential_decomp ℬ with ⟨R, d, hd, ⟨e⟩, hpot⟩
  rcases exists_starAlgPotential_decomp ℬ' with ⟨R', d', hd', ⟨e'⟩, hpot'⟩
  rw [hpot, hpot']
  have hmain := potential_le_and_finrank_eq_of_injective hd e hd' e'
    (Subalgebra.inclusion h.le) (Subalgebra.inclusion_injective h.le)
  by_contra hnot_lt
  have heq_pot : 2 * (∑ r : Fin R, d r) - R = 2 * (∑ s : Fin R', d' s) - R' := by
    have := hmain.1
    omega
  have hfinrank := hmain.2 heq_pot
  have hfin_sub :
      Module.finrank ℂ (Subalgebra.toSubmodule ℬ.toSubalgebra) =
        Module.finrank ℂ (Subalgebra.toSubmodule ℬ'.toSubalgebra) :=
    hfinrank
  have hle_sub :
      Subalgebra.toSubmodule ℬ.toSubalgebra ≤ Subalgebra.toSubmodule ℬ'.toSubalgebra :=
    h.le
  have heq_sub := Submodule.eq_of_le_of_finrank_eq hle_sub hfin_sub
  have heq_alg : ℬ = ℬ' :=
    StarSubalgebra.toSubalgebra_injective (Subalgebra.toSubmodule_injective heq_sub)
  exact h.ne heq_alg

private lemma val_le_of_strictMono_fin {n : ℕ} {g : Fin n → ℕ}
    (hg : StrictMono g) : ∀ k : Fin n, k.1 ≤ g k
  | ⟨0, _⟩ => Nat.zero_le _
  | ⟨k + 1, hk⟩ => by
    have hprev : k ≤ g ⟨k, Nat.lt_of_succ_lt hk⟩ :=
      val_le_of_strictMono_fin hg ⟨k, Nat.lt_of_succ_lt hk⟩
    have hlt : g ⟨k, Nat.lt_of_succ_lt hk⟩ < g ⟨k + 1, hk⟩ :=
      hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hprev hlt)

/-- Every strictly increasing chain $\mathcal{B}_0 < \mathcal{B}_1 < \dots < \mathcal{B}_L$ of
unital $\mathbb{C}$-$*$-subalgebras of $M_V(\mathbb{C})$ has length $L \le 2 |V|$. -/
theorem length_le_two_mul_card_of_strictMono {L : ℕ}
    (f : Fin (L + 1) → StarSubalgebra ℂ (Matrix V V ℂ)) (hf : StrictMono f) :
    L ≤ 2 * Fintype.card V := by
  have hg : StrictMono (fun k : Fin (L + 1) ↦ starAlgPotential (f k)) :=
    fun _ _ hab ↦ starAlgPotential_lt_of_lt (hf hab)
  calc
    L = (Fin.last L).1 := rfl
    _ ≤ starAlgPotential (f (Fin.last L)) := val_le_of_strictMono_fin hg (Fin.last L)
    _ ≤ 2 * Fintype.card V := starAlgPotential_le_two_mul_card (f (Fin.last L))

end StarAlgPotentialTheorems

section ConcreteFinTwo

/-- On $M_2(\mathbb{C})$, the bottom scalar $*$-subalgebra
$\mathbb{C} \cdot I_2 \cong M_1(\mathbb{C})$ has Wedderburn--Artin potential $1$. -/
theorem starAlgPotential_bot_fin_two :
    starAlgPotential (⊥ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  let eBot : (⊥ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ≃ₐ[ℂ]
      (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :=
    AlgEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
      ⟨fun x y h ↦ Subtype.ext (congrArg Subtype.val h), fun y ↦ ⟨⟨y.1, y.2⟩, rfl⟩⟩
  let eC : ℂ ≃ₐ[ℂ] Π _r : Fin 1, Matrix (Fin 1) (Fin 1) ℂ :=
    AlgEquiv.ofBijective
      (AlgHom.pi fun _ : Fin 1 ↦ Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ))
      ⟨fun c₁ c₂ h ↦ by
        have h0 := congrFun (congrFun (congrFun h 0) 0) 0
        simpa [Algebra.algebraMap_eq_smul_one] using h0,
      fun f ↦ ⟨f 0 0 0, by
        ext r i j
        fin_cases r; fin_cases i; fin_cases j
        simp [Algebra.algebraMap_eq_smul_one]⟩⟩
  let e : (⊥ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ≃ₐ[ℂ]
      Π r : Fin 1, Matrix (Fin ((fun _ ↦ 1) r)) (Fin ((fun _ ↦ 1) r)) ℂ :=
    (eBot.trans (Algebra.botEquiv ℂ (Matrix (Fin 2) (Fin 2) ℂ))).trans eC
  rw [starAlgPotential_eq_of_algEquiv ⊥ (fun _ ↦ inferInstance) e]
  simp

/-- On $M_2(\mathbb{C})$, the top $*$-subalgebra $M_2(\mathbb{C})$ has Wedderburn--Artin potential
$2 \cdot 2 - 1 = 3$. -/
theorem starAlgPotential_top_fin_two :
    starAlgPotential (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) = 3 := by
  let eTop : (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ≃ₐ[ℂ]
      Π r : Fin 1, Matrix (Fin ((fun _ ↦ 2) r)) (Fin ((fun _ ↦ 2) r)) ℂ :=
    { toFun := fun x _ ↦ x.1
      invFun := fun f ↦ ⟨f 0, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        ext r i j
        fin_cases r
        rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  rw [starAlgPotential_eq_of_algEquiv ⊤ (fun _ ↦ inferInstance) eTop]
  simp

end ConcreteFinTwo

end MatrixUnitsAndBounds

end PaperLib.WeisfeilerLeman
