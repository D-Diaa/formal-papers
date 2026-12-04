/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.GreenPolynomial
public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet

import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary

/-!
# Hall–Littlewood `q_r(x; t)` Generators and Plethystic Scaling Endomorphism

Develops Macdonald's generating symmetric polynomials $q_r(x; t)$ and their multiplicative
products $q_\mu(x; t)$ (`HallLittlewood.qGenHL`, `HallLittlewood.qGenPartHL`), the normalized dual
Hall–Littlewood polynomials $Q_\mu(x; t) = b_\mu(t) P_\mu(x; t)$
(`HallLittlewood.hallLittlewoodQ`),
their stable counterparts (`HallLittlewood.stableQGen`, `HallLittlewood.stableQGenPart`,
`HallLittlewood.stableQGenPartDeg`), the plethystic scaling algebra endomorphism
$\varphi_t : \Lambda_R \to \Lambda_R$ (`HallLittlewood.plethysticScaleAlgHom`), and the deformed
Hall duality $\langle q_\mu(t), m_\nu \rangle_t = \delta_{\mu,\nu}$.

## Main declarations

- `HallLittlewood.qGenHL`, `HallLittlewood.qGenPartHL`, `HallLittlewood.hallLittlewoodQ`
- `HallLittlewood.stableQGen`, `HallLittlewood.stableQGenPart`,
  `HallLittlewood.stableQGenPartDeg`
- `HallLittlewood.degreeScaleAlgHom`, `HallLittlewood.plethysticScaleAlgHom`,
  `HallLittlewood.plethysticScale_stableHsymmPart`
- `HallLittlewood.stableHallInnerDeformed_stableQGenPartDeg_stableMsymm`
-/

public section

namespace HallLittlewood

open TauCeti DirectSum Finset MvPolynomial Equiv
open scoped Polynomial
open YoungDiagram (ofPartition card_ofPartition)

section QGenerators

private theorem aeval_snoc_zero_esymm_fin {R : Type*} [CommRing R] (d k : ℕ) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (esymm (Fin (d + 1)) R k) = esymm (Fin d) R k := by
  have h := aeval_snoc_zero_stableSymmetricProj d (stableEsymm R k)
  rwa [coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableEsymm] at h

private theorem aeval_snoc_zero_hsymm_fin {R : Type*} [CommRing R] (d k : ℕ) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (hsymm (Fin (d + 1)) R k) = hsymm (Fin d) R k := by
  have h := aeval_snoc_zero_stableSymmetricProj d (stableHsymm R k)
  rwa [coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stableHsymm] at h

private theorem map_esymm_poly {σ R S : Type*} [Fintype σ] [CommRing R] [CommRing S]
    (f : R →+* S) (k : ℕ) : MvPolynomial.map f (esymm σ R k) = esymm σ S k := by
  simp only [esymm, map_sum, map_prod, map_X]

private theorem map_hsymm_poly {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    MvPolynomial.map f (hsymm σ R k) = hsymm σ S k := by
  simp only [hsymm_eq_sum_piAntidiag, map_sum, map_prod, map_pow, map_X]

/-- Macdonald's Hall–Littlewood generating symmetric polynomial
$q_r(x; t) = \sum_{a+b=r} (-t)^a e_a(x) h_b(x)$. -/
noncomputable def qGenHL (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    (r : ℕ) (t : R) : MvPolynomial σ R :=
  ∑ p ∈ antidiagonal r, (-t) ^ p.1 • (esymm σ R p.1 * hsymm σ R p.2)

/-- Definitional expansion of `HallLittlewood.qGenHL`. -/
theorem qGenHL_def (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    (r : ℕ) (t : R) :
    qGenHL σ R r t = ∑ p ∈ antidiagonal r, (-t) ^ p.1 • (esymm σ R p.1 * hsymm σ R p.2) :=
  (rfl)

/-- Scalar base change commutes with `HallLittlewood.qGenHL`. -/
@[simp] theorem map_qGenHL {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ) (t : R) :
    MvPolynomial.map f (qGenHL σ R r t) = qGenHL σ S r (f t) := by
  simp only [qGenHL_def, map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    map_C, map_pow, map_neg, map_esymm_poly, map_hsymm_poly]

/-- `qGenHL σ R 0 t` equals `1`. -/
@[simp] theorem qGenHL_zero (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    (t : R) : qGenHL σ R 0 t = 1 := by
  simp [qGenHL_def]

/-- Evaluating `qGenHL σ R r 0` at `t = 0` recovers the complete homogeneous polynomial `h_r`. -/
@[simp] theorem qGenHL_eval_zero (σ : Type*) [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] (r : ℕ) : qGenHL σ R r 0 = hsymm σ R r := by
  rw [qGenHL_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
  · simp
  · intro a _ ha; simp [neg_zero, zero_pow ha]
  · intro h; exact absurd (mem_range.mpr (Nat.succ_pos r)) h

/-- `qGenHL σ R r t` is symmetric in `σ`. -/
theorem isSymmetric_qGenHL (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    (r : ℕ) (t : R) : (qGenHL σ R r t).IsSymmetric := fun τ ↦ by
  rw [qGenHL_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_mul, esymm_isSymmetric σ R p.1 τ, hsymm_isSymmetric σ R p.2 τ]

/-- `qGenHL σ R r t` is homogeneous of degree `r`. -/
theorem isHomogeneous_qGenHL (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    (r : ℕ) (t : R) : (qGenHL σ R r t).IsHomogeneous r := by
  rw [qGenHL_def]
  refine IsHomogeneous.sum _ _ _ fun p hp ↦ ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← Finset.mem_antidiagonal.mp hp]
  exact IsHomogeneous.C_mul ((isHomogeneous_esymm p.1).mul (isHomogeneous_hsymm p.2)) _

/-- Restricting the last variable of `qGenHL (Fin (d + 1))` to `0` yields `qGenHL (Fin d)`. -/
theorem aeval_snoc_zero_qGenHL (R : Type*) [CommRing R] (d r : ℕ) (t : R) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (qGenHL (Fin (d + 1)) R r t) =
      qGenHL (Fin d) R r t := by
  rw [qGenHL_def, qGenHL_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_mul, aeval_snoc_zero_esymm_fin, aeval_snoc_zero_hsymm_fin]

/-- Multiplicative partition-indexed product $q_\mu(x; t) = \prod_{r \in \mu} q_r(x; t)$. -/
noncomputable def qGenPartHL (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    {n : ℕ} (μ : n.Partition) (t : R) : MvPolynomial σ R :=
  (μ.parts.map fun r ↦ qGenHL σ R r t).prod

/-- Definitional expansion of `HallLittlewood.qGenPartHL`. -/
theorem qGenPartHL_def (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    {n : ℕ} (μ : n.Partition) (t : R) :
    qGenPartHL σ R μ t = (μ.parts.map fun r ↦ qGenHL σ R r t).prod := (rfl)

/-- Scalar base change commutes with `HallLittlewood.qGenPartHL`. -/
@[simp] theorem map_qGenPartHL {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (μ : n.Partition) (t : R) :
    MvPolynomial.map f (qGenPartHL σ R μ t) = qGenPartHL σ S μ (f t) := by
  simp only [qGenPartHL_def, map_multiset_prod, Multiset.map_map, Function.comp_def, map_qGenHL]

/-- `qGenPartHL σ R μ t` is symmetric in `σ`. -/
theorem isSymmetric_qGenPartHL (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    {n : ℕ} (μ : n.Partition) (t : R) : (qGenPartHL σ R μ t).IsSymmetric := fun τ ↦ by
  rw [qGenPartHL_def, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun r _ ↦ isSymmetric_qGenHL σ R r t τ)

/-- `qGenPartHL σ R μ t` is homogeneous of degree `n` for `μ : n.Partition`. -/
theorem isHomogeneous_qGenPartHL (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    {n : ℕ} (μ : n.Partition) (t : R) : (qGenPartHL σ R μ t).IsHomogeneous n := by
  suffices h : (qGenPartHL σ R μ t).IsHomogeneous μ.parts.sum by rwa [μ.parts_sum] at h
  rw [qGenPartHL_def]
  induction μ.parts using Multiset.induction with
  | empty => simpa using isHomogeneous_one σ R
  | cons a s ih =>
    simpa only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] using
      (isHomogeneous_qGenHL σ R a t).mul ih

/-- Restricting the last variable of `qGenPartHL (Fin (d + 1))` to `0` yields
`qGenPartHL (Fin d)`. -/
theorem aeval_snoc_zero_qGenPartHL (R : Type*) [CommRing R] (d : ℕ) {n : ℕ}
    (μ : n.Partition) (t : R) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (qGenPartHL (Fin (d + 1)) R μ t) = qGenPartHL (Fin d) R μ t := by
  rw [qGenPartHL_def, qGenPartHL_def, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun r _ ↦ aeval_snoc_zero_qGenHL R d r t)

/-- Normalized dual Hall–Littlewood polynomial $Q_\mu(x; t) = b_\mu(t) P_\mu(x; t)$. -/
noncomputable def hallLittlewoodQ (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    MvPolynomial (Fin n) R :=
  C (hlB μ t) * hallLittlewoodP R n μ t

/-- Definitional expansion of `HallLittlewood.hallLittlewoodQ`. -/
theorem hallLittlewoodQ_def (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    hallLittlewoodQ R n μ t = C (hlB μ t) * hallLittlewoodP R n μ t := (rfl)

/-- Scalar base change commutes with `HallLittlewood.hallLittlewoodQ`. -/
@[simp] theorem map_hallLittlewoodQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (μ : YoungDiagram) (t : R) :
    MvPolynomial.map f (hallLittlewoodQ R n μ t) = hallLittlewoodQ S n μ (f t) := by
  rw [hallLittlewoodQ_def, hallLittlewoodQ_def, map_mul, map_C, map_hlB, map_hallLittlewoodP]

/-- Evaluating `hallLittlewoodQ R n μ 0` at `t = 0` yields `diagramSchurPoly n R μ`. -/
@[simp] theorem hallLittlewoodQ_eval_zero (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) :
    hallLittlewoodQ R n μ 0 = diagramSchurPoly n R μ := by
  rw [hallLittlewoodQ_def, hlB_eval_zero, map_one, one_mul, hallLittlewoodP_eval_zero]

/-- Evaluating `hallLittlewoodQ R n (ofPartition μ) 0` at `t = 0` yields `schurPoly (Fin n) R μ`. -/
theorem hallLittlewoodQ_eval_zero_ofPartition (R : Type*) [CommRing R] {d : ℕ} (n : ℕ)
    (μ : d.Partition) :
    hallLittlewoodQ R n (ofPartition μ) 0 = schurPoly (Fin n) R μ := by
  rw [hallLittlewoodQ_eval_zero, schurPoly_eq_rename, rename_diagramSchurPoly]

/-- Restricting the last variable of `hallLittlewoodQ R (n + 1)` to `0` yields
`hallLittlewoodQ R n`. -/
theorem aeval_snoc_zero_hallLittlewoodQ (R : Type*) [CommRing R] (n : ℕ)
    (μ : YoungDiagram) (t : R) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0)
        (hallLittlewoodQ R (n + 1) μ t) = hallLittlewoodQ R n μ t := by
  rw [hallLittlewoodQ_def, hallLittlewoodQ_def, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
    aeval_snoc_zero_hallLittlewoodP]

/-- Projecting `TauCeti.stableHallLittlewoodQ` to `Fin d` recovers `hallLittlewoodQ`. -/
theorem coe_stableSymmetricProj_stableHallLittlewoodQ {R : Type*} [CommRing R] {n d : ℕ}
    (μ : n.Partition) (t : R) :
    (stableSymmetricProj R n d (stableHallLittlewoodQ R μ t) : MvPolynomial (Fin d) R) =
      hallLittlewoodQ R d (ofPartition μ) t := by
  rw [stableHallLittlewoodQ_def, map_smul, Submodule.coe_smul,
    coe_stableSymmetricProj_stableHallLittlewoodP, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    ← hallLittlewoodQ_def]

/-- The stable Hall–Littlewood generating symmetric function $q_r(t) \in \Lambda_R$. -/
noncomputable def stableQGen (R : Type*) [CommRing R] (r : ℕ) (t : R) : SymmetricFunction R :=
  ∑ p ∈ antidiagonal r,
    (-t) ^ p.1 •
      (DirectSum.of _ p.1 (stableEsymm R p.1) * DirectSum.of _ p.2 (stableHsymm R p.2))

/-- Definitional expansion of `HallLittlewood.stableQGen`. -/
theorem stableQGen_def (R : Type*) [CommRing R] (r : ℕ) (t : R) :
    stableQGen R r t = ∑ p ∈ antidiagonal r,
      (-t) ^ p.1 •
        (DirectSum.of _ p.1 (stableEsymm R p.1) * DirectSum.of _ p.2 (stableHsymm R p.2)) :=
  (rfl)

/-- The multiplicative partition-indexed stable symmetric function $q_\mu(t) \in \Lambda_R$. -/
noncomputable def stableQGenPart (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) (t : R) :
    SymmetricFunction R :=
  (μ.parts.map fun r ↦ stableQGen R r t).prod

/-- Definitional expansion of `HallLittlewood.stableQGenPart`. -/
theorem stableQGenPart_def (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) (t : R) :
    stableQGenPart R μ t = (μ.parts.map fun r ↦ stableQGen R r t).prod := (rfl)

/-- Degree-$n$ homogeneous component $q_\mu(t) \in \Lambda_R^n$. -/
noncomputable def stableQGenPartDeg (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) (t : R) :
    stableSymmetricSubmodule R n :=
  (stableQGenPart R μ t) n

/-- Definitional expansion of `HallLittlewood.stableQGenPartDeg`. -/
theorem stableQGenPartDeg_def (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) (t : R) :
    stableQGenPartDeg R μ t = (stableQGenPart R μ t) n := (rfl)

private theorem specialization_stableQGen (R : Type*) [CommRing R] (d r : ℕ) (t : R) :
    SymmetricFunction.specialization R d (stableQGen R r t) = qGenHL (Fin d) R r t := by
  rw [stableQGen_def, qGenHL_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_mul, SymmetricFunction.specialization_of,
    SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableEsymm,
    coe_stableSymmetricProj_stableHsymm]

private theorem stableQGen_eq_of (R : Type*) [CommRing R] (r : ℕ) (t : R) :
    stableQGen R r t = DirectSum.of _ r ((stableQGen R r t) r) := by
  have hof : ∃ f : stableSymmetricSubmodule R r,
      stableQGen R r t = DirectSum.of _ r f := by
    rw [stableQGen_def]
    have hsum : ∀ p : ℕ × ℕ, p ∈ antidiagonal r → ∃ f : stableSymmetricSubmodule R r,
        (-t) ^ p.1 •
          (DirectSum.of _ p.1 (stableEsymm R p.1) *
            DirectSum.of _ p.2 (stableHsymm R p.2) : SymmetricFunction R) =
          DirectSum.of _ r f := by
      intro p hp
      have hpeq : p.1 + p.2 = r := mem_antidiagonal.mp hp
      refine ⟨(-t) ^ p.1 • (hpeq ▸ stableSymmetricMul R p.1 p.2
        (stableEsymm R p.1) (stableHsymm R p.2)), ?_⟩
      rw [DirectSum.of_smul, DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule]
      congr 1
      cases hpeq
      rfl
    choose f hf using fun p : {p : ℕ × ℕ // p ∈ antidiagonal r} ↦ hsum p.1 p.2
    refine ⟨∑ p ∈ (antidiagonal r).attach, f p, ?_⟩
    rw [map_sum, ← Finset.sum_attach (antidiagonal r)]
    exact Finset.sum_congr rfl fun p _ ↦ hf p
  obtain ⟨f, hf⟩ := hof
  rw [hf, DirectSum.of_eq_same]

/-- Embedding `stableQGenPartDeg R μ t` into degree `n` recovers `stableQGenPart R μ t`. -/
theorem of_stableQGenPartDeg {R : Type*} [CommRing R] {n : ℕ} (μ : n.Partition) (t : R) :
    (DirectSum.of _ n (stableQGenPartDeg R μ t) : SymmetricFunction R) =
      stableQGenPart R μ t := by
  have hprod : ∀ (s : Multiset ℕ) (m : ℕ), s.sum = m →
      ∃ f : stableSymmetricSubmodule R m,
        (s.map fun r ↦ stableQGen R r t).prod = DirectSum.of _ m f := by
    intro s
    induction s using Multiset.induction with
    | empty =>
      intro m hm
      subst hm
      exact ⟨stableSymmetricOne R, SymmetricFunction.of_stableSymmetricOne.symm⟩
    | cons a s ih =>
      intro m hm
      obtain ⟨fs, hfs⟩ := ih s.sum rfl
      have hsum : a + s.sum = m := (Multiset.sum_cons a s).symm.trans hm
      refine ⟨hsum ▸ stableSymmetricMul R a s.sum ((stableQGen R a t) a) fs, ?_⟩
      conv_lhs => rw [Multiset.map_cons, Multiset.prod_cons, hfs, stableQGen_eq_of R a t]
      rw [DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule]
      cases hsum
      rfl
  obtain ⟨f, hf⟩ := hprod μ.parts n μ.parts_sum
  rw [stableQGenPartDeg_def, stableQGenPart_def, hf, DirectSum.of_eq_same]

/-- Projecting `stableQGenPartDeg R μ t` to `Fin d` recovers `qGenPartHL (Fin d) R μ t`. -/
@[simp] theorem coe_stableSymmetricProj_stableQGenPartDeg {R : Type*} [CommRing R] {n d : ℕ}
    (μ : n.Partition) (t : R) :
    (stableSymmetricProj R n d (stableQGenPartDeg R μ t) : MvPolynomial (Fin d) R) =
      qGenPartHL (Fin d) R μ t := by
  rw [← SymmetricFunction.specialization_of, of_stableQGenPartDeg, stableQGenPart_def,
    qGenPartHL_def, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun r _ ↦ specialization_stableQGen R d r t)

end QGenerators

section PlethysticScaleAlgHom

variable (R : Type*) [CommRing R]

private noncomputable def degreeScaleComponent (c : R) (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] SymmetricFunction R :=
  c ^ n • DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n

private theorem degreeScaleComponent_gOne (c : R) :
    degreeScaleComponent R c 0
      (GradedMonoid.GOne.one (A := fun n ↦ stableSymmetricSubmodule R n)) = 1 := by
  change c ^ 0 • (DirectSum.of _ 0 (stableSymmetricOne R) : SymmetricFunction R) = 1
  rw [pow_zero, one_smul, SymmetricFunction.of_stableSymmetricOne]

private theorem degreeScaleComponent_gMul (c : R) {i j : ℕ}
    (f : stableSymmetricSubmodule R i) (g : stableSymmetricSubmodule R j) :
    degreeScaleComponent R c (i + j)
        (GradedMonoid.GMul.mul (A := fun n ↦ stableSymmetricSubmodule R n) f g) =
      degreeScaleComponent R c i f * degreeScaleComponent R c j g := by
  change c ^ (i + j) •
      (DirectSum.of _ (i + j)
        (GradedMonoid.GMul.mul (A := fun n ↦ stableSymmetricSubmodule R n) f g) :
          SymmetricFunction R) =
    (c ^ i • (DirectSum.of _ i f : SymmetricFunction R)) *
      (c ^ j • (DirectSum.of _ j g : SymmetricFunction R))
  rw [pow_add, ← DirectSum.of_mul_of, smul_mul_smul_comm]

/-- Graded $R$-algebra endomorphism of `TauCeti.SymmetricFunction R` multiplying degree-$n$
elements by $c^n$. -/
noncomputable def degreeScaleAlgHom (c : R) : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  DirectSum.toAlgebra R _ (degreeScaleComponent R c) (degreeScaleComponent_gOne R c)
    fun {_ _} f g ↦ degreeScaleComponent_gMul R c f g

variable {R} in
/-- `degreeScaleAlgHom R c` scales degree-`n` symmetric functions by `c ^ n`. -/
@[simp, grind =] theorem degreeScaleAlgHom_of (c : R) (n : ℕ)
    (f : stableSymmetricSubmodule R n) :
    degreeScaleAlgHom R c (DirectSum.of _ n f) =
      c ^ n • (DirectSum.of _ n f : SymmetricFunction R) := by
  rw [degreeScaleAlgHom, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of
    (fun i ↦ (degreeScaleComponent R c i).toAddMonoidHom) _ _ n f

/-- Plethystic scaling $R$-algebra endomorphism $\varphi_t(f) := f[(1 - t)X]$ on
`TauCeti.SymmetricFunction R`. -/
noncomputable def plethysticScaleAlgHom (t : R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  SymmetricFunction.plethysmAdd (AlgHom.id R _)
    ((degreeScaleAlgHom R (-t)).comp (SymmetricFunction.omega R).toAlgHom)

/-- Definitional expansion of `HallLittlewood.plethysticScaleAlgHom`. -/
theorem plethysticScaleAlgHom_def (t : R) :
    plethysticScaleAlgHom R t = SymmetricFunction.plethysmAdd (AlgHom.id R _)
      ((degreeScaleAlgHom R (-t)).comp (SymmetricFunction.omega R).toAlgHom) := (rfl)

variable {R}

/-- `plethysticScaleAlgHom R t` maps $h_r$ to $q_r(t)$. -/
theorem plethysticScaleAlgHom_of_stableHsymm (r : ℕ) (t : R) :
    plethysticScaleAlgHom R t (DirectSum.of _ r (stableHsymm R r)) = stableQGen R r t := by
  rw [plethysticScaleAlgHom_def, SymmetricFunction.plethysmAdd_of_stableHsymm, stableQGen_def,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  rw [AlgHom.id_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    SymmetricFunction.omega_of_stableHsymm, degreeScaleAlgHom_of, mul_smul_comm, mul_comm]

/-- `plethysticScaleAlgHom R t` maps $h_\mu$ to $q_\mu(t)$. -/
theorem plethysticScaleAlgHom_of_stableHsymmPart {n : ℕ} (μ : n.Partition) (t : R) :
    plethysticScaleAlgHom R t (DirectSum.of _ n (stableHsymmPart R μ)) =
      stableQGenPart R μ t := by
  rw [SymmetricFunction.of_stableHsymmPart, stableQGenPart_def, map_multiset_prod,
    Multiset.map_map]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun r _ ↦ plethysticScaleAlgHom_of_stableHsymm r t)

/-- `plethysticScaleAlgHom R t` maps $p_k$ ($k \ne 0$) to $(1 - t^k) p_k$. -/
theorem plethysticScaleAlgHom_of_stablePsum {k : ℕ} (hk : k ≠ 0) (t : R) :
    plethysticScaleAlgHom R t (DirectSum.of _ k (stablePsum R hk)) =
      (1 - t ^ k) • (DirectSum.of _ k (stablePsum R hk) : SymmetricFunction R) := by
  rw [plethysticScaleAlgHom_def, SymmetricFunction.plethysmAdd_of_stablePsum _ _ hk,
    AlgHom.id_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    SymmetricFunction.omega_of_stablePsum, map_smul, degreeScaleAlgHom_of, smul_smul]
  have hpow : (-1 : R) ^ (k - 1) * (-t) ^ k = -(t ^ k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Nat.succ_sub_one, pow_succ (-t) m, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
      mul_neg, ← pow_succ]
  rw [hpow, sub_smul, one_smul, neg_smul, sub_eq_add_neg]

/-- `plethysticScaleAlgHom R t` maps $p_\rho$ to $(\prod_{k \in \rho} (1 - t^k)) p_\rho$. -/
theorem plethysticScaleAlgHom_of_stablePsumPart {n : ℕ} (ρ : n.Partition) (t : R) :
    plethysticScaleAlgHom R t (DirectSum.of _ n (stablePsumPartBases R ρ)) =
      zPartDeformedFactor ρ t •
        (DirectSum.of _ n (stablePsumPartBases R ρ) : SymmetricFunction R) := by
  rw [SymmetricFunction.of_stablePsumPart_bases, zPartDeformedFactor_def, map_multiset_prod,
    Multiset.map_pmap]
  have hp : (Multiset.pmap (fun k hk ↦ plethysticScaleAlgHom R t
      (DirectSum.of _ k (stablePsum R (Nat.pos_iff_ne_zero.mp hk))))
      ρ.parts (fun _ hk ↦ ρ.parts_pos hk)) =
      Multiset.pmap (fun k hk ↦ (1 - t ^ k) • (DirectSum.of _ k
        (stablePsum R (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction R))
        ρ.parts (fun _ hk ↦ ρ.parts_pos hk) :=
    Multiset.pmap_congr ρ.parts fun k _ hk _ ↦ plethysticScaleAlgHom_of_stablePsum _ t
  rw [hp]
  have hprod : ∀ (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k),
      (Multiset.pmap (fun k hk ↦ (1 - t ^ k) • (DirectSum.of _ k
        (stablePsum R (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction R)) s hs).prod =
      (s.map fun k ↦ 1 - t ^ k).prod •
        (Multiset.pmap (fun k hk ↦ (DirectSum.of _ k
          (stablePsum R (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction R)) s hs).prod := by
    intro s hs
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.pmap_cons, Multiset.prod_cons, Multiset.map_cons]
      rw [ih fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk), smul_mul_smul_comm]
  exact hprod ρ.parts fun _ hk ↦ ρ.parts_pos hk

section Field

variable {F : Type*} [Field F] [CharZero F]

/-- Over a field of characteristic zero, `plethysticScaleAlgHom F t` acts on degree-`n`
elements by `TauCeti.plethysticScale F n t`. -/
theorem plethysticScaleAlgHom_of (n : ℕ) (t : F) (f : stableSymmetricSubmodule F n) :
    plethysticScaleAlgHom F t (DirectSum.of _ n f) =
      DirectSum.of _ n (plethysticScale F n t f) := by
  conv_lhs => rw [← (stablePsumBasis F n).sum_repr f]
  conv_rhs => rw [← (stablePsumBasis F n).sum_repr f]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [DirectSum.of_smul, map_smul, map_smul, DirectSum.of_smul, stablePsumBasis_apply,
    plethysticScaleAlgHom_of_stablePsumPart, plethysticScale_stablePsumPart, DirectSum.of_smul,
    smul_comm]

/-- Over a field of characteristic zero, `plethysticScale F n t (stableHsymmPart F μ)` equals
`stableQGenPartDeg F μ t`. -/
theorem plethysticScale_stableHsymmPart {n : ℕ} (μ : n.Partition) (t : F) :
    plethysticScale F n t (stableHsymmPart F μ) = stableQGenPartDeg F μ t := by
  have h := congrArg (fun x : SymmetricFunction F ↦ x n) (plethysticScaleAlgHom_of_stableHsymmPart
    μ t)
  rw [plethysticScaleAlgHom_of, DirectSum.of_eq_same, ← stableQGenPartDeg_def] at h
  exact h

/-- **Duality between $(q_\mu(t))_{\mu \vdash n}$ and $(m_\nu)_{\nu \vdash n}$ under the
deformed Hall inner product**: when $1 - t^k \ne 0$ for $1 \le k \le n$,
$\langle q_\mu(t), m_\nu \rangle_t = \delta_{\mu,\nu}$. -/
theorem stableHallInnerDeformed_stableQGenPartDeg_stableMsymm {n : ℕ} (μ ν : n.Partition) {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) :
    stableHallInnerDeformed F n t (stableQGenPartDeg F μ t) (stableMsymm F ν) =
      if μ = ν then 1 else 0 := by
  rw [← plethysticScale_stableHsymmPart, stableHallInnerDeformed_plethysticScale_left ht,
    stableHallInner_stableHsymmPart_stableMsymm]

end Field

end PlethysticScaleAlgHom

end HallLittlewood
