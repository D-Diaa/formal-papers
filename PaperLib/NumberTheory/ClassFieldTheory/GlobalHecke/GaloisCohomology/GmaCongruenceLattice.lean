/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length

import Mathlib.Algebra.Module.Injective
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conjugate-Self-Dual O-GMAs and Hecke Congruence Lattices
Faithful conjugate-self-dual DVR-GMAs, reduced off-diagonal ideals and cycle-telescoping length
bounds, DVR Matlis double-dual injectivity, residual diagonal representations, Hecke-stable
congruence lattices, and 3-adic ground evaluations with sharpness counterexamples. -/
public section
namespace PaperLib.GmaCongruenceLattice
open scoped BigOperators Pointwise Matrix
/-! ## Section 1: Faithful O-GMAs and Conjugate-Self-Dual Anti-Involutions -/
/-- Block-coordinate index type $\Sigma_{i \in \iota} \mathrm{Fin}(d_i)$. -/
abbrev DirectSumIdx {ι : Type*} (d : ι → ℕ) : Type _ := Σ i : ι, Fin (d i)

/-- Ambient direct-sum $K$-vector space $\bigoplus_{i \in \iota} K^{d_i}$. -/
abbrev DirectSumSpace (K : Type*) {ι : Type*} (d : ι → ℕ) : Type _ := DirectSumIdx d → K

/-- Faithful multi-block GMA over $\mathcal{O}$ realized by fractional blocks $B_{i,j} \le K$. -/
structure FaithfulGma (O K : Type*) [CommRing O] [Field K] [Algebra O K] (ι : Type*) where
  /-- Fractional $\mathcal{O}$-submodule $B_{i,j} \subseteq K$. -/ block : ι → ι → Submodule O K
  /-- Finite generation of each block $B_{i,j}$. -/ block_fg : ∀ i j, (block i j).FG
  /-- Faithfulness $B_{i,j} \ne 0$. -/ block_ne_bot : ∀ i j, block i j ≠ ⊥
  /-- $B_{i,i}=\mathcal{O}\cdot 1$. -/ block_diag : ∀ i, block i i = Submodule.span O {(1 : K)}
  /-- Multiplicativity $B_{ij}B_{jk}\le B_{ik}$. -/
  block_mul_le : ∀ i j k, ∀ x ∈ block i j, ∀ y ∈ block j k, x * y ∈ block i k

/-- Faithful conjugate-self-dual $\mathcal{O}$-GMA of block ranks `d` (Bellaïche–Chenevier §1.8). -/
structure CsdFaithfulGma (O K : Type*) [CommRing O] [Field K] [Algebra O K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) extends FaithfulGma O K ι where
  /-- Index involution $i \mapsto i^*$. -/ dual : ι → ι
  /-- Involutivity $(i^*)^* = i$. -/ dual_dual : ∀ i, dual (dual i) = i
  /-- Block rank compatibility $d_{i^*} = d_i$. -/ rank_dual : ∀ i, d (dual i) = d i
  /-- Pairing sign $\varepsilon \in \mathcal{O}^\times$. -/ eps : Oˣ
  /-- Sign involution $\varepsilon^2 = 1$. -/ eps_sq : eps * eps = 1
  /-- Unimodular pairing matrix $J$. -/ pairingMat : Matrix (DirectSumIdx d) (DirectSumIdx d) O
  /-- Inverse matrix $J^{-1}$. -/ pairingMatInv : Matrix (DirectSumIdx d) (DirectSumIdx d) O
  /-- Right inverse $J J^{-1} = I$. -/ pairingMat_mul_inv : pairingMat * pairingMatInv = 1
  /-- Left inverse $J^{-1} J = I$. -/ pairingMat_inv_mul : pairingMatInv * pairingMat = 1
  /-- $J$-support. -/ pairingMat_block : ∀ p q : DirectSumIdx d, q.1 ≠ dual p.1 → pairingMat p q = 0
  /-- $J^{-1}$-support. -/
  pairingMatInv_block : ∀ p q : DirectSumIdx d, q.1 ≠ dual p.1 → pairingMatInv p q = 0
  /-- Symmetry $J^T = \varepsilon J$. -/ pairingMat_transpose : pairingMatᵀ = eps.val • pairingMat
  /-- $B_{j^*,i^*}=B_{i,j}$. -/ block_dual : ∀ i j, block (dual j) (dual i) = block i j
section FaithfulGmaSection
variable (O K : Type*) [CommRing O] [Field K] [Algebra O K] {ι : Type*} (d : ι → ℕ)
/-- Canonical embedding $\bigoplus_i \mathcal{O}^{d_i} \to \bigoplus_i K^{d_i}$. -/
@[expose] def directSumEmb : (DirectSumIdx d → O) →ₗ[O] DirectSumSpace K d :=
  ⟨⟨fun v p => algebraMap O K (v p), fun _ _ => funext fun _ => map_add _ _ _⟩,
   fun _ _ => funext fun _ => by simp [Algebra.smul_def]⟩

/-- Integral direct-sum lattice $L_{\oplus} = \bigoplus_{i \in \iota} \mathcal{O}^{d_i}$. -/
@[expose] def directSumLattice : Submodule O (DirectSumSpace K d) :=
  LinearMap.range (directSumEmb O K d)

/-- Coordinate inclusion of the $i$-th block into `DirectSumSpace K d`. -/
@[expose] def blockIncl [DecidableEq ι] (i : ι) : (Fin (d i) → O) →ₗ[O] DirectSumSpace K d :=
  ⟨⟨fun w p => if h : p.fst = i then algebraMap O K (w (h ▸ p.snd)) else 0, fun _ _ => by
      ext ⟨j, a⟩; by_cases h : j = i <;> [subst h; skip] <;> simp_all⟩, fun _ _ => by
    ext ⟨j, a⟩; by_cases h : j = i <;> [subst h; skip] <;> simp_all [Algebra.smul_def]⟩
variable {O K}
namespace FaithfulGma
private lemma algebraMap_mem_block_diag (A : FaithfulGma O K ι) (i : ι) (r : O) :
    algebraMap O K r ∈ A.block i i :=
  A.block_diag i ▸ Submodule.mem_span_singleton.mpr ⟨r, by rw [Algebra.smul_def, mul_one]⟩

private lemma smul_mem_block (A : FaithfulGma O K ι) {i j : ι} (r : O) {x : K}
    (hx : x ∈ A.block i j) : algebraMap O K r * x ∈ A.block i j := by
  simpa [Algebra.smul_def] using (A.block i j).smul_mem r hx
variable [Fintype ι] [DecidableEq ι]
/-- Faithful $\mathcal{O}$-GMA subalgebra of $M_{\Sigma_i d_i}(K)$ cut out by `A.block`. -/
@[expose] def subalgebra (A : FaithfulGma O K ι) :
    Subalgebra O (Matrix (DirectSumIdx d) (DirectSumIdx d) K) where
  carrier := { M | ∀ p q : DirectSumIdx d, M p q ∈ A.block p.fst q.fst }
  mul_mem' hM hN p q :=
    Submodule.sum_mem _ fun r _ => A.block_mul_le p.fst r.fst q.fst _ (hM p r) _ (hN r q)
  one_mem' p q := by
    rw [Matrix.one_apply]; split_ifs with h
    exacts [h ▸ (by simpa using A.algebraMap_mem_block_diag p.fst 1),
      (A.block p.fst q.fst).zero_mem]
  add_mem' hM hN p q := (A.block p.fst q.fst).add_mem (hM p q) (hN p q)
  zero_mem' p q := (A.block p.fst q.fst).zero_mem
  algebraMap_mem' r p q := by
    rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]; split_ifs with h
    exacts [h ▸ A.algebraMap_mem_block_diag p.fst r, (A.block p.fst q.fst).zero_mem]

/-- Element type of the faithful $\mathcal{O}$-GMA of block ranks `d`. -/
abbrev Elem (A : FaithfulGma O K ι) : Type _ := ↥(A.subalgebra d)

/-- The $i$-th canonical orthogonal Peirce idempotent $e_i \in A.\mathrm{Elem}\, d$. -/
@[expose] def idem (A : FaithfulGma O K ι) (i : ι) : A.Elem d :=
  ⟨Matrix.diagonal fun p : DirectSumIdx d => if p.fst = i then (1 : K) else 0, fun p q => by
    rw [Matrix.diagonal_apply]; split_ifs with h₁ h₂
    exacts [h₁ ▸ (by simpa using A.algebraMap_mem_block_diag p.fst 1),
      (A.block p.fst q.fst).zero_mem, (A.block p.fst q.fst).zero_mem]⟩

/-- Single-entry GMA matrix unit placing `x ∈ A.block i j` at `(⟨i, a⟩, ⟨j, b⟩)`. -/
@[expose] def singleBlock (A : FaithfulGma O K ι) (i j : ι) (a : Fin (d i)) (b : Fin (d j))
    (x : K) (hx : x ∈ A.block i j) : A.Elem d :=
  ⟨Matrix.single ⟨i, a⟩ ⟨j, b⟩ x, fun p q => by
    rw [Matrix.single_apply]; split_ifs with h
    exacts [h.1 ▸ h.2 ▸ hx, (A.block p.fst q.fst).zero_mem]⟩
end FaithfulGma
namespace CsdFaithfulGma
variable [Fintype ι] [DecidableEq ι] {d}
private abbrev pairingMatK (A : CsdFaithfulGma O K d) := A.pairingMat.map (algebraMap O K)

private abbrev pairingMatInvK (A : CsdFaithfulGma O K d) := A.pairingMatInv.map (algebraMap O K)

private lemma pairingMatK_mul_inv (A : CsdFaithfulGma O K d) :
    A.pairingMatK * A.pairingMatInvK = 1 := by
  rw [pairingMatK, pairingMatInvK, ← Matrix.map_mul, A.pairingMat_mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _)]

private lemma pairingMatK_inv_mul (A : CsdFaithfulGma O K d) :
    A.pairingMatInvK * A.pairingMatK = 1 := by
  rw [pairingMatK, pairingMatInvK, ← Matrix.map_mul, A.pairingMat_inv_mul,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- Adapted $\mathcal{O}$-linear anti-involution $\tau(x) = J^{-1} x^T J$ on `A.Elem d`. -/
@[expose] def antiInv (A : CsdFaithfulGma O K d) : A.Elem d →ₗ[O] A.Elem d :=
  ⟨⟨fun x => ⟨A.pairingMatInv.map (algebraMap O K) * x.valᵀ * A.pairingMat.map (algebraMap O K),
      fun p q => by
        rw [Matrix.mul_apply]; refine Submodule.sum_mem _ fun r _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]; refine Submodule.sum_mem _ fun s _ => ?_
        by_cases hs : s.fst = A.dual p.fst
        · by_cases hr : q.fst = A.dual r.fst
          · have hx : x.valᵀ s r ∈ A.block p.fst q.fst := by
              rw [← A.block_dual p.fst q.fst, ← hs,
                ← (show r.fst = A.dual q.fst by rw [hr, A.dual_dual])]; exact x.property r s
            change algebraMap O K (A.pairingMatInv p s) * x.valᵀ s r *
              algebraMap O K (A.pairingMat r q) ∈ _
            rw [mul_right_comm, ← map_mul]; exact A.smul_mem_block _ hx
          · simp [A.pairingMat_block r q hr]
        · simp [A.pairingMatInv_block p s hs]⟩,
    fun _ _ => Subtype.ext (by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul])⟩,
   fun _ _ => Subtype.ext (by simp [Matrix.transpose_smul])⟩

/-- Anti-multiplicativity $\tau(xy) = \tau(y)\tau(x)$. -/
@[simp] theorem antiInv_mul (A : CsdFaithfulGma O K d) (x y : A.Elem d) :
    A.antiInv (x * y) = A.antiInv y * A.antiInv x := Subtype.ext <| by
  change A.pairingMatInvK * (x.val * y.val)ᵀ * A.pairingMatK =
    (A.pairingMatInvK * y.valᵀ * A.pairingMatK) * (A.pairingMatInvK * x.valᵀ * A.pairingMatK)
  rw [Matrix.transpose_mul]; simpa [Matrix.mul_assoc] using congrArg
    (fun M => A.pairingMatInvK * y.valᵀ * M * x.valᵀ * A.pairingMatK) A.pairingMatK_mul_inv.symm

/-- Involutivity $\tau(\tau(x)) = x$. -/
@[simp] theorem antiInv_antiInv (A : CsdFaithfulGma O K d) (x : A.Elem d) :
    A.antiInv (A.antiInv x) = x := Subtype.ext <| by
  have hepsO : A.eps.val * A.eps.val = 1 := congrArg Units.val A.eps_sq
  have heps : algebraMap O K A.eps.val * algebraMap O K A.eps.val = 1 := by
    rw [← map_mul, hepsO, map_one]
  have hJT : A.pairingMatKᵀ = algebraMap O K A.eps.val • A.pairingMatK := by
    ext p q; change algebraMap O K (A.pairingMatᵀ p q) = algebraMap O K A.eps.val * algebraMap O K _
    rw [A.pairingMat_transpose, Matrix.smul_apply, smul_eq_mul, map_mul]
  have hinvT : A.pairingMatInvKᵀ = algebraMap O K A.eps.val • A.pairingMatInvK := by
    have h1 : A.pairingMatKᵀ * A.pairingMatInvKᵀ = 1 := by
      rw [← Matrix.transpose_mul, A.pairingMatK_inv_mul, Matrix.transpose_one]
    rw [hJT, Matrix.smul_mul] at h1
    simpa [Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, A.pairingMatK_inv_mul, heps, hepsO] using
      congrArg (fun M => A.pairingMatInvK * (algebraMap O K A.eps.val • M)) h1
  change A.pairingMatInvK * (A.pairingMatInvK * x.valᵀ * A.pairingMatK)ᵀ * A.pairingMatK = x.val
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJT, hinvT, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, heps, one_smul, ← Matrix.mul_assoc, A.pairingMatK_inv_mul,
    Matrix.one_mul]
  rw [Matrix.mul_assoc, A.pairingMatK_inv_mul, Matrix.mul_one]
end CsdFaithfulGma
/-- CSD representation $\rho : G \to A^\times$ with $\tau(\rho(g))=\mu(g)\rho(\sigma(g))^{-1}$. -/
structure CsdGmaRep [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (A : CsdFaithfulGma O K d) (G : Type*) [Group G] (σ : G ≃* G) (μ : G →* Oˣ) where
  /-- Underlying representation $\rho : G \to A^\times$. -/ toHom : G →* (A.Elem d)ˣ
  /-- CSD law $\tau(\rho(g)) = \mu(g) \rho(\sigma(g))^{-1}$. -/ antiInv_toHom :
    ∀ g : G, A.antiInv (toHom g).val = (μ g).val • (toHom (σ g))⁻¹.val
end FaithfulGmaSection
/-! ## Section 2: DVR Valuation Calculus, Reducibility Ideals, and Cycle-Telescoping -/
section DvrValuationAndReducibility
variable {O K : Type*} [CommRing O] [Field K] [Algebra O K] {ι : Type*}
/-- Pairwise off-diagonal reducibility ideal $I_{i,j} = B_{i,j} B_{j,i} \cap \mathcal{O}$. -/
@[expose] def FaithfulGma.pairIdeal (A : FaithfulGma O K ι) (i j : ι) : Ideal O :=
  Submodule.comap (Algebra.linearMap O K)
    (Submodule.span O { z : K | ∃ x ∈ A.block i j, ∃ y ∈ A.block j i, z = x * y })

/-- Total reducibility ideal $I_{\mathrm{tot}} = \sum_{i \ne j} I_{i,j}$. -/
@[expose] def FaithfulGma.totalReducibilityIdeal (A : FaithfulGma O K ι) : Ideal O :=
  ⨆ (i : ι) (j : ι) (_ : i ≠ j), A.pairIdeal i j

/-- Intermediate-path submodule $B'_{i,j} = \sum_{k \notin \{i,j\}} B_{i,k} B_{k,j}$. -/
@[expose] def FaithfulGma.pathSubmodule (A : FaithfulGma O K ι) (i j : ι) : Submodule O K :=
  ⨆ (k : ι) (_ : k ≠ i) (_ : k ≠ j),
    Submodule.span O { z : K | ∃ x ∈ A.block i k, ∃ y ∈ A.block k j, z = x * y }

/-- Denominator submodule $(I \cdot B_{i,j} + B'_{i,j}) \cap B_{i,j}$. -/
@[expose] def FaithfulGma.reducedOffDiagDenom (A : FaithfulGma O K ι) (I : Ideal O) (i j : ι) :
    Submodule O (A.block i j) := (I • A.block i j ⊔ A.pathSubmodule i j).submoduleOf (A.block i j)

/-- Reduced off-diagonal GMA module $\overline{B}_{i,j}(I) = B_{i,j} / (I B_{i,j} + B'_{i,j})$. -/
abbrev FaithfulGma.ReducedOffDiag (A : FaithfulGma O K ι) (I : Ideal O) (i j : ι) : Type _ :=
  A.block i j ⧸ A.reducedOffDiagDenom I i j

/-- Reduced off-diagonal GMA ideal $J^{\mathrm{red}}_{i,j}(I) = \mathrm{Ann}(\overline{B})$. -/
@[expose] def FaithfulGma.reducedOffDiagIdeal (A : FaithfulGma O K ι) (I : Ideal O) (i j : ι) :
    Ideal O := (⊤ : Submodule O (A.ReducedOffDiag I i j)).annihilator
variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
private lemma exists_zpow_span_eq_of_fg_ne_bot {ϖ : O} (hϖ : Irreducible ϖ)
    {B : Submodule O K} (hfg : B.FG) (hne : B ≠ ⊥) :
    ∃ v : ℤ, B = Submodule.span O {(algebraMap O K ϖ) ^ v} := by
  let ϖK : K := algebraMap O K ϖ
  have hϖK : ϖK ≠ 0 := ((IsFractionRing.injective O K).ne_iff' (map_zero _)).mpr hϖ.ne_zero
  rcases hfg with ⟨s, hs⟩
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples (M := nonZeroDivisors O) (S := K) s id
  rcases IsDiscreteValuationRing.associated_pow_irreducible
    (mem_nonZeroDivisors_iff_ne_zero.mp r.property) hϖ with ⟨m, u, hu⟩
  have hmB : ∀ x ∈ B, ∃ y : O, ϖK ^ m * x = algebraMap O K y := fun x hx =>
    (show B ≤ (LinearMap.range (Algebra.linearMap O K)).comap (LinearMap.mulLeft O (ϖK ^ m)) by
      rw [← hs, Submodule.span_le]; intro a ha; rcases hr a ha with ⟨y, hy⟩
      refine ⟨u.val * y, ?_⟩; change algebraMap O K (u.val * y) = ϖK ^ m * a
      rw [map_mul, show ϖK ^ m = algebraMap O K (ϖ ^ m) from (map_pow _ _ _).symm, ← hu, map_mul,
        mul_right_comm, mul_comm (algebraMap O K u.val),
        show algebraMap O K r * a = algebraMap O K y by simpa [Algebra.smul_def] using hy.symm])
      hx |>.imp fun _ hy => hy.symm
  let I : Ideal O := Submodule.comap (Algebra.linearMap O K) (B.map (LinearMap.mulLeft O (ϖK ^ m)))
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (s := I)
    (fun hb => hne <| eq_bot_iff.mpr fun x hx => by
      rcases hmB x hx with ⟨y, hy⟩
      rw [show y = 0 from (Submodule.mem_bot O).mp (hb ▸ (⟨x, hx, hy⟩ : y ∈ I)), map_zero] at hy
      exact (mul_eq_zero.mp hy).resolve_left (pow_ne_zero m hϖK)) hϖ
  have hpow : ϖK ^ m * ϖK ^ ((k : ℤ) - m) = ϖK ^ k := by
    rw [← zpow_natCast _ m, ← zpow_add₀ hϖK, add_sub_cancel, zpow_natCast]
  refine ⟨(k : ℤ) - m, SetLike.ext fun x =>
    ⟨fun hx => Submodule.mem_span_singleton.mpr ?_, fun hx => ?_⟩⟩
  · rcases hmB x hx with ⟨y, hy⟩; have hyI : y ∈ I := ⟨x, hx, hy⟩
    rw [hk, Ideal.mem_span_singleton] at hyI; rcases hyI with ⟨q, rfl⟩
    exact ⟨q, mul_left_cancel₀ (pow_ne_zero m hϖK)
      (by rw [hy, Algebra.smul_def, map_mul, map_pow, mul_left_comm, hpow, mul_comm])⟩
  · rcases Submodule.mem_span_singleton.mp hx with ⟨q, rfl⟩
    rcases (hk.symm ▸ Ideal.mem_span_singleton.mpr ⟨q, rfl⟩ : ϖ ^ k * q ∈ I) with ⟨z, hz, hz_eq⟩
    exact (mul_left_cancel₀ (pow_ne_zero m hϖK) (by
      change ϖK ^ m * z = algebraMap O K (ϖ ^ k * q) at hz_eq
      rw [hz_eq, Algebra.smul_def, map_mul, map_pow, mul_left_comm, hpow, mul_comm]) :
      q • ϖK ^ ((k : ℤ) - m) = z) ▸ hz

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma zpow_span_le_iff {ϖ : O} (hϖ : Irreducible ϖ) (v₁ v₂ : ℤ) :
    Submodule.span O {(algebraMap O K ϖ) ^ v₁} ≤ Submodule.span O {(algebraMap O K ϖ) ^ v₂} ↔
      v₂ ≤ v₁ := by
  let ϖK : K := algebraMap O K ϖ
  have hϖK : ϖK ≠ 0 := ((IsFractionRing.injective O K).ne_iff' (map_zero _)).mpr hϖ.ne_zero
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  refine ⟨fun ⟨q, hq⟩ => by_contra fun hlt => ?_, fun hle => ⟨ϖ ^ (v₁ - v₂).toNat, by
    rw [Algebra.smul_def, map_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      ← zpow_add₀ hϖK, sub_add_cancel]⟩⟩
  push Not at hlt; set n : ℕ := (v₂ - v₁).toNat; have hnv : (n : ℤ) = v₂ - v₁ := by omega
  have h1 : ϖ ^ n * q = 1 := IsFractionRing.injective O K (by
    rw [Algebra.smul_def] at hq; rw [map_mul, map_pow, map_one, ← zpow_natCast, hnv,
      zpow_sub₀ hϖK, div_mul_eq_mul_div, mul_comm (ϖK ^ v₂), hq, div_self (zpow_ne_zero v₁ hϖK)])
  cases hn : n with | zero => omega | succ k =>
    rw [hn, pow_succ', mul_assoc] at h1; exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨_, h1.symm⟩)

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma zpow_span_eq_imp {ϖ : O} (hϖ : Irreducible ϖ) {v₁ v₂ : ℤ}
    (h : Submodule.span O {(algebraMap O K ϖ) ^ v₁} = Submodule.span O {(algebraMap O K ϖ) ^ v₂}) :
    v₁ = v₂ :=
  le_antisymm ((zpow_span_le_iff hϖ _ _).mp h.symm.le) ((zpow_span_le_iff hϖ _ _).mp h.le)

/-- DVR valuation exponent $v_{i,j} \in \mathbb{Z}$ with $B_{i,j} = \mathcal{O}\varpi^{v_{i,j}}$. -/
noncomputable def FaithfulGma.blockVal (A : FaithfulGma O K ι) {ϖ : O} (hϖ : Irreducible ϖ)
    (i j : ι) : ℤ :=
  (exists_zpow_span_eq_of_fg_ne_bot hϖ (A.block_fg i j) (A.block_ne_bot i j)).choose

/-- Exact fractional-ideal characterization $B_{i,j} = \mathcal{O} \cdot \varpi^{v_{i,j}}$. -/
theorem FaithfulGma.block_eq_zpow_span (A : FaithfulGma O K ι) {ϖ : O} (hϖ : Irreducible ϖ)
    (i j : ι) : A.block i j = Submodule.span O {(algebraMap O K ϖ) ^ (A.blockVal hϖ i j)} :=
  (exists_zpow_span_eq_of_fg_ne_bot hϖ (A.block_fg i j) (A.block_ne_bot i j)).choose_spec

/-- Uniqueness of the DVR valuation exponent $v_{i,j}$. -/
theorem FaithfulGma.blockVal_eq_of_block_eq_zpow_span (A : FaithfulGma O K ι) {ϖ : O}
    (hϖ : Irreducible ϖ) (i j : ι) {v : ℤ}
    (h : A.block i j = Submodule.span O {(algebraMap O K ϖ) ^ v}) : A.blockVal hϖ i j = v :=
  zpow_span_eq_imp hϖ ((A.block_eq_zpow_span hϖ i j).symm.trans h)

/-- Diagonal block valuation vanishes: $v_{i,i} = 0$. -/
theorem FaithfulGma.blockVal_diag (A : FaithfulGma O K ι) {ϖ : O} (hϖ : Irreducible ϖ) (i : ι) :
    A.blockVal hϖ i i = 0 :=
  A.blockVal_eq_of_block_eq_zpow_span hϖ i i (by rw [A.block_diag i, zpow_zero])

/-- Triangle inequality $v_{i,k} \le v_{i,j} + v_{j,k}$ from GMA multiplicativity. -/
theorem FaithfulGma.blockVal_triangle (A : FaithfulGma O K ι) {ϖ : O} (hϖ : Irreducible ϖ)
    (i j k : ι) : A.blockVal hϖ i k ≤ A.blockVal hϖ i j + A.blockVal hϖ j k := by
  have hϖK : algebraMap O K ϖ ≠ 0 :=
    ((IsFractionRing.injective O K).ne_iff' (map_zero _)).mpr hϖ.ne_zero
  rw [← zpow_span_le_iff (K := K) hϖ _ (A.blockVal hϖ i k), ← A.block_eq_zpow_span hϖ i k,
    Submodule.span_singleton_le_iff_mem, zpow_add₀ hϖK]
  exact A.block_mul_le i j k _ (A.block_eq_zpow_span hϖ i j ▸ Submodule.subset_span rfl)
    _ (A.block_eq_zpow_span hϖ j k ▸ Submodule.subset_span rfl)

/-- Nonnegativity $v_{i,j} + v_{j,i} \ge 0$ of pairwise valuation sums. -/
theorem FaithfulGma.blockVal_add_symm_nonneg (A : FaithfulGma O K ι) {ϖ : O}
    (hϖ : Irreducible ϖ) (i j : ι) : 0 ≤ A.blockVal hϖ i j + A.blockVal hϖ j i := by
  simpa [A.blockVal_diag hϖ i] using A.blockVal_triangle hϖ i j i

/-- CSD symmetry of block valuations $v_{j^*, i^*} = v_{i,j}$. -/
theorem CsdFaithfulGma.blockVal_dual [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (A : CsdFaithfulGma O K d) {ϖ : O} (hϖ : Irreducible ϖ) (i j : ι) :
    A.blockVal hϖ (A.dual j) (A.dual i) = A.blockVal hϖ i j :=
  A.blockVal_eq_of_block_eq_zpow_span hϖ _ _ (by rw [A.block_dual, ← A.block_eq_zpow_span hϖ])

/-- Exact length formula for $\mathcal{O} / (\varpi^n)$ over a DVR. -/
theorem dvr_length_quot_span_pow {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ) :
    Module.length O (O ⧸ Ideal.span {ϖ ^ n}) = n := by
  rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O n

private lemma span_pow_le_span_pow_iff {ϖ : O} (hϖ : Irreducible ϖ) (a b : ℕ) :
    Ideal.span {ϖ ^ a} ≤ Ideal.span {ϖ ^ b} ↔ b ≤ a := ⟨fun h => by
    have := Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)
    rw [dvr_length_quot_span_pow hϖ, dvr_length_quot_span_pow hϖ] at this; exact_mod_cast this,
   fun h => Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow ϖ h)⟩

private lemma block_mul_span_eq (A : FaithfulGma O K ι) {ϖ : O} (hϖ : Irreducible ϖ) (i k j : ι) :
    Submodule.span O { z : K | ∃ x ∈ A.block i k, ∃ y ∈ A.block k j, z = x * y } =
      Submodule.span O {(algebraMap O K ϖ) ^ (A.blockVal hϖ i k + A.blockVal hϖ k j)} := by
  have hϖK : algebraMap O K ϖ ≠ 0 :=
    ((IsFractionRing.injective O K).ne_iff' (map_zero _)).mpr hϖ.ne_zero
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨x, hx, y, hy, h⟩ => ?_)
    (Submodule.span_singleton_le_iff_mem _ _ |>.mpr <| Submodule.subset_span
      ⟨_, A.block_eq_zpow_span hϖ i k ▸ Submodule.subset_span rfl,
       _, A.block_eq_zpow_span hϖ k j ▸ Submodule.subset_span rfl, zpow_add₀ hϖK _ _⟩)
  rcases Submodule.mem_span_singleton.mp (A.block_eq_zpow_span hϖ i k ▸ hx) with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp (A.block_eq_zpow_span hϖ k j ▸ hy) with ⟨b, rfl⟩
  exact h ▸ Submodule.mem_span_singleton.mpr ⟨a * b, by
    simp only [Algebra.smul_def, map_mul, zpow_add₀ hϖK]; ring⟩

/-- Exact DVR formula $I_{i,j} = (\varpi^{v_{i,j} + v_{j,i}})$. -/
theorem FaithfulGma.pairIdeal_eq_span_pow (A : FaithfulGma O K ι) {ϖ : O} (hϖ : Irreducible ϖ)
    (i j : ι) :
    A.pairIdeal i j = Ideal.span {ϖ ^ (A.blockVal hϖ i j + A.blockVal hϖ j i).toNat} := by
  have hnv := Int.toNat_of_nonneg (A.blockVal_add_symm_nonneg hϖ i j)
  ext r; rw [Ideal.mem_span_singleton]
  simp only [pairIdeal, Submodule.mem_comap, Algebra.linearMap_apply, block_mul_span_eq A hϖ i j i]
  conv_lhs => rw [← hnv, zpow_natCast, Submodule.mem_span_singleton]
  exact ⟨fun ⟨q, hq⟩ => ⟨q, IsFractionRing.injective O K (by
      rw [Algebra.smul_def] at hq; rw [map_mul, map_pow, mul_comm, hq])⟩,
    fun ⟨q, hq⟩ => ⟨q, by rw [Algebra.smul_def, hq, map_mul, map_pow, mul_comm]⟩⟩

/-- For $|\iota| \ge 2$, the total reducibility ideal of a faithful DVR-GMA is nonzero. -/
theorem FaithfulGma.totalReducibilityIdeal_ne_bot [Fintype ι] (A : FaithfulGma O K ι)
    (hcard : 2 ≤ Fintype.card ι) : A.totalReducibilityIdeal ≠ ⊥ := fun hb => by
  have _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O; have hle : A.pairIdeal i j ≤ ⊥ :=
    hb ▸ le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le hij le_rfl))
  rw [A.pairIdeal_eq_span_pow hϖ i j, le_bot_iff, Ideal.span_singleton_eq_bot] at hle
  exact pow_ne_zero _ hϖ.ne_zero hle

/-- Over a DVR, `A.ReducedOffDiag I i j` is isomorphic to $\mathcal{O}/J^{\mathrm{red}}$. -/
noncomputable def FaithfulGma.reducedOffDiagEquivQuot (A : FaithfulGma O K ι) (I : Ideal O)
    (i j : ι) : A.ReducedOffDiag I i j ≃ₗ[O] O ⧸ A.reducedOffDiagIdeal I i j := by
  have hϖ := (IsDiscreteValuationRing.exists_irreducible O).choose_spec
  let φ := (A.reducedOffDiagDenom I i j).mkQ.comp (LinearMap.toSpanSingleton O (A.block i j)
    ⟨_, A.block_eq_zpow_span hϖ i j ▸ Submodule.subset_span rfl⟩)
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rcases Submodule.mem_span_singleton.mp (A.block_eq_zpow_span hϖ i j ▸ hx) with ⟨r, rfl⟩
    exact ⟨r, rfl⟩
  refine (LinearMap.quotKerEquivOfSurjective φ hsurj).symm.trans (Submodule.quotEquivOfEq _ _ ?_)
  ext r; simp only [LinearMap.mem_ker, reducedOffDiagIdeal, Submodule.mem_annihilator,
    Submodule.mem_top, forall_true_left]
  exact ⟨fun hr y => by obtain ⟨s, rfl⟩ := hsurj y; rw [← map_smul, smul_eq_mul, mul_comm,
      ← smul_eq_mul, map_smul, hr, smul_zero],
    fun hr => by simpa [← map_smul, smul_eq_mul, mul_one] using hr (φ 1)⟩

/-- Reduced off-diagonal ideal formula via DVR valuations $v_{i,k}+v_{k,j}-v_{i,j}$. -/
theorem FaithfulGma.reducedOffDiagIdeal_eq_iSup (A : FaithfulGma O K ι)
    {ϖ : O} (hϖ : Irreducible ϖ) (I : Ideal O) (i j : ι) :
    A.reducedOffDiagIdeal I i j = I ⊔ ⨆ (k : ι) (_ : k ≠ i) (_ : k ≠ j),
      Ideal.span {ϖ ^ (A.blockVal hϖ i k + A.blockVal hϖ k j - A.blockVal hϖ i j).toNat} := by
  have hϖK : algebraMap O K ϖ ≠ 0 :=
    ((IsFractionRing.injective O K).ne_iff' (map_zero _)).mpr hϖ.ne_zero
  let u : K := (algebraMap O K ϖ) ^ (A.blockVal hϖ i j)
  let J : Ideal O := I ⊔ ⨆ (k : ι) (_ : k ≠ i) (_ : k ≠ j),
    Ideal.span {ϖ ^ (A.blockVal hϖ i k + A.blockVal hϖ k j - A.blockVal hϖ i j).toNat}
  have hsmul : I • A.block i j ⊔ A.pathSubmodule i j = J • A.block i j := by
    simp only [J, Submodule.sup_smul, Submodule.iSup_smul, pathSubmodule]; congr 1
    refine iSup_congr fun k => iSup_congr fun _ => iSup_congr fun _ => ?_
    rw [block_mul_span_eq A hϖ i k j, Submodule.ideal_span_singleton_smul,
      A.block_eq_zpow_span hϖ i j, Submodule.smul_span, Set.smul_set_singleton]; congr 2
    rw [Algebra.smul_def, map_pow, ← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr (A.blockVal_triangle hϖ i k j)),
      ← zpow_add₀ hϖK, sub_add_cancel]
  have hmem_J : ∀ r : O, r • u ∈ J • Submodule.span O {u} ↔ r ∈ J := fun r => ⟨fun h => by
      rcases (Submodule.smul_le.mpr fun a ha x hx => by
        rcases Submodule.mem_span_singleton.mp hx with ⟨q, rfl⟩
        exact ⟨a * q, J.mul_mem_right q ha, by simp [mul_smul]⟩ :
        J • Submodule.span O {u} ≤ Submodule.map (LinearMap.toSpanSingleton O K u) J) h with
          ⟨s, hs, hsu⟩
      exact (IsFractionRing.injective O K (mul_right_cancel₀ (zpow_ne_zero _ hϖK)
        (by simpa [Algebra.smul_def] using hsu.symm)) : r = s) ▸ hs,
     fun hr => Submodule.smul_mem_smul hr (Submodule.subset_span rfl)⟩
  ext r; simp only [reducedOffDiagIdeal, Submodule.mem_annihilator, Submodule.mem_top,
    forall_true_left]; refine ⟨fun hr => ?_, fun hr y => ?_⟩
  · have h0 := hr (Submodule.Quotient.mk
      ⟨u, A.block_eq_zpow_span hϖ i j ▸ Submodule.subset_span rfl⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    change r • u ∈ I • A.block i j ⊔ A.pathSubmodule i j at h0
    rw [hsmul, A.block_eq_zpow_span hϖ i j] at h0; exact (hmem_J r).mp h0
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rcases Submodule.mem_span_singleton.mp (A.block_eq_zpow_span hϖ i j ▸ hx) with ⟨q, rfl⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change r • (q • u) ∈ I • A.block i j ⊔ A.pathSubmodule i j
    rw [hsmul, A.block_eq_zpow_span hϖ i j, smul_comm]
    exact Submodule.smul_mem _ q ((hmem_J r).mpr hr)

private lemma exists_reducedOffDiagIdeal_span_pow (A : FaithfulGma O K ι)
    {ϖ : O} (hϖ : Irreducible ϖ) {I : Ideal O} {N : ℕ} (hI : I = Ideal.span {ϖ ^ N}) (i j : ι) :
    ∃ m : ℕ, A.reducedOffDiagIdeal I i j = Ideal.span {ϖ ^ m} ∧ (m = N ∨ ∃ k : ι, k ≠ i ∧ k ≠ j ∧
      m = (A.blockVal hϖ i k + A.blockVal hϖ k j - A.blockVal hϖ i j).toNat) := by
  have heq := A.reducedOffDiagIdeal_eq_iSup hϖ I i j
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (fun hb => pow_ne_zero N hϖ.ne_zero <| Ideal.span_singleton_eq_bot.mp
      (le_bot_iff.mp (hI ▸ hb ▸ heq ▸ le_sup_left))) hϖ
  have hmN : m ≤ N := (span_pow_le_span_pow_iff hϖ N m).mp (hm ▸ hI ▸ heq ▸ le_sup_left)
  have hmk : ∀ k, k ≠ i → k ≠ j →
      m ≤ (A.blockVal hϖ i k + A.blockVal hϖ k j - A.blockVal hϖ i j).toNat := fun k hki hkj =>
    (span_pow_le_span_pow_iff hϖ _ m).mp (hm ▸ heq ▸ le_sup_of_le_right
      (le_iSup_of_le k (le_iSup_of_le hki (le_iSup_of_le hkj le_rfl))))
  refine ⟨m, hm, by_contra fun hnone => ?_⟩; push Not at hnone
  have := (span_pow_le_span_pow_iff hϖ m (m + 1)).mp (hm ▸ (heq ▸ sup_le
    (hI ▸ (span_pow_le_span_pow_iff hϖ N (m + 1)).mpr (by omega))
    (iSup_le fun k => iSup_le fun hki => iSup_le fun hkj =>
      (span_pow_le_span_pow_iff hϖ _ (m + 1)).mpr (by
        have := hmk k hki hkj; have := hnone.2 k hki hkj; omega)))); omega

private lemma directed_cycle_sum_ge {S : Type*} [Fintype S] (w : S → S → ℕ) (N : ℕ) (val : S → ℕ)
    (h_tri : ∀ a b c : S, w a c ≤ w a b + w b c) (h_sym : ∀ a b : S, a ≠ b → N ≤ w a b + w b a)
    (h_val : ∀ j : S, val j = N ∨ ∃ k : S, k ≠ j ∧ val j = w k j) (h_ne : Nonempty S) :
    N ≤ ∑ j : S, val j := by classical
  by_cases hhit : ∃ j : S, val j = N
  · rcases hhit with ⟨j, hj⟩
    exact hj ▸ Finset.single_le_sum (f := val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · push Not at hhit; choose f hf_ne hf_eq using fun j : S => (h_val j).resolve_left (hhit j)
    have hstep : ∀ {a b : ℕ} {y : S}, a < b → f^[a] y = f^[b] y →
        0 < b - a ∧ ∃ z : S, f^[b - a] z = z := fun {a _ _} h heq => ⟨by omega, f^[a] _, by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact heq.symm⟩
    have hex : ∃ m : ℕ, 0 < m ∧ ∃ x : S, f^[m] x = x := by
      obtain ⟨x₀⟩ := h_ne; obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun t : Fin (Fintype.card S + 1) => f^[t.val] x₀) (by simp)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      exacts [⟨_, hstep h heq⟩, ⟨_, hstep h heq.symm⟩]
    set m := Nat.find hex; rcases Nat.find_spec hex with ⟨hm_pos, x, hx⟩; have hm1 : 1 ≤ m := hm_pos
    have hinj : Function.Injective (fun t : Fin m => f^[t.val] x) := fun t₁ t₂ ht =>
      by_contra fun hne => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        exacts [Nat.find_min hex (show t₂.val - t₁.val < m by omega) (hstep h ht),
          Nat.find_min hex (show t₁.val - t₂.val < m by omega) (hstep h ht.symm)]
    have hm2 : 2 ≤ m := by_contra fun h =>
      hf_ne x (by rw [← Function.iterate_one f, ← show m = 1 by omega]; exact hx)
    have hchain : ∀ k, w (f^[k + 1] x) x ≤ ∑ r ∈ Finset.range (k + 1), val (f^[r] x) := fun k => by
      induction k with | zero => simp [hf_eq] | succ k ih =>
        rw [Finset.sum_range_succ, Function.iterate_succ_apply', hf_eq]
        linarith [h_tri (f (f^[k + 1] x)) (f^[k + 1] x) x, ih]
    have hsum : N ≤ ∑ r : Fin m, val (f^[r.val] x) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => val (f^[r] x)) m, ← Nat.sub_add_cancel hm1,
        Finset.sum_range_succ, hf_eq, show f (f^[m - 1] x) = x by
          rw [← Function.iterate_succ_apply' f (m - 1) x, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hm1]; exact hx]
      linarith [show m - 1 = (m - 2) + 1 by omega ▸ hchain (m - 2), h_sym x (f^[m - 1] x) fun heq =>
        (show (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ from
          fun h => by have := congrArg Fin.val h; dsimp at this; omega) (hinj (by simpa using heq))]
    exact hsum.trans <| (Finset.sum_image (f := val) (fun _ _ _ _ h => hinj h)).symm.trans_le <|
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- **Cycle-Telescoping Reduced Off-Diagonal GMA Bound** on $\mathrm{length}(\mathcal{O}/I)$. -/
theorem length_quot_le_sum_reducedOffDiag_row [Fintype ι] [DecidableEq ι]
    (A : FaithfulGma O K ι) (hcard : 2 ≤ Fintype.card ι) {I : Ideal O} (hI_ne : I ≠ ⊥)
    (hI_le : A.totalReducibilityIdeal ≤ I) (i : ι) :
    Module.length O (O ⧸ I) ≤
      ∑ j ∈ Finset.univ.erase i, Module.length O (O ⧸ A.reducedOffDiagIdeal I i j) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨N, hI⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI_ne hϖ
  let S := Finset.univ.erase i; have hS_ne : Nonempty S :=
    have _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let ⟨j, hji⟩ := exists_ne i; ⟨⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩⟩
  let w : S → S → ℕ := fun a b =>
    (A.blockVal hϖ i a.val + A.blockVal hϖ a.val b.val - A.blockVal hϖ i b.val).toNat
  have hw : ∀ a b : S, (w a b : ℤ) =
      A.blockVal hϖ i a.val + A.blockVal hϖ a.val b.val - A.blockVal hϖ i b.val := fun a b =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (A.blockVal_triangle hϖ i a.val b.val))
  choose val hval_eq hval_hit using fun j : S => exists_reducedOffDiagIdeal_span_pow A hϖ hI i j.val
  have hnat : N ≤ ∑ j : S, val j := directed_cycle_sum_ge w N val
    (fun a b c => by exact_mod_cast (show (w a c : ℤ) ≤ (w a b : ℤ) + (w b c : ℤ) by
      rw [hw, hw, hw]; linarith [A.blockVal_triangle hϖ a.val b.val c.val]))
    (fun a b hab => by
      have hle := (le_iSup_of_le a.val (le_iSup_of_le b.val
        (le_iSup_of_le (fun h => hab (Subtype.ext h)) le_rfl))).trans hI_le
      rw [A.pairIdeal_eq_span_pow hϖ a.val b.val, hI, span_pow_le_span_pow_iff hϖ] at hle
      have : (w a b + w b a : ℤ) = A.blockVal hϖ a.val b.val + A.blockVal hϖ b.val a.val := by
        rw [hw, hw]; ring
      have := Int.toNat_of_nonneg (A.blockVal_add_symm_nonneg hϖ a.val b.val); omega)
    (fun j => (hval_hit j).imp_right fun ⟨k, hki, hkj, hkeq⟩ =>
      ⟨⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩, fun h => hkj (congrArg Subtype.val h),
        hkeq⟩) hS_ne
  rw [← (Finset.sum_congr rfl fun j _ => by rw [hval_eq j, dvr_length_quot_span_pow hϖ]).trans
    (Finset.sum_coe_sort S fun j => Module.length O (O ⧸ A.reducedOffDiagIdeal I i j)),
    hI, dvr_length_quot_span_pow hϖ N, ← Nat.cast_sum]; exact_mod_cast hnat
end DvrValuationAndReducibility
/-! ## Section 3: DVR Matlis Self-Injectivity and Finite-Place Cardinality–Length -/
section DvrMatlisDuality
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
/-- Injectivity of double-dual evaluation on $\mathcal{O}/J$ for nonzero DVR ideals $I \le J$. -/
theorem dvr_eval_quot_injective {I J : Ideal O} (hI : I ≠ ⊥) (hIJ : I ≤ J) :
    Function.Injective (LinearMap.flip (LinearMap.id : ((O ⧸ J) →ₗ[O] (O ⧸ I)) →ₗ[O]
      ((O ⧸ J) →ₗ[O] (O ⧸ I)))) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨N, hIN⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  obtain ⟨m, hJm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (fun hb => hI (le_bot_iff.mp (hb ▸ hIJ))) hϖ
  have hmN : m ≤ N := (span_pow_le_span_pow_iff hϖ N m).mp (hIN ▸ hJm ▸ hIJ)
  let φ₀ : (O ⧸ J) →ₗ[O] (O ⧸ I) :=
    Submodule.liftQ J (LinearMap.toSpanSingleton O (O ⧸ I) (Ideal.Quotient.mk I (ϖ ^ (N - m))))
      fun s hs => by
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        rcases Ideal.mem_span_singleton.mp (hJm ▸ hs) with ⟨c, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIN ▸ Ideal.mem_span_singleton.mpr ⟨c, by
          change (ϖ ^ m * c) * ϖ ^ (N - m) = _
          rw [mul_right_comm, mul_comm (ϖ ^ m), ← pow_add, Nat.sub_add_cancel hmN]⟩)
  intro x₁ x₂ hx; obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
  obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
  have h0 : Ideal.Quotient.mk I (ϖ ^ (N - m) * (r₁ - r₂)) = 0 := by
    have h1 : Ideal.Quotient.mk I (r₁ * ϖ ^ (N - m)) = Ideal.Quotient.mk I (r₂ * ϖ ^ (N - m)) :=
      LinearMap.congr_fun hx φ₀
    rwa [mul_comm r₁, mul_comm r₂, ← sub_eq_zero, ← map_sub, ← mul_sub] at h1
  rcases Ideal.mem_span_singleton.mp (hIN ▸ Ideal.Quotient.eq_zero_iff_mem.mp h0) with ⟨q, hq⟩
  exact Ideal.Quotient.eq.mpr (hJm ▸ Ideal.mem_span_singleton.mpr ⟨q, mul_left_cancel₀
    (pow_ne_zero (N - m) hϖ.ne_zero) (by rw [hq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmN])⟩)

/-- Exact cardinality–length formula $|M| = |\mathcal{O}/\mathfrak{p}|^{\mathrm{length}(M)}$. -/
theorem dvr_natCard_eq_pow_length {M : Type*} [AddCommGroup M] [Module O M]
    (hfin : Module.length O M ≠ ⊤) :
    Nat.card M = Nat.card (O ⧸ IsLocalRing.maximalIdeal O) ^ (Module.length O M).toNat := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  suffices ∀ n : ℕ, ∀ (P : Type _) [AddCommGroup P] [Module O P],
      Module.length O P = n → Nat.card P = Nat.card (O ⧸ IsLocalRing.maximalIdeal O) ^ n from
    this _ M (ENat.natCast_toNat hfin).symm
  intro n; induction n with
  | zero => intro P _ _ h; have := (Module.length_eq_zero_iff (R := O) (M := P)).mp h; simp
  | succ n ih =>
    intro P _ _ hlen; have : Nontrivial P :=
      Module.length_pos_iff (R := O).mp (by rw [hlen]; exact_mod_cast Nat.succ_pos n)
    obtain ⟨x, hx⟩ := exists_ne (0 : P); let φx := LinearMap.toSpanSingleton O P x
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (fun hb => by
      have hlenO : Module.length O O ≤ (n + 1 : ℕ) := hlen ▸
        (((Submodule.quotEquivOfEqBot _ hb).symm.trans (LinearMap.quotKerEquivRange φx)).length_eq
          ▸ Module.length_le_of_injective _ (Submodule.injective_subtype _))
      have : n + 2 ≤ n + 1 := by exact_mod_cast (dvr_length_quot_span_pow hϖ (n + 2) ▸
        Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)).trans hlenO
      omega) hϖ
    have hk_pos : 0 < k := by_contra fun h0 => hx (by
      rw [show k = 0 by omega, pow_zero, Ideal.span_singleton_one] at hk
      simpa [φx] using (show φx 1 = 0 by rw [← LinearMap.mem_ker, hk]; trivial))
    let φy := LinearMap.toSpanSingleton O P (ϖ ^ (k - 1) • x); let S := LinearMap.range φy
    have hker_y : LinearMap.ker φy = IsLocalRing.maximalIdeal O := by
      rw [hϖ.maximalIdeal_eq]; ext r
      have hpk : ϖ ^ k = ϖ * ϖ ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
      rw [show r ∈ LinearMap.ker φy ↔ r * ϖ ^ (k - 1) ∈ LinearMap.ker φx by simp [φy, φx, mul_smul],
        hk, Ideal.mem_span_singleton, Ideal.mem_span_singleton, hpk]
      exact ⟨fun ⟨q, hq⟩ => ⟨q, mul_right_cancel₀ (pow_ne_zero (k - 1) hϖ.ne_zero)
        (by rw [hq]; ring)⟩, fun ⟨q, hq⟩ => ⟨q, by rw [hq]; ring⟩⟩
    let eS := (Submodule.quotEquivOfEq _ _ hker_y.symm).trans (LinearMap.quotKerEquivRange φy)
    have hses := Module.length_eq_add_of_exact S.subtype S.mkQ S.injective_subtype
      (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
    rw [hlen, show Module.length O S = 1 by
      rw [← eS.length_eq, hϖ.maximalIdeal_eq, ← pow_one ϖ, dvr_length_quot_span_pow hϖ 1]; rfl,
      Nat.cast_add, Nat.cast_one, add_comm (n : ℕ∞) 1] at hses
    have hker : Nat.card S.mkQ.toAddMonoidHom.ker = Nat.card S :=
      Nat.card_congr (Equiv.subtypeEquivRight fun z => Submodule.Quotient.mk_eq_zero S)
    rw [← AddSubgroup.card_ker_mul_card_of_surjective (f := S.mkQ.toAddMonoidHom)
        (Submodule.mkQ_surjective S), hker, ← Nat.card_congr eS.toEquiv,
      ih (P ⧸ S) ((WithTop.add_left_inj (by simp : (1 : ℕ∞) ≠ ⊤)).mp hses).symm, pow_succ']
end DvrMatlisDuality
/-! ## Section 4: Residual Diagonal Representations and Off-Diagonal Block Maps -/
section HomCohomologyAndExtensionInjection
variable {O K : Type*} [CommRing O] [Field K] [Algebra O K]
section GmaExtension
variable [IsFractionRing O K] {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
private noncomputable def FaithfulGma.diagEntry (A : FaithfulGma O K ι) (x : A.Elem d) (i : ι)
    (a b : Fin (d i)) : O :=
  (Submodule.mem_span_singleton.mp (A.block_diag i ▸ x.property ⟨i, a⟩ ⟨i, b⟩)).choose

omit [IsFractionRing O K] in
private lemma FaithfulGma.algebraMap_diagEntry (A : FaithfulGma O K ι) (x : A.Elem d) (i : ι)
    (a b : Fin (d i)) : algebraMap O K (A.diagEntry x i a b) = x.val ⟨i, a⟩ ⟨i, b⟩ := by
  have h := (Submodule.mem_span_singleton.mp
    (A.block_diag i ▸ x.property ⟨i, a⟩ ⟨i, b⟩)).choose_spec
  simpa [Algebra.smul_def, mul_one, diagEntry] using h

private lemma FaithfulGma.diagEntry_eq (A : FaithfulGma O K ι) {x : A.Elem d} {i : ι}
    {a b : Fin (d i)} {r : O} (h : x.val ⟨i, a⟩ ⟨i, b⟩ = algebraMap O K r) :
    A.diagEntry x i a b = r := IsFractionRing.injective O K (by rw [A.algebraMap_diagEntry, h])

/-- Diagonal block homomorphism $A \to M_{d_i}(\mathcal{O}/I)$ for $I \ge I_{\mathrm{tot}}$. -/
noncomputable def FaithfulGma.diagModHom (d : ι → ℕ) (A : FaithfulGma O K ι) {I : Ideal O}
    (hI : A.totalReducibilityIdeal ≤ I) (i : ι) :
    A.Elem d →ₐ[O] Matrix (Fin (d i)) (Fin (d i)) (O ⧸ I) where
  toFun x := Matrix.of fun a b => Ideal.Quotient.mk I (A.diagEntry x i a b)
  map_one' := Matrix.ext fun a b => by
    rw [Matrix.of_apply, Matrix.one_apply, A.diagEntry_eq (r := if a = b then 1 else 0) (by
      by_cases h : a = b; · subst h; simp
      · simp [h])]; split_ifs <;> simp
  map_mul' x y := Matrix.ext fun a b => by
    rw [Matrix.of_apply, Matrix.mul_apply]
    have hterm : ∀ k : ι, k ≠ i → ∀ c : Fin (d k), ∃ r : O, r ∈ I ∧
        algebraMap O K r = x.val ⟨i, a⟩ ⟨k, c⟩ * y.val ⟨k, c⟩ ⟨i, b⟩ := fun k hki c => by
      rcases Submodule.mem_span_singleton.mp (A.block_diag i ▸ A.block_mul_le i k i _
        (x.property ⟨i, a⟩ ⟨k, c⟩) _ (y.property ⟨k, c⟩ ⟨i, b⟩)) with ⟨r, hr⟩
      rw [Algebra.smul_def, mul_one] at hr
      exact ⟨r, (le_iSup_of_le i (le_iSup_of_le k (le_iSup_of_le hki.symm
        (le_refl (A.pairIdeal i k))))).trans hI (Submodule.mem_comap.mpr <| hr ▸
          Submodule.subset_span ⟨_, x.property ⟨i, a⟩ ⟨k, c⟩, _, y.property ⟨k, c⟩ ⟨i, b⟩, rfl⟩),
        hr⟩
    choose rk hrk_mem hrk_eq using hterm
    have hsum : A.diagEntry (x * y) i a b - ∑ c, A.diagEntry x i a c * A.diagEntry y i c b =
        ∑ k ∈ (Finset.univ.erase i).attach, ∑ c, rk k.val (Finset.mem_erase.mp k.property).1 c :=
      IsFractionRing.injective O K <| by
        rw [map_sub, map_sum, A.algebraMap_diagEntry]; change (x.val * y.val) ⟨i, a⟩ ⟨i, b⟩ - _ = _
        rw [Matrix.mul_apply, Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [map_mul, A.algebraMap_diagEntry, add_sub_cancel_left, map_sum,
          ← Finset.sum_attach (Finset.univ.erase i)]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
          (hrk_eq k.val (Finset.mem_erase.mp k.property).1 c).symm
    simp only [Matrix.of_apply, ← map_mul, ← map_sum]; rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hsum ▸ Submodule.sum_mem I fun k _ =>
      Submodule.sum_mem I fun c _ => hrk_mem k.val (Finset.mem_erase.mp k.property).1 c)
  map_zero' := Matrix.ext fun _ _ => by
    rw [Matrix.of_apply, A.diagEntry_eq (r := 0) (by simp)]; simp
  map_add' x y := Matrix.ext fun a b => by
    rw [Matrix.of_apply, A.diagEntry_eq (r := A.diagEntry x i a b + A.diagEntry y i a b)
      (by rw [map_add, A.algebraMap_diagEntry, A.algebraMap_diagEntry]; rfl)]; simp
  commutes' r := Matrix.ext fun a b => by
    rw [Matrix.of_apply, A.diagEntry_eq (r := if a = b then r else 0) (by
      rw [show (algebraMap O (A.Elem d) r).val = algebraMap O (Matrix _ _ K) r from rfl,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
      by_cases h : a = b; · subst h; simp
      · simp [h]), Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    split_ifs <;> rfl

/-- Residual $i$-th block representation $\bar{\rho}_i : G \to \mathrm{GL}_{d_i}(\mathcal{O}/I)$. -/
noncomputable def CsdGmaRep.residualDiagRep {A : CsdFaithfulGma O K d} {G : Type*} [Group G]
    {σ : G ≃* G} {μ : G →* Oˣ} (ρ : CsdGmaRep A G σ μ) {I : Ideal O}
    (hI : A.totalReducibilityIdeal ≤ I) (i : ι) :
    G →* (Matrix (Fin (d i)) (Fin (d i)) (O ⧸ I))ˣ :=
  (Units.map (A.diagModHom d hI i).toMonoidHom).comp ρ.toHom

private noncomputable def offBlockMod (A : FaithfulGma O K ι) {I : Ideal O} {i j : ι}
    (φ : A.ReducedOffDiag I i j →ₗ[O] (O ⧸ I)) :
    A.Elem d →ₗ[O] Matrix (Fin (d i)) (Fin (d j)) (O ⧸ I) :=
  ⟨⟨fun x => Matrix.of fun a b =>
      φ (Submodule.Quotient.mk ⟨x.val ⟨i, a⟩ ⟨j, b⟩, x.property ⟨i, a⟩ ⟨j, b⟩⟩),
    fun _ _ => by ext _ _; simp [← map_add, ← Submodule.Quotient.mk_add]⟩,
   fun _ _ => by ext _ _; simp [← map_smul, ← Submodule.Quotient.mk_smul]⟩
end GmaExtension
end HomCohomologyAndExtensionInjection
/-! ## Section 5: Hecke-Stable Integral Lattices and Congruence Ideals -/
section HeckeCongruenceLatticeBounds
variable {O K : Type*} [CommRing O] [Field K] [Algebra O K] {ι : Type*}
/-- Stability of a lattice $\Lambda \subseteq \bigoplus_i K^{d_i}$ under a faithful GMA $A$. -/
@[expose] def IsHeckeStable [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (A : FaithfulGma O K ι) (Λ : Submodule O (DirectSumSpace K d)) : Prop :=
  ∀ x : A.Elem d, ∀ v ∈ Λ, x.val.mulVec v ∈ Λ

/-- Surjectivity of the $i$-th block projection from $\Lambda$ onto $\mathcal{O}^{d_i}$. -/
@[expose] def SurjBlockProj {d : ι → ℕ} (Λ : Submodule O (DirectSumSpace K d)) (i : ι) : Prop :=
  ∀ w : Fin (d i) → O, ∃ v ∈ Λ, ∀ a : Fin (d i), v ⟨i, a⟩ = algebraMap O K (w a)

/-- Hecke congruence ideal $I_i(\Lambda) = \{ r \in \mathcal{O} \mid r L_i \le \Lambda \}$. -/
@[expose] def heckeCongruenceIdeal [DecidableEq ι] {d : ι → ℕ}
    (Λ : Submodule O (DirectSumSpace K d)) (i : ι) : Ideal O where
  carrier := { r : O | ∀ w : Fin (d i) → O, blockIncl O K d i (r • w) ∈ Λ }
  add_mem' hr₁ hr₂ w := by rw [add_smul, map_add]; exact Λ.add_mem (hr₁ w) (hr₂ w)
  zero_mem' w := by rw [zero_smul, map_zero]; exact Λ.zero_mem
  smul_mem' c r hr w := by rw [smul_eq_mul, mul_smul, map_smul]; exact Λ.smul_mem c (hr w)
variable [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
/-- Hecke stability + surjective pivot $j$ + $B_{j,i} \le \mathcal{O}$ gives $I_{i,j} \le I_i$. -/
theorem pairIdeal_le_heckeCongruenceIdeal (A : FaithfulGma O K ι)
    {Λ : Submodule O (DirectSumSpace K d)} (hstab : IsHeckeStable A Λ) {i j : ι}
    (hsurj : SurjBlockProj Λ j) (hint : A.block j i ≤ Submodule.span O {(1 : K)}) (hj : 0 < d j) :
    A.pairIdeal i j ≤ heckeCongruenceIdeal Λ i := fun r hr w => by
  have hsingle : ∀ a : Fin (d i), ∀ z ∈ Submodule.span O
      { z : K | ∃ x ∈ A.block i j, ∃ y ∈ A.block j i, z = x * y },
      (Pi.single ⟨i, a⟩ z : DirectSumSpace K d) ∈ Λ := fun a z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      rcases Submodule.mem_span_singleton.mp (hint hy) with ⟨y₀, hy₀⟩
      obtain ⟨v, hv, hvp⟩ := hsurj (Pi.single ⟨0, hj⟩ y₀)
      refine (show (A.singleBlock d i j a ⟨0, hj⟩ x hx).val.mulVec v = Pi.single ⟨i, a⟩ (x * y) by
        ext p; change ∑ q, Matrix.single (⟨i, a⟩ : DirectSumIdx d) ⟨j, ⟨0, hj⟩⟩ x p q * v q = _
        rw [Finset.sum_eq_single ⟨j, ⟨0, hj⟩⟩ (fun _ _ hq => by simp [hq.symm])
          (fun h => absurd (Finset.mem_univ _) h), hvp ⟨0, hj⟩, Pi.single_eq_same,
          show algebraMap O K y₀ = y by simpa [Algebra.smul_def] using hy₀]
        simp [Matrix.single_apply, Pi.single_apply, eq_comm]) ▸ hstab _ v hv
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simpa [Pi.single_add] using Λ.add_mem h₁ h₂
    | smul c z _ hz => exact (show c • (Pi.single ⟨i, a⟩ z : DirectSumSpace K d) =
        Pi.single ⟨i, a⟩ (c • z) by ext p; by_cases hp : p = ⟨i, a⟩ <;> simp [hp]) ▸ Λ.smul_mem c hz
  refine (show blockIncl O K d i (r • w) =
      ∑ a : Fin (d i), w a • (Pi.single ⟨i, a⟩ (algebraMap O K r) : DirectSumSpace K d) by
    ext ⟨k, c⟩; rw [Finset.sum_apply]; by_cases hki : k = i
    · subst hki; rw [Finset.sum_eq_single c (fun _ _ h => by simp [h])
        (fun h => absurd (Finset.mem_univ _) h)]; simp [blockIncl, Algebra.smul_def, mul_comm]
    · simp [blockIncl, hki, Finset.sum_eq_zero]) ▸ Submodule.sum_mem Λ fun a _ =>
      Λ.smul_mem (w a) (hsingle a _ hr)
end HeckeCongruenceLatticeBounds
/-! ## Section 6: Concrete 0-Binder 3-Adic GMA Ground Evaluations -/
section Padic3GroundEvaluations
private lemma p3_finRes : Finite (ℤ_[3] ⧸ IsLocalRing.maximalIdeal ℤ_[3]) :=
  Finite.of_equiv (ZMod 3) (PadicInt.residueField (p := 3)).symm.toEquiv

private lemma p3_card_pow (k : ℕ) : Nat.card (ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3]) ^ k}) = 3 ^ k := by
  have hk : RingHom.ker (PadicInt.toZModPow (p := 3) k) = Ideal.span {(3 : ℤ_[3]) ^ k} := by
    simpa only [Nat.cast_ofNat] using PadicInt.ker_toZModPow (p := 3) k
  rw [Nat.card_congr ((Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective (PadicInt.toZModPow k)))).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

private lemma p3_two_unit : ∃ inv2 : ℤ_[3], inv2 * 2 = 1 := (IsLocalRing.notMem_maximalIdeal.mp (by
  rw [← PadicInt.ker_toZMod (p := 3), RingHom.mem_ker, map_ofNat]; decide)).exists_left_inv

private noncomputable def p3SwapMat := Matrix.of fun p q : DirectSumIdx (fun _ : Fin 2 => 1) =>
  if q.fst = (if p.fst = 0 then 1 else 0) then (1 : ℤ_[3]) else 0

private lemma p3SwapMat_sq : p3SwapMat * p3SwapMat = 1 := Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => by
  fin_cases a; fin_cases b; fin_cases i <;> fin_cases j <;>
    simp [p3SwapMat, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]

/-- Concrete 2-block CSD $\mathbb{Z}_3$-GMA with $B_{0,1}=\mathbb{Z}_3$, $B_{1,0}=9\mathbb{Z}_3$. -/
noncomputable def padic3CsdGma2 : CsdFaithfulGma ℤ_[3] ℚ_[3] (fun _ : Fin 2 => 1) :=
  ⟨⟨fun i j => if i = 1 ∧ j = 0 then Submodule.span ℤ_[3] {(9 : ℚ_[3])}
      else Submodule.span ℤ_[3] {(1 : ℚ_[3])},
    fun _ _ => by split_ifs <;> exact Submodule.fg_span_singleton _,
    fun _ _ => by split_ifs <;> intro h <;>
      have h0 := (Submodule.mem_bot ℤ_[3]).mp (h ▸ Submodule.subset_span rfl) <;> norm_num at h0,
    fun i => by fin_cases i <;> simp,
    fun i j k x hx y hy => by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self,
          and_false, false_and, ↓reduceIte, Submodule.mem_span_singleton] at hx hy ⊢ <;>
        rcases hx with ⟨a, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ <;>
        (first | (refine ⟨a * b, ?_⟩; simp only [Algebra.smul_def, map_mul, mul_one];
                   first | done | ring1)
               | (refine ⟨9 * a * b, ?_⟩; simp only [Algebra.smul_def, map_mul, map_ofNat, mul_one];
                   first | done | ring1))⟩,
   fun i => if i = 0 then 1 else 0, fun i => by fin_cases i <;> rfl, fun _ => rfl, 1, mul_one 1,
   p3SwapMat, p3SwapMat, p3SwapMat_sq, p3SwapMat_sq,
   fun _ _ h => by simp [p3SwapMat, h], fun _ _ h => by simp [p3SwapMat, h],
   Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => by
     fin_cases a; fin_cases b; fin_cases i <;> fin_cases j <;> simp [p3SwapMat],
   fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

private lemma p3Gma2_blockVal (i j : Fin 2) :
    padic3CsdGma2.blockVal (PadicInt.irreducible_p (p := 3)) i j = if i = 1 ∧ j = 0 then 2 else 0 :=
  padic3CsdGma2.blockVal_eq_of_block_eq_zpow_span (PadicInt.irreducible_p (p := 3)) i j <| by
    split_ifs with h
    · simp only [padic3CsdGma2, h, and_self, ↓reduceIte, Nat.cast_ofNat, map_ofNat]; norm_num
    · simp only [padic3CsdGma2, h, ↓reduceIte, zpow_zero]

private lemma p3Gma2_tot : padic3CsdGma2.totalReducibilityIdeal = Ideal.span {(3 : ℤ_[3]) ^ 2} := by
  have hϖ : Irreducible (3 : ℤ_[3]) := PadicInt.irreducible_p (p := 3)
  refine le_antisymm (iSup_le fun i => iSup_le fun j => iSup_le fun h => by
    rw [padic3CsdGma2.pairIdeal_eq_span_pow hϖ, p3Gma2_blockVal, p3Gma2_blockVal]
    fin_cases i <;> fin_cases j <;> simp_all) <|
    (show padic3CsdGma2.pairIdeal 1 0 = Ideal.span {(3 : ℤ_[3]) ^ 2} by
      rw [padic3CsdGma2.pairIdeal_eq_span_pow hϖ, p3Gma2_blockVal, p3Gma2_blockVal]; simp).symm.le
      |>.trans (le_iSup_of_le 1 (le_iSup_of_le 0 (le_iSup_of_le (by decide) le_rfl)))

private lemma p3Gma2_red {i j : Fin 2} (hij : i ≠ j) (I : Ideal ℤ_[3]) :
    padic3CsdGma2.reducedOffDiagIdeal I i j = I := by
  rw [padic3CsdGma2.reducedOffDiagIdeal_eq_iSup (PadicInt.irreducible_p (p := 3))]
  exact sup_eq_left.mpr (iSup_le fun k => iSup_le fun hki => iSup_le fun hkj => by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

private lemma p3Red_card {i j : Fin 2} (h : i ≠ j) : Nat.card (ℤ_[3] ⧸
    padic3CsdGma2.reducedOffDiagIdeal padic3CsdGma2.totalReducibilityIdeal i j) = 9 := by
  rw [p3Gma2_red h, p3Gma2_tot, p3_card_pow]; norm_num

private lemma p3_not_pow_dvd (a b : ℕ) (hab : a < b) (y : ℤ_[3])
    (h : (3 : ℤ_[3]) ^ a = (3 : ℤ_[3]) ^ b * y) : False := by
  have := (span_pow_le_span_pow_iff (PadicInt.irreducible_p (p := 3)) a b).mp
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨y, h⟩)); omega

/-- Integral diagonal lattice $\Lambda_{a,b} = 3^a \mathbb{Z}_3 \oplus 3^b \mathbb{Z}_3$. -/
noncomputable def padic3DiagLattice (a b : ℕ) :
    Submodule ℤ_[3] (DirectSumSpace ℚ_[3] (fun _ : Fin 2 => 1)) where
  carrier := { v | ∃ x y : ℤ_[3], v ⟨0, 0⟩ = algebraMap ℤ_[3] ℚ_[3] ((3 : ℤ_[3]) ^ a * x) ∧
    v ⟨1, 0⟩ = algebraMap ℤ_[3] ℚ_[3] ((3 : ℤ_[3]) ^ b * y) }
  add_mem' := fun ⟨x₁, y₁, h₁, k₁⟩ ⟨x₂, y₂, h₂, k₂⟩ =>
    ⟨x₁ + x₂, y₁ + y₂, by simp [h₁, h₂, mul_add], by simp [k₁, k₂, mul_add]⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  smul_mem' := fun r _ ⟨x, y, hx, hy⟩ => ⟨r * x, r * y,
    by simp [hx, Algebra.smul_def, mul_left_comm], by simp [hy, Algebra.smul_def, mul_left_comm]⟩

private lemma p3Diag_le (a b : ℕ) :
    padic3DiagLattice a b ≤ directSumLattice ℤ_[3] ℚ_[3] (fun _ : Fin 2 => 1) :=
  fun _ ⟨x, y, hx, hy⟩ => ⟨fun p => if p.fst = 0 then (3 : ℤ_[3]) ^ a * x else (3 : ℤ_[3]) ^ b * y,
    funext fun ⟨i, r⟩ => by fin_cases r; fin_cases i <;> simp [directSumEmb, hx, hy]⟩

private lemma p3Diag_surj0 (b : ℕ) : SurjBlockProj (padic3DiagLattice 0 b) 0 := fun w =>
  ⟨fun p => if p.fst = 0 then algebraMap ℤ_[3] ℚ_[3] (w 0) else 0,
   ⟨w 0, 0, by simp, by simp⟩, fun r => by fin_cases r; simp⟩

private lemma p3Diag_card (a b : ℕ) : Nat.card (directSumLattice ℤ_[3] ℚ_[3] (fun _ : Fin 2 => 1) ⧸
    (padic3DiagLattice a b).submoduleOf _) = 3 ^ a * 3 ^ b := by
  let e : (DirectSumIdx (fun _ : Fin 2 => 1) → ℤ_[3]) ≃ₗ[ℤ_[3]] directSumLattice ℤ_[3] ℚ_[3] _ :=
    LinearEquiv.ofBijective (directSumEmb ℤ_[3] ℚ_[3] _).rangeRestrict ⟨fun _ _ h => funext fun p =>
      IsFractionRing.injective ℤ_[3] ℚ_[3] (congrFun (congrArg Subtype.val h) p),
      fun ⟨_, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
  let ψ : directSumLattice ℤ_[3] ℚ_[3] (fun _ : Fin 2 => 1) →ₗ[ℤ_[3]]
      (ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3]) ^ a}) × (ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3]) ^ b}) :=
    ⟨⟨fun v => (Ideal.Quotient.mk _ (e.symm v ⟨0, 0⟩), Ideal.Quotient.mk _ (e.symm v ⟨1, 0⟩)),
      fun _ _ => by simp⟩, fun _ _ => by ext <;> simp [Algebra.smul_def]⟩
  have hker : LinearMap.ker ψ = (padic3DiagLattice a b).submoduleOf _ := by
    ext v; obtain ⟨u, rfl⟩ := e.surjective v
    simp only [ψ, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply,
      Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨x, y, by rw [← hx]; rfl, by rw [← hy]; rfl⟩,
      fun ⟨x, y, hx, hy⟩ => ⟨⟨x, IsFractionRing.injective ℤ_[3] ℚ_[3] hx⟩,
        ⟨y, IsFractionRing.injective ℤ_[3] ℚ_[3] hy⟩⟩⟩
  rw [Nat.card_congr ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective ψ fun ⟨q₁, q₂⟩ => by
      rcases Ideal.Quotient.mk_surjective q₁ with ⟨r₁, rfl⟩
      rcases Ideal.Quotient.mk_surjective q₂ with ⟨r₂, rfl⟩
      exact ⟨e fun idx => if idx.fst = 0 then r₁ else r₂, by simp [ψ]⟩)).toEquiv,
    Nat.card_prod, p3_card_pow, p3_card_pow]

private noncomputable def mkP3Mat (a b c d : ℤ_[3]) : padic3CsdGma2.Elem (fun _ : Fin 2 => 1) :=
  ⟨Matrix.of fun p q =>
    if p.fst = 0 then (if q.fst = 0 then algebraMap ℤ_[3] ℚ_[3] a else algebraMap ℤ_[3] ℚ_[3] b)
    else (if q.fst = 0 then algebraMap ℤ_[3] ℚ_[3] (9 * c) else algebraMap ℤ_[3] ℚ_[3] d),
   fun ⟨i, r⟩ ⟨j, s⟩ => by
    fin_cases r; fin_cases s; fin_cases i <;> fin_cases j <;>
      simp only [padic3CsdGma2, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        zero_ne_one, one_ne_zero, and_self, and_false, false_and, Submodule.mem_span_singleton]
    exacts [⟨a, by simp [Algebra.smul_def]⟩, ⟨b, by simp [Algebra.smul_def]⟩,
      ⟨c, by simp only [Algebra.smul_def, map_mul, map_ofNat]; ring⟩,
      ⟨d, by simp [Algebra.smul_def]⟩]⟩

private lemma p3Elem_decomp (x : padic3CsdGma2.Elem (fun _ : Fin 2 => 1)) :
    ∃ a b c d : ℤ_[3], x = mkP3Mat a b c d := by
  let m := fun {y z : ℚ_[3]} => (Submodule.mem_span_singleton (R := ℤ_[3]) (x := y) (y := z)).mp
  obtain ⟨a, ha⟩ := m (by simpa [padic3CsdGma2] using x.2 ⟨0, 0⟩ ⟨0, 0⟩)
  obtain ⟨b, hb⟩ := m (by simpa [padic3CsdGma2] using x.2 ⟨0, 0⟩ ⟨1, 0⟩)
  obtain ⟨c, hc⟩ := m (by simpa [padic3CsdGma2] using x.2 ⟨1, 0⟩ ⟨0, 0⟩)
  obtain ⟨d, hd⟩ := m (by simpa [padic3CsdGma2] using x.2 ⟨1, 0⟩ ⟨1, 0⟩)
  refine ⟨a, b, c, d, Subtype.ext <| Matrix.ext fun ⟨i, r⟩ ⟨j, s⟩ => ?_⟩
  fin_cases r; fin_cases s; fin_cases i <;> fin_cases j
  exacts [by simpa [mkP3Mat, Algebra.smul_def] using ha.symm,
    by simpa [mkP3Mat, Algebra.smul_def] using hb.symm,
    by simpa [mkP3Mat, Algebra.smul_def, map_mul, map_ofNat, mul_comm] using hc.symm,
    by simpa [mkP3Mat, Algebra.smul_def] using hd.symm]

private lemma mkP3Mat_mul (a b c d a' b' c' d' : ℤ_[3]) :
    mkP3Mat a b c d * mkP3Mat a' b' c' d' =
      mkP3Mat (a * a' + 9 * b * c') (a * b' + b * d') (c * a' + d * c') (9 * c * b' + d * d') :=
  Subtype.ext <| Matrix.ext fun ⟨i, r⟩ ⟨j, s⟩ => by
    fin_cases r; fin_cases s; fin_cases i <;> fin_cases j <;>
      simp [mkP3Mat, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;> ring

private lemma mkP3Mat_one : mkP3Mat 1 0 0 1 = 1 := Subtype.ext <| Matrix.ext fun ⟨i, r⟩ ⟨j, s⟩ => by
  fin_cases r; fin_cases s; fin_cases i <;> fin_cases j <;> simp [mkP3Mat]

private lemma mkP3Mat_antiInv (a b c d : ℤ_[3]) :
    padic3CsdGma2.antiInv (mkP3Mat a b c d) = mkP3Mat d b c a := Subtype.ext <|
  Matrix.ext fun ⟨i, r⟩ ⟨j, s⟩ => by
    change (p3SwapMat.map (algebraMap ℤ_[3] ℚ_[3]) * (mkP3Mat a b c d).valᵀ *
      p3SwapMat.map (algebraMap ℤ_[3] ℚ_[3])) ⟨i, r⟩ ⟨j, s⟩ = _
    fin_cases r; fin_cases s; fin_cases i <;> fin_cases j <;>
      simp [p3SwapMat, mkP3Mat, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]

private lemma p3Diag_stab {n m : ℕ} (h1 : n ≤ m) (h2 : m ≤ n + 2) :
    IsHeckeStable padic3CsdGma2.toFaithfulGma (padic3DiagLattice n m) := by
  intro x v ⟨p, q, hp, hq⟩; rcases p3Elem_decomp x with ⟨a, b, c, d, rfl⟩
  refine ⟨a * p + b * (3 : ℤ_[3]) ^ (m - n) * q, c * (3 : ℤ_[3]) ^ (n + 2 - m) * p + d * q, ?_, ?_⟩
  all_goals simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
    Fin.sum_univ_one, mkP3Mat, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, hp, hq,
    map_add, map_mul, map_pow, map_ofNat]
  · rw [show (3 : ℚ_[3]) ^ m = 3 ^ n * 3 ^ (m - n) by rw [← pow_add, Nat.add_sub_cancel' h1]]; ring
  · have h9 : (9 : ℚ_[3]) * 3 ^ n = 3 ^ m * 3 ^ (n + 2 - m) := by
      rw [show (9 : ℚ_[3]) = 3 ^ 2 by norm_num, ← pow_add, add_comm 2 n, ← pow_add,
        Nat.add_sub_cancel' h2]
    linear_combination algebraMap ℤ_[3] ℚ_[3] c * algebraMap ℤ_[3] ℚ_[3] p * h9

private noncomputable def p3RepHom :
    FreeGroup (Fin 3) →* (padic3CsdGma2.Elem (fun _ : Fin 2 => 1))ˣ :=
  FreeGroup.lift ![⟨mkP3Mat 1 0 0 (-1), mkP3Mat 1 0 0 (-1),
      by rw [mkP3Mat_mul]; norm_num; exact mkP3Mat_one,
      by rw [mkP3Mat_mul]; norm_num; exact mkP3Mat_one⟩,
    ⟨mkP3Mat 1 1 0 1, mkP3Mat 1 (-1) 0 1, by rw [mkP3Mat_mul]; norm_num; exact mkP3Mat_one,
      by rw [mkP3Mat_mul]; norm_num; exact mkP3Mat_one⟩,
    ⟨mkP3Mat 1 0 1 1, mkP3Mat 1 0 (-1) 1, by rw [mkP3Mat_mul]; norm_num; exact mkP3Mat_one,
      by rw [mkP3Mat_mul]; norm_num; exact mkP3Mat_one⟩]

/-- Involutive automorphism $\sigma$ of $F_3$ adapted to `padic3CsdGma2`. -/
def padic3Sigma : FreeGroup (Fin 3) ≃* FreeGroup (Fin 3) :=
  let φ := FreeGroup.lift ![FreeGroup.of (0 : Fin 3), (FreeGroup.of 1)⁻¹, (FreeGroup.of 2)⁻¹]
  have hinv : ∀ g, φ (φ g) = g := fun g => congrFun (congrArg DFunLike.coe <|
    FreeGroup.ext_hom (φ.comp φ) (MonoidHom.id _) fun i => by fin_cases i <;> simp [φ]) g
  ⟨⟨φ, φ, hinv, hinv⟩, map_mul φ⟩

/-- Multiplier character $\mu : F_3 \to \mathbb{Z}_3^\times$ with $\mu(g_0) = -1$. -/
noncomputable def padic3Mu : FreeGroup (Fin 3) →* ℤ_[3]ˣ := FreeGroup.lift ![-1, 1, 1]

/-- Surjective conjugate-self-dual representation $F_3 \to \mathrm{padic3CsdGma2}^\times$. -/
noncomputable def padic3GmaRep2 :
    CsdGmaRep padic3CsdGma2 (FreeGroup (Fin 3)) padic3Sigma padic3Mu := ⟨p3RepHom, fun g => by
    have h1 : padic3CsdGma2.antiInv 1 = 1 := by rw [← mkP3Mat_one, mkP3Mat_antiInv]
    refine FreeGroup.induction_on g (by simpa using h1) (fun i => ?_) (fun i hi => ?_)
      (fun x y hx hy => by rw [map_mul, Units.val_mul, padic3CsdGma2.antiInv_mul, hx, hy, map_mul,
        map_mul, map_mul, mul_inv_rev, Units.val_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, Units.val_mul, mul_comm (padic3Mu y).val])
    · fin_cases i
      · exact Subtype.ext <| Matrix.ext fun ⟨p, r⟩ ⟨q, s⟩ => by
          simp only [Fin.isValue, Fin.zero_eta, p3RepHom, padic3Sigma, padic3Mu, MulEquiv.coe_mk,
            Equiv.coe_fn_mk, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Units.val_neg,
            Units.val_one, mkP3Mat_antiInv]
          fin_cases r; fin_cases s; fin_cases p <;> fin_cases q <;> simp [mkP3Mat, Algebra.smul_def]
      all_goals simp [p3RepHom, padic3Sigma, padic3Mu, mkP3Mat_antiInv]
    · have hmul := congrArg (· * ((padic3Mu (FreeGroup.of i))⁻¹.val •
          (p3RepHom (padic3Sigma (FreeGroup.of i))).val)) (show padic3CsdGma2.antiInv
          (p3RepHom (FreeGroup.of i)⁻¹).val * ((padic3Mu (FreeGroup.of i)).val •
            (p3RepHom (padic3Sigma (FreeGroup.of i)))⁻¹.val) = 1 by
        rw [← hi, ← padic3CsdGma2.antiInv_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel,
          map_one, Units.val_one, h1])
      simpa [map_inv, mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        ← Units.val_mul] using hmul⟩

private lemma p3Diag_cong (a : ℕ) :
    padic3CsdGma2.totalReducibilityIdeal ≤ heckeCongruenceIdeal (padic3DiagLattice a 2) 1 := by
  intro r hr w; rw [p3Gma2_tot, Ideal.mem_span_singleton] at hr; rcases hr with ⟨c, rfl⟩
  exact ⟨0, c * w 0, by simp [blockIncl], by simp [blockIncl, Algebra.smul_def, mul_assoc]⟩

/-! ## Section 7: Drop-One Sharpness Counterexamples -/

/-- **Drop-One Sharpness ($I \le I_i(\Lambda)$)**: index $27 > 9$ on `padic3DiagLattice 0 3`. -/
theorem sharpness_drop_heckeCongruence_divisibility :
    padic3DiagLattice 0 3 ≤ directSumLattice ℤ_[3] ℚ_[3] (fun _ : Fin 2 => 1) ∧
    SurjBlockProj (padic3DiagLattice 0 3) 0 ∧
    ¬ (padic3CsdGma2.totalReducibilityIdeal ≤ heckeCongruenceIdeal (padic3DiagLattice 0 3) 1) ∧
    Nat.card (directSumLattice ℤ_[3] ℚ_[3] (fun _ : Fin 2 => 1) ⧸
      (padic3DiagLattice 0 3).submoduleOf _) = 27 ∧
    Nat.card (ℤ_[3] ⧸ padic3CsdGma2.reducedOffDiagIdeal padic3CsdGma2.totalReducibilityIdeal 1 0) =
      9 := ⟨p3Diag_le 0 3, p3Diag_surj0 3, fun hle => by
  rcases hle (p3Gma2_tot.symm ▸ Ideal.subset_span rfl) (fun _ => 1) with ⟨_, y, _, hy⟩
  exact p3_not_pow_dvd 2 3 (by decide) y (IsFractionRing.injective ℤ_[3] ℚ_[3]
    (by simpa [blockIncl, Algebra.smul_def] using hy)),
  by rw [p3Diag_card]; norm_num, p3Red_card (by decide)⟩

/-- **Drop-One Sharpness (`SurjBlockProj`)**: for $9 L_{\oplus}$, index $81 > 9$. -/
theorem sharpness_drop_surjBlockProj :
    padic3DiagLattice 2 2 ≤ directSumLattice ℤ_[3] ℚ_[3] (fun _ : Fin 2 => 1) ∧
    IsHeckeStable padic3CsdGma2.toFaithfulGma (padic3DiagLattice 2 2) ∧
    padic3CsdGma2.totalReducibilityIdeal ≤ heckeCongruenceIdeal (padic3DiagLattice 2 2) 1 ∧
    ¬ SurjBlockProj (padic3DiagLattice 2 2) 0 ∧
    Nat.card (directSumLattice ℤ_[3] ℚ_[3] (fun _ : Fin 2 => 1) ⧸
      (padic3DiagLattice 2 2).submoduleOf _) = 81 ∧
    Nat.card (ℤ_[3] ⧸ padic3CsdGma2.reducedOffDiagIdeal padic3CsdGma2.totalReducibilityIdeal 1 0) =
      9 := ⟨p3Diag_le 2 2, p3Diag_stab (by omega) (by omega), p3Diag_cong 2, fun hsurj => by
  obtain ⟨v, ⟨x, _, hx, _⟩, hv⟩ := hsurj (fun _ => 1)
  exact p3_not_pow_dvd 0 2 (by decide) x (IsFractionRing.injective ℤ_[3] ℚ_[3]
    (by simpa [hx] using (hv 0).symm)),
  by rw [p3Diag_card]; norm_num, p3Red_card (by decide)⟩

/-- **Drop-One Sharpness ($I_{\mathrm{tot}} \le I$)**: diagonal reduction mod $(27)$ fails. -/
theorem sharpness_drop_totalReducibility_le :
    let I : Ideal ℤ_[3] := Ideal.span {(3 : ℤ_[3]) ^ 3}
    ¬ ∃ φ : padic3CsdGma2.Elem (fun _ : Fin 2 => 1) →+* Matrix (Fin 1) (Fin 1) (ℤ_[3] ⧸ I),
      ∀ (x : padic3CsdGma2.Elem (fun _ : Fin 2 => 1)) (r : ℤ_[3]),
        x.val ⟨0, 0⟩ ⟨0, 0⟩ = algebraMap ℤ_[3] ℚ_[3] r → φ x 0 0 = Ideal.Quotient.mk I r := by
  dsimp only; rintro ⟨φ, hφ⟩; let M := mkP3Mat 1 1 1 1
  have hmul : φ (M * M) 0 0 = φ M 0 0 * φ M 0 0 := by simp [map_mul, Matrix.mul_apply]
  rw [hφ (M * M) 10 (by rw [mkP3Mat_mul]; simp only [mkP3Mat, Matrix.of_apply, ↓reduceIte]
                        norm_cast), hφ M 1 (by simp [M, mkP3Mat]), ← map_mul, mul_one,
    ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hmul
  have := (span_pow_le_span_pow_iff (PadicInt.irreducible_p (p := 3)) 2 3).mp
    (Ideal.span_singleton_le_iff_mem _ |>.mpr (by convert hmul using 1; norm_num)); omega
end Padic3GroundEvaluations
end PaperLib.GmaCongruenceLattice
end
