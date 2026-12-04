/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CoordinateAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CoordinateAlgebra.Basis

/-!
# Coarse Projective Line Veronese Identification

Given a Geigle–Lenzing homogeneous coordinate algebra `WeightedCoordAlg p lam`
($S(\mathbf{p}, \boldsymbol{\lambda})$) over a commutative ring `k`, this module establishes the
coarse projective line identification via the Veronese $k$-subalgebra along the canonical element
$\vec{c} = \mathrm{canonical}(\mathbf{p})$, proved unconditionally under standard Lean axioms:

1. Injectivity of `m ↦ m • StringGroup.canonical p` for positive weights `0 < p i`.
2. The Veronese $k$-subalgebra `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarseSubalgebra`
   ($\bigoplus_{m \ge 0} S(\mathbf{p}, \boldsymbol{\lambda})_{m\vec{c}}$) equipped with its
   internal `ℕ`-grading `coarsePiece` and graded algebra structure `coarseGradedAlgebra`.
3. The $\mathbb{N}$-graded $k$-algebra isomorphism
   `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarseAlgEquiv` with `MvPolynomial (Fin 2) k`
   ($U_0 \mapsto x_0^{p_0}$, $U_1 \mapsto x_1^{p_1}$) and the degreewise $k$-linear equivalence
   `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarsePieceLinearEquiv`.

## Main definitions

* `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarseSubalgebra`: the coarse Veronese
  $k$-subalgebra $\sum_{m \ge 0} S(\mathbf{p}, \boldsymbol{\lambda})_{m\vec{c}}$.
* `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarsePiece`: the degree-$m$ homogeneous piece
  of `coarseSubalgebra p lam` (`m : ℕ`).
* `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarseGradedAlgebra`: internal `ℕ`-graded
  $k$-algebra structure on `coarseSubalgebra p lam` for positive weights.
* `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarseAlgHom`,
  `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarseAlgEquiv`: the canonical $k$-algebra
  homomorphism and isomorphism $k[U_0, U_1] \xrightarrow{\sim}
  S(\mathbf{p}, \boldsymbol{\lambda})_{\mathbb{N}\vec{c}}$.
* `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarsePieceLinearEquiv`: degreewise $k$-linear
  isomorphism $k[U_0, U_1]_m \xrightarrow{\sim} S(\mathbf{p}, \boldsymbol{\lambda})_{m\vec{c}}$.

## Main results

* `PaperLib.AlgebraicGeometry.WeightedCoordAlg.nsmul_canonical_injective`: injectivity of
  $m \mapsto m\vec{c}$ for positive weights `0 < p i`.
* `PaperLib.AlgebraicGeometry.WeightedCoordAlg.isInternal_coarsePiece`: internal direct-sum
  `ℕ`-grading of `coarseSubalgebra p lam`.
* `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarseAlgHom_mem_coarsePiece`,
  `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarseAlgHom_bijective`,
  `PaperLib.AlgebraicGeometry.WeightedCoordAlg.coarseAlgEquiv_mem_coarsePiece_iff`: degree
  preservation, bijectivity, and homogeneous reflection for `coarseAlgHom` / `coarseAlgEquiv`.
* `PaperLib.AlgebraicGeometry.WeightedCoordAlg.nontrivial_coarseSubalgebra`: nontriviality of
  `coarseSubalgebra p lam` over any nontrivial commutative ring `k` for positive weights.

## References

* W. Geigle and H. Lenzing, *A class of weighted projective curves arising in representation theory
  of finite-dimensional algebras* (1987), Singularities, Representation of Algebras, and Vector
  Bundles (Lambrecht, 1985), Lecture Notes in Mathematics 1273, 265-297, Sections 1-2.
* H. Lenzing, *Weighted projective lines and applications* (2011), Representations of Algebras and
  Related Topics, EMS Series of Congress Reports, 153-187, Section 1.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. II,
  Section 2 & Exercise II.5.13, ISBN 0-387-90244-9, MR463157.

## Tags

weighted projective line, Geigle-Lenzing coordinate algebra, Veronese subalgebra, projective line,
graded algebra
-/

public section

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.WeightedCoordAlg

namespace PaperLib.AlgebraicGeometry.WeightedCoordAlg

universe u

section CoarseProjectiveLine

variable {k : Type u} [CommRing k] {n : ℕ}

/-- For positive weights `0 < p i`, `m ↦ m • canonical p` (`m : ℕ`) is injective. -/
theorem nsmul_canonical_injective {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) :
    Function.Injective (fun m : ℕ ↦ m • StringGroup.canonical p) := by
  intro m₁ m₂ hm
  have hc : StringGroup.coeffCanonical hp (m₁ • StringGroup.canonical p) =
      StringGroup.coeffCanonical hp (m₂ • StringGroup.canonical p) :=
    congrArg (StringGroup.coeffCanonical hp) hm
  simp only [← natCast_zsmul, StringGroup.coeffCanonical_zsmul_canonical hp] at hc
  exact Nat.cast_injective hc

/-- The coarse Veronese $k$-subalgebra
$\bigoplus_{m \ge 0} S(\mathbf{p}, \boldsymbol{\lambda})_{m\vec{c}}$. -/
noncomputable def coarseSubalgebra (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    Subalgebra k (WeightedCoordAlg p lam) :=
  Submodule.toSubalgebra (⨆ m : ℕ, piece p lam (m • StringGroup.canonical p))
    (Submodule.mem_iSup_of_mem 0 (by simpa using one_mem_piece_zero p lam))
    fun {a b} ha hb ↦ by
      induction ha using Submodule.iSup_induction' with
      | mem m₁ x₁ hx₁ =>
        induction hb using Submodule.iSup_induction' with
        | mem m₂ _ hy₂ =>
          refine Submodule.mem_iSup_of_mem (m₁ + m₂) ?_
          rw [add_nsmul]
          exact mul_mem_piece p lam hx₁ hy₂
        | zero => simp
        | add _ _ _ _ hy₁ hy₂ => rw [mul_add]; exact add_mem hy₁ hy₂
      | zero => simp
      | add _ _ _ _ hx₁ hx₂ => rw [add_mul]; exact add_mem hx₁ hx₂

/-- Underlying $k$-submodule of `coarseSubalgebra p lam`. -/
theorem toSubmodule_coarseSubalgebra (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    Subalgebra.toSubmodule (coarseSubalgebra p lam) =
      ⨆ m : ℕ, piece p lam (m • StringGroup.canonical p) := by
  rfl

/-- Membership characterization for `coarseSubalgebra p lam`. -/
@[grind =] theorem mem_coarseSubalgebra_iff (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    {s : WeightedCoordAlg p lam} :
    s ∈ coarseSubalgebra p lam ↔ s ∈ ⨆ m : ℕ, piece p lam (m • StringGroup.canonical p) := by
  rfl

/-- Any element of `piece p lam (m • StringGroup.canonical p)` belongs to `coarseSubalgebra`. -/
theorem mem_coarseSubalgebra_of_mem_piece_nsmul_canonical (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) {m : ℕ} {s : WeightedCoordAlg p lam}
    (hs : s ∈ piece p lam (m • StringGroup.canonical p)) :
    s ∈ coarseSubalgebra p lam :=
  Submodule.mem_iSup_of_mem m hs

/-- Each weight power `gen p lam i ^ p i` belongs to `coarseSubalgebra p lam`. -/
theorem gen_pow_weight_mem_coarseSubalgebra (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (i : Fin (n + 2)) : gen p lam i ^ p i ∈ coarseSubalgebra p lam :=
  mem_coarseSubalgebra_of_mem_piece_nsmul_canonical p lam (m := 1)
    (by simpa using gen_pow_weight_mem_piece_canonical p lam i)

/-- The degree-`m` homogeneous piece of `coarseSubalgebra p lam` (`m : ℕ`). -/
noncomputable def coarsePiece (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (m : ℕ) :
    Submodule k (coarseSubalgebra p lam) :=
  (piece p lam (m • StringGroup.canonical p)).comap (coarseSubalgebra p lam).val.toLinearMap

/-- Definitional unfolding of `coarsePiece`. -/
theorem coarsePiece_def (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (m : ℕ) :
    coarsePiece p lam m =
      (piece p lam (m • StringGroup.canonical p)).comap
        (coarseSubalgebra p lam).val.toLinearMap := by
  rfl

/-- Membership characterization for `coarsePiece p lam m`. -/
@[simp, grind =] theorem mem_coarsePiece_iff (p : Fin (n + 2) → ℕ) (lam : Fin n → k) {m : ℕ}
    {x : coarseSubalgebra p lam} :
    x ∈ coarsePiece p lam m ↔
      (x : WeightedCoordAlg p lam) ∈ piece p lam (m • StringGroup.canonical p) := by
  rfl

/-- The image of `coarsePiece p lam m` inside `WeightedCoordAlg p lam` equals
`piece p lam (m • StringGroup.canonical p)`. -/
theorem map_coarsePiece (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (m : ℕ) :
    (coarsePiece p lam m).map (coarseSubalgebra p lam).val.toLinearMap =
      piece p lam (m • StringGroup.canonical p) := by
  refine le_antisymm (Submodule.map_comap_le _ _) fun s hs ↦ ?_
  exact ⟨⟨s, mem_coarseSubalgebra_of_mem_piece_nsmul_canonical p lam hs⟩, hs, rfl⟩

/-- Multiplicative `SetLike.GradedMonoid` instance on `coarsePiece p lam`. -/
instance instGradedMonoidCoarsePiece (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    SetLike.GradedMonoid (coarsePiece p lam) where
  one_mem := by simpa [mem_coarsePiece_iff] using one_mem_piece_zero p lam
  mul_mem _ _ _ _ hx₁ hx₂ := by
    rw [mem_coarsePiece_iff, Subalgebra.coe_mul, add_nsmul]
    exact mul_mem_piece p lam hx₁ hx₂

private lemma injective_coeAddMonoidHom_coarsePiece {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Function.Injective (DirectSum.coeAddMonoidHom (coarsePiece p lam)) := by
  classical
  intro u₁ u₂ hu₁₂
  refine sub_eq_zero.mp ?_
  set u := u₁ - u₂
  have hu : DirectSum.coeAddMonoidHom (coarsePiece p lam) u = 0 := by
    simp [u, map_sub, hu₁₂]
  ext m₀
  have hcoe : (DirectSum.coeAddMonoidHom (coarsePiece p lam) u : WeightedCoordAlg p lam) = 0 :=
    congrArg Subtype.val hu
  rw [← DirectSum.sum_support_of u, map_sum, AddSubmonoidClass.coe_finsetSum] at hcoe
  have hdec := congrArg
    (fun s ↦ (DirectSum.decompose (piece p lam) s (m₀ • StringGroup.canonical p) :
      WeightedCoordAlg p lam)) hcoe
  rw [DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero,
    DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
    AddSubmonoidClass.coe_finsetSum] at hdec
  have hterm : ∀ m ∈ u.support,
      (DirectSum.decompose (piece p lam)
        ((DirectSum.coeAddMonoidHom (coarsePiece p lam)
          (DirectSum.of (fun m ↦ coarsePiece p lam m) m (u m)) : coarseSubalgebra p lam) :
            WeightedCoordAlg p lam) (m₀ • StringGroup.canonical p) :
              WeightedCoordAlg p lam) =
        if m = m₀ then ((u m₀ : coarsePiece p lam m₀) : WeightedCoordAlg p lam) else 0 := by
    intro m _
    rw [DirectSum.coeAddMonoidHom_of]
    have hm : ((u m : coarsePiece p lam m) : WeightedCoordAlg p lam) ∈
        piece p lam (m • StringGroup.canonical p) := (u m).2
    split_ifs with hmm₀
    · subst hmm₀; exact DirectSum.decompose_of_mem_same (piece p lam) hm
    · exact DirectSum.decompose_of_mem_ne (piece p lam) hm fun heq ↦
        hmm₀ (nsmul_canonical_injective hp heq)
  rw [Finset.sum_congr rfl hterm] at hdec
  by_cases hm₀ : m₀ ∈ u.support
  · rwa [Finset.sum_ite_eq' u.support m₀, ite_eq_left hm₀] at hdec
  · rw [DFinsupp.notMem_support_iff.mp hm₀]; rfl

private lemma surjective_coeAddMonoidHom_coarsePiece (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    Function.Surjective (DirectSum.coeAddMonoidHom (coarsePiece p lam)) := by
  intro x
  have hex : ∀ s ∈ ⨆ m : ℕ, piece p lam (m • StringGroup.canonical p),
      ∃ hs : s ∈ coarseSubalgebra p lam,
        (⟨s, hs⟩ : coarseSubalgebra p lam) ∈
          Set.range (DirectSum.coeAddMonoidHom (coarsePiece p lam)) := by
    intro s hs
    induction hs using Submodule.iSup_induction' with
    | mem m y hy =>
      exact ⟨mem_coarseSubalgebra_of_mem_piece_nsmul_canonical p lam hy,
        DirectSum.of (fun m ↦ coarsePiece p lam m) m
          ⟨⟨y, mem_coarseSubalgebra_of_mem_piece_nsmul_canonical p lam hy⟩, hy⟩, by simp⟩
    | zero => exact ⟨zero_mem _, 0, map_zero _⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨hy₁, u₁, hu₁⟩ := h₁
      obtain ⟨hy₂, u₂, hu₂⟩ := h₂
      exact ⟨add_mem hy₁ hy₂, u₁ + u₂, by rw [map_add, hu₁, hu₂]; rfl⟩
  obtain ⟨_, u, hu⟩ := hex x.1 x.2
  exact ⟨u, hu⟩

/-- For positive weights `0 < p i`, `coarsePiece p lam` is an internal `ℕ`-grading. -/
theorem isInternal_coarsePiece {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    DirectSum.IsInternal (coarsePiece p lam) :=
  ⟨injective_coeAddMonoidHom_coarsePiece hp lam,
    surjective_coeAddMonoidHom_coarsePiece p lam⟩

/-- Internal `ℕ`-graded $k$-algebra structure on `coarseSubalgebra p lam` for positive weights. -/
@[instance_reducible]
noncomputable def coarseGradedAlgebra {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) : GradedAlgebra (coarsePiece p lam) :=
  (isInternal_coarsePiece hp lam).gradedAlgebra

/-- Canonical $k$-algebra homomorphism $\iota_{\mathrm{coarse}} : k[U_0, U_1] \to
\bigoplus_{m \ge 0} S(\mathbf{p}, \boldsymbol{\lambda})_{m\vec{c}}$ sending $U_0 \mapsto x_0^{p_0}$
and $U_1 \mapsto x_1^{p_1}$. -/
noncomputable def coarseAlgHom (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    MvPolynomial (Fin 2) k →ₐ[k] coarseSubalgebra p lam :=
  MvPolynomial.aeval
    (Fin.cons ⟨gen p lam 0 ^ p 0, gen_pow_weight_mem_coarseSubalgebra p lam 0⟩
      (Fin.cons ⟨gen p lam 1 ^ p 1, gen_pow_weight_mem_coarseSubalgebra p lam 1⟩
        fun j ↦ Fin.elim0 j))

/-- Definitional unfolding of `coarseAlgHom`. -/
theorem coarseAlgHom_def (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    coarseAlgHom p lam =
      MvPolynomial.aeval
        (Fin.cons ⟨gen p lam 0 ^ p 0, gen_pow_weight_mem_coarseSubalgebra p lam 0⟩
          (Fin.cons ⟨gen p lam 1 ^ p 1, gen_pow_weight_mem_coarseSubalgebra p lam 1⟩
            fun j ↦ Fin.elim0 j)) := by
  rfl

/-- Image of `X 0` under `coarseAlgHom p lam` is `gen p lam 0 ^ p 0`. -/
@[simp, grind =] theorem coe_coarseAlgHom_X_zero (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    (coarseAlgHom p lam (MvPolynomial.X 0) : WeightedCoordAlg p lam) = gen p lam 0 ^ p 0 := by
  rw [coarseAlgHom_def, MvPolynomial.aeval_X]; rfl

/-- Image of `X 1` under `coarseAlgHom p lam` is `gen p lam 1 ^ p 1`. -/
@[simp, grind =] theorem coe_coarseAlgHom_X_one (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    (coarseAlgHom p lam (MvPolynomial.X 1) : WeightedCoordAlg p lam) = gen p lam 1 ^ p 1 := by
  rw [coarseAlgHom_def, MvPolynomial.aeval_X]; rfl

/-- `coarseAlgHom p lam` maps `homogeneousSubmodule (Fin 2) k m` into `coarsePiece p lam m`. -/
theorem coarseAlgHom_mem_coarsePiece (p : Fin (n + 2) → ℕ) (lam : Fin n → k) {m : ℕ}
    {f : MvPolynomial (Fin 2) k} (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k m) :
    coarseAlgHom p lam f ∈ coarsePiece p lam m := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hf
  change MvPolynomial.IsWeightedHomogeneous 1 f m at hf
  refine MvPolynomial.IsWeightedHomogeneous.induction_on (motive := fun g _ ↦
      coarseAlgHom p lam g ∈ coarsePiece p lam m) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂) (fun d r hr ↦ ?_) hf
  have hd : d 0 + d 1 = m := by
    have hw : (d.sum fun i c ↦ c • (1 : Fin 2 → ℕ) i) = m := hr
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hw
    simpa using hw
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_two,
    mem_coarsePiece_iff, map_mul, map_mul, map_pow, map_pow,
    Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow,
    coe_coarseAlgHom_X_zero, coe_coarseAlgHom_X_one]
  have hCr : (coarseAlgHom p lam (MvPolynomial.C r) : WeightedCoordAlg p lam) =
      algebraMap k (WeightedCoordAlg p lam) r := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
  rw [hCr, ← hd, add_nsmul]
  simpa using mul_mem_piece p lam (algebraMap_mem_piece_zero p lam r)
    (mul_mem_piece p lam
      (pow_mem_piece p lam (gen_pow_weight_mem_piece_canonical p lam 0) (d 0))
      (pow_mem_piece p lam (gen_pow_weight_mem_piece_canonical p lam 1) (d 1)))

private lemma coarseAlgHom_X_pow_mul_X_pow (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (a b : ℕ) :
    (coarseAlgHom p lam (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) :
      WeightedCoordAlg p lam) = gen p lam 0 ^ (a * p 0) * gen p lam 1 ^ (b * p 1) := by
  rw [map_mul, map_pow, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow,
    coe_coarseAlgHom_X_zero, coe_coarseAlgHom_X_one, ← pow_mul, ← pow_mul,
    mul_comm (p 0) a, mul_comm (p 1) b]

private lemma coeffCanonical_nsmul_canonical {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (m : ℕ) : StringGroup.coeffCanonical hp (m • StringGroup.canonical p) = m := by
  simp [← natCast_zsmul]

private lemma coe_pieceBasisOfCoeff_nsmul_canonical {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (m : ℕ) (a : Fin (m + 1)) :
    (pieceBasisOfCoeff hp lam (coeffCanonical_nsmul_canonical hp m) a :
        WeightedCoordAlg p lam) =
      gen p lam 0 ^ ((a : ℕ) * p 0) * gen p lam 1 ^ ((m - (a : ℕ)) * p 1) := by
  have hgen0 : ∀ i : Fin (n + 2),
      StringGroup.coeffGen hp (m • StringGroup.canonical p) i = 0 := fun i ↦ by
    simp [← natCast_zsmul]
  rw [coe_pieceBasisOfCoeff_apply, pieceBasisVec_def]
  simp [hgen0]

private lemma X_pow_mul_X_pow_mem_homogeneousSubmodule (m : ℕ) (a : Fin (m + 1)) :
    MvPolynomial.X 0 ^ (a : ℕ) * MvPolynomial.X 1 ^ (m - (a : ℕ)) ∈
      MvPolynomial.homogeneousSubmodule (Fin 2) k m := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have ha_le : (a : ℕ) ≤ m := Nat.lt_succ_iff.mp a.isLt
  have h0 : (MvPolynomial.X 0 ^ (a : ℕ) : MvPolynomial (Fin 2) k).IsHomogeneous (a : ℕ) := by
    simpa using (MvPolynomial.isHomogeneous_X k (0 : Fin 2)).pow (a : ℕ)
  have h1 : (MvPolynomial.X 1 ^ (m - (a : ℕ)) :
      MvPolynomial (Fin 2) k).IsHomogeneous (m - (a : ℕ)) := by
    simpa using (MvPolynomial.isHomogeneous_X k (1 : Fin 2)).pow (m - (a : ℕ))
  simpa [Nat.add_sub_of_le ha_le] using h0.mul h1

private lemma exists_homogeneous_coarseAlgHom_eq {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (m : ℕ) (y : piece p lam (m • StringGroup.canonical p)) :
    ∃ g ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k m,
      (coarseAlgHom p lam g : WeightedCoordAlg p lam) = y := by
  let Bm := pieceBasisOfCoeff hp lam (coeffCanonical_nsmul_canonical hp m)
  let g : MvPolynomial (Fin 2) k :=
    ∑ a : Fin (m + 1),
      Bm.repr y a • (MvPolynomial.X 0 ^ (a : ℕ) * MvPolynomial.X 1 ^ (m - (a : ℕ)))
  have hg_hom : g ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k m :=
    sum_mem fun a _ ↦ Submodule.smul_mem _ _ (X_pow_mul_X_pow_mem_homogeneousSubmodule m a)
  refine ⟨g, hg_hom, ?_⟩
  have hy_eq : (y : WeightedCoordAlg p lam) =
      ∑ a : Fin (m + 1), Bm.repr y a • (Bm a : WeightedCoordAlg p lam) := by
    have h := congrArg Subtype.val (Bm.sum_repr y).symm
    rwa [AddSubmonoidClass.coe_finsetSum] at h
  dsimp only [g]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum, hy_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, Subalgebra.coe_smul, coarseAlgHom_X_pow_mul_X_pow,
    coe_pieceBasisOfCoeff_nsmul_canonical]

private lemma coarseAlgHom_injective {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) : Function.Injective (coarseAlgHom p lam) := by
  let φ : MvPolynomial (Fin 2) k →ₗ[k] WeightedCoordAlg p lam :=
    (coarseSubalgebra p lam).val.toLinearMap.comp (coarseAlgHom p lam).toLinearMap
  have hφ_basis : ∀ u : ℕ × ℕ, φ (mvPolyFinTwoBasis k u) =
      reducedMonomialBasis hp lam
        (u.1 * p 0, u.2 * p 1, fun j ↦ ⟨0, hp j.succ.succ⟩) := fun u ↦ by
    rw [mvPolyFinTwoBasis_apply, reducedMonomialBasis_apply, reducedMonomial_def]
    change (coarseAlgHom p lam (MvPolynomial.X 0 ^ u.1 * MvPolynomial.X 1 ^ u.2) :
      WeightedCoordAlg p lam) = _
    rw [coarseAlgHom_X_pow_mul_X_pow]
    simp
  have hinj_idx : Function.Injective (fun u : ℕ × ℕ ↦
      (u.1 * p 0, u.2 * p 1, fun j : Fin n ↦ (⟨0, hp j.succ.succ⟩ : Fin (p j.succ.succ)))) :=
    fun u₁ u₂ hu ↦ Prod.ext (Nat.eq_of_mul_eq_mul_right (hp 0) (congrArg Prod.fst hu))
      (Nat.eq_of_mul_eq_mul_right (hp 1) (congrArg (Prod.fst ∘ Prod.snd) hu))
  have hli : LinearIndependent k (φ ∘ mvPolyFinTwoBasis k) := by
    have h := (reducedMonomialBasis hp lam).linearIndependent.comp _ hinj_idx
    convert h using 1; ext u; exact hφ_basis u
  have hker : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot'.mpr fun f hf ↦ by
    let c := (mvPolyFinTwoBasis k).repr f
    have hf_eq : f = ∑ u ∈ c.support, c u • mvPolyFinTwoBasis k u := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, c] using
        ((mvPolyFinTwoBasis k).linearCombination_repr f).symm
    rw [hf_eq, map_sum] at hf
    simp only [map_smul] at hf
    have hc0 := linearIndependent_iff'.mp hli c.support c hf
    have hczero : c = 0 := by
      ext u
      exact if hu : u ∈ c.support then hc0 u hu else Finsupp.notMem_support_iff.mp hu
    exact (mvPolyFinTwoBasis k).repr.injective (hczero.trans (map_zero _).symm)
  exact fun f₁ f₂ hf ↦ LinearMap.ker_eq_bot.mp hker (congrArg Subtype.val hf)

/-- For positive weights `0 < p i`, `coarseAlgHom p lam` is bijective. -/
theorem coarseAlgHom_bijective {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Function.Bijective (coarseAlgHom p lam) := by
  refine ⟨coarseAlgHom_injective hp lam, fun x ↦ ?_⟩
  suffices hs : (x : WeightedCoordAlg p lam) ∈
      ((coarseAlgHom p lam).range.map (coarseSubalgebra p lam).val).toSubmodule by
    rcases hs with ⟨_, ⟨f, rfl⟩, hyx⟩
    exact ⟨f, Subtype.ext hyx⟩
  refine Submodule.iSup_induction (motive := fun s ↦
      s ∈ ((coarseAlgHom p lam).range.map (coarseSubalgebra p lam).val).toSubmodule) _ x.2
    (fun m s hs ↦ ?_) (zero_mem _) (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
  obtain ⟨g, _, hgs⟩ := exists_homogeneous_coarseAlgHom_eq hp lam m ⟨s, hs⟩
  exact ⟨coarseAlgHom p lam g, ⟨g, rfl⟩, hgs⟩

/-- **Proposition (Coarse projective line identification)**: $k$-algebra isomorphism
$\iota_{\mathrm{coarse}} : k[U_0, U_1] \xrightarrow{\sim}
\bigoplus_{m \ge 0} S(\mathbf{p}, \boldsymbol{\lambda})_{m\vec{c}}$. -/
noncomputable def coarseAlgEquiv {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    MvPolynomial (Fin 2) k ≃ₐ[k] coarseSubalgebra p lam :=
  AlgEquiv.ofBijective (coarseAlgHom p lam) (coarseAlgHom_bijective hp lam)

/-- Underlying evaluation of `coarseAlgEquiv hp lam` as `coarseAlgHom p lam`. -/
@[simp, grind =] theorem coarseAlgEquiv_apply {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (f : MvPolynomial (Fin 2) k) :
    coarseAlgEquiv hp lam f = coarseAlgHom p lam f := by
  rfl

/-- Inverse image of `gen p lam 0 ^ p 0` under `coarseAlgEquiv hp lam` is `MvPolynomial.X 0`. -/
@[simp, grind =] theorem coarseAlgEquiv_symm_gen_pow_zero {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    (coarseAlgEquiv hp lam).symm
        ⟨gen p lam 0 ^ p 0, gen_pow_weight_mem_coarseSubalgebra p lam 0⟩ =
      MvPolynomial.X 0 :=
  (coarseAlgEquiv hp lam).symm_apply_eq.mpr (Subtype.ext (coe_coarseAlgHom_X_zero p lam).symm)

/-- Inverse image of `gen p lam 1 ^ p 1` under `coarseAlgEquiv hp lam` is `MvPolynomial.X 1`. -/
@[simp, grind =] theorem coarseAlgEquiv_symm_gen_pow_one {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    (coarseAlgEquiv hp lam).symm
        ⟨gen p lam 1 ^ p 1, gen_pow_weight_mem_coarseSubalgebra p lam 1⟩ =
      MvPolynomial.X 1 :=
  (coarseAlgEquiv hp lam).symm_apply_eq.mpr (Subtype.ext (coe_coarseAlgHom_X_one p lam).symm)

/-- Over any nontrivial commutative ring `k` and positive weights `0 < p i`, the coarse Veronese
subalgebra `coarseSubalgebra p lam` is nontrivial. -/
theorem nontrivial_coarseSubalgebra {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) : Nontrivial (coarseSubalgebra p lam) :=
  (coarseAlgEquiv hp lam).injective.nontrivial

private noncomputable def coarsePieceLinearMap (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) k m →ₗ[k]
      piece p lam (m • StringGroup.canonical p) where
  toFun f := ⟨(coarseAlgHom p lam f.1 : WeightedCoordAlg p lam),
    (mem_coarsePiece_iff p lam).mp (coarseAlgHom_mem_coarsePiece p lam f.2)⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Degreewise $k$-linear isomorphism
$k[U_0, U_1]_m \xrightarrow{\sim} S(\mathbf{p}, \boldsymbol{\lambda})_{m\vec{c}}$. -/
noncomputable def coarsePieceLinearEquiv {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) k m ≃ₗ[k]
      piece p lam (m • StringGroup.canonical p) :=
  LinearEquiv.ofBijective (coarsePieceLinearMap p lam m)
    ⟨fun f₁ f₂ hf ↦ by
        have hf' : (coarseAlgHom p lam f₁.1 : WeightedCoordAlg p lam) =
            (coarseAlgHom p lam f₂.1 : WeightedCoordAlg p lam) :=
          congrArg (Subtype.val : piece p lam _ → WeightedCoordAlg p lam) hf
        exact Subtype.ext ((coarseAlgHom_bijective hp lam).injective (Subtype.ext hf')),
      fun y ↦ by
        obtain ⟨g, hg_hom, hgy⟩ := exists_homogeneous_coarseAlgHom_eq hp lam m y
        exact ⟨⟨g, hg_hom⟩, Subtype.ext hgy⟩⟩

/-- Underlying evaluation of `coarsePieceLinearEquiv hp lam m` in `WeightedCoordAlg p lam`. -/
@[simp, grind =] theorem coe_coarsePieceLinearEquiv_apply {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) (lam : Fin n → k) (m : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (Fin 2) k m) :
    (coarsePieceLinearEquiv hp lam m f : WeightedCoordAlg p lam) =
      (coarseAlgHom p lam f.1 : WeightedCoordAlg p lam) := by
  rw [coarsePieceLinearEquiv]; rfl

/-- `coarseAlgEquiv` preserves and reflects homogeneous pieces in every degree `m : ℕ`. -/
@[grind =] theorem coarseAlgEquiv_mem_coarsePiece_iff {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) (lam : Fin n → k) {m : ℕ} {f : MvPolynomial (Fin 2) k} :
    coarseAlgEquiv hp lam f ∈ coarsePiece p lam m ↔
      f ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k m := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ coarseAlgHom_mem_coarsePiece p lam hf⟩
  rw [coarseAlgEquiv_apply, mem_coarsePiece_iff] at hf
  obtain ⟨g, hg⟩ := (coarsePieceLinearEquiv hp lam m).surjective ⟨_, hf⟩
  have hfg : f = g.1 := (coarseAlgHom_bijective hp lam).injective <| Subtype.ext <| by
    simpa [coe_coarsePieceLinearEquiv_apply] using (congrArg Subtype.val hg).symm
  exact hfg ▸ g.2

end CoarseProjectiveLine

section NonDegenerateExample

example : Nontrivial (coarseSubalgebra (![2, 2, 3] : Fin 3 → ℕ) (![1] : Fin 1 → ℚ)) :=
  nontrivial_coarseSubalgebra (by decide) (![1] : Fin 1 → ℚ)

end NonDegenerateExample

end PaperLib.AlgebraicGeometry.WeightedCoordAlg
