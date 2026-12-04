/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.GeneralizedMatrixAlgebra

/-!
# Off-Diagonal GMA Corner Quotients, Two-Term Expansions, and Model Representations

This module develops the algebraic corner-quotient infrastructure underlying Section 1.5 of
J. Bellaiche and G. Chenevier, *Families of Galois Representations and Selmer Groups*
(Asterisque 324, 2009), together with the canonical 2-block generalized matrix algebra (GMA)
model of Example 1.3.5 and upper-triangular semidirect representations.

## Main definitions and results

* `OffDiagQuot`, `mkOffDiagQuot`, `liftOffDiagQuot`: Off-diagonal
  corner quotient $M_{ij} \⧸ J_{ij}(E, I)$ equipped with its canonical $(R \⧸ I)$-module structure,
  `IsScalarTower R (R ⧸ I)` compatibility, Jordan--H\"older length invariance
  `offDiagQuot_length_eq_over_quotient`, and universal $(R \⧸ I)$-linear lift.
* `mkOffDiagQuot_gmaMul_entry`,
  `mkOffDiagQuot_rep_mul`: Two-term GMA and group representation
  expansion modulo $J_{ij}(E, I)$ for $i \ne j$, annihilating all intermediate paths
  $k \notin \{i, j\}$.
* `extDiagChar`, `extTotalDiagChar`: Multiplicative diagonal
  characters $\chi_i : G \to (R \⧸ I)^\times$ whenever off-diagonal pairing ideals lie in $I$.
* `modelGma2`, `upperTriRep2`, `AffGroup`, `affUpperRep`:
  Canonical 2-block GMA $\begin{pmatrix} R & R \\ R & R \end{pmatrix}$ with pairing parameter
  $t \in R$ ($I_{\mathrm{red}} = (t)$), general upper-triangular GMA representations, and
  concrete non-vacuity theorems `modelGma2_zmod3_offDiagQuot_nontrivial` and
  `modelGma2_int5_offDiagQuot_nontrivial`.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009).
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151–162.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal

open scoped BigOperators

section PrivateDefsBridges

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

private theorem gmaMul_entry_def (E : GenMatrixAlgebra R r M) (x y : GmaElem E) (i k : Fin r) :
    (gmaMul E x y).entry i k = ∑ j : Fin r, E.mulMap i j k (x.entry i j) (y.entry j k) :=
  rfl

private theorem gmaOne_entry_def (E : GenMatrixAlgebra R r M) (i j : Fin r) :
    (gmaOne E).entry i j = if h : i = j then h ▸ E.diagUnit i else 0 :=
  rfl

private theorem pairIdeal_def (E : GenMatrixAlgebra R r M) (i j : Fin r) :
    E.pairIdeal i j =
      Ideal.span (Set.range fun p : M i j × M j i => E.diagEquiv i (E.mulMap i j i p.1 p.2)) :=
  rfl

private theorem reducibilityIdeal_def (E : GenMatrixAlgebra R r M) {S : Type*} (P : Fin r → S) :
    E.reducibilityIdeal P = ⨆ (i : Fin r) (j : Fin r) (_ : P i ≠ P j), E.pairIdeal i j :=
  rfl

private theorem totalReducibilityIdeal_def (E : GenMatrixAlgebra R r M) :
    E.totalReducibilityIdeal = E.reducibilityIdeal id :=
  rfl

private theorem offDiagPathSubmodule_def (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (i j : Fin r) :
    E.offDiagPathSubmodule I i j =
      (I • (⊤ : Submodule R (M i j))) ⊔
        ⨆ (k : Fin r) (_ : k ≠ i) (_ : k ≠ j),
          Submodule.span R (Set.range fun p : M i k × M k j => E.mulMap i k j p.1 p.2) :=
  rfl

end PrivateDefsBridges

section OffDiagQuotModule

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Off-diagonal corner quotient module $M_{ij} \⧸ J_{ij}(E, I)$ modulo $I \cdot M_{ij}$ and all
intermediate two-step corner products through $k \notin \{i, j\}$
(Bellaiche--Chenevier, Asterisque 324, Theorem 1.5.5). -/
abbrev OffDiagQuot (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r) : Type _ :=
  (M i j) ⧸ (E.offDiagPathSubmodule I i j)

/-- Canonical $R$-linear quotient projection $M_{ij} \to \mathrm{OffDiagQuot}\;E\;I\;i\;j$. -/
@[expose]
def mkOffDiagQuot (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r) :
    M i j →ₗ[R] OffDiagQuot E I i j :=
  Submodule.mkQ (E.offDiagPathSubmodule I i j)

@[scoped simp]
theorem mkOffDiagQuot_apply (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r)
    (m : M i j) :
    mkOffDiagQuot E I i j m = Submodule.Quotient.mk m :=
  rfl

theorem mkOffDiagQuot_surjective (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r) :
    Function.Surjective (mkOffDiagQuot E I i j) :=
  Submodule.mkQ_surjective (E.offDiagPathSubmodule I i j)

theorem mkOffDiagQuot_eq_zero_iff (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r)
    (m : M i j) :
    mkOffDiagQuot E I i j m = 0 ↔ m ∈ E.offDiagPathSubmodule I i j :=
  Submodule.Quotient.mk_eq_zero (E.offDiagPathSubmodule I i j)

/-- Every scalar multiple $c \cdot m$ with $c \in I$ belongs to $J_{ij}(E, I)$. -/
theorem smul_mem_offDiagPathSubmodule (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r)
    {c : R} (hc : c ∈ I) (m : M i j) :
    c • m ∈ E.offDiagPathSubmodule I i j := by
  rw [offDiagPathSubmodule_def]
  exact Submodule.mem_sup_left (Submodule.smul_mem_smul hc Submodule.mem_top)

theorem mkOffDiagQuot_smul_eq_zero (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r)
    {c : R} (hc : c ∈ I) (m : M i j) :
    mkOffDiagQuot E I i j (c • m) = 0 := by
  rw [mkOffDiagQuot_eq_zero_iff]
  exact smul_mem_offDiagPathSubmodule E I i j hc m

/-- Every intermediate product $\varphi_{ikj}(a, b)$ with $k \notin \{i, j\}$ belongs to
$J_{ij}(E, I)$. -/
theorem mulMap_mem_offDiagPathSubmodule_of_ne (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (i k j : Fin r) (hki : k ≠ i) (hkj : k ≠ j) (a : M i k) (b : M k j) :
    E.mulMap i k j a b ∈ E.offDiagPathSubmodule I i j := by
  rw [offDiagPathSubmodule_def]
  apply Submodule.mem_sup_right
  have hmem : E.mulMap i k j a b ∈
      Submodule.span R (Set.range fun p : M i k × M k j => E.mulMap i k j p.1 p.2) :=
    Submodule.subset_span ⟨(a, b), rfl⟩
  have hle : Submodule.span R (Set.range fun p : M i k × M k j => E.mulMap i k j p.1 p.2) ≤
      ⨆ (k' : Fin r) (_ : k' ≠ i) (_ : k' ≠ j),
        Submodule.span R (Set.range fun p : M i k' × M k' j => E.mulMap i k' j p.1 p.2) := by
    refine le_iSup_of_le k ?_
    refine le_iSup_of_le hki ?_
    exact le_iSup_of_le hkj le_rfl
  exact hle hmem

theorem mkOffDiagQuot_mulMap_eq_zero_of_ne (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (i k j : Fin r) (hki : k ≠ i) (hkj : k ≠ j) (a : M i k) (b : M k j) :
    mkOffDiagQuot E I i j (E.mulMap i k j a b) = 0 := by
  rw [mkOffDiagQuot_eq_zero_iff]
  exact mulMap_mem_offDiagPathSubmodule_of_ne E I i k j hki hkj a b

/-- Natural $(R \⧸ I)$-module structure on `OffDiagQuot E I i j` induced by
$I \cdot M_{ij} \subseteq J_{ij}(E, I)$. -/
scoped instance offDiagQuotQuotientModule {E : GenMatrixAlgebra R r M} {I : Ideal R}
    {i j : Fin r} :
    Module (R ⧸ I) (OffDiagQuot E I i j) where
  smul c q :=
    Quotient.liftOn₂' c q (fun r₀ m => Submodule.Quotient.mk (r₀ • m)) (by
      intro r₁ m₁ r₂ m₂ hr hm
      rw [Submodule.quotientRel_def] at hr hm
      apply (Submodule.Quotient.eq (E.offDiagPathSubmodule I i j)).mpr
      have hdiff : r₁ • m₁ - r₂ • m₂ = (r₁ - r₂) • m₁ + r₂ • (m₁ - m₂) := by
        rw [sub_smul, smul_sub, sub_add_sub_cancel]
      rw [hdiff]
      exact (E.offDiagPathSubmodule I i j).add_mem
        (smul_mem_offDiagPathSubmodule E I i j hr m₁)
        ((E.offDiagPathSubmodule I i j).smul_mem r₂ hm))
  one_smul q := Quotient.inductionOn' q fun m => congr_arg Submodule.Quotient.mk (one_smul R m)
  mul_smul c₁ c₂ q :=
    Quotient.inductionOn₃' c₁ c₂ q fun r₁ r₂ m =>
      congr_arg Submodule.Quotient.mk (mul_smul r₁ r₂ m)
  smul_zero c := Quotient.inductionOn' c fun r₀ => congr_arg Submodule.Quotient.mk (smul_zero r₀)
  smul_add c q₁ q₂ :=
    Quotient.inductionOn₃' c q₁ q₂ fun r₀ m₁ m₂ =>
      congr_arg Submodule.Quotient.mk (smul_add r₀ m₁ m₂)
  add_smul c₁ c₂ q :=
    Quotient.inductionOn₃' c₁ c₂ q fun r₁ r₂ m =>
      congr_arg Submodule.Quotient.mk (add_smul r₁ r₂ m)
  zero_smul q := Quotient.inductionOn' q fun m => congr_arg Submodule.Quotient.mk (zero_smul R m)

@[scoped simp]
theorem offDiagQuot_quotient_smul_mk (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r)
    (r₀ : R) (m : M i j) :
    (Ideal.Quotient.mk I r₀) • mkOffDiagQuot E I i j m = mkOffDiagQuot E I i j (r₀ • m) :=
  rfl

theorem offDiagQuot_quotient_smul_eq_smul (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (i j : Fin r) (r₀ : R) (q : OffDiagQuot E I i j) :
    (Ideal.Quotient.mk I r₀) • q = r₀ • q :=
  Quotient.inductionOn' q fun _ => rfl

/-- Scalar-tower compatibility between $R$ and $R \⧸ I$ acting on `OffDiagQuot E I i j`. -/
scoped instance offDiagQuotIsScalarTower {E : GenMatrixAlgebra R r M} {I : Ideal R}
    {i j : Fin r} :
    IsScalarTower R (R ⧸ I) (OffDiagQuot E I i j) where
  smul_assoc r₀ c q :=
    Quotient.inductionOn₂' c q fun s m => congr_arg Submodule.Quotient.mk (mul_smul r₀ s m)

/-- Equality of Jordan--H\"older module lengths of `OffDiagQuot E I i j` over $R$ and $R \⧸ I$. -/
theorem offDiagQuot_length_eq_over_quotient (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (i j : Fin r) :
    Module.length R (OffDiagQuot E I i j) =
      Module.length (R ⧸ I) (OffDiagQuot E I i j) :=
  Module.length_eq_of_surjective Ideal.Quotient.mk_surjective

/-- Universal lift of an $R$-linear map $\psi : M_{ij} \to N$ vanishing on $J_{ij}(E, I)$ to an
$(R \⧸ I)$-linear map on `OffDiagQuot E I i j`. -/
@[expose]
def liftOffDiagQuot (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r)
    {N : Type*} [AddCommGroup N] [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N]
    (ψ : M i j →ₗ[R] N) (hψ : E.offDiagPathSubmodule I i j ≤ LinearMap.ker ψ) :
    OffDiagQuot E I i j →ₗ[R ⧸ I] N where
  toFun := Submodule.liftQ (E.offDiagPathSubmodule I i j) ψ hψ
  map_add' x y := map_add (Submodule.liftQ (E.offDiagPathSubmodule I i j) ψ hψ) x y
  map_smul' c x := by
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective c
    change Submodule.liftQ (E.offDiagPathSubmodule I i j) ψ hψ
        ((Ideal.Quotient.mk I r₀) • x) =
      (Ideal.Quotient.mk I r₀) • Submodule.liftQ (E.offDiagPathSubmodule I i j) ψ hψ x
    rw [offDiagQuot_quotient_smul_eq_smul, LinearMap.map_smul]
    have htower : (Ideal.Quotient.mk I r₀) •
        Submodule.liftQ (E.offDiagPathSubmodule I i j) ψ hψ x =
      (r₀ • (1 : R ⧸ I)) • Submodule.liftQ (E.offDiagPathSubmodule I i j) ψ hψ x := by
      congr 1
      change Ideal.Quotient.mk I r₀ = algebraMap R (R ⧸ I) r₀ * 1
      rw [mul_one]
      rfl
    rw [htower, smul_assoc, one_smul]

@[scoped simp]
theorem liftOffDiagQuot_mk (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r)
    {N : Type*} [AddCommGroup N] [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N]
    (ψ : M i j →ₗ[R] N) (hψ : E.offDiagPathSubmodule I i j ≤ LinearMap.ker ψ) (m : M i j) :
    liftOffDiagQuot E I i j ψ hψ (mkOffDiagQuot E I i j m) = ψ m :=
  rfl

/-- Spanning `OffDiagQuot E I i j` over $R \⧸ I$ is equivalent to spanning it over $R$. -/
theorem offDiagQuot_span_quotient_eq_top_iff (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (i j : Fin r) (s : Set (OffDiagQuot E I i j)) :
    Submodule.span (R ⧸ I) s = ⊤ ↔ Submodule.span R s = ⊤ := by
  constructor
  · intro hq
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span (R ⧸ I) s := hq ▸ Submodule.mem_top
    refine Submodule.span_induction (fun _ hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ hy hz => Submodule.add_mem _ hy hz) ?_ hx
    intro c y _ hy
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [offDiagQuot_quotient_smul_eq_smul]
    exact Submodule.smul_mem _ r₀ hy
  · intro hr
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span R s := hr ▸ Submodule.mem_top
    refine Submodule.span_induction (fun _ hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ hy hz => Submodule.add_mem _ hy hz) ?_ hx
    intro r₀ y _ hy
    rw [← offDiagQuot_quotient_smul_eq_smul E I i j r₀ y]
    exact Submodule.smul_mem _ (Ideal.Quotient.mk I r₀) hy

end OffDiagQuotModule

section Fin2PathSubmodule

/-- In a 2-block GMA ($r = 2$) with $i \ne j$, there are no intermediate indices
$k \notin \{i, j\}$, so $J_{ij}(E, I) = I \cdot M_{ij}$. -/
theorem offDiagPathSubmodule_fin2_eq_smul_top {R : Type*} [CommRing R]
    {M : Fin 2 → Fin 2 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 2 M) (I : Ideal R) {i j : Fin 2} (hij : i ≠ j) :
    E.offDiagPathSubmodule I i j = I • (⊤ : Submodule R (M i j)) := by
  rw [offDiagPathSubmodule_def, sup_eq_left]
  refine iSup_le fun k => iSup_le fun hki => iSup_le fun hkj => ?_
  exfalso
  fin_cases i
  · fin_cases j
    · exact hij rfl
    · fin_cases k
      · exact hki rfl
      · exact hkj rfl
  · fin_cases j
    · fin_cases k
      · exact hkj rfl
      · exact hki rfl
    · exact hij rfl

@[scoped simp]
theorem offDiagPathSubmodule_fin2_bot_eq_bot {R : Type*} [CommRing R]
    {M : Fin 2 → Fin 2 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 2 M) {i j : Fin 2} (hij : i ≠ j) :
    E.offDiagPathSubmodule (⊥ : Ideal R) i j = ⊥ := by
  rw [offDiagPathSubmodule_fin2_eq_smul_top E ⊥ hij, eq_bot_iff, Submodule.smul_le]
  intro r₀ hr₀ m _
  rw [Submodule.mem_bot] at hr₀
  rw [hr₀, zero_smul]
  exact zero_mem ⊥

end Fin2PathSubmodule

section TwoTermExpansionAndCharacters

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Left multiplication by a diagonal corner entry $a \in M_{ii}$ acts on $M_{ij}$ via the scalar
`E.diagEquiv i a`. -/
theorem offDiag_mulMap_diag_left_eq_smul (E : GenMatrixAlgebra R r M) (i j : Fin r)
    (a : M i i) (m : M i j) :
    E.mulMap i i j a m = (E.diagEquiv i a) • m := by
  have ha : (E.diagEquiv i).symm (E.diagEquiv i a) = a :=
    LinearEquiv.symm_apply_apply (E.diagEquiv i) a
  conv_lhs => rw [← ha]
  exact E.mul_diag_left i j (E.diagEquiv i a) m

/-- Right multiplication by a diagonal corner entry $b \in M_{jj}$ acts on $M_{ij}$ via the scalar
`E.diagEquiv j b`. -/
theorem offDiag_mulMap_diag_right_eq_smul (E : GenMatrixAlgebra R r M) (i j : Fin r)
    (m : M i j) (b : M j j) :
    E.mulMap i j j m b = (E.diagEquiv j b) • m := by
  have hb : (E.diagEquiv j).symm (E.diagEquiv j b) = b :=
    LinearEquiv.symm_apply_apply (E.diagEquiv j) b
  conv_lhs => rw [← hb]
  exact E.mul_diag_right i j m (E.diagEquiv j b)

/-- Two-term GMA off-diagonal expansion modulo $J_{ij}(E, I)$: for $i \ne j$, every intermediate
block $k \notin \{i, j\}$ in $(xy)_{ij}$ vanishes in `OffDiagQuot E I i j`, leaving only the two
diagonal-action boundary terms $k = i$ and $k = j$. -/
theorem mkOffDiagQuot_gmaMul_entry (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {i j : Fin r} (hij : i ≠ j) (x y : GmaElem E) :
    mkOffDiagQuot E I i j ((gmaMul E x y).entry i j) =
      (Ideal.Quotient.mk I (E.diagEquiv i (x.entry i i))) • mkOffDiagQuot E I i j (y.entry i j) +
        (Ideal.Quotient.mk I (E.diagEquiv j (y.entry j j))) •
          mkOffDiagQuot E I i j (x.entry i j) := by
  rw [gmaMul_entry_def, map_sum]
  have hsub : ({i, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ k ∈ (Finset.univ : Finset (Fin r)), k ∉ ({i, j} : Finset (Fin r)) →
      mkOffDiagQuot E I i j (E.mulMap i k j (x.entry i k) (y.entry k j)) = 0 := by
    intro k _ hk
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact mkOffDiagQuot_mulMap_eq_zero_of_ne E I i k j hk.1 hk.2 (x.entry i k) (y.entry k j)
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hij]
  rw [offDiag_mulMap_diag_left_eq_smul, offDiag_mulMap_diag_right_eq_smul]
  rw [LinearMap.map_smul, LinearMap.map_smul]
  rw [← offDiagQuot_quotient_smul_eq_smul E I i j, ← offDiagQuot_quotient_smul_eq_smul E I i j]

@[scoped simp]
theorem mkOffDiagQuot_gmaOne_entry (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {i j : Fin r} (hij : i ≠ j) :
    mkOffDiagQuot E I i j ((gmaOne E).entry i j) = 0 := by
  rw [gmaOne_entry_def, dite_eq_right_of_eq_false (eq_false hij), map_zero]

@[scoped simp]
theorem mkOffDiagQuot_rep_one (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G : Type*} [Group G] (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j) :
    mkOffDiagQuot E I i j ((ρ.rho 1).entry i j) = 0 := by
  rw [ρ.rho_one]
  exact mkOffDiagQuot_gmaOne_entry E I hij

/-- Two-term group representation expansion in `OffDiagQuot E I i j` for $i \ne j$. -/
theorem mkOffDiagQuot_rep_mul (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G : Type*} [Group G] (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j) (g h : G) :
    mkOffDiagQuot E I i j ((ρ.rho (g * h)).entry i j) =
      (Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i))) •
        mkOffDiagQuot E I i j ((ρ.rho h).entry i j) +
      (Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho h).entry j j))) •
        mkOffDiagQuot E I i j ((ρ.rho g).entry i j) := by
  rw [ρ.rho_mul]
  exact mkOffDiagQuot_gmaMul_entry E I hij (ρ.rho g) (ρ.rho h)

/-- Inclusion $I_{ij} \le I_{\mathcal{P}}$ whenever $P(i) \ne P(j)$. -/
theorem pairIdeal_le_reducibilityIdeal (E : GenMatrixAlgebra R r M) {S : Type*} (P : Fin r → S)
    {i j : Fin r} (hij : P i ≠ P j) :
    E.pairIdeal i j ≤ E.reducibilityIdeal P := by
  rw [reducibilityIdeal_def]
  refine le_iSup_of_le i ?_
  refine le_iSup_of_le j ?_
  exact le_iSup_of_le hij le_rfl

/-- Inclusion $I_{ij} \le I_{\mathrm{red}}$ for all $i \ne j$. -/
theorem pairIdeal_le_totalReducibilityIdeal (E : GenMatrixAlgebra R r M)
    {i j : Fin r} (hij : i ≠ j) :
    E.pairIdeal i j ≤ E.totalReducibilityIdeal := by
  rw [totalReducibilityIdeal_def]
  exact pairIdeal_le_reducibilityIdeal E id hij

/-- Reduction of the $i$-th diagonal entry of $\rho(g)$ in $R \⧸ I$. -/
@[expose]
def extDiagRes (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (i : Fin r) (g : G) : R ⧸ I :=
  Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i))

@[scoped simp]
theorem extDiagRes_one (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (i : Fin r) :
    extDiagRes E I ρ i 1 = 1 := by
  unfold extDiagRes
  rw [ρ.rho_one, gmaOne_entry_def, dite_eq_left_of_eq_true (eq_true rfl),
    E.diagEquiv_diagUnit i, map_one]

/-- Multiplicativity of the $i$-th diagonal entry modulo $I$ when $I_{ik} \le I$ for all
$k \ne i$ (Bellaiche--Chenevier, Proposition 1.5.1). -/
theorem extDiagRes_mul (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (i : Fin r)
    (hI : ∀ k : Fin r, k ≠ i → E.pairIdeal i k ≤ I) (g h : G) :
    extDiagRes E I ρ i (g * h) = extDiagRes E I ρ i g * extDiagRes E I ρ i h := by
  unfold extDiagRes
  rw [ρ.rho_mul, gmaMul_entry_def, map_sum, map_sum]
  have hsub : ({i} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ k ∈ (Finset.univ : Finset (Fin r)), k ∉ ({i} : Finset (Fin r)) →
      Ideal.Quotient.mk I
        (E.diagEquiv i (E.mulMap i k i ((ρ.rho g).entry i k) ((ρ.rho h).entry k i))) = 0 := by
    intro k _ hk
    rw [Finset.mem_singleton] at hk
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hI k hk (E.mul_mem_pairIdeal i k ((ρ.rho g).entry i k) ((ρ.rho h).entry k i))
  rw [← Finset.sum_subset hsub hzero, Finset.sum_singleton, E.diagEquiv_mul, map_mul]

/-- Character $\chi_i : G \to (R \⧸ I)^\times$ defined by the $i$-th diagonal corner of $\rho$
when $I_{ik} \le I$ for all $k \ne i$. -/
@[expose]
def extDiagChar (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (i : Fin r)
    (hI : ∀ k : Fin r, k ≠ i → E.pairIdeal i k ≤ I) : G →* (R ⧸ I)ˣ where
  toFun g :=
    { val := extDiagRes E I ρ i g
      inv := extDiagRes E I ρ i g⁻¹
      val_inv := by
        rw [← extDiagRes_mul E I ρ i hI g g⁻¹, mul_inv_cancel, extDiagRes_one]
      inv_val := by
        rw [← extDiagRes_mul E I ρ i hI g⁻¹ g, inv_mul_cancel, extDiagRes_one] }
  map_one' := Units.ext (extDiagRes_one E I ρ i)
  map_mul' g h := Units.ext (extDiagRes_mul E I ρ i hI g h)

@[scoped simp]
theorem extDiagChar_val (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (i : Fin r)
    (hI : ∀ k : Fin r, k ≠ i → E.pairIdeal i k ≤ I) (g : G) :
    ((extDiagChar E I ρ i hI g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)) :=
  rfl

/-- Canonical $i$-th diagonal character $\chi_i : G \to (R \⧸ I)^\times$ whenever
`E.totalReducibilityIdeal ≤ I`. -/
@[expose]
def extTotalDiagChar (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (hRed : E.totalReducibilityIdeal ≤ I) (i : Fin r) :
    G →* (R ⧸ I)ˣ :=
  extDiagChar E I ρ i fun _ hk =>
    le_trans (pairIdeal_le_totalReducibilityIdeal E (Ne.symm hk)) hRed

@[scoped simp]
theorem extTotalDiagChar_val (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (hRed : E.totalReducibilityIdeal ≤ I) (i : Fin r) (g : G) :
    ((extTotalDiagChar E I ρ hRed i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)) :=
  rfl

end TwoTermExpansionAndCharacters

section ConcreteModelGma

private theorem fin2_eq_of_ne {i j k : Fin 2} (hij : i ≠ j) (hjk : j ≠ k) : i = k := by
  fin_cases i
  · fin_cases j
    · exact False.elim (hij rfl)
    · fin_cases k
      · rfl
      · exact False.elim (hjk rfl)
  · fin_cases j
    · fin_cases k
      · exact False.elim (hjk rfl)
      · rfl
    · exact False.elim (hij rfl)

private theorem modelWeight_assoc {R : Type*} [CommRing R] (t : R) (i j k l : Fin 2) :
    (if i ≠ k ∧ k ≠ l then t else 1) * (if i ≠ j ∧ j ≠ k then t else 1) =
      (if i ≠ j ∧ j ≠ l then t else 1) * (if j ≠ k ∧ k ≠ l then t else 1) := by
  by_cases hij : i = j
  · subst hij
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, one_mul, mul_one]
  · by_cases hjk : j = k
    · subst hjk
      simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, mul_one]
    · have hik : i = k := fin2_eq_of_ne hij hjk
      subst hik
      by_cases hkl : i = l
      · subst hkl
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, one_mul, mul_one]
      · have hjl : j = l := fin2_eq_of_ne (Ne.symm hij) hkl
        subst hjl
        simp only [ne_eq, hij, not_false_eq_true, Ne.symm hij, and_self, not_true_eq_false,
          and_false, false_and, ↓reduceIte, one_mul]

/-- Canonical 2-block GMA $\begin{pmatrix} R & R \\ R & R \end{pmatrix}$ over a commutative ring
$R$ with off-diagonal pairing scalar $t \in R$ ($\varphi_{010}(b, c) = tbc = \varphi_{101}(c, b)$)
from Bellaiche--Chenevier, Example 1.3.5. -/
@[expose]
def modelGma2 (R : Type*) [CommRing R] (t : R) :
    GenMatrixAlgebra R 2 (fun _ _ => R) where
  mulMap i j k := (if i ≠ j ∧ j ≠ k then t else 1) • LinearMap.mul R R
  diagEquiv _ := LinearEquiv.refl R R
  mul_diag_left i j c x := by
    change (if i ≠ i ∧ i ≠ j then t else 1) * (c * x) = c • x
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, one_mul]
    rfl
  mul_diag_right i j x c := by
    change (if i ≠ j ∧ j ≠ j then t else 1) * (x * c) = c • x
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, one_mul]
    exact mul_comm x c
  diagEquiv_mul i a b := by
    change (if i ≠ i ∧ i ≠ i then t else 1) * (a * b) = a * b
    simp only [ne_eq, not_true_eq_false, and_self, ↓reduceIte, one_mul]
  mulMap_assoc i j k l a b c := by
    change (if i ≠ k ∧ k ≠ l then t else 1) * (((if i ≠ j ∧ j ≠ k then t else 1) * (a * b)) * c) =
      (if i ≠ j ∧ j ≠ l then t else 1) * (a * ((if j ≠ k ∧ k ≠ l then t else 1) * (b * c)))
    have hw := modelWeight_assoc t i j k l
    calc
      (if i ≠ k ∧ k ≠ l then t else 1) * (((if i ≠ j ∧ j ≠ k then t else 1) * (a * b)) * c) =
          ((if i ≠ k ∧ k ≠ l then t else 1) * (if i ≠ j ∧ j ≠ k then t else 1)) * (a * b * c) := by
        ring
      _ = ((if i ≠ j ∧ j ≠ l then t else 1) * (if j ≠ k ∧ k ≠ l then t else 1)) * (a * b * c) := by
        rw [hw]
      _ = (if i ≠ j ∧ j ≠ l then t else 1) *
          (a * ((if j ≠ k ∧ k ≠ l then t else 1) * (b * c))) := by
        ring
  trace_symm i j a b := by
    change (if i ≠ j ∧ j ≠ i then t else 1) * (a * b) =
      (if j ≠ i ∧ i ≠ j then t else 1) * (b * a)
    by_cases hij : i = j
    · subst hij
      simp only [ne_eq, not_true_eq_false, and_self, ↓reduceIte, one_mul]
      exact mul_comm a b
    · simp only [ne_eq, hij, not_false_eq_true, Ne.symm hij, and_self, ↓reduceIte]
      ring

@[scoped simp]
theorem modelGma2_diagEquiv_apply {R : Type*} [CommRing R] (t : R) (i : Fin 2) (x : R) :
    (modelGma2 R t).diagEquiv i x = x :=
  rfl

/-- Off-diagonal pairing ideal $I_{01}$ of `modelGma2 R t` equals $(t) \subseteq R$. -/
theorem modelGma2_pairIdeal_zero_one {R : Type*} [CommRing R] (t : R) :
    (modelGma2 R t).pairIdeal 0 1 = Ideal.span ({t} : Set R) := by
  apply le_antisymm
  · rw [pairIdeal_def, Ideal.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    dsimp only
    have heval : (modelGma2 R t).diagEquiv 0 ((modelGma2 R t).mulMap 0 1 0 a b) =
        t * (a * b) :=
      rfl
    rw [SetLike.mem_coe, heval, Ideal.mem_span_singleton]
    exact ⟨a * b, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem := (modelGma2 R t).mul_mem_pairIdeal 0 1 1 1
    have heval : (modelGma2 R t).diagEquiv 0 ((modelGma2 R t).mulMap 0 1 0 1 1) = t := by
      change t * (1 * 1) = t
      ring
    rwa [heval] at hmem

/-- Total reducibility ideal $I_{\mathrm{red}}$ of `modelGma2 R t` equals $(t) \subseteq R$. -/
theorem modelGma2_totalReducibilityIdeal {R : Type*} [CommRing R] (t : R) :
    (modelGma2 R t).totalReducibilityIdeal = Ideal.span ({t} : Set R) := by
  apply le_antisymm
  · rw [totalReducibilityIdeal_def, reducibilityIdeal_def]
    refine iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_
    fin_cases i
    · fin_cases j
      · exact False.elim (hij rfl)
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
        rw [modelGma2_pairIdeal_zero_one]
    · fin_cases j
      · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta]
        rw [(modelGma2 R t).pairIdeal_symm 1 0, modelGma2_pairIdeal_zero_one]
      · exact False.elim (hij rfl)
  · rw [← modelGma2_pairIdeal_zero_one t]
    exact pairIdeal_le_totalReducibilityIdeal (modelGma2 R t) zero_ne_one

/-- General upper-triangular GMA representation $g \mapsto \begin{pmatrix} d(g) & u(g) \\ 0 & 1
\end{pmatrix}$ into `modelGma2 R t` from a character $d : G \to R^\times$ and $d$-cocycle $u$. -/
@[expose]
def upperTriRep2 {R G : Type*} [CommRing R] [Group G] (t : R) (d : G →* Rˣ) (u : G → R)
    (hu_one : u 1 = 0) (hu_mul : ∀ g h : G, u (g * h) = (d g : R) * u h + u g) :
    GmaRepHom (modelGma2 R t) G where
  rho g :=
    { entry := fun i j =>
        if i = 0 ∧ j = 0 then (d g : R)
        else if i = 0 ∧ j = 1 then u g
        else if i = 1 ∧ j = 1 then 1
        else 0 }
  rho_one := by
    ext i j
    rw [gmaOne_entry_def]
    by_cases hij : i = j
    · subst hij
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, and_self, ↓reduceIte, map_one, Units.val_one]
        rfl
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, false_and, and_self, ↓reduceIte]
        rfl
    · rw [dite_eq_right_of_eq_false (eq_false hij)]
      fin_cases i
      · fin_cases j
        · exact False.elim (hij rfl)
        · exact hu_one
      · fin_cases j
        · rfl
        · exact False.elim (hij rfl)
  rho_mul g h := by
    ext i k
    rw [gmaMul_entry_def, Fin.sum_univ_two]
    fin_cases i
    · fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue]
        change ((d (g * h) : Rˣ) : R) =
          (if (0 : Fin 2) ≠ 0 ∧ (0 : Fin 2) ≠ 0 then t else 1) * ((d g : R) * (d h : R)) +
            (if (0 : Fin 2) ≠ 1 ∧ (1 : Fin 2) ≠ 0 then t else 1) * (u g * 0)
        rw [map_mul, Units.val_mul]
        simp only [ne_eq, not_true_eq_false, and_self, ↓reduceIte]
        ring
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
        change u (g * h) =
          (if (0 : Fin 2) ≠ 0 ∧ (0 : Fin 2) ≠ 1 then t else 1) * ((d g : R) * u h) +
            (if (0 : Fin 2) ≠ 1 ∧ (1 : Fin 2) ≠ 1 then t else 1) * (u g * 1)
        rw [hu_mul g h]
        simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
        ring
    · fin_cases k
      · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta]
        change (0 : R) =
          (if (1 : Fin 2) ≠ 0 ∧ (0 : Fin 2) ≠ 0 then t else 1) * (0 * (d h : R)) +
            (if (1 : Fin 2) ≠ 1 ∧ (1 : Fin 2) ≠ 0 then t else 1) * (1 * 0)
        ring
      · simp only [Fin.mk_one, Fin.isValue]
        change (1 : R) =
          (if (1 : Fin 2) ≠ 0 ∧ (0 : Fin 2) ≠ 1 then t else 1) * (0 * u h) +
            (if (1 : Fin 2) ≠ 1 ∧ (1 : Fin 2) ≠ 1 then t else 1) * (1 * 1)
        simp only [ne_eq, not_true_eq_false, and_self, ↓reduceIte]
        ring

@[scoped simp]
theorem upperTriRep2_entry_zero_zero {R G : Type*} [CommRing R] [Group G] (t : R)
    (d : G →* Rˣ) (u : G → R) (hu_one : u 1 = 0)
    (hu_mul : ∀ g h : G, u (g * h) = (d g : R) * u h + u g) (g : G) :
    ((upperTriRep2 t d u hu_one hu_mul).rho g).entry 0 0 = (d g : R) :=
  rfl

@[scoped simp]
theorem upperTriRep2_entry_zero_one {R G : Type*} [CommRing R] [Group G] (t : R)
    (d : G →* Rˣ) (u : G → R) (hu_one : u 1 = 0)
    (hu_mul : ∀ g h : G, u (g * h) = (d g : R) * u h + u g) (g : G) :
    ((upperTriRep2 t d u hu_one hu_mul).rho g).entry 0 1 = u g :=
  rfl

@[scoped simp]
theorem upperTriRep2_entry_one_one {R G : Type*} [CommRing R] [Group G] (t : R)
    (d : G →* Rˣ) (u : G → R) (hu_one : u 1 = 0)
    (hu_mul : ∀ g h : G, u (g * h) = (d g : R) * u h + u g) (g : G) :
    ((upperTriRep2 t d u hu_one hu_mul).rho g).entry 1 1 = 1 :=
  rfl

/-- Semidirect affine group $S \rtimes S^\times$ realizing upper-triangular matrices
$\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}$ over a commutative ring $S$. -/
@[ext]
structure AffGroup (S : Type*) [CommRing S] where
  /-- Upper-right translation coordinate $b \in S$. -/
  trans : S
  /-- Upper-left invertible scaling coordinate $a \in S^\times$. -/
  scale : Sˣ

/-- Identity element $\langle 0, 1 \rangle$ of `AffGroup S`. -/
scoped instance instOneAffGroup {S : Type*} [CommRing S] : One (AffGroup S) where
  one := ⟨0, 1⟩

/-- Semidirect multiplication $\langle b_1, a_1 \rangle \cdot \langle b_2, a_2 \rangle =
\langle a_1 b_2 + b_1, a_1 a_2 \rangle$ on `AffGroup S`. -/
scoped instance instMulAffGroup {S : Type*} [CommRing S] : Mul (AffGroup S) where
  mul g h := ⟨(g.scale : S) * h.trans + g.trans, g.scale * h.scale⟩

/-- Group inverse $\langle -a^{-1} b, a^{-1} \rangle$ on `AffGroup S`. -/
scoped instance instInvAffGroup {S : Type*} [CommRing S] : Inv (AffGroup S) where
  inv g := ⟨-((g.scale⁻¹ : Sˣ) : S) * g.trans, g.scale⁻¹⟩

/-- Group structure on `AffGroup S`. -/
scoped instance instGroupAffGroup {S : Type*} [CommRing S] : Group (AffGroup S) where
  mul_assoc g h k := by
    refine AffGroup.ext ?_ (mul_assoc g.scale h.scale k.scale)
    change ((g.scale * h.scale : Sˣ) : S) * k.trans + ((g.scale : S) * h.trans + g.trans) =
      (g.scale : S) * ((h.scale : S) * k.trans + h.trans) + g.trans
    rw [Units.val_mul]
    ring
  one_mul g := by
    refine AffGroup.ext ?_ (one_mul g.scale)
    change ((1 : Sˣ) : S) * g.trans + 0 = g.trans
    rw [Units.val_one, one_mul, add_zero]
  mul_one g := by
    refine AffGroup.ext ?_ (mul_one g.scale)
    change (g.scale : S) * 0 + g.trans = g.trans
    rw [mul_zero, zero_add]
  inv_mul_cancel g := by
    refine AffGroup.ext ?_ (inv_mul_cancel g.scale)
    change ((g.scale⁻¹ : Sˣ) : S) * g.trans + (-((g.scale⁻¹ : Sˣ) : S) * g.trans) = 0
    ring

/-- Scaling character $\langle b, a \rangle \mapsto a$ on `AffGroup S`. -/
@[expose]
def affScaleHom (S : Type*) [CommRing S] : AffGroup S →* Sˣ where
  toFun g := g.scale
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Standard upper-triangular representation $\langle b, a \rangle \mapsto
\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}$ of `AffGroup R` into `modelGma2 R t`. -/
@[expose]
def affUpperRep (R : Type*) [CommRing R] (t : R) :
    GmaRepHom (modelGma2 R t) (AffGroup R) :=
  upperTriRep2 t (affScaleHom R) AffGroup.trans rfl (fun _ _ => rfl)

@[scoped simp]
theorem affUpperRep_entry_zero_zero {R : Type*} [CommRing R] (t : R) (g : AffGroup R) :
    (((affUpperRep R t).rho g).entry 0 0) = (g.scale : R) :=
  rfl

@[scoped simp]
theorem affUpperRep_entry_zero_one {R : Type*} [CommRing R] (t : R) (g : AffGroup R) :
    (((affUpperRep R t).rho g).entry 0 1) = g.trans :=
  rfl

@[scoped simp]
theorem affUpperRep_entry_one_one {R : Type*} [CommRing R] (t : R) (g : AffGroup R) :
    (((affUpperRep R t).rho g).entry 1 1) = 1 :=
  rfl

/-- `OffDiagQuot (modelGma2 R t) I 0 1` is spanned over $R$ by the $(0, 1)$ entries of
`affUpperRep R t`. -/
theorem affUpperRep_span_eq_top {R : Type*} [CommRing R] (t : R) (I : Ideal R) :
    Submodule.span R (Set.range fun g : AffGroup R =>
      mkOffDiagQuot (modelGma2 R t) I 0 1 (((affUpperRep R t).rho g).entry 0 1)) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨r₀, rfl⟩ := mkOffDiagQuot_surjective (modelGma2 R t) I 0 1 q
  exact Submodule.subset_span ⟨⟨r₀, 1⟩, rfl⟩

/-- Character $\langle b, a \rangle \mapsto \overline{a} \in (R \⧸ I)^\times$ on `AffGroup R`. -/
@[expose]
def affQuotScaleChar (R : Type*) [CommRing R] (I : Ideal R) : AffGroup R →* (R ⧸ I)ˣ :=
  (Units.map (Ideal.Quotient.mk I).toMonoidHom).comp (affScaleHom R)

@[scoped simp]
theorem affQuotScaleChar_val {R : Type*} [CommRing R] (I : Ideal R) (g : AffGroup R) :
    ((affQuotScaleChar R I g : (R ⧸ I)ˣ) : R ⧸ I) = Ideal.Quotient.mk I (g.scale : R) :=
  rfl

/-- Concrete non-vacuity of `OffDiagQuot` over $R = \mathrm{ZMod}\;3$ at $I = \bot$. -/
theorem modelGma2_zmod3_offDiagQuot_nontrivial :
    Nontrivial (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) := by
  refine ⟨⟨mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1, 0, ?_⟩⟩
  intro h10
  rw [mkOffDiagQuot_eq_zero_iff,
    offDiagPathSubmodule_fin2_bot_eq_bot (modelGma2 (ZMod 3) 0) zero_ne_one,
    Submodule.mem_bot] at h10
  exact one_ne_zero h10

/-- Concrete non-vacuity of `OffDiagQuot` over $R = \mathbb{Z}$ with non-zero pairing ideal
$I_{\mathrm{red}} = 5\mathbb{Z} = I$. -/
theorem modelGma2_int5_offDiagQuot_nontrivial :
    Nontrivial
      (OffDiagQuot (modelGma2 ℤ 5) (Ideal.span ({(5 : ℤ)} : Set ℤ)) 0 1) := by
  let I5 : Ideal ℤ := Ideal.span ({(5 : ℤ)} : Set ℤ)
  refine ⟨⟨mkOffDiagQuot (modelGma2 ℤ 5) I5 0 1 1, 0, ?_⟩⟩
  intro h10
  rw [mkOffDiagQuot_eq_zero_iff,
    offDiagPathSubmodule_fin2_eq_smul_top (modelGma2 ℤ 5) I5 zero_ne_one] at h10
  have hle : (I5 • (⊤ : Submodule ℤ ℤ)) ≤ I5 := by
    rw [Submodule.smul_le]
    intro r₀ hr₀ m _
    exact I5.mul_mem_right m hr₀
  have h1I : (1 : ℤ) ∈ I5 := hle h10
  rw [Ideal.mem_span_singleton] at h1I
  obtain ⟨k, hk⟩ := h1I
  omega

/-- Sharpness witness for `extDiagRes_mul`: when the pairing ideal $I_{01} = \mathbb{Z}$ of
`modelGma2 ℤ 1` is NOT contained in $I = 5\mathbb{Z}$, diagonal reduction fails to be
multiplicative on GMA elements. -/
theorem modelGma2_diag_not_mul_without_pairIdeal_le :
    let E := modelGma2 ℤ 1
    let I5 : Ideal ℤ := Ideal.span ({(5 : ℤ)} : Set ℤ)
    let x : GmaElem E := { entry := fun i j => if i = 0 ∧ j = 1 then 1 else 0 }
    let y : GmaElem E := { entry := fun i j => if i = 1 ∧ j = 0 then 1 else 0 }
    ¬ (E.pairIdeal 0 1 ≤ I5) ∧
      Ideal.Quotient.mk I5 (E.diagEquiv 0 ((gmaMul E x y).entry 0 0)) ≠
        Ideal.Quotient.mk I5 (E.diagEquiv 0 (x.entry 0 0)) *
          Ideal.Quotient.mk I5 (E.diagEquiv 0 (y.entry 0 0)) := by
  dsimp only
  let I5 : Ideal ℤ := Ideal.span ({(5 : ℤ)} : Set ℤ)
  refine ⟨?_, ?_⟩
  · intro hle
    rw [modelGma2_pairIdeal_zero_one, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton] at hle
    obtain ⟨k, hk⟩ := hle
    omega
  · rw [gmaMul_entry_def, Fin.sum_univ_two]
    change Ideal.Quotient.mk I5 ((1 : ℤ) * (0 * 0) + 1 * (1 * 1)) ≠
      Ideal.Quotient.mk I5 0 * Ideal.Quotient.mk I5 0
    have h1 : (1 : ℤ) * (0 * 0) + 1 * (1 * 1) = 1 := by norm_num
    rw [h1, map_zero, mul_zero]
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    obtain ⟨k, hk⟩ := h0
    omega

end ConcreteModelGma

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
