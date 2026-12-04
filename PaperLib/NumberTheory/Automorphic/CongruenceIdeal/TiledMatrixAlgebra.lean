/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.PeirceIdempotents

import Mathlib.Tactic.FinCases

/-!
# Standard Matrix GMAs, Structural Tiled Ideal Algebras, and Arithmetic Witnesses

This module constructs the standard matrix generalized matrix algebra $M_r(R)$, structural tiled
ideal GMAs $E(\mathcal{A}) \subseteq M_r(R)$, exact off-diagonal pairing and reducibility ideal
formulas, arbitrary-rank depth-graded Iwahori algebras, concrete Iwahori $\Gamma_0(p^n)$ and
two-step $3 \times 3$ parabolic arithmetic witnesses over $\mathbb{Z}$, and sharpness
counterexamples, following J. Bellaiche and G. Chenevier, *Families of Galois Representations and
Selmer Groups* (Asterisque 324, 2009, Chapter 1, Sections 1.3--1.5) and K. A. Ribet, *A modular
construction of unramified p-extensions of $\mathbb{Q}(\mu_p)$* (Invent. Math. 34, 1976,
pp. 151--162).

## Main definitions and results

* `standardGma`,
  `standardGmaAlgEquiv`: Standard $r \times r$ matrix GMA over $R$
  and explicit trace-preserving $R$-algebra isomorphism
  `GmaElem (standardGma R r) ≃ₐ[R] Matrix (Fin r) (Fin r) R`, with `standardGma_pairIdeal`,
  `standardGma_totalReducibilityIdeal`, and `standardGma_kerSubmodule_eq_bot`.
* `TiledIdealAlgebra`,
  `tiledGma`,
  `tiledToMatrixAlgHom`,
  `tiledInclusionAlgHom`: Structural tiled ideal GMA
  $E(\mathcal{A})$ on ideal-subtype corners `↥(T.tile i j)`, injective trace-intertwining
  realization inside $M_r(R)$, exact image characterization `mem_range_tiledToMatrixAlgHom_iff`,
  and functorial inclusions.
* `tiledGma_pairIdeal`,
  `tiledGma_reducibilityIdeal`,
  `tiledGma_totalReducibilityIdeal`,
  `tiledGma_kerSubmodule_eq_bot_of_regular`: Exact pairing ideal
  formula $I_{ij} = A_{ij} A_{ji}$, partial/total reducibility ideal formulas, and trace
  faithfulness under right-regular corner elements.
* `fullTiledAlgebra`,
  `depthTiledAlgebra`,
  `iwahoriTiledAlgebra`,
  `parabolicTiledAlgebra3`: Full, depth-graded Iwahori, $2 \times 2$
  $\Gamma_0(I)$ Iwahori, and $3 \times 3$ two-step parabolic tiled GMAs, together with
  `gamma0Int_iwahori_nonvacuous`, `parabolic3Int_strict_reducibility_lt`,
  `upperTriangularTiledAlgebra_kerSubmodule_ne_bot`, and
  `exists_three_block_ideal_violating_submult`.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009).
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151–162.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal

open scoped BigOperators

section UnfoldHelpers

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

private theorem pairIdeal_eq (E : GenMatrixAlgebra R r M) (i j : Fin r) :
    E.pairIdeal i j =
      Ideal.span (Set.range fun p : M i j × M j i => E.diagEquiv i (E.mulMap i j i p.1 p.2)) := rfl

private theorem reducibilityIdeal_eq (E : GenMatrixAlgebra R r M) {S : Type*} (P : Fin r → S) :
    E.reducibilityIdeal P = ⨆ (i : Fin r) (j : Fin r) (_ : P i ≠ P j), E.pairIdeal i j := rfl

private theorem totalReducibilityIdeal_eq (E : GenMatrixAlgebra R r M) :
    E.totalReducibilityIdeal = E.reducibilityIdeal id := rfl

end UnfoldHelpers

section StandardMatrixGma

/-- The standard $r \times r$ matrix algebra $M_r(R)$ viewed as a multiplicity-free GMA with all
corners equal to $R$ (Bellaiche--Chenevier, Example 1.3.3). -/
@[expose]
def standardGma (R : Type*) [CommRing R] (r : ℕ) : GenMatrixAlgebra R r (fun _ _ => R) where
  mulMap _ _ _ := LinearMap.mul R R
  diagEquiv _ := LinearEquiv.refl R R
  mul_diag_left _ _ _ _ := rfl
  mul_diag_right _ _ x c := mul_comm x c
  diagEquiv_mul _ _ _ := rfl
  mulMap_assoc _ _ _ _ a b c := mul_assoc a b c
  trace_symm _ _ a b := mul_comm a b

/-- Canonical $R$-algebra isomorphism `GmaElem (standardGma R r) ≃ₐ[R] Matrix (Fin r) (Fin r) R`
identifying formal GMA elements with standard $r \times r$ matrices over $R$. -/
@[expose]
def standardGmaAlgEquiv (R : Type*) [CommRing R] (r : ℕ) :
    GmaElem (standardGma R r) ≃ₐ[R] Matrix (Fin r) (Fin r) R where
  toFun x := Matrix.of x.entry
  invFun A := ⟨fun i j => A i j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := Matrix.ext fun _ _ => rfl
  map_add' _ _ := rfl
  commutes' c := by
    ext i j
    dsimp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [gmaAlgebraMap_entry_same, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_eq]
      rfl
    · rw [gmaAlgebraMap_entry_ne (standardGma R r) c hij, Matrix.algebraMap_eq_diagonal,
        Matrix.diagonal_apply_ne _ hij]

/-- Entrywise evaluation of `standardGmaAlgEquiv R r`. -/
@[scoped simp]
theorem standardGmaAlgEquiv_apply (R : Type*) [CommRing R] (r : ℕ)
    (x : GmaElem (standardGma R r)) (i j : Fin r) :
    standardGmaAlgEquiv R r x i j = x.entry i j := rfl

/-- Entrywise evaluation of `(standardGmaAlgEquiv R r).symm`. -/
@[scoped simp]
theorem standardGmaAlgEquiv_symm_entry (R : Type*) [CommRing R] (r : ℕ)
    (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    ((standardGmaAlgEquiv R r).symm A).entry i j = A i j := rfl

/-- `standardGmaAlgEquiv` intertwines `gmaTrace (standardGma R r)` with `Matrix.trace`. -/
theorem gmaTrace_standardGma (R : Type*) [CommRing R] (r : ℕ)
    (x : GmaElem (standardGma R r)) :
    gmaTrace (standardGma R r) x = Matrix.trace (standardGmaAlgEquiv R r x) := rfl

/-- `standardGmaAlgEquiv` maps `cornerEmbed (standardGma R r) i j c` to `Matrix.single i j c`. -/
theorem standardGmaAlgEquiv_cornerEmbed (R : Type*) [CommRing R] (r : ℕ) (i j : Fin r) (c : R) :
    standardGmaAlgEquiv R r (cornerEmbed (standardGma R r) i j c) = Matrix.single i j c := by
  ext a b
  rw [standardGmaAlgEquiv_apply]
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl, rfl⟩
    rw [cornerEmbed_entry_same, Matrix.single_apply_same]
  · have h' : ¬(a = i ∧ b = j) := fun hab => h ⟨hab.1.symm, hab.2.symm⟩
    rw [cornerEmbed_entry_of_ne (standardGma R r) i j a b c h',
      Matrix.single_apply_of_ne i j c a b h]

/-- `standardGmaAlgEquiv` maps `peirceIdem (standardGma R r) i` to `Matrix.single i i 1`. -/
theorem standardGmaAlgEquiv_peirceIdem (R : Type*) [CommRing R] (r : ℕ) (i : Fin r) :
    standardGmaAlgEquiv R r (peirceIdem (standardGma R r) i) = Matrix.single i i 1 := by
  rw [← cornerEmbed_diagUnit, ← standardGmaAlgEquiv_cornerEmbed]
  rfl

/-- Every corner pairing ideal of `standardGma R r` is the unit ideal `⊤`. -/
@[scoped simp]
theorem standardGma_pairIdeal (R : Type*) [CommRing R] (r : ℕ) (i j : Fin r) :
    (standardGma R r).pairIdeal i j = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : (standardGma R r).diagEquiv i ((standardGma R r).mulMap i j i 1 1) = 1 := mul_one 1
  rw [← h1]
  exact (standardGma R r).mul_mem_pairIdeal i j 1 1

/-- For `2 ≤ r`, the total reducibility ideal of `standardGma R r` is the unit ideal `⊤`. -/
theorem standardGma_totalReducibilityIdeal (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) :
    (standardGma R r).totalReducibilityIdeal = ⊤ := by
  rw [totalReducibilityIdeal_eq, reducibilityIdeal_eq, Ideal.eq_top_iff_one]
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hne : id i0 ≠ id i1 := fun h => by
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hle : (standardGma R r).pairIdeal i0 i1 ≤
      ⨆ (i : Fin r) (j : Fin r) (_ : id i ≠ id j), (standardGma R r).pairIdeal i j := by
    refine le_iSup_of_le i0 ?_
    refine le_iSup_of_le i1 ?_
    exact le_iSup_of_le hne le_rfl
  rw [standardGma_pairIdeal] at hle
  exact hle Submodule.mem_top

/-- The central trace on `standardGma R r` is faithful: its trace kernel is `⊥`. -/
theorem standardGma_kerSubmodule_eq_bot (R : Type*) [CommRing R] (r : ℕ) :
    (gmaPseudorep (standardGma R r)).kerSubmodule = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext i j
  have h1 := (mem_gmaPseudorep_kerSubmodule_iff (standardGma R r) x).mp hx i j 1
  change x.entry i j * 1 = 0 at h1
  rw [mul_one] at h1
  exact h1

end StandardMatrixGma

section TiledIdealAlgebras

/-- Structural $r \times r$ tiled ideal family $\mathcal{A} = (A_{ij})_{1 \le i,j \le r}$ over a
commutative ring $R$ satisfying $A_{ii} = \top$ and $A_{ij} A_{jk} \le A_{ik}$, cutting out the
tiled generalized matrix algebra $E(\mathcal{A}) \subseteq M_r(R)$
(Bellaiche--Chenevier, Asterisque 324, Example 1.3.4). -/
@[ext]
structure TiledIdealAlgebra (R : Type*) [CommRing R] (r : ℕ) where
  /-- Ideal $A_{ij} \le R$ occupying matrix corner $(i, j)$. -/
  tile : Fin r → Fin r → Ideal R
  /-- Diagonal normalization $A_{ii} = \top = R$. -/
  tile_diag : ∀ i : Fin r, tile i i = ⊤
  /-- Submultiplicativity $A_{ij} \cdot A_{jk} \le A_{ik}$ under ideal multiplication. -/
  tile_mul_le : ∀ i j k : Fin r, tile i j * tile j k ≤ tile i k

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Ring product of elements from `T.tile i j` and `T.tile j k` belongs to `T.tile i k`. -/
theorem TiledIdealAlgebra.mul_mem_tile (T : TiledIdealAlgebra R r) {i j k : Fin r} {a b : R}
    (ha : a ∈ T.tile i j) (hb : b ∈ T.tile j k) : a * b ∈ T.tile i k :=
  T.tile_mul_le i j k (Ideal.mul_mem_mul ha hb)

/-- Diagonal $R$-linear equivalence `↥(T.tile i i) ≃ₗ[R] R` induced by `T.tile_diag i`. -/
@[expose]
def tiledDiagEquiv (T : TiledIdealAlgebra R r) (i : Fin r) : T.tile i i ≃ₗ[R] R where
  toFun x := x.1
  invFun c := ⟨c, by
    rw [T.tile_diag i]
    exact Submodule.mem_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bilinear corner multiplication `↥(T.tile i j) →ₗ[R] ↥(T.tile j k) →ₗ[R] ↥(T.tile i k)`
induced by ring multiplication in `R`. -/
@[expose]
def tiledMulMap (T : TiledIdealAlgebra R r) (i j k : Fin r) :
    T.tile i j →ₗ[R] T.tile j k →ₗ[R] T.tile i k where
  toFun a :=
    { toFun := fun b => ⟨a.1 * b.1, T.mul_mem_tile a.2 b.2⟩
      map_add' := fun b₁ b₂ => Subtype.ext (mul_add a.1 b₁.1 b₂.1)
      map_smul' := fun c b => Subtype.ext (mul_left_comm a.1 c b.1) }
  map_add' a₁ a₂ := LinearMap.ext fun b => Subtype.ext (add_mul a₁.1 a₂.1 b.1)
  map_smul' c a := LinearMap.ext fun b => Subtype.ext (mul_assoc c a.1 b.1)

/-- Structural tiled generalized matrix algebra $E(\mathcal{A})$ on ideal-subtype $R$-modules
`fun i j => T.tile i j` (Bellaiche--Chenevier, Example 1.3.4). -/
@[expose]
def tiledGma (T : TiledIdealAlgebra R r) : GenMatrixAlgebra R r (fun i j => T.tile i j) where
  mulMap := tiledMulMap T
  diagEquiv := tiledDiagEquiv T
  mul_diag_left _ _ c x := Subtype.ext (smul_eq_mul c x.1).symm
  mul_diag_right _ _ x c := Subtype.ext ((mul_comm x.1 c).trans (smul_eq_mul c x.1).symm)
  diagEquiv_mul _ _ _ := rfl
  mulMap_assoc _ _ _ _ a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  trace_symm _ _ a b := mul_comm a.1 b.1

/-- Canonical $R$-algebra homomorphism embedding `GmaElem (tiledGma T)` into
`Matrix (Fin r) (Fin r) R` via entrywise subtype coercion. -/
@[expose]
def tiledToMatrixAlgHom (T : TiledIdealAlgebra R r) :
    GmaElem (tiledGma T) →ₐ[R] Matrix (Fin r) (Fin r) R where
  toFun x := Matrix.of fun i j => (x.entry i j).1
  map_one' := by
    ext i j
    dsimp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      change ((gmaOne (tiledGma T)).entry i i).1 = (1 : Matrix (Fin r) (Fin r) R) i i
      rw [gmaOne_entry_same, Matrix.one_apply_eq]
      rfl
    · change ((gmaOne (tiledGma T)).entry i j).1 = (1 : Matrix (Fin r) (Fin r) R) i j
      rw [gmaOne_entry_ne (tiledGma T) hij, Submodule.coe_zero, Matrix.one_apply_ne hij]
  map_mul' x y := by
    ext i k
    dsimp only [Matrix.of_apply, Matrix.mul_apply]
    rw [GmaElem.mul_entry]
    exact map_sum (Submodule.subtype (T.tile i k)) _ Finset.univ
  map_zero' := Matrix.ext fun _ _ => rfl
  map_add' _ _ := Matrix.ext fun _ _ => rfl
  commutes' c := by
    ext i j
    dsimp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [gmaAlgebraMap_entry_same, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_eq]
      rfl
    · rw [gmaAlgebraMap_entry_ne (tiledGma T) c hij, Submodule.coe_zero,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_ne _ hij]

/-- Entrywise evaluation of `tiledToMatrixAlgHom T`. -/
@[scoped simp]
theorem tiledToMatrixAlgHom_apply (T : TiledIdealAlgebra R r) (x : GmaElem (tiledGma T))
    (i j : Fin r) : tiledToMatrixAlgHom T x i j = (x.entry i j).1 := rfl

/-- Injectivity of the canonical matrix realization `tiledToMatrixAlgHom T : E(T) →ₐ[R] M_r(R)`. -/
theorem tiledToMatrixAlgHom_injective (T : TiledIdealAlgebra R r) :
    Function.Injective (tiledToMatrixAlgHom T) := fun _ _ hxy =>
  GmaElem.entry_ext fun i j => Subtype.ext (congrFun (congrFun hxy i) j)

/-- `tiledToMatrixAlgHom T` intertwines `gmaTrace (tiledGma T)` with `Matrix.trace`. -/
theorem gmaTrace_tiledGma (T : TiledIdealAlgebra R r) (x : GmaElem (tiledGma T)) :
    gmaTrace (tiledGma T) x = Matrix.trace (tiledToMatrixAlgHom T x) := rfl

/-- A matrix `A : Matrix (Fin r) (Fin r) R` belongs to the image subalgebra of
`tiledToMatrixAlgHom T` if and only if `A i j ∈ T.tile i j` for all `i, j`. -/
theorem mem_range_tiledToMatrixAlgHom_iff (T : TiledIdealAlgebra R r)
    (A : Matrix (Fin r) (Fin r) R) :
    A ∈ (tiledToMatrixAlgHom T).range ↔ ∀ i j : Fin r, A i j ∈ T.tile i j := by
  constructor
  · rintro ⟨x, rfl⟩ i j
    exact (x.entry i j).2
  · exact fun hA => ⟨⟨fun i j => ⟨A i j, hA i j⟩⟩, Matrix.ext fun _ _ => rfl⟩

/-- Functorial $R$-algebra inclusion `GmaElem (tiledGma T₁) →ₐ[R] GmaElem (tiledGma T₂)` induced
by entrywise ideal inclusion `∀ i j, T₁.tile i j ≤ T₂.tile i j`. -/
@[expose]
def tiledInclusionAlgHom {T₁ T₂ : TiledIdealAlgebra R r}
    (hle : ∀ i j : Fin r, T₁.tile i j ≤ T₂.tile i j) :
    GmaElem (tiledGma T₁) →ₐ[R] GmaElem (tiledGma T₂) where
  toFun x := ⟨fun i j => ⟨(x.entry i j).1, hle i j (x.entry i j).2⟩⟩
  map_one' := by
    apply tiledToMatrixAlgHom_injective T₂
    rw [map_one]
    ext i j
    change tiledToMatrixAlgHom T₁ 1 i j = (1 : Matrix (Fin r) (Fin r) R) i j
    rw [map_one]
  map_mul' x y := by
    apply tiledToMatrixAlgHom_injective T₂
    rw [map_mul]
    ext i k
    change tiledToMatrixAlgHom T₁ (x * y) i k =
      (tiledToMatrixAlgHom T₁ x * tiledToMatrixAlgHom T₁ y) i k
    rw [map_mul]
  map_zero' := GmaElem.entry_ext fun _ _ => rfl
  map_add' _ _ := GmaElem.entry_ext fun _ _ => rfl
  commutes' c := by
    apply tiledToMatrixAlgHom_injective T₂
    rw [AlgHom.commutes]
    ext i j
    change tiledToMatrixAlgHom T₁ (algebraMap R _ c) i j =
      (algebraMap R (Matrix (Fin r) (Fin r) R) c) i j
    rw [AlgHom.commutes]

/-- Injectivity of `tiledInclusionAlgHom hle`. -/
theorem tiledInclusionAlgHom_injective {T₁ T₂ : TiledIdealAlgebra R r}
    (hle : ∀ i j : Fin r, T₁.tile i j ≤ T₂.tile i j) :
    Function.Injective (tiledInclusionAlgHom hle) := fun _ _ hxy =>
  GmaElem.entry_ext fun i j => Subtype.ext (congrArg (fun z => (z.entry i j).1) hxy)

/-- Exact pairing ideal formula `(tiledGma T).pairIdeal i j = T.tile i j * T.tile j i` for a
structural tiled GMA (Bellaiche--Chenevier, Section 1.5.1). -/
@[scoped simp]
theorem tiledGma_pairIdeal (T : TiledIdealAlgebra R r) (i j : Fin r) :
    (tiledGma T).pairIdeal i j = T.tile i j * T.tile j i := by
  apply le_antisymm
  · rw [pairIdeal_eq, Ideal.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact Ideal.mul_mem_mul a.2 b.2
  · exact Ideal.mul_le.mpr fun a ha b hb => (tiledGma T).mul_mem_pairIdeal i j ⟨a, ha⟩ ⟨b, hb⟩

/-- Diagonal pairing ideal of any tiled GMA equals `⊤`. -/
@[scoped simp]
theorem tiledGma_pairIdeal_self (T : TiledIdealAlgebra R r) (i : Fin r) :
    (tiledGma T).pairIdeal i i = ⊤ := by
  rw [tiledGma_pairIdeal, T.tile_diag i, Ideal.top_mul]

/-- Partial reducibility ideal formula for a structural tiled GMA $E(\mathcal{A})$ along a block
partition $P : \mathrm{Fin}\,r \to S$. -/
theorem tiledGma_reducibilityIdeal (T : TiledIdealAlgebra R r) {S : Type*} (P : Fin r → S) :
    (tiledGma T).reducibilityIdeal P =
      ⨆ (i : Fin r) (j : Fin r) (_ : P i ≠ P j), (T.tile i j * T.tile j i) := by
  rw [reducibilityIdeal_eq]
  simp_rw [tiledGma_pairIdeal]

/-- Total reducibility ideal formula
$I_{\mathrm{red}}(E(\mathcal{A})) = \sum_{i \ne j} A_{ij} A_{ji}$ for a structural tiled GMA
(Bellaiche--Chenevier, Definition 1.5.1). -/
theorem tiledGma_totalReducibilityIdeal (T : TiledIdealAlgebra R r) :
    (tiledGma T).totalReducibilityIdeal =
      ⨆ (i : Fin r) (j : Fin r) (_ : i ≠ j), (T.tile i j * T.tile j i) := by
  rw [totalReducibilityIdeal_eq, tiledGma_reducibilityIdeal]
  rfl

/-- Monotonicity of total reducibility ideals under entrywise inclusion of tiled ideal algebras. -/
theorem tiledGma_totalReducibilityIdeal_mono {T₁ T₂ : TiledIdealAlgebra R r}
    (hle : ∀ i j : Fin r, T₁.tile i j ≤ T₂.tile i j) :
    (tiledGma T₁).totalReducibilityIdeal ≤ (tiledGma T₂).totalReducibilityIdeal := by
  rw [tiledGma_totalReducibilityIdeal, tiledGma_totalReducibilityIdeal]
  refine iSup_le fun i => iSup_le fun j => iSup_le fun hne => ?_
  refine le_iSup_of_le i ?_
  refine le_iSup_of_le j ?_
  exact le_iSup_of_le hne (Ideal.mul_mono (hle i j) (hle j i))

/-- Faithfulness of `gmaPseudorep (tiledGma T)` whenever every corner ideal `T.tile j i` contains
a right-regular element of `R` (Bellaiche--Chenevier, Example 1.3.4 and Proposition 1.3.5). -/
theorem tiledGma_kerSubmodule_eq_bot_of_regular (T : TiledIdealAlgebra R r)
    (hreg : ∀ i j : Fin r, ∃ c ∈ T.tile j i, ∀ x : R, x * c = 0 → x = 0) :
    (gmaPseudorep (tiledGma T)).kerSubmodule = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext i j
  obtain ⟨c, hc, hcz⟩ := hreg i j
  exact hcz (x.entry i j).1 ((mem_gmaPseudorep_kerSubmodule_iff (tiledGma T) x).mp hx i j ⟨c, hc⟩)

/-- Arbitrary-rank depth-graded Iwahori tiled ideal algebra with corner `(i, j)` equal to
`I ^ (i.1 - j.1)` (equal to `⊤` on and above the diagonal, and `I^{i - j}` below the diagonal). -/
@[expose]
def depthTiledAlgebra (I : Ideal R) (r : ℕ) : TiledIdealAlgebra R r where
  tile i j := I ^ (i.1 - j.1)
  tile_diag i := by
    rw [Nat.sub_self, pow_zero, Ideal.one_eq_top]
  tile_mul_le i j k := by
    rw [← pow_add]
    have hsub : i.1 - k.1 ≤ (i.1 - j.1) + (j.1 - k.1) := by omega
    exact Ideal.pow_le_pow_right hsub

/-- For `2 ≤ r`, the depth-graded Iwahori tiled GMA `depthTiledAlgebra I r` has total reducibility
ideal equal to `I`. -/
theorem depthTiledAlgebra_totalReducibilityIdeal (I : Ideal R) {r : ℕ} (hr : 2 ≤ r) :
    (tiledGma (depthTiledAlgebra I r)).totalReducibilityIdeal = I := by
  rw [tiledGma_totalReducibilityIdeal]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => iSup_le fun hne => ?_
    change I ^ (i.1 - j.1) * I ^ (j.1 - i.1) ≤ I
    rw [← pow_add]
    have hge : 1 ≤ (i.1 - j.1) + (j.1 - i.1) := by
      have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
      omega
    have hpow : I ^ ((i.1 - j.1) + (j.1 - i.1)) ≤ I ^ 1 := Ideal.pow_le_pow_right hge
    simpa only [pow_one] using hpow
  · let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    have hne : i1 ≠ i0 := fun h => by
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    have h1 : I ≤ (depthTiledAlgebra I r).tile i1 i0 * (depthTiledAlgebra I r).tile i0 i1 := by
      change I ≤ I ^ ((1 : ℕ) - 0) * I ^ ((0 : ℕ) - 1)
      rw [Nat.sub_zero, pow_one, Nat.zero_sub, pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    refine h1.trans ?_
    refine le_iSup_of_le i1 ?_
    refine le_iSup_of_le i0 ?_
    exact le_iSup_of_le hne le_rfl

end TiledIdealAlgebras

section WitnessesAndSharpness

/-- Full tiled ideal algebra with `tile i j = ⊤` for all `i, j`, recovering $M_r(R)$. -/
@[expose]
def fullTiledAlgebra (R : Type*) [CommRing R] (r : ℕ) : TiledIdealAlgebra R r where
  tile _ _ := ⊤
  tile_diag _ := rfl
  tile_mul_le _ _ _ := le_top

/-- Canonical $R$-algebra isomorphism `GmaElem (tiledGma (fullTiledAlgebra R r)) ≃ₐ[R] M_r(R)`. -/
@[expose]
def fullTiledGmaAlgEquiv (R : Type*) [CommRing R] (r : ℕ) :
    GmaElem (tiledGma (fullTiledAlgebra R r)) ≃ₐ[R] Matrix (Fin r) (Fin r) R where
  toFun := tiledToMatrixAlgHom (fullTiledAlgebra R r)
  invFun A := ⟨fun i j => ⟨A i j, Submodule.mem_top⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := (tiledToMatrixAlgHom (fullTiledAlgebra R r)).map_mul'
  map_add' := (tiledToMatrixAlgHom (fullTiledAlgebra R r)).map_add'
  commutes' := (tiledToMatrixAlgHom (fullTiledAlgebra R r)).commutes'

/-- For $r = 2$, ANY off-diagonal ideals $I_{01}, I_{10} \le R$ automatically form a valid
`TiledIdealAlgebra R 2` once the diagonal corners equal $\top = R$
(Bellaiche--Chenevier, Example 1.3.4). -/
@[expose]
def mkTiledIdealAlgebra2 {R : Type*} [CommRing R] (I₀₁ I₁₀ : Ideal R) :
    TiledIdealAlgebra R 2 where
  tile i j :=
    match i.1, j.1 with
    | 0, 1 => I₀₁
    | 1, 0 => I₁₀
    | _, _ => ⊤
  tile_diag i := by
    fin_cases i
    · rfl
    · rfl
  tile_mul_le i j k := by
    fin_cases i
    · fin_cases k
      · exact le_top
      · fin_cases j
        · exact le_of_eq (Ideal.top_mul I₀₁)
        · exact le_of_eq (Ideal.mul_top I₀₁)
    · fin_cases k
      · fin_cases j
        · exact le_of_eq (Ideal.mul_top I₁₀)
        · exact le_of_eq (Ideal.top_mul I₁₀)
      · exact le_top

/-- Total reducibility ideal of `mkTiledIdealAlgebra2 I₀₁ I₁₀` equals `I₀₁ * I₁₀`. -/
@[scoped simp]
theorem mkTiledIdealAlgebra2_totalReducibilityIdeal {R : Type*} [CommRing R]
    (I₀₁ I₁₀ : Ideal R) :
    (tiledGma (mkTiledIdealAlgebra2 I₀₁ I₁₀)).totalReducibilityIdeal = I₀₁ * I₁₀ := by
  rw [tiledGma_totalReducibilityIdeal]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => iSup_le fun hne => ?_
    fin_cases i
    · fin_cases j
      · exact False.elim (hne rfl)
      · exact le_rfl
    · fin_cases j
      · change I₁₀ * I₀₁ ≤ I₀₁ * I₁₀
        exact le_of_eq (mul_comm I₁₀ I₀₁)
      · exact False.elim (hne rfl)
  · have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
    refine le_iSup_of_le (0 : Fin 2) ?_
    refine le_iSup_of_le (1 : Fin 2) ?_
    refine le_iSup_of_le h01 ?_
    exact le_rfl

/-- Iwahori $2 \times 2$ tiled ideal algebra $\begin{pmatrix} R & R \\ I & R \end{pmatrix}$ of
level $I \le R$ modeling Hecke congruence $\Gamma_0(I)$ algebras. -/
@[expose]
def iwahoriTiledAlgebra {R : Type*} [CommRing R] (I : Ideal R) : TiledIdealAlgebra R 2 :=
  mkTiledIdealAlgebra2 ⊤ I

/-- Total reducibility ideal of the Iwahori GMA $\begin{pmatrix} R & R \\ I & R \end{pmatrix}$
is the level ideal $I$. -/
@[scoped simp]
theorem iwahoriTiledAlgebra_totalReducibilityIdeal {R : Type*} [CommRing R] (I : Ideal R) :
    (tiledGma (iwahoriTiledAlgebra I)).totalReducibilityIdeal = I := by
  rw [iwahoriTiledAlgebra, mkTiledIdealAlgebra2_totalReducibilityIdeal, Ideal.top_mul]

/-- Concrete arithmetic non-vacuity witness: for every integer $p \ge 2$ and level $n \ge 1$, the
$\Gamma_0(p^n)$ Iwahori GMA over $\mathbb{Z}$ simultaneously has total reducibility ideal
$(p^n)$, strictly nontrivial proper reducibility ideal $\bot < (p^n) < \top$, and faithful central
trace $\ker \mathcal{T} = \bot$. -/
private theorem gamma0Int_iwahori_nonvacuous {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    let I : Ideal ℤ := Ideal.span {((p : ℤ) ^ n)}
    (tiledGma (iwahoriTiledAlgebra I)).totalReducibilityIdeal = I ∧
      ⊥ < (tiledGma (iwahoriTiledAlgebra I)).totalReducibilityIdeal ∧
      (tiledGma (iwahoriTiledAlgebra I)).totalReducibilityIdeal < ⊤ ∧
      (gmaPseudorep (tiledGma (iwahoriTiledAlgebra I))).kerSubmodule = ⊥ := by
  intro I
  have _hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hpow_ge_two : (2 : ℤ) ≤ (p : ℤ) ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ']
    have hpos : (1 : ℤ) ≤ (p : ℤ) ^ m := one_le_pow₀ (by omega : (1 : ℤ) ≤ (p : ℤ))
    nlinarith
  have hpn_ne_zero : ((p : ℤ) ^ n) ≠ 0 := by omega
  refine ⟨iwahoriTiledAlgebra_totalReducibilityIdeal I, ?_, ?_, ?_⟩
  · rw [iwahoriTiledAlgebra_totalReducibilityIdeal, bot_lt_iff_ne_bot]
    intro hbot
    have hmem : ((p : ℤ) ^ n) ∈ I := Ideal.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact hpn_ne_zero hmem
  · rw [iwahoriTiledAlgebra_totalReducibilityIdeal, lt_top_iff_ne_top]
    intro htop
    have h1 : (1 : ℤ) ∈ I := htop.symm ▸ Submodule.mem_top
    rcases Ideal.mem_span_singleton.mp h1 with ⟨k, hk⟩
    have hle : (p : ℤ) ^ n ≤ 1 := Int.le_of_dvd zero_lt_one ⟨k, hk⟩
    omega
  · refine tiledGma_kerSubmodule_eq_bot_of_regular (iwahoriTiledAlgebra I) fun i j => ?_
    fin_cases j
    · refine ⟨1, ?_, fun x hx => by simpa only [mul_one] using hx⟩
      fin_cases i
      · exact Submodule.mem_top
      · exact Submodule.mem_top
    · fin_cases i
      · exact ⟨(p : ℤ) ^ n, Ideal.subset_span rfl,
          fun x hxc => (mul_eq_zero.mp hxc).resolve_right hpn_ne_zero⟩
      · exact ⟨1, Submodule.mem_top, fun x hx => by simpa only [mul_one] using hx⟩

/-- Two-step $3 \times 3$ parabolic tiled ideal algebra
$\begin{pmatrix} R & R & R \\ I & R & R \\ J & J & R \end{pmatrix}$ for ideals $J \le I \le R$. -/
@[expose]
def parabolicTiledAlgebra3 {R : Type*} [CommRing R] {I J : Ideal R} (hJI : J ≤ I) :
    TiledIdealAlgebra R 3 where
  tile i j :=
    match i.1, j.1 with
    | 1, 0 => I
    | 2, 0 => J
    | 2, 1 => J
    | _, _ => ⊤
  tile_diag i := by
    fin_cases i
    · rfl
    · rfl
    · rfl
  tile_mul_le i j k := by
    fin_cases i
    · exact le_top
    · fin_cases k
      · fin_cases j
        · exact le_of_eq (Ideal.mul_top I)
        · exact le_of_eq (Ideal.top_mul I)
        · exact (le_of_eq (Ideal.top_mul J)).trans hJI
      · exact le_top
      · exact le_top
    · fin_cases k
      · fin_cases j
        · exact Ideal.mul_le_left
        · exact Ideal.mul_le_left
        · exact le_of_eq (Ideal.top_mul J)
      · fin_cases j
        · exact Ideal.mul_le_left
        · exact Ideal.mul_le_left
        · exact le_of_eq (Ideal.top_mul J)
      · exact le_top

/-- The $(2, 1)$ Klingen parabolic block partition on `Fin 3` grouping `{0, 1}` against `{2}`. -/
@[expose]
def parabolicPartition21 : Fin 3 → Bool :=
  fun i => decide (i.1 = 2)

/-- Partial reducibility ideal of `parabolicTiledAlgebra3 hJI` along `parabolicPartition21` equals
the deeper corner ideal `J`. -/
@[scoped simp]
theorem parabolicTiledAlgebra3_reducibilityIdeal_21 {R : Type*} [CommRing R] {I J : Ideal R}
    (hJI : J ≤ I) :
    (tiledGma (parabolicTiledAlgebra3 hJI)).reducibilityIdeal parabolicPartition21 = J := by
  rw [tiledGma_reducibilityIdeal]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => iSup_le fun hP => ?_
    fin_cases i
    · fin_cases j
      · exact False.elim (hP rfl)
      · exact False.elim (hP rfl)
      · exact le_of_eq (Ideal.top_mul J)
    · fin_cases j
      · exact False.elim (hP rfl)
      · exact False.elim (hP rfl)
      · exact le_of_eq (Ideal.top_mul J)
    · fin_cases j
      · exact le_of_eq (Ideal.mul_top J)
      · exact le_of_eq (Ideal.mul_top J)
      · exact False.elim (hP rfl)
  · have hP20 : parabolicPartition21 2 ≠ parabolicPartition21 0 := Bool.false_ne_true.symm
    have hJ : J ≤ (parabolicTiledAlgebra3 hJI).tile 2 0 *
        (parabolicTiledAlgebra3 hJI).tile 0 2 := le_of_eq (Ideal.mul_top J).symm
    refine hJ.trans ?_
    refine le_iSup_of_le (2 : Fin 3) ?_
    refine le_iSup_of_le (0 : Fin 3) ?_
    exact le_iSup_of_le hP20 le_rfl

/-- Total reducibility ideal of `parabolicTiledAlgebra3 hJI` equals the upper corner ideal `I`. -/
@[scoped simp]
theorem parabolicTiledAlgebra3_totalReducibilityIdeal {R : Type*} [CommRing R] {I J : Ideal R}
    (hJI : J ≤ I) :
    (tiledGma (parabolicTiledAlgebra3 hJI)).totalReducibilityIdeal = I := by
  rw [tiledGma_totalReducibilityIdeal]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => iSup_le fun hne => ?_
    fin_cases i
    · fin_cases j
      · exact False.elim (hne rfl)
      · exact le_of_eq (Ideal.top_mul I)
      · exact (le_of_eq (Ideal.top_mul J)).trans hJI
    · fin_cases j
      · exact le_of_eq (Ideal.mul_top I)
      · exact False.elim (hne rfl)
      · exact (le_of_eq (Ideal.top_mul J)).trans hJI
    · fin_cases j
      · exact (le_of_eq (Ideal.mul_top J)).trans hJI
      · exact (le_of_eq (Ideal.mul_top J)).trans hJI
      · exact False.elim (hne rfl)
  · have h10 : (1 : Fin 3) ≠ 0 := one_ne_zero
    have hI : I ≤ (parabolicTiledAlgebra3 hJI).tile 1 0 *
        (parabolicTiledAlgebra3 hJI).tile 0 1 := le_of_eq (Ideal.mul_top I).symm
    refine hI.trans ?_
    refine le_iSup_of_le (1 : Fin 3) ?_
    refine le_iSup_of_le (0 : Fin 3) ?_
    exact le_iSup_of_le h10 le_rfl

/-- Concrete $3 \times 3$ arithmetic witness over $\mathbb{Z}$: for every integer $p \ge 2$, the
two-step parabolic GMA with $I = (p)$ and $J = (p^2)$ exhibits the strict filtration
$\bot < I_{\mathcal{P}_{2,1}} < I_{\mathrm{red}} < \top$ between partial and total reducibility
ideals (Bellaiche--Chenevier, Section 1.5.1). -/
theorem parabolic3Int_strict_reducibility_lt {p : ℕ} (hp : 2 ≤ p) :
    let I : Ideal ℤ := Ideal.span {(p : ℤ)}
    let J : Ideal ℤ := Ideal.span {((p : ℤ) ^ 2)}
    have hJI : J ≤ I := Ideal.span_singleton_le_span_singleton.mpr ⟨(p : ℤ), sq (p : ℤ)⟩
    ⊥ < (tiledGma (parabolicTiledAlgebra3 hJI)).reducibilityIdeal parabolicPartition21 ∧
      (tiledGma (parabolicTiledAlgebra3 hJI)).reducibilityIdeal parabolicPartition21 <
        (tiledGma (parabolicTiledAlgebra3 hJI)).totalReducibilityIdeal ∧
      (tiledGma (parabolicTiledAlgebra3 hJI)).totalReducibilityIdeal < ⊤ := by
  intro I J hJI
  have _hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  rw [parabolicTiledAlgebra3_reducibilityIdeal_21 hJI,
    parabolicTiledAlgebra3_totalReducibilityIdeal]
  refine ⟨?_, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    have hmem : ((p : ℤ) ^ 2) ∈ J := Ideal.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    nlinarith
  · rw [lt_iff_le_and_ne]
    refine ⟨hJI, fun heq => ?_⟩
    have hp_in_J : (p : ℤ) ∈ J := heq ▸ Ideal.subset_span rfl
    rcases Ideal.mem_span_singleton.mp hp_in_J with ⟨k, hk⟩
    have hle : (p : ℤ) ^ 2 ≤ (p : ℤ) := Int.le_of_dvd (by omega) ⟨k, hk⟩
    nlinarith
  · rw [lt_top_iff_ne_top]
    intro htop
    have h1 : (1 : ℤ) ∈ I := htop.symm ▸ Submodule.mem_top
    rcases Ideal.mem_span_singleton.mp h1 with ⟨k, hk⟩
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨k, hk⟩
    omega

/-- Upper-triangular parabolic tiled ideal algebra over `R`, with `⊤` on and above the diagonal
and `⊥` strictly below the diagonal. -/
@[expose]
def upperTriangularTiledAlgebra (R : Type*) [CommRing R] (r : ℕ) : TiledIdealAlgebra R r where
  tile i j := if i.1 ≤ j.1 then ⊤ else ⊥
  tile_diag i := by
    simp only [le_refl, ↓reduceIte]
  tile_mul_le i j k := by
    by_cases hik : i.1 ≤ k.1
    · simp only [hik, ↓reduceIte, le_top]
    · simp only [hik, ↓reduceIte]
      by_cases hij : i.1 ≤ j.1
      · have hjk : ¬(j.1 ≤ k.1) := by omega
        simp only [hij, hjk, ↓reduceIte, Ideal.mul_bot, le_refl]
      · simp only [hij, ↓reduceIte, Ideal.bot_mul, le_refl]

/-- Total reducibility ideal of `upperTriangularTiledAlgebra R r` vanishes identically. -/
@[scoped simp]
theorem upperTriangularTiledAlgebra_totalReducibilityIdeal (R : Type*) [CommRing R] (r : ℕ) :
    (tiledGma (upperTriangularTiledAlgebra R r)).totalReducibilityIdeal = ⊥ := by
  rw [tiledGma_totalReducibilityIdeal, eq_bot_iff]
  refine iSup_le fun i => iSup_le fun j => iSup_le fun hne => ?_
  dsimp only [upperTriangularTiledAlgebra]
  have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
  by_cases hij : i.1 ≤ j.1
  · have hji : ¬(j.1 ≤ i.1) := by omega
    simp only [hij, hji, ↓reduceIte, Ideal.mul_bot, le_refl]
  · simp only [hij, ↓reduceIte, Ideal.bot_mul, le_refl]

/-- Sharpness counterexample to trace faithfulness: over any nontrivial commutative ring `R`, the
upper-triangular parabolic GMA `upperTriangularTiledAlgebra R 2` has a nonzero trace kernel
`(gmaPseudorep ...).kerSubmodule ≠ ⊥` spanned by its nilpotent `(0, 1)` corner
(showing necessity of the faithfulness hypothesis in Bellaiche--Chenevier Proposition 1.3.5). -/
theorem upperTriangularTiledAlgebra_kerSubmodule_ne_bot (R : Type*) [CommRing R] [Nontrivial R] :
    (gmaPseudorep (tiledGma (upperTriangularTiledAlgebra R 2))).kerSubmodule ≠ ⊥ := by
  let E := tiledGma (upperTriangularTiledAlgebra R 2)
  have h01_le : (0 : Fin 2).1 ≤ (1 : Fin 2).1 := by omega
  let m01 : (upperTriangularTiledAlgebra R 2).tile 0 1 :=
    ⟨1, by
      dsimp only [upperTriangularTiledAlgebra]
      simp only [h01_le, ↓reduceIte, Submodule.mem_top]⟩
  let u : GmaElem E := cornerEmbed E 0 1 m01
  intro hbot
  have hu_mem : u ∈ (gmaPseudorep E).kerSubmodule := by
    rw [mem_gmaPseudorep_kerSubmodule_iff]
    intro i j m
    by_cases h : i = 0 ∧ j = 1
    · rcases h with ⟨rfl, rfl⟩
      have hm0 : m.1 = 0 := by
        have hm := m.2
        dsimp only [upperTriangularTiledAlgebra] at hm
        have h10 : ¬((1 : Fin 2).1 ≤ (0 : Fin 2).1) := by omega
        simp only [h10, ↓reduceIte, Submodule.mem_bot] at hm
        exact hm
      change (u.entry 0 1).1 * m.1 = 0
      rw [hm0, mul_zero]
    · rw [cornerEmbed_entry_of_ne E 0 1 i j m01 h, map_zero, LinearMap.zero_apply, map_zero]
  rw [hbot, Submodule.mem_bot] at hu_mem
  have hent := congrArg (fun z : GmaElem E => (z.entry 0 1).1) hu_mem
  dsimp only [u] at hent
  rw [cornerEmbed_entry_same] at hent
  exact one_ne_zero hent

/-- Sharpness counterexample for $r = 3$: unlike the $r = 2$ case (`mkTiledIdealAlgebra2`), there
exists a $3 \times 3$ ideal array over $\mathbb{Z}$ satisfying $A_{ii} = \top$ and pairwise
products $A_{ij} A_{ji} \le A_{ii}$ for all $i, j$, yet violating three-index submultiplicativity
$A_{01} A_{12} \le A_{02}$ and failing closure under matrix multiplication. -/
theorem exists_three_block_ideal_violating_submult :
    ∃ A : Fin 3 → Fin 3 → Ideal ℤ,
      (∀ i : Fin 3, A i i = ⊤) ∧
      (∀ i j : Fin 3, A i j * A j i ≤ A i i) ∧
      ¬(∀ i j k : Fin 3, A i j * A j k ≤ A i k) ∧
      ∃ X Y : Matrix (Fin 3) (Fin 3) ℤ,
        (∀ i j : Fin 3, X i j ∈ A i j) ∧
        (∀ i j : Fin 3, Y i j ∈ A i j) ∧
        (X * Y) 0 2 ∉ A 0 2 := by
  let A : Fin 3 → Fin 3 → Ideal ℤ := fun i j =>
    match i.1, j.1 with
    | 0, 2 => Ideal.span {(2 : ℤ)}
    | 1, 0 => ⊥
    | 2, 0 => ⊥
    | 2, 1 => ⊥
    | _, _ => ⊤
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
  · intro i j
    fin_cases i
    · exact le_top
    · exact le_top
    · exact le_top
  · intro hsub
    have h012 : (⊤ : Ideal ℤ) * ⊤ ≤ Ideal.span {(2 : ℤ)} := hsub 0 1 2
    rw [Ideal.top_mul] at h012
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := h012 Submodule.mem_top
    rcases Ideal.mem_span_singleton.mp h1 with ⟨k, hk⟩
    have _hle : (2 : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨k, hk⟩
    omega
  · let X : Matrix (Fin 3) (Fin 3) ℤ := Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℤ)
    let Y : Matrix (Fin 3) (Fin 3) ℤ := Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℤ)
    refine ⟨X, Y, ?_, ?_, ?_⟩
    · intro i j
      by_cases hij : (0 : Fin 3) = i ∧ (1 : Fin 3) = j
      · rcases hij with ⟨rfl, rfl⟩
        exact Submodule.mem_top
      · dsimp only [X]
        rw [Matrix.single_apply_of_ne (0 : Fin 3) (1 : Fin 3) (1 : ℤ) i j hij]
        exact zero_mem (A i j)
    · intro i j
      by_cases hij : (1 : Fin 3) = i ∧ (2 : Fin 3) = j
      · rcases hij with ⟨rfl, rfl⟩
        exact Submodule.mem_top
      · dsimp only [Y]
        rw [Matrix.single_apply_of_ne (1 : Fin 3) (2 : Fin 3) (1 : ℤ) i j hij]
        exact zero_mem (A i j)
    · have hmul : (X * Y) 0 2 = 1 := by
        dsimp only [X, Y]
        rw [Matrix.mul_apply, Finset.sum_eq_single (1 : Fin 3)]
        · rw [Matrix.single_apply_same, Matrix.single_apply_same, mul_one]
        · intro k _ hk1
          have hne : ¬((0 : Fin 3) = 0 ∧ (1 : Fin 3) = k) := fun h => hk1 h.2.symm
          rw [Matrix.single_apply_of_ne (0 : Fin 3) (1 : Fin 3) (1 : ℤ) 0 k hne, zero_mul]
        · intro h1
          exact False.elim (h1 (Finset.mem_univ 1))
      rw [hmul]
      change (1 : ℤ) ∉ Ideal.span {(2 : ℤ)}
      rw [Ideal.mem_span_singleton]
      rintro ⟨k, hk⟩
      have _hle : (2 : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨k, hk⟩
      omega

end WitnessesAndSharpness

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
