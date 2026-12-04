/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelIgusaBase
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symplectic Congruence Indices and Igusa Polynomial Dimension Envelopes

Builds on `SiegelIgusaBase` to establish the exact finite-field symplectic group order
$|\mathrm{Sp}_4(\mathbb{F}_q)| = q^4 (q^2 - 1)(q^4 - 1)$, the Hensel lifting kernel cardinality
$p^{10} = |\mathfrak{sp}_4(\mathbb{Z}/p\mathbb{Z})|$ for reduction mod $p^k$, Chinese Remainder
Theorem multiplicativity, the universal bound $|\mathrm{Sp}_4(\mathbb{Z}/N\mathbb{Z})| \le N^{10}$,
the congruence subgroup index bound $[\mathrm{Sp}_4(\mathbb{Z}) : \Gamma_0(N)] \le N^{10}$, and the
resulting polynomial dimension envelope $C_{\mathrm{igusa}} N^{10} (2m + 3)^4$ for genus-$2$
vector-valued Siegel modular forms of regular weight $(2m + 2, 3)$.

## Main definitions

* `igusaRingSp4MapHom`, `igusaRingSp4ModPowHom`, `igusaRingSp4RedHom`: ring-homomorphism
  functoriality and modular reductions on $\mathrm{Sp}_4$.
* `igusaRingPrincipalCongruence`, `igusaRingSiegelGamma0`: principal congruence subgroup
  $\Gamma_2(N)$ and Siegel congruence subgroup $\Gamma_0(N)$ in $\mathrm{Sp}_4(\mathbb{Z})$.
* `igusaRingSymRepDim`, `igusaRingVecWeightEnvelope`: binary symmetric representation dimension
  $2m = \dim \mathrm{Sym}^{2m - 1}(\mathbb{C}^2)$ and Igusa polynomial dimension envelope at
  regular vector weight $(2m + 2, 3)$.

## Main results

* `igusaRing_card_sp4_field`, `igusaRing_card_sp4_zmod_prime`, `igusaRing_card_sp4_zmod_prime_le`:
  exact order $|\mathrm{Sp}_4(\mathbb{F}_q)| = q^4 (q^2 - 1)(q^4 - 1)$ over any finite field
  (including characteristic $2$).
* `igusaRing_card_sp4_ker_succ`, `igusaRing_card_sp4_zmod_prime_pow_le`,
  `igusaRing_card_sp4_zmod_mul`, `igusaRing_card_sp4_zmod_le`: Hensel kernel cardinality $p^{10}$,
  CRT multiplicativity, and global bound $|\mathrm{Sp}_4(\mathbb{Z}/N\mathbb{Z})| \le N^{10}$.
* `igusaRing_index_principalCongruence_le`, `igusaRing_index_le_of_principalCongruence_le`,
  `igusaRing_index_siegelGamma0_le`: congruence index bound
  $[\mathrm{Sp}_4(\mathbb{Z}) : \Gamma_0(N)] \le N^{10}$.
* `igusaRing_vecWeightEnvelope_le`, `igusaRing_finrank_le_envelope`,
  `igusaRing_ground_realizations`: universal polynomial dimension envelope
  $\dim_K V \le C_{\mathrm{igusa}} N^{10} (2m + 3)^4$ and concrete ground realizations
  ($|\mathrm{Sp}_4(\mathbb{F}_2)| = 720$, $|\mathrm{Sp}_4(\mathbb{F}_3)| = 51840$).

## References

* J.-i. Igusa, *On Siegel modular forms of genus two*, Amer. J. Math. **84** (1962), 175–200.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, Berlin
  (1983).
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, Berlin (1987).
-/

public section

open Finset Matrix
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Exact Order of $\mathrm{Sp}_4(\mathbb{F}_q)$ and Hensel/CRT Bounds -/

section SymplecticFiniteOrder

private abbrev Sp4Idx : Type := Fin 2 ⊕ Fin 2

/-- Standard symplectic pairing $\omega(u, v) = -u^{\mathsf{T}} J_2 v$ on $R^4$, normalized so
that $\omega(e_i, f_i) = 1$ with respect to Mathlib's $J_2 = \begin{pmatrix} 0 & -I \\ I & 0
\end{pmatrix}$. -/
private def sp4Pair {R : Type*} [CommRing R] (u v : Sp4Idx → R) : R :=
  -dotProduct u ((Matrix.J (Fin 2) R).mulVec v)

private theorem sp4Pair_expand {R : Type*} [CommRing R] (u v : Sp4Idx → R) :
    sp4Pair u v =
      u (Sum.inl 0) * v (Sum.inr 0) + u (Sum.inl 1) * v (Sum.inr 1) -
        u (Sum.inr 0) * v (Sum.inl 0) - u (Sum.inr 1) * v (Sum.inl 1) := by
  unfold sp4Pair
  simp only [dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
    Fin.isValue, zero_mul, add_zero, zero_add, one_mul, neg_mul,
    show (0 : Fin 2) ≠ 1 from by decide, show (1 : Fin 2) ≠ 0 from by decide, ↓reduceIte]
  ring

private theorem sp4Pair_self {R : Type*} [CommRing R] (u : Sp4Idx → R) :
    sp4Pair u u = 0 := by
  rw [sp4Pair_expand]; ring

private theorem sp4Pair_skew {R : Type*} [CommRing R] (u v : Sp4Idx → R) :
    sp4Pair u v = -sp4Pair v u := by
  rw [sp4Pair_expand, sp4Pair_expand]; ring

private theorem sp4Pair_add_right {R : Type*} [CommRing R] (u v₁ v₂ : Sp4Idx → R) :
    sp4Pair u (v₁ + v₂) = sp4Pair u v₁ + sp4Pair u v₂ := by
  simp only [sp4Pair_expand, Pi.add_apply]; ring

private theorem sp4Pair_sub_right {R : Type*} [CommRing R] (u v₁ v₂ : Sp4Idx → R) :
    sp4Pair u (v₁ - v₂) = sp4Pair u v₁ - sp4Pair u v₂ := by
  simp only [sp4Pair_expand, Pi.sub_apply]; ring

private theorem sp4Pair_smul_right {R : Type*} [CommRing R] (c : R) (u v : Sp4Idx → R) :
    sp4Pair u (c • v) = c * sp4Pair u v := by
  simp only [sp4Pair_expand, Pi.smul_apply, smul_eq_mul]; ring

private theorem sp4Pair_exists_one {F : Type*} [Field F] {u : Sp4Idx → F} (hu : u ≠ 0) :
    ∃ w : Sp4Idx → F, sp4Pair u w = 1 := by
  have hex : ∃ i : Sp4Idx, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  rcases hex with ⟨i, hi⟩
  rcases i with i | i <;> fin_cases i
  · have h0 : u (Sum.inl 0) ≠ 0 := hi
    refine ⟨fun j ↦ if j = Sum.inr 0 then (u (Sum.inl 0))⁻¹ else 0, ?_⟩
    rw [sp4Pair_expand]; simp [h0]
  · have h1 : u (Sum.inl 1) ≠ 0 := hi
    refine ⟨fun j ↦ if j = Sum.inr 1 then (u (Sum.inl 1))⁻¹ else 0, ?_⟩
    rw [sp4Pair_expand]; simp [h1]
  · have h2 : u (Sum.inr 0) ≠ 0 := hi
    refine ⟨fun j ↦ if j = Sum.inl 0 then -(u (Sum.inr 0))⁻¹ else 0, ?_⟩
    rw [sp4Pair_expand]; simp [h2]
  · have h3 : u (Sum.inr 1) ≠ 0 := hi
    refine ⟨fun j ↦ if j = Sum.inl 1 then -(u (Sum.inr 1))⁻¹ else 0, ?_⟩
    rw [sp4Pair_expand]; simp [h3]

private theorem card_fiber_of_surjective {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (L : (Sp4Idx → F) →ₗ[F] (Fin k → F)) (hsurj : Function.Surjective L)
    (b : Fin k → F) :
    Fintype.card {v : Sp4Idx → F // L v = b} = Fintype.card F ^ (4 - k) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hsurj b
  let e : {v : Sp4Idx → F // L v = b} ≃ LinearMap.ker L :=
    { toFun := fun v ↦ ⟨v.1 - v₀, by rw [LinearMap.mem_ker, map_sub, v.2, hv₀, sub_self]⟩
      invFun := fun w ↦ ⟨w.1 + v₀, by
        rw [map_add, LinearMap.mem_ker.mp w.2, zero_add, hv₀]⟩
      left_inv := fun v ↦ Subtype.ext (sub_add_cancel v.1 v₀)
      right_inv := fun w ↦ Subtype.ext (add_sub_cancel_right w.1 v₀) }
  rw [Fintype.card_congr e]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at hrk
  have hcard_idx : Fintype.card Sp4Idx = 4 := by decide
  rw [hcard_idx] at hrk
  have hker_dim : Module.finrank F (LinearMap.ker L) = 4 - k := by omega
  have hker_card : Fintype.card (LinearMap.ker L) =
      Fintype.card F ^ Module.finrank F (LinearMap.ker L) := by
    let bker := Module.finBasis F (LinearMap.ker L)
    rw [Fintype.card_congr bker.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
  rw [hker_card, hker_dim]

private theorem mem_symplecticGroup_iff_cols {R : Type*} [CommRing R]
    (A : Matrix Sp4Idx Sp4Idx R) :
    A ∈ symplecticGroup (Fin 2) R ↔
      sp4Pair (fun r ↦ A r (Sum.inl 0)) (fun r ↦ A r (Sum.inr 0)) = 1 ∧
      sp4Pair (fun r ↦ A r (Sum.inl 0)) (fun r ↦ A r (Sum.inl 1)) = 0 ∧
      sp4Pair (fun r ↦ A r (Sum.inr 0)) (fun r ↦ A r (Sum.inl 1)) = 0 ∧
      sp4Pair (fun r ↦ A r (Sum.inl 0)) (fun r ↦ A r (Sum.inr 1)) = 0 ∧
      sp4Pair (fun r ↦ A r (Sum.inr 0)) (fun r ↦ A r (Sum.inr 1)) = 0 ∧
      sp4Pair (fun r ↦ A r (Sum.inl 1)) (fun r ↦ A r (Sum.inr 1)) = 1 := by
  rw [SymplecticGroup.mem_iff']
  have hentry : ∀ i j : Sp4Idx,
      (Aᵀ * Matrix.J (Fin 2) R * A) i j =
        -sp4Pair (fun r ↦ A r i) (fun r ↦ A r j) := by
    intro i j
    unfold sp4Pair
    rw [neg_neg, Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  constructor
  · intro h
    have h' : ∀ i j, -sp4Pair (fun r ↦ A r i) (fun r ↦ A r j) = Matrix.J (Fin 2) R i j := by
      intro i j
      rw [← hentry i j, h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Matrix.J] using h' (Sum.inl 0) (Sum.inr 0)
    · simpa [Matrix.J] using h' (Sum.inl 0) (Sum.inl 1)
    · simpa [Matrix.J] using h' (Sum.inr 0) (Sum.inl 1)
    · simpa [Matrix.J] using h' (Sum.inl 0) (Sum.inr 1)
    · simpa [Matrix.J] using h' (Sum.inr 0) (Sum.inr 1)
    · simpa [Matrix.J] using h' (Sum.inl 1) (Sum.inr 1)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    ext i j
    rw [hentry i j]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
    · change -sp4Pair (fun r ↦ A r (Sum.inl 0)) (fun r ↦ A r (Sum.inl 0)) = _
      rw [sp4Pair_self]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inl 0)) (fun r ↦ A r (Sum.inl 1)) = _
      rw [h2]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inl 1)) (fun r ↦ A r (Sum.inl 0)) = _
      rw [sp4Pair_skew, h2]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inl 1)) (fun r ↦ A r (Sum.inl 1)) = _
      rw [sp4Pair_self]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inl 0)) (fun r ↦ A r (Sum.inr 0)) = _
      rw [h1]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inl 0)) (fun r ↦ A r (Sum.inr 1)) = _
      rw [h4]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inl 1)) (fun r ↦ A r (Sum.inr 0)) = _
      rw [sp4Pair_skew, h3]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inl 1)) (fun r ↦ A r (Sum.inr 1)) = _
      rw [h6]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inr 0)) (fun r ↦ A r (Sum.inl 0)) = _
      rw [sp4Pair_skew, h1]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inr 0)) (fun r ↦ A r (Sum.inl 1)) = _
      rw [h3]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inr 1)) (fun r ↦ A r (Sum.inl 0)) = _
      rw [sp4Pair_skew, h4]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inr 1)) (fun r ↦ A r (Sum.inl 1)) = _
      rw [sp4Pair_skew, h6]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inr 0)) (fun r ↦ A r (Sum.inr 0)) = _
      rw [sp4Pair_self]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inr 0)) (fun r ↦ A r (Sum.inr 1)) = _
      rw [h5]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inr 1)) (fun r ↦ A r (Sum.inr 0)) = _
      rw [sp4Pair_skew, h5]; simp [Matrix.J]
    · change -sp4Pair (fun r ↦ A r (Sum.inr 1)) (fun r ↦ A r (Sum.inr 1)) = _
      rw [sp4Pair_self]; simp [Matrix.J]

/-- **Exact Order of $\mathrm{Sp}_4(\mathbb{F}_q)$**: over every finite field `F` of cardinality
`q = Fintype.card F` (including characteristic `2`),
`Nat.card (symplecticGroup (Fin 2) F) = q ^ 4 * (q ^ 2 - 1) * (q ^ 4 - 1)`. -/
theorem igusaRing_card_sp4_field (F : Type*) [Field F] [Fintype F] :
    Nat.card (symplecticGroup (Fin 2) F) =
      Fintype.card F ^ 4 * (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 4 - 1) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let q := Fintype.card F
  let T :=
    Σ (e₀ : {v : Sp4Idx → F // v ≠ 0}),
    Σ (f₀ : {v : Sp4Idx → F // sp4Pair e₀.1 v = 1}),
    Σ (e₁ : {v : Sp4Idx → F // sp4Pair e₀.1 v = 0 ∧ sp4Pair f₀.1 v = 0 ∧ v ≠ 0}),
      {v : Sp4Idx → F // sp4Pair e₀.1 v = 0 ∧ sp4Pair f₀.1 v = 0 ∧ sp4Pair e₁.1 v = 1}
  let toT : symplecticGroup (Fin 2) F → T := fun A ↦
    let h := (mem_symplecticGroup_iff_cols A.1).mp A.2
    let e₀v : Sp4Idx → F := fun r ↦ A.1 r (Sum.inl 0)
    let f₀v : Sp4Idx → F := fun r ↦ A.1 r (Sum.inr 0)
    let e₁v : Sp4Idx → F := fun r ↦ A.1 r (Sum.inl 1)
    let f₁v : Sp4Idx → F := fun r ↦ A.1 r (Sum.inr 1)
    have he₀ : e₀v ≠ 0 := by
      intro hz
      have h0 : sp4Pair e₀v f₀v = 0 := by
        rw [hz, sp4Pair_expand]; simp
      exact one_ne_zero (h.1.symm.trans h0)
    have he₁ : e₁v ≠ 0 := by
      intro hz
      have h0 : sp4Pair e₁v f₁v = 0 := by
        rw [hz, sp4Pair_expand]; simp
      exact one_ne_zero (h.2.2.2.2.2.symm.trans h0)
    ⟨⟨e₀v, he₀⟩, ⟨f₀v, h.1⟩, ⟨e₁v, h.2.1, h.2.2.1, he₁⟩, ⟨f₁v, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2⟩⟩
  let ofT : T → symplecticGroup (Fin 2) F := fun x ↦
    let A : Matrix Sp4Idx Sp4Idx F := Matrix.of fun r c ↦
      match c with
      | Sum.inl 0 => x.1.1 r
      | Sum.inl 1 => x.2.2.1.1 r
      | Sum.inr 0 => x.2.1.1 r
      | Sum.inr 1 => x.2.2.2.1 r
    ⟨A, (mem_symplecticGroup_iff_cols A).mpr
      ⟨x.2.1.2, x.2.2.1.2.1, x.2.2.1.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩⟩
  let eEquiv : symplecticGroup (Fin 2) F ≃ T :=
    { toFun := toT
      invFun := ofT
      left_inv := fun A ↦ by
        apply Subtype.ext
        ext r c
        rcases c with c | c <;> fin_cases c <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr eEquiv]
  have hcard_f₁ :
      ∀ (e₀ : {v : Sp4Idx → F // v ≠ 0})
        (f₀ : {v : Sp4Idx → F // sp4Pair e₀.1 v = 1})
        (e₁ : {v : Sp4Idx → F // sp4Pair e₀.1 v = 0 ∧ sp4Pair f₀.1 v = 0 ∧ v ≠ 0}),
      Fintype.card {v : Sp4Idx → F //
        sp4Pair e₀.1 v = 0 ∧ sp4Pair f₀.1 v = 0 ∧ sp4Pair e₁.1 v = 1} = q := by
    intro e₀ f₀ e₁
    let L₃ : (Sp4Idx → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun v ↦ ![sp4Pair e₀.1 v, sp4Pair f₀.1 v, sp4Pair e₁.1 v]
        map_add' := fun u v ↦ by
          ext i
          fin_cases i <;> simp [sp4Pair_add_right]
        map_smul' := fun c v ↦ by
          ext i
          fin_cases i <;> simp [sp4Pair_smul_right] }
    have hsurj₃ : Function.Surjective L₃ := by
      obtain ⟨w, hw⟩ := sp4Pair_exists_one e₁.2.2.2
      let w' : Sp4Idx → F := w - sp4Pair e₀.1 w • f₀.1 + sp4Pair f₀.1 w • e₀.1
      have hw'0 : sp4Pair e₀.1 w' = 0 := by
        dsimp only [w']
        rw [sp4Pair_add_right, sp4Pair_sub_right, sp4Pair_smul_right, sp4Pair_smul_right,
          f₀.2, sp4Pair_self]
        ring
      have hw'1 : sp4Pair f₀.1 w' = 0 := by
        dsimp only [w']
        rw [sp4Pair_add_right, sp4Pair_sub_right, sp4Pair_smul_right, sp4Pair_smul_right,
          sp4Pair_self, sp4Pair_skew f₀.1 e₀.1, f₀.2]
        ring
      have hw'2 : sp4Pair e₁.1 w' = 1 := by
        dsimp only [w']
        rw [sp4Pair_add_right, sp4Pair_sub_right, sp4Pair_smul_right, sp4Pair_smul_right, hw,
          sp4Pair_skew e₁.1 f₀.1, e₁.2.2.1, sp4Pair_skew e₁.1 e₀.1, e₁.2.1]
        ring
      intro b
      refine ⟨b 0 • f₀.1 - b 1 • e₀.1 + b 2 • w', ?_⟩
      ext i
      fin_cases i
      · change sp4Pair e₀.1 (b 0 • f₀.1 - b 1 • e₀.1 + b 2 • w') = b 0
        rw [sp4Pair_add_right, sp4Pair_sub_right, sp4Pair_smul_right, sp4Pair_smul_right,
          sp4Pair_smul_right, f₀.2, sp4Pair_self, hw'0]
        ring
      · change sp4Pair f₀.1 (b 0 • f₀.1 - b 1 • e₀.1 + b 2 • w') = b 1
        rw [sp4Pair_add_right, sp4Pair_sub_right, sp4Pair_smul_right, sp4Pair_smul_right,
          sp4Pair_smul_right, sp4Pair_self, sp4Pair_skew f₀.1 e₀.1, f₀.2, hw'1]
        ring
      · change sp4Pair e₁.1 (b 0 • f₀.1 - b 1 • e₀.1 + b 2 • w') = b 2
        rw [sp4Pair_add_right, sp4Pair_sub_right, sp4Pair_smul_right, sp4Pair_smul_right,
          sp4Pair_smul_right, sp4Pair_skew e₁.1 f₀.1, e₁.2.2.1, sp4Pair_skew e₁.1 e₀.1,
          e₁.2.1, hw'2]
        ring
    have heq₃ : {v : Sp4Idx → F //
        sp4Pair e₀.1 v = 0 ∧ sp4Pair f₀.1 v = 0 ∧ sp4Pair e₁.1 v = 1} ≃
        {v : Sp4Idx → F // L₃ v = ![0, 0, 1]} :=
      Equiv.subtypeEquivRight fun v ↦ by
        constructor
        · rintro ⟨h0, h1, h2⟩
          ext i
          fin_cases i <;> simp [L₃, h0, h1, h2]
        · intro hv
          refine ⟨?_, ?_, ?_⟩
          · simpa [L₃] using congrFun hv 0
          · simpa [L₃] using congrFun hv 1
          · simpa [L₃] using congrFun hv 2
    rw [Fintype.card_congr heq₃, card_fiber_of_surjective L₃ hsurj₃]
    simp [q]
  have hcard_e₁ :
      ∀ (e₀ : {v : Sp4Idx → F // v ≠ 0})
        (f₀ : {v : Sp4Idx → F // sp4Pair e₀.1 v = 1}),
      Fintype.card {v : Sp4Idx → F // sp4Pair e₀.1 v = 0 ∧ sp4Pair f₀.1 v = 0 ∧ v ≠ 0} =
        q ^ 2 - 1 := by
    intro e₀ f₀
    let L₂ : (Sp4Idx → F) →ₗ[F] (Fin 2 → F) :=
      { toFun := fun v ↦ ![sp4Pair e₀.1 v, sp4Pair f₀.1 v]
        map_add' := fun u v ↦ by
          ext i
          fin_cases i <;> simp [sp4Pair_add_right]
        map_smul' := fun c v ↦ by
          ext i
          fin_cases i <;> simp [sp4Pair_smul_right] }
    have hsurj₂ : Function.Surjective L₂ := by
      intro b
      refine ⟨b 0 • f₀.1 - b 1 • e₀.1, ?_⟩
      ext i
      fin_cases i
      · change sp4Pair e₀.1 (b 0 • f₀.1 - b 1 • e₀.1) = b 0
        rw [sp4Pair_sub_right, sp4Pair_smul_right, sp4Pair_smul_right, f₀.2, sp4Pair_self]
        ring
      · change sp4Pair f₀.1 (b 0 • f₀.1 - b 1 • e₀.1) = b 1
        rw [sp4Pair_sub_right, sp4Pair_smul_right, sp4Pair_smul_right, sp4Pair_self,
          sp4Pair_skew f₀.1 e₀.1, f₀.2]
        ring
    have hfib : Fintype.card {v : Sp4Idx → F // L₂ v = 0} = q ^ 2 := by
      simpa [q] using card_fiber_of_surjective L₂ hsurj₂ 0
    let zeroSub : {v : Sp4Idx → F // L₂ v = 0} :=
      ⟨0, by ext i; fin_cases i <;> simp [L₂, sp4Pair_expand]⟩
    let eNZ : {v : Sp4Idx → F // sp4Pair e₀.1 v = 0 ∧ sp4Pair f₀.1 v = 0 ∧ v ≠ 0} ≃
        {w : {v : Sp4Idx → F // L₂ v = 0} // w ≠ zeroSub} :=
      { toFun := fun v ↦ ⟨⟨v.1, by
          ext i; fin_cases i
          · simpa [L₂] using v.2.1
          · simpa [L₂] using v.2.2.1⟩, fun h ↦ v.2.2.2 (congrArg Subtype.val h)⟩
        invFun := fun w ↦ ⟨w.1.1, by
          refine ⟨?_, ?_, fun h ↦ w.2 (Subtype.ext h)⟩
          · simpa [L₂] using congrFun w.1.2 0
          · simpa [L₂] using congrFun w.1.2 1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eNZ, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hfib]
  have hcard_f₀ :
      ∀ (e₀ : {v : Sp4Idx → F // v ≠ 0}),
      Fintype.card {v : Sp4Idx → F // sp4Pair e₀.1 v = 1} = q ^ 3 := by
    intro e₀
    let L₁ : (Sp4Idx → F) →ₗ[F] (Fin 1 → F) :=
      { toFun := fun v ↦ ![sp4Pair e₀.1 v]
        map_add' := fun u v ↦ by ext i; fin_cases i; simp [sp4Pair_add_right]
        map_smul' := fun c v ↦ by ext i; fin_cases i; simp [sp4Pair_smul_right] }
    have hsurj₁ : Function.Surjective L₁ := by
      obtain ⟨w, hw⟩ := sp4Pair_exists_one e₀.2
      intro b
      refine ⟨b 0 • w, ?_⟩
      ext i
      fin_cases i
      simp [L₁, hw]
    have heq₁ : {v : Sp4Idx → F // sp4Pair e₀.1 v = 1} ≃
        {v : Sp4Idx → F // L₁ v = ![1]} :=
      Equiv.subtypeEquivRight fun v ↦ by
        constructor
        · intro h; ext i; fin_cases i; simpa [L₁] using h
        · intro h; simpa [L₁] using congrFun h 0
    rw [Fintype.card_congr heq₁, card_fiber_of_surjective L₁ hsurj₁]
  have hcard_e₀ : Fintype.card {v : Sp4Idx → F // v ≠ 0} = q ^ 4 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun]
    have h4 : Fintype.card Sp4Idx = 4 := by decide
    rw [h4]
  simp only [T, Fintype.card_sigma, hcard_f₁, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    hcard_e₁, hcard_f₀, hcard_e₀]
  ring

/-- **Exact Order of $\mathrm{Sp}_4(\mathbb{F}_p)$** for every prime `p`. -/
theorem igusaRing_card_sp4_zmod_prime (p : ℕ) [Fact p.Prime] :
    Nat.card (symplecticGroup (Fin 2) (ZMod p)) =
      p ^ 4 * (p ^ 2 - 1) * (p ^ 4 - 1) := by
  simpa only [ZMod.card] using igusaRing_card_sp4_field (ZMod p)

/-- Prime-field upper bound `|Sp_4(𝔽_p)| ≤ p ^ 10` for every prime `p`. -/
theorem igusaRing_card_sp4_zmod_prime_le (p : ℕ) [Fact p.Prime] :
    Nat.card (symplecticGroup (Fin 2) (ZMod p)) ≤ p ^ 10 := by
  rw [igusaRing_card_sp4_zmod_prime p]
  have h2 : p ^ 2 - 1 ≤ p ^ 2 := Nat.sub_le _ 1
  have h4 : p ^ 4 - 1 ≤ p ^ 4 := Nat.sub_le _ 1
  calc p ^ 4 * (p ^ 2 - 1) * (p ^ 4 - 1)
      ≤ p ^ 4 * p ^ 2 * p ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h4
    _ = p ^ 10 := by ring

/-- Ring-homomorphism functoriality on `symplecticGroup (Fin 2)`: entrywise `Matrix.map f`
induces a group homomorphism `symplecticGroup (Fin 2) R →* symplecticGroup (Fin 2) S`. -/
@[expose]
def igusaRingSp4MapHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    symplecticGroup (Fin 2) R →* symplecticGroup (Fin 2) S where
  toFun A := ⟨A.1.map f, by
    rw [SymplecticGroup.mem_iff']
    have hA := (SymplecticGroup.mem_iff').mp A.2
    have hJ : (Matrix.J (Fin 2) R).map f = Matrix.J (Fin 2) S := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.J]
    have hmap : (A.1ᵀ * Matrix.J (Fin 2) R * A.1).map f = (Matrix.J (Fin 2) R).map f :=
      congrArg (Matrix.map · f) hA
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hJ] at hmap
    exact hmap⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    change f ((1 : Matrix Sp4Idx Sp4Idx R) i j) = (1 : Matrix Sp4Idx Sp4Idx S) i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' A B := by
    apply Subtype.ext
    change (A.1 * B.1).map f = A.1.map f * B.1.map f
    exact Matrix.map_mul

/-- Entrywise evaluation of `igusaRingSp4MapHom`. -/
@[simp]
theorem igusaRing_sp4MapHom_val {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : symplecticGroup (Fin 2) R) :
    (igusaRingSp4MapHom f A).1 = A.1.map f := rfl

/-- Identity functoriality of `igusaRingSp4MapHom`. -/
@[simp]
theorem igusaRing_sp4MapHom_id {R : Type*} [CommRing R] :
    igusaRingSp4MapHom (RingHom.id R) = MonoidHom.id _ := by
  ext A i j
  rfl

/-- Composition functoriality of `igusaRingSp4MapHom`. -/
@[simp]
theorem igusaRing_sp4MapHom_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    (igusaRingSp4MapHom g).comp (igusaRingSp4MapHom f) = igusaRingSp4MapHom (g.comp f) := by
  ext A i j
  rfl

/-- Reduction homomorphism $\mathrm{Sp}_4(\mathbb{Z}/p^{k+1}\mathbb{Z}) \to
\mathrm{Sp}_4(\mathbb{Z}/p^k\mathbb{Z})$. -/
@[expose]
def igusaRingSp4ModPowHom (p k : ℕ) :
    symplecticGroup (Fin 2) (ZMod (p ^ (k + 1))) →*
      symplecticGroup (Fin 2) (ZMod (p ^ k)) :=
  igusaRingSp4MapHom (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)))

private def zmodPowLift (p k : ℕ) (x : ZMod p) : ZMod (p ^ (k + 1)) :=
  (p ^ k : ZMod (p ^ (k + 1))) * (x.val : ZMod (p ^ (k + 1)))

private theorem zmodPowLift_inj (p k : ℕ) [NeZero p] :
    Function.Injective (zmodPowLift p k) := by
  intro x y hxy
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpk_pos : 0 < p ^ k := pow_pos hp k
  have hcast : (((p ^ k * x.val : ℕ) : ZMod (p ^ (k + 1)))) =
      (((p ^ k * y.val : ℕ) : ZMod (p ^ (k + 1)))) := by
    simpa [zmodPowLift, Nat.cast_mul, Nat.cast_pow] using hxy
  have hmod : p ^ k * x.val ≡ p ^ k * y.val [MOD p ^ (k + 1)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hmod' : x.val ≡ y.val [MOD p] := by
    rw [Nat.ModEq] at hmod ⊢
    have hpow : p ^ (k + 1) = p ^ k * p := pow_succ p k
    rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
    exact Nat.eq_of_mul_eq_mul_left hpk_pos hmod
  have hx : x.val < p := x.val_lt
  have hy : y.val < p := y.val_lt
  have hval : x.val = y.val := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod'
    exact hmod'
  exact ZMod.val_injective p hval

private theorem zmodPowLift_zero (p k : ℕ) :
    zmodPowLift p k 0 = 0 := by
  simp [zmodPowLift]

private theorem zmodPowLift_add (p k : ℕ) [NeZero p] (x y : ZMod p) :
    zmodPowLift p k (x + y) = zmodPowLift p k x + zmodPowLift p k y := by
  have h1 : (((p ^ k * (x + y).val : ℕ) : ZMod (p ^ (k + 1)))) =
      (((p ^ k * (x.val + y.val) : ℕ) : ZMod (p ^ (k + 1)))) := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, pow_succ, Nat.mul_mod_mul_left,
      Nat.mul_mod_mul_left]
    congr 1
    rw [ZMod.val_add]
    exact Nat.mod_mod _ _
  calc zmodPowLift p k (x + y)
      = ((p ^ k * (x + y).val : ℕ) : ZMod (p ^ (k + 1))) := by
        simp [zmodPowLift, Nat.cast_mul, Nat.cast_pow]
    _ = ((p ^ k * (x.val + y.val) : ℕ) : ZMod (p ^ (k + 1))) := h1
    _ = zmodPowLift p k x + zmodPowLift p k y := by
        simp only [zmodPowLift, Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
        ring

private theorem zmodPowLift_neg (p k : ℕ) [NeZero p] (x : ZMod p) :
    zmodPowLift p k (-x) = -zmodPowLift p k x := by
  have h := zmodPowLift_add p k x (-x)
  rw [add_neg_cancel, zmodPowLift_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem zmodPowLift_mul_eq_zero {p k : ℕ} (hk : 1 ≤ k) (x y : ZMod p) :
    zmodPowLift p k x * zmodPowLift p k y = 0 := by
  unfold zmodPowLift
  have hdvd : p ^ (k + 1) ∣ p ^ k * p ^ k := by
    rw [← pow_add]
    exact pow_dvd_pow p (by omega)
  have hzero : (p ^ k : ZMod (p ^ (k + 1))) * (p ^ k : ZMod (p ^ (k + 1))) = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  calc ((p ^ k : ZMod (p ^ (k + 1))) * (x.val : ZMod (p ^ (k + 1)))) *
        ((p ^ k : ZMod (p ^ (k + 1))) * (y.val : ZMod (p ^ (k + 1))))
      = ((p ^ k : ZMod (p ^ (k + 1))) * (p ^ k : ZMod (p ^ (k + 1)))) *
          ((x.val : ZMod (p ^ (k + 1))) * (y.val : ZMod (p ^ (k + 1)))) := by ring
    _ = 0 := by rw [hzero, zero_mul]

private theorem zmodPowLift_castHom_eq_zero (p k : ℕ) (x : ZMod p) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) (zmodPowLift p k x) = 0 := by
  unfold zmodPowLift
  rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

private theorem exists_zmodPowLift_of_castHom_eq_zero {p k : ℕ} [NeZero p]
    {z : ZMod (p ^ (k + 1))}
    (hz : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) z = 0) :
    ∃ x : ZMod p, zmodPowLift p k x = z := by
  let hne : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  have hz' : ((z.val : ℕ) : ZMod (p ^ k)) = 0 := by
    have hnat :
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
          (z.val : ZMod (p ^ (k + 1))) = ((z.val : ℕ) : ZMod (p ^ k)) :=
      map_natCast _ z.val
    rw [ZMod.natCast_zmod_val] at hnat
    exact hnat.symm.trans hz
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff z.val (p ^ k)).mp hz'
  have hq_lt : q < p := by
    have hz_lt : z.val < p ^ (k + 1) := @ZMod.val_lt (p ^ (k + 1)) hne z
    rw [hq, pow_succ] at hz_lt
    exact Nat.lt_of_mul_lt_mul_left hz_lt
  refine ⟨(q : ZMod p), ?_⟩
  unfold zmodPowLift
  rw [ZMod.val_natCast_of_lt hq_lt, ← Nat.cast_pow, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

private theorem zmodPowLift_mat_mul_J {p k : ℕ} [NeZero p] (X : Matrix Sp4Idx Sp4Idx (ZMod p)) :
    X.map (zmodPowLift p k) * Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) =
      (X * Matrix.J (Fin 2) (ZMod p)).map (zmodPowLift p k) := by
  ext i j
  rcases j with j | j <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two, zmodPowLift_neg]

private theorem zmodPowLift_J_mul_mat {p k : ℕ} [NeZero p] (X : Matrix Sp4Idx Sp4Idx (ZMod p)) :
    Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) * X.map (zmodPowLift p k) =
      (Matrix.J (Fin 2) (ZMod p) * X).map (zmodPowLift p k) := by
  ext i j
  rcases i with i | i <;> fin_cases i <;>
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two, zmodPowLift_neg]

private theorem zmodPowLift_quad_eq_zero {p k : ℕ} (hk : 1 ≤ k)
    (X : Matrix Sp4Idx Sp4Idx (ZMod p)) :
    (X.map (zmodPowLift p k))ᵀ * Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) *
      X.map (zmodPowLift p k) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  calc zmodPowLift p k (X b i) * Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) b a *
        zmodPowLift p k (X a j)
      = (zmodPowLift p k (X b i) * zmodPowLift p k (X a j)) *
          Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) b a := by ring
    _ = 0 := by rw [zmodPowLift_mul_eq_zero hk, zero_mul]

/-- **Exact Hensel Kernel Cardinality**: for every `p ≥ 1` and `k ≥ 1`, the kernel of the
reduction map $\mathrm{Sp}_4(\mathbb{Z}/p^{k+1}\mathbb{Z}) \to \mathrm{Sp}_4(\mathbb{Z}/p^k
\mathbb{Z})$ is in bijection with symmetric $4 \times 4$ matrices over $\mathbb{Z}/p\mathbb{Z}$
(the Lie algebra $\mathfrak{sp}_4(\mathbb{Z}/p\mathbb{Z})$), hence has exact cardinality $p^{10}$.
-/
theorem igusaRing_card_sp4_ker_succ (p k : ℕ) [NeZero p] (hk : 1 ≤ k) :
    Nat.card (MonoidHom.ker (igusaRingSp4ModPowHom p k)) = p ^ 10 := by
  classical
  let _ : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  rw [Nat.card_eq_fintype_card]
  let Sym4 := {Y : Matrix Sp4Idx Sp4Idx (ZMod p) // Yᵀ = Y}
  have hker_diff : ∀ (g : MonoidHom.ker (igusaRingSp4ModPowHom p k)) (i j : Sp4Idx),
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
        (g.1.1 i j - (1 : Matrix Sp4Idx Sp4Idx (ZMod (p ^ (k + 1)))) i j) = 0 := by
    intro g i j
    have hker : (igusaRingSp4ModPowHom p k g.1).1 = 1 := congrArg Subtype.val g.2
    have hij : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) (g.1.1 i j) =
        (1 : Matrix Sp4Idx Sp4Idx (ZMod (p ^ k))) i j := congrFun (congrFun hker i) j
    rw [map_sub, hij]
    by_cases h : i = j
    · subst h; simp only [Matrix.one_apply_eq, map_one, sub_self]
    · simp only [Matrix.one_apply_ne h, map_zero, sub_self]
  let Xof (g : MonoidHom.ker (igusaRingSp4ModPowHom p k)) : Matrix Sp4Idx Sp4Idx (ZMod p) :=
    Matrix.of fun i j ↦
      (exists_zmodPowLift_of_castHom_eq_zero (p := p) (k := k) (hker_diff g i j)).choose
  have hXof : ∀ g : MonoidHom.ker (igusaRingSp4ModPowHom p k),
      g.1.1 = 1 + (Xof g).map (zmodPowLift p k) := by
    intro g
    ext i j
    have hspec :=
      (exists_zmodPowLift_of_castHom_eq_zero (p := p) (k := k) (hker_diff g i j)).choose_spec
    change g.1.1 i j = (1 : Matrix Sp4Idx Sp4Idx _) i j + zmodPowLift p k ((Xof g) i j)
    dsimp only [Xof, Matrix.of_apply]
    rw [hspec]
    ring
  let toSym : MonoidHom.ker (igusaRingSp4ModPowHom p k) → Sym4 := fun g ↦
    have hlie : (Xof g)ᵀ * Matrix.J (Fin 2) (ZMod p) + Matrix.J (Fin 2) (ZMod p) * Xof g = 0 := by
      have hsp := (SymplecticGroup.mem_iff').mp g.1.2
      rw [hXof g] at hsp
      simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, zmodPowLift_quad_eq_zero hk, add_zero] at hsp
      have hsum0 : ((Xof g).map (zmodPowLift p k))ᵀ * Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) +
          Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) * (Xof g).map (zmodPowLift p k) = 0 := by
        have h1 : Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) +
            (((Xof g).map (zmodPowLift p k))ᵀ * Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) +
              Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) * (Xof g).map (zmodPowLift p k)) =
            Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) + 0 := by
          rw [add_zero]
          have h2 : Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) +
              ((Xof g).map (zmodPowLift p k))ᵀ * Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) +
              Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) * (Xof g).map (zmodPowLift p k) =
              Matrix.J (Fin 2) (ZMod (p ^ (k + 1))) := by
            simpa only [add_assoc] using hsp
          simpa only [add_assoc] using h2
        exact add_left_cancel h1
      rw [← Matrix.transpose_map, zmodPowLift_mat_mul_J, zmodPowLift_J_mul_mat] at hsum0
      ext i j
      apply zmodPowLift_inj p k
      have hij := congrFun (congrFun hsum0 i) j
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply] at hij ⊢
      rw [zmodPowLift_add, zmodPowLift_zero]
      exact hij
    ⟨Matrix.J (Fin 2) (ZMod p) * Xof g, by
      rw [Matrix.transpose_mul, Matrix.J_transpose, Matrix.mul_neg]
      have hneg := eq_neg_of_add_eq_zero_left hlie
      rw [hneg, neg_neg]⟩
  let ofSym : Sym4 → MonoidHom.ker (igusaRingSp4ModPowHom p k) := fun Y ↦
    let X : Matrix Sp4Idx Sp4Idx (ZMod p) := (-Matrix.J (Fin 2) (ZMod p)) * Y.1
    have hJX : Matrix.J (Fin 2) (ZMod p) * X = Y.1 := by
      dsimp only [X]
      rw [← Matrix.mul_assoc, Matrix.mul_neg, Matrix.J_squared, neg_neg, Matrix.one_mul]
    have hlie : Xᵀ * Matrix.J (Fin 2) (ZMod p) + Matrix.J (Fin 2) (ZMod p) * X = 0 := by
      have hXt : Xᵀ * Matrix.J (Fin 2) (ZMod p) = -Y.1 := by
        dsimp only [X]
        rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.J_transpose, neg_neg, Y.2,
          Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one]
      rw [hXt, hJX, neg_add_cancel]
    let A : Matrix Sp4Idx Sp4Idx (ZMod (p ^ (k + 1))) := 1 + X.map (zmodPowLift p k)
    have hAsp : A ∈ symplecticGroup (Fin 2) (ZMod (p ^ (k + 1))) := by
      rw [SymplecticGroup.mem_iff']
      dsimp only [A]
      simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, zmodPowLift_quad_eq_zero hk, add_zero]
      rw [add_assoc, ← Matrix.transpose_map, zmodPowLift_mat_mul_J, zmodPowLift_J_mul_mat]
      have hzero : (Xᵀ * Matrix.J (Fin 2) (ZMod p)).map (zmodPowLift p k) +
          (Matrix.J (Fin 2) (ZMod p) * X).map (zmodPowLift p k) = 0 := by
        ext i j
        simp only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply]
        rw [← zmodPowLift_add, ← Matrix.add_apply, hlie, Matrix.zero_apply, zmodPowLift_zero]
      rw [hzero, add_zero]
    ⟨⟨A, hAsp⟩, by
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      ext i j
      simp only [igusaRingSp4ModPowHom, igusaRingSp4MapHom, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.map_apply, A, Matrix.add_apply, map_add, zmodPowLift_castHom_eq_zero, add_zero]
      change ZMod.castHom _ (ZMod (p ^ k)) ((1 : Matrix Sp4Idx Sp4Idx _) i j) =
        (1 : Matrix Sp4Idx Sp4Idx _) i j
      by_cases h : i = j
      · subst h; simp only [Matrix.one_apply_eq, map_one]
      · simp only [Matrix.one_apply_ne h, map_zero]⟩
  let eKer : MonoidHom.ker (igusaRingSp4ModPowHom p k) ≃ Sym4 :=
    { toFun := toSym
      invFun := ofSym
      left_inv := fun g ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hY : (-Matrix.J (Fin 2) (ZMod p)) * (Matrix.J (Fin 2) (ZMod p) * Xof g) = Xof g := by
          rw [← Matrix.mul_assoc, Matrix.neg_mul, Matrix.J_squared, neg_neg, Matrix.one_mul]
        change 1 + ((-Matrix.J (Fin 2) (ZMod p)) *
          (Matrix.J (Fin 2) (ZMod p) * Xof g)).map (zmodPowLift p k) = g.1.1
        rw [hY, ← hXof g]
      right_inv := fun Y ↦ by
        apply Subtype.ext
        have hEqX : Xof (ofSym Y) = (-Matrix.J (Fin 2) (ZMod p)) * Y.1 := by
          ext i j
          apply zmodPowLift_inj p k
          have h1 := congrFun (congrFun (hXof (ofSym Y)) i) j
          simp only [Matrix.add_apply, Matrix.map_apply] at h1
          have h2 : (ofSym Y).1.1 i j = (1 : Matrix Sp4Idx Sp4Idx _) i j +
              zmodPowLift p k (((-Matrix.J (Fin 2) (ZMod p)) * Y.1) i j) := rfl
          rw [h2] at h1
          exact (add_left_cancel h1).symm
        change Matrix.J (Fin 2) (ZMod p) * Xof (ofSym Y) = Y.1
        rw [hEqX, ← Matrix.mul_assoc, Matrix.mul_neg, Matrix.J_squared, neg_neg, Matrix.one_mul] }
  let eSym : Sym4 ≃ (Fin 10 → ZMod p) :=
    { toFun := fun Y ↦
        ![Y.1 (Sum.inl 0) (Sum.inl 0), Y.1 (Sum.inl 0) (Sum.inl 1),
          Y.1 (Sum.inl 0) (Sum.inr 0), Y.1 (Sum.inl 0) (Sum.inr 1),
          Y.1 (Sum.inl 1) (Sum.inl 1), Y.1 (Sum.inl 1) (Sum.inr 0),
          Y.1 (Sum.inl 1) (Sum.inr 1), Y.1 (Sum.inr 0) (Sum.inr 0),
          Y.1 (Sum.inr 0) (Sum.inr 1), Y.1 (Sum.inr 1) (Sum.inr 1)]
      invFun := fun v ↦
        ⟨Matrix.of fun i j ↦
          match i, j with
          | Sum.inl 0, Sum.inl 0 => v 0
          | Sum.inl 0, Sum.inl 1 => v 1
          | Sum.inl 0, Sum.inr 0 => v 2
          | Sum.inl 0, Sum.inr 1 => v 3
          | Sum.inl 1, Sum.inl 0 => v 1
          | Sum.inl 1, Sum.inl 1 => v 4
          | Sum.inl 1, Sum.inr 0 => v 5
          | Sum.inl 1, Sum.inr 1 => v 6
          | Sum.inr 0, Sum.inl 0 => v 2
          | Sum.inr 0, Sum.inl 1 => v 5
          | Sum.inr 0, Sum.inr 0 => v 7
          | Sum.inr 0, Sum.inr 1 => v 8
          | Sum.inr 1, Sum.inl 0 => v 3
          | Sum.inr 1, Sum.inl 1 => v 6
          | Sum.inr 1, Sum.inr 0 => v 8
          | Sum.inr 1, Sum.inr 1 => v 9,
          by ext i j; rcases i with i | i <;> rcases j with j | j <;>
              fin_cases i <;> fin_cases j <;> rfl⟩
      left_inv := fun Y ↦ by
        apply Subtype.ext
        have hsym : ∀ i j, Y.1 j i = Y.1 i j := fun i j ↦ congrFun (congrFun Y.2 i) j
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hsym _ _).symm
      right_inv := fun v ↦ by
        ext i
        fin_cases i <;> rfl }
  rw [Fintype.card_congr (eKer.trans eSym), Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Prime-power bound `|Sp_4(ℤ/p^e ℤ)| ≤ (p^e)^10` for every prime `p` and exponent `e : ℕ`. -/
theorem igusaRing_card_sp4_zmod_prime_pow_le (p e : ℕ) [Fact p.Prime] :
    Nat.card (symplecticGroup (Fin 2) (ZMod (p ^ e))) ≤ (p ^ e) ^ 10 := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  induction e with
  | zero =>
    simp only [pow_zero, one_pow]
    rw [Nat.card_eq_fintype_card]
    have hsub : Subsingleton (symplecticGroup (Fin 2) (ZMod 1)) := inferInstance
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  | succ k ih =>
    cases k with
    | zero =>
      have hrew : Nat.card (symplecticGroup (Fin 2) (ZMod (p ^ (0 + 1)))) =
          Nat.card (symplecticGroup (Fin 2) (ZMod p)) := by
        rw [zero_add, pow_one]
      rw [hrew, zero_add, pow_one]
      exact igusaRing_card_sp4_zmod_prime_le p
    | succ m =>
      let _ : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
      let _ : NeZero (p ^ (m + 2)) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
      let f := igusaRingSp4ModPowHom p (m + 1)
      have hker := igusaRing_card_sp4_ker_succ p (m + 1) (by omega)
      have hcard_mul :
          Nat.card (symplecticGroup (Fin 2) (ZMod (p ^ (m + 2)))) =
            Nat.card (MonoidHom.range f) * Nat.card (MonoidHom.ker f) := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (MonoidHom.ker f)
        have h2 : Nat.card (symplecticGroup (Fin 2) (ZMod (p ^ (m + 2))) ⧸ MonoidHom.ker f) =
            Nat.card (MonoidHom.range f) :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
        simpa only [h2] using h1
      have hrange_le : Nat.card (MonoidHom.range f) ≤
          Nat.card (symplecticGroup (Fin 2) (ZMod (p ^ (m + 1)))) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      calc Nat.card (symplecticGroup (Fin 2) (ZMod (p ^ (m + 2))))
          = Nat.card (MonoidHom.range f) * Nat.card (MonoidHom.ker f) := hcard_mul
        _ ≤ Nat.card (symplecticGroup (Fin 2) (ZMod (p ^ (m + 1)))) * p ^ 10 := by
            rw [hker]; exact Nat.mul_le_mul_right _ hrange_le
        _ ≤ (p ^ (m + 1)) ^ 10 * p ^ 10 := Nat.mul_le_mul_right _ ih
        _ = (p ^ (m + 2)) ^ 10 := by ring

/-- Chinese Remainder Theorem multiplicativity: for coprime `m, n ≥ 1`,
`Sp_4(ℤ/(m*n)ℤ) ≃ Sp_4(ℤ/mℤ) × Sp_4(ℤ/nℤ)` and cardinalities multiply. -/
theorem igusaRing_card_sp4_zmod_mul {m n : ℕ} (h : Nat.Coprime m n) :
    Nat.card (symplecticGroup (Fin 2) (ZMod (m * n))) =
      Nat.card (symplecticGroup (Fin 2) (ZMod m)) *
        Nat.card (symplecticGroup (Fin 2) (ZMod n)) := by
  classical
  let crt : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder h
  let f1 : ZMod (m * n) →+* ZMod m := (RingHom.fst (ZMod m) (ZMod n)).comp crt.toRingHom
  let f2 : ZMod (m * n) →+* ZMod n := (RingHom.snd (ZMod m) (ZMod n)).comp crt.toRingHom
  let e : symplecticGroup (Fin 2) (ZMod (m * n)) ≃
      symplecticGroup (Fin 2) (ZMod m) × symplecticGroup (Fin 2) (ZMod n) :=
    { toFun := fun A ↦ (igusaRingSp4MapHom f1 A, igusaRingSp4MapHom f2 A)
      invFun := fun P ↦
        let M : Matrix Sp4Idx Sp4Idx (ZMod (m * n)) :=
          Matrix.of fun i j ↦ crt.symm (P.1.1 i j, P.2.1 i j)
        ⟨M, by
          rw [SymplecticGroup.mem_iff']
          ext i j
          apply crt.injective
          have h1 := (SymplecticGroup.mem_iff').mp P.1.2
          have h2 := (SymplecticGroup.mem_iff').mp P.2.2
          apply Prod.ext
          · have hm : (Mᵀ * Matrix.J (Fin 2) (ZMod (m * n)) * M).map f1 =
                (Matrix.J (Fin 2) (ZMod (m * n))).map f1 := by
              have hmapA : M.map f1 = P.1.1 := by ext a b; simp [M, f1]
              have hmapJ : (Matrix.J (Fin 2) (ZMod (m * n))).map f1 =
                  Matrix.J (Fin 2) (ZMod m) := by
                ext a b
                rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
                  simp [Matrix.J]
              rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hmapA, hmapJ, h1]
            exact congrFun (congrFun hm i) j
          · have hn : (Mᵀ * Matrix.J (Fin 2) (ZMod (m * n)) * M).map f2 =
                (Matrix.J (Fin 2) (ZMod (m * n))).map f2 := by
              have hmapA : M.map f2 = P.2.1 := by ext a b; simp [M, f2]
              have hmapJ : (Matrix.J (Fin 2) (ZMod (m * n))).map f2 =
                  Matrix.J (Fin 2) (ZMod n) := by
                ext a b
                rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
                  simp [Matrix.J]
              rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hmapA, hmapJ, h2]
            exact congrFun (congrFun hn i) j⟩
      left_inv := fun A ↦ by
        apply Subtype.ext
        ext i j
        change crt.symm ((crt (A.1 i j)).1, (crt (A.1 i j)).2) = A.1 i j
        simp
      right_inv := fun P ↦ by
        apply Prod.ext
        · apply Subtype.ext; ext i j
          change f1 (crt.symm (P.1.1 i j, P.2.1 i j)) = P.1.1 i j
          simp [f1]
        · apply Subtype.ext; ext i j
          change f2 (crt.symm (P.1.1 i j, P.2.1 i j)) = P.2.1 i j
          simp [f2] }
  rw [Nat.card_congr e, Nat.card_prod]

/-- **Universal Finite Symplectic Cardinality Bound**: `|Sp_4(ℤ/Nℤ)| ≤ N ^ 10` for EVERY positive
integer `N ≥ 1`. -/
theorem igusaRing_card_sp4_zmod_le (N : ℕ) [NeZero N] :
    Nat.card (symplecticGroup (Fin 2) (ZMod N)) ≤ N ^ 10 := by
  classical
  have hstrong : ∀ n : ℕ, 1 ≤ n →
      ∀ [NeZero n], Nat.card (symplecticGroup (Fin 2) (ZMod n)) ≤ n ^ 10 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn _
      by_cases hn1 : n = 1
      · subst hn1
        simp only [one_pow]
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      · let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        let _ : Fact p.Prime := ⟨hp⟩
        let e := n.factorization p
        have he_pos : 0 < e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
        have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
        let m := n / p ^ e
        have hm_mul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · rw [h0, mul_zero] at hm_mul; omega
          · exact hpos
        have hcop : Nat.Coprime (p ^ e) m := by
          refine Nat.Coprime.pow_left e ?_
          rw [hp.coprime_iff_not_dvd]
          intro hpm
          have hdvd_succ : p ^ (e + 1) ∣ n := by
            rw [← hm_mul, pow_succ]
            exact mul_dvd_mul_left (p ^ e) hpm
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd_succ
          omega
        let _ : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
        let _ : NeZero m := ⟨by omega⟩
        by_cases hm1 : m = 1
        · have hn_eq : n = p ^ e := by rw [← hm_mul, hm1, mul_one]
          have hrew : Nat.card (symplecticGroup (Fin 2) (ZMod n)) =
              Nat.card (symplecticGroup (Fin 2) (ZMod (p ^ e))) := by rw [hn_eq]
          rw [hrew, hn_eq]
          exact igusaRing_card_sp4_zmod_prime_pow_le p e
        · have hm_lt : m < n := by
            have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
            have : 1 * m < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt1 (by omega)
            omega
          have hmul := igusaRing_card_sp4_zmod_mul hcop
          have hpe_le := igusaRing_card_sp4_zmod_prime_pow_le p e
          have hm_le := ih m hm_lt hm_pos
          have hrew : Nat.card (symplecticGroup (Fin 2) (ZMod n)) =
              Nat.card (symplecticGroup (Fin 2) (ZMod (p ^ e * m))) := by rw [hm_mul]
          rw [hrew, hmul]
          calc Nat.card (symplecticGroup (Fin 2) (ZMod (p ^ e))) *
                Nat.card (symplecticGroup (Fin 2) (ZMod m))
              ≤ (p ^ e) ^ 10 * m ^ 10 := Nat.mul_le_mul hpe_le hm_le
            _ = (p ^ e * m) ^ 10 := (Nat.mul_pow _ _ 10).symm
            _ = n ^ 10 := by rw [hm_mul]
  exact hstrong N (Nat.pos_of_ne_zero (NeZero.ne N))

/-- Reduction homomorphism $\mathrm{Sp}_4(\mathbb{Z}) \to \mathrm{Sp}_4(\mathbb{Z}/N\mathbb{Z})$.
-/
@[expose]
def igusaRingSp4RedHom (N : ℕ) :
    symplecticGroup (Fin 2) ℤ →* symplecticGroup (Fin 2) (ZMod N) :=
  igusaRingSp4MapHom (Int.castRingHom (ZMod N))

/-- Principal congruence subgroup $\Gamma_2(N) = \ker(\mathrm{Sp}_4(\mathbb{Z}) \to
\mathrm{Sp}_4(\mathbb{Z}/N\mathbb{Z}))$. -/
@[expose]
def igusaRingPrincipalCongruence (N : ℕ) : Subgroup (symplecticGroup (Fin 2) ℤ) :=
  (igusaRingSp4RedHom N).ker

/-- At level `N = 1`, $\Gamma_2(1) = \mathrm{Sp}_4(\mathbb{Z})$. -/
@[simp]
theorem igusaRing_principalCongruence_one :
    igusaRingPrincipalCongruence 1 = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ Subsingleton.elim _ _

/-- Siegel congruence subgroup $\Gamma_0(N) \le \mathrm{Sp}_4(\mathbb{Z})$ consisting of symplectic
matrices whose lower-left $2 \times 2$ block $C$ satisfies $C \equiv 0 \pmod{N}$. -/
@[expose]
def igusaRingSiegelGamma0 (N : ℕ) : Subgroup (symplecticGroup (Fin 2) ℤ) where
  carrier := {g | ∀ i j : Fin 2, (N : ℤ) ∣ g.1 (Sum.inr i) (Sum.inl j)}
  one_mem' i j := by
    change (N : ℤ) ∣ (1 : Matrix Sp4Idx Sp4Idx ℤ) (Sum.inr i) (Sum.inl j)
    simp
  mul_mem' {g₁ g₂} h₁ h₂ i j := by
    change (N : ℤ) ∣ (g₁.1 * g₂.1) (Sum.inr i) (Sum.inl j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    refine dvd_add ?_ ?_
    · exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (h₁ i k) _
    · exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (h₂ k j) _
  inv_mem' {g} hg i j := by
    change (N : ℤ) ∣ (↑g⁻¹ : Matrix Sp4Idx Sp4Idx ℤ) (Sum.inr i) (Sum.inl j)
    rw [SymplecticGroup.coe_inv]
    have hentry :
        ((-Matrix.J (Fin 2) ℤ) * g.1ᵀ * Matrix.J (Fin 2) ℤ) (Sum.inr i) (Sum.inl j) =
          -g.1 (Sum.inr j) (Sum.inl i) := by
      simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.J,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.one_apply, Fin.isValue]
      fin_cases i <;> fin_cases j <;> simp
    rw [hentry]
    exact dvd_neg.mpr (hg j i)

/-- At level `N = 1`, $\Gamma_0(1) = \mathrm{Sp}_4(\mathbb{Z})$. -/
@[simp]
theorem igusaRing_siegelGamma0_one :
    igusaRingSiegelGamma0 1 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ ↦ by
    change (1 : ℤ) ∣ _
    exact one_dvd _

/-- Every principal congruence matrix lies in $\Gamma_0(N)$: $\Gamma_2(N) \le \Gamma_0(N)$. -/
theorem igusaRing_principalCongruence_le_siegelGamma0 (N : ℕ) :
    igusaRingPrincipalCongruence N ≤ igusaRingSiegelGamma0 N := by
  intro g hg i j
  have h1 : (igusaRingSp4RedHom N g).1 = 1 := congrArg Subtype.val hg
  have hij := congrFun (congrFun h1 (Sum.inr i)) (Sum.inl j)
  have hzero : ((g.1 (Sum.inr i) (Sum.inl j) : ℤ) : ZMod N) = 0 := by
    simpa [igusaRingSp4RedHom, igusaRingSp4MapHom] using hij
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hzero

/-- **Principal Congruence Index Bound**: `[\mathrm{Sp}_4(\mathbb{Z}) : \Gamma_2(N)] \le N^{10}`
and `0 < [\mathrm{Sp}_4(\mathbb{Z}) : \Gamma_2(N)]` for all `N ≥ 1`. -/
theorem igusaRing_index_principalCongruence_le (N : ℕ) [NeZero N] :
    (igusaRingPrincipalCongruence N).index ≤ N ^ 10 ∧
      0 < (igusaRingPrincipalCongruence N).index := by
  classical
  have hker : (igusaRingPrincipalCongruence N).index =
      Nat.card (MonoidHom.range (igusaRingSp4RedHom N)) :=
    Subgroup.index_ker (igusaRingSp4RedHom N)
  rw [hker]
  have hle : Nat.card (MonoidHom.range (igusaRingSp4RedHom N)) ≤
      Nat.card (symplecticGroup (Fin 2) (ZMod N)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hpos : 0 < Nat.card (MonoidHom.range (igusaRingSp4RedHom N)) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  exact ⟨le_trans hle (igusaRing_card_sp4_zmod_le N), hpos⟩

/-- **Congruence-Subgroup Index Bound**: for EVERY subgroup `Γ ≤ Sp_4(ℤ)` containing `Γ₂(N)`,
`[Sp_4(ℤ) : Γ] ≤ N ^ 10` and `0 < [Sp_4(ℤ) : Γ]`. -/
theorem igusaRing_index_le_of_principalCongruence_le (N : ℕ) [NeZero N]
    {Γ : Subgroup (symplecticGroup (Fin 2) ℤ)}
    (hΓ : igusaRingPrincipalCongruence N ≤ Γ) :
    Γ.index ≤ N ^ 10 ∧ 0 < Γ.index := by
  have hrel := Subgroup.relIndex_mul_index hΓ
  obtain ⟨hle, hpos⟩ := igusaRing_index_principalCongruence_le N
  have hΓ_pos : 0 < Γ.index := by
    rcases Nat.eq_zero_or_pos Γ.index with h0 | hp
    · rw [h0, mul_zero] at hrel; omega
    · exact hp
  have hrel_pos : 0 < (igusaRingPrincipalCongruence N).relIndex Γ := by
    rcases Nat.eq_zero_or_pos ((igusaRingPrincipalCongruence N).relIndex Γ) with h0 | hp
    · rw [h0, zero_mul] at hrel; omega
    · exact hp
  have hΓ_le : Γ.index ≤ (igusaRingPrincipalCongruence N).index := by
    rw [← hrel]
    exact Nat.le_mul_of_pos_left _ hrel_pos
  exact ⟨le_trans hΓ_le hle, hΓ_pos⟩

/-- **Siegel $\Gamma_0(N)$ Index Bound**: `[\mathrm{Sp}_4(\mathbb{Z}) : \Gamma_0(N)] \le N^{10}`
for every `N ≥ 1`. -/
theorem igusaRing_index_siegelGamma0_le (N : ℕ) [NeZero N] :
    (igusaRingSiegelGamma0 N).index ≤ N ^ 10 ∧ 0 < (igusaRingSiegelGamma0 N).index :=
  igusaRing_index_le_of_principalCongruence_le N
    (igusaRing_principalCongruence_le_siegelGamma0 N)

end SymplecticFiniteOrder

/-! ### 2. Vector-Weight `(2m + 2, 3)` Polynomial Dimension Envelope & Ground Realizations -/

section VectorWeightEnvelope

/-- Dimension of the binary symmetric representation $\mathrm{Sym}^{2m - 1}(\mathbb{C}^2)$
attached to regular vector weight $(2m + 2, 3)$ ($\mathrm{Sym}^{2m - 1} \otimes \det^3$). -/
@[expose]
def igusaRingSymRepDim (m : ℕ) : ℕ :=
  2 * m

/-- At `m = 0`, `igusaRingSymRepDim 0 = 0`. -/
@[simp]
theorem igusaRing_symRepDim_zero : igusaRingSymRepDim 0 = 0 := rfl

/-- Exact monomial count of binary homogeneous polynomials of degree $2m - 1$:
`{(i, j) | i + j = 2m - 1}.card = 2 * m` for all `1 ≤ m`. -/
theorem igusaRing_symRepDim_eq_card_binaryMonomials {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.range (2 * m) ×ˢ Finset.range (2 * m)).filter
      (fun p ↦ p.1 + p.2 = 2 * m - 1)).card = igusaRingSymRepDim m := by
  unfold igusaRingSymRepDim
  refine (Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_).trans (Finset.card_range (2 * m))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ h
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    dsimp only at h
    subst h
    have hb : b₁ = b₂ := by omega
    subst hb; rfl
  · intro a ha
    rw [Finset.mem_range] at ha
    refine ⟨(a, 2 * m - 1 - a), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega

/-- Combinatorial Igusa dimension envelope `[Sp_4(ℤ) : Γ₀(N)] * dim(Sym^{2m-1}) * igusaDim(2m+2)`
for regular vector weight `(2m + 2, 3)` at level `Γ₀(N)`. -/
@[expose]
noncomputable def igusaRingVecWeightEnvelope (N m : ℕ) : ℕ :=
  (igusaRingSiegelGamma0 N).index * igusaRingSymRepDim m * igusaDim (2 * m + 2)

/-- At `m = 0`, `igusaRingVecWeightEnvelope N 0 = 0`. -/
@[simp]
theorem igusaRing_vecWeightEnvelope_zero (N : ℕ) :
    igusaRingVecWeightEnvelope N 0 = 0 := by
  simp [igusaRingVecWeightEnvelope]

/-- **Universal Polynomial Dimension Envelope (Combinatorial Form)**:
for every level `N ≥ 1`, constant `C_igusa ≥ 1`, and weight parameter `m : ℕ`,
`igusaRingVecWeightEnvelope N m ≤ C_igusa * N ^ 10 * (2 * m + 3) ^ 4`. -/
theorem igusaRing_vecWeightEnvelope_le (N m C_igusa : ℕ) [NeZero N] (hC : 1 ≤ C_igusa) :
    igusaRingVecWeightEnvelope N m ≤ C_igusa * N ^ 10 * (2 * m + 3) ^ 4 := by
  unfold igusaRingVecWeightEnvelope igusaRingSymRepDim
  have hidx : (igusaRingSiegelGamma0 N).index ≤ N ^ 10 :=
    (igusaRing_index_siegelGamma0_le N).1
  have hsym : 2 * m ≤ 2 * m + 3 := by omega
  have hig : igusaDim (2 * m + 2) ≤ (2 * m + 3) ^ 3 := igusaRing_dim_le_cube (2 * m + 2)
  have h1 : (igusaRingSiegelGamma0 N).index * (2 * m) * igusaDim (2 * m + 2) ≤
      N ^ 10 * (2 * m + 3) ^ 4 := by
    calc (igusaRingSiegelGamma0 N).index * (2 * m) * igusaDim (2 * m + 2)
        ≤ N ^ 10 * (2 * m + 3) * (2 * m + 3) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul hidx hsym) hig
      _ = N ^ 10 * (2 * m + 3) ^ 4 := by ring
  calc (igusaRingSiegelGamma0 N).index * (2 * m) * igusaDim (2 * m + 2)
      ≤ 1 * (N ^ 10 * (2 * m + 3) ^ 4) := by simpa only [one_mul] using h1
    _ ≤ C_igusa * (N ^ 10 * (2 * m + 3) ^ 4) := Nat.mul_le_mul_right _ hC
    _ = C_igusa * N ^ 10 * (2 * m + 3) ^ 4 := by ring

/-- **Universal Polynomial Dimension Envelope (`Module.finrank` Form)**:
over any field `K`, for any level `N ≥ 1`, congruence subgroup `Γ` with `Γ₂(N) ≤ Γ` (in particular
`Γ = Γ₀(N)`), weight parameter `m : ℕ`, multiplicity factor `C_igusa : ℕ`, and `K`-vector space `V`
admitting an injective `K`-linear pullback
`Φ : V →ₗ[K] (Sp_4(ℤ) ⧸ Γ → Fin C_igusa → Fin (2 * m) → igusaRingGradedPiece K (2 * m + 2))`,
`V` is unconditionally finite-dimensional with
`Module.finrank K V ≤ C_igusa * N ^ 10 * (2 * m + 3) ^ 4`. -/
theorem igusaRing_finrank_le_envelope {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N m C_igusa : ℕ) [NeZero N] {Γ : Subgroup (symplecticGroup (Fin 2) ℤ)}
    (hΓ : igusaRingPrincipalCongruence N ≤ Γ)
    (Φ : V →ₗ[K]
      ((symplecticGroup (Fin 2) ℤ ⧸ Γ) → Fin C_igusa → Fin (igusaRingSymRepDim m) →
        igusaRingGradedPiece K (2 * m + 2)))
    (hΦ : Function.Injective Φ) :
    FiniteDimensional K V ∧ Module.finrank K V ≤ C_igusa * N ^ 10 * (2 * m + 3) ^ 4 := by
  classical
  obtain ⟨hidx_le, hidx_pos⟩ := igusaRing_index_le_of_principalCongruence_le N hΓ
  have hfin_quot : Finite (symplecticGroup (Fin 2) ℤ ⧸ Γ) :=
    Nat.finite_of_card_ne_zero (by simpa only [Subgroup.index] using hidx_pos.ne')
  let _ : Fintype (symplecticGroup (Fin 2) ℤ ⧸ Γ) := Fintype.ofFinite _
  let _ : Module.Finite K (igusaRingGradedPiece K (2 * m + 2)) :=
    (igusaRing_gradedPiece_finite_free K (2 * m + 2)).1
  have hfin_V : FiniteDimensional K V := Module.Finite.of_injective Φ hΦ
  have hle_fin :
      Module.finrank K V ≤
        Module.finrank K
          ((symplecticGroup (Fin 2) ℤ ⧸ Γ) → Fin C_igusa → Fin (igusaRingSymRepDim m) →
            igusaRingGradedPiece K (2 * m + 2)) :=
    LinearMap.finrank_le_finrank_of_injective hΦ
  have htarget_rank :
      Module.finrank K
        ((symplecticGroup (Fin 2) ℤ ⧸ Γ) → Fin C_igusa → Fin (igusaRingSymRepDim m) →
          igusaRingGradedPiece K (2 * m + 2)) =
        Γ.index * C_igusa * igusaRingSymRepDim m * igusaDim (2 * m + 2) := by
    have hq_card : Fintype.card (symplecticGroup (Fin 2) ℤ ⧸ Γ) = Γ.index := by
      rw [Subgroup.index, Nat.card_eq_fintype_card]
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_fin, igusaRing_finrank_gradedPiece, hq_card]
    ring
  rw [htarget_rank] at hle_fin
  have hsym : igusaRingSymRepDim m ≤ 2 * m + 3 := by unfold igusaRingSymRepDim; omega
  have hig : igusaDim (2 * m + 2) ≤ (2 * m + 3) ^ 3 := igusaRing_dim_le_cube (2 * m + 2)
  have henv : Γ.index * C_igusa * igusaRingSymRepDim m * igusaDim (2 * m + 2) ≤
      C_igusa * N ^ 10 * (2 * m + 3) ^ 4 := by
    calc Γ.index * C_igusa * igusaRingSymRepDim m * igusaDim (2 * m + 2)
        = C_igusa * Γ.index * (igusaRingSymRepDim m * igusaDim (2 * m + 2)) := by ring
      _ ≤ C_igusa * N ^ 10 * ((2 * m + 3) * (2 * m + 3) ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C_igusa hidx_le) (Nat.mul_le_mul hsym hig)
      _ = C_igusa * N ^ 10 * (2 * m + 3) ^ 4 := by ring
  exact ⟨hfin_V, le_trans hle_fin henv⟩

/-- Concrete zero-hypothesis ground realizations for $|\mathrm{Sp}_4(\mathbb{F}_2)| = 720$,
$|\mathrm{Sp}_4(\mathbb{F}_3)| = 51840$, and low-weight Igusa dimension envelopes at
$(N, m) = (1, 4)$ (weight $10$) and $(N, m) = (1, 5)$ (weight $12$). -/
theorem igusaRing_ground_realizations :
    Nat.card (symplecticGroup (Fin 2) (ZMod 2)) = 720 ∧
      Nat.card (symplecticGroup (Fin 2) (ZMod 3)) = 51840 ∧
      igusaDim 10 = 2 ∧ igusaCuspDim 10 = 1 ∧
      igusaDim 12 = 3 ∧ igusaCuspDim 12 = 1 ∧
      igusaRingPhi0KerDim 12 = 2 ∧
      igusaRingVecWeightEnvelope 1 4 ≤ 1 * 1 ^ 10 * (2 * 4 + 3) ^ 4 ∧
      igusaRingVecWeightEnvelope 1 5 ≤ 1 * 1 ^ 10 * (2 * 5 + 3) ^ 4 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd := igusaRing_dim_low_weights
  have hc := igusaRing_cuspDim_low_weights
  have hp := igusaRing_phi0KerDim_low_weights
  refine ⟨?_, ?_, hd.2.2.2.2.2.1, hc.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, ?_, ?_⟩
  · rw [igusaRing_card_sp4_zmod_prime 2]; norm_num
  · rw [igusaRing_card_sp4_zmod_prime 3]; norm_num
  · exact igusaRing_vecWeightEnvelope_le 1 4 1 (by omega)
  · exact igusaRing_vecWeightEnvelope_le 1 5 1 (by omega)

end VectorWeightEnvelope

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
